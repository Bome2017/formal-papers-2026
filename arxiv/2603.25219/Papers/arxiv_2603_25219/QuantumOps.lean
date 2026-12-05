module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, "The 27-qubit
   Counterexample to the LU-LC Conjecture is Minimal", arXiv:2603.25219,
   https://arxiv.org/abs/2603.25219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25219.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Operations on Graph States and Local Complementation

This module establishes the stabilizer-group characterization of graph states, the master action
formula for local $X$- and $Z$-rotations on an independent set, Appendix Lemma 4
(`lemma:angle_is_0`), and the unitary implementations of local complementation and 1-local
complementation ($G \star u$ and $G \star^1 A$).

## Main results

* `graphState_norm`, `graphState_injective`, `isStabilizerState_graphState`: every graph state
  is a unit stabilizer state uniquely determining its underlying graph.
* `angle_is_zero` (`lemma:angle_is_0`): diagonal $Z$-rotations preserve a graph state only when
  all rotation angles are multiples of $2\pi$.
* `tensorLin_xRot_zRot_graphState`: exact amplitude formula for
  $\bigotimes_{u \in S} X(\alpha_u) \bigotimes_{v \notin S} Z(\theta_v) |G\rangle$ on an
  independent set $S$.
* `localCompSet_unitary`, `localComp_unitary`, `lcEquiv_of_lcRelated`, `lcRelated_localCompSet`:
  exact single-qubit unitary implementations of $G \star^1 A$ and $G \star u$.
-/

public section

noncomputable section

open Complex Matrix Finset
open InformationTheory.Coding
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2603_25219

/-! ### 1. Elementary arithmetic and complex-exponential helpers -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma sum_zmod_two {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma neg_one_pow_eq_ite_odd (n : ℕ) :
    (-1 : ℂ) ^ n = if Odd n then -1 else 1 := by
  rcases Nat.even_or_odd n with hev | hodd
  · rw [hev.neg_one_pow, ite_eq_right (Nat.not_odd_iff_even.mpr hev)]
  · rw [hodd.neg_one_pow, ite_eq_left hodd]

private lemma cexp_I_mul_pi : Complex.exp (Complex.I * Real.pi) = -1 := by
  rw [mul_comm]; exact Complex.exp_pi_mul_I

private lemma cexp_I_mul_two_pi : Complex.exp (Complex.I * (2 * Real.pi)) = 1 := by
  have h : Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I := by ring
  rw [h]; exact Complex.exp_two_pi_mul_I

private lemma cexp_I_mul_nat_mul_pi (n : ℕ) :
    Complex.exp (Complex.I * ((n : ℝ) * Real.pi)) = (-1 : ℂ) ^ n := by
  have h : Complex.I * ((n : ℝ) * Real.pi) = n * (Complex.I * Real.pi) := by push_cast; ring
  rw [h, Complex.exp_nat_mul, cexp_I_mul_pi]

private lemma cexp_I_mul_int_mul_two_pi (k : ℤ) :
    Complex.exp (Complex.I * ((k : ℝ) * (2 * Real.pi))) = 1 := by
  have h : Complex.I * ((k : ℝ) * (2 * Real.pi)) = k * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]

private lemma cexp_I_eq_one_iff (θ : ℝ) :
    Complex.exp (Complex.I * θ) = 1 ↔ ∃ k : ℤ, θ = 2 * Real.pi * k := by
  rw [mul_comm, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have h1 : (θ : ℂ) = (2 * Real.pi * (k : ℝ) : ℝ) := by
      have : (θ : ℂ) * Complex.I = ((k : ℂ) * (2 * Real.pi)) * Complex.I := by
        simpa [mul_assoc] using hk
      have h2 := mul_right_cancel₀ hI this
      push_cast; linear_combination h2
    exact Complex.ofReal_injective h1
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast; ring

private lemma cexp_I_eq_cexp_I_iff (θ₁ θ₂ : ℝ) :
    Complex.exp (Complex.I * θ₁) = Complex.exp (Complex.I * θ₂) ↔
      ∃ k : ℤ, θ₁ - θ₂ = 2 * Real.pi * k := by
  rw [← cexp_I_eq_one_iff]
  constructor
  · intro h
    have hsub : Complex.I * ↑(θ₁ - θ₂) = Complex.I * θ₁ - Complex.I * θ₂ := by
      push_cast; ring
    rw [hsub, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  · intro h
    have hadd : Complex.I * θ₁ = Complex.I * ↑(θ₁ - θ₂) + Complex.I * θ₂ := by
      push_cast; ring
    rw [hadd, Complex.exp_add, h, one_mul]

/-- Parity-to-binomial identity modulo 4:
`4 ∣ (n % 2 - n - 2 * C(n, 2))`. -/
private lemma mod_two_sub_self_dvd_four (n : ℕ) :
    (4 : ℤ) ∣ (((n % 2 : ℕ) : ℤ) - (n : ℤ) - 2 * (n.choose 2 : ℤ)) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    obtain ⟨q, hq⟩ := ih
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h1 : (t + t) % 2 = 0 := by omega
      have h2 : (t + t + 1) % 2 = 1 := by omega
      rw [h1] at hq; rw [h2]
      refine ⟨q - t, ?_⟩; push_cast at hq ⊢; linarith
    · have h1 : (2 * t + 1) % 2 = 1 := by omega
      have h2 : (2 * t + 1 + 1) % 2 = 0 := by omega
      rw [h1] at hq; rw [h2]
      refine ⟨q - t - 1, ?_⟩; push_cast at hq ⊢; linarith

/-- Parity-to-binomial identity modulo 8:
`8 ∣ (n % 2 - n + 2 * C(n, 2) - 4 * C(n, 3))`. -/
lemma mod_two_mod_eight (n : ℕ) :
    (8 : ℤ) ∣ (((n % 2 : ℕ) : ℤ) - (n : ℤ) + 2 * (n.choose 2 : ℤ) - 4 * (n.choose 3 : ℤ)) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_one_right]
    obtain ⟨q, hq⟩ := ih
    obtain ⟨r, hr⟩ := mod_two_sub_self_dvd_four k
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h1 : (t + t) % 2 = 0 := by omega
      have h2 : (t + t + 1) % 2 = 1 := by omega
      rw [h1] at hq hr; rw [h2]
      refine ⟨q - r - ((t + t).choose 2 : ℤ), ?_⟩; push_cast at hq hr ⊢; linarith
    · have h1 : (2 * t + 1) % 2 = 1 := by omega
      have h2 : (2 * t + 1 + 1) % 2 = 0 := by omega
      rw [h1] at hq hr; rw [h2]
      refine ⟨q - r - ((2 * t + 1).choose 2 : ℤ), ?_⟩; push_cast at hq hr ⊢; linarith

/-! ### 2. Single-qubit gate actions -/

/-- Exact action of $X(\alpha)$ on $|0\rangle + (-1)^s |1\rangle$. -/
theorem xRot_sum_neg_one_pow (α : ℝ) (y : ZMod 2) (s : ℕ) :
    ∑ x : ZMod 2, (xRot α : Matrix (ZMod 2) (ZMod 2) ℂ) y x * (-1 : ℂ) ^ (x.val * s) =
      (-1 : ℂ) ^ (y.val * s) * (if Odd s then Complex.exp (Complex.I * α) else 1) := by
  have hxmat : ∀ a b : ZMod 2,
      (xRot α : Matrix (ZMod 2) (ZMod 2) ℂ) a b =
        (2 : ℂ)⁻¹ * (1 + (if a = b then 1 else -1) * Complex.exp (Complex.I * α)) := by
    intro a b
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rw [xRot_eq, Submonoid.coe_mul, Submonoid.coe_mul, coe_hadamard, coe_zRot]
    rw [Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply,
      sum_zmod_two]
    simp only [hadamardMat_apply, zRotMat_apply]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp only [zero_ne_one, one_ne_zero, and_self, and_true, and_false, ↓reduceIte,
        mul_one, mul_zero, add_zero, zero_add, mul_neg, neg_mul, neg_neg, one_mul] <;>
      first | linear_combination (1 + Complex.exp (Complex.I * α)) * inv_sqrt_two_mul_self
            | linear_combination (1 - Complex.exp (Complex.I * α)) * inv_sqrt_two_mul_self
  rw [sum_zmod_two, hxmat, hxmat]
  have hval1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod2_cases y with rfl | rfl <;> by_cases hs : Odd s <;>
    simp only [ZMod.val_zero, hval1, zero_mul, pow_zero, mul_one, one_mul, h01, h01.symm,
      neg_one_pow_eq_ite_odd, hs, ↓reduceIte] <;> ring

/-- Exact action of $H$ on $|0\rangle + (-1)^s |1\rangle$ (up to $\sqrt{2}$). -/
theorem hadamard_sum_neg_one_pow (y : ZMod 2) (s : ℕ) :
    ∑ x : ZMod 2, (hadamard : Matrix (ZMod 2) (ZMod 2) ℂ) y x * (-1 : ℂ) ^ (x.val * s) =
      if (y.val + s) % 2 = 0 then (Real.sqrt 2 : ℂ) else 0 := by
  rw [sum_zmod_two]
  have hval1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
  simp only [coe_hadamard, hadamardMat_apply, ZMod.val_zero, hval1, zero_mul, pow_zero,
    mul_one, one_mul]
  rw [neg_one_pow_eq_ite_odd s]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hsqrt : ((Real.sqrt 2 : ℂ)⁻¹) + ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ) := by
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    field_simp [hne]
    linear_combination -hsq
  rcases zmod2_cases y with rfl | rfl <;> rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hno : ¬ Odd (k + k) := Nat.not_odd_iff_even.mpr ⟨k, rfl⟩
    have hm : (k + k) % 2 = 0 := by omega
    simp [h01, hno, hm, hsqrt]
  · have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
    simp [h01, ho]
  · have hno : ¬ Odd (k + k) := Nat.not_odd_iff_even.mpr ⟨k, rfl⟩
    have hm : (1 + (k + k)) % 2 ≠ 0 := by omega
    simp [hval1, hno, hm]
  · have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hm : (1 + (2 * k + 1)) % 2 = 0 := by omega
    simp [hval1, ho, hm, hsqrt]

/-! ### 3. Graph state edge phase, norm, injectivity, and stabilizer code -/

section GraphStateBasics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The $\pm 1$ phase factor $(-1)^{|E(G[\{v \mid x_v = 1\}])|}$ of a graph state on basis
state `x`. -/
def graphPhase (G : SimpleGraph V) (x : V → ZMod 2) : ℂ :=
  let : DecidableRel G.Adj := Classical.decRel G.Adj
  ∏ e ∈ G.edgeFinset, if ∀ v ∈ e, x v = 1 then (-1 : ℂ) else 1

/-- Formula for `graphPhase` with an explicit `DecidableRel G.Adj`. -/
theorem graphPhase_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ZMod 2) :
    graphPhase G x = ∏ e ∈ G.edgeFinset, if ∀ v ∈ e, x v = 1 then (-1 : ℂ) else 1 := by
  simp only [graphPhase]
  refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
  ext e; simp

/-- `graphState G` amplitudes factor as `2^{-|V|/2} * graphPhase G x`. -/
theorem graphState_ofLp_eq_graphPhase (G : SimpleGraph V) (x : V → ZMod 2) :
    (graphState G).ofLp x = ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) * graphPhase G x := by
  classical
  rw [graphState_ofLp, graphPhase_eq]

/-- `graphPhase G 0 = 1`. -/
@[simp] theorem graphPhase_zero (G : SimpleGraph V) : graphPhase G 0 = 1 := by
  classical
  rw [graphPhase_eq]
  refine Finset.prod_eq_one fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hnot : ¬ ∀ v ∈ s(a, b), (0 : V → ZMod 2) v = 1 := fun hall ↦
      (by decide : (0 : ZMod 2) ≠ 1) (hall a (Sym2.mem_mk_left a b))
    rw [ite_eq_right hnot]

/-- `graphPhase G (Pi.single u 1) = 1` for every single-vertex indicator. -/
@[simp] theorem graphPhase_single (G : SimpleGraph V) (u : V) :
    graphPhase G (Pi.single u (1 : ZMod 2)) = 1 := by
  classical
  rw [graphPhase_eq]
  refine Finset.prod_eq_one fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeFinset.mp he
    have hne : a ≠ b := G.ne_of_adj hab
    have hnot : ¬ ∀ v ∈ s(a, b), (Pi.single u (1 : ZMod 2) : V → ZMod 2) v = 1 := by
      intro hall
      have ha : (Pi.single u (1 : ZMod 2) : V → ZMod 2) a = 1 := hall a (Sym2.mem_mk_left a b)
      have hb : (Pi.single u (1 : ZMod 2) : V → ZMod 2) b = 1 := hall b (Sym2.mem_mk_right a b)
      by_cases hau : a = u
      · subst hau
        rw [Pi.single_eq_of_ne hne.symm] at hb
        exact (by decide : (0 : ZMod 2) ≠ 1) hb
      · rw [Pi.single_eq_of_ne hau] at ha
        exact (by decide : (0 : ZMod 2) ≠ 1) ha
    rw [ite_eq_right hnot]

/-- `graphPhase G (Pi.single u 1 + Pi.single v 1)` equals `-1` if `G.Adj u v` and `1` otherwise
(for `u ≠ v`). -/
theorem graphPhase_pair (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) :
    graphPhase G ((Pi.single u (1 : ZMod 2) : V → ZMod 2) + Pi.single v 1) =
      if G.Adj u v then -1 else 1 := by
  rw [graphPhase_eq]
  let p : V → ZMod 2 := (Pi.single u (1 : ZMod 2) : V → ZMod 2) + Pi.single v 1
  have hterm : ∀ e ∈ G.edgeFinset,
      (if ∀ w ∈ e, p w = 1 then (-1 : ℂ) else 1) =
        if e = s(u, v) then -1 else 1 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj (G.mem_edgeFinset.mp he)
      have hiff : (∀ w ∈ s(a, b), p w = 1) ↔ s(a, b) = s(u, v) := by
        have hval : ∀ w : V, p w = 1 ↔ w = u ∨ w = v := by
          intro w
          simp only [p, Pi.add_apply]
          by_cases hwu : w = u
          · subst hwu; simp [Pi.single_eq_of_ne huv]
          · by_cases hwv : w = v
            · subst hwv; simp [Pi.single_eq_of_ne huv.symm]
            · simp [hwu, hwv]
        simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, hval, Sym2.eq_iff]
        constructor
        · rintro ⟨ha | ha, hb | hb⟩
          · exact (hab (ha.trans hb.symm)).elim
          · exact Or.inl ⟨ha, hb⟩
          · exact Or.inr ⟨ha, hb⟩
          · exact (hab (ha.trans hb.symm)).elim
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨Or.inl rfl, Or.inr rfl⟩
          · exact ⟨Or.inr rfl, Or.inl rfl⟩
      by_cases heq : s(a, b) = s(u, v)
      · rw [ite_eq_left (hiff.mpr heq), ite_eq_left heq]
      · rw [ite_eq_right (mt hiff.mp heq), ite_eq_right heq]
  rw [Finset.prod_congr rfl hterm, Finset.prod_ite_eq']
  simp [G.mem_edgeFinset]

/-- `graphPhase G x` always has value `1` or `-1`, hence squares to `1`. -/
@[simp] theorem graphPhase_mul_self (G : SimpleGraph V) (x : V → ZMod 2) :
    graphPhase G x * graphPhase G x = 1 := by
  classical
  rw [graphPhase_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun e _ ↦ ?_
  split_ifs <;> norm_num

/-- `graphPhase G x` is real, so `star (graphPhase G x) = graphPhase G x`. -/
@[simp] theorem star_graphPhase (G : SimpleGraph V) (x : V → ZMod 2) :
    star (graphPhase G x) = graphPhase G x := by
  classical
  rw [graphPhase_eq, star_prod]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

/-- `‖graphPhase G x‖ = 1`. -/
@[simp] theorem norm_graphPhase (G : SimpleGraph V) (x : V → ZMod 2) :
    ‖graphPhase G x‖ = 1 := by
  classical
  rw [graphPhase_eq, norm_prod]
  refine Finset.prod_eq_one fun e _ ↦ ?_
  split_ifs <;> norm_num

/-- Flipping coordinate `u` multiplies `graphPhase G x` by `(-1) ^ #{v ∈ N_G(u) | x v = 1}`. -/
theorem graphPhase_add_single (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ZMod 2) (u : V) :
    graphPhase G (x + (Pi.single u (1 : ZMod 2) : V → ZMod 2)) =
      ((-1 : ℂ) ^ (Finset.univ.filter fun v ↦ G.Adj u v ∧ x v = 1).card) * graphPhase G x := by
  rw [graphPhase_eq, graphPhase_eq]
  have hmul : ∀ e ∈ G.edgeFinset,
      (if ∀ w ∈ e, (x + (Pi.single u (1 : ZMod 2) : V → ZMod 2)) w = 1 then (-1 : ℂ) else 1) =
        (if u ∈ e ∧ ∀ w ∈ e, w ≠ u → x w = 1 then (-1 : ℂ) else 1) *
          (if ∀ w ∈ e, x w = 1 then (-1 : ℂ) else 1) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj (G.mem_edgeFinset.mp he)
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      by_cases hau : a = u
      · subst hau
        have hba : b ≠ a := hab.symm
        simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hba, add_zero, true_or, true_and, ne_eq, not_true_eq_false,
          IsEmpty.forall_iff, hba, not_false_eq_true, forall_const]
        rcases zmod2_cases (x a) with hxa | hxa <;> rcases zmod2_cases (x b) with hxb | hxb <;>
          simp [hxa, hxb, h01, h11]
      · by_cases hbu : b = u
        · subst hbu
          simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, Pi.add_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne hau, add_zero, or_true, true_and, ne_eq, hau, not_false_eq_true,
            forall_const, not_true_eq_false, IsEmpty.forall_iff, and_true]
          rcases zmod2_cases (x a) with hxa | hxa <;> rcases zmod2_cases (x b) with hxb | hxb <;>
            simp [hxa, hxb, h01, h11]
        · have hnot : u ∉ s(a, b) := by simp [Sym2.mem_iff, Ne.symm hau, Ne.symm hbu]
          simp only [hnot, false_and, ↓reduceIte, one_mul, Sym2.mem_iff, forall_eq_or_imp,
            forall_eq, Pi.add_apply, Pi.single_eq_of_ne hau, Pi.single_eq_of_ne hbu, add_zero]
  rw [Finset.prod_congr rfl hmul, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  refine Finset.card_bij (fun e _ ↦
      if h : ∃ v, e = s(u, v) then Classical.choose h else u) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.mem_edgeFinset] at he ⊢
    rcases he with ⟨hedge, hu_mem, hall⟩
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hu_mem
    have hex : ∃ v', s(u, v) = s(u, v') := ⟨v, rfl⟩
    rw [dite_eq_left hex]
    have hchoose := Classical.choose_spec hex
    have hv_eq : Classical.choose hex = v := by
      have hsym := Sym2.eq_iff.mp hchoose
      rcases hsym with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2.symm
      · exact h1.symm.trans h2.symm
    rw [hv_eq]
    have huv : G.Adj u v := hedge
    exact ⟨huv, hall v (Sym2.mem_mk_right u v) (G.ne_of_adj huv).symm⟩
  · intro e₁ he₁ e₂ he₂ heq
    simp only [Finset.mem_filter, G.mem_edgeFinset] at he₁ he₂
    obtain ⟨v₁, rfl⟩ := Sym2.mem_iff_exists.mp he₁.2.1
    obtain ⟨v₂, rfl⟩ := Sym2.mem_iff_exists.mp he₂.2.1
    have hex₁ : ∃ v', s(u, v₁) = s(u, v') := ⟨v₁, rfl⟩
    have hex₂ : ∃ v', s(u, v₂) = s(u, v') := ⟨v₂, rfl⟩
    simp only [dite_eq_left hex₁, dite_eq_left hex₂] at heq
    rw [Classical.choose_spec hex₁, heq, ← Classical.choose_spec hex₂]
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨s(u, v), ?_, ?_⟩
    · simp only [Finset.mem_filter, G.mem_edgeFinset, Sym2.mem_iff, true_or, true_and]
      refine ⟨hv.1, fun w hw hwu ↦ ?_⟩
      rcases hw with rfl | rfl
      · exact (hwu rfl).elim
      · exact hv.2
    · have hex : ∃ v', s(u, v) = s(u, v') := ⟨v, rfl⟩
      rw [dite_eq_left hex]
      have hsym := Sym2.eq_iff.mp (Classical.choose_spec hex)
      rcases hsym with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2.symm
      · exact h1.symm.trans h2.symm

/-- Every graph state has unit norm: `‖graphState G‖ = 1`. -/
theorem graphState_norm (G : SimpleGraph V) : ‖graphState G‖ = 1 := by
  have hsq : ‖graphState G‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : V → ZMod 2, ‖(graphState G).ofLp x‖ ^ 2 = (2 : ℝ)⁻¹ ^ Fintype.card V := by
      intro x
      rw [graphState_ofLp_eq_graphPhase, norm_mul, norm_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), norm_graphPhase, mul_one, ← pow_mul,
        mul_comm (Fintype.card V) 2, pow_mul, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
    push_cast
    rw [← mul_pow]
    norm_num
  nlinarith [norm_nonneg (graphState G)]

/-- Two graph states are equal up to a scalar multiple if and only if the scalar is `1` and the
graphs are equal. -/
theorem graphState_eq_smul_iff {G₁ G₂ : SimpleGraph V} {c : ℂ} :
    c • graphState G₁ = graphState G₂ ↔ c = 1 ∧ G₁ = G₂ := by
  classical
  constructor
  · intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp only [PiLp.smul_apply, smul_eq_mul, graphState_ofLp_eq_graphPhase, graphPhase_zero,
      mul_one] at h0
    have hnorm_ne : ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) ≠ 0 := by
      refine pow_ne_zero _ (inv_ne_zero ?_)
      exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
    have hc : c = 1 := by
      have : (c - 1) * ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) = 0 := by linear_combination h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hnorm_ne)
    refine ⟨hc, ?_⟩
    subst hc; rw [one_smul] at h
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · have hpair := congrFun (congrArg WithLp.ofLp h)
        ((Pi.single u (1 : ZMod 2) : V → ZMod 2) + Pi.single v 1)
      simp only [graphState_ofLp_eq_graphPhase] at hpair
      have hph := mul_left_cancel₀ hnorm_ne hpair
      rw [graphPhase_pair G₁ huv, graphPhase_pair G₂ huv] at hph
      by_cases h1 : G₁.Adj u v <;> by_cases h2 : G₂.Adj u v <;> simp [h1, h2] at hph ⊢
      · norm_num at hph
      · norm_num at hph
  · rintro ⟨rfl, rfl⟩; simp

/-- `graphState` is injective: `graphState G₁ = graphState G₂ → G₁ = G₂`. -/
theorem graphState_injective : Function.Injective (graphState (V := V)) := fun _ _ h ↦
  (graphState_eq_smul_iff (c := (1 : ℂ)).mp (by simpa using h)).2

/-- The $u$-th stabilizer generator $K_u^G = X_u \prod_{v \in N_G(u)} Z_v$ of `graphState G`. -/
def graphStabilizerGen (G : SimpleGraph V) (u : V) : PauliOp V :=
  let : DecidableRel G.Adj := Classical.decRel G.Adj
  ⟨0, Pi.single u 1, fun v ↦ if G.Adj u v then 1 else 0⟩

omit [Fintype V] in
/-- The `X`-component of `graphStabilizerGen G u` is the unit vector at `u`. -/
theorem graphStabilizerGen_xVec (G : SimpleGraph V) (u : V) :
    (graphStabilizerGen G u).xVec = Pi.single u 1 := by rfl

omit [Fintype V] in
/-- The `Z`-component of `graphStabilizerGen G u` is the neighborhood indicator of `u`. -/
theorem graphStabilizerGen_zVec (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (graphStabilizerGen G u).zVec v = if G.Adj u v then 1 else 0 := by
  simp only [graphStabilizerGen]
  by_cases h : G.Adj u v <;> simp [h]

omit [Fintype V] in
/-- `graphStabilizerGen G u` has phase `0`. -/
theorem graphStabilizerGen_phase (G : SimpleGraph V) (u : V) :
    (graphStabilizerGen G u).phase = 0 := by rfl

/-- Each generator $K_u^G$ stabilizes `graphState G`. -/
theorem graphStabilizerGen_toLin_graphState (G : SimpleGraph V) (u : V) :
    (graphStabilizerGen G u).toLin (graphState G) = graphState G := by
  classical
  ext y
  rw [PauliOp.toLin_def]
  change (∑ x : V → ZMod 2, (graphStabilizerGen G u).toMatrix y x * (graphState G).ofLp x) =
    (graphState G).ofLp y
  let eu : V → ZMod 2 := Pi.single u 1
  have hsingle : ∀ x : V → ZMod 2,
      (graphStabilizerGen G u).toMatrix y x =
        if y = x + eu then
          ∏ q : V, (-1 : ℂ) ^ ((if G.Adj u q then (1 : ZMod 2) else 0) * x q).val
        else 0 := by
    intro x
    rw [PauliOp.toMatrix_apply, graphStabilizerGen_phase, graphStabilizerGen_xVec]
    simp only [ZMod.val_zero, pow_zero, one_mul]
    by_cases h : y = x + eu
    · rw [ite_eq_left h, ite_eq_left h]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [graphStabilizerGen_zVec]
    · rw [ite_eq_right h, ite_eq_right h]
  simp_rw [hsingle]
  have hy_eq : ∀ x : V → ZMod 2, (y = x + eu) ↔ x = y + eu := by
    intro x
    constructor
    · intro h; ext q
      have hq := congrFun h q
      simp only [Pi.add_apply] at hq ⊢
      rw [hq, add_assoc]
      have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
      rw [h2, add_zero]
    · intro h; subst h; ext q
      simp only [Pi.add_apply, add_assoc]
      have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
      rw [h2, add_zero]
  rw [Finset.sum_eq_single (y + eu)]
  · rw [ite_eq_left ((hy_eq _).mpr rfl), graphState_ofLp_eq_graphPhase,
      graphState_ofLp_eq_graphPhase, graphPhase_add_single]
    have hprod :
        (∏ q : V, (-1 : ℂ) ^ ((if G.Adj u q then (1 : ZMod 2) else 0) * (y + eu) q).val) =
          (-1 : ℂ) ^ (Finset.univ.filter fun v ↦ G.Adj u v ∧ y v = 1).card := by
      have hterm : ∀ q : V,
          (-1 : ℂ) ^ ((if G.Adj u q then (1 : ZMod 2) else 0) * (y + eu) q).val =
            if G.Adj u q ∧ y q = 1 then (-1 : ℂ) else 1 := by
        intro q
        by_cases hadj : G.Adj u q
        · have hne : q ≠ u := (G.ne_of_adj hadj).symm
          have hqval : (y + eu) q = y q := by simp [eu, Pi.single_eq_of_ne hne]
          rw [ite_eq_left hadj, one_mul, hqval]
          rcases zmod2_cases (y q) with hy | hy <;> simp [hadj, hy, ZMod.val_one]
        · simp [hadj]
      simp_rw [hterm]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [hprod]
    have hsq : ((-1 : ℂ) ^ (Finset.univ.filter fun v ↦ G.Adj u v ∧ y v = 1).card) *
        ((-1 : ℂ) ^ (Finset.univ.filter fun v ↦ G.Adj u v ∧ y v = 1).card) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V * graphPhase G y) * hsq
  · intro x _ hx
    rw [ite_eq_right (mt (hy_eq x).mp hx), zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The maximal stabilizer code `graphStabilizerCode G` generated by $\{K_u^G : u \in V\}$. -/
def graphStabilizerCode (G : SimpleGraph V) : StabilizerCode V where
  stabilizer := Subgroup.closure (Set.range (graphStabilizerGen G))
  comm_stabilizer := by
    classical
    have hgen : ∀ u v : V, Commute (graphStabilizerGen G u) (graphStabilizerGen G v) := by
      intro u v
      rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
      simp only [PauliOp.symplecticVec_apply, graphStabilizerGen_xVec]
      have hterm : ∀ q : V,
          ((Pi.single u (1 : ZMod 2) : V → ZMod 2) q * (graphStabilizerGen G v).zVec q +
            (graphStabilizerGen G u).zVec q * (Pi.single v (1 : ZMod 2) : V → ZMod 2) q) =
            (if q = u then (if G.Adj v u then 1 else 0) else 0) +
              (if q = v then (if G.Adj u v then 1 else 0) else 0) := by
        intro q
        rw [graphStabilizerGen_zVec, graphStabilizerGen_zVec]
        by_cases hqu : q = u
        · subst hqu
          by_cases hqv : q = v
          · subst hqv; simp
          · simp [hqv]
        · by_cases hqv : q = v
          · subst hqv; simp [hqu]
          · simp [hqu, hqv]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, G.adj_comm v u]
      have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
      exact h2 _
    intro P Q hP hQ
    refine Subgroup.closure_induction (p := fun P _ ↦ Commute P Q) ?_ (Commute.one_left Q)
      (fun _ _ _ _ h1 h2 ↦ h1.mul_left h2) (fun _ _ h1 ↦ h1.inv_left) hP
    rintro _ ⟨u, rfl⟩
    refine Subgroup.closure_induction (p := fun Q _ ↦ Commute (graphStabilizerGen G u) Q) ?_
      (Commute.one_right _) (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2)
      (fun _ _ h1 ↦ h1.inv_right) hQ
    rintro _ ⟨v, rfl⟩
    exact hgen u v
  negOne_notMem := by
    intro hneg
    have hfix : ∀ P ∈ Subgroup.closure (Set.range (graphStabilizerGen G)),
        P.toLin (graphState G) = graphState G := by
      intro P hP
      refine Subgroup.closure_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [PauliOp.toLin_mul, LinearMap.comp_apply, hb, ha])
        (fun a _ ha ↦ ?_) hP
      · rintro _ ⟨u, rfl⟩; exact graphStabilizerGen_toLin_graphState G u
      · have hmul := LinearMap.congr_fun (PauliOp.toLin_mul a⁻¹ a) (graphState G)
        rw [inv_mul_cancel, PauliOp.toLin_one, LinearMap.id_apply, LinearMap.comp_apply, ha] at hmul
        exact hmul.symm
    have hneg_act := hfix PauliOp.negOne hneg
    have h0 := congrFun (congrArg WithLp.ofLp hneg_act) 0
    have hneg_mat : (PauliOp.negOne (ι := V)).toMatrix = (-1 : ℂ) • (1 : Matrix _ _ ℂ) := by
      ext y x
      rw [PauliOp.toMatrix_apply, PauliOp.phase_negOne, PauliOp.xVec_negOne, PauliOp.zVec_negOne]
      simp only [add_zero, Pi.zero_apply, zero_mul, ZMod.val_zero, pow_zero, Finset.prod_const_one,
        mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hI2 : (Complex.I : ℂ) ^ (2 : ZMod 4).val = -1 := by
        rw [show (2 : ZMod 4).val = 2 by decide, Complex.I_sq]
      rw [hI2]
      by_cases h : y = x <;> simp [h]
    have hneg_lin : (PauliOp.negOne (ι := V)).toLin (graphState G) = -(graphState G) := by
      rw [PauliOp.toLin_def, hneg_mat, map_smul]
      simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rw [hneg_lin] at hneg_act
    have hzero : graphState G = 0 := by
      have : (2 : ℂ) • graphState G = 0 := by
        rw [two_smul, ← sub_eq_zero]
        have h1 : graphState G + graphState G = 0 := by
          calc graphState G + graphState G = -(graphState G) + graphState G := by rw [hneg_act]
            _ = 0 := neg_add_cancel _
        simpa using h1
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    have hn := graphState_norm G
    rw [hzero, norm_zero] at hn
    norm_num at hn

/-- The stabilizer subgroup of `graphStabilizerCode G` is generated by `graphStabilizerGen G`. -/
theorem graphStabilizerCode_stabilizer_eq (G : SimpleGraph V) :
    (graphStabilizerCode G).stabilizer = Subgroup.closure (Set.range (graphStabilizerGen G)) := by
  rfl

/-- `graphState G` belongs to `(graphStabilizerCode G).codeSubspace`. -/
theorem graphState_mem_codeSubspace (G : SimpleGraph V) :
    graphState G ∈ (graphStabilizerCode G).codeSubspace := by
  rw [StabilizerCode.mem_codeSubspace_iff]
  intro P hP
  refine Subgroup.closure_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [PauliOp.toLin_mul, LinearMap.comp_apply, hb, ha])
    (fun a _ ha ↦ ?_) hP
  · rintro _ ⟨u, rfl⟩; exact graphStabilizerGen_toLin_graphState G u
  · have hmul := LinearMap.congr_fun (PauliOp.toLin_mul a⁻¹ a) (graphState G)
    rw [inv_mul_cancel, PauliOp.toLin_one, LinearMap.id_apply, LinearMap.comp_apply, ha] at hmul
    exact hmul.symm

/-- `graphStabilizerCode G` encodes `0` logical qubits (`finrank = |V|`). -/
theorem numLogicalQubits_graphStabilizerCode (G : SimpleGraph V) :
    (graphStabilizerCode G).numLogicalQubits = 0 := by
  rw [StabilizerCode.numLogicalQubits_def]
  have hle := (graphStabilizerCode G).finrank_symplecticSubspace_le_card
  have hge :
      Fintype.card V ≤ Module.finrank (ZMod 2) (graphStabilizerCode G).symplecticSubspace := by
    let f : V → (graphStabilizerCode G).symplecticSubspace :=
      fun u ↦ ⟨(graphStabilizerGen G u).symplecticVec,
        (StabilizerCode.mem_symplecticSubspace_iff).mpr
          ⟨graphStabilizerGen G u, Subgroup.subset_closure ⟨u, rfl⟩, rfl⟩⟩
    have hli : LinearIndependent (ZMod 2) f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc u
      have hu := congrArg (fun x : (graphStabilizerCode G).symplecticSubspace ↦ (x.1 u).1) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        Prod.fst_sum, Prod.smul_fst, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply,
        Prod.fst_zero, f, PauliOp.symplecticVec_apply, graphStabilizerGen_xVec] at hu
      rw [Finset.sum_eq_single u] at hu
      · simpa using hu
      · intro v _ hv; simp [Pi.single_eq_of_ne (Ne.symm hv)]
      · intro h; exact (h (Finset.mem_univ u)).elim
    simpa [Fintype.card_coe] using hli.fintype_card_le_finrank
  omega

/-- Every graph state is a stabilizer state. -/
theorem isStabilizerState_graphState (G : SimpleGraph V) :
    IsStabilizerState (graphState G) :=
  (isStabilizerState_iff _).mpr
    ⟨graphState_norm G, graphStabilizerCode G, numLogicalQubits_graphStabilizerCode G,
      graphState_mem_codeSubspace G⟩

/-! ### 4. Master $X(\alpha_S) Z(\theta_{S^c})$ formula, Proposition 1, and Appendix Lemmas 4–6 -/

/-- Exact coordinate action of a layer of $Z$-rotations on any vector. -/
theorem tensorLin_zRot_ofLp (θ : V → ℝ) (ψ : QubitHilbert V) (y : V → ZMod 2) :
    (tensorLin (fun v ↦ zRot (θ v)) ψ).ofLp y =
      (∏ v : V, if y v = 0 then 1 else Complex.exp (Complex.I * θ v)) * ψ.ofLp y := by
  rw [tensorLin_ofLp]
  rw [Finset.sum_eq_single y]
  · congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp [coe_zRot, zRotMat_apply]
  · intro x _ hxy
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hxy
    have hzero : (∏ w : V, (zRot (θ w) : Matrix (ZMod 2) (ZMod 2) ℂ) (y w) (x w)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by simp [coe_zRot, zRotMat_apply, Ne.symm hv])
    rw [hzero, zero_mul]
  · intro h; exact (h (Finset.mem_univ y)).elim

/-- **Appendix Lemma 4 (`lemma:angle_is_0`)**: If $\bigotimes_{v \in V} Z(\theta_v) |G\rangle$ is
also a graph state $|G'\rangle$, then for every $v \in V$, $\theta_v \equiv 0 \pmod{2\pi}$ and
$G' = G$. -/
theorem angle_is_zero (G G' : SimpleGraph V) (θ : V → ℝ)
    (h : tensorLin (fun v ↦ zRot (θ v)) (graphState G) = graphState G') :
    (∀ v : V, ∃ k : ℤ, θ v = 2 * Real.pi * k) ∧ G' = G := by
  have hnorm_ne : ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) ≠ 0 := by
    refine pow_ne_zero _ (inv_ne_zero ?_)
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have hexp : ∀ a : V, Complex.exp (Complex.I * θ a) = 1 := by
    intro a
    have ha := congrFun (congrArg WithLp.ofLp h) (Pi.single a (1 : ZMod 2))
    rw [tensorLin_zRot_ofLp, graphState_ofLp_eq_graphPhase, graphState_ofLp_eq_graphPhase,
      graphPhase_single, graphPhase_single, mul_one] at ha
    have hprod :
        (∏ v : V, if (Pi.single a (1 : ZMod 2) : V → ZMod 2) v = 0 then 1 else
          Complex.exp (Complex.I * θ v)) = Complex.exp (Complex.I * θ a) := by
      rw [Finset.prod_eq_single a]
      · simp
      · intro v _ hv; simp [Pi.single_eq_of_ne hv]
      · intro hm; exact (hm (Finset.mem_univ a)).elim
    rw [hprod] at ha
    have h1 : (Complex.exp (Complex.I * θ a) - 1) * ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) = 0 :=
      by linear_combination ha
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hnorm_ne)
  have hθ : ∀ v : V, ∃ k : ℤ, θ v = 2 * Real.pi * k := fun v ↦
    (cexp_I_eq_one_iff (θ v)).mp (hexp v)
  have hz1 : (fun v ↦ zRot (θ v)) = (fun _ ↦ 1) := by
    ext v i j
    simp only [coe_zRot, zRotMat_apply, OneMemClass.coe_one, Matrix.one_apply, hexp v]
    by_cases hij : i = j <;> by_cases hi : i = 0 <;> simp [hij, hi]
  rw [hz1, tensorLin_one, LinearMap.id_apply] at h
  exact ⟨hθ, (graphState_injective h).symm⟩

/-- **Master $X(\alpha_S) Z(\theta_{S^c})$ formula**: for any independent set `S` of `G` and
arbitrary angles `α, θ : V → ℝ`, applying $X(\alpha_u)$ on $u \in S$ and $Z(\theta_v)$ on
$v \in S^c$ multiplies $\langle y | G \rangle$ by
$\left(\prod_{v \in S^c, y_v = 1} e^{i\theta_v}\right)
 \left(\prod_{u \in S} e^{i\alpha_u \cdot \mathbf{1}_{\mathrm{Odd}(|N_G(u) \cap Y|)}}\right)$
where $Y = \{v \in S^c : y_v = 1\}$. -/
theorem tensorLin_xRot_zRot_graphState (G : SimpleGraph V) (S : Finset V)
    (hS : G.IsIndepSet (S : Set V)) (α θ : V → ℝ) (y : V → ZMod 2) :
    let : DecidableRel G.Adj := Classical.decRel G.Adj
    (tensorLin (fun v ↦ if v ∈ S then xRot (α v) else zRot (θ v)) (graphState G)).ofLp y =
      (∏ v ∈ Sᶜ, if y v = 0 then 1 else Complex.exp (Complex.I * θ v)) *
        (∏ u ∈ S,
          if Odd (Sᶜ.filter fun v ↦ G.Adj u v ∧ y v = 1).card then
            Complex.exp (Complex.I * α u)
          else 1) *
        (graphState G).ofLp y := by
  classical
  -- Split `graphPhase G x` into edges inside `Sᶜ` and edges between `S` and `Sᶜ`.
  have hphase_split : ∀ x : V → ZMod 2,
      graphPhase G x =
        (∏ e ∈ G.edgeFinset.filter (fun e ↦ ∀ w ∈ e, w ∉ S),
          if ∀ w ∈ e, x w = 1 then (-1 : ℂ) else 1) *
        (∏ u ∈ S, (-1 : ℂ) ^ ((x u).val * (Sᶜ.filter fun v ↦ G.Adj u v ∧ x v = 1).card)) := by
    intro x
    rw [graphPhase_eq, ← Finset.prod_filter_mul_prod_filter_not G.edgeFinset
      (fun e ↦ ∀ w ∈ e, w ∉ S)]
    congr 1
    -- Every edge with an endpoint in `S` has its other endpoint in `Sᶜ` since `S` is independent.
    have hsplit_u :
        (∏ e ∈ G.edgeFinset.filter (fun e ↦ ¬ ∀ w ∈ e, w ∉ S),
          if ∀ w ∈ e, x w = 1 then (-1 : ℂ) else 1) =
        ∏ u ∈ S, ∏ v ∈ Sᶜ.filter (fun v ↦ G.Adj u v),
          if x u = 1 ∧ x v = 1 then (-1 : ℂ) else 1 := by
      have hsigma :
          (∏ u ∈ S, ∏ v ∈ Sᶜ.filter (fun v ↦ G.Adj u v),
            if x u = 1 ∧ x v = 1 then (-1 : ℂ) else 1) =
          ∏ p ∈ S.sigma (fun u ↦ Sᶜ.filter (fun v ↦ G.Adj u v)),
            if x p.1 = 1 ∧ x p.2 = 1 then (-1 : ℂ) else 1 :=
        (Finset.prod_sigma S (fun u ↦ Sᶜ.filter (fun v ↦ G.Adj u v))
          (fun p ↦ if x p.1 = 1 ∧ x p.2 = 1 then (-1 : ℂ) else 1)).symm
      rw [hsigma]
      symm
      refine Finset.prod_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases p with ⟨u, v⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_compl] at hp
        simp only [Finset.mem_filter, G.mem_edgeFinset]
        exact ⟨hp.2.2, fun hall ↦ hall u (Sym2.mem_mk_left u v) hp.1⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases p₁ with ⟨u₁, v₁⟩; rcases p₂ with ⟨u₂, v₂⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_compl] at hp₁ hp₂
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (hp₁.2.1 hp₂.1).elim
      · intro e he
        simp only [Finset.mem_filter, G.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a b := he.1
          have hnot : ¬ (a ∉ S ∧ b ∉ S) := by
            intro h; exact he.2 fun w hw ↦ by
              rcases Sym2.mem_iff.mp hw with rfl | rfl <;> tauto
          by_cases ha : a ∈ S
          · have hb : b ∉ S := fun hb ↦ hS ha hb (G.ne_of_adj hadj) hadj
            exact ⟨⟨a, b⟩, by simp [Finset.mem_sigma, ha, hb, hadj], rfl⟩
          · have hb : b ∈ S := by tauto
            exact ⟨⟨b, a⟩, by simp [Finset.mem_sigma, ha, hb, hadj.symm], Sym2.eq_swap⟩
      · intro p _; simp [Sym2.mem_iff]
    rw [hsplit_u]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rcases zmod2_cases (x u) with h0 | h1
    · simp [h0]
    · simp only [h1, ZMod.val_one, one_mul, true_and]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 2; ext v; simp [and_assoc]
  -- Now evaluate `tensorLin` by restricting the sum to `x` agreeing with `y` on `Sᶜ`.
  rw [tensorLin_ofLp]
  have hzero_off : ∀ x : V → ZMod 2, (∃ v ∈ Sᶜ, x v ≠ y v) →
      (∏ v : V, ((if v ∈ S then xRot (α v) else zRot (θ v) :
        Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) (y v) (x v)) *
        (graphState G).ofLp x = 0 := by
    intro x ⟨v, hv, hne⟩
    have hvS : v ∉ S := Finset.mem_compl.mp hv
    have hprod0 : (∏ w : V, ((if w ∈ S then xRot (α w) else zRot (θ w) :
        Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) (y w) (x w)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by
        simp [hvS, coe_zRot, zRotMat_apply, Ne.symm hne])
    rw [hprod0, zero_mul]
  let equivSplit : (V → ZMod 2) ≃ ((↥S → ZMod 2) × (↥Sᶜ → ZMod 2)) :=
    { toFun := fun x ↦ (fun u ↦ x u.1, fun v ↦ x v.1)
      invFun := fun p w ↦ if h : w ∈ S then p.1 ⟨w, h⟩ else p.2 ⟨w, Finset.mem_compl.mpr h⟩
      left_inv := fun x ↦ by ext w; by_cases h : w ∈ S <;> simp [h]
      right_inv := fun p ↦ by
        ext ⟨w, hw⟩
        · simp [hw]
        · simp [Finset.mem_compl.mp hw] }
  rw [← Equiv.sum_comp equivSplit.symm, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single (fun v : ↥Sᶜ ↦ y v.1)]
  · -- Only `x_{Sᶜ} = y_{Sᶜ}` survives!
    set yC : ↥Sᶜ → ZMod 2 := fun v ↦ y v.1
    have hterm : ∀ xS : ↥S → ZMod 2,
        let x := equivSplit.symm (xS, yC)
        (∏ v : V, ((if v ∈ S then xRot (α v) else zRot (θ v) :
          Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) (y v) (x v)) *
          (graphState G).ofLp x =
        ((∏ v ∈ Sᶜ, if y v = 0 then 1 else Complex.exp (Complex.I * θ v)) *
          ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) *
          (∏ e ∈ G.edgeFinset.filter (fun e ↦ ∀ w ∈ e, w ∉ S),
            if ∀ w ∈ e, y w = 1 then (-1 : ℂ) else 1)) *
        (∏ u : ↥S, (xRot (α u.1) : Matrix (ZMod 2) (ZMod 2) ℂ) (y u.1) (xS u) *
          (-1 : ℂ) ^ ((xS u).val * (Sᶜ.filter fun v ↦ G.Adj u.1 v ∧ y v = 1).card)) := by
      intro xS
      dsimp only
      set x := equivSplit.symm (xS, yC)
      have hxS : ∀ u : ↥S, x u.1 = xS u := fun u ↦ by simp [x, equivSplit, u.2]
      have hxC : ∀ v ∈ Sᶜ, x v = y v := fun v hv ↦ by
        simp [x, equivSplit, Finset.mem_compl.mp hv, yC]
      rw [graphState_ofLp_eq_graphPhase, hphase_split x]
      rw [← Finset.prod_mul_prod_compl S]
      have hprodS :
          (∏ v ∈ S, ((if v ∈ S then xRot (α v) else zRot (θ v) :
            Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) (y v) (x v)) =
          ∏ u : ↥S, (xRot (α u.1) : Matrix (ZMod 2) (ZMod 2) ℂ) (y u.1) (xS u) := by
        rw [← Finset.prod_attach S]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        simp [u.2, hxS u]
      have hprodC :
          (∏ v ∈ Sᶜ, ((if v ∈ S then xRot (α v) else zRot (θ v) :
            Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) (y v) (x v)) =
          ∏ v ∈ Sᶜ, if y v = 0 then 1 else Complex.exp (Complex.I * θ v) := by
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        simp [Finset.mem_compl.mp hv, hxC v hv, coe_zRot, zRotMat_apply]
      have hedgeC :
          (∏ e ∈ G.edgeFinset.filter (fun e ↦ ∀ w ∈ e, w ∉ S),
            if ∀ w ∈ e, x w = 1 then (-1 : ℂ) else 1) =
          ∏ e ∈ G.edgeFinset.filter (fun e ↦ ∀ w ∈ e, w ∉ S),
            if ∀ w ∈ e, y w = 1 then (-1 : ℂ) else 1 := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hnotS := (Finset.mem_filter.mp he).2
        have hiff : (∀ w ∈ e, x w = 1) ↔ (∀ w ∈ e, y w = 1) :=
          ⟨fun h w hw ↦ (hxC w (Finset.mem_compl.mpr (hnotS w hw))).symm.trans (h w hw),
           fun h w hw ↦ (hxC w (Finset.mem_compl.mpr (hnotS w hw))).trans (h w hw)⟩
        by_cases hy : ∀ w ∈ e, y w = 1
        · rw [ite_eq_left (hiff.mpr hy), ite_eq_left hy]
        · rw [ite_eq_right (mt hiff.mp hy), ite_eq_right hy]
      have hphaseS :
          (∏ u ∈ S, (-1 : ℂ) ^ ((x u).val * (Sᶜ.filter fun v ↦ G.Adj u v ∧ x v = 1).card)) =
          ∏ u : ↥S, (-1 : ℂ) ^ ((xS u).val * (Sᶜ.filter fun v ↦ G.Adj u.1 v ∧ y v = 1).card) := by
        rw [← Finset.prod_attach S]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        rw [hxS u]
        congr 3; ext v; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hv, h1, h2⟩ ↦ ⟨hv, h1, (hxC v hv).symm.trans h2⟩,
               fun ⟨hv, h1, h2⟩ ↦ ⟨hv, h1, (hxC v hv).trans h2⟩⟩
      rw [hprodS, hprodC, hedgeC, hphaseS, Finset.prod_mul_distrib]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    have hps :
        (∑ xS : ↥S → ZMod 2, ∏ u : ↥S,
          (xRot (α u.1) : Matrix (ZMod 2) (ZMod 2) ℂ) (y u.1) (xS u) *
            (-1 : ℂ) ^ ((xS u).val * (Sᶜ.filter fun v ↦ G.Adj u.1 v ∧ y v = 1).card)) =
        ∏ u : ↥S, ∑ b : ZMod 2,
          (xRot (α u.1) : Matrix (ZMod 2) (ZMod 2) ℂ) (y u.1) b *
            (-1 : ℂ) ^ (b.val * (Sᶜ.filter fun v ↦ G.Adj u.1 v ∧ y v = 1).card) :=
      (Fintype.prod_sum fun (u : ↥S) (b : ZMod 2) ↦
        (xRot (α u.1) : Matrix (ZMod 2) (ZMod 2) ℂ) (y u.1) b *
          (-1 : ℂ) ^ (b.val * (Sᶜ.filter fun v ↦ G.Adj u.1 v ∧ y v = 1).card)).symm
    rw [hps]
    have hsum_u : ∀ u : ↥S,
        (∑ x : ZMod 2, (xRot (α u.1) : Matrix (ZMod 2) (ZMod 2) ℂ) (y u.1) x *
          (-1 : ℂ) ^ (x.val * (Sᶜ.filter fun v ↦ G.Adj u.1 v ∧ y v = 1).card)) =
        (-1 : ℂ) ^ ((y u.1).val * (Sᶜ.filter fun v ↦ G.Adj u.1 v ∧ y v = 1).card) *
          (if Odd (Sᶜ.filter fun v ↦ G.Adj u.1 v ∧ y v = 1).card then
            Complex.exp (Complex.I * α u.1) else 1) :=
      fun u ↦ xRot_sum_neg_one_pow (α u.1) (y u.1) _
    simp_rw [hsum_u]
    rw [Finset.prod_mul_distrib,
      Finset.prod_coe_sort S (fun u ↦ (-1 : ℂ) ^ ((y u).val *
        (Sᶜ.filter fun v ↦ G.Adj u v ∧ y v = 1).card)),
      Finset.prod_coe_sort S (fun u ↦ if Odd (Sᶜ.filter fun v ↦ G.Adj u v ∧ y v = 1).card then
        Complex.exp (Complex.I * α u) else 1)]
    rw [graphState_ofLp_eq_graphPhase, hphase_split y]
    ring
  · intro xC _ hxC
    refine Finset.sum_eq_zero fun xS _ ↦ hzero_off _ ?_
    obtain ⟨⟨v, hv⟩, hne⟩ := Function.ne_iff.mp hxC
    refine ⟨v, hv, ?_⟩
    simpa [equivSplit, Finset.mem_compl.mp hv] using hne
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Double counting of `∑ u ∈ S, (N(u) ∩ Y).card.choose k` over `k`-element subsets of `Y`. -/
lemma sum_choose_eq_sum_powersetCard (G : SimpleGraph V) [DecidableRel G.Adj]
    (S Y : Finset V) (k : ℕ) :
    ∑ u ∈ S, (Y.filter (G.Adj u)).card.choose k =
      ∑ T ∈ Y.powersetCard k, (S.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card := by
  have h1 : ∀ u ∈ S, (Y.filter (G.Adj u)).card.choose k =
      ((Y.powersetCard k).filter fun T ↦ ∀ v ∈ T, G.Adj u v).card := by
    intro u _
    rw [← Finset.card_powersetCard]
    congr 1; ext T
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
    exact ⟨fun ⟨hsub, hcard⟩ ↦ ⟨⟨fun v hv ↦ (hsub hv).1, hcard⟩, fun v hv ↦ (hsub hv).2⟩,
           fun ⟨⟨hsub, hcard⟩, hadj⟩ ↦ ⟨fun v hv ↦ ⟨hsub hv, hadj v hv⟩, hcard⟩⟩
  rw [Finset.sum_congr rfl h1]
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]

omit [Fintype V] [DecidableEq V] in
/-- Helper relating `Set.ncard` to `Finset.card` on finite types. -/
lemma ncard_common_eq_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u v : V) :
    Set.ncard {a ∈ (S : Set V) | G.Adj a u ∧ G.Adj a v} =
      (S.filter fun a ↦ G.Adj a u ∧ G.Adj a v).card := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext a; simp

omit [Fintype V] [DecidableEq V] in
/-- Helper relating triple common-neighbor `Set.ncard` to `Finset.card`. -/
lemma ncard_triple_eq_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u v w : V) :
    Set.ncard {a ∈ (S : Set V) | G.Adj a u ∧ G.Adj a v ∧ G.Adj a w} =
      (S.filter fun a ↦ G.Adj a u ∧ G.Adj a v ∧ G.Adj a w).card := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext a; simp

/-- **1-local complementation unitary**: for any independent set `A`,
$\bigotimes_{u \in A} X(\pi/2) \bigotimes_{v \in V \setminus A} Z(-\frac{\pi}{2}|N_G(v) \cap A|)
 |G\rangle = |G \star^1 A\rangle$. -/
theorem localCompSet_unitary (G : SimpleGraph V) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) :
    let : DecidableRel G.Adj := Classical.decRel G.Adj
    tensorLin (fun v ↦ if v ∈ A then xRot (Real.pi / 2)
      else zRot (-(Real.pi / 2) * ((A.filter (G.Adj v)).card : ℝ))) (graphState G) =
      graphState (localCompSet G (A : Set V)) := by
  classical
  ext y
  rw [tensorLin_xRot_zRot_graphState G A hA]
  rw [graphState_ofLp_eq_graphPhase, graphState_ofLp_eq_graphPhase]
  set Y := Aᶜ.filter fun v ↦ y v = 1
  -- Compute the product of exponentials on the LHS.
  have hprodZ :
      (∏ v ∈ Aᶜ, if y v = 0 then (1 : ℂ) else
        Complex.exp (Complex.I * ((-(Real.pi / 2) * ((A.filter (G.Adj v)).card : ℝ) : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (Real.pi / 2) *
        (- (∑ u ∈ A, ((Y.filter (G.Adj u)).card : ℤ) : ℤ) : ℂ)) := by
    have h1 :
        (∏ v ∈ Aᶜ, if y v = 0 then (1 : ℂ) else
          Complex.exp (Complex.I *
            ((-(Real.pi / 2) * ((A.filter (G.Adj v)).card : ℝ) : ℝ) : ℂ))) =
        ∏ v ∈ Y, Complex.exp (Complex.I * (Real.pi / 2) *
          (- ((A.filter (G.Adj v)).card : ℤ) : ℂ)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Aᶜ (fun v ↦ y v = 1)]
      have hnot : (∏ v ∈ Aᶜ.filter (fun v ↦ ¬ y v = 1),
          if y v = 0 then (1 : ℂ) else
            Complex.exp (Complex.I *
              ((-(Real.pi / 2) * ((A.filter (G.Adj v)).card : ℝ) : ℝ) : ℂ))) = 1 := by
        refine Finset.prod_eq_one fun v hv ↦ ?_
        have hnv : y v ≠ 1 := (Finset.mem_filter.mp hv).2
        have hv0 : y v = 0 := (zmod2_cases (y v)).resolve_right hnv
        simp [hv0]
      rw [hnot, mul_one]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hv1 : y v = 1 := (Finset.mem_filter.mp hv).2
      have hv0 : y v ≠ 0 := by rw [hv1]; decide
      rw [ite_eq_right hv0]; congr 1; push_cast; ring
    rw [h1, ← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    have hcnt : ∑ v ∈ Y, (A.filter (G.Adj v)).card = ∑ u ∈ A, (Y.filter (G.Adj u)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp [G.adj_comm v u]
    have hcast : (∑ v ∈ Y, (- ((A.filter (G.Adj v)).card : ℤ) : ℂ)) =
        (- ((∑ u ∈ A, (Y.filter (G.Adj u)).card : ℕ) : ℤ) : ℂ) := by
      rw [← hcnt]; simp [Finset.sum_neg_distrib]
    simpa [Int.cast_sum] using hcast
  have hprodX :
      (∏ u ∈ A, if Odd (Aᶜ.filter fun v ↦ G.Adj u v ∧ y v = 1).card then
          Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) else 1) =
      Complex.exp (Complex.I * (Real.pi / 2) *
        ((∑ u ∈ A, (((Y.filter (G.Adj u)).card % 2 : ℕ) : ℤ) : ℤ) : ℂ)) := by
    have h1 : ∀ u ∈ A,
        (if Odd (Aᶜ.filter fun v ↦ G.Adj u v ∧ y v = 1).card then
          Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) else 1) =
        Complex.exp (Complex.I * (Real.pi / 2) *
          ((((Y.filter (G.Adj u)).card % 2 : ℕ) : ℤ) : ℂ)) := by
      intro u _
      have heq : (Aᶜ.filter fun v ↦ G.Adj u v ∧ y v = 1) = Y.filter (G.Adj u) := by
        ext v; simp only [Finset.mem_filter, Y]; tauto
      rw [heq]
      rcases Nat.even_or_odd (Y.filter (G.Adj u)).card with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hno : ¬ Odd (Y.filter (G.Adj u)).card :=
          Nat.not_odd_iff_even.mpr ⟨k, hk⟩
        have hm : (Y.filter (G.Adj u)).card % 2 = 0 := by omega
        simp [hno, hm]
      · have ho : Odd (Y.filter (G.Adj u)).card := ⟨k, hk⟩
        have hm : (Y.filter (G.Adj u)).card % 2 = 1 := by omega
        simp [ho, hm]
    rw [Finset.prod_congr rfl h1, ← Complex.exp_sum, ← Finset.mul_sum]
    congr 2; simp [Int.cast_sum]
  rw [hprodZ, hprodX, ← Complex.exp_add, ← mul_add]
  have hexp_eq :
      Complex.exp (Complex.I * (Real.pi / 2) *
        ((-(∑ u ∈ A, ((Y.filter (G.Adj u)).card : ℤ) : ℤ) : ℂ) +
          ((∑ u ∈ A, (((Y.filter (G.Adj u)).card % 2 : ℕ) : ℤ) : ℤ) : ℂ))) =
      (-1 : ℂ) ^ (∑ T ∈ Y.powersetCard 2, (A.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card) := by
    have hdvd4 : (4 : ℤ) ∣
        ((∑ u ∈ A, (((Y.filter (G.Adj u)).card % 2 : ℕ) : ℤ)) -
          (∑ u ∈ A, ((Y.filter (G.Adj u)).card : ℤ)) -
          2 * (∑ u ∈ A, ((Y.filter (G.Adj u)).card.choose 2 : ℤ))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun u _ ↦ mod_two_sub_self_dvd_four _
    obtain ⟨q, hq⟩ := hdvd4
    have hsplit :
        Complex.I * (Real.pi / 2) *
          ((-(∑ u ∈ A, ((Y.filter (G.Adj u)).card : ℤ) : ℤ) : ℂ) +
            ((∑ u ∈ A, (((Y.filter (G.Adj u)).card % 2 : ℕ) : ℤ) : ℤ) : ℂ)) =
        Complex.I * ((q : ℝ) * (2 * Real.pi)) +
          Complex.I * (((∑ u ∈ A, (Y.filter (G.Adj u)).card.choose 2 : ℕ) : ℝ) * Real.pi) := by
      have hqC := congrArg (Int.cast (R := ℂ)) hq
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hqC
      have hc2 : ((∑ u ∈ A, ((Y.filter (G.Adj u)).card.choose 2 : ℤ) : ℤ) : ℂ) =
          ((∑ u ∈ A, (Y.filter (G.Adj u)).card.choose 2 : ℕ) : ℂ) := by
        simp [Int.cast_sum, Nat.cast_sum]
      rw [hc2] at hqC
      simp only [Complex.ofReal_intCast, Complex.ofReal_natCast]
      linear_combination (Complex.I * (Real.pi / 2)) * hqC
    rw [hsplit, Complex.exp_add, cexp_I_mul_int_mul_two_pi, one_mul, cexp_I_mul_nat_mul_pi,
      sum_choose_eq_sum_powersetCard]
  rw [hexp_eq]
  have hphase_ratio :
      (-1 : ℂ) ^ (∑ T ∈ Y.powersetCard 2, (A.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card) *
        graphPhase G y = graphPhase (localCompSet G (A : Set V)) y := by
    rw [graphPhase_eq, graphPhase_eq]
    have hpow :
        (-1 : ℂ) ^ (∑ T ∈ Y.powersetCard 2, (A.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card) =
        ∏ T ∈ Y.powersetCard 2,
          if Odd (A.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card then (-1 : ℂ) else 1 := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun T _ ↦ neg_one_pow_eq_ite_odd _
    have hG_all : ∀ H : SimpleGraph V, [DecidableRel H.Adj] →
        (∏ e ∈ H.edgeFinset, if ∀ v ∈ e, y v = 1 then (-1 : ℂ) else 1) =
        ∏ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag),
          if e ∈ H.edgeFinset ∧ ∀ v ∈ e, y v = 1 then (-1 : ℂ) else 1 := by
      intro H _
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag)
        (· ∈ H.edgeFinset)]
      have hsub : (Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag).filter (· ∈ H.edgeFinset) =
          H.edgeFinset := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        exact fun he ↦ H.not_isDiag_of_mem_edgeSet (H.mem_edgeFinset.mp he)
      have hnot : (∏ e ∈ (Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag).filter
          (· ∉ H.edgeFinset), if e ∈ H.edgeFinset ∧ ∀ v ∈ e, y v = 1 then (-1 : ℂ) else 1) = 1 :=
        Finset.prod_eq_one fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
      rw [hsub, hnot, mul_one]
      exact Finset.prod_congr rfl fun e he ↦ by simp [he]
    have hT_all :
        (∏ T ∈ Y.powersetCard 2,
          if Odd (A.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card then (-1 : ℂ) else 1) =
        ∏ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag),
          if (∀ v ∈ e, y v = 1) ∧
              Odd (A.filter fun u ↦ ∀ v ∈ e, G.Adj u v).card then (-1 : ℂ) else 1 := by
      symm
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag)
        (fun e ↦ ∀ v ∈ e, v ∈ Y)]
      have hnot : (∏ e ∈ (Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag).filter
          (fun e ↦ ¬ ∀ v ∈ e, v ∈ Y),
          if (∀ v ∈ e, y v = 1) ∧ Odd (A.filter fun u ↦ ∀ v ∈ e, G.Adj u v).card
          then (-1 : ℂ) else 1) = 1 := by
        refine Finset.prod_eq_one fun e he ↦ ?_
        have hnotY := (Finset.mem_filter.mp he).2
        by_cases hy1 : ∀ v ∈ e, y v = 1
        · have hexA : ∃ w ∈ e, w ∈ A := by
            push Not at hnotY
            obtain ⟨w, hwe, hwY⟩ := hnotY
            refine ⟨w, hwe, ?_⟩
            by_contra hwA
            exact hwY (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hwA, hy1 w hwe⟩)
          obtain ⟨w, hwe, hwA⟩ := hexA
          have hemp : (A.filter fun u ↦ ∀ v ∈ e, G.Adj u v) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro u hu
            have huA := (Finset.mem_filter.mp hu).1
            have hadj := (Finset.mem_filter.mp hu).2 w hwe
            exact hA huA hwA (G.ne_of_adj hadj) hadj
          rw [hemp, Finset.card_empty]
          simp [show ¬ Odd (0 : ℕ) by decide]
        · simp [hy1]
      rw [hnot, mul_one]
      refine Finset.prod_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        induction e using Sym2.ind with
        | _ a b =>
          rw [Finset.mem_powersetCard]
          have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using he.1
          refine ⟨fun w hw ↦ he.2 w (Sym2.mem_toFinset.mp hw), ?_⟩
          rw [Sym2.toFinset_mk_eq, Finset.card_pair hab]
      · intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        induction e₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            have h1 : a₁ ∈ s(a₂, b₂) := by
              rw [← Sym2.mem_toFinset, ← heq, Sym2.mem_toFinset]; exact Sym2.mem_mk_left _ _
            have h2 : b₁ ∈ s(a₂, b₂) := by
              rw [← Sym2.mem_toFinset, ← heq, Sym2.mem_toFinset]; exact Sym2.mem_mk_right _ _
            simp only [Sym2.mk_isDiag_iff] at he₁ he₂
            simp only [Sym2.mem_iff] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact (he₁.1 rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (he₁.1 rfl).elim
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT.2
        refine ⟨s(a, b), ?_, by simp [Sym2.toFinset_mk_eq]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff,
          Sym2.mem_iff, forall_eq_or_imp, forall_eq]
        exact ⟨hab, hT.1 (by simp), hT.1 (by simp)⟩
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        have hy1 : ∀ v ∈ e, y v = 1 := fun v hv ↦ (Finset.mem_filter.mp (he.2 v hv)).2
        have hset : (A.filter fun u ↦ ∀ v ∈ e, G.Adj u v) =
            A.filter fun u ↦ ∀ v ∈ e.toFinset, G.Adj u v := by
          ext u; simp [Sym2.mem_toFinset]
        refine if_congr ?_ rfl rfl
        rw [hset]; exact and_iff_right hy1
    rw [hpow, hT_all, hG_all G, hG_all (localCompSet G (A : Set V)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using he
      have hcard_eq : (A.filter fun u ↦ ∀ v ∈ s(a, b), G.Adj u v).card =
          Set.ncard {u ∈ (A : Set V) | G.Adj u a ∧ G.Adj u b} := by
        rw [ncard_common_eq_card G A a b]
        congr 1; ext u; simp [Sym2.mem_iff]
      rw [hcard_eq]
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, localCompSet_adj, hab,
        ne_eq, not_false_eq_true, true_and, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
        Finset.mem_coe]
      by_cases hyab : y a = 1 ∧ y b = 1
      · by_cases hadj : G.Adj a b <;>
          by_cases hodd : Odd (Set.ncard {u | u ∈ A ∧ G.Adj u a ∧ G.Adj u b}) <;>
          simp [hyab, hadj, hodd]
      · simp [hyab]
  linear_combination ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) * hphase_ratio

/-- **Local complementation unitary**:
$X(\frac{\pi}{2})_u Z(-\frac{\pi}{2})_{N_G(u)} |G\rangle = |G \star u\rangle$. -/
theorem localComp_unitary (G : SimpleGraph V) (u : V) :
    let : DecidableRel G.Adj := Classical.decRel G.Adj
    tensorLin (fun v ↦ if v = u then xRot (Real.pi / 2)
      else if G.Adj u v then zRot (-(Real.pi / 2)) else 1) (graphState G) =
      graphState (localComp G u) := by
  classical
  have hind : G.IsIndepSet (({u} : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact (hab (ha.trans hb.symm)).elim
  have h1 := localCompSet_unitary G {u} hind
  have hU : (fun v ↦ if v = u then xRot (Real.pi / 2)
      else if G.Adj u v then zRot (-(Real.pi / 2)) else 1) =
      (fun v ↦ if v ∈ ({u} : Finset V) then xRot (Real.pi / 2)
      else zRot (-(Real.pi / 2) * ((({u} : Finset V).filter (G.Adj v)).card : ℝ))) := by
    ext v
    by_cases hv : v = u
    · simp [hv]
    · simp only [Finset.mem_singleton, hv, ↓reduceIte]
      by_cases hadj : G.Adj u v
      · have hc : (({u} : Finset V).filter (G.Adj v)).card = 1 := by
          rw [Finset.filter_singleton, ite_eq_left hadj.symm, Finset.card_singleton]
        simp [hadj, hc]
      · have hc : (({u} : Finset V).filter (G.Adj v)).card = 0 := by
          rw [Finset.filter_singleton, ite_eq_right (fun h ↦ hadj h.symm), Finset.card_empty]
        simp [hadj, hc]
  have hG : localCompSet G (({u} : Finset V) : Set V) = localComp G u := by
    ext a b
    simp only [localCompSet_adj, localComp_adj, Finset.coe_singleton]
    have hset : Set.ncard {x ∈ ({u} : Set V) | G.Adj x a ∧ G.Adj x b} =
        if G.Adj u a ∧ G.Adj u b then 1 else 0 := by
      by_cases h : G.Adj u a ∧ G.Adj u b
      · have hs : {x ∈ ({u} : Set V) | G.Adj x a ∧ G.Adj x b} = {u} := by
          ext x; simp only [Set.mem_singleton_iff]
          exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hx ▸ h⟩⟩
        rw [hs, Set.ncard_singleton, ite_eq_left h]
      · have hs : {x ∈ ({u} : Set V) | G.Adj x a ∧ G.Adj x b} = ∅ := by
          ext x; simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨rfl, hx⟩; exact h hx
        rw [hs, Set.ncard_empty, ite_eq_right h]
    rw [hset]
    by_cases h : G.Adj u a ∧ G.Adj u b
    · simp [h, show Odd (1 : ℕ) by decide]
    · simp [h, show ¬ Odd (0 : ℕ) by decide]
  dsimp only at h1 ⊢
  rw [hU, h1, hG]

/-- Every local complementation implements an LC-equivalence on graph states. -/
theorem lcEquiv_of_localComp (G : SimpleGraph V) (u : V) :
    LCEquiv (graphState G) (graphState (localComp G u)) := by
  classical
  rw [lcEquiv_iff]
  refine ⟨0, fun v ↦ if v = u then xRot (Real.pi / 2)
      else if G.Adj u v then zRot (-(Real.pi / 2)) else 1, ?_, ?_⟩
  · intro v
    by_cases hv : v = u
    · simp [hv, xRot_pi_div_two_mem_clifford1]
    · by_cases hadj : G.Adj u v
      · simp only [hv, hadj, ↓reduceIte]
        simpa using zRot_int_mul_pi_div_two_mem_clifford1 (-1)
      · simp [hv, hadj, clifford1.one_mem]
  · simpa using localComp_unitary G u

/-- If two graphs are `LCRelated`, their graph states are `LCEquiv`. -/
theorem lcEquiv_of_lcRelated {G₁ G₂ : SimpleGraph V} (h : LCRelated G₁ G₂) :
    LCEquiv (graphState G₁) (graphState G₂) := by
  rw [lcRelated_iff] at h
  induction h with
  | refl => exact LCEquiv.refl _
  | tail _ hstep ih =>
    rcases hstep with ⟨u, rfl⟩
    exact ih.trans (lcEquiv_of_localComp _ u)

omit [Fintype V] [DecidableEq V] in
/-- Iterated local complementation on an independent set `A` equals `localCompSet G A`, so
`LCRelated G (localCompSet G A)`. -/
theorem lcRelated_localCompSet (G : SimpleGraph V) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) :
    LCRelated G (localCompSet G (A : Set V)) := by
  classical
  induction A using Finset.induction_on generalizing G with
  | empty => simp [LCRelated.refl]
  | @insert a s has ih =>
    have ha_ind : G.IsIndepSet (s : Set V) := fun x hx y hy ↦
      hA (by simp [hx]) (by simp [hy])
    have hs_ind' : (localComp G a).IsIndepSet (s : Set V) := by
      intro x hx y hy hxy hadj
      rw [localComp_adj] at hadj
      have hna_x : ¬ G.Adj a x := hA (by simp) (by simp [hx]) (fun h ↦ has (h ▸ hx))
      have hna_y : ¬ G.Adj a y := hA (by simp) (by simp [hy]) (fun h ↦ has (h ▸ hy))
      have hxy0 : ¬ G.Adj x y := ha_ind hx hy hxy
      simp [hna_x, hna_y, hxy0] at hadj
    have hstep := (LCRelated.localComp G a).trans (ih (localComp G a) hs_ind')
    have heq : localCompSet (localComp G a) (s : Set V) =
        localCompSet G ((insert a s : Finset V) : Set V) := by
      classical
      ext v w
      simp only [localCompSet_adj]
      by_cases hvw : v = w
      · subst hvw; simp
      · have hnbr : ∀ x ∈ s, (localComp G a).Adj x v ↔ G.Adj x v := by
          intro x hx
          have hna : ¬ G.Adj a x := hA (by simp) (by simp [hx]) (fun h ↦ has (h ▸ hx))
          simp only [localComp_adj, hna, false_and, iff_false, not_not]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩
        have hnbr_w : ∀ x ∈ s, (localComp G a).Adj x w ↔ G.Adj x w := by
          intro x hx
          have hna : ¬ G.Adj a x := hA (by simp) (by simp [hx]) (fun h ↦ has (h ▸ hx))
          simp only [localComp_adj, hna, false_and, iff_false, not_not]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩
        have hset1 : {x ∈ (s : Set V) | (localComp G a).Adj x v ∧ (localComp G a).Adj x w} =
            {x ∈ (s : Set V) | G.Adj x v ∧ G.Adj x w} := by
          ext x; simp only [Finset.mem_coe]
          exact ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨hx, (hnbr x hx).mp h1, (hnbr_w x hx).mp h2⟩,
                 fun ⟨hx, h1, h2⟩ ↦ ⟨hx, (hnbr x hx).mpr h1, (hnbr_w x hx).mpr h2⟩⟩
        rw [hset1, ncard_common_eq_card G s v w, ncard_common_eq_card G (insert a s) v w,
          localComp_adj, Finset.filter_insert]
        by_cases ha : G.Adj a v ∧ G.Adj a w
        · rw [ite_eq_left ha, Finset.card_insert_of_notMem (by simp [has])]
          simp only [hvw, ne_eq, not_false_eq_true, true_and, ha, iff_true, Nat.odd_add_one]
          tauto
        · rw [ite_eq_right ha]
          simp only [hvw, ne_eq, not_false_eq_true, true_and, ha, iff_false, not_not]
    rwa [heq] at hstep

end GraphStateBasics

end Papers.arxiv_2603_25219

end
