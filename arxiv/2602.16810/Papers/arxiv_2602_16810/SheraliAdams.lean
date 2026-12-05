module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Fleming, Anna Gal, Deniz Imrek,
   Christophe Marciot, "Separations above TFNP from Sherali-Adams Lower Bounds",
   arXiv:2602.16810, https://arxiv.org/abs/2602.16810. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2602_16810.QuerySearch
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unary Sherali-Adams, `Σ₂`-Weakening, and Pseudo-Expectation Duality

This module formalizes Section 3 of `arXiv:2602.16810`:
* `Σ₂`-weakenings (`def:weakening`, `Main.tex:415-418`),
* polynomial encodings of conjuncts, conical juntas, and DNFs in multilinear arithmetic
  (`Main.tex:508-523`),
* unary Sherali-Adams (`uSA`) and `Σ₂-uSA` refutations (`def:uSAproofsyst`, `Main.tex:524-536`),
* degree-`d` pseudo-expectations and `Σ₂`-pseudo-expectations (`def:pseudoexp`, `Main.tex:547-555`),
* **Lemma 3.4 (`lem:PESigma2`, `Main.tex:559-571`)**: LP/Farkas duality between degree-`d`
  `Σ₂`-pseudo-expectations and degree-`d` `Σ₂-uSA` refutations, including the uniform
  pseudo-expectation working simultaneously for all weakenings.

## Main definitions

* `termToMvPoly`, `ConicalJunta`, `juntaToMvPoly`, `dnfToMvPoly`, `termsDeg`, `MultilinearEq`.
* `IsWeakening`, `IsSigma2Weakening`.
* `USARefutation`, `Sigma2USARefutation`, `HasDegreeUSA`, `HasDegreeSigma2USA`.
* `PseudoExpectation`, `Sigma2PseudoExpectation`, `UniformSigma2PseudoExpectation`.

## Main results

* `multilinear_eq_zero_of_eval_eq_zero`: uniqueness of multilinear polynomials on `{0, 1}^V`.
* `exists_pseudoExpectation_iff_not_hasDegreeUSA`: exact Farkas duality for standard `uSA`.
* `lem_PESigma2` and `lem_PESigma2_uniform`: Lemma 3.4 (`Main.tex:559-561`).
-/

public section

namespace Papers.arxiv_2602_16810

open Cslib Cslib.BitString Cslib.Logic.PL MvPolynomial

variable {V : Type*}

/-! ### Polynomial Encoding of Conjuncts, Conical Juntas, and DNFs -/

/-- A conical junta is a finite sum of conjuncts (`Main.tex:510`), represented as a list of terms
with multiplicity. -/
abbrev ConicalJunta (V : Type*) : Type _ :=
  List (Term V)

/-- Polynomial `t(x) = ∏_{x_i ∈ Vars^+(t)} x_i ∏_{x_j ∈ Vars^-(t)} (1 - x_j)` associated to a
conjunct `t` (`Main.tex:508`). -/
noncomputable def termToMvPoly (t : Term V) : MvPolynomial V ℝ :=
  (t.map fun l => if l.2 then MvPolynomial.X l.1 else 1 - MvPolynomial.X l.1).prod

/-- Evaluating `termToMvPoly t` on a Boolean point `x` equals `bitVal ℝ (t.eval x)`. -/
@[simp] theorem eval_termToMvPoly (t : Term V) (x : V → Bool) :
    MvPolynomial.eval (bitPoint x) (termToMvPoly t) = bitVal ℝ (t.eval x) := by
  induction t with
  | nil => simp [termToMvPoly]
  | cons l t ih =>
    simp only [termToMvPoly, List.map_cons, List.prod_cons, map_mul, Term.eval_cons,
      Literal.eval] at ih ⊢
    rw [ih]
    cases hx : x l.1 <;> cases hl : l.2 <;> simp [bitPoint, bitVal, hx]

/-- Polynomial associated to a conical junta `𝒥 = ∑_i t_i`. -/
noncomputable def juntaToMvPoly (J : ConicalJunta V) : MvPolynomial V ℝ :=
  (J.map termToMvPoly).sum

/-- `juntaToMvPoly` of the empty conical junta is `0`. -/
@[simp] theorem juntaToMvPoly_nil : juntaToMvPoly ([] : ConicalJunta V) = 0 := by
  simp [juntaToMvPoly]

/-- `juntaToMvPoly` distributes over `List.cons`. -/
@[simp] theorem juntaToMvPoly_cons (t : Term V) (J : ConicalJunta V) :
    juntaToMvPoly (t :: J) = termToMvPoly t + juntaToMvPoly J := by
  simp [juntaToMvPoly]

/-- `juntaToMvPoly` distributes over `List.append`. -/
@[simp] theorem juntaToMvPoly_append (J₁ J₂ : ConicalJunta V) :
    juntaToMvPoly (J₁ ++ J₂) = juntaToMvPoly J₁ + juntaToMvPoly J₂ := by
  simp [juntaToMvPoly]

/-- Evaluating `juntaToMvPoly J` on a Boolean point `x` sums the Boolean evaluations of its
terms. -/
@[simp] theorem eval_juntaToMvPoly (J : ConicalJunta V) (x : V → Bool) :
    MvPolynomial.eval (bitPoint x) (juntaToMvPoly J) =
      (J.map fun t => bitVal ℝ (t.eval x)).sum := by
  induction J with
  | nil => simp [juntaToMvPoly]
  | cons t J ih =>
    simp only [juntaToMvPoly, List.map_cons, List.sum_cons, map_add, eval_termToMvPoly] at ih ⊢
    rw [ih]

/-- Polynomial `D(x) = ∑_{t ∈ D} t(x) - 1` associated to a DNF `D` (`eq:poly`, `Main.tex:515`). -/
noncomputable def dnfToMvPoly (D : DNF V) : MvPolynomial V ℝ :=
  juntaToMvPoly D - 1

/-- Algebraic decomposition of `dnfToMvPoly` into its conical-junta part minus `1`. -/
theorem dnfToMvPoly_eq (D : DNF V) : dnfToMvPoly D = juntaToMvPoly D - 1 := by
  simp [dnfToMvPoly]

/-- Evaluating `dnfToMvPoly D` at a Boolean point `x`. -/
@[simp] theorem eval_dnfToMvPoly (D : DNF V) (x : V → Bool) :
    MvPolynomial.eval (bitPoint x) (dnfToMvPoly D) =
      (D.map fun t => bitVal ℝ (t.eval x)).sum - 1 := by
  simp [dnfToMvPoly]

/-- A DNF `D` evaluates to `true` on `x` iff its polynomial satisfies `D(x) ≥ 0`
(`Main.tex:519`). -/
theorem eval_dnfToMvPoly_nonneg_iff (D : DNF V) (x : V → Bool) :
    0 ≤ MvPolynomial.eval (bitPoint x) (dnfToMvPoly D) ↔ D.eval x = true := by
  rw [eval_dnfToMvPoly, sub_nonneg, DNF.eval_eq_true_iff]
  have hnonneg : ∀ K : List (Term V), 0 ≤ (K.map fun u => bitVal ℝ (u.eval x)).sum := by
    intro K
    induction K with
    | nil => simp
    | cons u K ihK =>
      simp only [List.map_cons, List.sum_cons]
      have : 0 ≤ bitVal ℝ (u.eval x) := by cases u.eval x <;> simp [bitVal]
      linarith
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    have hzero : (D.map fun t => bitVal ℝ (t.eval x)).sum = 0 := by
      have hall : ∀ t ∈ D, bitVal ℝ (t.eval x) = 0 := fun t ht => by
        cases hv : t.eval x
        · simp [bitVal]
        · exact (hnone t ht hv).elim
      clear h hnone
      induction D with
      | nil => simp
      | cons t L ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [hall t List.mem_cons_self, ih (fun s hs => hall s (List.mem_cons_of_mem _ hs)),
          zero_add]
    linarith
  · rintro ⟨t, ht, htx⟩
    induction D with
    | nil => simp at ht
    | cons s L ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ht with rfl | htL
      · have h1 : bitVal ℝ (t.eval x) = 1 := by simp [htx, bitVal]
        have h2 := hnonneg L
        linarith
      · have h1 : 0 ≤ bitVal ℝ (s.eval x) := by cases s.eval x <;> simp [bitVal]
        have h2 := ih htL
        linarith

/-- Degree of a conical junta or DNF: `max_{t ∈ L} t.length` (`Main.tex:517`). -/
def termsDeg (L : List (Term V)) : ℕ :=
  L.foldl (fun m t => max m t.length) 0

private theorem foldl_max_le_iff (L : List (Term V)) (init d : ℕ) :
    L.foldl (fun m t => max m t.length) init ≤ d ↔ init ≤ d ∧ ∀ t ∈ L, t.length ≤ d := by
  induction L generalizing init with
  | nil => simp
  | cons t L ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

/-- `termsDeg L ≤ d` iff every term in `L` has length at most `d`. -/
theorem termsDeg_le_iff (L : List (Term V)) (d : ℕ) :
    termsDeg L ≤ d ↔ ∀ t ∈ L, t.length ≤ d := by
  simpa [termsDeg] using foldl_max_le_iff L 0 d

/-- Every term in `L` has length at most `termsDeg L`. -/
theorem length_le_termsDeg {L : List (Term V)} {t : Term V} (ht : t ∈ L) :
    t.length ≤ termsDeg L :=
  (termsDeg_le_iff L (termsDeg L)).mp le_rfl t ht

/-- Product of two conical juntas (distributing conjunction over sums of terms). -/
def juntaMul (J₁ J₂ : ConicalJunta V) : ConicalJunta V :=
  J₁.flatMap fun t₁ => J₂.map fun t₂ => t₁ ++ t₂

/-- `juntaMul` with an empty left factor is empty. -/
@[simp] theorem juntaMul_nil (J₂ : ConicalJunta V) : juntaMul ([] : ConicalJunta V) J₂ = [] := by
  simp [juntaMul]

/-- `juntaMul` distributes over `List.cons` on the left. -/
theorem juntaMul_cons (t₁ : Term V) (J₁ J₂ : ConicalJunta V) :
    juntaMul (t₁ :: J₁) J₂ = (J₂.map fun t₂ => t₁ ++ t₂) ++ juntaMul J₁ J₂ := by
  simp [juntaMul]

/-- Membership characterization for `juntaMul`. -/
theorem mem_juntaMul_iff {J₁ J₂ : ConicalJunta V} {t : Term V} :
    t ∈ juntaMul J₁ J₂ ↔ ∃ t₁ ∈ J₁, ∃ t₂ ∈ J₂, t₁ ++ t₂ = t := by
  simp [juntaMul]

/-- `termToMvPoly (t₁ ++ t₂) = termToMvPoly t₁ * termToMvPoly t₂`. -/
theorem termToMvPoly_append (t₁ t₂ : Term V) :
    termToMvPoly (t₁ ++ t₂) = termToMvPoly t₁ * termToMvPoly t₂ := by
  simp [termToMvPoly, List.map_append, List.prod_append]

/-- `juntaToMvPoly (juntaMul J₁ J₂) = juntaToMvPoly J₁ * juntaToMvPoly J₂`. -/
theorem juntaToMvPoly_mul (J₁ J₂ : ConicalJunta V) :
    juntaToMvPoly (juntaMul J₁ J₂) = juntaToMvPoly J₁ * juntaToMvPoly J₂ := by
  induction J₁ with
  | nil => simp [juntaMul, juntaToMvPoly]
  | cons t₁ J₁ ih =>
    simp only [juntaMul, List.flatMap_cons, juntaToMvPoly, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, add_mul] at ih ⊢
    rw [ih]
    congr 1
    clear ih
    induction J₂ with
    | nil => simp
    | cons t₂ J₂ ih₂ =>
      simp only [List.map_cons, List.sum_cons, mul_add, termToMvPoly_append] at ih₂ ⊢
      rw [ih₂]

/-- Every term of `juntaMul J₁ J₂` has length at most `termsDeg J₁ + termsDeg J₂`. -/
theorem termsDeg_juntaMul_le (J₁ J₂ : ConicalJunta V) :
    termsDeg (juntaMul J₁ J₂) ≤ termsDeg J₁ + termsDeg J₂ := by
  rw [termsDeg_le_iff]
  intro t ht
  simp only [juntaMul, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
  rw [List.length_append]
  exact Nat.add_le_add (length_le_termsDeg ht₁) (length_le_termsDeg ht₂)

/-! ### Multilinear Arithmetic (`x_i^2 = x_i`) -/

/-- Two polynomials are equal in multilinear arithmetic (`Main.tex:523, 1166`) iff they agree at
every point of the Boolean cube `{0, 1}^V`. -/
@[expose] def MultilinearEq (p q : MvPolynomial V ℝ) : Prop :=
  ∀ x : V → Bool, MvPolynomial.eval (bitPoint x) p = MvPolynomial.eval (bitPoint x) q

/-- Uniqueness of multilinear polynomials on `{0, 1}^V`: a polynomial of individual degree at most
`1` that vanishes at every point of the Boolean cube is identically zero. -/
theorem multilinear_eq_zero_of_eval_eq_zero
    {p : MvPolynomial V ℝ} (hml : p ∈ MvPolynomial.restrictDegree V ℝ 1)
    (hz : ∀ x : V → Bool, MvPolynomial.eval (bitPoint x) p = 0) : p = 0 := by
  classical
  by_contra hne
  have hsup : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨m, hm, hmin⟩ := p.support.exists_min_image (fun s : V →₀ ℕ => s.support.card) hsup
  let x : V → Bool := fun i => decide (i ∈ m.support)
  have h0 := hz x
  rw [MvPolynomial.eval_eq] at h0
  have hterm : ∀ m' ∈ p.support,
      p.coeff m' * (∏ i ∈ m'.support, bitPoint (R := ℝ) x i ^ m' i) =
        if m' = m then p.coeff m else 0 := by
    intro m' hm'
    have hdeg' : ∀ i, m' i ≤ 1 := (MvPolynomial.mem_restrictDegree _ _ _).mp hml m' hm'
    have hdegm : ∀ i, m i ≤ 1 := (MvPolynomial.mem_restrictDegree _ _ _).mp hml m hm
    by_cases hsub : m'.support ⊆ m.support
    · have hcard_ge : m.support.card ≤ m'.support.card := hmin m' hm'
      have hsup_eq : m'.support = m.support := Finset.eq_of_subset_of_card_le hsub hcard_ge
      have hmeq : m' = m := by
        ext i
        by_cases hi : i ∈ m.support
        · have hi' : i ∈ m'.support := hsup_eq ▸ hi
          have h1 : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          have h2 : 1 ≤ m' i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi')
          have := hdegm i; have := hdeg' i; omega
        · have hi' : i ∉ m'.support := hsup_eq ▸ hi
          rw [Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hi']
      rw [hmeq]
      simp only [ite_true]
      have hprod : ∏ i ∈ m.support, bitPoint (R := ℝ) x i ^ m i = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hxi : x i = true := decide_eq_true hi
          simp [bitPoint, bitVal, hxi]
      rw [hprod, mul_one]
    · have hneq : m' ≠ m := fun h => hsub (h ▸ Finset.Subset.refl _)
      simp only [hneq, ite_false]
      obtain ⟨i, hi', him⟩ := Finset.not_subset.mp hsub
      have hi_pos : m' i ≠ 0 := Finsupp.mem_support_iff.mp hi'
      have hxi : x i = false := decide_eq_false him
      have hbit : bitPoint (R := ℝ) x i = 0 := by simp [bitPoint, bitVal, hxi]
      have hprod : ∏ j ∈ m'.support, bitPoint (R := ℝ) x j ^ m' j = 0 :=
        Finset.prod_eq_zero hi' (by rw [hbit, zero_pow hi_pos])
      rw [hprod, mul_zero]
  have hsum_eq : ∑ d ∈ p.support, p.coeff d * ∏ i ∈ d.support, bitPoint (R := ℝ) x i ^ d i = 0 := by
    simpa [Finsupp.prod] using h0
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' p.support m] at hsum_eq
  simp only [hm, ite_true] at hsum_eq
  exact (MvPolynomial.mem_support_iff.mp hm) hsum_eq

/-- A linear map `L : MvPolynomial V ℝ →ₗ[ℝ] ℝ` that vanishes on `(X i ^ 2 - X i) * p` agrees on
any two polynomials that are equal in multilinear arithmetic. -/
theorem linearMap_eq_of_multilinearEq [Finite V]
    (L : MvPolynomial V ℝ →ₗ[ℝ] ℝ)
    (hbool : ∀ (i : V) (r : MvPolynomial V ℝ), L ((X i ^ 2 - X i) * r) = 0)
    {p q : MvPolynomial V ℝ} (heq : MultilinearEq p q) : L p = L q := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hpow : ∀ (i : V) (k : ℕ) (r : MvPolynomial V ℝ),
      L (X i ^ (k + 1) * r) = L (X i * r) := by
    intro i k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      have hdiff : X i ^ (k + 2) * r - X i ^ (k + 1) * r =
          (X i ^ 2 - X i) * (X i ^ k * r) := by ring
      have h0 : L (X i ^ (k + 2) * r) - L (X i ^ (k + 1) * r) = 0 := by
        rw [← map_sub, hdiff, hbool]
      rw [sub_eq_zero.mp h0, ih]
  have hgen : ∀ (m₀ : V →₀ ℕ) (r : MvPolynomial V ℝ),
      L (MvPolynomial.monomial m₀ 1 * r) = L ((∏ j ∈ m₀.support, X j) * r) := by
    intro m₀
    induction m₀ using Finsupp.induction with
    | zero => intro r; simp
    | @single_add j t m₁ hj ht ih₁ =>
      intro r
      have hsup₁ : (Finsupp.single j t + m₁).support = insert j m₁.support := by
        ext u
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
        by_cases huj : u = j
        · subst huj; simp [ht]
        · simp [huj]
      rw [hsup₁, Finset.prod_insert hj]
      have hl : MvPolynomial.monomial (Finsupp.single j t + m₁) 1 * r =
          X j ^ t * (MvPolynomial.monomial m₁ 1 * r) := by
        rw [X_pow_eq_monomial, ← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hl]
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
      rw [hpow j t', mul_left_comm, ih₁ (X j * r)]
      congr 1; ring
  have hmon : ∀ (m : V →₀ ℕ) (c : ℝ),
      L (MvPolynomial.monomial m c) = L (C c * ∏ i ∈ m.support, X i) := by
    intro m c
    have h1 : MvPolynomial.monomial m c = MvPolynomial.monomial m 1 * C c := by
      rw [mul_comm, C_mul_monomial, mul_one]
    rw [h1, hgen m (C c), mul_comm]
  have hprod_eq : ∀ S : Finset V,
      (∏ j ∈ S, (X j : MvPolynomial V ℝ)) =
        MvPolynomial.monomial (Finsupp.indicator S fun _ _ => 1) 1 := by
    intro S
    induction S using Finset.induction with
    | empty =>
      have : (Finsupp.indicator (∅ : Finset V) fun _ _ => (1 : ℕ)) = 0 := by
        ext u; simp [Finsupp.indicator_apply]
      rw [this, Finset.prod_empty, MvPolynomial.monomial_zero']
      rfl
    | @insert j S hj ihS =>
      rw [Finset.prod_insert hj, ihS, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (fun m => MvPolynomial.monomial m (1 : ℝ)) ?_
      ext u
      by_cases huj : u = j
      · subst huj
        simp [Finsupp.indicator_apply, hj]
      · simp [Finsupp.indicator_apply, huj]
  have hml_eq : ∀ r : MvPolynomial V ℝ,
      L r = L (multilinearExtension fun x => MvPolynomial.eval (bitPoint x) r) := by
    intro r
    let r' : MvPolynomial V ℝ :=
      ∑ m ∈ r.support, C (r.coeff m) * ∏ i ∈ m.support, X i
    have hLr : L r = L r' := by
      conv_lhs => rw [r.as_sum]
      simp only [r', map_sum]
      exact Finset.sum_congr rfl fun m _ => hmon m (r.coeff m)
    have hr'_ml : r' ∈ MvPolynomial.restrictDegree V ℝ 1 := by
      refine Submodule.sum_mem _ fun m _ => ?_
      rw [C_mul']
      refine Submodule.smul_mem _ _ ?_
      rw [MvPolynomial.mem_restrictDegree]
      intro s hs i
      rw [hprod_eq m.support, MvPolynomial.support_monomial] at hs
      split_ifs at hs with h1
      · simp at hs
      · rw [Finset.mem_singleton.mp hs]
        by_cases hi : i ∈ m.support <;> simp [Finsupp.indicator_apply, hi]
    have heval : ∀ x : V → Bool, MvPolynomial.eval (bitPoint x) r' =
        MvPolynomial.eval (bitPoint x) r := by
      intro x
      conv_rhs => rw [r.as_sum]
      simp only [r', map_sum, map_mul, eval_C, map_prod, eval_X, eval_monomial]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      rw [Finsupp.prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
      exact (bitVal_pow (x i) hne).symm
    have hdiff_zero : r' - multilinearExtension (fun x => MvPolynomial.eval (bitPoint x) r) = 0 :=
      multilinear_eq_zero_of_eval_eq_zero
        (Submodule.sub_mem _ hr'_ml (multilinearExtension_mem_restrictDegree _))
        (fun x => by simp [heval x, eval_multilinearExtension])
    rw [hLr, sub_eq_zero.mp hdiff_zero]
  rw [hml_eq p, hml_eq q]
  congr 1
  congr 1
  funext x
  exact heq x

/-! ### `Σ₂`-Weakenings (`def:weakening`) and Unary Sherali-Adams (`def:uSAproofsyst`) -/

/-- A DNF `D'` is a weakening of `D` if `D(x) → D'(x)` for all Boolean inputs `x`
(`Main.tex:415-418`). -/
@[expose] def IsWeakening (D D' : DNF V) : Prop :=
  ∀ x : V → Bool, D.eval x = true → D'.eval x = true

/-- A collection of DNFs `F'` is a `Σ₂`-weakening of `F` if every `D' ∈ F'` weakens some `D ∈ F`
(`Main.tex:415-418`). -/
@[expose] def IsSigma2Weakening (F F' : List (DNF V)) : Prop :=
  ∀ D' ∈ F', ∃ D ∈ F, IsWeakening D D'

/-- A unary Sherali-Adams (`uSA`) refutation of a collection of DNFs `F`: conical juntas `𝒥_i` and
`𝒥` satisfying `∑_i D_i 𝒥_i + 𝒥 = -1` in multilinear arithmetic (`Main.tex:524-536`). -/
structure USARefutation (F : List (DNF V)) where
  /-- Conical junta multiplier `𝒥_i` for each axiom `D_i ∈ F`. -/
  juntas : Fin F.length → ConicalJunta V
  /-- Nonnegative remainder conical junta `𝒥`. -/
  extra : ConicalJunta V
  /-- The multilinear polynomial identity `∑_i D_i 𝒥_i + 𝒥 = -1`. -/
  eq_neg_one : MultilinearEq
    ((∑ i : Fin F.length, dnfToMvPoly (F.get i) * juntaToMvPoly (juntas i)) +
      juntaToMvPoly extra) (-1)

/-- Degree of a `uSA` refutation: maximum of `deg(D_i) + deg(s)` over `s ∈ 𝒥_i` and `deg(r)` over
`r ∈ 𝒥` (`Main.tex:532`). -/
def USARefutation.deg {F : List (DNF V)} (P : USARefutation F) : ℕ :=
  max (Finset.univ.sup fun i : Fin F.length =>
        (P.juntas i).foldl (fun m s => max m (termsDeg (F.get i) + s.length)) 0)
    (termsDeg P.extra)

private theorem foldl_add_max_le_iff (L : List (Term V)) (a init d : ℕ) :
    L.foldl (fun m s => max m (a + s.length)) init ≤ d ↔ init ≤ d ∧ ∀ s ∈ L, a + s.length ≤ d := by
  induction L generalizing init with
  | nil => simp
  | cons s L ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

/-- Characterization of `P.deg ≤ d`. -/
theorem USARefutation.deg_le_iff {F : List (DNF V)} (P : USARefutation F) (d : ℕ) :
    P.deg ≤ d ↔
      (∀ i : Fin F.length, ∀ s ∈ P.juntas i, termsDeg (F.get i) + s.length ≤ d) ∧
      (∀ r ∈ P.extra, r.length ≤ d) := by
  simp only [deg, max_le_iff, Finset.sup_le_iff, Finset.mem_univ, true_implies,
    foldl_add_max_le_iff, Nat.zero_le, true_and, termsDeg_le_iff]

/-- Size of a `uSA` refutation: number of conjunct occurrences in `D_i 𝒥_i` and `𝒥` (plus `1`). -/
@[expose] def USARefutation.size {F : List (DNF V)} (P : USARefutation F) : ℕ :=
  (∑ i : Fin F.length, ((F.get i).length + 1) * (P.juntas i).length) + P.extra.length + 1

/-- Complexity `deg(P) + log(size(P))` of a `uSA` refutation (`Main.tex:535`). -/
@[expose] def USARefutation.complexity {F : List (DNF V)} (P : USARefutation F) : ℕ :=
  P.deg + logLen P.size

/-- `F` admits a degree-`d` `uSA` refutation. -/
@[expose] def HasDegreeUSA (F : List (DNF V)) (d : ℕ) : Prop :=
  ∃ P : USARefutation F, P.deg ≤ d

/-- A `Σ₂-uSA` refutation of `F`: a `Σ₂`-weakening `F'` of `F` together with a `uSA` refutation
of `F'` (`def:uSAproofsyst`, `Main.tex:524-536`). -/
structure Sigma2USARefutation (F : List (DNF V)) where
  /-- The `Σ₂`-weakening `F'` of `F`. -/
  weakening : List (DNF V)
  /-- Proof that `F'` is a `Σ₂`-weakening of `F`. -/
  isWeakening : IsSigma2Weakening F weakening
  /-- The underlying `uSA` refutation of `F'`. -/
  refutation : USARefutation weakening

/-- Degree of a `Σ₂-uSA` refutation. -/
@[expose] def Sigma2USARefutation.deg {F : List (DNF V)} (P : Sigma2USARefutation F) : ℕ :=
  P.refutation.deg

/-- Size of a `Σ₂-uSA` refutation. -/
@[expose] def Sigma2USARefutation.size {F : List (DNF V)} (P : Sigma2USARefutation F) : ℕ :=
  P.refutation.size

/-- Complexity `deg(P) + log(size(P))` of a `Σ₂-uSA` refutation. -/
@[expose] def Sigma2USARefutation.complexity {F : List (DNF V)} (P : Sigma2USARefutation F) : ℕ :=
  P.refutation.complexity

/-- `P.deg ≤ P.complexity` for any `Σ₂-uSA` refutation. -/
theorem Sigma2USARefutation.deg_le_complexity {F : List (DNF V)} (P : Sigma2USARefutation F) :
    P.deg ≤ P.complexity :=
  Nat.le_add_right _ _

/-- `logLen P.size ≤ P.complexity` for any `Σ₂-uSA` refutation. -/
theorem Sigma2USARefutation.logLen_size_le_complexity {F : List (DNF V)}
    (P : Sigma2USARefutation F) : logLen P.size ≤ P.complexity :=
  Nat.le_add_left _ _

/-- `F` admits a degree-`d` `Σ₂-uSA` refutation. -/
@[expose] def HasDegreeSigma2USA (F : List (DNF V)) (d : ℕ) : Prop :=
  ∃ P : Sigma2USARefutation F, P.deg ≤ d

/-! ### Pseudo-Expectations (`def:pseudoexp`) -/

/-- A degree-`d` pseudo-expectation for a collection of DNFs `F` (`def:pseudoexp`,
`Main.tex:547-555`): a linear map `𝔼̃ : ℝ[x] → ℝ` in multilinear arithmetic satisfying `𝔼̃[1] = 1`,
`𝔼̃[𝒥] ≥ 0` for `deg(𝒥) ≤ d`, and `𝔼̃[D_i 𝒥] ≥ 0` for `D_i ∈ F` and `deg(D_i 𝒥) ≤ d`. -/
structure PseudoExpectation (F : List (DNF V)) (d : ℕ) where
  /-- The linear functional `𝔼̃ : ℝ[x] → ℝ`. -/
  toLinearMap : MvPolynomial V ℝ →ₗ[ℝ] ℝ
  /-- Multilinear arithmetic: `𝔼̃[(x_i² - x_i) p] = 0`. -/
  vanishes_bool : ∀ (i : V) (p : MvPolynomial V ℝ),
    toLinearMap ((MvPolynomial.X i ^ 2 - MvPolynomial.X i) * p) = 0
  /-- Normalization: `𝔼̃[1] = 1`. -/
  map_one : toLinearMap 1 = 1
  /-- Nonnegativity on conical juntas of degree at most `d`. -/
  map_junta_nonneg : ∀ J : ConicalJunta V, termsDeg J ≤ d → 0 ≤ toLinearMap (juntaToMvPoly J)
  /-- Nonnegativity on `D_i 𝒥` for `D_i ∈ F` and `deg(D_i 𝒥) ≤ d`. -/
  map_axiom_mul_nonneg : ∀ D ∈ F, ∀ J : ConicalJunta V,
    (∀ s ∈ J, termsDeg D + s.length ≤ d) →
    0 ≤ toLinearMap (dnfToMvPoly D * juntaToMvPoly J)

/-- A degree-`d` `Σ₂`-pseudo-expectation for `F`: a family `{𝔼̃_G}` of degree-`d`
pseudo-expectations, one for every `Σ₂`-weakening `G` of `F` (`Main.tex:554`). -/
structure Sigma2PseudoExpectation (F : List (DNF V)) (d : ℕ) where
  /-- Degree-`d` pseudo-expectation for each `Σ₂`-weakening `G` of `F`. -/
  forWeakening : ∀ G : List (DNF V), IsSigma2Weakening F G → PseudoExpectation G d

/-- A single degree-`d` pseudo-expectation working simultaneously for all weakenings of `F`
(`Main.tex:560`). -/
structure UniformSigma2PseudoExpectation (F : List (DNF V)) (d : ℕ) where
  /-- The uniform linear functional `𝔼̃ : ℝ[x] → ℝ`. -/
  toLinearMap : MvPolynomial V ℝ →ₗ[ℝ] ℝ
  /-- Multilinear arithmetic: `𝔼̃[(x_i² - x_i) p] = 0`. -/
  vanishes_bool : ∀ (i : V) (p : MvPolynomial V ℝ),
    toLinearMap ((MvPolynomial.X i ^ 2 - MvPolynomial.X i) * p) = 0
  /-- Normalization: `𝔼̃[1] = 1`. -/
  map_one : toLinearMap 1 = 1
  /-- Nonnegativity on conical juntas of degree at most `d`. -/
  map_junta_nonneg : ∀ J : ConicalJunta V, termsDeg J ≤ d → 0 ≤ toLinearMap (juntaToMvPoly J)
  /-- Nonnegativity on `D' 𝒥` for every weakening `D'` of any `D ∈ F` with `deg(D' 𝒥) ≤ d`. -/
  map_weakening_mul_nonneg : ∀ D ∈ F, ∀ D' : DNF V, IsWeakening D D' → ∀ J : ConicalJunta V,
    (∀ s ∈ J, termsDeg D' + s.length ≤ d) →
    0 ≤ toLinearMap (dnfToMvPoly D' * juntaToMvPoly J)

/-- Any uniform `Σ₂`-pseudo-expectation restricts to a `Sigma2PseudoExpectation`. -/
def UniformSigma2PseudoExpectation.toSigma2 {F : List (DNF V)} {d : ℕ}
    (E : UniformSigma2PseudoExpectation F d) : Sigma2PseudoExpectation F d where
  forWeakening G hG :=
    { toLinearMap := E.toLinearMap
      vanishes_bool := E.vanishes_bool
      map_one := E.map_one
      map_junta_nonneg := E.map_junta_nonneg
      map_axiom_mul_nonneg := fun D' hD' J hJ => by
        obtain ⟨D, hD, hW⟩ := hG D' hD'
        exact E.map_weakening_mul_nonneg D hD D' hW J hJ }

/-! ### Soundness & Farkas Duality (`lem:PESigma2`, `Main.tex:559-571`) -/

/-- Forward (soundness) direction: a degree-`d` pseudo-expectation rules out any degree-`d` `uSA`
refutation. -/
theorem PseudoExpectation.not_hasDegreeUSA [Finite V]
    {F : List (DNF V)} {d : ℕ} (E : PseudoExpectation F d) : ¬ HasDegreeUSA F d := by
  rintro ⟨P, hdeg⟩
  rw [USARefutation.deg_le_iff] at hdeg
  have hEq : E.toLinearMap
      ((∑ i : Fin F.length, dnfToMvPoly (F.get i) * juntaToMvPoly (P.juntas i)) +
        juntaToMvPoly P.extra) = E.toLinearMap (-1) :=
    linearMap_eq_of_multilinearEq E.toLinearMap E.vanishes_bool P.eq_neg_one
  rw [map_add, map_sum, map_neg, E.map_one] at hEq
  have h1 : 0 ≤ ∑ i : Fin F.length,
      E.toLinearMap (dnfToMvPoly (F.get i) * juntaToMvPoly (P.juntas i)) :=
    Finset.sum_nonneg fun i _ =>
      E.map_axiom_mul_nonneg (F.get i) (List.get_mem F i) (P.juntas i) (hdeg.1 i)
  have h2 : 0 ≤ E.toLinearMap (juntaToMvPoly P.extra) :=
    E.map_junta_nonneg P.extra ((termsDeg_le_iff P.extra d).mpr hdeg.2)
  linarith

section FarkasDuality

/-- Canonical representation of a consistent conjunct of degree at most `d`: a disjoint pair
`(P, N)` of positive and negative variable sets with `|P| + |N| ≤ d`. -/
private abbrev CanonTerm (V : Type*) (d : ℕ) : Type _ :=
  { p : Finset V × Finset V // Disjoint p.1 p.2 ∧ p.1.card + p.2.card ≤ d }

/-- Convert a canonical conjunct back to a `Term V` of length `|P| + |N|`. -/
private noncomputable def canonToTerm {d : ℕ} (c : CanonTerm V d) : Term V :=
  c.1.1.toList.map (fun v => (v, true)) ++ c.1.2.toList.map (fun v => (v, false))

private theorem canonToTerm_length {d : ℕ} (c : CanonTerm V d) :
    (canonToTerm c).length = c.1.1.card + c.1.2.card := by
  simp [canonToTerm, List.length_append, List.length_map, Finset.length_toList]

private theorem canonToTerm_eval {d : ℕ} (c : CanonTerm V d) (x : V → Bool) :
    (canonToTerm c).eval x = true ↔ (∀ v ∈ c.1.1, x v = true) ∧ (∀ v ∈ c.1.2, x v = false) := by
  rw [Term.eval_eq_true_iff]
  simp only [canonToTerm, List.mem_append, List.mem_map, Finset.mem_toList]
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · exact h (v, true) (Or.inl ⟨v, hv, rfl⟩)
    · exact h (v, false) (Or.inr ⟨v, hv, rfl⟩)
  · rintro ⟨hP, hN⟩ l (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact hP v hv
    · exact hN v hv

/-- Positive variables appearing in a term `t`. -/
private def termPos [DecidableEq V] (t : Term V) : Finset V :=
  (t.filter fun l => l.2).map Prod.fst |>.toFinset

/-- Negative variables appearing in a term `t`. -/
private def termNeg [DecidableEq V] (t : Term V) : Finset V :=
  (t.filter fun l => !l.2).map Prod.fst |>.toFinset

private theorem termPos_card_add_termNeg_card_le [DecidableEq V] (t : Term V) :
    (termPos t).card + (termNeg t).card ≤ t.length := by
  have h1 : (termPos t).card ≤ (t.filter fun l => l.2).length :=
    (List.toFinset_card_le _).trans (by simp)
  have h2 : (termNeg t).card ≤ (t.filter fun l => !l.2).length :=
    (List.toFinset_card_le _).trans (by simp)
  have hsplit : (t.filter fun l => l.2).length + (t.filter fun l => !l.2).length = t.length := by
    clear h1 h2
    induction t with
    | nil => simp
    | cons l t ih =>
      cases h : l.2 <;> simp [h] <;> omega
  omega

private theorem term_eval_eq_false_of_not_disjoint [DecidableEq V] {t : Term V}
    (hnd : ¬ Disjoint (termPos t) (termNeg t)) (x : V → Bool) : t.eval x = false := by
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨v, hvP, hvN⟩ := hnd
  simp only [termPos, termNeg, List.mem_toFinset, List.mem_map, List.mem_filter] at hvP hvN
  obtain ⟨⟨v1, b1⟩, ⟨hm1, hb1⟩, heqv1⟩ := hvP
  obtain ⟨⟨v2, b2⟩, ⟨hm2, hb2⟩, heqv2⟩ := hvN
  simp only at heqv1 heqv2
  subst heqv1; subst heqv2
  have hb1' : b1 = true := hb1
  have hb2' : b2 = false := by cases b2 <;> simp_all
  subst hb1'; subst hb2'
  cases ht : t.eval x
  · rfl
  · rw [Term.eval_eq_true_iff] at ht
    have h1 := ht (v2, true) hm1
    have h2 := ht (v2, false) hm2
    simp only at h1 h2
    rw [h1] at h2
    exact (Bool.false_ne_true h2.symm).elim

private theorem term_eval_iff_pos_neg [DecidableEq V] (t : Term V) (x : V → Bool) :
    t.eval x = true ↔ (∀ v ∈ termPos t, x v = true) ∧ (∀ v ∈ termNeg t, x v = false) := by
  rw [Term.eval_eq_true_iff]
  simp only [termPos, termNeg, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro _ ⟨⟨v, b⟩, ⟨hm, hb⟩, rfl⟩
      have hb' : b = true := hb
      subst hb'
      exact h (v, true) hm
    · rintro _ ⟨⟨v, b⟩, ⟨hm, hb⟩, rfl⟩
      have hb' : b = false := by cases b <;> simp_all
      subst hb'
      exact h (v, false) hm
  · rintro ⟨hP, hN⟩ ⟨v, b⟩ hm
    cases b
    · exact hN v ⟨(v, false), ⟨hm, rfl⟩, rfl⟩
    · exact hP v ⟨(v, true), ⟨hm, rfl⟩, rfl⟩

/-- Normalize a consistent term of length `≤ d` into a `CanonTerm V d`. -/
private def termToCanon [DecidableEq V] {d : ℕ} (t : Term V) (ht : t.length ≤ d)
    (hdisj : Disjoint (termPos t) (termNeg t)) : CanonTerm V d :=
  ⟨(termPos t, termNeg t), hdisj, (termPos_card_add_termNeg_card_le t).trans ht⟩

private theorem eval_canonToTerm_termToCanon [DecidableEq V] {d : ℕ} (t : Term V)
    (ht : t.length ≤ d) (hdisj : Disjoint (termPos t) (termNeg t)) (x : V → Bool) :
    (canonToTerm (termToCanon t ht hdisj)).eval x = t.eval x := by
  rw [Bool.eq_iff_iff, canonToTerm_eval, term_eval_iff_pos_neg]
  rfl

/-- Column index type for the Sherali-Adams LP matrix of `F` at degree `d`. -/
private abbrev SACol (F : List (DNF V)) (d : ℕ) : Type _ :=
  (Σ i : Fin F.length, { c : CanonTerm V d // termsDeg (F.get i) + (c.1.1.card + c.1.2.card) ≤ d })
    ⊕ CanonTerm V d

/-- Rational evaluation of a DNF at `x : V → Bool`. -/
private def dnfEvalRat (D : DNF V) (x : V → Bool) : ℚ :=
  (D.map fun t => bitVal ℚ (t.eval x)).sum - 1

private theorem dnfEvalRat_cast (D : DNF V) (x : V → Bool) :
    (dnfEvalRat D x : ℝ) = MvPolynomial.eval (bitPoint x) (dnfToMvPoly D) := by
  rw [eval_dnfToMvPoly, dnfEvalRat]
  push_cast
  congr 1
  induction D with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    congr 1
    cases t.eval x <;> simp [bitVal]

/-- The Sherali-Adams LP constraint matrix `A : Matrix (V → Bool) (SACol F d) ℚ`. -/
private noncomputable def saMatrix (F : List (DNF V)) (d : ℕ) :
    Matrix (V → Bool) (SACol F d) ℚ :=
  fun x col =>
    match col with
    | .inl ⟨i, ⟨c, _⟩⟩ => dnfEvalRat (F.get i) x * bitVal ℚ ((canonToTerm c).eval x)
    | .inr c => bitVal ℚ ((canonToTerm c).eval x)

/-- Clearing denominators turns a rational nonnegative solution of `saMatrix F d *ᵥ w = -1` into
a genuine unary Sherali-Adams refutation of degree at most `d`. -/
private theorem hasDegreeUSA_of_rat_sol [Fintype V] [DecidableEq V] {F : List (DNF V)} {d : ℕ}
    (w : SACol F d → ℚ) (hw : 0 ≤ w)
    (heq : Matrix.mulVec (saMatrix F d) w = fun _ => (-1 : ℚ)) : HasDegreeUSA F d := by
  let M : ℕ := ∏ col : SACol F d, (w col).den
  have hM_pos : 0 < M := Finset.prod_pos fun col _ => (w col).den_pos
  have hmul_int : ∀ col : SACol F d, ∃ k : ℕ, (M : ℚ) * w col = (k : ℚ) := by
    intro col
    have hdvd : (w col).den ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ col)
    obtain ⟨q, hq⟩ := hdvd
    have hnum_nonneg : 0 ≤ (w col).num := Rat.num_nonneg.mpr (hw col)
    refine ⟨q * (w col).num.toNat, ?_⟩
    have hnum_eq : ((w col).num.toNat : ℚ) = ((w col).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
    have hden_ne : ((w col).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (w col).den_nz
    calc (M : ℚ) * w col
        = ((w col).den : ℚ) * (q : ℚ) * (((w col).num : ℚ) / ((w col).den : ℚ)) := by
          rw [hq, Nat.cast_mul, Rat.num_div_den]
      _ = (q : ℚ) * ((w col).num : ℚ) := by field_simp [hden_ne]
      _ = ((q * (w col).num.toNat : ℕ) : ℚ) := by rw [Nat.cast_mul, hnum_eq]
  choose k hk using hmul_int
  let juntas : Fin F.length → ConicalJunta V := fun i =>
    (Finset.univ : Finset { c : CanonTerm V d //
        termsDeg (F.get i) + (c.1.1.card + c.1.2.card) ≤ d }).toList.flatMap fun sc =>
      List.replicate (k (.inl ⟨i, sc⟩)) (canonToTerm sc.1)
  let extra : ConicalJunta V :=
    List.replicate (M - 1) [] ++
      (Finset.univ : Finset (CanonTerm V d)).toList.flatMap fun c =>
        List.replicate (k (.inr c)) (canonToTerm c)
  have hflat_eval : ∀ {α : Type _} [Fintype α] (g : α → ℕ) (h : α → Term V) (x : V → Bool),
      (((Finset.univ : Finset α).toList.flatMap fun a =>
          List.replicate (g a) (h a)).map fun t => bitVal ℝ (t.eval x)).sum =
        ∑ a : α, (g a : ℝ) * bitVal ℝ ((h a).eval x) := by
    intro α _ g h x
    have hgen : ∀ (L : List α),
        ((L.flatMap fun a => List.replicate (g a) (h a)).map
          fun t => bitVal ℝ (t.eval x)).sum =
          (L.map fun a => (g a : ℝ) * bitVal ℝ ((h a).eval x)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a L ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
          List.sum_replicate, nsmul_eq_mul, List.map_cons, List.sum_cons, ih]
    rw [hgen _, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  have hEq : MultilinearEq
      ((∑ i : Fin F.length, dnfToMvPoly (F.get i) * juntaToMvPoly (juntas i)) +
        juntaToMvPoly extra) (-1) := by
    intro x
    have hx := congrFun heq x
    simp only [Matrix.mulVec, dotProduct] at hx
    have hxR : (∑ col : SACol F d,
        ((saMatrix F d x col : ℚ) : ℝ) * ((w col : ℚ) : ℝ)) = (-1 : ℝ) := by
      have hcast := congrArg (Rat.cast (K := ℝ)) hx
      simpa using hcast
    have hMmul : (∑ col : SACol F d,
        ((saMatrix F d x col : ℚ) : ℝ) * (k col : ℝ)) = -(M : ℝ) := by
      have h1 : (M : ℝ) * (∑ col : SACol F d,
          ((saMatrix F d x col : ℚ) : ℝ) * ((w col : ℚ) : ℝ)) = -(M : ℝ) := by
        rw [hxR]; ring
      rw [Finset.mul_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun col _ => ?_
      have hkR : (M : ℝ) * (w col : ℝ) = (k col : ℝ) := by
        exact_mod_cast hk col
      calc ((saMatrix F d x col : ℚ) : ℝ) * (k col : ℝ)
          = ((saMatrix F d x col : ℚ) : ℝ) * ((M : ℝ) * (w col : ℝ)) := by rw [hkR]
        _ = (M : ℝ) * (((saMatrix F d x col : ℚ) : ℝ) * (w col : ℝ)) := by ring
    simp only [map_add, map_sum, map_mul, eval_juntaToMvPoly, map_neg, map_one]
    have hextra_eval : (extra.map fun t => bitVal ℝ (t.eval x)).sum =
        ((M - 1 : ℕ) : ℝ) + ∑ c : CanonTerm V d,
          (k (.inr c) : ℝ) * bitVal ℝ ((canonToTerm c).eval x) := by
      simp only [extra, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
        nsmul_eq_mul, Term.eval_nil, bitVal_true, mul_one]
      congr 1
      exact hflat_eval (fun c => k (.inr c)) canonToTerm x
    have hj_eval : ∀ i : Fin F.length,
        ((juntas i).map fun t => bitVal ℝ (t.eval x)).sum =
          ∑ sc : { c : CanonTerm V d // termsDeg (F.get i) + (c.1.1.card + c.1.2.card) ≤ d },
            (k (.inl ⟨i, sc⟩) : ℝ) * bitVal ℝ ((canonToTerm sc.1).eval x) := fun i =>
      hflat_eval _ _ x
    rw [hextra_eval]
    simp_rw [hj_eval]
    have hsum_split : (∑ col : SACol F d, ((saMatrix F d x col : ℚ) : ℝ) * (k col : ℝ)) =
        (∑ i : Fin F.length, MvPolynomial.eval (bitPoint x) (dnfToMvPoly (F.get i)) *
          ∑ sc : { c : CanonTerm V d // termsDeg (F.get i) + (c.1.1.card + c.1.2.card) ≤ d },
            (k (.inl ⟨i, sc⟩) : ℝ) * bitVal ℝ ((canonToTerm sc.1).eval x)) +
        ∑ c : CanonTerm V d, (k (.inr c) : ℝ) * bitVal ℝ ((canonToTerm c).eval x) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun sc _ => ?_
        simp only [saMatrix, Rat.cast_mul, dnfEvalRat_cast]
        have hbit : (bitVal ℚ ((canonToTerm sc.1).eval x) : ℝ) =
            bitVal ℝ ((canonToTerm sc.1).eval x) := by
          cases (canonToTerm sc.1).eval x <;> simp [bitVal]
        rw [hbit]; ring
      · refine Finset.sum_congr rfl fun c _ => ?_
        simp only [saMatrix]
        have hbit : (bitVal ℚ ((canonToTerm c).eval x) : ℝ) =
            bitVal ℝ ((canonToTerm c).eval x) := by
          cases (canonToTerm c).eval x <;> simp [bitVal]
        rw [hbit]; ring
    have hMsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith [hMmul, hsum_split, hMsub]
  refine ⟨⟨juntas, extra, hEq⟩, ?_⟩
  rw [USARefutation.deg_le_iff]
  refine ⟨fun i s hs => ?_, fun r hr => ?_⟩
  · simp only [juntas, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
      List.mem_replicate] at hs
    obtain ⟨sc, -, rfl⟩ := hs
    rw [canonToTerm_length]
    exact sc.2
  · simp only [extra, List.mem_append, List.mem_replicate, List.mem_flatMap, Finset.mem_toList,
      Finset.mem_univ, true_and] at hr
    rcases hr with ⟨-, rfl⟩ | ⟨c, -, rfl⟩
    · simp
    · rw [canonToTerm_length]
      exact c.2.2

/-- **Standard Sherali-Adams Farkas Duality**: a collection of DNFs `F` admits a degree-`d`
pseudo-expectation iff it has no degree-`d` `uSA` refutation (`Main.tex:564`). -/
theorem exists_pseudoExpectation_iff_not_hasDegreeUSA [Finite V] (F : List (DNF V)) (d : ℕ) :
    Nonempty (PseudoExpectation F d) ↔ ¬ HasDegreeUSA F d := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨E⟩
    exact E.not_hasDegreeUSA
  · intro hno
    have hno_rat : ¬ ∃ w : SACol F d → ℚ, 0 ≤ w ∧
        Matrix.mulVec (saMatrix F d) w = fun _ => (-1 : ℚ) := by
      rintro ⟨w, hw, heq⟩
      exact hno (hasDegreeUSA_of_rat_sol w hw heq)
    obtain ⟨y, hyA, hyb⟩ := (Matrix.not_exists_nonneg_mulVec_eq_iff (saMatrix F d)
      (fun _ => (-1 : ℚ))).mp hno_rat
    have hS_pos : 0 < ∑ x : V → Bool, y x := by
      simp only [dotProduct, mul_neg, mul_one, Finset.sum_neg_distrib, neg_lt_zero] at hyb
      exact hyb
    let S : ℚ := ∑ x : V → Bool, y x
    let wR : (V → Bool) → ℝ := fun x => ((y x / S : ℚ) : ℝ)
    let L : MvPolynomial V ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun p => ∑ x : V → Bool, wR x * MvPolynomial.eval (bitPoint x) p
        map_add' := fun p q => by
          simp only [map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c p => by
          simp only [smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C]
          ring }
    have hL_term : ∀ t : Term V, t.length ≤ d → 0 ≤ L (termToMvPoly t) := by
      intro t ht
      by_cases hdisj : Disjoint (termPos t) (termNeg t)
      · let c : CanonTerm V d := termToCanon t ht hdisj
        have hcol := hyA (.inr c)
        simp only [Matrix.vecMul, dotProduct, saMatrix, Pi.zero_apply] at hcol
        have hdiv : 0 ≤ (∑ x : V → Bool, y x * bitVal ℚ ((canonToTerm c).eval x)) / S :=
          div_nonneg hcol hS_pos.le
        have hcast : (0 : ℝ) ≤ (((∑ x : V → Bool,
            y x * bitVal ℚ ((canonToTerm c).eval x)) / S : ℚ) : ℝ) := by
          exact_mod_cast hdiv
        refine hcast.trans_eq ?_
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, eval_termToMvPoly, wR, Rat.cast_div,
          Rat.cast_sum, Rat.cast_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← eval_canonToTerm_termToCanon t ht hdisj x]
        have hbit : (bitVal ℚ ((canonToTerm c).eval x) : ℝ) =
            bitVal ℝ ((canonToTerm c).eval x) := by
          cases (canonToTerm c).eval x <;> simp [bitVal]
        rw [hbit]; ring
      · have hzero : L (termToMvPoly t) = 0 := by
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk, eval_termToMvPoly]
          exact Finset.sum_eq_zero fun x _ => by
            rw [term_eval_eq_false_of_not_disjoint hdisj x, bitVal_false, mul_zero]
        linarith
    have hL_ax : ∀ (i : Fin F.length) (s : Term V),
        termsDeg (F.get i) + s.length ≤ d →
        0 ≤ L (dnfToMvPoly (F.get i) * termToMvPoly s) := by
      intro i s hs
      by_cases hdisj : Disjoint (termPos s) (termNeg s)
      · have hs_le : s.length ≤ d := by omega
        let c : CanonTerm V d := termToCanon s hs_le hdisj
        have hcd : termsDeg (F.get i) + (c.1.1.card + c.1.2.card) ≤ d := by
          have := termPos_card_add_termNeg_card_le s
          exact (Nat.add_le_add_left this _).trans hs
        have hcol := hyA (.inl ⟨i, ⟨c, hcd⟩⟩)
        simp only [Matrix.vecMul, dotProduct, saMatrix, Pi.zero_apply] at hcol
        have hdiv : 0 ≤ (∑ x : V → Bool,
            y x * (dnfEvalRat (F.get i) x * bitVal ℚ ((canonToTerm c).eval x))) / S :=
          div_nonneg hcol hS_pos.le
        have hcast : (0 : ℝ) ≤ (((∑ x : V → Bool,
            y x * (dnfEvalRat (F.get i) x *
              bitVal ℚ ((canonToTerm c).eval x))) / S : ℚ) : ℝ) := by
          exact_mod_cast hdiv
        refine hcast.trans_eq ?_
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, map_mul, eval_termToMvPoly, wR,
          Rat.cast_div, Rat.cast_sum, Rat.cast_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [dnfEvalRat_cast, ← eval_canonToTerm_termToCanon s hs_le hdisj x]
        have hbit : (bitVal ℚ ((canonToTerm c).eval x) : ℝ) =
            bitVal ℝ ((canonToTerm c).eval x) := by
          cases (canonToTerm c).eval x <;> simp [bitVal]
        rw [hbit]; ring
      · have hzero : L (dnfToMvPoly (F.get i) * termToMvPoly s) = 0 := by
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk, map_mul, eval_termToMvPoly]
          exact Finset.sum_eq_zero fun x _ => by
            rw [term_eval_eq_false_of_not_disjoint hdisj x, bitVal_false, mul_zero, mul_zero]
        linarith
    refine ⟨{
      toLinearMap := L
      vanishes_bool := fun i p => by
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_sub, map_pow, eval_X]
        exact Finset.sum_eq_zero fun x _ => by
          rw [bitPoint, bitVal_pow _ two_ne_zero, sub_self, zero_mul, mul_zero]
      map_one := by
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, map_one, mul_one, wR]
        have h1 : (∑ x : V → Bool, ((y x / S : ℚ) : ℝ)) =
            (((∑ x : V → Bool, y x) / S : ℚ) : ℝ) := by
          simp only [Rat.cast_div, Rat.cast_sum, Finset.sum_div]
        rw [h1]
        have hne : S ≠ 0 := ne_of_gt hS_pos
        change (((S / S : ℚ) : ℝ) = 1)
        rw [div_self hne, Rat.cast_one]
      map_junta_nonneg := fun J hJ => by
        rw [termsDeg_le_iff] at hJ
        induction J with
        | nil => simp [juntaToMvPoly]
        | cons t J ih =>
          simp only [juntaToMvPoly, List.map_cons, List.sum_cons, map_add] at ih ⊢
          have h1 := hL_term t (hJ t List.mem_cons_self)
          have h2 := ih (fun s hs => hJ s (List.mem_cons_of_mem _ hs))
          linarith
      map_axiom_mul_nonneg := fun D hD J hJ => by
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hD
        subst hi
        induction J with
        | nil => simp [juntaToMvPoly]
        | cons s J ih =>
          simp only [juntaToMvPoly, List.map_cons, List.sum_cons, mul_add, map_add] at ih ⊢
          have h1 := hL_ax i s (hJ s List.mem_cons_self)
          have h2 := ih (fun r hr => hJ r (List.mem_cons_of_mem _ hr))
          linarith
    }⟩

/-- **Lemma 3.4 (uniform part, `lem:PESigma2`, `Main.tex:560, 570`)**: if `F` has no degree-`d`
`Σ₂-uSA` refutation, then there is a single degree-`d` pseudo-expectation working simultaneously
for all weakenings of `F`. -/
theorem lem_PESigma2_uniform [Finite V] (F : List (DNF V)) (d : ℕ)
    (hno : ¬ HasDegreeSigma2USA F d) : Nonempty (UniformSigma2PseudoExpectation F d) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let canonDNF : Finset (CanonTerm V d) → DNF V := fun S => S.toList.map canonToTerm
  let allWeaks : Finset (Finset (CanonTerm V d)) :=
    Finset.univ.filter fun S => ∃ D ∈ F, IsWeakening D (canonDNF S)
  let G_all : List (DNF V) := allWeaks.toList.map canonDNF
  have hG_weak : IsSigma2Weakening F G_all := by
    intro D' hD'
    simp only [G_all, List.mem_map, Finset.mem_toList, allWeaks, Finset.mem_filter,
      Finset.mem_univ, true_and] at hD'
    obtain ⟨S, ⟨D, hD, hW⟩, rfl⟩ := hD'
    exact ⟨D, hD, hW⟩
  have hno_G : ¬ HasDegreeUSA G_all d := by
    rintro ⟨P, hdeg⟩
    exact hno ⟨⟨G_all, hG_weak, P⟩, hdeg⟩
  obtain ⟨E⟩ := (exists_pseudoExpectation_iff_not_hasDegreeUSA G_all d).mpr hno_G
  refine ⟨{
    toLinearMap := E.toLinearMap
    vanishes_bool := E.vanishes_bool
    map_one := E.map_one
    map_junta_nonneg := E.map_junta_nonneg
    map_weakening_mul_nonneg := fun D hD D' hW J hJ => ?_
  }⟩
  rcases J with _ | ⟨s₀, J'⟩
  · simp [juntaToMvPoly]
  have hD'_deg : termsDeg D' ≤ d := by
    have := hJ s₀ List.mem_cons_self
    omega
  let S : Finset (CanonTerm V d) :=
    Finset.univ.filter fun c =>
      ∃ t, ∃ ht : t ∈ D', ∃ hdisj : Disjoint (termPos t) (termNeg t),
        termToCanon t ((length_le_termsDeg ht).trans hD'_deg) hdisj = c
  have hS_weak : IsWeakening D (canonDNF S) := by
    intro x hx
    have hD'x := hW x hx
    rw [DNF.eval_eq_true_iff] at hD'x ⊢
    obtain ⟨t, ht, htx⟩ := hD'x
    have hdisj : Disjoint (termPos t) (termNeg t) := by
      by_contra hnd
      rw [term_eval_eq_false_of_not_disjoint hnd x] at htx
      exact Bool.false_ne_true htx
    let c := termToCanon t ((length_le_termsDeg ht).trans hD'_deg) hdisj
    refine ⟨canonToTerm c, ?_, ?_⟩
    · simp only [canonDNF, List.mem_map, Finset.mem_toList, S, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨c, ⟨t, ht, hdisj, rfl⟩, rfl⟩
    · rwa [eval_canonToTerm_termToCanon]
  have hS_mem : canonDNF S ∈ G_all := by
    simp only [G_all, List.mem_map, Finset.mem_toList, allWeaks, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨S, ⟨D, hD, hS_weak⟩, rfl⟩
  have hS_deg : termsDeg (canonDNF S) ≤ termsDeg D' := by
    rw [termsDeg_le_iff]
    intro u hu
    simp only [canonDNF, List.mem_map, Finset.mem_toList, S, Finset.mem_filter,
      Finset.mem_univ, true_and] at hu
    obtain ⟨c, ⟨t, ht, hdisj, rfl⟩, rfl⟩ := hu
    rw [canonToTerm_length]
    exact (termPos_card_add_termNeg_card_le t).trans (length_le_termsDeg ht)
  have hexists_diff : ∃ K : ConicalJunta V, termsDeg K ≤ termsDeg D' ∧
      MultilinearEq (dnfToMvPoly D') (dnfToMvPoly (canonDNF S) + juntaToMvPoly K) := by
    have haux : ∀ (L : List (Term V)) (hL : termsDeg L ≤ d),
        ∃ (U : Finset (CanonTerm V d)) (K : ConicalJunta V),
          (∀ c, c ∈ U ↔ ∃ t, ∃ ht : t ∈ L, ∃ hdisj : Disjoint (termPos t) (termNeg t),
            termToCanon t ((length_le_termsDeg ht).trans hL) hdisj = c) ∧
          termsDeg K ≤ termsDeg L ∧
          MultilinearEq (juntaToMvPoly L) (juntaToMvPoly (canonDNF U) + juntaToMvPoly K) := by
      intro L
      induction L with
      | nil =>
        intro _
        refine ⟨∅, [], by simp, by simp [termsDeg], fun x => by simp [canonDNF]⟩
      | cons t L ih =>
        intro hL
        have hL' : termsDeg L ≤ d := (termsDeg_le_iff L d).mpr fun s hs =>
          (termsDeg_le_iff (t :: L) d).mp hL s (List.mem_cons_of_mem _ hs)
        have hL_le : termsDeg L ≤ termsDeg (t :: L) := (termsDeg_le_iff L _).mpr fun s hs =>
          length_le_termsDeg (List.mem_cons_of_mem _ hs)
        obtain ⟨U, K, hU, hKdeg, hKeq⟩ := ih hL'
        by_cases hdisj : Disjoint (termPos t) (termNeg t)
        · let c := termToCanon t ((length_le_termsDeg List.mem_cons_self).trans hL) hdisj
          by_cases hcU : c ∈ U
          · refine ⟨U, t :: K, ?_, ?_, ?_⟩
            · intro c'
              rw [hU]
              constructor
              · rintro ⟨s, hs, hd, rfl⟩
                exact ⟨s, List.mem_cons_of_mem _ hs, hd, rfl⟩
              · rintro ⟨s, hs, hd, rfl⟩
                rcases List.mem_cons.mp hs with rfl | hsL
                · exact (hU _).mp hcU
                · exact ⟨s, hsL, hd, rfl⟩
            · rw [termsDeg_le_iff]
              intro s hs
              rcases List.mem_cons.mp hs with rfl | hsK
              · exact length_le_termsDeg List.mem_cons_self
              · exact (length_le_termsDeg hsK).trans (hKdeg.trans hL_le)
            · intro x
              have hx := hKeq x
              simp only [juntaToMvPoly, List.map_cons, List.sum_cons, map_add,
                eval_termToMvPoly] at hx ⊢
              linarith
          · refine ⟨insert c U, K, ?_, hKdeg.trans hL_le, ?_⟩
            · intro c'
              rw [Finset.mem_insert, hU]
              constructor
              · rintro (rfl | ⟨s, hs, hd, rfl⟩)
                · exact ⟨t, List.mem_cons_self, hdisj, rfl⟩
                · exact ⟨s, List.mem_cons_of_mem _ hs, hd, rfl⟩
              · rintro ⟨s, hs, hd, rfl⟩
                rcases List.mem_cons.mp hs with rfl | hsL
                · exact Or.inl rfl
                · exact Or.inr ⟨s, hsL, hd, rfl⟩
            · intro x
              have hx := hKeq x
              have hins : ((canonDNF (insert c U)).map fun u => bitVal ℝ (u.eval x)).sum =
                  bitVal ℝ ((canonToTerm c).eval x) +
                    ((canonDNF U).map fun u => bitVal ℝ (u.eval x)).sum := by
                have hperm := Finset.toList_insert hcU
                have hmap := (hperm.map canonToTerm).map (fun u => bitVal ℝ (u.eval x))
                simpa [canonDNF] using hmap.sum_eq
              have hceval : (canonToTerm c).eval x = t.eval x :=
                eval_canonToTerm_termToCanon t _ hdisj x
              simp only [map_add, eval_juntaToMvPoly] at hx ⊢
              simp only [List.map_cons, List.sum_cons, hins, hceval]
              linarith
        · refine ⟨U, K, ?_, hKdeg.trans hL_le, ?_⟩
          · intro c'
            rw [hU]
            constructor
            · rintro ⟨s, hs, hd, rfl⟩
              exact ⟨s, List.mem_cons_of_mem _ hs, hd, rfl⟩
            · rintro ⟨s, hs, hd, rfl⟩
              rcases List.mem_cons.mp hs with rfl | hsL
              · exact (hdisj hd).elim
              · exact ⟨s, hsL, hd, rfl⟩
          · intro x
            have hx := hKeq x
            simp only [map_add, eval_juntaToMvPoly] at hx ⊢
            simp only [List.map_cons, List.sum_cons, term_eval_eq_false_of_not_disjoint hdisj x,
              bitVal_false, zero_add]
            exact hx
    obtain ⟨U, K, hU, hKdeg, hKeq⟩ := haux D' hD'_deg
    have hUS : U = S := by
      ext c
      rw [hU]
      simp [S]
    subst hUS
    refine ⟨K, hKdeg, fun x => ?_⟩
    have hx := hKeq x
    simp only [dnfToMvPoly, map_add, map_sub, map_one] at hx ⊢
    linarith
  obtain ⟨K, hKdeg, hKeq⟩ := hexists_diff
  have hmulEq : MultilinearEq (dnfToMvPoly D' * juntaToMvPoly (s₀ :: J'))
      (dnfToMvPoly (canonDNF S) * juntaToMvPoly (s₀ :: J') +
        juntaToMvPoly (juntaMul K (s₀ :: J'))) := by
    intro x
    have hx := hKeq x
    simp only [map_mul, map_add, juntaToMvPoly_mul] at hx ⊢
    rw [hx]
    ring
  rw [linearMap_eq_of_multilinearEq E.toLinearMap E.vanishes_bool hmulEq, map_add]
  have h1 : 0 ≤ E.toLinearMap (dnfToMvPoly (canonDNF S) * juntaToMvPoly (s₀ :: J')) :=
    E.map_axiom_mul_nonneg (canonDNF S) hS_mem (s₀ :: J') fun s hs =>
      (Nat.add_le_add_right hS_deg _).trans (hJ s hs)
  have h2 : 0 ≤ E.toLinearMap (juntaToMvPoly (juntaMul K (s₀ :: J'))) := by
    refine E.map_junta_nonneg _ ?_
    rw [termsDeg_le_iff]
    intro u hu
    simp only [juntaMul, List.mem_flatMap, List.mem_map] at hu
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := hu
    rw [List.length_append]
    exact (Nat.add_le_add ((length_le_termsDeg ht₁).trans hKdeg) le_rfl).trans (hJ t₂ ht₂)
  linarith

/-- **Lemma 3.4 (`lem:PESigma2`, `Main.tex:559-561`)**: there exists a degree-`d`
`Σ₂`-pseudo-expectation for `F` iff there is no degree-`d` `Σ₂-uSA` refutation of `F`. -/
theorem lem_PESigma2 [Finite V] (F : List (DNF V)) (d : ℕ) :
    Nonempty (Sigma2PseudoExpectation F d) ↔ ¬ HasDegreeSigma2USA F d := by
  constructor
  · rintro ⟨E⟩ ⟨⟨G, hG, P⟩, hdeg⟩
    exact (E.forWeakening G hG).not_hasDegreeUSA ⟨P, hdeg⟩
  · intro hno
    obtain ⟨U⟩ := lem_PESigma2_uniform F d hno
    exact ⟨U.toSigma2⟩

end FarkasDuality

end Papers.arxiv_2602_16810
