module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balagopal Komarath, Harshil Mittal, and
   Jayalal Sarma, "VP, VNP and Algebraic Branching Programs over Min-Plus Semirings",
   lipics-icalp-2026-132, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.132. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import Papers.lipics_icalp_2026_132.Basic
public import Papers.lipics_icalp_2026_132.RectLowerBound

import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.Arithmetic.Synthesis
import CslibFrontier.Computability.Circuit.Arithmetic.VP
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Permanent Upper and Lower Bounds over Min-Plus Semirings (`§3.1–§3.2`)

This module formalizes the Permanent upper and lower bounds from Sections `3.1` and `3.2` of
`lipics-icalp-2026-132` over `MinPlusReal` (`R`) and `MinPlusNNReal` (`R⁺`):

1. **Permanent in `VNPFull` (`§3.1`)**:
   Using `n * (Nat.log 2 (n + 1) + 1)` complemented hypercube bits to encode each row's column
   index in binary, `permFamily K` belongs to `VNPComp K permHypercubeVars` and hence to
   `VNPFull K` over every commutative semiring `K` (including `MinPlusReal` and `MinPlusNNReal`).
2. **Held–Karp DP circuit upper bound (`§3.1/§3.2`)**:
   Over every commutative semiring `K`, `(genericMatrix K n).permanent` is computed by an
   arithmetic circuit of size at most `4 * n * 2 ^ n + 3`.
3. **Exponential circuit lower bound for Permanent (`§3.2`)**:
   Using the rectangle-cover lemma (`RectLowerBound`), any circuit functionally computing
   `perm_n` over `MinPlusReal` or `MinPlusNNReal` (`3 ≤ n`) has size at least `2 ^ (n / 3)`,
   hence `permFamily ∉ VPFun`.
-/

public section

namespace Papers.lipics_icalp_2026_132

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Synthesis and polynomial-degree helpers -/

section SynthHelpers

theorem totalDegree_X_le {K : Type*} [CommSemiring K] {σ : Type*} (v : σ) :
    (X v : MvPolynomial σ K).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · simp [Subsingleton.elim (X v : MvPolynomial σ K) 0]
  · exact (MvPolynomial.totalDegree_X v).le

theorem synth_poly_prod {K : Type*} [CommSemiring K] {N : ℕ}
    {s : Set ((Fin N → MvPolynomial (Fin N) K) → MvPolynomial (Fin N) K)}
    {ι : Type*} (indices : Finset ι)
    (factor : ι → (Fin N → MvPolynomial (Fin N) K) → MvPolynomial (Fin N) K)
    (cost : ι → ℕ) (hone : (fun _ => (1 : MvPolynomial (Fin N) K)) ∈ s)
    (h : ∀ i ∈ indices, Synthesis (arithInterpretationWith K MvPolynomial.C) s
      {factor i} (cost i)) :
    Synthesis (arithInterpretationWith K MvPolynomial.C) s
      {fun x => ∏ i ∈ indices, factor i x} (∑ i ∈ indices, (cost i + 1)) := by
  have := Synthesis.finset_fold (· * ·) 1
    (fun f g => Synthesis.arith_mul (Set.mem_insert f {g}) (Set.mem_insert_of_mem f rfl))
    indices (Synthesis.of_mem hone) h
  simpa only [Finset.prod_eq_fold, Nat.add_zero] using this

theorem synth_collect_finset {σ : Signature} {R ι : Type*} {N : ℕ}
    (interp : (op : σ.Op) → (Fin (σ.Arity op) → R) → R) {s : Set ((Fin N → R) → R)}
    (t : Finset ι) (f : ι → (Fin N → R) → R) (cost : ι → ℕ)
    (h : ∀ i ∈ t, ∀ s' ⊇ s, Synthesis interp s' {f i} (cost i)) :
    Synthesis interp s (s ∪ (t : Set ι).image f) (∑ i ∈ t, cost i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.coe_empty, Set.image_empty, Set.union_empty, Finset.sum_empty] using
      Synthesis.of_subset (Set.Subset.rfl : s ⊆ s)
  | @insert a t' ha ih =>
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha_step : Synthesis interp (s ∪ (s ∪ (t' : Set ι).image f)) {f a} (cost a) := by
      rw [← Set.union_assoc, Set.union_self]
      exact h a (Finset.mem_insert_self a t') _ Set.subset_union_left
    have hcomb := ih'.comp ha_step
    rw [Finset.sum_insert ha, add_comm (cost a)]
    refine hcomb.mono Set.Subset.rfl ?_ le_rfl
    rintro _ (hx | ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inl hx)
    · rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨i, hi', rfl⟩)

end SynthHelpers

/-! ### Part 1: Permanent in `VNPFull` over any commutative semiring (`§3.1`) -/

section PermVNP

/-- Number of binary bits per row in the `VNPFull` witness for `perm_n`. -/
abbrev permBitsLen (n : ℕ) : ℕ := Nat.log 2 (n + 1) + 1

/-- Total number of hypercube variables in the `VNPFull` witness for `perm_n`. -/
abbrev permHypercubeVars (n : ℕ) : ℕ := n * permBitsLen n

theorem permHypercubeVars_zero : permHypercubeVars 0 = 0 := by
  simp [permHypercubeVars]

private theorem lt_two_pow_permBitsLen (n : ℕ) (u : Fin n) : u.val < 2 ^ permBitsLen n := by
  have h1 : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1)
  exact lt_trans u.isLt (lt_trans (Nat.lt_succ_self n) h1)

private theorem testBit_eq_false_of_lt_pow {x k : ℕ} (hx : x < 2 ^ k) :
    Nat.testBit x k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]
  rfl

private theorem testBit_eq_of_lt_pow {b x y : ℕ} (hx : x < 2 ^ b) (hy : y < 2 ^ b)
    (hbit : ∀ k < b, Nat.testBit x k = Nat.testBit y k) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  rcases lt_or_ge k b with hk | hk
  · exact hbit k hk
  · have hx0 : Nat.testBit x k = false :=
      testBit_eq_false_of_lt_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hk))
    have hy0 : Nat.testBit y k = false :=
      testBit_eq_false_of_lt_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hk))
    rw [hx0, hy0]

private noncomputable def permBitIdx (n : ℕ) (i : Fin n) (k : Fin (permBitsLen n)) :
    Fin (n * n + permHypercubeVars n + permHypercubeVars n) :=
  Fin.castAdd (permHypercubeVars n) (Fin.natAdd (n * n) (finProdFinEquiv (i, k)))

private noncomputable def permBitCompIdx (n : ℕ) (i : Fin n) (k : Fin (permBitsLen n)) :
    Fin (n * n + permHypercubeVars n + permHypercubeVars n) :=
  Fin.natAdd (n * n + permHypercubeVars n) (finProdFinEquiv (i, k))

private noncomputable def permEntryIdx (n : ℕ) (i j : Fin n) :
    Fin (n * n + permHypercubeVars n + permHypercubeVars n) :=
  Fin.castAdd (permHypercubeVars n) (Fin.castAdd (permHypercubeVars n)
    (finProdFinEquiv (i, j)))

private noncomputable def permEqTest (K : Type*) [CommSemiring K] (n : ℕ)
    (i u : Fin n) :
    MvPolynomial (Fin (n * n + permHypercubeVars n + permHypercubeVars n)) K :=
  ∏ k : Fin (permBitsLen n),
    if Nat.testBit u.val k.val then X (permBitIdx n i k) else X (permBitCompIdx n i k)

/-- Binary-encoding witness polynomial for `perm_n` using `n * (Nat.log 2 (n + 1) + 1)`
complemented hypercube variables (`§3.1`). -/
noncomputable def permWitness (K : Type*) [CommSemiring K] (n : ℕ) :
    MvPolynomial (Fin (n * n + permHypercubeVars n + permHypercubeVars n)) K :=
  (∏ j : Fin n, ∑ i : Fin n, permEqTest K n i j) *
    ∏ i : Fin n, ∑ u : Fin n, permEqTest K n i u * X (permEntryIdx n i u)

private theorem permBitsLen_le (n : ℕ) : permBitsLen n ≤ n + 1 := by
  have hlt : Nat.log 2 (n + 1) < n + 1 := Nat.log_lt_self 2 (by omega : n + 1 ≠ 0)
  change Nat.log 2 (n + 1) + 1 ≤ n + 1
  omega

private theorem totalDegree_permWitness_le (K : Type*) [CommSemiring K] (n : ℕ) :
    (permWitness K n).totalDegree ≤ 3 * (n + 1) ^ 2 := by
  have heq : ∀ i u : Fin n, (permEqTest K n i u).totalDegree ≤ permBitsLen n := fun i u => by
    rw [permEqTest]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc _ ≤ ∑ _k : Fin (permBitsLen n), 1 := Finset.sum_le_sum fun k _ => by
            split_ifs <;> exact totalDegree_X_le _
      _ = permBitsLen n := by simp
  have h1 : (∏ j : Fin n, ∑ i : Fin n, permEqTest K n i j).totalDegree ≤ n * permBitsLen n := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc _ ≤ ∑ _j : Fin n, permBitsLen n := Finset.sum_le_sum fun j _ =>
            totalDegree_finsetSum_le fun i _ => heq i j
      _ = n * permBitsLen n := by simp
  have h2 : (∏ i : Fin n, ∑ u : Fin n, permEqTest K n i u * X (permEntryIdx n i u)).totalDegree ≤
      n * (permBitsLen n + 1) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc _ ≤ ∑ _i : Fin n, (permBitsLen n + 1) := Finset.sum_le_sum fun i _ =>
            totalDegree_finsetSum_le fun u _ =>
              (totalDegree_mul _ _).trans (Nat.add_le_add (heq i u) (totalDegree_X_le _))
      _ = n * (permBitsLen n + 1) := by simp
  have hbit_le := permBitsLen_le n
  rw [permWitness]
  refine (totalDegree_mul _ _).trans ?_
  calc (∏ j : Fin n, ∑ i : Fin n, permEqTest K n i j).totalDegree +
        (∏ i : Fin n, ∑ u : Fin n, permEqTest K n i u * X (permEntryIdx n i u)).totalDegree
      ≤ n * permBitsLen n + n * (permBitsLen n + 1) := Nat.add_le_add h1 h2
    _ ≤ n * (n + 1) + n * (n + 2) :=
        Nat.add_le_add (Nat.mul_le_mul_left n hbit_le)
          (Nat.mul_le_mul_left n (Nat.add_le_add_right hbit_le 1))
    _ ≤ 3 * (n + 1) ^ 2 := by nlinarith

private theorem exists_circuit_permWitness (K : Type*) [CommSemiring K] (n : ℕ) :
    ∃ c : Circuit (arithSignature K) (n * n + permHypercubeVars n + permHypercubeVars n) 1,
      c.size ≤ 20 * (n + 1) ^ 3 + 5 ∧ ComputesPolyFun c (permWitness K n) := by
  let N := n * n + permHypercubeVars n + permHypercubeVars n
  let s₀ : Set ((Fin N → MvPolynomial (Fin N) K) → MvPolynomial (Fin N) K) :=
    inputs N ∪ ({fun _ => (0 : MvPolynomial (Fin N) K)} ∪ {fun _ => 1})
  have hx (v : Fin N) : (fun x => x v) ∈ s₀ := Or.inl ⟨v, rfl⟩
  have h0 : (fun _ => (0 : MvPolynomial (Fin N) K)) ∈ s₀ := Or.inr (Or.inl rfl)
  have h1 : (fun _ => (1 : MvPolynomial (Fin N) K)) ∈ s₀ := Or.inr (Or.inr rfl)
  have heq (i u : Fin n) :
      Synthesis (arithInterpretationWith K MvPolynomial.C) s₀
        {fun x => ∏ k : Fin (permBitsLen n),
          if Nat.testBit u.val k.val then x (permBitIdx n i k) else x (permBitCompIdx n i k)}
        (permBitsLen n) := by
    have hpr := synth_poly_prod Finset.univ
      (fun k x => if Nat.testBit u.val k.val
        then x (permBitIdx n i k) else x (permBitCompIdx n i k))
      (fun _ => 0) h1 fun k _ => by
        split_ifs
        · exact Synthesis.of_mem (hx _)
        · exact Synthesis.of_mem (hx _)
    exact hpr.mono Set.Subset.rfl Set.Subset.rfl (by simp)
  have hleft := synth_poly_prod (Finset.univ : Finset (Fin n))
    (fun j x => ∑ i : Fin n, ∏ k : Fin (permBitsLen n),
      if Nat.testBit j.val k.val then x (permBitIdx n i k) else x (permBitCompIdx n i k))
    (fun _ => n * (permBitsLen n + 1)) h1 fun j _ => by
      have hs := Synthesis.arith_sum (constant := MvPolynomial.C) (Finset.univ : Finset (Fin n))
        (fun i x => ∏ k : Fin (permBitsLen n),
          if Nat.testBit j.val k.val then x (permBitIdx n i k) else x (permBitCompIdx n i k))
        (fun _ => permBitsLen n) h0 fun i _ => heq i j
      exact hs.mono Set.Subset.rfl Set.Subset.rfl (by simp)
  have hright := synth_poly_prod (Finset.univ : Finset (Fin n))
    (fun i x => ∑ u : Fin n,
      (∏ k : Fin (permBitsLen n),
        if Nat.testBit u.val k.val then x (permBitIdx n i k) else x (permBitCompIdx n i k)) *
      x (permEntryIdx n i u))
    (fun _ => n * (permBitsLen n + 2)) h1 fun i _ => by
      have hs := Synthesis.arith_sum (constant := MvPolynomial.C) (Finset.univ : Finset (Fin n))
        (fun u x => (∏ k : Fin (permBitsLen n),
          if Nat.testBit u.val k.val then x (permBitIdx n i k) else x (permBitCompIdx n i k)) *
          x (permEntryIdx n i u))
        (fun _ => permBitsLen n + 1) h0 fun u _ =>
          (heq i u).trans (Synthesis.arith_mul (Or.inr rfl) (Or.inl (hx _)))
      exact hs.mono Set.Subset.rfl Set.Subset.rfl (by simp)
  have hbody := hleft.combine hright
    (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
  have hc0 : Synthesis (arithInterpretationWith K MvPolynomial.C) (inputs N)
      {fun _ => (0 : MvPolynomial (Fin N) K)} 1 := by
    simpa only [map_zero] using Synthesis.arith_const (constant := MvPolynomial.C) (0 : K)
  have hc1 : Synthesis (arithInterpretationWith K MvPolynomial.C) (inputs N)
      {fun _ => (1 : MvPolynomial (Fin N) K)} 1 := by
    simpa only [map_one] using Synthesis.arith_const (constant := MvPolynomial.C) (1 : K)
  have hsynth := (hc0.union hc1).trans hbody
  obtain ⟨c, hpoly, hsz⟩ := hsynth.exists_circuit_polynomial
  have hpolyeq : c.polynomial 0 = permWitness K n := by
    rw [hpoly]
    simp [permWitness, permEqTest]
  have hlog := permBitsLen_le n
  have hbd : c.size ≤ 20 * (n + 1) ^ 3 + 5 := by
    refine hsz.trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h1' : n * (n * (permBitsLen n + 1) + 1) ≤ n * (n * (n + 2) + 1) :=
      Nat.mul_le_mul_left n (Nat.add_le_add_right
        (Nat.mul_le_mul_left n (Nat.add_le_add_right hlog 1)) 1)
    have h2' : n * (n * (permBitsLen n + 2) + 1) ≤ n * (n * (n + 3) + 1) :=
      Nat.mul_le_mul_left n (Nat.add_le_add_right
        (Nat.mul_le_mul_left n (Nat.add_le_add_right hlog 2)) 1)
    have h3' : n * (n * (n + 2) + 1) + n * (n * (n + 3) + 1) ≤ 20 * (n + 1) ^ 3 := by
      have ha : n * (n + 2) + 1 ≤ 3 * (n + 1) ^ 2 := by nlinarith
      have hb : n * (n + 3) + 1 ≤ 4 * (n + 1) ^ 2 := by nlinarith
      calc n * (n * (n + 2) + 1) + n * (n * (n + 3) + 1)
          ≤ (n + 1) * (3 * (n + 1) ^ 2) + (n + 1) * (4 * (n + 1) ^ 2) :=
            Nat.add_le_add (Nat.mul_le_mul (Nat.le_succ n) ha)
              (Nat.mul_le_mul (Nat.le_succ n) hb)
        _ = 7 * (n + 1) ^ 3 := by ring
        _ ≤ 20 * (n + 1) ^ 3 := Nat.mul_le_mul_right _ (by decide)
    omega
  exact ⟨c, hbd, fun x => by rw [← Circuit.eval_polynomial, hpolyeq]⟩

private theorem eval_permEqTest {K : Type*} [CommSemiring K] {n : ℕ}
    (x : Fin (n * n) → K) (e : Fin (permHypercubeVars n) → Bool) (i u : Fin n) :
    MvPolynomial.eval (hypercubeInput (permHypercubeVars n) le_rfl x e) (permEqTest K n i u) =
      if ∀ k : Fin (permBitsLen n), e (finProdFinEquiv (i, k)) = Nat.testBit u.val k.val
      then 1 else 0 := by
  classical
  simp only [permEqTest, map_prod]
  by_cases h : ∀ k : Fin (permBitsLen n), e (finProdFinEquiv (i, k)) = Nat.testBit u.val k.val
  · rw [ite_eq_left_iff.mpr fun hn => absurd h hn]
    apply Finset.prod_eq_one
    intro k _
    have hk := h k
    by_cases hbit : Nat.testBit u.val k.val = true
    · rw [ite_eq_left_iff.mpr fun hne => absurd hbit hne]
      simp only [permBitIdx, eval_X, hypercubeInput_eq, Fin.append_left, Fin.append_right]
      rw [hk, hbit]
      rfl
    · have hbf : Nat.testBit u.val k.val = false := Bool.eq_false_iff.mpr hbit
      rw [ite_eq_right_iff.mpr fun hne => absurd hne hbit]
      simp only [permBitCompIdx, eval_X, hypercubeInput_eq, Fin.append_right]
      rw [hk, hbf]
      rfl
  · rw [ite_eq_right_iff.mpr fun hp => absurd hp h]
    push Not at h
    rcases h with ⟨k, hk⟩
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    by_cases hbit : Nat.testBit u.val k.val = true
    · rw [ite_eq_left_iff.mpr fun hne => absurd hbit hne]
      simp only [permBitIdx, eval_X, hypercubeInput_eq, Fin.append_left, Fin.append_right]
      have hef : e (finProdFinEquiv (i, k)) = false := by
        cases hval : e (finProdFinEquiv (i, k))
        · rfl
        · exact absurd (hval.trans hbit.symm) hk
      rw [hef]
      rfl
    · have hbf : Nat.testBit u.val k.val = false := Bool.eq_false_iff.mpr hbit
      rw [ite_eq_right_iff.mpr fun hne => absurd hne hbit]
      simp only [permBitCompIdx, eval_X, hypercubeInput_eq, Fin.append_right]
      have het : e (finProdFinEquiv (i, k)) = true := by
        cases hval : e (finProdFinEquiv (i, k))
        · exact absurd (hval.trans hbf.symm) hk
        · rfl
      rw [het]
      rfl

private def permHypercubeCode {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Fin (permHypercubeVars n) → Bool :=
  fun q =>
    let ik := finProdFinEquiv.symm q
    Nat.testBit (σ ik.1).val ik.2.val

private theorem permHypercubeCode_injective (n : ℕ) :
    Function.Injective (permHypercubeCode (n := n)) := by
  intro σ₁ σ₂ h
  ext i
  exact testBit_eq_of_lt_pow (lt_two_pow_permBitsLen n (σ₁ i))
    (lt_two_pow_permBitsLen n (σ₂ i)) fun k hk => by
      have hq := congrFun h (finProdFinEquiv (i, ⟨k, hk⟩))
      simpa [permHypercubeCode] using hq

private theorem eval_permWitness_code {K : Type*} [CommSemiring K] {n : ℕ}
    (x : Fin (n * n) → K) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.eval (hypercubeInput (permHypercubeVars n) le_rfl x (permHypercubeCode σ))
      (permWitness K n) = ∏ i : Fin n, x (finProdFinEquiv (i, σ i)) := by
  classical
  have hbit : ∀ i u : Fin n,
      (∀ k : Fin (permBitsLen n),
        permHypercubeCode σ (finProdFinEquiv (i, k)) = Nat.testBit u.val k.val) ↔ σ i = u := by
    intro i u
    constructor
    · intro h
      refine Fin.ext (testBit_eq_of_lt_pow (lt_two_pow_permBitsLen n (σ i))
        (lt_two_pow_permBitsLen n u) fun k hk => ?_)
      simpa [permHypercubeCode] using h ⟨k, hk⟩
    · intro h k
      subst h
      simp [permHypercubeCode]
  simp only [permWitness, map_mul, map_prod, map_sum, eval_permEqTest]
  have hleft : (∏ j : Fin n, ∑ i : Fin n,
      (if ∀ k : Fin (permBitsLen n),
        permHypercubeCode σ (finProdFinEquiv (i, k)) = Nat.testBit j.val k.val
      then (1 : K) else 0)) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    rw [Finset.sum_eq_single (σ.symm j)]
    · have hc : ∀ k : Fin (permBitsLen n),
          permHypercubeCode σ (finProdFinEquiv (σ.symm j, k)) = Nat.testBit j.val k.val :=
        (hbit (σ.symm j) j).mpr (σ.apply_symm_apply j)
      exact ite_eq_left_iff.mpr fun hn => absurd hc hn
    · intro i _ hne
      have hnc : ¬ ∀ k : Fin (permBitsLen n),
          permHypercubeCode σ (finProdFinEquiv (i, k)) = Nat.testBit j.val k.val := by
        intro hc
        exact hne (σ.eq_symm_apply.mpr ((hbit i j).mp hc))
      exact ite_eq_right_iff.mpr fun hp => absurd hp hnc
    · intro h; exact absurd (Finset.mem_univ _) h
  have hright : (∏ i : Fin n, ∑ u : Fin n,
      (if ∀ k : Fin (permBitsLen n),
        permHypercubeCode σ (finProdFinEquiv (i, k)) = Nat.testBit u.val k.val
      then (1 : K) else 0) *
      MvPolynomial.eval (hypercubeInput (permHypercubeVars n) le_rfl x (permHypercubeCode σ))
        (X (permEntryIdx n i u))) = ∏ i : Fin n, x (finProdFinEquiv (i, σ i)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (σ i)]
    · have hc : ∀ k : Fin (permBitsLen n),
          permHypercubeCode σ (finProdFinEquiv (i, k)) = Nat.testBit (σ i).val k.val :=
        (hbit i (σ i)).mpr rfl
      rw [ite_eq_left_iff.mpr fun hn => absurd hc hn, one_mul]
      simp [permEntryIdx, hypercubeInput_eq]
    · intro u _ hne
      have hnc : ¬ ∀ k : Fin (permBitsLen n),
          permHypercubeCode σ (finProdFinEquiv (i, k)) = Nat.testBit u.val k.val := by
        intro hc
        exact hne (((hbit i u).mp hc).symm)
      rw [ite_eq_right_iff.mpr fun hp => absurd hp hnc, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hleft, one_mul, hright]

private theorem eval_permWitness_eq_zero_of_not_code {K : Type*} [CommSemiring K] {n : ℕ}
    (x : Fin (n * n) → K) (e : Fin (permHypercubeVars n) → Bool)
    (hne : ∀ σ : Equiv.Perm (Fin n), permHypercubeCode σ ≠ e) :
    MvPolynomial.eval (hypercubeInput (permHypercubeVars n) le_rfl x e) (permWitness K n) = 0 := by
  classical
  simp only [permWitness, map_mul, map_prod, map_sum, eval_permEqTest]
  by_cases hsurj : ∀ j : Fin n, ∃ i : Fin n,
      ∀ k : Fin (permBitsLen n), e (finProdFinEquiv (i, k)) = Nat.testBit j.val k.val
  · have hrow : ∃ i₀ : Fin n, ∀ u : Fin n, ¬ ∀ k : Fin (permBitsLen n),
        e (finProdFinEquiv (i₀, k)) = Nat.testBit u.val k.val := by
      by_contra hnone
      push Not at hnone
      choose f hf using hnone
      have hf_surj : Function.Surjective f := fun j => by
        obtain ⟨i, hi⟩ := hsurj j
        refine ⟨i, Fin.ext (testBit_eq_of_lt_pow (lt_two_pow_permBitsLen n (f i))
          (lt_two_pow_permBitsLen n j) fun k hk => ?_)⟩
        exact (hf i ⟨k, hk⟩).symm.trans (hi ⟨k, hk⟩)
      let σ : Equiv.Perm (Fin n) :=
        Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf_surj)
      refine hne σ (funext fun q => ?_)
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective q
      simp only [permHypercubeCode, Equiv.symm_apply_apply, Equiv.ofBijective_apply, σ]
      exact (hf i k).symm
    rcases hrow with ⟨i₀, hi₀⟩
    have hprod0 : (∏ i : Fin n, ∑ u : Fin n,
        (if ∀ k : Fin (permBitsLen n), e (finProdFinEquiv (i, k)) = Nat.testBit u.val k.val
        then (1 : K) else 0) *
        MvPolynomial.eval (hypercubeInput (permHypercubeVars n) le_rfl x e)
          (X (permEntryIdx n i u))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [ite_eq_right_iff.mpr fun hp => absurd hp (hi₀ u), zero_mul]
    rw [hprod0, mul_zero]
  · push Not at hsurj
    rcases hsurj with ⟨j₀, hj₀⟩
    have hprod0 : (∏ j : Fin n, ∑ i : Fin n,
        if ∀ k : Fin (permBitsLen n), e (finProdFinEquiv (i, k)) = Nat.testBit j.val k.val
        then (1 : K) else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j₀)
      exact Finset.sum_eq_zero fun i _ =>
        ite_eq_right_iff.mpr fun hp => absurd hp (not_forall.mpr (hj₀ i))
    rw [hprod0, zero_mul]

private theorem perm_sum_inv_eq {K : Type*} [CommSemiring K] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) K) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M (σ i) i) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i) := by
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  simp

private theorem permWitness_mem_vpFun (K : Type*) [CommSemiring K] :
    (⟨fun n => (permFamily K).vars n + permHypercubeVars n + permHypercubeVars n,
      permWitness K⟩ : PolynomialFamily K) ∈ VPFun K := by
  have hvars : PolynomiallyBounded fun n =>
      (permFamily K).vars n + permHypercubeVars n + permHypercubeVars n :=
    PolynomiallyBounded.of_forall_le 3 2 fun n => by
      dsimp only [permFamily]
      have hbit := permBitsLen_le n
      have hn1 : n ≤ n + 1 := Nat.le_add_right n 1
      calc n * n + n * permBitsLen n + n * permBitsLen n
          ≤ (n + 1) * (n + 1) + (n + 1) * (n + 1) + (n + 1) * (n + 1) := by
            have h1 := Nat.mul_le_mul hn1 hbit
            have h2 := Nat.mul_le_mul hn1 hn1
            omega
        _ = 3 * (n + 1) ^ 2 := by ring
  have hdeg : PolynomiallyBounded fun n => (permWitness K n).totalDegree :=
    PolynomiallyBounded.of_forall_le 3 2 (totalDegree_permWitness_le K)
  have hex : ∀ n, ∃ c : Circuit (arithSignature K)
      ((permFamily K).vars n + permHypercubeVars n + permHypercubeVars n) 1,
      c.size ≤ 20 * (n + 1) ^ 3 + 5 ∧ ComputesPolyFun c (permWitness K n) :=
    fun n => exists_circuit_permWitness K n
  choose c hsz hev using hex
  have hszb : PolynomiallyBounded fun n => (c n).size :=
    PolynomiallyBounded.of_forall_le 25 3 fun n => by
      have h1 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos n)
      have := hsz n
      omega
  exact ⟨⟨hvars, hdeg⟩, c, hszb, hev⟩

private theorem eval_permanent_eq_hypercubeFunSum (K : Type*) [CommSemiring K] (n : ℕ)
    (x : Fin (n * n) → K) :
    MvPolynomial.eval x ((genericMatrix K n).permanent) =
      hypercubeFunSum (permHypercubeVars n) (permHypercubeVars n) (le_refl _)
        (permWitness K n) x := by
  classical
  rw [hypercubeFunSum_eq, Matrix.permanent, map_sum]
  have hsub : (Finset.univ.image (permHypercubeCode (n := n)) :
      Finset (Fin (permHypercubeVars n) → Bool)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub, Finset.sum_image (fun a _ b _ h =>
    permHypercubeCode_injective n h)]
  · have hperm : (∑ σ : Equiv.Perm (Fin n),
        MvPolynomial.eval x (∏ i : Fin n, genericMatrix K n (σ i) i)) =
        ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n,
          MvPolynomial.eval x (genericMatrix K n i (σ i)) := by
      simp_rw [map_prod]
      exact perm_sum_inv_eq n (Matrix.of fun i j => MvPolynomial.eval x (genericMatrix K n i j))
    rw [hperm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [eval_permWitness_code]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [genericMatrix]
  · intro e _ he
    rw [Finset.mem_image] at he
    push Not at he
    exact eval_permWitness_eq_zero_of_not_code x e fun σ h => he σ (Finset.mem_univ σ) h

private theorem isPFamily_permFamily_semiring {K : Type*} [CommSemiring K] :
    (permFamily K).IsPFamily := by
  refine ⟨PolynomiallyBounded.id.mul PolynomiallyBounded.id,
    PolynomiallyBounded.id.mono_of_le fun n => ?_⟩
  dsimp only [permFamily]
  rw [Matrix.permanent]
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by
          rw [genericMatrix, Matrix.of_apply]
          exact totalDegree_X_le _
    _ = n := by simp

/-- `permFamily K` belongs to `VNPComp K permHypercubeVars` (with `O(n log n)` complemented
hypercube variables) over every commutative semiring `K` (`§3.1`). -/
theorem permFamily_mem_vnpComp (K : Type*) [CommSemiring K] :
    permFamily K ∈ VNPComp K permHypercubeVars :=
  ⟨isPFamily_permFamily_semiring, permHypercubeVars, permHypercubeVars, fun _ => le_rfl,
    fun _ => le_rfl, permWitness K, permWitness_mem_vpFun K,
    eval_permanent_eq_hypercubeFunSum K⟩

/-- Over every commutative semiring `K` (and in particular `MinPlusReal` and `MinPlusNNReal`),
`permFamily K ∈ VNPFull K` (`§3.1`). -/
theorem permFamily_mem_vnpFull (K : Type*) [CommSemiring K] :
    permFamily K ∈ VNPFull K :=
  VNPComp_subset_VNPFull permHypercubeVars (permFamily_mem_vnpComp K)

end PermVNP

/-! ### Part 2: Held–Karp DP circuit upper bound for Permanent (`§3.1/§3.2`) -/

section HeldKarp

private noncomputable def hkSubPoly (K : Type*) [CommSemiring K] (n : ℕ) :
    ℕ → Finset (Fin n) → MvPolynomial (Fin (n * n)) K
  | 0, S => if S = ∅ then 1 else 0
  | k + 1, S =>
    if hk : k < n then
      ∑ j ∈ S, hkSubPoly K n k (S.erase j) * X (finProdFinEquiv (⟨k, hk⟩, j))
    else 0

private theorem eval_hkSubPoly_eq_sum_emb {K : Type*} [CommSemiring K] {n : ℕ}
    (x : Fin (n * n) → K) :
    ∀ (k : ℕ) (hk : k ≤ n) (S : Finset (Fin n)), S.card = k →
      MvPolynomial.eval x (hkSubPoly K n k S) =
        ∑ f : {f : Fin k ↪ Fin n // Finset.image f Finset.univ = S},
          ∏ i : Fin k, x (finProdFinEquiv (⟨i.val, lt_of_lt_of_le i.isLt hk⟩, f.1 i)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro hk S hcard
    have hSe : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hSe
    simp only [hkSubPoly, ↓reduceIte, map_one]
    have huniq : Unique {f : Fin 0 ↪ Fin n // Finset.image f Finset.univ = ∅} :=
      { default := ⟨Function.Embedding.ofIsEmpty, by simp⟩
        uniq := fun ⟨f, _⟩ => Subtype.ext (Function.Embedding.ext fun i => i.elim0) }
    rw [Fintype.sum_unique]
    simp
  | succ k ih =>
    intro hkn S hcard
    have hklt : k < n := by omega
    rw [hkSubPoly]
    split_ifs
    rw [map_sum]
    have hstep : ∀ j ∈ S,
        MvPolynomial.eval x (hkSubPoly K n k (S.erase j) * X (finProdFinEquiv (⟨k, hklt⟩, j))) =
          ∑ f : {f : Fin k ↪ Fin n // Finset.image f Finset.univ = S.erase j},
            (∏ i : Fin k, x (finProdFinEquiv (⟨i.val, by omega⟩, f.1 i))) *
              x (finProdFinEquiv (⟨k, hklt⟩, j)) := by
      intro j hj
      rw [map_mul, eval_X,
        ih (by omega) (S.erase j) (by rw [Finset.card_erase_of_mem hj, hcard]; omega),
        Finset.sum_mul]
    rw [Finset.sum_congr rfl hstep]
    let snocFun : (Fin k ↪ Fin n) → Fin n → Fin (k + 1) → Fin n :=
      fun f j i => if h : i.val < k then f ⟨i.val, h⟩ else j
    have hsnoc_cast : ∀ (f : Fin k ↪ Fin n) (j : Fin n) (i : Fin k),
        snocFun f j i.castSucc = f i := fun f j i => by
      simp [snocFun, Fin.val_castSucc, i.isLt]
    have hsnoc_last : ∀ (f : Fin k ↪ Fin n) (j : Fin n),
        snocFun f j (Fin.last k) = j := fun f j => by
      simp [snocFun]
    let e : (Σ j : ↥S, {f : Fin k ↪ Fin n // Finset.image f Finset.univ = S.erase j.1}) ≃
        {f : Fin (k + 1) ↪ Fin n // Finset.image f Finset.univ = S} :=
      { toFun := fun ⟨⟨j, hj⟩, ⟨f, hf⟩⟩ =>
          ⟨{ toFun := snocFun f j
             inj' := fun a b hab => by
               by_cases ha : a.val < k <;> by_cases hb : b.val < k
               · have ha' : a = (⟨a.val, ha⟩ : Fin k).castSucc := by ext; rfl
                 have hb' : b = (⟨b.val, hb⟩ : Fin k).castSucc := by ext; rfl
                 rw [ha', hb', hsnoc_cast, hsnoc_cast] at hab
                 have heq := Fin.ext_iff.mp (f.injective hab)
                 exact Fin.ext (by simpa using heq)
               · have hb_eq : b.val = k := by omega
                 simp only [snocFun, ha, hb, ↓reduceDIte] at hab
                 have hmem : f ⟨a.val, ha⟩ ∈ S.erase j :=
                   hf ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
                 rw [hab] at hmem
                 exact absurd rfl (Finset.ne_of_mem_erase hmem)
               · simp only [snocFun, ha, hb, ↓reduceDIte] at hab
                 have hmem : f ⟨b.val, hb⟩ ∈ S.erase j :=
                   hf ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
                 rw [← hab] at hmem
                 exact absurd rfl (Finset.ne_of_mem_erase hmem)
               · exact Fin.ext (by omega) },
           by
             ext y
             simp only [Finset.mem_image, Finset.mem_univ, true_and]
             constructor
             · rintro ⟨a, rfl⟩
               by_cases ha : a.val < k
               · change snocFun f j a ∈ S
                 simp only [snocFun, ha, ↓reduceDIte]
                 exact Finset.mem_of_mem_erase
                   (hf ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (⟨a.val, ha⟩ : Fin k)))
               · change snocFun f j a ∈ S
                 simp only [snocFun, ha, ↓reduceDIte]
                 exact hj
             · intro hy
               by_cases hyj : y = j
               · subst hyj
                 exact ⟨Fin.last k, hsnoc_last f y⟩
               · have hyer : y ∈ S.erase j := Finset.mem_erase.mpr ⟨hyj, hy⟩
                 rw [← hf, Finset.mem_image] at hyer
                 rcases hyer with ⟨a, _, ha⟩
                 exact ⟨a.castSucc, (hsnoc_cast f j a).trans ha⟩⟩
        invFun := fun ⟨g, hg⟩ =>
          ⟨⟨g (Fin.last k), hg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (Fin.last k))⟩,
           ⟨{ toFun := fun i => g i.castSucc
              inj' := fun a b hab => Fin.castSucc_inj.mp (g.injective hab) },
            by
              ext y
              simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, ← hg]
              constructor
              · rintro ⟨a, ha⟩
                refine ⟨fun h => ?_, ⟨a.castSucc, ha⟩⟩
                have heq := g.injective (ha.trans h)
                exact absurd heq (Fin.castSucc_ne_last a)
              · rintro ⟨hne, ⟨a, rfl⟩⟩
                induction a using Fin.lastCases with
                | last => exact absurd rfl hne
                | cast a => exact ⟨a, rfl⟩⟩⟩
        left_inv := fun ⟨⟨j, hj⟩, ⟨f, hf⟩⟩ => by
          have hl : ∀ (j' : Fin n) (hj' : j' ∈ S)
              (g' : {g' : Fin k ↪ Fin n // Finset.image g' Finset.univ = S.erase j'})
              (_ : j' = j) (heqf : ∀ i : Fin k, g'.1 i = f i),
              (⟨⟨j', hj'⟩, g'⟩ :
                (Σ t : ↥S, {h : Fin k ↪ Fin n // Finset.image h Finset.univ = S.erase t.1})) =
              ⟨⟨j, hj⟩, ⟨f, hf⟩⟩ := by
            intro j' hj' g' heqj heqf
            subst heqj
            refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Function.Embedding.ext heqf)))
          exact hl _ _ _ (hsnoc_last f j) (fun i => hsnoc_cast f j i)
        right_inv := fun ⟨g, hg⟩ => by
          apply Subtype.ext
          apply Function.Embedding.ext
          intro i
          change snocFun { toFun := fun t => g t.castSucc, inj' := _ } (g (Fin.last k)) i = g i
          by_cases hi : i.val < k
          · simp only [snocFun, hi, ↓reduceDIte]
            exact congrArg g (Fin.ext rfl)
          · have hlast : i = Fin.last k := Fin.ext (by
              have : i.val < k + 1 := i.isLt
              simp only [Fin.val_last]
              omega)
            subst hlast
            simp [snocFun] }
    have hsig : (∑ j ∈ S, ∑ f : {f : Fin k ↪ Fin n // Finset.image f Finset.univ = S.erase j},
          (∏ i : Fin k, x (finProdFinEquiv (⟨i.val, by omega⟩, f.1 i))) *
            x (finProdFinEquiv (⟨k, hklt⟩, j))) =
        ∑ p : (Σ j : ↥S, {f : Fin k ↪ Fin n // Finset.image f Finset.univ = S.erase j.1}),
          (∏ i : Fin k, x (finProdFinEquiv (⟨i.val, by omega⟩, p.2.1 i))) *
            x (finProdFinEquiv (⟨k, hklt⟩, p.1.1)) := by
      let innerSum : ↥S → K := fun j =>
        ∑ f : {f : Fin k ↪ Fin n // Finset.image f Finset.univ = S.erase j.1},
          (∏ i : Fin k, x (finProdFinEquiv (⟨i.val, by omega⟩, f.1 i))) *
            x (finProdFinEquiv (⟨k, hklt⟩, j.1))
      have h1 : (∑ j ∈ S, ∑ f : {f : Fin k ↪ Fin n // Finset.image f Finset.univ = S.erase j},
            (∏ i : Fin k, x (finProdFinEquiv (⟨i.val, by omega⟩, f.1 i))) *
              x (finProdFinEquiv (⟨k, hklt⟩, j))) = ∑ j : ↥S, innerSum j :=
        (Finset.sum_coe_sort S (fun j =>
          ∑ f : {f : Fin k ↪ Fin n // Finset.image f Finset.univ = S.erase j},
            (∏ i : Fin k, x (finProdFinEquiv (⟨i.val, by omega⟩, f.1 i))) *
              x (finProdFinEquiv (⟨k, hklt⟩, j)))).symm
      rw [h1, ← Fintype.sum_sigma']
    rw [hsig]
    refine Fintype.sum_equiv e _ _ fun ⟨⟨j, hj⟩, ⟨f, hf⟩⟩ => ?_
    rw [Fin.prod_univ_castSucc]
    have hcast : ∀ i : Fin k, (e ⟨⟨j, hj⟩, ⟨f, hf⟩⟩).1 i.castSucc = f i := hsnoc_cast f j
    have hlast : (e ⟨⟨j, hj⟩, ⟨f, hf⟩⟩).1 (Fin.last k) = j := hsnoc_last f j
    simp_rw [hcast, hlast]
    rfl

private theorem eval_hkSubPoly_univ {K : Type*} [CommSemiring K] {n : ℕ}
    (x : Fin (n * n) → K) :
    MvPolynomial.eval x (hkSubPoly K n n Finset.univ) =
      MvPolynomial.eval x ((genericMatrix K n).permanent) := by
  classical
  rw [eval_hkSubPoly_eq_sum_emb x n le_rfl Finset.univ (by simp), Matrix.permanent, map_sum]
  let e : {f : Fin n ↪ Fin n // Finset.image f Finset.univ = Finset.univ} ≃
      Equiv.Perm (Fin n) :=
    { toFun := fun ⟨f, _⟩ =>
        (Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)).symm
      invFun := fun σ => ⟨σ.symm.toEmbedding, by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Equiv.coe_toEmbedding, iff_true]
        exact ⟨σ y, σ.symm_apply_apply y⟩⟩
      left_inv := fun ⟨f, _⟩ => Subtype.ext (Function.Embedding.ext fun i => by simp)
      right_inv := fun σ => Equiv.ext fun i => by simp }
  refine Fintype.sum_equiv e _ _ fun ⟨f, hf⟩ => ?_
  rw [map_prod]
  let g : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)
  refine Fintype.prod_equiv g _ _ fun i => ?_
  have hg_symm : e ⟨f, hf⟩ (g i) = i := by
    change g.symm (g i) = i
    exact g.symm_apply_apply i
  change x (finProdFinEquiv (i, f i)) =
    MvPolynomial.eval x (genericMatrix K n (e ⟨f, hf⟩ (g i)) (g i))
  rw [hg_symm]
  simp [genericMatrix, g]

/-- Held–Karp dynamic programming circuit upper bound for the permanent over any commutative
semiring `K`: `perm_n` is computed by a circuit of size ≤ `4 * n * 2 ^ n + 3` (`§3.1/§3.2`). -/
theorem perm_circuit_upper_bound (K : Type*) [CommSemiring K] (n : ℕ) :
    ∃ c : Circuit (arithSignature K) (n * n) 1,
      c.size ≤ 4 * n * 2 ^ n + 3 ∧ ComputesPolyFun c ((genericMatrix K n).permanent) := by
  classical
  let N := n * n
  let R := MvPolynomial (Fin N) K
  let s₀ : Set ((Fin N → R) → R) :=
    inputs N ∪ ({fun _ => (0 : R)} ∪ {fun _ => (1 : R)})
  have h0_mem : (fun _ => (0 : R)) ∈ s₀ := Or.inr (Or.inl rfl)
  have h1_mem : (fun _ => (1 : R)) ∈ s₀ := Or.inr (Or.inr rfl)
  have hx_mem (v : Fin N) : (fun x => x v) ∈ s₀ := Or.inl ⟨v, rfl⟩
  let layerSets (m : ℕ) : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S => S.card ≤ m
  let evalF (S : Finset (Fin n)) : (Fin N → R) → R :=
    fun x => MvPolynomial.eval₂Hom MvPolynomial.C x (hkSubPoly K n S.card S)
  have hlayer : ∀ m ≤ n,
      Synthesis (arithInterpretationWith K MvPolynomial.C) s₀
        (s₀ ∪ (layerSets m : Set (Finset (Fin n))).image evalF)
        (∑ S ∈ layerSets m, 2 * S.card) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hl0 : layerSets 0 = {∅} := by
        ext S
        simp [layerSets]
      rw [hl0]
      simp only [Finset.coe_singleton, Set.image_singleton, Finset.sum_singleton,
        Finset.card_empty, mul_zero]
      have hfeq : evalF ∅ = fun _ => (1 : R) := funext fun x => by
        simp [evalF, hkSubPoly]
      rw [hfeq, Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr h1_mem)]
      exact Synthesis.of_subset Set.Subset.rfl
    | succ m ih =>
      intro hm
      have ih_prev := ih (Nat.le_of_succ_le hm)
      let newLayer := Finset.univ.filter fun S : Finset (Fin n) => S.card = m + 1
      have hdisj : Disjoint (layerSets m) newLayer := by
        rw [Finset.disjoint_filter]
        intro S _ h1 h2
        omega
      have hunion : layerSets (m + 1) = layerSets m ∪ newLayer := by
        ext S
        simp only [layerSets, newLayer, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        omega
      have hstep := synth_collect_finset (arithInterpretationWith K MvPolynomial.C)
        (s := s₀ ∪ (layerSets m : Set (Finset (Fin n))).image evalF)
        newLayer evalF (fun S => 2 * S.card) fun S hS s' hs' => by
          have hScard : S.card = m + 1 := (Finset.mem_filter.mp hS).2
          have hm_lt : m < n := by omega
          have hsub : ∀ j ∈ S, S.erase j ∈ layerSets m := fun j hj => by
            simp only [layerSets, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [Finset.card_erase_of_mem hj, hScard]
            omega
          have hrec : evalF S = fun x =>
              ∑ j ∈ S, evalF (S.erase j) x * x (finProdFinEquiv (⟨m, hm_lt⟩, j)) := by
            funext x
            change MvPolynomial.eval₂Hom MvPolynomial.C x (hkSubPoly K n S.card S) = _
            rw [hScard, hkSubPoly]
            split_ifs
            rw [map_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [map_mul, eval₂Hom_X']
            have hcer : (S.erase j).card = m := by rw [Finset.card_erase_of_mem hj, hScard]; omega
            simp only [evalF, hcer]
          rw [hrec]
          have hs := Synthesis.arith_sum (constant := MvPolynomial.C) S
            (fun j x => evalF (S.erase j) x * x (finProdFinEquiv (⟨m, hm_lt⟩, j)))
            (fun _ => 1) (hs' (Or.inl h0_mem)) fun j hj =>
              Synthesis.arith_mul
                (hs' (Or.inr ⟨S.erase j, hsub j hj, rfl⟩))
                (hs' (Or.inl (hx_mem _)))
          refine hs.mono Set.Subset.rfl Set.Subset.rfl ?_
          simp only [Finset.sum_const, smul_eq_mul]
          omega
      have hstep' : Synthesis (arithInterpretationWith K MvPolynomial.C)
          (s₀ ∪ (s₀ ∪ (layerSets m : Set (Finset (Fin n))).image evalF))
          ((s₀ ∪ (layerSets m : Set (Finset (Fin n))).image evalF) ∪
            (newLayer : Set (Finset (Fin n))).image evalF)
          (∑ S ∈ newLayer, 2 * S.card) := by
        rw [← Set.union_assoc, Set.union_self]
        exact hstep
      have hcomp := (ih_prev.comp hstep').mono Set.Subset.rfl Set.subset_union_right le_rfl
      rw [hunion, Finset.coe_union, Set.image_union, ← Set.union_assoc]
      rw [Finset.sum_union hdisj]
      exact hcomp
  have hc0 : Synthesis (arithInterpretationWith K MvPolynomial.C) (inputs N)
      {fun _ => (0 : R)} 1 := by
    simpa only [map_zero] using Synthesis.arith_const (constant := MvPolynomial.C) (0 : K)
  have hc1 : Synthesis (arithInterpretationWith K MvPolynomial.C) (inputs N)
      {fun _ => (1 : R)} 1 := by
    simpa only [map_one] using Synthesis.arith_const (constant := MvPolynomial.C) (1 : K)
  have hfull := (hc0.union hc1).trans (hlayer n le_rfl)
  have huniv_mem : Finset.univ ∈ layerSets n := by
    simp [layerSets, Finset.card_univ, Fintype.card_fin]
  have hfinal := hfull.mono Set.Subset.rfl
    (Set.singleton_subset_iff.mpr (Or.inr ⟨Finset.univ, huniv_mem, rfl⟩)) le_rfl
  obtain ⟨c, hcpoly, hcsz⟩ := hfinal.exists_circuit_polynomial
  refine ⟨c, ?_, fun x => ?_⟩
  · have hsum_le : ∑ S ∈ layerSets n, 2 * S.card ≤ 4 * n * 2 ^ n := by
      calc ∑ S ∈ layerSets n, 2 * S.card
          ≤ ∑ _S ∈ layerSets n, 2 * n := Finset.sum_le_sum fun S _ =>
            Nat.mul_le_mul_left 2 (by simpa using S.card_le_univ)
        _ = (layerSets n).card * (2 * n) := by simp
        _ ≤ 2 ^ n * (2 * n) := Nat.mul_le_mul_right _ (by
            calc (layerSets n).card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
                  Finset.card_le_card (Finset.subset_univ _)
              _ = 2 ^ n := by simp)
        _ = 2 * n * 2 ^ n := by ring
        _ ≤ 4 * n * 2 ^ n := by nlinarith [Nat.one_le_pow n 2 (by decide)]
    omega
  · rw [← Circuit.eval_polynomial, hcpoly]
    have heq : evalF Finset.univ MvPolynomial.X = hkSubPoly K n n Finset.univ := by
      simp only [evalF, Finset.card_univ, Fintype.card_fin]
      change MvPolynomial.eval₂ MvPolynomial.C MvPolynomial.X (hkSubPoly K n n Finset.univ) = _
      exact MvPolynomial.eval₂_eta _
    rw [heq]
    exact eval_hkSubPoly_univ x

end HeldKarp

/-! ### Part 3: Exponential lower bound for Permanent over `R` and `R⁺` (`§3.2`) -/

section PermLowerBound

private theorem two_pow_le_central_binom (t : ℕ) : 2 ^ t ≤ Nat.choose (2 * t) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hpas1 : Nat.choose (2 * (t + 1)) (t + 1) =
        Nat.choose (2 * t + 1) t + Nat.choose (2 * t + 1) (t + 1) := by
      rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Nat.choose_succ_succ]
    have hpas2 : Nat.choose (2 * t + 1) t ≥ Nat.choose (2 * t) t := by
      cases t with
      | zero => simp
      | succ k =>
        rw [show 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 by omega, Nat.choose_succ_succ]
        exact Nat.le_add_left _ _
    have hpas3 : Nat.choose (2 * t + 1) (t + 1) ≥ Nat.choose (2 * t) t := by
      rw [Nat.choose_succ_succ]
      exact Nat.le_add_right _ _
    calc 2 ^ (t + 1) = 2 * 2 ^ t := by ring
      _ ≤ 2 * Nat.choose (2 * t) t := Nat.mul_le_mul_left 2 ih
      _ ≤ Nat.choose (2 * t + 1) t + Nat.choose (2 * t + 1) (t + 1) := by omega
      _ = Nat.choose (2 * (t + 1)) (t + 1) := hpas1.symm

private theorem choose_mono_add {u₁ u₂ v₁ v₂ : ℕ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    Nat.choose (u₁ + v₁) u₁ ≤ Nat.choose (u₂ + v₂) u₂ := by
  have hleft : ∀ u, u₁ ≤ u → Nat.choose (u₁ + v₁) u₁ ≤ Nat.choose (u + v₁) u := by
    intro u hle
    induction hle with
    | refl => exact le_rfl
    | @step u _ ih =>
      refine ih.trans ?_
      rw [Nat.succ_add, Nat.choose_succ_succ]
      exact Nat.le_add_right _ _
  have hright : ∀ v, v₁ ≤ v → Nat.choose (u₂ + v₁) u₂ ≤ Nat.choose (u₂ + v) u₂ := by
    intro v hle
    induction hle with
    | refl => exact le_rfl
    | @step v _ ih =>
      refine ih.trans ?_
      rw [Nat.add_succ]
      cases u₂ with
      | zero => simp
      | succ k =>
        rw [Nat.choose_succ_succ]
        exact Nat.le_add_left _ _
  exact (hleft u₂ hu).trans (hright v₂ hv)

private theorem two_pow_div_three_le_choose {n a : ℕ} (ha1 : n / 3 ≤ a) (ha2 : a ≤ 2 * (n / 3)) :
    2 ^ (n / 3) ≤ Nat.choose n a := by
  have hrem : n / 3 ≤ n - a := by omega
  have hsum : a + (n - a) = n := by omega
  calc 2 ^ (n / 3) ≤ Nat.choose (n / 3 + n / 3) (n / 3) := by
        rw [show n / 3 + n / 3 = 2 * (n / 3) by omega]
        exact two_pow_le_central_binom (n / 3)
    _ ≤ Nat.choose (a + (n - a)) a := choose_mono_add ha1 hrem
    _ = Nat.choose n a := by rw [hsum]

private def permSet (n : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Fin (n * n)) :=
  Finset.univ.image fun i : Fin n => finProdFinEquiv (i, σ i)

private theorem permSet_injective (n : ℕ) : Function.Injective (permSet n) := by
  intro σ₁ σ₂ h
  ext i
  have hmem : finProdFinEquiv (i, σ₁ i) ∈ permSet n σ₂ := by
    rw [← h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [permSet, Finset.mem_image] at hmem
  rcases hmem with ⟨i', _, hi'⟩
  have hp := Prod.ext_iff.mp (finProdFinEquiv.injective hi')
  have hi : i' = i := hp.1
  subst hi
  exact congrArg Fin.val hp.2.symm

private theorem card_permSet (n : ℕ) (σ : Equiv.Perm (Fin n)) : (permSet n σ).card = n := by
  rw [permSet, Finset.card_image_of_injective _ fun i j hij => by
    exact (Prod.ext_iff.mp (finProdFinEquiv.injective hij)).1]
  simp

private def permColl (n : ℕ) : Finset (Finset (Fin (n * n))) :=
  Finset.univ.image (permSet n)

private theorem subsetPoly_permColl (K : Type*) [CommSemiring K] (n : ℕ) :
    subsetPoly K (permColl n) = (genericMatrix K n).permanent := by
  classical
  rw [subsetPoly_eq, permColl, Finset.sum_image (fun a _ b _ h => permSet_injective n h),
    Matrix.permanent, perm_sum_inv_eq]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [permSet, Finset.prod_image fun i _ j _ hij =>
    (Prod.ext_iff.mp (finProdFinEquiv.injective hij)).1]
  simp [genericMatrix]

private theorem card_perm_fixing_subset_le {n : ℕ} (R₀ C₀ : Finset (Fin n))
    (hcard : R₀.card = C₀.card) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ i ∈ R₀, σ i ∈ C₀).card ≤
      Nat.factorial R₀.card * Nat.factorial (n - R₀.card) := by
  classical
  let a := R₀.card
  let b := n - a
  have hRc : (Finset.univ \ R₀).card = b := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hCc : (Finset.univ \ C₀).card = b := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      ← hcard]
  let eR : ↥R₀ ≃ Fin a := Fintype.equivFinOfCardEq (by simp [a])
  let eC : ↥C₀ ≃ Fin a := Fintype.equivFinOfCardEq (by simp [a, hcard])
  let eRc : ↥(Finset.univ \ R₀) ≃ Fin b := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRc])
  let eCc : ↥(Finset.univ \ C₀) ≃ Fin b := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCc])
  let S := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ i ∈ R₀, σ i ∈ C₀
  have hS_inj : ∀ σ ∈ S, ∀ i ∉ R₀, σ i ∉ C₀ := by
    intro σ hσ i hi hmem
    have hsub : R₀.image σ ⊆ C₀ := by
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hσ).2 j hj
    have himg : R₀.image σ = C₀ := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injective _ σ.injective, hcard])
    rw [← himg, Finset.mem_image] at hmem
    rcases hmem with ⟨j, hj, hji⟩
    exact hi (σ.injective hji ▸ hj)
  let mkPerm : ∀ σ : Equiv.Perm (Fin n),
      (Equiv.Perm (Fin a) × Equiv.Perm (Fin b)) := fun σ =>
    if hσ : σ ∈ S then
      let f₁ : Fin a → Fin a := fun k =>
        eC ⟨σ (eR.symm k).1, (Finset.mem_filter.mp hσ).2 _ (eR.symm k).2⟩
      let hf₁ : Function.Injective f₁ := fun k₁ k₂ h => by
        have h1 := Subtype.ext_iff.mp (eC.injective h)
        exact eR.symm.injective (Subtype.ext (σ.injective h1))
      let f₂ : Fin b → Fin b := fun k =>
        eCc ⟨σ (eRc.symm k).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          hS_inj σ hσ _ (Finset.mem_sdiff.mp (eRc.symm k).2).2⟩⟩
      let hf₂ : Function.Injective f₂ := fun k₁ k₂ h => by
        have h1 := Subtype.ext_iff.mp (eCc.injective h)
        exact eRc.symm.injective (Subtype.ext (σ.injective h1))
      (Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁),
        Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂))
    else (1, 1)
  have hcard_prod : Fintype.card (Equiv.Perm (Fin a) × Equiv.Perm (Fin b)) =
      Nat.factorial a * Nat.factorial b := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  rw [← hcard_prod]
  refine Finset.card_le_card_of_injOn mkPerm (fun σ _ => Finset.mem_univ _)
    fun σ₁ h₁ σ₂ h₂ heq => ?_
  have h1S : σ₁ ∈ S := h₁
  have h2S : σ₂ ∈ S := h₂
  have heq1 := (Prod.ext_iff.mp heq).1
  have heq2 := (Prod.ext_iff.mp heq).2
  ext i
  by_cases hi : i ∈ R₀
  · let k : Fin a := eR ⟨i, hi⟩
    have hval := congrArg (fun π : Equiv.Perm (Fin a) => eC.symm (π k)) heq1
    dsimp only [mkPerm] at hval
    rw [dite_eq_left_of_eq_true (eq_true h1S), dite_eq_left_of_eq_true (eq_true h2S)] at hval
    have hval' := congrArg Subtype.val hval
    have hfi : σ₁ i = σ₂ i := by simpa [k] using hval'
    exact congrArg Fin.val hfi
  · let k : Fin b := eRc ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hval := congrArg (fun π : Equiv.Perm (Fin b) => eCc.symm (π k)) heq2
    dsimp only [mkPerm] at hval
    rw [dite_eq_left_of_eq_true (eq_true h1S), dite_eq_left_of_eq_true (eq_true h2S)] at hval
    have hval' := congrArg Subtype.val hval
    have hfi : σ₁ i = σ₂ i := by simpa [k] using hval'
    exact congrArg Fin.val hfi

private theorem perm_rect_cover_bound {n Ssize : ℕ} (_hn : 3 ≤ n)
    (g : Finset (Fin (n * n)) → Fin Ssize)
    (A B : Finset (Fin (n * n)) → Finset (Fin (n * n)))
    (hcov : ∀ m ∈ permColl n, A m ∩ B m = ∅ ∧ A m ∪ B m = m ∧
      n / 3 < (A m).card ∧ (A m).card ≤ 2 * (n / 3) ∧
      ∀ m₂ ∈ permColl n, g m = g m₂ → ∃ m' ∈ permColl n, m' ⊆ A m ∪ B m₂) :
    2 ^ (n / 3) ≤ Ssize := by
  classical
  have hgate : ∀ γ : Fin Ssize,
      2 ^ (n / 3) * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        g (permSet n σ) = γ).card ≤ Nat.factorial n := by
    intro γ
    let fib := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => g (permSet n σ) = γ
    rcases fib.eq_empty_or_nonempty with hfe | ⟨σ₀, hσ₀⟩
    · change 2 ^ (n / 3) * fib.card ≤ Nat.factorial n
      rw [hfe, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
    · have hγ : g (permSet n σ₀) = γ := (Finset.mem_filter.mp hσ₀).2
      have hm₀ : permSet n σ₀ ∈ permColl n := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨hdisj₀, hun₀, hlt₀, hle₀, hsound₀⟩ := hcov (permSet n σ₀) hm₀
      let A₀ := A (permSet n σ₀)
      let R₀ : Finset (Fin n) := A₀.image fun idx => (finProdFinEquiv.symm idx).1
      let C₀ : Finset (Fin n) := A₀.image fun idx => (finProdFinEquiv.symm idx).2
      have hA₀_sub : A₀ ⊆ permSet n σ₀ := by rw [← hun₀]; exact Finset.subset_union_left
      have hR₀_card : R₀.card = A₀.card := by
        refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq => ?_
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (hA₀_sub hx₁)
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (hA₀_sub hx₂)
        simp only [Equiv.symm_apply_apply] at heq
        subst heq
        rfl
      have hC₀_card : C₀.card = A₀.card := by
        refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq => ?_
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (hA₀_sub hx₁)
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (hA₀_sub hx₂)
        simp only [Equiv.symm_apply_apply] at heq
        have hi : i₁ = i₂ := σ₀.injective heq
        subst hi
        rfl
      have hfib_sub : fib ⊆ Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          ∀ i ∈ R₀, σ i ∈ C₀ := by
        intro σ hσ
        rw [Finset.mem_filter] at hσ ⊢
        refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
        have hm : permSet n σ ∈ permColl n := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        obtain ⟨hdisj, hun, _, _, hsound⟩ := hcov (permSet n σ) hm
        obtain ⟨m', hm', hm'sub⟩ := hsound₀ (permSet n σ) hm (hγ.trans hσ.2.symm)
        obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hm'
        obtain ⟨m'', hm'', hm''sub⟩ := hsound (permSet n σ₀) hm₀ (hσ.2.trans hγ.symm)
        obtain ⟨τ₂, _, rfl⟩ := Finset.mem_image.mp hm''
        have hBcard : (B (permSet n σ)).card + (A (permSet n σ)).card = n := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr
            (by rw [Finset.inter_comm, hdisj])), Finset.union_comm, hun, card_permSet]
        have hB₀card : (B (permSet n σ₀)).card + A₀.card = n := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr
            (by rw [Finset.inter_comm, hdisj₀])), Finset.union_comm, hun₀, card_permSet]
        have hcard1 : n ≤ A₀.card + (B (permSet n σ)).card := by
          calc n = (permSet n τ).card := (card_permSet n τ).symm
            _ ≤ (A₀ ∪ B (permSet n σ)).card := Finset.card_le_card hm'sub
            _ ≤ A₀.card + (B (permSet n σ)).card := Finset.card_union_le _ _
        have hcard2 : n ≤ (A (permSet n σ)).card + (B (permSet n σ₀)).card := by
          calc n = (permSet n τ₂).card := (card_permSet n τ₂).symm
            _ ≤ (A (permSet n σ) ∪ B (permSet n σ₀)).card := Finset.card_le_card hm''sub
            _ ≤ (A (permSet n σ)).card + (B (permSet n σ₀)).card := Finset.card_union_le _ _
        have hAeq : (A (permSet n σ)).card = A₀.card := by omega
        have hUcard : (A₀ ∪ B (permSet n σ)).card = A₀.card + (B (permSet n σ)).card := by
          have hle1 : (permSet n τ).card ≤ (A₀ ∪ B (permSet n σ)).card :=
            Finset.card_le_card hm'sub
          rw [card_permSet] at hle1
          have hle2 := Finset.card_union_le A₀ (B (permSet n σ))
          omega
        have hdisj0σ : A₀ ∩ B (permSet n σ) = ∅ := by
          rw [← Finset.disjoint_iff_inter_eq_empty]
          exact Finset.card_union_eq_card_add_card.mp hUcard
        have hm'eq : permSet n τ = A₀ ∪ B (permSet n σ) := by
          apply Finset.eq_of_subset_of_card_le hm'sub
          rw [hUcard, card_permSet]
          omega
        have hτ_on_R₀ : ∀ i' ∈ R₀, finProdFinEquiv (i', σ₀ i') ∈ A₀ ∧
            σ₀ i' ∈ C₀ ∧ τ i' = σ₀ i' := by
          intro i' hi'
          rw [Finset.mem_image] at hi'
          rcases hi' with ⟨idx, hidxA, rfl⟩
          obtain ⟨r, _, hr_eq⟩ := Finset.mem_image.mp (hA₀_sub hidxA)
          have hidx1 : (finProdFinEquiv.symm idx).1 = r := by
            rw [← hr_eq, Equiv.symm_apply_apply]
          rw [hidx1]
          have hidxA' : finProdFinEquiv (r, σ₀ r) ∈ A₀ := hr_eq.symm ▸ hidxA
          have hmem_τ : finProdFinEquiv (r, σ₀ r) ∈ permSet n τ :=
            hm'eq.symm ▸ Finset.mem_union_left _ hidxA'
          rw [permSet, Finset.mem_image] at hmem_τ
          rcases hmem_τ with ⟨r', _, hr'⟩
          have hp := Prod.ext_iff.mp (finProdFinEquiv.injective hr')
          have hr_eq' : r' = r := hp.1
          subst hr_eq'
          refine ⟨hidxA', Finset.mem_image.mpr ⟨_, hidxA', by simp⟩, hp.2⟩
        have hτ_bij : ∀ x ∈ R₀, τ x ∈ C₀ := fun x hx => by
          rw [(hτ_on_R₀ x hx).2.2]
          exact (hτ_on_R₀ x hx).2.1
        have hτ_notin : ∀ x ∉ R₀, τ x ∉ C₀ := by
          intro x hx hmem
          have hsub : R₀.image τ ⊆ C₀ := fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
            exact hτ_bij z hz
          have himg : R₀.image τ = C₀ := Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_image_of_injective _ τ.injective, hR₀_card, hC₀_card])
          rw [← himg, Finset.mem_image] at hmem
          rcases hmem with ⟨z, hz, hzx⟩
          exact hx (τ.injective hzx ▸ hz)
        have hB_sub : ∀ x, finProdFinEquiv (x, σ x) ∈ B (permSet n σ) → x ∉ R₀ ∧ σ x ∉ C₀ := by
          intro x hxB
          have hxτ : finProdFinEquiv (x, σ x) ∈ permSet n τ :=
            hm'eq.symm ▸ Finset.mem_union_right _ hxB
          obtain ⟨x', _, hx'⟩ := Finset.mem_image.mp hxτ
          have hp := (finProdFinEquiv.injective hx')
          simp only [Prod.mk.injEq] at hp
          rcases hp with ⟨hx_eq, hτ_eq⟩
          subst hx_eq
          rw [← hτ_eq]
          constructor
          · intro hxR
            have hA := (hτ_on_R₀ x' hxR).1
            rw [Finset.eq_empty_iff_forall_notMem] at hdisj0σ
            exact hdisj0σ (finProdFinEquiv (x', σ₀ x'))
              (Finset.mem_inter.mpr ⟨hA, by
                rw [← (hτ_on_R₀ x' hxR).2.2, hτ_eq]
                exact hxB⟩)
          · intro hσC
            have hxR : x' ∈ R₀ := by
              by_contra hnR
              exact hτ_notin x' hnR hσC
            have hA := (hτ_on_R₀ x' hxR).1
            rw [Finset.eq_empty_iff_forall_notMem] at hdisj0σ
            exact hdisj0σ (finProdFinEquiv (x', σ₀ x'))
              (Finset.mem_inter.mpr ⟨hA, by
                rw [← (hτ_on_R₀ x' hxR).2.2, hτ_eq]
                exact hxB⟩)
        have hB_row_eq : (B (permSet n σ)).image (fun idx => (finProdFinEquiv.symm idx).1) =
            Finset.univ \ R₀ := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            rcases Finset.mem_image.mp hx with ⟨idx, hidxB, rfl⟩
            have hmemσ : idx ∈ permSet n σ := hun ▸ Finset.mem_union_right _ hidxB
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hmemσ
            rw [Equiv.symm_apply_apply]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hB_sub r hidxB).1⟩
          · have hB_inj : Set.InjOn (fun idx => (finProdFinEquiv.symm idx).1)
                (B (permSet n σ) : Set (Fin (n * n))) := fun x₁ hx₁ x₂ hx₂ he => by
              have h1 := hun ▸ Finset.mem_union_right _ hx₁
              have h2 := hun ▸ Finset.mem_union_right _ hx₂
              obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp h2
              simp only [Equiv.symm_apply_apply] at he
              subst he
              rfl
            rw [Finset.card_image_of_injOn hB_inj,
              Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin]
            omega
        have hσ_notR_in_B : ∀ x ∉ R₀, finProdFinEquiv (x, σ x) ∈ B (permSet n σ) := by
          intro x hx
          have hmem : x ∈ Finset.univ \ R₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
          rw [← hB_row_eq, Finset.mem_image] at hmem
          rcases hmem with ⟨idx, hidxB, hidx_eq⟩
          have hmemσ : idx ∈ permSet n σ := hun ▸ Finset.mem_union_right _ hidxB
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hmemσ
          rw [Equiv.symm_apply_apply] at hidx_eq
          rwa [← hidx_eq]
        have hσ_notR : ∀ x ∉ R₀, σ x ∉ C₀ := fun x hx => (hB_sub x (hσ_notR_in_B x hx)).2
        by_contra hnotC
        have himg_compl : (Finset.univ \ R₀).image σ = Finset.univ \ C₀ := by
          apply Finset.eq_of_subset_of_card_le
          · intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hσ_notR x (Finset.mem_sdiff.mp hx).2⟩
          · rw [Finset.card_image_of_injective _ σ.injective,
              Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin, hR₀_card, hC₀_card]
        have hσi_comp : σ i ∈ Finset.univ \ C₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotC⟩
        rw [← himg_compl, Finset.mem_image] at hσi_comp
        rcases hσi_comp with ⟨x, hx, hxi⟩
        exact (Finset.mem_sdiff.mp hx).2 (σ.injective hxi ▸ hi)
      have hfib_le := (Finset.card_le_card hfib_sub).trans
        (card_perm_fixing_subset_le R₀ C₀ (hR₀_card.trans hC₀_card.symm))
      have hchoose := two_pow_div_three_le_choose (n := n) (a := A₀.card)
        (Nat.le_of_lt hlt₀) hle₀
      rw [hR₀_card] at hfib_le
      have hle_n : A₀.card ≤ n := by
        have h1 : A₀.card ≤ (permSet n σ₀).card := Finset.card_le_card hA₀_sub
        rwa [card_permSet] at h1
      calc 2 ^ (n / 3) * fib.card
          ≤ Nat.choose n A₀.card * (Nat.factorial A₀.card * Nat.factorial (n - A₀.card)) :=
            Nat.mul_le_mul hchoose hfib_le
        _ = Nat.choose n A₀.card * Nat.factorial A₀.card * Nat.factorial (n - A₀.card) := by
            rw [mul_assoc]
        _ = Nat.factorial n := Nat.choose_mul_factorial_mul_factorial hle_n
  have hsum_card : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
      ∑ γ : Fin Ssize, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        g (permSet n σ) = γ).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun σ => g (permSet n σ))
      (fun _ _ => Finset.mem_univ _)]
  have htot : 2 ^ (n / 3) * Nat.factorial n ≤ Ssize * Nat.factorial n := by
    calc 2 ^ (n / 3) * Nat.factorial n
        = 2 ^ (n / 3) * (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
            rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      _ = ∑ γ : Fin Ssize, 2 ^ (n / 3) *
            (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => g (permSet n σ) = γ).card := by
            rw [hsum_card, Finset.mul_sum]
      _ ≤ ∑ _γ : Fin Ssize, Nat.factorial n := Finset.sum_le_sum fun γ _ => hgate γ
      _ = Ssize * Nat.factorial n := by simp
  exact Nat.le_of_mul_le_mul_right htot (Nat.factorial_pos n)

/-- Any circuit over `MinPlusReal` functionally computing `perm_n` (`3 ≤ n`) has size at least
`2 ^ (n / 3)` (`§3.2`). -/
theorem perm_circuit_lower_bound_real {n : ℕ} (hn : 3 ≤ n)
    (C : Circuit (arithSignature MinPlusReal) (n * n) 1)
    (hC : ComputesPolyFun C ((genericMatrix MinPlusReal n).permanent)) :
    2 ^ (n / 3) ≤ C.size := by
  have hunif : ∀ m ∈ permColl n, m.card = n := fun m hm => by
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hm
    exact card_permSet n σ
  have hCsub : ComputesPolyFun C (subsetPoly MinPlusReal (permColl n)) := by
    simpa only [subsetPoly_permColl] using hC
  obtain ⟨g, A, B, hcov⟩ := circuit_rectangle_cover_real (permColl n) hunif hn C hCsub
  exact perm_rect_cover_bound hn g A B hcov

/-- Any circuit over `MinPlusNNReal` functionally computing `perm_n` (`3 ≤ n`) has size at least
`2 ^ (n / 3)` (`§3.2`). -/
theorem perm_circuit_lower_bound_nnreal {n : ℕ} (hn : 3 ≤ n)
    (C : Circuit (arithSignature MinPlusNNReal) (n * n) 1)
    (hC : ComputesPolyFun C ((genericMatrix MinPlusNNReal n).permanent)) :
    2 ^ (n / 3) ≤ C.size := by
  have hunif : ∀ m ∈ permColl n, m.card = n := fun m hm => by
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hm
    exact card_permSet n σ
  have hCsub : ComputesPolyFun C (subsetPoly MinPlusNNReal (permColl n)) := by
    simpa only [subsetPoly_permColl] using hC
  obtain ⟨g, A, B, hcov⟩ := circuit_rectangle_cover_nnreal (permColl n) hunif hn C hCsub
  exact perm_rect_cover_bound hn g A B hcov

theorem sq_lt_two_pow {t : ℕ} (ht : 5 ≤ t) : t ^ 2 < 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := hstep
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (k + 1) := by ring

theorem exists_poly_lt_two_pow_strict (C p : ℕ) : ∃ m : ℕ, C * m ^ p + C < 2 ^ m := by
  let j := max 5 (C + p + 4)
  have hj5 : 5 ≤ j := le_max_left _ _
  have hj_sq : j ^ 2 < 2 ^ j := sq_lt_two_pow hj5
  have hC2 : C + 1 < 2 ^ (C + 1) := Nat.lt_two_pow_self
  have hexp : 1 + (C + 1) + p * j ≤ 2 ^ j := by
    have hjp : C + p + 4 ≤ j := le_max_right _ _
    have hp : p + 2 ≤ j := by omega
    have h1 : p * j ≤ (j - 2) * j := Nat.mul_le_mul_right j (by omega)
    have hsub : (j - 2) * j + 2 * j = j * j := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hlt : 1 + (C + 1) + p * j < j * j := by
      have : 1 + (C + 1) < 2 * j := by omega
      omega
    have hsq : j * j = j ^ 2 := by ring
    omega
  refine ⟨2 ^ j, ?_⟩
  have h1 : 1 ≤ (2 ^ j) ^ p := Nat.one_le_pow p (2 ^ j) (pow_pos (by decide) j)
  have hlt1 : C * (2 ^ j) ^ p + C < (C + 1) * (2 ^ j) ^ p + (C + 1) := by
    have hmul : C * (2 ^ j) ^ p + (2 ^ j) ^ p = (C + 1) * (2 ^ j) ^ p := by ring
    omega
  have hle2 : (C + 1) * (2 ^ j) ^ p + (C + 1) ≤ 2 * (C + 1) * 2 ^ (j * p) := by
    rw [← pow_mul]
    have hleC : C + 1 ≤ (C + 1) * 2 ^ (j * p) :=
      Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
    calc (C + 1) * 2 ^ (j * p) + (C + 1)
        ≤ (C + 1) * 2 ^ (j * p) + (C + 1) * 2 ^ (j * p) := Nat.add_le_add_left hleC _
      _ = 2 * (C + 1) * 2 ^ (j * p) := by ring
  have hle3 : 2 * (C + 1) * 2 ^ (j * p) ≤ 2 * 2 ^ (C + 1) * 2 ^ (p * j) := by
    rw [mul_comm j p]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hC2.le)
  have heq4 : 2 * 2 ^ (C + 1) * 2 ^ (p * j) = 2 ^ (1 + (C + 1) + p * j) := by
    calc 2 * 2 ^ (C + 1) * 2 ^ (p * j)
        = 2 ^ 1 * 2 ^ (C + 1) * 2 ^ (p * j) := by ring
      _ = 2 ^ (1 + (C + 1)) * 2 ^ (p * j) := by rw [← pow_add]
      _ = 2 ^ (1 + (C + 1) + p * j) := by rw [← pow_add]
  exact lt_of_lt_of_le (lt_of_lt_of_le hlt1 hle2)
    (hle3.trans (heq4.symm ▸ Nat.pow_le_pow_right (by decide) hexp))

private theorem not_polynomiallyBounded_two_pow_div (d : ℕ) (hd : 1 ≤ d) :
    ¬ PolynomiallyBounded (fun n => 2 ^ (n / d)) := by
  intro hpb
  obtain ⟨A, k, hk⟩ := polynomiallyBounded_iff_le.mp hpb
  let C' := A * (d + 1) ^ k + 1
  have hlin : ∀ m, 2 ^ m ≤ C' * m ^ k + C' := fun m => by
    rcases eq_or_ne m 0 with rfl | hm0
    · exact Nat.le_add_left 1 _ |>.trans (Nat.le_add_left _ _)
    · have hm := hk (m * d)
      rw [Nat.mul_div_cancel _ hd] at hm
      have hmd : m * d + 1 ≤ (d + 1) * m := by
        have : 1 ≤ m := Nat.pos_of_ne_zero hm0
        nlinarith
      calc 2 ^ m ≤ A * (m * d + 1) ^ k := hm
        _ ≤ A * ((d + 1) * m) ^ k := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hmd k)
        _ = (A * (d + 1) ^ k) * m ^ k := by rw [mul_pow]; ring
        _ ≤ C' * m ^ k + C' := by
            have h1 : A * (d + 1) ^ k ≤ C' := Nat.le_add_right _ _
            exact (Nat.mul_le_mul_right _ h1).trans (Nat.le_add_right _ _)
  obtain ⟨m, hm⟩ := exists_poly_lt_two_pow_strict C' k
  exact (not_le_of_gt hm) (hlin m)

/-- Over `MinPlusReal`, `permFamily MinPlusReal ∉ VPFun MinPlusReal` (`§3.2`). -/
theorem permFamily_not_mem_vpFun_real : permFamily MinPlusReal ∉ VPFun MinPlusReal := by
  intro ⟨_, c, hsz, hev⟩
  have hbd : PolynomiallyBounded (fun n => 2 ^ (n / 3)) :=
    (hsz.add (PolynomiallyBounded.const 8)).mono_of_le fun n => by
      rcases lt_or_ge n 3 with h | h
      · have hdiv : n / 3 = 0 := Nat.div_eq_of_lt h
        rw [hdiv, pow_zero]
        exact (by decide : 1 ≤ 8).trans (Nat.le_add_left 8 _)
      · exact (perm_circuit_lower_bound_real h (c n) (hev n)).trans (Nat.le_add_right _ _)
  exact not_polynomiallyBounded_two_pow_div 3 (by decide) hbd

/-- Over `MinPlusNNReal`, `permFamily MinPlusNNReal ∉ VPFun MinPlusNNReal` (`§3.2`). -/
theorem permFamily_not_mem_vpFun_nnreal : permFamily MinPlusNNReal ∉ VPFun MinPlusNNReal := by
  intro ⟨_, c, hsz, hev⟩
  have hbd : PolynomiallyBounded (fun n => 2 ^ (n / 3)) :=
    (hsz.add (PolynomiallyBounded.const 8)).mono_of_le fun n => by
      rcases lt_or_ge n 3 with h | h
      · have hdiv : n / 3 = 0 := Nat.div_eq_of_lt h
        rw [hdiv, pow_zero]
        exact (by decide : 1 ≤ 8).trans (Nat.le_add_left 8 _)
      · exact (perm_circuit_lower_bound_nnreal h (c n) (hev n)).trans (Nat.le_add_right _ _)
  exact not_polynomiallyBounded_two_pow_div 3 (by decide) hbd

end PermLowerBound

end Papers.lipics_icalp_2026_132
