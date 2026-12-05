module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "The Thue-Morse Transform",
   arXiv:2604.06243, https://arxiv.org/abs/2604.06243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2604_06243.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum

/-!
# The Thue-Morse Transform: Prouhet-Tarry-Escott Identities

This module formalizes the Prouhet-Tarry-Escott (PTE) problem setup from the Notations section
and Section 3 of Benoit Cloitre's *The Thue-Morse Transform*
(`arXiv:2604.06243`), proving that every iterate `orbit m` of the Thue-Morse transform produces
Prouhet-Tarry-Escott partitions on initial dyadic blocks `[0, 2^M)`, and resolving Layman's
question at `m = 2`.

## Main declarations

- `IsPTESolution`, `isPTESolution_def`, `isPTESolution_iff`, `IsPTESolution.of_signed_sum_eq_zero`,
  `IsIdealPTESolution`: the Prouhet-Tarry-Escott problem of degree `d` and ideal solutions.
- `X_sub_one_pow_dvd_iff_forall_iterate_derivative_eval_one`,
  `iterate_derivative_eval_one_finset_sum`,
  `forall_weighted_pow_sum_eq_zero_iff_forall_descFactorial`,
  `X_sub_one_pow_dvd_diff_iff_forall_pow_sum_eq`, `IsPTESolution.iff_X_sub_one_pow_dvd`:
  equivalence between order of vanishing at `x = 1`, vanishing of factorial moments, and equality
  of power sums up to degree `d`.
- `signedGenPoly`, `signedGenPoly_def`, `signedGenPoly_eq_prod`, `signedGenPoly_ne_zero`,
  `rootMultiplicity_one_signedGenPoly`, `X_sub_one_pow_dvd_signedGenPoly_iff`,
  `isPTESolution_xorFinset`, `sum_pow_ne_of_xorFinset`: product factorization of the signed
  generating polynomial, exact multiplicity `|S|` at `x = 1`, and the resulting PTE partitions of
  cardinality `2 ^ (M - 1)` and sharp degree `|S| - 1`.
- `maskSubset`, `maskSubset_def`, `filter_orbit_ne`, `isPTESolution_orbit`,
  `image_zeroPos_orbit_eq_filter`, `image_onePos_orbit_eq_filter`,
  `isPTESolution_zeroPos_onePos_orbit`: PTE partitions induced by the generalized evil and odious
  numbers of `orbit m`.
- `maskSubset_two_eq_filter_even`, `card_maskSubset_two`, `isPTESolution_orbit_two`,
  `isPTESolution_zeroPos_onePos_orbit_two`, `not_isIdealPTESolution_orbit_two`: specialization to
  `m = 2` (degree `(M + 1) / 2 - 1`), answering Layman's question, plus `m = 1` and a small
  benchmark verification.

## Source correspondence

- Notations and definitions (lines 101–115): `IsPTESolution`, `IsIdealPTESolution`.
- Section 3 (`\label{sec:PTE}`, lines 532–537):
  `X_sub_one_pow_dvd_iff_forall_iterate_derivative_eval_one`,
  `forall_weighted_pow_sum_eq_zero_iff_forall_descFactorial`,
  `X_sub_one_pow_dvd_diff_iff_forall_pow_sum_eq`, `IsPTESolution.iff_X_sub_one_pow_dvd`.
- `\label{lem:factorisation-PTE}` (lines 539–556): `signedGenPoly`, `signedGenPoly_eq_prod`,
  `signedGenPoly_ne_zero`, `rootMultiplicity_one_signedGenPoly`,
  `X_sub_one_pow_dvd_signedGenPoly_iff`, `card_filter_xorFinset_false`,
  `card_filter_xorFinset_true`, `disjoint_filter_xorFinset`, `isPTESolution_xorFinset`,
  `sum_pow_ne_of_xorFinset`.
- `\label{cor:PTE-am}` (lines 558–567, 576): `maskSubset`, `orbit_eq_xorFinset_maskSubset`,
  `image_zeroPos_orbit_eq_filter`, `image_onePos_orbit_eq_filter`, `filter_orbit_ne`,
  `isPTESolution_orbit`, `isPTESolution_zeroPos_onePos_orbit`, `sum_zeroPos_pow_eq_sum_onePos_pow`.
- `\label{cor:PTE-Layman}` (lines 569–574): `maskSubset_two_eq_filter_even`,
  `card_maskSubset_two`, `isPTESolution_orbit_two`, `isPTESolution_zeroPos_onePos_orbit_two`,
  `not_isIdealPTESolution_orbit_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_06243

/-! ### The Prouhet-Tarry-Escott problem -/

/-- Two finite sets `A, B ⊂ ℕ` form a **Prouhet-Tarry-Escott solution** of degree `d` if `A ≠ B`,
`|A| = |B|`, and `∑ x ∈ A, x ^ k = ∑ y ∈ B, y ^ k` for every `0 ≤ k ≤ d`. -/
def IsPTESolution (d : ℕ) (A B : Finset ℕ) : Prop :=
  A ≠ B ∧ A.card = B.card ∧ ∀ k ≤ d, ∑ x ∈ A, x ^ k = ∑ y ∈ B, y ^ k

/-- Definitional unfolding of `IsPTESolution`. -/
theorem isPTESolution_def (d : ℕ) (A B : Finset ℕ) :
    IsPTESolution d A B ↔ A ≠ B ∧ A.card = B.card ∧ ∀ k ≤ d, ∑ x ∈ A, x ^ k = ∑ y ∈ B, y ^ k :=
  Iff.rfl

/-- Characterization of `IsPTESolution`. -/
theorem isPTESolution_iff (d : ℕ) (A B : Finset ℕ) :
    IsPTESolution d A B ↔ A ≠ B ∧ A.card = B.card ∧ ∀ k ≤ d, ∑ x ∈ A, x ^ k = ∑ y ∈ B, y ^ k :=
  Iff.rfl

/-- Symmetry of `IsPTESolution`. -/
theorem IsPTESolution.symm {d : ℕ} {A B : Finset ℕ} (h : IsPTESolution d A B) :
    IsPTESolution d B A :=
  ⟨h.1.symm, h.2.1.symm, fun k hk ↦ (h.2.2 k hk).symm⟩

/-- Monotonicity of `IsPTESolution` with respect to decreasing the degree `d`. -/
theorem IsPTESolution.mono {d d' : ℕ} {A B : Finset ℕ} (hdd : d' ≤ d) (h : IsPTESolution d A B) :
    IsPTESolution d' A B :=
  ⟨h.1, h.2.1, fun k hk ↦ h.2.2 k (hk.trans hdd)⟩

/-- Construct `IsPTESolution d A B` from `A ≠ B` and vanishing of the integer-valued signed power
sums for all `k ≤ d` (the `k = 0` case gives `A.card = B.card` automatically). -/
theorem IsPTESolution.of_signed_sum_eq_zero {d : ℕ} {A B : Finset ℕ} (hne : A ≠ B)
    (hsum : ∀ k ≤ d, ∑ x ∈ A, (x : ℤ) ^ k - ∑ y ∈ B, (y : ℤ) ^ k = 0) :
    IsPTESolution d A B := by
  have hpow : ∀ k ≤ d, ∑ x ∈ A, x ^ k = ∑ y ∈ B, y ^ k := by
    intro k hk
    have hzk := sub_eq_zero.mp (hsum k hk)
    apply Nat.cast_injective (R := ℤ)
    simpa only [Nat.cast_sum, Nat.cast_pow] using hzk
  have hcard : A.card = B.card := by
    simpa only [pow_zero, Finset.sum_const, smul_eq_mul, mul_one] using hpow 0 (Nat.zero_le d)
  exact ⟨hne, hcard, hpow⟩

/-- A Prouhet-Tarry-Escott solution `A, B` of degree `d` is **ideal** if `|A| = d + 1`. -/
def IsIdealPTESolution (d : ℕ) (A B : Finset ℕ) : Prop :=
  IsPTESolution d A B ∧ A.card = d + 1

/-- Definitional unfolding of `IsIdealPTESolution`. -/
theorem isIdealPTESolution_def (d : ℕ) (A B : Finset ℕ) :
    IsIdealPTESolution d A B ↔ IsPTESolution d A B ∧ A.card = d + 1 := Iff.rfl

/-- Characterization of `IsIdealPTESolution`. -/
theorem isIdealPTESolution_iff (d : ℕ) (A B : Finset ℕ) :
    IsIdealPTESolution d A B ↔ IsPTESolution d A B ∧ A.card = d + 1 := Iff.rfl

/-! ### Order of vanishing at x = 1, factorial moments, and power sums -/

/-- Divisibility by `(X - C a) ^ n` in `ℤ[X]` is equivalent to vanishing of the first `n`
iterated derivatives at `a`. -/
theorem X_sub_C_pow_dvd_iff_forall_iterate_derivative_eval (P : Polynomial ℤ) (a : ℤ) (n : ℕ) :
    (Polynomial.X - Polynomial.C a) ^ n ∣ P ↔
      ∀ k < n, (Polynomial.derivative^[k] P).eval a = 0 := by
  have hdiv :
      (Polynomial.X - Polynomial.C a) ^ n ∣ P ↔ Polynomial.X ^ n ∣ Polynomial.taylor a P := by
    constructor
    · rintro ⟨Q, hQ⟩
      refine ⟨Q.comp (Polynomial.X + Polynomial.C a), ?_⟩
      rw [Polynomial.taylor_apply, hQ, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    · rintro ⟨Q, hQ⟩
      refine ⟨Q.comp (Polynomial.X - Polynomial.C a), ?_⟩
      have hcomp := congrArg (fun R ↦ R.comp (Polynomial.X - Polynomial.C a)) hQ
      rw [Polynomial.taylor_apply, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.X_comp] at hcomp
      exact hcomp
  rw [hdiv, Polynomial.X_pow_dvd_iff]
  refine forall₂_congr fun k _ ↦ ?_
  rw [Polynomial.taylor_coeff]
  have hfac : (k.factorial : ℤ) * (Polynomial.hasseDeriv k P).eval a =
      (Polynomial.derivative^[k] P).eval a := by
    have hfn := congrArg (fun f ↦ (f P).eval a) (Polynomial.factorial_smul_hasseDeriv (R := ℤ) k)
    simpa [LinearMap.smul_apply, smul_eq_mul] using hfn
  have hne : (k.factorial : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← hfac, mul_eq_zero, or_iff_right hne]

/-- Divisibility by `(X - 1) ^ (d + 1)` in `ℤ[X]` is equivalent to vanishing of all iterated
derivatives at `1` of order `k ≤ d`. -/
theorem X_sub_one_pow_dvd_iff_forall_iterate_derivative_eval_one (P : Polynomial ℤ) (d : ℕ) :
    (Polynomial.X - 1) ^ (d + 1) ∣ P ↔ ∀ k ≤ d, (Polynomial.derivative^[k] P).eval 1 = 0 := by
  rw [← Polynomial.C_1, X_sub_C_pow_dvd_iff_forall_iterate_derivative_eval]
  simp_rw [Nat.lt_succ_iff]

/-- The `k`-th iterated derivative of a finite integer-weighted polynomial `∑ n ∈ U, c n * X ^ n`
evaluated at `1` equals the signed `k`-th factorial moment `∑ n ∈ U, c n * n.descFactorial k`. -/
theorem iterate_derivative_eval_one_finset_sum (U : Finset ℕ) (c : ℕ → ℤ) (k : ℕ) :
    (Polynomial.derivative^[k] (∑ n ∈ U, Polynomial.C (c n) * Polynomial.X ^ n)).eval 1 =
      ∑ n ∈ U, c n * (n.descFactorial k : ℤ) := by
  rw [Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul,
    Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]

/-- The `k`-th iterated derivative of `(∑ x ∈ A, X ^ x) - ∑ y ∈ B, X ^ y` evaluated at `1`
equals the difference of the `k`-th factorial moments of `A` and `B`. -/
theorem iterate_derivative_eval_one_diff (A B : Finset ℕ) (k : ℕ) :
    (Polynomial.derivative^[k]
        ((∑ x ∈ A, (Polynomial.X : Polynomial ℤ) ^ x) - ∑ y ∈ B, Polynomial.X ^ y)).eval 1 =
      (∑ x ∈ A, (x.descFactorial k : ℤ)) - ∑ y ∈ B, (y.descFactorial k : ℤ) := by
  have hA := iterate_derivative_eval_one_finset_sum A (fun _ ↦ 1) k
  have hB := iterate_derivative_eval_one_finset_sum B (fun _ ↦ 1) k
  simp only [Polynomial.C_1, one_mul] at hA hB
  rw [Polynomial.iterate_derivative_sub, Polynomial.eval_sub, hA, hB]

private lemma prod_range_int_sub_eq_descFactorial (n k : ℕ) :
    (∏ i ∈ Finset.range k, ((n : ℤ) - i)) = (n.descFactorial k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
    by_cases hkn : k ≤ n
    · rw [Nat.cast_mul, Nat.cast_sub hkn]
      ring
    · have hlt : n < k := Nat.lt_of_not_ge hkn
      have hsub : n - k = 0 := Nat.sub_eq_zero_of_le hlt.le
      rw [hsub, zero_mul, Nat.cast_zero, Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero,
        zero_mul]

private lemma descFactorial_eq_sum_coeff_pow (k n : ℕ) :
    (n.descFactorial k : ℤ) =
      ∑ j ∈ Finset.range (k + 1),
        (∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℤ))).coeff j * (n : ℤ) ^ j := by
  let Q : Polynomial ℤ := ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℤ))
  have hdeg : Q.natDegree < k + 1 := by
    have hle :
        Q.natDegree ≤ ∑ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℤ)).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have hsum : ∑ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℤ)).natDegree ≤ k := by
      calc
        ∑ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℤ)).natDegree
            ≤ ∑ _i ∈ Finset.range k, 1 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact (Polynomial.natDegree_X_sub_C (i : ℤ)).le
        _ = k := by simp
    exact (hle.trans hsum).trans_lt (Nat.lt_succ_self k)
  have heval : Q.eval (n : ℤ) = (n.descFactorial k : ℤ) := by
    dsimp [Q]
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact prod_range_int_sub_eq_descFactorial n k
  have hsum := congrArg (Polynomial.eval (n : ℤ)) (Polynomial.as_sum_range' Q (k + 1) hdeg)
  rw [Polynomial.eval_finsetSum] at hsum
  simp only [Polynomial.eval_monomial] at hsum
  exact heval.symm.trans hsum

/-- For any finite set `U ⊂ ℕ` and weights `c : ℕ → ℤ`, vanishing of the weighted power sums
`∑ n ∈ U, c n * n ^ k = 0` for `k ≤ d` is equivalent to vanishing of the weighted factorial
moments `∑ n ∈ U, c n * n.descFactorial k = 0` for `k ≤ d`. -/
theorem forall_weighted_pow_sum_eq_zero_iff_forall_descFactorial (U : Finset ℕ) (c : ℕ → ℤ)
    (d : ℕ) :
    (∀ k ≤ d, ∑ n ∈ U, c n * (n : ℤ) ^ k = 0) ↔
      ∀ k ≤ d, ∑ n ∈ U, c n * (n.descFactorial k : ℤ) = 0 := by
  constructor
  · intro hpow k hk
    have hterm : ∀ n ∈ U, c n * (n.descFactorial k : ℤ) =
        ∑ j ∈ Finset.range (k + 1),
          (∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℤ))).coeff j *
            (c n * (n : ℤ) ^ j) := by
      intro n _
      rw [descFactorial_eq_sum_coeff_pow k n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [← Finset.mul_sum, hpow j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk),
      mul_zero]
  · intro hdesc k hk
    have hterm : ∀ n ∈ U, c n * (n : ℤ) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          (Nat.stirlingSecond k j : ℤ) * (c n * (n.descFactorial j : ℤ)) := by
      intro n _
      have hst : (n : ℤ) ^ k =
          ∑ j ∈ Finset.range (k + 1),
            (Nat.stirlingSecond k j : ℤ) * (n.descFactorial j : ℤ) := by
        exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n k
      rw [hst, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [← Finset.mul_sum, hdesc j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk),
      mul_zero]

/-- For a finite weighted generating polynomial `∑ n ∈ U, C (c n) * X ^ n`, divisibility by
`(X - 1) ^ (d + 1)` is equivalent to vanishing of the weighted power sums for all `k ≤ d`. -/
theorem X_sub_one_pow_dvd_sum_iff_forall_pow_sum_eq_zero (U : Finset ℕ) (c : ℕ → ℤ) (d : ℕ) :
    (Polynomial.X - 1) ^ (d + 1) ∣ (∑ n ∈ U, Polynomial.C (c n) * Polynomial.X ^ n) ↔
      ∀ k ≤ d, ∑ n ∈ U, c n * (n : ℤ) ^ k = 0 := by
  rw [X_sub_one_pow_dvd_iff_forall_iterate_derivative_eval_one,
    forall_weighted_pow_sum_eq_zero_iff_forall_descFactorial]
  refine forall₂_congr fun k _ ↦ ?_
  rw [iterate_derivative_eval_one_finset_sum]

/-- For two finite sets `A, B ⊂ ℕ`, divisibility of `(∑ x ∈ A, X ^ x) - (∑ y ∈ B, X ^ y)` by
`(X - 1) ^ (d + 1)` in `ℤ[X]` is equivalent to equality of the `k`-th power sums of `A` and `B`
for all `k ≤ d`. -/
theorem X_sub_one_pow_dvd_diff_iff_forall_pow_sum_eq (A B : Finset ℕ) (d : ℕ) :
    (Polynomial.X - 1) ^ (d + 1) ∣
        ((∑ x ∈ A, (Polynomial.X : Polynomial ℤ) ^ x) - ∑ y ∈ B, Polynomial.X ^ y) ↔
      ∀ k ≤ d, ∑ x ∈ A, x ^ k = ∑ y ∈ B, y ^ k := by
  classical
  rw [X_sub_one_pow_dvd_iff_forall_iterate_derivative_eval_one]
  let U := A ∪ B
  let c : ℕ → ℤ := fun n ↦ (if n ∈ A then 1 else 0) - (if n ∈ B then 1 else 0)
  have hfiltA : U.filter (· ∈ A) = A :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr Finset.subset_union_left)
  have hfiltB : U.filter (· ∈ B) = B :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr Finset.subset_union_right)
  have hsumA : ∀ k, (∑ x ∈ A, (x.descFactorial k : ℤ)) =
      ∑ n ∈ U, (if n ∈ A then 1 else 0) * (n.descFactorial k : ℤ) := by
    intro k
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hfiltA]
  have hsumB : ∀ k, (∑ y ∈ B, (y.descFactorial k : ℤ)) =
      ∑ n ∈ U, (if n ∈ B then 1 else 0) * (n.descFactorial k : ℤ) := by
    intro k
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hfiltB]
  have hdesc_iff :
      (∀ k ≤ d,
        (Polynomial.derivative^[k]
          ((∑ x ∈ A, (Polynomial.X : Polynomial ℤ) ^ x) - ∑ y ∈ B, Polynomial.X ^ y)).eval 1 =
          0) ↔
        ∀ k ≤ d, ∑ n ∈ U, c n * (n.descFactorial k : ℤ) = 0 := by
    refine forall₂_congr fun k _ ↦ ?_
    rw [iterate_derivative_eval_one_diff, hsumA k, hsumB k, ← Finset.sum_sub_distrib]
    have hcongr :
        (∑ n ∈ U, ((if n ∈ A then (1 : ℤ) else 0) * (n.descFactorial k : ℤ) -
          (if n ∈ B then 1 else 0) * (n.descFactorial k : ℤ))) =
          ∑ n ∈ U, c n * (n.descFactorial k : ℤ) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [c]
      ring
    rw [hcongr]
  rw [hdesc_iff, ← forall_weighted_pow_sum_eq_zero_iff_forall_descFactorial]
  refine forall₂_congr fun k _ ↦ ?_
  have hpowA : (∑ x ∈ A, (x : ℤ) ^ k) = ∑ n ∈ U, (if n ∈ A then 1 else 0) * (n : ℤ) ^ k := by
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hfiltA]
  have hpowB : (∑ y ∈ B, (y : ℤ) ^ k) = ∑ n ∈ U, (if n ∈ B then 1 else 0) * (n : ℤ) ^ k := by
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hfiltB]
  have hc : ∑ n ∈ U, c n * (n : ℤ) ^ k = (∑ x ∈ A, (x : ℤ) ^ k) - ∑ y ∈ B, (y : ℤ) ^ k := by
    rw [hpowA, hpowB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [c]
    ring
  rw [hc, sub_eq_zero]
  norm_cast

/-- Equivalence between `IsPTESolution d A B` (given `A ≠ B`) and divisibility of
`(∑ x ∈ A, X ^ x) - ∑ y ∈ B, X ^ y` by `(X - 1) ^ (d + 1)`. -/
theorem IsPTESolution.iff_X_sub_one_pow_dvd {d : ℕ} {A B : Finset ℕ} (hne : A ≠ B) :
    IsPTESolution d A B ↔
      (Polynomial.X - 1) ^ (d + 1) ∣
        ((∑ x ∈ A, (Polynomial.X : Polynomial ℤ) ^ x) - ∑ y ∈ B, Polynomial.X ^ y) := by
  rw [X_sub_one_pow_dvd_diff_iff_forall_pow_sum_eq, isPTESolution_iff]
  constructor
  · exact fun h ↦ h.2.2
  · intro hpow
    have hcard : A.card = B.card := by
      simpa only [pow_zero, Finset.sum_const, smul_eq_mul, mul_one] using hpow 0 (Nat.zero_le d)
    exact ⟨hne, hcard, hpow⟩

/-- Construct `IsPTESolution d A B` from `A ≠ B` and divisibility of
`(∑ x ∈ A, X ^ x) - ∑ y ∈ B, X ^ y` by `(X - 1) ^ (d + 1)`. -/
theorem IsPTESolution.of_X_sub_one_pow_dvd {d : ℕ} {A B : Finset ℕ} (hne : A ≠ B)
    (hdvd : (Polynomial.X - 1) ^ (d + 1) ∣
      ((∑ x ∈ A, (Polynomial.X : Polynomial ℤ) ^ x) - ∑ y ∈ B, Polynomial.X ^ y)) :
    IsPTESolution d A B :=
  (IsPTESolution.iff_X_sub_one_pow_dvd hne).mpr hdvd

/-! ### Signed generating polynomials and factorization -/

/-- The signed generating polynomial `∑_{n=0}^{2^M - 1} (-1)^{f_S(n)} X^n ∈ ℤ[X]` associated to
`S ⊆ {0, ..., M - 1}` and `f_S(n) = xorFinset S n`. -/
noncomputable def signedGenPoly (M : ℕ) (S : Finset ℕ) : Polynomial ℤ :=
  ∑ n ∈ Finset.range (2 ^ M),
    Polynomial.C (if xorFinset S n then (-1 : ℤ) else 1) * Polynomial.X ^ n

/-- Definitional equation for `signedGenPoly`. -/
theorem signedGenPoly_def (M : ℕ) (S : Finset ℕ) :
    signedGenPoly M S =
      ∑ n ∈ Finset.range (2 ^ M),
        Polynomial.C (if xorFinset S n then (-1 : ℤ) else 1) * Polynomial.X ^ n :=
  rfl

/-- `signedGenPoly M S` written using integer coercion into `Polynomial ℤ`. -/
theorem signedGenPoly_eq_sum_intCast (M : ℕ) (S : Finset ℕ) :
    signedGenPoly M S =
      ∑ n ∈ Finset.range (2 ^ M),
        ((if xorFinset S n then (-1 : ℤ) else 1 : ℤ) : Polynomial ℤ) * Polynomial.X ^ n := by
  rw [signedGenPoly_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  cases xorFinset S n <;> simp

/-- `signedGenPoly M S` decomposes as the difference of the `X ^ n` sums over the `false` and
`true` fibers of `xorFinset S` in `Finset.range (2 ^ M)`. -/
theorem signedGenPoly_eq_diff (M : ℕ) (S : Finset ℕ) :
    signedGenPoly M S =
      (∑ x ∈ (Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = false,
          (Polynomial.X : Polynomial ℤ) ^ x) -
        ∑ y ∈ (Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = true, Polynomial.X ^ y := by
  rw [signedGenPoly_def, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  cases xorFinset S n <;> simp

@[simp]
theorem xorFinset_empty (n : ℕ) : xorFinset ∅ n = false := by
  simp [xorFinset_def]

@[simp]
theorem xorFinset_zero (S : Finset ℕ) : xorFinset S 0 = false := by
  simp [xorFinset_def]

private lemma testBit_two_pow_add_lt {M r p : ℕ} (hp : p < M) :
    (2 ^ M + r).testBit p = r.testBit p := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show p + 1 ≤ M by omega)
  have hpow : 2 ^ M = 2 ^ p * (2 * 2 ^ k) := by
    rw [hk, pow_add, pow_add, pow_one]
    ring
  rw [hpow, add_comm (2 ^ p * (2 * 2 ^ k)) r,
    Nat.add_mul_div_left r (2 * 2 ^ k) (Nat.two_pow_pos p), Nat.add_mul_mod_self_left]

private lemma testBit_two_pow_add_self {M r : ℕ} (hr : r < 2 ^ M) :
    (2 ^ M + r).testBit M = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : (2 ^ M + r) / 2 ^ M = 1 := by
    rw [add_comm, Nat.add_div_right _ (Nat.two_pow_pos M), Nat.div_eq_of_lt hr]
  rw [hdiv]
  decide

private lemma xorFinset_erase_of_lt (M : ℕ) (S : Finset ℕ) {n : ℕ} (hn : n < 2 ^ M) :
    xorFinset S n = xorFinset (S.erase M) n := by
  rw [xorFinset_def, xorFinset_def]
  refine congrArg (fun T : Finset ℕ ↦ decide (T.card % 2 = 1)) ?_
  ext p
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hpS, hbit⟩
    refine ⟨⟨?_, hpS⟩, hbit⟩
    rintro rfl
    rw [Nat.testBit_eq_false_of_lt hn] at hbit
    exact absurd hbit (by decide)
  · exact fun ⟨⟨_, hpS⟩, hbit⟩ ↦ ⟨hpS, hbit⟩

private lemma xorFinset_two_pow_add_of_mem {M : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.range (M + 1)) (hM : M ∈ S) {r : ℕ} (hr : r < 2 ^ M) :
    xorFinset S (2 ^ M + r) = !(xorFinset (S.erase M) r) := by
  rw [xorFinset_def, xorFinset_def]
  have hfilt : (S.filter fun p ↦ (2 ^ M + r).testBit p) =
      insert M ((S.erase M).filter fun p ↦ r.testBit p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hpS, hbit⟩
      by_cases hpm : p = M
      · exact Or.inl hpm
      · right
        have hpM : p < M := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hS hpS)))
          hpm
        rw [testBit_two_pow_add_lt hpM] at hbit
        exact ⟨⟨hpm, hpS⟩, hbit⟩
    · rintro (rfl | ⟨⟨hpm, hpS⟩, hbit⟩)
      · exact ⟨hM, testBit_two_pow_add_self hr⟩
      · have hpM : p < M := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hS hpS)))
          hpm
        exact ⟨hpS, (testBit_two_pow_add_lt hpM).symm ▸ hbit⟩
  have hnot : M ∉ (S.erase M).filter fun p ↦ r.testBit p := by simp
  rw [hfilt, Finset.card_insert_of_notMem hnot]
  rcases Nat.mod_two_eq_zero_or_one ((S.erase M).filter fun p ↦ r.testBit p).card with h | h <;>
    simp [Nat.add_mod, h]

private lemma xorFinset_two_pow_add_of_not_mem {M : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.range (M + 1)) (hM : M ∉ S) (r : ℕ) :
    xorFinset S (2 ^ M + r) = xorFinset S r := by
  rw [xorFinset_def, xorFinset_def]
  refine congrArg (fun T : Finset ℕ ↦ decide (T.card % 2 = 1)) ?_
  ext p
  simp only [Finset.mem_filter]
  refine and_congr_right fun hpS ↦ ?_
  have hpm : p ≠ M := fun h ↦ hM (h ▸ hpS)
  have hpM : p < M := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hS hpS))) hpm
  rw [testBit_two_pow_add_lt hpM]

private lemma signedGenPoly_eq_prod_aux (M : ℕ) :
    ∀ S : Finset ℕ, S ⊆ Finset.range M →
      signedGenPoly M S =
        (∏ p ∈ S, (1 - Polynomial.X ^ (2 ^ p))) *
          (∏ p ∈ Finset.range M \ S, (1 + Polynomial.X ^ (2 ^ p))) := by
  induction M with
  | zero =>
    intro S hS
    have hSe : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hSe
    simp [signedGenPoly_def]
  | succ M ih =>
    intro S hS
    let S' := S.erase M
    have hS' : S' ⊆ Finset.range M := by
      intro p hp
      simp only [S', Finset.mem_erase, Finset.mem_range] at hp ⊢
      have := Finset.mem_range.mp (hS hp.2)
      omega
    have hsplit : signedGenPoly (M + 1) S =
        (∑ n ∈ Finset.range (2 ^ M),
          Polynomial.C (if xorFinset S n then (-1 : ℤ) else 1) * Polynomial.X ^ n) +
        ∑ r ∈ Finset.range (2 ^ M),
          Polynomial.C (if xorFinset S (2 ^ M + r) then (-1 : ℤ) else 1) *
            Polynomial.X ^ (2 ^ M + r) := by
      rw [signedGenPoly_def, pow_succ', two_mul, Finset.sum_range_add]
    have hfirst : (∑ n ∈ Finset.range (2 ^ M),
          Polynomial.C (if xorFinset S n then (-1 : ℤ) else 1) * Polynomial.X ^ n) =
        signedGenPoly M S' := by
      rw [signedGenPoly_def]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [xorFinset_erase_of_lt M S (Finset.mem_range.mp hn)]
    by_cases hM : M ∈ S
    · have hsecond : (∑ r ∈ Finset.range (2 ^ M),
            Polynomial.C (if xorFinset S (2 ^ M + r) then (-1 : ℤ) else 1) *
              Polynomial.X ^ (2 ^ M + r)) =
          (-Polynomial.X ^ (2 ^ M)) * signedGenPoly M S' := by
        rw [signedGenPoly_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [xorFinset_two_pow_add_of_mem hS hM (Finset.mem_range.mp hr), pow_add]
        cases xorFinset S' r <;> simp
      have hSins : insert M S' = S := Finset.insert_erase hM
      have hdiff : Finset.range (M + 1) \ S = Finset.range M \ S' := by
        ext p
        simp only [S', Finset.mem_sdiff, Finset.mem_range, Finset.mem_erase]
        constructor
        · rintro ⟨hpM, hpS⟩
          have hpm : p ≠ M := fun h ↦ hpS (h ▸ hM)
          exact ⟨by omega, fun h ↦ hpS h.2⟩
        · rintro ⟨hpM, hpS'⟩
          exact ⟨by omega, fun hpS ↦ hpS' ⟨by omega, hpS⟩⟩
      rw [hsplit, hfirst, hsecond, ih S' hS', hdiff, ← hSins,
        Finset.prod_insert (Finset.notMem_erase M S)]
      ring
    · have hS'eq : S' = S := Finset.erase_eq_of_notMem hM
      have hsecond : (∑ r ∈ Finset.range (2 ^ M),
            Polynomial.C (if xorFinset S (2 ^ M + r) then (-1 : ℤ) else 1) *
              Polynomial.X ^ (2 ^ M + r)) =
          Polynomial.X ^ (2 ^ M) * signedGenPoly M S := by
        rw [signedGenPoly_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [xorFinset_two_pow_add_of_not_mem hS hM r, pow_add]
        ring
      have hdiff : Finset.range (M + 1) \ S = insert M (Finset.range M \ S) := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨hpM, hpS⟩
          by_cases hpm : p = M
          · exact Or.inl hpm
          · exact Or.inr ⟨by omega, hpS⟩
        · rintro (hpm | ⟨hpM, hpS⟩)
          · rw [hpm]
            exact ⟨Nat.lt_succ_self M, hM⟩
          · exact ⟨by omega, hpS⟩
      have hnotdiff : M ∉ Finset.range M \ S := by simp
      rw [hsplit, hfirst, hS'eq, hsecond, ih S (hS'eq ▸ hS'), hdiff,
        Finset.prod_insert hnotdiff]
      ring

/-- Product factorization of the signed generating polynomial `signedGenPoly M S` in `ℤ[X]`. -/
theorem signedGenPoly_eq_prod {M : ℕ} (hM : 1 ≤ M) {S : Finset ℕ} (hS : S ⊆ Finset.range M) :
    signedGenPoly M S =
      (∏ p ∈ S, (1 - Polynomial.X ^ (2 ^ p))) *
        (∏ p ∈ Finset.range M \ S, (1 + Polynomial.X ^ (2 ^ p))) := by
  induction M, hM using Nat.le_induction generalizing S with
  | base => exact signedGenPoly_eq_prod_aux 1 S hS
  | succ M _hM _ih => exact signedGenPoly_eq_prod_aux (M + 1) S hS

private lemma one_sub_X_pow_ne_zero (k : ℕ) (hk : 1 ≤ k) :
    (1 - (Polynomial.X : Polynomial ℤ) ^ k) ≠ 0 := by
  intro h
  have hev := congrArg (Polynomial.eval 0) h
  have hk0 : k ≠ 0 := by omega
  simp [hk0] at hev

private lemma one_add_X_pow_ne_zero (k : ℕ) :
    (1 + (Polynomial.X : Polynomial ℤ) ^ k) ≠ 0 := by
  intro h
  have hev := congrArg (Polynomial.eval 1) h
  simp at hev

/-- The signed generating polynomial `signedGenPoly M S` is nonzero. -/
theorem signedGenPoly_ne_zero {M : ℕ} (hM : 1 ≤ M) {S : Finset ℕ} (hS : S ⊆ Finset.range M) :
    signedGenPoly M S ≠ 0 := by
  rw [signedGenPoly_eq_prod hM hS]
  refine mul_ne_zero ?_ ?_
  · exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ one_sub_X_pow_ne_zero (2 ^ p) (Nat.two_pow_pos p)
  · exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ one_add_X_pow_ne_zero (2 ^ p)

private lemma rootMultiplicity_finset_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (a : ℤ) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).rootMultiplicity a = ∑ i ∈ s, (f i).rootMultiplicity a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : f i ≠ 0 := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, f j ≠ 0 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hprod : ∏ j ∈ s, f j ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hfi hprod), ih hfs]

private lemma rootMultiplicity_one_one_sub_X_pow (k : ℕ) (hk : 1 ≤ k) :
    (1 - (Polynomial.X : Polynomial ℤ) ^ k).rootMultiplicity 1 = 1 := by
  let Q : Polynomial ℤ := ∑ i ∈ Finset.range k, Polynomial.X ^ i
  have hfac : (-Q) * (Polynomial.X - Polynomial.C 1) = 1 - Polynomial.X ^ k := by
    have hg := geom_sum_mul_neg (Polynomial.X : Polynomial ℤ) k
    dsimp [Q]
    rw [Polynomial.C_1]
    calc
      (-(∑ i ∈ Finset.range k, (Polynomial.X : Polynomial ℤ) ^ i)) * (Polynomial.X - 1)
          = (∑ i ∈ Finset.range k, (Polynomial.X : Polynomial ℤ) ^ i) * (1 - Polynomial.X) := by
            ring
      _ = 1 - Polynomial.X ^ k := hg
  have hQeval : (-Q).eval 1 = -(k : ℤ) := by
    dsimp [Q]
    simp
  have hQne : (-Q).eval 1 ≠ 0 := by
    rw [hQeval]
    omega
  have hQpoly : -Q ≠ 0 := fun h ↦ hQne (by simp [h])
  have hXne : (Polynomial.X - Polynomial.C (1 : ℤ)) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  rw [← hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero hQpoly hXne),
    Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using hQne),
    Polynomial.rootMultiplicity_X_sub_C_self, zero_add]

private lemma rootMultiplicity_one_one_add_X_pow (k : ℕ) :
    (1 + (Polynomial.X : Polynomial ℤ) ^ k).rootMultiplicity 1 = 0 := by
  refine Polynomial.rootMultiplicity_eq_zero ?_
  simp [Polynomial.IsRoot]

/-- The order of vanishing of `signedGenPoly M S` at `x = 1` equals `S.card`. -/
theorem rootMultiplicity_one_signedGenPoly {M : ℕ} (hM : 1 ≤ M) {S : Finset ℕ}
    (hS : S ⊆ Finset.range M) :
    (signedGenPoly M S).rootMultiplicity 1 = S.card := by
  have h1 : ∀ p ∈ S, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 ^ p)) ≠ 0 :=
    fun p _ ↦ one_sub_X_pow_ne_zero (2 ^ p) (Nat.two_pow_pos p)
  have h2 : ∀ p ∈ Finset.range M \ S, (1 + (Polynomial.X : Polynomial ℤ) ^ (2 ^ p)) ≠ 0 :=
    fun p _ ↦ one_add_X_pow_ne_zero (2 ^ p)
  have hp1 : (∏ p ∈ S, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 ^ p))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr h1
  have hp2 : (∏ p ∈ Finset.range M \ S, (1 + (Polynomial.X : Polynomial ℤ) ^ (2 ^ p))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr h2
  rw [signedGenPoly_eq_prod hM hS, Polynomial.rootMultiplicity_mul (mul_ne_zero hp1 hp2),
    rootMultiplicity_finset_prod S _ 1 h1,
    rootMultiplicity_finset_prod (Finset.range M \ S) _ 1 h2]
  have hs1 : (∑ p ∈ S, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 ^ p)).rootMultiplicity 1) =
      S.card := by
    calc
      ∑ p ∈ S, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 ^ p)).rootMultiplicity 1
          = ∑ _p ∈ S, 1 := Finset.sum_congr rfl fun p _ ↦
            rootMultiplicity_one_one_sub_X_pow (2 ^ p) (Nat.two_pow_pos p)
      _ = S.card := by simp
  have hs2 :
      (∑ p ∈ Finset.range M \ S,
        (1 + (Polynomial.X : Polynomial ℤ) ^ (2 ^ p)).rootMultiplicity 1) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ rootMultiplicity_one_one_add_X_pow (2 ^ p)
  rw [hs1, hs2, add_zero]

/-- Characterization of divisibility of `signedGenPoly M S` by `(X - 1) ^ k`. -/
theorem X_sub_one_pow_dvd_signedGenPoly_iff {M : ℕ} (hM : 1 ≤ M) {S : Finset ℕ}
    (hS : S ⊆ Finset.range M) (k : ℕ) :
    (Polynomial.X - 1) ^ k ∣ signedGenPoly M S ↔ k ≤ S.card := by
  rw [← Polynomial.C_1, ← rootMultiplicity_one_signedGenPoly hM hS]
  exact (Polynomial.le_rootMultiplicity_iff (signedGenPoly_ne_zero hM hS)).symm

/-- Disjointness of the `false` and `true` fibers of `xorFinset S` on `Finset.range (2 ^ M)`. -/
theorem disjoint_filter_xorFinset (M : ℕ) (S : Finset ℕ) :
    Disjoint ((Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = false)
      ((Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = true) :=
  Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by simp_all

/-- The `false` and `true` fibers of `xorFinset S` partition `Finset.range (2 ^ M)`. -/
theorem filter_xorFinset_union (M : ℕ) (S : Finset ℕ) :
    ((Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = false) ∪
        ((Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = true) =
      Finset.range (2 ^ M) := by
  ext n
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
  cases xorFinset S n <;> simp

/-- The `false` and `true` fibers of `xorFinset S` on `Finset.range (2 ^ M)` are distinct. -/
theorem filter_xorFinset_ne (M : ℕ) (S : Finset ℕ) :
    ((Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = false) ≠
      ((Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = true) := by
  have h0f : 0 ∈ (Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = false := by
    simp [Nat.two_pow_pos M]
  intro h
  rw [h] at h0f
  simp at h0f

/-- When `1 ≤ M`, `S ⊆ Finset.range M`, and `S.Nonempty`, the `false` fiber of `xorFinset S` on
`Finset.range (2 ^ M)` has cardinality `2 ^ (M - 1)`. -/
theorem card_filter_xorFinset_false {M : ℕ} (hM : 1 ≤ M) {S : Finset ℕ}
    (hS : S ⊆ Finset.range M) (hne : S.Nonempty) :
    ((Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = false).card = 2 ^ (M - 1) := by
  have hdvd : (Polynomial.X - 1) ^ 1 ∣ signedGenPoly M S := by
    have hpow := Polynomial.pow_rootMultiplicity_dvd (signedGenPoly M S) 1
    rw [rootMultiplicity_one_signedGenPoly hM hS, Polynomial.C_1] at hpow
    exact (pow_dvd_pow (Polynomial.X - 1 : Polynomial ℤ) hne.card_pos).trans hpow
  rw [pow_one, ← Polynomial.C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot,
    signedGenPoly_eq_diff, Polynomial.eval_sub, Polynomial.eval_finsetSum,
    Polynomial.eval_finsetSum] at hdvd
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const, nsmul_eq_mul,
    mul_one, sub_eq_zero] at hdvd
  have hcard_eq : ((Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = false).card =
      ((Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = true).card := by
    simpa using hdvd
  have hsum_card : ((Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = false).card +
      ((Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = true).card = 2 ^ M := by
    rw [← Finset.card_union_of_disjoint (disjoint_filter_xorFinset M S), filter_xorFinset_union,
      Finset.card_range]
  have hpowM : 2 ^ M = 2 * 2 ^ (M - 1) := by
    obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le' hM
    simp [pow_succ']
  omega

/-- When `1 ≤ M`, `S ⊆ Finset.range M`, and `S.Nonempty`, the `true` fiber of `xorFinset S` on
`Finset.range (2 ^ M)` has cardinality `2 ^ (M - 1)`. -/
theorem card_filter_xorFinset_true {M : ℕ} (hM : 1 ≤ M) {S : Finset ℕ}
    (hS : S ⊆ Finset.range M) (hne : S.Nonempty) :
    ((Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = true).card = 2 ^ (M - 1) := by
  have hsum_card : ((Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = false).card +
      ((Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = true).card = 2 ^ M := by
    rw [← Finset.card_union_of_disjoint (disjoint_filter_xorFinset M S), filter_xorFinset_union,
      Finset.card_range]
  rw [card_filter_xorFinset_false hM hS hne] at hsum_card
  have hpowM : 2 ^ M = 2 * 2 ^ (M - 1) := by
    obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le' hM
    simp [pow_succ']
  omega

/-- For `1 ≤ M` and nonempty `S ⊆ Finset.range M`, the `false` and `true` fibers of
`xorFinset S` on `Finset.range (2 ^ M)` form a Prouhet-Tarry-Escott solution of degree
`S.card - 1`. -/
theorem isPTESolution_xorFinset {M : ℕ} (hM : 1 ≤ M) {S : Finset ℕ}
    (hS : S ⊆ Finset.range M) (hne : S.Nonempty) :
    IsPTESolution (S.card - 1)
      ((Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = false)
      ((Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = true) := by
  refine IsPTESolution.of_X_sub_one_pow_dvd (filter_xorFinset_ne M S) ?_
  rw [← signedGenPoly_eq_diff, Nat.sub_add_cancel hne.card_pos,
    ← rootMultiplicity_one_signedGenPoly hM hS, ← Polynomial.C_1]
  exact Polynomial.pow_rootMultiplicity_dvd (signedGenPoly M S) 1

/-- Degree sharpness for `isPTESolution_xorFinset`: the `S.card`-th power sums over the two
fibers of `xorFinset S` on `Finset.range (2 ^ M)` are unequal. -/
theorem sum_pow_ne_of_xorFinset {M : ℕ} (hM : 1 ≤ M) {S : Finset ℕ}
    (hS : S ⊆ Finset.range M) :
    ∑ x ∈ (Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = false, x ^ S.card ≠
      ∑ y ∈ (Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = true, y ^ S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · intro heq
    have hpow : ∀ k ≤ S.card,
        ∑ x ∈ (Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = false, x ^ k =
          ∑ y ∈ (Finset.range (2 ^ M)).filter fun n ↦ xorFinset S n = true, y ^ k := by
      intro k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact heq
      · exact (isPTESolution_xorFinset hM hS hne).2.2 k (Nat.le_sub_one_of_lt hlt)
    have hdvd := (X_sub_one_pow_dvd_diff_iff_forall_pow_sum_eq _ _ S.card).mpr hpow
    rw [← signedGenPoly_eq_diff, ← Polynomial.C_1,
      ← rootMultiplicity_one_signedGenPoly hM hS] at hdvd
    exact Polynomial.pow_rootMultiplicity_not_dvd (signedGenPoly_ne_zero hM hS) 1 hdvd

/-! ### Prouhet-Tarry-Escott solutions for the Thue-Morse orbit -/

/-- The subset `S_{m, M} = {0 ≤ p < M : p &&& (m - 1) = 0}` of active binary bit positions for
`orbit m` on `[0, 2 ^ M)`. -/
def maskSubset (m M : ℕ) : Finset ℕ :=
  (Finset.range M).filter fun p ↦ p &&& (m - 1) = 0

/-- Definitional equation for `maskSubset`. -/
theorem maskSubset_def (m M : ℕ) :
    maskSubset m M = (Finset.range M).filter fun p ↦ p &&& (m - 1) = 0 := rfl

/-- `maskSubset m M` is contained in `Finset.range M`. -/
theorem maskSubset_subset_range (m M : ℕ) : maskSubset m M ⊆ Finset.range M :=
  Finset.filter_subset _ _

/-- For `M ≥ 1`, bit position `0` always belongs to `maskSubset m M`. -/
theorem zero_mem_maskSubset {m M : ℕ} (hM : 1 ≤ M) : 0 ∈ maskSubset m M := by
  simp only [maskSubset_def, Finset.mem_filter, Finset.mem_range, Nat.zero_and, and_true]
  exact hM

/-- For `M ≥ 1`, `maskSubset m M` is nonempty. -/
theorem maskSubset_nonempty {m M : ℕ} (hM : 1 ≤ M) : (maskSubset m M).Nonempty :=
  ⟨0, zero_mem_maskSubset hM⟩

/-- On `[0, 2 ^ M)`, `orbit m n` coincides with `xorFinset (maskSubset m M) n` for `1 ≤ m`. -/
theorem orbit_eq_xorFinset_maskSubset {m n M : ℕ} (hm : 1 ≤ m) (hn : n < 2 ^ M) :
    orbit m n = xorFinset (maskSubset m M) n := by
  rw [orbit_eq_binXorMask hm, binXorMask_eq_xorFinset_of_lt_two_pow hn, maskSubset_def]

/-- On `Finset.range (2 ^ M)`, the `false` fiber of `orbit m` equals that of
`xorFinset (maskSubset m M)` when `1 ≤ m`. -/
theorem filter_orbit_false_eq_filter_xorFinset {m M : ℕ} (hm : 1 ≤ m) :
    (Finset.range (2 ^ M)).filter (fun n ↦ orbit m n = false) =
      (Finset.range (2 ^ M)).filter fun n ↦ xorFinset (maskSubset m M) n = false := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hn ↦ ?_
  rw [orbit_eq_xorFinset_maskSubset hm hn]

/-- On `Finset.range (2 ^ M)`, the `true` fiber of `orbit m` equals that of
`xorFinset (maskSubset m M)` when `1 ≤ m`. -/
theorem filter_orbit_true_eq_filter_xorFinset {m M : ℕ} (hm : 1 ≤ m) :
    (Finset.range (2 ^ M)).filter (fun n ↦ orbit m n = true) =
      (Finset.range (2 ^ M)).filter fun n ↦ xorFinset (maskSubset m M) n = true := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hn ↦ ?_
  rw [orbit_eq_xorFinset_maskSubset hm hn]

/-- Disjointness of the `false` and `true` fibers of `orbit m` on `Finset.range (2 ^ M)`. -/
theorem disjoint_filter_orbit (m M : ℕ) :
    Disjoint ((Finset.range (2 ^ M)).filter fun n ↦ orbit m n = false)
      ((Finset.range (2 ^ M)).filter fun n ↦ orbit m n = true) :=
  Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by simp_all

/-- The `false` and `true` fibers of `orbit m` partition `Finset.range (2 ^ M)`. -/
theorem filter_orbit_union (m M : ℕ) :
    ((Finset.range (2 ^ M)).filter fun n ↦ orbit m n = false) ∪
        ((Finset.range (2 ^ M)).filter fun n ↦ orbit m n = true) =
      Finset.range (2 ^ M) := by
  ext n
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
  cases orbit m n <;> simp

/-- The `false` and `true` fibers of `orbit m` on `Finset.range (2 ^ M)` are distinct. -/
theorem filter_orbit_ne (m M : ℕ) :
    ((Finset.range (2 ^ M)).filter fun n ↦ orbit m n = false) ≠
      ((Finset.range (2 ^ M)).filter fun n ↦ orbit m n = true) := by
  have h0f : 0 ∈ (Finset.range (2 ^ M)).filter fun n ↦ orbit m n = false := by
    simp [(inDomain_orbit m).1, Nat.two_pow_pos M]
  intro h
  rw [h] at h0f
  simp [(inDomain_orbit m).1] at h0f

/-- For `1 ≤ M`, the image of `Finset.range (2 ^ (M - 1))` under `zeroPos (orbit m)` equals the
`false` fiber of `orbit m` on `Finset.range (2 ^ M)`. -/
theorem image_zeroPos_orbit_eq_filter {m M : ℕ} (hM : 1 ≤ M) :
    (Finset.range (2 ^ (M - 1))).image (zeroPos (orbit m)) =
      (Finset.range (2 ^ M)).filter fun n ↦ orbit m n = false := by
  have hbal := isPairBalanced_orbit m
  have hpowM : 2 ^ M = 2 * 2 ^ (M - 1) := by
    obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le' hM
    simp [pow_succ']
  ext n
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨?_, apply_zeroPos (inDomain_orbit m) k⟩
    rw [zeroPos_pairBalanced hbal k, hpowM]
    split_ifs <;> omega
  · rintro ⟨hnM, hnf⟩
    refine ⟨n / 2, by omega, ?_⟩
    rw [zeroPos_pairBalanced hbal (n / 2)]
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · have hq : 2 * q / 2 = q := by omega
      rw [hq, hnf]
      rfl
    · have hq : (2 * q + 1) / 2 = q := by omega
      rw [hq]
      have hbalq := hbal q
      rw [hnf] at hbalq
      have h2q : orbit m (2 * q) = true := by
        cases h : orbit m (2 * q)
        · rw [h] at hbalq; exact absurd hbalq (by decide)
        · rfl
      simp [h2q]

/-- For `1 ≤ M`, the image of `Finset.range (2 ^ (M - 1))` under `onePos (orbit m)` equals the
`true` fiber of `orbit m` on `Finset.range (2 ^ M)`. -/
theorem image_onePos_orbit_eq_filter {m M : ℕ} (hM : 1 ≤ M) :
    (Finset.range (2 ^ (M - 1))).image (onePos (orbit m)) =
      (Finset.range (2 ^ M)).filter fun n ↦ orbit m n = true := by
  have hbal := isPairBalanced_orbit m
  have hpowM : 2 ^ M = 2 * 2 ^ (M - 1) := by
    obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le' hM
    simp [pow_succ']
  ext n
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨?_, apply_onePos (inDomain_orbit m) k⟩
    rw [onePos_pairBalanced hbal k, hpowM]
    split_ifs <;> omega
  · rintro ⟨hnM, hnt⟩
    refine ⟨n / 2, by omega, ?_⟩
    rw [onePos_pairBalanced hbal (n / 2)]
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · have hq : 2 * q / 2 = q := by omega
      rw [hq, hnt]
      rfl
    · have hq : (2 * q + 1) / 2 = q := by omega
      rw [hq]
      have hbalq := hbal q
      rw [hnt] at hbalq
      have h2q : orbit m (2 * q) = false := by
        cases h : orbit m (2 * q)
        · rfl
        · rw [h] at hbalq; exact absurd hbalq (by decide)
      simp [h2q]

/-- Cardinality of the `false` fiber of `orbit m` on `Finset.range (2 ^ M)` for `1 ≤ M`. -/
theorem card_filter_orbit_false (m : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ((Finset.range (2 ^ M)).filter fun n ↦ orbit m n = false).card = 2 ^ (M - 1) := by
  rw [← image_zeroPos_orbit_eq_filter hM,
    Finset.card_image_of_injective _ (zeroPos_injective (inDomain_orbit m)), Finset.card_range]

/-- Cardinality of the `true` fiber of `orbit m` on `Finset.range (2 ^ M)` for `1 ≤ M`. -/
theorem card_filter_orbit_true (m : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ((Finset.range (2 ^ M)).filter fun n ↦ orbit m n = true).card = 2 ^ (M - 1) := by
  rw [← image_onePos_orbit_eq_filter hM,
    Finset.card_image_of_injective _ (onePos_injective (inDomain_orbit m)), Finset.card_range]

/-- For every `m ≥ 1` and `M ≥ 1`, the partition of `Finset.range (2 ^ M)` between the `false`
and `true` positions of `orbit m` is a Prouhet-Tarry-Escott solution of degree
`(maskSubset m M).card - 1`. -/
theorem isPTESolution_orbit {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) :
    IsPTESolution ((maskSubset m M).card - 1)
      ((Finset.range (2 ^ M)).filter fun n ↦ orbit m n = false)
      ((Finset.range (2 ^ M)).filter fun n ↦ orbit m n = true) := by
  rw [filter_orbit_false_eq_filter_xorFinset hm, filter_orbit_true_eq_filter_xorFinset hm]
  exact isPTESolution_xorFinset hM (maskSubset_subset_range m M) (maskSubset_nonempty hM)

/-- The first `2 ^ (M - 1)` generalized evil and odious numbers of `orbit m` form a
Prouhet-Tarry-Escott solution of degree `(maskSubset m M).card - 1`. -/
theorem isPTESolution_zeroPos_onePos_orbit {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) :
    IsPTESolution ((maskSubset m M).card - 1)
      ((Finset.range (2 ^ (M - 1))).image (zeroPos (orbit m)))
      ((Finset.range (2 ^ (M - 1))).image (onePos (orbit m))) := by
  rw [image_zeroPos_orbit_eq_filter hM, image_onePos_orbit_eq_filter hM]
  exact isPTESolution_orbit hm hM

/-- Equal power sums directly indexed over `k < 2 ^ (M - 1)` for `zeroPos (orbit m)` and
`onePos (orbit m)` up to degree `(maskSubset m M).card - 1`. -/
theorem sum_zeroPos_pow_eq_sum_onePos_pow {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M)
    {k : ℕ} (hk : k ≤ (maskSubset m M).card - 1) :
    ∑ n ∈ Finset.range (2 ^ (M - 1)), (zeroPos (orbit m) n) ^ k =
      ∑ n ∈ Finset.range (2 ^ (M - 1)), (onePos (orbit m) n) ^ k := by
  have hsum := (isPTESolution_zeroPos_onePos_orbit hm hM).2.2 k hk
  rw [Finset.sum_image (fun a _ b _ hab ↦ zeroPos_injective (inDomain_orbit m) hab),
    Finset.sum_image (fun a _ b _ hab ↦ onePos_injective (inDomain_orbit m) hab)] at hsum
  exact hsum

/-- Sharpness of the degree `(maskSubset m M).card - 1` for `orbit m`. -/
theorem sum_pow_ne_of_orbit {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) :
    ∑ x ∈ (Finset.range (2 ^ M)).filter fun n ↦ orbit m n = false, x ^ (maskSubset m M).card ≠
      ∑ y ∈ (Finset.range (2 ^ M)).filter fun n ↦ orbit m n = true,
        y ^ (maskSubset m M).card := by
  rw [filter_orbit_false_eq_filter_xorFinset hm, filter_orbit_true_eq_filter_xorFinset hm]
  exact sum_pow_ne_of_xorFinset hM (maskSubset_subset_range m M)

/-! ### Layman's problem and special cases -/

/-- For `m = 2`, `maskSubset 2 M` consists precisely of the even indices in `Finset.range M`. -/
theorem maskSubset_two_eq_filter_even (M : ℕ) :
    maskSubset 2 M = (Finset.range M).filter Even := by
  ext p
  simp only [maskSubset_def, Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun _ ↦ ?_
  rw [show (2 - 1 : ℕ) = 1 from rfl, Nat.and_one_is_mod, Nat.even_iff]

/-- The cardinality of `maskSubset 2 M` is `(M + 1) / 2` (`⌈M / 2⌉`). -/
theorem card_maskSubset_two (M : ℕ) : (maskSubset 2 M).card = (M + 1) / 2 := by
  rw [maskSubset_two_eq_filter_even]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hM
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      rcases hM with ⟨k, rfl⟩
      omega
    · rw [ih]
      have hodd : M % 2 = 1 := Nat.not_even_iff.mp hM
      omega

/-- Resolution of Layman's question: for every `M ≥ 1`, the partition of `Finset.range (2 ^ M)`
by `orbit 2` forms a Prouhet-Tarry-Escott solution of degree `(M + 1) / 2 - 1`. -/
theorem isPTESolution_orbit_two {M : ℕ} (hM : 1 ≤ M) :
    IsPTESolution ((M + 1) / 2 - 1)
      ((Finset.range (2 ^ M)).filter fun n ↦ orbit 2 n = false)
      ((Finset.range (2 ^ M)).filter fun n ↦ orbit 2 n = true) := by
  simpa only [card_maskSubset_two] using isPTESolution_orbit (by decide : 1 ≤ 2) hM

/-- Layman's Prouhet-Tarry-Escott solution expressed directly via the first `2 ^ (M - 1)` values
of `zeroPos (orbit 2)` and `onePos (orbit 2)`. -/
theorem isPTESolution_zeroPos_onePos_orbit_two {M : ℕ} (hM : 1 ≤ M) :
    IsPTESolution ((M + 1) / 2 - 1)
      ((Finset.range (2 ^ (M - 1))).image (zeroPos (orbit 2)))
      ((Finset.range (2 ^ (M - 1))).image (onePos (orbit 2))) := by
  simpa only [card_maskSubset_two] using
    isPTESolution_zeroPos_onePos_orbit (by decide : 1 ≤ 2) hM

/-- Equal power sums up to degree `(M + 1) / 2 - 1` for `zeroPos (orbit 2)` and
`onePos (orbit 2)` over `n < 2 ^ (M - 1)`. -/
theorem sum_zeroPos_orbit_two_pow_eq {M : ℕ} (hM : 1 ≤ M) {k : ℕ} (hk : k ≤ (M + 1) / 2 - 1) :
    ∑ n ∈ Finset.range (2 ^ (M - 1)), (zeroPos (orbit 2) n) ^ k =
      ∑ n ∈ Finset.range (2 ^ (M - 1)), (onePos (orbit 2) n) ^ k := by
  rw [← card_maskSubset_two M] at hk
  exact sum_zeroPos_pow_eq_sum_onePos_pow (by decide : 1 ≤ 2) hM hk

/-- For `M ≥ 2`, Layman's PTE solution at `m = 2` is not ideal (`2 ^ (M - 1) > (M + 1) / 2`). -/
theorem not_isIdealPTESolution_orbit_two {M : ℕ} (hM : 2 ≤ M) :
    ¬ IsIdealPTESolution ((M + 1) / 2 - 1)
      ((Finset.range (2 ^ M)).filter fun n ↦ orbit 2 n = false)
      ((Finset.range (2 ^ M)).filter fun n ↦ orbit 2 n = true) := by
  intro h
  have hcard := h.2
  rw [card_filter_orbit_false 2 (by omega)] at hcard
  have hpos : 1 ≤ (M + 1) / 2 := by omega
  rw [Nat.sub_add_cancel hpos] at hcard
  have hlt : (M + 1) / 2 < 2 ^ (M - 1) :=
    lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  omega

/-- For `m = 1` (the classical Thue-Morse sequence), `maskSubset 1 M = Finset.range M` and
`card = M`, recovering the degree `M - 1` Prouhet-Thue-Morse partition. -/
theorem maskSubset_one_eq_range (M : ℕ) : maskSubset 1 M = Finset.range M := by
  ext p
  simp [maskSubset_def]

/-- For `m = 1` and `M ≥ 1`, `orbit 1` (`TauCeti.thueMorse`) gives a Prouhet-Tarry-Escott
solution of degree `M - 1`. -/
theorem isPTESolution_orbit_one {M : ℕ} (hM : 1 ≤ M) :
    IsPTESolution (M - 1)
      ((Finset.range (2 ^ M)).filter fun n ↦ orbit 1 n = false)
      ((Finset.range (2 ^ M)).filter fun n ↦ orbit 1 n = true) := by
  have h := isPTESolution_orbit (m := 1) le_rfl hM
  rwa [maskSubset_one_eq_range, Finset.card_range] at h

/-- Benchmark verification at `m = 2, M = 3`: `orbit 2` partitions `{0, ..., 7}` into
`{0, 2, 5, 7}` and `{1, 3, 4, 6}`, giving a PTE solution of degree `1` whose square sums differ. -/
theorem pte_orbit_two_three_example :
    IsPTESolution 1
        ((Finset.range 8).filter fun n ↦ orbit 2 n = false)
        ((Finset.range 8).filter fun n ↦ orbit 2 n = true) ∧
      ∑ x ∈ (Finset.range 8).filter fun n ↦ orbit 2 n = false, x ^ 2 ≠
        ∑ y ∈ (Finset.range 8).filter fun n ↦ orbit 2 n = true, y ^ 2 := by
  refine ⟨?_, ?_⟩
  · simpa using isPTESolution_orbit_two (M := 3) (by decide)
  · have h := sum_pow_ne_of_orbit (m := 2) (M := 3) (by decide) (by decide)
    simpa [card_maskSubset_two] using h

end Papers.arxiv_2604_06243
