module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongshen Chua, "Some Expressions involving
   Bernoulli, Harmonic, and Stirling Numbers", arXiv:2610.33073 (v1),
   https://arxiv.org/abs/2610.33073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Stirling Transform Operator and Main Recurrence

This module defines the backward finite difference $\Delta f(k) = f(k) - f(k - 1)$ and the
Stirling transform operator
$$\mathcal{S}_{n, j}(f) = \sum_{k = j}^{n} (-1)^{k - j} \genfrac{\{}{\}}{0pt}{}{n}{k}
  \genfrac{[}{]}{0pt}{}{k}{j} f(k)$$
from Section 2 of Hongshen Chua, *Some Expressions involving Bernoulli, Harmonic, and Stirling
Numbers* (`arXiv:2610.33073v1`), establishes its boundary evaluations, linearity properties, and
connection to signed Stirling numbers of the first kind, and proves the main recurrence theorem
(`Theorem 1`).

## Main declarations

- `Papers.arxiv_2610_33073.backwardDiff`: backward difference $\Delta f(k) = f(k) - f(k - 1)$.
- `Papers.arxiv_2610_33073.stirlingOp`: Stirling transform operator $\mathcal{S}_{n, j}(f)$.
- `Papers.arxiv_2610_33073.stirlingFirst_two_right`: column-2 identity
  $\genfrac{[}{]}{0pt}{}{k}{2} = (k - 1)!\, H_{k - 1}$.
- `Papers.arxiv_2610_33073.stirlingOp_succ_left_eq_three_sums`: intermediate three-sum identity.
- `Papers.arxiv_2610_33073.main_recurrence`: main recurrence
  $\mathcal{S}_{n + 1, j}(f) - \mathcal{S}_{n, j - 1}(f) = \mathcal{S}_{n + 1, j}(\Delta f) -
  \mathcal{S}_{n, j}(x \Delta f)$ for $j \ge 1$.

## Source correspondence

- `Some_Expressions_involving_Bernoulli,_Harmonic_and_Stirling_Numbers_arXiv.tex`, Section 2
  (`\label{Th: Main Theorem}`, lines 81--90): `backwardDiff`, `stirlingOp`, `main_recurrence`.
- `Some_Expressions_involving_Bernoulli,_Harmonic_and_Stirling_Numbers_arXiv.tex`, Section 2
  (`\label{Eq: 1}`, lines 110--113): `stirlingOp_succ_left_eq_three_sums`.
- `Some_Expressions_involving_Bernoulli,_Harmonic_and_Stirling_Numbers_arXiv.tex`, Section 1 &
  Section 3.2 (lines 72, 249): `stirlingFirst_one_right'`, `stirlingFirst_two_right`.

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2610_33073

@[expose] public section

open Finset

/-! ### Backward finite difference -/

/-- The backward finite difference $\Delta f(k) = f(k) - f(k - 1)$ of a sequence `f : ℕ → R`. -/
def backwardDiff {R : Type*} [Sub R] (f : ℕ → R) (k : ℕ) : R :=
  f k - f (k - 1)

/-- Definitional unfolding of `backwardDiff`. -/
theorem backwardDiff_def {R : Type*} [Sub R] (f : ℕ → R) (k : ℕ) :
    backwardDiff f k = f k - f (k - 1) :=
  rfl

/-- At `k = 0`, `backwardDiff f 0 = 0` in any additive group. -/
@[simp]
theorem backwardDiff_zero {R : Type*} [AddGroup R] (f : ℕ → R) :
    backwardDiff f 0 = 0 := by
  simp [backwardDiff_def]

/-- At `k + 1`, `backwardDiff f (k + 1) = f (k + 1) - f k`. -/
@[simp]
theorem backwardDiff_succ {R : Type*} [Sub R] (f : ℕ → R) (k : ℕ) :
    backwardDiff f (k + 1) = f (k + 1) - f k :=
  rfl

/-- Backward difference of the harmonic numbers: $\Delta H_k = 1 / k$ for $k \ge 1$. -/
theorem backwardDiff_harmonic {k : ℕ} (hk : 1 ≤ k) :
    backwardDiff harmonic k = (k : ℚ)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [backwardDiff_succ]

/-- Backward difference of $k H_k$: $\Delta(k H_k) = H_k - 1 / k + 1$ for $k \ge 1$. -/
theorem backwardDiff_self_mul_harmonic {k : ℕ} (hk : 1 ≤ k) :
    backwardDiff (fun m ↦ (m : ℚ) * harmonic m) k = harmonic k - (k : ℚ)⁻¹ + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  simp only [backwardDiff_succ, add_tsub_cancel_right, harmonic_succ, Nat.cast_add, Nat.cast_one]
  have hm : (m : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-! ### Stirling column formulas -/

/-- Column-1 evaluation $\genfrac{[}{]}{0pt}{}{k}{1} = (k - 1)!$ for $k \ge 1$. -/
theorem stirlingFirst_one_right' {k : ℕ} (hk : 1 ≤ k) :
    Nat.stirlingFirst k 1 = (k - 1).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using Nat.stirlingFirst_one_right m

/-- Column-2 evaluation $\genfrac{[}{]}{0pt}{}{k}{2} = (k - 1)!\, H_{k - 1}$ for $k \ge 1$. -/
theorem stirlingFirst_two_right {k : ℕ} (hk : 1 ≤ k) :
    (Nat.stirlingFirst k 2 : ℚ) = ((k - 1).factorial : ℚ) * harmonic (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  simp only [add_tsub_cancel_right]
  induction m with
  | zero => simp [Nat.stirlingFirst]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Nat.stirlingFirst_succ_succ,
      Nat.stirlingFirst_one_right, Nat.cast_add, Nat.cast_mul, ih, harmonic_succ,
      Nat.factorial_succ]
    push_cast
    have hm : (m : ℚ) + 1 ≠ 0 := by positivity
    field_simp

/-! ### Stirling transform operator $\mathcal{S}_{n, j}(f)$ -/

/-- The Stirling transform operator
$$\mathcal{S}_{n, j}(f) = \sum_{k = j}^{n} (-1)^{k - j} \genfrac{\{}{\}}{0pt}{}{n}{k}
  \genfrac{[}{]}{0pt}{}{k}{j} f(k)$$
acting on `f : ℕ → R` over a commutative ring `R`. -/
def stirlingOp {R : Type*} [CommRing R] (n j : ℕ) (f : ℕ → R) : R :=
  ∑ k ∈ Finset.Icc j n,
    (-1 : R) ^ (k - j) * (Nat.stirlingSecond n k : R) * (Nat.stirlingFirst k j : R) * f k

/-- Definitional unfolding of `stirlingOp`. -/
theorem stirlingOp_def {R : Type*} [CommRing R] (n j : ℕ) (f : ℕ → R) :
    stirlingOp n j f =
      ∑ k ∈ Finset.Icc j n,
        (-1 : R) ^ (k - j) * (Nat.stirlingSecond n k : R) * (Nat.stirlingFirst k j : R) * f k :=
  rfl

/-- Range-indexed form of `stirlingOp` using `Nat.signedStirlingFirst`:
$$\mathcal{S}_{n, j}(f) = \sum_{k = 0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} s(k, j) f(k).$$ -/
theorem stirlingOp_eq_sum_range {R : Type*} [CommRing R] (n j : ℕ) (f : ℕ → R) :
    stirlingOp n j f =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : R) * (Nat.signedStirlingFirst k j : R) * f k := by
  have hsub : Finset.Icc j n ⊆ Finset.range (n + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
  rw [stirlingOp_def]
  symm
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hk).1
    have hs : (Nat.signedStirlingFirst k j : R) =
        (-1 : R) ^ (k - j) * (Nat.stirlingFirst k j : R) := by
      simp [Nat.signedStirlingFirst_def]
    rw [hs]
    ring
  · intro k hk hnot
    rw [Finset.mem_Icc, not_and_or] at hnot
    rcases hnot with hlt | hgt
    · simp [Nat.signedStirlingFirst_eq_zero_of_lt (Nat.lt_of_not_ge hlt)]
    · exfalso
      exact hgt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- `stirlingOp n j f = 0` whenever `n < j`. -/
theorem stirlingOp_eq_zero_of_lt {R : Type*} [CommRing R] {n j : ℕ} (h : n < j) (f : ℕ → R) :
    stirlingOp n j f = 0 := by
  simp [stirlingOp_def, Finset.Icc_eq_empty_of_lt h]

/-- Diagonal evaluation $\mathcal{S}_{n, n}(f) = f(n)$. -/
@[simp]
theorem stirlingOp_self {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    stirlingOp n n f = f n := by
  simp [stirlingOp_def, Nat.stirlingSecond_self, Nat.stirlingFirst_self]

/-- Zero-column vanishing $\mathcal{S}_{n, 0}(f) = 0$ for all $n \ge 1$. -/
theorem stirlingOp_zero_right {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (f : ℕ → R) :
    stirlingOp n 0 f = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [stirlingOp_eq_sum_range]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  cases k with
  | zero => simp
  | succ k => simp

/-- First-column evaluation
$\mathcal{S}_{n, 1}(f) = \sum_{k = 1}^{n} (-1)^{k - 1} \genfrac{\{}{\}}{0pt}{}{n}{k} (k - 1)! f(k)$.
-/
theorem stirlingOp_one_right {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    stirlingOp n 1 f =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : R) ^ (k - 1) * (Nat.stirlingSecond n k : R) * ((k - 1).factorial : R) * f k := by
  rw [stirlingOp_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [stirlingFirst_one_right' (Finset.mem_Icc.mp hk).1]

/-- Second-column evaluation
$\mathcal{S}_{n, 2}(f) = \sum_{k = 2}^{n} (-1)^{k} \genfrac{\{}{\}}{0pt}{}{n}{k}
(k - 1)! H_{k - 1} f(k)$ over $\mathbb{Q}$. -/
theorem stirlingOp_two_right (n : ℕ) (f : ℕ → ℚ) :
    stirlingOp n 2 f =
      ∑ k ∈ Finset.Icc 2 n,
        (-1 : ℚ) ^ k * (Nat.stirlingSecond n k : ℚ) * ((k - 1).factorial : ℚ) *
          harmonic (k - 1) * f k := by
  rw [stirlingOp_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hpow : (-1 : ℚ) ^ (k - 2) = (-1 : ℚ) ^ k := by
    have hksub : k = (k - 2) + 2 := by omega
    conv_rhs => rw [hksub, pow_add]
    norm_num
  rw [hpow, stirlingFirst_two_right (by omega)]
  ring

/-- Constant-one evaluation $\mathcal{S}_{n, j}(1) = \delta_{n, j}$. -/
theorem stirlingOp_const_one {R : Type*} [CommRing R] (n j : ℕ) :
    stirlingOp n j (fun _ ↦ (1 : R)) = if n = j then 1 else 0 := by
  rw [stirlingOp_eq_sum_range]
  have hid :
      (∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : R) * (Nat.signedStirlingFirst k j : R) * (1 : R)) =
      ((∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : ℤ) * Nat.signedStirlingFirst k j : ℤ) : R) := by
    simp
  rw [hid, Nat.sum_stirlingSecond_mul_signedStirlingFirst]
  split_ifs <;> simp

/-- Pointwise congruence for `stirlingOp` on `k ∈ Icc j n`. -/
theorem stirlingOp_congr {R : Type*} [CommRing R] (n j : ℕ) {f g : ℕ → R}
    (h : ∀ k ∈ Finset.Icc j n, f k = g k) :
    stirlingOp n j f = stirlingOp n j g := by
  rw [stirlingOp_def, stirlingOp_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [h k hk]

/-- Additivity of `stirlingOp` in the sequence argument. -/
theorem stirlingOp_add {R : Type*} [CommRing R] (n j : ℕ) (f g : ℕ → R) :
    stirlingOp n j (fun k ↦ f k + g k) = stirlingOp n j f + stirlingOp n j g := by
  simp only [stirlingOp_def, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `stirlingOp` in the sequence argument. -/
theorem stirlingOp_sub {R : Type*} [CommRing R] (n j : ℕ) (f g : ℕ → R) :
    stirlingOp n j (fun k ↦ f k - g k) = stirlingOp n j f - stirlingOp n j g := by
  simp only [stirlingOp_def, mul_sub, Finset.sum_sub_distrib]

/-- Left scalar multiplication for `stirlingOp`. -/
theorem stirlingOp_const_mul {R : Type*} [CommRing R] (n j : ℕ) (c : R) (f : ℕ → R) :
    stirlingOp n j (fun k ↦ c * f k) = c * stirlingOp n j f := by
  simp only [stirlingOp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-! ### Main recurrence (`Theorem 1`) -/

private lemma sum_range_shift_of_zero {R : Type*} [AddCommMonoid R] (n : ℕ) (g : ℕ → R)
    (hg0 : g 0 = 0) (hgn : g (n + 1) = 0) :
    ∑ k ∈ Finset.range (n + 1), g k = ∑ k ∈ Finset.range (n + 1), g (k + 1) := by
  calc
    ∑ k ∈ Finset.range (n + 1), g k
        = ∑ k ∈ Finset.range (n + 1), g k + g (n + 1) := by rw [hgn, add_zero]
    _ = ∑ k ∈ Finset.range (n + 2), g k := (Finset.sum_range_succ g (n + 1)).symm
    _ = ∑ k ∈ Finset.range (n + 1), g (k + 1) + g 0 := Finset.sum_range_succ' g (n + 1)
    _ = ∑ k ∈ Finset.range (n + 1), g (k + 1) := by rw [hg0, add_zero]

/-- Helper identity splitting `stirlingOp (n + 1) j f` via the Stirling recurrences
(`\label{Eq: 1}`, written in signed-Stirling form). -/
theorem stirlingOp_succ_left_eq_three_sums {R : Type*} [CommRing R] {n j : ℕ} (hj : 1 ≤ j)
    (f : ℕ → R) :
    stirlingOp (n + 1) j f =
      ∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : R) * (Nat.signedStirlingFirst k (j - 1) : R) * f k -
        ∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : R) * (Nat.signedStirlingFirst (k + 1) j : R) * f k +
        ∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : R) * (Nat.signedStirlingFirst (k + 1) j : R) * f (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  clear hj
  simp only [add_tsub_cancel_right]
  rw [stirlingOp_eq_sum_range, Finset.sum_range_succ']
  simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero,
    Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  have hfirst :
      ∑ x ∈ Finset.range (n + 1),
          ((x + 1 : R) * (Nat.stirlingSecond n (x + 1) : R)) *
            (Nat.signedStirlingFirst (x + 1) (m + 1) : R) * f (x + 1) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : R) * (Nat.signedStirlingFirst k m : R) * f k -
        ∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : R) * (Nat.signedStirlingFirst (k + 1) (m + 1) : R) * f k := by
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
            (Nat.stirlingSecond n k : R) * ((k : R) * (Nat.signedStirlingFirst k (m + 1) : R)) *
              f k =
          ∑ x ∈ Finset.range (n + 1),
            ((x + 1 : R) * (Nat.stirlingSecond n (x + 1) : R)) *
              (Nat.signedStirlingFirst (x + 1) (m + 1) : R) * f (x + 1) := by
      simpa [Nat.cast_add, Nat.cast_one, mul_assoc, mul_left_comm, mul_comm] using
        sum_range_shift_of_zero n
          (fun k ↦ (Nat.stirlingSecond n k : R) *
            ((k : R) * (Nat.signedStirlingFirst k (m + 1) : R)) * f k)
          (by simp)
          (by simp [Nat.stirlingSecond_eq_zero_of_lt n.lt_succ_self])
    rw [← hshift, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.signedStirlingFirst_succ_succ]
    push_cast
    ring
  rw [← hfirst]
  simp only [add_mul, Finset.sum_add_distrib]

/-- **Main Recurrence** (`Theorem 1`):
For any commutative ring `R`, any function `f : ℕ → R`, and all integers $j \ge 1$,
$$\mathcal{S}_{n + 1, j}(f) - \mathcal{S}_{n, j - 1}(f) =
  \mathcal{S}_{n + 1, j}(\Delta f) - \mathcal{S}_{n, j}(x \Delta f).$$ -/
theorem main_recurrence {R : Type*} [CommRing R] (f : ℕ → R) {n j : ℕ} (hj : 1 ≤ j) :
    stirlingOp (n + 1) j f - stirlingOp n (j - 1) f =
      stirlingOp (n + 1) j (backwardDiff f) -
        stirlingOp n j (fun k ↦ (k : R) * backwardDiff f k) := by
  have hlhs :
      stirlingOp (n + 1) j f - stirlingOp n (j - 1) f =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : R) * (Nat.signedStirlingFirst (k + 1) j : R) *
            backwardDiff f (k + 1) := by
    rw [stirlingOp_succ_left_eq_three_sums hj f, stirlingOp_eq_sum_range (R := R) n (j - 1) f]
    simp only [backwardDiff_succ (R := R), sub_eq_add_neg, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hrhs :
      stirlingOp (n + 1) j (backwardDiff f) -
          stirlingOp n j (fun k ↦ (k : R) * backwardDiff f k) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : R) * (Nat.signedStirlingFirst (k + 1) j : R) *
            backwardDiff f (k + 1) := by
    rw [stirlingOp_eq_sum_range (R := R) (n + 1) j (backwardDiff f),
      stirlingOp_eq_sum_range (R := R) n j (fun k ↦ (k : R) * backwardDiff f k)]
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
            (Nat.stirlingSecond n k : R) * (Nat.signedStirlingFirst k j : R) *
              ((k : R) * backwardDiff f k) =
          ∑ x ∈ Finset.range (n + 1),
            ((x + 1 : R) * (Nat.stirlingSecond n (x + 1) : R)) *
              (Nat.signedStirlingFirst (x + 1) j : R) * backwardDiff f (x + 1) := by
      simpa [Nat.cast_add, Nat.cast_one, mul_assoc, mul_left_comm, mul_comm] using
        sum_range_shift_of_zero n
          (fun k ↦ (Nat.stirlingSecond n k : R) * (Nat.signedStirlingFirst k j : R) *
            ((k : R) * backwardDiff f k))
          (by simp)
          (by simp [Nat.stirlingSecond_eq_zero_of_lt n.lt_succ_self])
    rw [hshift, Finset.sum_range_succ']
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero,
      Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hlhs, hrhs]

end

end Papers.arxiv_2610_33073
