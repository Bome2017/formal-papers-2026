module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
K. Mahesh Krishna, "Noncommutative Cauchy Bound and Noncommutative Montel Bound for Roots of
Polynomials", arXiv:2606.19355v1, https://arxiv.org/abs/2606.19355v1. Original paper copyright (c)
2026 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Ring.Basic

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Positivity

/-!
# Noncommutative Montel Bounds for Roots of Polynomials over Banach Algebras

Formalization of the noncommutative Montel bounds from Section 2 of K. Mahesh Krishna,
*Noncommutative Cauchy Bound and Noncommutative Montel Bound for Roots of Polynomials*
(`CAUCHY.tex`, `arXiv:2606.19355v1`):

* Theorem 2.8 (`Papers.arxiv_2606_19355.NormedRing.norm_le_max_one_sum_of_monic_left`): monic
  noncommutative Montel upper bound under `‖u ^ n‖ = ‖u‖ ^ n`.
* Corollary 2.9 (`Papers.arxiv_2606_19355.NormedRing.norm_le_max_one_sum_mul_inv_of_left`): under
  invertible `a_n` and `‖u ^ n‖ = ‖u‖ ^ n`,
  `‖u‖ ≤ max 1 (∑ j ∈ range n, ‖a_n⁻¹ * a_j‖) ≤ max 1 (‖a_n⁻¹‖ * ∑ j ∈ range n, ‖a_j‖)` (using
  non-strict `≤`; see `README.md` Formalization Notes and `ErrataAndWitnesses.lean`).
* Theorem 2.10 (`Papers.arxiv_2606_19355.NormedRing.one_div_norm_inv_le_max_one_sum_of_monic_left`):
  invertible `u` monic Montel upper bound `1 / ‖(u⁻¹ : A)‖ ≤ max 1 (∑ j ∈ range n, ‖a_j‖)` (holds
  without `[NormOneClass A]` via `one_le_norm_one`).
* Corollary 2.11
  (`Papers.arxiv_2606_19355.NormedRing.one_div_norm_inv_le_max_one_sum_mul_inv_of_left`):
  invertible `u` and invertible `a_n` Montel upper bound.
* Theorem 2.12 (`Papers.arxiv_2606_19355.NormedRing.montel_lower_bound_of_left`): under
  `[Nontrivial A]`, invertible `a₀`, and invertible `u` (omitting unused invertibility of `a_n`),
  `‖(u : A)‖ ≥ 1 / max 1 (∑ j ∈ Ico 1 (n + 1), ‖a₀⁻¹ * a_j‖)`.

## Main declarations

* `Papers.arxiv_2606_19355.NormedRing.norm_le_max_one_sum_of_monic_left`
* `Papers.arxiv_2606_19355.NormedRing.norm_le_max_one_sum_mul_inv_of_left`
* `Papers.arxiv_2606_19355.NormedRing.one_div_norm_inv_le_max_one_sum_of_monic_left`
* `Papers.arxiv_2606_19355.NormedRing.one_div_norm_inv_le_max_one_sum_mul_inv_of_left`
* `Papers.arxiv_2606_19355.NormedRing.montel_lower_bound_of_left`

## Source correspondence

* `CAUCHY.tex` (`arXiv:2606.19355v1`), Section 2 (Theorems 2.8, 2.10, 2.12; Corollaries 2.9, 2.11).
-/

@[expose] public section

namespace Papers.arxiv_2606_19355

open Finset

namespace NormedRing

section Auxiliary

private lemma pow_mul_pow_inv_eq_sub {A : Type*} [Ring A] (u : Aˣ) {j k : ℕ}
    (hjk : j ≤ k) : (u : A) ^ j * ((u⁻¹ : Aˣ) : A) ^ k = ((u⁻¹ : Aˣ) : A) ^ (k - j) := by
  have h1 : (u : A) ^ j * ((u⁻¹ : Aˣ) : A) ^ j = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    simp
  conv_lhs => rw [← Nat.add_sub_cancel' hjk, pow_add, ← mul_assoc, h1, one_mul]

private lemma sum_mul_norm_le_mul_sum {A : Type*} [NormedRing A] (n : ℕ) (f : ℕ → A) (c : A) :
    ∑ j ∈ range n, ‖c * f j‖ ≤ ‖c‖ * ∑ j ∈ range n, ‖f j‖ := by
  rw [Finset.mul_sum]
  exact sum_le_sum fun j _ ↦ norm_mul_le c (f j)

private lemma sum_Ico_mul_norm_le_mul_sum {A : Type*} [NormedRing A] (n : ℕ) (f : ℕ → A)
    (c : A) :
    ∑ j ∈ Ico 1 (n + 1), ‖c * f j‖ ≤ ‖c‖ * ∑ j ∈ Ico 1 (n + 1), ‖f j‖ := by
  rw [Finset.mul_sum]
  exact sum_le_sum fun j _ ↦ norm_mul_le c (f j)

private lemma norm_pow_lt_one_le {A : Type*} [NormedRing A] {x : A} (hx0 : 0 < ‖x‖)
    (hx1 : ‖x‖ < 1) {m : ℕ} (hm : 1 ≤ m) : ‖x ^ m‖ ≤ ‖x‖ := by
  have hpow : ‖x ^ m‖ ≤ ‖x‖ ^ m := norm_pow_le' x hm
  have hle : ‖x‖ ^ m ≤ ‖x‖ := by
    conv_rhs => rw [← pow_one ‖x‖]
    exact pow_le_pow_of_le_one hx0.le hx1.le hm
  exact hpow.trans hle

end Auxiliary

section MontelBounds

variable {A : Type*} [NormedRing A]

/-- **Noncommutative Montel upper bound (monic left-coefficient case, Theorem 2.8).**
Let `A` be a unital normed ring (in particular, a unital Banach algebra) and let
`p(z) = a₀ + a₁ z + ⋯ + a_{n-1} z^{n-1} + z^n`. If `u ∈ A` satisfies `p(u) = 0` and
`‖u ^ n‖ = ‖u‖ ^ n`, then `‖u‖ ≤ max 1 (∑ j ∈ range n, ‖a_j‖)`. -/
theorem norm_le_max_one_sum_of_monic_left {n : ℕ} (a : ℕ → A) {u : A}
    (hroot : (∑ j ∈ range n, a j * u ^ j) + u ^ n = 0) (hpow : ‖u ^ n‖ = ‖u‖ ^ n) :
    ‖u‖ ≤ max 1 (∑ j ∈ range n, ‖a j‖) := by
  by_cases hu1 : ‖u‖ ≤ 1
  · exact hu1.trans (le_max_left _ _)
  have hu_gt : 1 < ‖u‖ := lt_of_not_ge hu1
  have hn : n ≠ 0 := by
    rintro rfl
    rw [range_zero, sum_empty, zero_add, pow_zero] at hroot
    have hsub : Subsingleton A := subsingleton_iff_zero_eq_one.mp hroot.symm
    have hu0 : u = 0 := Subsingleton.elim u 0
    rw [hu0, norm_zero] at hu_gt
    linarith
  have hun_eq : u ^ n = -∑ j ∈ range n, a j * u ^ j := eq_neg_of_add_eq_zero_right hroot
  have hbound : ‖u‖ ^ n ≤ ‖u‖ ^ (n - 1) * ∑ j ∈ range n, ‖a j‖ := by
    calc
      ‖u‖ ^ n = ‖u ^ n‖ := hpow.symm
      _ = ‖∑ j ∈ range n, a j * u ^ j‖ := by rw [hun_eq, norm_neg]
      _ ≤ ∑ j ∈ range n, ‖a j * u ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ range n, ‖a j‖ * ‖u‖ ^ j := by
        refine sum_le_sum fun j _ ↦ ?_
        rcases eq_or_ne j 0 with rfl | hj0
        · simp
        · exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.pos_of_ne_zero hj0)) (norm_nonneg _))
      _ ≤ ∑ j ∈ range n, ‖a j‖ * ‖u‖ ^ (n - 1) := by
        refine sum_le_sum fun j hj ↦ ?_
        have hj_le : j ≤ n - 1 := Nat.le_sub_one_of_lt (mem_range.mp hj)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu_gt.le hj_le) (norm_nonneg _)
      _ = ‖u‖ ^ (n - 1) * ∑ j ∈ range n, ‖a j‖ := by rw [← sum_mul, mul_comm]
  have hpow_pos : 0 < ‖u‖ ^ (n - 1) := pow_pos (zero_lt_one.trans hu_gt) (n - 1)
  have hpow_eq : ‖u‖ ^ n = ‖u‖ ^ (n - 1) * ‖u‖ := by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)), pow_succ]
  rw [hpow_eq] at hbound
  exact (le_of_mul_le_mul_left hbound hpow_pos).trans (le_max_right _ _)

/-- **Noncommutative Montel upper bound (invertible leading coefficient, Corollary 2.9).**
Let `A` be a unital normed ring and `p(z) = a₀ + a₁ z + ⋯ + a_n z^n` with `a_n` invertible
(`an : Aˣ`). If `u ∈ A` satisfies `p(u) = 0` and `‖u ^ n‖ = ‖u‖ ^ n`, then
`‖u‖ ≤ max 1 (∑ j ∈ range n, ‖a_n⁻¹ * a_j‖) ≤ max 1 (‖a_n⁻¹‖ * ∑ j ∈ range n, ‖a_j‖)`.

This uses non-strict `≤` in place of the strict `<` printed in Corollary 2.9 of `CAUCHY.tex`,
which fails when equality holds (e.g., `z² - u z = 0` at `u = diag(2, 0)` in `M₂(ℂ)`). -/
theorem norm_le_max_one_sum_mul_inv_of_left {n : ℕ} (a : ℕ → A) (an : Aˣ)
    (han : a n = an) {u : A}
    (hroot : ∑ j ∈ range (n + 1), a j * u ^ j = 0) (hpow : ‖u ^ n‖ = ‖u‖ ^ n) :
    ‖u‖ ≤ max 1 (∑ j ∈ range n, ‖((an⁻¹ : Aˣ) : A) * a j‖) ∧
      max 1 (∑ j ∈ range n, ‖((an⁻¹ : Aˣ) : A) * a j‖) ≤
        max 1 (‖((an⁻¹ : Aˣ) : A)‖ * ∑ j ∈ range n, ‖a j‖) := by
  have hmonic : (∑ j ∈ range n, (((an⁻¹ : Aˣ) : A) * a j) * u ^ j) + u ^ n = 0 := by
    rw [sum_range_succ, han] at hroot
    have hmul := congrArg (fun x ↦ ((an⁻¹ : Aˣ) : A) * x) hroot
    simp only [mul_zero, mul_add, mul_sum] at hmul
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hmul
    convert hmul using 2
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc]
  refine ⟨norm_le_max_one_sum_of_monic_left (fun j ↦ ((an⁻¹ : Aˣ) : A) * a j) hmonic hpow, ?_⟩
  exact max_le_max_left 1 (sum_mul_norm_le_mul_sum n a ((an⁻¹ : Aˣ) : A))

/-- **Noncommutative Montel upper bound (invertible-element monic case, Theorem 2.10).**
Let `A` be a unital normed ring (in particular, a unital Banach algebra) and let
`p(z) = a₀ + a₁ z + ⋯ + a_{n-1} z^{n-1} + z^n`. If `u : Aˣ` is an invertible root `p(u) = 0`,
then `1 / ‖(u⁻¹ : A)‖ ≤ max 1 (∑ j ∈ range n, ‖a_j‖)`.

Note: this holds in every `NormedRing A` without requiring `[NormOneClass A]`, using
`one_le_norm_one` (`1 ≤ ‖(1 : A)‖`) in the nontrivial case (and `1 / 0 = 0 ≤ 1` in the trivial
ring). -/
theorem one_div_norm_inv_le_max_one_sum_of_monic_left {n : ℕ} (a : ℕ → A) (u : Aˣ)
    (hroot : (∑ j ∈ range n, a j * (u : A) ^ j) + (u : A) ^ n = 0) :
    1 / ‖((u⁻¹ : Aˣ) : A)‖ ≤ max 1 (∑ j ∈ range n, ‖a j‖) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · have hu0 : ((u⁻¹ : Aˣ) : A) = 0 := Subsingleton.elim _ 0
    rw [hu0, norm_zero, div_zero]
    exact zero_le_one.trans (le_max_left _ _)
  · by_cases hle : 1 / ‖((u⁻¹ : Aˣ) : A)‖ ≤ 1
    · exact hle.trans (le_max_left _ _)
    have hgt : 1 < 1 / ‖((u⁻¹ : Aˣ) : A)‖ := lt_of_not_ge hle
    have huinv_pos : 0 < ‖((u⁻¹ : Aˣ) : A)‖ := norm_pos_iff.mpr (Units.ne_zero u⁻¹)
    have huinv_lt : ‖((u⁻¹ : Aˣ) : A)‖ < 1 := by
      rwa [one_lt_div huinv_pos] at hgt
    have hn : n ≠ 0 := by
      rintro rfl
      rw [range_zero, sum_empty, zero_add, pow_zero] at hroot
      exact one_ne_zero hroot
    have hmul : (1 : A) = -∑ j ∈ range n, a j * ((u⁻¹ : Aˣ) : A) ^ (n - j) := by
      have hm := congrArg (fun x ↦ x * ((u⁻¹ : Aˣ) : A) ^ n) hroot
      simp only [zero_mul, add_mul, sum_mul] at hm
      have hpow1 : (u : A) ^ n * ((u⁻¹ : Aˣ) : A) ^ n = 1 := by
        simpa [Nat.sub_self] using pow_mul_pow_inv_eq_sub u (le_refl n)
      have hsim : ∑ j ∈ range n, a j * (u : A) ^ j * ((u⁻¹ : Aˣ) : A) ^ n =
          ∑ j ∈ range n, a j * ((u⁻¹ : Aˣ) : A) ^ (n - j) := by
        refine sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ n := (mem_range.mp hj).le
        rw [mul_assoc, pow_mul_pow_inv_eq_sub u hj_le]
      rw [hpow1, hsim] at hm
      exact eq_neg_of_add_eq_zero_right hm
    have hsum_bound : 1 ≤ ‖((u⁻¹ : Aˣ) : A)‖ * ∑ j ∈ range n, ‖a j‖ := by
      calc
        (1 : ℝ) ≤ ‖(1 : A)‖ := one_le_norm_one A
        _ = ‖∑ j ∈ range n, a j * ((u⁻¹ : Aˣ) : A) ^ (n - j)‖ := by rw [hmul, norm_neg]
        _ ≤ ∑ j ∈ range n, ‖a j * ((u⁻¹ : Aˣ) : A) ^ (n - j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ range n, ‖a j‖ * ‖((u⁻¹ : Aˣ) : A) ^ (n - j)‖ :=
          sum_le_sum fun j _ ↦ norm_mul_le _ _
        _ ≤ ∑ j ∈ range n, ‖a j‖ * ‖((u⁻¹ : Aˣ) : A)‖ := by
          refine sum_le_sum fun j hj ↦ ?_
          have hsub : 1 ≤ n - j := Nat.sub_pos_of_lt (mem_range.mp hj)
          exact mul_le_mul_of_nonneg_left (norm_pow_lt_one_le huinv_pos huinv_lt hsub)
            (norm_nonneg _)
        _ = ‖((u⁻¹ : Aˣ) : A)‖ * ∑ j ∈ range n, ‖a j‖ := by rw [← sum_mul, mul_comm]
    have hdiv_le : 1 / ‖((u⁻¹ : Aˣ) : A)‖ ≤ ∑ j ∈ range n, ‖a j‖ := by
      rwa [div_le_iff₀' huinv_pos]
    exact hdiv_le.trans (le_max_right _ _)

/-- **Noncommutative Montel upper bound (invertible `u` and invertible `a_n`, Corollary 2.11).**
Let `A` be a unital normed ring and `p(z) = a₀ + a₁ z + ⋯ + a_n z^n` with `a_n` invertible
(`an : Aˣ`). If `u : Aˣ` is an invertible root `p(u) = 0`, then
`1 / ‖(u⁻¹ : A)‖ ≤ max 1 (∑ j ∈ range n, ‖a_n⁻¹ * a_j‖)`
and
`max 1 (∑ j ∈ range n, ‖a_n⁻¹ * a_j‖) ≤ max 1 (‖a_n⁻¹‖ * ∑ j ∈ range n, ‖a_j‖)`. -/
theorem one_div_norm_inv_le_max_one_sum_mul_inv_of_left {n : ℕ} (a : ℕ → A) (an : Aˣ)
    (han : a n = an) (u : Aˣ) (hroot : ∑ j ∈ range (n + 1), a j * (u : A) ^ j = 0) :
    1 / ‖((u⁻¹ : Aˣ) : A)‖ ≤ max 1 (∑ j ∈ range n, ‖((an⁻¹ : Aˣ) : A) * a j‖) ∧
      max 1 (∑ j ∈ range n, ‖((an⁻¹ : Aˣ) : A) * a j‖) ≤
        max 1 (‖((an⁻¹ : Aˣ) : A)‖ * ∑ j ∈ range n, ‖a j‖) := by
  have hmonic :
      (∑ j ∈ range n, (((an⁻¹ : Aˣ) : A) * a j) * (u : A) ^ j) + (u : A) ^ n = 0 := by
    rw [sum_range_succ, han] at hroot
    have hmul := congrArg (fun x ↦ ((an⁻¹ : Aˣ) : A) * x) hroot
    simp only [mul_zero, mul_add, mul_sum] at hmul
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hmul
    convert hmul using 2
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc]
  refine ⟨one_div_norm_inv_le_max_one_sum_of_monic_left (fun j ↦ ((an⁻¹ : Aˣ) : A) * a j)
    u hmonic, ?_⟩
  exact max_le_max_left 1 (sum_mul_norm_le_mul_sum n a ((an⁻¹ : Aˣ) : A))

/-- **Noncommutative Montel lower bound (Theorem 2.12).**
Let `A` be a nontrivial unital normed ring and `p(z) = a₀ + a₁ z + ⋯ + a_n z^n` with `a₀`
invertible (`a0 : Aˣ`, generalizing the source statement by omitting unused invertibility of `a_n`).
If `u : Aˣ` is an invertible root `p(u) = 0`, then
`‖(u : A)‖ ≥ 1 / max 1 (∑ j ∈ Ico 1 (n + 1), ‖a₀⁻¹ * a_j‖)`
and
`1 / max 1 (∑ j ∈ Ico 1 (n + 1), ‖a₀⁻¹ * a_j‖) ≥`
`1 / max 1 (‖a₀⁻¹‖ * ∑ j ∈ Ico 1 (n + 1), ‖a_j‖)`. -/
theorem montel_lower_bound_of_left [Nontrivial A] {n : ℕ} (a : ℕ → A)
    (a0 : Aˣ) (ha0 : a 0 = a0)
    (u : Aˣ) (hroot : ∑ j ∈ range (n + 1), a j * (u : A) ^ j = 0) :
    1 / max 1 (∑ j ∈ Ico 1 (n + 1), ‖((a0⁻¹ : Aˣ) : A) * a j‖) ≤ ‖(u : A)‖ ∧
      1 / max 1 (‖((a0⁻¹ : Aˣ) : A)‖ * ∑ j ∈ Ico 1 (n + 1), ‖a j‖) ≤
        1 / max 1 (∑ j ∈ Ico 1 (n + 1), ‖((a0⁻¹ : Aˣ) : A) * a j‖) := by
  have hu_ne : (u : A) ≠ 0 := Units.ne_zero u
  have hrev_root :
      ∑ j ∈ range (n + 1), a (n - j) * ((u⁻¹ : Aˣ) : A) ^ j = 0 := by
    have hmul := congrArg (fun x ↦ x * ((u⁻¹ : Aˣ) : A) ^ n) hroot
    simp only [zero_mul, sum_mul] at hmul
    have hsim : ∑ j ∈ range (n + 1), a j * (u : A) ^ j * ((u⁻¹ : Aˣ) : A) ^ n =
        ∑ j ∈ range (n + 1), a j * ((u⁻¹ : Aˣ) : A) ^ (n - j) := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [mul_assoc, pow_mul_pow_inv_eq_sub u hjn]
    rw [hsim, ← sum_range_reflect (fun j ↦ a j * ((u⁻¹ : Aˣ) : A) ^ (n - j)) (n + 1)] at hmul
    convert hmul using 2 with j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show n + 1 - 1 - j = n - j from by omega, Nat.sub_sub_self hjn]
  have ha0' : a (n - n) = a0 := by simpa using ha0
  have hup := (one_div_norm_inv_le_max_one_sum_mul_inv_of_left
    (fun j ↦ a (n - j)) a0 ha0' u⁻¹ hrev_root).1
  have huinv_inv : (((u⁻¹ : Aˣ)⁻¹ : Aˣ) : A) = (u : A) := by simp
  rw [huinv_inv] at hup
  have hsum_eq : ∑ j ∈ range n, ‖((a0⁻¹ : Aˣ) : A) * a (n - j)‖ =
      ∑ j ∈ Ico 1 (n + 1), ‖((a0⁻¹ : Aˣ) : A) * a j‖ := by
    rw [← sum_range_reflect (fun j ↦ ‖((a0⁻¹ : Aˣ) : A) * a (n - j)‖) n]
    have hbij : ∑ j ∈ range n, ‖((a0⁻¹ : Aˣ) : A) * a (n - (n - 1 - j))‖ =
        ∑ j ∈ range n, ‖((a0⁻¹ : Aˣ) : A) * a (j + 1)‖ := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n := mem_range.mp hj
      rw [show n - (n - 1 - j) = j + 1 from by omega]
    rw [hbij, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    refine sum_congr rfl fun j _ ↦ by rw [add_comm]
  rw [hsum_eq] at hup
  have hpos_u : 0 < ‖(u : A)‖ := norm_pos_iff.mpr hu_ne
  have hpos_max : 0 < max 1 (∑ j ∈ Ico 1 (n + 1), ‖((a0⁻¹ : Aˣ) : A) * a j‖) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hinv_le :
      1 / max 1 (∑ j ∈ Ico 1 (n + 1), ‖((a0⁻¹ : Aˣ) : A) * a j‖) ≤ ‖(u : A)‖ := by
    rw [div_le_iff₀ hpos_max, ← div_le_iff₀' hpos_u, one_div]
    simpa [one_div] using hup
  have hle_sum :
      ∑ j ∈ Ico 1 (n + 1), ‖((a0⁻¹ : Aˣ) : A) * a j‖ ≤
        ‖((a0⁻¹ : Aˣ) : A)‖ * ∑ j ∈ Ico 1 (n + 1), ‖a j‖ :=
    sum_Ico_mul_norm_le_mul_sum n a ((a0⁻¹ : Aˣ) : A)
  have hcomp :
      1 / max 1 (‖((a0⁻¹ : Aˣ) : A)‖ * ∑ j ∈ Ico 1 (n + 1), ‖a j‖) ≤
        1 / max 1 (∑ j ∈ Ico 1 (n + 1), ‖((a0⁻¹ : Aˣ) : A) * a j‖) :=
    one_div_le_one_div_of_le hpos_max (max_le_max_left 1 hle_sum)
  exact ⟨hinv_le, hcomp⟩

end MontelBounds

end NormedRing

end Papers.arxiv_2606_19355
