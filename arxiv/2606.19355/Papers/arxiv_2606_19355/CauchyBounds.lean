module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
K. Mahesh Krishna, "Noncommutative Cauchy Bound and Noncommutative Montel Bound for Roots of
Polynomials", arXiv:2606.19355v1, https://arxiv.org/abs/2606.19355v1. Original paper copyright (c)
2026 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.Normed.Ring.Basic

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Positivity

/-!
# Noncommutative Cauchy Bounds for Roots of Polynomials over Banach and C*-Algebras

Formalization of the noncommutative Cauchy bounds from Section 2 of K. Mahesh Krishna,
*Noncommutative Cauchy Bound and Noncommutative Montel Bound for Roots of Polynomials*
(`CAUCHY.tex`, `arXiv:2606.19355v1`):

* Theorem 2.1 (`Papers.arxiv_2606_19355.NormedRing.norm_lt_one_add_sup_of_monic_left`):
  noncommutative Cauchy upper bound for monic left-coefficient polynomials under `‖u ^ n‖ = ‖u‖
  ^ n`.
* Corollary 2.2 (`Papers.arxiv_2606_19355.NormedRing.norm_lt_one_add_sup_mul_inv_of_left`):
  noncommutative Cauchy upper bound for left-coefficient polynomials with invertible `a_n` under
  `‖u ^ n‖ = ‖u‖ ^ n`.
* Theorem 2.3 (`Papers.arxiv_2606_19355.NormedRing.cauchy_lower_bound_of_left`): left-coefficient
  Cauchy lower bound under `[Nontrivial A]`, invertible `a_0`, invertible `u`, and
  `‖(u⁻¹ : A) ^ n‖ = ‖(u⁻¹ : A)‖ ^ n` (omitting unused invertibility of `a_n`).
* Corollary 2.4 (`CStarAlgebra.norm_lt_one_add_sup_mul_inv_of_isStarNormal_left`
  and `Papers.arxiv_2606_19355.CStarAlgebra.norm_lt_one_add_sup_mul_inv_of_isSelfAdjoint_left`):
  C*-algebra left-coefficient Cauchy upper bounds.
* Theorem 2.5 (`Papers.arxiv_2606_19355.NormedRing.norm_lt_one_add_sup_of_monic_right` and
  `Papers.arxiv_2606_19355.NormedRing.norm_lt_one_add_sup_mul_inv_of_right`): right-coefficient
  Cauchy upper bounds.
* Theorem 2.6 (`Papers.arxiv_2606_19355.NormedRing.cauchy_lower_bound_of_right`): right-coefficient
  Cauchy lower bound under `[Nontrivial A]`, invertible `a_0`, invertible `u`, and
  `‖(u⁻¹ : A) ^ n‖ = ‖(u⁻¹ : A)‖ ^ n` (omitting unused invertibility of `a_n`).
* Corollary 2.7 (`CStarAlgebra.norm_lt_one_add_sup_mul_inv_of_isStarNormal_right`
  and `Papers.arxiv_2606_19355.CStarAlgebra.norm_lt_one_add_sup_mul_inv_of_isSelfAdjoint_right`):
  C*-algebra right-coefficient Cauchy upper bounds using uniform right-coefficient evaluation
  `∑ j, u ^ j * a_j = 0` (see `README.md` Formalization Notes and `ErrataAndWitnesses.lean`).

## Main declarations

* `Papers.arxiv_2606_19355.NormedRing.norm_lt_one_add_sup_of_monic_left`
* `Papers.arxiv_2606_19355.NormedRing.norm_lt_one_add_sup_mul_inv_of_left`
* `Papers.arxiv_2606_19355.NormedRing.cauchy_lower_bound_of_left`
* `Papers.arxiv_2606_19355.CStarAlgebra.norm_lt_one_add_sup_mul_inv_of_isStarNormal_left`
* `Papers.arxiv_2606_19355.CStarAlgebra.norm_lt_one_add_sup_mul_inv_of_isSelfAdjoint_left`
* `Papers.arxiv_2606_19355.NormedRing.norm_lt_one_add_sup_of_monic_right`
* `Papers.arxiv_2606_19355.NormedRing.norm_lt_one_add_sup_mul_inv_of_right`
* `Papers.arxiv_2606_19355.NormedRing.cauchy_lower_bound_of_right`
* `Papers.arxiv_2606_19355.CStarAlgebra.norm_lt_one_add_sup_mul_inv_of_isStarNormal_right`
* `Papers.arxiv_2606_19355.CStarAlgebra.norm_lt_one_add_sup_mul_inv_of_isSelfAdjoint_right`

## Source correspondence

* `CAUCHY.tex` (`arXiv:2606.19355v1`), Section 2 (Theorems 2.1, 2.3, 2.5, 2.6; Corollaries 2.2,
  2.4, 2.7).
-/

@[expose] public section

namespace Papers.arxiv_2606_19355

open Finset

open scoped NNReal

namespace NormedRing

section Auxiliary

private lemma sum_geom_mul_sub_one {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    (∑ j ∈ range n, r ^ j) * (r - 1) = r ^ n - 1 := by
  rw [geom_sum_eq hr, div_mul_cancel₀ _ (sub_ne_zero.mpr hr)]

private lemma pow_inv_mul_pow_eq {A : Type*} [Ring A] (u : Aˣ) {j k : ℕ}
    (hjk : j ≤ k) : ((u⁻¹ : Aˣ) : A) ^ k * (u : A) ^ j = ((u⁻¹ : Aˣ) : A) ^ (k - j) := by
  have h1 : ((u⁻¹ : Aˣ) : A) ^ j * (u : A) ^ j = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    simp
  conv_lhs => rw [← Nat.sub_add_cancel hjk, pow_add, mul_assoc, h1, mul_one]

private lemma pow_mul_pow_inv_eq {A : Type*} [Ring A] (u : Aˣ) {j k : ℕ}
    (hjk : j ≤ k) : (u : A) ^ j * ((u⁻¹ : Aˣ) : A) ^ k = ((u⁻¹ : Aˣ) : A) ^ (k - j) := by
  have h1 : (u : A) ^ j * ((u⁻¹ : Aˣ) : A) ^ j = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    simp
  conv_lhs => rw [← Nat.add_sub_cancel' hjk, pow_add, ← mul_assoc, h1, one_mul]

private lemma sup_range_mul_le {A : Type*} [NormedRing A] (n : ℕ) (f : ℕ → A) (c : A) :
    (((range n).sup fun j ↦ ‖c * f j‖₊ : ℝ≥0) : ℝ) ≤
      ‖c‖ * (((range n).sup fun j ↦ ‖f j‖₊ : ℝ≥0) : ℝ) := by
  have h1 : ((range n).sup fun j ↦ ‖c * f j‖₊) ≤
      ‖c‖₊ * ((range n).sup fun j ↦ ‖f j‖₊) := by
    refine Finset.sup_le fun j hj ↦ ?_
    calc
      ‖c * f j‖₊ ≤ ‖c‖₊ * ‖f j‖₊ := nnNorm_mul_le c (f j)
      _ ≤ ‖c‖₊ * (range n).sup (fun k ↦ ‖f k‖₊) :=
        mul_le_mul_right (Finset.le_sup (f := fun k ↦ ‖f k‖₊) hj) ‖c‖₊
  exact_mod_cast h1

private lemma sup_range_le_mul {A : Type*} [NormedRing A] (n : ℕ) (f : ℕ → A) (c : A) :
    (((range n).sup fun j ↦ ‖f j * c‖₊ : ℝ≥0) : ℝ) ≤
      ‖c‖ * (((range n).sup fun j ↦ ‖f j‖₊ : ℝ≥0) : ℝ) := by
  have h1 : ((range n).sup fun j ↦ ‖f j * c‖₊) ≤
      ‖c‖₊ * ((range n).sup fun j ↦ ‖f j‖₊) := by
    refine Finset.sup_le fun j hj ↦ ?_
    calc
      ‖f j * c‖₊ ≤ ‖f j‖₊ * ‖c‖₊ := nnNorm_mul_le (f j) c
      _ = ‖c‖₊ * ‖f j‖₊ := mul_comm _ _
      _ ≤ ‖c‖₊ * (range n).sup (fun k ↦ ‖f k‖₊) :=
        mul_le_mul_right (Finset.le_sup (f := fun k ↦ ‖f k‖₊) hj) ‖c‖₊
  exact_mod_cast h1

private lemma sup_Ico_mul_le {A : Type*} [NormedRing A] (n : ℕ) (f : ℕ → A) (c : A) :
    (((Ico 1 (n + 1)).sup fun j ↦ ‖c * f j‖₊ : ℝ≥0) : ℝ) ≤
      ‖c‖ * (((Ico 1 (n + 1)).sup fun j ↦ ‖f j‖₊ : ℝ≥0) : ℝ) := by
  have h1 : ((Ico 1 (n + 1)).sup fun j ↦ ‖c * f j‖₊) ≤
      ‖c‖₊ * ((Ico 1 (n + 1)).sup fun j ↦ ‖f j‖₊) := by
    refine Finset.sup_le fun j hj ↦ ?_
    calc
      ‖c * f j‖₊ ≤ ‖c‖₊ * ‖f j‖₊ := nnNorm_mul_le c (f j)
      _ ≤ ‖c‖₊ * (Ico 1 (n + 1)).sup (fun k ↦ ‖f k‖₊) :=
        mul_le_mul_right (Finset.le_sup (f := fun k ↦ ‖f k‖₊) hj) ‖c‖₊
  exact_mod_cast h1

private lemma sup_Ico_le_mul {A : Type*} [NormedRing A] (n : ℕ) (f : ℕ → A) (c : A) :
    (((Ico 1 (n + 1)).sup fun j ↦ ‖f j * c‖₊ : ℝ≥0) : ℝ) ≤
      ‖c‖ * (((Ico 1 (n + 1)).sup fun j ↦ ‖f j‖₊ : ℝ≥0) : ℝ) := by
  have h1 : ((Ico 1 (n + 1)).sup fun j ↦ ‖f j * c‖₊) ≤
      ‖c‖₊ * ((Ico 1 (n + 1)).sup fun j ↦ ‖f j‖₊) := by
    refine Finset.sup_le fun j hj ↦ ?_
    calc
      ‖f j * c‖₊ ≤ ‖f j‖₊ * ‖c‖₊ := nnNorm_mul_le (f j) c
      _ = ‖c‖₊ * ‖f j‖₊ := mul_comm _ _
      _ ≤ ‖c‖₊ * (Ico 1 (n + 1)).sup (fun k ↦ ‖f k‖₊) :=
        mul_le_mul_right (Finset.le_sup (f := fun k ↦ ‖f k‖₊) hj) ‖c‖₊
  exact_mod_cast h1

end Auxiliary

section LeftCoeffCauchy

variable {A : Type*} [NormedRing A]

/-- **Noncommutative Cauchy upper bound (monic left-coefficient case, Theorem 2.1).**
Let `A` be a unital normed ring (in particular, a unital Banach algebra) and let
`p(z) = a₀ + a₁ z + ⋯ + a_{n-1} z^{n-1} + z^n`. If `u ∈ A` satisfies `p(u) = 0` and
`‖u ^ n‖ = ‖u‖ ^ n`, then `‖u‖ < 1 + max_{0 ≤ j ≤ n-1} ‖a_j‖`. -/
theorem norm_lt_one_add_sup_of_monic_left {n : ℕ} (a : ℕ → A) {u : A}
    (hroot : (∑ j ∈ range n, a j * u ^ j) + u ^ n = 0) (hpow : ‖u ^ n‖ = ‖u‖ ^ n) :
    ‖u‖ < 1 + (((range n).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ) := by
  set M_nn : ℝ≥0 := (range n).sup fun j ↦ ‖a j‖₊
  set M : ℝ := (M_nn : ℝ)
  have hM0 : 0 ≤ M := NNReal.coe_nonneg M_nn
  by_contra! hge
  have hu1 : 1 ≤ ‖u‖ := le_trans (le_add_of_nonneg_right hM0) hge
  rcases eq_or_lt_of_le hu1 with hu_eq | hu_gt
  · have hM_zero : M = 0 := by linarith
    have hun_norm : ‖u ^ n‖ = 1 := by rw [hpow, ← hu_eq, one_pow]
    have ha_zero : ∀ j ∈ range n, a j = 0 := by
      intro j hj
      have hle : (‖a j‖₊ : ℝ) ≤ M := NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k ↦ ‖a k‖₊) hj)
      rw [hM_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hsum_zero : ∑ j ∈ range n, a j * u ^ j = 0 :=
      sum_eq_zero fun j hj ↦ by rw [ha_zero j hj, zero_mul]
    rw [hsum_zero, zero_add] at hroot
    rw [hroot, norm_zero] at hun_norm
    exact one_ne_zero hun_norm.symm
  · have hun_eq : u ^ n = -∑ j ∈ range n, a j * u ^ j := eq_neg_of_add_eq_zero_right hroot
    have hnorm_sum : ‖u‖ ^ n ≤ M * ∑ j ∈ range n, ‖u‖ ^ j := by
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
        _ ≤ ∑ j ∈ range n, M * ‖u‖ ^ j := by
          refine sum_le_sum fun j hj ↦ ?_
          have hle : ‖a j‖ ≤ M := NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k ↦ ‖a k‖₊) hj)
          exact mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg u) j)
        _ = M * ∑ j ∈ range n, ‖u‖ ^ j := (mul_sum _ _ _).symm
    have hmul : ‖u‖ ^ n * (‖u‖ - 1) ≤ M * (‖u‖ ^ n - 1) := by
      calc
        ‖u‖ ^ n * (‖u‖ - 1) ≤ (M * ∑ j ∈ range n, ‖u‖ ^ j) * (‖u‖ - 1) :=
          mul_le_mul_of_nonneg_right hnorm_sum (sub_nonneg.mpr hu_gt.le)
        _ = M * ((∑ j ∈ range n, ‖u‖ ^ j) * (‖u‖ - 1)) := mul_assoc _ _ _
        _ = M * (‖u‖ ^ n - 1) := by rw [sum_geom_mul_sub_one hu_gt.ne' n]
    have hun_pos : 0 < ‖u‖ ^ n := pow_pos (zero_lt_one.trans hu_gt) n
    have hM_pos : 0 < M := by
      rcases eq_or_lt_of_le hM0 with h0 | hpos
      · rw [← h0, zero_mul] at hmul
        have : 0 < ‖u‖ ^ n * (‖u‖ - 1) := mul_pos hun_pos (sub_pos.mpr hu_gt)
        linarith
      · exact hpos
    have hlt_M : M * (‖u‖ ^ n - 1) < M * ‖u‖ ^ n :=
      mul_lt_mul_of_pos_left (by linarith) hM_pos
    have hdiv : ‖u‖ ^ n * (‖u‖ - 1) < ‖u‖ ^ n * M := by
      linarith [hmul, hlt_M]
    have hlt_u : ‖u‖ - 1 < M := lt_of_mul_lt_mul_left hdiv hun_pos.le
    linarith

/-- **Noncommutative Cauchy upper bound (invertible leading coefficient, Corollary 2.2).**
Let `A` be a unital normed ring and `p(z) = a₀ + a₁ z + ⋯ + a_n z^n` with `a_n` invertible
(`an : Aˣ`). If `u ∈ A` satisfies `p(u) = 0` and `‖u ^ n‖ = ‖u‖ ^ n`, then
`‖u‖ < 1 + max_{0 ≤ j ≤ n-1} ‖a_n⁻¹ * a_j‖ ≤ 1 + ‖a_n⁻¹‖ * max_{0 ≤ j ≤ n-1} ‖a_j‖`. -/
theorem norm_lt_one_add_sup_mul_inv_of_left {n : ℕ} (a : ℕ → A) (an : Aˣ)
    (han : a n = an) {u : A}
    (hroot : ∑ j ∈ range (n + 1), a j * u ^ j = 0) (hpow : ‖u ^ n‖ = ‖u‖ ^ n) :
    ‖u‖ < 1 + (((range n).sup fun j ↦ ‖((an⁻¹ : Aˣ) : A) * a j‖₊ : ℝ≥0) : ℝ) ∧
      1 + (((range n).sup fun j ↦ ‖((an⁻¹ : Aˣ) : A) * a j‖₊ : ℝ≥0) : ℝ) ≤
        1 + ‖((an⁻¹ : Aˣ) : A)‖ * (((range n).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ) := by
  have hmonic : (∑ j ∈ range n, (((an⁻¹ : Aˣ) : A) * a j) * u ^ j) + u ^ n = 0 := by
    rw [sum_range_succ, han] at hroot
    have hmul := congrArg (fun x ↦ ((an⁻¹ : Aˣ) : A) * x) hroot
    simp only [mul_zero, mul_add, mul_sum] at hmul
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hmul
    convert hmul using 2
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc]
  refine ⟨norm_lt_one_add_sup_of_monic_left (fun j ↦ ((an⁻¹ : Aˣ) : A) * a j) hmonic hpow, ?_⟩
  exact add_le_add_right (sup_range_mul_le n a ((an⁻¹ : Aˣ) : A)) 1

/-- **Noncommutative Cauchy lower bound (left-coefficient case, Theorem 2.3).**
Let `A` be a nontrivial unital normed ring and `p(z) = a₀ + a₁ z + ⋯ + a_n z^n` with `a₀`
invertible (`a0 : Aˣ`, generalizing the source statement by omitting unused invertibility of `a_n`).
If `u : Aˣ` is an invertible root `p(u) = 0` satisfying `‖(u⁻¹ : A) ^ n‖ = ‖(u⁻¹ : A)‖ ^ n`, then
`1 / ‖(u⁻¹ : A)‖ > 1 / (1 + max_{1 ≤ j ≤ n} ‖a₀⁻¹ * a_j‖)`
and
`1 / (1 + max_{1 ≤ j ≤ n} ‖a₀⁻¹ * a_j‖) ≥ 1 / (1 + ‖a₀⁻¹‖ * max_{1 ≤ j ≤ n} ‖a_j‖)`. -/
theorem cauchy_lower_bound_of_left [Nontrivial A] {n : ℕ} (a : ℕ → A)
    (a0 : Aˣ) (ha0 : a 0 = a0)
    (u : Aˣ) (hroot : ∑ j ∈ range (n + 1), a j * (u : A) ^ j = 0)
    (hpow : ‖((u⁻¹ : Aˣ) : A) ^ n‖ = ‖((u⁻¹ : Aˣ) : A)‖ ^ n) :
    1 / (1 + (((Ico 1 (n + 1)).sup fun j ↦ ‖((a0⁻¹ : Aˣ) : A) * a j‖₊ : ℝ≥0) : ℝ)) <
        1 / ‖((u⁻¹ : Aˣ) : A)‖ ∧
      1 / (1 + ‖((a0⁻¹ : Aˣ) : A)‖ * (((Ico 1 (n + 1)).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ)) ≤
        1 / (1 + (((Ico 1 (n + 1)).sup fun j ↦ ‖((a0⁻¹ : Aˣ) : A) * a j‖₊ : ℝ≥0) : ℝ)) := by
  have huinv_ne : ((u⁻¹ : Aˣ) : A) ≠ 0 := Units.ne_zero u⁻¹
  have hrev_root :
      ∑ j ∈ range (n + 1), a (n - j) * ((u⁻¹ : Aˣ) : A) ^ j = 0 := by
    have hmul := congrArg (fun x ↦ x * ((u⁻¹ : Aˣ) : A) ^ n) hroot
    simp only [zero_mul, sum_mul] at hmul
    have hsim : ∑ j ∈ range (n + 1), a j * (u : A) ^ j * ((u⁻¹ : Aˣ) : A) ^ n =
        ∑ j ∈ range (n + 1), a j * ((u⁻¹ : Aˣ) : A) ^ (n - j) := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [mul_assoc, pow_mul_pow_inv_eq u hjn]
    rw [hsim, ← sum_range_reflect (fun j ↦ a j * ((u⁻¹ : Aˣ) : A) ^ (n - j)) (n + 1)] at hmul
    convert hmul using 2 with j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show n + 1 - 1 - j = n - j from by omega, Nat.sub_sub_self hjn]
  have ha0' : a (n - n) = a0 := by simpa using ha0
  obtain ⟨hlt, _⟩ :=
    norm_lt_one_add_sup_mul_inv_of_left (fun j ↦ a (n - j)) a0 ha0' hrev_root hpow
  have hsup_eq : (((range n).sup fun j ↦ ‖((a0⁻¹ : Aˣ) : A) * a (n - j)‖₊ : ℝ≥0) : ℝ) =
      (((Ico 1 (n + 1)).sup fun j ↦ ‖((a0⁻¹ : Aˣ) : A) * a j‖₊ : ℝ≥0) : ℝ) := by
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun j hj ↦ ?_
      have hj_lt : j < n := mem_range.mp hj
      exact Finset.le_sup (f := fun k ↦ ‖((a0⁻¹ : Aˣ) : A) * a k‖₊)
        (mem_Ico.mpr ⟨by omega, by omega⟩)
    · refine Finset.sup_le fun k hk ↦ ?_
      obtain ⟨hk1, hkn⟩ := mem_Ico.mp hk
      have hmem : n - k ∈ range n := mem_range.mpr (by omega)
      have hkn_sub : n - (n - k) = k := by omega
      simpa [hkn_sub] using
        Finset.le_sup (f := fun j ↦ ‖((a0⁻¹ : Aˣ) : A) * a (n - j)‖₊) hmem
  rw [hsup_eq] at hlt
  have hpos_uinv : 0 < ‖((u⁻¹ : Aˣ) : A)‖ := norm_pos_iff.mpr huinv_ne
  have hbound :
      1 / (1 + (((Ico 1 (n + 1)).sup fun j ↦ ‖((a0⁻¹ : Aˣ) : A) * a j‖₊ : ℝ≥0) : ℝ)) <
        1 / ‖((u⁻¹ : Aˣ) : A)‖ :=
    one_div_lt_one_div_of_lt hpos_uinv hlt
  have hle_sup :
      (((Ico 1 (n + 1)).sup fun j ↦ ‖((a0⁻¹ : Aˣ) : A) * a j‖₊ : ℝ≥0) : ℝ) ≤
        ‖((a0⁻¹ : Aˣ) : A)‖ * (((Ico 1 (n + 1)).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ) :=
    sup_Ico_mul_le n a ((a0⁻¹ : Aˣ) : A)
  have hcomp :
      1 / (1 + ‖((a0⁻¹ : Aˣ) : A)‖ * (((Ico 1 (n + 1)).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ)) ≤
        1 / (1 + (((Ico 1 (n + 1)).sup fun j ↦ ‖((a0⁻¹ : Aˣ) : A) * a j‖₊ : ℝ≥0) : ℝ)) :=
    one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg zero_lt_one (NNReal.coe_nonneg _))
      (add_le_add_right hle_sup 1)
  exact ⟨hbound, hcomp⟩

end LeftCoeffCauchy

section RightCoeffCauchy

variable {A : Type*} [NormedRing A]

/-- **Noncommutative Cauchy upper bound (right-coefficient monic case).**
Let `A` be a unital normed ring and `p(z) = a₀ + z a₁ + ⋯ + z^{n-1} a_{n-1} + z^n`. If `u ∈ A`
satisfies `p(u) = 0` and `‖u ^ n‖ = ‖u‖ ^ n`, then `‖u‖ < 1 + max_{0 ≤ j ≤ n-1} ‖a_j‖`. -/
theorem norm_lt_one_add_sup_of_monic_right {n : ℕ} (a : ℕ → A) {u : A}
    (hroot : (∑ j ∈ range n, u ^ j * a j) + u ^ n = 0) (hpow : ‖u ^ n‖ = ‖u‖ ^ n) :
    ‖u‖ < 1 + (((range n).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ) := by
  have hroot_op :
      (∑ j ∈ range n, MulOpposite.op (a j) * (MulOpposite.op u) ^ j) +
        (MulOpposite.op u) ^ n = 0 := by
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_zero, MulOpposite.unop_add, MulOpposite.unop_pow, MulOpposite.unop_op]
    have hsum_unop :
        MulOpposite.unop (∑ j ∈ range n, MulOpposite.op (a j) * (MulOpposite.op u) ^ j) =
          ∑ j ∈ range n, u ^ j * a j := by
      have hop : ∀ m : ℕ, ∑ j ∈ range m, MulOpposite.op (a j) * (MulOpposite.op u) ^ j =
          MulOpposite.op (∑ j ∈ range m, u ^ j * a j) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [sum_range_succ, sum_range_succ, ih, MulOpposite.op_add, ← MulOpposite.op_pow,
            ← MulOpposite.op_mul]
      rw [hop n, MulOpposite.unop_op]
    rw [hsum_unop]
    exact hroot
  have hpow_op : ‖(MulOpposite.op u) ^ n‖ = ‖MulOpposite.op u‖ ^ n := by
    change ‖MulOpposite.op (u ^ n)‖ = ‖MulOpposite.op u‖ ^ n
    rw [MulOpposite.norm_op, MulOpposite.norm_op]
    exact hpow
  have hres := norm_lt_one_add_sup_of_monic_left (fun j ↦ MulOpposite.op (a j)) hroot_op hpow_op
  change ‖u‖ < 1 + (((range n).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ)
  simpa only [MulOpposite.norm_op, MulOpposite.nnNorm_op] using hres

/-- **Noncommutative Cauchy upper bound (right-coefficient case, Theorem 2.5).**
Let `A` be a unital normed ring and `p(z) = a₀ + z a₁ + ⋯ + z^n a_n` with `a_n` invertible
(`an : Aˣ`). If `u ∈ A` satisfies `p(u) = 0` and `‖u ^ n‖ = ‖u‖ ^ n`, then
`‖u‖ < 1 + max_{0 ≤ j ≤ n-1} ‖a_j * a_n⁻¹‖ ≤ 1 + ‖a_n⁻¹‖ * max_{0 ≤ j ≤ n-1} ‖a_j‖`. -/
theorem norm_lt_one_add_sup_mul_inv_of_right {n : ℕ} (a : ℕ → A) (an : Aˣ)
    (han : a n = an) {u : A}
    (hroot : ∑ j ∈ range (n + 1), u ^ j * a j = 0) (hpow : ‖u ^ n‖ = ‖u‖ ^ n) :
    ‖u‖ < 1 + (((range n).sup fun j ↦ ‖a j * ((an⁻¹ : Aˣ) : A)‖₊ : ℝ≥0) : ℝ) ∧
      1 + (((range n).sup fun j ↦ ‖a j * ((an⁻¹ : Aˣ) : A)‖₊ : ℝ≥0) : ℝ) ≤
        1 + ‖((an⁻¹ : Aˣ) : A)‖ * (((range n).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ) := by
  have hmonic : (∑ j ∈ range n, u ^ j * (a j * ((an⁻¹ : Aˣ) : A))) + u ^ n = 0 := by
    rw [sum_range_succ, han] at hroot
    have hmul := congrArg (fun x ↦ x * ((an⁻¹ : Aˣ) : A)) hroot
    simp only [zero_mul, add_mul, sum_mul] at hmul
    rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hmul
    convert hmul using 2
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc]
  refine ⟨norm_lt_one_add_sup_of_monic_right (fun j ↦ a j * ((an⁻¹ : Aˣ) : A)) hmonic hpow, ?_⟩
  exact add_le_add_right (sup_range_le_mul n a ((an⁻¹ : Aˣ) : A)) 1

/-- **Noncommutative Cauchy lower bound (right-coefficient case, Theorem 2.6).**
Let `A` be a nontrivial unital normed ring and `p(z) = a₀ + z a₁ + ⋯ + z^n a_n` with `a₀`
invertible (`a0 : Aˣ`, generalizing the source statement by omitting unused invertibility of `a_n`).
If `u : Aˣ` is an invertible root `p(u) = 0` satisfying `‖(u⁻¹ : A) ^ n‖ = ‖(u⁻¹ : A)‖ ^ n`, then
`1 / ‖(u⁻¹ : A)‖ > 1 / (1 + max_{1 ≤ j ≤ n} ‖a_j * a₀⁻¹‖)`
and
`1 / (1 + max_{1 ≤ j ≤ n} ‖a_j * a₀⁻¹‖) ≥ 1 / (1 + ‖a₀⁻¹‖ * max_{1 ≤ j ≤ n} ‖a_j‖)`. -/
theorem cauchy_lower_bound_of_right [Nontrivial A] {n : ℕ} (a : ℕ → A)
    (a0 : Aˣ) (ha0 : a 0 = a0)
    (u : Aˣ) (hroot : ∑ j ∈ range (n + 1), (u : A) ^ j * a j = 0)
    (hpow : ‖((u⁻¹ : Aˣ) : A) ^ n‖ = ‖((u⁻¹ : Aˣ) : A)‖ ^ n) :
    1 / (1 + (((Ico 1 (n + 1)).sup fun j ↦ ‖a j * ((a0⁻¹ : Aˣ) : A)‖₊ : ℝ≥0) : ℝ)) <
        1 / ‖((u⁻¹ : Aˣ) : A)‖ ∧
      1 / (1 + ‖((a0⁻¹ : Aˣ) : A)‖ * (((Ico 1 (n + 1)).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ)) ≤
        1 / (1 + (((Ico 1 (n + 1)).sup fun j ↦ ‖a j * ((a0⁻¹ : Aˣ) : A)‖₊ : ℝ≥0) : ℝ)) := by
  have huinv_ne : ((u⁻¹ : Aˣ) : A) ≠ 0 := Units.ne_zero u⁻¹
  have hrev_root :
      ∑ j ∈ range (n + 1), ((u⁻¹ : Aˣ) : A) ^ j * a (n - j) = 0 := by
    have hmul := congrArg (fun x ↦ ((u⁻¹ : Aˣ) : A) ^ n * x) hroot
    simp only [mul_zero, mul_sum] at hmul
    have hsim : ∑ j ∈ range (n + 1), ((u⁻¹ : Aˣ) : A) ^ n * ((u : A) ^ j * a j) =
        ∑ j ∈ range (n + 1), ((u⁻¹ : Aˣ) : A) ^ (n - j) * a j := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [← mul_assoc, pow_inv_mul_pow_eq u hjn]
    rw [hsim, ← sum_range_reflect (fun j ↦ ((u⁻¹ : Aˣ) : A) ^ (n - j) * a j) (n + 1)] at hmul
    convert hmul using 2 with j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show n + 1 - 1 - j = n - j from by omega, Nat.sub_sub_self hjn]
  have ha0' : a (n - n) = a0 := by simpa using ha0
  obtain ⟨hlt, _⟩ :=
    norm_lt_one_add_sup_mul_inv_of_right (fun j ↦ a (n - j)) a0 ha0' hrev_root hpow
  have hsup_eq : (((range n).sup fun j ↦ ‖a (n - j) * ((a0⁻¹ : Aˣ) : A)‖₊ : ℝ≥0) : ℝ) =
      (((Ico 1 (n + 1)).sup fun j ↦ ‖a j * ((a0⁻¹ : Aˣ) : A)‖₊ : ℝ≥0) : ℝ) := by
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun j hj ↦ ?_
      have hj_lt : j < n := mem_range.mp hj
      exact Finset.le_sup (f := fun k ↦ ‖a k * ((a0⁻¹ : Aˣ) : A)‖₊)
        (mem_Ico.mpr ⟨by omega, by omega⟩)
    · refine Finset.sup_le fun k hk ↦ ?_
      obtain ⟨hk1, hkn⟩ := mem_Ico.mp hk
      have hmem : n - k ∈ range n := mem_range.mpr (by omega)
      have hkn_sub : n - (n - k) = k := by omega
      simpa [hkn_sub] using
        Finset.le_sup (f := fun j ↦ ‖a (n - j) * ((a0⁻¹ : Aˣ) : A)‖₊) hmem
  rw [hsup_eq] at hlt
  have hpos_uinv : 0 < ‖((u⁻¹ : Aˣ) : A)‖ := norm_pos_iff.mpr huinv_ne
  have hbound :
      1 / (1 + (((Ico 1 (n + 1)).sup fun j ↦ ‖a j * ((a0⁻¹ : Aˣ) : A)‖₊ : ℝ≥0) : ℝ)) <
        1 / ‖((u⁻¹ : Aˣ) : A)‖ :=
    one_div_lt_one_div_of_lt hpos_uinv hlt
  have hle_sup :
      (((Ico 1 (n + 1)).sup fun j ↦ ‖a j * ((a0⁻¹ : Aˣ) : A)‖₊ : ℝ≥0) : ℝ) ≤
        ‖((a0⁻¹ : Aˣ) : A)‖ * (((Ico 1 (n + 1)).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ) :=
    sup_Ico_le_mul n a ((a0⁻¹ : Aˣ) : A)
  have hcomp :
      1 / (1 + ‖((a0⁻¹ : Aˣ) : A)‖ * (((Ico 1 (n + 1)).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ)) ≤
        1 / (1 + (((Ico 1 (n + 1)).sup fun j ↦ ‖a j * ((a0⁻¹ : Aˣ) : A)‖₊ : ℝ≥0) : ℝ)) :=
    one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg zero_lt_one (NNReal.coe_nonneg _))
      (add_le_add_right hle_sup 1)
  exact ⟨hbound, hcomp⟩

end RightCoeffCauchy

end NormedRing

namespace CStarAlgebra

section CStarCauchy

variable {A : Type*} [CStarAlgebra A]

private lemma norm_lt_one_add_sup_of_subsingleton {A : Type*} [NormedRing A] [Subsingleton A]
    (u : A) (r : ℝ≥0) : ‖u‖ < 1 + (r : ℝ) := by
  have hu0 : u = 0 := Subsingleton.elim u 0
  rw [hu0, norm_zero]
  exact add_pos_of_pos_of_nonneg zero_lt_one (NNReal.coe_nonneg r)

/-- **C*-algebra left-coefficient Cauchy upper bound (normal case, Corollary 2.4).**
If `A` is a unital C*-algebra, `p(z) = a₀ + a₁ z + ⋯ + a_n z^n` with `a_n` invertible (`an : Aˣ`),
and `u ∈ A` is normal with `p(u) = 0`, then
`‖u‖ < 1 + max_{0 ≤ j ≤ n-1} ‖a_n⁻¹ * a_j‖`. -/
theorem norm_lt_one_add_sup_mul_inv_of_isStarNormal_left {n : ℕ} (a : ℕ → A)
    (an : Aˣ) (han : a n = an) {u : A} (hu : IsStarNormal u)
    (hroot : ∑ j ∈ range (n + 1), a j * u ^ j = 0) :
    ‖u‖ < 1 + (((range n).sup fun j ↦ ‖((an⁻¹ : Aˣ) : A) * a j‖₊ : ℝ≥0) : ℝ) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact norm_lt_one_add_sup_of_subsingleton u _
  · rcases eq_or_ne n 0 with rfl | hn
    · exact (NormedRing.norm_lt_one_add_sup_mul_inv_of_left a an han hroot (by simp)).1
    · exact (NormedRing.norm_lt_one_add_sup_mul_inv_of_left a an han hroot
        (CFC.norm_pow ℂ u n hn hu)).1

/-- **C*-algebra left-coefficient Cauchy upper bound (self-adjoint case, Corollary 2.4).** -/
theorem norm_lt_one_add_sup_mul_inv_of_isSelfAdjoint_left {n : ℕ} (a : ℕ → A)
    (an : Aˣ) (han : a n = an) {u : A} (hu : IsSelfAdjoint u)
    (hroot : ∑ j ∈ range (n + 1), a j * u ^ j = 0) :
    ‖u‖ < 1 + (((range n).sup fun j ↦ ‖((an⁻¹ : Aˣ) : A) * a j‖₊ : ℝ≥0) : ℝ) :=
  norm_lt_one_add_sup_mul_inv_of_isStarNormal_left a an han hu.isStarNormal hroot

/-- **C*-algebra right-coefficient Cauchy upper bound (Corollary 2.7, normal case).**
If `A` is a unital C*-algebra, `p(z) = a₀ + z a₁ + ⋯ + z^n a_n` (uniformly right-coefficient
evaluation `∑ j, u ^ j * a_j = 0`) with `a_n` invertible (`an : Aˣ`), and `u ∈ A` is normal with
`p(u) = 0`, then
`‖u‖ < 1 + max_{0 ≤ j ≤ n-1} ‖a_j * a_n⁻¹‖ ≤ 1 + ‖a_n⁻¹‖ * max_{0 ≤ j ≤ n-1} ‖a_j‖`.

This uses uniform right-coefficient evaluation in place of the mixed left/right term `a₁ z`
printed in Corollary 2.7 of `CAUCHY.tex`, which fails for `n = 2` in `M₂(ℂ)`. -/
theorem norm_lt_one_add_sup_mul_inv_of_isStarNormal_right {n : ℕ} (a : ℕ → A)
    (an : Aˣ) (han : a n = an) {u : A} (hu : IsStarNormal u)
    (hroot : ∑ j ∈ range (n + 1), u ^ j * a j = 0) :
    ‖u‖ < 1 + (((range n).sup fun j ↦ ‖a j * ((an⁻¹ : Aˣ) : A)‖₊ : ℝ≥0) : ℝ) ∧
      1 + (((range n).sup fun j ↦ ‖a j * ((an⁻¹ : Aˣ) : A)‖₊ : ℝ≥0) : ℝ) ≤
        1 + ‖((an⁻¹ : Aˣ) : A)‖ * (((range n).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · refine ⟨norm_lt_one_add_sup_of_subsingleton u _, ?_⟩
    exact add_le_add_right (NormedRing.sup_range_le_mul n a ((an⁻¹ : Aˣ) : A)) 1
  · rcases eq_or_ne n 0 with rfl | hn
    · exact NormedRing.norm_lt_one_add_sup_mul_inv_of_right a an han hroot (by simp)
    · exact NormedRing.norm_lt_one_add_sup_mul_inv_of_right a an han hroot
        (CFC.norm_pow ℂ u n hn hu)

/-- **C*-algebra right-coefficient Cauchy upper bound (Corollary 2.7, self-adjoint case).** -/
theorem norm_lt_one_add_sup_mul_inv_of_isSelfAdjoint_right {n : ℕ} (a : ℕ → A)
    (an : Aˣ) (han : a n = an) {u : A} (hu : IsSelfAdjoint u)
    (hroot : ∑ j ∈ range (n + 1), u ^ j * a j = 0) :
    ‖u‖ < 1 + (((range n).sup fun j ↦ ‖a j * ((an⁻¹ : Aˣ) : A)‖₊ : ℝ≥0) : ℝ) ∧
      1 + (((range n).sup fun j ↦ ‖a j * ((an⁻¹ : Aˣ) : A)‖₊ : ℝ≥0) : ℝ) ≤
        1 + ‖((an⁻¹ : Aˣ) : A)‖ * (((range n).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ) :=
  norm_lt_one_add_sup_mul_inv_of_isStarNormal_right a an han hu.isStarNormal hroot

end CStarCauchy

end CStarAlgebra

end Papers.arxiv_2606_19355
