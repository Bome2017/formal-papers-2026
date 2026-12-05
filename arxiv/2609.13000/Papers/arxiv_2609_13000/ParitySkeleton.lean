module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ye Liang, "Parity-Skeleton First-Passage Dynamics and Optimal Intervention in Two-Sided Discrete
Monitoring Systems", arXiv:2609.13000v1, https://arxiv.org/abs/2609.13000v1.
Original paper copyright (c) 2026 Ye Liang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Statistics.Survival.DiscreteAging
public import Papers.arxiv_2609_13000.ParitySkeletonBase

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity-Skeleton Likelihood Ratios, Kijima Verification, IFR/NBU, and Resolvent Moments

This module formalizes the algebraic adjacent-row likelihood-ratio identities (`app:lr`, `eq:lr`),
order-`2` total nonnegativity (`Matrix.IsTotallyNonnegOfOrder 2`) and Kijima uniform monotonicity
(`prop:kijima`), the discrete IFR, log-concavity, and NBU properties of the parity-corrected
lifetime `T_k` (`prop:IFR`, `cor:main`), and the subcriticality and exact resolvent formulas for
the mean, second moment, and variance of `T_k` (Section 3.2, `eq:haz_mean`).

## Main declarations

* **Adjacent-row LR ratios, order-`2` total nonnegativity, Kijima uniform monotonicity, IFR, and NBU
  (`app:lr`, `eq:lr`, `prop:kijima`, `prop:IFR`, `cor:main`)**:
  - `evenSkeletonMatrix_lr_boundary`, `evenSkeletonMatrix_lr_interior`,
    `oddSkeletonMatrix_lr_boundary`, `oddSkeletonMatrix_lr_interior`.
  - `evenSkeletonMatrix_lr_div_lt`, `evenSkeletonMatrix_lr_div_le`,
    `oddSkeletonMatrix_lr_div_lt`, `oddSkeletonMatrix_lr_div_le`.
  - `evenSkeletonMatrix_isTotallyNonnegOfOrder_two`,
    `oddSkeletonMatrix_isTotallyNonnegOfOrder_two`,
    `evenSkeletonMatrix_isUniformlyMonotone`, `oddSkeletonMatrix_isUniformlyMonotone`.
  - `logConcave_paritySurv`, `isDiscreteIFR_paritySurv`, `monotoneOn_hazard_paritySurv`,
    `antitoneOn_survRatio_paritySurv`, `isDiscreteNBU_paritySurv`, `paritySurv_add_div_le`.
* **Subcriticality and resolvent mean, second-moment, and variance formulas (`eq:haz_mean`)**:
  - `perronRoot_evenSkeletonSubmatrix_lt_one`, `perronRoot_oddSkeletonSubmatrix_lt_one`.
  - `hasSum_paritySurv_even`, `tsum_paritySurv_even_eq_inv_mulVec_one`,
    `toReal_lintegral_parityCorrectedTime_even`.
  - `hasSum_paritySurv_odd`, `tsum_paritySurv_odd_eq_one_add_inv_mulVec_one`,
    `toReal_lintegral_parityCorrectedTime_odd`.
  - `hasSum_two_mul_add_one_mul_paritySurv_even`, `toReal_lintegral_parityCorrectedTime_sq_even`,
    `parityCorrectedTime_variance_even`.
  - `hasSum_two_mul_add_one_mul_paritySurv_odd`, `toReal_lintegral_parityCorrectedTime_sq_odd`,
    `parityCorrectedTime_variance_odd`.

## Source correspondence

`arxiv.tex` (`arXiv:2609.13000`):
* Section 2.2 (lines 341–429, eq. `\label{eq:lr}`, `\label{prop:kijima}`, `\label{prop:IFR}`,
  `\label{cor:main}`): `evenSkeletonMatrix_lr_div_lt`, `evenSkeletonMatrix_lr_div_le`,
  `oddSkeletonMatrix_lr_div_lt`, `oddSkeletonMatrix_lr_div_le`,
  `evenSkeletonMatrix_isTotallyNonnegOfOrder_two`, `oddSkeletonMatrix_isTotallyNonnegOfOrder_two`,
  `evenSkeletonMatrix_isUniformlyMonotone`, `oddSkeletonMatrix_isUniformlyMonotone`,
  `logConcave_paritySurv`, `isDiscreteIFR_paritySurv`, `monotoneOn_hazard_paritySurv`,
  `antitoneOn_survRatio_paritySurv`, `isDiscreteNBU_paritySurv`, `paritySurv_add_div_le`.
* Section 3.2 (lines 521–594, eq. `\label{eq:haz_mean}`):
  `perronRoot_evenSkeletonSubmatrix_lt_one`, `perronRoot_oddSkeletonSubmatrix_lt_one`,
  `hasSum_paritySurv_even`, `tsum_paritySurv_even_eq_inv_mulVec_one`,
  `toReal_lintegral_parityCorrectedTime_even`, `hasSum_paritySurv_odd`,
  `tsum_paritySurv_odd_eq_one_add_inv_mulVec_one`, `toReal_lintegral_parityCorrectedTime_odd`,
  `hasSum_two_mul_add_one_mul_paritySurv_even`, `toReal_lintegral_parityCorrectedTime_sq_even`,
  `parityCorrectedTime_variance_even`, `hasSum_two_mul_add_one_mul_paritySurv_odd`,
  `toReal_lintegral_parityCorrectedTime_sq_odd`, `parityCorrectedTime_variance_odd`.
* Appendix A (lines 1762–1788, `\label{app:lr}`): `evenSkeletonMatrix_lr_boundary`,
  `evenSkeletonMatrix_lr_interior`, `oddSkeletonMatrix_lr_boundary`,
  `oddSkeletonMatrix_lr_interior`.
-/

@[expose] public section

namespace Papers.arxiv_2609_13000

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix Topology

/-! ### 1. LR identities, `TP₂`, Kijima uniform monotonicity, IFR, and NBU -/

section KijimaAndIFR

private lemma weight_subdiag_factor (p : ℝ) (m : ℕ) :
    p ^ (m + 2) * (1 - p) ^ 2 + (1 - p) ^ (m + 2) * p ^ 2 =
      (p * (1 - p)) ^ 2 * (p ^ m + (1 - p) ^ m) := by ring

/-- **Appendix A even-boundary LR identity**: for `r ≥ 2`,
`P_even 1 1 * P_even 0 0 = 2 * (P_even 1 0 * P_even 0 1)`. -/
theorem evenSkeletonMatrix_lr_boundary (p : unitInterval) {r : ℕ} (hr : 2 ≤ r) :
    evenSkeletonMatrix p r ⟨1, by omega⟩ ⟨1, by omega⟩ *
        evenSkeletonMatrix p r ⟨0, by omega⟩ ⟨0, by omega⟩ =
      2 * (evenSkeletonMatrix p r ⟨1, by omega⟩ ⟨0, by omega⟩ *
        evenSkeletonMatrix p r ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  have hw_ne : evenWeight p 1 ≠ 0 := (evenWeight_pos p 1).ne'
  simp only [evenSkeletonMatrix_apply, show (1 : ℕ) ≠ r by omega, show (0 : ℕ) ≠ r by omega,
    ↓reduceIte, one_ne_zero, zero_ne_one, show (1 : ℕ) ≠ 1 + 1 by omega,
    show (0 : ℕ) ≠ 1 + 1 by omega]
  field_simp [hw_ne]
  ring

/-- **Appendix A even-interior LR identity**: for `1 ≤ i` and `i + 1 < r`,
`P_even (i + 1) (i + 1) * P_even i i = 4 * (P_even (i + 1) i * P_even i (i + 1))`. -/
theorem evenSkeletonMatrix_lr_interior (p : unitInterval) {r i : ℕ} (hi1 : 1 ≤ i)
    (hi : i + 1 < r) :
    evenSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i + 1, by omega⟩ *
        evenSkeletonMatrix p r ⟨i, by omega⟩ ⟨i, by omega⟩ =
      4 * (evenSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i, by omega⟩ *
        evenSkeletonMatrix p r ⟨i, by omega⟩ ⟨i + 1, by omega⟩) := by
  have hw1 : evenWeight p i ≠ 0 := (evenWeight_pos p i).ne'
  have hw2 : evenWeight p (i + 1) ≠ 0 := (evenWeight_pos p (i + 1)).ne'
  have h11 : evenSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i + 1, by omega⟩ =
      2 * (p : ℝ) * (1 - (p : ℝ)) := by
    simp only [evenSkeletonMatrix_apply, show i + 1 ≠ r by omega, show i + 1 ≠ 0 by omega,
      ↓reduceIte, show ¬ i + 1 = i + 1 + 1 by omega]
  have h00 : evenSkeletonMatrix p r ⟨i, by omega⟩ ⟨i, by omega⟩ =
      2 * (p : ℝ) * (1 - (p : ℝ)) := by
    simp only [evenSkeletonMatrix_apply, show i ≠ r by omega, show i ≠ 0 by omega,
      ↓reduceIte, show ¬ i = i + 1 by omega]
  have h10 : evenSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i, by omega⟩ =
      ((p : ℝ) ^ (2 * (i + 1)) * (1 - (p : ℝ)) ^ 2 +
        (1 - (p : ℝ)) ^ (2 * (i + 1)) * (p : ℝ) ^ 2) / evenWeight p (i + 1) := by
    simp only [evenSkeletonMatrix_apply, show i + 1 ≠ r by omega, show i + 1 ≠ 0 by omega,
      ↓reduceIte, show ¬ i = i + 1 + 1 by omega, show ¬ i = i + 1 by omega]
  have h01 : evenSkeletonMatrix p r ⟨i, by omega⟩ ⟨i + 1, by omega⟩ =
      evenWeight p (i + 1) / evenWeight p i := by
    simp only [evenSkeletonMatrix_apply, show i ≠ r by omega, show i ≠ 0 by omega, ↓reduceIte]
  rw [h11, h00, h10, h01]
  field_simp [hw1, hw2]
  rw [evenWeight_def, show 2 * (i + 1) = 2 * i + 2 by omega]
  linarith [weight_subdiag_factor (p : ℝ) (2 * i)]

/-- **Appendix A odd-boundary LR identity**: for `r ≥ 2`,
`P_odd 1 1 * P_odd 0 0 = 6 * (P_odd 1 0 * P_odd 0 1)`. -/
theorem oddSkeletonMatrix_lr_boundary (p : unitInterval) {r : ℕ} (hr : 2 ≤ r) :
    oddSkeletonMatrix p r ⟨1, by omega⟩ ⟨1, by omega⟩ *
        oddSkeletonMatrix p r ⟨0, by omega⟩ ⟨0, by omega⟩ =
      6 * (oddSkeletonMatrix p r ⟨1, by omega⟩ ⟨0, by omega⟩ *
        oddSkeletonMatrix p r ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  have hw_ne : oddWeight p 1 ≠ 0 := (oddWeight_pos p 1).ne'
  simp only [oddSkeletonMatrix_apply, show (1 : ℕ) ≠ r by omega, show (0 : ℕ) ≠ r by omega,
    ↓reduceIte, one_ne_zero, zero_ne_one, show (1 : ℕ) ≠ 1 + 1 by omega,
    show (0 : ℕ) ≠ 1 + 1 by omega]
  field_simp [hw_ne]
  ring

/-- **Appendix A odd-interior LR identity**: for `1 ≤ i` and `i + 1 < r`,
`P_odd (i + 1) (i + 1) * P_odd i i = 4 * (P_odd (i + 1) i * P_odd i (i + 1))`. -/
theorem oddSkeletonMatrix_lr_interior (p : unitInterval) {r i : ℕ} (hi1 : 1 ≤ i)
    (hi : i + 1 < r) :
    oddSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i + 1, by omega⟩ *
        oddSkeletonMatrix p r ⟨i, by omega⟩ ⟨i, by omega⟩ =
      4 * (oddSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i, by omega⟩ *
        oddSkeletonMatrix p r ⟨i, by omega⟩ ⟨i + 1, by omega⟩) := by
  have hw1 : oddWeight p i ≠ 0 := (oddWeight_pos p i).ne'
  have hw2 : oddWeight p (i + 1) ≠ 0 := (oddWeight_pos p (i + 1)).ne'
  have h11 : oddSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i + 1, by omega⟩ =
      2 * (p : ℝ) * (1 - (p : ℝ)) := by
    simp only [oddSkeletonMatrix_apply, show i + 1 ≠ r by omega, show i + 1 ≠ 0 by omega,
      ↓reduceIte, show ¬ i + 1 = i + 1 + 1 by omega]
  have h00 : oddSkeletonMatrix p r ⟨i, by omega⟩ ⟨i, by omega⟩ =
      2 * (p : ℝ) * (1 - (p : ℝ)) := by
    simp only [oddSkeletonMatrix_apply, show i ≠ r by omega, show i ≠ 0 by omega,
      ↓reduceIte, show ¬ i = i + 1 by omega]
  have h10 : oddSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i, by omega⟩ =
      ((p : ℝ) ^ (2 * (i + 1) + 1) * (1 - (p : ℝ)) ^ 2 +
        (1 - (p : ℝ)) ^ (2 * (i + 1) + 1) * (p : ℝ) ^ 2) / oddWeight p (i + 1) := by
    simp only [oddSkeletonMatrix_apply, show i + 1 ≠ r by omega, show i + 1 ≠ 0 by omega,
      ↓reduceIte, show ¬ i = i + 1 + 1 by omega, show ¬ i = i + 1 by omega]
  have h01 : oddSkeletonMatrix p r ⟨i, by omega⟩ ⟨i + 1, by omega⟩ =
      oddWeight p (i + 1) / oddWeight p i := by
    simp only [oddSkeletonMatrix_apply, show i ≠ r by omega, show i ≠ 0 by omega, ↓reduceIte]
  rw [h11, h00, h10, h01]
  field_simp [hw1, hw2]
  rw [oddWeight_def, show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega]
  linarith [weight_subdiag_factor (p : ℝ) (2 * i + 1)]

/-- `evenSkeletonMatrix p r` is totally nonnegative of order `2` (`Matrix.IsTotallyNonnegOfOrder 2`)
for all `p : unitInterval` and `r : ℕ`. -/
theorem evenSkeletonMatrix_isTotallyNonnegOfOrder_two (p : unitInterval) (r : ℕ) :
    (evenSkeletonMatrix p r).IsTotallyNonnegOfOrder 2 := by
  have hsto := evenSkeletonMatrix_mem_rowStochastic p r
  have hnn : ∀ i j, 0 ≤ evenSkeletonMatrix p r i j := fun _ _ ↦
    Matrix.nonneg_of_mem_rowStochastic hsto
  rw [Matrix.isTotallyNonnegOfOrder_two_of_tridiagonal hnn (evenSkeletonMatrix_tridiagonal p r)]
  intro i hi
  by_cases hir : i + 1 = r
  · have hzero : evenSkeletonMatrix p r ⟨i + 1, hi⟩ ⟨i, by omega⟩ = 0 := by
      rw [evenSkeletonMatrix_apply]; dsimp; rw [ite_eq_left hir, ite_eq_right (by omega)]
    rw [hzero, mul_zero]
    exact mul_nonneg (hnn _ _) (hnn _ _)
  · by_cases hi0 : i = 0
    · subst hi0
      have hid := evenSkeletonMatrix_lr_boundary p (r := r) (by omega)
      have hprod : 0 ≤ evenSkeletonMatrix p r ⟨1, hi⟩ ⟨0, by omega⟩ *
          evenSkeletonMatrix p r ⟨0, by omega⟩ ⟨1, hi⟩ := mul_nonneg (hnn _ _) (hnn _ _)
      linarith
    · have hid := evenSkeletonMatrix_lr_interior p (r := r) (i := i) (by omega) (by omega)
      have hprod : 0 ≤ evenSkeletonMatrix p r ⟨i + 1, hi⟩ ⟨i, by omega⟩ *
          evenSkeletonMatrix p r ⟨i, by omega⟩ ⟨i + 1, hi⟩ := mul_nonneg (hnn _ _) (hnn _ _)
      linarith

/-- `oddSkeletonMatrix p r` is totally nonnegative of order `2` (`Matrix.IsTotallyNonnegOfOrder 2`)
for all `p : unitInterval` and `r : ℕ`. -/
theorem oddSkeletonMatrix_isTotallyNonnegOfOrder_two (p : unitInterval) (r : ℕ) :
    (oddSkeletonMatrix p r).IsTotallyNonnegOfOrder 2 := by
  have hsto := oddSkeletonMatrix_mem_rowStochastic p r
  have hnn : ∀ i j, 0 ≤ oddSkeletonMatrix p r i j := fun _ _ ↦
    Matrix.nonneg_of_mem_rowStochastic hsto
  rw [Matrix.isTotallyNonnegOfOrder_two_of_tridiagonal hnn (oddSkeletonMatrix_tridiagonal p r)]
  intro i hi
  by_cases hir : i + 1 = r
  · have hzero : oddSkeletonMatrix p r ⟨i + 1, hi⟩ ⟨i, by omega⟩ = 0 := by
      rw [oddSkeletonMatrix_apply]; dsimp; rw [ite_eq_left hir, ite_eq_right (by omega)]
    rw [hzero, mul_zero]
    exact mul_nonneg (hnn _ _) (hnn _ _)
  · by_cases hi0 : i = 0
    · subst hi0
      have hid := oddSkeletonMatrix_lr_boundary p (r := r) (by omega)
      have hprod : 0 ≤ oddSkeletonMatrix p r ⟨1, hi⟩ ⟨0, by omega⟩ *
          oddSkeletonMatrix p r ⟨0, by omega⟩ ⟨1, hi⟩ := mul_nonneg (hnn _ _) (hnn _ _)
      linarith
    · have hid := oddSkeletonMatrix_lr_interior p (r := r) (i := i) (by omega) (by omega)
      have hprod : 0 ≤ oddSkeletonMatrix p r ⟨i + 1, hi⟩ ⟨i, by omega⟩ *
          oddSkeletonMatrix p r ⟨i, by omega⟩ ⟨i + 1, hi⟩ := mul_nonneg (hnn _ _) (hnn _ _)
      linarith

/-- **Strict likelihood-ratio quotient inequality (`arxiv.tex`, line 369) for
`evenSkeletonMatrix`**: for `0 < p < 1` and `i + 1 < r`,
`P_even (i + 1) i / P_even i i < P_even (i + 1) (i + 1) / P_even i (i + 1)`. -/
theorem evenSkeletonMatrix_lr_div_lt {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {r i : ℕ} (hi : i + 1 < r) :
    evenSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i, by omega⟩ /
        evenSkeletonMatrix p r ⟨i, by omega⟩ ⟨i, by omega⟩ <
      evenSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i + 1, by omega⟩ /
        evenSkeletonMatrix p r ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
  have hq0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have h00_pos : 0 < evenSkeletonMatrix p r ⟨i, by omega⟩ ⟨i, by omega⟩ := by
    rw [evenSkeletonMatrix_apply]
    by_cases hi0 : i = 0
    · simp only [hi0, show (0 : ℕ) ≠ r by omega, ↓reduceIte]; positivity
    · simp only [show i ≠ r by omega, hi0, ↓reduceIte, show i ≠ i + 1 by omega]; positivity
  have h01_pos : 0 < evenSkeletonMatrix p r ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
    rw [evenSkeletonMatrix_apply]
    by_cases hi0 : i = 0
    · simp only [hi0, show (0 : ℕ) ≠ r by omega, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
      exact evenWeight_pos p 1
    · simp only [show i ≠ r by omega, hi0, ↓reduceIte]
      exact div_pos (evenWeight_pos p (i + 1)) (evenWeight_pos p i)
  have h10_pos : 0 < evenSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i, by omega⟩ := by
    simp only [evenSkeletonMatrix_apply, show i + 1 ≠ r by omega, show i + 1 ≠ 0 by omega,
      ↓reduceIte, show ¬ i = i + 1 + 1 by omega, show ¬ i = i + 1 by omega]
    exact div_pos (by positivity) (evenWeight_pos p (i + 1))
  rw [div_lt_div_iff₀ h00_pos h01_pos]
  have hprod_pos : 0 < evenSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i, by omega⟩ *
      evenSkeletonMatrix p r ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := mul_pos h10_pos h01_pos
  by_cases hi0 : i = 0
  · subst hi0
    linarith [evenSkeletonMatrix_lr_boundary p (r := r) (by omega)]
  · linarith [evenSkeletonMatrix_lr_interior p (r := r) (i := i) (by omega) hi]

/-- **Likelihood-ratio quotient inequality (eq. `eq:lr`) for `evenSkeletonMatrix`**:
for `0 < p < 1` and `i + 1 < r`,
`P_even (i + 1) i / P_even i i ≤ P_even (i + 1) (i + 1) / P_even i (i + 1)`. -/
theorem evenSkeletonMatrix_lr_div_le {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {r i : ℕ} (hi : i + 1 < r) :
    evenSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i, by omega⟩ /
        evenSkeletonMatrix p r ⟨i, by omega⟩ ⟨i, by omega⟩ ≤
      evenSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i + 1, by omega⟩ /
        evenSkeletonMatrix p r ⟨i, by omega⟩ ⟨i + 1, by omega⟩ :=
  (evenSkeletonMatrix_lr_div_lt hp0 hp1 hi).le

/-- **Strict likelihood-ratio quotient inequality (`arxiv.tex`, line 369) for `oddSkeletonMatrix`**:
for `0 < p < 1` and `i + 1 < r`,
`P_odd (i + 1) i / P_odd i i < P_odd (i + 1) (i + 1) / P_odd i (i + 1)`. -/
theorem oddSkeletonMatrix_lr_div_lt {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {r i : ℕ} (hi : i + 1 < r) :
    oddSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i, by omega⟩ /
        oddSkeletonMatrix p r ⟨i, by omega⟩ ⟨i, by omega⟩ <
      oddSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i + 1, by omega⟩ /
        oddSkeletonMatrix p r ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
  have hq0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have h00_pos : 0 < oddSkeletonMatrix p r ⟨i, by omega⟩ ⟨i, by omega⟩ := by
    rw [oddSkeletonMatrix_apply]
    by_cases hi0 : i = 0
    · simp only [hi0, show (0 : ℕ) ≠ r by omega, ↓reduceIte]; positivity
    · simp only [show i ≠ r by omega, hi0, ↓reduceIte, show i ≠ i + 1 by omega]; positivity
  have h01_pos : 0 < oddSkeletonMatrix p r ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
    rw [oddSkeletonMatrix_apply]
    by_cases hi0 : i = 0
    · simp only [hi0, show (0 : ℕ) ≠ r by omega, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
      exact oddWeight_pos p 1
    · simp only [show i ≠ r by omega, hi0, ↓reduceIte]
      exact div_pos (oddWeight_pos p (i + 1)) (oddWeight_pos p i)
  have h10_pos : 0 < oddSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i, by omega⟩ := by
    simp only [oddSkeletonMatrix_apply, show i + 1 ≠ r by omega, show i + 1 ≠ 0 by omega,
      ↓reduceIte, show ¬ i = i + 1 + 1 by omega, show ¬ i = i + 1 by omega]
    exact div_pos (by positivity) (oddWeight_pos p (i + 1))
  rw [div_lt_div_iff₀ h00_pos h01_pos]
  have hprod_pos : 0 < oddSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i, by omega⟩ *
      oddSkeletonMatrix p r ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := mul_pos h10_pos h01_pos
  by_cases hi0 : i = 0
  · subst hi0
    linarith [oddSkeletonMatrix_lr_boundary p (r := r) (by omega)]
  · linarith [oddSkeletonMatrix_lr_interior p (r := r) (i := i) (by omega) hi]

/-- **Likelihood-ratio quotient inequality (eq. `eq:lr`) for `oddSkeletonMatrix`**:
for `0 < p < 1` and `i + 1 < r`,
`P_odd (i + 1) i / P_odd i i ≤ P_odd (i + 1) (i + 1) / P_odd i (i + 1)`. -/
theorem oddSkeletonMatrix_lr_div_le {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {r i : ℕ} (hi : i + 1 < r) :
    oddSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i, by omega⟩ /
        oddSkeletonMatrix p r ⟨i, by omega⟩ ⟨i, by omega⟩ ≤
      oddSkeletonMatrix p r ⟨i + 1, by omega⟩ ⟨i + 1, by omega⟩ /
        oddSkeletonMatrix p r ⟨i, by omega⟩ ⟨i + 1, by omega⟩ :=
  (oddSkeletonMatrix_lr_div_lt hp0 hp1 hi).le

private lemma weight_kijima_diag_lower (p : unitInterval) (m : ℕ) :
    2 * (p : ℝ) * (1 - (p : ℝ)) ≤
      1 - ((p : ℝ) ^ (m + 2) * (1 - (p : ℝ)) ^ 2 + (1 - (p : ℝ)) ^ (m + 2) * (p : ℝ) ^ 2) /
          symWeight p (m + 2) - symWeight p (m + 2) / symWeight p m := by
  have h1 : 0 < symWeight p m := symWeight_pos p m
  have h2 : 0 < symWeight p (m + 2) := symWeight_pos p (m + 2)
  rw [le_sub_iff_add_le, ← sub_nonneg]
  have hnum :
      (1 - ((p : ℝ) ^ (m + 2) * (1 - (p : ℝ)) ^ 2 +
            (1 - (p : ℝ)) ^ (m + 2) * (p : ℝ) ^ 2) / symWeight p (m + 2) -
          (2 * (p : ℝ) * (1 - (p : ℝ)) + symWeight p (m + 2) / symWeight p m)) *
        (symWeight p (m + 2) * symWeight p m) =
      ((p : ℝ) * (1 - (p : ℝ))) ^ m * ((p : ℝ) - (1 - (p : ℝ))) ^ 2 := by
    field_simp [h1.ne', h2.ne']
    simp only [symWeight_def, pow_add, mul_pow]
    ring
  have hden : 0 < symWeight p (m + 2) * symWeight p m := mul_pos h2 h1
  have hrhs : 0 ≤ ((p : ℝ) * (1 - (p : ℝ))) ^ m * ((p : ℝ) - (1 - (p : ℝ))) ^ 2 := by
    have hp : 0 ≤ (p : ℝ) := p.2.1
    have hq : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    positivity
  nlinarith

private lemma symWeight_ratio_le_four (p : unitInterval) (m : ℕ) :
    symWeight p (m + 4) * symWeight p m ≤ 4 * symWeight p (m + 2) ^ 2 := by
  have hp : 0 ≤ (p : ℝ) := p.2.1
  have hq : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have h_same_sign :
      0 ≤ ((p : ℝ) ^ m - (1 - (p : ℝ)) ^ m) * ((p : ℝ) ^ (m + 4) - (1 - (p : ℝ)) ^ (m + 4)) := by
    rcases le_total (p : ℝ) (1 - (p : ℝ)) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ hp hle _))
        (sub_nonpos.mpr (pow_le_pow_left₀ hp hle _))
    · exact mul_nonneg
        (sub_nonneg.mpr (pow_le_pow_left₀ hq hle _))
        (sub_nonneg.mpr (pow_le_pow_left₀ hq hle _))
  have hexact : 2 * symWeight p (m + 2) ^ 2 - symWeight p (m + 4) * symWeight p m =
      ((p : ℝ) ^ m - (1 - (p : ℝ)) ^ m) * ((p : ℝ) ^ (m + 4) - (1 - (p : ℝ)) ^ (m + 4)) +
        4 * ((p : ℝ) * (1 - (p : ℝ))) ^ (m + 2) := by
    simp only [symWeight_def, pow_add, mul_pow]; ring
  have hpos4 : 0 ≤ 4 * ((p : ℝ) * (1 - (p : ℝ))) ^ (m + 2) := by positivity
  nlinarith [sq_nonneg (symWeight p (m + 2))]

private lemma paritySkeletonMatrix_isUniformlyMonotone (p : unitInterval) {off : ℕ}
    (hoff : off = 0 ∨ off = 1) (r : ℕ) :
    (paritySkeletonMatrix p off r).IsUniformlyMonotone := by
  have hp : 0 ≤ (p : ℝ) := p.2.1
  have hq : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hu : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) := mul_nonneg hp hq
  have hu4 : (p : ℝ) * (1 - (p : ℝ)) ≤ 1 / 4 := by nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
  have hsto := paritySkeletonMatrix_mem_rowStochastic p hoff r
  have habs : paritySkeletonMatrix p off r (Fin.last r) (Fin.last r) = 1 := by
    rw [paritySkeletonMatrix_apply, ite_eq_left (Fin.val_last r), ite_eq_left (Fin.val_last r)]
  have hdiag_lower : ∀ (i : ℕ) (hi0 : 0 < i) (hir : i < r),
      (if i = 1 ∧ off = 0 then
        (2 * (p : ℝ) * (1 - (p : ℝ)) - 6 * ((p : ℝ) * (1 - (p : ℝ))) ^ 2) / symWeight p 2
      else 2 * (p : ℝ) * (1 - (p : ℝ))) ≤
        1 - paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i - 1, by omega⟩ -
          paritySkeletonMatrix p off r ⟨i - 1, by omega⟩ ⟨i, by omega⟩ := fun i hi0 hir ↦ by
    by_cases h10 : i = 1 ∧ off = 0
    · obtain ⟨rfl, rfl⟩ := h10
      have hw_pos : 0 < symWeight p 2 := symWeight_pos p 2
      have h10' : paritySkeletonMatrix p 0 r ⟨1, by omega⟩ ⟨0, by omega⟩ =
          2 * ((p : ℝ) * (1 - (p : ℝ))) ^ 2 / symWeight p 2 := by
        rw [paritySkeletonMatrix_apply, symWeight_def]
        dsimp only
        rw [ite_eq_right hir.ne, ite_eq_right one_ne_zero, ite_eq_right (by omega),
          ite_eq_right zero_ne_one, ite_eq_left rfl]
        ring
      have h01' : paritySkeletonMatrix p 0 r ⟨0, by omega⟩ ⟨1, by omega⟩ = symWeight p 2 := by
        rw [paritySkeletonMatrix_apply, symWeight_def]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right one_ne_zero, ite_eq_left rfl]
      rw [ite_eq_left ⟨rfl, rfl⟩, h10', h01']
      apply le_of_eq
      field_simp [hw_pos.ne']
      simp only [symWeight_def]; ring
    · rw [ite_eq_right h10]
      have h10' : paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i - 1, by omega⟩ =
          ((p : ℝ) ^ (2 * i + off) * (1 - (p : ℝ)) ^ 2 +
            (1 - (p : ℝ)) ^ (2 * i + off) * (p : ℝ) ^ 2) / symWeight p (2 * i + off) := by
        rw [paritySkeletonMatrix_apply, symWeight_def]
        dsimp only
        rw [ite_eq_right hir.ne, ite_eq_right hi0.ne', ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega)]
      have h01' : paritySkeletonMatrix p off r ⟨i - 1, by omega⟩ ⟨i, by omega⟩ =
          symWeight p (2 * i + off) / symWeight p (2 * (i - 1) + off) := by
        by_cases hi1 : i = 1
        · have hoff1 : off = 1 := by omega
          subst hi1; subst hoff1
          rw [paritySkeletonMatrix_apply, symWeight_def, symWeight_def]
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right one_ne_zero, ite_eq_left rfl,
            show 2 * (1 - 1) + 1 = 1 by omega]
          simp only [pow_one]
          ring
        · rw [paritySkeletonMatrix_apply, symWeight_def, symWeight_def]
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), show i - 1 + 1 = i by omega]
      rw [h10', h01', show 2 * i + off = (2 * (i - 1) + off) + 2 by omega]
      exact weight_kijima_diag_lower p (2 * (i - 1) + off)
  have hdiag_nn : ∀ (i : ℕ) (hi0 : 0 < i) (hir : i < r),
      0 ≤ 1 - paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i - 1, by omega⟩ -
        paritySkeletonMatrix p off r ⟨i - 1, by omega⟩ ⟨i, by omega⟩ := fun i hi0 hir ↦ by
    have hlow := hdiag_lower i hi0 hir
    by_cases h10 : i = 1 ∧ off = 0
    · rw [ite_eq_left h10] at hlow
      have hpos : 0 ≤ (2 * (p : ℝ) * (1 - (p : ℝ)) - 6 * ((p : ℝ) * (1 - (p : ℝ))) ^ 2) /
          symWeight p 2 := div_nonneg (by nlinarith) (symWeight_pos p 2).le
      linarith
    · rw [ite_eq_right h10] at hlow
      linarith
  refine Matrix.isUniformlyMonotone_of_tridiagonal hsto habs
    (paritySkeletonMatrix_tridiagonal p off r)
    (fun i hi0 hir ↦ by linarith [hdiag_nn i hi0 hir])
    (fun i hi0 hi ↦ ?_)
  have hhi := hdiag_nn i hi0 (by omega)
  have hnext_lower : 2 * (p : ℝ) * (1 - (p : ℝ)) ≤
      if i + 1 = r then 1 - paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i + 1, by omega⟩
      else 1 - paritySkeletonMatrix p off r ⟨i + 1, by omega⟩ ⟨i, by omega⟩ -
        paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
    by_cases hir : i + 1 = r
    · rw [ite_eq_left hir]
      have hrow := Matrix.sum_row_of_mem_rowStochastic hsto ⟨i, by omega⟩
      have hsum : ∑ j : Fin (r + 1), paritySkeletonMatrix p off r ⟨i, by omega⟩ j =
          paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i - 1, by omega⟩ +
          paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i, by omega⟩ +
          paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i + 1, by omega⟩ :=
        sum_fin_tridiag (i := ⟨i, by omega⟩) (paritySkeletonMatrix p off r ⟨i, by omega⟩) hi0
          (by dsimp; omega) fun j h1 h2 h3 ↦
            paritySkeletonMatrix_tridiagonal p off r ⟨i, by omega⟩ j
              (by dsimp at h1 h2 h3 ⊢; omega)
      have hdiag_val : paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i, by omega⟩ =
          2 * (p : ℝ) * (1 - (p : ℝ)) := by
        rw [paritySkeletonMatrix_apply]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_right hi0.ne',
          ite_eq_right (by omega), ite_eq_left rfl]
      have hnn_sub : 0 ≤ paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i - 1, by omega⟩ :=
        Matrix.nonneg_of_mem_rowStochastic hsto
      linarith
    · rw [ite_eq_right hir]
      have hlow := hdiag_lower (i + 1) (by omega) (by omega)
      rw [ite_eq_right (by omega)] at hlow
      have h1 : (⟨i + 1 - 1, by omega⟩ : Fin (r + 1)) = ⟨i, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel i 1)
      have h2 : paritySkeletonMatrix p off r ⟨i + 1, by omega⟩ ⟨i + 1 - 1, by omega⟩ =
          paritySkeletonMatrix p off r ⟨i + 1, by omega⟩ ⟨i, by omega⟩ := congrArg _ h1
      have h3 : paritySkeletonMatrix p off r ⟨i + 1 - 1, by omega⟩ ⟨i + 1, by omega⟩ =
          paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i + 1, by omega⟩ :=
        congrFun (congrArg (paritySkeletonMatrix p off r) h1) ⟨i + 1, by omega⟩
      linarith
  have hlhs : paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i + 1, by omega⟩ *
      paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i - 1, by omega⟩ =
      ((p : ℝ) * (1 - (p : ℝ))) ^ 2 *
        (symWeight p (2 * (i + 1) + off) * symWeight p (2 * (i - 1) + off) /
          symWeight p (2 * i + off) ^ 2) := by
    have hsup : paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i + 1, by omega⟩ =
        symWeight p (2 * (i + 1) + off) / symWeight p (2 * i + off) := by
      rw [paritySkeletonMatrix_apply, symWeight_def, symWeight_def]
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_right hi0.ne', ite_eq_left rfl]
    have hsub : paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i - 1, by omega⟩ =
        ((p : ℝ) * (1 - (p : ℝ))) ^ 2 * symWeight p (2 * (i - 1) + off) /
          symWeight p (2 * i + off) := by
      have hraw : paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i - 1, by omega⟩ =
          ((p : ℝ) ^ (2 * i + off) * (1 - (p : ℝ)) ^ 2 +
            (1 - (p : ℝ)) ^ (2 * i + off) * (p : ℝ) ^ 2) / symWeight p (2 * i + off) := by
        rw [paritySkeletonMatrix_apply, symWeight_def]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_right hi0.ne',
          ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega)]
      rw [hraw]
      congr 1
      rw [symWeight_def, show 2 * i + off = (2 * (i - 1) + off) + 2 by omega]
      exact weight_subdiag_factor (p : ℝ) (2 * (i - 1) + off)
    rw [hsup, hsub]
    ring
  by_cases h10 : i = 1 ∧ off = 0
  · obtain ⟨rfl, rfl⟩ := h10
    have hlow1 := hdiag_lower 1 (by omega) (by omega)
    rw [ite_eq_left ⟨rfl, rfl⟩] at hlow1
    have hmul : ((2 * (p : ℝ) * (1 - (p : ℝ)) - 6 * ((p : ℝ) * (1 - (p : ℝ))) ^ 2) /
          symWeight p 2) * (2 * (p : ℝ) * (1 - (p : ℝ))) ≤
        (1 - paritySkeletonMatrix p 0 r ⟨1, by omega⟩ ⟨0, by omega⟩ -
          paritySkeletonMatrix p 0 r ⟨0, by omega⟩ ⟨1, by omega⟩) *
        (if 1 + 1 = r then 1 - paritySkeletonMatrix p 0 r ⟨1, by omega⟩ ⟨1 + 1, by omega⟩
         else 1 - paritySkeletonMatrix p 0 r ⟨1 + 1, by omega⟩ ⟨1, by omega⟩ -
           paritySkeletonMatrix p 0 r ⟨1, by omega⟩ ⟨1 + 1, by omega⟩) :=
      mul_le_mul hlow1 hnext_lower (by positivity) hhi
    have hcore : ((p : ℝ) * (1 - (p : ℝ))) ^ 2 *
        (symWeight p 4 * symWeight p 0 / symWeight p 2 ^ 2) ≤
        ((2 * (p : ℝ) * (1 - (p : ℝ)) - 6 * ((p : ℝ) * (1 - (p : ℝ))) ^ 2) /
          symWeight p 2) * (2 * (p : ℝ) * (1 - (p : ℝ))) := by
      have hw1 : 0 < symWeight p 2 := symWeight_pos p 2
      rw [← sub_nonneg]
      have halg : (((2 * (p : ℝ) * (1 - (p : ℝ)) - 6 * ((p : ℝ) * (1 - (p : ℝ))) ^ 2) /
            symWeight p 2) * (2 * (p : ℝ) * (1 - (p : ℝ))) -
          ((p : ℝ) * (1 - (p : ℝ))) ^ 2 *
            (symWeight p 4 * symWeight p 0 / symWeight p 2 ^ 2)) *
          symWeight p 2 ^ 2 =
          2 * ((p : ℝ) * (1 - (p : ℝ))) ^ 2 *
            ((1 - 3 * ((p : ℝ) * (1 - (p : ℝ)))) ^ 2 + ((p : ℝ) * (1 - (p : ℝ))) ^ 2) := by
        field_simp [hw1.ne']
        simp only [symWeight_def]
        ring
      have hrhs_nn : 0 ≤ 2 * ((p : ℝ) * (1 - (p : ℝ))) ^ 2 *
          ((1 - 3 * ((p : ℝ) * (1 - (p : ℝ)))) ^ 2 + ((p : ℝ) * (1 - (p : ℝ))) ^ 2) := by
        positivity
      nlinarith [sq_pos_of_pos hw1]
    rw [hlhs]
    exact hcore.trans hmul
  · have hlowi := hdiag_lower i hi0 (by omega)
    rw [ite_eq_right h10] at hlowi
    have hmul : (2 * (p : ℝ) * (1 - (p : ℝ))) * (2 * (p : ℝ) * (1 - (p : ℝ))) ≤
        (1 - paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i - 1, by omega⟩ -
          paritySkeletonMatrix p off r ⟨i - 1, by omega⟩ ⟨i, by omega⟩) *
        (if i + 1 = r then 1 - paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i + 1, by omega⟩
         else 1 - paritySkeletonMatrix p off r ⟨i + 1, by omega⟩ ⟨i, by omega⟩ -
           paritySkeletonMatrix p off r ⟨i, by omega⟩ ⟨i + 1, by omega⟩) :=
      mul_le_mul hlowi hnext_lower (by positivity) hhi
    have hratio := symWeight_ratio_le_four p (2 * (i - 1) + off)
    rw [show 2 * (i - 1) + off + 4 = 2 * (i + 1) + off by omega,
      show 2 * (i - 1) + off + 2 = 2 * i + off by omega] at hratio
    have hcore : ((p : ℝ) * (1 - (p : ℝ))) ^ 2 *
        (symWeight p (2 * (i + 1) + off) * symWeight p (2 * (i - 1) + off) /
          symWeight p (2 * i + off) ^ 2) ≤
        (2 * (p : ℝ) * (1 - (p : ℝ))) * (2 * (p : ℝ) * (1 - (p : ℝ))) := by
      have hw_pos : 0 < symWeight p (2 * i + off) ^ 2 := sq_pos_of_pos (symWeight_pos p _)
      have hdiv : symWeight p (2 * (i + 1) + off) * symWeight p (2 * (i - 1) + off) /
          symWeight p (2 * i + off) ^ 2 ≤ 4 := (div_le_iff₀ hw_pos).mpr hratio
      have := mul_le_mul_of_nonneg_left hdiv (sq_nonneg ((p : ℝ) * (1 - (p : ℝ))))
      linarith
    rw [hlhs]
    exact hcore.trans hmul

/-- **Lemma `prop:kijima` (even skeleton)**: `evenSkeletonMatrix p r` satisfies Kijima's uniform
monotonicity condition for every `p : unitInterval` and `r : ℕ`. -/
theorem evenSkeletonMatrix_isUniformlyMonotone (p : unitInterval) (r : ℕ) :
    (evenSkeletonMatrix p r).IsUniformlyMonotone :=
  paritySkeletonMatrix_isUniformlyMonotone p (Or.inl rfl) r

/-- **Lemma `prop:kijima` (odd skeleton)**: `oddSkeletonMatrix p r` satisfies Kijima's uniform
monotonicity condition for every `p : unitInterval` and `r : ℕ`. -/
theorem oddSkeletonMatrix_isUniformlyMonotone (p : unitInterval) (r : ℕ) :
    (oddSkeletonMatrix p r).IsUniformlyMonotone :=
  paritySkeletonMatrix_isUniformlyMonotone p (Or.inr rfl) r

/-- **Corollary `cor:main` (i) — Discrete log-concavity of `paritySurv p k`**: for every
`p : unitInterval`, `k ≥ 1`, and `n : ℕ`,
`paritySurv p k n * paritySurv p k (n + 2) ≤ paritySurv p k (n + 1) ^ 2`. -/
theorem logConcave_paritySurv (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    paritySurv p k n * paritySurv p k (n + 2) ≤ paritySurv p k (n + 1) ^ 2 := by
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hr' : k = 2 * r := by omega
    subst hr'
    have hr_pos : 0 < r := by omega
    rw [paritySurv_even_eq_absorbingSurvival p hr_pos n,
      paritySurv_even_eq_absorbingSurvival p hr_pos (n + 2),
      paritySurv_even_eq_absorbingSurvival p hr_pos (n + 1)]
    exact Matrix.absorbingSurvival_logConcave_of_isUniformlyMonotone
      (evenSkeletonMatrix_mem_rowStochastic p r)
      (evenSkeletonMatrix_last_last p r)
      (evenSkeletonMatrix_isUniformlyMonotone p r) n
  · subst hr
    cases r with
    | zero =>
      simp only [Nat.mul_zero, zero_add, paritySurv_one]
      split_ifs <;> norm_num
    | succ r =>
      have hr_pos : 0 < r + 1 := Nat.succ_pos r
      cases n with
      | zero =>
        rw [paritySurv_zero p (by omega), one_mul,
          paritySurv_odd_succ_eq_absorbingSurvival p hr_pos 0,
          Matrix.absorbingSurvival_zero, ite_eq_right hr_pos.ne', one_pow]
        exact paritySurv_le_one p _ _
      | succ m =>
        rw [paritySurv_odd_succ_eq_absorbingSurvival p hr_pos m,
          paritySurv_odd_succ_eq_absorbingSurvival p hr_pos (m + 2),
          paritySurv_odd_succ_eq_absorbingSurvival p hr_pos (m + 1)]
        exact Matrix.absorbingSurvival_logConcave_of_isUniformlyMonotone
          (oddSkeletonMatrix_mem_rowStochastic p (r + 1))
          (oddSkeletonMatrix_last_last p (r + 1))
          (oddSkeletonMatrix_isUniformlyMonotone p (r + 1)) m

/-- **Proposition `prop:IFR` (IFR property of `T_k`)**: for every `p : unitInterval` and `k ≥ 1`,
`paritySurv p k` is discrete IFR (`IsDiscreteIFR`). -/
theorem isDiscreteIFR_paritySurv (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) :
    IsDiscreteIFR (paritySurv p k) :=
  (isDiscreteIFR_iff_logConcave (paritySurv_antitone p k) (paritySurv_nonneg p k)).mpr
    (logConcave_paritySurv p hk)

/-- **Monotone hazard rate of `T_k` (Proposition `prop:IFR`)**: the shifted discrete hazard
`n ↦ discreteHazard (paritySurv p k) (n + 1)` is nondecreasing on `{n | 0 < paritySurv p k n}`. -/
theorem monotoneOn_hazard_paritySurv (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) :
    MonotoneOn (fun n ↦ discreteHazard (paritySurv p k) (n + 1))
      {n | 0 < paritySurv p k n} :=
  (isDiscreteIFR_iff_monotoneOn_hazard (paritySurv_antitone p k) (paritySurv_nonneg p k)).mp
    (isDiscreteIFR_paritySurv p hk)

/-- **Nonincreasing one-step survival ratio of `T_k` (Corollary `cor:main` (i))**:
`discreteSurvRatio (paritySurv p k)` is antitone on `{n | 0 < paritySurv p k n}`. -/
theorem antitoneOn_survRatio_paritySurv (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) :
    AntitoneOn (discreteSurvRatio (paritySurv p k)) {n | 0 < paritySurv p k n} :=
  (isDiscreteIFR_iff_antitoneOn_survRatio (paritySurv_antitone p k) (paritySurv_nonneg p k)).mp
    (isDiscreteIFR_paritySurv p hk)

/-- **Corollary `cor:main` (ii) — Discrete NBU property of `T_k`**:
`paritySurv p k (s + t) ≤ paritySurv p k s * paritySurv p k t` for all `s, t : ℕ`. -/
theorem isDiscreteNBU_paritySurv (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) :
    IsDiscreteNBU (paritySurv p k) :=
  isDiscreteNBU_of_isDiscreteIFR (isDiscreteIFR_paritySurv p hk) (paritySurv_nonneg p k)
    (paritySurv_zero p hk)

/-- **Conditional survival form of Corollary `cor:main` (ii)**:
whenever `0 < paritySurv p k s`, `paritySurv p k (s + t) / paritySurv p k s ≤ paritySurv p k t`. -/
theorem paritySurv_add_div_le (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) {s t : ℕ}
    (hs : 0 < paritySurv p k s) :
    paritySurv p k (s + t) / paritySurv p k s ≤ paritySurv p k t :=
  div_le_of_isDiscreteNBU (isDiscreteNBU_paritySurv p hk) hs

end KijimaAndIFR

/-! ### 2. Subcriticality and exact resolvent formulas for mean, second moment, and variance -/

section ResolventMoments

private lemma pow_paritySkeletonSubmatrix_pos_top (p : unitInterval) {off r : ℕ}
    (hoff : off = 0 ∨ off = 1) (hr : 0 < r) :
    ∀ (d : ℕ) (i : Fin r), i.1 + d = r - 1 →
      0 < ((paritySkeletonSubmatrix p off r) ^ d) i ⟨r - 1, by omega⟩
  | 0, i, hi => by
    have hij : i = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hij, pow_zero, Matrix.one_apply_eq]
    exact zero_lt_one
  | d + 1, i, hi => by
    let i' : Fin r := ⟨i.1 + 1, by omega⟩
    have hi' : i'.1 + d = r - 1 := by simp [i']; omega
    have hih := pow_paritySkeletonSubmatrix_pos_top p hoff hr d i' hi'
    have hstep : 0 < paritySkeletonSubmatrix p off r i i' := by
      rw [paritySkeletonSubmatrix_apply]
      by_cases hi0 : i.1 = 0
      · have hi'1 : i'.1 = 1 := by dsimp [i']; omega
        rw [ite_eq_left hi0, ite_eq_right (by rw [hi'1]; exact one_ne_zero), ite_eq_left hi'1]
        exact symWeight_pos p (off + 2)
      · rw [ite_eq_right hi0, ite_eq_left (by dsimp [i'])]
        exact div_pos (symWeight_pos p _) (symWeight_pos p _)
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_pos' (fun m _ ↦ mul_nonneg
      ((isRowSubstochastic_paritySkeletonSubmatrix p hoff r).nonneg i m)
      (((isRowSubstochastic_paritySkeletonSubmatrix p hoff r).pow d).nonneg m _))
      ⟨i', Finset.mem_univ i', mul_pos hstep hih⟩

private lemma rowSum_pow_succ_lt_one_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsRowSubstochastic) {d : ℕ} {i j : ι}
    (hij : 0 < (Q ^ d) i j) (hj : ∑ t : ι, Q j t < 1) :
    ∑ t : ι, (Q ^ (d + 1)) i t < 1 := by
  have hQpow : (Q ^ d).IsRowSubstochastic := hQ.pow d
  have hcalc : ∑ t : ι, (Q ^ (d + 1)) i t = ∑ u : ι, (Q ^ d) i u * ∑ t : ι, Q u t := by
    simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_comm
  have hlt : ∑ u : ι, (Q ^ d) i u * ∑ t : ι, Q u t < ∑ u : ι, (Q ^ d) i u * 1 :=
    Finset.sum_lt_sum
      (fun u _ ↦ mul_le_mul_of_nonneg_left (hQ.rowSum_le_one u) (hQpow.nonneg i u))
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hj hij⟩
  have hle : ∑ u : ι, (Q ^ d) i u * 1 ≤ 1 := by
    simpa only [mul_one] using hQpow.rowSum_le_one i
  rw [hcalc]
  exact hlt.trans_le hle

private lemma perronRoot_paritySkeletonSubmatrix_lt_one (p : unitInterval) {off : ℕ}
    (hoff : off = 0 ∨ off = 1) (r : ℕ) :
    Matrix.perronRoot (paritySkeletonSubmatrix p off r) < 1 := by
  refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one
    (isRowSubstochastic_paritySkeletonSubmatrix p hoff r) fun i ↦ ?_
  have hr : 0 < r := i.pos
  let j : Fin r := ⟨r - 1, by omega⟩
  have hj_lt : ∑ t : Fin r, paritySkeletonSubmatrix p off r j t < 1 := by
    have hrow := Matrix.sum_row_of_mem_rowStochastic
      (paritySkeletonMatrix_mem_rowStochastic p hoff r) (Fin.castSucc j)
    rw [Fin.sum_univ_castSucc] at hrow
    have hsub : ∑ t : Fin r, paritySkeletonSubmatrix p off r j t =
        ∑ t : Fin r, paritySkeletonMatrix p off r (Fin.castSucc j) (Fin.castSucc t) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← paritySkeletonMatrix_submatrix_castSucc p off r, Matrix.submatrix_apply]
    have hlast_pos : 0 < paritySkeletonMatrix p off r (Fin.castSucc j) (Fin.last r) := by
      rw [paritySkeletonMatrix_apply]
      have hjr : (Fin.castSucc j).1 ≠ r := by simp [j]; omega
      have hlast_eq : (Fin.last r).1 = (Fin.castSucc j).1 + 1 := by simp [j]; omega
      rw [ite_eq_right hjr]
      by_cases hj0 : (Fin.castSucc j).1 = 0
      · rw [ite_eq_left hj0, ite_eq_right (by rw [hlast_eq, hj0]; exact one_ne_zero),
          ite_eq_left (by rw [hlast_eq, hj0])]
        exact symWeight_pos p (off + 2)
      · rw [ite_eq_right hj0, ite_eq_left hlast_eq]
        exact div_pos (symWeight_pos p _) (symWeight_pos p _)
    linarith
  exact ⟨r - 1 - i.1 + 1, Nat.succ_pos _,
    rowSum_pow_succ_lt_one_of_pos (isRowSubstochastic_paritySkeletonSubmatrix p hoff r)
      (pow_paritySkeletonSubmatrix_pos_top p hoff hr (r - 1 - i.1) i (by omega)) hj_lt⟩

/-- **Subcriticality of `evenSkeletonSubmatrix p r`**:
`Matrix.perronRoot (evenSkeletonSubmatrix p r) < 1` for every `p : unitInterval` and `r : ℕ`. -/
theorem perronRoot_evenSkeletonSubmatrix_lt_one (p : unitInterval) (r : ℕ) :
    Matrix.perronRoot (evenSkeletonSubmatrix p r) < 1 :=
  perronRoot_paritySkeletonSubmatrix_lt_one p (Or.inl rfl) r

/-- **Subcriticality of `oddSkeletonSubmatrix p r`**:
`Matrix.perronRoot (oddSkeletonSubmatrix p r) < 1` for every `p : unitInterval` and `r : ℕ`. -/
theorem perronRoot_oddSkeletonSubmatrix_lt_one (p : unitInterval) (r : ℕ) :
    Matrix.perronRoot (oddSkeletonSubmatrix p r) < 1 :=
  perronRoot_paritySkeletonSubmatrix_lt_one p (Or.inr rfl) r

/-- **Resolvent `HasSum` formula for even `k = 2 * r` (`eq:haz_mean`)**:
`HasSum (fun n ↦ paritySurv p (2 * r) n) (((1 - evenSkeletonSubmatrix p r)⁻¹ *ᵥ 1) 0)`. -/
theorem hasSum_paritySurv_even (p : unitInterval) {r : ℕ} (hr : 0 < r) :
    HasSum (fun n : ℕ ↦ paritySurv p (2 * r) n)
      (((1 - evenSkeletonSubmatrix p r)⁻¹ *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩) := by
  have hmat := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one
    (perronRoot_evenSkeletonSubmatrix_lt_one p r)
  have hsum := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦
    Pi.hasSum.mp (Pi.hasSum.mp hmat ⟨0, hr⟩) j
  have hfun : (fun n : ℕ ↦ ∑ j : Fin r, ((evenSkeletonSubmatrix p r) ^ n) ⟨0, hr⟩ j) =
      fun n : ℕ ↦ paritySurv p (2 * r) n := by
    funext n
    rw [paritySurv_even_eq_pow_mulVec_one p hr n]
    simp [Matrix.mulVec, dotProduct]
  simpa only [hfun, Matrix.mulVec, dotProduct, mul_one] using hsum

/-- **Exact mean of `T_{2r}` (Section 3.2, `eq:haz_mean`)**:
`∑' n, paritySurv p (2 * r) n = ((1 - evenSkeletonSubmatrix p r)⁻¹ *ᵥ 1) 0`. -/
theorem tsum_paritySurv_even_eq_inv_mulVec_one (p : unitInterval) {r : ℕ} (hr : 0 < r) :
    ∑' n : ℕ, paritySurv p (2 * r) n =
      ((1 - evenSkeletonSubmatrix p r)⁻¹ *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩ :=
  (hasSum_paritySurv_even p hr).tsum_eq

/-- Real expected value of `parityCorrectedTime (2 * r)` via the even-skeleton resolvent. -/
theorem toReal_lintegral_parityCorrectedTime_even (p : unitInterval) {r : ℕ} (hr : 0 < r) :
    (∫⁻ ω, ENat.toENNReal (parityCorrectedTime (2 * r) ω)
        ∂markovChainLaw (Measure.dirac 0) (integerWalk p)).toReal =
      ((1 - evenSkeletonSubmatrix p r)⁻¹ *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩ := by
  rw [← tsum_paritySurv_eq_toReal_lintegral p (by omega),
    tsum_paritySurv_even_eq_inv_mulVec_one p hr]

/-- **Resolvent `HasSum` formula for odd `k = 2 * r + 1` (`eq:haz_mean`)**:
`HasSum (fun n ↦ paritySurv p (2 * r + 1) n) (1 + ((1 - oddSkeletonSubmatrix p r)⁻¹ *ᵥ 1) 0)`. -/
theorem hasSum_paritySurv_odd (p : unitInterval) {r : ℕ} (hr : 0 < r) :
    HasSum (fun n : ℕ ↦ paritySurv p (2 * r + 1) n)
      (1 + ((1 - oddSkeletonSubmatrix p r)⁻¹ *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩) := by
  have hmat := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one
    (perronRoot_oddSkeletonSubmatrix_lt_one p r)
  have hshift : HasSum (fun n : ℕ ↦ paritySurv p (2 * r + 1) (n + 1))
      (((1 - oddSkeletonSubmatrix p r)⁻¹ *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩) := by
    have hsum := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦
      Pi.hasSum.mp (Pi.hasSum.mp hmat ⟨0, hr⟩) j
    have hfun : (fun n : ℕ ↦ ∑ j : Fin r, ((oddSkeletonSubmatrix p r) ^ n) ⟨0, hr⟩ j) =
        fun n : ℕ ↦ paritySurv p (2 * r + 1) (n + 1) := by
      funext n
      rw [paritySurv_odd_succ_eq_pow_mulVec_one p hr n]
      simp [Matrix.mulVec, dotProduct]
    simpa only [hfun, Matrix.mulVec, dotProduct, mul_one] using hsum
  have h0 : paritySurv p (2 * r + 1) 0 = 1 := paritySurv_zero p (by omega)
  have hsub : HasSum (fun n : ℕ ↦ paritySurv p (2 * r + 1) (n + 1))
      ((1 + ((1 - oddSkeletonSubmatrix p r)⁻¹ *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩) -
        ∑ i ∈ Finset.range 1, paritySurv p (2 * r + 1) i) := by
    simpa [Finset.sum_range_one, h0, add_sub_cancel_left] using hshift
  exact (hasSum_nat_add_iff' (f := fun n ↦ paritySurv p (2 * r + 1) n) 1).mp hsub

/-- **Exact mean of `T_{2r+1}` (Section 3.2, `eq:haz_mean`)**:
`∑' n, paritySurv p (2 * r + 1) n = 1 + ((1 - oddSkeletonSubmatrix p r)⁻¹ *ᵥ 1) 0`. -/
theorem tsum_paritySurv_odd_eq_one_add_inv_mulVec_one (p : unitInterval) {r : ℕ} (hr : 0 < r) :
    ∑' n : ℕ, paritySurv p (2 * r + 1) n =
      1 + ((1 - oddSkeletonSubmatrix p r)⁻¹ *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩ :=
  (hasSum_paritySurv_odd p hr).tsum_eq

/-- Real expected value of `parityCorrectedTime (2 * r + 1)` via the odd-skeleton resolvent. -/
theorem toReal_lintegral_parityCorrectedTime_odd (p : unitInterval) {r : ℕ} (hr : 0 < r) :
    (∫⁻ ω, ENat.toENNReal (parityCorrectedTime (2 * r + 1) ω)
        ∂markovChainLaw (Measure.dirac 0) (integerWalk p)).toReal =
      1 + ((1 - oddSkeletonSubmatrix p r)⁻¹ *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩ := by
  rw [← tsum_paritySurv_eq_toReal_lintegral p (by omega),
    tsum_paritySurv_odd_eq_one_add_inv_mulVec_one p hr]

private lemma ofReal_paritySurv_eq (p : unitInterval) (k n : ℕ) :
    ENNReal.ofReal (paritySurv p k n) =
      markovChainLaw (Measure.dirac 0) (integerWalk p)
        {ω | (n : WithTop ℕ) < parityCorrectedTime k ω} := by
  rw [paritySurv_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma ae_parityCorrectedTime_ne_top (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac 0) (integerWalk p), parityCorrectedTime k ω ≠ ⊤ := by
  filter_upwards [ae_rawExitTime_ne_top p hk (s := 0) (by simp; omega)] with ω hω
  exact mt parityCorrectedTime_eq_top_iff.mp hω

private lemma toReal_lintegral_parityCorrectedTime_sq_of_hasSum (p : unitInterval) {k : ℕ}
    (hk : 1 ≤ k) {L : ℝ}
    (hhas : HasSum (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * paritySurv p k n) L) :
    (∫⁻ ω, (ENat.toENNReal (parityCorrectedTime k ω)) ^ 2
        ∂markovChainLaw (Measure.dirac 0) (integerWalk p)).toReal = L := by
  have hnonneg : ∀ n : ℕ, 0 ≤ (2 * (n : ℝ) + 1) * paritySurv p k n := fun n ↦
    mul_nonneg (by positivity) (paritySurv_nonneg p k n)
  have hofReal : ENNReal.ofReal (∑' n : ℕ, (2 * (n : ℝ) + 1) * paritySurv p k n) =
      ∫⁻ ω, (ENat.toENNReal (parityCorrectedTime k ω)) ^ 2
        ∂markovChainLaw (Measure.dirac 0) (integerWalk p) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hhas.summable,
      ← lintegral_toENNReal_sq_eq_tsum_measure_gt _ (measurable_parityCorrectedTime k)
        (ae_parityCorrectedTime_ne_top p hk)]
    refine tsum_congr fun n ↦ ?_
    rw [← ofReal_paritySurv_eq, ← ENNReal.ofReal_natCast (2 * n + 1),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    push_cast
    rfl
  rw [← hofReal, ENNReal.toReal_ofReal (tsum_nonneg hnonneg), hhas.tsum_eq]

/-- **Second-moment resolvent `HasSum` formula for even `k = 2 * r` (Section 3.2)**:
`∑' n, (2 * n + 1) * paritySurv p (2 * r) n =`
`((2 • (Q_even * ((1 - Q_even)⁻¹ ^ 2)) + (1 - Q_even)⁻¹) *ᵥ 1) 0`. -/
theorem hasSum_two_mul_add_one_mul_paritySurv_even (p : unitInterval) {r : ℕ} (hr : 0 < r) :
    HasSum (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * paritySurv p (2 * r) n)
      (((2 • (evenSkeletonSubmatrix p r * ((1 - evenSkeletonSubmatrix p r)⁻¹ ^ 2)) +
        (1 - evenSkeletonSubmatrix p r)⁻¹) *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩) := by
  have h := hasSum_two_mul_add_one_mul_vecMul_pow
    (isRowSubstochastic_evenSkeletonSubmatrix p r).nonneg
    (perronRoot_evenSkeletonSubmatrix_lt_one p r)
    (Pi.single (⟨0, hr⟩ : Fin r) (1 : ℝ))
  have hvec : ∀ (M : Matrix (Fin r) (Fin r) ℝ),
      (Pi.single (⟨0, hr⟩ : Fin r) (1 : ℝ) ᵥ* M) ⬝ᵥ 1 = (M *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩ := fun M ↦ by
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply]
  simp_rw [hvec, ← paritySurv_even_eq_pow_mulVec_one p hr] at h
  exact h

/-- **Exact second moment of `T_{2r}` (Section 3.2)** via the even-skeleton resolvent. -/
theorem toReal_lintegral_parityCorrectedTime_sq_even (p : unitInterval) {r : ℕ} (hr : 0 < r) :
    (∫⁻ ω, (ENat.toENNReal (parityCorrectedTime (2 * r) ω)) ^ 2
        ∂markovChainLaw (Measure.dirac 0) (integerWalk p)).toReal =
      (((2 • (evenSkeletonSubmatrix p r * ((1 - evenSkeletonSubmatrix p r)⁻¹ ^ 2)) +
        (1 - evenSkeletonSubmatrix p r)⁻¹) *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩) :=
  toReal_lintegral_parityCorrectedTime_sq_of_hasSum p (by omega)
    (hasSum_two_mul_add_one_mul_paritySurv_even p hr)

/-- **Exact variance of `T_{2r}` (Section 3.2)** via the even-skeleton resolvent. -/
theorem parityCorrectedTime_variance_even (p : unitInterval) {r : ℕ} (hr : 0 < r) :
    (∫⁻ ω, (ENat.toENNReal (parityCorrectedTime (2 * r) ω)) ^ 2
        ∂markovChainLaw (Measure.dirac 0) (integerWalk p)).toReal -
      ((∫⁻ ω, ENat.toENNReal (parityCorrectedTime (2 * r) ω)
        ∂markovChainLaw (Measure.dirac 0) (integerWalk p)).toReal) ^ 2 =
      (((2 • (evenSkeletonSubmatrix p r * ((1 - evenSkeletonSubmatrix p r)⁻¹ ^ 2)) +
        (1 - evenSkeletonSubmatrix p r)⁻¹) *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩) -
      (((1 - evenSkeletonSubmatrix p r)⁻¹ *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩) ^ 2 := by
  rw [toReal_lintegral_parityCorrectedTime_sq_even p hr,
    toReal_lintegral_parityCorrectedTime_even p hr]

/-- **Second-moment resolvent `HasSum` formula for odd `k = 2 * r + 1` (Section 3.2)**:
`∑' n, (2 * n + 1) * paritySurv p (2 * r + 1) n =`
`1 + ((2 • (Q_odd * ((1 - Q_odd)⁻¹ ^ 2)) + 3 • (1 - Q_odd)⁻¹) *ᵥ 1) 0`. -/
theorem hasSum_two_mul_add_one_mul_paritySurv_odd (p : unitInterval) {r : ℕ} (hr : 0 < r) :
    HasSum (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * paritySurv p (2 * r + 1) n)
      (1 + (((2 • (oddSkeletonSubmatrix p r * ((1 - oddSkeletonSubmatrix p r)⁻¹ ^ 2)) +
        (3 : ℝ) • (1 - oddSkeletonSubmatrix p r)⁻¹) *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩)) := by
  have h1 := hasSum_two_mul_add_one_mul_vecMul_pow
    (isRowSubstochastic_oddSkeletonSubmatrix p r).nonneg
    (perronRoot_oddSkeletonSubmatrix_lt_one p r)
    (Pi.single (⟨0, hr⟩ : Fin r) (1 : ℝ))
  have hvec : ∀ (M : Matrix (Fin r) (Fin r) ℝ),
      (Pi.single (⟨0, hr⟩ : Fin r) (1 : ℝ) ᵥ* M) ⬝ᵥ 1 = (M *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩ := fun M ↦ by
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply]
  simp_rw [hvec, ← paritySurv_odd_succ_eq_pow_mulVec_one p hr] at h1
  have h2 : HasSum (fun n : ℕ ↦ 2 * paritySurv p (2 * r + 1) (n + 1))
      (2 * (((1 - oddSkeletonSubmatrix p r)⁻¹ *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩)) := by
    have hmat := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one
      (perronRoot_oddSkeletonSubmatrix_lt_one p r)
    have hsum := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦
      Pi.hasSum.mp (Pi.hasSum.mp hmat ⟨0, hr⟩) j
    have hfun : (fun n : ℕ ↦ ∑ j : Fin r, ((oddSkeletonSubmatrix p r) ^ n) ⟨0, hr⟩ j) =
        fun n : ℕ ↦ paritySurv p (2 * r + 1) (n + 1) := by
      funext n
      rw [paritySurv_odd_succ_eq_pow_mulVec_one p hr n]
      simp [Matrix.mulVec, dotProduct]
    have hbase : HasSum (fun n : ℕ ↦ paritySurv p (2 * r + 1) (n + 1))
        (((1 - oddSkeletonSubmatrix p r)⁻¹ *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩) := by
      simpa only [hfun, Matrix.mulVec, dotProduct, mul_one] using hsum
    exact hbase.mul_left 2
  have hshift := h1.add h2
  have hfun_shift : (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * paritySurv p (2 * r + 1) (n + 1) +
      2 * paritySurv p (2 * r + 1) (n + 1)) =
      fun n : ℕ ↦ (2 * ((n + 1 : ℕ) : ℝ) + 1) * paritySurv p (2 * r + 1) (n + 1) := by
    funext n; push_cast; ring
  have hrhs_eq : (((2 • (oddSkeletonSubmatrix p r * ((1 - oddSkeletonSubmatrix p r)⁻¹ ^ 2)) +
        (1 - oddSkeletonSubmatrix p r)⁻¹) *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩) +
      2 * (((1 - oddSkeletonSubmatrix p r)⁻¹ *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩) =
      (((2 • (oddSkeletonSubmatrix p r * ((1 - oddSkeletonSubmatrix p r)⁻¹ ^ 2)) +
        (3 : ℝ) • (1 - oddSkeletonSubmatrix p r)⁻¹) *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩) := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun_shift, hrhs_eq] at hshift
  have h0 : (2 * ((0 : ℕ) : ℝ) + 1) * paritySurv p (2 * r + 1) 0 = 1 := by
    rw [paritySurv_zero p (by omega)]; norm_num
  have hsub : HasSum (fun n : ℕ ↦ (2 * ((n + 1 : ℕ) : ℝ) + 1) * paritySurv p (2 * r + 1) (n + 1))
      ((1 + (((2 • (oddSkeletonSubmatrix p r * ((1 - oddSkeletonSubmatrix p r)⁻¹ ^ 2)) +
        (3 : ℝ) • (1 - oddSkeletonSubmatrix p r)⁻¹) *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩)) -
        ∑ i ∈ Finset.range 1, (2 * (i : ℝ) + 1) * paritySurv p (2 * r + 1) i) := by
    simpa [Finset.sum_range_one, h0, add_sub_cancel_left] using hshift
  exact (hasSum_nat_add_iff'
    (f := fun n : ℕ ↦ (2 * (n : ℝ) + 1) * paritySurv p (2 * r + 1) n) 1).mp hsub

/-- **Exact second moment of `T_{2r+1}` (Section 3.2)** via the odd-skeleton resolvent. -/
theorem toReal_lintegral_parityCorrectedTime_sq_odd (p : unitInterval) {r : ℕ} (hr : 0 < r) :
    (∫⁻ ω, (ENat.toENNReal (parityCorrectedTime (2 * r + 1) ω)) ^ 2
        ∂markovChainLaw (Measure.dirac 0) (integerWalk p)).toReal =
      1 + (((2 • (oddSkeletonSubmatrix p r * ((1 - oddSkeletonSubmatrix p r)⁻¹ ^ 2)) +
        (3 : ℝ) • (1 - oddSkeletonSubmatrix p r)⁻¹) *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩) :=
  toReal_lintegral_parityCorrectedTime_sq_of_hasSum p (by omega)
    (hasSum_two_mul_add_one_mul_paritySurv_odd p hr)

/-- **Exact variance of `T_{2r+1}` (Section 3.2)** via the odd-skeleton resolvent. -/
theorem parityCorrectedTime_variance_odd (p : unitInterval) {r : ℕ} (hr : 0 < r) :
    (∫⁻ ω, (ENat.toENNReal (parityCorrectedTime (2 * r + 1) ω)) ^ 2
        ∂markovChainLaw (Measure.dirac 0) (integerWalk p)).toReal -
      ((∫⁻ ω, ENat.toENNReal (parityCorrectedTime (2 * r + 1) ω)
        ∂markovChainLaw (Measure.dirac 0) (integerWalk p)).toReal) ^ 2 =
      1 + (((2 • (oddSkeletonSubmatrix p r * ((1 - oddSkeletonSubmatrix p r)⁻¹ ^ 2)) +
        (3 : ℝ) • (1 - oddSkeletonSubmatrix p r)⁻¹) *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩) -
      (1 + ((1 - oddSkeletonSubmatrix p r)⁻¹ *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩) ^ 2 := by
  rw [toReal_lintegral_parityCorrectedTime_sq_odd p hr,
    toReal_lintegral_parityCorrectedTime_odd p hr]

end ResolventMoments

end Papers.arxiv_2609_13000
