module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Siddharth Chandak, Ramanan Tamizholi, and Nicholas Bambos, "Last-Iterate Guarantees for Learning in
Co-coercive Games", arXiv:2604.19065 (v1), https://arxiv.org/abs/2604.19065v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.StochasticApproximation.StepSize

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polynomial Stepsize Schedules and Series Bounds for Learning in Co-coercive Games

This module formalizes the polynomial stepsize schedule `β_t = 1 / (t + T₀) ^ b`, the admissibility
conditions on `(λ, T₀, b)`, the auxiliary recursion and one-step difference bounds for the averaged
martingale noise weights, and the cumulative and double-sum polynomial rate estimates used in the
time-average and last-iterate convergence analysis of stochastic gradient play in co-coercive games.

## Main declarations

* `Papers.arxiv_2604_19065.stepsize`: polynomial stepsize schedule `β_t = 1 / (t + T₀) ^ b`.
* `Papers.arxiv_2604_19065.IsAdmissibleStepsize`: admissibility conditions
  `0 < lam ∧ 1 / 2 < b ∧ b < 1 ∧ max 1 (max (lam ^ (-(1 / b))) ((2 * b) ^ (1 / (1 - b)))) ≤ T₀`.
* `Papers.arxiv_2604_19065.isAdmissibleStepsize_max`,
  `Papers.arxiv_2604_19065.isAdmissibleStepsize_half_four_two_thirds`: general and concrete
  numerical non-vacuity witnesses for `Papers.arxiv_2604_19065.IsAdmissibleStepsize`.
* `Papers.arxiv_2604_19065.stepsize_le_lam`,
  `Papers.arxiv_2604_19065.isRobbinsMonroStepSize_stepsize`: uniform upper bounds `β_t ≤ 1`,
  `β_t ≤ λ`, antitonicity, and the Robbins–Monro property.
* `Papers.arxiv_2604_19065.stepsize_sub_succ_le_half_sq`: one-step difference bound
  `β_t - β_{t+1} ≤ (1 / 2) * β_t ^ 2`.
* `Papers.arxiv_2604_19065.auxNoiseWeightSum`,
  `Papers.arxiv_2604_19065.auxNoiseWeightSum_eq_sum_prod`,
  `Papers.arxiv_2604_19065.auxNoiseWeightSum_le_two_mul`,
  `Papers.arxiv_2604_19065.auxNoiseWeightSum_le_two_mul_stepsize`,
  `Papers.arxiv_2604_19065.le_two_mul_of_rec_sq`: auxiliary noise-weight sum `S_t`, its
  closed-form product representation, and the inductive bound `S_t ≤ 2 * β_t`.
* `Papers.arxiv_2604_19065.div_mul_stepsize_le`, `Papers.arxiv_2604_19065.le_sum_stepsize`,
  `Papers.arxiv_2604_19065.div_sum_stepsize_le`, `Papers.arxiv_2604_19065.sum_stepsize_le`:
  cumulative stepsize lower and upper bounds.
* `Papers.arxiv_2604_19065.sum_mul_sum_Ico_sq_eq`,
  `Papers.arxiv_2604_19065.sum_stepsize_mul_sum_Ico_sq_le`,
  `Papers.arxiv_2604_19065.double_sum_div_sum_stepsize_le_of_lt_two_thirds`,
  `Papers.arxiv_2604_19065.double_sum_div_sum_stepsize_le_of_eq_two_thirds`,
  `Papers.arxiv_2604_19065.double_sum_div_sum_stepsize_le_of_two_thirds_lt`: double-sum swap
  identity and rate bounds across the three exponent regimes `b ∈ (1/2, 2/3)`, `b = 2/3`, and
  `b ∈ (2/3, 1)`.

## Source correspondence

* Assumption 3 (Section IV, lines 294–297) in `main_arXiv.tex`:
  `stepsize`, `IsAdmissibleStepsize`, `stepsize_le_one`, `stepsize_le_lam`, `antitone_stepsize`,
  `not_summable_stepsize`, `summable_sq_stepsize`, `isRobbinsMonroStepSize_stepsize`,
  `stepsize_sub_succ_le_half_sq`.
* Appendix A-B (lines 440–491) in `main_arXiv.tex`:
  `add_T₀_le_mul_succ`, `div_mul_stepsize_le`.
* Lemma 4 (Section V, lines 373–383; Appendix B-D, lines 686–799) in `main_arXiv.tex`:
  `auxNoiseWeightSum`, `auxNoiseWeightSum_eq_sum_prod`, `auxNoiseWeightSum_le_two_mul`,
  `auxNoiseWeightSum_le_two_mul_stepsize`, `le_two_mul_of_rec_sq`.
* Lemma 5 (Section V, lines 387–398; Appendix B-E, lines 801–863) in `main_arXiv.tex`:
  `le_sum_stepsize`, `div_sum_stepsize_le`, `sum_stepsize_le`, `sum_mul_sum_Ico_sq_eq`,
  `sum_stepsize_mul_sum_Ico_sq_le`, `sum_rpow_one_sub_three_mul_le_of_lt_two_thirds`,
  `sum_rpow_neg_one_le_two_mul_log`, `summable_rpow_one_sub_three_mul`,
  `sum_rpow_one_sub_three_mul_le_tsum`, `double_sum_div_sum_stepsize_le_of_lt_two_thirds`,
  `double_sum_div_sum_stepsize_le_of_eq_two_thirds`,
  `double_sum_div_sum_stepsize_le_of_two_thirds_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_19065

open Finset

/-! ### Stepsize schedule and admissibility condition -/

/-- Polynomial stepsize schedule `β_t = 1 / (t + T₀) ^ b` with shift `T₀ : ℝ` and decay exponent
`b : ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stepsize (T₀ b : ℝ) (t : ℕ) : ℝ :=
  1 / ((t : ℝ) + T₀) ^ b

/-- Definitional expansion of `stepsize`. -/
lemma stepsize_def (T₀ b : ℝ) (t : ℕ) :
    stepsize T₀ b t = 1 / ((t : ℝ) + T₀) ^ b :=
  rfl

@[simp, grind =]
lemma stepsize_apply (T₀ b : ℝ) (t : ℕ) :
    stepsize T₀ b t = 1 / ((t : ℝ) + T₀) ^ b :=
  rfl

/-- `stepsize T₀ b` coincides with `ProbabilityTheory.polyStepSize 1 T₀ b`. -/
lemma stepsize_eq_polyStepSize (T₀ b : ℝ) :
    stepsize T₀ b = ProbabilityTheory.polyStepSize 1 T₀ b := by
  ext t
  rw [stepsize_apply, ProbabilityTheory.polyStepSize_apply]

/-- For `0 ≤ T₀`, `stepsize T₀ b t` equals `((t : ℝ) + T₀) ^ (-b)`. -/
lemma stepsize_eq_rpow_neg {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (b : ℝ) (t : ℕ) :
    stepsize T₀ b t = ((t : ℝ) + T₀) ^ (-b) := by
  have hbase : 0 ≤ (t : ℝ) + T₀ := by positivity
  rw [stepsize_apply, one_div, Real.rpow_neg hbase]

/-- Admissibility predicate on the co-coercivity parameter `lam`, initial time shift `T₀`, and
stepsize exponent `b`:
`0 < lam`, `1 / 2 < b < 1`, and
`max 1 (max (lam ^ (-(1 / b))) ((2 * b) ^ (1 / (1 - b)))) ≤ T₀`. -/
@[nolint defsWithUnderscore]
def IsAdmissibleStepsize (lam T₀ b : ℝ) : Prop :=
  0 < lam ∧ 1 / 2 < b ∧ b < 1 ∧
    max 1 (max (lam ^ (-(1 / b))) ((2 * b) ^ (1 / (1 - b)))) ≤ T₀

/-- Definitional expansion of `IsAdmissibleStepsize`. -/
lemma isAdmissibleStepsize_def (lam T₀ b : ℝ) :
    IsAdmissibleStepsize lam T₀ b ↔
      0 < lam ∧ 1 / 2 < b ∧ b < 1 ∧
        max 1 (max (lam ^ (-(1 / b))) ((2 * b) ^ (1 / (1 - b)))) ≤ T₀ :=
  Iff.rfl

@[simp, grind =]
lemma isAdmissibleStepsize_iff {lam T₀ b : ℝ} :
    IsAdmissibleStepsize lam T₀ b ↔
      0 < lam ∧ 1 / 2 < b ∧ b < 1 ∧
        max 1 (max (lam ^ (-(1 / b))) ((2 * b) ^ (1 / (1 - b)))) ≤ T₀ :=
  Iff.rfl

namespace IsAdmissibleStepsize

/-- The co-coercivity parameter `lam` is strictly positive. -/
lemma lam_pos {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) : 0 < lam :=
  h.1

/-- The stepsize exponent `b` exceeds `1 / 2`. -/
lemma half_lt_b {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) : 1 / 2 < b :=
  h.2.1

/-- The stepsize exponent `b` is strictly less than `1`. -/
lemma b_lt_one {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) : b < 1 :=
  h.2.2.1

/-- The stepsize exponent `b` is strictly positive. -/
lemma b_pos {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) : 0 < b := by
  linarith [h.half_lt_b]

/-- The complement exponent `1 - b` is strictly positive. -/
lemma one_sub_b_pos {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) : 0 < 1 - b := by
  linarith [h.b_lt_one]

/-- The initial shift `T₀` is at least `1`. -/
lemma one_le_T₀ {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) : 1 ≤ T₀ :=
  le_trans (le_max_left _ _) h.2.2.2

/-- The initial shift `T₀` is strictly positive. -/
lemma T₀_pos {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) : 0 < T₀ :=
  lt_of_lt_of_le zero_lt_one h.one_le_T₀

/-- The initial shift `T₀` is nonnegative. -/
lemma T₀_nonneg {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) : 0 ≤ T₀ :=
  h.T₀_pos.le

/-- The initial shift `T₀` satisfies `lam ^ (-(1 / b)) ≤ T₀`. -/
lemma lam_inv_rpow_le_T₀ {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) :
    lam ^ (-(1 / b)) ≤ T₀ :=
  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h.2.2.2

/-- The initial shift `T₀` satisfies `(2 * b) ^ (1 / (1 - b)) ≤ T₀`. -/
lemma two_mul_b_rpow_le_T₀ {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) :
    (2 * b) ^ (1 / (1 - b)) ≤ T₀ :=
  le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h.2.2.2

end IsAdmissibleStepsize

/-- Top-level projection `0 < lam` from `IsAdmissibleStepsize lam T₀ b`. -/
lemma lam_pos {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) : 0 < lam :=
  h.lam_pos

/-- Top-level projection `1 / 2 < b` from `IsAdmissibleStepsize lam T₀ b`. -/
lemma half_lt_b {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) : 1 / 2 < b :=
  h.half_lt_b

/-- Top-level projection `b < 1` from `IsAdmissibleStepsize lam T₀ b`. -/
lemma b_lt_one {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) : b < 1 :=
  h.b_lt_one

/-- Top-level projection `0 < b` from `IsAdmissibleStepsize lam T₀ b`. -/
lemma b_pos {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) : 0 < b :=
  h.b_pos

/-- Top-level projection `0 < 1 - b` from `IsAdmissibleStepsize lam T₀ b`. -/
lemma one_sub_b_pos {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) : 0 < 1 - b :=
  h.one_sub_b_pos

/-- Top-level projection `1 ≤ T₀` from `IsAdmissibleStepsize lam T₀ b`. -/
lemma one_le_T₀ {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) : 1 ≤ T₀ :=
  h.one_le_T₀

/-- Top-level projection `lam ^ (-(1 / b)) ≤ T₀` from `IsAdmissibleStepsize lam T₀ b`. -/
lemma lam_inv_rpow_le_T₀ {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) :
    lam ^ (-(1 / b)) ≤ T₀ :=
  h.lam_inv_rpow_le_T₀

/-- Top-level projection `(2 * b) ^ (1 / (1 - b)) ≤ T₀` from `IsAdmissibleStepsize lam T₀ b`. -/
lemma two_mul_b_rpow_le_T₀ {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) :
    (2 * b) ^ (1 / (1 - b)) ≤ T₀ :=
  h.two_mul_b_rpow_le_T₀

/-- For any `0 < lam` and `b ∈ (1/2, 1)`, the threshold shift
`T₀ = max 1 (max (lam ^ (-(1 / b))) ((2 * b) ^ (1 / (1 - b))))` satisfies
`IsAdmissibleStepsize lam T₀ b`. -/
theorem isAdmissibleStepsize_max {lam b : ℝ} (hlam : 0 < lam) (hb0 : 1 / 2 < b) (hb1 : b < 1) :
    IsAdmissibleStepsize lam
      (max 1 (max (lam ^ (-(1 / b))) ((2 * b) ^ (1 / (1 - b))))) b :=
  ⟨hlam, hb0, hb1, le_rfl⟩

/-- Concrete numerical non-vacuity witness: `lam = 1 / 2`, `T₀ = 4`, and `b = 2 / 3` satisfy
`IsAdmissibleStepsize (1 / 2) 4 (2 / 3)`. -/
theorem isAdmissibleStepsize_half_four_two_thirds :
    IsAdmissibleStepsize (1 / 2) 4 (2 / 3) := by
  refine ⟨by norm_num, by norm_num, by norm_num, max_le (by norm_num) (max_le ?_ ?_)⟩
  · have hexp : -((1 : ℝ) / (2 / 3)) = -(3 / 2 : ℝ) := by norm_num
    rw [hexp, one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  · have hexp : (1 : ℝ) / (1 - 2 / 3) = ((3 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num

/-! ### Basic positivity, monotonicity, upper bounds, and Robbins–Monro properties -/

/-- For `0 < T₀`, every stepsize `stepsize T₀ b t` is strictly positive. -/
theorem stepsize_pos {T₀ : ℝ} (hT₀ : 0 < T₀) (b : ℝ) (t : ℕ) :
    0 < stepsize T₀ b t := by
  rw [stepsize_eq_polyStepSize]
  exact ProbabilityTheory.polyStepSize_pos one_pos hT₀ t

/-- For `0 < T₀`, every stepsize `stepsize T₀ b t` is nonnegative. -/
theorem stepsize_nonneg {T₀ : ℝ} (hT₀ : 0 < T₀) (b : ℝ) (t : ℕ) :
    0 ≤ stepsize T₀ b t :=
  (stepsize_pos hT₀ b t).le

/-- For `1 ≤ T₀` and `0 ≤ b`, `stepsize T₀ b t ≤ ((t : ℝ) + 1) ^ (-b)`. -/
theorem stepsize_le_inv_rpow_succ {T₀ b : ℝ} (hT₀ : 1 ≤ T₀) (hb : 0 ≤ b) (t : ℕ) :
    stepsize T₀ b t ≤ ((t : ℝ) + 1) ^ (-b) := by
  have ht1 : 0 < (t : ℝ) + 1 := by positivity
  rw [stepsize_apply, Real.rpow_neg ht1.le, one_div]
  exact inv_anti₀ (Real.rpow_pos_of_pos ht1 b)
    (Real.rpow_le_rpow ht1.le (by linarith) hb)

/-- For `1 ≤ T₀` and `0 ≤ b`, `stepsize T₀ b t ≤ 1` for all `t : ℕ`. -/
theorem stepsize_le_one {T₀ b : ℝ} (hT₀ : 1 ≤ T₀) (hb : 0 ≤ b) (t : ℕ) :
    stepsize T₀ b t ≤ 1 := by
  have h1 : 1 ≤ (t : ℝ) + T₀ := by
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  rw [stepsize_apply]
  exact div_le_one_of_le₀ (Real.one_le_rpow h1 hb) (by positivity)

/-- Under `IsAdmissibleStepsize lam T₀ b`, `stepsize T₀ b t ≤ lam` for all `t : ℕ`. -/
theorem stepsize_le_lam {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) (t : ℕ) :
    stepsize T₀ b t ≤ lam := by
  have hlam : 0 < lam := h.lam_pos
  have hb : 0 < b := h.b_pos
  have hT₀ : lam ^ (-(1 / b)) ≤ T₀ := h.lam_inv_rpow_le_T₀
  have htT₀ : lam ^ (-(1 / b)) ≤ (t : ℝ) + T₀ := by
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hpow : (lam ^ (-(1 / b))) ^ b ≤ ((t : ℝ) + T₀) ^ b :=
    Real.rpow_le_rpow (Real.rpow_nonneg hlam.le _) htT₀ hb.le
  have hpow_eq : (lam ^ (-(1 / b))) ^ b = lam⁻¹ := by
    rw [← Real.rpow_mul hlam.le, neg_mul, one_div_mul_cancel hb.ne', Real.rpow_neg_one]
  rw [hpow_eq] at hpow
  rw [stepsize_apply, one_div]
  have hinv := inv_anti₀ (inv_pos.mpr hlam) hpow
  rwa [inv_inv] at hinv

/-- For `0 < T₀` and `0 ≤ b`, `stepsize T₀ b` is antitone (non-increasing). -/
theorem antitone_stepsize {T₀ b : ℝ} (hT₀ : 0 < T₀) (hb : 0 ≤ b) :
    Antitone (stepsize T₀ b) := by
  rw [stepsize_eq_polyStepSize]
  exact ProbabilityTheory.polyStepSize_antitone zero_le_one hT₀ hb

/-- For `0 < T₀` and `b ≤ 1`, `stepsize T₀ b` is not summable in `ℝ`. -/
theorem not_summable_stepsize {T₀ b : ℝ} (hT₀ : 0 < T₀) (hb : b ≤ 1) :
    ¬ Summable (stepsize T₀ b) := by
  rw [stepsize_eq_polyStepSize, ProbabilityTheory.summable_polyStepSize_iff one_pos hT₀]
  exact not_lt.mpr hb

/-- For `0 < T₀` and `1 / 2 < b`, the squared stepsizes `t ↦ (stepsize T₀ b t) ^ 2` are summable
in `ℝ`. -/
theorem summable_sq_stepsize {T₀ b : ℝ} (hT₀ : 0 < T₀) (hb : 1 / 2 < b) :
    Summable (fun t ↦ (stepsize T₀ b t) ^ 2) := by
  have heq : (fun t ↦ (stepsize T₀ b t) ^ 2) = ProbabilityTheory.polyStepSize 1 T₀ (2 * b) := by
    ext t
    have hbase : 0 ≤ (t : ℝ) + T₀ := by positivity
    rw [stepsize_apply, ProbabilityTheory.polyStepSize_apply, div_pow, one_pow,
      mul_comm 2 b, Real.rpow_mul hbase b 2, Real.rpow_two]
  rw [heq, ProbabilityTheory.summable_polyStepSize_iff one_pos hT₀]
  linarith

/-- For `0 < T₀`, `1 / 2 < b`, and `b ≤ 1`, `stepsize T₀ b` is a Robbins–Monro step-size
schedule. -/
theorem isRobbinsMonroStepSize_stepsize {T₀ b : ℝ} (hT₀ : 0 < T₀) (hb0 : 1 / 2 < b)
    (hb1 : b ≤ 1) :
    ProbabilityTheory.IsRobbinsMonroStepSize (stepsize T₀ b) := by
  rw [stepsize_eq_polyStepSize,
    ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_iff one_pos hT₀]
  exact ⟨hb0, hb1⟩

namespace IsAdmissibleStepsize

/-- Under `IsAdmissibleStepsize lam T₀ b`, `0 < stepsize T₀ b t`. -/
lemma stepsize_pos {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) (t : ℕ) :
    0 < Papers.arxiv_2604_19065.stepsize T₀ b t :=
  Papers.arxiv_2604_19065.stepsize_pos h.T₀_pos b t

/-- Under `IsAdmissibleStepsize lam T₀ b`, `0 ≤ stepsize T₀ b t`. -/
lemma stepsize_nonneg {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) (t : ℕ) :
    0 ≤ Papers.arxiv_2604_19065.stepsize T₀ b t :=
  Papers.arxiv_2604_19065.stepsize_nonneg h.T₀_pos b t

/-- Under `IsAdmissibleStepsize lam T₀ b`, `stepsize T₀ b t ≤ ((t : ℝ) + 1) ^ (-b)`. -/
lemma stepsize_le_inv_rpow_succ {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) (t : ℕ) :
    Papers.arxiv_2604_19065.stepsize T₀ b t ≤ ((t : ℝ) + 1) ^ (-b) :=
  Papers.arxiv_2604_19065.stepsize_le_inv_rpow_succ h.one_le_T₀ h.b_pos.le t

/-- Under `IsAdmissibleStepsize lam T₀ b`, `stepsize T₀ b t ≤ 1`. -/
lemma stepsize_le_one {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) (t : ℕ) :
    Papers.arxiv_2604_19065.stepsize T₀ b t ≤ 1 :=
  Papers.arxiv_2604_19065.stepsize_le_one h.one_le_T₀ h.b_pos.le t

/-- Under `IsAdmissibleStepsize lam T₀ b`, `stepsize T₀ b t ≤ lam`. -/
lemma stepsize_le_lam {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) (t : ℕ) :
    Papers.arxiv_2604_19065.stepsize T₀ b t ≤ lam :=
  Papers.arxiv_2604_19065.stepsize_le_lam h t

/-- Under `IsAdmissibleStepsize lam T₀ b`, `stepsize T₀ b` is antitone. -/
lemma antitone_stepsize {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) :
    Antitone (Papers.arxiv_2604_19065.stepsize T₀ b) :=
  Papers.arxiv_2604_19065.antitone_stepsize h.T₀_pos h.b_pos.le

/-- Under `IsAdmissibleStepsize lam T₀ b`, `stepsize T₀ b` is not summable. -/
lemma not_summable_stepsize {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) :
    ¬ Summable (Papers.arxiv_2604_19065.stepsize T₀ b) :=
  Papers.arxiv_2604_19065.not_summable_stepsize h.T₀_pos h.b_lt_one.le

/-- Under `IsAdmissibleStepsize lam T₀ b`, `t ↦ (stepsize T₀ b t) ^ 2` is summable. -/
lemma summable_sq_stepsize {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) :
    Summable (fun t ↦ (Papers.arxiv_2604_19065.stepsize T₀ b t) ^ 2) :=
  Papers.arxiv_2604_19065.summable_sq_stepsize h.T₀_pos h.half_lt_b

/-- Under `IsAdmissibleStepsize lam T₀ b`, `stepsize T₀ b` is a Robbins–Monro step-size
schedule. -/
lemma isRobbinsMonroStepSize_stepsize {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) :
    ProbabilityTheory.IsRobbinsMonroStepSize (Papers.arxiv_2604_19065.stepsize T₀ b) :=
  Papers.arxiv_2604_19065.isRobbinsMonroStepSize_stepsize h.T₀_pos h.half_lt_b h.b_lt_one.le

end IsAdmissibleStepsize

/-! ### One-step difference bound and auxiliary noise-weight sum `S_t ≤ 2 β_t` -/

/-- Mean-value upper bound for `x ↦ x ^ (-b)`: for `0 < x` and `0 < b`,
`x ^ (-b) - (x + 1) ^ (-b) ≤ b * x ^ (-b - 1)`. -/
private lemma rpow_neg_sub_rpow_neg_add_one_le {x b : ℝ} (hx : 0 < x) (hb : 0 < b) :
    x ^ (-b) - (x + 1) ^ (-b) ≤ b * x ^ (-b - 1) := by
  have hlt : x < x + 1 := lt_add_of_pos_right x zero_lt_one
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (-b)) (Set.Icc x (x + 1)) := by
    intro u hu
    have hu_ne : u ≠ 0 := (lt_of_lt_of_le hx hu.1).ne'
    exact (Real.continuousAt_rpow_const u (-b) (Or.inl hu_ne)).continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioo x (x + 1),
      HasDerivAt (fun u : ℝ ↦ u ^ (-b)) (-b * u ^ (-b - 1)) u := by
    intro u hu
    exact Real.hasDerivAt_rpow_const (Or.inl (hx.trans hu.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (-b))
    (fun u : ℝ ↦ -b * u ^ (-b - 1)) hlt hcont hderiv
  rw [add_sub_cancel_left, div_one] at hslope
  have hsub : x ^ (-b) - (x + 1) ^ (-b) = b * c ^ (-b - 1) := by linarith
  rw [hsub]
  have hc_le : c ^ (-b - 1) ≤ x ^ (-b - 1) :=
    Real.rpow_le_rpow_of_nonpos hx hc.1.le (by linarith)
  exact mul_le_mul_of_nonneg_left hc_le hb.le

/-- Under `IsAdmissibleStepsize lam T₀ b`, the one-step decrease of `stepsize T₀ b` satisfies
`stepsize T₀ b t - stepsize T₀ b (t + 1) ≤ (1 / 2) * (stepsize T₀ b t) ^ 2` for all `t : ℕ`. -/
theorem stepsize_sub_succ_le_half_sq {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b) (t : ℕ) :
    stepsize T₀ b t - stepsize T₀ b (t + 1) ≤ (1 / 2) * (stepsize T₀ b t) ^ 2 := by
  have hb : 0 < b := h.b_pos
  have h1b : 0 < 1 - b := h.one_sub_b_pos
  have hT₀ : 0 < T₀ := h.T₀_pos
  let x : ℝ := (t : ℝ) + T₀
  have hx : 0 < x := by dsimp [x]; positivity
  have hstep_t : stepsize T₀ b t = x ^ (-b) := stepsize_eq_rpow_neg hT₀.le b t
  have hstep_succ : stepsize T₀ b (t + 1) = (x + 1) ^ (-b) := by
    rw [stepsize_eq_rpow_neg hT₀.le b (t + 1)]
    dsimp [x]
    push_cast
    ring_nf
  have hmvt : stepsize T₀ b t - stepsize T₀ b (t + 1) ≤ b * x ^ (-b - 1) := by
    rw [hstep_t, hstep_succ]
    exact rpow_neg_sub_rpow_neg_add_one_le hx hb
  have h2b_le_T₀ : 2 * b ≤ T₀ ^ (1 - b) := by
    have hpow := Real.rpow_le_rpow (by positivity) h.two_mul_b_rpow_le_T₀ h1b.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1b.ne', Real.rpow_one] at hpow
  have hT₀_le_x : T₀ ^ (1 - b) ≤ x ^ (1 - b) := by
    refine Real.rpow_le_rpow hT₀.le ?_ h1b.le
    dsimp [x]
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have h2b_le_x : 2 * b ≤ x ^ (1 - b) := h2b_le_T₀.trans hT₀_le_x
  have hsplit : x ^ (-b - 1) * x ^ (1 - b) = (stepsize T₀ b t) ^ 2 := by
    rw [hstep_t, ← Real.rpow_add hx, ← Real.rpow_two, ← Real.rpow_mul hx.le]
    congr 1
    ring
  have hprod : (2 * b) * x ^ (-b - 1) ≤ (stepsize T₀ b t) ^ 2 := by
    calc
      (2 * b) * x ^ (-b - 1) ≤ x ^ (1 - b) * x ^ (-b - 1) :=
        mul_le_mul_of_nonneg_right h2b_le_x (Real.rpow_nonneg hx.le _)
      _ = x ^ (-b - 1) * x ^ (1 - b) := mul_comm _ _
      _ = (stepsize T₀ b t) ^ 2 := hsplit
  linarith

/-- Auxiliary noise-weight sum `S_t` defined recursively by `S_0 = 0` and
`S_{t+1} = (1 - β_t) S_t + β_t^2`. -/
@[expose, nolint defsWithUnderscore]
def auxNoiseWeightSum (β : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 - β t) * auxNoiseWeightSum β t + (β t) ^ 2

@[simp, grind =]
lemma auxNoiseWeightSum_zero (β : ℕ → ℝ) :
    auxNoiseWeightSum β 0 = 0 :=
  rfl

@[simp, grind =]
lemma auxNoiseWeightSum_succ (β : ℕ → ℝ) (t : ℕ) :
    auxNoiseWeightSum β (t + 1) = (1 - β t) * auxNoiseWeightSum β t + (β t) ^ 2 :=
  rfl

/-- Closed-form sum-of-products representation
`S_t = ∑_{i=0}^{t-1} β_i^2 ∏_{j=i+1}^{t-1} (1 - β_j)` for `auxNoiseWeightSum`. -/
theorem auxNoiseWeightSum_eq_sum_prod (β : ℕ → ℝ) (t : ℕ) :
    auxNoiseWeightSum β t =
      ∑ i ∈ Finset.range t, (β i) ^ 2 * ∏ j ∈ Finset.Ico (i + 1) t, (1 - β j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [auxNoiseWeightSum_succ, ih, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty,
      mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hit : i + 1 ≤ t := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    rw [Finset.prod_Ico_succ_top hit]
    ring

/-- If `β_t ≤ 1` for all `t`, then `0 ≤ auxNoiseWeightSum β t` for all `t : ℕ`. -/
theorem auxNoiseWeightSum_nonneg {β : ℕ → ℝ} (hβ1 : ∀ t, β t ≤ 1) (t : ℕ) :
    0 ≤ auxNoiseWeightSum β t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [auxNoiseWeightSum_succ]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hβ1 t)) ih) (sq_nonneg (β t))

/-- For any sequence `β : ℕ → ℝ` satisfying `0 ≤ β_t ≤ 1` and
`β_t - β_{t+1} ≤ (1 / 2) * β_t ^ 2` for all `t : ℕ`, the auxiliary noise-weight sum satisfies
`auxNoiseWeightSum β t ≤ 2 * β t` for all `t : ℕ`. -/
theorem auxNoiseWeightSum_le_two_mul {β : ℕ → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    (hdiff : ∀ t, β t - β (t + 1) ≤ (1 / 2) * (β t) ^ 2) (t : ℕ) :
    auxNoiseWeightSum β t ≤ 2 * β t := by
  induction t with
  | zero =>
    rw [auxNoiseWeightSum_zero]
    linarith [hβ0 0]
  | succ t ih =>
    rw [auxNoiseWeightSum_succ]
    have hmul : (1 - β t) * auxNoiseWeightSum β t ≤ (1 - β t) * (2 * β t) :=
      mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hβ1 t))
    linarith [hdiff t]

/-- Under `IsAdmissibleStepsize lam T₀ b`, the auxiliary noise-weight sum for `stepsize T₀ b`
satisfies `auxNoiseWeightSum (stepsize T₀ b) t ≤ 2 * stepsize T₀ b t` for all `t : ℕ`. -/
theorem auxNoiseWeightSum_le_two_mul_stepsize {lam T₀ b : ℝ} (h : IsAdmissibleStepsize lam T₀ b)
    (t : ℕ) :
    auxNoiseWeightSum (stepsize T₀ b) t ≤ 2 * stepsize T₀ b t :=
  auxNoiseWeightSum_le_two_mul h.stepsize_nonneg h.stepsize_le_one
    (stepsize_sub_succ_le_half_sq h) t

/-- If `u : ℕ → ℝ` satisfies `u 0 = 0` and `u (t + 1) ≤ (1 - β t) * u t + D * (β t) ^ 2` for all
`t : ℕ`, where `0 ≤ D`, `0 ≤ β t ≤ 1`, and `β t - β (t + 1) ≤ (1 / 2) * (β t) ^ 2`, then
`u t ≤ (2 * D) * β t` for all `t : ℕ`. -/
theorem le_two_mul_of_rec_sq {u β : ℕ → ℝ} {D : ℝ} (hu0 : u 0 = 0)
    (hrec : ∀ t, u (t + 1) ≤ (1 - β t) * u t + D * (β t) ^ 2) (hD : 0 ≤ D)
    (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    (hdiff : ∀ t, β t - β (t + 1) ≤ (1 / 2) * (β t) ^ 2) (t : ℕ) :
    u t ≤ (2 * D) * β t := by
  induction t with
  | zero =>
    rw [hu0]
    exact mul_nonneg (by positivity) (hβ0 0)
  | succ t ih =>
    have hmul : (1 - β t) * u t ≤ (1 - β t) * ((2 * D) * β t) :=
      mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hβ1 t))
    have hstep : D * (β t - β (t + 1)) ≤ D * ((1 / 2) * (β t) ^ 2) :=
      mul_le_mul_of_nonneg_left (hdiff t) hD
    linarith [hrec t]

/-- Specialization of `le_two_mul_of_rec_sq` to `stepsize T₀ b` under
`IsAdmissibleStepsize lam T₀ b`. -/
theorem le_two_mul_stepsize_of_rec_sq {lam T₀ b D : ℝ} (h : IsAdmissibleStepsize lam T₀ b)
    {u : ℕ → ℝ} (hu0 : u 0 = 0)
    (hrec : ∀ t, u (t + 1) ≤ (1 - stepsize T₀ b t) * u t + D * (stepsize T₀ b t) ^ 2)
    (hD : 0 ≤ D) (t : ℕ) :
    u t ≤ (2 * D) * stepsize T₀ b t :=
  le_two_mul_of_rec_sq hu0 hrec hD h.stepsize_nonneg h.stepsize_le_one
    (stepsize_sub_succ_le_half_sq h) t

/-! ### Cumulative stepsize lower and upper bounds -/

/-- For `1 ≤ T₀` and `t : ℕ`, `(t : ℝ) + T₀ ≤ T₀ * ((t : ℝ) + 1)`. -/
theorem add_T₀_le_mul_succ {T₀ : ℝ} (hT₀ : 1 ≤ T₀) (t : ℕ) :
    (t : ℝ) + T₀ ≤ T₀ * ((t : ℝ) + 1) := by
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith

/-- For `1 ≤ T₀`, `0 ≤ b`, and `0 ≤ Γ`,
`Γ / (((t : ℝ) + 1) * stepsize T₀ b t) ≤ Γ * T₀ ^ b / ((t : ℝ) + 1) ^ (1 - b)`. -/
theorem div_mul_stepsize_le {T₀ b Γ : ℝ} (hT₀ : 1 ≤ T₀) (hb : 0 ≤ b) (hΓ : 0 ≤ Γ) (t : ℕ) :
    Γ / (((t : ℝ) + 1) * stepsize T₀ b t) ≤ Γ * T₀ ^ b / ((t : ℝ) + 1) ^ (1 - b) := by
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one hT₀
  have ht1 : 0 < (t : ℝ) + 1 := by positivity
  have htT₀ : 0 < (t : ℝ) + T₀ := by positivity
  have hpow_le : ((t : ℝ) + T₀) ^ b ≤ T₀ ^ b * ((t : ℝ) + 1) ^ b := by
    calc
      ((t : ℝ) + T₀) ^ b ≤ (T₀ * ((t : ℝ) + 1)) ^ b :=
        Real.rpow_le_rpow htT₀.le (add_T₀_le_mul_succ hT₀ t) hb
      _ = T₀ ^ b * ((t : ℝ) + 1) ^ b := Real.mul_rpow hT₀_pos.le ht1.le
  have hsplit : ((t : ℝ) + 1) ^ b * ((t : ℝ) + 1) ^ (1 - b) = (t : ℝ) + 1 := by
    rw [← Real.rpow_add ht1, add_sub_cancel, Real.rpow_one]
  have hrew1 : Γ / (((t : ℝ) + 1) * stepsize T₀ b t) =
      Γ * ((t : ℝ) + T₀) ^ b / ((t : ℝ) + 1) := by
    rw [stepsize_apply, mul_one_div, div_div_eq_mul_div]
  have hrew2 : Γ * (T₀ ^ b * ((t : ℝ) + 1) ^ b) / ((t : ℝ) + 1) =
      Γ * T₀ ^ b / ((t : ℝ) + 1) ^ (1 - b) := by
    have hpos_b : ((t : ℝ) + 1) ^ b ≠ 0 := (Real.rpow_pos_of_pos ht1 b).ne'
    have hpos_1b : ((t : ℝ) + 1) ^ (1 - b) ≠ 0 := (Real.rpow_pos_of_pos ht1 (1 - b)).ne'
    calc
      Γ * (T₀ ^ b * ((t : ℝ) + 1) ^ b) / ((t : ℝ) + 1)
        = (Γ * T₀ ^ b) *
            (((t : ℝ) + 1) ^ b / (((t : ℝ) + 1) ^ b * ((t : ℝ) + 1) ^ (1 - b))) := by
          rw [hsplit]
          ring
      _ = Γ * T₀ ^ b / ((t : ℝ) + 1) ^ (1 - b) := by
          field_simp [hpos_b, hpos_1b]
  rw [hrew1, ← hrew2]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hΓ) ht1.le

/-- Because `stepsize T₀ b` is non-increasing for `0 < T₀` and `0 ≤ b`, the cumulative stepsize sum
satisfies `((t : ℝ) + 1) * stepsize T₀ b t ≤ ∑ i ∈ Finset.range (t + 1), stepsize T₀ b i`. -/
theorem le_sum_stepsize {T₀ b : ℝ} (hT₀ : 0 < T₀) (hb : 0 ≤ b) (t : ℕ) :
    ((t : ℝ) + 1) * stepsize T₀ b t ≤ ∑ i ∈ Finset.range (t + 1), stepsize T₀ b i := by
  have hant := antitone_stepsize hT₀ hb
  calc
    ((t : ℝ) + 1) * stepsize T₀ b t
      = ∑ _i ∈ Finset.range (t + 1), stepsize T₀ b t := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ ∑ i ∈ Finset.range (t + 1), stepsize T₀ b i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact hant (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

/-- For `1 ≤ T₀`, `0 ≤ b`, and `0 ≤ Γ`,
`Γ / (∑ i ∈ Finset.range (t + 1), stepsize T₀ b i) ≤ Γ * T₀ ^ b / ((t : ℝ) + 1) ^ (1 - b)`. -/
theorem div_sum_stepsize_le {T₀ b Γ : ℝ} (hT₀ : 1 ≤ T₀) (hb : 0 ≤ b) (hΓ : 0 ≤ Γ) (t : ℕ) :
    Γ / (∑ i ∈ Finset.range (t + 1), stepsize T₀ b i) ≤ Γ * T₀ ^ b / ((t : ℝ) + 1) ^ (1 - b) := by
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one hT₀
  have hpos : 0 < ((t : ℝ) + 1) * stepsize T₀ b t :=
    mul_pos (by positivity) (stepsize_pos hT₀_pos b t)
  calc
    Γ / (∑ i ∈ Finset.range (t + 1), stepsize T₀ b i)
      ≤ Γ / (((t : ℝ) + 1) * stepsize T₀ b t) :=
        div_le_div_of_nonneg_left hΓ hpos (le_sum_stepsize hT₀_pos hb t)
    _ ≤ Γ * T₀ ^ b / ((t : ℝ) + 1) ^ (1 - b) := div_mul_stepsize_le hT₀ hb hΓ t

/-- Concave power increment lower bound: for `0 < p ≤ 1` and `0 ≤ x`,
`p * (x + 1) ^ (p - 1) ≤ (x + 1) ^ p - x ^ p`. -/
private lemma mul_rpow_sub_one_le_rpow_add_one_sub_rpow {p x : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hx : 0 ≤ x) :
    p * (x + 1) ^ (p - 1) ≤ (x + 1) ^ p - x ^ p := by
  have hlt : x < x + 1 := lt_add_of_pos_right x zero_lt_one
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ p) (Set.Icc x (x + 1)) :=
    (Real.continuous_rpow_const hp0.le).continuousOn
  have hderiv : ∀ u ∈ Set.Ioo x (x + 1),
      HasDerivAt (fun u : ℝ ↦ u ^ p) (p * u ^ (p - 1)) u := by
    intro u hu
    exact Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hx hu.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ p)
    (fun u : ℝ ↦ p * u ^ (p - 1)) hlt hcont hderiv
  rw [add_sub_cancel_left, div_one] at hslope
  rw [← hslope]
  have hc_pos : 0 < c := lt_of_le_of_lt hx hc.1
  have hpow : (x + 1) ^ (p - 1) ≤ c ^ (p - 1) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
  exact mul_le_mul_of_nonneg_left hpow hp0.le

/-- Telescoping upper bound on `∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (p - 1)` for `0 < p ≤ 1`:
`∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (p - 1) ≤ (n : ℝ) ^ p / p`. -/
private lemma sum_rpow_sub_one_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (p - 1) ≤ (n : ℝ) ^ p / p := by
  have hterm : ∀ j : ℕ, ((j : ℝ) + 1) ^ (p - 1) ≤ (((j : ℝ) + 1) ^ p - (j : ℝ) ^ p) / p := by
    intro j
    rw [le_div_iff₀' hp0]
    exact mul_rpow_sub_one_le_rpow_add_one_sub_rpow hp0 hp1 (Nat.cast_nonneg j)
  calc
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (p - 1)
      ≤ ∑ j ∈ Finset.range n, (((j : ℝ) + 1) ^ p - (j : ℝ) ^ p) / p :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (∑ j ∈ Finset.range n, (((j + 1 : ℕ) : ℝ) ^ p - (j : ℝ) ^ p)) / p := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast
        rfl
    _ = ((n : ℝ) ^ p - (0 : ℝ) ^ p) / p := by
        rw [Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ p)]
        simp
    _ = (n : ℝ) ^ p / p := by
        rw [Real.zero_rpow hp0.ne', sub_zero]

/-- For `1 ≤ T₀` and `b ∈ (0, 1)`, the cumulative stepsize sum satisfies
`∑ i ∈ Finset.range (j + 1), stepsize T₀ b i ≤ ((j : ℝ) + 1) ^ (1 - b) / (1 - b)` for all
`j : ℕ`. -/
theorem sum_stepsize_le {T₀ b : ℝ} (hT₀ : 1 ≤ T₀) (hb0 : 0 < b) (hb1 : b < 1) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), stepsize T₀ b i ≤ ((j : ℝ) + 1) ^ (1 - b) / (1 - b) := by
  have hp0 : 0 < 1 - b := sub_pos.mpr hb1
  have hp1 : 1 - b ≤ 1 := by linarith
  calc
    ∑ i ∈ Finset.range (j + 1), stepsize T₀ b i
      ≤ ∑ i ∈ Finset.range (j + 1), ((i : ℝ) + 1) ^ (-b) :=
        Finset.sum_le_sum fun i _ ↦ stepsize_le_inv_rpow_succ hT₀ hb0.le i
    _ = ∑ i ∈ Finset.range (j + 1), ((i : ℝ) + 1) ^ ((1 - b) - 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring_nf
    _ ≤ ((j + 1 : ℕ) : ℝ) ^ (1 - b) / (1 - b) := sum_rpow_sub_one_le hp0 hp1 (j + 1)
    _ = ((j : ℝ) + 1) ^ (1 - b) / (1 - b) := by push_cast; rfl

/-! ### Double-sum swap identity and rate bounds across the three exponent regimes -/

/-- Summation order swap for any scalar sequence `β : ℕ → ℝ`:
`∑ i ∈ Finset.range t, β i * (∑ j ∈ Finset.Ico i t, (β j) ^ 2) =
  ∑ j ∈ Finset.range t, (∑ i ∈ Finset.range (j + 1), β i) * (β j) ^ 2`. -/
theorem sum_mul_sum_Ico_sq_eq (β : ℕ → ℝ) (t : ℕ) :
    ∑ i ∈ Finset.range t, β i * (∑ j ∈ Finset.Ico i t, (β j) ^ 2) =
      ∑ j ∈ Finset.range t, (∑ i ∈ Finset.range (j + 1), β i) * (β j) ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.Ico_succ_singleton, Finset.sum_singleton]
    have hsplit :
        ∑ i ∈ Finset.range t, β i * (∑ j ∈ Finset.Ico i (t + 1), (β j) ^ 2) =
          (∑ i ∈ Finset.range t, β i * (∑ j ∈ Finset.Ico i t, (β j) ^ 2)) +
            (∑ i ∈ Finset.range t, β i) * (β t) ^ 2 := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hit : i ≤ t := Nat.le_of_lt (Finset.mem_range.mp hi)
      rw [Finset.sum_Ico_succ_top hit, mul_add]
    rw [hsplit, ih, Finset.sum_range_succ (fun j ↦ (∑ i ∈ Finset.range (j + 1), β i) * (β j) ^ 2),
      Finset.sum_range_succ β t]
    ring

/-- For `1 ≤ T₀` and `b ∈ (0, 1)`, the double stepsize sum satisfies
`∑ i ∈ Finset.range t, stepsize T₀ b i * (∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) ≤
  (1 / (1 - b)) * ∑ j ∈ Finset.range t, ((j : ℝ) + 1) ^ (1 - 3 * b)`. -/
theorem sum_stepsize_mul_sum_Ico_sq_le {T₀ b : ℝ} (hT₀ : 1 ≤ T₀) (hb0 : 0 < b) (hb1 : b < 1)
    (t : ℕ) :
    ∑ i ∈ Finset.range t, stepsize T₀ b i * (∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) ≤
      (1 / (1 - b)) * ∑ j ∈ Finset.range t, ((j : ℝ) + 1) ^ (1 - 3 * b) := by
  rw [sum_mul_sum_Ico_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj1 : 0 < (j : ℝ) + 1 := by positivity
  have hsum_j := sum_stepsize_le hT₀ hb0 hb1 j
  have hsq_j : (stepsize T₀ b j) ^ 2 ≤ ((j : ℝ) + 1) ^ (-2 * b) := by
    have hle := stepsize_le_inv_rpow_succ hT₀ hb0.le j
    have hnn := stepsize_nonneg (lt_of_lt_of_le zero_lt_one hT₀) b j
    calc
      (stepsize T₀ b j) ^ 2 ≤ (((j : ℝ) + 1) ^ (-b)) ^ 2 :=
        pow_le_pow_left₀ hnn hle 2
      _ = ((j : ℝ) + 1) ^ (-2 * b) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hj1.le]
        ring_nf
  calc
    (∑ i ∈ Finset.range (j + 1), stepsize T₀ b i) * (stepsize T₀ b j) ^ 2
      ≤ (((j : ℝ) + 1) ^ (1 - b) / (1 - b)) * ((j : ℝ) + 1) ^ (-2 * b) :=
        mul_le_mul hsum_j hsq_j (sq_nonneg _)
          (div_nonneg (Real.rpow_nonneg hj1.le _) (sub_pos.mpr hb1).le)
    _ = (1 / (1 - b)) * (((j : ℝ) + 1) ^ (1 - b) * ((j : ℝ) + 1) ^ (-2 * b)) := by ring
    _ = (1 / (1 - b)) * ((j : ℝ) + 1) ^ (1 - 3 * b) := by
        rw [← Real.rpow_add hj1]
        ring_nf

/-- Regime 1 (`1 / 2 < b < 2 / 3`):
`∑ j ∈ Finset.range t, ((j : ℝ) + 1) ^ (1 - 3 * b) ≤ ((t : ℝ) + 1) ^ (2 - 3 * b) / (2 - 3 * b)`. -/
theorem sum_rpow_one_sub_three_mul_le_of_lt_two_thirds {b : ℝ} (hb0 : 1 / 2 < b) (hb1 : b < 2 / 3)
    (t : ℕ) :
    ∑ j ∈ Finset.range t, ((j : ℝ) + 1) ^ (1 - 3 * b) ≤
      ((t : ℝ) + 1) ^ (2 - 3 * b) / (2 - 3 * b) := by
  have hp0 : 0 < 2 - 3 * b := by linarith
  have hp1 : 2 - 3 * b ≤ 1 := by linarith
  calc
    ∑ j ∈ Finset.range t, ((j : ℝ) + 1) ^ (1 - 3 * b)
      = ∑ j ∈ Finset.range t, ((j : ℝ) + 1) ^ ((2 - 3 * b) - 1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring_nf
    _ ≤ (t : ℝ) ^ (2 - 3 * b) / (2 - 3 * b) := sum_rpow_sub_one_le hp0 hp1 t
    _ ≤ ((t : ℝ) + 1) ^ (2 - 3 * b) / (2 - 3 * b) :=
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (Nat.cast_nonneg t) (by linarith) hp0.le) hp0.le

/-- Regime 2 (`b = 2 / 3`): for all `t : ℕ`,
`∑ j ∈ Finset.range t, ((j : ℝ) + 1) ^ (-1 : ℝ) ≤ 2 * Real.log ((t : ℝ) + 1)`. -/
theorem sum_rpow_neg_one_le_two_mul_log (t : ℕ) :
    ∑ j ∈ Finset.range t, ((j : ℝ) + 1) ^ (-1 : ℝ) ≤ 2 * Real.log ((t : ℝ) + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have ht1 : 0 < (t : ℝ) + 1 := by positivity
    have ht2 : 0 < (t : ℝ) + 2 := by positivity
    have hlog_step : 1 / ((t : ℝ) + 2) ≤ Real.log ((t : ℝ) + 2) - Real.log ((t : ℝ) + 1) := by
      have hle := Real.log_le_sub_one_of_pos (div_pos ht1 ht2)
      rw [Real.log_div ht1.ne' ht2.ne'] at hle
      have hsub : ((t : ℝ) + 1) / ((t : ℝ) + 2) - 1 = -(1 / ((t : ℝ) + 2)) := by
        field_simp [ht2.ne']
        ring
      linarith
    have hinv_le : ((t : ℝ) + 1) ^ (-1 : ℝ) ≤ 2 * (1 / ((t : ℝ) + 2)) := by
      rw [Real.rpow_neg_one, ← one_div, mul_one_div]
      rw [div_le_div_iff₀ ht1 ht2]
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      linarith
    have hcast : ((t + 1 : ℕ) : ℝ) + 1 = (t : ℝ) + 2 := by
      push_cast
      ring
    rw [hcast]
    linarith

/-- Regime 2 (`b = 2 / 3`): when `b = 2 / 3`,
`∑ j ∈ Finset.range t, ((j : ℝ) + 1) ^ (1 - 3 * b) ≤ 2 * Real.log ((t : ℝ) + 1)`. -/
theorem sum_rpow_one_sub_three_mul_le_of_eq_two_thirds {b : ℝ} (hb : b = 2 / 3) (t : ℕ) :
    ∑ j ∈ Finset.range t, ((j : ℝ) + 1) ^ (1 - 3 * b) ≤ 2 * Real.log ((t : ℝ) + 1) := by
  have hexp : 1 - 3 * b = -1 := by linarith
  rw [hexp]
  exact sum_rpow_neg_one_le_two_mul_log t

/-- Regime 3 (`2 / 3 < b`): the series `j ↦ ((j : ℝ) + 1) ^ (1 - 3 * b)` is summable in `ℝ`. -/
theorem summable_rpow_one_sub_three_mul {b : ℝ} (hb : 2 / 3 < b) :
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ (1 - 3 * b)) := by
  have heq :
      (fun j : ℕ ↦ ((j : ℝ) + 1) ^ (1 - 3 * b)) =
        ProbabilityTheory.polyStepSize 1 1 (3 * b - 1) := by
    ext j
    have hj1 : 0 ≤ (j : ℝ) + 1 := by positivity
    rw [ProbabilityTheory.polyStepSize_apply, one_div, ← Real.rpow_neg hj1]
    congr 1
    ring
  rw [heq, ProbabilityTheory.summable_polyStepSize_iff one_pos one_pos]
  linarith

/-- Regime 3 (`2 / 3 < b`): for all `t : ℕ`,
`∑ j ∈ Finset.range t, ((j : ℝ) + 1) ^ (1 - 3 * b) ≤ ∑' j : ℕ, ((j : ℝ) + 1) ^ (1 - 3 * b)`. -/
theorem sum_rpow_one_sub_three_mul_le_tsum {b : ℝ} (hb : 2 / 3 < b) (t : ℕ) :
    ∑ j ∈ Finset.range t, ((j : ℝ) + 1) ^ (1 - 3 * b) ≤
      ∑' j : ℕ, ((j : ℝ) + 1) ^ (1 - 3 * b) :=
  (summable_rpow_one_sub_three_mul hb).sum_le_tsum (Finset.range t) fun j _ ↦
    Real.rpow_nonneg (by positivity) _

/-- Double-sum ratio bound in Regime 1 (`1 / 2 < b < 2 / 3`): for `1 ≤ T₀`,
`(∑ i ∈ Finset.range t, stepsize T₀ b i * ∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) /
  (∑ i ∈ Finset.range (t + 1), stepsize T₀ b i) ≤
  T₀ ^ b / ((1 - b) * (2 - 3 * b)) / ((t : ℝ) + 1) ^ (2 * b - 1)`. -/
theorem double_sum_div_sum_stepsize_le_of_lt_two_thirds {T₀ b : ℝ} (hT₀ : 1 ≤ T₀)
    (hb0 : 1 / 2 < b) (hb1 : b < 2 / 3) (t : ℕ) :
    (∑ i ∈ Finset.range t, stepsize T₀ b i * ∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) /
        (∑ i ∈ Finset.range (t + 1), stepsize T₀ b i) ≤
      T₀ ^ b / ((1 - b) * (2 - 3 * b)) / ((t : ℝ) + 1) ^ (2 * b - 1) := by
  have hb_pos : 0 < b := by linarith
  have hb_lt1 : b < 1 := by linarith
  have h1b : 0 < 1 - b := by linarith
  have h23b : 0 < 2 - 3 * b := by linarith
  have ht1 : 0 < (t : ℝ) + 1 := by positivity
  have hnum_le :
      ∑ i ∈ Finset.range t, stepsize T₀ b i * ∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2 ≤
        ((t : ℝ) + 1) ^ (2 - 3 * b) / ((1 - b) * (2 - 3 * b)) := by
    calc
      ∑ i ∈ Finset.range t, stepsize T₀ b i * ∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2
        ≤ (1 / (1 - b)) * ∑ j ∈ Finset.range t, ((j : ℝ) + 1) ^ (1 - 3 * b) :=
          sum_stepsize_mul_sum_Ico_sq_le hT₀ hb_pos hb_lt1 t
      _ ≤ (1 / (1 - b)) * (((t : ℝ) + 1) ^ (2 - 3 * b) / (2 - 3 * b)) :=
          mul_le_mul_of_nonneg_left
            (sum_rpow_one_sub_three_mul_le_of_lt_two_thirds hb0 hb1 t) (by positivity)
      _ = ((t : ℝ) + 1) ^ (2 - 3 * b) / ((1 - b) * (2 - 3 * b)) := by
          rw [one_div_mul_eq_div, div_div, mul_comm (2 - 3 * b) (1 - b)]
  have hΓ_nn : 0 ≤ ((t : ℝ) + 1) ^ (2 - 3 * b) / ((1 - b) * (2 - 3 * b)) := by positivity
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (t + 1), stepsize T₀ b i :=
    Finset.sum_nonneg fun i _ ↦ stepsize_nonneg (lt_of_lt_of_le zero_lt_one hT₀) b i
  have hsplit : ((t : ℝ) + 1) ^ (2 - 3 * b) * ((t : ℝ) + 1) ^ (2 * b - 1) =
      ((t : ℝ) + 1) ^ (1 - b) := by
    rw [← Real.rpow_add ht1]
    congr 1
    ring
  calc
    (∑ i ∈ Finset.range t, stepsize T₀ b i * ∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) /
        (∑ i ∈ Finset.range (t + 1), stepsize T₀ b i)
      ≤ (((t : ℝ) + 1) ^ (2 - 3 * b) / ((1 - b) * (2 - 3 * b))) /
          (∑ i ∈ Finset.range (t + 1), stepsize T₀ b i) :=
        div_le_div_of_nonneg_right hnum_le hsum_nn
    _ ≤ (((t : ℝ) + 1) ^ (2 - 3 * b) / ((1 - b) * (2 - 3 * b))) * T₀ ^ b /
          ((t : ℝ) + 1) ^ (1 - b) :=
        div_sum_stepsize_le hT₀ hb_pos.le hΓ_nn t
    _ = T₀ ^ b / ((1 - b) * (2 - 3 * b)) / ((t : ℝ) + 1) ^ (2 * b - 1) := by
        rw [← hsplit]
        have hpos1 : ((t : ℝ) + 1) ^ (2 - 3 * b) ≠ 0 := (Real.rpow_pos_of_pos ht1 _).ne'
        have hpos2 : ((t : ℝ) + 1) ^ (2 * b - 1) ≠ 0 := (Real.rpow_pos_of_pos ht1 _).ne'
        field_simp [hpos1, hpos2, h1b.ne', h23b.ne']

/-- Double-sum ratio bound in Regime 2 (`b = 2 / 3`): for `1 ≤ T₀`,
`(∑ i ∈ Finset.range t, stepsize T₀ (2 / 3) i *
    ∑ j ∈ Finset.Ico i t, (stepsize T₀ (2 / 3) j) ^ 2) /
  (∑ i ∈ Finset.range (t + 1), stepsize T₀ (2 / 3) i) ≤
  6 * T₀ ^ (2 / 3 : ℝ) * Real.log ((t : ℝ) + 1) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ)`. -/
theorem double_sum_div_sum_stepsize_le_of_eq_two_thirds {T₀ : ℝ} (hT₀ : 1 ≤ T₀) (t : ℕ) :
    (∑ i ∈ Finset.range t, stepsize T₀ (2 / 3) i *
        ∑ j ∈ Finset.Ico i t, (stepsize T₀ (2 / 3) j) ^ 2) /
        (∑ i ∈ Finset.range (t + 1), stepsize T₀ (2 / 3) i) ≤
      6 * T₀ ^ (2 / 3 : ℝ) * Real.log ((t : ℝ) + 1) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ) := by
  have hnum_le :
      ∑ i ∈ Finset.range t, stepsize T₀ (2 / 3) i *
          ∑ j ∈ Finset.Ico i t, (stepsize T₀ (2 / 3) j) ^ 2 ≤
        6 * Real.log ((t : ℝ) + 1) := by
    calc
      ∑ i ∈ Finset.range t, stepsize T₀ (2 / 3) i *
          ∑ j ∈ Finset.Ico i t, (stepsize T₀ (2 / 3) j) ^ 2
        ≤ (1 / (1 - (2 / 3 : ℝ))) *
            ∑ j ∈ Finset.range t, ((j : ℝ) + 1) ^ (1 - 3 * (2 / 3 : ℝ)) :=
          sum_stepsize_mul_sum_Ico_sq_le hT₀ (by norm_num) (by norm_num) t
      _ ≤ (1 / (1 - (2 / 3 : ℝ))) * (2 * Real.log ((t : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left
            (sum_rpow_one_sub_three_mul_le_of_eq_two_thirds rfl t) (by norm_num)
      _ = 6 * Real.log ((t : ℝ) + 1) := by ring
  have hlog_nn : 0 ≤ Real.log ((t : ℝ) + 1) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith)
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (t + 1), stepsize T₀ (2 / 3) i :=
    Finset.sum_nonneg fun i _ ↦ stepsize_nonneg (lt_of_lt_of_le zero_lt_one hT₀) (2 / 3) i
  calc
    (∑ i ∈ Finset.range t, stepsize T₀ (2 / 3) i *
        ∑ j ∈ Finset.Ico i t, (stepsize T₀ (2 / 3) j) ^ 2) /
        (∑ i ∈ Finset.range (t + 1), stepsize T₀ (2 / 3) i)
      ≤ (6 * Real.log ((t : ℝ) + 1)) /
          (∑ i ∈ Finset.range (t + 1), stepsize T₀ (2 / 3) i) :=
        div_le_div_of_nonneg_right hnum_le hsum_nn
    _ ≤ (6 * Real.log ((t : ℝ) + 1)) * T₀ ^ (2 / 3 : ℝ) /
          ((t : ℝ) + 1) ^ (1 - (2 / 3 : ℝ)) :=
        div_sum_stepsize_le hT₀ (by norm_num) (by positivity) t
    _ = 6 * T₀ ^ (2 / 3 : ℝ) * Real.log ((t : ℝ) + 1) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ) := by
        ring_nf

/-- Shifted-logarithm corollary in Regime 2 (`b = 2 / 3`): for `1 ≤ T₀`,
`(∑ i ∈ Finset.range t, stepsize T₀ (2 / 3) i *
    ∑ j ∈ Finset.Ico i t, (stepsize T₀ (2 / 3) j) ^ 2) /
  (∑ i ∈ Finset.range (t + 1), stepsize T₀ (2 / 3) i) ≤
  6 * T₀ ^ (2 / 3 : ℝ) * Real.log ((t : ℝ) + 2) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ)`. -/
theorem double_sum_div_sum_stepsize_le_of_eq_two_thirds_log_add_two {T₀ : ℝ} (hT₀ : 1 ≤ T₀)
    (t : ℕ) :
    (∑ i ∈ Finset.range t, stepsize T₀ (2 / 3) i *
        ∑ j ∈ Finset.Ico i t, (stepsize T₀ (2 / 3) j) ^ 2) /
        (∑ i ∈ Finset.range (t + 1), stepsize T₀ (2 / 3) i) ≤
      6 * T₀ ^ (2 / 3 : ℝ) * Real.log ((t : ℝ) + 2) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ) := by
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one hT₀
  have hlog : Real.log ((t : ℝ) + 1) ≤ Real.log ((t : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  refine (double_sum_div_sum_stepsize_le_of_eq_two_thirds hT₀ t).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)

/-- Double-sum ratio bound in Regime 3 (`2 / 3 < b < 1`): for `1 ≤ T₀`,
`(∑ i ∈ Finset.range t, stepsize T₀ b i * ∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) /
  (∑ i ∈ Finset.range (t + 1), stepsize T₀ b i) ≤
  (T₀ ^ b / (1 - b)) * (∑' j : ℕ, ((j : ℝ) + 1) ^ (1 - 3 * b)) / ((t : ℝ) + 1) ^ (1 - b)`. -/
theorem double_sum_div_sum_stepsize_le_of_two_thirds_lt {T₀ b : ℝ} (hT₀ : 1 ≤ T₀)
    (hb0 : 2 / 3 < b) (hb1 : b < 1) (t : ℕ) :
    (∑ i ∈ Finset.range t, stepsize T₀ b i * ∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) /
        (∑ i ∈ Finset.range (t + 1), stepsize T₀ b i) ≤
      (T₀ ^ b / (1 - b)) * (∑' j : ℕ, ((j : ℝ) + 1) ^ (1 - 3 * b)) / ((t : ℝ) + 1) ^ (1 - b) := by
  have hb_pos : 0 < b := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hnum_le :
      ∑ i ∈ Finset.range t, stepsize T₀ b i * ∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2 ≤
        (1 / (1 - b)) * ∑' j : ℕ, ((j : ℝ) + 1) ^ (1 - 3 * b) := by
    calc
      ∑ i ∈ Finset.range t, stepsize T₀ b i * ∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2
        ≤ (1 / (1 - b)) * ∑ j ∈ Finset.range t, ((j : ℝ) + 1) ^ (1 - 3 * b) :=
          sum_stepsize_mul_sum_Ico_sq_le hT₀ hb_pos hb1 t
      _ ≤ (1 / (1 - b)) * ∑' j : ℕ, ((j : ℝ) + 1) ^ (1 - 3 * b) :=
          mul_le_mul_of_nonneg_left (sum_rpow_one_sub_three_mul_le_tsum hb0 t) (by positivity)
  have htsum_nn : 0 ≤ ∑' j : ℕ, ((j : ℝ) + 1) ^ (1 - 3 * b) :=
    tsum_nonneg fun j ↦ Real.rpow_nonneg (by positivity) _
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (t + 1), stepsize T₀ b i :=
    Finset.sum_nonneg fun i _ ↦ stepsize_nonneg (lt_of_lt_of_le zero_lt_one hT₀) b i
  calc
    (∑ i ∈ Finset.range t, stepsize T₀ b i * ∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) /
        (∑ i ∈ Finset.range (t + 1), stepsize T₀ b i)
      ≤ ((1 / (1 - b)) * ∑' j : ℕ, ((j : ℝ) + 1) ^ (1 - 3 * b)) /
          (∑ i ∈ Finset.range (t + 1), stepsize T₀ b i) :=
        div_le_div_of_nonneg_right hnum_le hsum_nn
    _ ≤ ((1 / (1 - b)) * ∑' j : ℕ, ((j : ℝ) + 1) ^ (1 - 3 * b)) * T₀ ^ b /
          ((t : ℝ) + 1) ^ (1 - b) :=
        div_sum_stepsize_le hT₀ hb_pos.le (by positivity) t
    _ = (T₀ ^ b / (1 - b)) * (∑' j : ℕ, ((j : ℝ) + 1) ^ (1 - 3 * b)) /
          ((t : ℝ) + 1) ^ (1 - b) := by
        ring

/-! ### Exponent dominance helpers for combining rate terms -/

/-- In Regime 1 (`b < 2 / 3`), `1 / ((t : ℝ) + 1) ^ (1 - b) ≤ 1 / ((t : ℝ) + 1) ^ (2 * b - 1)`. -/
theorem one_div_rpow_one_sub_le_one_div_rpow_two_mul_sub_one {b : ℝ} (hb : b < 2 / 3) (t : ℕ) :
    1 / ((t : ℝ) + 1) ^ (1 - b) ≤ 1 / ((t : ℝ) + 1) ^ (2 * b - 1) := by
  have ht1 : 1 ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))

/-- For `1 ≤ T₀` and `b ∈ (0, 1]`, `stepsize T₀ b t ≤ 1 / ((t : ℝ) + 1) ^ (2 * b - 1)`. -/
theorem stepsize_le_one_div_rpow_two_mul_sub_one {T₀ b : ℝ} (hT₀ : 1 ≤ T₀) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (t : ℕ) :
    stepsize T₀ b t ≤ 1 / ((t : ℝ) + 1) ^ (2 * b - 1) := by
  have ht1 : 1 ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have ht1_pos : 0 < (t : ℝ) + 1 := by positivity
  calc
    stepsize T₀ b t ≤ ((t : ℝ) + 1) ^ (-b) := stepsize_le_inv_rpow_succ hT₀ hb0 t
    _ = 1 / ((t : ℝ) + 1) ^ b := by rw [Real.rpow_neg ht1_pos.le, one_div]
    _ ≤ 1 / ((t : ℝ) + 1) ^ (2 * b - 1) :=
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos ht1_pos _)
          (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))

/-- For `1 ≤ T₀` and `1 / 2 ≤ b`, `stepsize T₀ b t ≤ 1 / ((t : ℝ) + 1) ^ (1 - b)`. -/
theorem stepsize_le_one_div_rpow_one_sub {T₀ b : ℝ} (hT₀ : 1 ≤ T₀) (hb : 1 / 2 ≤ b) (t : ℕ) :
    stepsize T₀ b t ≤ 1 / ((t : ℝ) + 1) ^ (1 - b) := by
  have ht1 : 1 ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have ht1_pos : 0 < (t : ℝ) + 1 := by positivity
  calc
    stepsize T₀ b t ≤ ((t : ℝ) + 1) ^ (-b) :=
      stepsize_le_inv_rpow_succ hT₀ (by linarith) t
    _ = 1 / ((t : ℝ) + 1) ^ b := by rw [Real.rpow_neg ht1_pos.le, one_div]
    _ ≤ 1 / ((t : ℝ) + 1) ^ (1 - b) :=
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos ht1_pos _)
          (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))

end Papers.arxiv_2604_19065
