module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liang Hong, "The true detection probability versus the subjective detection probability of a
uniformly optimal search plan", arXiv:2601.00350 (v1), https://arxiv.org/abs/2601.00350.
Original paper copyright (c) 2026 Liang Hong, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2601_00350/README.md. -/

public import Papers.arxiv_2601_00350.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Inconsistent Target Distributions and Composite Search Plans (Section 4)

Formalization of Section 4 (Examples 7 and 8) of Liang Hong, *The true detection probability versus
the subjective detection probability of a uniformly optimal search plan*, `arXiv:2601.00350v1`
(`TrueVsSubjective_optimalsearch_Arvix_v1.tex`).

1. **Example 7**: Two-cell inconsistent-prior composite search plan
   `ex7CompositePlan`, statement discrepancy counterexample under the unscaled threshold at
   `c = 3 / 10`, `p₁ = 99 / 100`, `p₂ = 17 / 100`, `w = 3 / 4`, and the sharp `1 / c`-scaled
   dominance theorem for all `t > 0`.
2. **Example 8**: Bivariate Gaussian inconsistent-prior mixture
   `ex8MixtureDensity` and composite search plan `ex8CompositePlan`, non-Gaussianity of the
   nontrivial two-component mixture, early-time dominance reversal against the true mixture
   water-filling plan, and unconditional dominance against the variance-pooled Gaussian
   water-filling plan.

## Main declarations

- `Papers.arxiv_2601_00350.ex7CompositePlan`,
  `Papers.arxiv_2601_00350.ex7CompositePlan_inPlanClass`,
  `Papers.arxiv_2601_00350.ex7_unscaled_threshold_counterexample`,
  `Papers.arxiv_2601_00350.ex7_trueDetectionProb_eq`,
  `Papers.arxiv_2601_00350.ex7_paperParams_trueDetectionProb_lt`,
  `Papers.arxiv_2601_00350.ex7_paperParams_concrete_trueDetectionProb_lt`.
- `Papers.arxiv_2601_00350.ex8MixtureDensity`,
  `Papers.arxiv_2601_00350.isTargetDensityOn_ex8MixtureDensity`,
  `Papers.arxiv_2601_00350.ex8CompositePlan`,
  `Papers.arxiv_2601_00350.ex8CompositePlan_inPlanClass`,
  `Papers.arxiv_2601_00350.ex8_trueDetectionProb_compositePlan`,
  `Papers.arxiv_2601_00350.ex8MixtureDensity_ne_planarGaussian`,
  `Papers.arxiv_2601_00350.ex8_mixture_early_reversal`,
  `Papers.arxiv_2601_00350.ex8_mixture_large_budget_lt`,
  `Papers.arxiv_2601_00350.ex8_variancePooled_trueDetectionProb_lt`,
  `Papers.arxiv_2601_00350.ex8_paperParams_variancePooled_trueDetectionProb_lt`.

## Source correspondence

Source paper: Liang Hong, *The true detection probability versus the subjective detection
probability of a uniformly optimal search plan*, `arXiv:2601.00350v1`
(`TrueVsSubjective_optimalsearch_Arvix_v1.tex`):

- Section 4, Example `\label{ex:discrete4}` (lines 813–866): `ex7_*`.
- Section 4, Example `\label{ex:continuous4}` (lines 872–920): `ex8_*`.

## Formalization Notes

Statement discrepancies in `arXiv:2601.00350v1` formalized in this module:

1. **Example 7 (`\label{ex:discrete4}`, lines 820–852)**:
   - Equation line 828 writes `((1 / p) - 1) ^ (c / 2)` instead of `((1 / p) - 1) ^ (1 / 2)`,
     line 844 has `c * w / 2` and `c * (1 - w) / 2` instead of `w / 2` and `(1 - w) / 2`, and
     line 839 writes `p₁ / (1 - p₂)` for `p₁ / (1 - p₁)`, because the two-cell switching
     threshold is `log (p / (1 - p)) / c` rather than `log (p / (1 - p))`.
   - At the paper's parameters `c = 3 / 10`, `p₁ = 99 / 100`, `p₂ = 17 / 100`, `w = 3 / 4`
     (`p = 157 / 200`, printed as `0.75`), the budget condition
     `E t > max {log (p/(1-p)), log (p₁/(1-p₁)), log (p₂/(1-p₂))}` allows `E 1 = log 99 + 1`,
     where `trueDetectionProb` of `ex7CompositePlan` is strictly less than that of `φStar`
     (`ex7_unscaled_threshold_counterexample`), whereas scaling the threshold by `1 / c` (and
     using `log ((1 - p₂) / p₂)` in the second component) yields strict dominance for all `t > 0`.
2. **Example 8 (`\label{ex:continuous4}`, lines 879–905)**:
   - A nontrivial convex mixture of two centered bivariate Gaussians with distinct variances
     `σ₁ ≠ σ₂` is never bivariate Gaussian (`ex8MixtureDensity_ne_planarGaussian`), and for
     `σ₁ = 2`, `σ₂ = 1 / 2`, `w = 1 / 2` the true mixture water-filling plan strictly outperforms
     `ex8CompositePlan` at small effort budgets `t₀ > 0` (`ex8_mixture_early_reversal`), reversing
     only at larger budgets (`ex8_mixture_large_budget_lt`).
   - Comparing `ex8CompositePlan` against the water-filling plan for the variance-pooled Gaussian
     `planarGaussian √(w * σ₁ ^ 2 + (1 - w) * σ₂ ^ 2)` yields strict dominance at every `t > 0`
     (`ex8_variancePooled_trueDetectionProb_lt`).
-/

@[expose] public section

open Filter MeasureTheory Set Optimization.OptimalSearch
open scoped ENNReal Topology

namespace Papers.arxiv_2601_00350

/-! ### Section 4, Example 7: Discrete inconsistent target distributions -/

section Example7

/-- Composite two-cell search plan `w • φ₁⋆ + (1 - w) • φ₂⋆` formed from the uniformly optimal
water-filling plans for `twoCellDensity p₁` and `twoCellDensity p₂`. -/
noncomputable def ex7CompositePlan (c p₁ p₂ w : ℝ) (E : ℝ → ℝ) : ℕ → ℝ → ℝ :=
  w • waterFillingPlan Measure.count twoCellSet (twoCellDensity p₁) (expSensor c) E +
    (1 - w) • waterFillingPlan Measure.count twoCellSet (twoCellDensity p₂) (expSensor c) E

/-- Definitional unfolding of `ex7CompositePlan`. -/
theorem ex7CompositePlan_def (c p₁ p₂ w : ℝ) (E : ℝ → ℝ) (x : ℕ) (t : ℝ) :
    ex7CompositePlan c p₁ p₂ w E x t =
      w * waterFillingPlan Measure.count twoCellSet (twoCellDensity p₁) (expSensor c) E x t +
        (1 - w) *
          waterFillingPlan Measure.count twoCellSet (twoCellDensity p₂) (expSensor c) E x t := rfl

@[simp, grind =]
lemma ex7CompositePlan_apply (c p₁ p₂ w : ℝ) (E : ℝ → ℝ) (x : ℕ) (t : ℝ) :
    ex7CompositePlan c p₁ p₂ w E x t =
      w * waterFillingPlan Measure.count twoCellSet (twoCellDensity p₁) (expSensor c) E x t +
        (1 - w) *
          waterFillingPlan Measure.count twoCellSet (twoCellDensity p₂) (expSensor c) E x t := rfl

/-- Membership `InPlanClass Measure.count twoCellSet E (ex7CompositePlan c p₁ p₂ w E)` whenever
`c > 0`, `p₁, p₂ ∈ [0, 1]`, `w ∈ [0, 1]`, and `hE : IsEffortSchedule E`. -/
theorem ex7CompositePlan_inPlanClass {c p₁ p₂ w : ℝ} (hc : 0 < c)
    (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    {E : ℝ → ℝ} (hE : IsEffortSchedule E) :
    InPlanClass Measure.count twoCellSet E (ex7CompositePlan c p₁ p₂ w E) := by
  have h1 := (isUniformlyOptimalPlan_waterFillingPlan_discrete
    (isTargetDensityOn_twoCellDensity hp₁) (isRegularDetectionOn_expSensor twoCellSet hc) hE).1
  have h2 := (isUniformlyOptimalPlan_waterFillingPlan_discrete
    (isTargetDensityOn_twoCellDensity hp₂) (isRegularDetectionOn_expSensor twoCellSet hc) hE).1
  exact h1.convex_combo h2 hw

/-- Unscaled-threshold counterexample on two cells: at parameters `c = 3 / 10`, `p₁ = 99 / 100`,
`p₂ = 17 / 100`, `w = 3 / 4`
(where `p = 157 / 200`), and `E t := Real.log 99 + t`, `E` is a valid effort schedule exceeding
`max (log (p / (1 - p))) (max (log (p₁ / (1 - p₁))) (log (p₂ / (1 - p₂))))` for all `t > 0`,
yet at `t = 1`, `E 1 ≤ Real.log 99 / (3 / 10)` and the composite plan has strictly smaller true
detection probability than Stone's water-filling plan for the composite prior `twoCellDensity p`.
-/
theorem ex7_unscaled_threshold_counterexample :
    let c : ℝ := 3 / 10
    let p₁ : ℝ := 99 / 100
    let p₂ : ℝ := 17 / 100
    let w : ℝ := 3 / 4
    let p : ℝ := w * p₁ + (1 - w) * p₂
    let E : ℝ → ℝ := fun t ↦ Real.log 99 + t
    p = 157 / 200 ∧
    IsEffortSchedule E ∧
    (∀ t > 0, max (Real.log (p / (1 - p)))
      (max (Real.log (p₁ / (1 - p₁))) (Real.log (p₂ / (1 - p₂)))) < E t) ∧
    E 1 ≤ Real.log 99 / c ∧
    trueDetectionProb (expSensor c) 1 (fun x ↦ ex7CompositePlan c p₁ p₂ w E x 1) <
      trueDetectionProb (expSensor c) 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p)
          (expSensor c) E x 1) := by
  intro c p₁ p₂ w p E
  have hp_val : p = 157 / 200 := by dsimp [p, w, p₁, p₂]; norm_num
  have hlog99_pos : 0 < Real.log 99 := Real.log_pos (by norm_num)
  have hE_sched : IsEffortSchedule E :=
    ⟨fun t ht ↦ by dsimp [E]; linarith, fun t₁ _ t₂ _ hle ↦ by dsimp [E]; linarith,
      fun t ht ↦ by dsimp [E]; linarith⟩
  have hE_gt : ∀ t > 0, max (Real.log (p / (1 - p)))
      (max (Real.log (p₁ / (1 - p₁))) (Real.log (p₂ / (1 - p₂)))) < E t := by
    intro t ht
    have hrat1 : p₁ / (1 - p₁) = 99 := by dsimp [p₁]; norm_num
    have hrat_p : p / (1 - p) < 99 := by rw [hp_val]; norm_num
    have hrat_2 : p₂ / (1 - p₂) < 99 := by dsimp [p₂]; norm_num
    have hlp : Real.log (p / (1 - p)) < Real.log 99 :=
      Real.log_lt_log (by rw [hp_val]; norm_num) hrat_p
    have hl2 : Real.log (p₂ / (1 - p₂)) < Real.log 99 :=
      Real.log_lt_log (by dsimp [p₂]; norm_num) hrat_2
    rw [hrat1]
    have hmax_le : max (Real.log (p / (1 - p)))
        (max (Real.log 99) (Real.log (p₂ / (1 - p₂)))) ≤ Real.log 99 :=
      max_le hlp.le (max_le le_rfl hl2.le)
    dsimp [E]; linarith
  have hlog99_gt : (10 / 7 : ℝ) < Real.log 99 := by
    have h_e2 : (4 : ℝ) < Real.exp 2 := by
      have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have hlog4_lt_2 : Real.log 4 < 2 := by
      calc Real.log 4 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) h_e2
        _ = 2 := Real.log_exp 2
    have hlog_inv : (10 / 7 : ℝ) < Real.log 99 := by
      have h4_le : Real.log 4 < Real.log 99 := Real.log_lt_log (by norm_num) (by norm_num)
      have he3 : Real.exp 3 < 21 := by
        have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num
        rw [h3]
        have h2_lt : Real.exp 1 * Real.exp 1 < 2.7182818286 * 2.7182818286 :=
          mul_lt_mul' h1.le h1 (Real.exp_pos 1).le (by norm_num)
        have h3_lt : Real.exp 1 * Real.exp 1 * Real.exp 1 <
            (2.7182818286 * 2.7182818286) * 2.7182818286 :=
          mul_lt_mul' h2_lt.le h1 (Real.exp_pos 1).le (by norm_num)
        linarith
      have h3_lt : (3 : ℝ) < Real.log 99 := by
        calc (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
          _ < Real.log 99 := Real.log_lt_log (Real.exp_pos 3) (by linarith)
      linarith
    exact hlog_inv
  have hE1_le : E 1 ≤ Real.log 99 / c := by
    dsimp [E, c]; linarith
  have hc_pos : 0 < c := by dsimp [c]; norm_num
  have hE1_pos : 0 ≤ E 1 := by dsimp [E]; linarith
  have hp_mem : p ∈ Ioo (0 : ℝ) 1 := by rw [hp_val]; exact ⟨by norm_num, by norm_num⟩
  have hp₁_mem : p₁ ∈ Ioo (0 : ℝ) 1 := by dsimp [p₁]; exact ⟨by norm_num, by norm_num⟩
  have hp₂_mem : p₂ ∈ Ioo (0 : ℝ) 1 := by dsimp [p₂]; exact ⟨by norm_num, by norm_num⟩
  have hwf1 := waterFillingPlan_twoCell_of_half_le_of_le (c := c) (p := p₁) (E := E) (t := 1)
    hc_pos hp₁_mem hE1_pos
    (by
      have hrat1 : p₁ / (1 - p₁) = 99 := by dsimp [p₁]; norm_num
      rw [hrat1]; exact hE1_le)
  have hexp1_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp1_lt : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp3_gt : (19 : ℝ) < Real.exp 3 := by
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [h3]
    have h2 : (2.7 : ℝ) * 2.7 < Real.exp 1 * Real.exp 1 :=
      mul_lt_mul' hexp1_gt.le hexp1_gt (by positivity) (Real.exp_pos 1)
    have h3_lt : (2.7 : ℝ) * 2.7 * 2.7 < Real.exp 1 * Real.exp 1 * Real.exp 1 :=
      mul_lt_mul' h2.le hexp1_gt (by positivity) (mul_pos (Real.exp_pos 1) (Real.exp_pos 1))
    linarith
  have h_mul_log : (Real.log 99 + 1) * (3 / 10) =
      Real.log (99 ^ (3 / 10 : ℝ) * Real.exp (3 / 10)) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_rpow (by norm_num), Real.log_exp]
    ring
  have h_pow10 : ((99 : ℝ) ^ (3 / 10 : ℝ) * Real.exp (3 / 10)) ^ (10 : ℕ) =
      99 ^ 3 * Real.exp 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((99 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (Real.exp _), ← Real.exp_mul]
    norm_num
  have hwf2_gt : Real.log ((1 - p₂) / p₂) / c < E 1 := by
    have h1p2 : (1 - p₂) / p₂ = 83 / 17 := by dsimp [p₂]; norm_num
    rw [h1p2]
    change Real.log (83 / 17) / (3 / 10) < Real.log 99 + 1
    rw [div_lt_iff₀ (by norm_num)]
    have h_cmp : (83 / 17 : ℝ) ^ 10 < (99 : ℝ) ^ 3 * 19 := by norm_num
    have hpow_lt : (83 / 17 : ℝ) ^ (10 : ℕ) <
        ((99 : ℝ) ^ (3 / 10 : ℝ) * Real.exp (3 / 10)) ^ (10 : ℕ) := by
      rw [h_pow10]
      have hmul : (99 : ℝ) ^ 3 * 19 < 99 ^ 3 * Real.exp 3 :=
        mul_lt_mul_of_pos_left hexp3_gt (by positivity)
      linarith
    have hlt_exp := (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hpow_lt
    calc Real.log (83 / 17) < Real.log (99 ^ (3 / 10 : ℝ) * Real.exp (3 / 10)) :=
          Real.log_lt_log (by positivity) hlt_exp
      _ = (Real.log 99 + 1) * (3 / 10) := h_mul_log.symm
  have hwf2 := waterFillingPlan_twoCell_of_le_half_of_lt (c := c) (p := p₂) (E := E) (t := 1)
    hc_pos hp₂_mem (by dsimp [p₂]; norm_num) hwf2_gt
  have hwf_p_gt : Real.log (p / (1 - p)) / c < E 1 := by
    have hpr : p / (1 - p) = 157 / 43 := by rw [hp_val]; norm_num
    rw [hpr]
    change Real.log (157 / 43) / (3 / 10) < Real.log 99 + 1
    rw [div_lt_iff₀ (by norm_num)]
    have h_cmp_p : (157 / 43 : ℝ) ^ 10 < (99 : ℝ) ^ 3 * 19 := by norm_num
    have hpow_lt : (157 / 43 : ℝ) ^ (10 : ℕ) <
        ((99 : ℝ) ^ (3 / 10 : ℝ) * Real.exp (3 / 10)) ^ (10 : ℕ) := by
      rw [h_pow10]
      have hmul : (99 : ℝ) ^ 3 * 19 < 99 ^ 3 * Real.exp 3 :=
        mul_lt_mul_of_pos_left hexp3_gt (by positivity)
      linarith
    have hlt_exp := (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hpow_lt
    calc Real.log (157 / 43) < Real.log (99 ^ (3 / 10 : ℝ) * Real.exp (3 / 10)) :=
          Real.log_lt_log (by positivity) hlt_exp
      _ = (Real.log 99 + 1) * (3 / 10) := h_mul_log.symm
  have hwf_p := waterFillingPlan_twoCell_of_half_le_of_lt (c := c) (p := p) (E := E) (t := 1)
    hc_pos hp_mem (by rw [hp_val]; norm_num) hwf_p_gt
  have hcomp_val : ex7CompositePlan c p₁ p₂ w E 1 1 =
      (7 / 8 : ℝ) * E 1 - (1 / 8 : ℝ) * (Real.log (83 / 17) / c) := by
    have h1p2 : (1 - p₂) / p₂ = 83 / 17 := by dsimp [p₂]; norm_num
    rw [ex7CompositePlan_apply, hwf1.1, hwf2.1, h1p2]
    dsimp [w]; ring
  have hcomp_lt_wf : ex7CompositePlan c p₁ p₂ w E 1 1 <
      waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor c) E 1 1 := by
    have hpr : p / (1 - p) = 157 / 43 := by rw [hp_val]; norm_num
    rw [hcomp_val, hwf_p.1, hpr]
    have hexp9_lt : (99 : ℝ) ^ 9 * Real.exp 9 < (83 / 17 : ℝ) ^ 10 * (157 / 43 : ℝ) ^ 40 := by
      have hexp1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hexp9_pow : Real.exp 9 = (Real.exp 1) ^ (9 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      have hexp9_lt3 : Real.exp 9 < (3 : ℝ) ^ (9 : ℕ) := by
        rw [hexp9_pow]
        exact pow_lt_pow_left₀ hexp1_lt3 (Real.exp_pos 1).le (by norm_num)
      have h_num_cmp : (99 : ℝ) ^ 9 * 3 ^ 9 < (83 / 17 : ℝ) ^ 10 * (157 / 43 : ℝ) ^ 40 := by
        norm_num
      have hmul : (99 : ℝ) ^ 9 * Real.exp 9 < 99 ^ 9 * 3 ^ 9 :=
        mul_lt_mul_of_pos_left hexp9_lt3 (by positivity)
      linarith
    have hlog_cmp : Real.log ((99 : ℝ) ^ 9 * Real.exp 9) <
        Real.log ((83 / 17 : ℝ) ^ 10 * (157 / 43 : ℝ) ^ 40) :=
      Real.log_lt_log (by positivity) hexp9_lt
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp] at hlog_cmp
    push_cast at hlog_cmp
    change (7 / 8 : ℝ) * (Real.log 99 + 1) - 1 / 8 * (Real.log (83 / 17) / (3 / 10)) <
      (Real.log 99 + 1 + Real.log (157 / 43) / (3 / 10)) / 2
    linarith
  have htrue_lt :
      trueDetectionProb (expSensor c) 1 (fun x ↦ ex7CompositePlan c p₁ p₂ w E x 1) <
        trueDetectionProb (expSensor c) 1
          (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p)
            (expSensor c) E x 1) := by
    rw [trueDetectionProb_apply, trueDetectionProb_apply, expSensor_apply, expSensor_apply]
    have hexp_lt : Real.exp (-c * waterFillingPlan Measure.count twoCellSet (twoCellDensity p)
        (expSensor c) E 1 1) < Real.exp (-c * ex7CompositePlan c p₁ p₂ w E 1 1) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    linarith
  exact ⟨hp_val, hE_sched, hE_gt, hE1_le, htrue_lt⟩

/-- Closed-form true detection probability formulas on two cells under the `1 / c`-scaled two-cell
activation threshold for `p = w * p₁ + (1 - w) * p₂`, `p₁`, and `p₂`. -/
theorem ex7_trueDetectionProb_eq {c p₁ p₂ w : ℝ} (hc : 0 < c)
    (hp₁ : p₁ ∈ Ioo (1 / 2 : ℝ) 1) (hp₂ : p₂ ∈ Ioo (0 : ℝ) (1 / 2))
    (hw : w ∈ Ioo (1 / 2 : ℝ) 1) {E : ℝ → ℝ}
    (hE_gt : ∀ t > 0,
      max (Real.log ((w * p₁ + (1 - w) * p₂) / (1 - (w * p₁ + (1 - w) * p₂))))
        (max (Real.log (p₁ / (1 - p₁))) (Real.log ((1 - p₂) / p₂))) / c < E t)
    {t : ℝ} (ht : 0 < t) :
    let p : ℝ := w * p₁ + (1 - w) * p₂
    0 < p ∧ p < 1 ∧
    trueDetectionProb (expSensor c) 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p)
          (expSensor c) E x t) =
      1 - Real.exp (-c * E t / 2) * (1 / p - 1) ^ ((1 : ℝ) / 2) ∧
    ex7CompositePlan c p₁ p₂ w E 1 t =
      (E t + (w * Real.log (p₁ / (1 - p₁)) - (1 - w) * Real.log ((1 - p₂) / p₂)) / c) / 2 ∧
    trueDetectionProb (expSensor c) 1 (fun x ↦ ex7CompositePlan c p₁ p₂ w E x t) =
      1 - Real.exp (-c * E t / 2) * ((1 - p₁) / p₁) ^ (w / 2) *
        ((1 - p₂) / p₂) ^ ((1 - w) / 2) := by
  intro p
  have hp_gt_p₂ : p₂ < p := by
    have hw_pos : 0 < w := by linarith [hw.1]
    have hdiff : p₂ < p₁ := hp₂.2.trans hp₁.1
    dsimp [p]; nlinarith
  have hp_lt_p₁ : p < p₁ := by
    have hw_lt : w < 1 := hw.2
    have hdiff : p₂ < p₁ := hp₂.2.trans hp₁.1
    dsimp [p]; nlinarith
  have hp_pos : 0 < p := hp₂.1.trans hp_gt_p₂
  have hp_lt : p < 1 := hp_lt_p₁.trans hp₁.2
  have hp_mem : p ∈ Ioo (0 : ℝ) 1 := ⟨hp_pos, hp_lt⟩
  have hp₁_mem : p₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp₁.1], hp₁.2⟩
  have hp₂_mem : p₂ ∈ Ioo (0 : ℝ) 1 := ⟨hp₂.1, by linarith [hp₂.2]⟩
  have hgt := hE_gt t ht
  have h_1 : Real.log (p₁ / (1 - p₁)) / c < E t :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hc.le)
      hgt
  have h_2 : Real.log ((1 - p₂) / p₂) / c < E t :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hc.le)
      hgt
  have h_abs_p : |Real.log (p / (1 - p))| / c < E t := by
    have hlp_le : Real.log (p / (1 - p)) ≤ Real.log (p₁ / (1 - p₁)) :=
      Real.log_le_log (div_pos hp_pos (sub_pos.mpr hp_lt))
        ((div_le_div_iff₀ (sub_pos.mpr hp_lt) (sub_pos.mpr hp₁.2)).mpr (by nlinarith))
    have hneg_le : -Real.log (p / (1 - p)) ≤ Real.log ((1 - p₂) / p₂) := by
      rw [← Real.log_inv, inv_div]
      exact Real.log_le_log (div_pos (sub_pos.mpr hp_lt) hp_pos)
        ((div_le_div_iff₀ hp_pos hp₂.1).mpr (by nlinarith))
    rcases le_total 0 (Real.log (p / (1 - p))) with hnn | hnp
    · rw [abs_of_nonneg hnn]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right hlp_le hc.le) h_1
    · rw [abs_of_nonpos hnp]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right hneg_le hc.le) h_2
  have hEt_nn : 0 ≤ E t := (div_nonneg (abs_nonneg _) hc.le).trans h_abs_p.le
  have hwf_p := waterFillingPlan_twoCell_of_abs_le hc hp_mem hEt_nn h_abs_p.le
  have hwf_1 := waterFillingPlan_twoCell_of_half_le_of_lt hc hp₁_mem hp₁.1.le h_1
  have hwf_2 := waterFillingPlan_twoCell_of_le_half_of_lt hc hp₂_mem hp₂.2.le h_2
  have hcomp_1 : ex7CompositePlan c p₁ p₂ w E 1 t =
      (E t + (w * Real.log (p₁ / (1 - p₁)) - (1 - w) * Real.log ((1 - p₂) / p₂)) / c) / 2 := by
    rw [ex7CompositePlan_apply, hwf_1.1, hwf_2.1]; ring
  have hT_p : trueDetectionProb (expSensor c) 1
      (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p)
        (expSensor c) E x t) =
      1 - Real.exp (-c * E t / 2) * (1 / p - 1) ^ ((1 : ℝ) / 2) := by
    rw [trueDetectionProb_apply, hwf_p.1, expSensor_apply]
    have hexp_eq : Real.exp (-c * ((E t + Real.log (p / (1 - p)) / c) / 2)) =
        Real.exp (-c * E t / 2) * Real.exp (-(1 / 2 : ℝ) * Real.log (p / (1 - p))) := by
      rw [← Real.exp_add]; congr 1; field_simp [hc.ne']; ring
    have hrpow_eq : Real.exp (-(1 / 2 : ℝ) * Real.log (p / (1 - p))) =
        (1 / p - 1) ^ ((1 : ℝ) / 2) := by
      have hinv : (p / (1 - p))⁻¹ = 1 / p - 1 := by
        rw [inv_div]; field_simp [hp_mem.1.ne']
      have h1p : 0 < 1 / p - 1 := by
        rw [← hinv]; exact inv_pos.mpr (div_pos hp_mem.1 (sub_pos.mpr hp_lt))
      rw [Real.rpow_def_of_pos h1p, ← hinv, Real.log_inv]; ring_nf
    rw [hexp_eq, hrpow_eq]
  have hT_c : trueDetectionProb (expSensor c) 1 (fun x ↦ ex7CompositePlan c p₁ p₂ w E x t) =
      1 - Real.exp (-c * E t / 2) * ((1 - p₁) / p₁) ^ (w / 2) *
        ((1 - p₂) / p₂) ^ ((1 - w) / 2) := by
    rw [trueDetectionProb_apply, hcomp_1, expSensor_apply]
    have hexp_eq : Real.exp (-c * ((E t + (w * Real.log (p₁ / (1 - p₁)) -
        (1 - w) * Real.log ((1 - p₂) / p₂)) / c) / 2)) =
        Real.exp (-c * E t / 2) *
          Real.exp (-(w / 2) * Real.log (p₁ / (1 - p₁))) *
          Real.exp (((1 - w) / 2) * Real.log ((1 - p₂) / p₂)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hc.ne']; ring
    have hr1 : Real.exp (-(w / 2) * Real.log (p₁ / (1 - p₁))) =
        ((1 - p₁) / p₁) ^ (w / 2) := by
      have hpos : 0 < (1 - p₁) / p₁ := div_pos (sub_pos.mpr hp₁.2) hp₁_mem.1
      rw [Real.rpow_def_of_pos hpos, ← inv_div p₁ (1 - p₁), Real.log_inv]; ring_nf
    have hr2 : Real.exp (((1 - w) / 2) * Real.log ((1 - p₂) / p₂)) =
        ((1 - p₂) / p₂) ^ ((1 - w) / 2) := by
      have hpos : 0 < (1 - p₂) / p₂ := div_pos (sub_pos.mpr hp₂_mem.2) hp₂.1
      rw [Real.rpow_def_of_pos hpos]; congr 1; ring
    rw [hexp_eq, hr1, hr2]
  exact ⟨hp_pos, hp_lt, hT_p, hcomp_1, hT_c⟩

/-- Concrete two-cell mixture dominance at `c = 3 / 10`, `p₁ = 99 / 100`, `p₂ = 17 / 100`,
`w = 3 / 4` (`p = 157 / 200`): for any effort schedule
satisfying the `1 / c`-scaled threshold `∀ t > 0, Real.log 99 / (3 / 10) < E t`, the composite plan
strictly outperforms Stone's water-filling plan for `twoCellDensity p` in true detection
probability for all `t > 0`. -/
theorem ex7_paperParams_trueDetectionProb_lt {E : ℝ → ℝ}
    (hE_gt : ∀ t > 0, Real.log 99 / (3 / 10) < E t) {t : ℝ} (ht : 0 < t) :
    let c : ℝ := 3 / 10
    let p₁ : ℝ := 99 / 100
    let p₂ : ℝ := 17 / 100
    let w : ℝ := 3 / 4
    let p : ℝ := w * p₁ + (1 - w) * p₂
    trueDetectionProb (expSensor c) 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p)
          (expSensor c) E x t) <
      trueDetectionProb (expSensor c) 1 (fun x ↦ ex7CompositePlan c p₁ p₂ w E x t) := by
  intro c p₁ p₂ w p
  have hp_val : p = 157 / 200 := by dsimp [p, w, p₁, p₂]; norm_num
  have h_thr : ∀ s > 0, max (Real.log (p / (1 - p)))
      (max (Real.log (p₁ / (1 - p₁))) (Real.log ((1 - p₂) / p₂))) / c < E s := by
    intro s hs
    have hlp : Real.log (p / (1 - p)) < Real.log 99 :=
      Real.log_lt_log (by rw [hp_val]; norm_num) (by rw [hp_val]; norm_num)
    have hl1 : Real.log (p₁ / (1 - p₁)) = Real.log 99 := by
      have : p₁ / (1 - p₁) = 99 := by dsimp [p₁]; norm_num
      rw [this]
    have hl2 : Real.log ((1 - p₂) / p₂) < Real.log 99 :=
      Real.log_lt_log (by dsimp [p₂]; norm_num) (by dsimp [p₂]; norm_num)
    have hmax : max (Real.log (p / (1 - p)))
        (max (Real.log (p₁ / (1 - p₁))) (Real.log ((1 - p₂) / p₂))) ≤ Real.log 99 :=
      max_le hlp.le (max_le hl1.le hl2.le)
    calc max (Real.log (p / (1 - p)))
          (max (Real.log (p₁ / (1 - p₁))) (Real.log ((1 - p₂) / p₂))) / c
        ≤ Real.log 99 / (3 / 10) := div_le_div_of_nonneg_right hmax (by norm_num)
      _ < E s := hE_gt s hs
  obtain ⟨_, _, hT_p, _, hT_c⟩ := ex7_trueDetectionProb_eq (by dsimp [c]; norm_num)
    (by dsimp [p₁]; exact ⟨by norm_num, by norm_num⟩)
    (by dsimp [p₂]; exact ⟨by norm_num, by norm_num⟩)
    (by dsimp [w]; exact ⟨by norm_num, by norm_num⟩) h_thr ht
  rw [hT_p, hT_c]
  have h_coeff : ((1 - p₁) / p₁) ^ (w / 2) * ((1 - p₂) / p₂) ^ ((1 - w) / 2) <
      (1 / p - 1) ^ ((1 : ℝ) / 2) := by
    have hpow8 : (((1 - p₁) / p₁) ^ (w / 2) * ((1 - p₂) / p₂) ^ ((1 - w) / 2)) ^ (8 : ℕ) =
        ((1 - p₁) / p₁) ^ 3 * ((1 - p₂) / p₂) := by
      rw [mul_pow, ← Real.rpow_natCast (((1 - p₁) / p₁) ^ _),
        ← Real.rpow_mul (by dsimp [p₁]; norm_num),
        ← Real.rpow_natCast (((1 - p₂) / p₂) ^ _),
        ← Real.rpow_mul (by dsimp [p₂]; norm_num)]
      have hw3 : w / 2 * (8 : ℕ) = 3 := by dsimp [w]; norm_num
      have hw1 : (1 - w) / 2 * (8 : ℕ) = 1 := by dsimp [w]; norm_num
      rw [hw3, hw1]
      norm_num
    have hpow8_rhs : ((1 / p - 1) ^ ((1 : ℝ) / 2)) ^ (8 : ℕ) = (1 / p - 1) ^ 4 := by
      rw [← Real.rpow_natCast ((1 / p - 1) ^ _), ← Real.rpow_mul (by rw [hp_val]; norm_num)]
      norm_num
    have hnum : ((1 - p₁) / p₁) ^ 3 * ((1 - p₂) / p₂) < (1 / p - 1) ^ 4 := by
      dsimp [p₁, p₂]; rw [hp_val]; norm_num
    have hpow_lt : (((1 - p₁) / p₁) ^ (w / 2) * ((1 - p₂) / p₂) ^ ((1 - w) / 2)) ^ (8 : ℕ) <
        ((1 / p - 1) ^ ((1 : ℝ) / 2)) ^ (8 : ℕ) := by
      rw [hpow8, hpow8_rhs]; exact hnum
    exact (pow_lt_pow_iff_left₀ (by dsimp [p₁, p₂, w]; positivity)
      (Real.rpow_nonneg (by rw [hp_val]; norm_num) _) (by norm_num)).mp hpow_lt
  have hexp : 0 < Real.exp (-c * E t / 2) := Real.exp_pos _
  nlinarith

/-- Concrete non-vacuity instantiation of `ex7_paperParams_trueDetectionProb_lt` on the valid
effort schedule `E t := Real.log 99 / (3 / 10) + 1 + t`. -/
theorem ex7_paperParams_concrete_trueDetectionProb_lt {t : ℝ} (ht : 0 < t) :
    let c : ℝ := 3 / 10
    let p₁ : ℝ := 99 / 100
    let p₂ : ℝ := 17 / 100
    let w : ℝ := 3 / 4
    let p : ℝ := w * p₁ + (1 - w) * p₂
    let E : ℝ → ℝ := fun s ↦ Real.log 99 / c + 1 + s
    IsEffortSchedule E ∧
    InPlanClass Measure.count twoCellSet E (ex7CompositePlan c p₁ p₂ w E) ∧
    trueDetectionProb (expSensor c) 1
        (fun x ↦ waterFillingPlan Measure.count twoCellSet (twoCellDensity p)
          (expSensor c) E x t) <
      trueDetectionProb (expSensor c) 1 (fun x ↦ ex7CompositePlan c p₁ p₂ w E x t) := by
  intro c p₁ p₂ w p E
  have hlog99 : 0 < Real.log 99 := Real.log_pos (by norm_num)
  have hE : IsEffortSchedule E := by
    refine ⟨fun s hs ↦ ?_, fun s₁ _ s₂ _ hle ↦ ?_, fun s hs ↦ ?_⟩
    · change 0 ≤ Real.log 99 / c + 1 + s; positivity
    · change Real.log 99 / c + 1 + s₁ ≤ Real.log 99 / c + 1 + s₂; linarith
    · change 0 < Real.log 99 / c + 1 + s; positivity
  have hin := ex7CompositePlan_inPlanClass (c := c) (p₁ := p₁) (p₂ := p₂) (w := w)
    (by dsimp [c]; norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ hE
  have hlt := ex7_paperParams_trueDetectionProb_lt (E := E)
    (fun s hs ↦ by change Real.log 99 / (3 / 10) < Real.log 99 / c + 1 + s; dsimp [c]; linarith) ht
  exact ⟨hE, hin, hlt⟩

end Example7

/-! ### Section 4, Example 8: Bivariate Gaussian mixtures vs. variance-pooled Gaussian -/

section Example8

/-- Convex mixture density `w • planarGaussian σ₁ + (1 - w) • planarGaussian σ₂` on `Plane`. -/
noncomputable def ex8MixtureDensity (σ₁ σ₂ w : ℝ) (x : Plane) : ℝ :=
  (w • planarGaussian σ₁ + (1 - w) • planarGaussian σ₂) x

/-- Definitional unfolding of `ex8MixtureDensity`. -/
theorem ex8MixtureDensity_def (σ₁ σ₂ w : ℝ) (x : Plane) :
    ex8MixtureDensity σ₁ σ₂ w x = w * planarGaussian σ₁ x + (1 - w) * planarGaussian σ₂ x := rfl

@[simp, grind =]
lemma ex8MixtureDensity_apply (σ₁ σ₂ w : ℝ) (x : Plane) :
    ex8MixtureDensity σ₁ σ₂ w x = w * planarGaussian σ₁ x + (1 - w) * planarGaussian σ₂ x := rfl

/-- `ex8MixtureDensity σ₁ σ₂ w` is a valid target density on `Set.univ ⊆ Plane` for `σ₁, σ₂ > 0`
and `w ∈ [0, 1]`. -/
theorem isTargetDensityOn_ex8MixtureDensity {σ₁ σ₂ w : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hw : w ∈ Icc (0 : ℝ) 1) :
    IsTargetDensityOn volume univ (ex8MixtureDensity σ₁ σ₂ w) :=
  (isTargetDensityOn_planarGaussian hσ₁).convex_combo (isTargetDensityOn_planarGaussian hσ₂) hw

/-- Composite planar search plan `w • φ₁⋆ + (1 - w) • φ₂⋆` formed from the bivariate Gaussian
water-filling plans for `planarGaussian σ₁` and `planarGaussian σ₂`. -/
noncomputable def ex8CompositePlan (σ₁ σ₂ w : ℝ) (E : ℝ → ℝ) : Plane → ℝ → ℝ :=
  w • waterFillingPlan volume univ (planarGaussian σ₁) (expSensor 1) E +
    (1 - w) • waterFillingPlan volume univ (planarGaussian σ₂) (expSensor 1) E

/-- Definitional unfolding of `ex8CompositePlan`. -/
theorem ex8CompositePlan_def (σ₁ σ₂ w : ℝ) (E : ℝ → ℝ) (x : Plane) (t : ℝ) :
    ex8CompositePlan σ₁ σ₂ w E x t =
      w * waterFillingPlan volume univ (planarGaussian σ₁) (expSensor 1) E x t +
        (1 - w) * waterFillingPlan volume univ (planarGaussian σ₂) (expSensor 1) E x t := rfl

@[simp, grind =]
lemma ex8CompositePlan_apply (σ₁ σ₂ w : ℝ) (E : ℝ → ℝ) (x : Plane) (t : ℝ) :
    ex8CompositePlan σ₁ σ₂ w E x t =
      w * waterFillingPlan volume univ (planarGaussian σ₁) (expSensor 1) E x t +
        (1 - w) * waterFillingPlan volume univ (planarGaussian σ₂) (expSensor 1) E x t := rfl

/-- Membership `InPlanClass volume Set.univ E (ex8CompositePlan σ₁ σ₂ w E)` whenever `σ₁, σ₂ > 0`,
`w ∈ [0, 1]`, and `hE : IsEffortSchedule E`. -/
theorem ex8CompositePlan_inPlanClass {σ₁ σ₂ w : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hw : w ∈ Icc (0 : ℝ) 1) {E : ℝ → ℝ} (hE : IsEffortSchedule E) :
    InPlanClass volume univ E (ex8CompositePlan σ₁ σ₂ w E) := by
  have hd := isRegularDetectionOn_expSensor (univ : Set Plane) zero_lt_one
  have hπ₁ := isTargetDensityOn_planarGaussian hσ₁
  have hπ₂ := isTargetDensityOn_planarGaussian hσ₂
  have hhom := isHomogeneousDetectionOn_expSensor (univ : Set Plane) 1
  have h1 := (isUniformlyOptimalPlan_waterFillingPlan_continuous hπ₁ hd
    (aestronglyMeasurable_detection_mul_of_homogeneous hπ₁ hhom) hE).1
  have h2 := (isUniformlyOptimalPlan_waterFillingPlan_continuous hπ₂ hd
    (aestronglyMeasurable_detection_mul_of_homogeneous hπ₂ hhom) hE).1
  exact h1.convex_combo h2 hw

/-- Closed-form true detection probability at the origin `0 : Plane` of `ex8CompositePlan σ₁ σ₂ w E`
for `0 ≤ E t`. -/
theorem ex8_trueDetectionProb_compositePlan {σ₁ σ₂ w : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {E : ℝ → ℝ} {t : ℝ} (hEt : 0 ≤ E t) :
    trueDetectionProb (expSensor 1) (0 : Plane) (fun x ↦ ex8CompositePlan σ₁ σ₂ w E x t) =
      1 - Real.exp (-(w / σ₁ + (1 - w) / σ₂) * Real.sqrt (E t / Real.pi)) := by
  rw [trueDetectionProb_apply, ex8CompositePlan_apply,
    waterFillingPlan_planarGaussian hσ₁ hEt 0, waterFillingPlan_planarGaussian hσ₂ hEt 0,
    expSensor_apply]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, max_eq_left (Real.sqrt_nonneg _)]
  have hsq1 : Real.sqrt (E t / (Real.pi * σ₁ ^ 2)) = Real.sqrt (E t / Real.pi) / σ₁ := by
    rw [show E t / (Real.pi * σ₁ ^ 2) = (E t / Real.pi) * (1 / σ₁) ^ 2 by ring,
      Real.sqrt_mul (div_nonneg hEt Real.pi_pos.le), Real.sqrt_sq (by positivity),
      mul_one_div]
  have hsq2 : Real.sqrt (E t / (Real.pi * σ₂ ^ 2)) = Real.sqrt (E t / Real.pi) / σ₂ := by
    rw [show E t / (Real.pi * σ₂ ^ 2) = (E t / Real.pi) * (1 / σ₂) ^ 2 by ring,
      Real.sqrt_mul (div_nonneg hEt Real.pi_pos.le), Real.sqrt_sq (by positivity),
      mul_one_div]
  rw [hsq1, hsq2]
  congr 2; ring

/-- Non-Gaussianity of nontrivial bivariate Gaussian mixtures: whenever `σ₁ ≠ σ₂` (`σ₁ > 0`,
`σ₂ > 0`) and `w ∈ (0, 1)`, the mixture density `ex8MixtureDensity σ₁ σ₂ w` is strictly distinct
at the origin from `planarGaussian σ` with pooled variance `σ ^ 2 = w * σ₁ ^ 2 + (1 - w) * σ₂ ^ 2`.
-/
theorem ex8MixtureDensity_ne_planarGaussian {σ₁ σ₂ w : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hne : σ₁ ≠ σ₂) (hw : w ∈ Ioo (0 : ℝ) 1) :
    ex8MixtureDensity σ₁ σ₂ w ≠ planarGaussian (Real.sqrt (w * σ₁ ^ 2 + (1 - w) * σ₂ ^ 2)) := by
  intro heq
  have h0 := congrFun heq 0
  rw [ex8MixtureDensity_apply, planarGaussian_zero, planarGaussian_zero, planarGaussian_zero] at h0
  have hσ2_pos : 0 < w * σ₁ ^ 2 + (1 - w) * σ₂ ^ 2 := by
    have h1w : 0 < 1 - w := sub_pos.mpr hw.2
    have hw0 : 0 < w := hw.1
    positivity
  rw [Real.sq_sqrt hσ2_pos.le] at h0
  have h_gt : 1 / (w * σ₁ ^ 2 + (1 - w) * σ₂ ^ 2) < w / σ₁ ^ 2 + (1 - w) / σ₂ ^ 2 := by
    have h1w : 0 < 1 - w := sub_pos.mpr hw.2
    have hσsq_ne : σ₁ ^ 2 ≠ σ₂ ^ 2 := fun hsq ↦
      hne ((sq_eq_sq₀ hσ₁.le hσ₂.le).mp hsq)
    have hdiff_pos : 0 < (σ₁ ^ 2 - σ₂ ^ 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hσsq_ne)
    rw [div_lt_iff₀ hσ2_pos]
    have hid : (w / σ₁ ^ 2 + (1 - w) / σ₂ ^ 2) * (w * σ₁ ^ 2 + (1 - w) * σ₂ ^ 2) - 1 =
        w * (1 - w) * (σ₁ ^ 2 - σ₂ ^ 2) ^ 2 / (σ₁ ^ 2 * σ₂ ^ 2) := by
      field_simp [hσ₁.ne', hσ₂.ne']; ring
    have hpos : 0 < w * (1 - w) * (σ₁ ^ 2 - σ₂ ^ 2) ^ 2 / (σ₁ ^ 2 * σ₂ ^ 2) := by
      have hw0 : 0 < w := hw.1
      positivity
    linarith
  have hmul := congrArg (· * (2 * Real.pi)) h0
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have heq' : w / σ₁ ^ 2 + (1 - w) / σ₂ ^ 2 = 1 / (w * σ₁ ^ 2 + (1 - w) * σ₂ ^ 2) := by
    calc w / σ₁ ^ 2 + (1 - w) / σ₂ ^ 2
        = (w * (1 / (2 * Real.pi * σ₁ ^ 2)) + (1 - w) * (1 / (2 * Real.pi * σ₂ ^ 2))) *
            (2 * Real.pi) := by field_simp [hpi, hσ₁.ne', hσ₂.ne']
      _ = (1 / (2 * Real.pi * (w * σ₁ ^ 2 + (1 - w) * σ₂ ^ 2))) * (2 * Real.pi) := hmul
      _ = 1 / (w * σ₁ ^ 2 + (1 - w) * σ₂ ^ 2) := by field_simp [hpi, hσ2_pos.ne']
  exact h_gt.ne' heq'

/-- Small-budget reversal against the true Gaussian-mixture water-filling plan: at `σ₁ = 2`,
`σ₂ = 1 / 2`, `w = 1 / 2`, and `E t = t`, there exists
`t₀ > 0` where the water-filling plan for `ex8MixtureDensity 2 (1 / 2) (1 / 2)` strictly
outperforms `ex8CompositePlan` in true detection probability at `x₀ = 0`. -/
theorem ex8_mixture_early_reversal :
    let π_mix := ex8MixtureDensity 2 (1 / 2) (1 / 2)
    let φStar_mix := waterFillingPlan volume univ π_mix (expSensor 1) (fun t : ℝ ↦ t)
    let φ_comp := ex8CompositePlan 2 (1 / 2) (1 / 2) (fun t : ℝ ↦ t)
    ∃ t₀ > 0,
      trueDetectionProb (expSensor 1) (0 : Plane) (fun x ↦ φ_comp x t₀) <
        trueDetectionProb (expSensor 1) (0 : Plane) (fun x ↦ φStar_mix x t₀) := by
  intro π_mix φStar_mix φ_comp
  let r : ℝ := (67 / 64 : ℝ) / Real.pi
  have hr_pos : 0 < r := by dsimp [r]; positivity
  let t₀ : ℝ := totalInvMarginal volume univ π_mix (expSensor 1) (ENNReal.ofReal r)
  have hπ_mix : IsTargetDensityOn volume univ π_mix :=
    isTargetDensityOn_ex8MixtureDensity (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
  have hd := isRegularDetectionOn_expSensor (univ : Set Plane) zero_lt_one
  have hd_meas := aestronglyMeasurable_detection_mul_of_homogeneous hπ_mix
    (isHomogeneousDetectionOn_expSensor (univ : Set Plane) 1)
  have hmr_zero : marginalReturn univ π_mix (expSensor 1) 0 0 = (68 / 64 : ℝ) / Real.pi := by
    rw [marginalReturn_expSensor_of_mem _ _ (mem_univ _) le_rfl]
    simp only [mul_zero, Real.exp_zero, mul_one]
    change ex8MixtureDensity 2 (1 / 2) (1 / 2) 0 = (68 / 64 : ℝ) / Real.pi
    rw [ex8MixtureDensity_apply, planarGaussian_zero, planarGaussian_zero]
    ring
  have hr_lt_mr0 : r < marginalReturn univ π_mix (expSensor 1) 0 0 := by
    rw [hmr_zero]; dsimp [r]; exact div_lt_div_of_pos_right (by norm_num) Real.pi_pos
  have hpi_mix_cont : Continuous π_mix := by
    have hfun : π_mix = fun x : Plane ↦
        (1 / 2 : ℝ) * ((1 / (2 * Real.pi * 2 ^ 2)) * Real.exp (-‖x‖ ^ 2 / (2 * 2 ^ 2))) +
        (1 - 1 / 2 : ℝ) * ((1 / (2 * Real.pi * (1 / 2) ^ 2)) *
          Real.exp (-‖x‖ ^ 2 / (2 * (1 / 2) ^ 2))) := rfl
    rw [hfun]; fun_prop
  have hm_cont : Continuous (fun x : Plane ↦ marginalReturn univ π_mix (expSensor 1) x 0) := by
    have hfun : (fun x : Plane ↦ marginalReturn univ π_mix (expSensor 1) x 0) = π_mix := by
      ext x; rw [marginalReturn_expSensor_of_mem _ _ (mem_univ x) le_rfl]; simp
    rw [hfun]; exact hpi_mix_cont
  have ht₀_pos : 0 < t₀ := by
    have hopen : IsOpen {x : Plane | r < marginalReturn univ π_mix (expSensor 1) x 0} :=
      isOpen_lt continuous_const hm_cont
    have h0_mem : (0 : Plane) ∈ {x : Plane | r < marginalReturn univ π_mix (expSensor 1) x 0} :=
      hr_lt_mr0
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
    have hball_vol : 0 < volume (Metric.ball (0 : Plane) δ) := by
      rw [volume_ball_fin_two hδ_pos.le]; positivity
    have hlt_max : ENNReal.ofReal r < maxMarginalReturn volume univ π_mix (expSensor 1) := by
      rw [maxMarginalReturn_def]
      by_contra! hle
      have hae : ∀ᵐ x ∂volume.restrict univ,
          ENNReal.ofReal (marginalReturn univ π_mix (expSensor 1) x 0) ≤ ENNReal.ofReal r :=
        (ENNReal.ae_le_essSup (μ := volume.restrict univ) _).mono fun x hx ↦ hx.trans hle
      rw [Measure.restrict_univ, ae_iff] at hae
      have hsub : Metric.ball (0 : Plane) δ ⊆
          {x : Plane | ¬ ENNReal.ofReal (marginalReturn univ π_mix (expSensor 1) x 0) ≤
            ENNReal.ofReal r} := fun x hx ↦ by
        rw [Set.mem_ofPred_eq, not_le]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr_pos.le).mpr (hball hx)
      exact hball_vol.ne' (measure_mono_null hsub hae)
    exact totalInvMarginal_pos_of_lt hπ_mix hd hd_meas (ENNReal.ofReal_pos.mpr hr_pos) hlt_max
  have hQinv : invTotalMarginal volume univ π_mix (expSensor 1) t₀ = ENNReal.ofReal r :=
    invTotalMarginal_eq_ofReal_of_totalInvMarginal_eq hπ_mix hd hd_meas ht₀_pos hr_pos rfl
  have hwf0 : φStar_mix 0 t₀ = Real.log (68 / 67) := by
    dsimp [φStar_mix]
    rw [waterFillingPlan_def, hQinv]
    refine invMarginalReturn_eq_of_marginalReturn_eq hd (mem_univ 0)
      (Real.log_nonneg (by norm_num)) hr_pos ?_
    rw [marginalReturn_expSensor_of_mem _ _ (mem_univ 0) (Real.log_nonneg (by norm_num))]
    change ex8MixtureDensity 2 (1 / 2) (1 / 2) 0 *
        (1 * Real.exp (-1 * Real.log (68 / 67))) = r
    rw [ex8MixtureDensity_apply, planarGaussian_zero, planarGaussian_zero]
    simp only [one_mul, neg_one_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 68 / 67)]
    dsimp [r]; field_simp [Real.pi_pos.ne']; ring
  have hsupp_bound : ∀ x : Plane,
      r < marginalReturn univ π_mix (expSensor 1) x 0 →
        x ∈ Metric.ball (0 : Plane) (1 / Real.sqrt 126) := by
    intro x hgt
    rw [marginalReturn_expSensor_of_mem _ _ (mem_univ x) le_rfl] at hgt
    simp only [mul_zero, Real.exp_zero, mul_one] at hgt
    change r < ex8MixtureDensity 2 (1 / 2) (1 / 2) x at hgt
    rw [ex8MixtureDensity_apply, planarGaussian_def, planarGaussian_def] at hgt
    have hmul : (67 / 64 : ℝ) < (1 / 16 : ℝ) * Real.exp (-‖x‖ ^ 2 / 8) +
        Real.exp (-2 * ‖x‖ ^ 2) := by
      have h_id : (1 / 2 : ℝ) * ((1 / (2 * Real.pi * 2 ^ 2)) * Real.exp (-‖x‖ ^ 2 / (2 * 2 ^ 2))) +
          (1 - 1 / 2) * ((1 / (2 * Real.pi * (1 / 2) ^ 2)) *
            Real.exp (-‖x‖ ^ 2 / (2 * (1 / 2) ^ 2))) =
          ((1 / 16 : ℝ) * Real.exp (-‖x‖ ^ 2 / 8) + Real.exp (-2 * ‖x‖ ^ 2)) / Real.pi := by
        have h1 : -‖x‖ ^ 2 / (2 * (2 : ℝ) ^ 2) = -‖x‖ ^ 2 / 8 := by ring
        have h2 : -‖x‖ ^ 2 / (2 * (1 / 2 : ℝ) ^ 2) = -2 * ‖x‖ ^ 2 := by ring
        rw [h1, h2]
        field_simp [Real.pi_pos.ne']; ring
      rw [h_id] at hgt
      exact (div_lt_div_iff_of_pos_right Real.pi_pos).mp hgt
    have h16 : (1 / 16 : ℝ) * Real.exp (-‖x‖ ^ 2 / 8) ≤ 1 / 16 := by
      have hexp : Real.exp (-‖x‖ ^ 2 / 8) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg ‖x‖)) (by norm_num))
      linarith
    have hexp2 : (63 / 64 : ℝ) < Real.exp (-2 * ‖x‖ ^ 2) := by linarith
    have hexp_inv : Real.exp (2 * ‖x‖ ^ 2) < 64 / 63 := by
      rw [show 2 * ‖x‖ ^ 2 = -(-2 * ‖x‖ ^ 2) by ring, Real.exp_neg]
      exact inv_lt_of_inv_lt₀ (by norm_num) (by simpa using hexp2)
    have hlin : 1 + 2 * ‖x‖ ^ 2 ≤ Real.exp (2 * ‖x‖ ^ 2) := by
      linarith [Real.add_one_le_exp (2 * ‖x‖ ^ 2)]
    have hsq_lt : ‖x‖ ^ 2 < 1 / 126 := by linarith
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm_sq : ‖x‖ ^ 2 < (1 / Real.sqrt 126) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; exact hsq_lt
    have hsqrt_pos : (0 : ℝ) < 1 / Real.sqrt 126 := by positivity
    exact (sq_lt_sq₀ (norm_nonneg x) hsqrt_pos.le).mp hnorm_sq
  have hinv_le : ∀ x : Plane,
      invMarginalReturn univ π_mix (expSensor 1) x (ENNReal.ofReal r) ≤
        (Metric.ball (0 : Plane) (1 / Real.sqrt 126)).indicator (fun _ ↦ (1 / 67 : ℝ)) x := by
    intro x
    by_cases hgt : r < marginalReturn univ π_mix (expSensor 1) x 0
    · have hxB := hsupp_bound x hgt
      rw [indicator_of_mem hxB]
      have h_mr0_le : marginalReturn univ π_mix (expSensor 1) x 0 ≤ (68 / 64 : ℝ) / Real.pi := by
        rw [marginalReturn_expSensor_of_mem _ _ (mem_univ x) le_rfl]
        simp only [mul_zero, Real.exp_zero, mul_one]
        change ex8MixtureDensity 2 (1 / 2) (1 / 2) x ≤ (68 / 64 : ℝ) / Real.pi
        rw [ex8MixtureDensity_apply, planarGaussian_def, planarGaussian_def]
        have he1 : Real.exp (-‖x‖ ^ 2 / (2 * (2 : ℝ) ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sq_nonneg ‖x‖)) (by norm_num))
        have he2 : Real.exp (-‖x‖ ^ 2 / (2 * (1 / 2 : ℝ) ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sq_nonneg ‖x‖)) (by norm_num))
        have hpi : 0 < Real.pi := Real.pi_pos
        have hterm1 : (1 / 2 : ℝ) * ((1 / (2 * Real.pi * 2 ^ 2)) *
            Real.exp (-‖x‖ ^ 2 / (2 * 2 ^ 2))) ≤ (1 / 2 : ℝ) * (1 / (2 * Real.pi * 2 ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (by positivity) he1) (by norm_num)
        have hterm2 : (1 - 1 / 2 : ℝ) * ((1 / (2 * Real.pi * (1 / 2) ^ 2)) *
            Real.exp (-‖x‖ ^ 2 / (2 * (1 / 2) ^ 2))) ≤
            (1 - 1 / 2 : ℝ) * (1 / (2 * Real.pi * (1 / 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (by positivity) he2) (by norm_num)
        have hsum_eq : (1 / 2 : ℝ) * (1 / (2 * Real.pi * 2 ^ 2)) +
            (1 - 1 / 2 : ℝ) * (1 / (2 * Real.pi * (1 / 2) ^ 2)) = (68 / 64 : ℝ) / Real.pi := by
          field_simp [Real.pi_pos.ne']; ring
        linarith
      have hpos := (invMarginalReturn_pos_iff hd x (ENNReal.ofReal_pos.mpr hr_pos)).mpr
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr_pos.le).mpr hgt)
      have hmr_eq := marginalReturn_invMarginalReturn hd (mem_univ x)
        (ENNReal.ofReal_pos.mpr hr_pos) ENNReal.ofReal_ne_top
        (by rw [ENNReal.toReal_ofReal hr_pos.le]; exact hgt.le)
      rw [ENNReal.toReal_ofReal hr_pos.le, marginalReturn_expSensor_of_mem _ _ (mem_univ x) hpos.le]
        at hmr_eq
      have hr_le : r ≤ ((68 / 64 : ℝ) / Real.pi) *
          Real.exp (-invMarginalReturn univ π_mix (expSensor 1) x (ENNReal.ofReal r)) := by
        have hm0 : marginalReturn univ π_mix (expSensor 1) x 0 = π_mix x := by
          rw [marginalReturn_expSensor_of_mem _ _ (mem_univ x) le_rfl]; simp
        have hpi_le : π_mix x ≤ (68 / 64 : ℝ) / Real.pi := hm0 ▸ h_mr0_le
        have hexp_nn : 0 ≤ Real.exp
            (-invMarginalReturn univ π_mix (expSensor 1) x (ENNReal.ofReal r)) :=
          (Real.exp_pos _).le
        have h1 : π_mix x * (1 * Real.exp (-1 * invMarginalReturn univ π_mix (expSensor 1) x
            (ENNReal.ofReal r))) ≤ ((68 / 64 : ℝ) / Real.pi) *
            Real.exp (-invMarginalReturn univ π_mix (expSensor 1) x (ENNReal.ofReal r)) := by
          rw [one_mul, neg_one_mul]
          exact mul_le_mul_of_nonneg_right hpi_le hexp_nn
        exact hmr_eq.symm.trans_le h1
      have hexp_ge : 67 / 68 ≤
          Real.exp (-invMarginalReturn univ π_mix (expSensor 1) x (ENNReal.ofReal r)) := by
        dsimp [r] at hr_le
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hr_le' : (67 / 64 : ℝ) / Real.pi ≤ (68 / 64 : ℝ) / Real.pi *
            Real.exp (-invMarginalReturn univ π_mix (expSensor 1) x (ENNReal.ofReal r)) := hr_le
        have hmul := mul_le_mul_of_nonneg_left hr_le' Real.pi_pos.le
        field_simp [hpi_ne] at hmul
        linarith
      have hy_le_log : invMarginalReturn univ π_mix (expSensor 1) x (ENNReal.ofReal r) ≤
          Real.log (68 / 67) := by
        have h_exp_le : Real.exp (invMarginalReturn univ π_mix (expSensor 1) x (ENNReal.ofReal r)) ≤
            68 / 67 := by
          rw [← inv_inv (Real.exp _), ← Real.exp_neg]
          have hpos_e : 0 < Real.exp (-invMarginalReturn univ π_mix (expSensor 1) x
              (ENNReal.ofReal r)) := Real.exp_pos _
          rw [inv_le_iff_one_le_mul₀ hpos_e]; linarith
        exact Real.exp_le_exp.mp (by rw [Real.exp_log (by norm_num)]; exact h_exp_le)
      have hlog_le : Real.log (68 / 67 : ℝ) ≤ 1 / 67 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 68 / 67)
        linarith
      exact hy_le_log.trans hlog_le
    · rw [invMarginalReturn_ofReal_eq_zero_of_le x hr_pos (not_lt.mp hgt)]
      exact indicator_nonneg (fun _ _ ↦ by norm_num) _
  have ht₀_le : t₀ ≤ Real.pi / 8442 := by
    let B : Set Plane := Metric.ball (0 : Plane) (1 / Real.sqrt 126)
    have hB_meas : MeasurableSet B := measurableSet_ball
    have hint_left : Integrable (fun x : Plane ↦
        invMarginalReturn univ π_mix (expSensor 1) x (ENNReal.ofReal r)) volume := by
      rw [← integrableOn_univ]
      exact integrableOn_invMarginalReturn hπ_mix hd hd_meas (ENNReal.ofReal_pos.mpr hr_pos)
    have hvolB : volume B = ENNReal.ofReal (Real.pi * (1 / Real.sqrt 126) ^ 2) :=
      volume_ball_fin_two (by positivity)
    have hB_fin : volume B < ⊤ := hvolB ▸ ENNReal.ofReal_lt_top
    have hint_right : Integrable (B.indicator (fun _ ↦ (1 / 67 : ℝ))) volume :=
      (integrable_indicator_iff hB_meas).mpr
        (integrableOn_const (C := (1 / 67 : ℝ)) (hs := hB_fin.ne))
    have hmono : (∫ x : Plane,
        invMarginalReturn univ π_mix (expSensor 1) x (ENNReal.ofReal r)) ≤
        ∫ x : Plane, B.indicator (fun _ ↦ (1 / 67 : ℝ)) x :=
      integral_mono hint_left hint_right hinv_le
    have hval_right : (∫ x : Plane, B.indicator (fun _ ↦ (1 / 67 : ℝ)) x) = Real.pi / 8442 := by
      rw [MeasureTheory.integral_indicator hB_meas, setIntegral_const, smul_eq_mul, Measure.real,
        hvolB, ENNReal.toReal_ofReal (by positivity), div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      ring
    have ht₀_eq : t₀ = ∫ x : Plane,
        invMarginalReturn univ π_mix (expSensor 1) x (ENNReal.ofReal r) := by
      dsimp [t₀]; rw [totalInvMarginal_def, MeasureTheory.setIntegral_univ]
    linarith
  have hcomp_lt_wf : φ_comp 0 t₀ < φStar_mix 0 t₀ := by
    rw [hwf0]
    have hcomp0 : φ_comp 0 t₀ = (5 / 4 : ℝ) * Real.sqrt (t₀ / Real.pi) := by
      change ex8CompositePlan 2 (1 / 2) (1 / 2) (fun t : ℝ ↦ t) 0 t₀ =
        (5 / 4 : ℝ) * Real.sqrt (t₀ / Real.pi)
      rw [ex8CompositePlan_apply, waterFillingPlan_planarGaussian (by norm_num) ht₀_pos.le 0,
        waterFillingPlan_planarGaussian (by norm_num) ht₀_pos.le 0]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        sub_zero, max_eq_left (Real.sqrt_nonneg _)]
      have hsq1 : Real.sqrt (t₀ / (Real.pi * 2 ^ 2)) = Real.sqrt (t₀ / Real.pi) / 2 := by
        rw [show t₀ / (Real.pi * (2 : ℝ) ^ 2) = (t₀ / Real.pi) * (1 / 2) ^ 2 by ring,
          Real.sqrt_mul (div_nonneg ht₀_pos.le Real.pi_pos.le), Real.sqrt_sq (by norm_num),
          mul_one_div]
      have hsq2 : Real.sqrt (t₀ / (Real.pi * (1 / 2) ^ 2)) = 2 * Real.sqrt (t₀ / Real.pi) := by
        rw [show t₀ / (Real.pi * (1 / 2 : ℝ) ^ 2) = (t₀ / Real.pi) * 2 ^ 2 by ring,
          Real.sqrt_mul (div_nonneg ht₀_pos.le Real.pi_pos.le), Real.sqrt_sq (by norm_num)]
        ring
      rw [hsq1, hsq2]; ring
    have hsqrt_le : Real.sqrt (t₀ / Real.pi) ≤ 1 / Real.sqrt 8442 := by
      have hdiv : t₀ / Real.pi ≤ 1 / 8442 := by
        rw [div_le_iff₀ Real.pi_pos]; linarith
      calc Real.sqrt (t₀ / Real.pi) ≤ Real.sqrt (1 / 8442) := Real.sqrt_le_sqrt hdiv
        _ = 1 / Real.sqrt 8442 := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have h1_8442 : (1 : ℝ) / Real.sqrt 8442 < 1 / 91 := by
      have h91 : (91 : ℝ) < Real.sqrt 8442 := by
        have hsq : (91 : ℝ) ^ 2 < 8442 := by norm_num
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8442), Real.sqrt_nonneg 8442]
      exact one_div_lt_one_div_of_lt (by norm_num) h91
    have hlog_gt : (1 / 68 : ℝ) < Real.log (68 / 67) := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 67 / 68) (by norm_num)
      have hinv : Real.log (67 / 68 : ℝ) = -Real.log (68 / 67 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      rw [hinv] at h
      linarith
    have hcomp_bound : φ_comp 0 t₀ < 5 / 364 := by
      rw [hcomp0]; linarith
    linarith
  refine ⟨t₀, ht₀_pos, ?_⟩
  rw [trueDetectionProb_apply, trueDetectionProb_apply, expSensor_apply, expSensor_apply]
  have hexp : Real.exp (-1 * φStar_mix 0 t₀) < Real.exp (-1 * φ_comp 0 t₀) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Large-budget dominance over the true Gaussian-mixture water-filling plan: at `σ₁ = 2`,
`σ₂ = 1 / 2`, `w = 1 / 2`, for every `t > 0` with `(16 * Real.pi / 9) * (Real.log 17) ^ 2 < E t`,
`ex8CompositePlan` strictly outperforms the true mixture water-filling plan in true detection
probability at `x₀ = 0`. -/
theorem ex8_mixture_large_budget_lt {E : ℝ → ℝ} (hE : IsEffortSchedule E)
    {t : ℝ} (ht : 0 < t) (hEt_big : (16 * Real.pi / 9) * (Real.log 17) ^ 2 < E t) :
    let π_mix := ex8MixtureDensity 2 (1 / 2) (1 / 2)
    let φStar_mix := waterFillingPlan volume univ π_mix (expSensor 1) E
    let φ_comp := ex8CompositePlan 2 (1 / 2) (1 / 2) E
    trueDetectionProb (expSensor 1) (0 : Plane) (fun x ↦ φStar_mix x t) <
      trueDetectionProb (expSensor 1) (0 : Plane) (fun x ↦ φ_comp x t) := by
  intro π_mix φStar_mix φ_comp
  have hEt_pos : 0 < E t := (isEffortSchedule_iff.mp hE).2.2 t ht
  have hπ_mix : IsTargetDensityOn volume univ π_mix :=
    isTargetDensityOn_ex8MixtureDensity (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
  have hd := isRegularDetectionOn_expSensor (univ : Set Plane) zero_lt_one
  have hd_meas := aestronglyMeasurable_detection_mul_of_homogeneous hπ_mix
    (isHomogeneousDetectionOn_expSensor (univ : Set Plane) 1)
  let r : ℝ := (invTotalMarginal volume univ π_mix (expSensor 1) (E t)).toReal
  have hr_pos : 0 < r := pos_toReal_invTotalMarginal hπ_mix hd hd_meas hEt_pos
  have hQinv_eq : invTotalMarginal volume univ π_mix (expSensor 1) (E t) = ENNReal.ofReal r :=
    (ofReal_toReal_invTotalMarginal hπ_mix hd hd_meas hEt_pos).symm
  have htot_eq : totalInvMarginal volume univ π_mix (expSensor 1) (ENNReal.ofReal r) = E t := by
    rw [← hQinv_eq, totalInvMarginal_invTotalMarginal hπ_mix hd hd_meas hEt_pos.le]
  let A : ℝ := max (Real.log (1 / (16 * Real.pi * r))) 0
  have hA_nn : 0 ≤ A := le_max_right _ _
  have hlb_pt : ∀ x : Plane,
      max (A - (1 / 8 : ℝ) * ‖x‖ ^ 2) 0 ≤
        invMarginalReturn univ π_mix (expSensor 1) x (ENNReal.ofReal r) := by
    intro x
    by_cases hx : 0 < A - (1 / 8 : ℝ) * ‖x‖ ^ 2
    · rw [max_eq_left hx.le]
      have h_log_pos : 0 < Real.log (1 / (16 * Real.pi * r)) := by
        rcases le_or_gt (Real.log (1 / (16 * Real.pi * r))) 0 with hle | hpos
        · have hA0 : A = 0 := max_eq_right hle
          exfalso; linarith [show (0 : ℝ) ≤ (1 / 8 : ℝ) * ‖x‖ ^ 2 by positivity]
        · exact hpos
      have hA_eq : A = Real.log (1 / (16 * Real.pi * r)) := max_eq_left h_log_pos.le
      have hmr_lb : r < marginalReturn univ π_mix (expSensor 1) x (A - (1 / 8 : ℝ) * ‖x‖ ^ 2) := by
        rw [marginalReturn_expSensor_of_mem _ _ (mem_univ x) hx.le]
        change r < ex8MixtureDensity 2 (1 / 2) (1 / 2) x *
            (1 * Real.exp (-1 * (A - (1 / 8 : ℝ) * ‖x‖ ^ 2)))
        rw [ex8MixtureDensity_apply, planarGaussian_def, planarGaussian_def]
        have hexp_A : Real.exp (-A) = 16 * Real.pi * r := by
          rw [hA_eq, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
        have h_term1 : (1 / 2 : ℝ) * ((1 / (2 * Real.pi * 2 ^ 2)) *
            Real.exp (-‖x‖ ^ 2 / (2 * 2 ^ 2))) *
            (1 * Real.exp (-1 * (A - (1 / 8 : ℝ) * ‖x‖ ^ 2))) = r := by
          have hexp_eq : Real.exp (-‖x‖ ^ 2 / (2 * (2 : ℝ) ^ 2)) *
              Real.exp (-1 * (A - (1 / 8 : ℝ) * ‖x‖ ^ 2)) = Real.exp (-A) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (1 / 2 : ℝ) * ((1 / (2 * Real.pi * 2 ^ 2)) * Real.exp (-‖x‖ ^ 2 / (2 * 2 ^ 2))) *
                (1 * Real.exp (-1 * (A - (1 / 8 : ℝ) * ‖x‖ ^ 2)))
              = (1 / (16 * Real.pi)) * (Real.exp (-‖x‖ ^ 2 / (2 * 2 ^ 2)) *
                  Real.exp (-1 * (A - (1 / 8 : ℝ) * ‖x‖ ^ 2))) := by ring
            _ = (1 / (16 * Real.pi)) * Real.exp (-A) := by rw [hexp_eq]
            _ = (1 / (16 * Real.pi)) * (16 * Real.pi * r) := by rw [hexp_A]
            _ = r := by field_simp [Real.pi_pos.ne']
        have hpos_t2 : 0 < (1 - 1 / 2 : ℝ) * ((1 / (2 * Real.pi * (1 / 2) ^ 2)) *
            Real.exp (-‖x‖ ^ 2 / (2 * (1 / 2) ^ 2))) *
            (1 * Real.exp (-1 * (A - (1 / 8 : ℝ) * ‖x‖ ^ 2))) := by positivity
        linarith [show ((1 / 2 : ℝ) * ((1 / (2 * Real.pi * 2 ^ 2)) *
            Real.exp (-‖x‖ ^ 2 / (2 * 2 ^ 2))) +
            (1 - 1 / 2 : ℝ) * ((1 / (2 * Real.pi * (1 / 2) ^ 2)) *
              Real.exp (-‖x‖ ^ 2 / (2 * (1 / 2) ^ 2)))) *
            (1 * Real.exp (-1 * (A - (1 / 8 : ℝ) * ‖x‖ ^ 2))) =
            (1 / 2 : ℝ) * ((1 / (2 * Real.pi * 2 ^ 2)) *
              Real.exp (-‖x‖ ^ 2 / (2 * 2 ^ 2))) *
              (1 * Real.exp (-1 * (A - (1 / 8 : ℝ) * ‖x‖ ^ 2))) +
            (1 - 1 / 2 : ℝ) * ((1 / (2 * Real.pi * (1 / 2) ^ 2)) *
              Real.exp (-‖x‖ ^ 2 / (2 * (1 / 2) ^ 2))) *
              (1 * Real.exp (-1 * (A - (1 / 8 : ℝ) * ‖x‖ ^ 2))) by ring]
      exact ((lt_invMarginalReturn_iff hd x (ENNReal.ofReal_pos.mpr hr_pos) hx.le).mpr
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr_pos.le).mpr hmr_lb)).le
    · rw [max_eq_right (not_lt.mp hx)]
      exact invMarginalReturn_nonneg univ π_mix (expSensor 1) x _
  have hint_left : Integrable (fun x : Plane ↦ max (A - (1 / 8 : ℝ) * ‖x‖ ^ 2) 0) volume := by
    rw [← integrableOn_univ]
    exact (isAllocationOn_quadraticCap A (by norm_num)).2.2
  have hint_right : Integrable (fun x : Plane ↦
      invMarginalReturn univ π_mix (expSensor 1) x (ENNReal.ofReal r)) volume := by
    rw [← integrableOn_univ]
    exact integrableOn_invMarginalReturn hπ_mix hd hd_meas (ENNReal.ofReal_pos.mpr hr_pos)
  have htot_lb : 4 * Real.pi * A ^ 2 ≤ E t := by
    have hmono := integral_mono hint_left hint_right hlb_pt
    have hcost_val : (∫ x : Plane, max (A - (1 / 8 : ℝ) * ‖x‖ ^ 2) 0) = 4 * Real.pi * A ^ 2 := by
      rw [← MeasureTheory.setIntegral_univ, ← effortCost_def,
        effortCost_quadraticCap hA_nn (by norm_num)]
      ring
    have htot_val : (∫ x : Plane,
        invMarginalReturn univ π_mix (expSensor 1) x (ENNReal.ofReal r)) = E t := by
      rw [← MeasureTheory.setIntegral_univ, ← totalInvMarginal_def, htot_eq]
    linarith
  have hA_le_sqrt : A ≤ Real.sqrt (E t / (4 * Real.pi)) := by
    have hA_sq : A ^ 2 ≤ E t / (4 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA_nn).symm
      _ ≤ Real.sqrt (E t / (4 * Real.pi)) := Real.sqrt_le_sqrt hA_sq
  have hwf0_eq : φStar_mix 0 t = max (Real.log (17 / (16 * Real.pi * r))) 0 := by
    dsimp [φStar_mix]
    rw [waterFillingPlan_def, hQinv_eq]
    have hmr0 : marginalReturn univ π_mix (expSensor 1) 0 0 = (17 / 16 : ℝ) / Real.pi := by
      rw [marginalReturn_expSensor_of_mem _ _ (mem_univ 0) le_rfl]
      simp only [mul_zero, Real.exp_zero, mul_one]
      change ex8MixtureDensity 2 (1 / 2) (1 / 2) 0 = (17 / 16 : ℝ) / Real.pi
      rw [ex8MixtureDensity_apply, planarGaussian_zero, planarGaussian_zero]
      ring
    by_cases hlt : r < (17 / 16 : ℝ) / Real.pi
    · have hlog_pos : 0 < Real.log (17 / (16 * Real.pi * r)) := by
        apply Real.log_pos
        rw [one_lt_div (by positivity)]
        have hmul := mul_lt_mul_of_pos_right hlt Real.pi_pos
        field_simp [Real.pi_pos.ne'] at hmul
        linarith
      rw [max_eq_left hlog_pos.le]
      refine invMarginalReturn_eq_of_marginalReturn_eq hd (mem_univ 0) hlog_pos.le hr_pos ?_
      rw [marginalReturn_expSensor_of_mem _ _ (mem_univ 0) hlog_pos.le]
      change ex8MixtureDensity 2 (1 / 2) (1 / 2) 0 *
          (1 * Real.exp (-1 * Real.log (17 / (16 * Real.pi * r)))) = r
      rw [ex8MixtureDensity_apply, planarGaussian_zero, planarGaussian_zero]
      simp only [one_mul, neg_one_mul, Real.exp_neg, Real.exp_log (by positivity :
        (0 : ℝ) < 17 / (16 * Real.pi * r))]
      field_simp [Real.pi_pos.ne']; ring
    · have hle : (17 / 16 : ℝ) / Real.pi ≤ r := not_lt.mp hlt
      have hlog_le : Real.log (17 / (16 * Real.pi * r)) ≤ 0 := by
        apply Real.log_nonpos (by positivity)
        rw [div_le_one (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hle Real.pi_pos.le
        field_simp [Real.pi_pos.ne'] at hmul
        linarith
      rw [max_eq_right hlog_le]
      exact invMarginalReturn_ofReal_eq_zero_of_le 0 hr_pos (hmr0 ▸ hle)
  have hwf0_le : φStar_mix 0 t ≤ Real.log 17 + Real.sqrt (E t / (4 * Real.pi)) := by
    rw [hwf0_eq]
    have hlog_split : Real.log (17 / (16 * Real.pi * r)) =
        Real.log 17 + Real.log (1 / (16 * Real.pi * r)) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; ring
    have hlog17_pos : 0 < Real.log 17 := Real.log_pos (by norm_num)
    have h1 : Real.log (17 / (16 * Real.pi * r)) ≤ Real.log 17 + A := by
      rw [hlog_split]; linarith [le_max_left (Real.log (1 / (16 * Real.pi * r))) 0]
    have h2 : (0 : ℝ) ≤ Real.log 17 + A := by linarith
    exact (max_le h1 h2).trans (by linarith)
  have hcomp0_eq : φ_comp 0 t = (5 / 4 : ℝ) * Real.sqrt (E t / Real.pi) := by
    change ex8CompositePlan 2 (1 / 2) (1 / 2) E 0 t = (5 / 4 : ℝ) * Real.sqrt (E t / Real.pi)
    rw [ex8CompositePlan_apply, waterFillingPlan_planarGaussian (by norm_num) hEt_pos.le 0,
      waterFillingPlan_planarGaussian (by norm_num) hEt_pos.le 0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero, max_eq_left (Real.sqrt_nonneg _)]
    have hsq1 : Real.sqrt (E t / (Real.pi * 2 ^ 2)) = Real.sqrt (E t / Real.pi) / 2 := by
      rw [show E t / (Real.pi * (2 : ℝ) ^ 2) = (E t / Real.pi) * (1 / 2) ^ 2 by ring,
        Real.sqrt_mul (div_nonneg hEt_pos.le Real.pi_pos.le), Real.sqrt_sq (by norm_num),
        mul_one_div]
    have hsq2 : Real.sqrt (E t / (Real.pi * (1 / 2) ^ 2)) = 2 * Real.sqrt (E t / Real.pi) := by
      rw [show E t / (Real.pi * (1 / 2 : ℝ) ^ 2) = (E t / Real.pi) * 2 ^ 2 by ring,
        Real.sqrt_mul (div_nonneg hEt_pos.le Real.pi_pos.le), Real.sqrt_sq (by norm_num)]
      ring
    rw [hsq1, hsq2]; ring
  have hsqrt_4pi : Real.sqrt (E t / (4 * Real.pi)) = (1 / 2 : ℝ) * Real.sqrt (E t / Real.pi) := by
    rw [show E t / (4 * Real.pi) = (E t / Real.pi) * (1 / 2) ^ 2 by ring,
      Real.sqrt_mul (div_nonneg hEt_pos.le Real.pi_pos.le), Real.sqrt_sq (by norm_num)]
    ring
  have hlog17_lt : Real.log 17 < (3 / 4 : ℝ) * Real.sqrt (E t / Real.pi) := by
    have hlog17_pos : 0 < Real.log 17 := Real.log_pos (by norm_num)
    have h_div : (Real.log 17) ^ 2 < ((3 / 4 : ℝ) * Real.sqrt (E t / Real.pi)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hEt_pos.le Real.pi_pos.le)]
      have hmul : (16 * Real.pi / 9) * (Real.log 17) ^ 2 < E t := hEt_big
      have hdiv_pi := (div_lt_div_iff_of_pos_right Real.pi_pos).mpr hmul
      calc (Real.log 17) ^ 2
          = (9 / 16 : ℝ) * (((16 * Real.pi / 9) * (Real.log 17) ^ 2) / Real.pi) := by
            field_simp [Real.pi_pos.ne']
        _ < (9 / 16 : ℝ) * (E t / Real.pi) := mul_lt_mul_of_pos_left hdiv_pi (by norm_num)
        _ = (3 / 4 : ℝ) ^ 2 * (E t / Real.pi) := by norm_num
    nlinarith [Real.sqrt_nonneg (E t / Real.pi)]
  have hwf_lt_comp : φStar_mix 0 t < φ_comp 0 t := by
    rw [hsqrt_4pi] at hwf0_le
    rw [hcomp0_eq]
    linarith
  rw [trueDetectionProb_apply, trueDetectionProb_apply, expSensor_apply, expSensor_apply]
  have hexp : Real.exp (-1 * φ_comp 0 t) < Real.exp (-1 * φStar_mix 0 t) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Variance-pooled Gaussian comparison: for any `σ₁, σ₂ > 0`
with `σ₁ ≠ σ₂`, `w ∈ (0, 1)`, and `hE : IsEffortSchedule E`, with pooled standard deviation
`σ := Real.sqrt (w * σ₁ ^ 2 + (1 - w) * σ₂ ^ 2)`, the composite search plan
`ex8CompositePlan σ₁ σ₂ w E` strictly outperforms `waterFillingPlan` for `planarGaussian σ` in
true detection probability at `x₀ = 0` for all `t > 0`. -/
theorem ex8_variancePooled_trueDetectionProb_lt {σ₁ σ₂ w : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hne : σ₁ ≠ σ₂) (hw : w ∈ Ioo (0 : ℝ) 1) {E : ℝ → ℝ} (hE : IsEffortSchedule E)
    {t : ℝ} (ht : 0 < t) :
    let σ : ℝ := Real.sqrt (w * σ₁ ^ 2 + (1 - w) * σ₂ ^ 2)
    trueDetectionProb (expSensor 1) (0 : Plane)
        (fun x ↦ waterFillingPlan volume univ (planarGaussian σ) (expSensor 1) E x t) <
      trueDetectionProb (expSensor 1) (0 : Plane) (fun x ↦ ex8CompositePlan σ₁ σ₂ w E x t) := by
  intro σ
  have hEt_pos : 0 < E t := (isEffortSchedule_iff.mp hE).2.2 t ht
  have h1w : 0 < 1 - w := sub_pos.mpr hw.2
  have hσ2_pos : 0 < w * σ₁ ^ 2 + (1 - w) * σ₂ ^ 2 := by
    have hw0 : 0 < w := hw.1; positivity
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ2_pos
  rw [trueDetectionProb_waterFillingPlan_planarGaussian hσ_pos hEt_pos.le,
    ex8_trueDetectionProb_compositePlan hσ₁ hσ₂ hEt_pos.le]
  have hsqrt_pool : Real.sqrt (E t / (Real.pi * σ ^ 2)) =
      (1 / σ) * Real.sqrt (E t / Real.pi) := by
    rw [show E t / (Real.pi * σ ^ 2) = (E t / Real.pi) * (1 / σ) ^ 2 by ring,
      Real.sqrt_mul (div_nonneg hEt_pos.le Real.pi_pos.le), Real.sqrt_sq (by positivity)]
    ring
  have h_inv_ineq : 1 / σ < w / σ₁ + (1 - w) / σ₂ := by
    have h_pos_sum : 0 < w / σ₁ + (1 - w) / σ₂ := by
      have hw0 : 0 < w := hw.1; positivity
    have h_sq_lt : (1 / σ) ^ 2 < (w / σ₁ + (1 - w) / σ₂) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hσ2_pos.le, ← sub_pos]
      have h_num_pos : 0 < (w / σ₁ + (1 - w) / σ₂) ^ 2 * (w * σ₁ ^ 2 + (1 - w) * σ₂ ^ 2) - 1 := by
        have hid : (w / σ₁ + (1 - w) / σ₂) ^ 2 * (w * σ₁ ^ 2 + (1 - w) * σ₂ ^ 2) - 1 =
            w * (1 - w) * (σ₁ - σ₂) ^ 2 *
              (w * (2 * σ₁ * σ₂ + σ₂ ^ 2) + (1 - w) * (σ₁ ^ 2 + 2 * σ₁ * σ₂)) /
              (σ₁ ^ 2 * σ₂ ^ 2) := by
          field_simp [hσ₁.ne', hσ₂.ne']; ring
        rw [hid]
        have hdiff_pos : 0 < (σ₁ - σ₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        have hw0 : 0 < w := hw.1
        positivity
      have h_eq : (w / σ₁ + (1 - w) / σ₂) ^ 2 - 1 / (w * σ₁ ^ 2 + (1 - w) * σ₂ ^ 2) =
          ((w / σ₁ + (1 - w) / σ₂) ^ 2 * (w * σ₁ ^ 2 + (1 - w) * σ₂ ^ 2) - 1) /
            (w * σ₁ ^ 2 + (1 - w) * σ₂ ^ 2) := by
        field_simp [hσ2_pos.ne']
      rw [h_eq]
      exact div_pos h_num_pos hσ2_pos
    nlinarith
  rw [hsqrt_pool]
  have hsqrt_pos : 0 < Real.sqrt (E t / Real.pi) := Real.sqrt_pos.mpr (div_pos hEt_pos Real.pi_pos)
  have hexp : Real.exp (-(w / σ₁ + (1 - w) / σ₂) * Real.sqrt (E t / Real.pi)) <
      Real.exp (-((1 / σ) * Real.sqrt (E t / Real.pi))) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith

/-- Concrete variance-pooled Gaussian corollary at `σ₁ = 2`, `σ₂ = 1 / 2`, `w = 1 / 2`
(where `σ ^ 2 = 17 / 8`) for any effort schedule `E` and all `t > 0`. -/
theorem ex8_paperParams_variancePooled_trueDetectionProb_lt {E : ℝ → ℝ}
    (hE : IsEffortSchedule E) {t : ℝ} (ht : 0 < t) :
    let σ : ℝ := Real.sqrt (17 / 8)
    trueDetectionProb (expSensor 1) (0 : Plane)
        (fun x ↦ waterFillingPlan volume univ (planarGaussian σ) (expSensor 1) E x t) <
      trueDetectionProb (expSensor 1) (0 : Plane)
        (fun x ↦ ex8CompositePlan 2 (1 / 2) (1 / 2) E x t) := by
  have h := ex8_variancePooled_trueDetectionProb_lt (σ₁ := 2) (σ₂ := 1 / 2) (w := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hE ht
  have hpool : (1 / 2 : ℝ) * 2 ^ 2 + (1 - 1 / 2) * (1 / 2) ^ 2 = 17 / 8 := by norm_num
  rw [show (Real.sqrt (17 / 8) : ℝ) = Real.sqrt ((1 / 2 : ℝ) * 2 ^ 2 + (1 - 1 / 2) * (1 / 2) ^ 2)
    by rw [hpool]]
  exact h

end Example8

end Papers.arxiv_2601_00350
