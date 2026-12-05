module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj Bhagwat, William E. Strawderman,
   Edward I. George, "Proper Bayes minimax multiple shrinkage estimation", arXiv:2607.23717,
   https://arxiv.org/abs/2607.23717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23717.MultipleShrinkage
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rescaled Strawderman Priors, Incomplete Gamma Shrinkage, and Sufficient Scaling Analysis

This module formalizes the rescaled Strawderman family of hierarchical normal variance mixture
priors, its exact Baranchik shrinkage function in integral and lower incomplete gamma forms,
strict monotonicity and asymptotic supremum, allowable parameter ranges and threshold integral
equation, proper Bayes minimaxity for multiple shrinkage estimation in dimension `d ≥ 5`,
monotone likelihood ratio ordering in the mixing parameter `α`, optimal choice of `ρ` and
sufficient scaling bounds, two-target symmetric target-axis geometry, Monte Carlo risk-difference
unbiasedness, and a concrete unconditional witness in `ℝ^5`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_23717.strawdermanMixingDensity`,
  `Papers.arxiv_2607_23717.integral_strawdermanMixingDensity_eq_one`,
  `Papers.arxiv_2607_23717.isProbabilityMeasure_mixingMeasure_strawderman`,
  `Papers.arxiv_2607_23717.absolutelyContinuousOnInterval_strawdermanMixingDensity`,
  `Papers.arxiv_2607_23717.logDerivShrinkage_strawdermanMixingDensity`:
  Strawderman mixing density `h_α(λ) = (1 - α) λ^{-α}` on `(0, 1)`, normalization, local absolute
  continuity, and constant score `ℓ_α(λ) = α`.
- `Papers.arxiv_2607_23717.strawdermanUpperBound`,
  `Papers.arxiv_2607_23717.varianceMixtureShrinkageFun_strawderman_eq_sub_div_shifted`,
  `Papers.arxiv_2607_23717.varianceMixtureShrinkageFun_strawderman_eq_sub_div_integral`,
  `Papers.arxiv_2607_23717.integral_rpow_mul_exp_eq_lowerIncompleteGamma`,
  `Papers.arxiv_2607_23717.varianceMixtureShrinkageFun_strawderman_eq_lowerIncompleteGamma`,
  `Papers.arxiv_2607_23717.strictMonoOn_varianceMixtureShrinkageFun_strawderman`,
  `Papers.arxiv_2607_23717.tendsto_varianceMixtureShrinkageFun_strawderman_atTop`,
  `Papers.arxiv_2607_23717.sSup_varianceMixtureShrinkageFun_strawderman`:
  upper bound `b_α = d + 2 - 2 α`, integral and `TauCeti.lowerIncompleteGamma` representations of
  `r_α(t)`, strict monotonicity on `[0, ∞)`, and exact limit and supremum `b_α`.
- `Papers.arxiv_2607_23717.strawdermanRhoMax`,
  `Papers.arxiv_2607_23717.strawdermanThreshold`,
  `Papers.arxiv_2607_23717.three_sub_div_two_lt_and_le_strawdermanRhoMax_iff`,
  `Papers.arxiv_2607_23717.integral_strawdermanThreshold_eq`,
  `Papers.arxiv_2607_23717.integral_exp_eq_one_div_two_sub_iff_eq_strawdermanThreshold`,
  `Papers.arxiv_2607_23717.isBayesEstimator_and_isMinimaxEstimator_strawdermanMultiplePrior`:
  allowable `(α, ρ)` region, unique positive threshold `t_α` solving
  `∫_{(0,1)} λ^{d/2 - α} exp(t_α (1 - λ) / 2) dλ = 1 / (2 - α)`, and proper Bayes minimaxity.
- `Papers.arxiv_2607_23717.varianceMixtureShrinkageFun_strawderman_antitone_alpha`,
  `Papers.arxiv_2607_23717.strawdermanThreshold_mono_alpha`,
  `Papers.arxiv_2607_23717.strictAntiOn_one_add_one_div_sq`,
  `Papers.arxiv_2607_23717.sInf_one_add_one_div_sq_Ioo`,
  `Papers.arxiv_2607_23717.strawdermanSufficientScale`,
  `Papers.arxiv_2607_23717.strawdermanSufficientScale_rhoMax`,
  `isBayesEstimator_and_isMinimaxEstimator_strawdermanMultiplePrior_of_rhoMax_lt_one`,
  `isBayesEstimator_and_isMinimaxEstimator_strawdermanMultiplePrior_of_one_le_rhoMax`:
  antitonicity of `r_α` and monotonicity of `t_α` in `α`, optimal `ρ` analysis, and `ρ`-free
  sufficient scaling bounds in both regimes `ρ_max < 1` and `ρ_max ≥ 1`.
- `Papers.arxiv_2607_23717.onesVec`, `Papers.arxiv_2607_23717.symmetricTwoTargets`,
  `Papers.arxiv_2607_23717.maxTargetDistSq_symmetricTwoTargets`,
  `Papers.arxiv_2607_23717.empiricalRiskDiff`,
  `Papers.arxiv_2607_23717.integral_empiricalRiskDiff`,
  `Papers.arxiv_2607_23717.isBayesEstimator_and_isMinimaxEstimator_strawderman_five_example`:
  symmetric target-axis geometry, unbiasedness of the Monte Carlo excess-risk estimator, and an
  explicit two-target proper Bayes minimax witness in `ℝ^5` (`d = 5, α = 3 / 4, D = 1, a = 41`).

## Source correspondence

Corresponds to Section 5 (Example 2, ) and Section 6
(, including Subsections ,
, and ,
eq. ) of Pankaj Bhagwat, William E. Strawderman, and
Edward I. George, "Proper Bayes minimax multiple shrinkage estimation", `arXiv:2607.23717`:
- Section 5, Example : `strawdermanMixingDensity`,
  `integral_strawdermanMixingDensity_eq_one`, `isProbabilityMeasure_mixingMeasure_strawderman`,
  `logDerivShrinkage_strawdermanMixingDensity`, `strawdermanUpperBound`, `strawdermanRhoMax`,
  `strawdermanThreshold`, `integral_strawdermanThreshold_eq`,
  `isBayesEstimator_and_isMinimaxEstimator_strawdermanMultiplePrior`.
- Section 6, radial kernel, incomplete-gamma shrinkage formula,
  symmetric two-target geometry, and Monte Carlo risk-difference estimator:
  `rescaledVarianceMixtureProfile_strawderman`,
  `integral_rpow_mul_exp_eq_lowerIncompleteGamma`,
  `varianceMixtureShrinkageFun_strawderman_eq_lowerIncompleteGamma`,
  `adaptiveShrinkageWeight_two_equal`, `multipleShrinkageEstimator_two_equal`,
  `onesVec`, `symmetricTwoTargets`, `maxTargetDistSq_symmetricTwoTargets`,
  `empiricalRiskDiff`, `integral_empiricalRiskDiff`, `integral_empiricalRiskDiff_strawderman`.
- Subsection 6.1:
  `varianceMixtureShrinkageFun_strawderman_eq_sub_div_integral`,
  `varianceMixtureShrinkageFun_strawderman_antitone_alpha`, `strawdermanThreshold_mono_alpha`.
- Subsections 6.2 & 6.3 (, ,
  eq. ): `strictAntiOn_one_add_one_div_sq`,
  `sInf_one_add_one_div_sq_Ioo`, `strawdermanSufficientScale`,
  `strawdermanSufficientScale_rhoMax`,
  `isBayesEstimator_and_isMinimaxEstimator_strawdermanMultiplePrior_of_rhoMax_lt_one`,
  `isBayesEstimator_and_isMinimaxEstimator_strawdermanMultiplePrior_of_one_le_rhoMax`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace Gradient

namespace Papers.arxiv_2607_23717

/-! ### 1. Strawderman Mixing Density and Regularity -/

/-- The Strawderman mixing density `h_α(λ) = (1 - α) λ^{-α}` on `(0, 1)` for `α < 1`. -/
def strawdermanMixingDensity (α l : ℝ) : ℝ := (1 - α) * l ^ (-α)

/-- Definitional unfolding of `strawdermanMixingDensity`. -/
theorem strawdermanMixingDensity_def (α l : ℝ) :
    strawdermanMixingDensity α l = (1 - α) * l ^ (-α) := rfl

/-- Pointwise evaluation of `strawdermanMixingDensity`. -/
@[simp, grind =]
theorem strawdermanMixingDensity_apply (α l : ℝ) :
    strawdermanMixingDensity α l = (1 - α) * l ^ (-α) := rfl

/-- Strict positivity of `strawdermanMixingDensity α` on `(0, 1)` when `α < 1`. -/
theorem strawdermanMixingDensity_pos {α l : ℝ} (hα : α < 1) (hl : l ∈ Ioo (0 : ℝ) 1) :
    0 < strawdermanMixingDensity α l :=
  mul_pos (sub_pos.mpr hα) (Real.rpow_pos_of_pos hl.1 (-α))

/-- Nonnegativity of `strawdermanMixingDensity α` on `[0, ∞)` when `α ≤ 1`. -/
theorem strawdermanMixingDensity_nonneg {α l : ℝ} (hα : α ≤ 1) (hl : 0 ≤ l) :
    0 ≤ strawdermanMixingDensity α l :=
  mul_nonneg (sub_nonneg.mpr hα) (Real.rpow_nonneg hl (-α))

/-- Pointwise scalar derivative of `strawdermanMixingDensity α` at any `λ > 0`. -/
theorem hasDerivAt_strawdermanMixingDensity (α : ℝ) {l : ℝ} (hl : 0 < l) :
    HasDerivAt (strawdermanMixingDensity α) ((1 - α) * (-α * l ^ (-α - 1))) l :=
  (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hl.ne')).const_mul (1 - α)

/-- Derivative of `strawdermanMixingDensity α` at `λ > 0`. -/
theorem deriv_strawdermanMixingDensity (α : ℝ) {l : ℝ} (hl : 0 < l) :
    deriv (strawdermanMixingDensity α) l = (1 - α) * (-α * l ^ (-α - 1)) :=
  (hasDerivAt_strawdermanMixingDensity α hl).deriv

/-- Smoothness of `strawdermanMixingDensity α` on any closed interval `[u, v]` with `0 < u`. -/
theorem contDiffOn_strawdermanMixingDensity (α : ℝ) {n : WithTop ℕ∞} {u v : ℝ} (hu : 0 < u) :
    ContDiffOn ℝ n (strawdermanMixingDensity α) (Icc u v) :=
  contDiffOn_const.mul (ContDiffOn.rpow_const_of_ne contDiffOn_id fun _ hl ↦ (hu.trans_le hl.1).ne')

/-- Local absolute continuity of `strawdermanMixingDensity α` on every compact subinterval
`[u, v] ⊂ (0, ∞)` (`0 < u ≤ v`), and in particular for `0 < u ≤ v < 1`. -/
theorem absolutelyContinuousOnInterval_strawdermanMixingDensity (α : ℝ) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) :
    AbsolutelyContinuousOnInterval (strawdermanMixingDensity α) u v :=
  (uIcc_of_le huv ▸ contDiffOn_strawdermanMixingDensity (n := 1) α hu)
    |>.absolutelyContinuousOnInterval

private lemma integrableOn_rpow_Ioo {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun l : ℝ ↦ l ^ p) (Ioo (0 : ℝ) 1) volume :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hp

/-- Integrability of `strawdermanMixingDensity α` on `(0, 1)` for `α < 1`. -/
theorem integrableOn_strawdermanMixingDensity {α : ℝ} (hα : α < 1) :
    IntegrableOn (strawdermanMixingDensity α) (Ioo (0 : ℝ) 1) volume :=
  (integrableOn_rpow_Ioo (by linarith : -1 < -α)).const_mul (1 - α)

/-- Exact normalization `∫_{(0,1)} h_α(λ) dλ = 1` for `α < 1`. -/
theorem integral_strawdermanMixingDensity_eq_one {α : ℝ} (hα : α < 1) :
    ∫ l in Ioo (0 : ℝ) 1, strawdermanMixingDensity α l = 1 := by
  calc ∫ l in Ioo (0 : ℝ) 1, strawdermanMixingDensity α l
      = (1 - α) * ∫ l in (0 : ℝ)..1, l ^ (-α) := by
        simp_rw [strawdermanMixingDensity_def]
        rw [integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo]
    _ = (1 - α) * ((1 ^ (-α + 1) - (0 : ℝ) ^ (-α + 1)) / (-α + 1)) := by
        rw [integral_rpow (Or.inl (by linarith : -1 < -α))]
    _ = 1 := by
        rw [Real.one_rpow, Real.zero_rpow (by linarith : -α + 1 ≠ 0), sub_zero,
          show -α + 1 = 1 - α by ring, mul_div_cancel₀ _ (sub_pos.mpr hα).ne']

/-- For `α < 1`, `mixingMeasure (strawdermanMixingDensity α)` is a proper probability measure on
`(0, 1)`. -/
theorem isProbabilityMeasure_mixingMeasure_strawderman {α : ℝ} (hα : α < 1) :
    IsProbabilityMeasure (mixingMeasure (strawdermanMixingDensity α)) :=
  isProbabilityMeasure_mixingMeasure (fun _ hl ↦ (strawdermanMixingDensity_pos hα hl).le)
    (integral_strawdermanMixingDensity_eq_one hα)

/-- For `α < 1`, the single-target rescaled Strawderman prior `varianceMixturePrior` is a proper
probability measure for every scale `a` and center `θ₀`. -/
theorem isProbabilityMeasure_varianceMixturePrior_strawderman {d : ℕ} {α : ℝ} (hα : α < 1)
    (a : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (varianceMixturePrior (strawdermanMixingDensity α) a θ₀) := by
  have := isProbabilityMeasure_mixingMeasure_strawderman hα
  exact isProbabilityMeasure_varianceMixturePrior a θ₀

/-- For `α < 1` and nonnegative weights summing to `1`, the Strawderman multiple-shrinkage mixture
prior `varianceMixtureMultiplePrior` is a proper probability measure. -/
theorem isProbabilityMeasure_varianceMixtureMultiplePrior_strawderman {d k : ℕ} {w : Fin k → ℝ}
    (θ : Fin k → EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα : α < 1) (a : ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    IsProbabilityMeasure (varianceMixtureMultiplePrior w θ (strawdermanMixingDensity α) a) := by
  have := isProbabilityMeasure_mixingMeasure_strawderman hα
  exact isProbabilityMeasure_varianceMixtureMultiplePrior θ a hw_nonneg hw_sum

/-- Constant logarithmic derivative score `ℓ_α(λ) = -λ h_α'(λ) / h_α(λ) = α` on `(0, 1)` whenever
`α ≠ 1` (in particular for `α < 1`). -/
theorem logDerivShrinkage_strawdermanMixingDensity_of_ne_one {α l : ℝ} (hα : α ≠ 1) (hl : 0 < l) :
    logDerivShrinkage (strawdermanMixingDensity α) l = α := by
  rw [logDerivShrinkage_def, deriv_strawdermanMixingDensity α hl, strawdermanMixingDensity_def,
    Real.rpow_sub_one hl.ne']
  field_simp [sub_ne_zero.mpr hα.symm, (Real.rpow_pos_of_pos hl (-α)).ne', hl.ne']

/-- Exact score `logDerivShrinkage (strawdermanMixingDensity α) l = α` on `(0, 1)` for `α < 1`. -/
theorem logDerivShrinkage_strawdermanMixingDensity {α l : ℝ} (hα : α < 1)
    (hl : l ∈ Ioo (0 : ℝ) 1) :
    logDerivShrinkage (strawdermanMixingDensity α) l = α :=
  logDerivShrinkage_strawdermanMixingDensity_of_ne_one hα.ne hl.1

/-- Monotonicity of `logDerivShrinkage (strawdermanMixingDensity α)` on `(0, 1)` for `α < 1`. -/
theorem monotoneOn_logDerivShrinkage_strawdermanMixingDensity {α : ℝ} (hα : α < 1) :
    MonotoneOn (logDerivShrinkage (strawdermanMixingDensity α)) (Ioo (0 : ℝ) 1) := by
  intro l₁ hl₁ l₂ hl₂ _
  rw [logDerivShrinkage_strawdermanMixingDensity hα hl₁,
    logDerivShrinkage_strawdermanMixingDensity hα hl₂]

/-- Integrability of `λ^{d / 2} h_α(λ) |ℓ_α(λ)|` on `(0, 1)` for `α < d / 2 + 1`
(which holds in particular whenever `α < 1`). -/
theorem integrableOn_rpow_strawdermanMixingDensity_mul_abs_logDerivShrinkage {d : ℕ} {α : ℝ}
    (hα : α < (d : ℝ) / 2 + 1) :
    IntegrableOn (fun l ↦ l ^ ((d : ℝ) / 2) * strawdermanMixingDensity α l *
      |logDerivShrinkage (strawdermanMixingDensity α) l|) (Ioo (0 : ℝ) 1) volume := by
  by_cases hα1 : α = 1
  · subst hα1
    exact (integrableOn_zero (μ := volume)).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioo
  · have hint : IntegrableOn (fun l : ℝ ↦ ((1 - α) * |α|) * l ^ ((d : ℝ) / 2 - α))
        (Ioo (0 : ℝ) 1) volume :=
      (integrableOn_rpow_Ioo (by linarith : -1 < (d : ℝ) / 2 - α)).const_mul ((1 - α) * |α|)
    refine hint.congr_fun (fun l hl ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [logDerivShrinkage_strawdermanMixingDensity_of_ne_one hα1 hl.1,
      strawdermanMixingDensity_def, show (d : ℝ) / 2 - α = (d : ℝ) / 2 + -α by ring,
      Real.rpow_add hl.1 ((d : ℝ) / 2) (-α)]
    ring

/-- Boundary limit `lim_{λ → 0⁺} λ^{d / 2 + 1} h_α(λ) = 0` for `α < d / 2 + 1`
(which holds in particular whenever `α < 1`). -/
theorem tendsto_rpow_strawdermanMixingDensity_nhdsWithin_zero {d : ℕ} {α : ℝ}
    (hα : α < (d : ℝ) / 2 + 1) :
    Tendsto (fun l ↦ l ^ ((d : ℝ) / 2 + 1) * strawdermanMixingDensity α l) (𝓝[>] 0) (𝓝 0) := by
  set p : ℝ := (d : ℝ) / 2 + 1 - α
  have hp : 0 < p := by simp only [p]; linarith
  have hc : Tendsto (fun l : ℝ ↦ l ^ p) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
  have ht : Tendsto (fun l : ℝ ↦ (1 - α) * l ^ p) (𝓝[>] 0) (𝓝 ((1 - α) * 0)) :=
    (hc.mono_left nhdsWithin_le_nhds).const_mul (1 - α)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l (hl : 0 < l)
  dsimp only [p]
  rw [strawdermanMixingDensity_def,
    show (d : ℝ) / 2 + 1 - α = ((d : ℝ) / 2 + 1) + -α by ring,
    Real.rpow_add hl ((d : ℝ) / 2 + 1) (-α)]
  ring

/-- Left boundary limit `lim_{λ → 1⁻} h_α(λ) = 1 - α`. -/
theorem tendsto_strawdermanMixingDensity_nhdsWithin_one (α : ℝ) :
    Tendsto (strawdermanMixingDensity α) (𝓝[<] 1) (𝓝 (1 - α)) := by
  have hc : ContinuousAt (strawdermanMixingDensity α) 1 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero))
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

/-! ### 2. Closed-Form Shrinkage Function, Incomplete Gamma Bridge, and Asymptotics -/

/-- Sharp asymptotic upper bound `b_α = d + 2 - 2 α` of the Strawderman shrinkage function. -/
def strawdermanUpperBound (d : ℕ) (α : ℝ) : ℝ := (d : ℝ) + 2 - 2 * α

/-- Definitional unfolding of `strawdermanUpperBound`. -/
theorem strawdermanUpperBound_def (d : ℕ) (α : ℝ) :
    strawdermanUpperBound d α = (d : ℝ) + 2 - 2 * α := rfl

/-- Evaluation of `strawdermanUpperBound`. -/
@[simp, grind =]
theorem strawdermanUpperBound_apply (d : ℕ) (α : ℝ) :
    strawdermanUpperBound d α = (d : ℝ) + 2 - 2 * α := rfl

private lemma integral_rpow_strawderman_mul (p α : ℝ) (g : ℝ → ℝ) :
    (∫ l in Ioo (0 : ℝ) 1, l ^ p * strawdermanMixingDensity α l * g l) =
      (1 - α) * ∫ l in Ioo (0 : ℝ) 1, l ^ (p - α) * g l := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun l hl ↦ ?_
  rw [strawdermanMixingDensity_def, show p - α = p + -α by ring, Real.rpow_add hl.1 p (-α)]
  ring

private lemma integrableOn_strawderman_tilted {p : ℝ} (hp : -1 < p) (c : ℝ) :
    IntegrableOn (fun l : ℝ ↦ l ^ p * Real.exp (c * l)) (Ioo (0 : ℝ) 1) volume := by
  have hcont : ContinuousOn (fun l : ℝ ↦ Real.exp (c * l)) (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hi : IntervalIntegrable (fun l : ℝ ↦ l ^ p * Real.exp (c * l)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' hp).mul_continuousOn
      (uIcc_of_le (zero_le_one' ℝ) ▸ hcont)
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi).mono_set
    Ioo_subset_Ioc_self

private lemma integrableOn_strawderman_shifted {p : ℝ} (hp : -1 < p) (t : ℝ) :
    IntegrableOn (fun l : ℝ ↦ l ^ p * Real.exp (t * (1 - l) / 2)) (Ioo (0 : ℝ) 1) volume := by
  have hi : IntegrableOn (fun l : ℝ ↦ Real.exp (t / 2) * (l ^ p * Real.exp (-t / 2 * l)))
      (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_strawderman_tilted hp (-t / 2)).const_mul (Real.exp (t / 2))
  refine hi.congr_fun (fun l _ ↦ ?_) measurableSet_Ioo
  dsimp only
  calc Real.exp (t / 2) * (l ^ p * Real.exp (-t / 2 * l))
      = l ^ p * (Real.exp (t / 2) * Real.exp (-t / 2 * l)) := by ring
    _ = l ^ p * Real.exp (t * (1 - l) / 2) := by rw [← Real.exp_add]; congr 2; ring

private lemma integral_strawderman_tilted_pos {p : ℝ} (hp : -1 < p) (c : ℝ) :
    0 < ∫ l in Ioo (0 : ℝ) 1, l ^ p * Real.exp (c * l) := by
  have hint := integrableOn_strawderman_tilted hp c
  have hae : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun l : ℝ ↦ l ^ p * Real.exp (c * l) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    exact mul_nonneg (Real.rpow_nonneg hl.1.le p) (Real.exp_pos _).le
  rw [integral_pos_iff_support_of_nonneg_ae hae hint]
  have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (fun l : ℝ ↦ l ^ p * Real.exp (c * l)) :=
    fun l hl ↦ (mul_pos (Real.rpow_pos_of_pos hl.1 p) (Real.exp_pos _)).ne'
  calc (0 : ℝ≥0∞) < ENNReal.ofReal (1 - 0) := by simp
    _ = volume (Ioo (0 : ℝ) 1) := Real.volume_Ioo.symm
    _ = (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo (0 : ℝ) 1) := by simp
    _ ≤ (volume.restrict (Ioo (0 : ℝ) 1))
          (Function.support fun l : ℝ ↦ l ^ p * Real.exp (c * l)) := measure_mono hsub

private lemma integral_strawderman_shifted_eq_exp_mul {p : ℝ} (t : ℝ) :
    (∫ l in Ioo (0 : ℝ) 1, l ^ p * Real.exp (t * (1 - l) / 2)) =
      Real.exp (t / 2) * ∫ l in Ioo (0 : ℝ) 1, l ^ p * Real.exp (-(l * t) / 2) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun l _ ↦ ?_
  calc l ^ p * Real.exp (t * (1 - l) / 2)
      = l ^ p * Real.exp (t / 2 + -(l * t) / 2) := by congr 2; ring
    _ = Real.exp (t / 2) * (l ^ p * Real.exp (-(l * t) / 2)) := by rw [Real.exp_add]; ring

private lemma integral_strawderman_shifted_pos {p : ℝ} (hp : -1 < p) (t : ℝ) :
    0 < ∫ l in Ioo (0 : ℝ) 1, l ^ p * Real.exp (t * (1 - l) / 2) := by
  rw [integral_strawderman_shifted_eq_exp_mul]
  have heq : (∫ l in Ioo (0 : ℝ) 1, l ^ p * Real.exp (-(l * t) / 2)) =
      ∫ l in Ioo (0 : ℝ) 1, l ^ p * Real.exp ((-t / 2) * l) :=
    setIntegral_congr_fun measurableSet_Ioo fun l _ ↦ by congr 2; ring
  rw [heq]
  exact mul_pos (Real.exp_pos _) (integral_strawderman_tilted_pos hp (-t / 2))

/-- Unscaled radial marginal profile of the Strawderman prior:
`f_{h_α}(t) = (2π)^{-d/2} (1 - α) ∫_{(0,1)} λ^{d/2 - α} exp(-λ t / 2) dλ`. -/
theorem varianceMixtureProfile_strawderman (d : ℕ) (α t : ℝ) :
    varianceMixtureProfile d (strawdermanMixingDensity α) t =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (1 - α) *
        ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 - α) * Real.exp (-(l * t) / 2) := by
  rw [varianceMixtureProfile_def,
    integral_rpow_strawderman_mul ((d : ℝ) / 2) α (fun l ↦ Real.exp (-(l * t) / 2))]; ring

/-- Rescaled radial marginal profile of the Strawderman prior:
`f_{h_α, a}(t) = (2π a)^{-d/2} (1 - α) ∫_{(0,1)} λ^{d/2 - α} exp(-λ t / (2 a)) dλ`. -/
theorem rescaledVarianceMixtureProfile_strawderman (d : ℕ) (α a t : ℝ) :
    rescaledVarianceMixtureProfile d (strawdermanMixingDensity α) a t =
      (2 * Real.pi * a) ^ (-(d : ℝ) / 2) * (1 - α) *
        ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 - α) * Real.exp (-(l * t) / (2 * a)) := by
  rw [rescaledVarianceMixtureProfile_def,
    integral_rpow_strawderman_mul ((d : ℝ) / 2) α (fun l ↦ Real.exp (-(l * t) / (2 * a)))]; ring

/-- Ratio-of-integrals formula for the Strawderman shrinkage function when `α < 1`:
`r_α(t) = t * (∫_{(0,1)} λ^{d/2 + 1 - α} exp(-λ t / 2) dλ) /
  (∫_{(0,1)} λ^{d/2 - α} exp(-λ t / 2) dλ)`. -/
theorem varianceMixtureShrinkageFun_strawderman_eq_div_integral (d : ℕ) {α : ℝ} (hα : α < 1)
    (t : ℝ) :
    varianceMixtureShrinkageFun d (strawdermanMixingDensity α) t =
      t * (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 + 1 - α) * Real.exp (-(l * t) / 2)) /
        (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 - α) * Real.exp (-(l * t) / 2)) := by
  rw [varianceMixtureShrinkageFun_eq_div_integral d (integrableOn_strawdermanMixingDensity hα) t,
    integral_rpow_strawderman_mul ((d : ℝ) / 2 + 1) α (fun l ↦ Real.exp (-(l * t) / 2)),
    integral_rpow_strawderman_mul ((d : ℝ) / 2) α (fun l ↦ Real.exp (-(l * t) / 2)),
    show t * ((1 - α) * ∫ l in Ioo (0 : ℝ) 1,
        l ^ ((d : ℝ) / 2 + 1 - α) * Real.exp (-(l * t) / 2)) =
      (1 - α) * (t * ∫ l in Ioo (0 : ℝ) 1,
        l ^ ((d : ℝ) / 2 + 1 - α) * Real.exp (-(l * t) / 2)) by ring,
    mul_div_mul_left _ _ (sub_pos.mpr hα).ne']

/-- Shifted integral representation of the Strawderman shrinkage function for `α < 1` and `t > 0`:
`r_α(t) = d + 2 - 2 α - 2 / ∫_{(0,1)} λ^{d/2 - α} exp(t (1 - λ) / 2) dλ`. -/
theorem varianceMixtureShrinkageFun_strawderman_eq_sub_div_shifted (d : ℕ) {α t : ℝ}
    (hα : α < 1) (ht : 0 < t) :
    varianceMixtureShrinkageFun d (strawdermanMixingDensity α) t =
      (d : ℝ) + 2 - 2 * α -
        2 / (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 - α) * Real.exp (t * (1 - l) / 2)) := by
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hα_d : α < (d : ℝ) / 2 + 1 := by linarith
  have hae : (fun _ : ℝ ↦ α) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      logDerivShrinkage (strawdermanMixingDensity α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    exact (logDerivShrinkage_strawdermanMixingDensity hα hl).symm
  rw [varianceMixtureShrinkageFun_eq_sub_expectation d
    (integrableOn_strawdermanMixingDensity hα)
    (fun _ hl ↦ strawdermanMixingDensity_pos hα hl)
    (fun _ _ hu huv _ ↦ absolutelyContinuousOnInterval_strawdermanMixingDensity α hu huv)
    hae (integrableOn_rpow_strawdermanMixingDensity_mul_abs_logDerivShrinkage hα_d)
    (tendsto_rpow_strawdermanMixingDensity_nhdsWithin_zero hα_d)
    (tendsto_strawdermanMixingDensity_nhdsWithin_one α) ht]
  have hden_pos : 0 < ∫ l in Ioo (0 : ℝ) 1,
      l ^ ((d : ℝ) / 2) * strawdermanMixingDensity α l * Real.exp (-(l * t) / 2) := by
    rw [integral_rpow_strawderman_mul ((d : ℝ) / 2) α (fun l ↦ Real.exp (-(l * t) / 2))]
    have heq : (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 - α) * Real.exp (-(l * t) / 2)) =
        ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 - α) * Real.exp ((-t / 2) * l) :=
      setIntegral_congr_fun measurableSet_Ioo fun l _ ↦ by congr 2; ring
    rw [heq]
    exact mul_pos (sub_pos.mpr hα)
      (integral_strawderman_tilted_pos (by linarith : -1 < (d : ℝ) / 2 - α) (-t / 2))
  have hnum_eq :
      (∫ l in Ioo (0 : ℝ) 1,
          α * l ^ ((d : ℝ) / 2) * strawdermanMixingDensity α l * Real.exp (-(l * t) / 2)) =
        α * ∫ l in Ioo (0 : ℝ) 1,
          l ^ ((d : ℝ) / 2) * strawdermanMixingDensity α l * Real.exp (-(l * t) / 2) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  rw [hnum_eq, mul_div_cancel_right₀ α hden_pos.ne',
    integral_rpow_strawderman_mul ((d : ℝ) / 2) α (fun l ↦ Real.exp (t * (1 - l) / 2)),
    show 2 * (1 - α) = (1 - α) * 2 by ring, mul_div_mul_left _ _ (sub_pos.mpr hα).ne']

/-- Unshifted integral representation of the Strawderman shrinkage function for `α < 1` and `t > 0`:
`r_α(t) = d + 2 - 2 α - 2 exp(-t / 2) / ∫_{(0,1)} λ^{d/2 - α} exp(-λ t / 2) dλ`. -/
theorem varianceMixtureShrinkageFun_strawderman_eq_sub_div_integral (d : ℕ) {α t : ℝ}
    (hα : α < 1) (ht : 0 < t) :
    varianceMixtureShrinkageFun d (strawdermanMixingDensity α) t =
      (d : ℝ) + 2 - 2 * α -
        2 * Real.exp (-t / 2) /
          (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 - α) * Real.exp (-(l * t) / 2)) := by
  rw [varianceMixtureShrinkageFun_strawderman_eq_sub_div_shifted d hα ht,
    integral_strawderman_shifted_eq_exp_mul]
  congr 1
  have hexp : Real.exp (-t / 2) = (Real.exp (t / 2))⁻¹ := by
    rw [show -t / 2 = -(t / 2) by ring, Real.exp_neg]
  rw [hexp, div_mul_eq_div_div, div_eq_mul_inv 2 (Real.exp (t / 2))]

/-- Strict positivity of the incomplete-gamma denominator `γ(d / 2 + 1 - α, t / 2)` for `α < 1`
and `t > 0`. -/
theorem lowerIncompleteGamma_strawderman_pos (d : ℕ) {α t : ℝ} (hα : α < 1) (ht : 0 < t) :
    0 < TauCeti.lowerIncompleteGamma ((d : ℝ) / 2 + 1 - α) (t / 2) := by
  have hs : 0 < (d : ℝ) / 2 + 1 - α := by
    have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  simpa using TauCeti.strictMonoOn_lowerIncompleteGamma hs (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr (half_pos ht).le) (half_pos ht)

/-- Change-of-variables evaluation of the Strawderman Laplace integral via
`TauCeti.lowerIncompleteGamma`: for `t > 0`,
`∫_{(0,1)} λ^{d/2 - α} exp(-λ t / 2) dλ = (t / 2)^{-(d/2 + 1 - α)} γ(d/2 + 1 - α, t / 2)`. -/
theorem integral_rpow_mul_exp_eq_lowerIncompleteGamma (d : ℕ) (α : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 - α) * Real.exp (-(l * t) / 2)) =
      (t / 2) ^ (-((d : ℝ) / 2 + 1 - α)) *
        TauCeti.lowerIncompleteGamma ((d : ℝ) / 2 + 1 - α) (t / 2) := by
  set s : ℝ := (d : ℝ) / 2 + 1 - α
  set x : ℝ := t / 2
  have hx : 0 < x := half_pos ht
  have hs_sub : s - 1 = (d : ℝ) / 2 - α := by simp [s]; ring
  have hcomp : (∫ u in (0 : ℝ)..x, u ^ (s - 1) * Real.exp (-u)) =
      x * (x ^ (s - 1) * ∫ l in (0 : ℝ)..1, l ^ (s - 1) * Real.exp (-(x * l))) := by
    have h1 := intervalIntegral.smul_integral_comp_mul_left
      (f := fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-u)) (a := (0 : ℝ)) (b := 1) x
    rw [mul_zero, mul_one, smul_eq_mul] at h1
    rw [← h1]; congr 1
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun l hl ↦ by
      rw [Real.mul_rpow hx.le hl.1.le, mul_assoc]
  rw [TauCeti.lowerIncompleteGamma_eq_integral hx.le, ← hs_sub]
  have hioo : (∫ l in Ioo (0 : ℝ) 1, l ^ (s - 1) * Real.exp (-(l * t) / 2)) =
      ∫ l in (0 : ℝ)..1, l ^ (s - 1) * Real.exp (-(x * l)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun l _ ↦ by congr 2; simp only [x]; ring
  rw [hioo, hcomp]
  have hpow : x ^ (-s) * (x * x ^ (s - 1)) = 1 := by
    calc x ^ (-s) * (x * x ^ (s - 1))
        = x ^ (-s) * (x ^ (1 : ℝ) * x ^ (s - 1)) := by rw [Real.rpow_one]
      _ = x ^ (-s + (1 + (s - 1))) := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      _ = 1 := by rw [show -s + (1 + (s - 1)) = 0 by ring, Real.rpow_zero]
  calc (∫ l in (0 : ℝ)..1, l ^ (s - 1) * Real.exp (-(x * l)))
      = (x ^ (-s) * (x * x ^ (s - 1))) *
          ∫ l in (0 : ℝ)..1, l ^ (s - 1) * Real.exp (-(x * l)) := by rw [hpow, one_mul]
    _ = x ^ (-s) * (x * (x ^ (s - 1) *
          ∫ l in (0 : ℝ)..1, l ^ (s - 1) * Real.exp (-(x * l)))) := by ring

/-- Exact closed-form expression of the Strawderman shrinkage function via
`TauCeti.lowerIncompleteGamma`: for `α < 1` and `t > 0`,
`r_α(t) = d + 2 - 2 α - 2 exp(-t / 2) (t / 2)^{d/2 + 1 - α} / γ(d/2 + 1 - α, t / 2)`. -/
theorem varianceMixtureShrinkageFun_strawderman_eq_lowerIncompleteGamma (d : ℕ) {α t : ℝ}
    (hα : α < 1) (ht : 0 < t) :
    varianceMixtureShrinkageFun d (strawdermanMixingDensity α) t =
      (d : ℝ) + 2 - 2 * α -
        2 * Real.exp (-t / 2) * (t / 2) ^ ((d : ℝ) / 2 + 1 - α) /
          TauCeti.lowerIncompleteGamma ((d : ℝ) / 2 + 1 - α) (t / 2) := by
  rw [varianceMixtureShrinkageFun_strawderman_eq_sub_div_integral d hα ht,
    integral_rpow_mul_exp_eq_lowerIncompleteGamma d α ht]
  congr 1; rw [Real.rpow_neg (half_pos ht).le, div_mul_eq_div_div, div_inv_eq_mul]

/-- Closed-form expression for `rescaledVarianceMixtureProfile` of the Strawderman prior in terms
of `TauCeti.lowerIncompleteGamma` for `a > 0` and `t > 0`. -/
theorem rescaledVarianceMixtureProfile_strawderman_eq_lowerIncompleteGamma (d : ℕ) (α : ℝ)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    rescaledVarianceMixtureProfile d (strawdermanMixingDensity α) a t =
      (2 * Real.pi * a) ^ (-(d : ℝ) / 2) * (1 - α) *
        (t / (2 * a)) ^ (-((d : ℝ) / 2 + 1 - α)) *
          TauCeti.lowerIncompleteGamma ((d : ℝ) / 2 + 1 - α) (t / (2 * a)) := by
  rw [rescaledVarianceMixtureProfile_strawderman]
  simp_rw [show ∀ l : ℝ, -(l * t) / (2 * a) = -(l * (t / a)) / 2 from fun l ↦ by ring]
  rw [integral_rpow_mul_exp_eq_lowerIncompleteGamma d α (div_pos ht ha),
    show (t / a) / 2 = t / (2 * a) by ring]; ring

/-- Strict positivity `0 < r_α(t)` of the Strawderman shrinkage function for `α < 1` and `t > 0`. -/
theorem varianceMixtureShrinkageFun_strawderman_pos (d : ℕ) {α t : ℝ}
    (hα : α < 1) (ht : 0 < t) :
    0 < varianceMixtureShrinkageFun d (strawdermanMixingDensity α) t := by
  rw [varianceMixtureShrinkageFun_strawderman_eq_div_integral d hα t]
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hpos : ∀ q : ℝ, -1 < q → 0 < ∫ l in Ioo (0 : ℝ) 1, l ^ q * Real.exp (-(l * t) / 2) :=
    fun q hq ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioo fun l _ ↦
        show l ^ q * Real.exp (-(l * t) / 2) = l ^ q * Real.exp ((-t / 2) * l) by congr 2; ring]
      exact integral_strawderman_tilted_pos hq (-t / 2)
  exact div_pos (mul_pos ht (hpos _ (by linarith))) (hpos _ (by linarith))

/-- Strict monotonicity of the Strawderman shrinkage function `r_α` on `[0, ∞)` for `α < 1`. -/
theorem strictMonoOn_varianceMixtureShrinkageFun_strawderman (d : ℕ) {α : ℝ} (hα : α < 1) :
    StrictMonoOn (varianceMixtureShrinkageFun d (strawdermanMixingDensity α)) (Ici 0) := by
  intro t₁ ht₁ t₂ _ ht₁₂
  rcases eq_or_lt_of_le (ht₁ : 0 ≤ t₁) with rfl | ht₁_pos
  · rw [varianceMixtureShrinkageFun_zero]
    exact varianceMixtureShrinkageFun_strawderman_pos d hα ht₁₂
  · have ht₂_pos : 0 < t₂ := ht₁_pos.trans ht₁₂
    rw [varianceMixtureShrinkageFun_strawderman_eq_sub_div_shifted d hα ht₁_pos,
      varianceMixtureShrinkageFun_strawderman_eq_sub_div_shifted d hα ht₂_pos]
    set p : ℝ := (d : ℝ) / 2 - α
    have hp : -1 < p := by
      have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
      simp only [p]; linarith
    have hi₁ := integrableOn_strawderman_shifted hp t₁
    have hi₂ := integrableOn_strawderman_shifted hp t₂
    have hdiff_pos : 0 < ∫ l in Ioo (0 : ℝ) 1,
        (l ^ p * Real.exp (t₂ * (1 - l) / 2) - l ^ p * Real.exp (t₁ * (1 - l) / 2)) := by
      have hae : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun l : ℝ ↦
          l ^ p * Real.exp (t₂ * (1 - l) / 2) - l ^ p * Real.exp (t₁ * (1 - l) / 2) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hl.2]))
          (Real.rpow_nonneg hl.1.le p))
      rw [integral_pos_iff_support_of_nonneg_ae hae (hi₂.sub hi₁)]
      have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (fun l : ℝ ↦
          l ^ p * Real.exp (t₂ * (1 - l) / 2) - l ^ p * Real.exp (t₁ * (1 - l) / 2)) := fun l hl ↦
        (sub_pos.mpr (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [hl.2]))
          (Real.rpow_pos_of_pos hl.1 p))).ne'
      calc (0 : ℝ≥0∞) < ENNReal.ofReal (1 - 0) := by simp
        _ = (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo (0 : ℝ) 1) := by simp [Real.volume_Ioo]
        _ ≤ (volume.restrict (Ioo (0 : ℝ) 1))
              (Function.support fun l : ℝ ↦ l ^ p * Real.exp (t₂ * (1 - l) / 2) -
                l ^ p * Real.exp (t₁ * (1 - l) / 2)) := measure_mono hsub
    rw [integral_sub hi₂ hi₁] at hdiff_pos
    linarith [div_lt_div_of_pos_left zero_lt_two (integral_strawderman_shifted_pos hp t₁)
      (sub_pos.mp hdiff_pos)]

/-- Monotonicity of `varianceMixtureShrinkageFun d (strawdermanMixingDensity α)` on `[0, ∞)` for
`α < 1`. -/
theorem monotoneOn_varianceMixtureShrinkageFun_strawderman (d : ℕ) {α : ℝ} (hα : α < 1) :
    MonotoneOn (varianceMixtureShrinkageFun d (strawdermanMixingDensity α)) (Ici 0) :=
  (strictMonoOn_varianceMixtureShrinkageFun_strawderman d hα).monotoneOn

/-- Antitonicity of `t ↦ r_α(t) / t` on `(0, ∞)` for `α < 1`. -/
theorem antitoneOn_varianceMixtureShrinkageFun_strawderman_div (d : ℕ) {α : ℝ} (hα : α < 1) :
    AntitoneOn (fun t ↦ varianceMixtureShrinkageFun d (strawdermanMixingDensity α) t / t)
      (Ioi 0) :=
  antitoneOn_varianceMixtureShrinkageFun_div d (integrableOn_strawdermanMixingDensity hα)
    (fun _ hl ↦ strawdermanMixingDensity_pos hα hl)

/-- Strict upper bound `r_α(t) < strawdermanUpperBound d α` at every `t ≥ 0` when `α < 1`. -/
theorem varianceMixtureShrinkageFun_strawderman_lt_upperBound (d : ℕ) {α t : ℝ}
    (hα : α < 1) (ht : 0 ≤ t) :
    varianceMixtureShrinkageFun d (strawdermanMixingDensity α) t < strawdermanUpperBound d α := by
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [varianceMixtureShrinkageFun_zero, strawdermanUpperBound_def]; linarith
  · rw [varianceMixtureShrinkageFun_strawderman_eq_sub_div_shifted d hα ht_pos,
      strawdermanUpperBound_def]
    have hpos := div_pos zero_lt_two
      (integral_strawderman_shifted_pos (p := (d : ℝ) / 2 - α) (by linarith) t)
    linarith

/-- Global nonnegativity and upper bound `0 ≤ r_α(t) ≤ strawdermanUpperBound d α` on `[0, ∞)`
for `α < 1`. -/
theorem varianceMixtureShrinkageFun_strawderman_bounds (d : ℕ) {α t : ℝ}
    (hα : α < 1) (ht : 0 ≤ t) :
    0 ≤ varianceMixtureShrinkageFun d (strawdermanMixingDensity α) t ∧
      varianceMixtureShrinkageFun d (strawdermanMixingDensity α) t ≤ strawdermanUpperBound d α :=
  ⟨(varianceMixtureShrinkageFun_nonneg_and_le_self d (integrableOn_strawdermanMixingDensity hα)
      (fun _ hl ↦ strawdermanMixingDensity_pos hα hl) ht).1,
    (varianceMixtureShrinkageFun_strawderman_lt_upperBound d hα ht).le⟩

/-- Exact limit at infinity `lim_{t → ∞} r_α(t) = d + 2 - 2 α` for `α < 1`. -/
theorem tendsto_varianceMixtureShrinkageFun_strawderman_atTop (d : ℕ) {α : ℝ} (hα : α < 1) :
    Tendsto (varianceMixtureShrinkageFun d (strawdermanMixingDensity α))
      atTop (𝓝 (strawdermanUpperBound d α)) := by
  set s : ℝ := (d : ℝ) / 2 + 1 - α
  have hs : 0 < s := by
    have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    simp only [s]; linarith
  have hhalf : Tendsto (fun t : ℝ ↦ t / 2) atTop atTop := tendsto_id.atTop_div_const zero_lt_two
  have hnum : Tendsto (fun t : ℝ ↦ 2 * ((t / 2) ^ s * Real.exp (-1 * (t / 2))))
      atTop (𝓝 (2 * 0)) :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s 1 zero_lt_one).comp hhalf).const_mul 2
  rw [mul_zero] at hnum
  have hden : Tendsto (fun t : ℝ ↦ TauCeti.lowerIncompleteGamma s (t / 2))
      atTop (𝓝 (Real.Gamma s)) := (TauCeti.tendsto_lowerIncompleteGamma_atTop hs).comp hhalf
  have hquot : Tendsto
      (fun t : ℝ ↦ 2 * ((t / 2) ^ s * Real.exp (-1 * (t / 2))) /
        TauCeti.lowerIncompleteGamma s (t / 2)) atTop (𝓝 (0 / Real.Gamma s)) :=
    hnum.div hden (Real.Gamma_pos_of_pos hs).ne'
  rw [zero_div] at hquot
  have hlim := tendsto_const_nhds (x := strawdermanUpperBound d α) |>.sub hquot
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [varianceMixtureShrinkageFun_strawderman_eq_lowerIncompleteGamma d hα ht,
    strawdermanUpperBound_def]
  dsimp only [s]; congr 2; rw [show -1 * (t / 2) = -t / 2 by ring]; ring

/-- Exact supremum `sup_{t ≥ 0} r_α(t) = d + 2 - 2 α` for `α < 1`. -/
theorem sSup_varianceMixtureShrinkageFun_strawderman (d : ℕ) {α : ℝ} (hα : α < 1) :
    sSup (varianceMixtureShrinkageFun d (strawdermanMixingDensity α) '' Ici 0) =
      strawdermanUpperBound d α := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨0, 0, le_rfl, by simp⟩ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩; exact (varianceMixtureShrinkageFun_strawderman_bounds d hα ht).2
  · intro c hc
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp
      ((tendsto_varianceMixtureShrinkageFun_strawderman_atTop d hα).eventually (Ioi_mem_nhds hc))
    exact ⟨varianceMixtureShrinkageFun d (strawdermanMixingDensity α) (max 0 t₀),
      ⟨max 0 t₀, le_max_left 0 t₀, rfl⟩, ht₀ (max 0 t₀) (le_max_right 0 t₀)⟩

/-! ### 3. Allowable Parameter Ranges, Threshold Equation, and Proper Bayes Minimaxity -/

/-- Upper bound `ρ_max(d, α) = (d - 6 + 2 α) / (4 (2 - α))` on the covering parameter `ρ` in the
Strawderman multiple-shrinkage minimaxity theorem. -/
def strawdermanRhoMax (d : ℕ) (α : ℝ) : ℝ := ((d : ℝ) - 6 + 2 * α) / (4 * (2 - α))

/-- Definitional unfolding of `strawdermanRhoMax`. -/
theorem strawdermanRhoMax_def (d : ℕ) (α : ℝ) :
    strawdermanRhoMax d α = ((d : ℝ) - 6 + 2 * α) / (4 * (2 - α)) := rfl

/-- Evaluation of `strawdermanRhoMax`. -/
@[simp, grind =]
theorem strawdermanRhoMax_apply (d : ℕ) (α : ℝ) :
    strawdermanRhoMax d α = ((d : ℝ) - 6 + 2 * α) / (4 * (2 - α)) := rfl

/-- Critical minimaxity threshold `t_α = inf {t > 0 : r_α(t) ≥ d - 2}` for the Strawderman
shrinkage function. -/
def strawdermanThreshold (d : ℕ) (α : ℝ) : ℝ :=
  varianceMixtureThreshold d (strawdermanMixingDensity α)

/-- Definitional unfolding of `strawdermanThreshold`. -/
theorem strawdermanThreshold_def (d : ℕ) (α : ℝ) :
    strawdermanThreshold d α = varianceMixtureThreshold d (strawdermanMixingDensity α) := rfl

/-- For `α < 1`, the lower inequality `d - 2 < b_α` holds automatically in every dimension `d`. -/
theorem sub_two_lt_strawdermanUpperBound (d : ℕ) {α : ℝ} (hα : α < 1) :
    (d : ℝ) - 2 < strawdermanUpperBound d α := by rw [strawdermanUpperBound_def]; linarith

/-- Equivalence `b_α < 2 (d - 2) ↔ 3 - d / 2 < α` for the Strawderman upper bound. -/
theorem strawdermanUpperBound_lt_two_mul_sub_two_iff (d : ℕ) (α : ℝ) :
    strawdermanUpperBound d α < 2 * ((d : ℝ) - 2) ↔ 3 - (d : ℝ) / 2 < α := by
  rw [strawdermanUpperBound_def]; constructor <;> intro h <;> linarith

/-- Existence of an allowable parameter `α < 1` with `b_α < 2 (d - 2)` implies `d ≥ 5`. -/
theorem strawdermanUpperBound_lt_imp_five_le {d : ℕ} {α : ℝ} (hα : α < 1)
    (hhi : strawdermanUpperBound d α < 2 * ((d : ℝ) - 2)) : 5 ≤ d := by
  have hlo := (strawdermanUpperBound_lt_two_mul_sub_two_iff d α).mp hhi
  exact Nat.lt_iff_add_one_le.mp (by exact_mod_cast (by linarith : (4 : ℝ) < (d : ℝ)) : 4 < d)

/-- In dimension `d = 5`, `b_α < 2 (d - 2)` is equivalent to `1 / 2 < α`. -/
theorem strawdermanUpperBound_five_lt_iff (α : ℝ) :
    strawdermanUpperBound 5 α < 2 * (((5 : ℕ) : ℝ) - 2) ↔ 1 / 2 < α := by
  rw [strawdermanUpperBound_lt_two_mul_sub_two_iff]; norm_num

/-- In dimension `d = 6`, `b_α < 2 (d - 2)` is equivalent to `0 < α`. -/
theorem strawdermanUpperBound_six_lt_iff (α : ℝ) :
    strawdermanUpperBound 6 α < 2 * (((6 : ℕ) : ℝ) - 2) ↔ 0 < α := by
  rw [strawdermanUpperBound_lt_two_mul_sub_two_iff]; norm_num

private lemma three_sub_div_two_lt_of_seven_le {d : ℕ} {α : ℝ} (hd : 7 ≤ d) (hα0 : 0 ≤ α) :
    3 - (d : ℝ) / 2 < α := by
  have hd_cast : (7 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith

/-- In dimension `d ≥ 7`, every `α ≥ 0` satisfies `b_α < 2 (d - 2)`. -/
theorem strawdermanUpperBound_lt_of_seven_le {d : ℕ} {α : ℝ} (hd : 7 ≤ d) (hα0 : 0 ≤ α) :
    strawdermanUpperBound d α < 2 * ((d : ℝ) - 2) :=
  (strawdermanUpperBound_lt_two_mul_sub_two_iff d α).mpr (three_sub_div_two_lt_of_seven_le hd hα0)

/-- Algebraic identity `(2 (d - 2) - b_α) / (2 b_α - 2 (d - 2)) = strawdermanRhoMax d α`. -/
theorem strawdermanRhoMax_eq_div_strawdermanUpperBound (d : ℕ) (α : ℝ) :
    (2 * ((d : ℝ) - 2) - strawdermanUpperBound d α) /
        (2 * strawdermanUpperBound d α - 2 * ((d : ℝ) - 2)) = strawdermanRhoMax d α := by
  rw [strawdermanUpperBound_def, strawdermanRhoMax_def]; ring

/-- For `α < 2`, `0 < strawdermanRhoMax d α` holds if and only if `3 - d / 2 < α`. -/
theorem strawdermanRhoMax_pos_iff {d : ℕ} {α : ℝ} (hα : α < 2) :
    0 < strawdermanRhoMax d α ↔ 3 - (d : ℝ) / 2 < α := by
  rw [strawdermanRhoMax_def, div_pos_iff_of_pos_right (by linarith : 0 < 4 * (2 - α))]
  constructor <;> intro h <;> linarith

/-- Equivalence between `(3 - d / 2 < α ∧ ρ ≤ strawdermanRhoMax d α)` and
`(8 ρ - d + 6) / (2 + 4 ρ) ≤ α` for `0 < ρ` and `α < 1`. -/
theorem three_sub_div_two_lt_and_le_strawdermanRhoMax_iff {d : ℕ} {α ρ : ℝ}
    (hρ : 0 < ρ) (hα : α < 1) :
    (3 - (d : ℝ) / 2 < α ∧ ρ ≤ strawdermanRhoMax d α) ↔
      (8 * ρ - (d : ℝ) + 6) / (2 + 4 * ρ) ≤ α := by
  have hden1 : 0 < 4 * (2 - α) := by linarith
  rw [strawdermanRhoMax_def, le_div_iff₀ hden1, div_le_iff₀ (by linarith : 0 < 2 + 4 * ρ)]
  refine ⟨fun ⟨_, hle⟩ ↦ by nlinarith, fun hle ↦ ?_⟩
  have h1 : ρ * (4 * (2 - α)) ≤ (d : ℝ) - 6 + 2 * α := by nlinarith
  exact ⟨by linarith [mul_pos hρ hden1], h1⟩

/-- Full allowable-range equivalence on `[0, 1)` for a fixed `ρ ∈ (0, 1)`. -/
theorem strawderman_allowable_alpha_iff {d : ℕ} {α ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    (0 ≤ α ∧ α < 1 ∧ 3 - (d : ℝ) / 2 < α ∧ ρ ≤ strawdermanRhoMax d α) ↔
      0 ≤ α ∧ α < 1 ∧ (8 * ρ - (d : ℝ) + 6) / (2 + 4 * ρ) ≤ α :=
  ⟨fun ⟨hα0, hα1, hlo, hle⟩ ↦
      ⟨hα0, hα1, (three_sub_div_two_lt_and_le_strawdermanRhoMax_iff hρ.1 hα1).mp ⟨hlo, hle⟩⟩,
    fun ⟨hα0, hα1, hge⟩ ↦
      let ⟨hlo, hle⟩ := (three_sub_div_two_lt_and_le_strawdermanRhoMax_iff hρ.1 hα1).mpr hge
      ⟨hα0, hα1, hlo, hle⟩⟩

/-- Lower bound `d - 2 ≤ strawdermanThreshold d α` in dimension `d ≥ 3` for `α < 1`. -/
theorem sub_two_le_strawdermanThreshold {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : α < 1) :
    (d : ℝ) - 2 ≤ strawdermanThreshold d α :=
  sub_two_le_varianceMixtureThreshold hd (integrableOn_strawdermanMixingDensity hα)
    (fun _ hl ↦ strawdermanMixingDensity_pos hα hl)

/-- Strict positivity `0 < strawdermanThreshold d α` in dimension `d ≥ 3` for `α < 1`. -/
theorem strawdermanThreshold_pos {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : α < 1) :
    0 < strawdermanThreshold d α :=
  varianceMixtureThreshold_pos hd (integrableOn_strawdermanMixingDensity hα)
    (fun _ hl ↦ strawdermanMixingDensity_pos hα hl)

/-- Exact threshold attainment `r_α(t_α) = d - 2` in dimension `d ≥ 3` for `α < 1`. -/
theorem varianceMixtureShrinkageFun_strawdermanThreshold {d : ℕ} (hd : 3 ≤ d) {α : ℝ}
    (hα : α < 1) :
    varianceMixtureShrinkageFun d (strawdermanMixingDensity α) (strawdermanThreshold d α) =
      (d : ℝ) - 2 :=
  varianceMixtureShrinkageFun_threshold hd (integrableOn_strawdermanMixingDensity hα)
    (fun _ hl ↦ strawdermanMixingDensity_pos hα hl)

/-- For `α < 1` and `t > 0`, `r_α(t) = d - 2` is equivalent to the integral equation
`∫_{(0,1)} λ^{d/2 - α} exp(t (1 - λ) / 2) dλ = 1 / (2 - α)`. -/
theorem varianceMixtureShrinkageFun_strawderman_eq_sub_two_iff_integral {d : ℕ} {α t : ℝ}
    (hα : α < 1) (ht : 0 < t) :
    varianceMixtureShrinkageFun d (strawdermanMixingDensity α) t = (d : ℝ) - 2 ↔
      (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 - α) * Real.exp (t * (1 - l) / 2)) =
        1 / (2 - α) := by
  rw [varianceMixtureShrinkageFun_strawderman_eq_sub_div_shifted d hα ht]
  set I := ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 - α) * Real.exp (t * (1 - l) / 2)
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hI_pos : 0 < I := integral_strawderman_shifted_pos (by linarith) t
  have h2_pos : 0 < 2 - α := by linarith
  constructor
  · intro h
    have hdiv : 2 / I = 2 * (2 - α) := by linarith
    rw [div_eq_iff hI_pos.ne'] at hdiv
    rw [eq_div_iff h2_pos.ne']; linarith
  · intro h; rw [h]; field_simp [h2_pos.ne']; ring

/-- The Strawderman threshold `t_α` solves
`∫_{(0,1)} λ^{d/2 - α} exp(t_α (1 - λ) / 2) dλ = 1 / (2 - α)` when `3 ≤ d` and `α < 1`. -/
theorem integral_strawdermanThreshold_eq {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : α < 1) :
    (∫ l in Ioo (0 : ℝ) 1,
        l ^ ((d : ℝ) / 2 - α) * Real.exp (strawdermanThreshold d α * (1 - l) / 2)) =
      1 / (2 - α) :=
  (varianceMixtureShrinkageFun_strawderman_eq_sub_two_iff_integral hα
    (strawdermanThreshold_pos hd hα)).mp (varianceMixtureShrinkageFun_strawdermanThreshold hd hα)

/-- Uniqueness characterization of `strawdermanThreshold d α`: for `3 ≤ d`, `α < 1`, and `t > 0`,
`∫_{(0,1)} λ^{d/2 - α} exp(t (1 - λ) / 2) dλ = 1 / (2 - α)` holds if and only if
`t = strawdermanThreshold d α`. -/
theorem integral_exp_eq_one_div_two_sub_iff_eq_strawdermanThreshold {d : ℕ} (hd : 3 ≤ d)
    {α t : ℝ} (hα : α < 1) (ht : 0 < t) :
    (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 - α) * Real.exp (t * (1 - l) / 2)) =
        1 / (2 - α) ↔
      t = strawdermanThreshold d α := by
  rw [← varianceMixtureShrinkageFun_strawderman_eq_sub_two_iff_integral hα ht]
  constructor
  · intro hr
    exact (strictMonoOn_varianceMixtureShrinkageFun_strawderman d hα).injOn
      ht.le (strawdermanThreshold_pos hd hα).le
      (hr.trans (varianceMixtureShrinkageFun_strawdermanThreshold hd hα).symm)
  · rintro rfl; exact varianceMixtureShrinkageFun_strawdermanThreshold hd hα

/-- **Proper Bayes and minimax multiple shrinkage under rescaled Strawderman priors**:
for `α < 1` (in particular `0 ≤ α < 1`) with `3 - d / 2 < α`, positive weights `w` summing to `1`,
`0 < ρ < 1` with `ρ ≤ strawdermanRhoMax d α`, and
`a ≥ max 1 (maxTargetDistSq θ / strawdermanThreshold d α * (1 + 1 / ρ)²)`, the mixture prior
`varianceMixtureMultiplePrior w θ (strawdermanMixingDensity α) a` is a proper probability measure
and the resulting multiple-shrinkage estimator is simultaneously proper Bayes and minimax. -/
theorem isBayesEstimator_and_isMinimaxEstimator_strawdermanMultiplePrior {d k : ℕ}
    {w : Fin k → ℝ} {θ : Fin k → EuclideanSpace ℝ (Fin d)} {α ρ a : ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hα : α < 1) (hα_lo : 3 - (d : ℝ) / 2 < α)
    (hρ_pos : 0 < ρ) (hρ_lt_one : ρ < 1) (hρ_bound : ρ ≤ strawdermanRhoMax d α)
    (ha : max 1 (maxTargetDistSq θ / strawdermanThreshold d α * (1 + 1 / ρ) ^ 2) ≤ a) :
    IsProbabilityMeasure (varianceMixtureMultiplePrior w θ (strawdermanMixingDensity α) a) ∧
      IsBayesEstimator squaredErrorLoss (gaussianLocationKernel d)
        (Kernel.deterministic
          (multipleShrinkageEstimator w θ
            (rescaledVarianceMixtureProfile d (strawdermanMixingDensity α) a))
          (measurable_multipleShrinkageEstimator w θ
            ((contDiff_rescaledVarianceMixtureProfile (d := d)
              (integrableOn_strawdermanMixingDensity hα)
              (zero_lt_one.trans_le ((le_max_left _ _).trans ha))).of_le one_le_two)))
        (varianceMixtureMultiplePrior w θ (strawdermanMixingDensity α) a) ∧
      IsMinimaxEstimator
        (multipleShrinkageEstimator w θ
          (rescaledVarianceMixtureProfile d (strawdermanMixingDensity α) a)) := by
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hα_d : α < (d : ℝ) / 2 + 1 := by linarith
  refine isBayesEstimator_and_isMinimaxEstimator_varianceMixtureMultiplePrior
    (A := α) (b := strawdermanUpperBound d α) hw hw_sum
    (integral_strawdermanMixingDensity_eq_one hα)
    (fun _ hl ↦ strawdermanMixingDensity_pos hα hl)
    (fun _ _ hu huv _ ↦ absolutelyContinuousOnInterval_strawdermanMixingDensity α hu huv)
    (exists_monotoneOn_ae_eq_logDerivShrinkage
      (monotoneOn_logDerivShrinkage_strawdermanMixingDensity hα)
      (fun _ hl ↦ (logDerivShrinkage_strawdermanMixingDensity hα hl).ge))
    (integrableOn_rpow_strawdermanMixingDensity_mul_abs_logDerivShrinkage hα_d)
    (tendsto_rpow_strawdermanMixingDensity_nhdsWithin_zero hα_d)
    ⟨1 - α, tendsto_strawdermanMixingDensity_nhdsWithin_one α⟩
    (by rw [strawdermanUpperBound_def])
    (sub_two_lt_strawdermanUpperBound d hα)
    ((strawdermanUpperBound_lt_two_mul_sub_two_iff d α).mpr hα_lo)
    hρ_pos hρ_lt_one ?_ ?_
  · rwa [strawdermanRhoMax_eq_div_strawdermanUpperBound]
  · rwa [← strawdermanThreshold_def]

/-- Specialization of `isBayesEstimator_and_isMinimaxEstimator_strawdermanMultiplePrior` to
dimension `d ≥ 7`, where every `α ∈ [0, 1)` is allowable without further lower restriction. -/
theorem isBayesEstimator_and_isMinimaxEstimator_strawdermanMultiplePrior_of_seven_le {d k : ℕ}
    (hd : 7 ≤ d) {w : Fin k → ℝ} {θ : Fin k → EuclideanSpace ℝ (Fin d)} {α ρ a : ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hρ_pos : 0 < ρ) (hρ_lt_one : ρ < 1) (hρ_bound : ρ ≤ strawdermanRhoMax d α)
    (ha : max 1 (maxTargetDistSq θ / strawdermanThreshold d α * (1 + 1 / ρ) ^ 2) ≤ a) :
    IsProbabilityMeasure (varianceMixtureMultiplePrior w θ (strawdermanMixingDensity α) a) ∧
      IsBayesEstimator squaredErrorLoss (gaussianLocationKernel d)
        (Kernel.deterministic
          (multipleShrinkageEstimator w θ
            (rescaledVarianceMixtureProfile d (strawdermanMixingDensity α) a))
          (measurable_multipleShrinkageEstimator w θ
            ((contDiff_rescaledVarianceMixtureProfile (d := d)
              (integrableOn_strawdermanMixingDensity hα1)
              (zero_lt_one.trans_le ((le_max_left _ _).trans ha))).of_le one_le_two)))
        (varianceMixtureMultiplePrior w θ (strawdermanMixingDensity α) a) ∧
      IsMinimaxEstimator
        (multipleShrinkageEstimator w θ
          (rescaledVarianceMixtureProfile d (strawdermanMixingDensity α) a)) :=
  isBayesEstimator_and_isMinimaxEstimator_strawdermanMultiplePrior hw hw_sum hα1
    (three_sub_div_two_lt_of_seven_le hd hα0) hρ_pos hρ_lt_one hρ_bound ha

/-! ### 4. Parameter Monotonicity in `α` and Sufficient Scaling Bounds -/

/-- Pointwise antitonicity of the Strawderman shrinkage function in the mixing parameter `α` via
monotone likelihood ratio / product-measure coupling: for `α₁ ≤ α₂ < 1` and `t ≥ 0`,
`r_{α₂}(t) ≤ r_{α₁}(t)`. -/
theorem varianceMixtureShrinkageFun_strawderman_antitone_alpha (d : ℕ) {α₁ α₂ t : ℝ}
    (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ < 1) (ht : 0 ≤ t) :
    varianceMixtureShrinkageFun d (strawdermanMixingDensity α₂) t ≤
      varianceMixtureShrinkageFun d (strawdermanMixingDensity α₁) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hα₁ : α₁ < 1 := hα₁₂.trans_lt hα₂
    rw [varianceMixtureShrinkageFun_strawderman_eq_div_integral d hα₂ t,
      varianceMixtureShrinkageFun_strawderman_eq_div_integral d hα₁ t]
    let μ := volume.restrict (Ioo (0 : ℝ) 1)
    let w₁ : ℝ → ℝ := fun l ↦ l ^ ((d : ℝ) / 2 - α₁) * Real.exp (-(l * t) / 2)
    let w₂ : ℝ → ℝ := fun l ↦ l ^ ((d : ℝ) / 2 - α₂) * Real.exp (-(l * t) / 2)
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    have hw_int : ∀ β : ℝ, β < 1 →
        Integrable (fun l ↦ l ^ ((d : ℝ) / 2 - β) * Real.exp (-(l * t) / 2)) μ := fun β hβ ↦
      (integrableOn_strawderman_tilted (by linarith : -1 < (d : ℝ) / 2 - β) (-t / 2)).congr_fun
        (fun l _ ↦ by dsimp only; congr 2; ring) measurableSet_Ioo
    have hlw_int : ∀ β : ℝ, β < 1 →
        Integrable (fun l ↦ l * (l ^ ((d : ℝ) / 2 - β) * Real.exp (-(l * t) / 2))) μ :=
      fun β hβ ↦ (integrableOn_strawderman_tilted (by linarith : -1 < (d : ℝ) / 2 + 1 - β)
        (-t / 2)).congr_fun (fun l hl ↦ by
          dsimp only
          rw [show (d : ℝ) / 2 + 1 - β = 1 + ((d : ℝ) / 2 - β) by ring,
            Real.rpow_add hl.1 1 ((d : ℝ) / 2 - β), Real.rpow_one, mul_assoc,
            show -t / 2 * l = -(l * t) / 2 by ring]) measurableSet_Ioo
    have hw₁_int : Integrable w₁ μ := hw_int α₁ hα₁
    have hw₂_int : Integrable w₂ μ := hw_int α₂ hα₂
    have hlw₁_int : Integrable (fun l ↦ l * w₁ l) μ := hlw_int α₁ hα₁
    have hlw₂_int : Integrable (fun l ↦ l * w₂ l) μ := hlw_int α₂ hα₂
    have hnum_eq : ∀ β : ℝ,
        (∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 + 1 - β) * Real.exp (-(l * t) / 2)) =
          ∫ l, l * (l ^ ((d : ℝ) / 2 - β) * Real.exp (-(l * t) / 2)) ∂μ := fun β ↦
      setIntegral_congr_fun measurableSet_Ioo fun l hl ↦ by
        rw [show (d : ℝ) / 2 + 1 - β = 1 + ((d : ℝ) / 2 - β) by ring,
          Real.rpow_add hl.1 1 ((d : ℝ) / 2 - β), Real.rpow_one, mul_assoc]
    have hden_pos : ∀ β : ℝ, β < 1 →
        0 < ∫ l, l ^ ((d : ℝ) / 2 - β) * Real.exp (-(l * t) / 2) ∂μ := fun β hβ ↦ by
      have heq : (∫ l, l ^ ((d : ℝ) / 2 - β) * Real.exp (-(l * t) / 2) ∂μ) =
          ∫ l in Ioo (0 : ℝ) 1, l ^ ((d : ℝ) / 2 - β) * Real.exp ((-t / 2) * l) :=
        setIntegral_congr_fun measurableSet_Ioo fun l _ ↦ by congr 2; ring
      rw [heq]; exact integral_strawderman_tilted_pos (by linarith) (-t / 2)
    rw [hnum_eq α₂, hnum_eq α₁]
    change t * (∫ l, l * w₂ l ∂μ) / (∫ l, w₂ l ∂μ) ≤ t * (∫ l, l * w₁ l ∂μ) / (∫ l, w₁ l ∂μ)
    rw [mul_div_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
    rw [div_le_div_iff₀ (hden_pos α₂ hα₂) (hden_pos α₁ hα₁)]
    have hp₁ : (∫ x, x * w₁ x ∂μ) * (∫ y, w₂ y ∂μ) =
        ∫ p : ℝ × ℝ, (p.1 * w₁ p.1) * w₂ p.2 ∂(μ.prod μ) :=
      (integral_prod_mul (fun x ↦ x * w₁ x) w₂).symm
    have hp₂ : (∫ x, x * w₂ x ∂μ) * (∫ y, w₁ y ∂μ) =
        ∫ p : ℝ × ℝ, (p.1 * w₂ p.1) * w₁ p.2 ∂(μ.prod μ) :=
      (integral_prod_mul (fun x ↦ x * w₂ x) w₁).symm
    have hp₂_swap : (∫ x, x * w₂ x ∂μ) * (∫ y, w₁ y ∂μ) =
        ∫ p : ℝ × ℝ, w₁ p.1 * (p.2 * w₂ p.2) ∂(μ.prod μ) := by
      rw [mul_comm, ← integral_prod_mul w₁ (fun y ↦ y * w₂ y)]
    have hp₁_swap : (∫ x, x * w₁ x ∂μ) * (∫ y, w₂ y ∂μ) =
        ∫ p : ℝ × ℝ, w₂ p.1 * (p.2 * w₁ p.2) ∂(μ.prod μ) := by
      rw [mul_comm, ← integral_prod_mul w₂ (fun y ↦ y * w₁ y)]
    have hia : Integrable (fun p : ℝ × ℝ ↦ (p.1 * w₁ p.1) * w₂ p.2) (μ.prod μ) :=
      hlw₁_int.smul_prod hw₂_int
    have hib : Integrable (fun p : ℝ × ℝ ↦ (p.1 * w₂ p.1) * w₁ p.2) (μ.prod μ) :=
      hlw₂_int.smul_prod hw₁_int
    have hic : Integrable (fun p : ℝ × ℝ ↦ w₁ p.1 * (p.2 * w₂ p.2)) (μ.prod μ) :=
      hw₁_int.smul_prod hlw₂_int
    have hid : Integrable (fun p : ℝ × ℝ ↦ w₂ p.1 * (p.2 * w₁ p.2)) (μ.prod μ) :=
      hw₂_int.smul_prod hlw₁_int
    have hdiff1 : Integrable
        (fun p : ℝ × ℝ ↦ (p.1 * w₁ p.1) * w₂ p.2 + w₂ p.1 * (p.2 * w₁ p.2)) (μ.prod μ) :=
      hia.add hid
    have hdiff2 : Integrable
        (fun p : ℝ × ℝ ↦ (p.1 * w₂ p.1) * w₁ p.2 + w₁ p.1 * (p.2 * w₂ p.2)) (μ.prod μ) :=
      hib.add hic
    suffices hdiff : 0 ≤
        (∫ p : ℝ × ℝ, (p.1 * w₁ p.1) * w₂ p.2 ∂(μ.prod μ) +
          ∫ p : ℝ × ℝ, w₂ p.1 * (p.2 * w₁ p.2) ∂(μ.prod μ)) -
        (∫ p : ℝ × ℝ, (p.1 * w₂ p.1) * w₁ p.2 ∂(μ.prod μ) +
          ∫ p : ℝ × ℝ, w₁ p.1 * (p.2 * w₂ p.2) ∂(μ.prod μ)) by
      rw [← hp₁, ← hp₁_swap, ← hp₂, ← hp₂_swap] at hdiff; linarith
    rw [(integral_add hia hid).symm, (integral_add hib hic).symm, ← integral_sub hdiff1 hdiff2]
    have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae_prod] with p ⟨hp₁_mem, hp₂_mem⟩
    have hw_rel : ∀ z : ℝ, 0 < z → w₁ z = z ^ (α₂ - α₁) * w₂ z := fun z hz ↦ by
      simp only [w₁, w₂]
      rw [← mul_assoc, ← Real.rpow_add hz (α₂ - α₁) ((d : ℝ) / 2 - α₂),
        show (α₂ - α₁) + ((d : ℝ) / 2 - α₂) = (d : ℝ) / 2 - α₁ by ring]
    change 0 ≤ ((p.1 * w₁ p.1) * w₂ p.2 + w₂ p.1 * (p.2 * w₁ p.2)) -
      ((p.1 * w₂ p.1) * w₁ p.2 + w₁ p.1 * (p.2 * w₂ p.2))
    rw [show ((p.1 * w₁ p.1) * w₂ p.2 + w₂ p.1 * (p.2 * w₁ p.2)) -
        ((p.1 * w₂ p.1) * w₁ p.2 + w₁ p.1 * (p.2 * w₂ p.2)) =
      (p.1 - p.2) * (p.1 ^ (α₂ - α₁) - p.2 ^ (α₂ - α₁)) * (w₂ p.1 * w₂ p.2) from by
        rw [hw_rel p.1 hp₁_mem.1, hw_rel p.2 hp₂_mem.1]; ring]
    have hw₂_nn : 0 ≤ w₂ p.1 * w₂ p.2 := mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hp₁_mem.1.le _) (Real.exp_pos _).le)
      (mul_nonneg (Real.rpow_nonneg hp₂_mem.1.le _) (Real.exp_pos _).le)
    have hsign : 0 ≤ (p.1 - p.2) * (p.1 ^ (α₂ - α₁) - p.2 ^ (α₂ - α₁)) := by
      rcases le_total p.1 p.2 with hle | hge
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
          (sub_nonpos.mpr (Real.rpow_le_rpow hp₁_mem.1.le hle (sub_nonneg.mpr hα₁₂)))
      · exact mul_nonneg (sub_nonneg.mpr hge)
          (sub_nonneg.mpr (Real.rpow_le_rpow hp₂_mem.1.le hge (sub_nonneg.mpr hα₁₂)))
    exact mul_nonneg hsign hw₂_nn

/-- `AntitoneOn` formulation of `varianceMixtureShrinkageFun_strawderman_antitone_alpha` on
`(-∞, 1)` for every fixed `t ≥ 0`. -/
theorem antitoneOn_varianceMixtureShrinkageFun_strawderman_alpha (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    AntitoneOn (fun α ↦ varianceMixtureShrinkageFun d (strawdermanMixingDensity α) t) (Iio 1) :=
  fun _ _ _ hα₂ hle ↦ varianceMixtureShrinkageFun_strawderman_antitone_alpha d hle hα₂ ht

/-- Monotonicity of the Strawderman threshold `t_α` in `α`: for `3 ≤ d` and `α₁ ≤ α₂ < 1`,
`strawdermanThreshold d α₁ ≤ strawdermanThreshold d α₂`. -/
theorem strawdermanThreshold_mono_alpha {d : ℕ} (hd : 3 ≤ d) {α₁ α₂ : ℝ}
    (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ < 1) :
    strawdermanThreshold d α₁ ≤ strawdermanThreshold d α₂ := by
  rw [strawdermanThreshold_def, strawdermanThreshold_def,
    varianceMixtureThreshold_def, varianceMixtureThreshold_def]
  refine csInf_le_csInf ⟨0, fun _ ht ↦ ht.1.le⟩
    (exists_pos_le_varianceMixtureShrinkageFun hd (integrableOn_strawdermanMixingDensity hα₂)
      (fun _ hl ↦ strawdermanMixingDensity_pos hα₂ hl)) fun t ⟨ht_pos, ht_ge⟩ ↦
    ⟨ht_pos, ht_ge.trans
      (varianceMixtureShrinkageFun_strawderman_antitone_alpha d hα₁₂ hα₂ ht_pos.le)⟩

/-- `MonotoneOn` formulation of `strawdermanThreshold_mono_alpha` on `(-∞, 1)`. -/
theorem monotoneOn_strawdermanThreshold {d : ℕ} (hd : 3 ≤ d) :
    MonotoneOn (strawdermanThreshold d) (Iio 1) :=
  fun _ _ _ hα₂ hle ↦ strawdermanThreshold_mono_alpha hd hle hα₂

/-- Strict antitonicity of `ρ ↦ (1 + 1 / ρ)²` on `(0, ∞)`. -/
theorem strictAntiOn_one_add_one_div_sq :
    StrictAntiOn (fun ρ : ℝ ↦ (1 + 1 / ρ) ^ 2) (Ioi 0) := by
  intro ρ₁ hρ₁ ρ₂ _ hlt
  have h1 : 1 / ρ₂ < 1 / ρ₁ := one_div_lt_one_div_of_lt hρ₁ hlt
  have hpos : 0 < 1 + 1 / ρ₂ := by have : 0 < ρ₂ := hρ₁.trans hlt; positivity
  exact pow_lt_pow_left₀ (by linarith : 1 + 1 / ρ₂ < 1 + 1 / ρ₁) hpos.le two_ne_zero

/-- Exact infimum `inf_{0 < ρ < 1} (1 + 1 / ρ)² = 4`. -/
theorem sInf_one_add_one_div_sq_Ioo :
    sInf ((fun ρ : ℝ ↦ (1 + 1 / ρ) ^ 2) '' Ioo (0 : ℝ) 1) = 4 := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨(1 + 1 / (1 / 2 : ℝ)) ^ 2,
    1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_ ?_
  · rintro _ ⟨ρ, ⟨hρ₀, hρ₁⟩, rfl⟩
    have hgt : 1 < 1 / ρ := (one_lt_div hρ₀).mpr hρ₁; nlinarith
  · intro c hc
    have hcont : ContinuousAt (fun ρ : ℝ ↦ (1 + 1 / ρ) ^ 2) 1 :=
      (continuousAt_const.add (continuousAt_const.div continuousAt_id one_ne_zero)).pow 2
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousAt_iff.mp hcont (c - 4) (sub_pos.mpr hc)
    let ρ := max (1 / 2 : ℝ) (1 - δ / 2)
    have hρ_mem : ρ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (by linarith)⟩
    have hdist : dist ρ 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hρ_mem.2)]
      linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
    have hlt := hball hdist
    rw [show (1 + 1 / (1 : ℝ)) ^ 2 = 4 by norm_num, Real.dist_eq] at hlt
    exact ⟨(1 + 1 / ρ) ^ 2, ⟨ρ, hρ_mem, rfl⟩, by linarith [(abs_lt.mp hlt).2]⟩

/-- Sufficient scaling bound `a_suff(d, D, α, ρ) = max 1 (D / t_α * (1 + 1 / ρ)²)` for rescaled
Strawderman multiple shrinkage. -/
def strawdermanSufficientScale (d : ℕ) (D α ρ : ℝ) : ℝ :=
  max 1 (D / strawdermanThreshold d α * (1 + 1 / ρ) ^ 2)

/-- Definitional unfolding of `strawdermanSufficientScale`. -/
theorem strawdermanSufficientScale_def (d : ℕ) (D α ρ : ℝ) :
    strawdermanSufficientScale d D α ρ =
      max 1 (D / strawdermanThreshold d α * (1 + 1 / ρ) ^ 2) := rfl

/-- Evaluation of `strawdermanSufficientScale`. -/
@[simp, grind =]
theorem strawdermanSufficientScale_apply (d : ℕ) (D α ρ : ℝ) :
    strawdermanSufficientScale d D α ρ =
      max 1 (D / strawdermanThreshold d α * (1 + 1 / ρ) ^ 2) := rfl

/-- Antitonicity of `strawdermanSufficientScale d D α` in `ρ` on `(0, ∞)` when `3 ≤ d`, `0 ≤ D`,
and `α < 1`. -/
theorem antitoneOn_strawdermanSufficientScale {d : ℕ} (hd : 3 ≤ d) {D α : ℝ}
    (hD : 0 ≤ D) (hα : α < 1) :
    AntitoneOn (strawdermanSufficientScale d D α) (Ioi 0) :=
  fun _ hρ₁ _ hρ₂ hle ↦ max_le_max_left 1 (mul_le_mul_of_nonneg_left
    (strictAntiOn_one_add_one_div_sq.antitoneOn hρ₁ hρ₂ hle)
    (div_nonneg hD (strawdermanThreshold_pos hd hα).le))

/-- Characterization of the regime `strawdermanRhoMax d α < 1` for `α < 2`:
`strawdermanRhoMax d α < 1 ↔ d + 6 α < 14`. -/
theorem strawdermanRhoMax_lt_one_iff {d : ℕ} {α : ℝ} (hα : α < 2) :
    strawdermanRhoMax d α < 1 ↔ (d : ℝ) + 6 * α < 14 := by
  rw [strawdermanRhoMax_def, div_lt_one (by linarith : 0 < 4 * (2 - α))]
  constructor <;> intro h <;> linarith

/-- Algebraic simplification `1 + 1 / ρ_max(d, α) = (d + 2 - 2 α) / (d - 6 + 2 α)` when
`3 - d / 2 < α` and `α < 2`. -/
theorem one_add_one_div_strawdermanRhoMax {d : ℕ} {α : ℝ}
    (hα_lo : 3 - (d : ℝ) / 2 < α) (hα2 : α < 2) :
    1 + 1 / strawdermanRhoMax d α = ((d : ℝ) + 2 - 2 * α) / ((d : ℝ) - 6 + 2 * α) := by
  have h1 : (d : ℝ) - 6 + 2 * α ≠ 0 := by linarith
  have h2 : 4 * (2 - α) ≠ 0 := by linarith
  rw [strawdermanRhoMax_def]; field_simp [h1, h2]; ring

/-- Closed-form optimal sufficient scaling bound at `ρ = strawdermanRhoMax d α`:
`strawdermanSufficientScale d D α (strawdermanRhoMax d α) =
  max 1 (D / t_α * ((d + 2 - 2 α) / (d - 6 + 2 α))²)`. -/
theorem strawdermanSufficientScale_rhoMax {d : ℕ} (D : ℝ) {α : ℝ}
    (hα_lo : 3 - (d : ℝ) / 2 < α) (hα2 : α < 2) :
    strawdermanSufficientScale d D α (strawdermanRhoMax d α) =
      max 1 (D / strawdermanThreshold d α *
        (((d : ℝ) + 2 - 2 * α) / ((d : ℝ) - 6 + 2 * α)) ^ 2) := by
  rw [strawdermanSufficientScale_def, one_add_one_div_strawdermanRhoMax hα_lo hα2]

/-- **`ρ`-free proper Bayes minimaxity in the regime `strawdermanRhoMax d α < 1`**:
choosing `ρ = strawdermanRhoMax d α` yields proper Bayes minimaxity whenever
`max 1 (maxTargetDistSq θ / t_α * ((d + 2 - 2 α) / (d - 6 + 2 α))²) ≤ a`. -/
theorem isBayesEstimator_and_isMinimaxEstimator_strawdermanMultiplePrior_of_rhoMax_lt_one {d k : ℕ}
    {w : Fin k → ℝ} {θ : Fin k → EuclideanSpace ℝ (Fin d)} {α a : ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hα : α < 1) (hα_lo : 3 - (d : ℝ) / 2 < α) (hρ_max : strawdermanRhoMax d α < 1)
    (ha : max 1 (maxTargetDistSq θ / strawdermanThreshold d α *
      (((d : ℝ) + 2 - 2 * α) / ((d : ℝ) - 6 + 2 * α)) ^ 2) ≤ a) :
    IsProbabilityMeasure (varianceMixtureMultiplePrior w θ (strawdermanMixingDensity α) a) ∧
      IsBayesEstimator squaredErrorLoss (gaussianLocationKernel d)
        (Kernel.deterministic
          (multipleShrinkageEstimator w θ
            (rescaledVarianceMixtureProfile d (strawdermanMixingDensity α) a))
          (measurable_multipleShrinkageEstimator w θ
            ((contDiff_rescaledVarianceMixtureProfile (d := d)
              (integrableOn_strawdermanMixingDensity hα)
              (zero_lt_one.trans_le ((le_max_left _ _).trans ha))).of_le one_le_two)))
        (varianceMixtureMultiplePrior w θ (strawdermanMixingDensity α) a) ∧
      IsMinimaxEstimator
        (multipleShrinkageEstimator w θ
          (rescaledVarianceMixtureProfile d (strawdermanMixingDensity α) a)) := by
  have hρ_pos : 0 < strawdermanRhoMax d α :=
    (strawdermanRhoMax_pos_iff (by linarith : α < 2)).mpr hα_lo
  have ha' : max 1 (maxTargetDistSq θ / strawdermanThreshold d α *
      (1 + 1 / strawdermanRhoMax d α) ^ 2) ≤ a := by
    rwa [one_add_one_div_strawdermanRhoMax hα_lo (by linarith : α < 2)]
  exact isBayesEstimator_and_isMinimaxEstimator_strawdermanMultiplePrior hw hw_sum hα hα_lo
    hρ_pos hρ_max le_rfl ha'

/-- **`ρ`-free proper Bayes minimaxity in the regime `1 ≤ strawdermanRhoMax d α`**:
taking `ρ ∈ (0, 1)` sufficiently close to `1` yields proper Bayes minimaxity whenever
`max 1 (4 * maxTargetDistSq θ / strawdermanThreshold d α) < a`. -/
theorem isBayesEstimator_and_isMinimaxEstimator_strawdermanMultiplePrior_of_one_le_rhoMax {d k : ℕ}
    {w : Fin k → ℝ} {θ : Fin k → EuclideanSpace ℝ (Fin d)} {α a : ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hα : α < 1) (hρ_max : 1 ≤ strawdermanRhoMax d α)
    (ha : max 1 (4 * maxTargetDistSq θ / strawdermanThreshold d α) < a) :
    IsProbabilityMeasure (varianceMixtureMultiplePrior w θ (strawdermanMixingDensity α) a) ∧
      IsBayesEstimator squaredErrorLoss (gaussianLocationKernel d)
        (Kernel.deterministic
          (multipleShrinkageEstimator w θ
            (rescaledVarianceMixtureProfile d (strawdermanMixingDensity α) a))
          (measurable_multipleShrinkageEstimator w θ
            ((contDiff_rescaledVarianceMixtureProfile (d := d)
              (integrableOn_strawdermanMixingDensity hα)
              (zero_lt_one.trans ((le_max_left _ _).trans_lt ha))).of_le one_le_two)))
        (varianceMixtureMultiplePrior w θ (strawdermanMixingDensity α) a) ∧
      IsMinimaxEstimator
        (multipleShrinkageEstimator w θ
          (rescaledVarianceMixtureProfile d (strawdermanMixingDensity α) a)) := by
  have hα_lo : 3 - (d : ℝ) / 2 < α :=
    (strawdermanRhoMax_pos_iff (by linarith : α < 2)).mp (zero_lt_one.trans_le hρ_max)
  have ha1 : 1 ≤ a := ((le_max_left _ _).trans_lt ha).le
  have ha4 : 4 * maxTargetDistSq θ / strawdermanThreshold d α < a :=
    (le_max_right _ _).trans_lt ha
  let g : ℝ → ℝ := fun ρ ↦ maxTargetDistSq θ / strawdermanThreshold d α * (1 + 1 / ρ) ^ 2
  have hg_cont : ContinuousAt g 1 :=
    continuousAt_const.mul
      ((continuousAt_const.add (continuousAt_const.div continuousAt_id one_ne_zero)).pow 2)
  have hg1 : g 1 = 4 * maxTargetDistSq θ / strawdermanThreshold d α := by simp only [g]; ring
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousAt_iff.mp hg_cont (a - g 1)
    (sub_pos.mpr (hg1 ▸ ha4))
  let ρ := max (1 / 2 : ℝ) (1 - δ / 2)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρ_lt_one : ρ < 1 := max_lt (by norm_num) (by linarith)
  have hdist : dist ρ 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hρ_lt_one)]
    linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
  have hgρ_lt : g ρ < a := by
    have hlt := hball hdist; rw [Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).2]
  exact isBayesEstimator_and_isMinimaxEstimator_strawdermanMultiplePrior hw hw_sum hα hα_lo
    hρ_pos hρ_lt_one (hρ_lt_one.le.trans hρ_max) (max_le ha1 hgρ_lt.le)

/-! ### 5. Two-Target Symmetric Geometry, Monte Carlo Risk Estimation, and Concrete `ℝ^5` Witness -/

/-- Under equal component weights `![1 / 2, 1 / 2]` on two targets `θ₀, θ₁`, the adaptive shrinkage
weight reduces to `f(‖x - θ_i‖²) / (f(‖x - θ_0‖²) + f(‖x - θ_1‖²))` whenever the denominator is
nonzero. -/
theorem adaptiveShrinkageWeight_two_equal {d : ℕ}
    (θ : Fin 2 → EuclideanSpace ℝ (Fin d)) {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hden : f (‖x - θ 0‖ ^ 2) + f (‖x - θ 1‖ ^ 2) ≠ 0) (i : Fin 2) :
    adaptiveShrinkageWeight (![1 / 2, 1 / 2] : Fin 2 → ℝ) θ f i x =
      f (‖x - θ i‖ ^ 2) / (f (‖x - θ 0‖ ^ 2) + f (‖x - θ 1‖ ^ 2)) := by
  rw [adaptiveShrinkageWeight_def, multipleShrinkageMarginal_def, Fin.sum_univ_two,
    radialMarginal_apply, radialMarginal_apply, radialMarginal_apply]
  match i with
  | 0 =>
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hden]
  | 1 =>
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hden]

/-- Two-target adaptive Baranchik convex-combination formula under equal prior component weights
`![1 / 2, 1 / 2]`. -/
theorem multipleShrinkageEstimator_two_equal {d : ℕ}
    (θ : Fin 2 → EuclideanSpace ℝ (Fin d)) {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf0 : DifferentiableAt ℝ f (‖x - θ 0‖ ^ 2)) (hf1 : DifferentiableAt ℝ f (‖x - θ 1‖ ^ 2))
    (hpos0 : 0 < f (‖x - θ 0‖ ^ 2)) (hpos1 : 0 < f (‖x - θ 1‖ ^ 2)) :
    multipleShrinkageEstimator (![1 / 2, 1 / 2] : Fin 2 → ℝ) θ f x =
      (f (‖x - θ 0‖ ^ 2) / (f (‖x - θ 0‖ ^ 2) + f (‖x - θ 1‖ ^ 2))) •
          baranchikEstimator (radialShrinkageFun f) (θ 0) x +
        (f (‖x - θ 1‖ ^ 2) / (f (‖x - θ 0‖ ^ 2) + f (‖x - θ 1‖ ^ 2))) •
          baranchikEstimator (radialShrinkageFun f) (θ 1) x := by
  have hm : multipleShrinkageMarginal (![1 / 2, 1 / 2] : Fin 2 → ℝ) θ f x ≠ 0 := by
    rw [multipleShrinkageMarginal_def, Fin.sum_univ_two, radialMarginal_apply, radialMarginal_apply]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  rw [multipleShrinkageEstimator_eq_sum_baranchikEstimator
    (fun i : Fin 2 ↦ by fin_cases i <;> assumption)
    (fun i : Fin 2 ↦ by fin_cases i <;> [exact hpos0.ne'; exact hpos1.ne']) hm, Fin.sum_univ_two,
    adaptiveShrinkageWeight_two_equal θ (by linarith) 0,
    adaptiveShrinkageWeight_two_equal θ (by linarith) 1]

/-- The all-ones vector `1_d = (1, ..., 1)^⊤` in `EuclideanSpace ℝ (Fin d)`. -/
def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))

/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (d : ℕ) : onesVec d = WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) := rfl

/-- Coordinate evaluation of `onesVec`. -/
@[simp, grind =]
theorem onesVec_apply (d : ℕ) (i : Fin d) : onesVec d i = 1 := rfl

/-- Squared Euclidean norm `‖onesVec d‖² = d`. -/
theorem norm_onesVec_sq (d : ℕ) : ‖onesVec d‖ ^ 2 = (d : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]; simp

/-- Euclidean norm `‖onesVec d‖ = √d`. -/
theorem norm_onesVec (d : ℕ) : ‖onesVec d‖ = √(d : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_onesVec_sq]

/-- Normalized norm along the target axis: for `d ≥ 1` and `θ = c • onesVec d`,
`‖c • onesVec d‖ / √d = |c|`. -/
theorem norm_smul_onesVec_div_sqrt {d : ℕ} (hd : 1 ≤ d) (c : ℝ) :
    ‖c • onesVec d‖ / √(d : ℝ) = |c| := by
  rw [norm_smul, Real.norm_eq_abs, norm_onesVec,
    mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne']

/-- Signed scalar coordinate recovery `⟪c • onesVec d, onesVec d⟫ / d = c` for `d ≥ 1`. -/
theorem inner_smul_onesVec_div {d : ℕ} (hd : 1 ≤ d) (c : ℝ) :
    ⟪c • onesVec d, onesVec d⟫ / (d : ℝ) = c := by
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_onesVec_sq,
    mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hd).ne']

/-- Symmetric two-target configuration
`θ_1 = -(1 / 2) √(D / d) • onesVec d`, `θ_2 = (1 / 2) √(D / d) • onesVec d` in `ℝ^d`. -/
def symmetricTwoTargets (d : ℕ) (D : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin d) :=
  ![(-(1 / 2) * √(D / (d : ℝ))) • onesVec d, ((1 / 2) * √(D / (d : ℝ))) • onesVec d]

/-- Definitional unfolding of `symmetricTwoTargets`. -/
theorem symmetricTwoTargets_def (d : ℕ) (D : ℝ) :
    symmetricTwoTargets d D =
      ![(-(1 / 2) * √(D / (d : ℝ))) • onesVec d, ((1 / 2) * √(D / (d : ℝ))) • onesVec d] := rfl

/-- First target of `symmetricTwoTargets`. -/
@[simp, grind =]
theorem symmetricTwoTargets_zero (d : ℕ) (D : ℝ) :
    symmetricTwoTargets d D 0 = (-(1 / 2) * √(D / (d : ℝ))) • onesVec d := rfl

/-- Second target of `symmetricTwoTargets`. -/
@[simp, grind =]
theorem symmetricTwoTargets_one (d : ℕ) (D : ℝ) :
    symmetricTwoTargets d D 1 = ((1 / 2) * √(D / (d : ℝ))) • onesVec d := rfl

/-- Exact squared separation `‖θ_1 - θ_2‖² = D` of `symmetricTwoTargets d D` for `d ≥ 1` and
`D ≥ 0`. -/
theorem norm_sub_symmetricTwoTargets_sq {d : ℕ} {D : ℝ} (hd : 1 ≤ d) (hD : 0 ≤ D) :
    ‖symmetricTwoTargets d D 0 - symmetricTwoTargets d D 1‖ ^ 2 = D := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [symmetricTwoTargets_zero, symmetricTwoTargets_one, ← sub_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, norm_onesVec_sq,
    show -(1 / 2) * √(D / (d : ℝ)) - 1 / 2 * √(D / (d : ℝ)) = -√(D / (d : ℝ)) by ring,
    neg_sq, Real.sq_sqrt (div_nonneg hD hd_pos.le), div_mul_cancel₀ _ hd_pos.ne']

/-- Maximum pairwise squared target distance `maxTargetDistSq (symmetricTwoTargets d D) = D` for
`d ≥ 1` and `D ≥ 0`. -/
theorem maxTargetDistSq_symmetricTwoTargets {d : ℕ} {D : ℝ} (hd : 1 ≤ d) (hD : 0 ≤ D) :
    maxTargetDistSq (symmetricTwoTargets d D) = D := by
  obtain ⟨i, j, hij, heq⟩ := exists_ne_eq_maxTargetDistSq (symmetricTwoTargets d D) le_rfl
  rw [← heq]; fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact norm_sub_symmetricTwoTargets_sq hd hD
  · rw [norm_sub_rev]; exact norm_sub_symmetricTwoTargets_sq hd hD
  · exact absurd rfl hij

/-- The two targets of `symmetricTwoTargets d D` are distinct whenever `d ≥ 1` and `D > 0`. -/
theorem symmetricTwoTargets_zero_ne_one {d : ℕ} {D : ℝ} (hd : 1 ≤ d) (hD : 0 < D) :
    symmetricTwoTargets d D 0 ≠ symmetricTwoTargets d D 1 := fun heq ↦ by
  have hsq := norm_sub_symmetricTwoTargets_sq hd hD.le
  rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at hsq; linarith

/-- Monte Carlo empirical risk-difference estimator
`Δ̂(θ, δ) = N⁻¹ ∑_{s=1}^N (‖δ(X_s) - θ‖² - ‖X_s - θ‖²)` comparing `δ` against the MLE. -/
def empiricalRiskDiff {d N : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ s : Fin N, (‖δ (X s) - θ‖ ^ 2 - ‖X s - θ‖ ^ 2)

/-- Definitional unfolding of `empiricalRiskDiff`. -/
theorem empiricalRiskDiff_def {d N : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    empiricalRiskDiff θ δ X = (N : ℝ)⁻¹ * ∑ s : Fin N, (‖δ (X s) - θ‖ ^ 2 - ‖X s - θ‖ ^ 2) := rfl

/-- Evaluation of `empiricalRiskDiff`. -/
@[simp, grind =]
theorem empiricalRiskDiff_apply {d N : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    empiricalRiskDiff θ δ X = (N : ℝ)⁻¹ * ∑ s : Fin N, (‖δ (X s) - θ‖ ^ 2 - ‖X s - θ‖ ^ 2) := rfl

private lemma aemeasurable_of_map_eq_multivariateGaussian_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)} {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY : Measure.map Y P = multivariateGaussian θ 1) : AEMeasurable Y P := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun x y ↦ by ext i; exact Fin.elim0 i⟩
    exact (measurable_of_subsingleton_codomain Y).aemeasurable
  · by_contra hnot
    rcases eq_or_ne P 0 with rfl | hP
    · have h1 : (Measure.map Y (0 : Measure Ω)) univ = 1 := by rw [hY]; exact measure_univ
      simp at h1
    · have hdir := Measure.map_of_not_aemeasurable_of_ne_zero hnot hP
      let x₀ : EuclideanSpace ℝ (Fin d) := Classical.ofNonempty
      have h_one : (Measure.map Y P) {x₀} = 1 := by simp [hdir, x₀]
      have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
        ⟨0, onesVec d, fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦
          v ⟨0, hd⟩) h)⟩
      have h_zero : (multivariateGaussian θ (1 : Matrix (Fin d) (Fin d) ℝ)) {x₀} = 0 := by
        rw [multivariateGaussian_eq_withDensity Matrix.PosDef.one θ,
          withDensity_apply _ (measurableSet_singleton x₀),
          Measure.restrict_eq_zero.mpr (measure_singleton x₀), lintegral_zero_measure]
      rw [hY, h_zero] at h_one; exact zero_ne_one h_one

/-- **Unbiasedness of the Monte Carlo risk-difference estimator**: for `N ≥ 1` and any random draws
`X_1, ..., X_N` with marginal distribution `N_d(θ, I_d)` (whether independent or coupled across
competing estimators), if `x ↦ ‖δ(x) - θ‖²` is integrable under `N_d(θ, I_d)`, then
`E[Δ̂(θ, δ)] = quadraticRisk θ δ - d`. -/
theorem integral_empiricalRiskDiff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d N : ℕ} (hN : 1 ≤ N) (θ : EuclideanSpace ℝ (Fin d))
    {δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (X : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (hX : ∀ s : Fin N, Measure.map (X s) P = multivariateGaussian θ 1)
    (hint : Integrable (fun x ↦ ‖δ x - θ‖ ^ 2) (multivariateGaussian θ 1)) :
    ∫ ω, empiricalRiskDiff θ δ (fun s ↦ X s ω) ∂P = quadraticRisk θ δ - (d : ℝ) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖δ x - θ‖ ^ 2 - ‖x - θ‖ ^ 2
  have hg_int : Integrable g (multivariateGaussian θ 1) :=
    hint.sub (integrable_norm_sub_sq_multivariateGaussian_one θ)
  have hg_val : ∫ x, g x ∂multivariateGaussian θ 1 = quadraticRisk θ δ - (d : ℝ) := by
    rw [integral_sub hint (integrable_norm_sub_sq_multivariateGaussian_one θ), ← quadraticRisk_def,
      ← quadraticRisk_mleEstimator d θ, quadraticRisk_def, mleEstimator_def]
    rfl
  have hX_aem : ∀ s : Fin N, AEMeasurable (X s) P :=
    fun s ↦ aemeasurable_of_map_eq_multivariateGaussian_one (hX s)
  have hs_int : ∀ s : Fin N, Integrable (fun ω ↦ g (X s ω)) P := fun s ↦ by
    have hg_map : Integrable g (Measure.map (X s) P) := by rwa [hX s]
    exact hg_map.comp_aemeasurable (hX_aem s)
  have hs_val : ∀ s : Fin N, ∫ ω, g (X s ω) ∂P = quadraticRisk θ δ - (d : ℝ) := fun s ↦ by
    have hm : AEStronglyMeasurable g (Measure.map (X s) P) := by
      rw [hX s]; exact hg_int.aestronglyMeasurable
    rw [← integral_map (hX_aem s) hm, hX s, hg_val]
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  simp_rw [empiricalRiskDiff_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun s _ ↦ hs_int s)]
  simp_rw [hs_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hN_ne]

/-- Global square-integrability of `x ↦ multipleShrinkageEstimator w targets f_a x - θ` under
`N_d(θ, I_d)` for every Strawderman multiple-shrinkage estimator with `α < 1` and `a > 0`
(including the unrescaled estimator `a = 1`). -/
theorem integrable_norm_multipleShrinkageEstimator_strawderman_sub_sq {d k : ℕ}
    {w : Fin k → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_pos : ∃ i, 0 < w i)
    (targets : Fin k → EuclideanSpace ℝ (Fin d)) {α a : ℝ} (hα : α < 1) (ha : 0 < a)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun x ↦ ‖multipleShrinkageEstimator w targets
        (rescaledVarianceMixtureProfile d (strawdermanMixingDensity α) a) x - θ‖ ^ 2)
      (multivariateGaussian θ 1) := by
  set f_a := rescaledVarianceMixtureProfile d (strawdermanMixingDensity α) a
  have hh_int := integrableOn_strawdermanMixingDensity hα
  have hf_c1 : ContDiff ℝ 1 f_a :=
    (contDiff_rescaledVarianceMixtureProfile (d := d) hh_int ha).of_le one_le_two
  have hf_pos : ∀ t ≥ 0, 0 < f_a t := fun t _ ↦ by
    dsimp only [f_a]
    rw [rescaledVarianceMixtureProfile_eq_div_rpow d _ ha]
    exact div_pos (varianceMixtureProfile_pos d hh_int
      (fun _ hl ↦ strawdermanMixingDensity_pos hα hl) (t / a)) (Real.rpow_pos_of_pos ha _)
  have hr_bd : ∃ b : ℝ, ∀ t ≥ 0, |radialShrinkageFun f_a t| ≤ b := by
    refine ⟨strawdermanUpperBound d α, fun t ht ↦ ?_⟩
    have h1 : radialShrinkageFun f_a t =
        varianceMixtureShrinkageFun d (strawdermanMixingDensity α) (t / a) := by
      dsimp only [f_a]
      rw [radialShrinkageFun_def, rescaledVarianceMixtureShrinkageFun_eq d hh_int ha t]
    rw [h1]
    obtain ⟨h0, hle⟩ := varianceMixtureShrinkageFun_strawderman_bounds d hα (div_nonneg ht ha.le)
    rwa [abs_of_nonneg h0]
  obtain ⟨M, _, hM⟩ := exists_bound_norm_gradient_div_multipleShrinkageMarginal
    hw_nn hw_pos targets hf_c1 hf_pos hr_bd
  set m := multipleShrinkageMarginal w targets f_a
  have hm_pos : ∀ x, 0 < m x := fun x ↦
    multipleShrinkageMarginal_pos_of_exists hw_nn hw_pos fun _ ↦ hf_pos _ (sq_nonneg _)
  have hscore_meas : Measurable (fun x ↦ (m x)⁻¹ • ∇ m x) := by
    have hm_meas : Measurable m :=
      (contDiff_multipleShrinkageMarginal w targets hf_c1).continuous.measurable
    have hgrad_meas : Measurable (∇ m) := TauCeti.measurable_gradient m
    fun_prop
  have hscore_lp : MemLp (fun x ↦ (m x)⁻¹ • ∇ m x) 2 (multivariateGaussian θ 1) := by
    refine MemLp.of_bound hscore_meas.aestronglyMeasurable M (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hm_pos x), inv_mul_eq_div]
    exact hM x
  have htot_lp : MemLp (fun x ↦ multipleShrinkageEstimator w targets f_a x - θ) 2
      (multivariateGaussian θ 1) := by
    have heq : (fun x ↦ multipleShrinkageEstimator w targets f_a x - θ) =
        (fun x : EuclideanSpace ℝ (Fin d) ↦ x - θ) + (fun x ↦ (m x)⁻¹ • ∇ m x) := by
      funext x
      rw [Pi.add_apply, multipleShrinkageEstimator_def, brownEstimator_def]
      dsimp only [m]; abel
    rw [heq]
    exact (IsGaussian.memLp_two_id.sub (memLp_const θ)).add hscore_lp
  exact (memLp_two_iff_integrable_sq_norm htot_lp.aestronglyMeasurable).mp htot_lp

/-- Unconditional specialization of `integral_empiricalRiskDiff` to the Strawderman
multiple-shrinkage estimator `δ_a^*` for any `α < 1` and `a > 0` (both unrescaled `a = 1` and
rescaled `a > 1`). -/
theorem integral_empiricalRiskDiff_strawderman {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d k N : ℕ} (hN : 1 ≤ N) {w : Fin k → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_pos : ∃ i, 0 < w i)
    (targets : Fin k → EuclideanSpace ℝ (Fin d)) {α a : ℝ} (hα : α < 1) (ha : 0 < a)
    (θ : EuclideanSpace ℝ (Fin d)) (X : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (hX : ∀ s : Fin N, Measure.map (X s) P = multivariateGaussian θ 1) :
    ∫ ω, empiricalRiskDiff θ
        (multipleShrinkageEstimator w targets
          (rescaledVarianceMixtureProfile d (strawdermanMixingDensity α) a))
        (fun s ↦ X s ω) ∂P =
      quadraticRisk θ
        (multipleShrinkageEstimator w targets
          (rescaledVarianceMixtureProfile d (strawdermanMixingDensity α) a)) - (d : ℝ) :=
  integral_empiricalRiskDiff P hN θ X hX
    (integrable_norm_multipleShrinkageEstimator_strawderman_sub_sq hw_nn hw_pos targets hα ha θ)

/-- **Concrete unconditional two-target proper Bayes minimax witness in `ℝ^5`**:
for `d = 5`, `α = 3 / 4`, distinct symmetric targets `symmetricTwoTargets 5 1` (`D = 1`), equal
weights `![1 / 2, 1 / 2]`, and explicit rescaling `a = 41`, the Strawderman mixture prior is a
proper probability measure, the two shrinkage targets are distinct, and the induced
multiple-shrinkage estimator is simultaneously proper Bayes and minimax. -/
theorem isBayesEstimator_and_isMinimaxEstimator_strawderman_five_example :
    symmetricTwoTargets 5 1 0 ≠ symmetricTwoTargets 5 1 1 ∧
      IsProbabilityMeasure
        (varianceMixtureMultiplePrior (![1 / 2, 1 / 2] : Fin 2 → ℝ)
          (symmetricTwoTargets 5 1) (strawdermanMixingDensity (3 / 4)) 41) ∧
      IsBayesEstimator squaredErrorLoss (gaussianLocationKernel 5)
        (Kernel.deterministic
          (multipleShrinkageEstimator (![1 / 2, 1 / 2] : Fin 2 → ℝ) (symmetricTwoTargets 5 1)
            (rescaledVarianceMixtureProfile 5 (strawdermanMixingDensity (3 / 4)) 41))
          (measurable_multipleShrinkageEstimator (![1 / 2, 1 / 2] : Fin 2 → ℝ)
            (symmetricTwoTargets 5 1)
            ((contDiff_rescaledVarianceMixtureProfile (d := 5)
              (integrableOn_strawdermanMixingDensity (by norm_num : (3 / 4 : ℝ) < 1))
              (by norm_num : (0 : ℝ) < 41)).of_le one_le_two)))
        (varianceMixtureMultiplePrior (![1 / 2, 1 / 2] : Fin 2 → ℝ)
          (symmetricTwoTargets 5 1) (strawdermanMixingDensity (3 / 4)) 41) ∧
      IsMinimaxEstimator
        (multipleShrinkageEstimator (![1 / 2, 1 / 2] : Fin 2 → ℝ) (symmetricTwoTargets 5 1)
          (rescaledVarianceMixtureProfile 5 (strawdermanMixingDensity (3 / 4)) 41)) := by
  refine ⟨symmetricTwoTargets_zero_ne_one (by omega) zero_lt_one, ?_⟩
  have hw : ∀ i : Fin 2, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) i :=
    fun i ↦ by fin_cases i <;> norm_num
  have hw_sum : ∑ i : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 1 := by
    rw [Fin.sum_univ_two]; norm_num
  have hα : (3 / 4 : ℝ) < 1 := by norm_num
  have hα_lo : 3 - ((5 : ℕ) : ℝ) / 2 < (3 / 4 : ℝ) := by norm_num
  have hρ_max : strawdermanRhoMax 5 (3 / 4) < 1 := by rw [strawdermanRhoMax_def]; norm_num
  have ht_ge : (3 : ℝ) ≤ strawdermanThreshold 5 (3 / 4) := by
    have hsub := sub_two_le_strawdermanThreshold (by omega : 3 ≤ 5) hα
    norm_num at hsub; exact hsub
  have hD : maxTargetDistSq (symmetricTwoTargets 5 1) = 1 :=
    maxTargetDistSq_symmetricTwoTargets (by omega) zero_le_one
  have ha : max 1 (maxTargetDistSq (symmetricTwoTargets 5 1) / strawdermanThreshold 5 (3 / 4) *
      ((((5 : ℕ) : ℝ) + 2 - 2 * (3 / 4)) / (((5 : ℕ) : ℝ) - 6 + 2 * (3 / 4))) ^ 2) ≤ 41 := by
    rw [hD, show ((((5 : ℕ) : ℝ) + 2 - 2 * (3 / 4)) /
        (((5 : ℕ) : ℝ) - 6 + 2 * (3 / 4))) ^ 2 = 121 by norm_num]
    refine max_le (by norm_num) ?_
    have h1 : 1 / strawdermanThreshold 5 (3 / 4) ≤ 1 / (3 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) ht_ge
    linarith
  exact isBayesEstimator_and_isMinimaxEstimator_strawdermanMultiplePrior_of_rhoMax_lt_one
    hw hw_sum hα hα_lo hρ_max ha

end Papers.arxiv_2607_23717

end
