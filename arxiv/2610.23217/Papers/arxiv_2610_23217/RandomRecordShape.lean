module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satya N. Majumdar, Sanjib Sabhapandit,
   Gregory Schehr, "Emergence of Correlations Between Records and Maximum in Random Time
   Series", arXiv:2610.23217 (v1), https://arxiv.org/abs/2610.23217. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23217.Defs
public import Papers.arxiv_2610_23217.RandomRecordLimit
public import Papers.arxiv_2610_23217.ShapeTransition
public import Papers.arxiv_2610_23217.TailDecay
public import Papers.arxiv_2610_23217.GeneralTailDecay
public import Papers.arxiv_2610_23217.StretchedExpTailDecay
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Weibull.Basic
public import TauCeti.Probability.Distributions.GeneralizedPareto.PDF

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shape and Large-`t` Asymptotics of the Random Record Model Covariance

This module formalizes the remaining continuous-time random record model results from Majumdar,
Sabhapandit, and Schehr (`arXiv:2610.23217v1`), establishing universal single-peak unimodality of
the scaling covariance `C(t)` for `t ≥ 0` and its large-`t` power-law decay across canonical
exponential (`ProbabilityTheory.exponentialPDFReal 1`), stretched-exponential / Weibull
(`TauCeti.Probability.weibullPDFReal γ 1`), and generalized Pareto / Lomax
(`TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)`) parent distributions.

## Main declarations

- `Papers.«arxiv-2610.23217».randomRecordCovDeriv`,
  `Papers.«arxiv-2610.23217».hasDerivAt_randomRecordCov`,
  `Papers.«arxiv-2610.23217».randomRecordCov_deriv_eq`,
  `Papers.«arxiv-2610.23217».strictAntiOn_exp_mul_randomRecordCovDeriv`,
  `Papers.«arxiv-2610.23217».strictAntiOn_exp_mul_deriv_randomRecordCov`,
  `Papers.«arxiv-2610.23217».continuousOn_randomRecordCov`,
  `Papers.«arxiv-2610.23217».randomRecordCov_unimodal`: exact derivative of `C(t)`, strict
  anti-monotonicity of `e^t C'(t)`, continuity on `[0, ∞)`, and existence and uniqueness of the
  global peak `t_star > 0`.
- `Papers.«arxiv-2610.23217».tendsto_mul_randomRecordCov_exponentialPDFReal`,
  `Papers.«arxiv-2610.23217».tendsto_log_randomRecordCov_exponentialPDFReal_div_log`: exact scaling
  `t C(t) → 1` and `log C(t) / log t → -1` for `ProbabilityTheory.exponentialPDFReal 1` (`ν = 1`).
- `Papers.«arxiv-2610.23217».tendsto_log_randomRecordCov_weibullPDFReal_div_log`: logarithmic decay
  exponent `log C(t) / log t → -1` for `TauCeti.Probability.weibullPDFReal γ 1` (`γ > 0`,
  `ν = 1`).
- `Papers.«arxiv-2610.23217».tendsto_rpow_mul_randomRecordCov_generalizedParetoPDFReal`,
  `Papers.«arxiv-2610.23217».tendsto_log_randomRecordCov_generalizedParetoPDFReal_div_log`: exact
  scaling `t^{1 - 1/μ} C(t) → (1 / μ) Γ(1 - 1 / μ)` and `log C(t) / log t → -(1 - 1 / μ)` for
  `TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)` (`μ > 1`, `ν = 1 - 1 / μ`).

## Source correspondence

- `Draft_prl_sub.tex`, Main Text (line 187: non-monotonicity / unimodal shape of `C(t)` and
  large-`t` power-law decay with exponent `ν`).
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_23217

/-! ### 1. Local `einFunc` and Kernel Analytic Prerequisites -/

private lemma one_sub_exp_neg_div_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1 - Real.exp (-u)) / u :=
  div_nonneg (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)]) hu

private lemma one_sub_exp_neg_div_le_one {u : ℝ} (hu : 0 < u) :
    (1 - Real.exp (-u)) / u ≤ 1 := by
  rw [div_le_one hu]; linarith [Real.add_one_le_exp (-u)]

private lemma integrableOn_einKernel (x : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (Set.Ioc 0 x) := by
  by_cases hx : x ≤ 0
  · simp [Set.Ioc_eq_empty_of_le hx]
  · push Not at hx
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (one_sub_exp_neg_div_nonneg hu.1.le)]
    exact one_sub_exp_neg_div_le_one hu.1

private lemma hasDerivAt_einFunc {x : ℝ} (hx : 0 < x) :
    HasDerivAt einFunc ((1 - Real.exp (-x)) / x) x := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr (integrableOn_einKernel x)
  have hev : (fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, (1 - Real.exp (-u)) / u) =ᶠ[𝓝 x] einFunc := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [einFunc_def, intervalIntegral.integral_of_le hy.le]
  have hcont : ContinuousAt (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) x := by
    have hne : x ≠ 0 := hx.ne'; fun_prop (disch := assumption)
  have hsm : StronglyMeasurableAtFilter (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝 x) volume :=
    (by fun_prop : Measurable fun u : ℝ ↦ (1 - Real.exp (-u)) / u).stronglyMeasurable
      |>.stronglyMeasurableAtFilter
  exact (intervalIntegral.integral_hasDerivAt_right hint hsm hcont).congr_of_eventuallyEq hev.symm

private lemma einFunc_sub_einFunc_eq {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    einFunc y - einFunc x = ∫ u in Set.Ioc x y, (1 - Real.exp (-u)) / u := by
  rw [einFunc_def, einFunc_def, ← Set.Ioc_union_Ioc_eq_Ioc hx hxy,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_einKernel x)
      ((integrableOn_einKernel y).mono_set (Set.Ioc_subset_Ioc_left hx))]
  ring

private lemma einFunc_sub_einFunc_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ einFunc y - einFunc x := by
  rw [einFunc_sub_einFunc_eq hx hxy]
  exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦
    one_sub_exp_neg_div_nonneg (hx.trans hu.1.le)

private lemma einFunc_sub_einFunc_le_sub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    einFunc y - einFunc x ≤ y - x := by
  rw [einFunc_sub_einFunc_eq hx hxy]
  calc
    ∫ u in Set.Ioc x y, (1 - Real.exp (-u)) / u ≤ ∫ _ in Set.Ioc x y, (1 : ℝ) :=
      setIntegral_mono_on ((integrableOn_einKernel y).mono_set (Set.Ioc_subset_Ioc_left hx))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu ↦
          one_sub_exp_neg_div_le_one (hx.trans_lt hu.1)
    _ = y - x := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hxy), smul_eq_mul, mul_one]

private lemma einFunc_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ einFunc x := by
  simpa [einFunc_of_nonpos le_rfl] using einFunc_sub_einFunc_nonneg le_rfl hx

private lemma einFunc_le_self {x : ℝ} (hx : 0 ≤ x) : einFunc x ≤ x := by
  simpa [einFunc_of_nonpos le_rfl] using einFunc_sub_einFunc_le_sub le_rfl hx

private lemma continuous_einFunc : Continuous einFunc := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ContinuousAt, einFunc_of_nonpos hx.le]
    exact tendsto_const_nhds.congr' (by
      filter_upwards [Iio_mem_nhds hx] with y hy; exact (einFunc_of_nonpos hy.le).symm)
  · rw [ContinuousAt, einFunc_of_nonpos le_rfl]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Ioo_mem_nhds (by linarith : -ε < 0) hε] with y hy
    rw [Real.dist_eq, sub_zero]
    by_cases hy0 : y ≤ 0
    · rw [einFunc_of_nonpos hy0, abs_zero]; exact hε
    · push Not at hy0
      rw [abs_of_nonneg (einFunc_nonneg hy0.le)]
      exact (einFunc_le_self hy0.le).trans_lt hy.2
  · exact (hasDerivAt_einFunc hx).continuousAt

private lemma continuous_recordCovKernel (t : ℝ) :
    Continuous fun s : ℝ ↦ Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t)) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (continuous_const.sub (continuous_einFunc.comp
      ((continuous_const.sub continuous_id).mul continuous_const)))

private lemma einFunc_sub_einFunc_le_div {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    einFunc y - einFunc x ≤ (y - x) / x := by
  rw [einFunc_sub_einFunc_eq hx.le hxy]
  calc
    ∫ u in Set.Ioc x y, (1 - Real.exp (-u)) / u ≤ ∫ _ in Set.Ioc x y, x⁻¹ := by
      refine setIntegral_mono_on
        ((integrableOn_einKernel y).mono_set (Set.Ioc_subset_Ioc_left hx.le))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu ↦ ?_
      have h1e : 1 - Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
      exact (div_le_div_of_nonneg_right h1e (hx.trans hu.1).le).trans
        (by rw [one_div]; exact inv_anti₀ hx hu.1.le)
    _ = (y - x) / x := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hxy), smul_eq_mul, div_eq_mul_inv]

private lemma einFunc_sub_one_sub_mul_le_two_mul {t s : ℝ} (ht : 0 < t)
    (hs0 : 0 ≤ s) (hs_half : s ≤ 1 / 2) :
    einFunc t - einFunc ((1 - s) * t) ≤ 2 * s := by
  have hlot : (1 - s) * t ≤ t := mul_le_of_le_one_left ht.le (sub_le_self 1 hs0)
  refine (einFunc_sub_einFunc_le_div (mul_pos (by linarith) ht) hlot).trans ?_
  rw [show t - (1 - s) * t = s * t by ring, mul_div_mul_right _ _ ht.ne',
    div_le_iff₀ (by linarith : 0 < 1 - s)]
  nlinarith

private lemma hasDerivAt_einFunc_one_sub_mul {s t : ℝ} (hs1 : s ≤ 1) (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ ↦ einFunc ((1 - s) * τ))
      ((1 - Real.exp (-((1 - s) * t))) / t) t := by
  rcases eq_or_lt_of_le hs1 with rfl | hs_lt
  · simp only [sub_self, zero_mul, neg_zero, Real.exp_zero, zero_div]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ einFunc_of_nonpos le_rfl)
  · have h1s : 0 < 1 - s := sub_pos.mpr hs_lt
    refine ((hasDerivAt_einFunc (mul_pos h1s ht)).comp t
      ((hasDerivAt_id' t).const_mul (1 - s))).congr_deriv ?_
    field_simp [h1s.ne', ht.ne']

private lemma hasDerivAt_recordCovKernel {s t : ℝ} (hs1 : s ≤ 1) (ht : 0 < t) :
    HasDerivAt
      (fun τ : ℝ ↦ Real.exp (-τ * s) * (einFunc τ - einFunc ((1 - s) * τ)))
      (-s * Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t)) +
        Real.exp (-t) * ((1 - Real.exp (-t * s)) / t)) t := by
  have hexp_d : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ * s)) (-s * Real.exp (-t * s)) t := by
    have h := (Real.hasDerivAt_exp (-t * s)).comp t ((hasDerivAt_id' t).neg.mul_const s)
    exact h.congr_deriv (by ring)
  have hdiff_d := (hasDerivAt_einFunc ht).sub (hasDerivAt_einFunc_one_sub_mul hs1 ht)
  refine (hexp_d.mul hdiff_d).congr_deriv ?_
  dsimp only [Pi.sub_apply]
  have hexp_id : Real.exp (-t * s) * Real.exp (-((1 - s) * t)) = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_id2 : Real.exp (-t * s) * Real.exp (-t) = Real.exp (-t) * Real.exp (-t * s) := by ring
  linear_combination ((1 : ℝ) / t) * hexp_id + (-(1 : ℝ) / t) * hexp_id2

private lemma recordCovKernel_deriv_norm_le {s t b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 < t) (htb : t ≤ b) :
    ‖-s * Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t)) +
        Real.exp (-t) * ((1 - Real.exp (-t * s)) / t)‖ ≤ (b + 1) * s := by
  have h1 : ‖-s * Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t))‖ ≤ b * s := by
    obtain ⟨hlo, hhi⟩ := recordCovKernel_bounds ht0.le hs0 hs1
    rw [Real.norm_eq_abs, show -s * Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t)) =
      -(s * (Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t)))) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg hs0 hlo)]
    exact (mul_le_mul_of_nonneg_left hhi hs0).trans
      ((mul_le_mul hs1 (mul_le_mul_of_nonneg_right htb hs0) (mul_nonneg ht0.le hs0)
        zero_le_one).trans_eq (one_mul _))
  have h2 : ‖Real.exp (-t) * ((1 - Real.exp (-t * s)) / t)‖ ≤ s := by
    have hdiv_nn : 0 ≤ (1 - Real.exp (-t * s)) / t :=
      div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) ht0.le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hdiv_nn)]
    have hdiv : (1 - Real.exp (-t * s)) / t ≤ s := by
      rw [div_le_iff₀ ht0]; linarith [Real.add_one_le_exp (-t * s)]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) hdiv hdiv_nn zero_le_one).trans_eq
      (one_mul s)
  exact (norm_add_le _ _).trans (by linarith)

/-! ### 2. Derivative and Universal Unimodality of `randomRecordCov` -/

/-- Explicit integral formula for the derivative `C'(t)` of `randomRecordCov f` for `t > 0`
(line 187). -/
def randomRecordCovDeriv (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ M in Set.Ioi 0,
    (-wetSurvival f M * Real.exp (-t * wetSurvival f M) *
      (einFunc t - einFunc ((1 - wetSurvival f M) * t)) +
      Real.exp (-t) * ((1 - Real.exp (-t * wetSurvival f M)) / t))

/-- Definitional unfolding of `randomRecordCovDeriv`. -/
theorem randomRecordCovDeriv_def (f : ℝ → ℝ) (t : ℝ) :
    randomRecordCovDeriv f t =
      ∫ M in Set.Ioi 0,
        (-wetSurvival f M * Real.exp (-t * wetSurvival f M) *
          (einFunc t - einFunc ((1 - wetSurvival f M) * t)) +
          Real.exp (-t) * ((1 - Real.exp (-t * wetSurvival f M)) / t)) := by
  rw [randomRecordCovDeriv]

private lemma continuous_recordCovKernelDeriv (t : ℝ) :
    Continuous fun s : ℝ ↦
      -s * Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t)) +
        Real.exp (-t) * ((1 - Real.exp (-t * s)) / t) := by
  have h1 : Continuous fun s : ℝ ↦
      -s * Real.exp (-t * s) * (einFunc t - einFunc ((1 - s) * t)) :=
    ((continuous_id.neg).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (continuous_const.sub (continuous_einFunc.comp
        ((continuous_const.sub continuous_id).mul continuous_const)))
  have h2 : Continuous fun s : ℝ ↦ Real.exp (-t) * ((1 - Real.exp (-t * s)) / t) :=
    continuous_const.mul
      ((continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div_const t)
  exact h1.add h2

/-- Differentiability of `randomRecordCov f` at every `t > 0` under `0 ≤ F̄ ≤ 1` and
`IntegrableOn F̄ (Set.Ioi 0)` (line 187). -/
theorem hasDerivAt_randomRecordCov
    {f : ℝ → ℝ}
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (randomRecordCov f) (randomRecordCovDeriv f t) t := by
  let F : ℝ → ℝ → ℝ := fun τ M ↦
    Real.exp (-τ * wetSurvival f M) * (einFunc τ - einFunc ((1 - wetSurvival f M) * τ))
  let F' : ℝ → ℝ → ℝ := fun τ M ↦
    -wetSurvival f M * Real.exp (-τ * wetSurvival f M) *
      (einFunc τ - einFunc ((1 - wetSurvival f M) * τ)) +
      Real.exp (-τ) * ((1 - Real.exp (-τ * wetSurvival f M)) / τ)
  have hball : Metric.ball t (t / 2) ∈ 𝓝 t := Metric.ball_mem_nhds t (half_pos ht)
  have hmeas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (F τ) (volume.restrict (Set.Ioi 0)) :=
    Filter.Eventually.of_forall fun τ ↦
      (continuous_recordCovKernel τ).comp_aestronglyMeasurable hint.aestronglyMeasurable
  have hF_int : Integrable (F t) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_randomRecordCov_integrand hnonneg hle1 hint ht.le
  have hF'_meas : AEStronglyMeasurable (F' t) (volume.restrict (Set.Ioi 0)) :=
    (continuous_recordCovKernelDeriv t).comp_aestronglyMeasurable hint.aestronglyMeasurable
  have hbound : ∀ᵐ M ∂(volume.restrict (Set.Ioi 0)),
      ∀ τ ∈ Metric.ball t (t / 2), ‖F' τ M‖ ≤ (3 * t / 2 + 1) * wetSurvival f M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM τ hτ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    exact recordCovKernel_deriv_norm_le (hnonneg M hM) (hle1 M hM) (by linarith) (by linarith)
  have hdiff : ∀ᵐ M ∂(volume.restrict (Set.Ioi 0)),
      ∀ τ ∈ Metric.ball t (t / 2), HasDerivAt (fun u ↦ F u M) (F' τ M) τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM τ hτ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    exact hasDerivAt_recordCovKernel (hle1 M hM) (by linarith)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hmeas hF_int hF'_meas
    hbound (hint.const_mul (3 * t / 2 + 1)) hdiff).2
  rw [randomRecordCovDeriv_def]
  exact hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
    randomRecordCov_def f τ)

/-- Explicit formula for `deriv (randomRecordCov f) t` for `t > 0`. -/
theorem randomRecordCov_deriv_eq
    {f : ℝ → ℝ}
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    deriv (randomRecordCov f) t = randomRecordCovDeriv f t :=
  (hasDerivAt_randomRecordCov hnonneg hle1 hint ht).deriv

private lemma integrableOn_randomRecordCovDeriv
    {f : ℝ → ℝ}
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun M : ℝ ↦
      -wetSurvival f M * Real.exp (-t * wetSurvival f M) *
        (einFunc t - einFunc ((1 - wetSurvival f M) * t)) +
        Real.exp (-t) * ((1 - Real.exp (-t * wetSurvival f M)) / t)) (Set.Ioi 0) := by
  refine (hint.const_mul (t + 1)).mono'
    ((continuous_recordCovKernelDeriv t).comp_aestronglyMeasurable hint.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
  exact recordCovKernel_deriv_norm_le (hnonneg M hM) (hle1 M hM) ht le_rfl

private def expMulDerivKer (t s : ℝ) : ℝ :=
  -s * Real.exp ((1 - s) * t) * (einFunc t - einFunc ((1 - s) * t)) +
    (1 - Real.exp (-t * s)) / t

private def expMulDerivKer' (t s : ℝ) : ℝ :=
  -(s * (1 - s) * Real.exp ((1 - s) * t) * (einFunc t - einFunc ((1 - s) * t)) +
    (1 + t * s - (1 + 2 * (t * s)) * Real.exp (-(t * s))) / t ^ 2)

private lemma continuous_expMulDerivKer (t : ℝ) : Continuous (expMulDerivKer t) := by
  have h1 : Continuous fun s : ℝ ↦
      -s * Real.exp ((1 - s) * t) * (einFunc t - einFunc ((1 - s) * t)) :=
    ((continuous_id.neg).mul (Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).mul continuous_const))).mul
      (continuous_const.sub (continuous_einFunc.comp
        ((continuous_const.sub continuous_id).mul continuous_const)))
  have h2 : Continuous fun s : ℝ ↦ (1 - Real.exp (-t * s)) / t :=
    (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div_const
      t
  exact h1.add h2

private lemma continuous_expMulDerivKer' (t : ℝ) : Continuous (expMulDerivKer' t) := by
  have h1 : Continuous fun s : ℝ ↦
      s * (1 - s) * Real.exp ((1 - s) * t) * (einFunc t - einFunc ((1 - s) * t)) :=
    (((continuous_id.mul (continuous_const.sub continuous_id)).mul
      (Real.continuous_exp.comp ((continuous_const.sub continuous_id).mul continuous_const))).mul
      (continuous_const.sub (continuous_einFunc.comp
        ((continuous_const.sub continuous_id).mul continuous_const))))
  have h2 : Continuous fun s : ℝ ↦
      (1 + t * s - (1 + 2 * (t * s)) * Real.exp (-(t * s))) / t ^ 2 :=
    ((continuous_const.add (continuous_const.mul continuous_id)).sub
      ((continuous_const.add (continuous_const.mul (continuous_const.mul continuous_id))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))).div_const (t ^ 2)
  exact (h1.add h2).neg

private lemma exp_mul_randomRecordCovDeriv_eq (f : ℝ → ℝ) (t : ℝ) :
    Real.exp t * randomRecordCovDeriv f t =
      ∫ M in Set.Ioi 0, expMulDerivKer t (wetSurvival f M) := by
  rw [randomRecordCovDeriv_def, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun M _ ↦ ?_
  dsimp only [expMulDerivKer]
  have he1 : Real.exp t * Real.exp (-t * wetSurvival f M) =
      Real.exp ((1 - wetSurvival f M) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination
    (-wetSurvival f M * (einFunc t - einFunc ((1 - wetSurvival f M) * t))) * he1 +
      ((1 - Real.exp (-t * wetSurvival f M)) / t) * he2

private lemma hasDerivAt_expMulDerivKer {s t : ℝ} (hs1 : s ≤ 1) (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ ↦ expMulDerivKer τ s) (expMulDerivKer' t s) t := by
  dsimp only [expMulDerivKer, expMulDerivKer']
  have he_d : HasDerivAt (fun τ : ℝ ↦ Real.exp ((1 - s) * τ))
      ((1 - s) * Real.exp ((1 - s) * t)) t := by
    have h := (Real.hasDerivAt_exp ((1 - s) * t)).comp t ((hasDerivAt_id' t).const_mul (1 - s))
    refine h.congr_deriv ?_; ring
  have hd_d : HasDerivAt (fun τ : ℝ ↦ einFunc τ - einFunc ((1 - s) * τ))
      ((1 - Real.exp (-t)) / t - (1 - Real.exp (-((1 - s) * t))) / t) t :=
    (hasDerivAt_einFunc ht).sub (hasDerivAt_einFunc_one_sub_mul hs1 ht)
  have hterm1 : HasDerivAt
      (fun τ : ℝ ↦ -s * Real.exp ((1 - s) * τ) * (einFunc τ - einFunc ((1 - s) * τ)))
      ((-s * ((1 - s) * Real.exp ((1 - s) * t))) * (einFunc t - einFunc ((1 - s) * t)) +
        (-s * Real.exp ((1 - s) * t)) *
          ((1 - Real.exp (-t)) / t - (1 - Real.exp (-((1 - s) * t))) / t)) t :=
    (he_d.const_mul (-s)).mul hd_d
  have hnum_d : HasDerivAt (fun τ : ℝ ↦ 1 - Real.exp (-τ * s)) (s * Real.exp (-t * s)) t := by
    have h := (Real.hasDerivAt_exp (-t * s)).comp t ((hasDerivAt_id' t).neg.mul_const s)
    refine (h.const_sub 1).congr_deriv ?_; ring
  have hterm2 : HasDerivAt (fun τ : ℝ ↦ (1 - Real.exp (-τ * s)) / τ)
      ((s * Real.exp (-t * s) * t - (1 - Real.exp (-t * s)) * 1) / t ^ 2) t :=
    hnum_d.div (hasDerivAt_id' t) ht.ne'
  refine (hterm1.add hterm2).congr_deriv ?_
  have he_id1 : Real.exp ((1 - s) * t) * Real.exp (-((1 - s) * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he_id2 : Real.exp ((1 - s) * t) * Real.exp (-t) = Real.exp (-t * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have he_neg : Real.exp (-(t * s)) = Real.exp (-t * s) := by congr 1; ring
  rw [he_neg, show (-s * Real.exp ((1 - s) * t)) *
      ((1 - Real.exp (-t)) / t - (1 - Real.exp (-((1 - s) * t))) / t) =
      -s * (Real.exp ((1 - s) * t) * Real.exp (-((1 - s) * t)) -
        Real.exp ((1 - s) * t) * Real.exp (-t)) / t by ring, he_id1, he_id2]
  field_simp [ht.ne']; ring

private lemma one_add_x_sub_pos_and_le {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 + x - (1 + 2 * x) * Real.exp (-x) ∧
      1 + x - (1 + 2 * x) * Real.exp (-x) ≤ 2 * x ^ 2 ∧
      (0 < x → 0 < 1 + x - (1 + 2 * x) * Real.exp (-x)) := by
  have hexp_sum : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h; linarith
  have hpoly : (1 + x) * Real.exp x - (1 + 2 * x) ≥ 3 / 2 * x ^ 2 + 1 / 2 * x ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left hexp_sum (by linarith : 0 ≤ 1 + x)
    linarith
  have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hexp_prod : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hid : 1 + x - (1 + 2 * x) * Real.exp (-x) =
      Real.exp (-x) * ((1 + x) * Real.exp x - (1 + 2 * x)) := by
    linear_combination (1 + x) * hexp_prod.symm
  have hlo : 0 ≤ 1 + x - (1 + 2 * x) * Real.exp (-x) := by
    rw [hid]
    exact mul_nonneg hexp_pos.le (by nlinarith [pow_nonneg hx 3, sq_nonneg x])
  have hhi : 1 + x - (1 + 2 * x) * Real.exp (-x) ≤ 2 * x ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (-x)] : 1 - x ≤ Real.exp (-x)) (by linarith : 0 ≤ 1 + 2 * x)
    linarith
  refine ⟨hlo, hhi, fun hx_pos ↦ ?_⟩
  rw [hid]
  exact mul_pos hexp_pos (by nlinarith [pow_nonneg hx_pos.le 3, sq_pos_of_pos hx_pos])

private lemma expMulDerivKer'_bounds {s t b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 < t) (htb : t ≤ b) :
    expMulDerivKer' t s ≤ 0 ∧ (0 < s → expMulDerivKer' t s < 0) ∧
      ‖expMulDerivKer' t s‖ ≤ (b * Real.exp b + 2) * s := by
  dsimp only [expMulDerivKer']
  obtain ⟨hker_nn, hker_le⟩ := recordCovKernel_bounds ht0.le hs0 hs1
  have hlo0 : 0 ≤ (1 - s) * t := mul_nonneg (sub_nonneg.mpr hs1) ht0.le
  have hlot : (1 - s) * t ≤ t := mul_le_of_le_one_left ht0.le (sub_le_self 1 hs0)
  have hdiff_nn := einFunc_sub_einFunc_nonneg hlo0 hlot
  have hdiff_le := einFunc_sub_einFunc_le_sub hlo0 hlot
  obtain ⟨h2_nn, h2_le, h2_pos⟩ := one_add_x_sub_pos_and_le (mul_nonneg ht0.le hs0)
  have ht1_nn : 0 ≤ s * (1 - s) * Real.exp ((1 - s) * t) * (einFunc t - einFunc ((1 - s) * t)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hs1)) (Real.exp_pos _).le) hdiff_nn
  have ht2_nn : 0 ≤ (1 + t * s - (1 + 2 * (t * s)) * Real.exp (-(t * s))) / t ^ 2 :=
    div_nonneg h2_nn (sq_nonneg t)
  refine ⟨by linarith, fun hs_pos ↦ ?_, ?_⟩
  · have := div_pos (h2_pos (mul_pos ht0 hs_pos)) (sq_pos_of_pos ht0); linarith
  · rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
    have h1s_le : 1 - s ≤ 1 := sub_le_self 1 hs0
    have hexp_le : Real.exp ((1 - s) * t) ≤ Real.exp b := Real.exp_le_exp.mpr (by nlinarith)
    have hdiff_b : einFunc t - einFunc ((1 - s) * t) ≤ b := hdiff_le.trans (by nlinarith)
    have h1_bnd : s * (1 - s) * Real.exp ((1 - s) * t) * (einFunc t - einFunc ((1 - s) * t)) ≤
        b * Real.exp b * s :=
      (by gcongr : s * (1 - s) * Real.exp ((1 - s) * t) *
        (einFunc t - einFunc ((1 - s) * t)) ≤ s * 1 * Real.exp b * b).trans_eq (by ring)
    have h2_bnd : (1 + t * s - (1 + 2 * (t * s)) * Real.exp (-(t * s))) / t ^ 2 ≤ 2 * s := by
      have hsq := div_le_div_of_nonneg_right h2_le (sq_nonneg t)
      rw [show 2 * (t * s) ^ 2 / t ^ 2 = 2 * s ^ 2 by field_simp [ht0.ne']] at hsq
      nlinarith
    linarith

private lemma hasDerivAt_exp_mul_randomRecordCovDeriv
    {f : ℝ → ℝ}
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hμ1 : 0 < firstTailMoment f)
    {t : ℝ} (ht : 0 < t) :
    ∃ g' : ℝ, g' < 0 ∧
      HasDerivAt (fun τ : ℝ ↦ Real.exp τ * randomRecordCovDeriv f τ) g' t := by
  let F : ℝ → ℝ → ℝ := fun τ M ↦ expMulDerivKer τ (wetSurvival f M)
  let F' : ℝ → ℝ → ℝ := fun τ M ↦ expMulDerivKer' τ (wetSurvival f M)
  let b : ℝ := 3 * t / 2
  have hball : Metric.ball t (t / 2) ∈ 𝓝 t := Metric.ball_mem_nhds t (half_pos ht)
  have hmeas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (F τ) (volume.restrict (Set.Ioi 0)) :=
    Filter.Eventually.of_forall fun τ ↦
      (continuous_expMulDerivKer τ).comp_aestronglyMeasurable hint.aestronglyMeasurable
  have hF_int : IntegrableOn (F t) (Set.Ioi 0) :=
    ((integrableOn_randomRecordCovDeriv hnonneg hle1 hint ht).const_mul (Real.exp t)).congr
      (Filter.Eventually.of_forall fun M ↦ by
        dsimp only [F, expMulDerivKer]
        have he1 : Real.exp t * Real.exp (-t * wetSurvival f M) =
            Real.exp ((1 - wetSurvival f M) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp t * Real.exp (-t) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linear_combination
          (-wetSurvival f M * (einFunc t - einFunc ((1 - wetSurvival f M) * t))) * he1 +
            ((1 - Real.exp (-t * wetSurvival f M)) / t) * he2)
  have hF'_meas : AEStronglyMeasurable (F' t) (volume.restrict (Set.Ioi 0)) :=
    (continuous_expMulDerivKer' t).comp_aestronglyMeasurable hint.aestronglyMeasurable
  have hbound : ∀ᵐ M ∂(volume.restrict (Set.Ioi 0)),
      ∀ τ ∈ Metric.ball t (t / 2), ‖F' τ M‖ ≤ (b * Real.exp b + 2) * wetSurvival f M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM τ hτ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    exact (expMulDerivKer'_bounds (hnonneg M hM) (hle1 M hM) (by linarith)
      (by dsimp only [b]; linarith)).2.2
  have hdiff : ∀ᵐ M ∂(volume.restrict (Set.Ioi 0)),
      ∀ τ ∈ Metric.ball t (t / 2), HasDerivAt (fun u ↦ F u M) (F' τ M) τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM τ hτ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    exact hasDerivAt_expMulDerivKer (hle1 M hM) (by linarith)
  obtain ⟨hF'_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hmeas hF_int
    hF'_meas hbound (hint.const_mul (b * Real.exp b + 2)) hdiff
  have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] wetSurvival f :=
    (ae_restrict_mem measurableSet_Ioi).mono hnonneg
  rw [firstTailMoment_def,
    MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hf_nn hint] at hμ1
  have hneg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun M ↦ -F' t M :=
    (ae_restrict_mem measurableSet_Ioi).mono fun M hM ↦
      neg_nonneg.mpr (expMulDerivKer'_bounds (hnonneg M hM) (hle1 M hM) ht le_rfl).1
  have hneg_int : Integrable (fun M ↦ -F' t M) (volume.restrict (Set.Ioi 0)) := hF'_int.neg
  have hpos_int : 0 < ∫ M in Set.Ioi 0, -F' t M := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hneg_nn hneg_int]
    have hsub : Function.support (wetSurvival f) ∩ Set.Ioi 0 ⊆
        Function.support (fun M ↦ -F' t M) ∩ Set.Ioi 0 := by
      intro M ⟨hM_supp, hM⟩
      have hs_pos : 0 < wetSurvival f M :=
        lt_of_le_of_ne (hnonneg M hM) (Ne.symm (Function.mem_support.mp hM_supp))
      have hlt := (expMulDerivKer'_bounds (hnonneg M hM) (hle1 M hM) ht le_rfl).2.1 hs_pos
      exact ⟨ne_of_gt (neg_pos.mpr hlt), hM⟩
    exact lt_of_lt_of_le hμ1 (measure_mono hsub)
  rw [MeasureTheory.integral_neg] at hpos_int
  refine ⟨∫ M in Set.Ioi 0, F' t M, by linarith, ?_⟩
  exact hderiv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ exp_mul_randomRecordCovDeriv_eq f τ)

/-- Strict anti-monotonicity of `t ↦ exp(t) * C'(t)` on `(0, ∞)` whenever `0 ≤ F̄ ≤ 1`, `F̄` is
integrable on `(0, ∞)`, and `μ_1 > 0` (line 187). -/
theorem strictAntiOn_exp_mul_randomRecordCovDeriv
    {f : ℝ → ℝ}
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hμ1 : 0 < firstTailMoment f) :
    StrictAntiOn (fun t : ℝ ↦ Real.exp t * randomRecordCovDeriv f t) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp t * randomRecordCovDeriv f t) (Set.Ioi 0) :=
    fun t (ht : 0 < t) ↦
      let ⟨_, _, hd⟩ := hasDerivAt_exp_mul_randomRecordCovDeriv hnonneg hle1 hint hμ1 ht
      hd.continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) hcont fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  obtain ⟨g', hg'_neg, hd⟩ := hasDerivAt_exp_mul_randomRecordCovDeriv hnonneg hle1 hint hμ1 ht
  rwa [hd.deriv]

/-- Strict anti-monotonicity of `t ↦ exp(t) * deriv (randomRecordCov f) t` on `(0, ∞)`. -/
theorem strictAntiOn_exp_mul_deriv_randomRecordCov
    {f : ℝ → ℝ}
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hμ1 : 0 < firstTailMoment f) :
    StrictAntiOn (fun t : ℝ ↦ Real.exp t * deriv (randomRecordCov f) t) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [randomRecordCov_deriv_eq hnonneg hle1 hint hx, randomRecordCov_deriv_eq hnonneg hle1 hint hy]
  exact strictAntiOn_exp_mul_randomRecordCovDeriv hnonneg hle1 hint hμ1 hx hy hxy

/-- Continuity of `randomRecordCov f` on `[0, ∞)` (line 187). -/
theorem continuousOn_randomRecordCov
    {f : ℝ → ℝ}
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) :
    ContinuousOn (randomRecordCov f) (Set.Ici 0) := by
  intro t (ht : 0 ≤ t)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, randomRecordCov_zero]
    have hdiv := tendsto_randomRecordCov_div_self hnonneg hle1 hint
    have hid : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (nhds 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hmul := hid.mul hdiv
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    field_simp [hτ.ne']
  · exact (hasDerivAt_randomRecordCov hnonneg hle1 hint ht_pos).continuousAt.continuousWithinAt

/-- Universal single-peak unimodality of `randomRecordCov f` on `[0, ∞)` (line 187): there exists
a unique `t_star > 0` such that `C(t)` is strictly increasing on `[0, t_star]`, strictly
decreasing on `[t_star, ∞)`, and attains its unique strict global maximum at `t_star`. -/
theorem randomRecordCov_unimodal
    {f : ℝ → ℝ}
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hμ1 : 0 < firstTailMoment f) :
    ∃! t_star : ℝ, 0 < t_star ∧
      StrictMonoOn (randomRecordCov f) (Set.Icc 0 t_star) ∧
      StrictAntiOn (randomRecordCov f) (Set.Ici t_star) ∧
      (∀ t : ℝ, 0 ≤ t → t ≠ t_star → randomRecordCov f t < randomRecordCov f t_star) := by
  let C : ℝ → ℝ := randomRecordCov f
  let C' : ℝ → ℝ := randomRecordCovDeriv f
  let h : ℝ → ℝ := fun t ↦ Real.exp t * C' t
  have hC_cont : ContinuousOn C (Set.Ici 0) := continuousOn_randomRecordCov hnonneg hle1 hint
  have hC_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt C (C' t) t :=
    fun _ ht ↦ hasDerivAt_randomRecordCov hnonneg hle1 hint ht
  have hh_anti : StrictAntiOn h (Set.Ioi 0) :=
    strictAntiOn_exp_mul_randomRecordCovDeriv hnonneg hle1 hint hμ1
  have hh_cont : ContinuousOn h (Set.Ioi 0) := fun t (ht : 0 < t) ↦
    let ⟨_, _, hd⟩ := hasDerivAt_exp_mul_randomRecordCovDeriv hnonneg hle1 hint hμ1 ht
    hd.continuousAt.continuousWithinAt
  have hpos1 : 0 < C 1 := randomRecordCov_pos hnonneg hle1 hint hμ1 zero_lt_one
  obtain ⟨c₁, hc₁_mem, hc₁_slope⟩ := exists_hasDerivAt_eq_slope C C' zero_lt_one
    (hC_cont.mono Set.Icc_subset_Ici_self) (fun t ht ↦ hC_deriv t ht.1)
  have hh_c1_pos : 0 < h c₁ := by
    have hc1_d : 0 < C' c₁ := by
      dsimp only [C] at hc₁_slope
      rw [hc₁_slope, randomRecordCov_zero, sub_zero, sub_zero, div_one]; exact hpos1
    exact mul_pos (Real.exp_pos c₁) hc1_d
  obtain ⟨t₁, t₂, ht₁_pos, ht₁₂, _, ht₂_lt⟩ :=
    randomRecordCov_nonmonotone hnonneg hle1 hint hμ1
  obtain ⟨c₂, hc₂_mem, hc₂_slope⟩ := exists_hasDerivAt_eq_slope C C' ht₁₂
    (hC_cont.mono (fun _ hx ↦ ht₁_pos.le.trans hx.1))
    (fun t ht ↦ hC_deriv t (ht₁_pos.trans ht.1))
  have hh_c2_neg : h c₂ < 0 := by
    have hc2_d : C' c₂ < 0 := by
      rw [hc₂_slope]; exact div_neg_of_neg_of_pos (sub_neg.mpr ht₂_lt) (sub_pos.mpr ht₁₂)
    exact mul_neg_of_pos_of_neg (Real.exp_pos c₂) hc2_d
  have hc₁_pos : 0 < c₁ := hc₁_mem.1
  have hc₂_pos : 0 < c₂ := ht₁_pos.trans hc₂_mem.1
  have hc₁₂ : c₁ < c₂ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · linarith [hh_anti hc₂_pos hc₁_pos hlt]
  have hIcc_sub : Set.Icc c₁ c₂ ⊆ Set.Ioi 0 := fun _ hx ↦ hc₁_pos.trans_le hx.1
  have h0_mem : (0 : ℝ) ∈ Set.Icc (h c₂) (h c₁) := ⟨hh_c2_neg.le, hh_c1_pos.le⟩
  obtain ⟨t_star, ht_star_mem, ht_star_eq⟩ :=
    intermediate_value_Icc' hc₁₂.le (hh_cont.mono hIcc_sub) h0_mem
  have ht_star_pos : 0 < t_star := hc₁_pos.trans_le ht_star_mem.1
  have hmono : StrictMonoOn C (Set.Icc 0 t_star) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t_star)
      (hC_cont.mono Set.Icc_subset_Ici_self) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    dsimp only [C]
    rw [randomRecordCov_deriv_eq hnonneg hle1 hint ht.1]
    have hgt : 0 < h t := by rw [← ht_star_eq]; exact hh_anti ht.1 ht_star_pos ht.2
    exact (mul_pos_iff_of_pos_left (Real.exp_pos t)).mp hgt
  have hanti : StrictAntiOn C (Set.Ici t_star) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici t_star)
      (hC_cont.mono (Set.Ici_subset_Ici.mpr ht_star_pos.le)) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := ht_star_pos.trans ht
    dsimp only [C]
    rw [randomRecordCov_deriv_eq hnonneg hle1 hint ht_pos]
    have hlt : h t < 0 := by rw [← ht_star_eq]; exact hh_anti ht_star_pos ht_pos ht
    exact (mul_neg_iff.mp hlt).elim (fun h1 ↦ h1.2)
      (fun h1 ↦ absurd h1.1 (lt_asymm (Real.exp_pos t)))
  have hpeak : ∀ t : ℝ, 0 ≤ t → t ≠ t_star → C t < C t_star := by
    intro t ht0 hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨ht0, hlt.le⟩ ⟨ht_star_pos.le, le_rfl⟩ hlt
    · exact hanti le_rfl hgt.le hgt
  refine ⟨t_star, ⟨ht_star_pos, hmono, hanti, hpeak⟩, fun t' ⟨ht'_pos, _, _, ht'_peak⟩ ↦ ?_⟩
  by_contra hne
  have h1 := hpeak t' ht'_pos.le hne
  have h2 := ht'_peak t_star ht_star_pos.le (Ne.symm hne)
  linarith

/-! ### 3. Large-`t` Asymptotics Across Tail Classes -/

private lemma tendsto_mul_einFunc_sub_atTop {w : ℝ → ℝ} {w₀ : ℝ}
    (hw : Tendsto w atTop (nhds w₀)) (hw_nn : ∀ᶠ t : ℝ in atTop, 0 ≤ w t) :
    Tendsto (fun t : ℝ ↦ t * (einFunc t - einFunc (t - w t))) atTop (nhds w₀) := by
  have hwt_lim : Tendsto (fun t : ℝ ↦ t - w t) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (hw.eventually
      (Ioo_mem_nhds (by linarith : w₀ - 1 < w₀) (by linarith : w₀ < w₀ + 1)))
    refine ⟨max M₁ (B + w₀ + 1), fun t ht ↦ ?_⟩
    have := (hM₁ t (le_trans (le_max_left _ _) ht)).2
    linarith [le_max_right M₁ (B + w₀ + 1)]
  have hlo : Tendsto (fun t : ℝ ↦ w t * (1 - Real.exp (-(t - w t)))) atTop (nhds w₀) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-(t - w t))) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hwt_lim))
    simpa using hw.mul h1
  have hhi : Tendsto (fun t : ℝ ↦ w t * (t / (t - w t))) atTop (nhds w₀) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 - w t / t)⁻¹) atTop (nhds 1) := by
      have hd : Tendsto (fun t : ℝ ↦ w t / t) atTop (nhds 0) := hw.div_atTop tendsto_id
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hd).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
    have hlim := hw.mul h1
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
      hwt_lim.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with t ht htw
    field_simp [ht.ne', htw.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hw_nn, hwt_lim.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with t hwt htw
    have hlt : t - w t ≤ t := by linarith
    rw [einFunc_sub_einFunc_eq htw.le hlt]
    have h1 : ∫ _u in Set.Ioc (t - w t) t, (1 - Real.exp (-(t - w t))) / t ≤
        ∫ u in Set.Ioc (t - w t) t, (1 - Real.exp (-u)) / u := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((integrableOn_einKernel t).mono_set (Set.Ioc_subset_Ioc_left htw.le))
        measurableSet_Ioc fun u hu ↦ ?_
      have hnum : 1 - Real.exp (-(t - w t)) ≤ 1 - Real.exp (-u) :=
        sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hu.1.le)) 1
      have hnum_nn : 0 ≤ 1 - Real.exp (-(t - w t)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr htw.le))
      exact div_le_div₀ (hnum_nn.trans hnum) hnum (lt_trans htw hu.1) hu.2
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h1
    have ht0 : 0 < t := lt_of_lt_of_le htw hlt
    have hmul := mul_le_mul_of_nonneg_left h1 ht0.le
    calc
      w t * (1 - Real.exp (-(t - w t)))
        = t * ((t - (t - w t)) * ((1 - Real.exp (-(t - w t))) / t)) := by
          field_simp [ht0.ne']; ring
      _ ≤ t * ∫ u in Set.Ioc (t - w t) t, (1 - Real.exp (-u)) / u := hmul
  · filter_upwards [hw_nn, hwt_lim.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with t hwt htw
    have hlt : t - w t ≤ t := by linarith
    have ht0 : 0 < t := lt_of_lt_of_le htw hlt
    calc
      t * (einFunc t - einFunc (t - w t))
        ≤ t * ((t - (t - w t)) / (t - w t)) :=
          mul_le_mul_of_nonneg_left (einFunc_sub_einFunc_le_div htw hlt) ht0.le
      _ = w t * (t / (t - w t)) := by field_simp [htw.ne']; ring

private lemma integrable_and_integral_of_hasDerivAt_of_nonneg {f f' : ℝ → ℝ} {m n : ℝ}
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf'nn : ∀ x : ℝ, 0 ≤ f' x)
    (hbot : Tendsto f atBot (nhds m)) (htop : Tendsto f atTop (nhds n)) :
    Integrable f' ∧ ∫ x : ℝ, f' x = n - m := by
  have hint_pos : IntegrableOn f' (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hderiv x) (fun x _ ↦ hf'nn x) htop
  have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun y ↦ -f (-y)) (f' (-x)) x :=
    fun x _ ↦ (((hderiv (-x)).comp x (hasDerivAt_neg x)).neg).congr_deriv (by ring)
  have hint_neg_comp : IntegrableOn (fun x : ℝ ↦ f' (-x)) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hg_deriv (fun x _ ↦ hf'nn (-x))
      ((hbot.comp tendsto_neg_atTop_atBot).neg)
  have hint_iio : IntegrableOn f' (Set.Iio 0) := by
    have hmp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := f') (s := Set.Iio 0)
    rw [show (Neg.neg ⁻¹' Set.Iio (0 : ℝ)) = Set.Ioi 0 by ext x; simp] at hmp
    exact hmp.mp hint_neg_comp
  have hint_all : Integrable f' := by
    rw [← integrableOn_univ]
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    have hcompl : (Set.Iio (0 : ℝ) ∪ Set.Ioi 0) =ᵐ[volume] (Set.univ : Set ℝ) := by
      filter_upwards [hne] with x hx
      exact ⟨fun _ ↦ trivial, fun _ ↦ lt_or_gt_of_ne hx⟩
    exact (hint_iio.union hint_pos).congr_set_ae hcompl.symm
  exact ⟨hint_all, integral_of_hasDerivAt_of_tendsto hderiv hint_all hbot htop⟩

/-! #### 3A. Exponential Distribution (`ProbabilityTheory.exponentialPDFReal 1`, `ν = 1`) -/

/-- Large-`t` exact scaling `t * C(t) → 1` (`ν = 1`) for the exponential distribution
`ProbabilityTheory.exponentialPDFReal 1` (line 187). -/
theorem tendsto_mul_randomRecordCov_exponentialPDFReal :
    Tendsto (fun t : ℝ ↦ t * randomRecordCov (ProbabilityTheory.exponentialPDFReal 1) t)
      atTop (nhds 1) := by
  have hf1 : ∀ z : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp (-Real.exp (-x)))
      (Real.exp (-z) * Real.exp (-Real.exp (-z))) z := fun z ↦ by
    have h := (Real.hasDerivAt_exp (-Real.exp (-z))).comp z
      ((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).neg
    exact h.congr_deriv (by ring)
  have hf1_bot : Tendsto (fun z : ℝ ↦ Real.exp (-Real.exp (-z))) atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))
  have hf1_top : Tendsto (fun z : ℝ ↦ Real.exp (-Real.exp (-z))) atTop (nhds 1) :=
    Real.tendsto_exp_nhds_zero_nhds_one.comp
      (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg)
  obtain ⟨hint1, hint1_val⟩ := integrable_and_integral_of_hasDerivAt_of_nonneg hf1
    (fun z ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hf1_bot hf1_top
  rw [sub_zero] at hint1_val
  have hf2 : ∀ z : ℝ, HasDerivAt (fun x : ℝ ↦ (Real.exp (-x) + 1) * Real.exp (-Real.exp (-x)))
      (Real.exp (-2 * z) * Real.exp (-Real.exp (-z))) z := fun z ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) + 1) (-Real.exp (-z)) z := by
      simpa using ((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).add_const 1
    refine (h1.mul (hf1 z)).congr_deriv ?_
    have hexp2 : Real.exp (-z) * Real.exp (-z) = Real.exp (-2 * z) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination Real.exp (-Real.exp (-z)) * hexp2
  have hf2_bot : Tendsto (fun z : ℝ ↦ (Real.exp (-z) + 1) * Real.exp (-Real.exp (-z)))
      atBot (nhds 0) := by
    have hlim : Tendsto (fun w : ℝ ↦ w * Real.exp (-w) + Real.exp (-w)) atTop (nhds 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    refine (hlim.comp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)).congr fun z ↦ ?_
    dsimp only [Function.comp_def]; ring
  have hf2_top : Tendsto (fun z : ℝ ↦ (Real.exp (-z) + 1) * Real.exp (-Real.exp (-z)))
      atTop (nhds 1) := by
    have h1 : Tendsto (fun z : ℝ ↦ Real.exp (-z) + 1) atTop (nhds 1) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).add_const 1
    simpa using h1.mul hf1_top
  obtain ⟨hint2, _⟩ := integrable_and_integral_of_hasDerivAt_of_nonneg hf2
    (fun z ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hf2_bot hf2_top
  let F : ℝ → ℝ → ℝ := fun t z ↦
    if -Real.log t < z then
      t * Real.exp (-Real.exp (-z)) * (einFunc t - einFunc (t - Real.exp (-z)))
    else 0
  let B : ℝ → ℝ := fun z ↦
    2 * (Real.exp (-z) * Real.exp (-Real.exp (-z)) + Real.exp (-2 * z) * Real.exp (-Real.exp (-z)))
  have hB_int : Integrable B := (hint1.add hint2).const_mul 2
  have heq : ∀ᶠ t : ℝ in atTop,
      t * randomRecordCov (ProbabilityTheory.exponentialPDFReal 1) t = ∫ z : ℝ, F t z := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    let g : ℝ → ℝ := Set.indicator (Set.Ioi 0) fun M ↦
      t * (Real.exp (-t * wetSurvival (ProbabilityTheory.exponentialPDFReal 1) M) *
        (einFunc t -
          einFunc ((1 - wetSurvival (ProbabilityTheory.exponentialPDFReal 1) M) * t)))
    have h1 : t * randomRecordCov (ProbabilityTheory.exponentialPDFReal 1) t = ∫ M : ℝ, g M := by
      rw [randomRecordCov_def, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
    rw [h1, (MeasureTheory.integral_add_right_eq_self g (Real.log t)).symm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [g, F]
    by_cases hz : -Real.log t < z
    · have hz' : 0 < z + Real.log t := by linarith
      rw [Set.indicator_of_mem hz', wetSurvival_exponentialPDFReal hz'.le]
      simp only [hz, ↓reduceIte]
      have hexp_shift : Real.exp (-(z + Real.log t)) = Real.exp (-z) / t := by
        rw [show -(z + Real.log t) = -z + -Real.log t by ring, Real.exp_add,
          Real.exp_neg (Real.log t), Real.exp_log ht, div_eq_mul_inv]
      rw [hexp_shift, show -t * (Real.exp (-z) / t) = -Real.exp (-z) by field_simp [ht.ne'],
        show (1 - Real.exp (-z) / t) * t = t - Real.exp (-z) by field_simp [ht.ne']]
      ring
    · have hz' : z + Real.log t ∉ Set.Ioi (0 : ℝ) := by
        simp only [Set.mem_Ioi, not_lt]; linarith
      rw [Set.indicator_of_notMem hz']; simp only [hz, ↓reduceIte]
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  rw [← hint1_val]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t _
    have hcont : Continuous fun z : ℝ ↦
        t * Real.exp (-Real.exp (-z)) * (einFunc t - einFunc (t - Real.exp (-z))) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (Real.continuous_exp.comp continuous_neg).neg)).mul
        (continuous_const.sub (continuous_einFunc.comp
          (continuous_const.sub (Real.continuous_exp.comp continuous_neg))))
    have hind : F t = Set.indicator (Set.Ioi (-Real.log t))
        (fun z ↦ t * Real.exp (-Real.exp (-z)) * (einFunc t - einFunc (t - Real.exp (-z)))) := by
      ext z; simp only [F, Set.indicator, Set.mem_Ioi]
    rw [hind]
    exact hcont.aestronglyMeasurable.indicator measurableSet_Ioi
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    refine Filter.Eventually.of_forall fun z ↦ ?_
    by_cases hz : -Real.log t < z
    · have hz' : 0 < z + Real.log t := by linarith
      have hw_pos : 0 < Real.exp (-z) := Real.exp_pos (-z)
      have hw_lt : Real.exp (-z) < t := by
        have h1 : Real.exp (-(z + Real.log t)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have h2 : Real.exp (-(z + Real.log t)) = Real.exp (-z) / t := by
          rw [show -(z + Real.log t) = -z + -Real.log t by ring, Real.exp_add,
            Real.exp_neg (Real.log t), Real.exp_log ht, div_eq_mul_inv]
        rw [h2, div_lt_one ht] at h1; exact h1
      have hnn : 0 ≤ F t z := by
        dsimp only [F]; simp only [hz, ↓reduceIte]
        exact mul_nonneg (mul_nonneg ht.le (Real.exp_pos _).le)
          (einFunc_sub_einFunc_nonneg (by linarith) (by linarith))
      rw [Real.norm_of_nonneg hnn]
      dsimp only [F, B]; simp only [hz, ↓reduceIte]
      by_cases hhalf : Real.exp (-z) ≤ t / 2
      · have hdiff : einFunc t - einFunc (t - Real.exp (-z)) ≤ 2 / t * Real.exp (-z) := by
          have h1 := einFunc_sub_einFunc_le_div (by linarith : 0 < t - Real.exp (-z))
            (by linarith : t - Real.exp (-z) ≤ t)
          have h2 : (t - (t - Real.exp (-z))) / (t - Real.exp (-z)) ≤ Real.exp (-z) / (t / 2) := by
            rw [show t - (t - Real.exp (-z)) = Real.exp (-z) by ring]
            exact div_le_div_of_nonneg_left hw_pos.le (by linarith) (by linarith)
          exact h1.trans (h2.trans_eq (by ring))
        calc
          t * Real.exp (-Real.exp (-z)) * (einFunc t - einFunc (t - Real.exp (-z)))
            ≤ t * Real.exp (-Real.exp (-z)) * (2 / t * Real.exp (-z)) := by gcongr
          _ = 2 * (Real.exp (-z) * Real.exp (-Real.exp (-z))) := by field_simp [ht.ne']
          _ ≤ 2 * (Real.exp (-z) * Real.exp (-Real.exp (-z)) +
                Real.exp (-2 * z) * Real.exp (-Real.exp (-z))) := by
              linarith [mul_nonneg (Real.exp_pos (-2 * z)).le (Real.exp_pos (-Real.exp (-z))).le]
      · push Not at hhalf
        have hdiff := einFunc_sub_einFunc_le_sub (by linarith : 0 ≤ t - Real.exp (-z))
          (by linarith : t - Real.exp (-z) ≤ t)
        have hdiff' : einFunc t - einFunc (t - Real.exp (-z)) ≤ Real.exp (-z) := by linarith
        have hexp2 : Real.exp (-z) * Real.exp (-z) = Real.exp (-2 * z) := by
          rw [← Real.exp_add]; congr 1; ring
        have hle : t * Real.exp (-Real.exp (-z)) ≤
            2 * Real.exp (-z) * Real.exp (-Real.exp (-z)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        calc
          t * Real.exp (-Real.exp (-z)) * (einFunc t - einFunc (t - Real.exp (-z)))
            ≤ (2 * Real.exp (-z) * Real.exp (-Real.exp (-z))) * Real.exp (-z) :=
              mul_le_mul hle hdiff' (einFunc_sub_einFunc_nonneg (by linarith) (by linarith))
                (by positivity)
          _ = 2 * (Real.exp (-2 * z) * Real.exp (-Real.exp (-z))) := by rw [← hexp2]; ring
          _ ≤ 2 * (Real.exp (-z) * Real.exp (-Real.exp (-z)) +
                Real.exp (-2 * z) * Real.exp (-Real.exp (-z))) := by
              linarith [mul_nonneg (Real.exp_pos (-z)).le (Real.exp_pos (-Real.exp (-z))).le]
    · dsimp only [F, B]; simp only [hz, ↓reduceIte, norm_zero]; positivity
  · refine Filter.Eventually.of_forall fun z ↦ ?_
    have hev_z : ∀ᶠ t : ℝ in atTop, -Real.log t < z := by
      filter_upwards [Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop (-z))]
        with t ht
      linarith
    have hdiff := tendsto_mul_einFunc_sub_atTop (w := fun _ : ℝ ↦ Real.exp (-z))
      tendsto_const_nhds (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    have hlim : Tendsto
        (fun t : ℝ ↦ t * Real.exp (-Real.exp (-z)) * (einFunc t - einFunc (t - Real.exp (-z))))
        atTop (nhds (Real.exp (-z) * Real.exp (-Real.exp (-z)))) := by
      refine ((hdiff.const_mul (Real.exp (-Real.exp (-z)))).congr fun t ↦ by ring).trans_eq ?_
      ring
    refine hlim.congr' ?_
    filter_upwards [hev_z] with t hz
    dsimp only [F]; simp only [hz, ↓reduceIte]

/-- Logarithmic power-law decay exponent `log C(t) / log t → -1` (`ν = 1`) for the exponential
distribution `ProbabilityTheory.exponentialPDFReal 1` (line 187). -/
theorem tendsto_log_randomRecordCov_exponentialPDFReal_div_log :
    Tendsto
      (fun t : ℝ ↦ Real.log (randomRecordCov (ProbabilityTheory.exponentialPDFReal 1) t) /
        Real.log t)
      atTop (nhds (-1)) := by
  have hlim := tendsto_mul_randomRecordCov_exponentialPDFReal
  have hlo : ∀ᶠ t : ℝ in atTop,
      (1 / 2 : ℝ) * (Real.log t) ^ (0 : ℝ) / t ^ (1 : ℝ) ≤
        randomRecordCov (ProbabilityTheory.exponentialPDFReal 1) t := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
      hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with t (ht : 0 < t) hgt
    rw [Real.rpow_zero, Real.rpow_one, mul_one, div_le_iff₀ ht]
    linarith
  have hhi : ∀ᶠ t : ℝ in atTop,
      randomRecordCov (ProbabilityTheory.exponentialPDFReal 1) t ≤
        (2 : ℝ) * (Real.log t) ^ (0 : ℝ) / t ^ (1 : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
      hlim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with t (ht : 0 < t) hlt
    rw [Real.rpow_zero, Real.rpow_one, mul_one, le_div_iff₀ ht]
    linarith
  exact tendsto_log_div_log_of_rpow_sandwich (p₁ := 0) (p₂ := 0) (by norm_num) (by norm_num)
    hlo hhi

/-! #### 3B. Stretched-Exponential / Weibull Distribution (`weibullPDFReal γ 1`, `ν = 1`) -/

/-- Logarithmic power-law decay exponent `log C(t) / log t → -1` (`ν = 1`) for
stretched-exponential / Weibull distributions `TauCeti.Probability.weibullPDFReal γ 1`
(`γ > 0`, line 187). -/
theorem tendsto_log_randomRecordCov_weibullPDFReal_div_log {γ : ℝ} (hγ : 0 < γ) :
    Tendsto
      (fun t : ℝ ↦ Real.log (randomRecordCov (TauCeti.Probability.weibullPDFReal γ 1) t) /
        Real.log t)
      atTop (nhds (-1)) :=
  tendsto_log_randomRecordCov_stretchedExp_div_log
    (Eventually.of_forall fun x ↦ TauCeti.Probability.weibullPDFReal_nonneg γ 1 x)
    (integrableOn_weibullPDFReal_Ioi γ) (integral_weibullPDFReal_Ioi_eq_one hγ)
    hγ zero_lt_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦
      (TauCeti.Probability.weibullPDFReal_pos_iff hγ zero_lt_one).mpr hx)
    (tendsto_neg_log_weibullPDFReal_div_rpow hγ)

/-! #### 3C. Generalized Pareto / Lomax Distribution (`ν = 1 - 1 / μ`) -/

/-- Large-`t` exact asymptotic scaling `t^{1 - 1 / μ} C(t) → (1 / μ) Γ(1 - 1 / μ)`
(`ν = 1 - 1 / μ`) for generalized Pareto / Lomax distributions
`TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)` (`μ > 1`, line 187). -/
theorem tendsto_rpow_mul_randomRecordCov_generalizedParetoPDFReal {μ : ℝ} (hμ : 1 < μ) :
    Tendsto (fun t : ℝ ↦
        t ^ (1 - 1 / μ) *
          randomRecordCov (TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)) t)
      atTop (nhds ((1 / μ) * Real.Gamma (1 - 1 / μ))) := by
  have hμ0 : 0 < μ := lt_trans zero_lt_one hμ
  have hlim := tendsto_rpow_mul_randomRecordCov_paretoTail
    (Eventually.of_forall fun x ↦
      TauCeti.Probability.generalizedParetoPDFReal_nonneg (1 / μ) (1 / μ) x)
    (integrableOn_generalizedParetoPDFReal_Ioi μ)
    (integral_generalizedParetoPDFReal_Ioi_eq_one hμ0) hμ hμ0
    (tendsto_generalizedParetoPDFReal_mul_rpow hμ0)
  rwa [div_self hμ0.ne', Real.one_rpow, one_mul] at hlim

/-- Large-`t` logarithmic power-law decay exponent `log C(t) / log t → -(1 - 1 / μ)`
(`ν = 1 - 1 / μ`) for generalized Pareto / Lomax distributions
`TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)` (`μ > 1`, line 187). -/
theorem tendsto_log_randomRecordCov_generalizedParetoPDFReal_div_log {μ : ℝ} (hμ : 1 < μ) :
    Tendsto (fun t : ℝ ↦
        Real.log
          (randomRecordCov (TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)) t) /
          Real.log t)
      atTop (nhds (-(1 - 1 / μ))) :=
  have hμ0 : 0 < μ := lt_trans zero_lt_one hμ
  tendsto_log_randomRecordCov_paretoTail_div_log
    (Eventually.of_forall fun x ↦
      TauCeti.Probability.generalizedParetoPDFReal_nonneg (1 / μ) (1 / μ) x)
    (integrableOn_generalizedParetoPDFReal_Ioi μ)
    (integral_generalizedParetoPDFReal_Ioi_eq_one hμ0) hμ hμ0
    (tendsto_generalizedParetoPDFReal_mul_rpow hμ0)

end Papers.arxiv_2610_23217
