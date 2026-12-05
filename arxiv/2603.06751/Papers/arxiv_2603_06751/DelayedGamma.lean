module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruby E. Nixson, Helen M. Byrne, Joe M.
   Pitt-Francis, Philip K. Maini, "Parameter Identifiability Under Limited Experimental Data in
   Age-Structured Models of the Cell Cycle", arXiv:2603.06751 (v1),
   https://arxiv.org/abs/2603.06751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Affine
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Delayed-Gamma Phase Length Distributions, Hazard Rates, and Laplace Integrals

Formalizes the delayed (shifted) gamma distribution `T + X` (`X ~ Gamma(α, β)`), its hazard
rate `μ_i(a)` via the upper incomplete Gamma function, its moments and coefficient of variation,
and its survival and hazard Laplace integrals used in balanced exponential growth (BEG).

## Main declarations

* `delayedGammaMeasure`: pushforward of `ProbabilityTheory.gammaMeasure α β` by `(T + ·)`.
* `delayedGammaHazard`: shifted gamma hazard rate `μ(a)` in terms of `Real.upperIncompleteGamma`.
* `tendsto_delayedGammaHazard_atTop`: asymptotic convergence `μ(a) → β` as `a → ∞`.
* `integral_id_delayedGammaMeasure`, `variance_id_delayedGammaMeasure`: exact mean `α / β + T`
  and variance `α / β ^ 2`.
* `delayedGammaCV`, `delayedGammaRateOfCV`, `delayedGammaCV_eq_iff_rate`: coefficient of
  variation `√α / (α + T * β)` and inversion for `β` when `α < 1 / CV ^ 2`.
* `survivalFun_delayedGammaMeasure`, `hasDerivAt_survivalFun_delayedGammaMeasure_of_gt`,
  `hasDerivAt_survivalFun_delayedGammaMeasure_at_delay`: survival formula and hazard ODE.
* `mgf_delayedGammaMeasure_neg`, `integral_exp_neg_mul_survivalFun_delayedGammaMeasure`,
  `integral_hazard_mul_exp_neg_mul_survivalFun_delayedGammaMeasure`: Laplace transform and
  integral identities for BEG reduction.

## Source correspondence

* `article_text.tex` (`arXiv:2603.06751v1`):
  - Section 2, eqs. `\eqref{mu_general_def}`–`\eqref{upper_inc_gam}` and Section 2 prose on
    asymptotic constancy (`\label{mu_general_def}`).
  - Section 4, eqs. `\eqref{CV definition}`–`\eqref{CV gamma}`, `\eqref{mean_and_var}`, and
    Section 4.2, eq. `\eqref{beta_def}` (`\label{beta_def}`).

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2603_06751

/-! ### Delayed-gamma measure and hazard rate -/

/-- Delayed (shifted) gamma probability distribution `T + X` where `X ~ gammaMeasure α β`. -/
def delayedGammaMeasure (α β T : ℝ) : Measure ℝ :=
  (gammaMeasure α β).map fun x ↦ T + x

/-- Definitional unfolding of `delayedGammaMeasure`. -/
theorem delayedGammaMeasure_def (α β T : ℝ) :
    delayedGammaMeasure α β T = (gammaMeasure α β).map fun x ↦ T + x := by
  unfold delayedGammaMeasure; rfl

/-- For `0 < α` and `0 < β`, `delayedGammaMeasure α β T` is a probability measure. -/
theorem isProbabilityMeasure_delayedGammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (T : ℝ) : IsProbabilityMeasure (delayedGammaMeasure α β T) := by
  have := isProbabilityMeasure_gammaMeasure hα hβ
  have hmeas : Measurable (fun x : ℝ ↦ T + x) := measurable_const.add measurable_id
  rw [delayedGammaMeasure_def]
  exact ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- `delayedGammaMeasure α β T` is supported strictly above `T`. -/
theorem ae_gt_delayedGammaMeasure (α β T : ℝ) :
    ∀ᵐ x ∂delayedGammaMeasure α β T, T < x := by
  have hmeas : Measurable (fun x : ℝ ↦ T + x) := measurable_const.add measurable_id
  rw [delayedGammaMeasure_def, ae_map_iff hmeas.aemeasurable
    (measurableSet_Ioi : MeasurableSet {x : ℝ | T < x})]
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure α β] with x hx
  change T < T + x
  linarith

/-- The delayed-gamma hazard rate `μ(a)` defined for `a > T` as
`β ^ α * (a - T) ^ (α - 1) * exp (-β * (a - T)) / Γ(α, β * (a - T))`, and `0` for `a ≤ T`. -/
def delayedGammaHazard (α β T a : ℝ) : ℝ :=
  if T < a then
    β ^ α * (a - T) ^ (α - 1) * Real.exp (-β * (a - T)) /
      Real.upperIncompleteGamma α (β * (a - T))
  else 0

/-- Definitional unfolding of `delayedGammaHazard`. -/
theorem delayedGammaHazard_def (α β T a : ℝ) :
    delayedGammaHazard α β T a =
      if T < a then
        β ^ α * (a - T) ^ (α - 1) * Real.exp (-β * (a - T)) /
          Real.upperIncompleteGamma α (β * (a - T))
      else 0 := by
  unfold delayedGammaHazard; rfl

/-- On `(-∞, T]`, `delayedGammaHazard` vanishes. -/
@[simp, grind =]
theorem delayedGammaHazard_of_le {α β T a : ℝ} (ha : a ≤ T) :
    delayedGammaHazard α β T a = 0 := by
  rw [delayedGammaHazard_def]
  split_ifs with h
  · exact absurd h (not_lt.2 ha)
  · rfl

/-- For `T < a`, `delayedGammaHazard` evaluates to the incomplete-Gamma hazard ratio. -/
theorem delayedGammaHazard_of_gt {α β T a : ℝ} (ha : T < a) :
    delayedGammaHazard α β T a =
      β ^ α * (a - T) ^ (α - 1) * Real.exp (-β * (a - T)) /
        Real.upperIncompleteGamma α (β * (a - T)) := by
  rw [delayedGammaHazard_def]
  split_ifs
  rfl

/-- `delayedGammaHazard` is nonnegative whenever `0 < β`. -/
theorem delayedGammaHazard_nonneg (α : ℝ) {β : ℝ} (hβ : 0 < β) (T a : ℝ) :
    0 ≤ delayedGammaHazard α β T a := by
  rw [delayedGammaHazard_def]
  split_ifs with ha
  · have hsub : 0 < a - T := sub_pos.2 ha
    exact div_nonneg
      (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hβ α).le (Real.rpow_pos_of_pos hsub _).le)
        (Real.exp_pos _).le)
      (Real.upperIncompleteGamma_nonneg α _)
  · exact le_rfl

/-- `delayedGammaHazard` is strictly positive for `0 < β` and `T < a`. -/
theorem delayedGammaHazard_pos (α : ℝ) {β : ℝ} (hβ : 0 < β) {T a : ℝ} (ha : T < a) :
    0 < delayedGammaHazard α β T a := by
  rw [delayedGammaHazard_of_gt ha]
  have hsub : 0 < a - T := sub_pos.2 ha
  exact div_pos
    (mul_pos (mul_pos (Real.rpow_pos_of_pos hβ α) (Real.rpow_pos_of_pos hsub _))
      (Real.exp_pos _))
    (Real.upperIncompleteGamma_pos_of_pos_right (mul_pos hβ hsub))

/-- For `0 < β` and `T < a`, `delayedGammaHazard α β T a` equals
`β * ((β * (a - T)) ^ (α - 1) * exp (-(β * (a - T))) / Γ(α, β * (a - T)))`. -/
theorem delayedGammaHazard_eq_mul_scaled {α β T a : ℝ} (hβ : 0 < β) (ha : T < a) :
    delayedGammaHazard α β T a =
      β * ((β * (a - T)) ^ (α - 1) * Real.exp (-(β * (a - T))) /
        Real.upperIncompleteGamma α (β * (a - T))) := by
  rw [delayedGammaHazard_of_gt ha]
  have hsub : 0 < a - T := sub_pos.2 ha
  have hrpow : β * (β * (a - T)) ^ (α - 1) = β ^ α * (a - T) ^ (α - 1) := by
    rw [Real.mul_rpow hβ.le hsub.le, ← mul_assoc]
    congr 1
    conv_lhs => lhs; rw [← Real.rpow_one β]
    rw [← Real.rpow_add hβ, add_sub_cancel]
  rw [mul_div_assoc', ← mul_assoc, hrpow, neg_mul]

private lemma upperIncompleteGamma_sub_one_le {α x : ℝ} (hx : 0 < x) :
    Real.upperIncompleteGamma (α - 1) x ≤ x⁻¹ * Real.upperIncompleteGamma α x := by
  rw [Real.upperIncompleteGamma_eq_integral hx.le, Real.upperIncompleteGamma_eq_integral hx.le,
    ← integral_const_mul]
  refine setIntegral_mono_on (Real.integrableOn_rpow_mul_exp_neg_Ioi hx)
    ((Real.integrableOn_rpow_mul_exp_neg_Ioi hx).const_mul _) measurableSet_Ioi fun t ht ↦ ?_
  have htpos : 0 < t := hx.trans ht
  have hpow : t ^ (α - 1 - 1) = t⁻¹ * t ^ (α - 1) := by
    rw [sub_eq_add_neg (α - 1) 1, Real.rpow_add htpos, Real.rpow_neg_one, mul_comm]
  rw [hpow, mul_assoc]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hx ht.le)
    (mul_nonneg (Real.rpow_pos_of_pos htpos _).le (Real.exp_pos _).le)

private lemma tendsto_rpow_mul_exp_neg_div_upperIncompleteGamma_atTop (α : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ (α - 1) * Real.exp (-x) / Real.upperIncompleteGamma α x)
      atTop (𝓝 1) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero' (Eventually.of_forall fun x ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := |α - 1|)).div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hgam : 0 < Real.upperIncompleteGamma α x :=
    Real.upperIncompleteGamma_pos_of_pos_right hxpos
  have hrec := Real.upperIncompleteGamma_add_one_of_pos_right (α - 1) hxpos
  rw [sub_add_cancel] at hrec
  have hsub : x ^ (α - 1) * Real.exp (-x) / Real.upperIncompleteGamma α x - 1 =
      -((α - 1) * Real.upperIncompleteGamma (α - 1) x) / Real.upperIncompleteGamma α x := by
    field_simp [hgam.ne']
    linarith
  rw [hsub, Real.norm_eq_abs, abs_div, abs_neg, abs_mul,
    abs_of_pos hgam, abs_of_nonneg (Real.upperIncompleteGamma_nonneg (α - 1) x)]
  change _ ≤ |α - 1| / x
  rw [div_le_div_iff₀ hgam hxpos]
  calc
    |α - 1| * Real.upperIncompleteGamma (α - 1) x * x
      ≤ |α - 1| * (x⁻¹ * Real.upperIncompleteGamma α x) * x := by
        gcongr
        exact upperIncompleteGamma_sub_one_le hxpos
    _ = |α - 1| * Real.upperIncompleteGamma α x := by
        field_simp [hxpos.ne']

/-- The delayed-gamma hazard rate `μ(a)` asymptotes to the rate parameter `β` as `a → ∞`. -/
theorem tendsto_delayedGammaHazard_atTop (α : ℝ) {β : ℝ} (hβ : 0 < β) (T : ℝ) :
    Tendsto (delayedGammaHazard α β T) atTop (𝓝 β) := by
  have hsub_lim : Tendsto (fun a : ℝ ↦ a - T) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-T) tendsto_id
  have harg : Tendsto (fun a : ℝ ↦ β * (a - T)) atTop atTop :=
    Tendsto.const_mul_atTop hβ hsub_lim
  have hlim : Tendsto (fun a : ℝ ↦
      β * ((β * (a - T)) ^ (α - 1) * Real.exp (-(β * (a - T))) /
        Real.upperIncompleteGamma α (β * (a - T)))) atTop (𝓝 (β * 1)) :=
    (tendsto_const_nhds (x := β)).mul
      ((tendsto_rpow_mul_exp_neg_div_upperIncompleteGamma_atTop α).comp harg)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop T] with a ha
  exact (delayedGammaHazard_eq_mul_scaled hβ ha).symm

/-! ### Mean, variance, coefficient of variation, and rate inversion -/

/-- Mean of the delayed gamma distribution: `E[T + X] = α / β + T`. -/
theorem integral_id_delayedGammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (T : ℝ) :
    ∫ x, x ∂delayedGammaMeasure α β T = α / β + T := by
  have := isProbabilityMeasure_gammaMeasure hα hβ
  have hint : Integrable id (gammaMeasure α β) :=
    (TauCeti.Probability.memLp_id_gammaMeasure hα hβ).integrable one_le_two
  have haff := TauCeti.Probability.integral_id_map_affine (a := T) (b := 1) hint
  simp only [one_mul, TauCeti.Probability.integral_id_gammaMeasure hα hβ] at haff
  rw [delayedGammaMeasure_def, haff]
  ring

/-- Variance of the delayed gamma distribution: `Var(T + X) = α / β ^ 2`. -/
theorem variance_id_delayedGammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (T : ℝ) :
    Var[id; delayedGammaMeasure α β T] = α / β ^ 2 := by
  have := isProbabilityMeasure_gammaMeasure hα hβ
  have haff := TauCeti.Probability.variance_id_map_affine (μ := gammaMeasure α β) (a := T) (b := 1)
  simp only [one_mul, one_pow, TauCeti.Probability.variance_id_gammaMeasure hα hβ] at haff
  rw [delayedGammaMeasure_def, haff]

/-- Coefficient of variation of a delayed gamma distribution: `√α / (α + T * β)`. -/
def delayedGammaCV (α β T : ℝ) : ℝ :=
  Real.sqrt α / (α + T * β)

/-- Definitional unfolding of `delayedGammaCV`. -/
theorem delayedGammaCV_def (α β T : ℝ) :
    delayedGammaCV α β T = Real.sqrt α / (α + T * β) := by
  unfold delayedGammaCV; rfl

/-- `delayedGammaCV` equals the standard deviation divided by the mean (`σ / μ`), and the mean is
strictly positive, for `0 < α`, `0 < β`, and `0 ≤ T`. -/
theorem delayedGammaCV_eq_stdDev_div_mean {α β T : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 ≤ T) :
    0 < (∫ x, x ∂delayedGammaMeasure α β T) ∧
      Real.sqrt Var[id; delayedGammaMeasure α β T] / (∫ x, x ∂delayedGammaMeasure α β T) =
        delayedGammaCV α β T := by
  rw [variance_id_delayedGammaMeasure hα hβ T, integral_id_delayedGammaMeasure hα hβ T,
    delayedGammaCV_def, Real.sqrt_div hα.le, Real.sqrt_sq hβ.le]
  refine ⟨by positivity, ?_⟩
  have hsum : α / β + T = (α + T * β) / β := by field_simp [hβ.ne']
  rw [hsum, div_div_div_cancel_right₀ hβ.ne']

/-- Rate parameter `β` expressed in terms of `CV`, shape `α`, and minimum phase length `T`. -/
def delayedGammaRateOfCV (cv α T : ℝ) : ℝ :=
  Real.sqrt α * (1 - cv * Real.sqrt α) / (cv * T)

/-- Definitional unfolding of `delayedGammaRateOfCV`. -/
theorem delayedGammaRateOfCV_def (cv α T : ℝ) :
    delayedGammaRateOfCV cv α T = Real.sqrt α * (1 - cv * Real.sqrt α) / (cv * T) := by
  unfold delayedGammaRateOfCV; rfl

/-- Equivalence between `delayedGammaCV α β T = cv` and `β = delayedGammaRateOfCV cv α T`
for positive `α, β, T, cv`. -/
theorem delayedGammaCV_eq_iff_rate {α β T cv : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T)
    (hcv : 0 < cv) :
    delayedGammaCV α β T = cv ↔ β = delayedGammaRateOfCV cv α T := by
  have hden : α + T * β ≠ 0 := by positivity
  have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
  rw [delayedGammaCV_def, delayedGammaRateOfCV_def, div_eq_iff hden,
    eq_div_iff (mul_pos hcv hT).ne']
  constructor <;> intro h
  · nlinarith [hsq]
  · nlinarith [hsq]

/-- Positivity condition for the CV-determined rate:
`0 < delayedGammaRateOfCV cv α T ↔ α < 1 / cv ^ 2`. -/
theorem delayedGammaRateOfCV_pos_iff {cv α T : ℝ} (hcv : 0 < cv) (hα : 0 < α) (hT : 0 < T) :
    0 < delayedGammaRateOfCV cv α T ↔ α < 1 / cv ^ 2 := by
  rw [delayedGammaRateOfCV_def, div_pos_iff_of_pos_right (mul_pos hcv hT),
    mul_pos_iff_of_pos_left (Real.sqrt_pos.2 hα), sub_pos]
  have h1 : cv * Real.sqrt α < 1 ↔ Real.sqrt α < 1 / cv := by
    rw [lt_div_iff₀ hcv, mul_comm]
  rw [h1, Real.sqrt_lt' (one_div_pos.2 hcv), one_div_pow]

/-! ### Survival function, hazard ODE, and Laplace integrals -/

/-- Exact survival function of `delayedGammaMeasure α β T` via `Real.regularizedUpperGamma`. -/
theorem survivalFun_delayedGammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (T a : ℝ) :
    survivalFun (delayedGammaMeasure α β T) a =
      Real.regularizedUpperGamma α (β * (a - T)) := by
  have := isProbabilityMeasure_gammaMeasure hα hβ
  have hfun : (fun x : ℝ ↦ T + x) = fun x ↦ T + 1 * x := by ext x; ring
  rw [survivalFun_def, delayedGammaMeasure_def, hfun,
    TauCeti.Probability.cdf_map_affine_of_pos (μ := gammaMeasure α β) (a := T) zero_lt_one a,
    div_one, TauCeti.Probability.cdf_gammaMeasure_eq hα hβ (a - T),
    Real.regularizedUpperGamma_eq_one_sub hα]

/-- On `(-∞, T]`, the survival function of `delayedGammaMeasure α β T` is `1`. -/
theorem survivalFun_delayedGammaMeasure_of_le {α β T a : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : a ≤ T) :
    survivalFun (delayedGammaMeasure α β T) a = 1 := by
  rw [survivalFun_delayedGammaMeasure hα hβ T a]
  exact Real.regularizedUpperGamma_of_nonpos_right hα
    (mul_nonpos_of_nonneg_of_nonpos hβ.le (sub_nonpos.2 ha))

/-- Strict positivity of `survivalFun (delayedGammaMeasure α β T)` everywhere on `ℝ`. -/
theorem survivalFun_delayedGammaMeasure_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (T a : ℝ) :
    0 < survivalFun (delayedGammaMeasure α β T) a := by
  rw [survivalFun_delayedGammaMeasure hα hβ T a]
  exact Real.regularizedUpperGamma_pos hα _

/-- Continuity of `survivalFun (delayedGammaMeasure α β T)` on `ℝ`. -/
theorem continuous_survivalFun_delayedGammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (T : ℝ) : Continuous (survivalFun (delayedGammaMeasure α β T)) := by
  rw [show survivalFun (delayedGammaMeasure α β T) =
      fun a ↦ Real.regularizedUpperGamma α (β * (a - T)) from
    funext (survivalFun_delayedGammaMeasure hα hβ T)]
  exact (Real.continuous_regularizedUpperGamma α).comp
    (continuous_const.mul (continuous_id.sub continuous_const))

/-- Derivative of the delayed-gamma survival function for `a < T` is `0`. -/
theorem hasDerivAt_survivalFun_delayedGammaMeasure_of_lt {α β T a : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : a < T) :
    HasDerivAt (survivalFun (delayedGammaMeasure α β T)) 0 a := by
  refine (hasDerivAt_const a (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds ha] with y hy
  exact survivalFun_delayedGammaMeasure_of_le hα hβ hy.le

/-- Hazard ODE for the delayed-gamma survival function on `(T, ∞)`:
`d/da S(a) = -μ(a) * S(a)`. -/
theorem hasDerivAt_survivalFun_delayedGammaMeasure_of_gt {α β T a : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : T < a) :
    HasDerivAt (survivalFun (delayedGammaMeasure α β T))
      (-(delayedGammaHazard α β T a * survivalFun (delayedGammaMeasure α β T) a)) a := by
  have hsub : 0 < a - T := sub_pos.2 ha
  have harg : HasDerivAt (fun y : ℝ ↦ β * (y - T)) β a := by
    simpa only [mul_one] using ((hasDerivAt_id' a).sub_const T).const_mul β
  have hcomp : HasDerivAt (fun y : ℝ ↦ Real.regularizedUpperGamma α (β * (y - T)))
      (-((β * (a - T)) ^ (α - 1) * Real.exp (-(β * (a - T))) / Real.Gamma α) * β) a :=
    (Real.hasDerivAt_regularizedUpperGamma hα (mul_pos hβ hsub)).comp a harg
  have hcomp' : HasDerivAt (survivalFun (delayedGammaMeasure α β T))
      (-((β * (a - T)) ^ (α - 1) * Real.exp (-(β * (a - T))) / Real.Gamma α) * β) a := by
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards with y
    exact survivalFun_delayedGammaMeasure hα hβ T y
  convert hcomp' using 1
  rw [survivalFun_delayedGammaMeasure hα hβ T a, Real.regularizedUpperGamma_of_pos_left hα,
    delayedGammaHazard_eq_mul_scaled hβ ha]
  have hgam : Real.upperIncompleteGamma α (β * (a - T)) ≠ 0 :=
    (Real.upperIncompleteGamma_pos_of_pos_right (mul_pos hβ hsub)).ne'
  field_simp [hgam, (Real.Gamma_pos_of_pos hα).ne']

/-- When `1 < α`, `survivalFun (delayedGammaMeasure α β T)` is differentiable at `a = T` with
derivative `0`. -/
theorem hasDerivAt_survivalFun_delayedGammaMeasure_at_delay {α β T : ℝ} (hα : 1 < α)
    (hβ : 0 < β) :
    HasDerivAt (survivalFun (delayedGammaMeasure α β T)) 0 T := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.2 hα
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hbound : Tendsto (fun t : ℝ ↦ (β ^ α / Real.Gamma α) * |t| ^ (α - 1)) (𝓝[≠] 0) (𝓝 0) := by
    have ht0 : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : ContinuousWithinAt abs ({0}ᶜ) (0 : ℝ) := continuous_abs.continuousWithinAt
      simpa only [abs_zero] using h0.tendsto
    have hpow : Tendsto (fun t : ℝ ↦ |t| ^ (α - 1)) (𝓝[≠] 0) (𝓝 ((0 : ℝ) ^ (α - 1))) :=
      (Real.continuousAt_rpow_const (0 : ℝ) (α - 1) (Or.inr hα1.le)).tendsto.comp ht0
    rw [Real.zero_rpow hα1.ne'] at hpow
    simpa only [mul_zero] using (tendsto_const_nhds (x := β ^ α / Real.Gamma α)).mul hpow
  refine squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg _) ?_ hbound
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [sub_zero, Real.norm_eq_abs, smul_eq_mul, inv_mul_eq_div,
    survivalFun_delayedGammaMeasure_of_le hα0 hβ le_rfl]
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hle : T + t ≤ T := by linarith
    rw [survivalFun_delayedGammaMeasure_of_le hα0 hβ hle, sub_self, zero_div, abs_zero]
    positivity
  · rw [survivalFun_delayedGammaMeasure hα0 hβ T (T + t), add_sub_cancel_left,
      Real.regularizedUpperGamma_eq_one_sub hα0, sub_sub_cancel_left, abs_div, abs_neg,
      TauCeti.regularizedGamma_eq_div, abs_div, abs_of_pos hG, abs_of_pos hpos]
    have hle_int : |TauCeti.lowerIncompleteGamma α (β * t)| ≤
        (β * t) * (β * t) ^ (α - 1) := by
      rw [TauCeti.lowerIncompleteGamma_eq_integral (mul_pos hβ hpos).le]
      have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..(β * t), u ^ (α - 1) * Real.exp (-u) :=
        intervalIntegral.integral_nonneg (mul_pos hβ hpos).le fun u hu ↦
          mul_nonneg (Real.rpow_nonneg hu.1 _) (Real.exp_pos _).le
      rw [abs_of_nonneg hnonneg]
      have hmono := intervalIntegral.integral_mono_on (mul_pos hβ hpos).le
        (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < α - 1) 0 (β * t))
        intervalIntegrable_const fun u hu ↦
          calc u ^ (α - 1) * Real.exp (-u)
            ≤ u ^ (α - 1) * 1 :=
              mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (neg_nonpos.2 hu.1))
                (Real.rpow_nonneg hu.1 _)
          _ = u ^ (α - 1) := mul_one _
          _ ≤ (β * t) ^ (α - 1) :=
              Real.rpow_le_rpow hu.1 hu.2 hα1.le
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hmono
    calc
      |TauCeti.lowerIncompleteGamma α (β * t)| / Real.Gamma α / t
        ≤ ((β * t) * (β * t) ^ (α - 1)) / Real.Gamma α / t := by gcongr
      _ = (β ^ α / Real.Gamma α) * t ^ (α - 1) := by
            rw [Real.mul_rpow hβ.le hpos.le]
            have hpow : β * β ^ (α - 1) = β ^ α := by
              conv_lhs => lhs; rw [← Real.rpow_one β]
              rw [← Real.rpow_add hβ, add_sub_cancel]
            field_simp [ht]
            exact hpow

/-- Moment-generating function of the delayed gamma distribution at `-L` (`-β < L`):
`E[exp (-L * (T + X))] = exp (-L * T) * (β / (β + L)) ^ α`. -/
theorem mgf_delayedGammaMeasure_neg {α β T L : ℝ} (hα : 0 < α) (hβ : 0 < β) (hL : -β < L) :
    mgf id (delayedGammaMeasure α β T) (-L) =
      Real.exp (-L * T) * (β / (β + L)) ^ α := by
  have := isProbabilityMeasure_gammaMeasure hα hβ
  have hneg : -L < β := by linarith
  have hfun : (fun x : ℝ ↦ T + x) = fun x ↦ T + 1 * x := by ext x; ring
  have haff : mgf id (delayedGammaMeasure α β T) (-L) =
      Real.exp (T * (-L)) * mgf id (gammaMeasure α β) (1 * (-L)) := by
    rw [delayedGammaMeasure_def, hfun]
    exact TauCeti.Probability.mgf_id_map_affine (μ := gammaMeasure α β) (a := T) (b := 1) (-L)
  rw [haff, one_mul, TauCeti.Probability.mgf_id_gammaMeasure hα hβ hneg, mul_comm T (-L)]
  congr 1
  have hpos : 0 < β + L := by linarith
  have hrew : 1 - -L / β = (β / (β + L))⁻¹ := by
    field_simp [hβ.ne', hpos.ne']
    ring
  rw [hrew, ← Real.rpow_neg_one (β / (β + L)), ← Real.rpow_mul (div_pos hβ hpos).le,
    neg_one_mul, neg_neg]

private lemma integrable_exp_neg_mul_delayedGammaMeasure {α β T L : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hL : -β < L) :
    Integrable (fun x : ℝ ↦ Real.exp (-L * x)) (delayedGammaMeasure α β T) := by
  have hneg : -L < β := by linarith
  have hbase := TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hα hβ hneg
  rw [delayedGammaMeasure_def]
  refine (integrable_map_measure ?_ (measurable_const.add measurable_id).aemeasurable).2 ?_
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · have heq : (fun x : ℝ ↦ Real.exp (-L * (T + x))) =
        fun x ↦ Real.exp (-L * T) * Real.exp (-L * x) := by
      ext x; rw [mul_add, Real.exp_add]
    change Integrable (fun x ↦ Real.exp (-L * (T + x))) (gammaMeasure α β)
    rw [heq]
    exact hbase.const_mul (Real.exp (-L * T))

/-- Laplace integral of the delayed-gamma survival function over `(0, ∞)`:
for `0 < α`, `0 < β`, `0 ≤ T`, and `0 < L`,
`∫ a in Ioi 0, exp (-L * a) * S(a) da = (1 - exp (-L * T) * (β / (β + L)) ^ α) / L`. -/
theorem integral_exp_neg_mul_survivalFun_delayedGammaMeasure {α β T L : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hT : 0 ≤ T) (hL : 0 < L) :
    IntegrableOn (fun a ↦ Real.exp (-L * a) * survivalFun (delayedGammaMeasure α β T) a)
        (Ioi 0) ∧
      ∫ a in Ioi 0, Real.exp (-L * a) * survivalFun (delayedGammaMeasure α β T) a =
        (1 - Real.exp (-L * T) * (β / (β + L)) ^ α) / L := by
  let μ := delayedGammaMeasure α β T
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_delayedGammaMeasure hα hβ T
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have hdom_ν : Integrable (fun a : ℝ ↦ Real.exp (-L * a)) ν :=
    exp_neg_integrableOn_Ioi (0 : ℝ) hL
  have hmeas_int : IntegrableOn (fun a ↦ Real.exp (-L * a) * survivalFun μ a) (Ioi 0) := by
    refine hdom_ν.mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_survivalFun_delayedGammaMeasure hα hβ T)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (survivalFun_nonneg μ a))]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (survivalFun_le_one μ a)
  refine ⟨hmeas_int, ?_⟩
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.1 < p.2 then Real.exp (-L * p.1) else 0
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((measurable_fst.const_mul (-L)).exp) measurable_const
  have hinner_a : ∀ a : ℝ, ∫ x, F (a, x) ∂μ = Real.exp (-L * a) * survivalFun μ a := fun a ↦ by
    have heq : (fun x ↦ F (a, x)) = (Ioi a).indicator (fun _ ↦ Real.exp (-L * a)) := by
      ext x
      simp only [F, indicator_apply, mem_Ioi]
    rw [heq, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
      survivalFun_eq_measureReal_Ioi, mul_comm]
  have hF_prod : Integrable F (ν.prod μ) := by
    refine (integrable_prod_iff hF_meas.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine Eventually.of_forall fun a ↦ ?_
      refine (integrable_const (Real.exp (-L * a))).mono'
        ((hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [F]
      split_ifs <;> simp [(Real.exp_pos _).le]
    · have hnorm_eq : (fun a : ℝ ↦ ∫ x, ‖F (a, x)‖ ∂μ) =
          fun a ↦ Real.exp (-L * a) * survivalFun μ a := by
        ext a
        have hnn : (fun x ↦ ‖F (a, x)‖) = fun x ↦ F (a, x) := by
          ext x
          dsimp only [F]
          split_ifs <;> simp
        rw [hnn, hinner_a a]
      rw [hnorm_eq]
      exact hmeas_int
  have hinner_x : ∀ x : ℝ, 0 < x → ∫ a, F (a, x) ∂ν = (1 - Real.exp (-L * x)) / L :=
    fun x hx ↦ by
      have hae : (fun a ↦ F (a, x)) =ᵐ[ν] (Iic x).indicator (fun a ↦ Real.exp (-L * a)) := by
        have hne : ({x} : Set ℝ)ᶜ ∈ ae ν := by
          rw [mem_ae_iff, compl_compl]
          exact measure_mono_null (fun _ hz ↦ hz) (measure_singleton x)
        filter_upwards [hne] with a ha
        have hax : a ≠ x := ha
        simp only [F, indicator_apply, mem_Iic]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd h1.le h2
        · exact absurd (lt_of_le_of_ne h2 hax) h1
        · rfl
      rw [integral_congr_ae hae, integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
        ← intervalIntegral.integral_of_le hx.le]
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
          HasDerivAt (fun s : ℝ ↦ -Real.exp (-L * s) / L) (Real.exp (-L * t)) t := fun t _ ↦ by
        have hd := (((hasDerivAt_id' t).const_mul (-L)).exp).neg.div_const L
        convert hd using 1
        field_simp [hL.ne']
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x)
      rw [hftc]
      field_simp [hL.ne']
      simp only [mul_zero, neg_zero, Real.exp_zero]
      ring
  have hswap := integral_integral_swap (f := fun a x ↦ F (a, x)) hF_prod
  simp_rw [hinner_a] at hswap
  change ∫ a, Real.exp (-L * a) * survivalFun μ a ∂ν = _
  rw [hswap]
  have hae_pos : ∀ᵐ x ∂μ, 0 < x := by
    filter_upwards [ae_gt_delayedGammaMeasure α β T] with x hx
    linarith
  have hm_congr : ∫ x, (∫ a, F (a, x) ∂ν) ∂μ = ∫ x, (1 - Real.exp (-L * x)) / L ∂μ :=
    integral_congr_ae (hae_pos.mono fun x hx ↦ hinner_x x hx)
  rw [hm_congr, integral_div, integral_sub (integrable_const (1 : ℝ))
    (integrable_exp_neg_mul_delayedGammaMeasure hα hβ (by linarith : -β < L)),
    integral_const, smul_eq_mul, mul_one]
  have h1 : μ.real univ = 1 := by simp [measureReal_def]
  have hmgf : ∫ x, Real.exp (-L * x) ∂μ = mgf id μ (-L) := rfl
  change (μ.real univ - ∫ x, Real.exp (-L * x) ∂μ) / L = _
  rw [h1, hmgf, mgf_delayedGammaMeasure_neg hα hβ (by linarith : -β < L)]

/-- Hazard-weighted Laplace integral over `(0, ∞)`: for `0 < α`, `0 < β`, `0 ≤ T`, and `0 < L`,
`∫ a in Ioi 0, μ(a) * (exp (-L * a) * S(a)) da = exp (-L * T) * (β / (β + L)) ^ α`. -/
theorem integral_hazard_mul_exp_neg_mul_survivalFun_delayedGammaMeasure {α β T L : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hT : 0 ≤ T) (hL : 0 < L) :
    IntegrableOn (fun a ↦ delayedGammaHazard α β T a *
        (Real.exp (-L * a) * survivalFun (delayedGammaMeasure α β T) a)) (Ioi 0) ∧
      ∫ a in Ioi 0, delayedGammaHazard α β T a *
          (Real.exp (-L * a) * survivalFun (delayedGammaMeasure α β T) a) =
        Real.exp (-L * T) * (β / (β + L)) ^ α := by
  have hint_exp : Integrable (fun u : ℝ ↦ Real.exp (-L * u) * gammaPDFReal α β u) volume := by
    have hneg : -L < β := by linarith
    have h1 := TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hα hβ hneg
    rw [TauCeti.Probability.integrable_gammaMeasure_iff hα hβ] at h1
    refine h1.congr (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
  have hint_shift : Integrable (fun a : ℝ ↦ Real.exp (-L * a) * gammaPDFReal α β (a - T))
      volume := by
    have hcomp : Integrable (fun a : ℝ ↦ Real.exp (-L * (T + (a - T))) * gammaPDFReal α β (a - T))
        volume := by
      have h2 := (hint_exp.const_mul (Real.exp (-L * T))).comp_sub_right T
      refine h2.congr (Eventually.of_forall fun a ↦ ?_)
      dsimp only [Function.comp_def]
      rw [mul_add, Real.exp_add, mul_assoc]
    refine hcomp.congr (Eventually.of_forall fun a ↦ ?_)
    dsimp only
    rw [add_sub_cancel]
  have hae_eq :
      (fun a : ℝ ↦ delayedGammaHazard α β T a *
        (Real.exp (-L * a) * survivalFun (delayedGammaMeasure α β T) a)) =ᵐ[volume.restrict (Ioi 0)]
      (fun a : ℝ ↦ Real.exp (-L * a) * gammaPDFReal α β (a - T)) := by
    have hne : ({T} : Set ℝ)ᶜ ∈ ae (volume.restrict (Ioi 0)) := by
      rw [mem_ae_iff, compl_compl]
      exact measure_mono_null (fun _ hz ↦ hz) (measure_singleton T)
    filter_upwards [hne] with a ha
    have hat : a ≠ T := ha
    rcases lt_or_gt_of_ne hat with hlt | hgt
    · rw [delayedGammaHazard_of_le hlt.le, zero_mul, gammaPDFReal]
      split_ifs with h
      · exact absurd (sub_nonneg.1 h) (not_le.2 hlt)
      · rw [mul_zero]
    · have hsub : 0 < a - T := sub_pos.2 hgt
      rw [delayedGammaHazard_of_gt hgt, survivalFun_delayedGammaMeasure hα hβ T a,
        Real.regularizedUpperGamma_of_pos_left hα, gammaPDFReal]
      split_ifs with h
      · have hgam : Real.upperIncompleteGamma α (β * (a - T)) ≠ 0 :=
          (Real.upperIncompleteGamma_pos_of_pos_right (mul_pos hβ hsub)).ne'
        rw [neg_mul]
        field_simp [hgam]
        rw [mul_comm (a - T) β, div_self hgam]
      · exact absurd hsub.le h
  have hint_on : IntegrableOn (fun a ↦ delayedGammaHazard α β T a *
      (Real.exp (-L * a) * survivalFun (delayedGammaMeasure α β T) a)) (Ioi 0) :=
    hint_shift.integrableOn.congr hae_eq.symm
  refine ⟨hint_on, ?_⟩
  rw [setIntegral_congr_ae measurableSet_Ioi ((ae_restrict_iff' measurableSet_Ioi).1 hae_eq)]
  have hzero_lt : ∫ a in Iio (0 : ℝ), Real.exp (-L * a) * gammaPDFReal α β (a - T) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun a (ha : a < 0) ↦ ?_
    have hneg : ¬ (0 ≤ a - T) := not_le.2 (by linarith)
    rw [gammaPDFReal]
    split_ifs
    exact mul_zero _
  have hsplit : ∫ a in Ioi (0 : ℝ), Real.exp (-L * a) * gammaPDFReal α β (a - T) =
      ∫ a : ℝ, Real.exp (-L * a) * gammaPDFReal α β (a - T) := by
    rw [← integral_Ici_eq_integral_Ioi, ← zero_add (∫ a in Ici (0 : ℝ), _)]
    conv_lhs => lhs; rw [← hzero_lt]
    rw [← setIntegral_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici
        hint_shift.integrableOn hint_shift.integrableOn,
      Iio_union_Ici, setIntegral_univ]
  rw [hsplit]
  have htrans : ∫ a : ℝ, Real.exp (-L * a) * gammaPDFReal α β (a - T) =
      ∫ u : ℝ, Real.exp (-L * (T + u)) * gammaPDFReal α β u := by
    rw [← integral_add_right_eq_self (fun u : ℝ ↦ Real.exp (-L * (T + u)) * gammaPDFReal α β u)
      (-T)]
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    dsimp only
    rw [← sub_eq_add_neg, add_sub_cancel]
  rw [htrans]
  have hfactor : (fun u : ℝ ↦ Real.exp (-L * (T + u)) * gammaPDFReal α β u) =
      fun u ↦ Real.exp (-L * T) * (gammaPDFReal α β u • Real.exp (-L * u)) := by
    ext u
    rw [mul_add, Real.exp_add, smul_eq_mul]
    ring
  rw [hfactor, integral_const_mul,
    ← TauCeti.Probability.integral_gammaMeasure_eq hα hβ (fun u : ℝ ↦ Real.exp (-L * u))]
  have hmgf : ∫ u : ℝ, Real.exp (-L * u) ∂gammaMeasure α β = mgf id (gammaMeasure α β) (-L) := rfl
  rw [hmgf, TauCeti.Probability.mgf_id_gammaMeasure hα hβ (by linarith : -L < β)]
  congr 1
  have hpos : 0 < β + L := by linarith
  have hrew : 1 - -L / β = (β / (β + L))⁻¹ := by
    field_simp [hβ.ne', hpos.ne']
    ring
  rw [hrew, ← Real.rpow_neg_one (β / (β + L)), ← Real.rpow_mul (div_pos hβ hpos).le,
    neg_one_mul, neg_neg]

end Papers.arxiv_2603_06751
