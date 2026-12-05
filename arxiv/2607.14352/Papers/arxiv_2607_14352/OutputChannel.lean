module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang,
"Capacity of Uniform Noise Channels Under Average Input Power Constraints",
arXiv:2607.14352 (v1), https://arxiv.org/abs/2607.14352.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_14352.Defs

import Mathlib.Probability.Independence.Integration

/-!
# Output Channel Properties for Additive Uniform Noise Channels

This module formalizes the output density, lattice periodization, and second-moment additivity
properties of the additive uniform noise channel $Y = X + Z_v$ with
$Z_v \sim \mathrm{Unif}([-v, v))$ for $v > 0$:

1. **Output density formula**: the convolution $f_Y = f_X \star f_{Z_v}$ equals
   $(2v)^{-1} \int_{(y - v, y + v]} f_X(x)\,dx$, which coincides with
   `channelOutputPDFOfCDF v F_X y = (2v)⁻¹ * (F_X(y + v) - F_X(y - v))`. More generally, for any
   real probability measure $\mu_X$ independent of $Z_v$, the output law
   $\mu_X * \mathrm{Unif}([-v, v))$ has Lebesgue density `channelOutputPDFOfCDF v (cdf μ_X)` given
   by $(2v)^{-1} \mu_X((y - v, y + v])$, and for every functional CDF `F` (`IsCdf F`),
   `channelOutputPDFOfCDF v F` is a Lebesgue probability density bounded above by $(2v)^{-1}$.
2. **Lattice periodization identity**: the symmetric partial sums
   $\sum_{k=-N}^N f_Y(s + 2kv)$ telescope to
   $(2v)^{-1}(F_X(s + 2(N + 1)v - v) - F_X(s - 2Nv - v))$, yielding the exact series identity
   $\sum_{k \in \mathbb{Z}} f_Y(s + 2kv) = (2v)^{-1}$ for both `channelOutputPDFOfCDF v F` and
   `densityConv f_X (uniformNoisePDF v)`.
3. **Second-moment additivity and converse**: `uniformNoisePDF v` has mean zero, so
   $\mathbb{E}[Y^2] = \mathbb{E}[X^2] + v^2 / 3$ holds both for density convolutions and for
   independent random variables $X, Z$ with $Z \sim \mathrm{Unif}([-v, v))$. Conversely, if the
   output convolution `densityConv f_X (uniformNoisePDF v)` has finite second moment, then the
   input density `f_X` also has finite second moment with
   $\mathbb{E}[X^2] = \mathbb{E}[Y^2] - v^2 / 3$.

## Main declarations

- `Papers.«arxiv-2607.14352».densityConv_uniformNoisePDF_eq_setIntegral_Ioc`,
  `Papers.«arxiv-2607.14352».densityConv_uniformNoisePDF_eq_channelOutputPDFOfCDF`,
  `Papers.«arxiv-2607.14352».cdf_withDensity_eq_setIntegral_Iic`,
  `Papers.«arxiv-2607.14352».densityConv_uniformNoisePDF_eq_channelOutputPDFOfCDF_cdf`,
  `Papers.«arxiv-2607.14352».channelOutputPDFOfCDF_nonneg`,
  `Papers.«arxiv-2607.14352».channelOutputPDFOfCDF_le_inv`,
  `Papers.«arxiv-2607.14352».channelOutputPDFOfCDF_cdf_eq_measureReal_Ioc`,
  `Papers.«arxiv-2607.14352».conv_uniformMeasure_eq_withDensity`,
  `Papers.«arxiv-2607.14352».hasLaw_add_uniformMeasure`,
  `Papers.«arxiv-2607.14352».hasPDF_add_uniformMeasure`,
  `Papers.«arxiv-2607.14352».isProbabilityDensity_channelOutputPDFOfCDF`.
- `Papers.«arxiv-2607.14352».sum_Icc_channelOutputPDFOfCDF`,
  `Papers.«arxiv-2607.14352».hasSum_channelOutputPDFOfCDF_periodize`,
  `Papers.«arxiv-2607.14352».summable_channelOutputPDFOfCDF_periodize`,
  `Papers.«arxiv-2607.14352».latticePeriodize_channelOutputPDFOfCDF`,
  `Papers.«arxiv-2607.14352».hasSum_densityConv_uniformNoisePDF_periodize`,
  `Papers.«arxiv-2607.14352».summable_densityConv_uniformNoisePDF_periodize`,
  `Papers.«arxiv-2607.14352».latticePeriodize_densityConv_uniformNoisePDF`.
- `Papers.«arxiv-2607.14352».densityFirstMoment_uniformNoisePDF`,
  `Papers.«arxiv-2607.14352».hasFiniteSecondMoment_densityConv_uniformNoisePDF`,
  `Papers.«arxiv-2607.14352».densitySecondMoment_densityConv_uniformNoisePDF`,
  `Papers.«arxiv-2607.14352».hasFiniteSecondMoment_of_densityConv_uniformNoisePDF`,
  `Papers.«arxiv-2607.14352».densitySecondMoment_of_densityConv_uniformNoisePDF`,
  `Papers.«arxiv-2607.14352».densitySecondMoment_channelOutputPDFOfCDF`,
  `Papers.«arxiv-2607.14352».integral_add_sq_eq_of_indepFun_uniformMeasure`.

## Source correspondence

- `main.tex`, `\label{lem:Y}` and `\label{itm:fY}`:
  `densityConv_uniformNoisePDF_eq_setIntegral_Ioc`,
  `densityConv_uniformNoisePDF_eq_channelOutputPDFOfCDF`,
  `cdf_withDensity_eq_setIntegral_Iic`,
  `densityConv_uniformNoisePDF_eq_channelOutputPDFOfCDF_cdf`,
  `channelOutputPDFOfCDF_nonneg`, `channelOutputPDFOfCDF_le_inv`,
  `channelOutputPDFOfCDF_cdf_eq_measureReal_Ioc`, `conv_uniformMeasure_eq_withDensity`,
  `hasLaw_add_uniformMeasure`, `isProbabilityDensity_channelOutputPDFOfCDF`.
- `main.tex`, `\label{lem:Y}`, `\label{itm:fY_sum}`, and
  `\label{eqn:fY}`:
  `sum_Icc_channelOutputPDFOfCDF`, `hasSum_channelOutputPDFOfCDF_periodize`,
  `summable_channelOutputPDFOfCDF_periodize`, `latticePeriodize_channelOutputPDFOfCDF`,
  `hasSum_densityConv_uniformNoisePDF_periodize`,
  `summable_densityConv_uniformNoisePDF_periodize`,
  `latticePeriodize_densityConv_uniformNoisePDF`.
- `main.tex`, `\label{lem:Y}` and `\label{itm:EY2}`:
  `densityFirstMoment_uniformNoisePDF`,
  `hasFiniteSecondMoment_densityConv_uniformNoisePDF`,
  `densitySecondMoment_densityConv_uniformNoisePDF`,
  `hasFiniteSecondMoment_of_densityConv_uniformNoisePDF`,
  `densitySecondMoment_of_densityConv_uniformNoisePDF`,
  `densitySecondMoment_channelOutputPDFOfCDF`,
  `integral_add_sq_eq_of_indepFun_uniformMeasure`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14352

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### 1. Output Density Formula `f_Y(y) = (2v)⁻¹ (F_X(y + v) - F_X(y - v))` -/

section OutputDensity

private lemma mem_Ico_sub_iff_mem_Ioc {v x y : ℝ} :
    y - x ∈ Set.Ico (-v) v ↔ x ∈ Set.Ioc (y - v) (y + v) := by
  simp only [Set.mem_Ico, Set.mem_Ioc]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Convolution of a function `f_X : ℝ → ℝ` with `uniformNoisePDF v` for `v > 0` equals the
normalized interval integral `(2 * v)⁻¹ * ∫ x in Set.Ioc (y - v) (y + v), f_X x`. -/
theorem densityConv_uniformNoisePDF_eq_setIntegral_Ioc {v : ℝ} (hv : 0 < v)
    (f_X : ℝ → ℝ) (y : ℝ) :
    densityConv f_X (uniformNoisePDF v) y =
      (2 * v)⁻¹ * ∫ x in Set.Ioc (y - v) (y + v), f_X x := by
  rw [densityConv_def, ← integral_sub_left_eq_self (fun x ↦ f_X x * uniformNoisePDF v (y - x))
    volume y]
  have hrew : (fun z : ℝ ↦ f_X (y - z) * uniformNoisePDF v (y - (y - z))) =
      (Set.Ico (-v) v).indicator (fun z ↦ (2 * v)⁻¹ * f_X (y - z)) := by
    funext z
    simp only [sub_sub_cancel]
    by_cases hz : z ∈ Set.Ico (-v) v
    · rw [Set.indicator_of_mem hz, uniformNoisePDF_of_mem hz, mul_comm]
    · rw [Set.indicator_of_notMem hz, uniformNoisePDF_of_notMem hz, mul_zero]
  rw [hrew, integral_indicator measurableSet_Ico, MeasureTheory.integral_Ico_eq_integral_Ioc,
    integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : -v ≤ v),
    intervalIntegral.integral_comp_sub_left f_X y, sub_neg_eq_add,
    intervalIntegral.integral_of_le (by linarith : y - v ≤ y + v)]

/-- For an integrable function `f_X` on `ℝ` and `v > 0`, `densityConv f_X (uniformNoisePDF v)`
equals `channelOutputPDFOfCDF v` applied to `x ↦ ∫ t in Set.Iic x, f_X t`. -/
theorem densityConv_uniformNoisePDF_eq_channelOutputPDFOfCDF {v : ℝ} (hv : 0 < v)
    {f_X : ℝ → ℝ} (hf : Integrable f_X volume) (y : ℝ) :
    densityConv f_X (uniformNoisePDF v) y =
      channelOutputPDFOfCDF v (fun x ↦ ∫ t in Set.Iic x, f_X t) y := by
  rw [densityConv_uniformNoisePDF_eq_setIntegral_Ioc hv f_X y, channelOutputPDFOfCDF_def]
  have hsub : Set.Iic (y - v) ⊆ Set.Iic (y + v) := Set.Iic_subset_Iic.mpr (by linarith)
  rw [← Set.Iic_sdiff_Iic, setIntegral_sdiff measurableSet_Iic hf.integrableOn hsub]

/-- For a Lebesgue probability density `f_X`, the cumulative distribution function of
`volume.withDensity (fun t ↦ ENNReal.ofReal (f_X t))` at `x` equals
`∫ t in Set.Iic x, f_X t`. -/
theorem cdf_withDensity_eq_setIntegral_Iic {f_X : ℝ → ℝ} (hf : IsProbabilityDensity f_X)
    (x : ℝ) :
    ProbabilityTheory.cdf (volume.withDensity (fun t ↦ ENNReal.ofReal (f_X t))) x =
      ∫ t in Set.Iic x, f_X t := by
  have hprob : IsProbabilityMeasure (volume.withDensity (fun t ↦ ENNReal.ofReal (f_X t))) :=
    hf.isProbabilityMeasure_withDensity
  rw [cdf_eq_real, measureReal_def, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn (ae_of_all _ hf.nonneg),
    ENNReal.toReal_ofReal (integral_nonneg hf.nonneg)]

/-- For a Lebesgue probability density `f_X` and `v > 0`, `densityConv f_X (uniformNoisePDF v)`
coincides pointwise with `channelOutputPDFOfCDF v` applied to the CDF of the measure with density
`f_X`. -/
theorem densityConv_uniformNoisePDF_eq_channelOutputPDFOfCDF_cdf {v : ℝ} (hv : 0 < v)
    {f_X : ℝ → ℝ} (hf : IsProbabilityDensity f_X) (y : ℝ) :
    densityConv f_X (uniformNoisePDF v) y =
      channelOutputPDFOfCDF v
        (ProbabilityTheory.cdf (volume.withDensity (fun t ↦ ENNReal.ofReal (f_X t)))) y := by
  rw [densityConv_uniformNoisePDF_eq_channelOutputPDFOfCDF hv hf.integrable y]
  simp only [channelOutputPDFOfCDF_def, cdf_withDensity_eq_setIntegral_Iic hf]

/-- For `v ≥ 0` and a monotone function `F : ℝ → ℝ`, `channelOutputPDFOfCDF v F` is everywhere
nonnegative. -/
theorem channelOutputPDFOfCDF_nonneg {v : ℝ} (hv : 0 ≤ v) {F : ℝ → ℝ} (hF : Monotone F)
    (y : ℝ) : 0 ≤ channelOutputPDFOfCDF v F y := by
  rw [channelOutputPDFOfCDF_def]
  exact mul_nonneg (inv_nonneg.mpr (by linarith)) (sub_nonneg.mpr (hF (by linarith)))

/-- For `v > 0` and a cumulative distribution function `F` (`IsCdf F`), `channelOutputPDFOfCDF v F`
is bounded above by `(2 * v)⁻¹`. -/
theorem channelOutputPDFOfCDF_le_inv {v : ℝ} (hv : 0 < v) {F : ℝ → ℝ}
    (hF : ProbabilityTheory.IsCdf F) (y : ℝ) :
    channelOutputPDFOfCDF v F y ≤ (2 * v)⁻¹ := by
  rw [channelOutputPDFOfCDF_def]
  have hdiff : F (y + v) - F (y - v) ≤ 1 := by
    linarith [hF.nonneg (y - v), hF.le_one (y + v)]
  exact mul_le_of_le_one_right (by positivity) hdiff

/-- For any probability measure `μ_X` on `ℝ` and `v > 0`,
`channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X) y` equals
`(2 * v)⁻¹ * μ_X.real (Set.Ioc (y - v) (y + v))`. -/
theorem channelOutputPDFOfCDF_cdf_eq_measureReal_Ioc {v : ℝ} (hv : 0 < v)
    (μ_X : Measure ℝ) [IsProbabilityMeasure μ_X] (y : ℝ) :
    channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X) y =
      (2 * v)⁻¹ * μ_X.real (Set.Ioc (y - v) (y + v)) := by
  rw [channelOutputPDFOfCDF_def, μ_X.measureReal_Ioc_eq_cdf_sub (by linarith)]

/-- Measurability of `channelOutputPDFOfCDF v F` for any monotone function `F : ℝ → ℝ`. -/
theorem measurable_channelOutputPDFOfCDF_of_monotone (v : ℝ) {F : ℝ → ℝ} (hF : Monotone F) :
    Measurable (channelOutputPDFOfCDF v F) := by
  have hfun : channelOutputPDFOfCDF v F =
      fun y ↦ (2 * v)⁻¹ * (F (y + v) - F (y - v)) := funext (channelOutputPDFOfCDF_def v F)
  rw [hfun]
  exact measurable_const.mul
    ((hF.measurable.comp (measurable_id.add_const v)).sub
      (hF.measurable.comp (measurable_id.sub_const v)))

/-- Measurability of `channelOutputPDFOfCDF v F` for any cumulative distribution function `F`
(`IsCdf F`). -/
theorem measurable_channelOutputPDFOfCDF (v : ℝ) {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F) :
    Measurable (channelOutputPDFOfCDF v F) :=
  measurable_channelOutputPDFOfCDF_of_monotone v hF.monotone

/-- For any probability measure `μ_X` on `ℝ` and `v > 0`, the convolution of `μ_X` with
`TauCeti.Probability.uniformMeasure (-v) v` equals Lebesgue measure weighted by
`channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X)`. -/
theorem conv_uniformMeasure_eq_withDensity {v : ℝ} (hv : 0 < v) (μ_X : Measure ℝ)
    [IsProbabilityMeasure μ_X] :
    μ_X ∗ TauCeti.Probability.uniformMeasure (-v) v =
      volume.withDensity (fun y ↦
        ENNReal.ofReal (channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X) y)) := by
  set μ_Z := TauCeti.Probability.uniformMeasure (-v) v
  have hZ_prob : IsProbabilityMeasure μ_Z :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hZ_eq : μ_Z = volume.withDensity (fun z ↦ ENNReal.ofReal (uniformNoisePDF v z)) :=
    (withDensity_uniformNoisePDF v).symm
  ext s hs
  have hind_meas : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, Measure.lintegral_conv hind_meas,
    withDensity_apply _ hs, ← lintegral_indicator hs]
  have hinner (x : ℝ) :
      ∫⁻ z, s.indicator 1 (x + z) ∂μ_Z =
        ∫⁻ y, ENNReal.ofReal (uniformNoisePDF v (y - x)) * s.indicator 1 y ∂volume := by
    rw [hZ_eq, lintegral_withDensity_eq_lintegral_mul volume
      (f := fun z : ℝ ↦ ENNReal.ofReal (uniformNoisePDF v z))
      (g := fun z : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (x + z))
      (measurable_uniformNoisePDF v).ennreal_ofReal
      (hind_meas.comp (measurable_const_add x))]
    rw [← lintegral_add_left_eq_self
      (fun y ↦ ENNReal.ofReal (uniformNoisePDF v (y - x)) * s.indicator 1 y) x]
    refine lintegral_congr fun z ↦ ?_
    simp only [Pi.mul_apply, add_comm x z, add_sub_cancel_right]
  simp_rw [hinner]
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (uniformNoisePDF v (p.2 - p.1)) * s.indicator 1 p.2) :=
    ((measurable_uniformNoisePDF v).ennreal_ofReal.comp (measurable_snd.sub measurable_fst)).mul
      ((measurable_const.indicator hs).comp measurable_snd)
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ s
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Pi.one_apply]
    have hmul :
        (fun x : ℝ ↦ ENNReal.ofReal (uniformNoisePDF v (y - x)) * 1) =
          (Set.Ioc (y - v) (y + v)).indicator (fun _ ↦ ENNReal.ofReal (2 * v)⁻¹) := by
      funext x
      rw [mul_one]
      by_cases hx : x ∈ Set.Ioc (y - v) (y + v)
      · rw [Set.indicator_of_mem hx, uniformNoisePDF_of_mem (mem_Ico_sub_iff_mem_Ioc.mpr hx)]
      · rw [Set.indicator_of_notMem hx,
          uniformNoisePDF_of_notMem (mt mem_Ico_sub_iff_mem_Ioc.mp hx), ENNReal.ofReal_zero]
    rw [hmul, lintegral_indicator measurableSet_Ioc, setLIntegral_const,
      channelOutputPDFOfCDF_cdf_eq_measureReal_Ioc hv μ_X y, ENNReal.ofReal_mul (by positivity),
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ_X _)]
  · simp [Set.indicator_of_notMem hy]

/-- If `X` and `Z` are independent real random variables with `X ~ μ_X` and
`Z ~ Unif([-v, v))` (`v > 0`), then `X + Z` has law
`volume.withDensity (fun y ↦ ENNReal.ofReal (channelOutputPDFOfCDF v (cdf μ_X) y))`. -/
theorem hasLaw_add_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ} {μ_X : Measure ℝ} [IsProbabilityMeasure μ_X]
    {v : ℝ} (hv : 0 < v) (hX : HasLaw X μ_X P)
    (hZ : HasLaw Z (TauCeti.Probability.uniformMeasure (-v) v) P)
    (hXZ : IndepFun X Z P) :
    HasLaw (X + Z)
      (volume.withDensity (fun y ↦
        ENNReal.ofReal (channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X) y))) P := by
  refine ⟨hX.aemeasurable.add hZ.aemeasurable, ?_⟩
  change P.map (X + Z) = _
  rw [hXZ.map_add_eq_map_conv_map₀ hX.aemeasurable hZ.aemeasurable, hX.map_eq, hZ.map_eq,
    conv_uniformMeasure_eq_withDensity hv μ_X]

/-- Under the hypotheses of `hasLaw_add_uniformMeasure`, `X + Z` admits a Lebesgue probability
density function. -/
theorem hasPDF_add_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ} {μ_X : Measure ℝ} [IsProbabilityMeasure μ_X]
    {v : ℝ} (hv : 0 < v) (hX : HasLaw X μ_X P)
    (hZ : HasLaw Z (TauCeti.Probability.uniformMeasure (-v) v) P)
    (hXZ : IndepFun X Z P) :
    HasPDF (X + Z) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    ((measurable_channelOutputPDFOfCDF v
      (ProbabilityTheory.isCdf_cdf μ_X)).ennreal_ofReal.aemeasurable)
    (hasLaw_add_uniformMeasure hv hX hZ hXZ)

/-- Under the hypotheses of `hasLaw_add_uniformMeasure`, the Lebesgue PDF of `X + Z` agrees
almost everywhere with `ENNReal.ofReal ∘ channelOutputPDFOfCDF v (cdf μ_X)`. -/
theorem pdf_add_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ} {μ_X : Measure ℝ} [IsProbabilityMeasure μ_X]
    {v : ℝ} (hv : 0 < v) (hX : HasLaw X μ_X P)
    (hZ : HasLaw Z (TauCeti.Probability.uniformMeasure (-v) v) P)
    (hXZ : IndepFun X Z P) :
    MeasureTheory.pdf (X + Z) P volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X) y) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    ((measurable_channelOutputPDFOfCDF v
      (ProbabilityTheory.isCdf_cdf μ_X)).ennreal_ofReal.aemeasurable)
    (hasLaw_add_uniformMeasure hv hX hZ hXZ)

/-- If `X` and `Z` are independent with `X` having density `f_X` (`IsProbabilityDensity f_X`) and
`Z ~ Unif([-v, v))` (`v > 0`), then `X + Z` has density `densityConv f_X (uniformNoisePDF v)`. -/
theorem hasLaw_add_uniformMeasure_of_density {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ} {f_X : ℝ → ℝ} (hf : IsProbabilityDensity f_X)
    {v : ℝ} (hv : 0 < v)
    (hX : HasLaw X (volume.withDensity (fun t ↦ ENNReal.ofReal (f_X t))) P)
    (hZ : HasLaw Z (TauCeti.Probability.uniformMeasure (-v) v) P)
    (hXZ : IndepFun X Z P) :
    HasLaw (X + Z)
      (volume.withDensity (fun y ↦ ENNReal.ofReal (densityConv f_X (uniformNoisePDF v) y))) P := by
  have hprob : IsProbabilityMeasure (volume.withDensity (fun t ↦ ENNReal.ofReal (f_X t))) :=
    hf.isProbabilityMeasure_withDensity
  have hlaw := hasLaw_add_uniformMeasure hv hX hZ hXZ
  have hcongr :
      (volume.withDensity (fun y ↦ ENNReal.ofReal (channelOutputPDFOfCDF v
        (ProbabilityTheory.cdf (volume.withDensity (fun t ↦ ENNReal.ofReal (f_X t)))) y))) =
      (volume.withDensity (fun y ↦ ENNReal.ofReal (densityConv f_X (uniformNoisePDF v) y))) := by
    refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [densityConv_uniformNoisePDF_eq_channelOutputPDFOfCDF_cdf hv hf y]
  rwa [hcongr] at hlaw

/-- For any cumulative distribution function `F` (`IsCdf F`) and `v > 0`,
`channelOutputPDFOfCDF v F` is a Lebesgue probability density on `ℝ`. -/
theorem isProbabilityDensity_channelOutputPDFOfCDF {v : ℝ} (hv : 0 < v) {F : ℝ → ℝ}
    (hF : ProbabilityTheory.IsCdf F) :
    IsProbabilityDensity (channelOutputPDFOfCDF v F) := by
  have hprob : IsProbabilityMeasure hF.toStieltjesFunction.measure :=
    hF.isProbabilityMeasure_measure
  have hZ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-v) v) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hconv : hF.toStieltjesFunction.measure ∗ TauCeti.Probability.uniformMeasure (-v) v =
      volume.withDensity (fun y ↦ ENNReal.ofReal (channelOutputPDFOfCDF v F y)) := by
    simpa only [hF.cdf_measure] using
      conv_uniformMeasure_eq_withDensity hv hF.toStieltjesFunction.measure
  have hnn : ∀ y, 0 ≤ channelOutputPDFOfCDF v F y :=
    channelOutputPDFOfCDF_nonneg hv.le hF.monotone
  have hint : Integrable (channelOutputPDFOfCDF v F) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hconv
      (measurable_channelOutputPDFOfCDF v hF).aemeasurable (ae_of_all _ hnn)
  refine ⟨hnn, hint, ?_⟩
  have h1 : ENNReal.ofReal (∫ y, channelOutputPDFOfCDF v F y) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, ← hconv, measure_univ, ENNReal.ofReal_one]
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_ofReal (integral_nonneg hnn), ENNReal.toReal_ofReal zero_le_one] at h2

end OutputDensity

/-! ### 2. Lattice Periodization Identity `∑_{k ∈ ℤ} f_Y(s + 2kv) = (2v)⁻¹` -/

section Periodization

/-- Telescoping identity for the symmetric partial sum of `channelOutputPDFOfCDF v F` along
translates `s + 2kv` for `k ∈ [-N, N]`. -/
theorem sum_Icc_channelOutputPDFOfCDF (v : ℝ) (F : ℝ → ℝ) (s : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        channelOutputPDFOfCDF v F (s + 2 * (k : ℝ) * v) =
      (2 * v)⁻¹ * (F (s + 2 * ((N : ℝ) + 1) * v - v) - F (s - 2 * (N : ℝ) * v - v)) := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, Int.cast_zero,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, channelOutputPDFOfCDF_def]
    have ha : s + v = s + 2 * (1 : ℝ) * v - v := by ring
    have hb : s - v = s - 0 - v := by ring
    rw [ha, hb]
  | succ N ih =>
    have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ))
          (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : -((N + 1 : ℕ) : ℤ) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]
    simp only [channelOutputPDFOfCDF_def]
    have ha1 : s + 2 * ((-((N + 1 : ℕ) : ℤ) : ℤ) : ℝ) * v + v = s - 2 * (N : ℝ) * v - v := by
      push_cast; ring
    have ha2 : s + 2 * ((-((N + 1 : ℕ) : ℤ) : ℤ) : ℝ) * v - v =
        s - 2 * ((N + 1 : ℕ) : ℝ) * v - v := by
      push_cast; ring
    have hb1 : s + 2 * (((N + 1 : ℕ) : ℤ) : ℝ) * v + v =
        s + 2 * (((N + 1 : ℕ) : ℝ) + 1) * v - v := by
      push_cast; ring
    have hb2 : s + 2 * (((N + 1 : ℕ) : ℤ) : ℝ) * v - v = s + 2 * ((N : ℝ) + 1) * v - v := by
      push_cast; ring
    rw [ha1, ha2, hb1, hb2]
    ring

/-- General periodization identity for `channelOutputPDFOfCDF v F` under monotonicity and limit
conditions `F(-∞) = 0`, `F(+∞) = 1`. -/
theorem hasSum_channelOutputPDFOfCDF_periodize_of_tendsto {v : ℝ} (hv : 0 < v) {F : ℝ → ℝ}
    (hmono : Monotone F) (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    (s : ℝ) :
    HasSum (fun k : ℤ ↦ channelOutputPDFOfCDF v F (s + 2 * (k : ℝ) * v)) (2 * v)⁻¹ := by
  let f : ℤ → ℝ := fun k ↦ channelOutputPDFOfCDF v F (s + 2 * (k : ℝ) * v)
  have hf_nn : 0 ≤ f := fun k ↦ channelOutputPDFOfCDF_nonneg hv.le hmono _
  have hF_ge (x : ℝ) : 0 ≤ F x :=
    le_of_tendsto hbot (eventually_atBot.mpr ⟨x, fun _ hy ↦ hmono hy⟩)
  have hF_le (x : ℝ) : F x ≤ 1 :=
    ge_of_tendsto htop (eventually_atTop.mpr ⟨x, fun _ hy ↦ hmono hy⟩)
  have hbound (u : Finset ℤ) : ∑ k ∈ u, f k ≤ (2 * v)⁻¹ := by
    set N : ℕ := u.sup Int.natAbs
    have hu : u ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      intro k hk
      have hle : k.natAbs ≤ N := Finset.le_sup hk
      simp only [Finset.mem_Icc]
      omega
    calc ∑ k ∈ u, f k
        ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f k :=
          Finset.sum_le_sum_of_subset_of_nonneg hu fun k _ _ ↦ hf_nn k
      _ = (2 * v)⁻¹ * (F (s + 2 * ((N : ℝ) + 1) * v - v) - F (s - 2 * (N : ℝ) * v - v)) :=
          sum_Icc_channelOutputPDFOfCDF v F s N
      _ ≤ (2 * v)⁻¹ * (1 - 0) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sub_le_sub (hF_le _) (hF_ge _)
      _ = (2 * v)⁻¹ := by ring
  have hf_sum : Summable f := summable_of_sum_le hf_nn hbound
  have hIcc_atTop : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro u
    refine ⟨u.sup Int.natAbs, fun M hM k hk ↦ ?_⟩
    have hle : k.natAbs ≤ u.sup Int.natAbs := Finset.le_sup hk
    simp only [Finset.mem_Icc]
    omega
  have htend1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f k) atTop
      (𝓝 (∑' k : ℤ, f k)) :=
    hf_sum.hasSum.comp hIcc_atTop
  have harg_top : Tendsto (fun N : ℕ ↦ s + 2 * ((N : ℝ) + 1) * v - v) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - s) / (2 * v))
    refine ⟨N, fun M hM ↦ ?_⟩
    have hM' : (N : ℝ) ≤ M := Nat.cast_le.mpr hM
    have hlt : b - s < (M : ℝ) * (2 * v) := (div_lt_iff₀ (by positivity)).mp (hN.trans_le hM')
    linarith
  have harg_bot : Tendsto (fun N : ℕ ↦ s - 2 * (N : ℝ) * v - v) atTop atBot := by
    rw [tendsto_atTop_atBot]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt ((s - v - b) / (2 * v))
    refine ⟨N, fun M hM ↦ ?_⟩
    have hM' : (N : ℝ) ≤ M := Nat.cast_le.mpr hM
    have hlt : s - v - b < (M : ℝ) * (2 * v) := (div_lt_iff₀ (by positivity)).mp (hN.trans_le hM')
    linarith
  have htend2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f k) atTop
      (𝓝 (2 * v)⁻¹) := by
    have hlim : Tendsto (fun N : ℕ ↦
        (2 * v)⁻¹ * (F (s + 2 * ((N : ℝ) + 1) * v - v) - F (s - 2 * (N : ℝ) * v - v))) atTop
        (𝓝 ((2 * v)⁻¹ * (1 - 0))) :=
      tendsto_const_nhds.mul ((htop.comp harg_top).sub (hbot.comp harg_bot))
    simp only [sub_zero, mul_one] at hlim
    refine hlim.congr fun N ↦ (sum_Icc_channelOutputPDFOfCDF v F s N).symm
  have htsum : ∑' k : ℤ, f k = (2 * v)⁻¹ := tendsto_nhds_unique htend1 htend2
  rw [← htsum]
  exact hf_sum.hasSum

/-- For any cumulative distribution function `F` (`IsCdf F`), `v > 0`, and `s : ℝ`, the lattice
translates `k ↦ channelOutputPDFOfCDF v F (s + 2kv)` have sum `(2 * v)⁻¹`. -/
theorem hasSum_channelOutputPDFOfCDF_periodize {v : ℝ} (hv : 0 < v) {F : ℝ → ℝ}
    (hF : ProbabilityTheory.IsCdf F) (s : ℝ) :
    HasSum (fun k : ℤ ↦ channelOutputPDFOfCDF v F (s + 2 * (k : ℝ) * v)) (2 * v)⁻¹ :=
  hasSum_channelOutputPDFOfCDF_periodize_of_tendsto hv hF.monotone hF.tendsto_atBot
    hF.tendsto_atTop s

/-- Summability of `k ↦ channelOutputPDFOfCDF v F (s + 2kv)` for `IsCdf F` and `v > 0`. -/
theorem summable_channelOutputPDFOfCDF_periodize {v : ℝ} (hv : 0 < v) {F : ℝ → ℝ}
    (hF : ProbabilityTheory.IsCdf F) (s : ℝ) :
    Summable (fun k : ℤ ↦ channelOutputPDFOfCDF v F (s + 2 * (k : ℝ) * v)) :=
  (hasSum_channelOutputPDFOfCDF_periodize hv hF s).summable

/-- Lattice periodization identity `latticePeriodize v (channelOutputPDFOfCDF v F) s = (2 * v)⁻¹`
for `IsCdf F`, `v > 0`, and any `s : ℝ`. -/
theorem latticePeriodize_channelOutputPDFOfCDF {v : ℝ} (hv : 0 < v) {F : ℝ → ℝ}
    (hF : ProbabilityTheory.IsCdf F) (s : ℝ) :
    latticePeriodize v (channelOutputPDFOfCDF v F) s = (2 * v)⁻¹ := by
  rw [latticePeriodize_def]
  exact (hasSum_channelOutputPDFOfCDF_periodize hv hF s).tsum_eq

/-- For any Lebesgue probability density `f_X`, `v > 0`, and `s : ℝ`, the lattice translates
`k ↦ densityConv f_X (uniformNoisePDF v) (s + 2kv)` have sum `(2 * v)⁻¹`. -/
theorem hasSum_densityConv_uniformNoisePDF_periodize {v : ℝ} (hv : 0 < v) {f_X : ℝ → ℝ}
    (hf : IsProbabilityDensity f_X) (s : ℝ) :
    HasSum (fun k : ℤ ↦ densityConv f_X (uniformNoisePDF v) (s + 2 * (k : ℝ) * v)) (2 * v)⁻¹ := by
  have hcongr :
      (fun k : ℤ ↦ densityConv f_X (uniformNoisePDF v) (s + 2 * (k : ℝ) * v)) =
        fun k : ℤ ↦ channelOutputPDFOfCDF v
          (ProbabilityTheory.cdf (volume.withDensity (fun t ↦ ENNReal.ofReal (f_X t))))
          (s + 2 * (k : ℝ) * v) := by
    funext k
    exact densityConv_uniformNoisePDF_eq_channelOutputPDFOfCDF_cdf hv hf _
  rw [hcongr]
  exact hasSum_channelOutputPDFOfCDF_periodize hv (ProbabilityTheory.isCdf_cdf _) s

/-- Summability of `k ↦ densityConv f_X (uniformNoisePDF v) (s + 2kv)` for a Lebesgue
probability density `f_X` and `v > 0`. -/
theorem summable_densityConv_uniformNoisePDF_periodize {v : ℝ} (hv : 0 < v) {f_X : ℝ → ℝ}
    (hf : IsProbabilityDensity f_X) (s : ℝ) :
    Summable (fun k : ℤ ↦ densityConv f_X (uniformNoisePDF v) (s + 2 * (k : ℝ) * v)) :=
  (hasSum_densityConv_uniformNoisePDF_periodize hv hf s).summable

/-- Lattice periodization identity
`latticePeriodize v (densityConv f_X (uniformNoisePDF v)) s = (2 * v)⁻¹` for a Lebesgue
probability density `f_X`, `v > 0`, and any `s : ℝ`. -/
theorem latticePeriodize_densityConv_uniformNoisePDF {v : ℝ} (hv : 0 < v) {f_X : ℝ → ℝ}
    (hf : IsProbabilityDensity f_X) (s : ℝ) :
    latticePeriodize v (densityConv f_X (uniformNoisePDF v)) s = (2 * v)⁻¹ := by
  rw [latticePeriodize_def]
  exact (hasSum_densityConv_uniformNoisePDF_periodize hv hf s).tsum_eq

/-- On `Set.Ico (-v) v`, `latticePeriodize v (channelOutputPDFOfCDF v F)` equals `(2 * v)⁻¹`. -/
theorem latticePeriodize_channelOutputPDFOfCDF_eqOn_Ico {v : ℝ} (hv : 0 < v) {F : ℝ → ℝ}
    (hF : ProbabilityTheory.IsCdf F) :
    Set.EqOn (latticePeriodize v (channelOutputPDFOfCDF v F)) (fun _ ↦ (2 * v)⁻¹)
      (Set.Ico (-v) v) :=
  fun s _ ↦ latticePeriodize_channelOutputPDFOfCDF hv hF s

/-- On `Set.Ico (-v) v`, `latticePeriodize v (densityConv f_X (uniformNoisePDF v))` equals
`(2 * v)⁻¹`. -/
theorem latticePeriodize_densityConv_uniformNoisePDF_eqOn_Ico {v : ℝ} (hv : 0 < v) {f_X : ℝ → ℝ}
    (hf : IsProbabilityDensity f_X) :
    Set.EqOn (latticePeriodize v (densityConv f_X (uniformNoisePDF v))) (fun _ ↦ (2 * v)⁻¹)
      (Set.Ico (-v) v) :=
  fun s _ ↦ latticePeriodize_densityConv_uniformNoisePDF hv hf s

end Periodization

/-! ### 3. Second-Moment Additivity `𝔼[Y²] = 𝔼[X²] + v² / 3` -/

section SecondMoment

/-- The uniform noise density `uniformNoisePDF v` has mean zero for every `v : ℝ`. -/
theorem densityFirstMoment_uniformNoisePDF (v : ℝ) :
    densityFirstMoment (uniformNoisePDF v) = 0 := by
  rw [densityFirstMoment_def]
  rcases le_or_gt v 0 with hv | hv
  · have hzero : (fun z : ℝ ↦ uniformNoisePDF v z • z) = fun _ ↦ 0 := by
      funext z
      rw [uniformNoisePDF_of_notMem (fun hz ↦ by linarith [hz.1, hz.2]), smul_eq_mul, zero_mul]
    rw [hzero, integral_zero]
  · have hrew : (fun z : ℝ ↦ uniformNoisePDF v z • z) =
        (Set.Ico (-v) v).indicator (fun z : ℝ ↦ (2 * v)⁻¹ * z) := by
      funext z
      by_cases hz : z ∈ Set.Ico (-v) v
      · rw [Set.indicator_of_mem hz, uniformNoisePDF_of_mem hz, smul_eq_mul]
      · rw [Set.indicator_of_notMem hz, uniformNoisePDF_of_notMem hz, smul_eq_mul, zero_mul]
    rw [hrew, integral_indicator measurableSet_Ico, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -v ≤ v),
      intervalIntegral.integral_const_mul, integral_id]
    ring

/-- Convolution with `uniformNoisePDF v` (`v > 0`) preserves finite second moments. -/
theorem hasFiniteSecondMoment_densityConv_uniformNoisePDF {v : ℝ} (hv : 0 < v)
    {f_X : ℝ → ℝ} (hf : HasFiniteSecondMoment f_X) :
    HasFiniteSecondMoment (densityConv f_X (uniformNoisePDF v)) :=
  hasFiniteSecondMoment_densityConv hf (hasFiniteSecondMoment_uniformNoisePDF hv)

/-- Second-moment additivity for density convolutions: for `v > 0` and any density `f_X` with
finite second moment, `densitySecondMoment (densityConv f_X (uniformNoisePDF v)) =
densitySecondMoment f_X + v ^ 2 / 3`. -/
theorem densitySecondMoment_densityConv_uniformNoisePDF {v : ℝ} (hv : 0 < v)
    {f_X : ℝ → ℝ} (hf : HasFiniteSecondMoment f_X) :
    densitySecondMoment (densityConv f_X (uniformNoisePDF v)) =
      densitySecondMoment f_X + v ^ 2 / 3 := by
  rw [(densitySecondMoment_densityConv hf (hasFiniteSecondMoment_uniformNoisePDF hv)).2,
    densityFirstMoment_uniformNoisePDF v, inner_zero_right, mul_zero, add_zero,
    densitySecondMoment_uniformNoisePDF hv]

private lemma integral_add_sq_uniformMeasure {v : ℝ} (hv : 0 < v) (x : ℝ) :
    ∫ z, (x + z) ^ 2 ∂TauCeti.Probability.uniformMeasure (-v) v = x ^ 2 + v ^ 2 / 3 := by
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith : -v ≤ v), smul_eq_mul]
  have hint : ∫ z in (-v)..v, (x + z) ^ 2 = (x ^ 2 + v ^ 2 / 3) * (2 * v) := by
    rw [intervalIntegral.integral_comp_add_left (fun t ↦ t ^ 2) x, integral_pow]
    field_simp
    ring
  rw [hint, show v - -v = 2 * v by ring]
  field_simp

private lemma lintegral_sq_conv_uniformMeasure {v : ℝ} (hv : 0 < v) (μ_X : Measure ℝ) :
    ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(μ_X ∗ TauCeti.Probability.uniformMeasure (-v) v) =
      ∫⁻ x, ENNReal.ofReal (x ^ 2 + v ^ 2 / 3) ∂μ_X := by
  have hZ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-v) v) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [Measure.lintegral_conv (f := fun y : ℝ ↦ ENNReal.ofReal (y ^ 2))
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2))]
  refine lintegral_congr fun x ↦ ?_
  have hint : Integrable (fun z : ℝ ↦ (x + z) ^ 2) (TauCeti.Probability.uniformMeasure (-v) v) :=
    TauCeti.Probability.integrable_uniformMeasure
      (((continuous_const.add continuous_id).pow 2).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _),
    integral_add_sq_uniformMeasure hv x]

/-- Converse second-moment finiteness: if `f_X` is a Lebesgue probability density and
`densityConv f_X (uniformNoisePDF v)` (`v > 0`) has finite second moment, then `f_X` itself has
finite second moment. -/
theorem hasFiniteSecondMoment_of_densityConv_uniformNoisePDF {v : ℝ} (hv : 0 < v)
    {f_X : ℝ → ℝ} (hf : IsProbabilityDensity f_X)
    (hconv : HasFiniteSecondMoment (densityConv f_X (uniformNoisePDF v))) :
    HasFiniteSecondMoment f_X := by
  let μ_X := volume.withDensity (fun x ↦ ENNReal.ofReal (f_X x))
  have hprob_X : IsProbabilityMeasure μ_X := hf.isProbabilityMeasure_withDensity
  have hZ_eq : volume.withDensity (fun z ↦ ENNReal.ofReal (uniformNoisePDF v z)) =
      TauCeti.Probability.uniformMeasure (-v) v :=
    withDensity_uniformNoisePDF v
  have hconv_eq : μ_X ∗ TauCeti.Probability.uniformMeasure (-v) v =
      volume.withDensity (fun y ↦ ENNReal.ofReal (densityConv f_X (uniformNoisePDF v) y)) := by
    rw [← hZ_eq]
    exact withDensity_densityConv_real hf (isProbabilityDensity_uniformNoisePDF hv)
  have hLHS :
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * f_X x) ∂volume = ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ_X := by
    dsimp only [μ_X]
    rw [lintegral_withDensity_eq_lintegral_mul₀ (f := fun x : ℝ ↦ ENNReal.ofReal (f_X x))
      (g := fun x : ℝ ↦ ENNReal.ofReal (x ^ 2))
      hf.integrable.aemeasurable.ennreal_ofReal
      (measurable_id.pow_const 2).ennreal_ofReal.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hf.nonneg x), Real.norm_eq_abs, sq_abs, mul_comm]
  have hRHS :
      ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(μ_X ∗ TauCeti.Probability.uniformMeasure (-v) v) =
        ENNReal.ofReal (∫ y, ‖y‖ ^ 2 * densityConv f_X (uniformNoisePDF v) y) := by
    rw [hconv_eq, lintegral_withDensity_eq_lintegral_mul₀
      (f := fun y : ℝ ↦ ENNReal.ofReal (densityConv f_X (uniformNoisePDF v) y))
      (g := fun y : ℝ ↦ ENNReal.ofReal (y ^ 2))
      hconv.1.integrable.aemeasurable.ennreal_ofReal
      (measurable_id.pow_const 2).ennreal_ofReal.aemeasurable,
      ofReal_integral_eq_lintegral_ofReal hconv.2
        (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg _) (hconv.1.nonneg y))]
    refine lintegral_congr fun y ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hconv.1.nonneg y), Real.norm_eq_abs, sq_abs, mul_comm]
  have hle :
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * f_X x) ∂volume ≤
        ENNReal.ofReal (∫ y, ‖y‖ ^ 2 * densityConv f_X (uniformNoisePDF v) y) := by
    rw [hLHS, ← hRHS, lintegral_sq_conv_uniformMeasure hv μ_X]
    refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
    linarith [sq_nonneg v]
  have hfin : HasFiniteIntegral (fun x : ℝ ↦ ‖x‖ ^ 2 * f_X x) volume := by
    rw [HasFiniteIntegral]
    have hnorm : (fun x : ℝ ↦ ‖‖x‖ ^ 2 * f_X x‖ₑ) = fun x ↦ ENNReal.ofReal (‖x‖ ^ 2 * f_X x) := by
      funext x
      exact Real.eNorm_of_nonneg (mul_nonneg (sq_nonneg _) (hf.nonneg x))
    rw [hnorm]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf, ⟨?_, hfin⟩⟩
  exact ((aestronglyMeasurable_id.norm.pow 2).mul hf.integrable.aestronglyMeasurable)

/-- Converse second-moment formula: if `f_X` is a Lebesgue probability density and
`densityConv f_X (uniformNoisePDF v)` (`v > 0`) has finite second moment, then
`densitySecondMoment f_X = densitySecondMoment (densityConv f_X (uniformNoisePDF v)) - v ^ 2 / 3`.
-/
theorem densitySecondMoment_of_densityConv_uniformNoisePDF {v : ℝ} (hv : 0 < v)
    {f_X : ℝ → ℝ} (hf : IsProbabilityDensity f_X)
    (hconv : HasFiniteSecondMoment (densityConv f_X (uniformNoisePDF v))) :
    densitySecondMoment f_X =
      densitySecondMoment (densityConv f_X (uniformNoisePDF v)) - v ^ 2 / 3 := by
  have hf2 := hasFiniteSecondMoment_of_densityConv_uniformNoisePDF hv hf hconv
  linarith [densitySecondMoment_densityConv_uniformNoisePDF hv hf2]

/-- Second moment of the uniform distribution on `[-v, v)` (`v > 0`):
`∫ z, z ^ 2 ∂TauCeti.Probability.uniformMeasure (-v) v = v ^ 2 / 3`. -/
theorem integral_sq_uniformMeasure {v : ℝ} (hv : 0 < v) :
    ∫ z, z ^ 2 ∂TauCeti.Probability.uniformMeasure (-v) v = v ^ 2 / 3 := by
  simpa using integral_add_sq_uniformMeasure hv 0

/-- Second-moment additivity for independent random variables: if `X` is square-integrable,
`Z ~ Unif([-v, v))` (`v > 0`), and `X` and `Z` are independent under probability measure `P`, then
`∫ ω, (X ω + Z ω) ^ 2 ∂P = (∫ ω, (X ω) ^ 2 ∂P) + v ^ 2 / 3`. -/
theorem integral_add_sq_eq_of_indepFun_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (hX : MemLp X 2 P) (hZ : HasLaw Z (TauCeti.Probability.uniformMeasure (-v) v) P)
    (hXZ : IndepFun X Z P) :
    ∫ ω, (X ω + Z ω) ^ 2 ∂P = (∫ ω, (X ω) ^ 2 ∂P) + v ^ 2 / 3 := by
  have hZ_prob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-v) v) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hZ2_law : MemLp (id : ℝ → ℝ) 2 (TauCeti.Probability.uniformMeasure (-v) v) := by
    refine MemLp.of_bound aestronglyMeasurable_id v ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with z hz
    rw [id_eq, Real.norm_eq_abs, abs_le]
    exact ⟨hz.1.le, hz.2⟩
  have hZ2 : MemLp Z 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hZ.aemeasurable).mp (hZ.map_eq ▸ hZ2_law)
  have hX_int : Integrable X P := hX.integrable one_le_two
  have hZ_int : Integrable Z P := hZ2.integrable one_le_two
  have hX2_int : Integrable (fun ω ↦ (X ω) ^ 2) P := hX.integrable_sq
  have hZ2_int : Integrable (fun ω ↦ (Z ω) ^ 2) P := hZ2.integrable_sq
  have hXZ_int : Integrable (fun ω ↦ 2 * (X ω * Z ω)) P :=
    (hXZ.integrable_mul hX_int hZ_int).const_mul 2
  have hmean_Z : ∫ ω, Z ω ∂P = 0 := by
    rw [show (∫ ω, Z ω ∂P) = P[Z] from rfl, hZ.integral_eq]
    have hmid := TauCeti.Probability.integral_id_uniformMeasure (a := -v) (b := v) (by linarith)
    linarith
  have hsq_Z : ∫ ω, (Z ω) ^ 2 ∂P = v ^ 2 / 3 := by
    rw [show (∫ ω, (Z ω) ^ 2 ∂P) = P[(fun z : ℝ ↦ z ^ 2) ∘ Z] from rfl,
      hZ.integral_comp (f := fun z : ℝ ↦ z ^ 2) (continuous_pow 2).aestronglyMeasurable,
      integral_sq_uniformMeasure hv]
  have hcross : ∫ ω, X ω * Z ω ∂P = 0 := by
    rw [hXZ.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hZ2.aestronglyMeasurable,
      hmean_Z, mul_zero]
  have hexp : (fun ω ↦ (X ω + Z ω) ^ 2) = fun ω ↦ (X ω) ^ 2 + 2 * (X ω * Z ω) + (Z ω) ^ 2 := by
    funext ω; ring
  rw [hexp,
    integral_add (f := fun ω ↦ (X ω) ^ 2 + 2 * (X ω * Z ω)) (g := fun ω ↦ (Z ω) ^ 2)
      (hX2_int.add hXZ_int) hZ2_int,
    integral_add (f := fun ω ↦ (X ω) ^ 2) (g := fun ω ↦ 2 * (X ω * Z ω)) hX2_int hXZ_int,
    integral_const_mul, hcross, mul_zero, add_zero, hsq_Z]

/-- Second-moment finiteness and additivity at the output-CDF level: for any probability measure
`μ_X` on `ℝ` with `MemLp id 2 μ_X` and `v > 0`, `channelOutputPDFOfCDF v (cdf μ_X)` has finite
second moment equal to `(∫ x, x ^ 2 ∂μ_X) + v ^ 2 / 3`. -/
theorem densitySecondMoment_channelOutputPDFOfCDF {v : ℝ} (hv : 0 < v) (μ_X : Measure ℝ)
    [IsProbabilityMeasure μ_X] (hμ : MemLp (id : ℝ → ℝ) 2 μ_X) :
    HasFiniteSecondMoment (channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X)) ∧
      densitySecondMoment (channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X)) =
        (∫ x, x ^ 2 ∂μ_X) + v ^ 2 / 3 := by
  set f_Y := channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X)
  have hf_prob : IsProbabilityDensity f_Y :=
    isProbabilityDensity_channelOutputPDFOfCDF hv (ProbabilityTheory.isCdf_cdf μ_X)
  have hconv_eq : μ_X ∗ TauCeti.Probability.uniformMeasure (-v) v =
      volume.withDensity (fun y ↦ ENNReal.ofReal (f_Y y)) :=
    conv_uniformMeasure_eq_withDensity hv μ_X
  have hX_int : Integrable (fun x : ℝ ↦ x ^ 2 + v ^ 2 / 3) μ_X :=
    hμ.integrable_sq.add (integrable_const _)
  have hl_eq :
      ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2 * f_Y y) ∂volume =
        ENNReal.ofReal ((∫ x, x ^ 2 ∂μ_X) + v ^ 2 / 3) := by
    have hl1 :
        ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2 * f_Y y) ∂volume =
          ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(μ_X ∗ TauCeti.Probability.uniformMeasure (-v) v) := by
      rw [hconv_eq, lintegral_withDensity_eq_lintegral_mul₀
        (f := fun y : ℝ ↦ ENNReal.ofReal (f_Y y)) (g := fun y : ℝ ↦ ENNReal.ofReal (y ^ 2))
        hf_prob.integrable.aemeasurable.ennreal_ofReal
        (measurable_id.pow_const 2).ennreal_ofReal.aemeasurable]
      refine lintegral_congr fun y ↦ ?_
      dsimp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (hf_prob.nonneg y), Real.norm_eq_abs, sq_abs, mul_comm]
    rw [hl1, lintegral_sq_conv_uniformMeasure hv μ_X,
      ← ofReal_integral_eq_lintegral_ofReal hX_int (ae_of_all _ fun x ↦ by positivity),
      integral_add (f := fun x : ℝ ↦ x ^ 2) (g := fun _ : ℝ ↦ v ^ 2 / 3)
        (by simpa only [id_eq] using hμ.integrable_sq) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  have hfin : HasFiniteIntegral (fun y : ℝ ↦ ‖y‖ ^ 2 * f_Y y) volume := by
    rw [HasFiniteIntegral]
    have hnorm : (fun y : ℝ ↦ ‖‖y‖ ^ 2 * f_Y y‖ₑ) = fun y ↦ ENNReal.ofReal (‖y‖ ^ 2 * f_Y y) := by
      funext y
      exact Real.eNorm_of_nonneg (mul_nonneg (sq_nonneg _) (hf_prob.nonneg y))
    rw [hnorm, hl_eq]
    exact ENNReal.ofReal_lt_top
  have hf_int2 : Integrable (fun y : ℝ ↦ ‖y‖ ^ 2 * f_Y y) volume :=
    ⟨(aestronglyMeasurable_id.norm.pow 2).mul hf_prob.integrable.aestronglyMeasurable, hfin⟩
  refine ⟨⟨hf_prob, hf_int2⟩, ?_⟩
  rw [densitySecondMoment_def]
  have hof :
      ENNReal.ofReal (∫ y, ‖y‖ ^ 2 * f_Y y) = ENNReal.ofReal ((∫ x, x ^ 2 ∂μ_X) + v ^ 2 / 3) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int2
      (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg _) (hf_prob.nonneg y)), hl_eq]
  have hto := congrArg ENNReal.toReal hof
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hf_prob.nonneg y)),
    ENNReal.toReal_ofReal (add_nonneg (integral_nonneg fun x ↦ sq_nonneg x) (by positivity))] at hto

end SecondMoment

end Papers.arxiv_2607_14352
end
