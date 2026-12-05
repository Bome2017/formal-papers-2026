module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phu-Hoa Pham, Chi-Nguyen Tran, Nguyen Lam
   Phu Quy, Dao Sy Duy Minh, Huynh Trung Kiet, Long Tran-Thanh, "MIST: Reliable Streaming
   Decision Trees for Online Class-Incremental Learning via McDiarmid Bound", arXiv:2605.11617
   (v3), https://arxiv.org/abs/2605.11617. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.TruncatedFirstMoment
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.StudentT.Basic

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.StudentT.Moments

/-!
# Bayesian Knowledge Inheritance and Post-Split Variance Reduction

Formalizes the Bayesian knowledge inheritance mechanisms and post-split variance reduction
guarantees for MIST (`arXiv:2605.11617v3`).

## Main declarations

- Truncated-Gaussian moments and bounds: `condSetMean_gaussianReal_Iic`,
  `condSetMean_gaussianReal_Ici`, `variance_id_cond_gaussianReal_Iic`,
  `variance_id_cond_gaussianReal_Ici`, `variance_id_cond_gaussianReal_Iic_pos`,
  `variance_id_cond_gaussianReal_Iic_lt`, `variance_id_cond_gaussianReal_Ici_pos`,
  `variance_id_cond_gaussianReal_Ici_lt`, `wrong_sign_right_truncVar_neg_of_one_le`,
  `wrong_sign_right_truncVar_neg`, `wrong_sign_right_truncVar_zero_eq`,
  `wrong_sign_right_truncVar_zero_pos`, `wrong_sign_right_truncVar_zero_mem_Ioo`,
  `wrong_sign_right_truncVar_one_mem_Ioo`, `wrong_sign_right_truncVar_one_lt`,
  `variance_id_cond_gaussianReal_zero_one_Ici_one_mem_Ioo`.
- Mass conservation and non-split inheritance: `continuous_mass_conservation`,
  `categorical_mass_conservation`, `categorical_child_variance_zero`,
  `cond_map_nonSplit_of_indepFun`.
- Post-split variance reduction and non-vacuity: `dirichlet_posterior_variance_eq`,
  `dirichlet_posterior_variance_bound`, `dirichlet_posterior_variance_bound_antitone`,
  `dirichlet_posterior_variance_bound_strictAnti`, `studentT_posterior_variance_eq`,
  `studentT_posterior_variance_antitone`, `studentT_posterior_variance_strictAnti`,
  `not_integrable_sq_studentT_posterior`, `not_integrable_sq_map_studentT_posterior`,
  `studentT_split_feature_variance_lt_Iic`, `studentT_split_feature_variance_lt_Ici`,
  `bayesian_inheritance_nonvacuous`.

## Source correspondence

`arXiv:2605.11617v3`:
- `sections/framework.tex:82-96` and
  `sections/appendix.tex:1017-1059`:
  truncated-Gaussian conditional means, conditional variances, variance reduction, and
  critical sign difference remark with numerical evaluations at `ζ = 0` and `ζ = 1`.
- `sections/framework.tex:97-125` and `sections/appendix.tex:12-61`:
  non-split feature conditional invariance, continuous/categorical mass conservation, and
  deterministic categorical child variance.
- `sections/theory.tex:92-129` and
  `sections/appendix.tex:1272-1305`: post-split Dirichlet and
  Student-$t$ variance reduction and monotonicity in inherited mass.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2605_11617

/-! ### Truncated-Gaussian moments -/

section TruncatedGaussian

private lemma tendsto_mul_gaussianPDFReal_zero_one_atTop :
    Tendsto (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) atTop (𝓝 0) :=
  TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left atTop_le_cocompact

private lemma tendsto_gaussianPDFReal_zero_one_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have hmul : Tendsto (fun x : ℝ ↦ (x * gaussianPDFReal 0 1 x) * x⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_mul_gaussianPDFReal_zero_one_atTop.mul tendsto_inv_atTop_zero
  refine hmul.congr' (by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx; field_simp [hx])

private lemma integrable_mul_gaussianPDFReal_zero_one :
    Integrable (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) := by
  have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero (g := id)).mp ((memLp_id_gaussianReal 1).integrable le_rfl)
  simpa only [smul_eq_mul, id_eq, mul_comm (gaussianPDFReal 0 1 _)] using h

private lemma integrable_sq_mul_gaussianPDFReal_zero_one :
    Integrable (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal 0 1 x) := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mp (memLp_id_gaussianReal 2)
  have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero (g := fun x : ℝ ↦ x ^ 2)).mp hsq
  simpa only [smul_eq_mul, mul_comm (gaussianPDFReal 0 1 _)] using h

private lemma integral_Ioi_mul_gaussianPDFReal_zero_one (z : ℝ) :
    ∫ x in Set.Ioi z, x * gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 z := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t ↦ -gaussianPDFReal 0 1 t)
      (x * gaussianPDFReal 0 1 x) x := fun x ↦ by
    convert (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).neg using 1
    simp only [sub_zero, NNReal.coe_one, div_one, neg_mul, neg_neg]
  have hcont : Continuous (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) :=
    continuous_id.mul (TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := 0)).continuous
  have heq (R : ℝ) : ∫ x in z..R, x * gaussianPDFReal 0 1 x =
      gaussianPDFReal 0 1 z - gaussianPDFReal 0 1 R := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (hcont.intervalIntegrable z R)]; ring
  have hlim2 : Tendsto (fun R : ℝ ↦ gaussianPDFReal 0 1 z - gaussianPDFReal 0 1 R) atTop
      (𝓝 (gaussianPDFReal 0 1 z)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_gaussianPDFReal_zero_one_atTop
  exact tendsto_nhds_unique (MeasureTheory.intervalIntegral_tendsto_integral_Ioi z
    integrable_mul_gaussianPDFReal_zero_one.integrableOn tendsto_id)
    (hlim2.congr fun R ↦ (heq R).symm)

private lemma integral_Ioi_sq_mul_gaussianPDFReal_zero_one (z : ℝ) :
    ∫ x in Set.Ioi z, x ^ 2 * gaussianPDFReal 0 1 x =
      (1 - cdf (gaussianReal 0 1) z) + z * gaussianPDFReal 0 1 z := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (-t) * gaussianPDFReal 0 1 t)
      (x ^ 2 * gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 x) x := fun x ↦ by
    have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id' x).neg
    refine (hneg.fun_mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x)).congr_deriv ?_
    simp only [sub_zero, NNReal.coe_one, div_one]; ring
  have hphi := (TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := 0)).continuous
  have hcont : Continuous (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 x) :=
    ((continuous_id.pow 2).mul hphi).sub hphi
  have heq (R : ℝ) : ∫ x in z..R, (x ^ 2 * gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 x) =
      z * gaussianPDFReal 0 1 z - R * gaussianPDFReal 0 1 R := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (hcont.intervalIntegrable z R)]; ring
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 x)
      (Set.Ioi z) :=
    (integrable_sq_mul_gaussianPDFReal_zero_one.sub (integrable_gaussianPDFReal 0 1)).integrableOn
  have hlim2 : Tendsto (fun R : ℝ ↦ z * gaussianPDFReal 0 1 z - R * gaussianPDFReal 0 1 R) atTop
      (𝓝 (z * gaussianPDFReal 0 1 z)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_mul_gaussianPDFReal_zero_one_atTop
  have hsub := tendsto_nhds_unique
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi z hint tendsto_id)
    (hlim2.congr fun R ↦ (heq R).symm)
  rw [integral_sub integrable_sq_mul_gaussianPDFReal_zero_one.integrableOn
    (integrable_gaussianPDFReal 0 1).integrableOn] at hsub
  have htail : ∫ x in Set.Ioi z, gaussianPDFReal 0 1 x = 1 - cdf (gaussianReal 0 1) z := by
    rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero z]
    simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  linarith

private lemma setIntegral_Ici_gaussianReal_zero_one (f : ℝ → ℝ) (z : ℝ) :
    ∫ x in Set.Ici z, f x ∂(gaussianReal 0 1) =
      ∫ x in Set.Ioi z, f x * gaussianPDFReal 0 1 x := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm, ← integral_indicator measurableSet_Ioi,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hfun : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • (Set.Ioi z).indicator f x) =
      (Set.Ioi z).indicator (fun x : ℝ ↦ f x * gaussianPDFReal 0 1 x) := by
    ext x; by_cases hx : x ∈ Set.Ioi z <;> simp [hx, smul_eq_mul, mul_comm]
  rw [hfun, integral_indicator measurableSet_Ioi]

private lemma measureReal_Ici_gaussianReal_zero_one (z : ℝ) :
    (gaussianReal 0 1).real (Set.Ici z) = 1 - cdf (gaussianReal 0 1) z := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [measureReal_congr Ioi_ae_eq_Ici.symm,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero z]
  simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

private lemma measure_Ici_gaussianReal_zero_one_ne_zero (z : ℝ) :
    gaussianReal 0 1 (Set.Ici z) ≠ 0 := fun h0 ↦ by
  have hr : (gaussianReal 0 1).real (Set.Ici z) = 0 := by simp [measureReal_def, h0]
  rw [measureReal_Ici_gaussianReal_zero_one] at hr
  linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z]

private lemma measure_Iic_gaussianReal_zero_one_ne_zero (z : ℝ) :
    gaussianReal 0 1 (Set.Iic z) ≠ 0 := fun h0 ↦ by
  have hr : cdf (gaussianReal 0 1) z = 0 := by simp [cdf_eq_real, measureReal_def, h0]
  linarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z]

private lemma condSetMean_gaussianReal_zero_one_Ici (z : ℝ) :
    condSetMean (gaussianReal 0 1) (Set.Ici z) =
      gaussianPDFReal 0 1 z / (1 - cdf (gaussianReal 0 1) z) := by
  rw [condSetMean_eq_div_measureReal, setIntegral_Ici_gaussianReal_zero_one _ z,
    measureReal_Ici_gaussianReal_zero_one, integral_Ioi_mul_gaussianPDFReal_zero_one]

private lemma condSetMean_gaussianReal_zero_one_Iic (z : ℝ) :
    condSetMean (gaussianReal 0 1) (Set.Iic z) =
      -(gaussianPDFReal 0 1 z / cdf (gaussianReal 0 1) z) := by
  have hneg : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic z = Set.Ici (-z) := by ext x; simp
  conv_lhs =>
    rw [← hneg, condSetMean_map_neg _ measurableSet_Iic, hpre,
      condSetMean_gaussianReal_zero_one_Ici, TauCeti.Probability.gaussianPDFReal_zero_neg,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

private lemma variance_id_cond_gaussianReal_zero_one_Ici (z : ℝ) :
    variance id (ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ici z)) =
      1 + z * gaussianPDFReal 0 1 z / (1 - cdf (gaussianReal 0 1) z) -
        (gaussianPDFReal 0 1 z / (1 - cdf (gaussianReal 0 1) z)) ^ 2 := by
  have hpos := measure_Ici_gaussianReal_zero_one_ne_zero z
  have : IsProbabilityMeasure (ProbabilityTheory.cond _ _) := cond_isProbabilityMeasure hpos
  have hmem : MemLp id 2 (ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ici z)) := by
    rw [ProbabilityTheory.cond]
    exact ((memLp_id_gaussianReal 2).restrict (Set.Ici z)).smul_measure
      (ENNReal.inv_ne_top.mpr hpos)
  rw [variance_eq_sub hmem]
  have hmean := condSetMean_gaussianReal_zero_one_Ici z; rw [condSetMean_def] at hmean
  have hq : 1 - cdf (gaussianReal 0 1) z ≠ 0 := by
    linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z]
  have hsq : (ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ici z))[id ^ 2] =
      (∫ x in Set.Ici z, x ^ 2 ∂(gaussianReal 0 1)) /
        (gaussianReal 0 1).real (Set.Ici z) := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
      smul_eq_mul, inv_mul_eq_div]; rfl
  rw [hsq, setIntegral_Ici_gaussianReal_zero_one _ z,
    integral_Ioi_sq_mul_gaussianPDFReal_zero_one z, measureReal_Ici_gaussianReal_zero_one]
  simp only [id_eq, hmean]; field_simp [hq]

private lemma cond_map_eq {ν : Measure ℝ} {T : ℝ → ℝ} (hT : Measurable T)
    {S : Set ℝ} (hS : MeasurableSet S) :
    ProbabilityTheory.cond (ν.map T) S = (ProbabilityTheory.cond ν (T ⁻¹' S)).map T := by
  ext B hB
  rw [cond_apply hS _ B, Measure.map_apply hT hS, Measure.map_apply hT (hS.inter hB),
    Set.preimage_inter, Measure.map_apply hT hB, cond_apply (hS.preimage hT)]

private lemma variance_id_cond_gaussianReal_zero_one_Iic (z : ℝ) :
    variance id (ProbabilityTheory.cond (gaussianReal 0 1) (Set.Iic z)) =
      1 - z * gaussianPDFReal 0 1 z / cdf (gaussianReal 0 1) z -
        (gaussianPDFReal 0 1 z / cdf (gaussianReal 0 1) z) ^ 2 := by
  have hneg : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic z = Set.Ici (-z) := by ext x; simp
  have hcond : ProbabilityTheory.cond (gaussianReal 0 1) (Set.Iic z) =
      (ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ici (-z))).map Neg.neg := by
    nth_rw 1 [← hneg]
    rw [cond_map_eq measurable_neg measurableSet_Iic, hpre]
  rw [hcond, variance_id_map measurable_neg.aemeasurable, variance_fun_neg,
    show (fun ω : ℝ ↦ ω) = id from rfl, variance_id_cond_gaussianReal_zero_one_Ici (-z),
    TauCeti.Probability.gaussianPDFReal_zero_neg,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]; ring

private lemma gaussianReal_eq_map_affine (μ σ : ℝ) :
    gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ = (gaussianReal 0 1).map (fun x : ℝ ↦ μ + σ * x) := by
  rw [show (fun x : ℝ ↦ μ + σ * x) = (fun y : ℝ ↦ μ + y) ∘ (fun x : ℝ ↦ σ * x) from rfl,
    ← Measure.map_map (measurable_const_add μ) (measurable_const_mul σ),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  exact congrArg₂ gaussianReal (by ring) (NNReal.coe_injective (by simp only [mul_one]; rfl))

private lemma preimage_affine_Iic (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    (fun x : ℝ ↦ μ + σ * x) ⁻¹' Set.Iic v = Set.Iic ((v - μ) / σ) := by
  ext x; simp only [Set.mem_preimage, Set.mem_Iic, le_div_iff₀' hσ]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma preimage_affine_Ici (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    (fun x : ℝ ↦ μ + σ * x) ⁻¹' Set.Ici v = Set.Ici ((v - μ) / σ) := by
  ext x; simp only [Set.mem_preimage, Set.mem_Ici, div_le_iff₀' hσ]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma condSetMean_gaussianReal_set (μ σ : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (hpos : gaussianReal 0 1 ((fun x : ℝ ↦ μ + σ * x) ⁻¹' S) ≠ 0) :
    condSetMean (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) S =
      μ + σ * condSetMean (gaussianReal 0 1) ((fun x : ℝ ↦ μ + σ * x) ⁻¹' S) := by
  have hT : Measurable (fun x : ℝ ↦ μ + σ * x) :=
    (measurable_const_add μ).comp (measurable_const_mul σ)
  set ν := ProbabilityTheory.cond (gaussianReal 0 1) ((fun x : ℝ ↦ μ + σ * x) ⁻¹' S)
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hpos
  have hid : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
  have hint : Integrable (fun x : ℝ ↦ x) ν := by
    rw [show ν = ProbabilityTheory.cond (gaussianReal 0 1) _ from rfl, ProbabilityTheory.cond]
    exact hid.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hpos)
  rw [condSetMean_def, gaussianReal_eq_map_affine μ σ, cond_map_eq hT hS,
    integral_map hT.aemeasurable measurable_id'.aestronglyMeasurable,
    integral_add (integrable_const μ) (hint.const_mul σ), integral_const, probReal_univ,
    one_smul, integral_const_mul, condSetMean_def]

private lemma variance_id_cond_gaussianReal_set (μ σ : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (hpos : gaussianReal 0 1 ((fun x : ℝ ↦ μ + σ * x) ⁻¹' S) ≠ 0) :
    variance id (ProbabilityTheory.cond (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) S) =
      σ ^ 2 * variance id
        (ProbabilityTheory.cond (gaussianReal 0 1) ((fun x : ℝ ↦ μ + σ * x) ⁻¹' S)) := by
  have hT : Measurable (fun x : ℝ ↦ μ + σ * x) :=
    (measurable_const_add μ).comp (measurable_const_mul σ)
  have : IsProbabilityMeasure (ProbabilityTheory.cond (gaussianReal 0 1) _) :=
    cond_isProbabilityMeasure hpos
  rw [gaussianReal_eq_map_affine μ σ, cond_map_eq hT hS, variance_id_map hT.aemeasurable,
    variance_const_add (measurable_const_mul σ).aestronglyMeasurable μ,
    variance_const_mul σ (fun x : ℝ ↦ x), show (fun x : ℝ ↦ x) = id from rfl]

/-- Exact conditional mean of a Gaussian variable `N(μ, σ ^ 2)` conditioned on `(-∞, v]`. -/
theorem condSetMean_gaussianReal_Iic (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    condSetMean (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Iic v) =
      μ - σ * (gaussianPDFReal 0 1 ((v - μ) / σ) / cdf (gaussianReal 0 1) ((v - μ) / σ)) := by
  have hpre := preimage_affine_Iic μ hσ v
  rw [condSetMean_gaussianReal_set μ σ measurableSet_Iic
      (by rw [hpre]; exact measure_Iic_gaussianReal_zero_one_ne_zero _),
    hpre, condSetMean_gaussianReal_zero_one_Iic]; ring

/-- Exact conditional mean of a Gaussian variable `N(μ, σ ^ 2)` conditioned on `[v, ∞)`. -/
theorem condSetMean_gaussianReal_Ici (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    condSetMean (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Ici v) =
      μ + σ * (gaussianPDFReal 0 1 ((v - μ) / σ) /
        (1 - cdf (gaussianReal 0 1) ((v - μ) / σ))) := by
  have hpre := preimage_affine_Ici μ hσ v
  rw [condSetMean_gaussianReal_set μ σ measurableSet_Ici
      (by rw [hpre]; exact measure_Ici_gaussianReal_zero_one_ne_zero _),
    hpre, condSetMean_gaussianReal_zero_one_Ici]

/-- Exact conditional variance of a Gaussian variable `N(μ, σ ^ 2)` conditioned on `(-∞, v]`. -/
theorem variance_id_cond_gaussianReal_Iic (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    variance id (ProbabilityTheory.cond (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Iic v)) =
      σ ^ 2 * (1 - ((v - μ) / σ) * gaussianPDFReal 0 1 ((v - μ) / σ) /
          cdf (gaussianReal 0 1) ((v - μ) / σ) -
        (gaussianPDFReal 0 1 ((v - μ) / σ) / cdf (gaussianReal 0 1) ((v - μ) / σ)) ^ 2) := by
  have hpre := preimage_affine_Iic μ hσ v
  rw [variance_id_cond_gaussianReal_set μ σ measurableSet_Iic
      (by rw [hpre]; exact measure_Iic_gaussianReal_zero_one_ne_zero _),
    hpre, variance_id_cond_gaussianReal_zero_one_Iic]

/-- Exact conditional variance of a Gaussian variable `N(μ, σ ^ 2)` conditioned on `[v, ∞)`. -/
theorem variance_id_cond_gaussianReal_Ici (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    variance id (ProbabilityTheory.cond (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Ici v)) =
      σ ^ 2 * (1 + ((v - μ) / σ) * gaussianPDFReal 0 1 ((v - μ) / σ) /
          (1 - cdf (gaussianReal 0 1) ((v - μ) / σ)) -
        (gaussianPDFReal 0 1 ((v - μ) / σ) /
          (1 - cdf (gaussianReal 0 1) ((v - μ) / σ))) ^ 2) := by
  have hpre := preimage_affine_Ici μ hσ v
  rw [variance_id_cond_gaussianReal_set μ σ measurableSet_Ici
      (by rw [hpre]; exact measure_Ici_gaussianReal_zero_one_ne_zero _),
    hpre, variance_id_cond_gaussianReal_zero_one_Ici]

private lemma truncVarFactor_right_pos (z : ℝ) :
    0 < 1 + z * gaussianPDFReal 0 1 z / (1 - cdf (gaussianReal 0 1) z) -
      (gaussianPDFReal 0 1 z / (1 - cdf (gaussianReal 0 1) z)) ^ 2 := by
  have hq : 0 < gaussianQ z := gaussianQ_pos z
  rw [← gaussianQ_eq_one_sub_cdf z, show 1 + z * gaussianPDFReal 0 1 z / gaussianQ z -
      (gaussianPDFReal 0 1 z / gaussianQ z) ^ 2 = (gaussianQ z ^ 2 +
      gaussianQ z * gaussianPDFReal 0 1 z * z - gaussianPDFReal 0 1 z ^ 2) / gaussianQ z ^ 2
    from by field_simp [hq.ne']]
  exact div_pos (sampford_strict_inequality z) (sq_pos_of_pos hq)

private lemma truncVarFactor_right_lt_one (z : ℝ) :
    1 + z * gaussianPDFReal 0 1 z / (1 - cdf (gaussianReal 0 1) z) -
      (gaussianPDFReal 0 1 z / (1 - cdf (gaussianReal 0 1) z)) ^ 2 < 1 := by
  have hq : 0 < gaussianQ z := gaussianQ_pos z
  rw [← gaussianQ_eq_one_sub_cdf z, ← sub_neg, show 1 + z * gaussianPDFReal 0 1 z / gaussianQ z -
      (gaussianPDFReal 0 1 z / gaussianQ z) ^ 2 - 1 = (gaussianPDFReal 0 1 z * gaussianQ z * z -
      gaussianPDFReal 0 1 z ^ 2) / gaussianQ z ^ 2 from by field_simp [hq.ne']; ring]
  exact div_neg_of_neg_of_pos
    (gaussianPDFReal_mul_gaussianQ_mul_sub_sq_lt_zero z) (sq_pos_of_pos hq)

private lemma truncVarFactor_left_eq_right_neg (z : ℝ) :
    1 - z * gaussianPDFReal 0 1 z / cdf (gaussianReal 0 1) z -
      (gaussianPDFReal 0 1 z / cdf (gaussianReal 0 1) z) ^ 2 =
      1 + (-z) * gaussianPDFReal 0 1 (-z) / (1 - cdf (gaussianReal 0 1) (-z)) -
        (gaussianPDFReal 0 1 (-z) / (1 - cdf (gaussianReal 0 1) (-z))) ^ 2 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_neg,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]; ring

/-- Strict positivity of the right-truncated Gaussian conditional variance for `0 < σ`. -/
theorem variance_id_cond_gaussianReal_Ici_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    0 < variance id
      (ProbabilityTheory.cond (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Ici v)) := by
  rw [variance_id_cond_gaussianReal_Ici μ hσ v]
  exact mul_pos (sq_pos_of_pos hσ) (truncVarFactor_right_pos _)

/-- Strict variance reduction `Var(X | X ≥ v) < σ ^ 2` for a nondegenerate Gaussian. -/
theorem variance_id_cond_gaussianReal_Ici_lt (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    variance id
      (ProbabilityTheory.cond (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Ici v)) < σ ^ 2 := by
  rw [variance_id_cond_gaussianReal_Ici μ hσ v]
  simpa only [mul_one] using
    mul_lt_mul_of_pos_left (truncVarFactor_right_lt_one ((v - μ) / σ)) (sq_pos_of_pos hσ)

/-- Strict positivity of the left-truncated Gaussian conditional variance for `0 < σ`. -/
theorem variance_id_cond_gaussianReal_Iic_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    0 < variance id
      (ProbabilityTheory.cond (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Iic v)) := by
  rw [variance_id_cond_gaussianReal_Iic μ hσ v, truncVarFactor_left_eq_right_neg]
  exact mul_pos (sq_pos_of_pos hσ) (truncVarFactor_right_pos _)

/-- Strict variance reduction `Var(X | X ≤ v) < σ ^ 2` for a nondegenerate Gaussian. -/
theorem variance_id_cond_gaussianReal_Iic_lt (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    variance id
      (ProbabilityTheory.cond (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Iic v)) < σ ^ 2 := by
  rw [variance_id_cond_gaussianReal_Iic μ hσ v, truncVarFactor_left_eq_right_neg]
  simpa only [mul_one] using
    mul_lt_mul_of_pos_left (truncVarFactor_right_lt_one (-((v - μ) / σ))) (sq_pos_of_pos hσ)

/-- Using the left-child sign on the right-child truncated-Gaussian variance factor yields a
strictly negative value for every `ζ ≥ 1`. -/
theorem wrong_sign_right_truncVar_neg_of_one_le {ζ : ℝ} (hζ : 1 ≤ ζ) :
    1 - ζ * gaussianPDFReal 0 1 ζ / (1 - cdf (gaussianReal 0 1) ζ) -
      (gaussianPDFReal 0 1 ζ / (1 - cdf (gaussianReal 0 1) ζ)) ^ 2 < 0 := by
  rw [← gaussianQ_eq_one_sub_cdf ζ]
  have hgt : ζ < gaussianPDFReal 0 1 ζ / gaussianQ ζ :=
    (lt_div_iff₀ (gaussianQ_pos ζ)).mpr (mul_gaussianQ_lt_gaussianPDFReal ζ)
  have hlin : 1 < ζ * gaussianPDFReal 0 1 ζ / gaussianQ ζ := by
    have hmul := mul_lt_mul_of_pos_left hgt (zero_lt_one.trans_le hζ)
    rw [← sq] at hmul; rw [mul_div_assoc]; exact (one_le_pow₀ hζ).trans_lt hmul
  linarith [sq_nonneg (gaussianPDFReal 0 1 ζ / gaussianQ ζ)]

/-- Witness showing that using the left-child negative sign in the right-child truncated-Gaussian
variance bracket produces a strictly negative value for positive `ζ`. -/
theorem wrong_sign_right_truncVar_neg :
    ∃ ζ : ℝ, 0 < ζ ∧
      1 - ζ * gaussianPDFReal 0 1 ζ / (1 - cdf (gaussianReal 0 1) ζ) -
        (gaussianPDFReal 0 1 ζ / (1 - cdf (gaussianReal 0 1) ζ)) ^ 2 < 0 :=
  ⟨1, zero_lt_one, wrong_sign_right_truncVar_neg_of_one_le le_rfl⟩

/-- Exact value at `ζ = 0` of the left- and wrong-sign right-child truncated-Gaussian variance
bracket: `1 - (φ(0) / Φ(0)) ^ 2 = 1 - 2 / π`. -/
theorem wrong_sign_right_truncVar_zero_eq :
    1 - (0 : ℝ) * gaussianPDFReal 0 1 0 / (1 - cdf (gaussianReal 0 1) 0) -
      (gaussianPDFReal 0 1 0 / (1 - cdf (gaussianReal 0 1) 0)) ^ 2 = 1 - 2 / Real.pi := by
  rw [zero_mul, zero_div, sub_zero, ← gaussianQ_eq_one_sub_cdf 0,
    gaussianPDFReal_zero_div_gaussianQ_zero, Real.sq_sqrt (by positivity)]

/-- At `ζ = 0`, the wrong-sign right-child variance bracket is strictly positive. -/
theorem wrong_sign_right_truncVar_zero_pos :
    0 < 1 - (0 : ℝ) * gaussianPDFReal 0 1 0 / (1 - cdf (gaussianReal 0 1) 0) -
      (gaussianPDFReal 0 1 0 / (1 - cdf (gaussianReal 0 1) 0)) ^ 2 := by
  rw [wrong_sign_right_truncVar_zero_eq]
  linarith [(div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three] : (2 : ℝ) < Real.pi)]

/-- Numerical interval enclosure `1 - 2 / π ∈ (0.35, 0.37)` at `ζ = 0` for both the left-child
and wrong-sign right-child truncated-Gaussian variance brackets (`1 - 2 / π ≈ 0.36 > 0`). -/
theorem wrong_sign_right_truncVar_zero_mem_Ioo :
    1 - (0 : ℝ) * gaussianPDFReal 0 1 0 / (1 - cdf (gaussianReal 0 1) 0) -
      (gaussianPDFReal 0 1 0 / (1 - cdf (gaussianReal 0 1) 0)) ^ 2 ∈ Set.Ioo (0.35 : ℝ) 0.37 := by
  rw [wrong_sign_right_truncVar_zero_eq]
  refine ⟨?_, ?_⟩
  · have h : 2 / Real.pi < 0.65 := (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d2])
    linarith
  · have h : 0.63 < 2 / Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_d2])
    linarith

private lemma exp_neg_le_quadratic {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let g : ℝ → ℝ := fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (-1 + u + Real.exp (-u)) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + u) u :=
      (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_add
        ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by ring)
    exact (h1.fun_sub ((hasDerivAt_id' u).fun_neg.exp)).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun u ↦ (hg_deriv u).continuousAt).continuousOn
      (fun u _ ↦ (hg_deriv u).differentiableAt.differentiableWithinAt) fun u _ ↦ ?_
    rw [(hg_deriv u).deriv]
    linarith [Real.add_one_le_exp (-u)]
  have h0 := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
  dsimp only [g] at h0
  norm_num at h0
  linarith

private lemma cubic_le_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
  let h : ℝ → ℝ := fun u ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)
  have hh_deriv : ∀ u : ℝ, HasDerivAt h ((1 - u + u ^ 2 / 2) - Real.exp (-u)) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
        (-(1 - u + u ^ 2 / 2)) u :=
      ((((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_add
        ((hasDerivAt_pow 2 u).div_const 2)).fun_sub
        ((hasDerivAt_pow 3 u).div_const 6)).congr_deriv (by ring)
    exact (((hasDerivAt_id' u).fun_neg.exp).fun_sub h1).congr_deriv (by ring)
  have hmono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun u ↦ (hh_deriv u).continuousAt).continuousOn
      (fun u _ ↦ (hh_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    rw [(hh_deriv u).deriv]
    linarith [exp_neg_le_quadratic hu.le]
  have h0 := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
  dsimp only [h] at h0
  norm_num at h0
  linarith

private lemma gaussian_ratio_one_mem_Ioo :
    gaussianPDFReal 0 1 1 / (1 - cdf (gaussianReal 0 1) 1) ∈ Set.Ioo (1.52 : ℝ) 1.54 := by
  have hint_lo : (479 : ℝ) / 560 ≤ ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2) := by
    have hpoly : ∫ u in (0 : ℝ)..1, (1 - u ^ 2 / 2 + u ^ 4 / 8 - u ^ 6 / 48) = 479 / 560 := by
      have hd : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 336)
          (1 - u ^ 2 / 2 + u ^ 4 / 8 - u ^ 6 / 48) u := fun u ↦
        ((((hasDerivAt_id' u).fun_sub ((hasDerivAt_pow 3 u).div_const 6)).fun_add
          ((hasDerivAt_pow 5 u).div_const 40)).fun_sub
          ((hasDerivAt_pow 7 u).div_const 336)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
        ((by fun_prop : Continuous fun x : ℝ ↦
          1 - x ^ 2 / 2 + x ^ 4 / 8 - x ^ 6 / 48).intervalIntegrable _ _)]
      norm_num
    rw [← hpoly]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun x : ℝ ↦
        1 - x ^ 2 / 2 + x ^ 4 / 8 - x ^ 6 / 48).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)).intervalIntegrable _ _)
      fun u _ ↦ ?_
    have h := cubic_le_exp_neg (by positivity : 0 ≤ u ^ 2 / 2)
    have heq : -(u ^ 2 / 2) = -u ^ 2 / 2 := by ring
    have heq2 : 1 - u ^ 2 / 2 + (u ^ 2 / 2) ^ 2 / 2 - (u ^ 2 / 2) ^ 3 / 6 =
        1 - u ^ 2 / 2 + u ^ 4 / 8 - u ^ 6 / 48 := by ring
    rw [heq] at h
    linarith
  have hint_hi : ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2) ≤ 103 / 120 := by
    have hpoly : ∫ u in (0 : ℝ)..1, (1 - u ^ 2 / 2 + u ^ 4 / 8) = 103 / 120 := by
      have hd : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 6 + x ^ 5 / 40)
          (1 - u ^ 2 / 2 + u ^ 4 / 8) u := fun u ↦
        (((hasDerivAt_id' u).fun_sub ((hasDerivAt_pow 3 u).div_const 6)).fun_add
          ((hasDerivAt_pow 5 u).div_const 40)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
        ((by fun_prop : Continuous fun x : ℝ ↦
          1 - x ^ 2 / 2 + x ^ 4 / 8).intervalIntegrable _ _)]
      norm_num
    rw [← hpoly]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 - x ^ 2 / 2 + x ^ 4 / 8).intervalIntegrable _ _)
      fun u _ ↦ ?_
    have h := exp_neg_le_quadratic (by positivity : 0 ≤ u ^ 2 / 2)
    have heq : -(u ^ 2 / 2) = -u ^ 2 / 2 := by ring
    have heq2 : 1 - u ^ 2 / 2 + (u ^ 2 / 2) ^ 2 / 2 = 1 - u ^ 2 / 2 + u ^ 4 / 8 := by ring
    rw [heq] at h
    linarith
  set S : ℝ := Real.sqrt (2 * Real.pi)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_lo : (2.506 : ℝ) < S := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.506)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_d4])
  have hS_hi : S < 2.507 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.507)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_d4])
  have hexp_half_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hexp_half_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp_half_lo : (1.648 : ℝ) < Real.exp (1 / 2 : ℝ) := by
    nlinarith [Real.exp_one_gt_d9, hexp_half_sq]
  have hexp_half_hi : Real.exp (1 / 2 : ℝ) < 1.649 := by
    nlinarith [Real.exp_one_lt_d9, hexp_half_sq]
  have hexp_mul : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add, show (1 / 2 : ℝ) + (-1 / 2) = 0 by ring, Real.exp_zero]
  have hexp_neg_lo : (0.606 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
    nlinarith [Real.exp_pos (-1 / 2 : ℝ)]
  have hexp_neg_hi : Real.exp (-1 / 2 : ℝ) < 0.607 := by
    nlinarith [Real.exp_pos (-1 / 2 : ℝ)]
  set I : ℝ := ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2)
  have hQ_eq : 1 - cdf (gaussianReal 0 1) 1 = 1 / 2 - S⁻¹ * I := by
    rw [← gaussianQ_eq_one_sub_cdf 1, gaussianQ_eq_half_sub_intervalIntegral 1]
  have hφ_eq : gaussianPDFReal 0 1 1 = S⁻¹ * Real.exp (-1 / 2 : ℝ) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -((1 : ℝ) ^ 2 / 2) = -1 / 2 by norm_num]
  have hden_pos : 0 < S - 2 * I := by linarith
  have hrat_eq : gaussianPDFReal 0 1 1 / (1 - cdf (gaussianReal 0 1) 1) =
      (2 * Real.exp (-1 / 2 : ℝ)) / (S - 2 * I) := by
    rw [hφ_eq, hQ_eq]; field_simp [hS_pos.ne']
  rw [hrat_eq]
  exact ⟨(lt_div_iff₀ hden_pos).mpr (by linarith), (div_lt_iff₀ hden_pos).mpr (by linarith)⟩

/-- Numerical interval enclosure for the wrong-sign right-child variance bracket at `ζ = 1`,
lying in `(-2.95, -2.75)` (numerically `≈ -2.85`). -/
theorem wrong_sign_right_truncVar_one_mem_Ioo :
    1 - (1 : ℝ) * gaussianPDFReal 0 1 1 / (1 - cdf (gaussianReal 0 1) 1) -
      (gaussianPDFReal 0 1 1 / (1 - cdf (gaussianReal 0 1) 1)) ^ 2 ∈
        Set.Ioo (-2.95 : ℝ) (-2.75) := by
  have h := gaussian_ratio_one_mem_Ioo
  rw [one_mul]
  exact ⟨by nlinarith [h.1, h.2], by nlinarith [h.1, h.2]⟩

/-- Numerical verification at `ζ = 1` that the wrong-sign right-child variance bracket is
strictly less than `-2.5`. -/
theorem wrong_sign_right_truncVar_one_lt :
    1 - (1 : ℝ) * gaussianPDFReal 0 1 1 / (1 - cdf (gaussianReal 0 1) 1) -
      (gaussianPDFReal 0 1 1 / (1 - cdf (gaussianReal 0 1) 1)) ^ 2 < -2.5 :=
  lt_trans wrong_sign_right_truncVar_one_mem_Ioo.2 (by norm_num)

/-- Numerical interval enclosure at `ζ = 1` for the correct right-child truncated-Gaussian
conditional variance, lying in `(0.10, 0.30)` (numerically `≈ 0.20`). -/
theorem variance_id_cond_gaussianReal_zero_one_Ici_one_mem_Ioo :
    variance id (ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ici 1)) ∈
      Set.Ioo (0.10 : ℝ) 0.30 := by
  rw [variance_id_cond_gaussianReal_zero_one_Ici 1, one_mul]
  have h := gaussian_ratio_one_mem_Ioo
  exact ⟨by nlinarith [h.1, h.2], by nlinarith [h.1, h.2]⟩

end TruncatedGaussian

/-! ### Bayesian mass conservation and feature inheritance -/

section MassConservation

/-- Continuous split Bayesian mass conservation: the inherited left and right class pseudo-counts
sum to `α * n_c`. -/
theorem continuous_mass_conservation (α n_c ζ : ℝ) :
    α * cdf (gaussianReal 0 1) ζ * n_c + α * (1 - cdf (gaussianReal 0 1) ζ) * n_c =
      α * n_c := by ring

/-- Nonnegativity of the inherited left-child pseudo-count for a continuous split. -/
theorem continuous_child_mass_nonneg_left {α n_c : ℝ} (hα : 0 ≤ α) (hn : 0 ≤ n_c) (ζ : ℝ) :
    0 ≤ α * cdf (gaussianReal 0 1) ζ * n_c :=
  mul_nonneg (mul_nonneg hα (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero ζ).le) hn

/-- Nonnegativity of the inherited right-child pseudo-count for a continuous split. -/
theorem continuous_child_mass_nonneg_right {α n_c : ℝ} (hα : 0 ≤ α) (hn : 0 ≤ n_c) (ζ : ℝ) :
    0 ≤ α * (1 - cdf (gaussianReal 0 1) ζ) * n_c :=
  mul_nonneg (mul_nonneg hα
    (sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero ζ).le)) hn

/-- Categorical one-hot split mass conservation: inherited child pseudo-counts sum to `α * n_c`
whenever `n_c_0 + n_c_1 = n_c`. -/
theorem categorical_mass_conservation {α n_c_0 n_c_1 n_c : ℝ} (hsum : n_c_0 + n_c_1 = n_c) :
    α * n_c_0 + α * n_c_1 = α * n_c := by rw [← hsum]; ring

/-- Nonnegativity of an inherited categorical child pseudo-count. -/
theorem categorical_child_mass_nonneg {α n_c_s : ℝ} (hα : 0 ≤ α) (hn : 0 ≤ n_c_s) :
    0 ≤ α * n_c_s := mul_nonneg hα hn

/-- A categorical one-hot split feature is deterministic in each child leaf and hence has zero
variance under its point-mass distribution. -/
theorem categorical_child_variance_zero (v_cat : ℝ) :
    variance id (Measure.dirac v_cat) = 0 := variance_dirac v_cat

/-- Under Naive Bayes independence of a non-split feature `X_k` and split feature `X_j`,
conditioning on a measurable split event `X_j ∈ S` preserves the conditional law of `X_k`. -/
theorem cond_map_nonSplit_of_indepFun {Ω β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xk : Ω → β} {Xj : Ω → γ} (hind : Xk ⟂ᵢ[P] Xj) (hXk : Measurable Xk) (hXj : Measurable Xj)
    {S : Set γ} (hS : MeasurableSet S) (hpos : P (Xj ⁻¹' S) ≠ 0) :
    (ProbabilityTheory.cond P (Xj ⁻¹' S)).map Xk = P.map Xk := by
  ext A hA
  have hind_mul := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) A S hA hS
  rw [Measure.map_apply hXk hA, Measure.map_apply hXk hA,
    cond_apply (hS.preimage hXj) _ (Xk ⁻¹' A), Set.inter_comm (Xj ⁻¹' S) (Xk ⁻¹' A), hind_mul,
    mul_comm (P (Xk ⁻¹' A)) (P (Xj ⁻¹' S)), ← mul_assoc,
    ENNReal.inv_mul_cancel hpos (measure_ne_top P _), one_mul]

end MassConservation

/-! ### Post-split variance reduction -/

section VarianceReduction

/-- Exact Dirichlet marginal posterior variance for class `c` after `t` new observations adding
pseudo-counts `δ` to initial positive parameters `β₀` summing to `α * n_parent`. -/
theorem dirichlet_posterior_variance_eq {C : Type*} [Fintype C] {α n_parent t : ℝ} {β₀ δ : C → ℝ}
    (hβ₀ : ∀ c, 0 < β₀ c) (hδ : ∀ c, 0 ≤ δ c)
    (hsum₀ : ∑ c, β₀ c = α * n_parent) (hsumδ : ∑ c, δ c = t) (c : C) :
    variance (fun x : EuclideanSpace ℝ C ↦ x c)
        (TauCeti.Probability.dirichletMeasure (fun j ↦ β₀ j + δ j)) =
      (β₀ c + δ c) * ((α * n_parent + t) - (β₀ c + δ c)) /
        ((α * n_parent + t) ^ 2 * ((α * n_parent + t) + 1)) := by
  have : Nonempty C := ⟨c⟩
  have hpos : ∀ j, 0 < β₀ j + δ j := fun j ↦ add_pos_of_pos_of_nonneg (hβ₀ j) (hδ j)
  simpa [Finset.sum_add_distrib, hsum₀, hsumδ] using
    TauCeti.Probability.variance_eval_dirichletMeasure hpos c

/-- Post-split Dirichlet posterior variance bound:
`Var(θ_c | D_t) ≤ 1 / (4 * (S_t + 1)) ≤ 1 / (4 * (S_0 + 1))`, where `S_0 = α * n_parent` and
`S_t = S_0 + t`. -/
theorem dirichlet_posterior_variance_bound {C : Type*} [Fintype C] {α n_parent t : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hn : 0 < n_parent) {β₀ δ : C → ℝ} (hβ₀ : ∀ c, 0 < β₀ c)
    (hδ : ∀ c, 0 ≤ δ c) (hsum₀ : ∑ c, β₀ c = α * n_parent) (hsumδ : ∑ c, δ c = t) (c : C) :
    variance (fun x : EuclideanSpace ℝ C ↦ x c)
        (TauCeti.Probability.dirichletMeasure (fun j ↦ β₀ j + δ j)) ≤
      1 / (4 * ((α * n_parent + t) + 1)) ∧
      1 / (4 * ((α * n_parent + t) + 1)) ≤ 1 / (4 * (α * n_parent + 1)) := by
  have hS₀ : 0 < α * n_parent := mul_pos hα.1 hn
  have ht : 0 ≤ t := hsumδ ▸ Finset.sum_nonneg fun j _ ↦ hδ j
  have hSₜ : 0 < α * n_parent + t := by linarith
  have hSₜ1 : 0 < α * n_parent + t + 1 := by linarith
  refine ⟨?_, one_div_le_one_div_of_le (by linarith) (by linarith)⟩
  rw [dirichlet_posterior_variance_eq hβ₀ hδ hsum₀ hsumδ c]
  set Sₜ : ℝ := α * n_parent + t; set b : ℝ := β₀ c + δ c
  calc b * (Sₜ - b) / (Sₜ ^ 2 * (Sₜ + 1))
      ≤ (Sₜ ^ 2 / 4) / (Sₜ ^ 2 * (Sₜ + 1)) :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Sₜ - 2 * b)])
          (mul_pos (sq_pos_of_pos hSₜ) hSₜ1).le
    _ = 1 / (4 * (Sₜ + 1)) := by field_simp [hSₜ.ne', hSₜ1.ne']

/-- Under the Dirichlet inheritance prior, the worst-case posterior variance bound
`1 / (4 * (S₀ + 1))` decreases monotonically as the inherited pseudo-count total `S₀` grows. -/
theorem dirichlet_posterior_variance_bound_antitone {S₀₁ S₀₂ : ℝ} (hS₀₁ : 0 < S₀₁)
    (hle : S₀₁ ≤ S₀₂) :
    1 / (4 * (S₀₂ + 1)) ≤ 1 / (4 * (S₀₁ + 1)) :=
  one_div_le_one_div_of_le (by linarith) (by linarith)

/-- Under the Dirichlet inheritance prior, the worst-case posterior variance bound
`1 / (4 * (S₀ + 1))` strictly decreases as the inherited pseudo-count total `S₀` grows. -/
theorem dirichlet_posterior_variance_bound_strictAnti {S₀₁ S₀₂ : ℝ} (hS₀₁ : 0 < S₀₁)
    (hlt : S₀₁ < S₀₂) :
    1 / (4 * (S₀₂ + 1)) < 1 / (4 * (S₀₁ + 1)) :=
  one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- Exact variance of the NIG / Student-$t$ marginal posterior of `μ_j^c` for
`α * n_c_parent > 2`, equal to `σ ^ 2 / (α * n_c_parent - 2)`. -/
theorem studentT_posterior_variance_eq {m σ α n_c_parent : ℝ} (hν : 2 < α * n_c_parent) :
    variance id ((TauCeti.Probability.studentTMeasure (α * n_c_parent)).map
        (fun z ↦ m + √(σ ^ 2 / (α * n_c_parent)) * z)) = σ ^ 2 / (α * n_c_parent - 2) := by
  set ν : ℝ := α * n_c_parent
  have hν_pos : 0 < ν := lt_trans zero_lt_two hν
  have : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure ν) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν_pos
  have hscale : Measurable (fun z : ℝ ↦ √(σ ^ 2 / ν) * z) := measurable_const_mul _
  have hT : Measurable (fun z : ℝ ↦ m + √(σ ^ 2 / ν) * z) := (measurable_const_add m).comp hscale
  have hsq : (√(σ ^ 2 / ν)) ^ 2 = σ ^ 2 / ν := Real.sq_sqrt (div_nonneg (sq_nonneg σ) hν_pos.le)
  rw [variance_id_map hT.aemeasurable, variance_const_add hscale.aestronglyMeasurable m,
    variance_const_mul _ (fun z : ℝ ↦ z), show (fun z : ℝ ↦ z) = id from rfl,
    TauCeti.Probability.variance_id_studentTMeasure hν, hsq]
  field_simp [hν_pos.ne', sub_ne_zero.mpr hν.ne']

/-- Under the NIG / Student-$t$ inheritance prior with `0 < σ`, the marginal posterior variance
`σ ^ 2 / (ν - 2)` decreases monotonically as the inherited mass `ν = α * n_c_parent > 2`
grows. -/
theorem studentT_posterior_variance_antitone {ν₁ ν₂ σ : ℝ} (hν₁ : 2 < ν₁)
    (hle : ν₁ ≤ ν₂) (hσ : 0 < σ) :
    σ ^ 2 / (ν₂ - 2) ≤ σ ^ 2 / (ν₁ - 2) :=
  div_le_div_of_nonneg_left (sq_pos_of_pos hσ).le (by linarith) (by linarith)

/-- Under the NIG / Student-$t$ inheritance prior with `0 < σ`, the marginal posterior variance
`σ ^ 2 / (ν - 2)` strictly decreases as the inherited mass `ν = α * n_c_parent > 2` grows. -/
theorem studentT_posterior_variance_strictAnti {ν₁ ν₂ σ : ℝ} (hν₁ : 2 < ν₁)
    (hlt : ν₁ < ν₂) (hσ : 0 < σ) :
    σ ^ 2 / (ν₂ - 2) < σ ^ 2 / (ν₁ - 2) :=
  div_lt_div_of_pos_left (sq_pos_of_pos hσ) (by linarith) (by linarith)

/-- Non-existence of the second moment (and variance) for the NIG / Student-$t$ marginal posterior
when `0 < ν ≤ 2` and `0 < σ`. -/
theorem not_integrable_sq_studentT_posterior {m σ ν : ℝ} (hσ : 0 < σ)
    (hν₀ : 0 < ν) (hν₂ : ν ≤ 2) :
    ¬ Integrable (fun z : ℝ ↦ (m + √(σ ^ 2 / ν) * z) ^ 2)
      (TauCeti.Probability.studentTMeasure ν) := by
  intro hint
  set s : ℝ := √(σ ^ 2 / ν)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hσ) hν₀)
  have : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure ν) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν₀
  have hbound : Integrable (fun z : ℝ ↦ (2 * s⁻¹ ^ 2) * (m + s * z) ^ 2 + 2 * s⁻¹ ^ 2 * m ^ 2)
      (TauCeti.Probability.studentTMeasure ν) := (hint.const_mul _).add (integrable_const _)
  refine TauCeti.Probability.not_integrable_sq_studentTMeasure hν₀ hν₂ ?_
  refine hbound.mono (measurable_id'.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have hle1 : (s * z) ^ 2 ≤ 2 * (m + s * z) ^ 2 + 2 * m ^ 2 := by
    nlinarith [sq_nonneg (2 * m + s * z)]
  have hmul := mul_le_mul_of_nonneg_left hle1 (sq_nonneg s⁻¹)
  have hs_eq : s⁻¹ ^ 2 * (s * z) ^ 2 = z ^ 2 := by field_simp [hs_pos.ne']
  rw [Real.norm_of_nonneg (sq_nonneg z), Real.norm_of_nonneg (by positivity)]; linarith

/-- Pushforward form of second-moment divergence for the NIG / Student-$t$ marginal posterior when
`0 < ν ≤ 2` and `0 < σ`. -/
theorem not_integrable_sq_map_studentT_posterior {m σ ν : ℝ} (hσ : 0 < σ)
    (hν₀ : 0 < ν) (hν₂ : ν ≤ 2) :
    ¬ Integrable (fun x : ℝ ↦ x ^ 2) ((TauCeti.Probability.studentTMeasure ν).map
        (fun z ↦ m + √(σ ^ 2 / ν) * z)) := by
  have hT : Measurable (fun z : ℝ ↦ m + √(σ ^ 2 / ν) * z) :=
    (measurable_const_add m).comp (measurable_const_mul _)
  rw [integrable_map_measure (measurable_id'.pow_const 2).aestronglyMeasurable hT.aemeasurable]
  exact not_integrable_sq_studentT_posterior hσ hν₀ hν₂

private lemma studentT_split_var_pos {m α n_c_parent σ_sq : ℝ}
    (hpos : 0 < σ_sq) (hν : 2 < α * n_c_parent) :
    0 < variance id ((TauCeti.Probability.studentTMeasure (α * n_c_parent)).map
      (fun z ↦ m + √(σ_sq / (α * n_c_parent)) * z)) := by
  have heq := studentT_posterior_variance_eq (m := m) (σ := √σ_sq) hν
  rw [Real.sq_sqrt hpos.le] at heq; rw [heq]; exact div_pos hpos (sub_pos.mpr hν)

private lemma studentT_split_var_lt {m α n_c_parent σ σ_sq : ℝ}
    (hpos : 0 < σ_sq) (hlt : σ_sq < σ ^ 2) (hν : 2 < α * n_c_parent) :
    variance id ((TauCeti.Probability.studentTMeasure (α * n_c_parent)).map
        (fun z ↦ m + √(σ_sq / (α * n_c_parent)) * z)) < σ ^ 2 / (α * n_c_parent - 2) := by
  have heq := studentT_posterior_variance_eq (m := m) (σ := √σ_sq) hν
  rw [Real.sq_sqrt hpos.le] at heq; rw [heq]; exact div_lt_div_of_pos_right hlt (sub_pos.mpr hν)

/-- Strict positivity of the left-split Student-$t$ posterior variance using `σ_trunc^2`. -/
theorem studentT_split_feature_variance_pos_Iic {m μ σ α n_c_parent : ℝ} (hσ : 0 < σ)
    (v : ℝ) (hν : 2 < α * n_c_parent) :
    0 < variance id ((TauCeti.Probability.studentTMeasure (α * n_c_parent)).map
      (fun z ↦ m + √(variance id (ProbabilityTheory.cond
        (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Iic v)) / (α * n_c_parent)) * z)) :=
  studentT_split_var_pos (variance_id_cond_gaussianReal_Iic_pos μ hσ v) hν

/-- Split-feature Student-$t$ posterior variance tightening for the left child: replacing `σ ^ 2`
by `σ_trunc^2 = Var(X | X ≤ v)` strictly reduces the posterior variance. -/
theorem studentT_split_feature_variance_lt_Iic {m μ σ α n_c_parent : ℝ} (hσ : 0 < σ)
    (v : ℝ) (hν : 2 < α * n_c_parent) :
    variance id ((TauCeti.Probability.studentTMeasure (α * n_c_parent)).map
        (fun z ↦ m + √(variance id (ProbabilityTheory.cond
          (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Iic v)) / (α * n_c_parent)) * z)) <
      σ ^ 2 / (α * n_c_parent - 2) :=
  studentT_split_var_lt (variance_id_cond_gaussianReal_Iic_pos μ hσ v)
    (variance_id_cond_gaussianReal_Iic_lt μ hσ v) hν

/-- Strict positivity of the right-split Student-$t$ posterior variance using `σ_trunc^2`. -/
theorem studentT_split_feature_variance_pos_Ici {m μ σ α n_c_parent : ℝ} (hσ : 0 < σ)
    (v : ℝ) (hν : 2 < α * n_c_parent) :
    0 < variance id ((TauCeti.Probability.studentTMeasure (α * n_c_parent)).map
      (fun z ↦ m + √(variance id (ProbabilityTheory.cond
        (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Ici v)) / (α * n_c_parent)) * z)) :=
  studentT_split_var_pos (variance_id_cond_gaussianReal_Ici_pos μ hσ v) hν

/-- Split-feature Student-$t$ posterior variance tightening for the right child: replacing `σ ^ 2`
by `σ_trunc^2 = Var(X | X ≥ v)` strictly reduces the posterior variance. -/
theorem studentT_split_feature_variance_lt_Ici {m μ σ α n_c_parent : ℝ} (hσ : 0 < σ)
    (v : ℝ) (hν : 2 < α * n_c_parent) :
    variance id ((TauCeti.Probability.studentTMeasure (α * n_c_parent)).map
        (fun z ↦ m + √(variance id (ProbabilityTheory.cond
          (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Ici v)) / (α * n_c_parent)) * z)) <
      σ ^ 2 / (α * n_c_parent - 2) :=
  studentT_split_var_lt (variance_id_cond_gaussianReal_Ici_pos μ hσ v)
    (variance_id_cond_gaussianReal_Ici_lt μ hσ v) hν

end VarianceReduction

/-! ### Joint non-vacuity witness -/

section NonVacuity

/-- Joint non-vacuity witness inhabiting all standing hypotheses of Bayesian knowledge inheritance
and post-split variance reduction simultaneously: `0 < α < 1`, `0 < n_parent`,
`2 < α * n_c_parent`, `0 < σ`, valid positive Dirichlet parameters summing to `α * n_parent`,
nonnegative updates summing to `t`, and truncated-Gaussian and Student-$t$ variance bounds. -/
theorem bayesian_inheritance_nonvacuous :
    ∃ (α n_parent n_c_parent t μ σ v m : ℝ) (β₀ δ : Fin 2 → ℝ),
      0 < α ∧ α < 1 ∧ 0 < n_parent ∧ 2 < α * n_c_parent ∧ 0 < σ ∧
      (∀ c, 0 < β₀ c) ∧ ∑ c, β₀ c = α * n_parent ∧ (∀ c, 0 ≤ δ c) ∧ ∑ c, δ c = t ∧
      (∀ c : Fin 2, variance (fun x : EuclideanSpace ℝ (Fin 2) ↦ x c)
          (TauCeti.Probability.dirichletMeasure (fun j ↦ β₀ j + δ j)) ≤
        1 / (4 * (α * n_parent + 1))) ∧
      0 < variance id (ProbabilityTheory.cond (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Iic v)) ∧
      variance id (ProbabilityTheory.cond (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Iic v)) <
        σ ^ 2 ∧
      0 < variance id (ProbabilityTheory.cond (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Ici v)) ∧
      variance id (ProbabilityTheory.cond (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Ici v)) <
        σ ^ 2 ∧
      variance id ((TauCeti.Probability.studentTMeasure (α * n_c_parent)).map
        (fun z ↦ m + √(σ ^ 2 / (α * n_c_parent)) * z)) = σ ^ 2 / (α * n_c_parent - 2) ∧
      variance id ((TauCeti.Probability.studentTMeasure (α * n_c_parent)).map
        (fun z ↦ m + √(variance id (ProbabilityTheory.cond
          (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Set.Iic v)) / (α * n_c_parent)) * z)) <
        σ ^ 2 / (α * n_c_parent - 2) := by
  let β₀ : Fin 2 → ℝ := fun _ ↦ 5 / 2; let δ : Fin 2 → ℝ := ![2, 1]
  have hβ₀ : ∀ c : Fin 2, 0 < β₀ c := fun _ ↦ by norm_num [β₀]
  have hsum₀ : ∑ c : Fin 2, β₀ c = (1 / 2 : ℝ) * 10 := by simp [β₀]; norm_num
  have hδ : ∀ c : Fin 2, 0 ≤ δ c := fun c ↦ by fin_cases c <;> norm_num [δ]
  have hsumδ : ∑ c : Fin 2, δ c = (3 : ℝ) := by simp [δ]; norm_num
  have hdir := fun c : Fin 2 ↦ dirichlet_posterior_variance_bound (C := Fin 2)
    ⟨by norm_num, by norm_num⟩ (by norm_num) hβ₀ hδ hsum₀ hsumδ c
  exact ⟨1 / 2, 10, 6, 3, 0, 1, 0, 0, β₀, δ,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hβ₀, hsum₀, hδ, hsumδ,
    fun c ↦ (hdir c).1.trans (hdir c).2,
    variance_id_cond_gaussianReal_Iic_pos 0 zero_lt_one 0,
    variance_id_cond_gaussianReal_Iic_lt 0 zero_lt_one 0,
    variance_id_cond_gaussianReal_Ici_pos 0 zero_lt_one 0,
    variance_id_cond_gaussianReal_Ici_lt 0 zero_lt_one 0,
    studentT_posterior_variance_eq (m := 0) (σ := 1) (by norm_num),
    studentT_split_feature_variance_lt_Iic zero_lt_one 0 (by norm_num)⟩

end NonVacuity

end Papers.arxiv_2605_11617

end
