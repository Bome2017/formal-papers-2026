module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedvig Borgen Reiersrud, Clara Bertinelli
   Salucci, Riccardo De Bin, Alessandra Rosalba Brazzale, "Likelihood-Based Confidence Curves
   for Bounded Parameters", arXiv:2610.28235 (v1), https://arxiv.org/abs/2610.28235v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2610_28235.BivariateModel
public import Papers.arxiv_2610_28235.ScalarBounded

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Mean and Median Bias of the Bounded Normal MLE (Appendix A)

This module formalizes Appendix A (`Bias of the MLE in the normal model`, and the uncorrelated
`\rho = 0` separation theorem in
`\label{app:bias-2dim}`) of Reiersrud–Bertinelli Salucci–De Bin–Brazzale (*Likelihood-Based
Confidence Curves for Bounded Parameters*, `arXiv:2610.28235v1`), working under standard Lean
axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `meanBias1D`, `meanBias1D_def`, `meanBias1D_apply`, `meanBias1D_eq_gaussianQ`,
  `integral_mleOneDim_sub_eq_meanBias1D`: exact formula
  `σ φ(μ₀ / σ) - μ₀ Φ(-μ₀ / σ)` for the expectation bias `E[max(0, X)] - μ₀` under
  `X ~ N(μ₀, σ ^ 2)` on `[0, ∞)`.
* `meanBias1D_pos`, `meanBias1D_zero`, `meanBias1D_strictAntiOn`, `meanBias1D_le_zero`,
  `meanBias1D_two_sigma_lt`: strict positivity on `[0, ∞)`, boundary maximum `σ / √(2π)` at
  `μ₀ = 0`, strict decrease in `μ₀`, and the numerical bound `< 0.01 σ` at `μ₀ = 2 σ`.
* `medianUnbiased_mleOneDim`, `measureReal_mleOneDim_le_eq_half`: exact median unbiasedness of
  `mleOneDim` on `[0, ∞)`.
* `map_eval_multivariateGaussian_bivarCov_zero`, `mleTwoBoundedZero`,
  `mleTwoBoundedZero_optimal`, `map_eval_mleTwoBoundedZero`,
  `integral_mleTwoBoundedZero_sub_eq_meanBias1D`, `medianUnbiased_mleTwoBoundedZero`:
  product-measure factorization at `ρ = 0` and componentwise separation of expectation and median
  bias on `[0, ∞) × [0, ∞)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_28235

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Exact One-Dimensional Mean Bias Formula -/

/-- Exact mean bias `E[max(0, X)] - μ₀ = σ φ(μ₀ / σ) - μ₀ Φ(-μ₀ / σ)` of the constrained scalar
normal MLE `mleOneDim` under `X ~ N(μ₀, σ ^ 2)` on `[0, ∞)`. -/
def meanBias1D (σ μ₀ : ℝ) : ℝ :=
  σ * gaussianPDFReal 0 1 (μ₀ / σ) - μ₀ * cdf (gaussianReal 0 1) (-μ₀ / σ)

/-- Unapplied definitional equality for `meanBias1D`. -/
theorem meanBias1D_def :
    meanBias1D = fun σ μ₀ : ℝ ↦
      σ * gaussianPDFReal 0 1 (μ₀ / σ) - μ₀ * cdf (gaussianReal 0 1) (-μ₀ / σ) := by rfl

/-- Pointwise evaluation lemma for `meanBias1D`. -/
@[simp] theorem meanBias1D_apply (σ μ₀ : ℝ) :
    meanBias1D σ μ₀ =
      σ * gaussianPDFReal 0 1 (μ₀ / σ) - μ₀ * cdf (gaussianReal 0 1) (-μ₀ / σ) := by rfl

/-- Tail-function form `meanBias1D σ μ₀ = σ φ(μ₀ / σ) - μ₀ Q(μ₀ / σ)`. -/
theorem meanBias1D_eq_gaussianQ (σ μ₀ : ℝ) :
    meanBias1D σ μ₀ = σ * gaussianPDFReal 0 1 (μ₀ / σ) - μ₀ * gaussianQ (μ₀ / σ) := by
  rw [meanBias1D_apply, gaussianQ_eq_cdf_neg, neg_div]

private lemma gaussianPDFReal_zero_one_neg (x : ℝ) :
    gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
  ring_nf

private lemma tendsto_gaussianPDFReal_zero_one_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
    tendsto_pow_atTop (by decide : 2 ≠ 0)
  have hdiv : Tendsto (fun x : ℝ ↦ -(x ^ 2 / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const zero_lt_two)
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hdiv
  have hmul : Tendsto (fun x : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hexp.const_mul (√(2 * Real.pi))⁻¹
  exact hmul.congr fun x ↦ (TauCeti.Probability.gaussianPDFReal_zero_one x).symm

private lemma integrable_mul_gaussianPDFReal_zero_one :
    Integrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) := by
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 1 1
  have hsmul := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (one_ne_zero : (1 : ℝ≥0) ≠ 0) (g := fun x : ℝ ↦ x)).mp hid
  exact hsmul.congr (Filter.Eventually.of_forall fun z ↦ by
    simp only [smul_eq_mul]; ring)

/-- Upper-tail linear moment `∫_{Ioi a} z φ(z) dz = φ(a)` of the standard normal distribution. -/
theorem setIntegral_Ioi_id_gaussianReal_zero_one (a : ℝ) :
    ∫ z in Set.Ioi a, z ∂gaussianReal 0 1 = gaussianPDFReal 0 1 a := by
  rw [← integral_indicator measurableSet_Ioi,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hcongr : (∫ z : ℝ, gaussianPDFReal 0 1 z • (Set.Ioi a).indicator (fun x : ℝ ↦ x) z) =
      ∫ z : ℝ, (Set.Ioi a).indicator (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) z :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      by_cases hz : z ∈ Set.Ioi a
      · simp only [Set.indicator_of_mem hz, smul_eq_mul, mul_comm]
      · simp only [Set.indicator_of_notMem hz, smul_zero])
  rw [hcongr, integral_indicator measurableSet_Ioi]
  have hderiv : ∀ z ∈ Set.Ici a,
      HasDerivAt (fun t : ℝ ↦ -gaussianPDFReal 0 1 t) (z * gaussianPDFReal 0 1 z) z := by
    intro z _
    refine (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z).fun_neg.congr_deriv ?_
    simp [sub_zero, NNReal.coe_one, div_one]
  have htend : Tendsto (fun t : ℝ ↦ -gaussianPDFReal 0 1 t) atTop (𝓝 0) := by
    simpa only [neg_zero] using tendsto_gaussianPDFReal_zero_one_atTop.neg
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    integrable_mul_gaussianPDFReal_zero_one.integrableOn htend, zero_sub, neg_neg]

private lemma integrable_mleOneDim_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable mleOneDim (gaussianReal μ v) := by
  refine (TauCeti.Probability.integrable_abs_gaussianReal μ v).mono'
    (measurable_mleOneDim).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mleOneDim_nonneg x), mleOneDim_apply]
  exact max_le (abs_nonneg x) (le_abs_self x)

/-- Exact expectation bias `(∫ x, mleOneDim x ∂N(μ₀, σ ^ 2)) - μ₀ = meanBias1D σ μ₀` for `σ > 0`. -/
theorem integral_mleOneDim_sub_eq_meanBias1D {σ : ℝ} (hσ : 0 < σ) (μ₀ : ℝ) :
    (∫ x, mleOneDim x ∂gaussianReal μ₀ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) - μ₀ =
      meanBias1D σ μ₀ := by
  set v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hlaw : (gaussianReal 0 1).map (fun z : ℝ ↦ μ₀ + σ * z) = gaussianReal μ₀ v := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp [v]
  have haff_meas : Measurable (fun z : ℝ ↦ μ₀ + σ * z) := by fun_prop
  have hint_map : ∫ x, mleOneDim x ∂gaussianReal μ₀ v =
      ∫ z, mleOneDim (μ₀ + σ * z) ∂gaussianReal 0 1 := by
    rw [← hlaw, integral_map haff_meas.aemeasurable measurable_mleOneDim.aestronglyMeasurable]
  set c : ℝ := -μ₀ / σ
  have hpiece : (fun z : ℝ ↦ mleOneDim (μ₀ + σ * z)) =
      (Set.Ioi c).indicator (fun z : ℝ ↦ μ₀ + σ * z) := by
    ext z
    by_cases hz : c < z
    · have hpos : 0 ≤ μ₀ + σ * z := by
        have hmul : -μ₀ < σ * z := by
          have h := (div_lt_iff₀ hσ).mp hz
          linarith
        linarith
      rw [Set.indicator_of_mem (mem_Ioi.mpr hz), mleOneDim_of_nonneg hpos]
    · have hnonpos : μ₀ + σ * z ≤ 0 := by
        have hle : z ≤ -μ₀ / σ := not_lt.mp hz
        have hmul : σ * z ≤ -μ₀ := by
          have h := (le_div_iff₀ hσ).mp hle
          linarith
        linarith
      have hnotmem : z ∉ Set.Ioi c := by simp [mem_Ioi, not_lt.mp hz]
      rw [Set.indicator_of_notMem hnotmem, mleOneDim_of_nonpos hnonpos]
  have hid_int : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) := by
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 1 1
  have hrest_univ : ((gaussianReal 0 1).restrict (Set.Ioi c)).real Set.univ =
      (gaussianReal 0 1).real (Set.Ioi c) := by
    simp [measureReal_def]
  rw [hint_map, hpiece, integral_indicator measurableSet_Ioi,
    integral_add (integrable_const μ₀).integrableOn (hid_int.const_mul σ).integrableOn,
    integral_const, hrest_univ, smul_eq_mul, mul_comm _ μ₀,
    integral_const_mul, setIntegral_Ioi_id_gaussianReal_zero_one c]
  have hprob : (gaussianReal 0 1).real (Set.Ioi c) = 1 - cdf (gaussianReal 0 1) (-μ₀ / σ) := by
    rw [← gaussianQ_eq_measureReal_Ioi, gaussianQ_eq_one_sub_cdf]
  rw [hprob]
  have hpdf : gaussianPDFReal 0 1 c = gaussianPDFReal 0 1 (μ₀ / σ) := by
    have hc_eq : c = -(μ₀ / σ) := by simp [c, neg_div]
    rw [hc_eq, gaussianPDFReal_zero_one_neg]
  rw [hpdf, meanBias1D_apply]
  ring

/-- Exact expectation `∫ x, mleOneDim x ∂N(μ₀, σ ^ 2) = μ₀ + meanBias1D σ μ₀` for `σ > 0`. -/
theorem integral_mleOneDim {σ : ℝ} (hσ : 0 < σ) (μ₀ : ℝ) :
    ∫ x, mleOneDim x ∂gaussianReal μ₀ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) =
      μ₀ + meanBias1D σ μ₀ := by
  linarith [integral_mleOneDim_sub_eq_meanBias1D hσ μ₀]

/-! ### 2. Positivity, Monotonicity, and Boundary/Tail Bounds -/

/-- Strict positivity of `meanBias1D σ μ₀` for all `σ > 0` and all `μ₀ : ℝ`. -/
theorem meanBias1D_pos_of_pos {σ : ℝ} (hσ : 0 < σ) (μ₀ : ℝ) : 0 < meanBias1D σ μ₀ := by
  have hfactor : meanBias1D σ μ₀ =
      σ * (gaussianPDFReal 0 1 (μ₀ / σ) - (μ₀ / σ) * gaussianQ (μ₀ / σ)) := by
    rw [meanBias1D_eq_gaussianQ]; field_simp [hσ.ne']
  rw [hfactor]
  exact mul_pos hσ (sub_pos.mpr (mul_gaussianQ_lt_gaussianPDFReal (μ₀ / σ)))

/-- Strict positivity of `meanBias1D σ μ₀` on `[0, ∞)` for `σ > 0`. -/
theorem meanBias1D_pos {σ μ₀ : ℝ} (hσ : 0 < σ) (_hμ : 0 ≤ μ₀) : 0 < meanBias1D σ μ₀ :=
  meanBias1D_pos_of_pos hσ μ₀

/-- Boundary value of the mean bias at `μ₀ = 0`: `meanBias1D σ 0 = σ / √(2π)`. -/
theorem meanBias1D_zero (σ : ℝ) : meanBias1D σ 0 = σ / √(2 * Real.pi) := by
  rw [meanBias1D_apply, zero_div, gaussianPDFReal_zero_one_zero, zero_mul, sub_zero,
    div_eq_mul_inv]

/-- Derivative of `μ₀ ↦ meanBias1D σ μ₀` for `σ > 0`:
`(d / dμ₀) meanBias1D σ μ₀ = -Q(μ₀ / σ)`. -/
theorem hasDerivAt_meanBias1D {σ : ℝ} (hσ : 0 < σ) (μ₀ : ℝ) :
    HasDerivAt (meanBias1D σ) (-gaussianQ (μ₀ / σ)) μ₀ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t / σ) σ⁻¹ μ₀ := by
    simpa using (hasDerivAt_id μ₀).div_const σ
  have hpdf_comp :=
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (μ₀ / σ)).comp μ₀ hlin
  have hpdf : HasDerivAt (fun t : ℝ ↦ gaussianPDFReal 0 1 (t / σ))
      (-(μ₀ / σ - 0) / (1 : ℝ≥0) * gaussianPDFReal 0 1 (μ₀ / σ) * σ⁻¹) μ₀ := hpdf_comp
  have hq : HasDerivAt (fun t : ℝ ↦ gaussianQ (t / σ))
      (-gaussianPDFReal 0 1 (μ₀ / σ) * σ⁻¹) μ₀ :=
    (hasDerivAt_gaussianQ (μ₀ / σ)).comp μ₀ hlin
  have hcomb := (hpdf.const_mul σ).sub ((hasDerivAt_id μ₀).fun_mul hq)
  rw [funext (meanBias1D_eq_gaussianQ σ)]
  refine hcomb.congr_deriv ?_
  simp only [id_eq, one_mul, sub_zero, NNReal.coe_one, div_one]
  field_simp [hσ.ne']
  ring

/-- `meanBias1D σ` is strictly decreasing on `ℝ` for every `σ > 0`. -/
theorem strictAnti_meanBias1D {σ : ℝ} (hσ : 0 < σ) : StrictAnti (meanBias1D σ) := by
  have hmono : StrictMono (fun μ₀ : ℝ ↦ -meanBias1D σ μ₀) :=
    strictMono_of_hasDerivAt_pos (fun μ₀ ↦ (hasDerivAt_meanBias1D hσ μ₀).neg) fun μ₀ ↦ by
      rw [neg_neg]; exact gaussianQ_pos (μ₀ / σ)
  intro x y hxy
  exact neg_lt_neg_iff.mp (hmono hxy)

/-- `meanBias1D σ` is strictly decreasing on `[0, ∞)` for every `σ > 0`. -/
theorem meanBias1D_strictAntiOn {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (meanBias1D σ) (Set.Ici 0) :=
  (strictAnti_meanBias1D hσ).strictAntiOn (Set.Ici 0)

/-- Boundary maximality: for `σ > 0` and `μ₀ ≥ 0`, `meanBias1D σ μ₀ ≤ meanBias1D σ 0`. -/
theorem meanBias1D_le_zero {σ μ₀ : ℝ} (hσ : 0 < σ) (hμ : 0 ≤ μ₀) :
    meanBias1D σ μ₀ ≤ meanBias1D σ 0 :=
  (meanBias1D_strictAntiOn hσ).antitoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hμ hμ

private lemma gaussianPDFReal_zero_one_two_lt :
    gaussianPDFReal 0 1 2 < 1250 / 22509 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hsp_lb : (244 : ℝ) / 100 < √(2 * Real.pi) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 244 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
  have hsp_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsp_inv : (√(2 * Real.pi))⁻¹ < 25 / 61 := by
    have hmul : (√(2 * Real.pi))⁻¹ * √(2 * Real.pi) = 1 := inv_mul_cancel₀ hsp_pos.ne'
    have hinv_pos : 0 < (√(2 * Real.pi))⁻¹ := inv_pos.mpr hsp_pos
    nlinarith
  have hexp_lb : (369 : ℝ) / 50 < Real.exp 2 := by
    have he1 : (2718 : ℝ) / 1000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    rw [he2]; nlinarith
  have hexp_ub : Real.exp (-(2 ^ 2 / 2 : ℝ)) < 50 / 369 := by
    have heq : (-(2 ^ 2 / 2 : ℝ)) = -2 := by norm_num
    rw [heq]
    have hprod : Real.exp 2 * Real.exp (-2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he_pos : 0 < Real.exp (-2) := Real.exp_pos _
    nlinarith
  have he_nn : 0 < Real.exp (-(2 ^ 2 / 2 : ℝ)) := Real.exp_pos _
  nlinarith

/-- At `μ₀ = 2 * σ` (`σ > 0`), the boundary-mass probability `P(X ≤ 0) = Q(2)` is bounded above
by `(1 / 2) exp(-2) < 68 / 1000` (via Chernoff's bound; exact value `≈ 2.3%`). -/
theorem gaussianQ_two_lt : gaussianQ 2 < 68 / 1000 := by
  have hc := gaussianQ_le_half_mul_exp_neg_sq_div_two (x := 2) (by norm_num)
  have he1 : (2718 : ℝ) / 1000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  have hexp_lb : (369 : ℝ) / 50 < Real.exp 2 := by rw [he2]; nlinarith
  have hprod : Real.exp 2 * Real.exp (-2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he_pos : 0 < Real.exp (-2) := Real.exp_pos _
  have he_neg_lt : Real.exp (-2) < 50 / 369 := by nlinarith
  have heq : (-2 ^ 2 / 2 : ℝ) = -2 := by norm_num
  rw [heq] at hc
  linarith

/-- Numerical bound at `μ₀ = 2 * σ`: `meanBias1D σ (2 * σ) < (1 / 100 : ℝ) * σ` for `σ > 0`. -/
theorem meanBias1D_two_sigma_lt {σ : ℝ} (hσ : 0 < σ) :
    meanBias1D σ (2 * σ) < (1 / 100 : ℝ) * σ := by
  have hdiv : (2 * σ) / σ = 2 := mul_div_cancel_right₀ 2 hσ.ne'
  rw [meanBias1D_eq_gaussianQ, hdiv]
  have _hq := gaussianQ_two_lt
  have hbirn := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ 2
  have hsqrt_ub : √(2 ^ 2 + 4) < 283 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 283 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hden_pos : 0 < √(2 ^ 2 + 4) + 2 := by positivity
  have hphi_pos : 0 < gaussianPDFReal 0 1 2 := gaussianPDFReal_pos 0 1 2 one_ne_zero
  have hq_pos : 0 < gaussianQ 2 := gaussianQ_pos 2
  have h1 : 2 * gaussianPDFReal 0 1 2 < gaussianQ 2 * (√(2 ^ 2 + 4) + 2) :=
    (div_lt_iff₀ hden_pos).mp hbirn
  have h2 : gaussianQ 2 * (√(2 ^ 2 + 4) + 2) < gaussianQ 2 * (483 / 100) :=
    mul_lt_mul_of_pos_left (by linarith) hq_pos
  have h3 : 2 * gaussianPDFReal 0 1 2 < (483 / 100) * gaussianQ 2 := by
    have := lt_trans h1 h2; linarith
  have hq_lb : (200 / 483) * gaussianPDFReal 0 1 2 < gaussianQ 2 := by linarith
  have hdiff_lt : gaussianPDFReal 0 1 2 - 2 * gaussianQ 2 <
      (83 / 483) * gaussianPDFReal 0 1 2 := by linarith
  have hphi_ub := gaussianPDFReal_zero_one_two_lt
  have hnum : σ * gaussianPDFReal 0 1 2 - 2 * σ * gaussianQ 2 =
      σ * (gaussianPDFReal 0 1 2 - 2 * gaussianQ 2) := by ring
  rw [hnum]
  have hbound : gaussianPDFReal 0 1 2 - 2 * gaussianQ 2 < 1 / 100 := by linarith
  nlinarith

/-! ### 3. One-Dimensional Median Unbiasedness -/

/-- For `σ > 0` and `μ₀ ≥ 0`, `{x | mleOneDim x ≤ μ₀}` has probability `1 / 2` under
`N(μ₀, σ ^ 2)`. -/
theorem measureReal_mleOneDim_le_eq_half {σ μ₀ : ℝ} (hσ : 0 < σ) (hμ : 0 ≤ μ₀) :
    (gaussianReal μ₀ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real {x | mleOneDim x ≤ μ₀} = 1 / 2 := by
  set v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := Subtype.coe_ne_coe.mp (pow_ne_zero 2 hσ.ne')
  have hset : {x : ℝ | mleOneDim x ≤ μ₀} = Set.Iic μ₀ := by
    ext x
    simp only [mem_ofPred_eq, mem_Iic, mleOneDim_apply, max_le_iff, hμ, true_and]
  rw [hset, ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ₀ hv, sub_self,
    zero_div, cdf_gaussianReal_self 0 one_ne_zero]

/-- For strictly positive `μ₀ > 0` and `σ > 0`, `{x | mleOneDim x ≤ μ₀}` has probability `1 / 2`
under `N(μ₀, σ ^ 2)`. -/
theorem measureReal_mleOneDim_le_eq_half_of_pos {σ μ₀ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ₀) :
    (gaussianReal μ₀ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real {x | mleOneDim x ≤ μ₀} = 1 / 2 :=
  measureReal_mleOneDim_le_eq_half hσ hμ.le

/-- Exact median unbiasedness of `mleOneDim` on `[0, ∞)`: for `σ > 0` and `μ₀ ≥ 0`, both
`P(mleOneDim X ≤ μ₀) ≥ 1 / 2` and `P(μ₀ ≤ mleOneDim X) ≥ 1 / 2`. -/
theorem medianUnbiased_mleOneDim {σ μ₀ : ℝ} (hσ : 0 < σ) (hμ : 0 ≤ μ₀) :
    (1 / 2 : ℝ) ≤
        (gaussianReal μ₀ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real {x | mleOneDim x ≤ μ₀} ∧
      (1 / 2 : ℝ) ≤
        (gaussianReal μ₀ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real {x | μ₀ ≤ mleOneDim x} := by
  refine ⟨(measureReal_mleOneDim_le_eq_half hσ hμ).ge, ?_⟩
  set P := gaussianReal μ₀ (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := Subtype.coe_ne_coe.mp (pow_ne_zero 2 hσ.ne')
  have : NullSingletonClass P := nullSingletonClass_gaussianReal hv
  have hsub : Set.Ici μ₀ ⊆ {x : ℝ | μ₀ ≤ mleOneDim x} := fun x hx ↦ by
    simp only [mem_ofPred_eq, mleOneDim_apply]
    exact hx.trans (le_max_right 0 x)
  have hIci : P.real (Set.Ici μ₀) = 1 / 2 := by
    rw [← measureReal_congr (Ioi_ae_eq_Ici (a := μ₀)),
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μ₀ hv μ₀, sub_self, zero_div,
      cdf_gaussianReal_self 0 one_ne_zero]
  rw [← hIci]
  exact measureReal_mono hsub

/-! ### 4. Two-Dimensional Uncorrelated (`ρ = 0`) Componentwise Separation -/

private lemma bivarCholesky_zero_apply (σ₁ σ₂ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (bivarCholesky σ₁ σ₂ 0).toEuclideanLin y =
      WithLp.toLp 2 ![σ₁ * y 0, σ₂ * y 1] := by
  ext i
  fin_cases i
  · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.sqrt_one]

/-- When `ρ = 0` (`σ₁ > 0, σ₂ > 0`), the coordinate law of
`multivariateGaussian μ₀ (bivarCov σ₁ σ₂ 0)` factors as the product of the two marginal normal
laws `N(μ₀ 0, σ₁ ^ 2)` and `N(μ₀ 1, σ₂ ^ 2)`. -/
theorem map_eval_multivariateGaussian_bivarCov_zero {σ₁ σ₂ : ℝ} (_hσ₁ : 0 < σ₁) (_hσ₂ : 0 < σ₂)
    (μ₀ : EuclideanSpace ℝ (Fin 2)) :
    (multivariateGaussian μ₀ (bivarCov σ₁ σ₂ 0)).map (fun x ↦ (x 0, x 1)) =
      (gaussianReal (μ₀ 0) (NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁))).prod
        (gaussianReal (μ₀ 1) (NNReal.mk (σ₂ ^ 2) (sq_nonneg σ₂))) := by
  have hρ : |(0 : ℝ)| ≤ 1 := by norm_num
  have hchol := map_bivarCholesky_multivariateGaussian σ₁ σ₂ hρ μ₀
  have hm_eval : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) :=
    ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)).measurable
  have hm_aff : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (bivarCholesky σ₁ σ₂ 0).toEuclideanLin y + μ₀) :=
    ((bivarCholesky σ₁ σ₂ 0).toEuclideanLin.toContinuousLinearMap.continuous.add
      continuous_const).measurable
  have hcomp :
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) ∘
        fun y ↦ (bivarCholesky σ₁ σ₂ 0).toEuclideanLin y + μ₀) =
      Prod.map (fun t : ℝ ↦ μ₀ 0 + σ₁ * t) (fun t : ℝ ↦ μ₀ 1 + σ₂ * t) ∘
        fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0, y 1) := by
    ext y
    · simp only [Function.comp_apply, Prod.map_apply, PiLp.add_apply, bivarCholesky_zero_apply]
      change σ₁ * y 0 + μ₀ 0 = μ₀ 0 + σ₁ * y 0
      ring
    · simp only [Function.comp_apply, Prod.map_apply, PiLp.add_apply, bivarCholesky_zero_apply]
      change σ₂ * y 1 + μ₀ 1 = μ₀ 1 + σ₂ * y 1
      ring
  have hm_prod : Measurable (Prod.map (fun t : ℝ ↦ μ₀ 0 + σ₁ * t) (fun t : ℝ ↦ μ₀ 1 + σ₂ * t)) :=
    (by fun_prop : Measurable fun t : ℝ ↦ μ₀ 0 + σ₁ * t).prodMap
      (by fun_prop : Measurable fun t : ℝ ↦ μ₀ 1 + σ₂ * t)
  have hstd : (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0, y 1)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [multivariateGaussian_one_eq_map_pi 0,
      Measure.map_map hm_eval (PiLp.continuous_toLp 2 _).measurable]
    simp only [PiLp.zero_apply]
    exact (TauCeti.measurePreserving_eval_pair (fun _ : Fin 2 ↦ gaussianReal 0 1)
      (by decide : (0 : Fin 2) ≠ 1)).map_eq
  rw [← hchol, Measure.map_map hm_eval hm_aff, hcomp, ← Measure.map_map hm_prod hm_eval, hstd,
    ← Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1)
      (by fun_prop : Measurable fun t : ℝ ↦ μ₀ 0 + σ₁ * t)
      (by fun_prop : Measurable fun t : ℝ ↦ μ₀ 1 + σ₂ * t),
    TauCeti.Probability.gaussianReal_map_const_add_const_mul,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  simp

/-- Marginal law of coordinate `i : Fin 2` under `multivariateGaussian μ₀ (bivarCov σ₁ σ₂ 0)`. -/
theorem map_coord_multivariateGaussian_bivarCov_zero {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (μ₀ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (multivariateGaussian μ₀ (bivarCov σ₁ σ₂ 0)).map (fun x ↦ x i) =
      gaussianReal (μ₀ i) (NNReal.mk ((if i = 0 then σ₁ else σ₂) ^ 2) (sq_nonneg _)) := by
  have hprod := map_eval_multivariateGaussian_bivarCov_zero hσ₁ hσ₂ μ₀
  have hm_eval : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) :=
    ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)).measurable
  fin_cases i
  · change (multivariateGaussian μ₀ (bivarCov σ₁ σ₂ 0)).map
        (Prod.fst ∘ fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) =
      gaussianReal (μ₀ 0) (NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁))
    rw [← Measure.map_map measurable_fst hm_eval, hprod, Measure.map_fst_prod, measure_univ,
      one_smul]
  · change (multivariateGaussian μ₀ (bivarCov σ₁ σ₂ 0)).map
        (Prod.snd ∘ fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) =
      gaussianReal (μ₀ 1) (NNReal.mk (σ₂ ^ 2) (sq_nonneg σ₂))
    rw [← Measure.map_map measurable_snd hm_eval, hprod, Measure.map_snd_prod, measure_univ,
      one_smul]

/-- Constrained maximum likelihood estimator `mleTwoBoundedZero x = (max 0 (x 0), max 0 (x 1))`
on `[0, ∞) × [0, ∞)` in the uncorrelated bivariate normal model (`ρ = 0`). -/
def mleTwoBoundedZero (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![mleOneDim (x 0), mleOneDim (x 1)]

/-- Unapplied definitional equality for `mleTwoBoundedZero`. -/
theorem mleTwoBoundedZero_def :
    mleTwoBoundedZero = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![mleOneDim (x 0), mleOneDim (x 1)] := by rfl

/-- Pointwise evaluation lemma for `mleTwoBoundedZero`. -/
theorem mleTwoBoundedZero_apply (x : EuclideanSpace ℝ (Fin 2)) :
    mleTwoBoundedZero x = WithLp.toLp 2 ![mleOneDim (x 0), mleOneDim (x 1)] := by rfl

/-- First coordinate of `mleTwoBoundedZero`. -/
@[simp] theorem mleTwoBoundedZero_zero (x : EuclideanSpace ℝ (Fin 2)) :
    mleTwoBoundedZero x 0 = mleOneDim (x 0) := by rfl

/-- Second coordinate of `mleTwoBoundedZero`. -/
@[simp] theorem mleTwoBoundedZero_one (x : EuclideanSpace ℝ (Fin 2)) :
    mleTwoBoundedZero x 1 = mleOneDim (x 1) := by rfl

/-- Componentwise evaluation `mleTwoBoundedZero x i = mleOneDim (x i)` for `i : Fin 2`. -/
theorem mleTwoBoundedZero_coord (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    mleTwoBoundedZero x i = mleOneDim (x i) := by
  fin_cases i <;> rfl

/-- Feasibility of `mleTwoBoundedZero` in the nonnegative quadrant `[0, ∞) × [0, ∞)`. -/
theorem mleTwoBoundedZero_mem (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ mleTwoBoundedZero x 0 ∧ 0 ≤ mleTwoBoundedZero x 1 :=
  ⟨mleOneDim_nonneg (x 0), mleOneDim_nonneg (x 1)⟩

/-- Continuity of `mleTwoBoundedZero`. -/
@[continuity, fun_prop]
theorem continuous_mleTwoBoundedZero : Continuous mleTwoBoundedZero := by
  rw [mleTwoBoundedZero_def]
  exact (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_mleOneDim.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
    · exact continuous_mleOneDim.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)

/-- Measurability of `mleTwoBoundedZero`. -/
@[fun_prop]
theorem measurable_mleTwoBoundedZero : Measurable mleTwoBoundedZero :=
  continuous_mleTwoBoundedZero.measurable

private lemma mahalanobisForm_bivarCov_zero_eq {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (z : EuclideanSpace ℝ (Fin 2)) :
    mahalanobisForm (bivarCov σ₁ σ₂ 0) z = (z 0) ^ 2 / σ₁ ^ 2 + (z 1) ^ 2 / σ₂ ^ 2 := by
  rw [mahalanobisForm_bivarCov_eq hσ₁ hσ₂ (by norm_num : |(0 : ℝ)| < 1)]
  simp only [precA_apply, precB_apply, precC_apply]
  field_simp [hσ₁.ne', hσ₂.ne']
  ring

/-- Global constrained optimality and uniqueness of `mleTwoBoundedZero` on `[0, ∞) × [0, ∞)`
under `bivarCov σ₁ σ₂ 0`. -/
theorem mleTwoBoundedZero_optimal {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (x : EuclideanSpace ℝ (Fin 2)) {m : EuclideanSpace ℝ (Fin 2)} (hm₀ : 0 ≤ m 0) (hm₁ : 0 ≤ m 1) :
    mahalanobisForm (bivarCov σ₁ σ₂ 0) (x - mleTwoBoundedZero x) ≤
        mahalanobisForm (bivarCov σ₁ σ₂ 0) (x - m) ∧
      (mahalanobisForm (bivarCov σ₁ σ₂ 0) (x - m) =
          mahalanobisForm (bivarCov σ₁ σ₂ 0) (x - mleTwoBoundedZero x) ↔
        m = mleTwoBoundedZero x) := by
  have hle0 : (x 0 - mleOneDim (x 0)) ^ 2 / σ₁ ^ 2 ≤ (x 0 - m 0) ^ 2 / σ₁ ^ 2 :=
    div_le_div_of_nonneg_right (sq_sub_mleOneDim_le (x 0) hm₀) (sq_nonneg σ₁)
  have hle1 : (x 1 - mleOneDim (x 1)) ^ 2 / σ₂ ^ 2 ≤ (x 1 - m 1) ^ 2 / σ₂ ^ 2 :=
    div_le_div_of_nonneg_right (sq_sub_mleOneDim_le (x 1) hm₁) (sq_nonneg σ₂)
  refine ⟨?_, ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  · rw [mahalanobisForm_bivarCov_zero_eq hσ₁ hσ₂, mahalanobisForm_bivarCov_zero_eq hσ₁ hσ₂]
    change (x 0 - mleOneDim (x 0)) ^ 2 / σ₁ ^ 2 + (x 1 - mleOneDim (x 1)) ^ 2 / σ₂ ^ 2 ≤
      (x 0 - m 0) ^ 2 / σ₁ ^ 2 + (x 1 - m 1) ^ 2 / σ₂ ^ 2
    linarith
  · rw [mahalanobisForm_bivarCov_zero_eq hσ₁ hσ₂, mahalanobisForm_bivarCov_zero_eq hσ₁ hσ₂] at heq
    change (x 0 - m 0) ^ 2 / σ₁ ^ 2 + (x 1 - m 1) ^ 2 / σ₂ ^ 2 =
      (x 0 - mleOneDim (x 0)) ^ 2 / σ₁ ^ 2 + (x 1 - mleOneDim (x 1)) ^ 2 / σ₂ ^ 2 at heq
    have hsq0 : (x 0 - m 0) ^ 2 = (x 0 - mleOneDim (x 0)) ^ 2 :=
      (div_left_inj₀ (pow_ne_zero 2 hσ₁.ne')).mp (by linarith)
    have hsq1 : (x 1 - m 1) ^ 2 = (x 1 - mleOneDim (x 1)) ^ 2 :=
      (div_left_inj₀ (pow_ne_zero 2 hσ₂.ne')).mp (by linarith)
    ext i
    fin_cases i
    · exact (sq_sub_mleOneDim_eq_iff (x 0) hm₀).mp hsq0
    · exact (sq_sub_mleOneDim_eq_iff (x 1) hm₁).mp hsq1

/-- Independence of the coordinate estimators `(mleTwoBoundedZero x 0, mleTwoBoundedZero x 1)`
under `multivariateGaussian μ₀ (bivarCov σ₁ σ₂ 0)`. -/
theorem map_eval_mleTwoBoundedZero {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (μ₀ : EuclideanSpace ℝ (Fin 2)) :
    (multivariateGaussian μ₀ (bivarCov σ₁ σ₂ 0)).map
        (fun x ↦ (mleTwoBoundedZero x 0, mleTwoBoundedZero x 1)) =
      ((gaussianReal (μ₀ 0) (NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁))).map mleOneDim).prod
        ((gaussianReal (μ₀ 1) (NNReal.mk (σ₂ ^ 2) (sq_nonneg σ₂))).map mleOneDim) := by
  have hm_eval : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) :=
    ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)).measurable
  have hm_prod : Measurable (Prod.map mleOneDim mleOneDim) :=
    measurable_mleOneDim.prodMap measurable_mleOneDim
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (mleTwoBoundedZero x 0, mleTwoBoundedZero x 1)) =
      Prod.map mleOneDim mleOneDim ∘ fun x ↦ (x 0, x 1) := rfl
  rw [hcomp, ← Measure.map_map hm_prod hm_eval,
    map_eval_multivariateGaussian_bivarCov_zero hσ₁ hσ₂ μ₀,
    ← Measure.map_prod_map _ _ measurable_mleOneDim measurable_mleOneDim]

/-- Componentwise mean bias separation at `ρ = 0`: for each coordinate `i : Fin 2`,
`(∫ x, mleTwoBoundedZero x i ∂N₂(μ₀, bivarCov σ₁ σ₂ 0)) - μ₀ i` equals the 1D bias
`meanBias1D (if i = 0 then σ₁ else σ₂) (μ₀ i)`. -/
theorem integral_mleTwoBoundedZero_sub_eq_meanBias1D {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (μ₀ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (∫ x, mleTwoBoundedZero x i ∂multivariateGaussian μ₀ (bivarCov σ₁ σ₂ 0)) - μ₀ i =
      meanBias1D (if i = 0 then σ₁ else σ₂) (μ₀ i) := by
  set σᵢ : ℝ := if i = 0 then σ₁ else σ₂
  have hσᵢ : 0 < σᵢ := by fin_cases i <;> simpa [σᵢ]
  have hm_coord : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable
  have hint_eq : (∫ x, mleTwoBoundedZero x i ∂multivariateGaussian μ₀ (bivarCov σ₁ σ₂ 0)) =
      ∫ y, mleOneDim y ∂(multivariateGaussian μ₀ (bivarCov σ₁ σ₂ 0)).map (fun x ↦ x i) := by
    rw [integral_map hm_coord.aemeasurable measurable_mleOneDim.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mleTwoBoundedZero_coord x i)
  rw [hint_eq, map_coord_multivariateGaussian_bivarCov_zero hσ₁ hσ₂ μ₀ i]
  exact integral_mleOneDim_sub_eq_meanBias1D hσᵢ (μ₀ i)

/-- Lower-tail median equality `P(mleTwoBoundedZero X i ≤ μ₀ i) = 1 / 2` for each coordinate
`i : Fin 2` when `ρ = 0`, `σ₁ > 0, σ₂ > 0`, and `μ₀ ∈ [0, ∞) × [0, ∞)`. -/
theorem measureReal_mleTwoBoundedZero_le_eq_half {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {μ₀ : EuclideanSpace ℝ (Fin 2)} (hμ₀ : 0 ≤ μ₀ 0) (hμ₁ : 0 ≤ μ₀ 1) (i : Fin 2) :
    (multivariateGaussian μ₀ (bivarCov σ₁ σ₂ 0)).real
      {x | mleTwoBoundedZero x i ≤ μ₀ i} = 1 / 2 := by
  set σᵢ : ℝ := if i = 0 then σ₁ else σ₂
  have hσᵢ : 0 < σᵢ := by fin_cases i <;> simpa [σᵢ]
  have hμᵢ : 0 ≤ μ₀ i := by fin_cases i <;> assumption
  have hm_coord : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable
  have hset : {x : EuclideanSpace ℝ (Fin 2) | mleTwoBoundedZero x i ≤ μ₀ i} =
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ⁻¹' {y : ℝ | mleOneDim y ≤ μ₀ i} := by
    ext x; simp only [mem_ofPred_eq, mem_preimage, mleTwoBoundedZero_coord]
  have hmset : MeasurableSet {y : ℝ | mleOneDim y ≤ μ₀ i} :=
    measurableSet_Iic.preimage measurable_mleOneDim
  rw [hset, ← map_measureReal_apply hm_coord hmset,
    map_coord_multivariateGaussian_bivarCov_zero hσ₁ hσ₂ μ₀ i]
  exact measureReal_mleOneDim_le_eq_half hσᵢ hμᵢ

/-- Componentwise median unbiasedness on `[0, ∞) × [0, ∞)` when `ρ = 0`: for `σ₁ > 0, σ₂ > 0`,
`μ₀ 0 ≥ 0, μ₀ 1 ≥ 0`, and `i : Fin 2`, each coordinate `mleTwoBoundedZero x i` is median unbiased
at `μ₀ i`. -/
theorem medianUnbiased_mleTwoBoundedZero {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {μ₀ : EuclideanSpace ℝ (Fin 2)} (hμ₀ : 0 ≤ μ₀ 0) (hμ₁ : 0 ≤ μ₀ 1) (i : Fin 2) :
    (1 / 2 : ℝ) ≤
        (multivariateGaussian μ₀ (bivarCov σ₁ σ₂ 0)).real
          {x | mleTwoBoundedZero x i ≤ μ₀ i} ∧
      (1 / 2 : ℝ) ≤
        (multivariateGaussian μ₀ (bivarCov σ₁ σ₂ 0)).real
          {x | μ₀ i ≤ mleTwoBoundedZero x i} := by
  set σᵢ : ℝ := if i = 0 then σ₁ else σ₂
  have hσᵢ : 0 < σᵢ := by fin_cases i <;> simpa [σᵢ]
  have hμᵢ : 0 ≤ μ₀ i := by fin_cases i <;> assumption
  have hm_coord : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable
  have hset_ge : {x : EuclideanSpace ℝ (Fin 2) | μ₀ i ≤ mleTwoBoundedZero x i} =
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ⁻¹' {y : ℝ | μ₀ i ≤ mleOneDim y} := by
    ext x; simp only [mem_ofPred_eq, mem_preimage, mleTwoBoundedZero_coord]
  have hmset_ge : MeasurableSet {y : ℝ | μ₀ i ≤ mleOneDim y} :=
    measurableSet_Ici.preimage measurable_mleOneDim
  refine ⟨(measureReal_mleTwoBoundedZero_le_eq_half hσ₁ hσ₂ hμ₀ hμ₁ i).ge, ?_⟩
  rw [hset_ge, ← map_measureReal_apply hm_coord hmset_ge,
    map_coord_multivariateGaussian_bivarCov_zero hσ₁ hσ₂ μ₀ i]
  exact (medianUnbiased_mleOneDim hσᵢ hμᵢ).2

end Papers.arxiv_2610_28235

end
