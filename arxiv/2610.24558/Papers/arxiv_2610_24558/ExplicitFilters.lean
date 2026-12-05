module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Smerlak, "Optimal Trading Filters
   and the Value of Predictive Signals", arXiv:2610.24558 (v1),
   https://arxiv.org/abs/2610.24558v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Defs
public import Papers.arxiv_2610_24558.Basic
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Explicit Stationary Trading Filters and Bessel/Matérn Formulas

Formalizes Section II.C, Section III, and Appendix A.2 of Matteo Smerlak,
*Optimal Trading Filters and the Value of Predictive Signals* (`arXiv:2610.24558v1`).

## Source correspondence

- `\label{eq:signaltransfer}`, `\label{eq:innovations}`: `spectralTransfer`, `positionSpectrum`,
  `spectralValue`, `positionSpectrum_eq_fHat_mul_normSq_transfer`,
  `spectralValue_positionSpectrum_eq`, `spectralValue_even_eq_Ioi`.
- `\label{eq:ou}`, `\label{eq:localbenchmark}`: `ouConditionalForecast`,
  `ouForecastTransform_eq`, `ouForecastTransform_exp_eq`, `ouOptimalValue`, `ouTransfer`,
  `ouTransfer_eq_spectralTransfer`, `localFrictionFactor`, `normSq_localFrictionFactor`,
  `localFrictionFactor_at_I_mul`, `ouLocalTransfer_eq`, `ouLocalValue_eq`.
- `\label{eq:expsymbol}`, `\label{eq:twoema}`: `expImpactSpectrum`,
  `expFrictionFactor`, `expFrictionSymbol_factorization`, `expRates_strict_order`,
  `twoEmaWeight1`, `twoEmaWeight2`, `twoEmaWeights_pos_and_sum_one`,
  `twoEmaTransfer_partial_fractions`.
- `\label{eq:fracfactor}`, `\label{eq:fracsolution}`: `powerLawImpactSpectrum`,
  `powerLawFrictionFactor`, `normSq_powerLawFrictionFactor`, `powerLawFrictionFactor_at_I_mul`,
  `fractionalRateTransfer`, `fractionalPositionTransfer`, `ouPowerLawTransfer_eq`,
  `norm_fractionalRateTransfer`.
- `\label{eq:besselpredictorspectrum}`, `\label{eq:maternquadrature}`: `maternSpectrum`,
  `maternOuterFactor`,
  `maternNormConstSq`, `normSq_maternOuterFactor`, `maternVariance_eq`, `maternLocalProjection`,
  `maternLocalTransfer`, `maternLocalTransfer_eq`, `maternLocalTransfer_zero`,
  `besselImpactSpectrum`, `besselFrictionFactor`, `normSq_besselFrictionFactor`,
  `besselProjectionAuxConst`, `besselProjectionAux`, `besselProjectionAux_eq_eulerIntegral`,
  `besselJointTransfer`, `besselJointTransfer_decomp`, `maternPowerLawScaling_norm`,
  `cutoffExecutionSpectrum`, `cutoffFrictionFactor`, `normSq_cutoffFrictionFactor`,
  `tendsto_cutoffExecutionSpectrum_atTop`, `maternQuadratureKernel`, `maternQuadratureTransfer`,
  `maternQuadratureTransfer_zero`, `maternQuadratureTransfer_succ`, `maternQuadratureTransfer_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_24558

open Filter MeasureTheory Set Topology

/-! ### Private Complex Power and Algebra Helpers -/

private lemma rpow_sq {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : (x ^ y) ^ 2 = x ^ (y * 2) := by
  rw [← Real.rpow_natCast (x ^ y) 2, ← Real.rpow_mul hx]; simp

private lemma norm_cpow_ofReal_exp {z : ℂ} (hz : z ≠ 0) (r : ℝ) : ‖z ^ (r : ℂ)‖ = ‖z‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp]
  simp [Complex.log_re, Real.rpow_def_of_pos (norm_pos_iff.mpr hz), mul_comm]

private lemma norm_sub_I_mul_ofReal (a ω : ℝ) :
    ‖(a : ℂ) - Complex.I * (ω : ℂ)‖ = Real.sqrt (a ^ 2 + ω ^ 2) := by
  symm; rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (norm_nonneg _), ← sq, Complex.sq_norm]
  simp [Complex.normSq_apply]; ring

private lemma sub_I_mul_ofReal_ne_zero {a : ℝ} (ha : a ≠ 0) (ω : ℝ) :
    (a : ℂ) - Complex.I * (ω : ℂ) ≠ 0 :=
  fun h0 ↦ by simpa [ha] using congr_arg Complex.re h0

private lemma add_I_mul_ofReal_ne_zero {a : ℝ} (ha : a ≠ 0) (ω : ℝ) :
    (a : ℂ) + Complex.I * (ω : ℂ) ≠ 0 :=
  fun h0 ↦ by simpa [ha] using congr_arg Complex.re h0

private lemma I_mul_I_mul_ofReal (r : ℝ) : Complex.I * (Complex.I * (r : ℂ)) = -(r : ℂ) := by
  linear_combination (r : ℂ) * Complex.I_mul_I

private lemma cpow_div_ofReal_pos {z : ℂ} (hz : z ≠ 0) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (z / (r : ℂ)) ^ (s : ℂ) = z ^ (s : ℂ) / ((r ^ s : ℝ) : ℂ) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hdiv : z / (r : ℂ) ≠ 0 := div_ne_zero hz hrC
  rw [Complex.cpow_def_of_ne_zero hdiv, Complex.cpow_def_of_ne_zero hz, Complex.ofReal_cpow hr.le,
    Complex.cpow_def_of_ne_zero hrC]
  have hlog : Complex.log (z / (r : ℂ)) = Complex.log z - Complex.log (r : ℂ) := by
    apply Complex.ext
    · simp only [Complex.log_re, Complex.sub_re, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]
      exact Real.log_div (norm_ne_zero_iff.mpr hz) hr.ne'
    · have hsmul : z / (r : ℂ) = ((r⁻¹ : ℝ) : ℂ) * z := by push_cast; ring
      simp only [Complex.log_im, Complex.sub_im, hsmul, Complex.arg_real_mul z (inv_pos.mpr hr),
        Complex.arg_ofReal_of_nonneg hr.le, sub_zero]
  rw [hlog, sub_mul, Complex.exp_sub]

private lemma inv_cpow_eq_cpow_neg {z : ℂ} (hz : z ≠ 0) (s : ℝ) :
    (z ^ (s : ℂ))⁻¹ = z ^ ((-s : ℝ) : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_neg]
  congr 1; push_cast; ring

/-! ### 1. Spectral Transfer Function and Innovations Value -/

/-- Optimal Gaussian Wiener-Hopf frequency response:
`\widehat{k}(\omega) = (\widehat{f}_+(\omega) S_{\alpha,+}(\omega))^{-1}
[S_{\alpha,+}/\widehat{f}_-]_+(\omega)`. -/
@[expose] noncomputable def spectralTransfer (fPlus sAlphaPlus projQ : ℝ → ℂ) (ω : ℝ) : ℂ :=
  projQ ω / (fPlus ω * sAlphaPlus ω)

/-- Power spectral density of the optimal adapted position:
`S_{\pi^\star}(\omega) = \widehat{f}(\omega)^{-1}
|[S_{\alpha,+}/\widehat{f}_-]_+(\omega)|^2`. -/
@[expose] noncomputable def positionSpectrum (fHat : ℝ → ℝ) (projQ : ℝ → ℂ) (ω : ℝ) : ℝ :=
  ‖projQ ω‖ ^ 2 / fHat ω

/-- Optimal adapted net value expressed via the position power spectral density:
`v^\star = \frac{1}{4\pi}\int_{-\infty}^\infty
\widehat{f}(\omega) S_{\pi^\star}(\omega)\,d\omega`. -/
@[expose] noncomputable def spectralValue (fHat sPi : ℝ → ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * ∫ ω : ℝ, fHat ω * sPi ω

/-- Equivalence `S_{\pi^\star}(\omega) = S_\alpha(\omega) |\widehat{k}(\omega)|^2` under outer
factorizations `\widehat{f}(\omega) = |\widehat{f}_+(\omega)|^2` and
`S_\alpha(\omega) = |S_{\alpha,+}(\omega)|^2`. -/
theorem positionSpectrum_eq_fHat_mul_normSq_transfer {fHat sAlpha : ℝ → ℝ}
    {fPlus sAlphaPlus projQ : ℝ → ℂ} {ω : ℝ}
    (hf : fHat ω = ‖fPlus ω‖ ^ 2) (hs : sAlpha ω = ‖sAlphaPlus ω‖ ^ 2)
    (hs_ne : sAlphaPlus ω ≠ 0) :
    positionSpectrum fHat projQ ω =
      sAlpha ω * ‖spectralTransfer fPlus sAlphaPlus projQ ω‖ ^ 2 := by
  have hsnorm : ‖sAlphaPlus ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hs_ne)
  simp only [positionSpectrum, spectralTransfer, hf, hs, norm_div, norm_mul, div_pow, mul_pow]
  field_simp [hsnorm]

/-- Under non-vanishing friction `\widehat{f}(\omega) \ne 0`, the spectral value simplifies to
`v^\star = \frac{1}{4\pi}\int_{-\infty}^\infty
|[S_{\alpha,+}/\widehat{f}_-]_+(\omega)|^2\,d\omega`. -/
theorem spectralValue_positionSpectrum_eq {fHat : ℝ → ℝ} (projQ : ℝ → ℂ)
    (hf : ∀ ω : ℝ, fHat ω ≠ 0) :
    spectralValue fHat (positionSpectrum fHat projQ) =
      (1 / (4 * Real.pi)) * ∫ ω : ℝ, ‖projQ ω‖ ^ 2 := by
  simp only [spectralValue, positionSpectrum]; congr 2; funext ω; exact mul_div_cancel₀ _ (hf ω)

/-- Half-line reduction for even friction and position spectra:
`v^\star = \frac{1}{2\pi}\int_0^\infty \widehat{f}(\omega) S_{\pi^\star}(\omega)\,d\omega`. -/
theorem spectralValue_even_eq_Ioi {fHat sPi : ℝ → ℝ} (hf : Function.Even fHat)
    (hs : Function.Even sPi) :
    spectralValue fHat sPi = (1 / (2 * Real.pi)) * ∫ ω in Ioi (0 : ℝ), fHat ω * sPi ω := by
  have heven : ∀ ω : ℝ, fHat |ω| * sPi |ω| = fHat ω * sPi ω := fun ω ↦ by
    rcases le_total 0 ω with hω | hω
    · rw [abs_of_nonneg hω]
    · rw [abs_of_nonpos hω, hf ω, hs ω]
  have habs := integral_comp_abs (f := fun ω : ℝ ↦ fHat ω * sPi ω)
  simp only [heven] at habs; simp only [spectralValue, habs]; ring

/-! ### 2. Markov / Ornstein-Uhlenbeck Predictors -/

/-- Ornstein-Uhlenbeck conditional forecast:
`(\mathsf{P}\alpha_{\cdot+s})_t = e^{-\theta_s s}\alpha_t` for `s \ge 0`. -/
@[expose] noncomputable def ouConditionalForecast (θ_s s α_t : ℝ) : ℝ :=
  Real.exp (-θ_s * s) * α_t

/-- Laplace forecast transform for an Ornstein-Uhlenbeck predictor: integrating a causal kernel
`h_+(s)` against `(\mathsf{P}\alpha_{\cdot+s})_t` factors out `\alpha_t`. -/
theorem ouForecastTransform_eq (hPlus : ℝ → ℝ) (θ_s α_t : ℝ) :
    (∫ s in Ioi (0 : ℝ), hPlus s * ouConditionalForecast θ_s s α_t) =
      (∫ s in Ioi (0 : ℝ), hPlus s * Real.exp (-θ_s * s)) * α_t := by
  simp only [ouConditionalForecast, ← mul_assoc, integral_mul_const]

/-- Exponential-kernel specialization `\int_0^\infty e^{-b s} e^{-\theta_s s}\alpha_t\,ds =
(\theta_s + b)^{-1}\alpha_t` for `\theta_s + b > 0`. -/
theorem ouForecastTransform_exp_eq {θ_s b : ℝ} (hθb : 0 < θ_s + b) (α_t : ℝ) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-b * s) * ouConditionalForecast θ_s s α_t) =
      (θ_s + b)⁻¹ * α_t := by
  rw [ouForecastTransform_eq]
  have h1 := integral_exp_neg_mul_rpow (p := 1) (b := θ_s + b) zero_lt_one hθb
  norm_num [Real.rpow_neg_one] at h1
  have hfun : (fun s : ℝ ↦ Real.exp (-b * s) * Real.exp (-θ_s * s)) =
      fun s : ℝ ↦ Real.exp ((-b + -θ_s) * s) := funext fun s ↦ by rw [← Real.exp_add, add_mul]
  rw [hfun, h1]

/-- Optimal net value for an Ornstein-Uhlenbeck predictor:
`v^\star(\theta_s) = \frac{s_\alpha^2}{2\widehat{f}_+(i\theta_s)^2}`. -/
@[expose] noncomputable def ouOptimalValue (sAlphaSq fPlusAtIθ : ℝ) : ℝ :=
  sAlphaSq / (2 * fPlusAtIθ ^ 2)

/-- Frequency response for an Ornstein-Uhlenbeck predictor:
`\widehat{k}(\omega) = [\widehat{f}_+(i\theta_s)\widehat{f}_+(\omega)]^{-1}`. -/
@[expose] noncomputable def ouTransfer (fPlus : ℂ → ℂ) (θ_s ω : ℝ) : ℂ :=
  (fPlus (Complex.I * (θ_s : ℂ)) * fPlus (ω : ℂ))⁻¹

/-- Specialization of `spectralTransfer` to an Ornstein-Uhlenbeck
predictor with causal projection
`\widehat{q}(\omega) = S_{\alpha,+}(\omega)/\widehat{f}_+(i\theta_s)`. -/
theorem ouTransfer_eq_spectralTransfer (fPlus : ℂ → ℂ) {sAlphaPlus : ℝ → ℂ} {θ_s ω : ℝ}
    (hs : sAlphaPlus ω ≠ 0) :
    spectralTransfer (fun x ↦ fPlus (x : ℂ)) sAlphaPlus
      (fun x ↦ sAlphaPlus x / fPlus (Complex.I * (θ_s : ℂ))) ω = ouTransfer fPlus θ_s ω := by
  simp only [spectralTransfer, ouTransfer]; field_simp [hs]

/-! ### 3. Gârleanu-Pedersen Target Portfolios -/

/-- Causal outer factor `\widehat{f}_+(z) = \sqrt{\eta}(b - iz)` for instantaneous execution
costs and inventory penalty. -/
@[expose] noncomputable def localFrictionFactor (η b : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt η : ℂ) * ((b : ℂ) - Complex.I * z)

/-- Outer factorization identity `|\widehat{f}_+(\omega)|^2 = \lambda + \eta\omega^2` for
`b = \sqrt{\lambda/\eta}`. -/
theorem normSq_localFrictionFactor {l η : ℝ} (hη : 0 < η) (hl : 0 ≤ l) (ω : ℝ) :
    ‖localFrictionFactor η (Real.sqrt (l / η)) (ω : ℂ)‖ ^ 2 =
      frictionSymbol l 0 (fun _ ↦ η) ω := by
  rw [localFrictionFactor, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hη.le, norm_sub_I_mul_ofReal, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (div_nonneg hl hη.le), frictionSymbol_def]
  field_simp [hη.ne']; ring

/-- Evaluation `\widehat{f}_+(i\theta_s) = \sqrt{\eta}(b + \theta_s)`. -/
theorem localFrictionFactor_at_I_mul (η b θ_s : ℝ) :
    localFrictionFactor η b (Complex.I * (θ_s : ℂ)) = ((Real.sqrt η * (b + θ_s) : ℝ) : ℂ) := by
  simp only [localFrictionFactor, I_mul_I_mul_ofReal, Complex.ofReal_mul, Complex.ofReal_add]; ring

/-- Single-EMA frequency response `\widehat{k}(\omega) = [\eta(\theta_s + b)(b - i\omega)]^{-1}`. -/
theorem ouLocalTransfer_eq {η : ℝ} (hη : 0 ≤ η) (b θ_s ω : ℝ) :
    ouTransfer (localFrictionFactor η b) θ_s ω =
      (((η * (θ_s + b) : ℝ) : ℂ) * ((b : ℂ) - Complex.I * (ω : ℂ)))⁻¹ := by
  rw [ouTransfer, localFrictionFactor_at_I_mul, localFrictionFactor]
  have hsq : (Real.sqrt η : ℂ) * (Real.sqrt η : ℂ) = (η : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hη
  congr 1; push_cast
  calc _ = ((Real.sqrt η : ℂ) * (Real.sqrt η : ℂ)) * ((θ_s : ℂ) + (b : ℂ)) *
          ((b : ℂ) - Complex.I * (ω : ℂ)) := by ring
    _ = (η : ℂ) * ((θ_s : ℂ) + (b : ℂ)) * ((b : ℂ) - Complex.I * (ω : ℂ)) := by rw [hsq]

/-- Single-EMA optimal net value `v^\star = \frac{s_\alpha^2}{2\eta(\theta_s + b)^2}`. -/
theorem ouLocalValue_eq {η : ℝ} (hη : 0 ≤ η) (sAlphaSq b θ_s : ℝ) :
    ouOptimalValue sAlphaSq (Real.sqrt η * (b + θ_s)) = sAlphaSq / (2 * η * (θ_s + b) ^ 2) := by
  simp only [ouOptimalValue, mul_pow, Real.sq_sqrt hη]; ring

/-- Impact spectrum `\widehat{g}(\omega) = \eta + \gamma / (\theta_m^2 + \omega^2)` for
instantaneous execution cost plus exponentially relaxing impact. -/
@[expose] noncomputable def expImpactSpectrum (η γ θ_m ω : ℝ) : ℝ :=
  η + γ / (θ_m ^ 2 + ω ^ 2)

/-- Causal spectral factor
`\widehat{f}_+(z) = \sqrt{\eta}\frac{(b_1 - iz)(b_2 - iz)}{\theta_m - iz}`
for exponential transient impact. -/
@[expose] noncomputable def expFrictionFactor (η θ_m b₁ b₂ : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt η : ℂ) *
    (((b₁ : ℂ) - Complex.I * z) * ((b₂ : ℂ) - Complex.I * z) / ((θ_m : ℂ) - Complex.I * z))

/-- Rational factorization of the exponential-impact friction symbol and outer factor identity
`\widehat{f}(\omega) = \eta\frac{(b_1^2+\omega^2)(b_2^2+\omega^2)}{\theta_m^2+\omega^2} =
|\widehat{f}_+(\omega)|^2`. -/
theorem expFrictionSymbol_factorization {l η γ θ_m b₁ b₂ : ℝ} (hη : 0 < η) (hθ : 0 < θ_m)
    (hsum : b₁ ^ 2 + b₂ ^ 2 = θ_m ^ 2 + (l + γ) / η)
    (hprod : b₁ ^ 2 * b₂ ^ 2 = l * θ_m ^ 2 / η) (ω : ℝ) :
    frictionSymbol l 0 (expImpactSpectrum η γ θ_m) ω =
      η * ((b₁ ^ 2 + ω ^ 2) * (b₂ ^ 2 + ω ^ 2) / (θ_m ^ 2 + ω ^ 2)) ∧
    ‖expFrictionFactor η θ_m b₁ b₂ (ω : ℂ)‖ ^ 2 =
      frictionSymbol l 0 (expImpactSpectrum η γ θ_m) ω := by
  have hden : θ_m ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have hrat : frictionSymbol l 0 (expImpactSpectrum η γ θ_m) ω =
      η * ((b₁ ^ 2 + ω ^ 2) * (b₂ ^ 2 + ω ^ 2) / (θ_m ^ 2 + ω ^ 2)) := by
    simp only [frictionSymbol_def, expImpactSpectrum, zero_pow (by decide : 2 ≠ 0), zero_add]
    rw [show (b₁ ^ 2 + ω ^ 2) * (b₂ ^ 2 + ω ^ 2) =
        ω ^ 4 + (b₁ ^ 2 + b₂ ^ 2) * ω ^ 2 + b₁ ^ 2 * b₂ ^ 2 by ring, hsum, hprod]
    field_simp [hη.ne', hden]; ring
  refine ⟨hrat, ?_⟩
  rw [hrat, expFrictionFactor, norm_mul, norm_div, norm_mul, mul_pow, div_pow, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hη.le, norm_sub_I_mul_ofReal,
    norm_sub_I_mul_ofReal, norm_sub_I_mul_ofReal, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

/-- Strict interlacing `0 < b_1 < \theta_m < b_2` of the two-EMA characteristic rates. -/
theorem expRates_strict_order {l η γ θ_m b₁ b₂ : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hθ : 0 < θ_m) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hle : b₁ ≤ b₂)
    (hsum : b₁ ^ 2 + b₂ ^ 2 = θ_m ^ 2 + (l + γ) / η)
    (hprod : b₁ ^ 2 * b₂ ^ 2 = l * θ_m ^ 2 / η) :
    0 < b₁ ∧ b₁ < θ_m ∧ θ_m < b₂ := by
  have hid : (θ_m ^ 2 - b₁ ^ 2) * (b₂ ^ 2 - θ_m ^ 2) = γ * θ_m ^ 2 / η := by
    rw [show (θ_m ^ 2 - b₁ ^ 2) * (b₂ ^ 2 - θ_m ^ 2) =
        θ_m ^ 2 * (b₁ ^ 2 + b₂ ^ 2) - θ_m ^ 4 - b₁ ^ 2 * b₂ ^ 2 by ring, hsum, hprod]
    field_simp [hη.ne']; ring
  have hpos : 0 < (θ_m ^ 2 - b₁ ^ 2) * (b₂ ^ 2 - θ_m ^ 2) := by rw [hid]; positivity
  have hsq_le : b₁ ^ 2 ≤ b₂ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hb₁, abs_of_pos hb₂])
  have h1 : b₁ ^ 2 < θ_m ^ 2 := by
    by_contra hcon; push Not at hcon
    have h2 : b₂ ^ 2 - θ_m ^ 2 ≤ 0 := by nlinarith
    nlinarith
  have h2 : θ_m ^ 2 < b₂ ^ 2 := by nlinarith
  exact ⟨hb₁, by nlinarith, by nlinarith⟩

/-- First convex weight `w_1 = \frac{\theta_m - b_1}{b_2 - b_1}`. -/
@[expose] noncomputable def twoEmaWeight1 (θ_m b₁ b₂ : ℝ) : ℝ :=
  (θ_m - b₁) / (b₂ - b₁)

/-- Second convex weight `w_2 = \frac{b_2 - \theta_m}{b_2 - b_1}`. -/
@[expose] noncomputable def twoEmaWeight2 (θ_m b₁ b₂ : ℝ) : ℝ :=
  (b₂ - θ_m) / (b₂ - b₁)

/-- Positivity and unit-sum property `w_1 > 0, w_2 > 0, w_1 + w_2 = 1` when
`b_1 < \theta_m < b_2`. -/
theorem twoEmaWeights_pos_and_sum_one {θ_m b₁ b₂ : ℝ} (hb₁ : b₁ < θ_m) (hb₂ : θ_m < b₂) :
    0 < twoEmaWeight1 θ_m b₁ b₂ ∧ 0 < twoEmaWeight2 θ_m b₁ b₂ ∧
      twoEmaWeight1 θ_m b₁ b₂ + twoEmaWeight2 θ_m b₁ b₂ = 1 := by
  have hdiff : 0 < b₂ - b₁ := by linarith
  refine ⟨div_pos (by linarith) hdiff, div_pos (by linarith) hdiff, ?_⟩
  simp only [twoEmaWeight1, twoEmaWeight2]; field_simp [hdiff.ne']; ring

/-- Frequency-domain partial-fraction decomposition for the Gârleanu-Pedersen two-EMA filter:
`\widehat{k}(\omega) = \frac{\theta_s+\theta_m}{\eta(\theta_s+b_1)(\theta_s+b_2)}
\left[\frac{w_1}{b_1 - i\omega} + \frac{w_2}{b_2 - i\omega}\right]`. -/
theorem twoEmaTransfer_partial_fractions {η θ_m θ_s b₁ b₂ : ℝ} (hη : 0 < η) (hθm : 0 < θ_m)
    (hθs : 0 < θ_s) (hb₁pos : 0 < b₁) (hb₁ : b₁ < θ_m) (hb₂ : θ_m < b₂) (ω : ℝ) :
    ouTransfer (expFrictionFactor η θ_m b₁ b₂) θ_s ω =
      (((θ_s + θ_m) / (η * (θ_s + b₁) * (θ_s + b₂)) : ℝ) : ℂ) *
        ((twoEmaWeight1 θ_m b₁ b₂ : ℂ) / ((b₁ : ℂ) - Complex.I * (ω : ℂ)) +
          (twoEmaWeight2 θ_m b₁ b₂ : ℂ) / ((b₂ : ℂ) - Complex.I * (ω : ℂ))) := by
  have hb₂pos : 0 < b₂ := by linarith
  have hden1 : (b₁ : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := sub_I_mul_ofReal_ne_zero hb₁pos.ne' ω
  have hden2 : (b₂ : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := sub_I_mul_ofReal_ne_zero hb₂pos.ne' ω
  have hdenm : (θ_m : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := sub_I_mul_ofReal_ne_zero hθm.ne' ω
  have hsq : (Real.sqrt η : ℂ) * (Real.sqrt η : ℂ) = (η : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hη.le
  have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have hsb1 : (θ_s : ℂ) + (b₁ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : θ_s + b₁ ≠ 0)
  have hsb2 : (θ_s : ℂ) + (b₂ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : θ_s + b₂ ≠ 0)
  have hdiffC : (b₂ : ℂ) - (b₁ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : b₂ - b₁ ≠ 0)
  have hpart1 : (expFrictionFactor η θ_m b₁ b₂ (Complex.I * (θ_s : ℂ)))⁻¹ =
      (Real.sqrt η : ℂ)⁻¹ *
        (((θ_s : ℂ) + (θ_m : ℂ)) / (((θ_s : ℂ) + (b₁ : ℂ)) * ((θ_s : ℂ) + (b₂ : ℂ)))) := by
    simp only [expFrictionFactor, I_mul_I_mul_ofReal, mul_inv, inv_div]; congr 2 <;> ring
  have hpart2 : (expFrictionFactor η θ_m b₁ b₂ (ω : ℂ))⁻¹ =
      (Real.sqrt η : ℂ)⁻¹ *
        ((twoEmaWeight1 θ_m b₁ b₂ : ℂ) / ((b₁ : ℂ) - Complex.I * (ω : ℂ)) +
          (twoEmaWeight2 θ_m b₁ b₂ : ℂ) / ((b₂ : ℂ) - Complex.I * (ω : ℂ))) := by
    simp only [expFrictionFactor, twoEmaWeight1, twoEmaWeight2, mul_inv, inv_div]
    push_cast; congr 1; field_simp [hden1, hden2, hdenm, hdiffC]; ring
  rw [ouTransfer, mul_inv, hpart1, hpart2]; push_cast
  rw [mul_mul_mul_comm, ← mul_inv, hsq, ← mul_assoc]; congr 1; field_simp [hηC, hsb1, hsb2]

/-! ### 4. Fractional Trading under Power-Law Impact -/

/-- Power-law execution spectrum `\widehat{g}(\omega) = \gamma |\omega|^{2\nu_m - 2}`. -/
@[expose] noncomputable def powerLawImpactSpectrum (γ ν_m ω : ℝ) : ℝ :=
  γ * |ω| ^ (2 * ν_m - 2)

/-- Causal spectral factor `\widehat{f}_+(z) = \sqrt{\gamma}\frac{\beta - iz}{(-iz)^{1-\nu_m}}`
for power-law price impact. -/
@[expose] noncomputable def powerLawFrictionFactor (γ β ν_m : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt γ : ℂ) * (((β : ℂ) - Complex.I * z) / (-Complex.I * z) ^ ((1 - ν_m : ℝ) : ℂ))

/-- Outer factorization identity `|\widehat{f}_+(\omega)|^2 =
\gamma(\beta^2+\omega^2)|\omega|^{2\nu_m - 2}` for `\omega \ne 0`. -/
theorem normSq_powerLawFrictionFactor {γ : ℝ} (hγ : 0 < γ) (β ν_m : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    ‖powerLawFrictionFactor γ β ν_m (ω : ℂ)‖ ^ 2 =
      frictionSymbol 0 β (powerLawImpactSpectrum γ ν_m) ω := by
  have hIz : -Complex.I * (ω : ℂ) ≠ 0 := by simp [hω, Complex.I_ne_zero]
  rw [powerLawFrictionFactor, norm_mul, norm_div, mul_pow, div_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hγ.le, norm_sub_I_mul_ofReal,
    Real.sq_sqrt (by positivity), norm_cpow_ofReal_exp hIz,
    (by simp : ‖-Complex.I * (ω : ℂ)‖ = |ω|), rpow_sq (abs_nonneg ω),
    frictionSymbol_def, powerLawImpactSpectrum]
  have hinv : ((|ω| ^ ((1 - ν_m) * 2))⁻¹) = |ω| ^ (2 * ν_m - 2) := by
    rw [← Real.rpow_neg (abs_nonneg ω)]; congr 1; ring
  rw [div_eq_mul_inv, hinv, zero_add]; ring

/-- Evaluation `\widehat{f}_+(i\theta_s) = \sqrt{\gamma}\frac{\beta +
\theta_s}{\theta_s^{1-\nu_m}}`. -/
theorem powerLawFrictionFactor_at_I_mul (γ β ν_m : ℝ) {θ_s : ℝ} (hθ : 0 < θ_s) :
    powerLawFrictionFactor γ β ν_m (Complex.I * (θ_s : ℂ)) =
      ((Real.sqrt γ * (β + θ_s) / θ_s ^ (1 - ν_m) : ℝ) : ℂ) := by
  have h1 : -Complex.I * (Complex.I * (θ_s : ℂ)) = (θ_s : ℂ) := by
    rw [neg_mul, I_mul_I_mul_ofReal, neg_neg]
  have h2 : (β : ℂ) - Complex.I * (Complex.I * (θ_s : ℂ)) = ((β + θ_s : ℝ) : ℂ) := by
    rw [I_mul_I_mul_ofReal]; push_cast; ring
  rw [powerLawFrictionFactor, h1, h2, ← Complex.ofReal_cpow hθ.le]; push_cast; ring

/-- Fractional trading-rate frequency response
`\widehat{u}^\star(\omega)/\widehat{\alpha}(\omega) =
\frac{\theta_s^{1-\nu_m}}{\gamma(\theta_s + \beta)} (-i\omega)^{1-\nu_m}`. -/
@[expose] noncomputable def fractionalRateTransfer (γ β θ_s ν_m ω : ℝ) : ℂ :=
  ((θ_s ^ (1 - ν_m) / (γ * (θ_s + β)) : ℝ) : ℂ) *
    (-Complex.I * (ω : ℂ)) ^ ((1 - ν_m : ℝ) : ℂ)

/-- Fractional position frequency response `\widehat{k}(\omega) =
\frac{\theta_s^{1-\nu_m}}{\gamma(\theta_s + \beta)} \frac{(-i\omega)^{1-\nu_m}}{\beta -
i\omega}`. -/
@[expose] noncomputable def fractionalPositionTransfer (γ β θ_s ν_m ω : ℝ) : ℂ :=
  fractionalRateTransfer γ β θ_s ν_m ω / ((β : ℂ) - Complex.I * (ω : ℂ))

/-- Exact OU position filter under power-law impact. -/
theorem ouPowerLawTransfer_eq {γ β θ_s : ℝ} (hγ : 0 < γ) (hθ : 0 < θ_s) (ν_m ω : ℝ) :
    ouTransfer (powerLawFrictionFactor γ β ν_m) θ_s ω =
      fractionalPositionTransfer γ β θ_s ν_m ω := by
  rw [ouTransfer, powerLawFrictionFactor_at_I_mul γ β ν_m hθ, powerLawFrictionFactor,
    fractionalPositionTransfer, fractionalRateTransfer]
  have hsq : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hγ.le
  have hsqrt_inv : (Real.sqrt γ : ℂ)⁻¹ * (Real.sqrt γ : ℂ)⁻¹ = (γ : ℂ)⁻¹ := by rw [← mul_inv, hsq]
  push_cast; simp only [div_eq_mul_inv, mul_inv, inv_inv]
  calc _ = ((Real.sqrt γ : ℂ)⁻¹ * (Real.sqrt γ : ℂ)⁻¹) *
          ((θ_s ^ (1 - ν_m) : ℝ) : ℂ) * ((θ_s : ℂ) + (β : ℂ))⁻¹ *
          (-Complex.I * (ω : ℂ)) ^ (1 - (ν_m : ℂ)) * ((β : ℂ) - Complex.I * (ω : ℂ))⁻¹ := by ring
    _ = ((θ_s ^ (1 - ν_m) : ℝ) : ℂ) * ((γ : ℂ)⁻¹ * ((θ_s : ℂ) + (β : ℂ))⁻¹) *
          (-Complex.I * (ω : ℂ)) ^ (1 - (ν_m : ℂ)) * ((β : ℂ) - Complex.I * (ω : ℂ))⁻¹ := by
          rw [hsqrt_inv]; ring

/-- Gain growth `|\widehat{u}^\star(\omega)/\widehat{\alpha}(\omega)| =
\frac{\theta_s^{1-\nu_m}}{\gamma(\theta_s+\beta)}|\omega|^{1-\nu_m}` of the fractional trading
rate. -/
theorem norm_fractionalRateTransfer {γ β θ_s : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hθ : 0 < θ_s)
    (ν_m : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    ‖fractionalRateTransfer γ β θ_s ν_m ω‖ =
      (θ_s ^ (1 - ν_m) / (γ * (θ_s + β))) * |ω| ^ (1 - ν_m) := by
  have hIz : -Complex.I * (ω : ℂ) ≠ 0 := by simp [hω, Complex.I_ne_zero]
  have hpos : 0 ≤ θ_s ^ (1 - ν_m) / (γ * (θ_s + β)) := by positivity
  rw [fractionalRateTransfer, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos,
    norm_cpow_ofReal_exp hIz]; simp

/-! ### 5. History-Dependent Matérn Predictors and Bessel/Cutoff Markets -/

/-- Stationary Matérn predictor power spectrum:
`S_\alpha(\omega) = a^2(\theta_s^2 + \omega^2)^{\nu_s - 1}`. -/
@[expose] noncomputable def maternSpectrum (a θ_s ν_s ω : ℝ) : ℝ :=
  a ^ 2 * (θ_s ^ 2 + ω ^ 2) ^ (ν_s - 1)

/-- Causal outer spectral factor `S_{\alpha,+}(z) = a(\theta_s - iz)^{\nu_s - 1}` of the Matérn
predictor. -/
@[expose] noncomputable def maternOuterFactor (a θ_s ν_s : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) * ((θ_s : ℂ) - Complex.I * z) ^ ((ν_s - 1 : ℝ) : ℂ)

/-- Squared variance-normalization constant:
`a^2 = \frac{2\sqrt{\pi}\,\Gamma(1 - \nu_s)}{\Gamma(1/2 - \nu_s)}
s_\alpha^2 \theta_s^{1 - 2\nu_s}`. -/
@[expose] noncomputable def maternNormConstSq (sAlphaSq θ_s ν_s : ℝ) : ℝ :=
  (2 * Real.sqrt Real.pi * Real.Gamma (1 - ν_s) / Real.Gamma (1 / 2 - ν_s)) *
    sAlphaSq * θ_s ^ (1 - 2 * ν_s)

/-- Outer factorization identity `|S_{\alpha,+}(\omega)|^2 = S_\alpha(\omega)` for
`\theta_s > 0`. -/
theorem normSq_maternOuterFactor (a : ℝ) {θ_s : ℝ} (hθ : 0 < θ_s) (ν_s ω : ℝ) :
    ‖maternOuterFactor a θ_s ν_s (ω : ℂ)‖ ^ 2 = maternSpectrum a θ_s ν_s ω := by
  have hw : (θ_s : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := sub_I_mul_ofReal_ne_zero hθ.ne' ω
  rw [maternOuterFactor, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    norm_cpow_ofReal_exp hw, norm_sub_I_mul_ofReal, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), rpow_sq (by positivity), maternSpectrum]
  congr 2; ring

/-- Variance normalization `\frac{1}{2\pi}\int_{-\infty}^\infty S_\alpha(\omega)\,d\omega =
s_\alpha^2` for `\theta_s > 0` and `\nu_s < 1/2`. -/
theorem maternVariance_eq {a sAlphaSq θ_s ν_s : ℝ} (hθ : 0 < θ_s) (hν : ν_s < 1 / 2)
    (ha : a ^ 2 = maternNormConstSq sAlphaSq θ_s ν_s) :
    (1 / (2 * Real.pi)) * ∫ ω : ℝ, maternSpectrum a θ_s ν_s ω = sAlphaSq := by
  have hs : 1 / 2 < 1 - ν_s := by linarith
  have hhalf : 0 < 1 / 2 - ν_s := by linarith
  have hscale : (∫ ω : ℝ, (θ_s ^ 2 + ω ^ 2) ^ (ν_s - 1)) =
      θ_s * (θ_s ^ 2) ^ (ν_s - 1) * ∫ x : ℝ, (1 + x ^ 2) ^ (-(1 - ν_s)) := by
    have hcomp := Measure.integral_comp_mul_left (fun ω : ℝ ↦ (θ_s ^ 2 + ω ^ 2) ^ (ν_s - 1)) θ_s
    rw [abs_of_pos (inv_pos.mpr hθ), smul_eq_mul] at hcomp
    have hinv : θ_s * ∫ x : ℝ, (θ_s ^ 2 + (θ_s * x) ^ 2) ^ (ν_s - 1) =
        ∫ ω : ℝ, (θ_s ^ 2 + ω ^ 2) ^ (ν_s - 1) := by
      simpa [← mul_assoc, mul_inv_cancel₀ hθ.ne'] using congr_arg (fun y : ℝ ↦ θ_s * y) hcomp
    have hfun : (fun x : ℝ ↦ (θ_s ^ 2 + (θ_s * x) ^ 2) ^ (ν_s - 1)) =
        fun x : ℝ ↦ (θ_s ^ 2) ^ (ν_s - 1) * (1 + x ^ 2) ^ (-(1 - ν_s)) := funext fun x ↦ by
      rw [show θ_s ^ 2 + (θ_s * x) ^ 2 = θ_s ^ 2 * (1 + x ^ 2) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
      congr 2; ring
    rw [← hinv, hfun, integral_const_mul, mul_assoc]
  have hbeta_gamma : ProbabilityTheory.beta (1 / 2) (1 / 2 - ν_s) =
      Real.Gamma (1 / 2) * Real.Gamma (1 / 2 - ν_s) / Real.Gamma (1 - ν_s) := by
    have h1 := TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num : (0 : ℝ) < 1 / 2) hhalf
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      Real.betaIntegral_eq_gamma_div (by norm_num) hhalf,
      show (1 / 2 : ℝ) + (1 / 2 - ν_s) = 1 - ν_s by ring] at h1
    exact h1.symm
  have hbeta := TauCeti.integral_one_add_sq_rpow hs
  rw [show 1 - ν_s - 1 / 2 = 1 / 2 - ν_s by ring, hbeta_gamma, Real.Gamma_one_half_eq] at hbeta
  have hpow_θ : θ_s * (θ_s ^ 2) ^ (ν_s - 1) = θ_s ^ (2 * ν_s - 1) := by
    conv_lhs => arg 1; rw [← Real.rpow_one θ_s]
    rw [← Real.rpow_two θ_s, ← Real.rpow_mul hθ.le, ← Real.rpow_add hθ]; congr 1; ring
  simp only [maternSpectrum, integral_const_mul, hscale, hbeta, hpow_θ, ha, maternNormConstSq]
  calc _ = ((Real.sqrt Real.pi * Real.sqrt Real.pi) / Real.pi) *
          (Real.Gamma (1 - ν_s) / Real.Gamma (1 - ν_s)) *
          (Real.Gamma (1 / 2 - ν_s) / Real.Gamma (1 / 2 - ν_s)) *
          (θ_s ^ (1 - 2 * ν_s) * θ_s ^ (2 * ν_s - 1)) * sAlphaSq := by ring
    _ = sAlphaSq := by
          rw [Real.mul_self_sqrt Real.pi_pos.le, div_self Real.pi_ne_zero,
            div_self (Real.Gamma_pos_of_pos (by linarith)).ne',
            div_self (Real.Gamma_pos_of_pos hhalf).ne', ← Real.rpow_add hθ,
            show (1 - 2 * ν_s) + (2 * ν_s - 1) = 0 by ring, Real.rpow_zero]; ring

/-- Causal projection
`\widehat{q}(\omega) =
\frac{S_{\alpha,+}(\omega) - S_{\alpha,+}(ib)}{\sqrt{\eta}(b + i\omega)}`
for a Matérn predictor under instantaneous execution costs. -/
@[expose] noncomputable def maternLocalProjection (a θ_s ν_s η b ω : ℝ) : ℂ :=
  (maternOuterFactor a θ_s ν_s (ω : ℂ) - maternOuterFactor a θ_s ν_s (Complex.I * (b : ℂ))) /
    ((Real.sqrt η : ℂ) * ((b : ℂ) + Complex.I * (ω : ℂ)))

/-- Matérn frequency response under instantaneous execution costs:
`\widehat{k}(\omega) = \frac{1 - ((\theta_s - i\omega)/(\theta_s + b))^{1-\nu_s}}
{\eta(b^2 + \omega^2)}`. -/
@[expose] noncomputable def maternLocalTransfer (θ_s ν_s η b ω : ℝ) : ℂ :=
  (1 - (((θ_s : ℂ) - Complex.I * (ω : ℂ)) / ((θ_s + b : ℝ) : ℂ)) ^ ((1 - ν_s : ℝ) : ℂ)) /
    ((η * (b ^ 2 + ω ^ 2) : ℝ) : ℂ)

/-- Derivation of `\label{eq:maternlocaltransfer}` from `spectralTransfer` and
`maternLocalProjection`. -/
theorem maternLocalTransfer_eq {a θ_s η b : ℝ} (ha : a ≠ 0) (hθ : 0 < θ_s) (hη : 0 < η)
    (hb : 0 < b) (ν_s ω : ℝ) :
    spectralTransfer (fun x ↦ localFrictionFactor η b (x : ℂ))
      (fun x ↦ maternOuterFactor a θ_s ν_s (x : ℂ))
      (maternLocalProjection a θ_s ν_s η b) ω =
      maternLocalTransfer θ_s ν_s η b ω := by
  have hw : (θ_s : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := sub_I_mul_ofReal_ne_zero hθ.ne' ω
  have hθb : 0 < θ_s + b := by linarith
  have hθbC : ((θ_s + b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθb.ne'
  have hIb : (θ_s : ℂ) - Complex.I * (Complex.I * (b : ℂ)) = ((θ_s + b : ℝ) : ℂ) := by
    rw [I_mul_I_mul_ofReal]; push_cast; ring
  have hpow_neg (z : ℂ) (hz : z ≠ 0) :
      z ^ ((ν_s - 1 : ℝ) : ℂ) = (z ^ ((1 - ν_s : ℝ) : ℂ))⁻¹ := by
    rw [show ((ν_s - 1 : ℝ) : ℂ) = ((-(1 - ν_s) : ℝ) : ℂ) by congr 1; ring,
      inv_cpow_eq_cpow_neg hz]
  have hpow_ne (z : ℂ) (hz : z ≠ 0) : z ^ ((1 - ν_s : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hz]; exact Complex.exp_ne_zero _
  have hdiv_pow :
      (((θ_s : ℂ) - Complex.I * (ω : ℂ)) / ((θ_s + b : ℝ) : ℂ)) ^ ((1 - ν_s : ℝ) : ℂ) =
      (((θ_s : ℂ) - Complex.I * (ω : ℂ)) ^ ((1 - ν_s : ℝ) : ℂ)) /
        (((θ_s + b : ℝ) : ℂ) ^ ((1 - ν_s : ℝ) : ℂ)) := by
    rw [cpow_div_ofReal_pos hw hθb, Complex.ofReal_cpow hθb.le]
  have hsq : (Real.sqrt η : ℂ) * (Real.sqrt η : ℂ) = (η : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hη.le
  have hnum : ((a : ℂ) * (((θ_s : ℂ) - Complex.I * (ω : ℂ)) ^ ((1 - ν_s : ℝ) : ℂ))⁻¹ -
      (a : ℂ) * (((θ_s + b : ℝ) : ℂ) ^ ((1 - ν_s : ℝ) : ℂ))⁻¹) /
      ((a : ℂ) * (((θ_s : ℂ) - Complex.I * (ω : ℂ)) ^ ((1 - ν_s : ℝ) : ℂ))⁻¹) =
      1 - ((θ_s : ℂ) - Complex.I * (ω : ℂ)) ^ ((1 - ν_s : ℝ) : ℂ) /
        ((θ_s + b : ℝ) : ℂ) ^ ((1 - ν_s : ℝ) : ℂ) := by
    field_simp [Complex.ofReal_ne_zero.mpr ha, hpow_ne _ hw, hpow_ne _ hθbC]
    rw [mul_sub, mul_one_div_cancel (hpow_ne _ hw), mul_one_div]
  simp only [spectralTransfer, localFrictionFactor, maternOuterFactor, maternLocalProjection,
    maternLocalTransfer, hIb, hpow_neg _ hw, hpow_neg _ hθbC, hdiv_pow]
  rw [div_div, show ((Real.sqrt η : ℂ) * ((b : ℂ) + Complex.I * (ω : ℂ))) *
      (((Real.sqrt η : ℂ) * ((b : ℂ) - Complex.I * (ω : ℂ))) *
        ((a : ℂ) * (((θ_s : ℂ) - Complex.I * (ω : ℂ)) ^ ((1 - ν_s : ℝ) : ℂ))⁻¹)) =
      ((η : ℂ) * ((b : ℂ) ^ 2 + (ω : ℂ) ^ 2)) *
        ((a : ℂ) * (((θ_s : ℂ) - Complex.I * (ω : ℂ)) ^ ((1 - ν_s : ℝ) : ℂ))⁻¹) by
    calc _ = ((Real.sqrt η : ℂ) * (Real.sqrt η : ℂ)) *
            ((b : ℂ) ^ 2 - (Complex.I * Complex.I) * (ω : ℂ) ^ 2) *
            ((a : ℂ) * (((θ_s : ℂ) - Complex.I * (ω : ℂ)) ^ ((1 - ν_s : ℝ) : ℂ))⁻¹) := by ring
      _ = _ := by rw [hsq, Complex.I_mul_I]; ring,
    ← div_div, div_right_comm, hnum]; push_cast; rfl

/-- At `\nu_s = 0`, `maternLocalTransfer` reduces to the Ornstein-Uhlenbeck single-EMA filter
`[\eta(\theta_s + b)(b - i\omega)]^{-1}`. -/
theorem maternLocalTransfer_zero {θ_s η b : ℝ} (hθ : 0 < θ_s) (hη : 0 ≤ η) (hb : 0 < b) (ω : ℝ) :
    maternLocalTransfer θ_s 0 η b ω = ouTransfer (localFrictionFactor η b) θ_s ω := by
  rw [maternLocalTransfer, ouLocalTransfer_eq hη]
  have hθb : ((θ_s + b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hden1 : (b : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := sub_I_mul_ofReal_ne_zero hb.ne' ω
  have hden2 : (b : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := add_I_mul_ofReal_ne_zero hb.ne' ω
  have hquad : (b : ℂ) ^ 2 + (ω : ℂ) ^ 2 =
      ((b : ℂ) - Complex.I * (ω : ℂ)) * ((b : ℂ) + Complex.I * (ω : ℂ)) := by
    linear_combination (ω : ℂ) ^ 2 * Complex.I_mul_I
  simp only [sub_zero, Complex.ofReal_one, Complex.cpow_one]
  rw [one_sub_div hθb]; push_cast; rw [hquad]
  by_cases hη0 : η = 0
  · subst hη0; simp
  · have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη0
    field_simp [hθb, hden1, hden2, hηC]; ring

/-- Bessel execution spectrum `\widehat{g}(\omega) = \gamma(\theta_m^2 + \omega^2)^{\nu_m - 1}`. -/
@[expose] noncomputable def besselImpactSpectrum (γ θ_m ν_m ω : ℝ) : ℝ :=
  γ * (θ_m ^ 2 + ω ^ 2) ^ (ν_m - 1)

/-- Causal spectral factor `\widehat{f}_+(z) =
\sqrt{\gamma}\frac{\beta - iz}{(\theta_m - iz)^{1 - \nu_m}}`
for Bessel transient impact. -/
@[expose] noncomputable def besselFrictionFactor (γ β θ_m ν_m : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt γ : ℂ) *
    (((β : ℂ) - Complex.I * z) / ((θ_m : ℂ) - Complex.I * z) ^ ((1 - ν_m : ℝ) : ℂ))

/-- Outer factorization identity `|\widehat{f}_+(\omega)|^2 =
\gamma(\beta^2 + \omega^2)(\theta_m^2 + \omega^2)^{\nu_m - 1}`. -/
theorem normSq_besselFrictionFactor {γ θ_m : ℝ} (hγ : 0 < γ) (hθm : 0 < θ_m)
    (β ν_m ω : ℝ) :
    ‖besselFrictionFactor γ β θ_m ν_m (ω : ℂ)‖ ^ 2 =
      frictionSymbol 0 β (besselImpactSpectrum γ θ_m ν_m) ω := by
  have hw : (θ_m : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := sub_I_mul_ofReal_ne_zero hθm.ne' ω
  rw [besselFrictionFactor, norm_mul, norm_div, mul_pow, div_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hγ.le, norm_sub_I_mul_ofReal,
    Real.sq_sqrt (by positivity), norm_cpow_ofReal_exp hw, norm_sub_I_mul_ofReal,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), rpow_sq (by positivity),
    frictionSymbol_def, besselImpactSpectrum, div_eq_mul_inv, ← Real.rpow_neg (by positivity),
    zero_add, show -((1 / 2 : ℝ) * (1 - ν_m) * 2) = ν_m - 1 by ring]
  ring

/-- Hypergeometric prefactor:
`C = \frac{a\,\Gamma(1 + \nu_m - \nu_s)}
{\Gamma(1 - \nu_s)\Gamma(1 + \nu_m)(\theta_s + \theta_m)^{1 + \nu_m - \nu_s}}`. -/
@[expose] noncomputable def besselProjectionAuxConst (a θ_s θ_m ν_s ν_m : ℝ) : ℝ :=
  a * Real.Gamma (1 + ν_m - ν_s) /
    (Real.Gamma (1 - ν_s) * Real.Gamma (1 + ν_m) * (θ_s + θ_m) ^ (1 + ν_m - ν_s))

/-- Auxiliary forecast transform:
`\widehat{\varphi}(z) = C\,{}_2F_1\!\left(1, 1 + \nu_m - \nu_s; 1 + \nu_m;
\frac{\theta_m + iz}{\theta_s + \theta_m}\right)`. -/
@[expose] noncomputable def besselProjectionAux (a θ_s θ_m ν_s ν_m : ℝ) (z : ℂ) : ℂ :=
  (besselProjectionAuxConst a θ_s θ_m ν_s ν_m : ℂ) *
    ordinaryHypergeometric (1 : ℂ) ((1 + ν_m - ν_s : ℝ) : ℂ) ((1 + ν_m : ℝ) : ℂ)
      (((θ_m : ℂ) + Complex.I * z) / ((θ_s + θ_m : ℝ) : ℂ))

/-- Euler Beta integral representation of `besselProjectionAux` inside the unit disk
`\|(\theta_m + iz)/(\theta_s + \theta_m)\| < 1`. -/
theorem besselProjectionAux_eq_eulerIntegral {a θ_s θ_m ν_s ν_m : ℝ} (hθs : 0 < θ_s)
    (hθm : 0 < θ_m) (hνs : ν_s < 1 / 2) (hνm : 0 < ν_m) {z : ℂ}
    (hz : ‖((θ_m : ℂ) + Complex.I * z) / ((θ_s + θ_m : ℝ) : ℂ)‖ < 1) :
    besselProjectionAux a θ_s θ_m ν_s ν_m z =
      ((a * Real.Gamma (1 + ν_m - ν_s) /
        (Real.Gamma (1 - ν_s) * Real.Gamma ν_m * (θ_s + θ_m) ^ (1 + ν_m - ν_s)) : ℝ) : ℂ) *
        ∫ t in Ioo (0 : ℝ) 1,
          ((1 - t : ℝ) : ℂ) ^ ((ν_m - 1 : ℝ) : ℂ) *
            (1 - (t : ℂ) * (((θ_m : ℂ) + Complex.I * z) / ((θ_s + θ_m : ℝ) : ℂ))) ^
              (-(1 + ν_m - ν_s : ℝ) : ℂ) := by
  rw [besselProjectionAux, ordinaryHypergeometric_symm,
    Complex.ordinaryHypergeometric_eq_gamma_mul_betaIntegral hz (by simp) (by simp [hνm])]
  have hΓm : Complex.Gamma ((1 + ν_m : ℝ) : ℂ) = (ν_m : ℂ) * Complex.Gamma (ν_m : ℂ) := by
    simpa [add_comm] using Complex.Gamma_add_one (ν_m : ℂ) (Complex.ofReal_ne_zero.mpr hνm.ne')
  have hΓs_pos : 0 < 1 - ν_s := by linarith
  have hθsm_pos : 0 < θ_s + θ_m := by linarith
  rw [show ((1 + ν_m : ℝ) : ℂ) - 1 = (ν_m : ℂ) by push_cast; ring,
    show -((1 + ν_m - ν_s : ℝ) : ℂ) = (-(1 + ν_m - ν_s : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_one, hΓm, ← mul_assoc]
  have hpref : (besselProjectionAuxConst a θ_s θ_m ν_s ν_m : ℂ) *
      ((ν_m : ℂ) * Complex.Gamma (ν_m : ℂ) / (1 * Complex.Gamma (ν_m : ℂ))) =
      ((a * Real.Gamma (1 + ν_m - ν_s) /
        (Real.Gamma (1 - ν_s) * Real.Gamma ν_m * (θ_s + θ_m) ^ (1 + ν_m - ν_s)) : ℝ) : ℂ) := by
    simp only [besselProjectionAuxConst]; push_cast
    rw [← Complex.Gamma_ofReal (1 + ν_m), hΓm, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
      ← Complex.Gamma_ofReal]
    field_simp [(Complex.Gamma_ne_zero_of_re_pos (by simp [hνm] : 0 < (ν_m : ℂ).re)),
      (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hΓs_pos).ne'),
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hθsm_pos (1 + ν_m - ν_s)).ne'),
      (Complex.ofReal_ne_zero.mpr hνm.ne')]
  rw [hpref]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [sub_self, Complex.cpow_zero, one_mul]; push_cast; rfl

/-- Joint Matérn-Bessel optimal frequency response:
`\widehat{k}(\omega) =
\frac{(\theta_m - i\omega)^{1 - \nu_m}}{\gamma(\beta^2 + \omega^2) S_{\alpha,+}(\omega)}
[(\theta_m + i\omega)\widehat{\varphi}(\omega) - (\theta_m - \beta)\widehat{\varphi}(i\beta)]`. -/
@[expose] noncomputable def besselJointTransfer (a γ β θ_s θ_m ν_s ν_m ω : ℝ) : ℂ :=
  (((θ_m : ℂ) - Complex.I * (ω : ℂ)) ^ ((1 - ν_m : ℝ) : ℂ) /
    ((γ * (β ^ 2 + ω ^ 2) : ℝ) : ℂ) / maternOuterFactor a θ_s ν_s (ω : ℂ)) *
    (((θ_m : ℂ) + Complex.I * (ω : ℂ)) * besselProjectionAux a θ_s θ_m ν_s ν_m (ω : ℂ) -
      ((θ_m - β : ℝ) : ℂ) * besselProjectionAux a θ_s θ_m ν_s ν_m (Complex.I * (β : ℂ)))

/-- Causal projection decomposition showing `besselJointTransfer`
equals `spectralTransfer` applied to `\widehat{q}(\omega) = \frac{1}{\sqrt{\gamma}}
\left[\widehat{\varphi}(\omega) + \frac{\theta_m - \beta}{\beta + i\omega}
(\widehat{\varphi}(\omega) - \widehat{\varphi}(i\beta))\right]`. -/
theorem besselJointTransfer_decomp {a γ β θ_s θ_m : ℝ} (ha : a ≠ 0) (hγ : 0 < γ) (hβ : 0 < β)
    (hθs : 0 < θ_s) (hθm : 0 < θ_m) (ν_s ν_m ω : ℝ) :
    besselJointTransfer a γ β θ_s θ_m ν_s ν_m ω =
      spectralTransfer (fun x ↦ besselFrictionFactor γ β θ_m ν_m (x : ℂ))
        (fun x ↦ maternOuterFactor a θ_s ν_s (x : ℂ))
        (fun x ↦ ((Real.sqrt γ : ℂ))⁻¹ *
          (besselProjectionAux a θ_s θ_m ν_s ν_m (x : ℂ) +
            (((θ_m - β : ℝ) : ℂ) / ((β : ℂ) + Complex.I * (x : ℂ))) *
              (besselProjectionAux a θ_s θ_m ν_s ν_m (x : ℂ) -
                besselProjectionAux a θ_s θ_m ν_s ν_m (Complex.I * (β : ℂ))))) ω := by
  have hpow_ne : ((θ_m : ℂ) - Complex.I * (ω : ℂ)) ^ ((1 - ν_m : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (sub_I_mul_ofReal_ne_zero hθm.ne' ω)]
    exact Complex.exp_ne_zero _
  have hs_ne : maternOuterFactor a θ_s ν_s (ω : ℂ) ≠ 0 := by
    rw [maternOuterFactor, Complex.cpow_def_of_ne_zero (sub_I_mul_ofReal_ne_zero hθs.ne' ω)]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) (Complex.exp_ne_zero _)
  have hsq : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hγ.le
  simp only [besselJointTransfer, spectralTransfer, besselFrictionFactor]
  push_cast
  rw [← hsq, show (β : ℂ) ^ 2 + (ω : ℂ) ^ 2 =
    ((β : ℂ) - Complex.I * (ω : ℂ)) * ((β : ℂ) + Complex.I * (ω : ℂ)) by
      linear_combination (ω : ℂ) ^ 2 * Complex.I_mul_I]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hγ),
    sub_I_mul_ofReal_ne_zero hβ.ne' ω, add_I_mul_ofReal_ne_zero hβ.ne' ω, hpow_ne, hs_ne]; ring

/-- Power-law asymptotic scaling: exact modulus formula for
`spectralTransfer` under power-law impact and Matérn predictor, separating the intermediate
`|\omega|^{-\nu_m}` and high-frequency `|\omega|^{-(\nu_m + \nu_s)}` regimes. -/
theorem maternPowerLawScaling_norm {a γ β θ_s : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hβ : 0 < β)
    (hθs : 0 < θ_s) (ν_s ν_m : ℝ) (projQ : ℝ → ℂ) {ω : ℝ} (hω : ω ≠ 0) :
    ‖spectralTransfer (fun x ↦ powerLawFrictionFactor γ β ν_m (x : ℂ))
      (fun x ↦ maternOuterFactor a θ_s ν_s (x : ℂ)) projQ ω‖ =
      ‖projQ ω‖ / (a * Real.sqrt γ) *
        (|ω| ^ (1 - ν_m) /
          (Real.sqrt (β ^ 2 + ω ^ 2) * (θ_s ^ 2 + ω ^ 2) ^ ((ν_s - 1) / 2))) := by
  have hpos2 : 0 < γ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hγ _
  simp only [spectralTransfer, powerLawFrictionFactor, maternOuterFactor,
    norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha, norm_sub_I_mul_ofReal,
    norm_cpow_ofReal_exp (by simp [hω, Complex.I_ne_zero] : -Complex.I * (ω : ℂ) ≠ 0),
    norm_cpow_ofReal_exp (sub_I_mul_ofReal_ne_zero hθs.ne' ω),
    Real.sqrt_eq_rpow, abs_of_pos hpos2]
  rw [← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (ν_s - 1) = (ν_s - 1) / 2 by ring]
  field_simp [ha.ne', hpos2.ne', (Real.rpow_pos_of_pos (abs_pos.mpr hω) (1 - ν_m)).ne',
    (Real.rpow_pos_of_pos (by positivity : 0 < β ^ 2 + ω ^ 2) (1 / 2)).ne',
    (Real.rpow_pos_of_pos (by positivity : 0 < θ_s ^ 2 + ω ^ 2) ((ν_s - 1) / 2)).ne']

/-- Regularized execution spectrum with ultraviolet cutoff `\Omega`:
`\widehat{g}(\omega) =
\eta\left(\frac{\Omega^2 + \omega^2}{\theta_m^2 + \omega^2}\right)^{1 - \nu_m}`. -/
@[expose] noncomputable def cutoffExecutionSpectrum (η Ω θ_m ν_m ω : ℝ) : ℝ :=
  η * ((Ω ^ 2 + ω ^ 2) / (θ_m ^ 2 + ω ^ 2)) ^ (1 - ν_m)

/-- Causal spectral factor with ultraviolet cutoff `\Omega`:
`\widehat{f}_+(z) =
\sqrt{\eta}(\beta - iz)\left(\frac{\Omega - iz}{\theta_m - iz}\right)^{1 - \nu_m}`. -/
@[expose] noncomputable def cutoffFrictionFactor (η β Ω θ_m ν_m : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt η : ℂ) * ((β : ℂ) - Complex.I * z) *
    (((Ω : ℂ) - Complex.I * z) / ((θ_m : ℂ) - Complex.I * z)) ^ ((1 - ν_m : ℝ) : ℂ)

/-- Outer factorization identity `|\widehat{f}_+(\omega)|^2 =
(\beta^2 + \omega^2)\widehat{g}(\omega)` for the cutoff execution model. -/
theorem normSq_cutoffFrictionFactor {η Ω θ_m : ℝ} (hη : 0 < η) (hΩ : 0 < Ω) (hθm : 0 < θ_m)
    (β ν_m ω : ℝ) :
    ‖cutoffFrictionFactor η β Ω θ_m ν_m (ω : ℂ)‖ ^ 2 =
      frictionSymbol 0 β (cutoffExecutionSpectrum η Ω θ_m ν_m) ω := by
  have hdiv : ((Ω : ℂ) - Complex.I * (ω : ℂ)) / ((θ_m : ℂ) - Complex.I * (ω : ℂ)) ≠ 0 :=
    div_ne_zero (sub_I_mul_ofReal_ne_zero hΩ.ne' ω) (sub_I_mul_ofReal_ne_zero hθm.ne' ω)
  rw [cutoffFrictionFactor, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hη.le, norm_sub_I_mul_ofReal,
    Real.sq_sqrt (by positivity), norm_cpow_ofReal_exp hdiv, norm_div, norm_sub_I_mul_ofReal,
    norm_sub_I_mul_ofReal, ← Real.sqrt_div (by positivity), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), rpow_sq (by positivity),
    frictionSymbol_def, cutoffExecutionSpectrum,
    show (1 / 2 : ℝ) * (1 - ν_m) * 2 = 1 - ν_m by ring, zero_add]
  ring

/-- High-frequency limit `\lim_{\omega \to \infty} \widehat{g}(\omega) = \eta` of the cutoff
execution spectrum. -/
theorem tendsto_cutoffExecutionSpectrum_atTop (η Ω θ_m ν_m : ℝ) :
    Tendsto (cutoffExecutionSpectrum η Ω θ_m ν_m) atTop (𝓝 η) := by
  have hratio : Tendsto (fun ω : ℝ ↦ (Ω ^ 2 + ω ^ 2) / (θ_m ^ 2 + ω ^ 2)) atTop (𝓝 1) := by
    have hpow : Tendsto (fun ω : ℝ ↦ (ω ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have h1 : Tendsto (fun ω : ℝ ↦ Ω ^ 2 * (ω ^ 2)⁻¹ + 1) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.mul hpow).add tendsto_const_nhds
    have h2 : Tendsto (fun ω : ℝ ↦ θ_m ^ 2 * (ω ^ 2)⁻¹ + 1) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.mul hpow).add tendsto_const_nhds
    refine ((div_one (1 : ℝ)) ▸ h1.div h2 one_ne_zero).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
    simp only [Pi.div_apply]; field_simp [pow_ne_zero 2 hω.ne']
  have hcont : ContinuousAt (fun x : ℝ ↦ η * x ^ (1 - ν_m)) 1 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 1 (1 - ν_m) (Or.inl one_ne_zero))
  have hlim : Tendsto ((fun x : ℝ ↦ η * x ^ (1 - ν_m)) ∘
      fun ω : ℝ ↦ (Ω ^ 2 + ω ^ 2) / (θ_m ^ 2 + ω ^ 2)) atTop (𝓝 η) := by
    simpa using hcont.tendsto.comp hratio
  exact hlim.congr fun _ ↦ rfl

/-- Imaginary-axis resolvent kernel `H_\omega(r) = [\widehat{f}_+(ir)(r - i\omega)]^{-1}` used in
the `n`-fold integrated-by-parts Matérn quadrature formula. -/
@[expose] noncomputable def maternQuadratureKernel (fPlus : ℂ → ℂ) (ω r : ℝ) : ℂ :=
  (fPlus (Complex.I * (r : ℂ)) * ((r : ℂ) - Complex.I * (ω : ℂ)))⁻¹

/-- General `n`-th-order Matérn quadrature transfer integral:
`\frac{(-1)^n(\theta_s - i\omega)^{1 - \nu_s}}
  {\widehat{f}_+(\omega)\Gamma(1 - \nu_s)\Gamma(n + \nu_s)}
\int_{\theta_s}^\infty (r - \theta_s)^{n + \nu_s - 1} H_\omega^{(n)}(r)\,dr`. -/
@[expose] noncomputable def maternQuadratureTransfer (fPlus : ℂ → ℂ) (θ_s ν_s : ℝ)
    (n : ℕ) (ω : ℝ) : ℂ :=
  ((-1 : ℂ) ^ n * ((θ_s : ℂ) - Complex.I * (ω : ℂ)) ^ ((1 - ν_s : ℝ) : ℂ)) /
      (fPlus (ω : ℂ) * (Real.Gamma (1 - ν_s) : ℂ) * (Real.Gamma ((n : ℝ) + ν_s) : ℂ)) *
    ∫ r in Set.Ioi θ_s, (((r - θ_s) ^ ((n : ℝ) + ν_s - 1) : ℝ) : ℂ) *
      iteratedDeriv n (maternQuadratureKernel fPlus ω) r

/-- Base `n = 0` specialization of `maternQuadratureTransfer` (`0 < \nu_s < 1/2`). -/
theorem maternQuadratureTransfer_zero (fPlus : ℂ → ℂ) (θ_s ν_s ω : ℝ) :
    maternQuadratureTransfer fPlus θ_s ν_s 0 ω =
      (((θ_s : ℂ) - Complex.I * (ω : ℂ)) ^ ((1 - ν_s : ℝ) : ℂ)) /
          (fPlus (ω : ℂ) * (Real.Gamma (1 - ν_s) : ℂ) * (Real.Gamma ν_s : ℂ)) *
        ∫ r in Set.Ioi θ_s, (((r - θ_s) ^ (ν_s - 1) : ℝ) : ℂ) *
          maternQuadratureKernel fPlus ω r := by
  simp [maternQuadratureTransfer, iteratedDeriv_zero]

/-- Inductive integration-by-parts step shifting the order `n` to `n + 1` in the Matérn
quadrature representation whenever `n + \nu_s > 0`. -/
theorem maternQuadratureTransfer_succ {fPlus : ℂ → ℂ} {θ_s ν_s ω : ℝ} {n : ℕ}
    (hν : 0 < (n : ℝ) + ν_s) (hf : fPlus (ω : ℂ) ≠ 0)
    (hG1 : Real.Gamma (1 - ν_s) ≠ 0) (hGn : Real.Gamma ((n : ℝ) + ν_s) ≠ 0)
    (hdiff_n : DifferentiableOn ℝ (iteratedDeriv n (maternQuadratureKernel fPlus ω)) (Set.Ici θ_s))
    (hint_n : IntegrableOn (fun r : ℝ ↦ (((r - θ_s) ^ ((n : ℝ) + ν_s - 1) : ℝ) : ℂ) *
      iteratedDeriv n (maternQuadratureKernel fPlus ω) r) (Set.Ioi θ_s))
    (hint_succ : IntegrableOn (fun r : ℝ ↦ (((r - θ_s) ^ ((n : ℝ) + ν_s) : ℝ) : ℂ) *
      iteratedDeriv (n + 1) (maternQuadratureKernel fPlus ω) r) (Set.Ioi θ_s))
    (htendsto : Tendsto (fun r : ℝ ↦ (((r - θ_s) ^ ((n : ℝ) + ν_s) : ℝ) : ℂ) *
      iteratedDeriv n (maternQuadratureKernel fPlus ω) r) atTop (𝓝 0)) :
    maternQuadratureTransfer fPlus θ_s ν_s (n + 1) ω =
      maternQuadratureTransfer fPlus θ_s ν_s n ω := by
  set H := maternQuadratureKernel fPlus ω
  set p := (n : ℝ) + ν_s
  let F : ℝ → ℂ := fun r ↦ (((r - θ_s) ^ p : ℝ) : ℂ) * iteratedDeriv n H r
  let F' : ℝ → ℂ := fun r ↦
    (p : ℂ) * ((((r - θ_s) ^ (p - 1) : ℝ) : ℂ) * iteratedDeriv n H r) +
      (((r - θ_s) ^ p : ℝ) : ℂ) * iteratedDeriv (n + 1) H r
  have hF0 : F θ_s = 0 := by
    simp [F, sub_self, Real.zero_rpow hν.ne']
  have hcont : ContinuousWithinAt F (Set.Ici θ_s) θ_s := by
    have hpow : Continuous (fun r : ℝ ↦ (((r - θ_s) ^ p : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hν.le).comp
        (continuous_id.sub continuous_const))
    exact hpow.continuousWithinAt.mul (hdiff_n.continuousOn.continuousWithinAt self_mem_Ici)
  have hderiv : ∀ r ∈ Set.Ioi θ_s, HasDerivAt F (F' r) r := fun r hr ↦ by
    have hr_pos : 0 < r - θ_s := sub_pos.mpr hr
    have hp1 : HasDerivAt (fun x : ℝ ↦ (x - θ_s) ^ p) (p * (r - θ_s) ^ (p - 1)) r := by
      simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (Or.inl hr_pos.ne')).comp r
        ((hasDerivAt_id r).sub_const θ_s)
    have hp1c : HasDerivAt (fun x : ℝ ↦ (((x - θ_s) ^ p : ℝ) : ℂ))
        ((p : ℂ) * (((r - θ_s) ^ (p - 1) : ℝ) : ℂ)) r := by
      simpa [Complex.ofReal_mul] using hp1.ofReal_comp
    have hHn : HasDerivAt (iteratedDeriv n H) (iteratedDeriv (n + 1) H r) r := by
      rw [iteratedDeriv_succ]
      exact (hdiff_n.differentiableAt (Ici_mem_nhds hr)).hasDerivAt
    convert hp1c.mul hHn using 1
    dsimp [F']; ring
  have hint_F' : IntegrableOn F' (Set.Ioi θ_s) :=
    (hint_n.const_mul (p : ℂ)).add hint_succ
  have hibp := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_F' htendsto
  rw [hF0, sub_zero] at hibp
  have hsplit : (∫ r in Set.Ioi θ_s, F' r) =
      (p : ℂ) * (∫ r in Set.Ioi θ_s, (((r - θ_s) ^ (p - 1) : ℝ) : ℂ) * iteratedDeriv n H r) +
        ∫ r in Set.Ioi θ_s, (((r - θ_s) ^ p : ℝ) : ℂ) * iteratedDeriv (n + 1) H r := by
    dsimp [F']
    rw [MeasureTheory.integral_add (hint_n.const_mul (p : ℂ)) hint_succ,
      MeasureTheory.integral_const_mul]
  have hint_rel :
      (∫ r in Set.Ioi θ_s, (((r - θ_s) ^ ((n + 1 : ℕ) + ν_s - 1) : ℝ) : ℂ) *
        iteratedDeriv (n + 1) H r) =
      -(p : ℂ) * ∫ r in Set.Ioi θ_s, (((r - θ_s) ^ (p - 1) : ℝ) : ℂ) *
        iteratedDeriv n H r := by
    have hpow_eq : ∀ r : ℝ, ((r - θ_s) ^ ((n + 1 : ℕ) + ν_s - 1) : ℝ) = (r - θ_s) ^ p := fun r ↦ by
      congr 1; push_cast; dsimp [p]; ring
    simp_rw [hpow_eq]
    linear_combination hibp - hsplit
  dsimp [maternQuadratureTransfer]
  have hGsucc : Real.Gamma ((n + 1 : ℕ) + ν_s) = p * Real.Gamma p := by
    have heq : ((n + 1 : ℕ) : ℝ) + ν_s = p + 1 := by push_cast; dsimp [p]; ring
    rw [heq, Real.Gamma_add_one hν.ne']
  rw [hint_rel, hGsucc, pow_succ]
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hG1c : (Real.Gamma (1 - ν_s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG1
  have hGnc : (Real.Gamma p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hGn
  dsimp [p, H] at hp_ne hGnc ⊢
  push_cast
  field_simp [hf, hG1c, hGnc, hp_ne]
  rw [mul_right_comm]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast hp_ne)

/-- Multi-step induction for `maternQuadratureTransfer`:
for any `n` with `n + \nu_s > 0` and `k : \mathbb{N}`, integrating by parts `k` additional times
leaves `maternQuadratureTransfer` invariant. -/
theorem maternQuadratureTransfer_eq {fPlus : ℂ → ℂ} {θ_s ν_s ω : ℝ} {n : ℕ}
    (hν : 0 < (n : ℝ) + ν_s) (hf : fPlus (ω : ℂ) ≠ 0) (hG1 : Real.Gamma (1 - ν_s) ≠ 0)
    (hdiff : ∀ m : ℕ, DifferentiableOn ℝ (iteratedDeriv (n + m) (maternQuadratureKernel fPlus ω))
      (Set.Ici θ_s))
    (hint : ∀ m : ℕ, IntegrableOn (fun r : ℝ ↦ (((r - θ_s) ^ ((n + m : ℕ) + ν_s - 1) : ℝ) : ℂ) *
      iteratedDeriv (n + m) (maternQuadratureKernel fPlus ω) r) (Set.Ioi θ_s))
    (htendsto : ∀ m : ℕ, Tendsto (fun r : ℝ ↦ (((r - θ_s) ^ ((n + m : ℕ) + ν_s) : ℝ) : ℂ) *
      iteratedDeriv (n + m) (maternQuadratureKernel fPlus ω) r) atTop (𝓝 0))
    (k : ℕ) :
    maternQuadratureTransfer fPlus θ_s ν_s (n + k) ω =
      maternQuadratureTransfer fPlus θ_s ν_s n ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hνk : 0 < ((n + k : ℕ) : ℝ) + ν_s := by push_cast; linarith
    have hGnk : Real.Gamma (((n + k : ℕ) : ℝ) + ν_s) ≠ 0 :=
      (Real.Gamma_pos_of_pos hνk).ne'
    have hint_k1 : IntegrableOn (fun r : ℝ ↦ (((r - θ_s) ^ (((n + k : ℕ) : ℝ) + ν_s) : ℝ) : ℂ) *
        iteratedDeriv ((n + k) + 1) (maternQuadratureKernel fPlus ω) r) (Set.Ioi θ_s) := by
      have heq : (fun r : ℝ ↦ (((r - θ_s) ^ (((n + k : ℕ) : ℝ) + ν_s) : ℝ) : ℂ) *
          iteratedDeriv ((n + k) + 1) (maternQuadratureKernel fPlus ω) r) =
          fun r : ℝ ↦ (((r - θ_s) ^ ((n + (k + 1) : ℕ) + ν_s - 1) : ℝ) : ℂ) *
            iteratedDeriv (n + (k + 1)) (maternQuadratureKernel fPlus ω) r := by
        ext r
        rw [Nat.add_assoc]
        congr 2
        congr 1
        push_cast
        ring
      rw [heq]; exact hint (k + 1)
    have hstep := maternQuadratureTransfer_succ hνk hf hG1 hGnk (hdiff k) (hint k)
      hint_k1 (htendsto k)
    simpa only [Nat.add_assoc] using hstep.trans ih

end Papers.arxiv_2610_24558

end
