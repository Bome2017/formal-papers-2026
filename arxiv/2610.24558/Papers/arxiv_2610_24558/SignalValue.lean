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

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2610_24558.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# The Value of Predictive Signals, Preferred Speeds, and Bessel/Exponential Gaps

Formalization of Section IV
and Appendix B.1 of Matteo Smerlak,
*Optimal Trading Filters and the Value of Predictive Signals* (`arXiv:2610.24558v1`):

- Signal value benchmark `v_{\max} = s_\alpha^2 / (2\inf_\omega \widehat{f})`, sinusoidal
  attainment, and damped-oscillator sharpness (`\label{sec:maxsignal}`,
  `\label{eq:signalbound}`--`\label{eq:maxsignalapprox}`).
- Preferred OU speed `\theta_s^\star = \beta(1 - \nu_m)/\nu_m`, coherent frequency
  `\omega_\star = \beta\sqrt{(1 - \nu_m)/\nu_m}`, and strict OU suboptimality under power-law
  impact (`\label{sec:valuespeed}`, `\label{eq:powerlawouvalue}`--`\label{eq:coherentpurevalue}`).
- Bessel OU rate optimization and exponential-impact information gap.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_24558

open Filter MeasureTheory ProbabilityTheory Set Topology

/-! ### 1. Signal Value Benchmark and Sinusoidal Attainment -/

/-- Anticipative spectral value `v_{\mathrm{ant}}(\alpha) = \frac{1}{4\pi}\int_{-\infty}^{\infty}
\frac{S_\alpha(\omega)}{\widehat{f}(\omega)}\,d\omega`. -/
@[expose] noncomputable def anticipativeSpectralValue (fHat SAlpha : ℝ → ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * ∫ ω : ℝ, SAlpha ω / fHat ω

/-- Definitional unfolding lemma for `anticipativeSpectralValue`. -/
theorem anticipativeSpectralValue_def (fHat SAlpha : ℝ → ℝ) :
    anticipativeSpectralValue fHat SAlpha =
      (1 / (4 * Real.pi)) * ∫ ω : ℝ, SAlpha ω / fHat ω := rfl

/-- Minimum-friction signal value benchmark `v_{\max} = s_\alpha^2 / (2 \inf_\omega
\widehat{f})`. -/
@[expose] noncomputable def signalValueBenchmark (sAlphaSq fMin : ℝ) : ℝ :=
  sAlphaSq / (2 * fMin)

/-- Definitional unfolding lemma for `signalValueBenchmark`. -/
theorem signalValueBenchmark_def (sAlphaSq fMin : ℝ) :
    signalValueBenchmark sAlphaSq fMin = sAlphaSq / (2 * fMin) := rfl

/-- Signal value upper bound:
`v_{\mathrm{ant}}(\alpha) \le s_\alpha^2 / (2 f_{\min})`. -/
theorem anticipativeSpectralValue_le_benchmark {fHat SAlpha : ℝ → ℝ} {fMin sAlphaSq : ℝ}
    (hfMin : 0 < fMin) (hf_lower : ∀ ω, fMin ≤ fHat ω) (hS_nonneg : ∀ ω, 0 ≤ SAlpha ω)
    (hS_int : Integrable SAlpha) (hS_var : (1 / (2 * Real.pi)) * ∫ ω : ℝ, SAlpha ω = sAlphaSq) :
    anticipativeSpectralValue fHat SAlpha ≤ signalValueBenchmark sAlphaSq fMin := by
  have hint_le : (∫ ω : ℝ, SAlpha ω / fHat ω) ≤ ∫ ω : ℝ, SAlpha ω / fMin :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω ↦
      div_nonneg (hS_nonneg ω) (hfMin.le.trans (hf_lower ω)))
      (hS_int.div_const fMin) (Filter.Eventually.of_forall fun ω ↦
        div_le_div_of_nonneg_left (hS_nonneg ω) hfMin (hf_lower ω))
  rw [integral_div] at hint_le
  rw [anticipativeSpectralValue_def, signalValueBenchmark_def, ← hS_var]
  calc (1 / (4 * Real.pi)) * ∫ ω : ℝ, SAlpha ω / fHat ω
      ≤ (1 / (4 * Real.pi)) * ((∫ ω : ℝ, SAlpha ω) / fMin) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ((1 / (2 * Real.pi)) * ∫ ω : ℝ, SAlpha ω) / (2 * fMin) := by ring

/-- Value `v_{\mathrm{sin}}(\omega) = s_\alpha^2 / (2 \widehat{f}(\omega))` of a predictable
random-phase sinusoid. -/
@[expose] noncomputable def sinusoidPredictableValue (fHat : ℝ → ℝ) (sAlphaSq ω : ℝ) : ℝ :=
  sAlphaSq / (2 * fHat ω)

/-- Definitional unfolding lemma for `sinusoidPredictableValue`. -/
theorem sinusoidPredictableValue_def (fHat : ℝ → ℝ) (sAlphaSq ω : ℝ) :
    sinusoidPredictableValue fHat sAlphaSq ω = sAlphaSq / (2 * fHat ω) := rfl

/-- Stationary random-phase sinusoidal signal
`\alpha_t = A \cos(\omega_\star t) + B \sin(\omega_\star t)`. -/
@[expose] noncomputable def sinusoidSignal (A B ωStar t : ℝ) : ℝ :=
  A * Real.cos (ωStar * t) + B * Real.sin (ωStar * t)

/-- Definitional unfolding lemma for `sinusoidSignal`. -/
theorem sinusoidSignal_def (A B ωStar t : ℝ) :
    sinusoidSignal A B ωStar t = A * Real.cos (ωStar * t) + B * Real.sin (ωStar * t) := rfl

@[simp]
theorem sinusoidSignal_apply (A B ωStar t : ℝ) :
    sinusoidSignal A B ωStar t = A * Real.cos (ωStar * t) + B * Real.sin (ωStar * t) := rfl

/-- Stationarity of `\mathbb{E}[\alpha_t^2] = s_\alpha^2`. -/
theorem sinusoidSecondMoment_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℝ} {sAlphaSq : ℝ}
    (hAB : IndepFun A B P) (hA2 : MemLp A 2 P) (hB2 : MemLp B 2 P)
    (hA_mean : ∫ ω, A ω ∂P = 0) (hA_var : ∫ ω, (A ω) ^ 2 ∂P = sAlphaSq)
    (hB_var : ∫ ω, (B ω) ^ 2 ∂P = sAlphaSq) (ωStar t : ℝ) :
    ∫ ω, (sinusoidSignal (A ω) (B ω) ωStar t) ^ 2 ∂P = sAlphaSq := by
  set c := Real.cos (ωStar * t); set s := Real.sin (ωStar * t)
  have hAB_zero : ∫ ω, A ω * B ω ∂P = 0 := by
    have hmul := hAB.integral_mul_eq_mul_integral hA2.aestronglyMeasurable hB2.aestronglyMeasurable
    change ∫ ω, A ω * B ω ∂P = (∫ ω, A ω ∂P) * (∫ ω, B ω ∂P) at hmul
    rw [hmul, hA_mean, zero_mul]
  have h1 : Integrable (fun ω ↦ c ^ 2 * (A ω) ^ 2) P := hA2.integrable_sq.const_mul _
  have h2 : Integrable (fun ω ↦ 2 * c * s * (A ω * B ω)) P := (hA2.integrable_mul hB2).const_mul _
  have h3 : Integrable (fun ω ↦ s ^ 2 * (B ω) ^ 2) P := hB2.integrable_sq.const_mul _
  have hexp : (fun ω ↦ (sinusoidSignal (A ω) (B ω) ωStar t) ^ 2) =
      fun ω ↦ c ^ 2 * (A ω) ^ 2 + (2 * c * s * (A ω * B ω) + s ^ 2 * (B ω) ^ 2) := by
    ext ω; simp only [sinusoidSignal_apply]; ring
  have hadd : ∫ ω, (c ^ 2 * (A ω) ^ 2 + (2 * c * s * (A ω * B ω) + s ^ 2 * (B ω) ^ 2)) ∂P =
      (∫ ω, c ^ 2 * (A ω) ^ 2 ∂P) +
        ((∫ ω, 2 * c * s * (A ω * B ω) ∂P) + ∫ ω, s ^ 2 * (B ω) ^ 2 ∂P) :=
    (integral_add h1 (h2.add h3)).trans (congr_arg _ (integral_add h2 h3))
  rw [hexp, hadd, integral_const_mul, integral_const_mul, integral_const_mul,
    hA_var, hAB_zero, hB_var]
  calc c ^ 2 * sAlphaSq + (2 * c * s * 0 + s ^ 2 * sAlphaSq) = (c ^ 2 + s ^ 2) * sAlphaSq := by ring
    _ = sAlphaSq := by rw [Real.cos_sq_add_sin_sq, one_mul]

/-- The sinusoidal policy `\pi_t^\star = \alpha_t / \widehat{f}(\omega_\star)` attains the
signal value benchmark. -/
theorem sinusoidOptimalPolicy_value {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℝ} {fHat : ℝ → ℝ} {sAlphaSq ωStar t : ℝ} (hf : fHat ωStar ≠ 0)
    (hvar : ∫ ω, (sinusoidSignal (A ω) (B ω) ωStar t) ^ 2 ∂P = sAlphaSq) :
    let piStar : Ω → ℝ := fun ω ↦ sinusoidSignal (A ω) (B ω) ωStar t / fHat ωStar
    (∫ ω, sinusoidSignal (A ω) (B ω) ωStar t * piStar ω ∂P) -
        (1 / 2 : ℝ) * fHat ωStar * (∫ ω, (piStar ω) ^ 2 ∂P) =
      signalValueBenchmark sAlphaSq (fHat ωStar) := by
  intro piStar
  have h1 : (fun ω ↦ sinusoidSignal (A ω) (B ω) ωStar t * piStar ω) =
      fun ω ↦ (1 / fHat ωStar) * (sinusoidSignal (A ω) (B ω) ωStar t) ^ 2 := by
    ext ω; dsimp [piStar]; ring
  have h2 : (fun ω ↦ (piStar ω) ^ 2) =
      fun ω ↦ (1 / fHat ωStar ^ 2) * (sinusoidSignal (A ω) (B ω) ωStar t) ^ 2 := by
    ext ω; dsimp [piStar]; ring
  rw [h1, h2, integral_const_mul, integral_const_mul, hvar, signalValueBenchmark_def]
  field_simp; ring

/-- Damped Gaussian oscillator spectral density
`S_\delta(\omega) = \frac{4\delta \omega_\star^2 s_\alpha^2}{(\omega_\star^2 - \omega^2)^2 +
4\delta^2\omega^2}`. -/
@[expose] noncomputable def dampedOscillatorSpectrum (δ ωStar sAlphaSq ω : ℝ) : ℝ :=
  (4 * δ * ωStar ^ 2 * sAlphaSq) / ((ωStar ^ 2 - ω ^ 2) ^ 2 + 4 * δ ^ 2 * ω ^ 2)

/-- Definitional unfolding lemma for `dampedOscillatorSpectrum`. -/
theorem dampedOscillatorSpectrum_def (δ ωStar sAlphaSq ω : ℝ) :
    dampedOscillatorSpectrum δ ωStar sAlphaSq ω =
      (4 * δ * ωStar ^ 2 * sAlphaSq) / ((ωStar ^ 2 - ω ^ 2) ^ 2 + 4 * δ ^ 2 * ω ^ 2) := rfl

@[simp]
theorem dampedOscillatorSpectrum_apply (δ ωStar sAlphaSq ω : ℝ) :
    dampedOscillatorSpectrum δ ωStar sAlphaSq ω =
      (4 * δ * ωStar ^ 2 * sAlphaSq) / ((ωStar ^ 2 - ω ^ 2) ^ 2 + 4 * δ ^ 2 * ω ^ 2) := rfl

private lemma shifted_cauchy_integrable {δ a : ℝ} (hδ : 0 < δ) :
    Integrable (fun ω : ℝ ↦ δ / ((ω - a) ^ 2 + δ ^ 2)) := by
  have h0 : Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) := by
    simpa [Real.rpow_neg_one] using
      TauCeti.integrable_one_add_sq_rpow (by norm_num : (1 / 2 : ℝ) < 1)
  refine ((h0.comp_mul_left' (inv_ne_zero hδ.ne')).const_mul δ⁻¹ |>.comp_sub_right a).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hδ0 := hδ.ne'; dsimp; field_simp; ring

private lemma shifted_cauchy_integral {δ a : ℝ} (hδ : 0 < δ) :
    ∫ ω : ℝ, δ / ((ω - a) ^ 2 + δ ^ 2) = Real.pi := by
  have hbase : ∫ x : ℝ, δ / (x ^ 2 + δ ^ 2) = Real.pi := by
    have hscale : (fun x : ℝ ↦ δ / (x ^ 2 + δ ^ 2)) = fun x : ℝ ↦ δ⁻¹ * (1 + (δ⁻¹ * x) ^ 2)⁻¹ := by
      ext x; have hδ0 := hδ.ne'; field_simp; ring
    rw [hscale, integral_const_mul,
      Measure.integral_comp_mul_left (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) δ⁻¹,
      integral_univ_inv_one_add_sq]
    simp [abs_of_pos hδ, hδ.ne']
  have hlim1 : Tendsto (fun R : ℝ ↦ ∫ ω in (-R + a)..(R + a), δ / ((ω - a) ^ 2 + δ ^ 2)) atTop
      (𝓝 (∫ ω : ℝ, δ / ((ω - a) ^ 2 + δ ^ 2))) :=
    MeasureTheory.intervalIntegral_tendsto_integral (shifted_cauchy_integrable hδ)
      (tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds)
      (tendsto_id.atTop_add tendsto_const_nhds)
  have hlim2 : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, δ / (x ^ 2 + δ ^ 2)) atTop (𝓝 Real.pi) := by
    rw [← hbase]; exact MeasureTheory.intervalIntegral_tendsto_integral
      (by simpa using shifted_cauchy_integrable (a := 0) hδ) tendsto_neg_atTop_atBot tendsto_id
  have heq : (fun R : ℝ ↦ ∫ ω in (-R + a)..(R + a), δ / ((ω - a) ^ 2 + δ ^ 2)) =
      fun R : ℝ ↦ ∫ x in (-R)..R, δ / (x ^ 2 + δ ^ 2) := by
    ext R; simpa using intervalIntegral.integral_comp_sub_right
      (fun x : ℝ ↦ δ / (x ^ 2 + δ ^ 2)) a (a := -R + a) (b := R + a)
  rw [heq] at hlim1; exact tendsto_nhds_unique hlim1 hlim2

private lemma oscillator_denom_factor {δ ωStar ω : ℝ} (hδ : 0 < δ) (hω : δ < ωStar) :
    let ω0 := √(ωStar ^ 2 - δ ^ 2)
    (ωStar ^ 2 - ω ^ 2) ^ 2 + 4 * δ ^ 2 * ω ^ 2 =
      ((ω - ω0) ^ 2 + δ ^ 2) * ((ω + ω0) ^ 2 + δ ^ 2) := by
  intro ω0
  have hω0_sq : ω0 ^ 2 = ωStar ^ 2 - δ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hsum : ω0 ^ 2 + δ ^ 2 = ωStar ^ 2 := by linarith
  calc (ωStar ^ 2 - ω ^ 2) ^ 2 + 4 * δ ^ 2 * ω ^ 2
      = (ω ^ 2 + ωStar ^ 2) ^ 2 - 4 * ω ^ 2 * (ωStar ^ 2 - δ ^ 2) := by ring
    _ = (ω ^ 2 + (ω0 ^ 2 + δ ^ 2)) ^ 2 - 4 * ω ^ 2 * ω0 ^ 2 := by rw [hsum, hω0_sq]
    _ = ((ω - ω0) ^ 2 + δ ^ 2) * ((ω + ω0) ^ 2 + δ ^ 2) := by ring

private lemma dampedOscillator_integrable {δ ωStar sAlphaSq : ℝ} (hδ : 0 < δ) (hω : δ < ωStar) :
    Integrable (dampedOscillatorSpectrum δ ωStar sAlphaSq) := by
  set ω0 := √(ωStar ^ 2 - δ ^ 2)
  have hdom : Integrable (fun ω : ℝ ↦
      (|sAlphaSq| * (4 * ωStar ^ 2 / δ ^ 2)) * (δ / ((ω + ω0) ^ 2 + δ ^ 2))) := by
    simpa [sub_neg_eq_add] using (shifted_cauchy_integrable (a := -ω0) hδ).const_mul _
  refine hdom.mono' (Measurable.aestronglyMeasurable
    (by unfold dampedOscillatorSpectrum; fun_prop)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, dampedOscillatorSpectrum_apply, abs_div, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 4), abs_of_pos hδ, abs_of_nonneg (sq_nonneg ωStar)]
  have hden : 0 < (ωStar ^ 2 - ω ^ 2) ^ 2 + 4 * δ ^ 2 * ω ^ 2 := by
    rw [oscillator_denom_factor hδ hω]; positivity
  rw [abs_of_pos hden, oscillator_denom_factor hδ hω]
  have hle : δ ^ 2 * ((ω + ω0) ^ 2 + δ ^ 2) ≤
      ((ω - ω0) ^ 2 + δ ^ 2) * ((ω + ω0) ^ 2 + δ ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (ω - ω0)]) (by positivity)
  have hδ0 := hδ.ne'; rw [div_le_iff₀ (by positivity)]
  calc 4 * δ * ωStar ^ 2 * |sAlphaSq|
      = (|sAlphaSq| * (4 * ωStar ^ 2 / δ ^ 2) * δ) * δ ^ 2 := by field_simp
    _ ≤ (|sAlphaSq| * (4 * ωStar ^ 2 / δ ^ 2) * δ) * ((ω - ω0) ^ 2 + δ ^ 2) :=
        mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right hle (by positivity)) (by positivity)
    _ = |sAlphaSq| * (4 * ωStar ^ 2 / δ ^ 2) * (δ / ((ω + ω0) ^ 2 + δ ^ 2)) *
          (((ω - ω0) ^ 2 + δ ^ 2) * ((ω + ω0) ^ 2 + δ ^ 2)) := by
        have : (ω + ω0) ^ 2 + δ ^ 2 ≠ 0 := by positivity
        field_simp

/-- Exact variance normalization `(2\pi)^{-1} \int_{\mathbb{R}} S_\delta(\omega)\,d\omega =
s_\alpha^2` of the damped oscillator spectrum. -/
theorem dampedOscillator_variance_eq {δ ωStar sAlphaSq : ℝ} (hδ : 0 < δ) (hω : δ < ωStar) :
    (1 / (2 * Real.pi)) * ∫ ω : ℝ, dampedOscillatorSpectrum δ ωStar sAlphaSq ω = sAlphaSq := by
  set ω0 := √(ωStar ^ 2 - δ ^ 2)
  have hω0_sq : ω0 ^ 2 = ωStar ^ 2 - δ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hω0_pos : 0 < ω0 := Real.sqrt_pos.mpr (by nlinarith)
  have hsum : ω0 ^ 2 + δ ^ 2 = ωStar ^ 2 := by linarith
  have hlim_tot := MeasureTheory.intervalIntegral_tendsto_integral
    (dampedOscillator_integrable (sAlphaSq := sAlphaSq) hδ hω) tendsto_neg_atTop_atBot tendsto_id
  let c1 : ℝ → ℝ := fun ω ↦ δ / ((ω - ω0) ^ 2 + δ ^ 2)
  let c2 : ℝ → ℝ := fun ω ↦ δ / ((ω + ω0) ^ 2 + δ ^ 2)
  let oddF : ℝ → ℝ := fun ω ↦
    (ω - ω0) / ((ω - ω0) ^ 2 + δ ^ 2) - (ω + ω0) / ((ω + ω0) ^ 2 + δ ^ 2)
  have hc1_lim : Tendsto (fun R : ℝ ↦ ∫ ω in (-R)..R, c1 ω) atTop (𝓝 Real.pi) := by
    rw [← shifted_cauchy_integral (a := ω0) hδ]
    exact MeasureTheory.intervalIntegral_tendsto_integral
      (shifted_cauchy_integrable hδ) tendsto_neg_atTop_atBot tendsto_id
  have hc2_lim : Tendsto (fun R : ℝ ↦ ∫ ω in (-R)..R, c2 ω) atTop (𝓝 Real.pi) := by
    have h2 : ∫ ω : ℝ, c2 ω = Real.pi := by
      simpa [c2, sub_neg_eq_add] using shifted_cauchy_integral (a := -ω0) hδ
    rw [← h2]; exact MeasureTheory.intervalIntegral_tendsto_integral
      (by simpa [c2, sub_neg_eq_add] using shifted_cauchy_integrable (a := -ω0) hδ)
      tendsto_neg_atTop_atBot tendsto_id
  have hodd_cont : Continuous oddF :=
    (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).sub
      (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity)
  have hodd_lim : Tendsto (fun R : ℝ ↦ ∫ ω in (-R)..R, oddF ω) atTop (𝓝 0) := by
    have hcont_u : Continuous (fun u : ℝ ↦ u / (u ^ 2 + δ ^ 2)) :=
      Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity
    have hftc : ∀ a b : ℝ, ∫ u in a..b, u / (u ^ 2 + δ ^ 2) =
        (1 / 2) * Real.log (b ^ 2 + δ ^ 2) - (1 / 2) * Real.log (a ^ 2 + δ ^ 2) := by
      intro a b
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ ↦ (1 / 2) * Real.log (u ^ 2 + δ ^ 2)) (fun u _ ↦ ?_)
        (hcont_u.intervalIntegrable _ _)
      have hd_pos : 0 < u ^ 2 + δ ^ 2 := by positivity
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + δ ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).add_const (δ ^ 2)
      have h2 := (Real.hasDerivAt_log hd_pos.ne').comp u h1
      convert h2.const_mul (1 / 2 : ℝ) using 1
      · rfl
      · field_simp
    have heval : ∀ R : ℝ, ∫ ω in (-R)..R, oddF ω =
        Real.log (((R - ω0) ^ 2 + δ ^ 2) / ((R + ω0) ^ 2 + δ ^ 2)) := fun R ↦ by
      have hi_sub : IntervalIntegrable (fun ω ↦ (ω - ω0) / ((ω - ω0) ^ 2 + δ ^ 2))
          volume (-R) R :=
        (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).intervalIntegrable _ _
      have hi_add : IntervalIntegrable (fun ω ↦ (ω + ω0) / ((ω + ω0) ^ 2 + δ ^ 2))
          volume (-R) R :=
        (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).intervalIntegrable _ _
      dsimp [oddF]
      rw [intervalIntegral.integral_sub hi_sub hi_add,
        intervalIntegral.integral_comp_sub_right
          (f := fun u : ℝ ↦ u / (u ^ 2 + δ ^ 2)) ω0,
        intervalIntegral.integral_comp_add_right
          (f := fun u : ℝ ↦ u / (u ^ 2 + δ ^ 2)) ω0,
        hftc, hftc,
        show (-R - ω0) ^ 2 = (R + ω0) ^ 2 by ring,
        show (-R + ω0) ^ 2 = (R - ω0) ^ 2 by ring,
        Real.log_div (by positivity) (by positivity)]
      ring
    simp_rw [heval]
    have hrat : Tendsto (fun R : ℝ ↦ ((R - ω0) ^ 2 + δ ^ 2) / ((R + ω0) ^ 2 + δ ^ 2))
        atTop (𝓝 1) := by
      have hrew : ∀ᶠ R : ℝ in atTop,
          ((R - ω0) ^ 2 + δ ^ 2) / ((R + ω0) ^ 2 + δ ^ 2) =
            ((1 - ω0 / R) ^ 2 + δ ^ 2 / R ^ 2) / ((1 + ω0 / R) ^ 2 + δ ^ 2 / R ^ 2) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
        have hR_ne := hR.ne'; field_simp
      rw [tendsto_congr' hrew]
      have h0_1 : Tendsto (fun R : ℝ ↦ ω0 / R) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h0_2 : Tendsto (fun R : ℝ ↦ δ ^ 2 / R ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
      have hnum : Tendsto (fun R : ℝ ↦ (1 - ω0 / R) ^ 2 + δ ^ 2 / R ^ 2) atTop (𝓝 1) := by
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0_1).pow 2).add h0_2
      have hden : Tendsto (fun R : ℝ ↦ (1 + ω0 / R) ^ 2 + δ ^ 2 / R ^ 2) atTop (𝓝 1) := by
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add h0_1).pow 2).add h0_2
      have hdiv : Tendsto (fun R : ℝ ↦
          ((1 - ω0 / R) ^ 2 + δ ^ 2 / R ^ 2) / ((1 + ω0 / R) ^ 2 + δ ^ 2 / R ^ 2))
          atTop (𝓝 (1 / 1)) := hnum.div hden one_ne_zero
      simpa using hdiv
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
  have hpf : ∀ ω : ℝ, dampedOscillatorSpectrum δ ωStar sAlphaSq ω =
      sAlphaSq * (c1 ω + c2 ω - (δ / ω0) * oddF ω) := fun ω ↦ by
    rw [dampedOscillatorSpectrum_apply, oscillator_denom_factor hδ hω, div_eq_iff (by positivity)]
    calc 4 * δ * ωStar ^ 2 * sAlphaSq = 4 * δ * (ω0 ^ 2 + δ ^ 2) * sAlphaSq := by rw [hsum]
      _ = sAlphaSq * (c1 ω + c2 ω - (δ / ω0) * oddF ω) *
            (((ω - ω0) ^ 2 + δ ^ 2) * ((ω + ω0) ^ 2 + δ ^ 2)) := by
          dsimp [c1, c2, oddF]; have hd1 : (ω - ω0) ^ 2 + δ ^ 2 ≠ 0 := by positivity
          have hd2 : (ω + ω0) ^ 2 + δ ^ 2 ≠ 0 := by positivity
          have hω0_ne := hω0_pos.ne'; field_simp; ring
  have hlim_rhs : Tendsto (fun R : ℝ ↦ ∫ ω in (-R)..R,
      dampedOscillatorSpectrum δ ωStar sAlphaSq ω) atTop (𝓝 (sAlphaSq * (2 * Real.pi))) := by
    have hcomb := ((hc1_lim.add hc2_lim).sub (hodd_lim.const_mul (δ / ω0))).const_mul sAlphaSq
    rw [show sAlphaSq * (Real.pi + Real.pi - δ / ω0 * 0) = sAlphaSq * (2 * Real.pi) by ring]
      at hcomb
    refine hcomb.congr fun R ↦ ?_
    have hi1 : IntervalIntegrable c1 volume (-R) R :=
      (shifted_cauchy_integrable hδ).intervalIntegrable
    have hi2_int : Integrable c2 := by
      simpa [c2, sub_neg_eq_add] using shifted_cauchy_integrable (a := -ω0) hδ
    have hi2 : IntervalIntegrable c2 volume (-R) R := hi2_int.intervalIntegrable
    have hi3 : IntervalIntegrable oddF volume (-R) R := hodd_cont.intervalIntegrable _ _
    simp_rw [hpf]; rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hi1.add hi2) (hi3.const_mul _),
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  rw [tendsto_nhds_unique hlim_tot hlim_rhs]; field_simp

/-- Net value `s_\alpha^4 / (2 \mathcal{E}_\delta)` of the adapted trial policy
`\pi = s_\alpha^2 \alpha / \mathcal{E}_\delta`. -/
@[expose] noncomputable def oscillatorTrialValue (fHat : ℝ → ℝ) (δ ωStar sAlphaSq : ℝ) : ℝ :=
  sAlphaSq ^ 2 /
    (2 * ((1 / (2 * Real.pi)) * ∫ ω : ℝ, fHat ω * dampedOscillatorSpectrum δ ωStar sAlphaSq ω))

/-- Sharpness of the signal value benchmark: as
`\delta \downarrow 0`, `oscillatorTrialValue fHat δ ωStar sAlphaSq` converges to
`signalValueBenchmark sAlphaSq (fHat ωStar)`. -/
theorem oscillatorTrialValue_tendsto_benchmark {fHat : ℝ → ℝ} {ωStar sAlphaSq : ℝ}
    (hω : 0 < ωStar) (hs : 0 < sAlphaSq) (hf_pos : 0 < fHat ωStar)
    (hf_cont : ContinuousAt fHat ωStar) (hf_even : Function.Even fHat)
    (hf_nonneg : ∀ ω, 0 ≤ fHat ω) (hf_meas : AEStronglyMeasurable fHat volume)
    (hf_env : ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ ω, (fHat ω + 1) / ((ωStar ^ 2 - ω ^ 2) ^ 2 + 4 * ω ^ 2) ≤ g ω) :
    Tendsto (fun δ ↦ oscillatorTrialValue fHat δ ωStar sAlphaSq) (𝓝[>] 0)
      (𝓝 (signalValueBenchmark sAlphaSq (fHat ωStar))) := by
  have hE : Tendsto (fun δ ↦ (1 / (2 * Real.pi)) *
      ∫ ω : ℝ, fHat ω * dampedOscillatorSpectrum δ ωStar sAlphaSq ω) (𝓝[>] 0)
      (𝓝 (sAlphaSq * fHat ωStar)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨g, hg_int, hg_bound⟩ := hf_env
    obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
      Metric.continuousAt_iff.mp hf_cont (ε / (4 * sAlphaSq)) (by positivity)
    set r := min r₁ (ωStar / 2); have hr_pos : 0 < r := by positivity
    set Cden := 1 + 16 * ωStar ^ 2 / r ^ 4 + 16 / (9 * ωStar ^ 2)
    have hCden_pos : 0 < Cden := by positivity
    let G : ℝ → ℝ := fun ω ↦ (4 * ωStar ^ 2 * sAlphaSq * Cden) * max (g ω) 0
    have hG_int : Integrable G := (hg_int.sup (integrable_zero _ _ _)).const_mul _
    have htail : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ ω : ℝ, r ≤ |ω - ωStar| → r ≤ |ω + ωStar| →
        (fHat ω + 1) * dampedOscillatorSpectrum δ ωStar sAlphaSq ω ≤ δ * G ω := by
      intro δ hδ ω h1 h2
      have hr4 : r ^ 4 ≤ (ωStar ^ 2 - ω ^ 2) ^ 2 := by
        have hp := mul_le_mul h1 h2 hr_pos.le (abs_nonneg _)
        rw [← abs_mul, show (ω - ωStar) * (ω + ωStar) = -(ωStar ^ 2 - ω ^ 2) by ring, abs_neg] at hp
        have hp2 := pow_le_pow_left₀ (by positivity) hp 2
        rw [sq_abs] at hp2; linarith [show (r * r) ^ 2 = r ^ 4 by ring]
      have h4ω : 4 * ω ^ 2 ≤ (16 * ωStar ^ 2 / r ^ 4 + 16 / (9 * ωStar ^ 2)) *
          (ωStar ^ 2 - ω ^ 2) ^ 2 := by
        rcases le_total (ω ^ 2) (4 * ωStar ^ 2) with hsmall | hbig
        · have hr4_ne : r ^ 4 ≠ 0 := by positivity
          calc 4 * ω ^ 2 ≤ (16 * ωStar ^ 2 / r ^ 4) * r ^ 4 := by field_simp; linarith
            _ ≤ (16 * ωStar ^ 2 / r ^ 4) * (ωStar ^ 2 - ω ^ 2) ^ 2 :=
                mul_le_mul_of_nonneg_left hr4 (by positivity)
            _ ≤ _ := mul_le_mul_of_nonneg_right
                (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
        · have h1 : 9 * ωStar ^ 2 * ω ^ 2 ≤ 4 * (ωStar ^ 2 - ω ^ 2) ^ 2 := by
            nlinarith [sq_nonneg (ω ^ 2 - 4 * ωStar ^ 2),
              mul_nonneg (sq_nonneg ωStar) (by linarith : 0 ≤ ω ^ 2 - 4 * ωStar ^ 2)]
          calc 4 * ω ^ 2 ≤ (16 / (9 * ωStar ^ 2)) * (ωStar ^ 2 - ω ^ 2) ^ 2 := by
                rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
            _ ≤ _ := mul_le_mul_of_nonneg_right
                (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)
      have hden_ratio : ((ωStar ^ 2 - ω ^ 2) ^ 2 + 4 * ω ^ 2) / Cden ≤
          (ωStar ^ 2 - ω ^ 2) ^ 2 + 4 * δ ^ 2 * ω ^ 2 := by
        rw [div_le_iff₀ hCden_pos]; dsimp [Cden]
        nlinarith [sq_nonneg (ωStar ^ 2 - ω ^ 2), sq_nonneg (δ * ω)]
      rw [dampedOscillatorSpectrum_apply]; dsimp [G]
      have hnum_nn : 0 ≤ 4 * δ * ωStar ^ 2 * sAlphaSq :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ.1.le) (sq_nonneg _)) hs.le
      have hden1_pos : 0 < (ωStar ^ 2 - ω ^ 2) ^ 2 + 4 * ω ^ 2 := by
        have : 0 < (ωStar ^ 2 - ω ^ 2) ^ 2 := lt_of_lt_of_le (by positivity) hr4; positivity
      have hq := div_le_div_of_nonneg_left hnum_nn (div_pos hden1_pos hCden_pos) hden_ratio
      have hg1 : (fHat ω + 1) / ((ωStar ^ 2 - ω ^ 2) ^ 2 + 4 * ω ^ 2) ≤ max (g ω) 0 :=
        (hg_bound ω).trans (le_max_left _ _)
      calc (fHat ω + 1) * ((4 * δ * ωStar ^ 2 * sAlphaSq) /
            ((ωStar ^ 2 - ω ^ 2) ^ 2 + 4 * δ ^ 2 * ω ^ 2))
          ≤ (fHat ω + 1) * ((4 * δ * ωStar ^ 2 * sAlphaSq) /
              (((ωStar ^ 2 - ω ^ 2) ^ 2 + 4 * ω ^ 2) / Cden)) :=
            mul_le_mul_of_nonneg_left hq (by linarith [hf_nonneg ω])
        _ = δ * ((4 * ωStar ^ 2 * sAlphaSq * Cden) *
              ((fHat ω + 1) / ((ωStar ^ 2 - ω ^ 2) ^ 2 + 4 * ω ^ 2))) := by
            simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
        _ ≤ δ * ((4 * ωStar ^ 2 * sAlphaSq * Cden) * max (g ω) 0) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg1 (by positivity)) hδ.1.le
    set IG := ∫ ω : ℝ, G ω
    have hIG_nn : 0 ≤ IG := integral_nonneg fun ω ↦ by
      dsimp [G]; have := le_max_right (g ω) 0; positivity
    set δ₀ := min (min (1 / 2 : ℝ) (ωStar / 2))
      (ε * Real.pi / (2 * (fHat ωStar + 1) * (IG + 1)))
    refine ⟨δ₀, by positivity, fun {δ} hδ0 hδ_dist ↦ ?_⟩
    rw [mem_Ioi] at hδ0; rw [Real.dist_eq, sub_zero, abs_of_pos hδ0] at hδ_dist
    have hδ_lt1 : δ < 1 :=
      hδ_dist.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (by norm_num))
    have hδ_ltω : δ < ωStar :=
      hδ_dist.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith))
    have hS_int := dampedOscillator_integrable (sAlphaSq := sAlphaSq) hδ0 hδ_ltω
    have hnear : ∀ ω : ℝ, |ω - ωStar| < r ∨ |ω + ωStar| < r →
        |fHat ω - fHat ωStar| ≤ ε / (4 * sAlphaSq) := fun ω hmem ↦ by
      rcases hmem with h1 | h2
      · exact le_of_lt (by simpa [Real.dist_eq] using hr₁ (h1.trans_le (min_le_left _ _)))
      · rw [← hf_even ω]
        have hd : dist (-ω) ωStar < r₁ := by
          rw [Real.dist_eq, show -ω - ωStar = -(ω + ωStar) by ring, abs_neg]
          exact h2.trans_le (min_le_left _ _)
        exact le_of_lt (by simpa [Real.dist_eq] using hr₁ hd)
    have hdom_pt : ∀ ω : ℝ, ‖(fHat ω - fHat ωStar) * dampedOscillatorSpectrum δ ωStar sAlphaSq ω‖ ≤
        (ε / (4 * sAlphaSq)) * dampedOscillatorSpectrum δ ωStar sAlphaSq ω +
          δ * ((fHat ωStar + 1) * G ω) := fun ω ↦ by
      have hS_nn : 0 ≤ dampedOscillatorSpectrum δ ωStar sAlphaSq ω := by
        rw [dampedOscillatorSpectrum_apply]; positivity
      have hG_nn : 0 ≤ δ * ((fHat ωStar + 1) * G ω) := by
        dsimp [G]; have := le_max_right (g ω) 0; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hS_nn]
      by_cases hmem : |ω - ωStar| < r ∨ |ω + ωStar| < r
      · linarith [mul_le_mul_of_nonneg_right (hnear ω hmem) hS_nn]
      · push Not at hmem
        have habs : |fHat ω - fHat ωStar| ≤ (fHat ωStar + 1) * (fHat ω + 1) := by
          rw [abs_le]; constructor <;> nlinarith [hf_nonneg ω]
        have ht := htail δ ⟨hδ0, hδ_lt1⟩ ω hmem.1 hmem.2
        have h1 : |fHat ω - fHat ωStar| * dampedOscillatorSpectrum δ ωStar sAlphaSq ω ≤
            (fHat ωStar + 1) * ((fHat ω + 1) * dampedOscillatorSpectrum δ ωStar sAlphaSq ω) := by
          calc |fHat ω - fHat ωStar| * dampedOscillatorSpectrum δ ωStar sAlphaSq ω
              ≤ ((fHat ωStar + 1) * (fHat ω + 1)) *
                  dampedOscillatorSpectrum δ ωStar sAlphaSq ω :=
                mul_le_mul_of_nonneg_right habs hS_nn
            _ = (fHat ωStar + 1) * ((fHat ω + 1) *
                  dampedOscillatorSpectrum δ ωStar sAlphaSq ω) := by ring
        have h2 := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ fHat ωStar + 1)
        have h3 : 0 ≤ (ε / (4 * sAlphaSq)) * dampedOscillatorSpectrum δ ωStar sAlphaSq ω := by
          positivity
        linarith
    have hdom_int : Integrable (fun ω ↦ (ε / (4 * sAlphaSq)) *
        dampedOscillatorSpectrum δ ωStar sAlphaSq ω + δ * ((fHat ωStar + 1) * G ω)) :=
      (hS_int.const_mul _).add ((hG_int.const_mul _).const_mul _)
    have hfS_int : Integrable (fun ω ↦ fHat ω * dampedOscillatorSpectrum δ ωStar sAlphaSq ω) := by
      have heq : (fun ω ↦ fHat ω * dampedOscillatorSpectrum δ ωStar sAlphaSq ω) =
          fun ω ↦ (fHat ω - fHat ωStar) * dampedOscillatorSpectrum δ ωStar sAlphaSq ω +
            fHat ωStar * dampedOscillatorSpectrum δ ωStar sAlphaSq ω := by ext ω; ring
      rw [heq]; exact (hdom_int.mono' ((hf_meas.sub aestronglyMeasurable_const).mul
        hS_int.aestronglyMeasurable) (Filter.Eventually.of_forall hdom_pt)).add (hS_int.const_mul _)
    have htot_S :
        ∫ ω : ℝ, dampedOscillatorSpectrum δ ωStar sAlphaSq ω = 2 * Real.pi * sAlphaSq := by
      have hv := dampedOscillator_variance_eq (sAlphaSq := sAlphaSq) hδ0 hδ_ltω
      rw [one_div, inv_mul_eq_iff_eq_mul₀ (by positivity)] at hv; linarith
    have hdiff_eq : (1 / (2 * Real.pi)) *
        (∫ ω : ℝ, fHat ω * dampedOscillatorSpectrum δ ωStar sAlphaSq ω) - sAlphaSq * fHat ωStar =
        (1 / (2 * Real.pi)) *
          ∫ ω : ℝ, (fHat ω - fHat ωStar) * dampedOscillatorSpectrum δ ωStar sAlphaSq ω := by
      have hrew : (fun ω ↦ (fHat ω - fHat ωStar) * dampedOscillatorSpectrum δ ωStar sAlphaSq ω) =
          fun ω ↦ fHat ω * dampedOscillatorSpectrum δ ωStar sAlphaSq ω -
            fHat ωStar * dampedOscillatorSpectrum δ ωStar sAlphaSq ω := by ext ω; ring
      rw [hrew, integral_sub hfS_int (hS_int.const_mul _), integral_const_mul, htot_S]
      field_simp
    have hnorm_le := norm_integral_le_of_norm_le hdom_int (Filter.Eventually.of_forall hdom_pt)
    rw [integral_add (hS_int.const_mul _) ((hG_int.const_mul _).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, htot_S,
      Real.norm_eq_abs] at hnorm_le
    change |∫ ω : ℝ, (fHat ω - fHat ωStar) * dampedOscillatorSpectrum δ ωStar sAlphaSq ω| ≤
      ε / (4 * sAlphaSq) * (2 * Real.pi * sAlphaSq) + δ * ((fHat ωStar + 1) * IG) at hnorm_le
    have hδ_b : δ * ((fHat ωStar + 1) * IG) < ε * Real.pi / 2 := by
      have hlt := hδ_dist.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      have heq_p : δ * ((fHat ωStar + 1) * IG) = (fHat ωStar + 1) * (δ * IG) := by ring
      rw [heq_p]; nlinarith [show 0 ≤ δ * (fHat ωStar + 1) by positivity]
    have hε_term : ε / (4 * sAlphaSq) * (2 * Real.pi * sAlphaSq) = ε * Real.pi / 2 := by
      field_simp; ring
    rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi)),
      one_div, inv_mul_eq_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hpi_le : ε * Real.pi ≤ ε * (2 * Real.pi) := by nlinarith [Real.pi_pos]
    linarith
  have hlim : Tendsto (fun δ ↦ sAlphaSq ^ 2 / (2 * ((1 / (2 * Real.pi)) *
      ∫ ω : ℝ, fHat ω * dampedOscillatorSpectrum δ ωStar sAlphaSq ω))) (𝓝[>] 0)
      (𝓝 (sAlphaSq ^ 2 / (2 * (sAlphaSq * fHat ωStar)))) :=
    tendsto_const_nhds.div (hE.const_mul 2) (by positivity)
  have hval_eq : sAlphaSq ^ 2 / (2 * (sAlphaSq * fHat ωStar)) =
      signalValueBenchmark sAlphaSq (fHat ωStar) := by
    rw [signalValueBenchmark_def]; field_simp
  rwa [hval_eq] at hlim

/-! ### 2. Preferred Speed under Power-Law Impact -/

/-- Optimal OU value `v^\star(0, \theta_s) = \frac{s_\alpha^2}{2\gamma}
\frac{\theta_s^{2 - 2\nu_m}}{(\theta_s + \beta)^2}`. -/
@[expose] noncomputable def powerLawOUValue (sAlphaSq γ β νm θs : ℝ) : ℝ :=
  (sAlphaSq / (2 * γ)) * (θs ^ (2 - 2 * νm) / (θs + β) ^ 2)

/-- Definitional unfolding lemma for `powerLawOUValue`. -/
theorem powerLawOUValue_def (sAlphaSq γ β νm θs : ℝ) :
    powerLawOUValue sAlphaSq γ β νm θs =
      (sAlphaSq / (2 * γ)) * (θs ^ (2 - 2 * νm) / (θs + β) ^ 2) := rfl

/-- Value-maximizing OU decay rate `\theta_s^\star = \beta \frac{1 - \nu_m}{\nu_m}`. -/
@[expose] noncomputable def preferredOUSpeed (β νm : ℝ) : ℝ :=
  β * ((1 - νm) / νm)

/-- Definitional unfolding lemma for `preferredOUSpeed`. -/
theorem preferredOUSpeed_def (β νm : ℝ) :
    preferredOUSpeed β νm = β * ((1 - νm) / νm) := rfl

/-- Friction-minimizing carrier frequency `\omega_\star = \beta \sqrt{\frac{1 - \nu_m}{\nu_m}}`. -/
@[expose] noncomputable def coherentOptimalFreq (β νm : ℝ) : ℝ :=
  β * Real.sqrt ((1 - νm) / νm)

/-- Definitional unfolding lemma for `coherentOptimalFreq`. -/
theorem coherentOptimalFreq_def (β νm : ℝ) :
    coherentOptimalFreq β νm = β * Real.sqrt ((1 - νm) / νm) := rfl

/-- Coherent power-law value bound
`v_{\max} = \frac{s_\alpha^2}{2\gamma \beta^{2\nu_m}} \nu_m^{\nu_m} (1 - \nu_m)^{1 - \nu_m}`. -/
@[expose] noncomputable def coherentPowerLawValue (sAlphaSq γ β νm : ℝ) : ℝ :=
  (sAlphaSq / (2 * γ * β ^ (2 * νm))) * (νm ^ νm * (1 - νm) ^ (1 - νm))

/-- Definitional unfolding lemma for `coherentPowerLawValue`. -/
theorem coherentPowerLawValue_def (sAlphaSq γ β νm : ℝ) :
    coherentPowerLawValue sAlphaSq γ β νm =
      (sAlphaSq / (2 * γ * β ^ (2 * νm))) * (νm ^ νm * (1 - νm) ^ (1 - νm)) := rfl

/-- Power-law OU value vanishes as `\theta_s \downarrow 0`. -/
theorem tendsto_powerLawOUValue_zero {sAlphaSq γ β νm : ℝ} (hβ : 0 < β) (hν1 : νm < 1) :
    Tendsto (powerLawOUValue sAlphaSq γ β νm) (𝓝[>] 0) (𝓝 0) := by
  have hexp : 0 < 2 - 2 * νm := by linarith
  have hnum : Tendsto (fun θs : ℝ ↦ θs ^ (2 - 2 * νm)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun θs : ℝ ↦ θs ^ (2 - 2 * νm)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (2 - 2 * νm))) :=
      (Real.continuousAt_rpow_const 0 (2 - 2 * νm) (Or.inr hexp.le)).tendsto
    rw [Real.zero_rpow hexp.ne'] at ht; exact ht.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun θs : ℝ ↦ (θs + β) ^ 2) (𝓝[>] 0) (𝓝 (β ^ 2)) := by
    have hc : ContinuousAt (fun θs : ℝ ↦ (θs + β) ^ 2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun θs : ℝ ↦ θs ^ (2 - 2 * νm) / (θs + β) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hd := hnum.div hden (pow_ne_zero 2 hβ.ne'); rwa [zero_div] at hd
  have hm := hq.const_mul (sAlphaSq / (2 * γ)); rw [mul_zero] at hm
  exact hm.congr fun θs ↦ (powerLawOUValue_def _ _ _ _ θs).symm

/-- Power-law OU value vanishes as `\theta_s \to \infty`. -/
theorem tendsto_powerLawOUValue_atTop {sAlphaSq γ β νm : ℝ} (hβ : 0 < β) (hν0 : 0 < νm) :
    Tendsto (powerLawOUValue sAlphaSq γ β νm) atTop (𝓝 0) := by
  have hsq : Tendsto (fun θs : ℝ ↦ θs ^ (2 - 2 * νm) / (θs + β) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_rpow_neg_atTop (by linarith)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with θs hθs; positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with θs hθs1
      have hθs : 0 < θs := by linarith
      calc θs ^ (2 - 2 * νm) / (θs + β) ^ 2
          ≤ θs ^ (2 - 2 * νm) / θs ^ 2 :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hθs.le _) (sq_pos_of_pos hθs) (by nlinarith)
        _ = θs ^ (-(2 * νm)) := by rw [← Real.rpow_natCast θs 2, ← Real.rpow_sub hθs]; ring_nf
        _ ≤ θs ^ (-νm) := Real.rpow_le_rpow_of_exponent_le hθs1 (by linarith)
  have hm := hsq.const_mul (sAlphaSq / (2 * γ)); rw [mul_zero] at hm
  exact hm.congr fun θs ↦ (powerLawOUValue_def _ _ _ _ θs).symm

private lemma shifted_amgm_sq {a b νm : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hν0 : 0 < νm) (hν1 : νm < 1) :
    a ^ (2 - 2 * νm) * b ^ (2 * νm) / ((1 - νm) ^ (2 - 2 * νm) * νm ^ (2 * νm)) ≤ (a + b) ^ 2 := by
  have h1ν : 0 < 1 - νm := sub_pos.mpr hν1
  have hamgm := Real.geom_mean_le_arith_mean2_weighted h1ν.le hν0.le
    (div_nonneg ha h1ν.le) (div_nonneg hb.le hν0.le) (sub_add_cancel 1 νm)
  rw [show (1 - νm) * (a / (1 - νm)) + νm * (b / νm) = a + b by field_simp] at hamgm
  have hsq := pow_le_pow_left₀ (by positivity) hamgm 2
  rw [mul_pow, ← Real.rpow_mul_natCast (div_nonneg ha h1ν.le),
    ← Real.rpow_mul_natCast (div_nonneg hb.le hν0.le),
    Real.div_rpow ha h1ν.le, Real.div_rpow hb.le hν0.le,
    show (1 - νm) * (2 : ℕ) = 2 - 2 * νm by norm_num; ring,
    show νm * (2 : ℕ) = 2 * νm by norm_num; ring] at hsq
  convert hsq using 1; ring

private lemma interior_max_ratio {b νm : ℝ} (hb : 0 < b) (hν0 : 0 < νm) (hν1 : νm < 1) :
    ((1 - νm) * (b / νm)) ^ (2 - 2 * νm) / (b / νm) ^ 2 =
      (1 - νm) ^ (2 - 2 * νm) * νm ^ (2 * νm) / b ^ (2 * νm) := by
  have h1ν : 0 < 1 - νm := sub_pos.mpr hν1
  rw [Real.mul_rpow h1ν.le (div_nonneg hb.le hν0.le), Real.div_rpow hb.le hν0.le, div_pow,
    ← Real.rpow_natCast b 2, ← Real.rpow_natCast νm 2,
    mul_div_assoc', div_div_div_eq, div_eq_div_iff (by positivity) (by positivity)]
  have hbcomb : b ^ (2 - 2 * νm) * b ^ (2 * νm) = b ^ ((2 : ℕ) : ℝ) := by
    rw [← Real.rpow_add hb]; ring_nf
  have hνcomb : νm ^ (2 * νm) * νm ^ (2 - 2 * νm) = νm ^ ((2 : ℕ) : ℝ) := by
    rw [← Real.rpow_add hν0]; ring_nf
  calc (1 - νm) ^ (2 - 2 * νm) * b ^ (2 - 2 * νm) * νm ^ ((2 : ℕ) : ℝ) * b ^ (2 * νm)
      = (1 - νm) ^ (2 - 2 * νm) * (b ^ (2 - 2 * νm) * b ^ (2 * νm)) *
          νm ^ ((2 : ℕ) : ℝ) := by ring
    _ = (1 - νm) ^ (2 - 2 * νm) * b ^ ((2 : ℕ) : ℝ) * νm ^ ((2 : ℕ) : ℝ) := by rw [hbcomb]
    _ = (1 - νm) ^ (2 - 2 * νm) * (νm ^ (2 * νm) * νm ^ (2 - 2 * νm)) *
          b ^ ((2 : ℕ) : ℝ) := by rw [hνcomb]; ring
    _ = (1 - νm) ^ (2 - 2 * νm) * νm ^ (2 * νm) *
          (νm ^ (2 - 2 * νm) * b ^ ((2 : ℕ) : ℝ)) := by ring

/-- Global optimality of `\theta_s^\star = \beta (1 - \nu_m)/\nu_m`. -/
theorem powerLawOUValue_le_at_preferredSpeed {sAlphaSq γ β νm θs : ℝ}
    (hs : 0 ≤ sAlphaSq) (hγ : 0 < γ) (hβ : 0 < β) (hν0 : 0 < νm) (hν1 : νm < 1) (hθs : 0 ≤ θs) :
    powerLawOUValue sAlphaSq γ β νm θs ≤
      powerLawOUValue sAlphaSq γ β νm (preferredOUSpeed β νm) := by
  have h1ν : 0 < 1 - νm := sub_pos.mpr hν1
  rw [powerLawOUValue_def, powerLawOUValue_def, preferredOUSpeed_def,
    show β * ((1 - νm) / νm) = (1 - νm) * (β / νm) by ring,
    show (1 - νm) * (β / νm) + β = β / νm by field_simp; ring,
    interior_max_ratio hβ hν0 hν1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos hβ _)]
  have hq := shifted_amgm_sq hθs hβ hν0 hν1
  rw [div_le_iff₀ (by positivity)] at hq
  nlinarith

/-- Strict uniqueness of the preferred OU decay rate `\theta_s^\star`. -/
theorem powerLawOUValue_eq_at_preferredSpeed_iff {sAlphaSq γ β νm θs : ℝ}
    (hs : 0 < sAlphaSq) (hγ : 0 < γ) (hβ : 0 < β) (hν0 : 0 < νm) (hν1 : νm < 1) (hθs : 0 < θs) :
    powerLawOUValue sAlphaSq γ β νm θs =
        powerLawOUValue sAlphaSq γ β νm (preferredOUSpeed β νm) ↔
      θs = preferredOUSpeed β νm := by
  constructor
  · intro heq
    have h1ν : 0 < 1 - νm := sub_pos.mpr hν1
    rw [powerLawOUValue_def, powerLawOUValue_def, preferredOUSpeed_def,
      show β * ((1 - νm) / νm) = (1 - νm) * (β / νm) by ring,
      show (1 - νm) * (β / νm) + β = β / νm by field_simp; ring,
      interior_max_ratio hβ hν0 hν1] at heq
    have hdiv := mul_left_cancel₀ (by positivity : sAlphaSq / (2 * γ) ≠ 0) heq
    rw [div_eq_div_iff (sq_pos_of_pos (by linarith)).ne' (Real.rpow_pos_of_pos hβ _).ne'] at hdiv
    have hsq : ((θs / (1 - νm)) ^ (1 - νm) * (β / νm) ^ νm) ^ 2 = (θs + β) ^ 2 := by
      rw [mul_pow, ← Real.rpow_mul_natCast (div_nonneg hθs.le h1ν.le),
        ← Real.rpow_mul_natCast (div_nonneg hβ.le hν0.le),
        Real.div_rpow hθs.le h1ν.le, Real.div_rpow hβ.le hν0.le,
        show (1 - νm) * (2 : ℕ) = 2 - 2 * νm by norm_num; ring,
        show νm * (2 : ℕ) = 2 * νm by norm_num; ring]
      have hden0 : (1 - νm) ^ (2 - 2 * νm) * νm ^ (2 * νm) ≠ 0 := by positivity
      calc θs ^ (2 - 2 * νm) / (1 - νm) ^ (2 - 2 * νm) * (β ^ (2 * νm) / νm ^ (2 * νm))
          = (θs ^ (2 - 2 * νm) * β ^ (2 * νm)) /
              ((1 - νm) ^ (2 - 2 * νm) * νm ^ (2 * νm)) := by ring
        _ = (θs + β) ^ 2 := by rw [div_eq_iff hden0]; linarith
    have hlin : (θs / (1 - νm)) ^ (1 - νm) * (β / νm) ^ νm = θs + β := by
      have ha : 0 < (θs / (1 - νm)) ^ (1 - νm) * (β / νm) ^ νm := by positivity
      have hb : 0 < θs + β := by linarith
      nlinarith
    rw [← show (1 - νm) * (θs / (1 - νm)) + νm * (β / νm) = θs + β by field_simp] at hlin
    have hiff := (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos h1ν hν0
      (div_nonneg hθs.le h1ν.le) (div_nonneg hβ.le hν0.le) (sub_add_cancel 1 νm)).mp hlin
    rw [preferredOUSpeed_def]; field_simp at hiff ⊢; linarith
  · rintro rfl; rfl

private lemma powerLawFriction_at_coherentOptimalFreq {γ β νm : ℝ}
    (hβ : 0 < β) (hν0 : 0 < νm) (hν1 : νm < 1) :
    frictionSymbol 0 β (fun x ↦ γ * |x| ^ (2 * νm - 2)) (coherentOptimalFreq β νm) =
      γ * β ^ (2 * νm) / (νm ^ νm * (1 - νm) ^ (1 - νm)) := by
  have h1ν : 0 < 1 - νm := sub_pos.mpr hν1
  rw [frictionSymbol_def, coherentOptimalFreq_def, zero_add,
    abs_of_pos (mul_pos hβ (Real.sqrt_pos.mpr (div_pos h1ν hν0))),
    mul_pow, Real.sq_sqrt (div_nonneg h1ν.le hν0.le),
    Real.mul_rpow hβ.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (div_nonneg h1ν.le hν0.le), Real.div_rpow h1ν.le hν0.le,
    show (1 / 2 : ℝ) * (2 * νm - 2) = νm - 1 by ring,
    Real.rpow_sub h1ν, Real.rpow_sub hν0, Real.rpow_one, Real.rpow_one]
  have hβcomb : β ^ 2 * β ^ (2 * νm - 2) = β ^ (2 * νm) := by
    rw [← Real.rpow_natCast β 2, ← Real.rpow_add hβ]; ring_nf
  calc (β ^ 2 + β ^ 2 * ((1 - νm) / νm)) *
        (γ * (β ^ (2 * νm - 2) * ((1 - νm) ^ νm / (1 - νm) / (νm ^ νm / νm))))
      = γ * (β ^ 2 * β ^ (2 * νm - 2)) *
          ((1 + (1 - νm) / νm) * ((1 - νm) ^ νm / (1 - νm) / (νm ^ νm / νm))) := by ring
    _ = γ * β ^ (2 * νm) / (νm ^ νm * (1 - νm) ^ (1 - νm)) := by
        rw [hβcomb, Real.rpow_sub h1ν, Real.rpow_one]; field_simp; ring

/-- Global minimization of the power-law friction symbol at `\omega_\star`. -/
theorem powerLawFriction_ge_at_coherentOptimalFreq {γ β νm ω : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hν0 : 0 < νm) (hν1 : νm < 1) (hω : ω ≠ 0) :
    frictionSymbol 0 β (fun x ↦ γ * |x| ^ (2 * νm - 2)) (coherentOptimalFreq β νm) ≤
      frictionSymbol 0 β (fun x ↦ γ * |x| ^ (2 * νm - 2)) ω := by
  have h1ν : 0 < 1 - νm := sub_pos.mpr hν1
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hν0.le h1ν.le
    (div_nonneg (sq_nonneg β) hν0.le) (div_nonneg (sq_nonneg ω) h1ν.le) (add_sub_cancel νm 1)
  rw [show νm * (β ^ 2 / νm) + (1 - νm) * (ω ^ 2 / (1 - νm)) = β ^ 2 + ω ^ 2 by field_simp,
    Real.div_rpow (sq_nonneg β) hν0.le, Real.div_rpow (sq_nonneg ω) h1ν.le,
    ← sq_abs ω, ← Real.rpow_natCast β 2, ← Real.rpow_natCast |ω| 2,
    ← Real.rpow_mul hβ.le, ← Real.rpow_mul (abs_nonneg ω), Nat.cast_ofNat,
    show 2 * (1 - νm) = 2 - 2 * νm by ring] at hamgm
  rw [powerLawFriction_at_coherentOptimalFreq hβ hν0 hν1, frictionSymbol_def, zero_add]
  have hmul := mul_le_mul_of_nonneg_right hamgm
    (mul_nonneg hγ.le (Real.rpow_nonneg (abs_nonneg ω) (2 * νm - 2)))
  have hcancel : |ω| ^ (2 - 2 * νm) * (γ * |ω| ^ (2 * νm - 2)) = γ := by
    rw [mul_left_comm, ← Real.rpow_add (abs_pos.mpr hω),
      show 2 - 2 * νm + (2 * νm - 2) = 0 by ring, Real.rpow_zero, mul_one]
  calc γ * β ^ (2 * νm) / (νm ^ νm * (1 - νm) ^ (1 - νm))
      = (β ^ (2 * νm) / νm ^ νm / (1 - νm) ^ (1 - νm)) *
          (|ω| ^ (2 - 2 * νm) * (γ * |ω| ^ (2 * νm - 2))) := by rw [hcancel]; ring
    _ = ((β ^ (2 * νm) / νm ^ νm) * (|ω| ^ (2 - 2 * νm) / (1 - νm) ^ (1 - νm))) *
          (γ * |ω| ^ (2 * νm - 2)) := by ring
    _ ≤ (β ^ (2 : ℝ) + |ω| ^ (2 : ℝ)) * (γ * |ω| ^ (2 * νm - 2)) := hmul
    _ = (β ^ 2 + ω ^ 2) * (γ * |ω| ^ (2 * νm - 2)) := by
          rw [show (β : ℝ) ^ (2 : ℝ) = β ^ (2 : ℕ) by norm_cast,
            show |ω| ^ (2 : ℝ) = |ω| ^ (2 : ℕ) by norm_cast, sq_abs]

/-- The signal value benchmark evaluated at `\omega_\star` equals `coherentPowerLawValue`. -/
theorem coherentOptimalFreq_benchmark_eq {sAlphaSq γ β νm : ℝ}
    (hβ : 0 < β) (hν0 : 0 < νm) (hν1 : νm < 1) :
    signalValueBenchmark sAlphaSq
        (frictionSymbol 0 β (fun x ↦ γ * |x| ^ (2 * νm - 2)) (coherentOptimalFreq β νm)) =
      coherentPowerLawValue sAlphaSq γ β νm := by
  rw [signalValueBenchmark_def, coherentPowerLawValue_def,
    powerLawFriction_at_coherentOptimalFreq hβ hν0 hν1]
  field_simp

/-- Even at its preferred decay rate `\theta_s^\star`, every OU predictor falls strictly below
the coherent power-law benchmark. -/
theorem powerLawOUValue_at_preferredSpeed_lt_coherent {sAlphaSq γ β νm : ℝ}
    (hs : 0 < sAlphaSq) (hγ : 0 < γ) (hβ : 0 < β) (hν0 : 0 < νm) (hν1 : νm < 1) :
    powerLawOUValue sAlphaSq γ β νm (preferredOUSpeed β νm) <
      coherentPowerLawValue sAlphaSq γ β νm := by
  have h1ν : 0 < 1 - νm := sub_pos.mpr hν1
  rw [powerLawOUValue_def, preferredOUSpeed_def, coherentPowerLawValue_def,
    show β * ((1 - νm) / νm) = (1 - νm) * (β / νm) by ring,
    show (1 - νm) * (β / νm) + β = β / νm by field_simp; ring,
    interior_max_ratio hβ hν0 hν1]
  have hsplit1 : (1 - νm) ^ (2 - 2 * νm) = (1 - νm) ^ (1 - νm) * (1 - νm) ^ (1 - νm) := by
    rw [← Real.rpow_add h1ν]; ring_nf
  have hsplit2 : νm ^ (2 * νm) = νm ^ νm * νm ^ νm := by rw [← Real.rpow_add hν0]; ring_nf
  have hprod_lt : νm ^ νm * (1 - νm) ^ (1 - νm) < 1 := by
    have hlt1 : νm ^ νm < 1 := Real.rpow_lt_one hν0.le hν1 hν0
    have hlt2 : (1 - νm) ^ (1 - νm) < 1 := Real.rpow_lt_one h1ν.le (sub_lt_self 1 hν0) h1ν
    nlinarith [Real.rpow_pos_of_pos hν0 νm, Real.rpow_pos_of_pos h1ν (1 - νm)]
  rw [hsplit1, hsplit2]
  have hbase : 0 < (sAlphaSq / (2 * γ * β ^ (2 * νm))) * (νm ^ νm * (1 - νm) ^ (1 - νm)) := by
    positivity
  calc (sAlphaSq / (2 * γ)) *
        ((1 - νm) ^ (1 - νm) * (1 - νm) ^ (1 - νm) * (νm ^ νm * νm ^ νm) / β ^ (2 * νm))
      = ((sAlphaSq / (2 * γ * β ^ (2 * νm))) * (νm ^ νm * (1 - νm) ^ (1 - νm))) *
          (νm ^ νm * (1 - νm) ^ (1 - νm)) := by ring
    _ < ((sAlphaSq / (2 * γ * β ^ (2 * νm))) * (νm ^ νm * (1 - νm) ^ (1 - νm))) * 1 :=
        mul_lt_mul_of_pos_left hprod_lt hbase
    _ = (sAlphaSq / (2 * γ * β ^ (2 * νm))) * (νm ^ νm * (1 - νm) ^ (1 - νm)) := mul_one _

/-! ### 3. Bessel OU Optimization, Exponential Gap, and Smoothness Ordering -/

/-- Optimal OU value `v^\star(0, \theta_s) = \frac{s_\alpha^2}{2\gamma}
\frac{(\theta_s + \theta_m)^{2 - 2\nu_m}}{(\theta_s + \beta)^2}`. -/
@[expose] noncomputable def besselOUValue (sAlphaSq γ β θm νm θs : ℝ) : ℝ :=
  (sAlphaSq / (2 * γ)) * ((θs + θm) ^ (2 - 2 * νm) / (θs + β) ^ 2)

/-- Definitional unfolding lemma for `besselOUValue`. -/
theorem besselOUValue_def (sAlphaSq γ β θm νm θs : ℝ) :
    besselOUValue sAlphaSq γ β θm νm θs =
      (sAlphaSq / (2 * γ)) * ((θs + θm) ^ (2 - 2 * νm) / (θs + β) ^ 2) := rfl

/-- Interior maximizer `\theta_s^\star = [(1 - \nu_m)\beta - \theta_m]/\nu_m`. -/
theorem besselOUValue_le_interior_max {sAlphaSq γ β θm νm θs : ℝ}
    (hs : 0 ≤ sAlphaSq) (hγ : 0 < γ) (hβ : 0 < β) (hθm : 0 ≤ θm)
    (hν0 : 0 < νm) (hν1 : νm < 1) (hint : 0 < (1 - νm) * β - θm) (hθs : 0 ≤ θs) :
    besselOUValue sAlphaSq γ β θm νm θs ≤
      besselOUValue sAlphaSq γ β θm νm (((1 - νm) * β - θm) / νm) := by
  have h1ν : 0 < 1 - νm := sub_pos.mpr hν1
  have hβm : 0 < β - θm := by nlinarith
  rw [besselOUValue_def, besselOUValue_def,
    show ((1 - νm) * β - θm) / νm + θm = (1 - νm) * ((β - θm) / νm) by field_simp; ring,
    show ((1 - νm) * β - θm) / νm + β = (β - θm) / νm by field_simp; ring,
    interior_max_ratio hβm hν0 hν1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos hβm _)]
  have hq := shifted_amgm_sq (add_nonneg hθs hθm) hβm hν0 hν1
  rw [show θs + θm + (β - θm) = θs + β by ring, div_le_iff₀ (by positivity)] at hq
  nlinarith

/-- Boundary monotonicity of Bessel OU value when `(1 - \nu_m)\beta \le \theta_m`. -/
theorem besselOUValue_antitone_boundary {sAlphaSq γ β θm νm : ℝ}
    (hs : 0 ≤ sAlphaSq) (hγ : 0 < γ) (hβ : 0 < β)
    (hν0 : 0 < νm) (hν1 : νm < 1) (hbnd : (1 - νm) * β ≤ θm) :
    AntitoneOn (besselOUValue sAlphaSq γ β θm νm) (Set.Ici 0) := by
  intro θ₁ hθ₁ θ₂ hθ₂ h12
  rw [Set.mem_Ici] at hθ₁ hθ₂
  have h1ν : 0 < 1 - νm := sub_pos.mpr hν1
  have hθm_pos : 0 < θm := lt_of_lt_of_le (mul_pos h1ν hβ) hbnd
  have hpos1 : 0 < θ₁ + θm := by linarith
  have hb1 : 0 < θ₁ + β := by linarith
  have hamgm := Real.geom_mean_le_arith_mean2_weighted h1ν.le hν0.le
    (div_nonneg (by linarith : 0 ≤ θ₂ + θm) hpos1.le) zero_le_one (sub_add_cancel 1 νm)
  simp only [Real.one_rpow, mul_one] at hamgm
  have hstep : (1 - νm) * ((θ₂ + θm) / (θ₁ + θm)) + νm ≤ (θ₂ + β) / (θ₁ + β) := by
    have hden_le : (1 - νm) * (θ₁ + β) ≤ θ₁ + θm := by nlinarith
    have hfrac : (1 - νm) * ((θ₂ - θ₁) / (θ₁ + θm)) ≤ (θ₂ - θ₁) / (θ₁ + β) := by
      rw [mul_div_assoc', div_le_div_iff₀ hpos1 hb1]; nlinarith
    linarith [show (1 - νm) * ((θ₂ + θm) / (θ₁ + θm)) + νm =
        1 + (1 - νm) * ((θ₂ - θ₁) / (θ₁ + θm)) by field_simp; ring,
      show (θ₂ + β) / (θ₁ + β) = 1 + (θ₂ - θ₁) / (θ₁ + β) by field_simp; ring]
  have hsq := pow_le_pow_left₀ (by positivity) (hamgm.trans hstep) 2
  rw [← Real.rpow_mul_natCast (div_nonneg (by linarith : 0 ≤ θ₂ + θm) hpos1.le),
    Real.div_rpow (by linarith : 0 ≤ θ₂ + θm) hpos1.le, div_pow,
    show (1 - νm) * (2 : ℕ) = 2 - 2 * νm by norm_num; ring] at hsq
  rw [besselOUValue_def, besselOUValue_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hb1)]
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hpos1 _) (sq_pos_of_pos hb1)] at hsq
  nlinarith [sq_pos_of_pos hb1, sq_pos_of_pos (by linarith : 0 < θ₂ + β),
    Real.rpow_pos_of_pos hpos1 (2 - 2 * νm)]

/-- Information gap `v_{\mathrm{ant}} - v^\star` under pure exponential impact. -/
@[expose] noncomputable def expInformationGap (sAlphaSq γ β θm νs θs : ℝ) : ℝ :=
  let r := θs / β
  let rm := θm / β
  (sAlphaSq / (2 * γ)) * (Real.sqrt Real.pi * Real.Gamma (1 - νs) / Real.Gamma (1 / 2 - νs)) *
    ((rm - 1) ^ 2 * r ^ (1 - 2 * νs) / (1 + r) ^ (2 - 2 * νs))

/-- Definitional unfolding lemma for `expInformationGap`. -/
theorem expInformationGap_def (sAlphaSq γ β θm νs θs : ℝ) :
    expInformationGap sAlphaSq γ β θm νs θs =
      (sAlphaSq / (2 * γ)) * (Real.sqrt Real.pi * Real.Gamma (1 - νs) / Real.Gamma (1 / 2 - νs)) *
        (((θm / β) - 1) ^ 2 * (θs / β) ^ (1 - 2 * νs) / (1 + θs / β) ^ (2 - 2 * νs)) := rfl

/-- The exponential-impact information gap vanishes as `\theta_s \downarrow 0`. -/
theorem expInformationGap_tendsto_zero {sAlphaSq γ β θm νs : ℝ} (hν : νs < 1 / 2) :
    Tendsto (expInformationGap sAlphaSq γ β θm νs) (𝓝[>] 0) (𝓝 0) := by
  have hexp : 0 < 1 - 2 * νs := by linarith
  have hr : Tendsto (fun θs : ℝ ↦ θs / β) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun θs : ℝ ↦ θs / β) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun θs : ℝ ↦ (θs / β) ^ (1 - 2 * νs)) (𝓝[>] 0) (𝓝 0) := by
    have ht := (Real.continuousAt_rpow_const 0 (1 - 2 * νs) (Or.inr hexp.le)).tendsto
    rw [Real.zero_rpow hexp.ne'] at ht; exact ht.comp hr
  have hden : Tendsto (fun θs : ℝ ↦ (1 + θs / β) ^ (2 - 2 * νs)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun r : ℝ ↦ (1 + r) ^ (2 - 2 * νs)) 0 :=
      (Real.continuousAt_rpow_const (1 + (0 : ℝ)) (2 - 2 * νs) (Or.inl (by norm_num))).comp
        (continuousAt_const.add continuousAt_id)
    have ht := hc.tendsto; simp only [add_zero, Real.one_rpow] at ht
    exact ht.comp hr
  have hq : Tendsto (fun θs : ℝ ↦ (θs / β) ^ (1 - 2 * νs) / (1 + θs / β) ^ (2 - 2 * νs))
      (𝓝[>] 0) (𝓝 0) := by
    have hd := hnum.div hden one_ne_zero; rwa [zero_div] at hd
  have hm := hq.const_mul ((sAlphaSq / (2 * γ)) *
    (Real.sqrt Real.pi * Real.Gamma (1 - νs) / Real.Gamma (1 / 2 - νs)) * ((θm / β) - 1) ^ 2)
  rw [mul_zero] at hm
  exact hm.congr fun θs ↦ by rw [expInformationGap_def]; ring

/-- The exponential-impact information gap vanishes as `\theta_s \to \infty`. -/
theorem expInformationGap_tendsto_atTop {sAlphaSq γ β θm νs : ℝ} (hβ : 0 < β) (hν : νs < 1 / 2) :
    Tendsto (expInformationGap sAlphaSq γ β θm νs) atTop (𝓝 0) := by
  have hr : Tendsto (fun θs : ℝ ↦ θs / β) atTop atTop := Filter.tendsto_id.atTop_div_const hβ
  have hq : Tendsto (fun θs : ℝ ↦ (θs / β) ^ (1 - 2 * νs) / (1 + θs / β) ^ (2 - 2 * νs))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp hr) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with θs hθs
      have hr0 : 0 < θs / β := div_pos hθs hβ; positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with θs hθs
      have hr0 : 0 < θs / β := div_pos hθs hβ
      calc (θs / β) ^ (1 - 2 * νs) / (1 + θs / β) ^ (2 - 2 * νs)
          ≤ (θs / β) ^ (1 - 2 * νs) / (θs / β) ^ (2 - 2 * νs) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hr0.le _) (Real.rpow_pos_of_pos hr0 _)
              (Real.rpow_le_rpow hr0.le (by linarith) (by linarith))
        _ = (θs / β)⁻¹ := by rw [← Real.rpow_sub hr0, ← Real.rpow_neg_one]; ring_nf
  have hm := hq.const_mul ((sAlphaSq / (2 * γ)) *
    (Real.sqrt Real.pi * Real.Gamma (1 - νs) / Real.Gamma (1 / 2 - νs)) * ((θm / β) - 1) ^ 2)
  rw [mul_zero] at hm
  exact hm.congr fun θs ↦ by rw [expInformationGap_def]; ring

end Papers.arxiv_2610_24558

end
