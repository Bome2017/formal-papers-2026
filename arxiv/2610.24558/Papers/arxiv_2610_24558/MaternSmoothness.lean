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

public import PaperLib.Analysis.Fourier.MaternKernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2610_24558.Basic
public import Papers.arxiv_2610_24558.SignalValue

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Matérn Smoothness Ordering, Scale Mixtures, and Inventory-Risk Monotonicity

Formalization of Section IV.C and Appendix B.2 of Matteo Smerlak,
*Optimal Trading Filters and the Value of Predictive Signals* (`arXiv:2610.24558v1`):

- Exponential-impact rate-optimized supremum.
- Matérn Beta scale-mixture representation, smoothness
  mixture bound, and monotonicity of rate-optimized value
  in predictor smoothness.
- Gamma scale-mixture identity and full Gaussian spectral limit equality on the Matérn family.
- Rate antitonicity and `s_\alpha^2 / (2\lambda)` supremum under ordinary holdings with inventory
  risk (`\beta = 0, \lambda > 0`).

## Source correspondence

- `\label{eq:expoptimizedvalue}`: `maternNormalizedDensity`, `maternNormalizedDensity_def`,
  `expOptimizedValue_eq`.
- `\label{eq:besselscalemixture}`,
  `\label{eq:preferredexponent}`: `maternBetaScaleMixture`, `spectralFilterObjective`,
  `maternAdaptedValue`, `rateOptimizedValue`, `smoothness_mixture_bound`,
  `rateOptimizedValue_antitone_in_nu`.
- `\label{eq:materngaussianlimit}`: `maternGammaScaleMixture`, `maternGaussianLimit_le`,
  `maternAnticipativeGaussianLimit`, `maternGaussianLimit_eq`.
- Inventory-risk antitonicity and supremum:
  `inventoryRisk_rate_antitone`, `inventoryRisk_sup_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_24558

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-! ### 1. Normalized Matérn Spectral Density and Exponential-Impact Supremum -/

/-- Normalized 1D Matérn power spectral density
`p^{(\theta, \rho)}(\omega) = \frac{\Gamma(\rho)\,\theta^{2\rho - 1}}
{\sqrt{\pi}\,\Gamma(\rho - 1/2)\,(\theta^2 + \omega^2)^\rho}`,
expressed via the canonical `Real.maternSpectralDensity 1 (\rho - 1/2) \theta \omega`. -/
@[expose] noncomputable def maternNormalizedDensity (θ ρ ω : ℝ) : ℝ :=
  Real.maternSpectralDensity 1 (ρ - 1 / 2) θ ω

/-- Closed-form algebraic expression for `maternNormalizedDensity`. -/
theorem maternNormalizedDensity_def (θ ρ ω : ℝ) :
    maternNormalizedDensity θ ρ ω =
      (Real.Gamma ρ * θ ^ (2 * ρ - 1)) /
        (Real.sqrt Real.pi * Real.Gamma (ρ - 1 / 2) * (θ ^ 2 + ω ^ 2) ^ ρ) := by
  unfold maternNormalizedDensity
  rw [Real.maternSpectralDensity_def]
  have h1 : ρ - 1 / 2 + (1 : ℕ) / 2 = ρ := by push_cast; ring
  have h2 : Real.pi ^ ((1 : ℕ) / 2 : ℝ) = Real.sqrt Real.pi := by
    push_cast; exact (Real.sqrt_eq_rpow Real.pi).symm
  have h3 : 2 * (ρ - 1 / 2) = 2 * ρ - 1 := by ring
  have h4 : ‖ω‖ ^ 2 = ω ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  rw [h1, h2, h3, h4]; ring

private lemma maternNormalizedDensity_nonneg {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 1 / 2 < ρ) (ω : ℝ) :
    0 ≤ maternNormalizedDensity θ ρ ω :=
  (Real.maternSpectralDensity_pos 1 (by linarith) hθ ω).le

private lemma maternNormalizedDensity_eq_rpow {θ ρ : ℝ} (hθ : 0 < θ) (ω : ℝ) :
    maternNormalizedDensity θ ρ ω =
      ((Real.Gamma ρ * θ ^ (2 * ρ - 1)) /
        (Real.sqrt Real.pi * Real.Gamma (ρ - 1 / 2) * θ ^ (2 * ρ))) *
      (1 + ω ^ 2 / θ ^ 2) ^ (-ρ) := by
  rw [maternNormalizedDensity_def]
  have h1 : θ ^ 2 + ω ^ 2 = θ ^ 2 * (1 + ω ^ 2 / θ ^ 2) := by
    have hθ2 : θ ^ 2 ≠ 0 := (sq_pos_of_pos hθ).ne'; field_simp
  rw [h1, Real.mul_rpow (sq_nonneg θ) (by positivity),
    ← Real.rpow_two θ, ← Real.rpow_mul hθ.le, Real.rpow_neg (by positivity)]; field_simp

private lemma maternNormalizedDensity_integrable {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 1 / 2 < ρ) :
    Integrable (maternNormalizedDensity θ ρ) := by
  unfold maternNormalizedDensity
  have h := Real.integrable_maternSpectralDensity (E := ℝ) (ν := ρ - 1 / 2) (by linarith) hθ
  rwa [Module.finrank_self] at h

private lemma maternNormalizedDensity_rescale {θ ρ : ℝ} (hθ : 0 < θ) (u : ℝ) :
    θ * maternNormalizedDensity θ ρ (θ * u) = maternNormalizedDensity 1 ρ u := by
  rw [maternNormalizedDensity_def, maternNormalizedDensity_def, Real.one_rpow,
    show θ ^ 2 + (θ * u) ^ 2 = θ ^ 2 * (1 ^ 2 + u ^ 2) by ring,
    Real.mul_rpow (sq_nonneg θ) (by positivity), ← Real.rpow_two θ, ← Real.rpow_mul hθ.le]
  have hθ_rel : θ * θ ^ (2 * ρ - 1) = θ ^ (2 * ρ) := by
    calc θ * θ ^ (2 * ρ - 1) = θ ^ (1 : ℝ) * θ ^ (2 * ρ - 1) := by rw [Real.rpow_one]
      _ = θ ^ (2 * ρ) := by rw [← Real.rpow_add hθ]; ring_nf
  have hθ2ρ : θ ^ (2 * ρ) ≠ 0 := (Real.rpow_pos_of_pos hθ _).ne'
  calc θ * ((Real.Gamma ρ * θ ^ (2 * ρ - 1)) /
        (Real.sqrt Real.pi * Real.Gamma (ρ - 1 / 2) * (θ ^ (2 * ρ) * (1 ^ 2 + u ^ 2) ^ ρ)))
      = ((θ * θ ^ (2 * ρ - 1)) / θ ^ (2 * ρ)) *
          (Real.Gamma ρ / (Real.sqrt Real.pi * Real.Gamma (ρ - 1 / 2) *
            (1 ^ 2 + u ^ 2) ^ ρ)) := by ring
    _ = (Real.Gamma ρ * 1) / (Real.sqrt Real.pi * Real.Gamma (ρ - 1 / 2) *
          (1 ^ 2 + u ^ 2) ^ ρ) := by rw [hθ_rel, div_self hθ2ρ]; ring

private lemma maternNormalizedDensity_integral_eq_one {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 1 / 2 < ρ) :
    ∫ ω : ℝ, maternNormalizedDensity θ ρ ω = 1 := by
  unfold maternNormalizedDensity
  have h := Real.integral_maternSpectralDensity (E := ℝ) (ν := ρ - 1 / 2) (by linarith) hθ
  rwa [Module.finrank_self] at h

/-- Rate-optimized supremum under pure exponential impact equals
`\frac{s_\alpha^2}{2\gamma} \max\{1, \theta_m^2 / \beta^2\}`. -/
theorem expOptimizedValue_eq {sAlphaSq γ β θm νs : ℝ}
    (hs : 0 < sAlphaSq) (hγ : 0 < γ) (hβ : 0 < β) (hθm : 0 < θm) (hν : νs < 1 / 2) :
    let fExp := frictionSymbol 0 β (fun ω ↦ γ / (θm ^ 2 + ω ^ 2))
    let expVal := fun θs ↦
      anticipativeSpectralValue fExp
          (fun ω ↦ 2 * Real.pi * sAlphaSq * maternNormalizedDensity θs (1 - νs) ω) -
        expInformationGap sAlphaSq γ β θm νs θs
    sSup (expVal '' Set.Ioi 0) = (sAlphaSq / (2 * γ)) * max 1 (θm ^ 2 / β ^ 2) := by
  intro fExp expVal
  set M := (sAlphaSq / (2 * γ)) * max 1 (θm ^ 2 / β ^ 2); set ρ := 1 - νs
  have hρ : 1 / 2 < ρ := by dsimp [ρ]; linarith
  have hinv_f : ∀ ω : ℝ, (fExp ω)⁻¹ = (1 / γ) * ((θm ^ 2 + ω ^ 2) / (β ^ 2 + ω ^ 2)) := fun ω ↦ by
    dsimp [fExp]; rw [frictionSymbol_def, zero_add]
    have h1 : 0 < β ^ 2 + ω ^ 2 := by positivity
    have h2 : 0 < θm ^ 2 + ω ^ 2 := by positivity
    field_simp
  have hinv_le : ∀ ω : ℝ, (fExp ω)⁻¹ ≤ (1 / γ) * max 1 (θm ^ 2 / β ^ 2) := fun ω ↦ by
    rw [hinv_f]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    rcases le_total (θm ^ 2 / β ^ 2) 1 with hcase | hcase
    · rw [max_eq_left hcase]; have := (div_le_one (sq_pos_of_pos hβ)).mp hcase; linarith
    · rw [max_eq_right hcase]
      have hscale : (θm ^ 2 / β ^ 2) * (β ^ 2 + ω ^ 2) = θm ^ 2 + (θm ^ 2 / β ^ 2) * ω ^ 2 := by
        have hβ2 : β ^ 2 ≠ 0 := (sq_pos_of_pos hβ).ne'; field_simp
      rw [hscale]; nlinarith [sq_nonneg ω]
  have hgap_nn : ∀ θs > 0, 0 ≤ expInformationGap sAlphaSq γ β θm νs θs := fun θs hθs ↦ by
    rw [expInformationGap_def]
    have hG1 : 0 < Real.Gamma (1 - νs) := Real.Gamma_pos_of_pos (by linarith)
    have hG2 : 0 < Real.Gamma (1 / 2 - νs) := Real.Gamma_pos_of_pos (by linarith)
    have hr : 0 < θs / β := div_pos hθs hβ; positivity
  have hupper : ∀ θs > 0, expVal θs ≤ M := fun θs hθs ↦ by
    dsimp [expVal]
    have hant_le : anticipativeSpectralValue fExp
        (fun ω ↦ 2 * Real.pi * sAlphaSq * maternNormalizedDensity θs ρ ω) ≤ M := by
      rw [anticipativeSpectralValue_def]
      have hint_le : (∫ ω : ℝ, (2 * Real.pi * sAlphaSq * maternNormalizedDensity θs ρ ω) / fExp ω) ≤
          ∫ ω : ℝ, (2 * Real.pi * sAlphaSq * maternNormalizedDensity θs ρ ω) *
            ((1 / γ) * max 1 (θm ^ 2 / β ^ 2)) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω ↦ by
          have hd := maternNormalizedDensity_nonneg hθs hρ ω
          have hf : 0 ≤ fExp ω := by dsimp [fExp]; rw [frictionSymbol_def]; positivity
          positivity) (((maternNormalizedDensity_integrable hθs hρ).const_mul _).mul_const _)
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (hinv_le ω)
              (mul_nonneg (by positivity) (maternNormalizedDensity_nonneg hθs hρ ω)))
      rw [integral_mul_const, integral_const_mul,
        maternNormalizedDensity_integral_eq_one hθs hρ] at hint_le
      calc (1 / (4 * Real.pi)) *
            ∫ ω : ℝ, (2 * Real.pi * sAlphaSq * maternNormalizedDensity θs ρ ω) / fExp ω
          ≤ (1 / (4 * Real.pi)) *
              (2 * Real.pi * sAlphaSq * 1 * ((1 / γ) * max 1 (θm ^ 2 / β ^ 2))) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = M := by dsimp [M]; field_simp; norm_num
    linarith [hgap_nn θs hθs]
  have hant_rescale : ∀ θs > 0,
      anticipativeSpectralValue fExp
        (fun ω ↦ 2 * Real.pi * sAlphaSq * maternNormalizedDensity θs ρ ω) =
      (sAlphaSq / (2 * γ)) *
        ∫ u : ℝ, ((θm ^ 2 + (θs * u) ^ 2) / (β ^ 2 + (θs * u) ^ 2)) *
          maternNormalizedDensity 1 ρ u := fun θs hθs ↦ by
    rw [anticipativeSpectralValue_def]
    have hsub := Measure.integral_comp_mul_left
      (fun ω : ℝ ↦ (2 * Real.pi * sAlphaSq * maternNormalizedDensity θs ρ ω) / fExp ω) θs
    have hmul := congr_arg (fun x : ℝ ↦ θs * x) hsub
    dsimp at hmul
    rw [abs_inv, abs_of_pos hθs, ← mul_assoc, mul_inv_cancel₀ hθs.ne', one_mul] at hmul
    have heq_int : (∫ ω : ℝ, (2 * Real.pi * sAlphaSq * maternNormalizedDensity θs ρ ω) / fExp ω) =
        2 * Real.pi * sAlphaSq * (1 / γ) *
          ∫ u : ℝ, ((θm ^ 2 + (θs * u) ^ 2) / (β ^ 2 + (θs * u) ^ 2)) *
            maternNormalizedDensity 1 ρ u := by
      rw [← hmul, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only; rw [div_eq_mul_inv, hinv_f, ← maternNormalizedDensity_rescale hθs u]; ring
    rw [heq_int]; field_simp; norm_num
  have hmeas_p1 : Measurable (maternNormalizedDensity 1 ρ) := by
    change Measurable (fun ω ↦ maternNormalizedDensity 1 ρ ω)
    simp only [maternNormalizedDensity_def]; fun_prop
  have hdom_gen : ∀ {F : Filter ℝ} [F.NeBot] [F.IsCountablyGenerated],
      (∀ᶠ θs in F, 0 < θs) → ∀ L : ℝ,
      (∀ᵐ u : ℝ, Tendsto (fun θs : ℝ ↦ ((θm ^ 2 + (θs * u) ^ 2) / (β ^ 2 + (θs * u) ^ 2)) *
        maternNormalizedDensity 1 ρ u) F (𝓝 (L * maternNormalizedDensity 1 ρ u))) →
      Tendsto (fun θs : ℝ ↦ anticipativeSpectralValue fExp
        (fun ω ↦ 2 * Real.pi * sAlphaSq * maternNormalizedDensity θs ρ ω)) F
        (𝓝 ((sAlphaSq / (2 * γ)) * L)) := by
    intro F _ _ hF_pos L hpt_lim
    have hdom : Tendsto (fun θs : ℝ ↦
        ∫ u : ℝ, ((θm ^ 2 + (θs * u) ^ 2) / (β ^ 2 + (θs * u) ^ 2)) *
          maternNormalizedDensity 1 ρ u) F (𝓝 L) := by
      have hrew_lim : L = ∫ u : ℝ, L * maternNormalizedDensity 1 ρ u := by
        rw [integral_const_mul, maternNormalizedDensity_integral_eq_one zero_lt_one hρ, mul_one]
      rw [hrew_lim]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (F := fun θs u ↦ ((θm ^ 2 + (θs * u) ^ 2) / (β ^ 2 + (θs * u) ^ 2)) *
          maternNormalizedDensity 1 ρ u)
        (fun u ↦ max 1 (θm ^ 2 / β ^ 2) * maternNormalizedDensity 1 ρ u)
        (Filter.Eventually.of_forall fun θs ↦ Measurable.aestronglyMeasurable (by
          have hm_num : Measurable (fun u : ℝ ↦ θm ^ 2 + (θs * u) ^ 2) := by fun_prop
          have hm_den : Measurable (fun u : ℝ ↦ β ^ 2 + (θs * u) ^ 2) := by fun_prop
          exact (hm_num.div hm_den).mul hmeas_p1)) ?_
        ((maternNormalizedDensity_integrable zero_lt_one hρ).const_mul _) hpt_lim
      filter_upwards [hF_pos] with θs _
      filter_upwards with u
      have hd := maternNormalizedDensity_nonneg zero_lt_one hρ u
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ hd
      have h := hinv_le (θs * u); rw [hinv_f] at h; exact le_of_mul_le_mul_left h (by positivity)
    refine (hdom.const_mul (sAlphaSq / (2 * γ))).congr' ?_
    filter_upwards [hF_pos] with θs hθs; exact (hant_rescale θs hθs).symm
  have hlim_top : Tendsto expVal atTop (𝓝 (sAlphaSq / (2 * γ))) := by
    have hant_lim := hdom_gen (eventually_gt_atTop (0 : ℝ)) 1 (by
      filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬u ≠ 0} = 0)] with u hu
      have hrat : Tendsto (fun θs : ℝ ↦ (θm ^ 2 + (θs * u) ^ 2) / (β ^ 2 + (θs * u) ^ 2))
          atTop (𝓝 1) := by
        have heq : ∀ᶠ θs : ℝ in atTop,
            (θm ^ 2 + (θs * u) ^ 2) / (β ^ 2 + (θs * u) ^ 2) =
              (θm ^ 2 / (θs * u) ^ 2 + 1) / (β ^ 2 / (θs * u) ^ 2 + 1) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with θs hθs
          have hsu : (θs * u) ^ 2 ≠ 0 := by positivity
          field_simp
        refine Tendsto.congr' (Filter.EventuallyEq.symm heq) ?_
        have hsq : Tendsto (fun θs : ℝ ↦ (θs * u) ^ 2) atTop atTop := by
          have hm : Tendsto (fun θs : ℝ ↦ (θs * |u|) ^ 2) atTop atTop :=
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
              (Filter.tendsto_id.atTop_mul_const (abs_pos.mpr hu))
          exact hm.congr fun θs ↦ by simp only [mul_pow, sq_abs]
        have h0 : Tendsto (fun θs : ℝ ↦ ((θs * u) ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hsq
        have h1 : Tendsto (fun θs : ℝ ↦ θm ^ 2 / (θs * u) ^ 2 + 1) atTop (𝓝 1) := by
          simpa [div_eq_mul_inv] using (h0.const_mul (θm ^ 2)).add tendsto_const_nhds
        have h2 : Tendsto (fun θs : ℝ ↦ β ^ 2 / (θs * u) ^ 2 + 1) atTop (𝓝 1) := by
          simpa [div_eq_mul_inv] using (h0.const_mul (β ^ 2)).add tendsto_const_nhds
        have hd := h1.div h2 one_ne_zero; rwa [div_one] at hd
      have hm := hrat.mul_const (maternNormalizedDensity 1 ρ u); simpa [one_mul] using hm)
    rw [mul_one] at hant_lim
    have hs1 := hant_lim.sub
      (expInformationGap_tendsto_atTop (sAlphaSq := sAlphaSq) (γ := γ) (θm := θm) hβ hν)
    rwa [sub_zero] at hs1
  have hlim_zero : Tendsto expVal (𝓝[>] 0) (𝓝 ((sAlphaSq / (2 * γ)) * (θm ^ 2 / β ^ 2))) := by
    have hant_lim := hdom_gen (self_mem_nhdsWithin : ∀ᶠ θs : ℝ in 𝓝[>] 0, θs ∈ Set.Ioi 0)
      (θm ^ 2 / β ^ 2) (by
      filter_upwards with u
      have hc : ContinuousAt (fun θs : ℝ ↦
          ((θm ^ 2 + (θs * u) ^ 2) / (β ^ 2 + (θs * u) ^ 2)) *
            maternNormalizedDensity 1 ρ u) 0 :=
        (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)).mul continuousAt_const
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
    have hs1 := hant_lim.sub
      (expInformationGap_tendsto_zero (sAlphaSq := sAlphaSq) (γ := γ) (β := β) (θm := θm) hν)
    rwa [sub_zero] at hs1
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.Nonempty.image _ ⟨1, zero_lt_one⟩) ?_
    rintro _ ⟨θs, hθs, rfl⟩; exact hupper θs hθs
  · have hbdd : BddAbove (expVal '' Set.Ioi 0) :=
      ⟨M, by rintro _ ⟨θs, hθs, rfl⟩; exact hupper θs hθs⟩
    have h1_le : sAlphaSq / (2 * γ) ≤ sSup (expVal '' Set.Ioi 0) := le_of_tendsto hlim_top
      (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with θs hθs
        exact le_csSup hbdd ⟨θs, hθs, rfl⟩)
    have h2_le : (sAlphaSq / (2 * γ)) * (θm ^ 2 / β ^ 2) ≤ sSup (expVal '' Set.Ioi 0) :=
      le_of_tendsto hlim_zero
        (by filter_upwards [self_mem_nhdsWithin] with θs hθs; exact le_csSup hbdd ⟨θs, hθs, rfl⟩)
    dsimp [M]; rcases le_total (θm ^ 2 / β ^ 2) 1 with hcase | hcase
    · rwa [max_eq_left hcase, mul_one]
    · rwa [max_eq_right hcase]

/-! ### 2. Matérn Beta Scale Mixture and Smoothness Ordering -/

/-- Beta scale-mixture identity:
`p^{(\theta, \rho_1)}(\omega) = \mathbb{E}[p^{(\theta/\sqrt{U}, \rho_2)}(\omega)]`. -/
theorem maternBetaScaleMixture {ρ₁ ρ₂ θ : ℝ}
    (hρ₁ : 1 / 2 < ρ₁) (hρ₂ : ρ₁ < ρ₂) (hθ : 0 < θ) (ω : ℝ) :
    ∫ u in Set.Ioo (0 : ℝ) 1,
        maternNormalizedDensity (θ / √u) ρ₂ ω * betaPDFReal (ρ₁ - 1 / 2) (ρ₂ - ρ₁) u =
      maternNormalizedDensity θ ρ₁ ω := by
  set a := ρ₁ - 1 / 2; set b := ρ₂ - ρ₁
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hab : a + b = ρ₂ - 1 / 2 := by dsimp [a, b]; ring
  have hρ₂_pos : 0 < ρ₂ := by linarith
  set z := ω ^ 2 / (θ ^ 2 + ω ^ 2)
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z < 1 := by dsimp [z]; rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos hθ]
  have hbeta_val : beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (ρ₂ - 1 / 2) := by
    rw [← hab, ← TauCeti.integral_rpow_mul_one_sub_rpow ha hb,
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      Real.betaIntegral_eq_gamma_div ha hb]
  let C₀ := (Real.Gamma ρ₂ * θ ^ (2 * ρ₂ - 1)) /
    (Real.sqrt Real.pi * Real.Gamma (ρ₂ - 1 / 2) * beta a b * (θ ^ 2 + ω ^ 2) ^ ρ₂)
  have hrew : Set.EqOn
      (fun u : ℝ ↦ maternNormalizedDensity (θ / √u) ρ₂ ω * betaPDFReal a b u)
      (fun u : ℝ ↦ C₀ * (u ^ (ρ₁ - 1) * (1 - u) ^ (b - 1) * (1 - z * (1 - u)) ^ (-ρ₂)))
      (Set.Ioo 0 1) := fun u hu ↦ by
    dsimp only
    rw [maternNormalizedDensity_def]; simp only [betaPDFReal, hu.1, hu.2, and_self, ↓reduceIte]
    have hu0 : 0 < u := hu.1; have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have hnum : (θ / √u) ^ (2 * ρ₂ - 1) = θ ^ (2 * ρ₂ - 1) * u ^ (1 / 2 - ρ₂) := by
      rw [Real.div_rpow hθ.le (Real.sqrt_nonneg u), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hu0.le, div_eq_mul_inv, ← Real.rpow_neg hu0.le]
      congr 1; congr 1; ring
    have hden_s : (θ / √u) ^ 2 + ω ^ 2 = u⁻¹ * (θ ^ 2 + ω ^ 2) * (1 - z * (1 - u)) := by
      rw [div_pow, Real.sq_sqrt hu0.le]; dsimp [z]
      have h1 : θ ^ 2 + ω ^ 2 ≠ 0 := by positivity
      have h2 : u ≠ 0 := hu0.ne'; field_simp; ring
    have hden : ((θ / √u) ^ 2 + ω ^ 2) ^ ρ₂ =
        u ^ (-ρ₂) * (θ ^ 2 + ω ^ 2) ^ ρ₂ * (1 - z * (1 - u)) ^ ρ₂ := by
      rw [hden_s, Real.mul_rpow (mul_nonneg (inv_nonneg.mpr hu0.le) (by positivity))
        (by nlinarith [hu1]), Real.mul_rpow (inv_nonneg.mpr hu0.le) (by positivity),
        Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le]
    have hupow : u ^ (1 / 2 - ρ₂) / u ^ (-ρ₂) * u ^ (a - 1) = u ^ (ρ₁ - 1) := by
      rw [← Real.rpow_sub hu0, ← Real.rpow_add hu0]; dsimp [a]; ring_nf
    have hzu1 : 0 ≤ 1 - z * (1 - u) := by nlinarith [hu.2]
    rw [hnum, hden, Real.rpow_neg hzu1, div_eq_mul_inv]
    dsimp [C₀]
    calc Real.Gamma ρ₂ * (θ ^ (2 * ρ₂ - 1) * u ^ (1 / 2 - ρ₂)) *
          (Real.sqrt Real.pi * Real.Gamma (ρ₂ - 1 / 2) *
            (u ^ (-ρ₂) * (θ ^ 2 + ω ^ 2) ^ ρ₂ * (1 - z * (1 - u)) ^ ρ₂))⁻¹ *
          (1 / beta a b * u ^ (a - 1) * (1 - u) ^ (b - 1))
        = ((Real.Gamma ρ₂ * θ ^ (2 * ρ₂ - 1)) /
            (Real.sqrt Real.pi * Real.Gamma (ρ₂ - 1 / 2) * beta a b * (θ ^ 2 + ω ^ 2) ^ ρ₂)) *
            ((u ^ (1 / 2 - ρ₂) / u ^ (-ρ₂) * u ^ (a - 1)) * (1 - u) ^ (b - 1) *
              ((1 - z * (1 - u)) ^ ρ₂)⁻¹) := by
            rw [mul_inv, mul_inv, mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
      _ = ((Real.Gamma ρ₂ * θ ^ (2 * ρ₂ - 1)) /
            (Real.sqrt Real.pi * Real.Gamma (ρ₂ - 1 / 2) * beta a b * (θ ^ 2 + ω ^ 2) ^ ρ₂)) *
            (u ^ (ρ₁ - 1) * (1 - u) ^ (b - 1) * ((1 - z * (1 - u)) ^ ρ₂)⁻¹) := by
          rw [hupow]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hrew, integral_const_mul]
  have hsub : (∫ u in Set.Ioo (0 : ℝ) 1,
      u ^ (ρ₁ - 1) * (1 - u) ^ (b - 1) * (1 - z * (1 - u)) ^ (-ρ₂)) =
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (b - 1) * (1 - t) ^ (ρ₁ - 1) * (1 - z * t) ^ (-ρ₂) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ u ^ (ρ₁ - 1) * (1 - u) ^ (b - 1) * (1 - z * (1 - u)) ^ (-ρ₂)) (1 : ℝ)
        (a := 0) (b := 1)
    simp only [sub_zero, sub_self, sub_sub_cancel] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [hsub]
  let F : ℕ → ℝ → ℝ := fun m t ↦
    ((Real.Gamma (ρ₂ + m) / (Real.Gamma ρ₂ * (m.factorial : ℝ))) * z ^ m) *
      (t ^ (b + m - 1) * (1 - t) ^ (ρ₁ - 1))
  have hF_eval : ∀ m : ℕ, (∫ t in Set.Ioo (0 : ℝ) 1, F m t) =
      (Real.Gamma ρ₁ / Real.Gamma ρ₂) * ((Real.Gamma (b + m) / (m.factorial : ℝ)) * z ^ m) := by
    intro m; dsimp [F]; rw [integral_const_mul,
      Real.betaIntegral_eq_gamma_div (by positivity : 0 < b + m) (by linarith : 0 < ρ₁),
      show b + m + ρ₁ = ρ₂ + m by dsimp [b]; ring]
    have hG : Real.Gamma (ρ₂ + m) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'; field_simp
  have hsum_neg := Real.hasSum_negBinom hb hz0 hz1
  have hF_sum : Summable (fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖F m t‖) := by
    have heq : (fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖F m t‖) =
        fun m : ℕ ↦ (Real.Gamma ρ₁ * Real.Gamma b / Real.Gamma ρ₂) *
          ((Real.Gamma (b + m) / (Real.Gamma b * (m.factorial : ℝ))) * z ^ m) := by
      ext m
      have hnn : Set.EqOn (fun t ↦ ‖F m t‖) (F m) (Set.Ioo 0 1) := fun t ht ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg]; dsimp [F]
        have h1 : 0 < Real.Gamma (ρ₂ + m) := Real.Gamma_pos_of_pos (by positivity)
        have h2 : 0 < Real.Gamma ρ₂ := Real.Gamma_pos_of_pos hρ₂_pos
        have h3 : (0 : ℝ) ≤ m.factorial := Nat.cast_nonneg _
        exact mul_nonneg (mul_nonneg (div_nonneg h1.le (mul_nonneg h2.le h3))
          (pow_nonneg hz0 _)) (mul_nonneg (Real.rpow_nonneg ht.1.le _)
          (Real.rpow_nonneg (sub_pos.mpr ht.2).le _))
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hnn, hF_eval m]
      have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'; field_simp
    rw [heq]; exact hsum_neg.summable.mul_left _
  have htsum_eq : Set.EqOn (fun t ↦ ∑' m : ℕ, F m t)
      (fun t ↦ t ^ (b - 1) * (1 - t) ^ (ρ₁ - 1) * (1 - z * t) ^ (-ρ₂)) (Set.Ioo 0 1) := by
    intro t ht
    dsimp only
    have hzt1 : z * t < 1 := by nlinarith [ht.1, ht.2]
    have hterm : ∀ m : ℕ, F m t = (t ^ (b - 1) * (1 - t) ^ (ρ₁ - 1)) *
        ((Real.Gamma (ρ₂ + m) / (Real.Gamma ρ₂ * (m.factorial : ℝ))) * (z * t) ^ m) := fun m ↦ by
      dsimp [F]
      have htpow : t ^ (b + m - 1) = t ^ (b - 1) * t ^ m := by
        rw [← Real.rpow_natCast t m, ← Real.rpow_add ht.1]; ring_nf
      rw [htpow, mul_pow]; ring
    simp_rw [hterm]; rw [tsum_mul_left,
      ← (Real.hasSum_negBinom hρ₂_pos (mul_nonneg hz0 ht.1.le) hzt1).tsum_eq]
  rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Ioo htsum_eq,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm (fun m : ℕ ↦
      ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := b + m) (b := ρ₁)).mpr
        ⟨by positivity, by linarith⟩).const_mul
          ((Real.Gamma (ρ₂ + m) / (Real.Gamma ρ₂ * (m.factorial : ℝ))) * z ^ m)) hF_sum,
    tsum_congr hF_eval]
  have hsum_val : (∑' m : ℕ, (Real.Gamma ρ₁ / Real.Gamma ρ₂) *
      ((Real.Gamma (b + m) / (m.factorial : ℝ)) * z ^ m)) =
      (Real.Gamma ρ₁ * Real.Gamma b / Real.Gamma ρ₂) * (1 - z) ^ (-b) := by
    have h1 : (fun m : ℕ ↦ (Real.Gamma ρ₁ / Real.Gamma ρ₂) *
        ((Real.Gamma (b + m) / (m.factorial : ℝ)) * z ^ m)) =
        fun m : ℕ ↦ (Real.Gamma ρ₁ * Real.Gamma b / Real.Gamma ρ₂) *
          ((Real.Gamma (b + m) / (Real.Gamma b * (m.factorial : ℝ))) * z ^ m) := by
      ext m; have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'; field_simp
    rw [h1, tsum_mul_left, hsum_neg.tsum_eq]
  have h1z : (1 - z) ^ (-b) = (θ ^ (2 * b))⁻¹ * (θ ^ 2 + ω ^ 2) ^ b := by
    have h1z_eq : 1 - z = θ ^ 2 / (θ ^ 2 + ω ^ 2) := by
      dsimp [z]; have : θ ^ 2 + ω ^ 2 ≠ 0 := (by positivity); field_simp; ring
    have h2b : ((2 : ℕ) : ℝ) * -b = -(2 * b) := by norm_num
    rw [h1z_eq, Real.div_rpow (sq_nonneg θ) (by positivity),
      ← Real.rpow_natCast θ 2, ← Real.rpow_mul hθ.le, h2b,
      Real.rpow_neg hθ.le, Real.rpow_neg (by positivity), div_inv_eq_mul]
  rw [hsum_val]; simp only [C₀]; rw [hbeta_val, h1z, maternNormalizedDensity_def]
  have hθ_comb : θ ^ (2 * ρ₂ - 1) * (θ ^ (2 * b))⁻¹ = θ ^ (2 * ρ₁ - 1) := by
    rw [← Real.rpow_neg hθ.le, ← Real.rpow_add hθ]; dsimp [b]; ring_nf
  have hden_comb : ((θ ^ 2 + ω ^ 2) ^ ρ₂)⁻¹ * (θ ^ 2 + ω ^ 2) ^ b =
      ((θ ^ 2 + ω ^ 2) ^ ρ₁)⁻¹ := by
    rw [← Real.rpow_neg (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_add (by positivity)]; dsimp [b]; ring_nf
  have hG2 : Real.Gamma ρ₂ ≠ 0 := (Real.Gamma_pos_of_pos hρ₂_pos).ne'
  have hGm : Real.Gamma (ρ₂ - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  calc ((Real.Gamma ρ₂ * θ ^ (2 * ρ₂ - 1)) /
        (Real.sqrt Real.pi * Real.Gamma (ρ₂ - 1 / 2) *
          (Real.Gamma a * Real.Gamma b / Real.Gamma (ρ₂ - 1 / 2)) * (θ ^ 2 + ω ^ 2) ^ ρ₂)) *
        ((Real.Gamma ρ₁ * Real.Gamma b / Real.Gamma ρ₂) *
          ((θ ^ (2 * b))⁻¹ * (θ ^ 2 + ω ^ 2) ^ b))
      = (Real.Gamma ρ₂ / Real.Gamma ρ₂) * (Real.Gamma (ρ₂ - 1 / 2) / Real.Gamma (ρ₂ - 1 / 2)) *
          (Real.Gamma b / Real.Gamma b) *
          ((Real.Gamma ρ₁ * (θ ^ (2 * ρ₂ - 1) * (θ ^ (2 * b))⁻¹)) /
            (Real.sqrt Real.pi * Real.Gamma a) *
            (((θ ^ 2 + ω ^ 2) ^ ρ₂)⁻¹ * (θ ^ 2 + ω ^ 2) ^ b)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv,
            mul_inv, inv_inv]; ring
    _ = (Real.Gamma ρ₁ * θ ^ (2 * ρ₁ - 1)) /
          (Real.sqrt Real.pi * Real.Gamma a * (θ ^ 2 + ω ^ 2) ^ ρ₁) := by
          rw [div_self hG2, div_self hGm, div_self hGb, hθ_comb, hden_comb, div_eq_mul_inv]; ring

/-- Spectral quadratic objective `\mathcal{J}_{\widehat{\ell}}(S)`. -/
@[expose] noncomputable def spectralFilterObjective (fHat : ℝ → ℝ) (lHat : ℝ → ℂ) (S : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ ω : ℝ, ((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) * S ω

/-- Optimal adapted Matérn value `v^\star(\nu_s, \theta_s)`. -/
@[expose] noncomputable def maternAdaptedValue (fHat : ℝ → ℝ) (adm : Set (ℝ → ℂ))
    (sAlphaSq νs θs : ℝ) : ℝ :=
  sSup ((fun lHat ↦ spectralFilterObjective fHat lHat
    (fun ω ↦ 2 * Real.pi * sAlphaSq * maternNormalizedDensity θs (1 - νs) ω)) '' adm)

/-- Rate-optimized Matérn value `\bar{v}^\star(\nu_s)`. -/
@[expose] noncomputable def rateOptimizedValue (fHat : ℝ → ℝ) (adm : Set (ℝ → ℂ))
    (sAlphaSq νs : ℝ) : ℝ :=
  sSup ((fun θs ↦ maternAdaptedValue fHat adm sAlphaSq νs θs) '' Set.Ioi 0)

private lemma filter_integrand_le_benchmark {fHat : ℝ → ℝ} {fMin : ℝ}
    (hfMin : 0 < fMin) (hf_lower : ∀ ω, fMin ≤ fHat ω) (lHat : ℝ → ℂ) (ω : ℝ) :
    (lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2 ≤ 1 / (2 * fMin) := by
  have hre : (lHat ω).re ≤ ‖lHat ω‖ := Complex.re_le_norm (lHat ω)
  have hf : fMin * ‖lHat ω‖ ^ 2 ≤ fHat ω * ‖lHat ω‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (hf_lower ω) (sq_nonneg _)
  have hsq : 0 ≤ fMin * (‖lHat ω‖ - 1 / fMin) ^ 2 := by positivity
  have hne : fMin ≠ 0 := hfMin.ne'
  have hexp : fMin * (‖lHat ω‖ - 1 / fMin) ^ 2 =
      fMin * ‖lHat ω‖ ^ 2 - 2 * ‖lHat ω‖ + 1 / fMin := by field_simp; ring
  have h1 : 2 * ‖lHat ω‖ - fMin * ‖lHat ω‖ ^ 2 ≤ 1 / fMin := by linarith
  have h2 : 2 * (lHat ω).re - fHat ω * ‖lHat ω‖ ^ 2 ≤ 1 / fMin := by linarith
  have h3 : fMin * (2 * (lHat ω).re - fHat ω * ‖lHat ω‖ ^ 2) ≤ 1 := by
    calc fMin * (2 * (lHat ω).re - fHat ω * ‖lHat ω‖ ^ 2)
        ≤ fMin * (1 / fMin) := mul_le_mul_of_nonneg_left h2 hfMin.le
      _ = 1 := mul_one_div_cancel hne
  rw [le_div_iff₀ (by positivity)]; linarith

private lemma spectralFilterObjective_le_benchmark {fHat : ℝ → ℝ}
    {fMin sAlphaSq νs θs : ℝ} (hfMin : 0 < fMin) (hf_lower : ∀ ω, fMin ≤ fHat ω)
    (hs : 0 ≤ sAlphaSq) (hν : νs < 1 / 2) (hθs : 0 < θs) (lHat : ℝ → ℂ) :
    spectralFilterObjective fHat lHat
      (fun ω ↦ 2 * Real.pi * sAlphaSq * maternNormalizedDensity θs (1 - νs) ω) ≤
      sAlphaSq / (2 * fMin) := by
  dsimp [spectralFilterObjective]
  have hρ : 1 / 2 < 1 - νs := by linarith
  have hint : (∫ ω : ℝ, ((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) *
      (2 * Real.pi * sAlphaSq * maternNormalizedDensity θs (1 - νs) ω)) ≤
      ∫ ω : ℝ, (1 / (2 * fMin)) *
        (2 * Real.pi * sAlphaSq * maternNormalizedDensity θs (1 - νs) ω) := by
    by_cases hi : Integrable (fun ω : ℝ ↦
        ((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) *
          (2 * Real.pi * sAlphaSq * maternNormalizedDensity θs (1 - νs) ω))
    · refine integral_mono hi
        (((maternNormalizedDensity_integrable hθs hρ).const_mul _).const_mul _) ?_
      intro ω
      exact mul_le_mul_of_nonneg_right (filter_integrand_le_benchmark hfMin hf_lower lHat ω)
        (mul_nonneg (by positivity) (maternNormalizedDensity_nonneg hθs hρ ω))
    · rw [integral_undef hi]
      exact integral_nonneg fun ω ↦ mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (maternNormalizedDensity_nonneg hθs hρ ω))
  rw [integral_const_mul, integral_const_mul,
    maternNormalizedDensity_integral_eq_one hθs hρ] at hint
  calc (1 / (2 * Real.pi)) * ∫ ω : ℝ, ((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) *
        (2 * Real.pi * sAlphaSq * maternNormalizedDensity θs (1 - νs) ω)
      ≤ (1 / (2 * Real.pi)) * ((1 / (2 * fMin)) * (2 * Real.pi * sAlphaSq * 1)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = sAlphaSq / (2 * fMin) := by field_simp

private lemma maternAdaptedValue_bddAbove {fHat : ℝ → ℝ} {adm : Set (ℝ → ℂ)}
    {fMin sAlphaSq νs θs : ℝ} (hfMin : 0 < fMin) (hf_lower : ∀ ω, fMin ≤ fHat ω)
    (hs : 0 ≤ sAlphaSq) (hν : νs < 1 / 2) (hθs : 0 < θs) :
    BddAbove ((fun lHat ↦ spectralFilterObjective fHat lHat
      (fun ω ↦ 2 * Real.pi * sAlphaSq * maternNormalizedDensity θs (1 - νs) ω)) '' adm) :=
  ⟨sAlphaSq / (2 * fMin), by
    rintro _ ⟨lHat, _, rfl⟩
    exact spectralFilterObjective_le_benchmark hfMin hf_lower hs hν hθs lHat⟩

private lemma rateOptimizedValue_bddAbove {fHat : ℝ → ℝ} {adm : Set (ℝ → ℂ)}
    {fMin sAlphaSq νs : ℝ} (hfMin : 0 < fMin) (hf_lower : ∀ ω, fMin ≤ fHat ω)
    (hs : 0 ≤ sAlphaSq) (h0 : (0 : ℝ → ℂ) ∈ adm) (hν : νs < 1 / 2) :
    BddAbove ((fun θs ↦ maternAdaptedValue fHat adm sAlphaSq νs θs) '' Set.Ioi 0) := by
  refine ⟨sAlphaSq / (2 * fMin), ?_⟩
  rintro _ ⟨θs, hθs, rfl⟩
  refine csSup_le ⟨0, ⟨0, h0, by simp [spectralFilterObjective]⟩⟩ ?_
  rintro _ ⟨lHat, _, rfl⟩
  exact spectralFilterObjective_le_benchmark hfMin hf_lower hs hν hθs lHat

private lemma spectralFilterObjective_rescale {fHat : ℝ → ℝ} (lHat : ℝ → ℂ)
    {sAlphaSq θ ρ : ℝ} (hθ : 0 < θ) :
    spectralFilterObjective fHat lHat
        (fun ω ↦ 2 * Real.pi * sAlphaSq * maternNormalizedDensity θ ρ ω) =
      sAlphaSq * ∫ u : ℝ, ((lHat (θ * u)).re - (1 / 2 : ℝ) * fHat (θ * u) * ‖lHat (θ * u)‖ ^ 2) *
        maternNormalizedDensity 1 ρ u := by
  dsimp [spectralFilterObjective]
  have hsub := Measure.integral_comp_mul_left
    (fun ω : ℝ ↦ ((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) *
      (2 * Real.pi * sAlphaSq * maternNormalizedDensity θ ρ ω)) θ
  have hmul := congr_arg (fun x : ℝ ↦ θ * x) hsub
  simp only [smul_eq_mul, abs_inv, abs_of_pos hθ] at hmul
  rw [← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul] at hmul
  have heq : (∫ ω : ℝ, ((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) *
      (2 * Real.pi * sAlphaSq * maternNormalizedDensity θ ρ ω)) =
      (2 * Real.pi * sAlphaSq) *
        ∫ u : ℝ, ((lHat (θ * u)).re - (1 / 2 : ℝ) * fHat (θ * u) * ‖lHat (θ * u)‖ ^ 2) *
          maternNormalizedDensity 1 ρ u := by
    rw [← hmul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [← maternNormalizedDensity_rescale hθ u]; ring
  rw [heq]; field_simp

private lemma betaPDFReal_integral_Ioo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in Set.Ioo (0 : ℝ) 1, betaPDFReal a b u = 1 := by
  have heq : Set.EqOn (betaPDFReal a b)
      (fun u ↦ (1 / beta a b) * (u ^ (a - 1) * (1 - u) ^ (b - 1))) (Set.Ioo 0 1) := fun u hu ↦ by
    simp [betaPDFReal, hu.1, hu.2]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo heq, integral_const_mul,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow ha hb, one_div_mul_cancel (beta_pos ha hb).ne']

/-- Smoothness scale-mixture inequality:
`v^\star(\nu_1, \theta) \le \bar{v}^\star(\nu_2)` for `\nu_2 < \nu_1 < 1/2`. -/
theorem smoothness_mixture_bound {fHat : ℝ → ℝ} {adm : Set (ℝ → ℂ)}
    {fMin sAlphaSq ν₁ ν₂ θ : ℝ}
    (hfMin : 0 < fMin) (hf_lower : ∀ ω, fMin ≤ fHat ω)
    (hs : 0 < sAlphaSq) (h0 : (0 : ℝ → ℂ) ∈ adm)
    (hadm_meas : ∀ lHat ∈ adm, Measurable lHat) (hf_meas : Measurable fHat)
    (hadm_int : ∀ lHat ∈ adm, ∀ θ' > 0, ∀ ρ' > 1 / 2, Integrable (fun ω : ℝ ↦
      ((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) *
        maternNormalizedDensity θ' ρ' ω))
    (hν12 : ν₂ < ν₁) (hν1 : ν₁ < 1 / 2) (hθ : 0 < θ) :
    maternAdaptedValue fHat adm sAlphaSq ν₁ θ ≤
      rateOptimizedValue fHat adm sAlphaSq ν₂ := by
  set ρ₁ := 1 - ν₁; set ρ₂ := 1 - ν₂; set a := ρ₁ - 1 / 2; set b := ρ₂ - ρ₁
  have hρ₁ : 1 / 2 < ρ₁ := by dsimp [ρ₁]; linarith
  have hρ₂ : ρ₁ < ρ₂ := by dsimp [ρ₁, ρ₂]; linarith
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hrate_bdd :=
    rateOptimizedValue_bddAbove (adm := adm) hfMin hf_lower hs.le h0 (hν12.trans hν1)
  have hrate_le_M : rateOptimizedValue fHat adm sAlphaSq ν₂ ≤ sAlphaSq / (2 * fMin) :=
    csSup_le (Set.Nonempty.image _ ⟨1, zero_lt_one⟩) (by
      rintro _ ⟨θs, hθs, rfl⟩
      exact csSup_le ⟨0, ⟨0, h0, by simp [spectralFilterObjective]⟩⟩ (by
        rintro _ ⟨l', _, rfl⟩
        exact spectralFilterObjective_le_benchmark hfMin hf_lower hs.le (hν12.trans hν1) hθs l'))
  refine csSup_le ⟨0, ⟨0, h0, by simp [spectralFilterObjective]⟩⟩ ?_
  rintro _ ⟨lHat, hlHat, rfl⟩
  set M := sAlphaSq / (2 * fMin)
  let g : ℝ → ℝ := fun ω ↦ M - ((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) * sAlphaSq
  have hg_nn : ∀ ω : ℝ, 0 ≤ g ω := fun ω ↦ by
    dsimp [g, M]; have := filter_integrand_le_benchmark hfMin hf_lower lHat ω
    have : ((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) * sAlphaSq ≤
        (1 / (2 * fMin)) * sAlphaSq := mul_le_mul_of_nonneg_right this hs.le
    linarith [show (1 / (2 * fMin)) * sAlphaSq = sAlphaSq / (2 * fMin) by ring]
  have hg_meas : Measurable g := by have := hadm_meas lHat hlHat; dsimp [g]; fun_prop
  have hg_int_any : ∀ θ' > 0, ∀ ρ' > 1 / 2,
      Integrable (fun ω ↦ g ω * maternNormalizedDensity θ' ρ' ω) := fun θ' hθ' ρ' hρ' ↦ by
    have hr : (fun ω ↦ g ω * maternNormalizedDensity θ' ρ' ω) =
        fun ω ↦ M * maternNormalizedDensity θ' ρ' ω -
          sAlphaSq * (((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) *
            maternNormalizedDensity θ' ρ' ω) := by ext ω; dsimp [g]; ring
    rw [hr]; exact ((maternNormalizedDensity_integrable hθ' hρ').const_mul M).sub
      ((hadm_int lHat hlHat θ' hθ' ρ' hρ').const_mul sAlphaSq)
  have hg_eval_any : ∀ θ' > 0, ∀ ρ' > 1 / 2,
      ∫ ω : ℝ, g ω * maternNormalizedDensity θ' ρ' ω =
        M - spectralFilterObjective fHat lHat
          (fun ω ↦ 2 * Real.pi * sAlphaSq * maternNormalizedDensity θ' ρ' ω) := by
    intro θ' hθ' ρ' hρ'
    have hr : (fun ω ↦ g ω * maternNormalizedDensity θ' ρ' ω) =
        fun ω ↦ M * maternNormalizedDensity θ' ρ' ω -
          (1 / (2 * Real.pi)) * (((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) *
            (2 * Real.pi * sAlphaSq * maternNormalizedDensity θ' ρ' ω)) := by
      ext ω; dsimp [g]; field_simp
    have hi2 : Integrable (fun ω ↦ ((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) *
        (2 * Real.pi * sAlphaSq * maternNormalizedDensity θ' ρ' ω)) :=
      ((hadm_int lHat hlHat θ' hθ' ρ' hρ').const_mul (2 * Real.pi * sAlphaSq)).congr
        (Filter.Eventually.of_forall fun ω ↦ by ring)
    rw [hr, integral_sub ((maternNormalizedDensity_integrable hθ' hρ').const_mul M)
        (hi2.const_mul _),
      integral_const_mul, maternNormalizedDensity_integral_eq_one hθ' hρ', mul_one,
      integral_const_mul]; dsimp [spectralFilterObjective]
  let kern : ℝ → ℝ → ℝ≥0∞ := fun u ω ↦
    ENNReal.ofReal (g ω * maternNormalizedDensity (θ / √u) ρ₂ ω * betaPDFReal a b u)
  have hm_prod : Measurable (Function.uncurry kern) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ g p.2) := hg_meas.comp measurable_snd
    have h2 : Measurable (fun p : ℝ × ℝ ↦ maternNormalizedDensity (θ / √p.1) ρ₂ p.2) := by
      simp only [maternNormalizedDensity_def]; fun_prop
    have h3 : Measurable (fun p : ℝ × ℝ ↦ betaPDFReal a b p.1) :=
      (measurable_betaPDFReal a b).comp measurable_fst
    exact ENNReal.measurable_ofReal.comp ((h1.mul h2).mul h3)
  have hswap := MeasureTheory.lintegral_lintegral_swap
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (ν := volume) hm_prod.aemeasurable
  have hb_int : IntegrableOn (betaPDFReal a b) (Set.Ioo 0 1) := by
    have heq_b : Set.EqOn (betaPDFReal a b)
        (fun u ↦ (1 / beta a b) * (u ^ (a - 1) * (1 - u) ^ (b - 1))) (Set.Ioo 0 1) := fun u hu ↦ by
      simp [betaPDFReal, hu.1, hu.2]; ring
    exact IntegrableOn.congr_fun
      ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩).const_mul _)
      heq_b.symm measurableSet_Ioo
  have hrhs_eval : (∫⁻ ω : ℝ, ∫⁻ u in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (g ω * maternNormalizedDensity (θ / √u) ρ₂ ω * betaPDFReal a b u)) =
      ENNReal.ofReal (M - spectralFilterObjective fHat lHat
        (fun ω ↦ 2 * Real.pi * sAlphaSq * maternNormalizedDensity θ ρ₁ ω)) := by
    have hinner : ∀ ω : ℝ, (∫⁻ u in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (g ω * maternNormalizedDensity (θ / √u) ρ₂ ω * betaPDFReal a b u)) =
        ENNReal.ofReal (g ω * maternNormalizedDensity θ ρ₁ ω) := fun ω ↦ by
      have hrew : ∀ u : ℝ, g ω * maternNormalizedDensity (θ / √u) ρ₂ ω * betaPDFReal a b u =
          g ω * (maternNormalizedDensity (θ / √u) ρ₂ ω * betaPDFReal a b u) := fun _ ↦ by ring
      simp_rw [hrew, ENNReal.ofReal_mul (hg_nn ω), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hint_b : IntegrableOn (fun u ↦ maternNormalizedDensity (θ / √u) ρ₂ ω * betaPDFReal a b u)
          (Set.Ioo 0 1) := by
        refine (hb_int.const_mul ((Real.Gamma ρ₂ * (1 / θ)) /
            (Real.sqrt Real.pi * Real.Gamma (ρ₂ - 1 / 2)))).mono'
          (Measurable.aestronglyMeasurable (by
            have : Measurable (betaPDFReal a b) := measurable_betaPDFReal a b
            simp only [maternNormalizedDensity_def]; fun_prop)) ?_
        rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with u hu
        have hθu : 0 < θ / √u := div_pos hθ (Real.sqrt_pos.mpr hu.1)
        have hbn : 0 ≤ betaPDFReal a b u := TauCeti.Probability.betaPDFReal_nonneg ha hb u
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (maternNormalizedDensity_nonneg hθu (hρ₁.trans hρ₂) ω) hbn)]
        refine mul_le_mul_of_nonneg_right ?_ hbn
        rw [maternNormalizedDensity_def]
        have hG1 : 0 < Real.Gamma ρ₂ := Real.Gamma_pos_of_pos (by linarith)
        have hG2 : 0 < Real.Gamma (ρ₂ - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
        have hlow : (θ / √u) ^ (2 * ρ₂) ≤ ((θ / √u) ^ 2 + ω ^ 2) ^ ρ₂ := by
          rw [← Real.rpow_two (θ / √u), Real.rpow_mul hθu.le]
          exact Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg ω]) (by linarith)
        have h1 := div_le_div_of_nonneg_left
          (by positivity : 0 ≤ Real.Gamma ρ₂ * (θ / √u) ^ (2 * ρ₂ - 1))
          (by positivity : 0 < Real.sqrt Real.pi * Real.Gamma (ρ₂ - 1 / 2) * (θ / √u) ^ (2 * ρ₂))
          (mul_le_mul_of_nonneg_left hlow
            (by positivity : 0 ≤ Real.sqrt Real.pi * Real.Gamma (ρ₂ - 1 / 2)))
        have hratio : (θ / √u) ^ (2 * ρ₂ - 1) / (θ / √u) ^ (2 * ρ₂) = √u / θ := by
          rw [← Real.rpow_sub hθu, show 2 * ρ₂ - 1 - 2 * ρ₂ = (-1 : ℝ) by ring,
            Real.rpow_neg_one, inv_div]
        have hsqrt_le : √u ≤ 1 := by calc √u ≤ √1 := Real.sqrt_le_sqrt hu.2.le
                                        _ = 1 := Real.sqrt_one
        calc (Real.Gamma ρ₂ * (θ / √u) ^ (2 * ρ₂ - 1)) /
              (Real.sqrt Real.pi * Real.Gamma (ρ₂ - 1 / 2) * ((θ / √u) ^ 2 + ω ^ 2) ^ ρ₂)
            ≤ (Real.Gamma ρ₂ * (θ / √u) ^ (2 * ρ₂ - 1)) /
                (Real.sqrt Real.pi * Real.Gamma (ρ₂ - 1 / 2) * (θ / √u) ^ (2 * ρ₂)) := h1
          _ = (Real.Gamma ρ₂ * ((θ / √u) ^ (2 * ρ₂ - 1) / (θ / √u) ^ (2 * ρ₂))) /
                (Real.sqrt Real.pi * Real.Gamma (ρ₂ - 1 / 2)) := by ring
          _ ≤ (Real.Gamma ρ₂ * (1 / θ)) / (Real.sqrt Real.pi * Real.Gamma (ρ₂ - 1 / 2)) := by
              rw [hratio]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hsqrt_le hθ.le) hG1.le) (by positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_b
        (Filter.Eventually.of_forall fun u ↦ by
          by_cases hu : 0 < u
          · exact mul_nonneg (maternNormalizedDensity_nonneg (div_pos hθ (Real.sqrt_pos.mpr hu))
              (hρ₁.trans hρ₂) ω) (TauCeti.Probability.betaPDFReal_nonneg ha hb u)
          · simp [betaPDFReal, hu]),
        maternBetaScaleMixture hρ₁ hρ₂ hθ ω]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal (hg_int_any θ hθ ρ₁ hρ₁)
        (Filter.Eventually.of_forall fun ω ↦
          mul_nonneg (hg_nn ω) (maternNormalizedDensity_nonneg hθ hρ₁ ω)),
      hg_eval_any θ hθ ρ₁ hρ₁]
  have hlhs_ge : ENNReal.ofReal (M - rateOptimizedValue fHat adm sAlphaSq ν₂) ≤
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ∫⁻ ω : ℝ,
        ENNReal.ofReal (g ω * maternNormalizedDensity (θ / √u) ρ₂ ω * betaPDFReal a b u) := by
    have hM_ge : 0 ≤ M - rateOptimizedValue fHat adm sAlphaSq ν₂ := by linarith
    have hpoint : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((M - rateOptimizedValue fHat adm sAlphaSq ν₂) * betaPDFReal a b u) ≤
        ∫⁻ ω : ℝ,
          ENNReal.ofReal (g ω * maternNormalizedDensity (θ / √u) ρ₂ ω * betaPDFReal a b u) := by
      intro u hu
      have hθu : 0 < θ / √u := div_pos hθ (Real.sqrt_pos.mpr hu.1)
      have hb_nn : 0 ≤ betaPDFReal a b u := TauCeti.Probability.betaPDFReal_nonneg ha hb u
      have hrew : ∀ ω : ℝ, g ω * maternNormalizedDensity (θ / √u) ρ₂ ω * betaPDFReal a b u =
          betaPDFReal a b u * (g ω * maternNormalizedDensity (θ / √u) ρ₂ ω) := fun _ ↦ by ring
      simp_rw [hrew, ENNReal.ofReal_mul hb_nn, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [ENNReal.ofReal_mul hM_ge, mul_comm _ (ENNReal.ofReal (betaPDFReal a b u))]
      refine mul_le_mul_of_nonneg_left ?_ (bot_le : (0 : ℝ≥0∞) ≤ _)
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int_any (θ / √u) hθu ρ₂ (hρ₁.trans hρ₂))
        (Filter.Eventually.of_forall fun ω ↦
          mul_nonneg (hg_nn ω) (maternNormalizedDensity_nonneg hθu (hρ₁.trans hρ₂) ω)),
        hg_eval_any (θ / √u) hθu ρ₂ (hρ₁.trans hρ₂)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle_opt := le_csSup_of_le hrate_bdd ⟨θ / √u, hθu, rfl⟩
        (le_csSup (maternAdaptedValue_bddAbove hfMin hf_lower hs.le (hν12.trans hν1) hθu)
          ⟨lHat, hlHat, rfl⟩)
      change spectralFilterObjective fHat lHat
        (fun ω ↦ 2 * Real.pi * sAlphaSq * maternNormalizedDensity (θ / √u) ρ₂ ω) ≤
        rateOptimizedValue fHat adm sAlphaSq ν₂ at hle_opt
      linarith
    calc ENNReal.ofReal (M - rateOptimizedValue fHat adm sAlphaSq ν₂)
        = ∫⁻ u in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((M - rateOptimizedValue fHat adm sAlphaSq ν₂) * betaPDFReal a b u) := by
          simp_rw [ENNReal.ofReal_mul hM_ge, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rw [← ofReal_integral_eq_lintegral_ofReal hb_int
            (Filter.Eventually.of_forall fun _ ↦ TauCeti.Probability.betaPDFReal_nonneg ha hb _),
            betaPDFReal_integral_Ioo ha hb, ENNReal.ofReal_one, mul_one]
      _ ≤ ∫⁻ u in Set.Ioo (0 : ℝ) 1, ∫⁻ ω : ℝ,
            ENNReal.ofReal (g ω * maternNormalizedDensity (θ / √u) ρ₂ ω * betaPDFReal a b u) :=
          setLIntegral_mono' measurableSet_Ioo hpoint
  have hle_real : M - rateOptimizedValue fHat adm sAlphaSq ν₂ ≤
      M - spectralFilterObjective fHat lHat
        (fun ω ↦ 2 * Real.pi * sAlphaSq * maternNormalizedDensity θ ρ₁ ω) := by
    have h1 := spectralFilterObjective_le_benchmark hfMin hf_lower hs.le hν1 hθ lHat
    change spectralFilterObjective fHat lHat
      (fun ω ↦ 2 * Real.pi * sAlphaSq * maternNormalizedDensity θ ρ₁ ω) ≤ M at h1
    rw [← ENNReal.ofReal_le_ofReal_iff (by linarith), ← hrhs_eval]
    exact hlhs_ge.trans_eq hswap
  linarith

/-- Monotonicity of rate-optimized value with respect to smoothness: `\bar{v}^\star(\nu_1) \le
\bar{v}^\star(\nu_2)` for
`\nu_2 \le \nu_1 < 1/2`. -/
theorem rateOptimizedValue_antitone_in_nu {fHat : ℝ → ℝ} {adm : Set (ℝ → ℂ)}
    {fMin sAlphaSq ν₁ ν₂ : ℝ}
    (hfMin : 0 < fMin) (hf_lower : ∀ ω, fMin ≤ fHat ω)
    (hs : 0 < sAlphaSq) (h0 : (0 : ℝ → ℂ) ∈ adm)
    (hadm_meas : ∀ lHat ∈ adm, Measurable lHat) (hf_meas : Measurable fHat)
    (hadm_int : ∀ lHat ∈ adm, ∀ θ' > 0, ∀ ρ' > 1 / 2, Integrable (fun ω : ℝ ↦
      ((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) *
        maternNormalizedDensity θ' ρ' ω))
    (hν12 : ν₂ ≤ ν₁) (hν1 : ν₁ < 1 / 2) :
    rateOptimizedValue fHat adm sAlphaSq ν₁ ≤
      rateOptimizedValue fHat adm sAlphaSq ν₂ := by
  rcases eq_or_lt_of_le hν12 with rfl | hlt
  · exact le_rfl
  · refine csSup_le (Set.Nonempty.image _ ⟨1, zero_lt_one⟩) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact smoothness_mixture_bound hfMin hf_lower hs h0 hadm_meas hf_meas hadm_int hlt hν1 hθ

/-! ### 3. Gaussian Spectral Upper Bound and Inventory-Risk Monotonicity -/

private lemma gamma_gaussian_integrand_eq {θ ρ ω z : ℝ}
    (hθ : 0 < θ) (hρ : 1 / 2 < ρ) (hz0 : 0 < z) :
    (Real.exp (-ω ^ 2 / (θ / √z) ^ 2) / (Real.sqrt Real.pi * (θ / √z))) *
      gammaPDFReal (ρ - 1 / 2) 1 z =
      (1 / (Real.sqrt Real.pi * θ * Real.Gamma (ρ - 1 / 2))) *
        (z ^ (ρ - 1) * Real.exp (-((1 + ω ^ 2 / θ ^ 2) * z))) := by
  have hG : 0 < Real.Gamma (ρ - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hz0.le, Real.one_rpow, one_mul]
  have hsqrt_pow : √z * z ^ (ρ - 1 / 2 - 1) = z ^ (ρ - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hz0]; ring_nf
  have hexp_comb : Real.exp (-ω ^ 2 / (θ / √z) ^ 2) * Real.exp (-z) =
      Real.exp (-((1 + ω ^ 2 / θ ^ 2) * z)) := by
    rw [← Real.exp_add]; congr 1; rw [div_pow, Real.sq_sqrt hz0.le]
    have hθ2 : θ ^ 2 ≠ 0 := (sq_pos_of_pos hθ).ne'; field_simp; ring
  have hθ0 := hθ.ne'; have hsq0 := (Real.sqrt_pos.mpr hz0).ne'
  have hrew1 : (Real.exp (-ω ^ 2 / (θ / √z) ^ 2) / (Real.sqrt Real.pi * (θ / √z))) *
      (1 / Real.Gamma (ρ - 1 / 2) * z ^ (ρ - 1 / 2 - 1) * Real.exp (-z)) =
      (1 / (Real.sqrt Real.pi * θ * Real.Gamma (ρ - 1 / 2))) *
        ((√z * z ^ (ρ - 1 / 2 - 1)) *
          (Real.exp (-ω ^ 2 / (θ / √z) ^ 2) * Real.exp (-z))) := by field_simp
  rw [hrew1, hsqrt_pow, hexp_comb]

/-- Gamma scale-mixture representation:
`p^{(\theta, \rho)}(\omega) = \mathbb{E}_Z\left[\frac{e^{-\omega^2 / (\theta/\sqrt{Z})^2}}
{\sqrt{\pi}(\theta/\sqrt{Z})}\right]`. -/
theorem maternGammaScaleMixture {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 1 / 2 < ρ) (ω : ℝ) :
    ∫ z in Set.Ioi (0 : ℝ),
        (Real.exp (-ω ^ 2 / (θ / √z) ^ 2) / (Real.sqrt Real.pi * (θ / √z))) *
          gammaPDFReal (ρ - 1 / 2) 1 z =
      maternNormalizedDensity θ ρ ω := by
  have hG : 0 < Real.Gamma (ρ - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (fun z hz ↦ gamma_gaussian_integrand_eq hθ hρ hz), integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < ρ) (by positivity),
    maternNormalizedDensity_def]
  have hrate : (1 / (1 + ω ^ 2 / θ ^ 2)) ^ ρ = θ ^ (2 * ρ) / (θ ^ 2 + ω ^ 2) ^ ρ := by
    have h1 : 1 / (1 + ω ^ 2 / θ ^ 2) = θ ^ 2 / (θ ^ 2 + ω ^ 2) := by
      have hθ2 : θ ^ 2 ≠ 0 := (sq_pos_of_pos hθ).ne'; field_simp
    rw [h1, Real.div_rpow (sq_nonneg θ) (by positivity), ← Real.rpow_two θ, Real.rpow_mul hθ.le]
  rw [hrate]
  have hθ_rel : θ ^ (2 * ρ) / θ = θ ^ (2 * ρ - 1) := by rw [Real.rpow_sub hθ, Real.rpow_one]
  calc (1 / (Real.sqrt Real.pi * θ * Real.Gamma (ρ - 1 / 2))) *
        (θ ^ (2 * ρ) / (θ ^ 2 + ω ^ 2) ^ ρ * Real.Gamma ρ)
      = (Real.Gamma ρ * (θ ^ (2 * ρ) / θ)) /
          (Real.sqrt Real.pi * Real.Gamma (ρ - 1 / 2) * (θ ^ 2 + ω ^ 2) ^ ρ) := by ring
    _ = (Real.Gamma ρ * θ ^ (2 * ρ - 1)) /
          (Real.sqrt Real.pi * Real.Gamma (ρ - 1 / 2) * (θ ^ 2 + ω ^ 2) ^ ρ) := by rw [hθ_rel]

/-- Gaussian spectral upper bound on the Matérn family. -/
theorem maternGaussianLimit_le {fHat : ℝ → ℝ} {adm : Set (ℝ → ℂ)}
    {fMin sAlphaSq νs θs : ℝ}
    (hfMin : 0 < fMin) (hf_lower : ∀ ω, fMin ≤ fHat ω)
    (hs : 0 < sAlphaSq) (h0 : (0 : ℝ → ℂ) ∈ adm)
    (hf_meas : Measurable fHat)
    (hadm_int : ∀ lHat ∈ adm, Integrable (fun ω : ℝ ↦
      ((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) *
        maternNormalizedDensity θs (1 - νs) ω))
    (hν : νs < 1 / 2) (hθs : 0 < θs) :
    maternAdaptedValue fHat adm sAlphaSq νs θs ≤
      sSup ((fun σ : ℝ ↦ (sAlphaSq / (2 * Real.sqrt Real.pi * σ)) *
        ∫ ω : ℝ, Real.exp (-ω ^ 2 / σ ^ 2) / fHat ω) '' Set.Ioi 0) := by
  set ρ := 1 - νs; have hρ : 1 / 2 < ρ := by dsimp [ρ]; linarith
  have hp_meas : Measurable (maternNormalizedDensity θs ρ) := by
    change Measurable (fun ω ↦ maternNormalizedDensity θs ρ ω)
    simp only [maternNormalizedDensity_def]; fun_prop
  let G : ℝ → ℝ := fun σ ↦ (sAlphaSq / (2 * Real.sqrt Real.pi * σ)) *
    ∫ ω : ℝ, Real.exp (-ω ^ 2 / σ ^ 2) / fHat ω
  have hG_bdd : BddAbove (G '' Set.Ioi 0) := by
    refine ⟨sAlphaSq / (2 * fMin), ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩; dsimp [G]
    have hint : (∫ ω : ℝ, Real.exp (-ω ^ 2 / σ ^ 2) / fHat ω) ≤
        ∫ ω : ℝ, (1 / fMin) * Real.exp (-(σ⁻¹ ^ 2) * ω ^ 2) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω ↦
        div_nonneg (Real.exp_pos _).le (hfMin.le.trans (hf_lower ω)))
        ((integrable_exp_neg_mul_sq (sq_pos_of_pos (inv_pos.mpr hσ))).const_mul _)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      have hexp_eq : -ω ^ 2 / σ ^ 2 = -(σ⁻¹ ^ 2) * ω ^ 2 := by ring
      rw [hexp_eq, div_eq_mul_inv, mul_comm, one_div]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hfMin (hf_lower ω)) (Real.exp_pos _).le
    rw [integral_const_mul, integral_gaussian (σ⁻¹ ^ 2),
      Real.sqrt_div Real.pi_pos.le (σ⁻¹ ^ 2), Real.sqrt_sq (inv_nonneg.mpr hσ.le)] at hint
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hσ_ne : σ ≠ 0 := hσ.ne'
    calc (sAlphaSq / (2 * Real.sqrt Real.pi * σ)) * ∫ ω : ℝ, Real.exp (-ω ^ 2 / σ ^ 2) / fHat ω
        ≤ (sAlphaSq / (2 * Real.sqrt Real.pi * σ)) * ((1 / fMin) * (Real.sqrt Real.pi / σ⁻¹)) :=
          mul_le_mul_of_nonneg_left hint
            (div_nonneg hs.le (mul_nonneg (mul_nonneg zero_le_two hpi.le) hσ.le))
      _ = sAlphaSq / (2 * fMin) := by field_simp
  have hdiv_int : Integrable (fun ω : ℝ ↦ maternNormalizedDensity θs ρ ω / fHat ω) :=
    ((maternNormalizedDensity_integrable hθs hρ).div_const fMin).mono'
      (hp_meas.div hf_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (maternNormalizedDensity_nonneg hθs hρ ω)
          (hfMin.le.trans (hf_lower ω)))]
        exact div_le_div_of_nonneg_left
          (maternNormalizedDensity_nonneg hθs hρ ω) hfMin (hf_lower ω))
  refine csSup_le ⟨0, ⟨0, h0, by simp [spectralFilterObjective]⟩⟩ ?_
  rintro _ ⟨lHat, hlHat, rfl⟩; dsimp [spectralFilterObjective]
  have hpoint : (1 / (2 * Real.pi)) *
      ∫ ω : ℝ, ((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) *
        (2 * Real.pi * sAlphaSq * maternNormalizedDensity θs ρ ω) ≤
      (sAlphaSq / 2) * ∫ ω : ℝ, maternNormalizedDensity θs ρ ω / fHat ω := by
    have hi : Integrable (fun ω : ℝ ↦ ((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) *
        (2 * Real.pi * sAlphaSq * maternNormalizedDensity θs ρ ω)) :=
      ((hadm_int lHat hlHat).const_mul (2 * Real.pi * sAlphaSq)).congr
        (Filter.Eventually.of_forall fun ω ↦ by ring)
    have hint : (∫ ω : ℝ, ((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) *
          (2 * Real.pi * sAlphaSq * maternNormalizedDensity θs ρ ω)) ≤
        ∫ ω : ℝ, (Real.pi * sAlphaSq) * (maternNormalizedDensity θs ρ ω / fHat ω) := by
      refine integral_mono hi (hdiv_int.const_mul _) fun ω ↦ ?_
      have h1 := filter_integrand_le_benchmark (fHat := fun _ ↦ fHat ω) (fMin := fHat ω)
        (hfMin.trans_le (hf_lower ω)) (fun _ ↦ le_rfl) lHat ω
      have hd := maternNormalizedDensity_nonneg hθs hρ ω
      calc ((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) *
            (2 * Real.pi * sAlphaSq * maternNormalizedDensity θs ρ ω)
          ≤ (1 / (2 * fHat ω)) * (2 * Real.pi * sAlphaSq * maternNormalizedDensity θs ρ ω) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (Real.pi * sAlphaSq) * (maternNormalizedDensity θs ρ ω / fHat ω) := by ring
    rw [integral_const_mul] at hint
    calc (1 / (2 * Real.pi)) * ∫ ω : ℝ, ((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) *
          (2 * Real.pi * sAlphaSq * maternNormalizedDensity θs ρ ω)
        ≤ (1 / (2 * Real.pi)) *
            ((Real.pi * sAlphaSq) * ∫ ω : ℝ, maternNormalizedDensity θs ρ ω / fHat ω) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = (sAlphaSq / 2) * ∫ ω : ℝ, maternNormalizedDensity θs ρ ω / fHat ω := by field_simp
  refine hpoint.trans ?_
  let gkern : ℝ → ℝ → ℝ≥0∞ := fun z ω ↦
    ENNReal.ofReal ((Real.exp (-ω ^ 2 / (θs / √z) ^ 2) /
      (Real.sqrt Real.pi * (θs / √z) * fHat ω)) * gammaPDFReal (ρ - 1 / 2) 1 z)
  have hm_prod : Measurable (Function.uncurry gkern) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-p.2 ^ 2 / (θs / √p.1) ^ 2) /
        (Real.sqrt Real.pi * (θs / √p.1) * fHat p.2)) := by
      have hf2 : Measurable (fun p : ℝ × ℝ ↦ fHat p.2) := hf_meas.comp measurable_snd
      fun_prop
    have h2 : Measurable (fun p : ℝ × ℝ ↦ gammaPDFReal (ρ - 1 / 2) 1 p.1) :=
      (measurable_gammaPDFReal (ρ - 1 / 2) 1).comp measurable_fst
    exact ENNReal.measurable_ofReal.comp (h1.mul h2)
  have hswap := MeasureTheory.lintegral_lintegral_swap
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := volume) hm_prod.aemeasurable
  have hgamma_int : IntegrableOn (gammaPDFReal (ρ - 1 / 2) 1) (Set.Ioi 0) :=
    (TauCeti.Probability.integrable_gammaPDFReal (by linarith) zero_lt_one).integrableOn
  have hgamma_one : ∫ z in Set.Ioi (0 : ℝ), gammaPDFReal (ρ - 1 / 2) 1 z = 1 := by
    have heq : Set.EqOn (gammaPDFReal (ρ - 1 / 2) 1)
        (fun z ↦ (Real.Gamma (ρ - 1 / 2))⁻¹ * (Real.exp (-z) * z ^ (ρ - 1 / 2 - 1))) (Set.Ioi 0) :=
      fun z hz ↦ by
        rw [TauCeti.Probability.gammaPDFReal_of_nonneg (le_of_lt hz), Real.one_rpow, one_mul]; ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      ← Real.Gamma_eq_integral (by linarith : 0 < ρ - 1 / 2),
      inv_mul_cancel₀ (Real.Gamma_pos_of_pos (by linarith)).ne']
  have hlhs_eq : (∫⁻ ω : ℝ, ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal
      ((Real.exp (-ω ^ 2 / (θs / √z) ^ 2) / (Real.sqrt Real.pi * (θs / √z) * fHat ω)) *
        gammaPDFReal (ρ - 1 / 2) 1 z)) =
      ENNReal.ofReal (∫ ω : ℝ, maternNormalizedDensity θs ρ ω / fHat ω) := by
    have hinner : ∀ ω : ℝ, (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal
        ((Real.exp (-ω ^ 2 / (θs / √z) ^ 2) / (Real.sqrt Real.pi * (θs / √z) * fHat ω)) *
          gammaPDFReal (ρ - 1 / 2) 1 z)) =
        ENNReal.ofReal (maternNormalizedDensity θs ρ ω / fHat ω) := fun ω ↦ by
      have hrew : ∀ z : ℝ,
          (Real.exp (-ω ^ 2 / (θs / √z) ^ 2) / (Real.sqrt Real.pi * (θs / √z) * fHat ω)) *
            gammaPDFReal (ρ - 1 / 2) 1 z =
          (fHat ω)⁻¹ * ((Real.exp (-ω ^ 2 / (θs / √z) ^ 2) / (Real.sqrt Real.pi * (θs / √z))) *
            gammaPDFReal (ρ - 1 / 2) 1 z) := fun _ ↦ by ring
      simp_rw [hrew, ENNReal.ofReal_mul (inv_nonneg.mpr (hfMin.le.trans (hf_lower ω))),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hint_z : IntegrableOn (fun z ↦
          (Real.exp (-ω ^ 2 / (θs / √z) ^ 2) / (Real.sqrt Real.pi * (θs / √z))) *
            gammaPDFReal (ρ - 1 / 2) 1 z) (Set.Ioi 0) := by
        have hconv : IntegrableOn (fun z : ℝ ↦ z ^ (ρ - 1) * Real.exp (-((1 + ω ^ 2 / θs ^ 2) * z)))
            (Set.Ioi 0) := by
          refine (Real.GammaIntegral_convergent (by linarith : 0 < ρ)).mono'
            (Measurable.aestronglyMeasurable (by fun_prop)) ?_
          rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with z hz
          have hz0 : 0 < z := hz
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith [show 0 ≤ ω ^ 2 / θs ^ 2 by positivity]
        exact IntegrableOn.congr_fun (hconv.const_mul _)
          (fun z hz ↦ (gamma_gaussian_integrand_eq hθs hρ hz).symm) measurableSet_Ioi
      rw [← ofReal_integral_eq_lintegral_ofReal hint_z (Filter.Eventually.of_forall fun z ↦
        mul_nonneg (by positivity) (gammaPDFReal_nonneg (by linarith) zero_lt_one z)),
        maternGammaScaleMixture hθs hρ ω,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (hfMin.le.trans (hf_lower ω))),
        div_eq_mul_inv, mul_comm]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal hdiv_int (Filter.Eventually.of_forall fun ω ↦
      div_nonneg (maternNormalizedDensity_nonneg hθs hρ ω) (hfMin.le.trans (hf_lower ω)))]
  have hsup_nn : 0 ≤ (2 / sAlphaSq) * sSup (G '' Set.Ioi 0) := by
    have : 0 ≤ G 1 := by
      dsimp [G]; exact mul_nonneg (by positivity) (integral_nonneg fun ω ↦
        div_nonneg (Real.exp_pos _).le (hfMin.le.trans (hf_lower ω)))
    exact mul_nonneg (by positivity) (this.trans (le_csSup hG_bdd ⟨1, zero_lt_one, rfl⟩))
  have hrhs_le : (∫⁻ z in Set.Ioi (0 : ℝ), ∫⁻ ω : ℝ, ENNReal.ofReal
      ((Real.exp (-ω ^ 2 / (θs / √z) ^ 2) / (Real.sqrt Real.pi * (θs / √z) * fHat ω)) *
        gammaPDFReal (ρ - 1 / 2) 1 z)) ≤
      ENNReal.ofReal ((2 / sAlphaSq) * sSup (G '' Set.Ioi 0)) := by
    have hpoint_z : ∀ z ∈ Set.Ioi (0 : ℝ), (∫⁻ ω : ℝ, ENNReal.ofReal
        ((Real.exp (-ω ^ 2 / (θs / √z) ^ 2) / (Real.sqrt Real.pi * (θs / √z) * fHat ω)) *
          gammaPDFReal (ρ - 1 / 2) 1 z)) ≤
        ENNReal.ofReal
          (((2 / sAlphaSq) * sSup (G '' Set.Ioi 0)) * gammaPDFReal (ρ - 1 / 2) 1 z) := by
      intro z hz
      have hσ : 0 < θs / √z := div_pos hθs (Real.sqrt_pos.mpr hz)
      have hg_nn : 0 ≤ gammaPDFReal (ρ - 1 / 2) 1 z :=
        gammaPDFReal_nonneg (by linarith) zero_lt_one z
      have hc_nn : 0 ≤ gammaPDFReal (ρ - 1 / 2) 1 z / (Real.sqrt Real.pi * (θs / √z)) :=
        div_nonneg hg_nn (mul_nonneg (Real.sqrt_pos.mpr Real.pi_pos).le hσ.le)
      have hrew : ∀ ω : ℝ,
          (Real.exp (-ω ^ 2 / (θs / √z) ^ 2) / (Real.sqrt Real.pi * (θs / √z) * fHat ω)) *
            gammaPDFReal (ρ - 1 / 2) 1 z =
          (gammaPDFReal (ρ - 1 / 2) 1 z / (Real.sqrt Real.pi * (θs / √z))) *
            (Real.exp (-ω ^ 2 / (θs / √z) ^ 2) / fHat ω) := fun _ ↦ by ring
      simp_rw [hrew, ENNReal.ofReal_mul hc_nn, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hint_ω : Integrable (fun ω : ℝ ↦ Real.exp (-ω ^ 2 / (θs / √z) ^ 2) / fHat ω) := by
        have hm_num : Measurable (fun ω : ℝ ↦ Real.exp (-ω ^ 2 / (θs / √z) ^ 2)) := by fun_prop
        refine ((integrable_exp_neg_mul_sq (sq_pos_of_pos (inv_pos.mpr hσ))).const_mul fMin⁻¹).mono'
          (hm_num.div hf_meas).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        have hexp_eq : -ω ^ 2 / (θs / √z) ^ 2 = -((θs / √z)⁻¹ ^ 2) * ω ^ 2 := by ring
        rw [Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (Real.exp_pos _).le (hfMin.le.trans (hf_lower ω))),
          hexp_eq, div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hfMin (hf_lower ω)) (Real.exp_pos _).le
      rw [← ofReal_integral_eq_lintegral_ofReal hint_ω (Filter.Eventually.of_forall fun ω ↦
        div_nonneg (Real.exp_pos _).le (hfMin.le.trans (hf_lower ω))),
        ← ENNReal.ofReal_mul hc_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle_G : G (θs / √z) ≤ sSup (G '' Set.Ioi 0) := le_csSup hG_bdd ⟨θs / √z, hσ, rfl⟩
      dsimp [G] at hle_G
      calc (gammaPDFReal (ρ - 1 / 2) 1 z / (Real.sqrt Real.pi * (θs / √z))) *
            ∫ ω : ℝ, Real.exp (-ω ^ 2 / (θs / √z) ^ 2) / fHat ω
          = ((2 / sAlphaSq) * ((sAlphaSq / (2 * Real.sqrt Real.pi * (θs / √z))) *
              ∫ ω : ℝ, Real.exp (-ω ^ 2 / (θs / √z) ^ 2) / fHat ω)) *
              gammaPDFReal (ρ - 1 / 2) 1 z := by field_simp
        _ ≤ ((2 / sAlphaSq) * sSup (G '' Set.Ioi 0)) * gammaPDFReal (ρ - 1 / 2) 1 z :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_G (by positivity)) hg_nn
    calc (∫⁻ z in Set.Ioi (0 : ℝ), ∫⁻ ω : ℝ, ENNReal.ofReal
          ((Real.exp (-ω ^ 2 / (θs / √z) ^ 2) / (Real.sqrt Real.pi * (θs / √z) * fHat ω)) *
            gammaPDFReal (ρ - 1 / 2) 1 z))
        ≤ ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal
            (((2 / sAlphaSq) * sSup (G '' Set.Ioi 0)) * gammaPDFReal (ρ - 1 / 2) 1 z) :=
          setLIntegral_mono' measurableSet_Ioi hpoint_z
      _ = ENNReal.ofReal ((2 / sAlphaSq) * sSup (G '' Set.Ioi 0)) := by
          simp_rw [ENNReal.ofReal_mul hsup_nn, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rw [← ofReal_integral_eq_lintegral_ofReal hgamma_int
            (Filter.Eventually.of_forall fun z ↦ gammaPDFReal_nonneg (by linarith) zero_lt_one z),
            hgamma_one, ENNReal.ofReal_one, mul_one]
  have hle_tot := hlhs_eq.symm.trans_le (hswap.symm.trans_le hrhs_le)
  have hreal := (ENNReal.ofReal_le_ofReal_iff hsup_nn).mp hle_tot
  have hmul_s : (sAlphaSq / 2) * ∫ ω : ℝ, maternNormalizedDensity θs ρ ω / fHat ω ≤
      (sAlphaSq / 2) * ((2 / sAlphaSq) * sSup (G '' Set.Ioi 0)) :=
    mul_le_mul_of_nonneg_left hreal (by positivity)
  have hcancel_s : (sAlphaSq / 2) * ((2 / sAlphaSq) * sSup (G '' Set.Ioi 0)) =
      sSup (G '' Set.Ioi 0) := by field_simp
  rwa [hcancel_s] at hmul_s

/-- Anticipative Matérn spectral value limit as `\nu_s \to -\infty` (`\rho = 1 - \nu_s \to \infty`)
along the rescaled rate `\theta_s = \sigma \sqrt{\rho}`. -/
theorem maternAnticipativeGaussianLimit {fHat : ℝ → ℝ} {fMin sAlphaSq σ : ℝ}
    (hfMin : 0 < fMin) (hf_lower : ∀ ω, fMin ≤ fHat ω)
    (hf_meas : Measurable fHat) (hσ : 0 < σ) :
    Tendsto (fun ρ : ℝ ↦ anticipativeSpectralValue fHat
      (fun ω ↦ 2 * Real.pi * sAlphaSq * maternNormalizedDensity (σ * √ρ) ρ ω)) atTop
      (𝓝 ((sAlphaSq / (2 * Real.sqrt Real.pi * σ)) *
        ∫ ω : ℝ, Real.exp (-ω ^ 2 / σ ^ 2) / fHat ω)) := by
  let c : ℝ → ℝ := fun ρ ↦ Real.Gamma ρ / (Real.Gamma (ρ - 1 / 2) * √ρ)
  have hc_lim : Tendsto c atTop (𝓝 1) := by
    have hlow_lim : Tendsto (fun ρ : ℝ ↦ (1 : ℝ) - (1 / 2 : ℝ) * ρ⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul tendsto_inv_atTop_zero)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun ρ : ℝ ↦ (1 : ℝ) - (1 / 2 : ℝ) * ρ⁻¹) (h := fun _ : ℝ ↦ (1 : ℝ)) (f := c)
      hlow_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with ρ hρ
      set x := ρ - 1 / 2
      have hx : 0 < x := by dsimp [x]; linarith
      have hx_add : (1 / 2 : ℝ) * (x + 1 / 2) + (1 / 2 : ℝ) * (x + 3 / 2) = x + 1 := by ring
      have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
        (by linarith : 0 < x + 1 / 2) (by linarith : 0 < x + 3 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have hsq_eq : (x + 1 / 2) ^ (1 / 2 : ℝ) = √(x + 1 / 2) := (Real.sqrt_eq_rpow _).symm
      rw [hx_add, Real.Gamma_add_one hx.ne',
        show x + 3 / 2 = (x + 1 / 2) + 1 by ring,
        Real.Gamma_add_one (by linarith : x + 1 / 2 ≠ 0),
        Real.mul_rpow (by linarith) (Real.Gamma_pos_of_pos (by linarith)).le,
        mul_left_comm, ← Real.rpow_add (Real.Gamma_pos_of_pos (by linarith)),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one, hsq_eq] at hconv
      have hG1 : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
      have hsq1 : 0 < √(x + 1 / 2) := Real.sqrt_pos.mpr (by linarith)
      have hmul_x : x * Real.Gamma x ≤ Real.Gamma (x + 1 / 2) * √(x + 1 / 2) := by
        linarith [mul_comm (Real.Gamma (x + 1 / 2)) (√(x + 1 / 2))]
      have hdiv_le : x / (x + 1 / 2) ≤ Real.Gamma (x + 1 / 2) / (Real.Gamma x * √(x + 1 / 2)) := by
        rw [div_le_div_iff₀ (by linarith) (mul_pos hG1 hsq1)]
        calc x * (Real.Gamma x * √(x + 1 / 2))
            = (x * Real.Gamma x) * √(x + 1 / 2) := by ring
          _ ≤ (Real.Gamma (x + 1 / 2) * √(x + 1 / 2)) * √(x + 1 / 2) :=
              mul_le_mul_of_nonneg_right hmul_x hsq1.le
          _ = Real.Gamma (x + 1 / 2) * (√(x + 1 / 2) * √(x + 1 / 2)) := by ring
          _ = Real.Gamma (x + 1 / 2) * (x + 1 / 2) := by rw [Real.mul_self_sqrt (by linarith)]
      have hx1 : x + 1 / 2 = ρ := by dsimp [x]; ring
      have hrew : (1 : ℝ) - (1 / 2 : ℝ) * ρ⁻¹ = (ρ - 1 / 2) / ρ := by
        field_simp [show ρ ≠ 0 by linarith]
      dsimp [c]; rw [hrew]; rwa [hx1] at hdiv_le
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with ρ hρ
      set x := ρ - 1 / 2
      have hx : 0 < x := by dsimp [x]; linarith
      have hx_add : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * (x + 1) = x + 1 / 2 := by ring
      have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
        hx (by linarith : 0 < x + 1)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have hsq_x : x ^ (1 / 2 : ℝ) = √x := (Real.sqrt_eq_rpow x).symm
      rw [hx_add, Real.Gamma_add_one hx.ne',
        Real.mul_rpow hx.le (Real.Gamma_pos_of_pos hx).le,
        mul_left_comm, ← Real.rpow_add (Real.Gamma_pos_of_pos hx),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one, hsq_x] at hconv
      have hG1 : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
      have hsq1 : 0 < √(x + 1 / 2) := Real.sqrt_pos.mpr (by linarith)
      have hx1 : x + 1 / 2 = ρ := by dsimp [x]; ring
      dsimp [c]; rw [← hx1, add_sub_cancel_right, div_le_one (mul_pos hG1 hsq1)]
      have hsq_le : √x ≤ √(x + 1 / 2) := Real.sqrt_le_sqrt (by linarith)
      exact hconv.trans ((mul_le_mul_of_nonneg_right hsq_le hG1.le).trans_eq (mul_comm _ _))
  have hfactor : ∀ {ρ : ℝ}, 1 / 2 < ρ → ∀ ω : ℝ,
      maternNormalizedDensity (σ * √ρ) ρ ω =
        (1 / (Real.sqrt Real.pi * σ)) * c ρ * (1 + (ω ^ 2 / σ ^ 2) / ρ) ^ (-ρ) := by
    intro ρ hρ ω
    have hρ0 : 0 < ρ := by linarith
    have hθ : 0 < σ * √ρ := mul_pos hσ (Real.sqrt_pos.mpr hρ0)
    rw [maternNormalizedDensity_eq_rpow hθ ω]
    have hθ_rel : (σ * √ρ) ^ (2 * ρ - 1) / (σ * √ρ) ^ (2 * ρ) = (σ * √ρ)⁻¹ := by
      rw [← Real.rpow_sub hθ, show 2 * ρ - 1 - 2 * ρ = (-1 : ℝ) by ring, Real.rpow_neg_one]
    have hθ_sq : (σ * √ρ) ^ 2 = σ ^ 2 * ρ := by
      rw [mul_pow, Real.sq_sqrt hρ0.le]
    have harg : 1 + ω ^ 2 / (σ * √ρ) ^ 2 = 1 + (ω ^ 2 / σ ^ 2) / ρ := by
      rw [hθ_sq, div_div]
    rw [harg]
    have hG2 : Real.Gamma (ρ - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsq_ne : √ρ ≠ 0 := (Real.sqrt_pos.mpr hρ0).ne'
    calc ((Real.Gamma ρ * (σ * √ρ) ^ (2 * ρ - 1)) /
          (Real.sqrt Real.pi * Real.Gamma (ρ - 1 / 2) * (σ * √ρ) ^ (2 * ρ))) *
          (1 + (ω ^ 2 / σ ^ 2) / ρ) ^ (-ρ)
        = (Real.Gamma ρ / (Real.sqrt Real.pi * Real.Gamma (ρ - 1 / 2))) *
            ((σ * √ρ) ^ (2 * ρ - 1) / (σ * √ρ) ^ (2 * ρ)) *
            (1 + (ω ^ 2 / σ ^ 2) / ρ) ^ (-ρ) := by ring
      _ = (Real.Gamma ρ / (Real.sqrt Real.pi * Real.Gamma (ρ - 1 / 2))) *
            (σ * √ρ)⁻¹ * (1 + (ω ^ 2 / σ ^ 2) / ρ) ^ (-ρ) := by rw [hθ_rel]
      _ = (1 / (Real.sqrt Real.pi * σ)) * c ρ * (1 + (ω ^ 2 / σ ^ 2) / ρ) ^ (-ρ) := by
            dsimp [c]; field_simp [hpi, hG2, hσ.ne', hsq_ne]
  have hpt : ∀ ω : ℝ, Tendsto (fun ρ : ℝ ↦ maternNormalizedDensity (σ * √ρ) ρ ω / fHat ω) atTop
      (𝓝 ((1 / (Real.sqrt Real.pi * σ)) * (Real.exp (-ω ^ 2 / σ ^ 2) / fHat ω))) := by
    intro ω
    have hexp_lim : Tendsto (fun ρ : ℝ ↦ (1 + (ω ^ 2 / σ ^ 2) / ρ) ^ (-ρ)) atTop
        (𝓝 (Real.exp (-ω ^ 2 / σ ^ 2))) := by
      have h1 := (Real.tendsto_one_add_div_rpow_exp (ω ^ 2 / σ ^ 2)).inv₀ (Real.exp_pos _).ne'
      rw [← Real.exp_neg, ← neg_div] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ _
      rw [Real.rpow_neg (by positivity)]
    have hmul_lim := ((tendsto_const_nhds (x := 1 / (Real.sqrt Real.pi * σ))).mul hc_lim).mul
      hexp_lim
    rw [mul_one] at hmul_lim
    have hdiv_lim := hmul_lim.div_const (fHat ω)
    rw [mul_div_assoc] at hdiv_lim
    refine hdiv_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 / 2 : ℝ)] with ρ hρ
    rw [hfactor hρ ω]
  have hdom_int : Integrable (fun ω : ℝ ↦
      (2 / (Real.sqrt Real.pi * σ * fMin)) * (1 + ω ^ 2 / σ ^ 2) ^ (-1 : ℝ)) :=
    (TauCeti.integrable_one_add_sq_div_rpow
      (sq_pos_of_pos hσ) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul _
  have hc_ev : ∀ᶠ ρ : ℝ in atTop, c ρ ≤ 2 :=
    ((tendsto_order.mp hc_lim).2 2 (by norm_num)).mono fun _ h ↦ h.le
  have hint_lim : Tendsto (fun ρ : ℝ ↦ ∫ ω : ℝ, maternNormalizedDensity (σ * √ρ) ρ ω / fHat ω) atTop
      (𝓝 (∫ ω : ℝ, (1 / (Real.sqrt Real.pi * σ)) * (Real.exp (-ω ^ 2 / σ ^ 2) / fHat ω))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun ω : ℝ ↦ (2 / (Real.sqrt Real.pi * σ * fMin)) * (1 + ω ^ 2 / σ ^ 2) ^ (-1 : ℝ))
      ?_ ?_ hdom_int (Filter.Eventually.of_forall hpt)
    · filter_upwards [eventually_gt_atTop (1 / 2 : ℝ)] with ρ _
      have hm1 : Measurable (maternNormalizedDensity (σ * √ρ) ρ) := by
        change Measurable (fun ω ↦ maternNormalizedDensity (σ * √ρ) ρ ω)
        simp only [maternNormalizedDensity_def]
        fun_prop
      exact (hm1.div hf_meas).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ), hc_ev] with ρ hρ1 hc2
      filter_upwards with ω
      have hρ : 1 / 2 < ρ := by linarith
      have hρ0 : 0 < ρ := by linarith
      have ht_nn : 0 ≤ ω ^ 2 / σ ^ 2 := by positivity
      have hc_nn : 0 ≤ c ρ := by
        dsimp [c]
        have := Real.Gamma_pos_of_pos hρ0
        have := Real.Gamma_pos_of_pos (by linarith : 0 < ρ - 1 / 2)
        positivity
      have hbern : 1 + ω ^ 2 / σ ^ 2 ≤ (1 + (ω ^ 2 / σ ^ 2) / ρ) ^ ρ := by
        have hneg1 : -1 ≤ (ω ^ 2 / σ ^ 2) / ρ := by
          have : 0 ≤ (ω ^ 2 / σ ^ 2) / ρ := by positivity
          linarith
        have hstep : 1 + ρ * ((ω ^ 2 / σ ^ 2) / ρ) ≤ (1 + (ω ^ 2 / σ ^ 2) / ρ) ^ ρ :=
          one_add_mul_self_le_rpow_one_add hneg1 hρ1
        have hcancel : ρ * ((ω ^ 2 / σ ^ 2) / ρ) = ω ^ 2 / σ ^ 2 := mul_div_cancel₀ _ hρ0.ne'
        rwa [hcancel] at hstep
      have hrpow_le : (1 + (ω ^ 2 / σ ^ 2) / ρ) ^ (-ρ) ≤ (1 + ω ^ 2 / σ ^ 2) ^ (-1 : ℝ) := by
        have hbase_nn : 0 ≤ 1 + (ω ^ 2 / σ ^ 2) / ρ := by positivity
        rw [Real.rpow_neg hbase_nn, Real.rpow_neg_one, ← one_div, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) hbern
      rw [hfactor hρ ω, Real.norm_eq_abs, abs_of_nonneg (div_nonneg
        (mul_nonneg (mul_nonneg (by positivity) hc_nn) (Real.rpow_nonneg (by positivity) _))
        (hfMin.le.trans (hf_lower ω)))]
      have hnum_le : (1 / (Real.sqrt Real.pi * σ)) * c ρ * (1 + (ω ^ 2 / σ ^ 2) / ρ) ^ (-ρ) ≤
          (1 / (Real.sqrt Real.pi * σ)) * 2 * (1 + ω ^ 2 / σ ^ 2) ^ (-1 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc2 (by positivity)) hrpow_le
          (Real.rpow_nonneg (by positivity) _) (by positivity)
      calc ((1 / (Real.sqrt Real.pi * σ)) * c ρ * (1 + (ω ^ 2 / σ ^ 2) / ρ) ^ (-ρ)) / fHat ω
          ≤ ((1 / (Real.sqrt Real.pi * σ)) * 2 * (1 + ω ^ 2 / σ ^ 2) ^ (-1 : ℝ)) / fHat ω :=
            div_le_div_of_nonneg_right hnum_le (hfMin.le.trans (hf_lower ω))
        _ ≤ ((1 / (Real.sqrt Real.pi * σ)) * 2 * (1 + ω ^ 2 / σ ^ 2) ^ (-1 : ℝ)) / fMin :=
            div_le_div_of_nonneg_left (by positivity) hfMin (hf_lower ω)
        _ = (2 / (Real.sqrt Real.pi * σ * fMin)) * (1 + ω ^ 2 / σ ^ 2) ^ (-1 : ℝ) := by ring
  have hscaled := (tendsto_const_nhds (x := sAlphaSq / 2)).mul hint_lim
  rw [integral_const_mul, ← mul_assoc] at hscaled
  have hpref : (sAlphaSq / 2) * (1 / (Real.sqrt Real.pi * σ)) =
      sAlphaSq / (2 * Real.sqrt Real.pi * σ) := by ring
  rw [hpref] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ _
  rw [anticipativeSpectralValue_def]
  have hrew :
      (fun ω : ℝ ↦ (2 * Real.pi * sAlphaSq * maternNormalizedDensity (σ * √ρ) ρ ω) / fHat ω) =
      fun ω : ℝ ↦ (2 * Real.pi * sAlphaSq) * (maternNormalizedDensity (σ * √ρ) ρ ω / fHat ω) := by
    ext ω; ring
  rw [hrew, integral_const_mul]; field_simp; ring

/-- Full Gaussian spectral limit equality:
`\sup_{\nu_s < 1/2,\,\theta_s > 0} v^\star =
\sup_{\sigma > 0} \frac{s_\alpha^2}{2\sqrt{\pi}\sigma}
\int_{\mathbb{R}} \frac{e^{-\omega^2/\sigma^2}}{\widehat{f}(\omega)}\,d\omega`. -/
theorem maternGaussianLimit_eq {fHat : ℝ → ℝ} {adm : Set (ℝ → ℂ)}
    {fMin sAlphaSq : ℝ}
    (hfMin : 0 < fMin) (hf_lower : ∀ ω, fMin ≤ fHat ω)
    (hs : 0 < sAlphaSq) (h0 : (0 : ℝ → ℂ) ∈ adm)
    (hf_meas : Measurable fHat)
    (hadm_int : ∀ lHat ∈ adm, ∀ θs > 0, ∀ νs < 1 / 2, Integrable (fun ω : ℝ ↦
      ((lHat ω).re - (1 / 2 : ℝ) * fHat ω * ‖lHat ω‖ ^ 2) *
        maternNormalizedDensity θs (1 - νs) ω))
    (hattain : ∀ σ > 0, Tendsto (fun ρ : ℝ ↦
      anticipativeSpectralValue fHat
        (fun ω ↦ 2 * Real.pi * sAlphaSq * maternNormalizedDensity (σ * √ρ) ρ ω) -
      maternAdaptedValue fHat adm sAlphaSq (1 - ρ) (σ * √ρ)) atTop (𝓝 0)) :
    sSup (rateOptimizedValue fHat adm sAlphaSq '' Set.Iio (1 / 2)) =
      sSup ((fun σ : ℝ ↦ (sAlphaSq / (2 * Real.sqrt Real.pi * σ)) *
        ∫ ω : ℝ, Real.exp (-ω ^ 2 / σ ^ 2) / fHat ω) '' Set.Ioi 0) := by
  let G : ℝ → ℝ := fun σ ↦ (sAlphaSq / (2 * Real.sqrt Real.pi * σ)) *
    ∫ ω : ℝ, Real.exp (-ω ^ 2 / σ ^ 2) / fHat ω
  have hG_bdd : BddAbove (G '' Set.Ioi 0) := by
    refine ⟨sAlphaSq / (2 * fMin), ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩; dsimp [G]
    have hσ_pos : 0 < σ := hσ
    have hint : (∫ ω : ℝ, Real.exp (-ω ^ 2 / σ ^ 2) / fHat ω) ≤
        ∫ ω : ℝ, (1 / fMin) * Real.exp (-(σ⁻¹ ^ 2) * ω ^ 2) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω ↦
        div_nonneg (Real.exp_pos _).le (hfMin.le.trans (hf_lower ω)))
        ((integrable_exp_neg_mul_sq (by positivity)).const_mul _)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      have hexp_eq : Real.exp (-ω ^ 2 / σ ^ 2) = Real.exp (-(σ⁻¹ ^ 2) * ω ^ 2) := by
        congr 1; field_simp
      rw [hexp_eq, div_eq_mul_inv, mul_comm, ← one_div, ← one_div]
      exact mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le hfMin (hf_lower ω)) (Real.exp_pos _).le
    rw [integral_const_mul, integral_gaussian (σ⁻¹ ^ 2), Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_sq (inv_nonneg.mpr hσ_pos.le)] at hint
    calc (sAlphaSq / (2 * Real.sqrt Real.pi * σ)) *
          ∫ ω : ℝ, Real.exp (-ω ^ 2 / σ ^ 2) / fHat ω
        ≤ (sAlphaSq / (2 * Real.sqrt Real.pi * σ)) *
            ((1 / fMin) * (Real.sqrt Real.pi / σ⁻¹)) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = sAlphaSq / (2 * fMin) := by
          have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          field_simp [hpi, hσ_pos.ne', hfMin.ne']
  have hM_bdd : BddAbove (rateOptimizedValue fHat adm sAlphaSq '' Set.Iio (1 / 2)) := by
    refine ⟨sAlphaSq / (2 * fMin), ?_⟩
    rintro _ ⟨νs, hνs, rfl⟩
    refine csSup_le (Set.Nonempty.image _ ⟨1, zero_lt_one⟩) ?_
    rintro _ ⟨θs, hθs, rfl⟩
    exact csSup_le ⟨0, ⟨0, h0, by simp [spectralFilterObjective]⟩⟩ (by
      rintro _ ⟨lHat, _, rfl⟩
      exact spectralFilterObjective_le_benchmark hfMin hf_lower hs.le hνs hθs lHat)
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) ?_
    rintro _ ⟨νs, hνs, rfl⟩
    refine csSup_le (Set.Nonempty.image _ ⟨1, zero_lt_one⟩) ?_
    rintro _ ⟨θs, hθs, rfl⟩
    exact maternGaussianLimit_le hfMin hf_lower hs h0 hf_meas
      (fun lHat hlHat ↦ hadm_int lHat hlHat θs hθs νs hνs) hνs hθs
  · refine csSup_le (Set.Nonempty.image _ ⟨1, zero_lt_one⟩) ?_
    rintro _ ⟨σ, hσ, rfl⟩
    have hadapt_lim : Tendsto (fun ρ : ℝ ↦ maternAdaptedValue fHat adm sAlphaSq (1 - ρ) (σ * √ρ))
        atTop (𝓝 (G σ)) := by
      have hdiff := (maternAnticipativeGaussianLimit (sAlphaSq := sAlphaSq)
        hfMin hf_lower hf_meas hσ).sub (hattain σ hσ)
      rw [sub_zero] at hdiff
      exact hdiff.congr fun ρ ↦ sub_sub_cancel _ _
    refine le_of_tendsto hadapt_lim ?_
    filter_upwards [eventually_gt_atTop (1 / 2 : ℝ)] with ρ hρ
    have hνρ : 1 - ρ < 1 / 2 := by linarith
    have hθρ : 0 < σ * √ρ := mul_pos hσ (Real.sqrt_pos.mpr (by linarith))
    have hrbdd := rateOptimizedValue_bddAbove (adm := adm) hfMin hf_lower hs.le h0 hνρ
    exact (le_csSup hrbdd ⟨σ * √ρ, hθρ, rfl⟩).trans
      (le_csSup hM_bdd ⟨1 - ρ, hνρ, rfl⟩)

/-- Rate antitonicity under ordinary holdings with inventory risk (`\beta = 0, \lambda > 0`). -/
theorem inventoryRisk_rate_antitone {fHat : ℝ → ℝ} {adm : Set (ℝ → ℂ)}
    {fMin sAlphaSq νs θ₁ θ₂ : ℝ}
    (hfMin : 0 < fMin) (hf_lower : ∀ ω, fMin ≤ fHat ω)
    (hs : 0 < sAlphaSq) (h0 : (0 : ℝ → ℂ) ∈ adm)
    (hf_mono : ∀ ω₁ ω₂ : ℝ, |ω₁| ≤ |ω₂| → fHat ω₁ ≤ fHat ω₂)
    (hadm_scale : ∀ lHat ∈ adm, ∀ c : ℝ, 0 < c → (fun ω ↦ lHat (ω / c)) ∈ adm)
    (hadm_int : ∀ lHat ∈ adm, ∀ θ > 0, Integrable (fun u : ℝ ↦
      ((lHat (θ * u)).re - (1 / 2 : ℝ) * fHat (θ * u) * ‖lHat (θ * u)‖ ^ 2) *
        maternNormalizedDensity 1 (1 - νs) u))
    (hν : νs < 1 / 2) (hθ₁ : 0 < θ₁) (h12 : θ₁ ≤ θ₂) :
    maternAdaptedValue fHat adm sAlphaSq νs θ₂ ≤
      maternAdaptedValue fHat adm sAlphaSq νs θ₁ := by
  set ρ := 1 - νs; have hρ : 1 / 2 < ρ := by dsimp [ρ]; linarith
  have hθ₂ : 0 < θ₂ := hθ₁.trans_le h12
  refine csSup_le ⟨0, ⟨0, h0, by simp [spectralFilterObjective]⟩⟩ ?_
  rintro _ ⟨lHat, hlHat, rfl⟩
  let lHat₁ : ℝ → ℂ := fun ω ↦ lHat (ω * (θ₂ / θ₁))
  have hlHat₁ : lHat₁ ∈ adm := by
    have h1 := hadm_scale lHat hlHat (θ₁ / θ₂) (div_pos hθ₁ hθ₂)
    have hfn : (fun ω : ℝ ↦ lHat (ω / (θ₁ / θ₂))) = lHat₁ := by
      ext ω; dsimp [lHat₁]; congr 1; field_simp
    rwa [hfn] at h1
  have hcomp : ∀ u : ℝ, lHat₁ (θ₁ * u) = lHat (θ₂ * u) := fun u ↦ by
    dsimp [lHat₁]; congr 1; field_simp
  have hobj_le : spectralFilterObjective fHat lHat
      (fun ω ↦ 2 * Real.pi * sAlphaSq * maternNormalizedDensity θ₂ ρ ω) ≤
      spectralFilterObjective fHat lHat₁
        (fun ω ↦ 2 * Real.pi * sAlphaSq * maternNormalizedDensity θ₁ ρ ω) := by
    rw [spectralFilterObjective_rescale lHat hθ₂, spectralFilterObjective_rescale lHat₁ hθ₁]
    refine mul_le_mul_of_nonneg_left
      (integral_mono (hadm_int lHat hlHat θ₂ hθ₂) (hadm_int lHat₁ hlHat₁ θ₁ hθ₁) fun u ↦ ?_) hs.le
    rw [hcomp u]
    refine mul_le_mul_of_nonneg_right ?_ (maternNormalizedDensity_nonneg zero_lt_one hρ u)
    have hmono : fHat (θ₁ * u) ≤ fHat (θ₂ * u) := hf_mono _ _ (by
      rw [abs_mul, abs_mul, abs_of_pos hθ₁, abs_of_pos hθ₂]
      exact mul_le_mul_of_nonneg_right h12 (abs_nonneg u))
    nlinarith [sq_nonneg ‖lHat (θ₂ * u)‖]
  exact hobj_le.trans (le_csSup (maternAdaptedValue_bddAbove hfMin hf_lower hs.le hν hθ₁)
    ⟨lHat₁, hlHat₁, rfl⟩)

/-- Under ordinary holdings with inventory risk (`\beta = 0, \lambda > 0`), the rate-optimized
supremum equals `s_\alpha^2 / (2\lambda)`. -/
theorem inventoryRisk_sup_eq {gHat : ℝ → ℝ} {adm : Set (ℝ → ℂ)}
    {l b sAlphaSq νs : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hs : 0 < sAlphaSq) (hν : νs < 1 / 2)
    (h0 : (0 : ℝ → ℂ) ∈ adm) (hg_nonneg : ∀ ω, 0 ≤ gHat ω) (hg_meas : Measurable gHat)
    (hema : (fun ω : ℝ ↦ (1 / (l : ℂ)) * ((b : ℂ) / ((b : ℂ) - (ω : ℂ) * Complex.I))) ∈ adm)
    (hg_bdd : ∃ C > 0, ∀ ω : ℝ, ω ^ 2 * gHat ω / (b ^ 2 + ω ^ 2) ≤ C)
    (hg_zero : Tendsto (fun ω : ℝ ↦ ω ^ 2 * gHat ω / (b ^ 2 + ω ^ 2)) (𝓝 0) (𝓝 0)) :
    rateOptimizedValue (frictionSymbol l 0 gHat) adm sAlphaSq νs =
      signalValueBenchmark sAlphaSq l := by
  set fHat := frictionSymbol l 0 gHat
  set ρ := 1 - νs; have hρ : 1 / 2 < ρ := by dsimp [ρ]; linarith
  have hf_lower : ∀ ω, l ≤ fHat ω := fun ω ↦ by
    dsimp [fHat]; rw [frictionSymbol_def]; have := hg_nonneg ω; nlinarith [sq_nonneg ω]
  have hrate_bdd := rateOptimizedValue_bddAbove (adm := adm) hl hf_lower hs.le h0 hν
  let lEma : ℝ → ℂ := fun ω ↦ (1 / (l : ℂ)) * ((b : ℂ) / ((b : ℂ) - (ω : ℂ) * Complex.I))
  obtain ⟨C, hC_pos, hC_bound⟩ := hg_bdd
  have hema_pt : ∀ ω : ℝ, (lEma ω).re - (1 / 2 : ℝ) * fHat ω * ‖lEma ω‖ ^ 2 =
      (1 / (2 * l)) * (b ^ 2 / (b ^ 2 + ω ^ 2)) -
        (b ^ 2 / (2 * l ^ 2)) * (ω ^ 2 * gHat ω / (b ^ 2 + ω ^ 2)) := fun ω ↦ by
    have hden_pos : 0 < b ^ 2 + ω ^ 2 := by positivity
    have hnorm_sq : ‖(b : ℂ) - (ω : ℂ) * Complex.I‖ ^ 2 = b ^ 2 + ω ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hnorm_ema : ‖lEma ω‖ ^ 2 = b ^ 2 / (l ^ 2 * (b ^ 2 + ω ^ 2)) := by
      dsimp [lEma]; rw [norm_mul, norm_div, norm_div, norm_one, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hl.le, Real.norm_of_nonneg hb.le, mul_pow,
        div_pow, div_pow, hnorm_sq]; field_simp
    have hre_ema : (lEma ω).re = b ^ 2 / (l * (b ^ 2 + ω ^ 2)) := by
      have hdiv_c : (b : ℂ) / ((b : ℂ) - (ω : ℂ) * Complex.I) =
          (((b : ℂ) * ((b : ℂ) + (ω : ℂ) * Complex.I)) / ((b ^ 2 + ω ^ 2 : ℝ) : ℂ)) := by
        have hc_ne : ((b ^ 2 + ω ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
        have hd_ne : (b : ℂ) - (ω : ℂ) * Complex.I ≠ 0 := by
          intro h0c; have := congr_arg Complex.re h0c; simp [hb.ne'] at this
        rw [div_eq_div_iff hd_ne hc_ne]; push_cast; ring_nf; simp [Complex.I_sq]
      dsimp [lEma]; rw [hdiv_c, one_div, ← Complex.ofReal_inv,
        Complex.re_ofReal_mul, Complex.div_ofReal_re]
      simp [div_eq_mul_inv]; ring
    rw [hre_ema, hnorm_ema]; dsimp [fHat]; rw [frictionSymbol_def]; field_simp; ring
  have hlim : Tendsto (fun θs : ℝ ↦ spectralFilterObjective fHat lEma
      (fun ω ↦ 2 * Real.pi * sAlphaSq * maternNormalizedDensity θs ρ ω))
      (𝓝[>] 0) (𝓝 (signalValueBenchmark sAlphaSq l)) := by
    have hdom : Tendsto (fun θs : ℝ ↦
        ∫ u : ℝ, ((lEma (θs * u)).re - (1 / 2 : ℝ) * fHat (θs * u) * ‖lEma (θs * u)‖ ^ 2) *
          maternNormalizedDensity 1 ρ u) (𝓝[>] 0) (𝓝 (1 / (2 * l))) := by
      have hrew_lim : 1 / (2 * l) = ∫ u : ℝ, (1 / (2 * l)) * maternNormalizedDensity 1 ρ u := by
        rw [integral_const_mul, maternNormalizedDensity_integral_eq_one zero_lt_one hρ, mul_one]
      rw [hrew_lim]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (F := fun θs u ↦ ((lEma (θs * u)).re - (1 / 2 : ℝ) * fHat (θs * u) * ‖lEma (θs * u)‖ ^ 2) *
          maternNormalizedDensity 1 ρ u)
        (fun u ↦ (1 / (2 * l) + (b ^ 2 / (2 * l ^ 2)) * C) * maternNormalizedDensity 1 ρ u)
        ?_ ?_ ((maternNormalizedDensity_integrable zero_lt_one hρ).const_mul _) ?_
      · filter_upwards with θs
        exact Measurable.aestronglyMeasurable (by
          have hm1 : Measurable (maternNormalizedDensity 1 ρ) := by
            change Measurable (fun ω ↦ maternNormalizedDensity 1 ρ ω)
            simp only [maternNormalizedDensity_def]; fun_prop
          have hm2 : Measurable fHat := by
            change Measurable (fun ω ↦ frictionSymbol l 0 gHat ω)
            simp only [frictionSymbol_def]; fun_prop
          have hm3 : Measurable lEma := by
            dsimp [lEma]; exact Measurable.mul measurable_const
              (Measurable.div measurable_const (measurable_const.sub
                (Complex.continuous_ofReal.measurable.mul measurable_const)))
          fun_prop)
      · filter_upwards [self_mem_nhdsWithin] with θs _
        filter_upwards with u
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (maternNormalizedDensity_nonneg zero_lt_one hρ u)]
        refine mul_le_mul_of_nonneg_right ?_ (maternNormalizedDensity_nonneg zero_lt_one hρ u)
        rw [hema_pt (θs * u), abs_le]
        have h1 : 0 ≤ b ^ 2 / (b ^ 2 + (θs * u) ^ 2) := by positivity
        have h2 : b ^ 2 / (b ^ 2 + (θs * u) ^ 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (θs * u)]
        have h3 : 0 ≤ (θs * u) ^ 2 * gHat (θs * u) / (b ^ 2 + (θs * u) ^ 2) := by
          have := hg_nonneg (θs * u); positivity
        have h4 := hC_bound (θs * u)
        constructor <;>
          nlinarith [show 0 < 1 / (2 * l) by positivity, show 0 < b ^ 2 / (2 * l ^ 2) by positivity]
      · filter_upwards with u
        have hpt : (fun θs : ℝ ↦ ((lEma (θs * u)).re - (1 / 2 : ℝ) * fHat (θs * u) *
            ‖lEma (θs * u)‖ ^ 2) * maternNormalizedDensity 1 ρ u) =
            fun θs : ℝ ↦ ((1 / (2 * l)) * (b ^ 2 / (b ^ 2 + (θs * u) ^ 2)) -
              (b ^ 2 / (2 * l ^ 2)) * ((θs * u) ^ 2 * gHat (θs * u) / (b ^ 2 + (θs * u) ^ 2))) *
              maternNormalizedDensity 1 ρ u := by ext θs; rw [hema_pt]
        rw [hpt]
        have ht1 : Tendsto (fun θs : ℝ ↦ b ^ 2 / (b ^ 2 + (θs * u) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
          have hc : ContinuousAt (fun θs : ℝ ↦ b ^ 2 / (b ^ 2 + (θs * u) ^ 2)) 0 :=
            ContinuousAt.div continuousAt_const (by fun_prop) (by positivity)
          simpa [div_self (sq_pos_of_pos hb).ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have ht2 : Tendsto (fun θs : ℝ ↦ (θs * u) ^ 2 * gHat (θs * u) / (b ^ 2 + (θs * u) ^ 2))
            (𝓝[>] 0) (𝓝 0) := by
          have hmul0 : Tendsto (fun θs : ℝ ↦ θs * u) (𝓝 0) (𝓝 ((0 : ℝ) * u)) :=
            (continuousAt_id.mul_const u).tendsto
          rw [zero_mul] at hmul0
          exact hg_zero.comp (hmul0.mono_left nhdsWithin_le_nhds)
        have hcomb :=
          ((ht1.const_mul (1 / (2 * l))).sub (ht2.const_mul (b ^ 2 / (2 * l ^ 2)))).mul_const
            (maternNormalizedDensity 1 ρ u)
        simpa [mul_one, mul_zero, sub_zero] using hcomb
    have hmul := hdom.const_mul sAlphaSq
    have heq_lim : sAlphaSq * (1 / (2 * l)) = signalValueBenchmark sAlphaSq l := by
      rw [signalValueBenchmark_def]; ring
    rw [heq_lim] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θs hθs
    exact (spectralFilterObjective_rescale lEma hθs).symm
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.Nonempty.image _ ⟨1, zero_lt_one⟩) ?_
    rintro _ ⟨θs, hθs, rfl⟩
    exact csSup_le ⟨0, ⟨0, h0, by simp [spectralFilterObjective]⟩⟩ (by
      rintro _ ⟨lHat, _, rfl⟩
      exact spectralFilterObjective_le_benchmark hl hf_lower hs.le hν hθs lHat)
  · exact le_of_tendsto hlim (by
      filter_upwards [self_mem_nhdsWithin] with θs hθs
      exact le_csSup_of_le hrate_bdd ⟨θs, hθs, rfl⟩
        (le_csSup (maternAdaptedValue_bddAbove hl hf_lower hs.le hν hθs) ⟨lEma, hema, rfl⟩))

end Papers.arxiv_2610_24558

end
