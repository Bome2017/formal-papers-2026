module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Flamich, Öykü Sıla Güner, Yanxiao
   Liu, Deniz Gündüz, "Scalable Differentially Private Data Compression via Diffusion and
   Stochastic Codes", arXiv:2607.03392, https://arxiv.org/abs/2607.03392. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2607_03392.Defs
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Diffusion Denoising Privacy Guarantees and Moment-Matched Laplace Mechanism (`arXiv:2607.03392`)

Formalizes the diffusion-model privacy analysis of Sections 2.4, 4.1, 4.2, and 5.1, and
Appendices A and B of *Scalable Differentially Private Data Compression via Diffusion and
Stochastic Codes* (`arXiv:2607.03392`).

## Main results

- `gaussian_posterior_density_eq`: exact Bayes/Gaussian posterior identity
  `q(x_s | x_t, x_0) = N(μ_q(x_t, x_0; s, t), σ(s, t)²)` (`eq:diffusion_conditional_posterior`,
  `main.tex:980-984`).
- `gaussianPDFReal_ratio_unbounded`, `gaussian_not_isLocalDP`: same-variance Gaussian density
  ratios are unbounded for distinct means, and non-constant additive Gaussian mechanisms never
  yield pure `ε`-LDP (`main.tex:797, 1130, 1167-1169`).
- `momentMatchedLaplace_mean`, `momentMatchedLaplace_variance`: moment-matched Laplace
  `L(μ, σ / √2)` matches both mean `μ` and variance `σ²` of `N(μ, σ²)` (`main.tex:1136-1138`).
- `laplacePDFReal_ratio_le`: same-scale Laplace density ratio is uniformly bounded by
  `exp(|μ_q - μ_p| / b)` (`main.tex:1170`).
- `laplace_mechanism_isLocalDP`: general 1D Laplace mechanism `ε`-LDP certificate
  (`main.tex:1146`).
- `gaussian_sensitivity_div_posteriorStd`: Appendix A ratio simplification
  `Δ_{t→s} / σ(s, t) = (γ_s σ_{t|s} / (σ_t σ_s)) D_X = √(SNR(s) - SNR(t)) D_X`
  (`main.tex:1308-1320`).
- `diffusion_subpixel_laplace_isLocalDP`, `diffusion_pixel_laplace_isLocalDP`: per-channel
  `ε_ch = √(2 (SNR(s) - SNR(t))) Δ_ch` and `C`-channel per-pixel
  `ε_{t→s} = C √(2 (SNR(s) - SNR(t))) Δ_ch` pure LDP certificates
  (`eq:subpixel_guarantee`, `main.tex:1146-1157`).
- `diffusion_multistep_ppr_isLocalDP`, `rgb_ppr_step_privacy_eq`: multi-step sequential
  composition `ε_total = 2 α ∑_i ε_{t_i → t_{i-1}}` and RGB specialization (`C = 3`, factor `6 α`)
  (`main.tex:1184-1188, 1235-1238`).
- `standardLaplace_log_density_ratio`, `standardLaplace_affine_map`,
  `inverseTransform_standardLaplace`: Appendix B CUDA kernel log density ratio `|z| - |z - μ|`,
  affine reconstruction `b * Z + μ_p ~ L(μ_q, b)`, and inverse-transform sampling from `Unif(0, 1)`
  (`main.tex:1328-1384`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_03392

/-! ### Section 2.4 & Appendix A: DDPM Schedule and SNR Ratio Identities -/

/-- Exact DDPM transition variance simplification when `γ_t² + σ_t² = 1`:
`σ_{t|s}² = (σ_t² - σ_s²) / γ_s²` (`main.tex:978, 984`). -/
theorem sigmaStepSq_eq_of_unit_schedule {γ_s σ_s γ_t σ_t : ℝ} (hγs : γ_s ≠ 0)
    (hs : γ_s ^ 2 + σ_s ^ 2 = 1) (ht : γ_t ^ 2 + σ_t ^ 2 = 1) :
    sigmaStepSq γ_s σ_s γ_t σ_t = (σ_t ^ 2 - σ_s ^ 2) / γ_s ^ 2 := by
  have h1 := gammaStep_sq_mul_add_sigmaStepSq γ_s σ_s γ_t σ_t
  have h2 := gammaStep_mul_left hγs γ_t
  have hsq : gammaStep γ_s γ_t ^ 2 * γ_s ^ 2 = γ_t ^ 2 := by
    rw [← mul_pow, h2]
  have hmul : sigmaStepSq γ_s σ_s γ_t σ_t * γ_s ^ 2 = σ_t ^ 2 - σ_s ^ 2 := by
    have h1' := congrArg (· * γ_s ^ 2) h1
    have hrew : (gammaStep γ_s γ_t ^ 2 * σ_s ^ 2 + sigmaStepSq γ_s σ_s γ_t σ_t) * γ_s ^ 2 =
        (gammaStep γ_s γ_t ^ 2 * γ_s ^ 2) * σ_s ^ 2 + sigmaStepSq γ_s σ_s γ_t σ_t * γ_s ^ 2 := by
      ring
    rw [hrew, hsq] at h1'
    nlinarith
  exact eq_div_of_mul_eq (pow_ne_zero 2 hγs) hmul

/-- Positivity of `sigmaStepSq` whenever `SNR(s) > SNR(t)` and `γ_s, σ_s, σ_t > 0`. -/
theorem sigmaStepSq_pos {γ_s σ_s γ_t σ_t : ℝ} (hγs : 0 < γ_s) (hσs : 0 < σ_s) (hσt : 0 < σ_t)
    (hsnr : snr γ_t σ_t < snr γ_s σ_s) :
    0 < sigmaStepSq γ_s σ_s γ_t σ_t := by
  rw [sigmaStepSq_eq_mul_snr_sub hγs.ne' hσs.ne' hσt.ne']
  exact mul_pos (by positivity) (sub_pos.mpr hsnr)

/-- Positivity of `posteriorStd` when `SNR(s) > SNR(t)`. -/
theorem posteriorStd_pos {γ_s σ_s γ_t σ_t : ℝ} (hγs : 0 < γ_s) (hσs : 0 < σ_s) (hσt : 0 < σ_t)
    (hsnr : snr γ_t σ_t < snr γ_s σ_s) :
    0 < posteriorStd γ_s σ_s γ_t σ_t := by
  have hmul := posteriorStd_mul_sigma_t (γ_s := γ_s) (σ_s := σ_s) (γ_t := γ_t) hσt.ne'
  have hrhs : 0 < sigmaStep γ_s σ_s γ_t σ_t * σ_s :=
    mul_pos (sigmaStep_pos (sigmaStepSq_pos hγs hσs hσt hsnr)) hσs
  nlinarith

/-- **Gaussian conditional posterior quadratic identity** (`eq:diffusion_conditional_posterior`,
`main.tex:980-984`): for the forward Gaussian Markov chain `x_s | x_0 ~ N(γ_s x_0, σ_s²)` and
`x_t | x_s ~ N(γ_{t|s} x_s, σ_{t|s}²)`, the product of forward densities satisfies the exact
Bayes factorization `p(x_s | x_0) p(x_t | x_s) = p(x_t | x_0) q(x_s | x_t, x_0)` where
`q(x_s | x_t, x_0) = N(μ_q(x_t, x_0; s, t), σ(s, t)²)`. -/
theorem gaussian_posterior_density_eq {γ_s σ_s γ_t σ_t : ℝ} (hγs : 0 < γ_s) (hσs : 0 < σ_s)
    (hσt : 0 < σ_t) (hsnr : snr γ_t σ_t < snr γ_s σ_s) (x_0 x_s x_t : ℝ) :
    let v_s : ℝ≥0 := ⟨σ_s ^ 2, sq_nonneg _⟩
    let v_ts : ℝ≥0 := ⟨sigmaStepSq γ_s σ_s γ_t σ_t, (sigmaStepSq_pos hγs hσs hσt hsnr).le⟩
    let v_t : ℝ≥0 := ⟨σ_t ^ 2, sq_nonneg _⟩
    let v_post : ℝ≥0 := ⟨posteriorStd γ_s σ_s γ_t σ_t ^ 2, sq_nonneg _⟩
    gaussianPDFReal (γ_s * x_0) v_s x_s *
        gaussianPDFReal (gammaStep γ_s γ_t * x_s) v_ts x_t =
      gaussianPDFReal (γ_t * x_0) v_t x_t *
        gaussianPDFReal (posteriorMean γ_s σ_s γ_t σ_t x_t x_0) v_post x_s := by
  intro v_s v_ts v_t v_post
  have hts_pos : 0 < sigmaStepSq γ_s σ_s γ_t σ_t := sigmaStepSq_pos hγs hσs hσt hsnr
  have hv_s : (v_s : ℝ) = σ_s ^ 2 := rfl
  have hv_ts : (v_ts : ℝ) = sigmaStepSq γ_s σ_s γ_t σ_t := rfl
  have hv_t : (v_t : ℝ) = σ_t ^ 2 := rfl
  have hv_post_eq : (v_post : ℝ) = sigmaStepSq γ_s σ_s γ_t σ_t * σ_s ^ 2 / σ_t ^ 2 :=
    posteriorStd_sq hts_pos.le
  have hpref :
      (Real.sqrt (2 * Real.pi * (v_s : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (v_ts : ℝ)))⁻¹ =
        (Real.sqrt (2 * Real.pi * (v_t : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (v_post : ℝ)))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    rw [hv_s, hv_ts, hv_t, hv_post_eq]
    field_simp [hσt.ne']
  have hexp :
      -(x_s - γ_s * x_0) ^ 2 / (2 * (v_s : ℝ)) +
          -(x_t - gammaStep γ_s γ_t * x_s) ^ 2 / (2 * (v_ts : ℝ)) =
        -(x_t - γ_t * x_0) ^ 2 / (2 * (v_t : ℝ)) +
          -(x_s - posteriorMean γ_s σ_s γ_t σ_t x_t x_0) ^ 2 / (2 * (v_post : ℝ)) := by
    have hq := posterior_quad_identity hγs.ne' hσs.ne' hσt.ne' hts_pos x_0 x_s x_t
    change -(x_s - γ_s * x_0) ^ 2 / (2 * σ_s ^ 2) +
        -(x_t - gammaStep γ_s γ_t * x_s) ^ 2 / (2 * sigmaStepSq γ_s σ_s γ_t σ_t) =
      -(x_t - γ_t * x_0) ^ 2 / (2 * σ_t ^ 2) +
        -(x_s - posteriorMean γ_s σ_s γ_t σ_t x_t x_0) ^ 2 / (2 * posteriorStd γ_s σ_s γ_t σ_t ^ 2)
    have hq2 := congrArg (fun z : ℝ ↦ -(z / 2)) hq
    simpa only [neg_div, neg_add, add_div, div_div, mul_comm (2 : ℝ)] using hq2
  simp only [gaussianPDFReal]
  calc
    (Real.sqrt (2 * Real.pi * ↑v_s))⁻¹ * Real.exp (-(x_s - γ_s * x_0) ^ 2 / (2 * ↑v_s)) *
        ((Real.sqrt (2 * Real.pi * ↑v_ts))⁻¹ *
          Real.exp (-(x_t - gammaStep γ_s γ_t * x_s) ^ 2 / (2 * ↑v_ts)))
      = ((Real.sqrt (2 * Real.pi * ↑v_s))⁻¹ * (Real.sqrt (2 * Real.pi * ↑v_ts))⁻¹) *
          Real.exp (-(x_s - γ_s * x_0) ^ 2 / (2 * ↑v_s) +
            -(x_t - gammaStep γ_s γ_t * x_s) ^ 2 / (2 * ↑v_ts)) := by
          rw [Real.exp_add]; ring
    _ = ((Real.sqrt (2 * Real.pi * ↑v_t))⁻¹ * (Real.sqrt (2 * Real.pi * ↑v_post))⁻¹) *
          Real.exp (-(x_t - γ_t * x_0) ^ 2 / (2 * ↑v_t) +
            -(x_s - posteriorMean γ_s σ_s γ_t σ_t x_t x_0) ^ 2 / (2 * ↑v_post)) := by
          rw [hpref, hexp]
    _ = (Real.sqrt (2 * Real.pi * ↑v_t))⁻¹ * Real.exp (-(x_t - γ_t * x_0) ^ 2 / (2 * ↑v_t)) *
          ((Real.sqrt (2 * Real.pi * ↑v_post))⁻¹ *
            Real.exp (-(x_s - posteriorMean γ_s σ_s γ_t σ_t x_t x_0) ^ 2 / (2 * ↑v_post))) := by
          rw [Real.exp_add]; ring

/-- **Appendix A sensitivity-to-noise ratio identity** (`sec:appA`, `main.tex:1314-1320`):
`((γ_s σ_{t|s}² / σ_t²) / σ(s, t)) * D_X = (γ_s σ_{t|s} / (σ_t σ_s)) * D_X
  = √(SNR(s) - SNR(t)) * D_X`. -/
theorem gaussian_sensitivity_div_posteriorStd {γ_s σ_s γ_t σ_t D_X : ℝ}
    (hγs : 0 < γ_s) (hσs : 0 < σ_s) (hσt : 0 < σ_t)
    (hsnr : snr γ_t σ_t < snr γ_s σ_s) :
    (γ_s * sigmaStepSq γ_s σ_s γ_t σ_t / σ_t ^ 2) * D_X / posteriorStd γ_s σ_s γ_t σ_t =
      Real.sqrt (snr γ_s σ_s - snr γ_t σ_t) * D_X := by
  have hts_pos : 0 < sigmaStepSq γ_s σ_s γ_t σ_t := sigmaStepSq_pos hγs hσs hσt hsnr
  have hstep1 :
      (γ_s * sigmaStepSq γ_s σ_s γ_t σ_t / σ_t ^ 2) / posteriorStd γ_s σ_s γ_t σ_t =
        γ_s * sigmaStep γ_s σ_s γ_t σ_t / (σ_t * σ_s) := by
    have hpost_pos : 0 < posteriorStd γ_s σ_s γ_t σ_t := posteriorStd_pos hγs hσs hσt hsnr
    have hpmul : posteriorStd γ_s σ_s γ_t σ_t * σ_t = sigmaStep γ_s σ_s γ_t σ_t * σ_s :=
      posteriorStd_mul_sigma_t hσt.ne'
    have hsq : sigmaStep γ_s σ_s γ_t σ_t ^ 2 = sigmaStepSq γ_s σ_s γ_t σ_t :=
      sigmaStep_sq hts_pos.le
    field_simp [hσs.ne', hσt.ne', hpost_pos.ne']
    rw [mul_comm σ_t, hpmul, ← hsq]
    ring
  have hstep2 :
      γ_s * sigmaStep γ_s σ_s γ_t σ_t / (σ_t * σ_s) = Real.sqrt (snr γ_s σ_s - snr γ_t σ_t) := by
    have hlhs_nn : 0 ≤ γ_s * sigmaStep γ_s σ_s γ_t σ_t / (σ_t * σ_s) := by
      have := sigmaStep_nonneg γ_s σ_s γ_t σ_t
      positivity
    rw [← Real.sqrt_sq hlhs_nn]
    congr 1
    rw [div_pow, mul_pow, sigmaStep_sq hts_pos.le,
      sigmaStepSq_eq_mul_snr_sub hγs.ne' hσs.ne' hσt.ne']
    field_simp [hγs.ne', hσs.ne', hσt.ne']
  calc
    (γ_s * sigmaStepSq γ_s σ_s γ_t σ_t / σ_t ^ 2) * D_X / posteriorStd γ_s σ_s γ_t σ_t
      = ((γ_s * sigmaStepSq γ_s σ_s γ_t σ_t / σ_t ^ 2) / posteriorStd γ_s σ_s γ_t σ_t) * D_X := by
          ring
    _ = (γ_s * sigmaStep γ_s σ_s γ_t σ_t / (σ_t * σ_s)) * D_X := by rw [hstep1]
    _ = Real.sqrt (snr γ_s σ_s - snr γ_t σ_t) * D_X := by rw [hstep2]

/-- Per-channel Laplace privacy factor simplification (`main.tex:1148-1153`):
`(γ_s σ_{t|s}² / (σ_t² b(s, t))) * Δ_ch = √(2 (SNR(s) - SNR(t))) * Δ_ch` when
`b(s, t) = σ(s, t) / √2`. -/
theorem laplace_subpixel_epsilon_eq {γ_s σ_s γ_t σ_t Δ_ch : ℝ}
    (hγs : 0 < γ_s) (hσs : 0 < σ_s) (hσt : 0 < σ_t)
    (hsnr : snr γ_t σ_t < snr γ_s σ_s) :
    (γ_s * sigmaStepSq γ_s σ_s γ_t σ_t /
        (σ_t ^ 2 * momentMatchedLaplaceScale (posteriorStd γ_s σ_s γ_t σ_t))) * Δ_ch =
      Real.sqrt (2 * (snr γ_s σ_s - snr γ_t σ_t)) * Δ_ch := by
  have h1 := gaussian_sensitivity_div_posteriorStd (D_X := Δ_ch) hγs hσs hσt hsnr
  rw [Real.sqrt_mul zero_le_two]
  calc
    (γ_s * sigmaStepSq γ_s σ_s γ_t σ_t /
        (σ_t ^ 2 * momentMatchedLaplaceScale (posteriorStd γ_s σ_s γ_t σ_t))) * Δ_ch
      = ((γ_s * sigmaStepSq γ_s σ_s γ_t σ_t / σ_t ^ 2) * Δ_ch) /
          momentMatchedLaplaceScale (posteriorStd γ_s σ_s γ_t σ_t) := by ring
    _ = Real.sqrt 2 *
          ((γ_s * sigmaStepSq γ_s σ_s γ_t σ_t / σ_t ^ 2) * Δ_ch /
            posteriorStd γ_s σ_s γ_t σ_t) := div_momentMatchedLaplaceScale _ _
    _ = Real.sqrt 2 * (Real.sqrt (snr γ_s σ_s - snr γ_t σ_t) * Δ_ch) := by rw [h1]
    _ = Real.sqrt 2 * Real.sqrt (snr γ_s σ_s - snr γ_t σ_t) * Δ_ch := by ring

/-! ### Section 4.1 & 4.2: Gaussian Failure of Pure LDP & Unbounded Density Ratio -/

/-- Exact ratio of two equal-variance Gaussian densities (`eq:denoising_distributions`,
`main.tex:1167-1169`). -/
theorem gaussianPDFReal_ratio_eq (μ₁ μ₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    gaussianPDFReal μ₁ v y / gaussianPDFReal μ₂ v y =
      Real.exp (((μ₁ - μ₂) * y - (μ₁ ^ 2 - μ₂ ^ 2) / 2) / (v : ℝ)) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsq_pos : 0 < Real.sqrt (2 * Real.pi * (v : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  simp only [gaussianPDFReal]
  rw [mul_div_mul_left _ _ (inv_ne_zero hsq_pos.ne'), ← Real.exp_sub]
  congr 1
  field_simp [hv_pos.ne']
  ring

/-- The density ratio of two equal-variance Gaussian distributions with distinct means is
unbounded above (`main.tex:1167-1169`). -/
theorem gaussianPDFReal_ratio_unbounded {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂) {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ B : ℝ, ∃ y : ℝ, B < gaussianPDFReal μ₁ v y / gaussianPDFReal μ₂ v y := by
  intro B
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hd_ne : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hne
  let L : ℝ := max (Real.log (max B 1) + 1) 1
  let y : ℝ := (L * (v : ℝ) + (μ₁ ^ 2 - μ₂ ^ 2) / 2) / (μ₁ - μ₂)
  refine ⟨y, ?_⟩
  rw [gaussianPDFReal_ratio_eq μ₁ μ₂ hv y]
  have harg : ((μ₁ - μ₂) * y - (μ₁ ^ 2 - μ₂ ^ 2) / 2) / (v : ℝ) = L := by
    simp only [y]
    field_simp [hd_ne, hv_pos.ne']
    ring
  rw [harg]
  have h1 : Real.log (max B 1) < L := by
    simp only [L]
    linarith [le_max_left (Real.log (max B 1) + 1) 1]
  have h2 : max B 1 < Real.exp L := by
    have hpos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    rw [← Real.exp_log hpos]
    exact Real.exp_lt_exp.mpr h1
  exact lt_of_le_of_lt (le_max_left B 1) h2

/-- **No non-constant additive Gaussian mechanism is pure `ε`-LDP** (`main.tex:797, 1130`): if
there exist inputs `x, x'` with `μ x ≠ μ x'`, then `x ↦ gaussianReal (μ x) v` (`v ≠ 0`) fails
`IsLocalDP` for every `ε : ℝ`. -/
theorem gaussian_not_isLocalDP {X : Type*} {μ : X → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hnonconst : ∃ x x' : X, μ x ≠ μ x') (ε : ℝ) :
    ¬ IsLocalDP (fun x ↦ gaussianReal (μ x) v) ε := by
  obtain ⟨x, x', hne⟩ := hnonconst
  intro hldp
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  -- Pick `y₀` where `gaussianPDFReal (μ x) v y₀ / gaussianPDFReal (μ x') v y₀ > exp ε + 1`.
  obtain ⟨y₀, hy₀⟩ := gaussianPDFReal_ratio_unbounded hne hv (Real.exp ε + 1)
  have hcont : Continuous (fun y ↦ gaussianPDFReal (μ x) v y / gaussianPDFReal (μ x') v y) := by
    simp_rw [gaussianPDFReal_ratio_eq (μ x) (μ x') hv]
    fun_prop
  have hopen : IsOpen {y : ℝ | Real.exp ε + 1 <
      gaussianPDFReal (μ x) v y / gaussianPDFReal (μ x') v y} :=
    isOpen_lt continuous_const hcont
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen y₀ hy₀
  let S : Set ℝ := Metric.ball y₀ δ
  have hS_meas : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hS_vol_pos : (0 : ℝ≥0∞) < volume S := Metric.measure_ball_pos volume y₀ hδ_pos
  have hS_vol_ne : volume S ≠ ∞ := (measure_ball_lt_top (μ := volume)).ne
  have hpt : ∀ y ∈ S, ENNReal.ofReal (Real.exp ε + 1) * gaussianPDF (μ x') v y ≤
      gaussianPDF (μ x) v y := by
    intro y hy
    have hgt : Real.exp ε + 1 < gaussianPDFReal (μ x) v y / gaussianPDFReal (μ x') v y :=
      hball hy
    have hp2 : 0 < gaussianPDFReal (μ x') v y := gaussianPDFReal_pos _ _ y hv
    have hmul : (Real.exp ε + 1) * gaussianPDFReal (μ x') v y ≤ gaussianPDFReal (μ x) v y :=
      ((lt_div_iff₀ hp2).mp hgt).le
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hmul
  have hle_strict : ENNReal.ofReal (Real.exp ε + 1) * gaussianReal (μ x') v S ≤
      gaussianReal (μ x) v S := by
    rw [gaussianReal_apply _ hv, gaussianReal_apply _ hv,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' hS_meas hpt
  have hpos_rhs : (0 : ℝ≥0∞) < gaussianReal (μ x') v S := by
    rw [gaussianReal_apply _ hv, lintegral_pos_iff_support (measurable_gaussianPDF _ _)]
    have hsupp : Function.support (gaussianPDF (μ x') v) = Set.univ := by
      ext y
      simp only [Function.mem_support, Set.mem_univ, iff_true, gaussianPDF, ne_eq,
        ENNReal.ofReal_eq_zero, not_le]
      exact gaussianPDFReal_pos _ _ y hv
    rw [hsupp, Measure.restrict_apply_univ]
    exact hS_vol_pos
  have hfin_rhs : gaussianReal (μ x') v S ≠ ∞ := measure_ne_top _ _
  have hupper := hldp x x' S hS_meas
  have hchain : ENNReal.ofReal (Real.exp ε + 1) * gaussianReal (μ x') v S ≤
      ENNReal.ofReal (Real.exp ε) * gaussianReal (μ x') v S :=
    hle_strict.trans hupper
  have hlt : ENNReal.ofReal (Real.exp ε) * gaussianReal (μ x') v S <
      ENNReal.ofReal (Real.exp ε + 1) * gaussianReal (μ x') v S := by
    refine ENNReal.mul_lt_mul_left hpos_rhs.ne' hfin_rhs ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  exact hlt.not_ge hchain

/-! ### Moment-Matched Laplace Distribution & Pure LDP Certificates (Section 4.1 & 4.2) -/

/-- The moment-matched Laplace distribution `L(μ, σ / √2)` has mean `μ` (`main.tex:1136-1138`). -/
theorem momentMatchedLaplace_mean {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ y, y ∂TauCeti.Probability.laplaceMeasure μ (momentMatchedLaplaceScale σ) = μ :=
  TauCeti.Probability.integral_id_laplaceMeasure
    (div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)) μ

/-- The moment-matched Laplace distribution `L(μ, σ / √2)` has variance `σ²`, matching
`N(μ, σ²)` (`main.tex:1136-1138`). -/
theorem momentMatchedLaplace_variance {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    variance id (TauCeti.Probability.laplaceMeasure μ (momentMatchedLaplaceScale σ)) = σ ^ 2 := by
  rw [TauCeti.Probability.variance_id_laplaceMeasure (momentMatchedLaplaceScale_pos hσ) μ]
  exact two_mul_momentMatchedLaplaceScale_sq σ

/-- **Same-scale Laplace density ratio identity and uniform bound** (`main.tex:1170`): for
`b > 0`, `laplacePDFReal μ_q b y / laplacePDFReal μ_p b y = exp((|y - μ_p| - |y - μ_q|) / b)`
and is uniformly bounded by `exp(|μ_q - μ_p| / b)`. -/
theorem laplacePDFReal_ratio_eq {b : ℝ} (hb : 0 < b) (μ_q μ_p y : ℝ) :
    TauCeti.Probability.laplacePDFReal μ_q b y / TauCeti.Probability.laplacePDFReal μ_p b y =
      Real.exp ((|y - μ_p| - |y - μ_q|) / b) := by
  rw [TauCeti.Probability.laplacePDFReal_of_pos hb, TauCeti.Probability.laplacePDFReal_of_pos hb,
    mul_div_mul_left _ _ (inv_ne_zero (by positivity)), ← Real.exp_sub]
  congr 1
  ring

/-- Uniform upper bound `laplacePDFReal μ_q b y / laplacePDFReal μ_p b y ≤ exp(|μ_q - μ_p| / b)`
(`main.tex:1170`). -/
theorem laplacePDFReal_ratio_le {b : ℝ} (hb : 0 < b) (μ_q μ_p y : ℝ) :
    TauCeti.Probability.laplacePDFReal μ_q b y / TauCeti.Probability.laplacePDFReal μ_p b y ≤
      Real.exp (|μ_q - μ_p| / b) := by
  rw [laplacePDFReal_ratio_eq hb μ_q μ_p y]
  refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hb.le)
  have htri : |y - μ_p| - |y - μ_q| ≤ |(y - μ_p) - (y - μ_q)| := abs_sub_abs_le_abs_sub _ _
  simpa [sub_sub_sub_cancel_left] using htri

/-- **General 1D Laplace mechanism pure `ε`-LDP theorem** (`dwork2014algorithmic` Theorem 3.6,
used in Section 4.1, `main.tex:1146`): if `|q x - q x'| ≤ Δ` for all `x, x'` and `b > 0`, then
`x ↦ laplaceMeasure (q x) b` is `(Δ / b)`-LDP. -/
theorem laplace_mechanism_isLocalDP {X : Type*} {q : X → ℝ} {Δ b : ℝ} (hb : 0 < b)
    (hsens : ∀ x x' : X, |q x - q x'| ≤ Δ) :
    IsLocalDP (fun x ↦ TauCeti.Probability.laplaceMeasure (q x) b) (Δ / b) := by
  intro x x' S hS
  dsimp only
  rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
    TauCeti.Probability.laplaceMeasure_eq_withDensity,
    withDensity_apply _ hS, withDensity_apply _ hS,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hS fun y _ ↦ ?_
  rw [TauCeti.Probability.laplacePDF_eq_ofReal, TauCeti.Probability.laplacePDF_eq_ofReal,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hp : 0 < TauCeti.Probability.laplacePDFReal (q x') b y :=
    TauCeti.Probability.laplacePDFReal_pos hb (q x') y
  have hrat := (laplacePDFReal_ratio_le hb (q x) (q x') y).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hsens x x') hb.le))
  exact (div_le_iff₀ hp).mp hrat

/-- **Per-channel (subpixel) diffusion Laplace pure LDP certificate** (`eq:subpixel_guarantee`,
`main.tex:1146-1153`): if `|x₀ - x₀'| ≤ Δ_ch` for all `x₀, x₀' : X`, then the moment-matched
Laplace denoising step at `(s, t)` is `√(2 (SNR(s) - SNR(t))) Δ_ch`-LDP. -/
theorem diffusion_subpixel_laplace_isLocalDP {X : Type*} {γ_s σ_s γ_t σ_t x_t Δ_ch : ℝ}
    (hγs : 0 < γ_s) (hσs : 0 < σ_s) (hσt : 0 < σ_t)
    (hsnr : snr γ_t σ_t < snr γ_s σ_s)
    {coord : X → ℝ} (hΔ : ∀ x x' : X, |coord x - coord x'| ≤ Δ_ch) :
    IsLocalDP
      (fun x ↦ TauCeti.Probability.laplaceMeasure
        (posteriorMean γ_s σ_s γ_t σ_t x_t (coord x))
        (momentMatchedLaplaceScale (posteriorStd γ_s σ_s γ_t σ_t)))
      (Real.sqrt (2 * (snr γ_s σ_s - snr γ_t σ_t)) * Δ_ch) := by
  have hts_pos : 0 < sigmaStepSq γ_s σ_s γ_t σ_t := sigmaStepSq_pos hγs hσs hσt hsnr
  have hb_pos : 0 < momentMatchedLaplaceScale (posteriorStd γ_s σ_s γ_t σ_t) :=
    div_pos (posteriorStd_pos hγs hσs hσt hsnr) (Real.sqrt_pos.mpr zero_lt_two)
  have hcoeff_pos : 0 < γ_s * sigmaStepSq γ_s σ_s γ_t σ_t / σ_t ^ 2 := by positivity
  have hsens : ∀ x x' : X,
      |posteriorMean γ_s σ_s γ_t σ_t x_t (coord x) -
          posteriorMean γ_s σ_s γ_t σ_t x_t (coord x')| ≤
        (γ_s * sigmaStepSq γ_s σ_s γ_t σ_t / σ_t ^ 2) * Δ_ch := by
    intro x x'
    have hdiff : posteriorMean γ_s σ_s γ_t σ_t x_t (coord x) -
        posteriorMean γ_s σ_s γ_t σ_t x_t (coord x') =
        (γ_s * sigmaStepSq γ_s σ_s γ_t σ_t / σ_t ^ 2) * (coord x - coord x') :=
      posteriorMean_sub γ_s σ_s γ_t σ_t x_t (coord x) (coord x')
    rw [hdiff, abs_mul, abs_of_pos hcoeff_pos]
    exact mul_le_mul_of_nonneg_left (hΔ x x') hcoeff_pos.le
  have hraw := laplace_mechanism_isLocalDP hb_pos hsens
  have heps : (γ_s * sigmaStepSq γ_s σ_s γ_t σ_t / σ_t ^ 2) * Δ_ch /
      momentMatchedLaplaceScale (posteriorStd γ_s σ_s γ_t σ_t) =
      Real.sqrt (2 * (snr γ_s σ_s - snr γ_t σ_t)) * Δ_ch := by
    rw [← laplace_subpixel_epsilon_eq hγs hσs hσt hsnr]
    ring
  rwa [heps] at hraw

/-- **Per-pixel `C`-channel diffusion Laplace pure LDP certificate** (`main.tex:1154-1157`):
by basic composition over `C` independent channels, the per-pixel mechanism is
`C * √(2 (SNR(s) - SNR(t))) Δ_ch`-LDP. -/
theorem diffusion_pixel_laplace_isLocalDP {X : Type*} (C : ℕ)
    {γ_s σ_s γ_t σ_t Δ_ch : ℝ} (hγs : 0 < γ_s) (hσs : 0 < σ_s) (hσt : 0 < σ_t)
    (hsnr : snr γ_t σ_t < snr γ_s σ_s)
    (x_t : Fin C → ℝ) (pixel : X → Fin C → ℝ)
    (hΔ : ∀ c : Fin C, ∀ x x' : X, |pixel x c - pixel x' c| ≤ Δ_ch) :
    IsLocalDP
      (fun x ↦ Measure.pi fun c : Fin C ↦
        TauCeti.Probability.laplaceMeasure
          (posteriorMean γ_s σ_s γ_t σ_t (x_t c) (pixel x c))
          (momentMatchedLaplaceScale (posteriorStd γ_s σ_s γ_t σ_t)))
      ((C : ℝ) * Real.sqrt (2 * (snr γ_s σ_s - snr γ_t σ_t)) * Δ_ch) := by
  have hb_pos : 0 < momentMatchedLaplaceScale (posteriorStd γ_s σ_s γ_t σ_t) :=
    div_pos (posteriorStd_pos hγs hσs hσt hsnr) (Real.sqrt_pos.mpr zero_lt_two)
  have : ∀ (c : Fin C) (x : X), IsProbabilityMeasure
      (TauCeti.Probability.laplaceMeasure
        (posteriorMean γ_s σ_s γ_t σ_t (x_t c) (pixel x c))
        (momentMatchedLaplaceScale (posteriorStd γ_s σ_s γ_t σ_t))) :=
    fun c x ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb_pos _
  have hpi := isLocalDP_pi
    (M := fun c x ↦ TauCeti.Probability.laplaceMeasure
      (posteriorMean γ_s σ_s γ_t σ_t (x_t c) (pixel x c))
      (momentMatchedLaplaceScale (posteriorStd γ_s σ_s γ_t σ_t)))
    (ε := fun _ : Fin C ↦ Real.sqrt (2 * (snr γ_s σ_s - snr γ_t σ_t)) * Δ_ch)
    (fun c ↦ diffusion_subpixel_laplace_isLocalDP hγs hσs hσt hsnr (hΔ c))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    using hpi

/-- Multi-step sequential composition of `m` per-step `2 α ε_i`-LDP DP-DiPP mechanisms gives
total privacy budget `ε_total = 2 α ∑_i ε_i` (Section 4.2, `main.tex:1184-1188`). -/
theorem diffusion_multistep_ppr_isLocalDP {X : Type*} {m : ℕ} {𝓜 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓜 i)]
    (M : ∀ i, X → Measure (𝓜 i)) [∀ i x, IsProbabilityMeasure (M i x)]
    (α : ℝ) (ε_step : Fin m → ℝ)
    (hstep : ∀ i, IsLocalDP (M i) (2 * α * ε_step i)) :
    IsLocalDP (fun x ↦ Measure.pi (fun i ↦ M i x))
      (2 * α * ∑ i : Fin m, ε_step i) := by
  simpa only [Finset.mul_sum] using isLocalDP_pi M (fun i ↦ 2 * α * ε_step i) hstep

/-- RGB (`C = 3`) per-step PPR privacy budget identity `2 α (3 √(2(SNR(s)-SNR(t))) Δ_ch) =
6 α √(2(SNR(s)-SNR(t))) Δ_ch` (Section 5.1, `main.tex:1237`). -/
theorem rgb_ppr_step_privacy_eq (α snr_s snr_t Δ_ch : ℝ) :
    2 * α * ((3 : ℝ) * Real.sqrt (2 * (snr_s - snr_t)) * Δ_ch) =
      6 * α * Real.sqrt (2 * (snr_s - snr_t)) * Δ_ch := by
  ring

/-! ### Appendix B: Standard Laplace Log Density Ratio, Affine Reconstruction & Inverse CDF -/

/-- **Standard Laplace log density ratio** (`sec:custom_cuda_kernel`, `main.tex:1346-1349`):
`log (laplacePDFReal μ 1 z / laplacePDFReal 0 1 z) = |z| - |z - μ|`. -/
theorem standardLaplace_log_density_ratio (μ z : ℝ) :
    Real.log (TauCeti.Probability.laplacePDFReal μ 1 z /
        TauCeti.Probability.laplacePDFReal 0 1 z) =
      |z| - |z - μ| := by
  rw [laplacePDFReal_ratio_eq one_pos μ 0 z, Real.log_exp]
  simp

/-- **Affine rescaling of standard Laplace** (`sec:custom_cuda_kernel`, `main.tex:1380-1383`):
if `Z ~ L((μ_q - μ_p) / b, 1)` (`b > 0`), then `b * Z + μ_p ~ L(μ_q, b)`. -/
theorem standardLaplace_affine_map {b : ℝ} (hb : 0 < b) (μ_q μ_p : ℝ) :
    (TauCeti.Probability.laplaceMeasure ((μ_q - μ_p) / b) 1).map (fun z ↦ z * b + μ_p) =
      TauCeti.Probability.laplaceMeasure μ_q b := by
  have hmul : (TauCeti.Probability.laplaceMeasure ((μ_q - μ_p) / b) 1).map (fun z ↦ z * b) =
      TauCeti.Probability.laplaceMeasure (μ_q - μ_p) b := by
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
      TauCeti.Probability.laplaceMeasure_eq_withDensity]
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply (measurable_mul_const b) hS,
      withDensity_apply _ ((measurable_mul_const b) hS), withDensity_apply _ hS]
    rw [← lintegral_indicator ((measurable_mul_const b) hS), ← lintegral_indicator hS]
    have hinv : ∫⁻ y : ℝ, S.indicator (TauCeti.Probability.laplacePDF (μ_q - μ_p) b) y =
        ENNReal.ofReal b *
          ∫⁻ z : ℝ, S.indicator (TauCeti.Probability.laplacePDF (μ_q - μ_p) b) (z * b) := by
      have hf_meas : Measurable (S.indicator (TauCeti.Probability.laplacePDF (μ_q - μ_p) b)) :=
        (TauCeti.Probability.measurable_laplacePDF (μ_q - μ_p) b).indicator hS
      conv_lhs => rw [← Real.smul_map_volume_mul_right hb.ne']
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hf_meas (measurable_mul_const b),
        abs_of_pos hb]
    rw [hinv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z * b ∈ S
    · rw [Set.indicator_of_mem (show z ∈ (fun z ↦ z * b) ⁻¹' S from hz),
        Set.indicator_of_mem hz]
      simp only [TauCeti.Probability.laplacePDF_of_pos one_pos,
        TauCeti.Probability.laplacePDF_of_pos hb, ← ENNReal.ofReal_mul hb.le]
      congr 1
      have habs : -|z * b - (μ_q - μ_p)| / b = -|z - (μ_q - μ_p) / b| := by
        have hfac : z * b - (μ_q - μ_p) = b * (z - (μ_q - μ_p) / b) := by
          field_simp [hb.ne']
        rw [hfac, abs_mul, abs_of_pos hb, neg_div, mul_div_cancel_left₀ _ hb.ne']
      rw [habs]
      field_simp [hb.ne']
    · rw [Set.indicator_of_notMem (show z ∉ (fun z ↦ z * b) ⁻¹' S from hz),
        Set.indicator_of_notMem hz, mul_zero]
  have hcomp : (fun z : ℝ ↦ z * b + μ_p) = (· + μ_p) ∘ (fun z : ℝ ↦ z * b) := rfl
  rw [hcomp, ← Measure.map_map (measurable_add_const μ_p) (measurable_mul_const b),
    hmul, TauCeti.Probability.laplaceMeasure_map_add_const]
  simp

/-- **Inverse-transform sampling of standard Laplace `L(0, 1)`** (`sec:custom_cuda_kernel`,
`main.tex:1328-1343`): pushing forward `Unif(0, 1)` by
`u ↦ -(if u - 1/2 ≥ 0 then 1 else -1) * log(1 - 2 |u - 1/2|)` produces the exact CDF of
`L(0, 1)` on every half-line `(-∞, x]`. -/
theorem inverseTransform_standardLaplace_Iic (x : ℝ) :
    (TauCeti.Probability.uniformMeasure 0 1).real
      {u : ℝ | -(if (1 : ℝ) / 2 ≤ u then (1 : ℝ) else -1) *
          Real.log (1 - 2 * |u - 1 / 2|) ≤ x} =
      (TauCeti.Probability.laplaceMeasure 0 1).real (Iic x) := by
  let g : ℝ → ℝ := fun u ↦
    -(if (1 : ℝ) / 2 ≤ u then (1 : ℝ) else -1) * Real.log (1 - 2 * |u - 1 / 2|)
  have hcdf := TauCeti.Probability.cdf_laplaceMeasure_eq one_pos 0 x
  have hprob : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  rw [cdf_eq_real] at hcdf
  rw [hcdf]
  have hunif : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    simp
  rw [hunif, measureReal_restrict_apply' measurableSet_Ioo]
  split_ifs with hx
  · -- Case `x < 0`: `u ∈ (0, 1)` satisfies `g u ≤ x ↔ u ≤ exp(x) / 2`.
    have hbound : Real.exp x / 2 < 1 / 2 := by
      have : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx
      linarith
    have hpos : 0 < Real.exp x / 2 := by positivity
    have hset : {u : ℝ | g u ≤ x} ∩ Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) (Real.exp x / 2) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioc, g]
      constructor
      · rintro ⟨hgu, hu0, hu1⟩
        refine ⟨hu0, ?_⟩
        by_cases hu : (1 : ℝ) / 2 ≤ u
        · rw [ite_eq_left hu] at hgu
          have h1 : 1 - 2 * |u - 1 / 2| = 2 * (1 - u) := by
            rw [abs_of_nonneg (by linarith)]; ring
          have hlog : Real.log (2 * (1 - u)) ≤ 0 :=
            Real.log_nonpos (by linarith) (by linarith)
          rw [h1] at hgu
          linarith
        · rw [ite_eq_right hu] at hgu
          have h1 : 1 - 2 * |u - 1 / 2| = 2 * u := by
            rw [abs_of_nonpos (by linarith)]; ring
          rw [h1] at hgu
          have h2 : Real.log (2 * u) ≤ x := by linarith
          have h3 : 2 * u ≤ Real.exp x := by
            rw [← Real.exp_log (by linarith : 0 < 2 * u)]
            exact Real.exp_le_exp.mpr h2
          linarith
      · rintro ⟨hu0, hule⟩
        refine ⟨?_, hu0, by linarith⟩
        have hu : ¬ ((1 : ℝ) / 2 ≤ u) := by linarith
        rw [ite_eq_right hu]
        have h1 : 1 - 2 * |u - 1 / 2| = 2 * u := by
          rw [abs_of_nonpos (by linarith)]; ring
        rw [h1]
        have h2 : Real.log (2 * u) ≤ x := by
          rw [← Real.log_exp x]
          exact Real.log_le_log (by linarith) (by linarith)
        linarith
    rw [hset, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    simp
  · -- Case `0 ≤ x`: `u ∈ (0, 1)` satisfies `g u ≤ x ↔ u ≤ 1 - exp(-x) / 2`.
    push Not at hx
    have hbound : 1 / 2 ≤ 1 - Real.exp (-x) / 2 := by
      have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hlt1 : 1 - Real.exp (-x) / 2 < 1 := by linarith [Real.exp_pos (-x)]
    have hset : {u : ℝ | g u ≤ x} ∩ Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) (1 - Real.exp (-x) / 2) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioc, g]
      constructor
      · rintro ⟨hgu, hu0, hu1⟩
        refine ⟨hu0, ?_⟩
        by_cases hu : (1 : ℝ) / 2 ≤ u
        · rw [ite_eq_left hu] at hgu
          have h1 : 1 - 2 * |u - 1 / 2| = 2 * (1 - u) := by
            rw [abs_of_nonneg (by linarith)]; ring
          rw [h1] at hgu
          have h2 : -x ≤ Real.log (2 * (1 - u)) := by linarith
          have h3 : Real.exp (-x) ≤ 2 * (1 - u) := by
            rw [← Real.exp_log (by linarith : 0 < 2 * (1 - u))]
            exact Real.exp_le_exp.mpr h2
          linarith
        · linarith
      · rintro ⟨hu0, hule⟩
        refine ⟨?_, hu0, by linarith⟩
        by_cases hu : (1 : ℝ) / 2 ≤ u
        · rw [ite_eq_left hu]
          have h1 : 1 - 2 * |u - 1 / 2| = 2 * (1 - u) := by
            rw [abs_of_nonneg (by linarith)]; ring
          rw [h1]
          have h2 : -x ≤ Real.log (2 * (1 - u)) := by
            rw [← Real.log_exp (-x)]
            exact Real.log_le_log (Real.exp_pos _) (by linarith)
          linarith
        · rw [ite_eq_right hu]
          have h1 : 1 - 2 * |u - 1 / 2| = 2 * u := by
            rw [abs_of_nonpos (by linarith)]; ring
          rw [h1]
          have hlog : Real.log (2 * u) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
          linarith
    rw [hset, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    simp

end Papers.arxiv_2607_03392
