module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivang Rawat, Flaviano Morone, David J.
   Heeger, Stefano Martiniani, "Exact Variance and Fano Factor for Arbitrary Level Crossings in
   Stationary Gaussian Processes", arXiv:2605.25278, https://arxiv.org/abs/2605.25278. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25278.SDHOApplication
public import Papers.arxiv_2605_25278.ZeroLevelAndScaling

import PaperLib.Probability.ParabolicSPDE.StochasticHalfKernel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Filtered Ornstein–Uhlenbeck Noise and Rational Quadratic Applications

Complete formalization of Sections 4.2 and 4.3 (`sec:filtered_noise`, `sec:rational_quadratic`) of
`arXiv:2605.25278`:
1. **Mean-reverting process with Ornstein–Uhlenbeck noise (§4.2)**:
   - Autocorrelation `ouNoiseACF`, critical `κ = 1` limit `ouNoiseCriticalACF`, and power spectral
     density `ouNoisePSD`.
   - Removable singularity at `κ = 1`: `ouNoiseACF_at_one` and `tendsto_ouNoiseACF_at_one`.
   - Exact algebraic equivalence to the overdamped and critically damped SDHO (`arxiv.tex:580-582`):
     `ouNoiseACF_eq_sdhoOverdampedACF`, `ouNoisePSD_eq_sdhoPSD`,
     `ouNoiseCriticalACF_eq_sdhoCriticalACF`.
   - Full analytic properties and genuine `C¹`-sample-path Gaussian process realizations yielding
     exact finite-time variances and long-time Fano factor convergence.
2. **Rational quadratic correlation function (§4.3)**:
   - Autocorrelation `rqACF`, squared-exponential limit `gaussianACF`, `C^∞` regularity, explicit
     first and second derivatives, strict maximum at `0`, and decay at infinity for all `α > 0`.
   - Gamma–Gaussian mixture identity (`rqACF_eq_gamma_mixture`), joint position–velocity covariance
     positivity (`isCovarianceKernel_jointJetKernel_rqACF`), Geman integrability, and genuine
     `C¹`-sample-path Gaussian process realization (`exists_rq_process`) for all `α > 0`.
   - Exact Piterbarg characterization (`isPiterbargIntegrable_rqACF_iff : ... ↔ 1 < α`), failure at
     `α = 3 / 4` (`not_isPiterbargIntegrable_rqACF_three_quarters`), `L¹(0, ∞)` component
     integrability for all `1 / 2 < α` (`integrableOn_components_rqACF_of_half_lt`), and pure-DCT
     Fano factor convergence for all `1 / 2 < α` including `α = 3 / 4` (Fig. 6).
   - Squared-exponential limit as `α → ∞` (`tendsto_rqACF_atTop_alpha`) and exact `(σ, τ)` scaling
     and `τ`-invariance of `fanoUpcrossing` and `fanoCrossing`.

## Main declarations

- `Papers.arxiv_2605_25278.ouNoiseACF`, `ouNoiseCriticalACF`, `ouNoisePSD`
- `Papers.arxiv_2605_25278.ouNoiseACF_at_one`, `tendsto_ouNoiseACF_at_one`
- `Papers.arxiv_2605_25278.ouNoiseACF_eq_sdhoOverdampedACF`, `ouNoisePSD_eq_sdhoPSD`,
  `ouNoiseCriticalACF_eq_sdhoCriticalACF`
- `Papers.arxiv_2605_25278.ouNoiseACF_zero`, `ouNoiseCriticalACF_zero`,
  `ouNoiseACF_properties`, `ouNoiseCriticalACF_properties`,
  `exists_ouNoise_process`, `exists_ouNoiseCritical_process`
- `Papers.arxiv_2605_25278.rqACF`, `gaussianACF`
- `Papers.arxiv_2605_25278.contDiff_rqACF`, `rqACF_zero`, `deriv_rqACF`, `deriv_rqACF_zero`,
  `deriv2_rqACF`, `neg_deriv2_rqACF_zero`, `abs_rqACF_lt_zero`,
  `tendsto_rqACF_atTop`, `tendsto_deriv_rqACF_atTop`, `tendsto_deriv2_rqACF_atTop`
- `Papers.arxiv_2605_25278.rqACF_eq_gamma_mixture`, `isCovarianceKernel_jointJetKernel_rqACF`,
  `isCovarianceKernel_statKernel_rqACF`, `isGemanIntegrable_rqACF`, `exists_rq_process`
- `Papers.arxiv_2605_25278.isPiterbargIntegrable_rqACF_iff`,
  `not_isPiterbargIntegrable_rqACF_three_quarters`, `integrableOn_components_rqACF_of_half_lt`,
  `exists_rq_process_fano_of_half_lt`, `exists_rq_process_fano_three_quarters`
- `Papers.arxiv_2605_25278.tendsto_rqACF_atTop_alpha`, `rqACF_scaled`,
  `fanoUpcrossing_rqACF_scaled`, `fanoCrossing_rqACF_scaled`,
  `fanoUpcrossing_rqACF_tau_indep`, `fanoCrossing_rqACF_tau_indep`,
  `fanoUpcrossing_rqACF_scale_invariance`, `fanoCrossing_rqACF_scale_invariance`

## Source correspondence

- `arxiv.tex` (`arXiv:2605.25278`):
  `sec:filtered_noise`, `eq:OU_noise_eqns`, `eq:corr_func_OU_noise`,
  `sec:rational_quadratic`, Eq. 610, `fig:rational_quadratic`.

## Formalization Notes

None (the `κ = 1` removable singularity in `eq:corr_func_OU_noise` is handled continuously via
`ouNoiseCriticalACF` and `tendsto_ouNoiseACF_at_one`; Fig. 6's `α = 3 / 4` rational quadratic
regime falls outside Piterbarg's sufficient moment condition but converges unconditionally via
pure-DCT `L¹` integrability in `exists_rq_process_fano_three_quarters`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology FourierTransform

namespace Papers.arxiv_2605_25278

/-! ### 1. Mean-Reverting Process with Ornstein–Uhlenbeck Noise (§4.2) -/

section FilteredOUNoise

/-- Autocorrelation function `r_y(t)` of a mean-reverting process driven by Ornstein–Uhlenbeck
noise (`eq:corr_func_OU_noise`, `arxiv.tex:564`). -/
def ouNoiseACF (σ τ_e κ t : ℝ) : ℝ :=
  (σ ^ 2 * κ / (1 - κ ^ 2)) * (Real.exp (-|t| / τ_e) - κ * Real.exp (-|t| / (κ * τ_e)))

/-- Unfolding characterization of `ouNoiseACF`. -/
theorem ouNoiseACF_def (σ τ_e κ t : ℝ) :
    ouNoiseACF σ τ_e κ t =
      (σ ^ 2 * κ / (1 - κ ^ 2)) * (Real.exp (-|t| / τ_e) - κ * Real.exp (-|t| / (κ * τ_e))) := by
  rfl

/-- Critical (`κ = 1`, i.e. `τ_f = τ_e`) autocorrelation function of the OU-driven mean-reverting
process, obtained as the continuous `κ → 1` limit of `ouNoiseACF`. -/
def ouNoiseCriticalACF (σ τ_e t : ℝ) : ℝ :=
  (σ ^ 2 / 2) * (1 + |t| / τ_e) * Real.exp (-|t| / τ_e)

/-- Unfolding characterization of `ouNoiseCriticalACF`. -/
theorem ouNoiseCriticalACF_def (σ τ_e t : ℝ) :
    ouNoiseCriticalACF σ τ_e t = (σ ^ 2 / 2) * (1 + |t| / τ_e) * Real.exp (-|t| / τ_e) := by
  rfl

/-- Power spectral density `S_y(ω)` of the OU-driven mean-reverting process (`eq:OU_noise_eqns`,
`arxiv.tex:555-564`). -/
def ouNoisePSD (σ τ_e κ ω : ℝ) : ℝ :=
  2 * σ ^ 2 * κ * τ_e / ((1 + τ_e ^ 2 * ω ^ 2) * (1 + (κ * τ_e) ^ 2 * ω ^ 2))

/-- Unfolding characterization of `ouNoisePSD`. -/
theorem ouNoisePSD_def (σ τ_e κ ω : ℝ) :
    ouNoisePSD σ τ_e κ ω =
      2 * σ ^ 2 * κ * τ_e / ((1 + τ_e ^ 2 * ω ^ 2) * (1 + (κ * τ_e) ^ 2 * ω ^ 2)) := by
  rfl

/-- **Removable singularity at `κ = 1` (`eq:corr_func_OU_noise`, `arxiv.tex:564`)**:
at `κ = 1`, the unguarded quotient `ouNoiseACF σ τ_e 1 t` evaluates to `0` by division-by-zero
totalization, whereas the continuous variance limit is `σ² / 2` (`tendsto_ouNoiseACF_at_one`). -/
theorem ouNoiseACF_at_one (σ τ_e t : ℝ) :
    ouNoiseACF σ τ_e 1 t = 0 ∧ (σ ≠ 0 → (0 : ℝ) ≠ σ ^ 2 / 2) := by
  refine ⟨by simp [ouNoiseACF_def], fun hσ ↦ ?_⟩
  exact (div_pos (sq_pos_of_ne_zero hσ) two_pos).ne

/-- **Continuous `κ → 1` limit of `ouNoiseACF` (`eq:corr_func_OU_noise`)**: as `κ → 1` (`κ ≠ 1`),
`ouNoiseACF σ τ_e κ t` converges to `ouNoiseCriticalACF σ τ_e t`. -/
theorem tendsto_ouNoiseACF_at_one {σ τ_e : ℝ} (hτ : 0 < τ_e) (t : ℝ) :
    Tendsto (fun κ ↦ ouNoiseACF σ τ_e κ t) (𝓝[≠] 1) (𝓝 (ouNoiseCriticalACF σ τ_e t)) := by
  let f : ℝ → ℝ := fun κ ↦ κ * Real.exp (-|t| / (κ * τ_e))
  have hf_deriv : HasDerivAt f ((1 + |t| / τ_e) * Real.exp (-|t| / τ_e)) 1 := by
    have hden : HasDerivAt (fun κ : ℝ ↦ κ * τ_e) τ_e 1 := by
      simpa only [one_mul] using (hasDerivAt_id' (1 : ℝ)).mul_const τ_e
    have hdiv : HasDerivAt (fun κ : ℝ ↦ -|t| / (κ * τ_e)) (|t| / τ_e) 1 := by
      have h1 := (hasDerivAt_const (1 : ℝ) (-|t|)).div hden (by simp [hτ.ne'])
      convert h1 using 1
      field_simp [hτ.ne']; ring
    have hexp : HasDerivAt (fun κ : ℝ ↦ Real.exp (-|t| / (κ * τ_e)))
        (Real.exp (-|t| / τ_e) * (|t| / τ_e)) 1 := by
      simpa only [one_mul] using hdiv.exp
    have hprod := (hasDerivAt_id (1 : ℝ)).mul hexp
    convert hprod using 1
    · rfl
    · simp only [one_mul, id_eq]; ring
  have hslope : Tendsto (slope f 1) (𝓝[≠] 1) (𝓝 ((1 + |t| / τ_e) * Real.exp (-|t| / τ_e))) :=
    hasDerivAt_iff_tendsto_slope.mp hf_deriv
  have hpre : Tendsto (fun κ : ℝ ↦ σ ^ 2 * κ / (1 + κ)) (𝓝[≠] 1) (𝓝 (σ ^ 2 / 2)) := by
    have hcont : ContinuousAt (fun κ : ℝ ↦ σ ^ 2 * κ / (1 + κ)) 1 :=
      (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id)
        (by norm_num)
    simpa [mul_one, show (1 : ℝ) + 1 = 2 by norm_num] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hmul := hpre.mul hslope
  have hlim : (σ ^ 2 / 2) * ((1 + |t| / τ_e) * Real.exp (-|t| / τ_e)) =
      ouNoiseCriticalACF σ τ_e t := by
    rw [ouNoiseCriticalACF_def]; ring
  rw [hlim] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi (-1 : ℝ)))]
    with κ (hκ1 : κ ≠ 1) (hκm1 : -1 < κ)
  have h1p : 1 + κ ≠ 0 := by linarith
  have hsub : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ1
  simp only [ouNoiseACF_def, slope_def_field, f, one_mul]
  rw [show 1 - κ ^ 2 = -((1 + κ) * (κ - 1)) by ring]
  field_simp [h1p, hsub]
  ring

private lemma ouNoise_sdho_params {τ_e κ : ℝ} (hτ : 0 < τ_e) (hκ : 0 < κ) (hκ1 : κ ≠ 1) :
    let ω₀ : ℝ := 1 / (τ_e * √κ)
    let ζ : ℝ := (1 + κ) / (2 * √κ)
    0 < ω₀ ∧ 1 < ζ ∧ √(ζ ^ 2 - 1) = |1 - κ| / (2 * √κ) := by
  intro ω₀ ζ
  have hsκ : 0 < √κ := Real.sqrt_pos.mpr hκ
  have hω₀ : 0 < ω₀ := by dsimp only [ω₀]; positivity
  have hsq : ζ ^ 2 - 1 = (|1 - κ| / (2 * √κ)) ^ 2 := by
    dsimp only [ζ]
    rw [div_pow, div_pow, sq_abs, mul_pow, Real.sq_sqrt hκ.le]
    field_simp [hκ.ne']
    ring
  have hζ_gt : 1 < ζ := by
    have hsq_pos : 0 < ζ ^ 2 - 1 := by
      rw [hsq]
      exact sq_pos_of_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr hκ1.symm)) (by positivity))
    have hζ_pos : 0 < ζ := by dsimp only [ζ]; positivity
    nlinarith
  exact ⟨hω₀, hζ_gt, by rw [hsq, Real.sqrt_sq (by positivity)]⟩

/-- **Exact equivalence between the OU-driven mean-reverting ACF and the overdamped SDHO ACF
(`arxiv.tex:580-582`)**: holds for both `0 < κ < 1` and `1 < κ`. -/
theorem ouNoiseACF_eq_sdhoOverdampedACF {σ τ_e κ : ℝ} (hτ : 0 < τ_e) (hκ : 0 < κ) (hκ1 : κ ≠ 1)
    (t : ℝ) :
    ouNoiseACF σ τ_e κ t =
      sdhoOverdampedACF (1 / (τ_e * √κ)) ((1 + κ) / (2 * √κ))
        (σ ^ 2 / (τ_e ^ 2 * (1 + κ))) t := by
  let ω₀ : ℝ := 1 / (τ_e * √κ)
  let ζ : ℝ := (1 + κ) / (2 * √κ)
  let temp : ℝ := σ ^ 2 / (τ_e ^ 2 * (1 + κ))
  obtain ⟨_, _, hsqrt⟩ := ouNoise_sdho_params hτ hκ hκ1
  have hsκ : 0 < √κ := Real.sqrt_pos.mpr hκ
  have hsqκ : √κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have h1p : 0 < 1 + κ := by linarith
  have hpre : temp / (2 * ω₀ ^ 2) = σ ^ 2 * κ / (2 * (1 + κ)) := by
    dsimp only [temp, ω₀]
    rw [div_pow, one_pow, mul_pow, hsqκ]
    field_simp [hτ.ne', hκ.ne', h1p.ne']
  rw [ouNoiseACF_def, sdhoOverdampedACF_def]
  change (σ ^ 2 * κ / (1 - κ ^ 2)) * (Real.exp (-|t| / τ_e) - κ * Real.exp (-|t| / (κ * τ_e))) =
    (temp / (2 * ω₀ ^ 2)) *
      ((1 + ζ / √(ζ ^ 2 - 1)) * Real.exp (-(ω₀ * (ζ - √(ζ ^ 2 - 1))) * |t|) +
        (1 - ζ / √(ζ ^ 2 - 1)) * Real.exp (-(ω₀ * (ζ + √(ζ ^ 2 - 1))) * |t|))
  rw [hpre, hsqrt]
  rcases lt_or_gt_of_ne hκ1 with hlt | hgt
  · have h1m : 0 < 1 - κ := sub_pos.mpr hlt
    rw [abs_of_pos h1m]
    have ha₁ : -(ω₀ * (ζ - (1 - κ) / (2 * √κ))) * |t| = -|t| / τ_e := by
      dsimp only [ω₀, ζ]
      have h1 : (1 + κ) / (2 * √κ) - (1 - κ) / (2 * √κ) = √κ := by
        rw [← sub_div, show 1 + κ - (1 - κ) = 2 * κ by ring,
          mul_div_mul_left _ _ two_ne_zero, Real.div_sqrt]
      rw [h1]; field_simp [hτ.ne', hsκ.ne']
    have ha₂ : -(ω₀ * (ζ + (1 - κ) / (2 * √κ))) * |t| = -|t| / (κ * τ_e) := by
      dsimp only [ω₀, ζ]
      have h1 : (1 + κ) / (2 * √κ) + (1 - κ) / (2 * √κ) = 1 / √κ := by
        rw [← add_div, show 1 + κ + (1 - κ) = 2 by ring, div_mul_eq_div_div, div_self two_ne_zero]
      rw [h1]; field_simp [hτ.ne', hsκ.ne', hκ.ne']; rw [hsqκ]; ring
    have hc₁ : 1 + ζ / ((1 - κ) / (2 * √κ)) = 2 / (1 - κ) := by
      dsimp only [ζ]; field_simp [hsκ.ne', h1m.ne']; ring
    have hc₂ : 1 - ζ / ((1 - κ) / (2 * √κ)) = -(2 * κ) / (1 - κ) := by
      dsimp only [ζ]; field_simp [hsκ.ne', h1m.ne']; ring
    rw [ha₁, ha₂, hc₁, hc₂]
    have h1m2 : 1 - κ ^ 2 ≠ 0 := by nlinarith
    field_simp [h1p.ne', h1m.ne', h1m2]
    ring
  · have hkm1 : 0 < κ - 1 := sub_pos.mpr hgt
    rw [abs_of_neg (by linarith : 1 - κ < 0), neg_sub]
    have ha₁ : -(ω₀ * (ζ - (κ - 1) / (2 * √κ))) * |t| = -|t| / (κ * τ_e) := by
      dsimp only [ω₀, ζ]
      have h1 : (1 + κ) / (2 * √κ) - (κ - 1) / (2 * √κ) = 1 / √κ := by
        rw [← sub_div, show 1 + κ - (κ - 1) = 2 by ring, div_mul_eq_div_div, div_self two_ne_zero]
      rw [h1]; field_simp [hτ.ne', hsκ.ne', hκ.ne']; rw [hsqκ]; ring
    have ha₂ : -(ω₀ * (ζ + (κ - 1) / (2 * √κ))) * |t| = -|t| / τ_e := by
      dsimp only [ω₀, ζ]
      have h1 : (1 + κ) / (2 * √κ) + (κ - 1) / (2 * √κ) = √κ := by
        rw [← add_div, show 1 + κ + (κ - 1) = 2 * κ by ring,
          mul_div_mul_left _ _ two_ne_zero, Real.div_sqrt]
      rw [h1]; field_simp [hτ.ne', hsκ.ne']
    have hc₁ : 1 + ζ / ((κ - 1) / (2 * √κ)) = 2 * κ / (κ - 1) := by
      dsimp only [ζ]; field_simp [hsκ.ne', hkm1.ne']; ring
    have hc₂ : 1 - ζ / ((κ - 1) / (2 * √κ)) = -2 / (κ - 1) := by
      dsimp only [ζ]; field_simp [hsκ.ne', hkm1.ne']; ring
    rw [ha₁, ha₂, hc₁, hc₂]
    have h1m2 : 1 - κ ^ 2 ≠ 0 := by nlinarith
    field_simp [h1p.ne', hkm1.ne', h1m2]
    ring

/-- **Exact equivalence between the OU-driven mean-reverting PSD and the SDHO PSD** for all
`0 < τ_e` and `0 < κ` (including the critical point `κ = 1`). -/
theorem ouNoisePSD_eq_sdhoPSD {σ τ_e κ : ℝ} (hτ : 0 < τ_e) (hκ : 0 < κ) (ω : ℝ) :
    ouNoisePSD σ τ_e κ ω =
      sdhoPSD (1 / (τ_e * √κ)) ((1 + κ) / (2 * √κ)) (σ ^ 2 / (τ_e ^ 2 * (1 + κ))) ω := by
  have hsκ : 0 < √κ := Real.sqrt_pos.mpr hκ
  have hsqκ : √κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have h1p : 0 < 1 + κ := by linarith
  have hd1 : 0 < (1 + τ_e ^ 2 * ω ^ 2) * (1 + (κ * τ_e) ^ 2 * ω ^ 2) := by positivity
  rw [ouNoisePSD_def, sdhoPSD_def]
  have hnum : 4 * ((1 + κ) / (2 * √κ)) * (1 / (τ_e * √κ)) * (σ ^ 2 / (τ_e ^ 2 * (1 + κ))) =
      2 * σ ^ 2 / (κ * τ_e ^ 3) := by
    field_simp [hsκ.ne', hτ.ne', hκ.ne', h1p.ne']; rw [hsqκ]; ring
  have hden : ((1 / (τ_e * √κ)) ^ 2 - ω ^ 2) ^ 2 +
        (2 * ((1 + κ) / (2 * √κ)) * (1 / (τ_e * √κ)) * ω) ^ 2 =
      ((1 + τ_e ^ 2 * ω ^ 2) * (1 + (κ * τ_e) ^ 2 * ω ^ 2)) / (κ ^ 2 * τ_e ^ 4) := by
    have ht1 : (1 / (τ_e * √κ)) ^ 2 = 1 / (κ * τ_e ^ 2) := by
      rw [div_pow, one_pow, mul_pow, hsqκ]; ring
    have ht2 : 2 * ((1 + κ) / (2 * √κ)) * (1 / (τ_e * √κ)) * ω = (1 + κ) * ω / (κ * τ_e) := by
      field_simp [hsκ.ne', hτ.ne', hκ.ne']; rw [hsqκ]
    rw [ht1, ht2]
    field_simp [hκ.ne', hτ.ne']
    ring
  rw [hnum, hden]
  field_simp [hκ.ne', hτ.ne', hd1.ne']

/-- **Exact equivalence between the critical OU-driven ACF (`κ = 1`) and the critically damped
SDHO ACF (`ζ = 1`)**. -/
theorem ouNoiseCriticalACF_eq_sdhoCriticalACF {σ τ_e : ℝ} (hτ : 0 < τ_e) (t : ℝ) :
    ouNoiseCriticalACF σ τ_e t = sdhoCriticalACF (1 / τ_e) (σ ^ 2 / (2 * τ_e ^ 2)) t := by
  rw [ouNoiseCriticalACF_def, sdhoCriticalACF_def]
  have h1 : σ ^ 2 / (2 * τ_e ^ 2) / (1 / τ_e) ^ 2 = σ ^ 2 / 2 := by
    rw [div_pow, one_pow]; field_simp [hτ.ne']
  have h2 : -(1 / τ_e) * |t| = -|t| / τ_e := by ring
  have h3 : 1 + 1 / τ_e * |t| = 1 + |t| / τ_e := by ring
  rw [h1, h2, h3]
  ring

/-- Variance at lag `0` of the OU-driven mean-reverting process (`arxiv.tex:566`):
`r_y(0) = σ² κ / (1 + κ)`. -/
theorem ouNoiseACF_zero {σ τ_e κ : ℝ} (hκ1 : κ ≠ 1) (hκm1 : κ ≠ -1) :
    ouNoiseACF σ τ_e κ 0 = σ ^ 2 * κ / (1 + κ) := by
  have h1p : 1 + κ ≠ 0 := by intro h; exact hκm1 (by linarith)
  have h1m : 1 - κ ≠ 0 := sub_ne_zero.mpr hκ1.symm
  have h1m2 : 1 - κ ^ 2 ≠ 0 := by
    rw [show 1 - κ ^ 2 = (1 - κ) * (1 + κ) by ring]; exact mul_ne_zero h1m h1p
  simp only [ouNoiseACF_def, abs_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
  field_simp [h1p, h1m2]
  ring

/-- Variance at lag `0` of the critical (`κ = 1`) OU-driven mean-reverting process: `σ² / 2`. -/
theorem ouNoiseCriticalACF_zero (σ τ_e : ℝ) :
    ouNoiseCriticalACF σ τ_e 0 = σ ^ 2 / 2 := by
  simp [ouNoiseCriticalACF_def]

/-- Full analytic properties of the OU-driven mean-reverting autocorrelation `ouNoiseACF` for
`0 < σ`, `0 < τ_e`, `0 < κ`, `κ ≠ 1`, transferred directly from `sdhoOverdampedACF_properties`. -/
theorem ouNoiseACF_properties {σ τ_e κ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ_e) (hκ : 0 < κ)
    (hκ1 : κ ≠ 1) :
    ContDiff ℝ 2 (ouNoiseACF σ τ_e κ) ∧
      ouNoiseACF σ τ_e κ 0 = σ ^ 2 * κ / (1 + κ) ∧
      deriv (ouNoiseACF σ τ_e κ) 0 = 0 ∧
      -deriv^[2] (ouNoiseACF σ τ_e κ) 0 = σ ^ 2 / (τ_e ^ 2 * (1 + κ)) ∧
      (∀ t ≠ 0, |ouNoiseACF σ τ_e κ t| < ouNoiseACF σ τ_e κ 0) ∧
      Tendsto (ouNoiseACF σ τ_e κ) atTop (𝓝 0) ∧
      IsGemanIntegrable (ouNoiseACF σ τ_e κ) 1 ∧
      IsPiterbargIntegrable (ouNoiseACF σ τ_e κ) ∧
      IsCovarianceKernel (statKernel (ouNoiseACF σ τ_e κ)) := by
  obtain ⟨hω₀, hζ, _⟩ := ouNoise_sdho_params hτ hκ hκ1
  have htemp : 0 < σ ^ 2 / (τ_e ^ 2 * (1 + κ)) := by positivity
  have heq : ouNoiseACF σ τ_e κ =
      sdhoOverdampedACF (1 / (τ_e * √κ)) ((1 + κ) / (2 * √κ))
        (σ ^ 2 / (τ_e ^ 2 * (1 + κ))) :=
    funext (ouNoiseACF_eq_sdhoOverdampedACF hτ hκ hκ1)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := sdhoOverdampedACF_properties hω₀ hζ htemp
  have hr0 : σ ^ 2 / (τ_e ^ 2 * (1 + κ)) / (1 / (τ_e * √κ)) ^ 2 = σ ^ 2 * κ / (1 + κ) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hκ.le]
    field_simp [hτ.ne', hκ.ne', (by linarith : 1 + κ ≠ 0)]
  rw [heq]
  exact ⟨h1, h2.trans hr0, h3, h4, h5, h6, h7, h8, h9⟩

/-- Full analytic properties of the critical (`κ = 1`) OU-driven autocorrelation
`ouNoiseCriticalACF` for `0 < σ`, `0 < τ_e`, transferred directly from
`sdhoCriticalACF_properties`. -/
theorem ouNoiseCriticalACF_properties {σ τ_e : ℝ} (hσ : 0 < σ) (hτ : 0 < τ_e) :
    ContDiff ℝ 2 (ouNoiseCriticalACF σ τ_e) ∧
      ouNoiseCriticalACF σ τ_e 0 = σ ^ 2 / 2 ∧
      deriv (ouNoiseCriticalACF σ τ_e) 0 = 0 ∧
      -deriv^[2] (ouNoiseCriticalACF σ τ_e) 0 = σ ^ 2 / (2 * τ_e ^ 2) ∧
      (∀ t ≠ 0, |ouNoiseCriticalACF σ τ_e t| < ouNoiseCriticalACF σ τ_e 0) ∧
      Tendsto (ouNoiseCriticalACF σ τ_e) atTop (𝓝 0) ∧
      IsGemanIntegrable (ouNoiseCriticalACF σ τ_e) 1 ∧
      IsPiterbargIntegrable (ouNoiseCriticalACF σ τ_e) ∧
      IsCovarianceKernel (statKernel (ouNoiseCriticalACF σ τ_e)) := by
  have heq : ouNoiseCriticalACF σ τ_e = sdhoCriticalACF (1 / τ_e) (σ ^ 2 / (2 * τ_e ^ 2)) :=
    funext (ouNoiseCriticalACF_eq_sdhoCriticalACF hτ)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ :=
    sdhoCriticalACF_properties (by positivity : 0 < 1 / τ_e)
      (by positivity : 0 < σ ^ 2 / (2 * τ_e ^ 2))
  have hr0 : σ ^ 2 / (2 * τ_e ^ 2) / (1 / τ_e) ^ 2 = σ ^ 2 / 2 := by
    rw [div_pow, one_pow]; field_simp [hτ.ne']
  rw [heq]
  exact ⟨h1, h2.trans hr0, h3, h4, h5, h6, h7, h8, h9⟩

/-- **OU-driven mean-reverting `C¹`-path Gaussian process realization (`0 < κ`, `κ ≠ 1`)**:
constructs a genuine `C¹`-sample-path stationary centered Gaussian process with autocorrelation
`ouNoiseACF σ τ_e κ`, yielding exact Rice mean, finite-time upcrossing and total-crossing
variances, and long-time Fano factor convergence (`sec:filtered_noise`,
`thrm:main_theorem_upcrossing`, `thrm:main_theorem_crossing`). -/
theorem exists_ouNoise_process {σ τ_e κ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ_e) (hκ : 0 < κ)
    (hκ1 : κ ≠ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      IsStationaryCenteredGaussianProcess X P (ouNoiseACF σ τ_e κ) ∧
      (∀ ω, ContDiff ℝ 1 (X · ω)) ∧
      (∀ u : ℝ, ∀ T : ℝ, 0 < T →
        ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P =
          T * ((2 * Real.pi)⁻¹ * (1 / (τ_e * √κ)) *
            Real.exp (-u ^ 2 * (1 + κ) / (2 * σ ^ 2 * κ))) ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] =
          T * ((2 * Real.pi)⁻¹ * (1 / (τ_e * √κ)) *
              Real.exp (-u ^ 2 * (1 + κ) / (2 * σ ^ 2 * κ))) +
            2 * T * ∫ t in Set.Ioc 0 T,
              (1 - t / T) * integrandUpcrossing (ouNoiseACF σ τ_e κ) u t ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] =
          T * (Real.pi⁻¹ * (1 / (τ_e * √κ)) *
              Real.exp (-u ^ 2 * (1 + κ) / (2 * σ ^ 2 * κ))) +
            2 * T * ∫ t in Set.Ioc 0 T,
              (1 - t / T) * integrandCrossing (ouNoiseACF σ τ_e κ) u t) ∧
      (∀ u : ℝ,
        Tendsto (fun T : ℝ ↦
            Var[fun ω ↦
                (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] /
              ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P)
          atTop (𝓝 (fanoUpcrossing (ouNoiseACF σ τ_e κ) u)) ∧
        Tendsto (fun T : ℝ ↦
            Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] /
              ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ) ∂P)
          atTop (𝓝 (fanoCrossing (ouNoiseACF σ τ_e κ) u))) := by
  obtain ⟨hω₀, hζ, _⟩ := ouNoise_sdho_params hτ hκ hκ1
  have htemp : 0 < σ ^ 2 / (τ_e ^ 2 * (1 + κ)) := by positivity
  have heq : ouNoiseACF σ τ_e κ =
      sdhoOverdampedACF (1 / (τ_e * √κ)) ((1 + κ) / (2 * √κ))
        (σ ^ 2 / (τ_e ^ 2 * (1 + κ))) :=
    funext (ouNoiseACF_eq_sdhoOverdampedACF hτ hκ hκ1)
  have hexp : ∀ u : ℝ,
      -u ^ 2 * (1 / (τ_e * √κ)) ^ 2 / (2 * (σ ^ 2 / (τ_e ^ 2 * (1 + κ)))) =
        -u ^ 2 * (1 + κ) / (2 * σ ^ 2 * κ) := fun u ↦ by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hκ.le]
    field_simp [hσ.ne', hτ.ne', hκ.ne', (by linarith : 1 + κ ≠ 0)]
  rw [heq]
  simpa only [hexp] using exists_sdhoOverdamped_process hω₀ hζ htemp

/-- **Critical (`κ = 1`) OU-driven mean-reverting `C¹`-path Gaussian process realization**:
constructs a genuine `C¹`-sample-path stationary centered Gaussian process with autocorrelation
`ouNoiseCriticalACF σ τ_e`, yielding exact Rice mean, finite-time variances, and long-time Fano
factor convergence (`sec:filtered_noise`). -/
theorem exists_ouNoiseCritical_process {σ τ_e : ℝ} (hσ : 0 < σ) (hτ : 0 < τ_e) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      IsStationaryCenteredGaussianProcess X P (ouNoiseCriticalACF σ τ_e) ∧
      (∀ ω, ContDiff ℝ 1 (X · ω)) ∧
      (∀ u : ℝ, ∀ T : ℝ, 0 < T →
        ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P =
          T * ((2 * Real.pi)⁻¹ * (1 / τ_e) * Real.exp (-u ^ 2 / σ ^ 2)) ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] =
          T * ((2 * Real.pi)⁻¹ * (1 / τ_e) * Real.exp (-u ^ 2 / σ ^ 2)) +
            2 * T * ∫ t in Set.Ioc 0 T,
              (1 - t / T) * integrandUpcrossing (ouNoiseCriticalACF σ τ_e) u t ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] =
          T * (Real.pi⁻¹ * (1 / τ_e) * Real.exp (-u ^ 2 / σ ^ 2)) +
            2 * T * ∫ t in Set.Ioc 0 T,
              (1 - t / T) * integrandCrossing (ouNoiseCriticalACF σ τ_e) u t) ∧
      (∀ u : ℝ,
        Tendsto (fun T : ℝ ↦
            Var[fun ω ↦
                (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] /
              ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P)
          atTop (𝓝 (fanoUpcrossing (ouNoiseCriticalACF σ τ_e) u)) ∧
        Tendsto (fun T : ℝ ↦
            Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] /
              ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ) ∂P)
          atTop (𝓝 (fanoCrossing (ouNoiseCriticalACF σ τ_e) u))) := by
  have heq : ouNoiseCriticalACF σ τ_e = sdhoCriticalACF (1 / τ_e) (σ ^ 2 / (2 * τ_e ^ 2)) :=
    funext (ouNoiseCriticalACF_eq_sdhoCriticalACF hτ)
  have hexp : ∀ u : ℝ,
      -u ^ 2 * (1 / τ_e) ^ 2 / (2 * (σ ^ 2 / (2 * τ_e ^ 2))) = -u ^ 2 / σ ^ 2 := fun u ↦ by
    rw [div_pow, one_pow]; field_simp [hσ.ne', hτ.ne']
  rw [heq]
  simpa only [hexp] using exists_sdhoCritical_process (by positivity : 0 < 1 / τ_e)
    (by positivity : 0 < σ ^ 2 / (2 * τ_e ^ 2))

end FilteredOUNoise

/-! ### 2. Rational Quadratic Correlation Function (§4.3) -/

section RationalQuadratic

/-- Rational quadratic autocorrelation function (`sec:rational_quadratic`, Eq. 610):
`r(t) = σ² (1 + t² / (2 α τ²))^(-α)`. -/
def rqACF (σ τ α t : ℝ) : ℝ :=
  σ ^ 2 * (1 + t ^ 2 / (2 * α * τ ^ 2)) ^ (-α)

/-- Unfolding characterization of `rqACF`. -/
theorem rqACF_def (σ τ α t : ℝ) :
    rqACF σ τ α t = σ ^ 2 * (1 + t ^ 2 / (2 * α * τ ^ 2)) ^ (-α) := by rfl

/-- Squared-exponential (Gaussian) autocorrelation function (`arxiv.tex:602, 612`):
`r(t) = σ² exp(-t² / (2 τ²))`, the `α → ∞` limit of `rqACF`. -/
def gaussianACF (σ τ t : ℝ) : ℝ :=
  σ ^ 2 * Real.exp (-t ^ 2 / (2 * τ ^ 2))

/-- Unfolding characterization of `gaussianACF`. -/
theorem gaussianACF_def (σ τ t : ℝ) :
    gaussianACF σ τ t = σ ^ 2 * Real.exp (-t ^ 2 / (2 * τ ^ 2)) := by rfl

private lemma rqBase_pos {τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) (t : ℝ) :
    0 < 1 + t ^ 2 / (2 * α * τ ^ 2) := by positivity

private lemma mul_rpow_self {t p : ℝ} (ht : 0 < t) : t * t ^ p = t ^ (1 + p) := by
  rw [Real.rpow_add ht, Real.rpow_one]

/-- Smoothness (`C^∞`) of the rational quadratic autocorrelation for `0 < τ` and `0 < α`. -/
theorem contDiff_rqACF {σ τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) :
    ContDiff ℝ ⊤ (rqACF σ τ α) := by
  have hbase : ContDiff ℝ ⊤ (fun t : ℝ ↦ 1 + t ^ 2 / (2 * α * τ ^ 2)) := by fun_prop
  have hrpow : ContDiff ℝ ⊤ (fun t : ℝ ↦ (1 + t ^ 2 / (2 * α * τ ^ 2)) ^ (-α)) :=
    hbase.rpow_const_of_ne (fun t ↦ (rqBase_pos hτ hα t).ne')
  rw [show rqACF σ τ α = fun t ↦ σ ^ 2 * (1 + t ^ 2 / (2 * α * τ ^ 2)) ^ (-α) from
    funext (rqACF_def σ τ α)]
  exact contDiff_const.mul hrpow

/-- Variance at lag `0` of the rational quadratic autocorrelation: `rqACF σ τ α 0 = σ²`. -/
theorem rqACF_zero (σ τ α : ℝ) : rqACF σ τ α 0 = σ ^ 2 := by
  simp [rqACF_def]

/-- First derivative of `rqACF σ τ α` for `0 < τ` and `0 < α`. -/
theorem deriv_rqACF {σ τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) (t : ℝ) :
    deriv (rqACF σ τ α) t =
      -(σ ^ 2 / τ ^ 2) * t * (1 + t ^ 2 / (2 * α * τ ^ 2)) ^ (-α - 1) := by
  have hq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2 / (2 * α * τ ^ 2)) (t / (α * τ ^ 2)) t := by
    have h1 := (((hasDerivAt_pow 2 t).div_const (2 * α * τ ^ 2)).const_add 1)
    convert h1 using 1; ring
  have hr : HasDerivAt (rqACF σ τ α)
      (-(σ ^ 2 / τ ^ 2) * t * (1 + t ^ 2 / (2 * α * τ ^ 2)) ^ (-α - 1)) t := by
    have h1 := (hq.rpow_const (p := -α) (Or.inl (rqBase_pos hτ hα t).ne')).const_mul (σ ^ 2)
    convert h1 using 1
    · ext x; simp [rqACF_def]
    · field_simp [hα.ne', hτ.ne']
  exact hr.deriv

/-- First derivative at lag `0` of `rqACF`: `deriv (rqACF σ τ α) 0 = 0`. -/
theorem deriv_rqACF_zero {σ τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) :
    deriv (rqACF σ τ α) 0 = 0 := by
  simp [deriv_rqACF hτ hα]

/-- Second derivative of `rqACF σ τ α` for `0 < τ` and `0 < α`. -/
theorem deriv2_rqACF {σ τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) (t : ℝ) :
    deriv^[2] (rqACF σ τ α) t =
      -(σ ^ 2 / τ ^ 2) * (1 - ((2 * α + 1) / (2 * α * τ ^ 2)) * t ^ 2) *
        (1 + t ^ 2 / (2 * α * τ ^ 2)) ^ (-α - 2) := by
  change deriv (deriv (rqACF σ τ α)) t = _
  rw [show deriv (rqACF σ τ α) = fun x ↦
      -(σ ^ 2 / τ ^ 2) * x * (1 + x ^ 2 / (2 * α * τ ^ 2)) ^ (-α - 1) from
    funext (deriv_rqACF hτ hα)]
  have hq_pos : 0 < 1 + t ^ 2 / (2 * α * τ ^ 2) := rqBase_pos hτ hα t
  have hq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2 / (2 * α * τ ^ 2)) (t / (α * τ ^ 2)) t := by
    have h1 := (((hasDerivAt_pow 2 t).div_const (2 * α * τ ^ 2)).const_add 1)
    convert h1 using 1; ring
  have hp : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2 / (2 * α * τ ^ 2)) ^ (-α - 1))
      ((-α - 1) * (1 + t ^ 2 / (2 * α * τ ^ 2)) ^ (-α - 2) * (t / (α * τ ^ 2))) t := by
    convert hq.rpow_const (p := -α - 1) (Or.inl hq_pos.ne') using 1
    rw [show (-α - 1 : ℝ) - 1 = -α - 2 by ring]; ring
  have hmul : HasDerivAt (fun x : ℝ ↦ x * (1 + x ^ 2 / (2 * α * τ ^ 2)) ^ (-α - 1))
      ((1 + t ^ 2 / (2 * α * τ ^ 2)) ^ (-α - 1) +
        t * ((-α - 1) * (1 + t ^ 2 / (2 * α * τ ^ 2)) ^ (-α - 2) * (t / (α * τ ^ 2)))) t := by
    convert (hasDerivAt_id t).mul hp using 1
    · rfl
    · simp only [one_mul, id_eq]
  have htot := hmul.const_mul (-(σ ^ 2 / τ ^ 2))
  have hpow_split : (1 + t ^ 2 / (2 * α * τ ^ 2)) ^ (-α - 1) =
      (1 + t ^ 2 / (2 * α * τ ^ 2)) * (1 + t ^ 2 / (2 * α * τ ^ 2)) ^ (-α - 2) := by
    rw [mul_rpow_self hq_pos, show 1 + (-α - 2) = -α - 1 by ring]
  have hrew : (fun x : ℝ ↦ -(σ ^ 2 / τ ^ 2) * x * (1 + x ^ 2 / (2 * α * τ ^ 2)) ^ (-α - 1)) =
      fun x : ℝ ↦ -(σ ^ 2 / τ ^ 2) * (x * (1 + x ^ 2 / (2 * α * τ ^ 2)) ^ (-α - 1)) :=
    funext fun x ↦ by ring
  rw [hrew, htot.deriv, hpow_split]
  field_simp [hα.ne', hτ.ne']
  ring

/-- Negative curvature at lag `0` of `rqACF`: `-deriv^[2] (rqACF σ τ α) 0 = σ² / τ²`. -/
theorem neg_deriv2_rqACF_zero {σ τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) :
    -deriv^[2] (rqACF σ τ α) 0 = σ ^ 2 / τ ^ 2 := by
  simp [deriv2_rqACF hτ hα]

/-- Strict maximum at `0` for `rqACF`: `|rqACF σ τ α t| < rqACF σ τ α 0` for all `t ≠ 0`. -/
theorem abs_rqACF_lt_zero {σ τ α : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hα : 0 < α) {t : ℝ}
    (ht : t ≠ 0) :
    |rqACF σ τ α t| < rqACF σ τ α 0 := by
  rw [rqACF_def, rqACF_zero, abs_of_pos (mul_pos (sq_pos_of_pos hσ)
    (Real.rpow_pos_of_pos (rqBase_pos hτ hα t) _))]
  have hgt : 1 < 1 + t ^ 2 / (2 * α * τ ^ 2) :=
    lt_add_of_pos_right 1 (div_pos (sq_pos_of_ne_zero ht) (by positivity))
  have hrp : (1 + t ^ 2 / (2 * α * τ ^ 2)) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hgt (neg_lt_zero.mpr hα)
  nlinarith [sq_pos_of_pos hσ]

private lemma rqBase_rpow_le {τ α p t : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hp : p < 0) (ht : 0 < t) :
    (1 + t ^ 2 / (2 * α * τ ^ 2)) ^ p ≤ (2 * α * τ ^ 2) ^ (-p) * t ^ (2 * p) := by
  have h1 : t ^ 2 / (2 * α * τ ^ 2) ≤ 1 + t ^ 2 / (2 * α * τ ^ 2) := by linarith
  have hpos : 0 < t ^ 2 / (2 * α * τ ^ 2) := by positivity
  calc (1 + t ^ 2 / (2 * α * τ ^ 2)) ^ p
      ≤ (t ^ 2 / (2 * α * τ ^ 2)) ^ p := Real.rpow_le_rpow_of_nonpos hpos h1 hp.le
    _ = (t ^ 2) ^ p / (2 * α * τ ^ 2) ^ p := Real.div_rpow (sq_nonneg t) (by positivity) p
    _ = (2 * α * τ ^ 2) ^ (-p) * t ^ (2 * p) := by
        rw [Real.rpow_neg (by positivity), div_eq_mul_inv, mul_comm,
          ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]; norm_num

private lemma rqACF_tail_bounds {σ τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) :
    ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ t > 0, |rqACF σ τ α t| ≤ C₀ * t ^ (-2 * α)) ∧
      (∀ t > 0, |deriv (rqACF σ τ α) t| ≤ C₁ * t ^ (-2 * α - 1)) ∧
      (∀ t ≥ 1, |deriv^[2] (rqACF σ τ α) t| ≤ C₂ * t ^ (-2 * α - 2)) := by
  let k : ℝ := 2 * α * τ ^ 2
  have hk : 0 < k := by positivity
  let C₀ : ℝ := σ ^ 2 * k ^ α
  let C₁ : ℝ := (σ ^ 2 / τ ^ 2) * k ^ (α + 1)
  let C₂ : ℝ := (σ ^ 2 / τ ^ 2) * (1 + (2 * α + 1) / k) * k ^ (α + 2)
  refine ⟨C₀, C₁, C₂, by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro t ht
    rw [rqACF_def, abs_of_nonneg (mul_nonneg (sq_nonneg σ)
      (Real.rpow_nonneg (rqBase_pos hτ hα t).le _))]
    have hbd := rqBase_rpow_le hτ hα (neg_lt_zero.mpr hα) ht
    rw [neg_neg, show 2 * (-α) = -2 * α by ring] at hbd
    calc σ ^ 2 * (1 + t ^ 2 / (2 * α * τ ^ 2)) ^ (-α)
        ≤ σ ^ 2 * (k ^ α * t ^ (-2 * α)) := mul_le_mul_of_nonneg_left hbd (sq_nonneg σ)
      _ = C₀ * t ^ (-2 * α) := by dsimp only [C₀]; ring
  · intro t ht
    rw [deriv_rqACF hτ hα t, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity),
      abs_of_pos ht, abs_of_pos (Real.rpow_pos_of_pos (rqBase_pos hτ hα t) _)]
    have hbd := rqBase_rpow_le hτ hα (by linarith : -α - 1 < 0) ht
    rw [show -(-α - 1) = α + 1 by ring, show 2 * (-α - 1) = -2 * α - 2 by ring] at hbd
    have hpow : t * t ^ (-2 * α - 2) = t ^ (-2 * α - 1) := by
      rw [mul_rpow_self ht, show 1 + (-2 * α - 2) = -2 * α - 1 by ring]
    calc σ ^ 2 / τ ^ 2 * t * (1 + t ^ 2 / (2 * α * τ ^ 2)) ^ (-α - 1)
        ≤ σ ^ 2 / τ ^ 2 * t * (k ^ (α + 1) * t ^ (-2 * α - 2)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = C₁ * (t * t ^ (-2 * α - 2)) := by dsimp only [C₁]; ring
      _ = C₁ * t ^ (-2 * α - 1) := by rw [hpow]
  · intro t ht1
    have ht : 0 < t := by linarith
    rw [deriv2_rqACF hτ hα t, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity),
      abs_of_pos (Real.rpow_pos_of_pos (rqBase_pos hτ hα t) _)]
    have hpoly : |1 - ((2 * α + 1) / k) * t ^ 2| ≤ (1 + (2 * α + 1) / k) * t ^ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one, abs_of_nonneg (by positivity)]
      have ht2 : 1 ≤ t ^ 2 := by nlinarith
      nlinarith
    have hbd := rqBase_rpow_le hτ hα (by linarith : -α - 2 < 0) ht
    rw [show -(-α - 2) = α + 2 by ring, show 2 * (-α - 2) = -2 * α - 4 by ring] at hbd
    have hpow : t ^ 2 * t ^ (-2 * α - 4) = t ^ (-2 * α - 2) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; norm_num; ring_nf
    calc σ ^ 2 / τ ^ 2 * |1 - (2 * α + 1) / k * t ^ 2| * (1 + t ^ 2 / k) ^ (-α - 2)
        ≤ σ ^ 2 / τ ^ 2 * ((1 + (2 * α + 1) / k) * t ^ 2) * (k ^ (α + 2) * t ^ (-2 * α - 4)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity)) hbd
            (Real.rpow_nonneg (rqBase_pos hτ hα t).le _) (by positivity)
      _ = C₂ * (t ^ 2 * t ^ (-2 * α - 4)) := by dsimp only [C₂]; ring
      _ = C₂ * t ^ (-2 * α - 2) := by rw [hpow]

/-- Decay `rqACF σ τ α t → 0` as `t → ∞` for all `0 < τ` and `0 < α`. -/
theorem tendsto_rqACF_atTop {σ τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) :
    Tendsto (rqACF σ τ α) atTop (𝓝 0) := by
  obtain ⟨C₀, _, _, _, _, _, h0, _, _⟩ := rqACF_tail_bounds (σ := σ) hτ hα
  have hlim : Tendsto (fun t : ℝ ↦ C₀ * t ^ (-2 * α)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * α)).const_mul C₀
    simpa only [mul_zero, ← neg_mul] using h1
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs]; exact h0 t ht

/-- Decay `deriv (rqACF σ τ α) t → 0` as `t → ∞` for all `0 < τ` and `0 < α`. -/
theorem tendsto_deriv_rqACF_atTop {σ τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) :
    Tendsto (deriv (rqACF σ τ α)) atTop (𝓝 0) := by
  obtain ⟨_, C₁, _, _, _, _, _, h1, _⟩ := rqACF_tail_bounds (σ := σ) hτ hα
  have hlim : Tendsto (fun t : ℝ ↦ C₁ * t ^ (-2 * α - 1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * α + 1)).const_mul C₁
    rw [mul_zero] at h
    exact h.congr fun t ↦ by rw [show -(2 * α + 1) = -2 * α - 1 by ring]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs]; exact h1 t ht

/-- Decay `deriv^[2] (rqACF σ τ α) t → 0` as `t → ∞` for all `0 < τ` and `0 < α`. -/
theorem tendsto_deriv2_rqACF_atTop {σ τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) :
    Tendsto (deriv^[2] (rqACF σ τ α)) atTop (𝓝 0) := by
  obtain ⟨_, _, C₂, _, _, _, _, _, h2⟩ := rqACF_tail_bounds (σ := σ) hτ hα
  have hlim : Tendsto (fun t : ℝ ↦ C₂ * t ^ (-2 * α - 2)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * α + 2)).const_mul C₂
    rw [mul_zero] at h
    exact h.congr fun t ↦ by rw [show -(2 * α + 2) = -2 * α - 2 by ring]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
  rw [Real.norm_eq_abs]; exact h2 t ht

/-- **Gamma–Gaussian scale mixture representation (`arxiv.tex:608-610`)**:
for every `0 < τ` and `0 < α`, `rqACF σ τ α` is a Gamma-weighted continuous mixture of
squared-exponential kernels. -/
theorem rqACF_eq_gamma_mixture {σ τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) (t : ℝ) :
    rqACF σ τ α t =
      (σ ^ 2 / Real.Gamma α) *
        ∫ s in Set.Ioi (0 : ℝ),
          s ^ (α - 1) * Real.exp (-s) * Real.exp (-s * t ^ 2 / (2 * α * τ ^ 2)) := by
  let q : ℝ := 1 + t ^ 2 / (2 * α * τ ^ 2)
  have hq : 0 < q := rqBase_pos hτ hα t
  have hrew : (fun s : ℝ ↦ s ^ (α - 1) * Real.exp (-s) * Real.exp (-s * t ^ 2 / (2 * α * τ ^ 2))) =
      fun s : ℝ ↦ s ^ (α - 1) * Real.exp (-(q * s)) := by
    ext s
    rw [mul_assoc, ← Real.exp_add]
    congr 2; dsimp only [q]; ring
  rw [hrew, ProbabilityTheory.integral_Ioi_rpow_mul_exp_neg_mul hα hq, rqACF_def]
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  dsimp only [q]
  field_simp [hG]

/-- **Joint position–velocity covariance kernel validity for `rqACF`** for all `0 < τ` and `0 < α`,
proved directly from the Gamma–Gaussian mixture representation and
`isCovarianceKernel_jointJetKernel_of_sqExp`. -/
theorem isCovarianceKernel_jointJetKernel_rqACF {σ τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) :
    IsCovarianceKernel (jointJetKernel (rqACF σ τ α)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let c : ℝ := 1 / (2 * α * τ ^ 2)
  have hc : 0 < c := by positivity
  let w : ℝ → ℝ := fun s ↦ if 0 < s then (σ ^ 2 / Real.Gamma α) * s ^ (α - 1) * Real.exp (-s) else 0
  let a : ℝ → ℝ := fun s ↦ if 0 < s then s * c else 1
  let k : ℝ → ℝ → ℝ := fun s t ↦ Real.exp (-a s * t ^ 2)
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have ha_pos : ∀ s : ℝ, 0 < a s := fun s ↦ by
    dsimp only [a]; split_ifs with hs <;> positivity
  have hderiv_sq : ∀ {b : ℝ} (t : ℝ),
      deriv (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) t = -2 * b * t * Real.exp (-b * t ^ 2) :=
    fun {b} t ↦ by
      have h1 := (((hasDerivAt_pow 2 t).const_mul (-b)).exp)
      convert h1.deriv using 1; ring
  have hderiv2_sq : ∀ {b : ℝ} (t : ℝ),
      deriv^[2] (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) t =
        (-2 * b + 4 * b ^ 2 * t ^ 2) * Real.exp (-b * t ^ 2) := fun {b} t ↦ by
    change deriv (deriv (fun x : ℝ ↦ Real.exp (-b * x ^ 2))) t = _
    rw [show deriv (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) =
        fun x ↦ -2 * b * x * Real.exp (-b * x ^ 2) from funext hderiv_sq]
    have h1 : HasDerivAt (fun x : ℝ ↦ -2 * b * x) (-2 * b) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * b)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-b * x ^ 2))
        (-2 * b * t * Real.exp (-b * t ^ 2)) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (-b)).exp using 1; ring
    convert (h1.mul h2).deriv using 1; ring
  have hint_order : ∀ (m : ℕ) (t : ℝ),
      Integrable (fun s : ℝ ↦
        (if 0 < s then (σ ^ 2 / Real.Gamma α) * s ^ (α - 1) * Real.exp (-s) else 0) *
          (s ^ m * Real.exp (-a s * t ^ 2))) μ := fun m t ↦ by
    let q : ℝ := 1 + t ^ 2 / (2 * α * τ ^ 2)
    have hq : 0 < q := rqBase_pos hτ hα t
    have hbase := (ProbabilityTheory.integrableOn_Ioi_rpow_mul_exp_neg_mul
      (α := α + (m : ℝ)) (c := q) (by positivity) hq).const_mul (σ ^ 2 / Real.Gamma α)
    refine hbase.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_)
    simp only [hs, ↓reduceIte, a]
    have hpow : s ^ (α + (m : ℝ) - 1) = s ^ (α - 1) * s ^ m := by
      rw [← Real.rpow_natCast s m, ← Real.rpow_add hs]; ring_nf
    have hexp : Real.exp (-(q * s)) = Real.exp (-s) * Real.exp (-(s * c) * t ^ 2) := by
      rw [← Real.exp_add]; congr 1; dsimp only [q, c]; ring
    rw [hpow, hexp]; ring
  have hint_0 : ∀ t : ℝ, Integrable (fun s ↦ w s * k s t) μ := fun t ↦ by
    simpa [w, k] using hint_order 0 t
  have hint_1 : ∀ t : ℝ, Integrable (fun s ↦ w s * deriv (k s) t) μ := fun t ↦ by
    have h1 := (hint_order 1 t).const_mul (-2 * c * t)
    refine h1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_)
    dsimp only [w, k]; rw [hderiv_sq t]; simp only [hs, ↓reduceIte, a]; ring
  have hint_2 : ∀ t : ℝ, Integrable (fun s ↦ w s * deriv^[2] (k s) t) μ := fun t ↦ by
    have h1 := ((hint_order 1 t).const_mul (-2 * c)).add
      ((hint_order 2 t).const_mul (4 * c ^ 2 * t ^ 2))
    refine h1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_)
    dsimp only [w, k, Pi.add_apply]; rw [hderiv2_sq t]; simp only [hs, ↓reduceIte, a]; ring
  refine isCovarianceKernel_jointJetKernel_of_mixture (μ := μ) (w := w) (k := k)
    (fun s ↦ by
      dsimp only [w]; split_ifs with hs
      · exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hs.le _)) (Real.exp_pos _).le
      · exact le_rfl)
    (fun s ↦ isCovarianceKernel_jointJetKernel_of_sqExp (ha_pos s))
    (fun ⟨s, bp⟩ ⟨t, bq⟩ ↦ ?_)
    (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
  · cases bp <;> cases bq
    · simpa [jointJetKernel_false_false] using hint_0 (t - s)
    · simpa [jointJetKernel_false_true] using hint_1 (t - s)
    · simpa [jointJetKernel_true_false, mul_neg] using (hint_1 (t - s)).neg
    · simpa [jointJetKernel_true_true, mul_neg] using (hint_2 (t - s)).neg
  · rw [rqACF_eq_gamma_mixture hτ hα t, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    dsimp only [w, k]; simp only [hs, ↓reduceIte, a, c]
    rw [show -(s * (1 / (2 * α * τ ^ 2))) * t ^ 2 = -s * t ^ 2 / (2 * α * τ ^ 2) by ring]; ring
  · let q : ℝ := 1 + t ^ 2 / (2 * α * τ ^ 2)
    have hq : 0 < q := rqBase_pos hτ hα t
    have hcongr : ∫ s, w s * deriv (k s) t ∂μ =
        ((σ ^ 2 / Real.Gamma α) * (-2 * c * t)) *
          ∫ s in Set.Ioi (0 : ℝ), s ^ (α + 1 - 1) * Real.exp (-(q * s)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      dsimp only [w, k]; rw [hderiv_sq t]; simp only [hs, ↓reduceIte, a]
      have hpow : s ^ (α + 1 - 1) = s ^ (α - 1) * s := by
        rw [mul_comm (s ^ (α - 1)) s, mul_rpow_self hs]; ring_nf
      have hexp : Real.exp (-(q * s)) = Real.exp (-s) * Real.exp (-(s * c) * t ^ 2) := by
        rw [← Real.exp_add]; congr 1; dsimp only [q, c]; ring
      rw [hpow, hexp]; ring
    rw [hcongr, ProbabilityTheory.integral_Ioi_rpow_mul_exp_neg_mul (α := α + 1) (by linarith) hq,
      Real.Gamma_add_one hα.ne', deriv_rqACF hτ hα t,
      show -(α + 1) = -α - 1 by ring]
    dsimp only [c, q]
    field_simp [hG.ne', hα.ne', hτ.ne']
  · let q : ℝ := 1 + t ^ 2 / (2 * α * τ ^ 2)
    have hq : 0 < q := rqBase_pos hτ hα t
    have hI1 : IntegrableOn (fun s : ℝ ↦ s ^ (α + 1 - 1) * Real.exp (-(q * s)))
        (Set.Ioi 0) volume :=
      ProbabilityTheory.integrableOn_Ioi_rpow_mul_exp_neg_mul (by linarith) hq
    have hI2 : IntegrableOn (fun s : ℝ ↦ s ^ (α + 2 - 1) * Real.exp (-(q * s)))
        (Set.Ioi 0) volume :=
      ProbabilityTheory.integrableOn_Ioi_rpow_mul_exp_neg_mul (by linarith) hq
    have hcongr : ∫ s, w s * deriv^[2] (k s) t ∂μ =
        ((σ ^ 2 / Real.Gamma α) * (-2 * c)) *
            (∫ s in Set.Ioi (0 : ℝ), s ^ (α + 1 - 1) * Real.exp (-(q * s))) +
          ((σ ^ 2 / Real.Gamma α) * (4 * c ^ 2 * t ^ 2)) *
            (∫ s in Set.Ioi (0 : ℝ), s ^ (α + 2 - 1) * Real.exp (-(q * s))) := by
      have h1 : ((σ ^ 2 / Real.Gamma α) * (-2 * c)) *
          (∫ s in Set.Ioi (0 : ℝ), s ^ (α + 1 - 1) * Real.exp (-(q * s))) =
          ∫ s in Set.Ioi (0 : ℝ), ((σ ^ 2 / Real.Gamma α) * (-2 * c)) *
            (s ^ (α + 1 - 1) * Real.exp (-(q * s))) := (integral_const_mul _ _).symm
      have h2 : ((σ ^ 2 / Real.Gamma α) * (4 * c ^ 2 * t ^ 2)) *
          (∫ s in Set.Ioi (0 : ℝ), s ^ (α + 2 - 1) * Real.exp (-(q * s))) =
          ∫ s in Set.Ioi (0 : ℝ), ((σ ^ 2 / Real.Gamma α) * (4 * c ^ 2 * t ^ 2)) *
            (s ^ (α + 2 - 1) * Real.exp (-(q * s))) := (integral_const_mul _ _).symm
      rw [h1, h2, ← integral_add (hI1.const_mul _) (hI2.const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      dsimp only [w, k]; rw [hderiv2_sq t]; simp only [hs, ↓reduceIte, a]
      have hpow1 : s ^ (α + 1 - 1) = s ^ (α - 1) * s := by
        rw [mul_comm (s ^ (α - 1)) s, mul_rpow_self hs]; ring_nf
      have hpow2 : s ^ (α + 2 - 1) = s ^ (α - 1) * s ^ 2 := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs]; norm_num; ring_nf
      have hexp : Real.exp (-(q * s)) = Real.exp (-s) * Real.exp (-(s * c) * t ^ 2) := by
        rw [← Real.exp_add]; congr 1; dsimp only [q, c]; ring
      rw [hpow1, hpow2, hexp]; ring
    rw [hcongr,
      ProbabilityTheory.integral_Ioi_rpow_mul_exp_neg_mul (α := α + 1) (by linarith) hq,
      ProbabilityTheory.integral_Ioi_rpow_mul_exp_neg_mul (α := α + 2) (by linarith) hq,
      show α + 2 = (α + 1) + 1 by ring, Real.Gamma_add_one (by linarith : α + 1 ≠ 0),
      Real.Gamma_add_one hα.ne', deriv2_rqACF hτ hα t]
    have hpow_q : q ^ (-(α + 1)) = q * q ^ (-α - 2) := by
      rw [mul_rpow_self hq, show 1 + (-α - 2) = -(α + 1) by ring]
    rw [hpow_q, show -(α + 1 + 1) = -α - 2 by ring]
    dsimp only [c, q]
    field_simp [hG.ne', hα.ne', hτ.ne']
    ring

/-- Stationary covariance kernel validity `IsCovarianceKernel (statKernel (rqACF σ τ α))` for all
`0 < τ` and `0 < α`. -/
theorem isCovarianceKernel_statKernel_rqACF {σ τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) :
    IsCovarianceKernel (statKernel (rqACF σ τ α)) := by
  rw [show statKernel (rqACF σ τ α) =
      fun s₁ s₂ ↦ jointJetKernel (rqACF σ τ α) (s₁, false) (s₂, false) from by
    ext s₁ s₂; simp [statKernel_apply, jointJetKernel_false_false]]
  exact (isCovarianceKernel_jointJetKernel_rqACF (σ := σ) hτ hα).comp (·, false)

/-- Geman local integrability `IsGemanIntegrable (rqACF σ τ α) 1` for all `0 < τ` and `0 < α`. -/
theorem isGemanIntegrable_rqACF {σ τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) :
    IsGemanIntegrable (rqACF σ τ α) 1 :=
  isGemanIntegrable_of_contDiff_three ((contDiff_rqACF hτ hα).of_le (by simp)) one_pos

/-- **Rational quadratic `C¹`-path Gaussian process realization (all `0 < α`)**: constructs a
genuine `C¹`-sample-path stationary centered Gaussian process with autocorrelation `rqACF σ τ α`,
yielding exact Rice mean and finite-time upcrossing and total-crossing variances
(`thrm:main_theorem_upcrossing`, `thrm:main_theorem_crossing`, `sec:rational_quadratic`). -/
theorem exists_rq_process {σ τ α : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hα : 0 < α) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      IsStationaryCenteredGaussianProcess X P (rqACF σ τ α) ∧
      (∀ ω, ContDiff ℝ 1 (X · ω)) ∧
      (∀ u : ℝ, ∀ T : ℝ, 0 < T →
        ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P =
          T * ((2 * Real.pi)⁻¹ * (1 / τ) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] =
          T * ((2 * Real.pi)⁻¹ * (1 / τ) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) +
            2 * T * ∫ t in Set.Ioc 0 T, (1 - t / T) * integrandUpcrossing (rqACF σ τ α) u t ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] =
          T * (Real.pi⁻¹ * (1 / τ) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) +
            2 * T * ∫ t in Set.Ioc 0 T, (1 - t / T) * integrandCrossing (rqACF σ τ α) u t) := by
  have hcd3 : ContDiff ℝ 3 (rqACF σ τ α) := (contDiff_rqACF hτ hα).of_le (by simp)
  have hcd2 : ContDiff ℝ 2 (rqACF σ τ α) := hcd3.of_le (by norm_num)
  obtain ⟨Ω, _, P, X, hP, hX, hpath_cd⟩ := exists_smooth_stationaryCenteredGaussianProcess
    (isCovarianceKernel_jointJetKernel_rqACF hτ hα) hcd2
    (localLipschitz_deriv2_of_contDiff_three hcd3)
  have hr_pos : 0 < rqACF σ τ α 0 := by rw [rqACF_zero]; positivity
  have hnt : Nontrivial Ω := by
    by_contra hns; rw [not_nontrivial_iff_subsingleton] at hns
    obtain ⟨ω₁⟩ := nonempty_of_isProbabilityMeasure P
    have hconst : ∀ ω, X 0 ω = X 0 ω₁ := fun ω ↦ congrArg (X 0) (Subsingleton.elim ω ω₁)
    have hx0 : X 0 ω₁ = 0 := by
      have hi := hX.integral_eq_zero 0; simp_rw [hconst] at hi; simpa using hi
    have hzero : rqACF σ τ α 0 = 0 := by
      have hc := hX.cov_sub 0 0; simp only [sub_self] at hc; rw [← hc]
      exact integral_eq_zero_of_ae (.of_forall fun ω ↦ by simp [hconst ω, hx0])
    linarith
  have hsqrt : √((-deriv^[2] (rqACF σ τ α) 0) / rqACF σ τ α 0) = 1 / τ := by
    rw [neg_deriv2_rqACF_zero hτ hα, rqACF_zero, div_div, mul_comm (τ ^ 2), ← div_div,
      div_self (sq_pos_of_pos hσ).ne', Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_sq hτ.le]
  have hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) Set.univ := fun ω ↦ (hpath_cd ω).contDiffOn
  refine ⟨Ω, inferInstance, hnt, P, X, hP, hX, hpath_cd, fun u T hT ↦ ?_⟩
  have hmean := expected_ncard_upcrossing_Ioc_eq hX hcd2 hr_pos
    (fun s hs ↦ abs_rqACF_lt_zero hσ hτ hα hs) isOpen_univ (Set.subset_univ _) hpath hT.le u
  have hvar_up := variance_ncard_upcrossing_Ioc_eq_exact hX hcd2 hr_pos
    (fun s hs ↦ abs_rqACF_lt_zero hσ hτ hα hs) (tendsto_rqACF_atTop hτ hα)
    isOpen_univ (Set.subset_univ _) hpath one_pos (isGemanIntegrable_rqACF hτ hα) hT u
  have hvar_cr := variance_ncard_levelSet_Ioc_eq_exact hX hcd2 hr_pos
    (fun s hs ↦ abs_rqACF_lt_zero hσ hτ hα hs) (tendsto_rqACF_atTop hτ hα)
    isOpen_univ (Set.subset_univ _) hpath one_pos (isGemanIntegrable_rqACF hτ hα) hT u
  rw [hsqrt, rqACF_zero] at hmean hvar_up hvar_cr
  exact ⟨hmean, hvar_up, hvar_cr⟩

private lemma integrableOn_Ioi_zero_of_cont_tail {f : ℝ → ℝ} (hf : Continuous f) {C p : ℝ}
    (hp : p < -1) (hbd : ∀ t ≥ 1, |f t| ≤ C * t ^ p) :
    IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
  have hIoc : IntegrableOn f (Set.Ioc (0 : ℝ) 1) volume :=
    hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hIoi1 : IntegrableOn f (Set.Ioi (1 : ℝ)) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt hp one_pos).const_mul C).mono'
      hf.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_)
    rw [Real.norm_eq_abs]; exact hbd t ht.le
  rw [show Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) from
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  exact hIoc.union hIoi1

/-- **Exact Piterbarg integrability threshold for `rqACF`**:
`IsPiterbargIntegrable (rqACF σ τ α) ↔ 1 < α` for `0 < σ`, `0 < τ`, `0 < α`. -/
theorem isPiterbargIntegrable_rqACF_iff {σ τ α : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hα : 0 < α) :
    IsPiterbargIntegrable (rqACF σ τ α) ↔ 1 < α := by
  rw [isPiterbargIntegrable_iff]
  have hcd2 : ContDiff ℝ 2 (rqACF σ τ α) := (contDiff_rqACF hτ hα).of_le (by simp)
  have hcont_r : Continuous (rqACF σ τ α) := hcd2.continuous
  have hcont_dr : Continuous (deriv (rqACF σ τ α)) := hcd2.continuous_deriv (by norm_num)
  have hcont_d2r : Continuous (deriv^[2] (rqACF σ τ α)) := by
    simpa [iteratedDeriv_eq_iterate] using hcd2.continuous_iteratedDeriv' 2
  constructor
  · intro hpit
    let m : ℝ := 1 + 1 / (2 * α * τ ^ 2)
    have hm : 0 < m := by positivity
    let c₀ : ℝ := σ ^ 2 * m ^ (-α)
    have hc₀ : 0 < c₀ := mul_pos (sq_pos_of_pos hσ) (Real.rpow_pos_of_pos hm _)
    have hlow : ∀ t ∈ Set.Ioi (1 : ℝ),
        c₀ * t ^ (1 - 2 * α) ≤ t * (|rqACF σ τ α t| + |deriv (rqACF σ τ α) t| +
          |deriv^[2] (rqACF σ τ α) t|) := fun t (ht : 1 < t) ↦ by
      have ht_pos : 0 < t := by linarith
      have ht2 : 1 ≤ t ^ 2 := by nlinarith
      have hq_le : 1 + t ^ 2 / (2 * α * τ ^ 2) ≤ m * t ^ 2 := by
        dsimp only [m]; rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]; linarith
      have hr_ge : c₀ * t ^ (-2 * α) ≤ rqACF σ τ α t := by
        rw [rqACF_def]
        have hpow : (m * t ^ 2) ^ (-α) ≤ (1 + t ^ 2 / (2 * α * τ ^ 2)) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (rqBase_pos hτ hα t) hq_le (neg_nonpos.mpr hα.le)
        calc c₀ * t ^ (-2 * α) = σ ^ 2 * (m ^ (-α) * (t ^ 2) ^ (-α)) := by
              dsimp only [c₀]
              rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]; norm_num; ring
          _ = σ ^ 2 * (m * t ^ 2) ^ (-α) := by rw [← Real.mul_rpow hm.le (sq_nonneg t)]
          _ ≤ σ ^ 2 * (1 + t ^ 2 / (2 * α * τ ^ 2)) ^ (-α) :=
              mul_le_mul_of_nonneg_left hpow (sq_nonneg σ)
      have hpow1 : t * t ^ (-2 * α) = t ^ (1 - 2 * α) := by
        rw [mul_rpow_self ht_pos, show 1 + -2 * α = 1 - 2 * α by ring]
      calc c₀ * t ^ (1 - 2 * α) = t * (c₀ * t ^ (-2 * α)) := by rw [← hpow1]; ring
        _ ≤ t * |rqACF σ τ α t| := mul_le_mul_of_nonneg_left (hr_ge.trans (le_abs_self _)) ht_pos.le
        _ ≤ t * (|rqACF σ τ α t| + |deriv (rqACF σ τ α) t| + |deriv^[2] (rqACF σ τ α) t|) :=
            mul_le_mul_of_nonneg_left
              (by linarith [abs_nonneg (deriv (rqACF σ τ α) t),
                abs_nonneg (deriv^[2] (rqACF σ τ α) t)]) ht_pos.le
    have hpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (1 - 2 * α)) (Set.Ioi (1 : ℝ)) volume := by
      have hdom := (hpit.mono_set (Set.Ioi_subset_Ioi zero_le_one)).const_mul c₀⁻¹
      refine hdom.mono' ((continuousOn_id.rpow_const fun t (ht : t ∈ Set.Ioi (1 : ℝ)) ↦
        Or.inl (by linarith [Set.mem_Ioi.mp ht] : t ≠ 0)).aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      have h1 := mul_le_mul_of_nonneg_left (hlow t ht) (inv_nonneg.mpr hc₀.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul] at h1
    have hlt := (integrableOn_Ioi_rpow_iff one_pos).mp hpow_int
    linarith
  · intro hα1
    obtain ⟨C₀, C₁, C₂, hC₀, hC₁, hC₂, h0, h1, h2⟩ := rqACF_tail_bounds (σ := σ) hτ hα
    have hcont : Continuous (fun t : ℝ ↦
        t * (|rqACF σ τ α t| + |deriv (rqACF σ τ α) t| + |deriv^[2] (rqACF σ τ α) t|)) :=
      continuous_id.mul ((hcont_r.abs.add hcont_dr.abs).add hcont_d2r.abs)
    refine integrableOn_Ioi_zero_of_cont_tail hcont (C := C₀ + C₁ + C₂) (p := 1 - 2 * α)
      (by linarith) fun t ht1 ↦ ?_
    have ht : 0 < t := by linarith
    rw [abs_of_nonneg (mul_nonneg ht.le (by positivity))]
    have hle1 : t ^ (-2 * α - 1) ≤ t ^ (-2 * α) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have hle2 : t ^ (-2 * α - 2) ≤ t ^ (-2 * α) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have hsum : |rqACF σ τ α t| + |deriv (rqACF σ τ α) t| + |deriv^[2] (rqACF σ τ α) t| ≤
        (C₀ + C₁ + C₂) * t ^ (-2 * α) := by
      have b0 := h0 t ht
      have b1 := (h1 t ht).trans (mul_le_mul_of_nonneg_left hle1 hC₁)
      have b2 := (h2 t ht1).trans (mul_le_mul_of_nonneg_left hle2 hC₂)
      linarith
    have hpow : t * t ^ (-2 * α) = t ^ (1 - 2 * α) := by
      rw [mul_rpow_self ht, show 1 + -2 * α = 1 - 2 * α by ring]
    calc t * (|rqACF σ τ α t| + |deriv (rqACF σ τ α) t| + |deriv^[2] (rqACF σ τ α) t|)
        ≤ t * ((C₀ + C₁ + C₂) * t ^ (-2 * α)) := mul_le_mul_of_nonneg_left hsum ht.le
      _ = (C₀ + C₁ + C₂) * t ^ (1 - 2 * α) := by rw [← hpow]; ring

/-- At `α = 3 / 4` (Fig. 6 of `arXiv:2605.25278`), `rqACF` violates Piterbarg's sufficient moment
condition. -/
theorem not_isPiterbargIntegrable_rqACF_three_quarters {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    ¬ IsPiterbargIntegrable (rqACF σ τ (3 / 4)) := by
  rw [isPiterbargIntegrable_rqACF_iff hσ hτ (by norm_num)]
  norm_num

/-- **Pure `L¹(0, ∞)` component integrability for `rqACF` whenever `1 / 2 < α`** (covering the
Fig. 6 regime `α = 3 / 4` where Piterbarg's moment diverges). -/
theorem integrableOn_components_rqACF_of_half_lt {σ τ α : ℝ} (hτ : 0 < τ) (hα : 1 / 2 < α) :
    IntegrableOn (rqACF σ τ α) (Set.Ioi (0 : ℝ)) volume ∧
      IntegrableOn (deriv (rqACF σ τ α)) (Set.Ioi (0 : ℝ)) volume ∧
      IntegrableOn (deriv^[2] (rqACF σ τ α)) (Set.Ioi (0 : ℝ)) volume := by
  have hα_pos : 0 < α := by linarith
  have hcd2 : ContDiff ℝ 2 (rqACF σ τ α) := (contDiff_rqACF hτ hα_pos).of_le (by simp)
  obtain ⟨C₀, C₁, C₂, _, _, _, h0, h1, h2⟩ := rqACF_tail_bounds (σ := σ) hτ hα_pos
  refine ⟨integrableOn_Ioi_zero_of_cont_tail hcd2.continuous (C := C₀) (p := -2 * α) (by linarith)
      fun t ht1 ↦ h0 t (by linarith),
    integrableOn_Ioi_zero_of_cont_tail (hcd2.continuous_deriv (by norm_num)) (C := C₁)
      (p := -2 * α - 1) (by linarith) fun t ht1 ↦ h1 t (by linarith),
    integrableOn_Ioi_zero_of_cont_tail
      (by simpa [iteratedDeriv_eq_iterate] using hcd2.continuous_iteratedDeriv' 2) (C := C₂)
      (p := -2 * α - 2) (by linarith) h2⟩

/-- **Rational quadratic `C¹`-path Gaussian process realization and long-time Fano factor
convergence for all `1 / 2 < α`**: constructs a genuine `C¹`-path stationary centered Gaussian
process with covariance `rqACF σ τ α` and establishes convergence of the finite-time Fano factors
to `fanoUpcrossing` and `fanoCrossing` via pure-DCT `L¹` integrability (even in the regime
`1 / 2 < α ≤ 1` where Piterbarg's moment diverges). -/
theorem exists_rq_process_fano_of_half_lt {σ τ α : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hα : 1 / 2 < α) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      IsStationaryCenteredGaussianProcess X P (rqACF σ τ α) ∧
      (∀ ω, ContDiff ℝ 1 (X · ω)) ∧
      (∀ u : ℝ, ∀ T : ℝ, 0 < T →
        ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P =
          T * ((2 * Real.pi)⁻¹ * (1 / τ) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] =
          T * ((2 * Real.pi)⁻¹ * (1 / τ) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) +
            2 * T * ∫ t in Set.Ioc 0 T, (1 - t / T) * integrandUpcrossing (rqACF σ τ α) u t ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] =
          T * (Real.pi⁻¹ * (1 / τ) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) +
            2 * T * ∫ t in Set.Ioc 0 T, (1 - t / T) * integrandCrossing (rqACF σ τ α) u t) ∧
      (∀ u : ℝ,
        Tendsto (fun T : ℝ ↦
            Var[fun ω ↦
                (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] /
              ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P)
          atTop (𝓝 (fanoUpcrossing (rqACF σ τ α) u)) ∧
        Tendsto (fun T : ℝ ↦
            Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] /
              ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ) ∂P)
          atTop (𝓝 (fanoCrossing (rqACF σ τ α) u))) := by
  have hα_pos : 0 < α := by linarith
  obtain ⟨Ω, _, hnt, P, X, hP, hX, hpath_cd, hfin⟩ := exists_rq_process hσ hτ hα_pos
  obtain ⟨hr_L1, hdr_L1, hd2r_L1⟩ := integrableOn_components_rqACF_of_half_lt (σ := σ) hτ hα
  have hcd2 : ContDiff ℝ 2 (rqACF σ τ α) := (contDiff_rqACF hτ hα_pos).of_le (by simp)
  have hr_pos : 0 < rqACF σ τ α 0 := by rw [rqACF_zero]; positivity
  have hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) Set.univ := fun ω ↦ (hpath_cd ω).contDiffOn
  refine ⟨Ω, inferInstance, hnt, P, X, hP, hX, hpath_cd, hfin, fun u ↦ ⟨?_, ?_⟩⟩
  · exact tendsto_variance_div_expected_upcrossing_of_L1 hX hcd2 hr_pos
      (fun s hs ↦ abs_rqACF_lt_zero hσ hτ hα_pos hs) (tendsto_rqACF_atTop hτ hα_pos)
      (tendsto_deriv_rqACF_atTop hτ hα_pos) (tendsto_deriv2_rqACF_atTop hτ hα_pos)
      hr_L1 hdr_L1 hd2r_L1 isOpen_univ (Set.subset_univ _) hpath one_pos
      (isGemanIntegrable_rqACF hτ hα_pos) u
  · exact tendsto_variance_div_expected_levelSet_of_L1 hX hcd2 hr_pos
      (fun s hs ↦ abs_rqACF_lt_zero hσ hτ hα_pos hs) (tendsto_rqACF_atTop hτ hα_pos)
      (tendsto_deriv_rqACF_atTop hτ hα_pos) (tendsto_deriv2_rqACF_atTop hτ hα_pos)
      hr_L1 hdr_L1 hd2r_L1 isOpen_univ (Set.subset_univ _) hpath one_pos
      (isGemanIntegrable_rqACF hτ hα_pos) u

/-- **Explicit Fig. 6 corollary (`α = 3 / 4`, `fig:rational_quadratic`)**: even though
`¬ IsPiterbargIntegrable (rqACF σ τ (3 / 4))`, the genuine `C¹`-path Gaussian process admits exact
finite-time variances and unconditional long-time Fano factor convergence. -/
theorem exists_rq_process_fano_three_quarters {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    ¬ IsPiterbargIntegrable (rqACF σ τ (3 / 4)) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ),
        IsProbabilityMeasure P ∧
        IsStationaryCenteredGaussianProcess X P (rqACF σ τ (3 / 4)) ∧
        (∀ ω, ContDiff ℝ 1 (X · ω)) ∧
        (∀ u : ℝ,
          Tendsto (fun T : ℝ ↦
              Var[fun ω ↦
                  (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] /
                ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P)
            atTop (𝓝 (fanoUpcrossing (rqACF σ τ (3 / 4)) u)) ∧
          Tendsto (fun T : ℝ ↦
              Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] /
                ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ) ∂P)
            atTop (𝓝 (fanoCrossing (rqACF σ τ (3 / 4)) u))) := by
  refine ⟨not_isPiterbargIntegrable_rqACF_three_quarters hσ hτ, ?_⟩
  obtain ⟨Ω, _, hnt, P, X, hP, hX, hpath, _, hfano⟩ :=
    exists_rq_process_fano_of_half_lt hσ hτ (by norm_num : (1 / 2 : ℝ) < 3 / 4)
  exact ⟨Ω, inferInstance, hnt, P, X, hP, hX, hpath, hfano⟩

/-- **Squared-exponential limit as `α → ∞` (`arxiv.tex:602, 612`)**:
`rqACF σ τ α t → gaussianACF σ τ t` as `α → ∞`. -/
theorem tendsto_rqACF_atTop_alpha (σ τ t : ℝ) :
    Tendsto (fun α : ℝ ↦ rqACF σ τ α t) atTop (𝓝 (gaussianACF σ τ t)) := by
  let c : ℝ := t ^ 2 / (2 * τ ^ 2)
  have hlog : HasDerivAt (fun h : ℝ ↦ Real.log (1 + c * h)) c 0 := by
    have h1 : HasDerivAt (fun h : ℝ ↦ 1 + c * h) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add 1
    simpa [mul_zero, add_zero] using h1.log (by norm_num : (1 : ℝ) + c * 0 ≠ 0)
  have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * Real.log (1 + c * h)) (𝓝[>] 0) (𝓝 c) := by
    simpa [mul_zero, add_zero, Real.log_one, sub_zero, smul_eq_mul] using
      hlog.tendsto_slope_zero_right
  have hinv : Tendsto (fun α : ℝ ↦ α⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_zero
      (by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with α (hα : 0 < α); exact inv_pos.mpr hα)
  have hprod : Tendsto (fun α : ℝ ↦ -α * Real.log (1 + c / α)) atTop (𝓝 (-c)) := by
    have h1 := (hslope.comp hinv).neg
    refine h1.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with α _
    simp only [Function.comp_def, inv_inv, div_eq_mul_inv]; ring
  have hexp : Tendsto (fun α : ℝ ↦ (1 + c / α) ^ (-α)) atTop (𝓝 (Real.exp (-c))) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp hprod).congr' ?_
    filter_upwards [Ioi_mem_atTop (max 0 (-c))] with α hα
    have hα_pos : 0 < α := lt_of_le_of_lt (le_max_left _ _) hα
    have hbase : 0 < 1 + c / α := by
      have hgt : -c < α := lt_of_le_of_lt (le_max_right _ _) hα
      rw [show 1 + c / α = (α + c) / α by field_simp [hα_pos.ne']]
      exact div_pos (by linarith) hα_pos
    simp only [Function.comp_def, Real.rpow_def_of_pos hbase, mul_comm (-α)]
  have hrew : (fun α : ℝ ↦ rqACF σ τ α t) = fun α : ℝ ↦ σ ^ 2 * (1 + c / α) ^ (-α) := by
    ext α; simp only [rqACF_def, c]; congr 3; ring
  have hlim : gaussianACF σ τ t = σ ^ 2 * Real.exp (-c) := by
    simp only [gaussianACF_def, c]; congr 2; ring
  rw [hrew, hlim]
  exact hexp.const_mul (σ ^ 2)

/-- Scaling identity for `rqACF`: `rqACF σ τ α t = σ² · rqACF 1 1 α (t / τ)` for `0 < τ`. -/
theorem rqACF_scaled (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) (α t : ℝ) :
    rqACF σ τ α t = σ ^ 2 * rqACF 1 1 α (t / τ) := by
  simp only [rqACF_def, one_pow, one_mul, mul_one]
  congr 3
  field_simp [hτ.ne']

/-- Dimensional reduction of `fanoUpcrossing (rqACF σ τ α)` to the unit kernel `rqACF 1 1 α`
at normalized threshold `u / σ` (`arxiv.tex:602, 614`). -/
theorem fanoUpcrossing_rqACF_scaled {σ τ α : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hα : 0 < α) (u : ℝ) :
    fanoUpcrossing (rqACF σ τ α) u = fanoUpcrossing (rqACF 1 1 α) (u / σ) := by
  have heq : rqACF σ τ α = fun t ↦ σ ^ 2 * rqACF 1 1 α (t / τ) := funext (rqACF_scaled σ hτ α)
  rw [heq]
  exact fanoUpcrossing_scaled ((contDiff_rqACF one_pos hα).of_le (by simp)) hσ hτ u

/-- Dimensional reduction of `fanoCrossing (rqACF σ τ α)` to the unit kernel `rqACF 1 1 α`
at normalized threshold `u / σ` (`arxiv.tex:602, 614`). -/
theorem fanoCrossing_rqACF_scaled {σ τ α : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hα : 0 < α) (u : ℝ) :
    fanoCrossing (rqACF σ τ α) u = fanoCrossing (rqACF 1 1 α) (u / σ) := by
  have heq : rqACF σ τ α = fun t ↦ σ ^ 2 * rqACF 1 1 α (t / τ) := funext (rqACF_scaled σ hτ α)
  rw [heq]
  exact fanoCrossing_scaled ((contDiff_rqACF one_pos hα).of_le (by simp)) hσ hτ u

/-- **Timescale `τ`-invariance of `fanoUpcrossing (rqACF σ τ α)` (`arxiv.tex:602, 614`)**. -/
theorem fanoUpcrossing_rqACF_tau_indep {σ τ₁ τ₂ α : ℝ} (hσ : 0 < σ) (hτ₁ : 0 < τ₁)
    (hτ₂ : 0 < τ₂) (hα : 0 < α) (u : ℝ) :
    fanoUpcrossing (rqACF σ τ₁ α) u = fanoUpcrossing (rqACF σ τ₂ α) u := by
  rw [fanoUpcrossing_rqACF_scaled hσ hτ₁ hα u, fanoUpcrossing_rqACF_scaled hσ hτ₂ hα u]

/-- **Timescale `τ`-invariance of `fanoCrossing (rqACF σ τ α)` (`arxiv.tex:602, 614`)**. -/
theorem fanoCrossing_rqACF_tau_indep {σ τ₁ τ₂ α : ℝ} (hσ : 0 < σ) (hτ₁ : 0 < τ₁)
    (hτ₂ : 0 < τ₂) (hα : 0 < α) (u : ℝ) :
    fanoCrossing (rqACF σ τ₁ α) u = fanoCrossing (rqACF σ τ₂ α) u := by
  rw [fanoCrossing_rqACF_scaled hσ hτ₁ hα u, fanoCrossing_rqACF_scaled hσ hτ₂ hα u]

/-- **Full `(σ, τ)` invariance of `fanoUpcrossing (rqACF σ τ α)` at fixed normalized threshold
`z = u / σ` (`arxiv.tex:614`)**. -/
theorem fanoUpcrossing_rqACF_scale_invariance {σ₁ σ₂ τ₁ τ₂ α : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hα : 0 < α) (z : ℝ) :
    fanoUpcrossing (rqACF σ₁ τ₁ α) (z * σ₁) = fanoUpcrossing (rqACF σ₂ τ₂ α) (z * σ₂) := by
  rw [fanoUpcrossing_rqACF_scaled hσ₁ hτ₁ hα, fanoUpcrossing_rqACF_scaled hσ₂ hτ₂ hα,
    mul_div_cancel_right₀ z hσ₁.ne', mul_div_cancel_right₀ z hσ₂.ne']

/-- **Full `(σ, τ)` invariance of `fanoCrossing (rqACF σ τ α)` at fixed normalized threshold
`z = u / σ` (`arxiv.tex:614`)**. -/
theorem fanoCrossing_rqACF_scale_invariance {σ₁ σ₂ τ₁ τ₂ α : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hα : 0 < α) (z : ℝ) :
    fanoCrossing (rqACF σ₁ τ₁ α) (z * σ₁) = fanoCrossing (rqACF σ₂ τ₂ α) (z * σ₂) := by
  rw [fanoCrossing_rqACF_scaled hσ₁ hτ₁ hα, fanoCrossing_rqACF_scaled hσ₂ hτ₂ hα,
    mul_div_cancel_right₀ z hσ₁.ne', mul_div_cancel_right₀ z hσ₂.ne']

end RationalQuadratic

end Papers.arxiv_2605_25278

end
