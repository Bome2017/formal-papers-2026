module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: India J. Allan, Dmitriy Y. Anistratov,
   "Second-Moment Method for Transport Problems with Anisotropic Scattering", arXiv:2607.03967,
   https://arxiv.org/abs/2607.03967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Spherical Scattering Cosine, Azimuthal Averaging, and Legendre Residual Expansion

Formalizes the angular scattering kinematics and Legendre polynomial expansion of the scattering
phase function for 1D slab particle transport in `arXiv:2607.03967v2` (Section 2):

- Scattering angle cosine $\mu_0(\mu, \mu', \gamma, \gamma') =
  \cos(\gamma - \gamma') \sqrt{(1 - \mu^2)(1 - (\mu')^2)} + \mu\mu'$, range bounds
  $|\mu_0| \le 1$, and azimuthal averaging $f^*(\mu', \mu) = \frac{1}{2\pi} \int_0^{2\pi}
  \int_0^{2\pi} f^*(\mu_0)\,d\gamma'\,d\gamma$.
- Exact azimuthal averages of $P_0(\mu_0)$, $P_1(\mu_0)$, and $P_2(\mu_0)$ and spherical
  $S^2$-invariance of the polar moments $\int_{-1}^1 \int_0^{2\pi} g(\mu_0)\,d\gamma\,d\mu =
  2\pi \int_{-1}^1 g(t)\,dt$ and $\int_{-1}^1 \int_0^{2\pi} \mu g(\mu_0)\,d\gamma\,d\mu =
  2\pi \mu' \int_{-1}^1 t g(t)\,dt$.
- Legendre expansion coefficients $f_{s,\ell} = 2\pi \int_{-1}^1 f_s(\mu_0) P_\ell(\mu_0)\,d\mu_0$,
  anisotropic cross sections $\sigma_{s,\ell} = \sigma_s f_{s,\ell}$, and truncated $P_2$
  residual $f_s^*(\mu_0)$ with vanishing $0$-th and $1$-st polar moments.

## Main declarations

- `Papers.arxiv_2607_03967.scatteringCos`,
  `Papers.arxiv_2607_03967.scatteringCos_mem_Icc`,
  `Papers.arxiv_2607_03967.azimuthalAvg`,
  `Papers.arxiv_2607_03967.azimuthalAvg_eq_single_integral`.
- `Papers.arxiv_2607_03967.azimuthalAvg_legendre_zero`,
  `Papers.arxiv_2607_03967.azimuthalAvg_legendre_one`,
  `Papers.arxiv_2607_03967.azimuthalAvg_legendre_two`.
- `Papers.arxiv_2607_03967.integral_azimuthalAvg_eq`,
  `Papers.arxiv_2607_03967.integral_mul_azimuthalAvg_eq`.
- `Papers.arxiv_2607_03967.phaseLegendreCoeff`,
  `Papers.arxiv_2607_03967.anisotropicCrossSection`,
  `Papers.arxiv_2607_03967.phaseResidual`,
  `Papers.arxiv_2607_03967.phaseExpansion_eq`,
  `Papers.arxiv_2607_03967.integral_phaseResidual_mul_legendre`,
  `Papers.arxiv_2607_03967.integral_azimuthalAvg_phaseResidual_eq_zero`,
  `Papers.arxiv_2607_03967.integral_mul_azimuthalAvg_phaseResidual_eq_zero`,
  `Papers.arxiv_2607_03967.azimuthalAvg_phaseFunction_eq`.

## Source correspondence

- `arXiv:2607.03967v2`, Section 2, Eqs. (5)–(6), (9), and (12)–(13).

## Formalization Notes

None in the definitions and identities of this module; see
`Papers/arxiv_2607_03967/Errata.lean` for the $2\pi$ factor normalization in Eqs. (1) and (14).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Real InnerProductSpace

namespace Papers.arxiv_2607_03967

section ScatteringKinematics

/-- Cosine of the scattering angle between directions `(μ, γ)` and `(μ', γ')`:
`μ₀ = cos (γ - γ') * √((1 - μ²) * (1 - μ'²)) + μ * μ'`. -/
def scatteringCos (μ μ' γ γ' : ℝ) : ℝ :=
  Real.cos (γ - γ') * Real.sqrt ((1 - μ ^ 2) * (1 - μ' ^ 2)) + μ * μ'

/-- Definitional unfolding of `scatteringCos`. -/
theorem scatteringCos_def (μ μ' γ γ' : ℝ) :
    scatteringCos μ μ' γ γ' =
      Real.cos (γ - γ') * Real.sqrt ((1 - μ ^ 2) * (1 - μ' ^ 2)) + μ * μ' :=
  rfl

/-- Symmetry of `scatteringCos` under swapping `(μ, γ)` and `(μ', γ')`. -/
theorem scatteringCos_comm (μ μ' γ γ' : ℝ) :
    scatteringCos μ μ' γ γ' = scatteringCos μ' μ γ' γ := by
  rw [scatteringCos_def, scatteringCos_def, ← Real.cos_neg (γ - γ'), neg_sub,
    mul_comm (1 - μ ^ 2) (1 - μ' ^ 2), mul_comm μ μ']

/-- For `μ, μ' ∈ [-1, 1]`, the scattering angle cosine lies in `[-1, 1]`. -/
theorem scatteringCos_mem_Icc {μ μ' : ℝ}
    (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) (hμ' : μ' ∈ Set.Icc (-1 : ℝ) 1) (γ γ' : ℝ) :
    scatteringCos μ μ' γ γ' ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [scatteringCos_def, Set.mem_Icc]
  have h1 : 0 ≤ 1 - μ ^ 2 := by nlinarith [hμ.1, hμ.2]
  have h2 : 0 ≤ 1 - μ' ^ 2 := by nlinarith [hμ'.1, hμ'.2]
  have hrad_nn : 0 ≤ (1 - μ ^ 2) * (1 - μ' ^ 2) := mul_nonneg h1 h2
  set S : ℝ := Real.sqrt ((1 - μ ^ 2) * (1 - μ' ^ 2))
  have hS_sq : S ^ 2 = (1 - μ ^ 2) * (1 - μ' ^ 2) := Real.sq_sqrt hrad_nn
  have hcos_sq : Real.cos (γ - γ') ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (γ - γ'), sq_nonneg (Real.sin (γ - γ'))]
  have hprod_le : (Real.cos (γ - γ') * S) ^ 2 ≤ (1 - μ ^ 2) * (1 - μ' ^ 2) := by
    rw [mul_pow, hS_sq]
    exact (mul_le_mul_of_nonneg_right hcos_sq hrad_nn).trans_eq (one_mul _)
  have hlo : -(1 + μ * μ') ≤ Real.cos (γ - γ') * S := by
    have hsum : 0 ≤ 1 + μ * μ' := by nlinarith [hμ.1, hμ.2, hμ'.1, hμ'.2]
    have hsq : (Real.cos (γ - γ') * S) ^ 2 ≤ (1 + μ * μ') ^ 2 := by
      have hdiff : (1 - μ ^ 2) * (1 - μ' ^ 2) ≤ (1 + μ * μ') ^ 2 := by
        nlinarith [sq_nonneg (μ + μ')]
      exact hprod_le.trans hdiff
    exact (abs_le_of_sq_le_sq' hsq hsum).1
  have hhi : Real.cos (γ - γ') * S ≤ 1 - μ * μ' := by
    have hsub : 0 ≤ 1 - μ * μ' := by nlinarith [hμ.1, hμ.2, hμ'.1, hμ'.2]
    have hsq : (Real.cos (γ - γ') * S) ^ 2 ≤ (1 - μ * μ') ^ 2 := by
      have hdiff : (1 - μ ^ 2) * (1 - μ' ^ 2) ≤ (1 - μ * μ') ^ 2 := by
        nlinarith [sq_nonneg (μ - μ')]
      exact hprod_le.trans hdiff
    exact (abs_le_of_sq_le_sq' hsq hsub).2
  exact ⟨by linarith, by linarith⟩

/-- Azimuthal average of a scattering-cosine function `g`:
`azimuthalAvg g μ' μ = (1 / (2 * π)) * ∫ γ in 0..(2*π), ∫ γ' in 0..(2*π), g (μ₀(μ, μ', γ, γ'))`.
-/
def azimuthalAvg (g : ℝ → ℝ) (μ' μ : ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ γ in (0 : ℝ)..(2 * π),
    ∫ γ' in (0 : ℝ)..(2 * π), g (scatteringCos μ μ' γ γ')

/-- Definitional unfolding of `azimuthalAvg`. -/
theorem azimuthalAvg_def (g : ℝ → ℝ) (μ' μ : ℝ) :
    azimuthalAvg g μ' μ =
      (1 / (2 * π)) * ∫ γ in (0 : ℝ)..(2 * π),
        ∫ γ' in (0 : ℝ)..(2 * π), g (scatteringCos μ μ' γ γ') :=
  rfl

private theorem integral_scatteringCos_periodic (g : ℝ → ℝ) (μ μ' γ : ℝ) :
    ∫ γ' in (0 : ℝ)..(2 * π), g (scatteringCos μ μ' γ γ') =
      ∫ θ in (0 : ℝ)..(2 * π), g (scatteringCos μ μ' 0 θ) := by
  have hper : Function.Periodic (fun θ : ℝ ↦ g (scatteringCos μ μ' 0 θ)) (2 * π) := by
    intro θ
    simp only [scatteringCos_def, zero_sub, Real.cos_neg]
    rw [show θ + 2 * π = θ + ((1 : ℕ) : ℝ) * (2 * π) by ring, Real.cos_add_nat_mul_two_pi]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ g (scatteringCos μ μ' 0 θ)) γ (a := (0 : ℝ)) (b := 2 * π)
  have hcongr : ∫ x in (0 : ℝ)..(2 * π), g (scatteringCos μ μ' γ x) =
      ∫ x in (0 : ℝ)..(2 * π), g (scatteringCos μ μ' 0 (γ - x)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [scatteringCos_def, zero_sub, Real.cos_neg]
  rw [hcongr, hsub, sub_zero]
  have hshift := hper.intervalIntegral_add_eq (γ - 2 * π) 0
  rw [show γ - 2 * π + 2 * π = γ by ring, zero_add] at hshift
  exact hshift

/-- By `2 * π`-periodicity in the azimuthal angle, `azimuthalAvg g μ' μ` reduces to a single
azimuthal integral `∫ γ' in 0..(2*π), g (scatteringCos μ μ' 0 γ')`. -/
theorem azimuthalAvg_eq_single_integral (g : ℝ → ℝ) (μ' μ : ℝ) :
    azimuthalAvg g μ' μ = ∫ γ' in (0 : ℝ)..(2 * π), g (scatteringCos μ μ' 0 γ') := by
  rw [azimuthalAvg_def]
  simp_rw [integral_scatteringCos_periodic g μ μ']
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

/-- Alternate form of `azimuthalAvg_eq_single_integral` at an arbitrary fixed azimuth `γ`. -/
theorem azimuthalAvg_eq_integral_at (g : ℝ → ℝ) (μ' μ γ : ℝ) :
    azimuthalAvg g μ' μ = ∫ γ' in (0 : ℝ)..(2 * π), g (scatteringCos μ μ' γ γ') := by
  rw [azimuthalAvg_eq_single_integral, ← integral_scatteringCos_periodic g μ μ' γ]

private theorem integral_cos_two_pi : ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * π)
    (fun θ _ ↦ Real.hasDerivAt_sin θ) (Real.continuous_cos.intervalIntegrable 0 (2 * π))
  simp only [Real.sin_two_pi, Real.sin_zero, sub_self] at h
  exact h

private theorem integral_cos_sq_two_pi : ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ ^ 2 = π := by
  let F : ℝ → ℝ := fun θ ↦ θ / 2 + Real.sin (2 * θ) / 4
  have hF : ∀ θ : ℝ, HasDerivAt F (Real.cos θ ^ 2) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 4) (Real.cos (2 * θ) / 2) θ := by
      have hs := (Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)
      refine (hs.div_const 4).congr_deriv ?_
      simp only [mul_one]
      ring
    refine (h1.add h2).congr_deriv ?_
    rw [Real.cos_two_mul]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * π)
    (fun θ _ ↦ hF θ) ((Real.continuous_cos.pow 2).intervalIntegrable 0 (2 * π))
  rw [h]
  simp only [F, zero_div, mul_zero, Real.sin_zero, add_zero, sub_zero]
  rw [show 2 * (2 * π) = (4 : ℕ) * π by ring, Real.sin_nat_mul_pi]
  ring

/-- Azimuthal average of `P₀(μ₀) = 1` equals `2 * π * P₀(μ) * P₀(μ') = 2 * π`. -/
theorem azimuthalAvg_legendre_zero (μ' μ : ℝ) :
    azimuthalAvg (fun t ↦ (Polynomial.legendre 0).eval t) μ' μ =
      2 * π * (Polynomial.legendre 0).eval μ * (Polynomial.legendre 0).eval μ' := by
  rw [azimuthalAvg_eq_single_integral]
  simp [Polynomial.legendre_zero]

/-- Azimuthal average of `P₁(μ₀) = μ₀` equals `2 * π * P₁(μ) * P₁(μ') = 2 * π * μ * μ'`. -/
theorem azimuthalAvg_legendre_one (μ' μ : ℝ) :
    azimuthalAvg (fun t ↦ (Polynomial.legendre 1).eval t) μ' μ =
      2 * π * (Polynomial.legendre 1).eval μ * (Polynomial.legendre 1).eval μ' := by
  rw [azimuthalAvg_eq_single_integral]
  simp only [Polynomial.legendre_one, Polynomial.eval_X, scatteringCos_def, zero_sub,
    Real.cos_neg]
  set S : ℝ := Real.sqrt ((1 - μ ^ 2) * (1 - μ' ^ 2))
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos θ * S) volume 0 (2 * π) :=
    (Real.continuous_cos.mul continuous_const).intervalIntegrable 0 (2 * π)
  have h2 : IntervalIntegrable (fun _ : ℝ ↦ μ * μ') volume 0 (2 * π) :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const,
    integral_cos_two_pi, zero_mul, zero_add, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]
  ring

/-- Azimuthal average of `P₂(μ₀) = (3 * μ₀² - 1) / 2` equals
`2 * π * P₂(μ) * P₂(μ') = (π / 2) * (3 * μ² - 1) * (3 * μ'² - 1)` for `μ, μ' ∈ [-1, 1]`. -/
theorem azimuthalAvg_legendre_two {μ' μ : ℝ}
    (hμ' : μ' ∈ Set.Icc (-1 : ℝ) 1) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    azimuthalAvg (fun t ↦ (Polynomial.legendre 2).eval t) μ' μ =
      2 * π * (Polynomial.legendre 2).eval μ * (Polynomial.legendre 2).eval μ' := by
  rw [azimuthalAvg_eq_single_integral]
  simp only [Polynomial.legendre_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  set S : ℝ := Real.sqrt ((1 - μ ^ 2) * (1 - μ' ^ 2))
  have hS_sq : S ^ 2 = (1 - μ ^ 2) * (1 - μ' ^ 2) :=
    Real.sq_sqrt (mul_nonneg (by nlinarith [hμ.1, hμ.2]) (by nlinarith [hμ'.1, hμ'.2]))
  have hexp : ∀ θ : ℝ, (3 / 2 : ℝ) * scatteringCos μ μ' 0 θ ^ 2 - 1 / 2 =
      ((3 / 2 : ℝ) * S ^ 2) * Real.cos θ ^ 2 + (3 * S * μ * μ') * Real.cos θ +
        ((3 / 2 : ℝ) * μ ^ 2 * μ' ^ 2 - 1 / 2) := by
    intro θ
    rw [scatteringCos_def, zero_sub, Real.cos_neg]
    ring
  simp_rw [hexp]
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ ((3 / 2 : ℝ) * S ^ 2) * Real.cos θ ^ 2)
      volume 0 (2 * π) :=
    (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable 0 (2 * π)
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦ (3 * S * μ * μ') * Real.cos θ) volume 0 (2 * π) :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable 0 (2 * π)
  have hi3 : IntervalIntegrable (fun _ : ℝ ↦ (3 / 2 : ℝ) * μ ^ 2 * μ' ^ 2 - 1 / 2)
      volume 0 (2 * π) := intervalIntegrable_const
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq_two_pi, integral_cos_two_pi, mul_zero, add_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, hS_sq]
  ring

end ScatteringKinematics

section SphericalInvariance

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : E3) 1

private def polarVec (μ γ : ℝ) : E3 :=
  WithLp.toLp 2 ![Real.sqrt (1 - μ ^ 2) * Real.cos γ,
    Real.sqrt (1 - μ ^ 2) * Real.sin γ, μ]

private theorem polarVec_eq_sphereParam {φ γ : ℝ} (hφ : φ ∈ Set.Icc (-π / 2) (π / 2)) :
    polarVec (Real.sin φ) γ = SphericalHarmonic.sphereParam γ φ := by
  have hcos : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc (by simpa only [neg_div] using hφ)
  have hsq : Real.sqrt (1 - Real.sin φ ^ 2) = Real.cos φ := by
    rw [show 1 - Real.sin φ ^ 2 = Real.cos φ ^ 2 by
      linear_combination -(Real.sin_sq_add_cos_sq φ)]
    exact Real.sqrt_sq hcos
  ext i
  fin_cases i <;> simp [polarVec, SphericalHarmonic.sphereParam_def, hsq]

private theorem integral_toSphere_fin_three_polar {H : E3 → ℝ} (hH : Continuous H) :
    ∫ x : S2, H (x : E3) ∂(volume : Measure E3).toSphere =
      ∫ μ in (-1 : ℝ)..1, ∫ γ in (0 : ℝ)..(2 * π), H (polarVec μ γ) := by
  have hint : Integrable (fun x : S2 ↦ H (x : E3)) (volume : Measure E3).toSphere :=
    (hH.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [SphericalHarmonic.integral_toSphere_fin_three_real hint]
  have hazim (φ : ℝ) :
      ∫ γ in (-π)..π, H (SphericalHarmonic.sphereParam γ φ) =
        ∫ γ in (0 : ℝ)..(2 * π), H (SphericalHarmonic.sphereParam γ φ) := by
    have hper : Function.Periodic (fun γ ↦ H (SphericalHarmonic.sphereParam γ φ)) (2 * π) := by
      intro γ
      have hs : SphericalHarmonic.sphereParam (γ + 2 * π) φ =
          SphericalHarmonic.sphereParam γ φ := by
        ext i
        fin_cases i <;>
          simp [SphericalHarmonic.sphereParam_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
      dsimp only
      rw [hs]
    simpa [show -π + 2 * π = π by ring, zero_add] using hper.intervalIntegral_add_eq (-π) 0
  simp_rw [hazim]
  let F : ℝ → ℝ := fun μ ↦ ∫ γ in (0 : ℝ)..(2 * π), H (polarVec μ γ)
  have hF_cont : Continuous F := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * π)
    refine hH.comp ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ ?_))
    fin_cases i
    · exact ((continuous_const.sub (continuous_fst.pow 2)).sqrt).mul
        (Real.continuous_cos.comp continuous_snd)
    · exact ((continuous_const.sub (continuous_fst.pow 2)).sqrt).mul
        (Real.continuous_sin.comp continuous_snd)
    · exact continuous_fst
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (f := Real.sin) (f' := Real.cos) (g := F)
    (fun φ _ ↦ Real.hasDerivAt_sin φ) Real.continuous_cos.continuousOn hF_cont.continuousOn
    (a := -π / 2) (b := π / 2)
  rw [show Real.sin (-π / 2) = -1 by rw [neg_div, Real.sin_neg, Real.sin_pi_div_two],
    Real.sin_pi_div_two] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
  rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
  dsimp only [F]
  rw [mul_comm]
  congr 1
  exact intervalIntegral.integral_congr fun γ _ ↦ by rw [polarVec_eq_sphereParam hφ]

private def rotXZLinear (c s : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun x := WithLp.toLp 2 ![c * x 0 + s * x 2, x 1, -s * x 0 + c * x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp <;> ring

private def rotXZEquiv {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) : E3 ≃ₗᵢ[ℝ] E3 :=
  { toLinearEquiv := LinearEquiv.ofLinearMap (rotXZLinear c s) (rotXZLinear c (-s))
      (by
        ext x i
        fin_cases i
        · simp [rotXZLinear]; linear_combination x 0 * hcs
        · simp [rotXZLinear]
        · simp [rotXZLinear]; linear_combination x 2 * hcs)
      (by
        ext x i
        fin_cases i
        · simp [rotXZLinear]; linear_combination x 0 * hcs
        · simp [rotXZLinear]
        · simp [rotXZLinear]; linear_combination x 2 * hcs)
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, LinearEquiv.coe_ofLinearMap,
        rotXZLinear, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (x 0 ^ 2 + x 2 ^ 2) * hcs }

private theorem rotXZEquiv_e2 {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    rotXZEquiv hcs (WithLp.toLp 2 ![0, 0, 1]) = WithLp.toLp 2 ![s, 0, c] := by
  ext i
  fin_cases i <;> simp [rotXZEquiv, rotXZLinear]

private theorem rotXZEquiv_apply_two {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (y : E3) :
    (rotXZEquiv hcs y) 2 = -s * y 0 + c * y 2 := by
  simp [rotXZEquiv, rotXZLinear]

private theorem integral_toSphere_comp_equiv (R : E3 ≃ₗᵢ[ℝ] E3) (H : E3 → ℝ)
    (hH : Continuous H) :
    ∫ x : S2, H (x : E3) ∂(volume : Measure E3).toSphere =
      ∫ y : S2, H (R (y : E3)) ∂(volume : Measure E3).toSphere := by
  let φ : S2 → S2 := Subtype.map R fun x hx ↦ by simpa using hx
  have hφ : Measurable φ := R.continuous.measurable.subtype_map _
  have hu : TauCeti.Probability.uniformSphereMeasure E3 =
      (TauCeti.Probability.uniformSphereMeasure E3).map φ :=
    R.map_uniformSphereMeasure.symm
  rw [TauCeti.Probability.uniformSphereMeasure_def] at hu
  have hne : ((volume : Measure E3).toSphere Set.univ)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  have hntop : ((volume : Measure E3).toSphere Set.univ)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
  have hmap : ((volume : Measure E3).toSphere).map φ = (volume : Measure E3).toSphere := by
    ext s hs
    have hus := congr_arg (fun m : Measure S2 ↦ m s) hu
    rw [Measure.map_apply hφ hs]
    simp only [Measure.map_apply hφ hs, smul_apply, smul_eq_mul] at hus
    exact (ENNReal.mul_right_inj hne hntop).mp hus.symm
  have hint := integral_map (μ := (volume : Measure E3).toSphere) hφ.aemeasurable
    (hH.comp continuous_subtype_val).aestronglyMeasurable
  rw [hmap] at hint
  dsimp only [Function.comp_def, φ, Subtype.map] at hint
  exact hint

private theorem inner_polarVec_ref {μ γ μ' : ℝ} (hμ' : μ' ∈ Set.Icc (-1 : ℝ) 1) :
    ⟪polarVec μ γ, WithLp.toLp 2 ![Real.sqrt (1 - μ' ^ 2), 0, μ']⟫_ℝ =
      scatteringCos μ μ' 0 γ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three, polarVec, scatteringCos_def,
    zero_sub, Real.cos_neg, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have h1 : 0 ≤ 1 - μ' ^ 2 := by nlinarith [hμ'.1, hμ'.2]
  rcases le_total 0 (1 - μ ^ 2) with h2 | h2
  · rw [Real.sqrt_mul h2]
    ring
  · have hs1 : Real.sqrt (1 - μ ^ 2) = 0 := Real.sqrt_eq_zero'.mpr h2
    have hs2 : Real.sqrt ((1 - μ ^ 2) * (1 - μ' ^ 2)) = 0 :=
      Real.sqrt_eq_zero'.mpr (mul_nonpos_of_nonpos_of_nonneg h2 h1)
    rw [hs1, hs2]
    ring

/-- Spherical $S^2$-invariance of the $0$-th polar moment of `azimuthalAvg g μ'`:
for every continuous `g : ℝ → ℝ` and `μ' ∈ [-1, 1]`,
`∫ μ in (-1)..1, azimuthalAvg g μ' μ = 2 * π * ∫ t in (-1)..1, g t`. -/
theorem integral_azimuthalAvg_eq {g : ℝ → ℝ} (hg : Continuous g)
    {μ' : ℝ} (hμ' : μ' ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ μ in (-1 : ℝ)..1, azimuthalAvg g μ' μ = 2 * π * ∫ t in (-1 : ℝ)..1, g t := by
  simp_rw [azimuthalAvg_eq_single_integral]
  set s : ℝ := Real.sqrt (1 - μ' ^ 2)
  have hcs : μ' ^ 2 + s ^ 2 = 1 := by
    rw [show s ^ 2 = 1 - μ' ^ 2 from Real.sq_sqrt (by nlinarith [hμ'.1, hμ'.2])]
    ring
  let R := rotXZEquiv hcs
  let v : E3 := WithLp.toLp 2 ![s, 0, μ']
  let e₂ : E3 := WithLp.toLp 2 ![0, 0, 1]
  have hv_eq : v = R e₂ := (rotXZEquiv_e2 hcs).symm
  have hH_cont : Continuous fun x : E3 ↦ g ⟪x, v⟫_ℝ :=
    hg.comp (continuous_id.inner continuous_const)
  have h1 : ∫ μ in (-1 : ℝ)..1, ∫ γ in (0 : ℝ)..(2 * π), g (scatteringCos μ μ' 0 γ) =
      ∫ x : S2, g ⟪(x : E3), v⟫_ℝ ∂(volume : Measure E3).toSphere := by
    rw [integral_toSphere_fin_three_polar hH_cont]
    refine intervalIntegral.integral_congr fun μ _ ↦
      intervalIntegral.integral_congr fun γ _ ↦ ?_
    rw [inner_polarVec_ref hμ']
  have h2 : ∫ x : S2, g ⟪(x : E3), v⟫_ℝ ∂(volume : Measure E3).toSphere =
      ∫ y : S2, g ((y : E3) 2) ∂(volume : Measure E3).toSphere := by
    rw [integral_toSphere_comp_equiv R (fun x : E3 ↦ g ⟪x, v⟫_ℝ) hH_cont]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [hv_eq, R.inner_map_map]
    have he2 : ⟪(y : E3), e₂⟫_ℝ = (y : E3) 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [e₂, dotProduct, Fin.sum_univ_three]
    rw [he2]
  have h3 : ∫ y : S2, g ((y : E3) 2) ∂(volume : Measure E3).toSphere =
      2 * π * ∫ t in (-1 : ℝ)..1, g t := by
    have hc : Continuous fun x : E3 ↦ g (x 2) :=
      hg.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)
    rw [integral_toSphere_fin_three_polar hc]
    simp only [polarVec, WithLp.ofLp_toLp, Matrix.cons_val, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul]
  rw [h1, h2, h3]

/-- Spherical $S^2$-invariance of the $1$-st polar moment of `azimuthalAvg g μ'`:
for every continuous `g : ℝ → ℝ` and `μ' ∈ [-1, 1]`,
`∫ μ in (-1)..1, μ * azimuthalAvg g μ' μ = 2 * π * μ' * ∫ t in (-1)..1, t * g t`. -/
theorem integral_mul_azimuthalAvg_eq {g : ℝ → ℝ} (hg : Continuous g)
    {μ' : ℝ} (hμ' : μ' ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ μ in (-1 : ℝ)..1, μ * azimuthalAvg g μ' μ =
      2 * π * μ' * ∫ t in (-1 : ℝ)..1, t * g t := by
  have hmul : ∀ μ : ℝ, μ * azimuthalAvg g μ' μ =
      ∫ γ in (0 : ℝ)..(2 * π), μ * g (scatteringCos μ μ' 0 γ) := by
    intro μ
    rw [azimuthalAvg_eq_single_integral, ← intervalIntegral.integral_const_mul]
  simp_rw [hmul]
  set s : ℝ := Real.sqrt (1 - μ' ^ 2)
  have hcs : μ' ^ 2 + s ^ 2 = 1 := by
    rw [show s ^ 2 = 1 - μ' ^ 2 from Real.sq_sqrt (by nlinarith [hμ'.1, hμ'.2])]
    ring
  let R := rotXZEquiv hcs
  let v : E3 := WithLp.toLp 2 ![s, 0, μ']
  let e₂ : E3 := WithLp.toLp 2 ![0, 0, 1]
  have hv_eq : v = R e₂ := (rotXZEquiv_e2 hcs).symm
  have hH_cont : Continuous fun x : E3 ↦ x 2 * g ⟪x, v⟫_ℝ :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).mul
      (hg.comp (continuous_id.inner continuous_const))
  have h1 : ∫ μ in (-1 : ℝ)..1, ∫ γ in (0 : ℝ)..(2 * π), μ * g (scatteringCos μ μ' 0 γ) =
      ∫ x : S2, (x : E3) 2 * g ⟪(x : E3), v⟫_ℝ ∂(volume : Measure E3).toSphere := by
    rw [integral_toSphere_fin_three_polar hH_cont]
    refine intervalIntegral.integral_congr fun μ _ ↦
      intervalIntegral.integral_congr fun γ _ ↦ ?_
    have hp2 : (polarVec μ γ) 2 = μ := by simp [polarVec]
    rw [hp2, inner_polarVec_ref hμ']
  have h2 : ∫ x : S2, (x : E3) 2 * g ⟪(x : E3), v⟫_ℝ ∂(volume : Measure E3).toSphere =
      ∫ y : S2, (-s * (y : E3) 0 + μ' * (y : E3) 2) * g ((y : E3) 2)
        ∂(volume : Measure E3).toSphere := by
    rw [integral_toSphere_comp_equiv R (fun x : E3 ↦ x 2 * g ⟪x, v⟫_ℝ) hH_cont]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [rotXZEquiv_apply_two hcs y, hv_eq, R.inner_map_map]
    have he2 : ⟪(y : E3), e₂⟫_ℝ = (y : E3) 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [e₂, dotProduct, Fin.sum_univ_three]
    rw [he2]
  have h3 : ∫ y : S2, (-s * (y : E3) 0 + μ' * (y : E3) 2) * g ((y : E3) 2)
        ∂(volume : Measure E3).toSphere =
      2 * π * μ' * ∫ t in (-1 : ℝ)..1, t * g t := by
    have hc : Continuous fun y : E3 ↦ (-s * y 0 + μ' * y 2) * g (y 2) :=
      ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)).add
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2))).mul
        (hg.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2))
    rw [integral_toSphere_fin_three_polar hc]
    have hinner (t : ℝ) :
        ∫ γ in (0 : ℝ)..(2 * π), (-s * (polarVec t γ) 0 + μ' * (polarVec t γ) 2) *
            g ((polarVec t γ) 2) =
          2 * π * μ' * (t * g t) := by
      have hexp : ∀ γ : ℝ, (-s * (polarVec t γ) 0 + μ' * (polarVec t γ) 2) *
            g ((polarVec t γ) 2) =
          (-s * Real.sqrt (1 - t ^ 2) * g t) * Real.cos γ + μ' * t * g t := by
        intro γ
        simp only [polarVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val]
        ring
      simp_rw [hexp]
      have hterm1 : ∫ γ in (0 : ℝ)..(2 * π), (-s * Real.sqrt (1 - t ^ 2) * g t) * Real.cos γ =
          0 := by
        rw [intervalIntegral.integral_const_mul, integral_cos_two_pi, mul_zero]
      have hint1 : IntervalIntegrable
          (fun γ : ℝ ↦ (-s * Real.sqrt (1 - t ^ 2) * g t) * Real.cos γ) volume 0 (2 * π) :=
        (continuous_const.mul Real.continuous_cos).intervalIntegrable 0 (2 * π)
      have hint2 : IntervalIntegrable (fun _ : ℝ ↦ μ' * t * g t) volume 0 (2 * π) :=
        intervalIntegrable_const
      rw [intervalIntegral.integral_add hint1 hint2, hterm1, zero_add,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    simp_rw [hinner, ← intervalIntegral.integral_const_mul]
  rw [h1, h2, h3]

end SphericalInvariance

section LegendrePhaseExpansion

/-- The `ℓ`-th Legendre expansion coefficient of the scattering phase function `fs`:
`f_{s,ℓ} = 2 * π * ∫ μ₀ in (-1)..1, fs μ₀ * P_ℓ(μ₀)`. -/
def phaseLegendreCoeff (fs : ℝ → ℝ) (ℓ : ℕ) : ℝ :=
  2 * π * ∫ μ₀ in (-1 : ℝ)..1, fs μ₀ * (Polynomial.legendre ℓ).eval μ₀

/-- Definitional unfolding of `phaseLegendreCoeff`. -/
theorem phaseLegendreCoeff_def (fs : ℝ → ℝ) (ℓ : ℕ) :
    phaseLegendreCoeff fs ℓ =
      2 * π * ∫ μ₀ in (-1 : ℝ)..1, fs μ₀ * (Polynomial.legendre ℓ).eval μ₀ :=
  rfl

/-- Anisotropic scattering cross section `σ_{s,ℓ}(x) = σ_s(x) * f_{s,ℓ}`. -/
def anisotropicCrossSection (σs fs : ℝ → ℝ) (ℓ : ℕ) (x : ℝ) : ℝ :=
  σs x * phaseLegendreCoeff fs ℓ

/-- Definitional unfolding of `anisotropicCrossSection`. -/
theorem anisotropicCrossSection_def (σs fs : ℝ → ℝ) (ℓ : ℕ) (x : ℝ) :
    anisotropicCrossSection σs fs ℓ x = σs x * phaseLegendreCoeff fs ℓ :=
  rfl

/-- Residual term `f_s*(μ₀)` in the 3-term Legendre expansion of the phase function `fs`:
`f_s*(μ₀) = f_s(μ₀) - (1 / (4*π)) * (f_{s,0} + 3 * f_{s,1} * μ₀ + (5/2) * f_{s,2} * (3*μ₀² - 1))`.
-/
def phaseResidual (fs : ℝ → ℝ) (μ₀ : ℝ) : ℝ :=
  fs μ₀ - (1 / (4 * π)) *
    (phaseLegendreCoeff fs 0 + 3 * phaseLegendreCoeff fs 1 * μ₀ +
      (5 / 2) * phaseLegendreCoeff fs 2 * (3 * μ₀ ^ 2 - 1))

/-- Definitional unfolding of `phaseResidual`. -/
theorem phaseResidual_def (fs : ℝ → ℝ) (μ₀ : ℝ) :
    phaseResidual fs μ₀ = fs μ₀ - (1 / (4 * π)) *
      (phaseLegendreCoeff fs 0 + 3 * phaseLegendreCoeff fs 1 * μ₀ +
        (5 / 2) * phaseLegendreCoeff fs 2 * (3 * μ₀ ^ 2 - 1)) :=
  rfl

/-- Continuity of `phaseResidual fs` when `fs` is continuous. -/
@[fun_prop]
theorem continuous_phaseResidual {fs : ℝ → ℝ} (hfs : Continuous fs) :
    Continuous (phaseResidual fs) := by
  rw [show phaseResidual fs = fun μ₀ ↦ fs μ₀ - (1 / (4 * π)) *
      (phaseLegendreCoeff fs 0 + 3 * phaseLegendreCoeff fs 1 * μ₀ +
        (5 / 2) * phaseLegendreCoeff fs 2 * (3 * μ₀ ^ 2 - 1)) from
    funext (phaseResidual_def fs)]
  fun_prop

/-- Exact 3-term Legendre decomposition of the phase function (Eq. (9) of `arXiv:2607.03967v2`). -/
theorem phaseExpansion_eq (fs : ℝ → ℝ) (μ₀ : ℝ) :
    fs μ₀ = (1 / (4 * π)) *
      (phaseLegendreCoeff fs 0 + 3 * phaseLegendreCoeff fs 1 * μ₀ +
        (5 / 2) * phaseLegendreCoeff fs 2 * (3 * μ₀ ^ 2 - 1)) + phaseResidual fs μ₀ := by
  rw [phaseResidual_def]
  ring

private theorem integral_legendre_mul_eval (m k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (Polynomial.legendre m).eval t * (Polynomial.legendre k).eval t =
      if m = k then 2 / (2 * (m : ℝ) + 1) else 0 := by
  rw [show (fun t : ℝ ↦ (Polynomial.legendre m).eval t * (Polynomial.legendre k).eval t) =
      fun t ↦ Real.assocLegendre m 0 t * Real.assocLegendre k 0 t by ext t; simp]
  split_ifs with hmk
  · subst hmk
    simpa [Nat.factorial_ne_zero] using
      SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_self (n := m) (m := 0) (by simp)
  · exact SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_eq_zero_of_ne 0 hmk

/-- The truncated phase-function residual `phaseResidual fs` is orthogonal on `[-1, 1]` to the
first three Legendre polynomials `P₀`, `P₁`, and `P₂`. -/
theorem integral_phaseResidual_mul_legendre {fs : ℝ → ℝ} (hfs : Continuous fs)
    {ℓ : ℕ} (hℓ : ℓ ≤ 2) :
    ∫ μ₀ in (-1 : ℝ)..1, phaseResidual fs μ₀ * (Polynomial.legendre ℓ).eval μ₀ = 0 := by
  have hexp : ∀ μ₀ : ℝ, phaseResidual fs μ₀ * (Polynomial.legendre ℓ).eval μ₀ =
      fs μ₀ * (Polynomial.legendre ℓ).eval μ₀ -
        ((1 / (4 * π)) * phaseLegendreCoeff fs 0 *
          ((Polynomial.legendre 0).eval μ₀ * (Polynomial.legendre ℓ).eval μ₀) +
        (3 / (4 * π)) * phaseLegendreCoeff fs 1 *
          ((Polynomial.legendre 1).eval μ₀ * (Polynomial.legendre ℓ).eval μ₀) +
        (5 / (4 * π)) * phaseLegendreCoeff fs 2 *
          ((Polynomial.legendre 2).eval μ₀ * (Polynomial.legendre ℓ).eval μ₀)) := by
    intro μ₀
    rw [phaseResidual_def]
    simp only [Polynomial.legendre_zero, Polynomial.legendre_one, Polynomial.legendre_two,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow]
    ring
  simp_rw [hexp]
  have hfs_int : IntervalIntegrable
      (fun μ₀ : ℝ ↦ fs μ₀ * (Polynomial.legendre ℓ).eval μ₀) volume (-1) 1 :=
    (hfs.mul (Polynomial.legendre ℓ).continuous).intervalIntegrable (-1) 1
  have hp_int (k : ℕ) (c : ℝ) : IntervalIntegrable
      (fun μ₀ : ℝ ↦ c * ((Polynomial.legendre k).eval μ₀ * (Polynomial.legendre ℓ).eval μ₀))
      volume (-1) 1 :=
    (continuous_const.mul ((Polynomial.legendre k).continuous.mul
      (Polynomial.legendre ℓ).continuous)).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_sub hfs_int (((hp_int 0 _).add (hp_int 1 _)).add (hp_int 2 _)),
    intervalIntegral.integral_add ((hp_int 0 _).add (hp_int 1 _)) (hp_int 2 _),
    intervalIntegral.integral_add (hp_int 0 _) (hp_int 1 _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_legendre_mul_eval 0 ℓ, integral_legendre_mul_eval 1 ℓ,
    integral_legendre_mul_eval 2 ℓ]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  interval_cases ℓ
  · simp [phaseLegendreCoeff_def]
    field_simp [hpi]
    ring
  · simp [phaseLegendreCoeff_def]
    field_simp [hpi]
    ring
  · simp [phaseLegendreCoeff_def]
    field_simp [hpi]
    ring

/-- The $0$-th polar moment of `azimuthalAvg (phaseResidual fs) μ'`
vanishes identically for every `μ' ∈ [-1, 1]`. -/
theorem integral_azimuthalAvg_phaseResidual_eq_zero {fs : ℝ → ℝ} (hfs : Continuous fs)
    {μ' : ℝ} (hμ' : μ' ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ μ in (-1 : ℝ)..1, azimuthalAvg (phaseResidual fs) μ' μ = 0 := by
  rw [integral_azimuthalAvg_eq (continuous_phaseResidual hfs) hμ']
  have h0 := integral_phaseResidual_mul_legendre hfs (ℓ := 0) (by omega)
  simp only [Polynomial.legendre_zero, Polynomial.eval_one, mul_one] at h0
  rw [h0, mul_zero]

/-- The $1$-st polar moment of `azimuthalAvg (phaseResidual fs) μ'`
vanishes identically for every `μ' ∈ [-1, 1]`. -/
theorem integral_mul_azimuthalAvg_phaseResidual_eq_zero {fs : ℝ → ℝ} (hfs : Continuous fs)
    {μ' : ℝ} (hμ' : μ' ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ μ in (-1 : ℝ)..1, μ * azimuthalAvg (phaseResidual fs) μ' μ = 0 := by
  rw [integral_mul_azimuthalAvg_eq (continuous_phaseResidual hfs) hμ']
  have h1 := integral_phaseResidual_mul_legendre hfs (ℓ := 1) (by omega)
  simp only [Polynomial.legendre_one, Polynomial.eval_X] at h1
  rw [show ∫ t in (-1 : ℝ)..1, t * phaseResidual fs t =
      ∫ μ₀ in (-1 : ℝ)..1, phaseResidual fs μ₀ * μ₀ from
    intervalIntegral.integral_congr fun t _ ↦ mul_comm t _, h1, mul_zero]

/-- Azimuthal average of the phase function `fs`:
`azimuthalAvg fs μ' μ = (1/2) f_{s,0} + (3/2) f_{s,1} μ μ' +
(5/8) f_{s,2} (3μ² - 1)(3μ'² - 1) + azimuthalAvg (phaseResidual fs) μ' μ`. -/
theorem azimuthalAvg_phaseFunction_eq {fs : ℝ → ℝ} (hfs : Continuous fs)
    {μ' μ : ℝ} (hμ' : μ' ∈ Set.Icc (-1 : ℝ) 1) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    azimuthalAvg fs μ' μ =
      (1 / 2) * phaseLegendreCoeff fs 0 +
      (3 / 2) * phaseLegendreCoeff fs 1 * μ * μ' +
      (5 / 8) * phaseLegendreCoeff fs 2 * (3 * μ ^ 2 - 1) * (3 * μ' ^ 2 - 1) +
      azimuthalAvg (phaseResidual fs) μ' μ := by
  rw [azimuthalAvg_eq_single_integral, azimuthalAvg_eq_single_integral]
  have hexp : ∀ γ' : ℝ, fs (scatteringCos μ μ' 0 γ') =
      ((1 / (4 * π)) * phaseLegendreCoeff fs 0 *
        (Polynomial.legendre 0).eval (scatteringCos μ μ' 0 γ') +
      (3 / (4 * π)) * phaseLegendreCoeff fs 1 *
        (Polynomial.legendre 1).eval (scatteringCos μ μ' 0 γ') +
      (5 / (4 * π)) * phaseLegendreCoeff fs 2 *
        (Polynomial.legendre 2).eval (scatteringCos μ μ' 0 γ')) +
      phaseResidual fs (scatteringCos μ μ' 0 γ') := by
    intro γ'
    rw [phaseExpansion_eq fs]
    simp only [Polynomial.legendre_zero, Polynomial.legendre_one, Polynomial.legendre_two,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow]
    ring
  simp_rw [hexp]
  have hcos_cont : Continuous fun γ' : ℝ ↦ scatteringCos μ μ' 0 γ' := by
    have hfn : (fun γ' : ℝ ↦ scatteringCos μ μ' 0 γ') =
        fun γ' : ℝ ↦ Real.cos (0 - γ') * Real.sqrt ((1 - μ ^ 2) * (1 - μ' ^ 2)) + μ * μ' :=
      funext (scatteringCos_def μ μ' 0)
    rw [hfn]
    exact ((Real.continuous_cos.comp (continuous_const.sub continuous_id)).mul
      continuous_const).add continuous_const
  have hp_int (ℓ : ℕ) (c : ℝ) : IntervalIntegrable
      (fun γ' : ℝ ↦ c * (Polynomial.legendre ℓ).eval (scatteringCos μ μ' 0 γ'))
      volume 0 (2 * π) :=
    (continuous_const.mul ((Polynomial.legendre ℓ).continuous.comp hcos_cont)).intervalIntegrable
      0 (2 * π)
  have hr_int : IntervalIntegrable
      (fun γ' : ℝ ↦ phaseResidual fs (scatteringCos μ μ' 0 γ')) volume 0 (2 * π) :=
    ((continuous_phaseResidual hfs).comp hcos_cont).intervalIntegrable 0 (2 * π)
  have ha_leg (ℓ : ℕ) :
      ∫ γ' in (0 : ℝ)..(2 * π), (Polynomial.legendre ℓ).eval (scatteringCos μ μ' 0 γ') =
        azimuthalAvg (fun t ↦ (Polynomial.legendre ℓ).eval t) μ' μ :=
    (azimuthalAvg_eq_single_integral (fun t ↦ (Polynomial.legendre ℓ).eval t) μ' μ).symm
  rw [intervalIntegral.integral_add (((hp_int 0 _).add (hp_int 1 _)).add (hp_int 2 _)) hr_int,
    intervalIntegral.integral_add ((hp_int 0 _).add (hp_int 1 _)) (hp_int 2 _),
    intervalIntegral.integral_add (hp_int 0 _) (hp_int 1 _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    ha_leg 0, ha_leg 1, ha_leg 2,
    azimuthalAvg_legendre_zero, azimuthalAvg_legendre_one, azimuthalAvg_legendre_two hμ' hμ]
  simp only [Polynomial.legendre_zero, Polynomial.legendre_one, Polynomial.legendre_two,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

end LegendrePhaseExpansion

end Papers.arxiv_2607_03967
