module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Venturotti, Georgios Exarchakis,
   "Notes on Fourier-Bessel wavelets", arXiv:2609.26537 (v1), https://arxiv.org/abs/2609.26537.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26537.Background
public import Papers.arxiv_2609_26537.DiskHarmonics
public import Papers.arxiv_2609_26537.Wavelets
public import PaperLib.Analysis.Fourier.HankelTransform

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fourier-Domain Representation of Fourier-Bessel Wavelets

This module formalizes Section 5 (Fourier-Domain Representation) of *Notes on Fourier-Bessel
wavelets* (`arXiv:2609.26537v1`) by Marcel Venturotti and Georgios Exarchakis, in Lean with
standard axioms.

## Main declarations

* `fourierTransform2D`, `fourierTransform2D_def`, `fourierTransform2D_eq_fourierPhys2D`:
  two-dimensional angular-frequency Fourier transform convention on `EuclideanSpace ℝ (Fin 2)` and
  its equivalence with `MeasureTheory.fourierPhys2D`.
* `inner_polarVec2D_eq`: polar inner-product identity `k_x x + k_y y = q \rho \cos(\varphi - \phi)`.
* `angularFourierBesselIntegral`: evaluation of the angular Fourier-Bessel integral
  `\int_0^{2\pi} e^{i m \varphi} e^{-i q \rho \cos(\varphi - \phi)}\,\mathrm{d}\varphi =
  2\pi (-i)^m e^{i m \phi} J_m(q\rho)`.
* `fourierWavelet_eq`: closed-form 2D Fourier representation of the spatial Fourier-Bessel wavelet
  `spatialWavelet m k \sigma K N` at polar frequency `(q, \phi)` for `m = 0` or `K = 0`.
* `fourierWavelet_zeroMean_eq`, `fourierWavelet_angular_shift`: specialization to the zero-mean
  correction `K = zeroMeanConst m k \sigma` exhibiting angular-radial separation and angular phase
  equivariance under `\phi \mapsto \phi + \delta`.
* `fourierWaveletUnscaledRHS`, `fourierWaveletUnscaledRHS_def`,
  `fourierWavelet_eq_two_pi_mul_unscaled`, `exists_counterexample_fourierWavelet_unscaled`:
  comparison with the unscaled expression omitting the `2\pi` prefactor and an explicit
  counterexample at `(m, k, \sigma, K, N, q, \phi) = (1, 1, 1, 0, 1, \lambda_{1,1}, 0)`.

## Source correspondence

From `fourer-bessel-wavelets.tex` (Section 5):
* `\label{eq:fourier-convention-2d}` and polar inner product (lines 1338–1353):
  `fourierTransform2D`, `fourierTransform2D_def`, `fourierTransform2D_eq_fourierPhys2D`,
  `inner_polarVec2D_eq`.
* `\label{lem:angular-integral}`: `angularFourierBesselIntegral`.
* `\label{thm:fourier-wavelet}`: `fourierWavelet_eq` (with the
  `2\pi` prefactor restored), `fourierWaveletUnscaledRHS`, `fourierWavelet_eq_two_pi_mul_unscaled`,
  `exists_counterexample_fourierWavelet_unscaled`.
* `\label{rem:fourier-separation}`: `fourierWavelet_zeroMean_eq`, `fourierWavelet_angular_shift`.

## Formalization Notes

* In `fourer-bessel-wavelets.tex` (`arXiv:2609.26537v1`),
  `\label{eq:fourier-convention-2d}` defines the 2D Fourier transform with unit measure
  `\int_{\mathbb{R}^2} f(x,y) e^{-i(k_x x + k_y y)}\,\mathrm{d}x\,\mathrm{d}y`, and
  `\label{lem:angular-integral}` evaluates the angular integral as
  `2\pi (-i)^m e^{i m \phi} J_m(q\rho)`. When substituting `\label{lem:angular-integral}` into the
  polar 2D integral in the proof of `\label{thm:fourier-wavelet}` (line 1415), the `2\pi` factor was
  omitted, so `\label{eq:fourier-wavelet}` omits `2\pi` on the right-hand side. The true 2D
  Fourier transform equals `2\pi` times the expression printed in `\label{eq:fourier-wavelet}`
  (`fourierWavelet_eq_two_pi_mul_unscaled`), and `exists_counterexample_fourierWavelet_unscaled`
  exhibits a concrete witness where the unscaled formula differs from the 2D Fourier transform.
* In addition, for `m \ne 0`, the zero-mean constant satisfies `K_{m,k} = 0`, and the radial
  correction integral `\int_0^\infty e^{-\rho^2/(2\sigma^2)} J_m(q\rho)\rho\,\mathrm{d}\rho`
  equals `\sigma^2 e^{-\sigma^2 q^2 / 2}` specifically at `m = 0` (for `m \ne 0`, e.g. `m = 1` at
  `q = 0`, the integral vanishes whereas `\sigma^2 e^{-\sigma^2 q^2 / 2} = \sigma^2 \ne 0`), so
  `m = 0 \lor K = 0` is included in `fourierWavelet_eq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Real Topology

namespace Papers.arxiv_2609_26537

/-! ### 2D Fourier Transform Convention and Angular Integral -/

/-- Two-dimensional angular-frequency Fourier transform on `EuclideanSpace ℝ (Fin 2)`:
`\hat{f}(\xi) = \int_{\mathbb{R}^2} f(x) e^{-i \langle \xi, x \rangle}\,\mathrm{d}x`. -/
def fourierTransform2D (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  fourierTransformD f ξ

/-- Unfolding formula for `fourierTransform2D`. -/
theorem fourierTransform2D_def (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierTransform2D f ξ = fourierTransformD f ξ := rfl

/-- Equivalence between `fourierTransform2D` and `MeasureTheory.fourierPhys2D`. -/
theorem fourierTransform2D_eq_fourierPhys2D (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierTransform2D f ξ = MeasureTheory.fourierPhys2D f ξ := by
  rw [fourierTransform2D_def, fourierTransformD_def, MeasureTheory.fourierPhys2D_def]
  congr 1 with x
  rw [real_inner_comm, mul_comm]

/-- Euclidean inner product in polar coordinates:
`\langle (q \cos \phi, q \sin \phi), (\rho \cos \varphi, \rho \sin \varphi) \rangle =
q \rho \cos(\varphi - \phi)`. -/
theorem inner_polarVec2D_eq (q ϕ ρ φ : ℝ) :
    ⟪MeasureTheory.polarVec2D q ϕ, MeasureTheory.polarVec2D ρ φ⟫_ℝ =
      q * ρ * Real.cos (φ - ϕ) := by
  rw [MeasureTheory.inner_polarVec2D, ← Real.cos_neg, neg_sub]

/-- Angular Fourier-Bessel integral on `[0, 2\pi]`:
`\int_0^{2\pi} e^{i m \varphi} e^{-i q \rho \cos(\varphi - \phi)}\,\mathrm{d}\varphi =
2\pi (-i)^m e^{i m \phi} J_m(q\rho)`. -/
theorem angularFourierBesselIntegral (m : ℤ) (q ρ ϕ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * π),
        Complex.exp (Complex.I * m * φ) *
          Complex.exp (-Complex.I * (q * ρ * Real.cos (φ - ϕ))) =
      2 * (π : ℂ) * (-Complex.I) ^ m * Complex.exp (Complex.I * m * ϕ) *
        (Real.besselJ m (q * ρ) : ℂ) := by
  have h := Complex.integral_exp_angular_sub_besselJ_zero_two_pi m ϕ ((q * ρ : ℝ) : ℂ)
  rw [← Real.ofReal_besselJ_intCast] at h
  refine (intervalIntegral.integral_congr fun φ _ ↦ ?_).trans h
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ### Closed-Form Fourier Representation of Spatial Fourier-Bessel Wavelets -/

private lemma integrableOn_gaussian_radius {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-r ^ 2 / (2 * σ ^ 2)) * r) (Set.Ioi 0) volume := by
  have hderiv : ∀ r : ℝ,
      HasDerivAt (fun t : ℝ ↦ -σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)))
        (Real.exp (-r ^ 2 / (2 * σ ^ 2)) * r) r := fun r ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * σ ^ 2)) (-r / σ ^ 2) r := by
      convert ((hasDerivAt_pow 2 r).neg.div_const (2 * σ ^ 2)).congr_deriv ?_ using 1
      field_simp [hσ.ne']
      ring
    convert (h1.exp.const_mul (-σ ^ 2)).congr_deriv ?_ using 1
    field_simp [hσ.ne']
  have htend :
      Tendsto (fun r : ℝ ↦ -σ ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun r : ℝ ↦ r ^ 2 / (2 * σ ^ 2)) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)
    have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-r ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) := by
      refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpow)).congr
        fun r ↦ ?_
      simp [neg_div]
    simpa using hexp.const_mul (-σ ^ 2)
  exact integrableOn_Ioi_deriv_of_nonneg (hderiv 0).continuousAt.continuousWithinAt
    (fun r _ ↦ hderiv r) (fun _ hr ↦ mul_nonneg (Real.exp_pos _).le (le_of_lt hr)) htend

private lemma radial_besselJ_mul_besselJ_integral (m : ℤ) {σ lam q : ℝ}
    (hσ : 0 < σ) (hlam : 0 ≤ lam) (hq : 0 ≤ q) :
    ∫ r in Set.Ioi (0 : ℝ),
        Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.besselJ m (lam * r) *
          Real.besselJ m (q * r) * r =
      σ ^ 2 * Real.exp (-σ ^ 2 / 2 * (lam ^ 2 + q ^ 2)) *
        Real.besselI m (σ ^ 2 * lam * q) := by
  set t : ℝ := (Real.sqrt 2 * σ)⁻¹
  have ht : 0 < t := by positivity
  have ht2 : t ^ 2 = (2 * σ ^ 2)⁻¹ := by
    dsimp only [t]
    rw [inv_pow, mul_pow, Real.sq_sqrt zero_le_two]
  have h := weber_second_integral m ht hlam hq
  have heq1 : ∀ r : ℝ, -t ^ 2 * r ^ 2 = -r ^ 2 / (2 * σ ^ 2) := fun r ↦ by
    rw [ht2]
    ring
  have heq2 : (2 * t ^ 2)⁻¹ = σ ^ 2 := by
    rw [ht2]
    field_simp [hσ.ne']
  have heq3 : -(lam ^ 2 + q ^ 2) / (4 * t ^ 2) = -σ ^ 2 / 2 * (lam ^ 2 + q ^ 2) := by
    rw [ht2]
    field_simp [hσ.ne']
    ring
  have heq4 : lam * q / (2 * t ^ 2) = σ ^ 2 * lam * q := by
    rw [ht2]
    field_simp [hσ.ne']
  simp_rw [heq1] at h
  rwa [heq2, heq3, heq4] at h

private lemma radial_besselJ_zero_integral {σ q : ℝ} (hσ : 0 < σ) (hq : 0 ≤ q) :
    ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.besselJ 0 (q * r) * r =
      σ ^ 2 * Real.exp (-σ ^ 2 * q ^ 2 / 2) := by
  set t : ℝ := (Real.sqrt 2 * σ)⁻¹
  have ht : 0 < t := by positivity
  have ht2 : t ^ 2 = (2 * σ ^ 2)⁻¹ := by
    dsimp only [t]
    rw [inv_pow, mul_pow, Real.sq_sqrt zero_le_two]
  have h := weber_first_integral ht hq
  have heq1 : ∀ r : ℝ, -t ^ 2 * r ^ 2 = -r ^ 2 / (2 * σ ^ 2) := fun r ↦ by
    rw [ht2]
    ring
  have heq2 : (2 * t ^ 2)⁻¹ = σ ^ 2 := by
    rw [ht2]
    field_simp [hσ.ne']
  have heq3 : -q ^ 2 / (4 * t ^ 2) = -σ ^ 2 * q ^ 2 / 2 := by
    rw [ht2]
    field_simp [hσ.ne']
    ring
  simp_rw [heq1] at h
  rwa [heq2, heq3] at h

/-- Closed-form 2D Fourier representation of `spatialWavelet m k \sigma K N` at polar frequency
`(q, \phi)` for `0 < \sigma`, `0 \le q`, and `m = 0 \lor K = 0`. -/
theorem fourierWavelet_eq (m : ℤ) (k : ℕ) {σ : ℝ} (hσ : 0 < σ) {K : ℂ}
    (hmK : m = 0 ∨ K = 0) (N : ℝ) {q : ℝ} (hq : 0 ≤ q) (ϕ : ℝ) :
    fourierTransform2D (spatialWavelet m k σ K N) (MeasureTheory.polarVec2D q ϕ) =
      2 * (π : ℂ) * (-Complex.I) ^ m * Complex.exp (Complex.I * m * ϕ) * (N : ℂ) *
        ((σ ^ 2 : ℂ) *
          Complex.exp (-(σ ^ 2 : ℂ) / 2 *
            ((neumannEigenvalue m k : ℂ) ^ 2 + (q : ℂ) ^ 2)) *
          (Real.besselI m (σ ^ 2 * neumannEigenvalue m k * q) : ℂ) -
          K * (σ ^ 2 : ℂ) * Complex.exp (-(σ ^ 2 : ℂ) * (q : ℂ) ^ 2 / 2)) := by
  set lam : ℝ := neumannEigenvalue m k
  have hlam : 0 ≤ lam := (Real.besselJDerivNatZero_pos m.natAbs (k - 1)).le
  set g : ℝ → ℂ := fun r ↦
    (N : ℂ) * (Real.exp (-r ^ 2 / (2 * σ ^ 2)) : ℝ) *
      ((Real.besselJ m (lam * r) : ℂ) - K)
  have hW : ∀ r > 0, ∀ φ,
      spatialWavelet m k σ K N (MeasureTheory.polarVec2D r φ) =
        g r * Complex.exp (Complex.I * m * φ) := fun r hr φ ↦ by
    rw [MeasureTheory.polarVec2D_def]
    exact spatialWavelet_polar m k σ K N hr φ
  have hfour := MeasureTheory.fourierPhys2D_angularMode hW
    (integrable_spatialWavelet m k hσ K N) q ϕ
  rw [← fourierTransform2D_eq_fourierPhys2D] at hfour
  set f₀ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / (2 * σ ^ 2)) * r
  set f₁ : ℝ → ℝ := fun r ↦
    Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.besselJ m (lam * r) * Real.besselJ m (q * r) * r
  set f₂ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.besselJ m (q * r) * r
  have hf₀_int : IntegrableOn f₀ (Set.Ioi 0) volume := integrableOn_gaussian_radius hσ
  have hexp_cont : Continuous (fun r : ℝ ↦ Real.exp (-r ^ 2 / (2 * σ ^ 2))) := by fun_prop
  have hJlam_cont : Continuous (fun r : ℝ ↦ Real.besselJ m (lam * r)) :=
    (Real.continuous_besselJ_int m).comp (continuous_const.mul continuous_id)
  have hJq_cont : Continuous (fun r : ℝ ↦ Real.besselJ m (q * r)) :=
    (Real.continuous_besselJ_int m).comp (continuous_const.mul continuous_id)
  have hf₁_int : IntegrableOn f₁ (Set.Ioi 0) volume := by
    refine Integrable.mono' hf₀_int
      (((hexp_cont.mul hJlam_cont).mul hJq_cont).mul continuous_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    dsimp only [f₁, f₀]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos hr0]
    have h1 : |Real.besselJ m (lam * r)| ≤ 1 := Real.abs_besselJ_int_le_one m (lam * r)
    have h2 : |Real.besselJ m (q * r)| ≤ 1 := Real.abs_besselJ_int_le_one m (q * r)
    calc Real.exp (-r ^ 2 / (2 * σ ^ 2)) * |Real.besselJ m (lam * r)| *
          |Real.besselJ m (q * r)| * r
        ≤ Real.exp (-r ^ 2 / (2 * σ ^ 2)) * 1 * 1 * r := by gcongr
      _ = Real.exp (-r ^ 2 / (2 * σ ^ 2)) * r := by ring
  have hf₂_int : IntegrableOn f₂ (Set.Ioi 0) volume := by
    refine Integrable.mono' hf₀_int
      ((hexp_cont.mul hJq_cont).mul continuous_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    dsimp only [f₂, f₀]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hr0,
      mul_right_comm]
    exact mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le hr0.le)
      (Real.abs_besselJ_int_le_one m (q * r))
  have hf₁_c : IntegrableOn (fun r : ℝ ↦ (f₁ r : ℂ)) (Set.Ioi 0) volume :=
    Complex.ofRealCLM.integrable_comp hf₁_int
  have hf₂_c : IntegrableOn (fun r : ℝ ↦ K * (f₂ r : ℂ)) (Set.Ioi 0) volume :=
    (Complex.ofRealCLM.integrable_comp hf₂_int).const_mul K
  have hhankel :
      MeasureTheory.hankelTransform m g q =
        (N : ℂ) * (((∫ r in Set.Ioi (0 : ℝ), f₁ r : ℝ) : ℂ) -
          K * ((∫ r in Set.Ioi (0 : ℝ), f₂ r : ℝ) : ℂ)) := by
    rw [MeasureTheory.hankelTransform_def]
    have hfun : (fun r : ℝ ↦ g r * (Real.besselJ m (r * q) : ℂ) * (r : ℂ)) =
        fun r : ℝ ↦ (N : ℂ) * ((f₁ r : ℂ) - K * (f₂ r : ℂ)) := by
      ext r
      dsimp only [g, f₁, f₂]
      rw [mul_comm r q]
      push_cast
      ring
    have h1 : (∫ r in Set.Ioi (0 : ℝ), (f₁ r : ℂ)) =
        ((∫ r in Set.Ioi (0 : ℝ), f₁ r : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hf₁_int
    have h2 : (∫ r in Set.Ioi (0 : ℝ), (f₂ r : ℂ)) =
        ((∫ r in Set.Ioi (0 : ℝ), f₂ r : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hf₂_int
    rw [hfun, integral_const_mul, integral_sub hf₁_c hf₂_c, integral_const_mul, h1, h2]
  have hf₁_val :
      ((∫ r in Set.Ioi (0 : ℝ), f₁ r : ℝ) : ℂ) =
        (σ ^ 2 : ℂ) *
          Complex.exp (-(σ ^ 2 : ℂ) / 2 * ((lam : ℂ) ^ 2 + (q : ℂ) ^ 2)) *
          (Real.besselI m (σ ^ 2 * lam * q) : ℂ) := by
    dsimp only [f₁]
    rw [radial_besselJ_mul_besselJ_integral m hσ hlam hq]
    push_cast
    ring
  have hcorr_val :
      K * ((∫ r in Set.Ioi (0 : ℝ), f₂ r : ℝ) : ℂ) =
        K * (σ ^ 2 : ℂ) * Complex.exp (-(σ ^ 2 : ℂ) * (q : ℂ) ^ 2 / 2) := by
    rcases hmK with rfl | rfl
    · have hf₂_zero :
          ∫ r in Set.Ioi (0 : ℝ), f₂ r = σ ^ 2 * Real.exp (-σ ^ 2 * q ^ 2 / 2) := by
        simpa [f₂] using radial_besselJ_zero_integral hσ hq
      rw [hf₂_zero]
      push_cast
      ring
    · simp
  rw [hfour, hhankel, hf₁_val, hcorr_val]
  ring

/-- Closed-form 2D Fourier representation of the zero-mean Fourier-Bessel wavelet
`spatialWavelet m k \sigma (zeroMeanConst m k \sigma) N`, explicitly exhibiting the separation
into the angular factor `(-i)^m e^{i m \phi}`, normalization `N`, and radial response. -/
theorem fourierWavelet_zeroMean_eq (m : ℤ) (k : ℕ) {σ : ℝ} (hσ : 0 < σ) (N : ℝ)
    {q : ℝ} (hq : 0 ≤ q) (ϕ : ℝ) :
    fourierTransform2D (spatialWavelet m k σ (zeroMeanConst m k σ) N)
        (MeasureTheory.polarVec2D q ϕ) =
      (-Complex.I) ^ m * Complex.exp (Complex.I * m * ϕ) * (N : ℂ) *
        (2 * (π : ℂ) *
          ((σ ^ 2 : ℂ) *
            Complex.exp (-(σ ^ 2 : ℂ) / 2 *
              ((neumannEigenvalue m k : ℂ) ^ 2 + (q : ℂ) ^ 2)) *
            (Real.besselI m (σ ^ 2 * neumannEigenvalue m k * q) : ℂ) -
            (zeroMeanConst m k σ : ℂ) * (σ ^ 2 : ℂ) *
              Complex.exp (-(σ ^ 2 : ℂ) * (q : ℂ) ^ 2 / 2))) := by
  have hmK : m = 0 ∨ (zeroMeanConst m k σ : ℂ) = 0 := by
    by_cases hm : m = 0
    · exact Or.inl hm
    · exact Or.inr (by simp [zeroMeanConst_of_ne_zero hm])
  rw [fourierWavelet_eq m k hσ hmK N hq ϕ]
  ring

/-- Angular phase equivariance of the zero-mean Fourier-Bessel wavelet under
`\phi \mapsto \phi + \delta`. -/
theorem fourierWavelet_angular_shift (m : ℤ) (k : ℕ) {σ : ℝ} (hσ : 0 < σ) (N : ℝ)
    {q : ℝ} (hq : 0 ≤ q) (ϕ δ : ℝ) :
    fourierTransform2D (spatialWavelet m k σ (zeroMeanConst m k σ) N)
        (MeasureTheory.polarVec2D q (ϕ + δ)) =
      Complex.exp (Complex.I * m * δ) *
        fourierTransform2D (spatialWavelet m k σ (zeroMeanConst m k σ) N)
          (MeasureTheory.polarVec2D q ϕ) := by
  rw [fourierWavelet_zeroMean_eq m k hσ N hq (ϕ + δ),
    fourierWavelet_zeroMean_eq m k hσ N hq ϕ]
  have hexp : Complex.exp (Complex.I * m * ((ϕ + δ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * m * δ) * Complex.exp (Complex.I * m * ϕ) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

/-! ### Comparison with the Unscaled Formula -/

/-- Unscaled right-hand side omitting the `2\pi` factor. -/
def fourierWaveletUnscaledRHS (m : ℤ) (k : ℕ) (σ : ℝ) (K : ℂ) (N q ϕ : ℝ) : ℂ :=
  (-Complex.I) ^ m * Complex.exp (Complex.I * m * ϕ) * (N : ℂ) *
    ((σ ^ 2 : ℂ) *
      Complex.exp (-(σ ^ 2 : ℂ) / 2 *
        ((neumannEigenvalue m k : ℂ) ^ 2 + (q : ℂ) ^ 2)) *
      (Real.besselI m (σ ^ 2 * neumannEigenvalue m k * q) : ℂ) -
      K * (σ ^ 2 : ℂ) * Complex.exp (-(σ ^ 2 : ℂ) * (q : ℂ) ^ 2 / 2))

/-- Unfolding formula for `fourierWaveletUnscaledRHS`. -/
theorem fourierWaveletUnscaledRHS_def (m : ℤ) (k : ℕ) (σ : ℝ) (K : ℂ) (N q ϕ : ℝ) :
    fourierWaveletUnscaledRHS m k σ K N q ϕ =
      (-Complex.I) ^ m * Complex.exp (Complex.I * m * ϕ) * (N : ℂ) *
        ((σ ^ 2 : ℂ) *
          Complex.exp (-(σ ^ 2 : ℂ) / 2 *
            ((neumannEigenvalue m k : ℂ) ^ 2 + (q : ℂ) ^ 2)) *
          (Real.besselI m (σ ^ 2 * neumannEigenvalue m k * q) : ℂ) -
          K * (σ ^ 2 : ℂ) * Complex.exp (-(σ ^ 2 : ℂ) * (q : ℂ) ^ 2 / 2)) := rfl

/-- Exact `2\pi` scaling relation between `fourierTransform2D (spatialWavelet m k \sigma K N)` and
`fourierWaveletUnscaledRHS m k \sigma K N q \phi`. -/
theorem fourierWavelet_eq_two_pi_mul_unscaled (m : ℤ) (k : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {K : ℂ} (hmK : m = 0 ∨ K = 0) (N : ℝ) {q : ℝ} (hq : 0 ≤ q) (ϕ : ℝ) :
    fourierTransform2D (spatialWavelet m k σ K N) (MeasureTheory.polarVec2D q ϕ) =
      2 * (π : ℂ) * fourierWaveletUnscaledRHS m k σ K N q ϕ := by
  rw [fourierWavelet_eq m k hσ hmK N hq ϕ, fourierWaveletUnscaledRHS_def]
  ring

/-- Counterexample showing that the unscaled formula without `2\pi` differs from the 2D Fourier
transform of `spatialWavelet`, witnessed at
`(m, k, \sigma, K, N, q, \phi) = (1, 1, 1, 0, 1, \lambda_{1,1}, 0)`. -/
theorem exists_counterexample_fourierWavelet_unscaled :
    ∃ (m : ℤ) (k : ℕ) (σ : ℝ) (K : ℂ) (N q ϕ : ℝ),
      1 ≤ k ∧ 0 < σ ∧ (m = 0 ∨ K = 0) ∧ N ≠ 0 ∧ 0 < q ∧
        fourierTransform2D (spatialWavelet m k σ K N) (MeasureTheory.polarVec2D q ϕ) ≠
          fourierWaveletUnscaledRHS m k σ K N q ϕ := by
  set q₀ : ℝ := neumannEigenvalue 1 1
  have hq₀ : 0 < q₀ := neumannEigenvalue_pos 1 le_rfl
  refine ⟨1, 1, 1, 0, 1, q₀, 0, le_rfl, zero_lt_one, Or.inr rfl, one_ne_zero, hq₀, ?_⟩
  rw [fourierWavelet_eq_two_pi_mul_unscaled 1 1 zero_lt_one (Or.inr rfl) 1 hq₀.le 0]
  set u : ℂ := fourierWaveletUnscaledRHS 1 1 1 0 1 q₀ 0
  intro heq
  have hu_ne : u ≠ 0 := by
    have hpos : 0 < Real.besselI (1 : ℝ) (neumannEigenvalue 1 1 * q₀) :=
      Real.besselI_pos (by norm_num) (mul_pos hq₀ hq₀)
    simp [u, fourierWaveletUnscaledRHS, Complex.I_ne_zero, Complex.exp_ne_zero, hpos.ne']
  have hpi_eq : (2 * (π : ℂ)) = 1 := by
    apply mul_right_cancel₀ hu_ne
    simpa [one_mul] using heq
  have hre : (2 * (π : ℂ)).re = (1 : ℂ).re := congrArg Complex.re hpi_eq
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  norm_num at hre
  linarith

end Papers.arxiv_2609_26537

end
