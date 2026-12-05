module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey A. Ponomarenko, Morteza Hajati,
   "Wigner picture of partially coherent accelerating beams", arXiv:2601.11416 (v1),
   https://arxiv.org/abs/2601.11416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11416.FinitePowerWigner

import PaperLib.Analysis.SpecialFunctions.AiryWigner
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian-Noise Accelerating Beams: Exact WDF, Coherent Limit, and Shear (Eqs. 20–21)

This module formalizes the Gaussian energy spectrum of noise (Eq. 20), the closed-form
Gaussian-noise accelerating Wigner distribution function (Eq. 21), the coherent limit
$\xi_c \to \infty$ ($p(\varepsilon) \to \delta(\varepsilon)$), and parabolic phase-space
acceleration with uniform momentum drift from S. A. Ponomarenko and M. Hajati,
*Wigner picture of partially coherent accelerating beams*, `arXiv:2601.11416v1`.

## Main declarations

* `Papers.arxiv_2601_11416.gaussianNoiseSpectrum`,
  `Papers.arxiv_2601_11416.integral_gaussianNoiseSpectrum`,
  `Papers.arxiv_2601_11416.integral_sq_mul_gaussianNoiseSpectrum`: Gaussian noise spectrum
  $p(\varepsilon) = \sqrt{\xi_c/\pi}\,e^{-\xi_c\varepsilon^2}$ (Eq. 20), unit normalization,
  and variance $1/(2\xi_c)$.
* `Papers.arxiv_2601_11416.gaussianIdealWigner`,
  `Papers.arxiv_2601_11416.gaussianBeamWigner`,
  `Papers.arxiv_2601_11416.accelWigner_gaussianNoiseSpectrum_eq`,
  `Papers.arxiv_2601_11416.wdf_accelCSD_gaussianNoiseSpectrum_eq`: exact closed-form Gaussian
  accelerating WDF (Eq. 21) derived from `accelWigner` and `wdfOfCSD`.
* `Papers.arxiv_2601_11416.tendsto_integral_gaussianNoiseSpectrum_mul_atTop`,
  `Papers.arxiv_2601_11416.tendsto_gaussianIdealWigner_atTop`,
  `Papers.arxiv_2601_11416.tendsto_gaussianBeamWigner_atTop`: coherent limit
  $\xi_c \to \infty$ ($p(\varepsilon) \to \delta(\varepsilon)$).
* `Papers.arxiv_2601_11416.gaussianIdealWigner_parabolic_shift`,
  `Papers.arxiv_2601_11416.gaussianIdealWigner_shear`,
  `Papers.arxiv_2601_11416.gaussianBeamWigner_shear`: parabolic physical-space acceleration
  combined with uniform momentum drift and phase-space shear evolution.

## Source correspondence

* `Wigner_picture_of_partially_coherent_accelerating_beams.tex`:
  - Eq. (20) (, line 145): `gaussianNoiseSpectrum`,
    `integral_gaussianNoiseSpectrum`, `tendsto_integral_gaussianNoiseSpectrum_mul_atTop`.
  - Eq. (21) (, lines 149–155): `gaussianIdealWigner`, `gaussianBeamWigner`,
    `accelWigner_gaussianNoiseSpectrum_eq`, `wdf_accelCSD_gaussianNoiseSpectrum_eq`,
    `gaussianIdealWigner_parabolic_shift`, `gaussianBeamWigner_shear`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Eqs. 4, 8, and 14; Eq. 21 uses
`\propto` and has exact
prefactor $2^{1/3}$).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2601_11416

/-! ### 1. Gaussian Energy Spectrum of Noise (Eq. 20) and Moments -/

/-- Gaussian energy spectrum of noise `p(ε) = √(ξc / π) * exp(-ξc * ε²)` (Eq. 20). -/
def gaussianNoiseSpectrum (ξc ε : ℝ) : ℝ :=
  Real.sqrt (ξc / Real.pi) * Real.exp (-ξc * ε ^ 2)

theorem gaussianNoiseSpectrum_def (ξc ε : ℝ) :
    gaussianNoiseSpectrum ξc ε = Real.sqrt (ξc / Real.pi) * Real.exp (-ξc * ε ^ 2) := by
  rfl

theorem gaussianNoiseSpectrum_pos {ξc : ℝ} (hξ : 0 < ξc) (ε : ℝ) :
    0 < gaussianNoiseSpectrum ξc ε := by
  rw [gaussianNoiseSpectrum_def]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hξ Real.pi_pos)) (Real.exp_pos _)

theorem gaussianNoiseSpectrum_nonneg {ξc : ℝ} (hξ : 0 < ξc) (ε : ℝ) :
    0 ≤ gaussianNoiseSpectrum ξc ε :=
  (gaussianNoiseSpectrum_pos hξ ε).le

@[fun_prop]
theorem continuous_gaussianNoiseSpectrum (ξc : ℝ) :
    Continuous (gaussianNoiseSpectrum ξc) := by
  unfold gaussianNoiseSpectrum
  fun_prop

theorem integrable_gaussianNoiseSpectrum {ξc : ℝ} (hξ : 0 < ξc) :
    Integrable (gaussianNoiseSpectrum ξc) := by
  unfold gaussianNoiseSpectrum
  exact (integrable_exp_neg_mul_sq hξ).const_mul _

theorem integrable_mul_gaussianNoiseSpectrum {ξc : ℝ} (hξ : 0 < ξc) :
    Integrable (fun ε : ℝ ↦ ε * gaussianNoiseSpectrum ξc ε) := by
  have h := (integrable_mul_exp_neg_mul_sq hξ).const_mul (Real.sqrt (ξc / Real.pi))
  refine h.congr (Eventually.of_forall fun ε ↦ ?_)
  dsimp only
  rw [gaussianNoiseSpectrum_def]
  ring

/-- Unit normalization of the Gaussian noise spectrum for all `ξc > 0`: `∫ p(ε) dε = 1`. -/
theorem integral_gaussianNoiseSpectrum {ξc : ℝ} (hξ : 0 < ξc) :
    ∫ ε : ℝ, gaussianNoiseSpectrum ξc ε = 1 := by
  simp_rw [gaussianNoiseSpectrum_def]
  rw [integral_const_mul, integral_gaussian,
    ← Real.sqrt_mul (div_nonneg hξ.le Real.pi_pos.le)]
  have h1 : (ξc / Real.pi) * (Real.pi / ξc) = 1 := by
    field_simp [hξ.ne', Real.pi_ne_zero]
  rw [h1, Real.sqrt_one]

/-- Integrability of the second moment `ε² * p(ε)` of the Gaussian noise spectrum. -/
theorem integrable_sq_mul_gaussianNoiseSpectrum {ξc : ℝ} (hξ : 0 < ξc) :
    Integrable (fun ε : ℝ ↦ ε ^ 2 * gaussianNoiseSpectrum ξc ε) := by
  let K : ℝ := Real.sqrt (ξc / Real.pi) * (2 / ξc)
  refine ((integrable_exp_neg_mul_sq (half_pos hξ)).const_mul K).mono'
    ((by fun_prop : Continuous fun ε : ℝ ↦
      ε ^ 2 * gaussianNoiseSpectrum ξc ε).aestronglyMeasurable)
    (Eventually.of_forall fun ε ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ε),
    abs_of_nonneg (gaussianNoiseSpectrum_nonneg hξ ε), gaussianNoiseSpectrum_def]
  have hexp : (ξc / 2) * ε ^ 2 ≤ Real.exp ((ξc / 2) * ε ^ 2) := by
    linarith [Real.add_one_le_exp ((ξc / 2) * ε ^ 2)]
  have hsq : ε ^ 2 ≤ (2 / ξc) * Real.exp ((ξc / 2) * ε ^ 2) := by
    calc ε ^ 2 = (2 / ξc) * ((ξc / 2) * ε ^ 2) := by field_simp [hξ.ne']
      _ ≤ (2 / ξc) * Real.exp ((ξc / 2) * ε ^ 2) := by gcongr
  calc ε ^ 2 * (Real.sqrt (ξc / Real.pi) * Real.exp (-ξc * ε ^ 2))
      ≤ ((2 / ξc) * Real.exp ((ξc / 2) * ε ^ 2)) *
          (Real.sqrt (ξc / Real.pi) * Real.exp (-ξc * ε ^ 2)) := by gcongr
    _ = K * (Real.exp ((ξc / 2) * ε ^ 2) * Real.exp (-ξc * ε ^ 2)) := by
        dsimp only [K]; ring
    _ = K * Real.exp (-(ξc / 2) * ε ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring

private lemma tendsto_abs_mul_exp_neg_mul_sq_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ ↦ R * Real.exp (-a * R ^ 2)) atTop (𝓝 0) := by
  let M : ℝ := max 1 (2 / a)
  have hM_pos : 0 < M := by positivity
  have hlim : Tendsto (fun R : ℝ ↦ M * Real.exp (-(a / 2) * R ^ 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ ↦ Real.exp (-(a / 2) * R ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg (neg_lt_zero.mpr
          (half_pos ha)))
    simpa using h0.const_mul M
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hR, abs_of_pos (Real.exp_pos _)]
  have hR_le : R ≤ 1 + R ^ 2 := by nlinarith [sq_nonneg (R - 1)]
  have hexp : 1 + (a / 2) * R ^ 2 ≤ Real.exp ((a / 2) * R ^ 2) := by
    linarith [Real.add_one_le_exp ((a / 2) * R ^ 2)]
  have hMR : R ≤ M * Real.exp ((a / 2) * R ^ 2) := by
    calc R ≤ 1 + R ^ 2 := hR_le
      _ = 1 * 1 + (2 / a) * ((a / 2) * R ^ 2) := by field_simp [ha.ne']
      _ ≤ M * 1 + M * ((a / 2) * R ^ 2) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = M * (1 + (a / 2) * R ^ 2) := by ring
      _ ≤ M * Real.exp ((a / 2) * R ^ 2) := by gcongr
  calc R * Real.exp (-a * R ^ 2)
      ≤ (M * Real.exp ((a / 2) * R ^ 2)) * Real.exp (-a * R ^ 2) := by gcongr
    _ = M * (Real.exp ((a / 2) * R ^ 2) * Real.exp (-a * R ^ 2)) := by ring
    _ = M * Real.exp (-(a / 2) * R ^ 2) := by rw [← Real.exp_add]; congr 2; ring

/-- Exact variance of the Gaussian noise spectrum for `ξc > 0`: `∫ ε² p(ε) dε = 1 / (2 ξc)`. -/
theorem integral_sq_mul_gaussianNoiseSpectrum {ξc : ℝ} (hξ : 0 < ξc) :
    ∫ ε : ℝ, ε ^ 2 * gaussianNoiseSpectrum ξc ε = 1 / (2 * ξc) := by
  let v : ℝ → ℝ := fun ε ↦ -(1 / (2 * ξc)) * Real.exp (-ξc * ε ^ 2)
  have hv_deriv (ε : ℝ) : HasDerivAt v (ε * Real.exp (-ξc * ε ^ 2)) ε := by
    have ha : HasDerivAt (fun t : ℝ ↦ -ξc * t ^ 2) (-2 * ξc * ε) ε := by
      simpa using ((hasDerivAt_pow 2 ε).const_mul (-ξc)).congr_deriv (by ring)
    refine (ha.exp.const_mul (-(1 / (2 * ξc)))).congr_deriv ?_
    field_simp [hξ.ne']
  have hibp (R : ℝ) :
      ∫ ε in (-R)..R, ε ^ 2 * Real.exp (-ξc * ε ^ 2) =
        -(R / ξc) * Real.exp (-ξc * R ^ 2) +
          (1 / (2 * ξc)) * ∫ ε in (-R)..R, Real.exp (-ξc * ε ^ 2) := by
    have hmul : (fun ε : ℝ ↦ ε ^ 2 * Real.exp (-ξc * ε ^ 2)) =
        fun ε : ℝ ↦ ε * (ε * Real.exp (-ξc * ε ^ 2)) := by
      ext ε; ring
    rw [hmul]
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R)
      (u := id) (u' := fun _ ↦ 1) (v := v) (v' := fun ε ↦ ε * Real.exp (-ξc * ε ^ 2))
      (fun ε _ ↦ hasDerivAt_id ε) (fun ε _ ↦ hv_deriv ε)
      (continuous_const.intervalIntegrable (-R) R)
      ((by fun_prop : Continuous fun ε ↦ ε * Real.exp (-ξc * ε ^ 2)).intervalIntegrable _ _)
    have h' : ∫ ε in (-R)..R, ε * (ε * Real.exp (-ξc * ε ^ 2)) =
        R * v R - (-R) * v (-R) - ∫ ε in (-R)..R, v ε := by
      simpa only [id_eq, one_mul] using h
    rw [h']
    dsimp only [v]
    simp only [neg_sq, intervalIntegral.integral_const_mul]
    ring
  have h1 : Tendsto (fun R : ℝ ↦ ∫ ε in (-R)..R, ε ^ 2 * Real.exp (-ξc * ε ^ 2)) atTop
      (𝓝 (∫ ε : ℝ, ε ^ 2 * Real.exp (-ξc * ε ^ 2))) := by
    have hint : Integrable (fun ε : ℝ ↦ ε ^ 2 * Real.exp (-ξc * ε ^ 2)) := by
      have hsq := (integrable_sq_mul_gaussianNoiseSpectrum hξ).const_mul
        (Real.sqrt (Real.pi / ξc))
      refine hsq.congr (Eventually.of_forall fun ε ↦ ?_)
      dsimp only
      rw [gaussianNoiseSpectrum_def, ← mul_assoc, mul_comm (Real.sqrt (Real.pi / ξc)),
        mul_assoc (ε ^ 2), ← mul_assoc (Real.sqrt (Real.pi / ξc)),
        ← Real.sqrt_mul (div_nonneg Real.pi_pos.le hξ.le)]
      have h1' : (Real.pi / ξc) * (ξc / Real.pi) = 1 := by
        field_simp [hξ.ne', Real.pi_ne_zero]
      rw [h1', Real.sqrt_one, one_mul]
    exact intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have h2 : Tendsto (fun R : ℝ ↦ -(R / ξc) * Real.exp (-ξc * R ^ 2) +
      (1 / (2 * ξc)) * ∫ ε in (-R)..R, Real.exp (-ξc * ε ^ 2)) atTop
      (𝓝 (0 + (1 / (2 * ξc)) * Real.sqrt (Real.pi / ξc))) := by
    have hbd : Tendsto (fun R : ℝ ↦ -(R / ξc) * Real.exp (-ξc * R ^ 2)) atTop (𝓝 0) := by
      have heq : (fun R : ℝ ↦ -(R / ξc) * Real.exp (-ξc * R ^ 2)) =
          fun R : ℝ ↦ -(1 / ξc) * (R * Real.exp (-ξc * R ^ 2)) := by
        ext R; ring
      rw [heq]
      simpa using (tendsto_abs_mul_exp_neg_mul_sq_atTop hξ).const_mul (-(1 / ξc))
    have hgauss_lim : Tendsto (fun R : ℝ ↦ ∫ ε in (-R)..R, Real.exp (-ξc * ε ^ 2)) atTop
        (𝓝 (Real.sqrt (Real.pi / ξc))) := by
      rw [← integral_gaussian ξc]
      exact intervalIntegral_tendsto_integral (integrable_exp_neg_mul_sq hξ)
        tendsto_neg_atTop_atBot tendsto_id
    exact hbd.add (hgauss_lim.const_mul _)
  have h2' : Tendsto (fun R : ℝ ↦ ∫ ε in (-R)..R, ε ^ 2 * Real.exp (-ξc * ε ^ 2)) atTop
      (𝓝 ((1 / (2 * ξc)) * Real.sqrt (Real.pi / ξc))) := by
    rw [zero_add] at h2
    exact h2.congr fun R ↦ (hibp R).symm
  have heval : ∫ ε : ℝ, ε ^ 2 * Real.exp (-ξc * ε ^ 2) =
      (1 / (2 * ξc)) * Real.sqrt (Real.pi / ξc) :=
    tendsto_nhds_unique h1 h2'
  have h_eq : (fun ε : ℝ ↦ ε ^ 2 * gaussianNoiseSpectrum ξc ε) =
      fun ε : ℝ ↦ Real.sqrt (ξc / Real.pi) * (ε ^ 2 * Real.exp (-ξc * ε ^ 2)) := by
    ext ε; rw [gaussianNoiseSpectrum_def]; ring
  rw [h_eq, integral_const_mul, heval, ← mul_assoc,
    mul_right_comm (Real.sqrt (ξc / Real.pi)) (1 / (2 * ξc)) (Real.sqrt (Real.pi / ξc)),
    ← Real.sqrt_mul (div_nonneg hξ.le Real.pi_pos.le)]
  have h1' : (ξc / Real.pi) * (Real.pi / ξc) = 1 := by
    field_simp [hξ.ne', Real.pi_ne_zero]
  rw [h1', Real.sqrt_one, one_mul]

/-! ### 2. Closed-Form Gaussian-Noise Accelerating WDF (Eq. 21) -/

/-- Exact closed-form ideal Gaussian-noise accelerating WDF (Eq. 21 without cutoff factor):
`2^(1/3) * exp((2X - z² + (k - z)²) / ξc + 2 / (3 ξc³)) * Ai(2X - z² + 1/ξc² + (k - z)²)`. -/
def gaussianIdealWigner (ξc X k z : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / 3 : ℝ) *
    Real.exp ((2 * X - z ^ 2 + (k - z) ^ 2) / ξc + 2 / (3 * ξc ^ 3)) *
    Real.airyAi (2 * X - z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2)

theorem gaussianIdealWigner_def (ξc X k z : ℝ) :
    gaussianIdealWigner ξc X k z =
      (2 : ℝ) ^ (1 / 3 : ℝ) *
        Real.exp ((2 * X - z ^ 2 + (k - z) ^ 2) / ξc + 2 / (3 * ξc ^ 3)) *
        Real.airyAi (2 * X - z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2) := by
  rfl

@[fun_prop]
theorem continuous_gaussianIdealWigner (ξc z : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ gaussianIdealWigner ξc q.1 q.2 z) := by
  unfold gaussianIdealWigner
  fun_prop

/-- Closed-form finite-power Gaussian-noise accelerating WDF (Eq. 21, ):
`W_G(X, k, z) = f(k) * gaussianIdealWigner ξc X k z`. -/
def gaussianBeamWigner (f : ℝ → ℝ) (ξc X k z : ℝ) : ℝ :=
  f k * gaussianIdealWigner ξc X k z

theorem gaussianBeamWigner_def (f : ℝ → ℝ) (ξc X k z : ℝ) :
    gaussianBeamWigner f ξc X k z = f k * gaussianIdealWigner ξc X k z := by
  rfl

/-- **Exact evaluation of Eq. (13) with Eq. (20) gives Eq. (21)**:
`accelWigner (gaussianNoiseSpectrum ξc) X k z = gaussianIdealWigner ξc X k z` for `ξc > 0`. -/
theorem accelWigner_gaussianNoiseSpectrum_eq {ξc : ℝ} (hξ : 0 < ξc) (X k z : ℝ) :
    accelWigner (gaussianNoiseSpectrum ξc) X k z = gaussianIdealWigner ξc X k z := by
  let η : ℝ := 2 * X - z ^ 2 + (k - z) ^ 2
  have hfun : (fun ε : ℝ ↦ gaussianNoiseSpectrum ξc ε *
      airyBeamWigner (X - z ^ 2 / 2 - ε) (k - z)) =
      fun ε : ℝ ↦ (Real.sqrt (ξc / Real.pi) * (2 : ℝ) ^ (1 / 3 : ℝ)) *
        (Real.exp (-ξc * ε ^ 2) * Real.airyAi (η - 2 * ε)) := by
    ext ε
    rw [gaussianNoiseSpectrum_def, airyBeamWigner_def]
    have harg : 2 * (X - z ^ 2 / 2 - ε) + (k - z) ^ 2 = η - 2 * ε := by
      dsimp only [η]; ring
    rw [harg]
    ring
  rw [accelWigner_def, hfun, integral_const_mul,
    Real.integral_exp_neg_sq_mul_airyAi_sub hξ η 2, gaussianIdealWigner_def]
  have hsqrt : Real.sqrt (ξc / Real.pi) * Real.sqrt (Real.pi / ξc) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hξ.le Real.pi_pos.le)]
    have h1 : (ξc / Real.pi) * (Real.pi / ξc) = 1 := by
      field_simp [hξ.ne', Real.pi_ne_zero]
    rw [h1, Real.sqrt_one]
  have hexp_arg : (2 : ℝ) ^ 2 * η / (4 * ξc) + (2 : ℝ) ^ 6 / (96 * ξc ^ 3) =
      (2 * X - z ^ 2 + (k - z) ^ 2) / ξc + 2 / (3 * ξc ^ 3) := by
    dsimp only [η]; field_simp [hξ.ne']; ring
  have hai_arg : η + (2 : ℝ) ^ 4 / (16 * ξc ^ 2) =
      2 * X - z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2 := by
    dsimp only [η]; field_simp [hξ.ne']; ring
  rw [hexp_arg, hai_arg]
  calc Real.sqrt (ξc / Real.pi) * (2 : ℝ) ^ (1 / 3 : ℝ) *
        (Real.sqrt (Real.pi / ξc) *
          Real.exp ((2 * X - z ^ 2 + (k - z) ^ 2) / ξc + 2 / (3 * ξc ^ 3)) *
          Real.airyAi (2 * X - z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2))
      = (2 : ℝ) ^ (1 / 3 : ℝ) * (Real.sqrt (ξc / Real.pi) * Real.sqrt (Real.pi / ξc)) *
          Real.exp ((2 * X - z ^ 2 + (k - z) ^ 2) / ξc + 2 / (3 * ξc ^ 3)) *
          Real.airyAi (2 * X - z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2) := by ring
    _ = _ := by rw [hsqrt, mul_one]

/-- Exact WDF of the Gaussian-noise accelerating CSD equals `gaussianIdealWigner`. -/
theorem wdf_accelCSD_gaussianNoiseSpectrum_eq {ξc : ℝ} (hξ : 0 < ξc) (X k z : ℝ) :
    wdfOfCSD (accelCSD (gaussianNoiseSpectrum ξc)) X k z =
      (gaussianIdealWigner ξc X k z : ℂ) := by
  rw [wdf_accelCSD_eq (integrable_gaussianNoiseSpectrum hξ)
    (integrable_mul_gaussianNoiseSpectrum hξ), accelWigner_gaussianNoiseSpectrum_eq hξ]

/-- Finite-power accelerating WDF with Gaussian noise equals `gaussianBeamWigner` (Eq. 21). -/
theorem finitePowerWigner_gaussianNoiseSpectrum_eq (f : ℝ → ℝ) {ξc : ℝ} (hξ : 0 < ξc)
    (X k z : ℝ) :
    finitePowerWigner f (gaussianNoiseSpectrum ξc) X k z =
      gaussianBeamWigner f ξc X k z := by
  rw [finitePowerWigner_def, accelWigner_gaussianNoiseSpectrum_eq hξ, gaussianBeamWigner_def]

/-! ### 3. Coherent Limit `ξc → ∞` and Parabolic Acceleration / Drift -/

/-- Delta-sequence convergence of the Gaussian noise spectrum: for any bounded continuous
`g : ℝ → ℝ`, `∫ ε, gaussianNoiseSpectrum ξc ε * g ε → g 0` as `ξc → +∞`. -/
theorem tendsto_integral_gaussianNoiseSpectrum_mul_atTop {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_bd : ∃ B : ℝ, ∀ ε : ℝ, |g ε| ≤ B) :
    Tendsto (fun ξc : ℝ ↦ ∫ ε : ℝ, gaussianNoiseSpectrum ξc ε * g ε) atTop (𝓝 (g 0)) := by
  obtain ⟨B, hB⟩ := hg_bd
  let B₀ : ℝ := max B 1
  have hB₀_pos : 0 < B₀ := by positivity
  have hB₀ : ∀ ε : ℝ, |g ε| ≤ B₀ := fun ε ↦ (hB ε).trans (le_max_left _ _)
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((Metric.tendsto_nhds.mp (hg_cont.tendsto 0)) (η / 2) (half_pos hη))
  rw [eventually_atTop]
  refine ⟨max 1 (4 * B₀ / (δ ^ 2 * η)), fun ξc hξc ↦ ?_⟩
  have hξ_pos : 0 < ξc := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hξc)
  have hξ_ge : 4 * B₀ / (δ ^ 2 * η) ≤ ξc := le_trans (le_max_right _ _) hξc
  have hp_int := integrable_gaussianNoiseSpectrum hξ_pos
  have hp_sq := integrable_sq_mul_gaussianNoiseSpectrum hξ_pos
  have hpg_int : Integrable (fun ε : ℝ ↦ gaussianNoiseSpectrum ξc ε * g ε) := by
    refine (hp_int.const_mul B₀).mono'
      ((continuous_gaussianNoiseSpectrum ξc).mul hg_cont).aestronglyMeasurable
      (Eventually.of_forall fun ε ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianNoiseSpectrum_nonneg hξ_pos ε)]
    calc gaussianNoiseSpectrum ξc ε * |g ε| ≤ gaussianNoiseSpectrum ξc ε * B₀ :=
          mul_le_mul_of_nonneg_left (hB₀ ε) (gaussianNoiseSpectrum_nonneg hξ_pos ε)
      _ = B₀ * gaussianNoiseSpectrum ξc ε := mul_comm _ _
  have hdiff_int : Integrable (fun ε : ℝ ↦ gaussianNoiseSpectrum ξc ε * (g ε - g 0)) := by
    have hsub := hpg_int.sub (hp_int.mul_const (g 0))
    refine hsub.congr (Eventually.of_forall fun ε ↦ ?_)
    dsimp only [Pi.sub_apply]; ring
  have habs_int : Integrable (fun ε : ℝ ↦ gaussianNoiseSpectrum ξc ε * |g ε - g 0|) := by
    refine (hp_int.const_mul (2 * B₀)).mono'
      ((continuous_gaussianNoiseSpectrum ξc).mul
        (hg_cont.sub continuous_const).abs).aestronglyMeasurable
      (Eventually.of_forall fun ε ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs,
      abs_of_nonneg (gaussianNoiseSpectrum_nonneg hξ_pos ε)]
    have htri : |g ε - g 0| ≤ 2 * B₀ := by
      calc |g ε - g 0| ≤ |g ε| + |g 0| := abs_sub _ _
        _ ≤ B₀ + B₀ := add_le_add (hB₀ ε) (hB₀ 0)
        _ = 2 * B₀ := by ring
    calc gaussianNoiseSpectrum ξc ε * |g ε - g 0|
        ≤ gaussianNoiseSpectrum ξc ε * (2 * B₀) :=
          mul_le_mul_of_nonneg_left htri (gaussianNoiseSpectrum_nonneg hξ_pos ε)
      _ = 2 * B₀ * gaussianNoiseSpectrum ξc ε := mul_comm _ _
  have hmaj_int : Integrable (fun ε : ℝ ↦
      gaussianNoiseSpectrum ξc ε * (η / 2 + 2 * B₀ / δ ^ 2 * ε ^ 2)) := by
    have hsum := (hp_int.const_mul (η / 2)).add
      (hp_sq.const_mul (2 * B₀ / δ ^ 2))
    refine hsum.congr (Eventually.of_forall fun ε ↦ ?_)
    dsimp only [Pi.add_apply]; ring
  have hpt (ε : ℝ) : |g ε - g 0| ≤ η / 2 + 2 * B₀ / δ ^ 2 * ε ^ 2 := by
    rcases lt_or_ge |ε| δ with hlt | hge
    · have hε0 := (hδ (by simpa [Real.dist_eq] using hlt)).le
      rw [Real.dist_eq] at hε0
      linarith [show 0 ≤ 2 * B₀ / δ ^ 2 * ε ^ 2 by positivity]
    · have h1 : 1 ≤ ε ^ 2 / δ ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hδ_pos), ← sq_abs ε]
        exact sq_le_sq' (by linarith) hge
      have h2B : 2 * B₀ ≤ 2 * B₀ / δ ^ 2 * ε ^ 2 := by
        calc 2 * B₀ = 2 * B₀ * 1 := (mul_one _).symm
          _ ≤ 2 * B₀ * (ε ^ 2 / δ ^ 2) := by gcongr
          _ = 2 * B₀ / δ ^ 2 * ε ^ 2 := by ring
      have htri : |g ε - g 0| ≤ 2 * B₀ := by
        calc |g ε - g 0| ≤ |g ε| + |g 0| := abs_sub _ _
          _ ≤ B₀ + B₀ := add_le_add (hB₀ ε) (hB₀ 0)
          _ = 2 * B₀ := by ring
      linarith [hη.le]
  have hsub_eq : (∫ ε : ℝ, gaussianNoiseSpectrum ξc ε * g ε) - g 0 =
      ∫ ε : ℝ, gaussianNoiseSpectrum ξc ε * (g ε - g 0) := by
    calc (∫ ε : ℝ, gaussianNoiseSpectrum ξc ε * g ε) - g 0
        = (∫ ε : ℝ, gaussianNoiseSpectrum ξc ε * g ε) -
            ∫ ε : ℝ, gaussianNoiseSpectrum ξc ε * g 0 := by
          rw [integral_mul_const, integral_gaussianNoiseSpectrum hξ_pos, one_mul]
      _ = ∫ ε : ℝ, (gaussianNoiseSpectrum ξc ε * g ε -
            gaussianNoiseSpectrum ξc ε * g 0) :=
          (integral_sub hpg_int (hp_int.mul_const (g 0))).symm
      _ = ∫ ε : ℝ, gaussianNoiseSpectrum ξc ε * (g ε - g 0) := by
          refine integral_congr_ae (Eventually.of_forall fun ε ↦ ?_); ring
  have hnorm_le : |(∫ ε : ℝ, gaussianNoiseSpectrum ξc ε * g ε) - g 0| ≤
      η / 2 + B₀ / (δ ^ 2 * ξc) := by
    rw [hsub_eq]
    calc |∫ ε : ℝ, gaussianNoiseSpectrum ξc ε * (g ε - g 0)|
        ≤ ∫ ε : ℝ, |gaussianNoiseSpectrum ξc ε * (g ε - g 0)| := by
          rw [← Real.norm_eq_abs]
          exact (norm_integral_le_integral_norm _).trans_eq
            (integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _))
      _ = ∫ ε : ℝ, gaussianNoiseSpectrum ξc ε * |g ε - g 0| := by
          refine integral_congr_ae (Eventually.of_forall fun ε ↦ ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (gaussianNoiseSpectrum_nonneg hξ_pos ε)]
      _ ≤ ∫ ε : ℝ, gaussianNoiseSpectrum ξc ε * (η / 2 + 2 * B₀ / δ ^ 2 * ε ^ 2) :=
          integral_mono habs_int hmaj_int fun ε ↦
            mul_le_mul_of_nonneg_left (hpt ε) (gaussianNoiseSpectrum_nonneg hξ_pos ε)
      _ = η / 2 * (∫ ε : ℝ, gaussianNoiseSpectrum ξc ε) +
            2 * B₀ / δ ^ 2 * (∫ ε : ℝ, ε ^ 2 * gaussianNoiseSpectrum ξc ε) := by
          have heq : (fun ε : ℝ ↦ gaussianNoiseSpectrum ξc ε *
              (η / 2 + 2 * B₀ / δ ^ 2 * ε ^ 2)) =
              fun ε : ℝ ↦ η / 2 * gaussianNoiseSpectrum ξc ε +
                2 * B₀ / δ ^ 2 * (ε ^ 2 * gaussianNoiseSpectrum ξc ε) := by
            ext ε; ring
          rw [heq, integral_add (hp_int.const_mul _) (hp_sq.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = η / 2 + B₀ / (δ ^ 2 * ξc) := by
          rw [integral_gaussianNoiseSpectrum hξ_pos, integral_sq_mul_gaussianNoiseSpectrum hξ_pos]
          field_simp [hδ_pos.ne', hξ_pos.ne']
  have htail : B₀ / (δ ^ 2 * ξc) ≤ η / 4 := by
    have hmul : 4 * B₀ ≤ ξc * (δ ^ 2 * η) := by
      rw [← div_le_iff₀ (by positivity)]
      exact hξ_ge
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [Real.dist_eq]
  linarith

/-- Coherent limit `ξc → ∞` of `gaussianIdealWigner`: converges pointwise to the shifted
coherent Airy WDF `airyBeamWigner (X - z² / 2) (k - z)` (Eq. 20–21). -/
theorem tendsto_gaussianIdealWigner_atTop (X k z : ℝ) :
    Tendsto (fun ξc : ℝ ↦ gaussianIdealWigner ξc X k z) atTop
      (𝓝 (airyBeamWigner (X - z ^ 2 / 2) (k - z))) := by
  let a : ℝ := 2 * X - z ^ 2 + (k - z) ^ 2
  have ha_eq : a = 2 * (X - z ^ 2 / 2) + (k - z) ^ 2 := by dsimp only [a]; ring
  have h_inv : Tendsto (fun ξc : ℝ ↦ ξc⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h_exp : Tendsto (fun ξc : ℝ ↦ Real.exp (a / ξc + 2 / (3 * ξc ^ 3))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun ξc : ℝ ↦ a / ξc) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul h_inv
    have h2 : Tendsto (fun ξc : ℝ ↦ 2 / (3 * ξc ^ 3)) atTop (𝓝 0) := by
      have heq : (fun ξc : ℝ ↦ 2 / (3 * ξc ^ 3)) = fun ξc : ℝ ↦ (2 / 3) * (ξc⁻¹) ^ 3 := by
        ext ξc; ring
      rw [heq]
      simpa using tendsto_const_nhds.mul (h_inv.pow 3)
    have hcomp := Real.continuous_exp.continuousAt.tendsto.comp (h1.add h2)
    simpa only [Function.comp_def, add_zero, Real.exp_zero] using hcomp
  have h_ai : Tendsto (fun ξc : ℝ ↦ Real.airyAi (a + 1 / ξc ^ 2)) atTop (𝓝 (Real.airyAi a)) := by
    have h1 : Tendsto (fun ξc : ℝ ↦ a + 1 / ξc ^ 2) atTop (𝓝 a) := by
      have heq : (fun ξc : ℝ ↦ a + 1 / ξc ^ 2) = fun ξc : ℝ ↦ a + (ξc⁻¹) ^ 2 := by
        ext ξc; ring
      rw [heq]
      simpa using tendsto_const_nhds.add (h_inv.pow 2)
    exact Real.continuous_airyAi.continuousAt.tendsto.comp h1
  have hprod := (tendsto_const_nhds (x := (2 : ℝ) ^ (1 / 3 : ℝ)).mul h_exp).mul h_ai
  rw [mul_one, show (2 : ℝ) ^ (1 / 3 : ℝ) * Real.airyAi a =
      airyBeamWigner (X - z ^ 2 / 2) (k - z) by rw [airyBeamWigner_def, ha_eq]] at hprod
  refine hprod.congr' (Eventually.of_forall fun ξc ↦ ?_)
  dsimp only [Function.comp_def, a]
  rw [gaussianIdealWigner_def]
  congr 2
  ring

/-- Coherent limit `ξc → ∞` of `gaussianBeamWigner f`. -/
theorem tendsto_gaussianBeamWigner_atTop (f : ℝ → ℝ) (X k z : ℝ) :
    Tendsto (fun ξc : ℝ ↦ gaussianBeamWigner f ξc X k z) atTop
      (𝓝 (f k * airyBeamWigner (X - z ^ 2 / 2) (k - z))) := by
  simpa only [gaussianBeamWigner_def] using
    tendsto_const_nhds (x := f k) |>.mul (tendsto_gaussianIdealWigner_atTop X k z)

/-- **Parabolic acceleration and uniform momentum drift**: shifting `(X, k) ↦ (X + z²/2, k + z)`
leaves `gaussianIdealWigner` strictly invariant for all `ξc > 0` and `X, k, z : ℝ`. -/
theorem gaussianIdealWigner_parabolic_shift {ξc : ℝ} (hξ : 0 < ξc) (X k z : ℝ) :
    gaussianIdealWigner ξc (X + z ^ 2 / 2) (k + z) z = gaussianIdealWigner ξc X k 0 := by
  rw [← accelWigner_gaussianNoiseSpectrum_eq hξ, ← accelWigner_gaussianNoiseSpectrum_eq hξ,
    accelWigner_def, accelWigner_def]
  refine integral_congr_ae (Eventually.of_forall fun ε ↦ ?_)
  dsimp only
  rw [airyBeamWigner_def, airyBeamWigner_def]
  congr 3
  ring

/-- Free-space phase-space shear for `gaussianIdealWigner` (`ξc > 0`):
`W_G(X, k, z) = W_G(X - k z, k, 0)`. -/
theorem gaussianIdealWigner_shear {ξc : ℝ} (hξ : 0 < ξc) (X k z : ℝ) :
    gaussianIdealWigner ξc X k z = gaussianIdealWigner ξc (X - k * z) k 0 := by
  rw [← accelWigner_gaussianNoiseSpectrum_eq hξ, ← accelWigner_gaussianNoiseSpectrum_eq hξ,
    accelWigner_shear]

/-- Free-space phase-space shear for `gaussianBeamWigner` (Eqs. 17, 21) for `ξc > 0`. -/
theorem gaussianBeamWigner_shear (f : ℝ → ℝ) {ξc : ℝ} (hξ : 0 < ξc) (X k z : ℝ) :
    gaussianBeamWigner f ξc X k z = gaussianBeamWigner f ξc (X - k * z) k 0 := by
  rw [gaussianBeamWigner_def, gaussianBeamWigner_def, gaussianIdealWigner_shear hξ]

end Papers.arxiv_2601_11416
