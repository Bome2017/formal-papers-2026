module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Ang, Sungyoon Kim, Mert Pilanci,
   "Optimal Scalar Quantization for Matrix Multiplication: Closed-Form Density and Phase
   Transition", arXiv:2603.19559 (v1), https://arxiv.org/abs/2603.19559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Closed-Form Optimal Companding Density and Phase Transition for Correlated Gaussians

This module formalizes the correlated bivariate Gaussian specialization of optimal scalar
quantization for matrix multiplication, the closed-form asymptotically optimal companding point
density, the unimodal-to-bimodal phase transition at `|ρ| = 1 / √3`, and the closed-form evaluation
of the normalizer integral `J(ρ)` in terms of Tricomi's confluent hypergeometric function
`Complex.kummerU`.

## Main declarations

* `Papers.«arxiv-2603.19559».bivarGaussDensity`, `Papers.«arxiv-2603.19559».gaussDensity`:
  bivariate correlated zero-mean Gaussian joint density and one-dimensional Gaussian density.
* `Papers.«arxiv-2603.19559».bivarGaussDensity_eq_mul_cond`,
  `Papers.«arxiv-2603.19559».bivarGaussDensity_eq_mul_cond_symm`:
  marginal-conditional Gaussian density factorization.
* `Papers.«arxiv-2603.19559».integral_gaussDensity_eq_one`,
  `Papers.«arxiv-2603.19559».integral_mul_gaussDensity_eq_mean`,
  `Papers.«arxiv-2603.19559».integral_sq_mul_gaussDensity_eq`:
  zeroth, first, and second moments of the one-dimensional Gaussian density.
* `Papers.«arxiv-2603.19559».gaussCondSecondMomentX`,
  `Papers.«arxiv-2603.19559».gaussCondSecondMomentY`,
  `Papers.«arxiv-2603.19559».condSecondMomentX_bivarGauss`,
  `Papers.«arxiv-2603.19559».condSecondMomentY_bivarGauss`:
  exact marginal densities and conditional second moments `w_X(x) = E[Y² | X = x]` and
  `w_Y(y) = E[X² | Y = y]` for correlated bivariate Gaussian variables.
* `Papers.«arxiv-2603.19559».gaussDensityKernel`, `Papers.«arxiv-2603.19559».gaussNormalizerJ`,
  `Papers.«arxiv-2603.19559».gaussOptimalDensityNorm`,
  `Papers.«arxiv-2603.19559».gaussOptimalDensityX`,
  `Papers.«arxiv-2603.19559».gaussOptimalDensityY`,
  `Papers.«arxiv-2603.19559».thm_closedform_density_X`,
  `Papers.«arxiv-2603.19559».thm_closedform_density_Y`,
  `Papers.«arxiv-2603.19559».cor_gaussian_constant`:
  closed-form asymptotically optimal companding point densities `λ_X*(x)`, `λ_Y*(y)` and the
  Gaussian high-rate matrix multiplication distortion constant.
* `Papers.«arxiv-2603.19559».gaussLogDensity`, `Papers.«arxiv-2603.19559».gaussPeak`,
  `Papers.«arxiv-2603.19559».hasDerivAt_gaussLogDensity`,
  `Papers.«arxiv-2603.19559».deriv_deriv_gaussLogDensity_zero`,
  `Papers.«arxiv-2603.19559».thm_phase_transition_unimodal`,
  `Papers.«arxiv-2603.19559».thm_phase_transition_bimodal`,
  `Papers.«arxiv-2603.19559».thm_phase_transition_critical`:
  unimodal-to-bimodal phase transition at `|ρ| = 1 / √3` with exact peak locations
  `±√(3 - 1 / ρ²)`.
* `Papers.«arxiv-2603.19559».gaussNormalizerJ_eq_Ioi_integral`,
  `Papers.«arxiv-2603.19559».gaussNormalizerJ_eq_kummerU`,
  `Papers.«arxiv-2603.19559».gaussNormalizerJ_zero`:
  closed-form evaluation of `J(ρ)` via Tricomi's confluent hypergeometric function
  `U(1/2, 11/6, (1 - ρ²) / (6 ρ²))` and special value `J(0) = √(6π)`.

## Source correspondence

* Section 2.3 (`\label{sec:gaussian}`), Eq. (`\label{eq:bivar_gauss}`) and Appendix C
  (`\label{app:proof_closedform}`, `\label{eq:gauss_wx_app}`, `\label{eq:gauss_wy_app}`):
  `bivarGaussDensity`, `gaussDensity`, `bivarGaussDensity_eq_mul_cond`,
  `condSecondMomentX_bivarGauss`, `condSecondMomentY_bivarGauss`.
* Section 2.3 Corollary 2 (`\label{thm:closedform_density}`) and Corollary 3
  (`\label{cor:gaussian_constant}`):
  `gaussDensityKernel`, `gaussNormalizerJ`, `gaussOptimalDensityNorm`, `gaussOptimalDensityX`,
  `gaussOptimalDensityY`, `thm_closedform_density_X`, `thm_closedform_density_Y`,
  `cor_gaussian_constant`.
* Section 2.3 Theorem 2 (`\label{thm:phase_transition}`) and Appendix D
  (`\label{app:proof_phase_transition}`):
  `gaussLogDensity`, `gaussPeak`, `hasDerivAt_gaussLogDensity`, `deriv_gaussLogDensity_eq_zero_iff`,
  `deriv_deriv_gaussLogDensity_zero`, `thm_phase_transition_unimodal`,
  `thm_phase_transition_bimodal`, `thm_phase_transition_critical`.
* Appendix E (`\label{app:normalizer}`, `\label{eq:J_t}`, `\label{eq:J_U_app}`):
  `gaussNormalizerJ_eq_Ioi_integral`, `gaussNormalizerJ_eq_kummerU`, `gaussNormalizerJ_zero`.
-/

public section

noncomputable section

open Real Set MeasureTheory Filter
open scoped Topology Real

namespace Papers.arxiv_2603_19559

/-! ### Part 1: Bivariate Correlated Gaussian Model and Conditional Moments -/

/-- Joint probability density function of a zero-mean bivariate Gaussian pair `(X, Y)` with
marginal standard deviations `σ_X`, `σ_Y` and correlation coefficient `ρ`. -/
def bivarGaussDensity (σ_X σ_Y ρ x y : ℝ) : ℝ :=
  (1 / (2 * Real.pi * σ_X * σ_Y * Real.sqrt (1 - ρ ^ 2))) *
    Real.exp (-((x / σ_X) ^ 2 - 2 * ρ * (x / σ_X) * (y / σ_Y) + (y / σ_Y) ^ 2) /
      (2 * (1 - ρ ^ 2)))

/-- Defining formula for `bivarGaussDensity`. -/
theorem bivarGaussDensity_def (σ_X σ_Y ρ x y : ℝ) :
    bivarGaussDensity σ_X σ_Y ρ x y =
      (1 / (2 * Real.pi * σ_X * σ_Y * Real.sqrt (1 - ρ ^ 2))) *
        Real.exp (-((x / σ_X) ^ 2 - 2 * ρ * (x / σ_X) * (y / σ_Y) + (y / σ_Y) ^ 2) /
          (2 * (1 - ρ ^ 2))) := by
  rfl

/-- Exchange symmetry of `bivarGaussDensity` under swapping `(σ_X, x)` and `(σ_Y, y)`. -/
theorem bivarGaussDensity_symm (σ_X σ_Y ρ x y : ℝ) :
    bivarGaussDensity σ_X σ_Y ρ x y = bivarGaussDensity σ_Y σ_X ρ y x := by
  unfold bivarGaussDensity
  congr 1
  · ring
  · congr 1
    ring

/-- One-dimensional Gaussian probability density function with mean `μ` and standard deviation
`σ`. -/
def gaussDensity (μ σ x : ℝ) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2))

/-- Defining formula for `gaussDensity`. -/
theorem gaussDensity_def (μ σ x : ℝ) :
    gaussDensity μ σ x =
      (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) := by
  rfl

/-- Strict positivity of `gaussDensity` for `0 < σ`. -/
theorem gaussDensity_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 < gaussDensity μ σ x := by
  unfold gaussDensity
  positivity

/-- Nonnegativity of `gaussDensity` for `0 < σ`. -/
theorem gaussDensity_nonneg (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 ≤ gaussDensity μ σ x :=
  (gaussDensity_pos μ hσ x).le

private lemma one_sub_sq_pos_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  have h1 : ρ ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hρ)
  linarith

/-- Marginal-conditional factorization of the correlated bivariate Gaussian density:
the joint density equals the marginal density of `X ~ N(0, σ_X²)` times the conditional density
of `Y | X = x ~ N(ρ (σ_Y / σ_X) x, σ_Y² (1 - ρ²))`. -/
theorem bivarGaussDensity_eq_mul_cond {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) (x y : ℝ) :
    bivarGaussDensity σ_X σ_Y ρ x y =
      gaussDensity 0 σ_X x *
        gaussDensity (ρ * (σ_Y / σ_X) * x) (σ_Y * Real.sqrt (1 - ρ ^ 2)) y := by
  have h1ρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  unfold bivarGaussDensity gaussDensity
  have hpref :
      1 / (2 * Real.pi * σ_X * σ_Y * Real.sqrt (1 - ρ ^ 2)) =
        (1 / (Real.sqrt (2 * Real.pi) * σ_X)) *
          (1 / (Real.sqrt (2 * Real.pi) * (σ_Y * Real.sqrt (1 - ρ ^ 2)))) := by
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt h2pi
    calc
      1 / (2 * Real.pi * σ_X * σ_Y * Real.sqrt (1 - ρ ^ 2)) =
          1 / ((Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * σ_X * σ_Y *
            Real.sqrt (1 - ρ ^ 2)) := by rw [hsq]
      _ = (1 / (Real.sqrt (2 * Real.pi) * σ_X)) *
            (1 / (Real.sqrt (2 * Real.pi) * (σ_Y * Real.sqrt (1 - ρ ^ 2)))) := by ring
  have hexp :
      -((x / σ_X) ^ 2 - 2 * ρ * (x / σ_X) * (y / σ_Y) + (y / σ_Y) ^ 2) / (2 * (1 - ρ ^ 2)) =
        -(x - 0) ^ 2 / (2 * σ_X ^ 2) +
          -(y - ρ * (σ_Y / σ_X) * x) ^ 2 / (2 * (σ_Y * Real.sqrt (1 - ρ ^ 2)) ^ 2) := by
    rw [mul_pow, Real.sq_sqrt h1ρ.le]
    have hσX_ne : σ_X ≠ 0 := hσX.ne'
    have hσY_ne : σ_Y ≠ 0 := hσY.ne'
    have h1ρ_ne : 1 - ρ ^ 2 ≠ 0 := h1ρ.ne'
    field_simp [hσX_ne, hσY_ne, h1ρ_ne]
    ring
  rw [hpref, hexp, Real.exp_add]
  ring

/-- Symmetric marginal-conditional factorization of the correlated bivariate Gaussian density
conditioning on `Y = y`. -/
theorem bivarGaussDensity_eq_mul_cond_symm {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) (x y : ℝ) :
    bivarGaussDensity σ_X σ_Y ρ x y =
      gaussDensity 0 σ_Y y *
        gaussDensity (ρ * (σ_X / σ_Y) * y) (σ_X * Real.sqrt (1 - ρ ^ 2)) x := by
  rw [bivarGaussDensity_symm]
  exact bivarGaussDensity_eq_mul_cond hσY hσX hρ y x

private lemma integrable_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2) := by
  simpa using integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < (2 : ℝ))

private lemma integral_mul_exp_neg_mul_sq_eq_zero {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, x * Real.exp (-b * x ^ 2)) = 0 := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-b * t ^ 2))
      ((-2 * b) * (x * Real.exp (-b * x ^ 2))) x := fun x ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -b * t ^ 2) (-b * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-b)
    convert hd.exp using 1
    ring
  have hint := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    ((integrable_mul_exp_neg_mul_sq hb).const_mul (-2 * b))
    (integrable_exp_neg_mul_sq hb)
  rw [integral_const_mul] at hint
  exact (mul_eq_zero.mp hint).resolve_left (by linarith)

private lemma integral_sq_mul_exp_neg_mul_sq_eq {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) = Real.sqrt (Real.pi / b) / (2 * b) := by
  let f : ℝ → ℝ := fun x ↦ x * Real.exp (-b * x ^ 2)
  let f' : ℝ → ℝ := fun x ↦ Real.exp (-b * x ^ 2) - (2 * b) * (x ^ 2 * Real.exp (-b * x ^ 2))
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ -b * t ^ 2) (-b * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-b)
    exact ((hasDerivAt_id' x).mul hd1.exp).congr_deriv (by dsimp [f']; ring)
  have hf'_int : Integrable f' :=
    (integrable_exp_neg_mul_sq hb).sub ((integrable_sq_mul_exp_neg_mul_sq hb).const_mul (2 * b))
  have hint := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf'_int
    (integrable_mul_exp_neg_mul_sq hb)
  dsimp [f'] at hint
  rw [integral_sub (integrable_exp_neg_mul_sq hb)
      ((integrable_sq_mul_exp_neg_mul_sq hb).const_mul (2 * b)),
    integral_const_mul, integral_gaussian b, sub_eq_zero, mul_comm (2 * b)] at hint
  exact eq_div_of_mul_eq (by positivity) hint.symm

/-- Integrability of the one-dimensional Gaussian density `gaussDensity μ σ` for `0 < σ`. -/
theorem integrable_gaussDensity (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (gaussDensity μ σ) := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have h0 : Integrable fun x : ℝ ↦
      (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-(2 * σ ^ 2)⁻¹ * x ^ 2) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  have h1 : Integrable fun x : ℝ ↦
      (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-(2 * σ ^ 2)⁻¹ * (x - μ) ^ 2) :=
    h0.comp_sub_right μ
  refine h1.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [gaussDensity]
  have hexp : -(2 * σ ^ 2)⁻¹ * (x - μ) ^ 2 = -(x - μ) ^ 2 / (2 * σ ^ 2) := by ring
  rw [hexp]

/-- Integrability of `t ↦ t * gaussDensity μ σ t` for `0 < σ`. -/
theorem integrable_mul_gaussDensity (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable fun t : ℝ ↦ t * gaussDensity μ σ t := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have h1 : Integrable fun u : ℝ ↦
      (1 / (Real.sqrt (2 * Real.pi) * σ)) * (u * Real.exp (-(2 * σ ^ 2)⁻¹ * u ^ 2)) :=
    (integrable_mul_exp_neg_mul_sq hb).const_mul _
  have h2 : Integrable fun t : ℝ ↦
      (1 / (Real.sqrt (2 * Real.pi) * σ)) * ((t - μ) * Real.exp (-(2 * σ ^ 2)⁻¹ * (t - μ) ^ 2)) :=
    h1.comp_sub_right μ
  have h3 : Integrable fun t : ℝ ↦
      (1 / (Real.sqrt (2 * Real.pi) * σ)) * ((t - μ) * Real.exp (-(2 * σ ^ 2)⁻¹ * (t - μ) ^ 2)) +
        μ * gaussDensity μ σ t :=
    h2.add ((integrable_gaussDensity μ hσ).const_mul μ)
  refine h3.congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only [gaussDensity]
  have hexp : -(2 * σ ^ 2)⁻¹ * (t - μ) ^ 2 = -(t - μ) ^ 2 / (2 * σ ^ 2) := by ring
  rw [hexp]
  ring

/-- Integrability of `t ↦ t ^ 2 * gaussDensity μ σ t` for `0 < σ`. -/
theorem integrable_sq_mul_gaussDensity (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable fun t : ℝ ↦ t ^ 2 * gaussDensity μ σ t := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have h1 : Integrable fun u : ℝ ↦
      (1 / (Real.sqrt (2 * Real.pi) * σ)) * (u ^ 2 * Real.exp (-(2 * σ ^ 2)⁻¹ * u ^ 2)) :=
    (integrable_sq_mul_exp_neg_mul_sq hb).const_mul _
  have h2 : Integrable fun t : ℝ ↦
      (1 / (Real.sqrt (2 * Real.pi) * σ)) *
        ((t - μ) ^ 2 * Real.exp (-(2 * σ ^ 2)⁻¹ * (t - μ) ^ 2)) :=
    h1.comp_sub_right μ
  have h3 : Integrable fun t : ℝ ↦
      (1 / (Real.sqrt (2 * Real.pi) * σ)) *
        ((t - μ) ^ 2 * Real.exp (-(2 * σ ^ 2)⁻¹ * (t - μ) ^ 2)) +
        ((2 * μ) * (t * gaussDensity μ σ t) - μ ^ 2 * gaussDensity μ σ t) :=
    h2.add (((integrable_mul_gaussDensity μ hσ).const_mul (2 * μ)).sub
      ((integrable_gaussDensity μ hσ).const_mul (μ ^ 2)))
  refine h3.congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only [gaussDensity]
  have hexp : -(2 * σ ^ 2)⁻¹ * (t - μ) ^ 2 = -(t - μ) ^ 2 / (2 * σ ^ 2) := by ring
  rw [hexp]
  ring

private lemma integral_fn_mul_gaussDensity_shift (g : ℝ → ℝ) (μ σ : ℝ) :
    (∫ t : ℝ, g (t - μ) * gaussDensity μ σ t) =
      (1 / (Real.sqrt (2 * Real.pi) * σ)) *
        ∫ u : ℝ, g u * Real.exp (-(2 * σ ^ 2)⁻¹ * u ^ 2) := by
  rw [← integral_sub_right_eq_self (fun u : ℝ ↦ g u * Real.exp (-(2 * σ ^ 2)⁻¹ * u ^ 2)) μ,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only [gaussDensity]
  have hexp : -(2 * σ ^ 2)⁻¹ * (t - μ) ^ 2 = -(t - μ) ^ 2 / (2 * σ ^ 2) := by ring
  rw [hexp]
  ring

private lemma sqrt_pi_div_inv_two_mul_sq {σ : ℝ} (hσ : 0 < σ) :
    Real.sqrt (Real.pi / (2 * σ ^ 2)⁻¹) = Real.sqrt (2 * Real.pi) * σ := by
  rw [div_inv_eq_mul, show Real.pi * (2 * σ ^ 2) = (2 * Real.pi) * σ ^ 2 by ring,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_sq hσ.le]

/-- The one-dimensional Gaussian density `gaussDensity μ σ` integrates to `1` on `ℝ` for `0 < σ`. -/
theorem integral_gaussDensity_eq_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ t : ℝ, gaussDensity μ σ t) = 1 := by
  have h1 := integral_fn_mul_gaussDensity_shift (fun _ ↦ 1) μ σ
  simp only [one_mul] at h1
  rw [h1, integral_gaussian, sqrt_pi_div_inv_two_mul_sq hσ]
  exact one_div_mul_cancel (by positivity)

/-- The first moment of `gaussDensity μ σ` equals `μ` for `0 < σ`. -/
theorem integral_mul_gaussDensity_eq_mean (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ t : ℝ, t * gaussDensity μ σ t) = μ := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have hshift : (∫ t : ℝ, (t - μ) * gaussDensity μ σ t) = 0 := by
    rw [integral_fn_mul_gaussDensity_shift (fun u ↦ u) μ σ,
      integral_mul_exp_neg_mul_sq_eq_zero hb, mul_zero]
  have hdecomp :
      (∫ t : ℝ, t * gaussDensity μ σ t) =
        (∫ t : ℝ, (t - μ) * gaussDensity μ σ t) + μ * ∫ t : ℝ, gaussDensity μ σ t := by
    have hsub : Integrable fun t : ℝ ↦ (t - μ) * gaussDensity μ σ t :=
      ((integrable_mul_gaussDensity μ hσ).sub
        ((integrable_gaussDensity μ hσ).const_mul μ)).congr
        (Eventually.of_forall fun t ↦ by simp only [Pi.sub_apply]; ring)
    rw [← integral_const_mul, ← integral_add hsub ((integrable_gaussDensity μ hσ).const_mul μ)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only; ring)
  rw [hdecomp, hshift, integral_gaussDensity_eq_one μ hσ, zero_add, mul_one]

/-- The second moment of `gaussDensity μ σ` equals `σ ^ 2 + μ ^ 2` for `0 < σ`. -/
theorem integral_sq_mul_gaussDensity_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ t : ℝ, t ^ 2 * gaussDensity μ σ t) = σ ^ 2 + μ ^ 2 := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have hvar : (∫ t : ℝ, (t - μ) ^ 2 * gaussDensity μ σ t) = σ ^ 2 := by
    rw [integral_fn_mul_gaussDensity_shift (fun u ↦ u ^ 2) μ σ,
      integral_sq_mul_exp_neg_mul_sq_eq hb, sqrt_pi_div_inv_two_mul_sq hσ]
    have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have hσ_ne : σ ≠ 0 := hσ.ne'
    field_simp [hpi_ne, hσ_ne]
  have hsub_int : Integrable fun t : ℝ ↦ (t - μ) ^ 2 * gaussDensity μ σ t := by
    have h1 : Integrable fun t : ℝ ↦
        t ^ 2 * gaussDensity μ σ t - (2 * μ) * (t * gaussDensity μ σ t) +
          μ ^ 2 * gaussDensity μ σ t :=
      ((integrable_sq_mul_gaussDensity μ hσ).sub
        ((integrable_mul_gaussDensity μ hσ).const_mul (2 * μ))).add
        ((integrable_gaussDensity μ hσ).const_mul (μ ^ 2))
    exact h1.congr (Eventually.of_forall fun t ↦ by dsimp only; ring)
  have hlin_int : Integrable fun t : ℝ ↦
      (2 * μ) * (t * gaussDensity μ σ t) - μ ^ 2 * gaussDensity μ σ t :=
    ((integrable_mul_gaussDensity μ hσ).const_mul (2 * μ)).sub
      ((integrable_gaussDensity μ hσ).const_mul (μ ^ 2))
  have hdecomp :
      (∫ t : ℝ, t ^ 2 * gaussDensity μ σ t) =
        (∫ t : ℝ, (t - μ) ^ 2 * gaussDensity μ σ t) +
          ((2 * μ) * (∫ t : ℝ, t * gaussDensity μ σ t) -
            μ ^ 2 * ∫ t : ℝ, gaussDensity μ σ t) := by
    rw [← integral_const_mul (2 * μ), ← integral_const_mul (μ ^ 2),
      ← integral_sub ((integrable_mul_gaussDensity μ hσ).const_mul (2 * μ))
        ((integrable_gaussDensity μ hσ).const_mul (μ ^ 2)),
      ← integral_add hsub_int hlin_int]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only; ring)
  rw [hdecomp, hvar, integral_mul_gaussDensity_eq_mean μ hσ,
    integral_gaussDensity_eq_one μ hσ]
  ring

/-- Right marginal integral of `bivarGaussDensity`: integrating out `y` yields the marginal
Gaussian density `gaussDensity 0 σ_X x`. -/
theorem integral_bivarGaussDensity_right {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) (x : ℝ) :
    (∫ y : ℝ, bivarGaussDensity σ_X σ_Y ρ x y) = gaussDensity 0 σ_X x := by
  have hσ_cond : 0 < σ_Y * Real.sqrt (1 - ρ ^ 2) :=
    mul_pos hσY (Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one hρ))
  simp_rw [bivarGaussDensity_eq_mul_cond hσX hσY hρ x, integral_const_mul,
    integral_gaussDensity_eq_one _ hσ_cond, mul_one]

/-- Left marginal integral of `bivarGaussDensity`: integrating out `x` yields the marginal
Gaussian density `gaussDensity 0 σ_Y y`. -/
theorem integral_bivarGaussDensity_left {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) (y : ℝ) :
    (∫ x : ℝ, bivarGaussDensity σ_X σ_Y ρ x y) = gaussDensity 0 σ_Y y := by
  simp_rw [bivarGaussDensity_symm σ_X σ_Y ρ _ y]
  exact integral_bivarGaussDensity_right hσY hσX hρ y

/-- Conditional first moment integral of `Y` given `X = x` under `bivarGaussDensity`. -/
theorem integral_mul_bivarGaussDensity_right {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) (x : ℝ) :
    (∫ y : ℝ, y * bivarGaussDensity σ_X σ_Y ρ x y) =
      gaussDensity 0 σ_X x * (ρ * (σ_Y / σ_X) * x) := by
  have hσ_cond : 0 < σ_Y * Real.sqrt (1 - ρ ^ 2) :=
    mul_pos hσY (Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one hρ))
  have hcongr :
      (∫ y : ℝ, y * bivarGaussDensity σ_X σ_Y ρ x y) =
        gaussDensity 0 σ_X x *
          ∫ y : ℝ, y * gaussDensity (ρ * (σ_Y / σ_X) * x) (σ_Y * Real.sqrt (1 - ρ ^ 2)) y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [bivarGaussDensity_eq_mul_cond hσX hσY hρ x y]
    ring
  rw [hcongr, integral_mul_gaussDensity_eq_mean _ hσ_cond]

/-- Conditional first moment integral of `X` given `Y = y` under `bivarGaussDensity`. -/
theorem integral_mul_bivarGaussDensity_left {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) (y : ℝ) :
    (∫ x : ℝ, x * bivarGaussDensity σ_X σ_Y ρ x y) =
      gaussDensity 0 σ_Y y * (ρ * (σ_X / σ_Y) * y) := by
  simp_rw [bivarGaussDensity_symm σ_X σ_Y ρ _ y]
  exact integral_mul_bivarGaussDensity_right hσY hσX hρ y

/-- Conditional second moment `w_X(x) = E[Y² | X = x]` for the correlated bivariate Gaussian model:
`σ_Y² (1 - ρ²) + ρ² (σ_Y² / σ_X²) x²`. -/
def gaussCondSecondMomentX (σ_X σ_Y ρ x : ℝ) : ℝ :=
  σ_Y ^ 2 * (1 - ρ ^ 2) + ρ ^ 2 * (σ_Y ^ 2 / σ_X ^ 2) * x ^ 2

/-- Defining formula for `gaussCondSecondMomentX`. -/
theorem gaussCondSecondMomentX_def (σ_X σ_Y ρ x : ℝ) :
    gaussCondSecondMomentX σ_X σ_Y ρ x =
      σ_Y ^ 2 * (1 - ρ ^ 2) + ρ ^ 2 * (σ_Y ^ 2 / σ_X ^ 2) * x ^ 2 := by
  rfl

/-- Conditional second moment `w_Y(y) = E[X² | Y = y]` for the correlated bivariate Gaussian model:
`σ_X² (1 - ρ²) + ρ² (σ_X² / σ_Y²) y²`. -/
def gaussCondSecondMomentY (σ_X σ_Y ρ y : ℝ) : ℝ :=
  σ_X ^ 2 * (1 - ρ ^ 2) + ρ ^ 2 * (σ_X ^ 2 / σ_Y ^ 2) * y ^ 2

/-- Defining formula for `gaussCondSecondMomentY`. -/
theorem gaussCondSecondMomentY_def (σ_X σ_Y ρ y : ℝ) :
    gaussCondSecondMomentY σ_X σ_Y ρ y =
      σ_X ^ 2 * (1 - ρ ^ 2) + ρ ^ 2 * (σ_X ^ 2 / σ_Y ^ 2) * y ^ 2 := by
  rfl

/-- Unnormalized conditional second moment integral `∫ y, y² f_{X,Y}(x, y) = f_X(x) w_X(x)` for the
correlated bivariate Gaussian model. -/
theorem integral_sq_mul_bivarGaussDensity_right {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) (x : ℝ) :
    (∫ y : ℝ, y ^ 2 * bivarGaussDensity σ_X σ_Y ρ x y) =
      gaussDensity 0 σ_X x * gaussCondSecondMomentX σ_X σ_Y ρ x := by
  have h1ρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  have hσ_cond : 0 < σ_Y * Real.sqrt (1 - ρ ^ 2) :=
    mul_pos hσY (Real.sqrt_pos.mpr h1ρ)
  have hcongr :
      (∫ y : ℝ, y ^ 2 * bivarGaussDensity σ_X σ_Y ρ x y) =
        gaussDensity 0 σ_X x *
          ∫ y : ℝ, y ^ 2 * gaussDensity (ρ * (σ_Y / σ_X) * x) (σ_Y * Real.sqrt (1 - ρ ^ 2)) y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [bivarGaussDensity_eq_mul_cond hσX hσY hρ x y]
    ring
  rw [hcongr, integral_sq_mul_gaussDensity_eq _ hσ_cond]
  congr 1
  unfold gaussCondSecondMomentX
  rw [mul_pow, Real.sq_sqrt h1ρ.le]
  ring

/-- Unnormalized conditional second moment integral `∫ x, x² f_{X,Y}(x, y) = f_Y(y) w_Y(y)` for the
correlated bivariate Gaussian model. -/
theorem integral_sq_mul_bivarGaussDensity_left {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) (y : ℝ) :
    (∫ x : ℝ, x ^ 2 * bivarGaussDensity σ_X σ_Y ρ x y) =
      gaussDensity 0 σ_Y y * gaussCondSecondMomentY σ_X σ_Y ρ y := by
  simp_rw [bivarGaussDensity_symm σ_X σ_Y ρ _ y]
  exact integral_sq_mul_bivarGaussDensity_right hσY hσX hρ y

/-- Closed-form conditional second moment `w_X(x) = E[Y² | X = x]` for the correlated bivariate
Gaussian density. -/
theorem condSecondMomentX_bivarGauss {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) (x : ℝ) :
    (∫ y : ℝ, y ^ 2 * bivarGaussDensity σ_X σ_Y ρ x y) /
        (∫ y : ℝ, bivarGaussDensity σ_X σ_Y ρ x y) =
      gaussCondSecondMomentX σ_X σ_Y ρ x := by
  rw [integral_sq_mul_bivarGaussDensity_right hσX hσY hρ x,
    integral_bivarGaussDensity_right hσX hσY hρ x,
    mul_div_cancel_left₀ _ (gaussDensity_pos 0 hσX x).ne']

/-- Closed-form conditional second moment `w_Y(y) = E[X² | Y = y]` for the correlated bivariate
Gaussian density. -/
theorem condSecondMomentY_bivarGauss {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) (y : ℝ) :
    (∫ x : ℝ, x ^ 2 * bivarGaussDensity σ_X σ_Y ρ x y) /
        (∫ x : ℝ, bivarGaussDensity σ_X σ_Y ρ x y) =
      gaussCondSecondMomentY σ_X σ_Y ρ y := by
  rw [integral_sq_mul_bivarGaussDensity_left hσX hσY hρ y,
    integral_bivarGaussDensity_left hσX hσY hρ y,
    mul_div_cancel_left₀ _ (gaussDensity_pos 0 hσY y).ne']

/-! ### Part 2: Closed-Form Asymptotically Optimal Point Density and High-Rate Constant -/

/-- Unnormalized optimal Gaussian point-density kernel in the standardized variable `u = x / σ_X`:
`exp(-u² / 6) ((1 - ρ²) + ρ² u²)^(1/3)`. -/
def gaussDensityKernel (ρ u : ℝ) : ℝ :=
  Real.exp (-u ^ 2 / 6) * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2) ^ ((1 : ℝ) / 3)

/-- Defining formula for `gaussDensityKernel`. -/
theorem gaussDensityKernel_def (ρ u : ℝ) :
    gaussDensityKernel ρ u =
      Real.exp (-u ^ 2 / 6) * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2) ^ ((1 : ℝ) / 3) := by
  rfl

/-- Even symmetry of `gaussDensityKernel`. -/
@[simp]
theorem gaussDensityKernel_neg (ρ u : ℝ) :
    gaussDensityKernel ρ (-u) = gaussDensityKernel ρ u := by
  unfold gaussDensityKernel
  rw [neg_sq]

private lemma quad_factor_pos {ρ : ℝ} (hρ : |ρ| < 1) (u : ℝ) :
    0 < (1 - ρ ^ 2) + ρ ^ 2 * u ^ 2 := by
  have h1ρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  have h2 : 0 ≤ ρ ^ 2 * u ^ 2 := by positivity
  linarith

/-- Strict positivity of `gaussDensityKernel ρ u` for `|ρ| < 1`. -/
theorem gaussDensityKernel_pos {ρ : ℝ} (hρ : |ρ| < 1) (u : ℝ) :
    0 < gaussDensityKernel ρ u :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (quad_factor_pos hρ u) _)

/-- Nonnegativity of `gaussDensityKernel ρ u` for `|ρ| < 1`. -/
theorem gaussDensityKernel_nonneg {ρ : ℝ} (hρ : |ρ| < 1) (u : ℝ) :
    0 ≤ gaussDensityKernel ρ u :=
  (gaussDensityKernel_pos hρ u).le

/-- Continuity of `gaussDensityKernel ρ`. -/
theorem continuous_gaussDensityKernel (ρ : ℝ) :
    Continuous (gaussDensityKernel ρ) := by
  unfold gaussDensityKernel
  refine (Real.continuous_exp.comp ?_).mul (Continuous.rpow_const ?_ (fun _ ↦ Or.inr (by norm_num)))
  · fun_prop
  · fun_prop

/-- Integrability of `gaussDensityKernel ρ` on `ℝ` for `|ρ| < 1`. -/
theorem integrable_gaussDensityKernel {ρ : ℝ} (hρ : |ρ| < 1) :
    Integrable (gaussDensityKernel ρ) := by
  have hb : 0 < (6 : ℝ)⁻¹ := by norm_num
  have hdom : Integrable fun u : ℝ ↦
      Real.exp (-(6 : ℝ)⁻¹ * u ^ 2) + u ^ 2 * Real.exp (-(6 : ℝ)⁻¹ * u ^ 2) :=
    (integrable_exp_neg_mul_sq hb).add (integrable_sq_mul_exp_neg_mul_sq hb)
  refine hdom.mono' (continuous_gaussDensityKernel ρ).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (gaussDensityKernel_nonneg hρ u)]
  unfold gaussDensityKernel
  have hquad_pos : 0 ≤ (1 - ρ ^ 2) + ρ ^ 2 * u ^ 2 := (quad_factor_pos hρ u).le
  have hρ_le : ρ ^ 2 ≤ 1 := by
    have h1 : ρ ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hρ)
    linarith
  have hquad_le : (1 - ρ ^ 2) + ρ ^ 2 * u ^ 2 ≤ 1 + u ^ 2 := by
    nlinarith [sq_nonneg u]
  have hrpow_le : ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2) ^ ((1 : ℝ) / 3) ≤ 1 + u ^ 2 := by
    calc
      ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2) ^ ((1 : ℝ) / 3) ≤ (1 + u ^ 2) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow hquad_pos hquad_le (by norm_num)
      _ ≤ (1 + u ^ 2) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg u]) (by norm_num)
      _ = 1 + u ^ 2 := Real.rpow_one _
  calc
    Real.exp (-u ^ 2 / 6) * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2) ^ ((1 : ℝ) / 3) ≤
        Real.exp (-u ^ 2 / 6) * (1 + u ^ 2) :=
      mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos _).le
    _ = Real.exp (-(6 : ℝ)⁻¹ * u ^ 2) + u ^ 2 * Real.exp (-(6 : ℝ)⁻¹ * u ^ 2) := by
      have hexp : -u ^ 2 / 6 = -(6 : ℝ)⁻¹ * u ^ 2 := by ring
      rw [hexp]
      ring

/-- Normalizer integral `J(ρ) = ∫ u, exp(-u² / 6) ((1 - ρ²) + ρ² u²)^(1/3)`. -/
def gaussNormalizerJ (ρ : ℝ) : ℝ :=
  ∫ u : ℝ, gaussDensityKernel ρ u

/-- Defining formula for `gaussNormalizerJ`. -/
theorem gaussNormalizerJ_def (ρ : ℝ) :
    gaussNormalizerJ ρ = ∫ u : ℝ, gaussDensityKernel ρ u := by
  rfl

/-- Strict positivity of the normalizer integral `gaussNormalizerJ ρ` for `|ρ| < 1`. -/
theorem gaussNormalizerJ_pos {ρ : ℝ} (hρ : |ρ| < 1) :
    0 < gaussNormalizerJ ρ := by
  unfold gaussNormalizerJ
  rw [← setIntegral_univ,
    setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall (gaussDensityKernel_nonneg hρ))
      (integrable_gaussDensityKernel hρ).integrableOn]
  have hsup : Function.support (gaussDensityKernel ρ) ∩ univ = univ :=
    inter_eq_right.mpr fun u _ ↦ (gaussDensityKernel_pos hρ u).ne'
  rw [hsup, Real.volume_univ]
  exact ENNReal.zero_lt_top

/-- Normalized optimal companding point density `λ*(u)` in the standardized coordinate
`u = x / σ_X`. -/
def gaussOptimalDensityNorm (ρ u : ℝ) : ℝ :=
  gaussDensityKernel ρ u / gaussNormalizerJ ρ

/-- Defining formula for `gaussOptimalDensityNorm`. -/
theorem gaussOptimalDensityNorm_def (ρ u : ℝ) :
    gaussOptimalDensityNorm ρ u = gaussDensityKernel ρ u / gaussNormalizerJ ρ := by
  rfl

/-- Even symmetry of `gaussOptimalDensityNorm`. -/
@[simp]
theorem gaussOptimalDensityNorm_neg (ρ u : ℝ) :
    gaussOptimalDensityNorm ρ (-u) = gaussOptimalDensityNorm ρ u := by
  simp [gaussOptimalDensityNorm]

/-- Strict positivity of `gaussOptimalDensityNorm ρ u` for `|ρ| < 1`. -/
theorem gaussOptimalDensityNorm_pos {ρ : ℝ} (hρ : |ρ| < 1) (u : ℝ) :
    0 < gaussOptimalDensityNorm ρ u :=
  div_pos (gaussDensityKernel_pos hρ u) (gaussNormalizerJ_pos hρ)

/-- Nonnegativity of `gaussOptimalDensityNorm ρ u` for `|ρ| < 1`. -/
theorem gaussOptimalDensityNorm_nonneg {ρ : ℝ} (hρ : |ρ| < 1) (u : ℝ) :
    0 ≤ gaussOptimalDensityNorm ρ u :=
  (gaussOptimalDensityNorm_pos hρ u).le

/-- The normalized optimal point density `gaussOptimalDensityNorm ρ` integrates to `1` on `ℝ` for
`|ρ| < 1`. -/
theorem integral_gaussOptimalDensityNorm_eq_one {ρ : ℝ} (hρ : |ρ| < 1) :
    (∫ u : ℝ, gaussOptimalDensityNorm ρ u) = 1 := by
  unfold gaussOptimalDensityNorm
  rw [integral_div, ← gaussNormalizerJ_def, div_self (gaussNormalizerJ_pos hρ).ne']

/-- Closed-form asymptotically optimal companding point density `λ_X*(x)` for a Gaussian factor
with standard deviation `σ_X` and correlation `ρ`. -/
def gaussOptimalDensityX (σ_X ρ x : ℝ) : ℝ :=
  (Real.exp (-x ^ 2 / (6 * σ_X ^ 2)) * ((1 - ρ ^ 2) + ρ ^ 2 * (x ^ 2 / σ_X ^ 2)) ^ ((1 : ℝ) / 3)) /
    (∫ t : ℝ,
      Real.exp (-t ^ 2 / (6 * σ_X ^ 2)) *
        ((1 - ρ ^ 2) + ρ ^ 2 * (t ^ 2 / σ_X ^ 2)) ^ ((1 : ℝ) / 3))

/-- Defining formula for `gaussOptimalDensityX`. -/
theorem gaussOptimalDensityX_def (σ_X ρ x : ℝ) :
    gaussOptimalDensityX σ_X ρ x =
      (Real.exp (-x ^ 2 / (6 * σ_X ^ 2)) *
          ((1 - ρ ^ 2) + ρ ^ 2 * (x ^ 2 / σ_X ^ 2)) ^ ((1 : ℝ) / 3)) /
        (∫ t : ℝ,
          Real.exp (-t ^ 2 / (6 * σ_X ^ 2)) *
            ((1 - ρ ^ 2) + ρ ^ 2 * (t ^ 2 / σ_X ^ 2)) ^ ((1 : ℝ) / 3)) := by
  rfl

/-- Closed-form asymptotically optimal companding point density `λ_Y*(y)` for a Gaussian factor
with standard deviation `σ_Y` and correlation `ρ`. -/
def gaussOptimalDensityY (σ_Y ρ y : ℝ) : ℝ :=
  gaussOptimalDensityX σ_Y ρ y

/-- Defining formula for `gaussOptimalDensityY`. -/
theorem gaussOptimalDensityY_def (σ_Y ρ y : ℝ) :
    gaussOptimalDensityY σ_Y ρ y = gaussOptimalDensityX σ_Y ρ y := by
  rfl

private lemma gaussDensityKernel_div_eq (σ_X ρ x : ℝ) :
    Real.exp (-x ^ 2 / (6 * σ_X ^ 2)) *
        ((1 - ρ ^ 2) + ρ ^ 2 * (x ^ 2 / σ_X ^ 2)) ^ ((1 : ℝ) / 3) =
      gaussDensityKernel ρ (x / σ_X) := by
  unfold gaussDensityKernel
  rw [div_pow]
  congr 2
  ring

private lemma integral_gaussDensityKernel_div {σ_X : ℝ} (hσX : 0 < σ_X) (ρ : ℝ) :
    (∫ t : ℝ,
        Real.exp (-t ^ 2 / (6 * σ_X ^ 2)) *
          ((1 - ρ ^ 2) + ρ ^ 2 * (t ^ 2 / σ_X ^ 2)) ^ ((1 : ℝ) / 3)) =
      σ_X * gaussNormalizerJ ρ := by
  simp_rw [gaussDensityKernel_div_eq]
  rw [Measure.integral_comp_div (gaussDensityKernel ρ) σ_X, smul_eq_mul,
    abs_of_pos hσX, gaussNormalizerJ_def]

/-- Scaling relation expressing `gaussOptimalDensityX σ_X ρ x` in terms of the standardized density
`gaussOptimalDensityNorm ρ (x / σ_X) / σ_X`. -/
theorem gaussOptimalDensityX_eq_norm_div {σ_X : ℝ} (hσX : 0 < σ_X) (ρ x : ℝ) :
    gaussOptimalDensityX σ_X ρ x = gaussOptimalDensityNorm ρ (x / σ_X) / σ_X := by
  unfold gaussOptimalDensityX gaussOptimalDensityNorm
  rw [integral_gaussDensityKernel_div hσX ρ, gaussDensityKernel_div_eq,
    div_div, mul_comm σ_X]

/-- The scaled optimal point density `gaussOptimalDensityX σ_X ρ` integrates to `1` on `ℝ` for
`0 < σ_X` and `|ρ| < 1`. -/
theorem integral_gaussOptimalDensityX_eq_one {σ_X ρ : ℝ} (hσX : 0 < σ_X) (hρ : |ρ| < 1) :
    (∫ x : ℝ, gaussOptimalDensityX σ_X ρ x) = 1 := by
  simp_rw [gaussOptimalDensityX_eq_norm_div hσX ρ]
  rw [integral_div, Measure.integral_comp_div (gaussOptimalDensityNorm ρ) σ_X,
    smul_eq_mul, abs_of_pos hσX, integral_gaussOptimalDensityNorm_eq_one hρ,
    mul_one, div_self hσX.ne']

private lemma one_third_rpow_gaussDensity_mul_condSecondMoment {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) (x : ℝ) :
    (gaussDensity 0 σ_X x * gaussCondSecondMomentX σ_X σ_Y ρ x) ^ ((1 : ℝ) / 3) =
      (2 * Real.pi) ^ (-(1 : ℝ) / 6) * σ_X ^ (-(1 : ℝ) / 3) * σ_Y ^ ((2 : ℝ) / 3) *
        (Real.exp (-x ^ 2 / (6 * σ_X ^ 2)) *
          ((1 - ρ ^ 2) + ρ ^ 2 * (x ^ 2 / σ_X ^ 2)) ^ ((1 : ℝ) / 3)) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hquad : 0 < (1 - ρ ^ 2) + ρ ^ 2 * (x ^ 2 / σ_X ^ 2) := by
    simpa [div_pow] using quad_factor_pos hρ (x / σ_X)
  have hfac :
      gaussDensity 0 σ_X x * gaussCondSecondMomentX σ_X σ_Y ρ x =
        ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * σ_X ^ (-1 : ℝ) * σ_Y ^ (2 : ℝ)) *
          (Real.exp (-x ^ 2 / (2 * σ_X ^ 2)) * ((1 - ρ ^ 2) + ρ ^ 2 * (x ^ 2 / σ_X ^ 2))) := by
    unfold gaussDensity gaussCondSecondMomentX
    rw [sub_zero,
      show (2 * Real.pi) ^ (-(1 : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi.le]; ring_nf,
      Real.rpow_neg_one, Real.rpow_two]
    ring
  rw [hfac,
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (Real.exp_pos _).le hquad.le,
    ← Real.rpow_mul h2pi.le, ← Real.rpow_mul hσX.le, ← Real.rpow_mul hσY.le,
    ← Real.exp_mul]
  congr 3
  · norm_num
  · norm_num
  · norm_num
  · ring

/-- Closed-form asymptotically optimal companding point density `λ_X*(x)` for the correlated
bivariate Gaussian model: normalizing `(f_X(x) w_X(x))^(1/3)` yields `gaussOptimalDensityX σ_X ρ x`.
-/
theorem thm_closedform_density_X {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) (x : ℝ) :
    let f_X : ℝ → ℝ := fun t ↦ ∫ y : ℝ, bivarGaussDensity σ_X σ_Y ρ t y
    let w_X : ℝ → ℝ := fun t ↦ (∫ y : ℝ, y ^ 2 * bivarGaussDensity σ_X σ_Y ρ t y) / f_X t
    (f_X x * w_X x) ^ ((1 : ℝ) / 3) / (∫ t : ℝ, (f_X t * w_X t) ^ ((1 : ℝ) / 3)) =
      gaussOptimalDensityX σ_X ρ x := by
  intro f_X w_X
  have hfw : ∀ t : ℝ, (f_X t * w_X t) ^ ((1 : ℝ) / 3) =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 6) * σ_X ^ (-(1 : ℝ) / 3) * σ_Y ^ ((2 : ℝ) / 3)) *
        (Real.exp (-t ^ 2 / (6 * σ_X ^ 2)) *
          ((1 - ρ ^ 2) + ρ ^ 2 * (t ^ 2 / σ_X ^ 2)) ^ ((1 : ℝ) / 3)) := fun t ↦ by
    dsimp [f_X, w_X]
    rw [condSecondMomentX_bivarGauss hσX hσY hρ t,
      integral_bivarGaussDensity_right hσX hσY hρ t,
      one_third_rpow_gaussDensity_mul_condSecondMoment hσX hσY hρ t]
  have hc_ne :
      (2 * Real.pi) ^ (-(1 : ℝ) / 6) * σ_X ^ (-(1 : ℝ) / 3) * σ_Y ^ ((2 : ℝ) / 3) ≠ 0 := by
    positivity
  simp_rw [hfw, integral_const_mul]
  rw [mul_div_mul_left _ _ hc_ne]
  rfl

/-- Closed-form asymptotically optimal companding point density `λ_Y*(y)` for the correlated
bivariate Gaussian model: normalizing `(f_Y(y) w_Y(y))^(1/3)` yields `gaussOptimalDensityY σ_Y ρ y`.
-/
theorem thm_closedform_density_Y {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) (y : ℝ) :
    let f_Y : ℝ → ℝ := fun t ↦ ∫ x : ℝ, bivarGaussDensity σ_X σ_Y ρ x t
    let w_Y : ℝ → ℝ := fun t ↦ (∫ x : ℝ, x ^ 2 * bivarGaussDensity σ_X σ_Y ρ x t) / f_Y t
    (f_Y y * w_Y y) ^ ((1 : ℝ) / 3) / (∫ t : ℝ, (f_Y t * w_Y t) ^ ((1 : ℝ) / 3)) =
      gaussOptimalDensityY σ_Y ρ y := by
  simp_rw [bivarGaussDensity_symm σ_X σ_Y ρ]
  exact thm_closedform_density_X hσY hσX hρ y

/-- Exact evaluation of the one-third-power integral `∫ x, (f_X(x) w_X(x))^(1/3)` in terms of the
normalizer `gaussNormalizerJ ρ`. -/
theorem integral_rpow_one_third_bivarGauss_X {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) :
    let f_X : ℝ → ℝ := fun t ↦ ∫ y : ℝ, bivarGaussDensity σ_X σ_Y ρ t y
    let w_X : ℝ → ℝ := fun t ↦ (∫ y : ℝ, y ^ 2 * bivarGaussDensity σ_X σ_Y ρ t y) / f_X t
    (∫ x : ℝ, (f_X x * w_X x) ^ ((1 : ℝ) / 3)) =
      (2 * Real.pi) ^ (-(1 : ℝ) / 6) * σ_X ^ ((2 : ℝ) / 3) * σ_Y ^ ((2 : ℝ) / 3) *
        gaussNormalizerJ ρ := by
  intro f_X w_X
  have hfw : ∀ t : ℝ, (f_X t * w_X t) ^ ((1 : ℝ) / 3) =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 6) * σ_X ^ (-(1 : ℝ) / 3) * σ_Y ^ ((2 : ℝ) / 3)) *
        (Real.exp (-t ^ 2 / (6 * σ_X ^ 2)) *
          ((1 - ρ ^ 2) + ρ ^ 2 * (t ^ 2 / σ_X ^ 2)) ^ ((1 : ℝ) / 3)) := fun t ↦ by
    dsimp [f_X, w_X]
    rw [condSecondMomentX_bivarGauss hσX hσY hρ t,
      integral_bivarGaussDensity_right hσX hσY hρ t,
      one_third_rpow_gaussDensity_mul_condSecondMoment hσX hσY hρ t]
  simp_rw [hfw, integral_const_mul, integral_gaussDensityKernel_div hσX ρ]
  have hpow : σ_X ^ (-(1 : ℝ) / 3) * σ_X = σ_X ^ ((2 : ℝ) / 3) := by
    nth_rw 2 [← Real.rpow_one σ_X]
    rw [← Real.rpow_add hσX]
    norm_num
  calc
    (2 * Real.pi) ^ (-(1 : ℝ) / 6) * σ_X ^ (-(1 : ℝ) / 3) * σ_Y ^ ((2 : ℝ) / 3) *
        (σ_X * gaussNormalizerJ ρ) =
        (2 * Real.pi) ^ (-(1 : ℝ) / 6) * (σ_X ^ (-(1 : ℝ) / 3) * σ_X) * σ_Y ^ ((2 : ℝ) / 3) *
          gaussNormalizerJ ρ := by ring
    _ = (2 * Real.pi) ^ (-(1 : ℝ) / 6) * σ_X ^ ((2 : ℝ) / 3) * σ_Y ^ ((2 : ℝ) / 3) *
          gaussNormalizerJ ρ := by rw [hpow]

/-- Exact evaluation of the one-third-power integral `∫ y, (f_Y(y) w_Y(y))^(1/3)` in terms of the
normalizer `gaussNormalizerJ ρ`. -/
theorem integral_rpow_one_third_bivarGauss_Y {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) :
    let f_Y : ℝ → ℝ := fun t ↦ ∫ x : ℝ, bivarGaussDensity σ_X σ_Y ρ x t
    let w_Y : ℝ → ℝ := fun t ↦ (∫ x : ℝ, x ^ 2 * bivarGaussDensity σ_X σ_Y ρ x t) / f_Y t
    (∫ y : ℝ, (f_Y y * w_Y y) ^ ((1 : ℝ) / 3)) =
      (2 * Real.pi) ^ (-(1 : ℝ) / 6) * σ_X ^ ((2 : ℝ) / 3) * σ_Y ^ ((2 : ℝ) / 3) *
        gaussNormalizerJ ρ := by
  simp_rw [bivarGaussDensity_symm σ_X σ_Y ρ]
  have h := integral_rpow_one_third_bivarGauss_X hσY hσX hρ
  dsimp at h ⊢
  rw [h]
  ring

/-- Gaussian high-rate constant for matrix multiplication MSE at equal quantization rates
`K_X = K_Y = K`: the Panter-Dite constant evaluates to
`(m * k * n * σ_X² * σ_Y² / (6 * √(2π))) * J(ρ)³`. -/
theorem cor_gaussian_constant (m k n : ℕ) {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) :
    let f_X : ℝ → ℝ := fun t ↦ ∫ y : ℝ, bivarGaussDensity σ_X σ_Y ρ t y
    let w_X : ℝ → ℝ := fun t ↦ (∫ y : ℝ, y ^ 2 * bivarGaussDensity σ_X σ_Y ρ t y) / f_X t
    let f_Y : ℝ → ℝ := fun t ↦ ∫ x : ℝ, bivarGaussDensity σ_X σ_Y ρ x t
    let w_Y : ℝ → ℝ := fun t ↦ (∫ x : ℝ, x ^ 2 * bivarGaussDensity σ_X σ_Y ρ x t) / f_Y t
    (m : ℝ) * (n : ℝ) * (k : ℝ) *
        ((∫ x : ℝ, (f_X x * w_X x) ^ ((1 : ℝ) / 3)) ^ 3 / 12 +
          (∫ y : ℝ, (f_Y y * w_Y y) ^ ((1 : ℝ) / 3)) ^ 3 / 12) =
      ((m : ℝ) * (k : ℝ) * (n : ℝ) * σ_X ^ 2 * σ_Y ^ 2 / (6 * Real.sqrt (2 * Real.pi))) *
        gaussNormalizerJ ρ ^ 3 := by
  intro f_X w_X f_Y w_Y
  have hX : (∫ x : ℝ, (f_X x * w_X x) ^ ((1 : ℝ) / 3)) =
      (2 * Real.pi) ^ (-(1 : ℝ) / 6) * σ_X ^ ((2 : ℝ) / 3) * σ_Y ^ ((2 : ℝ) / 3) *
        gaussNormalizerJ ρ :=
    integral_rpow_one_third_bivarGauss_X hσX hσY hρ
  have hY : (∫ y : ℝ, (f_Y y * w_Y y) ^ ((1 : ℝ) / 3)) =
      (2 * Real.pi) ^ (-(1 : ℝ) / 6) * σ_X ^ ((2 : ℝ) / 3) * σ_Y ^ ((2 : ℝ) / 3) *
        gaussNormalizerJ ρ :=
    integral_rpow_one_third_bivarGauss_Y hσX hσY hρ
  rw [hX, hY]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hcube :
      ((2 * Real.pi) ^ (-(1 : ℝ) / 6) * σ_X ^ ((2 : ℝ) / 3) * σ_Y ^ ((2 : ℝ) / 3) *
          gaussNormalizerJ ρ) ^ 3 =
        (Real.sqrt (2 * Real.pi))⁻¹ * σ_X ^ 2 * σ_Y ^ 2 * gaussNormalizerJ ρ ^ 3 := by
    rw [mul_pow, mul_pow, mul_pow,
      ← Real.rpow_natCast ((2 * Real.pi) ^ (-(1 : ℝ) / 6)) 3,
      ← Real.rpow_natCast (σ_X ^ ((2 : ℝ) / 3)) 3,
      ← Real.rpow_natCast (σ_Y ^ ((2 : ℝ) / 3)) 3,
      ← Real.rpow_mul h2pi.le, ← Real.rpow_mul hσX.le, ← Real.rpow_mul hσY.le]
    have hpi_half : (2 * Real.pi) ^ (-(1 : ℝ) / 6 * (3 : ℕ)) = (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi.le]
      congr 1
      norm_num
    have hσX2 : σ_X ^ ((2 : ℝ) / 3 * (3 : ℕ)) = σ_X ^ 2 := by
      rw [show (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℝ) by norm_num, Real.rpow_two]
    have hσY2 : σ_Y ^ ((2 : ℝ) / 3 * (3 : ℕ)) = σ_Y ^ 2 := by
      rw [show (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℝ) by norm_num, Real.rpow_two]
    rw [hpi_half, hσX2, hσY2]
  rw [hcube]
  ring

/-! ### Part 3: Unimodal-to-Bimodal Phase Transition at `|ρ| = 1 / √3` -/

/-- Log-density shape `ℓ(u) = -u² / 6 + (1/3) log((1 - ρ²) + ρ² u²)` of the optimal companding
density. -/
def gaussLogDensity (ρ u : ℝ) : ℝ :=
  -u ^ 2 / 6 + (1 / 3) * Real.log ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2)

/-- Defining formula for `gaussLogDensity`. -/
theorem gaussLogDensity_def (ρ u : ℝ) :
    gaussLogDensity ρ u = -u ^ 2 / 6 + (1 / 3) * Real.log ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2) := by
  rfl

/-- Even symmetry of `gaussLogDensity`. -/
@[simp]
theorem gaussLogDensity_neg (ρ u : ℝ) :
    gaussLogDensity ρ (-u) = gaussLogDensity ρ u := by
  unfold gaussLogDensity
  rw [neg_sq]

/-- Exponential bridge `exp(ℓ(u)) = gaussDensityKernel ρ u` for `|ρ| < 1`. -/
theorem exp_gaussLogDensity {ρ : ℝ} (hρ : |ρ| < 1) (u : ℝ) :
    Real.exp (gaussLogDensity ρ u) = gaussDensityKernel ρ u := by
  unfold gaussLogDensity gaussDensityKernel
  rw [Real.exp_add, Real.rpow_def_of_pos (quad_factor_pos hρ u), mul_comm (1 / 3 : ℝ)]

/-- Order equivalence between `gaussLogDensity ρ` and `gaussOptimalDensityNorm ρ` for `|ρ| < 1`. -/
theorem gaussOptimalDensityNorm_lt_iff_gaussLogDensity_lt {ρ : ℝ} (hρ : |ρ| < 1) (u₁ u₂ : ℝ) :
    gaussOptimalDensityNorm ρ u₁ < gaussOptimalDensityNorm ρ u₂ ↔
      gaussLogDensity ρ u₁ < gaussLogDensity ρ u₂ := by
  unfold gaussOptimalDensityNorm
  rw [div_lt_div_iff_of_pos_right (gaussNormalizerJ_pos hρ),
    ← exp_gaussLogDensity hρ u₁, ← exp_gaussLogDensity hρ u₂, Real.exp_lt_exp]

/-- Nonzero bimodal peak location `u_peak = √(3 - 1 / ρ²)`. -/
def gaussPeak (ρ : ℝ) : ℝ :=
  Real.sqrt (3 - 1 / ρ ^ 2)

/-- Defining formula for `gaussPeak`. -/
theorem gaussPeak_def (ρ : ℝ) :
    gaussPeak ρ = Real.sqrt (3 - 1 / ρ ^ 2) := by
  rfl

/-- In the bimodal regime `1 / 3 < ρ²`, the peak location `gaussPeak ρ` is strictly positive and
satisfies `gaussPeak ρ ^ 2 = 3 - 1 / ρ²`. -/
theorem gaussPeak_pos_and_sq {ρ : ℝ} (hρ_gt : 1 / 3 < ρ ^ 2) :
    0 < gaussPeak ρ ∧ gaussPeak ρ ^ 2 = 3 - 1 / ρ ^ 2 := by
  have hρ2_pos : 0 < ρ ^ 2 := by linarith
  have hsub : 0 < 3 - 1 / ρ ^ 2 := by
    rw [sub_pos, div_lt_iff₀ hρ2_pos]
    linarith
  exact ⟨Real.sqrt_pos.mpr hsub, Real.sq_sqrt hsub.le⟩

/-- First derivative of `gaussLogDensity ρ` at `u` for `|ρ| < 1`:
`ℓ'(u) = u * (-1/3 + 2 ρ² / (3 ((1 - ρ²) + ρ² u²)))`. -/
theorem hasDerivAt_gaussLogDensity {ρ : ℝ} (hρ : |ρ| < 1) (u : ℝ) :
    HasDerivAt (gaussLogDensity ρ)
      (u * (-1 / 3 + 2 * ρ ^ 2 / (3 * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2)))) u := by
  unfold gaussLogDensity
  have hq_pos : 0 < (1 - ρ ^ 2) + ρ ^ 2 * u ^ 2 := quad_factor_pos hρ u
  have hd1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 6) (-u / 3) u := by
    convert ((hasDerivAt_pow 2 u).neg).div_const 6 using 1
    ring
  have hd_quad : HasDerivAt (fun t : ℝ ↦ (1 - ρ ^ 2) + ρ ^ 2 * t ^ 2) (2 * ρ ^ 2 * u) u := by
    convert ((hasDerivAt_pow 2 u).const_mul (ρ ^ 2)).const_add (1 - ρ ^ 2) using 1
    ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) * Real.log ((1 - ρ ^ 2) + ρ ^ 2 * t ^ 2))
      ((1 / 3 : ℝ) * (2 * ρ ^ 2 * u / ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2))) u :=
    (hd_quad.log hq_pos.ne').const_mul (1 / 3 : ℝ)
  refine (hd1.add hd2).congr_deriv ?_
  rw [ ← div_div, div_right_comm]
  ring

/-- Formula for `deriv (gaussLogDensity ρ) u` for `|ρ| < 1`. -/
theorem deriv_gaussLogDensity {ρ : ℝ} (hρ : |ρ| < 1) (u : ℝ) :
    deriv (gaussLogDensity ρ) u =
      u * (-1 / 3 + 2 * ρ ^ 2 / (3 * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2))) :=
  (hasDerivAt_gaussLogDensity hρ u).deriv

/-- Factored form of `deriv (gaussLogDensity ρ) u` over the positive denominator
`3 ((1 - ρ²) + ρ² u²)`. -/
theorem deriv_gaussLogDensity_factored {ρ : ℝ} (hρ : |ρ| < 1) (u : ℝ) :
    deriv (gaussLogDensity ρ) u =
      u * ((3 * ρ ^ 2 - 1) - ρ ^ 2 * u ^ 2) / (3 * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2)) := by
  have h3q_ne : 3 * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2) ≠ 0 :=
    mul_ne_zero three_ne_zero (quad_factor_pos hρ u).ne'
  rw [deriv_gaussLogDensity hρ u, eq_div_iff h3q_ne]
  calc
    u * (-1 / 3 + 2 * ρ ^ 2 / (3 * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2))) *
        (3 * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2)) =
      u * ((-1 / 3) * (3 * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2)) +
        2 * ρ ^ 2 / (3 * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2)) *
          (3 * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2))) := by ring
    _ = u * ((3 * ρ ^ 2 - 1) - ρ ^ 2 * u ^ 2) := by
      rw [div_mul_cancel₀ _ h3q_ne]
      ring

/-- The origin `u = 0` is always a stationary point of `gaussLogDensity ρ`. -/
@[simp]
theorem deriv_gaussLogDensity_zero (ρ : ℝ) :
    deriv (gaussLogDensity ρ) 0 = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (gaussLogDensity ρ) 0
  · have h0 : HasDerivAt (gaussLogDensity ρ) (deriv (gaussLogDensity ρ) 0) (-0) := by
      rw [neg_zero]
      exact hdiff.hasDerivAt
    have hcomp : HasDerivAt (fun u : ℝ ↦ gaussLogDensity ρ (-u))
        (deriv (gaussLogDensity ρ) 0 * (-1)) 0 :=
      HasDerivAt.comp (0 : ℝ) h0 (hasDerivAt_neg (0 : ℝ))
    have heq : (fun u : ℝ ↦ gaussLogDensity ρ (-u)) = gaussLogDensity ρ :=
      funext (gaussLogDensity_neg ρ)
    rw [heq] at hcomp
    linarith [hcomp.deriv]
  · exact deriv_zero_of_not_differentiableAt hdiff

/-- Characterization of nonzero stationary points of `gaussLogDensity ρ`:
for `|ρ| < 1` and `u ≠ 0`, `deriv (gaussLogDensity ρ) u = 0 ↔ ρ ^ 2 * u ^ 2 = 3 * ρ ^ 2 - 1`. -/
theorem deriv_gaussLogDensity_eq_zero_iff {ρ : ℝ} (hρ : |ρ| < 1) {u : ℝ} (hu : u ≠ 0) :
    deriv (gaussLogDensity ρ) u = 0 ↔ ρ ^ 2 * u ^ 2 = 3 * ρ ^ 2 - 1 := by
  have hdenom : 0 < 3 * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2) := by
    positivity [quad_factor_pos hρ u]
  rw [deriv_gaussLogDensity_factored hρ u, div_eq_zero_iff, mul_eq_zero]
  simp only [hu, hdenom.ne', false_or, or_false, sub_eq_zero]
  exact eq_comm

/-- For `|ρ| < 1`, `ρ ≠ 0`, and `u ≠ 0`, `deriv (gaussLogDensity ρ) u = 0 ↔ u ^ 2 = 3 - 1 / ρ ^ 2`.
-/
theorem deriv_gaussLogDensity_eq_zero_iff_sq {ρ : ℝ} (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0)
    {u : ℝ} (hu : u ≠ 0) :
    deriv (gaussLogDensity ρ) u = 0 ↔ u ^ 2 = 3 - 1 / ρ ^ 2 := by
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ0
  rw [deriv_gaussLogDensity_eq_zero_iff hρ hu]
  constructor
  · intro h
    calc
      u ^ 2 = (ρ ^ 2 * u ^ 2) / ρ ^ 2 := by field_simp [hρ2]
      _ = (3 * ρ ^ 2 - 1) / ρ ^ 2 := by rw [h]
      _ = 3 - 1 / ρ ^ 2 := by field_simp [hρ2]
  · intro h
    calc
      ρ ^ 2 * u ^ 2 = ρ ^ 2 * (3 - 1 / ρ ^ 2) := by rw [h]
      _ = 3 * ρ ^ 2 - 1 := by field_simp [hρ2]

/-- Real nonzero stationary points of `gaussLogDensity ρ` exist if and only if `1 / 3 < ρ ^ 2`
(for `|ρ| < 1`), and when they exist they are `±gaussPeak ρ`. -/
theorem exists_ne_zero_deriv_gaussLogDensity_eq_zero_iff {ρ : ℝ} (hρ : |ρ| < 1) :
    (∃ u : ℝ, u ≠ 0 ∧ deriv (gaussLogDensity ρ) u = 0) ↔ 1 / 3 < ρ ^ 2 := by
  constructor
  · rintro ⟨u, hu, hderiv⟩
    rw [deriv_gaussLogDensity_eq_zero_iff hρ hu] at hderiv
    by_cases hρ0 : ρ = 0
    · subst hρ0
      norm_num at hderiv
    · have hpos : 0 < ρ ^ 2 * u ^ 2 := mul_pos (sq_pos_of_ne_zero hρ0) (sq_pos_of_ne_zero hu)
      linarith
  · intro hρ_gt
    obtain ⟨hpeak_pos, hpeak_sq⟩ := gaussPeak_pos_and_sq hρ_gt
    have hρ0 : ρ ≠ 0 := by
      rintro rfl
      norm_num at hρ_gt
    refine ⟨gaussPeak ρ, hpeak_pos.ne', ?_⟩
    rw [deriv_gaussLogDensity_eq_zero_iff_sq hρ hρ0 hpeak_pos.ne']
    exact hpeak_sq

/-- In the bimodal regime `1 / 3 < ρ ^ 2` (`|ρ| < 1`), the nonzero stationary points of
`gaussLogDensity ρ` are precisely `gaussPeak ρ` and `-gaussPeak ρ`. -/
theorem deriv_gaussLogDensity_eq_zero_iff_eq_gaussPeak {ρ : ℝ} (hρ : |ρ| < 1)
    (hρ_gt : 1 / 3 < ρ ^ 2) {u : ℝ} (hu : u ≠ 0) :
    deriv (gaussLogDensity ρ) u = 0 ↔ u = gaussPeak ρ ∨ u = -gaussPeak ρ := by
  obtain ⟨_, hpeak_sq⟩ := gaussPeak_pos_and_sq hρ_gt
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    norm_num at hρ_gt
  rw [deriv_gaussLogDensity_eq_zero_iff_sq hρ hρ0 hu, ← hpeak_sq, sq_eq_sq_iff_eq_or_eq_neg]

/-- Second derivative (curvature) of `gaussLogDensity ρ` at the origin `u = 0` for `|ρ| < 1`:
`ℓ''(0) = (3 ρ² - 1) / (3 (1 - ρ²))`. -/
theorem deriv_deriv_gaussLogDensity_zero {ρ : ℝ} (hρ : |ρ| < 1) :
    deriv (deriv (gaussLogDensity ρ)) 0 = (3 * ρ ^ 2 - 1) / (3 * (1 - ρ ^ 2)) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  let g : ℝ → ℝ := fun u ↦ -1 / 3 + 2 * ρ ^ 2 / (3 * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2))
  have hderiv_eq : deriv (gaussLogDensity ρ) = fun u ↦ u * g u :=
    funext fun u ↦ deriv_gaussLogDensity hρ u
  have hg_diff : DifferentiableAt ℝ g 0 := by
    dsimp [g]
    have hdenom : 3 * ((1 - ρ ^ 2) + ρ ^ 2 * (0 : ℝ) ^ 2) ≠ 0 := by simp [h1ρ.ne']
    fun_prop (disch := exact hdenom)
  have hd : HasDerivAt (fun u ↦ u * g u) (1 * g 0 + 0 * deriv g 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).mul hg_diff.hasDerivAt
  rw [hderiv_eq, hd.deriv]
  dsimp [g]
  have h1ρ_ne : 1 - ρ ^ 2 ≠ 0 := h1ρ.ne'
  field_simp [h1ρ_ne]
  ring

private lemma strictAntiOn_gaussLogDensity_Ici_of_sq_le {ρ : ℝ} (hρ : |ρ| < 1)
    (hρ_le : ρ ^ 2 ≤ 1 / 3) :
    StrictAntiOn (gaussLogDensity ρ) (Ici 0) := by
  have hdiff : Differentiable ℝ (gaussLogDensity ρ) := fun u ↦
    (hasDerivAt_gaussLogDensity hρ u).differentiableAt
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hdiff.continuous.continuousOn ?_
  intro u hu
  rw [interior_Ici, mem_Ioi] at hu
  rw [deriv_gaussLogDensity_factored hρ u]
  have hdenom : 0 < 3 * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2) := by
    positivity [quad_factor_pos hρ u]
  have hnum : (3 * ρ ^ 2 - 1) - ρ ^ 2 * u ^ 2 < 0 := by
    rcases lt_or_eq_of_le hρ_le with hlt | heq
    · have h1 : 0 ≤ ρ ^ 2 * u ^ 2 := by positivity
      linarith
    · rw [heq]
      nlinarith [sq_pos_of_pos hu]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hu hnum) hdenom

private lemma strictMonoOn_gaussLogDensity_Iic_of_sq_le {ρ : ℝ} (hρ : |ρ| < 1)
    (hρ_le : ρ ^ 2 ≤ 1 / 3) :
    StrictMonoOn (gaussLogDensity ρ) (Iic 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  rw [← gaussLogDensity_neg ρ u₁, ← gaussLogDensity_neg ρ u₂]
  exact strictAntiOn_gaussLogDensity_Ici_of_sq_le hρ hρ_le
    (by simp [mem_Iic.mp hu₂]) (by simp [mem_Iic.mp hu₁]) (neg_lt_neg hlt)

/-- **Unimodal regime (`ρ² < 1/3`)**: the curvature at the origin is strictly negative, the optimal
point density `gaussOptimalDensityNorm ρ` is strictly increasing on `(-∞, 0]` and strictly
decreasing on `[0, ∞)`, and `u = 0` is the unique global maximum. -/
theorem thm_phase_transition_unimodal {ρ : ℝ} (hρ : |ρ| < 1) (hρ_lt : ρ ^ 2 < 1 / 3) :
    deriv (deriv (gaussLogDensity ρ)) 0 < 0 ∧
      StrictMonoOn (gaussOptimalDensityNorm ρ) (Iic 0) ∧
      StrictAntiOn (gaussOptimalDensityNorm ρ) (Ici 0) ∧
      ∀ u : ℝ, u ≠ 0 → gaussOptimalDensityNorm ρ u < gaussOptimalDensityNorm ρ 0 := by
  have h1ρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  have hcurv : deriv (deriv (gaussLogDensity ρ)) 0 < 0 := by
    rw [deriv_deriv_gaussLogDensity_zero hρ]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hmono : StrictMonoOn (gaussOptimalDensityNorm ρ) (Iic 0) := fun u₁ hu₁ u₂ hu₂ hlt ↦
    (gaussOptimalDensityNorm_lt_iff_gaussLogDensity_lt hρ u₁ u₂).mpr
      (strictMonoOn_gaussLogDensity_Iic_of_sq_le hρ hρ_lt.le hu₁ hu₂ hlt)
  have hanti : StrictAntiOn (gaussOptimalDensityNorm ρ) (Ici 0) := fun u₁ hu₁ u₂ hu₂ hlt ↦
    (gaussOptimalDensityNorm_lt_iff_gaussLogDensity_lt hρ u₂ u₁).mpr
      (strictAntiOn_gaussLogDensity_Ici_of_sq_le hρ hρ_lt.le hu₁ hu₂ hlt)
  refine ⟨hcurv, hmono, hanti, fun u hu ↦ ?_⟩
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · exact hmono hlt.le le_rfl hlt
  · exact hanti le_rfl hgt.le hgt

private lemma strictMonoOn_gaussLogDensity_Icc_gaussPeak {ρ : ℝ} (hρ : |ρ| < 1)
    (hρ_gt : 1 / 3 < ρ ^ 2) :
    StrictMonoOn (gaussLogDensity ρ) (Icc 0 (gaussPeak ρ)) := by
  obtain ⟨hpeak_pos, hpeak_sq⟩ := gaussPeak_pos_and_sq hρ_gt
  have hρ2_pos : 0 < ρ ^ 2 := by linarith
  have hdiff : Differentiable ℝ (gaussLogDensity ρ) := fun u ↦
    (hasDerivAt_gaussLogDensity hρ u).differentiableAt
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (gaussPeak ρ)) hdiff.continuous.continuousOn ?_
  intro u hu
  rw [interior_Icc, mem_Ioo] at hu
  rw [deriv_gaussLogDensity_factored hρ u]
  have hdenom : 0 < 3 * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2) := by
    positivity [quad_factor_pos hρ u]
  have hu_sq : u ^ 2 < gaussPeak ρ ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos hu.1, abs_of_pos hpeak_pos]; exact hu.2)
  have hnum : 0 < (3 * ρ ^ 2 - 1) - ρ ^ 2 * u ^ 2 := by
    have h1 : 3 * ρ ^ 2 - 1 = ρ ^ 2 * gaussPeak ρ ^ 2 := by
      rw [hpeak_sq, mul_sub, mul_one_div_cancel hρ2_pos.ne']
      ring
    rw [h1, ← mul_sub]
    exact mul_pos hρ2_pos (sub_pos.mpr hu_sq)
  exact div_pos (mul_pos hu.1 hnum) hdenom

private lemma strictAntiOn_gaussLogDensity_Ici_gaussPeak {ρ : ℝ} (hρ : |ρ| < 1)
    (hρ_gt : 1 / 3 < ρ ^ 2) :
    StrictAntiOn (gaussLogDensity ρ) (Ici (gaussPeak ρ)) := by
  obtain ⟨hpeak_pos, hpeak_sq⟩ := gaussPeak_pos_and_sq hρ_gt
  have hρ2_pos : 0 < ρ ^ 2 := by linarith
  have hdiff : Differentiable ℝ (gaussLogDensity ρ) := fun u ↦
    (hasDerivAt_gaussLogDensity hρ u).differentiableAt
  refine strictAntiOn_of_deriv_neg (convex_Ici (gaussPeak ρ)) hdiff.continuous.continuousOn ?_
  intro u hu
  rw [interior_Ici, mem_Ioi] at hu
  rw [deriv_gaussLogDensity_factored hρ u]
  have hdenom : 0 < 3 * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2) := by
    positivity [quad_factor_pos hρ u]
  have hu_pos : 0 < u := hpeak_pos.trans hu
  have hu_sq : gaussPeak ρ ^ 2 < u ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos hpeak_pos, abs_of_pos hu_pos]; exact hu)
  have hnum : (3 * ρ ^ 2 - 1) - ρ ^ 2 * u ^ 2 < 0 := by
    have h1 : 3 * ρ ^ 2 - 1 = ρ ^ 2 * gaussPeak ρ ^ 2 := by
      rw [hpeak_sq, mul_sub, mul_one_div_cancel hρ2_pos.ne']
      ring
    rw [h1, ← mul_sub]
    exact mul_neg_of_pos_of_neg hρ2_pos (sub_neg.mpr hu_sq)
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hu_pos hnum) hdenom

/-- **Bimodal regime (`1/3 < ρ²`)**: the curvature at the origin is strictly positive, `u = 0` is a
strict local minimum on `(-gaussPeak ρ, gaussPeak ρ)`, `gaussOptimalDensityNorm ρ` is strictly
increasing on `[0, gaussPeak ρ]` and strictly decreasing on `[gaussPeak ρ, ∞)`, and the two
symmetric global maxima occur at `±gaussPeak ρ = ±√(3 - 1 / ρ²)`. -/
theorem thm_phase_transition_bimodal {ρ : ℝ} (hρ : |ρ| < 1) (hρ_gt : 1 / 3 < ρ ^ 2) :
    0 < deriv (deriv (gaussLogDensity ρ)) 0 ∧
      0 < gaussPeak ρ ∧
      StrictMonoOn (gaussOptimalDensityNorm ρ) (Icc 0 (gaussPeak ρ)) ∧
      StrictAntiOn (gaussOptimalDensityNorm ρ) (Ici (gaussPeak ρ)) ∧
      (∀ u ∈ Ioo (-gaussPeak ρ) (gaussPeak ρ), u ≠ 0 →
        gaussOptimalDensityNorm ρ 0 < gaussOptimalDensityNorm ρ u) ∧
      gaussOptimalDensityNorm ρ (-gaussPeak ρ) = gaussOptimalDensityNorm ρ (gaussPeak ρ) ∧
      ∀ u : ℝ, u ≠ gaussPeak ρ ∧ u ≠ -gaussPeak ρ →
        gaussOptimalDensityNorm ρ u < gaussOptimalDensityNorm ρ (gaussPeak ρ) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  obtain ⟨hpeak_pos, _⟩ := gaussPeak_pos_and_sq hρ_gt
  have hcurv : 0 < deriv (deriv (gaussLogDensity ρ)) 0 := by
    rw [deriv_deriv_gaussLogDensity_zero hρ]
    exact div_pos (by linarith) (by positivity)
  have hmono : StrictMonoOn (gaussOptimalDensityNorm ρ) (Icc 0 (gaussPeak ρ)) :=
    fun u₁ hu₁ u₂ hu₂ hlt ↦
      (gaussOptimalDensityNorm_lt_iff_gaussLogDensity_lt hρ u₁ u₂).mpr
        (strictMonoOn_gaussLogDensity_Icc_gaussPeak hρ hρ_gt hu₁ hu₂ hlt)
  have hanti : StrictAntiOn (gaussOptimalDensityNorm ρ) (Ici (gaussPeak ρ)) :=
    fun u₁ hu₁ u₂ hu₂ hlt ↦
      (gaussOptimalDensityNorm_lt_iff_gaussLogDensity_lt hρ u₂ u₁).mpr
        (strictAntiOn_gaussLogDensity_Ici_gaussPeak hρ hρ_gt hu₁ hu₂ hlt)
  have hloc_min : ∀ u ∈ Ioo (-gaussPeak ρ) (gaussPeak ρ), u ≠ 0 →
      gaussOptimalDensityNorm ρ 0 < gaussOptimalDensityNorm ρ u := by
    intro u hu hu0
    have habs_pos : 0 < |u| := abs_pos.mpr hu0
    have habs_lt : |u| < gaussPeak ρ := abs_lt.mpr hu
    have heq : gaussOptimalDensityNorm ρ |u| = gaussOptimalDensityNorm ρ u := by
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, gaussOptimalDensityNorm_neg]
    rw [← heq]
    exact hmono ⟨le_rfl, hpeak_pos.le⟩ ⟨habs_pos.le, habs_lt.le⟩ habs_pos
  have hmax : ∀ u : ℝ, u ≠ gaussPeak ρ ∧ u ≠ -gaussPeak ρ →
      gaussOptimalDensityNorm ρ u < gaussOptimalDensityNorm ρ (gaussPeak ρ) := by
    intro u ⟨hu1, hu2⟩
    have habs_ne : |u| ≠ gaussPeak ρ := by
      intro h
      rcases le_or_gt 0 u with h0 | h0
      · exact hu1 (by rwa [abs_of_nonneg h0] at h)
      · exact hu2 (by rw [abs_of_neg h0] at h; linarith)
    have heq : gaussOptimalDensityNorm ρ |u| = gaussOptimalDensityNorm ρ u := by
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, gaussOptimalDensityNorm_neg]
    rw [← heq]
    rcases lt_or_gt_of_ne habs_ne with hlt | hgt
    · exact hmono ⟨abs_nonneg u, hlt.le⟩ ⟨hpeak_pos.le, le_rfl⟩ hlt
    · exact hanti le_rfl hgt.le hgt
  exact ⟨hcurv, hpeak_pos, hmono, hanti, hloc_min, gaussOptimalDensityNorm_neg ρ (gaussPeak ρ),
    hmax⟩

/-- Symmetric monotonicity on `[-gaussPeak ρ, 0]` in the bimodal regime `1 / 3 < ρ²`:
`gaussOptimalDensityNorm ρ` is strictly decreasing on `[-gaussPeak ρ, 0]`. -/
theorem strictAntiOn_gaussOptimalDensityNorm_Icc_neg_gaussPeak {ρ : ℝ}
    (hρ : |ρ| < 1) (hρ_gt : 1 / 3 < ρ ^ 2) :
    StrictAntiOn (gaussOptimalDensityNorm ρ) (Icc (-gaussPeak ρ) 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  rw [← gaussOptimalDensityNorm_neg ρ u₁, ← gaussOptimalDensityNorm_neg ρ u₂]
  exact (thm_phase_transition_bimodal hρ hρ_gt).2.2.1
    ⟨by linarith [hu₂.2], by linarith [hu₂.1]⟩
    ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩
    (neg_lt_neg hlt)

/-- Symmetric monotonicity on `(-∞, -gaussPeak ρ]` in the bimodal regime `1 / 3 < ρ²`:
`gaussOptimalDensityNorm ρ` is strictly increasing on `(-∞, -gaussPeak ρ]`. -/
theorem strictMonoOn_gaussOptimalDensityNorm_Iic_neg_gaussPeak {ρ : ℝ}
    (hρ : |ρ| < 1) (hρ_gt : 1 / 3 < ρ ^ 2) :
    StrictMonoOn (gaussOptimalDensityNorm ρ) (Iic (-gaussPeak ρ)) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  rw [← gaussOptimalDensityNorm_neg ρ u₁, ← gaussOptimalDensityNorm_neg ρ u₂]
  exact (thm_phase_transition_bimodal hρ hρ_gt).2.2.2.1
    (by change gaussPeak ρ ≤ -u₂; linarith [mem_Iic.mp hu₂])
    (by change gaussPeak ρ ≤ -u₁; linarith [mem_Iic.mp hu₁])
    (neg_lt_neg hlt)

/-- **Critical splitting point (`ρ² = 1/3`)**: the curvature at `u = 0` vanishes for both the
log-density `gaussLogDensity ρ` and the normalized density `gaussOptimalDensityNorm ρ`, while
`u = 0` remains the unique global maximum. -/
theorem thm_phase_transition_critical {ρ : ℝ} (hρ_eq : ρ ^ 2 = 1 / 3) :
    deriv (deriv (gaussLogDensity ρ)) 0 = 0 ∧
      deriv (deriv (gaussOptimalDensityNorm ρ)) 0 = 0 ∧
      StrictMonoOn (gaussOptimalDensityNorm ρ) (Iic 0) ∧
      StrictAntiOn (gaussOptimalDensityNorm ρ) (Ici 0) ∧
      ∀ u : ℝ, u ≠ 0 → gaussOptimalDensityNorm ρ u < gaussOptimalDensityNorm ρ 0 := by
  have hρ : |ρ| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one, hρ_eq]
    norm_num
  have hcurv_log : deriv (deriv (gaussLogDensity ρ)) 0 = 0 := by
    rw [deriv_deriv_gaussLogDensity_zero hρ, hρ_eq]
    ring
  have hderiv_norm :
      deriv (gaussOptimalDensityNorm ρ) =
        fun u ↦ gaussOptimalDensityNorm ρ u * deriv (gaussLogDensity ρ) u := by
    ext u
    have heq : gaussOptimalDensityNorm ρ =
        fun t ↦ Real.exp (gaussLogDensity ρ t) / gaussNormalizerJ ρ :=
      funext fun t ↦ by rw [gaussOptimalDensityNorm_def, exp_gaussLogDensity hρ t]
    have hd := ((hasDerivAt_gaussLogDensity hρ u).exp).div_const (gaussNormalizerJ ρ)
    rw [congrArg (fun f ↦ deriv f u) heq, hd.deriv, ← deriv_gaussLogDensity hρ u,
      exp_gaussLogDensity hρ u, mul_div_right_comm, ← gaussOptimalDensityNorm_def]
  have hdiff_norm0 : DifferentiableAt ℝ (gaussOptimalDensityNorm ρ) 0 := by
    have heq : gaussOptimalDensityNorm ρ =
        fun t ↦ Real.exp (gaussLogDensity ρ t) / gaussNormalizerJ ρ :=
      funext fun t ↦ by rw [gaussOptimalDensityNorm_def, exp_gaussLogDensity hρ t]
    rw [heq]
    exact (((hasDerivAt_gaussLogDensity hρ 0).exp).div_const (gaussNormalizerJ ρ)).differentiableAt
  have hdiff_dlog0 : DifferentiableAt ℝ (deriv (gaussLogDensity ρ)) 0 := by
    have h1ρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
    let g : ℝ → ℝ := fun u ↦ -1 / 3 + 2 * ρ ^ 2 / (3 * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2))
    have hderiv_eq : deriv (gaussLogDensity ρ) = fun u ↦ u * g u :=
      funext fun u ↦ deriv_gaussLogDensity hρ u
    rw [hderiv_eq]
    have hdenom : 3 * ((1 - ρ ^ 2) + ρ ^ 2 * (0 : ℝ) ^ 2) ≠ 0 := by simp [h1ρ.ne']
    have hg_diff : DifferentiableAt ℝ g 0 := by
      dsimp [g]
      fun_prop (disch := exact hdenom)
    exact differentiableAt_id.mul hg_diff
  have hcurv_norm : deriv (deriv (gaussOptimalDensityNorm ρ)) 0 = 0 := by
    rw [hderiv_norm]
    have hd := (hdiff_norm0.hasDerivAt.mul hdiff_dlog0.hasDerivAt).deriv
    change deriv (gaussOptimalDensityNorm ρ * deriv (gaussLogDensity ρ)) 0 = 0
    rw [hd, deriv_gaussLogDensity_zero ρ, hcurv_log, mul_zero, mul_zero, add_zero]
  have hmono : StrictMonoOn (gaussOptimalDensityNorm ρ) (Iic 0) := fun u₁ hu₁ u₂ hu₂ hlt ↦
    (gaussOptimalDensityNorm_lt_iff_gaussLogDensity_lt hρ u₁ u₂).mpr
      (strictMonoOn_gaussLogDensity_Iic_of_sq_le hρ hρ_eq.le hu₁ hu₂ hlt)
  have hanti : StrictAntiOn (gaussOptimalDensityNorm ρ) (Ici 0) := fun u₁ hu₁ u₂ hu₂ hlt ↦
    (gaussOptimalDensityNorm_lt_iff_gaussLogDensity_lt hρ u₂ u₁).mpr
      (strictAntiOn_gaussLogDensity_Ici_of_sq_le hρ hρ_eq.le hu₁ hu₂ hlt)
  refine ⟨hcurv_log, hcurv_norm, hmono, hanti, fun u hu ↦ ?_⟩
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · exact hmono hlt.le le_rfl hlt
  · exact hanti le_rfl hgt.le hgt

/-! ### Part 4: Closed Form for the Normalizer Integral `J(ρ)` -/

/-- Half-line substitution representation of the normalizer integral (`t = u²`):
`J(ρ) = ∫ t in (0, ∞), exp(-t / 6) ((1 - ρ²) + ρ² t)^(1/3) t^(-1/2)`. -/
theorem gaussNormalizerJ_eq_Ioi_integral {ρ : ℝ} (hρ : |ρ| < 1) :
    gaussNormalizerJ ρ =
      ∫ t in Ioi (0 : ℝ),
        Real.exp (-t / 6) * ((1 - ρ ^ 2) + ρ ^ 2 * t) ^ ((1 : ℝ) / 3) * t ^ (-(1 : ℝ) / 2) := by
  have heven :
      gaussNormalizerJ ρ = 2 * ∫ u in Ioi (0 : ℝ), gaussDensityKernel ρ u := by
    unfold gaussNormalizerJ
    have hsplit :=
      integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi (integrable_gaussDensityKernel hρ)
    rw [compl_Ioi] at hsplit
    have hneg :
        (∫ u in Iic (0 : ℝ), gaussDensityKernel ρ u) =
          ∫ u in Ioi (0 : ℝ), gaussDensityKernel ρ u := by
      have hcomp :
          (∫ u in Iic (0 : ℝ), gaussDensityKernel ρ u) =
            ∫ u in Ioi (0 : ℝ), gaussDensityKernel ρ (-u) := by
        simpa using (integral_comp_neg_Ioi 0 (gaussDensityKernel ρ)).symm
      rw [hcomp]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ gaussDensityKernel_neg ρ u
    linarith
  let g : ℝ → ℝ := fun t ↦
    Real.exp (-t / 6) * ((1 - ρ ^ 2) + ρ ^ 2 * t) ^ ((1 : ℝ) / 3) * t ^ (-(1 : ℝ) / 2)
  have hsub := integral_comp_rpow_Ioi_of_pos (g := g) zero_lt_two
  rw [← hsub, heven, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  dsimp only [g, gaussDensityKernel, smul_eq_mul]
  have hrpow1 : (u ^ (2 : ℝ)) ^ (-(1 : ℝ) / 2) = u⁻¹ := by
    rw [← Real.rpow_mul hu.le]
    norm_num
    exact Real.rpow_neg_one u
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hrpow1, Real.rpow_two]
  have hu_ne : u ≠ 0 := hu.ne'
  field_simp [hu_ne]

/-- Closed-form expression for the normalizer integral `J(ρ)` in terms of Tricomi's confluent
hypergeometric function `Complex.kummerU`:
for `|ρ| < 1` and `ρ ≠ 0`,
`J(ρ) = (√π (1 - ρ²)^(5/6) / |ρ|) * (U(1/2, 11/6, (1 - ρ²) / (6 ρ²))).re`. -/
theorem gaussNormalizerJ_eq_kummerU {ρ : ℝ} (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) :
    gaussNormalizerJ ρ =
      (Real.sqrt Real.pi * (1 - ρ ^ 2) ^ ((5 : ℝ) / 6) / |ρ|) *
        (Complex.kummerU (1 / 2 : ℂ) (11 / 6 : ℂ) (((1 - ρ ^ 2) / (6 * ρ ^ 2) : ℝ) : ℂ)).re := by
  have h1ρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_ne_zero hρ0
  let b : ℝ := (1 - ρ ^ 2) / ρ ^ 2
  have hb : 0 < b := div_pos h1ρ hρ2
  let z : ℝ := (1 - ρ ^ 2) / (6 * ρ ^ 2)
  have hkummer :
      (Complex.kummerU (1 / 2 : ℂ) (11 / 6 : ℂ) (z : ℂ)).re =
        (Real.sqrt Real.pi)⁻¹ *
          ∫ s in Ioi (0 : ℝ),
            Real.exp (-z * s) * s ^ (-(1 : ℝ) / 2) * (1 + s) ^ ((1 : ℝ) / 3) := by
    have hcongr1 :
        (∫ s in Ioi (0 : ℝ),
          Complex.exp (-(z : ℂ) * s) * (s : ℂ) ^ ((1 / 2 : ℂ) - 1) *
            (1 + (s : ℂ)) ^ ((11 / 6 : ℂ) - (1 / 2 : ℂ) - 1)) =
        ∫ s in Ioi (0 : ℝ),
          ((Real.exp (-z * s) * s ^ (-(1 : ℝ) / 2) * (1 + s) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      have h1 : Complex.exp (-(z : ℂ) * s) = ((Real.exp (-z * s) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have h2 : (s : ℂ) ^ ((1 / 2 : ℂ) - 1) = ((s ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow hs.le]; congr 1; norm_num
      have h3 : (1 + (s : ℂ)) ^ ((11 / 6 : ℂ) - (1 / 2 : ℂ) - 1) =
          (((1 + s) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) := by
        rw [show (1 : ℂ) + (s : ℂ) = ((1 + s : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_cpow (by linarith)]; congr 1; norm_num
      rw [h1, h2, h3]
      push_cast
      rfl
    have hcongr2 :
        ∫ s in Ioi (0 : ℝ),
          ((Real.exp (-z * s) * s ^ (-(1 : ℝ) / 2) * (1 + s) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) =
        ((∫ s in Ioi (0 : ℝ),
          Real.exp (-z * s) * s ^ (-(1 : ℝ) / 2) * (1 + s) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) :=
      integral_ofReal
    have hgamma : Complex.Gamma (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
        Real.Gamma_one_half_eq]
    rw [Complex.kummerU_def, hgamma, ← Complex.ofReal_inv, Complex.re_ofReal_mul, hcongr1,
      hcongr2, Complex.ofReal_re]
  rw [gaussNormalizerJ_eq_Ioi_integral hρ]
  let g : ℝ → ℝ := fun t ↦
    Real.exp (-t / 6) * ((1 - ρ ^ 2) + ρ ^ 2 * t) ^ ((1 : ℝ) / 3) * t ^ (-(1 : ℝ) / 2)
  have hscale := integral_comp_mul_left_Ioi' g 0 hb
  rw [mul_zero] at hscale
  change ∫ t in Ioi (0 : ℝ), g t = _
  rw [← hscale, smul_eq_mul, hkummer]
  have hpref :
      (Real.sqrt Real.pi * (1 - ρ ^ 2) ^ ((5 : ℝ) / 6) / |ρ|) *
          ((Real.sqrt Real.pi)⁻¹ *
            ∫ s in Ioi (0 : ℝ),
              Real.exp (-z * s) * s ^ (-(1 : ℝ) / 2) * (1 + s) ^ ((1 : ℝ) / 3)) =
        ((1 - ρ ^ 2) ^ ((5 : ℝ) / 6) / |ρ|) *
          ∫ s in Ioi (0 : ℝ),
            Real.exp (-z * s) * s ^ (-(1 : ℝ) / 2) * (1 + s) ^ ((1 : ℝ) / 3) := by
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp [hpi_ne]
  rw [hpref, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  dsimp [g, b, z]
  have hquad :
      (1 - ρ ^ 2) + ρ ^ 2 * ((1 - ρ ^ 2) / ρ ^ 2 * s) = (1 - ρ ^ 2) * (1 + s) := by
    field_simp [hρ2.ne']
  have hexp :
      -((1 - ρ ^ 2) / ρ ^ 2 * s) / 6 = -((1 - ρ ^ 2) / (6 * ρ ^ 2)) * s := by ring
  have hbs_rpow :
      ((1 - ρ ^ 2) / ρ ^ 2 * s) ^ (-(1 : ℝ) / 2) =
        (1 - ρ ^ 2) ^ (-(1 : ℝ) / 2) * |ρ| * s ^ (-(1 : ℝ) / 2) := by
    rw [Real.mul_rpow hb.le hs.le, Real.div_rpow h1ρ.le hρ2.le,
      div_eq_mul_inv, ← Real.rpow_neg hρ2.le]
    have hρ_abs : (ρ ^ 2) ^ (-(-(1 : ℝ) / 2)) = |ρ| := by
      rw [show -(-(1 : ℝ) / 2) = (1 : ℝ) / 2 by ring, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    rw [hρ_abs]
  have h56 :
      (1 - ρ ^ 2) / ρ ^ 2 * (1 - ρ ^ 2) ^ ((1 : ℝ) / 3) *
          (1 - ρ ^ 2) ^ (-(1 : ℝ) / 2) * |ρ| =
        (1 - ρ ^ 2) ^ ((5 : ℝ) / 6) / |ρ| := by
    have hpow :
        (1 - ρ ^ 2) * (1 - ρ ^ 2) ^ ((1 : ℝ) / 3) * (1 - ρ ^ 2) ^ (-(1 : ℝ) / 2) =
          (1 - ρ ^ 2) ^ ((5 : ℝ) / 6) := by
      nth_rw 1 [← Real.rpow_one (1 - ρ ^ 2)]
      rw [← Real.rpow_add h1ρ, ← Real.rpow_add h1ρ]
      norm_num
    have habs_sq : ρ ^ 2 = |ρ| ^ 2 := (sq_abs ρ).symm
    have habs_ne : |ρ| ≠ 0 := abs_ne_zero.mpr hρ0
    calc
      (1 - ρ ^ 2) / ρ ^ 2 * (1 - ρ ^ 2) ^ ((1 : ℝ) / 3) *
          (1 - ρ ^ 2) ^ (-(1 : ℝ) / 2) * |ρ| =
          ((1 - ρ ^ 2) * (1 - ρ ^ 2) ^ ((1 : ℝ) / 3) * (1 - ρ ^ 2) ^ (-(1 : ℝ) / 2)) *
            (|ρ| / ρ ^ 2) := by ring
      _ = (1 - ρ ^ 2) ^ ((5 : ℝ) / 6) * (|ρ| / |ρ| ^ 2) := by rw [hpow, habs_sq]
      _ = (1 - ρ ^ 2) ^ ((5 : ℝ) / 6) / |ρ| := by field_simp [habs_ne]
  rw [hquad, hexp, Real.mul_rpow h1ρ.le (by linarith), hbs_rpow]
  calc
    (1 - ρ ^ 2) / ρ ^ 2 *
        (Real.exp (-((1 - ρ ^ 2) / (6 * ρ ^ 2)) * s) *
          ((1 - ρ ^ 2) ^ ((1 : ℝ) / 3) * (1 + s) ^ ((1 : ℝ) / 3)) *
          ((1 - ρ ^ 2) ^ (-(1 : ℝ) / 2) * |ρ| * s ^ (-(1 : ℝ) / 2))) =
      ((1 - ρ ^ 2) / ρ ^ 2 * (1 - ρ ^ 2) ^ ((1 : ℝ) / 3) *
          (1 - ρ ^ 2) ^ (-(1 : ℝ) / 2) * |ρ|) *
        (Real.exp (-((1 - ρ ^ 2) / (6 * ρ ^ 2)) * s) * s ^ (-(1 : ℝ) / 2) *
          (1 + s) ^ ((1 : ℝ) / 3)) := by ring
    _ = (1 - ρ ^ 2) ^ ((5 : ℝ) / 6) / |ρ| *
        (Real.exp (-((1 - ρ ^ 2) / (6 * ρ ^ 2)) * s) * s ^ (-(1 : ℝ) / 2) *
          (1 + s) ^ ((1 : ℝ) / 3)) := by rw [h56]

/-- Special value of the normalizer integral at zero correlation: `J(0) = √(6π)`. -/
theorem gaussNormalizerJ_zero :
    gaussNormalizerJ 0 = Real.sqrt (6 * Real.pi) := by
  unfold gaussNormalizerJ gaussDensityKernel
  have hcongr :
      (∫ u : ℝ, Real.exp (-u ^ 2 / 6) * ((1 - 0 ^ 2) + 0 ^ 2 * u ^ 2) ^ ((1 : ℝ) / 3)) =
        ∫ u : ℝ, Real.exp (-(6 : ℝ)⁻¹ * u ^ 2) := by
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have h1 : (1 - (0 : ℝ) ^ 2) + (0 : ℝ) ^ 2 * u ^ 2 = 1 := by ring
    rw [h1, Real.one_rpow, mul_one]
    congr 1
    ring
  rw [hcongr, integral_gaussian (6 : ℝ)⁻¹, div_inv_eq_mul, mul_comm]

end Papers.arxiv_2603_19559
