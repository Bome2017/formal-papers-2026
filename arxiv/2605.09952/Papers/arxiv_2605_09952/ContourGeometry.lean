module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, "Fast Evaluation of the
   Azimuthal Fourier Modes of the 3D Helmholtz Green's Function and Their Derivatives",
   arXiv:2605.09952, https://arxiv.org/abs/2605.09952, DOI:
   https://doi.org/10.1016/j.jcp.2026.115464. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.LogarithmicPotential.Basic
public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2605_09952.Derivatives

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Chebyshev Integral Representations and Steepest Descent Contour Geometry

This module formalizes Sections 4.1–4.2 of *Fast Evaluation of the Azimuthal Fourier Modes of the
3D Helmholtz Green's Function and Their Derivatives* (`arXiv:2605.09952`) under standard Lean
axioms:
1. Chebyshev-weighted `(-1 : ℝ)..1` integral representations (`chebWaveFactor` and exact integral
   identities for $G_m$ and its four direct $(a, b)$-derivative combinations).
2. Steepest descent contours `gamma1` and `gamma2` in the open lower half-plane, auxiliary complex
   variables `uMinus` and `uPlus`, principal-branch square-root (`^ (1 / 2 : ℂ)`) and `slitPlane`
   identities (`one_sub_mem_slitPlane_of_im_lt_zero`, `one_add_mem_slitPlane_of_im_lt_zero`,
   `one_sub_sq_cpow_half_of_im_lt_zero`), and Gaussian wave decay along `gamma1` and `gamma2`.
3. Clockwise Bernstein ellipse parametrization `bernsteinContour` bridged to `Complex.joukowsky`
   and `Complex.bernsteinEllipseBoundary`, with Chebyshev bounds (`half_pow_add_inv_le_pow`,
   `norm_eval_chebyshevT_le_on_bernsteinEllipseBoundary`, `norm_eval_chebyshevT_le_of_rpow`).
4. Closed-form contour–ellipse intersections `cosTheta1`, `cosTheta2`, `theta1`, `theta2`, `tau1`,
   `tau2`, proving unconditionally for all $0 < \alpha < 1$ and $1 < \rho$ that
   $0 < \theta_1 < \theta_2 < \pi$, $\tau_1, \tau_2 > 0$, $\gamma_1(\tau_1) = E_\rho(\theta_1)$,
   $\gamma_2(\tau_2) = E_\rho(\theta_2)$, and strict lower-half-plane containment.

## Main declarations

* `Papers.arxiv_2605_09952.chebWaveFactor`,
  `Papers.arxiv_2605_09952.modalGreenDimless_eq_chebIntegral`,
  `Papers.arxiv_2605_09952.modalGreen_eq_chebIntegral`,
  `Papers.arxiv_2605_09952.modalGreenABDa_eq_chebIntegral`,
  `Papers.arxiv_2605_09952.modalGreenABD2a_eq_chebIntegral`,
  `Papers.arxiv_2605_09952.modalGreenABDaAddDb_eq_chebIntegral`,
  `Papers.arxiv_2605_09952.modalGreenABD2aAddDab_eq_chebIntegral`
* `Papers.arxiv_2605_09952.uMinus`, `Papers.arxiv_2605_09952.uPlus`,
  `Papers.arxiv_2605_09952.gamma1`, `Papers.arxiv_2605_09952.gamma2`,
  `Papers.arxiv_2605_09952.one_sub_mul_gamma1_cpow_half`,
  `Papers.arxiv_2605_09952.one_sub_mul_gamma2_cpow_half`,
  `Papers.arxiv_2605_09952.one_sub_gamma1_cpow_half`,
  `Papers.arxiv_2605_09952.one_add_gamma2_cpow_half`,
  `Papers.arxiv_2605_09952.exp_I_mul_sqrt_gamma1`,
  `Papers.arxiv_2605_09952.norm_exp_I_mul_sqrt_gamma1`
* `Papers.arxiv_2605_09952.bernsteinContour`, `Papers.arxiv_2605_09952.cosTheta1`,
  `Papers.arxiv_2605_09952.cosTheta2`, `Papers.arxiv_2605_09952.theta1`,
  `Papers.arxiv_2605_09952.theta2`, `Papers.arxiv_2605_09952.tau1`,
  `Papers.arxiv_2605_09952.tau2`, `Papers.arxiv_2605_09952.eval_chebyshevT_bernsteinContour`,
  `Papers.arxiv_2605_09952.norm_eval_chebyshevT_le_on_bernsteinEllipseBoundary`,
  `Papers.arxiv_2605_09952.norm_eval_chebyshevT_le_of_rpow`,
  `Papers.arxiv_2605_09952.gamma1_tau1_eq_bernsteinContour`,
  `Papers.arxiv_2605_09952.gamma2_tau2_eq_bernsteinContour`

## Source correspondence
`main1.tex`, Sections 4.1–4.2: `\label{eq:sx}`,
`\label{eq:gm_cheb}`..`\label{eq:d2gda2pab_cheb}`, `\label{eq:tau12}`.

## Formalization Notes
None.
-/

public section

open Complex MeasureTheory Filter Set
open scoped Topology Real

namespace Papers.arxiv_2605_09952

/-! ### Chebyshev integral representations on `[-1, 1]` -/

/-- Dimensionless spherical-wave distance factor $s(x) = \sqrt{1 - \alpha x}$. -/
noncomputable def chebWaveFactor (α x : ℝ) : ℝ := Real.sqrt (1 - α * x)
/-- Explicit formula for `chebWaveFactor`. -/
theorem chebWaveFactor_def (α x : ℝ) : chebWaveFactor α x = Real.sqrt (1 - α * x) := by rfl
@[simp, grind =] theorem chebWaveFactor_zero_left (x : ℝ) : chebWaveFactor 0 x = 1 := by
  simp [chebWaveFactor_def]
@[simp, grind =] theorem chebWaveFactor_zero_right (α : ℝ) : chebWaveFactor α 0 = 1 := by
  simp [chebWaveFactor_def]

/-- Strict positivity $s(x) > 0$ when $|\alpha| < 1$ and $x \in [-1, 1]$. -/
theorem chebWaveFactor_pos {α x : ℝ} (hα : |α| < 1) (hx : x ∈ Icc (-1 : ℝ) 1) :
    0 < chebWaveFactor α x := by
  rw [chebWaveFactor_def, Real.sqrt_pos]
  have hmul : |α * x| ≤ |α| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg α) (abs_le.mpr hx)
  linarith [(abs_le.mp hmul).2]

/-- Squared identity $s(x)^2 = 1 - \alpha x$ when $|\alpha| < 1$ and $x \in [-1, 1]$. -/
theorem chebWaveFactor_sq {α x : ℝ} (hα : |α| < 1) (hx : x ∈ Icc (-1 : ℝ) 1) :
    chebWaveFactor α x ^ 2 = 1 - α * x := by
  have hpos := chebWaveFactor_pos hα hx
  rw [chebWaveFactor_def, Real.sqrt_pos] at hpos; rw [chebWaveFactor_def, Real.sq_sqrt hpos.le]

private lemma image_cos_Ioo_zero_pi : Real.cos '' Ioo (0 : ℝ) Real.pi = Ioo (-1 : ℝ) 1 := by
  ext x; constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨by simpa using Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2,
      by simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1⟩
  · intro hx
    refine ⟨Real.arccos x, ⟨?_, ?_⟩, Real.cos_arccos hx.1.le hx.2.le⟩
    · simpa [Real.arccos_one] using Real.arccos_lt_arccos hx.1.le hx.2 le_rfl
    · simpa [Real.arccos_neg_one] using Real.arccos_lt_arccos le_rfl hx.1 hx.2.le

private lemma integral_cos_eq_chebIntegral (g : ℝ → ℂ) :
    ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) =
      ∫ x in (-1 : ℝ)..1, g x / (Real.sqrt (1 - x ^ 2) : ℂ) := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← image_cos_Ioo_zero_pi]
  have hinj : InjOn Real.cos (Ioo (0 : ℝ) Real.pi) :=
    Real.strictAntiOn_cos.injOn.mono Ioo_subset_Icc_self
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivWithinAt Real.cos (-Real.sin θ) (Ioo (0 : ℝ) Real.pi) θ :=
    fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun x : ℝ ↦ g x / (Real.sqrt (1 - x ^ 2) : ℂ))]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsqrt : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [← Real.sin_sq θ, Real.sqrt_sq hsin.le]
  rw [abs_neg, abs_of_pos hsin, hsqrt, Complex.real_smul,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hsin.ne')]

private lemma eval_chebyshevT_complex_cos (m : ℤ) (θ : ℝ) :
    (Polynomial.Chebyshev.T ℂ m).eval (Real.cos θ : ℂ) = (Real.cos ((m : ℝ) * θ) : ℂ) := by
  have h := Polynomial.Chebyshev.T_complex_cos (θ := (θ : ℂ)) m
  have hm : (m : ℂ) * (θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) := by push_cast; ring
  rwa [(Complex.ofReal_cos θ).symm, hm, ← Complex.ofReal_cos] at h

/-- Chebyshev integral representation of `modalGreenDimless` on `[-1, 1]`. -/
theorem modalGreenDimless_eq_chebIntegral (α κ : ℝ) (m : ℕ) :
    modalGreenDimless α κ m = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ x in (-1 : ℝ)..1,
      (Complex.exp (Complex.I * (κ : ℂ) * (chebWaveFactor α x : ℂ)) / (chebWaveFactor α x : ℂ)) *
        (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (x : ℂ) / (Real.sqrt (1 - x ^ 2) : ℂ) := by
  rw [modalGreenDimless_def, ← integral_cos_eq_chebIntegral
    (fun x ↦ (Complex.exp (Complex.I * (κ : ℂ) * (chebWaveFactor α x : ℂ)) /
      (chebWaveFactor α x : ℂ)) * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (x : ℂ))]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [chebWaveFactor_def, eval_chebyshevT_complex_cos]; simp

/-- Chebyshev integral representation of $G_{k,m}(r, z, r', z')$ on `[-1, 1]` for separated
cylindrical points. -/
theorem modalGreen_eq_chebIntegral (k : ℝ) (m : ℤ) {r z r' z' : ℝ}
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (hsep : (r, z) ≠ (r', z')) :
    modalGreen k m r z r' z' =
      ((4 * Real.pi ^ 2 * refRadius r z r' z' : ℝ) : ℂ)⁻¹ * ∫ x in (-1 : ℝ)..1,
        (Complex.exp (Complex.I * (dimlessKappa k r z r' z' : ℂ) *
          (chebWaveFactor (singularityParam r z r' z') x : ℂ)) /
          (chebWaveFactor (singularityParam r z r' z') x : ℂ)) *
          (Polynomial.Chebyshev.T ℂ (m.natAbs : ℤ)).eval (x : ℂ) / (Real.sqrt (1 - x ^ 2) : ℂ) := by
  have hR : 0 < refRadius r z r' z' := refRadius_pos (Or.inl hsep)
  rw [modalGreen_eq_refRadius_mul_dimless k m hr hr' hsep, modalGreenDimless_eq_chebIntegral,
    ← mul_assoc]
  congr 1; push_cast; field_simp

private lemma ab_cheb_transform {c R₀ : ℝ} {p : ℕ} (hc : c ≠ 0) (hR : 0 < R₀) {F G : ℝ → ℂ}
    (hFG : ∀ θ : ℝ, F θ = ((R₀ : ℂ) ^ p)⁻¹ * G (Real.cos θ)) :
    ((c * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..Real.pi, F θ) =
      ((c * Real.pi ^ 2 * R₀ ^ p : ℝ) : ℂ)⁻¹ *
        ∫ x in (-1 : ℝ)..1, G x / (Real.sqrt (1 - x ^ 2) : ℂ) := by
  have hRne : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hcne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← integral_cos_eq_chebIntegral G, show ((c * Real.pi ^ 2 * R₀ ^ p : ℝ) : ℂ)⁻¹ =
    ((c * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ((R₀ : ℂ) ^ p)⁻¹ by push_cast; field_simp, mul_assoc]
  congr 1; rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ ↦ hFG θ

private lemma ab_wave_pointwise (k : ℝ) {R₀ α : ℝ} (hR : 0 < R₀) (hα : |α| < 1) (θ : ℝ) :
    R₀ ^ 2 - α * R₀ ^ 2 * Real.cos θ = R₀ ^ 2 * chebWaveFactor α (Real.cos θ) ^ 2 ∧
      Real.sqrt (R₀ ^ 2 - α * R₀ ^ 2 * Real.cos θ) = R₀ * chebWaveFactor α (Real.cos θ) ∧
      Complex.I * (k : ℂ) * ((R₀ * chebWaveFactor α (Real.cos θ) : ℝ) : ℂ) =
        Complex.I * ((k * R₀ : ℝ) : ℂ) * (chebWaveFactor α (Real.cos θ) : ℂ) ∧
      (chebWaveFactor α (Real.cos θ) : ℂ) ≠ 0 ∧ (R₀ : ℂ) ≠ 0 := by
  have hx : Real.cos θ ∈ Icc (-1 : ℝ) 1 := Real.cos_mem_Icc θ
  have hs_pos : 0 < chebWaveFactor α (Real.cos θ) := chebWaveFactor_pos hα hx
  have hw : R₀ ^ 2 - α * R₀ ^ 2 * Real.cos θ = R₀ ^ 2 * chebWaveFactor α (Real.cos θ) ^ 2 := by
    rw [chebWaveFactor_sq hα hx]; ring
  refine ⟨hw, ?_, by push_cast; ring, Complex.ofReal_ne_zero.mpr hs_pos.ne',
    Complex.ofReal_ne_zero.mpr hR.ne'⟩
  rw [hw, Real.sqrt_mul (sq_nonneg R₀), Real.sqrt_sq hR.le, Real.sqrt_sq hs_pos.le]

/-- Chebyshev integral representation of $\frac{\partial G_m}{\partial a}$ in
$(R_0, \alpha, \kappa)$ when $R_0 > 0$ and $|\alpha| < 1$. -/
theorem modalGreenABDa_eq_chebIntegral (k : ℝ) (m : ℕ) {R₀ α : ℝ} (hR : 0 < R₀) (hα : |α| < 1) :
    modalGreenABDa k m (R₀ ^ 2) (α * R₀ ^ 2) =
      ((8 * Real.pi ^ 2 * R₀ ^ 3 : ℝ) : ℂ)⁻¹ * ∫ x in (-1 : ℝ)..1,
        Complex.exp (Complex.I * ((k * R₀ : ℝ) : ℂ) * (chebWaveFactor α x : ℂ)) *
          (Complex.I * ((k * R₀ : ℝ) : ℂ) / (chebWaveFactor α x : ℂ) ^ 2 -
            1 / (chebWaveFactor α x : ℂ) ^ 3) *
          (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (x : ℂ) / (Real.sqrt (1 - x ^ 2) : ℂ) := by
  rw [modalGreenABDa_def]; refine ab_cheb_transform (p := 3) (by norm_num) hR fun θ ↦ ?_
  obtain ⟨hw, hsqrt, hexp, hsne, hRne⟩ := ab_wave_pointwise k hR hα θ
  rw [hsqrt, hw, hexp, eval_chebyshevT_complex_cos]; push_cast; field_simp [hRne, hsne]

/-- Chebyshev integral representation of $\frac{\partial^2 G_m}{\partial a^2}$ in
$(R_0, \alpha, \kappa)$ when $R_0 > 0$ and $|\alpha| < 1$. -/
theorem modalGreenABD2a_eq_chebIntegral (k : ℝ) (m : ℕ) {R₀ α : ℝ} (hR : 0 < R₀) (hα : |α| < 1) :
    modalGreenABD2a k m (R₀ ^ 2) (α * R₀ ^ 2) =
      ((16 * Real.pi ^ 2 * R₀ ^ 5 : ℝ) : ℂ)⁻¹ * ∫ x in (-1 : ℝ)..1,
        Complex.exp (Complex.I * ((k * R₀ : ℝ) : ℂ) * (chebWaveFactor α x : ℂ)) *
          (-(((k * R₀ : ℝ) : ℂ) ^ 2 / (chebWaveFactor α x : ℂ) ^ 3) -
            (3 * Complex.I * ((k * R₀ : ℝ) : ℂ)) / (chebWaveFactor α x : ℂ) ^ 4 +
            3 / (chebWaveFactor α x : ℂ) ^ 5) *
          (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (x : ℂ) / (Real.sqrt (1 - x ^ 2) : ℂ) := by
  rw [modalGreenABD2a_def]; refine ab_cheb_transform (p := 5) (by norm_num) hR fun θ ↦ ?_
  obtain ⟨hw, hsqrt, hexp, hsne, hRne⟩ := ab_wave_pointwise k hR hα θ
  rw [hsqrt, hw, hexp, eval_chebyshevT_complex_cos]; push_cast; field_simp [hRne, hsne]

/-- Chebyshev integral representation of
$\frac{\partial G_m}{\partial a} + \frac{\partial G_m}{\partial b}$ in $(R_0, \alpha, \kappa)$ when
$R_0 > 0$ and $|\alpha| < 1$. -/
theorem modalGreenABDaAddDb_eq_chebIntegral (k : ℝ) (m : ℕ) {R₀ α : ℝ}
    (hR : 0 < R₀) (hα : |α| < 1) :
    modalGreenABDaAddDb k m (R₀ ^ 2) (α * R₀ ^ 2) =
      ((8 * Real.pi ^ 2 * R₀ ^ 3 : ℝ) : ℂ)⁻¹ * ∫ x in (-1 : ℝ)..1,
        Complex.exp (Complex.I * ((k * R₀ : ℝ) : ℂ) * (chebWaveFactor α x : ℂ)) *
          (Complex.I * ((k * R₀ : ℝ) : ℂ) / (chebWaveFactor α x : ℂ) ^ 2 -
            1 / (chebWaveFactor α x : ℂ) ^ 3) * ((1 - x : ℝ) : ℂ) *
          (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (x : ℂ) / (Real.sqrt (1 - x ^ 2) : ℂ) := by
  rw [modalGreenABDaAddDb_def]; refine ab_cheb_transform (p := 3) (by norm_num) hR fun θ ↦ ?_
  obtain ⟨hw, hsqrt, hexp, hsne, hRne⟩ := ab_wave_pointwise k hR hα θ
  rw [hsqrt, hw, hexp, eval_chebyshevT_complex_cos]; push_cast; field_simp [hRne, hsne]

/-- Chebyshev integral representation of
$\frac{\partial^2 G_m}{\partial a^2} + \frac{\partial^2 G_m}{\partial a \partial b}$ in
$(R_0, \alpha, \kappa)$ when $R_0 > 0$ and $|\alpha| < 1$. -/
theorem modalGreenABD2aAddDab_eq_chebIntegral (k : ℝ) (m : ℕ) {R₀ α : ℝ}
    (hR : 0 < R₀) (hα : |α| < 1) :
    modalGreenABD2aAddDab k m (R₀ ^ 2) (α * R₀ ^ 2) =
      ((16 * Real.pi ^ 2 * R₀ ^ 5 : ℝ) : ℂ)⁻¹ * ∫ x in (-1 : ℝ)..1,
        Complex.exp (Complex.I * ((k * R₀ : ℝ) : ℂ) * (chebWaveFactor α x : ℂ)) *
          (-(((k * R₀ : ℝ) : ℂ) ^ 2 / (chebWaveFactor α x : ℂ) ^ 3) -
            (3 * Complex.I * ((k * R₀ : ℝ) : ℂ)) / (chebWaveFactor α x : ℂ) ^ 4 +
            3 / (chebWaveFactor α x : ℂ) ^ 5) * ((1 - x : ℝ) : ℂ) *
          (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (x : ℂ) / (Real.sqrt (1 - x ^ 2) : ℂ) := by
  rw [modalGreenABD2aAddDab_def]; refine ab_cheb_transform (p := 5) (by norm_num) hR fun θ ↦ ?_
  obtain ⟨hw, hsqrt, hexp, hsne, hRne⟩ := ab_wave_pointwise k hR hα θ
  rw [hsqrt, hw, hexp, eval_chebyshevT_complex_cos]; push_cast; field_simp [hRne, hsne]

/-! ### Steepest descent contours and principal-square-root identities -/

/-- Auxiliary contour factor $u_-(\tau) = \tau^2 - i \beta_-$ along $\gamma_1$. -/
noncomputable def uMinus (α τ : ℝ) : ℂ := (τ : ℂ) ^ 2 - Complex.I * (betaMinus α : ℂ)
/-- Explicit formula for `uMinus`. -/
theorem uMinus_def (α τ : ℝ) : uMinus α τ = (τ : ℂ) ^ 2 - Complex.I * (betaMinus α : ℂ) := by rfl
@[simp, grind =] theorem uMinus_re (α τ : ℝ) : (uMinus α τ).re = τ ^ 2 := by simp [uMinus_def, sq]
@[simp, grind =] theorem uMinus_im (α τ : ℝ) : (uMinus α τ).im = -betaMinus α := by
  simp [uMinus_def, sq]
/-- Auxiliary contour factor $u_+(\tau) = \tau^2 - i \beta_+$ along $\gamma_2$. -/
noncomputable def uPlus (α τ : ℝ) : ℂ := (τ : ℂ) ^ 2 - Complex.I * (betaPlus α : ℂ)
/-- Explicit formula for `uPlus`. -/
theorem uPlus_def (α τ : ℝ) : uPlus α τ = (τ : ℂ) ^ 2 - Complex.I * (betaPlus α : ℂ) := by rfl
@[simp, grind =] theorem uPlus_re (α τ : ℝ) : (uPlus α τ).re = τ ^ 2 := by simp [uPlus_def, sq]
@[simp, grind =] theorem uPlus_im (α τ : ℝ) : (uPlus α τ).im = -betaPlus α := by
  simp [uPlus_def, sq]
/-- Nonvanishing of $u_-(\tau)$ when $0 < \alpha < 1$. -/
theorem uMinus_ne_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (τ : ℝ) : uMinus α τ ≠ 0 :=
  fun h0 ↦ (betaMinus_pos hα0 hα1).ne' (by simpa [uMinus_im] using congr_arg Complex.im h0)
/-- Nonvanishing of $u_+(\tau)$ when $0 < \alpha$. -/
theorem uPlus_ne_zero {α : ℝ} (hα0 : 0 < α) (τ : ℝ) : uPlus α τ ≠ 0 :=
  fun h0 ↦ (betaPlus_pos hα0).ne' (by simpa [uPlus_im] using congr_arg Complex.im h0)

/-- Steepest descent contour $\gamma_1(\tau) = 1 + \tau^4 - 2 i \beta_- \tau^2$. -/
noncomputable def gamma1 (α τ : ℝ) : ℂ :=
  1 + (τ : ℂ) ^ 4 - 2 * Complex.I * (betaMinus α : ℂ) * (τ : ℂ) ^ 2
/-- Explicit formula for `gamma1`. -/
theorem gamma1_def (α τ : ℝ) :
    gamma1 α τ = 1 + (τ : ℂ) ^ 4 - 2 * Complex.I * (betaMinus α : ℂ) * (τ : ℂ) ^ 2 := by rfl
@[simp, grind =] theorem gamma1_zero (α : ℝ) : gamma1 α 0 = 1 := by simp [gamma1_def]
@[simp, grind =] theorem gamma1_re (α τ : ℝ) : (gamma1 α τ).re = 1 + τ ^ 4 := by
  simp [gamma1_def, ← Complex.ofReal_pow]
@[simp, grind =] theorem gamma1_im (α τ : ℝ) : (gamma1 α τ).im = -(2 * betaMinus α * τ ^ 2) := by
  simp [gamma1_def, ← Complex.ofReal_pow]

/-- Steepest descent contour $\gamma_2(\tau) = -1 + \tau^4 - 2 i \beta_+ \tau^2$. -/
noncomputable def gamma2 (α τ : ℝ) : ℂ :=
  -1 + (τ : ℂ) ^ 4 - 2 * Complex.I * (betaPlus α : ℂ) * (τ : ℂ) ^ 2
/-- Explicit formula for `gamma2`. -/
theorem gamma2_def (α τ : ℝ) :
    gamma2 α τ = -1 + (τ : ℂ) ^ 4 - 2 * Complex.I * (betaPlus α : ℂ) * (τ : ℂ) ^ 2 := by rfl
@[simp, grind =] theorem gamma2_zero (α : ℝ) : gamma2 α 0 = -1 := by simp [gamma2_def]
@[simp, grind =] theorem gamma2_re (α τ : ℝ) : (gamma2 α τ).re = -1 + τ ^ 4 := by
  simp [gamma2_def, ← Complex.ofReal_pow]
@[simp, grind =] theorem gamma2_im (α τ : ℝ) : (gamma2 α τ).im = -(2 * betaPlus α * τ ^ 2) := by
  simp [gamma2_def, ← Complex.ofReal_pow]

/-- Strict lower-half-plane containment $\mathrm{Im}(\gamma_1(\tau)) < 0$ for $0 < \alpha < 1$ and
$\tau > 0$. -/
theorem gamma1_im_lt_zero {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 < τ) :
    (gamma1 α τ).im < 0 := by
  rw [gamma1_im]; linarith [mul_pos (mul_pos two_pos (betaMinus_pos hα0 hα1)) (sq_pos_of_pos hτ)]

/-- Strict lower-half-plane containment $\mathrm{Im}(\gamma_2(\tau)) < 0$ for $0 < \alpha$ and
$\tau > 0$. -/
theorem gamma2_im_lt_zero {α τ : ℝ} (hα0 : 0 < α) (hτ : 0 < τ) : (gamma2 α τ).im < 0 := by
  rw [gamma2_im]; linarith [mul_pos (mul_pos two_pos (betaPlus_pos hα0)) (sq_pos_of_pos hτ)]

private lemma hasDerivAt_quartic_contour (c₀ β τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (c₀ : ℂ) + (t : ℂ) ^ 4 - 2 * Complex.I * (β : ℂ) * (t : ℂ) ^ 2)
      (4 * (τ : ℂ) * ((τ : ℂ) ^ 2 - Complex.I * (β : ℂ))) τ := by
  have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
  exact (((hasDerivAt_const τ (c₀ : ℂ)).add (hid.pow 4)).sub
    ((hid.pow 2).const_mul _)).congr_deriv (by push_cast; ring)

/-- Derivative $\gamma_1'(\tau) = 4 \tau u_-(\tau)$. -/
theorem hasDerivAt_gamma1 (α τ : ℝ) : HasDerivAt (gamma1 α) (4 * (τ : ℂ) * uMinus α τ) τ := by
  rw [uMinus_def]; exact (hasDerivAt_quartic_contour 1 (betaMinus α) τ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp [gamma1_def])
/-- Explicit formula for `deriv (gamma1 α) τ`. -/
theorem deriv_gamma1 (α τ : ℝ) : deriv (gamma1 α) τ = 4 * (τ : ℂ) * uMinus α τ :=
  (hasDerivAt_gamma1 α τ).deriv

/-- Derivative $\gamma_2'(\tau) = 4 \tau u_+(\tau)$. -/
theorem hasDerivAt_gamma2 (α τ : ℝ) : HasDerivAt (gamma2 α) (4 * (τ : ℂ) * uPlus α τ) τ := by
  rw [uPlus_def]; exact (hasDerivAt_quartic_contour (-1) (betaPlus α) τ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp [gamma2_def])
/-- Explicit formula for `deriv (gamma2 α) τ`. -/
theorem deriv_gamma2 (α τ : ℝ) : deriv (gamma2 α) τ = 4 * (τ : ℂ) * uPlus α τ :=
  (hasDerivAt_gamma2 α τ).deriv

private lemma cpow_half_eq_of_sq_eq {z w : ℂ} (hw_re : 0 < w.re) (hsq : w ^ 2 = z) :
    z ^ (1 / 2 : ℂ) = w := by rw [← hsq, one_div]; exact Complex.sq_cpow_two_inv hw_re

/-- Principal square root of a nonnegative real number coerced to `ℂ`. -/
theorem ofReal_cpow_half_eq_sqrt {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
  rcases hx.eq_or_lt with rfl | hpos
  · norm_num
  · exact cpow_half_eq_of_sq_eq (by simpa using Real.sqrt_pos.mpr hpos)
      (by exact_mod_cast Real.sq_sqrt hx)

/-- Slit-plane membership $1 - z \in \mathrm{slitPlane}$ for $\mathrm{Im}(z) < 0$. -/
theorem one_sub_mem_slitPlane_of_im_lt_zero {z : ℂ} (hz : z.im < 0) :
    1 - z ∈ Complex.slitPlane := by rw [Complex.mem_slitPlane_iff]; right; simp [hz.ne]
/-- Slit-plane membership $1 + z \in \mathrm{slitPlane}$ for $\mathrm{Im}(z) < 0$. -/
theorem one_add_mem_slitPlane_of_im_lt_zero {z : ℂ} (hz : z.im < 0) :
    1 + z ∈ Complex.slitPlane := by rw [Complex.mem_slitPlane_iff]; right; simp [hz.ne]
/-- Slit-plane membership $1 - \alpha z \in \mathrm{slitPlane}$ for $\alpha \ge 0$ and
$\mathrm{Im}(z) < 0$. -/
theorem one_sub_mul_mem_slitPlane_of_im_lt_zero {α : ℝ} (hα : 0 ≤ α) {z : ℂ} (hz : z.im < 0) :
    1 - (α : ℂ) * z ∈ Complex.slitPlane := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp [Complex.one_mem_slitPlane]
  · rw [Complex.mem_slitPlane_iff]; right; simp [hα_pos.ne', hz.ne]

/-- Slit-plane membership $1 - z^2 \in \mathrm{slitPlane}$ for $\mathrm{Im}(z) < 0$. -/
theorem one_sub_sq_mem_slitPlane_of_im_lt_zero {z : ℂ} (hz : z.im < 0) :
    1 - z ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; by_cases hre : z.re = 0
  · left; simp only [sq, Complex.sub_re, Complex.one_re, Complex.mul_re, hre, zero_mul, zero_sub,
      sub_neg_eq_add]; linarith [mul_pos_of_neg_of_neg hz hz]
  · right; simp only [sq, Complex.sub_im, Complex.one_im, Complex.mul_im, zero_sub, neg_ne_zero]
    intro h0; exact mul_ne_zero two_ne_zero (mul_ne_zero hre hz.ne) (by linarith)

/-- Multiplicativity $(1 - z^2)^{1/2} = (1 - z)^{1/2} (1 + z)^{1/2}$ on $\{\mathrm{Im}(z) < 0\}$. -/
theorem one_sub_sq_cpow_half_of_im_lt_zero {z : ℂ} (hz : z.im < 0) :
    (1 - z ^ 2) ^ (1 / 2 : ℂ) = (1 - z) ^ (1 / 2 : ℂ) * (1 + z) ^ (1 / 2 : ℂ) := by
  have h1 : 0 < (1 - z).im := by simp; linarith
  have h2 : (1 + z).im < 0 := by simp; linarith
  have hsum : (1 - z).arg + (1 + z).arg ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [Complex.arg_nonneg_iff.mpr h1.le, Complex.neg_pi_lt_arg (1 + z)],
     by linarith [Complex.arg_le_pi (1 - z), Complex.arg_neg_iff.mpr h2]⟩
  rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring, TauCeti.mul_cpow_of_arg_add_mem hsum]

/-- Slit-plane membership $\tau^2 - 2 i \beta_- \in \mathrm{slitPlane}$ for $0 < \alpha < 1$. -/
theorem sq_sub_two_mul_I_mul_betaMinus_mem_slitPlane {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (τ : ℝ) : (τ : ℂ) ^ 2 - 2 * Complex.I * (betaMinus α : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; right; simp [← Complex.ofReal_pow, (betaMinus_pos hα0 hα1).ne']
/-- Slit-plane membership $\tau^2 - 2 i \beta_+ \in \mathrm{slitPlane}$ for $0 < \alpha$. -/
theorem sq_sub_two_mul_I_mul_betaPlus_mem_slitPlane {α : ℝ} (hα0 : 0 < α) (τ : ℝ) :
    (τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; right; simp [← Complex.ofReal_pow, (betaPlus_pos hα0).ne']
/-- Slit-plane membership $1 + \gamma_1(\tau) \in \mathrm{slitPlane}$ for real $\alpha, \tau$. -/
theorem one_add_gamma1_mem_slitPlane (α τ : ℝ) :
    1 + gamma1 α τ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  simp only [Complex.add_re, Complex.one_re, gamma1_re]; positivity
/-- Slit-plane membership $1 - \gamma_2(\tau) \in \mathrm{slitPlane}$ for $0 < \alpha$. -/
theorem one_sub_gamma2_mem_slitPlane {α : ℝ} (hα0 : 0 < α) (τ : ℝ) :
    1 - gamma2 α τ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; by_cases hτ : τ = 0
  · left; subst hτ; simp
  · right; simp [gamma2_im, (betaPlus_pos hα0).ne', hτ]

private lemma one_sub_mul_contour_cpow_half {α β c₀ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hrel : α * β ^ 2 = 1 - α * c₀) (τ : ℝ) :
    (1 - (α : ℂ) * ((c₀ : ℂ) + (τ : ℂ) ^ 4 - 2 * Complex.I * (β : ℂ) * (τ : ℂ) ^ 2)) ^
        (1 / 2 : ℂ) = Complex.I * (Real.sqrt α : ℂ) * ((τ : ℂ) ^ 2 - Complex.I * (β : ℂ)) := by
  refine cpow_half_eq_of_sq_eq ?_ ?_
  · have hre : (Complex.I * (Real.sqrt α : ℂ) * ((τ : ℂ) ^ 2 - Complex.I * (β : ℂ))).re =
        Real.sqrt α * β := by simp [← Complex.ofReal_pow]
    rw [hre]; exact mul_pos (Real.sqrt_pos.mpr hα) hβ
  · have hsq_sqrt : (Real.sqrt α : ℂ) ^ 2 = (α : ℂ) := by exact_mod_cast Real.sq_sqrt hα.le
    have hrelC : (α : ℂ) * (β : ℂ) ^ 2 = 1 - (α : ℂ) * (c₀ : ℂ) := by exact_mod_cast hrel
    rw [mul_pow, mul_pow, sub_sq, mul_pow, Complex.I_sq, hsq_sqrt]; linear_combination hrelC

/-- Principal-square-root identity $(1 - \alpha \gamma_1(\tau))^{1/2} = i \sqrt{\alpha}\,u_-(\tau)$
for $0 < \alpha < 1$. -/
theorem one_sub_mul_gamma1_cpow_half {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (τ : ℝ) :
    (1 - (α : ℂ) * gamma1 α τ) ^ (1 / 2 : ℂ) = Complex.I * (Real.sqrt α : ℂ) * uMinus α τ := by
  simpa [gamma1_def, uMinus_def] using one_sub_mul_contour_cpow_half (c₀ := 1) hα0
    (betaMinus_pos hα0 hα1) (by simpa using mul_betaMinus_sq hα0 hα1.le) τ
/-- Principal-square-root identity $(1 - \alpha \gamma_2(\tau))^{1/2} = i \sqrt{\alpha}\,u_+(\tau)$
for $0 < \alpha$. -/
theorem one_sub_mul_gamma2_cpow_half {α : ℝ} (hα0 : 0 < α) (τ : ℝ) :
    (1 - (α : ℂ) * gamma2 α τ) ^ (1 / 2 : ℂ) = Complex.I * (Real.sqrt α : ℂ) * uPlus α τ := by
  simpa [gamma2_def, uPlus_def] using one_sub_mul_contour_cpow_half (c₀ := -1) hα0
    (betaPlus_pos hα0) (by simpa using mul_betaPlus_sq hα0) τ

/-- Principal-square-root factorization $(1 - \gamma_1(\tau))^{1/2} =
i \tau (\tau^2 - 2 i \beta_-)^{1/2}$ for $0 < \alpha < 1$ and $\tau \ge 0$. -/
theorem one_sub_gamma1_cpow_half {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 ≤ τ) :
    (1 - gamma1 α τ) ^ (1 / 2 : ℂ) =
      Complex.I * (τ : ℂ) * ((τ : ℂ) ^ 2 - 2 * Complex.I * (betaMinus α : ℂ)) ^ (1 / 2 : ℂ) := by
  rcases hτ.eq_or_lt with rfl | hτ_pos; · simp
  let v : ℂ := (τ : ℂ) ^ 2 - 2 * Complex.I * (betaMinus α : ℂ)
  have hv_ne := Complex.slitPlane_ne_zero (sq_sub_two_mul_I_mul_betaMinus_mem_slitPlane hα0 hα1 τ)
  have hv_im : v.im < 0 := by simp [v, ← Complex.ofReal_pow]; linarith [betaMinus_pos hα0 hα1]
  have hsin_neg : Real.sin (v.arg / 2) < 0 := by
    rw [← neg_pos, ← Real.sin_neg]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Complex.arg_neg_iff.mpr hv_im])
      (by linarith [Complex.neg_pi_lt_arg v, Real.pi_pos])
  have hs_im : (v ^ (1 / 2 : ℂ)).im < 0 := by
    have hlog : Complex.log v * (1 / 2 : ℂ) =
        ((Real.log ‖v‖ / 2 : ℝ) : ℂ) + ((v.arg / 2 : ℝ) : ℂ) * Complex.I := by
      rw [Complex.log]; push_cast; ring
    have him_eq : (v ^ (1 / 2 : ℂ)).im = Real.exp (Real.log ‖v‖ / 2) * Real.sin (v.arg / 2) := by
      rw [Complex.cpow_def_of_ne_zero hv_ne, hlog, Complex.exp_add_mul_I, ← Complex.ofReal_exp,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [-Complex.ofReal_div, -Complex.ofReal_exp, -Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [him_eq]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsin_neg
  refine cpow_half_eq_of_sq_eq ?_ ?_
  · have hre : (Complex.I * (τ : ℂ) * v ^ (1 / 2 : ℂ)).re = -τ * (v ^ (1 / 2 : ℂ)).im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]; nlinarith
  · have hsq_v : (v ^ (1 / 2 : ℂ)) ^ 2 = v := by
      rw [sq, ← Complex.cpow_add _ _ hv_ne]; norm_num; rfl
    rw [mul_pow, mul_pow, Complex.I_sq, hsq_v]; dsimp only [v]; rw [gamma1_def]; ring
/-- Principal-square-root factorization $(1 + \gamma_2(\tau))^{1/2} =
\tau (\tau^2 - 2 i \beta_+)^{1/2}$ for $\tau \ge 0$. -/
theorem one_add_gamma2_cpow_half (α : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (1 + gamma2 α τ) ^ (1 / 2 : ℂ) =
      (τ : ℂ) * ((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) ^ (1 / 2 : ℂ) := by
  have hfac : 1 + gamma2 α τ =
      ((τ ^ 2 : ℝ) : ℂ) * ((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) := by
    rw [gamma2_def]; push_cast; ring
  rw [hfac, TauCeti.ofReal_mul_cpow (sq_nonneg τ), ofReal_cpow_half_eq_sqrt (sq_nonneg τ),
    Real.sqrt_sq hτ]

/-- Non-oscillatory exponential identity along $\gamma_1$ for $0 < \alpha < 1$. -/
theorem exp_I_mul_sqrt_gamma1 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (κ τ : ℝ) :
    Complex.exp (Complex.I * (κ : ℂ) * (1 - (α : ℂ) * gamma1 α τ) ^ (1 / 2 : ℂ)) =
      Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uMinus α τ) := by
  rw [one_sub_mul_gamma1_cpow_half hα0 hα1 τ]; congr 1
  linear_combination (κ : ℂ) * (Real.sqrt α : ℂ) * uMinus α τ * Complex.I_sq
/-- Exact Gaussian decay magnitude along $\gamma_1$ for $0 < \alpha < 1$. -/
theorem norm_exp_I_mul_sqrt_gamma1 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (κ τ : ℝ) :
    ‖Complex.exp (Complex.I * (κ : ℂ) * (1 - (α : ℂ) * gamma1 α τ) ^ (1 / 2 : ℂ))‖ =
      Real.exp (-κ * Real.sqrt α * τ ^ 2) := by
  rw [exp_I_mul_sqrt_gamma1 hα0 hα1 κ τ, Complex.norm_exp]; congr 1
  have hc : -(κ : ℂ) * (Real.sqrt α : ℂ) = ((-κ * Real.sqrt α : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, uMinus_re]; ring
/-- Non-oscillatory exponential identity along $\gamma_2$ for $0 < \alpha$. -/
theorem exp_I_mul_sqrt_gamma2 {α : ℝ} (hα0 : 0 < α) (κ τ : ℝ) :
    Complex.exp (Complex.I * (κ : ℂ) * (1 - (α : ℂ) * gamma2 α τ) ^ (1 / 2 : ℂ)) =
      Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uPlus α τ) := by
  rw [one_sub_mul_gamma2_cpow_half hα0 τ]; congr 1
  linear_combination (κ : ℂ) * (Real.sqrt α : ℂ) * uPlus α τ * Complex.I_sq
/-- Exact Gaussian decay magnitude along $\gamma_2$ for $0 < \alpha$. -/
theorem norm_exp_I_mul_sqrt_gamma2 {α : ℝ} (hα0 : 0 < α) (κ τ : ℝ) :
    ‖Complex.exp (Complex.I * (κ : ℂ) * (1 - (α : ℂ) * gamma2 α τ) ^ (1 / 2 : ℂ))‖ =
      Real.exp (-κ * Real.sqrt α * τ ^ 2) := by
  rw [exp_I_mul_sqrt_gamma2 hα0 κ τ, Complex.norm_exp]; congr 1
  have hc : -(κ : ℂ) * (Real.sqrt α : ℂ) = ((-κ * Real.sqrt α : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, uPlus_re]; ring

/-! ### Clockwise Bernstein ellipse and Chebyshev polynomial bounds -/

/-- Clockwise parametrization $E_\rho(\theta) = a_e \cos\theta - i b_e \sin\theta$ of the
Bernstein ellipse with parameter $\rho$. -/
noncomputable def bernsteinContour (ρ θ : ℝ) : ℂ :=
  (Complex.bernsteinSemiMajor ρ : ℂ) * (Real.cos θ : ℂ) -
    Complex.I * (Complex.bernsteinSemiMinor ρ : ℂ) * (Real.sin θ : ℂ)
/-- Explicit formula for `bernsteinContour`. -/
theorem bernsteinContour_def (ρ θ : ℝ) :
    bernsteinContour ρ θ = (Complex.bernsteinSemiMajor ρ : ℂ) * (Real.cos θ : ℂ) -
      Complex.I * (Complex.bernsteinSemiMinor ρ : ℂ) * (Real.sin θ : ℂ) := by rfl
@[simp, grind =] theorem bernsteinContour_re (ρ θ : ℝ) :
    (bernsteinContour ρ θ).re = Complex.bernsteinSemiMajor ρ * Real.cos θ := by
  simp [bernsteinContour_def, -Complex.ofReal_cos, -Complex.ofReal_sin]
@[simp, grind =] theorem bernsteinContour_im (ρ θ : ℝ) :
    (bernsteinContour ρ θ).im = -(Complex.bernsteinSemiMinor ρ * Real.sin θ) := by
  simp [bernsteinContour_def, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Joukowsky representation $E_\rho(\theta) = \mathrm{joukowsky}(\rho e^{-i\theta})$. -/
theorem bernsteinContour_eq_joukowsky (ρ θ : ℝ) :
    bernsteinContour ρ θ = Complex.joukowsky ((ρ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) := by
  have hc := Complex.joukowsky_circleMap_eq ρ (-θ)
  have hmap : circleMap 0 ρ (-θ) = (ρ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
    simp only [circleMap, zero_add]; congr 2; push_cast; ring
  rw [← hmap, hc, Real.cos_neg, Real.sin_neg, bernsteinContour_def]; push_cast; ring

/-- Membership $E_\rho(\theta) \in \mathrm{bernsteinEllipseBoundary}(\rho)$ for $\rho \ge 0$. -/
theorem bernsteinContour_mem_bernsteinEllipseBoundary {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) :
    bernsteinContour ρ θ ∈ Complex.bernsteinEllipseBoundary ρ := by
  rw [bernsteinContour_eq_joukowsky]; refine Complex.joukowsky_mem_bernsteinEllipseBoundary ?_
  have hexp : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ, hexp, Complex.norm_exp_ofReal_mul_I,
    mul_one]

/-- Derivative $E_\rho'(\theta) = -a_e \sin\theta - i b_e \cos\theta$. -/
theorem hasDerivAt_bernsteinContour (ρ θ : ℝ) :
    HasDerivAt (bernsteinContour ρ)
      (-(Complex.bernsteinSemiMajor ρ : ℂ) * (Real.sin θ : ℂ) -
        Complex.I * (Complex.bernsteinSemiMinor ρ : ℂ) * (Real.cos θ : ℂ)) θ := by
  have hcos : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (-(Real.sin θ : ℂ)) θ := by
    simpa using (Real.hasDerivAt_cos θ).ofReal_comp
  have hsin : HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ)) (Real.cos θ : ℂ) θ :=
    (Real.hasDerivAt_sin θ).ofReal_comp
  refine (((hcos.const_mul (Complex.bernsteinSemiMajor ρ : ℂ)).sub
    (hsin.const_mul (Complex.I * (Complex.bernsteinSemiMinor ρ : ℂ)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp [bernsteinContour_def])).congr_deriv (by ring)
/-- Explicit formula for `deriv (bernsteinContour ρ) θ`. -/
theorem deriv_bernsteinContour (ρ θ : ℝ) :
    deriv (bernsteinContour ρ) θ = -(Complex.bernsteinSemiMajor ρ : ℂ) * (Real.sin θ : ℂ) -
      Complex.I * (Complex.bernsteinSemiMinor ρ : ℂ) * (Real.cos θ : ℂ) :=
  (hasDerivAt_bernsteinContour ρ θ).deriv

/-- Explicit formula $T_m(E_\rho(\theta)) = \frac{1}{2}(\rho^m e^{-i m \theta} +
\rho^{-m} e^{i m \theta})$ for $\rho \neq 0$. -/
theorem eval_chebyshevT_bernsteinContour {ρ : ℝ} (hρ : ρ ≠ 0) (m : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (bernsteinContour ρ θ) =
      ((ρ : ℂ) ^ m * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) +
        ((ρ : ℂ) ^ m)⁻¹ * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) / 2 := by
  let w : ℂ := (ρ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
  have hw : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ) (Complex.exp_ne_zero _)
  rw [bernsteinContour_eq_joukowsky, Complex.eval_chebyshevT_joukowsky hw (m : ℤ)]
  have h1 : w ^ (m : ℤ) = (ρ : ℂ) ^ m * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
    rw [zpow_natCast, mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
  have h2 : w ^ (-(m : ℤ)) = ((ρ : ℂ) ^ m)⁻¹ * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
    rw [zpow_neg, h1, mul_inv, ← Complex.exp_neg]; congr 2; ring
  rw [h1, h2]

/-- Sharp Chebyshev bound $|T_m(z)| \le (\rho^m + \rho^{-m}) / 2$ on $E_\rho$ for $\rho > 0$. -/
theorem norm_eval_chebyshevT_le_on_bernsteinEllipseBoundary {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ)
    {z : ℂ} (hz : z ∈ Complex.bernsteinEllipseBoundary ρ) :
    ‖(Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z‖ ≤ (ρ ^ m + (ρ ^ m)⁻¹) / 2 := by
  obtain ⟨w, hw_norm, rfl⟩ := Complex.mem_bernsteinEllipseBoundary_iff_exists_joukowsky.mp hz
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_norm; linarith
  rw [Complex.eval_chebyshevT_joukowsky hw_ne (m : ℤ), zpow_neg, zpow_natCast, norm_div,
    RCLike.norm_ofNat]
  gcongr; exact (norm_add_le _ _).trans_eq (by rw [norm_inv, norm_pow, hw_norm])

/-- Elementary inequality $\frac{1}{2}(\rho^m + \rho^{-m}) \le \rho^m$ for $\rho \ge 1$. -/
theorem half_pow_add_inv_le_pow {ρ : ℝ} (hρ : 1 ≤ ρ) (m : ℕ) :
    (ρ ^ m + (ρ ^ m)⁻¹) / 2 ≤ ρ ^ m := by
  linarith [one_le_pow₀ (n := m) hρ, inv_le_one_of_one_le₀ (one_le_pow₀ (n := m) hρ)]

/-- Growth bound $|T_m(z)| \le \rho^m$ on the Bernstein ellipse $E_\rho$ for $\rho \ge 1$. -/
theorem norm_eval_chebyshevT_le_pow_on_bernsteinEllipseBoundary {ρ : ℝ} (hρ : 1 ≤ ρ) (m : ℕ)
    {z : ℂ} (hz : z ∈ Complex.bernsteinEllipseBoundary ρ) :
    ‖(Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z‖ ≤ ρ ^ m :=
  (norm_eval_chebyshevT_le_on_bernsteinEllipseBoundary (lt_of_lt_of_le zero_lt_one hρ) m hz).trans
    (half_pow_add_inv_le_pow hρ m)

/-- Prescribed cancellation bound $|T_m(z)| \le B$ on $E_{B^{1/m}}$ for $B \ge 1$ and $m \ge 1$. -/
theorem norm_eval_chebyshevT_le_of_rpow {B : ℝ} (hB : 1 ≤ B) {m : ℕ} (hm : 1 ≤ m)
    {z : ℂ} (hz : z ∈ Complex.bernsteinEllipseBoundary (B ^ ((m : ℝ)⁻¹))) :
    ‖(Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z‖ ≤ B := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρ : 1 ≤ B ^ ((m : ℝ)⁻¹) := Real.one_le_rpow hB (by positivity)
  refine (norm_eval_chebyshevT_le_pow_on_bernsteinEllipseBoundary hρ m hz).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_trans zero_le_one hB), inv_mul_cancel₀ hm0,
    Real.rpow_one]

/-! ### Exact contour–ellipse intersections in the lower half-plane -/

/-- Cosine $\cos\theta_1$ of the clockwise intersection angle between $\gamma_1$ and $E_\rho$. -/
noncomputable def cosTheta1 (α ρ : ℝ) : ℝ :=
  (-Complex.bernsteinSemiMajor ρ + Real.sqrt (Complex.bernsteinSemiMajor ρ ^ 2 +
    (Complex.bernsteinSemiMinor ρ ^ 2 / betaMinus α ^ 2) *
      (1 + Complex.bernsteinSemiMinor ρ ^ 2 / (4 * betaMinus α ^ 2)))) /
    (Complex.bernsteinSemiMinor ρ ^ 2 / (2 * betaMinus α ^ 2))
/-- Explicit formula for `cosTheta1`. -/
theorem cosTheta1_def (α ρ : ℝ) :
    cosTheta1 α ρ = (-Complex.bernsteinSemiMajor ρ + Real.sqrt (Complex.bernsteinSemiMajor ρ ^ 2 +
      (Complex.bernsteinSemiMinor ρ ^ 2 / betaMinus α ^ 2) *
        (1 + Complex.bernsteinSemiMinor ρ ^ 2 / (4 * betaMinus α ^ 2)))) /
      (Complex.bernsteinSemiMinor ρ ^ 2 / (2 * betaMinus α ^ 2)) := by rfl

/-- Cosine $\cos\theta_2$ of the clockwise intersection angle between $\gamma_2$ and $E_\rho$. -/
noncomputable def cosTheta2 (α ρ : ℝ) : ℝ :=
  (-Complex.bernsteinSemiMajor ρ + Real.sqrt (Complex.bernsteinSemiMajor ρ ^ 2 -
    (Complex.bernsteinSemiMinor ρ ^ 2 / betaPlus α ^ 2) *
      (1 - Complex.bernsteinSemiMinor ρ ^ 2 / (4 * betaPlus α ^ 2)))) /
    (Complex.bernsteinSemiMinor ρ ^ 2 / (2 * betaPlus α ^ 2))
/-- Explicit formula for `cosTheta2`. -/
theorem cosTheta2_def (α ρ : ℝ) :
    cosTheta2 α ρ = (-Complex.bernsteinSemiMajor ρ + Real.sqrt (Complex.bernsteinSemiMajor ρ ^ 2 -
      (Complex.bernsteinSemiMinor ρ ^ 2 / betaPlus α ^ 2) *
        (1 - Complex.bernsteinSemiMinor ρ ^ 2 / (4 * betaPlus α ^ 2)))) /
      (Complex.bernsteinSemiMinor ρ ^ 2 / (2 * betaPlus α ^ 2)) := by rfl

/-- Clockwise intersection angle $\theta_1 = \arccos(\cos\theta_1)$ of $\gamma_1$ with $E_\rho$. -/
noncomputable def theta1 (α ρ : ℝ) : ℝ := Real.arccos (cosTheta1 α ρ)
/-- Explicit formula for `theta1`. -/
theorem theta1_def (α ρ : ℝ) : theta1 α ρ = Real.arccos (cosTheta1 α ρ) := by rfl
/-- Clockwise intersection angle $\theta_2 = \arccos(\cos\theta_2)$ of $\gamma_2$ with $E_\rho$. -/
noncomputable def theta2 (α ρ : ℝ) : ℝ := Real.arccos (cosTheta2 α ρ)
/-- Explicit formula for `theta2`. -/
theorem theta2_def (α ρ : ℝ) : theta2 α ρ = Real.arccos (cosTheta2 α ρ) := by rfl
/-- Truncation parameter $\tau_1 = \sqrt{\frac{b_e \sin\theta_1}{2 \beta_-}}$ along $\gamma_1$. -/
noncomputable def tau1 (α ρ : ℝ) : ℝ :=
  Real.sqrt (Complex.bernsteinSemiMinor ρ * Real.sin (theta1 α ρ) / (2 * betaMinus α))
/-- Explicit formula for `tau1`. -/
theorem tau1_def (α ρ : ℝ) : tau1 α ρ =
    Real.sqrt (Complex.bernsteinSemiMinor ρ * Real.sin (theta1 α ρ) / (2 * betaMinus α)) := by rfl
/-- Truncation parameter $\tau_2 = \sqrt{\frac{b_e \sin\theta_2}{2 \beta_+}}$ along $\gamma_2$. -/
noncomputable def tau2 (α ρ : ℝ) : ℝ :=
  Real.sqrt (Complex.bernsteinSemiMinor ρ * Real.sin (theta2 α ρ) / (2 * betaPlus α))
/-- Explicit formula for `tau2`. -/
theorem tau2_def (α ρ : ℝ) : tau2 α ρ =
    Real.sqrt (Complex.bernsteinSemiMinor ρ * Real.sin (theta2 α ρ) / (2 * betaPlus α)) := by rfl

private lemma cosTheta1_quad_and_bounds {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 1 < ρ) :
    0 < cosTheta1 α ρ ∧ cosTheta1 α ρ < 1 ∧
      Complex.bernsteinSemiMajor ρ * cosTheta1 α ρ =
        1 + (Complex.bernsteinSemiMinor ρ ^ 2 / (4 * betaMinus α ^ 2)) *
          (1 - cosTheta1 α ρ ^ 2) := by
  let a := Complex.bernsteinSemiMajor ρ; let b := Complex.bernsteinSemiMinor ρ; let β := betaMinus α
  have ha1 : 1 < a := Complex.one_lt_bernsteinSemiMajor hρ
  have hb0 : 0 < b := Complex.bernsteinSemiMinor_pos hρ; have hβ0 : 0 < β := betaMinus_pos hα0 hα1
  let q := b ^ 2 / (4 * β ^ 2); have hq0 : 0 < q := by positivity
  let D := a ^ 2 + (b ^ 2 / β ^ 2) * (1 + b ^ 2 / (4 * β ^ 2))
  have hD_eq : D = a ^ 2 + 4 * q * (1 + q) := by simp only [D, q]; field_simp
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  have hc : cosTheta1 α ρ = (-a + Real.sqrt D) / (2 * q) := by
    rw [cosTheta1_def]; change (-a + Real.sqrt D) / (b ^ 2 / (2 * β ^ 2)) = _
    congr 1; simp only [q]; field_simp; norm_num
  have hsqrt_sq : Real.sqrt D ^ 2 = a ^ 2 + 4 * q * (1 + q) := by
    rw [Real.sq_sqrt hD_pos.le, hD_eq]
  have hgt_a : a < Real.sqrt D := by by_contra! hle; nlinarith [Real.sqrt_nonneg D, hsqrt_sq]
  have hlt_aq : Real.sqrt D < a + 2 * q := by by_contra! hge; nlinarith [hsqrt_sq]
  have h1 : 2 * q * cosTheta1 α ρ + a = Real.sqrt D := by rw [hc]; field_simp [hq0.ne']; ring
  have h2 : (2 * q * cosTheta1 α ρ + a) ^ 2 = a ^ 2 + 4 * q * (1 + q) := by rw [h1, hsqrt_sq]
  exact ⟨by rw [hc]; exact div_pos (by linarith) (by positivity),
    by rw [hc, div_lt_one (by positivity)]; linarith, by nlinarith [hq0]⟩

private lemma cosTheta2_quad_and_bounds {α ρ : ℝ} (hα0 : 0 < α) (hρ : 1 < ρ) :
    -1 < cosTheta2 α ρ ∧ cosTheta2 α ρ < 1 ∧
      Complex.bernsteinSemiMajor ρ * cosTheta2 α ρ =
        -1 + (Complex.bernsteinSemiMinor ρ ^ 2 / (4 * betaPlus α ^ 2)) *
          (1 - cosTheta2 α ρ ^ 2) := by
  let a := Complex.bernsteinSemiMajor ρ; let b := Complex.bernsteinSemiMinor ρ; let β := betaPlus α
  have ha1 : 1 < a := Complex.one_lt_bernsteinSemiMajor hρ
  have hb0 : 0 < b := Complex.bernsteinSemiMinor_pos hρ; have hβ0 : 0 < β := betaPlus_pos hα0
  have hab_sq : a ^ 2 - b ^ 2 = 1 :=
    Complex.bernsteinSemiMajor_sq_sub_bernsteinSemiMinor_sq (by linarith)
  let q := b ^ 2 / (4 * β ^ 2); have hq0 : 0 < q := by positivity
  let D := a ^ 2 - (b ^ 2 / β ^ 2) * (1 - b ^ 2 / (4 * β ^ 2))
  have hD_eq : D = a ^ 2 - 4 * q * (1 - q) := by simp only [D, q]; field_simp
  have hD_pos : 0 < D := by
    rw [show D = b ^ 2 + (1 - 2 * q) ^ 2 by linear_combination hD_eq + hab_sq]; positivity
  have hc : cosTheta2 α ρ = (-a + Real.sqrt D) / (2 * q) := by
    rw [cosTheta2_def]; change (-a + Real.sqrt D) / (b ^ 2 / (2 * β ^ 2)) = _
    congr 1; simp only [q]; field_simp; norm_num
  have hsqrt_sq : Real.sqrt D ^ 2 = a ^ 2 - 4 * q * (1 - q) := by
    rw [Real.sq_sqrt hD_pos.le, hD_eq]
  have hgt : a - 2 * q < Real.sqrt D := by by_contra! hle; nlinarith [Real.sqrt_nonneg D, hsqrt_sq]
  have hlt : Real.sqrt D < a + 2 * q := by by_contra! hge; nlinarith [hsqrt_sq]
  have h1 : 2 * q * cosTheta2 α ρ + a = Real.sqrt D := by rw [hc]; field_simp [hq0.ne']; ring
  have h2 : (2 * q * cosTheta2 α ρ + a) ^ 2 = a ^ 2 - 4 * q * (1 - q) := by rw [h1, hsqrt_sq]
  exact ⟨by rw [hc, lt_div_iff₀ (by positivity)]; linarith,
    by rw [hc, div_lt_one (by positivity)]; linarith, by nlinarith [hq0]⟩

/-- Strict bounds $0 < \cos\theta_1 < 1$ for $0 < \alpha < 1$ and $1 < \rho$. -/
theorem cosTheta1_mem_Ioo {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 1 < ρ) :
    cosTheta1 α ρ ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1, _⟩ := cosTheta1_quad_and_bounds hα0 hα1 hρ; exact ⟨h0, h1⟩
/-- Strict ordering $-1 < \cos\theta_2 < \cos\theta_1$ for $0 < \alpha < 1$ and $1 < \rho$. -/
theorem cosTheta2_lt_cosTheta1 {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 1 < ρ) :
    -1 < cosTheta2 α ρ ∧ cosTheta2 α ρ < cosTheta1 α ρ := by
  obtain ⟨hc1_pos, hc1_lt, hq1⟩ := cosTheta1_quad_and_bounds hα0 hα1 hρ
  obtain ⟨hc2_gt, hc2_lt, hq2⟩ := cosTheta2_quad_and_bounds hα0 hρ
  refine ⟨hc2_gt, ?_⟩; by_contra! hle
  have hb0 : 0 < Complex.bernsteinSemiMinor ρ := Complex.bernsteinSemiMinor_pos hρ
  have ha0 : 0 < Complex.bernsteinSemiMajor ρ := Complex.bernsteinSemiMajor_pos (by linarith)
  have hβm : 0 < betaMinus α := betaMinus_pos hα0 hα1
  have hβlt : betaMinus α < betaPlus α := betaMinus_lt_betaPlus hα0 hα1.le
  have hq_lt : Complex.bernsteinSemiMinor ρ ^ 2 / (4 * betaPlus α ^ 2) <
      Complex.bernsteinSemiMinor ρ ^ 2 / (4 * betaMinus α ^ 2) := by gcongr
  have hmul_lt : (Complex.bernsteinSemiMinor ρ ^ 2 / (4 * betaPlus α ^ 2)) *
        (1 - cosTheta2 α ρ ^ 2) <
      (Complex.bernsteinSemiMinor ρ ^ 2 / (4 * betaMinus α ^ 2)) *
        (1 - cosTheta1 α ρ ^ 2) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hq_lt (by nlinarith))
      (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  nlinarith [hq1, hq2]
/-- Strict angle ordering $0 < \theta_1 < \theta_2 < \pi$ for $0 < \alpha < 1$ and $1 < \rho$. -/
theorem theta1_lt_theta2_lt_pi {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 1 < ρ) :
    0 < theta1 α ρ ∧ theta1 α ρ < theta2 α ρ ∧ theta2 α ρ < Real.pi := by
  obtain ⟨hc1_pos, hc1_lt⟩ := cosTheta1_mem_Ioo hα0 hα1 hρ
  obtain ⟨hc2_gt, hc2_lt_c1⟩ := cosTheta2_lt_cosTheta1 hα0 hα1 hρ
  rw [theta1_def, theta2_def]
  exact ⟨by simpa [Real.arccos_one] using Real.arccos_lt_arccos (by linarith) hc1_lt le_rfl,
    Real.arccos_lt_arccos hc2_gt.le hc2_lt_c1 hc1_lt.le,
    by simpa [Real.arccos_neg_one] using Real.arccos_lt_arccos le_rfl hc2_gt (by linarith)⟩
/-- Strict positivity $\tau_1 > 0$ for $0 < \alpha < 1$ and $1 < \rho$. -/
theorem tau1_pos {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 1 < ρ) : 0 < tau1 α ρ := by
  obtain ⟨h0, h12, h2pi⟩ := theta1_lt_theta2_lt_pi hα0 hα1 hρ
  have hsin := Real.sin_pos_of_pos_of_lt_pi h0 (h12.trans h2pi)
  have hb := Complex.bernsteinSemiMinor_pos hρ; have hβ := betaMinus_pos hα0 hα1
  rw [tau1_def, Real.sqrt_pos]; positivity
/-- Strict positivity $\tau_2 > 0$ for $0 < \alpha < 1$ and $1 < \rho$. -/
theorem tau2_pos {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 1 < ρ) : 0 < tau2 α ρ := by
  obtain ⟨h0, h12, h2pi⟩ := theta1_lt_theta2_lt_pi hα0 hα1 hρ
  have hsin := Real.sin_pos_of_pos_of_lt_pi (h0.trans h12) h2pi
  have hb := Complex.bernsteinSemiMinor_pos hρ; have hβ := betaPlus_pos hα0
  rw [tau2_def, Real.sqrt_pos]; positivity

private lemma contour_intersection_eq {c₀ ρ c θ β : ℝ} (hθ : θ = Real.arccos c)
    (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) (hsin : 0 < Real.sin θ)
    (hb : 0 < Complex.bernsteinSemiMinor ρ) (hβ : 0 < β)
    (hquad : Complex.bernsteinSemiMajor ρ * c =
      c₀ + (Complex.bernsteinSemiMinor ρ ^ 2 / (4 * β ^ 2)) * (1 - c ^ 2)) :
    let τ := Real.sqrt (Complex.bernsteinSemiMinor ρ * Real.sin θ / (2 * β))
    ((c₀ : ℂ) + (τ : ℂ) ^ 4 - 2 * Complex.I * (β : ℂ) * (τ : ℂ) ^ 2) = bernsteinContour ρ θ := by
  intro τ
  have hcos : Real.cos θ = c := by rw [hθ]; exact Real.cos_arccos hc_lo hc_hi
  have htau_sq : τ ^ 2 = Complex.bernsteinSemiMinor ρ * Real.sin θ / (2 * β) :=
    Real.sq_sqrt (by positivity)
  apply Complex.ext
  · have hre : ((c₀ : ℂ) + (τ : ℂ) ^ 4 - 2 * Complex.I * (β : ℂ) * (τ : ℂ) ^ 2).re =
        c₀ + τ ^ 4 := by simp [← Complex.ofReal_pow]
    rw [hre, bernsteinContour_re, hcos, hquad, show τ ^ 4 = (τ ^ 2) ^ 2 by ring, htau_sq]
    field_simp [hβ.ne']; rw [Real.sin_sq, hcos]; ring
  · have him : ((c₀ : ℂ) + (τ : ℂ) ^ 4 - 2 * Complex.I * (β : ℂ) * (τ : ℂ) ^ 2).im =
        -(2 * β * τ ^ 2) := by simp [← Complex.ofReal_pow]
    rw [him, bernsteinContour_im, htau_sq]; field_simp [hβ.ne']

/-- Exact contour–ellipse intersection $\gamma_1(\tau_1) = E_\rho(\theta_1)$ for $0 < \alpha < 1$
and $1 < \rho$. -/
theorem gamma1_tau1_eq_bernsteinContour {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 1 < ρ) :
    gamma1 α (tau1 α ρ) = bernsteinContour ρ (theta1 α ρ) := by
  obtain ⟨hc1_pos, hc1_lt, hquad⟩ := cosTheta1_quad_and_bounds hα0 hα1 hρ
  obtain ⟨h0, h12, h2pi⟩ := theta1_lt_theta2_lt_pi hα0 hα1 hρ
  simpa [gamma1_def, tau1_def] using contour_intersection_eq (theta1_def α ρ)
    (by linarith) hc1_lt.le (Real.sin_pos_of_pos_of_lt_pi h0 (h12.trans h2pi))
    (Complex.bernsteinSemiMinor_pos hρ) (betaMinus_pos hα0 hα1) hquad

/-- Exact contour–ellipse intersection $\gamma_2(\tau_2) = E_\rho(\theta_2)$ for $0 < \alpha < 1$
and $1 < \rho$. -/
theorem gamma2_tau2_eq_bernsteinContour {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 1 < ρ) :
    gamma2 α (tau2 α ρ) = bernsteinContour ρ (theta2 α ρ) := by
  obtain ⟨hc2_gt, hc2_lt, hquad⟩ := cosTheta2_quad_and_bounds hα0 hρ
  obtain ⟨h0, h12, h2pi⟩ := theta1_lt_theta2_lt_pi hα0 hα1 hρ
  simpa [gamma2_def, tau2_def] using contour_intersection_eq (theta2_def α ρ)
    hc2_gt.le hc2_lt.le (Real.sin_pos_of_pos_of_lt_pi (h0.trans h12) h2pi)
    (Complex.bernsteinSemiMinor_pos hρ) (betaPlus_pos hα0) hquad

/-- Strict lower-half-plane containment $\mathrm{Im}(E_\rho(\theta)) < 0$ on the entire truncated
Bernstein ellipse arc $\theta \in [\theta_1, \theta_2]$ for $0 < \alpha < 1$ and $1 < \rho$. -/
theorem bernsteinContour_im_lt_zero {α ρ θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 1 < ρ)
    (hθ : θ ∈ Icc (theta1 α ρ) (theta2 α ρ)) :
    (bernsteinContour ρ θ).im < 0 := by
  obtain ⟨h0, _, h2pi⟩ := theta1_lt_theta2_lt_pi hα0 hα1 hρ
  have hsin := Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le h0 hθ.1) (lt_of_le_of_lt hθ.2 h2pi)
  rw [bernsteinContour_im]; linarith [mul_pos (Complex.bernsteinSemiMinor_pos hρ) hsin]

end Papers.arxiv_2605_09952
