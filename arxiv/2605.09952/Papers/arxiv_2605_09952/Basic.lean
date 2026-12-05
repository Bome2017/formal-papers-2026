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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Modal Green's Functions of the 3D Helmholtz Equation and Dimensionless Parametrization

This module formalizes Section 2 of *Fast Evaluation of the Azimuthal Fourier Modes of the 3D
Helmholtz Green's Function and Their Derivatives* (`arXiv:2605.09952`):
1. The 3D Helmholtz Green's function `helmholtzGreen3D` on `EuclideanSpace ℝ (Fin 3)`, cylindrical
   coordinates `cylindricalPoint`, Euclidean distance `norm_cylindricalPoint_sub`, and azimuthal
   Fourier modes `modalGreen` ($G_{k,m}$), including azimuthal shift invariance and explicit
   cylindrical integral representation (`modalGreen_eq_cylindricalIntegral`).
2. The dimensionless parametrization `refRadius` ($R_0$), `dimlessKappa` ($\kappa$),
   `singularityParam` ($\alpha$), `betaMinus` ($\beta_-$), and `betaPlus` ($\beta_+$), with exact
   domain bounds `0 ≤ α < 1`, `0 < β_- < β_+`, symmetry `modalGreen_neg` ($G_{k,-m} = G_{k,m}$),
   and cosine integral reduction `modalGreen_eq_cosineIntegral`.
3. The transition mode index `transitionMode` ($m^*$) and the near-axis power-series expansion in
   powers of $\alpha$ (`nearAxisPoly`, `modalGreenDimless_nearAxis_bound`,
   `modalGreenDimless_nearAxisExpansion`, and `modalGreen_nearAxis_bound`).

## Main declarations

* `Papers.arxiv_2605_09952.cylindricalPoint`,
  `Papers.arxiv_2605_09952.norm_cylindricalPoint_sub`
* `Papers.arxiv_2605_09952.helmholtzGreen3D`, `Papers.arxiv_2605_09952.modalGreen`
* `Papers.arxiv_2605_09952.refRadius`, `Papers.arxiv_2605_09952.dimlessKappa`,
  `Papers.arxiv_2605_09952.singularityParam`
* `Papers.arxiv_2605_09952.betaMinus`, `Papers.arxiv_2605_09952.betaPlus`
* `Papers.arxiv_2605_09952.modalGreen_eq_cylindricalIntegral`,
  `Papers.arxiv_2605_09952.modalGreen_neg`
* `Papers.arxiv_2605_09952.modalGreen_eq_cosineIntegral`,
  `Papers.arxiv_2605_09952.transitionMode`
* `Papers.arxiv_2605_09952.modalGreenDimless`, `Papers.arxiv_2605_09952.nearAxisPoly`
* `Papers.arxiv_2605_09952.modalGreenDimless_nearAxis_bound`
* `Papers.arxiv_2605_09952.modalGreenDimless_nearAxisExpansion`
* `Papers.arxiv_2605_09952.modalGreen_nearAxis_bound`

## Source correspondence

`main1.tex`, Section 2:
* `\label{eq:mgf}`, `\label{eq:helmgf}`: `Papers.arxiv_2605_09952.helmholtzGreen3D`,
  `Papers.arxiv_2605_09952.modalGreen`,
  `Papers.arxiv_2605_09952.modalGreen_eq_shifted_integral`.
* `\label{eq:mgf_explicit}`: `Papers.arxiv_2605_09952.modalGreen_eq_cylindricalIntegral`.
* `\label{eq:r0}`, `\label{eq:kanda}`: `Papers.arxiv_2605_09952.refRadius`,
  `Papers.arxiv_2605_09952.dimlessKappa`, `Papers.arxiv_2605_09952.singularityParam`.
* `\label{eq:mgf4}`: `Papers.arxiv_2605_09952.modalGreen_eq_cosineIntegral`,
  `Papers.arxiv_2605_09952.modalGreen_neg`.
* `\label{eq:gmparas}`: `Papers.arxiv_2605_09952.betaMinus`, `Papers.arxiv_2605_09952.betaPlus`.
* `\label{eq:nearaxis}`: `Papers.arxiv_2605_09952.nearAxisPoly`,
  `Papers.arxiv_2605_09952.modalGreenDimless_nearAxis_bound`,
  `Papers.arxiv_2605_09952.modalGreenDimless_nearAxisExpansion`,
  `Papers.arxiv_2605_09952.modalGreen_nearAxis_bound`.
* `\label{eq:mstar}`: `Papers.arxiv_2605_09952.transitionMode`.

## Formalization Notes

None.
-/

public section

open Complex MeasureTheory Filter Set
open scoped Topology Real Nat

namespace Papers.arxiv_2605_09952

/-! ### Cylindrical geometry and 3D Helmholtz Green's function -/

/-- The 3D Euclidean point with cylindrical coordinates `(r, phi, z)`. -/
noncomputable def cylindricalPoint (r phi z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![r * Real.cos phi, r * Real.sin phi, z]

/-- Explicit formula for `cylindricalPoint`. -/
theorem cylindricalPoint_def (r phi z : ℝ) :
    cylindricalPoint r phi z =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![r * Real.cos phi, r * Real.sin phi, z] := by rfl

@[simp, grind =]
theorem cylindricalPoint_apply_zero (r phi z : ℝ) :
    cylindricalPoint r phi z 0 = r * Real.cos phi := by rfl

@[simp, grind =]
theorem cylindricalPoint_apply_one (r phi z : ℝ) :
    cylindricalPoint r phi z 1 = r * Real.sin phi := by rfl

@[simp, grind =]
theorem cylindricalPoint_apply_two (r phi z : ℝ) :
    cylindricalPoint r phi z 2 = z := by rfl

/-- Squared Euclidean distance between two points in cylindrical coordinates `(r, phi, z)` and
`(r', phi', z')`, expressed as `r² + r'² + (z - z')² - 2 r r' cos(phi - phi')`. -/
theorem normSq_cylindricalPoint_sub (r phi z r' phi' z' : ℝ) :
    ‖cylindricalPoint r phi z - cylindricalPoint r' phi' z'‖ ^ 2 =
      r ^ 2 + r' ^ 2 + (z - z') ^ 2 - 2 * r * r' * Real.cos (phi - phi') := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, cylindricalPoint_apply_zero, cylindricalPoint_apply_one,
    cylindricalPoint_apply_two, Real.norm_eq_abs, sq_abs]
  have hcos : Real.cos (phi - phi') =
      Real.cos phi * Real.cos phi' + Real.sin phi * Real.sin phi' :=
    Real.cos_sub phi phi'
  have hc1 : Real.cos phi ^ 2 + Real.sin phi ^ 2 = 1 := Real.cos_sq_add_sin_sq phi
  have hc2 : Real.cos phi' ^ 2 + Real.sin phi' ^ 2 = 1 := Real.cos_sq_add_sin_sq phi'
  linear_combination r ^ 2 * hc1 + r' ^ 2 * hc2 + 2 * r * r' * hcos

/-- Euclidean distance `‖x - x'‖` between cylindrical points `(r, phi, z)` and
`(r', phi', z')`. -/
theorem norm_cylindricalPoint_sub (r phi z r' phi' z' : ℝ) :
    ‖cylindricalPoint r phi z - cylindricalPoint r' phi' z'‖ =
      Real.sqrt (r ^ 2 + r' ^ 2 + (z - z') ^ 2 - 2 * r * r' * Real.cos (phi - phi')) := by
  rw [← Real.sqrt_sq (norm_nonneg _), normSq_cylindricalPoint_sub]

/-- The 3D Helmholtz Green's function $G_k(\|\mathbf{x} - \mathbf{x}'\|) =
\frac{e^{i k \|\mathbf{x} - \mathbf{x}'\|}}{4\pi \|\mathbf{x} - \mathbf{x}'\|}$.
Using Lean division, this evaluates to `0` at coincidental points `x = x'`. -/
noncomputable def helmholtzGreen3D (k : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((4 * Real.pi : ℝ) : ℂ)⁻¹ *
    (Complex.exp (Complex.I * (k : ℂ) * (‖x - y‖ : ℂ)) / (‖x - y‖ : ℂ))

/-- Explicit formula for `helmholtzGreen3D`. -/
theorem helmholtzGreen3D_def (k : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    helmholtzGreen3D k x y =
      ((4 * Real.pi : ℝ) : ℂ)⁻¹ *
        (Complex.exp (Complex.I * (k : ℂ) * (‖x - y‖ : ℂ)) / (‖x - y‖ : ℂ)) := by rfl

/-- Spatial symmetry $G_k(\mathbf{x}, \mathbf{y}) = G_k(\mathbf{y}, \mathbf{x})$. -/
theorem helmholtzGreen3D_symm (k : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    helmholtzGreen3D k x y = helmholtzGreen3D k y x := by
  simp [helmholtzGreen3D_def, norm_sub_rev]

/-- Self-evaluation of totalized `helmholtzGreen3D` at coincidental points. -/
@[simp, grind =]
theorem helmholtzGreen3D_self (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    helmholtzGreen3D k x x = 0 := by
  simp [helmholtzGreen3D_def]

/-- The $m$-th azimuthal Fourier mode $G_{k,m}(r, z, r', z')$ of the 3D Helmholtz Green's
function. -/
noncomputable def modalGreen (k : ℝ) (m : ℤ) (r z r' z' : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
    helmholtzGreen3D k (cylindricalPoint r θ z) (cylindricalPoint r' 0 z') *
      Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))

/-- Explicit integral formula for `modalGreen`. -/
theorem modalGreen_def (k : ℝ) (m : ℤ) (r z r' z' : ℝ) :
    modalGreen k m r z r' z' = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
      helmholtzGreen3D k (cylindricalPoint r θ z) (cylindricalPoint r' 0 z') *
        Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by rfl

/-- Azimuthal invariance: evaluating $G_{k,m}$ with arbitrary target angle `phi` and shifted
source angle `phi - θ` yields the same Fourier mode `modalGreen`. -/
theorem modalGreen_eq_shifted_integral (k : ℝ) (m : ℤ) (r z r' z' phi : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        helmholtzGreen3D k (cylindricalPoint r phi z) (cylindricalPoint r' (phi - θ) z') *
          Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
      modalGreen k m r z r' z' := by
  rw [modalGreen_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [helmholtzGreen3D_def, norm_cylindricalPoint_sub, sub_zero, sub_sub_cancel]

/-- Explicit cylindrical-coordinate integral representation of $G_{k,m}$. -/
theorem modalGreen_eq_cylindricalIntegral (k : ℝ) (m : ℤ) (r z r' z' : ℝ) :
    modalGreen k m r z r' z' = ((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
      (Complex.exp (Complex.I * (k : ℂ) *
        (Real.sqrt (r ^ 2 + r' ^ 2 + (z - z') ^ 2 - 2 * r * r' * Real.cos θ) : ℂ)) /
        (Real.sqrt (r ^ 2 + r' ^ 2 + (z - z') ^ 2 - 2 * r * r' * Real.cos θ) : ℂ)) *
        Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
  rw [modalGreen_def]
  have hcon : ((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ((4 * Real.pi : ℝ) : ℂ)⁻¹ := by
    push_cast; field_simp; ring
  rw [hcon, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [helmholtzGreen3D_def, norm_cylindricalPoint_sub, sub_zero]
  ring

/-! ### Dimensionless parametrization and mode symmetry -/

/-- Reference distance $R_0 = \sqrt{r^2 + r'^2 + (z - z')^2}$. -/
noncomputable def refRadius (r z r' z' : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 + r' ^ 2 + (z - z') ^ 2)

/-- Explicit formula for `refRadius`. -/
theorem refRadius_def (r z r' z' : ℝ) :
    refRadius r z r' z' = Real.sqrt (r ^ 2 + r' ^ 2 + (z - z') ^ 2) := by rfl

@[simp]
theorem refRadius_nonneg (r z r' z' : ℝ) : 0 ≤ refRadius r z r' z' :=
  Real.sqrt_nonneg _

/-- Squared reference distance $R_0^2 = r^2 + r'^2 + (z - z')^2$. -/
theorem refRadius_sq (r z r' z' : ℝ) :
    refRadius r z r' z' ^ 2 = r ^ 2 + r' ^ 2 + (z - z') ^ 2 := by
  rw [refRadius_def, Real.sq_sqrt (by positivity)]

/-- Positivity of `refRadius` when points are separated or not both on the $z$-axis. -/
theorem refRadius_pos {r z r' z' : ℝ} (hsep : (r, z) ≠ (r', z') ∨ r ≠ 0 ∨ r' ≠ 0) :
    0 < refRadius r z r' z' := by
  rw [refRadius_def, Real.sqrt_pos]
  rcases hsep with hne | hr | hr'
  · have hpos : 0 < (r - r') ^ 2 + (z - z') ^ 2 := by
      by_contra! hle
      have h0 : (r - r') ^ 2 + (z - z') ^ 2 = 0 := le_antisymm hle (by positivity)
      have hr0 : r - r' = 0 := by nlinarith [sq_nonneg (z - z')]
      have hz0 : z - z' = 0 := by nlinarith [sq_nonneg (r - r')]
      exact hne (Prod.ext (sub_eq_zero.mp hr0) (sub_eq_zero.mp hz0))
    nlinarith [sq_nonneg (r + r')]
  · positivity
  · positivity

/-- Dimensionless frequency parameter $\kappa = k R_0$. -/
noncomputable def dimlessKappa (k r z r' z' : ℝ) : ℝ :=
  k * refRadius r z r' z'

/-- Explicit formula for `dimlessKappa`. -/
theorem dimlessKappa_def (k r z r' z' : ℝ) :
    dimlessKappa k r z r' z' = k * refRadius r z r' z' := by rfl

/-- Dimensionless geometric singularity parameter $\alpha = 2 r r' / R_0^2$. -/
noncomputable def singularityParam (r z r' z' : ℝ) : ℝ :=
  2 * r * r' / refRadius r z r' z' ^ 2

/-- Explicit formula for `singularityParam`. -/
theorem singularityParam_def (r z r' z' : ℝ) :
    singularityParam r z r' z' = 2 * r * r' / refRadius r z r' z' ^ 2 := by rfl

/-- Nonnegativity of $\alpha$ when $r, r' \ge 0$. -/
theorem singularityParam_nonneg {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (z z' : ℝ) :
    0 ≤ singularityParam r z r' z' := by
  rw [singularityParam_def]
  positivity

/-- Strict positivity of $\alpha$ when $r, r' > 0$. -/
theorem singularityParam_pos {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (z z' : ℝ) :
    0 < singularityParam r z r' z' := by
  rw [singularityParam_def]
  have hR : 0 < refRadius r z r' z' := refRadius_pos (Or.inr (Or.inl hr.ne'))
  positivity

/-- Upper bound $\alpha < 1$ whenever $(r, z) \neq (r', z')$. -/
theorem singularityParam_lt_one {r z r' z' : ℝ} (hsep : (r, z) ≠ (r', z')) :
    singularityParam r z r' z' < 1 := by
  have hR : 0 < refRadius r z r' z' := refRadius_pos (Or.inl hsep)
  have hR2 : 0 < refRadius r z r' z' ^ 2 := sq_pos_of_pos hR
  rw [singularityParam_def, div_lt_one hR2, refRadius_sq]
  have hpos : 0 < (r - r') ^ 2 + (z - z') ^ 2 := by
    by_contra! hle
    have h0 : (r - r') ^ 2 + (z - z') ^ 2 = 0 := le_antisymm hle (by positivity)
    have hr0 : r - r' = 0 := by nlinarith [sq_nonneg (z - z')]
    have hz0 : z - z' = 0 := by nlinarith [sq_nonneg (r - r')]
    exact hsep (Prod.ext (sub_eq_zero.mp hr0) (sub_eq_zero.mp hz0))
  linarith

/-- Near-singular geometric parameter $\beta_- = \sqrt{1/\alpha - 1}$. -/
noncomputable def betaMinus (α : ℝ) : ℝ :=
  Real.sqrt (α⁻¹ - 1)

/-- Explicit formula for `betaMinus`. -/
theorem betaMinus_def (α : ℝ) : betaMinus α = Real.sqrt (α⁻¹ - 1) := by rfl

/-- Complementary geometric parameter $\beta_+ = \sqrt{1/\alpha + 1}$. -/
noncomputable def betaPlus (α : ℝ) : ℝ :=
  Real.sqrt (α⁻¹ + 1)

/-- Explicit formula for `betaPlus`. -/
theorem betaPlus_def (α : ℝ) : betaPlus α = Real.sqrt (α⁻¹ + 1) := by rfl

/-- Square identity $\beta_-^2 = \alpha^{-1} - 1$ for $0 < \alpha \le 1$. -/
theorem betaMinus_sq {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    betaMinus α ^ 2 = α⁻¹ - 1 := by
  rw [betaMinus_def, Real.sq_sqrt]
  exact sub_nonneg.mpr ((one_le_inv₀ hα0).mpr hα1)

/-- Square identity $\beta_+^2 = \alpha^{-1} + 1$ for $0 < \alpha$. -/
theorem betaPlus_sq {α : ℝ} (hα0 : 0 < α) :
    betaPlus α ^ 2 = α⁻¹ + 1 := by
  rw [betaPlus_def, Real.sq_sqrt (by positivity)]

/-- Strict positivity $\beta_- > 0$ for $0 < \alpha < 1$. -/
theorem betaMinus_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < betaMinus α := by
  rw [betaMinus_def, Real.sqrt_pos, sub_pos]
  exact (one_lt_inv₀ hα0).mpr hα1

/-- Lower bound $\sqrt{2} < \beta_+$ for $0 < \alpha < 1$. -/
theorem sqrt_two_lt_betaPlus {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.sqrt 2 < betaPlus α := by
  rw [betaPlus_def]
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith [(one_lt_inv₀ hα0).mpr hα1])

/-- Strict positivity $\beta_+ > 0$ for $0 < \alpha$. -/
theorem betaPlus_pos {α : ℝ} (hα0 : 0 < α) : 0 < betaPlus α := by
  rw [betaPlus_def, Real.sqrt_pos]
  positivity

/-- Ordering $\beta_- < \beta_+$ for $0 < \alpha \le 1$. -/
theorem betaMinus_lt_betaPlus {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    betaMinus α < betaPlus α := by
  rw [betaMinus_def, betaPlus_def]
  exact Real.sqrt_lt_sqrt (sub_nonneg.mpr ((one_le_inv₀ hα0).mpr hα1)) (by linarith)

/-- Identity $\alpha \beta_-^2 = 1 - \alpha$ for $0 < \alpha \le 1$. -/
theorem mul_betaMinus_sq {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    α * betaMinus α ^ 2 = 1 - α := by
  rw [betaMinus_sq hα0 hα1]; field_simp

/-- Identity $\alpha \beta_+^2 = 1 + \alpha$ for $0 < \alpha$. -/
theorem mul_betaPlus_sq {α : ℝ} (hα0 : 0 < α) :
    α * betaPlus α ^ 2 = 1 + α := by
  rw [betaPlus_sq hα0]; field_simp

/-- Coordinate formula $\beta_- = \sqrt{\frac{(r - r')^2 + (z - z')^2}{2 r r'}}$ when
$r, r' > 0$. -/
theorem betaMinus_singularityParam {r z r' z' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    betaMinus (singularityParam r z r' z') =
      Real.sqrt (((r - r') ^ 2 + (z - z') ^ 2) / (2 * r * r')) := by
  rw [betaMinus_def, singularityParam_def, refRadius_sq]
  congr 1
  have hrr' : 2 * r * r' ≠ 0 := by positivity
  rw [inv_div]
  field_simp
  ring

/-- Mode reflection symmetry $G_{k,-m} = G_{k,m}$. -/
@[simp, grind =]
theorem modalGreen_neg (k : ℝ) (m : ℤ) (r z r' z' : ℝ) :
    modalGreen k (-m) r z r' z' = modalGreen k m r z r' z' := by
  rw [modalGreen_def, modalGreen_def]
  congr 1
  have hc := intervalIntegral.integral_comp_neg
    (f := fun θ : ℝ ↦ helmholtzGreen3D k (cylindricalPoint r θ z) (cylindricalPoint r' 0 z') *
      Complex.exp (-Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ))) (a := -Real.pi) (b := Real.pi)
  simp only [neg_neg] at hc
  rw [← hc]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have h1 : helmholtzGreen3D k (cylindricalPoint r (-θ) z) (cylindricalPoint r' 0 z') =
      helmholtzGreen3D k (cylindricalPoint r θ z) (cylindricalPoint r' 0 z') := by
    simp only [helmholtzGreen3D_def, norm_cylindricalPoint_sub, sub_zero, Real.cos_neg]
  rw [h1]
  congr 2
  push_cast
  ring

/-- Dimensionless azimuthal Green's function kernel factor
$\frac{1}{4\pi^2} \int_0^\pi \frac{e^{i\kappa \sqrt{1 - \alpha\cos\theta}}}{\sqrt{1 -
\alpha\cos\theta}} \cos(m\theta)\,d\theta$. -/
noncomputable def modalGreenDimless (α κ : ℝ) (m : ℕ) : ℂ :=
  ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
    (Complex.exp (Complex.I * (κ : ℂ) * (Real.sqrt (1 - α * Real.cos θ) : ℂ)) /
      (Real.sqrt (1 - α * Real.cos θ) : ℂ)) * (Real.cos ((m : ℝ) * θ) : ℂ)

/-- Explicit formula for `modalGreenDimless`. -/
theorem modalGreenDimless_def (α κ : ℝ) (m : ℕ) :
    modalGreenDimless α κ m = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      (Complex.exp (Complex.I * (κ : ℂ) * (Real.sqrt (1 - α * Real.cos θ) : ℂ)) /
        (Real.sqrt (1 - α * Real.cos θ) : ℂ)) * (Real.cos ((m : ℝ) * θ) : ℂ) := by rfl

private lemma one_sub_alpha_cos_pos {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (θ : ℝ) :
    0 < 1 - α * Real.cos θ := by
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith

private lemma modalGreen_kernel_continuous {k r z r' z' : ℝ}
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (hsep : (r, z) ≠ (r', z')) :
    Continuous fun θ : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) *
        (Real.sqrt (r ^ 2 + r' ^ 2 + (z - z') ^ 2 - 2 * r * r' * Real.cos θ) : ℂ)) /
        (Real.sqrt (r ^ 2 + r' ^ 2 + (z - z') ^ 2 - 2 * r * r' * Real.cos θ) : ℂ) := by
  have hR : 0 < refRadius r z r' z' := refRadius_pos (Or.inl hsep)
  have hα0 : 0 ≤ singularityParam r z r' z' := singularityParam_nonneg hr hr' z z'
  have hα1 : singularityParam r z r' z' < 1 := singularityParam_lt_one hsep
  refine Continuous.div (Continuous.cexp ?_) ?_ fun θ ↦ ?_
  · exact Continuous.mul continuous_const (Complex.continuous_ofReal.comp
      (Continuous.sqrt (continuous_const.sub (continuous_const.mul Real.continuous_cos))))
  · exact Complex.continuous_ofReal.comp
      (Continuous.sqrt (continuous_const.sub (continuous_const.mul Real.continuous_cos)))
  · rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    have h1 := one_sub_alpha_cos_pos hα0 hα1 θ
    rw [singularityParam_def, refRadius_sq] at h1
    have hR2 : 0 < r ^ 2 + r' ^ 2 + (z - z') ^ 2 := by
      have := hR
      rw [refRadius_def, Real.sqrt_pos] at this
      exact this
    have hmul := mul_pos hR2 h1
    calc 0 < (r ^ 2 + r' ^ 2 + (z - z') ^ 2) *
          (1 - 2 * r * r' / (r ^ 2 + r' ^ 2 + (z - z') ^ 2) * Real.cos θ) := hmul
      _ = r ^ 2 + r' ^ 2 + (z - z') ^ 2 - 2 * r * r' * Real.cos θ := by
          field_simp

/-- Cosine integral representation on $[0, \pi]$ for $G_{k,m}(r, z, r', z')$ in terms of
$R_0$, $\kappa$, and $\alpha$ when $r, r' \ge 0$ and $(r, z) \neq (r', z')$. -/
theorem modalGreen_eq_cosineIntegral (k : ℝ) (m : ℤ) {r z r' z' : ℝ}
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (hsep : (r, z) ≠ (r', z')) :
    modalGreen k m r z r' z' =
      ((4 * Real.pi ^ 2 * refRadius r z r' z' : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        (Complex.exp (Complex.I * (dimlessKappa k r z r' z' : ℂ) *
          (Real.sqrt (1 - singularityParam r z r' z' * Real.cos θ) : ℂ)) /
          (Real.sqrt (1 - singularityParam r z r' z' * Real.cos θ) : ℂ)) *
          (Real.cos ((m.natAbs : ℝ) * θ) : ℂ) := by
  let F : ℝ → ℂ := fun θ ↦
    Complex.exp (Complex.I * (k : ℂ) *
      (Real.sqrt (r ^ 2 + r' ^ 2 + (z - z') ^ 2 - 2 * r * r' * Real.cos θ) : ℂ)) /
      (Real.sqrt (r ^ 2 + r' ^ 2 + (z - z') ^ 2 - 2 * r * r' * Real.cos θ) : ℂ)
  have hFcont : Continuous F := modalGreen_kernel_continuous hr hr' hsep
  have hcos_int : modalGreen k m r z r' z' =
      ((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        F θ * (Real.cos ((m : ℝ) * θ) : ℂ) := by
    rw [modalGreen_eq_cylindricalIntegral]
    congr 1
    have hsplit : (fun θ : ℝ ↦ F θ * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) =
        fun θ ↦ F θ * (Real.cos ((m : ℝ) * θ) : ℂ) -
          Complex.I * (F θ * (Real.sin ((m : ℝ) * θ) : ℂ)) := by
      ext θ
      have hexp : Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
          (Real.cos ((m : ℝ) * θ) : ℂ) - Complex.I * (Real.sin ((m : ℝ) * θ) : ℂ) := by
        have harg : -Complex.I * (m : ℂ) * (θ : ℂ) = (((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, neg_mul,
          Real.cos_neg, Real.sin_neg]
        push_cast
        ring
      rw [hexp]
      ring
    have hint1 : IntervalIntegrable (fun θ ↦ F θ * (Real.cos ((m : ℝ) * θ) : ℂ))
        volume (-Real.pi) Real.pi :=
      (hFcont.mul (Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun θ ↦ Complex.I * (F θ * (Real.sin ((m : ℝ) * θ) : ℂ)))
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hFcont.mul (Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
    rw [hsplit, intervalIntegral.integral_sub hint1 hint2]
    have hodd : ∫ θ in (-Real.pi)..Real.pi, F θ * (Real.sin ((m : ℝ) * θ) : ℂ) = 0 := by
      have hneg : ∀ θ : ℝ, F (-θ) * (Real.sin ((m : ℝ) * (-θ)) : ℂ) =
          -(F θ * (Real.sin ((m : ℝ) * θ) : ℂ)) := fun θ ↦ by
        simp [F, Real.cos_neg, Real.sin_neg]
      have hc := intervalIntegral.integral_comp_neg
        (f := fun θ : ℝ ↦ F θ * (Real.sin ((m : ℝ) * θ) : ℂ)) (a := -Real.pi) (b := Real.pi)
      simp only [neg_neg] at hc
      have hi : ∫ θ in (-Real.pi)..Real.pi, F θ * (Real.sin ((m : ℝ) * θ) : ℂ) =
          -(∫ θ in (-Real.pi)..Real.pi, F θ * (Real.sin ((m : ℝ) * θ) : ℂ)) := by
        calc ∫ θ in (-Real.pi)..Real.pi, F θ * (Real.sin ((m : ℝ) * θ) : ℂ)
            = ∫ θ in (-Real.pi)..Real.pi, F (-θ) * (Real.sin ((m : ℝ) * (-θ)) : ℂ) := hc.symm
          _ = ∫ θ in (-Real.pi)..Real.pi, -(F θ * (Real.sin ((m : ℝ) * θ) : ℂ)) :=
              intervalIntegral.integral_congr fun θ _ ↦ hneg θ
          _ = -(∫ θ in (-Real.pi)..Real.pi, F θ * (Real.sin ((m : ℝ) * θ) : ℂ)) :=
              intervalIntegral.integral_neg
      linear_combination (1 / 2 : ℂ) * hi
    rw [intervalIntegral.integral_const_mul, hodd, mul_zero, sub_zero]
  have heven : ∫ θ in (-Real.pi)..Real.pi, F θ * (Real.cos ((m : ℝ) * θ) : ℂ) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, F θ * (Real.cos ((m : ℝ) * θ) : ℂ) := by
    have hFcos : Continuous fun θ : ℝ ↦ F θ * (Real.cos ((m : ℝ) * θ) : ℂ) :=
      hFcont.mul (Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := -Real.pi) (b := 0)
      (c := Real.pi) (μ := volume)
      (hFcos.intervalIntegrable (-Real.pi) 0) (hFcos.intervalIntegrable 0 Real.pi)
    rw [← hsplit]
    have hleft : ∫ θ in (-Real.pi)..(0 : ℝ), F θ * (Real.cos ((m : ℝ) * θ) : ℂ) =
        ∫ θ in (0 : ℝ)..Real.pi, F θ * (Real.cos ((m : ℝ) * θ) : ℂ) := by
      have hc := intervalIntegral.integral_comp_neg
        (f := fun θ : ℝ ↦ F θ * (Real.cos ((m : ℝ) * θ) : ℂ)) (a := -Real.pi) (b := 0)
      simp only [neg_zero, neg_neg] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [F, Real.cos_neg]
    rw [hleft, two_mul]
  rw [hcos_int, heven]
  have hRpos : 0 < refRadius r z r' z' := refRadius_pos (Or.inl hsep)
  have hfac : ∀ θ : ℝ, r ^ 2 + r' ^ 2 + (z - z') ^ 2 - 2 * r * r' * Real.cos θ =
      refRadius r z r' z' ^ 2 * (1 - singularityParam r z r' z' * Real.cos θ) := fun θ ↦ by
    rw [singularityParam_def, refRadius_sq]
    have hR2 : r ^ 2 + r' ^ 2 + (z - z') ^ 2 ≠ 0 := by nlinarith [refRadius_sq r z r' z']
    field_simp
  have hsqrt : ∀ θ : ℝ,
      Real.sqrt (r ^ 2 + r' ^ 2 + (z - z') ^ 2 - 2 * r * r' * Real.cos θ) =
        refRadius r z r' z' * Real.sqrt (1 - singularityParam r z r' z' * Real.cos θ) := fun θ ↦ by
    rw [hfac θ, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hRpos.le]
  have hnat : ∀ θ : ℝ, Real.cos ((m : ℝ) * θ) = Real.cos ((m.natAbs : ℝ) * θ) := fun θ ↦ by
    rcases Int.natAbs_eq m with hm | hm <;> rw [hm] <;> simp [Real.cos_neg]
  let J := ∫ θ in (0 : ℝ)..Real.pi,
    (Complex.exp (Complex.I * (dimlessKappa k r z r' z' : ℂ) *
      (Real.sqrt (1 - singularityParam r z r' z' * Real.cos θ) : ℂ)) /
      (Real.sqrt (1 - singularityParam r z r' z' * Real.cos θ) : ℂ)) *
      (Real.cos ((m.natAbs : ℝ) * θ) : ℂ)
  have hcongr : ∫ θ in (0 : ℝ)..Real.pi, F θ * (Real.cos ((m : ℝ) * θ) : ℂ) =
      (refRadius r z r' z' : ℂ)⁻¹ * J := by
    change _ = (refRadius r z r' z' : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, _
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hexp : Complex.I * (k : ℂ) *
        ((Real.sqrt (r ^ 2 + r' ^ 2 + (z - z') ^ 2 - 2 * r * r' * Real.cos θ) : ℝ) : ℂ) =
        Complex.I * (dimlessKappa k r z r' z' : ℂ) *
          (Real.sqrt (1 - singularityParam r z r' z' * Real.cos θ) : ℂ) := by
      rw [hsqrt θ, dimlessKappa_def]
      push_cast
      ring
    simp only [F]
    rw [hexp, hsqrt θ, hnat θ, Complex.ofReal_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [hcongr]
  have hcoef : ((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * (2 * (refRadius r z r' z' : ℂ)⁻¹) =
      ((4 * Real.pi ^ 2 * refRadius r z r' z' : ℝ) : ℂ)⁻¹ := by
    push_cast
    have hRne : (refRadius r z r' z' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    norm_num
  change ((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * (2 * ((refRadius r z r' z' : ℂ)⁻¹ * J)) =
      ((4 * Real.pi ^ 2 * refRadius r z r' z' : ℝ) : ℂ)⁻¹ * J
  calc ((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * (2 * ((refRadius r z r' z' : ℂ)⁻¹ * J))
      = (((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * (2 * (refRadius r z r' z' : ℂ)⁻¹)) * J := by ring
    _ = ((4 * Real.pi ^ 2 * refRadius r z r' z' : ℝ) : ℂ)⁻¹ * J := by rw [hcoef]

/-- Factoring $G_{k,m}$ as $R_0^{-1} \cdot \mathrm{modalGreenDimless}(\alpha, \kappa, |m|)$. -/
theorem modalGreen_eq_refRadius_mul_dimless (k : ℝ) (m : ℤ) {r z r' z' : ℝ}
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (hsep : (r, z) ≠ (r', z')) :
    modalGreen k m r z r' z' = ((refRadius r z r' z' : ℝ) : ℂ)⁻¹ *
      modalGreenDimless (singularityParam r z r' z') (dimlessKappa k r z r' z') m.natAbs := by
  rw [modalGreen_eq_cosineIntegral k m hr hr' hsep, modalGreenDimless_def]
  have hRpos : 0 < refRadius r z r' z' := refRadius_pos (Or.inl hsep)
  have hcoef : ((4 * Real.pi ^ 2 * refRadius r z r' z' : ℝ) : ℂ)⁻¹ =
      ((refRadius r z r' z' : ℝ) : ℂ)⁻¹ * ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ := by
    push_cast; field_simp
  rw [hcoef, mul_assoc]

/-- Exact value on the axis $\alpha = 0$, $m = 0$: $\frac{e^{i\kappa}}{4\pi}$. -/
@[simp, grind =]
theorem modalGreenDimless_zero_zero (κ : ℝ) :
    modalGreenDimless 0 κ 0 = ((4 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (κ : ℂ)) := by
  rw [modalGreenDimless_def]
  simp only [zero_mul, sub_zero, Real.sqrt_one, Complex.ofReal_one, mul_one, div_one,
    Nat.cast_zero, Real.cos_zero, intervalIntegral.integral_const, Complex.real_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-! ### Transition mode index and near-axis expansion -/

/-- Decay transition mode $m^* = \frac{\kappa}{\sqrt{2}} \sqrt{1 - \sqrt{1 - \alpha^2}}$. -/
noncomputable def transitionMode (α κ : ℝ) : ℝ :=
  (κ / Real.sqrt 2) * Real.sqrt (1 - Real.sqrt (1 - α ^ 2))

/-- Explicit formula for `transitionMode`. -/
theorem transitionMode_def (α κ : ℝ) :
    transitionMode α κ = (κ / Real.sqrt 2) * Real.sqrt (1 - Real.sqrt (1 - α ^ 2)) := by rfl

/-- Nonnegativity of `transitionMode` for $\kappa \ge 0$. -/
theorem transitionMode_nonneg (α : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ transitionMode α κ := by
  rw [transitionMode_def]
  positivity

/-- Strict positivity of `transitionMode` when $\alpha \neq 0$, $|\alpha| \le 1$, and
$\kappa > 0$. -/
theorem transitionMode_pos {α κ : ℝ} (hα0 : α ≠ 0) (hα1 : |α| ≤ 1) (hκ : 0 < κ) :
    0 < transitionMode α κ := by
  rw [transitionMode_def]
  refine mul_pos (div_pos hκ (Real.sqrt_pos.mpr two_pos)) (Real.sqrt_pos.mpr ?_)
  rw [sub_pos, Real.sqrt_lt' one_pos]
  have hle : α ^ 2 ≤ 1 := by
    have hsq : |α| ^ 2 ≤ 1 := by nlinarith [hα1, abs_nonneg α]
    rwa [sq_abs] at hsq
  nlinarith [hle, sq_pos_iff.mpr hα0]

private noncomputable def nearAxisBaseFun (r : ℕ) (u : ℝ) : ℝ :=
  (Real.sqrt (1 - u) - 1) ^ r * (Real.sqrt (1 - u))⁻¹

private lemma contDiffOn_sqrt_one_sub :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun u : ℝ ↦ Real.sqrt (1 - u)) (Iio 1) := by
  intro u hu
  have h1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) Real.sqrt (1 - u) :=
    Real.contDiffAt_sqrt (sub_ne_zero.mpr (ne_of_gt hu))
  have h2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun x : ℝ ↦ 1 - x) u :=
    (contDiff_const.sub contDiff_id).contDiffAt
  exact (h1.comp u h2).contDiffWithinAt

private lemma contDiffOn_nearAxisBaseFun (r : ℕ) :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) (nearAxisBaseFun r) (Iio 1) := by
  have hsqrt := contDiffOn_sqrt_one_sub
  exact ((hsqrt.sub contDiffOn_const).pow r).mul
    (hsqrt.inv fun u hu ↦ (Real.sqrt_pos.mpr (sub_pos.mpr hu)).ne')

private lemma contDiffAt_nearAxisBaseFun (r : ℕ) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (nearAxisBaseFun r) 0 :=
  (contDiffOn_nearAxisBaseFun r).contDiffAt (isOpen_Iio.mem_nhds one_pos)

private lemma iteratedDeriv_pow_zero {l r : ℕ} (hlr : l < r) :
    iteratedDeriv l (fun x : ℝ ↦ x ^ r) 0 = 0 := by
  induction l generalizing r with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact zero_pow (by omega)
  | succ l ih =>
    have hderiv : deriv (fun y : ℝ ↦ y ^ r) = fun x ↦ (r : ℝ) * x ^ (r - 1) := by
      ext x
      exact (hasDerivAt_pow r x).deriv
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, ih (by omega), mul_zero]

private lemma iteratedDeriv_nearAxisBaseFun_zero_eq_zero {r j : ℕ} (hjr : j < r) :
    iteratedDeriv j (nearAxisBaseFun r) 0 = 0 := by
  let h : ℝ → ℝ := fun u ↦ ((-1 : ℝ) * (Real.sqrt (1 - u) + 1)⁻¹) ^ r * (Real.sqrt (1 - u))⁻¹
  have hsqrt := contDiffOn_sqrt_one_sub
  have hh_smooth : ContDiffAt ℝ (⊤ : WithTop ℕ∞) h 0 := by
    refine (((contDiffOn_const.mul ((hsqrt.add contDiffOn_const).inv fun u hu ↦ ?_)).pow r).mul
      (hsqrt.inv fun u hu ↦ (Real.sqrt_pos.mpr (sub_pos.mpr hu)).ne')).contDiffAt
        (isOpen_Iio.mem_nhds one_pos)
    linarith [Real.sqrt_nonneg (1 - u)]
  have heq : nearAxisBaseFun r =ᶠ[𝓝 (0 : ℝ)] fun u ↦ u ^ r * h u := by
    filter_upwards [isOpen_Iio.mem_nhds one_pos] with u hu
    have hden : Real.sqrt (1 - u) + 1 ≠ 0 := by linarith [Real.sqrt_nonneg (1 - u)]
    have hrat : Real.sqrt (1 - u) - 1 = u * ((-1 : ℝ) * (Real.sqrt (1 - u) + 1)⁻¹) := by
      have hsq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt (sub_pos.mpr hu).le
      field_simp
      linarith
    simp only [nearAxisBaseFun, h, hrat, mul_pow]
    ring
  rw [heq.iteratedDeriv_eq]
  rw [iteratedDeriv_fun_mul (f := fun u : ℝ ↦ u ^ r) (g := h)
    ((contDiff_id.pow r).contDiffAt.of_le le_top)
    (hh_smooth.of_le le_top)]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkr : k < r := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans_lt hjr
  rw [iteratedDeriv_pow_zero hkr]
  simp

/-- Unnormalized $j$-th Taylor coefficient polynomial in $\kappa$ multiplying $\alpha^j$ in the
near-axis expansion of the Green's function kernel. -/
noncomputable def nearAxisPolyQ (j : ℕ) : Polynomial ℂ :=
  ∑ r ∈ Finset.range (j + 1),
    Polynomial.C (((iteratedDeriv j (fun u : ℝ ↦ (Real.sqrt (1 - u) - 1) ^ r *
      (Real.sqrt (1 - u))⁻¹) 0 / (j ! : ℝ) : ℝ) : ℂ) * Complex.I ^ r / (r ! : ℂ)) *
      Polynomial.X ^ r

/-- Explicit formula for `nearAxisPolyQ`. -/
theorem nearAxisPolyQ_def (j : ℕ) :
    nearAxisPolyQ j = ∑ r ∈ Finset.range (j + 1),
      Polynomial.C (((iteratedDeriv j (fun u : ℝ ↦ (Real.sqrt (1 - u) - 1) ^ r *
        (Real.sqrt (1 - u))⁻¹) 0 / (j ! : ℝ) : ℝ) : ℂ) * Complex.I ^ r / (r ! : ℂ)) *
        Polynomial.X ^ r := by rfl

private lemma nearAxisPolyQ_eq (j : ℕ) :
    nearAxisPolyQ j = ∑ r ∈ Finset.range (j + 1),
      Polynomial.C (((iteratedDeriv j (nearAxisBaseFun r) 0 / (j ! : ℝ) : ℝ) : ℂ) *
        Complex.I ^ r / (r ! : ℂ)) * Polynomial.X ^ r := by
  rfl

/-- Normalized cosine moment $\frac{1}{\pi}\int_0^\pi \cos^j(\theta)\cos(m\theta)\,d\theta$. -/
noncomputable def cosMoment (m j : ℕ) : ℝ :=
  Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ j * Real.cos ((m : ℝ) * θ)

/-- Explicit formula for `cosMoment`. -/
theorem cosMoment_def (m j : ℕ) :
    cosMoment m j =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ j * Real.cos ((m : ℝ) * θ) := by rfl

private lemma integral_exp_int_mul_I_eq_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) = 0 := by
  let c : ℂ := Complex.I * (n : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
  have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
        (Complex.exp (c * (θ : ℂ))) θ := fun θ _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
    convert ((hlin.cexp).div_const c) using 1
    field_simp
  have hint_c : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)))
      volume (-Real.pi) Real.pi :=
    (Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c]
  have hpi : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
    have h2pi : c * (Real.pi : ℂ) =
        c * ((-Real.pi : ℝ) : ℂ) + n * (2 * Real.pi * Complex.I) := by
      simp only [c, Complex.ofReal_neg]; ring
    rw [h2pi, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hpi, sub_self]

private lemma cosMoment_eq_zero_of_forall_ne {m j : ℕ}
    (hne : ∀ k ≤ j,
      (2 * (k : ℤ) - j + m : ℤ) ≠ 0 ∧ (2 * (k : ℤ) - j - m : ℤ) ≠ 0) :
    cosMoment m j = 0 := by
  rw [cosMoment, mul_eq_zero]
  right
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, ← intervalIntegral.integral_ofReal]
  have heven : (∫ θ in (0 : ℝ)..Real.pi,
      ((Real.cos θ ^ j * Real.cos ((m : ℝ) * θ) : ℝ) : ℂ)) =
      (2 : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        ((Real.cos θ ^ j * Real.cos ((m : ℝ) * θ) : ℝ) : ℂ) := by
    have hcont : Continuous fun θ : ℝ ↦
        ((Real.cos θ ^ j * Real.cos ((m : ℝ) * θ) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((Real.continuous_cos.pow j).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable (-Real.pi) 0) (hcont.intervalIntegrable 0 Real.pi)
    have hleft : ∫ θ in (-Real.pi)..(0 : ℝ),
          ((Real.cos θ ^ j * Real.cos ((m : ℝ) * θ) : ℝ) : ℂ) =
        ∫ θ in (0 : ℝ)..Real.pi,
          ((Real.cos θ ^ j * Real.cos ((m : ℝ) * θ) : ℝ) : ℂ) := by
      have hc := intervalIntegral.integral_comp_neg (f := fun θ : ℝ ↦
        ((Real.cos θ ^ j * Real.cos ((m : ℝ) * θ) : ℝ) : ℂ)) (a := -Real.pi) (b := 0)
      simp only [neg_zero, neg_neg] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [Real.cos_neg]
    rw [← hadd, hleft, ← two_mul]
    simp
  rw [heven, mul_eq_zero]
  right
  have hexpand : (fun θ : ℝ ↦ ((Real.cos θ ^ j * Real.cos ((m : ℝ) * θ) : ℝ) : ℂ)) =
      fun θ : ℝ ↦ ((2 : ℂ) ^ (j + 1))⁻¹ * ∑ k ∈ Finset.range (j + 1),
        (Nat.choose j k : ℂ) *
          (Complex.exp (Complex.I * (((2 * (k : ℤ) - j + m : ℤ) : ℂ)) * (θ : ℂ)) +
           Complex.exp (Complex.I * (((2 * (k : ℤ) - j - m : ℤ) : ℂ)) * (θ : ℂ))) := by
    ext θ
    have hc1 : (Real.cos θ : ℂ) =
        (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) * (2 : ℂ)⁻¹ := by
      have hneg : -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) := by ring
      rw [Complex.ofReal_cos, Complex.cos, mul_comm (θ : ℂ) Complex.I, hneg]
      ring
    have hcm : (Real.cos ((m : ℝ) * θ) : ℂ) =
        (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) +
          Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) * (2 : ℂ)⁻¹ := by
      rw [Complex.ofReal_cos, Complex.cos]
      have harg : (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I = Complex.I * (m : ℂ) * (θ : ℂ) := by
        push_cast; ring
      have harg2 : -(((m : ℝ) * θ : ℝ) : ℂ) * Complex.I = -Complex.I * (m : ℂ) * (θ : ℂ) := by
        push_cast; ring
      rw [harg, harg2]; ring
    have hcomm : Commute (Complex.exp (Complex.I * (θ : ℂ)))
        (Complex.exp (-Complex.I * (θ : ℂ))) := Commute.all _ _
    rw [Complex.ofReal_mul, Complex.ofReal_pow, hc1, mul_pow, inv_pow, hcomm.add_pow, hcm]
    have hsum : ∑ k ∈ Finset.range (j + 1),
        Complex.exp (Complex.I * (θ : ℂ)) ^ k * Complex.exp (-Complex.I * (θ : ℂ)) ^ (j - k) *
          (Nat.choose j k : ℂ) =
        ∑ k ∈ Finset.range (j + 1), (Nat.choose j k : ℂ) *
          Complex.exp (Complex.I * ((2 * (k : ℤ) - j : ℤ) : ℂ) * (θ : ℂ)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
        mul_comm _ (Nat.choose j k : ℂ)]
      congr 2
      have hcast : ((2 * (k : ℤ) - j : ℤ) : ℂ) = 2 * (k : ℂ) - (j : ℂ) := by push_cast; ring
      have hjk : ((j - k : ℕ) : ℂ) = (j : ℂ) - (k : ℂ) := by rw [Nat.cast_sub hkj]
      rw [hcast, hjk]
      ring
    rw [hsum, Finset.sum_mul, Finset.mul_sum]
    have hpow : ((2 : ℂ) ^ (j + 1))⁻¹ = ((2 : ℂ) ^ j)⁻¹ * (2 : ℂ)⁻¹ := by
      rw [pow_succ, mul_inv]
    rw [hpow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have he1 : Complex.exp (Complex.I * ((2 * (k : ℤ) - j : ℤ) : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * ((2 * (k : ℤ) - j + m : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (Complex.I * ((2 * (k : ℤ) - j : ℤ) : ℂ) * (θ : ℂ)) *
        Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * ((2 * (k : ℤ) - j - m : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc ((Nat.choose j k : ℂ) *
            Complex.exp (Complex.I * ((2 * (k : ℤ) - j : ℤ) : ℂ) * (θ : ℂ)) *
            ((2 : ℂ) ^ j)⁻¹) *
          ((Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) +
            Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) * (2 : ℂ)⁻¹)
        = (((2 : ℂ) ^ j)⁻¹ * (2 : ℂ)⁻¹) * ((Nat.choose j k : ℂ) *
            (Complex.exp (Complex.I * ((2 * (k : ℤ) - j : ℤ) : ℂ) * (θ : ℂ)) *
              Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) +
             Complex.exp (Complex.I * ((2 * (k : ℤ) - j : ℤ) : ℂ) * (θ : ℂ)) *
              Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)))) := by ring
      _ = (((2 : ℂ) ^ j)⁻¹ * (2 : ℂ)⁻¹) * ((Nat.choose j k : ℂ) *
            (Complex.exp (Complex.I * ((2 * (k : ℤ) - j + m : ℤ) : ℂ) * (θ : ℂ)) +
             Complex.exp (Complex.I * ((2 * (k : ℤ) - j - m : ℤ) : ℂ) * (θ : ℂ)))) := by
          rw [he1, he2]
  rw [hexpand, intervalIntegral.integral_const_mul, mul_eq_zero]
  right
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
    · obtain ⟨hn1, hn2⟩ := hne k hkj
      rw [integral_exp_int_mul_I_eq_zero hn1, integral_exp_int_mul_I_eq_zero hn2, add_zero,
        mul_zero]
    · exact ((continuous_const.mul Complex.continuous_ofReal).cexp).intervalIntegrable _ _
    · exact ((continuous_const.mul Complex.continuous_ofReal).cexp).intervalIntegrable _ _
  · intro k _
    exact (continuous_const.mul (((continuous_const.mul Complex.continuous_ofReal).cexp).add
      ((continuous_const.mul Complex.continuous_ofReal).cexp))).intervalIntegrable _ _

private lemma cosMoment_eq_zero_of_lt {m j : ℕ} (hjm : j < m) : cosMoment m j = 0 :=
  cosMoment_eq_zero_of_forall_ne fun k hkj ↦ ⟨by omega, by omega⟩

private lemma cosMoment_eq_zero_of_odd_sub {m j : ℕ} (hmj : m ≤ j) (hodd : Odd (j - m)) :
    cosMoment m j = 0 := by
  refine cosMoment_eq_zero_of_forall_ne fun k _ ↦ ?_
  obtain ⟨t, ht⟩ := hodd
  exact ⟨by omega, by omega⟩

private lemma cosMoment_zero_zero : cosMoment 0 0 = 1 := by
  simp [cosMoment]

private lemma nearAxisPolyQ_zero : nearAxisPolyQ 0 = 1 := by
  simp [nearAxisPolyQ]

private lemma nearAxisPolyQ_natDegree_le (j : ℕ) : (nearAxisPolyQ j).natDegree ≤ j := by
  rw [nearAxisPolyQ]
  refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦ ?_)
  have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hrj

private lemma nearAxis_kernel_bound (κ : ℝ) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖Complex.exp (Complex.I * (κ : ℂ) * ((Real.sqrt (1 - u) - 1 : ℝ) : ℂ)) /
          ((Real.sqrt (1 - u) : ℝ) : ℂ) -
        ∑ j ∈ Finset.range K, (nearAxisPolyQ j).eval (κ : ℂ) * (u : ℂ) ^ j‖ ≤
        C * |u| ^ K := by
  have htay : ∀ r : ℕ, ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      |nearAxisBaseFun r u - ∑ j ∈ Finset.range K,
          (iteratedDeriv j (nearAxisBaseFun r) 0 / (j ! : ℝ)) * u ^ j| ≤
        Cr * |u| ^ K := by
    intro r
    have hcontK : ContinuousOn (iteratedDeriv K (nearAxisBaseFun r))
        (Icc (-1 / 2 : ℝ) (1 / 2)) := by
      have hc0 : ContinuousOn (iteratedDerivWithin K (nearAxisBaseFun r) (Iio 1)) (Iio 1) :=
        (contDiffOn_nearAxisBaseFun r).continuousOn_iteratedDerivWithin le_top
          isOpen_Iio.uniqueDiffOn
      refine (hc0.mono fun u hu ↦ ?_).congr fun u hu ↦ ?_
      · simp only [Set.mem_Icc] at hu
        simp only [Set.mem_Iio]
        linarith [hu.2]
      · simp only [Set.mem_Icc] at hu
        have hu1 : u < 1 := by linarith [hu.2]
        exact (iteratedDerivWithin_eq_iteratedDeriv isOpen_Iio.uniqueDiffOn
          (((contDiffOn_nearAxisBaseFun r).of_le le_top).contDiffAt (isOpen_Iio.mem_nhds hu1))
          hu1).symm
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontK
    let M0 := max M 0
    refine ⟨M0 / (K ! : ℝ), by positivity, fun u hu ↦ ?_⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · cases K with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one,
          Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero, Real.norm_eq_abs] at hM ⊢
        exact (hM 0 hu).trans (le_max_left _ _)
      | succ k =>
        have hsum0 : ∑ j ∈ Finset.range (k + 1),
            (iteratedDeriv j (nearAxisBaseFun r) 0 / (j ! : ℝ)) * (0 : ℝ) ^ j =
            nearAxisBaseFun r 0 := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj0
            simp [zero_pow hj0]
          · intro h0
            simp at h0
        simp [hsum0]
    · cases K with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one,
          Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero, Real.norm_eq_abs] at hM ⊢
        exact (hM u hu).trans (le_max_left _ _)
      | succ k =>
        have hsub : uIcc 0 u ⊆ Icc (-1 / 2 : ℝ) (1 / 2) :=
          uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hu
        have hcd : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (nearAxisBaseFun r) (uIcc 0 u) := by
          refine ((contDiffOn_nearAxisBaseFun r).of_le le_top).mono fun x hx ↦ ?_
          have hx' := hsub hx
          simp only [Set.mem_Icc] at hx'
          simp only [Set.mem_Iio]
          linarith [hx'.2]
        obtain ⟨x', hx', hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hu0.symm hcd
        have hx'_Icc : x' ∈ Icc (-1 / 2 : ℝ) (1 / 2) := hsub (Set.uIoo_subset_uIcc_self hx')
        have htay_sum : taylorWithinEval (nearAxisBaseFun r) k (uIcc 0 u) 0 u =
            ∑ j ∈ Finset.range (k + 1),
              (iteratedDeriv j (nearAxisBaseFun r) 0 / (j ! : ℝ)) * u ^ j := by
          rw [taylor_within_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hid : iteratedDerivWithin j (nearAxisBaseFun r) (uIcc 0 u) 0 =
              iteratedDeriv j (nearAxisBaseFun r) 0 := by
            rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv]
            congr 1
            exact iteratedFDerivWithin_eq_iteratedFDeriv
              (uniqueDiffOn_uIcc hu0.symm)
              ((contDiffAt_nearAxisBaseFun r).of_le le_top)
              Set.left_mem_uIcc
          rw [hid, sub_zero, smul_eq_mul]
          ring
        rw [htay_sum] at hlag
        rw [hlag, sub_zero, abs_div, abs_mul, Nat.abs_cast, abs_pow, div_mul_eq_mul_div₀]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hMx' : |iteratedDeriv (k + 1) (nearAxisBaseFun r) x'| ≤ M0 :=
          (hM x' hx'_Icc).trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right hMx' (by positivity)
  choose Cr hCr_nn hCr using htay
  have hsq_le : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), |Real.sqrt (1 - u) - 1| ≤ |u| := by
    intro u hu
    have h1u : 0 ≤ 1 - u := by linarith [hu.2]
    have hden_pos : 0 < Real.sqrt (1 - u) + 1 := by linarith [Real.sqrt_nonneg (1 - u)]
    have hden : 1 ≤ Real.sqrt (1 - u) + 1 := by linarith [Real.sqrt_nonneg (1 - u)]
    have hsq : Real.sqrt (1 - u) - 1 = (-u) / (Real.sqrt (1 - u) + 1) := by
      have : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt h1u
      field_simp
      linarith
    rw [hsq, abs_div, abs_neg, abs_of_pos hden_pos]
    exact div_le_self (abs_nonneg u) hden
  have hinv_le : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), |(Real.sqrt (1 - u))⁻¹| ≤ Real.sqrt 2 := by
    intro u hu
    have h1u : 1 / 2 ≤ 1 - u := by linarith [hu.2]
    have hs : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (by linarith)
    rw [abs_of_pos (inv_pos.mpr hs), inv_le_comm₀ hs (Real.sqrt_pos.mpr two_pos),
      ← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_eq_one_div]
    linarith
  have hsum_nn : 0 ≤ Real.sqrt 2 * |κ| ^ K * Real.exp (|κ| / 2) +
      ∑ r ∈ Finset.range K, (|κ| ^ r / (r ! : ℝ)) * Cr r :=
    add_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ mul_nonneg (by positivity) (hCr_nn r))
  refine ⟨Real.sqrt 2 * |κ| ^ K * Real.exp (|κ| / 2) +
      ∑ r ∈ Finset.range K, (|κ| ^ r / (r ! : ℝ)) * Cr r, hsum_nn, fun u hu ↦ ?_⟩
  let w : ℂ := Complex.I * (κ : ℂ) * ((Real.sqrt (1 - u) - 1 : ℝ) : ℂ)
  have hw_norm : ‖w‖ ≤ |κ| * |u| := by
    simp only [w, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hsq_le u hu) (abs_nonneg κ)
  have hw_half : ‖w‖ ≤ |κ| / 2 := by
    refine hw_norm.trans ?_
    have hu_half : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
    calc |κ| * |u| ≤ |κ| * (1 / 2) := mul_le_mul_of_nonneg_left hu_half (abs_nonneg κ)
      _ = |κ| / 2 := by ring
  have h1 : ‖Complex.exp w / ((Real.sqrt (1 - u) : ℝ) : ℂ) -
      ∑ r ∈ Finset.range K, ((Complex.I * (κ : ℂ)) ^ r / (r ! : ℂ)) *
        (nearAxisBaseFun r u : ℂ)‖ ≤
      (Real.sqrt 2 * |κ| ^ K * Real.exp (|κ| / 2)) * |u| ^ K := by
    have heq : Complex.exp w / ((Real.sqrt (1 - u) : ℝ) : ℂ) -
        ∑ r ∈ Finset.range K, ((Complex.I * (κ : ℂ)) ^ r / (r ! : ℂ)) *
          (nearAxisBaseFun r u : ℂ) =
        ((Real.sqrt (1 - u) : ℝ) : ℂ)⁻¹ *
          (Complex.exp w - ∑ r ∈ Finset.range K, w ^ r / (r ! : ℂ)) := by
      rw [div_eq_inv_mul, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [w, nearAxisBaseFun, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
        mul_pow]
      ring
    rw [heq, norm_mul]
    have hexp_rem := Complex.norm_exp_sub_sum_le_norm_mul_exp w K
    have hpow_le : ‖w‖ ^ K * Real.exp ‖w‖ ≤ |κ| ^ K * Real.exp (|κ| / 2) * |u| ^ K := by
      have h1' : ‖w‖ ^ K ≤ (|κ| * |u|) ^ K := pow_le_pow_left₀ (norm_nonneg w) hw_norm K
      have h2' : Real.exp ‖w‖ ≤ Real.exp (|κ| / 2) := Real.exp_le_exp.mpr hw_half
      calc ‖w‖ ^ K * Real.exp ‖w‖ ≤ (|κ| * |u|) ^ K * Real.exp (|κ| / 2) :=
            mul_le_mul h1' h2' (Real.exp_pos _).le (by positivity)
        _ = |κ| ^ K * Real.exp (|κ| / 2) * |u| ^ K := by rw [mul_pow]; ring
    have hinv_c : ‖((Real.sqrt (1 - u) : ℝ) : ℂ)⁻¹‖ ≤ Real.sqrt 2 := by
      rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs]
      exact hinv_le u hu
    calc ‖((Real.sqrt (1 - u) : ℝ) : ℂ)⁻¹‖ *
          ‖Complex.exp w - ∑ r ∈ Finset.range K, w ^ r / (r ! : ℂ)‖
        ≤ Real.sqrt 2 * (‖w‖ ^ K * Real.exp ‖w‖) :=
          mul_le_mul hinv_c hexp_rem (norm_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt 2 * (|κ| ^ K * Real.exp (|κ| / 2) * |u| ^ K) :=
          mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _)
      _ = (Real.sqrt 2 * |κ| ^ K * Real.exp (|κ| / 2)) * |u| ^ K := by ring
  have hpoly_swap : ∑ j ∈ Finset.range K, (nearAxisPolyQ j).eval (κ : ℂ) * (u : ℂ) ^ j =
      ∑ r ∈ Finset.range K, ((Complex.I * (κ : ℂ)) ^ r / (r ! : ℂ)) *
        ∑ j ∈ Finset.range K, ((iteratedDeriv j (nearAxisBaseFun r) 0 / (j ! : ℝ) : ℝ) : ℂ) *
          (u : ℂ) ^ j := by
    have hterm : ∀ j ∈ Finset.range K,
        (nearAxisPolyQ j).eval (κ : ℂ) * (u : ℂ) ^ j =
          ∑ r ∈ Finset.range K, ((Complex.I * (κ : ℂ)) ^ r / (r ! : ℂ)) *
            (((iteratedDeriv j (nearAxisBaseFun r) 0 / (j ! : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ j) := by
      intro j hj
      have hjK : j < K := Finset.mem_range.mp hj
      rw [nearAxisPolyQ_eq, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Finset.sum_mul]
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hjK))]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_pow]; ring
      · intro r hr hr_not
        have hjr : j < r := by
          simp only [Finset.mem_range, not_lt] at hr_not
          exact Nat.lt_of_succ_le hr_not
        simp [iteratedDeriv_nearAxisBaseFun_zero_eq_zero hjr]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
  have h2 : ‖∑ r ∈ Finset.range K, ((Complex.I * (κ : ℂ)) ^ r / (r ! : ℂ)) *
      (nearAxisBaseFun r u : ℂ) -
      ∑ j ∈ Finset.range K, (nearAxisPolyQ j).eval (κ : ℂ) * (u : ℂ) ^ j‖ ≤
      (∑ r ∈ Finset.range K, (|κ| ^ r / (r ! : ℝ)) * Cr r) * |u| ^ K := by
    rw [hpoly_swap, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    have hdiff : ((Complex.I * (κ : ℂ)) ^ r / (r ! : ℂ)) * (nearAxisBaseFun r u : ℂ) -
        ((Complex.I * (κ : ℂ)) ^ r / (r ! : ℂ)) *
          ∑ j ∈ Finset.range K, ((iteratedDeriv j (nearAxisBaseFun r) 0 / (j ! : ℝ) : ℝ) : ℂ) *
            (u : ℂ) ^ j =
        ((Complex.I * (κ : ℂ)) ^ r / (r ! : ℂ)) *
          ((nearAxisBaseFun r u - ∑ j ∈ Finset.range K,
            (iteratedDeriv j (nearAxisBaseFun r) 0 / (j ! : ℝ)) * u ^ j : ℝ) : ℂ) := by
      push_cast; ring
    rw [hdiff, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCr r u hu) (by positivity)
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (Complex.exp w / ((Real.sqrt (1 - u) : ℝ) : ℂ))
    (∑ r ∈ Finset.range K, ((Complex.I * (κ : ℂ)) ^ r / (r ! : ℂ)) * (nearAxisBaseFun r u : ℂ))
    (∑ j ∈ Finset.range K, (nearAxisPolyQ j).eval (κ : ℂ) * (u : ℂ) ^ j)
  calc ‖Complex.exp w / ((Real.sqrt (1 - u) : ℝ) : ℂ) -
        ∑ j ∈ Finset.range K, (nearAxisPolyQ j).eval (κ : ℂ) * (u : ℂ) ^ j‖
      ≤ (Real.sqrt 2 * |κ| ^ K * Real.exp (|κ| / 2)) * |u| ^ K +
          (∑ r ∈ Finset.range K, (|κ| ^ r / (r ! : ℝ)) * Cr r) * |u| ^ K :=
        htri.trans (add_le_add h1 h2)
    _ = (Real.sqrt 2 * |κ| ^ K * Real.exp (|κ| / 2) +
          ∑ r ∈ Finset.range K, (|κ| ^ r / (r ! : ℝ)) * Cr r) * |u| ^ K := by ring

/-- Near-axis expansion polynomial $p_n(\kappa)$ of degree at most $m + 2n$ depending on mode
index $m \in \mathbb{N}$ and index $n \in \mathbb{N}$. -/
noncomputable def nearAxisPoly (m n : ℕ) : Polynomial ℂ :=
  Polynomial.C (cosMoment m (m + 2 * n) : ℂ) * nearAxisPolyQ (m + 2 * n)

/-- Explicit formula for `nearAxisPoly`. -/
theorem nearAxisPoly_def (m n : ℕ) :
    nearAxisPoly m n = Polynomial.C (cosMoment m (m + 2 * n) : ℂ) * nearAxisPolyQ (m + 2 * n) := by
  rfl

/-- Leading constant polynomial: $p_0(\kappa) = 1$ when $m = 0$. -/
@[simp, grind =]
theorem nearAxisPoly_zero_zero : nearAxisPoly 0 0 = 1 := by
  simp [nearAxisPoly_def, cosMoment_zero_zero, nearAxisPolyQ_zero]

/-- Degree bound $\deg p_n \le m + 2n$ for the near-axis coefficient polynomial. -/
theorem nearAxisPoly_natDegree_le (m n : ℕ) : (nearAxisPoly m n).natDegree ≤ m + 2 * n := by
  rw [nearAxisPoly_def]
  exact (Polynomial.natDegree_C_mul_le _ _).trans (nearAxisPolyQ_natDegree_le _)

/-- Uniform near-axis expansion remainder bound on $|\alpha| \le 1/2$ for `modalGreenDimless`. -/
theorem modalGreenDimless_nearAxis_bound (m N : ℕ) (κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖modalGreenDimless α κ m -
        ((4 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (κ : ℂ)) *
          ∑ n ∈ Finset.range (N + 1),
            (nearAxisPoly m n).eval (κ : ℂ) * (α : ℂ) ^ (m + 2 * n)‖ ≤
        C * |α| ^ (m + 2 * N + 2) := by
  obtain ⟨Ck, hCk_nn, hCk⟩ := nearAxis_kernel_bound κ (m + 2 * N + 2)
  refine ⟨(4 * Real.pi)⁻¹ * Ck, by positivity, fun α hα ↦ ?_⟩
  let K := m + 2 * N + 2
  have hsum_poly : ∑ n ∈ Finset.range (N + 1),
      (nearAxisPoly m n).eval (κ : ℂ) * (α : ℂ) ^ (m + 2 * n) =
      ∑ j ∈ Finset.range K,
        (cosMoment m j : ℂ) * (nearAxisPolyQ j).eval (κ : ℂ) * (α : ℂ) ^ j := by
    have himg : Finset.image (fun n ↦ m + 2 * n) (Finset.range (N + 1)) ⊆ Finset.range K := by
      intro j hj
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_range] at hn ⊢
      omega
    rw [← Finset.sum_subset himg]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp [nearAxisPoly_def, mul_assoc]
      · intro a _ b _ hab
        dsimp only at hab
        omega
    · intro j hj hnot
      rw [Finset.mem_range] at hj
      rcases lt_or_ge j m with hlt | hle
      · simp [cosMoment_eq_zero_of_lt hlt]
      · have hodd : Odd (j - m) := by
          rw [Nat.odd_iff]
          by_contra heven
          have he : (j - m) % 2 = 0 := by omega
          apply hnot
          refine Finset.mem_image.mpr ⟨(j - m) / 2, ?_, by omega⟩
          rw [Finset.mem_range]; omega
        simp [cosMoment_eq_zero_of_odd_sub hle hodd]
  have hint_poly : (4 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..Real.pi,
        (∑ j ∈ Finset.range K, (nearAxisPolyQ j).eval (κ : ℂ) *
          ((α * Real.cos θ : ℝ) : ℂ) ^ j) * (Real.cos ((m : ℝ) * θ) : ℂ) =
      ((4 * Real.pi : ℝ) : ℂ)⁻¹ * Real.pi *
        ∑ j ∈ Finset.range K,
          (cosMoment m j : ℂ) * (nearAxisPolyQ j).eval (κ : ℂ) * (α : ℂ) ^ j := by
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpull : (fun θ : ℝ ↦ (nearAxisPolyQ j).eval (κ : ℂ) *
          ((α * Real.cos θ : ℝ) : ℂ) ^ j * (Real.cos ((m : ℝ) * θ) : ℂ)) =
          fun θ : ℝ ↦ ((nearAxisPolyQ j).eval (κ : ℂ) * (α : ℂ) ^ j) *
            ((Real.cos θ ^ j * Real.cos ((m : ℝ) * θ) : ℝ) : ℂ) := by
        ext θ; push_cast; ring
      rw [hpull, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      have hpi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := by
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      have hpinz : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      simp only [cosMoment, Complex.ofReal_mul, Complex.ofReal_inv]
      field_simp
    · intro j _
      have hc : Continuous fun θ : ℝ ↦ (Real.cos θ) ^ j * Real.cos ((m : ℝ) * θ) :=
        (Real.continuous_cos.pow j).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      have hpull : (fun θ : ℝ ↦ (nearAxisPolyQ j).eval (κ : ℂ) *
          ((α * Real.cos θ : ℝ) : ℂ) ^ j * (Real.cos ((m : ℝ) * θ) : ℂ)) =
          fun θ : ℝ ↦ ((nearAxisPolyQ j).eval (κ : ℂ) * (α : ℂ) ^ j) *
            ((Real.cos θ ^ j * Real.cos ((m : ℝ) * θ) : ℝ) : ℂ) := by
        ext θ; push_cast; ring
      rw [hpull]
      exact (continuous_const.mul (Complex.continuous_ofReal.comp hc)).intervalIntegrable _ _
  have hdiff : modalGreenDimless α κ m -
      ((4 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (κ : ℂ)) *
        ∑ n ∈ Finset.range (N + 1),
          (nearAxisPoly m n).eval (κ : ℂ) * (α : ℂ) ^ (m + 2 * n) =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (κ : ℂ)) *
        ∫ θ in (0 : ℝ)..Real.pi,
          (Complex.exp (Complex.I * (κ : ℂ) *
              ((Real.sqrt (1 - α * Real.cos θ) - 1 : ℝ) : ℂ)) /
              ((Real.sqrt (1 - α * Real.cos θ) : ℝ) : ℂ) -
            ∑ j ∈ Finset.range K,
              (nearAxisPolyQ j).eval (κ : ℂ) * ((α * Real.cos θ : ℝ) : ℂ) ^ j) *
            (Real.cos ((m : ℝ) * θ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [modalGreenDimless_def, hsum_poly]
    have hconst : ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (κ : ℂ)) *
        (Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (κ : ℂ)) := by
      push_cast; field_simp
    have hsplit1 : ∫ θ in (0 : ℝ)..Real.pi,
        (Complex.exp (Complex.I * (κ : ℂ) * (Real.sqrt (1 - α * Real.cos θ) : ℂ)) /
          (Real.sqrt (1 - α * Real.cos θ) : ℂ)) * (Real.cos ((m : ℝ) * θ) : ℂ) =
        Complex.exp (Complex.I * (κ : ℂ)) * ∫ θ in (0 : ℝ)..Real.pi,
          (Complex.exp (Complex.I * (κ : ℂ) *
            ((Real.sqrt (1 - α * Real.cos θ) - 1 : ℝ) : ℂ)) /
            ((Real.sqrt (1 - α * Real.cos θ) : ℝ) : ℂ)) *
            (Real.cos ((m : ℝ) * θ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hexp : Complex.exp (Complex.I * (κ : ℂ) * (Real.sqrt (1 - α * Real.cos θ) : ℂ)) =
          Complex.exp (Complex.I * (κ : ℂ)) *
            Complex.exp (Complex.I * (κ : ℂ) *
              ((Real.sqrt (1 - α * Real.cos θ) - 1 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    have hcont_l : Continuous fun θ : ℝ ↦
        (Complex.exp (Complex.I * (κ : ℂ) *
          ((Real.sqrt (1 - α * Real.cos θ) - 1 : ℝ) : ℂ)) /
          ((Real.sqrt (1 - α * Real.cos θ) : ℝ) : ℂ)) *
          (Real.cos ((m : ℝ) * θ) : ℂ) := by
      have hpos : ∀ θ : ℝ, 0 < 1 - α * Real.cos θ := fun θ ↦ by
        have h1 : |α| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hα.1], hα.2⟩
        have h2 : |α * Real.cos θ| ≤ 1 / 2 := by
          rw [abs_mul]
          calc |α| * |Real.cos θ| ≤ (1 / 2) * 1 :=
                mul_le_mul h1 (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)
            _ = 1 / 2 := mul_one _
        linarith [(abs_le.mp h2).2]
      refine Continuous.mul (Continuous.div (Continuous.cexp ?_) ?_ fun θ ↦ ?_) ?_
      · exact Continuous.mul continuous_const (Complex.continuous_ofReal.comp
          ((Continuous.sqrt (continuous_const.sub
            (continuous_const.mul Real.continuous_cos))).sub continuous_const))
      · exact Complex.continuous_ofReal.comp
          (Continuous.sqrt (continuous_const.sub (continuous_const.mul Real.continuous_cos)))
      · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hpos θ)).ne'
      · exact Complex.continuous_ofReal.comp
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hcont_r : Continuous fun θ : ℝ ↦
        (∑ j ∈ Finset.range K, (nearAxisPolyQ j).eval (κ : ℂ) *
          ((α * Real.cos θ : ℝ) : ℂ) ^ j) * (Real.cos ((m : ℝ) * θ) : ℂ) := by
      refine Continuous.mul (continuous_finsetSum _ fun j _ ↦ ?_) ?_
      · exact continuous_const.mul ((Complex.continuous_ofReal.comp
          (continuous_const.mul Real.continuous_cos)).pow j)
      · exact Complex.continuous_ofReal.comp
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hsub_mul : ∀ θ : ℝ,
        (Complex.exp (Complex.I * (κ : ℂ) * ((Real.sqrt (1 - α * Real.cos θ) - 1 : ℝ) : ℂ)) /
            ((Real.sqrt (1 - α * Real.cos θ) : ℝ) : ℂ) -
          ∑ j ∈ Finset.range K, (nearAxisPolyQ j).eval (κ : ℂ) *
            ((α * Real.cos θ : ℝ) : ℂ) ^ j) *
          (Real.cos ((m : ℝ) * θ) : ℂ) =
        (Complex.exp (Complex.I * (κ : ℂ) * ((Real.sqrt (1 - α * Real.cos θ) - 1 : ℝ) : ℂ)) /
            ((Real.sqrt (1 - α * Real.cos θ) : ℝ) : ℂ)) *
          (Real.cos ((m : ℝ) * θ) : ℂ) -
        (∑ j ∈ Finset.range K, (nearAxisPolyQ j).eval (κ : ℂ) *
            ((α * Real.cos θ : ℝ) : ℂ) ^ j) *
          (Real.cos ((m : ℝ) * θ) : ℂ) := fun θ ↦ sub_mul _ _ _
    simp_rw [hsub_mul]
    rw [intervalIntegral.integral_sub (hcont_l.intervalIntegrable _ _)
      (hcont_r.intervalIntegrable _ _)]
    have hp2 : (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹) * Complex.exp (Complex.I * (κ : ℂ)) *
        ∫ θ in (0 : ℝ)..Real.pi,
          (∑ j ∈ Finset.range K, (nearAxisPolyQ j).eval (κ : ℂ) *
            ((α * Real.cos θ : ℝ) : ℂ) ^ j) * (Real.cos ((m : ℝ) * θ) : ℂ) =
        ((4 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (κ : ℂ)) *
          ∑ j ∈ Finset.range K,
            (cosMoment m j : ℂ) * (nearAxisPolyQ j).eval (κ : ℂ) * (α : ℂ) ^ j := by
      have hfactor : ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ =
          ((Real.pi : ℂ)⁻¹) * ((4 * Real.pi : ℝ) : ℂ)⁻¹ := by
        push_cast; field_simp
      have hint_eq : ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..Real.pi,
            (∑ j ∈ Finset.range K, (nearAxisPolyQ j).eval (κ : ℂ) *
              ((α * Real.cos θ : ℝ) : ℂ) ^ j) * (Real.cos ((m : ℝ) * θ) : ℂ) =
          ((4 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∑ j ∈ Finset.range K,
              (cosMoment m j : ℂ) * (nearAxisPolyQ j).eval (κ : ℂ) * (α : ℂ) ^ j := by
        rw [hfactor, mul_assoc]
        have hint_p := hint_poly
        have hc4 : ((4 * Real.pi : ℝ) : ℂ) = 4 * (Real.pi : ℂ) := by push_cast; rfl
        rw [hc4]
        calc (Real.pi : ℂ)⁻¹ * ((4 * (Real.pi : ℂ))⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, _)
            = (Real.pi : ℂ)⁻¹ * (((4 * Real.pi : ℝ) : ℂ)⁻¹ * (Real.pi : ℂ) *
                ∑ j ∈ Finset.range K,
                  (cosMoment m j : ℂ) * (nearAxisPolyQ j).eval (κ : ℂ) * (α : ℂ) ^ j) := by
              congr 1
              simpa [hc4] using hint_p
          _ = (4 * (Real.pi : ℂ))⁻¹ * ∑ j ∈ Finset.range K,
                (cosMoment m j : ℂ) * (nearAxisPolyQ j).eval (κ : ℂ) * (α : ℂ) ^ j := by
              rw [hc4]; field_simp
      calc ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (κ : ℂ)) *
            ∫ θ in (0 : ℝ)..Real.pi,
              (∑ j ∈ Finset.range K, (nearAxisPolyQ j).eval (κ : ℂ) *
                ((α * Real.cos θ : ℝ) : ℂ) ^ j) * (Real.cos ((m : ℝ) * θ) : ℂ)
          = Complex.exp (Complex.I * (κ : ℂ)) * (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
              ∫ θ in (0 : ℝ)..Real.pi,
                (∑ j ∈ Finset.range K, (nearAxisPolyQ j).eval (κ : ℂ) *
                  ((α * Real.cos θ : ℝ) : ℂ) ^ j) * (Real.cos ((m : ℝ) * θ) : ℂ)) := by ring
        _ = Complex.exp (Complex.I * (κ : ℂ)) * (((4 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∑ j ∈ Finset.range K,
                (cosMoment m j : ℂ) * (nearAxisPolyQ j).eval (κ : ℂ) * (α : ℂ) ^ j) := by
            rw [hint_eq]
        _ = ((4 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (κ : ℂ)) *
              ∑ j ∈ Finset.range K,
                (cosMoment m j : ℂ) * (nearAxisPolyQ j).eval (κ : ℂ) * (α : ℂ) ^ j := by ring
    rw [hsplit1, ← hp2]
    ring
  rw [hdiff, norm_mul, norm_mul]
  have hpre : ‖((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹‖ * ‖Complex.exp (Complex.I * (κ : ℂ))‖ =
      (4 * Real.pi ^ 2)⁻¹ := by
    have hexp_norm : ‖Complex.exp (Complex.I * (κ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, hexp_norm, mul_one,
      abs_of_pos (by positivity)]
  rw [hpre]
  have hint_bound : ‖∫ θ in (0 : ℝ)..Real.pi,
      (Complex.exp (Complex.I * (κ : ℂ) *
          ((Real.sqrt (1 - α * Real.cos θ) - 1 : ℝ) : ℂ)) /
          ((Real.sqrt (1 - α * Real.cos θ) : ℝ) : ℂ) -
        ∑ j ∈ Finset.range K,
          (nearAxisPolyQ j).eval (κ : ℂ) * ((α * Real.cos θ : ℝ) : ℂ) ^ j) *
        (Real.cos ((m : ℝ) * θ) : ℂ)‖ ≤
      (Ck * |α| ^ K) * Real.pi := by
    have hpt : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
        ‖(Complex.exp (Complex.I * (κ : ℂ) *
              ((Real.sqrt (1 - α * Real.cos θ) - 1 : ℝ) : ℂ)) /
              ((Real.sqrt (1 - α * Real.cos θ) : ℝ) : ℂ) -
            ∑ j ∈ Finset.range K,
              (nearAxisPolyQ j).eval (κ : ℂ) * ((α * Real.cos θ : ℝ) : ℂ) ^ j) *
            (Real.cos ((m : ℝ) * θ) : ℂ)‖ ≤ Ck * |α| ^ K := by
      intro θ _
      have hu_mem : α * Real.cos θ ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
        have ha : |α| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hα.1], hα.2⟩
        have hmul : |α * Real.cos θ| ≤ 1 / 2 := by
          rw [abs_mul]
          calc |α| * |Real.cos θ| ≤ (1 / 2) * 1 :=
                mul_le_mul ha (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)
            _ = 1 / 2 := mul_one _
        exact ⟨by linarith [(abs_le.mp hmul).1], (abs_le.mp hmul).2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖Complex.exp (Complex.I * (κ : ℂ) *
              ((Real.sqrt (1 - α * Real.cos θ) - 1 : ℝ) : ℂ)) /
              ((Real.sqrt (1 - α * Real.cos θ) : ℝ) : ℂ) -
            ∑ j ∈ Finset.range K,
              (nearAxisPolyQ j).eval (κ : ℂ) * ((α * Real.cos θ : ℝ) : ℂ) ^ j‖ *
            |Real.cos ((m : ℝ) * θ)|
          ≤ (Ck * |α * Real.cos θ| ^ K) * 1 :=
            mul_le_mul (hCk (α * Real.cos θ) hu_mem) (Real.abs_cos_le_one _)
              (abs_nonneg _) (by positivity)
        _ ≤ Ck * |α| ^ K := by
            rw [mul_one, abs_mul, mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ hCk_nn
            exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg α) K)
              (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := Real.pi) (C := Ck * |α| ^ K) fun θ hθ ↦ by
        rw [uIoc_of_le Real.pi_pos.le] at hθ
        exact hpt θ ⟨hθ.1.le, hθ.2⟩
    simpa [abs_of_pos Real.pi_pos] using hnorm_le
  calc (4 * Real.pi ^ 2)⁻¹ * ‖∫ θ in (0 : ℝ)..Real.pi, _‖
      ≤ (4 * Real.pi ^ 2)⁻¹ * ((Ck * |α| ^ K) * Real.pi) :=
        mul_le_mul_of_nonneg_left hint_bound (by positivity)
    _ = ((4 * Real.pi)⁻¹ * Ck) * |α| ^ K := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp

/-- Near-axis asymptotic expansion `=O[𝓝 0]` in $\alpha$ for `modalGreenDimless`. -/
theorem modalGreenDimless_nearAxisExpansion (m N : ℕ) (κ : ℝ) :
    (fun α : ℝ ↦ modalGreenDimless α κ m -
      ((4 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (κ : ℂ)) *
        ∑ n ∈ Finset.range (N + 1),
          (nearAxisPoly m n).eval (κ : ℂ) * (α : ℂ) ^ (m + 2 * n)) =O[𝓝 (0 : ℝ)]
      fun α ↦ α ^ (m + 2 * N + 2) := by
  obtain ⟨C, _, hC⟩ := modalGreenDimless_nearAxis_bound m N κ
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with α hα
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hα
  have hmem : α ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    have hle : |α| ≤ 1 / 2 := hα.le
    exact ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩
  simpa [Real.norm_eq_abs, abs_pow] using hC α hmem

/-- Near-axis expansion remainder bound for the dimensional modal Green's function $G_{k,m}$
across configurations with fixed reference distance $R_0 > 0$ and $\alpha \le 1/2$. -/
theorem modalGreen_nearAxis_bound (k : ℝ) (m : ℤ) (N : ℕ) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r z r' z' : ℝ, 0 ≤ r → 0 ≤ r' → (r, z) ≠ (r', z') →
      refRadius r z r' z' = R₀ → singularityParam r z r' z' ≤ 1 / 2 →
      ‖modalGreen k m r z r' z' -
        ((4 * Real.pi * R₀ : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * ((k * R₀ : ℝ) : ℂ)) *
          ∑ n ∈ Finset.range (N + 1),
            (nearAxisPoly m.natAbs n).eval ((k * R₀ : ℝ) : ℂ) *
              (singularityParam r z r' z' : ℂ) ^ (m.natAbs + 2 * n)‖ ≤
        C * singularityParam r z r' z' ^ (m.natAbs + 2 * N + 2) := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := modalGreenDimless_nearAxis_bound m.natAbs N (k * R₀)
  refine ⟨C₀ / R₀, by positivity, fun r z r' z' hr hr' hsep hR hα_le ↦ ?_⟩
  have hα0 : 0 ≤ singularityParam r z r' z' := singularityParam_nonneg hr hr' z z'
  have hα_mem : singularityParam r z r' z' ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by linarith, hα_le⟩
  have hκ : dimlessKappa k r z r' z' = k * R₀ := by rw [dimlessKappa_def, hR]
  rw [modalGreen_eq_refRadius_mul_dimless k m hr hr' hsep, hR, hκ]
  have hfac : ((R₀ : ℝ) : ℂ)⁻¹ * modalGreenDimless (singularityParam r z r' z') (k * R₀) m.natAbs -
      ((4 * Real.pi * R₀ : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * ((k * R₀ : ℝ) : ℂ)) *
        ∑ n ∈ Finset.range (N + 1),
          (nearAxisPoly m.natAbs n).eval ((k * R₀ : ℝ) : ℂ) *
            (singularityParam r z r' z' : ℂ) ^ (m.natAbs + 2 * n) =
      ((R₀ : ℝ) : ℂ)⁻¹ *
        (modalGreenDimless (singularityParam r z r' z') (k * R₀) m.natAbs -
          ((4 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * ((k * R₀ : ℝ) : ℂ)) *
            ∑ n ∈ Finset.range (N + 1),
              (nearAxisPoly m.natAbs n).eval ((k * R₀ : ℝ) : ℂ) *
                (singularityParam r z r' z' : ℂ) ^ (m.natAbs + 2 * n)) := by
    have hpi : ((4 * Real.pi * R₀ : ℝ) : ℂ)⁻¹ = ((R₀ : ℝ) : ℂ)⁻¹ * ((4 * Real.pi : ℝ) : ℂ)⁻¹ := by
      push_cast; field_simp
    rw [hpi]
    ring
  rw [hfac, norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR₀)]
  have hb := hC₀ (singularityParam r z r' z') hα_mem
  rw [abs_of_nonneg hα0] at hb
  calc R₀⁻¹ * ‖modalGreenDimless (singularityParam r z r' z') (k * R₀) m.natAbs - _‖
      ≤ R₀⁻¹ * (C₀ * singularityParam r z r' z' ^ (m.natAbs + 2 * N + 2)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (C₀ / R₀) * singularityParam r z r' z' ^ (m.natAbs + 2 * N + 2) := by ring

end Papers.arxiv_2605_09952
