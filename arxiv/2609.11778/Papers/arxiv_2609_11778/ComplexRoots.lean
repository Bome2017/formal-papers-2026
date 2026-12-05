module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Krantz, Pritpal Matharu, and
Anna-Karin Tornberg, "Tolerance-driven close evaluation of the Stokes double layer potential on
axisymmetric surfaces", arXiv:2609.11778 (v1), https://arxiv.org/abs/2609.11778v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2609_11778.AxisymmetricSurface
public import Papers.arxiv_2609_11778.LinePotentials
public import Papers.arxiv_2609_11778.SurfaceGeometries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Complex Roots of the Surface Squared-Distance Function

Complexified coordinate-curve parametrizations and analytical root formulas for the squared-distance
function $R_{\boldsymbol{\gamma}}^2(\vartheta, \varphi, \boldsymbol{x})$ of an axisymmetric surface
$\Gamma$, following Appendix B and Section 3.4 of Krantz, Matharu, and Tornberg
(`arXiv:2609.11778v1`) under standard Lean axioms.

## Main declarations

* `azimuthalCurveComplex`, `azimuthalSqDistComplex`, `polarCurveComplex`, `polarSqDistComplex`,
  `polarSqDistComplex_pi_sub_conj`: complexified coordinate curves and equatorial root reflection.
* `azimuthalLambda`, `cylRadius_mul_sin_lt_azimuthalLambda`, `azimuthalRootPos`, `azimuthalRootNeg`,
  `azimuthalSqDistComplex_eq_zero_iff`, `curveGeomFactor_azimuthalRootPos_ne_zero`: general
  axisymmetric azimuthal roots and simple-root nonvanishing.
* `spherePolarLambda`, `one_lt_spherePolarLambda`, `spherePolarRootPos`, `spherePolarRootNeg`,
  `polarSqDistComplex_sphere_eq_zero_iff`, `curveGeomFactor_spherePolarRootPos_ne_zero`:
  closed-form polar roots on a sphere and simple-root nonvanishing.
* `spheroidDelta`, `spheroidTau`, `spheroidDSq`, `spheroidBetaQuartic`, `spheroidBetaQuarticPoly`,
  `spheroidThetaFromBeta`, `mul_polarSqDistComplex_spheroid_eq_quartic`,
  `polarSqDistComplex_spheroid_spheroidThetaFromBeta`, `exists_spheroidPolarRoot_pos_im_min`:
  exact quartic characterization and minimal-imaginary-part polar root existence on a spheroid.

## Source correspondence

* `\label{a:roots}`,
  `\label{eq:theta0_spheroid}` (`manuscript.tex:1716-1780`), and `manuscript.tex:867-869`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
open Set
open scoped Matrix Polynomial

namespace Papers.arxiv_2609_11778

private lemma vec3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption
private lemma acosh_real_pos {μ : ℝ} (hμ : 1 < μ) : 0 < Real.log (μ + Real.sqrt (μ ^ 2 - 1)) :=
  Real.log_pos (by linarith [Real.sqrt_pos.mpr (show 0 < μ ^ 2 - 1 by nlinarith)])
private lemma exp_acosh_real {μ : ℝ} (hμ : 1 < μ) :
    Real.exp (Real.log (μ + Real.sqrt (μ ^ 2 - 1))) = μ + Real.sqrt (μ ^ 2 - 1) :=
  Real.exp_log (by linarith [Real.sqrt_nonneg (μ ^ 2 - 1)])
private lemma exp_neg_acosh_real {μ : ℝ} (hμ : 1 < μ) :
    Real.exp (-Real.log (μ + Real.sqrt (μ ^ 2 - 1))) = μ - Real.sqrt (μ ^ 2 - 1) := by
  rw [Real.exp_neg, exp_acosh_real hμ]
  exact inv_eq_of_mul_eq_one_right (by nlinarith [Real.sq_sqrt (show 0 ≤ μ ^ 2 - 1 by nlinarith)])
private lemma complex_cos_I_mul_ofReal (η : ℝ) :
    Complex.cos (Complex.I * (η : ℂ)) = ((Real.exp η + Real.exp (-η)) / 2 : ℝ) := by
  rw [Complex.cos]
  have h1 : Complex.I * (η : ℂ) * Complex.I = -(η : ℂ) := by
    linear_combination (η : ℂ) * Complex.I_sq
  have h2 : -(Complex.I * (η : ℂ)) * Complex.I = (η : ℂ) := by linear_combination -h1
  rw [h1, h2, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp]; push_cast; ring
private lemma complex_sin_I_mul_ofReal_ne_zero {η : ℝ} (hη : 0 < η) :
    Complex.sin (Complex.I * (η : ℂ)) ≠ 0 := by
  rw [Complex.sin_ne_zero_iff]; intro k hk
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul] at hk
  have him := congr_arg Complex.im hk
  simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
    Complex.ofReal_re, one_mul, zero_add] at him; linarith
private lemma complex_cos_I_mul_acosh {μ : ℝ} (hμ : 1 < μ) :
    Complex.cos (Complex.I * (Real.log (μ + Real.sqrt (μ ^ 2 - 1)) : ℂ)) = (μ : ℂ) := by
  rw [complex_cos_I_mul_ofReal, exp_acosh_real hμ, exp_neg_acosh_real hμ]; push_cast; ring
private lemma complex_cos_sub_eq_iff {α μ : ℝ} (hμ : 1 < μ) (w : ℂ) :
    Complex.cos (w - (α : ℂ)) = (μ : ℂ) ↔
      ∃ k : ℤ, w = (α : ℂ) + Complex.I * (Real.log (μ + Real.sqrt (μ ^ 2 - 1)) : ℂ) +
          2 * (Real.pi : ℂ) * (k : ℂ) ∨
        w = (α : ℂ) - Complex.I * (Real.log (μ + Real.sqrt (μ ^ 2 - 1)) : ℂ) +
          2 * (Real.pi : ℂ) * (k : ℂ) := by
  rw [← complex_cos_I_mul_acosh hμ, eq_comm, Complex.cos_eq_cos_iff]
  refine exists_congr fun k ↦ or_congr ?_ ?_ <;> (constructor <;> intro h <;> linear_combination h)
private lemma simple_of_cos_eq {y : ℂ → Fin 3 → ℂ} {x : EuclideanSpace ℝ (Fin 3)} {C A : ℂ}
    {α : ℝ} (hC : C ≠ 0) {w : ℂ} (hre : w.re = α) (him : 0 < w.im)
    (hy : ∀ i : Fin 3, DifferentiableAt ℂ (fun t ↦ y t i) w)
    (heq_fn : ∀ z : ℂ, curveSqDistComplex y x z = A - C * Complex.cos (z - (α : ℂ))) :
    ∑ i : Fin 3, (y w i - (x i : ℂ)) * deriv (fun t ↦ y t i) w ≠ 0 := by
  have hd1 := hasDerivAt_curveSqDistComplex (x := x) hy
  have hcos : HasDerivAt (fun z : ℂ ↦ Complex.cos (z - (α : ℂ)))
      (-Complex.sin (w - (α : ℂ))) w := by
    have h := (Complex.hasDerivAt_cos (w - (α : ℂ))).comp w ((hasDerivAt_id w).sub_const (α : ℂ))
    rw [mul_one] at h; exact h
  have hd2 : HasDerivAt (curveSqDistComplex y x) (C * Complex.sin (w - (α : ℂ))) w := by
    rw [funext heq_fn]; exact ((hasDerivAt_const w A).sub (hcos.const_mul C)).congr_deriv (by ring)
  have hu := hd1.unique hd2; intro h0; rw [h0, mul_zero] at hu
  have hw_sub : w - (α : ℂ) = Complex.I * (w.im : ℂ) := Complex.ext (by simp [hre]) (by simp)
  exact mul_ne_zero hC (by rw [hw_sub]; exact complex_sin_I_mul_ofReal_ne_zero him) hu.symm

/-! ### Section 1: Complexified Coordinate Curves and Equatorial Reflection -/

/-- Complexified azimuthal curve $\varphi \mapsto \boldsymbol{\gamma}(\vartheta, \varphi)$ at fixed
real polar angle $\vartheta$. -/
def azimuthalCurveComplex (a c : ℝ → ℝ) (ϑ : ℝ) (φ : ℂ) : Fin 3 → ℂ :=
  ![(radialProfile a ϑ : ℂ) * Complex.cos φ, (radialProfile a ϑ : ℂ) * Complex.sin φ,
    (axialProfile c ϑ : ℂ)]
theorem azimuthalCurveComplex_def (a c : ℝ → ℝ) (ϑ : ℝ) (φ : ℂ) :
    azimuthalCurveComplex a c ϑ φ = ![(radialProfile a ϑ : ℂ) * Complex.cos φ,
      (radialProfile a ϑ : ℂ) * Complex.sin φ, (axialProfile c ϑ : ℂ)] := rfl
@[simp, grind =] theorem azimuthalCurveComplex_apply_zero (a c : ℝ → ℝ) (ϑ : ℝ) (φ : ℂ) :
    azimuthalCurveComplex a c ϑ φ 0 = (radialProfile a ϑ : ℂ) * Complex.cos φ := rfl
@[simp, grind =] theorem azimuthalCurveComplex_apply_one (a c : ℝ → ℝ) (ϑ : ℝ) (φ : ℂ) :
    azimuthalCurveComplex a c ϑ φ 1 = (radialProfile a ϑ : ℂ) * Complex.sin φ := rfl
@[simp, grind =] theorem azimuthalCurveComplex_apply_two (a c : ℝ → ℝ) (ϑ : ℝ) (φ : ℂ) :
    azimuthalCurveComplex a c ϑ φ 2 = (axialProfile c ϑ : ℂ) := rfl
private lemma azimuthalCurveComplex_ofReal (a c : ℝ → ℝ) (ϑ φ : ℝ) (i : Fin 3) :
    azimuthalCurveComplex a c ϑ (φ : ℂ) i = (axisymmetricParam a c ϑ φ i : ℂ) := by
  fin_cases i <;> simp
/-- Conjugate symmetry of `azimuthalCurveComplex`. -/
theorem azimuthalCurveComplex_conj (a c : ℝ → ℝ) (ϑ : ℝ) (φ : ℂ) (i : Fin 3) :
    azimuthalCurveComplex a c ϑ (starRingEnd ℂ φ) i =
      starRingEnd ℂ (azimuthalCurveComplex a c ϑ φ i) := by
  fin_cases i <;> simp [← Complex.sin_conj, ← Complex.cos_conj]
/-- Differentiability of `azimuthalCurveComplex` in $\varphi \in \mathbb{C}$. -/
theorem differentiableAt_azimuthalCurveComplex (a c : ℝ → ℝ) (ϑ : ℝ) (φ : ℂ) (i : Fin 3) :
    DifferentiableAt ℂ (fun t ↦ azimuthalCurveComplex a c ϑ t i) φ := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    azimuthalCurveComplex_apply_zero, azimuthalCurveComplex_apply_one,
    azimuthalCurveComplex_apply_two]
  · exact Complex.differentiableAt_cos.const_mul _
  · exact Complex.differentiableAt_sin.const_mul _
  · exact differentiableAt_const _
/-- Complexified azimuthal squared-distance $R_{\boldsymbol{\gamma}}^2(\vartheta, \varphi, x)$. -/
def azimuthalSqDistComplex (a c : ℝ → ℝ) (ϑ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (φ : ℂ) : ℂ :=
  curveSqDistComplex (azimuthalCurveComplex a c ϑ) x φ
theorem azimuthalSqDistComplex_def (a c : ℝ → ℝ) (ϑ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (φ : ℂ) :
    azimuthalSqDistComplex a c ϑ x φ = curveSqDistComplex (azimuthalCurveComplex a c ϑ) x φ := rfl
/-- On real $\varphi \in \mathbb{R}$, `azimuthalSqDistComplex` agrees with `surfaceSqDist`. -/
theorem azimuthalSqDistComplex_ofReal (a c : ℝ → ℝ) (ϑ φ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    azimuthalSqDistComplex a c ϑ x (φ : ℂ) = (surfaceSqDist a c ϑ φ x : ℂ) := by
  rw [azimuthalSqDistComplex_def, curveSqDistComplex_ofReal (azimuthalCurveComplex_ofReal a c ϑ),
    curveSqDist_def, surfaceSqDist_def]
/-- Conjugate symmetry of `azimuthalSqDistComplex`. -/
theorem azimuthalSqDistComplex_conj (a c : ℝ → ℝ) (ϑ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (φ : ℂ) :
    azimuthalSqDistComplex a c ϑ x (starRingEnd ℂ φ) =
      starRingEnd ℂ (azimuthalSqDistComplex a c ϑ x φ) :=
  curveSqDistComplex_conj (azimuthalCurveComplex_conj a c ϑ) x φ
/-- Complexified polar curve $\vartheta \mapsto \boldsymbol{\gamma}(\vartheta, \varphi)$ at fixed
real azimuth $\varphi$. -/
def polarCurveComplex (aC cC : ℂ → ℂ) (φ : ℝ) (ϑ : ℂ) : Fin 3 → ℂ :=
  ![aC ϑ * Complex.sin ϑ * (Real.cos φ : ℂ), aC ϑ * Complex.sin ϑ * (Real.sin φ : ℂ),
    cC ϑ * Complex.cos ϑ]
theorem polarCurveComplex_def (aC cC : ℂ → ℂ) (φ : ℝ) (ϑ : ℂ) :
    polarCurveComplex aC cC φ ϑ = ![aC ϑ * Complex.sin ϑ * (Real.cos φ : ℂ),
      aC ϑ * Complex.sin ϑ * (Real.sin φ : ℂ), cC ϑ * Complex.cos ϑ] := rfl
@[simp, grind =] theorem polarCurveComplex_apply_zero (aC cC : ℂ → ℂ) (φ : ℝ) (ϑ : ℂ) :
    polarCurveComplex aC cC φ ϑ 0 = aC ϑ * Complex.sin ϑ * (Real.cos φ : ℂ) := rfl
@[simp, grind =] theorem polarCurveComplex_apply_one (aC cC : ℂ → ℂ) (φ : ℝ) (ϑ : ℂ) :
    polarCurveComplex aC cC φ ϑ 1 = aC ϑ * Complex.sin ϑ * (Real.sin φ : ℂ) := rfl
@[simp, grind =] theorem polarCurveComplex_apply_two (aC cC : ℂ → ℂ) (φ : ℝ) (ϑ : ℂ) :
    polarCurveComplex aC cC φ ϑ 2 = cC ϑ * Complex.cos ϑ := rfl
private lemma polarCurveComplex_ofReal {aC cC : ℂ → ℂ} {a c : ℝ → ℝ}
    (ha : ∀ ϑ : ℝ, aC (ϑ : ℂ) = (a ϑ : ℂ)) (hc : ∀ ϑ : ℝ, cC (ϑ : ℂ) = (c ϑ : ℂ))
    (φ ϑ : ℝ) (i : Fin 3) :
    polarCurveComplex aC cC φ (ϑ : ℂ) i = (axisymmetricParam a c ϑ φ i : ℂ) := by
  fin_cases i <;> simp [ha, hc]
/-- Conjugate symmetry of `polarCurveComplex` when `aC, cC` commute with conjugation. -/
theorem polarCurveComplex_conj {aC cC : ℂ → ℂ}
    (ha : ∀ ϑ : ℂ, aC (starRingEnd ℂ ϑ) = starRingEnd ℂ (aC ϑ))
    (hc : ∀ ϑ : ℂ, cC (starRingEnd ℂ ϑ) = starRingEnd ℂ (cC ϑ)) (φ : ℝ) (ϑ : ℂ) (i : Fin 3) :
    polarCurveComplex aC cC φ (starRingEnd ℂ ϑ) i =
      starRingEnd ℂ (polarCurveComplex aC cC φ ϑ i) := by
  fin_cases i <;> simp [ha, hc, ← Complex.sin_conj, ← Complex.cos_conj]
/-- Complexified polar squared-distance $R_{\boldsymbol{\gamma}}^2(\vartheta, \varphi, x)$. -/
def polarSqDistComplex (aC cC : ℂ → ℂ) (φ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ϑ : ℂ) : ℂ :=
  curveSqDistComplex (polarCurveComplex aC cC φ) x ϑ
theorem polarSqDistComplex_def (aC cC : ℂ → ℂ) (φ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ϑ : ℂ) :
    polarSqDistComplex aC cC φ x ϑ = curveSqDistComplex (polarCurveComplex aC cC φ) x ϑ := rfl
/-- On real $\vartheta \in \mathbb{R}$, `polarSqDistComplex` agrees with `surfaceSqDist`. -/
theorem polarSqDistComplex_ofReal {aC cC : ℂ → ℂ} {a c : ℝ → ℝ}
    (ha : ∀ ϑ : ℝ, aC (ϑ : ℂ) = (a ϑ : ℂ)) (hc : ∀ ϑ : ℝ, cC (ϑ : ℂ) = (c ϑ : ℂ))
    (φ ϑ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    polarSqDistComplex aC cC φ x (ϑ : ℂ) = (surfaceSqDist a c ϑ φ x : ℂ) := by
  rw [polarSqDistComplex_def, curveSqDistComplex_ofReal (polarCurveComplex_ofReal ha hc φ),
    curveSqDist_def, surfaceSqDist_def]
/-- Conjugate symmetry of `polarSqDistComplex` when `aC, cC` commute with conjugation. -/
theorem polarSqDistComplex_conj {aC cC : ℂ → ℂ}
    (ha : ∀ ϑ : ℂ, aC (starRingEnd ℂ ϑ) = starRingEnd ℂ (aC ϑ))
    (hc : ∀ ϑ : ℂ, cC (starRingEnd ℂ ϑ) = starRingEnd ℂ (cC ϑ))
    (φ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ϑ : ℂ) :
    polarSqDistComplex aC cC φ x (starRingEnd ℂ ϑ) =
      starRingEnd ℂ (polarSqDistComplex aC cC φ x ϑ) :=
  curveSqDistComplex_conj (polarCurveComplex_conj ha hc φ) x ϑ
section EquatorialRefl
variable {aC cC : ℂ → ℂ} (ha_sym : ∀ ϑ : ℂ, aC ((Real.pi : ℂ) - ϑ) = aC ϑ)
  (hc_sym : ∀ ϑ : ℂ, cC ((Real.pi : ℂ) - ϑ) = cC ϑ)
  (ha_conj : ∀ ϑ : ℂ, aC (starRingEnd ℂ ϑ) = starRingEnd ℂ (aC ϑ))
  (hc_conj : ∀ ϑ : ℂ, cC (starRingEnd ℂ ϑ) = starRingEnd ℂ (cC ϑ))
  (φ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ϑ₀ : ℂ)
include ha_sym hc_sym ha_conj hc_conj
/-- Equatorial reflection symmetry on complex polar squared-distance. -/
theorem polarSqDistComplex_pi_sub_conj :
    polarSqDistComplex aC cC φ !₂[x 0, x 1, -x 2] ((Real.pi : ℂ) - starRingEnd ℂ ϑ₀) =
      starRingEnd ℂ (polarSqDistComplex aC cC φ x ϑ₀) := by
  let xR : EuclideanSpace ℝ (Fin 3) := !₂[x 0, x 1, -x 2]
  have hx0 : xR 0 = x 0 := rfl; have hx1 : xR 1 = x 1 := rfl; have hx2 : xR 2 = -x 2 := rfl
  change polarSqDistComplex aC cC φ xR ((Real.pi : ℂ) - starRingEnd ℂ ϑ₀) = _
  rw [polarSqDistComplex_def, polarSqDistComplex_def, curveSqDistComplex_def,
    curveSqDistComplex_def, Fin.sum_univ_three, Fin.sum_univ_three, hx0, hx1, hx2,
    Complex.ofReal_neg]
  simp only [polarCurveComplex_apply_zero, polarCurveComplex_apply_one,
    polarCurveComplex_apply_two, ha_sym, hc_sym, ha_conj, hc_conj, Complex.sin_pi_sub,
    Complex.cos_pi_sub, Complex.sin_conj, Complex.cos_conj, map_add, map_pow, map_sub, map_mul,
    Complex.conj_ofReal]; ring
/-- Equatorial reflection root equivalence: $\vartheta_0$ is a polar root for $x$ iff
$\pi - \vartheta_0^*$ is a polar root for $(x_0, x_1, -x_2)$. -/
theorem polarSqDistComplex_pi_sub_conj_eq_zero_iff :
    polarSqDistComplex aC cC φ !₂[x 0, x 1, -x 2] ((Real.pi : ℂ) - starRingEnd ℂ ϑ₀) = 0 ↔
      polarSqDistComplex aC cC φ x ϑ₀ = 0 := by
  rw [polarSqDistComplex_pi_sub_conj ha_sym hc_sym ha_conj hc_conj, map_eq_zero]
end EquatorialRefl

/-! ### Section 2: General Axisymmetric Azimuthal Roots -/

section AzimuthalDefs
variable (a c : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ϑ : ℝ)
/-- Auxiliary parameter $\lambda(\vartheta)$ for the azimuthal root formula. -/
def azimuthalLambda : ℝ :=
  (radialProfile a ϑ ^ 2 + cylRadius x ^ 2 + (axialProfile c ϑ - x 2) ^ 2) / (2 * a ϑ)
theorem azimuthalLambda_def : azimuthalLambda a c x ϑ =
    (radialProfile a ϑ ^ 2 + cylRadius x ^ 2 + (axialProfile c ϑ - x 2) ^ 2) / (2 * a ϑ) := rfl
/-- Upper-half-plane complex azimuthal root $\varphi_0^+(\vartheta)$. -/
def azimuthalRootPos : ℂ := (atan2Real (x 1) (x 0) : ℂ) + Complex.I * (Real.log
  ((azimuthalLambda a c x ϑ + Real.sqrt (azimuthalLambda a c x ϑ ^ 2 -
    (cylRadius x * Real.sin ϑ) ^ 2)) / (cylRadius x * Real.sin ϑ)) : ℂ)
theorem azimuthalRootPos_def : azimuthalRootPos a c x ϑ = (atan2Real (x 1) (x 0) : ℂ) +
    Complex.I * (Real.log ((azimuthalLambda a c x ϑ + Real.sqrt (azimuthalLambda a c x ϑ ^ 2 -
      (cylRadius x * Real.sin ϑ) ^ 2)) / (cylRadius x * Real.sin ϑ)) : ℂ) := rfl
/-- Lower-half-plane complex azimuthal root $\varphi_0^-(\vartheta)$. -/
def azimuthalRootNeg : ℂ := (atan2Real (x 1) (x 0) : ℂ) - Complex.I * (Real.log
  ((azimuthalLambda a c x ϑ + Real.sqrt (azimuthalLambda a c x ϑ ^ 2 -
    (cylRadius x * Real.sin ϑ) ^ 2)) / (cylRadius x * Real.sin ϑ)) : ℂ)
theorem azimuthalRootNeg_def : azimuthalRootNeg a c x ϑ = (atan2Real (x 1) (x 0) : ℂ) -
    Complex.I * (Real.log ((azimuthalLambda a c x ϑ + Real.sqrt (azimuthalLambda a c x ϑ ^ 2 -
      (cylRadius x * Real.sin ϑ) ^ 2)) / (cylRadius x * Real.sin ϑ)) : ℂ) := rfl
/-- `azimuthalRootNeg` is the complex conjugate of `azimuthalRootPos`. -/
@[simp, grind =] theorem azimuthalRootNeg_eq_conj :
    azimuthalRootNeg a c x ϑ = starRingEnd ℂ (azimuthalRootPos a c x ϑ) := by
  rw [azimuthalRootPos_def, azimuthalRootNeg_def]; simp [sub_eq_add_neg]
end AzimuthalDefs

private lemma azimuthalSqDistComplex_eq_cos {a c : ℝ → ℝ} {ϑ : ℝ} (ha : a ϑ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) (φ : ℂ) :
    azimuthalSqDistComplex a c ϑ x φ = 2 * (a ϑ : ℂ) * ((azimuthalLambda a c x ϑ : ℂ) -
      ((cylRadius x * Real.sin ϑ : ℝ) : ℂ) * Complex.cos (φ - (atan2Real (x 1) (x 0) : ℂ))) := by
  have hx0 : (x 0 : ℂ) = (cylRadius x : ℂ) * (Real.cos (atan2Real (x 1) (x 0)) : ℂ) := by
    exact_mod_cast (by rw [← targetAzimuth_eq_atan2Real, cylRadius_mul_cos_targetAzimuth] :
      x 0 = cylRadius x * Real.cos (atan2Real (x 1) (x 0)))
  have hx1 : (x 1 : ℂ) = (cylRadius x : ℂ) * (Real.sin (atan2Real (x 1) (x 0)) : ℂ) := by
    exact_mod_cast (by rw [← targetAzimuth_eq_atan2Real, cylRadius_mul_sin_targetAzimuth] :
      x 1 = cylRadius x * Real.sin (atan2Real (x 1) (x 0)))
  have h2aC : 2 * (a ϑ : ℂ) * (azimuthalLambda a c x ϑ : ℂ) = (radialProfile a ϑ : ℂ) ^ 2 +
      (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + ((axialProfile c ϑ : ℂ) - (x 2 : ℂ)) ^ 2 := by
    exact_mod_cast (by
      rw [azimuthalLambda_def, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero ha), cylRadius_sq]; ring :
      2 * a ϑ * azimuthalLambda a c x ϑ =
        radialProfile a ϑ ^ 2 + x 0 ^ 2 + x 1 ^ 2 + (axialProfile c ϑ - x 2) ^ 2)
  rw [azimuthalSqDistComplex_def, curveSqDistComplex_def, Fin.sum_univ_three,
    azimuthalCurveComplex_apply_zero, azimuthalCurveComplex_apply_one,
    azimuthalCurveComplex_apply_two, mul_sub, h2aC, radialProfile_apply, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.cos_sub, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  linear_combination ((a ϑ : ℂ) * (Real.sin ϑ : ℂ)) ^ 2 * Complex.cos_sq_add_sin_sq φ -
    2 * (a ϑ : ℂ) * (Real.sin ϑ : ℂ) * (Complex.cos φ * hx0 + Complex.sin φ * hx1)
/-- For $x \notin \Gamma$ and $\vartheta \in (0, \pi)$ with $a(\vartheta) > 0$,
`cylRadius x * Real.sin ϑ < azimuthalLambda a c x ϑ`. -/
theorem cylRadius_mul_sin_lt_azimuthalLambda {a c : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)} {ϑ : ℝ}
    (hϑ : ϑ ∈ Ioo 0 Real.pi) (ha : 0 < a ϑ) (hx : x ∉ axisymmetricSurfaceSet a c) :
    cylRadius x * Real.sin ϑ < azimuthalLambda a c x ϑ := by
  rw [azimuthalLambda_def, lt_div_iff₀ (by positivity)]
  have hdiff : 0 < (radialProfile a ϑ - cylRadius x) ^ 2 + (axialProfile c ϑ - x 2) ^ 2 := by
    by_contra! hle
    have h1 : radialProfile a ϑ = cylRadius x := by
      nlinarith [sq_nonneg (radialProfile a ϑ - cylRadius x), sq_nonneg (axialProfile c ϑ - x 2)]
    have h2 : axialProfile c ϑ = x 2 := by
      nlinarith [sq_nonneg (radialProfile a ϑ - cylRadius x), sq_nonneg (axialProfile c ϑ - x 2)]
    refine hx (mem_axisymmetricSurfaceSet_iff_exists_real.mpr
      ⟨ϑ, Ioo_subset_Icc_self hϑ, targetAzimuth x, vec3_ext ?_ ?_ ?_⟩)
    · rw [axisymmetricParam_apply_zero, ← radialProfile_apply, h1, cylRadius_mul_cos_targetAzimuth]
    · rw [axisymmetricParam_apply_one, ← radialProfile_apply, h1, cylRadius_mul_sin_targetAzimuth]
    · rw [axisymmetricParam_apply_two, ← axialProfile_apply, h2]
  rw [radialProfile_apply] at hdiff ⊢; nlinarith

section AzimuthalRoots
variable {a c : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)} {ϑ : ℝ}
  (hϑ : ϑ ∈ Ioo 0 Real.pi) (ha : 0 < a ϑ) (hρ : 0 < cylRadius x)
  (hx : x ∉ axisymmetricSurfaceSet a c)
include hϑ hρ in
private lemma azimuthal_ratio_acosh_eq :
    (azimuthalLambda a c x ϑ + Real.sqrt (azimuthalLambda a c x ϑ ^ 2 -
        (cylRadius x * Real.sin ϑ) ^ 2)) / (cylRadius x * Real.sin ϑ) =
      azimuthalLambda a c x ϑ / (cylRadius x * Real.sin ϑ) +
        Real.sqrt ((azimuthalLambda a c x ϑ / (cylRadius x * Real.sin ϑ)) ^ 2 - 1) := by
  set r := cylRadius x * Real.sin ϑ; set μ := azimuthalLambda a c x ϑ / r
  have hr : 0 < r := mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi hϑ.1 hϑ.2)
  have hsq : azimuthalLambda a c x ϑ ^ 2 - r ^ 2 = r ^ 2 * (μ ^ 2 - 1) := by dsimp [μ]; field_simp
  rw [hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]; dsimp [μ]; field_simp
include hϑ ha hρ hx
/-- Strict positivity of `(azimuthalRootPos a c x ϑ).im` for off-surface off-axis targets. -/
theorem azimuthalRootPos_im_pos : 0 < (azimuthalRootPos a c x ϑ).im := by
  have hr : 0 < cylRadius x * Real.sin ϑ := mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi hϑ.1 hϑ.2)
  rw [azimuthalRootPos_def, azimuthal_ratio_acosh_eq hϑ hρ]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
    Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
  exact acosh_real_pos ((one_lt_div hr).mpr (cylRadius_mul_sin_lt_azimuthalLambda hϑ ha hx))
/-- Complete analytical characterization of all complex azimuthal roots. -/
theorem azimuthalSqDistComplex_eq_zero_iff (φ : ℂ) :
    azimuthalSqDistComplex a c ϑ x φ = 0 ↔
      ∃ k : ℤ, φ = azimuthalRootPos a c x ϑ + 2 * (Real.pi : ℂ) * (k : ℂ) ∨
        φ = azimuthalRootNeg a c x ϑ + 2 * (Real.pi : ℂ) * (k : ℂ) := by
  have hr : 0 < cylRadius x * Real.sin ϑ := mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi hϑ.1 hϑ.2)
  have hrC : ((cylRadius x * Real.sin ϑ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have h2aC : 2 * (a ϑ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')
  have hμ : 1 < azimuthalLambda a c x ϑ / (cylRadius x * Real.sin ϑ) :=
    (one_lt_div hr).mpr (cylRadius_mul_sin_lt_azimuthalLambda hϑ ha hx)
  rw [azimuthalSqDistComplex_eq_cos ha.ne', mul_eq_zero, or_iff_right h2aC, sub_eq_zero, eq_comm,
    mul_comm ((cylRadius x * Real.sin ϑ : ℝ) : ℂ), ← eq_div_iff hrC, ← Complex.ofReal_div,
    complex_cos_sub_eq_iff hμ, azimuthalRootPos_def, azimuthalRootNeg_def,
    azimuthal_ratio_acosh_eq hϑ hρ]
/-- `azimuthalRootPos` is a root of `azimuthalSqDistComplex`. -/
theorem azimuthalSqDistComplex_azimuthalRootPos :
    azimuthalSqDistComplex a c ϑ x (azimuthalRootPos a c x ϑ) = 0 :=
  (azimuthalSqDistComplex_eq_zero_iff hϑ ha hρ hx _).mpr ⟨0, Or.inl (by simp)⟩
/-- `azimuthalRootNeg` is a root of `azimuthalSqDistComplex`. -/
theorem azimuthalSqDistComplex_azimuthalRootNeg :
    azimuthalSqDistComplex a c ϑ x (azimuthalRootNeg a c x ϑ) = 0 :=
  (azimuthalSqDistComplex_eq_zero_iff hϑ ha hρ hx _).mpr ⟨0, Or.inr (by simp)⟩
/-- Simple-root nonvanishing of the azimuthal derivative sum at `azimuthalRootPos`. -/
theorem azimuthalRootPos_simple :
    ∑ i : Fin 3, (azimuthalCurveComplex a c ϑ (azimuthalRootPos a c x ϑ) i - (x i : ℂ)) *
      deriv (fun t ↦ azimuthalCurveComplex a c ϑ t i) (azimuthalRootPos a c x ϑ) ≠ 0 := by
  have hr : 0 < cylRadius x * Real.sin ϑ := mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi hϑ.1 hϑ.2)
  refine simple_of_cos_eq (C := 2 * (a ϑ : ℂ) * ((cylRadius x * Real.sin ϑ : ℝ) : ℂ))
    (A := 2 * (a ϑ : ℂ) * (azimuthalLambda a c x ϑ : ℂ)) (α := atan2Real (x 1) (x 0))
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'))
      (Complex.ofReal_ne_zero.mpr hr.ne'))
    (by simp [azimuthalRootPos_def]) (azimuthalRootPos_im_pos hϑ ha hρ hx)
    (differentiableAt_azimuthalCurveComplex a c ϑ _)
    fun z ↦ by rw [← azimuthalSqDistComplex_def, azimuthalSqDistComplex_eq_cos ha.ne']; ring
/-- Nonvanishing of `curveGeomFactor` at `azimuthalRootPos`. -/
theorem curveGeomFactor_azimuthalRootPos_ne_zero :
    curveGeomFactor (azimuthalCurveComplex a c ϑ) x (azimuthalRootPos a c x ϑ) ≠ 0 :=
  curveGeomFactor_ne_zero (azimuthalRootPos_simple hϑ ha hρ hx)
/-- Nonvanishing of `curveGeomFactor` at `azimuthalRootNeg`. -/
theorem curveGeomFactor_azimuthalRootNeg_ne_zero :
    curveGeomFactor (azimuthalCurveComplex a c ϑ) x (azimuthalRootNeg a c x ϑ) ≠ 0 := by
  rw [azimuthalRootNeg_eq_conj, curveGeomFactor_conj (azimuthalCurveComplex_conj a c ϑ)
    (differentiableAt_azimuthalCurveComplex a c ϑ _), map_ne_zero]
  exact curveGeomFactor_azimuthalRootPos_ne_zero hϑ ha hρ hx
end AzimuthalRoots

/-! ### Section 3: Polar Roots on a Sphere -/

/-- Nonvanishing of $(x_0 \cos\varphi + x_1 \sin\varphi)^2 + x_2^2$ off the orthogonal ray. -/
theorem sphere_meridional_proj_sq_pos {x : EuclideanSpace ℝ (Fin 3)} (hρ : 0 < cylRadius x)
    {φ : ℝ} (hφ : x 2 = 0 → ∀ p : ℤ, φ - atan2Real (x 1) (x 0) ≠ Real.pi / 2 + p * Real.pi) :
    0 < (x 0 * Real.cos φ + x 1 * Real.sin φ) ^ 2 + x 2 ^ 2 := by
  by_contra! hle
  have hq : x 0 * Real.cos φ + x 1 * Real.sin φ = 0 := by
    nlinarith [sq_nonneg (x 0 * Real.cos φ + x 1 * Real.sin φ), sq_nonneg (x 2)]
  have hz : x 2 = 0 := by
    nlinarith [sq_nonneg (x 0 * Real.cos φ + x 1 * Real.sin φ), sq_nonneg (x 2)]
  have hcos_prod : cylRadius x * Real.cos (φ - atan2Real (x 1) (x 0)) = 0 := by
    rw [Real.cos_sub, ← targetAzimuth_eq_atan2Real]
    linear_combination Real.cos φ * cylRadius_mul_cos_targetAzimuth x +
      Real.sin φ * cylRadius_mul_sin_targetAzimuth x + hq
  obtain ⟨p, hp⟩ := Real.cos_eq_zero_iff.mp ((mul_eq_zero.mp hcos_prod).resolve_left hρ.ne')
  exact hφ hz p (by linarith)
section SphereDefs
variable (a₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (φ : ℝ)
/-- Auxiliary parameter $\lambda_0(\varphi)$ for the sphere polar root. -/
def spherePolarLambda : ℝ := (a₀ ^ 2 + cylRadius x ^ 2 + x 2 ^ 2) /
    (2 * a₀ * Real.sqrt ((x 0 * Real.cos φ + x 1 * Real.sin φ) ^ 2 + x 2 ^ 2))
theorem spherePolarLambda_def : spherePolarLambda a₀ x φ = (a₀ ^ 2 + cylRadius x ^ 2 + x 2 ^ 2) /
    (2 * a₀ * Real.sqrt ((x 0 * Real.cos φ + x 1 * Real.sin φ) ^ 2 + x 2 ^ 2)) := rfl
/-- Upper-half-plane complex polar root $\vartheta_0^+(\varphi)$ on a sphere of radius $a_0$. -/
def spherePolarRootPos : ℂ :=
  (atan2Real (x 0 * Real.cos φ + x 1 * Real.sin φ) (x 2) : ℂ) + Complex.I *
    (Real.log (spherePolarLambda a₀ x φ + Real.sqrt (spherePolarLambda a₀ x φ ^ 2 - 1)) : ℂ)
theorem spherePolarRootPos_def : spherePolarRootPos a₀ x φ =
    (atan2Real (x 0 * Real.cos φ + x 1 * Real.sin φ) (x 2) : ℂ) + Complex.I *
      (Real.log (spherePolarLambda a₀ x φ + Real.sqrt (spherePolarLambda a₀ x φ ^ 2 - 1)) : ℂ) :=
  rfl
/-- Lower-half-plane complex polar root $\vartheta_0^-(\varphi)$ on a sphere of radius $a_0$. -/
def spherePolarRootNeg : ℂ :=
  (atan2Real (x 0 * Real.cos φ + x 1 * Real.sin φ) (x 2) : ℂ) - Complex.I *
    (Real.log (spherePolarLambda a₀ x φ + Real.sqrt (spherePolarLambda a₀ x φ ^ 2 - 1)) : ℂ)
theorem spherePolarRootNeg_def : spherePolarRootNeg a₀ x φ =
    (atan2Real (x 0 * Real.cos φ + x 1 * Real.sin φ) (x 2) : ℂ) - Complex.I *
      (Real.log (spherePolarLambda a₀ x φ + Real.sqrt (spherePolarLambda a₀ x φ ^ 2 - 1)) : ℂ) :=
  rfl
/-- `spherePolarRootNeg` is the complex conjugate of `spherePolarRootPos`. -/
@[simp, grind =] theorem spherePolarRootNeg_eq_conj :
    spherePolarRootNeg a₀ x φ = starRingEnd ℂ (spherePolarRootPos a₀ x φ) := by
  rw [spherePolarRootPos_def, spherePolarRootNeg_def]; simp [sub_eq_add_neg]
end SphereDefs

private lemma polarSqDistComplex_sphere_eq_cos {a₀ : ℝ} (ha₀ : a₀ ≠ 0)
    {x : EuclideanSpace ℝ (Fin 3)} {φ : ℝ}
    (hs2 : 0 < (x 0 * Real.cos φ + x 1 * Real.sin φ) ^ 2 + x 2 ^ 2) (ϑ : ℂ) :
    let q := x 0 * Real.cos φ + x 1 * Real.sin φ
    polarSqDistComplex (fun _ ↦ (a₀ : ℂ)) (fun _ ↦ (a₀ : ℂ)) φ x ϑ =
      2 * (a₀ : ℂ) * (Real.sqrt (q ^ 2 + x 2 ^ 2) : ℂ) *
        ((spherePolarLambda a₀ x φ : ℂ) - Complex.cos (ϑ - (atan2Real q (x 2) : ℂ))) := by
  intro q; set s := Real.sqrt (q ^ 2 + x 2 ^ 2); have hs : s ≠ 0 := (Real.sqrt_pos.mpr hs2).ne'
  have hnorm : ‖(⟨x 2, q⟩ : ℂ)‖ = s := by
    rw [Complex.norm_def, Complex.normSq_mk]; dsimp [s]; congr 1; ring
  have hscC : (s : ℂ) * (Real.cos (atan2Real q (x 2)) : ℂ) = (x 2 : ℂ) := by
    exact_mod_cast (by rw [atan2Real_def, ← hnorm]; exact Complex.norm_mul_cos_arg ⟨x 2, q⟩ :
      s * Real.cos (atan2Real q (x 2)) = x 2)
  have hssC : (s : ℂ) * (Real.sin (atan2Real q (x 2)) : ℂ) =
      (x 0 : ℂ) * (Real.cos φ : ℂ) + (x 1 : ℂ) * (Real.sin φ : ℂ) := by
    exact_mod_cast (by rw [atan2Real_def, ← hnorm]; exact Complex.norm_mul_sin_arg ⟨x 2, q⟩ :
      s * Real.sin (atan2Real q (x 2)) = x 0 * Real.cos φ + x 1 * Real.sin φ)
  have h2asC : 2 * (a₀ : ℂ) * (s : ℂ) * (spherePolarLambda a₀ x φ : ℂ) =
      (a₀ : ℂ) ^ 2 + (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 := by
    exact_mod_cast (by
      rw [spherePolarLambda_def, mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero two_ne_zero ha₀) hs),
        cylRadius_sq]; ring :
      2 * a₀ * s * spherePolarLambda a₀ x φ = a₀ ^ 2 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
  have hcs_phi : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  rw [polarSqDistComplex_def, curveSqDistComplex_def, Fin.sum_univ_three,
    polarCurveComplex_apply_zero, polarCurveComplex_apply_one, polarCurveComplex_apply_two,
    mul_sub, h2asC, Complex.cos_sub, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  linear_combination (a₀ : ℂ) ^ 2 * Complex.sin ϑ ^ 2 * hcs_phi +
    (a₀ : ℂ) ^ 2 * Complex.sin_sq_add_cos_sq ϑ +
    2 * (a₀ : ℂ) * (Complex.cos ϑ * hscC + Complex.sin ϑ * hssC)
private lemma differentiableAt_polarCurveComplex_const (a₀ c₀ φ : ℝ) (ϑ : ℂ) (i : Fin 3) :
    DifferentiableAt ℂ (fun t ↦ polarCurveComplex (fun _ ↦ (a₀ : ℂ)) (fun _ ↦ (c₀ : ℂ)) φ t i)
      ϑ := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    polarCurveComplex_apply_zero, polarCurveComplex_apply_one, polarCurveComplex_apply_two]
  · exact (Complex.differentiableAt_sin.const_mul _).mul_const _
  · exact (Complex.differentiableAt_sin.const_mul _).mul_const _
  · exact Complex.differentiableAt_cos.const_mul _

section SpherePolarRoots
variable {a₀ : ℝ} (ha₀ : 0 < a₀) {x : EuclideanSpace ℝ (Fin 3)} (hρ : 0 < cylRadius x)
  (hx : x ∉ axisymmetricSurfaceSet (fun _ ↦ a₀) (fun _ ↦ a₀)) {φ : ℝ}
  (hφ : x 2 = 0 → ∀ p : ℤ, φ - atan2Real (x 1) (x 0) ≠ Real.pi / 2 + p * Real.pi)
include ha₀ hρ hx hφ
/-- For an off-sphere target satisfying the non-orthogonality condition, `1 < spherePolarLambda`. -/
theorem one_lt_spherePolarLambda : 1 < spherePolarLambda a₀ x φ := by
  have hs2 := sphere_meridional_proj_sq_pos hρ hφ
  let s := Real.sqrt ((x 0 * Real.cos φ + x 1 * Real.sin φ) ^ 2 + x 2 ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr hs2
  have hlag : cylRadius x ^ 2 + x 2 ^ 2 = s ^ 2 + (x 0 * Real.sin φ - x 1 * Real.cos φ) ^ 2 := by
    rw [cylRadius_sq, Real.sq_sqrt hs2.le]
    linear_combination -(x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq φ
  rw [spherePolarLambda_def, one_lt_div (by positivity)]
  change 2 * a₀ * s < a₀ ^ 2 + cylRadius x ^ 2 + x 2 ^ 2
  have hpos : 0 < (a₀ - s) ^ 2 + (x 0 * Real.sin φ - x 1 * Real.cos φ) ^ 2 := by
    by_contra! hle
    have hsa : s = a₀ := by
      nlinarith [sq_nonneg (a₀ - s), sq_nonneg (x 0 * Real.sin φ - x 1 * Real.cos φ)]
    have horth : x 0 * Real.sin φ - x 1 * Real.cos φ = 0 := by
      nlinarith [sq_nonneg (a₀ - s), sq_nonneg (x 0 * Real.sin φ - x 1 * Real.cos φ)]
    rw [axisymmetricSurfaceSet_spheroid ha₀ ha₀, mem_ofPred_eq] at hx; refine hx ?_
    have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = a₀ ^ 2 := by
      rw [← cylRadius_sq, hlag, hsa, horth]; ring
    rw [← add_div, hsum, div_self (pow_ne_zero 2 ha₀.ne')]
  nlinarith
/-- Strict positivity of `(spherePolarRootPos a₀ x φ).im`. -/
theorem spherePolarRootPos_im_pos : 0 < (spherePolarRootPos a₀ x φ).im := by
  rw [spherePolarRootPos_def]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
    Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
  exact acosh_real_pos (one_lt_spherePolarLambda ha₀ hρ hx hφ)
/-- Complete analytical characterization of all complex polar roots on a sphere. -/
theorem polarSqDistComplex_sphere_eq_zero_iff (ϑ : ℂ) :
    polarSqDistComplex (fun _ ↦ (a₀ : ℂ)) (fun _ ↦ (a₀ : ℂ)) φ x ϑ = 0 ↔
      ∃ k : ℤ, ϑ = spherePolarRootPos a₀ x φ + 2 * (Real.pi : ℂ) * (k : ℂ) ∨
        ϑ = spherePolarRootNeg a₀ x φ + 2 * (Real.pi : ℂ) * (k : ℂ) := by
  have hs2 := sphere_meridional_proj_sq_pos hρ hφ
  have h2asC : 2 * (a₀ : ℂ) *
      (Real.sqrt ((x 0 * Real.cos φ + x 1 * Real.sin φ) ^ 2 + x 2 ^ 2) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha₀.ne'))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs2).ne')
  rw [polarSqDistComplex_sphere_eq_cos ha₀.ne' hs2, mul_eq_zero, or_iff_right h2asC, sub_eq_zero,
    eq_comm, complex_cos_sub_eq_iff (one_lt_spherePolarLambda ha₀ hρ hx hφ),
    spherePolarRootPos_def, spherePolarRootNeg_def]
/-- `spherePolarRootPos` is a root of the complexified polar squared-distance on the sphere. -/
theorem polarSqDistComplex_spherePolarRootPos :
    polarSqDistComplex (fun _ ↦ (a₀ : ℂ)) (fun _ ↦ (a₀ : ℂ)) φ x (spherePolarRootPos a₀ x φ) = 0 :=
  (polarSqDistComplex_sphere_eq_zero_iff ha₀ hρ hx hφ _).mpr ⟨0, Or.inl (by simp)⟩
/-- `spherePolarRootNeg` is a root of the complexified polar squared-distance on the sphere. -/
theorem polarSqDistComplex_spherePolarRootNeg :
    polarSqDistComplex (fun _ ↦ (a₀ : ℂ)) (fun _ ↦ (a₀ : ℂ)) φ x (spherePolarRootNeg a₀ x φ) = 0 :=
  (polarSqDistComplex_sphere_eq_zero_iff ha₀ hρ hx hφ _).mpr ⟨0, Or.inr (by simp)⟩
/-- Simple-root nonvanishing of the polar derivative sum at `spherePolarRootPos`. -/
theorem spherePolarRootPos_simple :
    let y := polarCurveComplex (fun _ ↦ (a₀ : ℂ)) (fun _ ↦ (a₀ : ℂ)) φ
    let w := spherePolarRootPos a₀ x φ
    ∑ i : Fin 3, (y w i - (x i : ℂ)) * deriv (fun t ↦ y t i) w ≠ 0 := by
  have hs2 := sphere_meridional_proj_sq_pos hρ hφ
  set s := Real.sqrt ((x 0 * Real.cos φ + x 1 * Real.sin φ) ^ 2 + x 2 ^ 2)
  refine simple_of_cos_eq (C := 2 * (a₀ : ℂ) * (s : ℂ))
    (A := 2 * (a₀ : ℂ) * (s : ℂ) * (spherePolarLambda a₀ x φ : ℂ))
    (α := atan2Real (x 0 * Real.cos φ + x 1 * Real.sin φ) (x 2))
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha₀.ne'))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs2).ne'))
    (by simp [spherePolarRootPos_def]) (spherePolarRootPos_im_pos ha₀ hρ hx hφ)
    (differentiableAt_polarCurveComplex_const a₀ a₀ φ _) fun z ↦ by
      rw [← polarSqDistComplex_def, polarSqDistComplex_sphere_eq_cos ha₀.ne' hs2]; dsimp [s]; ring
/-- Nonvanishing of `curveGeomFactor` at `spherePolarRootPos`. -/
theorem curveGeomFactor_spherePolarRootPos_ne_zero :
    curveGeomFactor (polarCurveComplex (fun _ ↦ (a₀ : ℂ)) (fun _ ↦ (a₀ : ℂ)) φ) x
      (spherePolarRootPos a₀ x φ) ≠ 0 :=
  curveGeomFactor_ne_zero (spherePolarRootPos_simple ha₀ hρ hx hφ)
/-- Nonvanishing of `curveGeomFactor` at `spherePolarRootNeg`. -/
theorem curveGeomFactor_spherePolarRootNeg_ne_zero :
    curveGeomFactor (polarCurveComplex (fun _ ↦ (a₀ : ℂ)) (fun _ ↦ (a₀ : ℂ)) φ) x
      (spherePolarRootNeg a₀ x φ) ≠ 0 := by
  rw [spherePolarRootNeg_eq_conj, curveGeomFactor_conj
    (polarCurveComplex_conj (fun _ ↦ (Complex.conj_ofReal a₀).symm)
      (fun _ ↦ (Complex.conj_ofReal a₀).symm) φ)
    (differentiableAt_polarCurveComplex_const a₀ a₀ φ _), map_ne_zero]
  exact curveGeomFactor_spherePolarRootPos_ne_zero ha₀ hρ hx hφ
end SpherePolarRoots

/-! ### Section 4: Polar Roots on a Spheroid via the $\beta$-Quartic -/

section SpheroidDefs
variable (a₀ c₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (φ : ℝ)
/-- Spheroid semi-axis difference $\Delta = c_0^2 - a_0^2$. -/
def spheroidDelta : ℝ := c₀ ^ 2 - a₀ ^ 2
theorem spheroidDelta_def : spheroidDelta a₀ c₀ = c₀ ^ 2 - a₀ ^ 2 := rfl
/-- Complex linear coefficient $\tau(\varphi) = -c_0 z + i a_0 (x \cos\varphi + y \sin\varphi)$. -/
def spheroidTau : ℂ :=
  (-(c₀ * x 2) : ℝ) + Complex.I * ((a₀ * (x 0 * Real.cos φ + x 1 * Real.sin φ) : ℝ) : ℂ)
theorem spheroidTau_def : spheroidTau a₀ c₀ x φ =
    (-(c₀ * x 2) : ℝ) + Complex.I * ((a₀ * (x 0 * Real.cos φ + x 1 * Real.sin φ) : ℝ) : ℂ) := rfl
/-- Spheroid squared-scale parameter $d^2 = a_0^2 + \rho^2 + z^2$. -/
def spheroidDSq : ℝ := a₀ ^ 2 + cylRadius x ^ 2 + x 2 ^ 2
theorem spheroidDSq_def : spheroidDSq a₀ x = a₀ ^ 2 + cylRadius x ^ 2 + x 2 ^ 2 := rfl
/-- Spheroid polar-root quartic $(\Delta/4)\beta^4 + \tau\beta^3 + (\Delta/2 + d^2)\beta^2 +
\tau^*\beta + \Delta/4$. -/
def spheroidBetaQuartic (β : ℂ) : ℂ := ((spheroidDelta a₀ c₀ / 4 : ℝ) : ℂ) * β ^ 4 +
  spheroidTau a₀ c₀ x φ * β ^ 3 + ((spheroidDelta a₀ c₀ / 2 + spheroidDSq a₀ x : ℝ) : ℂ) * β ^ 2 +
  starRingEnd ℂ (spheroidTau a₀ c₀ x φ) * β + ((spheroidDelta a₀ c₀ / 4 : ℝ) : ℂ)
theorem spheroidBetaQuartic_def (β : ℂ) : spheroidBetaQuartic a₀ c₀ x φ β =
    ((spheroidDelta a₀ c₀ / 4 : ℝ) : ℂ) * β ^ 4 + spheroidTau a₀ c₀ x φ * β ^ 3 +
      ((spheroidDelta a₀ c₀ / 2 + spheroidDSq a₀ x : ℝ) : ℂ) * β ^ 2 +
      starRingEnd ℂ (spheroidTau a₀ c₀ x φ) * β + ((spheroidDelta a₀ c₀ / 4 : ℝ) : ℂ) := rfl
/-- Polynomial representation of `spheroidBetaQuartic` in $\mathbb{C}[X]$. -/
def spheroidBetaQuarticPoly : ℂ[X] :=
  Polynomial.C ((spheroidDelta a₀ c₀ / 4 : ℝ) : ℂ) * Polynomial.X ^ 4 +
    Polynomial.C (spheroidTau a₀ c₀ x φ) * Polynomial.X ^ 3 +
    Polynomial.C ((spheroidDelta a₀ c₀ / 2 + spheroidDSq a₀ x : ℝ) : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C (starRingEnd ℂ (spheroidTau a₀ c₀ x φ)) * Polynomial.X +
    Polynomial.C ((spheroidDelta a₀ c₀ / 4 : ℝ) : ℂ)
theorem spheroidBetaQuarticPoly_def : spheroidBetaQuarticPoly a₀ c₀ x φ =
    Polynomial.C ((spheroidDelta a₀ c₀ / 4 : ℝ) : ℂ) * Polynomial.X ^ 4 +
      Polynomial.C (spheroidTau a₀ c₀ x φ) * Polynomial.X ^ 3 +
      Polynomial.C ((spheroidDelta a₀ c₀ / 2 + spheroidDSq a₀ x : ℝ) : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C (starRingEnd ℂ (spheroidTau a₀ c₀ x φ)) * Polynomial.X +
      Polynomial.C ((spheroidDelta a₀ c₀ / 4 : ℝ) : ℂ) := rfl
@[simp, grind =] theorem eval_spheroidBetaQuarticPoly (β : ℂ) :
    (spheroidBetaQuarticPoly a₀ c₀ x φ).eval β = spheroidBetaQuartic a₀ c₀ x φ β := by
  simp [spheroidBetaQuarticPoly_def, spheroidBetaQuartic_def]
end SpheroidDefs
private lemma spheroidDelta_ne_zero {a₀ c₀ : ℝ} (ha₀ : 0 < a₀) (hc₀ : 0 < c₀) (hne : a₀ ≠ c₀) :
    spheroidDelta a₀ c₀ ≠ 0 := by
  rw [spheroidDelta_def, sub_ne_zero, ne_comm]; exact fun hsq ↦ hne (by nlinarith)
/-- Nonvanishing of `spheroidTau` under the equatorial non-orthogonality condition. -/
theorem spheroidTau_ne_zero {a₀ c₀ : ℝ} (ha₀ : 0 < a₀) (hc₀ : 0 < c₀)
    {x : EuclideanSpace ℝ (Fin 3)} (hρ : 0 < cylRadius x) {φ : ℝ}
    (hφ : x 2 = 0 → ∀ p : ℤ, φ - atan2Real (x 1) (x 0) ≠ Real.pi / 2 + p * Real.pi) :
    spheroidTau a₀ c₀ x φ ≠ 0 := by
  intro h0; rw [spheroidTau_def] at h0
  have hre := congr_arg Complex.re h0; have him := congr_arg Complex.im h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.I_im, Complex.ofReal_im, Complex.zero_re] at hre
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
    Complex.I_im, Complex.ofReal_re, one_mul, Complex.zero_im] at him
  have hz : x 2 = 0 := (mul_eq_zero.mp (by linarith : c₀ * x 2 = 0)).resolve_left hc₀.ne'
  have hq : x 0 * Real.cos φ + x 1 * Real.sin φ = 0 :=
    (mul_eq_zero.mp (by linarith : a₀ * (x 0 * Real.cos φ + x 1 * Real.sin φ) = 0)).resolve_left
      ha₀.ne'
  have hs2 := sphere_meridional_proj_sq_pos hρ hφ; rw [hq, hz] at hs2; norm_num at hs2
/-- Algebraic equivalence between spheroid polar squared-distance and `spheroidBetaQuartic`. -/
theorem mul_polarSqDistComplex_spheroid_eq_quartic (a₀ c₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (φ : ℝ) (ϑ : ℂ) : let β := Complex.exp (Complex.I * ϑ)
    β ^ 2 * polarSqDistComplex (fun _ ↦ (a₀ : ℂ)) (fun _ ↦ (c₀ : ℂ)) φ x ϑ =
      spheroidBetaQuartic a₀ c₀ x φ β := by
  intro β; let βinv := Complex.exp (-(Complex.I * ϑ))
  have hmul : β * βinv = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcos : Complex.cos ϑ = (β + βinv) / 2 := by
    rw [Complex.cos, mul_comm ϑ Complex.I, neg_mul, mul_comm ϑ Complex.I]
  have hsin : Complex.sin ϑ = (βinv - β) * Complex.I / 2 := by
    rw [Complex.sin, mul_comm ϑ Complex.I, neg_mul, mul_comm ϑ Complex.I]
  have hcs_phi : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  rw [polarSqDistComplex_def, curveSqDistComplex_def, Fin.sum_univ_three,
    polarCurveComplex_apply_zero, polarCurveComplex_apply_one, polarCurveComplex_apply_two,
    spheroidBetaQuartic_def, spheroidDelta_def, spheroidTau_def, spheroidDSq_def, cylRadius_sq,
    hcos, hsin]
  simp only [map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  linear_combination (a₀ : ℂ) ^ 2 * β ^ 2 * ((βinv - β) * Complex.I / 2) ^ 2 * hcs_phi +
    (a₀ : ℂ) ^ 2 * β ^ 2 * ((βinv - β) / 2) ^ 2 * Complex.I_sq +
    ((c₀ : ℂ) ^ 2 - (a₀ : ℂ) ^ 2) / 4 * (β * βinv + 1) * hmul +
    (((c₀ : ℂ) ^ 2 - (a₀ : ℂ) ^ 2) / 2 * β ^ 2 + (a₀ : ℂ) ^ 2 * β ^ 2 - (c₀ : ℂ) * (x 2 : ℂ) * β -
      Complex.I * (a₀ : ℂ) * ((x 0 : ℂ) * (Real.cos φ : ℂ) +
        (x 1 : ℂ) * (Real.sin φ : ℂ)) * β) * hmul
/-- Logarithmic map $\vartheta_0(\beta) = \mathrm{Arg}(\beta) - i \ln |\beta|$. -/
def spheroidThetaFromBeta (β : ℂ) : ℂ := (Complex.arg β : ℂ) - Complex.I * (Real.log ‖β‖ : ℂ)
theorem spheroidThetaFromBeta_def (β : ℂ) :
    spheroidThetaFromBeta β = (Complex.arg β : ℂ) - Complex.I * (Real.log ‖β‖ : ℂ) := rfl
@[simp, grind =] theorem spheroidThetaFromBeta_re (β : ℂ) :
    (spheroidThetaFromBeta β).re = Complex.arg β := by simp [spheroidThetaFromBeta_def]
@[simp, grind =] theorem spheroidThetaFromBeta_im (β : ℂ) :
    (spheroidThetaFromBeta β).im = -Real.log ‖β‖ := by simp [spheroidThetaFromBeta_def]
/-- Exact exponential right-inverse identity $\exp(i\,\vartheta_0(\beta)) = \beta$. -/
theorem exp_I_mul_spheroidThetaFromBeta {β : ℂ} (hβ : β ≠ 0) :
    Complex.exp (Complex.I * spheroidThetaFromBeta β) = β := by
  have hexp_eq : Complex.I * spheroidThetaFromBeta β =
      (Real.log ‖β‖ : ℂ) + (Complex.arg β : ℂ) * Complex.I := by
    rw [spheroidThetaFromBeta_def]; linear_combination -(Real.log ‖β‖ : ℂ) * Complex.I_sq
  rw [hexp_eq, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hβ),
    Complex.norm_mul_exp_arg_mul_I]
/-- `spheroidThetaFromBeta` maps $(\beta^*)^{-1}$ to `conj (spheroidThetaFromBeta β)`. -/
theorem spheroidThetaFromBeta_inv_conj {β : ℂ} (hβ : β ≠ 0) :
    spheroidThetaFromBeta (starRingEnd ℂ β)⁻¹ = starRingEnd ℂ (spheroidThetaFromBeta β) := by
  have hcβ0 : starRingEnd ℂ β ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hβ
  have hpos : 0 < (‖β‖ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hβ))
  have hscale : (starRingEnd ℂ β)⁻¹ = (((‖β‖ ^ 2)⁻¹ : ℝ) : ℂ) * β := by
    apply mul_right_cancel₀ hcβ0
    rw [inv_mul_cancel₀ hcβ0, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, inv_mul_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hβ)).ne',
      Complex.ofReal_one]
  rw [spheroidThetaFromBeta_def, spheroidThetaFromBeta_def, hscale, Complex.arg_real_mul β hpos,
    ← hscale, norm_inv, Complex.norm_conj, Real.log_inv]; simp [sub_eq_add_neg]

section SpheroidRoots
variable {a₀ c₀ : ℝ} (ha₀ : 0 < a₀) (hc₀ : 0 < c₀) (hne : a₀ ≠ c₀)
include ha₀ hc₀ hne
/-- When $a_0 \ne c_0$ with $a_0, c_0 > 0$, $\beta = 0$ is never a root of `spheroidBetaQuartic`. -/
theorem spheroidBetaQuartic_zero_ne_zero (x : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    spheroidBetaQuartic a₀ c₀ x φ 0 ≠ 0 := by
  rw [spheroidBetaQuartic_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
  exact Complex.ofReal_ne_zero.mpr (div_ne_zero (spheroidDelta_ne_zero ha₀ hc₀ hne) (by norm_num))
/-- Every root $\beta$ of `spheroidBetaQuartic` yields a complex polar root on the spheroid. -/
theorem polarSqDistComplex_spheroid_spheroidThetaFromBeta (x : EuclideanSpace ℝ (Fin 3)) (φ : ℝ)
    {β : ℂ} (hroot : spheroidBetaQuartic a₀ c₀ x φ β = 0) :
    polarSqDistComplex (fun _ ↦ (a₀ : ℂ)) (fun _ ↦ (c₀ : ℂ)) φ x (spheroidThetaFromBeta β) = 0 := by
  have hβ0 : β ≠ 0 := fun h0 ↦ spheroidBetaQuartic_zero_ne_zero ha₀ hc₀ hne x φ (h0 ▸ hroot)
  have hid := mul_polarSqDistComplex_spheroid_eq_quartic a₀ c₀ x φ (spheroidThetaFromBeta β)
  dsimp only at hid; rw [exp_I_mul_spheroidThetaFromBeta hβ0, hroot] at hid
  exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero 2 hβ0)
/-- Conjugate-reciprocal root symmetry of `spheroidBetaQuartic`. -/
theorem spheroidBetaQuartic_inv_conj (x : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) {β : ℂ}
    (hroot : spheroidBetaQuartic a₀ c₀ x φ β = 0) :
    spheroidBetaQuartic a₀ c₀ x φ (starRingEnd ℂ β)⁻¹ = 0 := by
  have hβ0 : β ≠ 0 := fun h0 ↦ spheroidBetaQuartic_zero_ne_zero ha₀ hc₀ hne x φ (h0 ▸ hroot)
  have hcβ0 : starRingEnd ℂ β ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hβ0
  have hscale : (starRingEnd ℂ β)⁻¹ ^ 4 * starRingEnd ℂ (spheroidBetaQuartic a₀ c₀ x φ β) = 0 := by
    rw [hroot, map_zero, mul_zero]
  rw [spheroidBetaQuartic_def] at hscale ⊢
  simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj] at hscale
  rw [← hscale]; field_simp [hcβ0]; ring
/-- For $x \notin \Gamma$, every root $\beta$ of `spheroidBetaQuartic` satisfies $\|\beta\| \ne
1$. -/
theorem norm_ne_one_of_spheroidBetaQuartic_eq_zero {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ axisymmetricSurfaceSet (fun _ ↦ a₀) (fun _ ↦ c₀)) (φ : ℝ) {β : ℂ}
    (hroot : spheroidBetaQuartic a₀ c₀ x φ β = 0) : ‖β‖ ≠ 1 := by
  intro hnorm1; have hp := polarSqDistComplex_spheroid_spheroidThetaFromBeta ha₀ hc₀ hne x φ hroot
  have hθ_real : spheroidThetaFromBeta β = (Complex.arg β : ℂ) := by
    rw [spheroidThetaFromBeta_def, hnorm1, Real.log_one]; simp
  rw [hθ_real, polarSqDistComplex_ofReal (a := fun _ ↦ a₀) (c := fun _ ↦ c₀)
    (fun _ ↦ rfl) (fun _ ↦ rfl), Complex.ofReal_eq_zero, surfaceSqDist_eq_norm_sq,
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hp
  rw [axisymmetricSurfaceSet_spheroid ha₀ hc₀, mem_ofPred_eq] at hx; refine hx ?_
  rw [← hp, axisymmetricParam_apply_zero, axisymmetricParam_apply_one, axisymmetricParam_apply_two]
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha₀.ne'; have hc2 : c₀ ^ 2 ≠ 0 := pow_ne_zero 2 hc₀.ne'
  field_simp
  linear_combination Real.sin β.arg ^ 2 * Real.cos_sq_add_sin_sq φ + Real.sin_sq_add_cos_sq β.arg
/-- Nonvanishing of $\mathrm{Im}\,\vartheta_0(\beta)$ for every quartic root off the spheroid. -/
theorem spheroidThetaFromBeta_im_ne_zero {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ axisymmetricSurfaceSet (fun _ ↦ a₀) (fun _ ↦ c₀)) (φ : ℝ) {β : ℂ}
    (hroot : spheroidBetaQuartic a₀ c₀ x φ β = 0) : (spheroidThetaFromBeta β).im ≠ 0 := by
  have hβ0 : β ≠ 0 := fun h0 ↦ spheroidBetaQuartic_zero_ne_zero ha₀ hc₀ hne x φ (h0 ▸ hroot)
  rw [spheroidThetaFromBeta_im, neg_ne_zero]
  exact Real.log_ne_zero_of_pos_of_ne_one (norm_pos_iff.mpr hβ0)
    (norm_ne_one_of_spheroidBetaQuartic_eq_zero ha₀ hc₀ hne hx φ hroot)
/-- For $a_0, c_0 > 0$ with $a_0 \ne c_0$, `spheroidBetaQuarticPoly` has exact degree $4$. -/
theorem natDegree_spheroidBetaQuarticPoly (x : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    (spheroidBetaQuarticPoly a₀ c₀ x φ).natDegree = 4 := by
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
  · rw [spheroidBetaQuarticPoly_def]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (Polynomial.natDegree_mul_le.trans
      (by simp)))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
      ((Polynomial.natDegree_C_mul_X_pow_le _ 2).trans (by omega)))
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_C_mul_X_pow_le _ 4)
      ((Polynomial.natDegree_C_mul_X_pow_le _ 3).trans (by omega)))
  · have hc4 : (spheroidBetaQuarticPoly a₀ c₀ x φ).coeff 4 =
        ((spheroidDelta a₀ c₀ / 4 : ℝ) : ℂ) := by
      rw [spheroidBetaQuarticPoly_def]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    rw [hc4]
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero (spheroidDelta_ne_zero ha₀ hc₀ hne) (by norm_num))
/-- Existence of a quartic root $\beta$ giving a complex polar root with positive imaginary part
minimizing $|\mathrm{Im}\,\vartheta_0|$ over all four quartic roots. -/
theorem exists_spheroidPolarRoot_pos_im_min {x : EuclideanSpace ℝ (Fin 3)} (hρ : 0 < cylRadius x)
    (hx : x ∉ axisymmetricSurfaceSet (fun _ ↦ a₀) (fun _ ↦ c₀)) {φ : ℝ}
    (hφ : x 2 = 0 → ∀ p : ℤ, φ - atan2Real (x 1) (x 0) ≠ Real.pi / 2 + p * Real.pi) :
    spheroidTau a₀ c₀ x φ ≠ 0 ∧
      ∃ β : ℂ, spheroidBetaQuartic a₀ c₀ x φ β = 0 ∧
        polarSqDistComplex (fun _ ↦ (a₀ : ℂ)) (fun _ ↦ (c₀ : ℂ)) φ x
          (spheroidThetaFromBeta β) = 0 ∧
        0 < (spheroidThetaFromBeta β).im ∧
        ∀ β' : ℂ, spheroidBetaQuartic a₀ c₀ x φ β' = 0 →
          |(spheroidThetaFromBeta β).im| ≤ |(spheroidThetaFromBeta β').im| := by
  refine ⟨spheroidTau_ne_zero ha₀ hc₀ hρ hφ, ?_⟩
  let P := spheroidBetaQuarticPoly a₀ c₀ x φ
  have hdeg4 := natDegree_spheroidBetaQuarticPoly ha₀ hc₀ hne x φ
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [P, h0] at hdeg4
  obtain ⟨r₀, hr₀⟩ := Complex.exists_root (f := P)
    (by rw [Polynomial.degree_eq_natDegree hP0, hdeg4]; decide)
  let S : Finset ℂ := P.roots.toFinset
  have hS_mem : ∀ z : ℂ, z ∈ S ↔ spheroidBetaQuartic a₀ c₀ x φ z = 0 := fun z ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def,
      eval_spheroidBetaQuarticPoly]
  obtain ⟨β₀, hβ₀_S, hβ₀_min⟩ := S.exists_min_image (fun z ↦ |(spheroidThetaFromBeta z).im|)
    ⟨r₀, (hS_mem r₀).mpr (by simpa [P] using hr₀)⟩
  have hβ₀_root : spheroidBetaQuartic a₀ c₀ x φ β₀ = 0 := (hS_mem β₀).mp hβ₀_S
  rcases lt_or_gt_of_ne (spheroidThetaFromBeta_im_ne_zero ha₀ hc₀ hne hx φ hβ₀_root) with
    him_neg | him_pos
  · let β₁ := (starRingEnd ℂ β₀)⁻¹
    have hβ₀_ne : β₀ ≠ 0 := fun h0 ↦
      spheroidBetaQuartic_zero_ne_zero ha₀ hc₀ hne x φ (h0 ▸ hβ₀_root)
    have hβ₁_root := spheroidBetaQuartic_inv_conj ha₀ hc₀ hne x φ hβ₀_root
    have him₁ : (spheroidThetaFromBeta β₁).im = -(spheroidThetaFromBeta β₀).im := by
      rw [spheroidThetaFromBeta_inv_conj hβ₀_ne, Complex.conj_im]
    refine ⟨β₁, hβ₁_root,
      polarSqDistComplex_spheroid_spheroidThetaFromBeta ha₀ hc₀ hne x φ hβ₁_root,
      by linarith, fun β' hβ' ↦ ?_⟩
    rw [him₁, abs_neg]; exact hβ₀_min β' ((hS_mem β').mpr hβ')
  · exact ⟨β₀, hβ₀_root,
      polarSqDistComplex_spheroid_spheroidThetaFromBeta ha₀ hc₀ hne x φ hβ₀_root,
      him_pos, fun β' hβ' ↦ hβ₀_min β' ((hS_mem β').mpr hβ')⟩
end SpheroidRoots

end Papers.arxiv_2609_11778
end
