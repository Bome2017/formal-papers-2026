module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrice Koehl, Stephan Tillmann, "An
   Edge-Based Formulation for the Exact Computation of High-Order Zernike Moments of 2D Shapes
   and Images", arXiv:2607.11158, https://arxiv.org/abs/2607.11158. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11158.RadialPrimitives
public import PaperLib.Analysis.OrthogonalPolynomials.Zernike.DiskBasis
public import PaperLib.NumericalAnalysis.Quadrature.ClenshawCurtis.BanachQuadrature
public import TauCeti.Analysis.Green.Polygonal.Green
public import TauCeti.Analysis.Green.Jordan

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Trace

/-!
# Edge Parameterization, Polynomial Integrands, and Green's Theorem Reduction

This module formalizes the Cartesian edge parameterization, the polynomial structure and exact
degree bound of the 1D Zernike edge integrand, its exact evaluation by Clenshaw–Curtis quadrature,
and the global singularity-free Green's theorem reduction of 2D Zernike moments from planar domains
to oriented polygonal contours and multi-contour shapes with holes from `arXiv:2607.11158v1`.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_11158.edgePoint`: affine parameterization
  $P(t) = \frac{1-t}{2} A + \frac{1+t}{2} B$ of a directed segment $(A, B)$ on $[-1, 1]$.
* `Papers.arxiv_2607_11158.signedTriangleArea`: signed area
  $C = \frac{1}{2}(x_A y_B - y_A x_B)$ of the oriented origin triangle $(0, A, B)$, with angular
  rate identity `hasDerivAt_arg_edgePoint`.
* `Papers.arxiv_2607_11158.edgeIntegrandPoly` and
  `Papers.arxiv_2607_11158.edgeIntegrandPolar`: algebraic polynomial $A_n^m(X) \in \mathbb{C}[X]$
  and polar formula $C Q_n^m(|P(t)|) e^{-i m \arg P(t)} / |P(t)|^2$, proved unconditionally equal
  for all $t \in \mathbb{R}$ (`eval_edgeIntegrandPoly_eq_polar`) and of degree at most $n$
  (`natDegree_edgeIntegrandPoly_le`).
* `Papers.arxiv_2607_11158.edgeContribution`: normalized oriented 1D edge integral over $[-1, 1]$,
  evaluated without quadrature error by Clenshaw–Curtis quadrature for $N_c \ge n$
  (`edgeContribution_eq_clenshawCurtis`).
* `Papers.arxiv_2607_11158.zernikeGreenField`, `Papers.arxiv_2607_11158.zernikeGreenFormP`,
  `Papers.arxiv_2607_11158.zernikeGreenFormQ`: smooth global planar 1-form coefficients whose
  complex curl equals $\overline{Z_n^m(z)}$ everywhere on $\mathbb{C}$ (`curl_zernikeGreenForm_eq`)
  and whose radial line integrals from the origin vanish identically.
* `Papers.arxiv_2607_11158.edgeContribution_eq_triangle_integral`,
  `Papers.arxiv_2607_11158.sum_edgeContribution_eq_windingWeight_integral`,
  `Papers.arxiv_2607_11158.sum_edgeContribution_eq_zernikeMoment_jordan`, and
  `Papers.arxiv_2607_11158.sum_weighted_edgeContribution_eq_integral`: exact Green's theorem
  identities for arbitrary origin triangles, closed polygons, Jordan polygons in the unit disk, and
  weighted multi-contour domains (including shapes with holes).

## Source correspondence (`Zernike2D.tex`)

* Lines 331–347 (`eqn:omegaD`, `eqn:omegaT`, `eq:area`): `signedTriangleArea`,
  `signedTriangleArea_eq_half_triangleDet`, `edgeContribution_eq_triangle_integral`,
  `sum_edgeContribution_eq_zernikeMoment_jordan`.
* Lines 424–442 (`eq:xy`, angular differential $d\theta = (C / r(t)^2)\,dt$):
  `edgePoint`, `edgePoint_cross_deriv`, `hasDerivAt_arg_edgePoint`.
* Lines 444–505 (`eq:Anm`, Proposition 2, Clenshaw–Curtis exactness):
  `edgeIntegrandPoly`, `edgeIntegrandPolar`, `eval_edgeIntegrandPoly_eq_polar`,
  `natDegree_edgeIntegrandPoly_le`, `edgeContribution`, `edgeContribution_eq_clenshawCurtis`.
  Note that `edgeContribution` already incorporates the signed factor $C = A(\sigma_{AB})$ inside
  $A_n^m(t)$, so multiplying again by $\epsilon_{AB} = \mathrm{sign}(A(\sigma_{AB}))$ in displays
  (11) and Algorithm 1 rectifies clockwise triangles instead of negating them; the exact signed
  identity is `edgeContribution_eq_triangle_integral`.
-/

public section

namespace Papers.arxiv_2607_11158

open Finset Polynomial MeasureTheory Set TauCeti TauCeti.Green
open scoped ContDiff

/-! ### Section 1: Cartesian Edge Parameterization and Angular Differential -/

/-- Linear parameterization $P(t) = \frac{1 - t}{2} A + \frac{1 + t}{2} B$ of a directed planar
edge $(A, B)$ over $t \in [-1, 1]$. -/
@[expose]
noncomputable def edgePoint (A B : ℂ) (t : ℝ) : ℂ :=
  ((1 - t) / 2 : ℝ) • A + ((1 + t) / 2 : ℝ) • B

/-- Unapplied definitional expansion of `edgePoint`. -/
theorem edgePoint_def (A B : ℂ) :
    edgePoint A B = fun t : ℝ ↦ ((1 - t) / 2 : ℝ) • A + ((1 + t) / 2 : ℝ) • B :=
  rfl

/-- Pointwise evaluation of `edgePoint`. -/
@[simp, grind =]
theorem edgePoint_apply (A B : ℂ) (t : ℝ) :
    edgePoint A B t = ((1 - t) / 2 : ℝ) • A + ((1 + t) / 2 : ℝ) • B :=
  rfl

/-- Left endpoint identity $P(-1) = A$. -/
@[grind =]
theorem edgePoint_neg_one (A B : ℂ) : edgePoint A B (-1) = A := by
  rw [edgePoint_apply]
  norm_num

/-- Right endpoint identity $P(1) = B$. -/
@[grind =]
theorem edgePoint_one (A B : ℂ) : edgePoint A B 1 = B := by
  rw [edgePoint_apply]
  norm_num

/-- Midpoint identity $P(0) = \frac{1}{2}(A + B)$. -/
theorem edgePoint_zero (A B : ℂ) : edgePoint A B 0 = (2 : ℝ)⁻¹ • (A + B) := by
  rw [edgePoint_apply, smul_add]
  norm_num [div_eq_inv_mul]

/-- Reversing the edge orientation reflects the parameter $t \mapsto -t$. -/
theorem edgePoint_swap (A B : ℂ) (t : ℝ) : edgePoint B A (-t) = edgePoint A B t := by
  rw [edgePoint_apply, edgePoint_apply, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

/-- Degenerate edge identity $P(t) = A$ when $B = A$. -/
theorem edgePoint_self (A : ℂ) (t : ℝ) : edgePoint A A t = A := by
  rw [edgePoint_apply, ← add_smul]
  have h : (1 - t) / 2 + (1 + t) / 2 = 1 := by ring
  rw [h, one_smul]

/-- Bridge between `edgePoint` on $[-1, 1]$ and `AffineMap.lineMap` on $[0, 1]$. -/
theorem edgePoint_eq_lineMap (A B : ℂ) (t : ℝ) :
    edgePoint A B t = AffineMap.lineMap A B ((t + 1) / 2) := by
  rw [edgePoint_apply, AffineMap.lineMap_apply_module]
  have h : 1 - (t + 1) / 2 = (1 - t) / 2 := by ring
  rw [h, add_comm (t : ℝ) 1]

/-- Real coordinate $x(t) = \frac{(1 - t) x_A + (1 + t) x_B}{2}$ of `edgePoint`. -/
theorem edgePoint_re (A B : ℂ) (t : ℝ) :
    (edgePoint A B t).re = ((1 - t) * A.re + (1 + t) * B.re) / 2 := by
  simp only [edgePoint_apply, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Imaginary coordinate $y(t) = \frac{(1 - t) y_A + (1 + t) y_B}{2}$ of `edgePoint`. -/
theorem edgePoint_im (A B : ℂ) (t : ℝ) :
    (edgePoint A B t).im = ((1 - t) * A.im + (1 + t) * B.im) / 2 := by
  simp only [edgePoint_apply, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  ring

/-- Exact real derivative $P'(t) = \frac{1}{2}(B - A)$ of `edgePoint`. -/
theorem hasDerivAt_edgePoint (A B : ℂ) (t : ℝ) :
    HasDerivAt (edgePoint A B) ((2 : ℝ)⁻¹ • (B - A)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) / 2) (-(2 : ℝ)⁻¹) t := by
    simpa [neg_div, one_div] using ((hasDerivAt_id t).const_sub 1).div_const 2
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s) / 2) ((2 : ℝ)⁻¹) t := by
    simpa [one_div] using ((hasDerivAt_id t).const_add 1).div_const 2
  have hsum : HasDerivAt (edgePoint A B) ((-(2 : ℝ)⁻¹) • A + (2 : ℝ)⁻¹ • B) t :=
    (h1.smul_const A).add (h2.smul_const B)
  convert hsum using 1
  rw [smul_sub, neg_smul, sub_eq_neg_add]

/-- Pointwise `deriv` formula for `edgePoint`. -/
@[simp]
theorem deriv_edgePoint (A B : ℂ) (t : ℝ) :
    deriv (edgePoint A B) t = (2 : ℝ)⁻¹ • (B - A) :=
  (hasDerivAt_edgePoint A B t).deriv

/-- Signed area $A(\sigma_{AB}) = \frac{1}{2}(x_A y_B - y_A x_B)$ of the oriented triangle
$(0, A, B)$ spanned by the origin and the directed edge $(A, B)$. -/
@[expose]
noncomputable def signedTriangleArea (A B : ℂ) : ℝ :=
  (A.re * B.im - A.im * B.re) / 2

/-- Unapplied definitional expansion of `signedTriangleArea`. -/
theorem signedTriangleArea_def :
    signedTriangleArea = fun A B : ℂ ↦ (A.re * B.im - A.im * B.re) / 2 :=
  rfl

/-- Pointwise evaluation of `signedTriangleArea`. -/
@[simp, grind =]
theorem signedTriangleArea_apply (A B : ℂ) :
    signedTriangleArea A B = (A.re * B.im - A.im * B.re) / 2 :=
  rfl

/-- Identification of `signedTriangleArea A B` with half of `TauCeti.Green.triangleDet 0 A B`. -/
theorem signedTriangleArea_eq_half_triangleDet (A B : ℂ) :
    signedTriangleArea A B = triangleDet 0 A B / 2 := by
  simp [signedTriangleArea_apply, triangleDet_def]

/-- Swapping the edge endpoints negates `signedTriangleArea`. -/
@[grind =]
theorem signedTriangleArea_swap (A B : ℂ) :
    signedTriangleArea B A = -signedTriangleArea A B := by
  simp only [signedTriangleArea_apply]
  ring

/-- A degenerate edge $(A, A)$ spans zero signed triangle area with the origin. -/
@[grind =]
theorem signedTriangleArea_self (A : ℂ) : signedTriangleArea A A = 0 := by
  simp only [signedTriangleArea_apply]
  ring

/-- Signs of `signedTriangleArea A B` and `triangleDet 0 A B` coincide. -/
theorem sign_signedTriangleArea_eq_sign_triangleDet (A B : ℂ) :
    Real.sign (signedTriangleArea A B) = Real.sign (triangleDet 0 A B) := by
  rw [signedTriangleArea_eq_half_triangleDet]
  rcases lt_trichotomy (triangleDet 0 A B) 0 with hlt | heq | hgt
  · rw [Real.sign_of_neg (div_neg_of_neg_of_pos hlt two_pos), Real.sign_of_neg hlt]
  · simp [heq]
  · rw [Real.sign_of_pos (half_pos hgt), Real.sign_of_pos hgt]

/-- If the oriented triangle $(0, A, B)$ has nonzero signed area, then the affine line through
$A$ and $B$ avoids the origin for every $t \in \mathbb{R}$. -/
theorem edgePoint_ne_zero_of_signedTriangleArea_ne_zero {A B : ℂ}
    (hC : signedTriangleArea A B ≠ 0) (t : ℝ) :
    edgePoint A B t ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  rw [edgePoint_re, Complex.zero_re] at hre
  rw [edgePoint_im, Complex.zero_im] at him
  apply hC
  rw [signedTriangleArea_apply]
  have hdet : A.re * B.im - A.im * B.re = 0 := by
    have hcomb : 2 * (A.re * B.im - A.im * B.re) = 0 := by
      linear_combination (2 * B.im - 2 * A.im) * hre + (2 * A.re - 2 * B.re) * him
    linarith
  simp [hdet]

/-- Cross-product velocity identity $x(t) y'(t) - y(t) x'(t) = C$ along `edgePoint`. -/
theorem edgePoint_cross_deriv (A B : ℂ) (t : ℝ) :
    (edgePoint A B t).re * (deriv (edgePoint A B) t).im -
      (edgePoint A B t).im * (deriv (edgePoint A B) t).re =
        signedTriangleArea A B := by
  rw [deriv_edgePoint, edgePoint_re, edgePoint_im, signedTriangleArea_apply]
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, sub_zero, add_zero]
  ring

/-- Angular derivative identity $\frac{d}{dt}\arg(P(t)) = \frac{C}{|P(t)|^2}$ at every parameter
$t$ where $P(t)$ lies in the slit plane $\mathbb{C} \setminus (-\infty, 0]$. -/
theorem hasDerivAt_arg_edgePoint {A B : ℂ} {t : ℝ}
    (ht : edgePoint A B t ∈ Complex.slitPlane) :
    HasDerivAt (fun s : ℝ ↦ Complex.arg (edgePoint A B s))
      (signedTriangleArea A B / Complex.normSq (edgePoint A B t)) t := by
  have hlog : HasDerivAt (fun s : ℝ ↦ Complex.log (edgePoint A B s))
      (((2 : ℝ)⁻¹ • (B - A)) * (edgePoint A B t)⁻¹) t := by
    simpa only [Function.comp_def, smul_eq_mul] using
      (Complex.hasDerivAt_log ht).scomp t (hasDerivAt_edgePoint A B t)
  have him : HasDerivAt (fun s : ℝ ↦ (Complex.log (edgePoint A B s)).im)
      (Complex.imCLM (((2 : ℝ)⁻¹ • (B - A)) * (edgePoint A B t)⁻¹)) t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
  simp only [Complex.log_im] at him
  convert him using 1
  have hcross := edgePoint_cross_deriv A B t
  rw [deriv_edgePoint] at hcross
  rw [← hcross, Complex.imCLM_apply, mul_comm _ (edgePoint A B t)⁻¹, inv_mul_eq_div,
    Complex.div_im]
  ring

/-! ### Section 2: Polynomial Edge Integrand $A_n^m(t)$, Proposition 2, and Quadrature -/

/-- Linear parameterization polynomial $\frac{A+B}{2} + \frac{B-A}{2} X \in \mathbb{C}[X]$
representing $P(t)$ along $(A, B)$. -/
@[expose]
noncomputable def edgePoly (A B : ℂ) : ℂ[X] :=
  C ((2 : ℝ)⁻¹ • (A + B)) + C ((2 : ℝ)⁻¹ • (B - A)) * X

/-- Unapplied definitional expansion of `edgePoly`. -/
theorem edgePoly_def (A B : ℂ) :
    edgePoly A B = C ((2 : ℝ)⁻¹ • (A + B)) + C ((2 : ℝ)⁻¹ • (B - A)) * X :=
  rfl

/-- Evaluation of `edgePoly A B` at real parameter `(t : ℂ)` equals `edgePoint A B t`. -/
@[simp]
theorem eval_edgePoly (A B : ℂ) (t : ℝ) :
    (edgePoly A B).eval (t : ℂ) = edgePoint A B t := by
  simp only [edgePoly_def, eval_add, eval_C, eval_mul, eval_X, edgePoint_apply,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_inv]
  ring

/-- Degree bound $\deg(\mathrm{edgePoly}(A, B)) \le 1$. -/
theorem natDegree_edgePoly_le (A B : ℂ) :
    (edgePoly A B).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans ?_
  simp only [natDegree_C, zero_le, max_eq_right]
  exact (natDegree_C_mul_le _ X).trans natDegree_X_le

/-- Quadratic polynomial $r(t)^2 = |P(t)|^2 = P(t)\overline{P(t)} \in \mathbb{C}[X]$ along
the directed edge $(A, B)$. -/
@[expose]
noncomputable def edgeSqPoly (A B : ℂ) : ℂ[X] :=
  edgePoly A B * edgePoly (starRingEnd ℂ A) (starRingEnd ℂ B)

/-- Unapplied definitional expansion of `edgeSqPoly`. -/
theorem edgeSqPoly_def (A B : ℂ) :
    edgeSqPoly A B = edgePoly A B * edgePoly (starRingEnd ℂ A) (starRingEnd ℂ B) :=
  rfl

private lemma edgePoint_conj (A B : ℂ) (t : ℝ) :
    edgePoint (starRingEnd ℂ A) (starRingEnd ℂ B) t = starRingEnd ℂ (edgePoint A B t) := by
  simp only [edgePoint_apply, map_add, Complex.real_smul, map_mul, Complex.conj_ofReal]

/-- Evaluation of `edgeSqPoly A B` at real `(t : ℂ)` equals
`(Complex.normSq (edgePoint A B t) : ℂ)`. -/
@[simp]
theorem eval_edgeSqPoly (A B : ℂ) (t : ℝ) :
    (edgeSqPoly A B).eval (t : ℂ) = (Complex.normSq (edgePoint A B t) : ℂ) := by
  rw [edgeSqPoly_def, eval_mul, eval_edgePoly, eval_edgePoly, edgePoint_conj, Complex.mul_conj]

/-- Degree bound $\deg(\mathrm{edgeSqPoly}(A, B)) \le 2$. -/
theorem natDegree_edgeSqPoly_le (A B : ℂ) :
    (edgeSqPoly A B).natDegree ≤ 2 :=
  (natDegree_mul_le).trans (add_le_add (natDegree_edgePoly_le _ _) (natDegree_edgePoly_le _ _))

/-- Azimuthal polynomial factor in $\mathbb{C}[X]$ representing $(x(t) - i y(t))^m$ for $m \ge 0$
and $(x(t) + i y(t))^{|m|}$ for $m < 0$. -/
@[expose]
noncomputable def edgeAzimuthPoly (A B : ℂ) (m : ℤ) : ℂ[X] :=
  if 0 ≤ m then (edgePoly (starRingEnd ℂ A) (starRingEnd ℂ B)) ^ m.natAbs
  else (edgePoly A B) ^ m.natAbs

/-- Unapplied definitional expansion of `edgeAzimuthPoly`. -/
theorem edgeAzimuthPoly_def (A B : ℂ) (m : ℤ) :
    edgeAzimuthPoly A B m =
      if 0 ≤ m then (edgePoly (starRingEnd ℂ A) (starRingEnd ℂ B)) ^ m.natAbs
      else (edgePoly A B) ^ m.natAbs :=
  rfl

/-- Evaluation of `edgeAzimuthPoly A B m` at real `(t : ℂ)`. -/
@[simp]
theorem eval_edgeAzimuthPoly (A B : ℂ) (m : ℤ) (t : ℝ) :
    (edgeAzimuthPoly A B m).eval (t : ℂ) =
      if 0 ≤ m then (starRingEnd ℂ (edgePoint A B t)) ^ m.natAbs
      else (edgePoint A B t) ^ m.natAbs := by
  rw [edgeAzimuthPoly_def]
  split_ifs <;> simp only [eval_pow, eval_edgePoly, edgePoint_conj]

/-- Degree bound $\deg(\mathrm{edgeAzimuthPoly}(A, B, m)) \le |m|$. -/
theorem natDegree_edgeAzimuthPoly_le (A B : ℂ) (m : ℤ) :
    (edgeAzimuthPoly A B m).natDegree ≤ m.natAbs := by
  rw [edgeAzimuthPoly_def]
  split_ifs
  · exact (natDegree_pow_le).trans
      (by simpa using Nat.mul_le_mul_left m.natAbs (natDegree_edgePoly_le _ _))
  · exact (natDegree_pow_le).trans
      (by simpa using Nat.mul_le_mul_left m.natAbs (natDegree_edgePoly_le _ _))

/-- Algebraic polynomial edge integrand $A_n^m(X) \in \mathbb{C}[X]$ obtained from the
radial-square factorization $Q_n^m(r) = r^{|m|+2} V_n^{|m|}(r^2)$. -/
@[expose]
noncomputable def edgeIntegrandPoly (n : ℕ) (m : ℤ) (A B : ℂ) : ℂ[X] :=
  C (signedTriangleArea A B : ℂ) *
    ((radialPrimitiveSqPart n m).map (algebraMap ℝ ℂ)).comp (edgeSqPoly A B) *
    edgeAzimuthPoly A B m

/-- Unapplied definitional expansion of `edgeIntegrandPoly`. -/
theorem edgeIntegrandPoly_def (n : ℕ) (m : ℤ) (A B : ℂ) :
    edgeIntegrandPoly n m A B =
      C (signedTriangleArea A B : ℂ) *
        ((radialPrimitiveSqPart n m).map (algebraMap ℝ ℂ)).comp (edgeSqPoly A B) *
        edgeAzimuthPoly A B m :=
  rfl

/-- Vanishing of `edgeIntegrandPoly` outside the admissible Zernike index regime. -/
theorem edgeIntegrandPoly_of_not_admissible {n : ℕ} {m : ℤ}
    (h : ¬ Zernike.Admissible n m) (A B : ℂ) :
    edgeIntegrandPoly n m A B = 0 := by
  rw [edgeIntegrandPoly_def,
    radialPrimitiveSqPart_of_not_valid (mt (Zernike.admissible_iff n m).mpr h)]
  simp

/-- Degenerate edge $(A, A)$ yields zero polynomial edge integrand. -/
@[simp]
theorem edgeIntegrandPoly_self (n : ℕ) (m : ℤ) (A : ℂ) :
    edgeIntegrandPoly n m A A = 0 := by
  rw [edgeIntegrandPoly_def, signedTriangleArea_self]
  simp

/-- Guarded polar representation of the 1D edge integrand
$C \frac{Q_n^m(|P(t)|)}{|P(t)|^2} e^{-i m \arg P(t)}$, vanishing at $P(t) = 0$. -/
@[expose]
noncomputable def edgeIntegrandPolar (n : ℕ) (m : ℤ) (A B : ℂ) (t : ℝ) : ℂ :=
  if edgePoint A B t = 0 then 0
  else ((signedTriangleArea A B *
    ((radialPrimitiveQ n m).eval ‖edgePoint A B t‖ /
      Complex.normSq (edgePoint A B t)) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * m * Complex.arg (edgePoint A B t))

/-- Unapplied definitional expansion of `edgeIntegrandPolar`. -/
theorem edgeIntegrandPolar_def (n : ℕ) (m : ℤ) (A B : ℂ) :
    edgeIntegrandPolar n m A B = fun t : ℝ ↦
      if edgePoint A B t = 0 then 0
      else ((signedTriangleArea A B *
        ((radialPrimitiveQ n m).eval ‖edgePoint A B t‖ /
          Complex.normSq (edgePoint A B t)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * m * Complex.arg (edgePoint A B t)) :=
  rfl

private lemma norm_pow_mul_exp_neg_I_mul_arg (m : ℤ) (z : ℂ) :
    ((‖z‖ ^ m.natAbs : ℝ) : ℂ) * Complex.exp (-Complex.I * m * Complex.arg z) =
      if 0 ≤ m then (starRingEnd ℂ z) ^ m.natAbs else z ^ m.natAbs := by
  have hpolar : (‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I) = z :=
    Complex.norm_mul_exp_arg_mul_I z
  by_cases hm : 0 ≤ m
  · simp only [hm, ↓reduceIte]
    have hconj := congrArg (starRingEnd ℂ) hpolar
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I] at hconj
    have hpow := congrArg (fun w : ℂ ↦ w ^ m.natAbs) hconj.symm
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul] at hpow
    have hmcast : ((m.natAbs : ℕ) : ℂ) = (m : ℂ) :=
      congrArg (Int.cast : ℤ → ℂ) (Int.natAbs_of_nonneg hm)
    rw [hpow, hmcast]
    congr 1
    ring_nf
  · simp only [hm, ↓reduceIte]
    have hpow := congrArg (fun w : ℂ ↦ w ^ m.natAbs) hpolar.symm
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul] at hpow
    have hmcast : -((m.natAbs : ℕ) : ℂ) = (m : ℂ) := by
      have h1 : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hm)
      exact_mod_cast (show -((m.natAbs : ℕ) : ℤ) = m by omega)
    rw [hpow]
    congr 1
    calc Complex.exp (-Complex.I * (m : ℂ) * (Complex.arg z : ℂ))
        = Complex.exp (-Complex.I * (-((m.natAbs : ℕ) : ℂ)) * (Complex.arg z : ℂ)) := by
            rw [hmcast]
      _ = Complex.exp ((m.natAbs : ℂ) * ((Complex.arg z : ℂ) * Complex.I)) := by ring_nf

/-- Unconditional agreement between the polynomial edge integrand `edgeIntegrandPoly` and the
guarded polar formula `edgeIntegrandPolar` for all `t : ℝ`. -/
theorem eval_edgeIntegrandPoly_eq_polar (n : ℕ) (m : ℤ) (A B : ℂ) (t : ℝ) :
    (edgeIntegrandPoly n m A B).eval (t : ℂ) = edgeIntegrandPolar n m A B t := by
  by_cases hp : edgePoint A B t = 0
  · simp only [edgeIntegrandPolar, hp, ↓reduceIte]
    have hC : signedTriangleArea A B = 0 := by
      by_contra hne
      exact edgePoint_ne_zero_of_signedTriangleArea_ne_zero hne t hp
    rw [edgeIntegrandPoly_def, hC]
    simp
  · simp only [edgeIntegrandPolar, hp, ↓reduceIte]
    set z := edgePoint A B t
    have hnsq_ne : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hp).ne'
    have hnsq_eq : ‖z‖ ^ 2 = Complex.normSq z := (Complex.normSq_eq_norm_sq z).symm
    have hQ : (radialPrimitiveQ n m).eval ‖z‖ / Complex.normSq z =
        ‖z‖ ^ m.natAbs * (radialPrimitiveSqPart n m).eval (Complex.normSq z) := by
      rw [eval_radialPrimitiveQ_eq_pow_mul_sqPart, pow_add, hnsq_eq, mul_assoc,
        mul_comm (Complex.normSq z), ← mul_assoc, mul_div_cancel_right₀ _ hnsq_ne]
    have hmap : ((radialPrimitiveSqPart n m).map (algebraMap ℝ ℂ)).eval (Complex.normSq z : ℂ) =
        (((radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ) := by
      rw [Polynomial.eval_map_algebraMap, ← Complex.coe_algebraMap,
        Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, Complex.coe_algebraMap]
    rw [edgeIntegrandPoly_def, eval_mul, eval_mul, eval_C, eval_comp, eval_edgeSqPoly,
      eval_edgeAzimuthPoly, hmap, hQ, ← norm_pow_mul_exp_neg_I_mul_arg m z]
    simp only [Complex.ofReal_mul]
    ring

/-- **Proposition 2**: the polynomial edge integrand `edgeIntegrandPoly n m A B` has degree at
most $n$ for all $n \in \mathbb{N}$, $m \in \mathbb{Z}$, and $A, B \in \mathbb{C}$. -/
theorem natDegree_edgeIntegrandPoly_le (n : ℕ) (m : ℤ) (A B : ℂ) :
    (edgeIntegrandPoly n m A B).natDegree ≤ n := by
  by_cases hv : Zernike.Admissible n m
  · have hm : m.natAbs ≤ n := hv.1
    have hsq_deg : ((radialPrimitiveSqPart n m).map (algebraMap ℝ ℂ)).natDegree ≤
        (n - m.natAbs) / 2 :=
      (natDegree_map_le).trans (natDegree_radialPrimitiveSqPart_le n m)
    have hcomp_deg :
        (((radialPrimitiveSqPart n m).map (algebraMap ℝ ℂ)).comp (edgeSqPoly A B)).natDegree ≤
          n - m.natAbs :=
      natDegree_comp_le.trans ((Nat.mul_le_mul hsq_deg (natDegree_edgeSqPoly_le A B)).trans
        (Nat.div_mul_le_self _ 2))
    calc (edgeIntegrandPoly n m A B).natDegree
        ≤ (C (signedTriangleArea A B : ℂ) *
            ((radialPrimitiveSqPart n m).map (algebraMap ℝ ℂ)).comp (edgeSqPoly A B)).natDegree +
            (edgeAzimuthPoly A B m).natDegree := natDegree_mul_le
      _ ≤ (C (signedTriangleArea A B : ℂ)).natDegree +
            (((radialPrimitiveSqPart n m).map (algebraMap ℝ ℂ)).comp (edgeSqPoly A B)).natDegree +
            (edgeAzimuthPoly A B m).natDegree :=
          Nat.add_le_add_right natDegree_mul_le _
      _ ≤ 0 + (n - m.natAbs) + m.natAbs := by
          simp only [natDegree_C]
          exact Nat.add_le_add (Nat.add_le_add_left hcomp_deg 0)
            (natDegree_edgeAzimuthPoly_le A B m)
      _ = n := by omega
  · rw [edgeIntegrandPoly_of_not_admissible hv]
    simp

/-- Normalized oriented 1D edge contribution
$Z_n^m(A, B) = \sqrt{\frac{n+1}{\pi}} \int_{-1}^1 A_n^m(t)\,dt$ of a directed edge $(A, B)$. -/
@[expose]
noncomputable def edgeContribution (n : ℕ) (m : ℤ) (A B : ℂ) : ℂ :=
  ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
    ∫ t in (-1 : ℝ)..1, (edgeIntegrandPoly n m A B).eval (t : ℂ)

/-- Unapplied definitional expansion of `edgeContribution`. -/
theorem edgeContribution_def (n : ℕ) (m : ℤ) (A B : ℂ) :
    edgeContribution n m A B =
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        ∫ t in (-1 : ℝ)..1, (edgeIntegrandPoly n m A B).eval (t : ℂ) :=
  rfl

/-- Reversing the edge orientation negates `edgeContribution`. -/
theorem edgeContribution_swap (n : ℕ) (m : ℤ) (A B : ℂ) :
    edgeContribution n m B A = -edgeContribution n m A B := by
  have heval : ∀ t : ℝ,
      (edgeIntegrandPoly n m B A).eval (t : ℂ) =
        -(edgeIntegrandPoly n m A B).eval ((-t : ℝ) : ℂ) := by
    intro t
    have hpt : edgePoint B A t = edgePoint A B (-t) := by
      simpa using edgePoint_swap A B (-t)
    rw [edgeIntegrandPoly_def, edgeIntegrandPoly_def, eval_mul, eval_mul, eval_C,
      eval_comp, eval_edgeSqPoly, eval_edgeAzimuthPoly, eval_mul, eval_mul, eval_C,
      eval_comp, eval_edgeSqPoly, eval_edgeAzimuthPoly, signedTriangleArea_swap,
      Complex.ofReal_neg, hpt]
    ring
  rw [edgeContribution_def, edgeContribution_def]
  simp_rw [heval]
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_neg (fun t : ℝ ↦ (edgeIntegrandPoly n m A B).eval (t : ℂ))]
  norm_num

/-- A degenerate edge $(A, A)$ has zero Zernike moment contribution. -/
@[simp]
theorem edgeContribution_self (n : ℕ) (m : ℤ) (A : ℂ) :
    edgeContribution n m A A = 0 := by
  simp [edgeContribution_def]

/-- Vanishing of `edgeContribution` outside the admissible Zernike index regime. -/
theorem edgeContribution_of_not_admissible {n : ℕ} {m : ℤ}
    (h : ¬ Zernike.Admissible n m) (A B : ℂ) :
    edgeContribution n m A B = 0 := by
  simp [edgeContribution_def, edgeIntegrandPoly_of_not_admissible h]

/-- **Exact Clenshaw–Curtis evaluation**: for every $N_c \ge n$, the $(N_c + 1)$-point
Clenshaw–Curtis quadrature rule evaluates `edgeContribution n m A B` with zero truncation error. -/
theorem edgeContribution_eq_clenshawCurtis {n N_c : ℕ} (hN : n ≤ N_c) (m : ℤ) (A B : ℂ) :
    edgeContribution n m A B =
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        Polynomial.Chebyshev.clenshawCurtisQuadratureE N_c
          (fun t : ℝ ↦ (edgeIntegrandPoly n m A B).eval (t : ℂ)) := by
  have hcc := Polynomial.Chebyshev.clenshawCurtisQuadratureE_eq_integral_poly N_c
    ((natDegree_edgeIntegrandPoly_le n m A B).trans hN) (p := edgeIntegrandPoly n m A B)
  simp only [Complex.coe_algebraMap] at hcc
  rw [edgeContribution_def, ← hcc]

/-! ### Section 3: Smooth Global Planar 1-Form and Green's Theorem Reduction -/

/-- Smooth global radial-azimuthal scalar field
$F_n^m(z) = 2\sqrt{\frac{n+1}{\pi}}\, V_n^{|m|}(|z|^2)\, \Phi_m(z)$ on $\mathbb{C}$ whose angular
1-form $\frac{1}{2} F_n^m(z)(x\,dy - y\,dx)$ has complex curl $\overline{Z_n^m(z)}$. -/
@[expose]
noncomputable def zernikeGreenField (n : ℕ) (m : ℤ) (z : ℂ) : ℂ :=
  ((2 * Real.sqrt (((n : ℝ) + 1) / Real.pi) *
      (radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ) *
    (if 0 ≤ m then (starRingEnd ℂ z) ^ m.natAbs else z ^ m.natAbs)

/-- Unapplied definitional expansion of `zernikeGreenField`. -/
theorem zernikeGreenField_def (n : ℕ) (m : ℤ) :
    zernikeGreenField n m = fun z : ℂ ↦
      ((2 * Real.sqrt (((n : ℝ) + 1) / Real.pi) *
          (radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ) *
        (if 0 ≤ m then (starRingEnd ℂ z) ^ m.natAbs else z ^ m.natAbs) :=
  rfl

/-- Pointwise evaluation formula for `zernikeGreenField`. -/
@[simp, grind =]
theorem zernikeGreenField_apply (n : ℕ) (m : ℤ) (z : ℂ) :
    zernikeGreenField n m z =
      ((2 * Real.sqrt (((n : ℝ) + 1) / Real.pi) *
          (radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ) *
        (if 0 ≤ m then (starRingEnd ℂ z) ^ m.natAbs else z ^ m.natAbs) :=
  rfl

/-- Real-part $dx$-coefficient $P_{\mathrm{re}}(z) = -\frac{1}{2} y\,\mathrm{Re}\,F_n^m(z)$
of the global Zernike primitive 1-form. -/
@[expose]
noncomputable def zernikeGreenFormP (n : ℕ) (m : ℤ) (z : ℂ) : ℝ :=
  -2⁻¹ * z.im * (zernikeGreenField n m z).re

/-- Unapplied definitional expansion of `zernikeGreenFormP`. -/
theorem zernikeGreenFormP_def (n : ℕ) (m : ℤ) :
    zernikeGreenFormP n m = fun z : ℂ ↦ -2⁻¹ * z.im * (zernikeGreenField n m z).re :=
  rfl

/-- Pointwise evaluation of `zernikeGreenFormP`. -/
@[simp, grind =]
theorem zernikeGreenFormP_apply (n : ℕ) (m : ℤ) (z : ℂ) :
    zernikeGreenFormP n m z = -2⁻¹ * z.im * (zernikeGreenField n m z).re :=
  rfl

/-- Real-part $dy$-coefficient $Q_{\mathrm{re}}(z) = \frac{1}{2} x\,\mathrm{Re}\,F_n^m(z)$
of the global Zernike primitive 1-form. -/
@[expose]
noncomputable def zernikeGreenFormQ (n : ℕ) (m : ℤ) (z : ℂ) : ℝ :=
  2⁻¹ * z.re * (zernikeGreenField n m z).re

/-- Unapplied definitional expansion of `zernikeGreenFormQ`. -/
theorem zernikeGreenFormQ_def (n : ℕ) (m : ℤ) :
    zernikeGreenFormQ n m = fun z : ℂ ↦ 2⁻¹ * z.re * (zernikeGreenField n m z).re :=
  rfl

/-- Pointwise evaluation of `zernikeGreenFormQ`. -/
@[simp, grind =]
theorem zernikeGreenFormQ_apply (n : ℕ) (m : ℤ) (z : ℂ) :
    zernikeGreenFormQ n m z = 2⁻¹ * z.re * (zernikeGreenField n m z).re :=
  rfl

/-- Imaginary-part $dx$-coefficient
$P_{\mathrm{im}}(z) = -\frac{1}{2} y\,\mathrm{Im}\,F_n^m(z)$ of the global Zernike primitive
1-form. -/
@[expose]
noncomputable def zernikeGreenFormPIm (n : ℕ) (m : ℤ) (z : ℂ) : ℝ :=
  -2⁻¹ * z.im * (zernikeGreenField n m z).im

/-- Unapplied definitional expansion of `zernikeGreenFormPIm`. -/
theorem zernikeGreenFormPIm_def (n : ℕ) (m : ℤ) :
    zernikeGreenFormPIm n m = fun z : ℂ ↦ -2⁻¹ * z.im * (zernikeGreenField n m z).im :=
  rfl

/-- Pointwise evaluation of `zernikeGreenFormPIm`. -/
@[simp, grind =]
theorem zernikeGreenFormPIm_apply (n : ℕ) (m : ℤ) (z : ℂ) :
    zernikeGreenFormPIm n m z = -2⁻¹ * z.im * (zernikeGreenField n m z).im :=
  rfl

/-- Imaginary-part $dy$-coefficient
$Q_{\mathrm{im}}(z) = \frac{1}{2} x\,\mathrm{Im}\,F_n^m(z)$ of the global Zernike primitive
1-form. -/
@[expose]
noncomputable def zernikeGreenFormQIm (n : ℕ) (m : ℤ) (z : ℂ) : ℝ :=
  2⁻¹ * z.re * (zernikeGreenField n m z).im

/-- Unapplied definitional expansion of `zernikeGreenFormQIm`. -/
theorem zernikeGreenFormQIm_def (n : ℕ) (m : ℤ) :
    zernikeGreenFormQIm n m = fun z : ℂ ↦ 2⁻¹ * z.re * (zernikeGreenField n m z).im :=
  rfl

/-- Pointwise evaluation of `zernikeGreenFormQIm`. -/
@[simp, grind =]
theorem zernikeGreenFormQIm_apply (n : ℕ) (m : ℤ) (z : ℂ) :
    zernikeGreenFormQIm n m z = 2⁻¹ * z.re * (zernikeGreenField n m z).im :=
  rfl

/-- Global $C^\infty$ smoothness of `zernikeGreenField n m` on $\mathbb{C}$. -/
theorem contDiff_zernikeGreenField (n : ℕ) (m : ℤ) :
    ContDiff ℝ ⊤ (zernikeGreenField n m) := by
  have hnormSq : ContDiff ℝ ⊤ (fun z : ℂ ↦ Complex.normSq z) := by
    have heq : (fun z : ℂ ↦ Complex.normSq z) =
        fun z : ℂ ↦ (Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2 := by
      ext z
      simp [Complex.normSq_apply, sq]
    rw [heq]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  have hrad : ContDiff ℝ ⊤
      (fun z : ℂ ↦
        (((radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ)) := by
    have heval : ContDiff ℝ ⊤ (fun x : ℝ ↦ (radialPrimitiveSqPart n m).eval x) := by
      simpa only [Polynomial.coe_aeval_eq_eval] using
        (radialPrimitiveSqPart n m).contDiff_aeval (𝕜 := ℝ) ⊤
    have hcoe : (fun z : ℂ ↦
          (((radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ)) =
        (RCLike.ofRealCLM (K := ℂ)) ∘
          ((fun x : ℝ ↦ (radialPrimitiveSqPart n m).eval x) ∘
            (fun z : ℂ ↦ Complex.normSq z)) := by
      ext z
      simp [RCLike.ofRealCLM_apply]
    rw [hcoe]
    exact (RCLike.ofRealCLM (K := ℂ)).contDiff.comp (heval.comp hnormSq)
  have haz : ContDiff ℝ ⊤
      (fun z : ℂ ↦ if 0 ≤ m then (starRingEnd ℂ z) ^ m.natAbs else z ^ m.natAbs) := by
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte]
      exact Complex.conjCLE.contDiff.pow m.natAbs
    · simp only [hm, ↓reduceIte]
      exact contDiff_id.pow m.natAbs
  have hfun : zernikeGreenField n m = fun z : ℂ ↦
      ((2 * Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        (((radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ) *
        (if 0 ≤ m then (starRingEnd ℂ z) ^ m.natAbs else z ^ m.natAbs) := by
    ext z
    simp [zernikeGreenField_apply, Complex.ofReal_mul]
  rw [hfun]
  exact (contDiff_const.mul hrad).mul haz

/-- Global $C^\infty$ smoothness of `zernikeGreenFormP n m` on $\mathbb{C}$. -/
theorem contDiff_zernikeGreenFormP (n : ℕ) (m : ℤ) :
    ContDiff ℝ ⊤ (zernikeGreenFormP n m) :=
  (contDiff_const.mul Complex.imCLM.contDiff).mul
    (Complex.reCLM.contDiff.comp (contDiff_zernikeGreenField n m))

/-- Global $C^\infty$ smoothness of `zernikeGreenFormQ n m` on $\mathbb{C}$. -/
theorem contDiff_zernikeGreenFormQ (n : ℕ) (m : ℤ) :
    ContDiff ℝ ⊤ (zernikeGreenFormQ n m) :=
  (contDiff_const.mul Complex.reCLM.contDiff).mul
    (Complex.reCLM.contDiff.comp (contDiff_zernikeGreenField n m))

/-- Global $C^\infty$ smoothness of `zernikeGreenFormPIm n m` on $\mathbb{C}$. -/
theorem contDiff_zernikeGreenFormPIm (n : ℕ) (m : ℤ) :
    ContDiff ℝ ⊤ (zernikeGreenFormPIm n m) :=
  (contDiff_const.mul Complex.imCLM.contDiff).mul
    (Complex.imCLM.contDiff.comp (contDiff_zernikeGreenField n m))

/-- Global $C^\infty$ smoothness of `zernikeGreenFormQIm n m` on $\mathbb{C}$. -/
theorem contDiff_zernikeGreenFormQIm (n : ℕ) (m : ℤ) :
    ContDiff ℝ ⊤ (zernikeGreenFormQIm n m) :=
  (contDiff_const.mul Complex.reCLM.contDiff).mul
    (Complex.imCLM.contDiff.comp (contDiff_zernikeGreenField n m))

private lemma eval_sqPart_differential_normSq (n : ℕ) (m : ℤ) (z : ℂ) :
    ((m.natAbs : ℝ) + 2) * (radialPrimitiveSqPart n m).eval (Complex.normSq z) +
      2 * Complex.normSq z * (radialPrimitiveSqPart n m).derivative.eval (Complex.normSq z) =
    (Zernike.radialSqPart ℝ n m).eval (Complex.normSq z) := by
  have hQ := congrArg Polynomial.derivative (radialPrimitiveQ_eq_X_pow_mul_sqPart n m)
  rw [derivative_radialPrimitiveQ, Zernike.radialPoly_eq_X_pow_mul_sqPart,
    derivative_mul, derivative_X_pow, derivative_comp, derivative_X_pow] at hQ
  set r : ℝ := Real.sqrt (Complex.normSq z)
  have hr2 : r ^ 2 = Complex.normSq z := Real.sq_sqrt (Complex.normSq_nonneg z)
  by_cases hr0 : r = 0
  · have hz0 : Complex.normSq z = 0 := by rw [← hr2, hr0]; norm_num
    rw [hz0]
    have hcoeff := congrArg (fun P : ℝ[X] ↦ P.coeff (m.natAbs + 1)) hQ
    have hlhs : (X * (X ^ m.natAbs * (Zernike.radialSqPart ℝ n m).comp (X ^ 2))).coeff
        (m.natAbs + 1) = (Zernike.radialSqPart ℝ n m).eval 0 := by
      rw [← mul_assoc, ← pow_succ']
      nth_rw 2 [← zero_add (m.natAbs + 1)]
      rw [coeff_X_pow_mul, coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X, sq, zero_mul]
    have hrhs1 : (C ((m.natAbs + 2 : ℕ) : ℝ) * X ^ (m.natAbs + 2 - 1) *
        (radialPrimitiveSqPart n m).comp (X ^ 2)).coeff (m.natAbs + 1) =
        ((m.natAbs : ℝ) + 2) * (radialPrimitiveSqPart n m).eval 0 := by
      rw [show m.natAbs + 2 - 1 = m.natAbs + 1 by omega, mul_comm (C _), mul_assoc]
      nth_rw 2 [← zero_add (m.natAbs + 1)]
      rw [coeff_X_pow_mul, coeff_C_mul, coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X,
        sq, zero_mul]
      push_cast
      ring
    have hrhs2 : (X ^ (m.natAbs + 2) *
        (C ((2 : ℕ) : ℝ) * X ^ (2 - 1) *
          (radialPrimitiveSqPart n m).derivative.comp (X ^ 2))).coeff (m.natAbs + 1) = 0 := by
      rw [coeff_X_pow_mul']
      simp [show ¬ m.natAbs + 2 ≤ m.natAbs + 1 by omega]
    rw [hlhs, coeff_add, hrhs1, hrhs2, add_zero] at hcoeff
    linarith
  · have heval := congrArg (Polynomial.eval r) hQ
    simp only [eval_mul, eval_add, eval_pow, eval_X, eval_comp, eval_C, Nat.cast_ofNat,
      show m.natAbs + 2 - 1 = m.natAbs + 1 by omega, show 2 - 1 = 1 by rfl, pow_one] at heval
    have hrpow : r ^ (m.natAbs + 1) ≠ 0 := pow_ne_zero _ hr0
    have hfac : r ^ (m.natAbs + 1) *
        ((Zernike.radialSqPart ℝ n m).eval (r ^ 2)) =
      r ^ (m.natAbs + 1) *
        (((m.natAbs + 2 : ℕ) : ℝ) * (radialPrimitiveSqPart n m).eval (r ^ 2) +
          2 * r ^ 2 * (radialPrimitiveSqPart n m).derivative.eval (r ^ 2)) := by
      calc r ^ (m.natAbs + 1) * (Zernike.radialSqPart ℝ n m).eval (r ^ 2)
          = r * (r ^ m.natAbs * (Zernike.radialSqPart ℝ n m).eval (r ^ 2)) := by
              rw [pow_succ', mul_assoc]
        _ = ((m.natAbs + 2 : ℕ) : ℝ) * r ^ (m.natAbs + 1) *
              (radialPrimitiveSqPart n m).eval (r ^ 2) +
            r ^ (m.natAbs + 2) *
              ((2 * r) * (radialPrimitiveSqPart n m).derivative.eval (r ^ 2)) := heval
        _ = r ^ (m.natAbs + 1) *
              (((m.natAbs + 2 : ℕ) : ℝ) * (radialPrimitiveSqPart n m).eval (r ^ 2) +
                2 * r ^ 2 * (radialPrimitiveSqPart n m).derivative.eval (r ^ 2)) := by
              rw [pow_succ r (m.natAbs + 1)]
              ring
    have hcancel := mul_left_cancel₀ hrpow hfac
    rw [hr2] at hcancel
    push_cast at hcancel
    linarith

private lemma hasDerivAt_zernikeGreenField_re_slice (n : ℕ) (m : ℤ) (z : ℂ) :
    HasDerivAt (fun x : ℝ ↦ zernikeGreenField n m ⟨x, z.im⟩)
      (((2 * Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        ((((radialPrimitiveSqPart n m).derivative.eval (Complex.normSq z) * (2 * z.re) : ℝ) : ℂ) *
            (if 0 ≤ m then (starRingEnd ℂ z) ^ m.natAbs else z ^ m.natAbs) +
          (((radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ) *
            ((m.natAbs : ℂ) *
              (if 0 ≤ m then (starRingEnd ℂ z) ^ (m.natAbs - 1) else z ^ (m.natAbs - 1)))))
      z.re := by
  have hz_slice : HasDerivAt (fun x : ℝ ↦ (⟨x, z.im⟩ : ℂ)) 1 z.re := by
    have heq : (fun x : ℝ ↦ (⟨x, z.im⟩ : ℂ)) =
        fun x : ℝ ↦ (x : ℂ) + (z.im : ℂ) * Complex.I := by
      ext x
      apply Complex.ext <;> simp
    rw [heq]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := z.re)).add_const ((z.im : ℂ) * Complex.I)
  have hnsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 + z.im ^ 2) (2 * z.re) z.re := by
    convert ((hasDerivAt_pow 2 z.re).add_const (z.im ^ 2)) using 1
    ring
  have hnsq_z : z.re ^ 2 + z.im ^ 2 = Complex.normSq z := by
    rw [Complex.normSq_apply]
    ring
  have hrad_r : HasDerivAt
      (fun x : ℝ ↦ (radialPrimitiveSqPart n m).eval (x ^ 2 + z.im ^ 2))
      ((radialPrimitiveSqPart n m).derivative.eval (Complex.normSq z) * (2 * z.re)) z.re := by
    have hc := ((radialPrimitiveSqPart n m).hasDerivAt (z.re ^ 2 + z.im ^ 2)).comp z.re hnsq
    rwa [hnsq_z] at hc
  have hrad : HasDerivAt
      (fun x : ℝ ↦ (((radialPrimitiveSqPart n m).eval (x ^ 2 + z.im ^ 2) : ℝ) : ℂ))
      (((radialPrimitiveSqPart n m).derivative.eval (Complex.normSq z) * (2 * z.re) : ℝ) : ℂ)
      z.re := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.re hrad_r
  have haz : HasDerivAt
      (fun x : ℝ ↦
        if 0 ≤ m then (starRingEnd ℂ (⟨x, z.im⟩ : ℂ)) ^ m.natAbs
        else ((⟨x, z.im⟩ : ℂ)) ^ m.natAbs)
      ((m.natAbs : ℂ) *
        (if 0 ≤ m then (starRingEnd ℂ z) ^ (m.natAbs - 1) else z ^ (m.natAbs - 1))) z.re := by
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte]
      have hconj : HasDerivAt (fun x : ℝ ↦ starRingEnd ℂ (⟨x, z.im⟩ : ℂ)) 1 z.re := by
        have heq : (fun x : ℝ ↦ starRingEnd ℂ (⟨x, z.im⟩ : ℂ)) =
            fun x : ℝ ↦ (x : ℂ) - (z.im : ℂ) * Complex.I := by
          ext x
          apply Complex.ext <;> simp
        rw [heq]
        simpa using (Complex.ofRealCLM.hasDerivAt (x := z.re)).sub_const ((z.im : ℂ) * Complex.I)
      convert hconj.pow m.natAbs using 1
      simp [Complex.eta]
    · simp only [hm, ↓reduceIte]
      convert hz_slice.pow m.natAbs using 1
      simp [Complex.eta]
  have hprod := (hrad.mul haz).const_mul ((2 * Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ)
  have hfun : (fun x : ℝ ↦ zernikeGreenField n m ⟨x, z.im⟩) =
      fun x : ℝ ↦ ((2 * Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        ((((radialPrimitiveSqPart n m).eval (x ^ 2 + z.im ^ 2) : ℝ) : ℂ) *
          (if 0 ≤ m then (starRingEnd ℂ (⟨x, z.im⟩ : ℂ)) ^ m.natAbs
           else (⟨x, z.im⟩ : ℂ) ^ m.natAbs)) := by
    ext x
    have hnsq_x : Complex.normSq (⟨x, z.im⟩ : ℂ) = x ^ 2 + z.im ^ 2 := by
      simp [Complex.normSq_apply, sq]
    simp [zernikeGreenField_apply, hnsq_x, Complex.ofReal_mul, mul_assoc]
  rw [hfun]
  simpa only [Pi.mul_apply, Complex.eta, hnsq_z] using hprod

private lemma hasDerivAt_zernikeGreenField_im_slice (n : ℕ) (m : ℤ) (z : ℂ) :
    HasDerivAt (fun y : ℝ ↦ zernikeGreenField n m ⟨z.re, y⟩)
      (((2 * Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        ((((radialPrimitiveSqPart n m).derivative.eval (Complex.normSq z) * (2 * z.im) : ℝ) : ℂ) *
            (if 0 ≤ m then (starRingEnd ℂ z) ^ m.natAbs else z ^ m.natAbs) +
          (((radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ) *
            ((m.natAbs : ℂ) *
              (if 0 ≤ m then (starRingEnd ℂ z) ^ (m.natAbs - 1) * (-Complex.I)
               else z ^ (m.natAbs - 1) * Complex.I))))
      z.im := by
  have hz_slice : HasDerivAt (fun y : ℝ ↦ (⟨z.re, y⟩ : ℂ)) Complex.I z.im := by
    have heq : (fun y : ℝ ↦ (⟨z.re, y⟩ : ℂ)) =
        fun y : ℝ ↦ (z.re : ℂ) + (y : ℂ) * Complex.I := by
      ext y
      apply Complex.ext <;> simp
    rw [heq]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x :=
      z.im)).mul_const Complex.I).const_add (z.re : ℂ)
  have hnsq : HasDerivAt (fun y : ℝ ↦ z.re ^ 2 + y ^ 2) (2 * z.im) z.im := by
    convert ((hasDerivAt_pow 2 z.im).const_add (z.re ^ 2)) using 1
    ring
  have hnsq_z : z.re ^ 2 + z.im ^ 2 = Complex.normSq z := by
    rw [Complex.normSq_apply]
    ring
  have hrad_r : HasDerivAt
      (fun y : ℝ ↦ (radialPrimitiveSqPart n m).eval (z.re ^ 2 + y ^ 2))
      ((radialPrimitiveSqPart n m).derivative.eval (Complex.normSq z) * (2 * z.im)) z.im := by
    have hc := ((radialPrimitiveSqPart n m).hasDerivAt (z.re ^ 2 + z.im ^ 2)).comp z.im hnsq
    rwa [hnsq_z] at hc
  have hrad : HasDerivAt
      (fun y : ℝ ↦ (((radialPrimitiveSqPart n m).eval (z.re ^ 2 + y ^ 2) : ℝ) : ℂ))
      (((radialPrimitiveSqPart n m).derivative.eval (Complex.normSq z) * (2 * z.im) : ℝ) : ℂ)
      z.im := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.im hrad_r
  have haz : HasDerivAt
      (fun y : ℝ ↦
        if 0 ≤ m then (starRingEnd ℂ (⟨z.re, y⟩ : ℂ)) ^ m.natAbs
        else ((⟨z.re, y⟩ : ℂ)) ^ m.natAbs)
      ((m.natAbs : ℂ) *
        (if 0 ≤ m then (starRingEnd ℂ z) ^ (m.natAbs - 1) * (-Complex.I)
         else z ^ (m.natAbs - 1) * Complex.I)) z.im := by
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte]
      have hconj : HasDerivAt (fun y : ℝ ↦ starRingEnd ℂ (⟨z.re, y⟩ : ℂ)) (-Complex.I) z.im := by
        have heq : (fun y : ℝ ↦ starRingEnd ℂ (⟨z.re, y⟩ : ℂ)) =
            fun y : ℝ ↦ (z.re : ℂ) - (y : ℂ) * Complex.I := by
          ext y
          apply Complex.ext <;> simp
        rw [heq]
        simpa using
          ((Complex.ofRealCLM.hasDerivAt (x := z.im)).mul_const Complex.I).const_sub (z.re : ℂ)
      convert hconj.pow m.natAbs using 1
      simp [Complex.eta, mul_assoc]
    · simp only [hm, ↓reduceIte]
      convert hz_slice.pow m.natAbs using 1
      simp [Complex.eta, mul_assoc]
  have hprod := (hrad.mul haz).const_mul ((2 * Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ)
  have hfun : (fun y : ℝ ↦ zernikeGreenField n m ⟨z.re, y⟩) =
      fun y : ℝ ↦ ((2 * Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        ((((radialPrimitiveSqPart n m).eval (z.re ^ 2 + y ^ 2) : ℝ) : ℂ) *
          (if 0 ≤ m then (starRingEnd ℂ (⟨z.re, y⟩ : ℂ)) ^ m.natAbs
           else (⟨z.re, y⟩ : ℂ) ^ m.natAbs)) := by
    ext y
    have hnsq_y : Complex.normSq (⟨z.re, y⟩ : ℂ) = z.re ^ 2 + y ^ 2 := by
      simp [Complex.normSq_apply, sq]
    simp [zernikeGreenField_apply, hnsq_y, Complex.ofReal_mul, mul_assoc]
  rw [hfun]
  simpa only [Pi.mul_apply, Complex.eta, hnsq_z] using hprod

private lemma euler_operator_zernikeGreenField (n : ℕ) (m : ℤ) (z : ℂ) :
    zernikeGreenField n m z +
      ((2⁻¹ * z.re : ℝ) : ℂ) * deriv (fun x : ℝ ↦ zernikeGreenField n m ⟨x, z.im⟩) z.re +
      ((2⁻¹ * z.im : ℝ) : ℂ) * deriv (fun y : ℝ ↦ zernikeGreenField n m ⟨z.re, y⟩) z.im =
    starRingEnd ℂ (Zernike.basis n m z) := by
  rw [(hasDerivAt_zernikeGreenField_re_slice n m z).deriv,
    (hasDerivAt_zernikeGreenField_im_slice n m z).deriv]
  have haz_euler :
      ((z.re : ℂ) * ((m.natAbs : ℂ) *
        (if 0 ≤ m then (starRingEnd ℂ z) ^ (m.natAbs - 1) else z ^ (m.natAbs - 1)))) +
      ((z.im : ℂ) * ((m.natAbs : ℂ) *
        (if 0 ≤ m then (starRingEnd ℂ z) ^ (m.natAbs - 1) * (-Complex.I)
         else z ^ (m.natAbs - 1) * Complex.I))) =
      (m.natAbs : ℂ) * (if 0 ≤ m then (starRingEnd ℂ z) ^ m.natAbs else z ^ m.natAbs) := by
    rcases eq_or_ne m.natAbs 0 with hm0 | hm0
    · simp [hm0]
    · have hm1 : m.natAbs = (m.natAbs - 1) + 1 := (Nat.succ_pred_eq_of_ne_zero hm0).symm
      by_cases hm : 0 ≤ m
      · simp only [hm, ↓reduceIte]
        have hconj_z : (z.re : ℂ) - (z.im : ℂ) * Complex.I = starRingEnd ℂ z := by
          apply Complex.ext <;> simp
        have hpow : (starRingEnd ℂ z) ^ m.natAbs =
            (starRingEnd ℂ z) ^ (m.natAbs - 1) * starRingEnd ℂ z := by
          conv_lhs => rw [hm1, pow_succ]
        calc (z.re : ℂ) * ((m.natAbs : ℂ) * (starRingEnd ℂ z) ^ (m.natAbs - 1)) +
              (z.im : ℂ) * ((m.natAbs : ℂ) * ((starRingEnd ℂ z) ^ (m.natAbs - 1) * (-Complex.I)))
            = (m.natAbs : ℂ) * ((starRingEnd ℂ z) ^ (m.natAbs - 1) *
                ((z.re : ℂ) - (z.im : ℂ) * Complex.I)) := by ring
          _ = (m.natAbs : ℂ) * (starRingEnd ℂ z) ^ m.natAbs := by
                rw [hconj_z, ← hpow]
      · simp only [hm, ↓reduceIte]
        have hz_eq : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
        have hpow : z ^ m.natAbs = z ^ (m.natAbs - 1) * z := by
          conv_lhs => rw [hm1, pow_succ]
        calc (z.re : ℂ) * ((m.natAbs : ℂ) * z ^ (m.natAbs - 1)) +
              (z.im : ℂ) * ((m.natAbs : ℂ) * (z ^ (m.natAbs - 1) * Complex.I))
            = (m.natAbs : ℂ) * (z ^ (m.natAbs - 1) * ((z.re : ℂ) + (z.im : ℂ) * Complex.I)) := by
                ring
          _ = (m.natAbs : ℂ) * z ^ m.natAbs := by
                rw [hz_eq, ← hpow]
  have hnsq_euler :
      ((2⁻¹ * z.re : ℝ) : ℂ) *
          (((radialPrimitiveSqPart n m).derivative.eval (Complex.normSq z) * (2 * z.re) : ℝ) : ℂ) +
        ((2⁻¹ * z.im : ℝ) : ℂ) *
          (((radialPrimitiveSqPart n m).derivative.eval (Complex.normSq z) * (2 * z.im) : ℝ) : ℂ) =
      ((Complex.normSq z * (radialPrimitiveSqPart n m).derivative.eval (Complex.normSq z) : ℝ) : ℂ)
        := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    rw [Complex.normSq_apply]
    ring
  have hpoly := eval_sqPart_differential_normSq n m z
  rw [Zernike.basis_conj, Zernike.basis_apply, zernikeGreenField_apply]
  have hif : (if 0 ≤ -m then z ^ (-m).natAbs else (starRingEnd ℂ z) ^ (-m).natAbs) =
      if 0 ≤ m then (starRingEnd ℂ z) ^ m.natAbs else z ^ m.natAbs := by
    rw [Int.natAbs_neg]
    rcases lt_trichotomy m 0 with hlt | rfl | hgt
    · have h1 : ¬ 0 ≤ m := not_le.mpr hlt
      simp [h1, hlt.le]
    · simp
    · have h1 : 0 ≤ m := le_of_lt hgt
      simp [h1, not_le.mpr hgt]
  rw [Zernike.radialSqPart_neg, hif]
  set Φ := if 0 ≤ m then (starRingEnd ℂ z) ^ m.natAbs else z ^ m.natAbs
  set c := ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ)
  have hc2 : ((2 * Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) = 2 * c := by
    simp [c, Complex.ofReal_mul]
  have hc2_prod : ((2 * Real.sqrt (((n : ℝ) + 1) / Real.pi) *
      (radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ) =
    (2 * c) * (((radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ) := by
    simp [c, Complex.ofReal_mul]
  rw [hc2_prod, hc2]
  have hsplit :
      ((2 * c) * (((radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ)) * Φ +
        ((2⁻¹ * z.re : ℝ) : ℂ) * ((2 * c) *
          ((((radialPrimitiveSqPart n m).derivative.eval (Complex.normSq z) * (2 * z.re) : ℝ)
            : ℂ) * Φ +
            (((radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ) *
              ((m.natAbs : ℂ) *
                (if 0 ≤ m then (starRingEnd ℂ z) ^ (m.natAbs - 1) else z ^ (m.natAbs - 1))))) +
        ((2⁻¹ * z.im : ℝ) : ℂ) * ((2 * c) *
          ((((radialPrimitiveSqPart n m).derivative.eval (Complex.normSq z) * (2 * z.im) : ℝ)
            : ℂ) * Φ +
            (((radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ) *
              ((m.natAbs : ℂ) *
                (if 0 ≤ m then (starRingEnd ℂ z) ^ (m.natAbs - 1) * (-Complex.I)
                 else z ^ (m.natAbs - 1) * Complex.I)))) =
      c * ((2 * (((radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ) +
        2 * (((2⁻¹ * z.re : ℝ) : ℂ) *
          (((radialPrimitiveSqPart n m).derivative.eval (Complex.normSq z) * (2 * z.re) : ℝ) : ℂ) +
          ((2⁻¹ * z.im : ℝ) : ℂ) *
            (((radialPrimitiveSqPart n m).derivative.eval (Complex.normSq z) * (2 * z.im) : ℝ)
              : ℂ))) * Φ +
        (((radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ) *
          (((z.re : ℂ) * ((m.natAbs : ℂ) *
            (if 0 ≤ m then (starRingEnd ℂ z) ^ (m.natAbs - 1) else z ^ (m.natAbs - 1)))) +
           ((z.im : ℂ) * ((m.natAbs : ℂ) *
            (if 0 ≤ m then (starRingEnd ℂ z) ^ (m.natAbs - 1) * (-Complex.I)
             else z ^ (m.natAbs - 1) * Complex.I))))) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, mul_neg]
    ring
  rw [hsplit, hnsq_euler, haz_euler, ← hpoly]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  ring

private lemma curl_angular_zernikeField (L : ℂ →L[ℝ] ℝ) (n : ℕ) (m : ℤ) (z : ℂ) :
    curl (fun w : ℂ ↦ -2⁻¹ * w.im * L (zernikeGreenField n m w))
      (fun w : ℂ ↦ 2⁻¹ * w.re * L (zernikeGreenField n m w)) z =
      L (starRingEnd ℂ (Zernike.basis n m z)) := by
  have hPc : ContDiff ℝ ⊤ (fun w : ℂ ↦ -2⁻¹ * w.im * L (zernikeGreenField n m w)) :=
    (contDiff_const.mul Complex.imCLM.contDiff).mul
      (L.contDiff.comp (contDiff_zernikeGreenField n m))
  have hQc : ContDiff ℝ ⊤ (fun w : ℂ ↦ 2⁻¹ * w.re * L (zernikeGreenField n m w)) :=
    (contDiff_const.mul Complex.reCLM.contDiff).mul
      (L.contDiff.comp (contDiff_zernikeGreenField n m))
  rw [curl_eq_deriv_slices (hPc.differentiable (by simp) z) (hQc.differentiable (by simp) z)]
  have hF_re : HasDerivAt (fun x : ℝ ↦ L (zernikeGreenField n m ⟨x, z.im⟩))
      (L (deriv (fun x : ℝ ↦ zernikeGreenField n m ⟨x, z.im⟩) z.re)) z.re := by
    rw [(hasDerivAt_zernikeGreenField_re_slice n m z).deriv]
    exact L.hasFDerivAt.comp_hasDerivAt z.re (hasDerivAt_zernikeGreenField_re_slice n m z)
  have hF_im : HasDerivAt (fun y : ℝ ↦ L (zernikeGreenField n m ⟨z.re, y⟩))
      (L (deriv (fun y : ℝ ↦ zernikeGreenField n m ⟨z.re, y⟩) z.im)) z.im := by
    rw [(hasDerivAt_zernikeGreenField_im_slice n m z).deriv]
    exact L.hasFDerivAt.comp_hasDerivAt z.im (hasDerivAt_zernikeGreenField_im_slice n m z)
  have hQ : HasDerivAt (fun x : ℝ ↦ 2⁻¹ * x * L (zernikeGreenField n m ⟨x, z.im⟩))
      (2⁻¹ * L (zernikeGreenField n m z) +
        2⁻¹ * z.re * L (deriv (fun x : ℝ ↦ zernikeGreenField n m ⟨x, z.im⟩) z.re)) z.re := by
    have hmul := ((hasDerivAt_id z.re).const_mul (2⁻¹ : ℝ)).mul hF_re
    convert hmul using 1
    · ext x; rfl
    · simp only [Complex.eta, id_eq]; ring
  have hP : HasDerivAt (fun y : ℝ ↦ -2⁻¹ * y * L (zernikeGreenField n m ⟨z.re, y⟩))
      (-2⁻¹ * L (zernikeGreenField n m z) -
        2⁻¹ * z.im * L (deriv (fun y : ℝ ↦ zernikeGreenField n m ⟨z.re, y⟩) z.im)) z.im := by
    have hmul := ((hasDerivAt_id z.im).const_mul (-2⁻¹ : ℝ)).mul hF_im
    convert hmul using 1
    · ext y; rfl
    · simp only [Complex.eta, id_eq]; ring
  rw [hQ.deriv, hP.deriv]
  have heuler := congrArg L (euler_operator_zernikeGreenField n m z)
  simp only [← Complex.real_smul, map_add, map_smul, smul_eq_mul] at heuler
  linarith

/-- **Complex curl identity (real part)**: the curl of
`(zernikeGreenFormP n m, zernikeGreenFormQ n m)` equals $\mathrm{Re}\,\overline{Z_n^m(z)}$
identically on $\mathbb{C}$. -/
theorem curl_zernikeGreenForm_eq (n : ℕ) (m : ℤ) (z : ℂ) :
    curl (zernikeGreenFormP n m) (zernikeGreenFormQ n m) z =
      (starRingEnd ℂ (Zernike.basis n m z)).re := by
  simpa only [zernikeGreenFormP_def, zernikeGreenFormQ_def, Complex.reCLM_apply] using
    curl_angular_zernikeField Complex.reCLM n m z

/-- **Complex curl identity (imaginary part)**: the curl of
`(zernikeGreenFormPIm n m, zernikeGreenFormQIm n m)` equals $\mathrm{Im}\,\overline{Z_n^m(z)}$
identically on $\mathbb{C}$. -/
theorem curl_zernikeGreenFormIm_eq (n : ℕ) (m : ℤ) (z : ℂ) :
    curl (zernikeGreenFormPIm n m) (zernikeGreenFormQIm n m) z =
      (starRingEnd ℂ (Zernike.basis n m z)).im := by
  simpa only [zernikeGreenFormPIm_def, zernikeGreenFormQIm_def, Complex.imCLM_apply] using
    curl_angular_zernikeField Complex.imCLM n m z

private lemma curveIntegral_angular_zero_segment (g : ℂ → ℝ) (p : ℂ) :
    curveIntegral (oneForm (fun z : ℂ ↦ -2⁻¹ * z.im * g z) (fun z : ℂ ↦ 2⁻¹ * z.re * g z))
      (Path.segment 0 p) = 0 := by
  have hline := curveIntegral_segment_line
    (oneForm (fun z : ℂ ↦ -2⁻¹ * z.im * g z) (fun z : ℂ ↦ 2⁻¹ * z.re * g z)) 0 p 0 1
  have hzero : ∀ t : ℝ,
      oneForm (fun z : ℂ ↦ -2⁻¹ * z.im * g z)
        (fun z : ℂ ↦ 2⁻¹ * z.re * g z) (0 + t • p) p = 0 := by
    intro t
    simp only [oneForm_apply, zero_add, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  simp_rw [hzero, intervalIntegral.integral_zero] at hline
  have haux : ∀ a b : ℂ, a = 0 + (0 : ℝ) • p → b = 0 + (1 : ℝ) • p →
      curveIntegral (oneForm (fun z : ℂ ↦ -2⁻¹ * z.im * g z) (fun z : ℂ ↦ 2⁻¹ * z.re * g z))
        (Path.segment a b) = 0 := by
    rintro a b rfl rfl
    exact hline
  exact haux 0 p (by simp) (by simp)

/-- **Radial vanishing (real part)**: the line integral of
`(zernikeGreenFormP n m, zernikeGreenFormQ n m)` along every radial segment from the origin `0` to
`p` vanishes identically. -/
theorem curveIntegral_zernikeGreenForm_zero_segment (n : ℕ) (m : ℤ) (p : ℂ) :
    curveIntegral (oneForm (zernikeGreenFormP n m) (zernikeGreenFormQ n m))
      (Path.segment 0 p) = 0 :=
  curveIntegral_angular_zero_segment (fun z ↦ (zernikeGreenField n m z).re) p

/-- **Radial vanishing (imaginary part)**: the line integral of
`(zernikeGreenFormPIm n m, zernikeGreenFormQIm n m)` along every radial segment from the origin
`0` to `p` vanishes identically. -/
theorem curveIntegral_zernikeGreenFormIm_zero_segment (n : ℕ) (m : ℤ) (p : ℂ) :
    curveIntegral (oneForm (zernikeGreenFormPIm n m) (zernikeGreenFormQIm n m))
      (Path.segment 0 p) = 0 :=
  curveIntegral_angular_zero_segment (fun z ↦ (zernikeGreenField n m z).im) p

private lemma half_oneForm_edgePoint_eq_integrand (n : ℕ) (m : ℤ) (A B : ℂ) (t : ℝ) :
    ((2 : ℝ)⁻¹ * signedTriangleArea A B : ℂ) * zernikeGreenField n m (edgePoint A B t) =
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        (edgeIntegrandPoly n m A B).eval (t : ℂ) := by
  set z := edgePoint A B t
  have hmap : ((radialPrimitiveSqPart n m).map (algebraMap ℝ ℂ)).eval (Complex.normSq z : ℂ) =
      (((radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ) := by
    rw [Polynomial.eval_map_algebraMap, ← Complex.coe_algebraMap,
      Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, Complex.coe_algebraMap]
  rw [edgeIntegrandPoly_def, eval_mul, eval_mul, eval_C, eval_comp, eval_edgeSqPoly,
    eval_edgeAzimuthPoly, hmap, zernikeGreenField_apply]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  ring

private lemma curveIntegral_angular_segment_eq (g : ℂ → ℝ) (A B : ℂ) :
    curveIntegral (oneForm (fun z : ℂ ↦ -2⁻¹ * z.im * g z) (fun z : ℂ ↦ 2⁻¹ * z.re * g z))
      (Path.segment A B) =
    ∫ t in (-1 : ℝ)..1, 2⁻¹ * (signedTriangleArea A B * g (edgePoint A B t)) := by
  rw [curveIntegral_segment]
  have hsub := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun s : ℝ ↦
      oneForm (fun z : ℂ ↦ -2⁻¹ * z.im * g z) (fun z : ℂ ↦ 2⁻¹ * z.re * g z)
        (AffineMap.lineMap A B s) (B - A))
    (by norm_num : (2⁻¹ : ℝ) ≠ 0) (2⁻¹ : ℝ)
  have hpts : ∀ t : ℝ,
      oneForm (fun z : ℂ ↦ -2⁻¹ * z.im * g z) (fun z : ℂ ↦ 2⁻¹ * z.re * g z)
        (AffineMap.lineMap A B (2⁻¹ * t + 2⁻¹)) (B - A) =
      signedTriangleArea A B * g (edgePoint A B t) := by
    intro t
    have hline : AffineMap.lineMap A B (2⁻¹ * t + 2⁻¹) = edgePoint A B t := by
      rw [edgePoint_eq_lineMap]
      congr 1
      ring
    rw [hline, oneForm_apply]
    have hcross : (edgePoint A B t).re * (B - A).im - (edgePoint A B t).im * (B - A).re =
        2 * signedTriangleArea A B := by
      have hc := edgePoint_cross_deriv A B t
      rw [deriv_edgePoint, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im] at hc
      linarith
    calc (-2⁻¹ * (edgePoint A B t).im * g (edgePoint A B t)) * (B - A).re +
          (2⁻¹ * (edgePoint A B t).re * g (edgePoint A B t)) * (B - A).im
        = 2⁻¹ * ((edgePoint A B t).re * (B - A).im - (edgePoint A B t).im * (B - A).re) *
            g (edgePoint A B t) := by ring
      _ = signedTriangleArea A B * g (edgePoint A B t) := by
            rw [hcross]
            ring
  have hbounds : 2⁻¹ * (-1 : ℝ) + 2⁻¹ = 0 ∧ 2⁻¹ * (1 : ℝ) + 2⁻¹ = 1 := by constructor <;> norm_num
  rw [hbounds.1, hbounds.2, smul_eq_mul] at hsub
  have h1 : (∫ t in (-1 : ℝ)..1,
        oneForm (fun z : ℂ ↦ -2⁻¹ * z.im * g z) (fun z : ℂ ↦ 2⁻¹ * z.re * g z)
          (AffineMap.lineMap A B (2⁻¹ * t + 2⁻¹)) (B - A)) =
      2 * ∫ s in (0 : ℝ)..1,
        oneForm (fun z : ℂ ↦ -2⁻¹ * z.im * g z) (fun z : ℂ ↦ 2⁻¹ * z.re * g z)
          (AffineMap.lineMap A B s) (B - A) := by
    rw [hsub]
    ring
  calc ∫ s in (0 : ℝ)..1,
        oneForm (fun z : ℂ ↦ -2⁻¹ * z.im * g z) (fun z : ℂ ↦ 2⁻¹ * z.re * g z)
          (AffineMap.lineMap A B s) (B - A)
      = 2⁻¹ * ∫ t in (-1 : ℝ)..1,
          oneForm (fun z : ℂ ↦ -2⁻¹ * z.im * g z) (fun z : ℂ ↦ 2⁻¹ * z.re * g z)
            (AffineMap.lineMap A B (2⁻¹ * t + 2⁻¹)) (B - A) := by
          rw [h1]
          ring
    _ = ∫ t in (-1 : ℝ)..1, 2⁻¹ * (signedTriangleArea A B * g (edgePoint A B t)) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [hpts t]

/-- **Edge segment evaluation (real part)**: the line integral of
`(zernikeGreenFormP n m, zernikeGreenFormQ n m)` along `Path.segment A B` equals
`(edgeContribution n m A B).re`. -/
theorem curveIntegral_zernikeGreenForm_segment_eq (n : ℕ) (m : ℤ) (A B : ℂ) :
    curveIntegral (oneForm (zernikeGreenFormP n m) (zernikeGreenFormQ n m))
      (Path.segment A B) = (edgeContribution n m A B).re := by
  have hint_c : IntervalIntegrable (fun t : ℝ ↦
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        (edgeIntegrandPoly n m A B).eval (t : ℂ)) volume (-1) 1 :=
    (continuous_const.mul ((edgeIntegrandPoly n m A B).continuous.comp
      Complex.continuous_ofReal)).intervalIntegrable (-1) 1
  rw [zernikeGreenFormP_def, zernikeGreenFormQ_def, curveIntegral_angular_segment_eq,
    edgeContribution_def, ← intervalIntegral.integral_const_mul]
  change (∫ t in (-1 : ℝ)..1,
      2⁻¹ * (signedTriangleArea A B * (zernikeGreenField n m (edgePoint A B t)).re)) =
    Complex.reCLM (∫ t in (-1 : ℝ)..1,
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) * (edgeIntegrandPoly n m A B).eval (t : ℂ))
  rw [← Complex.reCLM.intervalIntegral_comp_comm hint_c]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hc := congrArg Complex.re (half_oneForm_edgePoint_eq_integrand n m A B t)
  simp only [← Complex.ofReal_mul, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hc ⊢
  linarith

/-- **Edge segment evaluation (imaginary part)**: the line integral of
`(zernikeGreenFormPIm n m, zernikeGreenFormQIm n m)` along `Path.segment A B` equals
`(edgeContribution n m A B).im`. -/
theorem curveIntegral_zernikeGreenFormIm_segment_eq (n : ℕ) (m : ℤ) (A B : ℂ) :
    curveIntegral (oneForm (zernikeGreenFormPIm n m) (zernikeGreenFormQIm n m))
      (Path.segment A B) = (edgeContribution n m A B).im := by
  have hint_c : IntervalIntegrable (fun t : ℝ ↦
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        (edgeIntegrandPoly n m A B).eval (t : ℂ)) volume (-1) 1 :=
    (continuous_const.mul ((edgeIntegrandPoly n m A B).continuous.comp
      Complex.continuous_ofReal)).intervalIntegrable (-1) 1
  rw [zernikeGreenFormPIm_def, zernikeGreenFormQIm_def, curveIntegral_angular_segment_eq,
    edgeContribution_def, ← intervalIntegral.integral_const_mul]
  change (∫ t in (-1 : ℝ)..1,
      2⁻¹ * (signedTriangleArea A B * (zernikeGreenField n m (edgePoint A B t)).im)) =
    Complex.imCLM (∫ t in (-1 : ℝ)..1,
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) * (edgeIntegrandPoly n m A B).eval (t : ℂ))
  rw [← Complex.imCLM.intervalIntegral_comp_comm hint_c]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hc := congrArg Complex.im (half_oneForm_edgePoint_eq_integrand n m A B t)
  simp only [← Complex.ofReal_mul, Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero] at hc ⊢
  linarith

private lemma integrable_complex_of_re_im {f : ℂ → ℂ}
    (hre : Integrable (fun z ↦ (f z).re)) (him : Integrable (fun z ↦ (f z).im)) :
    Integrable f := by
  have heq : f = fun z ↦ ((f z).re : ℂ) + ((f z).im : ℂ) * Complex.I := by
    ext z
    exact (Complex.re_add_im (f z)).symm
  rw [heq]
  exact (Complex.ofRealCLM.integrable_comp hre).add
    ((Complex.ofRealCLM.integrable_comp him).mul_const Complex.I)

/-- **Single-triangle Green reduction**: for every oriented edge $(A, B)$ (including degenerate
or origin-containing triangles), `edgeContribution n m A B` equals the signed integral of
$\overline{Z_n^m(z)}$ over the triangle `convexHull ℝ {0, A, B}`. -/
theorem edgeContribution_eq_triangle_integral (n : ℕ) (m : ℤ) (A B : ℂ) :
    edgeContribution n m A B =
      ((Real.sign (signedTriangleArea A B) : ℝ) : ℂ) *
        ∫ z in convexHull ℝ {0, A, B}, starRingEnd ℂ (Zernike.basis n m z) := by
  have htri_re := green_triangle 0 A B isOpen_univ (subset_univ _)
    ((contDiff_zernikeGreenFormP n m).of_le (by simp)).contDiffOn
    ((contDiff_zernikeGreenFormQ n m).of_le (by simp)).contDiffOn
  have htri_im := green_triangle 0 A B isOpen_univ (subset_univ _)
    ((contDiff_zernikeGreenFormPIm n m).of_le (by simp)).contDiffOn
    ((contDiff_zernikeGreenFormQIm n m).of_le (by simp)).contDiffOn
  have hre := htri_re.2
  rw [curveIntegral_zernikeGreenForm_zero_segment, curveIntegral_zernikeGreenForm_segment_eq,
    curveIntegral_zernikeGreenForm_zero_segment, zero_add, sub_zero,
    ← sign_signedTriangleArea_eq_sign_triangleDet] at hre
  have him := htri_im.2
  rw [curveIntegral_zernikeGreenFormIm_zero_segment, curveIntegral_zernikeGreenFormIm_segment_eq,
    curveIntegral_zernikeGreenFormIm_zero_segment, zero_add, sub_zero,
    ← sign_signedTriangleArea_eq_sign_triangleDet] at him
  simp_rw [curl_zernikeGreenForm_eq] at hre
  simp_rw [curl_zernikeGreenFormIm_eq] at him
  have hint_c : IntegrableOn (fun z : ℂ ↦ starRingEnd ℂ (Zernike.basis n m z))
      (convexHull ℝ {0, A, B}) :=
    (Complex.conjCLE.continuous.comp
      (Zernike.continuous_basis n m)).continuousOn.integrableOn_compact
      (({0, A, B} : Set ℂ).toFinite.isCompact_convexHull ℝ)
  apply Complex.ext
  · rw [hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (Real.sign (signedTriangleArea A B) : ℝ) *
        ∫ z in convexHull ℝ {0, A, B}, (starRingEnd ℂ (Zernike.basis n m z)).re =
      (Real.sign (signedTriangleArea A B) : ℝ) *
        Complex.reCLM (∫ z in convexHull ℝ {0, A, B}, starRingEnd ℂ (Zernike.basis n m z))
    rw [← Complex.reCLM.integral_comp_comm hint_c]
    rfl
  · rw [him, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    change (Real.sign (signedTriangleArea A B) : ℝ) *
        ∫ z in convexHull ℝ {0, A, B}, (starRingEnd ℂ (Zernike.basis n m z)).im =
      (Real.sign (signedTriangleArea A B) : ℝ) *
        Complex.imCLM (∫ z in convexHull ℝ {0, A, B}, starRingEnd ℂ (Zernike.basis n m z))
    rw [← Complex.imCLM.integral_comp_comm hint_c]
    rfl

/-- **Winding-weighted polygonal Green reduction**: for any closed polygonal curve $\gamma$ on
$[a, b]$ with subdivision $s_0 < s_1 < \dots < s_N$, the sum of oriented edge contributions equals
the winding-weighted planar integral of $\overline{Z_n^m(z)}$. -/
theorem sum_edgeContribution_eq_windingWeight_integral (n : ℕ) (m : ℤ)
    {γ : ℝ → ℂ} {a b : ℝ} {N : ℕ} {s : Fin (N + 1) → ℝ}
    (hs : StrictMono s) (ha : s 0 = a) (hb : s (Fin.last N) = b)
    (hsegments : ∀ i : Fin N, ∀ t ∈ Icc (s i.castSucc) (s i.succ),
      γ t = γ (s i.castSucc) + ((t - s i.castSucc) / (s i.succ - s i.castSucc)) •
        (γ (s i.succ) - γ (s i.castSucc)))
    (hclosed : γ a = γ b) :
    (∑ i : Fin N, edgeContribution n m (γ (s i.castSucc)) (γ (s i.succ))) =
      ∫ z : ℂ, ((windingWeight γ a b z : ℝ) : ℂ) * starRingEnd ℂ (Zernike.basis n m z) := by
  have hg_re := green_polygon_of_subdivision hs ha hb hsegments hclosed
    ((contDiff_zernikeGreenFormP n m).of_le (by simp))
    ((contDiff_zernikeGreenFormQ n m).of_le (by simp))
  have hg_im := green_polygon_of_subdivision hs ha hb hsegments hclosed
    ((contDiff_zernikeGreenFormPIm n m).of_le (by simp))
    ((contDiff_zernikeGreenFormQIm n m).of_le (by simp))
  have hp_re := integral_circulationFun_eq_polygon hs ha hb hsegments
    (contDiff_zernikeGreenFormP n m).continuous.continuousOn
    (contDiff_zernikeGreenFormQ n m).continuous.continuousOn
  have hp_im := integral_circulationFun_eq_polygon hs ha hb hsegments
    (contDiff_zernikeGreenFormPIm n m).continuous.continuousOn
    (contDiff_zernikeGreenFormQIm n m).continuous.continuousOn
  rw [BoundaryChain.polygon_def, map_sum] at hp_re hp_im
  simp only [BoundaryChain.ofPath_def, Finsupp.linearCombination_single, one_smul,
    Function.comp_apply, curveIntegral_zernikeGreenForm_segment_eq,
    curveIntegral_zernikeGreenFormIm_segment_eq] at hp_re hp_im
  have hre : (∑ i : Fin N, edgeContribution n m (γ (s i.castSucc)) (γ (s i.succ))).re =
      ∫ z : ℂ, windingWeight γ a b z * (starRingEnd ℂ (Zernike.basis n m z)).re := by
    rw [Complex.re_sum, ← hp_re, hg_re.2.2]
    simp_rw [curl_zernikeGreenForm_eq]
  have him : (∑ i : Fin N, edgeContribution n m (γ (s i.castSucc)) (γ (s i.succ))).im =
      ∫ z : ℂ, windingWeight γ a b z * (starRingEnd ℂ (Zernike.basis n m z)).im := by
    rw [Complex.im_sum, ← hp_im, hg_im.2.2]
    simp_rw [curl_zernikeGreenFormIm_eq]
  have hint_c : Integrable
      (fun z : ℂ ↦ ((windingWeight γ a b z : ℝ) : ℂ) * starRingEnd ℂ (Zernike.basis n m z)) := by
    refine integrable_complex_of_re_im ?_ ?_
    · simpa [curl_zernikeGreenForm_eq] using hg_re.2.1
    · simpa [curl_zernikeGreenFormIm_eq] using hg_im.2.1
  apply Complex.ext
  · rw [hre]
    change (∫ z : ℂ, windingWeight γ a b z * (starRingEnd ℂ (Zernike.basis n m z)).re) =
      Complex.reCLM
        (∫ z : ℂ, ((windingWeight γ a b z : ℝ) : ℂ) * starRingEnd ℂ (Zernike.basis n m z))
    rw [← Complex.reCLM.integral_comp_comm hint_c]
    simp
  · rw [him]
    change (∫ z : ℂ, windingWeight γ a b z * (starRingEnd ℂ (Zernike.basis n m z)).im) =
      Complex.imCLM
        (∫ z : ℂ, ((windingWeight γ a b z : ℝ) : ℂ) * starRingEnd ℂ (Zernike.basis n m z))
    rw [← Complex.imCLM.integral_comp_comm hint_c]
    simp

/-- **Jordan polygon Zernike moment theorem**: for any simple closed polygonal curve $\gamma$ on
$[a, b]$ ($a < b$) whose interior $D = \mathrm{filledHull}(\gamma([a, b])) \setminus \gamma([a, b])$
lies inside the closed unit disk $\overline{\mathbb{D}}$, the sum of edge contributions equals
$\mathrm{jordanSign}(\gamma) \cdot c_n^m(\mathbf{1}_D)$. -/
theorem sum_edgeContribution_eq_zernikeMoment_jordan (n : ℕ) (m : ℤ)
    {γ : ℝ → ℂ} {a b : ℝ} {N : ℕ} {s : Fin (N + 1) → ℝ}
    (hab : a < b) (hs : StrictMono s) (ha : s 0 = a) (hb : s (Fin.last N) = b)
    (hsegments : ∀ i : Fin N, ∀ t ∈ Icc (s i.castSucc) (s i.succ),
      γ t = γ (s i.castSucc) + ((t - s i.castSucc) / (s i.succ - s i.castSucc)) •
        (γ (s i.succ) - γ (s i.castSucc)))
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hdisk : filledHull (γ '' uIcc a b) ⊆ Metric.closedBall (0 : ℂ) 1) :
    (∑ i : Fin N, edgeContribution n m (γ (s i.castSucc)) (γ (s i.succ))) =
      ((Contour.jordanSign γ a b : ℝ) : ℂ) *
        Zernike.moment n m
          ((filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)).indicator (fun _ ↦ (1 : ℂ))) := by
  have hγ := AbsolutelyContinuousOnInterval.of_affine_subdivision hs ha hb hsegments
  have hj_re := green_ac_jordan hab hγ hclosed hinj isOpen_univ (subset_univ _)
    ((contDiff_zernikeGreenFormP n m).of_le (by simp)).contDiffOn
    ((contDiff_zernikeGreenFormQ n m).of_le (by simp)).contDiffOn
  have hj_im := green_ac_jordan hab hγ hclosed hinj isOpen_univ (subset_univ _)
    ((contDiff_zernikeGreenFormPIm n m).of_le (by simp)).contDiffOn
    ((contDiff_zernikeGreenFormQIm n m).of_le (by simp)).contDiffOn
  have hp_re := integral_circulationFun_eq_polygon hs ha hb hsegments
    (contDiff_zernikeGreenFormP n m).continuous.continuousOn
    (contDiff_zernikeGreenFormQ n m).continuous.continuousOn
  have hp_im := integral_circulationFun_eq_polygon hs ha hb hsegments
    (contDiff_zernikeGreenFormPIm n m).continuous.continuousOn
    (contDiff_zernikeGreenFormQIm n m).continuous.continuousOn
  rw [BoundaryChain.polygon_def, map_sum] at hp_re hp_im
  simp only [BoundaryChain.ofPath_def, Finsupp.linearCombination_single, one_smul,
    Function.comp_apply, curveIntegral_zernikeGreenForm_segment_eq,
    curveIntegral_zernikeGreenFormIm_segment_eq] at hp_re hp_im
  let D := filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
  have hD_meas : MeasurableSet D :=
    (IsClosed.isOpen_filledHull_sdiff
      (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed).measurableSet
  have hD_disk : D ⊆ Metric.closedBall (0 : ℂ) 1 := sdiff_subset.trans hdisk
  have hmom : Zernike.moment n m (D.indicator (fun _ ↦ (1 : ℂ))) =
      ∫ z in D, starRingEnd ℂ (Zernike.basis n m z) := by
    rw [Zernike.moment_def]
    have hind :
        (fun z : ℂ ↦ D.indicator (fun _ ↦ (1 : ℂ)) z * starRingEnd ℂ (Zernike.basis n m z)) =
        D.indicator (fun z : ℂ ↦ starRingEnd ℂ (Zernike.basis n m z)) := by
      ext z
      by_cases hz : z ∈ D <;> simp [hz]
    rw [hind, setIntegral_indicator hD_meas, inter_eq_right.mpr hD_disk]
  have hint_D : IntegrableOn (fun z : ℂ ↦ starRingEnd ℂ (Zernike.basis n m z)) D :=
    ((Complex.conjCLE.continuous.comp
      (Zernike.continuous_basis n m)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set hD_disk
  have hre : (∑ i : Fin N, edgeContribution n m (γ (s i.castSucc)) (γ (s i.succ))).re =
      (Contour.jordanSign γ a b : ℝ) *
        ∫ z in D, (starRingEnd ℂ (Zernike.basis n m z)).re := by
    rw [Complex.re_sum, ← hp_re, hj_re.2.2]
    simp_rw [curl_zernikeGreenForm_eq]
    rfl
  have him : (∑ i : Fin N, edgeContribution n m (γ (s i.castSucc)) (γ (s i.succ))).im =
      (Contour.jordanSign γ a b : ℝ) *
        ∫ z in D, (starRingEnd ℂ (Zernike.basis n m z)).im := by
    rw [Complex.im_sum, ← hp_im, hj_im.2.2]
    simp_rw [curl_zernikeGreenFormIm_eq]
    rfl
  rw [hmom]
  apply Complex.ext
  · rw [hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (Contour.jordanSign γ a b : ℝ) * ∫ z in D, (starRingEnd ℂ (Zernike.basis n m z)).re =
      (Contour.jordanSign γ a b : ℝ) *
        Complex.reCLM (∫ z in D, starRingEnd ℂ (Zernike.basis n m z))
    rw [← Complex.reCLM.integral_comp_comm hint_D]
    rfl
  · rw [him, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    change (Contour.jordanSign γ a b : ℝ) * ∫ z in D, (starRingEnd ℂ (Zernike.basis n m z)).im =
      (Contour.jordanSign γ a b : ℝ) *
        Complex.imCLM (∫ z in D, starRingEnd ℂ (Zernike.basis n m z))
    rw [← Complex.imCLM.integral_comp_comm hint_D]
    rfl

/-- **Multi-contour and holed-domain Green reduction**: for any finite real-weighted family of
closed polygonal contours (such as an outer boundary with weight `+1` and clockwise holes with
weight `-1`, or a mesh of pixel cells with intensity weights), the weighted sum of edge
contributions equals the integral of the weighted winding function against $\overline{Z_n^m(z)}$. -/
theorem sum_weighted_edgeContribution_eq_integral (n : ℕ) (m : ℤ)
    {ι : Type*} (idx : Finset ι) {γ : ι → ℝ → ℂ} {a b : ι → ℝ} {w : ι → ℝ}
    {N : ι → ℕ} {s : (i : ι) → Fin (N i + 1) → ℝ}
    (hs : ∀ i ∈ idx, StrictMono (s i)) (ha : ∀ i ∈ idx, s i 0 = a i)
    (hb : ∀ i ∈ idx, s i (Fin.last (N i)) = b i)
    (hsegments : ∀ i ∈ idx, ∀ j : Fin (N i), ∀ t ∈ Icc (s i j.castSucc) (s i j.succ),
      γ i t = γ i (s i j.castSucc) +
        ((t - s i j.castSucc) / (s i j.succ - s i j.castSucc)) •
          (γ i (s i j.succ) - γ i (s i j.castSucc)))
    (hclosed : ∀ i ∈ idx, γ i (a i) = γ i (b i)) :
    (∑ i ∈ idx, (w i : ℂ) *
        ∑ j : Fin (N i), edgeContribution n m (γ i (s i j.castSucc)) (γ i (s i j.succ))) =
      ∫ z : ℂ, ((∑ i ∈ idx, w i * windingWeight (γ i) (a i) (b i) z : ℝ) : ℂ) *
        starRingEnd ℂ (Zernike.basis n m z) := by
  have hterm : ∀ i ∈ idx,
      (w i : ℂ) *
        ∑ j : Fin (N i), edgeContribution n m (γ i (s i j.castSucc)) (γ i (s i j.succ)) =
      ∫ z : ℂ, ((w i * windingWeight (γ i) (a i) (b i) z : ℝ) : ℂ) *
        starRingEnd ℂ (Zernike.basis n m z) := by
    intro i hi
    rw [sum_edgeContribution_eq_windingWeight_integral n m (hs i hi) (ha i hi) (hb i hi)
      (hsegments i hi) (hclosed i hi), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Complex.ofReal_mul]
    ring
  have hint_i : ∀ i ∈ idx, Integrable
      (fun z : ℂ ↦ ((w i * windingWeight (γ i) (a i) (b i) z : ℝ) : ℂ) *
        starRingEnd ℂ (Zernike.basis n m z)) := by
    intro i hi
    have hg_re := green_polygon_of_subdivision (hs i hi) (ha i hi) (hb i hi)
      (hsegments i hi) (hclosed i hi)
      ((contDiff_zernikeGreenFormP n m).of_le (by simp))
      ((contDiff_zernikeGreenFormQ n m).of_le (by simp))
    have hg_im := green_polygon_of_subdivision (hs i hi) (ha i hi) (hb i hi)
      (hsegments i hi) (hclosed i hi)
      ((contDiff_zernikeGreenFormPIm n m).of_le (by simp))
      ((contDiff_zernikeGreenFormQIm n m).of_le (by simp))
    refine integrable_complex_of_re_im ?_ ?_
    · simpa [curl_zernikeGreenForm_eq, mul_assoc] using hg_re.2.1.const_mul (w i)
    · simpa [curl_zernikeGreenFormIm_eq, mul_assoc] using hg_im.2.1.const_mul (w i)
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum idx hint_i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Complex.ofReal_sum, Finset.sum_mul]

end Papers.arxiv_2607_11158
