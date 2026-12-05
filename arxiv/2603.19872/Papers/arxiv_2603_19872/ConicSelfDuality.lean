module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Tabachnikov, "On continuous 2-frieze
   patterns", arXiv:2603.19872, https://arxiv.org/abs/2603.19872. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.Quadric
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Papers.arxiv_2603_19872.Defs
public import Papers.arxiv_2603_19872.SymplecticCore
public import Papers.arxiv_2603_19872.ProjectiveCurves
public import Papers.arxiv_2603_19872.ClosedFriezeCorrespondence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Conic Self-Duality, Power-Law 2-Friezes, and Explicit Affine Formulas

This module formalizes Section 4 (lines 473–555) of Serge Tabachnikov's *On continuous 2-frieze
patterns* (`arXiv:2603.19872`), covering the elliptic conic benchmark (`Example 10`), the
non-periodic power-law family and its quadratic case (`Example 11`), the characterization of
self-dual closed continuous 2-friezes as projective conics (`Lemma 12`), and the explicit affine
parameterization formulas for continuous 2-friezes. All results are proved under standard Lean
axioms.

## Main declarations

* **Example 10 (`\label{ex:conic}`)**: `conicEllipseLift`,
  `conicEllipseLift_eq_unimodularNormalize3`, `isClosedUnimodularLift3_conicEllipseLift`,
  `dualLift3_conicEllipseLift`, `tilingFromCurves_conicEllipseLift`,
  `tilingFromCurves_dualLift3_conicEllipseLift`, `isConvexUnimodularLift3_conicEllipseLift`,
  `conicEllipseQuadric`, `nondegenerate_conicEllipseQuadric`, `conicEllipseQuadric_ne_zero`,
  `projCurve3OfClosedLift_conicEllipseLift_mem_projectiveQuadric`.
* **Example 11 (`\label{ex:powers}`)**: `powerCurveLift`, `powerTwoFrieze`,
  `contDiffOn_powerCurveLift`, `det3_powerCurveLift_eq_one`, `dualLift3_powerCurveLift`,
  `tilingFromCurves_powerCurveLift_eq_powerTwoFrieze`, `wronskianDet_two_powerTwoFrieze`,
  `twoFriezePartner_powerTwoFrieze`, `powerTwoFrieze_pos_diag_boundary`, `quadraticPowerTwoFrieze`,
  `powerTwoFrieze_two_one_zero`, `isTameContinuousSL3Tiling_quadraticPowerTwoFrieze`,
  `twoFriezePartner_quadraticPowerTwoFrieze`, `hasTwoFriezeBoundary_quadraticPowerTwoFrieze`,
  `not_isDoublyPeriodic_quadraticPowerTwoFrieze`.
* **Lemma 12 (`\label{lm:sdual}`)**: `projLengthInvariant`, `tilingFromCurves_selfDual_iff_det3`,
  `iterate_deriv_five_det3_sub_eq`, `tilingFromCurves_selfDual_iff_projLengthInvariant_eq_zero`,
  `projLengthInvariant_eq_zero_iff_exists_nondegenerate_quadric`,
  `exists_nondegenerate_quadric_iff_exists_ne_zero_quadric`,
  `tilingFromCurves_selfDual_iff_exists_nondegenerate_quadric`,
  `isClosedLocallyConvexProjCurve3_selfDual_iff_conic`,
  `isClosedContinuousTwoFrieze_selfDual_iff_conic`,
  `isClosedContinuousTwoFrieze_selfDual_iff_nonzero_quadric`,
  `IsClosedContinuousTwoFrieze.selfDual_iff_exists_conic`.
* **Explicit affine formulas (lines 527–554)**: `affineTwoFrieze`, `affineTwoFrieze_eq_det_sub_det`,
  `tilingFromCurves_affineLift_eq_affineTwoFrieze`,
  `tilingFromCurves_dualLift3_affineLift_eq_affineTwoFrieze_swap`,
  `isClosedContinuousTwoFrieze_affineTwoFrieze`.

## Source correspondence

* `Draft5.tex`, Section 4 (`\label{sect:1stres}`, lines 473–555):
  `Example 10` (`\label{ex:conic}`, lines 473–485), `Example 11` (`\label{ex:powers}`, lines
  487–507), `Lemma 12` (`\label{lm:sdual}`, eq. `\label{eq:sdual}`, lines 509–525), and explicit
  affine formulas (lines 527–554).
-/

public section

noncomputable section

open Filter Matrix Set
open scoped ContDiff LinearAlgebra.Projectivization Matrix MatrixGroups Topology

namespace Papers.arxiv_2603_19872

/-! ### 1. Elliptic Conic Benchmark (`Example 10`, `\label{ex:conic}`) -/

/-- Unimodular lift $\Gamma(x) = (ab)^{-1/3} (a \cos x, b \sin x, 1)$ of the projective ellipse
$(a \cos x : b \sin x : 1)$ in $\mathbb{R}^3$. -/
def conicEllipseLift (a b : ℝ) (x : ℝ) : Fin 3 → ℝ :=
  (a * b) ^ (-(1 / 3 : ℝ)) • ![a * Real.cos x, b * Real.sin x, 1]

/-- Definitional unfolding of `conicEllipseLift`. -/
theorem conicEllipseLift_def (a b : ℝ) (x : ℝ) :
    conicEllipseLift a b x =
      (a * b) ^ (-(1 / 3 : ℝ)) • ![a * Real.cos x, b * Real.sin x, 1] := by rfl

/-- Pointwise evaluation of `conicEllipseLift`. -/
@[simp, grind =]
theorem conicEllipseLift_apply (a b : ℝ) (x : ℝ) :
    conicEllipseLift a b x =
      (a * b) ^ (-(1 / 3 : ℝ)) • ![a * Real.cos x, b * Real.sin x, 1] := by rfl

private lemma deriv_mul_cos (a : ℝ) :
    deriv (fun x : ℝ ↦ a * Real.cos x) = fun x ↦ -a * Real.sin x :=
  funext fun x ↦ ((Real.hasDerivAt_cos x).const_mul a).deriv.trans (by ring)

private lemma deriv_mul_sin (b : ℝ) :
    deriv (fun x : ℝ ↦ b * Real.sin x) = fun x ↦ b * Real.cos x :=
  funext fun x ↦ ((Real.hasDerivAt_sin x).const_mul b).deriv

private lemma planarWronskian_ellipse {a b : ℝ} (x : ℝ) :
    deriv (fun t ↦ a * Real.cos t) x * deriv (deriv (fun t ↦ b * Real.sin t)) x -
        deriv (fun t ↦ b * Real.sin t) x * deriv (deriv (fun t ↦ a * Real.cos t)) x =
      a * b := by
  have hd2c : deriv (deriv (fun t ↦ a * Real.cos t)) x = -a * Real.cos x := by
    rw [deriv_mul_cos, deriv_mul_sin]
  have hd2s : deriv (deriv (fun t ↦ b * Real.sin t)) x = -b * Real.sin x := by
    rw [deriv_mul_sin, deriv_mul_cos]
  rw [hd2c, hd2s, congrFun (deriv_mul_cos a) x, congrFun (deriv_mul_sin b) x]
  linear_combination a * b * Real.sin_sq_add_cos_sq x

/-- For $a > 0$ and $b > 0$, `conicEllipseLift a b` agrees with the unimodular normalization of the
affine ellipse lift $x \mapsto (a \cos x, b \sin x, 1)$. -/
theorem conicEllipseLift_eq_unimodularNormalize3 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    conicEllipseLift a b =
      unimodularNormalize3 (fun x ↦ ![a * Real.cos x, b * Real.sin x, 1]) := by
  have hab : 0 < a * b := mul_pos ha hb
  funext x
  rw [unimodularNormalize3_affine (contDiff_const.mul Real.contDiff_cos)
      (contDiff_const.mul Real.contDiff_sin) x,
    planarWronskian_ellipse x, Real.signedCbrt_of_nonneg hab.le, ← Real.rpow_neg hab.le,
    conicEllipseLift_def]

/-- For $a > 0$ and $b > 0$, `conicEllipseLift a b` is a closed unimodular lift of period $2\pi$. -/
theorem isClosedUnimodularLift3_conicEllipseLift {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsClosedUnimodularLift3 (2 * Real.pi) (conicEllipseLift a b) := by
  rw [isClosedUnimodularLift3_iff]
  refine ⟨by positivity, ?_, fun x ↦ ?_⟩
  · rw [conicEllipseLift_eq_unimodularNormalize3 ha hb]
    refine isUnimodularLift3_unimodularNormalize3_affine
      (contDiff_const.mul Real.contDiff_cos) (contDiff_const.mul Real.contDiff_sin) fun x ↦ ?_
    rw [planarWronskian_ellipse x]; exact (mul_pos ha hb).ne'
  · simp only [conicEllipseLift_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Explicit dual lift formula
$\Gamma^*(y) = (ab)^{1/3} (-\frac{\cos y}{a}, -\frac{\sin y}{b}, 1)$ for `conicEllipseLift a b`. -/
theorem dualLift3_conicEllipseLift {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    dualLift3 (conicEllipseLift a b) y =
      (a * b) ^ (1 / 3 : ℝ) • ![-Real.cos y / a, -Real.sin y / b, 1] := by
  have hab : 0 < a * b := mul_pos ha hb
  let c : ℝ := (a * b) ^ (-(1 / 3 : ℝ))
  have hder : deriv (conicEllipseLift a b) y = c • ![-a * Real.sin y, b * Real.cos y, 0] := by
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
    fin_cases i
    · simpa [conicEllipseLift_def, c, mul_assoc] using (Real.hasDerivAt_cos y).const_mul (c * a)
    · simpa [conicEllipseLift_def, c, mul_assoc] using (Real.hasDerivAt_sin y).const_mul (c * b)
    · simpa [conicEllipseLift_def, c] using hasDerivAt_const y c
  have hc_mul : c * c * (a * b) = (a * b) ^ (1 / 3 : ℝ) := by
    dsimp [c]; rw [← Real.rpow_add hab, ← Real.rpow_add_one hab.ne']; congr 1; norm_num
  rw [dualLift3_def, hder, conicEllipseLift_def]
  change (c • ![a * Real.cos y, b * Real.sin y, 1]) ⨯₃
      (c • ![-a * Real.sin y, b * Real.cos y, 0]) =
    (a * b) ^ (1 / 3 : ℝ) • ![-Real.cos y / a, -Real.sin y / b, 1]
  ext i; match i with
  | 0 =>
    simp only [cross_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← hc_mul]
    field_simp [ha.ne']; ring
  | 1 =>
    simp only [cross_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← hc_mul]
    field_simp [hb.ne']; ring
  | 2 =>
    simp only [cross_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← hc_mul]
    linear_combination c * c * a * b * Real.cos_sq_add_sin_sq y

/-- Pairing `conicEllipseLift a b` with its dual lift yields `cosineTwoFrieze`. -/
theorem tilingFromCurves_conicEllipseLift {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    tilingFromCurves (conicEllipseLift a b) (dualLift3 (conicEllipseLift a b)) =
      cosineTwoFrieze := by
  have hab : 0 < a * b := mul_pos ha hb
  have hrpow : (a * b) ^ (-(1 / 3 : ℝ)) * (a * b) ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hab]; norm_num
  funext ⟨x, y⟩
  rw [tilingFromCurves_apply, dualLift3_conicEllipseLift ha hb y, conicEllipseLift_apply,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hrpow, one_mul,
    cosineTwoFrieze_apply, Real.cos_sub, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [ha.ne', hb.ne']; ring

/-- Self-duality $\Gamma^* \cdot \Gamma = 1 - \cos(x - y)$ of the elliptic conic pairing. -/
theorem tilingFromCurves_dualLift3_conicEllipseLift {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    tilingFromCurves (dualLift3 (conicEllipseLift a b)) (conicEllipseLift a b) =
      cosineTwoFrieze := by
  funext ⟨x, y⟩
  have hxy := congrFun (tilingFromCurves_conicEllipseLift ha hb) (y, x)
  rw [tilingFromCurves_apply] at hxy ⊢
  dsimp only at hxy ⊢
  rw [dotProduct_comm, hxy, cosineTwoFrieze_apply, cosineTwoFrieze_apply, ← Real.cos_neg, neg_sub]

/-- `conicEllipseLift a b` is a convex closed unimodular lift of period $2\pi$. -/
theorem isConvexUnimodularLift3_conicEllipseLift {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsConvexUnimodularLift3 (2 * Real.pi) (conicEllipseLift a b) := by
  rw [← isPositiveClosedContinuousTwoFrieze_tilingFromCurves_iff
      (isClosedUnimodularLift3_conicEllipseLift ha hb),
    tilingFromCurves_conicEllipseLift ha hb, tilingFromCurves_dualLift3_conicEllipseLift ha hb]
  exact isPositiveClosedContinuousTwoFrieze_cosineTwoFrieze

/-- Diagonal quadratic form $Q_{a,b}(v) = b^2 v_0^2 + a^2 v_1^2 - a^2 b^2 v_2^2$ cutting out the
projective ellipse $(a \cos x : b \sin x : 1)$ in $\mathbb{RP}^2$. -/
def conicEllipseQuadric (a b : ℝ) : QuadraticForm ℝ (Fin 3 → ℝ) :=
  Matrix.toQuadraticForm' (Matrix.diagonal ![b ^ 2, a ^ 2, -(a ^ 2 * b ^ 2)])

/-- Definitional unfolding of `conicEllipseQuadric`. -/
theorem conicEllipseQuadric_def (a b : ℝ) :
    conicEllipseQuadric a b =
      Matrix.toQuadraticForm' (Matrix.diagonal ![b ^ 2, a ^ 2, -(a ^ 2 * b ^ 2)]) := by rfl

/-- Pointwise evaluation of `conicEllipseQuadric`. -/
@[simp, grind =]
theorem conicEllipseQuadric_apply (a b : ℝ) (v : Fin 3 → ℝ) :
    conicEllipseQuadric a b v = b ^ 2 * v 0 ^ 2 + a ^ 2 * v 1 ^ 2 - a ^ 2 * b ^ 2 * v 2 ^ 2 := by
  rw [conicEllipseQuadric_def, Matrix.toQuadraticForm'_apply, dotProduct, Fin.sum_univ_three]
  simp [Matrix.mulVec_diagonal]; ring

/-- Nondegeneracy of `conicEllipseQuadric a b` for $a > 0$ and $b > 0$. -/
theorem nondegenerate_conicEllipseQuadric {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (conicEllipseQuadric a b).Nondegenerate := by
  refine QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot ?_
  rw [Submodule.eq_bot_iff]; intro u hu
  have hpol : ∀ v : Fin 3 → ℝ, QuadraticMap.polar (conicEllipseQuadric a b) u v = 0 := fun v ↦ by
    simpa [QuadraticMap.polarBilin_apply_apply] using
      LinearMap.congr_fun (LinearMap.mem_ker.mp hu) v
  have h0 : 2 * b ^ 2 * u 0 = 0 := by
    have hv := hpol ![1, 0, 0]; simp only [QuadraticMap.polar, conicEllipseQuadric_apply] at hv
    dsimp at hv; linarith
  have h1 : 2 * a ^ 2 * u 1 = 0 := by
    have hv := hpol ![0, 1, 0]; simp only [QuadraticMap.polar, conicEllipseQuadric_apply] at hv
    dsimp at hv; linarith
  have h2 : -(2 * a ^ 2 * b ^ 2) * u 2 = 0 := by
    have hv := hpol ![0, 0, 1]; simp only [QuadraticMap.polar, conicEllipseQuadric_apply] at hv
    dsimp at hv; linarith
  have hu0 : u 0 = 0 := (mul_eq_zero.mp h0).resolve_left (by positivity)
  have hu1 : u 1 = 0 := (mul_eq_zero.mp h1).resolve_left (by positivity)
  have hu2 : u 2 = 0 := (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr (by positivity))
  ext i; fin_cases i <;> simp [hu0, hu1, hu2]

/-- `conicEllipseQuadric a b` is nonzero whenever $a > 0$ and $b > 0$. -/
theorem conicEllipseQuadric_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    conicEllipseQuadric a b ≠ 0 := by
  intro h0
  have hv : conicEllipseQuadric a b ![0, 0, 1] = 0 := by rw [h0]; rfl
  simp only [conicEllipseQuadric_apply] at hv; dsimp at hv
  have hab : 0 < a ^ 2 * b ^ 2 := mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb)
  linarith

/-- Every point on the closed projective curve of `conicEllipseLift a b` lies on
`Projectivization.projectiveQuadric (conicEllipseQuadric a b)`. -/
theorem projCurve3OfClosedLift_conicEllipseLift_mem_projectiveQuadric {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (t : AddCircle (2 * Real.pi)) :
    projCurve3OfClosedLift (2 * Real.pi) (conicEllipseLift a b)
        (isClosedUnimodularLift3_conicEllipseLift ha hb) t ∈
      Projectivization.projectiveQuadric (conicEllipseQuadric a b) := by
  refine Quotient.inductionOn t fun x ↦ ?_
  change projCurve3OfClosedLift (2 * Real.pi) (conicEllipseLift a b) _ (x : AddCircle _) ∈ _
  rw [projCurve3OfClosedLift_coe, Projectivization.mk_mem_projectiveQuadric_iff,
    conicEllipseQuadric_apply, conicEllipseLift_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination ((a * b) ^ (-(1 / 3 : ℝ))) ^ 2 * a ^ 2 * b ^ 2 * Real.cos_sq_add_sin_sq x

/-! ### 2. Non-Periodic Power-Law Family and Quadratic Case (`Example 11`, `\label{ex:powers}`) -/

/-- Power-law curve lift
$\Gamma(x) = \left(\frac{x^a}{b - c}, \frac{x^b}{c - a}, \frac{x^c}{a - b}\right)$ on
$(0, \infty)$. -/
def powerCurveLift (a b c : ℝ) (x : ℝ) : Fin 3 → ℝ :=
  ![x ^ a / (b - c), x ^ b / (c - a), x ^ c / (a - b)]

/-- Definitional unfolding of `powerCurveLift`. -/
theorem powerCurveLift_def (a b c : ℝ) (x : ℝ) :
    powerCurveLift a b c x = ![x ^ a / (b - c), x ^ b / (c - a), x ^ c / (a - b)] := by rfl

/-- Pointwise evaluation of `powerCurveLift`. -/
@[simp, grind =]
theorem powerCurveLift_apply (a b c : ℝ) (x : ℝ) :
    powerCurveLift a b c x = ![x ^ a / (b - c), x ^ b / (c - a), x ^ c / (a - b)] := by rfl

/-- Power-law continuous 2-frieze function from Example 11. -/
def powerTwoFrieze (a b c : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ a * p.2 ^ (2 - a) / ((a - b) * (a - c)) +
    p.1 ^ b * p.2 ^ (2 - b) / ((b - c) * (b - a)) +
    p.1 ^ c * p.2 ^ (2 - c) / ((c - a) * (c - b))

/-- Definitional unfolding of `powerTwoFrieze`. -/
theorem powerTwoFrieze_def (a b c : ℝ) (p : ℝ × ℝ) :
    powerTwoFrieze a b c p =
      p.1 ^ a * p.2 ^ (2 - a) / ((a - b) * (a - c)) +
        p.1 ^ b * p.2 ^ (2 - b) / ((b - c) * (b - a)) +
        p.1 ^ c * p.2 ^ (2 - c) / ((c - a) * (c - b)) := by rfl

/-- Pointwise evaluation of `powerTwoFrieze`. -/
@[simp, grind =]
theorem powerTwoFrieze_apply (a b c : ℝ) (p : ℝ × ℝ) :
    powerTwoFrieze a b c p =
      p.1 ^ a * p.2 ^ (2 - a) / ((a - b) * (a - c)) +
        p.1 ^ b * p.2 ^ (2 - b) / ((b - c) * (b - a)) +
        p.1 ^ c * p.2 ^ (2 - c) / ((c - a) * (c - b)) := by rfl

/-- Smoothness of `powerCurveLift a b c` on $(0, \infty)$. -/
theorem contDiffOn_powerCurveLift (a b c : ℝ) :
    ContDiffOn ℝ ∞ (powerCurveLift a b c) (Ioi 0) := by
  rw [contDiffOn_pi]; intro i x hx
  have hne : x ≠ 0 := (mem_Ioi.mp hx).ne'
  fin_cases i
  · exact ((Real.contDiffAt_rpow_const_of_ne (p := a) hne).div_const (b - c)).contDiffWithinAt
  · exact ((Real.contDiffAt_rpow_const_of_ne (p := b) hne).div_const (c - a)).contDiffWithinAt
  · exact ((Real.contDiffAt_rpow_const_of_ne (p := c) hne).div_const (a - b)).contDiffWithinAt

private lemma deriv_powerCurveLift {a b c x : ℝ} (hx : 0 < x) :
    deriv (powerCurveLift a b c) x =
      ![a * x ^ (a - 1) / (b - c), b * x ^ (b - 1) / (c - a), c * x ^ (c - 1) / (a - b)] := by
  refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
  fin_cases i
  · exact (Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).div_const (b - c)
  · exact (Real.hasDerivAt_rpow_const (p := b) (Or.inl hx.ne')).div_const (c - a)
  · exact (Real.hasDerivAt_rpow_const (p := c) (Or.inl hx.ne')).div_const (a - b)

private lemma deriv_deriv_powerCurveLift {a b c x : ℝ} (hx : 0 < x) :
    deriv (deriv (powerCurveLift a b c)) x =
      ![a * (a - 1) * x ^ (a - 2) / (b - c), b * (b - 1) * x ^ (b - 2) / (c - a),
        c * (c - 1) * x ^ (c - 2) / (a - b)] := by
  have hev : deriv (powerCurveLift a b c) =ᶠ[𝓝 x] fun t ↦
      ![a * t ^ (a - 1) / (b - c), b * t ^ (b - 1) / (c - a), c * t ^ (c - 1) / (a - b)] := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using deriv_powerCurveLift ht
  rw [hev.deriv_eq]
  refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
  have hrp : ∀ p d : ℝ, HasDerivAt (fun t : ℝ ↦ p * t ^ (p - 1) / d)
      (p * (p - 1) * x ^ (p - 2) / d) x := fun p d ↦ by
    convert ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')).const_mul p).div_const d
      using 1; rw [show p - 1 - 1 = p - 2 by ring]; ring
  match i with | 0 => exact hrp a (b - c) | 1 => exact hrp b (c - a) | 2 => exact hrp c (a - b)

/-- Unimodularity $\det(\Gamma(x), \Gamma'(x), \Gamma''(x)) = 1$ of `powerCurveLift a b c` on
$(0, \infty)$ when $a, b, c$ are pairwise distinct and $a + b + c = 3$. -/
theorem det3_powerCurveLift_eq_one {a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hsum : a + b + c = 3) {x : ℝ} (hx : 0 < x) :
    det3 (powerCurveLift a b c x) (deriv (powerCurveLift a b c) x)
        (deriv (deriv (powerCurveLift a b c)) x) = 1 := by
  have sub1 : ∀ p : ℝ, x ^ (p - 1) = x ^ p * x⁻¹ := fun p ↦ by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one]
  have sub2 : ∀ p : ℝ, x ^ (p - 2) = x ^ p * (x⁻¹) ^ 2 := fun p ↦ by
    rw [show p - 2 = p + (-2 : ℝ) by ring, Real.rpow_add hx,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast, inv_pow]
  have hprod : x ^ a * x ^ b * x ^ c * (x⁻¹) ^ 3 = 1 := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx, hsum,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero 3 hx.ne')]
  rw [deriv_powerCurveLift hx, deriv_deriv_powerCurveLift hx, powerCurveLift_apply,
    det3_eq_dot_cross, cross_apply, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, sub1, sub2]
  rw [← hprod]
  field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hbc, sub_ne_zero.mpr hca]; ring

/-- Explicit dual lift formula for `powerCurveLift a b c` on $(0, \infty)$ under $a + b + c = 3$. -/
theorem dualLift3_powerCurveLift {a b c : ℝ} (hsum : a + b + c = 3) {y : ℝ} (hy : 0 < y) :
    dualLift3 (powerCurveLift a b c) y =
      ![(c - b) * y ^ (2 - a) / ((a - b) * (c - a)),
        (a - c) * y ^ (2 - b) / ((b - c) * (a - b)),
        (b - a) * y ^ (2 - c) / ((c - a) * (b - c))] := by
  have hp : ∀ u v w : ℝ, u + (v - 1) = w → y ^ u * y ^ (v - 1) = y ^ w :=
    fun u v w h ↦ by rw [← Real.rpow_add hy, h]
  rw [dualLift3_def, deriv_powerCurveLift hy, powerCurveLift_apply]
  ext i; match i with
  | 0 =>
    simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [div_mul_div_comm, div_mul_div_comm, mul_left_comm (y ^ b), mul_left_comm (y ^ c),
      hp b c (2 - a) (by linarith), hp c b (2 - a) (by linarith),
      mul_comm (c - a) (a - b), ← sub_div, ← sub_mul]
  | 1 =>
    simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [div_mul_div_comm, div_mul_div_comm, mul_left_comm (y ^ c), mul_left_comm (y ^ a),
      hp c a (2 - b) (by linarith), hp a c (2 - b) (by linarith),
      mul_comm (a - b) (b - c), ← sub_div, ← sub_mul]
  | 2 =>
    simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [div_mul_div_comm, div_mul_div_comm, mul_left_comm (y ^ a), mul_left_comm (y ^ b),
      hp a b (2 - c) (by linarith), hp b a (2 - c) (by linarith),
      mul_comm (b - c) (c - a), ← sub_div, ← sub_mul]

/-- For $y > 0$ and any $x \in \mathbb{R}$, pairing `powerCurveLift a b c` at $x$ with its dual
lift at $y$ yields `powerTwoFrieze a b c (x, y)`. -/
theorem tilingFromCurves_powerCurveLift_eq_powerTwoFrieze {a b c : ℝ}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hsum : a + b + c = 3)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    tilingFromCurves (powerCurveLift a b c) (dualLift3 (powerCurveLift a b c)) (x, y) =
      powerTwoFrieze a b c (x, y) := by
  rw [tilingFromCurves_apply, dualLift3_powerCurveLift hsum hy, powerCurveLift_apply,
    powerTwoFrieze_apply, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hbc,
    sub_ne_zero.mpr hca, sub_ne_zero.mpr hca.symm]; ring

private lemma partialX_congr_of_isOpen {H₁ H₂ : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (h : ∀ q ∈ O, H₁ q = H₂ q) {p : ℝ × ℝ} (hp : p ∈ O) :
    partialX H₁ p = partialX H₂ p := by
  have hmem : {t : ℝ | (t, p.2) ∈ O} ∈ 𝓝 p.1 :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds hp)
  have hev : (fun t ↦ H₁ (t, p.2)) =ᶠ[𝓝 p.1] (fun t ↦ H₂ (t, p.2)) :=
    eventually_of_mem hmem fun t ht ↦ h (t, p.2) ht
  rw [partialX_def, partialX_def, hev.deriv_eq]

private lemma partialY_congr_of_isOpen {H₁ H₂ : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (h : ∀ q ∈ O, H₁ q = H₂ q) {p : ℝ × ℝ} (hp : p ∈ O) :
    partialY H₁ p = partialY H₂ p := by
  have hmem : {t : ℝ | (p.1, t) ∈ O} ∈ 𝓝 p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hO.mem_nhds hp)
  have hev : (fun t ↦ H₁ (p.1, t)) =ᶠ[𝓝 p.2] (fun t ↦ H₂ (p.1, t)) :=
    eventually_of_mem hmem fun t ht ↦ h (p.1, t) ht
  rw [partialY_def, partialY_def, hev.deriv_eq]

private lemma iterPartial_congr_of_isOpen {H₁ H₂ : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (h : ∀ q ∈ O, H₁ q = H₂ q) (i j : ℕ) {p : ℝ × ℝ} (hp : p ∈ O) :
    iterPartial i j H₁ p = iterPartial i j H₂ p := by
  induction i generalizing p with
  | zero =>
    induction j generalizing p with
    | zero => rw [iterPartial_zero_zero, iterPartial_zero_zero]; exact h p hp
    | succ j ih =>
      rw [iterPartial_zero_succ, iterPartial_zero_succ]
      exact partialY_congr_of_isOpen hO (fun q hq ↦ ih hq) hp
  | succ i ih =>
    rw [iterPartial_succ_left, iterPartial_succ_left]
    exact partialX_congr_of_isOpen hO (fun q hq ↦ ih hq) hp

private lemma contDiffOn_Ioi_iterate_deriv {u : ℝ → Fin 3 → ℝ}
    (hu : ContDiffOn ℝ ∞ u (Ioi 0)) (k : ℕ) :
    ContDiffOn ℝ ∞ (deriv^[k] u) (Ioi 0) := by
  induction k with
  | zero => exact hu
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.deriv_of_isOpen isOpen_Ioi (by simp)

private lemma contDiffOn_Ioi_crossProduct {u v : ℝ → Fin 3 → ℝ}
    (hu : ContDiffOn ℝ ∞ u (Ioi 0)) (hv : ContDiffOn ℝ ∞ v (Ioi 0)) :
    ContDiffOn ℝ ∞ (fun t ↦ u t ⨯₃ v t) (Ioi 0) := by
  have hu' := contDiffOn_pi.mp hu; have hv' := contDiffOn_pi.mp hv
  rw [contDiffOn_pi]; intro i
  match i with
  | 0 => simp only [cross_apply]; exact ((hu' 1).mul (hv' 2)).sub ((hu' 2).mul (hv' 1))
  | 1 => simp only [cross_apply]; exact ((hu' 2).mul (hv' 0)).sub ((hu' 0).mul (hv' 2))
  | 2 => simp only [cross_apply]; exact ((hu' 0).mul (hv' 1)).sub ((hu' 1).mul (hv' 0))

private lemma hasDerivAt_crossProduct_at {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {x : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun t ↦ u t ⨯₃ v t) (u' ⨯₃ v x + u x ⨯₃ v') x := by
  rw [hasDerivAt_pi]; intro i
  have hui := hasDerivAt_pi.mp hu; have hvi := hasDerivAt_pi.mp hv
  have hb : ∀ j k : Fin 3, HasDerivAt (fun t ↦ u t j * v t k - u t k * v t j)
      ((u' j * v x k + u x j * v' k) - (u' k * v x j + u x k * v' j)) x :=
    fun j k ↦ ((hui j).fun_mul (hvi k)).fun_sub ((hui k).fun_mul (hvi j))
  match i with
  | 0 => convert hb 1 2 using 1 <;> [ext t; skip] <;> simp [cross_apply]; ring
  | 1 => convert hb 2 0 using 1 <;> [ext t; skip] <;> simp [cross_apply]; ring
  | 2 => convert hb 0 1 using 1 <;> [ext t; skip] <;> simp [cross_apply]; ring

private lemma deriv_dualLift3_Ioi {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiffOn ℝ ∞ Γ (Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    deriv (dualLift3 Γ) x = Γ x ⨯₃ deriv (deriv Γ) x := by
  have d0 := ((hΓ.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have d1 := (((contDiffOn_Ioi_iterate_deriv hΓ 1).contDiffAt
    (Ioi_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  simp only [Function.iterate_one] at d1
  have hd := hasDerivAt_crossProduct_at d0 d1
  rw [cross_self, zero_add] at hd
  rw [show dualLift3 Γ = fun t ↦ Γ t ⨯₃ deriv Γ t from funext (dualLift3_def Γ)]
  exact hd.deriv

private lemma deriv_deriv_dualLift3_Ioi {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiffOn ℝ ∞ Γ (Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    deriv (deriv (dualLift3 Γ)) x =
      deriv Γ x ⨯₃ deriv (deriv Γ) x + Γ x ⨯₃ deriv (deriv (deriv Γ)) x := by
  have hev : deriv (dualLift3 Γ) =ᶠ[𝓝 x] fun t ↦ Γ t ⨯₃ deriv (deriv Γ) t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using deriv_dualLift3_Ioi hΓ ht
  rw [hev.deriv_eq]
  have d0 := ((hΓ.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have d2 := (((contDiffOn_Ioi_iterate_deriv hΓ 2).contDiffAt
    (Ioi_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at d2
  exact (hasDerivAt_crossProduct_at d0 d2).deriv

private lemma det3_dualLift3_Ioi {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiffOn ℝ ∞ Γ (Ioi 0))
    {y : ℝ} (hy : 0 < y) (hdet : det3 (Γ y) (deriv Γ y) (deriv (deriv Γ) y) = 1) :
    det3 (dualLift3 Γ y) (deriv (dualLift3 Γ) y) (deriv (deriv (dualLift3 Γ)) y) = 1 := by
  rw [dualLift3_def, deriv_dualLift3_Ioi hΓ hy, deriv_deriv_dualLift3_Ioi hΓ hy,
    det3_add_right, det3_cross_eq, hdet, one_pow]
  have hvan : det3 (Γ y ⨯₃ deriv Γ y) (Γ y ⨯₃ deriv (deriv Γ) y)
      (Γ y ⨯₃ deriv (deriv (deriv Γ)) y) = 0 := by
    rw [det3_cycle, det3_cycle, det3_eq_dot_cross, cross_cross_eq_det3_smul, dotProduct_smul,
      dotProduct_comm, dot_self_cross, smul_zero]
  linarith

private lemma iterPartial_tilingFromCurves_Ioi {g₁ g₂ : ℝ → Fin 3 → ℝ}
    (hg₁ : ContDiffOn ℝ ∞ g₁ (Ioi 0)) (hg₂ : ContDiffOn ℝ ∞ g₂ (Ioi 0))
    (i j : ℕ) {p : ℝ × ℝ} (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :
    iterPartial i j (tilingFromCurves g₁ g₂) p = deriv^[i] g₁ p.1 ⬝ᵥ deriv^[j] g₂ p.2 := by
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  induction i generalizing p with
  | zero =>
    induction j generalizing p with
    | zero => simp [tilingFromCurves_apply]
    | succ j ih =>
      rw [iterPartial_zero_succ, partialY_congr_of_isOpen hO (fun q hq ↦ ih hq) hp,
        Function.iterate_zero, id_eq, Function.iterate_succ_apply', partialY_def]
      have hd := hasDerivAt_pi.mp (((contDiffOn_Ioi_iterate_deriv hg₂ j).contDiffAt
        (Ioi_mem_nhds hp.2)).differentiableAt (by simp)).hasDerivAt
      exact (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
        (hd k).const_mul (g₁ p.1 k)).deriv
  | succ i ih =>
    rw [iterPartial_succ_left, partialX_congr_of_isOpen hO (fun q hq ↦ ih hq) hp,
      Function.iterate_succ_apply', partialX_def]
    have hd := hasDerivAt_pi.mp (((contDiffOn_Ioi_iterate_deriv hg₁ i).contDiffAt
      (Ioi_mem_nhds hp.1)).differentiableAt (by simp)).hasDerivAt
    exact (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (hd k).mul_const (deriv^[j] g₂ p.2 k)).deriv

private lemma iterPartial_powerTwoFrieze {a b c : ℝ}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hsum : a + b + c = 3)
    (i j : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    iterPartial i j (powerTwoFrieze a b c) (x, y) =
      deriv^[i] (powerCurveLift a b c) x ⬝ᵥ
        deriv^[j] (dualLift3 (powerCurveLift a b c)) y := by
  let Γ := powerCurveLift a b c
  have hΓ : ContDiffOn ℝ ∞ Γ (Ioi 0) := contDiffOn_powerCurveLift a b c
  have hΔ : ContDiffOn ℝ ∞ (dualLift3 Γ) (Ioi 0) := by
    rw [show dualLift3 Γ = fun t ↦ Γ t ⨯₃ deriv Γ t from funext (dualLift3_def Γ)]
    exact contDiffOn_Ioi_crossProduct hΓ (contDiffOn_Ioi_iterate_deriv hΓ 1)
  have heq : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      powerTwoFrieze a b c q = tilingFromCurves Γ (dualLift3 Γ) q :=
    fun q hq ↦ (tilingFromCurves_powerCurveLift_eq_powerTwoFrieze hab hbc hca hsum q.1 hq.2).symm
  have hp : (x, y) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨hx, hy⟩
  exact (iterPartial_congr_of_isOpen (isOpen_Ioi.prod isOpen_Ioi) heq i j hp).trans
    (iterPartial_tilingFromCurves_Ioi hΓ hΔ i j hp)

/-- On $(0, \infty) \times (0, \infty)$, `powerTwoFrieze a b c` has unit $3 \times 3$ mixed
Wronskian determinant $W_2(F)(x, y) = 1$ whenever $a, b, c$ are pairwise distinct and
$a + b + c = 3$. -/
theorem wronskianDet_two_powerTwoFrieze {a b c : ℝ}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hsum : a + b + c = 3)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    wronskianDet 2 (powerTwoFrieze a b c) (x, y) = 1 := by
  let Γ := powerCurveLift a b c; let Δ := dualLift3 Γ
  have hmat : wronskianMatrix 2 (powerTwoFrieze a b c) (x, y) =
      Matrix.of (fun j k : Fin 3 ↦ deriv^[j.1] Δ y k) *
        Matrix.of (fun k i : Fin 3 ↦ deriv^[i.1] Γ x k) := by
    ext j i
    rw [wronskianMatrix_apply, iterPartial_powerTwoFrieze hab hbc hca hsum i.1 j.1 hx hy,
      Matrix.mul_apply, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [wronskianDet_def, hmat, Matrix.det_mul]
  have hV : (Matrix.of fun j k : Fin 3 ↦ deriv^[j.1] Δ y k).det = 1 := by
    have hr : (Matrix.of fun j k : Fin 3 ↦ deriv^[j.1] Δ y k) =
        ![Δ y, deriv Δ y, deriv (deriv Δ) y] := by ext j k; fin_cases j <;> simp
    rw [hr, ← det3_def]
    exact det3_dualLift3_Ioi (contDiffOn_powerCurveLift a b c) hy
      (det3_powerCurveLift_eq_one hab hbc hca hsum hy)
  have hU : (Matrix.of fun k i : Fin 3 ↦ deriv^[i.1] Γ x k).det = 1 := by
    rw [← Matrix.det_transpose]
    have hr : (Matrix.of fun k i : Fin 3 ↦ deriv^[i.1] Γ x k)ᵀ =
        ![Γ x, deriv Γ x, deriv (deriv Γ) x] := by ext i k; fin_cases i <;> simp
    rw [hr, ← det3_def]; exact det3_powerCurveLift_eq_one hab hbc hca hsum hx
  rw [hV, hU, mul_one]

/-- On $(0, \infty) \times (0, \infty)$, the continuous 2-frieze partner of `powerTwoFrieze a b c`
equals the swapped function $(x, y) \mapsto \mathrm{powerTwoFrieze}\, a\, b\, c\, (y, x)$. -/
theorem twoFriezePartner_powerTwoFrieze {a b c : ℝ}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hsum : a + b + c = 3)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    twoFriezePartner (powerTwoFrieze a b c) (x, y) = powerTwoFrieze a b c (y, x) := by
  let Γ := powerCurveLift a b c; let Δ := dualLift3 Γ
  let ip := fun i j ↦ iterPartial_powerTwoFrieze hab hbc hca hsum i j hx hy
  have h00 := ip 0 0; have h10 := ip 1 0; have h01 := ip 0 1; have h11 := ip 1 1
  simp only [iterPartial_zero_zero, iterPartial_succ_left, iterPartial_zero_succ,
    Function.iterate_zero, id_eq, Function.iterate_one] at h00 h10 h01 h11
  have hpartner : twoFriezePartner (powerTwoFrieze a b c) (x, y) =
      (Γ x ⨯₃ deriv Γ x) ⬝ᵥ (Δ y ⨯₃ deriv Δ y) := by
    rw [twoFriezePartner_def, h00, h10, h01, h11, cross_dot_cross]; ring
  have hΔdual : Δ y ⨯₃ deriv Δ y = Γ y := by
    dsimp [Δ]; rw [deriv_dualLift3_Ioi (contDiffOn_powerCurveLift a b c) hy, dualLift3_def,
      cross_cross_eq_det3_smul, det3_powerCurveLift_eq_one hab hbc hca hsum hy, one_smul]
  rw [hpartner, hΔdual, ← dualLift3_def, dotProduct_comm,
    ← tilingFromCurves_apply Γ (dualLift3 Γ) (y, x)]
  exact tilingFromCurves_powerCurveLift_eq_powerTwoFrieze hab hbc hca hsum y hx

/-- On the positive diagonal $x > 0$, `powerTwoFrieze a b c` satisfies all six upper continuous
2-frieze boundary conditions ($F = F_x = F_y = 0$, $F_{xx} = F_{yy} = 1$, $F_{xy} = -1$). -/
theorem powerTwoFrieze_pos_diag_boundary {a b c : ℝ}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hsum : a + b + c = 3) {x : ℝ} (hx : 0 < x) :
    let F := powerTwoFrieze a b c
    F (x, x) = 0 ∧ partialX F (x, x) = 0 ∧ partialY F (x, x) = 0 ∧
      partialX (partialX F) (x, x) = 1 ∧ partialY (partialY F) (x, x) = 1 ∧
      partialX (partialY F) (x, x) = -1 := by
  dsimp only
  let Γ := powerCurveLift a b c; have hΓ := contDiffOn_powerCurveLift a b c
  let ip := fun i j ↦ iterPartial_powerTwoFrieze hab hbc hca hsum i j hx hx
  have p00 := ip 0 0; have p10 := ip 1 0; have p01 := ip 0 1
  have p20 := ip 2 0; have p02 := ip 0 2; have p11 := ip 1 1
  simp only [iterPartial_zero_zero, iterPartial_succ_left, iterPartial_zero_succ,
    Function.iterate_succ_apply', Function.iterate_zero, id_eq] at p00 p10 p01 p20 p02 p11
  have hdet := det3_powerCurveLift_eq_one hab hbc hca hsum hx
  rw [p00, p10, p01, p20, p02, p11]
  refine ⟨by rw [dotProduct_comm]; exact dualLift3_dot_self Γ x,
    by rw [dotProduct_comm]; exact dualLift3_dot_deriv Γ x,
    by rw [deriv_dualLift3_Ioi hΓ hx, dot_self_cross],
    by rw [dualLift3_def, ← det3_eq_dot_cross, det3_cycle, hdet],
    by rw [deriv_deriv_dualLift3_Ioi hΓ hx, dotProduct_add, ← det3_eq_dot_cross, hdet,
        dot_self_cross, add_zero],
    by rw [deriv_dualLift3_Ioi hΓ hx, ← det3_eq_dot_cross, det3_swap_left, hdet]⟩

/-- Quadratic continuous 2-frieze $F(x, y) = \frac{x^2}{2} - x y + \frac{y^2}{2}$ corresponding to
$(a, b, c) = (2, 1, 0)$ in Example 11. -/
def quadraticPowerTwoFrieze (p : ℝ × ℝ) : ℝ := p.1 ^ 2 / 2 - p.1 * p.2 + p.2 ^ 2 / 2

/-- Definitional unfolding of `quadraticPowerTwoFrieze`. -/
theorem quadraticPowerTwoFrieze_def (p : ℝ × ℝ) :
    quadraticPowerTwoFrieze p = p.1 ^ 2 / 2 - p.1 * p.2 + p.2 ^ 2 / 2 := by rfl

/-- Pointwise evaluation of `quadraticPowerTwoFrieze`. -/
@[simp, grind =]
theorem quadraticPowerTwoFrieze_apply (p : ℝ × ℝ) :
    quadraticPowerTwoFrieze p = p.1 ^ 2 / 2 - p.1 * p.2 + p.2 ^ 2 / 2 := by rfl

/-- Specializing `powerTwoFrieze` to $(a, b, c) = (2, 1, 0)$ recovers `quadraticPowerTwoFrieze`. -/
theorem powerTwoFrieze_two_one_zero (p : ℝ × ℝ) :
    powerTwoFrieze 2 1 0 p = quadraticPowerTwoFrieze p := by
  rw [powerTwoFrieze_apply, quadraticPowerTwoFrieze_apply]; norm_num [Real.rpow_two]; ring

private def quadraticCurveLift (x : ℝ) : Fin 3 → ℝ := ![x ^ 2 / 2, -x, 1]

private lemma deriv_quadraticCurveLift : deriv quadraticCurveLift = fun x ↦ ![x, -1, 0] := by
  funext x; refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
  match i with
  | 0 => dsimp [quadraticCurveLift]; convert (hasDerivAt_pow 2 x).div_const 2 using 1; norm_num
  | 1 => exact (hasDerivAt_id x).neg
  | 2 => exact hasDerivAt_const x 1

private lemma isUnimodularLift3_quadraticCurveLift : IsUnimodularLift3 quadraticCurveLift := by
  have hd2 : deriv (deriv quadraticCurveLift) = fun _ ↦ ![1, 0, 0] := by
    rw [deriv_quadraticCurveLift]; funext x; refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
    fin_cases i <;>
      [exact hasDerivAt_id x; exact hasDerivAt_const x (-1); exact hasDerivAt_const x 0]
  rw [isUnimodularLift3_iff]
  refine ⟨contDiff_pi.mpr fun i ↦ ?_, fun x ↦ ?_⟩
  · fin_cases i <;>
      [exact (contDiff_id.pow 2).div_const 2; exact contDiff_id.neg; exact contDiff_const]
  · rw [congrFun hd2 x, congrFun deriv_quadraticCurveLift x, quadraticCurveLift,
      det3_eq_dot_cross, cross_apply, dotProduct, Fin.sum_univ_three]; simp

private lemma tilingFromCurves_quadraticCurveLift :
    tilingFromCurves quadraticCurveLift (dualLift3 quadraticCurveLift) =
      quadraticPowerTwoFrieze := by
  funext ⟨x, y⟩
  rw [tilingFromCurves_apply, dualLift3_def, congrFun deriv_quadraticCurveLift y,
    quadraticCurveLift, quadraticCurveLift, quadraticPowerTwoFrieze_apply, dotProduct,
    Fin.sum_univ_three]
  simp [cross_apply]; ring

/-- `quadraticPowerTwoFrieze` is globally a tame continuous $\mathrm{SL}_3$-tiling. -/
theorem isTameContinuousSL3Tiling_quadraticPowerTwoFrieze :
    IsTameContinuousSL3Tiling quadraticPowerTwoFrieze := by
  rw [← tilingFromCurves_quadraticCurveLift]
  exact isTameContinuousSL3Tiling_tilingFromCurves isUnimodularLift3_quadraticCurveLift
    isUnimodularLift3_quadraticCurveLift.dualLift3

/-- Global self-duality $\mathcal{P}(F) = F$ of `quadraticPowerTwoFrieze`. -/
theorem twoFriezePartner_quadraticPowerTwoFrieze :
    twoFriezePartner quadraticPowerTwoFrieze = quadraticPowerTwoFrieze := by
  rw [← tilingFromCurves_quadraticCurveLift,
    twoFriezePartner_tilingFromCurves isUnimodularLift3_quadraticCurveLift
      isUnimodularLift3_quadraticCurveLift.dualLift3,
    isUnimodularLift3_quadraticCurveLift.dualLift3_dualLift3]
  funext ⟨x, y⟩
  have hxy := congrFun tilingFromCurves_quadraticCurveLift (y, x)
  rw [tilingFromCurves_apply] at hxy ⊢; dsimp only at hxy ⊢
  rw [dotProduct_comm, hxy, tilingFromCurves_quadraticCurveLift, quadraticPowerTwoFrieze_apply,
    quadraticPowerTwoFrieze_apply]; dsimp only; ring

/-- `quadraticPowerTwoFrieze` globally satisfies the upper continuous 2-frieze boundary
conditions. -/
theorem hasTwoFriezeBoundary_quadraticPowerTwoFrieze :
    HasTwoFriezeBoundary quadraticPowerTwoFrieze := by
  rw [← tilingFromCurves_quadraticCurveLift, hasTwoFriezeBoundary_iff]
  have hΓ := isUnimodularLift3_quadraticCurveLift; have hΓs := hΓ.dualLift3
  intro x
  let ip := fun i j ↦ iterPartial_tilingFromCurves hΓ.contDiff hΓs.contDiff i j (x, x)
  have p10 := ip 1 0; have p01 := ip 0 1; have p20 := ip 2 0; have p02 := ip 0 2; have p11 := ip 1 1
  simp only [iterPartial_zero_zero, iterPartial_succ_left, iterPartial_zero_succ,
    Function.iterate_succ_apply', Function.iterate_zero, id_eq] at p10 p01 p20 p02 p11
  rw [p10, p01, p20, p02, p11, tilingFromCurves_apply]
  refine ⟨by rw [dotProduct_comm]; exact dualLift3_dot_self _ x,
    by rw [dotProduct_comm]; exact dualLift3_dot_deriv _ x,
    by rw [deriv_dualLift3 hΓ.contDiff x, dot_self_cross],
    by rw [dotProduct_comm]; exact hΓ.dualLift3_dot_deriv_deriv x,
    by rw [deriv_deriv_dualLift3 hΓ.contDiff x, dotProduct_add, ← det3_eq_dot_cross,
        hΓ.det3_eq_one x, dot_self_cross, add_zero],
    by rw [deriv_dualLift3 hΓ.contDiff x, ← det3_eq_dot_cross, det3_swap_left, hΓ.det3_eq_one x]⟩

/-- Non-periodicity of `quadraticPowerTwoFrieze` for every $T > 0$. -/
theorem not_isDoublyPeriodic_quadraticPowerTwoFrieze {T : ℝ} (hT : 0 < T) :
    ¬ IsDoublyPeriodic T quadraticPowerTwoFrieze := by
  rw [isDoublyPeriodic_iff]; intro hper
  have h0 := (hper 0 0).1
  simp only [zero_add, quadraticPowerTwoFrieze_apply] at h0
  nlinarith [sq_pos_of_pos hT]

/-! ### 3. Self-Dual Closed Continuous 2-Friezes and Conics (`Lemma 12`, `\label{lm:sdual}`) -/

/-- Projective length invariant $h(x) = \frac{1}{2} q'(x) - r(x)$ of a curve lift
$\Gamma : \mathbb{R} \to \mathbb{R}^3$ satisfying $\Gamma''' + q \Gamma' + r \Gamma = 0$
(matching $h = v - \frac{1}{2} k'$ under $\Gamma''' = k \Gamma' + v \Gamma$, $k = -q, v = -r$). -/
def projLengthInvariant (Γ : ℝ → Fin 3 → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * deriv (odeCoeffQ3 Γ) x - odeCoeffR3 Γ x

/-- Definitional unfolding of `projLengthInvariant`. -/
theorem projLengthInvariant_def (Γ : ℝ → Fin 3 → ℝ) (x : ℝ) :
    projLengthInvariant Γ x = (1 / 2 : ℝ) * deriv (odeCoeffQ3 Γ) x - odeCoeffR3 Γ x := by rfl

/-- Pointwise evaluation of `projLengthInvariant`. -/
@[simp, grind =]
theorem projLengthInvariant_apply (Γ : ℝ → Fin 3 → ℝ) (x : ℝ) :
    projLengthInvariant Γ x = (1 / 2 : ℝ) * deriv (odeCoeffQ3 Γ) x - odeCoeffR3 Γ x := by rfl

/-- Smoothness of `projLengthInvariant Γ` for smooth `Γ`. -/
theorem contDiff_projLengthInvariant {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ) :
    ContDiff ℝ ∞ (projLengthInvariant Γ) :=
  (contDiff_const.mul ((contDiff_odeCoeffQ3 hΓ).iterate_deriv 1)).sub (contDiff_odeCoeffR3 hΓ)

/-- $\mathrm{SL}_3(\mathbb{R})$ invariance of `projLengthInvariant`. -/
theorem projLengthInvariant_sl3_smul (g : SL(3, ℝ)) {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (x : ℝ) :
    projLengthInvariant (fun t ↦ g • Γ t) x = projLengthInvariant Γ x := by
  have hq : odeCoeffQ3 (fun t ↦ g • Γ t) = odeCoeffQ3 Γ := funext (odeCoeffQ3_sl3_smul g hΓ)
  rw [projLengthInvariant_def, projLengthInvariant_def, hq, odeCoeffR3_sl3_smul g hΓ x]

/-- Determinant reformulation (`\label{eq:sdual}`) of self-duality
$\Gamma \cdot \Gamma^* = \Gamma^* \cdot \Gamma$:
$\det(\Gamma(x), \Gamma(y), \Gamma'(y)) = \det(\Gamma(y), \Gamma(x), \Gamma'(x))$ for all $x, y$. -/
theorem tilingFromCurves_selfDual_iff_det3 (Γ : ℝ → Fin 3 → ℝ) :
    tilingFromCurves Γ (dualLift3 Γ) = tilingFromCurves (dualLift3 Γ) Γ ↔
      ∀ x y : ℝ, det3 (Γ x) (Γ y) (deriv Γ y) = det3 (Γ y) (Γ x) (deriv Γ x) := by
  refine ⟨fun heq x y ↦ ?_, fun hdet ↦ funext fun ⟨x, y⟩ ↦ ?_⟩
  · have hxy := congrFun heq (x, y)
    rwa [tilingFromCurves_apply, tilingFromCurves_apply, dotProduct_comm (dualLift3 Γ x),
      dualLift3_def, dualLift3_def, ← det3_eq_dot_cross, ← det3_eq_dot_cross] at hxy
  · rw [tilingFromCurves_apply, tilingFromCurves_apply, dotProduct_comm (dualLift3 Γ x),
      dualLift3_def, dualLift3_def, ← det3_eq_dot_cross, ← det3_eq_dot_cross]
    exact hdet x y

private lemma hasDerivAt_dotProduct_at {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {x : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun t ↦ u t ⬝ᵥ v t) (u' ⬝ᵥ v x + u x ⬝ᵥ v') x := by
  have hui := hasDerivAt_pi.mp hu; have hvi := hasDerivAt_pi.mp hv
  simpa [dotProduct, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hui i).fun_mul (hvi i)

private lemma hasDerivAt_det3_at {u v w : ℝ → Fin 3 → ℝ} {u' v' w' : Fin 3 → ℝ} {x : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) (hw : HasDerivAt w w' x) :
    HasDerivAt (fun t ↦ det3 (u t) (v t) (w t))
      (det3 u' (v x) (w x) + det3 (u x) v' (w x) + det3 (u x) (v x) w') x := by
  rw [show (fun t ↦ det3 (u t) (v t) (w t)) = fun t ↦ u t ⬝ᵥ (v t ⨯₃ w t) from
    funext fun _ ↦ det3_eq_dot_cross _ _ _]
  convert hasDerivAt_dotProduct_at hu (hasDerivAt_crossProduct_at hv hw) using 1
  simp only [det3_eq_dot_cross, dotProduct_add]; ring

private lemma iterate_deriv_sub_smooth {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) (k : ℕ) :
    deriv^[k] (fun y ↦ f₁ y - f₂ y) = fun y ↦ deriv^[k] f₁ y - deriv^[k] f₂ y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext y; rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact deriv_fun_sub ((hf₁.iterate_deriv k).differentiable (by simp) y)
      ((hf₂.iterate_deriv k).differentiable (by simp) y)

private lemma iterate_deriv_dot_const_right {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ)
    (c : Fin 3 → ℝ) (k : ℕ) (y : ℝ) :
    deriv^[k] (fun t ↦ Γ t ⬝ᵥ c) y = deriv^[k] Γ y ⬝ᵥ c := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', funext ih, Function.iterate_succ_apply']
    have hd := hasDerivAt_pi.mp ((hΓ.iterate_deriv k).differentiable (by simp) y).hasDerivAt
    exact (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hd i).mul_const (c i)).deriv

private lemma deriv_lin_comb2 {a f b g : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b) (hg : ContDiff ℝ ∞ g) :
    deriv (fun y ↦ a y * f y + b y * g y) =
      fun y ↦ deriv a y * f y + a y * deriv f y + (deriv b y * g y + b y * deriv g y) :=
  funext fun y ↦ ((((ha.differentiable (by simp) y).hasDerivAt.fun_mul
    (hf.differentiable (by simp) y).hasDerivAt).fun_add
      ((hb.differentiable (by simp) y).hasDerivAt.fun_mul
        (hg.differentiable (by simp) y).hasDerivAt)).deriv)

/-- Fifth-order Taylor derivative identity for `\label{eq:sdual}` (line 524):
$\left.\frac{d^5}{dy^5}\right|_{y = x} \big(\det(\Gamma(x), \Gamma(y), \Gamma'(y)) -
\det(\Gamma(y), \Gamma(x), \Gamma'(x))\big) = -2 h(x)$. -/
theorem iterate_deriv_five_det3_sub_eq {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ) (x : ℝ) :
    deriv^[5] (fun y ↦ det3 (Γ x) (Γ y) (deriv Γ y) - det3 (Γ y) (Γ x) (deriv Γ x)) x =
      -2 * projLengthInvariant Γ x := by
  let q := odeCoeffQ3 Γ; let r := odeCoeffR3 Γ
  have hq : ContDiff ℝ ∞ q := contDiff_odeCoeffQ3 hΓ.contDiff
  have hr : ContDiff ℝ ∞ r := contDiff_odeCoeffR3 hΓ.contDiff
  have hode : ∀ y : ℝ, deriv (deriv (deriv Γ)) y = (-q y) • deriv Γ y + (-r y) • Γ y := fun y ↦ by
    ext i; have hi := congrFun (hΓ.ode_eq_zero y) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, q, r] at hi ⊢; linarith
  let f₁ : ℝ → ℝ := fun y ↦ det3 (Γ x) (Γ y) (deriv Γ y)
  let g₁ : ℝ → ℝ := fun y ↦ det3 (Γ x) (deriv Γ y) (deriv (deriv Γ) y)
  let f₂ : ℝ → ℝ := fun y ↦ det3 (Γ y) (Γ x) (deriv Γ x)
  have hf₁_sm : ContDiff ℝ ∞ f₁ := by
    rw [show f₁ = fun y ↦ Γ x ⬝ᵥ dualLift3 Γ y from
      funext fun y ↦ by dsimp [f₁]; rw [det3_eq_dot_cross, dualLift3_def]]
    exact ContDiff.sum fun i _ ↦
      contDiff_const.mul ((contDiff_pi.mp (contDiff_dualLift3 hΓ.contDiff)) i)
  have hf₂_eq : f₂ = fun y ↦ Γ y ⬝ᵥ dualLift3 Γ x :=
    funext fun y ↦ by dsimp [f₂]; rw [det3_eq_dot_cross, dualLift3_def]
  have hf₂_sm : ContDiff ℝ ∞ f₂ := by
    rw [hf₂_eq]; exact ContDiff.sum fun i _ ↦ ((contDiff_pi.mp hΓ.contDiff) i).mul contDiff_const
  have hf₁_x : f₁ x = 0 := det3_self_left _ _
  have hg₁_x : g₁ x = 1 := hΓ.det3_eq_one x
  have hf₁_d1 : deriv f₁ = fun y ↦ det3 (Γ x) (Γ y) (deriv (deriv Γ) y) := funext fun y ↦ by
    have d0 := (hΓ.contDiff.differentiable (by simp) y).hasDerivAt
    have d1 : HasDerivAt (deriv Γ) (deriv (deriv Γ) y) y := by
      simpa using ((hΓ.contDiff.iterate_deriv 1).differentiable (by simp) y).hasDerivAt
    have hd := hasDerivAt_det3_at (hasDerivAt_const y (Γ x)) d0 d1
    rw [det3_eq_dot_cross 0, zero_dotProduct, det3_self_right, zero_add, zero_add] at hd
    exact hd.deriv
  have hf₁_d1_x : deriv f₁ x = 0 := by rw [hf₁_d1]; exact det3_self_left _ _
  have hf₁_d2 : deriv (deriv f₁) = fun y ↦ g₁ y - q y * f₁ y := by
    rw [hf₁_d1]; funext y
    have d0 := (hΓ.contDiff.differentiable (by simp) y).hasDerivAt
    have d2 : HasDerivAt (deriv (deriv Γ)) (deriv (deriv (deriv Γ)) y) y := by
      simpa [Function.iterate_succ_apply'] using
        ((hΓ.contDiff.iterate_deriv 2).differentiable (by simp) y).hasDerivAt
    rw [(hasDerivAt_det3_at (hasDerivAt_const y (Γ x)) d0 d2).deriv, hode y,
      det3_eq_dot_cross 0, zero_dotProduct, zero_add, det3_add_right, det3_smul_right,
      det3_smul_right, det3_self_right]; dsimp [g₁, f₁]; ring
  have hf₁_d2_x : deriv (deriv f₁) x = 1 := by rw [congrFun hf₁_d2 x, hg₁_x, hf₁_x]; ring
  have hg₁_d1 : deriv g₁ = fun y ↦ r y * f₁ y := funext fun y ↦ by
    have d1 : HasDerivAt (deriv Γ) (deriv (deriv Γ) y) y := by
      simpa using ((hΓ.contDiff.iterate_deriv 1).differentiable (by simp) y).hasDerivAt
    have d2 : HasDerivAt (deriv (deriv Γ)) (deriv (deriv (deriv Γ)) y) y := by
      simpa [Function.iterate_succ_apply'] using
        ((hΓ.contDiff.iterate_deriv 2).differentiable (by simp) y).hasDerivAt
    dsimp [g₁]; rw [(hasDerivAt_det3_at (hasDerivAt_const y (Γ x)) d1 d2).deriv, hode y,
      det3_eq_dot_cross 0, zero_dotProduct, det3_self_right, zero_add, zero_add, det3_add_right,
      det3_smul_right, det3_smul_right, det3_self_right,
      det3_swap_right (Γ x) (Γ y) (deriv Γ y)]; dsimp [f₁]; ring
  have hg₁_sm : ContDiff ℝ ∞ g₁ := by
    rw [show g₁ = fun y ↦ deriv (deriv f₁) y + q y * f₁ y from
      funext fun y ↦ by rw [congrFun hf₁_d2 y]; ring]
    exact (hf₁_sm.iterate_deriv 2).add (hq.mul hf₁_sm)
  let a : ℝ → ℝ := fun y ↦ r y - deriv q y
  have hdq_sm : ContDiff ℝ ∞ (deriv q) := hq.iterate_deriv 1
  have ha_sm : ContDiff ℝ ∞ a := hr.sub hdq_sm
  have hda_sm : ContDiff ℝ ∞ (deriv a) := ha_sm.iterate_deriv 1
  have hdf₁_sm : ContDiff ℝ ∞ (deriv f₁) := hf₁_sm.iterate_deriv 1
  have hd2f₁_sm : ContDiff ℝ ∞ (deriv (deriv f₁)) := hf₁_sm.iterate_deriv 2
  have hf₁_d3 : deriv (deriv (deriv f₁)) = fun y ↦ a y * f₁ y + (-q y) * deriv f₁ y := by
    rw [show deriv (deriv f₁) = fun y ↦ 1 * g₁ y + (-q y) * f₁ y from
      funext fun y ↦ by rw [congrFun hf₁_d2 y]; ring]
    rw [deriv_lin_comb2 contDiff_const hg₁_sm hq.neg hf₁_sm]; funext y
    rw [deriv_const, deriv.fun_neg, congrFun hg₁_d1 y]; dsimp [a]; ring
  have hf₁_d3_x : deriv (deriv (deriv f₁)) x = 0 := by rw [congrFun hf₁_d3 x, hf₁_x, hf₁_d1_x]; ring
  have hf₁_d4 : deriv (deriv (deriv (deriv f₁))) = fun y ↦
      deriv a y * f₁ y + ((a y - deriv q y) * deriv f₁ y + (-q y) * deriv (deriv f₁) y) := by
    rw [hf₁_d3, deriv_lin_comb2 ha_sm hf₁_sm hq.neg hdf₁_sm]; funext y
    rw [deriv.fun_neg]; ring
  have hf₁_d5_x : deriv^[5] f₁ x = r x - 3 * deriv q x := by
    change deriv (deriv (deriv (deriv (deriv f₁)))) x = _
    rw [hf₁_d4, deriv_fun_add ((hda_sm.mul hf₁_sm).differentiable (by simp) x)
        ((((ha_sm.sub hdq_sm).mul hdf₁_sm).add (hq.neg.mul hd2f₁_sm)).differentiable (by simp) x),
      deriv_fun_mul (hda_sm.differentiable (by simp) x) (hf₁_sm.differentiable (by simp) x),
      congrFun (deriv_lin_comb2 (ha_sm.sub hdq_sm) hdf₁_sm hq.neg hd2f₁_sm) x]
    rw [deriv.fun_neg, hf₁_x, hf₁_d1_x, hf₁_d2_x, hf₁_d3_x]; dsimp [a]; ring
  have hf₂_x : f₂ x = 0 := det3_self_left _ _
  have hf₂_d1_x : deriv f₂ x = 0 := by
    simpa [hf₂_eq, Function.iterate_one, dotProduct_comm] using
      (iterate_deriv_dot_const_right hΓ.contDiff (dualLift3 Γ x) 1 x).trans
        (dotProduct_comm _ _ |>.trans (dualLift3_dot_deriv Γ x))
  have hf₂_d2_x : deriv (deriv f₂) x = 1 := by
    have hd := iterate_deriv_dot_const_right hΓ.contDiff (dualLift3 Γ x) 2 x
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hd
    rw [hf₂_eq, hd, dotProduct_comm]; exact hΓ.dualLift3_dot_deriv_deriv x
  have hf₂_d3 : deriv (deriv (deriv f₂)) = fun y ↦ (-q y) * deriv f₂ y + (-r y) * f₂ y := by
    funext y
    have hd1 := iterate_deriv_dot_const_right hΓ.contDiff (dualLift3 Γ x) 1 y
    have hd3 := iterate_deriv_dot_const_right hΓ.contDiff (dualLift3 Γ x) 3 y
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hd1 hd3
    conv_lhs => rw [hf₂_eq]
    rw [hd3, hode y, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, ← hd1, ← hf₂_eq, ← congrFun hf₂_eq y]
  have hf₂_d3_x : deriv (deriv (deriv f₂)) x = 0 := by rw [congrFun hf₂_d3 x, hf₂_x, hf₂_d1_x]; ring
  let b : ℝ → ℝ := fun y ↦ -(deriv q y + r y)
  have hb_sm : ContDiff ℝ ∞ b := (hdq_sm.add hr).neg
  have hdr_sm : ContDiff ℝ ∞ (deriv r) := hr.iterate_deriv 1
  have hdf₂_sm : ContDiff ℝ ∞ (deriv f₂) := hf₂_sm.iterate_deriv 1
  have hd2f₂_sm : ContDiff ℝ ∞ (deriv (deriv f₂)) := hf₂_sm.iterate_deriv 2
  have hf₂_d4 : deriv (deriv (deriv (deriv f₂))) =
      fun y ↦ (-deriv r y) * f₂ y + (b y * deriv f₂ y + (-q y) * deriv (deriv f₂) y) := by
    rw [hf₂_d3, deriv_lin_comb2 hq.neg hdf₂_sm hr.neg hf₂_sm]; funext y
    rw [deriv.fun_neg, deriv.fun_neg]; dsimp [b]; ring
  have hf₂_d5_x : deriv^[5] f₂ x = -2 * deriv q x - r x := by
    change deriv (deriv (deriv (deriv (deriv f₂)))) x = _
    rw [hf₂_d4, deriv_fun_add ((hdr_sm.neg.mul hf₂_sm).differentiable (by simp) x)
        (((hb_sm.mul hdf₂_sm).add (hq.neg.mul hd2f₂_sm)).differentiable (by simp) x),
      deriv_fun_mul (hdr_sm.neg.differentiable (by simp) x) (hf₂_sm.differentiable (by simp) x),
      congrFun (deriv_lin_comb2 hb_sm hdf₂_sm hq.neg hd2f₂_sm) x]
    have hdqn : deriv (fun y ↦ -q y) x = -deriv q x := by rw [deriv.fun_neg]
    rw [deriv.fun_neg, hdqn, hf₂_x, hf₂_d1_x, hf₂_d2_x, hf₂_d3_x]; dsimp [b]; ring
  rw [congrFun (iterate_deriv_sub_smooth hf₁_sm hf₂_sm 5) x, hf₁_d5_x, hf₂_d5_x,
    projLengthInvariant_def]
  dsimp [q, r]; ring

/-- Self-duality of $\Gamma \cdot \Gamma^*$ forces `projLengthInvariant Γ` to vanish identically. -/
theorem projLengthInvariant_eq_zero_of_tilingFromCurves_selfDual {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ)
    (hsym : tilingFromCurves Γ (dualLift3 Γ) = tilingFromCurves (dualLift3 Γ) Γ) (x : ℝ) :
    projLengthInvariant Γ x = 0 := by
  have hdet := (tilingFromCurves_selfDual_iff_det3 Γ).mp hsym
  have hzero : (fun y ↦ det3 (Γ x) (Γ y) (deriv Γ y) - det3 (Γ y) (Γ x) (deriv Γ x)) =
      fun _ ↦ (0 : ℝ) := funext fun y ↦ sub_eq_zero.mpr (hdet x y)
  have h5 := iterate_deriv_five_det3_sub_eq hΓ x
  rw [hzero] at h5
  have hconst0 : deriv^[5] (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by simp [Function.iterate_succ_apply']
  linarith

/-- If `projLengthInvariant Γ` vanishes identically for a unimodular lift $\Gamma$, then $\Gamma$
lies on a nondegenerate (and nonzero) quadratic form $Q$ on $\mathbb{R}^3$. -/
theorem exists_nondegenerate_quadraticForm_of_projLengthInvariant_eq_zero {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (hinv : ∀ x : ℝ, projLengthInvariant Γ x = 0) :
    ∃ Q : QuadraticForm ℝ (Fin 3 → ℝ), Q.Nondegenerate ∧ Q ≠ 0 ∧ ∀ x : ℝ, Q (Γ x) = 0 := by
  let q := odeCoeffQ3 Γ; let r := odeCoeffR3 Γ
  have hq : ContDiff ℝ ∞ q := contDiff_odeCoeffQ3 hΓ.contDiff
  have hqr : ∀ x : ℝ, deriv q x - 2 * r x = 0 := fun x ↦ by
    have hx := hinv x; rw [projLengthInvariant_def] at hx; dsimp [q, r]; linarith
  have hode : ∀ (x : ℝ) (i : Fin 3),
      deriv (deriv (deriv Γ)) x i = -q x * deriv Γ x i - r x * Γ x i := fun x i ↦ by
    have hi := congrFun (hΓ.ode_eq_zero x) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    dsimp [q, r]; linarith
  let U : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun x ↦ (Matrix.of ![Γ x, deriv Γ x, deriv (deriv Γ) x])ᵀ
  let J : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun x ↦ Matrix.of ![![q x, 0, 1], ![0, -1, 0], ![1, 0, 0]]
  let K : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun x ↦ Matrix.of ![![0, 0, 1], ![0, -1, 0], ![1, 0, -q x]]
  let M : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦ U x * J x * (U x)ᵀ
  have hU_det : ∀ x : ℝ, (U x).det = 1 := fun x ↦ by
    have hof : Matrix.of ![Γ x, deriv Γ x, deriv (deriv Γ) x] =
      ![Γ x, deriv Γ x, deriv (deriv Γ) x] := rfl
    rw [show U x = (Matrix.of ![Γ x, deriv Γ x, deriv (deriv Γ) x])ᵀ from rfl,
      Matrix.det_transpose, hof, ← det3_def]
    exact hΓ.det3_eq_one x
  have hJ_det : ∀ x : ℝ, (J x).det = 1 := fun x ↦ by dsimp [J]; rw [Matrix.det_fin_three]; simp
  have hJK : ∀ x : ℝ, J x * K x = 1 := fun x ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, K, Matrix.mul_apply, Fin.sum_univ_three]
  have hM_entry : ∀ (x : ℝ) (i j : Fin 3),
      M x i j = Γ x i * deriv (deriv Γ) x j + deriv (deriv Γ) x i * Γ x j -
        deriv Γ x i * deriv Γ x j + q x * (Γ x i * Γ x j) := fun x i j ↦ by
    dsimp [M, U, J]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Function.swap, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have hd_coord : ∀ (k : ℕ) (x : ℝ) (i : Fin 3),
      HasDerivAt (fun t ↦ deriv^[k] Γ t i) (deriv^[k + 1] Γ x i) x := fun k x i ↦ by
    have hk := ((contDiff_pi.mp (hΓ.contDiff.iterate_deriv k)) i).differentiable (by simp) x
    have hpi : deriv (fun t ↦ deriv^[k] Γ t i) x = deriv^[k + 1] Γ x i := by
      rw [Function.iterate_succ_apply', deriv_pi]
      exact fun j ↦ ((contDiff_pi.mp (hΓ.contDiff.iterate_deriv k)) j).differentiable (by simp) x
    exact hpi ▸ hk.hasDerivAt
  have hM_const : ∀ x : ℝ, M x = M 0 := by
    have hij : ∀ (i j : Fin 3) (x : ℝ), M x i j = M 0 i j := fun i j ↦ by
      have hder : ∀ x : ℝ, HasDerivAt (fun t ↦ M t i j) 0 x := fun x ↦ by
        rw [funext (fun t ↦ hM_entry t i j)]
        have d0i := hd_coord 0 x i; have d0j := hd_coord 0 x j
        have d1i := hd_coord 1 x i; have d1j := hd_coord 1 x j
        have d2i := hd_coord 2 x i; have d2j := hd_coord 2 x j
        simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at d0i d0j d1i
        simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at d1j d2i d2j
        have dq := (hq.differentiable (by simp) x).hasDerivAt
        convert (((((d0i.fun_mul d2j).fun_add (d2i.fun_mul d0j)).fun_sub
          (d1i.fun_mul d1j)).fun_add (dq.fun_mul (d0i.fun_mul d0j)))) using 1
        rw [hode x i, hode x j]; linear_combination -(Γ x i * Γ x j) * hqr x
      exact fun x ↦ is_const_of_deriv_eq_zero (fun t ↦ (hder t).differentiableAt)
        (fun t ↦ (hder t).deriv) x 0
    intro x; ext i j; exact hij i j x
  have hM0_symm : (M 0)ᵀ = M 0 := by
    ext i j; rw [Matrix.transpose_apply, hM_entry 0 j i, hM_entry 0 i j]; ring
  have hM0_unit : IsUnit (M 0).det := by
    dsimp only [M]
    rw [Matrix.det_mul, Matrix.det_mul, hU_det 0, hJ_det 0, Matrix.det_transpose, hU_det 0]; simp
  let A : Matrix (Fin 3) (Fin 3) ℝ := (M 0)⁻¹
  have hAM0 : A * M 0 = 1 := Matrix.nonsing_inv_mul (M 0) hM0_unit
  have hMA0 : M 0 * A = 1 := Matrix.mul_nonsing_inv (M 0) hM0_unit
  have hUAU : ∀ x : ℝ, (U x)ᵀ * A * U x = K x := fun x ↦ by
    have hUx : IsUnit (U x).det := by rw [hU_det x]; exact isUnit_one
    have hUTx : IsUnit (U x)ᵀ.det := by rw [Matrix.det_transpose, hU_det x]; exact isUnit_one
    let P : Matrix (Fin 3) (Fin 3) ℝ := ((U x)ᵀ)⁻¹ * K x * (U x)⁻¹
    have hMP : M x * P = 1 := by
      dsimp only [M, P]
      calc U x * J x * (U x)ᵀ * (((U x)ᵀ)⁻¹ * K x * (U x)⁻¹)
          = U x * J x * ((U x)ᵀ * ((U x)ᵀ)⁻¹) * K x * (U x)⁻¹ := by simp [Matrix.mul_assoc]
        _ = U x * (J x * K x) * (U x)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hUTx, Matrix.mul_one, Matrix.mul_assoc (U x)]
        _ = 1 := by rw [hJK x, Matrix.mul_one, Matrix.mul_nonsing_inv _ hUx]
    have hAP : A = P := by
      rw [← Matrix.mul_one A, ← hMP, hM_const x, ← Matrix.mul_assoc, hAM0, Matrix.one_mul]
    rw [hAP]; dsimp only [P]
    calc (U x)ᵀ * (((U x)ᵀ)⁻¹ * K x * (U x)⁻¹) * U x
        = ((U x)ᵀ * ((U x)ᵀ)⁻¹) * K x * ((U x)⁻¹ * U x) := by simp [Matrix.mul_assoc]
      _ = K x := by
          rw [Matrix.mul_nonsing_inv _ hUTx, Matrix.nonsing_inv_mul _ hUx, Matrix.one_mul,
            Matrix.mul_one]
  let Q : QuadraticForm ℝ (Fin 3 → ℝ) := Matrix.toQuadraticForm' A
  have hQ_col : ∀ (x : ℝ) (c : Fin 3),
      Q (![Γ x, deriv Γ x, deriv (deriv Γ) x] c) = K x c c := fun x c ↦ by
    rw [← hUAU x]; dsimp [Q, U]; rw [Matrix.toQuadraticForm'_apply]
    simp only [Matrix.mul_apply, dotProduct, mulVec, Matrix.of_apply]
    symm; simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have h1 : Q (deriv Γ 0) = -1 := by simpa [K] using hQ_col 0 1
    rw [h0] at h1; norm_num at h1
  have hQ_nd : Q.Nondegenerate := by
    refine QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot ?_
    rw [Submodule.eq_bot_iff]; intro u hu
    have hpol : ∀ v : Fin 3 → ℝ, QuadraticMap.polar Q u v = 0 := fun v ↦ by
      simpa [QuadraticMap.polarBilin_apply_apply] using
        LinearMap.congr_fun (LinearMap.mem_ker.mp hu) v
    have hv0 := hpol (M 0 *ᵥ u)
    dsimp [QuadraticMap.polar, Q] at hv0
    rw [Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply,
      mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, mulVec_mulVec, hAM0,
      one_mulVec] at hv0
    have hsym : (M 0 *ᵥ u) ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ u := by
      calc (M 0 *ᵥ u) ⬝ᵥ (A *ᵥ u)
          = ∑ i, (∑ j, M 0 i j * u j) * (A *ᵥ u) i := rfl
        _ = ∑ j, u j * ∑ i, M 0 j i * (A *ᵥ u) i := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
              rw [← Matrix.transpose_apply (M 0) i j, hM0_symm]; ring
        _ = u ⬝ᵥ (M 0 *ᵥ (A *ᵥ u)) := rfl
        _ = u ⬝ᵥ u := by rw [mulVec_mulVec, hMA0, one_mulVec]
    have hsq : ∑ i : Fin 3, u i ^ 2 = 0 := by
      have huu : u ⬝ᵥ u = 0 := by linarith
      simpa [dotProduct, sq] using huu
    ext i
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsq i (Finset.mem_univ i))
  exact ⟨Q, hQ_nd, hQ_ne, fun x ↦ by simpa [K] using hQ_col x 0⟩

private lemma bilin3_expand (B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (u v : Fin 3 → ℝ) :
    B u v = ∑ i : Fin 3, ∑ j : Fin 3, (u i * v j) * B (Pi.single i 1) (Pi.single j 1) := by
  have lin : ∀ (L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (w : Fin 3 → ℝ),
      L w = ∑ k : Fin 3, w k * L (Pi.single k 1) := fun L w ↦ by
    conv_lhs => rw [show w = ∑ k : Fin 3, w k • Pi.single k 1 by
      ext m; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul]
  change B.flip v u = _
  rw [lin (B.flip v) u]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [LinearMap.flip_apply, lin (B (Pi.single i 1)) v, Finset.mul_sum, ← mul_assoc]

private lemma hasDerivAt_bilin3 (B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {x : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun t ↦ B (u t) (v t)) (B u' (v x) + B (u x) v') x := by
  have hui := hasDerivAt_pi.mp hu; have hvi := hasDerivAt_pi.mp hv
  rw [funext fun t ↦ bilin3_expand B (u t) (v t)]
  convert HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        ((hui i).fun_mul (hvi j)).mul_const (B (Pi.single i 1) (Pi.single j 1)) using 1
  rw [bilin3_expand B u' (v x), bilin3_expand B (u x) v', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma linear_eq_of_frame3 {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ) (y : ℝ)
    {L₁ L₂ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ}
    (h0 : L₁ (Γ y) = L₂ (Γ y)) (h1 : L₁ (deriv Γ y) = L₂ (deriv Γ y))
    (h2 : L₁ (deriv (deriv Γ) y) = L₂ (deriv (deriv Γ) y)) (v : Fin 3 → ℝ) :
    L₁ v = L₂ v := by
  have hp := det3_plucker4 (Γ y) (deriv Γ y) (deriv (deriv Γ) y) v
  rw [hΓ.det3_eq_one y, one_smul] at hp
  have hv : v = det3 (deriv Γ y) (deriv (deriv Γ) y) v • Γ y -
      det3 (Γ y) (deriv (deriv Γ) y) v • deriv Γ y +
      det3 (Γ y) (deriv Γ y) v • deriv (deriv Γ) y := by
    ext i; have hi := congrFun hp i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linarith
  rw [hv, map_add, map_sub, map_smul, map_smul, map_smul, map_add, map_sub, map_smul, map_smul,
    map_smul, h0, h1, h2]

/-- If a nonzero quadratic form $Q$ on $\mathbb{R}^3$ vanishes along a unimodular lift $\Gamma$,
then $Q$ is automatically nondegenerate and $\Gamma \cdot \Gamma^* = \Gamma^* \cdot \Gamma$. -/
theorem nondegenerate_and_selfDual_of_quadraticForm_ne_zero {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) {Q : QuadraticForm ℝ (Fin 3 → ℝ)} (hQ : Q ≠ 0)
    (hQΓ : ∀ x : ℝ, Q (Γ x) = 0) :
    Q.Nondegenerate ∧ tilingFromCurves Γ (dualLift3 Γ) = tilingFromCurves (dualLift3 Γ) Γ := by
  let B := Q.polarBilin
  have hB_symm : ∀ u v : Fin 3 → ℝ, B u v = B v u := fun u v ↦ by
    simpa [B] using QuadraticMap.polar_comm Q u v
  have hB_self : ∀ u : Fin 3 → ℝ, B u u = 2 * Q u := fun u ↦ by
    simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul]; ring
  have h00 : ∀ x : ℝ, B (Γ x) (Γ x) = 0 := fun x ↦ by rw [hB_self, hQΓ x, mul_zero]
  have dΓ0 : ∀ x, HasDerivAt Γ (deriv Γ x) x :=
    fun x ↦ (hΓ.contDiff.differentiable (by simp) x).hasDerivAt
  have dΓ1 : ∀ x, HasDerivAt (deriv Γ) (deriv (deriv Γ) x) x := fun x ↦ by
    simpa using ((hΓ.contDiff.iterate_deriv 1).differentiable (by simp) x).hasDerivAt
  have dΓ2 : ∀ x, HasDerivAt (deriv (deriv Γ)) (deriv (deriv (deriv Γ)) x) x := fun x ↦ by
    simpa [Function.iterate_succ_apply'] using
      ((hΓ.contDiff.iterate_deriv 2).differentiable (by simp) x).hasDerivAt
  have h01 : ∀ x : ℝ, B (Γ x) (deriv Γ x) = 0 := fun x ↦ by
    have hd := (hasDerivAt_bilin3 B (dΓ0 x) (dΓ0 x)).deriv
    rw [funext h00, deriv_const, hB_symm (deriv Γ x) (Γ x)] at hd; linarith
  let μ : ℝ → ℝ := fun x ↦ B (Γ x) (deriv (deriv Γ) x)
  have h11 : ∀ x : ℝ, B (deriv Γ x) (deriv Γ x) = -μ x := fun x ↦ by
    have hd := (hasDerivAt_bilin3 B (dΓ0 x) (dΓ1 x)).deriv
    rw [funext h01, deriv_const] at hd; dsimp [μ]; linarith
  have hμ_deriv : ∀ x : ℝ, HasDerivAt μ (B (deriv Γ x) (deriv (deriv Γ) x)) x := fun x ↦ by
    have hd := hasDerivAt_bilin3 B (dΓ0 x) (dΓ2 x)
    have hode : deriv (deriv (deriv Γ)) x =
        (-odeCoeffQ3 Γ x) • deriv Γ x + (-odeCoeffR3 Γ x) • Γ x := by
      ext i; have hi := congrFun (hΓ.ode_eq_zero x) i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith
    have hB3 : B (Γ x) (deriv (deriv (deriv Γ)) x) = 0 := by
      rw [hode, map_add, map_smul, map_smul, h01 x, h00 x, smul_zero, smul_zero, add_zero]
    rwa [hB3, add_zero] at hd
  have hμ_const : ∀ x : ℝ, μ x = μ 0 := fun x ↦ is_const_of_deriv_eq_zero
    (fun t ↦ (hμ_deriv t).differentiableAt) (fun t ↦ by
      have hd1 := (hμ_deriv t).deriv
      have hd2 := (hasDerivAt_bilin3 B (dΓ1 t) (dΓ1 t)).deriv
      rw [funext h11, deriv.fun_neg, hB_symm (deriv (deriv Γ) t) (deriv Γ t)] at hd2; linarith) x 0
  have hB_dual : ∀ (y : ℝ) (v : Fin 3 → ℝ), B (Γ y) v = μ 0 * (dualLift3 Γ y ⬝ᵥ v) := fun y v ↦ by
    let L₂ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ μ 0 * (dualLift3 Γ y ⬝ᵥ w)
        map_add' := fun w₁ w₂ ↦ by rw [dotProduct_add]; ring
        map_smul' := fun c w ↦ by rw [dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
    change B (Γ y) v = L₂ v
    exact linear_eq_of_frame3 hΓ y (L₁ := B (Γ y)) (L₂ := L₂)
      (by dsimp [L₂]; rw [h00 y, dualLift3_dot_self, mul_zero])
      (by dsimp [L₂]; rw [h01 y, dualLift3_dot_deriv, mul_zero])
      (by dsimp [L₂]; change μ y = _; rw [hμ_const y, hΓ.dualLift3_dot_deriv_deriv y, mul_one]) v
  have hB_d1_all : ∀ (y : ℝ) (v : Fin 3 → ℝ),
      B (deriv Γ y) v = μ 0 * (deriv (dualLift3 Γ) y ⬝ᵥ v) := fun y v ↦ by
    have hl : HasDerivAt (fun t ↦ B (Γ t) v) (B (deriv Γ y) v) y := by
      simpa using hasDerivAt_bilin3 B (dΓ0 y) (hasDerivAt_const y v)
    have du := ((contDiff_dualLift3 hΓ.contDiff).differentiable (by simp) y).hasDerivAt
    have hr := (hasDerivAt_dotProduct_at du (hasDerivAt_const y v)).const_mul (μ 0)
    rw [dotProduct_zero, add_zero, ← funext (fun t ↦ hB_dual t v)] at hr
    exact hl.unique hr
  have hB_d2_dual : ∀ v : Fin 3 → ℝ,
      B (deriv (deriv Γ) 0) v = μ 0 * (deriv (deriv (dualLift3 Γ)) 0 ⬝ᵥ v) := fun v ↦ by
    have hl : HasDerivAt (fun y ↦ B (deriv Γ y) v) (B (deriv (deriv Γ) 0) v) 0 := by
      simpa using hasDerivAt_bilin3 B (dΓ1 0) (hasDerivAt_const 0 v)
    have du : HasDerivAt (deriv (dualLift3 Γ)) (deriv (deriv (dualLift3 Γ)) 0) 0 := by
      simpa using
        (((contDiff_dualLift3 hΓ.contDiff).iterate_deriv 1).differentiable (by simp) 0).hasDerivAt
    have hr := (hasDerivAt_dotProduct_at du (hasDerivAt_const 0 v)).const_mul (μ 0)
    rw [dotProduct_zero, add_zero, ← funext (fun y ↦ hB_d1_all y v)] at hr
    exact hl.unique hr
  have hμ0_ne : μ 0 ≠ 0 := fun hμ0 ↦ hQ <| by
    ext u
    have hflip : ∀ w : Fin 3 → ℝ, B.flip u w = 0 := fun w ↦
      linear_eq_of_frame3 hΓ 0 (L₁ := B.flip u) (L₂ := 0)
        (by simp [LinearMap.flip_apply, hB_dual 0 u, hμ0])
        (by simp [LinearMap.flip_apply, hB_d1_all 0 u, hμ0])
        (by simp [LinearMap.flip_apply, hB_d2_dual u, hμ0]) w
    have h2Q := hB_self u; rw [show B u u = 0 by simpa [LinearMap.flip_apply] using hflip u] at h2Q
    change Q u = 0; linarith
  have hQ_nd : Q.Nondegenerate := by
    refine QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot ?_
    rw [Submodule.eq_bot_iff]; intro v hv
    have hBv : ∀ u : Fin 3 → ℝ, B u v = 0 := fun u ↦ by
      rw [hB_symm]; exact LinearMap.congr_fun (LinearMap.mem_ker.mp hv) u
    have z0 := (mul_eq_zero.mp ((hB_dual 0 v).symm.trans (hBv (Γ 0)))).resolve_left hμ0_ne
    have z1 := (mul_eq_zero.mp ((hB_d1_all 0 v).symm.trans (hBv (deriv Γ 0)))).resolve_left hμ0_ne
    have z2 :=
      (mul_eq_zero.mp ((hB_d2_dual v).symm.trans (hBv (deriv (deriv Γ) 0)))).resolve_left hμ0_ne
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      ![dualLift3 Γ 0, deriv (dualLift3 Γ) 0, deriv (deriv (dualLift3 Γ)) 0]
    have hM : IsUnit M.det := by rw [← det3_def, hΓ.dualLift3.det3_eq_one 0]; exact isUnit_one
    have hmul : M *ᵥ v = 0 := by
      ext i; match i with
      | 0 => simpa only [M, mulVec, Matrix.cons_val_zero, Pi.zero_apply] using z0
      | 1 => simpa only [M, mulVec, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply]
          using z1
      | 2 => simpa only [M, mulVec, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Pi.zero_apply] using z2
    have hinv := congrArg (M⁻¹ *ᵥ ·) hmul
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul M hM, one_mulVec, mulVec_zero] at hinv
  refine ⟨hQ_nd, funext fun ⟨x, y⟩ ↦ mul_left_cancel₀ hμ0_ne ?_⟩
  rw [tilingFromCurves_apply, tilingFromCurves_apply, dotProduct_comm (Γ x), ← hB_dual y (Γ x),
    hB_symm (Γ y) (Γ x), hB_dual x (Γ y)]

private lemma quadraticForm_ne_zero_of_nondegenerate {Q : QuadraticForm ℝ (Fin 3 → ℝ)}
    (hQ : Q.Nondegenerate) : Q ≠ 0 := fun h0 ↦ by
  have hmem : (![1, 0, 0] : Fin 3 → ℝ) ∈ Q.radical := by
    rw [h0]; simp only [QuadraticMap.radical]
    refine ⟨rfl, ?_⟩; ext v; simp [QuadraticMap.polar]
  rw [hQ.radical_eq_bot, Submodule.mem_bot] at hmem
  have h10 : (![1, 0, 0] : Fin 3 → ℝ) 0 = (0 : Fin 3 → ℝ) 0 := congrFun hmem 0
  exact one_ne_zero h10

/-- Lift-level equivalence between self-duality $\Gamma \cdot \Gamma^* = \Gamma^* \cdot \Gamma$ and
vanishing of `projLengthInvariant Γ`. -/
theorem tilingFromCurves_selfDual_iff_projLengthInvariant_eq_zero {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) :
    tilingFromCurves Γ (dualLift3 Γ) = tilingFromCurves (dualLift3 Γ) Γ ↔
      ∀ x : ℝ, projLengthInvariant Γ x = 0 :=
  ⟨projLengthInvariant_eq_zero_of_tilingFromCurves_selfDual hΓ, fun hinv ↦ by
    obtain ⟨Q, -, hQ0, hQΓ⟩ :=
      exists_nondegenerate_quadraticForm_of_projLengthInvariant_eq_zero hΓ hinv
    exact (nondegenerate_and_selfDual_of_quadraticForm_ne_zero hΓ hQ0 hQΓ).2⟩

/-- Lift-level equivalence between vanishing of `projLengthInvariant Γ` and the existence of a
nondegenerate quadratic form on $\mathbb{R}^3$ vanishing along $\Gamma$. -/
theorem projLengthInvariant_eq_zero_iff_exists_nondegenerate_quadric {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) :
    (∀ x : ℝ, projLengthInvariant Γ x = 0) ↔
      ∃ Q : QuadraticForm ℝ (Fin 3 → ℝ), Q.Nondegenerate ∧ ∀ x : ℝ, Q (Γ x) = 0 :=
  ⟨fun hinv ↦ by
    obtain ⟨Q, hQnd, -, hQΓ⟩ :=
      exists_nondegenerate_quadraticForm_of_projLengthInvariant_eq_zero hΓ hinv
    exact ⟨Q, hQnd, hQΓ⟩,
   fun ⟨Q, hQnd, hQΓ⟩ ↦
    projLengthInvariant_eq_zero_of_tilingFromCurves_selfDual hΓ
      (nondegenerate_and_selfDual_of_quadraticForm_ne_zero hΓ
        (quadraticForm_ne_zero_of_nondegenerate hQnd) hQΓ).2⟩

/-- For any unimodular lift $\Gamma$, lying on a nondegenerate quadratic form is equivalent to lying
on a nonzero quadratic form. -/
theorem exists_nondegenerate_quadric_iff_exists_ne_zero_quadric {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) :
    (∃ Q : QuadraticForm ℝ (Fin 3 → ℝ), Q.Nondegenerate ∧ ∀ x : ℝ, Q (Γ x) = 0) ↔
      ∃ Q : QuadraticForm ℝ (Fin 3 → ℝ), Q ≠ 0 ∧ ∀ x : ℝ, Q (Γ x) = 0 :=
  ⟨fun ⟨Q, hQnd, hQΓ⟩ ↦ ⟨Q, quadraticForm_ne_zero_of_nondegenerate hQnd, hQΓ⟩,
   fun ⟨Q, hQ0, hQΓ⟩ ↦
    ⟨Q, (nondegenerate_and_selfDual_of_quadraticForm_ne_zero hΓ hQ0 hQΓ).1, hQΓ⟩⟩

/-- Lift-level equivalence between self-duality and lying on a nondegenerate quadratic form. -/
theorem tilingFromCurves_selfDual_iff_exists_nondegenerate_quadric {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) :
    tilingFromCurves Γ (dualLift3 Γ) = tilingFromCurves (dualLift3 Γ) Γ ↔
      ∃ Q : QuadraticForm ℝ (Fin 3 → ℝ), Q.Nondegenerate ∧ ∀ x : ℝ, Q (Γ x) = 0 :=
  (tilingFromCurves_selfDual_iff_projLengthInvariant_eq_zero hΓ).trans
    (projLengthInvariant_eq_zero_iff_exists_nondegenerate_quadric hΓ)

/-- Lift-level equivalence between self-duality and lying on a nonzero quadratic form. -/
theorem tilingFromCurves_selfDual_iff_exists_ne_zero_quadric {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) :
    tilingFromCurves Γ (dualLift3 Γ) = tilingFromCurves (dualLift3 Γ) Γ ↔
      ∃ Q : QuadraticForm ℝ (Fin 3 → ℝ), Q ≠ 0 ∧ ∀ x : ℝ, Q (Γ x) = 0 :=
  (tilingFromCurves_selfDual_iff_exists_nondegenerate_quadric hΓ).trans
    (exists_nondegenerate_quadric_iff_exists_ne_zero_quadric hΓ)

private lemma forall_mem_projectiveQuadric_iff_lift {T : ℝ} {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)}
    (hγ : IsClosedLocallyConvexProjCurve3 T γ) (Q : QuadraticForm ℝ (Fin 3 → ℝ)) :
    (∀ t : AddCircle T, γ t ∈ Projectivization.projectiveQuadric Q) ↔
      ∀ x : ℝ, Q (closedUnimodularLift3Of hγ x) = 0 := by
  refine ⟨fun ht x ↦ ?_, fun hx t ↦ Quotient.inductionOn t fun x ↦ ?_⟩
  · have hx := ht (x : AddCircle T)
    rwa [← proj_closedUnimodularLift3Of hγ x, Projectivization.mk_mem_projectiveQuadric_iff] at hx
  · change γ (x : AddCircle T) ∈ Projectivization.projectiveQuadric Q
    rw [← proj_closedUnimodularLift3Of hγ x, Projectivization.mk_mem_projectiveQuadric_iff]
    exact hx x

/-- **Lemma 12** (`\label{lm:sdual}`, curve-side form): for any closed locally convex projective
curve $\gamma : \mathrm{AddCircle}\, T \to \mathbb{RP}^2$ with canonical closed unimodular lift
$\Gamma = \mathrm{closedUnimodularLift3Of}\, h\gamma$, the associated closed continuous 2-frieze
satisfies $\Gamma \cdot \Gamma^* = \Gamma^* \cdot \Gamma$ if and only if $\gamma$ lies on a
nondegenerate projective conic `Projectivization.projectiveQuadric Q`. -/
theorem isClosedLocallyConvexProjCurve3_selfDual_iff_conic {T : ℝ}
    {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)} (hγ : IsClosedLocallyConvexProjCurve3 T γ) :
    let Γ := closedUnimodularLift3Of hγ
    tilingFromCurves Γ (dualLift3 Γ) = tilingFromCurves (dualLift3 Γ) Γ ↔
      ∃ Q : QuadraticForm ℝ (Fin 3 → ℝ), Q.Nondegenerate ∧
        ∀ t : AddCircle T, γ t ∈ Projectivization.projectiveQuadric Q := by
  dsimp only
  have hΓ := (isClosedUnimodularLift3_closedUnimodularLift3Of hγ).isUnimodularLift3
  rw [tilingFromCurves_selfDual_iff_exists_nondegenerate_quadric hΓ]
  exact exists_congr fun Q ↦ and_congr_right fun _ ↦
    (forall_mem_projectiveQuadric_iff_lift hγ Q).symm

/-- **Lemma 12** (`\label{lm:sdual}`, 2-frieze form): for any closed continuous 2-frieze $(F, G)$
of period $T$ generated by a closed locally convex projective curve $\gamma$ via
$F = \Gamma \cdot \Gamma^*$ ($\Gamma = \mathrm{closedUnimodularLift3Of}\, h\gamma$), one has $F = G$
if and only if $\gamma$ lies on a nondegenerate projective conic
`Projectivization.projectiveQuadric Q`. -/
theorem isClosedContinuousTwoFrieze_selfDual_iff_conic {T : ℝ} {F G : ℝ × ℝ → ℝ}
    (hFG : IsClosedContinuousTwoFrieze T F G) {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)}
    (hγ : IsClosedLocallyConvexProjCurve3 T γ)
    (hF : F = tilingFromCurves (closedUnimodularLift3Of hγ)
      (dualLift3 (closedUnimodularLift3Of hγ))) :
    F = G ↔ ∃ Q : QuadraticForm ℝ (Fin 3 → ℝ), Q.Nondegenerate ∧
      ∀ t : AddCircle T, γ t ∈ Projectivization.projectiveQuadric Q := by
  have hΓ := isClosedUnimodularLift3_closedUnimodularLift3Of hγ
  obtain ⟨-, htf, -, -, -, -⟩ := (isClosedContinuousTwoFrieze_iff T F G).mp hFG
  have hG : G = tilingFromCurves (dualLift3 (closedUnimodularLift3Of hγ))
      (closedUnimodularLift3Of hγ) := by
    have hp : G = twoFriezePartner F := funext (isContinuousTwoFrieze_iff F G |>.mp htf).2.2.1
    rw [hp, hF, twoFriezePartner_tilingFromCurves hΓ.isUnimodularLift3
      hΓ.dualLift3.isUnimodularLift3, hΓ.dualLift3_dualLift3]
  rw [hF, hG]
  exact isClosedLocallyConvexProjCurve3_selfDual_iff_conic hγ

/-- Variant of **Lemma 12** (`\label{lm:sdual}`) characterizing $F = G$ by membership of $\gamma$ in
`Projectivization.projectiveQuadric Q` for a nonzero quadratic form $Q \ne 0$. -/
theorem isClosedContinuousTwoFrieze_selfDual_iff_nonzero_quadric {T : ℝ} {F G : ℝ × ℝ → ℝ}
    (hFG : IsClosedContinuousTwoFrieze T F G) {γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ)}
    (hγ : IsClosedLocallyConvexProjCurve3 T γ)
    (hF : F = tilingFromCurves (closedUnimodularLift3Of hγ)
      (dualLift3 (closedUnimodularLift3Of hγ))) :
    F = G ↔ ∃ Q : QuadraticForm ℝ (Fin 3 → ℝ), Q ≠ 0 ∧
      ∀ t : AddCircle T, γ t ∈ Projectivization.projectiveQuadric Q := by
  rw [isClosedContinuousTwoFrieze_selfDual_iff_conic hFG hγ hF]
  have hΓ := (isClosedUnimodularLift3_closedUnimodularLift3Of hγ).isUnimodularLift3
  exact (exists_congr fun Q ↦ and_congr_right fun _ ↦
      forall_mem_projectiveQuadric_iff_lift hγ Q).trans <|
    (exists_nondegenerate_quadric_iff_exists_ne_zero_quadric hΓ).trans
      (exists_congr fun Q ↦ and_congr_right fun _ ↦
        (forall_mem_projectiveQuadric_iff_lift hγ Q).symm)

/-- Pure 2-frieze formulation of **Lemma 12** (`\label{lm:sdual}`): a closed continuous 2-frieze
$(F, G)$ of period $T$ satisfies $F = G$ if and only if it arises from a closed locally convex
projective curve $\gamma : \mathrm{AddCircle}\, T \to \mathbb{RP}^2$ lying on a nondegenerate
projective conic `Projectivization.projectiveQuadric Q`. -/
theorem IsClosedContinuousTwoFrieze.selfDual_iff_exists_conic {T : ℝ} {F G : ℝ × ℝ → ℝ}
    (hFG : IsClosedContinuousTwoFrieze T F G) :
    F = G ↔ ∃ γ : AddCircle T → ℙ ℝ (Fin 3 → ℝ),
      ∃ hγ : IsClosedLocallyConvexProjCurve3 T γ,
        F = tilingFromCurves (closedUnimodularLift3Of hγ)
          (dualLift3 (closedUnimodularLift3Of hγ)) ∧
        ∃ Q : QuadraticForm ℝ (Fin 3 → ℝ), Q.Nondegenerate ∧
          ∀ t : AddCircle T, γ t ∈ Projectivization.projectiveQuadric Q := by
  constructor
  · intro hFG_eq
    obtain ⟨Γ, hΓ, hF_eq, -⟩ := hFG.exists_closedUnimodularLift3
    let γ := projCurve3OfClosedLift T Γ hΓ
    have hγ := isClosedLocallyConvexProjCurve3_projCurve3OfClosedLift hΓ
    have hlift : closedUnimodularLift3Of hγ = Γ :=
      closedUnimodularLift3Of_eq_of_proj hγ hΓ fun x ↦ (projCurve3OfClosedLift_coe hΓ x).symm
    have hF' : F = tilingFromCurves (closedUnimodularLift3Of hγ)
        (dualLift3 (closedUnimodularLift3Of hγ)) := by rw [hlift, ← hF_eq]
    exact ⟨γ, hγ, hF',
      (isClosedContinuousTwoFrieze_selfDual_iff_conic hFG hγ hF').mp hFG_eq⟩
  · rintro ⟨γ, hγ, hF', hQ⟩
    exact (isClosedContinuousTwoFrieze_selfDual_iff_conic hFG hγ hF').mpr hQ

/-! ### 4. Explicit Affine Formulas (lines 527–554) -/

/-- Explicit affine formula (lines 540–551) for the continuous 2-frieze associated to a locally
convex planar curve $(f(x), g(x))$ with planar Wronskian $W(x) = f'(x) g''(x) - f''(x) g'(x)$. -/
def affineTwoFrieze (f g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (planarWronskian (deriv f) (deriv g) p.1) ^ (-(1 / 3 : ℝ)) *
    (planarWronskian (deriv f) (deriv g) p.2) ^ (-(2 / 3 : ℝ)) *
    ((f p.2 * deriv g p.2 - g p.2 * deriv f p.2) - (f p.1 * deriv g p.2 - g p.1 * deriv f p.2))

/-- Definitional unfolding of `affineTwoFrieze`. -/
theorem affineTwoFrieze_def (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    affineTwoFrieze f g p = (planarWronskian (deriv f) (deriv g) p.1) ^ (-(1 / 3 : ℝ)) *
      (planarWronskian (deriv f) (deriv g) p.2) ^ (-(2 / 3 : ℝ)) *
      ((f p.2 * deriv g p.2 - g p.2 * deriv f p.2) -
        (f p.1 * deriv g p.2 - g p.1 * deriv f p.2)) := by rfl

/-- Pointwise evaluation of `affineTwoFrieze`. -/
@[simp, grind =]
theorem affineTwoFrieze_apply (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    affineTwoFrieze f g p = (planarWronskian (deriv f) (deriv g) p.1) ^ (-(1 / 3 : ℝ)) *
      (planarWronskian (deriv f) (deriv g) p.2) ^ (-(2 / 3 : ℝ)) *
      ((f p.2 * deriv g p.2 - g p.2 * deriv f p.2) -
        (f p.1 * deriv g p.2 - g p.1 * deriv f p.2)) := by rfl

/-- $2 \times 2$ determinant form of `affineTwoFrieze` matching lines 541–551. -/
theorem affineTwoFrieze_eq_det_sub_det (f g : ℝ → ℝ) (x y : ℝ) :
    affineTwoFrieze f g (x, y) = (planarWronskian (deriv f) (deriv g) x) ^ (-(1 / 3 : ℝ)) *
      (planarWronskian (deriv f) (deriv g) y) ^ (-(2 / 3 : ℝ)) *
      ((Matrix.of ![![f y, g y], ![deriv f y, deriv g y]]).det -
        (Matrix.of ![![f x, g x], ![deriv f y, deriv g y]]).det) := by
  simp only [affineTwoFrieze_apply, Matrix.det_fin_two_of]

/-- For smooth functions $f, g : \mathbb{R} \to \mathbb{R}$ with positive planar curvature Wronskian
$W(x) = f'(x) g''(x) - f''(x) g'(x) > 0$, $\Gamma = \mathrm{unimodularNormalize3}(f, g, 1)$
satisfies $\Gamma \cdot \Gamma^* = \mathrm{affineTwoFrieze}\, f\, g$. -/
theorem tilingFromCurves_affineLift_eq_affineTwoFrieze {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hW : ∀ x : ℝ, 0 < planarWronskian (deriv f) (deriv g) x) :
    let Γ := unimodularNormalize3 (fun x ↦ ![f x, g x, 1])
    tilingFromCurves Γ (dualLift3 Γ) = affineTwoFrieze f g := by
  dsimp only
  let σ : ℝ → Fin 3 → ℝ := fun x ↦ ![f x, g x, 1]
  let W : ℝ → ℝ := planarWronskian (deriv f) (deriv g)
  let φ : ℝ → ℝ := fun x ↦ (W x) ^ (-(1 / 3 : ℝ))
  have hW_eq : ∀ x, deriv f x * deriv (deriv g) x - deriv g x * deriv (deriv f) x = W x :=
    fun x ↦ by dsimp [W]; rw [planarWronskian_apply]; ring
  have hΓ_eq : unimodularNormalize3 σ = fun x ↦ φ x • σ x := funext fun x ↦ by
    rw [unimodularNormalize3_affine hf hg x, hW_eq x, Real.signedCbrt_of_nonneg (hW x).le,
      ← Real.rpow_neg (hW x).le]
  have hW_sm : ContDiff ℝ ∞ W := contDiff_planarWronskian (hf.iterate_deriv 1) (hg.iterate_deriv 1)
  have hφ_sm : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.mpr fun x ↦
    (Real.contDiffAt_rpow_const_of_ne (p := -(1 / 3 : ℝ)) (hW x).ne').comp x hW_sm.contDiffAt
  have hΓ_der : ∀ y, deriv (unimodularNormalize3 σ) y =
      deriv φ y • σ y + φ y • ![deriv f y, deriv g y, 0] := fun y ↦ by
    rw [hΓ_eq]; have dφ := (hφ_sm.differentiable (by simp) y).hasDerivAt
    have dσ : HasDerivAt σ ![deriv f y, deriv g y, 0] y := hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact (hf.differentiable (by simp) y).hasDerivAt
      · exact (hg.differentiable (by simp) y).hasDerivAt
      · exact hasDerivAt_const y 1
    exact ((dφ.fun_smul dσ).deriv).trans (add_comm _ _)
  funext ⟨x, y⟩
  have hdual : dualLift3 (unimodularNormalize3 σ) y =
      ((W y) ^ (-(2 / 3 : ℝ))) • (σ y ⨯₃ ![deriv f y, deriv g y, 0]) := by
    rw [dualLift3_def, hΓ_der y, hΓ_eq]; dsimp only
    simp only [map_add, map_smul, LinearMap.smul_apply, cross_self, smul_zero, zero_add, smul_smul]
    congr 1; dsimp [φ]; rw [← Real.rpow_add (hW y)]; congr 1; norm_num
  rw [tilingFromCurves_apply, hdual, hΓ_eq]; dsimp only [φ, σ]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, affineTwoFrieze_apply,
    dotProduct, Fin.sum_univ_three, cross_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, W]; ring

/-- Partner affine formula (line 554): for $\Gamma = \mathrm{unimodularNormalize3}(f, g, 1)$,
$(\Gamma^* \cdot \Gamma)(x, y) = \mathrm{affineTwoFrieze}\, f\, g\, (y, x)$. -/
theorem tilingFromCurves_dualLift3_affineLift_eq_affineTwoFrieze_swap {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hW : ∀ x : ℝ, 0 < planarWronskian (deriv f) (deriv g) x) (x y : ℝ) :
    let Γ := unimodularNormalize3 (fun t ↦ ![f t, g t, 1])
    tilingFromCurves (dualLift3 Γ) Γ (x, y) = affineTwoFrieze f g (y, x) := by
  dsimp only
  have hxy := congrFun (tilingFromCurves_affineLift_eq_affineTwoFrieze hf hg hW) (y, x)
  rw [tilingFromCurves_apply] at hxy ⊢; dsimp only at hxy ⊢; rw [dotProduct_comm, hxy]

/-- Periodic affine curves $(f, g)$ of period $T > 0$ with positive planar Wronskian
$W(x) = f'(x) g''(x) - f''(x) g'(x) > 0$ yield a closed continuous 2-frieze
$(\mathrm{affineTwoFrieze}\, f\, g, (x, y) \mapsto \mathrm{affineTwoFrieze}\, f\, g\, (y, x))$. -/
theorem isClosedContinuousTwoFrieze_affineTwoFrieze {T : ℝ} {f g : ℝ → ℝ}
    (hT : 0 < T) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf_per : Function.Periodic f T) (hg_per : Function.Periodic g T)
    (hW : ∀ x : ℝ, 0 < planarWronskian (deriv f) (deriv g) x) :
    IsClosedContinuousTwoFrieze T (affineTwoFrieze f g)
      (fun p ↦ affineTwoFrieze f g (p.2, p.1)) := by
  let Γ := unimodularNormalize3 (fun x ↦ ![f x, g x, 1])
  have hW_eq : ∀ x, deriv f x * deriv (deriv g) x - deriv g x * deriv (deriv f) x =
      planarWronskian (deriv f) (deriv g) x := fun x ↦ by rw [planarWronskian_apply]; ring
  have hΓ_unim : IsUnimodularLift3 Γ :=
    isUnimodularLift3_unimodularNormalize3_affine hf hg fun x ↦ (hW_eq x).symm ▸ (hW x).ne'
  have hdf_per : Function.Periodic (deriv f) T := fun x ↦
    (deriv_comp_add_const f T x).symm.trans (congrArg (fun u ↦ deriv u x) (funext hf_per))
  have hdg_per : Function.Periodic (deriv g) T := fun x ↦
    (deriv_comp_add_const g T x).symm.trans (congrArg (fun u ↦ deriv u x) (funext hg_per))
  have hW_per := periodic_planarWronskian hdf_per hdg_per
  have hΓ_per : Function.Periodic Γ T := fun x ↦ by
    dsimp [Γ]; rw [unimodularNormalize3_affine hf hg (x + T), unimodularNormalize3_affine hf hg x,
      hW_eq (x + T), hW_eq x, hW_per x, hf_per x, hg_per x]
  have hΓ_cl : IsClosedUnimodularLift3 T Γ := (isClosedUnimodularLift3_iff T Γ).mpr
    ⟨hT, hΓ_unim, hΓ_per⟩
  have hcl := (isClosedContinuousTwoFrieze_tilingFromCurves_iff hΓ_cl hΓ_cl.dualLift3).mpr rfl
  rw [twoFriezePartner_tilingFromCurves hΓ_unim hΓ_cl.dualLift3.isUnimodularLift3,
    hΓ_cl.dualLift3_dualLift3, tilingFromCurves_affineLift_eq_affineTwoFrieze hf hg hW,
    show tilingFromCurves (dualLift3 Γ) Γ = fun p ↦ affineTwoFrieze f g (p.2, p.1) from
      funext fun ⟨x, y⟩ ↦ tilingFromCurves_dualLift3_affineLift_eq_affineTwoFrieze_swap
        hf hg hW x y] at hcl
  exact hcl

end Papers.arxiv_2603_19872
