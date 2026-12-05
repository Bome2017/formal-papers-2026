module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Massey, "Near-cancellation of
   enstrophy and strain requires shear or a balanced vortex", arXiv:2609.32543 (v1),
   https://arxiv.org/abs/2609.32543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2609_32543.InvariantFramework

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smooth No-Slip Wall Asymptotics and Dressed-Sheet Eigenvalue Escape

This module formalizes under standard Lean axioms the escape-from-cancellation analysis of
`arXiv:2609.32543v1`, covering kinematic silence and viscous-sublayer Taylor asymptotics at a
smooth no-slip wall as well as the dressed rank-one shear sheet, scalar coupling gate,
geometric-mean amplification, and square-root/small-root eigenvalue splitting away from the wall.

## Main declarations

- `Papers.arxiv_2609_32543.wallCoord`, `Papers.arxiv_2609_32543.wallPoint`,
  `Papers.arxiv_2609_32543.HasNoSlipAtWall`, `Papers.arxiv_2609_32543.wallShearStress`.
- `Papers.arxiv_2609_32543.velocityGradient_wallPoint_eq_planeShearLayer`,
  `Papers.arxiv_2609_32543.isPureShear_velocityGradient_wallPoint`,
  `Papers.arxiv_2609_32543.isSilent_velocityGradient_wallPoint`,
  `Papers.arxiv_2609_32543.half_enstrophy_velocityGradient_wallPoint`,
  `Papers.arxiv_2609_32543.strainSq_velocityGradient_wallPoint`,
  `Papers.arxiv_2609_32543.shearFraction_velocityGradient_wallPoint`,
  `Papers.arxiv_2609_32543.cancellationDefect_velocityGradient_wallPoint`.
- `Papers.arxiv_2609_32543.wall_normal_velocity_isBigO_sq`,
  `Papers.arxiv_2609_32543.wall_parallel_deriv_u2_zero_isBigO_sq`,
  `Papers.arxiv_2609_32543.wall_parallel_deriv_u2_two_isBigO_sq`,
  `Papers.arxiv_2609_32543.wall_parallel_deriv_u2_isBigO_sq`,
  `Papers.arxiv_2609_32543.wall_shearStress_deriv_u2_isBigO_sq`,
  `Papers.arxiv_2609_32543.wall_trace_sq_isBigO_sq`,
  `Papers.arxiv_2609_32543.wall_gradMagSq_sub_isBigO_y`.
- `Papers.arxiv_2609_32543.dressedSheet`, `Papers.arxiv_2609_32543.sheetGate`,
  `Papers.arxiv_2609_32543.trace_dressedSheet_sq`,
  `Papers.arxiv_2609_32543.secondInvariant_dressedSheet`,
  `Papers.arxiv_2609_32543.adjugate_planeShearLayer_eq_zero`,
  `Papers.arxiv_2609_32543.thirdInvariant_dressedSheet`,
  `Papers.arxiv_2609_32543.sheetGate_velocityGradient_eq_fderiv`,
  `Papers.arxiv_2609_32543.neg_trace_dressedSheet_sq_of_sheetGate_eq_zero`,
  `Papers.arxiv_2609_32543.neg_trace_dressedSheet_sq_sub_leading`,
  `Papers.arxiv_2609_32543.dressedSheet_escape_pos`,
  `Papers.arxiv_2609_32543.dressedSheet_escape_neg`.

## Source correspondence

- `arXiv:2609.32543v1`, , , : smooth no-slip
  wall shear-stress tensor identity, exact pure-shear silence at the wall, and viscous-sublayer
  near-wall Taylor asymptotics (`O(y^2)` for `u_2`, along-wall derivatives of `u_2`, and
  `\mathrm{tr}(a^2)`, and `O(y)` for `a^2 - |\tau|^2/\nu^2`).
- `arXiv:2609.32543v1`, , , : dressed
  rank-one sheet `g t \otimes n + \epsilon b`, scalar gate `n_i b_{ij} t_j`, exact quadratic and
  cubic invariant expansions, streamwise/spanwise wall-coordinate gate specializations, closed-gate
  silence, geometric-mean amplification, and real/imaginary square-root plus small-root eigenvalue
  escape.

## Formalization Notes

None.
-/

public section

noncomputable section

open Polynomial Filter
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ContDiff Topology Asymptotics

namespace Papers.arxiv_2609_32543

/-! ### Smooth No-Slip Wall Kinematics and Exact Wall Boundary Identity -/

/-- Spatial point `(x_1, y, x_3)` in wall coordinates on `EuclideanSpace ℝ (Fin 3)`, with
wall-normal coordinate `y = x_2`. -/
def wallCoord (x1 y x3 : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x1, y, x3]
/-- Definitional expansion of `wallCoord`. -/
theorem wallCoord_def (x1 y x3 : ℝ) :
    wallCoord x1 y x3 = WithLp.toLp 2 ![x1, y, x3] := by rfl
/-- First coordinate `(wallCoord x1 y x3).ofLp 0 = x1`. -/
@[simp, grind =]
theorem wallCoord_zero (x1 y x3 : ℝ) : (wallCoord x1 y x3).ofLp 0 = x1 := by rfl
/-- Wall-normal coordinate `(wallCoord x1 y x3).ofLp 1 = y`. -/
@[simp, grind =]
theorem wallCoord_one (x1 y x3 : ℝ) : (wallCoord x1 y x3).ofLp 1 = y := by rfl
/-- Third coordinate `(wallCoord x1 y x3).ofLp 2 = x3`. -/
@[simp, grind =]
theorem wallCoord_two (x1 y x3 : ℝ) : (wallCoord x1 y x3).ofLp 2 = x3 := by rfl

/-- Point `(x_1, 0, x_3)` on the smooth wall plane `y = 0`. -/
def wallPoint (x1 x3 : ℝ) : EuclideanSpace ℝ (Fin 3) := wallCoord x1 0 x3
/-- Definitional expansion of `wallPoint`. -/
theorem wallPoint_def (x1 x3 : ℝ) : wallPoint x1 x3 = wallCoord x1 0 x3 := by rfl
/-- First coordinate `(wallPoint x1 x3).ofLp 0 = x1`. -/
@[simp, grind =]
theorem wallPoint_zero (x1 x3 : ℝ) : (wallPoint x1 x3).ofLp 0 = x1 := by rfl
/-- Wall-normal coordinate `(wallPoint x1 x3).ofLp 1 = 0`. -/
@[simp, grind =]
theorem wallPoint_one (x1 x3 : ℝ) : (wallPoint x1 x3).ofLp 1 = 0 := by rfl
/-- Third coordinate `(wallPoint x1 x3).ofLp 2 = x3`. -/
@[simp, grind =]
theorem wallPoint_two (x1 x3 : ℝ) : (wallPoint x1 x3).ofLp 2 = x3 := by rfl

/-- A velocity field `u` satisfies the no-slip boundary condition on the smooth wall `y = 0` if
`u(x_1, 0, x_3) = 0` for all `(x_1, x_3)`. -/
def HasNoSlipAtWall (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ x1 x3 : ℝ, u (wallPoint x1 x3) = 0
/-- Definitional expansion of `HasNoSlipAtWall`. -/
theorem hasNoSlipAtWall_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    HasNoSlipAtWall u = (∀ x1 x3 : ℝ, u (wallPoint x1 x3) = 0) := by rfl
/-- Characterization of `HasNoSlipAtWall u`. -/
@[simp, grind =]
theorem hasNoSlipAtWall_iff {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} :
    HasNoSlipAtWall u ↔ ∀ x1 x3 : ℝ, u (wallPoint x1 x3) = 0 := by rfl

/-- Kinematic wall shear-stress vector
`\boldsymbol{\tau} = \nu (\partial_2 u_1, 0, \partial_2 u_3)|_{y = 0}`. -/
def wallShearStress (ν : ℝ) (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x1 x3 : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![ν * velocityGradient u (wallPoint x1 x3) 0 1, 0,
    ν * velocityGradient u (wallPoint x1 x3) 2 1]
/-- Definitional expansion of `wallShearStress`. -/
theorem wallShearStress_def (ν : ℝ) (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x1 x3 : ℝ) :
    wallShearStress ν u x1 x3 =
      WithLp.toLp 2 ![ν * velocityGradient u (wallPoint x1 x3) 0 1, 0,
        ν * velocityGradient u (wallPoint x1 x3) 2 1] := by rfl
/-- First component `\tau_1 = \nu \partial_2 u_1(x_1, 0, x_3)` of `wallShearStress`. -/
@[simp, grind =]
theorem wallShearStress_zero (ν : ℝ) (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x1 x3 : ℝ) :
    (wallShearStress ν u x1 x3).ofLp 0 = ν * velocityGradient u (wallPoint x1 x3) 0 1 := by rfl
/-- Wall-normal component `\tau_2 = 0` of `wallShearStress`. -/
@[simp, grind =]
theorem wallShearStress_one (ν : ℝ) (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x1 x3 : ℝ) : (wallShearStress ν u x1 x3).ofLp 1 = 0 := by rfl
/-- Third component `\tau_3 = \nu \partial_2 u_3(x_1, 0, x_3)` of `wallShearStress`. -/
@[simp, grind =]
theorem wallShearStress_two (ν : ℝ) (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x1 x3 : ℝ) :
    (wallShearStress ν u x1 x3).ofLp 2 = ν * velocityGradient u (wallPoint x1 x3) 2 1 := by rfl

/-- The wall shear-stress vector `\boldsymbol{\tau}` is orthogonal to the wall normal
`\boldsymbol{e}_2`. -/
theorem inner_wallShearStress_basisVec_one (ν : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x1 x3 : ℝ) :
    ⟪wallShearStress ν u x1 x3, basisVec 1⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  simp [RCLike.inner_apply, basisVec_ofLp, wallShearStress_one]

private lemma wse_differentiable_of_isIncompressible
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : IsIncompressible u) :
    Differentiable ℝ u := (isIncompressible_def u ▸ hu).1
private lemma wse_divergence_eq_zero_of_isIncompressible
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : IsIncompressible u)
    (x : EuclideanSpace ℝ (Fin 3)) : divergence u x = 0 := (isIncompressible_def u ▸ hu).2 x
private def wseProj (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).toContinuousLinearMap

private lemma wse_wallCoord_eq_add_smul_zero (x1 y x3 : ℝ) :
    wallCoord x1 y x3 = wallCoord 0 y x3 + x1 • basisVec 0 := by
  ext i; fin_cases i <;> simp [wallCoord_zero, wallCoord_one, wallCoord_two, basisVec_ofLp]
private lemma wse_wallCoord_eq_add_smul_one (x1 y x3 : ℝ) :
    wallCoord x1 y x3 = wallCoord x1 0 x3 + y • basisVec 1 := by
  ext i; fin_cases i <;> simp [wallCoord_zero, wallCoord_one, wallCoord_two, basisVec_ofLp]
private lemma wse_wallCoord_eq_add_smul_two (x1 y x3 : ℝ) :
    wallCoord x1 y x3 = wallCoord x1 y 0 + x3 • basisVec 2 := by
  ext i; fin_cases i <;> simp [wallCoord_zero, wallCoord_one, wallCoord_two, basisVec_ofLp]

private lemma wse_hasDerivAt_wallCoord_zero (x1 y x3 : ℝ) :
    HasDerivAt (fun t ↦ wallCoord t y x3) (basisVec 0) x1 := by
  have h : (fun t ↦ wallCoord t y x3) = fun t ↦ wallCoord 0 y x3 + t • basisVec 0 :=
    funext fun t ↦ wse_wallCoord_eq_add_smul_zero t y x3
  rw [h]; simpa using ((hasDerivAt_id x1).smul_const (basisVec 0)).const_add (wallCoord 0 y x3)
private lemma wse_hasDerivAt_wallCoord_one (x1 y x3 : ℝ) :
    HasDerivAt (fun t ↦ wallCoord x1 t x3) (basisVec 1) y := by
  have h : (fun t ↦ wallCoord x1 t x3) = fun t ↦ wallCoord x1 0 x3 + t • basisVec 1 :=
    funext fun t ↦ wse_wallCoord_eq_add_smul_one x1 t x3
  rw [h]; simpa using ((hasDerivAt_id y).smul_const (basisVec 1)).const_add (wallCoord x1 0 x3)
private lemma wse_hasDerivAt_wallCoord_two (x1 y x3 : ℝ) :
    HasDerivAt (fun t ↦ wallCoord x1 y t) (basisVec 2) x3 := by
  have h : (fun t ↦ wallCoord x1 y t) = fun t ↦ wallCoord x1 y 0 + t • basisVec 2 :=
    funext fun t ↦ wse_wallCoord_eq_add_smul_two x1 y t
  rw [h]; simpa using ((hasDerivAt_id x3).smul_const (basisVec 2)).const_add (wallCoord x1 y 0)

private lemma wse_contDiff_wallCoord_one {n : WithTop ℕ∞} (x1 x3 : ℝ) :
    ContDiff ℝ n (fun t ↦ wallCoord x1 t x3) := by
  have h : (fun t ↦ wallCoord x1 t x3) = fun t ↦ wallCoord x1 0 x3 + t • basisVec 1 :=
    funext fun t ↦ wse_wallCoord_eq_add_smul_one x1 t x3
  rw [h]; exact contDiff_const.add (contDiff_id.smul contDiff_const)

/-- No slip removes every first wall-parallel derivative `\partial_1 u_i` at `y = 0`. -/
theorem velocityGradient_wallPoint_col_zero
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x1 x3 : ℝ}
    (hu : DifferentiableAt ℝ u (wallPoint x1 x3)) (hns : HasNoSlipAtWall u) (i : Fin 3) :
    velocityGradient u (wallPoint x1 x3) i 0 = 0 := by
  have hconst : (fun t ↦ u (wallCoord t 0 x3)) = fun _ ↦ 0 := funext fun t ↦ hns t x3
  have hd : HasDerivAt (fun t ↦ u (wallCoord t 0 x3))
      (fderiv ℝ u (wallPoint x1 x3) (basisVec 0)) x1 :=
    hu.hasFDerivAt.comp_hasDerivAt x1 (wse_hasDerivAt_wallCoord_zero x1 0 x3)
  have h0 : fderiv ℝ u (wallPoint x1 x3) (basisVec 0) = 0 := by
    rw [← hd.deriv, hconst, deriv_const]
  rw [velocityGradient_apply, h0, PiLp.zero_apply]

/-- No slip removes every third wall-parallel derivative `\partial_3 u_i` at `y = 0`. -/
theorem velocityGradient_wallPoint_col_two
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x1 x3 : ℝ}
    (hu : DifferentiableAt ℝ u (wallPoint x1 x3)) (hns : HasNoSlipAtWall u) (i : Fin 3) :
    velocityGradient u (wallPoint x1 x3) i 2 = 0 := by
  have hconst : (fun t ↦ u (wallCoord x1 0 t)) = fun _ ↦ 0 := funext fun t ↦ hns x1 t
  have hd : HasDerivAt (fun t ↦ u (wallCoord x1 0 t))
      (fderiv ℝ u (wallPoint x1 x3) (basisVec 2)) x3 :=
    hu.hasFDerivAt.comp_hasDerivAt x3 (wse_hasDerivAt_wallCoord_two x1 0 x3)
  have h0 : fderiv ℝ u (wallPoint x1 x3) (basisVec 2) = 0 := by
    rw [← hd.deriv, hconst, deriv_const]
  rw [velocityGradient_apply, h0, PiLp.zero_apply]

/-- Continuity (`\nabla \cdot u = 0`) together with no slip removes the wall-normal derivative
`\partial_2 u_2` at `y = 0`. -/
theorem velocityGradient_wallPoint_one_one
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : IsIncompressible u) (hns : HasNoSlipAtWall u) (x1 x3 : ℝ) :
    velocityGradient u (wallPoint x1 x3) 1 1 = 0 := by
  have hdiv : divergence u (wallPoint x1 x3) = 0 :=
    wse_divergence_eq_zero_of_isIncompressible hu (wallPoint x1 x3)
  have hu_at : DifferentiableAt ℝ u (wallPoint x1 x3) :=
    wse_differentiable_of_isIncompressible hu (wallPoint x1 x3)
  rw [divergence_def, Matrix.trace, Fin.sum_univ_three] at hdiv
  simp only [Matrix.diag_apply] at hdiv
  have h00 := velocityGradient_wallPoint_col_zero hu_at hns 0
  have h22 := velocityGradient_wallPoint_col_two hu_at hns 2
  linarith

/-- Exact wall boundary tensor identity: for an incompressible velocity field `u` satisfying
no slip at `y = 0` and nonzero kinematic viscosity `\nu`,
`\nabla u|_{y=0} = \frac{1}{\nu} \boldsymbol{\tau} \otimes \boldsymbol{e}_2`. -/
theorem velocityGradient_wallPoint_eq_planeShearLayer
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ν : ℝ}
    (hu : IsIncompressible u) (hns : HasNoSlipAtWall u) (hν : ν ≠ 0) (x1 x3 : ℝ) :
    velocityGradient u (wallPoint x1 x3) =
      planeShearLayer (1 / ν) (wallShearStress ν u x1 x3) (basisVec 1) := by
  have hu_at := wse_differentiable_of_isIncompressible hu (wallPoint x1 x3)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, planeShearLayer_apply, basisVec_ofLp,
      wallShearStress_zero, wallShearStress_one, wallShearStress_two, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, mul_zero, mul_one]
  · exact velocityGradient_wallPoint_col_zero hu_at hns 0
  · field_simp
  · exact velocityGradient_wallPoint_col_two hu_at hns 0
  · exact velocityGradient_wallPoint_col_zero hu_at hns 1
  · exact velocityGradient_wallPoint_one_one hu hns x1 x3
  · exact velocityGradient_wallPoint_col_two hu_at hns 1
  · exact velocityGradient_wallPoint_col_zero hu_at hns 2
  · field_simp
  · exact velocityGradient_wallPoint_col_two hu_at hns 2

/-- At a smooth no-slip wall, the velocity gradient of any incompressible flow is pure shear. -/
theorem isPureShear_velocityGradient_wallPoint
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : IsIncompressible u) (hns : HasNoSlipAtWall u) (x1 x3 : ℝ) :
    IsPureShear (velocityGradient u (wallPoint x1 x3)) := by
  rw [velocityGradient_wallPoint_eq_planeShearLayer hu hns one_ne_zero x1 x3]
  exact isPureShear_planeShearLayer_of_ortho (1 / 1) (inner_wallShearStress_basisVec_one 1 u x1 x3)

/-- At a smooth no-slip wall, the velocity gradient of any incompressible flow is silent
(`\frac{1}{2} \omega^2 - s^2 = 0`). -/
theorem isSilent_velocityGradient_wallPoint
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : IsIncompressible u) (hns : HasNoSlipAtWall u) (x1 x3 : ℝ) :
    IsSilent (velocityGradient u (wallPoint x1 x3)) :=
  (isPureShear_velocityGradient_wallPoint hu hns x1 x3).isSilent

private lemma wse_gradMagSq_planeShearLayer_basisVec_one (g : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    gradMagSq (planeShearLayer g v (basisVec 1)) = g ^ 2 * ‖v‖ ^ 2 := by
  rw [gradMagSq_eq_sum_sq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, planeShearLayer_apply, basisVec_ofLp, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, mul_zero, zero_pow two_ne_zero, mul_one, zero_add, add_zero, Real.norm_eq_abs,
    sq_abs]
  ring

/-- At a smooth no-slip wall, `\frac{1}{2} \omega^2 = \|\boldsymbol{\tau}\|^2 / (2 \nu^2)`. -/
theorem half_enstrophy_velocityGradient_wallPoint
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ν : ℝ}
    (hu : IsIncompressible u) (hns : HasNoSlipAtWall u) (hν : ν ≠ 0) (x1 x3 : ℝ) :
    (1 / 2 : ℝ) * enstrophy (velocityGradient u (wallPoint x1 x3)) =
      ‖wallShearStress ν u x1 x3‖ ^ 2 / (2 * ν ^ 2) := by
  have hsil : (1 / 2 : ℝ) * enstrophy (velocityGradient u (wallPoint x1 x3)) -
      strainSq (velocityGradient u (wallPoint x1 x3)) = 0 :=
    isSilent_iff.mp (isSilent_velocityGradient_wallPoint hu hns x1 x3)
  have hsum := gradMagSq_eq_half_enstrophy_add_strainSq (velocityGradient u (wallPoint x1 x3))
  have hmag : gradMagSq (velocityGradient u (wallPoint x1 x3)) =
      (1 / ν) ^ 2 * ‖wallShearStress ν u x1 x3‖ ^ 2 := by
    rw [velocityGradient_wallPoint_eq_planeShearLayer hu hns hν x1 x3,
      wse_gradMagSq_planeShearLayer_basisVec_one]
  have hdiv : (1 / ν) ^ 2 * ‖wallShearStress ν u x1 x3‖ ^ 2 =
      2 * (‖wallShearStress ν u x1 x3‖ ^ 2 / (2 * ν ^ 2)) := by field_simp
  linarith

/-- At a smooth no-slip wall, `s^2 = \|\boldsymbol{\tau}\|^2 / (2 \nu^2)`. -/
theorem strainSq_velocityGradient_wallPoint
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ν : ℝ}
    (hu : IsIncompressible u) (hns : HasNoSlipAtWall u) (hν : ν ≠ 0) (x1 x3 : ℝ) :
    strainSq (velocityGradient u (wallPoint x1 x3)) =
      ‖wallShearStress ν u x1 x3‖ ^ 2 / (2 * ν ^ 2) := by
  have hsil : (1 / 2 : ℝ) * enstrophy (velocityGradient u (wallPoint x1 x3)) -
      strainSq (velocityGradient u (wallPoint x1 x3)) = 0 :=
    isSilent_iff.mp (isSilent_velocityGradient_wallPoint hu hns x1 x3)
  linarith [half_enstrophy_velocityGradient_wallPoint hu hns hν x1 x3]

/-- At a smooth no-slip wall, the cancellation defect vanishes identically (`\chi = 0`). -/
theorem cancellationDefect_velocityGradient_wallPoint
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : IsIncompressible u) (hns : HasNoSlipAtWall u) (x1 x3 : ℝ) :
    cancellationDefect (velocityGradient u (wallPoint x1 x3)) = 0 := by
  have hsil := isSilent_iff.mp (isSilent_velocityGradient_wallPoint hu hns x1 x3)
  rw [cancellationDefect_def, hsil, abs_zero, zero_div]

/-- Wherever the wall shear stress `\boldsymbol{\tau}` is nonzero, the shear fraction at the wall
equals unity (`f = 1`). -/
theorem shearFraction_velocityGradient_wallPoint
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ν : ℝ}
    (hu : IsIncompressible u) (hns : HasNoSlipAtWall u) (hν : ν ≠ 0) {x1 x3 : ℝ}
    (hτ : wallShearStress ν u x1 x3 ≠ 0) :
    shearFraction (velocityGradient u (wallPoint x1 x3)) = 1 := by
  have hmag : gradMagSq (velocityGradient u (wallPoint x1 x3)) =
      (1 / ν) ^ 2 * ‖wallShearStress ν u x1 x3‖ ^ 2 := by
    rw [velocityGradient_wallPoint_eq_planeShearLayer hu hns hν x1 x3,
      wse_gradMagSq_planeShearLayer_basisVec_one]
  have hpos : 0 < gradMagSq (velocityGradient u (wallPoint x1 x3)) := by
    rw [hmag]
    exact mul_pos (sq_pos_of_ne_zero (one_div_ne_zero hν))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hτ))
  exact (shearFraction_eq_one_iff_isPureShear (gradMagSq_pos_iff.mp hpos)).mpr
    (isPureShear_velocityGradient_wallPoint hu hns x1 x3)

/-! ### Viscous Sublayer Near-Wall Taylor Asymptotics -/

private lemma wse_isBigO_sq_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf0 : f 0 = 0) (hf1 : deriv f 0 = 0) :
    f =O[𝓝 0] (fun y : ℝ ↦ y ^ 2) := by
  have htaylor := (taylor_isLittleO_univ (x₀ := 0) (n := 2) hf).isBigO
  have hpoly : ∀ y : ℝ, taylorWithinEval f 2 Set.univ 0 y =
      ((1 / 2 : ℝ) * iteratedDerivWithin 2 f Set.univ 0) * y ^ 2 := fun y ↦ by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDerivWithin_zero, iteratedDerivWithin_one, derivWithin_univ, hf0, hf1,
      sub_zero, smul_eq_mul]
    norm_num; ring
  have hO_poly : (fun y : ℝ ↦ taylorWithinEval f 2 Set.univ 0 y) =O[𝓝 0] (fun y : ℝ ↦ y ^ 2) := by
    simp_rw [hpoly]
    exact (Asymptotics.isBigO_refl (fun y : ℝ ↦ y ^ 2) (𝓝 0)).const_mul_left _
  have hO_rem : (fun y : ℝ ↦ f y - taylorWithinEval f 2 Set.univ 0 y) =O[𝓝 0]
      (fun y : ℝ ↦ y ^ 2) := by
    simpa only [sub_zero] using htaylor
  simpa only [sub_add_cancel] using hO_rem.add hO_poly

private lemma wse_isBigO_id_of_contDiff_one {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) :
    f =O[𝓝 0] (fun y : ℝ ↦ y) := by
  have hd := (hf.differentiable one_ne_zero 0).hasFDerivAt.isBigO_sub
  simpa only [hf0, sub_zero] using hd

private lemma wse_contDiff_fderiv_eval_ofLp
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ 3 u) (w : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ContDiff ℝ 2 (fun x ↦ (fderiv ℝ u x w).ofLp i) := by
  have hfu : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (m := 2) (by norm_num)
  have hev : ContDiff ℝ 2 (fun x ↦ fderiv ℝ u x w) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) w).contDiff.comp hfu
  exact (wseProj i).contDiff.comp hev

private lemma wse_isIncompressible_of_contDiff_three
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ 3 u) (hdiv : ∀ x, divergence u x = 0) : IsIncompressible u := by
  rw [isIncompressible_def]
  exact ⟨hu.differentiable (by norm_num), hdiv⟩

/-- In the viscous sublayer of a smooth incompressible no-slip flow, the wall-normal velocity
component satisfies `u_2(x_1, y, x_3) = O(y^2)` as `y → 0`. -/
theorem wall_normal_velocity_isBigO_sq
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ 3 u) (hdiv : ∀ x, divergence u x = 0) (hns : HasNoSlipAtWall u)
    (x1 x3 : ℝ) :
    (fun y : ℝ ↦ (u (wallCoord x1 y x3)).ofLp 1) =O[𝓝 0] (fun y : ℝ ↦ y ^ 2) := by
  let g : ℝ → ℝ := fun y ↦ (u (wallCoord x1 y x3)).ofLp 1
  have hg_cd : ContDiff ℝ 2 g :=
    (wseProj 1).contDiff.comp
      ((hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp (wse_contDiff_wallCoord_one x1 x3))
  have hg0 : g 0 = 0 := by
    change (u (wallPoint x1 x3)).ofLp 1 = 0
    rw [hns x1 x3, PiLp.zero_apply]
  have hd_u : HasDerivAt (fun y ↦ u (wallCoord x1 y x3))
      (fderiv ℝ u (wallPoint x1 x3) (basisVec 1)) 0 :=
    ((hu.differentiable (by norm_num) (wallPoint x1 x3)).hasFDerivAt).comp_hasDerivAt 0
      (wse_hasDerivAt_wallCoord_one x1 0 x3)
  have hd_g : HasDerivAt g (velocityGradient u (wallPoint x1 x3) 1 1) 0 := by
    rw [velocityGradient_apply]
    exact (wseProj 1).hasFDerivAt.comp_hasDerivAt 0 hd_u
  have hg1 : deriv g 0 = 0 := by
    rw [hd_g.deriv]
    exact velocityGradient_wallPoint_one_one (wse_isIncompressible_of_contDiff_three hu hdiv)
      hns x1 x3
  exact wse_isBigO_sq_of_contDiff_two hg_cd hg0 hg1

/-- Along any wall-parallel direction `w` (`w_2 = 0`), the wall-normal velocity directional
derivative `(D u(x_1, y, x_3) w)_2` carries no `O(y)` term and satisfies `= O(y^2)` as `y → 0`. -/
theorem wall_parallel_deriv_u2_isBigO_sq
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ 3 u) (hdiv : ∀ x, divergence u x = 0) (hns : HasNoSlipAtWall u)
    (x1 x3 : ℝ) {w : EuclideanSpace ℝ (Fin 3)} (hw : w.ofLp 1 = 0) :
    (fun y : ℝ ↦ (fderiv ℝ u (wallCoord x1 y x3) w).ofLp 1) =O[𝓝 0] (fun y : ℝ ↦ y ^ 2) := by
  let g : ℝ → ℝ := fun y ↦ (fderiv ℝ u (wallCoord x1 y x3) w).ofLp 1
  have hg_cd : ContDiff ℝ 2 g :=
    (wse_contDiff_fderiv_eval_ofLp hu w 1).comp (wse_contDiff_wallCoord_one x1 x3)
  have hw_decomp : w = w.ofLp 0 • basisVec 0 + w.ofLp 2 • basisVec 2 := by
    ext i; fin_cases i <;> simp [basisVec_ofLp, hw]
  have hinc := wse_isIncompressible_of_contDiff_three hu hdiv
  have hu_at : DifferentiableAt ℝ u (wallPoint x1 x3) :=
    wse_differentiable_of_isIncompressible hinc (wallPoint x1 x3)
  have hg0 : g 0 = 0 := by
    change (fderiv ℝ u (wallPoint x1 x3) w).ofLp 1 = 0
    rw [hw_decomp, map_add, map_smul, map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← velocityGradient_apply,
      velocityGradient_wallPoint_col_zero hu_at hns 1,
      velocityGradient_wallPoint_col_two hu_at hns 1, mul_zero, add_zero]
  have hfu : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (m := 2) (by norm_num)
  have hfu_at : DifferentiableAt ℝ (fderiv ℝ u) (wallPoint x1 x3) :=
    hfu.differentiable (by norm_num) (wallPoint x1 x3)
  have hd_fu : HasDerivAt (fun y ↦ fderiv ℝ u (wallCoord x1 y x3))
      (fderiv ℝ (fderiv ℝ u) (wallPoint x1 x3) (basisVec 1)) 0 :=
    hfu_at.hasFDerivAt.comp_hasDerivAt 0 (wse_hasDerivAt_wallCoord_one x1 0 x3)
  have hd_g : HasDerivAt g
      ((fderiv ℝ (fderiv ℝ u) (wallPoint x1 x3) (basisVec 1) w).ofLp 1) 0 :=
    (((wseProj 1).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) w)).hasFDerivAt).comp_hasDerivAt
      0 hd_fu
  have hsymm : IsSymmSndFDerivAt ℝ u (wallPoint x1 x3) :=
    ((hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (x := wallPoint x1 x3)).isSymmSndFDerivAt (by simp)
  have hd_x1 : (fderiv ℝ (fderiv ℝ u) (wallPoint x1 x3) (basisVec 0) (basisVec 1)).ofLp 1 = 0 := by
    have hconst : (fun t ↦ velocityGradient u (wallPoint t x3) 1 1) = fun _ ↦ 0 :=
      funext fun t ↦ velocityGradient_wallPoint_one_one hinc hns t x3
    have hd_t : HasDerivAt (fun t ↦ velocityGradient u (wallPoint t x3) 1 1)
        ((fderiv ℝ (fderiv ℝ u) (wallPoint x1 x3) (basisVec 0) (basisVec 1)).ofLp 1) x1 := by
      simp only [velocityGradient_apply, wallPoint_def]
      exact (((wseProj 1).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
        (basisVec 1))).hasFDerivAt).comp_hasDerivAt x1
        (hfu_at.hasFDerivAt.comp_hasDerivAt x1 (wse_hasDerivAt_wallCoord_zero x1 0 x3))
    rw [← hd_t.deriv, hconst, deriv_const]
  have hd_x3 : (fderiv ℝ (fderiv ℝ u) (wallPoint x1 x3) (basisVec 2) (basisVec 1)).ofLp 1 = 0 := by
    have hconst : (fun t ↦ velocityGradient u (wallPoint x1 t) 1 1) = fun _ ↦ 0 :=
      funext fun t ↦ velocityGradient_wallPoint_one_one hinc hns x1 t
    have hd_t : HasDerivAt (fun t ↦ velocityGradient u (wallPoint x1 t) 1 1)
        ((fderiv ℝ (fderiv ℝ u) (wallPoint x1 x3) (basisVec 2) (basisVec 1)).ofLp 1) x3 := by
      simp only [velocityGradient_apply, wallPoint_def]
      exact (((wseProj 1).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
        (basisVec 1))).hasFDerivAt).comp_hasDerivAt x3
        (hfu_at.hasFDerivAt.comp_hasDerivAt x3 (wse_hasDerivAt_wallCoord_two x1 0 x3))
    rw [← hd_t.deriv, hconst, deriv_const]
  have hg1 : deriv g 0 = 0 := by
    rw [hd_g.deriv, hsymm.eq (basisVec 1) w]
    conv_lhs => rw [hw_decomp]
    simp only [map_add, map_smul, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hd_x1, hd_x3, mul_zero, add_zero]
  exact wse_isBigO_sq_of_contDiff_two hg_cd hg0 hg1

/-- Near a smooth no-slip wall, `\partial_1 u_2(x_1, y, x_3) = O(y^2)` as `y → 0`. -/
theorem wall_parallel_deriv_u2_zero_isBigO_sq
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ 3 u) (hdiv : ∀ x, divergence u x = 0) (hns : HasNoSlipAtWall u)
    (x1 x3 : ℝ) :
    (fun y : ℝ ↦ velocityGradient u (wallCoord x1 y x3) 1 0) =O[𝓝 0] (fun y : ℝ ↦ y ^ 2) := by
  simpa only [velocityGradient_apply] using
    wall_parallel_deriv_u2_isBigO_sq hu hdiv hns x1 x3 (w := basisVec 0) (by simp [basisVec_ofLp])

/-- Near a smooth no-slip wall, `\partial_3 u_2(x_1, y, x_3) = O(y^2)` as `y → 0`. -/
theorem wall_parallel_deriv_u2_two_isBigO_sq
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ 3 u) (hdiv : ∀ x, divergence u x = 0) (hns : HasNoSlipAtWall u)
    (x1 x3 : ℝ) :
    (fun y : ℝ ↦ velocityGradient u (wallCoord x1 y x3) 1 2) =O[𝓝 0] (fun y : ℝ ↦ y ^ 2) := by
  simpa only [velocityGradient_apply] using
    wall_parallel_deriv_u2_isBigO_sq hu hdiv hns x1 x3 (w := basisVec 2) (by simp [basisVec_ofLp])

/-- The wall shuts the sheet gate kinematically: along the wall shear-stress vector
`\boldsymbol{\tau}`, the wall-normal velocity derivative vanishes to order `O(y^2)`. -/
theorem wall_shearStress_deriv_u2_isBigO_sq
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ν : ℝ}
    (hu : ContDiff ℝ 3 u) (hdiv : ∀ x, divergence u x = 0) (hns : HasNoSlipAtWall u)
    (x1 x3 : ℝ) :
    (fun y : ℝ ↦ (fderiv ℝ u (wallCoord x1 y x3) (wallShearStress ν u x1 x3)).ofLp 1) =O[𝓝 0]
      (fun y : ℝ ↦ y ^ 2) :=
  wall_parallel_deriv_u2_isBigO_sq hu hdiv hns x1 x3 (wallShearStress_one ν u x1 x3)

private lemma wse_velocityGradient_entry_contDiff
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ 3 u)
    (x1 x3 : ℝ) (i j : Fin 3) :
    ContDiff ℝ 2 (fun y ↦ velocityGradient u (wallCoord x1 y x3) i j) := by
  simp only [velocityGradient_apply]
  exact (wse_contDiff_fderiv_eval_ofLp hu (basisVec j) i).comp (wse_contDiff_wallCoord_one x1 x3)

private lemma wse_velocityGradient_entry_isBigO_one
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ 3 u)
    (x1 x3 : ℝ) (i j : Fin 3) :
    (fun y ↦ velocityGradient u (wallCoord x1 y x3) i j) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
  ((wse_velocityGradient_entry_contDiff hu x1 x3 i j).continuous.continuousAt).isBigO

private lemma wse_velocityGradient_entry_isBigO_y
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ 3 u)
    {x1 x3 : ℝ} {i j : Fin 3} (h0 : velocityGradient u (wallPoint x1 x3) i j = 0) :
    (fun y ↦ velocityGradient u (wallCoord x1 y x3) i j) =O[𝓝 0] (fun y : ℝ ↦ y) :=
  wse_isBigO_id_of_contDiff_one
    ((wse_velocityGradient_entry_contDiff hu x1 x3 i j).of_le (by norm_num)) h0

/-- Near a smooth no-slip wall, `\mathrm{tr}(\nabla u(x_1, y, x_3)^2) = O(y^2)` as `y → 0`. -/
theorem wall_trace_sq_isBigO_sq
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ 3 u) (hdiv : ∀ x, divergence u x = 0) (hns : HasNoSlipAtWall u)
    (x1 x3 : ℝ) :
    (fun y : ℝ ↦ ((velocityGradient u (wallCoord x1 y x3)) ^ 2).trace) =O[𝓝 0]
      (fun y : ℝ ↦ y ^ 2) := by
  have hinc := wse_isIncompressible_of_contDiff_three hu hdiv
  have hu_at : DifferentiableAt ℝ u (wallPoint x1 x3) :=
    wse_differentiable_of_isIncompressible hinc (wallPoint x1 x3)
  let A : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun y ↦ velocityGradient u (wallCoord x1 y x3)
  have htr : ∀ y : ℝ, ((A y) ^ 2).trace =
      (A y 0 0 * A y 0 0 + A y 1 1 * A y 1 1 + A y 2 2 * A y 2 2) +
        2 * (A y 0 2 * A y 2 0) + 2 * (A y 0 1 * A y 1 0) + 2 * (A y 1 2 * A y 2 1) := by
    intro y; rw [sq, Matrix.trace]; simp [Fin.sum_univ_three, Matrix.mul_apply]; ring
  have h00 := wse_velocityGradient_entry_isBigO_y hu
    (velocityGradient_wallPoint_col_zero hu_at hns 0)
  have h11 := wse_velocityGradient_entry_isBigO_y hu
    (velocityGradient_wallPoint_one_one hinc hns x1 x3)
  have h22 := wse_velocityGradient_entry_isBigO_y hu
    (velocityGradient_wallPoint_col_two hu_at hns 2)
  have h02 := wse_velocityGradient_entry_isBigO_y hu
    (velocityGradient_wallPoint_col_two hu_at hns 0)
  have h20 := wse_velocityGradient_entry_isBigO_y hu
    (velocityGradient_wallPoint_col_zero hu_at hns 2)
  have t00 : (fun y ↦ A y 0 0 * A y 0 0) =O[𝓝 0] (fun y : ℝ ↦ y ^ 2) := by
    simpa only [sq] using h00.mul h00
  have t11 : (fun y ↦ A y 1 1 * A y 1 1) =O[𝓝 0] (fun y : ℝ ↦ y ^ 2) := by
    simpa only [sq] using h11.mul h11
  have t22 : (fun y ↦ A y 2 2 * A y 2 2) =O[𝓝 0] (fun y : ℝ ↦ y ^ 2) := by
    simpa only [sq] using h22.mul h22
  have t02 : (fun y ↦ 2 * (A y 0 2 * A y 2 0)) =O[𝓝 0] (fun y : ℝ ↦ y ^ 2) := by
    simpa only [sq] using (h02.mul h20).const_mul_left 2
  have t01 : (fun y ↦ 2 * (A y 0 1 * A y 1 0)) =O[𝓝 0] (fun y : ℝ ↦ y ^ 2) := by
    simpa only [one_mul] using ((wse_velocityGradient_entry_isBigO_one hu x1 x3 0 1).mul
      (wall_parallel_deriv_u2_zero_isBigO_sq hu hdiv hns x1 x3)).const_mul_left 2
  have t12 : (fun y ↦ 2 * (A y 1 2 * A y 2 1)) =O[𝓝 0] (fun y : ℝ ↦ y ^ 2) := by
    simpa only [mul_one] using ((wall_parallel_deriv_u2_two_isBigO_sq hu hdiv hns x1 x3).mul
      (wse_velocityGradient_entry_isBigO_one hu x1 x3 2 1)).const_mul_left 2
  change (fun y : ℝ ↦ ((A y) ^ 2).trace) =O[𝓝 0] (fun y : ℝ ↦ y ^ 2)
  simp_rw [htr]; exact (((t00.add t11).add t22).add t02).add t01 |>.add t12

/-- Near a smooth no-slip wall, the squared velocity-gradient magnitude satisfies
`a^2(x_1, y, x_3) = \|\boldsymbol{\tau}\|^2 / \nu^2 + O(y)` as `y → 0`. -/
theorem wall_gradMagSq_sub_isBigO_y
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ν : ℝ}
    (hu : ContDiff ℝ 3 u) (hdiv : ∀ x, divergence u x = 0) (hns : HasNoSlipAtWall u)
    (hν : ν ≠ 0) (x1 x3 : ℝ) :
    (fun y : ℝ ↦ gradMagSq (velocityGradient u (wallCoord x1 y x3)) -
      ‖wallShearStress ν u x1 x3‖ ^ 2 / ν ^ 2) =O[𝓝 0] (fun y : ℝ ↦ y) := by
  have hinc := wse_isIncompressible_of_contDiff_three hu hdiv
  let f : ℝ → ℝ := fun y ↦ gradMagSq (velocityGradient u (wallCoord x1 y x3)) -
    ‖wallShearStress ν u x1 x3‖ ^ 2 / ν ^ 2
  have hf_eq : f = fun y ↦ (∑ i : Fin 3, ∑ j : Fin 3,
      (velocityGradient u (wallCoord x1 y x3) i j) ^ 2) -
      ‖wallShearStress ν u x1 x3‖ ^ 2 / ν ^ 2 := by
    ext y; simp [f, gradMagSq_eq_sum_sq]
  have hf_cd : ContDiff ℝ 1 f := by
    rw [hf_eq]
    refine (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_).sub contDiff_const
    exact ((wse_velocityGradient_entry_contDiff hu x1 x3 i j).of_le (by norm_num)).pow 2
  have hf0 : f 0 = 0 := by
    change gradMagSq (velocityGradient u (wallPoint x1 x3)) -
      ‖wallShearStress ν u x1 x3‖ ^ 2 / ν ^ 2 = 0
    rw [velocityGradient_wallPoint_eq_planeShearLayer hinc hns hν x1 x3,
      wse_gradMagSq_planeShearLayer_basisVec_one]
    field_simp; ring
  exact wse_isBigO_id_of_contDiff_one hf_cd hf0

/-! ### Dressed Rank-One Sheet, Scalar Gate, Invariants, and Amplification -/

/-- A rank-one plane shear layer dressed with a residual perturbation:
`\boldsymbol{a} = g\,\boldsymbol{t}\otimes\boldsymbol{n} + \epsilon\,\boldsymbol{b}`. -/
def dressedSheet (g : ℝ) (t n : EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (b : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  planeShearLayer g t n + ε • b
/-- Definitional expansion of `dressedSheet`. -/
theorem dressedSheet_def (g : ℝ) (t n : EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (b : Matrix (Fin 3) (Fin 3) ℝ) :
    dressedSheet g t n ε b = planeShearLayer g t n + ε • b := by rfl
/-- Entrywise formula `(dressedSheet g t n ε b) i j = g * t_i * n_j + ε * b_{ij}`. -/
@[simp, grind =]
theorem dressedSheet_apply (g : ℝ) (t n : EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (b : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    dressedSheet g t n ε b i j = g * t.ofLp i * n.ofLp j + ε * b i j := by
  rw [dressedSheet_def, Matrix.add_apply, Matrix.smul_apply, planeShearLayer_apply, smul_eq_mul]

/-- When `t ⟂ n` and `b.trace = 0`, `dressedSheet g t n ε b` is trace-free. -/
theorem trace_dressedSheet {g ε : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (htn : ⟪t, n⟫_ℝ = 0) (hb : b.trace = 0) :
    (dressedSheet g t n ε b).trace = 0 := by
  rw [dressedSheet_def, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    planeShearLayer_trace_of_ortho g htn, hb, mul_zero, add_zero]
/-- When `t ⟂ n` and `IsTraceFree b`, `dressedSheet g t n ε b` satisfies `IsTraceFree`. -/
theorem isTraceFree_dressedSheet {g ε : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (htn : ⟪t, n⟫_ℝ = 0) (hb : IsTraceFree b) :
    IsTraceFree (dressedSheet g t n ε b) := by
  rw [isTraceFree_iff] at hb ⊢; exact trace_dressedSheet htn hb

/-- Scalar coupling gate `n_i b_{ij} t_j` governing how a dressed rank-one sheet
`g\,\boldsymbol{t}\otimes\boldsymbol{n} + \epsilon\,\boldsymbol{b}` escapes silence. -/
def sheetGate (t n : EuclideanSpace ℝ (Fin 3)) (b : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, n.ofLp i * b i j * t.ofLp j
/-- Definitional expansion of `sheetGate`. -/
theorem sheetGate_def (t n : EuclideanSpace ℝ (Fin 3)) (b : Matrix (Fin 3) (Fin 3) ℝ) :
    sheetGate t n b = ∑ i : Fin 3, ∑ j : Fin 3, n.ofLp i * b i j * t.ofLp j := by rfl

/-- Inner-product expression `sheetGate t n b = \langle \boldsymbol{n}, b \boldsymbol{t} \rangle`
using `Matrix.toEuclideanLin`. -/
theorem sheetGate_eq_inner (t n : EuclideanSpace ℝ (Fin 3)) (b : Matrix (Fin 3) (Fin 3) ℝ) :
    sheetGate t n b = ⟪n, Matrix.toEuclideanLin b t⟫_ℝ := by
  rw [sheetGate_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, dotProduct]
  rw [mul_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Trace expression `sheetGate t n b = \mathrm{tr}((\boldsymbol{t}\otimes\boldsymbol{n}) b)`. -/
theorem sheetGate_eq_trace (t n : EuclideanSpace ℝ (Fin 3)) (b : Matrix (Fin 3) (Fin 3) ℝ) :
    sheetGate t n b = (planeShearLayer 1 t n * b).trace := by
  rw [sheetGate_def, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [planeShearLayer_apply]; ring

/-- Cauchy–Schwarz bound on the scalar coupling gate for unit `t, n`:
`|sheetGate t n b| ≤ ‖b‖`. -/
theorem abs_sheetGate_le {t n : EuclideanSpace ℝ (Fin 3)} (b : Matrix (Fin 3) (Fin 3) ℝ)
    (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) : |sheetGate t n b| ≤ ‖b‖ := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.vecMulVec n.ofLp t.ofLp
  have hinner : ⟪M, b⟫_ℝ = sheetGate t n b := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, sheetGate_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [M, Matrix.vecMulVec_apply]; ring
  have ht_sq : ∑ j : Fin 3, (t.ofLp j) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) ht; rw [one_pow, EuclideanSpace.norm_sq_eq] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hn_sq : ∑ i : Fin 3, (n.ofLp i) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hn; rw [one_pow, EuclideanSpace.norm_sq_eq] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hM_sq : ‖M‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    have hsum : (∑ i : Fin 3, ∑ j : Fin 3, M i j * M i j) =
        (∑ i : Fin 3, (n.ofLp i) ^ 2) * ∑ j : Fin 3, (t.ofLp j) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [M, Matrix.vecMulVec_apply]; ring
    rw [hsum, hn_sq, ht_sq, mul_one]
  have hM : ‖M‖ = 1 := by nlinarith [norm_nonneg M, hM_sq]
  simpa only [← hinner, hM, one_mul] using abs_real_inner_le_norm M b

/-- Exact dressed-sheet trace expansion: for orthogonal `t ⟂ n`,
`\mathrm{tr}((g\,\boldsymbol{t}\otimes\boldsymbol{n} + \epsilon\,\boldsymbol{b})^2) =
2 g \epsilon \, n_i b_{ij} t_j + \epsilon^2 \mathrm{tr}(\boldsymbol{b}^2)`. -/
theorem trace_dressedSheet_sq {g ε : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (htn : ⟪t, n⟫_ℝ = 0) :
    ((dressedSheet g t n ε b) ^ 2).trace =
      2 * g * ε * sheetGate t n b + ε ^ 2 * (b ^ 2).trace := by
  let P := planeShearLayer g t n
  have hP1 : P = g • planeShearLayer 1 t n := by
    ext i j; simp [P, planeShearLayer_apply, mul_assoc]
  have hP2 : P ^ 2 = 0 := planeShearLayer_sq_of_ortho g htn
  have hsq : (dressedSheet g t n ε b) ^ 2 =
      P ^ 2 + ε • (P * b + b * P) + ε ^ 2 • (b ^ 2) := by
    rw [dressedSheet_def, sq (planeShearLayer g t n + ε • b), sq P, sq b, sq ε]
    simp only [P, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_smul]
    abel
  have htr_Pb : (P * b).trace = g * sheetGate t n b := by
    rw [hP1, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, sheetGate_eq_trace]
  have htr_bP : (b * P).trace = g * sheetGate t n b := by
    rw [Matrix.trace_mul_comm, htr_Pb]
  rw [hsq, Matrix.trace_add, Matrix.trace_add, hP2, Matrix.trace_zero, zero_add,
    Matrix.trace_smul, Matrix.trace_add, htr_Pb, htr_bP, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- Exact second invariant `Q_a` of a dressed rank-one sheet with `t ⟂ n`. -/
theorem secondInvariant_dressedSheet {g ε : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (htn : ⟪t, n⟫_ℝ = 0) :
    secondInvariant (dressedSheet g t n ε b) =
      -g * ε * sheetGate t n b - (1 / 2 : ℝ) * ε ^ 2 * (b ^ 2).trace := by
  rw [secondInvariant_def, trace_dressedSheet_sq htn]; ring

/-- Quadratic remainder bound `Q_a + g \epsilon \, n_i b_{ij} t_j = O(\epsilon^2)` as
`\epsilon \to 0`. -/
theorem secondInvariant_dressedSheet_add_isBigO {g : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (htn : ⟪t, n⟫_ℝ = 0) :
    (fun ε : ℝ ↦ secondInvariant (dressedSheet g t n ε b) + g * ε * sheetGate t n b) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 2) := by
  have h : (fun ε : ℝ ↦ secondInvariant (dressedSheet g t n ε b) + g * ε * sheetGate t n b) =
      fun ε : ℝ ↦ (-(1 / 2 : ℝ) * (b ^ 2).trace) * ε ^ 2 := by
    ext ε; rw [secondInvariant_dressedSheet htn]; ring
  rw [h]
  exact (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (𝓝 0)).const_mul_left _

/-- Every rank-one plane shear layer has zero adjugate (`\mathrm{adj}(g\,\boldsymbol{t}\otimes
\boldsymbol{n}) = 0`). -/
theorem adjugate_planeShearLayer_eq_zero (g : ℝ) (t n : EuclideanSpace ℝ (Fin 3)) :
    (planeShearLayer g t n).adjugate = 0 := by
  ext i j
  rw [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> simp [planeShearLayer_apply] <;> ring

/-- Exact third invariant `R_a` of a dressed rank-one sheet, with zero `\epsilon^0` and
`\epsilon^1` terms. -/
theorem thirdInvariant_dressedSheet (g ε : ℝ) (t n : EuclideanSpace ℝ (Fin 3))
    (b : Matrix (Fin 3) (Fin 3) ℝ) :
    thirdInvariant (dressedSheet g t n ε b) =
      -g * ε ^ 2 * (b.adjugate * planeShearLayer 1 t n).trace - ε ^ 3 * b.det := by
  rw [thirdInvariant_def, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.trace,
    Fin.sum_univ_three]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, dressedSheet_apply,
    planeShearLayer_apply]
  rw [Matrix.adjugate_fin_three]; dsimp
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  dsimp [Matrix.vecHead, Matrix.vecTail]; ring

/-- The third invariant of a dressed rank-one sheet satisfies `R_a = O(\epsilon^2)` as
`\epsilon \to 0`. -/
theorem thirdInvariant_dressedSheet_isBigO (g : ℝ) (t n : EuclideanSpace ℝ (Fin 3))
    (b : Matrix (Fin 3) (Fin 3) ℝ) :
    (fun ε : ℝ ↦ thirdInvariant (dressedSheet g t n ε b)) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
  have h : (fun ε : ℝ ↦ thirdInvariant (dressedSheet g t n ε b)) =
      fun ε : ℝ ↦ (-g * (b.adjugate * planeShearLayer 1 t n).trace) * ε ^ 2 +
        (-b.det) * ε ^ 3 := by
    ext ε; rw [thirdInvariant_dressedSheet]; ring
  rw [h]
  have h2 := (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (𝓝 0)).const_mul_left
    (-g * (b.adjugate * planeShearLayer 1 t n).trace)
  have h3 := ((Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 2 < 3)).isBigO).const_mul_left
    (-b.det)
  exact h2.add h3

private lemma wse_toEuclideanLin_velocityGradient
    (ub : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x t : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (velocityGradient ub x) t = fderiv ℝ ub x t := by
  have ht : t = ∑ j : Fin 3, t.ofLp j • basisVec j := by
    ext k; simp [Finset.sum_apply, basisVec_ofLp]
  ext i
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  conv_rhs => rw [ht, map_sum]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, velocityGradient_apply, mul_comm]

/-- For a differentiable residual velocity field `ub`, the scalar gate `sheetGate t n (\nabla ub)`
equals the along-sheet directional derivative `\partial_t (\boldsymbol{u}_b \cdot \boldsymbol{n})`
at `x`. -/
theorem sheetGate_velocityGradient_eq_fderiv
    {ub : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hub : DifferentiableAt ℝ ub x)
    (t n : EuclideanSpace ℝ (Fin 3)) :
    sheetGate t n (velocityGradient ub x) = fderiv ℝ (fun y ↦ ⟪ub y, n⟫_ℝ) x t := by
  have hfd : HasFDerivAt (fun y ↦ ⟪ub y, n⟫_ℝ)
      ((innerSL ℝ n).comp (fderiv ℝ ub x)) x := by
    have hfun : (fun y ↦ ⟪ub y, n⟫_ℝ) = fun y ↦ innerSL ℝ n (ub y) := by
      ext y; rw [innerSL_apply_apply, real_inner_comm]
    rw [hfun]
    exact (innerSL ℝ n).hasFDerivAt.comp x hub.hasFDerivAt
  rw [sheetGate_eq_inner, wse_toEuclideanLin_velocityGradient, hfd.fderiv,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]

/-- Streamwise wall-coordinate gate specialization: `sheetGate e_1 e_2 b = b_{21}`. -/
@[simp, grind =]
theorem sheetGate_basisVec_zero_one (b : Matrix (Fin 3) (Fin 3) ℝ) :
    sheetGate (basisVec 0) (basisVec 1) b = b 1 0 := by rw [sheetGate_def]; simp [basisVec_ofLp]
/-- Spanwise wall-coordinate gate specialization: `sheetGate e_3 e_2 b = b_{23}`. -/
@[simp, grind =]
theorem sheetGate_basisVec_two_one (b : Matrix (Fin 3) (Fin 3) ℝ) :
    sheetGate (basisVec 2) (basisVec 1) b = b 1 2 := by rw [sheetGate_def]; simp [basisVec_ofLp]
/-- In wall coordinates, a streamwise sheet (`t = e_1`, `n = e_2`) has gate `\partial_1 u_2`. -/
theorem sheetGate_basisVec_zero_one_velocityGradient
    (ub : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    sheetGate (basisVec 0) (basisVec 1) (velocityGradient ub x) = velocityGradient ub x 1 0 :=
  sheetGate_basisVec_zero_one (velocityGradient ub x)
/-- In wall coordinates, a spanwise sheet (`t = e_3`, `n = e_2`) has gate `\partial_3 u_2`. -/
theorem sheetGate_basisVec_two_one_velocityGradient
    (ub : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    sheetGate (basisVec 2) (basisVec 1) (velocityGradient ub x) = velocityGradient ub x 1 2 :=
  sheetGate_basisVec_two_one (velocityGradient ub x)
/-- Leading nonlinear source cross term `-2 g \epsilon \, n_i b_{ij} t_j` for a streamwise sheet
(`t = e_1`, `n = e_2`). -/
theorem streamwise_dressedSheet_leading_source (g ε : ℝ) (b : Matrix (Fin 3) (Fin 3) ℝ) :
    -2 * g * ε * sheetGate (basisVec 0) (basisVec 1) b = -2 * (g * (ε * b 1 0)) := by
  rw [sheetGate_basisVec_zero_one]; ring
/-- Leading nonlinear source cross term `-2 g \epsilon \, n_i b_{ij} t_j` for a spanwise sheet
(`t = e_3`, `n = e_2`). -/
theorem spanwise_dressedSheet_leading_source (g ε : ℝ) (b : Matrix (Fin 3) (Fin 3) ℝ) :
    -2 * g * ε * sheetGate (basisVec 2) (basisVec 1) b = -2 * (g * (ε * b 1 2)) := by
  rw [sheetGate_basisVec_two_one]; ring

/-- When a full velocity gradient decomposes as a streamwise wall-coordinate dressed sheet
`g e_1 \otimes e_2 + \epsilon b` carrying all `a_{12} = \partial_2 u_1` shear (`b_{12} = 0`),
the leading source cross term equals `-2 \partial_2 u_1 \, \partial_1 u_2`. -/
theorem streamwise_velocityGradient_leading_source
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    {g ε : ℝ} {b : Matrix (Fin 3) (Fin 3) ℝ}
    (hdec : velocityGradient u x = dressedSheet g (basisVec 0) (basisVec 1) ε b)
    (hb01 : b 0 1 = 0) :
    -2 * g * ε * sheetGate (basisVec 0) (basisVec 1) b =
      -2 * velocityGradient u x 0 1 * velocityGradient u x 1 0 := by
  have hg : velocityGradient u x 0 1 = g := by
    rw [hdec, dressedSheet_apply]; simp [basisVec_ofLp, hb01]
  have he : velocityGradient u x 1 0 = ε * b 1 0 := by
    rw [hdec, dressedSheet_apply]; simp [basisVec_ofLp]
  rw [hg, he, sheetGate_basisVec_zero_one]; ring
/-- When a full velocity gradient decomposes as a spanwise wall-coordinate dressed sheet
`g e_3 \otimes e_2 + \epsilon b` carrying all `a_{32} = \partial_2 u_3` shear (`b_{32} = 0`),
the leading source cross term equals `-2 \partial_2 u_3 \, \partial_3 u_2`. -/
theorem spanwise_velocityGradient_leading_source
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    {g ε : ℝ} {b : Matrix (Fin 3) (Fin 3) ℝ}
    (hdec : velocityGradient u x = dressedSheet g (basisVec 2) (basisVec 1) ε b)
    (hb21 : b 2 1 = 0) :
    -2 * g * ε * sheetGate (basisVec 2) (basisVec 1) b =
      -2 * velocityGradient u x 2 1 * velocityGradient u x 1 2 := by
  have hg : velocityGradient u x 2 1 = g := by
    rw [hdec, dressedSheet_apply]; simp [basisVec_ofLp, hb21]
  have he : velocityGradient u x 1 2 = ε * b 1 2 := by
    rw [hdec, dressedSheet_apply]; simp [basisVec_ofLp]
  rw [hg, he, sheetGate_basisVec_two_one]; ring

/-- Closed-gate silence of the sheet: when `t ⟂ n` and `sheetGate t n b = 0`, the pressure
source `-\mathrm{tr}(\boldsymbol{a}^2)` reduces identically to `-\epsilon^2 \mathrm{tr}(b^2)`
independent of the sheet strength `g`. -/
theorem neg_trace_dressedSheet_sq_of_sheetGate_eq_zero {g ε : ℝ}
    {t n : EuclideanSpace ℝ (Fin 3)} {b : Matrix (Fin 3) (Fin 3) ℝ}
    (htn : ⟪t, n⟫_ℝ = 0) (hgate : sheetGate t n b = 0) :
    -((dressedSheet g t n ε b) ^ 2).trace = -ε ^ 2 * (b ^ 2).trace := by
  rw [trace_dressedSheet_sq htn, hgate]; ring
/-- Closed-gate silence expressed via `secondInvariant`: when `t ⟂ n` and `sheetGate t n b = 0`,
`Q_a(g\,\boldsymbol{t}\otimes\boldsymbol{n} + \epsilon\,\boldsymbol{b})` equals
`Q_a(\epsilon\,\boldsymbol{b})`. -/
theorem secondInvariant_dressedSheet_of_sheetGate_eq_zero {g ε : ℝ}
    {t n : EuclideanSpace ℝ (Fin 3)} {b : Matrix (Fin 3) (Fin 3) ℝ}
    (htn : ⟪t, n⟫_ℝ = 0) (hgate : sheetGate t n b = 0) :
    secondInvariant (dressedSheet g t n ε b) = secondInvariant (ε • b) := by
  rw [secondInvariant_dressedSheet htn, hgate, secondInvariant_def, sq (ε • b), Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, ← sq b]; ring
/-- Geometric-mean amplification identity: for `0 ≤ g`, `0 ≤ ε`, and `t ⟂ n`, subtracting the
leading geometric-mean term `-2 (\sqrt{g \epsilon})^2 \, n_i b_{ij} t_j` from the pressure
source leaves only the `O(\epsilon^2)` residual term `-\epsilon^2 \mathrm{tr}(b^2)`. -/
theorem neg_trace_dressedSheet_sq_sub_leading {g ε : ℝ}
    {t n : EuclideanSpace ℝ (Fin 3)} {b : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : 0 ≤ g) (hε : 0 ≤ ε) (htn : ⟪t, n⟫_ℝ = 0) :
    -((dressedSheet g t n ε b) ^ 2).trace -
        (-2 * (√(g * ε)) ^ 2 * sheetGate t n b) = -ε ^ 2 * (b ^ 2).trace := by
  rw [trace_dressedSheet_sq htn, Real.sq_sqrt (mul_nonneg hg hε)]; ring

/-! ### Square-Root Eigenvalue Escape and Small Third Root -/

private lemma wse_eigenvalueMultiset_eq_of_vieta {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.trace = 0)
    {z1 z2 z3 : ℂ} (hsum : z1 + z2 + z3 = 0)
    (hquad : z1 * z2 + z1 * z3 + z2 * z3 = (secondInvariant A : ℂ))
    (hprod : -(z1 * z2 * z3) = (thirdInvariant A : ℂ)) :
    eigenvalueMultiset A = {z1, z2, z3} := by
  have hfact : (X ^ 3 + C (secondInvariant A : ℂ) * X + C (thirdInvariant A : ℂ) : ℂ[X]) =
      (X - C z1) * (X - C z2) * (X - C z3) := by
    calc (X ^ 3 + C (secondInvariant A : ℂ) * X + C (thirdInvariant A : ℂ) : ℂ[X])
        = X ^ 3 - C (z1 + z2 + z3) * X ^ 2 + C (z1 * z2 + z1 * z3 + z2 * z3) * X +
            C (-(z1 * z2 * z3)) := by rw [hsum, hquad, hprod, map_zero, zero_mul, sub_zero]
      _ = (X - C z1) * (X - C z2) * (X - C z3) := by
          simp only [map_add, map_mul, map_neg]; ring
  have hne12 : (X - C z1 : ℂ[X]) * (X - C z2) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero z1) (X_sub_C_ne_zero z2)
  have hne123 : (X - C z1 : ℂ[X]) * (X - C z2) * (X - C z3) ≠ 0 :=
    mul_ne_zero hne12 (X_sub_C_ne_zero z3)
  rw [eigenvalueMultiset_def, charpoly_complexify_eq_cubic_of_trace_eq_zero hA, hfact,
    Polynomial.roots_mul hne123, Polynomial.roots_mul hne12, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp

private lemma wse_exists_small_cubic_root_mem {g : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (hg : 0 < g) (htn : ⟪t, n⟫_ℝ = 0)
    (hc : sheetGate t n b ≠ 0) :
    ∃ (lamZero : ℝ → ℝ) (M δ₀ : ℝ), 0 < M ∧ 0 < δ₀ ∧
      (∀ ε ∈ Set.Ioo 0 δ₀, |lamZero ε| ≤ M * ε ∧
        (lamZero ε) ^ 3 + secondInvariant (dressedSheet g t n ε b) * lamZero ε +
          thirdInvariant (dressedSheet g t n ε b) = 0 ∧
        (1 / 2 : ℝ) * (g * |sheetGate t n b|) * ε ≤
          |secondInvariant (dressedSheet g t n ε b)|) := by
  classical
  let c := sheetGate t n b
  let q2 := -(1 / 2 : ℝ) * (b ^ 2).trace
  let r2 := -g * (b.adjugate * planeShearLayer 1 t n).trace
  let r3 := -b.det
  have hc_abs_ne : |c| ≠ 0 := abs_ne_zero.mpr hc
  have hgc_pos : 0 < g * |c| := mul_pos hg (abs_pos.mpr hc)
  let M : ℝ := 2 * (|r2| + |r3| + 1) / (g * |c|)
  have hM_pos : 0 < M := by positivity
  have hM_eq : g * |c| * M = 2 * (|r2| + |r3| + 1) := by dsimp only [M]; field_simp [hg.ne']
  let δ₀ : ℝ := min 1 (min (1 / (2 * (M ^ 3 + |q2| * M + 1))) ((g * |c|) / (2 * (|q2| + 1))))
  have hδ₀_pos : 0 < δ₀ := by positivity
  let P (ε x : ℝ) : ℝ :=
    x ^ 3 + secondInvariant (dressedSheet g t n ε b) * x + thirdInvariant (dressedSheet g t n ε b)
  have hP_exp : ∀ ε x : ℝ, P ε x = -g * c * ε * x + (x ^ 3 + q2 * ε ^ 2 * x + r2 * ε ^ 2 +
      r3 * ε ^ 3) := fun ε x ↦ by
    dsimp only [P, c, q2, r2, r3]
    rw [secondInvariant_dressedSheet htn, thirdInvariant_dressedSheet]; ring
  have hne : ∀ ε ∈ Set.Ioo 0 δ₀, ∃ r : ℝ, |r| ≤ M * ε ∧ P ε r = 0 := by
    intro ε hε
    have hε_pos : 0 < ε := hε.1
    have hε1 : ε ≤ 1 := le_trans hε.2.le (min_le_left _ _)
    have hε_cub : (M ^ 3 + |q2| * M) * ε ≤ 1 / 2 := by
      have hlt : ε < 1 / (2 * (M ^ 3 + |q2| * M + 1)) :=
        lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
      have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * (M ^ 3 + |q2| * M + 1))).mp hlt
      nlinarith
    have hrem : ∀ x : ℝ, |x| = M * ε →
        |x ^ 3 + q2 * ε ^ 2 * x + r2 * ε ^ 2 + r3 * ε ^ 3| ≤ (|r2| + |r3| + 1) * ε ^ 2 := by
      intro x hx
      have h1 : |x ^ 3 + q2 * ε ^ 2 * x + r2 * ε ^ 2 + r3 * ε ^ 3| ≤
          |x ^ 3| + |q2 * ε ^ 2 * x| + |r2 * ε ^ 2| + |r3 * ε ^ 3| := by
        linarith [abs_add_le (x ^ 3 + q2 * ε ^ 2 * x + r2 * ε ^ 2) (r3 * ε ^ 3),
          abs_add_le (x ^ 3 + q2 * ε ^ 2 * x) (r2 * ε ^ 2), abs_add_le (x ^ 3) (q2 * ε ^ 2 * x)]
      have hx3 : |x ^ 3| = M ^ 3 * ε ^ 3 := by rw [abs_pow, hx]; ring
      have hqx : |q2 * ε ^ 2 * x| = |q2| * M * ε ^ 3 := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_pos hε_pos, hx]; ring
      have hr2_abs : |r2 * ε ^ 2| = |r2| * ε ^ 2 := by rw [abs_mul, abs_pow, abs_of_pos hε_pos]
      have hr3_abs : |r3 * ε ^ 3| ≤ |r3| * ε ^ 2 := by
        rw [abs_mul, abs_pow, abs_of_pos hε_pos]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ε]) (abs_nonneg r3)
      nlinarith [mul_le_mul_of_nonneg_right hε_cub (sq_nonneg ε), sq_nonneg ε]
    have hMe_pos : 0 < M * ε := mul_pos hM_pos hε_pos
    have hrem_pos := hrem (M * ε) (abs_of_pos hMe_pos)
    have hrem_neg := hrem (-(M * ε)) (by rw [abs_neg, abs_of_pos hMe_pos])
    have hnn_e2 : 0 ≤ (|r2| + |r3| + 1) * ε ^ 2 := by positivity
    have hcont : ContinuousOn (P ε) (Set.Icc (-(M * ε)) (M * ε)) :=
      (((continuous_id.pow 3).add (continuous_const.mul continuous_id)).add
        continuous_const).continuousOn
    rcases lt_or_gt_of_ne (hc : c ≠ 0) with hc_neg | hc_pos
    · have hlin_neg : -g * c * ε * (-(M * ε)) = -2 * (|r2| + |r3| + 1) * ε ^ 2 := by
        rw [show -g * c * ε * (-(M * ε)) = -(g * (-c) * M) * ε ^ 2 by ring,
          ← abs_of_neg hc_neg, hM_eq]; ring
      have hlin_pos : -g * c * ε * (M * ε) = 2 * (|r2| + |r3| + 1) * ε ^ 2 := by
        rw [show -g * c * ε * (M * ε) = (g * (-c) * M) * ε ^ 2 by ring,
          ← abs_of_neg hc_neg, hM_eq]
      have h0_mem : (0 : ℝ) ∈ Set.Icc (P ε (-(M * ε))) (P ε (M * ε)) :=
        ⟨by rw [hP_exp, hlin_neg]; linarith [(abs_le.mp hrem_neg).2],
          by rw [hP_exp, hlin_pos]; linarith [(abs_le.mp hrem_pos).1]⟩
      obtain ⟨r, hr_mem, hr0⟩ :=
        intermediate_value_Icc (by linarith : -(M * ε) ≤ M * ε) hcont h0_mem
      exact ⟨r, abs_le.mpr hr_mem, hr0⟩
    · have habs : |c| = c := abs_of_pos hc_pos
      have hlin_neg : -g * c * ε * (-(M * ε)) = 2 * (|r2| + |r3| + 1) * ε ^ 2 := by
        rw [show -g * c * ε * (-(M * ε)) = (g * c * M) * ε ^ 2 by ring, ← habs, hM_eq]
      have hlin_pos : -g * c * ε * (M * ε) = -2 * (|r2| + |r3| + 1) * ε ^ 2 := by
        rw [show -g * c * ε * (M * ε) = -(g * c * M) * ε ^ 2 by ring, ← habs, hM_eq]; ring
      have h0_mem : (0 : ℝ) ∈ Set.Icc (P ε (M * ε)) (P ε (-(M * ε))) :=
        ⟨by rw [hP_exp, hlin_pos]; linarith [(abs_le.mp hrem_pos).2],
          by rw [hP_exp, hlin_neg]; linarith [(abs_le.mp hrem_neg).1]⟩
      obtain ⟨r, hr_mem, hr0⟩ :=
        intermediate_value_Icc' (by linarith : -(M * ε) ≤ M * ε) hcont h0_mem
      exact ⟨r, abs_le.mpr hr_mem, hr0⟩
  have hex : ∀ ε : ℝ, ∃ r : ℝ, ε ∈ Set.Ioo 0 δ₀ → |r| ≤ M * ε ∧ P ε r = 0 := fun ε ↦ by
    by_cases hε : ε ∈ Set.Ioo 0 δ₀
    · obtain ⟨r, hr⟩ := hne ε hε; exact ⟨r, fun _ ↦ hr⟩
    · exact ⟨0, fun h ↦ absurd h hε⟩
  choose lamZero hroot_mem using hex
  refine ⟨lamZero, M, δ₀, hM_pos, hδ₀_pos, fun ε hε ↦ ⟨(hroot_mem ε hε).1, (hroot_mem ε hε).2, ?_⟩⟩
  have hε_pos : 0 < ε := hε.1
  let Q := secondInvariant (dressedSheet g t n ε b)
  have hQ_eq : Q = -g * c * ε + q2 * ε ^ 2 := by
    dsimp only [Q, c, q2]; rw [secondInvariant_dressedSheet htn]; ring
  have hq2_eps : |q2| * ε ≤ (1 / 2 : ℝ) * (g * |c|) := by
    have hlt : ε < (g * |c|) / (2 * (|q2| + 1)) :=
      lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
    have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * (|q2| + 1))).mp hlt
    nlinarith
  have htri : |-g * c * ε| ≤ |Q| + |-q2 * ε ^ 2| := by
    rw [show -g * c * ε = Q + (-q2 * ε ^ 2) by rw [hQ_eq]; ring]; exact abs_add_le Q (-q2 * ε ^ 2)
  have hlhs : |-g * c * ε| = g * |c| * ε := by
    rw [neg_mul, neg_mul, abs_neg, abs_mul, abs_mul, abs_of_pos hg, abs_of_pos hε_pos]
  have hrhs : |-q2 * ε ^ 2| ≤ (1 / 2 : ℝ) * (g * |c|) * ε := by
    rw [neg_mul, abs_neg, abs_mul, abs_pow, abs_of_pos hε_pos]
    nlinarith [mul_le_mul_of_nonneg_right hq2_eps hε_pos.le]
  linarith

private lemma wse_exists_small_cubic_root {g : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (hg : 0 < g) (htn : ⟪t, n⟫_ℝ = 0)
    (hc : sheetGate t n b ≠ 0) :
    ∃ (lamZero : ℝ → ℝ) (M δ₀ : ℝ), 0 < M ∧ 0 < δ₀ ∧
      (∀ ε ∈ Set.Ioo 0 δ₀, |lamZero ε| ≤ M * ε ∧
        (lamZero ε) ^ 3 + secondInvariant (dressedSheet g t n ε b) * lamZero ε +
          thirdInvariant (dressedSheet g t n ε b) = 0) ∧
      (lamZero =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) ∧
      ((fun ε ↦ lamZero ε -
        (-thirdInvariant (dressedSheet g t n ε b) /
          secondInvariant (dressedSheet g t n ε b))) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) ∧
      ((fun ε ↦ lamZero ε / √(g * ε * |sheetGate t n b|)) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ √(ε / g))) := by
  let c := sheetGate t n b
  have hc_abs_ne : |c| ≠ 0 := abs_ne_zero.mpr hc
  have hgc_pos : 0 < g * |c| := mul_pos hg (abs_pos.mpr hc)
  obtain ⟨lamZero, M, δ₀, hM_pos, hδ₀_pos, hmem⟩ := wse_exists_small_cubic_root_mem hg htn hc
  have hO1 : lamZero =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨M, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with ε hε
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε.1]; exact (hmem ε hε).1
  have hO2 : (fun ε ↦ lamZero ε -
      (-thirdInvariant (dressedSheet g t n ε b) /
        secondInvariant (dressedSheet g t n ε b))) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨2 * M ^ 3 / (g * |c|), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with ε hε
    have hε_pos : 0 < ε := hε.1
    obtain ⟨hbound, hroot, hQ_lower⟩ := hmem ε hε
    let Q := secondInvariant (dressedSheet g t n ε b)
    let R := thirdInvariant (dressedSheet g t n ε b)
    have hQ_abs_pos : 0 < |Q| := lt_of_lt_of_le (by positivity) hQ_lower
    have hQ_ne : Q ≠ 0 := abs_pos.mp hQ_abs_pos
    have hdiff_eq : lamZero ε - (-R / Q) = -(lamZero ε) ^ 3 / Q := by
      have hr : (lamZero ε) ^ 3 + Q * lamZero ε + R = 0 := hroot
      field_simp; linarith
    rw [show lamZero ε - (-thirdInvariant (dressedSheet g t n ε b) /
        secondInvariant (dressedSheet g t n ε b)) = -(lamZero ε) ^ 3 / Q from hdiff_eq,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_pow, abs_pow,
      abs_of_pos hε_pos, div_le_iff₀ hQ_abs_pos]
    have hcub_le : |lamZero ε| ^ 3 ≤ M ^ 3 * ε ^ 3 := by
      calc |lamZero ε| ^ 3 ≤ (M * ε) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hbound 3
        _ = M ^ 3 * ε ^ 3 := by ring
    have h1 := mul_le_mul_of_nonneg_left hQ_lower
      (by positivity : 0 ≤ 2 * M ^ 3 / (g * |c|) * ε ^ 2)
    have h2 : 2 * M ^ 3 / (g * |c|) * ε ^ 2 * ((1 / 2 : ℝ) * (g * |c|) * ε) = M ^ 3 * ε ^ 3 := by
      field_simp [hg.ne']
    linarith
  have hO3 : (fun ε ↦ lamZero ε / √(g * ε * |c|)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ √(ε / g)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨M / √|c|, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hc_abs_pos : 0 < |c| := abs_pos.mpr hc
    have hs1_pos : 0 < √(g * ε * |c|) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hs1_pos,
      abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ hs1_pos]
    have hprod_sqrt : √(ε / g) * √(g * ε * |c|) = ε * √|c| := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ ε / g),
        show ε / g * (g * ε * |c|) = ε ^ 2 * |c| by field_simp [hg.ne'],
        Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε_pos.le]
    have hrhs : M / √|c| * √(ε / g) * √(g * ε * |c|) = M * ε := by
      have hsc_ne : √|c| ≠ 0 := (Real.sqrt_pos.mpr hc_abs_pos).ne'
      rw [mul_assoc, hprod_sqrt]; field_simp
    rw [hrhs]; exact (hmem ε hε).1
  exact ⟨lamZero, M, δ₀, hM_pos, hδ₀_pos, fun ε hε ↦ ⟨(hmem ε hε).1, (hmem ε hε).2.1⟩,
    hO1, hO2, hO3⟩

private lemma wse_sqrt_perturbation_bound {F : ℝ → ℝ} {α K δ : ℝ} (hα : 0 < α) (hK : 0 ≤ K)
    (hF : ∀ ε ∈ Set.Ioo 0 δ, 0 ≤ F ε ∧ |F ε - α * ε| ≤ K * ε ^ 2) :
    ∀ ε ∈ Set.Ioo 0 (min δ 1), |√(F ε) - √(α * ε)| ≤ (K / √α) * ε := by
  intro ε hε
  have hε_pos : 0 < ε := hε.1
  have hεδ : ε ∈ Set.Ioo 0 δ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hε1 : ε ≤ 1 := (lt_of_lt_of_le hε.2 (min_le_right _ _)).le
  obtain ⟨hF_nn, hF_diff⟩ := hF ε hεδ
  have hsα_pos : 0 < √α := Real.sqrt_pos.mpr hα
  have hsαε_pos : 0 < √(α * ε) := Real.sqrt_pos.mpr (mul_pos hα hε_pos)
  have hsum_pos : 0 < √(F ε) + √(α * ε) := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hsαε_pos
  have hprod_eq : |√(F ε) - √(α * ε)| * (√(F ε) + √(α * ε)) = |F ε - α * ε| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul]
    congr 1
    calc (√(F ε) - √(α * ε)) * (√(F ε) + √(α * ε))
        = (√(F ε)) ^ 2 - (√(α * ε)) ^ 2 := by ring
      _ = F ε - α * ε := by rw [Real.sq_sqrt hF_nn, Real.sq_sqrt (mul_pos hα hε_pos).le]
  have hsε_le : √ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hε_sq : ε ^ 2 ≤ ε * √ε := by
    have hsq : ε = √ε * √ε := (Real.mul_self_sqrt hε_pos.le).symm
    calc ε ^ 2 = ε * (√ε * √ε) := by rw [← hsq]; ring
      _ ≤ ε * (1 * √ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsε_le (Real.sqrt_nonneg _))
            hε_pos.le
      _ = ε * √ε := by ring
  have hrhs : K * ε ^ 2 ≤ (K / √α * ε) * (√(F ε) + √(α * ε)) := by
    calc K * ε ^ 2 ≤ K * (ε * √ε) := mul_le_mul_of_nonneg_left hε_sq hK
      _ = (K / √α * ε) * (√α * √ε) := by
          have hsα_ne : √α ≠ 0 := hsα_pos.ne'
          field_simp
      _ = (K / √α * ε) * √(α * ε) := by rw [Real.sqrt_mul hα.le ε]
      _ ≤ (K / √α * ε) * (√(F ε) + √(α * ε)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (by positivity)
  exact le_of_mul_le_mul_right (by linarith) hsum_pos

private lemma wse_tendsto_div_of_sub_isBigO {𝕜 : Type*} [NormedField 𝕜]
    {f w : ℝ → 𝕜} {u : 𝕜} {α : ℝ} (hα : 0 < α)
    (hw : ∀ ε : ℝ, 0 < ε → ‖w ε‖ = √α * √ε)
    (hO : (fun ε : ℝ ↦ f ε - u * w ε) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    Tendsto (fun ε : ℝ ↦ f ε / w ε) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  have hsα_pos : 0 < √α := Real.sqrt_pos.mpr hα
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hupper : Tendsto (fun ε : ℝ ↦ (C' / √α) * √ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul (C' / √α)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hC, self_mem_nhdsWithin] with ε hεC hε_pos
  change 0 < ε at hε_pos
  have hsε_pos : 0 < √ε := Real.sqrt_pos.mpr hε_pos
  have hw_norm : ‖w ε‖ = √α * √ε := hw ε hε_pos
  have hw_pos : 0 < ‖w ε‖ := by rw [hw_norm]; positivity
  have hw_ne : w ε ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
  rw [show f ε / w ε - u = (f ε - u * w ε) / w ε by field_simp, norm_div, hw_norm,
    div_le_iff₀ (mul_pos hsα_pos hsε_pos)]
  have hε_eq : ‖ε‖ = √ε * √ε := by
    rw [Real.norm_eq_abs, abs_of_pos hε_pos]; exact (Real.mul_self_sqrt hε_pos.le).symm
  have hC_le : C * ‖ε‖ ≤ C' * ‖ε‖ :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg ε)
  have hid : C' / √α * √ε * (√α * √ε) = C' * (√ε * √ε) := by
    have hsα_ne : √α ≠ 0 := hsα_pos.ne'
    field_simp
  rw [hid, ← hε_eq]; exact hεC.trans hC_le

private lemma wse_disc_bounds {F lamZero : ℝ → ℝ} {α q2 M ε : ℝ} (hε_pos : 0 < ε)
    (hbound : |lamZero ε| ≤ M * ε) (hlt : ε < α / (2 * ((|q2| + (3 / 4 : ℝ) * M ^ 2) + 1)))
    (hF_diff : |F ε - α * ε| ≤ |q2| * ε ^ 2 + (3 / 4 : ℝ) * (lamZero ε) ^ 2) :
    (1 / 2 : ℝ) * α * ε ≤ F ε ∧ |F ε - α * ε| ≤ (|q2| + (3 / 4 : ℝ) * M ^ 2) * ε ^ 2 := by
  let K : ℝ := |q2| + (3 / 4 : ℝ) * M ^ 2
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hsq_le : (lamZero ε) ^ 2 ≤ M ^ 2 * ε ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hbound 2
    rw [sq_abs] at h; linarith [show (M * ε) ^ 2 = M ^ 2 * ε ^ 2 by ring]
  have hdiff_le : |F ε - α * ε| ≤ K * ε ^ 2 := by dsimp only [K]; linarith
  have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * (K + 1))).mp hlt
  have hK_eps : K * ε ≤ (1 / 2 : ℝ) * α := by nlinarith
  have hKe2 : K * ε ^ 2 ≤ (1 / 2 : ℝ) * α * ε := by
    nlinarith [mul_le_mul_of_nonneg_right hK_eps hε_pos.le]
  exact ⟨by linarith [(abs_le.mp hdiff_le).1], hdiff_le⟩

/-- Positive-coupling square-root eigenvalue escape: for `0 < g`, `t ⟂ n`, `b.trace = 0`, and
`0 < sheetGate t n b`, the dressed rank-one sheet `dressedSheet g t n ε b` has for small `ε > 0`
three distinct real eigenvalues `lamMinus ε < lamZero ε < lamPlus ε` consisting of a straining
real pair `\pm \sqrt{g \epsilon \, n_i b_{ij} t_j} + O(\epsilon)` and a small third root
`-R_a / Q_a + O(\epsilon^2)` of order `O(\epsilon)`. -/
theorem dressedSheet_escape_pos {g : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (hg : 0 < g) (htn : ⟪t, n⟫_ℝ = 0)
    (hb : b.trace = 0) (hgate : 0 < sheetGate t n b) :
    ∃ lamPlus lamMinus lamZero : ℝ → ℝ,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        lamMinus ε < lamZero ε ∧ lamZero ε < lamPlus ε ∧
        eigenvalueMultiset (dressedSheet g t n ε b) =
          {(lamPlus ε : ℂ), (lamMinus ε : ℂ), (lamZero ε : ℂ)}) ∧
      ((fun ε ↦ lamPlus ε - √(g * ε * sheetGate t n b)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) ∧
      ((fun ε ↦ lamMinus ε + √(g * ε * sheetGate t n b)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) ∧
      Tendsto (fun ε ↦ lamPlus ε / √(g * ε * sheetGate t n b)) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto (fun ε ↦ lamMinus ε / √(g * ε * sheetGate t n b)) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) ∧
      (lamZero =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) ∧
      ((fun ε ↦ lamZero ε -
        (-thirdInvariant (dressedSheet g t n ε b) /
          secondInvariant (dressedSheet g t n ε b))) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) ∧
      ((fun ε ↦ lamZero ε / √(g * ε * sheetGate t n b)) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ √(ε / g))) := by
  let c := sheetGate t n b
  obtain ⟨lamZero, M, δ₀, hM_pos, hδ₀_pos, hroot_mem, hO_z1, hO_z2, hO_z3⟩ :=
    wse_exists_small_cubic_root hg htn hgate.ne'
  let Q (ε : ℝ) : ℝ := secondInvariant (dressedSheet g t n ε b)
  let D (ε : ℝ) : ℝ := -(Q ε + (3 / 4 : ℝ) * (lamZero ε) ^ 2)
  let lamPlus (ε : ℝ) : ℝ := -(1 / 2 : ℝ) * lamZero ε + √(D ε)
  let lamMinus (ε : ℝ) : ℝ := -(1 / 2 : ℝ) * lamZero ε - √(D ε)
  let q2 : ℝ := -(1 / 2 : ℝ) * (b ^ 2).trace
  let K : ℝ := |q2| + (3 / 4 : ℝ) * M ^ 2
  have hK_nn : 0 ≤ K := by positivity
  have hα_pos : 0 < g * c := mul_pos hg hgate
  let δ₁ : ℝ := min δ₀ (min ((g * c) / (2 * (K + 1))) ((g * c) / (2 * ((9 / 4 : ℝ) * M ^ 2 + 1))))
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hD_props : ∀ ε ∈ Set.Ioo 0 δ₁,
      (1 / 2 : ℝ) * (g * c) * ε ≤ D ε ∧ |D ε - (g * c) * ε| ≤ K * ε ^ 2 := by
    intro ε hεδ₁
    have hεδ₀ : ε ∈ Set.Ioo 0 δ₀ := ⟨hεδ₁.1, lt_of_lt_of_le hεδ₁.2 (min_le_left _ _)⟩
    have hlt : ε < (g * c) / (2 * (K + 1)) :=
      lt_of_lt_of_le hεδ₁.2 ((min_le_right _ _).trans (min_le_left _ _))
    refine wse_disc_bounds hεδ₁.1 (hroot_mem ε hεδ₀).1 hlt ?_
    have hD_eq : D ε - (g * c) * ε = (-q2 * ε ^ 2) + (-(3 / 4 : ℝ) * (lamZero ε) ^ 2) := by
      dsimp only [D, Q, c, q2]; rw [secondInvariant_dressedSheet htn]; ring
    rw [hD_eq]
    have htri := abs_add_le (-q2 * ε ^ 2) (-(3 / 4 : ℝ) * (lamZero ε) ^ 2)
    have h1 : |-q2 * ε ^ 2| = |q2| * ε ^ 2 := by
      rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    have h2 : |-(3 / 4 : ℝ) * (lamZero ε) ^ 2| = (3 / 4 : ℝ) * (lamZero ε) ^ 2 := by
      rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg _)]
    linarith
  have hev_spec : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      lamMinus ε < lamZero ε ∧ lamZero ε < lamPlus ε ∧
      eigenvalueMultiset (dressedSheet g t n ε b) =
        {(lamPlus ε : ℂ), (lamMinus ε : ℂ), (lamZero ε : ℂ)} := by
    filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with ε hεδ₁
    have hε_pos : 0 < ε := hεδ₁.1
    have hεδ₀ : ε ∈ Set.Ioo 0 δ₀ := ⟨hεδ₁.1, lt_of_lt_of_le hεδ₁.2 (min_le_left _ _)⟩
    obtain ⟨hbound, hroot⟩ := hroot_mem ε hεδ₀
    have hD_low := (hD_props ε hεδ₁).1
    have hD_pos : 0 < D ε := lt_of_lt_of_le (by positivity) hD_low
    have h94_lt : (9 / 4 : ℝ) * M ^ 2 * ε < (1 / 2 : ℝ) * (g * c) := by
      have hlt : ε < (g * c) / (2 * ((9 / 4 : ℝ) * M ^ 2 + 1)) :=
        lt_of_lt_of_le hεδ₁.2 ((min_le_right _ _).trans (min_le_right _ _))
      have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * ((9 / 4 : ℝ) * M ^ 2 + 1))).mp hlt
      nlinarith
    have h32_sq : ((3 / 2 : ℝ) * |lamZero ε|) ^ 2 < (√(D ε)) ^ 2 := by
      rw [Real.sq_sqrt hD_pos.le]
      have h := pow_le_pow_left₀ (abs_nonneg _) hbound 2
      have hlt2 := mul_lt_mul_of_pos_right h94_lt hε_pos
      nlinarith [abs_nonneg (lamZero ε)]
    have h32_lt : (3 / 2 : ℝ) * |lamZero ε| < √(D ε) := by
      nlinarith [Real.sqrt_nonneg (D ε), abs_nonneg (lamZero ε)]
    have hsq_D : (√(D ε)) ^ 2 = -Q ε - (3 / 4 : ℝ) * (lamZero ε) ^ 2 := by
      rw [Real.sq_sqrt hD_pos.le]; dsimp only [D]; ring
    have hprod12 : lamPlus ε * lamMinus ε = Q ε + (lamZero ε) ^ 2 := by
      dsimp only [lamPlus, lamMinus]; linear_combination -hsq_D
    refine ⟨by dsimp only [lamMinus]; linarith [neg_abs_le (lamZero ε)],
      by dsimp only [lamPlus]; linarith [le_abs_self (lamZero ε)], ?_⟩
    apply wse_eigenvalueMultiset_eq_of_vieta (trace_dressedSheet htn hb)
    · dsimp only [lamPlus, lamMinus]; push_cast; ring
    · have hq_real : lamPlus ε * lamMinus ε + lamPlus ε * lamZero ε + lamMinus ε * lamZero ε =
          Q ε := by
        rw [hprod12]; dsimp only [lamPlus, lamMinus]; ring
      exact_mod_cast hq_real
    · have hp_real : -(lamPlus ε * lamMinus ε * lamZero ε) =
          thirdInvariant (dressedSheet g t n ε b) := by
        rw [hprod12]; dsimp only [Q] at *; linarith [hroot]
      exact_mod_cast hp_real
  have hO_sqrt : (fun ε ↦ √(D ε) - √(g * ε * c)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
    have hsqrt_bd := wse_sqrt_perturbation_bound hα_pos hK_nn fun ε hε ↦
      ⟨by have := hε.1; exact le_trans (by positivity) (hD_props ε hε).1, (hD_props ε hε).2⟩
    rw [Asymptotics.isBigO_iff]; refine ⟨K / √(g * c), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁_pos zero_lt_one)] with ε hε
    rw [show g * ε * c = (g * c) * ε by ring, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε.1]
    exact hsqrt_bd ε hε
  have hO_plus : (fun ε ↦ lamPlus ε - √(g * ε * c)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
    have h := (hO_z1.const_mul_left (-(1 / 2 : ℝ))).add hO_sqrt
    refine h.congr_left fun ε ↦ ?_; dsimp only [lamPlus]; ring
  have hO_minus : (fun ε ↦ lamMinus ε + √(g * ε * c)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
    have h := (hO_z1.const_mul_left (-(1 / 2 : ℝ))).sub hO_sqrt
    refine h.congr_left fun ε ↦ ?_; dsimp only [lamMinus]; ring
  have hw_norm : ∀ ε : ℝ, 0 < ε → ‖√(g * ε * c)‖ = √(g * c) * √ε := fun ε hε ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), show g * ε * c = (g * c) * ε by ring,
      Real.sqrt_mul hα_pos.le]
  exact ⟨lamPlus, lamMinus, lamZero, hev_spec, hO_plus, hO_minus,
    wse_tendsto_div_of_sub_isBigO hα_pos hw_norm (by simpa only [one_mul] using hO_plus),
    wse_tendsto_div_of_sub_isBigO hα_pos hw_norm
      (by simpa only [neg_one_mul, sub_neg_eq_add] using hO_minus),
    hO_z1, hO_z2, by simpa only [abs_of_pos hgate] using hO_z3⟩

/-- Negative-coupling square-root eigenvalue escape: for `0 < g`, `t ⟂ n`, `b.trace = 0`, and
`sheetGate t n b < 0`, the dressed rank-one sheet `dressedSheet g t n ε b` has for small `ε > 0`
a swirling conjugate pair `\pm i \sqrt{g \epsilon (-n_i b_{ij} t_j)} + O(\epsilon)` and a small
real third root `-R_a / Q_a + O(\epsilon^2)` of order `O(\epsilon)`. -/
theorem dressedSheet_escape_neg {g : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (hg : 0 < g) (htn : ⟪t, n⟫_ℝ = 0)
    (hb : b.trace = 0) (hgate : sheetGate t n b < 0) :
    ∃ (lamPlus lamMinus : ℝ → ℂ) (lamZero : ℝ → ℝ),
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < (lamPlus ε).im ∧ lamMinus ε = star (lamPlus ε) ∧
        eigenvalueMultiset (dressedSheet g t n ε b) =
          {lamPlus ε, lamMinus ε, (lamZero ε : ℂ)}) ∧
      ((fun ε ↦ lamPlus ε - ((√(g * ε * (-sheetGate t n b)) : ℝ) : ℂ) * Complex.I)
        =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) ∧
      ((fun ε ↦ lamMinus ε + ((√(g * ε * (-sheetGate t n b)) : ℝ) : ℂ) * Complex.I)
        =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) ∧
      Tendsto (fun ε ↦ lamPlus ε / (((√(g * ε * (-sheetGate t n b)) : ℝ) : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto (fun ε ↦ lamMinus ε / (((√(g * ε * (-sheetGate t n b)) : ℝ) : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (-1)) ∧
      (lamZero =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) ∧
      ((fun ε ↦ lamZero ε -
        (-thirdInvariant (dressedSheet g t n ε b) /
          secondInvariant (dressedSheet g t n ε b))) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) ∧
      ((fun ε ↦ lamZero ε / √(g * ε * (-sheetGate t n b))) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ √(ε / g))) := by
  let c := sheetGate t n b
  let γ := -c
  have hγ_pos : 0 < γ := neg_pos.mpr hgate
  obtain ⟨lamZero, M, δ₀, hM_pos, hδ₀_pos, hroot_mem, hO_z1, hO_z2, hO_z3⟩ :=
    wse_exists_small_cubic_root hg htn hgate.ne
  let Q (ε : ℝ) : ℝ := secondInvariant (dressedSheet g t n ε b)
  let E (ε : ℝ) : ℝ := Q ε + (3 / 4 : ℝ) * (lamZero ε) ^ 2
  let lamPlus (ε : ℝ) : ℂ :=
    ((-(1 / 2 : ℝ) * lamZero ε : ℝ) : ℂ) + ((√(E ε) : ℝ) : ℂ) * Complex.I
  let lamMinus (ε : ℝ) : ℂ :=
    ((-(1 / 2 : ℝ) * lamZero ε : ℝ) : ℂ) - ((√(E ε) : ℝ) : ℂ) * Complex.I
  let q2 : ℝ := -(1 / 2 : ℝ) * (b ^ 2).trace
  let K : ℝ := |q2| + (3 / 4 : ℝ) * M ^ 2
  have hK_nn : 0 ≤ K := by positivity
  have hα_pos : 0 < g * γ := mul_pos hg hγ_pos
  let δ₁ : ℝ := min δ₀ ((g * γ) / (2 * (K + 1)))
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hE_props : ∀ ε ∈ Set.Ioo 0 δ₁,
      (1 / 2 : ℝ) * (g * γ) * ε ≤ E ε ∧ |E ε - (g * γ) * ε| ≤ K * ε ^ 2 := by
    intro ε hεδ₁
    have hεδ₀ : ε ∈ Set.Ioo 0 δ₀ := ⟨hεδ₁.1, lt_of_lt_of_le hεδ₁.2 (min_le_left _ _)⟩
    refine wse_disc_bounds hεδ₁.1 (hroot_mem ε hεδ₀).1
      (lt_of_lt_of_le hεδ₁.2 (min_le_right _ _)) ?_
    have hE_eq : E ε - (g * γ) * ε = (q2 * ε ^ 2) + ((3 / 4 : ℝ) * (lamZero ε) ^ 2) := by
      dsimp only [E, Q, γ, c, q2]; rw [secondInvariant_dressedSheet htn]; ring
    rw [hE_eq]
    have htri := abs_add_le (q2 * ε ^ 2) ((3 / 4 : ℝ) * (lamZero ε) ^ 2)
    have h1 : |q2 * ε ^ 2| = |q2| * ε ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    have h2 : |(3 / 4 : ℝ) * (lamZero ε) ^ 2| = (3 / 4 : ℝ) * (lamZero ε) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg _)]
    linarith
  have hev_spec : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < (lamPlus ε).im ∧ lamMinus ε = star (lamPlus ε) ∧
      eigenvalueMultiset (dressedSheet g t n ε b) =
        {lamPlus ε, lamMinus ε, (lamZero ε : ℂ)} := by
    filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with ε hεδ₁
    have hε_pos : 0 < ε := hεδ₁.1
    have hεδ₀ : ε ∈ Set.Ioo 0 δ₀ := ⟨hεδ₁.1, lt_of_lt_of_le hεδ₁.2 (min_le_left _ _)⟩
    obtain ⟨_, hroot⟩ := hroot_mem ε hεδ₀
    have hE_pos : 0 < E ε := lt_of_lt_of_le (by positivity) (hE_props ε hεδ₁).1
    have him : 0 < (lamPlus ε).im := by
      dsimp only [lamPlus]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add]
      exact Real.sqrt_pos.mpr hE_pos
    have hconj : lamMinus ε = star (lamPlus ε) := by
      dsimp only [lamPlus, lamMinus]; simp [Complex.ext_iff]
    have hprod12 : lamPlus ε * lamMinus ε = (Q ε : ℂ) + (lamZero ε : ℂ) ^ 2 := by
      have hr : (-(1 / 2 : ℝ) * lamZero ε) ^ 2 + (√(E ε)) ^ 2 = Q ε + (lamZero ε) ^ 2 := by
        rw [Real.sq_sqrt hE_pos.le]; dsimp only [E]; ring
      have hc_eq : (((-(1 / 2 : ℝ) * lamZero ε) ^ 2 + (√(E ε)) ^ 2 : ℝ) : ℂ) =
          (Q ε : ℂ) + (lamZero ε : ℂ) ^ 2 := by exact_mod_cast hr
      dsimp only [lamPlus, lamMinus]
      rw [← hc_eq]; push_cast
      linear_combination -Complex.I_sq * ((√(E ε) : ℝ) : ℂ) ^ 2
    refine ⟨him, hconj, ?_⟩
    apply wse_eigenvalueMultiset_eq_of_vieta (trace_dressedSheet htn hb)
    · dsimp only [lamPlus, lamMinus]; push_cast; ring
    · rw [hprod12]; dsimp only [lamPlus, lamMinus]; push_cast; ring
    · have hp_real : -((Q ε + (lamZero ε) ^ 2) * lamZero ε) =
          thirdInvariant (dressedSheet g t n ε b) := by
        dsimp only [Q] at *; linarith [hroot]
      rw [hprod12]; exact_mod_cast hp_real
  let w (ε : ℝ) : ℂ := ((√(g * ε * γ) : ℝ) : ℂ) * Complex.I
  have hO_re : (fun ε : ℝ ↦ ((-(1 / 2 : ℝ) * lamZero ε : ℝ) : ℂ)) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε) := by
    have h := hO_z1.const_mul_left (-(1 / 2 : ℝ))
    rw [Asymptotics.isBigO_iff] at h ⊢
    obtain ⟨C, hC⟩ := h; refine ⟨C, ?_⟩
    filter_upwards [hC] with ε hε; rwa [Complex.norm_real]
  have hO_im : (fun ε : ℝ ↦ ((√(E ε) - √(g * ε * γ) : ℝ) : ℂ) * Complex.I) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε) := by
    have hsqrt_bd := wse_sqrt_perturbation_bound hα_pos hK_nn fun ε hε ↦
      ⟨by have := hε.1; exact le_trans (by positivity) (hE_props ε hε).1, (hE_props ε hε).2⟩
    rw [Asymptotics.isBigO_iff]; refine ⟨K / √(g * γ), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁_pos zero_lt_one)] with ε hε
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      show g * ε * γ = (g * γ) * ε by ring, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε.1]
    exact hsqrt_bd ε hε
  have hO_plus : (fun ε ↦ lamPlus ε - w ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
    refine (hO_re.add hO_im).congr_left fun ε ↦ ?_
    dsimp only [lamPlus, w]; push_cast; ring
  have hO_minus : (fun ε ↦ lamMinus ε + w ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
    refine (hO_re.sub hO_im).congr_left fun ε ↦ ?_
    dsimp only [lamMinus, w]; push_cast; ring
  have hw_norm : ∀ ε : ℝ, 0 < ε → ‖w ε‖ = √(g * γ) * √ε := fun ε hε ↦ by
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), show g * ε * γ = (g * γ) * ε by ring,
      Real.sqrt_mul hα_pos.le]
  exact ⟨lamPlus, lamMinus, lamZero, hev_spec, hO_plus, hO_minus,
    wse_tendsto_div_of_sub_isBigO hα_pos hw_norm (by simpa only [one_mul] using hO_plus),
    wse_tendsto_div_of_sub_isBigO hα_pos hw_norm
      (by simpa only [neg_one_mul, sub_neg_eq_add] using hO_minus),
    hO_z1, hO_z2, by simpa only [abs_of_neg hgate] using hO_z3⟩

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Non-degenerate continuum witness at a smooth no-slip wall: a `C^3` incompressible shear flow on
`EuclideanSpace ℝ (Fin 3)` satisfying `HasNoSlipAtWall` with strictly nonzero wall shear stress,
realizing `shearFraction = 1` and `cancellationDefect = 0` at `y = 0`. -/
theorem exists_noSlip_incompressible_wall_shear_witness :
    ∃ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ 3 u ∧ IsIncompressible u ∧ HasNoSlipAtWall u ∧
      wallShearStress 1 u 0 0 ≠ 0 ∧
      shearFraction (velocityGradient u (wallPoint 0 0)) = 1 ∧
      cancellationDefect (velocityGradient u (wallPoint 0 0)) = 0 := by
  let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 ![x.ofLp 1, 0, 0]
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![wseProj 1, 0, 0])
  have hu_eq : u = L := by ext x i; fin_cases i <;> rfl
  have hu3 : ContDiff ℝ 3 u := hu_eq ▸ L.contDiff
  have hgrad : ∀ x, velocityGradient u x = planeShearLayer 1 (basisVec 0) (basisVec 1) := fun x ↦ by
    ext i j; rw [velocityGradient_apply, hu_eq, L.fderiv]
    fin_cases i <;> fin_cases j <;> simp [L, wseProj, basisVec_ofLp, planeShearLayer_apply]
  have hdiv : ∀ x, divergence u x = 0 := fun x ↦ by
    rw [divergence_def, hgrad x]
    exact planeShearLayer_trace_of_ortho 1 (by simp [inner_basisVec])
  have hinc : IsIncompressible u := wse_isIncompressible_of_contDiff_three hu3 hdiv
  have hns : HasNoSlipAtWall u := fun x1 x3 ↦ by
    ext i; fin_cases i <;> simp [u]
  have hτ_ne : wallShearStress 1 u 0 0 ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v ↦ v.ofLp 0) h0
    rw [wallShearStress_zero, hgrad, planeShearLayer_apply] at h00
    simp [basisVec_ofLp] at h00
  exact ⟨u, hu3, hinc, hns, hτ_ne,
    shearFraction_velocityGradient_wallPoint hinc hns one_ne_zero hτ_ne,
    cancellationDefect_velocityGradient_wallPoint hinc hns 0 0⟩

/-- Non-degenerate algebraic witnesses for both positive-coupling (straining real pair) and
negative-coupling (swirling conjugate pair) dressed-sheet escape. -/
theorem exists_dressedSheet_escape_pos_and_neg_witnesses :
    ∃ (t n : EuclideanSpace ℝ (Fin 3)) (bPos bNeg : Matrix (Fin 3) (Fin 3) ℝ),
      ‖t‖ = 1 ∧ ‖n‖ = 1 ∧ ⟪t, n⟫_ℝ = 0 ∧
      bPos.trace = 0 ∧ 0 < sheetGate t n bPos ∧
      bNeg.trace = 0 ∧ sheetGate t n bNeg < 0 := by
  refine ⟨basisVec 0, basisVec 1, planeShearLayer 1 (basisVec 1) (basisVec 0),
    planeShearLayer (-1) (basisVec 1) (basisVec 0), norm_basisVec 0, norm_basisVec 1,
    by simp [inner_basisVec],
    planeShearLayer_trace_of_ortho 1 (by simp [inner_basisVec]), ?_,
    planeShearLayer_trace_of_ortho (-1) (by simp [inner_basisVec]), ?_⟩
  · rw [sheetGate_basisVec_zero_one, planeShearLayer_apply]; simp [basisVec_ofLp]
  · rw [sheetGate_basisVec_zero_one, planeShearLayer_apply]; simp [basisVec_ofLp]

end Papers.arxiv_2609_32543
