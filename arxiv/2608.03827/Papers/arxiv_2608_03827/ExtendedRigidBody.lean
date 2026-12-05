module

/- Source paper attribution (adapted work):
Title: Mechanical Implications of the Teleportation of Rigid Extended Bodies from the Perspective
of Classical Mechanics and Mathematics
Authors: Robledo Maks Miranda Sette (Roblêdo Mak's Miranda Sette)
Source: arXiv:2608.03827, https://arxiv.org/abs/2608.03827
Copyright: Copyright (c) 2026 Robledo Maks Miranda Sette
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2608_03827.PointKinematics

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Extended Rigid Body Teleportation, Proposition 5.1, and Continuum Stress Distinction

This module formalizes Remark 3.8 (why momentum compatibility alone does not rule out opposite-sign
internal impulses on an extended body) and Section 5 (`\label{sec:extended}`: rigid configurations,
velocity fields, orientation-preserving jump collapse, Proposition 5.1, and the Cauchy momentum
balance distinction between net impulse, body force, and internal stress) of Roblêdo Mak's Miranda
Sette's paper *Mechanical Implications of the Teleportation of Rigid Extended Bodies from the
Perspective of Classical Mechanics and Mathematics* (`arXiv:2608.03827`).

## Main declarations

- `Papers.arxiv_2608_03827.rotateVec`: action of `Q ∈ SO(3)` on `ℝ³`, with norm preservation and
  invertibility (`norm_rotateVec`, `rotateVec_injective`, `rotateVec_surjective`,
  `rotateVec_inv_mul`).
- `Papers.arxiv_2608_03827.rigidConfigPos`, `Papers.arxiv_2608_03827.rigidVelField`,
  `Papers.arxiv_2608_03827.impulseDensity`: rigid configuration `c + Q(X - X₀)`, rigid velocity
  field `V + ω × Q(X - X₀)`, and impulse density `ρ(X) Δv(X)`.
- `Papers.arxiv_2608_03827.rigidVelField_sub`,
  `Papers.arxiv_2608_03827.rigidVelField_sub_of_same_orientation`: general velocity jump formula
  and the preserved-orientation collapse `Δv(X) = ΔV + Δω × Q(X - X₀)`.
- `Papers.arxiv_2608_03827.exists_momentumCompatible_nonzero_pointwise_velJump`,
  `Papers.arxiv_2608_03827.exists_twoPoint_rigid_zero_netImpulse_nonzero_pointwise`: witnesses for
  Remark 3.8 showing vanishing net/center-of-mass impulse alongside opposite-sign nonzero pointwise
  impulses.
- `Papers.arxiv_2608_03827.rigidVelJump_eq_zero_iff`,
  `Papers.arxiv_2608_03827.rigidVelJump_eq_zero_iff_of_insert`,
  `Papers.arxiv_2608_03827.rigidVelJump_eq_zero_iff_of_centerOfMass`,
  `Papers.arxiv_2608_03827.exists_collinear_rigidVelJump_eq_zero_ne_zero`: Proposition 5.1
  (kinematic compatibility of a rigid event when orientation is preserved and `ℬ` is noncollinear)
  together with a collinear sharpness witness.
- `Papers.arxiv_2608_03827.stressDivergence`, `Papers.arxiv_2608_03827.IsCauchyBalanced`,
  `Papers.arxiv_2608_03827.isCauchyBalanced_const_stress`,
  `Papers.arxiv_2608_03827.exists_not_isCauchyBalanced`,
  `Papers.arxiv_2608_03827.not_uniform_cross3_rotateVec`: Section 5.2 continuum momentum balance
  `ρ a = div σ + ρ b`, uniform translational jump without stress divergence, negative witness, and
  non-uniformity of nonzero angular jumps.

## Source correspondence

Anchored to `Teleportation_RBEF.tex`:
- `\label{rem:not-admissible}` (Remark 3.8):
  `exists_momentumCompatible_nonzero_pointwise_velJump`,
  `exists_twoPoint_rigid_zero_netImpulse_nonzero_pointwise`.
- `\label{sec:extended}`, `\label{eq:rigidjump}`: `rotateVec`, `rigidConfigPos`,
  `rigidVelField`, `impulseDensity`, `rigidVelField_sub`,
  `rigidVelField_sub_of_same_orientation`.
- `\label{prop:rigid}` (Proposition 5.1): `rigidVelJump_eq_zero_iff`,
  `rigidVelJump_eq_zero_iff_of_insert`, `rigidVelJump_eq_zero_iff_of_centerOfMass`,
  `exists_collinear_rigidVelJump_eq_zero_ne_zero`.
- `\label{subsec:distinct}`, `\label{eq:cauchy}` (Section 5.2): `stressDivergence`,
  `IsCauchyBalanced`, `isCauchyBalanced_const_stress`, `exists_not_isCauchyBalanced`,
  `not_uniform_cross3_rotateVec`.

## Formalization Notes

None.
-/

@[expose] public section

open Affine InnerProductGeometry Matrix MeasureTheory WithLp
open scoped EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2608_03827

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Special Orthogonal Group Action on Euclidean 3-Space -/

/-- Action of a rotation matrix `Q ∈ SO(3)` on a vector `x : ℝ³`. -/
def rotateVec (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : ℝ³) : ℝ³ :=
  toLp 2 ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp x)

/-- Definitional unfolding of `rotateVec`. -/
theorem rotateVec_def (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : ℝ³) :
    rotateVec Q x = toLp 2 ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp x) := rfl

@[simp, grind =]
theorem ofLp_rotateVec (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : ℝ³) :
    ofLp (rotateVec Q x) = (Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp x := rfl

@[simp, grind =]
theorem rotateVec_zero (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : rotateVec Q 0 = 0 := by
  ext i
  simp [rotateVec_def]

@[simp, grind =]
theorem rotateVec_one (x : ℝ³) : rotateVec 1 x = x := by
  ext i
  simp [rotateVec_def]

@[simp, grind =]
theorem rotateVec_add (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x y : ℝ³) :
    rotateVec Q (x + y) = rotateVec Q x + rotateVec Q y := by
  ext i
  simp [rotateVec_def, Matrix.mulVec_add]

@[simp, grind =]
theorem rotateVec_sub (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x y : ℝ³) :
    rotateVec Q (x - y) = rotateVec Q x - rotateVec Q y := by
  ext i
  simp [rotateVec_def, Matrix.mulVec_sub]

@[simp, grind =]
theorem rotateVec_neg (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : ℝ³) :
    rotateVec Q (-x) = -rotateVec Q x := by
  ext i
  simp [rotateVec_def, Matrix.mulVec_neg]

@[simp, grind =]
theorem rotateVec_smul (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c : ℝ) (x : ℝ³) :
    rotateVec Q (c • x) = c • rotateVec Q x := by
  ext i
  simp [rotateVec_def, Matrix.mulVec_smul]

@[simp, grind =]
theorem rotateVec_mul (Q₁ Q₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : ℝ³) :
    rotateVec (Q₁ * Q₂) x = rotateVec Q₁ (rotateVec Q₂ x) := by
  ext i
  simp [rotateVec_def, Matrix.mulVec_mulVec]

@[simp]
theorem rotateVec_inv_mul (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : ℝ³) :
    rotateVec Q⁻¹ (rotateVec Q x) = x := by
  rw [← rotateVec_mul, inv_mul_cancel, rotateVec_one]

@[simp]
theorem rotateVec_mul_inv (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : ℝ³) :
    rotateVec Q (rotateVec Q⁻¹ x) = x := by
  rw [← rotateVec_mul, mul_inv_cancel, rotateVec_one]

/-- Rotations in `SO(3)` preserve inner products on `ℝ³`. -/
@[simp, grind =]
theorem inner_rotateVec (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x y : ℝ³) :
    ⟪rotateVec Q x, rotateVec Q y⟫ = ⟪x, y⟫ := by
  have horth : (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (Q : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Q.prop.1.1
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, ofLp_rotateVec]
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, horth,
    Matrix.vecMul_one]

/-- Rotations in `SO(3)` preserve Euclidean norms on `ℝ³`. -/
@[simp, grind =]
theorem norm_rotateVec (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : ℝ³) :
    ‖rotateVec Q x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_rotateVec]

/-- The action of `Q ∈ SO(3)` on `ℝ³` is injective. -/
theorem rotateVec_injective (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Function.Injective (rotateVec Q) := by
  intro x y h
  have h' := congrArg (rotateVec Q⁻¹) h
  simpa using h'

/-- The action of `Q ∈ SO(3)` on `ℝ³` is surjective. -/
theorem rotateVec_surjective (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Function.Surjective (rotateVec Q) :=
  fun y ↦ ⟨rotateVec Q⁻¹ y, rotateVec_mul_inv Q y⟩

@[simp]
theorem rotateVec_eq_zero_iff (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : ℝ³) :
    rotateVec Q x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact rotateVec_injective Q (h.trans (rotateVec_zero Q).symm)
  · intro h
    rw [h, rotateVec_zero]

/-! ### Rigid Body Configurations, Velocity Fields, and Jumps (Section 5.1) -/

/-- Rigid body spatial configuration `\label{eq:rigidconfig}`:
`y(X) = c + Q (X - X₀)`. -/
def rigidConfigPos (c : ℝ³) (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (X₀ X : ℝ³) : ℝ³ :=
  c + rotateVec Q (X - X₀)

/-- Definitional unfolding of `rigidConfigPos`. -/
theorem rigidConfigPos_def (c : ℝ³) (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (X₀ X : ℝ³) :
    rigidConfigPos c Q X₀ X = c + rotateVec Q (X - X₀) := rfl

@[simp, grind =]
theorem rigidConfigPos_self (c : ℝ³) (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (X₀ : ℝ³) :
    rigidConfigPos c Q X₀ X₀ = c := by
  simp [rigidConfigPos_def]

/-- Rigid body Eulerian velocity field `\label{eq:rigidvel}`:
`v(X) = V + ω × Q (X - X₀)`. -/
def rigidVelField (V ω : ℝ³) (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (X₀ X : ℝ³) : ℝ³ :=
  V + cross3 ω (rotateVec Q (X - X₀))

/-- Definitional unfolding of `rigidVelField`. -/
theorem rigidVelField_def (V ω : ℝ³) (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (X₀ X : ℝ³) :
    rigidVelField V ω Q X₀ X = V + cross3 ω (rotateVec Q (X - X₀)) := rfl

@[simp, grind =]
theorem rigidVelField_self (V ω : ℝ³) (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (X₀ : ℝ³) :
    rigidVelField V ω Q X₀ X₀ = V := by
  simp [rigidVelField_def]

/-- Impulse density `j(X) = ρ(X) • Δv(X)` required by a mass density `ρ` undergoing pointwise
velocity jump `Δv` (Section 5.1). -/
def impulseDensity (ρ : ℝ³ → ℝ) (Δv : ℝ³ → ℝ³) (X : ℝ³) : ℝ³ :=
  ρ X • Δv X

/-- Definitional unfolding of `impulseDensity`. -/
theorem impulseDensity_def (ρ : ℝ³ → ℝ) (Δv : ℝ³ → ℝ³) (X : ℝ³) :
    impulseDensity ρ Δv X = ρ X • Δv X := rfl

/-- General pointwise velocity jump between two rigid states:
`Δv(X) = (V₊ - V₋) + ω₊ × Q₊(X - X₀) - ω₋ × Q₋(X - X₀)`. -/
theorem rigidVelField_sub (V_left V_right ω_left ω_right : ℝ³)
    (Q_left Q_right : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (X₀ X : ℝ³) :
    rigidVelField V_right ω_right Q_right X₀ X - rigidVelField V_left ω_left Q_left X₀ X =
      (V_right - V_left) + cross3 ω_right (rotateVec Q_right (X - X₀)) -
        cross3 ω_left (rotateVec Q_left (X - X₀)) := by
  simp only [rigidVelField_def]
  abel

/-- Preserved-orientation collapse of the rigid velocity jump: when
`Q₊ = Q₋ = Q`, `Δv(X) = ΔV + Δω × Q(X - X₀)`. -/
theorem rigidVelField_sub_of_same_orientation (V_left V_right ω_left ω_right : ℝ³)
    (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (X₀ X : ℝ³) :
    rigidVelField V_right ω_right Q X₀ X - rigidVelField V_left ω_left Q X₀ X =
      (V_right - V_left) + cross3 (ω_right - ω_left) (rotateVec Q (X - X₀)) := by
  rw [rigidVelField_sub, cross3_sub_left]
  abel

/-! ### Opposite-Sign Internal Impulse Witness (Remark 3.8) -/

/-- Witness for Remark 3.8: a symmetric extended rigid body
undergoing pure angular-velocity jump (`ΔV = 0`, `Δω ≠ 0`, `Q₊ = Q₋ = 1`) with positive density `ρ`
has zero net linear impulse (`J_net = 0`, momentum-compatible center of mass), yet opposite-sign
nonzero pointwise impulses `j(X₁) = -j(X₂) ≠ 0` at opposite material points `X₁, X₂`. -/
theorem exists_momentumCompatible_nonzero_pointwise_velJump :
    ∃ (X₀ X₁ X₂ : ℝ³) (ρ : ℝ³ → ℝ) (V ω_left ω_right : ℝ³)
      (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      0 < ρ X₁ ∧ 0 < ρ X₂ ∧ ρ X₁ = ρ X₂ ∧
      rigidVelField V ω_right Q X₀ X₀ - rigidVelField V ω_left Q X₀ X₀ = 0 ∧
      let Δv := fun X ↦ rigidVelField V ω_right Q X₀ X - rigidVelField V ω_left Q X₀ X
      impulseDensity ρ Δv X₁ + impulseDensity ρ Δv X₂ = 0 ∧
      impulseDensity ρ Δv X₁ = -impulseDensity ρ Δv X₂ ∧
      impulseDensity ρ Δv X₁ ≠ 0 ∧ impulseDensity ρ Δv X₂ ≠ 0 := by
  let e₀ : ℝ³ := EuclideanSpace.single 0 1
  let e₁ : ℝ³ := EuclideanSpace.single 1 1
  let e₂ : ℝ³ := EuclideanSpace.single 2 1
  let ρ : ℝ³ → ℝ := fun _ ↦ 1
  refine ⟨0, e₀, -e₀, ρ, 0, 0, e₂, 1, by norm_num [ρ], by norm_num [ρ], rfl, by simp, ?_⟩
  dsimp only
  have h1 : impulseDensity ρ
      (fun X ↦ rigidVelField 0 e₂ 1 0 X - rigidVelField 0 0 1 0 X) e₀ = e₁ := by
    rw [impulseDensity_def, rigidVelField_sub_of_same_orientation]
    simp only [sub_zero, zero_add, rotateVec_one]
    ext i
    fin_cases i <;> simp [ρ, ofLp_cross3, cross_apply, e₀, e₁, e₂]
  have h2 : impulseDensity ρ
      (fun X ↦ rigidVelField 0 e₂ 1 0 X - rigidVelField 0 0 1 0 X) (-e₀) = -e₁ := by
    rw [impulseDensity_def, rigidVelField_sub_of_same_orientation]
    simp only [sub_zero, zero_add, rotateVec_one, cross3_neg_right, smul_neg]
    rw [neg_inj]
    ext i
    fin_cases i <;> simp [ρ, ofLp_cross3, cross_apply, e₀, e₁, e₂]
  have he1 : e₁ ≠ 0 := by
    intro h
    have hc := congrArg (fun v : ℝ³ ↦ v 1) h
    simp [e₁] at hc
  refine ⟨by rw [h1, h2, add_neg_cancel], by rw [h1, h2, neg_neg], ?_, ?_⟩
  · rw [h1]
    exact he1
  · rw [h2, neg_ne_zero]
    exact he1

/-- Two-particle trajectory witness for Remark 3.8: two equal-mass
points carry `IsTeleportationTrajectory` with uniform `posJump`, their midpoint (center-of-mass)
trajectory is `IsMomentumCompatible` (`Δv₁ + Δv₂ = 0`), yet each individual particle has nonzero
velocity jump (`Δv₁ ≠ 0`, `Δv₂ ≠ 0`) and opposite pointwise impulse. -/
theorem exists_twoPoint_rigid_zero_netImpulse_nonzero_pointwise :
    ∃ (γ₁ γ₂ : ℝ → ℝ³),
      IsTeleportationTrajectory Set.univ 0 γ₁ ∧
      IsTeleportationTrajectory Set.univ 0 γ₂ ∧
      IsTeleportationTrajectory Set.univ 0 (fun t ↦ ((1 / 2 : ℝ) • (γ₁ t + γ₂ t))) ∧
      posJump γ₁ 0 = posJump γ₂ 0 ∧ posJump γ₁ 0 ≠ 0 ∧
      IsMomentumCompatible (fun t ↦ ((1 / 2 : ℝ) • (γ₁ t + γ₂ t))) 0 ∧
      velJump γ₁ 0 + velJump γ₂ 0 = 0 ∧
      velJump γ₁ 0 ≠ 0 ∧ velJump γ₂ 0 ≠ 0 := by
  let e₀ : ℝ³ := EuclideanSpace.single 0 1
  let e₁ : ℝ³ := EuclideanSpace.single 1 1
  let e₂ : ℝ³ := EuclideanSpace.single 2 1
  let γ₁_l : ℝ → ℝ³ := fun _ ↦ e₀
  let γ₁_r : ℝ → ℝ³ := fun t ↦ e₀ + e₂ + t • e₁
  let γ₂_l : ℝ → ℝ³ := fun _ ↦ -e₀
  let γ₂_r : ℝ → ℝ³ := fun t ↦ -e₀ + e₂ - t • e₁
  let γ₁ : ℝ → ℝ³ := fun t ↦ if t < 0 then γ₁_l t else γ₁_r t
  let γ₂ : ℝ → ℝ³ := fun t ↦ if t < 0 then γ₂_l t else γ₂_r t
  let γcm : ℝ → ℝ³ := fun t ↦ (1 / 2 : ℝ) • (γ₁ t + γ₂ t)
  have hcd1l : ContDiffOn ℝ 2 γ₁_l Set.univ := contDiff_const.contDiffOn
  have hcd1r : ContDiffOn ℝ 2 γ₁_r Set.univ :=
    ((contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffOn
  have hcd2l : ContDiffOn ℝ 2 γ₂_l Set.univ := contDiff_const.contDiffOn
  have hcd2r : ContDiffOn ℝ 2 γ₂_r Set.univ :=
    ((contDiff_const.sub (contDiff_id.smul contDiff_const))).contDiffOn
  obtain ⟨hT1, hP1l, hP1r, hv1l, hv1r⟩ :=
    isTeleportationTrajectory_of_branches isOpen_univ Set.ordConnected_univ (Set.mem_univ 0)
      hcd1l hcd1r
  obtain ⟨hT2, hP2l, hP2r, hv2l, hv2r⟩ :=
    isTeleportationTrajectory_of_branches isOpen_univ Set.ordConnected_univ (Set.mem_univ 0)
      hcd2l hcd2r
  have hcm_eq : γcm = fun t ↦ if t < 0 then (0 : ℝ³) else e₂ := by
    ext t i
    dsimp only [γcm, γ₁, γ₂, γ₁_l, γ₁_r, γ₂_l, γ₂_r]
    split_ifs with ht <;> simp [PiLp.add_apply, PiLp.smul_apply]; ring
  have hcdcm_l : ContDiffOn ℝ 2 (fun _ : ℝ ↦ (0 : ℝ³)) Set.univ := contDiff_const.contDiffOn
  have hcdcm_r : ContDiffOn ℝ 2 (fun _ : ℝ ↦ e₂) Set.univ := contDiff_const.contDiffOn
  obtain ⟨hTcm, _, _, hvcm_l, hvcm_r⟩ :=
    isTeleportationTrajectory_of_branches isOpen_univ Set.ordConnected_univ (Set.mem_univ 0)
      hcdcm_l hcdcm_r
  rw [← hcm_eq] at hTcm hvcm_l hvcm_r
  have hd1l : deriv γ₁_l 0 = 0 := by simp [γ₁_l]
  have hd1r : deriv γ₁_r 0 = e₁ := by
    have hd : HasDerivAt γ₁_r e₁ 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add (e₀ + e₂)
      simpa [γ₁_r] using h
    exact hd.deriv
  have hd2l : deriv γ₂_l 0 = 0 := by simp [γ₂_l]
  have hd2r : deriv γ₂_r 0 = -e₁ := by
    have hd : HasDerivAt (fun t : ℝ ↦ -e₀ + e₂ + t • (-e₁)) (-e₁) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const (-e₁)).const_add (-e₀ + e₂)
      simpa using h
    have hfun : (fun t : ℝ ↦ -e₀ + e₂ + t • (-e₁)) = γ₂_r := by
      ext t i
      simp [γ₂_r, sub_eq_add_neg]
    rw [hfun] at hd
    exact hd.deriv
  have hv1 : velJump γ₁ 0 = e₁ := by
    rw [velJump_def, hv1r, hv1l, hd1r, hd1l, sub_zero]
  have hv2 : velJump γ₂ 0 = -e₁ := by
    rw [velJump_def, hv2r, hv2l, hd2r, hd2l, sub_zero]
  have he1 : e₁ ≠ 0 := by
    intro h
    have hc := congrArg (fun v : ℝ³ ↦ v 1) h
    simp [e₁] at hc
  have he2 : e₂ ≠ 0 := by
    intro h
    have hc := congrArg (fun v : ℝ³ ↦ v 2) h
    simp [e₂] at hc
  refine ⟨γ₁, γ₂, hT1, hT2, hTcm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [posJump_def, posJump_def, hP1l, hP1r, hP2l, hP2r]
    simp [γ₁_l, γ₁_r, γ₂_l, γ₂_r]
  · rw [posJump_def, hP1l, hP1r]
    simpa [γ₁_l, γ₁_r] using he2
  · rw [isMomentumCompatible_def, velJump_def, hvcm_l, hvcm_r]
    simp
  · rw [hv1, hv2, add_neg_cancel]
  · rw [hv1]
    exact he1
  · rw [hv2, neg_ne_zero]
    exact he1

/-! ### Kinematic Compatibility of a Rigid Event (Proposition 5.1) -/

private lemma exists_smul_of_cross3_eq_zero {u v : ℝ³} (hu : u ≠ 0) (huv : cross3 u v = 0) :
    ∃ r : ℝ, v = r • u := by
  have hsq : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 = 0 := by
    rw [← norm_cross3_sq, huv, norm_zero, sq, zero_mul]
  have hnorm_eq : ⟪u, v⟫ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := (sub_eq_zero.mp hsq).symm
  refine ⟨⟪u, v⟫ / ‖u‖ ^ 2, ?_⟩
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hdiff_sq : ‖v - (⟪u, v⟫ / ‖u‖ ^ 2) • u‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq u, real_inner_self_eq_norm_sq v, real_inner_comm v u]
    field_simp [hu2]
    have hvu : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm u v
    rw [hvu, hnorm_eq]
    ring
  have hdiff0 : v - (⟪u, v⟫ / ‖u‖ ^ 2) • u = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
  exact sub_eq_zero.mp hdiff0

private lemma collinear_of_forall_cross3_rotateVec_eq_zero {ℬ : Set ℝ³} {X₀ : ℝ³}
    {Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {Δω : ℝ³} (hΔω : Δω ≠ 0)
    (hcross : ∀ X ∈ ℬ, cross3 Δω (rotateVec Q (X - X₀)) = 0) :
    Collinear ℝ (insert X₀ ℬ) := by
  rw [collinear_iff_of_mem (Set.mem_insert X₀ ℬ)]
  refine ⟨rotateVec Q⁻¹ Δω, fun X hX ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hX with rfl | hXℬ
  · exact ⟨0, by simp⟩
  · obtain ⟨r, hr⟩ := exists_smul_of_cross3_eq_zero hΔω (hcross X hXℬ)
    refine ⟨r, ?_⟩
    have hr' := congrArg (rotateVec Q⁻¹) hr
    rw [rotateVec_inv_mul, rotateVec_smul] at hr'
    rw [vadd_eq_add, ← hr', sub_add_cancel]

/-- Proposition 5.1, general noncollinear body version: when `Q₊ = Q₋ = Q`
and `ℬ` is not contained in any line (`¬ Collinear ℝ ℬ`), the pointwise rigid velocity jump
vanishes at every `X ∈ ℬ` if and only if `ΔV = 0` and `Δω = 0`. -/
theorem rigidVelJump_eq_zero_iff {ℬ : Set ℝ³} {X₀ : ℝ³}
    {V_left V_right ω_left ω_right : ℝ³} {Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hnoncol : ¬ Collinear ℝ ℬ) :
    (∀ X ∈ ℬ, rigidVelField V_right ω_right Q X₀ X - rigidVelField V_left ω_left Q X₀ X = 0) ↔
      V_right - V_left = 0 ∧ ω_right - ω_left = 0 := by
  constructor
  · intro hzero
    have hne : ℬ.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty] at hnoncol
      exact hnoncol (collinear_empty ℝ ℝ³)
    obtain ⟨X₁, hX₁⟩ := hne
    have hω : ω_right - ω_left = 0 := by
      by_contra hω_ne
      have hcross : ∀ X ∈ ℬ, cross3 (ω_right - ω_left) (rotateVec Q (X - X₁)) = 0 := by
        intro X hX
        have hX_eq := hzero X hX
        have hX₁_eq := hzero X₁ hX₁
        rw [rigidVelField_sub_of_same_orientation] at hX_eq hX₁_eq
        have hsub : cross3 (ω_right - ω_left) (rotateVec Q (X - X₀)) -
            cross3 (ω_right - ω_left) (rotateVec Q (X₁ - X₀)) = 0 := by
          calc cross3 (ω_right - ω_left) (rotateVec Q (X - X₀)) -
              cross3 (ω_right - ω_left) (rotateVec Q (X₁ - X₀))
            _ = ((V_right - V_left) + cross3 (ω_right - ω_left) (rotateVec Q (X - X₀))) -
                ((V_right - V_left) + cross3 (ω_right - ω_left) (rotateVec Q (X₁ - X₀))) := by
                  abel
            _ = 0 - 0 := by rw [hX_eq, hX₁_eq]
            _ = 0 := sub_zero 0
        rwa [← cross3_sub_right, ← rotateVec_sub, show (X - X₀) - (X₁ - X₀) = X - X₁ by abel]
          at hsub
      have hcol : Collinear ℝ (insert X₁ ℬ) :=
        collinear_of_forall_cross3_rotateVec_eq_zero hω_ne hcross
      exact hnoncol (hcol.subset (Set.subset_insert X₁ ℬ))
    refine ⟨?_, hω⟩
    have hX₁_eq := hzero X₁ hX₁
    rw [rigidVelField_sub_of_same_orientation, hω, cross3_zero_left, add_zero] at hX₁_eq
    exact hX₁_eq
  · rintro ⟨hV, hω⟩ X _
    rw [rigidVelField_sub_of_same_orientation, hV, hω, cross3_zero_left, add_zero]

/-- Proposition 5.1, reference-point version: assuming `X₀ ∈ affineSpan ℝ ℬ`
(in particular when `X₀ ∈ ℬ`) and `¬ Collinear ℝ (insert X₀ ℬ)`, the pointwise rigid velocity
jump vanishes everywhere on `ℬ` if and only if `ΔV = 0` and `Δω = 0`. -/
theorem rigidVelJump_eq_zero_iff_of_insert {ℬ : Set ℝ³} {X₀ : ℝ³}
    {V_left V_right ω_left ω_right : ℝ³} {Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hX₀ : X₀ ∈ affineSpan ℝ ℬ) (hnoncol : ¬ Collinear ℝ (insert X₀ ℬ)) :
    (∀ X ∈ ℬ, rigidVelField V_right ω_right Q X₀ X - rigidVelField V_left ω_left Q X₀ X = 0) ↔
      V_right - V_left = 0 ∧ ω_right - ω_left = 0 := by
  have hnoncol' : ¬ Collinear ℝ ℬ := by
    rwa [← collinear_insert_iff_of_mem_affineSpan hX₀]
  exact rigidVelJump_eq_zero_iff hnoncol'

/-- Proposition 5.1, center-of-mass integral version (covering hollow shells
or rings where `X₀ ∉ ℬ`): if `ρ` has positive total mass `0 < ∫ X in ℬ, ρ X ∂μ` and center of mass
`X₀` (`∫ X in ℬ, ρ X • (X - X₀) ∂μ = 0`), and `¬ Collinear ℝ (insert X₀ ℬ)`, then pointwise zero
velocity jump on `ℬ` holds if and only if `ΔV = 0` and `Δω = 0`. -/
theorem rigidVelJump_eq_zero_iff_of_centerOfMass {ℬ : Set ℝ³} {X₀ : ℝ³}
    {μ : Measure ℝ³} {ρ : ℝ³ → ℝ}
    {V_left V_right ω_left ω_right : ℝ³} {Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hℬ : NullMeasurableSet ℬ μ)
    (hρ_pos : 0 < ∫ X in ℬ, ρ X ∂μ)
    (hcm_int : IntegrableOn (fun X ↦ ρ X • (X - X₀)) ℬ μ)
    (hcm : ∫ X in ℬ, ρ X • (X - X₀) ∂μ = 0)
    (hnoncol : ¬ Collinear ℝ (insert X₀ ℬ)) :
    (∀ X ∈ ℬ, rigidVelField V_right ω_right Q X₀ X - rigidVelField V_left ω_left Q X₀ X = 0) ↔
      V_right - V_left = 0 ∧ ω_right - ω_left = 0 := by
  constructor
  · intro hzero
    let L : ℝ³ →L[ℝ] ℝ³ := LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ cross3 (ω_right - ω_left) (rotateVec Q u)
        map_add' := fun u v ↦ by rw [rotateVec_add, cross3_add_right]
        map_smul' := fun r u ↦ by rw [rotateVec_smul, cross3_smul_right]; rfl }
    have h_int_cross :
        ∫ X in ℬ, ρ X • cross3 (ω_right - ω_left) (rotateVec Q (X - X₀)) ∂μ = 0 := by
      have hfun : (fun X ↦ ρ X • cross3 (ω_right - ω_left) (rotateVec Q (X - X₀))) =
          fun X ↦ L (ρ X • (X - X₀)) := by
        ext X i
        simp [L]
      rw [hfun, L.integral_comp_comm hcm_int, hcm, map_zero]
    have h_int_V_eq : ∫ X in ℬ, ρ X • (V_right - V_left) ∂μ = 0 := by
      have h_eq : Set.EqOn (fun X ↦ ρ X • (V_right - V_left))
          (fun X ↦ -(ρ X • cross3 (ω_right - ω_left) (rotateVec Q (X - X₀)))) ℬ := by
        intro X hX
        have hX0 := hzero X hX
        rw [rigidVelField_sub_of_same_orientation] at hX0
        rw [eq_neg_iff_add_eq_zero, ← smul_add, hX0, smul_zero]
      rw [setIntegral_congr_fun₀ hℬ h_eq, integral_neg, h_int_cross, neg_zero]
    rw [integral_smul_const] at h_int_V_eq
    have hV : V_right - V_left = 0 :=
      (smul_eq_zero.mp h_int_V_eq).resolve_left hρ_pos.ne'
    have hcross : ∀ X ∈ ℬ, cross3 (ω_right - ω_left) (rotateVec Q (X - X₀)) = 0 := by
      intro X hX
      have hX0 := hzero X hX
      rw [rigidVelField_sub_of_same_orientation, hV, zero_add] at hX0
      exact hX0
    have hω : ω_right - ω_left = 0 := by
      by_contra hω_ne
      exact hnoncol (collinear_of_forall_cross3_rotateVec_eq_zero hω_ne hcross)
    exact ⟨hV, hω⟩
  · rintro ⟨hV, hω⟩ X _
    rw [rigidVelField_sub_of_same_orientation, hV, hω, cross3_zero_left, add_zero]

/-- Sharpness witness for Proposition 5.1: if `ℬ` IS contained in a line
through `X₀` (`Collinear ℝ (insert X₀ ℬ)`), then a nonzero angular velocity jump `Δω ≠ 0` along
that line produces zero pointwise velocity jump `Δv(X) = 0` for all `X ∈ ℬ`. -/
theorem exists_collinear_rigidVelJump_eq_zero_ne_zero :
    ∃ (ℬ : Set ℝ³) (X₀ V ω_left ω_right : ℝ³)
      (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      Collinear ℝ (insert X₀ ℬ) ∧ ω_right - ω_left ≠ 0 ∧
      ∀ X ∈ ℬ, rigidVelField V ω_right Q X₀ X - rigidVelField V ω_left Q X₀ X = 0 := by
  let e₀ : ℝ³ := EuclideanSpace.single 0 1
  let ℬ : Set ℝ³ := {X | ∃ r : ℝ, X = r • e₀}
  refine ⟨ℬ, 0, 0, 0, e₀, 1, ?_, ?_, ?_⟩
  · rw [collinear_iff_of_mem (Set.mem_insert 0 ℬ)]
    refine ⟨e₀, fun X hX ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hX with rfl | ⟨r, rfl⟩
    · exact ⟨0, by simp⟩
    · exact ⟨r, by simp⟩
  · rw [sub_zero]
    intro h
    have hc := congrArg (fun v : ℝ³ ↦ v 0) h
    simp [e₀] at hc
  · rintro X ⟨r, rfl⟩
    rw [rigidVelField_sub_of_same_orientation]
    simp [cross3_smul_right]

/-! ### Cauchy Momentum Balance, Body Forces, and Internal Stress (Section 5.2) -/

/-- Spatial divergence `(div σ)(X)` of a Cauchy stress tensor field
`σ : ℝ³ → Matrix (Fin 3) (Fin 3) ℝ`, defined by `(div σ)(X)ᵢ = ∑ j, ∂(σᵢⱼ)/∂Xⱼ (X)`. -/
def stressDivergence (σ : ℝ³ → Matrix (Fin 3) (Fin 3) ℝ) (X : ℝ³) : ℝ³ :=
  toLp 2 fun i ↦
    ∑ j : Fin 3, fderiv ℝ (fun y ↦ σ y i j) X (EuclideanSpace.basisFun (Fin 3) ℝ j)

/-- Definitional unfolding of `stressDivergence`. -/
theorem stressDivergence_def (σ : ℝ³ → Matrix (Fin 3) (Fin 3) ℝ) (X : ℝ³) :
    stressDivergence σ X =
      toLp 2 fun i ↦
        ∑ j : Fin 3, fderiv ℝ (fun y ↦ σ y i j) X (EuclideanSpace.basisFun (Fin 3) ℝ j) := rfl

@[simp]
theorem stressDivergence_const (σ₀ : Matrix (Fin 3) (Fin 3) ℝ) (X : ℝ³) :
    stressDivergence (fun _ ↦ σ₀) X = 0 := by
  ext i
  simp [stressDivergence_def]

/-- Local balance of linear momentum `\label{eq:cauchy}`:
`ρ(X) • a(X) = (div σ)(X) + ρ(X) • b(X)` on `ℬ`. -/
def IsCauchyBalanced (ℬ : Set ℝ³) (ρ : ℝ³ → ℝ) (a b : ℝ³ → ℝ³)
    (σ : ℝ³ → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ X ∈ ℬ, ρ X • a X = stressDivergence σ X + ρ X • b X

/-- Definitional unfolding of `IsCauchyBalanced`. -/
theorem isCauchyBalanced_def (ℬ : Set ℝ³) (ρ : ℝ³ → ℝ) (a b : ℝ³ → ℝ³)
    (σ : ℝ³ → Matrix (Fin 3) (Fin 3) ℝ) :
    IsCauchyBalanced ℬ ρ a b σ =
      (∀ X ∈ ℬ, ρ X • a X = stressDivergence σ X + ρ X • b X) := rfl

/-- Uniform translational acceleration and uniform body force `b = a` satisfy Cauchy's momentum
balance `\label{eq:cauchy}` identically with spatially uniform stress `σ(X) = σ₀` (hence zero
stress divergence). -/
theorem isCauchyBalanced_const_stress (ℬ : Set ℝ³) (ρ : ℝ³ → ℝ) (a₀ : ℝ³)
    (σ₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    IsCauchyBalanced ℬ ρ (fun _ ↦ a₀) (fun _ ↦ a₀) (fun _ ↦ σ₀) := by
  intro X _
  rw [stressDivergence_const, zero_add]

/-- Negative non-tautology witness for `IsCauchyBalanced`: nonzero uniform acceleration with zero
body force and constant stress fails Cauchy balance when `ρ > 0`. -/
theorem exists_not_isCauchyBalanced :
    ∃ (ℬ : Set ℝ³) (ρ : ℝ³ → ℝ) (a b : ℝ³ → ℝ³) (σ : ℝ³ → Matrix (Fin 3) (Fin 3) ℝ),
      ¬ IsCauchyBalanced ℬ ρ a b σ := by
  let e₀ : ℝ³ := EuclideanSpace.single 0 1
  refine ⟨{0}, fun _ ↦ 1, fun _ ↦ e₀, fun _ ↦ 0, fun _ ↦ 0, ?_⟩
  intro h
  have h0 := h 0 (Set.mem_singleton 0)
  rw [stressDivergence_const, zero_add, smul_zero, one_smul] at h0
  have hc := congrArg (fun v : ℝ³ ↦ v 0) h0
  simp [e₀] at hc

/-- Non-uniformity of a nonzero angular velocity jump: whenever
`Δω ≠ 0`, the angular velocity jump field `X ↦ Δω × Q(X - X₀)` is never spatially uniform on
all of `ℝ³` (and indeed differs across opposite displacements orthogonal to `Δω`), so no uniform
vector `V₀` can match it everywhere. -/
theorem not_uniform_cross3_rotateVec {Δω V₀ X₀ : ℝ³}
    {Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hΔω : Δω ≠ 0) :
    ¬ ∀ X : ℝ³, cross3 Δω (rotateVec Q (X - X₀)) = V₀ := by
  intro hunif
  have hunif0 : V₀ = 0 := by
    have h0 := hunif X₀
    simpa using h0.symm
  subst hunif0
  have hcol : Collinear ℝ (insert X₀ Set.univ) :=
    collinear_of_forall_cross3_rotateVec_eq_zero hΔω fun X _ ↦ hunif X
  have huniv_eq : insert X₀ (Set.univ : Set ℝ³) = Set.univ := by ext x; simp
  rw [huniv_eq] at hcol
  have h01 : (0 : ℝ³) ≠ EuclideanSpace.single 1 1 := by
    intro h
    have hc := congrArg (fun v : ℝ³ ↦ v 1) h
    simp at hc
  have hmem0 : (0 : ℝ³) ∈ Set.univ := Set.mem_univ _
  have hmem1 : (EuclideanSpace.single 1 1 : ℝ³) ∈ Set.univ := Set.mem_univ _
  have hmem2 : (EuclideanSpace.single 2 1 : ℝ³) ∈ Set.univ := Set.mem_univ _
  rw [collinear_iff_of_mem hmem0] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hv _ hmem1
  obtain ⟨r₂, hr₂⟩ := hv _ hmem2
  simp only [vadd_eq_add, add_zero] at hr₁ hr₂
  have hr1_ne : r₁ ≠ 0 := by
    rintro rfl
    apply h01
    simp at hr₁
  have hr₂_eq := congrArg (fun w : ℝ³ ↦ w 2) hr₁
  have hv2 : v 2 = 0 := by
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply] at hr₂_eq
    exact (mul_eq_zero.mp hr₂_eq.symm).resolve_left hr1_ne
  have hr₂_2 := congrArg (fun w : ℝ³ ↦ w 2) hr₂
  simp [hv2] at hr₂_2

end

end Papers.arxiv_2608_03827
