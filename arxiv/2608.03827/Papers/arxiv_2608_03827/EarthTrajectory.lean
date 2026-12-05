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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2608_03827.PointKinematics

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module

/-!
# Earth Point Trajectory, Velocity-Jump Cancellation, and Astronomical Bounds

This module formalizes Section 4 of Roblêdo Mak's Miranda Sette's paper
*Mechanical Implications of the Teleportation of Rigid Extended Bodies from the Perspective of
Classical Mechanics and Mathematics* (`arXiv:2608.03827`).

## Main declarations

- `Papers.arxiv_2608_03827.orbitalPos`, `Papers.arxiv_2608_03827.rotationalPos`,
  `Papers.arxiv_2608_03827.earthPointTraj`, `Papers.arxiv_2608_03827.orbitalVel`,
  `Papers.arxiv_2608_03827.rotationalVel`, `Papers.arxiv_2608_03827.hasDerivAt_earthPointTraj`,
  `Papers.arxiv_2608_03827.contDiff_earthPointTraj`,
  `Papers.arxiv_2608_03827.norm_deriv_earthPointTraj_le`: kinematic decomposition of a point fixed
  to the Earth's equator, smoothness, derivative formula, and speed bounds.
- `Papers.arxiv_2608_03827.posJump_earthPointTraj_eq_zero`,
  `Papers.arxiv_2608_03827.velJump_earthPointTraj_eq_zero`,
  `Papers.arxiv_2608_03827.twoBranchEarthTraj`,
  `Papers.arxiv_2608_03827.isTeleportationTrajectory_twoBranchEarthTraj`,
  `Papers.arxiv_2608_03827.velJump_twoBranchEarthTraj`: vanishing jump on a single smooth branch
  and velocity-jump decomposition across two distinct orbital/rotational branches.
- `Papers.arxiv_2608_03827.rotationalVel_eq_cross3`,
  `Papers.arxiv_2608_03827.sameEarth_velJump_eq_cross3`,
  `Papers.arxiv_2608_03827.velJump_sameEarth_twoBranchEarthTraj`,
  `Papers.arxiv_2608_03827.norm_sameEarth_velJump_of_sub_le`,
  `Papers.arxiv_2608_03827.norm_sameEarth_velJump_le`,
  `Papers.arxiv_2608_03827.norm_cross3_smul_e3_sub_le`,
  `Papers.arxiv_2608_03827.exists_sameEarth_antipodal_attainment`,
  `Papers.arxiv_2608_03827.sameEarth_antipodal_traj_attainment`: cross-product formulation of
  surface velocity, exact orbital cancellation for same-Earth same-instant teleportation,
  rotational bound `2 ω R_e`, and antipodal attainment witnesses.
- `Papers.arxiv_2608_03827.norm_sub_le_two_mul_add`,
  `Papers.arxiv_2608_03827.norm_sub_eq_two_mul_add_iff`,
  `Papers.arxiv_2608_03827.norm_velJump_twoBranchEarthTraj_le`,
  `Papers.arxiv_2608_03827.exists_interFrame_antiparallel_attainment`,
  `Papers.arxiv_2608_03827.interFrame_antiparallel_traj_attainment`: inter-epoch / inter-frame
  bound `2 (v_o + v_r)`, exact antiparallel equality characterization, and trajectory attainment.
- `Papers.arxiv_2608_03827.earthEquatorialRadius`, `Papers.arxiv_2608_03827.earthSiderealOmega`,
  `Papers.arxiv_2608_03827.earthEquatorialSpeedTab`, `Papers.arxiv_2608_03827.earthOrbitRadius`,
  `Papers.arxiv_2608_03827.earthOrbitalOmega`, `Papers.arxiv_2608_03827.earthOrbitalSpeedTab`,
  `Papers.arxiv_2608_03827.earthOrbitEccentricity`,
  `Papers.arxiv_2608_03827.norm_sameEarth_velJump_table1_le`,
  `Papers.arxiv_2608_03827.norm_interFrame_velJump_table1_le`,
  `Papers.arxiv_2608_03827.norm_impulse_div_mass_eq_norm_velJump`: astronomical Table 1 constants,
  consistency estimates, specialized numerical bounds, and impulse-per-unit-mass identity.

## Source correspondence

Anchored to `Teleportation_RBEF.tex` (Section 4):
- `\label{eq:decomp}`, `\label{eq:vel}` (Subsection 4.1):
  `orbitalPos`, `rotationalPos`, `earthPointTraj`, `orbitalVel`, `rotationalVel`,
  `hasDerivAt_orbitalPos`, `deriv_orbitalPos_eq`, `hasDerivAt_rotationalPos`,
  `deriv_rotationalPos_eq`, `hasDerivAt_earthPointTraj`, `deriv_earthPointTraj_eq`,
  `contDiff_orbitalPos`, `contDiff_rotationalPos`, `contDiff_earthPointTraj`, `norm_orbitalVel`,
  `norm_rotationalVel`, `norm_deriv_earthPointTraj_le`.
- `\label{eq:branches}`, `\label{eq:dv}` (Subsection 4.2):
  `isTeleportationTrajectory_earthPointTraj`, `posJump_earthPointTraj_eq_zero`,
  `velJump_earthPointTraj_eq_zero`, `not_teleportsAt_earthPointTraj`, `twoBranchEarthTraj`,
  `isTeleportationTrajectory_twoBranchEarthTraj`, `posJump_twoBranchEarthTraj`,
  `velJump_twoBranchEarthTraj`.
- `\label{eq:surfacevel}`, `\label{eq:samebound}` (Subsection 4.3):
  `rotationalVel_eq_cross3`, `deriv_earthPointTraj_eq_surfaceVel`,
  `sameEarth_velJump_eq_cross3`, `velJump_sameEarth_twoBranchEarthTraj`,
  `norm_sameEarth_velJump_of_sub_le`, `norm_sameEarth_velJump_le`, `norm_cross3_smul_e3_sub_le`,
  `norm_velJump_sameEarth_twoBranchEarthTraj_le`, `exists_sameEarth_antipodal_attainment`,
  `sameEarth_antipodal_traj_attainment`.
- `\label{eq:interbound}` (Subsection 4.4):
  `norm_sub_le_two_mul_add`, `norm_sub_eq_two_mul_add_iff`,
  `norm_velJump_twoBranchEarthTraj_le`, `exists_interFrame_antiparallel_attainment`,
  `interFrame_antiparallel_traj_attainment`.
- `\label{tab:constants}` (Subsection 4.5):
  `earthEquatorialRadius`, `earthSiderealOmega`, `earthEquatorialSpeedTab`, `earthOrbitRadius`,
  `earthOrbitalOmega`, `earthOrbitalSpeedTab`, `earthOrbitEccentricity`,
  `earthEquatorialSpeed_consistency`, `earthOrbitalSpeed_consistency`,
  `two_mul_earthEquatorialSpeedTab_eq`, `two_mul_earthSiderealOmega_mul_radius_bounds`,
  `two_mul_earthTotalSpeedTab_eq`, `two_mul_earthTotalSpeed_bounds`,
  `norm_sameEarth_velJump_table1_le`, `norm_velJump_sameEarth_earthTraj_table1_le`,
  `norm_interFrame_velJump_table1_le`, `norm_velJump_interFrame_earthTraj_table1_le`,
  `norm_impulse_div_mass_eq_norm_velJump`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2608_03827

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e₁" => EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
local notation "e₂" => EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
local notation "e₃" => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-! ### Coordinate, Norm, and Calculus Helpers -/

private lemma norm_smul_e1_add_smul_e2 (a b : ℝ) :
    ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, PiLp.single_apply]

private lemma norm_cos_smul_e1_add_sin_smul_e2 (θ : ℝ) :
    ‖Real.cos θ • e₁ + Real.sin θ • e₂‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [norm_smul_e1_add_smul_e2, one_pow]
  exact Real.cos_sq_add_sin_sq θ

private lemma norm_neg_sin_smul_e1_add_cos_smul_e2 (θ : ℝ) :
    ‖-Real.sin θ • e₁ + Real.cos θ • e₂‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [neg_smul, ← neg_smul, norm_smul_e1_add_smul_e2, neg_sq, one_pow]
  exact Real.sin_sq_add_cos_sq θ

private lemma norm_e1_eq_one : ‖e₁‖ = 1 := by simp

private lemma norm_e2_eq_one : ‖e₂‖ = 1 := by simp

private lemma norm_e3_eq_one : ‖e₃‖ = 1 := by simp

private lemma hasDerivAt_cos_smul_e1_add_sin_smul_e2 (a b t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (a * s + b) • e₁ + Real.sin (a * s + b) • e₂)
      (a • (-Real.sin (a * t + b) • e₁ + Real.cos (a * t + b) • e₂)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have hcos : HasDerivAt (fun s ↦ Real.cos (a * s + b)) (-Real.sin (a * t + b) * a) t :=
    hlin.cos
  have hsin : HasDerivAt (fun s ↦ Real.sin (a * s + b)) (Real.cos (a * t + b) * a) t :=
    hlin.sin
  refine (hcos.smul_const e₁).add (hsin.smul_const e₂) |>.congr_deriv ?_
  module

private lemma contDiff_cos_smul_e1_add_sin_smul_e2 (n : WithTop ℕ∞) (a b : ℝ) :
    ContDiff ℝ n (fun s ↦ Real.cos (a * s + b) • e₁ + Real.sin (a * s + b) • e₂) := by
  have hlin : ContDiff ℝ n (fun s : ℝ ↦ a * s + b) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  exact ((Real.contDiff_cos.comp hlin).smul contDiff_const).add
    ((Real.contDiff_sin.comp hlin).smul contDiff_const)

private lemma cross3_e3_e1 : InnerProductGeometry.cross3 e₃ e₁ = e₂ := by
  ext i
  fin_cases i
  · simp [InnerProductGeometry.cross3_apply_zero]
  · simp [InnerProductGeometry.cross3_apply_one]
  · simp [InnerProductGeometry.cross3_apply_two]

private lemma cross3_e3_e2 : InnerProductGeometry.cross3 e₃ e₂ = -e₁ := by
  ext i
  fin_cases i
  · simp [InnerProductGeometry.cross3_apply_zero]
  · simp [InnerProductGeometry.cross3_apply_one]
  · simp [InnerProductGeometry.cross3_apply_two]

private lemma norm_cross3_le (u v : ℝ³) :
    ‖InnerProductGeometry.cross3 u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [InnerProductGeometry.norm_cross3_sq, mul_pow]
  exact sub_le_self _ (sq_nonneg _)

/-! ### Subsection 4.1: Kinematic Decomposition -/

/-- Circular orbital position `R(t) = R_o (cos(Ω t) e₁ + sin(Ω t) e₂)` in the Solar-System
barycentric frame. -/
def orbitalPos (R_o Ω t : ℝ) : ℝ³ :=
  R_o • (Real.cos (Ω * t) • e₁ + Real.sin (Ω * t) • e₂)

/-- Definitional unfolding of `orbitalPos`. -/
theorem orbitalPos_def (R_o Ω t : ℝ) :
    orbitalPos R_o Ω t = R_o • (Real.cos (Ω * t) • e₁ + Real.sin (Ω * t) • e₂) := rfl

/-- Equatorial rotational position `r(t) = R_e (cos(ω t + φ₀) e₁ + sin(ω t + φ₀) e₂)` relative
to the Earth's center. -/
def rotationalPos (R_e ω φ₀ t : ℝ) : ℝ³ :=
  R_e • (Real.cos (ω * t + φ₀) • e₁ + Real.sin (ω * t + φ₀) • e₂)

/-- Definitional unfolding of `rotationalPos`. -/
theorem rotationalPos_def (R_e ω φ₀ t : ℝ) :
    rotationalPos R_e ω φ₀ t =
      R_e • (Real.cos (ω * t + φ₀) • e₁ + Real.sin (ω * t + φ₀) • e₂) := rfl

/-- Composite trajectory `γ_P(t) = R(t) + r(t)` of a point fixed to the Earth's equator. -/
def earthPointTraj (R_o Ω R_e ω φ₀ t : ℝ) : ℝ³ :=
  orbitalPos R_o Ω t + rotationalPos R_e ω φ₀ t

/-- Definitional unfolding of `earthPointTraj`. -/
theorem earthPointTraj_def (R_o Ω R_e ω φ₀ t : ℝ) :
    earthPointTraj R_o Ω R_e ω φ₀ t = orbitalPos R_o Ω t + rotationalPos R_e ω φ₀ t := rfl

/-- Orbital velocity `V_o(t) = R_o Ω (-sin(Ω t) e₁ + cos(Ω t) e₂)`. -/
def orbitalVel (R_o Ω t : ℝ) : ℝ³ :=
  (R_o * Ω) • (-Real.sin (Ω * t) • e₁ + Real.cos (Ω * t) • e₂)

/-- Definitional unfolding of `orbitalVel`. -/
theorem orbitalVel_def (R_o Ω t : ℝ) :
    orbitalVel R_o Ω t = (R_o * Ω) • (-Real.sin (Ω * t) • e₁ + Real.cos (Ω * t) • e₂) := rfl

/-- Rotational velocity `V_r(t) = R_e ω (-sin(ω t + φ₀) e₁ + cos(ω t + φ₀) e₂)`. -/
def rotationalVel (R_e ω φ₀ t : ℝ) : ℝ³ :=
  (R_e * ω) • (-Real.sin (ω * t + φ₀) • e₁ + Real.cos (ω * t + φ₀) • e₂)

/-- Definitional unfolding of `rotationalVel`. -/
theorem rotationalVel_def (R_e ω φ₀ t : ℝ) :
    rotationalVel R_e ω φ₀ t =
      (R_e * ω) • (-Real.sin (ω * t + φ₀) • e₁ + Real.cos (ω * t + φ₀) • e₂) := rfl

/-- Orbital position norm `‖R(t)‖ = |R_o|`. -/
@[simp, grind =]
theorem norm_orbitalPos (R_o Ω t : ℝ) : ‖orbitalPos R_o Ω t‖ = |R_o| := by
  rw [orbitalPos_def, norm_smul, Real.norm_eq_abs, norm_cos_smul_e1_add_sin_smul_e2, mul_one]

/-- Rotational position norm `‖r(t)‖ = |R_e|`. -/
@[simp, grind =]
theorem norm_rotationalPos (R_e ω φ₀ t : ℝ) : ‖rotationalPos R_e ω φ₀ t‖ = |R_e| := by
  rw [rotationalPos_def, norm_smul, Real.norm_eq_abs, norm_cos_smul_e1_add_sin_smul_e2, mul_one]

/-- Orbital speed `‖V_o(t)‖ = |R_o * Ω|`. -/
@[simp, grind =]
theorem norm_orbitalVel (R_o Ω t : ℝ) : ‖orbitalVel R_o Ω t‖ = |R_o * Ω| := by
  rw [orbitalVel_def, norm_smul, Real.norm_eq_abs, norm_neg_sin_smul_e1_add_cos_smul_e2, mul_one]

/-- Rotational speed `‖V_r(t)‖ = |R_e * ω|`. -/
@[simp, grind =]
theorem norm_rotationalVel (R_e ω φ₀ t : ℝ) : ‖rotationalVel R_e ω φ₀ t‖ = |R_e * ω| := by
  rw [rotationalVel_def, norm_smul, Real.norm_eq_abs, norm_neg_sin_smul_e1_add_cos_smul_e2, mul_one]

/-- Derivative of circular orbital position: `R'(t) = V_o(t)`. -/
theorem hasDerivAt_orbitalPos (R_o Ω t : ℝ) :
    HasDerivAt (orbitalPos R_o Ω) (orbitalVel R_o Ω t) t := by
  have h := (hasDerivAt_cos_smul_e1_add_sin_smul_e2 Ω 0 t).const_smul R_o
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · simp [orbitalPos_def]
  · simp [orbitalVel_def, smul_smul, mul_assoc]

/-- `deriv` form of `hasDerivAt_orbitalPos`. -/
@[simp, grind =]
theorem deriv_orbitalPos_eq (R_o Ω t : ℝ) :
    deriv (orbitalPos R_o Ω) t = orbitalVel R_o Ω t :=
  (hasDerivAt_orbitalPos R_o Ω t).deriv

/-- Derivative of equatorial rotational position: `r'(t) = V_r(t)`. -/
theorem hasDerivAt_rotationalPos (R_e ω φ₀ t : ℝ) :
    HasDerivAt (rotationalPos R_e ω φ₀) (rotationalVel R_e ω φ₀ t) t := by
  have h := (hasDerivAt_cos_smul_e1_add_sin_smul_e2 ω φ₀ t).const_smul R_e
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · rfl
  · simp [rotationalVel_def, smul_smul, mul_assoc]

/-- `deriv` form of `hasDerivAt_rotationalPos`. -/
@[simp, grind =]
theorem deriv_rotationalPos_eq (R_e ω φ₀ t : ℝ) :
    deriv (rotationalPos R_e ω φ₀) t = rotationalVel R_e ω φ₀ t :=
  (hasDerivAt_rotationalPos R_e ω φ₀ t).deriv

/-- Derivative of the composite Earth point trajectory: `γ_P'(t) = V_o(t) + V_r(t)`. -/
theorem hasDerivAt_earthPointTraj (R_o Ω R_e ω φ₀ t : ℝ) :
    HasDerivAt (earthPointTraj R_o Ω R_e ω φ₀)
      (orbitalVel R_o Ω t + rotationalVel R_e ω φ₀ t) t :=
  (hasDerivAt_orbitalPos R_o Ω t).add (hasDerivAt_rotationalPos R_e ω φ₀ t)

/-- `deriv` form of `hasDerivAt_earthPointTraj`. -/
@[simp, grind =]
theorem deriv_earthPointTraj_eq (R_o Ω R_e ω φ₀ t : ℝ) :
    deriv (earthPointTraj R_o Ω R_e ω φ₀) t = orbitalVel R_o Ω t + rotationalVel R_e ω φ₀ t :=
  (hasDerivAt_earthPointTraj R_o Ω R_e ω φ₀ t).deriv

/-- Smoothness of `orbitalPos` to any order `n : WithTop ℕ∞`. -/
theorem contDiff_orbitalPos (n : WithTop ℕ∞) (R_o Ω : ℝ) : ContDiff ℝ n (orbitalPos R_o Ω) := by
  have h : orbitalPos R_o Ω =
      fun t ↦ R_o • (Real.cos (Ω * t + 0) • e₁ + Real.sin (Ω * t + 0) • e₂) := by
    ext t i
    simp [orbitalPos_def]
  rw [h]
  exact (contDiff_const (c := R_o)).smul (contDiff_cos_smul_e1_add_sin_smul_e2 n Ω 0)

/-- Smoothness of `rotationalPos` to any order `n : WithTop ℕ∞`. -/
theorem contDiff_rotationalPos (n : WithTop ℕ∞) (R_e ω φ₀ : ℝ) :
    ContDiff ℝ n (rotationalPos R_e ω φ₀) :=
  (contDiff_const (c := R_e)).smul (contDiff_cos_smul_e1_add_sin_smul_e2 n ω φ₀)

/-- The composite Earth point trajectory `earthPointTraj` is smooth (`C^∞`, and indeed any order
`n : WithTop ℕ∞`). -/
theorem contDiff_earthPointTraj (n : WithTop ℕ∞) (R_o Ω R_e ω φ₀ : ℝ) :
    ContDiff ℝ n (earthPointTraj R_o Ω R_e ω φ₀) :=
  (contDiff_orbitalPos n R_o Ω).add (contDiff_rotationalPos n R_e ω φ₀)

/-- Speed upper bound for `earthPointTraj`: `‖γ_P'(t)‖ ≤ |R_o * Ω| + |R_e * ω|`. -/
theorem norm_deriv_earthPointTraj_le (R_o Ω R_e ω φ₀ t : ℝ) :
    ‖deriv (earthPointTraj R_o Ω R_e ω φ₀) t‖ ≤ |R_o * Ω| + |R_e * ω| := by
  rw [deriv_earthPointTraj_eq]
  calc
    ‖orbitalVel R_o Ω t + rotationalVel R_e ω φ₀ t‖
      ≤ ‖orbitalVel R_o Ω t‖ + ‖rotationalVel R_e ω φ₀ t‖ := norm_add_le _ _
    _ = |R_o * Ω| + |R_e * ω| := by rw [norm_orbitalVel, norm_rotationalVel]

/-! ### Subsection 4.2: Two-Branch Trajectory and Velocity Jump -/

/-- A single smooth `earthPointTraj` defines a teleportation-compatible curve whose one-sided
position and velocity limits agree with the point values at `t₀`. -/
theorem isTeleportationTrajectory_earthPointTraj {I : Set ℝ} {t₀ : ℝ}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (ht₀ : t₀ ∈ I) (R_o Ω R_e ω φ₀ : ℝ) :
    IsTeleportationTrajectory I t₀ (earthPointTraj R_o Ω R_e ω φ₀) := by
  have h := isTeleportationTrajectory_of_branches hI_open hI_ord ht₀
    (contDiff_earthPointTraj 2 R_o Ω R_e ω φ₀).contDiffOn
    (contDiff_earthPointTraj 2 R_o Ω R_e ω φ₀).contDiffOn
  simpa only [ite_self] using h.1

/-- Left position limit of `earthPointTraj` at `t₀`. -/
theorem leftPosLim_earthPointTraj (R_o Ω R_e ω φ₀ t₀ : ℝ) :
    leftPosLim (earthPointTraj R_o Ω R_e ω φ₀) t₀ = earthPointTraj R_o Ω R_e ω φ₀ t₀ :=
  leftPosLim_eq_of_tendsto
    ((contDiff_earthPointTraj 0 R_o Ω R_e ω φ₀).continuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)

/-- Right position limit of `earthPointTraj` at `t₀`. -/
theorem rightPosLim_earthPointTraj (R_o Ω R_e ω φ₀ t₀ : ℝ) :
    rightPosLim (earthPointTraj R_o Ω R_e ω φ₀) t₀ = earthPointTraj R_o Ω R_e ω φ₀ t₀ :=
  rightPosLim_eq_of_tendsto
    ((contDiff_earthPointTraj 0 R_o Ω R_e ω φ₀).continuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)

/-- Left velocity limit of `earthPointTraj` at `t₀`. -/
theorem leftVelLim_earthPointTraj (R_o Ω R_e ω φ₀ t₀ : ℝ) :
    leftVelLim (earthPointTraj R_o Ω R_e ω φ₀) t₀ =
      orbitalVel R_o Ω t₀ + rotationalVel R_e ω φ₀ t₀ := by
  have h := isTeleportationTrajectory_of_branches isOpen_univ ordConnected_univ (mem_univ t₀)
    (contDiff_earthPointTraj 2 R_o Ω R_e ω φ₀).contDiffOn
    (contDiff_earthPointTraj 2 R_o Ω R_e ω φ₀).contDiffOn
  simpa only [ite_self, deriv_earthPointTraj_eq] using h.2.2.2.1

/-- Right velocity limit of `earthPointTraj` at `t₀`. -/
theorem rightVelLim_earthPointTraj (R_o Ω R_e ω φ₀ t₀ : ℝ) :
    rightVelLim (earthPointTraj R_o Ω R_e ω φ₀) t₀ =
      orbitalVel R_o Ω t₀ + rotationalVel R_e ω φ₀ t₀ := by
  have h := isTeleportationTrajectory_of_branches isOpen_univ ordConnected_univ (mem_univ t₀)
    (contDiff_earthPointTraj 2 R_o Ω R_e ω φ₀).contDiffOn
    (contDiff_earthPointTraj 2 R_o Ω R_e ω φ₀).contDiffOn
  simpa only [ite_self, deriv_earthPointTraj_eq] using h.2.2.2.2

/-- A single smooth `earthPointTraj` has vanishing position jump `posJump = 0`. -/
@[simp, grind =]
theorem posJump_earthPointTraj_eq_zero (R_o Ω R_e ω φ₀ t₀ : ℝ) :
    posJump (earthPointTraj R_o Ω R_e ω φ₀) t₀ = 0 := by
  rw [posJump_def, rightPosLim_earthPointTraj, leftPosLim_earthPointTraj, sub_self]

/-- A single smooth `earthPointTraj` has vanishing velocity jump `Δv = 0`. -/
@[simp, grind =]
theorem velJump_earthPointTraj_eq_zero (R_o Ω R_e ω φ₀ t₀ : ℝ) :
    velJump (earthPointTraj R_o Ω R_e ω φ₀) t₀ = 0 := by
  rw [velJump_def, rightVelLim_earthPointTraj, leftVelLim_earthPointTraj, sub_self]

/-- A single smooth `earthPointTraj` never teleports at `t₀`. -/
theorem not_teleportsAt_earthPointTraj (I : Set ℝ) (t₀ R_o Ω R_e ω φ₀ : ℝ) :
    ¬ TeleportsAt I t₀ (earthPointTraj R_o Ω R_e ω φ₀) := by
  simp

/-- Two-branch Earth trajectory joining a departure branch (`t < t₀`) and an arrival branch
(`t ≥ t₀`). -/
def twoBranchEarthTraj (t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR t : ℝ) : ℝ³ :=
  if t < t₀ then earthPointTraj R_oL ΩL R_eL ωL φL t
  else earthPointTraj R_oR ΩR R_eR ωR φR t

/-- Definitional unfolding of `twoBranchEarthTraj`. -/
theorem twoBranchEarthTraj_def (t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR t : ℝ) :
    twoBranchEarthTraj t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR t =
      if t < t₀ then earthPointTraj R_oL ΩL R_eL ωL φL t
      else earthPointTraj R_oR ΩR R_eR ωR φR t := rfl

private lemma twoBranchEarthTraj_branches {I : Set ℝ} {t₀ : ℝ}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (ht₀ : t₀ ∈ I)
    (R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR : ℝ) :
    let γ := twoBranchEarthTraj t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR
    IsTeleportationTrajectory I t₀ γ ∧
      leftPosLim γ t₀ = earthPointTraj R_oL ΩL R_eL ωL φL t₀ ∧
      rightPosLim γ t₀ = earthPointTraj R_oR ΩR R_eR ωR φR t₀ ∧
      leftVelLim γ t₀ = orbitalVel R_oL ΩL t₀ + rotationalVel R_eL ωL φL t₀ ∧
      rightVelLim γ t₀ = orbitalVel R_oR ΩR t₀ + rotationalVel R_eR ωR φR t₀ := by
  have h := isTeleportationTrajectory_of_branches hI_open hI_ord ht₀
    (contDiff_earthPointTraj 2 R_oL ΩL R_eL ωL φL).contDiffOn
    (contDiff_earthPointTraj 2 R_oR ΩR R_eR ωR φR).contDiffOn
  simpa only [← twoBranchEarthTraj_def, deriv_earthPointTraj_eq] using h

/-- `twoBranchEarthTraj` satisfies `IsTeleportationTrajectory` on any open interval `I` containing
`t₀`. -/
theorem isTeleportationTrajectory_twoBranchEarthTraj {I : Set ℝ} {t₀ : ℝ}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (ht₀ : t₀ ∈ I)
    (R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR : ℝ) :
    IsTeleportationTrajectory I t₀
      (twoBranchEarthTraj t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR) :=
  (twoBranchEarthTraj_branches hI_open hI_ord ht₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR).1

/-- Left position limit of `twoBranchEarthTraj` at `t₀`. -/
theorem leftPosLim_twoBranchEarthTraj (t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR : ℝ) :
    leftPosLim (twoBranchEarthTraj t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR) t₀ =
      earthPointTraj R_oL ΩL R_eL ωL φL t₀ :=
  (twoBranchEarthTraj_branches isOpen_univ ordConnected_univ (mem_univ t₀)
    R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR).2.1

/-- Right position limit of `twoBranchEarthTraj` at `t₀`. -/
theorem rightPosLim_twoBranchEarthTraj (t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR : ℝ) :
    rightPosLim (twoBranchEarthTraj t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR) t₀ =
      earthPointTraj R_oR ΩR R_eR ωR φR t₀ :=
  (twoBranchEarthTraj_branches isOpen_univ ordConnected_univ (mem_univ t₀)
    R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR).2.2.1

/-- Left velocity limit of `twoBranchEarthTraj` at `t₀`. -/
theorem leftVelLim_twoBranchEarthTraj (t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR : ℝ) :
    leftVelLim (twoBranchEarthTraj t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR) t₀ =
      orbitalVel R_oL ΩL t₀ + rotationalVel R_eL ωL φL t₀ :=
  (twoBranchEarthTraj_branches isOpen_univ ordConnected_univ (mem_univ t₀)
    R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR).2.2.2.1

/-- Right velocity limit of `twoBranchEarthTraj` at `t₀`. -/
theorem rightVelLim_twoBranchEarthTraj (t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR : ℝ) :
    rightVelLim (twoBranchEarthTraj t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR) t₀ =
      orbitalVel R_oR ΩR t₀ + rotationalVel R_eR ωR φR t₀ :=
  (twoBranchEarthTraj_branches isOpen_univ ordConnected_univ (mem_univ t₀)
    R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR).2.2.2.2

/-- Position displacement of `twoBranchEarthTraj` at `t₀`. -/
theorem posJump_twoBranchEarthTraj (t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR : ℝ) :
    posJump (twoBranchEarthTraj t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR) t₀ =
      (orbitalPos R_oR ΩR t₀ - orbitalPos R_oL ΩL t₀) +
        (rotationalPos R_eR ωR φR t₀ - rotationalPos R_eL ωL φL t₀) := by
  rw [posJump_def, rightPosLim_twoBranchEarthTraj, leftPosLim_twoBranchEarthTraj,
    earthPointTraj_def, earthPointTraj_def]
  abel

/-- Velocity jump of `twoBranchEarthTraj` at `t₀`:
`Δv = (V_o⁺ - V_o⁻) + (V_r⁺ - V_r⁻)`. -/
theorem velJump_twoBranchEarthTraj (t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR : ℝ) :
    velJump (twoBranchEarthTraj t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR) t₀ =
      (orbitalVel R_oR ΩR t₀ - orbitalVel R_oL ΩL t₀) +
        (rotationalVel R_eR ωR φR t₀ - rotationalVel R_eL ωL φL t₀) := by
  rw [velJump_def, rightVelLim_twoBranchEarthTraj, leftVelLim_twoBranchEarthTraj]
  abel

/-! ### Subsection 4.3: Same-Earth, Same-Instant Orbital Cancellation -/

/-- Cross-product form of the equatorial rotational velocity:
`V_r(t) = (ω e₃) × r(t)`. -/
theorem rotationalVel_eq_cross3 (R_e ω φ₀ t : ℝ) :
    rotationalVel R_e ω φ₀ t =
      InnerProductGeometry.cross3 (ω • e₃) (rotationalPos R_e ω φ₀ t) := by
  rw [rotationalPos_def, rotationalVel_def, InnerProductGeometry.cross3_smul_left,
    InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_add_right,
    InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_smul_right,
    cross3_e3_e1, cross3_e3_e2, smul_smul, mul_comm ω R_e, add_comm]
  simp [smul_add, smul_smul, smul_neg, neg_smul]

/-- Surface-point velocity decomposition for `earthPointTraj`:
`γ_P'(t) = V_o(t) + (ω e₃) × r(t)`. -/
theorem deriv_earthPointTraj_eq_surfaceVel (R_o Ω R_e ω φ₀ t : ℝ) :
    deriv (earthPointTraj R_o Ω R_e ω φ₀) t =
      orbitalVel R_o Ω t + InnerProductGeometry.cross3 (ω • e₃) (rotationalPos R_e ω φ₀ t) := by
  rw [deriv_earthPointTraj_eq, rotationalVel_eq_cross3]

/-- Same-Earth velocity-jump orbital cancellation: when departure and arrival
share the Earth's center velocity `V_E` and angular velocity `ωvec`,
`v_right - v_left = ωvec × (r_right - r_left)`. -/
theorem sameEarth_velJump_eq_cross3 {V_E ωvec v_left v_right r_left r_right : ℝ³}
    (hv_left : v_left = V_E + InnerProductGeometry.cross3 ωvec r_left)
    (hv_right : v_right = V_E + InnerProductGeometry.cross3 ωvec r_right) :
    v_right - v_left = InnerProductGeometry.cross3 ωvec (r_right - r_left) := by
  rw [hv_left, hv_right, add_sub_add_left_eq_sub, InnerProductGeometry.cross3_sub_right]

/-- Orbital cancellation specialized to `twoBranchEarthTraj` when both branches share the same
Earth orbit `(R_o, Ω)` and sidereal rotation rate `ω`. -/
theorem velJump_sameEarth_twoBranchEarthTraj (t₀ R_o Ω R_eL R_eR ω φL φR : ℝ) :
    velJump (twoBranchEarthTraj t₀ R_o Ω R_eL ω φL R_o Ω R_eR ω φR) t₀ =
      InnerProductGeometry.cross3 (ω • e₃)
        (rotationalPos R_eR ω φR t₀ - rotationalPos R_eL ω φL t₀) := by
  rw [velJump_twoBranchEarthTraj, sub_self, zero_add, rotationalVel_eq_cross3,
    rotationalVel_eq_cross3, ← InnerProductGeometry.cross3_sub_right]

/-- Same-Earth velocity-jump bound from displacement bound: if
`v_± = V_E + ωvec × r_±` and `‖r_right - r_left‖ ≤ 2 R_e`, then
`‖v_right - v_left‖ ≤ 2 ‖ωvec‖ R_e`. -/
theorem norm_sameEarth_velJump_of_sub_le {V_E ωvec v_left v_right r_left r_right : ℝ³} {R_e : ℝ}
    (hv_left : v_left = V_E + InnerProductGeometry.cross3 ωvec r_left)
    (hv_right : v_right = V_E + InnerProductGeometry.cross3 ωvec r_right)
    (hr_sub : ‖r_right - r_left‖ ≤ 2 * R_e) :
    ‖v_right - v_left‖ ≤ 2 * ‖ωvec‖ * R_e := by
  rw [sameEarth_velJump_eq_cross3 hv_left hv_right]
  calc
    ‖InnerProductGeometry.cross3 ωvec (r_right - r_left)‖
      ≤ ‖ωvec‖ * ‖r_right - r_left‖ := norm_cross3_le ωvec (r_right - r_left)
    _ ≤ ‖ωvec‖ * (2 * R_e) := mul_le_mul_of_nonneg_left hr_sub (norm_nonneg ωvec)
    _ = 2 * ‖ωvec‖ * R_e := by ring

/-- Same-Earth velocity-jump bound: if `v_± = V_E + ωvec × r_±` with
`‖r_left‖ ≤ R_e` and `‖r_right‖ ≤ R_e`, then `‖v_right - v_left‖ ≤ 2 ‖ωvec‖ R_e`. -/
theorem norm_sameEarth_velJump_le {V_E ωvec v_left v_right r_left r_right : ℝ³} {R_e : ℝ}
    (hv_left : v_left = V_E + InnerProductGeometry.cross3 ωvec r_left)
    (hv_right : v_right = V_E + InnerProductGeometry.cross3 ωvec r_right)
    (hr_left : ‖r_left‖ ≤ R_e) (hr_right : ‖r_right‖ ≤ R_e) :
    ‖v_right - v_left‖ ≤ 2 * ‖ωvec‖ * R_e := by
  refine norm_sameEarth_velJump_of_sub_le hv_left hv_right ?_
  calc
    ‖r_right - r_left‖ ≤ ‖r_right‖ + ‖r_left‖ := norm_sub_le r_right r_left
    _ ≤ R_e + R_e := add_le_add hr_right hr_left
    _ = 2 * R_e := (two_mul R_e).symm

/-- Same-Earth rotational cross-product bound for `ωvec = ω • e₃`:
if `‖r_left‖ ≤ R_e` and `‖r_right‖ ≤ R_e`, then
`‖(ω • e₃) × (r_right - r_left)‖ ≤ 2 |ω| R_e`. -/
theorem norm_cross3_smul_e3_sub_le {r_left r_right : ℝ³} {ω R_e : ℝ}
    (hr_left : ‖r_left‖ ≤ R_e) (hr_right : ‖r_right‖ ≤ R_e) :
    ‖InnerProductGeometry.cross3 (ω • e₃) (r_right - r_left)‖ ≤ 2 * |ω| * R_e := by
  have hbd := norm_sameEarth_velJump_le (V_E := (0 : ℝ³)) (ωvec := ω • e₃)
    (v_left := InnerProductGeometry.cross3 (ω • e₃) r_left)
    (v_right := InnerProductGeometry.cross3 (ω • e₃) r_right)
    (zero_add _).symm (zero_add _).symm hr_left hr_right
  rw [← InnerProductGeometry.cross3_sub_right, norm_smul, Real.norm_eq_abs, norm_e3_eq_one,
    mul_one] at hbd
  exact hbd

/-- Same-Earth velocity-jump bound specialized to `twoBranchEarthTraj`:
`‖Δv‖ ≤ 2 |ω| |R_e|`. -/
theorem norm_velJump_sameEarth_twoBranchEarthTraj_le (t₀ R_o Ω R_e ω φL φR : ℝ) :
    ‖velJump (twoBranchEarthTraj t₀ R_o Ω R_e ω φL R_o Ω R_e ω φR) t₀‖ ≤ 2 * |ω| * |R_e| := by
  rw [velJump_sameEarth_twoBranchEarthTraj]
  exact norm_cross3_smul_e3_sub_le
    (norm_rotationalPos R_e ω φL t₀).le (norm_rotationalPos R_e ω φR t₀).le

/-- Antipodal attainment of the same-Earth bound: for `0 ≤ ω` and
`0 ≤ R_e`, there exist equatorial antipodal relative positions `r_left, r_right` orthogonal to
`ω • e₃` of norm `R_e` with `r_right = -r_left` attaining `‖(ω • e₃) × (r_right - r_left)‖ =
2 ω R_e`. -/
theorem exists_sameEarth_antipodal_attainment {ω R_e : ℝ} (hω : 0 ≤ ω) (hR : 0 ≤ R_e) :
    ∃ r_left r_right : ℝ³,
      ⟪ω • e₃, r_left⟫ = 0 ∧ ⟪ω • e₃, r_right⟫ = 0 ∧
      ‖r_left‖ = R_e ∧ ‖r_right‖ = R_e ∧ r_right = -r_left ∧
      ‖InnerProductGeometry.cross3 (ω • e₃) (r_right - r_left)‖ = 2 * ω * R_e := by
  refine ⟨(-R_e) • e₁, R_e • e₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp
  · rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hR, norm_e1_eq_one, mul_one]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, norm_e1_eq_one, mul_one]
  · simp [neg_smul]
  · have hsub : R_e • e₁ - (-R_e) • e₁ = (2 * R_e) • e₁ := by module
    rw [hsub, InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_right,
      cross3_e3_e1, smul_smul, norm_smul, norm_e2_eq_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hω (mul_nonneg (by norm_num) hR))]
    ring

/-- Full trajectory-branch antipodal attainment for same-Earth teleportation: for `0 ≤ ω` and `0
< R_e`, an equatorial jump by phase `π` at `t₀ = 0`
yields a genuine teleportation event (`TeleportsAt Set.univ 0 γ`) with
`‖velJump γ 0‖ = 2 ω R_e`. -/
theorem sameEarth_antipodal_traj_attainment (R_o Ω : ℝ) {ω R_e : ℝ} (hω : 0 ≤ ω) (hR : 0 < R_e) :
    let γ := twoBranchEarthTraj 0 R_o Ω R_e ω Real.pi R_o Ω R_e ω 0
    TeleportsAt Set.univ 0 γ ∧ ‖velJump γ 0‖ = 2 * ω * R_e := by
  intro γ
  have hT := isTeleportationTrajectory_twoBranchEarthTraj isOpen_univ ordConnected_univ
    (mem_univ 0) R_o Ω R_e ω Real.pi R_o Ω R_e ω 0
  have hpos : posJump γ 0 = (2 * R_e) • e₁ := by
    rw [posJump_twoBranchEarthTraj, sub_self, zero_add]
    simp [rotationalPos_def, Real.cos_pi, Real.sin_pi]
    module
  have hpos_ne : posJump γ 0 ≠ 0 := by
    intro h0
    have hnorm := congrArg norm h0
    rw [hpos, norm_smul, norm_e1_eq_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by norm_num) hR), norm_zero] at hnorm
    linarith
  have hvel : velJump γ 0 = (2 * ω * R_e) • e₂ := by
    rw [velJump_twoBranchEarthTraj, sub_self, zero_add]
    simp [rotationalVel_def, Real.cos_pi, Real.sin_pi]
    module
  refine ⟨(teleportsAt_iff_posJump_ne_zero).mpr ⟨hT, hpos_ne⟩, ?_⟩
  rw [hvel, norm_smul, norm_e2_eq_one, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hω) hR.le)]

/-! ### Subsection 4.4: Inter-Epoch and Inter-Frame Teleportation -/

/-- Inter-epoch / inter-frame velocity-jump upper bound: if both
one-sided velocities have norm at most `v_o + v_r`, then `‖v_right - v_left‖ ≤ 2 (v_o + v_r)`. -/
theorem norm_sub_le_two_mul_add {v_left v_right : ℝ³} {v_o v_r : ℝ}
    (hv_left : ‖v_left‖ ≤ v_o + v_r) (hv_right : ‖v_right‖ ≤ v_o + v_r) :
    ‖v_right - v_left‖ ≤ 2 * (v_o + v_r) :=
  (norm_sub_le v_right v_left).trans (by linarith)

/-- Sharp equality characterization of the inter-frame upper bound: under
`‖v_left‖ ≤ v_o + v_r` and `‖v_right‖ ≤ v_o + v_r`, equality `‖v_right - v_left‖ = 2 (v_o + v_r)`
holds if and only if both one-sided speeds equal `v_o + v_r` and `v_right = -v_left`. -/
theorem norm_sub_eq_two_mul_add_iff {v_left v_right : ℝ³} {v_o v_r : ℝ}
    (hv_left : ‖v_left‖ ≤ v_o + v_r) (hv_right : ‖v_right‖ ≤ v_o + v_r) :
    ‖v_right - v_left‖ = 2 * (v_o + v_r) ↔
      ‖v_left‖ = v_o + v_r ∧ ‖v_right‖ = v_o + v_r ∧ v_right = -v_left := by
  constructor
  · intro heq
    have htri : ‖v_right - v_left‖ ≤ ‖v_right‖ + ‖v_left‖ := norm_sub_le v_right v_left
    have hnL : ‖v_left‖ = v_o + v_r := by linarith
    have hnR : ‖v_right‖ = v_o + v_r := by linarith
    have hpara := parallelogram_law_with_norm ℝ v_right v_left
    have hsum_sq : ‖v_right + v_left‖ ^ 2 = 0 := by
      rw [heq, hnL, hnR] at hpara
      linarith
    have hsum : v_right + v_left = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsum_sq)
    exact ⟨hnL, hnR, eq_neg_of_add_eq_zero_left hsum⟩
  · rintro ⟨hnL, _, rfl⟩
    have hsub : -v_left - v_left = (-2 : ℝ) • v_left := by module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), hnL]

/-- Inter-epoch / inter-frame velocity-jump bound specialized to `twoBranchEarthTraj`:
if each branch's orbital and rotational speeds are bounded by `v_o` and `v_r`, then
`‖velJump γ t₀‖ ≤ 2 (v_o + v_r)`. -/
theorem norm_velJump_twoBranchEarthTraj_le
    (t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR v_o v_r : ℝ)
    (hoL : |R_oL * ΩL| ≤ v_o) (hoR : |R_oR * ΩR| ≤ v_o)
    (hrL : |R_eL * ωL| ≤ v_r) (hrR : |R_eR * ωR| ≤ v_r) :
    ‖velJump (twoBranchEarthTraj t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR) t₀‖ ≤
      2 * (v_o + v_r) := by
  rw [velJump_def]
  refine norm_sub_le_two_mul_add ?_ ?_
  · rw [leftVelLim_twoBranchEarthTraj]
    calc
      ‖orbitalVel R_oL ΩL t₀ + rotationalVel R_eL ωL φL t₀‖
        ≤ ‖orbitalVel R_oL ΩL t₀‖ + ‖rotationalVel R_eL ωL φL t₀‖ := norm_add_le _ _
      _ = |R_oL * ΩL| + |R_eL * ωL| := by rw [norm_orbitalVel, norm_rotationalVel]
      _ ≤ v_o + v_r := add_le_add hoL hrL
  · rw [rightVelLim_twoBranchEarthTraj]
    calc
      ‖orbitalVel R_oR ΩR t₀ + rotationalVel R_eR ωR φR t₀‖
        ≤ ‖orbitalVel R_oR ΩR t₀‖ + ‖rotationalVel R_eR ωR φR t₀‖ := norm_add_le _ _
      _ = |R_oR * ΩR| + |R_eR * ωR| := by rw [norm_orbitalVel, norm_rotationalVel]
      _ ≤ v_o + v_r := add_le_add hoR hrR

/-- Vector-level antiparallel attainment for `\label{eq:interbound}`: whenever `0 < v_o + v_r`,
there exist nonzero antiparallel velocities of speed `v_o + v_r` attaining `‖v_right - v_left‖ =
2 (v_o + v_r)`. -/
theorem exists_interFrame_antiparallel_attainment {v_o v_r : ℝ} (hpos : 0 < v_o + v_r) :
    ∃ v_left v_right : ℝ³,
      v_left ≠ 0 ∧ v_right ≠ 0 ∧
      ‖v_left‖ = v_o + v_r ∧ ‖v_right‖ = v_o + v_r ∧ v_right = -v_left ∧
      ‖v_right - v_left‖ = 2 * (v_o + v_r) := by
  refine ⟨(-(v_o + v_r)) • e₂, (v_o + v_r) • e₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hn := congrArg norm h0
    rw [norm_smul, norm_e2_eq_one, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hpos,
      norm_zero] at hn
    exact hpos.ne' hn
  · intro h0
    have hn := congrArg norm h0
    rw [norm_smul, norm_e2_eq_one, mul_one, Real.norm_eq_abs, abs_of_pos hpos, norm_zero] at hn
    exact hpos.ne' hn
  · rw [norm_smul, norm_e2_eq_one, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hpos]
  · rw [norm_smul, norm_e2_eq_one, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
  · module
  · have hsub : (v_o + v_r) • e₂ - (-(v_o + v_r)) • e₂ = (2 * (v_o + v_r)) • e₂ := by module
    rw [hsub, norm_smul, norm_e2_eq_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by norm_num) hpos)]

/-- Trajectory-branch attainment of the inter-epoch / inter-frame bound `\label{eq:interbound}`:
reversing the orbital velocity and shifting the rotational phase by `π` at `t₀ = 0` gives a genuine
teleportation event (`TeleportsAt Set.univ 0 γ`) attaining `‖velJump γ 0‖ = 2 (R_o Ω + R_e ω)`. -/
theorem interFrame_antiparallel_traj_attainment {R_o Ω R_e ω : ℝ}
    (hRo : 0 ≤ R_o) (hΩ : 0 ≤ Ω) (hRe : 0 < R_e) (hω : 0 ≤ ω) :
    let γ := twoBranchEarthTraj 0 R_o (-Ω) R_e ω Real.pi R_o Ω R_e ω 0
    TeleportsAt Set.univ 0 γ ∧ ‖velJump γ 0‖ = 2 * (R_o * Ω + R_e * ω) := by
  intro γ
  have hT := isTeleportationTrajectory_twoBranchEarthTraj isOpen_univ ordConnected_univ
    (mem_univ 0) R_o (-Ω) R_e ω Real.pi R_o Ω R_e ω 0
  have hpos : posJump γ 0 = (2 * R_e) • e₁ := by
    rw [posJump_twoBranchEarthTraj]
    simp [orbitalPos_def, rotationalPos_def, Real.cos_pi, Real.sin_pi]
    module
  have hpos_ne : posJump γ 0 ≠ 0 := by
    intro h0
    have hn := congrArg norm h0
    rw [hpos, norm_smul, norm_e1_eq_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by norm_num) hRe), norm_zero] at hn
    linarith
  have hvel : velJump γ 0 = (2 * (R_o * Ω + R_e * ω)) • e₂ := by
    rw [velJump_twoBranchEarthTraj]
    simp [orbitalVel_def, rotationalVel_def, Real.cos_pi, Real.sin_pi]
    module
  have hnonneg : 0 ≤ 2 * (R_o * Ω + R_e * ω) :=
    mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hRo hΩ) (mul_nonneg hRe.le hω))
  refine ⟨(teleportsAt_iff_posJump_ne_zero).mpr ⟨hT, hpos_ne⟩, ?_⟩
  rw [hvel, norm_smul, norm_e2_eq_one, mul_one, Real.norm_eq_abs, abs_of_nonneg hnonneg]

/-! ### Subsection 4.5: Astronomical Numerical Parameters (Table 1) -/

/-- Earth equatorial radius `R_⊕ = 6.378137 × 10⁶ m`. -/
def earthEquatorialRadius : ℝ := 6.378137e6

/-- Definitional unfolding of `earthEquatorialRadius`. -/
theorem earthEquatorialRadius_def : earthEquatorialRadius = 6.378137e6 := rfl

/-- Earth sidereal rotation rate `ω = 7.2921159 × 10⁻⁵ rad s⁻¹`. -/
def earthSiderealOmega : ℝ := 7.2921159e-5

/-- Definitional unfolding of `earthSiderealOmega`. -/
theorem earthSiderealOmega_def : earthSiderealOmega = 7.2921159e-5 := rfl

/-- Tabulated equatorial rotation speed `v_r = 4.651 × 10² m s⁻¹`. -/
def earthEquatorialSpeedTab : ℝ := 4.651e2

/-- Definitional unfolding of `earthEquatorialSpeedTab`. -/
theorem earthEquatorialSpeedTab_def : earthEquatorialSpeedTab = 4.651e2 := rfl

/-- Earth orbital radius (1 AU) `R_o = 1.495979 × 10¹¹ m`. -/
def earthOrbitRadius : ℝ := 1.495979e11

/-- Definitional unfolding of `earthOrbitRadius`. -/
theorem earthOrbitRadius_def : earthOrbitRadius = 1.495979e11 := rfl

/-- Earth orbital angular rate `Ω = 1.99099 × 10⁻⁷ rad s⁻¹`. -/
def earthOrbitalOmega : ℝ := 1.99099e-7

/-- Definitional unfolding of `earthOrbitalOmega`. -/
theorem earthOrbitalOmega_def : earthOrbitalOmega = 1.99099e-7 := rfl

/-- Tabulated mean orbital speed `v_o = 2.9780 × 10⁴ m s⁻¹`. -/
def earthOrbitalSpeedTab : ℝ := 2.9780e4

/-- Definitional unfolding of `earthOrbitalSpeedTab`. -/
theorem earthOrbitalSpeedTab_def : earthOrbitalSpeedTab = 2.9780e4 := rfl

/-- Earth orbital eccentricity `e = 1.67 × 10⁻²`. -/
def earthOrbitEccentricity : ℝ := 1.67e-2

/-- Definitional unfolding of `earthOrbitEccentricity`. -/
theorem earthOrbitEccentricity_def : earthOrbitEccentricity = 1.67e-2 := rfl

/-- Consistency between `ω * R_⊕` and the tabulated `v_r` in `\label{tab:constants}`
(`|ω R_⊕ - v_r| < 0.01`). -/
theorem earthEquatorialSpeed_consistency :
    |earthSiderealOmega * earthEquatorialRadius - earthEquatorialSpeedTab| < 0.01 := by
  rw [earthSiderealOmega_def, earthEquatorialRadius_def, earthEquatorialSpeedTab_def]
  norm_num

/-- Consistency between `Ω * R_o` and the tabulated mean orbital speed `v_o` in
`\label{tab:constants}` (`|Ω R_o - v_o| < 10`). -/
theorem earthOrbitalSpeed_consistency :
    |earthOrbitalOmega * earthOrbitRadius - earthOrbitalSpeedTab| < 10 := by
  rw [earthOrbitalOmega_def, earthOrbitRadius_def, earthOrbitalSpeedTab_def]
  norm_num

/-- Exact value `2 v_r = 930.2 m s⁻¹` from `\label{tab:constants}`. -/
theorem two_mul_earthEquatorialSpeedTab_eq : 2 * earthEquatorialSpeedTab = 9.302e2 := by
  rw [earthEquatorialSpeedTab_def]
  norm_num

/-- Two-sided numerical bracket for `2 ω R_⊕` confirming `≈ 9.30 × 10² m s⁻¹`. -/
theorem two_mul_earthSiderealOmega_mul_radius_bounds :
    9.29e2 < 2 * (earthSiderealOmega * earthEquatorialRadius) ∧
      2 * (earthSiderealOmega * earthEquatorialRadius) < 9.31e2 := by
  rw [earthSiderealOmega_def, earthEquatorialRadius_def]
  norm_num

/-- Exact value `2 (v_o + v_r) = 6.04902 × 10⁴ m s⁻¹` from `\label{tab:constants}`. -/
theorem two_mul_earthTotalSpeedTab_eq :
    2 * (earthOrbitalSpeedTab + earthEquatorialSpeedTab) = 6.04902e4 := by
  rw [earthOrbitalSpeedTab_def, earthEquatorialSpeedTab_def]
  norm_num

/-- Two-sided numerical bracket for `2 (Ω R_o + ω R_⊕)` confirming `≈ 6.05 × 10⁴ m s⁻¹`. -/
theorem two_mul_earthTotalSpeed_bounds :
    6.04e4 < 2 * (earthOrbitalOmega * earthOrbitRadius +
        earthSiderealOmega * earthEquatorialRadius) ∧
      2 * (earthOrbitalOmega * earthOrbitRadius +
        earthSiderealOmega * earthEquatorialRadius) < 6.06e4 := by
  rw [earthOrbitalOmega_def, earthOrbitRadius_def, earthSiderealOmega_def,
    earthEquatorialRadius_def]
  norm_num

/-- Table 1 specialization of the same-Earth bound: `‖v_right - v_left‖ ≤ 9.31 × 10² m s⁻¹`. -/
theorem norm_sameEarth_velJump_table1_le {V_E v_left v_right r_left r_right : ℝ³}
    (hv_left : v_left = V_E + InnerProductGeometry.cross3 (earthSiderealOmega • e₃) r_left)
    (hv_right : v_right = V_E + InnerProductGeometry.cross3 (earthSiderealOmega • e₃) r_right)
    (hr_left : ‖r_left‖ ≤ earthEquatorialRadius)
    (hr_right : ‖r_right‖ ≤ earthEquatorialRadius) :
    ‖v_right - v_left‖ ≤ 9.31e2 := by
  have hbd := norm_sameEarth_velJump_le hv_left hv_right hr_left hr_right
  have hnorm : ‖earthSiderealOmega • e₃‖ = earthSiderealOmega := by
    rw [norm_smul, Real.norm_eq_abs, norm_e3_eq_one, mul_one, earthSiderealOmega_def]
    norm_num
  rw [hnorm, mul_assoc] at hbd
  exact hbd.trans two_mul_earthSiderealOmega_mul_radius_bounds.2.le

/-- Table 1 specialization of the same-Earth bound for `twoBranchEarthTraj`. -/
theorem norm_velJump_sameEarth_earthTraj_table1_le (t₀ φL φR : ℝ) :
    ‖velJump (twoBranchEarthTraj t₀ earthOrbitRadius earthOrbitalOmega
      earthEquatorialRadius earthSiderealOmega φL earthOrbitRadius earthOrbitalOmega
      earthEquatorialRadius earthSiderealOmega φR) t₀‖ ≤ 9.31e2 := by
  have hbd := norm_velJump_sameEarth_twoBranchEarthTraj_le t₀ earthOrbitRadius earthOrbitalOmega
    earthEquatorialRadius earthSiderealOmega φL φR
  have hω : |earthSiderealOmega| = earthSiderealOmega := by
    rw [earthSiderealOmega_def]
    norm_num
  have hR : |earthEquatorialRadius| = earthEquatorialRadius := by
    rw [earthEquatorialRadius_def]
    norm_num
  rw [hω, hR, mul_assoc] at hbd
  exact hbd.trans two_mul_earthSiderealOmega_mul_radius_bounds.2.le

/-- Table 1 specialization of the inter-frame bound: speeds bounded by `Ω R_o + ω R_⊕` yield
`‖v_right - v_left‖ ≤ 6.06 × 10⁴ m s⁻¹`. -/
theorem norm_interFrame_velJump_table1_le {v_left v_right : ℝ³}
    (hv_left : ‖v_left‖ ≤ earthOrbitalOmega * earthOrbitRadius +
      earthSiderealOmega * earthEquatorialRadius)
    (hv_right : ‖v_right‖ ≤ earthOrbitalOmega * earthOrbitRadius +
      earthSiderealOmega * earthEquatorialRadius) :
    ‖v_right - v_left‖ ≤ 6.06e4 :=
  (norm_sub_le_two_mul_add hv_left hv_right).trans two_mul_earthTotalSpeed_bounds.2.le

/-- Table 1 specialization of the inter-frame bound for `twoBranchEarthTraj` whose branch orbital
and rotational speeds do not exceed the Table 1 Earth values. -/
theorem norm_velJump_interFrame_earthTraj_table1_le
    (t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR : ℝ)
    (hoL : |R_oL * ΩL| ≤ earthOrbitalOmega * earthOrbitRadius)
    (hoR : |R_oR * ΩR| ≤ earthOrbitalOmega * earthOrbitRadius)
    (hrL : |R_eL * ωL| ≤ earthSiderealOmega * earthEquatorialRadius)
    (hrR : |R_eR * ωR| ≤ earthSiderealOmega * earthEquatorialRadius) :
    ‖velJump (twoBranchEarthTraj t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR) t₀‖ ≤ 6.06e4 :=
  (norm_velJump_twoBranchEarthTraj_le t₀ R_oL ΩL R_eL ωL φL R_oR ΩR R_eR ωR φR
    (earthOrbitalOmega * earthOrbitRadius) (earthSiderealOmega * earthEquatorialRadius)
    hoL hoR hrL hrR).trans two_mul_earthTotalSpeed_bounds.2.le

/-- Impulse per unit mass equals the velocity-jump magnitude (Section 4.5, lines 667–669):
for `m ≠ 0`, `‖p₊ - p₋‖ / |m| = ‖Δv‖`. -/
theorem norm_impulse_div_mass_eq_norm_velJump {m : ℝ} {γ : ℝ → ℝ³} {t₀ : ℝ} (hm : m ≠ 0) :
    ‖linearMomentum m (rightVelLim γ t₀) - linearMomentum m (leftVelLim γ t₀)‖ / |m| =
      ‖velJump γ t₀‖ := by
  rw [linearMomentum_sub, linearMomentum_def, ← velJump_def, norm_smul, Real.norm_eq_abs,
    mul_div_cancel_left₀ _ (abs_ne_zero.mpr hm)]

end

end Papers.arxiv_2608_03827
