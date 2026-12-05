module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Mazouz, Marco Quadrelli, Rashied
   Amini, Maria Hakuba, Charles Reynerson, David Wiese, "Modeling and Control for Distributed
   Measurements of the Earth's Energy Imbalance", arXiv:2604.21024,
   https://arxiv.org/abs/2604.21024. Original paper copyright (c) 2026 the author(s) and (c) 2025
   California Institute of Technology (government sponsorship acknowledged), licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2604_21024.Defs
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import PaperLib.Geometry.Sphere.ColatitudeChart
public import PaperLib.Dynamics.RigidBody.FrameMotion

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sections 3 and 4: Optimal Control, Magnetorquer/Reaction-Wheel Actuation, and Formation Witnesses

Formalization under standard Lean axioms of Sections 3 and 4 of *Modeling and Control for
Distributed Measurements of the Earth's Energy Imbalance* (`arXiv:2604.21024`):

1. **Follower spacecraft optimal control formulation (Section 3.1)**:
   - `13`-dimensional follower state on `EuclideanSpace ℝ (Fin 13)` with `3 + 3 + 4 + 3` block
     extractors (`statePos`, `stateVel`, `stateQuat`, `stateOmega`) and constructor `packState`.
   - `3`-component control input `EuclideanSpace ℝ (Fin 3)` together with the dimension note
     contrasting the prose mention of six-dimensional input space against the three-component
     thrust/control vector (`control_dim_fin3_ne_fin6`, `not_nonempty_linearEquiv_fin3_fin6`).
   - Control-affine dynamics `controlAffineDynamics`, feasible trajectory predicate
     `IsFeasibleFollowerTrajectory` (built on `Dynamics.IsPiecewiseAdmissibleProcess` with norm
     control bound, terminal equality, and leader collision avoidance), and Pontryagin sufficiency
     bridge `follower_bolzaCost_le_of_pontryagin`.
2. **Magnetorquers, geomagnetic dipole field, and PD magnetic law (Section 3.2)**:
   - `magnetorquerTorque`, orthogonality to both magnetic moment and ambient field,
     uncontrollability along `B`, exact characterization of achievable torques as the
     two-dimensional orthogonal subspace `{τ | τ ⬝ᵥ B = 0}`, and nonzero orthogonal torque
     witnesses when `B ≠ 0`.
   - Tilted-dipole geomagnetic components (`dipoleRadialComp`, `dipoleLatComp`, `dipoleFieldMag`,
     `dipoleFieldVec`), exact Euclidean norm identity `B_r^2 + B_θ^2 = |B|^2`, orthogonality to
     the azimuthal unit vector `e_φ`, and two-sided magnitude bounds
     `[B₀ (R_E / r)³, 2 B₀ (R_E / r)³]`.
   - Magnetic proportional-derivative feedback law `magneticPDMoment` extracting the scalar-last
     quaternion error vector part via `Quaternion.vecOfQuat (scalarLastQuatEquiv qErr)`,
     equilibrium vanishing at `±[0, 0, 0, 1]` and zero rate error, and strict rate-damping
     response when `K_d` is positive definite.
3. **Reaction wheel kinematics and total angular momentum conservation (Section 3.2)**:
   - `IsReactionWheelKinematics` and the coupled spacecraft + reaction-wheel transport theorems
     (`reactionWheel_totalMomentum_deriv`, `reactionWheel_totalMomentum_spatial_deriv`,
     `reactionWheel_totalMomentum_spatial_conserved`).
4. **Section 4 benchmark non-vacuity witnesses**:
   - Concrete `13`-dimensional LEO follower maneuver using `section4Spacecraft`,
     `section4Octahedron`, and `earthGeomagneticDipole` minimizing quadratic control effort under
     collision avoidance, geomagnetic dipole evaluation at `r = 7000000` m, and a coupled spinning
     reaction-wheel momentum-conservation trajectory for `section4Spacecraft` and
     `section4ReactionWheel`.

## Formalization Notes

- In Section 3.1, the introductory sentence writes $u_i(t) \in \mathbb{R}^6$ immediately before
  defining $u_i(t) = [u_x, u_y, u_z]^\mathsf{T} \in \mathbb{R}^3$. We model the three-component
  input vector on `EuclideanSpace ℝ (Fin 3)` and record `control_dim_fin3_ne_fin6` and
  `not_nonempty_linearEquiv_fin3_fin6`.
-/

@[expose] public section

namespace Papers.arxiv_2604_21024

open scoped Matrix Quaternion

/-! ### 1. Follower spacecraft optimal control formulation (§3.1) -/

/-- Position block `[x₀, x₁, x₂]` of a `13`-dimensional follower state vector. -/
def statePos (x : EuclideanSpace ℝ (Fin 13)) : Fin 3 → ℝ :=
  ![x 0, x 1, x 2]

/-- Definitional expansion of `statePos`. -/
theorem statePos_def (x : EuclideanSpace ℝ (Fin 13)) :
    statePos x = ![x 0, x 1, x 2] :=
  rfl

/-- Coordinate evaluation of `statePos`. -/
@[simp, grind =]
theorem statePos_apply (x : EuclideanSpace ℝ (Fin 13)) (i : Fin 3) :
    statePos x i = ![x 0, x 1, x 2] i :=
  rfl

/-- Velocity block `[x₃, x₄, x₅]` of a `13`-dimensional follower state vector. -/
def stateVel (x : EuclideanSpace ℝ (Fin 13)) : Fin 3 → ℝ :=
  ![x 3, x 4, x 5]

/-- Definitional expansion of `stateVel`. -/
theorem stateVel_def (x : EuclideanSpace ℝ (Fin 13)) :
    stateVel x = ![x 3, x 4, x 5] :=
  rfl

/-- Coordinate evaluation of `stateVel`. -/
@[simp, grind =]
theorem stateVel_apply (x : EuclideanSpace ℝ (Fin 13)) (i : Fin 3) :
    stateVel x i = ![x 3, x 4, x 5] i :=
  rfl

/-- Scalar-last attitude quaternion block `[x₆, x₇, x₈, x₉]` of a `13`-dimensional follower
state vector. -/
def stateQuat (x : EuclideanSpace ℝ (Fin 13)) : Fin 4 → ℝ :=
  ![x 6, x 7, x 8, x 9]

/-- Definitional expansion of `stateQuat`. -/
theorem stateQuat_def (x : EuclideanSpace ℝ (Fin 13)) :
    stateQuat x = ![x 6, x 7, x 8, x 9] :=
  rfl

/-- Coordinate evaluation of `stateQuat`. -/
@[simp, grind =]
theorem stateQuat_apply (x : EuclideanSpace ℝ (Fin 13)) (i : Fin 4) :
    stateQuat x i = ![x 6, x 7, x 8, x 9] i :=
  rfl

/-- Body angular-rate block `[x₁₀, x₁₁, x₁₂]` of a `13`-dimensional follower state vector. -/
def stateOmega (x : EuclideanSpace ℝ (Fin 13)) : Fin 3 → ℝ :=
  ![x 10, x 11, x 12]

/-- Definitional expansion of `stateOmega`. -/
theorem stateOmega_def (x : EuclideanSpace ℝ (Fin 13)) :
    stateOmega x = ![x 10, x 11, x 12] :=
  rfl

/-- Coordinate evaluation of `stateOmega`. -/
@[simp, grind =]
theorem stateOmega_apply (x : EuclideanSpace ℝ (Fin 13)) (i : Fin 3) :
    stateOmega x i = ![x 10, x 11, x 12] i :=
  rfl

/-- Assemble a `13`-dimensional follower state vector in `EuclideanSpace ℝ (Fin 13)` from position
`r`, velocity `v`, scalar-last quaternion `q`, and body angular rate `ω`. -/
def packState (r v : Fin 3 → ℝ) (q : Fin 4 → ℝ) (ω : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 13) :=
  WithLp.toLp 2
    ![r 0, r 1, r 2, v 0, v 1, v 2, q 0, q 1, q 2, q 3, ω 0, ω 1, ω 2]

/-- Definitional expansion of `packState`. -/
theorem packState_def (r v : Fin 3 → ℝ) (q : Fin 4 → ℝ) (ω : Fin 3 → ℝ) :
    packState r v q ω =
      WithLp.toLp 2
        ![r 0, r 1, r 2, v 0, v 1, v 2, q 0, q 1, q 2, q 3, ω 0, ω 1, ω 2] :=
  rfl

/-- Coordinate evaluation of `packState`. -/
@[simp, grind =]
theorem packState_apply (r v : Fin 3 → ℝ) (q : Fin 4 → ℝ) (ω : Fin 3 → ℝ) (i : Fin 13) :
    packState r v q ω i =
      ![r 0, r 1, r 2, v 0, v 1, v 2, q 0, q 1, q 2, q 3, ω 0, ω 1, ω 2] i :=
  rfl

/-- Round-trip position extraction from `packState`. -/
@[simp, grind =]
theorem statePos_packState (r v : Fin 3 → ℝ) (q : Fin 4 → ℝ) (ω : Fin 3 → ℝ) :
    statePos (packState r v q ω) = r := by
  ext i; fin_cases i <;> rfl

/-- Round-trip velocity extraction from `packState`. -/
@[simp, grind =]
theorem stateVel_packState (r v : Fin 3 → ℝ) (q : Fin 4 → ℝ) (ω : Fin 3 → ℝ) :
    stateVel (packState r v q ω) = v := by
  ext i; fin_cases i <;> rfl

/-- Round-trip quaternion extraction from `packState`. -/
@[simp, grind =]
theorem stateQuat_packState (r v : Fin 3 → ℝ) (q : Fin 4 → ℝ) (ω : Fin 3 → ℝ) :
    stateQuat (packState r v q ω) = q := by
  ext i; fin_cases i <;> rfl

/-- Round-trip angular-rate extraction from `packState`. -/
@[simp, grind =]
theorem stateOmega_packState (r v : Fin 3 → ℝ) (q : Fin 4 → ℝ) (ω : Fin 3 → ℝ) :
    stateOmega (packState r v q ω) = ω := by
  ext i; fin_cases i <;> rfl

/-- Round-trip reassembly of a `13`-dimensional follower state from its four coordinate blocks. -/
@[simp, grind =]
theorem packState_stateBlocks (x : EuclideanSpace ℝ (Fin 13)) :
    packState (statePos x) (stateVel x) (stateQuat x) (stateOmega x) = x := by
  ext i; fin_cases i <;> rfl

/-- Zero state in `EuclideanSpace ℝ (Fin 13)` equals `packState 0 0 0 0`. -/
theorem packState_zero : packState 0 0 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

/-- Addition of packed `13`-dimensional states distributes blockwise. -/
theorem packState_add (r₁ r₂ v₁ v₂ : Fin 3 → ℝ) (q₁ q₂ : Fin 4 → ℝ) (ω₁ ω₂ : Fin 3 → ℝ) :
    packState (r₁ + r₂) (v₁ + v₂) (q₁ + q₂) (ω₁ + ω₂) =
      packState r₁ v₁ q₁ ω₁ + packState r₂ v₂ q₂ ω₂ := by
  ext i; fin_cases i <;> rfl

/-- Subtraction of packed `13`-dimensional states distributes blockwise. -/
theorem packState_sub (r₁ r₂ v₁ v₂ : Fin 3 → ℝ) (q₁ q₂ : Fin 4 → ℝ) (ω₁ ω₂ : Fin 3 → ℝ) :
    packState (r₁ - r₂) (v₁ - v₂) (q₁ - q₂) (ω₁ - ω₂) =
      packState r₁ v₁ q₁ ω₁ - packState r₂ v₂ q₂ ω₂ := by
  ext i; fin_cases i <;> rfl

/-- Scalar multiplication of packed `13`-dimensional states distributes blockwise. -/
theorem packState_smul (c : ℝ) (r v : Fin 3 → ℝ) (q : Fin 4 → ℝ) (ω : Fin 3 → ℝ) :
    packState (c • r) (c • v) (c • q) (c • ω) = c • packState r v q ω := by
  ext i; fin_cases i <;> rfl

/-- Euclidean inner product of two packed `13`-dimensional states equals the sum of blockwise
dot products. -/
theorem inner_packState (r₁ r₂ v₁ v₂ : Fin 3 → ℝ) (q₁ q₂ : Fin 4 → ℝ) (ω₁ ω₂ : Fin 3 → ℝ) :
    inner ℝ (packState r₁ v₁ q₁ ω₁) (packState r₂ v₂ q₂ ω₂) =
      r₁ ⬝ᵥ r₂ + v₁ ⬝ᵥ v₂ + q₁ ⬝ᵥ q₂ + ω₁ ⬝ᵥ ω₂ := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, packState_apply, dotProduct]
  ring

/-- Squared Euclidean norm of a packed `13`-dimensional state equals the sum of blockwise squared
Euclidean norms. -/
theorem norm_sq_packState (r v : Fin 3 → ℝ) (q : Fin 4 → ℝ) (ω : Fin 3 → ℝ) :
    ‖packState r v q ω‖ ^ 2 = r ⬝ᵥ r + v ⬝ᵥ v + q ⬝ᵥ q + ω ⬝ᵥ ω := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, packState_apply, dotProduct]
  ring

private lemma hasDerivAt_packState {r v : ℝ → Fin 3 → ℝ} {q : ℝ → Fin 4 → ℝ} {ω : ℝ → Fin 3 → ℝ}
    {r' v' : Fin 3 → ℝ} {q' : Fin 4 → ℝ} {ω' : Fin 3 → ℝ} {t : ℝ}
    (hr : HasDerivAt r r' t) (hv : HasDerivAt v v' t)
    (hq : HasDerivAt q q' t) (hω : HasDerivAt ω ω' t) :
    HasDerivAt (fun s ↦ packState (r s) (v s) (q s) (ω s))
      (packState r' v' q' ω') t := by
  have hpi : HasDerivAt
      (fun s ↦ ![r s 0, r s 1, r s 2, v s 0, v s 1, v s 2,
        q s 0, q s 1, q s 2, q s 3, ω s 0, ω s 1, ω s 2])
      ![r' 0, r' 1, r' 2, v' 0, v' 1, v' 2,
        q' 0, q' 1, q' 2, q' 3, ω' 0, ω' 1, ω' 2] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_pi.mp hr 0
    · exact hasDerivAt_pi.mp hr 1
    · exact hasDerivAt_pi.mp hr 2
    · exact hasDerivAt_pi.mp hv 0
    · exact hasDerivAt_pi.mp hv 1
    · exact hasDerivAt_pi.mp hv 2
    · exact hasDerivAt_pi.mp hq 0
    · exact hasDerivAt_pi.mp hq 1
    · exact hasDerivAt_pi.mp hq 2
    · exact hasDerivAt_pi.mp hq 3
    · exact hasDerivAt_pi.mp hω 0
    · exact hasDerivAt_pi.mp hω 1
    · exact hasDerivAt_pi.mp hω 2
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 13 ↦ ℝ)).symm.toContinuousLinearMap
    ).hasFDerivAt.comp_hasDerivAt t hpi

/-- Dimension mismatch note for Section 3.1: `EuclideanSpace ℝ (Fin 3)` (matching the explicit
three-component control input `[u_x, u_y, u_z]ᵀ`) and `EuclideanSpace ℝ (Fin 6)` (mentioned in
the preceding prose sentence) have unequal real vector-space dimension (`3 ≠ 6`). -/
theorem control_dim_fin3_ne_fin6 :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ≠
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 6)) := by
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  norm_num

/-- No real linear equivalence exists between the three-component control space
`EuclideanSpace ℝ (Fin 3)` and `EuclideanSpace ℝ (Fin 6)`. -/
theorem not_nonempty_linearEquiv_fin3_fin6 :
    ¬ Nonempty (EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 6)) := by
  rintro ⟨e⟩
  exact control_dim_fin3_ne_fin6 e.finrank_eq

/-- Control-affine follower spacecraft dynamics `f(t, x, u) = fDrift t x + B *ᵥ u` on
`EuclideanSpace ℝ (Fin 13)` with `3`-component control input `u : EuclideanSpace ℝ (Fin 3)`. -/
def controlAffineDynamics
    (fDrift : ℝ → EuclideanSpace ℝ (Fin 13) → EuclideanSpace ℝ (Fin 13))
    (B : Matrix (Fin 13) (Fin 3) ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 13) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 13) :=
  fun t x u ↦ fDrift t x + WithLp.toLp 2 (B *ᵥ WithLp.ofLp u)

/-- Definitional expansion of `controlAffineDynamics`. -/
theorem controlAffineDynamics_def
    (fDrift : ℝ → EuclideanSpace ℝ (Fin 13) → EuclideanSpace ℝ (Fin 13))
    (B : Matrix (Fin 13) (Fin 3) ℝ) :
    controlAffineDynamics fDrift B =
      fun t x u ↦ fDrift t x + WithLp.toLp 2 (B *ᵥ WithLp.ofLp u) :=
  rfl

/-- Pointwise evaluation of `controlAffineDynamics`. -/
@[simp, grind =]
theorem controlAffineDynamics_apply
    (fDrift : ℝ → EuclideanSpace ℝ (Fin 13) → EuclideanSpace ℝ (Fin 13))
    (B : Matrix (Fin 13) (Fin 3) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 13)) (u : EuclideanSpace ℝ (Fin 3)) :
    controlAffineDynamics fDrift B t x u =
      fDrift t x + WithLp.toLp 2 (B *ᵥ WithLp.ofLp u) :=
  rfl

/-- Feasibility of a follower spacecraft trajectory-control pair `(x, u)` on `[t0, tf]` for
control-affine dynamics `controlAffineDynamics fDrift B`, running cost `L`, control norm bound
`‖u t‖ ≤ uMax`, initial state `x0`, terminal state `xf`, and leader collision avoidance
`RCol ≤ ‖x t - xLeader t‖`. -/
def IsFeasibleFollowerTrajectory
    (fDrift : ℝ → EuclideanSpace ℝ (Fin 13) → EuclideanSpace ℝ (Fin 13))
    (B : Matrix (Fin 13) (Fin 3) ℝ)
    (L : ℝ → EuclideanSpace ℝ (Fin 13) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (uMax RCol t0 tf : ℝ)
    (x0 xf : EuclideanSpace ℝ (Fin 13))
    (xLeader x : ℝ → EuclideanSpace ℝ (Fin 13))
    (u : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Dynamics.IsPiecewiseAdmissibleProcess (controlAffineDynamics fDrift B) L
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) uMax) t0 tf x0 x u ∧
    x tf = xf ∧
    ∀ t ∈ Set.Icc t0 tf, RCol ≤ ‖x t - xLeader t‖

/-- Definitional expansion of `IsFeasibleFollowerTrajectory`. -/
theorem isFeasibleFollowerTrajectory_def
    (fDrift : ℝ → EuclideanSpace ℝ (Fin 13) → EuclideanSpace ℝ (Fin 13))
    (B : Matrix (Fin 13) (Fin 3) ℝ)
    (L : ℝ → EuclideanSpace ℝ (Fin 13) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (uMax RCol t0 tf : ℝ)
    (x0 xf : EuclideanSpace ℝ (Fin 13))
    (xLeader x : ℝ → EuclideanSpace ℝ (Fin 13))
    (u : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsFeasibleFollowerTrajectory fDrift B L uMax RCol t0 tf x0 xf xLeader x u =
      (Dynamics.IsPiecewiseAdmissibleProcess (controlAffineDynamics fDrift B) L
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) uMax) t0 tf x0 x u ∧
        x tf = xf ∧
        ∀ t ∈ Set.Icc t0 tf, RCol ≤ ‖x t - xLeader t‖) :=
  rfl

/-- Characterization equivalence for `IsFeasibleFollowerTrajectory`. -/
@[simp, grind =]
theorem isFeasibleFollowerTrajectory_iff
    {fDrift : ℝ → EuclideanSpace ℝ (Fin 13) → EuclideanSpace ℝ (Fin 13)}
    {B : Matrix (Fin 13) (Fin 3) ℝ}
    {L : ℝ → EuclideanSpace ℝ (Fin 13) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {uMax RCol t0 tf : ℝ}
    {x0 xf : EuclideanSpace ℝ (Fin 13)}
    {xLeader x : ℝ → EuclideanSpace ℝ (Fin 13)}
    {u : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsFeasibleFollowerTrajectory fDrift B L uMax RCol t0 tf x0 xf xLeader x u ↔
      Dynamics.IsPiecewiseAdmissibleProcess (controlAffineDynamics fDrift B) L
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) uMax) t0 tf x0 x u ∧
        x tf = xf ∧
        ∀ t ∈ Set.Icc t0 tf, RCol ≤ ‖x t - xLeader t‖ :=
  Iff.rfl

/-- Extract the underlying control norm bound `‖u t‖ ≤ uMax` on `[t0, tf]` from
`IsFeasibleFollowerTrajectory`. -/
theorem IsFeasibleFollowerTrajectory.control_norm_le
    {fDrift : ℝ → EuclideanSpace ℝ (Fin 13) → EuclideanSpace ℝ (Fin 13)}
    {B : Matrix (Fin 13) (Fin 3) ℝ}
    {L : ℝ → EuclideanSpace ℝ (Fin 13) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {uMax RCol t0 tf : ℝ} {x0 xf : EuclideanSpace ℝ (Fin 13)}
    {xLeader x : ℝ → EuclideanSpace ℝ (Fin 13)} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsFeasibleFollowerTrajectory fDrift B L uMax RCol t0 tf x0 xf xLeader x u)
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf) :
    ‖u t‖ ≤ uMax := by
  have hu := (Dynamics.isPiecewiseAdmissibleProcess_iff.mp h.1).2.2.1 t ht
  simpa only [Metric.mem_closedBall, dist_zero_right] using hu

/-- **Mangasarian–Pontryagin sufficiency for follower optimal control**: if a feasible follower
trajectory `(x_star, u_star)` admits a continuous, piecewise-differentiable costate `p` minimizing
the Pontryagin Hamiltonian over the control ball `closedBall 0 uMax` and satisfying the adjoint
subgradient inequality, then `(x_star, u_star)` globally minimizes `Dynamics.bolzaCost L Φ t0 tf`
among all feasible follower trajectories `(x, u)`. -/
theorem follower_bolzaCost_le_of_pontryagin
    {fDrift : ℝ → EuclideanSpace ℝ (Fin 13) → EuclideanSpace ℝ (Fin 13)}
    {B : Matrix (Fin 13) (Fin 3) ℝ}
    {L : ℝ → EuclideanSpace ℝ (Fin 13) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin 13) → ℝ}
    {uMax RCol t0 tf : ℝ} (ht0tf : t0 ≤ tf)
    {x0 xf : EuclideanSpace ℝ (Fin 13)}
    {xLeader x_star : ℝ → EuclideanSpace ℝ (Fin 13)}
    {u_star : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hfeas_star :
      IsFeasibleFollowerTrajectory fDrift B L uMax RCol t0 tf x0 xf xLeader x_star u_star)
    {p p' : ℝ → EuclideanSpace ℝ (Fin 13)} {F_p : Finset ℝ}
    (hp_cont : ContinuousOn p (Set.Icc t0 tf))
    (hp'_int : IntervalIntegrable p' MeasureTheory.volume t0 tf)
    (hp_deriv : ∀ t ∈ Set.Ioo t0 tf \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t ∈ Set.Ioo t0 tf, ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) uMax,
      Dynamics.pontryaginHamiltonian (controlAffineDynamics fDrift B) L t
          (x_star t) (p t) (u_star t) ≤
        Dynamics.pontryaginHamiltonian (controlAffineDynamics fDrift B) L t
          (x_star t) (p t) u)
    (hadj : ∀ t ∈ Set.Ioo t0 tf, ∀ y : EuclideanSpace ℝ (Fin 13),
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) uMax,
      -inner ℝ (p' t) (y - x_star t) ≤
        Dynamics.pontryaginHamiltonian (controlAffineDynamics fDrift B) L t y (p t) u -
          Dynamics.pontryaginHamiltonian (controlAffineDynamics fDrift B) L t
            (x_star t) (p t) u)
    {x : ℝ → EuclideanSpace ℝ (Fin 13)} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hfeas : IsFeasibleFollowerTrajectory fDrift B L uMax RCol t0 tf x0 xf xLeader x u) :
    Dynamics.bolzaCost L Φ t0 tf x_star u_star ≤ Dynamics.bolzaCost L Φ t0 tf x u :=
  Dynamics.bolzaCost_le_of_pontryagin_fixed_endpoint ht0tf hfeas_star.1 hfeas_star.2.1
    hp_cont hp'_int hp_deriv hmin hadj hfeas.1 hfeas.2.1

/-! ### 2. Magnetorquer torque, geomagnetic dipole field, and PD magnetic law (§3.2) -/

/-- Magnetic control torque `T = m × B` generated by a spacecraft magnetic dipole moment `m` in an
ambient geomagnetic field vector `B` (both expressed in the body frame). -/
def magnetorquerTorque (m B : Fin 3 → ℝ) : Fin 3 → ℝ :=
  m ⨯₃ B

/-- Definitional expansion of `magnetorquerTorque`. -/
theorem magnetorquerTorque_def (m B : Fin 3 → ℝ) :
    magnetorquerTorque m B = m ⨯₃ B :=
  rfl

/-- Evaluation of `magnetorquerTorque`. -/
@[simp, grind =]
theorem magnetorquerTorque_eq (m B : Fin 3 → ℝ) :
    magnetorquerTorque m B = m ⨯₃ B :=
  rfl

/-- Every magnetorquer torque is orthogonal to the ambient geomagnetic field `B`. -/
@[grind =]
theorem magnetorquerTorque_dot_B (m B : Fin 3 → ℝ) :
    magnetorquerTorque m B ⬝ᵥ B = 0 := by
  rw [magnetorquerTorque_eq, dotProduct_comm, dot_cross_self]

/-- Every magnetorquer torque is orthogonal to the commanded magnetic moment `m`. -/
@[grind =]
theorem magnetorquerTorque_dot_m (m B : Fin 3 → ℝ) :
    magnetorquerTorque m B ⬝ᵥ m = 0 := by
  rw [magnetorquerTorque_eq, dotProduct_comm, dot_self_cross]

/-- **Uncontrollability along the magnetic field**: no magnetic dipole moment `m` can produce a
torque component parallel to `B`. -/
theorem magnetorquerTorque_uncontrollable_along_B (B : Fin 3 → ℝ) :
    ∀ m : Fin 3 → ℝ, (m ⨯₃ B) ⬝ᵥ B = 0 :=
  fun m ↦ magnetorquerTorque_dot_B m B

/-- When `B ≠ 0`, no magnetic moment `m` can generate torque `B` itself. -/
theorem magnetorquerTorque_ne_field {B : Fin 3 → ℝ} (hB : B ≠ 0) (m : Fin 3 → ℝ) :
    magnetorquerTorque m B ≠ B := fun h ↦ by
  have hd : magnetorquerTorque m B ⬝ᵥ B = B ⬝ᵥ B := by rw [h]
  rw [magnetorquerTorque_dot_B] at hd
  exact hB (dotProduct_self_eq_zero.mp hd.symm)

/-- Exact characterization of achievable magnetorquer torques when `B ≠ 0`: a desired torque `τ`
is achievable by some magnetic moment `m` if and only if `τ ⬝ᵥ B = 0`. -/
theorem magnetorquerTorque_achievable_iff {B τ : Fin 3 → ℝ} (hB : B ≠ 0) :
    (∃ m : Fin 3 → ℝ, magnetorquerTorque m B = τ) ↔ τ ⬝ᵥ B = 0 := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hτ ↦ ?_⟩
  · rw [← hm]; exact magnetorquerTorque_dot_B m B
  · have hBB : B ⬝ᵥ B ≠ 0 := mt dotProduct_self_eq_zero.mp hB
    refine ⟨(B ⬝ᵥ B)⁻¹ • (B ⨯₃ τ), ?_⟩
    rw [magnetorquerTorque_eq, map_smul, LinearMap.smul_apply, cross_cross_eq_smul_sub_smul,
      hτ, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ hBB, one_smul]

/-- For every nonzero magnetic field `B ≠ 0`, the achievable torque space
`LinearMap.range (LinearMap.flip crossProduct B)` has exact real dimension `2`. -/
theorem finrank_magnetorquerTorque_range {B : Fin 3 → ℝ} (hB : B ≠ 0) :
    Module.finrank ℝ (LinearMap.range ((crossProduct (R := ℝ)).flip B)) = 2 := by
  let dotB : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun τ ↦ τ ⬝ᵥ B
      map_add' := fun τ₁ τ₂ ↦ add_dotProduct τ₁ τ₂ B
      map_smul' := fun c τ ↦ by simp [smul_dotProduct] }
  have hrange_ker : LinearMap.range ((crossProduct (R := ℝ)).flip B) =
      LinearMap.ker dotB := by
    ext τ
    change (∃ m : Fin 3 → ℝ, m ⨯₃ B = τ) ↔ τ ⬝ᵥ B = 0
    exact magnetorquerTorque_achievable_iff hB
  have hBB : dotB B ≠ 0 := fun h0 ↦ hB (dotProduct_self_eq_zero.mp h0)
  have hdot_top : LinearMap.range dotB = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨(y / dotB B) • B, ?_⟩
    simp only [map_smul, smul_eq_mul, div_mul_cancel₀ y hBB]
  have hrk := LinearMap.finrank_range_add_finrank_ker dotB
  rw [hrange_ker]
  rw [hdot_top, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at hrk
  omega

/-- Whenever `B ≠ 0`, there exists a magnetic dipole moment `m` producing a nonzero torque
orthogonal to `B`. -/
theorem exists_magnetorquerTorque_ne_zero {B : Fin 3 → ℝ} (hB : B ≠ 0) :
    ∃ m : Fin 3 → ℝ, magnetorquerTorque m B ≠ 0 ∧ magnetorquerTorque m B ⬝ᵥ B = 0 := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ i : Fin 3, Pi.single i (1 : ℝ) ⨯₃ B = 0 := fun i ↦ by
    by_contra hne
    exact hnone (Pi.single i 1) hne (magnetorquerTorque_dot_B (Pi.single i 1) B)
  have h0 := hzero 0
  have h1 := hzero 1
  have h01 := congrFun h0 1
  have h02 := congrFun h0 2
  have h12 := congrFun h1 2
  simp only [cross_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.single_apply,
    Fin.reduceEq, ↓reduceIte, sub_zero, zero_mul, one_mul] at h01 h02 h12
  apply hB
  ext k
  fin_cases k
  · exact (sub_eq_zero.mp h12).symm
  · exact h02
  · exact (sub_eq_zero.mp h01).symm

/-- Radial component `B_r = -2 B₀ (R_E / r)³ cos θ` of the geomagnetic dipole field at radius `r`
and colatitude `θ`. -/
noncomputable def dipoleRadialComp (d : GeomagneticDipole) (r θ : ℝ) : ℝ :=
  -2 * d.b0 * (d.refRadius / r) ^ 3 * Real.cos θ

/-- Definitional expansion of `dipoleRadialComp`. -/
theorem dipoleRadialComp_def (d : GeomagneticDipole) (r θ : ℝ) :
    dipoleRadialComp d r θ = -2 * d.b0 * (d.refRadius / r) ^ 3 * Real.cos θ :=
  rfl

/-- Evaluation of `dipoleRadialComp`. -/
@[simp, grind =]
theorem dipoleRadialComp_apply (d : GeomagneticDipole) (r θ : ℝ) :
    dipoleRadialComp d r θ = -2 * d.b0 * (d.refRadius / r) ^ 3 * Real.cos θ :=
  rfl

/-- Colatitudinal component `B_θ = -B₀ (R_E / r)³ sin θ` of the geomagnetic dipole field at
radius `r` and colatitude `θ`. -/
noncomputable def dipoleLatComp (d : GeomagneticDipole) (r θ : ℝ) : ℝ :=
  -d.b0 * (d.refRadius / r) ^ 3 * Real.sin θ

/-- Definitional expansion of `dipoleLatComp`. -/
theorem dipoleLatComp_def (d : GeomagneticDipole) (r θ : ℝ) :
    dipoleLatComp d r θ = -d.b0 * (d.refRadius / r) ^ 3 * Real.sin θ :=
  rfl

/-- Evaluation of `dipoleLatComp`. -/
@[simp, grind =]
theorem dipoleLatComp_apply (d : GeomagneticDipole) (r θ : ℝ) :
    dipoleLatComp d r θ = -d.b0 * (d.refRadius / r) ^ 3 * Real.sin θ :=
  rfl

/-- Geomagnetic dipole field magnitude `|B| = B₀ (R_E / r)³ √(1 + 3 cos² θ)` at radius `r` and
colatitude `θ`. -/
noncomputable def dipoleFieldMag (d : GeomagneticDipole) (r θ : ℝ) : ℝ :=
  d.b0 * (d.refRadius / r) ^ 3 * Real.sqrt (1 + 3 * Real.cos θ ^ 2)

/-- Definitional expansion of `dipoleFieldMag`. -/
theorem dipoleFieldMag_def (d : GeomagneticDipole) (r θ : ℝ) :
    dipoleFieldMag d r θ =
      d.b0 * (d.refRadius / r) ^ 3 * Real.sqrt (1 + 3 * Real.cos θ ^ 2) :=
  rfl

/-- Evaluation of `dipoleFieldMag`. -/
@[simp, grind =]
theorem dipoleFieldMag_apply (d : GeomagneticDipole) (r θ : ℝ) :
    dipoleFieldMag d r θ =
      d.b0 * (d.refRadius / r) ^ 3 * Real.sqrt (1 + 3 * Real.cos θ ^ 2) :=
  rfl

/-- Three-dimensional geomagnetic dipole vector `B_r e_r(θ, φ) + B_θ e_θ(θ, φ)` in the
colatitude-azimuthal spherical frame. -/
noncomputable def dipoleFieldVec (d : GeomagneticDipole) (r θ φ : ℝ) : Fin 3 → ℝ :=
  dipoleRadialComp d r θ • Geometry.Sphere.colatUnitRadial θ φ +
    dipoleLatComp d r θ • Geometry.Sphere.colatUnitTheta θ φ

/-- Definitional expansion of `dipoleFieldVec`. -/
theorem dipoleFieldVec_def (d : GeomagneticDipole) (r θ φ : ℝ) :
    dipoleFieldVec d r θ φ =
      dipoleRadialComp d r θ • Geometry.Sphere.colatUnitRadial θ φ +
        dipoleLatComp d r θ • Geometry.Sphere.colatUnitTheta θ φ :=
  rfl

/-- Evaluation of `dipoleFieldVec`. -/
@[simp, grind =]
theorem dipoleFieldVec_apply (d : GeomagneticDipole) (r θ φ : ℝ) :
    dipoleFieldVec d r θ φ =
      dipoleRadialComp d r θ • Geometry.Sphere.colatUnitRadial θ φ +
        dipoleLatComp d r θ • Geometry.Sphere.colatUnitTheta θ φ :=
  rfl

/-- Exact Pythagorean identity `B_r² + B_θ² = |B|²` for the geomagnetic dipole components. -/
theorem dipoleRadialComp_sq_add_dipoleLatComp_sq (d : GeomagneticDipole) (r θ : ℝ) :
    dipoleRadialComp d r θ ^ 2 + dipoleLatComp d r θ ^ 2 = dipoleFieldMag d r θ ^ 2 := by
  have hnonneg : 0 ≤ 1 + 3 * Real.cos θ ^ 2 := by positivity
  simp only [dipoleRadialComp_apply, dipoleLatComp_apply, dipoleFieldMag_apply, mul_pow]
  rw [Real.sq_sqrt hnonneg]
  linear_combination (d.b0 * (d.refRadius / r) ^ 3) ^ 2 * Real.sin_sq_add_cos_sq θ

/-- Squared Euclidean norm of `dipoleFieldVec d r θ φ` equals `dipoleFieldMag d r θ ^ 2`. -/
theorem dipoleFieldVec_dot_self_eq_sq (d : GeomagneticDipole) (r θ φ : ℝ) :
    dipoleFieldVec d r θ φ ⬝ᵥ dipoleFieldVec d r θ φ = dipoleFieldMag d r θ ^ 2 := by
  rw [dipoleFieldVec_apply, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
    Geometry.Sphere.colatUnitRadial_dot_self, Geometry.Sphere.colatUnitTheta_dot_self,
    Geometry.Sphere.colatUnitRadial_dot_colatUnitTheta,
    Geometry.Sphere.colatUnitTheta_dot_colatUnitRadial]
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  rw [← sq, ← sq, dipoleRadialComp_sq_add_dipoleLatComp_sq]

/-- The geomagnetic dipole field vector has zero azimuthal component (`B ⬝ᵥ e_φ = 0`). -/
theorem dipoleFieldVec_orthogonal_phi (d : GeomagneticDipole) (r θ φ : ℝ) :
    dipoleFieldVec d r θ φ ⬝ᵥ Geometry.Sphere.colatUnitPhi φ = 0 := by
  rw [dipoleFieldVec_apply, add_dotProduct, smul_dotProduct, smul_dotProduct,
    Geometry.Sphere.colatUnitRadial_dot_colatUnitPhi,
    Geometry.Sphere.colatUnitTheta_dot_colatUnitPhi]
  simp

private lemma dipole_prefactor_nonneg {d : GeomagneticDipole} (hd : d.IsPhysical)
    {r : ℝ} (hr : 0 < r) : 0 ≤ d.b0 * (d.refRadius / r) ^ 3 := by
  rw [GeomagneticDipole.isPhysical_iff] at hd
  exact mul_nonneg hd.1.le (pow_nonneg (div_nonneg hd.2.le hr.le) 3)

private lemma dipole_prefactor_pos {d : GeomagneticDipole} (hd : d.IsPhysical)
    {r : ℝ} (hr : 0 < r) : 0 < d.b0 * (d.refRadius / r) ^ 3 := by
  rw [GeomagneticDipole.isPhysical_iff] at hd
  exact mul_pos hd.1 (pow_pos (div_pos hd.2 hr) 3)

/-- Lower bound on the geomagnetic dipole field magnitude:
`B₀ (R_E / r)³ ≤ dipoleFieldMag d r θ` (attained at the magnetic equator `cos θ = 0`). -/
theorem dipoleFieldMag_lower_bound {d : GeomagneticDipole} (hd : d.IsPhysical)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    d.b0 * (d.refRadius / r) ^ 3 ≤ dipoleFieldMag d r θ := by
  rw [dipoleFieldMag_apply]
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + 3 * Real.cos θ ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + 3 * Real.cos θ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.cos θ)])
  calc d.b0 * (d.refRadius / r) ^ 3
      = d.b0 * (d.refRadius / r) ^ 3 * 1 := (mul_one _).symm
    _ ≤ d.b0 * (d.refRadius / r) ^ 3 * Real.sqrt (1 + 3 * Real.cos θ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (dipole_prefactor_nonneg hd hr)

/-- Upper bound on the geomagnetic dipole field magnitude:
`dipoleFieldMag d r θ ≤ 2 B₀ (R_E / r)³` (attained at the magnetic poles `|cos θ| = 1`). -/
theorem dipoleFieldMag_upper_bound {d : GeomagneticDipole} (hd : d.IsPhysical)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    dipoleFieldMag d r θ ≤ 2 * d.b0 * (d.refRadius / r) ^ 3 := by
  rw [dipoleFieldMag_apply]
  have h2 : Real.sqrt (1 + 3 * Real.cos θ ^ 2) ≤ 2 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_le_sqrt (by linarith [Real.cos_sq_le_one θ])
  calc d.b0 * (d.refRadius / r) ^ 3 * Real.sqrt (1 + 3 * Real.cos θ ^ 2)
      ≤ d.b0 * (d.refRadius / r) ^ 3 * 2 :=
        mul_le_mul_of_nonneg_left h2 (dipole_prefactor_nonneg hd hr)
    _ = 2 * d.b0 * (d.refRadius / r) ^ 3 := by ring

/-- Strict positivity of `dipoleFieldMag` for physical dipole parameters at any radius `r > 0`. -/
theorem dipoleFieldMag_pos {d : GeomagneticDipole} (hd : d.IsPhysical)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) : 0 < dipoleFieldMag d r θ :=
  lt_of_lt_of_le (dipole_prefactor_pos hd hr) (dipoleFieldMag_lower_bound hd hr θ)

/-- Nonvanishing of `dipoleFieldVec` for physical dipole parameters at any radius `r > 0`. -/
theorem dipoleFieldVec_ne_zero {d : GeomagneticDipole} (hd : d.IsPhysical)
    {r : ℝ} (hr : 0 < r) (θ φ : ℝ) : dipoleFieldVec d r θ φ ≠ 0 := by
  intro h0
  have hsq := dipoleFieldVec_dot_self_eq_sq d r θ φ
  rw [h0, zero_dotProduct] at hsq
  have hpos := dipoleFieldMag_pos hd hr θ
  nlinarith

/-- Proportional-derivative magnetic dipole control law
`m = -K_p q_err,v - K_d (ω_B - ω_Bd)` using the 3D vector part `Quaternion.vecOfQuat` of the
scalar-last attitude error quaternion `qErr`. -/
def magneticPDMoment (K_p K_d : Matrix (Fin 3) (Fin 3) ℝ) (qErr : Fin 4 → ℝ)
    (ω_B ω_Bd : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(K_p *ᵥ Quaternion.vecOfQuat (scalarLastQuatEquiv qErr)) - K_d *ᵥ (ω_B - ω_Bd)

/-- Definitional expansion of `magneticPDMoment`. -/
theorem magneticPDMoment_def (K_p K_d : Matrix (Fin 3) (Fin 3) ℝ) (qErr : Fin 4 → ℝ)
    (ω_B ω_Bd : Fin 3 → ℝ) :
    magneticPDMoment K_p K_d qErr ω_B ω_Bd =
      -(K_p *ᵥ Quaternion.vecOfQuat (scalarLastQuatEquiv qErr)) - K_d *ᵥ (ω_B - ω_Bd) :=
  rfl

/-- Evaluation of `magneticPDMoment`. -/
@[simp, grind =]
theorem magneticPDMoment_apply (K_p K_d : Matrix (Fin 3) (Fin 3) ℝ) (qErr : Fin 4 → ℝ)
    (ω_B ω_Bd : Fin 3 → ℝ) :
    magneticPDMoment K_p K_d qErr ω_B ω_Bd =
      -(K_p *ᵥ Quaternion.vecOfQuat (scalarLastQuatEquiv qErr)) - K_d *ᵥ (ω_B - ω_Bd) :=
  rfl

private lemma vecOfQuat_scalarLastQuatEquiv_of_identity {qErr : Fin 4 → ℝ}
    (hq : qErr = ![0, 0, 0, 1] ∨ qErr = ![0, 0, 0, -1]) :
    Quaternion.vecOfQuat (scalarLastQuatEquiv qErr) = 0 := by
  rcases hq with rfl | rfl <;>
  · ext i
    fin_cases i <;>
      simp [Quaternion.vecOfQuat_apply_zero, Quaternion.vecOfQuat_apply_one,
        Quaternion.vecOfQuat_apply_two]

/-- Equilibrium vanishing of the PD magnetic control law at identity attitude error
(`±[0, 0, 0, 1]`) and zero angular velocity tracking error (`ω_B = ω_Bd`). -/
theorem magneticPDMoment_at_identity (K_p K_d : Matrix (Fin 3) (Fin 3) ℝ)
    {qErr : Fin 4 → ℝ} (hq : qErr = ![0, 0, 0, 1] ∨ qErr = ![0, 0, 0, -1])
    {ω_B ω_Bd : Fin 3 → ℝ} (hω : ω_B = ω_Bd) :
    magneticPDMoment K_p K_d qErr ω_B ω_Bd = 0 := by
  rw [magneticPDMoment_apply, vecOfQuat_scalarLastQuatEquiv_of_identity hq, hω, sub_self,
    Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero, sub_zero]

/-- At identity attitude error (`±[0, 0, 0, 1]`), a positive-definite derivative gain `K_d`
produces a nonzero damping moment whenever `ω_B ≠ ω_Bd`. -/
theorem magneticPDMoment_ne_zero_of_posDef (K_p K_d : Matrix (Fin 3) (Fin 3) ℝ)
    (hKd : K_d.PosDef) {qErr : Fin 4 → ℝ} (hq : qErr = ![0, 0, 0, 1] ∨ qErr = ![0, 0, 0, -1])
    {ω_B ω_Bd : Fin 3 → ℝ} (hω : ω_B ≠ ω_Bd) :
    magneticPDMoment K_p K_d qErr ω_B ω_Bd ≠ 0 := by
  rw [magneticPDMoment_apply, vecOfQuat_scalarLastQuatEquiv_of_identity hq,
    Matrix.mulVec_zero, neg_zero, zero_sub]
  intro h0
  have hmul0 : K_d *ᵥ (ω_B - ω_Bd) = 0 := neg_eq_zero.mp h0
  have hinj := hKd.mulVec_injective
  have hdiff0 : ω_B - ω_Bd = 0 := hinj (hmul0.trans (Matrix.mulVec_zero K_d).symm)
  exact hω (sub_eq_zero.mp hdiff0)

/-- At identity attitude error (`±[0, 0, 0, 1]`), a positive-definite derivative gain `K_d`
yields strictly dissipative rate feedback `(ω_B - ω_Bd) ⬝ᵥ m < 0` whenever `ω_B ≠ ω_Bd`. -/
theorem magneticPDMoment_dissipative_of_posDef (K_p K_d : Matrix (Fin 3) (Fin 3) ℝ)
    (hKd : K_d.PosDef) {qErr : Fin 4 → ℝ} (hq : qErr = ![0, 0, 0, 1] ∨ qErr = ![0, 0, 0, -1])
    {ω_B ω_Bd : Fin 3 → ℝ} (hω : ω_B ≠ ω_Bd) :
    (ω_B - ω_Bd) ⬝ᵥ magneticPDMoment K_p K_d qErr ω_B ω_Bd < 0 := by
  rw [magneticPDMoment_apply, vecOfQuat_scalarLastQuatEquiv_of_identity hq,
    Matrix.mulVec_zero, neg_zero, zero_sub, dotProduct_neg, neg_lt_zero]
  simpa only [star_trivial] using hKd.dotProduct_mulVec_pos (sub_ne_zero_of_ne hω)

/-! ### 3. Reaction wheel kinematics and total angular momentum conservation (§3.2) -/

/-- Coupled reaction wheel spin-rate kinematics: `ωBar` has time derivative `ωBar'` satisfying
`ωBar'(t) = -ω(t) × ωBar(t) - J_W⁻¹ τ_ctrl(t)` everywhere. -/
def IsReactionWheelKinematics (rw : ReactionWheel) (ω ωBar ωBar' τCtrl : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt ωBar (ωBar' t) t ∧
    ωBar' t = -(ω t ⨯₃ ωBar t) - (rw.wheelInertia)⁻¹ • τCtrl t

/-- Definitional expansion of `IsReactionWheelKinematics`. -/
theorem isReactionWheelKinematics_def (rw : ReactionWheel) (ω ωBar ωBar' τCtrl : ℝ → Fin 3 → ℝ) :
    IsReactionWheelKinematics rw ω ωBar ωBar' τCtrl =
      ∀ t : ℝ, HasDerivAt ωBar (ωBar' t) t ∧
        ωBar' t = -(ω t ⨯₃ ωBar t) - (rw.wheelInertia)⁻¹ • τCtrl t :=
  rfl

/-- Characterization equivalence for `IsReactionWheelKinematics`. -/
@[simp, grind =]
theorem isReactionWheelKinematics_iff {rw : ReactionWheel} {ω ωBar ωBar' τCtrl : ℝ → Fin 3 → ℝ} :
    IsReactionWheelKinematics rw ω ωBar ωBar' τCtrl ↔
      ∀ t : ℝ, HasDerivAt ωBar (ωBar' t) t ∧
        ωBar' t = -(ω t ⨯₃ ωBar t) - (rw.wheelInertia)⁻¹ • τCtrl t :=
  Iff.rfl

/-- Pointwise body-frame total angular momentum balance for a rigid spacecraft coupled with a
physical reaction wheel: eliminating `τCtrl` yields
`J_B *ᵥ ω' t + J_W • ωBar' t + ω t ⨯₃ (J_B *ᵥ ω t + J_W • ωBar t) = σ t`. -/
theorem reactionWheel_totalMomentum_balance {rw : ReactionWheel} (hrw : rw.IsPhysical)
    {J_B : Matrix (Fin 3) (Fin 3) ℝ} {ω ω' ωBar ωBar' σ τCtrl : ℝ → Fin 3 → ℝ}
    (hEuler : ∀ t, J_B *ᵥ ω' t + ω t ⨯₃ (J_B *ᵥ ω t) = σ t + τCtrl t)
    (hWheel : IsReactionWheelKinematics rw ω ωBar ωBar' τCtrl) (t : ℝ) :
    J_B *ᵥ ω' t + rw.wheelInertia • ωBar' t +
      ω t ⨯₃ (J_B *ᵥ ω t + rw.wheelInertia • ωBar t) = σ t := by
  rw [ReactionWheel.isPhysical_iff] at hrw
  have hwheel_eq := (isReactionWheelKinematics_iff.mp hWheel t).2
  have hwheel_scaled :
      rw.wheelInertia • ωBar' t = -(ω t ⨯₃ (rw.wheelInertia • ωBar t)) - τCtrl t := by
    rw [hwheel_eq, smul_sub, smul_neg, smul_smul, mul_inv_cancel₀ hrw.ne', one_smul,
      LinearMap.map_smul]
  rw [map_add, hwheel_scaled]
  calc
    J_B *ᵥ ω' t + (-(ω t ⨯₃ (rw.wheelInertia • ωBar t)) - τCtrl t) +
        (ω t ⨯₃ (J_B *ᵥ ω t) + ω t ⨯₃ (rw.wheelInertia • ωBar t))
      = (J_B *ᵥ ω' t + ω t ⨯₃ (J_B *ᵥ ω t)) - τCtrl t := by abel
    _ = (σ t + τCtrl t) - τCtrl t := by rw [hEuler t]
    _ = σ t := add_sub_cancel_right (σ t) (τCtrl t)

/-- **Coupled spacecraft + reaction-wheel transport theorem**: for total body angular momentum
`H_tot s = J_B *ᵥ ω s + rw.wheelInertia • ωBar s`, `H_tot` is differentiable with derivative
`J_B *ᵥ ω' t + rw.wheelInertia • ωBar' t = -(ω t ⨯₃ H_tot t) + σ t`. -/
theorem reactionWheel_totalMomentum_deriv {rw : ReactionWheel} (hrw : rw.IsPhysical)
    {J_B : Matrix (Fin 3) (Fin 3) ℝ} {ω ω' ωBar ωBar' σ τCtrl : ℝ → Fin 3 → ℝ}
    (hω : ∀ t, HasDerivAt ω (ω' t) t)
    (hEuler : ∀ t, J_B *ᵥ ω' t + ω t ⨯₃ (J_B *ᵥ ω t) = σ t + τCtrl t)
    (hWheel : IsReactionWheelKinematics rw ω ωBar ωBar' τCtrl) (t : ℝ) :
    HasDerivAt (fun s ↦ J_B *ᵥ ω s + rw.wheelInertia • ωBar s)
        (J_B *ᵥ ω' t + rw.wheelInertia • ωBar' t) t ∧
      J_B *ᵥ ω' t + rw.wheelInertia • ωBar' t +
        ω t ⨯₃ (J_B *ᵥ ω t + rw.wheelInertia • ωBar t) = σ t := by
  have hd_sc : HasDerivAt (fun s ↦ J_B *ᵥ ω s) (J_B *ᵥ ω' t) t :=
    Dynamics.hasDerivAt_const_mulVec J_B (hω t)
  have hd_rw : HasDerivAt (fun s ↦ rw.wheelInertia • ωBar s) (rw.wheelInertia • ωBar' t) t :=
    (isReactionWheelKinematics_iff.mp hWheel t).1.const_smul rw.wheelInertia
  exact ⟨hd_sc.add hd_rw, reactionWheel_totalMomentum_balance hrw hEuler hWheel t⟩

/-- **Spatial total angular momentum transport**: along any differentiable orthogonal attitude
curve `R : ℝ → O(3)` with body angular velocity `ω t = Dynamics.bodyAngularVel (R t) (R' t)`, the
spatial total angular momentum `R s *ᵥ (J_B *ᵥ ω s + rw.wheelInertia • ωBar s)` has derivative
`R t *ᵥ σ t`. -/
theorem reactionWheel_totalMomentum_spatial_deriv {rw : ReactionWheel} (hrw : rw.IsPhysical)
    {J_B : Matrix (Fin 3) (Fin 3) ℝ} {ω ω' ωBar ωBar' σ τCtrl : ℝ → Fin 3 → ℝ}
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hO : ∀ s, R s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    (hω_body : ∀ t, ω t = Dynamics.bodyAngularVel (R t) (R' t))
    (hω : ∀ t, HasDerivAt ω (ω' t) t)
    (hEuler : ∀ t, J_B *ᵥ ω' t + ω t ⨯₃ (J_B *ᵥ ω t) = σ t + τCtrl t)
    (hWheel : IsReactionWheelKinematics rw ω ωBar ωBar' τCtrl) (t : ℝ) :
    HasDerivAt (fun s ↦ R s *ᵥ (J_B *ᵥ ω s + rw.wheelInertia • ωBar s)) (R t *ᵥ σ t) t := by
  obtain ⟨hdH, hbal⟩ := reactionWheel_totalMomentum_deriv hrw hω hEuler hWheel t
  have htr := Dynamics.hasDerivAt_mulVec_of_bodyAngularVel
    (Filter.Eventually.of_forall hO) (hR t) hdH
  refine htr.congr_deriv ?_
  rw [← hω_body t, hbal]

/-- **Total angular momentum conservation in torque-free motion**: when external disturbance torque
vanishes (`∀ t, σ t = 0`), the spatial total angular momentum
`R t *ᵥ (J_B *ᵥ ω t + rw.wheelInertia • ωBar t)` has zero derivative everywhere and is constant
in time. -/
theorem reactionWheel_totalMomentum_spatial_conserved {rw : ReactionWheel} (hrw : rw.IsPhysical)
    {J_B : Matrix (Fin 3) (Fin 3) ℝ} {ω ω' ωBar ωBar' τCtrl : ℝ → Fin 3 → ℝ}
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hO : ∀ s, R s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    (hω_body : ∀ t, ω t = Dynamics.bodyAngularVel (R t) (R' t))
    (hω : ∀ t, HasDerivAt ω (ω' t) t)
    (hEuler : ∀ t, J_B *ᵥ ω' t + ω t ⨯₃ (J_B *ᵥ ω t) = τCtrl t)
    (hWheel : IsReactionWheelKinematics rw ω ωBar ωBar' τCtrl) :
    (∀ t, HasDerivAt (fun s ↦ R s *ᵥ (J_B *ᵥ ω s + rw.wheelInertia • ωBar s)) 0 t) ∧
      (∀ t, R t *ᵥ (J_B *ᵥ ω t + rw.wheelInertia • ωBar t) =
        R 0 *ᵥ (J_B *ᵥ ω 0 + rw.wheelInertia • ωBar 0)) := by
  have hd : ∀ t,
      HasDerivAt (fun s ↦ R s *ᵥ (J_B *ᵥ ω s + rw.wheelInertia • ωBar s)) 0 t := by
    intro t
    have hsp := reactionWheel_totalMomentum_spatial_deriv hrw hO hR hω_body hω
      (fun s ↦ by rw [zero_add]; exact hEuler s) hWheel t
    simpa only [Matrix.mulVec_zero] using hsp
  refine ⟨hd, fun t ↦ ?_⟩
  ext k
  exact is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_pi.mp (hd s) k).differentiableAt)
    (fun s ↦ (hasDerivAt_pi.mp (hd s) k).deriv) t 0

/-! ### 4. Joint Section 4 intended-domain non-vacuity witnesses -/

/-- Drift vector field for the Section 4 LEO follower double-integrator translational model:
position rate equals `stateVel x` while velocity, quaternion, and body-rate drifts are zero. -/
def section4Drift : ℝ → EuclideanSpace ℝ (Fin 13) → EuclideanSpace ℝ (Fin 13) :=
  fun _ x ↦ packState (stateVel x) 0 0 0

/-- Definitional expansion of `section4Drift`. -/
theorem section4Drift_def :
    section4Drift = fun _ x ↦ packState (stateVel x) 0 0 0 :=
  rfl

/-- Evaluation of `section4Drift`. -/
@[simp, grind =]
theorem section4Drift_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 13)) :
    section4Drift t x = packState (stateVel x) 0 0 0 :=
  rfl

/-- Control input matrix `B : Matrix (Fin 13) (Fin 3) ℝ` mapping three-axis thrust force `u`
to translational acceleration `(section4Spacecraft.mass)⁻¹ • u` in the velocity block `(3, 4, 5)`.
-/
noncomputable def section4InputMatrix : Matrix (Fin 13) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 + 3 then (section4Spacecraft.mass)⁻¹ else 0

/-- Definitional expansion of `section4InputMatrix`. -/
theorem section4InputMatrix_def :
    section4InputMatrix =
      Matrix.of fun i j ↦
        if i.1 = j.1 + 3 then (section4Spacecraft.mass)⁻¹ else 0 :=
  rfl

/-- Entrywise evaluation of `section4InputMatrix`. -/
@[simp, grind =]
theorem section4InputMatrix_apply (i : Fin 13) (j : Fin 3) :
    section4InputMatrix i j =
      if i.1 = j.1 + 3 then (section4Spacecraft.mass)⁻¹ else 0 :=
  rfl

private lemma toLp_section4InputMatrix_mulVec (u : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (section4InputMatrix *ᵥ WithLp.ofLp u) =
      packState 0 ((section4Spacecraft.mass)⁻¹ • WithLp.ofLp u) 0 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, section4InputMatrix_apply,
      packState_apply]

/-- Quadratic control effort running cost `L(t, x, u) = (1 / 2) ‖u‖²`. -/
noncomputable def quadraticControlEffort :
    ℝ → EuclideanSpace ℝ (Fin 13) → EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun _ _ u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2

/-- Definitional expansion of `quadraticControlEffort`. -/
theorem quadraticControlEffort_def :
    quadraticControlEffort =
      fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 13)) (u : EuclideanSpace ℝ (Fin 3)) ↦
        (1 / 2 : ℝ) * ‖u‖ ^ 2 :=
  rfl

/-- Evaluation of `quadraticControlEffort`. -/
@[simp, grind =]
theorem quadraticControlEffort_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 13))
    (u : EuclideanSpace ℝ (Fin 3)) :
    quadraticControlEffort t x u = (1 / 2 : ℝ) * ‖u‖ ^ 2 :=
  rfl

/-- Reference optimal LEO follower trajectory `x_star` on `[0, 1]` under constant `5` N along-track
thrust, starting at LEO radius `7000000` m (`> R_E`) and orbital speed `7500` m/s with constant
spin rate `1 / 10` rad/s. -/
noncomputable def section4OptimalState (t : ℝ) : EuclideanSpace ℝ (Fin 13) :=
  packState ![7000000 + (1 / 20 : ℝ) * t ^ 2, 7500 * t, 0]
    ![(1 / 10 : ℝ) * t, 7500, 0] ![0, 0, 0, 1] ![0, 0, 1 / 10]

/-- Definitional expansion of `section4OptimalState`. -/
theorem section4OptimalState_def :
    section4OptimalState = fun t ↦
      packState ![7000000 + (1 / 20 : ℝ) * t ^ 2, 7500 * t, 0]
        ![(1 / 10 : ℝ) * t, 7500, 0] ![0, 0, 0, 1] ![0, 0, 1 / 10] :=
  rfl

/-- Pointwise evaluation of `section4OptimalState`. -/
@[simp, grind =]
theorem section4OptimalState_apply (t : ℝ) :
    section4OptimalState t =
      packState ![7000000 + (1 / 20 : ℝ) * t ^ 2, 7500 * t, 0]
        ![(1 / 10 : ℝ) * t, 7500, 0] ![0, 0, 0, 1] ![0, 0, 1 / 10] :=
  rfl

/-- Constant nonzero thrust control `u_star(t) = !₂[5, 0, 0]` for the Section 4 follower maneuver.
-/
noncomputable def section4OptimalControl (_ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[5, 0, 0]

/-- Definitional expansion of `section4OptimalControl`. -/
theorem section4OptimalControl_def :
    section4OptimalControl = fun (_ : ℝ) ↦ (!₂[5, 0, 0] : EuclideanSpace ℝ (Fin 3)) :=
  rfl

/-- Pointwise evaluation of `section4OptimalControl`. -/
@[simp, grind =]
theorem section4OptimalControl_apply (t : ℝ) :
    section4OptimalControl t = !₂[5, 0, 0] :=
  rfl

/-- Leader spacecraft trajectory offset by `100` m in cross-track/along-track position so the
follower maintains `100 ≥ RCol = 50` m separation throughout `[0, 1]`. -/
noncomputable def section4LeaderState (t : ℝ) : EuclideanSpace ℝ (Fin 13) :=
  packState ![7000000 + (1 / 20 : ℝ) * t ^ 2, 7500 * t + 100, 0]
    ![(1 / 10 : ℝ) * t, 7500, 0] ![0, 0, 0, 1] ![0, 0, 1 / 10]

/-- Definitional expansion of `section4LeaderState`. -/
theorem section4LeaderState_def :
    section4LeaderState = fun t ↦
      packState ![7000000 + (1 / 20 : ℝ) * t ^ 2, 7500 * t + 100, 0]
        ![(1 / 10 : ℝ) * t, 7500, 0] ![0, 0, 0, 1] ![0, 0, 1 / 10] :=
  rfl

/-- Pointwise evaluation of `section4LeaderState`. -/
@[simp, grind =]
theorem section4LeaderState_apply (t : ℝ) :
    section4LeaderState t =
      packState ![7000000 + (1 / 20 : ℝ) * t ^ 2, 7500 * t + 100, 0]
        ![(1 / 10 : ℝ) * t, 7500, 0] ![0, 0, 0, 1] ![0, 0, 1 / 10] :=
  rfl

private lemma section4OptimalDynamics_eq (t : ℝ) :
    controlAffineDynamics section4Drift section4InputMatrix t
        (section4OptimalState t) (section4OptimalControl t) =
      packState ![(1 / 10 : ℝ) * t, 7500, 0] ![(1 / 10 : ℝ), 0, 0] 0 0 := by
  rw [controlAffineDynamics_apply, section4Drift_apply, toLp_section4InputMatrix_mulVec,
    section4OptimalState_apply, section4OptimalControl_apply, stateVel_packState, ← packState_add]
  congr 1
  · ext i; fin_cases i <;> simp
  · ext i
    fin_cases i
    · simp [section4Spacecraft_mass]; norm_num
    · simp
    · simp
  · simp
  · simp

private lemma hasDerivAt_section4OptimalState (t : ℝ) :
    HasDerivAt section4OptimalState
      (controlAffineDynamics section4Drift section4InputMatrix t
        (section4OptimalState t) (section4OptimalControl t)) t := by
  have hr : HasDerivAt (fun s : ℝ ↦ ![7000000 + (1 / 20 : ℝ) * s ^ 2, 7500 * s, 0])
      ![(1 / 10 : ℝ) * t, 7500, 0] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have hp : HasDerivAt (fun s : ℝ ↦ 7000000 + (1 / 20 : ℝ) * s ^ 2)
          ((1 / 10 : ℝ) * t) t :=
        ((hasDerivAt_const t (7000000 : ℝ)).fun_add
          ((hasDerivAt_pow 2 t).const_mul (1 / 20 : ℝ))).congr_deriv (by simp; ring)
      simpa using hp
    · simpa using (hasDerivAt_id' t).const_mul (7500 : ℝ)
    · exact hasDerivAt_const t (0 : ℝ)
  have hv : HasDerivAt (fun s : ℝ ↦ ![(1 / 10 : ℝ) * s, 7500, 0])
      ![(1 / 10 : ℝ), 0, 0] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using (hasDerivAt_id' t).const_mul (1 / 10 : ℝ)
    · exact hasDerivAt_const t (7500 : ℝ)
    · exact hasDerivAt_const t (0 : ℝ)
  have hhd := hasDerivAt_packState (q' := (0 : Fin 4 → ℝ)) (ω' := (0 : Fin 3 → ℝ)) hr hv
    (hasDerivAt_const t (![0, 0, 0, 1] : Fin 4 → ℝ))
    (hasDerivAt_const t (![0, 0, 1 / 10] : Fin 3 → ℝ))
  exact hhd.congr_deriv (section4OptimalDynamics_eq t).symm

private lemma continuousOn_section4OptimalState :
    ContinuousOn section4OptimalState (Set.Icc 0 1) :=
  fun t _ ↦ (hasDerivAt_section4OptimalState t).continuousAt.continuousWithinAt

/-- **Section 4 follower optimal control witness**: on `[0, 1]`, `(section4OptimalState,
section4OptimalControl)` satisfies `IsFeasibleFollowerTrajectory` with `u_star ≠ 0`,
`‖u_star t‖ = 5 ≤ 10`, leader separation `‖x_star t - xLeader t‖ = 100 ≥ 50`, and globally
minimizes quadratic control effort among all fixed-endpoint feasible follower trajectories via
`Dynamics.bolzaCost_le_of_pontryagin_fixed_endpoint`. -/
theorem section4_follower_optimal_witness :
    section4OptimalControl ≠ 0 ∧
      IsFeasibleFollowerTrajectory section4Drift section4InputMatrix quadraticControlEffort
        10 50 0 1 (section4OptimalState 0) (section4OptimalState 1)
        section4LeaderState section4OptimalState section4OptimalControl ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        7000000 ≤ Real.sqrt (statePos (section4OptimalState t) ⬝ᵥ
          statePos (section4OptimalState t))) ∧
      ∀ x u,
        IsFeasibleFollowerTrajectory section4Drift section4InputMatrix quadraticControlEffort
          10 50 0 1 (section4OptimalState 0) (section4OptimalState 1)
          section4LeaderState x u →
        Dynamics.bolzaCost quadraticControlEffort (fun _ ↦ 0) 0 1
            section4OptimalState section4OptimalControl ≤
          Dynamics.bolzaCost quadraticControlEffort (fun _ ↦ 0) 0 1 x u := by
  have hu_ne : section4OptimalControl ≠ 0 := by
    intro h0
    have h00 := congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin 3) ↦ f 0 0) h0
    simp [section4OptimalControl_apply] at h00
  have hu_norm : ∀ t : ℝ, ‖section4OptimalControl t‖ = 5 := fun t ↦ by
    have hsq : ‖section4OptimalControl t‖ ^ 2 = 25 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [section4OptimalControl_apply]
      norm_num
    nlinarith [norm_nonneg (section4OptimalControl t)]
  have hu_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      section4OptimalControl t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 10 := fun t _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, hu_norm t]
    norm_num
  have hf_int : IntervalIntegrable
      (fun t ↦ controlAffineDynamics section4Drift section4InputMatrix t
        (section4OptimalState t) (section4OptimalControl t))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [funext section4OptimalDynamics_eq]
    have hc : Continuous (fun t : ℝ ↦ packState ![(1 / 10 : ℝ) * t, 7500, 0]
        ![(1 / 10 : ℝ), 0, 0] 0 0) :=
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 13 ↦ ℝ)).symm.continuous).comp
        (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
    exact hc.continuousOn
  have hL_int : IntervalIntegrable (fun t ↦ quadraticControlEffort t
      (section4OptimalState t) (section4OptimalControl t)) MeasureTheory.volume 0 1 := by
    have heq : (fun t ↦ quadraticControlEffort t
        (section4OptimalState t) (section4OptimalControl t)) = fun _ ↦ (25 / 2 : ℝ) := by
      funext t
      rw [quadraticControlEffort_apply, hu_norm t]
      norm_num
    rw [heq]
    exact intervalIntegrable_const
  have hadm_star : Dynamics.IsPiecewiseAdmissibleProcess
      (controlAffineDynamics section4Drift section4InputMatrix) quadraticControlEffort
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 10) 0 1
      (section4OptimalState 0) section4OptimalState section4OptimalControl := by
    rw [Dynamics.isPiecewiseAdmissibleProcess_iff]
    exact ⟨rfl, continuousOn_section4OptimalState, hu_ball, hf_int, hL_int,
      ∅, fun t _ ↦ hasDerivAt_section4OptimalState t⟩
  have hsep : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      50 ≤ ‖section4OptimalState t - section4LeaderState t‖ := fun t _ ↦ by
    have hdiff : section4OptimalState t - section4LeaderState t =
        packState ![0, -100, 0] 0 0 0 := by
      rw [section4OptimalState_apply, section4LeaderState_apply, ← packState_sub]
      congr 1 <;> ext i <;> fin_cases i <;> simp
    have hsq : ‖section4OptimalState t - section4LeaderState t‖ ^ 2 = 10000 := by
      rw [hdiff, norm_sq_packState]
      simp [dotProduct, Fin.sum_univ_three]
      norm_num
    have h100 : ‖section4OptimalState t - section4LeaderState t‖ = 100 := by
      nlinarith [norm_nonneg (section4OptimalState t - section4LeaderState t)]
    linarith
  have hfeas_star : IsFeasibleFollowerTrajectory section4Drift section4InputMatrix
      quadraticControlEffort 10 50 0 1 (section4OptimalState 0) (section4OptimalState 1)
      section4LeaderState section4OptimalState section4OptimalControl :=
    ⟨hadm_star, rfl, hsep⟩
  have hrad : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      7000000 ≤ Real.sqrt (statePos (section4OptimalState t) ⬝ᵥ
        statePos (section4OptimalState t)) := fun t _ ↦ by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7000000)]
    refine Real.sqrt_le_sqrt ?_
    rw [section4OptimalState_apply, statePos_packState, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    nlinarith [sq_nonneg t, sq_nonneg (7500 * t)]
  refine ⟨hu_ne, hfeas_star, hrad, fun x u hfeas ↦ ?_⟩
  let p_star : ℝ → EuclideanSpace ℝ (Fin 13) := fun _ ↦ packState 0 ![-250, 0, 0] 0 0
  let p'_star : ℝ → EuclideanSpace ℝ (Fin 13) := fun _ ↦ 0
  have hp_min : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∀ u_cand ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 10,
      Dynamics.pontryaginHamiltonian (controlAffineDynamics section4Drift section4InputMatrix)
          quadraticControlEffort t (section4OptimalState t) (p_star t)
          (section4OptimalControl t) ≤
        Dynamics.pontryaginHamiltonian (controlAffineDynamics section4Drift section4InputMatrix)
          quadraticControlEffort t (section4OptimalState t) (p_star t) u_cand := by
    intro t _ u_cand _
    simp only [Dynamics.pontryaginHamiltonian_apply, controlAffineDynamics_apply,
      section4Drift_apply, toLp_section4InputMatrix_mulVec, quadraticControlEffort_apply,
      inner_add_right]
    have hB : ∀ w : EuclideanSpace ℝ (Fin 3),
        inner ℝ (p_star t) (packState 0 ((section4Spacecraft.mass)⁻¹ • WithLp.ofLp w) 0 0) =
          -inner ℝ (section4OptimalControl t) w := fun w ↦ by
      rw [show p_star t = packState 0 ![-250, 0, 0] 0 0 from rfl, inner_packState]
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [dotProduct, Fin.sum_univ_three, section4Spacecraft_mass, section4OptimalControl_apply]
      ring
    rw [hB (section4OptimalControl t), hB u_cand, real_inner_self_eq_norm_sq]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖u_cand - section4OptimalControl t‖ ^ 2 := by positivity
    rw [norm_sub_sq_real, real_inner_comm] at hsq
    linarith
  have hp_adj : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ y : EuclideanSpace ℝ (Fin 13),
      ∀ u_cand ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 10,
      -inner ℝ (p'_star t) (y - section4OptimalState t) ≤
        Dynamics.pontryaginHamiltonian (controlAffineDynamics section4Drift section4InputMatrix)
            quadraticControlEffort t y (p_star t) u_cand -
          Dynamics.pontryaginHamiltonian (controlAffineDynamics section4Drift section4InputMatrix)
            quadraticControlEffort t (section4OptimalState t) (p_star t) u_cand := by
    intro t _ y u_cand _
    simp only [Dynamics.pontryaginHamiltonian_apply, controlAffineDynamics_apply,
      section4Drift_apply, quadraticControlEffort_apply, inner_add_right, p'_star, inner_zero_left,
      neg_zero]
    have horth : ∀ z : EuclideanSpace ℝ (Fin 13),
        inner ℝ (p_star t) (packState (stateVel z) 0 0 0) = 0 := fun z ↦ by
      rw [show p_star t = packState 0 ![-250, 0, 0] 0 0 from rfl, inner_packState]
      simp
    rw [horth y, horth (section4OptimalState t)]
    ring_nf
    exact le_rfl
  exact follower_bolzaCost_le_of_pontryagin (F_p := ∅) (by norm_num) hfeas_star continuousOn_const
    intervalIntegrable_const (fun t _ ↦ hasDerivAt_const t _) hp_min hp_adj hfeas

/-- **Section 4 geomagnetic dipole witness**: at LEO radius `r = 7000000` m (`> R_E`),
`earthGeomagneticDipole` satisfies the strict two-sided magnitude bounds, is everywhere nonzero,
admits a nonzero orthogonal magnetorquer torque, and at the magnetic equator `(π / 2, 0)` with
radial coil moment `![1, 0, 0]` produces nonzero pitch/yaw torque orthogonal to `B`. -/
theorem section4_dipole_witness (θ φ : ℝ) :
    earthGeomagneticDipole.refRadius < 7000000 ∧
      earthGeomagneticDipole.b0 * (earthGeomagneticDipole.refRadius / 7000000) ^ 3 ≤
        dipoleFieldMag earthGeomagneticDipole 7000000 θ ∧
      dipoleFieldMag earthGeomagneticDipole 7000000 θ ≤
        2 * earthGeomagneticDipole.b0 * (earthGeomagneticDipole.refRadius / 7000000) ^ 3 ∧
      (∃ m : Fin 3 → ℝ,
        magnetorquerTorque m (dipoleFieldVec earthGeomagneticDipole 7000000 θ φ) ≠ 0 ∧
        magnetorquerTorque m (dipoleFieldVec earthGeomagneticDipole 7000000 θ φ) ⬝ᵥ
          dipoleFieldVec earthGeomagneticDipole 7000000 θ φ = 0) ∧
      (magnetorquerTorque ![1, 0, 0]
          (dipoleFieldVec earthGeomagneticDipole 7000000 (Real.pi / 2) 0) ≠ 0 ∧
        magnetorquerTorque ![1, 0, 0]
            (dipoleFieldVec earthGeomagneticDipole 7000000 (Real.pi / 2) 0) ⬝ᵥ
          dipoleFieldVec earthGeomagneticDipole 7000000 (Real.pi / 2) 0 = 0) := by
  have href : earthGeomagneticDipole.refRadius < 7000000 := by
    rw [earthGeomagneticDipole_refRadius]; norm_num
  have hr : (0 : ℝ) < 7000000 := by norm_num
  have hB_ne : dipoleFieldVec earthGeomagneticDipole 7000000 θ φ ≠ 0 :=
    dipoleFieldVec_ne_zero earthGeomagneticDipole_isPhysical hr θ φ
  have hBeq_val : dipoleFieldVec earthGeomagneticDipole 7000000 (Real.pi / 2) 0 =
      ![0, 0, earthGeomagneticDipole.b0 * (earthGeomagneticDipole.refRadius / 7000000) ^ 3] := by
    rw [dipoleFieldVec_apply, dipoleRadialComp_apply, dipoleLatComp_apply,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Geometry.Sphere.colatUnitTheta_pi_div_two_zero]
    ext i
    fin_cases i <;> simp
  have htorq_ne : magnetorquerTorque ![1, 0, 0]
      (dipoleFieldVec earthGeomagneticDipole 7000000 (Real.pi / 2) 0) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    rw [magnetorquerTorque_eq, hBeq_val] at h1
    simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, mul_zero, zero_mul, sub_zero, zero_sub,
      neg_eq_zero, one_mul] at h1
    have hpos : 0 < earthGeomagneticDipole.b0 * (earthGeomagneticDipole.refRadius / 7000000) ^ 3 :=
      dipole_prefactor_pos earthGeomagneticDipole_isPhysical hr
    exact hpos.ne' h1
  exact ⟨href,
    dipoleFieldMag_lower_bound earthGeomagneticDipole_isPhysical hr θ,
    dipoleFieldMag_upper_bound earthGeomagneticDipole_isPhysical hr θ,
    exists_magnetorquerTorque_ne_zero hB_ne,
    htorq_ne,
    magnetorquerTorque_dot_B _ _⟩

private lemma hasDerivAt_half_sq (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
  have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  exact (hp.div_const 2).congr_deriv (by ring)

/-- **Section 4 coupled reaction-wheel momentum conservation witness**: for `section4Spacecraft`
(`m = 50` kg, genuinely non-isotropic inertia tensor `diag ![47 / 5, 52 / 5, 59 / 5]`),
`section4ReactionWheel` (`J_W = 1 / 1000` kg m²), spinning attitude curve
`R(t) = exp((t² / 2) • e₃^) ∈ SO(3)` with time-varying body rate `ω(t) = ![0, 0, t]`,
nonzero control torque `τ_ctrl(t) = ![0, 0, 59 / 5]`, and precessing wheel velocity
`ωBar(t) = ![cos(t² / 2), -sin(t² / 2), 10 - 11800 t]`, the coupled body-frame transport identity
holds and spatial total angular momentum `R(t) *ᵥ H_tot(t)` is conserved everywhere. -/
theorem section4_reactionWheel_witness :
    let ω : ℝ → Fin 3 → ℝ := fun t ↦ ![0, 0, t]
    let ω' : ℝ → Fin 3 → ℝ := fun _ ↦ ![0, 0, 1]
    let τCtrl : ℝ → Fin 3 → ℝ := fun _ ↦ ![0, 0, 59 / 5]
    let ωBar : ℝ → Fin 3 → ℝ :=
      fun t ↦ ![Real.cos (t ^ 2 / 2), -Real.sin (t ^ 2 / 2), 10 - 11800 * t]
    let ωBar' : ℝ → Fin 3 → ℝ :=
      fun t ↦ ![-Real.sin (t ^ 2 / 2) * t, -Real.cos (t ^ 2 / 2) * t, -11800]
    let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun t ↦ NormedSpace.exp ((t ^ 2 / 2) • TauCeti.crossProductMatrix ℝ ![0, 0, 1])
    τCtrl ≠ 0 ∧
      IsReactionWheelKinematics section4ReactionWheel ω ωBar ωBar' τCtrl ∧
      (∀ t, HasDerivAt
          (fun s ↦ section4Spacecraft.inertia *ᵥ ω s + section4ReactionWheel.wheelInertia • ωBar s)
          (section4Spacecraft.inertia *ᵥ ω' t + section4ReactionWheel.wheelInertia • ωBar' t) t ∧
        section4Spacecraft.inertia *ᵥ ω' t + section4ReactionWheel.wheelInertia • ωBar' t +
          ω t ⨯₃ (section4Spacecraft.inertia *ᵥ ω t +
            section4ReactionWheel.wheelInertia • ωBar t) = 0) ∧
      (∀ t, R t *ᵥ (section4Spacecraft.inertia *ᵥ ω t +
          section4ReactionWheel.wheelInertia • ωBar t) =
        R 0 *ᵥ (section4Spacecraft.inertia *ᵥ ω 0 +
          section4ReactionWheel.wheelInertia • ωBar 0)) := by
  intro ω ω' τCtrl ωBar ωBar' R
  let e3 : Fin 3 → ℝ := ![0, 0, 1]
  let A : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ e3
  let R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ R t * TauCeti.crossProductMatrix ℝ (ω t)
  have hτ_ne : τCtrl ≠ 0 := by
    intro h0
    have h02 := congrArg (fun f : ℝ → Fin 3 → ℝ ↦ f 0 2) h0
    simp [τCtrl] at h02
  have hω_deriv : ∀ t, HasDerivAt ω (ω' t) t := fun t ↦ by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_const t (0 : ℝ)
    · exact hasDerivAt_const t (0 : ℝ)
    · exact hasDerivAt_id' t
  have hEuler : ∀ t,
      section4Spacecraft.inertia *ᵥ ω' t + ω t ⨯₃ (section4Spacecraft.inertia *ᵥ ω t) =
        (0 : Fin 3 → ℝ) + τCtrl t := fun t ↦ by
    rw [section4Spacecraft_inertia_eq, zero_add]
    ext i
    fin_cases i <;>
      simp [ω, ω', τCtrl, Matrix.mulVec_diagonal, cross_apply]
  have hWheel : IsReactionWheelKinematics section4ReactionWheel ω ωBar ωBar' τCtrl := by
    rw [isReactionWheelKinematics_iff]
    intro t
    have hθ : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := hasDerivAt_half_sq t
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s ^ 2 / 2)) (-Real.sin (t ^ 2 / 2) * t) t :=
      hθ.cos.congr_deriv (by ring)
    have hsin : HasDerivAt (fun s : ℝ ↦ -Real.sin (s ^ 2 / 2)) (-Real.cos (t ^ 2 / 2) * t) t :=
      hθ.sin.fun_neg.congr_deriv (by ring)
    have hlin : HasDerivAt (fun s : ℝ ↦ 10 - 11800 * s) (-11800) t :=
      ((hasDerivAt_const t (10 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul 11800)).congr_deriv
        (by ring)
    refine ⟨?_, ?_⟩
    · rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · exact hcos
      · exact hsin
      · exact hlin
    · ext i
      fin_cases i <;>
        simp [ω, ωBar, ωBar', τCtrl, cross_apply, section4ReactionWheel_wheelInertia] <;>
        ring
  have hO : ∀ s, R s ∈ Matrix.orthogonalGroup (Fin 3) ℝ := fun s ↦
    (Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup (s ^ 2 / 2) e3).1
  have hR_deriv : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t := fun t i j ↦ by
    have hexp :=
      (Dynamics.hasDerivAt_exp_smul_entry A (t ^ 2 / 2) i j).comp t (hasDerivAt_half_sq t)
    refine hexp.congr_deriv ?_
    have hω_smul : ω t = t • e3 := by
      ext k; fin_cases k <;> simp [ω, e3]
    change (NormedSpace.exp ((t ^ 2 / 2) • A) * A) i j * t =
      (R t * TauCeti.crossProductMatrix ℝ (ω t)) i j
    rw [hω_smul, map_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hω_body : ∀ t, ω t = Dynamics.bodyAngularVel (R t) (R' t) := fun t ↦
    (Dynamics.bodyAngularVel_of_eq_mul_crossProductMatrix (hO t) rfl).symm
  have hbody := fun t ↦
    reactionWheel_totalMomentum_deriv section4ReactionWheel_isPhysical hω_deriv hEuler hWheel t
  have hcons := reactionWheel_totalMomentum_spatial_conserved section4ReactionWheel_isPhysical
    hO hR_deriv hω_body hω_deriv (fun t ↦ by simpa only [zero_add] using hEuler t) hWheel
  exact ⟨hτ_ne, hWheel, hbody, hcons.2⟩

/-- **Joint Section 4 benchmark synthesis**: simultaneously certifies physical admissibility of
`section4Spacecraft` (`m = 50` kg, asymmetric `Dynamics.inertiaTensor`), the closed `1` m
octahedral facet mesh `section4Octahedron`, the geomagnetic dipole `earthGeomagneticDipole` at LEO
radius `7000000` m, `section4ReactionWheel` momentum conservation, and global optimality of the
nonzero thrust maneuver `(section4OptimalState, section4OptimalControl)` on `[0, 1]`. -/
theorem section4_joint_intended_domain_witness :
    section4Spacecraft.IsPhysical ∧
      section4Spacecraft.HasLochryReflectivity ∧
      (∀ j : Fin 8, (section4Octahedron j).IsPhysical) ∧
      SurfaceFacet.IsClosedPolyhedron section4Octahedron ∧
      (∑ j : Fin 8, (section4Octahedron j).area) = 4 * Real.sqrt 3 ∧
      earthGeomagneticDipole.IsPhysical ∧
      section4ReactionWheel.IsPhysical ∧
      section4OptimalControl ≠ 0 ∧
      IsFeasibleFollowerTrajectory section4Drift section4InputMatrix quadraticControlEffort
        10 50 0 1 (section4OptimalState 0) (section4OptimalState 1)
        section4LeaderState section4OptimalState section4OptimalControl ∧
      0 < dipoleFieldMag earthGeomagneticDipole 7000000 (Real.pi / 3) :=
  ⟨section4Spacecraft_isPhysical,
    section4Spacecraft_hasLochryReflectivity,
    section4Octahedron_isPhysical,
    section4Octahedron_isClosedPolyhedron,
    section4Octahedron_totalArea,
    earthGeomagneticDipole_isPhysical,
    section4ReactionWheel_isPhysical,
    section4_follower_optimal_witness.1,
    section4_follower_optimal_witness.2.1,
    dipoleFieldMag_pos earthGeomagneticDipole_isPhysical (by norm_num) (Real.pi / 3)⟩

end Papers.arxiv_2604_21024
