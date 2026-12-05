module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omayra Yago Nieto, Alexandre Anahory
   Simoes, Leonardo Colombo, "Safety-Critical Control for Quadrotor UAVs via Decentralized
   Navigation Functions", arXiv:2608.13507 (v1), https://arxiv.org/abs/2608.13507. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Dynamics.RigidBody.FrameMotion
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Core Definitions for Safety-Critical Control of Quadrotor Teams

Defines the state spaces, dynamics, pairwise safety functions, high-order control barrier
functions (HOCBFs), decentralized navigation potentials, thrust-attitude tracking commands,
Gaussian-process force-uncertainty bounds, and aggregated robust HOCBF quadratic program from
Omayra Yago Nieto, Alexandre Anahory Simoes, and Leonardo Colombo, *Safety-Critical Control for
Quadrotor UAVs via Decentralized Navigation Functions* (`arXiv:2608.13507v1`,
`12ago26.tex`).

## Main declarations

- **Section II**: `e3Vec`, `rotAct`, `QuadrotorConfig`,
  `IsValidAttitude`, `QuadrotorState`, `QuadrotorState.config`, `QuadrotorInput`,
  `QuadrotorParams`, `HasQuadrotorKinematics`, `HasQuadrotorDynamics`, `pairwiseSafety`,
  `PairwiseSafeSet`, `TeamSafeSet`, `pairwiseSafetyDot`, `relAcceleration`, `pairwiseSafetyDDot`,
  `IsExtendedClassK`, `hocbfPhi0`, `hocbfPhi1`, `hocbfPhi2`, `PairwiseHighOrderSafeSet`,
  `TeamHighOrderSafeSet`.
- **Section III**: `NavConfigSpace`,
  `IsDecentralizedNavFunction`, `diffeoNavPotential`, `navForce`, `IsFullyActuatedRefDynamics`,
  `desiredAccel`, `desiredThrustDir`, `nominalThrust`, `attitudeTrackingError`,
  `angVelTrackingError`, `nominalTorque`, `nominalInput`, `gpForceError`, `attitudeImplError`.
- **Section IV**: `gpConfidenceEvent`,
  `teamGPConfidenceEvent`, `HasGPForceBound`, `learnedRelAccel`, `learnedPairwiseSafetyDDot`,
  `learnedHocbfPhi2`, `hocbfRobustnessMargin`, `thrustBoxSet`, `aggQPObjective`,
  `aggQPFeasibleSet`, `IsAggregatedQPMinimizer`, `safeAppliedInput`.

## Source correspondence

`12ago26.tex`, Sections II–IV.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory PaperLib Set Topology
open scoped Matrix

namespace Papers.arxiv_2608_13507

/-! ### 1. Spatial and $\mathrm{SO}(3)$ attitude primitives -/

section SpatialAndAttitude

/-- The body-fixed vertical unit vector `e₃ = (0, 0, 1)ᵀ ∈ ℝ³`. -/
noncomputable def e3Vec : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 2 1

theorem e3Vec_def : e3Vec = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := rfl

@[simp, grind =]
theorem e3Vec_apply (i : Fin 3) : e3Vec i = if i = 2 then 1 else 0 := by
  fin_cases i <;> simp [e3Vec_def]

/-- Action of a `3 × 3` attitude matrix `R` on a vector `v ∈ ℝ³`. -/
noncomputable def rotAct (R : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (R *ᵥ v.ofLp)

theorem rotAct_def (R : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rotAct R v = WithLp.toLp 2 (R *ᵥ v.ofLp) := rfl

@[simp, grind =]
theorem rotAct_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    rotAct R v i = (R *ᵥ v.ofLp) i := rfl

end SpatialAndAttitude

/-! ### 2. Multi-agent quadrotor state, parameters, kinematics, and dynamics -/

section QuadrotorModel

/-- Configuration `gᵢ = (Rᵢ, pᵢ) ∈ SO(3) × ℝ³` of a quadrotor agent. -/
@[ext]
structure QuadrotorConfig where
  /-- Body-to-inertial attitude matrix `Rᵢ`. -/
  attitude : Matrix (Fin 3) (Fin 3) ℝ
  /-- Inertial position vector `pᵢ ∈ ℝ³`. -/
  pos : EuclideanSpace ℝ (Fin 3)

/-- Predicate asserting that an attitude matrix belongs to `SO(3)`. -/
def IsValidAttitude (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ

theorem isValidAttitude_def (R : Matrix (Fin 3) (Fin 3) ℝ) :
    IsValidAttitude R = (R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) := rfl

@[simp, grind =]
theorem isValidAttitude_iff {R : Matrix (Fin 3) (Fin 3) ℝ} :
    IsValidAttitude R ↔ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := Iff.rfl

/-- Full state `xᵢ = (pᵢ, vᵢ, Rᵢ, Ωᵢ)` of a quadrotor agent. -/
@[ext]
structure QuadrotorState where
  /-- Inertial position `pᵢ ∈ ℝ³`. -/
  pos : EuclideanSpace ℝ (Fin 3)
  /-- Inertial translational velocity `vᵢ ∈ ℝ³`. -/
  vel : EuclideanSpace ℝ (Fin 3)
  /-- Body-to-inertial attitude `Rᵢ`. -/
  attitude : Matrix (Fin 3) (Fin 3) ℝ
  /-- Body-frame angular velocity `Ωᵢ ∈ ℝ³`. -/
  angVel : EuclideanSpace ℝ (Fin 3)

/-- Project a full quadrotor state `xᵢ` to its configuration `gᵢ = (Rᵢ, pᵢ)`. -/
def QuadrotorState.config (x : QuadrotorState) : QuadrotorConfig :=
  ⟨x.attitude, x.pos⟩

theorem QuadrotorState.config_def (x : QuadrotorState) :
    x.config = ⟨x.attitude, x.pos⟩ := rfl

@[simp, grind =]
theorem QuadrotorState.config_attitude (x : QuadrotorState) :
    x.config.attitude = x.attitude := rfl

@[simp, grind =]
theorem QuadrotorState.config_pos (x : QuadrotorState) :
    x.config.pos = x.pos := rfl

/-- Control input `uᵢ = (fᵢ, τᵢ) ∈ ℝ × ℝ³` of a quadrotor agent. -/
@[ext]
structure QuadrotorInput where
  /-- Scalar thrust magnitude `fᵢ` along `Rᵢ e₃`. -/
  thrust : ℝ
  /-- Body-frame torque vector `τᵢ ∈ ℝ³`. -/
  torque : EuclideanSpace ℝ (Fin 3)

/-- Physical parameters `(mᵢ, Jᵢ, g)` of a quadrotor agent. -/
@[ext]
structure QuadrotorParams where
  /-- Vehicle mass `mᵢ > 0`. -/
  mass : ℝ
  /-- Body inertia matrix `Jᵢ ∈ ℝ^{3×3}`. -/
  inertia : Matrix (Fin 3) (Fin 3) ℝ
  /-- Inertial gravitational acceleration vector `g ∈ ℝ³`. -/
  gravity : EuclideanSpace ℝ (Fin 3)

/-- Quadrotor kinematics `ṗᵢ = vᵢ`, `Ṙᵢ = Rᵢ Ω̂ᵢ`, with `Rᵢ ∈ SO(3)` at time `t`. -/
def HasQuadrotorKinematics (x : ℝ → QuadrotorState) (t : ℝ) : Prop :=
  IsValidAttitude (x t).attitude ∧
    HasDerivAt (fun s ↦ (x s).pos) (x t).vel t ∧
    ∀ a b : Fin 3, HasDerivAt (fun s ↦ (x s).attitude a b)
      (((x t).attitude * TauCeti.crossProductMatrix ℝ (x t).angVel.ofLp) a b) t

theorem hasQuadrotorKinematics_def (x : ℝ → QuadrotorState) (t : ℝ) :
    HasQuadrotorKinematics x t =
      (IsValidAttitude (x t).attitude ∧
        HasDerivAt (fun s ↦ (x s).pos) (x t).vel t ∧
        ∀ a b : Fin 3, HasDerivAt (fun s ↦ (x s).attitude a b)
          (((x t).attitude * TauCeti.crossProductMatrix ℝ (x t).angVel.ofLp) a b) t) := rfl

@[simp, grind =]
theorem hasQuadrotorKinematics_iff {x : ℝ → QuadrotorState} {t : ℝ} :
    HasQuadrotorKinematics x t ↔
      IsValidAttitude (x t).attitude ∧
        HasDerivAt (fun s ↦ (x s).pos) (x t).vel t ∧
        ∀ a b : Fin 3, HasDerivAt (fun s ↦ (x s).attitude a b)
          (((x t).attitude * TauCeti.crossProductMatrix ℝ (x t).angVel.ofLp) a b) t := Iff.rfl

/-- Quadrotor translational and rotational dynamics at time `t` under unknown force and torque
disturbances `Δ_{f,i}`, `Δ_{τ,i}`. -/
def HasQuadrotorDynamics (params : QuadrotorParams)
    (forceDist torqueDist : QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (x : ℝ → QuadrotorState) (u : ℝ → QuadrotorInput) (t : ℝ) : Prop :=
  HasQuadrotorKinematics x t ∧
    HasDerivAt (fun s ↦ (x s).vel)
      (((u t).thrust / params.mass) • rotAct (x t).attitude e3Vec + params.gravity +
        (1 / params.mass) • forceDist (x t)) t ∧
    HasDerivAt (fun s ↦ (x s).angVel)
      (WithLp.toLp 2 (params.inertia⁻¹ *ᵥ
        ((u t).torque.ofLp + (torqueDist (x t)).ofLp -
          (x t).angVel.ofLp ⨯₃ (params.inertia *ᵥ (x t).angVel.ofLp)))) t

theorem hasQuadrotorDynamics_def (params : QuadrotorParams)
    (forceDist torqueDist : QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (x : ℝ → QuadrotorState) (u : ℝ → QuadrotorInput) (t : ℝ) :
    HasQuadrotorDynamics params forceDist torqueDist x u t =
      (HasQuadrotorKinematics x t ∧
        HasDerivAt (fun s ↦ (x s).vel)
          (((u t).thrust / params.mass) • rotAct (x t).attitude e3Vec + params.gravity +
            (1 / params.mass) • forceDist (x t)) t ∧
        HasDerivAt (fun s ↦ (x s).angVel)
          (WithLp.toLp 2 (params.inertia⁻¹ *ᵥ
            ((u t).torque.ofLp + (torqueDist (x t)).ofLp -
              (x t).angVel.ofLp ⨯₃ (params.inertia *ᵥ (x t).angVel.ofLp)))) t) := rfl

@[simp, grind =]
theorem hasQuadrotorDynamics_iff {params : QuadrotorParams}
    {forceDist torqueDist : QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {x : ℝ → QuadrotorState} {u : ℝ → QuadrotorInput} {t : ℝ} :
    HasQuadrotorDynamics params forceDist torqueDist x u t ↔
      HasQuadrotorKinematics x t ∧
        HasDerivAt (fun s ↦ (x s).vel)
          (((u t).thrust / params.mass) • rotAct (x t).attitude e3Vec + params.gravity +
            (1 / params.mass) • forceDist (x t)) t ∧
        HasDerivAt (fun s ↦ (x s).angVel)
          (WithLp.toLp 2 (params.inertia⁻¹ *ᵥ
            ((u t).torque.ofLp + (torqueDist (x t)).ofLp -
              (x t).angVel.ofLp ⨯₃ (params.inertia *ᵥ (x t).angVel.ofLp)))) t := Iff.rfl

end QuadrotorModel

/-! ### 3. Pairwise safety functions and high-order CBF hierarchy -/

section PairwiseSafetyAndHOCBF

/-- Pairwise squared-distance safety function `hᵢⱼ(pᵢ, pⱼ) = ‖pᵢ - pⱼ‖² - d_min²`. -/
noncomputable def pairwiseSafety (dMin : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖p₁ - p₂‖ ^ 2 - dMin ^ 2

theorem pairwiseSafety_def (dMin : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    pairwiseSafety dMin p₁ p₂ = ‖p₁ - p₂‖ ^ 2 - dMin ^ 2 := rfl

@[simp, grind =]
theorem pairwiseSafety_apply (dMin : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    pairwiseSafety dMin p₁ p₂ = ‖p₁ - p₂‖ ^ 2 - dMin ^ 2 := rfl

/-- Pairwise safe set `Cᵢⱼ = {(xᵢ, xⱼ) : hᵢⱼ(pᵢ, pⱼ) ≥ 0}`. -/
def PairwiseSafeSet (dMin : ℝ) : Set (QuadrotorState × QuadrotorState) :=
  {p | 0 ≤ pairwiseSafety dMin p.1.pos p.2.pos}

theorem pairwiseSafeSet_def (dMin : ℝ) :
    PairwiseSafeSet dMin = {p | 0 ≤ pairwiseSafety dMin p.1.pos p.2.pos} := rfl

@[simp, grind =]
theorem mem_pairwiseSafeSet_iff {dMin : ℝ} {p : QuadrotorState × QuadrotorState} :
    p ∈ PairwiseSafeSet dMin ↔ 0 ≤ pairwiseSafety dMin p.1.pos p.2.pos := Iff.rfl

/-- Global graph-indexed safe set `C = ⋂_{(i,j) ∈ E} Cᵢⱼ`. -/
def TeamSafeSet {V : Type*} (G : SimpleGraph V) (dMin : ℝ) : Set (V → QuadrotorState) :=
  {x | ∀ i j, G.Adj i j → (x i, x j) ∈ PairwiseSafeSet dMin}

theorem teamSafeSet_def {V : Type*} (G : SimpleGraph V) (dMin : ℝ) :
    TeamSafeSet G dMin = {x | ∀ i j, G.Adj i j → (x i, x j) ∈ PairwiseSafeSet dMin} := rfl

@[simp, grind =]
theorem mem_teamSafeSet_iff {V : Type*} {G : SimpleGraph V} {dMin : ℝ}
    {x : V → QuadrotorState} :
    x ∈ TeamSafeSet G dMin ↔ ∀ i j, G.Adj i j → 0 ≤ pairwiseSafety dMin (x i).pos (x j).pos :=
  Iff.rfl

/-- First time derivative expression `ḣᵢⱼ = 2 pᵢⱼᵀ vᵢⱼ`. -/
noncomputable def pairwiseSafetyDot (p₁ v₁ p₂ v₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * inner ℝ (p₁ - p₂) (v₁ - v₂)

theorem pairwiseSafetyDot_def (p₁ v₁ p₂ v₂ : EuclideanSpace ℝ (Fin 3)) :
    pairwiseSafetyDot p₁ v₁ p₂ v₂ = 2 * inner ℝ (p₁ - p₂) (v₁ - v₂) := rfl

@[simp, grind =]
theorem pairwiseSafetyDot_apply (p₁ v₁ p₂ v₂ : EuclideanSpace ℝ (Fin 3)) :
    pairwiseSafetyDot p₁ v₁ p₂ v₂ = 2 * inner ℝ (p₁ - p₂) (v₁ - v₂) := rfl

/-- Relative translational acceleration `aᵢⱼ = (fᵢ/mᵢ) Rᵢ e₃ - (fⱼ/mⱼ) Rⱼ e₃ + Δfᵢ/mᵢ - Δfⱼ/mⱼ`. -/
noncomputable def relAcceleration (m₁ m₂ : ℝ) (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ)
    (Δf₁ Δf₂ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (f₁ / m₁) • rotAct x₁.attitude e3Vec - (f₂ / m₂) • rotAct x₂.attitude e3Vec +
    (1 / m₁) • Δf₁ - (1 / m₂) • Δf₂

theorem relAcceleration_def (m₁ m₂ : ℝ) (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ)
    (Δf₁ Δf₂ : EuclideanSpace ℝ (Fin 3)) :
    relAcceleration m₁ m₂ x₁ x₂ f₁ f₂ Δf₁ Δf₂ =
      (f₁ / m₁) • rotAct x₁.attitude e3Vec - (f₂ / m₂) • rotAct x₂.attitude e3Vec +
        (1 / m₁) • Δf₁ - (1 / m₂) • Δf₂ := rfl

@[simp, grind =]
theorem relAcceleration_apply (m₁ m₂ : ℝ) (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ)
    (Δf₁ Δf₂ : EuclideanSpace ℝ (Fin 3)) :
    relAcceleration m₁ m₂ x₁ x₂ f₁ f₂ Δf₁ Δf₂ =
      (f₁ / m₁) • rotAct x₁.attitude e3Vec - (f₂ / m₂) • rotAct x₂.attitude e3Vec +
        (1 / m₁) • Δf₁ - (1 / m₂) • Δf₂ := rfl

/-- Second time derivative expression `ḧᵢⱼ = 2‖vᵢⱼ‖² + 2 pᵢⱼᵀ aᵢⱼ`. -/
noncomputable def pairwiseSafetyDDot (m₁ m₂ : ℝ) (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ)
    (Δf₁ Δf₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * ‖x₁.vel - x₂.vel‖ ^ 2 +
    2 * inner ℝ (x₁.pos - x₂.pos) (relAcceleration m₁ m₂ x₁ x₂ f₁ f₂ Δf₁ Δf₂)

theorem pairwiseSafetyDDot_def (m₁ m₂ : ℝ) (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ)
    (Δf₁ Δf₂ : EuclideanSpace ℝ (Fin 3)) :
    pairwiseSafetyDDot m₁ m₂ x₁ x₂ f₁ f₂ Δf₁ Δf₂ =
      2 * ‖x₁.vel - x₂.vel‖ ^ 2 +
        2 * inner ℝ (x₁.pos - x₂.pos) (relAcceleration m₁ m₂ x₁ x₂ f₁ f₂ Δf₁ Δf₂) := rfl

@[simp, grind =]
theorem pairwiseSafetyDDot_apply (m₁ m₂ : ℝ) (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ)
    (Δf₁ Δf₂ : EuclideanSpace ℝ (Fin 3)) :
    pairwiseSafetyDDot m₁ m₂ x₁ x₂ f₁ f₂ Δf₁ Δf₂ =
      2 * ‖x₁.vel - x₂.vel‖ ^ 2 +
        2 * inner ℝ (x₁.pos - x₂.pos) (relAcceleration m₁ m₂ x₁ x₂ f₁ f₂ Δf₁ Δf₂) := rfl

/-- Extended class-$\mathcal{K}$ function: continuous on `ℝ`, vanishing at `0`, and strictly
increasing on `ℝ`. -/
def IsExtendedClassK (α : ℝ → ℝ) : Prop :=
  Continuous α ∧ α 0 = 0 ∧ StrictMono α

theorem isExtendedClassK_def (α : ℝ → ℝ) :
    IsExtendedClassK α = (Continuous α ∧ α 0 = 0 ∧ StrictMono α) := rfl

@[simp, grind =]
theorem isExtendedClassK_iff {α : ℝ → ℝ} :
    IsExtendedClassK α ↔ Continuous α ∧ α 0 = 0 ∧ StrictMono α := Iff.rfl

/-- Zeroth-order barrier function `φ₀,ᵢⱼ := hᵢⱼ`. -/
noncomputable def hocbfPhi0 (dMin : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  pairwiseSafety dMin p₁ p₂

theorem hocbfPhi0_def (dMin : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    hocbfPhi0 dMin p₁ p₂ = pairwiseSafety dMin p₁ p₂ := rfl

@[simp, grind =]
theorem hocbfPhi0_apply (dMin : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    hocbfPhi0 dMin p₁ p₂ = ‖p₁ - p₂‖ ^ 2 - dMin ^ 2 := rfl

/-- First-order barrier function `φ₁,ᵢⱼ := ḣᵢⱼ + α₁(hᵢⱼ)`. -/
noncomputable def hocbfPhi1 (α₁ : ℝ → ℝ) (dMin : ℝ) (x₁ x₂ : QuadrotorState) : ℝ :=
  pairwiseSafetyDot x₁.pos x₁.vel x₂.pos x₂.vel + α₁ (pairwiseSafety dMin x₁.pos x₂.pos)

theorem hocbfPhi1_def (α₁ : ℝ → ℝ) (dMin : ℝ) (x₁ x₂ : QuadrotorState) :
    hocbfPhi1 α₁ dMin x₁ x₂ =
      pairwiseSafetyDot x₁.pos x₁.vel x₂.pos x₂.vel + α₁ (pairwiseSafety dMin x₁.pos x₂.pos) :=
  rfl

@[simp, grind =]
theorem hocbfPhi1_apply (α₁ : ℝ → ℝ) (dMin : ℝ) (x₁ x₂ : QuadrotorState) :
    hocbfPhi1 α₁ dMin x₁ x₂ =
      pairwiseSafetyDot x₁.pos x₁.vel x₂.pos x₂.vel + α₁ (pairwiseSafety dMin x₁.pos x₂.pos) :=
  rfl

/-- Second-order barrier expression `φ₂,ᵢⱼ := ḧᵢⱼ + α₁'(hᵢⱼ) ḣᵢⱼ + α₂(ḣᵢⱼ + α₁(hᵢⱼ))`. -/
noncomputable def hocbfPhi2 (m₁ m₂ : ℝ) (α₁ α₁' α₂ : ℝ → ℝ) (dMin : ℝ)
    (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ) (Δf₁ Δf₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  pairwiseSafetyDDot m₁ m₂ x₁ x₂ f₁ f₂ Δf₁ Δf₂ +
    α₁' (pairwiseSafety dMin x₁.pos x₂.pos) * pairwiseSafetyDot x₁.pos x₁.vel x₂.pos x₂.vel +
    α₂ (hocbfPhi1 α₁ dMin x₁ x₂)

theorem hocbfPhi2_def (m₁ m₂ : ℝ) (α₁ α₁' α₂ : ℝ → ℝ) (dMin : ℝ)
    (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ) (Δf₁ Δf₂ : EuclideanSpace ℝ (Fin 3)) :
    hocbfPhi2 m₁ m₂ α₁ α₁' α₂ dMin x₁ x₂ f₁ f₂ Δf₁ Δf₂ =
      pairwiseSafetyDDot m₁ m₂ x₁ x₂ f₁ f₂ Δf₁ Δf₂ +
        α₁' (pairwiseSafety dMin x₁.pos x₂.pos) * pairwiseSafetyDot x₁.pos x₁.vel x₂.pos x₂.vel +
        α₂ (hocbfPhi1 α₁ dMin x₁ x₂) := rfl

@[simp, grind =]
theorem hocbfPhi2_apply (m₁ m₂ : ℝ) (α₁ α₁' α₂ : ℝ → ℝ) (dMin : ℝ)
    (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ) (Δf₁ Δf₂ : EuclideanSpace ℝ (Fin 3)) :
    hocbfPhi2 m₁ m₂ α₁ α₁' α₂ dMin x₁ x₂ f₁ f₂ Δf₁ Δf₂ =
      pairwiseSafetyDDot m₁ m₂ x₁ x₂ f₁ f₂ Δf₁ Δf₂ +
        α₁' (pairwiseSafety dMin x₁.pos x₂.pos) * pairwiseSafetyDot x₁.pos x₁.vel x₂.pos x₂.vel +
        α₂ (hocbfPhi1 α₁ dMin x₁ x₂) := rfl

/-- Pairwise high-order safe set `Cᵢⱼᴴ = {(xᵢ, xⱼ) : φ₀,ᵢⱼ ≥ 0, φ₁,ᵢⱼ ≥ 0}`. -/
def PairwiseHighOrderSafeSet (α₁ : ℝ → ℝ) (dMin : ℝ) : Set (QuadrotorState × QuadrotorState) :=
  {p | 0 ≤ hocbfPhi0 dMin p.1.pos p.2.pos ∧ 0 ≤ hocbfPhi1 α₁ dMin p.1 p.2}

theorem pairwiseHighOrderSafeSet_def (α₁ : ℝ → ℝ) (dMin : ℝ) :
    PairwiseHighOrderSafeSet α₁ dMin =
      {p | 0 ≤ hocbfPhi0 dMin p.1.pos p.2.pos ∧ 0 ≤ hocbfPhi1 α₁ dMin p.1 p.2} := rfl

@[simp, grind =]
theorem mem_pairwiseHighOrderSafeSet_iff {α₁ : ℝ → ℝ} {dMin : ℝ}
    {p : QuadrotorState × QuadrotorState} :
    p ∈ PairwiseHighOrderSafeSet α₁ dMin ↔
      0 ≤ hocbfPhi0 dMin p.1.pos p.2.pos ∧ 0 ≤ hocbfPhi1 α₁ dMin p.1 p.2 := Iff.rfl

/-- Aggregated high-order safe set `Cᴴ = ⋂_{(i,j) ∈ E} Cᵢⱼᴴ`. -/
def TeamHighOrderSafeSet {V : Type*} (G : SimpleGraph V) (α₁ : ℝ → ℝ) (dMin : ℝ) :
    Set (V → QuadrotorState) :=
  {x | ∀ i j, G.Adj i j → (x i, x j) ∈ PairwiseHighOrderSafeSet α₁ dMin}

theorem teamHighOrderSafeSet_def {V : Type*} (G : SimpleGraph V) (α₁ : ℝ → ℝ) (dMin : ℝ) :
    TeamHighOrderSafeSet G α₁ dMin =
      {x | ∀ i j, G.Adj i j → (x i, x j) ∈ PairwiseHighOrderSafeSet α₁ dMin} := rfl

@[simp, grind =]
theorem mem_teamHighOrderSafeSet_iff {V : Type*} {G : SimpleGraph V} {α₁ : ℝ → ℝ} {dMin : ℝ}
    {x : V → QuadrotorState} :
    x ∈ TeamHighOrderSafeSet G α₁ dMin ↔
      ∀ i j, G.Adj i j →
        0 ≤ hocbfPhi0 dMin (x i).pos (x j).pos ∧ 0 ≤ hocbfPhi1 α₁ dMin (x i) (x j) :=
  Iff.rfl

end PairwiseSafetyAndHOCBF

/-! ### 4. Decentralized navigation functions and thrust-attitude tracking -/

section NavigationAndTracking

/-- Navigation configuration space
`Q_nav := {g ∈ SE(3)^N : ‖pᵢ - pⱼ‖ > d_nav, ∀ (i,j) ∈ E}`. -/
def NavConfigSpace {V : Type*} (G : SimpleGraph V) (dNav : ℝ) : Set (V → QuadrotorConfig) :=
  {g | (∀ i, IsValidAttitude (g i).attitude) ∧
    ∀ i j, G.Adj i j → dNav < ‖(g i).pos - (g j).pos‖}

theorem navConfigSpace_def {V : Type*} (G : SimpleGraph V) (dNav : ℝ) :
    NavConfigSpace G dNav =
      {g | (∀ i, IsValidAttitude (g i).attitude) ∧
        ∀ i j, G.Adj i j → dNav < ‖(g i).pos - (g j).pos‖} := rfl

@[simp, grind =]
theorem mem_navConfigSpace_iff {V : Type*} {G : SimpleGraph V} {dNav : ℝ}
    {g : V → QuadrotorConfig} :
    g ∈ NavConfigSpace G dNav ↔
      (∀ i, IsValidAttitude (g i).attitude) ∧
        ∀ i j, G.Adj i j → dNav < ‖(g i).pos - (g j).pos‖ := Iff.rfl

/-- Decentralized navigation function properties: nonnegativity on `Q_nav`, vanishing at the
desired configuration `g_{d,i}` when no collision relation is active, exact position gradient
linkage `∇_{pᵢ} ψᵢ(g) = gradPos i g` via `HasGradientAt`, and locality of `gradPos` to `i` and
its graph neighbors. -/
def IsDecentralizedNavFunction {V : Type*} (G : SimpleGraph V) (dNav : ℝ)
    (gDesired : V → QuadrotorConfig)
    (activeRelation : V → (V → QuadrotorConfig) → Prop)
    (ψ : V → (V → QuadrotorConfig) → ℝ)
    (gradPos : V → (V → QuadrotorConfig) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ i, ∀ g ∈ NavConfigSpace G dNav, 0 ≤ ψ i g) ∧
    (∀ i, ∀ g ∈ NavConfigSpace G dNav,
      g i = gDesired i → ¬ activeRelation i g → ψ i g = 0) ∧
    (∀ i, ∀ g ∈ NavConfigSpace G dNav,
      HasGradientAt
        (fun p ↦ ψ i (by classical exact fun k ↦ if k = i then ⟨(g i).attitude, p⟩ else g k))
        (gradPos i g) (g i).pos) ∧
    (∀ i, ∀ g₁ ∈ NavConfigSpace G dNav, ∀ g₂ ∈ NavConfigSpace G dNav,
      g₁ i = g₂ i → (∀ j, G.Adj i j → g₁ j = g₂ j) → gradPos i g₁ = gradPos i g₂)

theorem isDecentralizedNavFunction_def {V : Type*} (G : SimpleGraph V) (dNav : ℝ)
    (gDesired : V → QuadrotorConfig)
    (activeRelation : V → (V → QuadrotorConfig) → Prop)
    (ψ : V → (V → QuadrotorConfig) → ℝ)
    (gradPos : V → (V → QuadrotorConfig) → EuclideanSpace ℝ (Fin 3)) :
    IsDecentralizedNavFunction G dNav gDesired activeRelation ψ gradPos =
      ((∀ i, ∀ g ∈ NavConfigSpace G dNav, 0 ≤ ψ i g) ∧
        (∀ i, ∀ g ∈ NavConfigSpace G dNav,
          g i = gDesired i → ¬ activeRelation i g → ψ i g = 0) ∧
        (∀ i, ∀ g ∈ NavConfigSpace G dNav,
          HasGradientAt
            (fun p ↦ ψ i (by classical exact fun k ↦ if k = i then ⟨(g i).attitude, p⟩ else g k))
            (gradPos i g) (g i).pos) ∧
        (∀ i, ∀ g₁ ∈ NavConfigSpace G dNav, ∀ g₂ ∈ NavConfigSpace G dNav,
          g₁ i = g₂ i → (∀ j, G.Adj i j → g₁ j = g₂ j) → gradPos i g₁ = gradPos i g₂)) := rfl

/-- Representative Rimon–Koditschek-type decentralized navigation potential
`ψᵢ(g) = (γ_{d,i}(gᵢ) + cᵢ(Gᵢ)) / ((γ_{d,i}(gᵢ) + cᵢ(Gᵢ))^κ + Gᵢ)^{1/κ}`. -/
noncomputable def diffeoNavPotential (κ γd cG Gval : ℝ) : ℝ :=
  (γd + cG) / (((γd + cG) ^ κ + Gval) ^ (1 / κ))

theorem diffeoNavPotential_def (κ γd cG Gval : ℝ) :
    diffeoNavPotential κ γd cG Gval =
      (γd + cG) / (((γd + cG) ^ κ + Gval) ^ (1 / κ)) := rfl

@[simp, grind =]
theorem diffeoNavPotential_apply (κ γd cG Gval : ℝ) :
    diffeoNavPotential κ γd cG Gval =
      (γd + cG) / (((γd + cG) ^ κ + Gval) ^ (1 / κ)) := rfl

/-- Ideal translational feedback force induced by the decentralized navigation function:
`Fᵢ^{nav}(x) := -k_p ∇_{pᵢ} ψᵢ(g) - k_v vᵢ`. -/
noncomputable def navForce {V : Type*} (kp kv : ℝ)
    (gradPos : V → (V → QuadrotorConfig) → EuclideanSpace ℝ (Fin 3))
    (i : V) (x : V → QuadrotorState) : EuclideanSpace ℝ (Fin 3) :=
  (-kp) • gradPos i (fun k ↦ (x k).config) - kv • (x i).vel

theorem navForce_def {V : Type*} (kp kv : ℝ)
    (gradPos : V → (V → QuadrotorConfig) → EuclideanSpace ℝ (Fin 3))
    (i : V) (x : V → QuadrotorState) :
    navForce kp kv gradPos i x =
      (-kp) • gradPos i (fun k ↦ (x k).config) - kv • (x i).vel := rfl

@[simp, grind =]
theorem navForce_apply {V : Type*} (kp kv : ℝ)
    (gradPos : V → (V → QuadrotorConfig) → EuclideanSpace ℝ (Fin 3))
    (i : V) (x : V → QuadrotorState) :
    navForce kp kv gradPos i x =
      (-kp) • gradPos i (fun k ↦ (x k).config) - kv • (x i).vel := rfl

/-- Fully actuated reference closed-loop translational dynamics `mᵢ v̇ᵢ = Fᵢ^{nav}(x)` for
agent `i` along a team trajectory `x`. -/
def IsFullyActuatedRefDynamics {V : Type*} (mass : ℝ)
    (forceNav : (V → QuadrotorState) → EuclideanSpace ℝ (Fin 3))
    (i : V) (x : ℝ → V → QuadrotorState) (t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ (x s i).vel) ((1 / mass) • forceNav (x t)) t

theorem isFullyActuatedRefDynamics_def {V : Type*} (mass : ℝ)
    (forceNav : (V → QuadrotorState) → EuclideanSpace ℝ (Fin 3))
    (i : V) (x : ℝ → V → QuadrotorState) (t : ℝ) :
    IsFullyActuatedRefDynamics mass forceNav i x t =
      HasDerivAt (fun s ↦ (x s i).vel) ((1 / mass) • forceNav (x t)) t := rfl

@[simp, grind =]
theorem isFullyActuatedRefDynamics_iff {V : Type*} {mass : ℝ}
    {forceNav : (V → QuadrotorState) → EuclideanSpace ℝ (Fin 3)}
    {i : V} {x : ℝ → V → QuadrotorState} {t : ℝ} :
    IsFullyActuatedRefDynamics mass forceNav i x t ↔
      HasDerivAt (fun s ↦ (x s i).vel) ((1 / mass) • forceNav (x t)) t := Iff.rfl

/-- Desired total acceleration `a_{d,i}(x) := (1/mᵢ)(Fᵢ^{nav}(x) - μ_{f,i}(xᵢ)) - g`. -/
noncomputable def desiredAccel {V : Type*} (params : QuadrotorParams)
    (forceNav : (V → QuadrotorState) → EuclideanSpace ℝ (Fin 3))
    (meanForce : QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (i : V) (x : V → QuadrotorState) : EuclideanSpace ℝ (Fin 3) :=
  (1 / params.mass) • (forceNav x - meanForce (x i)) - params.gravity

theorem desiredAccel_def {V : Type*} (params : QuadrotorParams)
    (forceNav : (V → QuadrotorState) → EuclideanSpace ℝ (Fin 3))
    (meanForce : QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (i : V) (x : V → QuadrotorState) :
    desiredAccel params forceNav meanForce i x =
      (1 / params.mass) • (forceNav x - meanForce (x i)) - params.gravity := rfl

@[simp, grind =]
theorem desiredAccel_apply {V : Type*} (params : QuadrotorParams)
    (forceNav : (V → QuadrotorState) → EuclideanSpace ℝ (Fin 3))
    (meanForce : QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (i : V) (x : V → QuadrotorState) :
    desiredAccel params forceNav meanForce i x =
      (1 / params.mass) • (forceNav x - meanForce (x i)) - params.gravity := rfl

/-- Desired unit thrust direction `b_{3c,i}(x) := a_{d,i}(x) / ‖a_{d,i}(x)‖`. -/
noncomputable def desiredThrustDir (aDes : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖aDes‖⁻¹) • aDes

theorem desiredThrustDir_def (aDes : EuclideanSpace ℝ (Fin 3)) :
    desiredThrustDir aDes = (‖aDes‖⁻¹) • aDes := rfl

@[simp, grind =]
theorem desiredThrustDir_apply (aDes : EuclideanSpace ℝ (Fin 3)) :
    desiredThrustDir aDes = (‖aDes‖⁻¹) • aDes := rfl

/-- Nominal scalar thrust `fᵢ^{nom} = mᵢ a_{d,i}ᵀ Rᵢ e₃`. -/
noncomputable def nominalThrust (mass : ℝ) (aDes : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  mass * inner ℝ aDes (rotAct R e3Vec)

theorem nominalThrust_def (mass : ℝ) (aDes : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    nominalThrust mass aDes R = mass * inner ℝ aDes (rotAct R e3Vec) := rfl

@[simp, grind =]
theorem nominalThrust_apply (mass : ℝ) (aDes : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    nominalThrust mass aDes R = mass * inner ℝ aDes (rotAct R e3Vec) := rfl

/-- Geometric attitude tracking error `e_{R,i} = (1/2) (R_{c,i}ᵀ Rᵢ - Rᵢᵀ R_{c,i})ᵛ` on `SO(3)`. -/
noncomputable def attitudeTrackingError
    (R Rc : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Dynamics.skewAxialVec ((1 / 2 : ℝ) • (Rcᵀ * R - Rᵀ * Rc)))

theorem attitudeTrackingError_def (R Rc : Matrix (Fin 3) (Fin 3) ℝ) :
    attitudeTrackingError R Rc =
      WithLp.toLp 2 (Dynamics.skewAxialVec ((1 / 2 : ℝ) • (Rcᵀ * R - Rᵀ * Rc))) := rfl

@[simp, grind =]
theorem attitudeTrackingError_apply (R Rc : Matrix (Fin 3) (Fin 3) ℝ) :
    attitudeTrackingError R Rc =
      WithLp.toLp 2 (Dynamics.skewAxialVec ((1 / 2 : ℝ) • (Rcᵀ * R - Rᵀ * Rc))) := rfl

/-- Geometric body angular-velocity tracking error `e_{Ω,i} = Ωᵢ - Rᵢᵀ R_{c,i} Ω_{c,i}`. -/
noncomputable def angVelTrackingError
    (R Rc : Matrix (Fin 3) (Fin 3) ℝ)
    (Omega OmegaC : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Omega - WithLp.toLp 2 ((Rᵀ * Rc) *ᵥ OmegaC.ofLp)

theorem angVelTrackingError_def (R Rc : Matrix (Fin 3) (Fin 3) ℝ)
    (Omega OmegaC : EuclideanSpace ℝ (Fin 3)) :
    angVelTrackingError R Rc Omega OmegaC =
      Omega - WithLp.toLp 2 ((Rᵀ * Rc) *ᵥ OmegaC.ofLp) := rfl

@[simp, grind =]
theorem angVelTrackingError_apply (R Rc : Matrix (Fin 3) (Fin 3) ℝ)
    (Omega OmegaC : EuclideanSpace ℝ (Fin 3)) :
    angVelTrackingError R Rc Omega OmegaC =
      Omega - WithLp.toLp 2 ((Rᵀ * Rc) *ᵥ OmegaC.ofLp) := rfl

/-- Geometric attitude tracking torque
`τᵢ^{nom} = -k_R e_{R,i} - k_Ω e_{Ω,i} + Ωᵢ × Jᵢ Ωᵢ - Jᵢ(Ω̂ᵢ Rᵢᵀ R_{c,i} Ω_{c,i} -`
`Rᵢᵀ R_{c,i} Ω̇_{c,i}) - μ_{τ,i}(xᵢ)`. -/
noncomputable def nominalTorque (kR kOmega : ℝ) (params : QuadrotorParams)
    (meanTorque : QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (xi : QuadrotorState) (Rc : Matrix (Fin 3) (Fin 3) ℝ)
    (OmegaC OmegaCDot : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let eR := attitudeTrackingError xi.attitude Rc
  let eOmega := angVelTrackingError xi.attitude Rc xi.angVel OmegaC
  let coriolis := WithLp.toLp 2 (xi.angVel.ofLp ⨯₃ (params.inertia *ᵥ xi.angVel.ofLp))
  let ff := WithLp.toLp 2 (params.inertia *ᵥ
    ((TauCeti.crossProductMatrix ℝ xi.angVel.ofLp * (xi.attitudeᵀ * Rc)) *ᵥ OmegaC.ofLp -
      (xi.attitudeᵀ * Rc) *ᵥ OmegaCDot.ofLp))
  (-kR) • eR - kOmega • eOmega + coriolis - ff - meanTorque xi

theorem nominalTorque_def (kR kOmega : ℝ) (params : QuadrotorParams)
    (meanTorque : QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (xi : QuadrotorState) (Rc : Matrix (Fin 3) (Fin 3) ℝ)
    (OmegaC OmegaCDot : EuclideanSpace ℝ (Fin 3)) :
    nominalTorque kR kOmega params meanTorque xi Rc OmegaC OmegaCDot =
      let eR := attitudeTrackingError xi.attitude Rc
      let eOmega := angVelTrackingError xi.attitude Rc xi.angVel OmegaC
      let coriolis := WithLp.toLp 2 (xi.angVel.ofLp ⨯₃ (params.inertia *ᵥ xi.angVel.ofLp))
      let ff := WithLp.toLp 2 (params.inertia *ᵥ
        ((TauCeti.crossProductMatrix ℝ xi.angVel.ofLp * (xi.attitudeᵀ * Rc)) *ᵥ OmegaC.ofLp -
          (xi.attitudeᵀ * Rc) *ᵥ OmegaCDot.ofLp))
      (-kR) • eR - kOmega • eOmega + coriolis - ff - meanTorque xi := rfl

/-- Nominal control input `uᵢ^{nom} = (fᵢ^{nom}, τᵢ^{nom})`. -/
noncomputable def nominalInput (fNom : ℝ) (tauNom : EuclideanSpace ℝ (Fin 3)) : QuadrotorInput :=
  ⟨fNom, tauNom⟩

theorem nominalInput_def (fNom : ℝ) (tauNom : EuclideanSpace ℝ (Fin 3)) :
    nominalInput fNom tauNom = ⟨fNom, tauNom⟩ := rfl

@[simp, grind =]
theorem nominalInput_thrust (fNom : ℝ) (tauNom : EuclideanSpace ℝ (Fin 3)) :
    (nominalInput fNom tauNom).thrust = fNom := rfl

@[simp, grind =]
theorem nominalInput_torque (fNom : ℝ) (tauNom : EuclideanSpace ℝ (Fin 3)) :
    (nominalInput fNom tauNom).torque = tauNom := rfl

/-- Translational GP force-estimation residual `eᵢ^{GP}(xᵢ) := Δ_{f,i}(xᵢ) - μ_{f,i}(xᵢ)`. -/
noncomputable def gpForceError
    (forceDist meanForce : QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (xi : QuadrotorState) : EuclideanSpace ℝ (Fin 3) :=
  forceDist xi - meanForce xi

theorem gpForceError_def
    (forceDist meanForce : QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (xi : QuadrotorState) :
    gpForceError forceDist meanForce xi = forceDist xi - meanForce xi := rfl

@[simp, grind =]
theorem gpForceError_apply
    (forceDist meanForce : QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (xi : QuadrotorState) :
    gpForceError forceDist meanForce xi = forceDist xi - meanForce xi := rfl

/-- Attitude-underactuation implementation error
`eᵢ^{att}(x) := mᵢ [(a_{d,i}ᵀ Rᵢ e₃) Rᵢ e₃ - a_{d,i}]`. -/
noncomputable def attitudeImplError (mass : ℝ) (aDes : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mass • (inner ℝ aDes (rotAct R e3Vec) • rotAct R e3Vec - aDes)

theorem attitudeImplError_def (mass : ℝ) (aDes : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    attitudeImplError mass aDes R =
      mass • (inner ℝ aDes (rotAct R e3Vec) • rotAct R e3Vec - aDes) := rfl

@[simp, grind =]
theorem attitudeImplError_apply (mass : ℝ) (aDes : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    attitudeImplError mass aDes R =
      mass • (inner ℝ aDes (rotAct R e3Vec) • rotAct R e3Vec - aDes) := rfl

end NavigationAndTracking

/-! ### 5. GP uncertainty bounds and aggregated robust HOCBF-QP -/

section RobustHOCBFQP

/-- High-probability confidence event `Eᵢ` for agent `i`:
`{ω ∈ Ω | ∀ xᵢ ∈ Xᵢ, ‖Δ_{f,i}(ω, xᵢ) - μ_{f,i}(xᵢ)‖ ≤ Δ̄ᵢ(xᵢ)}`. -/
def gpConfidenceEvent {Ω : Type*}
    (forceDist : Ω → QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (meanForce : QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (forceBound : QuadrotorState → ℝ) (domain : Set QuadrotorState) : Set Ω :=
  {ω | ∀ xi ∈ domain, ‖forceDist ω xi - meanForce xi‖ ≤ forceBound xi}

theorem gpConfidenceEvent_def {Ω : Type*}
    (forceDist : Ω → QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (meanForce : QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (forceBound : QuadrotorState → ℝ) (domain : Set QuadrotorState) :
    gpConfidenceEvent forceDist meanForce forceBound domain =
      {ω | ∀ xi ∈ domain, ‖forceDist ω xi - meanForce xi‖ ≤ forceBound xi} := rfl

@[simp, grind =]
theorem mem_gpConfidenceEvent_iff {Ω : Type*}
    {forceDist : Ω → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {meanForce : QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {forceBound : QuadrotorState → ℝ} {domain : Set QuadrotorState} {ω : Ω} :
    ω ∈ gpConfidenceEvent forceDist meanForce forceBound domain ↔
      ∀ xi ∈ domain, ‖forceDist ω xi - meanForce xi‖ ≤ forceBound xi := Iff.rfl

/-- Joint GP confidence event `E_{GP} := ⋂_{i ∈ V} Eᵢ`. -/
def teamGPConfidenceEvent {Ω V : Type*}
    (forceDist : V → Ω → QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (forceBound : V → QuadrotorState → ℝ) (domain : V → Set QuadrotorState) : Set Ω :=
  ⋂ i : V, gpConfidenceEvent (forceDist i) (meanForce i) (forceBound i) (domain i)

theorem teamGPConfidenceEvent_def {Ω V : Type*}
    (forceDist : V → Ω → QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (forceBound : V → QuadrotorState → ℝ) (domain : V → Set QuadrotorState) :
    teamGPConfidenceEvent forceDist meanForce forceBound domain =
      ⋂ i : V, gpConfidenceEvent (forceDist i) (meanForce i) (forceBound i) (domain i) := rfl

@[simp, grind =]
theorem mem_teamGPConfidenceEvent_iff {Ω V : Type*}
    {forceDist : V → Ω → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {forceBound : V → QuadrotorState → ℝ} {domain : V → Set QuadrotorState} {ω : Ω} :
    ω ∈ teamGPConfidenceEvent forceDist meanForce forceBound domain ↔
      ∀ i, ω ∈ gpConfidenceEvent (forceDist i) (meanForce i) (forceBound i) (domain i) :=
  Set.mem_iInter

/-- Agent-wise GP translational force confidence bound: for each `i ∈ V`, `Δ̄ᵢ(xᵢ) ≥ 0` on `Xᵢ`,
`δᵢ ∈ (0, 1)`, `Eᵢ` is measurable, and `P(Eᵢ) ≥ 1 - δᵢ`. -/
def HasGPForceBound {Ω V : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (forceDist : V → Ω → QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (forceBound : V → QuadrotorState → ℝ) (domain : V → Set QuadrotorState)
    (δ : V → ℝ) : Prop :=
  ∀ i, 0 < δ i ∧ δ i < 1 ∧
    (∀ xi ∈ domain i, 0 ≤ forceBound i xi) ∧
    MeasurableSet (gpConfidenceEvent (forceDist i) (meanForce i) (forceBound i) (domain i)) ∧
    1 - δ i ≤ P.real (gpConfidenceEvent (forceDist i) (meanForce i) (forceBound i) (domain i))

theorem hasGPForceBound_def {Ω V : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (forceDist : V → Ω → QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (forceBound : V → QuadrotorState → ℝ) (domain : V → Set QuadrotorState)
    (δ : V → ℝ) :
    HasGPForceBound P forceDist meanForce forceBound domain δ =
      (∀ i, 0 < δ i ∧ δ i < 1 ∧
        (∀ xi ∈ domain i, 0 ≤ forceBound i xi) ∧
        MeasurableSet (gpConfidenceEvent (forceDist i) (meanForce i) (forceBound i) (domain i)) ∧
        1 - δ i ≤
          P.real (gpConfidenceEvent (forceDist i) (meanForce i) (forceBound i) (domain i))) := rfl

/-- Learned relative acceleration `âᵢⱼ` using GP mean predictions `μ_{f,i}`, `μ_{f,j}`. -/
noncomputable def learnedRelAccel (m₁ m₂ : ℝ) (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ)
    (μf₁ μf₂ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  relAcceleration m₁ m₂ x₁ x₂ f₁ f₂ μf₁ μf₂

theorem learnedRelAccel_def (m₁ m₂ : ℝ) (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ)
    (μf₁ μf₂ : EuclideanSpace ℝ (Fin 3)) :
    learnedRelAccel m₁ m₂ x₁ x₂ f₁ f₂ μf₁ μf₂ =
      relAcceleration m₁ m₂ x₁ x₂ f₁ f₂ μf₁ μf₂ := rfl

@[simp, grind =]
theorem learnedRelAccel_apply (m₁ m₂ : ℝ) (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ)
    (μf₁ μf₂ : EuclideanSpace ℝ (Fin 3)) :
    learnedRelAccel m₁ m₂ x₁ x₂ f₁ f₂ μf₁ μf₂ =
      (f₁ / m₁) • rotAct x₁.attitude e3Vec - (f₂ / m₂) • rotAct x₂.attitude e3Vec +
        (1 / m₁) • μf₁ - (1 / m₂) • μf₂ := rfl

/-- Learned second-order safety derivative estimate `ĥ̈ᵢⱼ(x, f)`. -/
noncomputable def learnedPairwiseSafetyDDot (m₁ m₂ : ℝ) (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ)
    (μf₁ μf₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  pairwiseSafetyDDot m₁ m₂ x₁ x₂ f₁ f₂ μf₁ μf₂

theorem learnedPairwiseSafetyDDot_def (m₁ m₂ : ℝ) (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ)
    (μf₁ μf₂ : EuclideanSpace ℝ (Fin 3)) :
    learnedPairwiseSafetyDDot m₁ m₂ x₁ x₂ f₁ f₂ μf₁ μf₂ =
      pairwiseSafetyDDot m₁ m₂ x₁ x₂ f₁ f₂ μf₁ μf₂ := rfl

@[simp, grind =]
theorem learnedPairwiseSafetyDDot_apply (m₁ m₂ : ℝ) (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ)
    (μf₁ μf₂ : EuclideanSpace ℝ (Fin 3)) :
    learnedPairwiseSafetyDDot m₁ m₂ x₁ x₂ f₁ f₂ μf₁ μf₂ =
      2 * ‖x₁.vel - x₂.vel‖ ^ 2 +
        2 * inner ℝ (x₁.pos - x₂.pos) (learnedRelAccel m₁ m₂ x₁ x₂ f₁ f₂ μf₁ μf₂) := rfl

/-- Learned second-order HOCBF expression `φ̂₂,ᵢⱼ(x, f)`. -/
noncomputable def learnedHocbfPhi2 (m₁ m₂ : ℝ) (α₁ α₁' α₂ : ℝ → ℝ) (dMin : ℝ)
    (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ) (μf₁ μf₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  hocbfPhi2 m₁ m₂ α₁ α₁' α₂ dMin x₁ x₂ f₁ f₂ μf₁ μf₂

theorem learnedHocbfPhi2_def (m₁ m₂ : ℝ) (α₁ α₁' α₂ : ℝ → ℝ) (dMin : ℝ)
    (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ) (μf₁ μf₂ : EuclideanSpace ℝ (Fin 3)) :
    learnedHocbfPhi2 m₁ m₂ α₁ α₁' α₂ dMin x₁ x₂ f₁ f₂ μf₁ μf₂ =
      hocbfPhi2 m₁ m₂ α₁ α₁' α₂ dMin x₁ x₂ f₁ f₂ μf₁ μf₂ := rfl

@[simp, grind =]
theorem learnedHocbfPhi2_apply (m₁ m₂ : ℝ) (α₁ α₁' α₂ : ℝ → ℝ) (dMin : ℝ)
    (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ) (μf₁ μf₂ : EuclideanSpace ℝ (Fin 3)) :
    learnedHocbfPhi2 m₁ m₂ α₁ α₁' α₂ dMin x₁ x₂ f₁ f₂ μf₁ μf₂ =
      learnedPairwiseSafetyDDot m₁ m₂ x₁ x₂ f₁ f₂ μf₁ μf₂ +
        α₁' (pairwiseSafety dMin x₁.pos x₂.pos) * pairwiseSafetyDot x₁.pos x₁.vel x₂.pos x₂.vel +
        α₂ (hocbfPhi1 α₁ dMin x₁ x₂) := rfl

/-- Pairwise GP robustness margin `ρᵢⱼ(x) := 2 ‖pᵢ - pⱼ‖ (Δ̄ᵢ(xᵢ)/mᵢ + Δ̄ⱼ(xⱼ)/mⱼ)`. -/
noncomputable def hocbfRobustnessMargin (m₁ m₂ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3))
    (bound₁ bound₂ : ℝ) : ℝ :=
  2 * ‖p₁ - p₂‖ * (bound₁ / m₁ + bound₂ / m₂)

theorem hocbfRobustnessMargin_def (m₁ m₂ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3))
    (bound₁ bound₂ : ℝ) :
    hocbfRobustnessMargin m₁ m₂ p₁ p₂ bound₁ bound₂ =
      2 * ‖p₁ - p₂‖ * (bound₁ / m₁ + bound₂ / m₂) := rfl

@[simp, grind =]
theorem hocbfRobustnessMargin_apply (m₁ m₂ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3))
    (bound₁ bound₂ : ℝ) :
    hocbfRobustnessMargin m₁ m₂ p₁ p₂ bound₁ bound₂ =
      2 * ‖p₁ - p₂‖ * (bound₁ / m₁ + bound₂ / m₂) := rfl

/-- Admissible thrust box `F := ∏_{i ∈ V} [fᵢ^{min}, fᵢ^{max}]`. -/
def thrustBoxSet {V : Type*} (fMin fMax : V → ℝ) : Set (V → ℝ) :=
  {f | ∀ i, fMin i ≤ f i ∧ f i ≤ fMax i}

theorem thrustBoxSet_def {V : Type*} (fMin fMax : V → ℝ) :
    thrustBoxSet fMin fMax = {f | ∀ i, fMin i ≤ f i ∧ f i ≤ fMax i} := rfl

@[simp, grind =]
theorem mem_thrustBoxSet_iff {V : Type*} {fMin fMax f : V → ℝ} :
    f ∈ thrustBoxSet fMin fMax ↔ ∀ i, fMin i ≤ f i ∧ f i ≤ fMax i := Iff.rfl

/-- Aggregated quadratic program objective `(1/2) ∑_{i ∈ V} (fᵢ - fᵢ^{nom})²`. -/
noncomputable def aggQPObjective {V : Type*} [Fintype V] (fNom f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, (f i - fNom i) ^ 2

theorem aggQPObjective_def {V : Type*} [Fintype V] (fNom f : V → ℝ) :
    aggQPObjective fNom f = (1 / 2 : ℝ) * ∑ i : V, (f i - fNom i) ^ 2 := rfl

@[simp, grind =]
theorem aggQPObjective_apply {V : Type*} [Fintype V] (fNom f : V → ℝ) :
    aggQPObjective fNom f = (1 / 2 : ℝ) * ∑ i : V, (f i - fNom i) ^ 2 := rfl

/-- Feasible set of the aggregated robust HOCBF quadratic program at state `x`:
thrust bounds `f ∈ F` and pairwise tightened constraints `φ̂₂,ᵢⱼ(x, f) ≥ ρᵢⱼ(x)`. -/
def aggQPFeasibleSet {V : Type*} (G : SimpleGraph V) (m : V → ℝ)
    (α₁ α₁' α₂ : ℝ → ℝ) (dMin : ℝ) (fMin fMax : V → ℝ)
    (meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (forceBound : V → QuadrotorState → ℝ) (x : V → QuadrotorState) : Set (V → ℝ) :=
  {f ∈ thrustBoxSet fMin fMax |
    ∀ i j, G.Adj i j →
      hocbfRobustnessMargin (m i) (m j) (x i).pos (x j).pos
        (forceBound i (x i)) (forceBound j (x j)) ≤
        learnedHocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j) (f i) (f j)
          (meanForce i (x i)) (meanForce j (x j))}

theorem aggQPFeasibleSet_def {V : Type*} (G : SimpleGraph V) (m : V → ℝ)
    (α₁ α₁' α₂ : ℝ → ℝ) (dMin : ℝ) (fMin fMax : V → ℝ)
    (meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (forceBound : V → QuadrotorState → ℝ) (x : V → QuadrotorState) :
    aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x =
      {f ∈ thrustBoxSet fMin fMax |
        ∀ i j, G.Adj i j →
          hocbfRobustnessMargin (m i) (m j) (x i).pos (x j).pos
            (forceBound i (x i)) (forceBound j (x j)) ≤
            learnedHocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j) (f i) (f j)
              (meanForce i (x i)) (meanForce j (x j))} := rfl

@[simp, grind =]
theorem mem_aggQPFeasibleSet_iff {V : Type*} {G : SimpleGraph V} {m : V → ℝ}
    {α₁ α₁' α₂ : ℝ → ℝ} {dMin : ℝ} {fMin fMax : V → ℝ}
    {meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {forceBound : V → QuadrotorState → ℝ} {x : V → QuadrotorState} {f : V → ℝ} :
    f ∈ aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x ↔
      f ∈ thrustBoxSet fMin fMax ∧
        ∀ i j, G.Adj i j →
          hocbfRobustnessMargin (m i) (m j) (x i).pos (x j).pos
            (forceBound i (x i)) (forceBound j (x j)) ≤
            learnedHocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j) (f i) (f j)
              (meanForce i (x i)) (meanForce j (x j)) := Iff.rfl

/-- Global minimizer predicate for the aggregated robust HOCBF quadratic program. -/
def IsAggregatedQPMinimizer {V : Type*} [Fintype V] (G : SimpleGraph V) (m : V → ℝ)
    (α₁ α₁' α₂ : ℝ → ℝ) (dMin : ℝ) (fMin fMax : V → ℝ)
    (meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (forceBound : V → QuadrotorState → ℝ) (x : V → QuadrotorState)
    (fNom fStar : V → ℝ) : Prop :=
  fStar ∈ aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x ∧
    ∀ f ∈ aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x,
      aggQPObjective fNom fStar ≤ aggQPObjective fNom f

theorem isAggregatedQPMinimizer_def {V : Type*} [Fintype V] (G : SimpleGraph V) (m : V → ℝ)
    (α₁ α₁' α₂ : ℝ → ℝ) (dMin : ℝ) (fMin fMax : V → ℝ)
    (meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (forceBound : V → QuadrotorState → ℝ) (x : V → QuadrotorState)
    (fNom fStar : V → ℝ) :
    IsAggregatedQPMinimizer G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x fNom fStar =
      (fStar ∈ aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x ∧
        ∀ f ∈ aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x,
          aggQPObjective fNom fStar ≤ aggQPObjective fNom f) := rfl

@[simp, grind =]
theorem isAggregatedQPMinimizer_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {m : V → ℝ}
    {α₁ α₁' α₂ : ℝ → ℝ} {dMin : ℝ} {fMin fMax : V → ℝ}
    {meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {forceBound : V → QuadrotorState → ℝ} {x : V → QuadrotorState}
    {fNom fStar : V → ℝ} :
    IsAggregatedQPMinimizer G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x fNom fStar ↔
      fStar ∈ aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x ∧
        ∀ f ∈ aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x,
          aggQPObjective fNom fStar ≤ aggQPObjective fNom f := Iff.rfl

/-- Safe applied input `uᵢ⋆ = (fᵢ⋆, τᵢ^{nom})`. -/
noncomputable def safeAppliedInput (fStar : ℝ) (tauNom : EuclideanSpace ℝ (Fin 3)) :
    QuadrotorInput :=
  ⟨fStar, tauNom⟩

theorem safeAppliedInput_def (fStar : ℝ) (tauNom : EuclideanSpace ℝ (Fin 3)) :
    safeAppliedInput fStar tauNom = ⟨fStar, tauNom⟩ := rfl

@[simp, grind =]
theorem safeAppliedInput_thrust (fStar : ℝ) (tauNom : EuclideanSpace ℝ (Fin 3)) :
    (safeAppliedInput fStar tauNom).thrust = fStar := rfl

@[simp, grind =]
theorem safeAppliedInput_torque (fStar : ℝ) (tauNom : EuclideanSpace ℝ (Fin 3)) :
    (safeAppliedInput fStar tauNom).torque = tauNom := rfl

end RobustHOCBFQP

end Papers.arxiv_2608_13507
