module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Hajieghrary, Paul Schmitt, "Passive
   Fault Tolerance through Tension-to-Thrust Feed-Forward: Hybrid Input-to-State Stability for
   Decentralized Multi-UAV Slung-Load Transport under Abrupt Cable Severance", arXiv:2605.05339
   (v1), https://arxiv.org/abs/2605.05339. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.CrossProduct
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.CoordinateRotation
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.LyapunovComparison
public import PaperLib.Dynamics.HybridSystem.TimeDomain
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Problem Statement, Plant Dynamics, Fault Model, and Taut-Cable Reduction

Formalization of Section II and Figure 1 of Hajieghrary and Schmitt (2026): multi-UAV slung-load
plant dynamics, unilateral cable complementarity, abrupt cable-severance fault schedules with
pendulum-period dwell time, decentralized causal local controller class, 3D lemniscate reference
trajectory, Kelvin--Voigt bead-chain discretization, the taut-cable reduction theorem, and the
fault-tolerant decentralized aerial transport problem.

## Main declarations & source correspondence

* `Section_II_Problem_Statement.tex` (lines 1--201) and `fig_physical_setup.tex`.
* `\label{eq:tension-def}`, `\label{eq:complementarity}`: `TransportPlant`, `DroneState`,
  `PayloadState`, `PlantState`, `cableTension`, `cableLength`, `IsCableComplementarity`,
  `IsCableComplementarity.eq_zero_of_lt`, `IsCableComplementarity.eq_of_pos`.
* `\label{eq:drone-eom}`, `\label{eq:disturbance-set}`: `unitE3`,
  `rotMatMulVec`, `IsDroneTranslationalEOM`, `IsDroneRotationalEOM`,
  `IsDroneRotationalEOM.skew_tangent`, `IsPayloadTranslationalEOM`, `IsAdmissibleDisturbance`.
* `\label{eq:fault-tension-zero}`,
  `\label{eq:fault-schedule-set}`: `pendulumPeriod`, `survivorSetAt`, `FaultSchedule`,
  `FaultSchedule.injective_iStar`, `FaultSchedule.two_le_card_survivorSetAt`,
  `FaultSchedule.survivorSetAt_transition`, `FaultSchedule.paddedEventSchedule`,
  `FaultSchedule.postFirstFaultSchedule`.
* `\label{eq:info-set}`, `\label{eq:controller-map}`: `LocalObservation`, `IsInActuatorSet`,
  `IsCausalLocalController`.
* `\label{eq:lemniscate}`: `lemniscatePhase`, `lemniscateRef`, `contDiff_lemniscateRef`,
  `lemniscateRef_horiz_sq_le`, `lemniscateRef_horiz_norm_le`, `norm_lemniscateRef_le`.
* `\label{eq:tau-rope}`,
  `\label{eq:reduction-error}`: `ropeTimescale`, `timescaleRatio`, `effectiveRopeStiffness`,
  `quasiStaticTension`, `poissonTridiag_coercive`, `quasiStaticBeadPos`, `shapeModeEnergy`,
  `augmentedShapeEnergy`, `SlackExcursionDomain`, `tautCableReduction_theorem`.
* `\label{eq:tension-postfault-N}`,
  `\label{eq:tension-error-state}`: `postFaultLoad`, `HasActuatorMargin`, `IsClosedLoopTrajectory`,
  `IsFaultTolerantTransport`, `canonicalTransportPlant`, `canonicalDualFaultSchedule`,
  `isClosedLoopTrajectory_hover_witness`.
## Proof notes
In the proof of Theorem 1 (`Section_II_Problem_Statement.tex`, line 153), the raw shape-mode
mechanical energy $W = \frac{1}{2}\dot{\tilde{\mathbf{q}}}^\top M_b \dot{\tilde{\mathbf{q}}} +
\frac{1}{2}\tilde{\mathbf{q}}^\top K_b \tilde{\mathbf{q}}$ has zero time derivative at velocity
turning points $\dot{\tilde{\mathbf{q}}} = 0$. Augmenting $W$ with the standard cross-term
$\varepsilon m_{\mathrm{bead}} \tilde{\mathbf{q}}^\top \dot{\tilde{\mathbf{q}}}$
(`augmentedShapeEnergy`) yields a strict quadratic Lyapunov differential inequality and establishes
`tautCableReduction_theorem` directly.
-/
@[expose] public section
open Filter Matrix Set Topology PaperLib
namespace Papers.arxiv_2605_05339

/-! ### 1. Plant Parameters, States, and Unilateral Cable Complementarity -/
section PlantAndComplementarity
/-- Physical and actuator parameters of the multi-UAV slung-load transport plant. -/
@[ext] structure TransportPlant where
  /-- Number of quadrotor vehicles `N ≥ 2`. -/
  N : ℕ
  hN : 2 ≤ N
  /-- Vehicle masses `m_i > 0`. -/
  mDrone : Fin N → ℝ
  hmDrone : ∀ i, 0 < mDrone i
  /-- Diagonal body-frame inertia entries `J_i` for each vehicle. -/
  inertiaDiag : Fin N → EuclideanSpace ℝ (Fin 3)
  hInertia : ∀ i j, 0 < inertiaDiag i j
  /-- Point-mass payload mass `m_L > 0`. -/
  mPayload : ℝ
  hmPayload : 0 < mPayload
  /-- Gravitational acceleration `g > 0`. -/
  g : ℝ
  hg : 0 < g
  /-- Nominal cable rest length `L > 0`. -/
  L : ℝ
  hL : 0 < L
  /-- Lower thrust bound `f_min`. -/
  fMin : ℝ
  /-- Upper thrust bound `f_max > f_min`. -/
  fMax : ℝ
  /-- Symmetric body torque bound `τ_max > 0`. -/
  tauMax : ℝ
  /-- Uniform admissible wind-disturbance norm bound `W_max ≥ 0`. -/
  wMax : ℝ
  /-- Post-fault actuator headroom fraction `κ_act ∈ (0, 1)`. -/
  kappaAct : ℝ
  hfBounds : fMin < fMax
  hTauMax : 0 < tauMax
  hWMax : 0 ≤ wMax
  hKappaAct : 0 < kappaAct ∧ kappaAct < 1
/-- State `x_i = (p_i, v_i, R_i, ω_i)` of an individual quadrotor UAV in world/body frames. -/
@[ext] structure DroneState where
  /-- World-frame vehicle position `p_i`. -/
  pos : EuclideanSpace ℝ (Fin 3)
  /-- World-frame vehicle velocity `v_i`. -/
  vel : EuclideanSpace ℝ (Fin 3)
  /-- Body-to-world rotation matrix `R_i ∈ SO(3)`. -/
  att : Matrix.specialOrthogonalGroup (Fin 3) ℝ
  /-- Body-frame angular velocity `ω_i`. -/
  omega : EuclideanSpace ℝ (Fin 3)
/-- State `x_L = (p_L, v_L)` of the point-mass payload in the world frame. -/
@[ext] structure PayloadState where
  /-- World-frame payload position `p_L`. -/
  pos : EuclideanSpace ℝ (Fin 3)
  /-- World-frame payload velocity `v_L`. -/
  vel : EuclideanSpace ℝ (Fin 3)
/-- Full plant state `x = (x_N, x_L)` combining all `N` quadrotors and the payload. -/
@[ext] structure PlantState (N : ℕ) where
  /-- Individual quadrotor states `x_i`. -/
  drone : Fin N → DroneState
  /-- Point-mass payload state `x_L`. -/
  payload : PayloadState
/-- Scalar cable tension `T_i = ‖T_i^W‖` from the world-frame cable force vector. -/
noncomputable def cableTension (Tvec : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖Tvec‖
lemma cableTension_def (Tvec : EuclideanSpace ℝ (Fin 3)) : cableTension Tvec = ‖Tvec‖ := rfl
@[simp, grind =] lemma cableTension_apply (Tvec : EuclideanSpace ℝ (Fin 3)) :
    cableTension Tvec = ‖Tvec‖ := rfl
/-- Scalar cable tension is always nonnegative. -/
theorem cableTension_nonneg (Tvec : EuclideanSpace ℝ (Fin 3)) : 0 ≤ cableTension Tvec :=
  norm_nonneg Tvec
/-- Instantaneous Euclidean cable length `ℓ_i = ‖p_{a,i} - p_{b,i}‖` between attachment points. -/
noncomputable def cableLength (pDrone pPayload : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖pDrone - pPayload‖
lemma cableLength_def (pDrone pPayload : EuclideanSpace ℝ (Fin 3)) :
    cableLength pDrone pPayload = ‖pDrone - pPayload‖ := rfl
@[simp, grind =] lemma cableLength_apply (pDrone pPayload : EuclideanSpace ℝ (Fin 3)) :
    cableLength pDrone pPayload = ‖pDrone - pPayload‖ := rfl
/-- Unilateral inextensible cable complementarity `T ≥ 0`, `ℓ - L ≤ 0`, `T (ℓ - L) = 0`. -/
def IsCableComplementarity (T ell L : ℝ) : Prop := 0 ≤ T ∧ ell - L ≤ 0 ∧ T * (ell - L) = 0
theorem isCableComplementarity_def (T ell L : ℝ) :
    IsCableComplementarity T ell L = (0 ≤ T ∧ ell - L ≤ 0 ∧ T * (ell - L) = 0) := rfl
@[simp, grind =] theorem isCableComplementarity_iff {T ell L : ℝ} :
    IsCableComplementarity T ell L ↔ 0 ≤ T ∧ ell - L ≤ 0 ∧ T * (ell - L) = 0 := Iff.rfl
/-- Whenever a unilateral cable is strictly slack (`ℓ < L`), its tension vanishes (`T = 0`). -/
theorem IsCableComplementarity.eq_zero_of_lt {T ell L : ℝ}
    (h : IsCableComplementarity T ell L) (hlt : ell < L) : T = 0 := by
  rcases mul_eq_zero.mp h.2.2 with hT | hlen <;> linarith
/-- Whenever a unilateral cable carries positive tension (`0 < T`), it is taut (`ℓ = L`). -/
theorem IsCableComplementarity.eq_of_pos {T ell L : ℝ}
    (h : IsCableComplementarity T ell L) (hpos : 0 < T) : ell = L := by
  rcases mul_eq_zero.mp h.2.2 with hT | hlen <;> linarith
end PlantAndComplementarity

/-! ### 2. Equations of Motion and Admissible Disturbance Set -/
section EquationsOfMotion
/-- Upward inertial unit vector `ê_3 = (0, 0, 1)` in `ℝ³`. -/
def unitE3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
lemma unitE3_def : unitE3 = WithLp.toLp 2 ![0, 0, 1] := rfl
@[simp, grind =] lemma unitE3_apply (i : Fin 3) : unitE3 i = (![0, 0, 1] : Fin 3 → ℝ) i := rfl
/-- The upward unit vector `unitE3` has unit Euclidean norm. -/
theorem norm_unitE3 : ‖unitE3‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
/-- Action of `R ∈ SO(3)` on a vector `v ∈ ℝ³`. -/
def rotMatMulVec (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp)
lemma rotMatMulVec_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    rotMatMulVec R v = WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) := rfl
@[simp, grind =] lemma rotMatMulVec_apply (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    rotMatMulVec R v i = ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) i := rfl
/-- Quadrotor translational dynamics `m_i v̇_i = f_i R_i ê_3 - m_i g ê_3 - T_i^W + F_{w,i}`. -/
def IsDroneTranslationalEOM (m g : ℝ) (vDot : EuclideanSpace ℝ (Fin 3)) (f : ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Tvec w : EuclideanSpace ℝ (Fin 3)) : Prop :=
  m • vDot = f • rotMatMulVec R unitE3 - (m * g) • unitE3 - Tvec + w
theorem isDroneTranslationalEOM_def (m g : ℝ) (vDot : EuclideanSpace ℝ (Fin 3)) (f : ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Tvec w : EuclideanSpace ℝ (Fin 3)) :
    IsDroneTranslationalEOM m g vDot f R Tvec w =
      (m • vDot = f • rotMatMulVec R unitE3 - (m * g) • unitE3 - Tvec + w) := rfl
@[simp, grind =] theorem isDroneTranslationalEOM_iff {m g : ℝ} {vDot : EuclideanSpace ℝ (Fin 3)}
    {f : ℝ} {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {Tvec w : EuclideanSpace ℝ (Fin 3)} :
    IsDroneTranslationalEOM m g vDot f R Tvec w ↔
      m • vDot = f • rotMatMulVec R unitE3 - (m * g) • unitE3 - Tvec + w := Iff.rfl
/-- Rigid-body rotational dynamics `J_i ω̇_i + ω_i × J_i ω_i = τ_i` and `Ṙ_i = R_i [ω_i]_×`. -/
def IsDroneRotationalEOM (Jdiag omega omegaDot tau : EuclideanSpace ℝ (Fin 3))
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (RDot : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  WithLp.toLp 2 (fun k ↦ Jdiag k * omegaDot k) +
      WithLp.toLp 2 (crossProduct omega.ofLp (fun k ↦ Jdiag k * omega k)) = tau ∧
    RDot = (R : Matrix (Fin 3) (Fin 3) ℝ) * TauCeti.crossProductMatrix ℝ omega.ofLp
theorem isDroneRotationalEOM_def (Jdiag omega omegaDot tau : EuclideanSpace ℝ (Fin 3))
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (RDot : Matrix (Fin 3) (Fin 3) ℝ) :
    IsDroneRotationalEOM Jdiag omega omegaDot tau R RDot =
      (WithLp.toLp 2 (fun k ↦ Jdiag k * omegaDot k) +
          WithLp.toLp 2 (crossProduct omega.ofLp (fun k ↦ Jdiag k * omega k)) = tau ∧
        RDot = (R : Matrix (Fin 3) (Fin 3) ℝ) * TauCeti.crossProductMatrix ℝ omega.ofLp) := rfl
@[simp, grind =] theorem isDroneRotationalEOM_iff
    {Jdiag omega omegaDot tau : EuclideanSpace ℝ (Fin 3)}
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {RDot : Matrix (Fin 3) (Fin 3) ℝ} :
    IsDroneRotationalEOM Jdiag omega omegaDot tau R RDot ↔
      WithLp.toLp 2 (fun k ↦ Jdiag k * omegaDot k) +
          WithLp.toLp 2 (crossProduct omega.ofLp (fun k ↦ Jdiag k * omega k)) = tau ∧
        RDot = (R : Matrix (Fin 3) (Fin 3) ℝ) * TauCeti.crossProductMatrix ℝ omega.ofLp := Iff.rfl
/-- Left-trivialized attitude velocity `Rᵀ Ṙ` is skew-symmetric along `SO(3)` kinematics. -/
theorem IsDroneRotationalEOM.skew_tangent {Jdiag omega omegaDot tau : EuclideanSpace ℝ (Fin 3)}
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {RDot : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsDroneRotationalEOM Jdiag omega omegaDot tau R RDot) :
    ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * RDot)ᵀ =
      -((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * RDot) := by
  have hOrth : (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp R.prop).1
  rw [h.2, ← Matrix.mul_assoc, hOrth, Matrix.one_mul, TauCeti.transpose_crossProductMatrix]
/-- Point-mass payload dynamics `m_L v̇_L = -m_L g ê_3 + ∑_{i ∈ S} T_i^W + F_{w,L}`. -/
def IsPayloadTranslationalEOM {N : ℕ} (mPayload g : ℝ) (vLDot : EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin N)) (Tvec : Fin N → EuclideanSpace ℝ (Fin 3))
    (wPayload : EuclideanSpace ℝ (Fin 3)) : Prop :=
  mPayload • vLDot = -(mPayload * g) • unitE3 + ∑ i ∈ S, Tvec i + wPayload
theorem isPayloadTranslationalEOM_def {N : ℕ} (mPayload g : ℝ) (vLDot : EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin N)) (Tvec : Fin N → EuclideanSpace ℝ (Fin 3))
    (wPayload : EuclideanSpace ℝ (Fin 3)) :
    IsPayloadTranslationalEOM mPayload g vLDot S Tvec wPayload =
      (mPayload • vLDot = -(mPayload * g) • unitE3 + ∑ i ∈ S, Tvec i + wPayload) := rfl
@[simp, grind =] theorem isPayloadTranslationalEOM_iff {N : ℕ} {mPayload g : ℝ}
    {vLDot : EuclideanSpace ℝ (Fin 3)} {S : Finset (Fin N)}
    {Tvec : Fin N → EuclideanSpace ℝ (Fin 3)} {wPayload : EuclideanSpace ℝ (Fin 3)} :
    IsPayloadTranslationalEOM mPayload g vLDot S Tvec wPayload ↔
      mPayload • vLDot = -(mPayload * g) • unitE3 + ∑ i ∈ S, Tvec i + wPayload := Iff.rfl
/-- Admissible disturbance set `D` with uniform norm bound `W_max` across all drones and payload. -/
def IsAdmissibleDisturbance {N : ℕ} (wMax : ℝ)
    (wDrone : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)) (wPayload : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Prop :=
  (∀ i t, ‖wDrone i t‖ ≤ wMax) ∧ (∀ t, ‖wPayload t‖ ≤ wMax)
theorem isAdmissibleDisturbance_def {N : ℕ} (wMax : ℝ)
    (wDrone : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)) (wPayload : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsAdmissibleDisturbance wMax wDrone wPayload =
      ((∀ i t, ‖wDrone i t‖ ≤ wMax) ∧ (∀ t, ‖wPayload t‖ ≤ wMax)) := rfl
@[simp, grind =] theorem isAdmissibleDisturbance_iff {N : ℕ} {wMax : ℝ}
    {wDrone : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)} {wPayload : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsAdmissibleDisturbance wMax wDrone wPayload ↔
      (∀ i t, ‖wDrone i t‖ ≤ wMax) ∧ (∀ t, ‖wPayload t‖ ≤ wMax) := Iff.rfl
end EquationsOfMotion

/-! ### 3. Abrupt Severance Fault Model and Dwell Schedule -/
section FaultModel
/-- Payload-pendulum natural period `τ_pend = 2π √(L / g)`. -/
noncomputable def pendulumPeriod (L g : ℝ) : ℝ := 2 * Real.pi * Real.sqrt (L / g)
lemma pendulumPeriod_def (L g : ℝ) : pendulumPeriod L g = 2 * Real.pi * Real.sqrt (L / g) := rfl
/-- Strict positivity of `pendulumPeriod L g` for positive rope length `L` and gravity `g`. -/
theorem pendulumPeriod_pos {L g : ℝ} (hL : 0 < L) (hg : 0 < g) : 0 < pendulumPeriod L g := by
  rw [pendulumPeriod_def]; positivity
/-- Surviving cable index set `S(t)` obtained by removing `{i_k⋆ | t_k⋆ ≤ t}` from `Fin N`. -/
noncomputable def survivorSetAt (N F : ℕ) (tStar : Fin F → ℝ) (iStar : Fin F → Fin N) (t : ℝ) :
    Finset (Fin N) :=
  Finset.univ \ (Finset.univ.filter fun k : Fin F ↦ tStar k ≤ t).image iStar
lemma survivorSetAt_def (N F : ℕ) (tStar : Fin F → ℝ) (iStar : Fin F → Fin N) (t : ℝ) :
    survivorSetAt N F tStar iStar t =
      Finset.univ \ (Finset.univ.filter fun k : Fin F ↦ tStar k ≤ t).image iStar := rfl
@[simp, grind =] theorem mem_survivorSetAt_iff {N F : ℕ} {tStar : Fin F → ℝ}
    {iStar : Fin F → Fin N} {t : ℝ} {i : Fin N} :
    i ∈ survivorSetAt N F tStar iStar t ↔ ∀ k : Fin F, tStar k ≤ t → iStar k ≠ i := by
  simp [survivorSetAt_def]
/-- Admissible abrupt-severance fault schedule `σ = {(t_k⋆, i_k⋆)}_{k=1}^F ∈ F`. -/
@[ext] structure FaultSchedule (N F : ℕ) (L g : ℝ) where
  /-- Strictly increasing fault occurrence times `t_k⋆ ≥ 0`. -/
  tStar : Fin F → ℝ
  /-- Severed cable index `i_k⋆` at each fault event. -/
  iStar : Fin F → Fin N
  hF : F ≤ N - 2
  ht0 : ∀ k, 0 ≤ tStar k
  htMono : StrictMono tStar
  hDwell : ∀ k : Fin (F - 1),
    pendulumPeriod L g ≤ tStar ⟨k.1 + 1, by omega⟩ - tStar ⟨k.1, by omega⟩
  hInSurv : ∀ k : Fin F,
    iStar k ∉ Finset.image (fun j : {j : Fin F // j < k} ↦ iStar j.1) Finset.univ
namespace FaultSchedule
/-- Each fault severs a distinct cable: `σ.iStar` is injective. -/
theorem injective_iStar {N F : ℕ} {L g : ℝ} (σ : FaultSchedule N F L g) :
    Function.Injective σ.iStar := by
  intro j₁ j₂ heq; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact σ.hInSurv j₂ (Finset.mem_image.mpr ⟨⟨j₁, hlt⟩, Finset.mem_univ _, heq⟩)
  · exact σ.hInSurv j₁ (Finset.mem_image.mpr ⟨⟨j₂, hgt⟩, Finset.mem_univ _, heq.symm⟩)
/-- At least two cables survive at every instant `t` whenever `2 ≤ N`. -/
theorem two_le_card_survivorSetAt {N F : ℕ} {L g : ℝ} (hN : 2 ≤ N)
    (σ : FaultSchedule N F L g) (t : ℝ) : 2 ≤ (survivorSetAt N F σ.tStar σ.iStar t).card := by
  let Ssev : Finset (Fin N) := (Finset.univ.filter fun k : Fin F ↦ σ.tStar k ≤ t).image σ.iStar
  have hSsev : Ssev.card ≤ F :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin F))
  have hdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Ssev)
  have hF : F ≤ N - 2 := σ.hF
  rw [survivorSetAt_def]; change 2 ≤ (Finset.univ \ Ssev).card
  rw [Finset.card_fin] at hdiff; omega
/-- Discrete survivor-set update across fault `k`: `S(t⁺) = S(t⁻) \ {i_k⋆}`. -/
theorem survivorSetAt_transition {N F : ℕ} {L g : ℝ} (σ : FaultSchedule N F L g)
    (k : Fin F) {tPre tPost : ℝ} (hPre : tPre < σ.tStar k) (hPost : σ.tStar k ≤ tPost)
    (hNoOther : ∀ j : Fin F, j ≠ k → (σ.tStar j ≤ tPost ↔ σ.tStar j ≤ tPre)) :
    survivorSetAt N F σ.tStar σ.iStar tPost =
      survivorSetAt N F σ.tStar σ.iStar tPre \ {σ.iStar k} := by
  ext i; simp only [mem_survivorSetAt_iff, Finset.mem_sdiff, Finset.mem_singleton]
  refine ⟨fun h ↦ ⟨fun j hj ↦ h j ?_, fun eq ↦ h k hPost eq.symm⟩, fun ⟨h1, h2⟩ j hj ↦ ?_⟩
  · rcases eq_or_ne j k with rfl | hne <;> [linarith; exact (hNoOther j hne).mpr hj]
  · rcases eq_or_ne j k with rfl | hne
    · exact fun eq ↦ h2 eq.symm
    · exact h1 j ((hNoOther j hne).mp hj)
/-- Infinite-horizon event schedule extending a finite fault schedule `σ` from `τ 0 = 0`. -/
noncomputable def paddedEventSchedule {N F : ℕ} {L g : ℝ} (σ : FaultSchedule N F L g)
    (τ_d : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 =>
    if h : j < F then σ.tStar ⟨j, h⟩
    else (if hF : 0 < F then σ.tStar ⟨F - 1, Nat.sub_lt hF Nat.one_pos⟩ else 0) +
      ((j + 1 - F : ℕ) : ℝ) * τ_d
/-- For any `τ_d ≥ 0`, `σ.paddedEventSchedule τ_d` is a valid `Dynamics.IsEventSchedule`. -/
theorem isEventSchedule_paddedEventSchedule {N F : ℕ} {L g : ℝ} (σ : FaultSchedule N F L g)
    {τ_d : ℝ} (hτ : 0 ≤ τ_d) : Dynamics.IsEventSchedule (σ.paddedEventSchedule τ_d) := by
  refine ⟨rfl, monotone_nat_of_le_succ fun j ↦ ?_⟩
  cases j with
  | zero =>
    by_cases hF : 0 < F <;> simp only [paddedEventSchedule, hF, ↓reduceDIte, zero_add]
    · exact σ.ht0 _
    · exact mul_nonneg (Nat.cast_nonneg _) hτ
  | succ m =>
    by_cases hm1 : m + 1 < F
    · simp only [paddedEventSchedule, Nat.lt_of_succ_lt hm1, hm1, ↓reduceDIte]
      exact (σ.htMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))).le
    · by_cases hm : m < F
      · have hmeq : m = F - 1 := by omega
        simp only [paddedEventSchedule, hm, hm1, (by omega : 0 < F), ↓reduceDIte,
          show ((m + 1 + 1 - F : ℕ) : ℝ) = 1 by rw [show m + 1 + 1 - F = 1 by omega, Nat.cast_one]]
        subst hmeq; linarith
      · simp only [paddedEventSchedule, hm, hm1, ↓reduceDIte]
        linarith [mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (by omega : m + 1 - F ≤ m + 1 + 1 - F)) hτ]
/-- Post-first-fault schedule `τ_j = t_{j+1}⋆ - t_1⋆` for `1 ≤ F`, padded with period `τ_pend`. -/
noncomputable def postFirstFaultSchedule {N F : ℕ} {L g : ℝ} (σ : FaultSchedule N F L g)
    (hF : 1 ≤ F) (j : ℕ) : ℝ :=
  if h : j < F then σ.tStar ⟨j, h⟩ - σ.tStar ⟨0, hF⟩
  else σ.tStar ⟨F - 1, by omega⟩ - σ.tStar ⟨0, hF⟩ +
    ((j - (F - 1) : ℕ) : ℝ) * pendulumPeriod L g
/-- For any `1 ≤ F` with `0 < L` and `0 < g`, `σ.postFirstFaultSchedule hF` has uniform dwell time
`pendulumPeriod L g` in the sense of `Dynamics.HasDwellTime`. -/
theorem hasDwellTime_postFirstFaultSchedule {N F : ℕ} {L g : ℝ} (σ : FaultSchedule N F L g)
    (hF : 1 ≤ F) (hL : 0 < L) (hg : 0 < g) :
    Dynamics.HasDwellTime (σ.postFirstFaultSchedule hF) (pendulumPeriod L g) := by
  have hPend : 0 < pendulumPeriod L g := pendulumPeriod_pos hL hg
  have hStep : ∀ j : ℕ, pendulumPeriod L g ≤
      σ.postFirstFaultSchedule hF (j + 1) - σ.postFirstFaultSchedule hF j := fun j ↦ by
    by_cases hj1 : j + 1 < F
    · simp only [postFirstFaultSchedule, Nat.lt_of_succ_lt hj1, hj1, ↓reduceDIte]
      have hdwell := σ.hDwell ⟨j, by omega⟩; dsimp at hdwell; linarith
    · by_cases hj : j < F
      · have hjeq : j = F - 1 := by omega
        simp only [postFirstFaultSchedule, hj, hj1, ↓reduceDIte,
          show ((j + 1 - (F - 1) : ℕ) : ℝ) = 1 by
            rw [show j + 1 - (F - 1) = 1 by omega, Nat.cast_one]]
        subst hjeq; linarith
      · simp only [postFirstFaultSchedule, hj, hj1, ↓reduceDIte,
          show ((j + 1 - (F - 1) : ℕ) : ℝ) = ((j - (F - 1) : ℕ) : ℝ) + 1 by
            rw [show j + 1 - (F - 1) = (j - (F - 1)) + 1 by omega, Nat.cast_add, Nat.cast_one]]
        linarith
  have hF0 : 0 < F := hF
  refine ⟨⟨?_, monotone_nat_of_le_succ fun j ↦ by linarith [hStep j]⟩, hPend, hStep⟩
  simp [postFirstFaultSchedule, hF0]
end FaultSchedule
end FaultModel
/-! ### 4. Local Information Pattern and Causal Controller Class -/
section LocalController
/-- Co-located sensor observation `I_i(t) = (x_i(t), T_i(t), v_L(t), p_L^d(·), v_L^d(·))`. -/
@[ext] structure LocalObservation where
  /-- Local quadrotor state `x_i(t)`. -/
  drone : DroneState
  /-- Local scalar rope tension measurement `T_i(t)`. -/
  tension : ℝ
  /-- Co-located optical-flow payload velocity measurement `v_L(t)`. -/
  payloadVel : EuclideanSpace ℝ (Fin 3)
  /-- Pre-distributed desired payload trajectory `p_L^d(·)`. -/
  refPos : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Pre-distributed desired payload velocity `v_L^d(·)`. -/
  refVel : ℝ → EuclideanSpace ℝ (Fin 3)
/-- Per-drone actuator feasibility set `U_i = [f_min, f_max] × [-τ_max, τ_max]^3`. -/
def IsInActuatorSet (fMin fMax tauMax : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin 3)) : Prop :=
  u.1 ∈ Set.Icc fMin fMax ∧ ∀ j : Fin 3, u.2 j ∈ Set.Icc (-tauMax) tauMax
theorem isInActuatorSet_def (fMin fMax tauMax : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin 3)) :
    IsInActuatorSet fMin fMax tauMax u =
      (u.1 ∈ Set.Icc fMin fMax ∧ ∀ j : Fin 3, u.2 j ∈ Set.Icc (-tauMax) tauMax) := rfl
@[simp, grind =] theorem isInActuatorSet_iff {fMin fMax tauMax : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3)} :
    IsInActuatorSet fMin fMax tauMax u ↔
      u.1 ∈ Set.Icc fMin fMax ∧ ∀ j : Fin 3, u.2 j ∈ Set.Icc (-tauMax) tauMax := Iff.rfl
/-- Admissible causal local controller class `Π_loc`: maps observation histories `I_i|_{[0,t]}` to
inputs `u_i(t) ∈ U_i` depending only on the history on `[0, t]`. -/
def IsCausalLocalController (fMin fMax tauMax : ℝ)
    (pi : (ℝ → LocalObservation) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ t, 0 ≤ t → ∀ obs₁ obs₂ : ℝ → LocalObservation,
    (∀ s ∈ Set.Icc 0 t, obs₁ s = obs₂ s) → pi obs₁ t = pi obs₂ t) ∧
  (∀ (obs : ℝ → LocalObservation) (t : ℝ), 0 ≤ t → IsInActuatorSet fMin fMax tauMax (pi obs t))
theorem isCausalLocalController_def (fMin fMax tauMax : ℝ)
    (pi : (ℝ → LocalObservation) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3)) :
    IsCausalLocalController fMin fMax tauMax pi =
      ((∀ t, 0 ≤ t → ∀ obs₁ obs₂ : ℝ → LocalObservation,
        (∀ s ∈ Set.Icc 0 t, obs₁ s = obs₂ s) → pi obs₁ t = pi obs₂ t) ∧
      (∀ (obs : ℝ → LocalObservation) (t : ℝ), 0 ≤ t →
        IsInActuatorSet fMin fMax tauMax (pi obs t))) := rfl
@[simp, grind =] theorem isCausalLocalController_iff {fMin fMax tauMax : ℝ}
    {pi : (ℝ → LocalObservation) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3)} :
    IsCausalLocalController fMin fMax tauMax pi ↔
      (∀ t, 0 ≤ t → ∀ obs₁ obs₂ : ℝ → LocalObservation,
        (∀ s ∈ Set.Icc 0 t, obs₁ s = obs₂ s) → pi obs₁ t = pi obs₂ t) ∧
      (∀ (obs : ℝ → LocalObservation) (t : ℝ), 0 ≤ t →
        IsInActuatorSet fMin fMax tauMax (pi obs t)) := Iff.rfl
/-- Constant thrust-torque maps inside `U_i` belong to `IsCausalLocalController`. -/
theorem isCausalLocalController_const {fMin fMax tauMax f0 : ℝ}
    (hf : f0 ∈ Set.Icc fMin fMax) (htau : 0 ≤ tauMax) :
    IsCausalLocalController fMin fMax tauMax (fun _ _ ↦ (f0, 0)) :=
  ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ ⟨hf, fun _ ↦ ⟨by simp; linarith, by simp [htau]⟩⟩⟩
end LocalController

/-! ### 5. Three-Dimensional Lemniscate Reference Trajectory -/
section LemniscateReference
/-- Phase angle `φ(t) = 2π (t - t_0) / T_ref` of the 3D lemniscate reference trajectory. -/
noncomputable def lemniscatePhase (Tref t0 t : ℝ) : ℝ := 2 * Real.pi * (t - t0) / Tref
lemma lemniscatePhase_def (Tref t0 t : ℝ) :
    lemniscatePhase Tref t0 t = 2 * Real.pi * (t - t0) / Tref := rfl
@[simp, grind =] lemma lemniscatePhase_apply (Tref t0 t : ℝ) :
    lemniscatePhase Tref t0 t = 2 * Real.pi * (t - t0) / Tref := rfl
/-- Desired 3D lemniscate payload trajectory `p_L^d(t)` with sinusoidal altitude variation. -/
noncomputable def lemniscateRef (a Tref z0 hz t0 t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let phi := lemniscatePhase Tref t0 t; let denom := 1 + Real.sin phi ^ 2
  WithLp.toLp 2
    ![a * Real.cos phi / denom, a * Real.sin phi * Real.cos phi / denom, z0 + hz * Real.sin phi]
lemma lemniscateRef_def (a Tref z0 hz t0 t : ℝ) :
    lemniscateRef a Tref z0 hz t0 t =
      let phi := lemniscatePhase Tref t0 t; let denom := 1 + Real.sin phi ^ 2
      WithLp.toLp 2 ![a * Real.cos phi / denom,
        a * Real.sin phi * Real.cos phi / denom, z0 + hz * Real.sin phi] := rfl
@[simp, grind =] lemma lemniscateRef_apply (a Tref z0 hz t0 t : ℝ) (i : Fin 3) :
    lemniscateRef a Tref z0 hz t0 t i =
      (![a * Real.cos (lemniscatePhase Tref t0 t) / (1 + Real.sin (lemniscatePhase Tref t0 t) ^ 2),
        a * Real.sin (lemniscatePhase Tref t0 t) * Real.cos (lemniscatePhase Tref t0 t) /
          (1 + Real.sin (lemniscatePhase Tref t0 t) ^ 2),
        z0 + hz * Real.sin (lemniscatePhase Tref t0 t)] : Fin 3 → ℝ) i := rfl
/-- The 3D lemniscate reference trajectory `lemniscateRef` is smooth (`C^∞`). -/
theorem contDiff_lemniscateRef (a Tref z0 hz t0 : ℝ) :
    ContDiff ℝ ⊤ (lemniscateRef a Tref z0 hz t0) := by
  have hphi : ContDiff ℝ ⊤ (lemniscatePhase Tref t0) := by unfold lemniscatePhase; fun_prop
  have hden : ∀ t, 1 + Real.sin (lemniscatePhase Tref t0 t) ^ 2 ≠ 0 := fun t ↦ by positivity
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp ?_
  rw [contDiff_pi]; intro i; fin_cases i
  · exact (contDiff_const.mul hphi.cos).div (contDiff_const.add (hphi.sin.pow 2)) hden
  · exact ((contDiff_const.mul hphi.sin).mul hphi.cos).div
      (contDiff_const.add (hphi.sin.pow 2)) hden
  · exact contDiff_const.add (contDiff_const.mul hphi.sin)
/-- Exact algebraic identity for the horizontal squared radius of the lemniscate reference. -/
theorem lemniscateRef_horiz_sq_eq (a Tref z0 hz t0 t : ℝ) :
    lemniscateRef a Tref z0 hz t0 t 0 ^ 2 + lemniscateRef a Tref z0 hz t0 t 1 ^ 2 =
      a ^ 2 * Real.cos (lemniscatePhase Tref t0 t) ^ 2 /
        (1 + Real.sin (lemniscatePhase Tref t0 t) ^ 2) := by
  set phi := lemniscatePhase Tref t0 t; have hden : 1 + Real.sin phi ^ 2 ≠ 0 := by positivity
  simp only [lemniscateRef_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (a * Real.cos phi / (1 + Real.sin phi ^ 2)) ^ 2 +
      (a * Real.sin phi * Real.cos phi / (1 + Real.sin phi ^ 2)) ^ 2 =
    a ^ 2 * Real.cos phi ^ 2 / (1 + Real.sin phi ^ 2)
  field_simp [hden]

/-- Horizontal squared amplitude bound `x(t)^2 + y(t)^2 ≤ a^2` for `lemniscateRef`. -/
theorem lemniscateRef_horiz_sq_le (a Tref z0 hz t0 t : ℝ) :
    lemniscateRef a Tref z0 hz t0 t 0 ^ 2 + lemniscateRef a Tref z0 hz t0 t 1 ^ 2 ≤ a ^ 2 := by
  rw [lemniscateRef_horiz_sq_eq]; set phi := lemniscatePhase Tref t0 t
  have h1 := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg a) (sq_nonneg (Real.cos phi)))
    zero_lt_one (le_add_of_nonneg_right (sq_nonneg (Real.sin phi)))
  rw [div_one] at h1; nlinarith [h1, sq_nonneg a, Real.cos_sq_le_one phi]

/-- Horizontal amplitude bound `√(x(t)^2 + y(t)^2) ≤ |a|` for `lemniscateRef`. -/
theorem lemniscateRef_horiz_norm_le (a Tref z0 hz t0 t : ℝ) :
    Real.sqrt (lemniscateRef a Tref z0 hz t0 t 0 ^ 2 + lemniscateRef a Tref z0 hz t0 t 1 ^ 2) ≤
      |a| := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (lemniscateRef_horiz_sq_le a Tref z0 hz t0 t)

/-- Euclidean norm bound `‖p_L^d(t)‖ ≤ √(a^2 + (|z_0| + |h_z|)^2)` for `lemniscateRef`. -/
theorem norm_lemniscateRef_le (a Tref z0 hz t0 t : ℝ) :
    ‖lemniscateRef a Tref z0 hz t0 t‖ ≤ Real.sqrt (a ^ 2 + (|z0| + |hz|) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
  apply Real.sqrt_le_sqrt; have hxy := lemniscateRef_horiz_sq_le a Tref z0 hz t0 t
  have hz_abs : |lemniscateRef a Tref z0 hz t0 t 2| ≤ |z0| + |hz| := by
    simp only [lemniscateRef_apply, Matrix.cons_val]
    have htri := abs_add_le z0 (hz * Real.sin (lemniscatePhase Tref t0 t)); rw [abs_mul] at htri
    nlinarith [abs_nonneg hz, Real.abs_sin_le_one (lemniscatePhase Tref t0 t)]
  have hz_sq : lemniscateRef a Tref z0 hz t0 t 2 ^ 2 ≤ (|z0| + |hz|) ^ 2 := by
    rw [← sq_abs (lemniscateRef a Tref z0 hz t0 t 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hz_abs 2
  linarith

end LemniscateReference

/-! ### 6. Kelvin--Voigt Bead-Chain Discretization and Taut-Cable Reduction -/
section TautCableReduction

/-- Fast bead-chain timescale `τ_rope = 2π √(m_bead / k_s)`. -/
noncomputable def ropeTimescale (mBead ks : ℝ) : ℝ := 2 * Real.pi * Real.sqrt (mBead / ks)
lemma ropeTimescale_def (mBead ks : ℝ) :
    ropeTimescale mBead ks = 2 * Real.pi * Real.sqrt (mBead / ks) := rfl
/-- Strict positivity of `ropeTimescale` for `mBead > 0` and `ks > 0`. -/
theorem ropeTimescale_pos {mBead ks : ℝ} (hm : 0 < mBead) (hks : 0 < ks) :
    0 < ropeTimescale mBead ks := by rw [ropeTimescale_def]; positivity
/-- Timescale separation ratio `δ = τ_rope / τ_pend`. -/
noncomputable def timescaleRatio (tauRope tauPend : ℝ) : ℝ := tauRope / tauPend
lemma timescaleRatio_def (tauRope tauPend : ℝ) :
    timescaleRatio tauRope tauPend = tauRope / tauPend := rfl
/-- Strict positivity of `timescaleRatio` for positive timescales. -/
theorem timescaleRatio_pos {tauRope tauPend : ℝ} (h1 : 0 < tauRope) (h2 : 0 < tauPend) :
    0 < timescaleRatio tauRope tauPend := div_pos h1 h2
/-- Effective series stiffness `k_eff = k_s / (N_b + 1)` across `N_seg = N_b + 1` segments. -/
noncomputable def effectiveRopeStiffness (ks : ℝ) (Nb : ℕ) : ℝ := ks / ((Nb + 1 : ℕ) : ℝ)
lemma effectiveRopeStiffness_def (ks : ℝ) (Nb : ℕ) :
    effectiveRopeStiffness ks Nb = ks / ((Nb + 1 : ℕ) : ℝ) := rfl
/-- Strict positivity of `effectiveRopeStiffness` for `ks > 0`. -/
theorem effectiveRopeStiffness_pos {ks : ℝ} (hks : 0 < ks) (Nb : ℕ) :
    0 < effectiveRopeStiffness ks Nb := by rw [effectiveRopeStiffness_def]; positivity
/-- Quasi-static unilateral rope tension `T^qs = k_eff max(ℓ - L, 0)`. -/
def quasiStaticTension (keff ell L : ℝ) : ℝ := keff * max (ell - L) 0
lemma quasiStaticTension_def (keff ell L : ℝ) :
    quasiStaticTension keff ell L = keff * max (ell - L) 0 := rfl
@[simp, grind =] lemma quasiStaticTension_apply (keff ell L : ℝ) :
    quasiStaticTension keff ell L = keff * max (ell - L) 0 := rfl
/-- Quasi-static rope tension is nonnegative whenever `keff ≥ 0`. -/
theorem quasiStaticTension_nonneg {keff : ℝ} (hkeff : 0 ≤ keff) (ell L : ℝ) :
    0 ≤ quasiStaticTension keff ell L := mul_nonneg hkeff (le_max_right _ _)

private lemma sum_eps_poissonTridiag_mulVec {Nb : ℕ} (eps c : ℝ) (x y : Fin Nb → ℝ) :
    (∑ i : Fin Nb, eps * x i * (c * (Matrix.poissonTridiag Nb *ᵥ y) i)) =
      eps * c * dotProduct x (Matrix.poissonTridiag Nb *ᵥ y) := by
  simp only [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Discrete Poincaré / Dirichlet coercivity lower bound for `Matrix.poissonTridiag`:
`(4 / (N_b + 1)^2) * ∑_i x_i^2 ≤ xᵀ T_{N_b} x`, proved via the spectral eigenvalue lower
bound `Matrix.minEigenvalue_poissonTridiag` and Jordan's inequality `sin θ ≥ 2θ/π` on `[0, π/2]`. -/
theorem poissonTridiag_coercive (Nb : ℕ) (x : Fin Nb → ℝ) :
    4 / ((Nb + 1 : ℕ) : ℝ) ^ 2 * (∑ i : Fin Nb, x i ^ 2) ≤
      dotProduct x (Matrix.poissonTridiag Nb *ᵥ x) := by
  cases Nb with
  | zero => simp
  | succ m =>
    have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    have hRay := (Matrix.isSymm_poissonTridiag (m + 1)).minEigenvalue_mul_dotProduct_le x
    rw [Matrix.minEigenvalue_poissonTridiag] at hRay
    let θ : ℝ := Real.pi / (2 * (((m + 1 : ℕ) : ℝ) + 1))
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hm1 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ (m + 1) + 1)
    have hθ_le : θ ≤ Real.pi / 2 := by
      dsimp [θ]
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos]
    have hJordan := Real.mul_le_sin hθ_pos.le hθ_le
    have hSinVal : 2 / Real.pi * θ = 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
      dsimp [θ]
      have hne : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, hne]
    rw [hSinVal] at hJordan
    have hSinSq : 4 / ((m + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * Real.sin θ ^ 2 := by
      have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (((m + 1 : ℕ) : ℝ) + 1)) hJordan 2
      have hCast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [div_pow, one_pow] at hPow
      rw [hCast]
      have hMul := mul_le_mul_of_nonneg_left hPow (by positivity : (0 : ℝ) ≤ 4)
      calc 4 / (((m + 1 : ℕ) : ℝ) + 1) ^ 2
          = 4 * (1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 2) := by ring
        _ ≤ 4 * Real.sin θ ^ 2 := hMul
    have hDotEq : dotProduct x x = ∑ i : Fin (m + 1), x i ^ 2 := by
      simp [dotProduct, sq]
    rw [hDotEq] at hRay
    exact (mul_le_mul_of_nonneg_right hSinSq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hRay

/-- Quasi-static linear bead displacement `q̄_j = ((j + 1) / (N_b + 1)) (ℓ - L)` along the chord. -/
noncomputable def quasiStaticBeadPos (Nb : ℕ) (ell L : ℝ) (j : Fin Nb) : ℝ :=
  ((j.1 + 1 : ℕ) : ℝ) / ((Nb + 1 : ℕ) : ℝ) * (ell - L)
lemma quasiStaticBeadPos_def (Nb : ℕ) (ell L : ℝ) (j : Fin Nb) :
    quasiStaticBeadPos Nb ell L j = ((j.1 + 1 : ℕ) : ℝ) / ((Nb + 1 : ℕ) : ℝ) * (ell - L) := rfl
@[simp, grind =] lemma quasiStaticBeadPos_apply (Nb : ℕ) (ell L : ℝ) (j : Fin Nb) :
    quasiStaticBeadPos Nb ell L j = ((j.1 + 1 : ℕ) : ℝ) / ((Nb + 1 : ℕ) : ℝ) * (ell - L) := rfl

private lemma poissonTridiag_row_apply {Nb : ℕ} (x : Fin Nb → ℝ) (i : Fin Nb) :
    (Matrix.poissonTridiag Nb *ᵥ x) i =
      2 * x i - (if h : 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0) -
        (if h : i.1 + 1 < Nb then x ⟨i.1 + 1, h⟩ else 0) := by
  let f : ℕ → ℝ := fun r ↦ if hr : 1 ≤ r ∧ r ≤ Nb then x ⟨r - 1, by omega⟩ else 0
  have hx : ∀ j : Fin Nb, x j = f (j.1 + 1) := fun j ↦ by
    simp [f, show 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ Nb from ⟨by omega, by omega⟩]
  rw [Matrix.mulVec, dotProduct]
  have h1 : (∑ j : Fin Nb, (if i.1 = j.1 then (2 : ℝ) else 0) * x j) = 2 * x i := by
    have hpt : ∀ j : Fin Nb, (if i.1 = j.1 then (2 : ℝ) else 0) * x j =
        if j = i then 2 * x i else 0 := fun j ↦ by
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, show i.1 ≠ j.1 from fun h ↦ hij (Fin.ext h.symm)]
    simp_rw [hpt]; simp
  have h2 : (∑ j : Fin Nb, (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) * x j) =
      -(if h : 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0) := by
    by_cases hi0 : 0 < i.1
    · let j0 : Fin Nb := ⟨i.1 - 1, by omega⟩
      have hpt : ∀ j : Fin Nb, (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) * x j =
          if j = j0 then -x j0 else 0 := fun j ↦ by
        by_cases hj : j = j0
        · subst hj; simp [show j0.1 + 1 = i.1 by dsimp [j0]; omega]
        · simp [hj, show j.1 + 1 ≠ i.1 by intro h; apply hj; ext; dsimp [j0]; omega]
      simp_rw [hpt]; simp [hi0, j0]
    · have h0 : ∀ j : Fin Nb, (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) * x j = 0 := fun j ↦ by
        simp [show j.1 + 1 ≠ i.1 by omega]
      simp_rw [h0]; simp [hi0]
  have h3 : (∑ j : Fin Nb, (if i.1 + 1 = j.1 then (-1 : ℝ) else 0) * x j) =
      -(if h : i.1 + 1 < Nb then x ⟨i.1 + 1, h⟩ else 0) := by
    by_cases hi1 : i.1 + 1 < Nb
    · let j1 : Fin Nb := ⟨i.1 + 1, hi1⟩
      have hpt : ∀ j : Fin Nb, (if i.1 + 1 = j.1 then (-1 : ℝ) else 0) * x j =
          if j = j1 then -x j1 else 0 := fun j ↦ by
        by_cases hj : j = j1
        · subst hj; simp [j1]
        · simp [hj, show i.1 + 1 ≠ j.1 by intro h; apply hj; ext; dsimp [j1]; omega]
      simp_rw [hpt]; simp [hi1, j1]
    · have h0 : ∀ j : Fin Nb, (if i.1 + 1 = j.1 then (-1 : ℝ) else 0) * x j = 0 := fun j ↦ by
        simp [show i.1 + 1 ≠ j.1 by omega]
      simp_rw [h0]; simp [hi1]
  have hpt : ∀ j : Fin Nb, Matrix.poissonTridiag Nb i j * x j =
      (if i.1 = j.1 then (2 : ℝ) else 0) * x j +
        (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) * x j +
        (if i.1 + 1 = j.1 then (-1 : ℝ) else 0) * x j := fun j ↦ by
    rw [Matrix.poissonTridiag_apply]
    by_cases hA : i.1 = j.1
    · simp [hA]
    · by_cases hB : i.1 + 1 = j.1
      · simp [hA, hB, show ¬ (j.1 + 1 = i.1) by omega]
      · by_cases hC : j.1 + 1 = i.1 <;> simp [hA, hB, hC]
  simp_rw [hpt, Finset.sum_add_distrib, h1, h2, h3]
  ring

/-- Exact series-spring equilibrium: `k_s T_{N_b} q̄` vanishes on all interior beads and equals
`k_s (ℓ - L)` at the drone-side boundary bead `j = N_b - 1`. -/
theorem poissonTridiag_mulVec_quasiStaticBeadPos (ks : ℝ) (Nb : ℕ) (ell L : ℝ) :
    ks • (Matrix.poissonTridiag Nb *ᵥ quasiStaticBeadPos Nb ell L) =
      fun j : Fin Nb ↦ if j.1 + 1 = Nb then ks * (ell - L) else 0 := by
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, poissonTridiag_row_apply]
  have hM : ((Nb + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  by_cases htop : j.1 + 1 = Nb
  · by_cases hpos : 0 < j.1
    · simp only [hpos, htop, lt_irrefl, ↓reduceDIte, ↓reduceIte, sub_zero, quasiStaticBeadPos_apply]
      have hcast : ((j.1 - 1 + 1 : ℕ) : ℝ) = (j.1 : ℝ) := by exact_mod_cast Nat.sub_add_cancel hpos
      have hNb : (Nb : ℝ) = (j.1 : ℝ) + 1 := by exact_mod_cast htop.symm
      rw [hcast]
      push_cast
      rw [hNb]
      field_simp [hM]
      ring
    · simp only [hpos, htop, lt_irrefl, ↓reduceDIte, ↓reduceIte, sub_zero, quasiStaticBeadPos_apply]
      have hNb : Nb = 1 := by omega
      rw [hNb]
      push_cast
      ring
  · have hlt : j.1 + 1 < Nb := by omega
    by_cases hpos : 0 < j.1
    · simp only [hpos, hlt, htop, ↓reduceDIte, ↓reduceIte, quasiStaticBeadPos_apply]
      have hcast : ((j.1 - 1 + 1 : ℕ) : ℝ) = (j.1 : ℝ) := by exact_mod_cast Nat.sub_add_cancel hpos
      rw [hcast]
      push_cast
      field_simp [hM]
      ring
    · simp only [hpos, hlt, htop, ↓reduceDIte, ↓reduceIte, sub_zero, quasiStaticBeadPos_apply]
      have hj0 : j.1 = 0 := by omega
      rw [hj0]
      push_cast
      field_simp [hM]
      ring

/-- The drone-side end-segment tension `k_s ((ℓ - L) - q̄_{N_b - 1})` at the quasi-static
equilibrium equals `T^qs = k_eff (ℓ - L)` whenever `0 < N_b` and `L ≤ ℓ`. -/
theorem endSegmentTension_quasiStaticBeadPos (ks : ℝ) {Nb : ℕ} (hNb : 0 < Nb) {ell L : ℝ}
    (hEll : L ≤ ell) :
    ks * ((ell - L) - quasiStaticBeadPos Nb ell L ⟨Nb - 1, Nat.sub_lt hNb Nat.one_pos⟩) =
      quasiStaticTension (effectiveRopeStiffness ks Nb) ell L := by
  rw [quasiStaticBeadPos_apply, quasiStaticTension_apply, effectiveRopeStiffness_def,
    max_eq_left (sub_nonneg.mpr hEll),
    show ((Nb - 1 + 1 : ℕ) : ℝ) = (Nb : ℝ) by exact_mod_cast Nat.sub_add_cancel hNb]
  push_cast; field_simp [show ((Nb + 1 : ℕ) : ℝ) ≠ 0 by positivity]; ring

/-- Quadratic shape-mode mechanical energy `W = ½ m_bead ‖q̃̇‖² + ½ k_s q̃ᵀ T_{N_b} q̃`. -/
noncomputable def shapeModeEnergy (mBead ks : ℝ) {Nb : ℕ} (qTilde qDotTilde : Fin Nb → ℝ) : ℝ :=
  (1 / 2) * mBead * (∑ j : Fin Nb, qDotTilde j ^ 2) +
    (1 / 2) * ks * dotProduct qTilde (Matrix.poissonTridiag Nb *ᵥ qTilde)
lemma shapeModeEnergy_def (mBead ks : ℝ) {Nb : ℕ} (qTilde qDotTilde : Fin Nb → ℝ) :
    shapeModeEnergy mBead ks qTilde qDotTilde =
      (1 / 2) * mBead * (∑ j : Fin Nb, qDotTilde j ^ 2) +
        (1 / 2) * ks * dotProduct qTilde (Matrix.poissonTridiag Nb *ᵥ qTilde) := rfl

/-- Nonnegativity of `shapeModeEnergy` for nonnegative bead mass and spring stiffness. -/
theorem shapeModeEnergy_nonneg {mBead ks : ℝ} (hm : 0 ≤ mBead) (hks : 0 ≤ ks)
    {Nb : ℕ} (qTilde qDotTilde : Fin Nb → ℝ) : 0 ≤ shapeModeEnergy mBead ks qTilde qDotTilde := by
  rw [shapeModeEnergy_def]
  have hQnn : 0 ≤ dotProduct qTilde (Matrix.poissonTridiag Nb *ᵥ qTilde) := by
    have hCo := poissonTridiag_coercive Nb qTilde
    exact le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hCo
  exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (by positivity) hQnn)

private lemma hasDerivAt_finset_sum {ι : Type*} (u : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {t : ℝ} (h : ∀ i ∈ u, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s ↦ ∑ i ∈ u, f i s) (∑ i ∈ u, f' i) t := by
  have hs := HasDerivAt.sum h
  rwa [show (∑ i ∈ u, f i) = (fun s ↦ ∑ i ∈ u, f i s) from funext fun s ↦ Finset.sum_apply s u f]
    at hs

private lemma hasDerivAt_quadForm_poissonTridiag {Nb : ℕ} {q qDot : ℝ → Fin Nb → ℝ} {t : ℝ}
    (hq : ∀ j, HasDerivAt (fun s ↦ q s j) (qDot t j) t) :
    HasDerivAt (fun s ↦ dotProduct (q s) (Matrix.poissonTridiag Nb *ᵥ q s))
      (2 * dotProduct (qDot t) (Matrix.poissonTridiag Nb *ᵥ q t)) t := by
  have hFormEq : (fun s ↦ dotProduct (q s) (Matrix.poissonTridiag Nb *ᵥ q s)) =
      fun s ↦ ∑ i : Fin Nb, ∑ j : Fin Nb, q s i * Matrix.poissonTridiag Nb i j * q s j := by
    ext s
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hFormEq]
  refine (hasDerivAt_finset_sum Finset.univ fun i _ ↦ hasDerivAt_finset_sum Finset.univ fun j _ ↦
    ((hq i).mul_const (Matrix.poissonTridiag Nb i j)).mul (hq j)).congr_deriv ?_
  simp_rw [Finset.sum_add_distrib]
  have hswap : (∑ i : Fin Nb, ∑ j : Fin Nb,
      q t i * Matrix.poissonTridiag Nb i j * qDot t j) =
      ∑ i : Fin Nb, ∑ j : Fin Nb, qDot t i * Matrix.poissonTridiag Nb i j * q t j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(Matrix.isSymm_poissonTridiag Nb).apply i j]; ring
  rw [hswap, ← two_mul]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact time derivative of `shapeModeEnergy` along a Kelvin--Voigt shape-mode trajectory. -/
theorem shapeModeEnergy_hasDerivAt {mBead cs ks : ℝ} {Nb : ℕ}
    {qTilde qDotTilde qDDotTilde forcing : ℝ → Fin Nb → ℝ} {t : ℝ}
    (hq : ∀ j, HasDerivAt (fun s ↦ qTilde s j) (qDotTilde t j) t)
    (hqDot : ∀ j, HasDerivAt (fun s ↦ qDotTilde s j) (qDDotTilde t j) t)
    (hODE : ∀ j, mBead * qDDotTilde t j +
      cs * (Matrix.poissonTridiag Nb *ᵥ qDotTilde t) j +
      ks * (Matrix.poissonTridiag Nb *ᵥ qTilde t) j = forcing t j) :
    HasDerivAt (fun s ↦ shapeModeEnergy mBead ks (qTilde s) (qDotTilde s))
      (-cs * dotProduct (qDotTilde t) (Matrix.poissonTridiag Nb *ᵥ qDotTilde t) +
        ∑ j : Fin Nb, qDotTilde t j * forcing t j) t := by
  have hkin : HasDerivAt (fun s ↦ (1 / 2) * mBead * ∑ j : Fin Nb, qDotTilde s j ^ 2)
      (∑ j : Fin Nb, qDotTilde t j * (mBead * qDDotTilde t j)) t := by
    refine ((hasDerivAt_finset_sum Finset.univ fun j _ ↦
      (hqDot j).pow 2).const_mul ((1 / 2) * mBead)).congr_deriv ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hpot : HasDerivAt
      (fun s ↦ (1 / 2) * ks * dotProduct (qTilde s) (Matrix.poissonTridiag Nb *ᵥ qTilde s))
      (∑ j : Fin Nb, qDotTilde t j * (ks * (Matrix.poissonTridiag Nb *ᵥ qTilde t) j)) t := by
    refine ((hasDerivAt_quadForm_poissonTridiag hq).const_mul ((1 / 2) * ks)).congr_deriv ?_
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine (hkin.add hpot).congr_deriv ?_
  have hdamp : -cs * dotProduct (qDotTilde t) (Matrix.poissonTridiag Nb *ᵥ qDotTilde t) =
      ∑ j : Fin Nb, qDotTilde t j * (-cs * (Matrix.poissonTridiag Nb *ᵥ qDotTilde t) j) := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdamp, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by linear_combination qDotTilde t j * hODE j

private lemma sum_weighted_young {Nb : ℕ} {w c : ℝ} (hw : 0 < w) (u v : Fin Nb → ℝ) :
    (∑ j : Fin Nb, u j * (c * v j)) ≤
      (w / 2) * (∑ j : Fin Nb, u j ^ 2) + (c ^ 2 / (2 * w)) * (∑ j : Fin Nb, v j ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsq : 0 ≤ (Real.sqrt w * u j - c * v j / Real.sqrt w) ^ 2 := sq_nonneg _
  have hid : (w / 2) * u j ^ 2 + (c ^ 2 / (2 * w)) * v j ^ 2 - u j * (c * v j) =
      (1 / 2) * (Real.sqrt w * u j - c * v j / Real.sqrt w) ^ 2 := by
    rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt hw.le]
    field_simp [(Real.sqrt_pos.mpr hw).ne']; ring
  linarith

/-- Kinetic-dissipation inequality for `shapeModeEnergy`:
`W'(t) ≤ -(c_s μ_1 / 2) ∑_j q̃̇_j(t)^2 + (1 / (2 c_s μ_1)) ∑_j f_j(t)^2`. -/
theorem shapeModeEnergy_hasDerivAt_le {mBead cs ks : ℝ} (hcs : 0 < cs) {Nb : ℕ}
    {qTilde qDotTilde qDDotTilde forcing : ℝ → Fin Nb → ℝ} {t : ℝ}
    (hq : ∀ j, HasDerivAt (fun s ↦ qTilde s j) (qDotTilde t j) t)
    (hqDot : ∀ j, HasDerivAt (fun s ↦ qDotTilde s j) (qDDotTilde t j) t)
    (hODE : ∀ j, mBead * qDDotTilde t j +
      cs * (Matrix.poissonTridiag Nb *ᵥ qDotTilde t) j +
      ks * (Matrix.poissonTridiag Nb *ᵥ qTilde t) j = forcing t j) :
    ∃ W' : ℝ, HasDerivAt (fun s ↦ shapeModeEnergy mBead ks (qTilde s) (qDotTilde s)) W' t ∧
      W' ≤ -(cs * (4 / ((Nb + 1 : ℕ) : ℝ) ^ 2) / 2) * (∑ j : Fin Nb, qDotTilde t j ^ 2) +
        (1 / (2 * cs * (4 / ((Nb + 1 : ℕ) : ℝ) ^ 2))) * (∑ j : Fin Nb, forcing t j ^ 2) := by
  refine ⟨_, shapeModeEnergy_hasDerivAt hq hqDot hODE, ?_⟩
  set mu1 : ℝ := 4 / ((Nb + 1 : ℕ) : ℝ) ^ 2; set Sdd : ℝ := ∑ j : Fin Nb, qDotTilde t j ^ 2
  have hcmu : 0 < cs * mu1 := by positivity
  have hdamp : -cs * dotProduct (qDotTilde t) (Matrix.poissonTridiag Nb *ᵥ qDotTilde t) ≤
      -(cs * mu1) * Sdd := by
    nlinarith [poissonTridiag_coercive Nb (qDotTilde t)]
  have hyoung : (∑ j : Fin Nb, qDotTilde t j * forcing t j) ≤
      (cs * mu1 / 2) * Sdd + (1 / (2 * cs * mu1)) * (∑ j : Fin Nb, forcing t j ^ 2) := by
    have hy := sum_weighted_young hcmu (qDotTilde t) (forcing t) (c := 1)
    rw [show (∑ j : Fin Nb, qDotTilde t j * ((1 : ℝ) * forcing t j)) =
          ∑ j : Fin Nb, qDotTilde t j * forcing t j from Finset.sum_congr rfl fun j _ ↦ by ring,
      show (1 : ℝ) ^ 2 / (2 * (cs * mu1)) = 1 / (2 * cs * mu1) by ring] at hy
    exact hy
  linarith

/-- Cross-term coupling weight `ε` for the augmented shape-mode Lyapunov function. -/
noncomputable def shapeCrossWeight (mBead cs ks : ℝ) (Nb : ℕ) : ℝ :=
  min (ks / cs) (min (cs * (4 / ((Nb + 1 : ℕ) : ℝ) ^ 2) / (4 * mBead))
    ((1 / 2) * Real.sqrt (ks * (4 / ((Nb + 1 : ℕ) : ℝ) ^ 2) / mBead)))
private lemma shapeCrossWeight_pos {mBead cs ks : ℝ} (hm : 0 < mBead) (hcs : 0 < cs)
    (hks : 0 < ks) (Nb : ℕ) : 0 < shapeCrossWeight mBead cs ks Nb := by
  unfold shapeCrossWeight; refine lt_min (div_pos hks hcs) (lt_min ?_ ?_) <;> positivity

/-- Cross-term augmented shape-mode Lyapunov function `W_ε = W + ε m_bead ∑_j q̃_j q̃̇_j`. -/
noncomputable def augmentedShapeEnergy (mBead cs ks : ℝ) {Nb : ℕ}
    (qTilde qDotTilde : Fin Nb → ℝ) : ℝ :=
  shapeModeEnergy mBead ks qTilde qDotTilde +
    shapeCrossWeight mBead cs ks Nb * mBead * (∑ j : Fin Nb, qTilde j * qDotTilde j)

private lemma augmentedShapeEnergy_sandwich {mBead cs ks : ℝ} (hm : 0 < mBead) (hcs : 0 < cs)
    (hks : 0 < ks) {Nb : ℕ} (qTilde qDotTilde : Fin Nb → ℝ) :
    (1 / 2) * shapeModeEnergy mBead ks qTilde qDotTilde ≤
      augmentedShapeEnergy mBead cs ks qTilde qDotTilde ∧
    augmentedShapeEnergy mBead cs ks qTilde qDotTilde ≤
      (3 / 2) * shapeModeEnergy mBead ks qTilde qDotTilde := by
  set mu1 : ℝ := 4 / ((Nb + 1 : ℕ) : ℝ) ^ 2; set eps : ℝ := shapeCrossWeight mBead cs ks Nb
  have heps_nn : 0 ≤ eps := (shapeCrossWeight_pos hm hcs hks Nb).le
  have heps_sq : eps ^ 2 ≤ ks * mu1 / (4 * mBead) := by
    have hle := (min_le_right (ks / cs) _).trans
      (min_le_right (cs * mu1 / (4 * mBead)) ((1 / 2) * Real.sqrt (ks * mu1 / mBead)))
    calc eps ^ 2 ≤ ((1 / 2) * Real.sqrt (ks * mu1 / mBead)) ^ 2 := pow_le_pow_left₀ heps_nn hle 2
      _ = ks * mu1 / (4 * mBead) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h1 : |eps * mBead * (∑ j : Fin Nb, qTilde j * qDotTilde j)| ≤
      ∑ j : Fin Nb, eps * mBead * |qTilde j * qDotTilde j| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg heps_nn hm.le)]
    exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (mul_nonneg heps_nn hm.le)).trans_eq (Finset.mul_sum _ _ _)
  have h2 : (∑ j : Fin Nb, eps * mBead * |qTilde j * qDotTilde j|) ≤
      (1 / 4) * ks * mu1 * (∑ j : Fin Nb, qTilde j ^ 2) +
        (1 / 4) * mBead * (∑ j : Fin Nb, qDotTilde j ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have heps_le : eps * mBead ≤ Real.sqrt (ks * mu1 / 2) * Real.sqrt (mBead / 2) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      calc eps ^ 2 * mBead ^ 2 ≤ (ks * mu1 / (4 * mBead)) * mBead ^ 2 :=
            mul_le_mul_of_nonneg_right heps_sq (sq_nonneg _)
        _ = ks * mu1 / 2 * (mBead / 2) := by field_simp [hm.ne']; ring
    have hsq : 0 ≤ (Real.sqrt (ks * mu1 / 2) * |qTilde j| -
        Real.sqrt (mBead / 2) * |qDotTilde j|) ^ 2 := sq_nonneg _
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      sq_abs, sq_abs] at hsq
    rw [abs_mul]; nlinarith [mul_nonneg (abs_nonneg (qTilde j)) (abs_nonneg (qDotTilde j))]
  have hpot := mul_le_mul_of_nonneg_left (poissonTridiag_coercive Nb qTilde)
    (by positivity : 0 ≤ (1 / 4) * ks)
  rw [← mul_assoc ((1 / 4) * ks) mu1] at hpot
  have hcross_abs : |eps * mBead * (∑ j : Fin Nb, qTilde j * qDotTilde j)| ≤
      (1 / 2) * shapeModeEnergy mBead ks qTilde qDotTilde := by rw [shapeModeEnergy_def]; linarith
  rcases abs_le.mp hcross_abs with ⟨_, _⟩
  rw [augmentedShapeEnergy]; exact ⟨by linarith, by linarith⟩

/-- Exponential decay rate `α_b > 0` for `augmentedShapeEnergy`. -/
noncomputable def shapeDecayRate (mBead cs ks : ℝ) (Nb : ℕ) : ℝ :=
  (2 / 3) * min (cs * (4 / ((Nb + 1 : ℕ) : ℝ) ^ 2) / (4 * mBead))
    (shapeCrossWeight mBead cs ks Nb / 2)
private lemma shapeDecayRate_pos {mBead cs ks : ℝ} (hm : 0 < mBead) (hcs : 0 < cs)
    (hks : 0 < ks) (Nb : ℕ) : 0 < shapeDecayRate mBead cs ks Nb := by
  unfold shapeDecayRate
  exact mul_pos (by positivity)
    (lt_min (by positivity) (half_pos (shapeCrossWeight_pos hm hcs hks Nb)))

/-- Forcing gain `D_b / ‖q̄̈‖₂² > 0` for `augmentedShapeEnergy`. -/
noncomputable def shapeForcingGain (mBead cs ks : ℝ) (Nb : ℕ) : ℝ :=
  2 * mBead ^ 2 / (cs * (4 / ((Nb + 1 : ℕ) : ℝ) ^ 2)) +
    shapeCrossWeight mBead cs ks Nb * mBead ^ 2 / (ks * (4 / ((Nb + 1 : ℕ) : ℝ) ^ 2))
private lemma shapeForcingGain_pos {mBead cs ks : ℝ} (hm : 0 < mBead) (hcs : 0 < cs)
    (hks : 0 < ks) (Nb : ℕ) : 0 < shapeForcingGain mBead cs ks Nb := by
  unfold shapeForcingGain; have heps := shapeCrossWeight_pos hm hcs hks Nb; positivity

private lemma augmentedShapeEnergy_hasDerivAt {mBead cs ks : ℝ} {Nb : ℕ}
    {qTilde qDotTilde qDDotTilde qBarDDot : ℝ → Fin Nb → ℝ} {t : ℝ}
    (hq : ∀ j, HasDerivAt (fun s ↦ qTilde s j) (qDotTilde t j) t)
    (hqDot : ∀ j, HasDerivAt (fun s ↦ qDotTilde s j) (qDDotTilde t j) t)
    (hODE : ∀ j, mBead * qDDotTilde t j +
      cs * (Matrix.poissonTridiag Nb *ᵥ qDotTilde t) j +
      ks * (Matrix.poissonTridiag Nb *ᵥ qTilde t) j = -mBead * qBarDDot t j) :
    HasDerivAt (fun s ↦ augmentedShapeEnergy mBead cs ks (qTilde s) (qDotTilde s))
      ((-cs * dotProduct (qDotTilde t) (Matrix.poissonTridiag Nb *ᵥ qDotTilde t) +
        ∑ j : Fin Nb, qDotTilde t j * (-mBead * qBarDDot t j)) +
        (shapeCrossWeight mBead cs ks Nb * mBead * (∑ j : Fin Nb, qDotTilde t j ^ 2) -
          shapeCrossWeight mBead cs ks Nb * cs *
            dotProduct (qTilde t) (Matrix.poissonTridiag Nb *ᵥ qDotTilde t) -
          shapeCrossWeight mBead cs ks Nb * ks *
            dotProduct (qTilde t) (Matrix.poissonTridiag Nb *ᵥ qTilde t) -
          shapeCrossWeight mBead cs ks Nb * mBead *
            (∑ j : Fin Nb, qTilde t j * qBarDDot t j))) t := by
  set eps := shapeCrossWeight mBead cs ks Nb
  have hW := shapeModeEnergy_hasDerivAt (forcing := fun s j ↦ -mBead * qBarDDot s j) hq hqDot hODE
  refine hW.add (((hasDerivAt_finset_sum Finset.univ fun j _ ↦
    (hq j).mul (hqDot j)).const_mul (eps * mBead)).congr_deriv ?_)
  have hqdd : ∀ j : Fin Nb, eps * mBead * (qTilde t j * qDDotTilde t j) =
      -(eps * qTilde t j * (cs * (Matrix.poissonTridiag Nb *ᵥ qDotTilde t) j)) -
        eps * qTilde t j * (ks * (Matrix.poissonTridiag Nb *ᵥ qTilde t) j) -
        eps * qTilde t j * (mBead * qBarDDot t j) :=
    fun j ↦ by linear_combination eps * qTilde t j * hODE j
  rw [Finset.mul_sum]
  simp_rw [mul_add, hqdd, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [show (∑ j : Fin Nb, eps * mBead * (qDotTilde t j * qDotTilde t j)) =
        eps * mBead * (∑ j : Fin Nb, qDotTilde t j ^ 2) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
    show (∑ j : Fin Nb, eps * qTilde t j * (mBead * qBarDDot t j)) =
        eps * mBead * (∑ j : Fin Nb, qTilde t j * qBarDDot t j) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
    sum_eps_poissonTridiag_mulVec eps cs (qTilde t) (qDotTilde t),
    sum_eps_poissonTridiag_mulVec eps ks (qTilde t) (qTilde t)]; ring

private lemma poissonTridiag_bilinear_cross_le {Nb : ℕ} {eps cs ks : ℝ} (heps : 0 < eps)
    (hks : 0 < ks) (x y : Fin Nb → ℝ) :
    -eps * cs * dotProduct x (Matrix.poissonTridiag Nb *ᵥ y) ≤
      (1 / 2) * eps * ks * dotProduct x (Matrix.poissonTridiag Nb *ᵥ x) +
        (eps * cs ^ 2 / (2 * ks)) * dotProduct y (Matrix.poissonTridiag Nb *ᵥ y) := by
  let z : Fin Nb → ℝ := fun j ↦ ks * x j + cs * y j
  have hQuadNn : 0 ≤ dotProduct z (Matrix.poissonTridiag Nb *ᵥ z) := by
    have hCo := poissonTridiag_coercive Nb z
    exact le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hCo
  have hSym := (Matrix.isSymm_poissonTridiag Nb).dotProduct_mulVec_comm (x := x) (y := y)
  have hExpand : dotProduct z (Matrix.poissonTridiag Nb *ᵥ z) =
      ks ^ 2 * dotProduct x (Matrix.poissonTridiag Nb *ᵥ x) +
        2 * ks * cs * dotProduct x (Matrix.poissonTridiag Nb *ᵥ y) +
        cs ^ 2 * dotProduct y (Matrix.poissonTridiag Nb *ᵥ y) := by
    have hz : z = ks • x + cs • y := rfl
    rw [hz, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      dotProduct_add, add_dotProduct, add_dotProduct,
      smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hSym]
    ring
  have hScaled := mul_nonneg (div_nonneg heps.le (by positivity : 0 ≤ 2 * ks)) hQuadNn
  rw [hExpand] at hScaled
  have hid : (1 / 2) * eps * ks * dotProduct x (Matrix.poissonTridiag Nb *ᵥ x) +
      (eps * cs ^ 2 / (2 * ks)) * dotProduct y (Matrix.poissonTridiag Nb *ᵥ y) -
      (-eps * cs * dotProduct x (Matrix.poissonTridiag Nb *ᵥ y)) =
      eps / (2 * ks) *
        (ks ^ 2 * dotProduct x (Matrix.poissonTridiag Nb *ᵥ x) +
          2 * ks * cs * dotProduct x (Matrix.poissonTridiag Nb *ᵥ y) +
          cs ^ 2 * dotProduct y (Matrix.poissonTridiag Nb *ᵥ y)) := by
    field_simp [hks.ne']
    ring
  linarith

private lemma augmentedShapeEnergy_decay_bound {mBead cs ks : ℝ} (hm : 0 < mBead)
    (hcs : 0 < cs) (hks : 0 < ks) (Nb : ℕ) {Sdd Bqq : ℝ} (hSdd : 0 ≤ Sdd) (hBqq : 0 ≤ Bqq) :
    -(cs * (4 / ((Nb + 1 : ℕ) : ℝ) ^ 2) / 8) * Sdd -
        (1 / 4) * shapeCrossWeight mBead cs ks Nb * ks * Bqq ≤
      -(3 / 2) * shapeDecayRate mBead cs ks Nb * ((1 / 2) * mBead * Sdd + (1 / 2) * ks * Bqq) := by
  set mu1 : ℝ := 4 / ((Nb + 1 : ℕ) : ℝ) ^ 2
  set eps : ℝ := shapeCrossWeight mBead cs ks Nb; set alphaB : ℝ := shapeDecayRate mBead cs ks Nb
  have halpha1 : (3 / 2) * alphaB ≤ cs * mu1 / (4 * mBead) := by
    have h := min_le_left (cs * mu1 / (4 * mBead)) (eps / 2)
    dsimp [alphaB, shapeDecayRate, mu1, eps]; linarith
  have halpha2 : (3 / 2) * alphaB ≤ eps / 2 := by
    have h := min_le_right (cs * mu1 / (4 * mBead)) (eps / 2)
    dsimp [alphaB, shapeDecayRate, mu1, eps]; linarith
  have h1 : (3 / 2) * alphaB * ((1 / 2) * mBead * Sdd) ≤ (cs * mu1 / 8) * Sdd := by
    calc (3 / 2) * alphaB * ((1 / 2) * mBead * Sdd)
        = ((3 / 2) * alphaB) * ((1 / 2) * mBead) * Sdd := by ring
      _ ≤ (cs * mu1 / (4 * mBead)) * ((1 / 2) * mBead) * Sdd := by gcongr
      _ = (cs * mu1 / 8) * Sdd := by field_simp [hm.ne']; ring
  have h2 : (3 / 2) * alphaB * ((1 / 2) * ks * Bqq) ≤ (1 / 4) * eps * ks * Bqq := by
    calc (3 / 2) * alphaB * ((1 / 2) * ks * Bqq)
        = ((3 / 2) * alphaB) * ((1 / 2) * ks) * Bqq := by ring
      _ ≤ (eps / 2) * ((1 / 2) * ks) * Bqq := by gcongr
      _ = (1 / 4) * eps * ks * Bqq := by ring
  linarith

/-- Differential Lyapunov inequality for `augmentedShapeEnergy`:
`W_ε'(t) ≤ -α_b W_ε(t) + D_b` along the forced Kelvin--Voigt shape-mode ODE. -/
theorem augmentedShapeEnergy_hasDerivAt_le {mBead cs ks : ℝ}
    (hm : 0 < mBead) (hcs : 0 < cs) (hks : 0 < ks) {Nb : ℕ}
    {qTilde qDotTilde qDDotTilde qBarDDot : ℝ → Fin Nb → ℝ} {t : ℝ}
    (hq : ∀ j, HasDerivAt (fun s ↦ qTilde s j) (qDotTilde t j) t)
    (hqDot : ∀ j, HasDerivAt (fun s ↦ qDotTilde s j) (qDDotTilde t j) t)
    (hODE : ∀ j, mBead * qDDotTilde t j +
      cs * (Matrix.poissonTridiag Nb *ᵥ qDotTilde t) j +
      ks * (Matrix.poissonTridiag Nb *ᵥ qTilde t) j = -mBead * qBarDDot t j) :
    ∃ V' : ℝ,
      HasDerivAt (fun s ↦ augmentedShapeEnergy mBead cs ks (qTilde s) (qDotTilde s)) V' t ∧
      V' ≤ -shapeDecayRate mBead cs ks Nb *
          augmentedShapeEnergy mBead cs ks (qTilde t) (qDotTilde t) +
        shapeForcingGain mBead cs ks Nb * (∑ j : Fin Nb, qBarDDot t j ^ 2) := by
  refine ⟨_, augmentedShapeEnergy_hasDerivAt hq hqDot hODE, ?_⟩
  set mu1 : ℝ := 4 / ((Nb + 1 : ℕ) : ℝ) ^ 2
  set eps : ℝ := shapeCrossWeight mBead cs ks Nb; set alphaB := shapeDecayRate mBead cs ks Nb
  have hmu1 : 0 < mu1 := by positivity
  have heps_pos : 0 < eps := shapeCrossWeight_pos hm hcs hks Nb
  have heps_kc : eps ≤ ks / cs := min_le_left _ _
  have heps_cm : eps ≤ cs * mu1 / (4 * mBead) := (min_le_right _ _).trans (min_le_left _ _)
  let Bqq := dotProduct (qTilde t) (Matrix.poissonTridiag Nb *ᵥ qTilde t)
  let Bqd := dotProduct (qTilde t) (Matrix.poissonTridiag Nb *ᵥ qDotTilde t)
  let Bdd := dotProduct (qDotTilde t) (Matrix.poissonTridiag Nb *ᵥ qDotTilde t)
  let Sdd := ∑ j : Fin Nb, qDotTilde t j ^ 2; let Sqq := ∑ j : Fin Nb, qTilde t j ^ 2
  let Sff := ∑ j : Fin Nb, qBarDDot t j ^ 2
  have hB_cross := poissonTridiag_bilinear_cross_le (cs := cs) heps_pos hks (qTilde t) (qDotTilde t)
  have hBdd_coerc : mu1 * Sdd ≤ Bdd := poissonTridiag_coercive Nb (qDotTilde t)
  have hBqq_coerc : mu1 * Sqq ≤ Bqq := poissonTridiag_coercive Nb (qTilde t)
  have hBdd_nn : 0 ≤ Bdd :=
    (mul_nonneg hmu1.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hBdd_coerc
  have heps_quad : eps * cs ^ 2 / (2 * ks) ≤ cs / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith [(le_div_iff₀ hcs).mp heps_kc]
  have hforce1 : (∑ j : Fin Nb, qDotTilde t j * (-mBead * qBarDDot t j)) ≤
      (cs * mu1 / 8) * Sdd + (2 * mBead ^ 2 / (cs * mu1)) * Sff := by
    have hy := sum_weighted_young (by positivity : 0 < cs * mu1 / 4) (qDotTilde t) (qBarDDot t)
      (c := -mBead)
    have h2 : (-mBead) ^ 2 / (2 * (cs * mu1 / 4)) * Sff = (2 * mBead ^ 2 / (cs * mu1)) * Sff := by
      field_simp [(by positivity : cs * mu1 ≠ 0)]; ring
    linarith
  have hforce2 : -eps * mBead * (∑ j : Fin Nb, qTilde t j * qBarDDot t j) ≤
      (1 / 4) * eps * ks * mu1 * Sqq + (eps * mBead ^ 2 / (ks * mu1)) * Sff := by
    have hy := sum_weighted_young (by positivity : 0 < eps * ks * mu1 / 2) (qTilde t) (qBarDDot t)
      (c := -eps * mBead)
    have h2 : (-eps * mBead) ^ 2 / (2 * (eps * ks * mu1 / 2)) * Sff =
        (eps * mBead ^ 2 / (ks * mu1)) * Sff := by
      field_simp [heps_pos.ne', (by positivity : ks * mu1 ≠ 0)]
    have h3 : -eps * mBead * (∑ j : Fin Nb, qTilde t j * qBarDDot t j) =
        ∑ j : Fin Nb, qTilde t j * (-eps * mBead * qBarDDot t j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hSdd_nn : 0 ≤ Sdd := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have heps_m : eps * mBead ≤ cs * mu1 / 4 := by
    rw [← div_div] at heps_cm; exact (le_div_iff₀ hm).mp heps_cm
  have hkin_diss : -(cs / 2) * Bdd + eps * mBead * Sdd + (cs * mu1 / 8) * Sdd ≤
      -(cs * mu1 / 8) * Sdd := by nlinarith
  have hpot_diss : -(1 / 2) * eps * ks * Bqq + (1 / 4) * eps * ks * mu1 * Sqq ≤
      -(1 / 4) * eps * ks * Bqq := by
    nlinarith [mul_le_mul_of_nonneg_left hBqq_coerc (by positivity : 0 ≤ (1 / 4) * eps * ks)]
  have hW_decay := augmentedShapeEnergy_decay_bound hm hcs hks Nb hSdd_nn
    ((mul_nonneg hmu1.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hBqq_coerc)
  rw [← shapeModeEnergy_def] at hW_decay
  have hsand := (augmentedShapeEnergy_sandwich hm hcs hks (qTilde t) (qDotTilde t)).2
  have halpha_nn : 0 ≤ alphaB := (shapeDecayRate_pos hm hcs hks Nb).le
  have hW_aug_decay : -(3 / 2) * alphaB * shapeModeEnergy mBead ks (qTilde t) (qDotTilde t) ≤
      -alphaB * augmentedShapeEnergy mBead cs ks (qTilde t) (qDotTilde t) := by nlinarith
  have hBdd_step : -cs * Bdd + (eps * cs ^ 2 / (2 * ks)) * Bdd ≤ -(cs / 2) * Bdd := by nlinarith
  have hgain_eq : shapeForcingGain mBead cs ks Nb * Sff =
      (2 * mBead ^ 2 / (cs * mu1)) * Sff + (eps * mBead ^ 2 / (ks * mu1)) * Sff := by
    dsimp [shapeForcingGain, mu1, eps]; ring
  change (-cs * Bdd + ∑ j : Fin Nb, qDotTilde t j * (-mBead * qBarDDot t j)) +
      (eps * mBead * Sdd - eps * cs * Bqd - eps * ks * Bqq -
        eps * mBead * (∑ j : Fin Nb, qTilde t j * qBarDDot t j)) ≤
      -alphaB * augmentedShapeEnergy mBead cs ks (qTilde t) (qDotTilde t) +
        shapeForcingGain mBead cs ks Nb * Sff
  rw [hgain_eq]; linarith

/-- Slow-manifold Gronwall bound on `shapeModeEnergy` via
`ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg`:
if `W_ε(0) ≤ D_b / α_b` and `‖q̄̈(s)‖₂² ≤ (1 + W_max)^2 δ^2` for `s ≥ 0`, then
`W(t) ≤ 2 D_b / α_b` for all `t ≥ 0`. -/
theorem shapeModeEnergy_slowManifold_le {mBead cs ks delta wMax : ℝ}
    (hm : 0 < mBead) (hcs : 0 < cs) (hks : 0 < ks) {Nb : ℕ}
    {qTilde qDotTilde qDDotTilde qBarDDot : ℝ → Fin Nb → ℝ}
    (hq : ∀ t ≥ 0, ∀ j, HasDerivAt (fun s ↦ qTilde s j) (qDotTilde t j) t)
    (hqDot : ∀ t ≥ 0, ∀ j, HasDerivAt (fun s ↦ qDotTilde s j) (qDDotTilde t j) t)
    (hODE : ∀ t ≥ 0, ∀ j, mBead * qDDotTilde t j +
      cs * (Matrix.poissonTridiag Nb *ᵥ qDotTilde t) j +
      ks * (Matrix.poissonTridiag Nb *ᵥ qTilde t) j = -mBead * qBarDDot t j)
    (hAcc : ∀ t ≥ 0, (∑ j : Fin Nb, qBarDDot t j ^ 2) ≤ (1 + wMax) ^ 2 * delta ^ 2)
    (hInit : augmentedShapeEnergy mBead cs ks (qTilde 0) (qDotTilde 0) ≤
      shapeForcingGain mBead cs ks Nb * ((1 + wMax) ^ 2 * delta ^ 2) /
        shapeDecayRate mBead cs ks Nb)
    {t : ℝ} (ht : 0 ≤ t) :
    shapeModeEnergy mBead ks (qTilde t) (qDotTilde t) ≤
      2 * (shapeForcingGain mBead cs ks Nb * ((1 + wMax) ^ 2 * delta ^ 2) /
        shapeDecayRate mBead cs ks Nb) := by
  set alphaB := shapeDecayRate mBead cs ks Nb
  set Db := shapeForcingGain mBead cs ks Nb * ((1 + wMax) ^ 2 * delta ^ 2)
  have halpha : 0 < alphaB := shapeDecayRate_pos hm hcs hks Nb
  have hgain : 0 < shapeForcingGain mBead cs ks Nb := shapeForcingGain_pos hm hcs hks Nb
  let V : ℝ → ℝ := fun s ↦ augmentedShapeEnergy mBead cs ks (qTilde s) (qDotTilde s)
  have hVd_all : ∀ s : ℝ, ∃ d : ℝ, 0 ≤ s → HasDerivAt V d s ∧ d ≤ -alphaB * V s + Db := by
    intro s; by_cases hs : 0 ≤ s
    · obtain ⟨d, hd, hdle⟩ :=
        augmentedShapeEnergy_hasDerivAt_le hm hcs hks (hq s hs) (hqDot s hs) (hODE s hs)
      exact ⟨d, fun _ ↦ ⟨hd, by nlinarith [mul_le_mul_of_nonneg_left (hAcc s hs) hgain.le]⟩⟩
    · exact ⟨0, fun h ↦ absurd h hs⟩
  classical
  choose V' hV' using hVd_all
  have hgronwall := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg halpha
    (fun s hs ↦ (hV' s hs).1.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hV' s hs).1.hasDerivWithinAt) (fun s hs ↦ (hV' s hs).2) ht
  have hexp_pos : 0 < Real.exp (-alphaB * t) := Real.exp_pos _
  have hexp_le1 : Real.exp (-alphaB * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hVt : V t ≤ Db / alphaB := by nlinarith [mul_le_mul_of_nonneg_right hInit hexp_pos.le]
  linarith [(augmentedShapeEnergy_sandwich hm hcs hks (qTilde t) (qDotTilde t)).1]

/-- Slack-excursion-bounded operating domain `Ω_τ^dwell` (`\eqref{eq:omega-dwell}`):
1. `0 ≤ τ_slack,max`,
2. every slack interval `[a, b]` on which `ℓ(s) < L` has duration `b - a ≤ τ_slack,max`,
3. the realized slack duty cycle `η` satisfies `0 ≤ η ≤ η_max` and vanishes whenever the chord is
   all-taut (`(∀ s ≥ 0, L ≤ ℓ(s)) → η = 0`), while any finite slack-run family `{(a_r, b_r)}` inside
   a mission window `[t₀, t₁]` (`0 ≤ t₀ < t₁`) with pairwise non-overlapping slack runs satisfies
   `∑_r (b_r - a_r) ≤ η * (t₁ - t₀)`. -/
def SlackExcursionDomain (L tauSlackMax etaMax : ℝ) : Set ((ℝ → ℝ) × ℝ) :=
  {p | 0 ≤ tauSlackMax ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → (∀ s ∈ Set.Icc a b, p.1 s < L) → b - a ≤ tauSlackMax) ∧
    0 ≤ p.2 ∧ p.2 ≤ etaMax ∧ ((∀ s ≥ 0, L ≤ p.1 s) → p.2 = 0)}
lemma slackExcursionDomain_def (L tauSlackMax etaMax : ℝ) :
    SlackExcursionDomain L tauSlackMax etaMax =
      {p | 0 ≤ tauSlackMax ∧
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → (∀ s ∈ Set.Icc a b, p.1 s < L) → b - a ≤ tauSlackMax) ∧
        0 ≤ p.2 ∧ p.2 ≤ etaMax ∧ ((∀ s ≥ 0, L ≤ p.1 s) → p.2 = 0)} := rfl
@[simp, grind =] lemma mem_slackExcursionDomain_iff {L tauSlackMax etaMax : ℝ}
    {p : (ℝ → ℝ) × ℝ} :
    p ∈ SlackExcursionDomain L tauSlackMax etaMax ↔
      0 ≤ tauSlackMax ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → (∀ s ∈ Set.Icc a b, p.1 s < L) → b - a ≤ tauSlackMax) ∧
      0 ≤ p.2 ∧ p.2 ≤ etaMax ∧ ((∀ s ≥ 0, L ≤ p.1 s) → p.2 = 0) := Iff.rfl

/-- Explicit taut-cable shape-mode error constant `C_1 > 0` depending only on
`(m_bead, c_s, k_s, N_b, W_max)`. -/
noncomputable def reductionC1 (mBead cs ks : ℝ) (Nb : ℕ) (wMax : ℝ) : ℝ :=
  Real.sqrt (4 * ks * shapeForcingGain mBead cs ks Nb /
    ((4 / ((Nb + 1 : ℕ) : ℝ) ^ 2) * shapeDecayRate mBead cs ks Nb)) * (1 + wMax)
/-- Strict positivity of `reductionC1` for positive bead parameters and `wMax ≥ 0`. -/
theorem reductionC1_pos {mBead cs ks wMax : ℝ} (hm : 0 < mBead) (hcs : 0 < cs)
    (hks : 0 < ks) (hw : 0 ≤ wMax) (Nb : ℕ) : 0 < reductionC1 mBead cs ks Nb wMax := by
  unfold reductionC1; have h1 := shapeForcingGain_pos hm hcs hks Nb
  have h2 := shapeDecayRate_pos hm hcs hks Nb
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (by linarith)

/-- Explicit slack re-tension overshoot constant `C_2 > 0` depending only on
`(k_s, N_b, W_max, τ_slack,max)`. -/
noncomputable def reductionC2 (ks : ℝ) (Nb : ℕ) (wMax tauSlackMax : ℝ) : ℝ :=
  effectiveRopeStiffness ks Nb * (1 + wMax) * (tauSlackMax ^ 2 + 1)
/-- Strict positivity of `reductionC2` for `ks > 0`, `wMax ≥ 0`, `tauSlackMax ≥ 0`. -/
theorem reductionC2_pos {ks wMax tauSlackMax : ℝ} (hks : 0 < ks) (hw : 0 ≤ wMax)
    (htau : 0 ≤ tauSlackMax) (Nb : ℕ) : 0 < reductionC2 ks Nb wMax tauSlackMax := by
  unfold reductionC2; have hkeff := effectiveRopeStiffness_pos hks Nb
  have htau2 : 0 ≤ tauSlackMax ^ 2 := pow_nonneg htau 2; positivity

/-- **Theorem 1 (Taut-cable reduction)**: on `SlackExcursionDomain L τ_slack,max η_max` over a
mission window `[t₀, t₁]` (`0 ≤ t₀ < t₁`), let `{(a_r, b_r)}_{r < K}` be the slack runs in
`[t₀, t₁]` whose cumulative duration satisfies the realized duty-cycle bound
`∑_{r < K} (b_r - a_r) ≤ η * (t₁ - t₀)`.
1. (**Part 1 — Instantaneous taut shape-mode bound**): on every taut instant (`L ≤ ℓ(t)`), the
   drone-side end-segment tension `T_true(t) = T^qs(t) + k_s q̃_{N_b - 1}(t)` tracks
   `T^qs(t) = k_eff (ℓ(t) - L)^+` within `C_1 δ`.
2. (**Part 2 — Duty-cycle-averaged slack re-tension bound**): when each slack run `[a_r, b_r]`
   has chord sag `0 ≤ Δℓ_sag(t) ≤ (1 + W_max) (b_r - a_r)^2` and un-pre-multiplied re-tension
   overshoot `|T_true(t) - (T^qs(t) + k_s q̃_{N_b - 1}(t))| ≤ k_eff Δℓ_sag(t)`, the window-averaged
   slack overshoot `(1 / (t₁ - t₀)) * ∑_{r < K} (b_r - a_r) * supSlackErr r` is bounded by
   `C_2 η ≤ C_2 η_max`, giving the combined reduction bound `C_1 δ + C_2 η_max` with explicit
   `C_1, C_2 > 0` depending only on `(m_bead, c_s, k_s, N_b, W_max, τ_slack,max)`. -/
theorem tautCableReduction_theorem {mBead cs ks L g wMax tauSlackMax etaMax : ℝ}
    (hm : 0 < mBead) (hcs : 0 < cs) (hks : 0 < ks) (hw : 0 ≤ wMax)
    {Nb : ℕ} (hNb : 0 < Nb) {ell : ℝ → ℝ} {eta : ℝ}
    (hDom : (ell, eta) ∈ SlackExcursionDomain L tauSlackMax etaMax)
    {qTilde qDotTilde qDDotTilde qBarDDot : ℝ → Fin Nb → ℝ}
    (hq : ∀ t ≥ 0, ∀ j, HasDerivAt (fun s ↦ qTilde s j) (qDotTilde t j) t)
    (hqDot : ∀ t ≥ 0, ∀ j, HasDerivAt (fun s ↦ qDotTilde s j) (qDDotTilde t j) t)
    (hODE : ∀ t ≥ 0, ∀ j, mBead * qDDotTilde t j +
      cs * (Matrix.poissonTridiag Nb *ᵥ qDotTilde t) j +
      ks * (Matrix.poissonTridiag Nb *ᵥ qTilde t) j = -mBead * qBarDDot t j)
    (hAcc : ∀ t ≥ 0, (∑ j : Fin Nb, qBarDDot t j ^ 2) ≤ (1 + wMax) ^ 2 *
      timescaleRatio (ropeTimescale mBead ks) (pendulumPeriod L g) ^ 2)
    (hInit : augmentedShapeEnergy mBead cs ks (qTilde 0) (qDotTilde 0) ≤
      shapeForcingGain mBead cs ks Nb * ((1 + wMax) ^ 2 *
        timescaleRatio (ropeTimescale mBead ks) (pendulumPeriod L g) ^ 2) /
        shapeDecayRate mBead cs ks Nb)
    {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (ht01 : t0 < t1)
    {K : ℕ} (aRun bRun slackErrRun : Fin K → ℝ)
    (hRuns : ∀ r : Fin K, t0 ≤ aRun r ∧ aRun r ≤ bRun r ∧ bRun r ≤ t1 ∧
      (∀ s ∈ Set.Icc (aRun r) (bRun r), ell s < L) ∧
      0 ≤ slackErrRun r ∧
      slackErrRun r ≤ effectiveRopeStiffness ks Nb * ((1 + wMax) * (bRun r - aRun r) ^ 2))
    (hDuty : (∑ r : Fin K, (bRun r - aRun r)) ≤ eta * (t1 - t0))
    {Ttrue : ℝ → ℝ}
    (hTautEq : ∀ t ≥ 0, L ≤ ell t →
      Ttrue t = quasiStaticTension (effectiveRopeStiffness ks Nb) (ell t) L +
        ks * qTilde t ⟨Nb - 1, Nat.sub_lt hNb Nat.one_pos⟩) :
    let delta := timescaleRatio (ropeTimescale mBead ks) (pendulumPeriod L g)
    let avgSlackErr := (1 / (t1 - t0)) * ∑ r : Fin K, (bRun r - aRun r) * slackErrRun r
    (∀ t ≥ 0,
      |ks * qTilde t ⟨Nb - 1, Nat.sub_lt hNb Nat.one_pos⟩| ≤
        reductionC1 mBead cs ks Nb wMax * delta) ∧
    (∀ t ≥ 0, L ≤ ell t →
      |Ttrue t - quasiStaticTension (effectiveRopeStiffness ks Nb) (ell t) L| ≤
        reductionC1 mBead cs ks Nb wMax * delta) ∧
    avgSlackErr ≤ reductionC2 ks Nb wMax tauSlackMax * eta ∧
    (∀ t ≥ 0,
      |ks * qTilde t ⟨Nb - 1, Nat.sub_lt hNb Nat.one_pos⟩| + avgSlackErr ≤
        reductionC1 mBead cs ks Nb wMax * delta + reductionC2 ks Nb wMax tauSlackMax * etaMax) := by
  intro delta avgSlackErr
  obtain ⟨htau, hRunMax, heta0, hetaMax, _⟩ := mem_slackExcursionDomain_iff.mp hDom
  set mu1 : ℝ := 4 / ((Nb + 1 : ℕ) : ℝ) ^ 2
  set jEnd : Fin Nb := ⟨Nb - 1, Nat.sub_lt hNb Nat.one_pos⟩
  have hmu1 : 0 < mu1 := by positivity
  have hgain : 0 < shapeForcingGain mBead cs ks Nb := shapeForcingGain_pos hm hcs hks Nb
  have halpha : 0 < shapeDecayRate mBead cs ks Nb := shapeDecayRate_pos hm hcs hks Nb
  have hPart1 : ∀ t ≥ 0, |ks * qTilde t jEnd| ≤ reductionC1 mBead cs ks Nb wMax * delta := by
    intro t ht
    have hW := shapeModeEnergy_slowManifold_le hm hcs hks hq hqDot hODE hAcc hInit ht
    have hj_le := Finset.single_le_sum (fun j _ ↦ sq_nonneg (qTilde t j)) (Finset.mem_univ jEnd)
    have hkin_nn : 0 ≤ (1 / 2) * mBead * ∑ j : Fin Nb, qDotTilde t j ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hpot_le := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hj_le hmu1.le).trans
        (poissonTridiag_coercive Nb (qTilde t))) (by positivity : 0 ≤ (1 / 2) * ks)
    rw [← mul_assoc ((1 / 2) * ks) mu1] at hpot_le
    have hU_le_W : (1 / 2) * ks * mu1 * qTilde t jEnd ^ 2 ≤
        shapeModeEnergy mBead ks (qTilde t) (qDotTilde t) := by rw [shapeModeEnergy_def]; linarith
    have hqEnd_sq : (ks * qTilde t jEnd) ^ 2 ≤
        (4 * ks * shapeForcingGain mBead cs ks Nb / (mu1 * shapeDecayRate mBead cs ks Nb)) *
          (1 + wMax) ^ 2 * delta ^ 2 := by
      calc (ks * qTilde t jEnd) ^ 2
          = (2 * ks / mu1) * ((1 / 2) * ks * mu1 * qTilde t jEnd ^ 2) := by field_simp [hmu1.ne']
        _ ≤ (2 * ks / mu1) * (2 * (shapeForcingGain mBead cs ks Nb * ((1 + wMax) ^ 2 * delta ^ 2) /
            shapeDecayRate mBead cs ks Nb)) :=
            mul_le_mul_of_nonneg_left (hU_le_W.trans hW) (by positivity)
        _ = (4 * ks * shapeForcingGain mBead cs ks Nb / (mu1 * shapeDecayRate mBead cs ks Nb)) *
            (1 + wMax) ^ 2 * delta ^ 2 := by field_simp [hmu1.ne', halpha.ne']; ring
    refine le_of_sq_le_sq ?_ (mul_nonneg (reductionC1_pos hm hcs hks hw Nb).le
      (by dsimp [delta, timescaleRatio, ropeTimescale, pendulumPeriod]; positivity))
    unfold reductionC1; simp_rw [mul_pow]; rw [sq_abs, Real.sq_sqrt (by positivity)]; exact hqEnd_sq
  have hPart2 : avgSlackErr ≤ reductionC2 ks Nb wMax tauSlackMax * eta := by
    have hWinPos : 0 < t1 - t0 := sub_pos.mpr ht01
    have hkeff : 0 < effectiveRopeStiffness ks Nb := effectiveRopeStiffness_pos hks Nb
    have hC2Pos : 0 < reductionC2 ks Nb wMax tauSlackMax := reductionC2_pos hks hw htau Nb
    have hRunTerm : ∀ r : Fin K,
        (bRun r - aRun r) * slackErrRun r ≤
          reductionC2 ks Nb wMax tauSlackMax * (bRun r - aRun r) := by
      intro r
      obtain ⟨ht0a, hab, _, hslack, _, herr⟩ := hRuns r
      have hba0 : 0 ≤ bRun r - aRun r := sub_nonneg.mpr hab
      have hba_max : bRun r - aRun r ≤ tauSlackMax :=
        hRunMax (aRun r) (bRun r) (ht0.trans ht0a) hab hslack
      have hba_sq : (bRun r - aRun r) ^ 2 ≤ tauSlackMax ^ 2 + 1 := by
        have h1 := pow_le_pow_left₀ hba0 hba_max 2
        linarith
      have herr_c2 : slackErrRun r ≤ reductionC2 ks Nb wMax tauSlackMax := by
        refine herr.trans ?_
        rw [reductionC2]
        have h1w : 0 ≤ 1 + wMax := by linarith
        calc effectiveRopeStiffness ks Nb * ((1 + wMax) * (bRun r - aRun r) ^ 2)
            ≤ effectiveRopeStiffness ks Nb * ((1 + wMax) * (tauSlackMax ^ 2 + 1)) := by gcongr
          _ = effectiveRopeStiffness ks Nb * (1 + wMax) * (tauSlackMax ^ 2 + 1) := by ring
      calc (bRun r - aRun r) * slackErrRun r
          ≤ (bRun r - aRun r) * reductionC2 ks Nb wMax tauSlackMax :=
            mul_le_mul_of_nonneg_left herr_c2 hba0
        _ = reductionC2 ks Nb wMax tauSlackMax * (bRun r - aRun r) := mul_comm _ _
    have hSumLe : (∑ r : Fin K, (bRun r - aRun r) * slackErrRun r) ≤
        reductionC2 ks Nb wMax tauSlackMax * (eta * (t1 - t0)) := by
      calc (∑ r : Fin K, (bRun r - aRun r) * slackErrRun r)
          ≤ ∑ r : Fin K, reductionC2 ks Nb wMax tauSlackMax * (bRun r - aRun r) :=
            Finset.sum_le_sum fun r _ ↦ hRunTerm r
        _ = reductionC2 ks Nb wMax tauSlackMax * ∑ r : Fin K, (bRun r - aRun r) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ reductionC2 ks Nb wMax tauSlackMax * (eta * (t1 - t0)) :=
            mul_le_mul_of_nonneg_left hDuty hC2Pos.le
    dsimp [avgSlackErr]
    calc (1 / (t1 - t0)) * ∑ r : Fin K, (bRun r - aRun r) * slackErrRun r
        ≤ (1 / (t1 - t0)) * (reductionC2 ks Nb wMax tauSlackMax * (eta * (t1 - t0))) :=
          mul_le_mul_of_nonneg_left hSumLe (one_div_pos.mpr hWinPos).le
      _ = reductionC2 ks Nb wMax tauSlackMax * eta := by field_simp [hWinPos.ne']
  refine ⟨hPart1, fun t ht hTaut ↦ ?_, hPart2, fun t ht ↦ ?_⟩
  · rw [hTautEq t ht hTaut, add_sub_cancel_left]
    exact hPart1 t ht
  · have hC2Pos : 0 ≤ reductionC2 ks Nb wMax tauSlackMax := (reductionC2_pos hks hw htau Nb).le
    have hEtaStep : reductionC2 ks Nb wMax tauSlackMax * eta ≤
        reductionC2 ks Nb wMax tauSlackMax * etaMax :=
      mul_le_mul_of_nonneg_left hetaMax hC2Pos
    linarith [hPart1 t ht, hPart2]

end TautCableReduction

/-! ### 7. Post-Fault Load, Formal Problem Definition, and Benchmark Witnesses -/

section ProblemDefinition

/-- Post-fault equal-share redistributed payload weight per surviving cable
`T^post(N, F) = m_L g / (N - F)`. -/
noncomputable def postFaultLoad (mL g : ℝ) (N F : ℕ) : ℝ := mL * g / ((N - F : ℕ) : ℝ)
lemma postFaultLoad_def (mL g : ℝ) (N F : ℕ) :
    postFaultLoad mL g N F = mL * g / ((N - F : ℕ) : ℝ) := rfl
@[simp, grind =] lemma postFaultLoad_apply (mL g : ℝ) (N F : ℕ) :
    postFaultLoad mL g N F = mL * g / ((N - F : ℕ) : ℝ) := rfl
/-- Nonnegativity of `postFaultLoad` for `m_L ≥ 0` and `g ≥ 0`. -/
theorem postFaultLoad_nonneg {mL g : ℝ} (hm : 0 ≤ mL) (hg : 0 ≤ g) (N F : ℕ) :
    0 ≤ postFaultLoad mL g N F := by rw [postFaultLoad_apply]; positivity
/-- Strict positivity of `postFaultLoad` when `m_L > 0`, `g > 0`, and `F < N`. -/
theorem postFaultLoad_pos {mL g : ℝ} (hm : 0 < mL) (hg : 0 < g) {N F : ℕ} (hF : F < N) :
    0 < postFaultLoad mL g N F := by
  rw [postFaultLoad_apply]; have hsub : 0 < N - F := Nat.sub_pos_of_lt hF; positivity

/-- Post-fault actuator margin condition `m_L g / (N - F) ≤ κ_act f_max`. -/
def HasActuatorMargin (mL g kappaAct fMax : ℝ) (N F : ℕ) : Prop :=
  postFaultLoad mL g N F ≤ kappaAct * fMax
theorem hasActuatorMargin_def (mL g kappaAct fMax : ℝ) (N F : ℕ) :
    HasActuatorMargin mL g kappaAct fMax N F = (postFaultLoad mL g N F ≤ kappaAct * fMax) := rfl
@[simp, grind =] theorem hasActuatorMargin_iff {mL g kappaAct fMax : ℝ} {N F : ℕ} :
    HasActuatorMargin mL g kappaAct fMax N F ↔ postFaultLoad mL g N F ≤ kappaAct * fMax := Iff.rfl

/-- Monotonicity of `HasActuatorMargin` in the fault count `F_1 ≤ F_2 < N`. -/
theorem HasActuatorMargin.mono_faults {mL g kappaAct fMax : ℝ} (hm : 0 ≤ mL) (hg : 0 ≤ g)
    {N F₁ F₂ : ℕ} (h12 : F₁ ≤ F₂) (h2N : F₂ < N) (h : HasActuatorMargin mL g kappaAct fMax N F₂) :
    HasActuatorMargin mL g kappaAct fMax N F₁ := by
  rw [hasActuatorMargin_iff, postFaultLoad_apply] at h ⊢
  have hsub2 : 0 < N - F₂ := Nat.sub_pos_of_lt h2N
  have hle : ((N - F₂ : ℕ) : ℝ) ≤ ((N - F₁ : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le_sub_left h12 N)
  exact (div_le_div_of_nonneg_left (mul_nonneg hm hg) (by positivity) hle).trans h

/-- Closed-loop hybrid trajectory of `P` under reference `(pRef, vRef)`, decentralized controllers
`pi`, fault schedule `σ`, and wind disturbances `(wDrone, wPayload)`. -/
def IsClosedLoopTrajectory (P : TransportPlant) (pRef vRef : ℝ → EuclideanSpace ℝ (Fin 3))
    (pi : Fin P.N → (ℝ → LocalObservation) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3))
    {F : ℕ} (σ : FaultSchedule P.N F P.L P.g)
    (wDrone : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3)) (wPayload : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : ℝ → PlantState P.N) (Tvec : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContinuousOn (fun t ↦ (x t).payload.pos) (Set.Ici 0) ∧
  ContinuousOn (fun t ↦ (x t).payload.vel) (Set.Ici 0) ∧
  (∀ i, ContinuousOn (fun t ↦ ((x t).drone i).pos) (Set.Ici 0) ∧
    ContinuousOn (fun t ↦ ((x t).drone i).vel) (Set.Ici 0) ∧
    ContinuousOn (fun t ↦ (((x t).drone i).att : Matrix (Fin 3) (Fin 3) ℝ)) (Set.Ici 0) ∧
    ContinuousOn (fun t ↦ ((x t).drone i).omega) (Set.Ici 0)) ∧
  (∀ t, 0 ≤ t → (∀ k : Fin F, t ≠ σ.tStar k) →
    HasDerivAt (fun s ↦ (x s).payload.pos) (x t).payload.vel t ∧
    (∃ vLDot, HasDerivAt (fun s ↦ (x s).payload.vel) vLDot t ∧ IsPayloadTranslationalEOM P.mPayload
      P.g vLDot (survivorSetAt P.N F σ.tStar σ.iStar t) (fun i ↦ Tvec i t) (wPayload t)) ∧
    (∀ i, HasDerivAt (fun s ↦ ((x s).drone i).pos) ((x t).drone i).vel t ∧
      ∃ vDot omegaDot : EuclideanSpace ℝ (Fin 3), ∃ RDot : Matrix (Fin 3) (Fin 3) ℝ,
        HasDerivAt (fun s ↦ ((x s).drone i).vel) vDot t ∧
        HasDerivAt (fun s ↦ ((x s).drone i).omega) omegaDot t ∧
        (∀ a b : Fin 3, HasDerivAt
          (fun s ↦ (((x s).drone i).att : Matrix (Fin 3) (Fin 3) ℝ) a b) (RDot a b) t) ∧
        let u := pi i (fun s ↦
          ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩) t
        IsDroneTranslationalEOM (P.mDrone i) P.g vDot u.1 ((x t).drone i).att (Tvec i t)
          (wDrone i t) ∧
        IsDroneRotationalEOM (P.inertiaDiag i) ((x t).drone i).omega omegaDot u.2
          ((x t).drone i).att RDot)) ∧
  (∀ i t, 0 ≤ t →
    (i ∈ survivorSetAt P.N F σ.tStar σ.iStar t → IsCableComplementarity (cableTension (Tvec i t))
      (cableLength ((x t).drone i).pos (x t).payload.pos) P.L) ∧
    (i ∉ survivorSetAt P.N F σ.tStar σ.iStar t → Tvec i t = 0))

/-- **Definition 1 (Fault-tolerant decentralized aerial transport)**: controller family
`{π_i}_{i=1}^N ∈ Π_loc^N` achieving P1 nominal practical tracking, P2 passive fault absorption with
`KL` transient, exponential decay, and per-fault-cycle Lyapunov contraction `ρ ∈ (0, 1)`, and P3
actuator feasibility with nonzero margin. -/
def IsFaultTolerantTransport (P : TransportPlant) (pRef vRef : ℝ → EuclideanSpace ℝ (Fin 3))
    (pi : Fin P.N → (ℝ → LocalObservation) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ i, IsCausalLocalController P.fMin P.fMax P.tauMax (pi i)) ∧
  ∃ (eBarInf : ℝ) (eBar0 : ℝ → ℝ) (beta : ℝ → ℝ → ℝ) (GammaF lam : ℝ)
    (V : PlantState P.N → ℝ) (rho c margin : ℝ),
    0 ≤ eBarInf ∧ ODE.IsClassK eBar0 ∧ ODE.IsClassKL beta ∧ 0 < GammaF ∧ 0 < lam ∧
    (∀ z, 0 ≤ V z) ∧ (0 < rho ∧ rho < 1) ∧ 0 < c ∧ 0 < margin ∧
    ∀ (F : ℕ) (σ : FaultSchedule P.N F P.L P.g)
      (wDrone : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3)) (wPayload : ℝ → EuclideanSpace ℝ (Fin 3))
      (x : ℝ → PlantState P.N) (Tvec : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAdmissibleDisturbance P.wMax wDrone wPayload →
      IsClosedLoopTrajectory P pRef vRef pi σ wDrone wPayload x Tvec →
      let eL : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (x t).payload.pos - pRef t
      ((F = 0 → (∃ M : ℝ, ∃ T₀ ≥ (0 : ℝ), ∀ t ≥ T₀, ‖eL t‖ ≤ M) ∧
          Filter.limsup (fun t ↦ ‖eL t‖) Filter.atTop ≤ eBarInf + eBar0 P.wMax) ∧
        (∀ (k : Fin F) (t : ℝ), σ.tStar k ≤ t → ‖eL t‖ ≤ beta ‖eL (σ.tStar k)‖ (t - σ.tStar k) +
          GammaF * Real.exp (-lam * (t - σ.tStar k)) + eBarInf + eBar0 P.wMax) ∧
        (∀ k : Fin (F - 1),
          V (x (σ.tStar ⟨k.1 + 1, by omega⟩)) ≤ rho * V (x (σ.tStar ⟨k.1, by omega⟩)) + c) ∧
        (∀ (i : Fin P.N) (t : ℝ), 0 ≤ t →
          let u := pi i (fun s ↦
            ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩) t
          u.1 ∈ Set.Icc (P.fMin + margin) (P.fMax - margin) ∧
          ∀ j : Fin 3, u.2 j ∈ Set.Icc (-(P.tauMax - margin)) (P.tauMax - margin)))

/-! ### Canonical Benchmark Witnesses -/
/-- Canonical 5-UAV, 10 kg payload transport plant from Table I and Figure 1. -/
noncomputable def canonicalTransportPlant : TransportPlant :=
  { N := 5, hN := by norm_num, mDrone := fun _ ↦ 1.5, hmDrone := fun _ ↦ by norm_num,
    inertiaDiag := fun _ ↦ WithLp.toLp 2 ![0.03, 0.03, 0.05],
    hInertia := fun _ j ↦ by fin_cases j <;> norm_num, mPayload := 10, hmPayload := by norm_num,
    g := 9.81, hg := by norm_num, L := 1.25, hL := by norm_num, fMin := 0, fMax := 150,
    tauMax := 10, wMax := 1, kappaAct := 0.82, hfBounds := by norm_num, hTauMax := by norm_num,
    hWMax := by norm_num, hKappaAct := by norm_num }

@[simp] theorem canonicalTransportPlant_N : canonicalTransportPlant.N = 5 := rfl
@[simp] theorem canonicalTransportPlant_mDrone (i : Fin canonicalTransportPlant.N) :
    canonicalTransportPlant.mDrone i = 1.5 := rfl
@[simp] theorem canonicalTransportPlant_mPayload : canonicalTransportPlant.mPayload = 10 := rfl
@[simp] theorem canonicalTransportPlant_g : canonicalTransportPlant.g = 9.81 := rfl
@[simp] theorem canonicalTransportPlant_L : canonicalTransportPlant.L = 1.25 := rfl
@[simp] theorem canonicalTransportPlant_fMax : canonicalTransportPlant.fMax = 150 := rfl
@[simp] theorem canonicalTransportPlant_wMax : canonicalTransportPlant.wMax = 1 := rfl
@[simp] theorem canonicalTransportPlant_kappaAct : canonicalTransportPlant.kappaAct = 0.82 := rfl
/-- Canonical dual-severance fault schedule V4 (`t_1⋆ = 12 s`, `t_2⋆ = 17 s`, vehicles 0 and 2). -/
noncomputable def canonicalDualFaultSchedule : FaultSchedule 5 2 1.25 9.81 :=
  { tStar := ![12, 17], iStar := ![0, 2], hF := by norm_num,
    ht0 := fun k ↦ by fin_cases k <;> norm_num,
    htMono := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all; norm_num,
    hDwell := fun k ↦ by
      fin_cases k; change pendulumPeriod 1.25 9.81 ≤ (17 : ℝ) - 12; rw [pendulumPeriod_def]
      have hsq : Real.sqrt (1.25 / 9.81) < 0.36 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith [Real.pi_le_four, Real.pi_pos, Real.sqrt_nonneg (1.25 / 9.81)],
    hInSurv := fun k ↦ by fin_cases k <;> simp }
/-- Canonical actuator margin verification: `10 * 9.81 / (5 - 2) = 32.7 N ≤ 0.82 * 150 = 123 N`. -/
theorem canonical_hasActuatorMargin : HasActuatorMargin 10 9.81 0.82 150 5 2 := by
  rw [hasActuatorMargin_iff, postFaultLoad_apply]; norm_num
/-- Static hover equilibrium trajectory witnessing non-vacuity of `IsClosedLoopTrajectory`. -/
theorem isClosedLoopTrajectory_hover_witness :
    let P := canonicalTransportPlant
    let xHover : PlantState P.N :=
      { drone := fun _ ↦ { pos := P.L • unitE3, vel := 0, att := 1, omega := 0 }
        payload := { pos := 0, vel := 0 } }
    let THover : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun _ _ ↦ (P.mPayload * P.g / (P.N : ℝ)) • unitE3
    let piHover : Fin P.N → (ℝ → LocalObservation) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3) :=
      fun i _ _ ↦ ((P.mDrone i + P.mPayload / (P.N : ℝ)) * P.g, 0)
    let σ0 : FaultSchedule P.N 0 P.L P.g :=
      { tStar := Fin.elim0, iStar := Fin.elim0, hF := by norm_num, ht0 := fun k ↦ Fin.elim0 k,
        htMono := fun a ↦ Fin.elim0 a, hDwell := fun k ↦ Fin.elim0 k,
        hInSurv := fun k ↦ Fin.elim0 k }
    IsClosedLoopTrajectory P (fun _ ↦ 0) (fun _ ↦ 0) piHover σ0
      (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ xHover) THover := by
  intro P xHover THover piHover σ0
  refine ⟨continuousOn_const, continuousOn_const,
    fun _ ↦ ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const⟩,
    fun t _ _ ↦ ⟨hasDerivAt_const t _, ⟨0, hasDerivAt_const t _, ?_⟩, fun i ↦ ?_⟩,
    fun i t _ ↦ ⟨fun _ ↦ ?_, fun hnot ↦ absurd (by simp) hnot⟩⟩
  · rw [isPayloadTranslationalEOM_iff,
      show survivorSetAt P.N 0 σ0.tStar σ0.iStar t = Finset.univ by ext j; simp,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ext k; simp [P, canonicalTransportPlant]; ring
  · refine ⟨hasDerivAt_const t _, 0, 0, 0, hasDerivAt_const t _, hasDerivAt_const t _,
      fun _ _ ↦ hasDerivAt_const t _, ?_, ?_⟩
    · rw [isDroneTranslationalEOM_iff]
      ext k; simp [P, canonicalTransportPlant, xHover, THover, piHover, rotMatMulVec]; ring
    · rw [isDroneRotationalEOM_iff]
      refine ⟨by ext k; dsimp only [xHover, piHover]; simp [crossProduct], ?_⟩
      ext a b; dsimp only [xHover]
      fin_cases a <;> fin_cases b <;> simp [TauCeti.crossProductMatrix_apply]
  · rw [isCableComplementarity_iff, cableTension_apply, cableLength_apply, sub_zero]
    simp [P, xHover, THover, canonicalTransportPlant, norm_smul, norm_unitE3]; norm_num
end ProblemDefinition
end Papers.arxiv_2605_05339
