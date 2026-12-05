module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Berret, Frédéric Jean,
   "Stochastic Optimal Feedforward-Feedback Control for Partially Observable Sensorimotor
   Systems", arXiv:2603.04994 (v1), https://arxiv.org/abs/2603.04994. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04994.ProblemFormulation
public import Papers.arxiv_2603_04994.StatisticalLinearizationMain

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# 1-DOF Two-Muscle Human Forearm Stabilization Task

This module formalizes the 1-degree-of-freedom human forearm stabilization model with two
antagonist variable-impedance muscles and delayed proprioceptive and visual feedback in Lean with
standard axioms:

1. **Physical Parameters and Noise/Delay Scaling (`ForearmParams`)**:
   The 14 physical, motor-noise, sensory-delay, internal neural-noise, and sensory-noise
   parameters, the reference (`1x`) parameter set `forearmDefaultParams`, and the multiplicative
   scaling family `forearmScaledParams` covering the `0.2x, 0.5x, 1x, 2x, 5x` regimes.
2. **Antagonist Muscle Torques and Impedance Decomposition**:
   Flexor torque $\tau_1 = u_1(k_n - k_s \theta - k_d \dot{\theta})$, extensor torque
   $\tau_2 = -u_2(k_n + k_s \theta + k_d \dot{\theta})$, and the exact decomposition into
   reciprocal net torque $k_n(u_1 - u_2)$ and co-contraction viscoelasticity
   $-(k_s \theta + k_d \dot{\theta})(u_1 + u_2)$.
3. **4D Delayed Sensorimotor SDE and Regular Bolza Cost (`n = 4, m = 2, p = 2, k = 3`)**:
   Augmented state $x = (\theta, \dot{\theta}, z^p, z^v)$, control $u = (u_1, u_2)$, invertible
   observation diffusion $H = \mathrm{diag}(\eta_p, \eta_v)$, genuine nonlinearity in both state
   (gravitational torque $k_g \sin\theta$) and bilinear state-control couplings, and regular
   homogeneous quadratic cost `forearmCost` on $[0, 5]$.
4. **Upright Equilibrium and Co-Contraction Stabilization Threshold**:
   Stationarity of the upright equilibrium $m^{\mathrm{ol}}(t) = 0$ under any constant symmetric
   co-contraction $u^{\mathrm{ol}}_c(t) = (c/2, c/2)$, exact Fréchet Jacobians $(A, B, C)$ at the
   equilibrium, and the Routh–Hurwitz mechanical impedance threshold $c > (k_g - k_{s_0}) / k_s$
   ($0.4877$ for the reference parameters).
5. **Joint Intended-Domain Instantiation of Theorem 2**:
   Existence of admissible Riccati and Lyapunov solutions along $m^{\mathrm{ol}} = 0$ for any
   physical parameter set (and specifically `forearmDefaultParams` with $P_0 = 10^{-6} I_4$ and
   $T = 5$), directly instantiating `statLin_feedback_minimization_along_openLoop`.

## Main declarations

* `Papers.«arxiv-2603.04994».ForearmParams`,
  `Papers.«arxiv-2603.04994».ForearmParams.IsPhysical`,
  `Papers.«arxiv-2603.04994».forearmDefaultParams`,
  `Papers.«arxiv-2603.04994».forearmScaledParams`.
* `Papers.«arxiv-2603.04994».forearmFlexorTorque`,
  `Papers.«arxiv-2603.04994».forearmExtensorTorque`,
  `Papers.«arxiv-2603.04994».forearm_netTorque_decomposition`.
* `Papers.«arxiv-2603.04994».forearmSDE`,
  `Papers.«arxiv-2603.04994».isInvertibleObsDiff_forearmSDE`,
  `Papers.«arxiv-2603.04994».forearmSDE_drift_nonlinear_in_state`,
  `Papers.«arxiv-2603.04994».forearmCost`,
  `Papers.«arxiv-2603.04994».isRegularOn_forearmCost`.
* `Papers.«arxiv-2603.04994».forearmSymmetricControl`,
  `Papers.«arxiv-2603.04994».isNominalMeanTrajOn_forearmSDE_zero`,
  `Papers.«arxiv-2603.04994».forearmUprightStateMat`,
  `Papers.«arxiv-2603.04994».linStateMat_forearmSDE_upright`,
  `Papers.«arxiv-2603.04994».forearmMechMat`,
  `Papers.«arxiv-2603.04994».forearmMechMat_hurwitz_iff`,
  `Papers.«arxiv-2603.04994».forearmDefault_coContraction_threshold`.
* `Papers.«arxiv-2603.04994».exists_admissibleStatLinOpenLoop_forearmSDE`,
  `Papers.«arxiv-2603.04994».exists_forearm_statLin_solution`.

## Source correspondence

* `arXiv:2603.04994v1`, Results subsection *Stabilization task with two muscles* (lines 329–355)
  and Methods paragraph *Simulation details for the 1-dof stabilization task* (lines 544–655).
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise NNReal Topology

namespace Papers.arxiv_2603_04994

/-! ### 1. Physical Parameters and Scaling Regimes -/

section ForearmParameters

/-- Physical, motor-noise, sensory-delay, neural-noise, and sensory-noise parameters of the
1-DOF two-muscle human forearm stabilization model (`arXiv:2603.04994v1`, lines 569–648). -/
@[ext]
structure ForearmParams where
  /-- Muscle net-torque gain $k_n$ ($\mathrm{N\cdot m}$). -/
  k_n : ℝ
  /-- Muscle co-contraction stiffness gain $k_s$ ($\mathrm{N\cdot m/rad}$). -/
  k_s : ℝ
  /-- Muscle co-contraction damping gain $k_d$ ($\mathrm{N\cdot m\cdot s/rad}$). -/
  k_d : ℝ
  /-- Gravitational torque gain $k_g$ ($\mathrm{N\cdot m}$). -/
  k_g : ℝ
  /-- Passive baseline joint stiffness $k_{s_0}$ ($\mathrm{N\cdot m/rad}$). -/
  k_s0 : ℝ
  /-- Passive baseline joint damping $k_{d_0}$ ($\mathrm{N\cdot m\cdot s/rad}$). -/
  k_d0 : ℝ
  /-- Moment of inertia $I$ of the forearm with load ($\mathrm{kg\cdot m^2}$). -/
  I_arm : ℝ
  /-- Motor noise magnitude $\sigma$ ($\mathrm{rad/s^{5/2}}$). -/
  σ_motor : ℝ
  /-- Proprioceptive feedback delay time constant $\rho_p$ ($\mathrm{s}$). -/
  ρ_p : ℝ
  /-- Visual feedback delay time constant $\rho_v$ ($\mathrm{s}$). -/
  ρ_v : ℝ
  /-- Proprioceptive internal neural noise $\gamma_p$ ($\mathrm{rad/\sqrt{s}}$). -/
  γ_p : ℝ
  /-- Visual internal neural noise $\gamma_v$ ($\mathrm{rad/\sqrt{s}}$). -/
  γ_v : ℝ
  /-- Proprioceptive observation noise $\eta_p$ ($\mathrm{rad\sqrt{s}}$). -/
  η_p : ℝ
  /-- Visual observation noise $\eta_v$ ($\mathrm{rad\sqrt{s}}$). -/
  η_v : ℝ

/-- Strict positivity of all 14 physical, delay, and noise parameters. -/
def ForearmParams.IsPhysical (p : ForearmParams) : Prop :=
  0 < p.k_n ∧ 0 < p.k_s ∧ 0 < p.k_d ∧ 0 < p.k_g ∧ 0 < p.k_s0 ∧ 0 < p.k_d0 ∧
    0 < p.I_arm ∧ 0 < p.σ_motor ∧ 0 < p.ρ_p ∧ 0 < p.ρ_v ∧ 0 < p.γ_p ∧ 0 < p.γ_v ∧
    0 < p.η_p ∧ 0 < p.η_v

theorem ForearmParams.isPhysical_def (p : ForearmParams) :
    p.IsPhysical =
      (0 < p.k_n ∧ 0 < p.k_s ∧ 0 < p.k_d ∧ 0 < p.k_g ∧ 0 < p.k_s0 ∧ 0 < p.k_d0 ∧
        0 < p.I_arm ∧ 0 < p.σ_motor ∧ 0 < p.ρ_p ∧ 0 < p.ρ_v ∧ 0 < p.γ_p ∧ 0 < p.γ_v ∧
        0 < p.η_p ∧ 0 < p.η_v) := by
  dsimp [ForearmParams.IsPhysical]

@[simp, grind =]
theorem ForearmParams.isPhysical_iff (p : ForearmParams) :
    p.IsPhysical ↔
      0 < p.k_n ∧ 0 < p.k_s ∧ 0 < p.k_d ∧ 0 < p.k_g ∧ 0 < p.k_s0 ∧ 0 < p.k_d0 ∧
        0 < p.I_arm ∧ 0 < p.σ_motor ∧ 0 < p.ρ_p ∧ 0 < p.ρ_v ∧ 0 < p.γ_p ∧ 0 < p.γ_v ∧
        0 < p.η_p ∧ 0 < p.η_v := by
  dsimp [ForearmParams.IsPhysical]
  exact Iff.rfl

private lemma ForearmParams.IsPhysical.I_arm_pos {p : ForearmParams} (hp : p.IsPhysical) :
    0 < p.I_arm := hp.2.2.2.2.2.2.1

private lemma ForearmParams.IsPhysical.I_arm_ne_zero {p : ForearmParams} (hp : p.IsPhysical) :
    p.I_arm ≠ 0 := hp.I_arm_pos.ne'

private lemma ForearmParams.IsPhysical.η_p_ne_zero {p : ForearmParams} (hp : p.IsPhysical) :
    p.η_p ≠ 0 := hp.2.2.2.2.2.2.2.2.2.2.2.2.1.ne'

private lemma ForearmParams.IsPhysical.η_v_ne_zero {p : ForearmParams} (hp : p.IsPhysical) :
    p.η_v ≠ 0 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.ne'

/-- Reference (`1x`) parameter values of the 1-DOF forearm stabilization task
(`arXiv:2603.04994v1`, lines 333, 569–594, 633), with $\eta_p = 5^\circ\sqrt{\mathrm{s}}$ and
$\eta_v = 1^\circ\sqrt{\mathrm{s}}$ converted to radians via $\pi / 180$. -/
def forearmDefaultParams : ForearmParams where
  k_n := 40
  k_s := 20
  k_d := 2
  k_g := 10.754
  k_s0 := 1
  k_d0 := 1 / 10
  I_arm := 337 / 1000
  σ_motor := 1 / 10
  ρ_p := 5 / 100
  ρ_v := 1 / 10
  γ_p := 1 / 100
  γ_v := 1 / 100
  η_p := 5 * (Real.pi / 180)
  η_v := 1 * (Real.pi / 180)

theorem forearmDefaultParams_def :
    forearmDefaultParams =
      { k_n := 40, k_s := 20, k_d := 2, k_g := 10.754, k_s0 := 1, k_d0 := 1 / 10,
        I_arm := 337 / 1000, σ_motor := 1 / 10, ρ_p := 5 / 100, ρ_v := 1 / 10,
        γ_p := 1 / 100, γ_v := 1 / 100, η_p := 5 * (Real.pi / 180),
        η_v := 1 * (Real.pi / 180) } := by
  dsimp [forearmDefaultParams]

@[simp, grind =] theorem forearmDefaultParams_k_n : forearmDefaultParams.k_n = 40 := by
  dsimp [forearmDefaultParams]
@[simp, grind =] theorem forearmDefaultParams_k_s : forearmDefaultParams.k_s = 20 := by
  dsimp [forearmDefaultParams]
@[simp, grind =] theorem forearmDefaultParams_k_d : forearmDefaultParams.k_d = 2 := by
  dsimp [forearmDefaultParams]
@[simp, grind =] theorem forearmDefaultParams_k_g : forearmDefaultParams.k_g = 10.754 := by
  dsimp [forearmDefaultParams]
@[simp, grind =] theorem forearmDefaultParams_k_s0 : forearmDefaultParams.k_s0 = 1 := by
  dsimp [forearmDefaultParams]
@[simp, grind =] theorem forearmDefaultParams_k_d0 : forearmDefaultParams.k_d0 = 1 / 10 := by
  dsimp [forearmDefaultParams]
@[simp, grind =] theorem forearmDefaultParams_I_arm :
    forearmDefaultParams.I_arm = 337 / 1000 := by
  dsimp [forearmDefaultParams]
@[simp, grind =] theorem forearmDefaultParams_σ_motor :
    forearmDefaultParams.σ_motor = 1 / 10 := by
  dsimp [forearmDefaultParams]
@[simp, grind =] theorem forearmDefaultParams_ρ_p : forearmDefaultParams.ρ_p = 5 / 100 := by
  dsimp [forearmDefaultParams]
@[simp, grind =] theorem forearmDefaultParams_ρ_v : forearmDefaultParams.ρ_v = 1 / 10 := by
  dsimp [forearmDefaultParams]
@[simp, grind =] theorem forearmDefaultParams_γ_p : forearmDefaultParams.γ_p = 1 / 100 := by
  dsimp [forearmDefaultParams]
@[simp, grind =] theorem forearmDefaultParams_γ_v : forearmDefaultParams.γ_v = 1 / 100 := by
  dsimp [forearmDefaultParams]
@[simp, grind =] theorem forearmDefaultParams_η_p :
    forearmDefaultParams.η_p = 5 * (Real.pi / 180) := by
  dsimp [forearmDefaultParams]
@[simp, grind =] theorem forearmDefaultParams_η_v :
    forearmDefaultParams.η_v = 1 * (Real.pi / 180) := by
  dsimp [forearmDefaultParams]

/-- Multiplicative scaling of the sensory delay constants $(\rho_p, \rho_v)$ by `scale_ρ` and the
sensory observation noise levels $(\eta_p, \eta_v)$ by `scale_η` (`arXiv:2603.04994v1`, line 333:
`0.2x, 0.5x, 1x, 2x, 5x`). -/
def forearmScaledParams (base : ForearmParams) (scale_ρ scale_η : ℝ) : ForearmParams where
  k_n := base.k_n
  k_s := base.k_s
  k_d := base.k_d
  k_g := base.k_g
  k_s0 := base.k_s0
  k_d0 := base.k_d0
  I_arm := base.I_arm
  σ_motor := base.σ_motor
  ρ_p := scale_ρ * base.ρ_p
  ρ_v := scale_ρ * base.ρ_v
  γ_p := base.γ_p
  γ_v := base.γ_v
  η_p := scale_η * base.η_p
  η_v := scale_η * base.η_v

theorem forearmScaledParams_def (base : ForearmParams) (scale_ρ scale_η : ℝ) :
    forearmScaledParams base scale_ρ scale_η =
      { k_n := base.k_n, k_s := base.k_s, k_d := base.k_d, k_g := base.k_g,
        k_s0 := base.k_s0, k_d0 := base.k_d0, I_arm := base.I_arm, σ_motor := base.σ_motor,
        ρ_p := scale_ρ * base.ρ_p, ρ_v := scale_ρ * base.ρ_v, γ_p := base.γ_p,
        γ_v := base.γ_v, η_p := scale_η * base.η_p, η_v := scale_η * base.η_v } := by
  dsimp [forearmScaledParams]

@[simp, grind =] theorem forearmScaledParams_k_n (base : ForearmParams) (sρ sη : ℝ) :
    (forearmScaledParams base sρ sη).k_n = base.k_n := by dsimp [forearmScaledParams]
@[simp, grind =] theorem forearmScaledParams_k_s (base : ForearmParams) (sρ sη : ℝ) :
    (forearmScaledParams base sρ sη).k_s = base.k_s := by dsimp [forearmScaledParams]
@[simp, grind =] theorem forearmScaledParams_k_d (base : ForearmParams) (sρ sη : ℝ) :
    (forearmScaledParams base sρ sη).k_d = base.k_d := by dsimp [forearmScaledParams]
@[simp, grind =] theorem forearmScaledParams_k_g (base : ForearmParams) (sρ sη : ℝ) :
    (forearmScaledParams base sρ sη).k_g = base.k_g := by dsimp [forearmScaledParams]
@[simp, grind =] theorem forearmScaledParams_k_s0 (base : ForearmParams) (sρ sη : ℝ) :
    (forearmScaledParams base sρ sη).k_s0 = base.k_s0 := by dsimp [forearmScaledParams]
@[simp, grind =] theorem forearmScaledParams_k_d0 (base : ForearmParams) (sρ sη : ℝ) :
    (forearmScaledParams base sρ sη).k_d0 = base.k_d0 := by dsimp [forearmScaledParams]
@[simp, grind =] theorem forearmScaledParams_I_arm (base : ForearmParams) (sρ sη : ℝ) :
    (forearmScaledParams base sρ sη).I_arm = base.I_arm := by dsimp [forearmScaledParams]
@[simp, grind =] theorem forearmScaledParams_σ_motor (base : ForearmParams) (sρ sη : ℝ) :
    (forearmScaledParams base sρ sη).σ_motor = base.σ_motor := by dsimp [forearmScaledParams]
@[simp, grind =] theorem forearmScaledParams_ρ_p (base : ForearmParams) (sρ sη : ℝ) :
    (forearmScaledParams base sρ sη).ρ_p = sρ * base.ρ_p := by dsimp [forearmScaledParams]
@[simp, grind =] theorem forearmScaledParams_ρ_v (base : ForearmParams) (sρ sη : ℝ) :
    (forearmScaledParams base sρ sη).ρ_v = sρ * base.ρ_v := by dsimp [forearmScaledParams]
@[simp, grind =] theorem forearmScaledParams_γ_p (base : ForearmParams) (sρ sη : ℝ) :
    (forearmScaledParams base sρ sη).γ_p = base.γ_p := by dsimp [forearmScaledParams]
@[simp, grind =] theorem forearmScaledParams_γ_v (base : ForearmParams) (sρ sη : ℝ) :
    (forearmScaledParams base sρ sη).γ_v = base.γ_v := by dsimp [forearmScaledParams]
@[simp, grind =] theorem forearmScaledParams_η_p (base : ForearmParams) (sρ sη : ℝ) :
    (forearmScaledParams base sρ sη).η_p = sη * base.η_p := by dsimp [forearmScaledParams]
@[simp, grind =] theorem forearmScaledParams_η_v (base : ForearmParams) (sρ sη : ℝ) :
    (forearmScaledParams base sρ sη).η_v = sη * base.η_v := by dsimp [forearmScaledParams]

/-- The reference (`1x`) parameter set `forearmDefaultParams` satisfies `IsPhysical`. -/
theorem isPhysical_forearmDefaultParams : forearmDefaultParams.IsPhysical := by
  have hpi := Real.pi_pos
  simp only [ForearmParams.isPhysical_iff, forearmDefaultParams_k_n, forearmDefaultParams_k_s,
    forearmDefaultParams_k_d, forearmDefaultParams_k_g, forearmDefaultParams_k_s0,
    forearmDefaultParams_k_d0, forearmDefaultParams_I_arm, forearmDefaultParams_σ_motor,
    forearmDefaultParams_ρ_p, forearmDefaultParams_ρ_v, forearmDefaultParams_γ_p,
    forearmDefaultParams_γ_v, forearmDefaultParams_η_p, forearmDefaultParams_η_v]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by positivity, by positivity⟩

/-- Positive delay and sensory-noise scaling factors preserve `ForearmParams.IsPhysical`. -/
theorem isPhysical_forearmScaledParams {base : ForearmParams} {scale_ρ scale_η : ℝ}
    (hbase : base.IsPhysical) (hρ : 0 < scale_ρ) (hη : 0 < scale_η) :
    (forearmScaledParams base scale_ρ scale_η).IsPhysical := by
  rcases hbase with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  simp only [ForearmParams.isPhysical_iff, forearmScaledParams_k_n, forearmScaledParams_k_s,
    forearmScaledParams_k_d, forearmScaledParams_k_g, forearmScaledParams_k_s0,
    forearmScaledParams_k_d0, forearmScaledParams_I_arm, forearmScaledParams_σ_motor,
    forearmScaledParams_ρ_p, forearmScaledParams_ρ_v, forearmScaledParams_γ_p,
    forearmScaledParams_γ_v, forearmScaledParams_η_p, forearmScaledParams_η_v]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, mul_pos hρ h9, mul_pos hρ h10, h11, h12,
    mul_pos hη h13, mul_pos hη h14⟩

/-- Every scaling factor in the paper's `{0.2x, 0.5x, 1x, 2x, 5x}` grid yields a physical
parameter set when applied to `forearmDefaultParams`. -/
theorem isPhysical_forearmScaledParams_default_regime {scale_ρ scale_η : ℝ}
    (hρ : scale_ρ ∈ ({1 / 5, 1 / 2, 1, 2, 5} : Set ℝ))
    (hη : scale_η ∈ ({1 / 5, 1 / 2, 1, 2, 5} : Set ℝ)) :
    (forearmScaledParams forearmDefaultParams scale_ρ scale_η).IsPhysical := by
  have hρ_pos : 0 < scale_ρ := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hρ
    rcases hρ with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hη_pos : 0 < scale_η := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hη
    rcases hη with rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact isPhysical_forearmScaledParams isPhysical_forearmDefaultParams hρ_pos hη_pos

end ForearmParameters

/-! ### 2. Antagonist Muscle Torques and Impedance Decomposition -/

section MuscleTorques

/-- Flexor muscle torque $\tau_1 = u_1(k_n - k_s \theta - k_d \dot{\theta})$
(Methods, line 550). -/
def forearmFlexorTorque (p : ForearmParams) (θ dθ u₁ : ℝ) : ℝ :=
  u₁ * (p.k_n - p.k_s * θ - p.k_d * dθ)

theorem forearmFlexorTorque_def (p : ForearmParams) (θ dθ u₁ : ℝ) :
    forearmFlexorTorque p θ dθ u₁ = u₁ * (p.k_n - p.k_s * θ - p.k_d * dθ) := by
  dsimp [forearmFlexorTorque]

@[simp, grind =]
theorem forearmFlexorTorque_apply (p : ForearmParams) (θ dθ u₁ : ℝ) :
    forearmFlexorTorque p θ dθ u₁ = u₁ * (p.k_n - p.k_s * θ - p.k_d * dθ) := by
  dsimp [forearmFlexorTorque]

/-- Extensor muscle torque $\tau_2 = -u_2(k_n + k_s \theta + k_d \dot{\theta})$
(Methods, line 551). -/
def forearmExtensorTorque (p : ForearmParams) (θ dθ u₂ : ℝ) : ℝ :=
  -u₂ * (p.k_n + p.k_s * θ + p.k_d * dθ)

theorem forearmExtensorTorque_def (p : ForearmParams) (θ dθ u₂ : ℝ) :
    forearmExtensorTorque p θ dθ u₂ = -u₂ * (p.k_n + p.k_s * θ + p.k_d * dθ) := by
  dsimp [forearmExtensorTorque]

@[simp, grind =]
theorem forearmExtensorTorque_apply (p : ForearmParams) (θ dθ u₂ : ℝ) :
    forearmExtensorTorque p θ dθ u₂ = -u₂ * (p.k_n + p.k_s * θ + p.k_d * dθ) := by
  dsimp [forearmExtensorTorque]

/-- **Reciprocal Net Torque vs Co-Contraction Impedance Decomposition** (`arXiv:2603.04994v1`,
lines 331 and 587): the total muscle torque $\tau_1 + \tau_2$ separates into reciprocal net
torque $k_n(u_1 - u_2)$ and co-contraction viscoelastic torque
$-(k_s \theta + k_d \dot{\theta})(u_1 + u_2)$. -/
theorem forearm_netTorque_decomposition (p : ForearmParams) (θ dθ u₁ u₂ : ℝ) :
    forearmFlexorTorque p θ dθ u₁ + forearmExtensorTorque p θ dθ u₂ =
      p.k_n * (u₁ - u₂) - (p.k_s * θ + p.k_d * dθ) * (u₁ + u₂) := by
  simp only [forearmFlexorTorque_apply, forearmExtensorTorque_apply]
  ring

/-- Equal flexor and extensor activations $u_1 = u_2 = c / 2$ produce zero net torque at rest
and pure viscoelastic restoring torque $-(k_s \theta + k_d \dot{\theta}) c$. -/
theorem forearm_symmetric_coContraction_torque (p : ForearmParams) (θ dθ c : ℝ) :
    forearmFlexorTorque p θ dθ (c / 2) + forearmExtensorTorque p θ dθ (c / 2) =
      -(p.k_s * θ + p.k_d * dθ) * c := by
  rw [forearm_netTorque_decomposition]
  ring

end MuscleTorques

/-! ### 3. 4D Delayed Sensorimotor SDE and Regular Stabilization Cost -/

section ForearmSDEAndCost

/-- Augmented 4-dimensional state drift $f(t, x, u)$ of the forearm stabilization system with
state $x = (\theta, \dot{\theta}, z^p, z^v)$ and control $u = (u_1, u_2)$
(Methods, lines 562–566 and 603–607). -/
def forearmDrift (p : ForearmParams) (_t : ℝ) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) : Fin 4 → ℝ
  | 0 => x 1
  | 1 =>
    (forearmFlexorTorque p (x 0) (x 1) (u 0) + forearmExtensorTorque p (x 0) (x 1) (u 1) +
      p.k_g * Real.sin (x 0) - p.k_s0 * x 0 - p.k_d0 * x 1) / p.I_arm
  | 2 => (x 0 - x 2) / p.ρ_p
  | 3 => (x 0 - x 3) / p.ρ_v

theorem forearmDrift_def (p : ForearmParams) (t : ℝ) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    forearmDrift p t x u = fun i : Fin 4 ↦ match i with
      | 0 => x 1
      | 1 =>
        (forearmFlexorTorque p (x 0) (x 1) (u 0) + forearmExtensorTorque p (x 0) (x 1) (u 1) +
          p.k_g * Real.sin (x 0) - p.k_s0 * x 0 - p.k_d0 * x 1) / p.I_arm
      | 2 => (x 0 - x 2) / p.ρ_p
      | 3 => (x 0 - x 3) / p.ρ_v := by
  ext i; fin_cases i <;> dsimp [forearmDrift]

@[simp, grind =] theorem forearmDrift_zero (p : ForearmParams) (t : ℝ) (x : Fin 4 → ℝ)
    (u : Fin 2 → ℝ) : forearmDrift p t x u 0 = x 1 := by
  dsimp [forearmDrift]

@[simp, grind =] theorem forearmDrift_one (p : ForearmParams) (t : ℝ) (x : Fin 4 → ℝ)
    (u : Fin 2 → ℝ) : forearmDrift p t x u 1 =
      (forearmFlexorTorque p (x 0) (x 1) (u 0) + forearmExtensorTorque p (x 0) (x 1) (u 1) +
        p.k_g * Real.sin (x 0) - p.k_s0 * x 0 - p.k_d0 * x 1) / p.I_arm := by
  dsimp [forearmDrift]

@[simp, grind =] theorem forearmDrift_two (p : ForearmParams) (t : ℝ) (x : Fin 4 → ℝ)
    (u : Fin 2 → ℝ) : forearmDrift p t x u 2 = (x 0 - x 2) / p.ρ_p := by
  dsimp [forearmDrift]

@[simp, grind =] theorem forearmDrift_three (p : ForearmParams) (t : ℝ) (x : Fin 4 → ℝ)
    (u : Fin 2 → ℝ) : forearmDrift p t x u 3 = (x 0 - x 3) / p.ρ_v := by
  dsimp [forearmDrift]

/-- Augmented $4 \times 3$ state diffusion matrix $G(t, x, u)$ with rows
$(0,0,0)$, $(\sigma,0,0)$, $(0,\gamma_p,0)$, $(0,0,\gamma_v)$ (Methods,
lines 608–613). -/
def forearmDiff (p : ForearmParams) (_t : ℝ) (_x : Fin 4 → ℝ) (_u : Fin 2 → ℝ) :
    Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun (i : Fin 4) (j : Fin 3) ↦ match i, j with
    | 1, 0 => p.σ_motor
    | 2, 1 => p.γ_p
    | 3, 2 => p.γ_v
    | _, _ => 0

theorem forearmDiff_def (p : ForearmParams) (t : ℝ) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    forearmDiff p t x u = Matrix.of fun (i : Fin 4) (j : Fin 3) ↦ match i, j with
      | 1, 0 => p.σ_motor
      | 2, 1 => p.γ_p
      | 3, 2 => p.γ_v
      | _, _ => 0 := by
  dsimp [forearmDiff]; rfl

@[simp, grind =]
theorem forearmDiff_apply (p : ForearmParams) (t : ℝ) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ)
    (i : Fin 4) (j : Fin 3) :
    forearmDiff p t x u i j = match i, j with
      | 1, 0 => p.σ_motor
      | 2, 1 => p.γ_p
      | 3, 2 => p.γ_v
      | _, _ => 0 := by
  dsimp [forearmDiff]; rfl

/-- Observation drift $g(t, x) = (z^p, z^v)$ (Methods, lines 641–644). -/
def forearmObsDrift (_t : ℝ) (x : Fin 4 → ℝ) : Fin 2 → ℝ
  | 0 => x 2
  | 1 => x 3

theorem forearmObsDrift_def (t : ℝ) (x : Fin 4 → ℝ) :
    forearmObsDrift t x = ![x 2, x 3] := by
  ext i; fin_cases i <;> dsimp [forearmObsDrift]

@[simp, grind =] theorem forearmObsDrift_zero (t : ℝ) (x : Fin 4 → ℝ) :
    forearmObsDrift t x 0 = x 2 := by
  dsimp [forearmObsDrift]

@[simp, grind =] theorem forearmObsDrift_one (t : ℝ) (x : Fin 4 → ℝ) :
    forearmObsDrift t x 1 = x 3 := by
  dsimp [forearmObsDrift]

/-- Observation diffusion $H(t, x) = \mathrm{diag}(\eta_p, \eta_v)$
(Methods, lines 644–647). -/
def forearmObsDiff (p : ForearmParams) (_t : ℝ) (_x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![p.η_p, p.η_v]

theorem forearmObsDiff_def (p : ForearmParams) (t : ℝ) (x : Fin 4 → ℝ) :
    forearmObsDiff p t x = Matrix.diagonal ![p.η_p, p.η_v] := by
  dsimp [forearmObsDiff]

@[simp, grind =]
theorem forearmObsDiff_apply (p : ForearmParams) (t : ℝ) (x : Fin 4 → ℝ) (i j : Fin 2) :
    forearmObsDiff p t x i j = Matrix.diagonal ![p.η_p, p.η_v] i j := by
  dsimp [forearmObsDiff]

/-- Partially observed 4-state, 2-control, 2-observation, 3-state-noise SDE of the 1-DOF human
forearm stabilization task (Methods, lines 616–648). -/
def forearmSDE (p : ForearmParams) : PartiallyObservedSDE 4 2 2 3 where
  drift := forearmDrift p
  diff := forearmDiff p
  obsDrift := forearmObsDrift
  obsDiff := forearmObsDiff p

theorem forearmSDE_def (p : ForearmParams) :
    forearmSDE p =
      { drift := forearmDrift p, diff := forearmDiff p,
        obsDrift := forearmObsDrift, obsDiff := forearmObsDiff p } := by
  dsimp [forearmSDE]

@[simp, grind =] theorem forearmSDE_drift (p : ForearmParams) :
    (forearmSDE p).drift = forearmDrift p := by dsimp [forearmSDE]

@[simp, grind =] theorem forearmSDE_diff (p : ForearmParams) :
    (forearmSDE p).diff = forearmDiff p := by dsimp [forearmSDE]

@[simp, grind =] theorem forearmSDE_obsDrift (p : ForearmParams) :
    (forearmSDE p).obsDrift = forearmObsDrift := by dsimp [forearmSDE]

@[simp, grind =] theorem forearmSDE_obsDiff (p : ForearmParams) :
    (forearmSDE p).obsDiff = forearmObsDiff p := by dsimp [forearmSDE]

/-- Observation diffusion $H(t, x) = \mathrm{diag}(\eta_p, \eta_v)$ is invertible whenever
$\eta_p \ne 0$ and $\eta_v \ne 0$. -/
theorem isInvertibleObsDiff_forearmSDE {p : ForearmParams} (hηp : p.η_p ≠ 0) (hηv : p.η_v ≠ 0) :
    (forearmSDE p).IsInvertibleObsDiff := by
  intro _ _
  rw [forearmSDE_obsDiff, forearmObsDiff_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
    Fin.prod_univ_two]
  exact (Ne.isUnit hηp).mul (Ne.isUnit hηv)

/-- Every physical parameter set yields an invertible observation diffusion matrix. -/
theorem ForearmParams.IsPhysical.isInvertibleObsDiff {p : ForearmParams} (hp : p.IsPhysical) :
    (forearmSDE p).IsInvertibleObsDiff :=
  isInvertibleObsDiff_forearmSDE hp.η_p_ne_zero hp.η_v_ne_zero

/-- The forearm drift is genuinely nonlinear in the state $x$ whenever $p$ is physical, due to
the gravitational torque term $k_g \sin(\theta)$. -/
theorem forearmSDE_drift_nonlinear_in_state {p : ForearmParams} (hp : p.IsPhysical) :
    ∃ x : Fin 4 → ℝ,
      (forearmSDE p).drift 0 ((2 : ℝ) • x) 0 ≠ (2 : ℝ) • (forearmSDE p).drift 0 x 0 := by
  refine ⟨![Real.pi / 2, 0, 0, 0], fun h ↦ ?_⟩
  have h1 := congrFun h 1
  simp only [forearmSDE_drift, forearmDrift_one, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, forearmFlexorTorque_apply,
    forearmExtensorTorque_apply, zero_mul, neg_zero, zero_add, mul_zero, sub_zero] at h1
  have h2pi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  rw [h2pi, Real.sin_pi, Real.sin_pi_div_two] at h1
  have hdiff : (p.k_g * 0 - p.k_s0 * Real.pi) / p.I_arm -
      2 * ((p.k_g * 1 - p.k_s0 * (Real.pi / 2)) / p.I_arm) = -(2 * p.k_g) / p.I_arm := by
    field_simp [hp.I_arm_ne_zero]
    ring
  have hneg : -(2 * p.k_g) / p.I_arm < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos zero_lt_two hp.2.2.2.1)) hp.I_arm_pos
  linarith

/-- The forearm drift is also genuinely bilinear (non-additive under simultaneous state-control
scaling) whenever $p$ is physical, due to the muscle impedance product
$-(k_s \theta + k_d \dot{\theta})(u_1 + u_2)$. -/
theorem forearmSDE_drift_bilinear_nonadditive {p : ForearmParams} (hp : p.IsPhysical) :
    ∃ (x : Fin 4 → ℝ) (u : Fin 2 → ℝ),
      (forearmSDE p).drift 0 ((2 : ℝ) • x) ((2 : ℝ) • u) ≠
        (2 : ℝ) • (forearmSDE p).drift 0 x u := by
  refine ⟨![Real.pi / 2, 0, 0, 0], ![1, 0], fun h ↦ ?_⟩
  have h1 := congrFun h 1
  simp only [forearmSDE_drift, forearmDrift_one, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, forearmFlexorTorque_apply,
    forearmExtensorTorque_apply, one_mul, mul_one, mul_zero, zero_mul, neg_zero, add_zero,
    sub_zero] at h1
  have h2pi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  rw [h2pi, Real.sin_pi, Real.sin_pi_div_two] at h1
  have hdiff : ((2 : ℝ) * (p.k_n - p.k_s * Real.pi) + p.k_g * 0 - p.k_s0 * Real.pi) / p.I_arm -
      2 * ((p.k_n - p.k_s * (Real.pi / 2) + p.k_g * 1 - p.k_s0 * (Real.pi / 2)) / p.I_arm) =
      -(p.k_s * Real.pi + 2 * p.k_g) / p.I_arm := by
    field_simp [hp.I_arm_ne_zero]
    ring
  have hnum : 0 < p.k_s * Real.pi + 2 * p.k_g :=
    add_pos (mul_pos hp.2.1 Real.pi_pos) (mul_pos zero_lt_two hp.2.2.2.1)
  have hneg : -(p.k_s * Real.pi + 2 * p.k_g) / p.I_arm < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hp.I_arm_pos
  linarith

/-- Running state cost matrix $Q = \mathrm{diag}(10, 1, 0, 0)$ penalizing angular position error
$\theta^2$ with weight $10$, angular velocity $\dot{\theta}^2$ with weight $1$, and the delayed
sensory states $(z^p, z^v)$ with weight $0$ (Methods, line 654). -/
def forearmQ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![10, 1, 0, 0]

theorem forearmQ_def : forearmQ = Matrix.diagonal ![10, 1, 0, 0] := by
  dsimp [forearmQ]

@[simp, grind =]
theorem forearmQ_apply (i j : Fin 4) :
    forearmQ i j = Matrix.diagonal ![10, 1, 0, 0] i j := by
  dsimp [forearmQ]

/-- Homogeneous quadratic Bolza cost functional of the 1-DOF forearm stabilization task
(Methods, lines 651–654): $R = I_2$, $Q = \mathrm{diag}(10, 1, 0, 0)$,
$Q_\psi = 0_{4 \times 4}$, and $q = 0, r = 0, q_\psi = 0$. -/
def forearmCost : QuadraticBolzaCost 4 2 where
  R := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  Q := fun _ ↦ forearmQ
  q := 0
  r := 0
  Q_ψ := 0
  q_ψ := 0

theorem forearmCost_def :
    forearmCost =
      { R := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ), Q := fun _ ↦ forearmQ,
        q := 0, r := 0, Q_ψ := 0, q_ψ := 0 } := by
  dsimp [forearmCost]

@[simp, grind =] theorem forearmCost_R (t : ℝ) :
    forearmCost.R t = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by dsimp [forearmCost]

@[simp, grind =] theorem forearmCost_Q (t : ℝ) : forearmCost.Q t = forearmQ := by
  dsimp [forearmCost]

@[simp, grind =] theorem forearmCost_q : forearmCost.q = 0 := by rfl

@[simp, grind =] theorem forearmCost_r : forearmCost.r = 0 := by rfl

@[simp, grind =] theorem forearmCost_Q_ψ : forearmCost.Q_ψ = 0 := by rfl

@[simp, grind =] theorem forearmCost_q_ψ : forearmCost.q_ψ = 0 := by rfl

/-- `forearmCost` satisfies Hypothesis `(H)` (`QuadraticBolzaCost.IsRegularOn T`) for every
horizon $T \ge 0$. -/
theorem isRegularOn_forearmCost_of_nonneg (T : ℝ) : forearmCost.IsRegularOn T := by
  have hQ_psd : forearmQ.PosSemidef := by
    rw [forearmQ_def]
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  refine ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const,
    fun _ _ ↦ Matrix.PosDef.one, fun _ _ ↦ hQ_psd, Matrix.PosSemidef.zero⟩

/-- `forearmCost` satisfies Hypothesis `(H)` (`QuadraticBolzaCost.IsRegularOn 5`) on the
5-second task horizon $T = 5\,\mathrm{s}$ (`arXiv:2603.04994v1`, line 331 and line 654). -/
theorem isRegularOn_forearmCost : forearmCost.IsRegularOn 5 :=
  isRegularOn_forearmCost_of_nonneg 5

end ForearmSDEAndCost

/-! ### 4. Upright Equilibrium, Linearized Jacobians, and Co-Contraction Threshold -/

section UprightEquilibriumAndThreshold

/-- Constant symmetric co-contraction open-loop control $u^{\mathrm{ol}}_c(t) = (c/2, c/2)$ with
total co-contraction $u_1 + u_2 = c$ and zero reciprocal torque $u_1 - u_2 = 0$. -/
def forearmSymmetricControl (c : ℝ) : ℝ → Fin 2 → ℝ :=
  fun _ _ ↦ c / 2

theorem forearmSymmetricControl_def (c : ℝ) :
    forearmSymmetricControl c = fun _ _ ↦ c / 2 := by
  rfl

@[simp, grind =]
theorem forearmSymmetricControl_apply (c : ℝ) (t : ℝ) (j : Fin 2) :
    forearmSymmetricControl c t j = c / 2 := by
  dsimp [forearmSymmetricControl]

/-- **Upright Equilibrium Stationarity**: for any parameters $p$, any symmetric co-contraction
level $c \in \mathbb{R}$, and any horizon $T \ge 0$, the upright equilibrium
$m^{\mathrm{ol}}(t) = 0$ is a nominal mean trajectory of `forearmSDE p` under
$u^{\mathrm{ol}}_c(t) = (c/2, c/2)$. -/
theorem isNominalMeanTrajOn_forearmSDE_zero (p : ForearmParams) (c : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    IsNominalMeanTrajOn (forearmSDE p) 0 (forearmSymmetricControl c) T 0 := by
  rw [isNominalMeanTrajOn_iff]
  have hac0 : AbsolutelyContinuousOnInterval (0 : ℝ → Fin 4 → ℝ) 0 T :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
      (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : Fin 4 → ℝ)) (Icc 0 T) volume)).mpr
      fun _ _ ↦ by simp).1
  refine ⟨hac0, rfl, fun t _ ↦ ?_⟩
  have hdrift0 : ∀ s : ℝ, (forearmSDE p).drift s 0 (forearmSymmetricControl c s) = 0 := by
    intro s
    ext i
    fin_cases i <;>
      simp [forearmSDE_drift, forearmDrift_zero, forearmDrift_one, forearmDrift_two,
        forearmDrift_three, forearmSymmetricControl_apply, forearmFlexorTorque_apply,
        forearmExtensorTorque_apply]
  simp [hdrift0]

/-- Explicit $4 \times 4$ linearized state Jacobian $A_{\mathrm{upright}}(p, c)$ of `forearmSDE p`
at the upright equilibrium $x = 0$ and symmetric co-contraction $u = (c/2, c/2)$:
$$A_{\mathrm{upright}}(p, c) = \begin{pmatrix}
  0 & 1 & 0 & 0 \\
  -\frac{k_{s_0} + k_s c - k_g}{I} & -\frac{k_{d_0} + k_d c}{I} & 0 & 0 \\
  \frac{1}{\rho_p} & 0 & -\frac{1}{\rho_p} & 0 \\
  \frac{1}{\rho_v} & 0 & 0 & -\frac{1}{\rho_v}
\end{pmatrix}.$$ -/
def forearmUprightStateMat (p : ForearmParams) (c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun (i j : Fin 4) ↦ match i, j with
    | 0, 1 => 1
    | 1, 0 => -((p.k_s0 + p.k_s * c - p.k_g) / p.I_arm)
    | 1, 1 => -((p.k_d0 + p.k_d * c) / p.I_arm)
    | 2, 0 => 1 / p.ρ_p
    | 2, 2 => -(1 / p.ρ_p)
    | 3, 0 => 1 / p.ρ_v
    | 3, 3 => -(1 / p.ρ_v)
    | _, _ => 0

theorem forearmUprightStateMat_def (p : ForearmParams) (c : ℝ) :
    forearmUprightStateMat p c =
      Matrix.of fun (i j : Fin 4) ↦ match i, j with
        | 0, 1 => 1
        | 1, 0 => -((p.k_s0 + p.k_s * c - p.k_g) / p.I_arm)
        | 1, 1 => -((p.k_d0 + p.k_d * c) / p.I_arm)
        | 2, 0 => 1 / p.ρ_p
        | 2, 2 => -(1 / p.ρ_p)
        | 3, 0 => 1 / p.ρ_v
        | 3, 3 => -(1 / p.ρ_v)
        | _, _ => 0 := by
  dsimp [forearmUprightStateMat]; rfl

@[simp, grind =]
theorem forearmUprightStateMat_apply (p : ForearmParams) (c : ℝ) (i j : Fin 4) :
    forearmUprightStateMat p c i j = match i, j with
      | 0, 1 => 1
      | 1, 0 => -((p.k_s0 + p.k_s * c - p.k_g) / p.I_arm)
      | 1, 1 => -((p.k_d0 + p.k_d * c) / p.I_arm)
      | 2, 0 => 1 / p.ρ_p
      | 2, 2 => -(1 / p.ρ_p)
      | 3, 0 => 1 / p.ρ_v
      | 3, 3 => -(1 / p.ρ_v)
      | _, _ => 0 := by
  dsimp [forearmUprightStateMat]; rfl

/-- Explicit $4 \times 2$ linearized control matrix $B_{\mathrm{upright}}(p)$ of `forearmSDE p`
at the upright equilibrium $x = 0$, with row 1 equal to $(k_n / I, -k_n / I)$ and all other
rows zero. -/
def forearmUprightControlMat (p : ForearmParams) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun (i : Fin 4) (j : Fin 2) ↦ match i, j with
    | 1, 0 => p.k_n / p.I_arm
    | 1, 1 => -(p.k_n / p.I_arm)
    | _, _ => 0

theorem forearmUprightControlMat_def (p : ForearmParams) :
    forearmUprightControlMat p =
      Matrix.of fun (i : Fin 4) (j : Fin 2) ↦ match i, j with
        | 1, 0 => p.k_n / p.I_arm
        | 1, 1 => -(p.k_n / p.I_arm)
        | _, _ => 0 := by
  dsimp [forearmUprightControlMat]; rfl

@[simp, grind =]
theorem forearmUprightControlMat_apply (p : ForearmParams) (i : Fin 4) (j : Fin 2) :
    forearmUprightControlMat p i j = match i, j with
      | 1, 0 => p.k_n / p.I_arm
      | 1, 1 => -(p.k_n / p.I_arm)
      | _, _ => 0 := by
  dsimp [forearmUprightControlMat]; rfl

/-- Explicit $2 \times 4$ linearized observation matrix $C_{\mathrm{upright}}$ selecting the
delayed proprioceptive and visual states $(z^p, z^v)$. -/
def forearmUprightObsMat : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 4) ↦ match i, j with
    | 0, 2 => 1
    | 1, 3 => 1
    | _, _ => 0

theorem forearmUprightObsMat_def :
    forearmUprightObsMat =
      Matrix.of fun (i : Fin 2) (j : Fin 4) ↦ match i, j with
        | 0, 2 => 1
        | 1, 3 => 1
        | _, _ => 0 := by
  dsimp [forearmUprightObsMat]; rfl

@[simp, grind =]
theorem forearmUprightObsMat_apply (i : Fin 2) (j : Fin 4) :
    forearmUprightObsMat i j = match i, j with
      | 0, 2 => 1
      | 1, 3 => 1
      | _, _ => 0 := by
  dsimp [forearmUprightObsMat]; rfl

private lemma hasFDerivAt_forearmDrift_state_zero (p : ForearmParams) (c : ℝ) (t : ℝ) :
    HasFDerivAt (fun x : Fin 4 → ℝ ↦ (forearmSDE p).drift t x (forearmSymmetricControl c t))
      ((forearmUprightStateMat p c).mulVecLin.toContinuousLinearMap) 0 := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have hp0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) (0 : Fin 4 → ℝ)
  have hp1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) (0 : Fin 4 → ℝ)
  have hp2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) (0 : Fin 4 → ℝ)
  have hp3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) (0 : Fin 4 → ℝ)
  fin_cases i
  · dsimp only
    refine hp1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [forearmUprightStateMat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · dsimp only
    have hsin := (Real.hasDerivAt_sin 0).hasFDerivAt.comp (0 : Fin 4 → ℝ) hp0
    have hnum := (((hp0.const_smul (-p.k_s * (c / 2))).add
      (hp1.const_smul (-p.k_d * (c / 2)))).add
      ((hp0.const_smul (-p.k_s * (c / 2))).add (hp1.const_smul (-p.k_d * (c / 2))))).add
      (((hsin.const_smul p.k_g).sub (hp0.const_smul p.k_s0)).sub (hp1.const_smul p.k_d0))
    refine ((hnum.const_smul (p.I_arm⁻¹)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ ?_)
    · simp [forearmUprightStateMat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Real.cos_zero]
      ring
    · simp only [forearmSDE_drift]
      change forearmDrift p t x (forearmSymmetricControl c t) 1 = _
      simp only [forearmDrift_one, forearmSymmetricControl_apply, forearmFlexorTorque_apply,
        forearmExtensorTorque_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply,
        smul_eq_mul, div_eq_inv_mul]
      ring
  · dsimp only
    refine (((hp0.sub hp2).const_smul (p.ρ_p⁻¹)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ ?_)
    · simp [forearmUprightStateMat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    · simp only [forearmSDE_drift]
      change forearmDrift p t x (forearmSymmetricControl c t) 2 = _
      simp only [forearmDrift_two, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]
  · dsimp only
    refine (((hp0.sub hp3).const_smul (p.ρ_v⁻¹)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ ?_)
    · simp [forearmUprightStateMat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    · simp only [forearmSDE_drift]
      change forearmDrift p t x (forearmSymmetricControl c t) 3 = _
      simp only [forearmDrift_three, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]

private lemma hasFDerivAt_forearmDrift_control_zero (p : ForearmParams) (c : ℝ) (t : ℝ) :
    HasFDerivAt (fun u : Fin 2 → ℝ ↦ (forearmSDE p).drift t 0 u)
      ((forearmUprightControlMat p).mulVecLin.toContinuousLinearMap)
      (forearmSymmetricControl c t) := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have hu0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (forearmSymmetricControl c t)
  have hu1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (forearmSymmetricControl c t)
  fin_cases i
  · dsimp only
    refine (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (forearmSymmetricControl c t)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [forearmUprightControlMat_apply, Matrix.mulVec, dotProduct]
  · dsimp only
    refine ((((hu0.const_smul p.k_n).sub (hu1.const_smul p.k_n)).const_smul
      (p.I_arm⁻¹)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ ?_)
    · simp [forearmUprightControlMat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp only [forearmSDE_drift]
      change forearmDrift p t 0 u 1 = _
      simp only [forearmDrift_one, Pi.zero_apply, forearmFlexorTorque_apply,
        forearmExtensorTorque_apply, Pi.smul_apply, Pi.sub_apply, mul_zero, sub_zero, add_zero,
        Real.sin_zero, smul_eq_mul, div_eq_inv_mul]
      ring
  · dsimp only
    simp only [forearmSDE_drift]
    change HasFDerivAt (fun _ : Fin 2 → ℝ ↦ forearmDrift p t 0 _ 2) _ (forearmSymmetricControl c t)
    simp only [forearmDrift_two, Pi.zero_apply, sub_self, zero_div]
    refine (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (forearmSymmetricControl c t)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [zero_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, forearmUprightControlMat_apply]
    ring
  · dsimp only
    simp only [forearmSDE_drift]
    change HasFDerivAt (fun _ : Fin 2 → ℝ ↦ forearmDrift p t 0 _ 3) _ (forearmSymmetricControl c t)
    simp only [forearmDrift_three, Pi.zero_apply, sub_self, zero_div]
    refine (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (forearmSymmetricControl c t)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [zero_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, forearmUprightControlMat_apply]
    ring

private lemma hasFDerivAt_forearmObsDrift_zero (p : ForearmParams) (t : ℝ) :
    HasFDerivAt (fun x : Fin 4 → ℝ ↦ (forearmSDE p).obsDrift t x)
      (forearmUprightObsMat.mulVecLin.toContinuousLinearMap) 0 := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have hp2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) (0 : Fin 4 → ℝ)
  have hp3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) (0 : Fin 4 → ℝ)
  fin_cases i
  · dsimp only
    refine hp2.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [forearmUprightObsMat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · dsimp only
    refine hp3.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [forearmUprightObsMat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Exact evaluation of `linStateMat` for `forearmSDE p` along the upright equilibrium
$m^{\mathrm{ol}} = 0$ and symmetric co-contraction $u^{\mathrm{ol}}_c(t) = (c/2, c/2)$. -/
theorem linStateMat_forearmSDE_upright (p : ForearmParams) (c : ℝ) (t : ℝ) :
    linStateMat (forearmSDE p) 0 (forearmSymmetricControl c) t = forearmUprightStateMat p c := by
  ext i j
  have hcol := congrFun (linStateMat_mulVec_of_hasFDerivAt
    (forearmSDE p) 0 (forearmSymmetricControl c) t
    (hasFDerivAt_forearmDrift_state_zero p c t) (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply] using hcol

/-- Exact evaluation of `linControlMat` for `forearmSDE p` along the upright equilibrium
$m^{\mathrm{ol}} = 0$ and symmetric co-contraction $u^{\mathrm{ol}}_c(t) = (c/2, c/2)$. -/
theorem linControlMat_forearmSDE_upright (p : ForearmParams) (c : ℝ) (t : ℝ) :
    linControlMat (forearmSDE p) 0 (forearmSymmetricControl c) t = forearmUprightControlMat p := by
  ext i j
  have hcol := congrFun (linControlMat_mulVec_of_hasFDerivAt
    (forearmSDE p) 0 (forearmSymmetricControl c) t
    (hasFDerivAt_forearmDrift_control_zero p c t) (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply] using hcol

/-- Exact evaluation of `linObsMat` for `forearmSDE p` along $m^{\mathrm{ol}} = 0$. -/
theorem linObsMat_forearmSDE_upright (p : ForearmParams) (t : ℝ) :
    linObsMat (forearmSDE p) 0 t = forearmUprightObsMat := by
  ext i j
  have hcol := congrFun (linObsMat_mulVec_of_hasFDerivAt
    (forearmSDE p) 0 t (hasFDerivAt_forearmObsDrift_zero p t) (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply] using hcol

/-- Mechanical $2 \times 2$ angular subsystem matrix of `forearmUprightStateMat p c` on
$(\theta, \dot{\theta})$, with effective stiffness $(k_{s_0} + k_s c - k_g)/I$ and effective
damping $(k_{d_0} + k_d c)/I$. -/
def forearmMechMat (p : ForearmParams) (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦
    forearmUprightStateMat p c (Fin.castAdd 2 i) (Fin.castAdd 2 j)

theorem forearmMechMat_def (p : ForearmParams) (c : ℝ) :
    forearmMechMat p c =
      Matrix.of fun (i j : Fin 2) ↦
        forearmUprightStateMat p c (Fin.castAdd 2 i) (Fin.castAdd 2 j) := by
  dsimp [forearmMechMat]

@[simp, grind =]
theorem forearmMechMat_apply (p : ForearmParams) (c : ℝ) (i j : Fin 2) :
    forearmMechMat p c i j =
      forearmUprightStateMat p c (Fin.castAdd 2 i) (Fin.castAdd 2 j) := by
  dsimp [forearmMechMat]

/-- Trace of the mechanical $2 \times 2$ subsystem at symmetric co-contraction $c$. -/
theorem forearmMechMat_trace (p : ForearmParams) (c : ℝ) :
    (forearmMechMat p c).trace = -((p.k_d0 + p.k_d * c) / p.I_arm) := by
  rw [Matrix.trace_fin_two]
  simp [forearmMechMat_apply, forearmUprightStateMat_apply]

/-- Determinant of the mechanical $2 \times 2$ subsystem at symmetric co-contraction $c$. -/
theorem forearmMechMat_det (p : ForearmParams) (c : ℝ) :
    (forearmMechMat p c).det = (p.k_s0 + p.k_s * c - p.k_g) / p.I_arm := by
  rw [Matrix.det_fin_two]
  simp [forearmMechMat_apply, forearmUprightStateMat_apply]

/-- **Co-Contraction Mechanical Impedance Stabilization Criterion** (`arXiv:2603.04994v1`,
lines 335 and 347): when $p$ is physical and gravity dominates passive stiffness
($k_{s_0} \le k_g$), the $2 \times 2$ mechanical angular subsystem is Routh–Hurwitz stable
without neural feedback ($\mathrm{tr} < 0$ and $\det > 0$) if and only if the co-contraction
$c = u_1 + u_2$ exceeds the critical threshold $(k_g - k_{s_0}) / k_s$. -/
theorem forearmMechMat_hurwitz_iff {p : ForearmParams} (hp : p.IsPhysical)
    (hkg : p.k_s0 ≤ p.k_g) (c : ℝ) :
    ((forearmMechMat p c).trace < 0 ∧ 0 < (forearmMechMat p c).det) ↔
      (p.k_g - p.k_s0) / p.k_s < c := by
  rw [forearmMechMat_trace, forearmMechMat_det]
  have hI : 0 < p.I_arm := hp.I_arm_pos
  have hks : 0 < p.k_s := hp.2.1
  have hkd : 0 < p.k_d := hp.2.2.1
  have hkd0 : 0 < p.k_d0 := hp.2.2.2.2.2.1
  constructor
  · rintro ⟨_, hdet⟩
    rw [div_pos_iff_of_pos_right hI] at hdet
    rw [div_lt_iff₀ hks]
    linarith
  · intro hc
    rw [div_lt_iff₀ hks] at hc
    have hc_pos : 0 < c := by nlinarith
    have htr : -((p.k_d0 + p.k_d * c) / p.I_arm) < 0 :=
      neg_lt_zero.mpr (div_pos (by nlinarith) hI)
    have hdet : 0 < (p.k_s0 + p.k_s * c - p.k_g) / p.I_arm :=
      div_pos (by linarith) hI
    exact ⟨htr, hdet⟩

/-- **Reference Co-Contraction Threshold (`0.4877`)**: for `forearmDefaultParams`, the critical
co-contraction threshold is $(10.754 - 1) / 20 = 4877 / 10000 = 0.4877 > 0$; passive
stabilization at $c = 0$ is unstable ($\det A_{\mathrm{mech}}(0) < 0$), whereas $c = 1/2 > 0.4877$
stabilizes the mechanical subsystem without feedback. -/
theorem forearmDefault_coContraction_threshold :
    (forearmDefaultParams.k_g - forearmDefaultParams.k_s0) / forearmDefaultParams.k_s =
      4877 / 10000 ∧
    ¬ (0 < (forearmMechMat forearmDefaultParams 0).det) ∧
    (forearmMechMat forearmDefaultParams (1 / 2)).trace < 0 ∧
    0 < (forearmMechMat forearmDefaultParams (1 / 2)).det := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [forearmDefaultParams_k_g, forearmDefaultParams_k_s0, forearmDefaultParams_k_s]
    norm_num
  · rw [forearmMechMat_det]
    simp only [forearmDefaultParams_k_s0, forearmDefaultParams_k_s, forearmDefaultParams_k_g,
      forearmDefaultParams_I_arm]
    norm_num
  · rw [forearmMechMat_trace]
    simp only [forearmDefaultParams_k_d0, forearmDefaultParams_k_d, forearmDefaultParams_I_arm]
    norm_num
  · rw [forearmMechMat_det]
    simp only [forearmDefaultParams_k_s0, forearmDefaultParams_k_s, forearmDefaultParams_k_g,
      forearmDefaultParams_I_arm]
    norm_num

end UprightEquilibriumAndThreshold

/-! ### 5. Joint Intended-Domain Instantiation of Theorem 2 -/

section MainTheoremInstantiation

/-- **Joint Intended-Domain Instantiation for Any Physical Forearm Regime**: for every physical
parameter set $p$ (including `forearmDefaultParams` and every scaled regime in
`forearmScaledParams`), every positive semidefinite initial covariance $P_0$, every horizon
$T \ge 0$, and every symmetric co-contraction level $c \in \mathbb{R}$, the upright nominal
trajectory $m^{\mathrm{ol}} = 0$ under $u^{\mathrm{ol}}_c(t) = (c/2, c/2)$ satisfies all
hypotheses of `AdmissibleStatLinOpenLoop` and `statLin_feedback_minimization_along_openLoop`. -/
theorem exists_admissibleStatLinOpenLoop_forearmSDE {p : ForearmParams} (hp : p.IsPhysical)
    {P₀ : Matrix (Fin 4) (Fin 4) ℝ} (hP₀ : P₀.PosSemidef) {T : ℝ} (hT : 0 ≤ T) (c : ℝ) :
    ∃ (P S Sgm_opt : ℝ → Matrix (Fin 4) (Fin 4) ℝ),
      AdmissibleStatLinOpenLoop (forearmSDE p) forearmCost 0 P₀ T
        (forearmSymmetricControl c) 0 P S ∧
      statLinApproxCost forearmCost T 0 (forearmSymmetricControl c)
          (fun t ↦ optimalControlGain (forearmCost.R t)
            (linControlMat (forearmSDE p) 0 (forearmSymmetricControl c) t) (S t)) P Sgm_opt =
        approxOptimalCost forearmCost T 0 (forearmSymmetricControl c)
          (linObsMat (forearmSDE p) 0) (linObsDiff (forearmSDE p) 0) P S ∧
      0 ≤ approxOptimalCost forearmCost T 0 (forearmSymmetricControl c)
        (linObsMat (forearmSDE p) 0) (linObsDiff (forearmSDE p) 0) P S := by
  have hcost := isRegularOn_forearmCost_of_nonneg T
  have hH_inv := hp.isInvertibleObsDiff
  have hm_ol := isNominalMeanTrajOn_forearmSDE_zero p c hT
  have hu_l2 : MemOpenLoopL2 T (forearmSymmetricControl c) := fun _ ↦ memLp_const (c / 2)
  have hA_int : IntegrableOn (linStateMat (forearmSDE p) 0 (forearmSymmetricControl c))
      (Icc 0 T) volume := by
    have hA_eq : linStateMat (forearmSDE p) 0 (forearmSymmetricControl c) =
        fun _ ↦ forearmUprightStateMat p c :=
      funext (linStateMat_forearmSDE_upright p c)
    rw [hA_eq]
    exact continuousOn_const.integrableOn_compact isCompact_Icc
  have hB_l2 : MemGainL2 T
      (fun t ↦ (linControlMat (forearmSDE p) 0 (forearmSymmetricControl c) t)ᵀ) := by
    have hB_eq : (fun t ↦ (linControlMat (forearmSDE p) 0 (forearmSymmetricControl c) t)ᵀ) =
        fun _ ↦ (forearmUprightControlMat p)ᵀ :=
      funext fun t ↦ congrArg Matrix.transpose (linControlMat_forearmSDE_upright p c t)
    rw [hB_eq, memGainL2_iff]
    intro i j
    exact memLp_const _
  have hC_cont : ContinuousOn (linObsMat (forearmSDE p) 0) (Icc 0 T) := by
    have hC_eq : linObsMat (forearmSDE p) 0 = fun _ ↦ forearmUprightObsMat :=
      funext (linObsMat_forearmSDE_upright p)
    rw [hC_eq]
    exact continuousOn_const
  have hH_cont : ContinuousOn (linObsDiff (forearmSDE p) 0) (Icc 0 T) := continuousOn_const
  have hGG_cont : ContinuousOn
      (fun t ↦ linStateDiff (forearmSDE p) 0 (forearmSymmetricControl c) t *
        (linStateDiff (forearmSDE p) 0 (forearmSymmetricControl c) t)ᵀ) (Icc 0 T) :=
    continuousOn_matrix_mul_aux continuousOn_const
      (continuousOn_matrix_transpose_aux continuousOn_const)
  have hGG_int : IntegrableOn
      (fun t ↦ linStateDiff (forearmSDE p) 0 (forearmSymmetricControl c) t *
        (linStateDiff (forearmSDE p) 0 (forearmSymmetricControl c) t)ᵀ) (Icc 0 T) volume :=
    hGG_cont.integrableOn_compact isCompact_Icc
  obtain ⟨P, S, Sgm_opt, hP, hS, -, -, -, -, -, hopt_eq, -⟩ :=
    statLin_feedback_minimization_along_openLoop (forearmSDE p) forearmCost
      hT hcost hP₀ hu_l2 hm_ol hA_int hB_l2 hC_cont hH_cont hH_inv hGG_int
  have hadm : AdmissibleStatLinOpenLoop (forearmSDE p) forearmCost 0 P₀ T
      (forearmSymmetricControl c) 0 P S :=
    ⟨hu_l2, hm_ol, hA_int, hB_l2, hC_cont, hH_cont, hGG_int, hP, hS⟩
  have hGG_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (linStateDiff (forearmSDE p) 0 (forearmSymmetricControl c) t *
        (linStateDiff (forearmSDE p) 0 (forearmSymmetricControl c) t)ᵀ).PosSemidef :=
    Eventually.of_forall fun t ↦ by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_self_mul_conjTranspose
          (linStateDiff (forearmSDE p) 0 (forearmSymmetricControl c) t)
  have hnonneg := approxOptimalCost_nonneg_of_homogeneous
    (m_ol := 0) (u_ol := forearmSymmetricControl c)
    hT hcost rfl rfl rfl hA_int hB_l2 hC_cont hH_cont (fun t _ ↦ hH_inv t 0)
    hGG_int hGG_psd hP₀ hP hS
  exact ⟨P, S, Sgm_opt, hadm, hopt_eq, hnonneg⟩

/-- **Main Forearm Stabilization Instantiation (`arXiv:2603.04994v1`, lines 620 & 654)**:
for the reference parameters `forearmDefaultParams`, initial state covariance
$P_0 = 10^{-6} I_4$, horizon $T = 5\,\mathrm{s}$, and any constant symmetric co-contraction
$c \in \mathbb{R}$, `AdmissibleStatLinOpenLoop` holds along the upright equilibrium
$m^{\mathrm{ol}} = 0$ and `statLin_feedback_minimization_along_openLoop` applies directly. -/
theorem exists_forearm_statLin_solution (c : ℝ) :
    ∃ (P S Sgm_opt : ℝ → Matrix (Fin 4) (Fin 4) ℝ),
      AdmissibleStatLinOpenLoop (forearmSDE forearmDefaultParams) forearmCost
        0 ((1e-6 : ℝ) • 1) 5 (fun _ _ ↦ c / 2) 0 P S ∧
      statLinApproxCost forearmCost 5 0 (fun _ _ ↦ c / 2)
          (fun t ↦ optimalControlGain (forearmCost.R t)
            (linControlMat (forearmSDE forearmDefaultParams) 0 (fun _ _ ↦ c / 2) t) (S t))
          P Sgm_opt =
        approxOptimalCost forearmCost 5 0 (fun _ _ ↦ c / 2)
          (linObsMat (forearmSDE forearmDefaultParams) 0)
          (linObsDiff (forearmSDE forearmDefaultParams) 0) P S ∧
      0 ≤ approxOptimalCost forearmCost 5 0 (fun _ _ ↦ c / 2)
        (linObsMat (forearmSDE forearmDefaultParams) 0)
        (linObsDiff (forearmSDE forearmDefaultParams) 0) P S := by
  have hP₀ : ((1e-6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).PosSemidef :=
    Matrix.PosDef.one.posSemidef.smul (by norm_num)
  exact exists_admissibleStatLinOpenLoop_forearmSDE
    isPhysical_forearmDefaultParams hP₀ (by norm_num) c

end MainTheoremInstantiation

end Papers.arxiv_2603_04994
