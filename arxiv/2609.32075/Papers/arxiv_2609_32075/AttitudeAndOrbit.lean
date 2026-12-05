module

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Papers.arxiv_2609_32075.BoxILQR

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spacecraft Attitude Maneuver and Planar Minimum-Fuel Orbit Transfer

Formalization of Subsections 4.1 and 4.2 of Abhijeet, Tarun Hejmadi, and Suman Chakravorty,
*An Efficient iLQR Algorithm for Optimal Control with Bounded States and Inputs: Application to
Spacecraft Maneuvers* (`arXiv:2609.32075`):

1. **Spacecraft Attitude Control (`\label{subsec:attitude_results}`,
   `\eqref{eq:attitude_dynamics_results}`, `\eqref{eq:attitude_discrete_cost}`,
   `\eqref{eq:attitude_disturbance}`)**: $3$--$2$--$1$ Euler-angle kinematics matrix and its
   determinant $(\cos\theta)^{-1}$, Euler's rigid-body rotational equations with diagonal inertia
   $\mathbf{I} = \mathrm{diag}(140, 120, 130)$, rotational kinetic energy balance
   $\dot{T} = \boldsymbol{\omega}^\top \mathbf{u}$ and torque-free conservation, target
   equilibrium, quadratic discrete tracking cost with $\mathbf{Q} = \mathbf{R} = 5\mathbf{I}$ and
   $\mathbf{Q}_f = 50000\mathbf{I}$, zero-order-hold fourth-order Runge--Kutta (`rk4Step`)
   propagation, sinusoidal-bias disturbance torque and uniform amplitude bound, and principal-angle
   wrapping onto $(-\pi, \pi]$.
2. **Fuel-Optimal Planar Orbit Transfer (`\label{subsec:orbit_results}`,
   `\eqref{eq:orbit_penalty_cost}`)**: Planar polar orbital dynamics, circular-orbit equilibrium
   at $v_0 = \sqrt{\mu / r_0}$, specific orbital energy balance $\dot{E} = s a (u\sin\gamma +
   v\cos\gamma)$, smoothed minimum-fuel integrand $\ell_s(s) = \sqrt{s^2 + \alpha^2} - \alpha$
   ($\alpha = 10^{-12}$) with exact first and second derivatives, strict convexity, uniform
   $\alpha$-approximation to $|s|$, discrete penalized objective $J_h$, and projected control
   perturbation law.

## Main declarations

- `Papers.arxiv_2609_32075.euler321Kinematics`,
  `Papers.arxiv_2609_32075.det_euler321Kinematics`,
  `Papers.arxiv_2609_32075.attitudeDynamics`,
  `Papers.arxiv_2609_32075.rotationalKineticEnergy`,
  `Papers.arxiv_2609_32075.hasDerivAt_rotationalKineticEnergy`,
  `Papers.arxiv_2609_32075.attitudeDiscreteCost`,
  `Papers.arxiv_2609_32075.attitudeDiscreteStep`,
  `Papers.arxiv_2609_32075.attitudeDisturbance`,
  `Papers.arxiv_2609_32075.wrapAngle`: Subsection 4.1 attitude model and invariants.
- `Papers.arxiv_2609_32075.planarOrbitDynamics`,
  `Papers.arxiv_2609_32075.planarOrbitDynamics_circular_eq_zero`,
  `Papers.arxiv_2609_32075.specificOrbitalEnergy`,
  `Papers.arxiv_2609_32075.hasDerivAt_specificOrbitalEnergy`,
  `Papers.arxiv_2609_32075.smoothFuel1D`,
  `Papers.arxiv_2609_32075.hasDerivAt_smoothFuel1D`,
  `Papers.arxiv_2609_32075.hasDerivAt_smoothFuel1D_deriv`,
  `Papers.arxiv_2609_32075.strictConvexOn_smoothFuel1D`,
  `Papers.arxiv_2609_32075.abs_sub_smoothFuel1D_bounds`,
  `Papers.arxiv_2609_32075.orbitDiscreteCost`,
  `Papers.arxiv_2609_32075.projectedOrbitControlPerturbation`: Subsection 4.2 planar orbit
  transfer model and smoothed fuel properties.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.32075`):
- Subsection 4.1 (`\label{subsec:attitude_results}`, lines 470–684): `attitudeInertiaDiag`,
  `attitudeInertiaMatrix`, `attitudeTorqueMin`, `attitudeTorqueMax`, `attitudeTargetAngles`,
  `attitudeTargetState`, `attitudeDt`, `attitudeHorizon`, `euler321Kinematics`,
  `det_euler321Kinematics`, `vec3Cross`, `dotProduct_self_vec3Cross`, `rigidBodyOmegaDot`,
  `attitudeDynamics`, `attitudeDynamics_target_zero`, `rotationalKineticEnergy`,
  `hasDerivAt_rotationalKineticEnergy`, `rotationalKineticEnergy_const_of_zero_torque`,
  `attitudeDiscreteCost`, `attitudeDiscreteCost_nonneg`, `attitudeDiscreteStep`,
  `attitudeDisturbance`, `abs_attitudeDisturbance_le`, `wrapAngle`, `wrapAngle_mem_Ioc`,
  `abs_wrapAngle_le_pi`, `wrapAngle_eq_self`.
- Subsection 4.2 (`\label{subsec:orbit_results}`, lines 709–865): `orbitControlMin`,
  `orbitControlMax`, `orbitInitialState`, `orbitTerminalRadius`, `orbitTerminalRadialVel`,
  `orbitFinalTime`, `orbitDt`, `orbitHorizon`, `planarOrbitDynamics`,
  `planarOrbitDynamics_circular_eq_zero`, `specificOrbitalEnergy`,
  `hasDerivAt_specificOrbitalEnergy`, `smoothFuel1D`, `smoothFuel1D_zero`, `smoothFuel1D_nonneg`,
  `smoothFuel1D_neg`, `hasDerivAt_smoothFuel1D`, `hasDerivAt_smoothFuel1D_deriv`,
  `smoothFuel1D_secondDeriv_pos`, `strictConvexOn_smoothFuel1D`,
  `abs_sub_smoothFuel1D_bounds`, `orbitDiscreteCost`, `orbitDiscreteCost_nonneg`,
  `projectedOrbitControlPerturbation`, `projectedOrbitControlPerturbation_mem_boxSet`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2609_32075

/-! ### 1. Subsection 4.1: Spacecraft Attitude Control -/

section SpacecraftAttitude

/-- Principal moments of inertia $\mathrm{diag}(140, 120, 130)$ (line 511). -/
def attitudeInertiaDiag : Fin 3 → ℝ
  | 0 => 140
  | 1 => 120
  | 2 => 130

/-- Diagonal spacecraft inertia matrix $\mathbf{I} = \mathrm{diag}(140, 120, 130)$. -/
def attitudeInertiaMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal attitudeInertiaDiag

/-- Positive definiteness of $\mathbf{I} = \mathrm{diag}(140, 120, 130)$. -/
theorem posDef_attitudeInertiaMatrix : attitudeInertiaMatrix.PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num [attitudeInertiaDiag]

/-- Lower actuator torque bound $-10^{-3}$ (line 513). -/
def attitudeTorqueMin : Fin 3 → ℝ := fun _ ↦ -(1 / 1000 : ℝ)

theorem attitudeTorqueMin_apply (i : Fin 3) : attitudeTorqueMin i = -(1 / 1000 : ℝ) := rfl

/-- Upper actuator torque bound $+10^{-3}$ (line 513). -/
def attitudeTorqueMax : Fin 3 → ℝ := fun _ ↦ (1 / 1000 : ℝ)

theorem attitudeTorqueMax_apply (i : Fin 3) : attitudeTorqueMax i = (1 / 1000 : ℝ) := rfl

/-- Desired terminal $3$--$2$--$1$ Euler angles $[\pi, -\pi/4, -\pi/2]^\top$ (line 519). -/
def attitudeTargetAngles : Fin 3 → ℝ
  | 0 => Real.pi
  | 1 => -Real.pi / 4
  | 2 => -Real.pi / 2

/-- Desired terminal 6-state $[\pi, -\pi/4, -\pi/2, 0, 0, 0]^\top$ (lines 519–524). -/
def attitudeTargetState : Fin 6 → ℝ
  | 0 => Real.pi
  | 1 => -Real.pi / 4
  | 2 => -Real.pi / 2
  | 3 => 0
  | 4 => 0
  | 5 => 0

/-- Attitude discretization time step $\Delta t = 1~\mathrm{s}$ (line 526). -/
def attitudeDt : ℝ := 1

/-- Attitude discretization horizon $N = 3000$ intervals (line 526). -/
def attitudeHorizon : ℕ := 3000

/-- $3$--$2$--$1$ Euler-angle kinematic matrix relating $\dot{\boldsymbol{\eta}}$ to
body-frame angular velocity $\boldsymbol{\omega}$ (lines 492–498). -/
def euler321Kinematics (φ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => Real.sin φ * Real.tan θ
    | 0, 2 => Real.cos φ * Real.tan θ
    | 1, 0 => 0
    | 1, 1 => Real.cos φ
    | 1, 2 => -Real.sin φ
    | 2, 0 => 0
    | 2, 1 => Real.sin φ / Real.cos θ
    | 2, 2 => Real.cos φ / Real.cos θ

/-- Determinant of the $3$--$2$--$1$ Euler-angle kinematic matrix equals $(\cos\theta)^{-1}$
whenever $\cos\theta \ne 0$. -/
theorem det_euler321Kinematics {φ θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    (euler321Kinematics φ θ).det = (Real.cos θ)⁻¹ := by
  rw [Matrix.det_fin_three]
  simp only [euler321Kinematics, Matrix.of_apply]
  have htrig : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  field_simp [hcos]
  linear_combination htrig

/-- Euclidean cross product $\mathbf{a} \times \mathbf{b}$ in $\mathbb{R}^3$. -/
def vec3Cross (a b : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => a 1 * b 2 - a 2 * b 1
  | 1 => a 2 * b 0 - a 0 * b 2
  | 2 => a 0 * b 1 - a 1 * b 0

/-- Orthogonality $\mathbf{a} \cdot (\mathbf{a} \times \mathbf{b}) = 0$. -/
theorem dotProduct_self_vec3Cross (a b : Fin 3 → ℝ) :
    a ⬝ᵥ vec3Cross a b = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, vec3Cross]
  ring

/-- Rigid-body angular acceleration
$\dot{\boldsymbol{\omega}} = \mathbf{I}^{-1}(\mathbf{u} - \boldsymbol{\omega} \times
\mathbf{I}\boldsymbol{\omega})$ for diagonal inertia `inertia`
(`\eqref{eq:attitude_dynamics_results}`). -/
def rigidBodyOmegaDot (inertia ω u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ (u i - vec3Cross ω (fun j ↦ inertia j * ω j) i) / inertia i

/-- Full 6-state continuous spacecraft attitude dynamics
$\dot{\mathbf{x}} = [\dot{\boldsymbol{\eta}}^\top, \dot{\boldsymbol{\omega}}^\top]^\top$
(lines 486–508). -/
def attitudeDynamics (inertia : Fin 3 → ℝ) (x : Fin 6 → ℝ) (u : Fin 3 → ℝ) : Fin 6 → ℝ :=
  let η : Fin 3 → ℝ := fun i ↦ x ⟨i.val, by omega⟩
  let ω : Fin 3 → ℝ := fun i ↦ x ⟨i.val + 3, by omega⟩
  let ηDot := euler321Kinematics (η 0) (η 1) *ᵥ ω
  let ωDot := rigidBodyOmegaDot inertia ω u
  fun i ↦ if h : i.val < 3 then ηDot ⟨i.val, h⟩ else ωDot ⟨i.val - 3, by omega⟩

/-- The target rest attitude `attitudeTargetState` with zero control torque is an equilibrium
of `attitudeDynamics`. -/
theorem attitudeDynamics_target_zero {inertia : Fin 3 → ℝ} :
    attitudeDynamics inertia attitudeTargetState 0 = 0 := by
  ext i
  fin_cases i <;>
    simp [attitudeDynamics, attitudeTargetState, euler321Kinematics, rigidBodyOmegaDot,
      vec3Cross, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Rotational kinetic energy $T(\boldsymbol{\omega}) = \frac{1}{2}\sum_{i=0}^2 I_i \omega_i^2$.
-/
def rotationalKineticEnergy (inertia ω : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 3, inertia i * ω i ^ 2

/-- **Rotational kinetic energy balance.** Along any differentiable angular-velocity trajectory
satisfying Euler's equations $\dot{\boldsymbol{\omega}}(t) = \mathbf{I}^{-1}(\mathbf{u}(t) -
\boldsymbol{\omega}(t) \times \mathbf{I}\boldsymbol{\omega}(t))$ with $I_i \ne 0$,
$$\frac{d}{dt} T(\boldsymbol{\omega}(t)) = \boldsymbol{\omega}(t) \cdot \mathbf{u}(t).$$ -/
theorem hasDerivAt_rotationalKineticEnergy {inertia : Fin 3 → ℝ}
    (hin : ∀ i, inertia i ≠ 0) {ω u : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hω : ∀ i, HasDerivAt (fun s ↦ ω s i) (rigidBodyOmegaDot inertia (ω t) (u t) i) t) :
    HasDerivAt (fun s ↦ rotationalKineticEnergy inertia (ω s))
      (ω t ⬝ᵥ u t) t := by
  have hcomp : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (inertia i * ω s i ^ 2))
        (inertia i * ω t i * rigidBodyOmegaDot inertia (ω t) (u t) i) t := fun i _ ↦ by
    have hsq : HasDerivAt (fun s ↦ ω s i ^ 2)
        (2 * ω t i * rigidBodyOmegaDot inertia (ω t) (u t) i) t := by
      simpa using (hω i).fun_pow 2
    convert (hsq.const_mul (inertia i)).const_mul (1 / 2 : ℝ) using 1
    ring
  have hsum := HasDerivAt.fun_sum hcomp
  convert hsum using 1
  · ext s
    simp [rotationalKineticEnergy, Finset.mul_sum]
  · simp only [Fin.sum_univ_three, dotProduct, rigidBodyOmegaDot, vec3Cross]
    have h0 := hin 0
    have h1 := hin 1
    have h2 := hin 2
    field_simp [h0, h1, h2]
    ring

/-- **Torque-free rotational kinetic energy conservation.** When $\mathbf{u}(t) = \mathbf{0}$,
the time derivative of $T(\boldsymbol{\omega}(t))$ vanishes identically. -/
theorem rotationalKineticEnergy_const_of_zero_torque {inertia : Fin 3 → ℝ}
    (hin : ∀ i, inertia i ≠ 0) {ω : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hω : ∀ i, HasDerivAt (fun s ↦ ω s i) (rigidBodyOmegaDot inertia (ω t) 0 i) t) :
    HasDerivAt (fun s ↦ rotationalKineticEnergy inertia (ω s)) 0 t := by
  have h := hasDerivAt_rotationalKineticEnergy (u := fun _ ↦ 0) hin hω
  simpa only [dotProduct_zero] using h

/-- Discrete attitude tracking objective
$$J = \frac{1}{2}\mathbf{e}_N^\top \mathbf{Q}_f \mathbf{e}_N +
\sum_{k=0}^{N-1} \left[\frac{1}{2}\mathbf{e}_k^\top \mathbf{Q} \mathbf{e}_k +
\frac{1}{2}\mathbf{u}_k^\top \mathbf{R} \mathbf{u}_k\right]\Delta t$$
with $\mathbf{Q} = \mathbf{R} = 5\mathbf{I}$, $\mathbf{Q}_f = 50000\mathbf{I}$, and $\Delta t = 1$
(`\eqref{eq:attitude_discrete_cost}`). -/
def attitudeDiscreteCost (x : ℕ → Fin 6 → ℝ) (u : ℕ → Fin 3 → ℝ) (N : ℕ) : ℝ :=
  let eN := x N - attitudeTargetState
  (1 / 2 : ℝ) * (50000 * (eN ⬝ᵥ eN)) +
    ∑ k ∈ Finset.range N,
      let ek := x k - attitudeTargetState
      ((1 / 2 : ℝ) * (5 * (ek ⬝ᵥ ek)) + (1 / 2 : ℝ) * (5 * (u k ⬝ᵥ u k))) * attitudeDt

/-- Non-negativity of the discrete attitude objective. -/
theorem attitudeDiscreteCost_nonneg (x : ℕ → Fin 6 → ℝ) (u : ℕ → Fin 3 → ℝ) (N : ℕ) :
    0 ≤ attitudeDiscreteCost x u N := by
  unfold attitudeDiscreteCost attitudeDt
  refine add_nonneg ?_ (Finset.sum_nonneg fun k _ ↦ ?_)
  · exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (dotProduct_self_star_nonneg _))
  · refine mul_nonneg (add_nonneg ?_ ?_) zero_le_one
    · exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (dotProduct_self_star_nonneg _))
    · exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (dotProduct_self_star_nonneg _))

/-- Zero-order-hold fourth-order Runge--Kutta (`rk4Step`) discrete transition for the spacecraft
attitude dynamics (line 526). -/
def attitudeDiscreteStep (inertia : Fin 3 → ℝ) (dt : ℝ)
    (x : Fin 6 → ℝ) (u : Fin 3 → ℝ) : Fin 6 → ℝ :=
  rk4Step (fun _ z ↦ attitudeDynamics inertia z u) dt 0 x

/-- Sinusoidal-plus-bias disturbance torque
$\boldsymbol{\tau}_d(t) = \boldsymbol{\xi} + \mathbf{a}\sin(\boldsymbol{\nu}t) +
\mathbf{b}\cos(\boldsymbol{\nu}t)$ (`\eqref{eq:attitude_disturbance}`). -/
def attitudeDisturbance (ξ a b ν : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  fun i ↦ ξ i + a i * Real.sin (ν i * t) + b i * Real.cos (ν i * t)

/-- Componentwise uniform amplitude bound
$|\tau_{d,i}(t)| \le |\xi_i| + |a_i| + |b_i|$ for all $t \in \mathbb{R}$. -/
theorem abs_attitudeDisturbance_le (ξ a b ν : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    |attitudeDisturbance ξ a b ν t i| ≤ |ξ i| + |a i| + |b i| := by
  unfold attitudeDisturbance
  calc |ξ i + a i * Real.sin (ν i * t) + b i * Real.cos (ν i * t)|
      ≤ |ξ i + a i * Real.sin (ν i * t)| + |b i * Real.cos (ν i * t)| := abs_add_le _ _
    _ ≤ (|ξ i| + |a i * Real.sin (ν i * t)|) + |b i * Real.cos (ν i * t)| := by
        gcongr; exact abs_add_le _ _
    _ = |ξ i| + |a i| * |Real.sin (ν i * t)| + |b i| * |Real.cos (ν i * t)| := by
        rw [abs_mul, abs_mul]
    _ ≤ |ξ i| + |a i| * 1 + |b i| * 1 := by
        gcongr
        · exact Real.abs_sin_le_one _
        · exact Real.abs_cos_le_one _
    _ = |ξ i| + |a i| + |b i| := by ring

/-- Principal angle wrapping $\mathrm{wrap}(\alpha) \in (-\pi, \pi]$ via
$\alpha - 2\pi \lceil (\alpha - \pi) / (2\pi) \rceil$ (line 659). -/
def wrapAngle (α : ℝ) : ℝ :=
  α - (2 * Real.pi) * ↑⌈(α - Real.pi) / (2 * Real.pi)⌉

/-- `wrapAngle α` lies in the half-open principal interval $(-\pi, \pi]$ for every
$\alpha \in \mathbb{R}$. -/
theorem wrapAngle_mem_Ioc (α : ℝ) :
    wrapAngle α ∈ Set.Ioc (-Real.pi) Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  unfold wrapAngle
  constructor
  · have hlt : (⌈(α - Real.pi) / (2 * Real.pi)⌉ : ℝ) < (α - Real.pi) / (2 * Real.pi) + 1 :=
      Int.ceil_lt_add_one _
    have hmul : (⌈(α - Real.pi) / (2 * Real.pi)⌉ : ℝ) * (2 * Real.pi) <
        ((α - Real.pi) / (2 * Real.pi) + 1) * (2 * Real.pi) :=
      mul_lt_mul_of_pos_right hlt h2pi
    have hrhs : ((α - Real.pi) / (2 * Real.pi) + 1) * (2 * Real.pi) = α + Real.pi := by
      field_simp [h2pi.ne']
      ring
    linarith
  · have hle : (α - Real.pi) / (2 * Real.pi) ≤ (⌈(α - Real.pi) / (2 * Real.pi)⌉ : ℝ) :=
      Int.le_ceil _
    have hmul : ((α - Real.pi) / (2 * Real.pi)) * (2 * Real.pi) ≤
        (⌈(α - Real.pi) / (2 * Real.pi)⌉ : ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hle h2pi.le
    have hlhs : ((α - Real.pi) / (2 * Real.pi)) * (2 * Real.pi) = α - Real.pi := by
      field_simp [h2pi.ne']
    linarith

/-- Uniform bound $|\mathrm{wrap}(\alpha)| \le \pi$ for every $\alpha \in \mathbb{R}$. -/
theorem abs_wrapAngle_le_pi (α : ℝ) : |wrapAngle α| ≤ Real.pi := by
  have hmem := wrapAngle_mem_Ioc α
  exact abs_le.mpr ⟨hmem.1.le, hmem.2⟩

/-- `wrapAngle` fixes every angle already in $(-\pi, \pi]$. -/
theorem wrapAngle_eq_self {α : ℝ} (hα : α ∈ Set.Ioc (-Real.pi) Real.pi) :
    wrapAngle α = α := by
  have h2pi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  have hgt : (-1 : ℝ) < (α - Real.pi) / (2 * Real.pi) := by
    rw [lt_div_iff₀ h2pi]
    linarith [hα.1]
  have hle : (α - Real.pi) / (2 * Real.pi) ≤ 0 := by
    rw [div_le_iff₀ h2pi]
    linarith [hα.2]
  have hceil : (⌈(α - Real.pi) / (2 * Real.pi)⌉ : ℤ) = 0 := by
    rw [Int.ceil_eq_iff]
    exact ⟨by exact_mod_cast hgt, by exact_mod_cast hle⟩
  unfold wrapAngle
  rw [hceil]
  simp

end SpacecraftAttitude

/-! ### 2. Subsection 4.2: Fuel-Optimal Planar Orbit Transfer -/

section PlanarOrbitTransfer

/-- Lower control bound $[0, -\pi/3]^\top$ on $(s, \gamma)$ (lines 736–738). -/
def orbitControlMin : Fin 2 → ℝ
  | 0 => 0
  | 1 => -Real.pi / 3

theorem orbitControlMin_apply (j : Fin 2) :
    orbitControlMin j = match j with | 0 => 0 | 1 => -Real.pi / 3 := by
  fin_cases j <;> rfl

/-- Upper control bound $[1, \pi/3]^\top$ on $(s, \gamma)$ with $\bar{s} = 1$ (lines 736–761). -/
def orbitControlMax : Fin 2 → ℝ
  | 0 => 1
  | 1 => Real.pi / 3

theorem orbitControlMax_apply (j : Fin 2) :
    orbitControlMax j = match j with | 0 => 1 | 1 => Real.pi / 3 := by
  fin_cases j <;> rfl

/-- Circular initial orbit state $[1.08, 0, \sqrt{1 / 1.08}]^\top$ with $\mu = 1$
(lines 744–759). -/
def orbitInitialState : Fin 3 → ℝ
  | 0 => 1.08
  | 1 => 0
  | 2 => Real.sqrt (1 / 1.08)

/-- Target final radius $r(t_f) = 1.1$ (line 752). -/
def orbitTerminalRadius : ℝ := 1.1

/-- Target final radial velocity $u(t_f) = 0$ (line 753). -/
def orbitTerminalRadialVel : ℝ := 0

/-- Orbit-transfer final time $t_f = 6\pi$ (line 755). -/
def orbitFinalTime : ℝ := 6 * Real.pi

/-- Orbit-transfer time step $\Delta t = 2\pi / 10000$ (line 765). -/
def orbitDt : ℝ := 2 * Real.pi / 10000

/-- Orbit-transfer horizon $N = 10000$ steps (line 766). -/
def orbitHorizon : ℕ := 10000

/-- Planar polar orbital equations of motion
$\dot{r} = u$, $\dot{u} = \frac{v^2}{r} - \frac{\mu}{r^2} + s a \sin\gamma$,
$\dot{v} = -\frac{u v}{r} + s a \cos\gamma$ (lines 729–733). -/
def planarOrbitDynamics (μ a : ℝ) (x : Fin 3 → ℝ) (uc : Fin 2 → ℝ) : Fin 3 → ℝ
  | 0 => x 1
  | 1 => x 2 ^ 2 / x 0 - μ / x 0 ^ 2 + uc 0 * a * Real.sin (uc 1)
  | 2 => -(x 1 * x 2) / x 0 + uc 0 * a * Real.cos (uc 1)

/-- **Circular-orbit equilibrium.** For any $r_0 > 0$ and $\mu > 0$, the circular state
$[r_0, 0, \sqrt{\mu / r_0}]^\top$ with zero thrust $s = 0$ is an exact equilibrium of
`planarOrbitDynamics`. -/
theorem planarOrbitDynamics_circular_eq_zero {μ a r₀ γ : ℝ}
    (hr₀ : 0 < r₀) (hμ : 0 < μ) :
    planarOrbitDynamics μ a
      (fun i ↦ match i with | 0 => r₀ | 1 => 0 | 2 => Real.sqrt (μ / r₀))
      (fun j ↦ match j with | 0 => 0 | 1 => γ) = 0 := by
  ext i
  fin_cases i
  · simp [planarOrbitDynamics]
  · simp only [planarOrbitDynamics, Pi.zero_apply, zero_mul, add_zero]
    rw [Real.sq_sqrt (div_nonneg hμ.le hr₀.le)]
    field_simp [hr₀.ne']
    ring
  · simp [planarOrbitDynamics]

/-- Specific orbital energy $E(r, u, v) = \frac{1}{2}(u^2 + v^2) - \frac{\mu}{r}$. -/
def specificOrbitalEnergy (μ : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x 1 ^ 2 + x 2 ^ 2) - μ / x 0

/-- **Specific orbital energy balance.** Along any differentiable trajectory satisfying
`planarOrbitDynamics` with $r(t) \ne 0$,
$$\frac{d}{dt} E(\mathbf{x}(t)) = s(t) a \left(u(t)\sin\gamma(t) + v(t)\cos\gamma(t)\right).$$ -/
theorem hasDerivAt_specificOrbitalEnergy {μ a : ℝ} {x : ℝ → Fin 3 → ℝ} {uc : ℝ → Fin 2 → ℝ}
    {t : ℝ} (hr : x t 0 ≠ 0)
    (hx : ∀ i, HasDerivAt (fun s ↦ x s i) (planarOrbitDynamics μ a (x t) (uc t) i) t) :
    HasDerivAt (fun s ↦ specificOrbitalEnergy μ (x s))
      (uc t 0 * a * (x t 1 * Real.sin (uc t 1) + x t 2 * Real.cos (uc t 1))) t := by
  have hu2 : HasDerivAt (fun s ↦ x s 1 ^ 2)
      (2 * x t 1 * planarOrbitDynamics μ a (x t) (uc t) 1) t := by
    simpa using (hx 1).fun_pow 2
  have hv2 : HasDerivAt (fun s ↦ x s 2 ^ 2)
      (2 * x t 2 * planarOrbitDynamics μ a (x t) (uc t) 2) t := by
    simpa using (hx 2).fun_pow 2
  have hkin := (hu2.add hv2).const_mul (1 / 2 : ℝ)
  have hpot : HasDerivAt (fun s ↦ μ / x s 0)
      (μ * (-(planarOrbitDynamics μ a (x t) (uc t) 0 / x t 0 ^ 2))) t := by
    have hinv := ((hx 0).inv hr).const_mul μ
    convert hinv using 1
    · ext s; exact div_eq_mul_inv _ _
    · ring
  convert hkin.sub hpot using 1
  · ext s; simp [specificOrbitalEnergy, div_eq_mul_inv]
  · simp only [planarOrbitDynamics]
    field_simp [hr]
    ring

/-- Smoothed minimum-fuel thrust integrand $\ell_s(s) = \sqrt{s^2 + \alpha^2} - \alpha$
(line 773). -/
def smoothFuel1D (α s : ℝ) : ℝ :=
  Real.sqrt (s ^ 2 + α ^ 2) - α

theorem smoothFuel1D_def (α s : ℝ) : smoothFuel1D α s = Real.sqrt (s ^ 2 + α ^ 2) - α := rfl

@[simp, grind =]
theorem smoothFuel1D_zero (α : ℝ) (hα : 0 ≤ α) : smoothFuel1D α 0 = 0 := by
  unfold smoothFuel1D
  simp [Real.sqrt_sq hα]

theorem smoothFuel1D_nonneg (α s : ℝ) (hα : 0 ≤ α) : 0 ≤ smoothFuel1D α s := by
  unfold smoothFuel1D
  have h1 : α ≤ Real.sqrt (s ^ 2 + α ^ 2) := by
    calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα).symm
      _ ≤ Real.sqrt (s ^ 2 + α ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg s))
  linarith

theorem smoothFuel1D_neg (α s : ℝ) : smoothFuel1D α (-s) = smoothFuel1D α s := by
  unfold smoothFuel1D; ring_nf

/-- Exact first derivative $\ell_s'(s) = \frac{s}{\sqrt{s^2 + \alpha^2}}$ for $\alpha > 0$
(line 777). -/
theorem hasDerivAt_smoothFuel1D {α : ℝ} (hα : 0 < α) (s : ℝ) :
    HasDerivAt (smoothFuel1D α) (s / Real.sqrt (s ^ 2 + α ^ 2)) s := by
  have hpos : s ^ 2 + α ^ 2 ≠ 0 := by positivity
  have hinner : HasDerivAt (fun z : ℝ ↦ z ^ 2 + α ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_id s).fun_pow 2).add_const (α ^ 2)
  have hsqrt := (hinner.sqrt hpos).sub_const α
  convert hsqrt using 1
  · ext z; simp [smoothFuel1D, sub_eq_add_neg, add_comm]
  · field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < s ^ 2 + α ^ 2)]

/-- Exact second derivative $\ell_s''(s) = \frac{\alpha^2}{(s^2 + \alpha^2)^{3/2}}$ for $\alpha > 0$
(line 777). -/
theorem hasDerivAt_smoothFuel1D_deriv {α : ℝ} (hα : 0 < α) (s : ℝ) :
    HasDerivAt (fun z : ℝ ↦ z / Real.sqrt (z ^ 2 + α ^ 2))
      (α ^ 2 / Real.sqrt (s ^ 2 + α ^ 2) ^ 3) s := by
  have hpos : 0 < s ^ 2 + α ^ 2 := by positivity
  have hsq_ne : Real.sqrt (s ^ 2 + α ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hinner : HasDerivAt (fun z : ℝ ↦ z ^ 2 + α ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_id s).fun_pow 2).add_const (α ^ 2)
  have hsqrt := hinner.sqrt hpos.ne'
  have hdiv := (hasDerivAt_id s).fun_div hsqrt hsq_ne
  convert hdiv using 1
  · ext z; rfl
  · have hsq : Real.sqrt (s ^ 2 + α ^ 2) ^ 2 = s ^ 2 + α ^ 2 := Real.sq_sqrt hpos.le
    field_simp [hsq_ne]
    simp only [id_eq]
    calc α ^ 2 = (s ^ 2 + α ^ 2) - s * s := by ring
      _ = Real.sqrt (s ^ 2 + α ^ 2) ^ 2 - s * s := by rw [hsq]

/-- Strict positivity of the second derivative $\ell_s''(s) > 0$ everywhere on $\mathbb{R}$
when $\alpha > 0$. -/
theorem smoothFuel1D_secondDeriv_pos {α : ℝ} (hα : 0 < α) (s : ℝ) :
    0 < α ^ 2 / Real.sqrt (s ^ 2 + α ^ 2) ^ 3 := by
  have hpos : 0 < s ^ 2 + α ^ 2 := by positivity
  exact div_pos (sq_pos_of_pos hα) (pow_pos (Real.sqrt_pos.mpr hpos) 3)

/-- Strict convexity of the smoothed minimum-fuel integrand $\ell_s$ on $\mathbb{R}$ for every
$\alpha > 0$. -/
theorem strictConvexOn_smoothFuel1D {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ Set.univ (smoothFuel1D α) := by
  refine strictConvexOn_of_deriv2_pos' convex_univ ?_ fun s _ ↦ ?_
  · exact (((continuous_id : Continuous fun z : ℝ ↦ z).pow 2).add
      continuous_const).sqrt.sub continuous_const |>.continuousOn
  · have hd1 : deriv (smoothFuel1D α) = fun z ↦ z / Real.sqrt (z ^ 2 + α ^ 2) :=
      funext fun z ↦ (hasDerivAt_smoothFuel1D hα z).deriv
    rw [Function.iterate_succ_apply', Function.iterate_one, hd1,
      (hasDerivAt_smoothFuel1D_deriv hα s).deriv]
    exact smoothFuel1D_secondDeriv_pos hα s

/-- **Uniform $\alpha$-approximation to $|s|$ (line 777).** For every $\alpha \ge 0$ and
$s \in \mathbb{R}$,
$$0 \le |s| - \ell_s(s) \le \alpha.$$ -/
theorem abs_sub_smoothFuel1D_bounds {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    0 ≤ |s| - smoothFuel1D α s ∧ |s| - smoothFuel1D α s ≤ α := by
  unfold smoothFuel1D
  have hlow : |s| ≤ Real.sqrt (s ^ 2 + α ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg α))
  have hhigh : Real.sqrt (s ^ 2 + α ^ 2) ≤ |s| + α := by
    have hnonneg : 0 ≤ |s| + α := add_nonneg (abs_nonneg s) hα
    rw [← Real.sqrt_sq hnonneg]
    refine Real.sqrt_le_sqrt ?_
    have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
    nlinarith [abs_nonneg s]
  exact ⟨by linarith, by linarith⟩

/-- Discrete planar orbit-transfer objective with terminal radius and radial-velocity penalties
$$J_h = \Delta t \sum_{k=0}^{N-1}\left(\sqrt{s_k^2 + \alpha^2} - \alpha +
\frac{1}{2}\rho_\gamma \gamma_k^2\right) + \frac{\rho_r}{2}(r_N - 1.1)^2 +
\frac{\rho_u}{2} u_N^2$$ (`\eqref{eq:orbit_penalty_cost}`). -/
def orbitDiscreteCost (α dt ρ_r ρ_u ρ_γ : ℝ)
    (x : ℕ → Fin 3 → ℝ) (uc : ℕ → Fin 2 → ℝ) (N : ℕ) : ℝ :=
  dt * ∑ k ∈ Finset.range N, (smoothFuel1D α (uc k 0) + (1 / 2 : ℝ) * ρ_γ * uc k 1 ^ 2) +
    (ρ_r / 2) * (x N 0 - orbitTerminalRadius) ^ 2 +
    (ρ_u / 2) * x N 1 ^ 2

/-- Non-negativity of `orbitDiscreteCost` for non-negative smoothing and penalty weights. -/
theorem orbitDiscreteCost_nonneg {α dt ρ_r ρ_u ρ_γ : ℝ}
    (hα : 0 ≤ α) (hdt : 0 ≤ dt) (hρr : 0 ≤ ρ_r) (hρu : 0 ≤ ρ_u) (hργ : 0 ≤ ρ_γ)
    (x : ℕ → Fin 3 → ℝ) (uc : ℕ → Fin 2 → ℝ) (N : ℕ) :
    0 ≤ orbitDiscreteCost α dt ρ_r ρ_u ρ_γ x uc N := by
  unfold orbitDiscreteCost
  have hsum : 0 ≤ ∑ k ∈ Finset.range N,
      (smoothFuel1D α (uc k 0) + (1 / 2 : ℝ) * ρ_γ * uc k 1 ^ 2) :=
    Finset.sum_nonneg fun k _ ↦
      add_nonneg (smoothFuel1D_nonneg α _ hα)
        (mul_nonneg (mul_nonneg (by norm_num) hργ) (sq_nonneg _))
  exact add_nonneg
    (add_nonneg (mul_nonneg hdt hsum) (mul_nonneg (div_nonneg hρr (by norm_num)) (sq_nonneg _)))
    (mul_nonneg (div_nonneg hρu (by norm_num)) (sq_nonneg _))

/-- Projected perturbed orbit-transfer control $\Pi_{\mathcal{U}}(s_k + \delta s_k,
\gamma_k + \delta\gamma_k)$ (lines 848–864). -/
def projectedOrbitControlPerturbation (uc δuc : Fin 2 → ℝ) : Fin 2 → ℝ :=
  boxProject orbitControlMin orbitControlMax (uc + δuc)

/-- Admissibility of `projectedOrbitControlPerturbation` in $[0, 1] \times [-\pi/3, \pi/3]$. -/
theorem projectedOrbitControlPerturbation_mem_boxSet (uc δuc : Fin 2 → ℝ) :
    projectedOrbitControlPerturbation uc δuc ∈ boxSet orbitControlMin orbitControlMax := by
  intro j
  simp only [projectedOrbitControlPerturbation, boxProject_apply]
  refine ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
  fin_cases j
  · simp [orbitControlMin, orbitControlMax]
  · simp only [orbitControlMin, orbitControlMax]
    linarith [Real.pi_pos]

end PlanarOrbitTransfer

end Papers.arxiv_2609_32075
