module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Studt, Georg Schildbach, "Provably Safe
   Decentralized Contingency MPC under State-Only Information and Limited Sensing for Nonlinear
   Multi-agent Systems", arXiv:2608.30874, https://arxiv.org/abs/2608.30874. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_30874.Geometry
public import Papers.arxiv_2608_30874.Model

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Nonlinear Kinematic Bicycle Model, RK4 Discretization, and Stopping-Distance Safe Sets

This module formalizes the autonomous-driving vehicle model, classical fourth-order Runge--Kutta
(RK4) discretization, stopping-distance safe-set generator, steering-independent continuous-time
displacement bound, and explicit moving-vehicle feasible contingency MPC braking plan in Lean with
standard axioms.

Each vehicle has four-dimensional state $x = [p_x, p_y, \psi, v]^\top \in \mathbb{R}^4$ (planar
Cartesian position, heading angle, and longitudinal speed) and two-dimensional control input
$u = [a, \delta]^\top \in \mathbb{R}^2$ (longitudinal acceleration and steering angle), governed in
continuous time by the nonlinear kinematic bicycle ordinary differential equation and discretized
with sampling period $T_s = 0.2\,\mathrm{s}$ via classical RK4. Because Euclidean displacement over
$[0, T]$ never exceeds traveled arc length $\int_0^T v(t)\,\mathrm{d}t$ regardless of steering, the
closed-ball stopping-distance safe-set generator $\mathcal{B}(p_i, R_i(v_i))$ encloses complete
emergency braking maneuvers after any shared first input and satisfies the uniform spatial radius
bound $R_{\max} = 3.25\,\mathrm{m}$ corresponding to finite sensing range
$R_{\mathrm{sense}} = 2 R_{\max} = 6.5\,\mathrm{m}$.

## Main declarations

- **Coordinate helpers, kinematic bicycle ODE, and RK4 discretization**:
  - `Papers.arxiv_2608_30874.vec2`, `Papers.arxiv_2608_30874.vec4`,
    `Papers.arxiv_2608_30874.bicyclePosMap`, `Papers.arxiv_2608_30874.bicyclePosEmbed`.
  - `Papers.arxiv_2608_30874.kinematicBicycleODE`, `Papers.arxiv_2608_30874.rk4Step`,
    `Papers.arxiv_2608_30874.kinematicBicycleRK4`.
  - `Papers.arxiv_2608_30874.bicycleStateSet`, `Papers.arxiv_2608_30874.bicycleInputSet`,
    `Papers.arxiv_2608_30874.cos_pos_of_mem_bicycleInputSet`,
    `Papers.arxiv_2608_30874.kinematicBicycleAgent`.
  - `Papers.arxiv_2608_30874.kinematicBicycleODE_add_posEmbed`,
    `Papers.arxiv_2608_30874.kinematicBicycleRK4_add_posEmbed`,
    `Papers.arxiv_2608_30874.hasPositionInvariance_kinematicBicycleAgent`.
  - `Papers.arxiv_2608_30874.isAdmissibleEquilibrium_kinematicBicycleAgent_zero_vel`,
    `Papers.arxiv_2608_30874.hasAdmissibleRef_kinematicBicycleAgent`,
    `Papers.arxiv_2608_30874.kinematicBicycleRK4_zero_steer`.
- **Stopping-distance safe-set generator and continuous path-length bound**:
  - `Papers.arxiv_2608_30874.bicycleNextMaxVel`,
    `Papers.arxiv_2608_30874.bicycleStoppingRadius`,
    `Papers.arxiv_2608_30874.bicycleClampedSpeed`,
    `Papers.arxiv_2608_30874.bicycleSafeRadius`.
  - `Papers.arxiv_2608_30874.bicycleSafeSetGenerator`,
    `Papers.arxiv_2608_30874.hasRadiusBound_bicycleSafeSetGenerator`.
  - `Papers.arxiv_2608_30874.bicycleStoppingRadius_vmax`,
    `Papers.arxiv_2608_30874.bicycleSensingRange`,
    `Papers.arxiv_2608_30874.bicycleSensingRange_eq_two_mul_rmax`,
    `Papers.arxiv_2608_30874.bicycleContingencyHorizon_eq`,
    `Papers.arxiv_2608_30874.bicycleCollisionThreshold_eq`.
  - `Papers.arxiv_2608_30874.norm_kinematicBicycle_displacement_le_integral_speed`.
- **Explicit moving-vehicle feasible contingency MPC braking plan**:
  - `Papers.arxiv_2608_30874.bicycleCosts`,
    `Papers.arxiv_2608_30874.movingBicycleInit`,
    `Papers.arxiv_2608_30874.movingBicycleContingencyPlan`,
    `Papers.arxiv_2608_30874.movingBicycleMPCPlan`,
    `Papers.arxiv_2608_30874.isFeasibleLocalMPC_movingBicycleMPCPlan`.

## Source correspondence

In `root.tex`, Section VI:
- Section VI.A, lines 1033–1057: continuous-time kinematic bicycle
  model, classical fourth-order Runge--Kutta discretization with $l = 1\,\mathrm{m}$ and
  $T_s = 0.2\,\mathrm{s}$, physical body disc radius $r_{\mathrm{agent}} = 0.4\,\mathrm{m}$,
  workspace $[-10, 10]^2$, speed bounds $[0, 3]\,\mathrm{m/s}$, acceleration bounds
  $[-2, 1]\,\mathrm{m/s^2}$, and steering bound $|\delta| \le 28^\circ$.
- Section VI.A, lines 1061–1113: one-step maximum speed $v_i^+(t)$, stopping-distance safe
  radius $R_i(t)$, steering-independent Euclidean displacement bound, closed-ball generator
  $\mathcal{B}(p_i(t), R_i(t))$, maximum radius $R_{\max} = 3.25\,\mathrm{m}$, sensing range
  $R_{\mathrm{sense}} = 2 R_{\max} = 6.5\,\mathrm{m}$, nominal horizon $N_n = 10$, and contingency
  horizon $N_c = 9$.
- Section VI.B, lines 1132–1144: collision clearance threshold
  $d_{\mathrm{col}} = 2 r_{\mathrm{agent}} = 0.8\,\mathrm{m} < 1.026\,\mathrm{m}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_30874

/-! ### Euclidean Coordinate Constructors and Planar Position Operators -/

/-- Two-dimensional Euclidean vector `[x, y]^\top` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `vec2`. -/
theorem vec2_def (x y : ℝ) : vec2 x y = WithLp.toLp 2 ![x, y] := by rfl

/-- First coordinate of `vec2 x y`. -/
@[simp, grind =]
lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := by rfl

/-- Second coordinate of `vec2 x y`. -/
@[simp, grind =]
lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := by rfl

/-- `vec2 0 0` is the zero vector in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
lemma vec2_zero_zero : vec2 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise addition of `vec2` vectors. -/
lemma vec2_add (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise subtraction of `vec2` vectors. -/
lemma vec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

/-- Scalar multiplication of a `vec2` vector. -/
lemma vec2_smul (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) := by
  ext i
  fin_cases i <;> rfl

/-- Decomposition of `vec2 x y` along the standard basis vectors `vec2 1 0` and `vec2 0 1`. -/
lemma vec2_eq_smul_add_smul (x y : ℝ) :
    vec2 x y = x • vec2 1 0 + y • vec2 0 1 := by
  rw [vec2_smul, vec2_smul, vec2_add, mul_one, mul_zero, mul_zero, mul_one, add_zero, zero_add]

/-- Squared Euclidean norm `‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2`. -/
theorem norm_sq_vec2 (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, vec2_zero, vec2_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]

/-- Euclidean norm of a planar velocity or displacement vector `vec2 (d * cos ψ) (d * sin ψ)`
equals `|d|` independently of the heading angle `ψ`. -/
theorem norm_vec2_mul_cos_sin (d ψ : ℝ) :
    ‖vec2 (d * Real.cos ψ) (d * Real.sin ψ)‖ = |d| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg d)).mp ?_
  calc
    ‖vec2 (d * Real.cos ψ) (d * Real.sin ψ)‖ ^ 2
        = (d * Real.cos ψ) ^ 2 + (d * Real.sin ψ) ^ 2 := norm_sq_vec2 _ _
    _ = d ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
    _ = d ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = |d| ^ 2 := by rw [mul_one, sq_abs]

/-- Four-dimensional Euclidean state vector `[px, py, ψ, v]^\top` in `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def vec4 (px py ψ v : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![px, py, ψ, v]

/-- Definitional unfolding of `vec4`. -/
theorem vec4_def (px py ψ v : ℝ) : vec4 px py ψ v = WithLp.toLp 2 ![px, py, ψ, v] := by rfl

/-- First coordinate `px` of `vec4 px py ψ v`. -/
@[simp, grind =]
lemma vec4_zero (px py ψ v : ℝ) : vec4 px py ψ v 0 = px := by rfl

/-- Second coordinate `py` of `vec4 px py ψ v`. -/
@[simp, grind =]
lemma vec4_one (px py ψ v : ℝ) : vec4 px py ψ v 1 = py := by rfl

/-- Third coordinate `ψ` of `vec4 px py ψ v`. -/
@[simp, grind =]
lemma vec4_two (px py ψ v : ℝ) : vec4 px py ψ v 2 = ψ := by rfl

/-- Fourth coordinate `v` of `vec4 px py ψ v`. -/
@[simp, grind =]
lemma vec4_three (px py ψ v : ℝ) : vec4 px py ψ v 3 = v := by rfl

/-- `vec4 0 0 0 0` is the zero vector in `EuclideanSpace ℝ (Fin 4)`. -/
@[simp, grind =]
lemma vec4_zero_all : vec4 0 0 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise addition of `vec4` vectors. -/
lemma vec4_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    vec4 a₁ b₁ c₁ d₁ + vec4 a₂ b₂ c₂ d₂ = vec4 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i
  fin_cases i <;> rfl

/-- Scalar multiplication of a `vec4` vector. -/
lemma vec4_smul (s a b c d : ℝ) :
    s • vec4 a b c d = vec4 (s * a) (s * b) (s * c) (s * d) := by
  ext i
  fin_cases i <;> rfl

/-- Linear planar position readout operator extracting `[x_0, x_1]^\top` from a 4D vehicle state. -/
noncomputable def bicyclePosMap : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := vec2 (x 0) (x 1)
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- Evaluation formula for `bicyclePosMap`. -/
@[simp, grind =]
lemma bicyclePosMap_apply (x : EuclideanSpace ℝ (Fin 4)) :
    bicyclePosMap x = vec2 (x 0) (x 1) := by rfl

/-- Position readout of `vec4 px py ψ v` is `vec2 px py`. -/
lemma bicyclePosMap_vec4 (px py ψ v : ℝ) :
    bicyclePosMap (vec4 px py ψ v) = vec2 px py := by rfl

/-- Linear position-shift embedding `δ ↦ [δ_0, δ_1, 0, 0]^\top` from `ℝ^2` into `ℝ^4`. -/
noncomputable def bicyclePosEmbed : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun δ := vec4 (δ 0) (δ 1) 0 0
  map_add' δ₁ δ₂ := by ext i; fin_cases i <;> simp
  map_smul' c δ := by ext i; fin_cases i <;> simp

/-- Evaluation formula for `bicyclePosEmbed`. -/
@[simp, grind =]
lemma bicyclePosEmbed_apply (δ : EuclideanSpace ℝ (Fin 2)) :
    bicyclePosEmbed δ = vec4 (δ 0) (δ 1) 0 0 := by rfl

/-- `bicyclePosEmbed` is a right inverse of `bicyclePosMap`. -/
theorem bicyclePosMap_bicyclePosEmbed (δ : EuclideanSpace ℝ (Fin 2)) :
    bicyclePosMap (bicyclePosEmbed δ) = δ := by
  ext i
  fin_cases i <;> simp

/-! ### Continuous-Time Kinematic Bicycle ODE and Classical RK4 Discretization -/

/-- Continuous-time nonlinear kinematic bicycle vector field
`[v cos ψ, v sin ψ, (v / wheelbase) tan δ, a]^\top` for state `x = [px, py, ψ, v]^\top` and control
`u = [a, δ]^\top`. -/
noncomputable def kinematicBicycleODE (wheelbase : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  vec4 (x 3 * Real.cos (x 2)) (x 3 * Real.sin (x 2))
    ((x 3 / wheelbase) * Real.tan (u 1)) (u 0)

/-- Definitional unfolding of `kinematicBicycleODE`. -/
theorem kinematicBicycleODE_def (wheelbase : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 2)) :
    kinematicBicycleODE wheelbase x u =
      vec4 (x 3 * Real.cos (x 2)) (x 3 * Real.sin (x 2))
        ((x 3 / wheelbase) * Real.tan (u 1)) (u 0) := by rfl

/-- Classical fourth-order Runge--Kutta one-step integrator for an autonomous controlled vector
field `F` under constant zero-order-hold input `u` over sampling period `Ts`. -/
noncomputable def rk4Step {d m : ℕ} (Ts : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin d) :=
  let k₁ := F x u
  let k₂ := F (x + (Ts / 2) • k₁) u
  let k₃ := F (x + (Ts / 2) • k₂) u
  let k₄ := F (x + Ts • k₃) u
  x + (Ts / 6) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄)

/-- Definitional unfolding of `rk4Step`. -/
theorem rk4Step_def {d m : ℕ} (Ts : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin m)) :
    rk4Step Ts F x u =
      let k₁ := F x u
      let k₂ := F (x + (Ts / 2) • k₁) u
      let k₃ := F (x + (Ts / 2) • k₂) u
      let k₄ := F (x + Ts • k₃) u
      x + (Ts / 6) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄) := by rfl

/-- Any continuous-time equilibrium `F x u = 0` is an exact fixed point of `rk4Step Ts F`. -/
theorem rk4Step_of_eq_zero {d m : ℕ} (Ts : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin m)} (h0 : F x u = 0) :
    rk4Step Ts F x u = x := by
  simp [rk4Step, h0]

/-- Classical fourth-order Runge--Kutta discretization of `kinematicBicycleODE wheelbase` with
sampling time `Ts`. -/
noncomputable def kinematicBicycleRK4 (wheelbase Ts : ℝ) :
    EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
  rk4Step Ts (kinematicBicycleODE wheelbase)

/-- Definitional unfolding of `kinematicBicycleRK4`. -/
theorem kinematicBicycleRK4_def (wheelbase Ts : ℝ) :
    kinematicBicycleRK4 wheelbase Ts = rk4Step Ts (kinematicBicycleODE wheelbase) := by rfl

@[simp, grind =]
lemma kinematicBicycleRK4_apply (wheelbase Ts : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 2)) :
    kinematicBicycleRK4 wheelbase Ts x u = rk4Step Ts (kinematicBicycleODE wheelbase) x u := by
  rfl

/-! ### Simulation Parameters, Constraint Sets, and Agent Construction -/

/-- Vehicle wheelbase `l = 1` m. -/
def bicycleWheelbase : ℝ := 1

/-- Discrete-time RK4 sampling period `Ts = 1 / 5` s (`0.2` s). -/
noncomputable def bicycleSamplingTime : ℝ := 1 / 5

/-- Physical collision-avoidance disc radius `r_agent = 2 / 5` m (`0.4` m). -/
noncomputable def bicycleBodyRadius : ℝ := 2 / 5

/-- Maximum longitudinal speed `v_max = 3` m/s. -/
def bicycleVMax : ℝ := 3

/-- Minimum longitudinal acceleration (maximum braking deceleration) `a_min = -2` m/s². -/
def bicycleAMin : ℝ := -2

/-- Maximum longitudinal acceleration `a_max = 1` m/s². -/
def bicycleAMax : ℝ := 1

/-- Maximum steering angle magnitude `28 * π / 180` rad (`28°`). -/
noncomputable def bicycleMaxSteerRad : ℝ := 28 * Real.pi / 180

/-- Half-width `10` m of the planar `[-10, 10] × [-10, 10]` (`20 × 20` m²) workspace. -/
def bicycleWorkspaceHalfWidth : ℝ := 10

/-- Admissible state constraint set restricting planar position to `[-10, 10]²` and longitudinal
speed to `[0, bicycleVMax]`. -/
def bicycleStateSet : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | |x 0| ≤ 10 ∧ |x 1| ≤ 10 ∧ 0 ≤ x 3 ∧ x 3 ≤ bicycleVMax}

/-- Membership characterization for `bicycleStateSet`. -/
@[simp, grind =]
lemma mem_bicycleStateSet_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ bicycleStateSet ↔ |x 0| ≤ 10 ∧ |x 1| ≤ 10 ∧ 0 ≤ x 3 ∧ x 3 ≤ bicycleVMax := by rfl

/-- Admissible control input set restricting longitudinal acceleration to
`[bicycleAMin, bicycleAMax]` and steering angle magnitude to `bicycleMaxSteerRad`. -/
def bicycleInputSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | bicycleAMin ≤ u 0 ∧ u 0 ≤ bicycleAMax ∧ |u 1| ≤ bicycleMaxSteerRad}

/-- Membership characterization for `bicycleInputSet`. -/
@[simp, grind =]
lemma mem_bicycleInputSet_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ bicycleInputSet ↔
      bicycleAMin ≤ u 0 ∧ u 0 ≤ bicycleAMax ∧ |u 1| ≤ bicycleMaxSteerRad := by rfl

/-- Strict bound `bicycleMaxSteerRad < π / 2` (`28° < 90°`). -/
theorem bicycleMaxSteerRad_lt_pi_div_two : bicycleMaxSteerRad < Real.pi / 2 := by
  dsimp [bicycleMaxSteerRad]
  linarith [Real.pi_pos]

/-- Nonnegativity of `bicycleMaxSteerRad`. -/
theorem bicycleMaxSteerRad_nonneg : 0 ≤ bicycleMaxSteerRad := by
  dsimp [bicycleMaxSteerRad]
  linarith [Real.pi_pos]

/-- Every admissible steering command `u ∈ bicycleInputSet` lies strictly inside `(-π / 2, π / 2)`
and therefore has strictly positive cosine `0 < Real.cos (u 1)`, ensuring `Real.tan (u 1)` is smooth
and free of division-by-zero singularities throughout `bicycleInputSet`. -/
theorem cos_pos_of_mem_bicycleInputSet {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ bicycleInputSet) : 0 < Real.cos (u 1) := by
  have hsteer : |u 1| ≤ bicycleMaxSteerRad := hu.2.2
  have habs := abs_le.mp hsteer
  have hlt := bicycleMaxSteerRad_lt_pi_div_two
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- Discrete-time nonlinear vehicle agent built from `kinematicBicycleRK4` with wheelbase `1` m,
sampling time `0.2` s, body radius `0.4` m, and state/input sets `bicycleStateSet` and
`bicycleInputSet`. -/
noncomputable def kinematicBicycleAgent (refState : EuclideanSpace ℝ (Fin 4)) :
    DiscreteAgent 2 4 2 where
  dynamics := kinematicBicycleRK4 bicycleWheelbase bicycleSamplingTime
  posMap := bicyclePosMap
  stateSet := bicycleStateSet
  inputSet := bicycleInputSet
  bodyRadius := bicycleBodyRadius
  bodyRadius_pos := by norm_num [bicycleBodyRadius]
  refState := refState

@[simp, grind =]
lemma kinematicBicycleAgent_dynamics (refState : EuclideanSpace ℝ (Fin 4)) :
    (kinematicBicycleAgent refState).dynamics =
      kinematicBicycleRK4 bicycleWheelbase bicycleSamplingTime := by rfl

@[simp, grind =]
lemma kinematicBicycleAgent_posMap (refState : EuclideanSpace ℝ (Fin 4)) :
    (kinematicBicycleAgent refState).posMap = bicyclePosMap := by rfl

@[simp, grind =]
lemma kinematicBicycleAgent_stateSet (refState : EuclideanSpace ℝ (Fin 4)) :
    (kinematicBicycleAgent refState).stateSet = bicycleStateSet := by rfl

@[simp, grind =]
lemma kinematicBicycleAgent_inputSet (refState : EuclideanSpace ℝ (Fin 4)) :
    (kinematicBicycleAgent refState).inputSet = bicycleInputSet := by rfl

@[simp, grind =]
lemma kinematicBicycleAgent_bodyRadius (refState : EuclideanSpace ℝ (Fin 4)) :
    (kinematicBicycleAgent refState).bodyRadius = bicycleBodyRadius := by rfl

@[simp, grind =]
lemma kinematicBicycleAgent_refState (refState : EuclideanSpace ℝ (Fin 4)) :
    (kinematicBicycleAgent refState).refState = refState := by rfl

/-! ### Position Invariance, Stationary Equilibria, and Zero-Steer Exact RK4 Integration -/

/-- The kinematic bicycle vector field depends only on heading, speed, and control input, so it is
invariant under arbitrary planar position shifts `bicyclePosEmbed δ`. -/
theorem kinematicBicycleODE_add_posEmbed (l : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (δ : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) :
    kinematicBicycleODE l (x + bicyclePosEmbed δ) u = kinematicBicycleODE l x u := by
  have h2 : (x + bicyclePosEmbed δ) 2 = x 2 := by simp
  have h3 : (x + bicyclePosEmbed δ) 3 = x 3 := by simp
  simp only [kinematicBicycleODE_def, h2, h3]

/-- Shifting the state by `bicyclePosEmbed δ` shifts `kinematicBicycleRK4` by
`bicyclePosEmbed δ`. -/
theorem kinematicBicycleRK4_add_posEmbed (l Ts : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (δ : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) :
    kinematicBicycleRK4 l Ts (x + bicyclePosEmbed δ) u =
      kinematicBicycleRK4 l Ts x u + bicyclePosEmbed δ := by
  simp only [kinematicBicycleRK4_apply, rk4Step_def]
  have hk₁ : kinematicBicycleODE l (x + bicyclePosEmbed δ) u = kinematicBicycleODE l x u :=
    kinematicBicycleODE_add_posEmbed l x δ u
  rw [hk₁]
  set k₁ := kinematicBicycleODE l x u
  have hshift₁ : x + bicyclePosEmbed δ + (Ts / 2) • k₁ = (x + (Ts / 2) • k₁) + bicyclePosEmbed δ :=
    add_right_comm x (bicyclePosEmbed δ) ((Ts / 2) • k₁)
  rw [hshift₁, kinematicBicycleODE_add_posEmbed]
  set k₂ := kinematicBicycleODE l (x + (Ts / 2) • k₁) u
  have hshift₂ : x + bicyclePosEmbed δ + (Ts / 2) • k₂ = (x + (Ts / 2) • k₂) + bicyclePosEmbed δ :=
    add_right_comm x (bicyclePosEmbed δ) ((Ts / 2) • k₂)
  rw [hshift₂, kinematicBicycleODE_add_posEmbed]
  set k₃ := kinematicBicycleODE l (x + (Ts / 2) • k₂) u
  have hshift₃ : x + bicyclePosEmbed δ + Ts • k₃ = (x + Ts • k₃) + bicyclePosEmbed δ :=
    add_right_comm x (bicyclePosEmbed δ) (Ts • k₃)
  rw [hshift₃, kinematicBicycleODE_add_posEmbed]
  exact add_right_comm x (bicyclePosEmbed δ) _

/-- `kinematicBicycleAgent refState` satisfies `DiscreteAgent.HasPositionInvariance` for every
reference state `refState`. -/
theorem hasPositionInvariance_kinematicBicycleAgent (refState : EuclideanSpace ℝ (Fin 4)) :
    (kinematicBicycleAgent refState).HasPositionInvariance := by
  rw [DiscreteAgent.hasPositionInvariance_iff]
  refine ⟨bicyclePosEmbed, bicyclePosMap_bicyclePosEmbed, fun x _ u _ δ ↦ ?_⟩
  exact kinematicBicycleRK4_add_posEmbed bicycleWheelbase bicycleSamplingTime x δ u

/-- At zero speed and zero input, `kinematicBicycleODE` vanishes identically for any position and
heading. -/
theorem kinematicBicycleODE_zero_vel_zero_input (l px py ψ : ℝ) :
    kinematicBicycleODE l (vec4 px py ψ 0) (vec2 0 0) = 0 := by
  simp [kinematicBicycleODE_def]

/-- Any zero-velocity state `vec4 px py ψ 0` is a fixed point of `kinematicBicycleRK4` under zero
control `vec2 0 0`. -/
theorem kinematicBicycleRK4_zero_vel_zero_input (l Ts px py ψ : ℝ) :
    kinematicBicycleRK4 l Ts (vec4 px py ψ 0) (vec2 0 0) = vec4 px py ψ 0 :=
  rk4Step_of_eq_zero Ts (kinematicBicycleODE l) (kinematicBicycleODE_zero_vel_zero_input l px py ψ)

/-- Zero control `vec2 0 0` belongs to `bicycleInputSet`. -/
theorem vec2_zero_mem_bicycleInputSet : vec2 0 0 ∈ bicycleInputSet := by
  rw [mem_bicycleInputSet_iff]
  refine ⟨by norm_num [bicycleAMin], by norm_num [bicycleAMax], ?_⟩
  simpa using bicycleMaxSteerRad_nonneg

/-- Every stationary state `vec4 px py ψ 0` inside the `[-10, 10]²` workspace paired with zero
control `vec2 0 0` is an admissible equilibrium of `kinematicBicycleAgent refState`. -/
theorem isAdmissibleEquilibrium_kinematicBicycleAgent_zero_vel
    (refState : EuclideanSpace ℝ (Fin 4)) {px py : ℝ} (hpx : |px| ≤ 10) (hpy : |py| ≤ 10)
    (ψ : ℝ) :
    (kinematicBicycleAgent refState).IsAdmissibleEquilibrium (vec4 px py ψ 0) (vec2 0 0) := by
  rw [DiscreteAgent.isAdmissibleEquilibrium_iff]
  refine ⟨?_, vec2_zero_mem_bicycleInputSet, ?_⟩
  · rw [kinematicBicycleAgent_stateSet, mem_bicycleStateSet_iff]
    exact ⟨hpx, hpy, le_rfl, by norm_num [bicycleVMax]⟩
  · exact kinematicBicycleRK4_zero_vel_zero_input bicycleWheelbase bicycleSamplingTime px py ψ

/-- Whenever the reference state is a stationary configuration `vec4 px py ψ 0` inside `[-10, 10]²`,
`kinematicBicycleAgent` satisfies `DiscreteAgent.HasAdmissibleRef`. -/
theorem hasAdmissibleRef_kinematicBicycleAgent {px py : ℝ} (hpx : |px| ≤ 10) (hpy : |py| ≤ 10)
    (ψ : ℝ) :
    (kinematicBicycleAgent (vec4 px py ψ 0)).HasAdmissibleRef := by
  rw [DiscreteAgent.hasAdmissibleRef_iff]
  exact ⟨vec2 0 0,
    (DiscreteAgent.isAdmissibleEquilibrium_iff _ _ _).mp
      (isAdmissibleEquilibrium_kinematicBicycleAgent_zero_vel (vec4 px py ψ 0) hpx hpy ψ)⟩

/-- Exact closed-form RK4 integration for zero steering angle (`δ = 0`): under constant acceleration
`a` and zero steering, all four RK4 stages preserve heading `ψ` and integrate longitudinal
kinematics exactly to `px + (v * Ts + a * Ts ^ 2 / 2) * cos ψ`,
`py + (v * Ts + a * Ts ^ 2 / 2) * sin ψ`, heading `ψ`, and speed `v + a * Ts`. -/
theorem kinematicBicycleRK4_zero_steer (l Ts px py ψ v a : ℝ) :
    kinematicBicycleRK4 l Ts (vec4 px py ψ v) (vec2 a 0) =
      vec4 (px + (v * Ts + a * Ts ^ 2 / 2) * Real.cos ψ)
        (py + (v * Ts + a * Ts ^ 2 / 2) * Real.sin ψ)
        ψ (v + a * Ts) := by
  have hode : ∀ x₀ y₀ w : ℝ,
      kinematicBicycleODE l (vec4 x₀ y₀ ψ w) (vec2 a 0) =
        vec4 (w * Real.cos ψ) (w * Real.sin ψ) 0 a := fun x₀ y₀ w ↦ by
    simp [kinematicBicycleODE_def]
  have hstep : ∀ s x₀ y₀ w w' : ℝ,
      vec4 x₀ y₀ ψ w + s • vec4 (w' * Real.cos ψ) (w' * Real.sin ψ) 0 a =
        vec4 (x₀ + s * (w' * Real.cos ψ)) (y₀ + s * (w' * Real.sin ψ)) ψ (w + s * a) :=
    fun s x₀ y₀ w w' ↦ by rw [vec4_smul, vec4_add]; simp
  rw [kinematicBicycleRK4_apply, rk4Step_def]
  dsimp only
  rw [hode, hstep, hode, hstep, hode, hstep, hode]
  ext i
  fin_cases i <;> simp <;> ring

/-! ### Stopping-Distance Safe-Set Generator and Continuous Path-Length Bound -/

/-- Largest longitudinal velocity `min (v + a_max * Ts) v_max` attainable after one sampling period
from speed `v`. -/
noncomputable def bicycleNextMaxVel (v : ℝ) : ℝ :=
  min (v + bicycleAMax * bicycleSamplingTime) bicycleVMax

/-- Definitional unfolding of `bicycleNextMaxVel`. -/
theorem bicycleNextMaxVel_def (v : ℝ) :
    bicycleNextMaxVel v = min (v + bicycleAMax * bicycleSamplingTime) bicycleVMax := by rfl

/-- Stopping-distance safe-set radius combining the physical vehicle body radius, one-step maximum
acceleration displacement, and full constant-deceleration braking distance. -/
noncomputable def bicycleStoppingRadius (v : ℝ) : ℝ :=
  bicycleBodyRadius + (v + bicycleNextMaxVel v) / 2 * bicycleSamplingTime +
    (bicycleNextMaxVel v) ^ 2 / (2 * |bicycleAMin|)

/-- Definitional unfolding of `bicycleStoppingRadius`. -/
theorem bicycleStoppingRadius_def (v : ℝ) :
    bicycleStoppingRadius v =
      bicycleBodyRadius + (v + bicycleNextMaxVel v) / 2 * bicycleSamplingTime +
        (bicycleNextMaxVel v) ^ 2 / (2 * |bicycleAMin|) := by rfl

/-- Longitudinal speed `x 3` clamped to the admissible interval `[0, bicycleVMax]`. -/
def bicycleClampedSpeed (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  max 0 (min bicycleVMax (x 3))

/-- Definitional unfolding of `bicycleClampedSpeed`. -/
theorem bicycleClampedSpeed_def (x : EuclideanSpace ℝ (Fin 4)) :
    bicycleClampedSpeed x = max 0 (min bicycleVMax (x 3)) := by rfl

/-- State-dependent safe-set radius `bicycleStoppingRadius (bicycleClampedSpeed x)` defined on all
of `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def bicycleSafeRadius (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  bicycleStoppingRadius (bicycleClampedSpeed x)

/-- Definitional unfolding of `bicycleSafeRadius`. -/
theorem bicycleSafeRadius_def (x : EuclideanSpace ℝ (Fin 4)) :
    bicycleSafeRadius x = bicycleStoppingRadius (bicycleClampedSpeed x) := by rfl

/-- `bicycleClampedSpeed x` is nonnegative for every `x`. -/
theorem bicycleClampedSpeed_nonneg (x : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ bicycleClampedSpeed x :=
  le_max_left 0 _

/-- `bicycleClampedSpeed x` is bounded above by `bicycleVMax` for every `x`. -/
theorem bicycleClampedSpeed_le_vmax (x : EuclideanSpace ℝ (Fin 4)) :
    bicycleClampedSpeed x ≤ bicycleVMax :=
  max_le (by norm_num [bicycleVMax]) (min_le_left _ _)

/-- On `bicycleStateSet`, `bicycleClampedSpeed x` coincides with `x 3`. -/
theorem bicycleClampedSpeed_eq_of_mem_bicycleStateSet {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ bicycleStateSet) :
    bicycleClampedSpeed x = x 3 := by
  rw [bicycleClampedSpeed_def, min_eq_right hx.2.2.2, max_eq_right hx.2.2.1]

/-- On `bicycleStateSet`, `bicycleSafeRadius x` equals `bicycleStoppingRadius (x 3)`. -/
theorem bicycleSafeRadius_eq_of_mem_bicycleStateSet {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ bicycleStateSet) :
    bicycleSafeRadius x = bicycleStoppingRadius (x 3) := by
  rw [bicycleSafeRadius_def, bicycleClampedSpeed_eq_of_mem_bicycleStateSet hx]

/-- `bicycleNextMaxVel` is monotone on `ℝ`. -/
theorem monotone_bicycleNextMaxVel : Monotone bicycleNextMaxVel := by
  intro v₁ v₂ hv
  exact min_le_min_right bicycleVMax (by linarith)

/-- For `0 ≤ v`, `0 ≤ bicycleNextMaxVel v`. -/
theorem bicycleNextMaxVel_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ bicycleNextMaxVel v := by
  rw [bicycleNextMaxVel_def]
  exact le_min (by norm_num [bicycleAMax, bicycleSamplingTime]; linarith)
    (by norm_num [bicycleVMax])

/-- Monotonicity of `bicycleStoppingRadius` on `[0, ∞)` (and in particular on
`[0, bicycleVMax]`). -/
theorem monotoneOn_bicycleStoppingRadius_Ici :
    MonotoneOn bicycleStoppingRadius (Set.Ici 0) := by
  intro v₁ hv₁ v₂ _ hv
  have hnext_le : bicycleNextMaxVel v₁ ≤ bicycleNextMaxVel v₂ := monotone_bicycleNextMaxVel hv
  have hnext_nonneg : 0 ≤ bicycleNextMaxVel v₁ := bicycleNextMaxVel_nonneg hv₁
  have hsq : bicycleNextMaxVel v₁ ^ 2 ≤ bicycleNextMaxVel v₂ ^ 2 :=
    pow_le_pow_left₀ hnext_nonneg hnext_le 2
  have hterm₁ :
      (v₁ + bicycleNextMaxVel v₁) / 2 * bicycleSamplingTime ≤
        (v₂ + bicycleNextMaxVel v₂) / 2 * bicycleSamplingTime := by
    norm_num [bicycleSamplingTime]
    linarith
  have hterm₂ :
      bicycleNextMaxVel v₁ ^ 2 / (2 * |bicycleAMin|) ≤
        bicycleNextMaxVel v₂ ^ 2 / (2 * |bicycleAMin|) := by
    norm_num [bicycleAMin]
    linarith
  rw [bicycleStoppingRadius_def, bicycleStoppingRadius_def]
  linarith

/-- Monotonicity of `bicycleStoppingRadius` on `[0, bicycleVMax]`. -/
theorem monotoneOn_bicycleStoppingRadius :
    MonotoneOn bicycleStoppingRadius (Set.Icc 0 bicycleVMax) :=
  monotoneOn_bicycleStoppingRadius_Ici.mono fun _ h ↦ h.1

/-- Exact stopping-distance radius at `v = 0`: `bicycleStoppingRadius 0 = 43 / 100` (`0.43` m). -/
theorem bicycleStoppingRadius_zero : bicycleStoppingRadius 0 = 43 / 100 := by
  norm_num [bicycleStoppingRadius, bicycleNextMaxVel, bicycleBodyRadius, bicycleAMax,
    bicycleSamplingTime, bicycleVMax, bicycleAMin]

/-- Exact stopping-distance radius at `v = 1 / 5`: `bicycleStoppingRadius (1 / 5) = 1 / 2`
(`0.50` m). -/
theorem bicycleStoppingRadius_one_fifth : bicycleStoppingRadius (1 / 5) = 1 / 2 := by
  norm_num [bicycleStoppingRadius, bicycleNextMaxVel, bicycleBodyRadius, bicycleAMax,
    bicycleSamplingTime, bicycleVMax, bicycleAMin]

/-- Exact stopping-distance radius at `v = 3 / 5`: `bicycleStoppingRadius (3 / 5) = 7 / 10`
(`0.70` m). -/
theorem bicycleStoppingRadius_three_fifths : bicycleStoppingRadius (3 / 5) = 7 / 10 := by
  norm_num [bicycleStoppingRadius, bicycleNextMaxVel, bicycleBodyRadius, bicycleAMax,
    bicycleSamplingTime, bicycleVMax, bicycleAMin]

/-- Exact stopping-distance radius at `v = 1`: `bicycleStoppingRadius 1 = 49 / 50` (`0.98` m). -/
theorem bicycleStoppingRadius_one : bicycleStoppingRadius 1 = 49 / 50 := by
  norm_num [bicycleStoppingRadius, bicycleNextMaxVel, bicycleBodyRadius, bicycleAMax,
    bicycleSamplingTime, bicycleVMax, bicycleAMin]

/-- Exact maximum stopping-distance radius at `v_max = 3`:
`bicycleStoppingRadius bicycleVMax = 13 / 4` (`3.25` m). -/
theorem bicycleStoppingRadius_vmax : bicycleStoppingRadius bicycleVMax = 13 / 4 := by
  norm_num [bicycleStoppingRadius, bicycleNextMaxVel, bicycleBodyRadius, bicycleAMax,
    bicycleSamplingTime, bicycleVMax, bicycleAMin]

/-- For every nonnegative speed `0 ≤ v`, `bicycleBodyRadius ≤ bicycleStoppingRadius v`. -/
theorem bicycleBodyRadius_le_bicycleStoppingRadius {v : ℝ} (hv : 0 ≤ v) :
    bicycleBodyRadius ≤ bicycleStoppingRadius v := by
  have hnext : 0 ≤ bicycleNextMaxVel v := bicycleNextMaxVel_nonneg hv
  have hterm₁ : 0 ≤ (v + bicycleNextMaxVel v) / 2 * bicycleSamplingTime := by
    norm_num [bicycleSamplingTime]
    linarith
  have hterm₂ : 0 ≤ bicycleNextMaxVel v ^ 2 / (2 * |bicycleAMin|) :=
    div_nonneg (sq_nonneg _) (by norm_num [bicycleAMin])
  rw [bicycleStoppingRadius_def]
  linarith

/-- For every state `x`, `bicycleBodyRadius ≤ bicycleSafeRadius x`. -/
theorem bicycleBodyRadius_le_bicycleSafeRadius (x : EuclideanSpace ℝ (Fin 4)) :
    bicycleBodyRadius ≤ bicycleSafeRadius x :=
  bicycleBodyRadius_le_bicycleStoppingRadius (bicycleClampedSpeed_nonneg x)

/-- Strict positivity `0 < bicycleSafeRadius x` for every state `x`. -/
theorem bicycleSafeRadius_pos (x : EuclideanSpace ℝ (Fin 4)) :
    0 < bicycleSafeRadius x :=
  lt_of_lt_of_le (by norm_num [bicycleBodyRadius]) (bicycleBodyRadius_le_bicycleSafeRadius x)

/-- Nonnegativity `0 ≤ bicycleSafeRadius x` for every state `x`. -/
theorem bicycleSafeRadius_nonneg (x : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ bicycleSafeRadius x :=
  (bicycleSafeRadius_pos x).le

/-- Global upper bound `bicycleSafeRadius x ≤ 13 / 4` (`3.25` m) for every state `x`. -/
theorem bicycleSafeRadius_le_rmax (x : EuclideanSpace ℝ (Fin 4)) :
    bicycleSafeRadius x ≤ 13 / 4 := by
  rw [bicycleSafeRadius_def, ← bicycleStoppingRadius_vmax]
  exact monotoneOn_bicycleStoppingRadius
    ⟨bicycleClampedSpeed_nonneg x, bicycleClampedSpeed_le_vmax x⟩
    ⟨by norm_num [bicycleVMax], le_rfl⟩
    (bicycleClampedSpeed_le_vmax x)

/-- Closed-ball stopping-distance safe-set generator `x ↦ 𝔹(bicyclePosMap x, bicycleSafeRadius x)`
for the nonlinear kinematic bicycle vehicle. -/
noncomputable def bicycleSafeSetGenerator : SafeSetGenerator 2 4 :=
  closedBallSafeSetGenerator bicyclePosMap bicycleSafeRadius bicycleSafeRadius_nonneg

@[simp, grind =]
lemma bicycleSafeSetGenerator_gen (x : EuclideanSpace ℝ (Fin 4)) :
    bicycleSafeSetGenerator.gen x = Metric.closedBall (bicyclePosMap x) (bicycleSafeRadius x) := by
  rw [bicycleSafeSetGenerator, closedBallSafeSetGenerator_gen]

/-- `bicycleSafeSetGenerator` satisfies the uniform spatial radius bound `R_max = 13 / 4`
(`3.25` m). -/
theorem hasRadiusBound_bicycleSafeSetGenerator :
    bicycleSafeSetGenerator.HasRadiusBound bicyclePosMap (13 / 4) :=
  hasRadiusBound_closedBallSafeSetGenerator bicyclePosMap bicycleSafeRadius
    bicycleSafeRadius_nonneg bicycleSafeRadius_le_rmax

/-- Finite inter-agent sensing range `R_sense = 13 / 2` m (`6.5` m). -/
noncomputable def bicycleSensingRange : ℝ := 13 / 2

/-- Exact sensing-range relation `R_sense = 2 * R_max = 2 * (13 / 4)`. -/
theorem bicycleSensingRange_eq_two_mul_rmax :
    bicycleSensingRange = 2 * (13 / 4) := by
  norm_num [bicycleSensingRange]

/-- Exact contingency braking horizon `1 + ⌈v_max / (|a_min| * Ts)⌉₊ = 9`. -/
theorem bicycleContingencyHorizon_eq :
    1 + Nat.ceil (bicycleVMax / (|bicycleAMin| * bicycleSamplingTime)) = 9 := by
  have hval : bicycleVMax / (|bicycleAMin| * bicycleSamplingTime) = 15 / 2 := by
    norm_num [bicycleVMax, bicycleAMin, bicycleSamplingTime]
  have hceil : Nat.ceil (15 / 2 : ℝ) = 8 := by
    rw [Nat.ceil_eq_iff (by decide)]
    norm_num
  rw [hval, hceil]

/-- Exact physical collision threshold `2 * r_agent = 4 / 5` m (`0.8` m) and strict separation below
the minimum center-to-center distance `1.026` m (`1026 / 1000`). -/
theorem bicycleCollisionThreshold_eq :
    2 * bicycleBodyRadius = 4 / 5 ∧ (4 / 5 : ℝ) < 1026 / 1000 := by
  norm_num [bicycleBodyRadius]

/-- Steering-independent continuous-time kinematic bicycle displacement bound: for any planar
position trajectory `p : ℝ → EuclideanSpace ℝ (Fin 2)` driven by continuous heading `ψ` and
continuous nonnegative speed `v` on `[0, T]` (`0 ≤ T`) via
`p'(t) = [v(t) cos ψ(t), v(t) sin ψ(t)]^\top`, the Euclidean displacement `‖p T - p 0‖` never
exceeds the traveled path length `∫ t in 0..T, v t`. -/
theorem norm_kinematicBicycle_displacement_le_integral_speed
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} {ψ v : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hp : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt p (vec2 (v t * Real.cos (ψ t)) (v t * Real.sin (ψ t))) t)
    (hv_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ v t)
    (hv_cont : ContinuousOn v (Set.Icc 0 T))
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 T)) :
    ‖p T - p 0‖ ≤ ∫ t in (0 : ℝ)..T, v t := by
  let vel : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ vec2 (v t * Real.cos (ψ t)) (v t * Real.sin (ψ t))
  have hvel_cont : ContinuousOn vel (Set.Icc 0 T) := by
    have heq : vel = fun t ↦
        (v t * Real.cos (ψ t)) • vec2 1 0 + (v t * Real.sin (ψ t)) • vec2 0 1 := by
      funext t
      exact vec2_eq_smul_add_smul _ _
    rw [heq]
    exact ((hv_cont.mul (Real.continuous_cos.comp_continuousOn hψ_cont)).smul
      continuousOn_const).add
      ((hv_cont.mul (Real.continuous_sin.comp_continuousOn hψ_cont)).smul continuousOn_const)
  have huIcc : Set.uIcc 0 T = Set.Icc 0 T := Set.uIcc_of_le hT
  have hvel_int : IntervalIntegrable vel MeasureTheory.volume 0 T :=
    (huIcc ▸ hvel_cont).intervalIntegrable
  have hv_int : IntervalIntegrable v MeasureTheory.volume 0 T :=
    (huIcc ▸ hv_cont).intervalIntegrable
  have hftc : ∫ t in (0 : ℝ)..T, vel t = p T - p 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (huIcc ▸ hp) hvel_int
  rw [← hftc]
  refine intervalIntegral.norm_integral_le_of_norm_le hT ?_ hv_int
  exact Filter.Eventually.of_forall fun t ht ↦ by
    have ht_icc : t ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht
    dsimp [vel]
    rw [norm_vec2_mul_cos_sin, abs_of_nonneg (hv_nonneg t ht_icc)]

/-! ### Explicit Moving-Vehicle Feasible MPC Braking Plan -/

/-- Standard positive quadratic nominal and contingency MPC cost specification on `ℝ^4 × ℝ^2`. -/
noncomputable def bicycleCosts : AgentCosts 4 2 where
  nomStageCost x u := ‖x‖ ^ 2 + ‖u‖ ^ 2
  nomTermCost x xRef := ‖x - xRef‖ ^ 2
  contStageCost dx du := ‖dx‖ ^ 2 + ‖du‖ ^ 2
  contOffsetCost xBar xRef := ‖xBar - xRef‖ ^ 2
  offsetWeight := 1

@[simp, grind =]
lemma bicycleCosts_nomStageCost (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) :
    bicycleCosts.nomStageCost x u = ‖x‖ ^ 2 + ‖u‖ ^ 2 := by rfl

@[simp, grind =]
lemma bicycleCosts_nomTermCost (x xRef : EuclideanSpace ℝ (Fin 4)) :
    bicycleCosts.nomTermCost x xRef = ‖x - xRef‖ ^ 2 := by rfl

@[simp, grind =]
lemma bicycleCosts_contStageCost (dx : EuclideanSpace ℝ (Fin 4))
    (du : EuclideanSpace ℝ (Fin 2)) :
    bicycleCosts.contStageCost dx du = ‖dx‖ ^ 2 + ‖du‖ ^ 2 := by rfl

@[simp, grind =]
lemma bicycleCosts_contOffsetCost (xBar xRef : EuclideanSpace ℝ (Fin 4)) :
    bicycleCosts.contOffsetCost xBar xRef = ‖xBar - xRef‖ ^ 2 := by rfl

@[simp, grind =]
lemma bicycleCosts_offsetWeight : bicycleCosts.offsetWeight = 1 := by rfl

/-- `bicycleCosts` vanishes at the zero state-input deviation `(0, 0)`. -/
theorem hasZeroOriginStageCost_bicycleCosts : bicycleCosts.HasZeroOriginStageCost := by
  rw [AgentCosts.hasZeroOriginStageCost_iff]
  simp

/-- `bicycleCosts` has globally nonnegative contingency stage and terminal offset costs. -/
theorem hasNonnegContingencyCosts_bicycleCosts : bicycleCosts.HasNonnegContingencyCosts := by
  rw [AgentCosts.hasNonnegContingencyCosts_iff]
  exact ⟨fun dx du ↦ add_nonneg (sq_nonneg _) (sq_nonneg _), fun xBar xRef ↦ sq_nonneg _⟩

/-- Moving initial vehicle state `[px₀, py₀, ψ₀, 1]^\top` with positive forward speed `v₀ = 1` m/s
and arbitrary position `(px₀, py₀)` and heading `ψ₀`. -/
noncomputable def movingBicycleInit (px₀ py₀ ψ₀ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  vec4 px₀ py₀ ψ₀ 1

/-- Definitional unfolding of `movingBicycleInit`. -/
theorem movingBicycleInit_def (px₀ py₀ ψ₀ : ℝ) :
    movingBicycleInit px₀ py₀ ψ₀ = vec4 px₀ py₀ ψ₀ 1 := by rfl

/-- Exact safe-set radius `49 / 50` (`0.98` m) at `movingBicycleInit px₀ py₀ ψ₀`. -/
@[simp, grind =]
theorem bicycleSafeRadius_movingBicycleInit (px₀ py₀ ψ₀ : ℝ) :
    bicycleSafeRadius (movingBicycleInit px₀ py₀ ψ₀) = 49 / 50 := by
  have hclamp : bicycleClampedSpeed (movingBicycleInit px₀ py₀ ψ₀) = 1 := by
    norm_num [movingBicycleInit, bicycleClampedSpeed, bicycleVMax]
  rw [bicycleSafeRadius_def, hclamp, bicycleStoppingRadius_one]

/-- Cumulative straight-line longitudinal displacements along the 9-step emergency braking rollout
from `v₀ = 1` m/s under accelerations `[-2, -2, -1, 0, 0, 0, 0, 0, 0]`. -/
private noncomputable def movingBicycleDisp : Fin 10 → ℝ :=
  ![0, 4 / 25, 6 / 25, 13 / 50, 13 / 50, 13 / 50, 13 / 50, 13 / 50, 13 / 50, 13 / 50]

/-- Longitudinal speeds along the 9-step emergency braking rollout from `v₀ = 1` m/s. -/
private noncomputable def movingBicycleVel : Fin 10 → ℝ :=
  ![1, 3 / 5, 1 / 5, 0, 0, 0, 0, 0, 0, 0]

/-- Longitudinal accelerations of the 9-step emergency braking input sequence. -/
private noncomputable def movingBicycleAccel : Fin 9 → ℝ :=
  ![-2, -2, -1, 0, 0, 0, 0, 0, 0]

private lemma movingBicycleDisp_step (k : Fin 9) :
    movingBicycleDisp k.castSucc +
        (movingBicycleVel k.castSucc * bicycleSamplingTime +
          movingBicycleAccel k * bicycleSamplingTime ^ 2 / 2) =
      movingBicycleDisp k.succ := by
  fin_cases k <;> norm_num [movingBicycleDisp, movingBicycleVel, movingBicycleAccel,
    bicycleSamplingTime]

private lemma movingBicycleVel_step (k : Fin 9) :
    movingBicycleVel k.castSucc + movingBicycleAccel k * bicycleSamplingTime =
      movingBicycleVel k.succ := by
  fin_cases k <;> norm_num [movingBicycleVel, movingBicycleAccel, bicycleSamplingTime]

private lemma movingBicycleDisp_nonneg (k : Fin 10) : 0 ≤ movingBicycleDisp k := by
  fin_cases k <;> norm_num [movingBicycleDisp]

private lemma movingBicycleDisp_le_stop (k : Fin 10) : movingBicycleDisp k ≤ 13 / 50 := by
  fin_cases k <;> norm_num [movingBicycleDisp]

private lemma movingBicycleDisp_mono : Monotone movingBicycleDisp := by
  rw [Fin.monotone_iff_le_succ]
  intro k
  fin_cases k <;> norm_num [movingBicycleDisp]

private lemma movingBicycleVel_bounds (k : Fin 10) :
    0 ≤ movingBicycleVel k ∧ movingBicycleVel k ≤ bicycleVMax := by
  fin_cases k <;> norm_num [movingBicycleVel, bicycleVMax]

private lemma movingBicycleAccel_bounds (k : Fin 9) :
    bicycleAMin ≤ movingBicycleAccel k ∧ movingBicycleAccel k ≤ bicycleAMax := by
  fin_cases k <;> norm_num [movingBicycleAccel, bicycleAMin, bicycleAMax]

private lemma movingBicycle_tail_radius_margin (k : Fin 10) :
    13 / 50 - movingBicycleDisp k + bicycleBodyRadius ≤
      bicycleStoppingRadius (movingBicycleVel k) := by
  fin_cases k <;>
    norm_num [movingBicycleDisp, movingBicycleVel, bicycleBodyRadius,
      bicycleStoppingRadius_one, bicycleStoppingRadius_three_fifths,
      bicycleStoppingRadius_one_fifth, bicycleStoppingRadius_zero]

/-- Explicit 9-step contingency braking plan starting at `vec4 px₀ py₀ ψ₀ 1` (`v₀ = 1` m/s) with
accelerations `[-2, -2, -1, 0, ..., 0]` and zero steering, coming to a complete stop at
`vec4 (px₀ + (13 / 50) * cos ψ₀) (py₀ + (13 / 50) * sin ψ₀) ψ₀ 0`. -/
noncomputable def movingBicycleContingencyPlan (px₀ py₀ ψ₀ : ℝ) : ContingencyPlan 4 2 9 where
  contState k :=
    vec4 (px₀ + movingBicycleDisp k * Real.cos ψ₀)
      (py₀ + movingBicycleDisp k * Real.sin ψ₀) ψ₀ (movingBicycleVel k)
  contInput k := vec2 (movingBicycleAccel k) 0
  termState :=
    vec4 (px₀ + (13 / 50) * Real.cos ψ₀) (py₀ + (13 / 50) * Real.sin ψ₀) ψ₀ 0
  termInput := vec2 0 0

/-- First-step predicted state of `movingBicycleContingencyPlan px₀ py₀ ψ₀` after applying braking
acceleration `-2` m/s² for one `0.2` s RK4 interval (`s_1 = 4 / 25` m, `v_1 = 3 / 5` m/s). -/
theorem movingBicycleContingencyPlan_contState_one (px₀ py₀ ψ₀ : ℝ) :
    (movingBicycleContingencyPlan px₀ py₀ ψ₀).contState 1 =
      vec4 (px₀ + (4 / 25) * Real.cos ψ₀) (py₀ + (4 / 25) * Real.sin ψ₀) ψ₀ (3 / 5) := by
  ext i
  fin_cases i <;> simp [movingBicycleContingencyPlan, movingBicycleDisp, movingBicycleVel]

/-- Explicit `N_n = 10`, `N_c = 9` joint nominal-and-contingency MPC braking plan obtained via
`nominalCompletion 10` of `movingBicycleContingencyPlan px₀ py₀ ψ₀`. -/
noncomputable def movingBicycleMPCPlan (px₀ py₀ ψ₀ : ℝ) : ContingencyMPCPlan 4 2 10 9 :=
  nominalCompletion 10 (movingBicycleContingencyPlan px₀ py₀ ψ₀)

/-- Definitional unfolding of `movingBicycleMPCPlan`. -/
theorem movingBicycleMPCPlan_def (px₀ py₀ ψ₀ : ℝ) :
    movingBicycleMPCPlan px₀ py₀ ψ₀ =
      nominalCompletion 10 (movingBicycleContingencyPlan px₀ py₀ ψ₀) := by rfl

@[simp, grind =]
lemma movingBicycleMPCPlan_toContingencyPlan (px₀ py₀ ψ₀ : ℝ) :
    (movingBicycleMPCPlan px₀ py₀ ψ₀).toContingencyPlan =
      movingBicycleContingencyPlan px₀ py₀ ψ₀ := by
  rw [movingBicycleMPCPlan_def, nominalCompletion_toContingencyPlan]

private lemma shifted_coord_abs_le_ten {p₀ s trig : ℝ} (hp₀ : |p₀| ≤ 7) (hs₀ : 0 ≤ s)
    (hs₁ : s ≤ 13 / 50) (htrig : |trig| ≤ 1) :
    |p₀ + s * trig| ≤ 10 := by
  have hmul : |s * trig| ≤ 13 / 50 := by
    rw [abs_mul, abs_of_nonneg hs₀]
    nlinarith
  linarith [abs_add_le p₀ (s * trig)]

/-- Feasibility of `movingBicycleContingencyPlan px₀ py₀ ψ₀` from the moving initial state
`vec4 px₀ py₀ ψ₀ 1` for every `(px₀, py₀) ∈ [-7, 7]²`, every heading `ψ₀`, every `refState`, and
every Lyapunov bound `jHat` dominating its contingency cost. -/
theorem isFeasibleContingencyPlan_movingBicycleContingencyPlan
    {px₀ py₀ : ℝ} (hpx₀ : |px₀| ≤ 7) (hpy₀ : |py₀| ≤ 7)
    (ψ₀ : ℝ) (refState : EuclideanSpace ℝ (Fin 4))
    {jHat : ℝ}
    (hjHat :
      contingencyCost (kinematicBicycleAgent refState) bicycleCosts
        (movingBicycleContingencyPlan px₀ py₀ ψ₀) ≤ jHat) :
    IsFeasibleContingencyPlan (kinematicBicycleAgent refState) bicycleSafeSetGenerator
      bicycleCosts (vec4 px₀ py₀ ψ₀ 1)
      (bicycleSafeSetGenerator.gen (vec4 px₀ py₀ ψ₀ 1)) jHat
      (movingBicycleContingencyPlan px₀ py₀ ψ₀) := by
  let cplan := movingBicycleContingencyPlan px₀ py₀ ψ₀
  have hinit : cplan.contState 0 = vec4 px₀ py₀ ψ₀ 1 := by
    ext i
    fin_cases i <;> simp [cplan, movingBicycleContingencyPlan, movingBicycleDisp, movingBicycleVel]
  have hstate_mem : ∀ k : Fin 10, cplan.contState k ∈ bicycleStateSet := fun k ↦ by
    rw [mem_bicycleStateSet_iff]
    refine ⟨?_, ?_, (movingBicycleVel_bounds k).1, (movingBicycleVel_bounds k).2⟩
    · exact shifted_coord_abs_le_ten hpx₀ (movingBicycleDisp_nonneg k) (movingBicycleDisp_le_stop k)
        (Real.abs_cos_le_one ψ₀)
    · exact shifted_coord_abs_le_ten hpy₀ (movingBicycleDisp_nonneg k) (movingBicycleDisp_le_stop k)
        (Real.abs_sin_le_one ψ₀)
  have htail : ∀ k ℓ : Fin 10, k ≤ ℓ →
      Metric.closedBall (bicyclePosMap (cplan.contState ℓ)) bicycleBodyRadius ⊆
        bicycleSafeSetGenerator.gen (cplan.contState k) := by
    intro k ℓ hkℓ
    rw [bicycleSafeSetGenerator_gen, bicycleSafeRadius_eq_of_mem_bicycleStateSet (hstate_mem k)]
    refine closedBall_subset_closedBall ?_
    have hpos_sub :
        bicyclePosMap (cplan.contState ℓ) - bicyclePosMap (cplan.contState k) =
          vec2 ((movingBicycleDisp ℓ - movingBicycleDisp k) * Real.cos ψ₀)
            ((movingBicycleDisp ℓ - movingBicycleDisp k) * Real.sin ψ₀) := by
      ext i
      fin_cases i <;> simp [cplan, movingBicycleContingencyPlan] <;> ring
    have hdist :
        dist (bicyclePosMap (cplan.contState ℓ)) (bicyclePosMap (cplan.contState k)) =
          movingBicycleDisp ℓ - movingBicycleDisp k := by
      rw [dist_eq_norm, hpos_sub, norm_vec2_mul_cos_sin,
        abs_of_nonneg (sub_nonneg.mpr (movingBicycleDisp_mono hkℓ))]
    have hstop : movingBicycleDisp ℓ ≤ 13 / 50 := movingBicycleDisp_le_stop ℓ
    have hmargin := movingBicycle_tail_radius_margin k
    have hvel : (cplan.contState k) 3 = movingBicycleVel k := rfl
    rw [hdist, hvel]
    linarith
  have hlast : cplan.contState (Fin.last 9) = cplan.termState := rfl
  rw [isFeasibleContingencyPlan_def]
  refine ⟨hinit, ?_, ?_, ?_, hlast, ?_, htail, hjHat⟩
  · intro k
    change cplan.contState k.succ =
      kinematicBicycleRK4 bicycleWheelbase bicycleSamplingTime
        (cplan.contState k.castSucc) (cplan.contInput k)
    dsimp only [cplan, movingBicycleContingencyPlan]
    rw [kinematicBicycleRK4_zero_steer]
    have hdx :
        px₀ + movingBicycleDisp k.castSucc * Real.cos ψ₀ +
            (movingBicycleVel k.castSucc * bicycleSamplingTime +
              movingBicycleAccel k * bicycleSamplingTime ^ 2 / 2) * Real.cos ψ₀ =
          px₀ + movingBicycleDisp k.succ * Real.cos ψ₀ := by
      rw [← movingBicycleDisp_step k]
      ring
    have hdy :
        py₀ + movingBicycleDisp k.castSucc * Real.sin ψ₀ +
            (movingBicycleVel k.castSucc * bicycleSamplingTime +
              movingBicycleAccel k * bicycleSamplingTime ^ 2 / 2) * Real.sin ψ₀ =
          py₀ + movingBicycleDisp k.succ * Real.sin ψ₀ := by
      rw [← movingBicycleDisp_step k]
      ring
    rw [hdx, hdy, movingBicycleVel_step k]
  · intro k
    refine ⟨hstate_mem k.succ, ?_⟩
    rw [kinematicBicycleAgent_inputSet, mem_bicycleInputSet_iff]
    exact ⟨(movingBicycleAccel_bounds k).1, (movingBicycleAccel_bounds k).2,
      by simpa [cplan, movingBicycleContingencyPlan] using bicycleMaxSteerRad_nonneg⟩
  · intro k
    have h0 := htail 0 k (Fin.zero_le k)
    rwa [hinit] at h0
  · rw [DiscreteAgent.isAdmissibleSafeEquilibrium_iff]
    have hpx_term : |px₀ + (13 / 50) * Real.cos ψ₀| ≤ 10 :=
      shifted_coord_abs_le_ten hpx₀ (by norm_num) le_rfl (Real.abs_cos_le_one ψ₀)
    have hpy_term : |py₀ + (13 / 50) * Real.sin ψ₀| ≤ 10 :=
      shifted_coord_abs_le_ten hpy₀ (by norm_num) le_rfl (Real.abs_sin_le_one ψ₀)
    have heq :=
      (DiscreteAgent.isAdmissibleEquilibrium_iff _ _ _).mp
        (isAdmissibleEquilibrium_kinematicBicycleAgent_zero_vel refState hpx_term hpy_term ψ₀)
    have hball_term :
        Metric.closedBall (bicyclePosMap cplan.termState) bicycleBodyRadius ⊆
          bicycleSafeSetGenerator.gen (vec4 px₀ py₀ ψ₀ 1) := by
      have h9 := htail 0 (Fin.last 9) (Fin.zero_le _)
      rwa [hinit, hlast] at h9
    exact ⟨heq.1, heq.2.1, heq.2.2, hball_term⟩

/-- Non-vacuity and feasibility of the moving-vehicle `N_n = 10`, `N_c = 9` MPC braking plan
`movingBicycleMPCPlan px₀ py₀ ψ₀` from initial state `vec4 px₀ py₀ ψ₀ 1` (`v₀ = 1` m/s `> 0`) for
all `(px₀, py₀) ∈ [-7, 7]²`, any heading `ψ₀`, any `refState`, and any `jHat` above its contingency
cost. -/
theorem isFeasibleLocalMPC_movingBicycleMPCPlan
    {px₀ py₀ : ℝ} (hpx₀ : |px₀| ≤ 7) (hpy₀ : |py₀| ≤ 7)
    (ψ₀ : ℝ) (refState : EuclideanSpace ℝ (Fin 4))
    {jHat : ℝ}
    (hjHat :
      contingencyCost (kinematicBicycleAgent refState) bicycleCosts
        (movingBicycleMPCPlan px₀ py₀ ψ₀).toContingencyPlan ≤ jHat) :
    IsFeasibleLocalMPC (kinematicBicycleAgent refState) bicycleSafeSetGenerator bicycleCosts
      (vec4 px₀ py₀ ψ₀ 1) (bicycleSafeSetGenerator.gen (vec4 px₀ py₀ ψ₀ 1)) jHat
      (movingBicycleMPCPlan px₀ py₀ ψ₀) := by
  rw [movingBicycleMPCPlan_toContingencyPlan] at hjHat
  exact isFeasibleLocalMPC_nominalCompletion 10
    (isFeasibleContingencyPlan_movingBicycleContingencyPlan hpx₀ hpy₀ ψ₀ refState hjHat)

end Papers.arxiv_2608_30874
