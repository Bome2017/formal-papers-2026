module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Silano, Martin Saska, "Tilt as a
   Certified Resource: Preserving Motor Wrench-Rate Authority on Articulated Multirotors",
   arXiv:2609.21580 (v1), https://arxiv.org/abs/2609.21580v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# System Model, Jacobians, and Readiness Co-Metrics for Articulated Multirotors

Foundational definitions and algebraic identities for the actively articulated multirotor control
allocation and motor wrench-rate readiness framework of Silano and Saska (`arXiv:2609.21580v1`),
formalized in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_21580.phi`, `Papers.arxiv_2609_21580.phiVec`: signed-quadratic thrust
  nonlinearity $\phi(r) = r|r|$ and its coordinatewise vector lift.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.PositiveActuators`: vehicle physical and
  geometric parameters (motor inertia, drag, torque limit, servo time constant, servo rate limit,
  tilt bounds, and per-rotor wrench-map column functions) together with positivity/ordering
  conditions.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.motorAccel`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.servoRate`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.vSat`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.aBar`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.vStar`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.psi`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.psiDeriv`: actuator dynamics, saturation
  speed, symmetric spin-acceleration capacity, optimal readiness spin rate, and per-rotor readiness
  weight $\psi_i(v_i)$ with its closed-form derivative.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.wrenchMat`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.wrenchMatDeriv`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.wrench`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.jacV`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.jacAlpha`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.inputMapM`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.driftVec`: configuration-dependent wrench map,
  spin and tilt Jacobians, and control-affine wrench-rate input matrix and drift vector.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.coMetric`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.coMetricArt`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.motorRateBox`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.achievableEllipsoid`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.readinessLevel`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.readinessLevelWithBot`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.readinessLevelArt`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.readinessLevelArtWithBot`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.barrier`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.rotorLeverage`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.tiltCrossLeverage`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.leverageScore`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.dropoutGap`: motor-only and servo-augmented
  readiness co-metrics, inner ellipsoid, readiness level, safety barrier, and leverage quantities.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.21580v1`):

- `\label{sec:model}`,
  `\label{eq:abar}`: actuator dynamics, saturation speed, and symmetric spin-acceleration capacity.
- `\label{eq:wrench}`, `\label{eq:Md}`: wrench map,
  Jacobians $J_v, J_\alpha$, and control-affine wrench-rate matrices $M, d$.
- `\label{eq:D}`, `\label{rem:threeobjects}`: motor-only
  co-metric $D$, augmented co-metric $D_{\mathrm{art}}$, ellipsoid $\mathcal{E}$, readiness level
  $L$, and barrier $h$.
- `\label{eq:leverage}`, `\label{eq:dropout}`: rotor leverage $s_i$, tilt cross-leverage $c_i$,
  leverage score $\sigma_i$, and dropout gap $\Delta_i$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_21580

open scoped Matrix

section ThrustMap

/-- Signed-quadratic thrust nonlinearity $\phi(r) = r|r|$. -/
def phi (r : ℝ) : ℝ := r * |r|

/-- Defining equation for `phi`. -/
theorem phi_def (r : ℝ) : phi r = r * |r| := rfl

@[simp]
theorem phi_zero : phi 0 = 0 := by simp [phi]

/-- On nonnegative inputs, $\phi(r) = r^2$. -/
theorem phi_of_nonneg {r : ℝ} (hr : 0 ≤ r) : phi r = r ^ 2 := by
  rw [phi, abs_of_nonneg hr, sq]

/-- On nonpositive inputs, $\phi(r) = -r^2$. -/
theorem phi_of_nonpos {r : ℝ} (hr : r ≤ 0) : phi r = -(r ^ 2) := by
  rw [phi, abs_of_nonpos hr, mul_neg, sq]

@[simp]
theorem phi_neg (r : ℝ) : phi (-r) = -phi r := by
  simp [phi]

/-- The square of $\phi(r)$ equals $r^4$. -/
theorem phi_sq (r : ℝ) : (phi r) ^ 2 = r ^ 4 := by
  calc
    (phi r) ^ 2 = r ^ 2 * |r| ^ 2 := by rw [phi]; ring
    _ = r ^ 2 * r ^ 2 := by rw [sq_abs]
    _ = r ^ 4 := by ring

@[simp]
theorem phi_eq_zero_iff {r : ℝ} : phi r = 0 ↔ r = 0 := by
  simp [phi]

/-- $\phi(r) \neq 0$ if and only if $r \neq 0$. -/
theorem phi_ne_zero_iff {r : ℝ} : phi r ≠ 0 ↔ r ≠ 0 :=
  phi_eq_zero_iff.not

/-- $\phi(r) > 0$ if and only if $r > 0$. -/
theorem phi_pos_iff {r : ℝ} : 0 < phi r ↔ 0 < r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [phi_of_nonpos hr.le]
    exact ⟨fun h ↦ absurd h (by nlinarith [sq_pos_of_neg hr]), fun h ↦ absurd h hr.not_gt⟩
  · simp
  · rw [phi_of_nonneg hr.le]
    exact ⟨fun _ ↦ hr, fun _ ↦ sq_pos_of_pos hr⟩

/-- $\phi(r) \ge 0$ if and only if $r \ge 0$. -/
theorem phi_nonneg_iff {r : ℝ} : 0 ≤ phi r ↔ 0 ≤ r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [phi_of_nonpos hr.le]
    exact ⟨fun h ↦ absurd h (by nlinarith [sq_pos_of_neg hr]), fun h ↦ absurd h hr.not_ge⟩
  · simp
  · rw [phi_of_nonneg hr.le]
    exact ⟨fun _ ↦ hr.le, fun _ ↦ sq_nonneg r⟩

/-- Coordinatewise application of the signed-quadratic thrust nonlinearity $\phi$. -/
def phiVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ := fun i ↦ phi (v i)

/-- Defining equation for `phiVec`. -/
theorem phiVec_def {n : ℕ} (v : Fin n → ℝ) : phiVec v = fun i ↦ phi (v i) := rfl

@[simp, grind =]
theorem phiVec_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : phiVec v i = phi (v i) := rfl

end ThrustMap

/-- Physical and geometric parameters of an actively articulated multirotor with $n$ rotor groups
and a $m$-dimensional wrench space. -/
@[ext]
structure ArticulatedMultirotor (m n : ℕ) where
  /-- Lumped motor--propeller inertia $J_{m,i}$ of each rotor group. -/
  jm : Fin n → ℝ
  /-- Quadratic aerodynamic drag coefficient $b_i$ of each rotor group. -/
  drag : Fin n → ℝ
  /-- Symmetric motor torque limit $\bar{\tau}_i$ of each rotor group. -/
  tauBar : Fin n → ℝ
  /-- First-order servo time constant $\tau_s$. -/
  tauS : ℝ
  /-- Symmetric servo tilt-rate limit $\bar{u}$. -/
  uBar : ℝ
  /-- Lower mechanical tilt-angle limit $\underline{\alpha}$. -/
  alphaMin : ℝ
  /-- Upper mechanical tilt-angle limit $\overline{\alpha}$. -/
  alphaMax : ℝ
  /-- Column $i$ of $A(\alpha) \in \mathbb{R}^{m \times n}$ as a function of $\alpha_i$. -/
  col : Fin n → ℝ → (Fin m → ℝ)

namespace ArticulatedMultirotor

variable {m n : ℕ}

section PositiveActuators

/-- Physical positivity and tilt-interval ordering conditions on an `ArticulatedMultirotor`. -/
def PositiveActuators (V : ArticulatedMultirotor m n) : Prop :=
  (∀ i, 0 < V.jm i ∧ 0 < V.drag i ∧ 0 < V.tauBar i) ∧
    0 < V.tauS ∧ 0 < V.uBar ∧ V.alphaMin ≤ V.alphaMax

/-- Defining equation for `PositiveActuators`. -/
theorem positiveActuators_def (V : ArticulatedMultirotor m n) :
    V.PositiveActuators =
      ((∀ i, 0 < V.jm i ∧ 0 < V.drag i ∧ 0 < V.tauBar i) ∧
        0 < V.tauS ∧ 0 < V.uBar ∧ V.alphaMin ≤ V.alphaMax) :=
  rfl

@[simp, grind =]
theorem positiveActuators_iff (V : ArticulatedMultirotor m n) :
    V.PositiveActuators ↔
      (∀ i, 0 < V.jm i ∧ 0 < V.drag i ∧ 0 < V.tauBar i) ∧
        0 < V.tauS ∧ 0 < V.uBar ∧ V.alphaMin ≤ V.alphaMax :=
  Iff.rfl

namespace PositiveActuators

/-- Positivity of motor--propeller inertia $J_{m,i}$ from `PositiveActuators`. -/
theorem jm_pos {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators) (i : Fin n) :
    0 < V.jm i :=
  (hV.1 i).1

/-- Positivity of rotor drag coefficient $b_i$ from `PositiveActuators`. -/
theorem drag_pos {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators) (i : Fin n) :
    0 < V.drag i :=
  (hV.1 i).2.1

/-- Positivity of motor torque limit $\bar{\tau}_i$ from `PositiveActuators`. -/
theorem tauBar_pos {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators) (i : Fin n) :
    0 < V.tauBar i :=
  (hV.1 i).2.2

/-- Positivity of servo time constant $\tau_s$ from `PositiveActuators`. -/
theorem tauS_pos {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators) : 0 < V.tauS :=
  hV.2.1

/-- Positivity of servo tilt-rate limit $\bar{u}$ from `PositiveActuators`. -/
theorem uBar_pos {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators) : 0 < V.uBar :=
  hV.2.2.1

/-- Ordering $\underline{\alpha} \le \overline{\alpha}$ of mechanical tilt limits. -/
theorem alphaMin_le_alphaMax {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators) :
    V.alphaMin ≤ V.alphaMax :=
  hV.2.2.2

end PositiveActuators

end PositiveActuators

section ActuatorDynamics

/-- Rotor spin acceleration $\dot{v}_i = (\tau_i - b_i \phi(v_i)) / J_{m,i}$. -/
noncomputable def motorAccel (V : ArticulatedMultirotor m n) (v τ : Fin n → ℝ) (i : Fin n) : ℝ :=
  (τ i - V.drag i * phi (v i)) / V.jm i

/-- Defining equation for `motorAccel`. -/
theorem motorAccel_def (V : ArticulatedMultirotor m n) (v τ : Fin n → ℝ) (i : Fin n) :
    V.motorAccel v τ i = (τ i - V.drag i * phi (v i)) / V.jm i :=
  rfl

/-- First-order servo angular rate $\dot{\alpha}_i = (\alpha_{c,i} - \alpha_i) / \tau_s$. -/
noncomputable def servoRate (V : ArticulatedMultirotor m n) (α αc : Fin n → ℝ) (i : Fin n) : ℝ :=
  (αc i - α i) / V.tauS

/-- Defining equation for `servoRate`. -/
theorem servoRate_def (V : ArticulatedMultirotor m n) (α αc : Fin n → ℝ) (i : Fin n) :
    V.servoRate α αc i = (αc i - α i) / V.tauS :=
  rfl

/-- Drag-limited terminal spin speed $v_i^{\mathrm{sat}} = \sqrt{\bar{\tau}_i / b_i}$. -/
noncomputable def vSat (V : ArticulatedMultirotor m n) (i : Fin n) : ℝ :=
  Real.sqrt (V.tauBar i / V.drag i)

/-- Defining equation for `vSat`. -/
theorem vSat_def (V : ArticulatedMultirotor m n) (i : Fin n) :
    V.vSat i = Real.sqrt (V.tauBar i / V.drag i) :=
  rfl

/-- Square of the saturation spin speed when $\bar{\tau}_i \ge 0$ and $b_i > 0$. -/
theorem vSat_sq {V : ArticulatedMultirotor m n} {i : Fin n}
    (hτ : 0 ≤ V.tauBar i) (hb : 0 < V.drag i) :
    (V.vSat i) ^ 2 = V.tauBar i / V.drag i :=
  Real.sq_sqrt (div_nonneg hτ hb.le)

/-- Strict positivity of the saturation spin speed when $\bar{\tau}_i > 0$ and $b_i > 0$. -/
theorem vSat_pos {V : ArticulatedMultirotor m n} {i : Fin n}
    (hτ : 0 < V.tauBar i) (hb : 0 < V.drag i) :
    0 < V.vSat i :=
  Real.sqrt_pos.mpr (div_pos hτ hb)

/-- Vector of per-rotor saturation spin speeds $v^{\mathrm{sat}}$. -/
noncomputable def vSatVec (V : ArticulatedMultirotor m n) : Fin n → ℝ := V.vSat

/-- Defining equation for `vSatVec`. -/
theorem vSatVec_def (V : ArticulatedMultirotor m n) : V.vSatVec = V.vSat := rfl

@[simp, grind =]
theorem vSatVec_apply (V : ArticulatedMultirotor m n) (i : Fin n) : V.vSatVec i = V.vSat i := rfl

/-- Symmetric spin-acceleration capacity $\bar{a}_i(v_i) = (\bar{\tau}_i - b_i v_i^2) / J_{m,i}$. -/
noncomputable def aBar (V : ArticulatedMultirotor m n) (i : Fin n) (v_i : ℝ) : ℝ :=
  (V.tauBar i - V.drag i * v_i ^ 2) / V.jm i

/-- Defining equation for `aBar`. -/
theorem aBar_def (V : ArticulatedMultirotor m n) (i : Fin n) (v_i : ℝ) :
    V.aBar i v_i = (V.tauBar i - V.drag i * v_i ^ 2) / V.jm i :=
  rfl

/-- At saturation speed $v_i^{\mathrm{sat}}$, the acceleration capacity $\bar{a}_i$ vanishes. -/
theorem aBar_vSat {V : ArticulatedMultirotor m n} {i : Fin n}
    (hτ : 0 ≤ V.tauBar i) (hb : 0 < V.drag i) :
    V.aBar i (V.vSat i) = 0 := by
  rw [aBar_def, vSat_sq hτ hb, mul_div_cancel₀ _ hb.ne', sub_self, zero_div]

/-- Nonnegativity of $\bar{a}_i(v_i)$ whenever $|v_i| \le v_i^{\mathrm{sat}}$. -/
theorem aBar_nonneg_of_abs_le_vSat {V : ArticulatedMultirotor m n} {i : Fin n}
    (hj : 0 < V.jm i) (hb : 0 < V.drag i) (hτ : 0 ≤ V.tauBar i)
    {v_i : ℝ} (hv : |v_i| ≤ V.vSat i) :
    0 ≤ V.aBar i v_i := by
  have hsq : v_i ^ 2 ≤ V.tauBar i / V.drag i := by
    rw [← sq_abs v_i, ← vSat_sq hτ hb]
    exact pow_le_pow_left₀ (abs_nonneg v_i) hv 2
  have hmul : V.drag i * v_i ^ 2 ≤ V.tauBar i := by
    calc
      V.drag i * v_i ^ 2 ≤ V.drag i * (V.tauBar i / V.drag i) :=
        mul_le_mul_of_nonneg_left hsq hb.le
      _ = V.tauBar i := mul_div_cancel₀ _ hb.ne'
  exact div_nonneg (sub_nonneg.mpr hmul) hj.le

/-- Strict positivity of $\bar{a}_i(v_i)$ whenever $|v_i| < v_i^{\mathrm{sat}}$. -/
theorem aBar_pos_of_abs_lt_vSat {V : ArticulatedMultirotor m n} {i : Fin n}
    (hj : 0 < V.jm i) (hb : 0 < V.drag i) {v_i : ℝ} (hv : |v_i| < V.vSat i) :
    0 < V.aBar i v_i := by
  have hsat : 0 < V.vSat i := lt_of_le_of_lt (abs_nonneg v_i) hv
  have hdiv : 0 < V.tauBar i / V.drag i := Real.sqrt_pos.mp hsat
  have hsq : v_i ^ 2 < V.tauBar i / V.drag i := by
    rw [← sq_abs v_i, ← Real.sq_sqrt hdiv.le]
    exact pow_lt_pow_left₀ hv (abs_nonneg v_i) two_ne_zero
  have hmul : V.drag i * v_i ^ 2 < V.tauBar i := by
    calc
      V.drag i * v_i ^ 2 < V.drag i * (V.tauBar i / V.drag i) :=
        mul_lt_mul_of_pos_left hsq hb
      _ = V.tauBar i := mul_div_cancel₀ _ hb.ne'
  exact div_pos (sub_pos.mpr hmul) hj

/-- Optimal readiness spin speed $v_i^\star = v_i^{\mathrm{sat}} / \sqrt{3}$. -/
noncomputable def vStar (V : ArticulatedMultirotor m n) (i : Fin n) : ℝ :=
  V.vSat i / Real.sqrt 3

/-- Defining equation for `vStar`. -/
theorem vStar_def (V : ArticulatedMultirotor m n) (i : Fin n) :
    V.vStar i = V.vSat i / Real.sqrt 3 :=
  rfl

/-- Square of the optimal readiness spin speed $v_i^\star$. -/
theorem vStar_sq {V : ArticulatedMultirotor m n} {i : Fin n}
    (hτ : 0 ≤ V.tauBar i) (hb : 0 < V.drag i) :
    (V.vStar i) ^ 2 = V.tauBar i / (3 * V.drag i) := by
  rw [vStar_def, div_pow, vSat_sq hτ hb, Real.sq_sqrt (by norm_num)]
  ring

/-- Strict positivity of the optimal readiness spin speed $v_i^\star$. -/
theorem vStar_pos {V : ArticulatedMultirotor m n} {i : Fin n}
    (hτ : 0 < V.tauBar i) (hb : 0 < V.drag i) :
    0 < V.vStar i :=
  div_pos (vSat_pos hτ hb) (Real.sqrt_pos.mpr (by norm_num))

/-- The optimal readiness spin speed lies strictly below the saturation speed. -/
theorem vStar_lt_vSat {V : ArticulatedMultirotor m n} {i : Fin n}
    (hτ : 0 < V.tauBar i) (hb : 0 < V.drag i) :
    V.vStar i < V.vSat i := by
  have h1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  exact div_lt_self (vSat_pos hτ hb) h1

/-- Symmetric acceleration capacity evaluated at $v_i^\star$. -/
theorem aBar_vStar {V : ArticulatedMultirotor m n} {i : Fin n}
    (hτ : 0 ≤ V.tauBar i) (hb : 0 < V.drag i) :
    V.aBar i (V.vStar i) = 2 * V.tauBar i / (3 * V.jm i) := by
  rw [aBar_def, vStar_sq hτ hb]
  field_simp [hb.ne']
  ring

/-- Vector of per-rotor optimal readiness spin speeds $v^\star$. -/
noncomputable def vStarVec (V : ArticulatedMultirotor m n) : Fin n → ℝ := V.vStar

/-- Defining equation for `vStarVec`. -/
theorem vStarVec_def (V : ArticulatedMultirotor m n) : V.vStarVec = V.vStar := rfl

@[simp, grind =]
theorem vStarVec_apply (V : ArticulatedMultirotor m n) (i : Fin n) : V.vStarVec i = V.vStar i := rfl

/-- Per-rotor readiness weight $\psi_i(v_i) = v_i^2 \bar{a}_i(v_i)^2$. -/
noncomputable def psi (V : ArticulatedMultirotor m n) (i : Fin n) (v_i : ℝ) : ℝ :=
  v_i ^ 2 * (V.aBar i v_i) ^ 2

/-- Defining equation for `psi`. -/
theorem psi_def (V : ArticulatedMultirotor m n) (i : Fin n) (v_i : ℝ) :
    V.psi i v_i = v_i ^ 2 * (V.aBar i v_i) ^ 2 :=
  rfl

@[simp]
theorem psi_zero (V : ArticulatedMultirotor m n) (i : Fin n) : V.psi i 0 = 0 := by
  simp [psi]

/-- At saturation speed $v_i^{\mathrm{sat}}$, the per-rotor readiness weight vanishes. -/
theorem psi_vSat {V : ArticulatedMultirotor m n} {i : Fin n}
    (hτ : 0 ≤ V.tauBar i) (hb : 0 < V.drag i) :
    V.psi i (V.vSat i) = 0 := by
  rw [psi_def, aBar_vSat hτ hb]
  ring

/-- Nonnegativity of the per-rotor readiness weight $\psi_i(v_i)$. -/
theorem psi_nonneg (V : ArticulatedMultirotor m n) (i : Fin n) (v_i : ℝ) : 0 ≤ V.psi i v_i := by
  rw [psi_def]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Strict positivity of $\psi_i(v_i)$ holds iff $v_i \neq 0$ and $\bar{a}_i(v_i) \neq 0$. -/
theorem psi_pos_iff (V : ArticulatedMultirotor m n) (i : Fin n) (v_i : ℝ) :
    0 < V.psi i v_i ↔ v_i ≠ 0 ∧ V.aBar i v_i ≠ 0 := by
  rw [psi_def]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl; simp at h
    · intro ha; simp [ha] at h
  · rintro ⟨hv, ha⟩
    exact mul_pos (sq_pos_of_ne_zero hv) (sq_pos_of_ne_zero ha)

/-- Closed-form derivative $\psi_i'(v_i)$ of the per-rotor readiness weight. -/
noncomputable def psiDeriv (V : ArticulatedMultirotor m n) (i : Fin n) (v_i : ℝ) : ℝ :=
  2 * v_i * V.aBar i v_i * (V.tauBar i - 3 * V.drag i * v_i ^ 2) / V.jm i

/-- Defining equation for `psiDeriv`. -/
theorem psiDeriv_def (V : ArticulatedMultirotor m n) (i : Fin n) (v_i : ℝ) :
    V.psiDeriv i v_i =
      2 * v_i * V.aBar i v_i * (V.tauBar i - 3 * V.drag i * v_i ^ 2) / V.jm i :=
  rfl

/-- `psiDeriv` is the derivative of `psi` with respect to the rotor spin rate. -/
theorem hasDerivAt_psi (V : ArticulatedMultirotor m n) (i : Fin n) (v_i : ℝ) :
    HasDerivAt (V.psi i) (V.psiDeriv i v_i) v_i := by
  have hx : HasDerivAt (fun t : ℝ ↦ t) 1 v_i := hasDerivAt_id v_i
  have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (1 * v_i + v_i * 1) v_i := by
    convert! hx.fun_mul hx using 1
    ext t
    exact sq t
  have ha : HasDerivAt (fun t : ℝ ↦ V.aBar i t)
      ((0 - V.drag i * (1 * v_i + v_i * 1)) / V.jm i) v_i := by
    convert! ((hasDerivAt_const v_i (V.tauBar i)).fun_sub
      (hx2.const_mul (V.drag i))).div_const (V.jm i) using 1
  have ha2 : HasDerivAt (fun t : ℝ ↦ (V.aBar i t) ^ 2)
      (((0 - V.drag i * (1 * v_i + v_i * 1)) / V.jm i) * V.aBar i v_i +
        V.aBar i v_i * ((0 - V.drag i * (1 * v_i + v_i * 1)) / V.jm i)) v_i := by
    convert! ha.fun_mul ha using 1
    ext t
    exact sq (V.aBar i t)
  convert! (hx2.fun_mul ha2) using 1
  simp only [psiDeriv_def, aBar_def]
  ring

/-- Closed-form `deriv` identity for the per-rotor readiness weight. -/
theorem deriv_psi (V : ArticulatedMultirotor m n) (i : Fin n) (v_i : ℝ) :
    deriv (V.psi i) v_i = V.psiDeriv i v_i :=
  (V.hasDerivAt_psi i v_i).deriv

@[simp]
theorem psiDeriv_zero (V : ArticulatedMultirotor m n) (i : Fin n) : V.psiDeriv i 0 = 0 := by
  simp [psiDeriv]

/-- At saturation speed $v_i^{\mathrm{sat}}$, $\psi_i'$ vanishes. -/
theorem psiDeriv_vSat {V : ArticulatedMultirotor m n} {i : Fin n}
    (hτ : 0 ≤ V.tauBar i) (hb : 0 < V.drag i) :
    V.psiDeriv i (V.vSat i) = 0 := by
  rw [psiDeriv_def, aBar_vSat hτ hb]
  ring

/-- At the optimal readiness speed $v_i^\star$, $\psi_i'$ vanishes. -/
theorem psiDeriv_vStar {V : ArticulatedMultirotor m n} {i : Fin n}
    (hτ : 0 ≤ V.tauBar i) (hb : 0 < V.drag i) :
    V.psiDeriv i (V.vStar i) = 0 := by
  rw [psiDeriv_def, vStar_sq hτ hb]
  have hne : V.drag i ≠ 0 := hb.ne'
  have hsub : V.tauBar i - 3 * V.drag i * (V.tauBar i / (3 * V.drag i)) = 0 := by
    field_simp
    ring
  rw [hsub]
  ring

end ActuatorDynamics

section WrenchAndJacobians

/-- Configuration-dependent allocation matrix $A(\alpha) \in \mathbb{R}^{m \times n}$. -/
def wrenchMat (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j i ↦ V.col i (α i) j

/-- Defining equation for `wrenchMat`. -/
theorem wrenchMat_def (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) :
    V.wrenchMat α = Matrix.of fun j i ↦ V.col i (α i) j :=
  rfl

@[simp, grind =]
theorem wrenchMat_apply (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) (j : Fin m) (i : Fin n) :
    V.wrenchMat α j i = V.col i (α i) j :=
  rfl

/-- Columnwise tilt derivative $A'(\alpha) \in \mathbb{R}^{m \times n}$ with columns
$\partial A_{\bullet i} / \partial \alpha_i$. -/
noncomputable def wrenchMatDeriv (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j i ↦ deriv (V.col i) (α i) j

/-- Defining equation for `wrenchMatDeriv`. -/
theorem wrenchMatDeriv_def (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) :
    V.wrenchMatDeriv α = Matrix.of fun j i ↦ deriv (V.col i) (α i) j :=
  rfl

@[simp, grind =]
theorem wrenchMatDeriv_apply (V : ArticulatedMultirotor m n) (α : Fin n → ℝ)
    (j : Fin m) (i : Fin n) :
    V.wrenchMatDeriv α j i = deriv (V.col i) (α i) j :=
  rfl

/-- Body wrench $w = A(\alpha)\phi(v) \in \mathbb{R}^m$. -/
def wrench (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) : Fin m → ℝ :=
  V.wrenchMat α *ᵥ phiVec v

/-- Defining equation for `wrench`. -/
theorem wrench_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.wrench v α = V.wrenchMat α *ᵥ phiVec v :=
  rfl

@[simp, grind =]
theorem wrench_apply (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (j : Fin m) :
    V.wrench v α j = ∑ i : Fin n, V.col i (α i) j * phi (v i) := by
  simp [wrench, Matrix.mulVec, dotProduct]

/-- Spin-rate wrench Jacobian $J_v(v, \alpha) = 2 A(\alpha)\mathrm{diag}(|v|)$. -/
def jacV (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (2 : ℝ) • (V.wrenchMat α * Matrix.diagonal fun i ↦ |v i|)

/-- Defining equation for `jacV`. -/
theorem jacV_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.jacV v α = (2 : ℝ) • (V.wrenchMat α * Matrix.diagonal fun i ↦ |v i|) :=
  rfl

@[simp, grind =]
theorem jacV_apply (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (j : Fin m) (i : Fin n) :
    V.jacV v α j i = 2 * V.col i (α i) j * |v i| := by
  simp [jacV, Matrix.mul_diagonal, mul_assoc]

/-- Tilt-angle wrench Jacobian $J_\alpha(v, \alpha) = A'(\alpha)\mathrm{diag}(\phi(v))$. -/
noncomputable def jacAlpha (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  V.wrenchMatDeriv α * Matrix.diagonal (phiVec v)

/-- Defining equation for `jacAlpha`. -/
theorem jacAlpha_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.jacAlpha v α = V.wrenchMatDeriv α * Matrix.diagonal (phiVec v) :=
  rfl

@[simp, grind =]
theorem jacAlpha_apply (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (j : Fin m) (i : Fin n) :
    V.jacAlpha v α j i = deriv (V.col i) (α i) j * phi (v i) := by
  simp [jacAlpha, Matrix.mul_diagonal]

/-- Control-affine wrench-rate input matrix $M(v, \alpha) = [J_v D_m \;\; \tau_s^{-1} J_\alpha]$
mapping $(\tau, \alpha_c)$ to $\dot{w}$. -/
noncomputable def inputMapM (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    Matrix (Fin m) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromCols
    (V.jacV v α * Matrix.diagonal (fun i ↦ (V.jm i)⁻¹))
    ((V.tauS)⁻¹ • V.jacAlpha v α)

/-- Defining equation for `inputMapM`. -/
theorem inputMapM_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.inputMapM v α =
      Matrix.fromCols
        (V.jacV v α * Matrix.diagonal (fun i ↦ (V.jm i)⁻¹))
        ((V.tauS)⁻¹ • V.jacAlpha v α) :=
  rfl

@[simp, grind =]
theorem inputMapM_apply_inl (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ)
    (j : Fin m) (i : Fin n) :
    V.inputMapM v α j (Sum.inl i) = 2 * V.col i (α i) j * |v i| * (V.jm i)⁻¹ := by
  simp [inputMapM, Matrix.mul_diagonal]

@[simp, grind =]
theorem inputMapM_apply_inr (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ)
    (j : Fin m) (i : Fin n) :
    V.inputMapM v α j (Sum.inr i) = (V.tauS)⁻¹ * (deriv (V.col i) (α i) j * phi (v i)) := by
  simp [inputMapM]

/-- Left-block entry formula for `inputMapM` in terms of `jacV`. -/
theorem inputMapM_apply_inl_eq (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ)
    (j : Fin m) (i : Fin n) :
    V.inputMapM v α j (Sum.inl i) = V.jacV v α j i * (V.jm i)⁻¹ := by
  simp

/-- Right-block entry formula for `inputMapM` in terms of `jacAlpha`. -/
theorem inputMapM_apply_inr_eq (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ)
    (j : Fin m) (i : Fin n) :
    V.inputMapM v α j (Sum.inr i) = (V.tauS)⁻¹ * V.jacAlpha v α j i := by
  simp

/-- Control-affine wrench-rate drift vector
$d(v,\alpha) = -J_v D_m (b \odot \phi(v)) - \tau_s^{-1} J_\alpha \alpha$. -/
noncomputable def driftVec (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) : Fin m → ℝ :=
  -(V.jacV v α *ᵥ fun i ↦ (V.jm i)⁻¹ * (V.drag i * phi (v i))) -
    (V.tauS)⁻¹ • (V.jacAlpha v α *ᵥ α)

/-- Defining equation for `driftVec`. -/
theorem driftVec_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.driftVec v α =
      -(V.jacV v α *ᵥ fun i ↦ (V.jm i)⁻¹ * (V.drag i * phi (v i))) -
        (V.tauS)⁻¹ • (V.jacAlpha v α *ᵥ α) :=
  rfl

/-- Control-affine equivalence: $M(v,\alpha)u + d(v,\alpha)$ equals
$J_v(v,\alpha)\dot{v} + J_\alpha(v,\alpha)\dot{\alpha}$ along the actuator dynamics. -/
theorem inputMapM_mulVec_add_driftVec (V : ArticulatedMultirotor m n) (v α τ αc : Fin n → ℝ) :
    V.inputMapM v α *ᵥ Sum.elim τ αc + V.driftVec v α =
      V.jacV v α *ᵥ (fun i ↦ V.motorAccel v τ i) +
        V.jacAlpha v α *ᵥ (fun i ↦ V.servoRate α αc i) := by
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    inputMapM_apply_inl_eq, inputMapM_apply_inr_eq, driftVec_def, motorAccel_def, servoRate_def,
    div_eq_mul_inv, Finset.mul_sum]
  simp only [← Finset.sum_neg_distrib, sub_eq_add_neg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end WrenchAndJacobians

section CoMetricsAndCertificate

private lemma mul_diagonal_mul_transpose_eq_sum_vecMulVec
    (B : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ) :
    B * Matrix.diagonal d * Bᵀ =
      ∑ i : Fin n, d i • Matrix.vecMulVec (fun j ↦ B j i) (fun j ↦ B j i) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma posSemidef_mul_diagonal_mul_transpose
    (B : Matrix (Fin m) (Fin n) ℝ) {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (B * Matrix.diagonal d * Bᵀ).PosSemidef := by
  have hdiag : (Matrix.diagonal d).PosSemidef := Matrix.PosSemidef.diagonal hd
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same B

/-- Diagonal motor acceleration capacity weight matrix $W(v) = \mathrm{diag}(\bar{a}_i(v_i)^2)$. -/
noncomputable def motorWeightMat (V : ArticulatedMultirotor m n) (v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ (V.aBar i (v i)) ^ 2

/-- Defining equation for `motorWeightMat`. -/
theorem motorWeightMat_def (V : ArticulatedMultirotor m n) (v : Fin n → ℝ) :
    V.motorWeightMat v = Matrix.diagonal fun i ↦ (V.aBar i (v i)) ^ 2 :=
  rfl

/-- Diagonal matrix $\Psi(v) = \mathrm{diag}(\psi_i(v_i))$ of per-rotor readiness weights. -/
noncomputable def psiDiag (V : ArticulatedMultirotor m n) (v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ V.psi i (v i)

/-- Defining equation for `psiDiag`. -/
theorem psiDiag_def (V : ArticulatedMultirotor m n) (v : Fin n → ℝ) :
    V.psiDiag v = Matrix.diagonal fun i ↦ V.psi i (v i) :=
  rfl

/-- Motor-only readiness co-metric $D(v, \alpha) = J_v(v,\alpha) W(v) J_v(v,\alpha)^{\!\top}$. -/
noncomputable def coMetric (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  V.jacV v α * V.motorWeightMat v * (V.jacV v α)ᵀ

/-- Defining equation for `coMetric`. -/
theorem coMetric_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.coMetric v α = V.jacV v α * V.motorWeightMat v * (V.jacV v α)ᵀ :=
  rfl

/-- Factorization $D(v,\alpha) = 4 A(\alpha)\Psi(v)A(\alpha)^{\!\top}$. -/
theorem coMetric_eq_four_mul_psi (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.coMetric v α = (4 : ℝ) • (V.wrenchMat α * V.psiDiag v * (V.wrenchMat α)ᵀ) := by
  have hdiag :
      (Matrix.diagonal fun i ↦ |v i|) * V.motorWeightMat v * (Matrix.diagonal fun i ↦ |v i|) =
        V.psiDiag v := by
    rw [motorWeightMat_def, psiDiag_def, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    rw [psi_def, mul_comm |v i|, mul_assoc, ← sq, sq_abs]
    ring
  calc
    V.coMetric v α =
        ((2 : ℝ) • (V.wrenchMat α * Matrix.diagonal fun i ↦ |v i|)) * V.motorWeightMat v *
          ((2 : ℝ) • (Matrix.diagonal (fun i ↦ |v i|) * (V.wrenchMat α)ᵀ)) := by
      rw [coMetric_def, jacV_def, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.diagonal_transpose]
    _ = ((2 : ℝ) * 2) •
          (V.wrenchMat α *
            ((Matrix.diagonal fun i ↦ |v i|) * V.motorWeightMat v *
              (Matrix.diagonal fun i ↦ |v i|)) * (V.wrenchMat α)ᵀ) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    _ = (4 : ℝ) • (V.wrenchMat α * V.psiDiag v * (V.wrenchMat α)ᵀ) := by
      norm_num [hdiag]

/-- Rank-one sum decomposition
$D(v,\alpha) = \sum_i 4\psi_i(v_i) A_{\bullet i}A_{\bullet i}^{\top}$. -/
theorem coMetric_eq_sum_vecMulVec (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.coMetric v α =
      ∑ i : Fin n,
        (4 * V.psi i (v i)) •
          Matrix.vecMulVec (fun j ↦ V.wrenchMat α j i) (fun j ↦ V.wrenchMat α j i) := by
  rw [coMetric_eq_four_mul_psi, psiDiag_def,
    mul_diagonal_mul_transpose_eq_sum_vecMulVec (V.wrenchMat α) (fun i ↦ V.psi i (v i)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]

/-- The motor-only readiness co-metric $D(v,\alpha)$ is always positive semidefinite. -/
theorem coMetric_posSemidef (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    (V.coMetric v α).PosSemidef := by
  rw [coMetric_def, motorWeightMat_def]
  exact posSemidef_mul_diagonal_mul_transpose (V.jacV v α) (fun i ↦ sq_nonneg _)

/-- The motor-only readiness co-metric $D(v,\alpha)$ is Hermitian (symmetric). -/
theorem coMetric_isHermitian (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    (V.coMetric v α).IsHermitian :=
  (V.coMetric_posSemidef v α).isHermitian

/-- Servo authority weight $\rho_i(v_i) = \bar{u}^2 \phi(v_i)^2$. -/
def artWeight (V : ArticulatedMultirotor m n) (v_i : ℝ) : ℝ :=
  V.uBar ^ 2 * (phi v_i) ^ 2

/-- Defining equation for `artWeight`. -/
theorem artWeight_def (V : ArticulatedMultirotor m n) (v_i : ℝ) :
    V.artWeight v_i = V.uBar ^ 2 * (phi v_i) ^ 2 :=
  rfl

/-- Nonnegativity of the servo authority weight $\rho_i(v_i)$. -/
theorem artWeight_nonneg (V : ArticulatedMultirotor m n) (v_i : ℝ) : 0 ≤ V.artWeight v_i :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Servo-augmented co-metric
$D_{\mathrm{art}}(v,\alpha) = D(v,\alpha) + A'(\alpha)\mathrm{diag}(\rho_i(v_i))A'(\alpha)^{\top}$.
-/
noncomputable def coMetricArt (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  V.coMetric v α +
    V.wrenchMatDeriv α * Matrix.diagonal (fun i ↦ V.artWeight (v i)) * (V.wrenchMatDeriv α)ᵀ

/-- Defining equation for `coMetricArt`. -/
theorem coMetricArt_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.coMetricArt v α =
      V.coMetric v α +
        V.wrenchMatDeriv α * Matrix.diagonal (fun i ↦ V.artWeight (v i)) *
          (V.wrenchMatDeriv α)ᵀ :=
  rfl

/-- Decomposition $D_{\mathrm{art}} = D + \sum_i \rho_i A'_{\bullet i} A'^{\top}_{\bullet i}$. -/
theorem coMetricArt_eq_sum_vecMulVec (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.coMetricArt v α =
      V.coMetric v α +
        ∑ i : Fin n,
          V.artWeight (v i) •
            Matrix.vecMulVec
              (fun j ↦ V.wrenchMatDeriv α j i) (fun j ↦ V.wrenchMatDeriv α j i) := by
  rw [coMetricArt_def, mul_diagonal_mul_transpose_eq_sum_vecMulVec]

/-- The Loewner difference $D_{\mathrm{art}}(v,\alpha) - D(v,\alpha)$ is positive semidefinite. -/
theorem coMetricArt_sub_coMetric_posSemidef (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    (V.coMetricArt v α - V.coMetric v α).PosSemidef := by
  rw [coMetricArt_def, add_sub_cancel_left]
  exact posSemidef_mul_diagonal_mul_transpose (V.wrenchMatDeriv α)
    (fun i ↦ V.artWeight_nonneg (v i))

/-- The servo-augmented co-metric $D_{\mathrm{art}}(v,\alpha)$ is positive semidefinite. -/
theorem coMetricArt_posSemidef (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    (V.coMetricArt v α).PosSemidef := by
  rw [coMetricArt_def]
  exact (V.coMetric_posSemidef v α).add
    (posSemidef_mul_diagonal_mul_transpose (V.wrenchMatDeriv α)
      (fun i ↦ V.artWeight_nonneg (v i)))

/-- Positive definiteness of $D(v,\alpha)$ implies positive definiteness of
$D_{\mathrm{art}}(v,\alpha)$. -/
theorem coMetricArt_posDef_of_posDef {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) :
    (V.coMetricArt v α).PosDef := by
  rw [coMetricArt_def]
  exact hD.add_posSemidef
    (posSemidef_mul_diagonal_mul_transpose (V.wrenchMatDeriv α)
      (fun i ↦ V.artWeight_nonneg (v i)))

/-- Admissible motor spin-acceleration box
$\mathcal{B}_{\bar{a}}(v) = \{\xi : |\xi_i| \le \bar{a}_i(v_i)\}$. -/
noncomputable def motorRateBox (V : ArticulatedMultirotor m n) (v : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {ξ | ∀ i, |ξ i| ≤ V.aBar i (v i)}

/-- Defining equation for `motorRateBox`. -/
theorem motorRateBox_def (V : ArticulatedMultirotor m n) (v : Fin n → ℝ) :
    V.motorRateBox v = {ξ | ∀ i, |ξ i| ≤ V.aBar i (v i)} :=
  rfl

@[simp, grind =]
theorem mem_motorRateBox_iff (V : ArticulatedMultirotor m n) (v ξ : Fin n → ℝ) :
    ξ ∈ V.motorRateBox v ↔ ∀ i, |ξ i| ≤ V.aBar i (v i) :=
  Iff.rfl

/-- Inner achievable wrench-rate ellipsoid
$\mathcal{E}(v,\alpha) = \{J_v(v,\alpha)\mathrm{diag}(\bar{a}_i)\zeta : \|\zeta\|_2 \le 1\}$. -/
noncomputable def achievableEllipsoid (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    Set (Fin m → ℝ) :=
  {y | ∃ ζ : EuclideanSpace ℝ (Fin n),
    ‖ζ‖ ≤ 1 ∧ y = V.jacV v α *ᵥ fun i ↦ V.aBar i (v i) * ζ i}

/-- Defining equation for `achievableEllipsoid`. -/
theorem achievableEllipsoid_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.achievableEllipsoid v α =
      {y | ∃ ζ : EuclideanSpace ℝ (Fin n),
        ‖ζ‖ ≤ 1 ∧ y = V.jacV v α *ᵥ fun i ↦ V.aBar i (v i) * ζ i} :=
  rfl

@[simp, grind =]
theorem mem_achievableEllipsoid_iff (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ)
    (y : Fin m → ℝ) :
    y ∈ V.achievableEllipsoid v α ↔
      ∃ ζ : EuclideanSpace ℝ (Fin n),
        ‖ζ‖ ≤ 1 ∧ y = V.jacV v α *ᵥ fun i ↦ V.aBar i (v i) * ζ i :=
  Iff.rfl

/-- Whenever $\bar{a}_i(v_i) \ge 0$ for all $i$, the inner ellipsoid $\mathcal{E}(v,\alpha)$ is
contained in the $J_v(v,\alpha)$-image of the motor-rate box $\mathcal{B}_{\bar{a}}(v)$. -/
theorem achievableEllipsoid_subset_image_motorRateBox {V : ArticulatedMultirotor m n}
    {v α : Fin n → ℝ} (ha : ∀ i, 0 ≤ V.aBar i (v i)) :
    V.achievableEllipsoid v α ⊆ (fun ξ ↦ V.jacV v α *ᵥ ξ) '' V.motorRateBox v := by
  rintro y ⟨ζ, hζ, rfl⟩
  refine ⟨fun i ↦ V.aBar i (v i) * ζ i, ?_, rfl⟩
  intro i
  have hcoord : |ζ i| ≤ ‖ζ‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ζ i
  calc
    |V.aBar i (v i) * ζ i| = V.aBar i (v i) * |ζ i| := by rw [abs_mul, abs_of_nonneg (ha i)]
    _ ≤ V.aBar i (v i) * 1 := mul_le_mul_of_nonneg_left (hcoord.trans hζ) (ha i)
    _ = V.aBar i (v i) := mul_one _

/-- Scalar readiness level $L(v,\alpha) = \ln\det D(v,\alpha)$. -/
noncomputable def readinessLevel (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) : ℝ :=
  Real.log (V.coMetric v α).det

/-- Defining equation for `readinessLevel`. -/
theorem readinessLevel_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.readinessLevel v α = Real.log (V.coMetric v α).det :=
  rfl

/-- Extended-real readiness level taking value `⊥` ($-\infty$) when $D(v,\alpha)$ is not positive
definite. -/
noncomputable def readinessLevelWithBot (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    WithBot ℝ :=
  @ite _ ((V.coMetric v α).PosDef) (Classical.propDecidable _)
    (V.readinessLevel v α : WithBot ℝ) ⊥

/-- Defining equation for `readinessLevelWithBot`. -/
theorem readinessLevelWithBot_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.readinessLevelWithBot v α =
      @ite _ ((V.coMetric v α).PosDef) (Classical.propDecidable _)
        (V.readinessLevel v α : WithBot ℝ) ⊥ :=
  rfl

@[simp, grind =]
theorem readinessLevelWithBot_of_posDef {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) :
    V.readinessLevelWithBot v α = (V.readinessLevel v α : WithBot ℝ) := by
  simp [readinessLevelWithBot, hD]

@[simp, grind =]
theorem readinessLevelWithBot_of_not_posDef {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : ¬ (V.coMetric v α).PosDef) :
    V.readinessLevelWithBot v α = ⊥ := by
  simp [readinessLevelWithBot, hD]

/-- Servo-augmented readiness level
$L_{\mathrm{art}}(v,\alpha) = \ln\det D_{\mathrm{art}}(v,\alpha)$. -/
noncomputable def readinessLevelArt (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) : ℝ :=
  Real.log (V.coMetricArt v α).det

/-- Defining equation for `readinessLevelArt`. -/
theorem readinessLevelArt_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.readinessLevelArt v α = Real.log (V.coMetricArt v α).det :=
  rfl

/-- Extended-real servo-augmented readiness level taking value `⊥` ($-\infty$) when
$D_{\mathrm{art}}(v,\alpha)$ is not positive definite. -/
noncomputable def readinessLevelArtWithBot (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    WithBot ℝ :=
  @ite _ ((V.coMetricArt v α).PosDef) (Classical.propDecidable _)
    (V.readinessLevelArt v α : WithBot ℝ) ⊥

/-- Defining equation for `readinessLevelArtWithBot`. -/
theorem readinessLevelArtWithBot_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.readinessLevelArtWithBot v α =
      @ite _ ((V.coMetricArt v α).PosDef) (Classical.propDecidable _)
        (V.readinessLevelArt v α : WithBot ℝ) ⊥ :=
  rfl

@[simp, grind =]
theorem readinessLevelArtWithBot_of_posDef {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetricArt v α).PosDef) :
    V.readinessLevelArtWithBot v α = (V.readinessLevelArt v α : WithBot ℝ) := by
  simp [readinessLevelArtWithBot, hD]

@[simp, grind =]
theorem readinessLevelArtWithBot_of_not_posDef {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : ¬ (V.coMetricArt v α).PosDef) :
    V.readinessLevelArtWithBot v α = ⊥ := by
  simp [readinessLevelArtWithBot, hD]

/-- Shifted safety barrier $h(v,\alpha) = L(v,\alpha) - \ell_{\min}$. -/
noncomputable def barrier (V : ArticulatedMultirotor m n) (lmin : ℝ) (v α : Fin n → ℝ) : ℝ :=
  V.readinessLevel v α - lmin

/-- Defining equation for `barrier`. -/
theorem barrier_def (V : ArticulatedMultirotor m n) (lmin : ℝ) (v α : Fin n → ℝ) :
    V.barrier lmin v α = V.readinessLevel v α - lmin :=
  rfl

/-- Rotor leverage $s_i = A_{\bullet i}^{\!\top} D(v,\alpha)^{-1} A_{\bullet i}$. -/
noncomputable def rotorLeverage (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  (fun j ↦ V.wrenchMat α j i) ⬝ᵥ ((V.coMetric v α)⁻¹ *ᵥ fun j ↦ V.wrenchMat α j i)

/-- Defining equation for `rotorLeverage`. -/
theorem rotorLeverage_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (i : Fin n) :
    V.rotorLeverage v α i =
      (fun j ↦ V.wrenchMat α j i) ⬝ᵥ ((V.coMetric v α)⁻¹ *ᵥ fun j ↦ V.wrenchMat α j i) :=
  rfl

/-- Nonnegativity of the rotor leverage $s_i$. -/
theorem rotorLeverage_nonneg (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (i : Fin n) :
    0 ≤ V.rotorLeverage v α i := by
  have hinv : (V.coMetric v α)⁻¹.PosSemidef := (V.coMetric_posSemidef v α).inv
  simpa [rotorLeverage_def] using hinv.dotProduct_mulVec_nonneg (fun j ↦ V.wrenchMat α j i)

/-- Tilt cross-leverage $c_i = A_{\bullet i}^{\!\top} D(v,\alpha)^{-1} A'_{\bullet i}$. -/
noncomputable def tiltCrossLeverage (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  (fun j ↦ V.wrenchMat α j i) ⬝ᵥ ((V.coMetric v α)⁻¹ *ᵥ fun j ↦ V.wrenchMatDeriv α j i)

/-- Defining equation for `tiltCrossLeverage`. -/
theorem tiltCrossLeverage_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (i : Fin n) :
    V.tiltCrossLeverage v α i =
      (fun j ↦ V.wrenchMat α j i) ⬝ᵥ
        ((V.coMetric v α)⁻¹ *ᵥ fun j ↦ V.wrenchMatDeriv α j i) :=
  rfl

/-- Capacity-weighted leverage score $\sigma_i = 4 \psi_i(v_i) s_i$. -/
noncomputable def leverageScore (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  4 * V.psi i (v i) * V.rotorLeverage v α i

/-- Defining equation for `leverageScore`. -/
theorem leverageScore_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (i : Fin n) :
    V.leverageScore v α i = 4 * V.psi i (v i) * V.rotorLeverage v α i :=
  rfl

/-- Nonnegativity of the leverage score $\sigma_i$. -/
theorem leverageScore_nonneg (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (i : Fin n) :
    0 ≤ V.leverageScore v α i :=
  mul_nonneg (mul_nonneg (by norm_num) (V.psi_nonneg i (v i))) (V.rotorLeverage_nonneg v α i)

/-- Rotor dropout gap $\Delta_i = -\ln(1 - \sigma_i)$. -/
noncomputable def dropoutGap (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (i : Fin n) : ℝ :=
  -Real.log (1 - V.leverageScore v α i)

/-- Defining equation for `dropoutGap`. -/
theorem dropoutGap_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (i : Fin n) :
    V.dropoutGap v α i = -Real.log (1 - V.leverageScore v α i) :=
  rfl

end CoMetricsAndCertificate

end ArticulatedMultirotor

end Papers.arxiv_2609_21580
