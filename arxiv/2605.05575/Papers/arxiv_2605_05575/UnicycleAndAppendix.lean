module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Dokania, Yashwanth Kumar Nakka,
   "Maximal Controlled Invariant-MPC: Enhancing Feasibility and Reducing Conservatism through
   Terminal CBF Constraint in Safety-Critical Control", arXiv:2605.05575 (v1),
   https://arxiv.org/abs/2605.05575. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2605_05575.FeasibilityAndReachability

/-!
# Nonholonomic Unicycle CBF Certification, Reference Loop, and 1D Double Integrator Comparison

Formalizes Section V and the Appendix of Tanmay Dokania
and Yashwanth Kumar Nakka, *Maximal Controlled Invariant-MPC: Enhancing Feasibility and Reducing
Conservatism through Terminal CBF Constraint in Safety-Critical Control* (`arXiv:2605.05575v1`):

1. **5D Discrete-Time Nonholonomic Unicycle Dynamics**:
   state $\mathbf{x} = [x, y, \theta, v, \omega]^\top \in \mathbb{R}^5$ (`UnicycleState`),
   acceleration input $\mathbf{u} = [a, \alpha]^\top \in [-a_m, a_m] \times [-\alpha_m, \alpha_m]$
   (`UnicycleControl`, `unicycleControlSet`), and discretized dynamics `unicycleStep` (Eq. (33)).
2. **Circular Obstacle Distance, Stopping-Distance CBF, and Squared Equivalents**:
   signed distance $d(\mathbf{x}) = \sqrt{x^2 + y^2} - r_0$ (`unicycleDist`, Eq. (34)),
   stopping-distance barrier $h(\mathbf{x}) = \sqrt{x^2 + y^2} - r_0 - \frac{v^2}{2 a_m}$
   (`unicycleCBF`, Eq. (35)), compatibility $h(\mathbf{x}) \ge 0 \implies d(\mathbf{x}) \ge 0$
   (`unicycle_isCompatibleCBF`), squared surrogates $d'(\mathbf{x})$ and $h'(\mathbf{x})$
   (`unicycleDistSq`, `unicycleCBFSq`, Eq. (37) `\label{eq:sim_cbf}`), and exact $0$-superlevel
   equivalences $d(\mathbf{x}) \ge 0 \iff d'(\mathbf{x}) \ge 0$ and
   $h(\mathbf{x}) \ge 0 \iff h'(\mathbf{x}) \ge 0$.
3. **Recovery Control Law and Unconditional Discrete-Time CBF Proof (Eq. (36))**:
   recovery control law $\pi_s$ (`unicycleRecoveryAccel`, `unicycleRecoveryControl`), proof via the
   2D reverse triangle inequality that $h(f(\mathbf{x}, \pi_s(\mathbf{x}))) \ge h(\mathbf{x})$ for
   all $\mathbf{x} \in \mathbb{R}^5$ (`unicycleCBF_le_unicycleStep_recovery`), proof that
   `unicycleCBF` is a valid discrete-time CBF and its $0$-superlevel set is controlled invariant
   (`unicycle_isDiscreteCBF`, `unicycle_isControlledInvariant_safeSet`), and concrete
   intended-domain instantiation of recursive feasibility, infinite-horizon safety, and
   reachability enhancement on the 5D unicycle (`unicycle_mpcMCI_guarantees`).
4. **Position-Grid Slice and Reference Loop in the Unsafe CBF Region**:
   sampled slice $\mathcal{X}_{\theta_0, v_0, \omega_0}$ (`unicycleSlice`, Eq. (38)) and reference
   loop trajectory $(x_r(t), y_r(t)) = (r_r \cos(2\pi t / t_r), r_r \sin(2\pi t / t_r))$
   (`unicycleRefState`, Eq. (39)), with proof that for $r_0 = 1, a_m = 1, r_r = 1.1, v = 0.69$,
   every reference loop state satisfies $d = 0.1 > 0$ (strictly collision-free) and
   $h = -0.13805 < 0$ (strictly inside the CBF-unsafe region $\mathcal{X} \setminus
   \mathcal{X}_{\mathrm{safe}}$).
5. **Appendix: 1D Double Integrator Comparison**:
   discrete-time 1D double integrator (`DoubleIntegratorState`, `doubleIntegratorStep`), proof that
   $h(\mathbf{x}) = x - \alpha$ is a valid discrete-time CBF under $|u_t| \le u_{\max}$ and
   $|v_t| \le \frac{1}{2} u_{\max}$ (`doubleIntegrator_isDiscreteCBF`), and proof on the numerical
   benchmark ($x_0 = 0.1, v_0 = -0.7, u_{\max} = 1.5, \alpha = 0.2, N = 2$) that MPC-MCI is
   feasible while enforcing the CBF at the last two steps ($k = 0, 1$) requires
   $\frac{1}{2} u_0 \ge 0.8$ and is strictly infeasible (`appendix_mpcMCI_trajectory_values`,
   `appendix_twoStepCBF_infeasible`, `appendix_strict_reachability_separation`).

## Main declarations

- `Papers.arxiv_2605_05575.UnicycleState`, `Papers.arxiv_2605_05575.UnicycleControl`,
  `Papers.arxiv_2605_05575.unicycleControlSet`, `Papers.arxiv_2605_05575.unicycleStep`.
- `Papers.arxiv_2605_05575.unicycleDist`, `Papers.arxiv_2605_05575.unicycleCBF`,
  `Papers.arxiv_2605_05575.unicycle_isCompatibleCBF`,
  `Papers.arxiv_2605_05575.unicycleDistSq`, `Papers.arxiv_2605_05575.unicycleCBFSq`,
  `Papers.arxiv_2605_05575.unicycleDist_nonneg_iff_unicycleDistSq_nonneg`,
  `Papers.arxiv_2605_05575.unicycleCBF_nonneg_iff_unicycleCBFSq_nonneg`.
- `Papers.arxiv_2605_05575.unicycleRecoveryAccel`,
  `Papers.arxiv_2605_05575.unicycleRecoveryControl`,
  `Papers.arxiv_2605_05575.unicycleRecoveryControl_mem_unicycleControlSet`,
  `Papers.arxiv_2605_05575.unicycleCBF_le_unicycleStep_recovery`,
  `Papers.arxiv_2605_05575.unicycle_isDiscreteCBF`,
  `Papers.arxiv_2605_05575.unicycle_isControlledInvariant_safeSet`,
  `Papers.arxiv_2605_05575.unicycle_mpcMCI_guarantees`.
- `Papers.arxiv_2605_05575.unicycleSlice`, `Papers.arxiv_2605_05575.unicycleRefState`,
  `Papers.arxiv_2605_05575.unicycleRefState_dist_pos_and_cbf_neg`.
- `Papers.arxiv_2605_05575.DoubleIntegratorState`,
  `Papers.arxiv_2605_05575.doubleIntegratorStep`,
  `Papers.arxiv_2605_05575.doubleIntegratorStateSet`,
  `Papers.arxiv_2605_05575.doubleIntegratorControlSet`,
  `Papers.arxiv_2605_05575.doubleIntegratorDist`,
  `Papers.arxiv_2605_05575.doubleIntegratorCBF`,
  `Papers.arxiv_2605_05575.doubleIntegrator_isDiscreteCBF`,
  `Papers.arxiv_2605_05575.appendix_mpcMCI_trajectory_values`,
  `Papers.arxiv_2605_05575.appendix_mpcMCI_feasible_with_vel_bound`,
  `Papers.arxiv_2605_05575.appendix_twoStepCBF_step_zero_iff`,
  `Papers.arxiv_2605_05575.appendix_twoStepCBF_infeasible`,
  `Papers.arxiv_2605_05575.appendix_strict_reachability_separation`.

## Source correspondence

In `main.tex` (`arXiv:2605.05575v1`):
- `\label{sec:sim}`, Eq. (33) (lines 528–542): `UnicycleState`, `UnicycleControl`,
  `unicycleControlSet`, `unicycleStep`.
- Section V.A, Eqs. (34)–(37), `\label{eq:sim_cbf}` (lines 543–565): `unicycleDist`,
  `unicycleCBF`, `unicycle_isCompatibleCBF`, `unicycleDistSq`, `unicycleCBFSq`,
  `unicycleDist_nonneg_iff_unicycleDistSq_nonneg`, `unicycleCBF_nonneg_iff_unicycleCBFSq_nonneg`,
  `unicycleRecoveryAccel`, `unicycleRecoveryControl`,
  `unicycleRecoveryControl_mem_unicycleControlSet`, `unicycleCBF_le_unicycleStep_recovery`,
  `unicycle_isDiscreteCBF`, `unicycle_isControlledInvariant_safeSet`, `unicycle_mpcMCI_guarantees`.
- Section V.B & V.C, Eqs. (38)–(39) (lines 566–625): `unicycleSlice`, `unicycleRefState`,
  `unicycleRefState_dist_pos_and_cbf_neg`.
- `\label{appen:com}` (lines 632–683): `DoubleIntegratorState`, `doubleIntegratorStep`,
  `doubleIntegratorStateSet`, `doubleIntegratorControlSet`, `doubleIntegratorDist`,
  `doubleIntegratorCBF`, `doubleIntegrator_isDiscreteCBF`, `appendix_mpcMCI_trajectory_values`,
  `appendix_mpcMCI_feasible_with_vel_bound`, `appendix_twoStepCBF_step_zero_iff`,
  `appendix_twoStepCBF_infeasible`, `appendix_strict_reachability_separation`.

## Formalization Notes

- In Section V.A, Eq. (36) (lines 554–559), the outer branch thresholds of the piecewise recovery
  acceleration $a_s$ are printed as $v > a_m \Delta t$ and $v < -a_m \Delta t$ while the middle
  branch is $-\frac{1}{2} a_m \Delta t \le v \le \frac{1}{2} a_m \Delta t$, leaving the intervals
  $\frac{1}{2} a_m \Delta t < |v| \le a_m \Delta t$ uncovered (`erratum_unicycle_recovery_gap`).
  Matching the outer thresholds to the middle branch endpoints $\pm \frac{1}{2} a_m \Delta t$
  (`unicycleRecoveryAccel`) makes $\pi_s$ total and continuous on $\mathbb{R}^5$, bounded in
  $[-a_m, a_m] \times [-\alpha_m, \alpha_m]$, and satisfies
  $h(f(\mathbf{x}, \pi_s(\mathbf{x}))) \ge h(\mathbf{x})$ for all $\mathbf{x} \in \mathbb{R}^5$
  (`unicycleCBF_le_unicycleStep_recovery`).
-/

@[expose] public section

namespace Papers.arxiv_2605_05575

/-! ### Section V: 5D Discrete-Time Nonholonomic Unicycle Dynamics -/

section UnicycleModel

/-- State vector $\mathbf{x} = [x, y, \theta, v, \omega]^\top \in \mathbb{R}^5$ of the
discrete-time nonholonomic unicycle system, consisting of planar position $(x, y)$, heading angle
$\theta$, linear velocity $v$, and angular velocity $\omega$. -/
@[ext]
structure UnicycleState where
  /-- Planar $x$-coordinate. -/
  x : ℝ
  /-- Planar $y$-coordinate. -/
  y : ℝ
  /-- Heading angle $\theta$. -/
  θ : ℝ
  /-- Linear velocity $v$. -/
  v : ℝ
  /-- Angular velocity $\omega$. -/
  ω : ℝ

/-- Control input vector $\mathbf{u} = [a, \alpha]^\top \in \mathbb{R}^2$ of the discrete-time
unicycle system, consisting of linear acceleration $a$ and angular acceleration $\alpha$. -/
@[ext]
structure UnicycleControl where
  /-- Linear acceleration $a$. -/
  a : ℝ
  /-- Angular acceleration $\alpha$. -/
  α : ℝ

/-- Admissible box-constrained control set
$\mathcal{U} = [-a_m, a_m] \times [-\alpha_m, \alpha_m]$ for the unicycle system. -/
def unicycleControlSet (a_m α_m : ℝ) : Set UnicycleControl :=
  {u | u.a ∈ Set.Icc (-a_m) a_m ∧ u.α ∈ Set.Icc (-α_m) α_m}

/-- Definitional characterization of `unicycleControlSet`. -/
theorem unicycleControlSet_def (a_m α_m : ℝ) :
    unicycleControlSet a_m α_m =
      {u | u.a ∈ Set.Icc (-a_m) a_m ∧ u.α ∈ Set.Icc (-α_m) α_m} := rfl

@[simp, grind =]
lemma mem_unicycleControlSet_iff {a_m α_m : ℝ} {u : UnicycleControl} :
    u ∈ unicycleControlSet a_m α_m ↔
      (-a_m ≤ u.a ∧ u.a ≤ a_m) ∧ (-α_m ≤ u.α ∧ u.α ≤ α_m) := Iff.rfl

/-- Discretized nonholonomic unicycle dynamics $\mathbf{x}_{n+1} = f(\mathbf{x}_n, \mathbf{u}_n)$
with sampling time $\Delta t$ (Eq. (33)). -/
noncomputable def unicycleStep (Δt : ℝ) (s : UnicycleState) (u : UnicycleControl) :
    UnicycleState where
  x := s.x + Real.cos s.θ * (s.v * Δt + 1 / 2 * u.a * Δt ^ 2)
  y := s.y + Real.sin s.θ * (s.v * Δt + 1 / 2 * u.a * Δt ^ 2)
  θ := s.θ + s.ω * Δt
  v := s.v + u.a * Δt
  ω := s.ω + u.α * Δt

/-- Definitional characterization of `unicycleStep`. -/
theorem unicycleStep_def (Δt : ℝ) (s : UnicycleState) (u : UnicycleControl) :
    unicycleStep Δt s u =
      ⟨s.x + Real.cos s.θ * (s.v * Δt + 1 / 2 * u.a * Δt ^ 2),
       s.y + Real.sin s.θ * (s.v * Δt + 1 / 2 * u.a * Δt ^ 2),
       s.θ + s.ω * Δt,
       s.v + u.a * Δt,
       s.ω + u.α * Δt⟩ := rfl

@[simp, grind =]
lemma unicycleStep_x (Δt : ℝ) (s : UnicycleState) (u : UnicycleControl) :
    (unicycleStep Δt s u).x = s.x + Real.cos s.θ * (s.v * Δt + 1 / 2 * u.a * Δt ^ 2) := rfl

@[simp, grind =]
lemma unicycleStep_y (Δt : ℝ) (s : UnicycleState) (u : UnicycleControl) :
    (unicycleStep Δt s u).y = s.y + Real.sin s.θ * (s.v * Δt + 1 / 2 * u.a * Δt ^ 2) := rfl

@[simp, grind =]
lemma unicycleStep_θ (Δt : ℝ) (s : UnicycleState) (u : UnicycleControl) :
    (unicycleStep Δt s u).θ = s.θ + s.ω * Δt := rfl

@[simp, grind =]
lemma unicycleStep_v (Δt : ℝ) (s : UnicycleState) (u : UnicycleControl) :
    (unicycleStep Δt s u).v = s.v + u.a * Δt := rfl

@[simp, grind =]
lemma unicycleStep_ω (Δt : ℝ) (s : UnicycleState) (u : UnicycleControl) :
    (unicycleStep Δt s u).ω = s.ω + u.α * Δt := rfl

/-! ### Section V.A: Obstacle Distance, Stopping-Distance CBF, and Squared Surrogates -/

/-- Circular obstacle signed distance function
$d(\mathbf{x}) = \sqrt{x^2 + y^2} - r_0$ for an obstacle of radius $r_0$ centered at the origin
$(0, 0)$ (Eq. (34)). -/
noncomputable def unicycleDist (r₀ : ℝ) (s : UnicycleState) : ℝ :=
  Real.sqrt (s.x ^ 2 + s.y ^ 2) - r₀

/-- Definitional characterization of `unicycleDist`. -/
theorem unicycleDist_def (r₀ : ℝ) (s : UnicycleState) :
    unicycleDist r₀ s = Real.sqrt (s.x ^ 2 + s.y ^ 2) - r₀ := rfl

@[simp, grind =]
lemma unicycleDist_apply (r₀ : ℝ) (s : UnicycleState) :
    unicycleDist r₀ s = Real.sqrt (s.x ^ 2 + s.y ^ 2) - r₀ := rfl

/-- Stopping-distance control barrier function
$h(\mathbf{x}) = \sqrt{x^2 + y^2} - r_0 - \frac{v^2}{2 a_m}$ for the unicycle system with obstacle
radius $r_0$ and linear acceleration bound $a_m$ (Eq. (35)). -/
noncomputable def unicycleCBF (r₀ a_m : ℝ) (s : UnicycleState) : ℝ :=
  Real.sqrt (s.x ^ 2 + s.y ^ 2) - r₀ - s.v ^ 2 / (2 * a_m)

/-- Definitional characterization of `unicycleCBF`. -/
theorem unicycleCBF_def (r₀ a_m : ℝ) (s : UnicycleState) :
    unicycleCBF r₀ a_m s = Real.sqrt (s.x ^ 2 + s.y ^ 2) - r₀ - s.v ^ 2 / (2 * a_m) := rfl

@[simp, grind =]
lemma unicycleCBF_apply (r₀ a_m : ℝ) (s : UnicycleState) :
    unicycleCBF r₀ a_m s = Real.sqrt (s.x ^ 2 + s.y ^ 2) - r₀ - s.v ^ 2 / (2 * a_m) := rfl

/-- For $a_m > 0$, `unicycleCBF r₀ a_m` and `unicycleDist r₀` satisfy the compatibility condition
$h(\mathbf{x}) \ge 0 \implies d(\mathbf{x}) \ge 0$ on $\mathbb{R}^5$. -/
theorem unicycle_isCompatibleCBF (r₀ : ℝ) {a_m : ℝ} (ha : 0 < a_m) :
    IsCompatibleCBF (Set.univ : Set UnicycleState) (unicycleCBF r₀ a_m) (unicycleDist r₀) := by
  intro s _ hh
  rw [unicycleCBF_apply] at hh
  rw [unicycleDist_apply]
  have hv : 0 ≤ s.v ^ 2 / (2 * a_m) := div_nonneg (sq_nonneg s.v) (by linarith)
  linarith

/-- Squared obstacle distance function $d'(\mathbf{x}) = x^2 + y^2 - r_0^2$ (Eq. (37)). -/
def unicycleDistSq (r₀ : ℝ) (s : UnicycleState) : ℝ :=
  s.x ^ 2 + s.y ^ 2 - r₀ ^ 2

/-- Definitional characterization of `unicycleDistSq`. -/
theorem unicycleDistSq_def (r₀ : ℝ) (s : UnicycleState) :
    unicycleDistSq r₀ s = s.x ^ 2 + s.y ^ 2 - r₀ ^ 2 := rfl

@[simp, grind =]
lemma unicycleDistSq_apply (r₀ : ℝ) (s : UnicycleState) :
    unicycleDistSq r₀ s = s.x ^ 2 + s.y ^ 2 - r₀ ^ 2 := rfl

/-- Squared control barrier function
$h'(\mathbf{x}) = x^2 + y^2 - \left(r_0 + \frac{v^2}{2 a_m}\right)^2$ (Eq. (37)). -/
noncomputable def unicycleCBFSq (r₀ a_m : ℝ) (s : UnicycleState) : ℝ :=
  s.x ^ 2 + s.y ^ 2 - (r₀ + s.v ^ 2 / (2 * a_m)) ^ 2

/-- Definitional characterization of `unicycleCBFSq`. -/
theorem unicycleCBFSq_def (r₀ a_m : ℝ) (s : UnicycleState) :
    unicycleCBFSq r₀ a_m s = s.x ^ 2 + s.y ^ 2 - (r₀ + s.v ^ 2 / (2 * a_m)) ^ 2 := rfl

@[simp, grind =]
lemma unicycleCBFSq_apply (r₀ a_m : ℝ) (s : UnicycleState) :
    unicycleCBFSq r₀ a_m s = s.x ^ 2 + s.y ^ 2 - (r₀ + s.v ^ 2 / (2 * a_m)) ^ 2 := rfl

/-- For $r_0 \ge 0$, the signed distance $d$ and squared distance $d'$ have identical
$0$-superlevel sets: $d(\mathbf{x}) \ge 0 \iff d'(\mathbf{x}) \ge 0$ (Eq. (37)). -/
theorem unicycleDist_nonneg_iff_unicycleDistSq_nonneg {r₀ : ℝ} (hr : 0 ≤ r₀) (s : UnicycleState) :
    0 ≤ unicycleDist r₀ s ↔ 0 ≤ unicycleDistSq r₀ s := by
  rw [unicycleDist_apply, unicycleDistSq_apply, sub_nonneg, sub_nonneg,
    Real.le_sqrt hr (add_nonneg (sq_nonneg s.x) (sq_nonneg s.y))]

/-- For $r_0 \ge 0$ and $a_m > 0$, the barrier function $h$ and squared barrier function $h'$ have
identical $0$-superlevel sets: $h(\mathbf{x}) \ge 0 \iff h'(\mathbf{x}) \ge 0$ (Eq. (37)). -/
theorem unicycleCBF_nonneg_iff_unicycleCBFSq_nonneg {r₀ a_m : ℝ} (hr : 0 ≤ r₀) (ha : 0 < a_m)
    (s : UnicycleState) :
    0 ≤ unicycleCBF r₀ a_m s ↔ 0 ≤ unicycleCBFSq r₀ a_m s := by
  have hrad : 0 ≤ r₀ + s.v ^ 2 / (2 * a_m) :=
    add_nonneg hr (div_nonneg (sq_nonneg s.v) (by linarith))
  rw [unicycleCBF_apply, unicycleCBFSq_apply, sub_sub, sub_nonneg,
    Real.le_sqrt hrad (add_nonneg (sq_nonneg s.x) (sq_nonneg s.y)), sub_nonneg]

/-- Equality of the safe sets defined by `unicycleCBF` and `unicycleCBFSq` for $r_0 \ge 0$ and
$a_m > 0$. -/
theorem safeSet_unicycleCBF_eq_safeSet_unicycleCBFSq {r₀ a_m : ℝ} (hr : 0 ≤ r₀) (ha : 0 < a_m) :
    safeSet Set.univ (unicycleCBF r₀ a_m) = safeSet Set.univ (unicycleCBFSq r₀ a_m) := by
  ext s
  simp only [mem_safeSet_iff, unicycleCBF_nonneg_iff_unicycleCBFSq_nonneg hr ha s]

/-! ### Section V.A: Recovery Control Law and Discrete-Time CBF Verification -/

/-- Piecewise recovery linear acceleration $a_s$ (Eq. (36) with matched threshold
$\frac{1}{2} a_m \Delta t$):
$a_s = -a_m$ for $v > \frac{1}{2} a_m \Delta t$,
$a_s = -\frac{2v}{\Delta t}$ for $-\frac{1}{2} a_m \Delta t \le v \le \frac{1}{2} a_m \Delta t$,
and $a_s = a_m$ for $v < -\frac{1}{2} a_m \Delta t$. -/
noncomputable def unicycleRecoveryAccel (a_m Δt v : ℝ) : ℝ :=
  if 1 / 2 * a_m * Δt < v then -a_m
  else if v < -(1 / 2 * a_m * Δt) then a_m
  else -(2 * v / Δt)

/-- Definitional characterization of `unicycleRecoveryAccel`. -/
theorem unicycleRecoveryAccel_def (a_m Δt v : ℝ) :
    unicycleRecoveryAccel a_m Δt v =
      if 1 / 2 * a_m * Δt < v then -a_m
      else if v < -(1 / 2 * a_m * Δt) then a_m
      else -(2 * v / Δt) := rfl

/-- Recovery control policy $\pi_s(\mathbf{x}) = [a_s, 0]^\top$ for the unicycle system
(Eq. (36)). -/
noncomputable def unicycleRecoveryControl (a_m Δt : ℝ) (s : UnicycleState) : UnicycleControl :=
  ⟨unicycleRecoveryAccel a_m Δt s.v, 0⟩

/-- Definitional characterization of `unicycleRecoveryControl`. -/
theorem unicycleRecoveryControl_def (a_m Δt : ℝ) (s : UnicycleState) :
    unicycleRecoveryControl a_m Δt s = ⟨unicycleRecoveryAccel a_m Δt s.v, 0⟩ := rfl

/-- For $a_m \ge 0$, $\alpha_m \ge 0$, and $\Delta t > 0$, the recovery control
$\pi_s(\mathbf{x})$ lies in the admissible control box
$\mathcal{U} = [-a_m, a_m] \times [-\alpha_m, \alpha_m]$ for every state $\mathbf{x}$. -/
theorem unicycleRecoveryControl_mem_unicycleControlSet
    {a_m α_m Δt : ℝ} (ha : 0 ≤ a_m) (hα : 0 ≤ α_m) (hΔt : 0 < Δt) (s : UnicycleState) :
    unicycleRecoveryControl a_m Δt s ∈ unicycleControlSet a_m α_m := by
  rw [mem_unicycleControlSet_iff]
  dsimp only [unicycleRecoveryControl, unicycleRecoveryAccel]
  refine ⟨?_, by linarith, by linarith⟩
  split_ifs with h1 h2
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · push Not at h1 h2
    refine ⟨?_, ?_⟩
    · rw [neg_le_neg_iff, div_le_iff₀ hΔt]
      linarith
    · rw [← neg_div, div_le_iff₀ hΔt]
      linarith

private lemma sqrt_initial_le_sqrt_step_add_of_sq_eq (x y θ δ c : ℝ)
    (hc : 0 ≤ c) (hδc : δ ^ 2 = c ^ 2) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤
      Real.sqrt ((x + Real.cos θ * δ) ^ 2 + (y + Real.sin θ * δ) ^ 2) + c := by
  let x' := x + Real.cos θ * δ
  let y' := y + Real.sin θ * δ
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcs : (x' * Real.cos θ + y' * Real.sin θ) ^ 2 ≤ x' ^ 2 + y' ^ 2 := by
    have hdiff :
        (x' ^ 2 + y' ^ 2) - (x' * Real.cos θ + y' * Real.sin θ) ^ 2 =
          (x' * Real.sin θ - y' * Real.cos θ) ^ 2 := by
      calc (x' ^ 2 + y' ^ 2) - (x' * Real.cos θ + y' * Real.sin θ) ^ 2
        _ = (x' ^ 2 + y' ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
              (x' * Real.cos θ + y' * Real.sin θ) ^ 2 := by rw [htrig, mul_one]
        _ = (x' * Real.sin θ - y' * Real.cos θ) ^ 2 := by ring
    nlinarith [sq_nonneg (x' * Real.sin θ - y' * Real.cos θ)]
  have hprod_sq :
      (-δ * (x' * Real.cos θ + y' * Real.sin θ)) ^ 2 ≤
        (c * Real.sqrt (x' ^ 2 + y' ^ 2)) ^ 2 := by
    have hsq_sqrt : Real.sqrt (x' ^ 2 + y' ^ 2) ^ 2 = x' ^ 2 + y' ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg x') (sq_nonneg y'))
    calc (-δ * (x' * Real.cos θ + y' * Real.sin θ)) ^ 2
      _ = δ ^ 2 * (x' * Real.cos θ + y' * Real.sin θ) ^ 2 := by ring
      _ = c ^ 2 * (x' * Real.cos θ + y' * Real.sin θ) ^ 2 := by rw [hδc]
      _ ≤ c ^ 2 * (x' ^ 2 + y' ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
      _ = (c * Real.sqrt (x' ^ 2 + y' ^ 2)) ^ 2 := by
          rw [mul_pow, hsq_sqrt]
  have hprod_le :
      -δ * (x' * Real.cos θ + y' * Real.sin θ) ≤ c * Real.sqrt (x' ^ 2 + y' ^ 2) := by
    have hnonneg : 0 ≤ c * Real.sqrt (x' ^ 2 + y' ^ 2) :=
      mul_nonneg hc (Real.sqrt_nonneg _)
    have habs := abs_le_of_sq_le_sq' hprod_sq hnonneg
    exact habs.2
  have hexpand :
      x ^ 2 + y ^ 2 =
        (x' ^ 2 + y' ^ 2) + 2 * (-δ * (x' * Real.cos θ + y' * Real.sin θ)) + c ^ 2 := by
    have hx : x = x' - Real.cos θ * δ := by dsimp [x']; ring
    have hy : y = y' - Real.sin θ * δ := by dsimp [y']; ring
    calc x ^ 2 + y ^ 2
      _ = (x' - Real.cos θ * δ) ^ 2 + (y' - Real.sin θ * δ) ^ 2 := by rw [← hx, ← hy]
      _ = (x' ^ 2 + y' ^ 2) + 2 * (-δ * (x' * Real.cos θ + y' * Real.sin θ)) +
            δ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = (x' ^ 2 + y' ^ 2) + 2 * (-δ * (x' * Real.cos θ + y' * Real.sin θ)) + c ^ 2 := by
          rw [htrig, mul_one, hδc]
  have hsq_bound :
      x ^ 2 + y ^ 2 ≤ (Real.sqrt (x' ^ 2 + y' ^ 2) + c) ^ 2 := by
    have hrhs :
        (Real.sqrt (x' ^ 2 + y' ^ 2) + c) ^ 2 =
          (x' ^ 2 + y' ^ 2) + 2 * (c * Real.sqrt (x' ^ 2 + y' ^ 2)) + c ^ 2 := by
      have hsq_sqrt : Real.sqrt (x' ^ 2 + y' ^ 2) ^ 2 = x' ^ 2 + y' ^ 2 :=
        Real.sq_sqrt (add_nonneg (sq_nonneg x') (sq_nonneg y'))
      calc (Real.sqrt (x' ^ 2 + y' ^ 2) + c) ^ 2
        _ = Real.sqrt (x' ^ 2 + y' ^ 2) ^ 2 + 2 * (c * Real.sqrt (x' ^ 2 + y' ^ 2)) + c ^ 2 := by
            ring
        _ = (x' ^ 2 + y' ^ 2) + 2 * (c * Real.sqrt (x' ^ 2 + y' ^ 2)) + c ^ 2 := by
            rw [hsq_sqrt]
    linarith
  exact (Real.sqrt_le_iff).mpr
    ⟨add_nonneg (Real.sqrt_nonneg _) hc, hsq_bound⟩

/-- Under the recovery control law $\pi_s$ (`unicycleRecoveryControl`), the stopping-distance
barrier function `unicycleCBF` is non-decreasing in one step for every state
$\mathbf{x} \in \mathbb{R}^5$:
$h(f(\mathbf{x}, \pi_s(\mathbf{x}))) \ge h(\mathbf{x})$ (line 560). -/
theorem unicycleCBF_le_unicycleStep_recovery
    (r₀ : ℝ) {a_m Δt : ℝ} (ha : 0 < a_m) (hΔt : 0 < Δt) (s : UnicycleState) :
    unicycleCBF r₀ a_m s ≤
      unicycleCBF r₀ a_m (unicycleStep Δt s (unicycleRecoveryControl a_m Δt s)) := by
  rw [unicycleCBF_apply, unicycleCBF_apply]
  dsimp only [unicycleStep, unicycleRecoveryControl, unicycleRecoveryAccel]
  have h2a : 2 * a_m ≠ 0 := by linarith
  have hΔt_ne : Δt ≠ 0 := hΔt.ne'
  split_ifs with h1 h2
  · let δ := s.v * Δt + 1 / 2 * -a_m * Δt ^ 2
    have hδ_pos : 0 ≤ δ := by
      dsimp [δ]
      nlinarith
    have hvel :
        s.v ^ 2 / (2 * a_m) - (s.v + -a_m * Δt) ^ 2 / (2 * a_m) = δ := by
      dsimp [δ]
      field_simp
      ring
    have hgeom :=
      sqrt_initial_le_sqrt_step_add_of_sq_eq s.x s.y s.θ δ δ hδ_pos rfl
    linarith
  · let δ := s.v * Δt + 1 / 2 * a_m * Δt ^ 2
    let c := -δ
    have hc_pos : 0 ≤ c := by
      dsimp [c, δ]
      nlinarith
    have hvel :
        s.v ^ 2 / (2 * a_m) - (s.v + a_m * Δt) ^ 2 / (2 * a_m) = c := by
      dsimp [c, δ]
      field_simp
      ring
    have hgeom :=
      sqrt_initial_le_sqrt_step_add_of_sq_eq s.x s.y s.θ δ c hc_pos (by dsimp [c]; ring)
    linarith
  · have hδ0 : s.v * Δt + 1 / 2 * -(2 * s.v / Δt) * Δt ^ 2 = 0 := by
      field_simp
      ring
    have hv_neg : s.v + -(2 * s.v / Δt) * Δt = -s.v := by
      field_simp
      ring
    rw [hδ0, hv_neg]
    simp only [mul_zero, add_zero, neg_sq, le_rfl]

/-- Discrepancy witness for Eq. (36): for velocity $v = \frac{3}{4} a_m \Delta t$, which lies in
the interval $(\frac{1}{2} a_m \Delta t, a_m \Delta t]$ between the outer threshold $a_m \Delta t$
and middle threshold $\frac{1}{2} a_m \Delta t$ printed in Eq. (36), neither of the three printed
conditions $v > a_m \Delta t$, $-\frac{1}{2} a_m \Delta t \le v \le \frac{1}{2} a_m \Delta t$, or
$v < -a_m \Delta t$ holds, and applying $a = 0$ on that gap strictly decreases $h$ when heading
toward the obstacle, whereas `unicycleRecoveryControl` ($a_s = -a_m$) increases $h$. -/
theorem erratum_unicycle_recovery_gap :
    let r₀ : ℝ := 1
    let a_m : ℝ := 1
    let Δt : ℝ := 1
    let s : UnicycleState := ⟨-3, 0, 0, 3 / 4, 0⟩
    s ∈ safeSet Set.univ (unicycleCBF r₀ a_m) ∧
      ¬(a_m * Δt < s.v) ∧
      ¬(-(1 / 2 * a_m * Δt) ≤ s.v ∧ s.v ≤ 1 / 2 * a_m * Δt) ∧
      ¬(s.v < -(a_m * Δt)) ∧
      unicycleCBF r₀ a_m (unicycleStep Δt s ⟨0, 0⟩) < unicycleCBF r₀ a_m s ∧
      unicycleCBF r₀ a_m s ≤
        unicycleCBF r₀ a_m (unicycleStep Δt s (unicycleRecoveryControl a_m Δt s)) := by
  intro r₀ a_m Δt s
  have hsqrt3 : Real.sqrt ((-3 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 3 := by
    rw [show (-3 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = (3 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqrt_step :
      Real.sqrt
          ((-3 + Real.cos 0 * (3 / 4 * 1 + 1 / 2 * 0 * 1 ^ 2)) ^ 2 +
            (0 + Real.sin 0 * (3 / 4 * 1 + 1 / 2 * 0 * 1 ^ 2)) ^ 2) = 9 / 4 := by
    rw [Real.cos_zero, Real.sin_zero,
      show (-3 + 1 * (3 / 4 * 1 + 1 / 2 * 0 * 1 ^ 2)) ^ 2 +
          (0 + 0 * (3 / 4 * 1 + 1 / 2 * 0 * 1 ^ 2)) ^ 2 = (9 / 4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨⟨trivial, ?_⟩, by norm_num [s, a_m, Δt], by norm_num [s, a_m, Δt],
    by norm_num [s, a_m, Δt], ?_,
    unicycleCBF_le_unicycleStep_recovery r₀ (by norm_num) (by norm_num) s⟩
  · simp only [unicycleCBF_apply, s, r₀, a_m, hsqrt3]
    norm_num
  · simp only [unicycleCBF_apply, unicycleStep, s, r₀, a_m, Δt, hsqrt3, hsqrt_step]
    norm_num

/-- For any obstacle radius $r_0 \in \mathbb{R}$, linear acceleration bound $a_m > 0$, angular
acceleration bound $\alpha_m \ge 0$, and sampling time $\Delta t > 0$, the stopping-distance
function `unicycleCBF r₀ a_m` is a valid discrete-time control barrier function (`IsDiscreteCBF`)
for the 5D nonholonomic unicycle dynamics (`unicycleStep Δt`). -/
theorem unicycle_isDiscreteCBF
    (r₀ : ℝ) {a_m α_m Δt : ℝ} (ha : 0 < a_m) (hα : 0 ≤ α_m) (hΔt : 0 < Δt) :
    IsDiscreteCBF (unicycleStep Δt) Set.univ (unicycleControlSet a_m α_m)
      (unicycleCBF r₀ a_m) :=
  isDiscreteCBF_of_recovery_policy (unicycleRecoveryControl a_m Δt)
    (fun s _ ↦ unicycleRecoveryControl_mem_unicycleControlSet ha.le hα hΔt s)
    (fun _ _ ↦ trivial)
    (fun s _ ↦ unicycleCBF_le_unicycleStep_recovery r₀ ha hΔt s)

/-- The known safe set $\mathcal{X}_{\mathrm{safe}} = \{\mathbf{x} \in \mathbb{R}^5 \mid
h(\mathbf{x}) \ge 0\}$ of the 5D nonholonomic unicycle is controlled invariant. -/
theorem unicycle_isControlledInvariant_safeSet
    (r₀ : ℝ) {a_m α_m Δt : ℝ} (ha : 0 < a_m) (hα : 0 ≤ α_m) (hΔt : 0 < Δt) :
    IsControlledInvariant (unicycleStep Δt) Set.univ (unicycleControlSet a_m α_m)
      (safeSet Set.univ (unicycleCBF r₀ a_m)) :=
  (unicycle_isDiscreteCBF r₀ ha hα hΔt).isControlledInvariant_safeSet

/-- **Intended-domain instantiation on the 5D nonholonomic unicycle**: with the paper's simulation
parameters ($\Delta t = 0.05$, $a_m = 1$, $\alpha_m = 1$, $r_0 = 1$), the safe set
$\mathcal{X}_{\mathrm{safe}}$ is non-empty, controlled invariant, and every initial state
$\mathbf{x}_0 \in \mathcal{X}_{\mathrm{safe}}$ (such as $\mathbf{x}_0 = [2, 0, 0, 1, 0]^\top$)
satisfies initial feasibility, recursive closed-loop feasibility for all $t \in \mathbb{N}$,
infinite-horizon safety $\mathbf{x}_t \in \mathcal{X}_{\mathrm{safe}}^*$, and monotone horizon
reachability enhancement for all horizons $N \ge 1, M \ge 1$. -/
theorem unicycle_mpcMCI_guarantees {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    let Δt : ℝ := 1 / 20
    let a_m : ℝ := 1
    let α_m : ℝ := 1
    let r₀ : ℝ := 1
    let f := unicycleStep Δt
    let 𝕏 : Set UnicycleState := Set.univ
    let 𝕌 := unicycleControlSet a_m α_m
    let h := unicycleCBF r₀ a_m
    let d := unicycleDist r₀
    let x₀ : UnicycleState := ⟨2, 0, 0, 1, 0⟩
    x₀ ∈ safeSet 𝕏 h ∧
      IsDiscreteCBF f 𝕏 𝕌 h ∧
      IsCompatibleCBF 𝕏 h d ∧
      IsMCMCIFeasible f 𝕏 𝕌 h d N x₀ ∧
      (∃ (x : ℕ → UnicycleState) (π_cl : ℕ → ℕ → UnicycleControl),
        x 0 = x₀ ∧ IsRecedingHorizonClosedLoop f 𝕏 𝕌 h d N x π_cl ∧
          ∀ t, x t ∈ maximalSafeSet f 𝕏 𝕌 d) ∧
      reachableSetNMPC f 𝕏 𝕌 h N M x₀ = reachableSetNMPC f 𝕏 𝕌 h 1 1 x₀ ∧
      reachableSetNMPC f 𝕏 𝕌 h 1 1 x₀ = reachableSetMPCMCI f 𝕏 𝕌 h d 1 x₀ ∧
      reachableSetMPCMCI f 𝕏 𝕌 h d N x₀ ⊆ reachableSetMPCMCI f 𝕏 𝕌 h d (N + 1) x₀ := by
  intro Δt a_m α_m r₀ f 𝕏 𝕌 h d x₀
  have ha : 0 < a_m := by norm_num [a_m]
  have hα : 0 ≤ α_m := by norm_num [α_m]
  have hΔt : 0 < Δt := by norm_num [Δt]
  have hcbf : IsDiscreteCBF f 𝕏 𝕌 h := unicycle_isDiscreteCBF r₀ ha hα hΔt
  have hcomp : IsCompatibleCBF 𝕏 h d := unicycle_isCompatibleCBF r₀ ha
  have hx₀ : x₀ ∈ safeSet 𝕏 h := by
    refine ⟨trivial, ?_⟩
    simp only [h, unicycleCBF_apply, x₀, r₀, a_m]
    rw [show (2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨hx₀, hcbf, hcomp, isMCMCIFeasible_of_mem_safeSet hcbf hcomp N hx₀,
    closedLoop_mem_maximalSafeSet_of_mem_safeSet hcbf hcomp hN hx₀,
    reachability_enhancement hcbf hcomp hN hM x₀⟩

/-! ### Section V.B & V.C: Sampled Position Slice and Reference Loop in Unsafe CBF Region -/

/-- Position-grid slice $\mathcal{X}_{\theta_0, v_0, \omega_0}$ of the 5D unicycle state space
with fixed heading $\theta_0$, linear speed $v_0$, and angular speed $\omega_0$ over the box
$[x_{\min}, x_{\max}] \times [y_{\min}, y_{\max}]$ (Eq. (38)). -/
def unicycleSlice (x_min x_max y_min y_max θ₀ v₀ ω₀ : ℝ) : Set UnicycleState :=
  {s | x_min ≤ s.x ∧ s.x ≤ x_max ∧ y_min ≤ s.y ∧ s.y ≤ y_max ∧
    s.v = v₀ ∧ s.θ = θ₀ ∧ s.ω = ω₀}

/-- Definitional characterization of `unicycleSlice`. -/
theorem unicycleSlice_def (x_min x_max y_min y_max θ₀ v₀ ω₀ : ℝ) :
    unicycleSlice x_min x_max y_min y_max θ₀ v₀ ω₀ =
      {s | x_min ≤ s.x ∧ s.x ≤ x_max ∧ y_min ≤ s.y ∧ s.y ≤ y_max ∧
        s.v = v₀ ∧ s.θ = θ₀ ∧ s.ω = ω₀} := rfl

/-- Reference circular loop state $(x_r(t), y_r(t)) = (r_r \cos(2\pi t / t_r),
r_r \sin(2\pi t / t_r))$ with radius $r_r$, period $t_r$, speed $v_0$, heading $\theta(t)$, and
angular rate $\omega_0$ (Eq. (39)). -/
noncomputable def unicycleRefState (r_r t_r θ_t v₀ ω₀ t : ℝ) : UnicycleState where
  x := r_r * Real.cos (2 * Real.pi / t_r * t)
  y := r_r * Real.sin (2 * Real.pi / t_r * t)
  θ := θ_t
  v := v₀
  ω := ω₀

/-- Definitional characterization of `unicycleRefState`. -/
theorem unicycleRefState_def (r_r t_r θ_t v₀ ω₀ t : ℝ) :
    unicycleRefState r_r t_r θ_t v₀ ω₀ t =
      ⟨r_r * Real.cos (2 * Real.pi / t_r * t),
       r_r * Real.sin (2 * Real.pi / t_r * t),
       θ_t, v₀, ω₀⟩ := rfl

/-- For any radius $r_r \ge 0$, the Euclidean norm of the reference loop position
$(x_r(t), y_r(t))$ at every time $t \in \mathbb{R}$ equals $r_r$. -/
theorem unicycleRefState_radius {r_r : ℝ} (hr : 0 ≤ r_r) (t_r θ_t v₀ ω₀ t : ℝ) :
    Real.sqrt ((unicycleRefState r_r t_r θ_t v₀ ω₀ t).x ^ 2 +
      (unicycleRefState r_r t_r θ_t v₀ ω₀ t).y ^ 2) = r_r := by
  dsimp only [unicycleRefState]
  have hsq :
      (r_r * Real.cos (2 * Real.pi / t_r * t)) ^ 2 +
        (r_r * Real.sin (2 * Real.pi / t_r * t)) ^ 2 = r_r ^ 2 := by
    calc (r_r * Real.cos (2 * Real.pi / t_r * t)) ^ 2 +
          (r_r * Real.sin (2 * Real.pi / t_r * t)) ^ 2
      _ = r_r ^ 2 * (Real.cos (2 * Real.pi / t_r * t) ^ 2 +
            Real.sin (2 * Real.pi / t_r * t) ^ 2) := by ring
      _ = r_r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = r_r ^ 2 := mul_one _
  rw [hsq, Real.sqrt_sq hr]

/-- **Reference loop lies outside the obstacle but strictly inside the unsafe CBF region
(Section V.C, line 617)**: for obstacle radius $r_0 = 1$, acceleration bound $a_m = 1$, reference
radius $r_r = 1.1$, loop period $t_r = 10$, and tracking speed $v = 0.69$, every point on the
reference trajectory at time $t \in \mathbb{R}$ satisfies $d(\mathbf{x}_r(t)) = 0.1 > 0$
(collision-free, outside $\mathcal{X}_{\mathrm{avoid}}$) and
$h(\mathbf{x}_r(t)) = -2761 / 20000 = -0.13805 < 0$ (strictly inside the CBF-unsafe region
$\mathcal{X} \setminus \mathcal{X}_{\mathrm{safe}}$, rounding to $-0.14$). -/
theorem unicycleRefState_dist_pos_and_cbf_neg (θ_t ω₀ t : ℝ) :
    let r₀ : ℝ := 1
    let a_m : ℝ := 1
    let r_r : ℝ := 11 / 10
    let t_r : ℝ := 10
    let v₀ : ℝ := 69 / 100
    let s := unicycleRefState r_r t_r θ_t v₀ ω₀ t
    unicycleDist r₀ s = 1 / 10 ∧
      0 < unicycleDist r₀ s ∧
      s ∉ avoidSet Set.univ (unicycleDist r₀) ∧
      unicycleCBF r₀ a_m s = -2761 / 20000 ∧
      unicycleCBF r₀ a_m s < 0 ∧
      s ∉ safeSet Set.univ (unicycleCBF r₀ a_m) := by
  intro r₀ a_m r_r t_r v₀ s
  have hrad : Real.sqrt (s.x ^ 2 + s.y ^ 2) = 11 / 10 :=
    unicycleRefState_radius (by norm_num [r_r]) t_r θ_t v₀ ω₀ t
  have hd : unicycleDist r₀ s = 1 / 10 := by
    rw [unicycleDist_apply, hrad]
    norm_num [r₀]
  have hcbf : unicycleCBF r₀ a_m s = -2761 / 20000 := by
    rw [unicycleCBF_apply, hrad]
    dsimp [s, unicycleRefState, r₀, a_m, v₀]
    norm_num
  refine ⟨hd, by linarith, ?_, hcbf, by linarith, ?_⟩
  · rw [mem_avoidSet_iff, hd]
    norm_num
  · rw [mem_safeSet_iff, hcbf]
    norm_num

end UnicycleModel

/-! ### Appendix: 1D Double Integrator Comparison with DTCBF-MPC and MPC-MCI -/

section DoubleIntegratorAppendix

/-- State vector $\mathbf{x} = (x, v) \in \mathbb{R}^2$ of the discrete-time 1D double integrator
with position $x$ and velocity $v$. -/
@[ext]
structure DoubleIntegratorState where
  /-- Position $x$. -/
  x : ℝ
  /-- Velocity $v$. -/
  v : ℝ

/-- Discrete-time 1D double integrator transition with sampling time $\Delta t = 1$:
$x_{t+1} = x_t + v_t + \frac{1}{2} u_t$ and $v_{t+1} = v_t + u_t$. -/
noncomputable def doubleIntegratorStep (s : DoubleIntegratorState) (u : ℝ) :
    DoubleIntegratorState where
  x := s.x + s.v + 1 / 2 * u
  v := s.v + u

/-- Definitional characterization of `doubleIntegratorStep`. -/
theorem doubleIntegratorStep_def (s : DoubleIntegratorState) (u : ℝ) :
    doubleIntegratorStep s u = ⟨s.x + s.v + 1 / 2 * u, s.v + u⟩ := rfl

@[simp, grind =]
lemma doubleIntegratorStep_x (s : DoubleIntegratorState) (u : ℝ) :
    (doubleIntegratorStep s u).x = s.x + s.v + 1 / 2 * u := rfl

@[simp, grind =]
lemma doubleIntegratorStep_v (s : DoubleIntegratorState) (u : ℝ) :
    (doubleIntegratorStep s u).v = s.v + u := rfl

/-- Velocity-constrained state set
$\mathcal{X} = \{(x, v) \in \mathbb{R}^2 \mid |v| \le \frac{1}{2} u_{\max}\}$ for the 1D double
integrator. -/
def doubleIntegratorStateSet (u_max : ℝ) : Set DoubleIntegratorState :=
  {s | -(1 / 2 * u_max) ≤ s.v ∧ s.v ≤ 1 / 2 * u_max}

/-- Definitional characterization of `doubleIntegratorStateSet`. -/
theorem doubleIntegratorStateSet_def (u_max : ℝ) :
    doubleIntegratorStateSet u_max =
      {s | -(1 / 2 * u_max) ≤ s.v ∧ s.v ≤ 1 / 2 * u_max} := rfl

@[simp, grind =]
lemma mem_doubleIntegratorStateSet_iff {u_max : ℝ} {s : DoubleIntegratorState} :
    s ∈ doubleIntegratorStateSet u_max ↔
      -(1 / 2 * u_max) ≤ s.v ∧ s.v ≤ 1 / 2 * u_max := Iff.rfl

/-- Input constraint set $\mathcal{U} = [-u_{\max}, u_{\max}]$ for the 1D double integrator. -/
def doubleIntegratorControlSet (u_max : ℝ) : Set ℝ :=
  Set.Icc (-u_max) u_max

/-- Definitional characterization of `doubleIntegratorControlSet`. -/
theorem doubleIntegratorControlSet_def (u_max : ℝ) :
    doubleIntegratorControlSet u_max = Set.Icc (-u_max) u_max := rfl

@[simp, grind =]
lemma mem_doubleIntegratorControlSet_iff {u_max u : ℝ} :
    u ∈ doubleIntegratorControlSet u_max ↔ -u_max ≤ u ∧ u ≤ u_max := Iff.rfl

/-- Signed distance function $d(\mathbf{x}) = x$ for the 1D double integrator with unsafe set
$\mathcal{X}_a = \{x < 0\}$. -/
def doubleIntegratorDist (s : DoubleIntegratorState) : ℝ :=
  s.x

/-- Definitional characterization of `doubleIntegratorDist`. -/
theorem doubleIntegratorDist_def (s : DoubleIntegratorState) :
    doubleIntegratorDist s = s.x := rfl

@[simp, grind =]
lemma doubleIntegratorDist_apply (s : DoubleIntegratorState) :
    doubleIntegratorDist s = s.x := rfl

/-- Conservative control barrier function $h(\mathbf{x}) = x - \alpha$ with $\alpha > 0$ so that
$\mathcal{X}_{\mathrm{safe}} = \{x \ge \alpha\}$. -/
def doubleIntegratorCBF (α : ℝ) (s : DoubleIntegratorState) : ℝ :=
  s.x - α

/-- Definitional characterization of `doubleIntegratorCBF`. -/
theorem doubleIntegratorCBF_def (α : ℝ) (s : DoubleIntegratorState) :
    doubleIntegratorCBF α s = s.x - α := rfl

@[simp, grind =]
lemma doubleIntegratorCBF_apply (α : ℝ) (s : DoubleIntegratorState) :
    doubleIntegratorCBF α s = s.x - α := rfl

/-- For $\alpha \ge 0$, `doubleIntegratorCBF α` and `doubleIntegratorDist` satisfy the
compatibility condition $h(\mathbf{x}) \ge 0 \implies d(\mathbf{x}) \ge 0$ on any state set
$\mathcal{X}$. -/
theorem doubleIntegrator_isCompatibleCBF (𝕏 : Set DoubleIntegratorState) {α : ℝ} (hα : 0 ≤ α) :
    IsCompatibleCBF 𝕏 (doubleIntegratorCBF α) doubleIntegratorDist := by
  intro s _ hh
  simp only [doubleIntegratorCBF_apply, doubleIntegratorDist_apply] at hh ⊢
  linarith

/-- For any $\alpha \in \mathbb{R}$, $h(\mathbf{x}) = x - \alpha$ is a valid discrete-time control
barrier function under the velocity-constrained state set
$\mathcal{X} = \{|v_t| \le \frac{1}{2} u_{\max}\}$ and input set
$\mathcal{U} = \{|u_t| \le u_{\max}\}$ (witnessed by the velocity-reversing recovery control
$u = -2 v$). -/
theorem doubleIntegrator_isDiscreteCBF (u_max α : ℝ) :
    IsDiscreteCBF doubleIntegratorStep (doubleIntegratorStateSet u_max)
      (doubleIntegratorControlSet u_max) (doubleIntegratorCBF α) := by
  refine isDiscreteCBF_of_recovery_policy (fun s ↦ -2 * s.v)
    (fun s ⟨⟨hv1, hv2⟩, _⟩ ↦ ⟨by linarith, by linarith⟩)
    (fun s ⟨⟨hv1, hv2⟩, _⟩ ↦ ?_)
    (fun s _ ↦ ?_)
  · simp only [mem_doubleIntegratorStateSet_iff, doubleIntegratorStep_v]
    exact ⟨by linarith, by linarith⟩
  · simp only [doubleIntegratorCBF_apply, doubleIntegratorStep_x]
    linarith

/-- **Appendix numerical illustration — Our approach (MPC-MCI, lines 664–672)**:
for $x_0 = 0.1$, $v_0 = -0.7$, $u_{\max} = 1.5$, $\alpha = 0.2$, and horizon $N = 2$, setting the
control sequence to $u_0 = u_{\max} = 1.5$ and $u_1 = 0$ yields predicted positions $x_1 = 0.15$
and $x_2 = 0.95$, satisfying the transient distance constraint $d(\mathbf{x}_{1|0}) = 0.15 \ge 0$
and the terminal CBF constraint $h(\mathbf{x}_{2|0}) = 0.75 \ge 0$. -/
theorem appendix_mpcMCI_trajectory_values :
    let x₀ : DoubleIntegratorState := ⟨1 / 10, -7 / 10⟩
    let u_max : ℝ := 3 / 2
    let α : ℝ := 1 / 5
    let π : ℕ → ℝ := fun k ↦ if k = 0 then u_max else 0
    let x₁ := flow doubleIntegratorStep π 1 x₀
    let x₂ := flow doubleIntegratorStep π 2 x₀
    (∀ k < 2, π k ∈ doubleIntegratorControlSet u_max) ∧
      x₁.x = 3 / 20 ∧
      x₂.x = 19 / 20 ∧
      doubleIntegratorDist x₁ = 3 / 20 ∧
      0 ≤ doubleIntegratorDist x₁ ∧
      doubleIntegratorCBF α x₂ = 3 / 4 ∧
      0 ≤ doubleIntegratorCBF α x₂ ∧
      IsMPCMCIValidTrajectory doubleIntegratorStep Set.univ (doubleIntegratorControlSet u_max)
        (doubleIntegratorCBF α) doubleIntegratorDist 2 x₀ π := by
  intro x₀ u_max α π x₁ x₂
  have hx₁ : x₁ = ⟨3 / 20, 4 / 5⟩ := by
    ext <;> simp [x₁, doubleIntegratorStep, π, x₀, u_max] <;> ring
  have hx₂ : x₂ = ⟨19 / 20, 4 / 5⟩ := by
    ext <;> simp [x₂, doubleIntegratorStep, π, x₀, u_max] <;> ring
  have hπU : ∀ k < 2, π k ∈ doubleIntegratorControlSet u_max := by
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | rfl
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
      simp [π, doubleIntegratorControlSet, u_max]
      norm_num
    · simp [π, doubleIntegratorControlSet, u_max]
      norm_num
  refine ⟨hπU, by rw [hx₁], by rw [hx₂], by simp [hx₁], by simp [hx₁]; norm_num,
    by simp [hx₂, α]; ring, by simp [hx₂, α]; norm_num, ?_⟩
  refine ⟨fun k hk ↦ ⟨trivial, hπU k hk, ?_⟩, ⟨trivial, ?_⟩⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | rfl
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
      simp [x₀]
    · change 0 ≤ doubleIntegratorDist x₁
      simp [hx₁]
      norm_num
  · change 0 ≤ doubleIntegratorCBF α x₂
    simp [hx₂, α]
    norm_num

/-- In the Appendix benchmark ($x_0 = 0.1$, $v_0 = -0.7$, $u_{\max} = 1.5$, $\alpha = 0.2$,
$N = 2$), MPC-MCI is also feasible when the velocity constraint $|v_k| \le \frac{1}{2} u_{\max} =
0.75$ is enforced at every predicted step (witnessed by $u_0 = 1.4 \in [-1.5, 1.5]$ and
$u_1 = 0$, giving $x_1 = 0.10 \ge 0$, $v_1 = 0.70 \le 0.75$, $x_2 = 0.80 \ge 0.20$, and
$v_2 = 0.70 \le 0.75$). -/
theorem appendix_mpcMCI_feasible_with_vel_bound :
    let x₀ : DoubleIntegratorState := ⟨1 / 10, -7 / 10⟩
    let u_max : ℝ := 3 / 2
    let α : ℝ := 1 / 5
    IsMCMCIFeasible doubleIntegratorStep (doubleIntegratorStateSet u_max)
      (doubleIntegratorControlSet u_max) (doubleIntegratorCBF α) doubleIntegratorDist 2 x₀ := by
  intro x₀ u_max α
  let π : ℕ → ℝ := fun k ↦ if k = 0 then 7 / 5 else 0
  refine ⟨π, fun k hk ↦ ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | rfl
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
      simp [π, x₀, u_max, doubleIntegratorStateSet, doubleIntegratorControlSet]
      norm_num
    · simp [doubleIntegratorStep, π, x₀, u_max, doubleIntegratorStateSet,
        doubleIntegratorControlSet]
      norm_num
  · rw [show (2 : ℕ) = 1 + 1 from rfl]
    simp [doubleIntegratorStep, π, x₀, u_max, α, doubleIntegratorStateSet]
    norm_num

/-- **Appendix numerical illustration — CBF at the last two steps (lines 673–679)**:
for $x_0 = 0.1$, $v_0 = -0.7$, and $\alpha = 0.2$, the first-step CBF constraint
$h(\mathbf{x}_{1|0}) \ge 0$ is equivalent to $\frac{1}{2} u_0 \ge 0.8$ (i.e. $u_0 \ge 1.6$). -/
theorem appendix_twoStepCBF_step_zero_iff (u₀ : ℝ) :
    let x₀ : DoubleIntegratorState := ⟨1 / 10, -7 / 10⟩
    let α : ℝ := 1 / 5
    0 ≤ doubleIntegratorCBF α (doubleIntegratorStep x₀ u₀) ↔ 4 / 5 ≤ 1 / 2 * u₀ := by
  intro x₀ α
  simp only [doubleIntegratorCBF_apply, doubleIntegratorStep_x, x₀, α]
  constructor <;> intro h <;> linarith

/-- **Infeasibility of enforcing the CBF at the last two steps (lines 674–680)**:
for $x_0 = 0.1$, $v_0 = -0.7$, $u_{\max} = 1.5$, and $\alpha = 0.2$, no admissible control input
$u_0 \in [-u_{\max}, u_{\max}]$ satisfies $h(\mathbf{x}_{1|0}) \ge 0$. -/
theorem appendix_twoStepCBF_infeasible :
    let x₀ : DoubleIntegratorState := ⟨1 / 10, -7 / 10⟩
    let u_max : ℝ := 3 / 2
    let α : ℝ := 1 / 5
    ¬∃ u₀ ∈ doubleIntegratorControlSet u_max,
      0 ≤ doubleIntegratorCBF α (doubleIntegratorStep x₀ u₀) := by
  intro x₀ u_max α ⟨u₀, hu₀, hh⟩
  rw [mem_doubleIntegratorControlSet_iff] at hu₀
  have hh' : 4 / 5 ≤ 1 / 2 * u₀ := (appendix_twoStepCBF_step_zero_iff u₀).mp hh
  dsimp [u_max] at hu₀
  linarith

/-- **Strict reachability separation on the 1D double integrator benchmark (lines 670–682)**:
at $x_0 = (0.1, -0.7)$ with $u_{\max} = 1.5$, $\alpha = 0.2$, and horizon $N = 2$, the NMPC-DCBF
one-step reachable set $\mathcal{R}_{2, 2}^{\mathrm{NMPC-DCBF}}(x_0)$ is empty, whereas the
MPC-MCI one-step reachable set $\mathcal{R}_2^{\mathrm{MPC-MCI}}(x_0)$ is non-empty (containing
$(0.10, 0.7)$ on the velocity-bounded state space). -/
theorem appendix_strict_reachability_separation :
    let x₀ : DoubleIntegratorState := ⟨1 / 10, -7 / 10⟩
    let u_max : ℝ := 3 / 2
    let α : ℝ := 1 / 5
    let 𝕏 := doubleIntegratorStateSet u_max
    let 𝕌 := doubleIntegratorControlSet u_max
    let h := doubleIntegratorCBF α
    let d := doubleIntegratorDist
    reachableSetNMPC doubleIntegratorStep 𝕏 𝕌 h 2 2 x₀ = ∅ ∧
      (⟨1 / 10, 7 / 10⟩ : DoubleIntegratorState) ∈
        reachableSetMPCMCI doubleIntegratorStep 𝕏 𝕌 h d 2 x₀ ∧
      reachableSetNMPC doubleIntegratorStep 𝕏 𝕌 h 2 2 x₀ ⊂
        reachableSetMPCMCI doubleIntegratorStep 𝕏 𝕌 h d 2 x₀ := by
  intro x₀ u_max α 𝕏 𝕌 h d
  have hemp : reachableSetNMPC doubleIntegratorStep 𝕏 𝕌 h 2 2 x₀ = ∅ := by
    ext x₁
    simp only [mem_reachableSetNMPC_iff, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro _ π _ hstep hcbf
    have hu0 : π 0 ∈ 𝕌 := (hstep 0 (by decide)).1
    have hh1 : 0 ≤ h (flow doubleIntegratorStep π 1 x₀) := hcbf 0 (by decide)
    exact appendix_twoStepCBF_infeasible ⟨π 0, hu0, hh1⟩
  have hmem :
      (⟨1 / 10, 7 / 10⟩ : DoubleIntegratorState) ∈
        reachableSetMPCMCI doubleIntegratorStep 𝕏 𝕌 h d 2 x₀ := by
    let π : ℕ → ℝ := fun k ↦ if k = 0 then 7 / 5 else 0
    refine ⟨⟨by norm_num [u_max], by norm_num [u_max]⟩, π, ?_, fun i hi ↦ ?_, ?_⟩
    · ext <;> simp [doubleIntegratorStep, π, x₀] <;> ring
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi0 | rfl
      · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi0
        simp [doubleIntegratorStep, π, x₀, 𝕏, 𝕌, d, u_max]
        norm_num
      · rw [show (1 + 1 : ℕ) = 1 + 1 from rfl]
        simp [doubleIntegratorStep, π, x₀, 𝕏, 𝕌, d, u_max]
        norm_num
    · rw [show (2 : ℕ) = 1 + 1 from rfl]
      simp [doubleIntegratorStep, π, x₀, h, α]
      norm_num
  refine ⟨hemp, hmem, ?_⟩
  rw [hemp]
  exact ⟨Set.empty_subset _, fun hsub ↦ hsub hmem⟩

end DoubleIntegratorAppendix

end Papers.arxiv_2605_05575
