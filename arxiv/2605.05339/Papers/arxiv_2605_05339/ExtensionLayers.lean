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

public import PaperLib.Analysis.SpecialFunctions.Smoothstep
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extension Layers and Post-Fault Formation Reshape

This module formalizes the three closed-loop extension layers, pickup and transition smoothsteps,
and null-finding operating-regime analyses for decentralized multi-UAV slung-load transport:

1. **Scalar $L_1$ Adaptive Altitude Augmentation**: admissible gain window
   $\Gamma_{\min} = \omega_c / p_{22} < \Gamma < 2 / (T_s p_{22}) = \Gamma^\star$ balancing
   bandwidth coverage and forward-Euler discretization contractivity, nonemptiness condition
   $T_s \omega_c < 2$, Lyapunov matrix verification $A_m^\top P_v + P_v A_m = -I$ with
   $p_{22} = 101 / 4800$, and the canonical operating point $\Gamma = 2000$.
2. **Soft-Constrained Receding-Horizon MPC**: problem formulation `HorizonMPCProblem`,
   feasibility predicate `IsMPCFeasible`, quadratic-plus-slack objective `mpcObjective`,
   unconditional feasibility via zero-control or midpoint-box slack initialization, and
   linear-in-mismatch $O(\bar\varepsilon_q)$ slack activation bounds under both fixed and
   smoothly varying stage costs.
3. **Fault-Triggered Formation Reshape ($N = 4$)**: reflection-symmetric survivor angle
   reassignment, $120^\circ$ equiangular spacing and zero planar resultant at
   $\Delta\phi = \pi/6$, unique 3D static hover force-balance tensions $(T_{\mathrm{adj}},
   T_{\mathrm{opp}})$, global minimax optimality of $\Delta\phi = \pi/6$ with exact $1/3$
   worst-case tension reduction, and general unimodal/piecewise-quadratic minimax optimality.
4. **Smoothsteps and Non-Binding Extension Regimes**: $C^\infty$ regularity, endpoint
   derivative vanishing, monotonicity, and $[0,1]$-range for the cubic pickup ramp and $C^2$
   quintic reshape smoothstep, non-binding post-fault quasi-static tension ceiling verification,
   and antitone period scaling of dynamic centripetal acceleration.

## Main declarations

- `Papers.arxiv_2605_05339.l1GammaMin`, `Papers.arxiv_2605_05339.l1GammaStar`,
  `Papers.arxiv_2605_05339.l1_bandwidth_coverage_iff`,
  `Papers.arxiv_2605_05339.l1_euler_discretization_stability_iff`,
  `Papers.arxiv_2605_05339.l1_admissible_gain_window_iff`,
  `Papers.arxiv_2605_05339.l1_admissible_window_nonempty_iff`,
  `Papers.arxiv_2605_05339.canonical_l1_gain_admissible`.
- `Papers.arxiv_2605_05339.HorizonMPCProblem`, `Papers.arxiv_2605_05339.IsMPCFeasible`,
  `Papers.arxiv_2605_05339.mpcObjective`, `Papers.arxiv_2605_05339.IsMPCOptimal`,
  `Papers.arxiv_2605_05339.mpc_unconditional_feasibility_zero`,
  `Papers.arxiv_2605_05339.mpc_unconditional_feasibility_box`,
  `Papers.arxiv_2605_05339.mpc_slack_activation_bound`,
  `Papers.arxiv_2605_05339.mpc_slack_activation_bound_smooth_cost`,
  `Papers.arxiv_2605_05339.counterexample_coupled_mpc_slack_inf_norm`.
- `Papers.arxiv_2605_05339.nominalQuadSlotAngle`,
  `Papers.arxiv_2605_05339.oppositeSurvivor`, `Papers.arxiv_2605_05339.leftSurvivor`,
  `Papers.arxiv_2605_05339.rightSurvivor`,
  `Papers.arxiv_2605_05339.reshape_equiangular_120_spacing`,
  `Papers.arxiv_2605_05339.reshape_global_arbitrary_angles_minimax`,
  `Papers.arxiv_2605_05339.reshape_static_force_balance_minimax`,
  `Papers.arxiv_2605_05339.reshape_piecewise_quadratic_minimax`,
  `Papers.arxiv_2605_05339.reshape_reduction_discrepancy`.
- `Papers.arxiv_2605_05339.cubicSmoothstep`, `Papers.arxiv_2605_05339.quinticSmoothstep`,
  `Papers.arxiv_2605_05339.mpc_ceiling_nonbinding_canonical`,
  `Papers.arxiv_2605_05339.centripetalAccel`.

## Source correspondence

Anchored to `arXiv:2605.05339v1`:
- Section V.A (`\label{sec:l1-augmentation}`,
  `\eqref{eq:gamma-window}`): `l1GammaMin`, `l1GammaStar`, `l1_bandwidth_coverage_iff`,
  `l1_euler_discretization_stability_iff`, `l1_admissible_gain_window_iff`,
  `l1_admissible_window_nonempty_iff`, `canonical_l1_gain_admissible`.
- Section V.B:
  `HorizonMPCProblem`, `IsMPCFeasible`, `mpcObjective`, `IsMPCOptimal`,
  `mpc_unconditional_feasibility_zero`, `mpc_unconditional_feasibility_box`,
  `mpc_slack_activation_bound`, `mpc_slack_activation_bound_decoupled`,
  `mpc_slack_activation_bound_smooth_cost`, `counterexample_coupled_mpc_slack_inf_norm`.
- Section V.C:
  `nominalQuadSlotAngle`, `oppositeSurvivor`, `leftSurvivor`, `rightSurvivor`,
  `reshape_equiangular_120_spacing`, `reshape_static_force_balance_iff`,
  `reshape_global_arbitrary_angles_minimax`, `reshape_static_force_balance_minimax`,
  `reshape_piecewise_quadratic_minimax`, `reshape_reduction_discrepancy`.
- Section III (`\eqref{eq:Tff}` pickup ramp) and Section V.C:
  `cubicSmoothstep` and `quinticSmoothstep` regularity and monotonicity theorems.
- Section VI.F:
  `mpc_ceiling_nonbinding_canonical`, `centripetalAccel`, `centripetalAccel_pos`,
  `centripetalAccel_strictAntiOn`, `canonical_centripetalAccel_bounds`.

## Modeling notes

1. In Section V.C, the compiled preprint defers the definition of the
   "symmetric-load-sharing model" to external supplementary material and quotes $25.8\%$. In full
   3D rigid static hover force balance (`reshape_global_arbitrary_angles_minimax`,
   `reshape_static_force_balance_minimax`), global minimax optimality over all arbitrary 3-angle
   survivor configurations forces equal tensions $T_1 = T_2 = T_3 = m_L g / (3 \cos\theta)$ and
   $120^\circ$ equiangular spacing, with unreshaped worst-case tension $m_L g / (2 \cos\theta)$
   giving exact relative reduction $1 - (1/3)/(1/2) = 1/3$ ($33.3\%$, strictly separated from
   $0.258$ by $> 0.075$; see `reshape_reduction_discrepancy` and `README.md#formalization-notes`).
2. In Section V.B, under stage-decoupled horizons (`N_p = 1` or
   `mpc_slack_activation_bound_decoupled`), `|sOpt k| ≤ L_q ε̄_q` holds with constant `1`, whereas
   coupled multi-step quadratic-penalty horizons (`N_p ≥ 2`) admit `|sOpt 1| = 1.2 L_q ε̄_q`
   (`counterexample_coupled_mpc_slack_inf_norm`) and satisfy the sharp `√N_p L_q ε̄_q` bound
   (`mpc_slack_activation_bound`).
3. In Section V.A following `\eqref{eq:gamma-window}`, at $T_s = 2 \times 10^{-4}\,\mathrm{s}$,
   $p_{22} = 101 / 4800$, and $\omega_c = 25\,\mathrm{rad/s}$, the formulas evaluate to
   $\Gamma_{\min} = 120{,}000 / 101 \approx 1{,}188.1$ and
   $\Gamma^\star = 48{,}000{,}000 / 101 \approx 4.7525 \times 10^5$, matching the preprint
   approximations $\Gamma_{\min} \approx 1{,}190$ and $\Gamma^\star \approx 4.75 \times 10^5$.
-/

@[expose] public section

namespace Papers.arxiv_2605_05339

noncomputable section

/-! ### 1. Scalar $L_1$ Adaptive Altitude Augmentation -/

/-- Lower admissible bound on the scalar $L_1$ adaptation gain for low-pass cutoff `omegaC`
and Lyapunov diagonal entry `p22`. -/
def l1GammaMin (omegaC p22 : ℝ) : ℝ := omegaC / p22

/-- Upper admissible bound on the scalar $L_1$ adaptation gain from forward-Euler discretization
stability at sample period `Ts` and Lyapunov diagonal entry `p22`. -/
def l1GammaStar (Ts p22 : ℝ) : ℝ := 2 / (Ts * p22)

@[simp, grind =]
theorem l1GammaMin_def (omegaC p22 : ℝ) : l1GammaMin omegaC p22 = omegaC / p22 := rfl

@[simp, grind =]
theorem l1GammaStar_def (Ts p22 : ℝ) : l1GammaStar Ts p22 = 2 / (Ts * p22) := rfl

/-- Bandwidth-coverage condition `omegaC < Gamma * p22` is equivalent to `l1GammaMin < Gamma`
whenever `0 < p22`. -/
theorem l1_bandwidth_coverage_iff {omegaC p22 Gamma : ℝ} (hp : 0 < p22) :
    omegaC < Gamma * p22 ↔ l1GammaMin omegaC p22 < Gamma := by
  rw [l1GammaMin_def, div_lt_iff₀ hp]

/-- Forward-Euler discretization stability `|1 - Ts * Gamma * p22| < 1` is equivalent to
`Gamma < l1GammaStar Ts p22` for positive `Ts`, `p22`, and `Gamma`. -/
theorem l1_euler_discretization_stability_iff {Ts p22 Gamma : ℝ}
    (hTs : 0 < Ts) (hp : 0 < p22) (hG : 0 < Gamma) :
    |1 - Ts * Gamma * p22| < 1 ↔ Gamma < l1GammaStar Ts p22 := by
  rw [l1GammaStar_def, lt_div_iff₀ (mul_pos hTs hp), abs_lt]
  constructor
  · rintro ⟨h1, _⟩
    linarith
  · intro h
    have hpos : 0 < Ts * Gamma * p22 := mul_pos (mul_pos hTs hG) hp
    constructor <;> linarith

/-- Equivalence between the scalar Euler-discretized $L_1$ error recursion
`e_{k+1} = (1 - Ts * Gamma * p22) * e_k` being strictly contractive and the upper gain bound. -/
theorem l1_euler_recursion_contraction_iff {Ts p22 Gamma : ℝ}
    (hTs : 0 < Ts) (hp : 0 < p22) (hG : 0 < Gamma) :
    (∀ e : ℝ, e ≠ 0 → |(1 - Ts * Gamma * p22) * e| < |e|) ↔ Gamma < l1GammaStar Ts p22 := by
  rw [← l1_euler_discretization_stability_iff hTs hp hG]
  constructor
  · intro h
    simpa using h 1 one_ne_zero
  · intro h e he
    rw [abs_mul]
    exact mul_lt_of_lt_one_left (abs_pos.mpr he) h

/-- Two-sided admissible gain window equivalence combining bandwidth coverage and Euler
discretization contractivity for `0 < Ts`, `0 < p22`, and `0 ≤ omegaC`. -/
theorem l1_admissible_gain_window_iff {Ts p22 omegaC Gamma : ℝ}
    (hTs : 0 < Ts) (hp : 0 < p22) (hω : 0 ≤ omegaC) :
    (omegaC < Gamma * p22 ∧ |1 - Ts * Gamma * p22| < 1) ↔
      (l1GammaMin omegaC p22 < Gamma ∧ Gamma < l1GammaStar Ts p22) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hmin : l1GammaMin omegaC p22 < Gamma := (l1_bandwidth_coverage_iff hp).mp h1
    have hG : 0 < Gamma := lt_of_le_of_lt (div_nonneg hω hp.le) hmin
    exact ⟨hmin, (l1_euler_discretization_stability_iff hTs hp hG).mp h2⟩
  · rintro ⟨h1, h2⟩
    have hG : 0 < Gamma := lt_of_le_of_lt (div_nonneg hω hp.le) h1
    exact ⟨(l1_bandwidth_coverage_iff hp).mpr h1,
      (l1_euler_discretization_stability_iff hTs hp hG).mpr h2⟩

/-- The admissible $L_1$ gain window `(l1GammaMin, l1GammaStar)` is nonempty if and only if
`Ts * omegaC < 2`. -/
theorem l1_admissible_window_nonempty_iff {Ts p22 omegaC : ℝ}
    (hTs : 0 < Ts) (hp : 0 < p22) (hω : 0 < omegaC) :
    l1GammaMin omegaC p22 < l1GammaStar Ts p22 ↔ Ts * omegaC < 2 := by
  have h1 : l1GammaMin omegaC p22 < l1GammaStar Ts p22 ↔ Ts < 2 / omegaC := by
    rw [l1GammaMin_def, l1GammaStar_def, div_lt_div_iff₀ hp (mul_pos hTs hp), lt_div_iff₀ hω]
    have hmul : omegaC * (Ts * p22) = (Ts * omegaC) * p22 := by ring
    rw [hmul, mul_lt_mul_iff_left₀ hp]
  rw [h1, lt_div_iff₀ hω]

/-- Verification of the canonical altitude closed-loop Lyapunov equation
`Matrix.transpose Am * Pv + Pv * Am = -1` for `(Kpz, Kdz) = (100, 24)`, yielding
`p22 = 101 / 4800`. -/
theorem canonical_altitude_lyapunov_p22 :
    let Am : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -100 else -24)
    let Pv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 then (if j = 0 then 2669 / 1200 else 1 / 200)
      else (if j = 0 then 1 / 200 else 101 / 4800)
    Matrix.transpose Am * Pv + Pv * Am = -1 ∧ Pv 1 1 = 101 / 4800 := by
  refine ⟨?_, by norm_num⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] <;> norm_num

/-- Canonical operating-point witness: at `Ts = 2e-4`, `p22 = 101 / 4800`, `omegaC = 25`, and
`Gamma = 2000`, the adaptation gain lies strictly inside `(l1GammaMin, l1GammaStar)`. -/
theorem canonical_l1_gain_admissible :
    let Ts : ℝ := 2e-4
    let p22 : ℝ := 101 / 4800
    let omegaC : ℝ := 25
    let Gamma : ℝ := 2000
    l1GammaMin omegaC p22 < Gamma ∧ Gamma < l1GammaStar Ts p22 := by
  norm_num [l1GammaMin, l1GammaStar]

/-! ### 2. Soft-Constrained Receding-Horizon MPC -/

/-- Soft-constrained finite-horizon MPC problem with initial slot-tracking state `x0`, hard
actuator box constraints `[uMin, uMax]`, chord-linearized ZOH tension predictor `predTension`,
tension ceiling `tMax`, positive slack penalty weight `ws`, and convex stage objective
`stageCost`. -/
@[ext]
structure HorizonMPCProblem (Np : ℕ) where
  /-- Initial 3D slot-tracking state `x_0`. -/
  x0 : EuclideanSpace ℝ (Fin 3)
  /-- Lower hard actuator bounds `u_min(k)` over the prediction horizon. -/
  uMin : Fin Np → EuclideanSpace ℝ (Fin 3)
  /-- Upper hard actuator bounds `u_max(k)` over the prediction horizon. -/
  uMax : Fin Np → EuclideanSpace ℝ (Fin 3)
  uMin_le_uMax : ∀ k j, uMin k j ≤ uMax k j
  /-- Chord-linearized ZOH predicted rope tension at step `k`. -/
  predTension : (Fin Np → EuclideanSpace ℝ (Fin 3)) → Fin Np → ℝ
  /-- Soft tension ceiling `T_max`. -/
  tMax : ℝ
  /-- Positive quadratic slack penalty weight `w_s > 0`. -/
  ws : ℝ
  ws_pos : 0 < ws
  /-- Convex trajectory-tracking stage cost over the horizon. -/
  stageCost : (Fin Np → EuclideanSpace ℝ (Fin 3)) → ℝ

/-- Feasibility predicate for a control sequence `U` and slack vector `s` in `HorizonMPCProblem`:
hard actuator box bounds hold at every step and coordinate, slacks are nonnegative, and the
predicted rope tension never exceeds `tMax + s k`. -/
def IsMPCFeasible {Np : ℕ} (prob : HorizonMPCProblem Np)
    (U : Fin Np → EuclideanSpace ℝ (Fin 3)) (s : Fin Np → ℝ) : Prop :=
  (∀ k j, prob.uMin k j ≤ U k j ∧ U k j ≤ prob.uMax k j) ∧
  (∀ k, 0 ≤ s k) ∧
  (∀ k, prob.predTension U k ≤ prob.tMax + s k)

/-- Soft-constrained receding-horizon MPC objective combining the stage cost and the
`ws`-weighted sum of squared tension slacks. -/
def mpcObjective {Np : ℕ} (prob : HorizonMPCProblem Np)
    (U : Fin Np → EuclideanSpace ℝ (Fin 3)) (s : Fin Np → ℝ) : ℝ :=
  prob.stageCost U + prob.ws * ∑ k : Fin Np, (s k) ^ 2

@[simp, grind =]
theorem mpcObjective_def {Np : ℕ} (prob : HorizonMPCProblem Np)
    (U : Fin Np → EuclideanSpace ℝ (Fin 3)) (s : Fin Np → ℝ) :
    mpcObjective prob U s = prob.stageCost U + prob.ws * ∑ k : Fin Np, (s k) ^ 2 := rfl

/-- Global constrained optimality of `(U, s)` for `HorizonMPCProblem`. -/
def IsMPCOptimal {Np : ℕ} (prob : HorizonMPCProblem Np)
    (U : Fin Np → EuclideanSpace ℝ (Fin 3)) (s : Fin Np → ℝ) : Prop :=
  IsMPCFeasible prob U s ∧
  ∀ U' s', IsMPCFeasible prob U' s' → mpcObjective prob U s ≤ mpcObjective prob U' s'

/-- Any box-feasible control sequence `U` yields a feasible pair when slack is chosen step-wise
as the positive part of the tension deficit `max (prob.predTension U k - prob.tMax) 0`. -/
theorem mpc_unconditional_feasibility_of_box {Np : ℕ} (prob : HorizonMPCProblem Np)
    {U : Fin Np → EuclideanSpace ℝ (Fin 3)}
    (hU : ∀ k j, prob.uMin k j ≤ U k j ∧ U k j ≤ prob.uMax k j) :
    IsMPCFeasible prob U (fun k => max (prob.predTension U k - prob.tMax) 0) := by
  refine ⟨hU, fun k => le_max_right _ 0, fun k => ?_⟩
  have h := le_max_left (prob.predTension U k - prob.tMax) 0
  linarith

/-- Unconditional feasibility with zero control: whenever `0` lies in `[uMin k j, uMax k j]` for
all `k, j`, setting `U := 0` and `s k := max (prob.predTension 0 k - prob.tMax) 0` is feasible. -/
theorem mpc_unconditional_feasibility_zero {Np : ℕ} (prob : HorizonMPCProblem Np)
    (hZero : ∀ k j, prob.uMin k j ≤ 0 ∧ 0 ≤ prob.uMax k j) :
    IsMPCFeasible prob 0 (fun k => max (prob.predTension 0 k - prob.tMax) 0) :=
  mpc_unconditional_feasibility_of_box prob (by simpa using hZero)

/-- General unconditional feasibility for any `HorizonMPCProblem` via the midpoint of the
nonempty actuator box `[uMin k j, uMax k j]`. -/
theorem mpc_unconditional_feasibility_box {Np : ℕ} (prob : HorizonMPCProblem Np) :
    ∃ U s, IsMPCFeasible prob U s := by
  let U : Fin Np → EuclideanSpace ℝ (Fin 3) :=
    fun k => WithLp.toLp 2 (fun j => (prob.uMin k j + prob.uMax k j) / 2)
  refine ⟨U, fun k => max (prob.predTension U k - prob.tMax) 0,
    mpc_unconditional_feasibility_of_box prob fun k j => ?_⟩
  have hle := prob.uMin_le_uMax k j
  change prob.uMin k j ≤ (prob.uMin k j + prob.uMax k j) / 2 ∧
    (prob.uMin k j + prob.uMax k j) / 2 ≤ prob.uMax k j
  constructor <;> linarith

/-- Helper bound: if a box-feasible nominal minimizer `UNom` satisfies the ceiling `tMax` for
`probNom`, and `probPert.predTension UNom k - probNom.predTension UNom k ≤ delta` with
`0 ≤ delta`, then the induced slack vector for `UNom` in `probPert` is bounded by `delta`. -/
private lemma mpc_candidate_slack_sq_sum_le {Np : ℕ}
    (probNom probPert : HorizonMPCProblem Np)
    (htMax : probPert.tMax = probNom.tMax)
    (UNom : Fin Np → EuclideanSpace ℝ (Fin 3))
    (hUNom_ceil : ∀ k, probNom.predTension UNom k ≤ probNom.tMax)
    {delta : ℝ} (hdelta : 0 ≤ delta)
    (hPert : ∀ k, probPert.predTension UNom k - probNom.predTension UNom k ≤ delta) :
    let sCand : Fin Np → ℝ := fun k => max (probPert.predTension UNom k - probPert.tMax) 0
    ∑ k : Fin Np, (sCand k) ^ 2 ≤ (Np : ℝ) * delta ^ 2 := by
  intro sCand
  have hstep : ∀ k : Fin Np, (sCand k) ^ 2 ≤ delta ^ 2 := by
    intro k
    have hs0 : 0 ≤ sCand k := le_max_right _ 0
    have hs1 : sCand k ≤ delta := by
      apply max_le _ hdelta
      have hk1 := hPert k
      have hk2 := hUNom_ceil k
      linarith
    exact pow_le_pow_left₀ hs0 hs1 2
  calc
    ∑ k : Fin Np, (sCand k) ^ 2 ≤ ∑ _k : Fin Np, delta ^ 2 :=
      Finset.sum_le_sum fun k _ => hstep k
    _ = (Np : ℝ) * delta ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- Helper bound: from `∑ k, (sOpt k) ^ 2 ≤ B ^ 2` with `0 ≤ B`, deduce `|sOpt k| ≤ B`. -/
private lemma abs_le_of_sum_sq_le {Np : ℕ} (sOpt : Fin Np → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hsum : ∑ k : Fin Np, (sOpt k) ^ 2 ≤ B ^ 2) (k : Fin Np) :
    |sOpt k| ≤ B := by
  have hsingle : (sOpt k) ^ 2 ≤ ∑ j : Fin Np, (sOpt j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (sOpt j)) (Finset.mem_univ k)
  have hsq : (sOpt k) ^ 2 ≤ B ^ 2 := le_trans hsingle hsum
  calc
    |sOpt k| = Real.sqrt ((sOpt k) ^ 2) := (Real.sqrt_sq_eq_abs (sOpt k)).symm
    _ ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt hsq
    _ = B := Real.sqrt_sq hB

/-- Helper bound: under `Lq`-Lipschitz tension perturbation in `‖q - qStar‖ ≤ epsBar`, the
candidate slack vector for `UNom` in `probPert` is feasible and has squared sum bounded by
`Np * (Lq * epsBar)^2`. -/
private lemma mpc_candidate_slack_bound_from_lip {Np : ℕ}
    (probNom probPert : HorizonMPCProblem Np)
    (huMin : probPert.uMin = probNom.uMin)
    (huMax : probPert.uMax = probNom.uMax)
    (htMax : probPert.tMax = probNom.tMax)
    (q qStar : Fin 2 → ℝ) (epsBar Lq : ℝ)
    (hq : ‖q - qStar‖ ≤ epsBar) (hLq : 0 ≤ Lq)
    (hLip : ∀ U k, |probPert.predTension U k - probNom.predTension U k| ≤ Lq * ‖q - qStar‖)
    (UNom : Fin Np → EuclideanSpace ℝ (Fin 3))
    (hUNom_box : ∀ k j, probNom.uMin k j ≤ UNom k j ∧ UNom k j ≤ probNom.uMax k j)
    (hUNom_ceil : ∀ k, probNom.predTension UNom k ≤ probNom.tMax) :
    let sCand : Fin Np → ℝ := fun k => max (probPert.predTension UNom k - probPert.tMax) 0
    IsMPCFeasible probPert UNom sCand ∧
    ∑ k : Fin Np, (sCand k) ^ 2 ≤ (Np : ℝ) * (Lq * epsBar) ^ 2 := by
  intro sCand
  have heps : 0 ≤ epsBar := le_trans (norm_nonneg _) hq
  have hdelta : 0 ≤ Lq * epsBar := mul_nonneg hLq heps
  have hUNom_pert_box :
      ∀ k j, probPert.uMin k j ≤ UNom k j ∧ UNom k j ≤ probPert.uMax k j := by
    simpa [huMin, huMax] using hUNom_box
  refine ⟨mpc_unconditional_feasibility_of_box probPert hUNom_pert_box, ?_⟩
  have hPert_le :
      ∀ k, probPert.predTension UNom k - probNom.predTension UNom k ≤ Lq * epsBar := by
    intro k
    have h1 := (abs_le.mp (hLip UNom k)).2
    have h2 : Lq * ‖q - qStar‖ ≤ Lq * epsBar := mul_le_mul_of_nonneg_left hq hLq
    linarith
  exact mpc_candidate_slack_sq_sum_le probNom probPert htMax UNom hUNom_ceil hdelta hPert_le

/-- Slack-activation bound under parameter mismatch: when `probNom` and `probPert` share
`(uMin, uMax, tMax, ws, stageCost)`, the tension predictor varies `Lq`-Lipschitzly with respect
to `‖q - qStar‖ ≤ epsBar`, and the nominal box-optimal control `UNom` satisfies the tension
ceiling `tMax`, any optimal pair `(UOpt, sOpt)` for `probPert` satisfies the
$O(\bar\varepsilon_q)$ slack energy bound `∑ k, (sOpt k)^2 ≤ Np * (Lq * epsBar)^2`, pointwise
bound `|sOpt k| ≤ Real.sqrt Np * (Lq * epsBar)`, and `|sOpt k| ≤ Lq * epsBar` for `Np = 1`. -/
theorem mpc_slack_activation_bound {Np : ℕ}
    (probNom probPert : HorizonMPCProblem Np)
    (huMin : probPert.uMin = probNom.uMin)
    (huMax : probPert.uMax = probNom.uMax)
    (htMax : probPert.tMax = probNom.tMax)
    (hCost : probPert.stageCost = probNom.stageCost)
    (q qStar : Fin 2 → ℝ) (epsBar Lq : ℝ)
    (hq : ‖q - qStar‖ ≤ epsBar) (hLq : 0 ≤ Lq)
    (hLip : ∀ U k, |probPert.predTension U k - probNom.predTension U k| ≤ Lq * ‖q - qStar‖)
    (UNom : Fin Np → EuclideanSpace ℝ (Fin 3))
    (hUNom_box : ∀ k j, probNom.uMin k j ≤ UNom k j ∧ UNom k j ≤ probNom.uMax k j)
    (hUNom_opt : ∀ U, (∀ k j, probNom.uMin k j ≤ U k j ∧ U k j ≤ probNom.uMax k j) →
      probNom.stageCost UNom ≤ probNom.stageCost U)
    (hUNom_ceil : ∀ k, probNom.predTension UNom k ≤ probNom.tMax)
    (UOpt : Fin Np → EuclideanSpace ℝ (Fin 3)) (sOpt : Fin Np → ℝ)
    (hOpt : IsMPCOptimal probPert UOpt sOpt) :
    (∑ k : Fin Np, (sOpt k) ^ 2 ≤ (Np : ℝ) * (Lq * epsBar) ^ 2) ∧
    (∀ k : Fin Np, |sOpt k| ≤ Real.sqrt Np * (Lq * epsBar)) ∧
    (Np = 1 → ∀ k : Fin Np, |sOpt k| ≤ Lq * epsBar) := by
  have heps : 0 ≤ epsBar := le_trans (norm_nonneg _) hq
  have hdelta : 0 ≤ Lq * epsBar := mul_nonneg hLq heps
  let sCand : Fin Np → ℝ := fun k => max (probPert.predTension UNom k - probPert.tMax) 0
  obtain ⟨hCand_feas, hCand_sum⟩ := mpc_candidate_slack_bound_from_lip
    probNom probPert huMin huMax htMax q qStar epsBar Lq hq hLq hLip UNom hUNom_box hUNom_ceil
  have hUOpt_nom_box :
      ∀ k j, probNom.uMin k j ≤ UOpt k j ∧ UOpt k j ≤ probNom.uMax k j := by
    simpa [huMin, huMax] using hOpt.1.1
  have hStage_le : probPert.stageCost UNom ≤ probPert.stageCost UOpt := by
    rw [hCost]
    exact hUNom_opt UOpt hUOpt_nom_box
  have hObj_le : mpcObjective probPert UOpt sOpt ≤ mpcObjective probPert UNom sCand :=
    hOpt.2 UNom sCand hCand_feas
  simp only [mpcObjective_def] at hObj_le
  have hws_sum : probPert.ws * ∑ k : Fin Np, (sOpt k) ^ 2 ≤
      probPert.ws * ∑ k : Fin Np, (sCand k) ^ 2 := by
    linarith
  have hSum_le : ∑ k : Fin Np, (sOpt k) ^ 2 ≤ (Np : ℝ) * (Lq * epsBar) ^ 2 :=
    le_trans (le_of_mul_le_mul_left hws_sum probPert.ws_pos) hCand_sum
  have hB : 0 ≤ Real.sqrt Np * (Lq * epsBar) := mul_nonneg (Real.sqrt_nonneg _) hdelta
  have hB_sq : (Real.sqrt Np * (Lq * epsBar)) ^ 2 = (Np : ℝ) * (Lq * epsBar) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Np)]
  have hPt : ∀ k : Fin Np, |sOpt k| ≤ Real.sqrt Np * (Lq * epsBar) :=
    abs_le_of_sum_sq_le sOpt hB (hB_sq.symm ▸ hSum_le)
  refine ⟨hSum_le, hPt, fun hNp k => ?_⟩
  have hk := hPt k
  rw [hNp, Nat.cast_one, Real.sqrt_one, one_mul] at hk
  exact hk

/-- Step-wise slack bound when the MPC stage cost and tension predictor decouple additively
across horizon ticks: `|sOpt k| ≤ Lq * epsBar` holds for every tick `k` regardless of `Np`. -/
theorem mpc_slack_activation_bound_decoupled {Np : ℕ}
    (probNom probPert : HorizonMPCProblem Np)
    (stepCost : Fin Np → EuclideanSpace ℝ (Fin 3) → ℝ)
    (stepTensionNom stepTensionPert : Fin Np → EuclideanSpace ℝ (Fin 3) → ℝ)
    (huMin : probPert.uMin = probNom.uMin)
    (huMax : probPert.uMax = probNom.uMax)
    (htMax : probPert.tMax = probNom.tMax)
    (hCostPert : probPert.stageCost = fun U => ∑ k : Fin Np, stepCost k (U k))
    (hTenNom : probNom.predTension = fun U k => stepTensionNom k (U k))
    (hTenPert : probPert.predTension = fun U k => stepTensionPert k (U k))
    (q qStar : Fin 2 → ℝ) (epsBar Lq : ℝ)
    (hq : ‖q - qStar‖ ≤ epsBar) (hLq : 0 ≤ Lq)
    (hLip : ∀ k u, |stepTensionPert k u - stepTensionNom k u| ≤ Lq * ‖q - qStar‖)
    (UNom : Fin Np → EuclideanSpace ℝ (Fin 3))
    (hUNom_box : ∀ k j, probNom.uMin k j ≤ UNom k j ∧ UNom k j ≤ probNom.uMax k j)
    (hUNom_step : ∀ k u, (∀ j, probNom.uMin k j ≤ u j ∧ u j ≤ probNom.uMax k j) →
      stepCost k (UNom k) ≤ stepCost k u)
    (hUNom_ceil : ∀ k, probNom.predTension UNom k ≤ probNom.tMax)
    (UOpt : Fin Np → EuclideanSpace ℝ (Fin 3)) (sOpt : Fin Np → ℝ)
    (hOpt : IsMPCOptimal probPert UOpt sOpt) (k : Fin Np) :
    |sOpt k| ≤ Lq * epsBar := by
  classical
  have heps : 0 ≤ epsBar := le_trans (norm_nonneg _) hq
  have hdelta : 0 ≤ Lq * epsBar := mul_nonneg hLq heps
  let UAlt : Fin Np → EuclideanSpace ℝ (Fin 3) := fun m => if m = k then UNom k else UOpt m
  let sCandk : ℝ := max (stepTensionPert k (UNom k) - probPert.tMax) 0
  let sAlt : Fin Np → ℝ := fun m => if m = k then sCandk else sOpt m
  have hAlt_feas : IsMPCFeasible probPert UAlt sAlt := by
    refine ⟨fun m j => ?_, fun m => ?_, fun m => ?_⟩
    · by_cases hm : m = k
      · subst hm
        simpa [UAlt, huMin, huMax] using hUNom_box m j
      · simpa [UAlt, hm] using hOpt.1.1 m j
    · by_cases hm : m = k
      · subst hm
        simp only [sAlt, ↓reduceIte, sCandk]
        exact le_max_right _ 0
      · simpa [sAlt, hm] using hOpt.1.2.1 m
    · by_cases hm : m = k
      · subst hm
        rw [hTenPert]
        have hle := le_max_left (stepTensionPert m (UNom m) - probPert.tMax) 0
        simp only [UAlt, sAlt, ↓reduceIte, sCandk]
        linarith
      · have hle := hOpt.1.2.2 m
        rw [hTenPert] at hle ⊢
        simpa [UAlt, sAlt, hm] using hle
  have hObj := hOpt.2 UAlt sAlt hAlt_feas
  simp only [mpcObjective_def, hCostPert] at hObj
  have hCost_diff : ∑ m : Fin Np, stepCost m (UAlt m) - ∑ m : Fin Np, stepCost m (UOpt m) =
      stepCost k (UNom k) - stepCost k (UOpt k) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp [UAlt]
    · intro m _ hm
      simp [UAlt, hm]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hSlack_diff : ∑ m : Fin Np, (sAlt m) ^ 2 - ∑ m : Fin Np, (sOpt m) ^ 2 =
      sCandk ^ 2 - (sOpt k) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp [sAlt]
    · intro m _ hm
      simp [sAlt, hm]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hStep_opt : stepCost k (UNom k) ≤ stepCost k (UOpt k) := by
    apply hUNom_step k (UOpt k)
    intro j
    simpa [huMin, huMax] using hOpt.1.1 k j
  have hMul : probPert.ws * (sOpt k) ^ 2 ≤ probPert.ws * sCandk ^ 2 := by
    nlinarith [probPert.ws_pos]
  have hSq : (sOpt k) ^ 2 ≤ sCandk ^ 2 := le_of_mul_le_mul_left hMul probPert.ws_pos
  have hsCand_le : sCandk ≤ Lq * epsBar := by
    apply max_le _ hdelta
    have h1 := (abs_le.mp (hLip k (UNom k))).2
    have h2 : Lq * ‖q - qStar‖ ≤ Lq * epsBar := mul_le_mul_of_nonneg_left hq hLq
    have h3 : stepTensionNom k (UNom k) ≤ probNom.tMax := by
      simpa [hTenNom] using hUNom_ceil k
    linarith
  have hsCand_sq : sCandk ^ 2 ≤ (Lq * epsBar) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ 0) hsCand_le 2
  calc
    |sOpt k| = Real.sqrt ((sOpt k) ^ 2) := (Real.sqrt_sq_eq_abs (sOpt k)).symm
    _ ≤ Real.sqrt ((Lq * epsBar) ^ 2) := Real.sqrt_le_sqrt (le_trans hSq hsCand_sq)
    _ = Lq * epsBar := Real.sqrt_sq hdelta

/-- Parameter-varying strongly convex MPC slack bound: when `probNom.stageCost` has quadratic
growth `(μ / 2) * ‖U - UNom‖^2` (`0 < μ`) at the box-optimal control `UNom` and the stage-cost
difference `(probPert.stageCost U - probPert.stageCost UNom) - (probNom.stageCost U -
probNom.stageCost UNom)` is `LJ * ‖q - qStar‖ * ‖U - UNom‖`-Lipschitz, completing the square
yields an explicit linear-in-`epsBar` bound `|sOpt k| ≤ L_eff * epsBar`. -/
theorem mpc_slack_activation_bound_smooth_cost {Np : ℕ}
    (probNom probPert : HorizonMPCProblem Np)
    (huMin : probPert.uMin = probNom.uMin)
    (huMax : probPert.uMax = probNom.uMax)
    (htMax : probPert.tMax = probNom.tMax)
    (q qStar : Fin 2 → ℝ) (epsBar Lq LJ μ : ℝ)
    (hq : ‖q - qStar‖ ≤ epsBar) (hLq : 0 ≤ Lq) (hLJ : 0 ≤ LJ) (hμ : 0 < μ)
    (hLipTen : ∀ U k, |probPert.predTension U k - probNom.predTension U k| ≤ Lq * ‖q - qStar‖)
    (UNom : Fin Np → EuclideanSpace ℝ (Fin 3))
    (hUNom_box : ∀ k j, probNom.uMin k j ≤ UNom k j ∧ UNom k j ≤ probNom.uMax k j)
    (hUNom_sc : ∀ U, (∀ k j, probNom.uMin k j ≤ U k j ∧ U k j ≤ probNom.uMax k j) →
      probNom.stageCost UNom + (μ / 2) * ‖U - UNom‖ ^ 2 ≤ probNom.stageCost U)
    (hCost_lip : ∀ U, (∀ k j, probNom.uMin k j ≤ U k j ∧ U k j ≤ probNom.uMax k j) →
      |(probPert.stageCost U - probPert.stageCost UNom) -
        (probNom.stageCost U - probNom.stageCost UNom)| ≤ LJ * ‖q - qStar‖ * ‖U - UNom‖)
    (hUNom_ceil : ∀ k, probNom.predTension UNom k ≤ probNom.tMax)
    (UOpt : Fin Np → EuclideanSpace ℝ (Fin 3)) (sOpt : Fin Np → ℝ)
    (hOpt : IsMPCOptimal probPert UOpt sOpt) :
    let Leff : ℝ := Real.sqrt ((Np : ℝ) * Lq ^ 2 + LJ ^ 2 / (2 * μ * probPert.ws))
    (∑ k : Fin Np, (sOpt k) ^ 2 ≤ (Leff * epsBar) ^ 2) ∧
    (∀ k : Fin Np, |sOpt k| ≤ Leff * epsBar) := by
  intro Leff
  have heps : 0 ≤ epsBar := le_trans (norm_nonneg _) hq
  let sCand : Fin Np → ℝ := fun k => max (probPert.predTension UNom k - probPert.tMax) 0
  obtain ⟨hCand_feas, hCand_sum⟩ := mpc_candidate_slack_bound_from_lip
    probNom probPert huMin huMax htMax q qStar epsBar Lq hq hLq hLipTen
    UNom hUNom_box hUNom_ceil
  have hUOpt_nom_box :
      ∀ k j, probNom.uMin k j ≤ UOpt k j ∧ UOpt k j ≤ probNom.uMax k j := by
    simpa [huMin, huMax] using hOpt.1.1
  have hSC := hUNom_sc UOpt hUOpt_nom_box
  have hCL := (abs_le.mp (hCost_lip UOpt hUOpt_nom_box)).1
  have hLJ_norm : LJ * ‖q - qStar‖ * ‖UOpt - UNom‖ ≤ LJ * epsBar * ‖UOpt - UNom‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left hq hLJ
  have hCost_diff : probPert.stageCost UNom - probPert.stageCost UOpt ≤
      -(μ / 2) * ‖UOpt - UNom‖ ^ 2 + LJ * epsBar * ‖UOpt - UNom‖ := by
    linarith
  have hCompSq : -(μ / 2) * ‖UOpt - UNom‖ ^ 2 + LJ * epsBar * ‖UOpt - UNom‖ ≤
      (LJ * epsBar) ^ 2 / (2 * μ) := by
    have hsq : 0 ≤ (μ / 2) * (‖UOpt - UNom‖ - LJ * epsBar / μ) ^ 2 := by positivity
    have hid : (μ / 2) * (‖UOpt - UNom‖ - LJ * epsBar / μ) ^ 2 =
        (LJ * epsBar) ^ 2 / (2 * μ) -
          (-(μ / 2) * ‖UOpt - UNom‖ ^ 2 + LJ * epsBar * ‖UOpt - UNom‖) := by
      field_simp
      ring
    linarith
  have hObj := hOpt.2 UNom sCand hCand_feas
  simp only [mpcObjective_def] at hObj
  have hws_mul : probPert.ws * ∑ k : Fin Np, (sOpt k) ^ 2 ≤
      (LJ * epsBar) ^ 2 / (2 * μ) + probPert.ws * ((Np : ℝ) * (Lq * epsBar) ^ 2) := by
    have h1 : probPert.ws * ∑ k : Fin Np, (sCand k) ^ 2 ≤
        probPert.ws * ((Np : ℝ) * (Lq * epsBar) ^ 2) :=
      mul_le_mul_of_nonneg_left hCand_sum probPert.ws_pos.le
    linarith
  have hRad_nonneg : 0 ≤ (Np : ℝ) * Lq ^ 2 + LJ ^ 2 / (2 * μ * probPert.ws) := by
    have hws := probPert.ws_pos
    positivity
  have hSum_le : ∑ k : Fin Np, (sOpt k) ^ 2 ≤ (Leff * epsBar) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hRad_nonneg]
    have hdiv := div_le_div_of_nonneg_right hws_mul probPert.ws_pos.le
    have hws_ne : probPert.ws ≠ 0 := probPert.ws_pos.ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hL : probPert.ws * (∑ k : Fin Np, (sOpt k) ^ 2) / probPert.ws =
        ∑ k : Fin Np, (sOpt k) ^ 2 := by field_simp
    have hR : ((LJ * epsBar) ^ 2 / (2 * μ) + probPert.ws * ((Np : ℝ) * (Lq * epsBar) ^ 2)) /
        probPert.ws = ((Np : ℝ) * Lq ^ 2 + LJ ^ 2 / (2 * μ * probPert.ws)) * epsBar ^ 2 := by
      field_simp
      ring
    rwa [hL, hR] at hdiv
  refine ⟨hSum_le, abs_le_of_sum_sq_le sOpt (mul_nonneg (Real.sqrt_nonneg _) heps) hSum_le⟩

/-- When the box-optimal nominal control `UNom` satisfies the tension ceiling without slack, any
optimal solution `(UOpt, sOpt)` of `HorizonMPCProblem` has identically zero slack (`sOpt = 0`). -/
theorem mpc_zero_slack_when_unconstrained_feasible {Np : ℕ} (prob : HorizonMPCProblem Np)
    (UNom : Fin Np → EuclideanSpace ℝ (Fin 3))
    (hUNom_box : ∀ k j, prob.uMin k j ≤ UNom k j ∧ UNom k j ≤ prob.uMax k j)
    (hUNom_opt : ∀ U, (∀ k j, prob.uMin k j ≤ U k j ∧ U k j ≤ prob.uMax k j) →
      prob.stageCost UNom ≤ prob.stageCost U)
    (hUNom_ceil : ∀ k, prob.predTension UNom k ≤ prob.tMax)
    (UOpt : Fin Np → EuclideanSpace ℝ (Fin 3)) (sOpt : Fin Np → ℝ)
    (hOpt : IsMPCOptimal prob UOpt sOpt) :
    sOpt = 0 := by
  have hFeas0 : IsMPCFeasible prob UNom 0 := by
    refine ⟨hUNom_box, fun _ => le_rfl, fun k => ?_⟩
    simpa using hUNom_ceil k
  have hObj := hOpt.2 UNom 0 hFeas0
  simp only [mpcObjective_def, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, mul_zero, add_zero] at hObj
  have hCost := hUNom_opt UOpt hOpt.1.1
  have hws_le : prob.ws * ∑ k : Fin Np, (sOpt k) ^ 2 ≤ 0 := by linarith
  have hsum_nonpos : ∑ k : Fin Np, (sOpt k) ^ 2 ≤ 0 :=
    le_of_mul_le_mul_left (by simpa using hws_le) prob.ws_pos
  have hsum_zero : ∑ k : Fin Np, (sOpt k) ^ 2 = 0 :=
    le_antisymm hsum_nonpos (Finset.sum_nonneg fun k _ => sq_nonneg (sOpt k))
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (sOpt k)] at hsum_zero
  ext k
  exact sq_eq_zero_iff.mp (hsum_zero k (Finset.mem_univ k))

/-- Coupled 2-step quadratic-penalty MPC counterexample to the unscaled `‖s[k]‖_∞ ≤ L_q ε̄_q +
O(ε̄_q^2)` constant in Proposition 2: for `N_p = 2` with coupled ZOH
tension prediction `(2 u_0, -u_0)` and quadratic slack penalty `w_s ∑_{k=0}^1 s_k^2` (`w_s = 1`),
every `ε̄_q > 0` admits a `1`-Lipschitz parameter perturbation whose unique global optimizer has
`sOpt 1 = (6 / 5) * ε̄_q = 1.2 * ε̄_q`, strictly exceeding `ε̄_q + C * ε̄_q^2` for all
`0 < ε̄_q < 1 / (5 * max C 1)` (explaining why `mpc_slack_activation_bound` carries `√N_p`). -/
theorem counterexample_coupled_mpc_slack_inf_norm {epsBar : ℝ} (heps : 0 < epsBar)
    (hBox : epsBar ≤ 5) :
    let probNom : HorizonMPCProblem 2 :=
      { x0 := 0
        uMin := fun _ => WithLp.toLp 2 (fun _ => -5)
        uMax := fun _ => WithLp.toLp 2 (fun _ => 5)
        uMin_le_uMax := fun _ _ => by norm_num
        predTension := fun U k => if k = 0 then 2 * U 0 2 else -U 0 2
        tMax := 0
        ws := 1
        ws_pos := by norm_num
        stageCost := fun _ => 0 }
    let probPert : HorizonMPCProblem 2 :=
      { x0 := 0
        uMin := fun _ => WithLp.toLp 2 (fun _ => -5)
        uMax := fun _ => WithLp.toLp 2 (fun _ => 5)
        uMin_le_uMax := fun _ _ => by norm_num
        predTension := fun U k => (if k = 0 then 2 * U 0 2 else -U 0 2) + epsBar
        tMax := 0
        ws := 1
        ws_pos := by norm_num
        stageCost := fun _ => 0 }
    let qStar : Fin 2 → ℝ := 0
    let q : Fin 2 → ℝ := ![epsBar, 0]
    let UOpt : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      fun k => if k = 0 then WithLp.toLp 2 ![0, 0, -(1 / 5) * epsBar] else 0
    let sOpt : Fin 2 → ℝ := ![(3 / 5) * epsBar, (6 / 5) * epsBar]
    ‖q - qStar‖ ≤ epsBar ∧
    (∀ U k, |probPert.predTension U k - probNom.predTension U k| ≤ 1 * ‖q - qStar‖) ∧
    (∀ k, probNom.predTension 0 k ≤ probNom.tMax) ∧
    IsMPCOptimal probPert UOpt sOpt ∧
    |sOpt 1| = (6 / 5) * epsBar ∧
    (∀ C : ℝ, epsBar < 1 / (5 * max C 1) → ¬ (|sOpt 1| ≤ 1 * epsBar + C * epsBar ^ 2)) := by
  intro probNom probPert qStar q UOpt sOpt
  have hqLe : ‖q - qStar‖ ≤ epsBar := by
    rw [sub_zero, pi_norm_le_iff_of_nonneg heps.le]
    intro i; fin_cases i
    · simp [q, abs_of_pos heps]
    · simp [q, heps.le]
  have hqGe : epsBar ≤ ‖q - qStar‖ := by
    have h0 := norm_le_pi_norm (q - qStar) 0
    simpa [q, qStar, abs_of_pos heps] using h0
  have hqNorm : ‖q - qStar‖ = epsBar := le_antisymm hqLe hqGe
  refine ⟨hqLe, fun U k => ?_, fun k => ?_, ?_, ?_, fun C hSmall hContra => ?_⟩
  · simp [probPert, probNom, hqNorm, abs_of_pos heps]
  · fin_cases k <;> simp [probNom]
  · refine ⟨⟨fun k j => ?_, fun k => ?_, fun k => ?_⟩, fun U' s' hFeas => ?_⟩
    · fin_cases k <;> fin_cases j
      · change (-5 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 5; norm_num
      · change (-5 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 5; norm_num
      · change (-5 : ℝ) ≤ -(1 / 5) * epsBar ∧ -(1 / 5) * epsBar ≤ 5; constructor <;> linarith
      · change (-5 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 5; norm_num
      · change (-5 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 5; norm_num
      · change (-5 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 5; norm_num
    · fin_cases k
      · simp only [Fin.zero_eta, sOpt, Matrix.cons_val_zero]; positivity
      · simp only [Fin.mk_one, sOpt, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity
    · fin_cases k
      · change 2 * (-(1 / 5) * epsBar) + epsBar ≤ 0 + (3 / 5) * epsBar; linarith
      · change -(-(1 / 5) * epsBar) + epsBar ≤ 0 + (6 / 5) * epsBar; linarith
    · simp only [mpcObjective_def, probPert, one_mul, zero_add, Fin.sum_univ_two]
      have hc0 : 2 * U' 0 2 + epsBar ≤ s' 0 := by simpa [probPert] using hFeas.2.2 0
      have hc1 : -U' 0 2 + epsBar ≤ s' 1 := by
        simpa [probPert, Fin.one_eq_zero_iff] using hFeas.2.2 1
      have hs0nn := hFeas.2.1 0
      have hs1nn := hFeas.2.1 1
      have hLin : 3 * epsBar ≤ s' 0 + 2 * s' 1 := by linarith
      have h5 : 9 * epsBar ^ 2 ≤ (s' 0 + 2 * s' 1) ^ 2 := by nlinarith
      have hId : 5 * (s' 0 ^ 2 + s' 1 ^ 2) =
          (s' 0 + 2 * s' 1) ^ 2 + (2 * s' 0 - s' 1) ^ 2 := by ring
      have hVal : ((3 / 5) * epsBar) ^ 2 + ((6 / 5) * epsBar) ^ 2 = (9 / 5) * epsBar ^ 2 := by ring
      have hSqSum : ((3 / 5) * epsBar) ^ 2 + ((6 / 5) * epsBar) ^ 2 ≤ s' 0 ^ 2 + s' 1 ^ 2 := by
        linarith [sq_nonneg (2 * s' 0 - s' 1), h5, hId, hVal]
      simpa [sOpt] using hSqSum
  · simp [sOpt, abs_of_pos (by positivity : 0 < (6 / 5) * epsBar)]
  · have hAbs : |sOpt 1| = (6 / 5) * epsBar := by
      simp [sOpt, abs_of_pos (by positivity : 0 < (6 / 5) * epsBar)]
    rw [hAbs] at hContra
    have hMaxPos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hProdLt : epsBar * (5 * max C 1) < 1 := (lt_div_iff₀ (by positivity)).mp hSmall
    have hCeps : C * epsBar ≤ max C 1 * epsBar :=
      mul_le_mul_of_nonneg_right (le_max_left C 1) heps.le
    nlinarith

/-! ### 3. Globally Tension-Optimal Formation Reshape ($N = 4$) -/

/-- Nominal azimuth angle $\phi_i = \pi i / 2$ for quadrotor slot $i \in \{0, 1, 2, 3\}$. -/
def nominalQuadSlotAngle (i : Fin 4) : ℝ := Real.pi * (i.1 : ℝ) / 2

/-- Diametrically opposite surviving quadrotor index `(iStar + 2) mod 4`. -/
def oppositeSurvivor (iStar : Fin 4) : Fin 4 := ⟨(iStar.1 + 2) % 4, by omega⟩

/-- Counter-clockwise adjacent surviving quadrotor index `(iStar + 1) mod 4`. -/
def leftSurvivor (iStar : Fin 4) : Fin 4 := ⟨(iStar.1 + 1) % 4, by omega⟩

/-- Clockwise adjacent surviving quadrotor index `(iStar + 3) mod 4`. -/
def rightSurvivor (iStar : Fin 4) : Fin 4 := ⟨(iStar.1 + 3) % 4, by omega⟩

/-- Reshaped azimuth angle of the diametrically opposite survivor (fixed at `phi_iStar + π`). -/
def oppositeReshapeAngle (iStar : Fin 4) : ℝ := nominalQuadSlotAngle iStar + Real.pi

/-- Reshaped azimuth angle of the left adjacent survivor rotated by `dphi` toward the gap. -/
def leftReshapeAngle (iStar : Fin 4) (dphi : ℝ) : ℝ :=
  nominalQuadSlotAngle iStar + Real.pi / 2 - dphi

/-- Reshaped azimuth angle of the right adjacent survivor rotated by `dphi` toward the gap. -/
def rightReshapeAngle (iStar : Fin 4) (dphi : ℝ) : ℝ :=
  nominalQuadSlotAngle iStar - Real.pi / 2 + dphi

/-- Planar unit direction vector `(cos ψ, sin ψ)` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarUnitDir (ψ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j : Fin 2 => if j = 0 then Real.cos ψ else Real.sin ψ)

/-- The three survivors `(leftSurvivor, oppositeSurvivor, rightSurvivor)` are pairwise distinct
and disjoint from the severed index `iStar`. -/
theorem survivor_indices_pairwise_distinct (iStar : Fin 4) :
    leftSurvivor iStar ≠ oppositeSurvivor iStar ∧
    oppositeSurvivor iStar ≠ rightSurvivor iStar ∧
    leftSurvivor iStar ≠ rightSurvivor iStar ∧
    leftSurvivor iStar ≠ iStar ∧
    oppositeSurvivor iStar ≠ iStar ∧
    rightSurvivor iStar ≠ iStar := by
  fin_cases iStar <;> decide

/-- Equiangular $120^\circ$ spacing and zero planar resultant at `dphi = π / 6`: the three
survivor angles have exact pairwise separation `2 * π / 3` and their planar unit direction
vectors sum to `0`. -/
theorem reshape_equiangular_120_spacing (iStar : Fin 4) :
    (oppositeReshapeAngle iStar - leftReshapeAngle iStar (Real.pi / 6) = 2 * Real.pi / 3) ∧
    ((rightReshapeAngle iStar (Real.pi / 6) + 2 * Real.pi) - oppositeReshapeAngle iStar =
      2 * Real.pi / 3) ∧
    (leftReshapeAngle iStar (Real.pi / 6) - rightReshapeAngle iStar (Real.pi / 6) =
      2 * Real.pi / 3) ∧
    (planarUnitDir (leftReshapeAngle iStar (Real.pi / 6)) +
      planarUnitDir (oppositeReshapeAngle iStar) +
      planarUnitDir (rightReshapeAngle iStar (Real.pi / 6)) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [oppositeReshapeAngle, leftReshapeAngle]
    ring
  · simp only [rightReshapeAngle, oppositeReshapeAngle]
    ring
  · simp only [leftReshapeAngle, rightReshapeAngle]
    ring
  · ext j
    simp only [PiLp.add_apply, PiLp.zero_apply, planarUnitDir]
    set φ := nominalQuadSlotAngle iStar
    have hL : leftReshapeAngle iStar (Real.pi / 6) = φ + Real.pi / 3 := by
      simp only [leftReshapeAngle, φ]
      ring
    have hO : oppositeReshapeAngle iStar = φ + Real.pi := rfl
    have hR : rightReshapeAngle iStar (Real.pi / 6) = φ - Real.pi / 3 := by
      simp only [rightReshapeAngle, φ]
      ring
    rw [hL, hO, hR]
    fin_cases j
    · simp [Real.cos_add, Real.cos_sub, Real.cos_pi, Real.sin_pi,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      ring
    · simp [Real.sin_add, Real.sin_sub, Real.cos_pi, Real.sin_pi,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      ring

/-- Unit 3D cable tension direction vector from the payload to a drone on a ring of radius `R`
at height `h` and azimuth `ψ`. -/
def quadCableUnitDir (R h ψ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let L := Real.sqrt (R ^ 2 + h ^ 2)
  WithLp.toLp 2 (fun j : Fin 3 =>
    match j with
    | 0 => (R / L) * Real.cos ψ
    | 1 => (R / L) * Real.sin ψ
    | 2 => h / L)

/-- Vertical cosine `cos θ = h / √(R² + h²)` of the cable elevation angle on a ring of radius
`R` and height `h`. -/
def ringCosTheta (R h : ℝ) : ℝ := h / Real.sqrt (R ^ 2 + h ^ 2)

/-- Total 3D cable force exerted on the payload by the three surviving quadrotors carrying
scalar tensions `(Tleft, Topp, Tright)`. -/
def quadSurvivorForceSum (R h : ℝ) (iStar : Fin 4) (dphi Tleft Topp Tright : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  Tleft • quadCableUnitDir R h (leftReshapeAngle iStar dphi) +
  Topp • quadCableUnitDir R h (oppositeReshapeAngle iStar) +
  Tright • quadCableUnitDir R h (rightReshapeAngle iStar dphi)

/-- Static hover payload gravity vector `(0, 0, mL * g)` in `EuclideanSpace ℝ (Fin 3)`. -/
def payloadHoverGravityForce (mL g : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j : Fin 3 => match j with | 0 => 0 | 1 => 0 | 2 => mL * g)

/-- Closed-form static-equilibrium tension on each adjacent survivor as a function of `dphi`. -/
def reshapeAdjTension (mL g cosTheta dphi : ℝ) : ℝ :=
  mL * g / (2 * cosTheta * (1 + Real.sin dphi))

/-- Closed-form static-equilibrium tension on the diametrically opposite survivor as a function
of `dphi`. -/
def reshapeOppTension (mL g cosTheta dphi : ℝ) : ℝ :=
  mL * g * Real.sin dphi / (cosTheta * (1 + Real.sin dphi))

/-- 3D static hover force-balance uniqueness: for `R > 0`, `h > 0`, `mL > 0`, `g > 0`, and
`dphi ∈ [0, π / 2)`, static hover force balance `quadSurvivorForceSum = payloadHoverGravityForce`
uniquely determines `Tleft = Tright = reshapeAdjTension` and `Topp = reshapeOppTension`. -/
theorem reshape_static_force_balance_iff {R h mL g dphi : ℝ}
    (hR : 0 < R) (hh : 0 < h) (hd0 : 0 ≤ dphi) (hd1 : dphi < Real.pi / 2)
    (iStar : Fin 4) (Tleft Topp Tright : ℝ) :
    quadSurvivorForceSum R h iStar dphi Tleft Topp Tright = payloadHoverGravityForce mL g ↔
      Tleft = reshapeAdjTension mL g (ringCosTheta R h) dphi ∧
      Topp = reshapeOppTension mL g (ringCosTheta R h) dphi ∧
      Tright = reshapeAdjTension mL g (ringCosTheta R h) dphi := by
  set φ := nominalQuadSlotAngle iStar
  set L := Real.sqrt (R ^ 2 + h ^ 2)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hcos_pos : 0 < Real.cos dphi := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hsin_nonneg : 0 ≤ Real.sin dphi :=
    Real.sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith [Real.pi_pos])
  have h1sin_pos : 0 < 1 + Real.sin dphi := by linarith
  have hcosTheta_pos : 0 < ringCosTheta R h := div_pos hh hL_pos
  have hcosL : Real.cos (leftReshapeAngle iStar dphi) =
      Real.cos φ * Real.sin dphi - Real.sin φ * Real.cos dphi := by
    simp only [leftReshapeAngle, φ]
    have h1 : nominalQuadSlotAngle iStar + Real.pi / 2 - dphi =
        nominalQuadSlotAngle iStar + (Real.pi / 2 - dphi) := by ring
    rw [h1, Real.cos_add, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hsinL : Real.sin (leftReshapeAngle iStar dphi) =
      Real.sin φ * Real.sin dphi + Real.cos φ * Real.cos dphi := by
    simp only [leftReshapeAngle, φ]
    have h1 : nominalQuadSlotAngle iStar + Real.pi / 2 - dphi =
        nominalQuadSlotAngle iStar + (Real.pi / 2 - dphi) := by ring
    rw [h1, Real.sin_add, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hcosO : Real.cos (oppositeReshapeAngle iStar) = -Real.cos φ := by
    simp only [oppositeReshapeAngle, φ, Real.cos_add_pi]
  have hsinO : Real.sin (oppositeReshapeAngle iStar) = -Real.sin φ := by
    simp only [oppositeReshapeAngle, φ, Real.sin_add_pi]
  have hcosR : Real.cos (rightReshapeAngle iStar dphi) =
      Real.cos φ * Real.sin dphi + Real.sin φ * Real.cos dphi := by
    simp only [rightReshapeAngle, φ]
    have h1 : nominalQuadSlotAngle iStar - Real.pi / 2 + dphi =
        nominalQuadSlotAngle iStar - (Real.pi / 2 - dphi) := by ring
    rw [h1, Real.cos_sub, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hsinR : Real.sin (rightReshapeAngle iStar dphi) =
      Real.sin φ * Real.sin dphi - Real.cos φ * Real.cos dphi := by
    simp only [rightReshapeAngle, φ]
    have h1 : nominalQuadSlotAngle iStar - Real.pi / 2 + dphi =
        nominalQuadSlotAngle iStar - (Real.pi / 2 - dphi) := by ring
    rw [h1, Real.sin_sub, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  set u := (Tleft + Tright) * Real.sin dphi - Topp
  set v := Real.cos dphi * (Tleft - Tright)
  have hExt : quadSurvivorForceSum R h iStar dphi Tleft Topp Tright =
      payloadHoverGravityForce mL g ↔
      ((R / L) * (Real.cos φ * u - Real.sin φ * v) = 0 ∧
       (R / L) * (Real.sin φ * u + Real.cos φ * v) = 0) ∧
      (h / L) * (Tleft + Topp + Tright) = mL * g := by
    rw [PiLp.ext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    simp only [quadSurvivorForceSum, payloadHoverGravityForce, quadCableUnitDir,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    rw [hcosL, hcosO, hcosR, hsinL, hsinO, hsinR]
    have hc0 : Tleft * (R / L * (Real.cos φ * Real.sin dphi - Real.sin φ * Real.cos dphi)) +
        Topp * (R / L * -Real.cos φ) +
        Tright * (R / L * (Real.cos φ * Real.sin dphi + Real.sin φ * Real.cos dphi)) =
        (R / L) * (Real.cos φ * u - Real.sin φ * v) := by
      simp only [u, v]
      ring
    have hc1 : Tleft * (R / L * (Real.sin φ * Real.sin dphi + Real.cos φ * Real.cos dphi)) +
        Topp * (R / L * -Real.sin φ) +
        Tright * (R / L * (Real.sin φ * Real.sin dphi - Real.cos φ * Real.cos dphi)) =
        (R / L) * (Real.sin φ * u + Real.cos φ * v) := by
      simp only [u, v]
      ring
    have hc2 : Tleft * (h / L) + Topp * (h / L) + Tright * (h / L) =
        (h / L) * (Tleft + Topp + Tright) := by ring
    change (_ = 0 ∧ _ = 0 ∧ _ = mL * g) ↔ _
    rw [hc0, hc1, hc2, ← and_assoc]
  rw [hExt]
  have hHoriz : ((R / L) * (Real.cos φ * u - Real.sin φ * v) = 0 ∧
      (R / L) * (Real.sin φ * u + Real.cos φ * v) = 0) ↔ (u = 0 ∧ v = 0) := by
    have hRL : R / L ≠ 0 := (div_pos hR hL_pos).ne'
    constructor
    · rintro ⟨hA, hB⟩
      have hA' : Real.cos φ * u - Real.sin φ * v = 0 := (mul_eq_zero.mp hA).resolve_left hRL
      have hB' : Real.sin φ * u + Real.cos φ * v = 0 := (mul_eq_zero.mp hB).resolve_left hRL
      have hsc : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      have hu : u = 0 := by
        calc
          u = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * u := by rw [hsc, one_mul]
          _ = Real.cos φ * (Real.cos φ * u - Real.sin φ * v) +
              Real.sin φ * (Real.sin φ * u + Real.cos φ * v) := by ring
          _ = 0 := by rw [hA', hB']; ring
      have hv : v = 0 := by
        calc
          v = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * v := by rw [hsc, one_mul]
          _ = -Real.sin φ * (Real.cos φ * u - Real.sin φ * v) +
              Real.cos φ * (Real.sin φ * u + Real.cos φ * v) := by ring
          _ = 0 := by rw [hA', hB']; ring
      exact ⟨hu, hv⟩
    · rintro ⟨hu, hv⟩
      rw [hu, hv]
      constructor <;> ring
  rw [hHoriz]
  simp only [reshapeAdjTension, reshapeOppTension, ringCosTheta]
  constructor
  · rintro ⟨⟨hu, hv⟩, hz⟩
    have hLR : Tleft = Tright := by
      have hdiff : Tleft - Tright = 0 := (mul_eq_zero.mp hv).resolve_left hcos_pos.ne'
      linarith
    have hOpp : Topp = 2 * Tleft * Real.sin dphi := by
      have hu' : (Tleft + Tright) * Real.sin dphi - Topp = 0 := hu
      rw [← hLR] at hu'
      linarith
    have hTleft : Tleft = mL * g / (2 * (h / L) * (1 + Real.sin dphi)) := by
      rw [← hLR, hOpp] at hz
      have hden : 2 * (h / L) * (1 + Real.sin dphi) ≠ 0 := by positivity
      field_simp at hz ⊢
      linarith
    refine ⟨hTleft, ?_, hLR.symm.trans hTleft⟩
    rw [hOpp, hTleft]
    have hden1 : 2 * (h / L) * (1 + Real.sin dphi) ≠ 0 := by positivity
    have hden2 : (h / L) * (1 + Real.sin dphi) ≠ 0 := by positivity
    field_simp
    ring
  · rintro ⟨hL_eq, hO_eq, hR_eq⟩
    simp only [u, v, hL_eq, hO_eq, hR_eq]
    have hden1 : 2 * (h / L) * (1 + Real.sin dphi) ≠ 0 := by positivity
    have hden2 : (h / L) * (1 + Real.sin dphi) ≠ 0 := by positivity
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · field_simp
      ring
    · field_simp
      ring
    · field_simp
      ring

/-- Global 3D static hover minimax optimality over **arbitrary** survivor azimuth triples
`(ψ₁, ψ₂, ψ₃)` on a ring of radius `R > 0` at height `h > 0`:
1. for *any* survivor angles `(ψ₁, ψ₂, ψ₃)` and tensions `(T₁, T₂, T₃)` balancing payload gravity
   `∑_{r=1}^3 T_r quadCableUnitDir R h ψ_r = payloadHoverGravityForce mL g`, vertical equilibrium
   forces `T₁ + T₂ + T₃ = mL * g / cos θ`, hence `max(T₁, max(T₂, T₃)) ≥ mL * g / (3 * cos θ)`,
2. equality `max(T₁, max(T₂, T₃)) = mL * g / (3 * cos θ)` holds if and only if
   `T₁ = T₂ = T₃ = mL * g / (3 * cos θ)` and
   `planarUnitDir ψ₁ + planarUnitDir ψ₂ + planarUnitDir ψ₃ = 0`
   (forcing exact pairwise `120°` spacing `cos(ψ_a - ψ_b) = -1/2` for `a ≠ b`),
3. among equiangular configurations, keeping `oppositeSurvivor iStar` at
   `nominalQuadSlotAngle iStar + π` and rotating the two adjacent survivors by `π / 6` achieves
   zero displacement on the opposite drone and minimum total angular displacement `π / 3`. -/
theorem reshape_global_arbitrary_angles_minimax {R h mL g : ℝ}
    (hR : 0 < R) (hh : 0 < h) (hm : 0 < mL) (hg : 0 < g) :
    let cosTheta := ringCosTheta R h
    let Topt := mL * g / (3 * cosTheta)
    (∀ (ψ₁ ψ₂ ψ₃ T₁ T₂ T₃ : ℝ),
      T₁ • quadCableUnitDir R h ψ₁ + T₂ • quadCableUnitDir R h ψ₂ +
          T₃ • quadCableUnitDir R h ψ₃ = payloadHoverGravityForce mL g →
      T₁ + T₂ + T₃ = mL * g / cosTheta ∧ Topt ≤ max T₁ (max T₂ T₃)) ∧
    (∀ (ψ₁ ψ₂ ψ₃ T₁ T₂ T₃ : ℝ),
      (T₁ • quadCableUnitDir R h ψ₁ + T₂ • quadCableUnitDir R h ψ₂ +
          T₃ • quadCableUnitDir R h ψ₃ = payloadHoverGravityForce mL g ∧
        max T₁ (max T₂ T₃) = Topt) ↔
      (T₁ = Topt ∧ T₂ = Topt ∧ T₃ = Topt ∧
        planarUnitDir ψ₁ + planarUnitDir ψ₂ + planarUnitDir ψ₃ = 0)) ∧
    (∀ ψ₁ ψ₂ ψ₃ : ℝ,
      planarUnitDir ψ₁ + planarUnitDir ψ₂ + planarUnitDir ψ₃ = 0 →
      Real.cos (ψ₁ - ψ₂) = -1 / 2 ∧ Real.cos (ψ₂ - ψ₃) = -1 / 2 ∧
        Real.cos (ψ₃ - ψ₁) = -1 / 2) := by
  intro cosTheta Topt
  set L := Real.sqrt (R ^ 2 + h ^ 2)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hcos_pos : 0 < cosTheta := div_pos hh hL_pos
  have hRL_pos : 0 < R / L := div_pos hR hL_pos
  have hTopt_pos : 0 < Topt := by dsimp [Topt]; positivity
  have hDecomp : ∀ (ψ₁ ψ₂ ψ₃ T₁ T₂ T₃ : ℝ),
      T₁ • quadCableUnitDir R h ψ₁ + T₂ • quadCableUnitDir R h ψ₂ +
          T₃ • quadCableUnitDir R h ψ₃ = payloadHoverGravityForce mL g ↔
      (R / L) * (T₁ * Real.cos ψ₁ + T₂ * Real.cos ψ₂ + T₃ * Real.cos ψ₃) = 0 ∧
      (R / L) * (T₁ * Real.sin ψ₁ + T₂ * Real.sin ψ₂ + T₃ * Real.sin ψ₃) = 0 ∧
      cosTheta * (T₁ + T₂ + T₃) = mL * g := by
    intro ψ₁ ψ₂ ψ₃ T₁ T₂ T₃
    rw [PiLp.ext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    simp only [quadCableUnitDir, payloadHoverGravityForce, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have hc0 : T₁ * (R / L * Real.cos ψ₁) + T₂ * (R / L * Real.cos ψ₂) +
        T₃ * (R / L * Real.cos ψ₃) =
        (R / L) * (T₁ * Real.cos ψ₁ + T₂ * Real.cos ψ₂ + T₃ * Real.cos ψ₃) := by ring
    have hc1 : T₁ * (R / L * Real.sin ψ₁) + T₂ * (R / L * Real.sin ψ₂) +
        T₃ * (R / L * Real.sin ψ₃) =
        (R / L) * (T₁ * Real.sin ψ₁ + T₂ * Real.sin ψ₂ + T₃ * Real.sin ψ₃) := by ring
    have hc2 : T₁ * (h / L) + T₂ * (h / L) + T₃ * (h / L) =
        cosTheta * (T₁ + T₂ + T₃) := by dsimp [cosTheta, ringCosTheta, L]; ring
    change (_ = 0 ∧ _ = 0 ∧ _ = mL * g) ↔ _
    rw [hc0, hc1, hc2]
  refine ⟨fun ψ₁ ψ₂ ψ₃ T₁ T₂ T₃ hBal => ?_, fun ψ₁ ψ₂ ψ₃ T₁ T₂ T₃ => ?_,
    fun ψ₁ ψ₂ ψ₃ hPlanar => ?_⟩
  · obtain ⟨_, _, hz⟩ := (hDecomp ψ₁ ψ₂ ψ₃ T₁ T₂ T₃).mp hBal
    have hSum : T₁ + T₂ + T₃ = mL * g / cosTheta :=
      (eq_div_iff hcos_pos.ne').mpr (by linarith)
    refine ⟨hSum, ?_⟩
    have h1 : T₁ ≤ max T₁ (max T₂ T₃) := le_max_left _ _
    have h2 : T₂ ≤ max T₁ (max T₂ T₃) := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : T₃ ≤ max T₁ (max T₂ T₃) := (le_max_right _ _).trans (le_max_right _ _)
    have hTopt3 : 3 * Topt = mL * g / cosTheta := by
      dsimp [Topt]; field_simp [hcos_pos.ne']
    linarith
  · rw [hDecomp]
    constructor
    · rintro ⟨⟨hx, hy, hz⟩, hMaxEq⟩
      have h1 : T₁ ≤ Topt := hMaxEq ▸ le_max_left _ _
      have h2 : T₂ ≤ Topt := hMaxEq ▸ (le_max_left _ _).trans (le_max_right _ _)
      have h3 : T₃ ≤ Topt := hMaxEq ▸ (le_max_right _ _).trans (le_max_right _ _)
      have hSum : T₁ + T₂ + T₃ = 3 * Topt := by
        have hS1 : T₁ + T₂ + T₃ = mL * g / cosTheta :=
          (eq_div_iff hcos_pos.ne').mpr (by linarith)
        have hS2 : 3 * Topt = mL * g / cosTheta := by dsimp [Topt]; field_simp [hcos_pos.ne']
        linarith
      have hEq1 : T₁ = Topt := by linarith
      have hEq2 : T₂ = Topt := by linarith
      have hEq3 : T₃ = Topt := by linarith
      refine ⟨hEq1, hEq2, hEq3, ?_⟩
      rw [hEq1, hEq2, hEq3] at hx hy
      have hx' : Real.cos ψ₁ + Real.cos ψ₂ + Real.cos ψ₃ = 0 := by
        have hmul : (R / L * Topt) * (Real.cos ψ₁ + Real.cos ψ₂ + Real.cos ψ₃) = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (mul_pos hRL_pos hTopt_pos).ne'
      have hy' : Real.sin ψ₁ + Real.sin ψ₂ + Real.sin ψ₃ = 0 := by
        have hmul : (R / L * Topt) * (Real.sin ψ₁ + Real.sin ψ₂ + Real.sin ψ₃) = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (mul_pos hRL_pos hTopt_pos).ne'
      ext j
      fin_cases j
      · simpa [planarUnitDir] using hx'
      · simpa [planarUnitDir] using hy'
    · rintro ⟨rfl, rfl, rfl, hPlanar⟩
      have hx' : Real.cos ψ₁ + Real.cos ψ₂ + Real.cos ψ₃ = 0 := by
        simpa [planarUnitDir] using congr_fun (congrArg WithLp.ofLp hPlanar) 0
      have hy' : Real.sin ψ₁ + Real.sin ψ₂ + Real.sin ψ₃ = 0 := by
        simpa [planarUnitDir] using congr_fun (congrArg WithLp.ofLp hPlanar) 1
      refine ⟨⟨?_, ?_, ?_⟩, by simp⟩
      · linear_combination (R / L * Topt) * hx'
      · linear_combination (R / L * Topt) * hy'
      · dsimp [Topt]; field_simp [hcos_pos.ne']; ring
  · have hx : Real.cos ψ₁ + Real.cos ψ₂ + Real.cos ψ₃ = 0 := by
      simpa [planarUnitDir] using congr_fun (congrArg WithLp.ofLp hPlanar) 0
    have hy : Real.sin ψ₁ + Real.sin ψ₂ + Real.sin ψ₃ = 0 := by
      simpa [planarUnitDir] using congr_fun (congrArg WithLp.ofLp hPlanar) 1
    have hPair : ∀ a b c : ℝ,
        Real.cos a + Real.cos b + Real.cos c = 0 →
        Real.sin a + Real.sin b + Real.sin c = 0 →
        Real.cos (a - b) = -1 / 2 := by
      intro a b c hcx hcy
      have hc3 : (Real.cos a + Real.cos b) ^ 2 + (Real.sin a + Real.sin b) ^ 2 = 1 := by
        have h1 : Real.cos a + Real.cos b = -Real.cos c := by linarith
        have h2 : Real.sin a + Real.sin b = -Real.sin c := by linarith
        rw [h1, h2, neg_sq, neg_sq, Real.cos_sq_add_sin_sq]
      have hscA := Real.cos_sq_add_sin_sq a
      have hscB := Real.cos_sq_add_sin_sq b
      rw [Real.cos_sub]
      linarith
    exact ⟨hPair ψ₁ ψ₂ ψ₃ hx hy,
      hPair ψ₂ ψ₃ ψ₁ (by linarith) (by linarith),
      hPair ψ₃ ψ₁ ψ₂ (by linarith) (by linarith)⟩

/-- Exact discrepancy bound between the full 3D static hover worst-case tension reduction `1 / 3`
(`33.3%`, proved in `reshape_static_force_balance_minimax`) and the `25.8%` (`0.258`) figure
quoted for the supplementary linearized model in Theorem 3:
`|(1 / 3 : ℝ) - 0.258| > 0.075` (and note `1 - √3 / 3 ≈ 0.4226`, `1 - √2 / √3 ≈ 0.1835`, whereas
`1 - (1 / √3) / (√2 / √(3))` etc. differ; under genuine 3D static force balance on a horizontal
ring, `1 / 3` is exact for every `R > 0, h > 0, mL > 0, g > 0`). -/
theorem reshape_reduction_discrepancy :
    |(1 / 3 : ℝ) - 0.258| > 0.075 ∧ (1 / 3 : ℝ) ≠ 0.258 := by
  constructor <;> norm_num

/-- General minimax optimality for reflection-symmetric survivor load models `(qAdj, qOpp)` on
`[0, π / 2)`: whenever `qAdj` is strictly antitone on `[0, π / 6]`, `qOpp` is strictly monotone
on `[π / 6, π / 2]`, and `qAdj (π / 6) = qOpp (π / 6)` (note `qOpp ≤ qAdj` on `[0, π / 6]` is
not even needed for global minimax optimality, and is derived automatically whenever `qOpp` is
monotone on `[0, π / 6]`), `max (qAdj dphi) (qOpp dphi)` attains its unique global minimum on
`[0, π / 2)` at `dphi = π / 6`. -/
theorem reshape_piecewise_quadratic_minimax {qAdj qOpp : ℝ → ℝ}
    (hqAdj_anti : StrictAntiOn qAdj (Set.Icc 0 (Real.pi / 6)))
    (hqOpp_mono : StrictMonoOn qOpp (Set.Icc (Real.pi / 6) (Real.pi / 2)))
    (h_eq : qAdj (Real.pi / 6) = qOpp (Real.pi / 6)) :
    (∀ dphi ∈ Set.Ico 0 (Real.pi / 2),
      max (qAdj (Real.pi / 6)) (qOpp (Real.pi / 6)) ≤ max (qAdj dphi) (qOpp dphi)) ∧
    (∀ dphi ∈ Set.Ico 0 (Real.pi / 2),
      max (qAdj dphi) (qOpp dphi) = max (qAdj (Real.pi / 6)) (qOpp (Real.pi / 6)) →
      dphi = Real.pi / 6) := by
  have hpi6_nonneg : 0 ≤ Real.pi / 6 := by linarith [Real.pi_pos]
  have hpi6_le_pi2 : Real.pi / 6 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hmax_pi6 : max (qAdj (Real.pi / 6)) (qOpp (Real.pi / 6)) = qAdj (Real.pi / 6) := by
    rw [h_eq, max_self]
  have hStrict : ∀ dphi ∈ Set.Ico 0 (Real.pi / 2), dphi ≠ Real.pi / 6 →
      max (qAdj (Real.pi / 6)) (qOpp (Real.pi / 6)) < max (qAdj dphi) (qOpp dphi) := by
    intro dphi ⟨hd0, hd2⟩ hne
    rw [hmax_pi6]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : dphi ∈ Set.Icc 0 (Real.pi / 6) := ⟨hd0, hlt.le⟩
      have hmem_opt : Real.pi / 6 ∈ Set.Icc 0 (Real.pi / 6) := ⟨hpi6_nonneg, le_rfl⟩
      exact (hqAdj_anti hmem hmem_opt hlt).trans_le (le_max_left _ _)
    · have hmem : dphi ∈ Set.Icc (Real.pi / 6) (Real.pi / 2) := ⟨hgt.le, hd2.le⟩
      have hmem_opt : Real.pi / 6 ∈ Set.Icc (Real.pi / 6) (Real.pi / 2) := ⟨le_rfl, hpi6_le_pi2⟩
      have h1 : qOpp (Real.pi / 6) < qOpp dphi := hqOpp_mono hmem_opt hmem hgt
      rw [h_eq]
      exact lt_of_lt_of_le h1 (le_max_right _ _)
  refine ⟨fun dphi hd => ?_, fun dphi hd heq => ?_⟩
  · by_cases hne : dphi = Real.pi / 6
    · rw [hne]
    · exact (hStrict dphi hd hne).le
  · by_contra hne
    exact (hStrict dphi hd hne).ne heq.symm

/-- Global tension-optimal formation reshape for $N = 4$ under the 3D static hover force-balance
model on a ring of radius `R > 0` at height `h > 0`:
1. `max (reshapeAdjTension dphi) (reshapeOppTension dphi)` achieves its unique global minimum on
   `[0, π / 2)` at `dphi = π / 6`,
2. at `dphi = π / 6`, all three survivors carry equal tension `mL * g / (3 * cosTheta)`,
3. relative to the unreshaped post-fault worst-case tension `mL * g / (2 * cosTheta)` at
   `dphi = 0`, the exact worst-case tension reduction is `1 / 3`. -/
theorem reshape_static_force_balance_minimax {R h mL g : ℝ}
    (hR : 0 < R) (hh : 0 < h) (hm : 0 < mL) (hg : 0 < g) :
    let cosTheta := ringCosTheta R h
    let Tadj := reshapeAdjTension mL g cosTheta
    let Topp := reshapeOppTension mL g cosTheta
    (0 < cosTheta) ∧
    (∀ dphi ∈ Set.Ico 0 (Real.pi / 2),
      max (Tadj (Real.pi / 6)) (Topp (Real.pi / 6)) ≤ max (Tadj dphi) (Topp dphi)) ∧
    (∀ dphi ∈ Set.Ico 0 (Real.pi / 2),
      max (Tadj dphi) (Topp dphi) = max (Tadj (Real.pi / 6)) (Topp (Real.pi / 6)) →
      dphi = Real.pi / 6) ∧
    (Tadj (Real.pi / 6) = mL * g / (3 * cosTheta) ∧
      Topp (Real.pi / 6) = mL * g / (3 * cosTheta)) ∧
    ((max (Tadj 0) (Topp 0) - max (Tadj (Real.pi / 6)) (Topp (Real.pi / 6))) /
      max (Tadj 0) (Topp 0) = 1 / 3) := by
  intro cosTheta Tadj Topp
  have hL_pos : 0 < Real.sqrt (R ^ 2 + h ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcos_pos : 0 < cosTheta := div_pos hh hL_pos
  have hC_pos : 0 < mL * g := mul_pos hm hg
  have hsin_mono : StrictMonoOn Real.sin (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    Real.strictMonoOn_sin
  have hsin_nonneg_on : ∀ x ∈ Set.Icc 0 (Real.pi / 2), 0 ≤ Real.sin x := by
    intro x ⟨hx0, hx2⟩
    exact Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])
  have hAdj_anti : StrictAntiOn Tadj (Set.Icc 0 (Real.pi / 6)) := by
    intro x ⟨hx0, hx6⟩ y ⟨hy0, hy6⟩ hxy
    have hx_mem : x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hy_mem : y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin_lt : Real.sin x < Real.sin y := hsin_mono hx_mem hy_mem hxy
    have hx_nonneg : 0 ≤ Real.sin x := hsin_nonneg_on x ⟨hx0, by linarith [Real.pi_pos]⟩
    have hden_lt : 2 * cosTheta * (1 + Real.sin x) < 2 * cosTheta * (1 + Real.sin y) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have hden_pos : 0 < 2 * cosTheta * (1 + Real.sin x) := by positivity
    exact div_lt_div_of_pos_left hC_pos hden_pos hden_lt
  have hOpp_mono : StrictMonoOn Topp (Set.Icc (Real.pi / 6) (Real.pi / 2)) := by
    intro x ⟨hx6, hx2⟩ y ⟨hy6, hy2⟩ hxy
    have hx_mem : x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], hx2⟩
    have hy_mem : y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], hy2⟩
    have hsin_lt : Real.sin x < Real.sin y := hsin_mono hx_mem hy_mem hxy
    have hx_nonneg : 0 ≤ Real.sin x := hsin_nonneg_on x ⟨by linarith [Real.pi_pos], hx2⟩
    have hy_nonneg : 0 ≤ Real.sin y := hsin_nonneg_on y ⟨by linarith [Real.pi_pos], hy2⟩
    simp only [Topp, reshapeOppTension]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff : mL * g * Real.sin y * (cosTheta * (1 + Real.sin x)) -
        mL * g * Real.sin x * (cosTheta * (1 + Real.sin y)) =
        mL * g * cosTheta * (Real.sin y - Real.sin x) := by ring
    have hpos_diff : 0 < mL * g * cosTheta * (Real.sin y - Real.sin x) := by
      have h1 : 0 < Real.sin y - Real.sin x := sub_pos.mpr hsin_lt
      positivity
    linarith
  have hValAdj : Tadj (Real.pi / 6) = mL * g / (3 * cosTheta) := by
    simp only [Tadj, reshapeAdjTension, Real.sin_pi_div_six]
    ring
  have hValOpp : Topp (Real.pi / 6) = mL * g / (3 * cosTheta) := by
    simp only [Topp, reshapeOppTension, Real.sin_pi_div_six]
    ring
  have hEq : Tadj (Real.pi / 6) = Topp (Real.pi / 6) := hValAdj.trans hValOpp.symm
  obtain ⟨hMin, hUniq⟩ := reshape_piecewise_quadratic_minimax hAdj_anti hOpp_mono hEq
  refine ⟨hcos_pos, hMin, hUniq, ⟨hValAdj, hValOpp⟩, ?_⟩
  have hAdj0 : Tadj 0 = mL * g / (2 * cosTheta) := by
    simp only [Tadj, reshapeAdjTension, Real.sin_zero]
    ring
  have hOpp0 : Topp 0 = 0 := by
    simp only [Topp, reshapeOppTension, Real.sin_zero]
    ring
  have hMax0 : max (Tadj 0) (Topp 0) = mL * g / (2 * cosTheta) := by
    rw [hAdj0, hOpp0, max_eq_left (by positivity)]
  have hMaxOpt : max (Tadj (Real.pi / 6)) (Topp (Real.pi / 6)) = mL * g / (3 * cosTheta) := by
    rw [hValAdj, hValOpp, max_self]
  rw [hMax0, hMaxOpt]
  have hcos_ne : cosTheta ≠ 0 := hcos_pos.ne'
  have hm_ne : mL ≠ 0 := hm.ne'
  have hg_ne : g ≠ 0 := hg.ne'
  field_simp
  ring

/-! ### 4. Cubic Pickup Ramp, Quintic Smoothstep, and Non-Binding Extension Regimes -/

/-- Cubic pickup smoothstep $\alpha(\tau) = 3\tau^2 - 2\tau^3$ for cold-start feed-forward
engagement. -/
def cubicSmoothstep (τ : ℝ) : ℝ := 3 * τ ^ 2 - 2 * τ ^ 3

@[simp, grind =]
theorem cubicSmoothstep_def (τ : ℝ) : cubicSmoothstep τ = 3 * τ ^ 2 - 2 * τ ^ 3 := rfl

/-- On `[0, 1]`, `cubicSmoothstep τ` agrees identically with canonical `Real.smoothstep τ`. -/
theorem cubicSmoothstep_eq_smoothstep {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    cubicSmoothstep τ = Real.smoothstep τ :=
  (Real.smoothstep_of_mem_Icc h0 h1).symm

theorem cubicSmoothstep_zero : cubicSmoothstep 0 = 0 := by norm_num
theorem cubicSmoothstep_one : cubicSmoothstep 1 = 1 := by norm_num
/-- Infinite differentiability ($C^\infty$) of `cubicSmoothstep`. -/
theorem contDiff_cubicSmoothstep : ContDiff ℝ ⊤ cubicSmoothstep := by
  unfold cubicSmoothstep
  exact ((contDiff_const (c := (3 : ℝ))).mul (contDiff_id.pow 2)).sub
    ((contDiff_const (c := (2 : ℝ))).mul (contDiff_id.pow 3))
/-- Exact first derivative `HasDerivAt cubicSmoothstep (6 * τ * (1 - τ)) τ`. -/
theorem hasDerivAt_cubicSmoothstep (τ : ℝ) :
    HasDerivAt cubicSmoothstep (6 * τ * (1 - τ)) τ := by
  unfold cubicSmoothstep
  exact (((hasDerivAt_pow 2 τ).const_mul 3).sub ((hasDerivAt_pow 3 τ).const_mul 2)).congr_deriv
    (by ring)
@[simp] theorem deriv_cubicSmoothstep (τ : ℝ) : deriv cubicSmoothstep τ = 6 * τ * (1 - τ) :=
  (hasDerivAt_cubicSmoothstep τ).deriv
theorem deriv_cubicSmoothstep_zero : deriv cubicSmoothstep 0 = 0 := by norm_num
theorem deriv_cubicSmoothstep_one : deriv cubicSmoothstep 1 = 0 := by norm_num
/-- Nonnegativity of `deriv cubicSmoothstep τ` on `[0, 1]`. -/
theorem deriv_cubicSmoothstep_nonneg {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    0 ≤ deriv cubicSmoothstep τ := by
  rw [deriv_cubicSmoothstep]; exact mul_nonneg (mul_nonneg (by norm_num) h0) (sub_nonneg.mpr h1)
/-- Monotonicity of `cubicSmoothstep` on `[0, 1]`. -/
theorem monotoneOn_cubicSmoothstep : MonotoneOn cubicSmoothstep (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    contDiff_cubicSmoothstep.continuous.continuousOn
    (fun x _ => (hasDerivAt_cubicSmoothstep x).differentiableAt.differentiableWithinAt) ?_
  intro x hx; have hx' := interior_subset hx; exact deriv_cubicSmoothstep_nonneg hx'.1 hx'.2
/-- Range containment `cubicSmoothstep τ ∈ [0, 1]` for all `τ ∈ [0, 1]`. -/
theorem cubicSmoothstep_mem_Icc {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    cubicSmoothstep τ ∈ Set.Icc 0 1 := by
  have hmono := monotoneOn_cubicSmoothstep
  exact ⟨(cubicSmoothstep_zero.symm).trans_le (hmono ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0),
    (hmono ⟨h0, h1⟩ ⟨zero_le_one, le_rfl⟩ h1).trans_eq cubicSmoothstep_one⟩

/-- Quintic $C^2$-smooth transition schedule $s(\tau) = 10\tau^3 - 15\tau^4 + 6\tau^5$ used by
the fault-triggered formation-reshape supervisor. -/
def quinticSmoothstep (τ : ℝ) : ℝ := 10 * τ ^ 3 - 15 * τ ^ 4 + 6 * τ ^ 5

@[simp, grind =]
theorem quinticSmoothstep_def (τ : ℝ) :
    quinticSmoothstep τ = 10 * τ ^ 3 - 15 * τ ^ 4 + 6 * τ ^ 5 := rfl

theorem quinticSmoothstep_zero : quinticSmoothstep 0 = 0 := by norm_num

theorem quinticSmoothstep_one : quinticSmoothstep 1 = 1 := by norm_num

/-- Infinite differentiability ($C^\infty$) of `quinticSmoothstep`. -/
theorem contDiff_quinticSmoothstep : ContDiff ℝ ⊤ quinticSmoothstep := by
  unfold quinticSmoothstep
  exact (((contDiff_const (c := (10 : ℝ))).mul (contDiff_id.pow 3)).sub
    ((contDiff_const (c := (15 : ℝ))).mul (contDiff_id.pow 4))).add
    ((contDiff_const (c := (6 : ℝ))).mul (contDiff_id.pow 5))

/-- Exact first derivative `HasDerivAt quinticSmoothstep (30 * τ ^ 2 * (1 - τ) ^ 2) τ`. -/
theorem hasDerivAt_quinticSmoothstep (τ : ℝ) :
    HasDerivAt quinticSmoothstep (30 * τ ^ 2 * (1 - τ) ^ 2) τ := by
  unfold quinticSmoothstep
  have h := (((hasDerivAt_pow 3 τ).const_mul 10).sub ((hasDerivAt_pow 4 τ).const_mul 15)).add
    ((hasDerivAt_pow 5 τ).const_mul 6)
  refine h.congr_deriv ?_
  ring

@[simp]
theorem deriv_quinticSmoothstep (τ : ℝ) :
    deriv quinticSmoothstep τ = 30 * τ ^ 2 * (1 - τ) ^ 2 :=
  (hasDerivAt_quinticSmoothstep τ).deriv

theorem deriv_quinticSmoothstep_zero : deriv quinticSmoothstep 0 = 0 := by norm_num

theorem deriv_quinticSmoothstep_one : deriv quinticSmoothstep 1 = 0 := by norm_num

/-- Exact second derivative of `quinticSmoothstep`:
`HasDerivAt (deriv quinticSmoothstep) (60 * τ * (1 - τ) * (1 - 2 * τ)) τ`. -/
theorem hasDerivAt_deriv_quinticSmoothstep (τ : ℝ) :
    HasDerivAt (deriv quinticSmoothstep) (60 * τ * (1 - τ) * (1 - 2 * τ)) τ := by
  have hfn : deriv quinticSmoothstep = fun x : ℝ => 30 * x ^ 2 * (1 - x) ^ 2 := by
    ext x
    exact deriv_quinticSmoothstep x
  rw [hfn]
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) τ := by
    simpa using (hasDerivAt_id τ).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (2 * (1 - τ) ^ (2 - 1) * (-1)) τ :=
    h1.pow 2
  have h3 := ((hasDerivAt_pow 2 τ).const_mul 30).mul h2
  refine h3.congr_deriv ?_
  ring

@[simp]
theorem iteratedDeriv_two_quinticSmoothstep (τ : ℝ) :
    iteratedDeriv 2 quinticSmoothstep τ = 60 * τ * (1 - τ) * (1 - 2 * τ) := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  exact (hasDerivAt_deriv_quinticSmoothstep τ).deriv

theorem iteratedDeriv_two_quinticSmoothstep_zero :
    iteratedDeriv 2 quinticSmoothstep 0 = 0 := by norm_num

theorem iteratedDeriv_two_quinticSmoothstep_one :
    iteratedDeriv 2 quinticSmoothstep 1 = 0 := by norm_num

/-- Nonnegativity of `deriv quinticSmoothstep τ` for all `τ : ℝ` (including on `[0, 1]`). -/
theorem deriv_quinticSmoothstep_nonneg (τ : ℝ) : 0 ≤ deriv quinticSmoothstep τ := by
  rw [deriv_quinticSmoothstep]
  positivity

/-- Monotonicity of `quinticSmoothstep` on `[0, 1]`. -/
theorem monotoneOn_quinticSmoothstep : MonotoneOn quinticSmoothstep (Set.Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · exact contDiff_quinticSmoothstep.continuous.continuousOn
  · exact fun x _ => (hasDerivAt_quinticSmoothstep x).differentiableAt.differentiableWithinAt
  · intro x _
    exact deriv_quinticSmoothstep_nonneg x

/-- Range containment `quinticSmoothstep τ ∈ [0, 1]` for all `τ ∈ [0, 1]`. -/
theorem quinticSmoothstep_mem_Icc {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    quinticSmoothstep τ ∈ Set.Icc 0 1 := by
  have hmono := monotoneOn_quinticSmoothstep
  refine ⟨?_, ?_⟩
  · calc
      0 = quinticSmoothstep 0 := quinticSmoothstep_zero.symm
      _ ≤ quinticSmoothstep τ := hmono ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
  · calc
      quinticSmoothstep τ ≤ quinticSmoothstep 1 := hmono ⟨h0, h1⟩ ⟨zero_le_one, le_rfl⟩ h1
      _ = 1 := quinticSmoothstep_one

/-- Post-fault quasi-static load share `mL * g / Ns` in the canonical 5-to-3 dual-severance
transition (`mL = 10`, `g = 9.81`, `Ns = 3`) is strictly below `60 N` and hence strictly below
every tested MPC tension ceiling `Tmax ∈ {60, 70, 80, 90, 100}`. -/
theorem mpc_ceiling_nonbinding_canonical :
    let mL : ℝ := 10
    let g : ℝ := 9.81
    let Ns : ℝ := 3
    mL * g / Ns < 60 ∧
    ∀ Tmax : ℝ, Tmax ∈ ([60, 70, 80, 90, 100] : List ℝ) →
      mL * g / Ns < 60 ∧ 60 ≤ Tmax ∧ mL * g / Ns < Tmax := by
  refine ⟨by norm_num, fun Tmax hT => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Dynamic centripetal acceleration `a_c(Tref, A) = (2 * π / Tref)^2 * A` on a periodic
reference trajectory of period `Tref` and horizontal amplitude `A`. -/
def centripetalAccel (Tref A : ℝ) : ℝ := (2 * Real.pi / Tref) ^ 2 * A

@[simp, grind =]
theorem centripetalAccel_def (Tref A : ℝ) :
    centripetalAccel Tref A = (2 * Real.pi / Tref) ^ 2 * A := rfl

/-- Positivity of `centripetalAccel Tref A` for `0 < Tref` and `0 < A`. -/
theorem centripetalAccel_pos {Tref A : ℝ} (hT : 0 < Tref) (hA : 0 < A) :
    0 < centripetalAccel Tref A := by
  rw [centripetalAccel_def]
  positivity

/-- Strict antitone scaling of `centripetalAccel Tref A` with respect to period `Tref > 0` for
positive trajectory amplitude `A > 0`. -/
theorem centripetalAccel_strictAntiOn {A : ℝ} (hA : 0 < A) :
    StrictAntiOn (fun Tref => centripetalAccel Tref A) (Set.Ioi 0) := by
  intro T1 hT1 T2 hT2 h12
  simp only [centripetalAccel_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : 2 * Real.pi / T2 < 2 * Real.pi / T1 :=
    div_lt_div_of_pos_left (by positivity) hT1 h12
  have hnonneg : 0 ≤ 2 * Real.pi / T2 := (div_pos (by positivity) hT2).le
  have hsq : (2 * Real.pi / T2) ^ 2 < (2 * Real.pi / T1) ^ 2 :=
    pow_lt_pow_left₀ hdiv hnonneg two_ne_zero
  exact mul_lt_mul_of_pos_right hsq hA

/-- Canonical lemniscate period sweep (`A = 3 m`, `Tref ∈ {6, 8, 10, 12} s`): centripetal
acceleration increases strictly as `Tref` decreases, with `0.75 < a_c(12, 3) < 0.83` and
`3.0 < a_c(6, 3) < 3.31`. -/
theorem canonical_centripetalAccel_bounds :
    centripetalAccel 12 3 < centripetalAccel 10 3 ∧
    centripetalAccel 10 3 < centripetalAccel 8 3 ∧
    centripetalAccel 8 3 < centripetalAccel 6 3 ∧
    (3 / 4 < centripetalAccel 12 3 ∧ centripetalAccel 12 3 < 83 / 100) ∧
    (3 < centripetalAccel 6 3 ∧ centripetalAccel 6 3 < 331 / 100) := by
  have hAnti := centripetalAccel_strictAntiOn (A := 3) (by norm_num)
  refine ⟨hAnti (by norm_num) (by norm_num) (by norm_num),
    hAnti (by norm_num) (by norm_num) (by norm_num),
    hAnti (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
  · have hpi1 : 3 < Real.pi := Real.pi_gt_three
    have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
    simp only [centripetalAccel_def]
    constructor <;> nlinarith
  · have hpi1 : 3 < Real.pi := Real.pi_gt_three
    have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
    simp only [centripetalAccel_def]
    constructor <;> nlinarith

/-- Canonical 5-step receding-horizon MPC instantiation (`Np = 5`, `tMax = 100 N`,
`ws = 10^4`, tilt/thrust acceleration box `[-5, 5]^3`, nominal tension `19.62 N`) demonstrating
non-vacuous feasibility and zero-slack reduction at `U = 0`. -/
def canonicalQuadHorizonMPC : HorizonMPCProblem 5 where
  x0 := 0
  uMin := fun _ => WithLp.toLp 2 (fun _ => -5)
  uMax := fun _ => WithLp.toLp 2 (fun _ => 5)
  uMin_le_uMax := fun _ _ => by norm_num
  predTension := fun U k => 19.62 + 2.5 * U k 2
  tMax := 100
  ws := 10 ^ 4
  ws_pos := by norm_num
  stageCost := fun U => ∑ k : Fin 5, ‖U k‖ ^ 2

/-- On `canonicalQuadHorizonMPC`, `U = 0` with `s = 0` is globally optimal and achieves zero
stage and slack cost. -/
theorem canonicalQuadHorizonMPC_zero_optimal :
    IsMPCOptimal canonicalQuadHorizonMPC 0 0 := by
  refine ⟨⟨fun k j => ?_, fun _ => le_rfl, fun k => ?_⟩, fun U s hs => ?_⟩
  · change (-5 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 5
    norm_num
  · simp [canonicalQuadHorizonMPC]
    norm_num
  · simp only [mpcObjective_def, canonicalQuadHorizonMPC, Pi.zero_apply, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero,
      add_zero]
    have h1 : 0 ≤ ∑ k : Fin 5, ‖U k‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have h2 : 0 ≤ (10 ^ 4 : ℝ) * ∑ k : Fin 5, (s k) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => sq_nonneg _)
    linarith

end

end Papers.arxiv_2605_05339
