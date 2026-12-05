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

public import Papers.arxiv_2608_30874.Guarantees
public import Papers.arxiv_2608_30874.KinematicBicycle

import Mathlib.Tactic.FinCases

/-!
# Four-Way Nonlinear Kinematic Bicycle Intersection Synthesis and Plug-and-Play Verification

This module connects the closed-loop decentralized contingency model predictive control (MPC)
guarantees to the fourth-order Runge--Kutta (RK4) discretized nonlinear kinematic bicycle vehicle
model and stopping-distance safe-set generator under standard Lean axioms.

We construct a four-vehicle intersection ensemble ($M = 4$, $I = \mathrm{Fin}\,4$) approaching a
$20 \times 20\,\mathrm{m}^2$ four-way intersection from all four cardinal directions with positive
initial longitudinal speed $v_i(0) = 1\,\mathrm{m/s}$ and assigned straight, right-turn, and
left-turn target exit equilibria, proving joint all-time recursive feasibility, finite-range sensing
completeness ($R_{\mathrm{sense}} = 2 R_{\max} = 6.5\,\mathrm{m}$), agreement of `activeSafeSet`
and `literalActiveSafeSet`, physical disc collision avoidance with strict center-to-center
clearance above $0.8\,\mathrm{m}$, and asymptotic Lyapunov state/input offset convergence. We also
construct a five-vehicle dynamic plug-and-play intersection scenario ($\mathrm{Fin}\,5$) across a
simultaneous vehicle departure and moving-vehicle arrival event at $t = 1$ under active finite-range
sensing.

## Main declarations

- **Four-way nonlinear kinematic bicycle intersection (`Fin 4`)**:
  - `Papers.arxiv_2608_30874.fourWayRefState`,
    `Papers.arxiv_2608_30874.fourWayIntersectionEnsemble`.
  - `Papers.arxiv_2608_30874.hasAdmissibleRef_fourWay`,
    `Papers.arxiv_2608_30874.hasPositionInvariance_fourWay`,
    `Papers.arxiv_2608_30874.hasRadiusBound_fourWay`,
    `Papers.arxiv_2608_30874.hasZeroOriginStageCost_fourWay`,
    `Papers.arxiv_2608_30874.hasNonnegContingencyCosts_fourWay`.
  - `Papers.arxiv_2608_30874.fourWayInitState`,
    `Papers.arxiv_2608_30874.fourWayInitPlan`,
    `Papers.arxiv_2608_30874.fourWayInitSafeSet`,
    `Papers.arxiv_2608_30874.fourWayInitLyapBound`.
  - `Papers.arxiv_2608_30874.fourWayInitGen_disjoint`,
    `Papers.arxiv_2608_30874.hasInitialFeasibilityAndSeparation_fourWay`,
    `Papers.arxiv_2608_30874.fourWayIntersection_closedLoop_guarantees`.
- **Five-vehicle dynamic plug-and-play intersection scenario (`Fin 5`)**:
  - `Papers.arxiv_2608_30874.pnpRefState`,
    `Papers.arxiv_2608_30874.pnpIntersectionEnsemble`,
    `Papers.arxiv_2608_30874.pnpIntersectionActive`,
    `Papers.arxiv_2608_30874.pnpRangeSensingGraph`,
    `Papers.arxiv_2608_30874.hasActiveSensingCompleteness_pnpRangeSensingGraph`.
  - `Papers.arxiv_2608_30874.pnpEntryState`,
    `Papers.arxiv_2608_30874.pnpEntryPlan`,
    `Papers.arxiv_2608_30874.pnpTrajectoryState`,
    `Papers.arxiv_2608_30874.pnpTrajectoryInput`,
    `Papers.arxiv_2608_30874.pnpTrajectoryLyapBound`,
    `Papers.arxiv_2608_30874.pnpInitSafeSet`,
    `Papers.arxiv_2608_30874.pnpJoinSafeSet`,
    `Papers.arxiv_2608_30874.pnpIntersection_closedLoop_guarantees`.

## Source correspondence

In `root.tex`:
- Section V (`\label{sec:closed_loop_guarantees}`, Theorems 1--2, Corollary 1, Section V.C) and
  Section VI (`\label{sec:simulation}`, lines 1031--1158): four-way nonlinear kinematic bicycle
  intersection synthesis with straight, right-turn, and left-turn exit lanes, finite sensing range
  $R_{\mathrm{sense}} = 6.5\,\mathrm{m}$, collision threshold $d_{\mathrm{col}} = 0.8\,\mathrm{m}$,
  Lyapunov offset convergence, and plug-and-play vehicle join/leave operation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_30874

/-! ### Four-Way Nonlinear Kinematic Bicycle Intersection Ensemble -/

/-- Stationary target reference equilibria for four vehicles traversing a four-way
`20 × 20` m² intersection across straight (`0`, `3`), right-turn (`1`), and left-turn (`2`)
exit lanes. -/
noncomputable def fourWayRefState : Fin 4 → EuclideanSpace ℝ (Fin 4)
  | 0 => vec4 6 0 0 0
  | 1 => vec4 0 6 (Real.pi / 2) 0
  | 2 => vec4 (-6) 0 Real.pi 0
  | 3 => vec4 0 (-6) (-Real.pi / 2) 0

/-- Definitional characterization of `fourWayRefState` on each vehicle index. -/
theorem fourWayRefState_def :
    fourWayRefState 0 = vec4 6 0 0 0 ∧
      fourWayRefState 1 = vec4 0 6 (Real.pi / 2) 0 ∧
      fourWayRefState 2 = vec4 (-6) 0 Real.pi 0 ∧
      fourWayRefState 3 = vec4 0 (-6) (-Real.pi / 2) 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

@[simp, grind =]
lemma fourWayRefState_zero : fourWayRefState 0 = vec4 6 0 0 0 := by rfl

@[simp, grind =]
lemma fourWayRefState_one : fourWayRefState 1 = vec4 0 6 (Real.pi / 2) 0 := by rfl

@[simp, grind =]
lemma fourWayRefState_two : fourWayRefState 2 = vec4 (-6) 0 Real.pi 0 := by rfl

@[simp, grind =]
lemma fourWayRefState_three : fourWayRefState 3 = vec4 0 (-6) (-Real.pi / 2) 0 := by rfl

/-- Four-vehicle nonlinear kinematic bicycle intersection ensemble (`M = 4`, `n_p = 2`,
`N_n = 10`, `N_c = 9`) equipped with RK4 vehicle dynamics, stopping-distance closed-ball safe-set
generators, and quadratic nominal and contingency MPC costs. -/
@[reducible, expose] noncomputable def fourWayIntersectionEnsemble :
    MultiAgentEnsemble (Fin 4) 2 where
  stateDim _ := 4
  inputDim _ := 2
  agent i := kinematicBicycleAgent (fourWayRefState i)
  safeGen _ := bicycleSafeSetGenerator
  costs _ := bicycleCosts
  nomHorizon := 10
  contHorizon := 9
  nomHorizon_pos := by decide
  contHorizon_pos := by decide

/-- Definitional unfolding of `fourWayIntersectionEnsemble`. -/
theorem fourWayIntersectionEnsemble_def :
    fourWayIntersectionEnsemble =
      { stateDim := fun _ ↦ 4
        inputDim := fun _ ↦ 2
        agent := fun i ↦ kinematicBicycleAgent (fourWayRefState i)
        safeGen := fun _ ↦ bicycleSafeSetGenerator
        costs := fun _ ↦ bicycleCosts
        nomHorizon := 10
        contHorizon := 9
        nomHorizon_pos := by decide
        contHorizon_pos := by decide } := by rfl

/-- Every vehicle in `fourWayIntersectionEnsemble` has an admissible stationary reference
equilibrium inside the `[-10, 10]²` workspace. -/
theorem hasAdmissibleRef_fourWay (i : Fin 4) :
    (fourWayIntersectionEnsemble.agent i).HasAdmissibleRef := by
  change (kinematicBicycleAgent (fourWayRefState i)).HasAdmissibleRef
  fin_cases i
  · exact hasAdmissibleRef_kinematicBicycleAgent (by norm_num) (by norm_num) 0
  · exact hasAdmissibleRef_kinematicBicycleAgent (by norm_num) (by norm_num) (Real.pi / 2)
  · exact hasAdmissibleRef_kinematicBicycleAgent (by norm_num) (by norm_num) Real.pi
  · exact hasAdmissibleRef_kinematicBicycleAgent (by norm_num) (by norm_num) (-Real.pi / 2)

/-- Every vehicle in `fourWayIntersectionEnsemble` satisfies exact position-translation
invariance. -/
theorem hasPositionInvariance_fourWay (i : Fin 4) :
    (fourWayIntersectionEnsemble.agent i).HasPositionInvariance :=
  hasPositionInvariance_kinematicBicycleAgent (fourWayRefState i)

/-- Every vehicle's safe-set generator in `fourWayIntersectionEnsemble` satisfies the uniform
spatial radius bound `R_max = 13 / 4` (`3.25` m). -/
theorem hasRadiusBound_fourWay (i : Fin 4) :
    (fourWayIntersectionEnsemble.safeGen i).HasRadiusBound
      (fourWayIntersectionEnsemble.agent i).posMap (13 / 4) := by
  change bicycleSafeSetGenerator.HasRadiusBound
    (kinematicBicycleAgent (fourWayRefState i)).posMap (13 / 4)
  rw [kinematicBicycleAgent_posMap]
  exact hasRadiusBound_bicycleSafeSetGenerator

/-- Every vehicle in `fourWayIntersectionEnsemble` has zero contingency stage cost at the origin
deviation `(0, 0)`. -/
theorem hasZeroOriginStageCost_fourWay (i : Fin 4) :
    (fourWayIntersectionEnsemble.costs i).HasZeroOriginStageCost :=
  hasZeroOriginStageCost_bicycleCosts

/-- Every vehicle in `fourWayIntersectionEnsemble` has globally nonnegative contingency stage and
offset costs. -/
theorem hasNonnegContingencyCosts_fourWay (i : Fin 4) :
    (fourWayIntersectionEnsemble.costs i).HasNonnegContingencyCosts :=
  hasNonnegContingencyCosts_bicycleCosts

/-- Moving initial states of the four intersection vehicles approaching from the West, East, South,
and North with positive forward speed `v_i(0) = 1` m/s. -/
noncomputable def fourWayInitState : Fin 4 → EuclideanSpace ℝ (Fin 4)
  | 0 => movingBicycleInit (-6) 0 0
  | 1 => movingBicycleInit 6 0 Real.pi
  | 2 => movingBicycleInit 0 (-6) (Real.pi / 2)
  | 3 => movingBicycleInit 0 6 (-Real.pi / 2)

/-- Definitional characterization of `fourWayInitState` on each vehicle index. -/
theorem fourWayInitState_def :
    fourWayInitState 0 = movingBicycleInit (-6) 0 0 ∧
      fourWayInitState 1 = movingBicycleInit 6 0 Real.pi ∧
      fourWayInitState 2 = movingBicycleInit 0 (-6) (Real.pi / 2) ∧
      fourWayInitState 3 = movingBicycleInit 0 6 (-Real.pi / 2) :=
  ⟨rfl, rfl, rfl, rfl⟩

@[simp, grind =]
lemma fourWayInitState_zero : fourWayInitState 0 = movingBicycleInit (-6) 0 0 := by rfl

@[simp, grind =]
lemma fourWayInitState_one : fourWayInitState 1 = movingBicycleInit 6 0 Real.pi := by rfl

@[simp, grind =]
lemma fourWayInitState_two :
    fourWayInitState 2 = movingBicycleInit 0 (-6) (Real.pi / 2) := by rfl

@[simp, grind =]
lemma fourWayInitState_three :
    fourWayInitState 3 = movingBicycleInit 0 6 (-Real.pi / 2) := by rfl

/-- Every vehicle in `fourWayInitState` starts moving with strictly positive longitudinal speed
`1` m/s. -/
theorem fourWayInitState_speed (i : Fin 4) : fourWayInitState i 3 = 1 := by
  fin_cases i <;> simp [movingBicycleInit_def]

/-- Initial feasible `N_n = 10`, `N_c = 9` contingency MPC braking plans for the four approaching
vehicles. -/
noncomputable def fourWayInitPlan : Fin 4 → ContingencyMPCPlan 4 2 10 9
  | 0 => movingBicycleMPCPlan (-6) 0 0
  | 1 => movingBicycleMPCPlan 6 0 Real.pi
  | 2 => movingBicycleMPCPlan 0 (-6) (Real.pi / 2)
  | 3 => movingBicycleMPCPlan 0 6 (-Real.pi / 2)

/-- Initial active safe sets `𝒮_i(0) = 𝒢_i(0)` for the four-way intersection ensemble. -/
noncomputable def fourWayInitSafeSet (i : Fin 4) : Set (EuclideanSpace ℝ (Fin 2)) :=
  generatedSafeSet fourWayIntersectionEnsemble fourWayInitState i

/-- Definitional unfolding of `fourWayInitSafeSet`. -/
theorem fourWayInitSafeSet_def (i : Fin 4) :
    fourWayInitSafeSet i = generatedSafeSet fourWayIntersectionEnsemble fourWayInitState i := by
  rfl

/-- Initial contingency Lyapunov cost bounds `Ĵ_i^{\mathrm{c}}(0)` induced by `fourWayInitPlan`. -/
noncomputable def fourWayInitLyapBound (i : Fin 4) : ℝ :=
  contingencyCost (fourWayIntersectionEnsemble.agent i) bicycleCosts
    (fourWayInitPlan i).toContingencyPlan

/-- Definitional unfolding of `fourWayInitLyapBound`. -/
theorem fourWayInitLyapBound_def (i : Fin 4) :
    fourWayInitLyapBound i =
      contingencyCost (fourWayIntersectionEnsemble.agent i) bicycleCosts
        (fourWayInitPlan i).toContingencyPlan := by rfl

/-- At `t = 0`, each vehicle's generated safe set is the closed ball of radius `49 / 50` (`0.98` m)
centered at its approach position. -/
theorem fourWayInitGen_eq_closedBall (i : Fin 4) :
    generatedSafeSet fourWayIntersectionEnsemble fourWayInitState i =
      Metric.closedBall (bicyclePosMap (fourWayInitState i)) (49 / 50) := by
  rw [generatedSafeSet_apply]
  change bicycleSafeSetGenerator.gen (fourWayInitState i) = _
  rw [bicycleSafeSetGenerator_gen]
  fin_cases i <;> simp

private lemma dist_vec2_gt_of_sq_gt {x₁ y₁ x₂ y₂ r : ℝ} (hr : 0 ≤ r)
    (hsq : r ^ 2 < (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) :
    r < dist (vec2 x₁ y₁) (vec2 x₂ y₂) := by
  rw [dist_eq_norm, vec2_sub]
  have hnorm_sq : ‖vec2 (x₁ - x₂) (y₁ - y₂)‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 :=
    norm_sq_vec2 _ _
  nlinarith [norm_nonneg (vec2 (x₁ - x₂) (y₁ - y₂))]

private lemma fourWayInit_pos (i : Fin 4) :
    bicyclePosMap (fourWayInitState i) =
      match i with
      | 0 => vec2 (-6) 0
      | 1 => vec2 6 0
      | 2 => vec2 0 (-6)
      | 3 => vec2 0 6 := by
  fin_cases i <;> simp [movingBicycleInit_def]

/-- Pairwise disjointness of the initial generated safe sets `𝒢_i(0)` (`0.98` m closed balls at
pairwise center distances `≥ √72 > 1.96` m) across all distinct vehicles in
`fourWayIntersectionEnsemble`. -/
theorem fourWayInitGen_disjoint :
    ∀ i j : Fin 4, i ≠ j →
      Disjoint (generatedSafeSet fourWayIntersectionEnsemble fourWayInitState i)
        (generatedSafeSet fourWayIntersectionEnsemble fourWayInitState j) := by
  intro i j hij
  rw [fourWayInitGen_eq_closedBall i, fourWayInitGen_eq_closedBall j,
    disjoint_closedBall_iff (by norm_num) (by norm_num), fourWayInit_pos i, fourWayInit_pos j]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact dist_vec2_gt_of_sq_gt (by norm_num) (by norm_num)

/-- Joint initial local MPC feasibility and safe-set separation for the moving four-way
intersection ensemble at `t = 0`. -/
theorem hasInitialFeasibilityAndSeparation_fourWay :
    HasInitialFeasibilityAndSeparation fourWayIntersectionEnsemble fourWayInitSafeSet
      fourWayInitState fourWayInitLyapBound := by
  rw [hasInitialFeasibilityAndSeparation_iff, hasInitialSeparation_iff]
  refine ⟨fun i ↦ ⟨fourWayInitPlan i, ?_⟩, fun _ ↦ Set.Subset.rfl, fourWayInitGen_disjoint⟩
  rw [fourWayInitSafeSet_def, generatedSafeSet_apply, fourWayInitLyapBound_def]
  change IsFeasibleLocalMPC (kinematicBicycleAgent (fourWayRefState i)) bicycleSafeSetGenerator
    bicycleCosts (fourWayInitState i) (bicycleSafeSetGenerator.gen (fourWayInitState i))
    (contingencyCost (kinematicBicycleAgent (fourWayRefState i)) bicycleCosts
      (fourWayInitPlan i).toContingencyPlan) (fourWayInitPlan i)
  fin_cases i
  · simpa [fourWayInitPlan, movingBicycleInit_def] using
      isFeasibleLocalMPC_movingBicycleMPCPlan (px₀ := -6) (py₀ := 0)
        (by norm_num) (by norm_num) 0 (fourWayRefState 0) le_rfl
  · simpa [fourWayInitPlan, movingBicycleInit_def] using
      isFeasibleLocalMPC_movingBicycleMPCPlan (px₀ := 6) (py₀ := 0)
        (by norm_num) (by norm_num) Real.pi (fourWayRefState 1) le_rfl
  · simpa [fourWayInitPlan, movingBicycleInit_def] using
      isFeasibleLocalMPC_movingBicycleMPCPlan (px₀ := 0) (py₀ := -6)
        (by norm_num) (by norm_num) (Real.pi / 2) (fourWayRefState 2) le_rfl
  · simpa [fourWayInitPlan, movingBicycleInit_def] using
      isFeasibleLocalMPC_movingBicycleMPCPlan (px₀ := 0) (py₀ := 6)
        (by norm_num) (by norm_num) (-Real.pi / 2) (fourWayRefState 3) le_rfl

/-- Joint closed-loop synthesis and non-vacuity guarantee for the four-way nonlinear kinematic
bicycle intersection ensemble under finite-range sensing (`Rsense = bicycleSensingRange = 13 / 2` m,
`Rmax = 13 / 4` m): there exists an infinite-horizon execution starting at `fourWayInitState` with
`fourWayInitSafeSet` and `rangeSensingGraph` that simultaneously satisfies exact RK4 closed-loop
MPC execution and recursive feasibility, sensing completeness, active safe-set containment and
separation with identical `activeSafeSet` and `literalActiveSafeSet`, all-time physical disc
collision avoidance with strict center-to-center distance `> 4 / 5` m (`0.8` m), and asymptotic
Lyapunov convergence of state and input offsets to `0`. -/
theorem fourWayIntersection_closedLoop_guarantees :
    ∃ exec : ClosedLoopTrajectory fourWayIntersectionEnsemble,
      exec.state 0 = fourWayInitState ∧
      exec.initSafeSet = fourWayInitSafeSet ∧
      exec.lyapBound 0 = fourWayInitLyapBound ∧
      exec.sense =
        rangeSensingGraph fourWayIntersectionEnsemble exec.state bicycleSensingRange ∧
      IsClosedLoopMPCExecution fourWayIntersectionEnsemble exec ∧
      HasSensingCompleteness fourWayIntersectionEnsemble exec.sense exec.state ∧
      (∀ t i, exec.safeSet t i ⊆
        generatedSafeSet fourWayIntersectionEnsemble (exec.state t) i) ∧
      (∀ t (i j : Fin 4), i ≠ j → Disjoint (exec.safeSet t i) (exec.safeSet t j)) ∧
      (∀ t i, activeSafeSet fourWayIntersectionEnsemble exec.sense exec.initSafeSet
          exec.state t i =
        literalActiveSafeSet fourWayIntersectionEnsemble exec.sense exec.initSafeSet
          exec.state t i) ∧
      (∀ t (i j : Fin 4), i ≠ j →
        Disjoint ((fourWayIntersectionEnsemble.agent i).bodyBall (exec.state t i))
          ((fourWayIntersectionEnsemble.agent j).bodyBall (exec.state t j)) ∧
        4 / 5 < dist (bicyclePosMap (exec.state t i)) (bicyclePosMap (exec.state t j))) ∧
      (∀ i : Fin 4,
        Filter.Tendsto (fun t ↦ ‖exec.state t i - (exec.plan t i).termState‖)
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun t ↦ ‖exec.input t i - (exec.plan t i).termInput‖)
          Filter.atTop (nhds 0)) := by
  obtain ⟨exec, hx0, hS0, hj0, hSenseEq, hExec, hSense⟩ :=
    exists_closedLoopMPCExecution_rangeSensing fourWayIntersectionEnsemble fourWayInitSafeSet
      fourWayInitState fourWayInitLyapBound (Rmax := 13 / 4) (Rsense := bicycleSensingRange)
      hasInitialFeasibilityAndSeparation_fourWay hasZeroOriginStageCost_fourWay
      hasRadiusBound_fourWay bicycleSensingRange_eq_two_mul_rmax.symm.le
  have hInitExec :
      HasInitialFeasibilityAndSeparation fourWayIntersectionEnsemble exec.initSafeSet
        (exec.state 0) (exec.lyapBound 0) := by
    rw [hS0, hx0, hj0]
    exact hasInitialFeasibilityAndSeparation_fourWay
  have hDisjExec :
      ∀ i j : Fin 4, i ≠ j →
        Disjoint (generatedSafeSet fourWayIntersectionEnsemble (exec.state 0) i)
          (generatedSafeSet fourWayIntersectionEnsemble (exec.state 0) j) := by
    rw [hx0]
    exact fourWayInitGen_disjoint
  have hQuad : ∀ dx du, 1 * (‖dx‖ ^ 2 + ‖du‖ ^ 2) ≤ bicycleCosts.contStageCost dx du := by
    intro dx du
    simp
  refine ⟨exec, hx0, hS0, hj0, hSenseEq, hExec, hSense,
    fun t i ↦ ?_, fun t i j hij ↦ ?_,
    fun t i ↦ activeSafeSet_eq_literalActiveSafeSet_of_initial_gen_disjoint
      fourWayIntersectionEnsemble exec.sense exec.initSafeSet exec.state hDisjExec t i,
    fun t i j hij ↦ ⟨collision_avoidance fourWayIntersectionEnsemble exec hExec hInitExec
      hSense t hij, ?_⟩,
    fun i ↦ tendsto_state_and_input_offset_zero hExec (hasNonnegContingencyCosts_fourWay i)
      zero_lt_one hQuad⟩
  · rw [ClosedLoopTrajectory.safeSet_eq]
    exact (safe_set_containment_and_separation fourWayIntersectionEnsemble exec.sense
      exec.initSafeSet exec.state (exec.lyapBound 0) hInitExec hSense t).1 i
  · rw [ClosedLoopTrajectory.safeSet_eq]
    exact (safe_set_containment_and_separation fourWayIntersectionEnsemble exec.sense
      exec.initSafeSet exec.state (exec.lyapBound 0) hInitExec hSense t).2 i j hij
  · have hdist :=
      collision_avoidance_dist_gt fourWayIntersectionEnsemble exec hExec hInitExec hSense t hij
    rw [DiscreteAgent.pos_apply, DiscreteAgent.pos_apply] at hdist
    change (kinematicBicycleAgent (fourWayRefState i)).bodyRadius +
        (kinematicBicycleAgent (fourWayRefState j)).bodyRadius <
      dist ((kinematicBicycleAgent (fourWayRefState i)).posMap (exec.state t i))
        ((kinematicBicycleAgent (fourWayRefState j)).posMap (exec.state t j)) at hdist
    rw [kinematicBicycleAgent_bodyRadius, kinematicBicycleAgent_bodyRadius,
      kinematicBicycleAgent_posMap, kinematicBicycleAgent_posMap] at hdist
    linarith [bicycleCollisionThreshold_eq.1]

/-! ### Five-Vehicle Dynamic Plug-and-Play Intersection Scenario -/

/-- Stationary target reference equilibria for the five-vehicle plug-and-play intersection
scenario (`Fin 5`), adding an Eastbound vehicle `4` targeting `vec4 6 (-3) 0 0`. -/
noncomputable def pnpRefState : Fin 5 → EuclideanSpace ℝ (Fin 4)
  | 0 => vec4 6 0 0 0
  | 1 => vec4 0 6 (Real.pi / 2) 0
  | 2 => vec4 (-6) 0 Real.pi 0
  | 3 => vec4 0 (-6) (-Real.pi / 2) 0
  | 4 => vec4 6 (-3) 0 0

/-- Definitional characterization of `pnpRefState`. -/
theorem pnpRefState_def :
    pnpRefState 0 = vec4 6 0 0 0 ∧
      pnpRefState 1 = vec4 0 6 (Real.pi / 2) 0 ∧
      pnpRefState 2 = vec4 (-6) 0 Real.pi 0 ∧
      pnpRefState 3 = vec4 0 (-6) (-Real.pi / 2) 0 ∧
      pnpRefState 4 = vec4 6 (-3) 0 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Five-vehicle nonlinear kinematic bicycle ensemble (`Fin 5`, `n_p = 2`, `N_n = 10`, `N_c = 9`)
for dynamic plug-and-play join-and-leave verification. -/
@[reducible, expose] noncomputable def pnpIntersectionEnsemble :
    MultiAgentEnsemble (Fin 5) 2 where
  stateDim _ := 4
  inputDim _ := 2
  agent i := kinematicBicycleAgent (pnpRefState i)
  safeGen _ := bicycleSafeSetGenerator
  costs _ := bicycleCosts
  nomHorizon := 10
  contHorizon := 9
  nomHorizon_pos := by decide
  contHorizon_pos := by decide

/-- Definitional unfolding of `pnpIntersectionEnsemble`. -/
theorem pnpIntersectionEnsemble_def :
    pnpIntersectionEnsemble =
      { stateDim := fun _ ↦ 4
        inputDim := fun _ ↦ 2
        agent := fun i ↦ kinematicBicycleAgent (pnpRefState i)
        safeGen := fun _ ↦ bicycleSafeSetGenerator
        costs := fun _ ↦ bicycleCosts
        nomHorizon := 10
        contHorizon := 9
        nomHorizon_pos := by decide
        contHorizon_pos := by decide } := by rfl

/-- Uniform spatial radius bound `R_max = 13 / 4` (`3.25` m) for `pnpIntersectionEnsemble`. -/
theorem hasRadiusBound_pnp (i : Fin 5) :
    (pnpIntersectionEnsemble.safeGen i).HasRadiusBound
      (pnpIntersectionEnsemble.agent i).posMap (13 / 4) := by
  change bicycleSafeSetGenerator.HasRadiusBound
    (kinematicBicycleAgent (pnpRefState i)).posMap (13 / 4)
  rw [kinematicBicycleAgent_posMap]
  exact hasRadiusBound_bicycleSafeSetGenerator

/-- Zero origin contingency stage cost for every vehicle in `pnpIntersectionEnsemble`. -/
theorem hasZeroOriginStageCost_pnp (i : Fin 5) :
    (pnpIntersectionEnsemble.costs i).HasZeroOriginStageCost :=
  hasZeroOriginStageCost_bicycleCosts

/-- Time-varying active vehicle schedule: `{0, 1, 2, 3}` at `t = 0` (`4` inactive) and
`{0, 1, 2, 4}` for `t ≥ 1` (vehicle `3` leaves and vehicle `4` joins simultaneously at `t = 1`). -/
def pnpIntersectionActive : ℕ → Set (Fin 5)
  | 0 => {i : Fin 5 | i ≠ 4}
  | _ + 1 => {i : Fin 5 | i ≠ 3}

@[simp, grind =]
lemma pnpIntersectionActive_zero : pnpIntersectionActive 0 = {i : Fin 5 | i ≠ 4} := by rfl

@[simp, grind =]
lemma pnpIntersectionActive_succ (t : ℕ) :
    pnpIntersectionActive (t + 1) = {i : Fin 5 | i ≠ 3} := by rfl

private def pnpActiveNeighbors (act : Set (Fin 5))
    (xSnap : Fin 5 → EuclideanSpace ℝ (Fin 4)) (i : Fin 5) : Set (Fin 5) :=
  {j ∈ act | j ≠ i ∧ dist (bicyclePosMap (xSnap i)) (bicyclePosMap (xSnap j)) ≤ bicycleSensingRange}

/-- Active finite-range sensing graph (`Rsense = bicycleSensingRange = 13 / 2` m) restricted to
distinct currently active vehicles in `pnpIntersectionActive t`. -/
def pnpRangeSensingGraph
    (x : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 4)) : SensingGraph (Fin 5) where
  neighbors t := pnpActiveNeighbors (pnpIntersectionActive t) (x t)
  not_mem_self _ _ h := h.2.1 rfl

@[simp, grind =]
lemma mem_pnpRangeSensingGraph_neighbors_iff (x : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 4))
    {t : ℕ} {i j : Fin 5} :
    j ∈ (pnpRangeSensingGraph x).neighbors t i ↔
      j ∈ pnpIntersectionActive t ∧ j ≠ i ∧
        dist (bicyclePosMap (x t i)) (bicyclePosMap (x t j)) ≤ bicycleSensingRange := by rfl

/-- `pnpRangeSensingGraph` satisfies `HasActiveSensingCompleteness` along every five-vehicle state
trajectory `x` because `bicycleSensingRange = 2 * (13 / 4)`. -/
theorem hasActiveSensingCompleteness_pnpRangeSensingGraph
    (x : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 4)) :
    HasActiveSensingCompleteness pnpIntersectionEnsemble (pnpRangeSensingGraph x)
      pnpIntersectionActive x := by
  rw [hasActiveSensingCompleteness_iff]
  refine ⟨fun t i j hj ↦ ⟨hj.1, hj.2.1⟩, fun t i hi j hj hij hOv ↦ ?_⟩
  rw [generatedSafeSet_apply, generatedSafeSet_apply] at hOv
  have hdist : dist (bicyclePosMap (x t i)) (bicyclePosMap (x t j)) ≤ bicycleSensingRange := by
    have hd := SafeSetGenerator.dist_le_two_mul_of_inter_nonempty
      (hasRadiusBound_pnp i) (hasRadiusBound_pnp j) hOv
    change dist ((kinematicBicycleAgent (pnpRefState i)).posMap (x t i))
      ((kinematicBicycleAgent (pnpRefState j)).posMap (x t j)) ≤ 2 * (13 / 4) at hd
    rw [kinematicBicycleAgent_posMap, kinematicBicycleAgent_posMap] at hd
    exact hd.trans bicycleSensingRange_eq_two_mul_rmax.symm.le
  rw [mem_pnpRangeSensingGraph_neighbors_iff, mem_pnpRangeSensingGraph_neighbors_iff]
  exact ⟨⟨hj, hij.symm, hdist⟩, ⟨hi, hij, by rwa [dist_comm]⟩⟩

/-- Entry states of the five vehicles (`0..3` at `t = 0` and `4` joining at `t = 1` at
`movingBicycleInit (-6) (-3) 0` with speed `v_4 = 1` m/s `> 0`). -/
noncomputable def pnpEntryState : Fin 5 → EuclideanSpace ℝ (Fin 4)
  | 0 => movingBicycleInit (-6) 0 0
  | 1 => movingBicycleInit 6 0 Real.pi
  | 2 => movingBicycleInit 0 (-6) (Real.pi / 2)
  | 3 => movingBicycleInit 0 6 (-Real.pi / 2)
  | 4 => movingBicycleInit (-6) (-3) 0

/-- Explicit initial braking MPC plans associated with `pnpEntryState`. -/
noncomputable def pnpEntryPlan : Fin 5 → ContingencyMPCPlan 4 2 10 9
  | 0 => movingBicycleMPCPlan (-6) 0 0
  | 1 => movingBicycleMPCPlan 6 0 Real.pi
  | 2 => movingBicycleMPCPlan 0 (-6) (Real.pi / 2)
  | 3 => movingBicycleMPCPlan 0 6 (-Real.pi / 2)
  | 4 => movingBicycleMPCPlan (-6) (-3) 0

private lemma isFeasibleLocalMPC_pnpEntry (i : Fin 5) :
    IsFeasibleLocalMPC (pnpIntersectionEnsemble.agent i)
      (pnpIntersectionEnsemble.safeGen i) (pnpIntersectionEnsemble.costs i)
      (pnpEntryState i) (bicycleSafeSetGenerator.gen (pnpEntryState i))
      (contingencyCost (pnpIntersectionEnsemble.agent i) bicycleCosts
        (pnpEntryPlan i).toContingencyPlan)
      (pnpEntryPlan i) := by
  change IsFeasibleLocalMPC (kinematicBicycleAgent (pnpRefState i)) bicycleSafeSetGenerator
    bicycleCosts (pnpEntryState i) (bicycleSafeSetGenerator.gen (pnpEntryState i))
    (contingencyCost (kinematicBicycleAgent (pnpRefState i)) bicycleCosts
      (pnpEntryPlan i).toContingencyPlan) (pnpEntryPlan i)
  fin_cases i
  · simpa [pnpEntryState, pnpEntryPlan, movingBicycleInit_def] using
      isFeasibleLocalMPC_movingBicycleMPCPlan (px₀ := -6) (py₀ := 0)
        (by norm_num) (by norm_num) 0 (pnpRefState 0) le_rfl
  · simpa [pnpEntryState, pnpEntryPlan, movingBicycleInit_def] using
      isFeasibleLocalMPC_movingBicycleMPCPlan (px₀ := 6) (py₀ := 0)
        (by norm_num) (by norm_num) Real.pi (pnpRefState 1) le_rfl
  · simpa [pnpEntryState, pnpEntryPlan, movingBicycleInit_def] using
      isFeasibleLocalMPC_movingBicycleMPCPlan (px₀ := 0) (py₀ := -6)
        (by norm_num) (by norm_num) (Real.pi / 2) (pnpRefState 2) le_rfl
  · simpa [pnpEntryState, pnpEntryPlan, movingBicycleInit_def] using
      isFeasibleLocalMPC_movingBicycleMPCPlan (px₀ := 0) (py₀ := 6)
        (by norm_num) (by norm_num) (-Real.pi / 2) (pnpRefState 3) le_rfl
  · simpa [pnpEntryState, pnpEntryPlan, movingBicycleInit_def] using
      isFeasibleLocalMPC_movingBicycleMPCPlan (px₀ := -6) (py₀ := -3)
        (by norm_num) (by norm_num) 0 (pnpRefState 4) le_rfl

private structure PnPStepState where
  x : Fin 5 → EuclideanSpace ℝ (Fin 4)
  jHat : Fin 5 → ℝ
  mem : Fin 5 → Fin 5 → PairMemory 2
  safe : Fin 5 → Set (EuclideanSpace ℝ (Fin 2))

private noncomputable def pnpSelectPlan (t : ℕ) (st : PnPStepState) (i : Fin 5) :
    ContingencyMPCPlan 4 2 10 9 := by
  classical
  exact if t = 0 then pnpEntryPlan i
  else if h : ∃ p : ContingencyMPCPlan 4 2 10 9,
      IsFeasibleLocalMPC (pnpIntersectionEnsemble.agent i)
        (pnpIntersectionEnsemble.safeGen i) (pnpIntersectionEnsemble.costs i)
        (st.x i) (st.safe i) (st.jHat i) p then
    Classical.choose h
  else pnpEntryPlan i

private noncomputable def pnpRollout : ℕ → PnPStepState
  | 0 =>
    let x₀ := pnpEntryState
    let S₀ : Fin 5 → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ if i = 4 then ∅ else generatedSafeSet pnpIntersectionEnsemble x₀ i
    { x := x₀
      jHat := fun i ↦ contingencyCost (pnpIntersectionEnsemble.agent i) bicycleCosts
        (pnpEntryPlan i).toContingencyPlan
      mem := initPairMemory pnpIntersectionEnsemble S₀ x₀
        (pnpActiveNeighbors (pnpIntersectionActive 0) x₀)
      safe := S₀ }
  | t + 1 =>
    let cur := pnpRollout t
    let uCur : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ (pnpSelectPlan t cur i).nomInput ⟨0, by decide⟩
    let xNext : Fin 5 → EuclideanSpace ℝ (Fin 4) :=
      fun i ↦ if t = 0 ∧ i = 4 then pnpEntryState 4
        else (pnpIntersectionEnsemble.agent i).dynamics (cur.x i) (uCur i)
    let jHatNext : Fin 5 → ℝ :=
      fun i ↦ if t = 0 ∧ i = 4 then
          contingencyCost (pnpIntersectionEnsemble.agent 4) bicycleCosts
            (pnpEntryPlan 4).toContingencyPlan
        else nextLyapunovBound (pnpIntersectionEnsemble.agent i) bicycleCosts
          (cur.x i) (uCur i) (pnpSelectPlan t cur i).toContingencyPlan
    let SJoinNext : Fin 5 → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ generatedSafeSet pnpIntersectionEnsemble xNext i
    let neighNext := pnpActiveNeighbors (pnpIntersectionActive (t + 1)) xNext
    let memNext := pnpStepPairMemory pnpIntersectionEnsemble
      (pnpIntersectionActive t) (pnpIntersectionActive (t + 1))
      cur.mem SJoinNext cur.x xNext neighNext
    let safeNext : Fin 5 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ by
      classical
      exact if i ∈ pnpIntersectionActive (t + 1) then
        if i ∈ pnpIntersectionActive t then
          stepActiveSafeSet pnpIntersectionEnsemble memNext xNext neighNext i
        else SJoinNext i
      else ∅
    { x := xNext, jHat := jHatNext, mem := memNext, safe := safeNext }

/-- Closed-loop state trajectory `x_i(t)` of the five-vehicle plug-and-play intersection scenario.
-/
noncomputable def pnpTrajectoryState (t : ℕ) : Fin 5 → EuclideanSpace ℝ (Fin 4) :=
  (pnpRollout t).x

/-- Closed-loop control inputs `u_i(t)` applied in the five-vehicle plug-and-play scenario. -/
noncomputable def pnpTrajectoryInput (t : ℕ) (i : Fin 5) : EuclideanSpace ℝ (Fin 2) :=
  (pnpSelectPlan t (pnpRollout t) i).nomInput ⟨0, by decide⟩

/-- Recursive contingency Lyapunov bounds `Ĵ_i^{\mathrm{c}}(t)` along the five-vehicle
plug-and-play scenario. -/
noncomputable def pnpTrajectoryLyapBound (t : ℕ) : Fin 5 → ℝ :=
  (pnpRollout t).jHat

/-- Initial active safe sets `𝒮_i(0)` for the five-vehicle plug-and-play scenario (`𝒢_i(0)` on
active vehicles `{0, 1, 2, 3}` and `∅` on inactive vehicle `4`). -/
noncomputable def pnpInitSafeSet (i : Fin 5) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if i = 4 then ∅ else generatedSafeSet pnpIntersectionEnsemble (pnpTrajectoryState 0) i

/-- Joining safe sets `SJoin t i = 𝒢_i(t)` for newly arriving vehicles. -/
noncomputable def pnpJoinSafeSet (t : ℕ) (i : Fin 5) : Set (EuclideanSpace ℝ (Fin 2)) :=
  generatedSafeSet pnpIntersectionEnsemble (pnpTrajectoryState t) i

private lemma pnpRollout_mem_eq (t : ℕ) :
    (pnpRollout t).mem =
      pnpPairMemory pnpIntersectionEnsemble (pnpRangeSensingGraph pnpTrajectoryState)
        pnpIntersectionActive pnpInitSafeSet pnpJoinSafeSet pnpTrajectoryState t := by
  induction t with
  | zero => rw [pnpPairMemory_zero]; rfl
  | succ t ih =>
    rw [pnpPairMemory_succ, ← ih]
    rfl

private lemma pnpRollout_safe_eq (t : ℕ) (i : Fin 5) :
    (pnpRollout t).safe i =
      pnpActiveSafeSet pnpIntersectionEnsemble (pnpRangeSensingGraph pnpTrajectoryState)
        pnpIntersectionActive pnpInitSafeSet pnpJoinSafeSet pnpTrajectoryState t i := by
  cases t with
  | zero => rw [pnpActiveSafeSet_zero]; rfl
  | succ t =>
    rw [pnpActiveSafeSet_succ_apply, ← pnpRollout_mem_eq (t + 1)]
    rfl

/-- All-time recursive feasibility and pairwise collision avoidance for the five-vehicle nonlinear
kinematic bicycle plug-and-play intersection scenario across the simultaneous `t = 1` departure of
vehicle `3` and arrival of moving vehicle `4` (`movingBicycleInit (-6) (-3) 0`, `v_4 = 1` m/s)
under active finite-range sensing (`Rsense = 13 / 2` m). -/
theorem pnpIntersection_closedLoop_guarantees :
    (4 ∉ pnpIntersectionActive 0 ∧ 4 ∈ pnpIntersectionActive 1 ∧
      3 ∈ pnpIntersectionActive 0 ∧ ∀ t, 3 ∉ pnpIntersectionActive (t + 1)) ∧
    pnpTrajectoryState 1 4 = movingBicycleInit (-6) (-3) 0 ∧
    HasActiveSensingCompleteness pnpIntersectionEnsemble
      (pnpRangeSensingGraph pnpTrajectoryState) pnpIntersectionActive pnpTrajectoryState ∧
    ∀ t,
      (∀ i ∈ pnpIntersectionActive t,
        ∃ plan_t : ContingencyMPCPlan 4 2 10 9,
          IsFeasibleLocalMPC (pnpIntersectionEnsemble.agent i)
            (pnpIntersectionEnsemble.safeGen i) (pnpIntersectionEnsemble.costs i)
            (pnpTrajectoryState t i)
            (pnpActiveSafeSet pnpIntersectionEnsemble
              (pnpRangeSensingGraph pnpTrajectoryState) pnpIntersectionActive
              pnpInitSafeSet pnpJoinSafeSet pnpTrajectoryState t i)
            (pnpTrajectoryLyapBound t i) plan_t) ∧
      (∀ i ∈ pnpIntersectionActive t, ∀ j ∈ pnpIntersectionActive t, i ≠ j →
        Disjoint ((pnpIntersectionEnsemble.agent i).bodyBall (pnpTrajectoryState t i))
          ((pnpIntersectionEnsemble.agent j).bodyBall (pnpTrajectoryState t j)) ∧
        4 / 5 < dist (bicyclePosMap (pnpTrajectoryState t i))
          (bicyclePosMap (pnpTrajectoryState t j))) := by
  have hStepOne : ∀ px₀ py₀ ψ₀,
      (movingBicycleMPCPlan px₀ py₀ ψ₀).toContingencyPlan.contState 1 =
        vec4 (px₀ + (4 / 25) * Real.cos ψ₀) (py₀ + (4 / 25) * Real.sin ψ₀) ψ₀ (3 / 5) := by
    intro px₀ py₀ ψ₀
    rw [movingBicycleMPCPlan_toContingencyPlan, movingBicycleContingencyPlan_contState_one]
  have hSchedule :
      4 ∉ pnpIntersectionActive 0 ∧ 4 ∈ pnpIntersectionActive 1 ∧
        3 ∈ pnpIntersectionActive 0 ∧ ∀ t, 3 ∉ pnpIntersectionActive (t + 1) := by
    refine ⟨by simp, by simp, by simp, fun t ↦ by simp⟩
  have hx1_four : pnpTrajectoryState 1 4 = movingBicycleInit (-6) (-3) 0 := rfl
  have hSense := hasActiveSensingCompleteness_pnpRangeSensingGraph pnpTrajectoryState
  have hInit₀ :
      (∀ i ∈ pnpIntersectionActive 0,
        ∃ p : ContingencyMPCPlan 4 2 10 9,
          IsFeasibleLocalMPC (pnpIntersectionEnsemble.agent i)
            (pnpIntersectionEnsemble.safeGen i) (pnpIntersectionEnsemble.costs i)
            (pnpTrajectoryState 0 i) (pnpInitSafeSet i) (pnpTrajectoryLyapBound 0 i) p) ∧
      (∀ i ∈ pnpIntersectionActive 0,
        pnpInitSafeSet i ⊆ generatedSafeSet pnpIntersectionEnsemble (pnpTrajectoryState 0) i) ∧
      ∀ i ∈ pnpIntersectionActive 0, ∀ j ∈ pnpIntersectionActive 0, i ≠ j →
        Disjoint (pnpInitSafeSet i) (pnpInitSafeSet j) := by
    refine ⟨fun i hi ↦ ⟨pnpEntryPlan i, ?_⟩, fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · have hi4 : i ≠ 4 := hi
      dsimp only [pnpInitSafeSet, pnpTrajectoryState, pnpTrajectoryLyapBound, pnpRollout]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi4, generatedSafeSet_apply]
      exact isFeasibleLocalMPC_pnpEntry i
    · have hi4 : i ≠ 4 := hi
      dsimp only [pnpInitSafeSet]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi4]
    · have hi4 : i ≠ 4 := hi
      have hj4 : j ≠ 4 := hj
      dsimp only [pnpInitSafeSet]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi4,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj4,
        generatedSafeSet_apply, generatedSafeSet_apply]
      change Disjoint (bicycleSafeSetGenerator.gen (pnpEntryState i))
        (bicycleSafeSetGenerator.gen (pnpEntryState j))
      rw [bicycleSafeSetGenerator_gen, bicycleSafeSetGenerator_gen]
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | exact absurd rfl hi4
        | exact absurd rfl hj4
        | (dsimp only [pnpEntryState]
           rw [bicycleSafeRadius_movingBicycleInit, bicycleSafeRadius_movingBicycleInit,
             movingBicycleInit_def, movingBicycleInit_def, bicyclePosMap_vec4, bicyclePosMap_vec4,
             disjoint_closedBall_iff (by norm_num) (by norm_num)]
           exact dist_vec2_gt_of_sq_gt (by norm_num) (by norm_num))
  have hx1_cont : ∀ j : Fin 5, j ≠ 3 → j ≠ 4 →
      pnpTrajectoryState 1 j = (pnpEntryPlan j).toContingencyPlan.contState 1 := by
    intro j _ hj4
    have hFeas0 := (isFeasibleLocalMPC_def _ _ _ _ _ _ _).mp (isFeasibleLocalMPC_pnpEntry j)
    have hShared : (pnpEntryPlan j).nomInput ⟨0, by decide⟩ =
        (pnpEntryPlan j).toContingencyPlan.contInput ⟨0, by decide⟩ := by
      rw [ContingencyMPCPlan.toContingencyPlan_contInput]
      exact hFeas0.2.1 (by decide) (by decide)
    have hCFeas0 := (isFeasibleContingencyPlan_def _ _ _ _ _ _ _).mp hFeas0.2.2.2.2
    have hDyn0 := hCFeas0.2.1 ⟨0, by decide⟩
    have hcast : (⟨0, by decide⟩ : Fin 9).castSucc = 0 := rfl
    have hsucc : (⟨0, by decide⟩ : Fin 9).succ = 1 := rfl
    rw [hcast, hCFeas0.1, hsucc] at hDyn0
    change (if 0 = 0 ∧ j = 4 then pnpEntryState 4
      else (pnpIntersectionEnsemble.agent j).dynamics (pnpEntryState j)
        ((pnpSelectPlan 0 (pnpRollout 0) j).nomInput ⟨0, by decide⟩)) = _
    have hnot : ¬ (0 = 0 ∧ j = 4) := fun h ↦ hj4 h.2
    have hsel : pnpSelectPlan 0 (pnpRollout 0) j = pnpEntryPlan j := by simp [pnpSelectPlan]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hsel, hShared]
    exact hDyn0.symm
  have hJoin :
      ∀ t, ∀ k ∈ pnpIntersectionActive (t + 1) \ pnpIntersectionActive t,
        pnpJoinSafeSet (t + 1) k ⊆
          generatedSafeSet pnpIntersectionEnsemble (pnpTrajectoryState (t + 1)) k ∧
        (∀ j ∈ pnpIntersectionActive (t + 1), j ≠ k →
          Disjoint (pnpJoinSafeSet (t + 1) k)
            (pnpActiveSafeSet pnpIntersectionEnsemble
              (pnpRangeSensingGraph pnpTrajectoryState) pnpIntersectionActive
              pnpInitSafeSet pnpJoinSafeSet pnpTrajectoryState (t + 1) j)) ∧
        ∃ p : ContingencyMPCPlan 4 2 10 9,
          IsFeasibleLocalMPC (pnpIntersectionEnsemble.agent k)
            (pnpIntersectionEnsemble.safeGen k) (pnpIntersectionEnsemble.costs k)
            (pnpTrajectoryState (t + 1) k) (pnpJoinSafeSet (t + 1) k)
            (pnpTrajectoryLyapBound (t + 1) k) p := by
    intro t k hk
    cases t with
    | succ t =>
      simp only [pnpIntersectionActive_succ, Set.sdiff_self, Set.mem_empty_iff_false] at hk
    | zero =>
      have hk4 : k = 4 := by
        rcases hk with ⟨_, hk0⟩
        simp only [pnpIntersectionActive_zero, Set.mem_ofPred_eq, not_not] at hk0
        exact hk0
      subst hk4
      refine ⟨Set.Subset.rfl, fun j hj hj4 ↦ ?_, ⟨pnpEntryPlan 4, ?_⟩⟩
      · have hj3 : j ≠ 3 := hj
        have hjPrev : j ∈ pnpIntersectionActive 0 := hj4
        have hSubGen :
            pnpActiveSafeSet pnpIntersectionEnsemble
              (pnpRangeSensingGraph pnpTrajectoryState) pnpIntersectionActive
              pnpInitSafeSet pnpJoinSafeSet pnpTrajectoryState 1 j ⊆
              generatedSafeSet pnpIntersectionEnsemble (pnpTrajectoryState 1) j := by
          rw [pnpActiveSafeSet_succ_apply]
          simp only [hj, hjPrev, ↓reduceIte]
          exact stepActiveSafeSet_subset_generatedSafeSet _ _ _ _ j
        refine Disjoint.mono_right hSubGen ?_
        rw [pnpJoinSafeSet, generatedSafeSet_apply, generatedSafeSet_apply]
        change Disjoint (bicycleSafeSetGenerator.gen (pnpTrajectoryState 1 4))
          (bicycleSafeSetGenerator.gen (pnpTrajectoryState 1 j))
        rw [hx1_four, hx1_cont j hj3 hj4, bicycleSafeSetGenerator_gen,
          bicycleSafeSetGenerator_gen, bicycleSafeRadius_movingBicycleInit,
          movingBicycleInit_def, bicyclePosMap_vec4]
        have hState1 : ∀ px₀ py₀ : ℝ, |px₀| ≤ 7 → |py₀| ≤ 7 → ∀ ψ₀ : ℝ,
            vec4 (px₀ + (4 / 25) * Real.cos ψ₀) (py₀ + (4 / 25) * Real.sin ψ₀) ψ₀ (3 / 5) ∈
              bicycleStateSet := by
          intro px₀ py₀ hpx hpy ψ₀
          rw [mem_bicycleStateSet_iff, vec4_zero, vec4_one, vec4_three]
          have hc := Real.abs_cos_le_one ψ₀
          have hs := Real.abs_sin_le_one ψ₀
          have hbx : |(4 / 25 : ℝ) * Real.cos ψ₀| ≤ 4 / 25 := by
            rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
          have hby : |(4 / 25 : ℝ) * Real.sin ψ₀| ≤ 4 / 25 := by
            rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
          refine ⟨by linarith [abs_add_le px₀ ((4 / 25) * Real.cos ψ₀)],
            by linarith [abs_add_le py₀ ((4 / 25) * Real.sin ψ₀)], by norm_num, ?_⟩
          have hmem0 :=
            ((isFeasibleContingencyPlan_def _ _ _ _ _ _ _).mp
              ((isFeasibleLocalMPC_def _ _ _ _ _ _ _).mp
                (isFeasibleLocalMPC_pnpEntry 0)).2.2.2.2).2.2.1 ⟨0, by decide⟩
          have hm : (pnpEntryPlan 0).toContingencyPlan.contState 1 ∈ bicycleStateSet := by
            have hm' := hmem0.1
            change (pnpEntryPlan 0).toContingencyPlan.contState 1 ∈
              (kinematicBicycleAgent (pnpRefState 0)).stateSet at hm'
            rwa [kinematicBicycleAgent_stateSet] at hm'
          have heq1 : (pnpEntryPlan 0).toContingencyPlan.contState 1 =
              vec4 (-6 + (4 / 25) * Real.cos 0) (0 + (4 / 25) * Real.sin 0) 0 (3 / 5) :=
            hStepOne (-6) 0 0
          rw [heq1, mem_bicycleStateSet_iff, vec4_three] at hm
          exact hm.2.2.2
        fin_cases j
        · dsimp only [pnpEntryPlan]
          rw [hStepOne,
            bicycleSafeRadius_eq_of_mem_bicycleStateSet
              (hState1 (-6) 0 (by norm_num) (by norm_num) 0),
            vec4_three, bicycleStoppingRadius_three_fifths, bicyclePosMap_vec4,
            disjoint_closedBall_iff (by norm_num) (by norm_num)]
          simp only [Real.cos_zero, Real.sin_zero]
          exact dist_vec2_gt_of_sq_gt (by norm_num) (by norm_num)
        · dsimp only [pnpEntryPlan]
          rw [hStepOne,
            bicycleSafeRadius_eq_of_mem_bicycleStateSet
              (hState1 6 0 (by norm_num) (by norm_num) Real.pi),
            vec4_three, bicycleStoppingRadius_three_fifths, bicyclePosMap_vec4,
            disjoint_closedBall_iff (by norm_num) (by norm_num)]
          simp only [Real.cos_pi, Real.sin_pi]
          exact dist_vec2_gt_of_sq_gt (by norm_num) (by norm_num)
        · dsimp only [pnpEntryPlan]
          rw [hStepOne,
            bicycleSafeRadius_eq_of_mem_bicycleStateSet
              (hState1 0 (-6) (by norm_num) (by norm_num) (Real.pi / 2)),
            vec4_three, bicycleStoppingRadius_three_fifths, bicyclePosMap_vec4,
            disjoint_closedBall_iff (by norm_num) (by norm_num)]
          simp only [Real.cos_pi_div_two, Real.sin_pi_div_two]
          exact dist_vec2_gt_of_sq_gt (by norm_num) (by norm_num)
        · exact absurd rfl hj3
        · exact absurd rfl hj4
      · dsimp only [pnpTrajectoryState, pnpJoinSafeSet, pnpTrajectoryLyapBound, pnpRollout]
        simp only [true_and, ↓reduceIte, generatedSafeSet_apply]
        exact isFeasibleLocalMPC_pnpEntry 4
  have hCont :
      ∀ t, ∀ i ∈ pnpIntersectionActive t ∩ pnpIntersectionActive (t + 1),
        pnpTrajectoryState (t + 1) i =
          (pnpIntersectionEnsemble.agent i).dynamics (pnpTrajectoryState t i)
            (pnpTrajectoryInput t i) ∧
        ((∃ p : ContingencyMPCPlan 4 2 10 9,
            IsFeasibleLocalMPC (pnpIntersectionEnsemble.agent i)
              (pnpIntersectionEnsemble.safeGen i) (pnpIntersectionEnsemble.costs i)
              (pnpTrajectoryState t i)
              (pnpActiveSafeSet pnpIntersectionEnsemble
                (pnpRangeSensingGraph pnpTrajectoryState) pnpIntersectionActive
                pnpInitSafeSet pnpJoinSafeSet pnpTrajectoryState t i)
              (pnpTrajectoryLyapBound t i) p) →
          ∃ p : ContingencyMPCPlan 4 2 10 9,
            IsFeasibleLocalMPC (pnpIntersectionEnsemble.agent i)
              (pnpIntersectionEnsemble.safeGen i) (pnpIntersectionEnsemble.costs i)
              (pnpTrajectoryState t i)
              (pnpActiveSafeSet pnpIntersectionEnsemble
                (pnpRangeSensingGraph pnpTrajectoryState) pnpIntersectionActive
                pnpInitSafeSet pnpJoinSafeSet pnpTrajectoryState t i)
              (pnpTrajectoryLyapBound t i) p ∧
            pnpTrajectoryInput t i =
              p.nomInput ⟨0, pnpIntersectionEnsemble.nomHorizon_pos⟩ ∧
            pnpTrajectoryLyapBound (t + 1) i =
              nextLyapunovBound (pnpIntersectionEnsemble.agent i)
                (pnpIntersectionEnsemble.costs i) (pnpTrajectoryState t i)
                (pnpTrajectoryInput t i) p.toContingencyPlan) := by
    intro t i ⟨hiCur, _⟩
    have hnot04 : ¬ (t = 0 ∧ i = 4) := by
      rintro ⟨rfl, rfl⟩
      exact hiCur rfl
    have hxStep : pnpTrajectoryState (t + 1) i =
        (pnpIntersectionEnsemble.agent i).dynamics (pnpTrajectoryState t i)
          (pnpTrajectoryInput t i) := by
      change (if t = 0 ∧ i = 4 then pnpEntryState 4
        else (pnpIntersectionEnsemble.agent i).dynamics ((pnpRollout t).x i)
          (pnpTrajectoryInput t i)) = _
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot04
    have hjStep : pnpTrajectoryLyapBound (t + 1) i =
        nextLyapunovBound (pnpIntersectionEnsemble.agent i)
          (pnpIntersectionEnsemble.costs i) (pnpTrajectoryState t i)
          (pnpTrajectoryInput t i)
          (pnpSelectPlan t (pnpRollout t) i).toContingencyPlan := by
      change (if t = 0 ∧ i = 4 then _ else _) = _
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot04
    refine ⟨hxStep, fun hex ↦ ⟨pnpSelectPlan t (pnpRollout t) i, ?_, rfl, hjStep⟩⟩
    rw [← pnpRollout_safe_eq t i] at hex ⊢
    cases t with
    | zero =>
      have hi4 : i ≠ 4 := hiCur
      have hsel : pnpSelectPlan 0 (pnpRollout 0) i = pnpEntryPlan i := by simp [pnpSelectPlan]
      rw [hsel]
      dsimp only [pnpTrajectoryState, pnpTrajectoryLyapBound, pnpRollout]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi4, generatedSafeSet_apply]
      exact isFeasibleLocalMPC_pnpEntry i
    | succ s =>
      dsimp only [pnpTrajectoryState, pnpTrajectoryLyapBound] at hex
      have hsel : pnpSelectPlan (s + 1) (pnpRollout (s + 1)) i = Classical.choose hex := by
        dsimp only [pnpSelectPlan]
        simp only [Nat.succ_ne_zero, ↓reduceIte, hex, ↓reduceDIte]
      rw [hsel]
      exact Classical.choose_spec hex
  have hMain :=
    plug_and_play_recursive_feasibility_and_collision_avoidance pnpIntersectionEnsemble
      (pnpRangeSensingGraph pnpTrajectoryState) pnpIntersectionActive pnpInitSafeSet
      pnpJoinSafeSet pnpTrajectoryState pnpTrajectoryInput pnpTrajectoryLyapBound
      hasZeroOriginStageCost_pnp hSense hInit₀ hJoin hCont
  refine ⟨hSchedule, hx1_four, hSense, fun t ↦ ⟨(hMain t).1, fun i hi j hj hij ↦ ?_⟩⟩
  have hDisj := (hMain t).2 i hi j hj hij
  refine ⟨hDisj, ?_⟩
  have hdist := DiscreteAgent.add_bodyRadius_lt_dist_of_disjoint_bodyBall hDisj
  change (kinematicBicycleAgent (pnpRefState i)).bodyRadius +
      (kinematicBicycleAgent (pnpRefState j)).bodyRadius <
    dist ((kinematicBicycleAgent (pnpRefState i)).posMap (pnpTrajectoryState t i))
      ((kinematicBicycleAgent (pnpRefState j)).posMap (pnpTrajectoryState t j)) at hdist
  rw [kinematicBicycleAgent_bodyRadius, kinematicBicycleAgent_bodyRadius,
    kinematicBicycleAgent_posMap, kinematicBicycleAgent_posMap] at hdist
  linarith [bicycleCollisionThreshold_eq.1]

end Papers.arxiv_2608_30874
