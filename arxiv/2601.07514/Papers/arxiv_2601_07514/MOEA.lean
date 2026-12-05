module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Garbelli, "Data-Driven Stochastic
   VRP: Integration of Forecast Duration into Optimization for Utility Workforce Management",
   arXiv:2601.07514 (v1), https://arxiv.org/abs/2601.07514. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.NonDominatedSorting
public import PaperLib.Optimization.Multiobjective.ReferencePointNiching
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Relation
public import Papers.arxiv_2601_07514.ChanceFeasibility

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Multi-Objective KPI Formulation, NSGA-III Niching Selection, and Route Operators

This module formalizes Section 3.2 (`\label{eq:multi_obj}`, `\label{alg:moea-svrp}`) of
`arXiv:2601.07514v1` under standard Lean axioms:

1. **Coherent multi-objective CVRPTW KPIs (`RoutePlan.schedule`, `multiObjVector`,
   `penalizedMultiObjVector`, `moeaPenalizedKPI`, `moeaConformalPenalizedKPI`)**: four-objective
   vector `(travelCost, tardiness, overtime, -served)` derived directly from `(routes, departure)`
   via `scheduleOfRoutes`, buffered route-overflow penalties (`routeBufferOverflow`,
   `fleetBufferOverflow`), and scalarization Pareto efficiency of `stochCVRPTWObjective`
   minimizers (`isEfficient_multiObjVector_of_isMinOn_fixedServed`,
   `isEfficient_multiObjVector_of_isMinOn_stochCVRPTWObjective`).
2. **NSGA-III generational evolution (`moeaGenerationStep`, `moeaRun`)**: generational survivor
   selection wired directly to `Multiobjective.nsga3Select`, cardinality and `frontZero` elitism
   guarantees across generations, and sub-Gaussian, conformal, and time-windowed
   (`windowedEndTime`) chance feasibility of zero-overflow `frontZero` survivors.
3. **Route local-search operators and termination (`swapRoutePositions`, `twoOptRoute`,
   `relocateCustomer`, `IsLocalSearchMove`, `exists_localOptimum_of_finite`,
   `exists_localOptimum_routeSearch`)**: permutation, duplicate-freeness, and `servedCustomers`
   preservation invariants together with finite local-search convergence for Algorithm 1's repair
   loop.

## Source correspondence

From `manuscript.tex` (`arXiv:2601.07514v1`):

- Section 3.2 (lines 301–331, Eqs. 12–15): `RoutePlan.schedule`, `multiObjVector`,
  `isEfficient_multiObjVector_of_isMinOn_fixedServed`,
  `isEfficient_multiObjVector_of_isMinOn_stochCVRPTWObjective`.
- Algorithm 1 `\label{alg:moea-svrp}` (lines 339–359): `routeBufferOverflow`, `fleetBufferOverflow`,
  `penalizedMultiObjVector`, `moeaPenalizedKPI`, `moeaConformalPenalizedKPI`, `moeaGenerationStep`,
  `moeaRun`, `chance_feasible_of_moea_zero_overflow`,
  `chance_feasible_of_moea_conformal_zero_overflow`,
  `windowedEndTime_chance_feasible_of_moea_zero_overflow`, `swapRoutePositions`, `twoOptRoute`,
  `relocateCustomer`, `IsLocalSearchMove`, `exists_localOptimum_of_finite`,
  `exists_localOptimum_routeSearch`.
-/

public section

namespace Papers.arxiv_2601_07514

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-! ### Coherent multi-objective KPI formulation and buffer penalties -/

section MultiObjectiveKPI

/-- Buffered deterministic route overflow `max 0 (routeDeterministicDuration μ t R + buffer - H)`.
-/
noncomputable def routeBufferOverflow {N : Type*} (μ : N → ℝ)
    (t : DepotVertex N → DepotVertex N → ℝ) (buffer H : ℝ) (R : List N) : ℝ :=
  max 0 (routeDeterministicDuration μ t R + buffer - H)

@[simp]
theorem routeBufferOverflow_apply {N : Type*} (μ : N → ℝ)
    (t : DepotVertex N → DepotVertex N → ℝ) (buffer H : ℝ) (R : List N) :
    routeBufferOverflow μ t buffer H R =
      max 0 (routeDeterministicDuration μ t R + buffer - H) := by rfl

/-- Nonnegativity of `routeBufferOverflow`. -/
theorem routeBufferOverflow_nonneg {N : Type*} (μ : N → ℝ)
    (t : DepotVertex N → DepotVertex N → ℝ) (buffer H : ℝ) (R : List N) :
    0 ≤ routeBufferOverflow μ t buffer H R := le_max_left 0 _

/-- Characterization of zero route buffer overflow. -/
theorem routeBufferOverflow_eq_zero_iff {N : Type*} {μ : N → ℝ}
    {t : DepotVertex N → DepotVertex N → ℝ} {buffer H : ℝ} {R : List N} :
    routeBufferOverflow μ t buffer H R = 0 ↔
      routeDeterministicDuration μ t R + buffer ≤ H := by
  simp [routeBufferOverflow_apply]

/-- Characterization of strictly positive route buffer overflow. -/
theorem routeBufferOverflow_pos_iff {N : Type*} {μ : N → ℝ}
    {t : DepotVertex N → DepotVertex N → ℝ} {buffer H : ℝ} {R : List N} :
    0 < routeBufferOverflow μ t buffer H R ↔
      H < routeDeterministicDuration μ t R + buffer := by
  simp [routeBufferOverflow_apply]

/-- Fleet-wide buffered route overflow across vehicles `k : K`. -/
noncomputable def fleetBufferOverflow {N K : Type*} [Fintype K] (net : CVRPTWNetwork N K)
    (μ : N → ℝ) (buffers : K → ℝ) (routes : K → List N) : ℝ :=
  ∑ k : K, routeBufferOverflow μ net.travelTime (buffers k) (net.shiftLimit k) (routes k)

@[simp]
theorem fleetBufferOverflow_apply {N K : Type*} [Fintype K] (net : CVRPTWNetwork N K)
    (μ : N → ℝ) (buffers : K → ℝ) (routes : K → List N) :
    fleetBufferOverflow net μ buffers routes =
      ∑ k : K, routeBufferOverflow μ net.travelTime (buffers k) (net.shiftLimit k)
        (routes k) := by
  rfl

/-- Nonnegativity of `fleetBufferOverflow`. -/
theorem fleetBufferOverflow_nonneg {N K : Type*} [Fintype K] (net : CVRPTWNetwork N K)
    (μ : N → ℝ) (buffers : K → ℝ) (routes : K → List N) :
    0 ≤ fleetBufferOverflow net μ buffers routes :=
  Finset.sum_nonneg fun _ _ ↦ routeBufferOverflow_nonneg _ _ _ _ _

/-- Characterization of zero fleet buffer overflow: every vehicle satisfies its buffered shift
limit. -/
theorem fleetBufferOverflow_eq_zero_iff {N K : Type*} [Fintype K] {net : CVRPTWNetwork N K}
    {μ : N → ℝ} {buffers : K → ℝ} {routes : K → List N} :
    fleetBufferOverflow net μ buffers routes = 0 ↔
      ∀ k : K, routeDeterministicDuration μ net.travelTime (routes k) + buffers k ≤
        net.shiftLimit k := by
  rw [fleetBufferOverflow_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ routeBufferOverflow_nonneg _ _ _ _ _]
  simp only [Finset.mem_univ, forall_true_left, ← routeBufferOverflow_eq_zero_iff]

/-- Canonical `RoutingSchedule` induced by a `RoutePlan` via `scheduleOfRoutes`. -/
noncomputable def RoutePlan.schedule {N K : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (plan : RoutePlan N K) : RoutingSchedule N K :=
  scheduleOfRoutes net μ plan.routes plan.departure

@[simp]
theorem RoutePlan.schedule_apply {N K : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (plan : RoutePlan N K) :
    plan.schedule net μ = scheduleOfRoutes net μ plan.routes plan.departure := by rfl

/-- Coherent four-objective KPI vector `(travelCost, tardiness, overtime, -served)`
evaluated on the schedule and served customer set induced by `plan`. -/
noncomputable def multiObjVector {N K : Type*} [Fintype N] [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (plan : RoutePlan N K) : Fin 4 → ℝ :=
  let sched := plan.schedule net μ
  ![totalArcTravelCost net sched, ∑ i : N, sched.tardiness i,
    ∑ k : K, vehicleOvertime (sched.startTime .endDepot k - sched.startTime .startDepot k)
      (net.shiftLimit k),
    -((plan.servedCustomers).card : ℝ)]

@[simp]
theorem multiObjVector_zero {N K : Type*} [Fintype N] [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (plan : RoutePlan N K) :
    multiObjVector net μ plan 0 = totalArcTravelCost net (plan.schedule net μ) := by rfl

@[simp]
theorem multiObjVector_one {N K : Type*} [Fintype N] [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (plan : RoutePlan N K) :
    multiObjVector net μ plan 1 = ∑ i : N, (plan.schedule net μ).tardiness i := by rfl

@[simp]
theorem multiObjVector_two {N K : Type*} [Fintype N] [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (plan : RoutePlan N K) :
    multiObjVector net μ plan 2 =
      ∑ k : K, vehicleOvertime
        ((plan.schedule net μ).startTime .endDepot k -
          (plan.schedule net μ).startTime .startDepot k)
        (net.shiftLimit k) := by rfl

@[simp]
theorem multiObjVector_three {N K : Type*} [Fintype N] [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (plan : RoutePlan N K) :
    multiObjVector net μ plan 3 = -((plan.servedCustomers).card : ℝ) := by rfl

/-- Buffer-penalized four-objective KPI vector adding `ρ * fleetBufferOverflow` to each coordinate
when routes violate buffered shift limits. -/
noncomputable def penalizedMultiObjVector {N K : Type*} [Fintype N] [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (buffers : K → ℝ) (ρ : ℝ)
    (plan : RoutePlan N K) : Fin 4 → ℝ :=
  fun j ↦ multiObjVector net μ plan j + ρ * fleetBufferOverflow net μ buffers plan.routes

@[simp]
theorem penalizedMultiObjVector_apply {N K : Type*} [Fintype N] [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (buffers : K → ℝ) (ρ : ℝ)
    (plan : RoutePlan N K) (j : Fin 4) :
    penalizedMultiObjVector net μ buffers ρ plan j =
      multiObjVector net μ plan j + ρ * fleetBufferOverflow net μ buffers plan.routes := by rfl

/-- Sub-Gaussian buffer-penalized KPI evaluation. -/
noncomputable def moeaPenalizedKPI {N K : Type*} [Fintype N] [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (σSq : N → ℝ≥0) (α : K → ℝ) (ρ : ℝ)
    (plan : RoutePlan N K) : Fin 4 → ℝ :=
  penalizedMultiObjVector net μ (fun k ↦ subgaussianRouteBuffer σSq (α k) (plan.routes k)) ρ plan

@[simp]
theorem moeaPenalizedKPI_apply {N K : Type*} [Fintype N] [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (σSq : N → ℝ≥0) (α : K → ℝ) (ρ : ℝ)
    (plan : RoutePlan N K) (j : Fin 4) :
    moeaPenalizedKPI net μ σSq α ρ plan j =
      multiObjVector net μ plan j +
        ρ * fleetBufferOverflow net μ
          (fun k ↦ subgaussianRouteBuffer σSq (α k) (plan.routes k)) plan.routes := by rfl

/-- Conformal buffer-penalized KPI evaluation using additive conformal buffers. -/
noncomputable def moeaConformalPenalizedKPI {N K : Type*} [Fintype N] [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ U : N → ℝ) (ρ : ℝ) (plan : RoutePlan N K) : Fin 4 → ℝ :=
  penalizedMultiObjVector net μ (fun k ↦ conformalRouteBuffer U (plan.routes k)) ρ plan

@[simp]
theorem moeaConformalPenalizedKPI_apply {N K : Type*} [Fintype N] [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ U : N → ℝ) (ρ : ℝ) (plan : RoutePlan N K) (j : Fin 4) :
    moeaConformalPenalizedKPI net μ U ρ plan j =
      multiObjVector net μ plan j +
        ρ * fleetBufferOverflow net μ (fun k ↦ conformalRouteBuffer U (plan.routes k))
          plan.routes := by
  rfl

/-- Agreement between sub-Gaussian buffer-penalized KPI and raw `multiObjVector` when fleet
buffer overflow is zero. -/
theorem moeaPenalizedKPI_eq_multiObjVector_of_zero_overflow {N K : Type*} [Fintype N]
    [Fintype K] [DecidableEq N] (net : CVRPTWNetwork N K) (μ : N → ℝ) (σSq : N → ℝ≥0)
    (α : K → ℝ) (ρ : ℝ) (plan : RoutePlan N K)
    (hzero : fleetBufferOverflow net μ
      (fun k ↦ subgaussianRouteBuffer σSq (α k) (plan.routes k)) plan.routes = 0) :
    moeaPenalizedKPI net μ σSq α ρ plan = multiObjVector net μ plan := by
  ext j; rw [moeaPenalizedKPI_apply, hzero, mul_zero, add_zero]

/-- Agreement between conformal buffer-penalized KPI and raw `multiObjVector` when conformal
fleet buffer overflow is zero. -/
theorem moeaConformalPenalizedKPI_eq_multiObjVector_of_zero_overflow {N K : Type*} [Fintype N]
    [Fintype K] [DecidableEq N] (net : CVRPTWNetwork N K) (μ U : N → ℝ) (ρ : ℝ)
    (plan : RoutePlan N K)
    (hzero : fleetBufferOverflow net μ (fun k ↦ conformalRouteBuffer U (plan.routes k))
      plan.routes = 0) :
    moeaConformalPenalizedKPI net μ U ρ plan = multiObjVector net μ plan := by
  ext j; rw [moeaConformalPenalizedKPI_apply, hzero, mul_zero, add_zero]

/-- Any minimizer `planStar` of `stochCVRPTWObjective net lam` over plans `S` with fixed served
customer count (`p.servedCustomers.card = planStar.servedCustomers.card`) and bounded planned span
at `planStar` is Pareto efficient for `multiObjVector net μ` when `0 < lam`. -/
theorem isEfficient_multiObjVector_of_isMinOn_fixedServed {N K : Type*} [Fintype N]
    [Fintype K] [DecidableEq N] {net : CVRPTWNetwork N K} {μ : N → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {S : Set (RoutePlan N K)} {planStar : RoutePlan N K}
    (hStar : planStar ∈ S)
    (hserved : ∀ p ∈ S, p.servedCustomers.card = planStar.servedCustomers.card)
    (hspan : HasBoundedPlannedSpan net (planStar.schedule net μ))
    (hmin : IsMinOn (fun p ↦ stochCVRPTWObjective net lam (p.schedule net μ)) S planStar) :
    Multiobjective.IsEfficient S (multiObjVector net μ) planStar := by
  have hw : ∀ j : Fin 4, 0 < (![1, lam, 1, 1] : Fin 4 → ℝ) j := fun j ↦ by
    fin_cases j <;> simp [hlam]
  refine Multiobjective.isEfficient_of_isMinOn_weightedObj hStar hw fun p hp ↦ ?_
  have hover_nonneg : ∀ q : RoutePlan N K,
      0 ≤ ∑ k : K, vehicleOvertime
        ((q.schedule net μ).startTime .endDepot k -
          (q.schedule net μ).startTime .startDepot k)
        (net.shiftLimit k) := fun q ↦
    Finset.sum_nonneg fun k _ ↦ by rw [vehicleOvertime_apply]; exact le_max_left 0 _
  have hover_star :
      (∑ k : K, vehicleOvertime
        ((planStar.schedule net μ).startTime .endDepot k -
          (planStar.schedule net μ).startTime .startDepot k)
        (net.shiftLimit k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦
      vehicleOvertime_eq_zero_iff.mpr (hasBoundedPlannedSpan_iff.mp hspan k)
  have heval : ∀ q : RoutePlan N K,
      Multiobjective.weightedObj ![1, lam, 1, 1] (multiObjVector net μ) q =
        stochCVRPTWObjective net lam (q.schedule net μ) +
          (∑ k : K, vehicleOvertime
            ((q.schedule net μ).startTime .endDepot k -
              (q.schedule net μ).startTime .startDepot k)
            (net.shiftLimit k)) -
          (q.servedCustomers.card : ℝ) := fun q ↦ by
    simp only [Multiobjective.weightedObj_apply, Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, multiObjVector_zero,
      multiObjVector_one, multiObjVector_two, multiObjVector_three, stochCVRPTWObjective_apply]
    ring
  change Multiobjective.weightedObj ![1, lam, 1, 1] (multiObjVector net μ) planStar ≤
    Multiobjective.weightedObj ![1, lam, 1, 1] (multiObjVector net μ) p
  rw [heval planStar, heval p, hover_star, add_zero, hserved p hp]
  have hmin_p : stochCVRPTWObjective net lam (planStar.schedule net μ) ≤
      stochCVRPTWObjective net lam (p.schedule net μ) := hmin hp
  have hov_p := hover_nonneg p
  linarith [hmin_p, hov_p]

/-- Any minimizer of the single-objective penalized cost `stochCVRPTWObjective net lam` over
complete, span-feasible plans `S` is Pareto efficient for `multiObjVector net μ` when `0 < lam`. -/
theorem isEfficient_multiObjVector_of_isMinOn_stochCVRPTWObjective {N K : Type*} [Fintype N]
    [Fintype K] [DecidableEq N] {net : CVRPTWNetwork N K} {μ : N → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {S : Set (RoutePlan N K)} {planStar : RoutePlan N K}
    (hStar : planStar ∈ S) (hcov : ∀ p ∈ S, p.servedCustomers = Finset.univ)
    (hspan : ∀ p ∈ S, HasBoundedPlannedSpan net (p.schedule net μ))
    (hmin : IsMinOn (fun p ↦ stochCVRPTWObjective net lam (p.schedule net μ)) S planStar) :
    Multiobjective.IsEfficient S (multiObjVector net μ) planStar :=
  isEfficient_multiObjVector_of_isMinOn_fixedServed hlam hStar
    (fun p hp ↦ by rw [hcov p hp, hcov planStar hStar]) (hspan planStar hStar) hmin

end MultiObjectiveKPI

/-! ### NSGA-III generational loop, chance feasibility, and route operators -/

section NSGA3AndOperators

/-- One generation step of the evolutionary multi-objective loop selecting `μ` survivors from
`P ∪ O` via `Multiobjective.nsga3Select`. -/
noncomputable def moeaGenerationStep {X : Type*} {m : ℕ} [DecidableEq X]
    (P O : Finset X) (F : X → Fin m → ℝ)
    (Rset : Finset (EuclideanSpace ℝ (Fin m))) (μ : ℕ) : Finset X :=
  Multiobjective.nsga3Select (P ∪ O) F Rset μ

@[simp]
theorem moeaGenerationStep_apply {X : Type*} {m : ℕ} [DecidableEq X]
    (P O : Finset X) (F : X → Fin m → ℝ)
    (Rset : Finset (EuclideanSpace ℝ (Fin m))) (μ : ℕ) :
    moeaGenerationStep P O F Rset μ = Multiobjective.nsga3Select (P ∪ O) F Rset μ := by rfl

/-- Every survivor selected by `moeaGenerationStep P O F Rset μ` comes from `P ∪ O`. -/
theorem moeaGenerationStep_subset {X : Type*} {m : ℕ} [DecidableEq X]
    (P O : Finset X) (F : X → Fin m → ℝ)
    (Rset : Finset (EuclideanSpace ℝ (Fin m))) (μ : ℕ) :
    moeaGenerationStep P O F Rset μ ⊆ P ∪ O :=
  Multiobjective.nsga3Select_subset (P ∪ O) F Rset μ

/-- Cardinality of a single MOEA generation equals `min μ (P ∪ O).card`. -/
theorem card_moeaGenerationStep {X : Type*} {m : ℕ} [DecidableEq X]
    (P O : Finset X) (F : X → Fin m → ℝ)
    (Rset : Finset (EuclideanSpace ℝ (Fin m))) (μ : ℕ) :
    (moeaGenerationStep P O F Rset μ).card = min μ (P ∪ O).card :=
  Multiobjective.card_nsga3Select (P ∪ O) F Rset μ

/-- Front-zero elitism for a single MOEA generation step: whenever `μ` accommodates the first
non-dominated front of `P ∪ O`, every individual in `Multiobjective.frontZero (P ∪ O) F`
survives `moeaGenerationStep P O F Rset μ`. -/
theorem frontZero_subset_moeaGenerationStep {X : Type*} {m : ℕ} [DecidableEq X]
    {P O : Finset X} {F : X → Fin m → ℝ}
    {Rset : Finset (EuclideanSpace ℝ (Fin m))} {μ : ℕ}
    (hμ : (Multiobjective.frontZero (P ∪ O) F).card ≤ μ) :
    Multiobjective.frontZero (P ∪ O) F ⊆ moeaGenerationStep P O F Rset μ :=
  Multiobjective.frontZero_subset_nsga3Select hμ

/-- Exact preservation of the first non-dominated front across one MOEA generation step whenever
`(Multiobjective.frontZero (P ∪ O) F).card ≤ μ`. -/
theorem frontZero_moeaGenerationStep_eq_of_le {X : Type*} {m : ℕ} [DecidableEq X]
    {P O : Finset X} {F : X → Fin m → ℝ}
    {Rset : Finset (EuclideanSpace ℝ (Fin m))} {μ : ℕ}
    (hμ : (Multiobjective.frontZero (P ∪ O) F).card ≤ μ) :
    Multiobjective.frontZero (moeaGenerationStep P O F Rset μ) F =
      Multiobjective.frontZero (P ∪ O) F :=
  Multiobjective.frontZero_nsga3Select_eq_of_le hμ

/-- Iterated generational loop of Algorithm 1: starting from initial population `P₀`, step
`t + 1` applies `moeaGenerationStep` to `P_t`, offspring `offspring t P_t`, and adaptive
reference set `adaptRefs t P_t` with survivor budget `μ`. -/
@[expose]
noncomputable def moeaRun {X : Type*} {m : ℕ} [DecidableEq X]
    (P₀ : Finset X) (offspring : ℕ → Finset X → Finset X) (F : X → Fin m → ℝ)
    (adaptRefs : ℕ → Finset X → Finset (EuclideanSpace ℝ (Fin m))) (μ : ℕ) : ℕ → Finset X
  | 0 => P₀
  | t + 1 =>
      let Pt := moeaRun P₀ offspring F adaptRefs μ t
      moeaGenerationStep Pt (offspring t Pt) F (adaptRefs t Pt) μ

@[simp]
theorem moeaRun_zero {X : Type*} {m : ℕ} [DecidableEq X]
    (P₀ : Finset X) (offspring : ℕ → Finset X → Finset X) (F : X → Fin m → ℝ)
    (adaptRefs : ℕ → Finset X → Finset (EuclideanSpace ℝ (Fin m))) (μ : ℕ) :
    moeaRun P₀ offspring F adaptRefs μ 0 = P₀ := rfl

@[simp]
theorem moeaRun_succ {X : Type*} {m : ℕ} [DecidableEq X]
    (P₀ : Finset X) (offspring : ℕ → Finset X → Finset X) (F : X → Fin m → ℝ)
    (adaptRefs : ℕ → Finset X → Finset (EuclideanSpace ℝ (Fin m))) (μ t : ℕ) :
    moeaRun P₀ offspring F adaptRefs μ (t + 1) =
      moeaGenerationStep (moeaRun P₀ offspring F adaptRefs μ t)
        (offspring t (moeaRun P₀ offspring F adaptRefs μ t)) F
        (adaptRefs t (moeaRun P₀ offspring F adaptRefs μ t)) μ := rfl

/-- Population cardinality at generation `t + 1` of `moeaRun`. -/
theorem card_moeaRun_succ {X : Type*} {m : ℕ} [DecidableEq X]
    (P₀ : Finset X) (offspring : ℕ → Finset X → Finset X) (F : X → Fin m → ℝ)
    (adaptRefs : ℕ → Finset X → Finset (EuclideanSpace ℝ (Fin m))) (μ t : ℕ) :
    (moeaRun P₀ offspring F adaptRefs μ (t + 1)).card =
      min μ (moeaRun P₀ offspring F adaptRefs μ t ∪
        offspring t (moeaRun P₀ offspring F adaptRefs μ t)).card :=
  card_moeaGenerationStep _ _ _ _ _

/-- Population cardinality bound `(moeaRun ... (t + 1)).card ≤ μ`. -/
theorem card_moeaRun_succ_le {X : Type*} {m : ℕ} [DecidableEq X]
    (P₀ : Finset X) (offspring : ℕ → Finset X → Finset X) (F : X → Fin m → ℝ)
    (adaptRefs : ℕ → Finset X → Finset (EuclideanSpace ℝ (Fin m))) (μ t : ℕ) :
    (moeaRun P₀ offspring F adaptRefs μ (t + 1)).card ≤ μ := by
  rw [card_moeaRun_succ]
  exact min_le_left _ _

/-- Exact population cardinality preservation: if `μ ≤ P₀.card`, then every subsequent
generation `t + 1` of `moeaRun` has cardinality exactly `μ`. -/
theorem card_moeaRun_succ_eq_of_le {X : Type*} {m : ℕ} [DecidableEq X]
    (P₀ : Finset X) (offspring : ℕ → Finset X → Finset X) (F : X → Fin m → ℝ)
    (adaptRefs : ℕ → Finset X → Finset (EuclideanSpace ℝ (Fin m))) {μ : ℕ}
    (hP₀ : μ ≤ P₀.card) (t : ℕ) :
    (moeaRun P₀ offspring F adaptRefs μ (t + 1)).card = μ := by
  have hge : ∀ k : ℕ, μ ≤ (moeaRun P₀ offspring F adaptRefs μ k).card := by
    intro k
    induction k with
    | zero => exact hP₀
    | succ k ih =>
      rw [card_moeaRun_succ]
      exact le_min le_rfl (ih.trans (Finset.card_le_card Finset.subset_union_left))
  rw [card_moeaRun_succ]
  exact min_eq_left ((hge t).trans (Finset.card_le_card Finset.subset_union_left))

/-- Set invariance across generations of `moeaRun`: if `P₀ ⊆ S` and `offspring` maps subsets of
`S` into `S`, then every generation `moeaRun ... t` remains inside `S`. -/
theorem moeaRun_subset_of_closed {X : Type*} {m : ℕ} [DecidableEq X]
    {S : Set X} (P₀ : Finset X) (offspring : ℕ → Finset X → Finset X) (F : X → Fin m → ℝ)
    (adaptRefs : ℕ → Finset X → Finset (EuclideanSpace ℝ (Fin m))) (μ : ℕ)
    (hP₀ : (P₀ : Set X) ⊆ S)
    (hoff : ∀ k (P : Finset X), (P : Set X) ⊆ S → (offspring k P : Set X) ⊆ S) (t : ℕ) :
    (moeaRun P₀ offspring F adaptRefs μ t : Set X) ⊆ S := by
  induction t with
  | zero => exact hP₀
  | succ k ih =>
    intro x hx
    have hsub := moeaGenerationStep_subset (moeaRun P₀ offspring F adaptRefs μ k)
      (offspring k (moeaRun P₀ offspring F adaptRefs μ k)) F
      (adaptRefs k (moeaRun P₀ offspring F adaptRefs μ k)) μ hx
    rcases Finset.mem_union.mp hsub with hxP | hxO
    · exact ih hxP
    · exact hoff k _ ih hxO

/-- One-step front-zero preservation in `moeaRun` when `μ` accommodates the combined first front.
-/
theorem frontZero_moeaRun_succ_eq_of_le {X : Type*} {m : ℕ} [DecidableEq X]
    (P₀ : Finset X) (offspring : ℕ → Finset X → Finset X) (F : X → Fin m → ℝ)
    (adaptRefs : ℕ → Finset X → Finset (EuclideanSpace ℝ (Fin m))) {μ t : ℕ}
    (hμ : (Multiobjective.frontZero
      (moeaRun P₀ offspring F adaptRefs μ t ∪
        offspring t (moeaRun P₀ offspring F adaptRefs μ t)) F).card ≤ μ) :
    Multiobjective.frontZero (moeaRun P₀ offspring F adaptRefs μ (t + 1)) F =
      Multiobjective.frontZero
        (moeaRun P₀ offspring F adaptRefs μ t ∪
          offspring t (moeaRun P₀ offspring F adaptRefs μ t)) F :=
  frontZero_moeaGenerationStep_eq_of_le hμ

private lemma exists_mem_or_dom_frontZero_step {X : Type*} {m : ℕ} [DecidableEq X]
    {P O : Finset X} {F : X → Fin m → ℝ}
    {Rset : Finset (EuclideanSpace ℝ (Fin m))} {μ : ℕ}
    (hμ : (Multiobjective.frontZero (P ∪ O) F).card ≤ μ) {x : X} (hx : x ∈ P ∪ O) :
    x ∈ Multiobjective.frontZero (moeaGenerationStep P O F Rset μ) F ∨
      ∃ y ∈ Multiobjective.frontZero (moeaGenerationStep P O F Rset μ) F, F y < F x := by
  rw [frontZero_moeaGenerationStep_eq_of_le hμ]
  by_cases hmem : x ∈ Multiobjective.frontZero (P ∪ O) F
  · exact Or.inl hmem
  · exact Or.inr (Multiobjective.exists_dom_in_frontZero hx hmem)

/-- Multi-generation front-zero domination invariance in `moeaRun`: for any `s < t`, if every
intermediate generation accommodates its combined first front within `μ`, then every individual
`x` in generation `s` (or its offspring) either lies in `frontZero (P_t) F` or is strictly
dominated by some individual in `frontZero (P_t) F`. -/
theorem exists_mem_or_dom_frontZero_moeaRun {X : Type*} {m : ℕ} [DecidableEq X]
    (P₀ : Finset X) (offspring : ℕ → Finset X → Finset X) (F : X → Fin m → ℝ)
    (adaptRefs : ℕ → Finset X → Finset (EuclideanSpace ℝ (Fin m))) (μ : ℕ)
    {s t : ℕ} (hst : s < t)
    (hμ : ∀ k, s ≤ k → k < t →
      (Multiobjective.frontZero
        (moeaRun P₀ offspring F adaptRefs μ k ∪
          offspring k (moeaRun P₀ offspring F adaptRefs μ k)) F).card ≤ μ)
    {x : X}
    (hx : x ∈ moeaRun P₀ offspring F adaptRefs μ s ∪
      offspring s (moeaRun P₀ offspring F adaptRefs μ s)) :
    x ∈ Multiobjective.frontZero (moeaRun P₀ offspring F adaptRefs μ t) F ∨
      ∃ y ∈ Multiobjective.frontZero (moeaRun P₀ offspring F adaptRefs μ t) F, F y < F x := by
  induction t with
  | zero => exact False.elim (Nat.not_lt_zero s hst)
  | succ k ih =>
    have hμk := hμ k (Nat.lt_succ_iff.mp hst) (Nat.lt_succ_self k)
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hst) with rfl | hsk
    · exact exists_mem_or_dom_frontZero_step hμk hx
    · have ihk := ih hsk fun j h1 h2 ↦ hμ j h1 (h2.trans (Nat.lt_succ_self k))
      rcases ihk with hxk | ⟨z, hz, hzx⟩
      · exact exists_mem_or_dom_frontZero_step hμk
          (Finset.mem_union_left _ (Multiobjective.frontZero_subset _ _ hxk))
      · rcases exists_mem_or_dom_frontZero_step hμk
            (Finset.mem_union_left _ (Multiobjective.frontZero_subset _ _ hz)) with hzk1 | ⟨y, hy,
              hyz⟩
        · exact Or.inr ⟨z, hzk1, hzx⟩
        · exact Or.inr ⟨y, hy, hyz.trans hzx⟩

/-- No regression across `moeaRun` generations: for any `s ≤ t`, no individual in generation `s`
can strictly dominate any member of `frontZero (moeaRun ... t) F`. -/
theorem not_lt_frontZero_moeaRun {X : Type*} {m : ℕ} [DecidableEq X]
    (P₀ : Finset X) (offspring : ℕ → Finset X → Finset X) (F : X → Fin m → ℝ)
    (adaptRefs : ℕ → Finset X → Finset (EuclideanSpace ℝ (Fin m))) (μ : ℕ)
    {s t : ℕ} (hst : s ≤ t)
    (hμ : ∀ k, s ≤ k → k < t →
      (Multiobjective.frontZero
        (moeaRun P₀ offspring F adaptRefs μ k ∪
          offspring k (moeaRun P₀ offspring F adaptRefs μ k)) F).card ≤ μ)
    {x y : X} (hx : x ∈ moeaRun P₀ offspring F adaptRefs μ s)
    (hy : y ∈ Multiobjective.frontZero (moeaRun P₀ offspring F adaptRefs μ t) F) :
    ¬ F x < F y := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact (Multiobjective.mem_frontZero_iff.mp hy).2 x hx
  · rcases exists_mem_or_dom_frontZero_moeaRun P₀ offspring F adaptRefs μ hlt hμ
      (Finset.mem_union_left _ hx) with hxf | ⟨z, hz, hzx⟩
    · exact Multiobjective.frontZero_antichain _ F x hxf y hy
    · intro hxy
      exact Multiobjective.frontZero_antichain _ F z hz y hy (hzx.trans hxy)

/-- Persistent non-dominated members in `moeaRun`: if `x ∈ frontZero P₀ F` is not strictly
dominated by any offspring generated before step `t`, then `x` stays in
`frontZero (moeaRun ... t) F`. -/
theorem mem_frontZero_moeaRun_of_not_dom {X : Type*} {m : ℕ} [DecidableEq X]
    (P₀ : Finset X) (offspring : ℕ → Finset X → Finset X) (F : X → Fin m → ℝ)
    (adaptRefs : ℕ → Finset X → Finset (EuclideanSpace ℝ (Fin m))) (μ t : ℕ)
    (hμ : ∀ k < t,
      (Multiobjective.frontZero
        (moeaRun P₀ offspring F adaptRefs μ k ∪
          offspring k (moeaRun P₀ offspring F adaptRefs μ k)) F).card ≤ μ)
    {x : X} (hx₀ : x ∈ Multiobjective.frontZero P₀ F)
    (hno : ∀ k < t, ∀ z ∈ offspring k (moeaRun P₀ offspring F adaptRefs μ k), ¬ F z < F x) :
    x ∈ Multiobjective.frontZero (moeaRun P₀ offspring F adaptRefs μ t) F := by
  induction t with
  | zero => simpa using hx₀
  | succ k ih =>
    have hkx := ih (fun j hj ↦ hμ j (hj.trans (Nat.lt_succ_self k)))
      (fun j hj ↦ hno j (hj.trans (Nat.lt_succ_self k)))
    have hμk := hμ k (Nat.lt_succ_self k)
    change x ∈ Multiobjective.frontZero
      (moeaGenerationStep (moeaRun P₀ offspring F adaptRefs μ k)
        (offspring k (moeaRun P₀ offspring F adaptRefs μ k)) F
        (adaptRefs k (moeaRun P₀ offspring F adaptRefs μ k)) μ) F
    rw [frontZero_moeaGenerationStep_eq_of_le hμk, Multiobjective.mem_frontZero_iff]
    refine ⟨Finset.mem_union_left _ (Multiobjective.frontZero_subset _ _ hkx), fun v hv hlt ↦ ?_⟩
    rcases Finset.mem_union.mp hv with hvP | hvO
    · exact (Multiobjective.mem_frontZero_iff.mp hkx).2 v hvP hlt
    · exact hno k (Nat.lt_succ_self k) v hvO hlt

/-- Chance feasibility of zero-overflow surviving evolutionary policies: any individual in
`frontZero` under `moeaPenalizedKPI` with zero sub-Gaussian fleet buffer overflow satisfies
`IsFleetChanceFeasible`, is Pareto efficient on `pop`, and agrees with raw `multiObjVector`. -/
theorem chance_feasible_of_moea_zero_overflow {N K Ω : Type*} [Fintype N] [Fintype K]
    [DecidableEq N] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {net : CVRPTWNetwork N K} {μ : N → ℝ} {ε : N → Ω → ℝ} {σSq : N → ℝ≥0} {α : K → ℝ}
    {ρ : ℝ} {pop : Finset (RoutePlan N K)} {plan : RoutePlan N K}
    (h_front : plan ∈ Multiobjective.frontZero pop (moeaPenalizedKPI net μ σSq α ρ))
    (h_zero : fleetBufferOverflow net μ
      (fun k ↦ subgaussianRouteBuffer σSq (α k) (plan.routes k)) plan.routes = 0)
    (h_nodup : ∀ k : K, (plan.routes k).Nodup) (h_indep : iIndepFun ε P)
    (h_subG : ∀ (k : K), ∀ i ∈ plan.routes k, HasSubgaussianMGF (ε i) (σSq i) P)
    (hα : ∀ k : K, α k ∈ Set.Ioc 0 1) :
    IsFleetChanceFeasible P net (serviceDuration μ ε) α plan.routes ∧
      Multiobjective.IsEfficient (pop : Set _) (moeaPenalizedKPI net μ σSq α ρ) plan ∧
      moeaPenalizedKPI net μ σSq α ρ plan = multiObjVector net μ plan := by
  have hbuf := fleetBufferOverflow_eq_zero_iff.mp h_zero
  refine ⟨fleet_chance_feasibility_of_subgaussian_buffers h_nodup h_indep h_subG hα fun k ↦ ?_,
    Multiobjective.mem_frontZero_iff_isEfficient.mp h_front,
    moeaPenalizedKPI_eq_multiObjVector_of_zero_overflow net μ σSq α ρ plan h_zero⟩
  simpa only [routeDeterministicDuration_apply] using hbuf k

/-- Chance feasibility of zero-overflow surviving evolutionary policies under conformal buffers:
any individual in `frontZero` under `moeaConformalPenalizedKPI` with zero conformal fleet buffer
overflow satisfies `IsFleetChanceFeasible` (under Bonferroni individual calibration), is Pareto
efficient on `pop`, and agrees with raw `multiObjVector`. -/
theorem chance_feasible_of_moea_conformal_zero_overflow {N K Ω : Type*} [Fintype N] [Fintype K]
    [DecidableEq N] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {net : CVRPTWNetwork N K} {S : N → Ω → ℝ} {μ U : N → ℝ} {α : K → ℝ} {ρ : ℝ}
    {pop : Finset (RoutePlan N K)} {plan : RoutePlan N K}
    (h_front : plan ∈ Multiobjective.frontZero pop (moeaConformalPenalizedKPI net μ U ρ))
    (h_zero : fleetBufferOverflow net μ
      (fun k ↦ conformalRouteBuffer U (plan.routes k)) plan.routes = 0)
    (h_meas : ∀ k : K, ∀ i ∈ plan.routes k, AEMeasurable (S i) P)
    (hα : ∀ k : K, 0 ≤ α k)
    (h_cov : ∀ k : K, ∀ i ∈ plan.routes k,
      1 - α k / ((plan.routes k).length : ℝ) ≤ P.real {ω | S i ω ≤ μ i + U i}) :
    IsFleetChanceFeasible P net S α plan.routes ∧
      Multiobjective.IsEfficient (pop : Set _) (moeaConformalPenalizedKPI net μ U ρ) plan ∧
      moeaConformalPenalizedKPI net μ U ρ plan = multiObjVector net μ plan := by
  have hbuf := fleetBufferOverflow_eq_zero_iff.mp h_zero
  refine ⟨isFleetChanceFeasible_iff.mpr fun k ↦ ?_,
    Multiobjective.mem_frontZero_iff_isEfficient.mp h_front,
    moeaConformalPenalizedKPI_eq_multiObjVector_of_zero_overflow net μ U ρ plan h_zero⟩
  by_cases hne : plan.routes k = []
  · rw [isRouteChanceFeasible_iff, hne]
    have hdet : net.travelTime .startDepot .endDepot ≤ net.shiftLimit k := by
      simpa [hne, routeDeterministicDuration_apply] using hbuf k
    have huniv :
        {ω : Ω | stochasticRouteDuration S net.travelTime [] ω ≤ net.shiftLimit k} = Set.univ := by
      ext ω
      simp [stochasticRouteDuration_apply, hdet]
    rw [huniv, probReal_univ]
    linarith [hα k]
  · exact route_chance_feasibility_of_conformal_buffer hne (h_meas k) (h_cov k) (hbuf k)

/-- Time-window-clamped shift-span chance feasibility for zero-overflow surviving evolutionary
policies: when every vehicle route satisfies `IsRouteNoWait` almost surely under `plan.departure`,
every `frontZero` survivor with zero sub-Gaussian fleet buffer overflow achieves `1 - α k`
probability for `windowedEndTime - plan.departure k ≤ net.shiftLimit k`. -/
theorem windowedEndTime_chance_feasible_of_moea_zero_overflow {N K Ω : Type*} [Fintype N]
    [Fintype K] [DecidableEq N] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {net : CVRPTWNetwork N K} {μ : N → ℝ} {ε : N → Ω → ℝ} {σSq : N → ℝ≥0} {α : K → ℝ}
    {ρ : ℝ} {pop : Finset (RoutePlan N K)} {plan : RoutePlan N K}
    (h_front : plan ∈ Multiobjective.frontZero pop (moeaPenalizedKPI net μ σSq α ρ))
    (h_zero : fleetBufferOverflow net μ
      (fun k ↦ subgaussianRouteBuffer σSq (α k) (plan.routes k)) plan.routes = 0)
    (h_nodup : ∀ k : K, (plan.routes k).Nodup) (h_indep : iIndepFun ε P)
    (h_subG : ∀ (k : K), ∀ i ∈ plan.routes k, HasSubgaussianMGF (ε i) (σSq i) P)
    (hα : ∀ k : K, α k ∈ Set.Ioc 0 1)
    (h_noWait : ∀ k : K, ∀ᵐ ω ∂P,
      IsRouteNoWait net (fun i ↦ serviceDuration μ ε i ω) (plan.departure k) (plan.routes k)) :
    (∀ k : K, 1 - α k ≤
      P.real {ω | windowedEndTime net (fun i ↦ serviceDuration μ ε i ω) (plan.departure k)
        (plan.routes k) - plan.departure k ≤ net.shiftLimit k}) ∧
      Multiobjective.IsEfficient (pop : Set _) (moeaPenalizedKPI net μ σSq α ρ) plan ∧
      moeaPenalizedKPI net μ σSq α ρ plan = multiObjVector net μ plan := by
  have hbuf := fleetBufferOverflow_eq_zero_iff.mp h_zero
  refine ⟨fun k ↦ ?_, Multiobjective.mem_frontZero_iff_isEfficient.mp h_front,
    moeaPenalizedKPI_eq_multiObjVector_of_zero_overflow net μ σSq α ρ plan h_zero⟩
  refine windowedEndTime_chance_feasibility_of_ae_noWait k (plan.departure k) (h_nodup k)
    h_indep (h_subG k) (hα k) (h_noWait k) ?_
  simpa only [routeDeterministicDuration_apply] using hbuf k

/-- Intra-route swap operator exchanging positions `p` and `q` when in bounds. -/
def swapRoutePositions {N : Type*} (p q : ℕ) (R : List N) : List N :=
  if hp : p < R.length then
    if hq : q < R.length then (R.set p R[q]).set q R[p] else R
  else R

theorem swapRoutePositions_def {N : Type*} (p q : ℕ) (R : List N) :
    swapRoutePositions p q R =
      if hp : p < R.length then
        if hq : q < R.length then (R.set p R[q]).set q R[p] else R
      else R := by
  rfl

@[simp]
theorem swapRoutePositions_nil {N : Type*} (p q : ℕ) :
    swapRoutePositions p q ([] : List N) = [] := by
  rfl

/-- Permutation invariance: swapping two in-bounds positions preserves the multiset of
customers on route `R`. -/
theorem swapRoutePositions_perm {N : Type*} (p q : ℕ) (R : List N) :
    (swapRoutePositions p q R).Perm R := by
  by_cases hp : p < R.length
  · by_cases hq : q < R.length
    · simp only [swapRoutePositions, hp, hq, ↓reduceDIte]
      let σ : Equiv.Perm (Fin R.length) := Equiv.swap ⟨p, hp⟩ ⟨q, hq⟩
      let L' : List N := (List.finRange R.length).map fun i : Fin R.length ↦ R[(σ i : ℕ)]
      have heq : (R.set p R[q]).set q R[p] = L' := by
        refine List.ext_getElem (by simp [L']) fun i hi₁ hi₂ ↦ ?_
        have hi : i < R.length := by simpa [L'] using hi₂
        simp only [L', List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        by_cases hqi : q = i
        · subst hqi
          simp only [List.getElem_set_self, σ, Equiv.swap_apply_right, Fin.val_mk]
        · by_cases hpi : p = i
          · subst hpi
            have hpq : (⟨p, hp⟩ : Fin R.length) ≠ ⟨q, hq⟩ := fun h ↦
              hqi (congrArg Fin.val h).symm
            rw [List.getElem_set_ne hqi (by simpa using hp), List.getElem_set_self]
            simp [σ, Equiv.swap_apply_left]
          · rw [List.getElem_set_ne hqi (by simpa using hi),
              List.getElem_set_ne hpi (by simpa using hi)]
            have hne₁ : (⟨i, hi⟩ : Fin R.length) ≠ ⟨p, hp⟩ := fun h ↦
              hpi (congrArg Fin.val h).symm
            have hne₂ : (⟨i, hi⟩ : Fin R.length) ≠ ⟨q, hq⟩ := fun h ↦
              hqi (congrArg Fin.val h).symm
            simp [σ, Equiv.swap_apply_of_ne_of_ne hne₁ hne₂]
      have hfin : ((List.finRange R.length).map σ).Perm (List.finRange R.length) := by
        refine (List.perm_ext_iff_of_nodup
          ((List.nodup_finRange R.length).map σ.injective) (List.nodup_finRange R.length)).mpr
          fun x ↦ ?_
        simp only [List.mem_map, List.mem_finRange, true_and]
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨σ.symm x, σ.apply_symm_apply x⟩⟩
      have hR : R = (List.finRange R.length).map fun i : Fin R.length ↦ R[(i : ℕ)] :=
        List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      rw [heq]; conv_rhs => rw [hR]
      simpa only [L', List.map_map, Function.comp_def] using
        hfin.map (fun i : Fin R.length ↦ R[(i : ℕ)])
    · simp [swapRoutePositions, hp, hq]
  · simp [swapRoutePositions, hp]

/-- Duplicate-freeness preservation under `swapRoutePositions`. -/
theorem swapRoutePositions_nodup {N : Type*} (p q : ℕ) {R : List N} (hR : R.Nodup) :
    (swapRoutePositions p q R).Nodup :=
  (swapRoutePositions_perm p q R).nodup_iff.mpr hR

/-- Intra-route 2-opt segment-reversal operator on sub-list `[p, q]`. -/
def twoOptRoute {N : Type*} (p q : ℕ) (R : List N) : List N :=
  if p ≤ q ∧ q < R.length then
    R.take p ++ ((R.drop p).take (q + 1 - p)).reverse ++ R.drop (q + 1)
  else R

theorem twoOptRoute_def {N : Type*} (p q : ℕ) (R : List N) :
    twoOptRoute p q R =
      if p ≤ q ∧ q < R.length then
        R.take p ++ ((R.drop p).take (q + 1 - p)).reverse ++ R.drop (q + 1)
      else R := by
  rfl

@[simp]
theorem twoOptRoute_nil {N : Type*} (p q : ℕ) :
    twoOptRoute p q ([] : List N) = [] := by
  simp [twoOptRoute_def]

/-- Permutation invariance: reversing segment `[p, q]` preserves the multiset of customers on
route `R`. -/
theorem twoOptRoute_perm {N : Type*} (p q : ℕ) (R : List N) : (twoOptRoute p q R).Perm R := by
  by_cases h : p ≤ q ∧ q < R.length
  · rw [twoOptRoute, ite_eq_left h]
    have hperm : (R.take p ++ ((R.drop p).take (q + 1 - p)).reverse ++ R.drop (q + 1)).Perm
        (R.take p ++ (R.drop p).take (q + 1 - p) ++ R.drop (q + 1)) :=
      ((List.Perm.refl _).append (List.reverse_perm _)).append (List.Perm.refl _)
    have htake : R.take p ++ (R.drop p).take (q + 1 - p) = R.take (q + 1) := by
      rw [← List.take_add, Nat.add_sub_of_le (Nat.le_succ_of_le h.1)]
    rwa [htake, List.take_append_drop] at hperm
  · rw [twoOptRoute, ite_eq_right_iff.mpr fun hp ↦ absurd hp h]

/-- Duplicate-freeness preservation under `twoOptRoute`. -/
theorem twoOptRoute_nodup {N : Type*} (p q : ℕ) {R : List N} (hR : R.Nodup) :
    (twoOptRoute p q R).Nodup :=
  (twoOptRoute_perm p q R).nodup_iff.mpr hR

/-- Served customer set preservation when updating vehicle `k₀`'s route by `swapRoutePositions`.
-/
theorem servedCustomers_update_swap {N K : Type*} [Fintype K] [DecidableEq N] [DecidableEq K]
    (plan : RoutePlan N K) (k₀ : K) (p q : ℕ) :
    ({ plan with
      routes := Function.update plan.routes k₀ (swapRoutePositions p q (plan.routes k₀)) } :
      RoutePlan N K).servedCustomers = plan.servedCustomers := by
  simp only [RoutePlan.servedCustomers_apply]
  refine Finset.biUnion_congr rfl fun k _ ↦ ?_
  by_cases hk : k = k₀
  · subst hk
    ext x
    simpa only [Function.update_self, List.mem_toFinset] using
      (swapRoutePositions_perm p q (plan.routes k)).mem_iff
  · simp [Function.update_of_ne hk]

/-- Served customer set preservation when updating vehicle `k₀`'s route by `twoOptRoute`. -/
theorem servedCustomers_update_twoOpt {N K : Type*} [Fintype K] [DecidableEq N] [DecidableEq K]
    (plan : RoutePlan N K) (k₀ : K) (p q : ℕ) :
    ({ plan with
      routes := Function.update plan.routes k₀ (twoOptRoute p q (plan.routes k₀)) } :
      RoutePlan N K).servedCustomers = plan.servedCustomers := by
  simp only [RoutePlan.servedCustomers_apply]
  refine Finset.biUnion_congr rfl fun k _ ↦ ?_
  by_cases hk : k = k₀
  · subst hk
    ext x
    simpa only [Function.update_self, List.mem_toFinset] using
      (twoOptRoute_perm p q (plan.routes k)).mem_iff
  · simp [Function.update_of_ne hk]

/-- Inter-route relocation operator moving customer `i` from vehicle `k₁` to `k₂`. -/
def relocateCustomer {N K : Type*} [DecidableEq N] [DecidableEq K] (k₁ k₂ : K) (i : N)
    (routes : K → List N) : K → List N :=
  if k₁ ≠ k₂ ∧ i ∈ routes k₁ then
    Function.update (Function.update routes k₁ ((routes k₁).erase i)) k₂ (i :: routes k₂)
  else routes

theorem relocateCustomer_def {N K : Type*} [DecidableEq N] [DecidableEq K] (k₁ k₂ : K) (i : N)
    (routes : K → List N) :
    relocateCustomer k₁ k₂ i routes =
      if k₁ ≠ k₂ ∧ i ∈ routes k₁ then
        Function.update (Function.update routes k₁ ((routes k₁).erase i)) k₂ (i :: routes k₂)
      else routes := by
  rfl

/-- Evaluation of `relocateCustomer` on source vehicle `k₁` when `k₁ ≠ k₂` and `i ∈ routes k₁`.
-/
theorem relocateCustomer_fst {N K : Type*} [DecidableEq N] [DecidableEq K] {k₁ k₂ : K}
    {i : N} {routes : K → List N} (hne : k₁ ≠ k₂) (hi : i ∈ routes k₁) :
    relocateCustomer k₁ k₂ i routes k₁ = (routes k₁).erase i := by
  simp [relocateCustomer_def, hne, hi]

/-- Evaluation of `relocateCustomer` on target vehicle `k₂` when `k₁ ≠ k₂` and `i ∈ routes k₁`.
-/
theorem relocateCustomer_snd {N K : Type*} [DecidableEq N] [DecidableEq K] {k₁ k₂ : K}
    {i : N} {routes : K → List N} (hne : k₁ ≠ k₂) (hi : i ∈ routes k₁) :
    relocateCustomer k₁ k₂ i routes k₂ = i :: routes k₂ := by
  simp [relocateCustomer_def, hne, hi]

/-- Unchanged route evaluation under `relocateCustomer` for any vehicle `k` distinct from both
`k₁` and `k₂`. -/
theorem relocateCustomer_of_ne {N K : Type*} [DecidableEq N] [DecidableEq K] {k₁ k₂ k : K}
    {i : N} {routes : K → List N} (hk₁ : k ≠ k₁) (hk₂ : k ≠ k₂) :
    relocateCustomer k₁ k₂ i routes k = routes k := by
  by_cases h : k₁ ≠ k₂ ∧ i ∈ routes k₁
  · simp [relocateCustomer_def, h, Function.update_of_ne hk₂, Function.update_of_ne hk₁]
  · simp [relocateCustomer_def, h]

/-- No-op evaluation of `relocateCustomer` when `k₁ = k₂` or `i ∉ routes k₁`. -/
theorem relocateCustomer_of_not {N K : Type*} [DecidableEq N] [DecidableEq K] {k₁ k₂ : K}
    {i : N} {routes : K → List N} (h : ¬(k₁ ≠ k₂ ∧ i ∈ routes k₁)) :
    relocateCustomer k₁ k₂ i routes = routes := by
  simp [relocateCustomer_def, h]

/-- Duplicate-freeness and pairwise-disjointness preservation under inter-route relocation for
partial- or full-coverage route families. -/
theorem relocateCustomer_nodup_disjoint {N K : Type*} [DecidableEq N] [DecidableEq K]
    (k₁ k₂ : K) (i : N) {routes : K → List N} (h_nodup : ∀ k : K, (routes k).Nodup)
    (h_disj : ∀ a b : K, a ≠ b → Disjoint (routes a).toFinset (routes b).toFinset) :
    (∀ k : K, (relocateCustomer k₁ k₂ i routes k).Nodup) ∧
      (∀ a b : K, a ≠ b →
        Disjoint (relocateCustomer k₁ k₂ i routes a).toFinset
          (relocateCustomer k₁ k₂ i routes b).toFinset) := by
  by_cases h : k₁ ≠ k₂ ∧ i ∈ routes k₁
  · rcases h with ⟨hne, hi⟩
    refine ⟨fun k ↦ ?_, fun a b hab ↦ ?_⟩
    · by_cases hk₂ : k = k₂
      · rw [hk₂, relocateCustomer_snd hne hi, List.nodup_cons]
        exact ⟨fun hi₂ ↦ Finset.disjoint_left.mp (h_disj k₁ k₂ hne)
          (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hi₂), h_nodup k₂⟩
      · by_cases hk₁ : k = k₁
        · rw [hk₁, relocateCustomer_fst hne hi]; exact (h_nodup k₁).erase i
        · rw [relocateCustomer_of_ne hk₁ hk₂]; exact h_nodup k
    · refine Finset.disjoint_left.mpr fun x hxa hxb ↦ ?_
      rw [List.mem_toFinset] at hxa hxb
      by_cases hxi : x = i
      · subst hxi
        have honly : ∀ k : K, x ∈ relocateCustomer k₁ k₂ x routes k → k = k₂ := fun k hxk ↦ by
          by_contra hk₂
          by_cases hk₁ : k = k₁
          · rw [hk₁, relocateCustomer_fst hne hi] at hxk
            exact (h_nodup k₁).not_mem_erase hxk
          · rw [relocateCustomer_of_ne hk₁ hk₂] at hxk
            exact Finset.disjoint_left.mp (h_disj k₁ k (Ne.symm hk₁))
              (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hxk)
        exact hab ((honly a hxa).trans (honly b hxb).symm)
      · have hsub : ∀ k : K, x ∈ relocateCustomer k₁ k₂ i routes k → x ∈ routes k := fun k hxk ↦ by
          by_cases hk₂ : k = k₂
          · subst hk₂
            rw [relocateCustomer_snd hne hi, List.mem_cons] at hxk
            exact hxk.resolve_left hxi
          · by_cases hk₁ : k = k₁
            · subst hk₁
              rw [relocateCustomer_fst hne hi] at hxk
              exact List.mem_of_mem_erase hxk
            · rwa [relocateCustomer_of_ne hk₁ hk₂] at hxk
        exact Finset.disjoint_left.mp (h_disj a b hab)
          (List.mem_toFinset.mpr (hsub a hxa)) (List.mem_toFinset.mpr (hsub b hxb))
  · rw [relocateCustomer_of_not h]
    exact ⟨h_nodup, h_disj⟩

/-- Duplicate-freeness and customer-partition preservation under inter-route relocation. -/
theorem relocateCustomer_nodup_partition {N K : Type*} [DecidableEq N] [DecidableEq K]
    (k₁ k₂ : K) (i : N) {routes : K → List N} (h_nodup : ∀ k : K, (routes k).Nodup)
    (h_part : ∀ j : N, ∃! k : K, j ∈ routes k) :
    (∀ k : K, (relocateCustomer k₁ k₂ i routes k).Nodup) ∧
      (∀ j : N, ∃! k : K, j ∈ relocateCustomer k₁ k₂ i routes k) := by
  have h_disj : ∀ a b : K, a ≠ b → Disjoint (routes a).toFinset (routes b).toFinset :=
    fun a b hab ↦ Finset.disjoint_left.mpr fun j hja hjb ↦
      hab ((h_part j).unique (List.mem_toFinset.mp hja) (List.mem_toFinset.mp hjb))
  refine ⟨(relocateCustomer_nodup_disjoint k₁ k₂ i h_nodup h_disj).1, fun j ↦ ?_⟩
  by_cases h : k₁ ≠ k₂ ∧ i ∈ routes k₁
  · rcases h with ⟨hne, hi⟩
    by_cases hji : j = i
    · subst hji
      refine ⟨k₂, ?_, fun k hk ↦ ?_⟩
      · dsimp only; rw [relocateCustomer_snd hne hi]; exact List.mem_cons_self
      · dsimp only at hk
        by_contra hk₂
        by_cases hk₁ : k = k₁
        · rw [hk₁, relocateCustomer_fst hne hi] at hk
          exact (h_nodup k₁).not_mem_erase hk
        · rw [relocateCustomer_of_ne hk₁ hk₂] at hk
          exact hk₁ ((h_part j).unique hk hi)
    · have heq : ∀ k : K, j ∈ relocateCustomer k₁ k₂ i routes k ↔ j ∈ routes k := fun k ↦ by
        by_cases hk₂ : k = k₂
        · rw [hk₂, relocateCustomer_snd hne hi, List.mem_cons, or_iff_right hji]
        · by_cases hk₁ : k = k₁
          · rw [hk₁, relocateCustomer_fst hne hi, List.mem_erase_of_ne hji]
          · rw [relocateCustomer_of_ne hk₁ hk₂]
      obtain ⟨k₀, hk₀, huniq⟩ := h_part j
      exact ⟨k₀, (heq k₀).mpr hk₀, fun k hk ↦ huniq k ((heq k).mp hk)⟩
  · rw [relocateCustomer_of_not h]; exact h_part j

/-- Served customer set preservation under inter-route relocation `relocateCustomer` when routes
are duplicate-free (indeed for arbitrary routes, since customer `i` moves from `k₁` to `k₂`). -/
theorem servedCustomers_relocateCustomer {N K : Type*} [Fintype K] [DecidableEq N] [DecidableEq K]
    (plan : RoutePlan N K) (k₁ k₂ : K) (i : N) :
    ({ plan with
      routes := relocateCustomer k₁ k₂ i plan.routes } : RoutePlan N K).servedCustomers =
      plan.servedCustomers := by
  by_cases h : k₁ ≠ k₂ ∧ i ∈ plan.routes k₁
  · rcases h with ⟨hne, hi⟩
    ext j
    simp only [RoutePlan.servedCustomers_apply, Finset.mem_biUnion, Finset.mem_univ,
      List.mem_toFinset, true_and]
    by_cases hji : j = i
    · subst hji
      refine ⟨fun _ ↦ ⟨k₁, hi⟩, fun _ ↦ ⟨k₂, ?_⟩⟩
      rw [relocateCustomer_snd hne hi]
      exact List.mem_cons_self
    · have heq : ∀ k : K, j ∈ relocateCustomer k₁ k₂ i plan.routes k ↔ j ∈ plan.routes k :=
        fun k ↦ by
          by_cases hk₂ : k = k₂
          · rw [hk₂, relocateCustomer_snd hne hi, List.mem_cons, or_iff_right hji]
          · by_cases hk₁ : k = k₁
            · rw [hk₁, relocateCustomer_fst hne hi, List.mem_erase_of_ne hji]
            · rw [relocateCustomer_of_ne hk₁ hk₂]
      exact exists_congr heq
  · simp [relocateCustomer_of_not h]

/-- Finite local-search termination: given a finite state set `S`, a neighborhood move relation
`move`, and a preordered objective `obj` whose improving moves stay within `S`, local search from
any `x₀ ∈ S` terminates in finitely many strictly improving moves at a local optimum `xStar ∈ S`
satisfying `obj xStar ≤ obj x₀`. -/
theorem exists_localOptimum_of_finite {X α : Type*} [Preorder α] {S : Set X}
    (hS : S.Finite) (move : X → X → Prop) (obj : X → α)
    (hclosed : ∀ x ∈ S, ∀ y, move x y → obj y < obj x → y ∈ S)
    {x₀ : X} (hx₀ : x₀ ∈ S) :
    ∃ xStar ∈ S, Relation.ReflTransGen (fun u v ↦ move u v ∧ obj v < obj u) x₀ xStar ∧
      obj xStar ≤ obj x₀ ∧ ∀ y, move xStar y → ¬ obj y < obj xStar := by
  classical
  let Sf : Finset X := hS.toFinset
  have hmem : ∀ x, x ∈ Sf ↔ x ∈ S := fun x ↦ hS.mem_toFinset
  let below : X → Finset X := fun x ↦ Sf.filter fun z ↦ obj z < obj x
  suffices ∀ (n : ℕ) (x : X), x ∈ S → (below x).card = n →
      ∃ xStar ∈ S, Relation.ReflTransGen (fun u v ↦ move u v ∧ obj v < obj u) x xStar ∧
        obj xStar ≤ obj x ∧ ∀ y, move xStar y → ¬ obj y < obj xStar from
    this (below x₀).card x₀ hx₀ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hcard
    by_cases hopt : ∀ y, move x y → ¬ obj y < obj x
    · exact ⟨x, hx, Relation.ReflTransGen.refl, le_rfl, hopt⟩
    · push Not at hopt
      rcases hopt with ⟨y, hmove, hlt⟩
      have hyS : y ∈ S := hclosed x hx y hmove hlt
      have hsub : below y ⊂ below x := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
        · rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, hz.2.trans hlt⟩
        · have hy_bx : y ∈ below x := Finset.mem_filter.mpr ⟨(hmem y).mpr hyS, hlt⟩
          rw [← heq, Finset.mem_filter] at hy_bx
          exact lt_irrefl _ hy_bx.2
      have hlt_card : (below y).card < n := hcard ▸ Finset.card_lt_card hsub
      obtain ⟨xStar, hxStar, hreach, hle, hno⟩ := ih (below y).card hlt_card y hyS rfl
      exact ⟨xStar, hxStar, Relation.ReflTransGen.head ⟨hmove, hlt⟩ hreach,
        hle.trans hlt.le, hno⟩

/-- Single local-search repair move on a `RoutePlan` preserving vehicle departure times via
intra-route `swapRoutePositions`, intra-route `twoOptRoute`, or inter-route `relocateCustomer`. -/
def IsLocalSearchMove {N K : Type*} [DecidableEq N] [DecidableEq K]
    (p q : RoutePlan N K) : Prop :=
  q.departure = p.departure ∧
    ((∃ k₀ pos₁ pos₂,
        q.routes = Function.update p.routes k₀ (swapRoutePositions pos₁ pos₂ (p.routes k₀))) ∨
     (∃ k₀ pos₁ pos₂,
        q.routes = Function.update p.routes k₀ (twoOptRoute pos₁ pos₂ (p.routes k₀))) ∨
     (∃ k₁ k₂ i, q.routes = relocateCustomer k₁ k₂ i p.routes))

private lemma list_eq_of_getElem?_eq_of_length_le {N : Type*} {n : ℕ} {L₁ L₂ : List N}
    (h₁ : L₁.length ≤ n) (h₂ : L₂.length ≤ n)
    (heq : ∀ i : Fin n, L₁[i.1]? = L₂[i.1]?) : L₁ = L₂ := by
  have hlen : L₁.length = L₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have h := heq ⟨L₁.length, h12.trans_le h₂⟩
      rw [List.getElem?_eq_none le_rfl, List.getElem?_eq_getElem h12] at h
      cases h
    · have h := heq ⟨L₂.length, h21.trans_le h₁⟩
      rw [List.getElem?_eq_getElem h21, List.getElem?_eq_none le_rfl] at h
      cases h
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have h := heq ⟨i, hi₁.trans_le h₁⟩
  rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at h
  exact Option.some.inj h

private lemma routePlan_nodup_set_finite {N K : Type*} [Finite N] [Finite K]
    (dep₀ : K → ℝ) :
    ({ p : RoutePlan N K | p.departure = dep₀ ∧ ∀ k : K, (p.routes k).Nodup } :
      Set (RoutePlan N K)).Finite := by
  classical
  have := Fintype.ofFinite N
  have := Fintype.ofFinite K
  let S : Set (RoutePlan N K) := { p | p.departure = dep₀ ∧ ∀ k : K, (p.routes k).Nodup }
  let φ : S → K → Fin (Fintype.card N) → Option N := fun p k i ↦ (p.1.routes k)[i.1]?
  have hφ : Function.Injective φ := by
    rintro ⟨p, hp_dep, hp_nd⟩ ⟨q, hq_dep, hq_nd⟩ heq
    apply Subtype.ext
    refine RoutePlan.ext (funext fun k ↦ ?_) (hp_dep.trans hq_dep.symm)
    refine list_eq_of_getElem?_eq_of_length_le (n := Fintype.card N) ?_ ?_ (fun i ↦ ?_)
    · rw [← List.toFinset_card_of_nodup (hp_nd k)]; exact Finset.card_le_univ _
    · rw [← List.toFinset_card_of_nodup (hq_nd k)]; exact Finset.card_le_univ _
    · exact congrFun (congrFun heq k) i
  have : Finite S := Finite.of_injective φ hφ
  exact Set.toFinite S

/-- Finite convergence of Algorithm 1's local-search repair loop (`swapRoutePositions`,
`twoOptRoute`, `relocateCustomer`) from any duplicate-free, pairwise-disjoint initial plan `p₀`
for any preordered objective `obj : RoutePlan N K → α`, preserving duplicate-freeness, pairwise
disjointness, departure times, and `servedCustomers`. -/
theorem exists_localOptimum_routeSearch {N K α : Type*} [Finite N] [Fintype K]
    [DecidableEq N] [DecidableEq K] [Preorder α] (obj : RoutePlan N K → α)
    {p₀ : RoutePlan N K} (h_nodup : ∀ k : K, (p₀.routes k).Nodup)
    (h_disj : ∀ a b : K, a ≠ b → Disjoint (p₀.routes a).toFinset (p₀.routes b).toFinset) :
    ∃ pStar : RoutePlan N K,
      Relation.ReflTransGen (fun u v ↦ IsLocalSearchMove u v ∧ obj v < obj u) p₀ pStar ∧
      (∀ k : K, (pStar.routes k).Nodup) ∧
      (∀ a b : K, a ≠ b → Disjoint (pStar.routes a).toFinset (pStar.routes b).toFinset) ∧
      pStar.servedCustomers = p₀.servedCustomers ∧
      pStar.departure = p₀.departure ∧
      obj pStar ≤ obj p₀ ∧
      ∀ q, IsLocalSearchMove pStar q → ¬ obj q < obj pStar := by
  let S : Set (RoutePlan N K) :=
    { p | p.departure = p₀.departure ∧ (∀ k : K, (p.routes k).Nodup) ∧
      (∀ a b : K, a ≠ b → Disjoint (p.routes a).toFinset (p.routes b).toFinset) ∧
      p.servedCustomers = p₀.servedCustomers }
  have hS : S.Finite := (routePlan_nodup_set_finite p₀.departure).subset fun p hp ↦ ⟨hp.1, hp.2.1⟩
  have hclosed : ∀ x ∈ S, ∀ y, IsLocalSearchMove x y → obj y < obj x → y ∈ S := by
    rintro x ⟨hx_dep, hx_nd, hx_disj, hx_serv⟩ y ⟨hy_dep, hy_move⟩ _
    have hy_nd_disj : (∀ k : K, (y.routes k).Nodup) ∧
        (∀ a b : K, a ≠ b → Disjoint (y.routes a).toFinset (y.routes b).toFinset) := by
      rcases hy_move with ⟨k₀, p, q, hyr⟩ | ⟨k₀, p, q, hyr⟩ | ⟨k₁, k₂, i, hyr⟩
      · rw [hyr]
        refine ⟨fun k ↦ ?_, fun a b hab ↦ ?_⟩
        · by_cases hk : k = k₀
          · subst hk; simpa using swapRoutePositions_nodup p q (hx_nd k)
          · simp [Function.update_of_ne hk, hx_nd k]
        · have htf : ∀ k, (Function.update x.routes k₀
              (swapRoutePositions p q (x.routes k₀)) k).toFinset = (x.routes k).toFinset :=
            fun k ↦ by
              by_cases hk : k = k₀
              · subst hk; ext z
                simpa [Function.update_self] using
                  (swapRoutePositions_perm p q (x.routes k)).mem_iff
              · simp [Function.update_of_ne hk]
          rw [htf a, htf b]; exact hx_disj a b hab
      · rw [hyr]
        refine ⟨fun k ↦ ?_, fun a b hab ↦ ?_⟩
        · by_cases hk : k = k₀
          · subst hk; simpa using twoOptRoute_nodup p q (hx_nd k)
          · simp [Function.update_of_ne hk, hx_nd k]
        · have htf : ∀ k, (Function.update x.routes k₀
              (twoOptRoute p q (x.routes k₀)) k).toFinset = (x.routes k).toFinset :=
            fun k ↦ by
              by_cases hk : k = k₀
              · subst hk; ext z
                simpa [Function.update_self] using (twoOptRoute_perm p q (x.routes k)).mem_iff
              · simp [Function.update_of_ne hk]
          rw [htf a, htf b]; exact hx_disj a b hab
      · rw [hyr]
        exact relocateCustomer_nodup_disjoint k₁ k₂ i hx_nd hx_disj
    have hy_serv : y.servedCustomers = p₀.servedCustomers := by
      rw [← hx_serv]
      rcases hy_move with ⟨k₀, p, q, hyr⟩ | ⟨k₀, p, q, hyr⟩ | ⟨k₁, k₂, i, hyr⟩
      · have heq : y = ⟨Function.update x.routes k₀
            (swapRoutePositions p q (x.routes k₀)), x.departure⟩ := by
          ext k <;> simp [hyr, hy_dep]
        rw [heq]; exact servedCustomers_update_swap x k₀ p q
      · have heq : y = ⟨Function.update x.routes k₀
            (twoOptRoute p q (x.routes k₀)), x.departure⟩ := by
          ext k <;> simp [hyr, hy_dep]
        rw [heq]; exact servedCustomers_update_twoOpt x k₀ p q
      · have heq : y = ⟨relocateCustomer k₁ k₂ i x.routes, x.departure⟩ := by
          ext k <;> simp [hyr, hy_dep]
        rw [heq]; exact servedCustomers_relocateCustomer x k₁ k₂ i
    exact ⟨hy_dep.trans hx_dep, hy_nd_disj.1, hy_nd_disj.2, hy_serv⟩
  obtain ⟨pStar, ⟨hp_dep, hp_nd, hp_disj, hp_serv⟩, hreach, hle, hopt⟩ :=
    exists_localOptimum_of_finite hS IsLocalSearchMove obj hclosed
      ⟨rfl, h_nodup, h_disj, rfl⟩
  exact ⟨pStar, hreach, hp_nd, hp_disj, hp_serv, hp_dep, hle, hopt⟩

end NSGA3AndOperators

end Papers.arxiv_2601_07514
