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

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Real.Basic

/-!
# Stochastic CVRPTW Carriers, Schedules, and Constraints

Core carriers, objective operators, and structural constraint predicates for the Capacitated
Vehicle Routing Problem with Time Windows and uncertain service durations (`arXiv:2601.07514v1`).

## Main declarations

- `Papers.arxiv_2601_07514.DepotVertex`, `Papers.arxiv_2601_07514.depotVertexSumEquiv`:
  split-depot vertex type `{0} ∪ N ∪ {n + 1}` and canonical sum equivalence.
- `Papers.arxiv_2601_07514.CVRPTWNetwork`, `Papers.arxiv_2601_07514.RoutingSchedule`,
  `Papers.arxiv_2601_07514.RoutePlan`:
  directed routing network, deterministic MILP decisions `(x, T, δ)`, and route-based plans.
- `Papers.arxiv_2601_07514.stochCVRPTWObjective`, `Papers.arxiv_2601_07514.vehicleOvertime`:
  travel-plus-tardiness objective and vehicle shift overtime operator.
- `Papers.arxiv_2601_07514.HasUnitDepotFlow`,
  `Papers.arxiv_2601_07514.HasDepotBoundary`,
  `Papers.arxiv_2601_07514.ConservesCustomerFlow`,
  `Papers.arxiv_2601_07514.VisitsEachCustomerOnce`,
  `Papers.arxiv_2601_07514.PropagatesStartTimes`,
  `Papers.arxiv_2601_07514.RespectsSoftTimeWindows`,
  `Papers.arxiv_2601_07514.IsBinaryArcSchedule`,
  `Papers.arxiv_2601_07514.RespectsVehicleCapacity`,
  `Papers.arxiv_2601_07514.HasBoundedPlannedSpan`:
  flow, timing, integrality, capacity, and planned-span feasibility predicates.
-/

public section

namespace Papers.arxiv_2601_07514

open scoped BigOperators

/-! ### Split-depot vertex carrier -/

/-- Split-depot vertex set `{0} ∪ N ∪ {n + 1}` consisting of a starting depot, customer nodes in
`N`, and an ending depot. -/
inductive DepotVertex (N : Type*) : Type _
  /-- Starting depot node `0`. -/
  | startDepot : DepotVertex N
  /-- Customer activity node `i ∈ N`. -/
  | customer (i : N) : DepotVertex N
  /-- Ending depot node `n + 1`. -/
  | endDepot : DepotVertex N
  deriving DecidableEq

/-- Canonical equivalence between `DepotVertex N` and `(Unit ⊕ N) ⊕ Unit`. -/
def depotVertexSumEquiv (N : Type*) : DepotVertex N ≃ (Unit ⊕ N) ⊕ Unit where
  toFun
    | .startDepot => .inl (.inl ())
    | .customer i => .inl (.inr i)
    | .endDepot => .inr ()
  invFun
    | .inl (.inl ()) => .startDepot
    | .inl (.inr i) => .customer i
    | .inr () => .endDepot
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ((⟨⟩ | i) | ⟨⟩) <;> rfl

@[simp]
theorem depotVertexSumEquiv_apply (N : Type*) (v : DepotVertex N) :
    depotVertexSumEquiv N v = match v with
      | .startDepot => .inl (.inl ())
      | .customer i => .inl (.inr i)
      | .endDepot => .inr () := by
  cases v <;> rfl

@[simp]
theorem depotVertexSumEquiv_symm_apply (N : Type*) (s : (Unit ⊕ N) ⊕ Unit) :
    (depotVertexSumEquiv N).symm s = match s with
      | .inl (.inl ()) => .startDepot
      | .inl (.inr i) => .customer i
      | .inr () => .endDepot := by
  rcases s with ((⟨⟩ | i) | ⟨⟩) <;> rfl

/-- Finite-type instance on `DepotVertex N` inherited from finite customer set `N`. -/
instance instFintypeDepotVertex {N : Type*} [Fintype N] : Fintype (DepotVertex N) :=
  Fintype.ofEquiv ((Unit ⊕ N) ⊕ Unit) (depotVertexSumEquiv N).symm

/-- Extension of customer point forecasts `μ : N → ℝ` to all vertices of `DepotVertex N` by
assigning zero service time at the starting and ending depots. -/
def nodeMeanDuration {N : Type*} (μ : N → ℝ) : DepotVertex N → ℝ
  | .startDepot => 0
  | .customer i => μ i
  | .endDepot => 0

@[simp]
theorem nodeMeanDuration_startDepot {N : Type*} (μ : N → ℝ) :
    nodeMeanDuration μ .startDepot = 0 := by rfl

@[simp]
theorem nodeMeanDuration_customer {N : Type*} (μ : N → ℝ) (i : N) :
    nodeMeanDuration μ (.customer i) = μ i := by rfl

@[simp]
theorem nodeMeanDuration_endDepot {N : Type*} (μ : N → ℝ) :
    nodeMeanDuration μ .endDepot = 0 := by rfl

/-! ### CVRPTW network, routing decisions, objectives, and constraints -/

/-- Complete loopless directed graph on `DepotVertex N` (`A = {(u, v) : u, v ∈ V, u ≠ v}`). -/
def completeSplitDepotDigraph (N : Type*) : Digraph (DepotVertex N) :=
  (⊤ : Digraph (DepotVertex N)).loopless

@[simp]
theorem completeSplitDepotDigraph_adj {N : Type*} (u v : DepotVertex N) :
    (completeSplitDepotDigraph N).Adj u v ↔ u ≠ v := by
  simp [completeSplitDepotDigraph, Digraph.loopless_adj]

/-- The complete split-depot directed graph is loopless. -/
theorem isLoopless_completeSplitDepotDigraph (N : Type*) :
    (completeSplitDepotDigraph N).IsLoopless :=
  Digraph.isLoopless_loopless _

/-- Directed network and operational parameters for a Capacitated Vehicle Routing Problem with Time
Windows over customer set `N` and vehicle fleet `K`. -/
structure CVRPTWNetwork (N K : Type*) where
  /-- Underlying directed graph on `DepotVertex N`. -/
  graph : Digraph (DepotVertex N)
  /-- Arc travel cost `c u v`. -/
  travelCost : DepotVertex N → DepotVertex N → ℝ
  /-- Arc travel time `t u v` in minutes. -/
  travelTime : DepotVertex N → DepotVertex N → ℝ
  /-- Earliest start time `a i` at customer `i`. -/
  earliestStart : N → ℝ
  /-- Latest start time `b i` at customer `i` before tardiness accrues. -/
  latestStart : N → ℝ
  /-- Maximum shift duration `H k` for vehicle `k`. -/
  shiftLimit : K → ℝ
  /-- Customer resource demand `d i`. -/
  demand : N → ℝ
  /-- Per-vehicle resource capacity `Q`. -/
  capacity : ℝ

/-- Nonnegativity, looplessness, and ordered time-window conditions on a `CVRPTWNetwork`. -/
def CVRPTWNetwork.IsWellFormed {N K : Type*} (net : CVRPTWNetwork N K) : Prop :=
  net.graph.IsLoopless ∧ (∀ u v, 0 ≤ net.travelCost u v) ∧ (∀ u v, 0 ≤ net.travelTime u v) ∧
    (∀ i, net.earliestStart i ≤ net.latestStart i) ∧ (∀ k, 0 ≤ net.shiftLimit k) ∧
    (∀ i, 0 ≤ net.demand i) ∧ 0 ≤ net.capacity

@[simp]
theorem CVRPTWNetwork.isWellFormed_iff {N K : Type*} {net : CVRPTWNetwork N K} :
    net.IsWellFormed ↔
      net.graph.IsLoopless ∧ (∀ u v, 0 ≤ net.travelCost u v) ∧ (∀ u v, 0 ≤ net.travelTime u v) ∧
      (∀ i, net.earliestStart i ≤ net.latestStart i) ∧ (∀ k, 0 ≤ net.shiftLimit k) ∧
      (∀ i, 0 ≤ net.demand i) ∧ 0 ≤ net.capacity := by rfl

/-- Deterministic routing decision variables consisting of arc indicators `x u v k`, planned start
times `T u k`, and soft time-window tardiness slacks `δ i`. -/
@[ext]
structure RoutingSchedule (N K : Type*) where
  /-- Routing indicator `x u v k` for vehicle `k` traversing arc `(u, v)`. -/
  arcUsed : DepotVertex N → DepotVertex N → K → ℝ
  /-- Planned start time `T u k` of vehicle `k` at vertex `u`. -/
  startTime : DepotVertex N → K → ℝ
  /-- Soft time-window tardiness slack `δ i` at customer `i`. -/
  tardiness : N → ℝ

/-- Route-based decision encoding vehicle customer sequences and departure times. -/
@[ext]
structure RoutePlan (N K : Type*) where
  /-- Customer visit sequence assigned to vehicle `k`. -/
  routes : K → List N
  /-- Vehicle departure time `T_{0,k}` from `startDepot`. -/
  departure : K → ℝ

/-- Finite set of customers covered by at least one vehicle route in `plan`. -/
def RoutePlan.servedCustomers {N K : Type*} [Fintype K] [DecidableEq N]
    (plan : RoutePlan N K) : Finset N :=
  Finset.univ.biUnion fun k : K ↦ (plan.routes k).toFinset

@[simp]
theorem RoutePlan.servedCustomers_apply {N K : Type*} [Fintype K] [DecidableEq N]
    (plan : RoutePlan N K) :
    plan.servedCustomers = Finset.univ.biUnion fun k : K ↦ (plan.routes k).toFinset := by rfl

/-- Total arc travel cost `∑ k, ∑ u, ∑ v, c u v * x u v k` of a routing schedule. -/
noncomputable def totalArcTravelCost {N K : Type*} [Fintype N] [Fintype K]
    (net : CVRPTWNetwork N K) (sched : RoutingSchedule N K) : ℝ :=
  ∑ k : K, ∑ u : DepotVertex N, ∑ v : DepotVertex N, net.travelCost u v * sched.arcUsed u v k

@[simp]
theorem totalArcTravelCost_apply {N K : Type*} [Fintype N] [Fintype K]
    (net : CVRPTWNetwork N K) (sched : RoutingSchedule N K) :
    totalArcTravelCost net sched =
      ∑ k : K, ∑ u : DepotVertex N, ∑ v : DepotVertex N,
        net.travelCost u v * sched.arcUsed u v k := by rfl

/-- Single-objective penalized travel and tardiness cost `totalArcTravelCost + λ * ∑ i, δ i`. -/
noncomputable def stochCVRPTWObjective {N K : Type*} [Fintype N] [Fintype K]
    (net : CVRPTWNetwork N K) (lam : ℝ) (sched : RoutingSchedule N K) : ℝ :=
  totalArcTravelCost net sched + lam * ∑ i : N, sched.tardiness i

@[simp]
theorem stochCVRPTWObjective_apply {N K : Type*} [Fintype N] [Fintype K]
    (net : CVRPTWNetwork N K) (lam : ℝ) (sched : RoutingSchedule N K) :
    stochCVRPTWObjective net lam sched =
      totalArcTravelCost net sched + lam * ∑ i : N, sched.tardiness i := by rfl

/-- Vehicle shift overtime `max 0 (duration - shiftLimit)`. -/
noncomputable def vehicleOvertime (duration shiftLimit : ℝ) : ℝ :=
  max 0 (duration - shiftLimit)

@[simp]
theorem vehicleOvertime_apply (duration shiftLimit : ℝ) :
    vehicleOvertime duration shiftLimit = max 0 (duration - shiftLimit) := by rfl

/-- Characterization of zero vehicle overtime: `vehicleOvertime = 0` iff `duration ≤ shiftLimit`.
-/
theorem vehicleOvertime_eq_zero_iff {duration shiftLimit : ℝ} :
    vehicleOvertime duration shiftLimit = 0 ↔ duration ≤ shiftLimit := by simp

/-- Unit departure from `startDepot` and unit arrival at `endDepot` for every vehicle `k`. -/
def HasUnitDepotFlow {N K : Type*} [Fintype N] (sched : RoutingSchedule N K) : Prop :=
  ∀ k : K, (∑ v : DepotVertex N, sched.arcUsed .startDepot v k = 1) ∧
    (∑ u : DepotVertex N, sched.arcUsed u .endDepot k = 1)

@[simp]
theorem hasUnitDepotFlow_iff {N K : Type*} [Fintype N] {sched : RoutingSchedule N K} :
    HasUnitDepotFlow sched ↔ ∀ k : K,
      (∑ v : DepotVertex N, sched.arcUsed .startDepot v k = 1) ∧
      (∑ u : DepotVertex N, sched.arcUsed u .endDepot k = 1) := by rfl

/-- Split-depot boundary condition forbidding arcs into `startDepot` or out of `endDepot`. -/
def HasDepotBoundary {N K : Type*} (sched : RoutingSchedule N K) : Prop :=
  ∀ (u : DepotVertex N) (k : K),
    sched.arcUsed u .startDepot k = 0 ∧ sched.arcUsed .endDepot u k = 0

@[simp]
theorem hasDepotBoundary_iff {N K : Type*} {sched : RoutingSchedule N K} :
    HasDepotBoundary sched ↔ ∀ (u : DepotVertex N) (k : K),
      sched.arcUsed u .startDepot k = 0 ∧ sched.arcUsed .endDepot u k = 0 := by rfl

/-- Flow conservation `∑ v, x v i k = ∑ v, x i v k` at each customer `i` and vehicle `k`. -/
def ConservesCustomerFlow {N K : Type*} [Fintype N] (sched : RoutingSchedule N K) : Prop :=
  ∀ (i : N) (k : K), (∑ v : DepotVertex N, sched.arcUsed v (.customer i) k) =
    ∑ v : DepotVertex N, sched.arcUsed (.customer i) v k

@[simp]
theorem conservesCustomerFlow_iff {N K : Type*} [Fintype N] {sched : RoutingSchedule N K} :
    ConservesCustomerFlow sched ↔ ∀ (i : N) (k : K),
      (∑ v : DepotVertex N, sched.arcUsed v (.customer i) k) =
        ∑ v : DepotVertex N, sched.arcUsed (.customer i) v k := by rfl

/-- Single-visit assignment `∑ k, ∑ v, x i v k = 1` for every customer `i`. -/
def VisitsEachCustomerOnce {N K : Type*} [Fintype N] [Fintype K]
    (sched : RoutingSchedule N K) : Prop :=
  ∀ i : N, (∑ k : K, ∑ v : DepotVertex N, sched.arcUsed (.customer i) v k) = 1

@[simp]
theorem visitsEachCustomerOnce_iff {N K : Type*} [Fintype N] [Fintype K]
    {sched : RoutingSchedule N K} :
    VisitsEachCustomerOnce sched ↔
      ∀ i : N, (∑ k : K, ∑ v : DepotVertex N, sched.arcUsed (.customer i) v k) = 1 := by rfl

/-- Big-`M` planned start-time propagation `T v k ≥ T u k + μ_u + t u v - M * (1 - x u v k)`. -/
def PropagatesStartTimes {N K : Type*} (net : CVRPTWNetwork N K) (μ : N → ℝ) (bigM : ℝ)
    (sched : RoutingSchedule N K) : Prop :=
  ∀ (u v : DepotVertex N) (k : K),
    sched.startTime u k + nodeMeanDuration μ u + net.travelTime u v -
      bigM * (1 - sched.arcUsed u v k) ≤ sched.startTime v k

@[simp]
theorem propagatesStartTimes_iff {N K : Type*} {net : CVRPTWNetwork N K} {μ : N → ℝ}
    {bigM : ℝ} {sched : RoutingSchedule N K} :
    PropagatesStartTimes net μ bigM sched ↔ ∀ (u v : DepotVertex N) (k : K),
      sched.startTime u k + nodeMeanDuration μ u + net.travelTime u v -
        bigM * (1 - sched.arcUsed u v k) ≤ sched.startTime v k := by rfl

/-- Soft time-window constraints `a i ≤ T i k ≤ b i + δ i` with `0 ≤ δ i`. -/
def RespectsSoftTimeWindows {N K : Type*} (net : CVRPTWNetwork N K)
    (sched : RoutingSchedule N K) : Prop :=
  ∀ i : N, 0 ≤ sched.tardiness i ∧ ∀ k : K, net.earliestStart i ≤ sched.startTime (.customer i) k ∧
    sched.startTime (.customer i) k ≤ net.latestStart i + sched.tardiness i

@[simp]
theorem respectsSoftTimeWindows_iff {N K : Type*} {net : CVRPTWNetwork N K}
    {sched : RoutingSchedule N K} :
    RespectsSoftTimeWindows net sched ↔ ∀ i : N, 0 ≤ sched.tardiness i ∧
      ∀ k : K, net.earliestStart i ≤ sched.startTime (.customer i) k ∧
        sched.startTime (.customer i) k ≤ net.latestStart i + sched.tardiness i := by rfl

/-- Binary `{0, 1}` arc integrality supported on graph arcs and nonnegativity of start times. -/
def IsBinaryArcSchedule {N K : Type*} (net : CVRPTWNetwork N K)
    (sched : RoutingSchedule N K) : Prop :=
  (∀ u v k, (sched.arcUsed u v k = 0 ∨ sched.arcUsed u v k = 1) ∧
    (sched.arcUsed u v k = 1 → net.graph.Adj u v)) ∧ (∀ u k, 0 ≤ sched.startTime u k)

@[simp]
theorem isBinaryArcSchedule_iff {N K : Type*} {net : CVRPTWNetwork N K}
    {sched : RoutingSchedule N K} :
    IsBinaryArcSchedule net sched ↔
      (∀ u v k, (sched.arcUsed u v k = 0 ∨ sched.arcUsed u v k = 1) ∧
        (sched.arcUsed u v k = 1 → net.graph.Adj u v)) ∧ (∀ u k, 0 ≤ sched.startTime u k) := by rfl

/-- Per-vehicle load capacity bound `∑ i, d i * (∑ v, x i v k) ≤ Q`. -/
def RespectsVehicleCapacity {N K : Type*} [Fintype N] (net : CVRPTWNetwork N K)
    (sched : RoutingSchedule N K) : Prop :=
  ∀ k : K,
    (∑ i : N, net.demand i * ∑ v : DepotVertex N, sched.arcUsed (.customer i) v k) ≤ net.capacity

@[simp]
theorem respectsVehicleCapacity_iff {N K : Type*} [Fintype N] {net : CVRPTWNetwork N K}
    {sched : RoutingSchedule N K} :
    RespectsVehicleCapacity net sched ↔ ∀ k : K,
      (∑ i : N, net.demand i * ∑ v : DepotVertex N, sched.arcUsed (.customer i) v k) ≤
        net.capacity := by rfl

/-- Shift-span bound `T_{n+1,k} - T_{0,k} ≤ H k` on deterministic planned start times. -/
def HasBoundedPlannedSpan {N K : Type*} (net : CVRPTWNetwork N K)
    (sched : RoutingSchedule N K) : Prop :=
  ∀ k : K, sched.startTime .endDepot k - sched.startTime .startDepot k ≤ net.shiftLimit k

@[simp]
theorem hasBoundedPlannedSpan_iff {N K : Type*} {net : CVRPTWNetwork N K}
    {sched : RoutingSchedule N K} :
    HasBoundedPlannedSpan net sched ↔
      ∀ k : K, sched.startTime .endDepot k - sched.startTime .startDepot k ≤ net.shiftLimit k := by
  rfl
end Papers.arxiv_2601_07514
