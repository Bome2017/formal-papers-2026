module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aron da Silva Bezerra, Francisco Márcio
   Barboza, "Hybridizing 0/1 Knapsack and Priority-Aware TSP for Vehicle Routing: an Applied
   Variant of the TSP with Profits", arXiv:2610.36526 (v1), https://arxiv.org/abs/2610.36526v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36526.Knapsack
public import Papers.arxiv_2610_36526.Routing

/-!
# Integrated Knapsack + Priority-Aware TSP Pipeline, TSPP Taxonomy, Complexity, and Base Scenario

This module formalizes the end-to-end hierarchical routing pipeline, flowchart capacity-adjustment
loop, polynomial/pseudo-polynomial step complexity bounds, Traveling Salesman Problem with Profits
(TSPP) problem classes, exact integrated integer-programming (IP) baseline, hierarchical
decomposition suboptimality theorems, and 14-customer Euclidean base-scenario verification of
Aron da Silva Bezerra and Francisco Márcio Barboza, *Hybridizing 0/1 Knapsack and Priority-Aware
TSP for Vehicle Routing: an Applied Variant of the TSP with Profits* (`arXiv:2610.36526v1`), in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_36526.routingNodePos`, `Papers.arxiv_2610_36526.routingNodePriority`,
  `Papers.arxiv_2610_36526.customerTourCost`, `Papers.arxiv_2610_36526.routeCustomerSubset`:
  planar depot-customer embedding on `Option (Fin n)` and canonical `VNN-P + 2-opt` subset routing.
- `Papers.arxiv_2610_36526.PipelineOutput`, `Papers.arxiv_2610_36526.integratedPipeline`,
  `Papers.arxiv_2610_36526.integratedPipeline_isKnapsackOptimal`,
  `Papers.arxiv_2610_36526.integratedPipeline_isTwoOptLocalOptimum`,
  `Papers.arxiv_2610_36526.integratedPipeline_hamiltonianCycle`: integrated Knapsack DP +
  `VNN-P + 2-opt` pipeline and end-to-end partition, Knapsack optimality, 2-opt local optimality,
  and Hamiltonian cycle guarantees.
- `Papers.arxiv_2610_36526.greedyClassicalPipeline`,
  `Papers.arxiv_2610_36526.greedyPriorityPipeline`,
  `Papers.arxiv_2610_36526.knapsackObjective_greedyClassicalPipeline_le`: greedy + `VNN + 2-opt`
  comparative baseline pipelines and priority-weighted objective dominance.
- `Papers.arxiv_2610_36526.customerKnapsackDP_nonempty_iff`,
  `Papers.arxiv_2610_36526.flowchartAdjustCapacity`,
  `Papers.arxiv_2610_36526.flowchartPipelineWithAdjust`: exact `|S| > 0` feasibility criterion
  and terminating capacity-adjustment flowchart loop.
- `Papers.arxiv_2610_36526.knapsackDPStepCount`, `Papers.arxiv_2610_36526.vnnpComparisonCount`,
  `Papers.arxiv_2610_36526.twoOptSweepCheckCount`,
  `Papers.arxiv_2610_36526.integratedStepCount`,
  `Papers.arxiv_2610_36526.integratedStepCount_le_quadratic`: exact loop step counters and
  `n * C + m ^ 2 * (k + 1)` complexity bounds.
- `Papers.arxiv_2610_36526.IsOPOptimal`, `Papers.arxiv_2610_36526.IsPCTSPOptimal`,
  `Papers.arxiv_2610_36526.IsPTPOptimal`, `Papers.arxiv_2610_36526.IsCapacitatedTSPPFeasible`,
  `Papers.arxiv_2610_36526.IsExactIPNetOptimal`, `Papers.arxiv_2610_36526.IsExactIPLexOptimal`,
  `Papers.arxiv_2610_36526.exists_hierarchical_decomposition_suboptimal`,
  `Papers.arxiv_2610_36526.exists_lexicographic_decomposition_suboptimal`: Feillet–Dejax–Gendreau
  TSPP taxonomy, exact integrated IP optima and optimality gaps, and Euclidean proofs of the
  hierarchical decomposition limitation.
- `Papers.arxiv_2610_36526.no_fourteen_customer_instance_four_six_five`,
  `Papers.arxiv_2610_36526.baseWitnessDepot`, `Papers.arxiv_2610_36526.baseWitnessCustomers`,
  `Papers.arxiv_2610_36526.baseWitnessOutput`,
  `Papers.arxiv_2610_36526.baseWitness_joint_verification`: base-scenario KPI identities,
  priority-population counting analysis, and 14-customer Euclidean non-vacuity witness.

## Source correspondence

- TSP with Profits classification (OP, PCTSP, PTP) and capacitated OP contrast: `templateArxiv.tex`,
  Section 1 (line 112) and Section 2.3 (`\label{sec:tsp_profits}`, lines 136–139).
- Hierarchical decomposition and geometric suboptimality limitation: `templateArxiv.tex`,
  Section 2.4 (`\label{sec:decomposicao}`, lines 145–147), Section 5.2 (line 394), and Section 8
  (line 511).
- Integrated pipeline algorithm: `templateArxiv.tex`, Section 4.3 (`\label{alg:pipeline}`,
  lines 302–311).
- Pipeline time complexity table and base-scenario scale: `templateArxiv.tex`, Section 4.4
  (`\label{tab:complexidade}`, lines 315–333).
- Experimental protocol baselines (Greedy and Exact IP) and relative gap: `templateArxiv.tex`,
  Section 5.2 (`\label{sec:protocolo}`, lines 369–392).
- Flowchart decision diamond `|S| > 0?` and `Adjust C` loop: `templateArxiv.tex`, Section 5.3
  (`\label{fig:fluxo}`, lines 400–424).
- Base scenario parameters, load/slack/revenue/coverage KPIs, and priority breakdown:
  `templateArxiv.tex`, Section 5.1, Section 6.1 (line 433), Section 6.2, and Section 6.3
  (`\label{fig:dashboard}`, line 476).

## Formalization Notes

- In `arXiv:2610.36526v1`, Section 6.2 Table 5 (`\label{tab:expoente}`, lines 448–450) lists the
  priority-tier fractions on the `n = 14` base scenario as `4/4` (high), `5/6` (medium at `q = 2`,
  with `4/6` at `q = 1, 3`), and `0/5` (low at `q = 2, 3`, with `3/5` at `q = 1`). The denominators
  sum to `4 + 6 + 5 = 15 ≠ 14` (`no_fourteen_customer_instance_four_six_five`), whereas Section 5.1
  Table 3 specifies `n = 14` customers and Section 6.1 (line 433) states that `|S| = 9` customers
  are selected and all `5` excluded customers are low-priority (`p = 1`). Under `n = 14` with `4`
  high-priority and `5` medium-priority selected customers (`4 + 5 = 9`) and `5` low-priority
  excluded customers, the unique consistent population denominators are `4` high, `5` medium
  (`5/5` at `q = 2`), and `5` low (`0/5` at `q = 2`), proved in
  `priority_population_of_baseScenario_selection`.
-/

@[expose] public section

namespace Papers.arxiv_2610_36526

open scoped BigOperators

/-! ### Depot-customer Euclidean node bridge and canonical subset routing -/

section NodeBridge

/-- Planar geographic position on `Option (Fin n)`, mapping `none` to `depot` and `some i` to
`(cust i).pos`. -/
def routingNodePos {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer) :
    Option (Fin n) → PlanePos
  | none => depot
  | some i => (cust i).pos
theorem routingNodePos_def {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (u : Option (Fin n)) :
    routingNodePos depot cust u = match u with | none => depot | some i => (cust i).pos := rfl
@[simp, grind =] theorem routingNodePos_none {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer) :
    routingNodePos depot cust none = depot := rfl
@[simp, grind =] theorem routingNodePos_some {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (i : Fin n) : routingNodePos depot cust (some i) = (cust i).pos := rfl

/-- Node priority valuation on `Option (Fin n)`, assigning `1` to the depot `none` and
`(cust i).priority.toReal` to customer `some i`. -/
def routingNodePriority {n : ℕ} (cust : Fin n → Customer) : Option (Fin n) → ℝ
  | none => 1
  | some i => (cust i).priority.toReal
theorem routingNodePriority_def {n : ℕ} (cust : Fin n → Customer) (u : Option (Fin n)) :
    routingNodePriority cust u =
      match u with | none => 1 | some i => (cust i).priority.toReal := rfl
@[simp, grind =] theorem routingNodePriority_none {n : ℕ} (cust : Fin n → Customer) :
    routingNodePriority cust none = 1 := rfl
@[simp, grind =] theorem routingNodePriority_some {n : ℕ} (cust : Fin n → Customer) (i : Fin n) :
    routingNodePriority cust (some i) = (cust i).priority.toReal := rfl
@[simp] theorem routingNodePriority_pos {n : ℕ} (cust : Fin n → Customer) (u : Option (Fin n)) :
    0 < routingNodePriority cust u := by cases u with | none => norm_num | some _ => simp
@[simp] theorem one_le_routingNodePriority {n : ℕ} (cust : Fin n → Customer) (u : Option (Fin n)) :
    1 ≤ routingNodePriority cust u := by cases u with | none => norm_num | some _ => simp

@[simp] theorem euclidDist_routingNodePos_none_some {n : ℕ} (depot : PlanePos)
    (cust : Fin n → Customer) (i : Fin n) :
    euclidDist (routingNodePos depot cust) none (some i) = planeDist depot (cust i).pos := by
  rw [euclidDist_def, planeDist_def, routingNodePos_none, routingNodePos_some]
@[simp] theorem euclidDist_routingNodePos_some_none {n : ℕ} (depot : PlanePos)
    (cust : Fin n → Customer) (i : Fin n) :
    euclidDist (routingNodePos depot cust) (some i) none = planeDist (cust i).pos depot := by
  rw [euclidDist_def, planeDist_def, routingNodePos_some, routingNodePos_none]
@[simp] theorem euclidDist_routingNodePos_some_some {n : ℕ} (depot : PlanePos)
    (cust : Fin n → Customer) (i j : Fin n) :
    euclidDist (routingNodePos depot cust) (some i) (some j) =
      planeDist (cust i).pos (cust j).pos := by
  rw [euclidDist_def, planeDist_def, routingNodePos_some, routingNodePos_some]

/-- Closed depot-anchored Euclidean tour distance `D(route)` for a sequence of customer indices
`route : List (Fin n)`. -/
noncomputable def customerTourCost {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (route : List (Fin n)) : ℝ :=
  routeTourCost (euclidDist (routingNodePos depot cust)) none (route.map Option.some)
theorem customerTourCost_def {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (route : List (Fin n)) :
    customerTourCost depot cust route =
      routeTourCost (euclidDist (routingNodePos depot cust)) none (route.map Option.some) := rfl
@[simp, grind =] theorem customerTourCost_nil {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer) :
    customerTourCost depot cust [] = 0 := by simp [customerTourCost_def]
@[simp] theorem customerTourCost_singleton {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (i : Fin n) : customerTourCost depot cust [i] = 2 * planeDist depot (cust i).pos := by
  rw [customerTourCost_def, List.map_singleton, routeTourCost_singleton,
    euclidDist_routingNodePos_none_some, euclidDist_routingNodePos_some_none,
    planeDist_comm (cust i).pos depot]; ring

private lemma chainDist_nonneg {V : Type*} {d : V → V → ℝ} (hd : ∀ x y, 0 ≤ d x y) :
    ∀ l : List V, 0 ≤ chainDist d l
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: rest => add_nonneg (hd a b) (chainDist_nonneg hd (b :: rest))
/-- Euclidean closed-tour distance `customerTourCost` is always nonnegative. -/
theorem customerTourCost_nonneg {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (route : List (Fin n)) : 0 ≤ customerTourCost depot cust route := by
  rw [customerTourCost_def]
  cases route.map Option.some with
  | nil => simp
  | cons c rest =>
    rw [routeTourCost_cons]
    have hd := euclidDist_nonneg (routingNodePos depot cust)
    exact add_nonneg (add_nonneg (hd _ _) (chainDist_nonneg hd (c :: rest))) (hd _ _)
/-- Reversing the customer visiting sequence preserves `customerTourCost`. -/
theorem customerTourCost_reverse {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (route : List (Fin n)) :
    customerTourCost depot cust route.reverse = customerTourCost depot cust route := by
  rw [customerTourCost_def, List.map_reverse,
    routeTourCost_reverse _ (euclidDist_symm (routingNodePos depot cust)), ← customerTourCost_def]
/-- Round-trip Euclidean lower bound: visiting customer `i ∈ route` incurs tour cost at least
`2 * planeDist depot (cust i).pos`. -/
theorem two_mul_planeDist_le_customerTourCost_of_mem {n : ℕ} (depot : PlanePos)
    (cust : Fin n → Customer) {route : List (Fin n)} {i : Fin n} (hi : i ∈ route) :
    2 * planeDist depot (cust i).pos ≤ customerTourCost depot cust route := by
  have hmem : Option.some i ∈ route.map Option.some := List.mem_map_of_mem hi
  have h := two_mul_euclidDist_le_routeTourCost_of_mem (routingNodePos depot cust) none hmem
  rwa [euclidDist_routingNodePos_none_some, ← customerTourCost_def] at h
private lemma map_some_filterMap_id {α : Type*} :
    ∀ {L : List (Option α)}, none ∉ L → (L.filterMap id).map Option.some = L
  | [], _ => rfl
  | none :: _, h => absurd List.mem_cons_self h
  | some x :: xs, h => by
    have hxs : none ∉ xs := fun hx ↦ h (List.mem_cons_of_mem _ hx)
    change some x :: (xs.filterMap id).map Option.some = some x :: xs
    rw [map_some_filterMap_id hxs]

/-- Canonical `VNN-P + 2-opt` route over a selected customer subset `S : Finset (Fin n)`, feeding
`(S.sort (· ≤ ·)).map Option.some` into `vnnpTwoOpt` and projecting customer indices back to
`Fin n`. -/
noncomputable def routeCustomerSubset {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (α : ℝ) (S : Finset (Fin n)) : List (Fin n) :=
  (vnnpTwoOpt (euclidDist (routingNodePos depot cust)) (routingNodePriority cust) α none
    ((S.sort (· ≤ ·)).map Option.some)).filterMap id
theorem routeCustomerSubset_def {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (α : ℝ) (S : Finset (Fin n)) :
    routeCustomerSubset depot cust α S =
      (vnnpTwoOpt (euclidDist (routingNodePos depot cust)) (routingNodePriority cust) α none
        ((S.sort (· ≤ ·)).map Option.some)).filterMap id := rfl
/-- Mapping `Option.some` over `routeCustomerSubset` recovers the exact `vnnpTwoOpt` node list. -/
theorem map_some_routeCustomerSubset {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (α : ℝ) (S : Finset (Fin n)) :
    (routeCustomerSubset depot cust α S).map Option.some =
      vnnpTwoOpt (euclidDist (routingNodePos depot cust)) (routingNodePriority cust) α none
        ((S.sort (· ≤ ·)).map Option.some) := by
  rw [routeCustomerSubset_def]; apply map_some_filterMap_id; rw [mem_vnnpTwoOpt]; simp
@[simp, grind =] theorem routeCustomerSubset_empty {n : ℕ} (depot : PlanePos)
    (cust : Fin n → Customer) (α : ℝ) : routeCustomerSubset depot cust α ∅ = [] := by
  rw [routeCustomerSubset_def]; simp
/-- `routeCustomerSubset` produces a duplicate-free customer sequence. -/
theorem routeCustomerSubset_nodup {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (α : ℝ) (S : Finset (Fin n)) : (routeCustomerSubset depot cust α S).Nodup := by
  have hinit : ((S.sort (· ≤ ·)).map Option.some).Nodup :=
    (S.sort_nodup (· ≤ ·)).map (Option.some_injective _)
  have hnodup : ((routeCustomerSubset depot cust α S).map Option.some).Nodup := by
    rw [map_some_routeCustomerSubset]; exact vnnpTwoOpt_nodup _ _ α none hinit
  exact (List.nodup_map_iff (Option.some_injective _)).mp hnodup
@[simp] theorem mem_routeCustomerSubset {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (α : ℝ) (S : Finset (Fin n)) (i : Fin n) :
    i ∈ routeCustomerSubset depot cust α S ↔ i ∈ S := by
  have hiff : Option.some i ∈ (routeCustomerSubset depot cust α S).map Option.some ↔
      Option.some i ∈ (S.sort (· ≤ ·)).map Option.some := by
    rw [map_some_routeCustomerSubset, mem_vnnpTwoOpt]
  simpa [Finset.mem_sort] using hiff
/-- `routeCustomerSubset` is a permutation of `S.sort (· ≤ ·)`. -/
theorem routeCustomerSubset_perm {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (α : ℝ) (S : Finset (Fin n)) :
    (routeCustomerSubset depot cust α S).Perm (S.sort (· ≤ ·)) := by
  rw [List.perm_ext_iff_of_nodup (routeCustomerSubset_nodup depot cust α S) (S.sort_nodup (· ≤ ·))]
  intro i; rw [mem_routeCustomerSubset, Finset.mem_sort]
@[simp] theorem routeCustomerSubset_toFinset {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (α : ℝ) (S : Finset (Fin n)) : (routeCustomerSubset depot cust α S).toFinset = S := by
  ext i; simp
@[simp] theorem routeCustomerSubset_length {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (α : ℝ) (S : Finset (Fin n)) : (routeCustomerSubset depot cust α S).length = S.card := by
  rw [(routeCustomerSubset_perm depot cust α S).length_eq, Finset.length_sort]
/-- `routeCustomerSubset` always outputs a Euclidean 2-opt local optimum. -/
theorem isTwoOptLocalOptimum_routeCustomerSubset {n : ℕ} (depot : PlanePos)
    (cust : Fin n → Customer) (α : ℝ) (S : Finset (Fin n)) :
    IsTwoOptLocalOptimum (euclidDist (routingNodePos depot cust)) none
      ((routeCustomerSubset depot cust α S).map Option.some) := by
  rw [map_some_routeCustomerSubset]
  exact isTwoOptLocalOptimum_vnnpTwoOpt_euclidDist
    (routingNodePos depot cust) (routingNodePriority cust) α none _
/-- The 2-opt refinement phase in `routeCustomerSubset` never exceeds the initial `vnnpRoute`
Euclidean tour cost. -/
theorem customerTourCost_routeCustomerSubset_le {n : ℕ} (depot : PlanePos)
    (cust : Fin n → Customer) (α : ℝ) (S : Finset (Fin n)) :
    customerTourCost depot cust (routeCustomerSubset depot cust α S) ≤
      routeTourCost (euclidDist (routingNodePos depot cust)) none
        (vnnpRoute (euclidDist (routingNodePos depot cust)) (routingNodePriority cust) α none
          ((S.sort (· ≤ ·)).map Option.some)) := by
  rw [customerTourCost_def, map_some_routeCustomerSubset]
  exact routeTourCost_vnnpTwoOpt_le _ _ α none _

end NodeBridge

/-! ### Integrated pipeline, Hamiltonian cycle bridge, greedy baselines, and flowchart loop -/

section IntegratedPipeline

/-- Output bundle of a customer-selection + TSP routing pipeline on `n` candidate customers:
selected load `S`, excluded customers `C_excl`, ordered visiting sequence `π*`, and closed tour
distance `D*`. -/
@[ext]
structure PipelineOutput (n : ℕ) : Type where
  /-- Selected customer subset `S`. -/
  selected : Finset (Fin n)
  /-- Excluded customer subset `C_excl`. -/
  excluded : Finset (Fin n)
  /-- Visiting order `π*` of selected customers. -/
  route : List (Fin n)
  /-- Closed Euclidean tour length `D*`. -/
  tourCost : ℝ

/-- Builds a `PipelineOutput n` from any selected subset `S` by setting `excluded := univ \ S` and
routing `S` with `VNN-P + 2-opt`. -/
noncomputable def pipelineFromSelection {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (α : ℝ) (S : Finset (Fin n)) : PipelineOutput n :=
  let r := routeCustomerSubset depot cust α S
  { selected := S, excluded := Finset.univ \ S, route := r,
    tourCost := customerTourCost depot cust r }
@[simp] theorem pipelineFromSelection_selected {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (α : ℝ) (S : Finset (Fin n)) : (pipelineFromSelection depot cust α S).selected = S := rfl
@[simp] theorem pipelineFromSelection_excluded {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (α : ℝ) (S : Finset (Fin n)) :
    (pipelineFromSelection depot cust α S).excluded = Finset.univ \ S := rfl
@[simp] theorem pipelineFromSelection_route {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (α : ℝ) (S : Finset (Fin n)) :
    (pipelineFromSelection depot cust α S).route = routeCustomerSubset depot cust α S := rfl
@[simp] theorem pipelineFromSelection_tourCost {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (α : ℝ) (S : Finset (Fin n)) :
    (pipelineFromSelection depot cust α S).tourCost =
      customerTourCost depot cust (routeCustomerSubset depot cust α S) := rfl

/-- Integrated hierarchical pipeline (`KnapsackDP` followed by `VNN-P + 2-opt`). -/
noncomputable def integratedPipeline {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (w : Fin n → ℕ) (C : ℕ) (q α : ℝ) : PipelineOutput n :=
  pipelineFromSelection depot cust α (customerKnapsackDP cust w C q)
theorem integratedPipeline_def {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (w : Fin n → ℕ) (C : ℕ) (q α : ℝ) :
    integratedPipeline depot cust w C q α =
      pipelineFromSelection depot cust α (customerKnapsackDP cust w C q) := rfl
@[simp] theorem integratedPipeline_selected {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (w : Fin n → ℕ) (C : ℕ) (q α : ℝ) :
    (integratedPipeline depot cust w C q α).selected = customerKnapsackDP cust w C q := rfl
@[simp] theorem integratedPipeline_excluded {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (w : Fin n → ℕ) (C : ℕ) (q α : ℝ) :
    (integratedPipeline depot cust w C q α).excluded =
      Finset.univ \ customerKnapsackDP cust w C q := rfl

/-- Selected and excluded customer sets of `integratedPipeline` are disjoint. -/
theorem integratedPipeline_disjoint {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (w : Fin n → ℕ) (C : ℕ) (q α : ℝ) :
    Disjoint (integratedPipeline depot cust w C q α).selected
      (integratedPipeline depot cust w C q α).excluded := Finset.disjoint_sdiff
/-- Selected and excluded customer sets of `integratedPipeline` partition `Finset.univ`. -/
theorem integratedPipeline_union {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (w : Fin n → ℕ) (C : ℕ) (q α : ℝ) :
    (integratedPipeline depot cust w C q α).selected ∪
      (integratedPipeline depot cust w C q α).excluded = Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)
/-- Exact cardinality conservation `|S| + |C_excl| = n` for `integratedPipeline`. -/
theorem integratedPipeline_card_add_excluded {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (w : Fin n → ℕ) (C : ℕ) (q α : ℝ) :
    (integratedPipeline depot cust w C q α).selected.card +
      (integratedPipeline depot cust w C q α).excluded.card = n := by
  have hu := congrArg Finset.card (integratedPipeline_union depot cust w C q α)
  rw [Finset.card_union_of_disjoint (integratedPipeline_disjoint depot cust w C q α),
    Finset.card_univ, Fintype.card_fin] at hu; exact hu

/-- When customer weights match `(w i : ℝ)`, `integratedPipeline` selects a globally optimal subset
for the priority-weighted 0/1 Knapsack problem. -/
theorem integratedPipeline_isKnapsackOptimal {n : ℕ} (depot : PlanePos)
    {cust : Fin n → Customer} {w : Fin n → ℕ}
    (hw : ∀ i : Fin n, (cust i).weight = (w i : ℝ)) (C : ℕ) (q α : ℝ) :
    IsKnapsackOptimal cust (C : ℝ) q (integratedPipeline depot cust w C q α).selected :=
  customerKnapsackDP_isKnapsackOptimal hw C q

/-- `integratedPipeline` outputs a duplicate-free customer sequence visiting `selected` once. -/
theorem integratedPipeline_route_nodup {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (w : Fin n → ℕ) (C : ℕ) (q α : ℝ) :
    (integratedPipeline depot cust w C q α).route.Nodup := routeCustomerSubset_nodup depot cust α _
@[simp] theorem integratedPipeline_route_toFinset {n : ℕ} (depot : PlanePos)
    (cust : Fin n → Customer) (w : Fin n → ℕ) (C : ℕ) (q α : ℝ) :
    (integratedPipeline depot cust w C q α).route.toFinset =
      (integratedPipeline depot cust w C q α).selected :=
  routeCustomerSubset_toFinset depot cust α _
@[simp] theorem integratedPipeline_route_length {n : ℕ} (depot : PlanePos)
    (cust : Fin n → Customer) (w : Fin n → ℕ) (C : ℕ) (q α : ℝ) :
    (integratedPipeline depot cust w C q α).route.length =
      (integratedPipeline depot cust w C q α).selected.card :=
  routeCustomerSubset_length depot cust α _
theorem integratedPipeline_tourCost_eq {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (w : Fin n → ℕ) (C : ℕ) (q α : ℝ) :
    (integratedPipeline depot cust w C q α).tourCost =
      customerTourCost depot cust (integratedPipeline depot cust w C q α).route := rfl

/-- `integratedPipeline` produces a Euclidean 2-opt local optimum whose tour cost never exceeds the
constructive `vnnpRoute` initialization. -/
theorem integratedPipeline_isTwoOptLocalOptimum {n : ℕ} (depot : PlanePos)
    (cust : Fin n → Customer) (w : Fin n → ℕ) (C : ℕ) (q α : ℝ) :
    let out := integratedPipeline depot cust w C q α
    IsTwoOptLocalOptimum (euclidDist (routingNodePos depot cust)) none (out.route.map Option.some) ∧
      out.tourCost ≤ routeTourCost (euclidDist (routingNodePos depot cust)) none
        (vnnpRoute (euclidDist (routingNodePos depot cust)) (routingNodePriority cust) α none
          ((out.selected.sort (· ≤ ·)).map Option.some)) :=
  ⟨isTwoOptLocalOptimum_routeCustomerSubset depot cust α _,
   customerTourCost_routeCustomerSubset_le depot cust α _⟩

/-- Planar coordinate lookup for the `k`-th canonically sorted selected customer in `S`. -/
noncomputable def selectedCustomerPos {n : ℕ} (cust : Fin n → Customer) (S : Finset (Fin n))
    (k : Fin S.card) : PlanePos :=
  (cust ((S.sort (· ≤ ·))[k.1]'(by rw [Finset.length_sort]; exact k.2))).pos

/-- Extracts the visiting-order permutation `π : Equiv.Perm (Fin S.card)` of `S.sort (· ≤ ·)`
induced by a duplicate-free customer route `route` with `route.toFinset = S`. -/
noncomputable def routeOrderPerm {n : ℕ} {S : Finset (Fin n)} {route : List (Fin n)}
    (hnodup : route.Nodup) (hfin : route.toFinset = S) : Equiv.Perm (Fin S.card) := by
  let base := S.sort (· ≤ ·)
  have hlen_route : route.length = S.card := by rw [← hfin, List.toFinset_card_of_nodup hnodup]
  have hlen_base : base.length = S.card := Finset.length_sort (· ≤ ·)
  let f : Fin S.card → Fin S.card := fun k ↦
    have hk : k.1 < route.length := by omega
    have hmem : route[k.1]'hk ∈ base := by
      have hx : route[k.1]'hk ∈ route.toFinset := List.mem_toFinset.mpr (List.getElem_mem hk)
      rw [hfin] at hx; exact (Finset.mem_sort (· ≤ ·)).mpr hx
    ⟨base.idxOf (route[k.1]'hk), by have := List.idxOf_lt_length_of_mem hmem; omega⟩
  have hf_get : ∀ k : Fin S.card, base[(f k).1]'(by omega) = route[k.1]'(by omega) := fun k ↦ by
    simp [f]
  have hinj : Function.Injective f := fun k₁ k₂ heq ↦ by
    have hval : (f k₁).1 = (f k₂).1 := congrArg Fin.val heq
    have hget : route[k₁.1]'(by omega) = route[k₂.1]'(by omega) := by
      rw [← hf_get k₁, ← hf_get k₂]; simp only [hval]
    exact Fin.ext ((hnodup.getElem_inj_iff).mp hget)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

private lemma map_finRange_routeOrderPerm {n : ℕ} (cust : Fin n → Customer)
    {S : Finset (Fin n)} {route : List (Fin n)}
    (hnodup : route.Nodup) (hfin : route.toFinset = S) :
    (List.finRange S.card).map (selectedCustomerPos cust S ∘ routeOrderPerm hnodup hfin) =
      route.map (fun i ↦ (cust i).pos) := by
  have hlen_route : route.length = S.card := by rw [← hfin, List.toFinset_card_of_nodup hnodup]
  refine List.ext_getElem (by simp [hlen_route]) fun k _ _ ↦ ?_
  simp [selectedCustomerPos, routeOrderPerm]

private lemma chainDist_euclidDist_map_some {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer) :
    ∀ r : List (Fin n), chainDist (euclidDist (routingNodePos depot cust)) (r.map Option.some) =
      chainDist dist (r.map (fun i ↦ (cust i).pos))
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [List.map_cons, List.map_cons, chainDist_cons_cons, List.map_cons, List.map_cons,
      chainDist_cons_cons, euclidDist_routingNodePos_some_some, planeDist_eq_dist]
    congr 1; exact chainDist_euclidDist_map_some depot cust (b :: rest)

private lemma customerTourCost_eq_routeTourCost_pos {n : ℕ} (depot : PlanePos)
    (cust : Fin n → Customer) (route : List (Fin n)) :
    customerTourCost depot cust route =
      routeTourCost dist depot (route.map (fun i ↦ (cust i).pos)) := by
  rw [customerTourCost_def]
  cases route with
  | nil => simp
  | cons a rest =>
    have hlast1 : ((a :: rest).map Option.some).getLast (by simp) =
        Option.some ((a :: rest).getLast (List.cons_ne_nil _ _)) := List.getLast_map (by simp)
    have hlast2 : ((a :: rest).map (fun i ↦ (cust i).pos)).getLast (by simp) =
        (cust ((a :: rest).getLast (List.cons_ne_nil _ _))).pos := List.getLast_map (by simp)
    have hcd := chainDist_euclidDist_map_some depot cust (a :: rest)
    simp only [List.map_cons, routeTourCost_cons] at hlast1 hlast2 hcd ⊢
    rw [hlast1, hlast2, hcd, euclidDist_routingNodePos_none_some,
      euclidDist_routingNodePos_some_none, planeDist_eq_dist, planeDist_eq_dist]

/-- When `integratedPipeline` selects `2 ≤ out.selected.card` customers, its visiting sequence
induces a genuine Hamiltonian cycle `tourWalk π` on `SimpleGraph.completeGraph (Option (Fin m))`
(`m = out.selected.card`) whose closed-walk edge cost equals `out.tourCost`. -/
theorem integratedPipeline_hamiltonianCycle {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (w : Fin n → ℕ) (C : ℕ) (q α : ℝ)
    (hm : 2 ≤ (integratedPipeline depot cust w C q α).selected.card) :
    let out := integratedPipeline depot cust w C q α
    ∃ π : Equiv.Perm (Fin out.selected.card), (tourWalk π).IsHamiltonianCycle ∧
      walkEdgeCost (fun x y ↦ dist (tourNode depot (selectedCustomerPos cust out.selected) x)
        (tourNode depot (selectedCustomerPos cust out.selected) y))
        (tourWalk π) = out.tourCost := by
  intro out
  have hfin : out.route.toFinset = out.selected :=
    integratedPipeline_route_toFinset depot cust w C q α
  let π := routeOrderPerm (integratedPipeline_route_nodup depot cust w C q α) hfin
  refine ⟨π, isHamiltonianCycle_tourWalk hm π, ?_⟩
  rw [walkEdgeCost_tourWalk_eq_tourCostPerm, tourCostPerm_eq_routeTourCost,
    map_finRange_routeOrderPerm, ← customerTourCost_eq_routeTourCost_pos]; rfl

/-- Score-parameterized Greedy + `VNN-P + 2-opt` baseline pipeline. -/
noncomputable def greedyByScorePipeline {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (score : Fin n → ℝ) (C α : ℝ) : PipelineOutput n :=
  pipelineFromSelection depot cust α (greedyKnapsackByScore cust score C)
/-- Classical Greedy (`v_i / w_i`) + classical `VNN` (`α = 0`) + `2-opt` baseline pipeline. -/
noncomputable def greedyClassicalPipeline {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (C : ℝ) : PipelineOutput n :=
  pipelineFromSelection depot cust 0 (greedyKnapsackClassical cust C)
/-- Priority-weighted Greedy (`v_i p_i^q / w_i`) + `VNN-P(α) + 2-opt` baseline pipeline. -/
noncomputable def greedyPriorityPipeline {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (q C α : ℝ) : PipelineOutput n :=
  pipelineFromSelection depot cust α (greedyKnapsackPriority cust q C)

/-- Capacity feasibility and Euclidean 2-opt local optimality of `greedyClassicalPipeline`. -/
theorem greedyClassicalPipeline_valid {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    {C : ℝ} (hC : 0 ≤ C) :
    let out := greedyClassicalPipeline depot cust C
    IsKnapsackFeasible cust C out.selected ∧ out.route.Nodup ∧ out.route.toFinset = out.selected ∧
      IsTwoOptLocalOptimum (euclidDist (routingNodePos depot cust)) none
        (out.route.map Option.some) :=
  ⟨greedyKnapsackClassical_feasible cust hC, routeCustomerSubset_nodup depot cust 0 _,
   routeCustomerSubset_toFinset depot cust 0 _,
   isTwoOptLocalOptimum_routeCustomerSubset depot cust 0 _⟩
/-- Capacity feasibility and Euclidean 2-opt local optimality of `greedyPriorityPipeline`. -/
theorem greedyPriorityPipeline_valid {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (q : ℝ) {C : ℝ} (hC : 0 ≤ C) (α : ℝ) :
    let out := greedyPriorityPipeline depot cust q C α
    IsKnapsackFeasible cust C out.selected ∧ out.route.Nodup ∧ out.route.toFinset = out.selected ∧
      IsTwoOptLocalOptimum (euclidDist (routingNodePos depot cust)) none
        (out.route.map Option.some) :=
  ⟨greedyKnapsackPriority_feasible cust q hC, routeCustomerSubset_nodup depot cust α _,
   routeCustomerSubset_toFinset depot cust α _,
   isTwoOptLocalOptimum_routeCustomerSubset depot cust α _⟩

/-- Priority-weighted Knapsack objective of `greedyClassicalPipeline` never exceeds that of
`integratedPipeline` on integer-weight instances. -/
theorem knapsackObjective_greedyClassicalPipeline_le {n : ℕ} (depot : PlanePos)
    {cust : Fin n → Customer} {w : Fin n → ℕ}
    (hw : ∀ i : Fin n, (cust i).weight = (w i : ℝ)) (C : ℕ) (q α : ℝ) :
    knapsackObjective cust q (greedyClassicalPipeline depot cust (C : ℝ)).selected ≤
      knapsackObjective cust q (integratedPipeline depot cust w C q α).selected := by
  simp only [greedyClassicalPipeline, pipelineFromSelection_selected, integratedPipeline_selected,
    greedyKnapsackClassical_def]
  exact knapsackObjective_greedy_le_dp hw _ C q
/-- Priority-weighted Knapsack objective of `greedyPriorityPipeline` never exceeds that of
`integratedPipeline` on integer-weight instances. -/
theorem knapsackObjective_greedyPriorityPipeline_le {n : ℕ} (depot : PlanePos)
    {cust : Fin n → Customer} {w : Fin n → ℕ}
    (hw : ∀ i : Fin n, (cust i).weight = (w i : ℝ)) (C : ℕ) (q α₁ α₂ : ℝ) :
    knapsackObjective cust q (greedyPriorityPipeline depot cust q (C : ℝ) α₁).selected ≤
      knapsackObjective cust q (integratedPipeline depot cust w C q α₂).selected := by
  simp only [greedyPriorityPipeline, pipelineFromSelection_selected, integratedPipeline_selected,
    greedyKnapsackPriority_def]
  exact knapsackObjective_greedy_le_dp hw _ C q

/-- Under positive customer values `0 < (cust i).value`, `customerKnapsackDP` returns a nonempty
selection (`|S| > 0`) if and only if at least one customer weight satisfies `w i ≤ C`. -/
theorem customerKnapsackDP_nonempty_iff {n : ℕ} {cust : Fin n → Customer}
    (hv : ∀ i : Fin n, 0 < (cust i).value) (w : Fin n → ℕ) (C : ℕ) (q : ℝ) :
    (customerKnapsackDP cust w C q).Nonempty ↔ ∃ i : Fin n, w i ≤ C := by
  constructor
  · rintro ⟨i, hi⟩; rw [customerKnapsackDP_def] at hi
    exact ⟨i, (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans
      (knapsackDPSelect_weight_le w (fun j ↦ itemPriorityValue (cust j) q) C)⟩
  · rintro ⟨i, hi⟩; by_contra hnot
    rw [Finset.not_nonempty_iff_eq_empty, customerKnapsackDP_def] at hnot
    have hopt := sum_le_knapsackDPSelect w (fun j ↦ itemPriorityValue (cust j) q) C
      (T := {i}) (by simpa using hi)
    rw [hnot, Finset.sum_empty, Finset.sum_singleton] at hopt
    exact not_lt_of_ge hopt (itemPriorityValue_pos (hv i) q)

/-- Minimum integer order weight across a nonempty set of `n ≥ 1` candidate customers. -/
def minCustomerWeight {n : ℕ} (hn : 0 < n) (w : Fin n → ℕ) : ℕ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ w
theorem minCustomerWeight_le {n : ℕ} (hn : 0 < n) (w : Fin n → ℕ) (i : Fin n) :
    minCustomerWeight hn w ≤ w i := Finset.inf'_le w (Finset.mem_univ i)
theorem exists_eq_minCustomerWeight {n : ℕ} (hn : 0 < n) (w : Fin n → ℕ) :
    ∃ i : Fin n, w i = minCustomerWeight hn w := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ w; exact ⟨i, hi.symm⟩

/-- Flowchart capacity-adjustment loop: increments truck capacity `C` by `Δ > 0` while the
Knapsack DP selection `S` is empty, terminating as soon as `min_i w_i ≤ C`. -/
noncomputable def flowchartAdjustCapacity {n : ℕ} (hn : 0 < n) {cust : Fin n → Customer}
    (hv : ∀ i : Fin n, 0 < (cust i).value) (w : Fin n → ℕ) (C Δ : ℕ) (hΔ : 0 < Δ) (q : ℝ) : ℕ :=
  if (customerKnapsackDP cust w C q).Nonempty then C
  else flowchartAdjustCapacity hn hv w (C + Δ) Δ hΔ q
termination_by minCustomerWeight hn w + 1 - C
decreasing_by
  have hnot_ex : ¬ ∃ i : Fin n, w i ≤ C := by rwa [← customerKnapsackDP_nonempty_iff hv w C q]
  obtain ⟨i₀, hi₀⟩ := exists_eq_minCustomerWeight hn w
  have hlt : C < minCustomerWeight hn w := by by_contra hge; exact hnot_ex ⟨i₀, by omega⟩
  omega
/-- If `|S| > 0` initially, `flowchartAdjustCapacity` leaves capacity `C` unchanged. -/
theorem flowchartAdjustCapacity_of_nonempty {n : ℕ} (hn : 0 < n) {cust : Fin n → Customer}
    (hv : ∀ i : Fin n, 0 < (cust i).value) (w : Fin n → ℕ) (C Δ : ℕ) (hΔ : 0 < Δ) (q : ℝ)
    (hne : (customerKnapsackDP cust w C q).Nonempty) :
    flowchartAdjustCapacity hn hv w C Δ hΔ q = C := by
  rw [flowchartAdjustCapacity, ite_eq_left hne]
/-- `flowchartAdjustCapacity` never decreases truck capacity `C`, and advances by a nonnegative
integer multiple of `Δ`. -/
theorem exists_steps_flowchartAdjustCapacity {n : ℕ} (hn : 0 < n) {cust : Fin n → Customer}
    (hv : ∀ i : Fin n, 0 < (cust i).value) (w : Fin n → ℕ) (C Δ : ℕ) (hΔ : 0 < Δ) (q : ℝ) :
    ∃ t : ℕ, flowchartAdjustCapacity hn hv w C Δ hΔ q = C + t * Δ ∧
      (customerKnapsackDP cust w (flowchartAdjustCapacity hn hv w C Δ hΔ q) q).Nonempty := by
  induction hk : minCustomerWeight hn w + 1 - C using Nat.strong_induction_on generalizing C with
  | ind m ih =>
    rw [flowchartAdjustCapacity]
    by_cases hne : (customerKnapsackDP cust w C q).Nonempty
    · rw [ite_eq_left hne]; exact ⟨0, by simp, hne⟩
    · rw [ite_eq_right hne]
      have hnot_ex : ¬ ∃ i : Fin n, w i ≤ C := by rwa [← customerKnapsackDP_nonempty_iff hv w C q]
      obtain ⟨i₀, hi₀⟩ := exists_eq_minCustomerWeight hn w
      have hlt : C < minCustomerWeight hn w := by by_contra hge; exact hnot_ex ⟨i₀, by omega⟩
      obtain ⟨t, ht, hne'⟩ := ih _ (by omega) (C + Δ) rfl
      exact ⟨t + 1, by rw [ht]; ring, hne'⟩
/-- Complete flowchart pipeline with automatic capacity adjustment (`|S| > 0?` loop followed by
`VNN-P(α) + 2-opt`). -/
noncomputable def flowchartPipelineWithAdjust {n : ℕ} (hn : 0 < n) (depot : PlanePos)
    {cust : Fin n → Customer} (hv : ∀ i : Fin n, 0 < (cust i).value) (w : Fin n → ℕ)
    (C Δ : ℕ) (hΔ : 0 < Δ) (q α : ℝ) : PipelineOutput n :=
  integratedPipeline depot cust w (flowchartAdjustCapacity hn hv w C Δ hΔ q) q α
/-- `flowchartPipelineWithAdjust` always terminates with `0 < out.selected.card`, optimal Knapsack
selection at the adjusted capacity, and a Euclidean 2-opt locally optimal route. -/
theorem flowchartPipelineWithAdjust_nonempty_and_valid {n : ℕ} (hn : 0 < n) (depot : PlanePos)
    {cust : Fin n → Customer} (hv : ∀ i : Fin n, 0 < (cust i).value) {w : Fin n → ℕ}
    (hw : ∀ i : Fin n, (cust i).weight = (w i : ℝ)) (C Δ : ℕ) (hΔ : 0 < Δ) (q α : ℝ) :
    let C' := flowchartAdjustCapacity hn hv w C Δ hΔ q
    let out := flowchartPipelineWithAdjust hn depot hv w C Δ hΔ q α
    C ≤ C' ∧ 0 < out.selected.card ∧ IsKnapsackOptimal cust (C' : ℝ) q out.selected ∧
      IsTwoOptLocalOptimum (euclidDist (routingNodePos depot cust)) none
        (out.route.map Option.some) := by
  intro C' out
  obtain ⟨t, ht, hne⟩ := exists_steps_flowchartAdjustCapacity hn hv w C Δ hΔ q
  exact ⟨by omega, Finset.card_pos.mpr hne, integratedPipeline_isKnapsackOptimal depot hw C' q α,
    (integratedPipeline_isTwoOptLocalOptimum depot cust w C' q α).1⟩

end IntegratedPipeline

/-! ### Pipeline time-complexity step counters and quadratic/pseudo-polynomial bounds -/

section ComplexityBounds

/-- Total inner-loop Bellman update evaluations `∑ i, (C + 1 - w i)` performed across all `n`
descending capacity sweeps `cap = C downto w_i`. -/
def knapsackDPStepCount {n : ℕ} (w : Fin n → ℕ) (C : ℕ) : ℕ := ∑ i : Fin n, (C + 1 - w i)
theorem knapsackDPStepCount_def {n : ℕ} (w : Fin n → ℕ) (C : ℕ) :
    knapsackDPStepCount w C = ∑ i : Fin n, (C + 1 - w i) := rfl
private lemma length_range_filter_ge (wi : ℕ) :
    ∀ B : ℕ, ((List.range B).filter (fun cap ↦ decide (wi ≤ cap))).length = B - wi
  | 0 => by simp
  | B + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, length_range_filter_ge wi B]
    by_cases h : wi ≤ B <;> simp [h] <;> omega

/-- `knapsackDPStepCount` equals the exact sum of descending-sweep list lengths folded by
`dpDescendingSweep`. -/
theorem knapsackDPStepCount_eq_sum_sweep_lengths {n : ℕ} (w : Fin n → ℕ) (C : ℕ) :
    knapsackDPStepCount w C = ∑ i : Fin n,
      (((List.range (C + 1)).reverse.filter (fun cap ↦ decide (w i ≤ cap))).length) := by
  rw [knapsackDPStepCount_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [List.filter_reverse, List.length_reverse, length_range_filter_ge]
/-- Explicit piecewise form of `knapsackDPStepCount`. -/
theorem knapsackDPStepCount_eq_sum_ite {n : ℕ} (w : Fin n → ℕ) (C : ℕ) :
    knapsackDPStepCount w C = ∑ i : Fin n, if w i ≤ C then C - w i + 1 else 0 := by
  rw [knapsackDPStepCount_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : w i ≤ C <;> simp [h] <;> omega
/-- Unconditional `n * (C + 1)` upper bound on `knapsackDPStepCount` (allowing zero weights). -/
theorem knapsackDPStepCount_le_mul_succ {n : ℕ} (w : Fin n → ℕ) (C : ℕ) :
    knapsackDPStepCount w C ≤ n * (C + 1) :=
  (Finset.sum_le_sum (g := fun _ ↦ C + 1) fun i _ ↦ Nat.sub_le (C + 1) (w i)).trans (by simp)
/-- Exact `n * C` upper bound on `knapsackDPStepCount` for positive integer weights `1 ≤ w i`. -/
theorem knapsackDPStepCount_le_mul {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i : Fin n, 1 ≤ w i) (C : ℕ) :
    knapsackDPStepCount w C ≤ n * C :=
  (Finset.sum_le_sum (g := fun _ ↦ C) fun i _ ↦ by have := hw i; omega).trans (by simp)

/-- Total candidate score evaluations `∑ step ∈ range m, (m - step)` across the `m` greedy steps
of `VNN-P`. -/
def vnnpComparisonCount (m : ℕ) : ℕ := ∑ step ∈ Finset.range m, (m - step)
theorem vnnpComparisonCount_def (m : ℕ) :
    vnnpComparisonCount m = ∑ step ∈ Finset.range m, (m - step) := rfl
private lemma two_mul_vnnpComparisonCount (m : ℕ) :
    2 * vnnpComparisonCount m = m * (m + 1) := by
  induction m with
  | zero => simp [vnnpComparisonCount]
  | succ k ih =>
    rw [vnnpComparisonCount_def, Finset.sum_range_succ']
    have hsum : (∑ x ∈ Finset.range k, (k + 1 - (x + 1))) = vnnpComparisonCount k := by
      rw [vnnpComparisonCount_def]; exact Finset.sum_congr rfl fun x _ ↦ by omega
    rw [hsum, Nat.sub_zero, Nat.mul_add]; linarith
/-- Closed-form triangular identity `vnnpComparisonCount m = m * (m + 1) / 2`. -/
theorem vnnpComparisonCount_eq (m : ℕ) : vnnpComparisonCount m = m * (m + 1) / 2 := by
  have h := two_mul_vnnpComparisonCount m; omega
/-- Quadratic upper bound `vnnpComparisonCount m ≤ m ^ 2` for all `m : ℕ`. -/
theorem vnnpComparisonCount_le_sq (m : ℕ) : vnnpComparisonCount m ≤ m ^ 2 := by
  rcases m with _ | k
  · simp [vnnpComparisonCount]
  · nlinarith [two_mul_vnnpComparisonCount (k + 1)]

/-- Number of 2-opt pair evaluations `(twoOptPairs m).length` in one full `twoOptPass` sweep over
`0 ≤ i < j ≤ m`. -/
def twoOptSweepCheckCount (m : ℕ) : ℕ := (twoOptPairs m).length
/-- Number of interior 2-opt pair evaluations `∑ i ∈ Ico 1 m, (m - i)` over `1 ≤ i < j ≤ m`. -/
def twoOptInteriorCheckCount (m : ℕ) : ℕ := ∑ i ∈ Finset.Ico 1 m, (m - i)
private lemma list_range_map_sub_sum :
    ∀ (r m : ℕ), ((List.range r).map (fun i ↦ m - i)).sum = ∑ i ∈ Finset.range r, (m - i)
  | 0, _ => rfl
  | r + 1, m => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ, list_range_map_sub_sum r m]
/-- `twoOptSweepCheckCount m` equals `m * (m + 1) / 2`. -/
theorem twoOptSweepCheckCount_eq (m : ℕ) : twoOptSweepCheckCount m = m * (m + 1) / 2 := by
  have hdef : twoOptPairs m =
      (List.range m).flatMap (fun i ↦ (List.range (m - i)).map (fun k ↦ (i, i + 1 + k))) := rfl
  have hlen : twoOptSweepCheckCount m = vnnpComparisonCount m := by
    rw [twoOptSweepCheckCount, hdef, List.length_flatMap]
    simp only [List.length_map, List.length_range]
    rw [list_range_map_sub_sum, vnnpComparisonCount_def]
  rw [hlen, vnnpComparisonCount_eq]
/-- Per-iteration 2-opt check count satisfies `twoOptSweepCheckCount m ≤ m ^ 2`. -/
theorem twoOptSweepCheckCount_le_sq (m : ℕ) : twoOptSweepCheckCount m ≤ m ^ 2 := by
  rw [twoOptSweepCheckCount_eq, ← vnnpComparisonCount_eq]; exact vnnpComparisonCount_le_sq m
/-- Closed form `twoOptInteriorCheckCount m = (m - 1) * m / 2` and strict `< m ^ 2` bound for
`1 ≤ m`. -/
theorem twoOptInteriorCheckCount_eq_and_lt_sq (m : ℕ) :
    twoOptInteriorCheckCount m = (m - 1) * m / 2 ∧
      (1 ≤ m → twoOptInteriorCheckCount m < m ^ 2) := by
  rcases m with _ | k
  · simp [twoOptInteriorCheckCount]
  · have hico : twoOptInteriorCheckCount (k + 1) = vnnpComparisonCount k := by
      rw [twoOptInteriorCheckCount, Finset.sum_Ico_eq_sum_range, vnnpComparisonCount_def]
      simp only [Nat.add_sub_cancel]; exact Finset.sum_congr rfl fun x _ ↦ by omega
    rw [hico, vnnpComparisonCount_eq]; refine ⟨by simp, fun _ ↦ ?_⟩
    have hle : k * (k + 1) / 2 ≤ k ^ 2 := by
      rw [← vnnpComparisonCount_eq]; exact vnnpComparisonCount_le_sq k
    exact lt_of_le_of_lt hle (by nlinarith)

/-- Combined elementary step counter `knapsackDPStepCount w C + vnnpComparisonCount m +
k * twoOptSweepCheckCount m` for `m` selected customers and `k` 2-opt sweep passes. -/
def integratedStepCount {n : ℕ} (w : Fin n → ℕ) (C m k : ℕ) : ℕ :=
  knapsackDPStepCount w C + vnnpComparisonCount m + k * twoOptSweepCheckCount m
/-- Integrated `n * C + m ^ 2 * (k + 1)` and `n * C + n ^ 2 * (k + 1)` complexity bounds for
positive integer weights `1 ≤ w i` and `m ≤ n`. -/
theorem integratedStepCount_le_quadratic {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i : Fin n, 1 ≤ w i)
    (C : ℕ) {m : ℕ} (hm : m ≤ n) (k : ℕ) :
    integratedStepCount w C m k ≤ n * C + m ^ 2 * (k + 1) ∧
    n * C + m ^ 2 * (k + 1) ≤ n * C + n ^ 2 * (k + 1) := by
  have hdp := knapsackDPStepCount_le_mul hw C
  have hvnnp := vnnpComparisonCount_le_sq m
  have h2opt : k * twoOptSweepCheckCount m ≤ k * m ^ 2 :=
    Nat.mul_le_mul_left k (twoOptSweepCheckCount_le_sq m)
  have hmn : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hm 2
  exact ⟨by rw [integratedStepCount]; linarith,
    Nat.add_le_add_left (Nat.mul_le_mul_right (k + 1) hmn) (n * C)⟩
/-- End-to-end complexity specialization to `integratedPipeline` with actual `m = out.selected.card`
and actual `k = twoOptIterCount` (which satisfies `k ≤ m!`). -/
theorem integratedPipeline_complexity_bound {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    {w : Fin n → ℕ} (hw : ∀ i : Fin n, 1 ≤ w i) (C : ℕ) (q α : ℝ) :
    let out := integratedPipeline depot cust w C q α
    let initRoute := vnnpRoute (euclidDist (routingNodePos depot cust))
      (routingNodePriority cust) α none ((out.selected.sort (· ≤ ·)).map Option.some)
    let m := out.selected.card
    let k := twoOptIterCount (euclidDist (routingNodePos depot cust)) none initRoute
    m ≤ n ∧ k ≤ Nat.factorial m ∧ integratedStepCount w C m k ≤ n * C + m ^ 2 * (k + 1) := by
  intro out initRoute m k
  have hm : m ≤ n := by simpa [m] using out.selected.card_le_univ
  have hlen : initRoute.length = m := by simp [initRoute, m]
  have hk : k ≤ Nat.factorial m := by
    rw [← hlen]; exact twoOptIterCount_le_factorial _ none initRoute
  exact ⟨hm, hk, (integratedStepCount_le_quadratic hw C hm k).1⟩
/-- Base-scenario complexity arithmetic (`n = 14`, `C = 1100`, `m ≤ 14`): `14 * 1100 = 15400`,
`14 ^ 2 = 196`, `vnnpComparisonCount 14 = 105`, and `twoOptInteriorCheckCount 14 = 91`. -/
theorem baseScenario_complexity_numbers {w : Fin 14 → ℕ} (hw : ∀ i : Fin 14, 1 ≤ w i)
    {m : ℕ} (hm : m ≤ 14) (k : ℕ) :
    14 * 1100 = 15400 ∧ 14 ^ 2 = 196 ∧ vnnpComparisonCount 14 = 105 ∧
    twoOptSweepCheckCount 14 = 105 ∧ twoOptInteriorCheckCount 14 = 91 ∧
    integratedStepCount w 1100 m k ≤ 15400 + 196 * (k + 1) := by
  have hquad := integratedStepCount_le_quadratic hw 1100 hm k
  exact ⟨by norm_num, by norm_num, by rw [vnnpComparisonCount_eq],
    by rw [twoOptSweepCheckCount_eq], by rw [(twoOptInteriorCheckCount_eq_and_lt_sq 14).1],
    by linarith [hquad.1, hquad.2]⟩

end ComplexityBounds

/-! ### TSP with Profits (TSPP) taxonomy, Exact IP baseline, and decomposition limitation -/

section TSPPTaxonomyAndDecomposition

/-- A duplicate-free visiting sequence `route : List (Fin n)` covering exactly the selected subset
`S : Finset (Fin n)`. -/
def IsValidTourSelection {n : ℕ} (S : Finset (Fin n)) (route : List (Fin n)) : Prop :=
  route.Nodup ∧ route.toFinset = S
@[simp, grind =] theorem isValidTourSelection_iff {n : ℕ} {S : Finset (Fin n)}
    {route : List (Fin n)} :
    IsValidTourSelection S route ↔ route.Nodup ∧ route.toFinset = S := Iff.rfl
theorem isValidTourSelection_empty (n : ℕ) : IsValidTourSelection (∅ : Finset (Fin n)) [] :=
  ⟨List.nodup_nil, List.toFinset_nil⟩
theorem isValidTourSelection_routeCustomerSubset {n : ℕ} (depot : PlanePos)
    (cust : Fin n → Customer) (α : ℝ) (S : Finset (Fin n)) :
    IsValidTourSelection S (routeCustomerSubset depot cust α S) :=
  ⟨routeCustomerSubset_nodup depot cust α S, routeCustomerSubset_toFinset depot cust α S⟩

/-- Auxiliary list of all `Fin n` sequences of length at most `k`. -/
def boundedFinLists (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => [] :: (List.finRange n).flatMap (fun x ↦ (boundedFinLists n k).map (x :: ·))
private lemma mem_boundedFinLists {n : ℕ} :
    ∀ {k : ℕ} {L : List (Fin n)}, L.length ≤ k → L ∈ boundedFinLists n k
  | 0, L, hL => by
    rw [Nat.le_zero, List.length_eq_zero_iff] at hL; subst hL; exact List.mem_singleton_self []
  | _ + 1, [], _ => List.mem_cons_self
  | _ + 1, x :: xs, hL => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hL
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, List.mem_finRange x, ?_⟩)
    exact List.mem_map_of_mem (mem_boundedFinLists hL)
/-- Finite enumeration of all valid `(S, route)` tour-selection pairs on `Fin n`. -/
def allValidTourSelections (n : ℕ) : Finset (Finset (Fin n) × List (Fin n)) :=
  (((boundedFinLists n n).toFinset).filter List.Nodup).image (fun r ↦ (r.toFinset, r))
@[simp] theorem mem_allValidTourSelections_iff {n : ℕ} {p : Finset (Fin n) × List (Fin n)} :
    p ∈ allValidTourSelections n ↔ IsValidTourSelection p.1 p.2 := by
  rcases p with ⟨S, r⟩
  simp only [allValidTourSelections, Finset.mem_image, Finset.mem_filter, List.mem_toFinset,
    Prod.mk.injEq, isValidTourSelection_iff]
  constructor
  · rintro ⟨r', ⟨_, hnodup⟩, rfl, rfl⟩; exact ⟨hnodup, rfl⟩
  · rintro ⟨hnodup, rfl⟩
    exact ⟨r, ⟨mem_boundedFinLists (by simpa using hnodup.length_le_card), hnodup⟩, rfl, rfl⟩

/-- Total vertex profit `∑ i ∈ S, profit i` collected by a selected subset `S`. -/
def collectedProfit {n : ℕ} (profit : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := ∑ i ∈ S, profit i
@[simp, grind =] theorem collectedProfit_empty {n : ℕ} (profit : Fin n → ℝ) :
    collectedProfit profit ∅ = 0 := Finset.sum_empty

/-- Orienteering Problem (OP) feasibility: valid Euclidean tour with travel length `≤ T_max`. -/
def IsOPFeasible {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer) (T_max : ℝ)
    (S : Finset (Fin n)) (route : List (Fin n)) : Prop :=
  IsValidTourSelection S route ∧ customerTourCost depot cust route ≤ T_max
/-- Orienteering Problem (OP) global optimality: maximizes collected vertex profit subject to tour
duration/length limit `T_max`. -/
def IsOPOptimal {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer) (profit : Fin n → ℝ)
    (T_max : ℝ) (S : Finset (Fin n)) (route : List (Fin n)) : Prop :=
  IsOPFeasible depot cust T_max S route ∧ ∀ S' route', IsOPFeasible depot cust T_max S' route' →
    collectedProfit profit S' ≤ collectedProfit profit S
/-- Every Orienteering Problem instance with `0 ≤ T_max` admits a global optimum. -/
theorem exists_isOPOptimal {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (profit : Fin n → ℝ) {T_max : ℝ} (hT : 0 ≤ T_max) :
    ∃ S route, IsOPOptimal depot cust profit T_max S route := by
  classical
  let feas := (allValidTourSelections n).filter fun p ↦ customerTourCost depot cust p.2 ≤ T_max
  obtain ⟨⟨S, route⟩, hmem, hmax⟩ :=
    Finset.exists_max_image feas (fun p ↦ collectedProfit profit p.1) ⟨(∅, []), by simp [feas, hT]⟩
  obtain ⟨hval, hcost⟩ := Finset.mem_filter.mp hmem
  exact ⟨S, route, ⟨mem_allValidTourSelections_iff.mp hval, hcost⟩, fun S' route' h' ↦
    hmax (S', route') (Finset.mem_filter.mpr ⟨mem_allValidTourSelections_iff.mpr h'.1, h'.2⟩)⟩

/-- Prize-Collecting TSP (PCTSP) feasibility: valid tour collecting profit at least `P_min`. -/
def IsPCTSPFeasible {n : ℕ} (profit : Fin n → ℝ) (P_min : ℝ)
    (S : Finset (Fin n)) (route : List (Fin n)) : Prop :=
  IsValidTourSelection S route ∧ P_min ≤ collectedProfit profit S
/-- Prize-Collecting TSP (PCTSP) global optimality: minimizes closed Euclidean tour length subject
to minimum collected profit `P_min`. -/
def IsPCTSPOptimal {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer) (profit : Fin n → ℝ)
    (P_min : ℝ) (S : Finset (Fin n)) (route : List (Fin n)) : Prop :=
  IsPCTSPFeasible profit P_min S route ∧ ∀ S' route', IsPCTSPFeasible profit P_min S' route' →
    customerTourCost depot cust route ≤ customerTourCost depot cust route'
/-- Whenever `P_min` does not exceed total available profit `∑ i, profit i`, the Prize-Collecting
TSP admits a global optimum. -/
theorem exists_isPCTSPOptimal {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (profit : Fin n → ℝ) {P_min : ℝ} (hP : P_min ≤ collectedProfit profit Finset.univ) :
    ∃ S route, IsPCTSPOptimal depot cust profit P_min S route := by
  classical
  let feas := (allValidTourSelections n).filter fun p ↦ P_min ≤ collectedProfit profit p.1
  let uList := (Finset.univ : Finset (Fin n)).sort (· ≤ ·)
  have hu : IsValidTourSelection Finset.univ uList :=
    ⟨Finset.sort_nodup _ _, by ext i; simp [uList]⟩
  have hfull : (Finset.univ, uList) ∈ feas :=
    Finset.mem_filter.mpr ⟨mem_allValidTourSelections_iff.mpr hu, hP⟩
  obtain ⟨⟨S, route⟩, hmem, hmin⟩ :=
    Finset.exists_min_image feas (fun p ↦ customerTourCost depot cust p.2) ⟨_, hfull⟩
  obtain ⟨hval, hprof⟩ := Finset.mem_filter.mp hmem
  exact ⟨S, route, ⟨mem_allValidTourSelections_iff.mp hval, hprof⟩, fun S' route' h' ↦
    hmin (S', route') (Finset.mem_filter.mpr ⟨mem_allValidTourSelections_iff.mpr h'.1, h'.2⟩)⟩

/-- Profitable Tour Problem (PTP) net objective `collectedProfit profit S - λ * D(route)`. -/
noncomputable def ptpObjective {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (profit : Fin n → ℝ) (costWeight : ℝ) (S : Finset (Fin n)) (route : List (Fin n)) : ℝ :=
  collectedProfit profit S - costWeight * customerTourCost depot cust route
/-- Profitable Tour Problem (PTP) global optimality: maximizes net profit minus weighted travel
distance over all valid tour selections. -/
def IsPTPOptimal {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer) (profit : Fin n → ℝ)
    (costWeight : ℝ) (S : Finset (Fin n)) (route : List (Fin n)) : Prop :=
  IsValidTourSelection S route ∧ ∀ S' route', IsValidTourSelection S' route' →
    ptpObjective depot cust profit costWeight S' route' ≤
      ptpObjective depot cust profit costWeight S route
/-- Unconditional existence of a global Profitable Tour Problem optimum with nonnegative net
objective. -/
theorem exists_isPTPOptimal {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (profit : Fin n → ℝ) (costWeight : ℝ) :
    ∃ S route, IsPTPOptimal depot cust profit costWeight S route ∧
      0 ≤ ptpObjective depot cust profit costWeight S route := by
  have hempty : (∅, []) ∈ allValidTourSelections n :=
    mem_allValidTourSelections_iff.mpr (isValidTourSelection_empty n)
  obtain ⟨⟨S, route⟩, hmem, hmax⟩ := Finset.exists_max_image (allValidTourSelections n)
    (fun p ↦ ptpObjective depot cust profit costWeight p.1 p.2) ⟨_, hempty⟩
  have hopt : IsPTPOptimal depot cust profit costWeight S route :=
    ⟨mem_allValidTourSelections_iff.mp hmem,
     fun S' route' h' ↦ hmax (S', route') (mem_allValidTourSelections_iff.mpr h')⟩
  exact ⟨S, route, hopt, by simpa [ptpObjective] using hopt.2 ∅ [] (isValidTourSelection_empty n)⟩

/-- Capacitated Integrated TSPP feasibility: valid Euclidean tour `(S, route)` whose selected order
weights satisfy the vehicle load limit `knapsackTotalWeight cust S ≤ C`. -/
def IsCapacitatedTSPPFeasible {n : ℕ} (cust : Fin n → Customer) (C : ℝ)
    (S : Finset (Fin n)) (route : List (Fin n)) : Prop :=
  IsValidTourSelection S route ∧ IsKnapsackFeasible cust C S
@[simp, grind =] theorem isCapacitatedTSPPFeasible_iff {n : ℕ} {cust : Fin n → Customer} {C : ℝ}
    {S : Finset (Fin n)} {route : List (Fin n)} :
    IsCapacitatedTSPPFeasible cust C S route ↔
      IsValidTourSelection S route ∧ IsKnapsackFeasible cust C S := Iff.rfl
/-- `integratedPipeline` always produces a feasible solution to the Capacitated Integrated TSPP on
integer-weight instances. -/
theorem integratedPipeline_capacitatedTSPPFeasible {n : ℕ} (depot : PlanePos)
    {cust : Fin n → Customer} {w : Fin n → ℕ}
    (hw : ∀ i : Fin n, (cust i).weight = (w i : ℝ)) (C : ℕ) (q α : ℝ) :
    let out := integratedPipeline depot cust w C q α
    IsCapacitatedTSPPFeasible cust (C : ℝ) out.selected out.route :=
  ⟨⟨integratedPipeline_route_nodup depot cust w C q α,
    integratedPipeline_route_toFinset depot cust w C q α⟩, customerKnapsackDP_feasible hw C q⟩

/-- Integrated Exact IP net utility `knapsackObjective cust q S - β * customerTourCost ...`. -/
noncomputable def exactIPNetObjective {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (q β : ℝ) (S : Finset (Fin n)) (route : List (Fin n)) : ℝ :=
  knapsackObjective cust q S - β * customerTourCost depot cust route
/-- Global Exact IP net-utility optimality over all capacity-feasible Euclidean tour selections. -/
def IsExactIPNetOptimal {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer) (C q β : ℝ)
    (S : Finset (Fin n)) (route : List (Fin n)) : Prop :=
  IsCapacitatedTSPPFeasible cust C S route ∧
    ∀ S' route', IsCapacitatedTSPPFeasible cust C S' route' →
      exactIPNetObjective depot cust q β S' route' ≤ exactIPNetObjective depot cust q β S route
/-- Global Lexicographic Exact IP optimality (maximizing priority-weighted Knapsack objective first
and minimizing Euclidean tour distance among optimal selections). -/
def IsExactIPLexOptimal {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer) (C q : ℝ)
    (S : Finset (Fin n)) (route : List (Fin n)) : Prop :=
  IsCapacitatedTSPPFeasible cust C S route ∧
    ∀ S' route', IsCapacitatedTSPPFeasible cust C S' route' →
      knapsackObjective cust q S' < knapsackObjective cust q S ∨
        (knapsackObjective cust q S' = knapsackObjective cust q S ∧
          customerTourCost depot cust route ≤ customerTourCost depot cust route')
/-- Existence of a global Exact IP net-utility optimum for every `0 ≤ C`. -/
theorem exists_isExactIPNetOptimal {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    {C : ℝ} (hC : 0 ≤ C) (q β : ℝ) :
    ∃ S route, IsExactIPNetOptimal depot cust C q β S route := by
  classical
  let feas := (allValidTourSelections n).filter fun p ↦ IsKnapsackFeasible cust C p.1
  obtain ⟨⟨S, route⟩, hmem, hmax⟩ := Finset.exists_max_image feas
    (fun p ↦ exactIPNetObjective depot cust q β p.1 p.2) ⟨(∅, []), by simp [feas, hC]⟩
  obtain ⟨hval, hcap⟩ := Finset.mem_filter.mp hmem
  exact ⟨S, route, ⟨mem_allValidTourSelections_iff.mp hval, hcap⟩, fun S' route' h' ↦
    hmax (S', route') (Finset.mem_filter.mpr ⟨mem_allValidTourSelections_iff.mpr h'.1, h'.2⟩)⟩
/-- Existence of a global Lexicographic Exact IP optimum for every `0 ≤ C`. -/
theorem exists_isExactIPLexOptimal {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    {C : ℝ} (hC : 0 ≤ C) (q : ℝ) :
    ∃ S route, IsExactIPLexOptimal depot cust C q S route := by
  classical
  let feas := (allValidTourSelections n).filter fun p ↦ IsKnapsackFeasible cust C p.1
  obtain ⟨p₁, hp₁_mem, hp₁_max⟩ := Finset.exists_max_image feas
    (fun p ↦ knapsackObjective cust q p.1) ⟨(∅, []), by simp [feas, hC]⟩
  let top := feas.filter fun p ↦ knapsackObjective cust q p.1 = knapsackObjective cust q p₁.1
  obtain ⟨⟨S, route⟩, hmem_top, hmin_cost⟩ := Finset.exists_min_image top
    (fun p ↦ customerTourCost depot cust p.2) ⟨p₁, Finset.mem_filter.mpr ⟨hp₁_mem, rfl⟩⟩
  obtain ⟨hmem_feas, hobj_eq⟩ := Finset.mem_filter.mp hmem_top
  obtain ⟨hval, hcap⟩ := Finset.mem_filter.mp hmem_feas
  refine ⟨S, route, ⟨mem_allValidTourSelections_iff.mp hval, hcap⟩, fun S' route' h' ↦ ?_⟩
  have h'_mem : (S', route') ∈ feas :=
    Finset.mem_filter.mpr ⟨mem_allValidTourSelections_iff.mpr h'.1, h'.2⟩
  rcases lt_or_eq_of_le (hobj_eq ▸ hp₁_max (S', route') h'_mem) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, hmin_cost (S', route') (Finset.mem_filter.mpr ⟨h'_mem, heq.trans hobj_eq⟩)⟩

/-- Additive optimality gap relative to an Exact IP reference solution `(S*, route*)`. -/
noncomputable def exactIPNetGap {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer) (q β : ℝ)
    (S_opt : Finset (Fin n)) (route_opt : List (Fin n))
    (S : Finset (Fin n)) (route : List (Fin n)) : ℝ :=
  exactIPNetObjective depot cust q β S_opt route_opt - exactIPNetObjective depot cust q β S route
/-- Relative optimality gap `(objOpt - objHeur) / objOpt` relative to Exact IP. -/
noncomputable def exactIPRelGap (objOpt objHeur : ℝ) : ℝ := (objOpt - objHeur) / objOpt
@[simp, grind =] theorem exactIPNetGap_self {n : ℕ} (depot : PlanePos) (cust : Fin n → Customer)
    (q β : ℝ) (S : Finset (Fin n)) (route : List (Fin n)) :
    exactIPNetGap depot cust q β S route S route = 0 := sub_self _
@[simp, grind =] theorem exactIPRelGap_self (objOpt : ℝ) :
    exactIPRelGap objOpt objOpt = 0 := by simp [exactIPRelGap]
/-- Any capacity-feasible tour selection has nonnegative additive and relative optimality gap
against an Exact IP optimum (when `0 < objOpt`). -/
theorem exactIPGap_nonneg {n : ℕ} {depot : PlanePos} {cust : Fin n → Customer} {C q β : ℝ}
    {S_opt : Finset (Fin n)} {route_opt : List (Fin n)}
    (hopt : IsExactIPNetOptimal depot cust C q β S_opt route_opt)
    {S : Finset (Fin n)} {route : List (Fin n)}
    (hfeas : IsCapacitatedTSPPFeasible cust C S route) :
    0 ≤ exactIPNetGap depot cust q β S_opt route_opt S route ∧
      (0 < exactIPNetObjective depot cust q β S_opt route_opt →
        0 ≤ exactIPRelGap (exactIPNetObjective depot cust q β S_opt route_opt)
          (exactIPNetObjective depot cust q β S route)) := by
  have hsub : 0 ≤ exactIPNetGap depot cust q β S_opt route_opt S route :=
    sub_nonneg.mpr (hopt.2 S route hfeas)
  exact ⟨hsub, fun hpos ↦ div_nonneg hsub hpos.le⟩
/-- Geometry-blindness of `customerKnapsackDP`: relocating customer positions in `ℝ²` while keeping
priorities, values, and weights fixed leaves the selected subset completely unchanged. -/
theorem customerKnapsackDP_congr_pos {n : ℕ} {cust₁ cust₂ : Fin n → Customer}
    (hp : ∀ i : Fin n, (cust₁ i).priority = (cust₂ i).priority)
    (hv : ∀ i : Fin n, (cust₁ i).value = (cust₂ i).value)
    (w : Fin n → ℕ) (C : ℕ) (q : ℝ) :
    customerKnapsackDP cust₁ w C q = customerKnapsackDP cust₂ w C q := by
  rw [customerKnapsackDP_def, customerKnapsackDP_def]
  have hfun : (fun i ↦ itemPriorityValue (cust₁ i) q) =
      (fun i ↦ itemPriorityValue (cust₂ i) q) := by
    funext i; rw [itemPriorityValue_def, itemPriorityValue_def, hp i, hv i]
  rw [hfun]

private lemma subset_fin2_dichotomy (T : Finset (Fin 2)) :
    T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ T <;> by_cases h1 : (1 : Fin 2) ∈ T
  · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1])))
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1]))
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1])))
  · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1])

private lemma singleton_route_of_valid {n : ℕ} {i : Fin n} {r : List (Fin n)}
    (h : IsValidTourSelection {i} r) : r = [i] := by
  have hlen : r.length = 1 := by
    rw [← List.toFinset_card_of_nodup h.1, h.2, Finset.card_singleton]
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hmem : a ∈ ({i} : Finset (Fin n)) := by rw [← h.2]; simp
  rw [Finset.mem_singleton.mp hmem]

private lemma planeDist_planePoint_horiz {x₁ x₂ y : ℝ} (h : x₁ ≤ x₂) :
    planeDist (planePoint x₁ y) (planePoint x₂ y) = x₂ - x₁ := by
  rw [planeDist_planePoint]
  have hsq : (x₁ - x₂) ^ 2 + (y - y) ^ 2 = (x₂ - x₁) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by linarith)]

/-- Main structural theorem on the hierarchical decomposition limitation (`Knapsack → TSP`):
there exists a positive planar Euclidean instance on `[0, 100] × [0, 100]` at the adopted parameters
(`q = 2`, `α = 0.55`, depot `(50, 50)`) with a nearby low-priority customer (`0`) and a distant
high-priority customer (`1`) such that:
1. `integratedPipeline` excludes the nearby low-priority customer (`0 ∈ out.excluded`) and selects
   the distant high-priority customer (`out.selected = {1}`);
2. the global Exact IP optimum `(S*, route*) = ({0}, [0])` is capacity-feasible, achieves strictly
   smaller Euclidean tour distance (`2 < 100`), strictly larger raw revenue, strictly larger
   Profitable Tour Problem net value, and strictly larger Exact IP net objective (`125 < 198`, i.e.
   strictly positive Exact IP optimality gap). -/
theorem exists_hierarchical_decomposition_suboptimal :
    ∃ (depot : PlanePos) (cust : Fin 2 → Customer) (w : Fin 2 → ℕ) (C : ℕ)
      (S_ip : Finset (Fin 2)) (route_ip : List (Fin 2)),
      depot = planePoint 50 50 ∧
      (∀ i : Fin 2, (cust i).IsPositive) ∧
      (∀ i : Fin 2, 1 ≤ w i ∧ (cust i).weight = (w i : ℝ)) ∧
      (cust 0).priority = .low ∧ (cust 1).priority = .high ∧
      planeDist depot (cust 0).pos < planeDist depot (cust 1).pos ∧
      let out := integratedPipeline depot cust w C 2 0.55
      0 ∈ out.excluded ∧ out.selected = {1} ∧
      IsExactIPNetOptimal depot cust (C : ℝ) 2 1 S_ip route_ip ∧
      customerTourCost depot cust route_ip < out.tourCost ∧
      knapsackRevenue cust out.selected < knapsackRevenue cust S_ip ∧
      ptpObjective depot cust (fun i ↦ (cust i).value) 1 out.selected out.route <
        ptpObjective depot cust (fun i ↦ (cust i).value) 1 S_ip route_ip ∧
      0 < exactIPNetGap depot cust 2 1 S_ip route_ip out.selected out.route := by
  let depot : PlanePos := planePoint 50 50
  let cust : Fin 2 → Customer := ![mkCustomer 51 50 .low 10 200, mkCustomer 100 50 .high 10 25]
  let w : Fin 2 → ℕ := ![10, 10]
  have hpos : ∀ i : Fin 2, (cust i).IsPositive := fun i ↦ by
    fin_cases i <;> exact mkCustomer_isPositive _ _ _ (by norm_num) (by norm_num)
  have hw : ∀ i : Fin 2, (cust i).weight = (w i : ℝ) := fun i ↦ by fin_cases i <;> simp [cust, w]
  have hw1 : ∀ i : Fin 2, 1 ≤ w i ∧ (cust i).weight = (w i : ℝ) := fun i ↦ by
    fin_cases i <;> exact ⟨by decide, hw _⟩
  have hd0 : planeDist depot (cust 0).pos = 1 := by
    simp only [depot, cust, Matrix.cons_val_zero, mkCustomer_pos]
    rw [planeDist_planePoint_horiz (by norm_num)]; norm_num
  have hd1 : planeDist depot (cust 1).pos = 50 := by
    simp only [depot, cust, Matrix.cons_val_one, Matrix.cons_val_zero, mkCustomer_pos]
    rw [planeDist_planePoint_horiz (by norm_num)]; norm_num
  have hnot_both : ¬ IsKnapsackFeasible cust ((10 : ℕ) : ℝ) {0, 1} := by
    rw [isKnapsackFeasible_iff, knapsackTotalWeight_def]; simp [cust]
  have hobj0 : knapsackObjective cust 2 {0} = 200 := by simp [cust]
  have hobj1 : knapsackObjective cust 2 {1} = 225 := by simp [cust]; norm_num
  have hsel : (integratedPipeline depot cust w 10 2 0.55).selected = {1} := by
    obtain ⟨hfeas, hmax⟩ := integratedPipeline_isKnapsackOptimal depot hw 10 2 0.55
    have hge := hmax {1} (by rw [isKnapsackFeasible_iff, knapsackTotalWeight_def]; simp [cust])
    rcases subset_fin2_dichotomy (integratedPipeline depot cust w 10 2 0.55).selected with
      h | h | h | h
    · rw [h, knapsackObjective_empty, hobj1] at hge; norm_num at hge
    · rw [h, hobj0, hobj1] at hge; norm_num at hge
    · exact h
    · rw [h] at hfeas; exact absurd hfeas hnot_both
  have hroute : (integratedPipeline depot cust w 10 2 0.55).route = [1] :=
    singleton_route_of_valid ⟨integratedPipeline_route_nodup depot cust w 10 2 0.55, by
      rw [integratedPipeline_route_toFinset, hsel]⟩
  have hcost_out : (integratedPipeline depot cust w 10 2 0.55).tourCost = 100 := by
    rw [integratedPipeline_tourCost_eq, hroute, customerTourCost_singleton, hd1]; norm_num
  have hcost_ip : customerTourCost depot cust [0] = 2 := by
    rw [customerTourCost_singleton, hd0]; norm_num
  have hip_feas : IsCapacitatedTSPPFeasible cust ((10 : ℕ) : ℝ) {0} [0] := by
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    rw [isKnapsackFeasible_iff, knapsackTotalWeight_def]; simp [cust]
  have hip_opt : IsExactIPNetOptimal depot cust ((10 : ℕ) : ℝ) 2 1 {0} [0] := by
    refine ⟨hip_feas, fun S' route' ⟨hval', hcap'⟩ ↦ ?_⟩
    rcases subset_fin2_dichotomy S' with rfl | rfl | rfl | rfl
    · have hr : route' = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by
        have : x ∈ (∅ : Finset (Fin 2)) := hval'.2 ▸ List.mem_toFinset.mpr hx; simp at this
      subst hr; simp [exactIPNetObjective, hobj0, hcost_ip]; norm_num
    · rw [singleton_route_of_valid hval']
    · rw [singleton_route_of_valid hval']
      simp only [exactIPNetObjective, hobj1, hobj0, customerTourCost_singleton, hd1, hd0]; norm_num
    · exact absurd hcap' hnot_both
  refine ⟨depot, cust, w, 10, {0}, [0], rfl, hpos, hw1, by simp [cust], by simp [cust],
    by linarith, ?_, hsel, hip_opt, by linarith, ?_, ?_, ?_⟩
  · change (0 : Fin 2) ∈ Finset.univ \ (integratedPipeline depot cust w 10 2 0.55).selected
    rw [hsel]; decide
  · rw [hsel]; simp [cust]; norm_num
  · rw [hsel, hroute, ptpObjective, ptpObjective, customerTourCost_singleton, hd1, hcost_ip]
    simp [collectedProfit, cust]; norm_num
  · simp only [exactIPNetGap, exactIPNetObjective, hsel, hroute, hobj0, hobj1, hcost_ip,
      customerTourCost_singleton, hd1]; norm_num

private lemma lex_suboptimal_witness_of_selects_far {depot : PlanePos} {cust : Fin 2 → Customer}
    {w : Fin 2 → ℕ} (hw_c : ∀ i : Fin 2, 1 ≤ w i ∧ (cust i).weight = (w i : ℝ))
    (hw_eq : w = ![10, 10]) (hobj : ∀ i : Fin 2, knapsackObjective cust 2 {i} = 900)
    {iNear iFar : Fin 2} (hne : iNear ≠ iFar)
    (hdNear : planeDist depot (cust iNear).pos = 1)
    (hdFar : planeDist depot (cust iFar).pos = 50)
    (hout_sel : (integratedPipeline depot cust w 10 2 0.55).selected = {iFar}) :
    IsExactIPLexOptimal depot cust ((10 : ℕ) : ℝ) 2 {iNear} [iNear] ∧
      let out := integratedPipeline depot cust w 10 2 0.55
      knapsackObjective cust 2 out.selected = knapsackObjective cust 2 {iNear} ∧
      customerTourCost depot cust [iNear] < out.tourCost ∧
      ¬ IsExactIPLexOptimal depot cust ((10 : ℕ) : ℝ) 2 out.selected out.route := by
  have hw : ∀ i : Fin 2, (cust i).weight = (w i : ℝ) := fun i ↦ (hw_c i).2
  have hnot_both : ¬ IsKnapsackFeasible cust ((10 : ℕ) : ℝ) {0, 1} := by
    rw [isKnapsackFeasible_iff, knapsackTotalWeight_def]; simp [hw, hw_eq]
  have hfeas_near : IsCapacitatedTSPPFeasible cust ((10 : ℕ) : ℝ) {iNear} [iNear] := by
    refine ⟨⟨by simp, by simp⟩, ?_⟩
    rw [isKnapsackFeasible_iff, knapsackTotalWeight_def, Finset.sum_singleton, hw iNear]
    fin_cases iNear <;> simp [hw_eq]
  have hlex : IsExactIPLexOptimal depot cust ((10 : ℕ) : ℝ) 2 {iNear} [iNear] := by
    refine ⟨hfeas_near, fun S' r' ⟨hv', hc'⟩ ↦ ?_⟩
    have hcases : S' = ∅ ∨ S' = {iNear} ∨ S' = {iFar} ∨ S' = {0, 1} := by
      rcases subset_fin2_dichotomy S' with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · fin_cases iNear <;> fin_cases iFar <;> simp_all
      · fin_cases iNear <;> fin_cases iFar <;> simp_all
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hcases with rfl | rfl | rfl | rfl
    · left; rw [knapsackObjective_empty, hobj iNear]; norm_num
    · right; rw [singleton_route_of_valid hv']; exact ⟨rfl, le_rfl⟩
    · right
      rw [singleton_route_of_valid hv', hobj iFar, hobj iNear, customerTourCost_singleton,
        customerTourCost_singleton, hdNear, hdFar]
      exact ⟨rfl, by norm_num⟩
    · exact absurd hc' hnot_both
  have hout_r : (integratedPipeline depot cust w 10 2 0.55).route = [iFar] :=
    singleton_route_of_valid ⟨integratedPipeline_route_nodup depot cust w 10 2 0.55, by
      rw [integratedPipeline_route_toFinset, hout_sel]⟩
  refine ⟨hlex, by rw [hout_sel, hobj iFar, hobj iNear], ?_, fun hout_lex ↦ ?_⟩
  · rw [integratedPipeline_tourCost_eq, hout_r, customerTourCost_singleton,
      customerTourCost_singleton, hdNear, hdFar]; norm_num
  · have hcmp := hout_lex.2 {iNear} [iNear] hfeas_near
    rw [hout_sel, hout_r, hobj iNear, hobj iFar, customerTourCost_singleton,
      customerTourCost_singleton, hdFar, hdNear] at hcmp
    rcases hcmp with hlt | ⟨_, hle⟩ <;> linarith

/-- Lexicographic decomposition limitation: even when priority-weighted Knapsack objective is
treated as strictly dominant (`IsExactIPLexOptimal`), geometry-blindness of `customerKnapsackDP`
produces a strictly longer Euclidean tour than the global Lexicographic Exact IP optimum on a
positive 2-customer Euclidean instance. -/
theorem exists_lexicographic_decomposition_suboptimal :
    ∃ (depot : PlanePos) (cust : Fin 2 → Customer) (w : Fin 2 → ℕ) (C : ℕ)
      (S_lex : Finset (Fin 2)) (route_lex : List (Fin 2)),
      (∀ i : Fin 2, (cust i).IsPositive) ∧
      (∀ i : Fin 2, 1 ≤ w i ∧ (cust i).weight = (w i : ℝ)) ∧
      IsExactIPLexOptimal depot cust (C : ℝ) 2 S_lex route_lex ∧
      let out := integratedPipeline depot cust w C 2 0.55
      knapsackObjective cust 2 out.selected = knapsackObjective cust 2 S_lex ∧
      customerTourCost depot cust route_lex < out.tourCost ∧
      ¬ IsExactIPLexOptimal depot cust (C : ℝ) 2 out.selected out.route := by
  let depot : PlanePos := planePoint 50 50
  let w : Fin 2 → ℕ := ![10, 10]
  let tmpl : Fin 2 → Customer := ![mkCustomer 50 50 .high 10 100, mkCustomer 50 50 .high 10 100]
  have htmpl_w : ∀ i : Fin 2, (tmpl i).weight = (w i : ℝ) := fun i ↦ by
    fin_cases i <;> simp [tmpl, w]
  have hnot_both_tmpl : ¬ IsKnapsackFeasible tmpl ((10 : ℕ) : ℝ) {0, 1} := by
    rw [isKnapsackFeasible_iff, knapsackTotalWeight_def]; simp [tmpl]
  obtain ⟨hfeas_t, hmax_t⟩ := customerKnapsackDP_isKnapsackOptimal htmpl_w 10 2
  have h01 : customerKnapsackDP tmpl w 10 2 = {0} ∨ customerKnapsackDP tmpl w 10 2 = {1} := by
    have hge := hmax_t {0} (by rw [isKnapsackFeasible_iff, knapsackTotalWeight_def]; simp [tmpl])
    rcases subset_fin2_dichotomy (customerKnapsackDP tmpl w 10 2) with h | h | h | h
    · rw [h, knapsackObjective_empty, knapsackObjective_singleton] at hge
      simp [tmpl] at hge; norm_num at hge
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at hfeas_t; exact absurd hfeas_t hnot_both_tmpl
  let cust : Fin 2 → Customer :=
    if (0 : Fin 2) ∈ customerKnapsackDP tmpl w 10 2 then
      ![mkCustomer 100 50 .high 10 100, mkCustomer 51 50 .high 10 100]
    else ![mkCustomer 51 50 .high 10 100, mkCustomer 100 50 .high 10 100]
  have hp_eq : ∀ i : Fin 2, (cust i).priority = (tmpl i).priority := fun i ↦ by
    by_cases h : (0 : Fin 2) ∈ customerKnapsackDP tmpl w 10 2 <;>
      fin_cases i <;> simp [cust, tmpl, h]
  have hv_eq : ∀ i : Fin 2, (cust i).value = (tmpl i).value := fun i ↦ by
    by_cases h : (0 : Fin 2) ∈ customerKnapsackDP tmpl w 10 2 <;>
      fin_cases i <;> simp [cust, tmpl, h]
  have hpos : ∀ i : Fin 2, (cust i).IsPositive := fun i ↦ by
    by_cases h : (0 : Fin 2) ∈ customerKnapsackDP tmpl w 10 2 <;>
      fin_cases i <;> simp only [cust, h, ↓reduceIte] <;>
      exact mkCustomer_isPositive _ _ _ (by norm_num) (by norm_num)
  have hw_c : ∀ i : Fin 2, 1 ≤ w i ∧ (cust i).weight = (w i : ℝ) := fun i ↦ by
    by_cases h : (0 : Fin 2) ∈ customerKnapsackDP tmpl w 10 2 <;>
      fin_cases i <;> simp [cust, w, h]
  have hdp_eq : customerKnapsackDP cust w 10 2 = customerKnapsackDP tmpl w 10 2 :=
    customerKnapsackDP_congr_pos hp_eq hv_eq w 10 2
  have hobj_sing : ∀ i : Fin 2, knapsackObjective cust 2 {i} = 900 := fun i ↦ by
    rw [knapsackObjective_singleton, itemPriorityValue_two, hp_eq i, hv_eq i]
    fin_cases i <;> simp [tmpl] <;> norm_num
  rcases h01 with hsel0 | hsel1
  · have hcust_def : cust = ![mkCustomer 100 50 .high 10 100, mkCustomer 51 50 .high 10 100] :=
      ite_eq_left (by rw [hsel0]; simp)
    have hd0 : planeDist depot (cust 0).pos = 50 := by
      rw [hcust_def]; simp only [depot, Matrix.cons_val_zero, mkCustomer_pos]
      rw [planeDist_planePoint_horiz (by norm_num)]; norm_num
    have hd1 : planeDist depot (cust 1).pos = 1 := by
      rw [hcust_def]; simp only [depot, Matrix.cons_val_one, Matrix.cons_val_zero, mkCustomer_pos]
      rw [planeDist_planePoint_horiz (by norm_num)]; norm_num
    obtain ⟨hlex, heq, hlt, hnot⟩ := lex_suboptimal_witness_of_selects_far hw_c rfl hobj_sing
      (by decide : (1 : Fin 2) ≠ 0) hd1 hd0 (by rw [integratedPipeline_selected, hdp_eq, hsel0])
    exact ⟨depot, cust, w, 10, {1}, [1], hpos, hw_c, hlex, heq, hlt, hnot⟩
  · have hcust_def : cust = ![mkCustomer 51 50 .high 10 100, mkCustomer 100 50 .high 10 100] :=
      ite_eq_right (by rw [hsel1]; decide)
    have hd0 : planeDist depot (cust 0).pos = 1 := by
      rw [hcust_def]; simp only [depot, Matrix.cons_val_zero, mkCustomer_pos]
      rw [planeDist_planePoint_horiz (by norm_num)]; norm_num
    have hd1 : planeDist depot (cust 1).pos = 50 := by
      rw [hcust_def]; simp only [depot, Matrix.cons_val_one, Matrix.cons_val_zero, mkCustomer_pos]
      rw [planeDist_planePoint_horiz (by norm_num)]; norm_num
    obtain ⟨hlex, heq, hlt, hnot⟩ := lex_suboptimal_witness_of_selects_far hw_c rfl hobj_sing
      (by decide : (0 : Fin 2) ≠ 1) hd0 hd1 (by rw [integratedPipeline_selected, hdp_eq, hsel1])
    exact ⟨depot, cust, w, 10, {0}, [0], hpos, hw_c, hlex, heq, hlt, hnot⟩

end TSPPTaxonomyAndDecomposition

/-! ### Base-scenario KPIs, priority-denominator counting, and 14-customer Euclidean witness -/

section BaseScenarioVerification

/-- Unused vehicle capacity slack `C - knapsackTotalWeight cust S`. -/
def capacitySlack {n : ℕ} (cust : Fin n → Customer) (C : ℝ) (S : Finset (Fin n)) : ℝ :=
  C - knapsackTotalWeight cust S
/-- Vehicle capacity utilization ratio `knapsackTotalWeight cust S / C`. -/
noncomputable def capacityUtilization {n : ℕ} (cust : Fin n → Customer) (C : ℝ)
    (S : Finset (Fin n)) : ℝ := knapsackTotalWeight cust S / C
/-- Residual capacity slack ratio `capacitySlack cust C S / C`. -/
noncomputable def slackFraction {n : ℕ} (cust : Fin n → Customer) (C : ℝ)
    (S : Finset (Fin n)) : ℝ := capacitySlack cust C S / C
/-- Fraction `|S| / n` of candidate customers served. -/
noncomputable def customerCoverage {n : ℕ} (S : Finset (Fin n)) : ℝ := (S.card : ℝ) / (n : ℝ)

/-- Utilization plus slack fraction equals `1` for any nonzero vehicle capacity `C ≠ 0`. -/
theorem capacityUtilization_add_slackFraction {n : ℕ} (cust : Fin n → Customer) {C : ℝ}
    (hC : C ≠ 0) (S : Finset (Fin n)) :
    capacityUtilization cust C S + slackFraction cust C S = 1 := by
  simp only [capacityUtilization, slackFraction, capacitySlack]
  rw [← add_div, add_sub_cancel, div_self hC]
/-- Exact base-scenario numerical KPI identities and rounding bounds (`n = 14`, `C = 1100`,
load `1060` kg, slack `40` kg, `9` served customers). -/
theorem baseScenario_kpi_bounds :
    (1100 : ℝ) - 1060 = 40 ∧ (1060 : ℝ) / 1100 = 53 / 55 ∧
    (0.9636 < (1060 : ℝ) / 1100 ∧ (1060 : ℝ) / 1100 < 0.9637) ∧
    (40 : ℝ) / 1100 = 2 / 55 ∧ (0.0363 < (40 : ℝ) / 1100 ∧ (40 : ℝ) / 1100 < 0.0364) ∧
    (1060 : ℝ) / 1100 + (40 : ℝ) / 1100 = 1 ∧
    (0.6428 < (9 : ℝ) / 14 ∧ (9 : ℝ) / 14 < 0.6429) := by norm_num

/-- Total customer counts across high, medium, and low priority tiers always sum to `n`. -/
theorem priority_population_sum_eq_n {n : ℕ} (cust : Fin n → Customer) :
    countByPriority cust .high Finset.univ + countByPriority cust .medium Finset.univ +
      countByPriority cust .low Finset.univ = n := by
  have h := countByPriority_sum_eq_card cust Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h; omega
/-- No 14-customer instance can simultaneously contain `4` high-priority, `6` medium-priority, and
`5` low-priority customers (`4 + 6 + 5 = 15 ≠ 14`). -/
theorem no_fourteen_customer_instance_four_six_five (cust : Fin 14 → Customer) :
    ¬ (countByPriority cust .high Finset.univ = 4 ∧
       countByPriority cust .medium Finset.univ = 6 ∧
       countByPriority cust .low Finset.univ = 5) := by
  have h := priority_population_sum_eq_n cust; omega
private lemma countByPriority_add_sdiff {n : ℕ} (cust : Fin n → Customer) (p : PriorityLevel)
    (S : Finset (Fin n)) :
    countByPriority cust p S + countByPriority cust p (Finset.univ \ S) =
      countByPriority cust p Finset.univ := by
  rw [countByPriority_def, countByPriority_def, countByPriority_def,
    ← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hi : i ∈ S <;> simp [hi]
  · exact Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Unique consistent selection and population counts on `Fin 14`: whenever `S` serves `4`
high-priority, `5` medium-priority, and `0` low-priority customers and all excluded customers in
`univ \ S` are low-priority, `|S| = 9`, `|univ \ S| = 5`, and the total population necessarily
consists of `4` high-, `5` medium-, and `5` low-priority customers. -/
theorem priority_population_of_baseScenario_selection {cust : Fin 14 → Customer}
    {S : Finset (Fin 14)} (hhigh : countByPriority cust .high S = 4)
    (hmed : countByPriority cust .medium S = 5) (hlow : countByPriority cust .low S = 0)
    (hexcl : ∀ i ∈ Finset.univ \ S, (cust i).priority = .low) :
    S.card = 9 ∧ (Finset.univ \ S).card = 5 ∧
      countByPriority cust .high Finset.univ = 4 ∧ countByPriority cust .medium Finset.univ = 5 ∧
      countByPriority cust .low Finset.univ = 5 := by
  have hexcl_zero : ∀ p : PriorityLevel, p ≠ .low →
      countByPriority cust p (Finset.univ \ S) = 0 := fun p hp ↦ by
    rw [countByPriority_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi heq; exact hp (heq.symm.trans (hexcl i hi))
  have htot_high : countByPriority cust .high Finset.univ = 4 := by
    rw [← countByPriority_add_sdiff cust .high S, hhigh, hexcl_zero .high (by decide)]
  have htot_med : countByPriority cust .medium Finset.univ = 5 := by
    rw [← countByPriority_add_sdiff cust .medium S, hmed, hexcl_zero .medium (by decide)]
  have hsum := priority_population_sum_eq_n cust
  have hcardS : S.card = 9 := by have hs := countByPriority_sum_eq_card cust S; omega
  have hu := congrArg Finset.card (Finset.union_sdiff_of_subset (Finset.subset_univ S))
  rw [Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.card_univ, Fintype.card_fin] at hu
  exact ⟨hcardS, by omega, htot_high, htot_med, by omega⟩

/-- Base-scenario depot `(50, 50)` at the center of the `[0, 100] × [0, 100]` km grid. -/
noncomputable def baseWitnessDepot : PlanePos := planePoint 50 50
/-- Explicit integer order weights (in kg) for the 14-customer Euclidean base-scenario witness:
`120` kg on the `4` high-priority orders (`480` kg), `116` kg on the `5` medium-priority orders
(`580` kg, totaling `1060` kg with `40` kg slack under `C = 1100`), and `120` kg on the `5`
low-priority orders. -/
def baseWitnessWeights : Fin 14 → ℕ :=
  ![120, 120, 120, 120, 116, 116, 116, 116, 116, 120, 120, 120, 120, 120]
/-- Explicit 14-customer Euclidean instance on `[0, 100] × [0, 100]` instantiating the base
scenario (`4` high-, `5` medium-, and `5` low-priority customers, selected load `1060` kg, and
selected revenue `18392.60`). -/
noncomputable def baseWitnessCustomers : Fin 14 → Customer :=
  ![mkCustomer 20 80 .high 120 2200, mkCustomer 80 85 .high 120 2150,
    mkCustomer 85 25 .high 120 2100, mkCustomer 15 20 .high 120 2050,
    mkCustomer 35 90 .medium 116 2050, mkCustomer 65 75 .medium 116 2000,
    mkCustomer 75 45 .medium 116 1980, mkCustomer 40 15 .medium 116 1950,
    mkCustomer 25 55 .medium 116 (19126 / 10), mkCustomer 10 95 .low 120 650,
    mkCustomer 92 92 .low 120 600, mkCustomer 95 10 .low 120 550,
    mkCustomer 8 8 .low 120 500, mkCustomer 55 95 .low 120 450]
/-- Target 9-customer subset `{0, ..., 8}` (all high- and medium-priority customers) of the base
scenario witness. -/
def baseWitnessTargetSet : Finset (Fin 14) := Finset.univ.filter fun i : Fin 14 ↦ i.1 < 9
/-- Output of `integratedPipeline` on the 14-customer Euclidean base-scenario witness at `C = 1100`,
`q = 2`, and `α = 0.55`. -/
noncomputable def baseWitnessOutput : PipelineOutput 14 :=
  integratedPipeline baseWitnessDepot baseWitnessCustomers baseWitnessWeights 1100 2 0.55

private lemma baseWitness_weight_eq (i : Fin 14) :
    (baseWitnessCustomers i).weight = (baseWitnessWeights i : ℝ) := by
  fin_cases i <;> simp [baseWitnessCustomers, baseWitnessWeights]
private lemma baseWitness_weight_ge (i : Fin 14) : 116 ≤ baseWitnessWeights i := by
  fin_cases i <;> decide
private lemma baseWitness_priorityValue_ge_of_mem {i : Fin 14} (hi : i ∈ baseWitnessTargetSet) :
    (4000 : ℝ) ≤ itemPriorityValue (baseWitnessCustomers i) 2 := by
  simp only [baseWitnessTargetSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  fin_cases i <;> first | (exfalso; revert hi; decide) | (simp [baseWitnessCustomers]; norm_num)
private lemma baseWitness_priorityValue_le_of_notMem {i : Fin 14} (hi : i ∉ baseWitnessTargetSet) :
    itemPriorityValue (baseWitnessCustomers i) 2 ≤ 700 := by
  simp only [baseWitnessTargetSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
  fin_cases i <;> first | (exfalso; revert hi; decide) | (simp [baseWitnessCustomers]; norm_num)
private lemma baseWitnessTargetSet_card : baseWitnessTargetSet.card = 9 := by decide
private lemma baseWitnessTargetSet_weight :
    knapsackTotalWeight baseWitnessCustomers baseWitnessTargetSet = 1060 := by
  rw [knapsackTotalWeight_def]
  have hsum : (∑ i ∈ baseWitnessTargetSet, (baseWitnessCustomers i).weight) =
      ((∑ i ∈ baseWitnessTargetSet, baseWitnessWeights i : ℕ) : ℝ) := by
    simp [baseWitness_weight_eq]
  have hnat : (∑ i ∈ baseWitnessTargetSet, baseWitnessWeights i) = 1060 := by decide
  rw [hsum, hnat]; norm_num
private lemma baseWitnessTargetSet_revenue :
    knapsackRevenue baseWitnessCustomers baseWitnessTargetSet = 183926 / 10 := by
  rw [knapsackRevenue_def]
  have hlist : baseWitnessTargetSet = ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 14)) := by decide
  rw [hlist]; simp [baseWitnessCustomers]; norm_num
private lemma sum_sdiff_add_inter {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ) :
    (∑ i ∈ A \ B, f i) + (∑ i ∈ A ∩ B, f i) = ∑ i ∈ A, f i := by
  rw [← Finset.sum_union]
  · congr 1; ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    by_cases hx : x ∈ B <;> simp [hx]
  · exact Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_inter.mp hx₂).2

/-- Exact identification `baseWitnessOutput.selected = baseWitnessTargetSet` proved via unique
global optimality of `baseWitnessTargetSet` without kernel DP table unrolling. -/
theorem baseWitnessOutput_selected_eq : baseWitnessOutput.selected = baseWitnessTargetSet := by
  let S₀ := baseWitnessTargetSet
  have hS₀_feas : IsKnapsackFeasible baseWitnessCustomers ((1100 : ℕ) : ℝ) S₀ := by
    rw [isKnapsackFeasible_iff, baseWitnessTargetSet_weight]; norm_num
  obtain ⟨hfeas, hmax⟩ :=
    integratedPipeline_isKnapsackOptimal baseWitnessDepot baseWitness_weight_eq 1100 2 0.55
  change IsKnapsackFeasible baseWitnessCustomers ((1100 : ℕ) : ℝ)
    baseWitnessOutput.selected at hfeas
  have hge : knapsackObjective baseWitnessCustomers 2 S₀ ≤
      knapsackObjective baseWitnessCustomers 2 baseWitnessOutput.selected := hmax S₀ hS₀_feas
  by_contra hne
  set T := baseWitnessOutput.selected
  have hT_nat : ∑ i ∈ T, baseWitnessWeights i ≤ 1100 := by
    rw [isKnapsackFeasible_iff, knapsackTotalWeight_def] at hfeas
    exact_mod_cast (by simpa [baseWitness_weight_eq] using hfeas :
      ((∑ i ∈ T, baseWitnessWeights i : ℕ) : ℝ) ≤ 1100)
  have hT_card : T.card ≤ 9 := by
    have hmul : T.card * 116 ≤ ∑ i ∈ T, baseWitnessWeights i := by
      simpa using Finset.sum_le_sum (s := T) fun i _ ↦ baseWitness_weight_ge i
    omega
  have hS₀_card : S₀.card = 9 := baseWitnessTargetSet_card
  have hdiff_card : (T \ S₀).card ≤ (S₀ \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S₀
    have h2 := Finset.card_sdiff_add_card_inter S₀ T
    rw [Finset.inter_comm] at h2; omega
  have hS₀_sdiff_pos : 0 < (S₀ \ T).card := by
    rw [Finset.card_pos, Finset.sdiff_nonempty]
    intro hsub; exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  let f : Fin 14 → ℝ := fun i ↦ itemPriorityValue (baseWitnessCustomers i) 2
  have hlow_sum : ∑ i ∈ T \ S₀, f i ≤ 700 * ((T \ S₀).card : ℝ) :=
    (Finset.sum_le_sum (s := T \ S₀) (g := fun _ ↦ (700 : ℝ)) fun i hi ↦
      baseWitness_priorityValue_le_of_notMem (Finset.mem_sdiff.mp hi).2).trans (by simp [mul_comm])
  have hhigh_sum : 4000 * ((S₀ \ T).card : ℝ) ≤ ∑ i ∈ S₀ \ T, f i :=
    (by simp [mul_comm] : 4000 * ((S₀ \ T).card : ℝ) ≤ ∑ _i ∈ S₀ \ T, (4000 : ℝ)).trans
      (Finset.sum_le_sum fun i hi ↦
        baseWitness_priorityValue_ge_of_mem (Finset.mem_sdiff.mp hi).1)
  have hcard_cast : ((T \ S₀).card : ℝ) ≤ ((S₀ \ T).card : ℝ) := Nat.cast_le.mpr hdiff_card
  have hpos_cast : (0 : ℝ) < ((S₀ \ T).card : ℝ) := Nat.cast_pos.mpr hS₀_sdiff_pos
  have hsplit_T : knapsackObjective baseWitnessCustomers 2 T =
      (∑ i ∈ T \ S₀, f i) + ∑ i ∈ T ∩ S₀, f i := by
    rw [knapsackObjective_def]; exact (sum_sdiff_add_inter T S₀ f).symm
  have hsplit_S₀ : knapsackObjective baseWitnessCustomers 2 S₀ =
      (∑ i ∈ S₀ \ T, f i) + ∑ i ∈ T ∩ S₀, f i := by
    rw [knapsackObjective_def, Finset.inter_comm]; exact (sum_sdiff_add_inter S₀ T f).symm
  rw [hsplit_T, hsplit_S₀] at hge; linarith

/-- Joint non-vacuity verification of `integratedPipeline` on the 14-customer Euclidean
base-scenario instance (`C = 1100`, `q = 2`, `α = 0.55`):
1. all 14 customers satisfy `IsPositive` and lie in `[0, 100] × [0, 100]`;
2. `9` customers are selected and `5` are excluded;
3. total load is `1060` kg (`40` kg slack, `53 / 55` utilization) and raw revenue is `18392.60`;
4. all `4` high-priority and `5` medium-priority customers are served, and all `5` excluded
   customers are low-priority (`p = 1`);
5. `baseWitnessOutput.route` is a 2-opt locally optimal tour of positive Euclidean length inducing
   a Hamiltonian cycle on `SimpleGraph.completeGraph` over `Option (Fin m)`. -/
theorem baseWitness_joint_verification :
    (∀ i : Fin 14, (baseWitnessCustomers i).IsPositive ∧
      0 ≤ (baseWitnessCustomers i).pos 0 ∧ (baseWitnessCustomers i).pos 0 ≤ 100 ∧
      0 ≤ (baseWitnessCustomers i).pos 1 ∧ (baseWitnessCustomers i).pos 1 ≤ 100) ∧
    baseWitnessOutput.selected.card = 9 ∧ baseWitnessOutput.excluded.card = 5 ∧
    knapsackTotalWeight baseWitnessCustomers baseWitnessOutput.selected = 1060 ∧
    capacitySlack baseWitnessCustomers 1100 baseWitnessOutput.selected = 40 ∧
    knapsackRevenue baseWitnessCustomers baseWitnessOutput.selected = 183926 / 10 ∧
    countByPriority baseWitnessCustomers .high baseWitnessOutput.selected = 4 ∧
    countByPriority baseWitnessCustomers .medium baseWitnessOutput.selected = 5 ∧
    countByPriority baseWitnessCustomers .low baseWitnessOutput.selected = 0 ∧
    (∀ i ∈ baseWitnessOutput.excluded, (baseWitnessCustomers i).priority = .low) ∧
    0 < baseWitnessOutput.tourCost ∧
    IsTwoOptLocalOptimum (euclidDist (routingNodePos baseWitnessDepot baseWitnessCustomers)) none
      (baseWitnessOutput.route.map Option.some) ∧
    ∃ π : Equiv.Perm (Fin baseWitnessOutput.selected.card),
      (tourWalk π).IsHamiltonianCycle := by
  have hsel := baseWitnessOutput_selected_eq
  have hcard9 : baseWitnessOutput.selected.card = 9 := by rw [hsel]; exact baseWitnessTargetSet_card
  have hexcl5 : baseWitnessOutput.excluded.card = 5 := by
    have hsum := integratedPipeline_card_add_excluded
      baseWitnessDepot baseWitnessCustomers baseWitnessWeights 1100 2 0.55
    change baseWitnessOutput.selected.card + baseWitnessOutput.excluded.card = 14 at hsum; omega
  have hw1060 : knapsackTotalWeight baseWitnessCustomers baseWitnessOutput.selected = 1060 := by
    rw [hsel]; exact baseWitnessTargetSet_weight
  have hslack40 : capacitySlack baseWitnessCustomers 1100 baseWitnessOutput.selected = 40 := by
    rw [capacitySlack, hw1060]; norm_num
  have hrev : knapsackRevenue baseWitnessCustomers baseWitnessOutput.selected = 183926 / 10 := by
    rw [hsel]; exact baseWitnessTargetSet_revenue
  have hhigh4 : countByPriority baseWitnessCustomers .high baseWitnessOutput.selected = 4 := by
    rw [hsel, countByPriority_def]; decide
  have hmed5 : countByPriority baseWitnessCustomers .medium baseWitnessOutput.selected = 5 := by
    rw [hsel, countByPriority_def]; decide
  have hlow0 : countByPriority baseWitnessCustomers .low baseWitnessOutput.selected = 0 := by
    rw [hsel, countByPriority_def]; decide
  have hexcl_low : ∀ i ∈ baseWitnessOutput.excluded,
      (baseWitnessCustomers i).priority = .low := by
    intro i hi; change i ∈ Finset.univ \ baseWitnessOutput.selected at hi; rw [hsel] at hi
    simp only [baseWitnessTargetSet, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
      true_and, not_lt] at hi
    fin_cases i <;> first | (exfalso; revert hi; decide) | simp [baseWitnessCustomers]
  have hpos_cost : 0 < baseWitnessOutput.tourCost := by
    have h0_sel : (0 : Fin 14) ∈ baseWitnessOutput.selected := by rw [hsel]; decide
    have h0_route : (0 : Fin 14) ∈ baseWitnessOutput.route := by
      rw [← List.mem_toFinset, baseWitnessOutput, integratedPipeline_route_toFinset]; exact h0_sel
    have hlb := two_mul_planeDist_le_customerTourCost_of_mem
      baseWitnessDepot baseWitnessCustomers h0_route
    have hd0 : 0 < planeDist baseWitnessDepot (baseWitnessCustomers 0).pos := by
      simp only [baseWitnessDepot, baseWitnessCustomers, Matrix.cons_val_zero, mkCustomer_pos]
      rw [planeDist_planePoint]; positivity
    change 0 < customerTourCost baseWitnessDepot baseWitnessCustomers baseWitnessOutput.route
    linarith
  have h2opt := (integratedPipeline_isTwoOptLocalOptimum
    baseWitnessDepot baseWitnessCustomers baseWitnessWeights 1100 2 0.55).1
  have hm2 : 2 ≤ (integratedPipeline baseWitnessDepot baseWitnessCustomers baseWitnessWeights
      1100 2 0.55).selected.card := by change 2 ≤ baseWitnessOutput.selected.card; omega
  obtain ⟨π, hham, _⟩ := integratedPipeline_hamiltonianCycle
    baseWitnessDepot baseWitnessCustomers baseWitnessWeights 1100 2 0.55 hm2
  refine ⟨?_, hcard9, hexcl5, hw1060, hslack40, hrev, hhigh4, hmed5, hlow0, hexcl_low,
    hpos_cost, h2opt, ⟨π, hham⟩⟩
  intro i
  fin_cases i <;>
    refine ⟨mkCustomer_isPositive _ _ _ (by norm_num) (by norm_num), ?_⟩ <;>
    simp [baseWitnessCustomers] <;> norm_num

end BaseScenarioVerification

end Papers.arxiv_2610_36526
