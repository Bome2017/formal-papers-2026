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

public import Papers.arxiv_2601_07514.RouteTiming
import Mathlib.Tactic.Linarith

/-!
# Route-Schedule Correspondence and Big-`M` Subtour Elimination

This module establishes the equivalence between explicit customer route sequences and the
mixed-integer CVRPTW routing formulation (`arXiv:2601.07514v1`, Eqs. (1)–(8) and Section 5.1):
arc-degree identities, canonical schedule construction `scheduleOfRoutes`, satisfaction of flow,
single-visit, vehicle-capacity, soft time-window, binary integrality, and big-`M` propagation
constraints, unserved/served customer tardiness identities, big-`M` customer subtour elimination,
and converse MIP-to-routes extraction `routesOfSchedule`.

## Main declarations

- `Papers.arxiv_2601_07514.routeVertices_nodup`,
  `Papers.arxiv_2601_07514.routeArcs_nodup`,
  `Papers.arxiv_2601_07514.routeArcs_ne_of_nodup`:
  duplicate-freeness and looplessness of route vertex/arc sequences.
- `Papers.arxiv_2601_07514.scheduleOfRoutes`:
  canonical routing schedule constructor from a family of customer routes `routes : K → List N` and
  departure times `t₀ : K → ℝ`.
- `Papers.arxiv_2601_07514.routeVertexTimeFrom_customer_of_notMem`,
  `Papers.arxiv_2601_07514.scheduleOfRoutes_startTime_customer_of_notMem`,
  `Papers.arxiv_2601_07514.scheduleOfRoutes_tardiness_of_unserved`,
  `Papers.arxiv_2601_07514.scheduleOfRoutes_tardiness_eq_of_unique_visit`,
  `Papers.arxiv_2601_07514.sum_tardiness_scheduleOfRoutes_eq_served`:
  unserved and uniquely served customer planned start-time and tardiness identities.
- `Papers.arxiv_2601_07514.hasUnitDepotFlow_scheduleOfRoutes`,
  `Papers.arxiv_2601_07514.conservesCustomerFlow_scheduleOfRoutes`,
  `Papers.arxiv_2601_07514.visitsEachCustomerOnce_scheduleOfRoutes`,
  `Papers.arxiv_2601_07514.respectsVehicleCapacity_scheduleOfRoutes`,
  `Papers.arxiv_2601_07514.respectsSoftTimeWindows_scheduleOfRoutes`,
  `Papers.arxiv_2601_07514.isBinaryArcSchedule_scheduleOfRoutes`,
  `Papers.arxiv_2601_07514.propagatesStartTimes_scheduleOfRoutes`,
  `Papers.arxiv_2601_07514.exists_bigM_propagatesStartTimes_scheduleOfRoutes`,
  `Papers.arxiv_2601_07514.totalArcTravelCost_scheduleOfRoutes`:
  exact satisfaction of all deterministic CVRPTW constraints by `scheduleOfRoutes`.
- `Papers.arxiv_2601_07514.startTime_step_of_arcUsed_eq_one`,
  `Papers.arxiv_2601_07514.customerCycle_impossible`,
  `Papers.arxiv_2601_07514.routeDeterministicDuration_le_span`,
  `Papers.arxiv_2601_07514.scheduleOfRoutes_startTime_endDepot_eq_windowedEndTime`,
  `Papers.arxiv_2601_07514.scheduleOfRoutes_span_eq_routeDeterministicDuration_of_noWait`,
  `Papers.arxiv_2601_07514.hasBoundedPlannedSpan_scheduleOfRoutes_of_noWait`:
  active-arc propagation, big-`M` customer subtour elimination, deterministic shift-span bound, and
  reconciliation of planned MILP span with time-windowed and waiting-free route completion.
- `Papers.arxiv_2601_07514.routesOfSchedule`,
  `Papers.arxiv_2601_07514.routesOfSchedule_scheduleOfRoutes`,
  `Papers.arxiv_2601_07514.routesOfSchedule_nodup`,
  `Papers.arxiv_2601_07514.routesOfSchedule_partition`,
  `Papers.arxiv_2601_07514.tracksRouteFamily_routesOfSchedule`,
  `Papers.arxiv_2601_07514.totalArcTravelCost_eq_sum_routeTravelCost`,
  `Papers.arxiv_2601_07514.routesOfSchedule_capacity_le`,
  `Papers.arxiv_2601_07514.scheduleOfRoutes_arcUsed_routesOfSchedule`:
  converse MIP-to-routes extraction, round-trip inverse identity, partition, cost, and capacity
  equivalence.

## Source correspondence

From `manuscript.tex` (`arXiv:2601.07514v1`):

- `\label{cvprtw}`, `\label{eq:objective_stoch}`–`\label{eq:binary}` (lines 230–252) &
  Section 5.1 (lines 763–779): `routeVertices_nodup`, `routeArcs_nodup`, `routeArcs_ne_of_nodup`,
  `scheduleOfRoutes`, `hasUnitDepotFlow_scheduleOfRoutes`, `conservesCustomerFlow_scheduleOfRoutes`,
  `visitsEachCustomerOnce_scheduleOfRoutes`, `respectsVehicleCapacity_scheduleOfRoutes`,
  `respectsSoftTimeWindows_scheduleOfRoutes`, `isBinaryArcSchedule_scheduleOfRoutes`,
  `propagatesStartTimes_scheduleOfRoutes`, `totalArcTravelCost_scheduleOfRoutes`,
  `customerCycle_impossible`, `routeDeterministicDuration_le_span`,
  `scheduleOfRoutes_span_eq_routeDeterministicDuration_of_noWait`,
  `hasBoundedPlannedSpan_scheduleOfRoutes_of_noWait`, `routesOfSchedule`,
  `routesOfSchedule_scheduleOfRoutes`, `routesOfSchedule_nodup`, `routesOfSchedule_partition`,
  `tracksRouteFamily_routesOfSchedule`, `totalArcTravelCost_eq_sum_routeTravelCost`,
  `routesOfSchedule_capacity_le`, `scheduleOfRoutes_arcUsed_routesOfSchedule`.
-/

public section

namespace Papers.arxiv_2601_07514

open scoped BigOperators

/-! ### Route walk geometry and arc-degree identities -/

private def routeArcsFrom {N : Type*} (u : DepotVertex N) :
    List N → List (DepotVertex N × DepotVertex N)
  | [] => [(u, .endDepot)]
  | i :: rest => (u, .customer i) :: routeArcsFrom (.customer i) rest

private lemma routeArcs_eq_routeArcsFrom {N : Type*} (R : List N) :
    routeArcs R = routeArcsFrom .startDepot R := by
  rw [routeArcs_def, routeVertices_def]
  suffices ∀ (u : DepotVertex N) (L : List N),
      (u :: (L.map .customer ++ [DepotVertex.endDepot])).zip
        (L.map .customer ++ [DepotVertex.endDepot]) = routeArcsFrom u L from
    this .startDepot R
  intro u L; induction L generalizing u with
  | nil => rfl
  | cons i rest ih => simp [routeArcsFrom, ← ih (.customer i)]

private lemma map_fst_routeArcsFrom {N : Type*} (u : DepotVertex N) (L : List N) :
    (routeArcsFrom u L).map Prod.fst = u :: L.map .customer := by
  induction L generalizing u with
  | nil => rfl
  | cons i rest ih => simp [routeArcsFrom, ih (.customer i)]

private lemma map_snd_routeArcsFrom {N : Type*} (u : DepotVertex N) (L : List N) :
    (routeArcsFrom u L).map Prod.snd = L.map .customer ++ [.endDepot] := by
  induction L generalizing u with
  | nil => rfl
  | cons i rest ih => simp [routeArcsFrom, ih (.customer i)]

private lemma customer_injective (N : Type*) :
    Function.Injective (DepotVertex.customer (N := N)) := fun _ _ h ↦ by cases h; rfl

private lemma nodup_customer_append_endDepot {N : Type*} {R : List N} (hR : R.Nodup) :
    (R.map DepotVertex.customer ++ [DepotVertex.endDepot]).Nodup := by
  rw [List.nodup_append]
  refine ⟨hR.map (customer_injective N), List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
  rw [List.mem_singleton] at hy; subst hy; subst hxy; simp at hx

/-- A duplicate-free customer sequence induces a duplicate-free split-depot vertex walk. -/
theorem routeVertices_nodup {N : Type*} {R : List N} (hR : R.Nodup) :
    (routeVertices R).Nodup := by
  rw [routeVertices_def, List.nodup_cons]
  exact ⟨by simp, nodup_customer_append_endDepot hR⟩

/-- A duplicate-free customer sequence induces a duplicate-free list of directed route arcs. -/
theorem routeArcs_nodup {N : Type*} {R : List N} (hR : R.Nodup) :
    (routeArcs R).Nodup := by
  refine List.Nodup.of_map Prod.fst ?_
  rw [routeArcs_eq_routeArcsFrom, map_fst_routeArcsFrom, List.nodup_cons]
  exact ⟨by simp, hR.map (customer_injective N)⟩

private lemma routeArcsFrom_ne_of_nodup {N : Type*} {u : DepotVertex N} {L : List N}
    (hnd : (u :: (L.map DepotVertex.customer ++ [DepotVertex.endDepot])).Nodup)
    {e : DepotVertex N × DepotVertex N} (he : e ∈ routeArcsFrom u L) : e.1 ≠ e.2 := by
  induction L generalizing u with
  | nil =>
    simp only [routeArcsFrom, List.mem_singleton] at he
    subst he
    rw [List.nodup_cons] at hnd
    intro h_eq
    dsimp only at h_eq
    exact hnd.1 (by simp [h_eq])
  | cons i rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.cons_append] at hnd
    simp only [routeArcsFrom, List.mem_cons] at he
    rcases he with rfl | he_rest
    · intro h_eq
      dsimp only at h_eq
      exact hnd.1 (by simp [h_eq])
    · exact ih hnd.2 he_rest

/-- Every arc traversed by a duplicate-free customer route connects distinct vertices, and hence
belongs to `completeSplitDepotDigraph N`. -/
theorem routeArcs_ne_of_nodup {N : Type*} {R : List N} (hR : R.Nodup)
    {e : DepotVertex N × DepotVertex N} (he : e ∈ routeArcs R) :
    (completeSplitDepotDigraph N).Adj e.1 e.2 := by
  rw [completeSplitDepotDigraph_adj]
  rw [routeArcs_eq_routeArcsFrom] at he
  have hnd := routeVertices_nodup hR
  rw [routeVertices_def] at hnd
  exact routeArcsFrom_ne_of_nodup hnd he

/-- No traversed arc of any customer route enters `startDepot`. -/
theorem notMem_routeArcs_startDepot_right {N : Type*} (u : DepotVertex N) (R : List N) :
    (u, .startDepot) ∉ routeArcs R := by
  intro h
  have hsnd := List.mem_map_of_mem (f := Prod.snd) h
  rw [routeArcs_eq_routeArcsFrom, map_snd_routeArcsFrom] at hsnd; simp at hsnd

/-- No traversed arc of any customer route leaves `endDepot`. -/
theorem notMem_routeArcs_endDepot_left {N : Type*} (v : DepotVertex N) (R : List N) :
    (.endDepot, v) ∉ routeArcs R := by
  intro h
  have hfst := List.mem_map_of_mem (f := Prod.fst) h
  rw [routeArcs_eq_routeArcsFrom, map_fst_routeArcsFrom] at hfst; simp at hfst

private lemma list_sum_indicator_eq_ite {α : Type*} [DecidableEq α] {L : List α}
    (hL : L.Nodup) (a : α) :
    (L.map fun x ↦ if x = a then (1 : ℝ) else 0).sum = if a ∈ L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons x rest ih =>
    rw [List.nodup_cons] at hL; simp only [List.map_cons, List.sum_cons, List.mem_cons, ih hL.2]
    by_cases hxa : x = a
    · subst hxa; simp [hL.1]
    · have hax : a ≠ x := Ne.symm hxa; simp [hxa, hax]

private lemma sum_prod_routeArcs {N : Type*} [Fintype N] [DecidableEq N] {R : List N}
    (hR : R.Nodup) (g : DepotVertex N × DepotVertex N → ℝ) :
    (∑ u : DepotVertex N, ∑ v : DepotVertex N, if (u, v) ∈ routeArcs R then g (u, v) else 0) =
      ((routeArcs R).map g).sum := by
  rw [← Fintype.sum_prod_type' fun u v ↦ if (u, v) ∈ routeArcs R then g (u, v) else 0,
    ← List.sum_toFinset g (routeArcs_nodup hR),
    ← Finset.sum_subset (Finset.subset_univ (routeArcs R).toFinset)]
  · exact Finset.sum_congr rfl fun e he ↦ by simp [List.mem_toFinset.mp he]
  · intro e _ he; simp [List.mem_toFinset.not.mp he]

private lemma sum_routeArcs_left_eq {N : Type*} [Fintype N] [DecidableEq N] {R : List N}
    (hR : R.Nodup) (u₀ : DepotVertex N) :
    (∑ v : DepotVertex N, if (u₀, v) ∈ routeArcs R then (1 : ℝ) else 0) =
      if u₀ ∈ (.startDepot :: R.map DepotVertex.customer) then 1 else 0 := by
  have h := sum_prod_routeArcs hR ((fun u ↦ if u = u₀ then (1 : ℝ) else 0) ∘ Prod.fst)
  have h1 : (∑ u : DepotVertex N, ∑ v : DepotVertex N,
      if (u, v) ∈ routeArcs R then ((fun x ↦ if x = u₀ then (1 : ℝ) else 0) ∘ Prod.fst) (u, v)
      else 0) = ∑ v : DepotVertex N, if (u₀, v) ∈ routeArcs R then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single u₀]
    · simp
    · intro u _ hu; simp [hu]
    · simp
  have hnd : (DepotVertex.startDepot :: R.map DepotVertex.customer).Nodup :=
    List.nodup_cons.mpr ⟨by simp, hR.map (customer_injective N)⟩
  have h2 : ((routeArcs R).map ((fun x ↦ if x = u₀ then (1 : ℝ) else 0) ∘ Prod.fst)).sum =
      if u₀ ∈ (DepotVertex.startDepot :: R.map DepotVertex.customer) then 1 else 0 := by
    rw [← List.map_map, routeArcs_eq_routeArcsFrom, map_fst_routeArcsFrom,
      list_sum_indicator_eq_ite hnd u₀]
  exact h1.symm.trans (h.trans h2)

private lemma sum_routeArcs_right_eq {N : Type*} [Fintype N] [DecidableEq N] {R : List N}
    (hR : R.Nodup) (v₀ : DepotVertex N) :
    (∑ u : DepotVertex N, if (u, v₀) ∈ routeArcs R then (1 : ℝ) else 0) =
      if v₀ ∈ (R.map DepotVertex.customer ++ [DepotVertex.endDepot]) then 1 else 0 := by
  have h := sum_prod_routeArcs hR ((fun v ↦ if v = v₀ then (1 : ℝ) else 0) ∘ Prod.snd)
  have h1 : (∑ u : DepotVertex N, ∑ v : DepotVertex N,
      if (u, v) ∈ routeArcs R then ((fun x ↦ if x = v₀ then (1 : ℝ) else 0) ∘ Prod.snd) (u, v)
      else 0) = ∑ u : DepotVertex N, if (u, v₀) ∈ routeArcs R then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single v₀]
    · simp
    · intro v _ hv; simp [hv]
    · simp
  have h2 : ((routeArcs R).map ((fun x ↦ if x = v₀ then (1 : ℝ) else 0) ∘ Prod.snd)).sum =
      if v₀ ∈ (R.map DepotVertex.customer ++ [DepotVertex.endDepot]) then 1 else 0 := by
    rw [← List.map_map, routeArcs_eq_routeArcsFrom, map_snd_routeArcsFrom,
      list_sum_indicator_eq_ite (nodup_customer_append_endDepot hR) v₀]
  exact h1.symm.trans (h.trans h2)

/-- Every duplicate-free customer route has unit outgoing arc sum from `startDepot`. -/
theorem sum_routeArcs_startDepot_left {N : Type*} [Fintype N] [DecidableEq N] {R : List N}
    (hR : R.Nodup) :
    (∑ v : DepotVertex N, if (.startDepot, v) ∈ routeArcs R then (1 : ℝ) else 0) = 1 := by
  simpa using sum_routeArcs_left_eq hR .startDepot

/-- Every duplicate-free customer route has unit incoming arc sum into `endDepot`. -/
theorem sum_routeArcs_endDepot_right {N : Type*} [Fintype N] [DecidableEq N] {R : List N}
    (hR : R.Nodup) :
    (∑ u : DepotVertex N, if (u, .endDepot) ∈ routeArcs R then (1 : ℝ) else 0) = 1 := by
  simpa using sum_routeArcs_right_eq hR .endDepot

/-- Outgoing arc indicator sum at customer `i` equals `1` if `i ∈ R` and `0` otherwise. -/
theorem sum_routeArcs_customer_left {N : Type*} [Fintype N] [DecidableEq N] {R : List N}
    (hR : R.Nodup) (i : N) :
    (∑ v : DepotVertex N, if (.customer i, v) ∈ routeArcs R then (1 : ℝ) else 0) =
      if i ∈ R then 1 else 0 := by
  simpa [(customer_injective N).eq_iff] using sum_routeArcs_left_eq hR (.customer i)

/-- Incoming arc indicator sum at customer `i` equals `1` if `i ∈ R` and `0` otherwise. -/
theorem sum_routeArcs_customer_right {N : Type*} [Fintype N] [DecidableEq N] {R : List N}
    (hR : R.Nodup) (i : N) :
    (∑ u : DepotVertex N, if (u, .customer i) ∈ routeArcs R then (1 : ℝ) else 0) =
      if i ∈ R then 1 else 0 := by
  simpa [(customer_injective N).eq_iff] using sum_routeArcs_right_eq hR (.customer i)

/-- Weighted double sum over all vertex pairs against a duplicate-free route indicator equals
`routeTravelCost`. -/
theorem sum_routeArcs_weight {N : Type*} [Fintype N] [DecidableEq N] {R : List N}
    (hR : R.Nodup) (w : DepotVertex N → DepotVertex N → ℝ) :
    (∑ u : DepotVertex N, ∑ v : DepotVertex N,
      w u v * if (u, v) ∈ routeArcs R then 1 else 0) = routeTravelCost w R := by
  rw [routeTravelCost_def, ← sum_prod_routeArcs hR (fun e ↦ w e.1 e.2)]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> ring

/-! ### Canonical schedule construction from customer routes -/

/-- Sequential planned arrival time propagated from vertex `u` at clock `cur` along remaining
customer list `L` to target vertex `v`. -/
def routeVertexTimeFrom {N K : Type*} [DecidableEq N] (net : CVRPTWNetwork N K)
    (μ : N → ℝ) : DepotVertex N → ℝ → List N → DepotVertex N → ℝ
  | u, cur, [], v =>
      if v = u then cur
      else if v = .endDepot then cur + nodeMeanDuration μ u + net.travelTime u .endDepot
      else match v with
        | .customer j => max 0 (net.earliestStart j)
        | _ => 0
  | u, cur, i :: rest, v =>
      if v = u then cur
      else routeVertexTimeFrom net μ (.customer i)
        (max (net.earliestStart i) (cur + nodeMeanDuration μ u + net.travelTime u (.customer i)))
        rest v

@[simp]
theorem routeVertexTimeFrom_nil {N K : Type*} [DecidableEq N] (net : CVRPTWNetwork N K)
    (μ : N → ℝ) (u : DepotVertex N) (cur : ℝ) (v : DepotVertex N) :
    routeVertexTimeFrom net μ u cur [] v =
      if v = u then cur
      else if v = .endDepot then cur + nodeMeanDuration μ u + net.travelTime u .endDepot
      else match v with
        | .customer j => max 0 (net.earliestStart j)
        | _ => 0 := by rfl

@[simp]
theorem routeVertexTimeFrom_cons {N K : Type*} [DecidableEq N] (net : CVRPTWNetwork N K)
    (μ : N → ℝ) (u : DepotVertex N) (cur : ℝ) (i : N) (rest : List N)
    (v : DepotVertex N) :
    routeVertexTimeFrom net μ u cur (i :: rest) v =
      if v = u then cur
      else routeVertexTimeFrom net μ (.customer i)
        (max (net.earliestStart i) (cur + nodeMeanDuration μ u + net.travelTime u (.customer i)))
        rest v := by rfl

private lemma routeVertexTimeFrom_self {N K : Type*} [DecidableEq N] (net : CVRPTWNetwork N K)
    (μ : N → ℝ) (u : DepotVertex N) (cur : ℝ) (L : List N) :
    routeVertexTimeFrom net μ u cur L u = cur := by cases L <;> simp

private lemma mem_vertices_of_mem_routeArcsFrom {N : Type*} {u a b : DepotVertex N} {L : List N}
    (h : (a, b) ∈ routeArcsFrom u L) :
    a ∈ u :: (L.map .customer ++ [.endDepot]) ∧ b ∈ u :: (L.map .customer ++ [.endDepot]) := by
  have ha := List.mem_map_of_mem (f := Prod.fst) h
  have hb := List.mem_map_of_mem (f := Prod.snd) h
  rw [map_fst_routeArcsFrom] at ha; rw [map_snd_routeArcsFrom] at hb
  refine ⟨?_, List.mem_cons_of_mem u hb⟩
  rcases List.mem_cons.mp ha with rfl | ha'
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem u (List.mem_append_left _ ha')

private lemma routeVertexTimeFrom_step {N K : Type*} [DecidableEq N] (net : CVRPTWNetwork N K)
    (μ : N → ℝ) (u : DepotVertex N) (cur : ℝ) (L : List N)
    (hnd : (u :: (L.map .customer ++ [.endDepot])).Nodup)
    {a b : DepotVertex N} (hab : (a, b) ∈ routeArcsFrom u L) :
    routeVertexTimeFrom net μ u cur L a + nodeMeanDuration μ a + net.travelTime a b ≤
      routeVertexTimeFrom net μ u cur L b := by
  induction L generalizing u cur with
  | nil =>
    simp only [routeArcsFrom, List.mem_singleton, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩; rw [List.nodup_cons] at hnd
    have hue : a ≠ .endDepot := fun h ↦ hnd.1 (by simp [h])
    simp [hue.symm]
  | cons i rest ih =>
    rw [List.nodup_cons] at hnd; rcases hnd with ⟨hu_not_mem, hnd_rest⟩
    simp only [List.map_cons, List.cons_append] at hu_not_mem hnd_rest
    simp only [routeArcsFrom, List.mem_cons] at hab
    rcases hab with hab_eq | hab_rest
    · rcases Prod.mk.injEq .. ▸ hab_eq with ⟨rfl, rfl⟩
      have hui : (.customer i : DepotVertex N) ≠ a := fun h ↦ hu_not_mem (by simp [h.symm])
      simp only [routeVertexTimeFrom_cons, ↓reduceIte, hui, routeVertexTimeFrom_self]
      exact le_max_right _ _
    · rcases mem_vertices_of_mem_routeArcsFrom hab_rest with ⟨ha_mem, hb_mem⟩
      have hau : a ≠ u := fun h ↦ hu_not_mem (h ▸ ha_mem)
      have hbu : b ≠ u := fun h ↦ hu_not_mem (h ▸ hb_mem)
      simp only [routeVertexTimeFrom_cons, hau, hbu, ↓reduceIte]
      exact ih (.customer i) _ hnd_rest hab_rest

private lemma nodeMeanDuration_nonneg {N : Type*} {μ : N → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (u : DepotVertex N) : 0 ≤ nodeMeanDuration μ u := by
  cases u with
  | startDepot | endDepot => simp
  | customer i => simpa using hμ i

private lemma routeVertexTimeFrom_nonneg {N K : Type*} [DecidableEq N] (net : CVRPTWNetwork N K)
    (μ : N → ℝ) (ht : ∀ u v, 0 ≤ net.travelTime u v) (hμ : ∀ i, 0 ≤ μ i)
    (u : DepotVertex N) (cur : ℝ) (hcur : 0 ≤ cur) (L : List N) (v : DepotVertex N) :
    0 ≤ routeVertexTimeFrom net μ u cur L v := by
  induction L generalizing u cur with
  | nil =>
    simp only [routeVertexTimeFrom_nil]; split_ifs
    · exact hcur
    · exact add_nonneg (add_nonneg hcur (nodeMeanDuration_nonneg hμ u)) (ht u .endDepot)
    · cases v <;> simp
  | cons i rest ih =>
    simp only [routeVertexTimeFrom_cons]; split_ifs
    · exact hcur
    · refine ih (.customer i) _ ?_
      exact (add_nonneg (add_nonneg hcur (nodeMeanDuration_nonneg hμ u))
        (ht u (.customer i))).trans (le_max_right _ _)

private lemma earliestStart_le_routeVertexTimeFrom {N K : Type*} [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (j : N) (u : DepotVertex N) (hu : u ≠ .customer j)
    (cur : ℝ) (L : List N) :
    net.earliestStart j ≤ routeVertexTimeFrom net μ u cur L (.customer j) := by
  induction L generalizing u cur with
  | nil => simp [hu.symm]
  | cons i rest ih =>
    simp only [routeVertexTimeFrom_cons, hu.symm, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; rw [routeVertexTimeFrom_self]; exact le_max_left _ _
    · exact ih (.customer i) (fun h ↦ hij ((customer_injective N) h)) _

private lemma zero_le_finset_fold_max {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.fold_insert ha]; exact ih.trans (le_max_right _ _)

private lemma le_finset_fold_max {α : Type*} {s : Finset α} (f : α → ℝ) {a : α} (ha : a ∈ s) :
    f a ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | insert b t hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | hat
    · exact le_max_left _ _
    · exact (ih hat).trans (le_max_right _ _)

/-- Canonical routing schedule associated with a family of customer routes `routes : K → List N`
and vehicle departure times `t₀ : K → ℝ`, using active-arc indicators on `routeArcs (routes k)`,
sequential planned start times respecting earliest-start windows, and minimal nonnegative
soft time-window tardiness slacks. -/
noncomputable def scheduleOfRoutes {N K : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ) :
    RoutingSchedule N K where
  arcUsed u v k := if (u, v) ∈ routeArcs (routes k) then 1 else 0
  startTime v k := routeVertexTimeFrom net μ .startDepot (t₀ k) (routes k) v
  tardiness i := Finset.univ.fold max (0 : ℝ) fun k : K ↦
    routeVertexTimeFrom net μ .startDepot (t₀ k) (routes k) (.customer i) - net.latestStart i

@[simp]
theorem scheduleOfRoutes_arcUsed {N K : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ)
    (u v : DepotVertex N) (k : K) :
    (scheduleOfRoutes net μ routes t₀).arcUsed u v k =
      if (u, v) ∈ routeArcs (routes k) then 1 else 0 := by rfl

@[simp]
theorem scheduleOfRoutes_startTime {N K : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ)
    (v : DepotVertex N) (k : K) :
    (scheduleOfRoutes net μ routes t₀).startTime v k =
      routeVertexTimeFrom net μ .startDepot (t₀ k) (routes k) v := by rfl

@[simp]
theorem scheduleOfRoutes_tardiness {N K : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ) (i : N) :
    (scheduleOfRoutes net μ routes t₀).tardiness i = Finset.univ.fold max (0 : ℝ) fun k : K ↦
      routeVertexTimeFrom net μ .startDepot (t₀ k) (routes k) (.customer i) -
        net.latestStart i := by rfl

/-- Under `scheduleOfRoutes`, customer `i` has zero tardiness iff every vehicle's planned start
time at `customer i` does not exceed `net.latestStart i`. -/
theorem scheduleOfRoutes_tardiness_eq_zero_iff {N K : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ) (i : N) :
    (scheduleOfRoutes net μ routes t₀).tardiness i = 0 ↔
      ∀ k : K, (scheduleOfRoutes net μ routes t₀).startTime (.customer i) k ≤
        net.latestStart i := by
  refine ⟨fun h k ↦ ?_, fun h ↦ le_antisymm ?_ (zero_le_finset_fold_max _ _)⟩
  · have hle := le_finset_fold_max
      (fun k' : K ↦ routeVertexTimeFrom net μ .startDepot (t₀ k') (routes k') (.customer i) -
        net.latestStart i) (Finset.mem_univ k)
    change _ ≤ (scheduleOfRoutes net μ routes t₀).tardiness i at hle
    rw [h] at hle
    exact sub_nonpos.mp hle
  · classical
    rw [scheduleOfRoutes_tardiness]
    induction (Finset.univ : Finset K) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact max_le (sub_nonpos.mpr (by simpa using h a)) ih

/-- If `u ≠ .customer j` and `j ∉ L`, then `routeVertexTimeFrom` evaluates to
`max 0 (net.earliestStart j)` at `.customer j`. -/
theorem routeVertexTimeFrom_customer_of_notMem {N K : Type*} [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (u : DepotVertex N) (cur : ℝ) (L : List N) (j : N)
    (hu : u ≠ .customer j) (hj : j ∉ L) :
    routeVertexTimeFrom net μ u cur L (.customer j) = max 0 (net.earliestStart j) := by
  induction L generalizing u cur with
  | nil => simp [hu.symm]
  | cons i rest ih =>
    rw [List.mem_cons, not_or] at hj
    simp only [routeVertexTimeFrom_cons, hu.symm, ↓reduceIte]
    exact ih (.customer i) _
      (fun h ↦ hj.1 ((customer_injective N) h).symm) hj.2

/-- Under `scheduleOfRoutes`, if customer `i` is not visited by vehicle `k`, then vehicle `k`'s
planned start time at `customer i` equals `max 0 (net.earliestStart i)`. -/
theorem scheduleOfRoutes_startTime_customer_of_notMem {N K : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ)
    {i : N} {k : K} (hik : i ∉ routes k) :
    (scheduleOfRoutes net μ routes t₀).startTime (.customer i) k =
      max 0 (net.earliestStart i) := by
  rw [scheduleOfRoutes_startTime]
  exact routeVertexTimeFrom_customer_of_notMem net μ .startDepot (t₀ k) (routes k) i
    (by simp) hik

/-- Any unserved customer `i` (with `0 ≤ net.earliestStart i ≤ net.latestStart i`) incurs zero
tardiness under `scheduleOfRoutes`. -/
theorem scheduleOfRoutes_tardiness_of_unserved {N K : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ) {i : N}
    (hunserved : ∀ k : K, i ∉ routes k) (ha₀ : 0 ≤ net.earliestStart i)
    (hab : net.earliestStart i ≤ net.latestStart i) :
    (scheduleOfRoutes net μ routes t₀).tardiness i = 0 := by
  rw [scheduleOfRoutes_tardiness_eq_zero_iff]
  intro k
  rw [scheduleOfRoutes_startTime_customer_of_notMem net μ routes t₀ (hunserved k)]
  exact max_le (ha₀.trans hab) hab

/-- When customer `i` is uniquely visited by vehicle `k₀` (with
`0 ≤ net.earliestStart i ≤ net.latestStart i`), its tardiness under `scheduleOfRoutes` equals
`max 0 (startTime (.customer i) k₀ - net.latestStart i)`. -/
theorem scheduleOfRoutes_tardiness_eq_of_unique_visit {N K : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ)
    {i : N} {k₀ : K} (hik₀ : i ∈ routes k₀) (huniq : ∀ k : K, k ≠ k₀ → i ∉ routes k)
    (ha₀ : 0 ≤ net.earliestStart i) (hab : net.earliestStart i ≤ net.latestStart i) :
    (scheduleOfRoutes net μ routes t₀).tardiness i =
      max 0 ((scheduleOfRoutes net μ routes t₀).startTime (.customer i) k₀ -
        net.latestStart i) := by
  classical
  refine le_antisymm ?_ (max_le (zero_le_finset_fold_max _ _) ?_)
  · rw [scheduleOfRoutes_tardiness]
    induction (Finset.univ : Finset K) using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.fold_insert hk]
      refine max_le ?_ ih
      by_cases hkk₀ : k = k₀
      · subst hkk₀
        rw [scheduleOfRoutes_startTime]
        exact le_max_right _ _
      · rw [routeVertexTimeFrom_customer_of_notMem net μ .startDepot (t₀ k) (routes k) i
          (by simp) (huniq k hkk₀)]
        have hle : max 0 (net.earliestStart i) - net.latestStart i ≤ 0 :=
          sub_nonpos.mpr (max_le (ha₀.trans hab) hab)
        exact hle.trans (le_max_left _ _)
  · rw [scheduleOfRoutes_startTime, scheduleOfRoutes_tardiness]
    exact le_finset_fold_max
      (fun k' : K ↦ routeVertexTimeFrom net μ .startDepot (t₀ k') (routes k') (.customer i) -
        net.latestStart i) (Finset.mem_univ k₀)

/-- Under pairwise disjoint vehicle routes (with `0 ≤ net.earliestStart i ≤ net.latestStart i`),
total customer tardiness under `scheduleOfRoutes` restricts to the union of served customers. -/
theorem sum_tardiness_scheduleOfRoutes_eq_served {N K : Type*} [Fintype N] [Fintype K]
    [DecidableEq N] (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ)
    (h_disj : ∀ k₁ k₂ : K, k₁ ≠ k₂ → Disjoint (routes k₁).toFinset (routes k₂).toFinset)
    (ha₀ : ∀ i : N, 0 ≤ net.earliestStart i)
    (hab : ∀ i : N, net.earliestStart i ≤ net.latestStart i) :
    ∑ i : N, (scheduleOfRoutes net μ routes t₀).tardiness i =
      ∑ i ∈ (Finset.univ.biUnion fun k : K ↦ (routes k).toFinset),
        (scheduleOfRoutes net μ routes t₀).tardiness i := by
  classical
  have hdisj' : ∀ k₁ ∈ (Finset.univ : Finset K), ∀ k₂ ∈ (Finset.univ : Finset K),
      k₁ ≠ k₂ → Disjoint (routes k₁).toFinset (routes k₂).toFinset :=
    fun k₁ _ k₂ _ hne ↦ h_disj k₁ k₂ hne
  rw [Finset.sum_biUnion hdisj']
  have hroute : ∀ k : K,
      (∑ i ∈ (routes k).toFinset, (scheduleOfRoutes net μ routes t₀).tardiness i) =
      ∑ i : N, if i ∈ (routes k).toFinset then
        (scheduleOfRoutes net μ routes t₀).tardiness i else 0 := fun k ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ (routes k).toFinset)]
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    · intro i _ hi; simp [hi]
  simp_rw [hroute]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hex : ∃ k₀ : K, i ∈ (routes k₀).toFinset
  · rcases hex with ⟨k₀, hk₀⟩
    rw [Finset.sum_eq_single k₀]
    · simp [hk₀]
    · intro k _ hne
      have hnot : i ∉ (routes k).toFinset :=
        Finset.disjoint_left.mp (h_disj k₀ k hne.symm) hk₀
      simp [hnot]
    · simp
  · push Not at hex
    have hunserved : ∀ k : K, i ∉ routes k := fun k hik ↦
      hex k (List.mem_toFinset.mpr hik)
    simp only [hex, ↓reduceIte, Finset.sum_const_zero]
    exact scheduleOfRoutes_tardiness_of_unserved net μ routes t₀
      hunserved (ha₀ i) (hab i)

/-- `scheduleOfRoutes` tracks the underlying route family `routes`. -/
theorem tracksRouteFamily_scheduleOfRoutes {N K : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ) :
    TracksRouteFamily (scheduleOfRoutes net μ routes t₀) routes := by
  rw [tracksRouteFamily_iff]; intro _ _ _; rfl

/-- `scheduleOfRoutes` satisfies the split-depot boundary condition. -/
theorem hasDepotBoundary_scheduleOfRoutes {N K : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ) :
    HasDepotBoundary (scheduleOfRoutes net μ routes t₀) := by
  rw [hasDepotBoundary_iff]; intro u k
  simp [notMem_routeArcs_startDepot_right, notMem_routeArcs_endDepot_left]

/-- When every vehicle route is duplicate-free, `scheduleOfRoutes` has unit depot flows. -/
theorem hasUnitDepotFlow_scheduleOfRoutes {N K : Type*} [Fintype N] [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ)
    (h_nodup : ∀ k : K, (routes k).Nodup) :
    HasUnitDepotFlow (scheduleOfRoutes net μ routes t₀) :=
  hasUnitDepotFlow_iff.mpr fun k ↦
    ⟨sum_routeArcs_startDepot_left (h_nodup k), sum_routeArcs_endDepot_right (h_nodup k)⟩

/-- When every vehicle route is duplicate-free, `scheduleOfRoutes` conserves customer flow. -/
theorem conservesCustomerFlow_scheduleOfRoutes {N K : Type*} [Fintype N] [Fintype K]
    [DecidableEq N] (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ)
    (h_nodup : ∀ k : K, (routes k).Nodup) :
    ConservesCustomerFlow (scheduleOfRoutes net μ routes t₀) := by
  rw [conservesCustomerFlow_iff]; intro i k
  simp only [scheduleOfRoutes_arcUsed, sum_routeArcs_customer_right (h_nodup k) i,
    sum_routeArcs_customer_left (h_nodup k) i]

/-- When duplicate-free routes partition `N`, `scheduleOfRoutes` visits each customer once. -/
theorem visitsEachCustomerOnce_scheduleOfRoutes {N K : Type*} [Fintype N] [Fintype K]
    [DecidableEq N] (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ)
    (h_nodup : ∀ k : K, (routes k).Nodup) (h_part : ∀ i : N, ∃! k : K, i ∈ routes k) :
    VisitsEachCustomerOnce (scheduleOfRoutes net μ routes t₀) := by
  rw [visitsEachCustomerOnce_iff]; intro i
  rcases h_part i with ⟨k₀, hk₀, huniq⟩
  have hsum : (∑ k : K, ∑ v : DepotVertex N,
      (scheduleOfRoutes net μ routes t₀).arcUsed (.customer i) v k) =
      ∑ k : K, if i ∈ routes k then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun k _ ↦ sum_routeArcs_customer_left (h_nodup k) i
  rw [hsum, Finset.sum_eq_single k₀]
  · simp [hk₀]
  · intro k _ hk_ne
    have hnot : i ∉ routes k := fun hm ↦ hk_ne (huniq k hm)
    simp [hnot]
  · simp

/-- When each duplicate-free route respects `net.capacity`, `scheduleOfRoutes` satisfies
`RespectsVehicleCapacity`. -/
theorem respectsVehicleCapacity_scheduleOfRoutes {N K : Type*} [Fintype N] [Fintype K]
    [DecidableEq N] (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ)
    (h_nodup : ∀ k : K, (routes k).Nodup)
    (h_cap : ∀ k : K, ((routes k).map net.demand).sum ≤ net.capacity) :
    RespectsVehicleCapacity net (scheduleOfRoutes net μ routes t₀) := by
  rw [respectsVehicleCapacity_iff]; intro k
  have h1 : (∑ i : N, net.demand i * ∑ v : DepotVertex N,
      (scheduleOfRoutes net μ routes t₀).arcUsed (.customer i) v k) =
      ∑ i : N, if i ∈ routes k then net.demand i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [scheduleOfRoutes_arcUsed, sum_routeArcs_customer_left (h_nodup k) i]
    split_ifs <;> ring
  have h2 : (∑ i : N, if i ∈ routes k then net.demand i else 0) =
      ((routes k).map net.demand).sum := by
    rw [← List.sum_toFinset net.demand (h_nodup k),
      ← Finset.sum_subset (Finset.subset_univ (routes k).toFinset)]
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [List.mem_toFinset.mp hi]
    · intro i _ hi; simp [List.mem_toFinset.not.mp hi]
  rw [h1, h2]; exact h_cap k

/-- `scheduleOfRoutes` satisfies all soft time-window constraints with nonnegative tardiness. -/
theorem respectsSoftTimeWindows_scheduleOfRoutes {N K : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ) :
    RespectsSoftTimeWindows net (scheduleOfRoutes net μ routes t₀) := by
  rw [respectsSoftTimeWindows_iff]; intro i
  refine ⟨zero_le_finset_fold_max _ _, fun k ↦ ⟨?_, ?_⟩⟩
  · exact earliestStart_le_routeVertexTimeFrom net μ i .startDepot (by simp) (t₀ k) (routes k)
  · dsimp only [scheduleOfRoutes]
    have hle := le_finset_fold_max
      (fun k' : K ↦ routeVertexTimeFrom net μ .startDepot (t₀ k') (routes k') (.customer i) -
        net.latestStart i) (Finset.mem_univ k)
    linarith

/-- Under valid graph adjacency and nonnegative durations and departure times, `scheduleOfRoutes`
satisfies binary arc integrality and start-time nonnegativity. -/
theorem isBinaryArcSchedule_scheduleOfRoutes {N K : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ)
    (h_adj : ∀ k : K, ∀ e ∈ routeArcs (routes k), net.graph.Adj e.1 e.2)
    (ht : ∀ u v, 0 ≤ net.travelTime u v) (hμ : ∀ i, 0 ≤ μ i) (ht₀ : ∀ k, 0 ≤ t₀ k) :
    IsBinaryArcSchedule net (scheduleOfRoutes net μ routes t₀) := by
  rw [isBinaryArcSchedule_iff]; refine ⟨fun u v k ↦ ?_, fun v k ↦ ?_⟩
  · simp only [scheduleOfRoutes_arcUsed]; by_cases hmem : (u, v) ∈ routeArcs (routes k)
    · exact ⟨Or.inr (by simp [hmem]), fun _ ↦ h_adj k (u, v) hmem⟩
    · exact ⟨Or.inl (by simp [hmem]), by simp [hmem]⟩
  · exact routeVertexTimeFrom_nonneg net μ ht hμ .startDepot (t₀ k) (ht₀ k) (routes k) v

/-- For any `bigM` bounding inactive-arc time differences, `scheduleOfRoutes` satisfies big-`M`
start-time propagation. -/
theorem propagatesStartTimes_scheduleOfRoutes {N K : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ)
    (h_nodup : ∀ k : K, (routes k).Nodup) {bigM : ℝ}
    (hM : ∀ u v k, (u, v) ∉ routeArcs (routes k) →
      (scheduleOfRoutes net μ routes t₀).startTime u k + nodeMeanDuration μ u +
        net.travelTime u v - (scheduleOfRoutes net μ routes t₀).startTime v k ≤ bigM) :
    PropagatesStartTimes net μ bigM (scheduleOfRoutes net μ routes t₀) := by
  rw [propagatesStartTimes_iff]; intro u v k
  by_cases hmem : (u, v) ∈ routeArcs (routes k)
  · simp only [scheduleOfRoutes_arcUsed, hmem, ↓reduceIte, sub_self, mul_zero, sub_zero]
    rw [routeArcs_eq_routeArcsFrom] at hmem
    have hnd := routeVertices_nodup (h_nodup k); rw [routeVertices_def] at hnd
    exact routeVertexTimeFrom_step net μ .startDepot (t₀ k) (routes k) hnd hmem
  · have hbound := hM u v k hmem
    simp only [scheduleOfRoutes_arcUsed, hmem, ↓reduceIte, sub_zero, mul_one]; linarith

/-- Over a finite customer set `N`, there exists a finite threshold `M₀` such that
`scheduleOfRoutes` satisfies `PropagatesStartTimes` for every `bigM ≥ M₀`. -/
theorem exists_bigM_propagatesStartTimes_scheduleOfRoutes {N K : Type*} [Finite N] [Fintype K]
    [DecidableEq N] (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ)
    (h_nodup : ∀ k : K, (routes k).Nodup) :
    ∃ M₀ : ℝ, ∀ bigM ≥ M₀,
      PropagatesStartTimes net μ bigM (scheduleOfRoutes net μ routes t₀) := by
  have := Fintype.ofFinite N
  let sched := scheduleOfRoutes net μ routes t₀
  let f : (DepotVertex N × DepotVertex N) × K → ℝ := fun p ↦
    sched.startTime p.1.1 p.2 + nodeMeanDuration μ p.1.1 + net.travelTime p.1.1 p.1.2 -
      sched.startTime p.1.2 p.2
  refine ⟨Finset.univ.fold max 0 f, fun bigM hbigM ↦ ?_⟩
  refine propagatesStartTimes_scheduleOfRoutes net μ routes t₀ h_nodup fun u v k _ ↦ ?_
  exact (le_finset_fold_max f (Finset.mem_univ ((u, v), k))).trans hbigM

/-- Total arc travel cost of `scheduleOfRoutes` equals the fleet sum of `routeTravelCost`. -/
theorem totalArcTravelCost_scheduleOfRoutes {N K : Type*} [Fintype N] [Fintype K]
    [DecidableEq N] (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ)
    (h_nodup : ∀ k : K, (routes k).Nodup) :
    totalArcTravelCost net (scheduleOfRoutes net μ routes t₀) =
      ∑ k : K, routeTravelCost net.travelCost (routes k) := by
  rw [totalArcTravelCost_apply]
  exact Finset.sum_congr rfl fun k _ ↦ sum_routeArcs_weight (h_nodup k) net.travelCost

/-! ### Big-`M` subtour elimination and deterministic shift-span bound -/

/-- Along any active arc `sched.arcUsed u v k = 1`, big-`M` propagation forces start times to
advance by at least `nodeMeanDuration μ u + net.travelTime u v`. -/
theorem startTime_step_of_arcUsed_eq_one {N K : Type*} {net : CVRPTWNetwork N K} {μ : N → ℝ}
    {bigM : ℝ} {sched : RoutingSchedule N K} (hprop : PropagatesStartTimes net μ bigM sched)
    {u v : DepotVertex N} {k : K} (harc : sched.arcUsed u v k = 1) :
    sched.startTime u k + nodeMeanDuration μ u + net.travelTime u v ≤ sched.startTime v k := by
  have h := propagatesStartTimes_iff.mp hprop u v k; rw [harc] at h; linarith

/-- Big-`M` subtour elimination: if `PropagatesStartTimes` holds and every customer has strictly
positive service-plus-travel increment `0 < μ i + t(i, v)`, no vehicle can traverse a non-empty
closed cycle of active customer arcs. -/
theorem customerCycle_impossible {N K : Type*} {net : CVRPTWNetwork N K} {μ : N → ℝ}
    {bigM : ℝ} {sched : RoutingSchedule N K} (hprop : PropagatesStartTimes net μ bigM sched)
    (hpos : ∀ (i : N) (v : DepotVertex N), 0 < μ i + net.travelTime (.customer i) v)
    (k : K) (C : List N) (hC : C ≠ []) :
    ¬ ∀ p ∈ C.zip (C.tail ++ [C.head hC]),
        sched.arcUsed (.customer p.1) (.customer p.2) k = 1 := by
  intro hcyc; rcases List.exists_cons_of_ne_nil hC with ⟨i₀, rest, rfl⟩
  simp only [List.tail_cons, List.head_cons] at hcyc
  suffices ∀ (u : N) (L : List N),
      (∀ p ∈ (u :: L).zip (L ++ [i₀]), sched.arcUsed (.customer p.1) (.customer p.2) k = 1) →
      sched.startTime (.customer u) k < sched.startTime (.customer i₀) k from
    lt_irrefl _ (this i₀ rest hcyc)
  intro u L; induction L generalizing u with
  | nil =>
    intro hL
    have hstep := startTime_step_of_arcUsed_eq_one hprop (hL (u, i₀) (by simp))
    simp only [nodeMeanDuration_customer] at hstep; linarith [hpos u (.customer i₀)]
  | cons j tail ih =>
    intro hL
    have hstep := startTime_step_of_arcUsed_eq_one hprop (hL (u, j) (by simp))
    have htail := ih j fun p hp_mem ↦ hL p (by simp [hp_mem])
    simp only [nodeMeanDuration_customer] at hstep; linarith [hpos u (.customer j)]

/-- Telescoping big-`M` propagation along all arcs of a route `R` bounds the deterministic route
duration from above by the planned shift span `T_{n+1,k} - T_{0,k}`. -/
theorem routeDeterministicDuration_le_span {N K : Type*} {net : CVRPTWNetwork N K} {μ : N → ℝ}
    {bigM : ℝ} {sched : RoutingSchedule N K} (hprop : PropagatesStartTimes net μ bigM sched)
    {R : List N} {k : K} (h_active : ∀ e ∈ routeArcs R, sched.arcUsed e.1 e.2 k = 1) :
    routeDeterministicDuration μ net.travelTime R ≤
      sched.startTime .endDepot k - sched.startTime .startDepot k := by
  rw [routeDeterministicDuration_apply, routeTravelTime_eq_routeTravelFrom]
  rw [routeArcs_eq_routeArcsFrom] at h_active
  suffices ∀ (u : DepotVertex N) (L : List N),
      (∀ e ∈ routeArcsFrom u L, sched.arcUsed e.1 e.2 k = 1) →
      nodeMeanDuration μ u + routeMeanService μ L + routeTravelFrom net.travelTime u L ≤
        sched.startTime .endDepot k - sched.startTime u k by
    simpa using this .startDepot R h_active
  intro u L; induction L generalizing u with
  | nil =>
    intro hL
    have hstep := startTime_step_of_arcUsed_eq_one hprop
      (hL (u, .endDepot) (by simp [routeArcsFrom]))
    simp only [routeMeanService_nil, routeTravelFrom_nil]; linarith
  | cons i rest ih =>
    intro hL
    have hstep := startTime_step_of_arcUsed_eq_one hprop
      (hL (u, .customer i) (by simp [routeArcsFrom]))
    have hrest := ih (.customer i) fun e he ↦ hL e (by simp [routeArcsFrom, he])
    simp only [nodeMeanDuration_customer, routeMeanService_cons, routeTravelFrom_cons] at hrest ⊢
    linarith

/-- Under `scheduleOfRoutes`, vehicle `k` starts from `startDepot` at `t₀ k`. -/
theorem scheduleOfRoutes_startTime_startDepot {N K : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ) (k : K) :
    (scheduleOfRoutes net μ routes t₀).startTime .startDepot k = t₀ k := by
  simp [routeVertexTimeFrom_self]

/-- The planned ending depot arrival time under `scheduleOfRoutes` agrees identically with the
time-window-clamped completion `windowedEndTime net μ (t₀ k) (routes k)`. -/
theorem scheduleOfRoutes_startTime_endDepot_eq_windowedEndTime {N K : Type*} [Fintype K]
    [DecidableEq N] (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N)
    (t₀ : K → ℝ) (k : K) :
    (scheduleOfRoutes net μ routes t₀).startTime .endDepot k =
      windowedEndTime net μ (t₀ k) (routes k) := by
  rw [scheduleOfRoutes_startTime, windowedEndTime_apply]
  suffices ∀ (u : DepotVertex N) (cur : ℝ) (L : List N), u ≠ .endDepot →
      routeVertexTimeFrom net μ u cur L .endDepot =
        windowedEndFrom net μ u (cur + nodeMeanDuration μ u) L by
    simpa using this .startDepot (t₀ k) (routes k) (by simp)
  intro u cur L hu
  induction L generalizing u cur with
  | nil =>
    simp [routeVertexTimeFrom_nil, windowedEndFrom_nil, hu.symm]
  | cons i rest ih =>
    simp only [routeVertexTimeFrom_cons, hu.symm, ↓reduceIte, windowedEndFrom_cons]
    have hi := ih (.customer i)
      (max (net.earliestStart i)
        (cur + nodeMeanDuration μ u + net.travelTime u (.customer i)))
      (by simp)
    simpa [nodeMeanDuration_customer, add_assoc] using hi

/-- The planned depot-to-depot span under `scheduleOfRoutes` equals
`windowedEndTime net μ (t₀ k) (routes k) - t₀ k`. -/
theorem scheduleOfRoutes_span_eq_windowedEndTime_sub {N K : Type*} [Fintype K] [DecidableEq N]
    (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ) (k : K) :
    (scheduleOfRoutes net μ routes t₀).startTime .endDepot k -
        (scheduleOfRoutes net μ routes t₀).startTime .startDepot k =
      windowedEndTime net μ (t₀ k) (routes k) - t₀ k := by
  rw [scheduleOfRoutes_startTime_endDepot_eq_windowedEndTime,
    scheduleOfRoutes_startTime_startDepot]

/-- Under waiting-free arrivals `IsRouteNoWait net μ (t₀ k) (routes k)`, the planned MILP shift
span `T_{n+1,k} - T_{0,k}` of `scheduleOfRoutes` equals `routeDeterministicDuration`. -/
theorem scheduleOfRoutes_span_eq_routeDeterministicDuration_of_noWait {N K : Type*} [Fintype K]
    [DecidableEq N] (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ)
    {k : K} (h_noWait : IsRouteNoWait net μ (t₀ k) (routes k)) :
    (scheduleOfRoutes net μ routes t₀).startTime .endDepot k -
        (scheduleOfRoutes net μ routes t₀).startTime .startDepot k =
      routeDeterministicDuration μ net.travelTime (routes k) := by
  rw [scheduleOfRoutes_span_eq_windowedEndTime_sub,
    windowedEndTime_eq_activeEndTime_of_noWait net μ (t₀ k) h_noWait,
    activeEndTime_sub_start, routeDeterministicDuration_apply, routeMeanService_def]

/-- When every vehicle route is waiting-free under point forecasts `μ` and has deterministic
duration within `net.shiftLimit k`, `scheduleOfRoutes` satisfies `HasBoundedPlannedSpan`. -/
theorem hasBoundedPlannedSpan_scheduleOfRoutes_of_noWait {N K : Type*} [Fintype K]
    [DecidableEq N] (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ)
    (h_noWait : ∀ k : K, IsRouteNoWait net μ (t₀ k) (routes k))
    (h_det : ∀ k : K, routeDeterministicDuration μ net.travelTime (routes k) ≤ net.shiftLimit k) :
    HasBoundedPlannedSpan net (scheduleOfRoutes net μ routes t₀) :=
  hasBoundedPlannedSpan_iff.mpr fun k ↦ by
    rw [scheduleOfRoutes_span_eq_routeDeterministicDuration_of_noWait net μ routes t₀ (h_noWait k)]
    exact h_det k

/-! ### Converse MIP-to-routes extraction and equivalence -/

private noncomputable def extractRouteFrom {N K : Type*} [Fintype N]
    (sched : RoutingSchedule N K) (k : K) : ℕ → DepotVertex N → List N
  | 0, _ => []
  | m + 1, u => by
      classical
      let cands : Finset N :=
        Finset.univ.filter fun j : N ↦ sched.arcUsed u (.customer j) k = 1
      exact if h : cands.Nonempty then
        let j := Classical.choose h
        j :: extractRouteFrom sched k m (.customer j)
      else []

/-- Extracts the ordered sequence of customers visited by vehicle `k` starting from `startDepot`
by following active outgoing customer arcs `sched.arcUsed u (.customer j) k = 1` for at most
`Fintype.card N + 1` steps. -/
noncomputable def routesOfSchedule {N K : Type*} [Fintype N]
    (sched : RoutingSchedule N K) (k : K) : List N :=
  extractRouteFrom sched k (Fintype.card N + 1) .startDepot

private lemma eq_of_mem_of_nodup_map_fst {α β : Type*} {arcs : List (α × β)}
    (hnd : (arcs.map Prod.fst).Nodup) {a : α} {b₁ b₂ : β}
    (h₁ : (a, b₁) ∈ arcs) (h₂ : (a, b₂) ∈ arcs) : b₁ = b₂ := by
  induction arcs with
  | nil => cases h₁
  | cons p rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h₁ with h₁_eq | h₁' <;> rcases List.mem_cons.mp h₂ with h₂_eq | h₂'
    · exact (Prod.mk.inj (h₁_eq.trans h₂_eq.symm)).2
    · subst h₁_eq
      exact absurd (List.mem_map_of_mem (f := Prod.fst) h₂') hnd.1
    · subst h₂_eq
      exact absurd (List.mem_map_of_mem (f := Prod.fst) h₁') hnd.1
    · exact ih hnd.2 h₁' h₂'

private lemma extractRouteFrom_scheduleOfRoutes_aux {N K : Type*} [Fintype N] [Fintype K]
    [DecidableEq N] (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N) (t₀ : K → ℝ)
    (k : K) (hR : (routes k).Nodup) :
    ∀ (L : List N) (u : DepotVertex N) (m : ℕ),
      routeArcsFrom u L ⊆ routeArcs (routes k) → L.length ≤ m →
      extractRouteFrom (scheduleOfRoutes net μ routes t₀) k m u = L
  | [], _, 0, _, _ => by rfl
  | [], u, m + 1, hsub, _ => by
      classical
      have hu_end : (u, .endDepot) ∈ routeArcs (routes k) :=
        hsub (by simp [routeArcsFrom])
      have hfst_nd : ((routeArcs (routes k)).map Prod.fst).Nodup := by
        rw [routeArcs_eq_routeArcsFrom, map_fst_routeArcsFrom, List.nodup_cons]
        exact ⟨by simp, hR.map (customer_injective N)⟩
      have hnone : ∀ j : N,
          (scheduleOfRoutes net μ routes t₀).arcUsed u (.customer j) k ≠ 1 := by
        intro j hj
        simp only [scheduleOfRoutes_arcUsed] at hj
        split_ifs at hj with hmem
        · have heq := eq_of_mem_of_nodup_map_fst hfst_nd hu_end hmem
          cases heq
        · norm_num at hj
      have hnot : ¬ (Finset.univ.filter fun j : N ↦
          (scheduleOfRoutes net μ routes t₀).arcUsed u (.customer j) k = 1).Nonempty := by
        rintro ⟨j, hj⟩
        exact hnone j (Finset.mem_filter.mp hj).2
      simp only [extractRouteFrom, hnot, ↓reduceDIte]
  | _ :: _, _, 0, _, hm => by simp at hm
  | i :: rest, u, m + 1, hsub, hm => by
      classical
      have hui : (u, .customer i) ∈ routeArcs (routes k) :=
        hsub (by simp [routeArcsFrom])
      have hfst_nd : ((routeArcs (routes k)).map Prod.fst).Nodup := by
        rw [routeArcs_eq_routeArcsFrom, map_fst_routeArcsFrom, List.nodup_cons]
        exact ⟨by simp, hR.map (customer_injective N)⟩
      have hui_one : (scheduleOfRoutes net μ routes t₀).arcUsed u (.customer i) k = 1 := by
        simp [hui]
      have huniq : ∀ j : N,
          (scheduleOfRoutes net μ routes t₀).arcUsed u (.customer j) k = 1 → j = i := by
        intro j hj
        simp only [scheduleOfRoutes_arcUsed] at hj
        split_ifs at hj with hmem
        · exact (customer_injective N) (eq_of_mem_of_nodup_map_fst hfst_nd hmem hui)
        · norm_num at hj
      have hne : (Finset.univ.filter fun j : N ↦
          (scheduleOfRoutes net μ routes t₀).arcUsed u (.customer j) k = 1).Nonempty :=
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui_one⟩⟩
      have hchoose : Classical.choose hne = i :=
        huniq _ (Finset.mem_filter.mp (Classical.choose_spec hne)).2
      simp only [extractRouteFrom, hne, ↓reduceDIte, hchoose]
      congr 1
      refine extractRouteFrom_scheduleOfRoutes_aux net μ routes t₀ k hR rest (.customer i) m
        (fun e he ↦ hsub (by simp [routeArcsFrom, he])) (by simpa using hm)

/-- Extracting routes via `routesOfSchedule` from `scheduleOfRoutes` recovers the original
duplicate-free route family `routes`. -/
theorem routesOfSchedule_scheduleOfRoutes {N K : Type*} [Fintype N] [Fintype K]
    [DecidableEq N] (net : CVRPTWNetwork N K) (μ : N → ℝ) (routes : K → List N)
    (t₀ : K → ℝ) (h_nodup : ∀ k : K, (routes k).Nodup) :
    routesOfSchedule (scheduleOfRoutes net μ routes t₀) = routes := by
  classical
  funext k
  have hlen : (routes k).length ≤ Fintype.card N + 1 := by
    have hcard : (routes k).toFinset.card = (routes k).length :=
      List.toFinset_card_of_nodup (h_nodup k)
    have hle : (routes k).toFinset.card ≤ Fintype.card N :=
      Finset.card_le_univ (routes k).toFinset
    omega
  exact extractRouteFrom_scheduleOfRoutes_aux net μ routes t₀ k (h_nodup k) (routes k)
    .startDepot (Fintype.card N + 1)
    (by rw [routeArcs_eq_routeArcsFrom]) hlen

private lemma startTime_lt_of_mem_extractRouteFrom {N K : Type*} [Fintype N]
    {net : CVRPTWNetwork N K} {μ : N → ℝ} {bigM : ℝ} {sched : RoutingSchedule N K}
    (hprop : PropagatesStartTimes net μ bigM sched)
    (hpos : ∀ (i : N) (v : DepotVertex N), 0 < μ i + net.travelTime (.customer i) v)
    (k : K) :
    ∀ (m : ℕ) (u : DepotVertex N) (a x : N),
      u = .customer a → x ∈ extractRouteFrom sched k m u →
      sched.startTime (.customer a) k < sched.startTime (.customer x) k
  | 0, _, _, _, _, hx => by simp [extractRouteFrom] at hx
  | m + 1, u, a, x, hu, hx => by
      classical
      simp only [extractRouteFrom] at hx
      split_ifs at hx with h
      · set j := Classical.choose h
        have hj_arc : sched.arcUsed u (.customer j) k = 1 :=
          (Finset.mem_filter.mp (Classical.choose_spec h)).2
        rw [hu] at hj_arc
        have hstep := startTime_step_of_arcUsed_eq_one hprop hj_arc
        simp only [nodeMeanDuration_customer] at hstep
        have haj : sched.startTime (.customer a) k < sched.startTime (.customer j) k := by
          linarith [hpos a (.customer j)]
        rcases List.mem_cons.mp hx with rfl | hx_rest
        · exact haj
        · exact haj.trans
            (startTime_lt_of_mem_extractRouteFrom hprop hpos k m (.customer j) j x rfl hx_rest)
      · simp at hx

private lemma extractRouteFrom_nodup {N K : Type*} [Fintype N]
    {net : CVRPTWNetwork N K} {μ : N → ℝ} {bigM : ℝ} {sched : RoutingSchedule N K}
    (hprop : PropagatesStartTimes net μ bigM sched)
    (hpos : ∀ (i : N) (v : DepotVertex N), 0 < μ i + net.travelTime (.customer i) v)
    (k : K) :
    ∀ (m : ℕ) (u : DepotVertex N), (extractRouteFrom sched k m u).Nodup
  | 0, _ => by simp [extractRouteFrom]
  | m + 1, u => by
      classical
      simp only [extractRouteFrom]
      split_ifs with h
      · set j := Classical.choose h
        rw [List.nodup_cons]
        refine ⟨fun hj ↦ ?_, extractRouteFrom_nodup hprop hpos k m (.customer j)⟩
        exact lt_irrefl _
          (startTime_lt_of_mem_extractRouteFrom hprop hpos k m (.customer j) j j rfl hj)
      · exact List.nodup_nil

private lemma arcUsed_nonneg {N K : Type*} {net : CVRPTWNetwork N K}
    {sched : RoutingSchedule N K} (hbin : IsBinaryArcSchedule net sched)
    (u v : DepotVertex N) (k : K) : 0 ≤ sched.arcUsed u v k := by
  rcases (isBinaryArcSchedule_iff.mp hbin).1 u v k with ⟨h01, _⟩
  rcases h01 with h0 | h1
  · rw [h0]
  · rw [h1]; exact zero_le_one

private lemma arcUsed_self_eq_zero {N K : Type*} {net : CVRPTWNetwork N K}
    {sched : RoutingSchedule N K} (hbin : IsBinaryArcSchedule net sched)
    (hloop : net.graph.IsLoopless) (u : DepotVertex N) (k : K) :
    sched.arcUsed u u k = 0 :=
  ((isBinaryArcSchedule_iff.mp hbin).1 u u k).1.resolve_right
    fun h1 ↦ hloop u (((isBinaryArcSchedule_iff.mp hbin).1 u u k).2 h1)

private lemma eq_of_sum_le_one_of_eq_one {α : Type*} {s : Finset α}
    {f : α → ℝ} (hnonneg : ∀ x ∈ s, 0 ≤ f x) (hsum : ∑ x ∈ s, f x ≤ 1)
    {x₁ x₂ : α} (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s) (h₁ : f x₁ = 1) (h₂ : f x₂ = 1) :
    x₁ = x₂ := by
  classical
  by_contra hne
  have hsum_ge : f x₁ + f x₂ ≤ ∑ x ∈ s, f x := by
    rw [← Finset.add_sum_erase s f hx₁]
    exact add_le_add le_rfl
      (Finset.single_le_sum (fun x hx ↦ hnonneg x (Finset.mem_of_mem_erase hx))
        (Finset.mem_erase.mpr ⟨fun h ↦ hne h.symm, hx₂⟩))
  linarith

private lemma exists_eq_one_of_sum_eq_one {α : Type*} {s : Finset α} {f : α → ℝ}
    (h01 : ∀ x ∈ s, f x = 0 ∨ f x = 1) (hsum : ∑ x ∈ s, f x = 1) :
    ∃ x ∈ s, f x = 1 := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ x ∈ s, f x = 0 := fun x hx ↦ (h01 x hx).resolve_right (hnone x hx)
  rw [Finset.sum_eq_zero hzero] at hsum
  exact zero_ne_one hsum

private lemma sum_customer_arcUsed_le_one {N K : Type*} [Fintype N] [Fintype K]
    {net : CVRPTWNetwork N K} {sched : RoutingSchedule N K}
    (hvisit : VisitsEachCustomerOnce sched) (hbin : IsBinaryArcSchedule net sched)
    (i : N) (k : K) :
    ∑ v : DepotVertex N, sched.arcUsed (.customer i) v k ≤ 1 := by
  have h := Finset.single_le_sum
    (f := fun k' : K ↦ ∑ v : DepotVertex N, sched.arcUsed (.customer i) v k')
    (fun k' _ ↦ Finset.sum_nonneg fun v _ ↦ arcUsed_nonneg hbin (.customer i) v k')
    (Finset.mem_univ k)
  exact h.trans (visitsEachCustomerOnce_iff.mp hvisit i).le

private lemma sum_customer_out_eq_one_of_in {N K : Type*} [Fintype N] [Fintype K]
    {net : CVRPTWNetwork N K} {sched : RoutingSchedule N K}
    (hcons : ConservesCustomerFlow sched) (hvisit : VisitsEachCustomerOnce sched)
    (hbin : IsBinaryArcSchedule net sched)
    {u : DepotVertex N} {i : N} {k : K} (hu : sched.arcUsed u (.customer i) k = 1) :
    ∑ v : DepotVertex N, sched.arcUsed (.customer i) v k = 1 := by
  have hle := sum_customer_arcUsed_le_one hvisit hbin i k
  have hge : 1 ≤ ∑ v : DepotVertex N, sched.arcUsed (.customer i) v k := by
    rw [← conservesCustomerFlow_iff.mp hcons i k]
    calc (1 : ℝ) = sched.arcUsed u (.customer i) k := hu.symm
      _ ≤ ∑ v : DepotVertex N, sched.arcUsed v (.customer i) k :=
          Finset.single_le_sum (fun v _ ↦ arcUsed_nonneg hbin v (.customer i) k)
            (Finset.mem_univ u)
  exact le_antisymm hle hge

private lemma arcUsed_endDepot_of_not_exists_customer {N K : Type*} [Fintype N]
    {net : CVRPTWNetwork N K} {sched : RoutingSchedule N K}
    (hbnd : HasDepotBoundary sched) (hbin : IsBinaryArcSchedule net sched)
    (u : DepotVertex N) (k : K)
    (hsum : ∑ v : DepotVertex N, sched.arcUsed u v k = 1)
    (hnot : ∀ j : N, sched.arcUsed u (.customer j) k ≠ 1) :
    sched.arcUsed u .endDepot k = 1 := by
  rcases exists_eq_one_of_sum_eq_one
    (fun v _ ↦ (isBinaryArcSchedule_iff.mp hbin).1 u v k |>.1) hsum with ⟨v, _, hv⟩
  rcases v with _ | j | _
  · exact absurd hv (by simp [(hasDepotBoundary_iff.mp hbnd u k).1])
  · exact absurd hv (hnot j)
  · exact hv

private lemma arcUsed_eq_one_of_mem_routeArcsFrom_extractRouteFrom {N K : Type*}
    [Fintype N] [Fintype K] {net : CVRPTWNetwork N K} {sched : RoutingSchedule N K}
    (hbnd : HasDepotBoundary sched) (hcons : ConservesCustomerFlow sched)
    (hvisit : VisitsEachCustomerOnce sched) (hbin : IsBinaryArcSchedule net sched) (k : K) :
    ∀ (m : ℕ) (u : DepotVertex N),
      (∑ v : DepotVertex N, sched.arcUsed u v k = 1) →
      (extractRouteFrom sched k (m + 1) u).length ≤ m →
      ∀ a b : DepotVertex N,
        (a, b) ∈ routeArcsFrom u (extractRouteFrom sched k (m + 1) u) →
        sched.arcUsed a b k = 1
  | 0, u, hsum, hlen, a, b, hab => by
      classical
      have hnil : extractRouteFrom sched k 1 u = [] :=
        List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
      rw [hnil] at hab
      simp only [routeArcsFrom, List.mem_singleton, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩
      refine arcUsed_endDepot_of_not_exists_customer hbnd hbin a k hsum fun j hj ↦ ?_
      have hne : (Finset.univ.filter fun j' : N ↦
          sched.arcUsed a (.customer j') k = 1).Nonempty :=
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      have hcons_eq : extractRouteFrom sched k 1 a = [Classical.choose hne] := by
        simp [extractRouteFrom, hne, ↓reduceDIte]
      rw [hcons_eq] at hnil; cases hnil
  | m + 1, u, hsum, hlen, a, b, hab => by
      classical
      by_cases hne : (Finset.univ.filter fun j : N ↦
          sched.arcUsed u (.customer j) k = 1).Nonempty
      · set j := Classical.choose hne
        have hj_arc : sched.arcUsed u (.customer j) k = 1 :=
          (Finset.mem_filter.mp (Classical.choose_spec hne)).2
        have hcons_eq : extractRouteFrom sched k (m + 2) u =
            j :: extractRouteFrom sched k (m + 1) (.customer j) := by
          simp [extractRouteFrom, hne, ↓reduceDIte, j]
        rw [hcons_eq] at hab hlen
        simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
        simp only [routeArcsFrom, List.mem_cons, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩ | hab_rest
        · exact hj_arc
        · exact arcUsed_eq_one_of_mem_routeArcsFrom_extractRouteFrom
            hbnd hcons hvisit hbin k m (.customer j)
            (sum_customer_out_eq_one_of_in hcons hvisit hbin hj_arc)
            hlen a b hab_rest
      · have hnil : extractRouteFrom sched k (m + 2) u = [] := by
          simp [extractRouteFrom, hne, ↓reduceDIte]
        rw [hnil] at hab
        simp only [routeArcsFrom, List.mem_singleton, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩
        exact arcUsed_endDepot_of_not_exists_customer hbnd hbin a k hsum
          fun j hj ↦ hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

private lemma arcUsed_eq_one_of_mem_routeArcs {N K : Type*} [Fintype N] [Fintype K]
    {net : CVRPTWNetwork N K} {μ : N → ℝ} {bigM : ℝ}
    {sched : RoutingSchedule N K}
    (hunit : HasUnitDepotFlow sched) (hbnd : HasDepotBoundary sched)
    (hcons : ConservesCustomerFlow sched) (hvisit : VisitsEachCustomerOnce sched)
    (hbin : IsBinaryArcSchedule net sched)
    (hprop : PropagatesStartTimes net μ bigM sched)
    (hpos : ∀ (i : N) (v : DepotVertex N), 0 < μ i + net.travelTime (.customer i) v)
    (k : K) {a b : DepotVertex N}
    (hab : (a, b) ∈ routeArcs (routesOfSchedule sched k)) :
    sched.arcUsed a b k = 1 := by
  classical
  have hnd : (routesOfSchedule sched k).Nodup :=
    extractRouteFrom_nodup hprop hpos k (Fintype.card N + 1) .startDepot
  have hlen : (routesOfSchedule sched k).length ≤ Fintype.card N := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_univ _
  rw [routeArcs_eq_routeArcsFrom] at hab
  exact arcUsed_eq_one_of_mem_routeArcsFrom_extractRouteFrom hbnd hcons hvisit hbin k
    (Fintype.card N) .startDepot (hasUnitDepotFlow_iff.mp hunit k).1 hlen a b hab

private lemma mem_routeArcs_of_fst_mem {N K : Type*} [Fintype N] [Fintype K]
    {net : CVRPTWNetwork N K} {μ : N → ℝ} {bigM : ℝ}
    {sched : RoutingSchedule N K}
    (hunit : HasUnitDepotFlow sched) (hbnd : HasDepotBoundary sched)
    (hcons : ConservesCustomerFlow sched) (hvisit : VisitsEachCustomerOnce sched)
    (hbin : IsBinaryArcSchedule net sched)
    (hprop : PropagatesStartTimes net μ bigM sched)
    (hpos : ∀ (i : N) (v : DepotVertex N), 0 < μ i + net.travelTime (.customer i) v)
    (k : K) {u v : DepotVertex N}
    (hu_sum : ∑ w : DepotVertex N, sched.arcUsed u w k ≤ 1)
    (hu_fst : u ∈ (routeArcs (routesOfSchedule sched k)).map Prod.fst)
    (huv : sched.arcUsed u v k = 1) :
    (u, v) ∈ routeArcs (routesOfSchedule sched k) := by
  rcases List.mem_map.mp hu_fst with ⟨e, he_mem, he_fst⟩
  have he_eq : (u, e.2) ∈ routeArcs (routesOfSchedule sched k) := by
    rcases e with ⟨e₁, e₂⟩; dsimp only at he_fst; subst he_fst; exact he_mem
  have he_one :=
    arcUsed_eq_one_of_mem_routeArcs hunit hbnd hcons hvisit hbin hprop hpos k he_eq
  have he2 : e.2 = v := eq_of_sum_le_one_of_eq_one
    (fun w _ ↦ arcUsed_nonneg hbin u w k) hu_sum
    (Finset.mem_univ e.2) (Finset.mem_univ v) he_one huv
  rwa [← he2]

private lemma mem_routesOfSchedule_of_arcUsed {N K : Type*} [Fintype N] [Fintype K]
    {net : CVRPTWNetwork N K} {μ : N → ℝ} {bigM : ℝ}
    {sched : RoutingSchedule N K}
    (hunit : HasUnitDepotFlow sched) (hbnd : HasDepotBoundary sched)
    (hcons : ConservesCustomerFlow sched) (hvisit : VisitsEachCustomerOnce sched)
    (hbin : IsBinaryArcSchedule net sched)
    (hprop : PropagatesStartTimes net μ bigM sched)
    (hpos : ∀ (i : N) (v : DepotVertex N), 0 < μ i + net.travelTime (.customer i) v)
    (k : K) (i : N) (v : DepotVertex N) (hiv : sched.arcUsed (.customer i) v k = 1) :
    i ∈ routesOfSchedule sched k := by
  classical
  let R := routesOfSchedule sched k
  have hmem_of_arc : ∀ u : DepotVertex N,
      (∑ w : DepotVertex N, sched.arcUsed u w k ≤ 1) →
      u ∈ (routeArcs R).map Prod.fst →
      ∀ x : N, sched.arcUsed u (.customer x) k = 1 → x ∈ R := by
    intro u hu_sum hu_fst x hux
    have harc := mem_routeArcs_of_fst_mem
      hunit hbnd hcons hvisit hbin hprop hpos k hu_sum hu_fst hux
    have hsnd := List.mem_map_of_mem (f := Prod.snd) harc
    rw [routeArcs_eq_routeArcsFrom, map_snd_routeArcsFrom] at hsnd
    simpa using hsnd
  by_contra hiR
  let P : N → Prop := fun x ↦ (∃ w : DepotVertex N, sched.arcUsed (.customer x) w k = 1) ∧ x ∉ R
  have hstep : ∀ x : N, P x →
    ∃ x' : N, sched.arcUsed (.customer x') (.customer x) k = 1 ∧ P x' := by
    rintro x ⟨⟨w, hxw⟩, hxR⟩
    have hsum_in : ∑ a : DepotVertex N, sched.arcUsed a (.customer x) k = 1 := by
      rw [conservesCustomerFlow_iff.mp hcons x k]
      exact le_antisymm (sum_customer_arcUsed_le_one hvisit hbin x k)
        (by calc (1 : ℝ) = sched.arcUsed (.customer x) w k := hxw.symm
              _ ≤ ∑ b : DepotVertex N, sched.arcUsed (.customer x) b k :=
                  Finset.single_le_sum (fun b _ ↦ arcUsed_nonneg hbin (.customer x) b k)
                    (Finset.mem_univ w))
    rcases exists_eq_one_of_sum_eq_one
      (fun a _ ↦ (isBinaryArcSchedule_iff.mp hbin).1 a (.customer x) k |>.1)
      hsum_in with ⟨a, _, hax⟩
    rcases a with _ | x' | _
    · have hfst : DepotVertex.startDepot ∈ (routeArcs R).map Prod.fst := by
        rw [routeArcs_eq_routeArcsFrom, map_fst_routeArcsFrom]; exact List.mem_cons_self
      exact absurd (hmem_of_arc .startDepot (hasUnitDepotFlow_iff.mp hunit k).1.le hfst x hax) hxR
    · refine ⟨x', hax, ⟨.customer x, hax⟩, fun hx'R ↦ ?_⟩
      have hfst : DepotVertex.customer x' ∈ (routeArcs R).map Prod.fst := by
        rw [routeArcs_eq_routeArcsFrom, map_fst_routeArcsFrom]
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem hx'R)
      exact hxR (hmem_of_arc (.customer x') (sum_customer_arcUsed_le_one hvisit hbin x' k)
        hfst x hax)
    · exact absurd hax (by simp [(hasDepotBoundary_iff.mp hbnd (.customer x) k).2])
  let nextPrev : N → N := fun x ↦ if h : P x then Classical.choose (hstep x h) else x
  let seq : ℕ → N := Nat.rec i (fun _ cur ↦ nextPrev cur)
  have hseq_prop : ∀ r : ℕ, P (seq r) := by
    intro r
    induction r with
    | zero => exact ⟨⟨v, hiv⟩, hiR⟩
    | succ r ih =>
      change P (nextPrev (seq r))
      dsimp only [nextPrev]
      simp only [ih, ↓reduceDIte]
      exact (Classical.choose_spec (hstep (seq r) ih)).2
  have hseq_arc : ∀ r : ℕ,
      sched.arcUsed (.customer (seq (r + 1))) (.customer (seq r)) k = 1 := by
    intro r
    change sched.arcUsed (.customer (nextPrev (seq r))) (.customer (seq r)) k = 1
    dsimp only [nextPrev]
    simp only [hseq_prop r, ↓reduceDIte]
    exact (Classical.choose_spec (hstep (seq r) (hseq_prop r))).1
  have hanti : StrictAnti fun r : ℕ ↦ sched.startTime (.customer (seq r)) k := by
    refine strictAnti_nat_of_succ_lt fun r ↦ ?_
    have hs := startTime_step_of_arcUsed_eq_one hprop (hseq_arc r)
    simp only [nodeMeanDuration_customer] at hs
    linarith [hpos (seq (r + 1)) (.customer (seq r))]
  have hinj : Function.Injective fun r : Fin (Fintype.card N + 1) ↦ seq r.val := by
    intro r₁ r₂ heq
    dsimp only at heq
    have hst : sched.startTime (.customer (seq r₁.val)) k =
        sched.startTime (.customer (seq r₂.val)) k := by rw [heq]
    exact Fin.ext (hanti.injective hst)
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Every feasible MIP schedule `sched` (with loopless graph and strictly positive customer
increments) tracks its extracted route family `routesOfSchedule sched`. -/
theorem tracksRouteFamily_routesOfSchedule {N K : Type*} [Fintype N] [Fintype K]
    [DecidableEq N] {net : CVRPTWNetwork N K} {μ : N → ℝ} {bigM : ℝ}
    {sched : RoutingSchedule N K}
    (hunit : HasUnitDepotFlow sched) (hbnd : HasDepotBoundary sched)
    (hcons : ConservesCustomerFlow sched) (hvisit : VisitsEachCustomerOnce sched)
    (hbin : IsBinaryArcSchedule net sched) (hloop : net.graph.IsLoopless)
    (hprop : PropagatesStartTimes net μ bigM sched)
    (hpos : ∀ (i : N) (v : DepotVertex N), 0 < μ i + net.travelTime (.customer i) v) :
    TracksRouteFamily sched (routesOfSchedule sched) := by
  rw [tracksRouteFamily_iff]
  intro u v k
  have hiff : sched.arcUsed u v k = 1 ↔ (u, v) ∈ routeArcs (routesOfSchedule sched k) := by
    refine ⟨fun huv ↦ ?_,
      arcUsed_eq_one_of_mem_routeArcs hunit hbnd hcons hvisit hbin hprop hpos k⟩
    by_cases huv_eq : u = v
    · subst huv_eq
      rw [arcUsed_self_eq_zero hbin hloop u k] at huv
      exact absurd huv zero_ne_one
    · rcases u with _ | i | _
      · have hfst : DepotVertex.startDepot ∈
            (routeArcs (routesOfSchedule sched k)).map Prod.fst := by
          rw [routeArcs_eq_routeArcsFrom, map_fst_routeArcsFrom]
          exact List.mem_cons_self
        exact mem_routeArcs_of_fst_mem hunit hbnd hcons hvisit hbin hprop hpos k
          (hasUnitDepotFlow_iff.mp hunit k).1.le hfst huv
      · have hi : i ∈ routesOfSchedule sched k :=
          mem_routesOfSchedule_of_arcUsed hunit hbnd hcons hvisit hbin hprop hpos k i v huv
        have hfst : DepotVertex.customer i ∈
            (routeArcs (routesOfSchedule sched k)).map Prod.fst := by
          rw [routeArcs_eq_routeArcsFrom, map_fst_routeArcsFrom]
          exact List.mem_cons_of_mem _ (List.mem_map_of_mem hi)
        exact mem_routeArcs_of_fst_mem hunit hbnd hcons hvisit hbin hprop hpos k
          (sum_customer_arcUsed_le_one hvisit hbin i k) hfst huv
      · exact absurd huv (by simp [(hasDepotBoundary_iff.mp hbnd v k).2])
  split_ifs with hmem
  · exact hiff.mpr hmem
  · exact ((isBinaryArcSchedule_iff.mp hbin).1 u v k).1.resolve_right (fun h1 ↦ hmem (hiff.mp h1))

private lemma startTime_lt_of_routeArcsFrom_active {N K : Type*} {net : CVRPTWNetwork N K}
    {μ : N → ℝ} {bigM : ℝ} {sched : RoutingSchedule N K}
    (hprop : PropagatesStartTimes net μ bigM sched)
    (hpos : ∀ (i : N) (v : DepotVertex N), 0 < μ i + net.travelTime (.customer i) v)
    (k : K) :
    ∀ (L : List N) (x : N),
      (∀ e ∈ routeArcsFrom (.customer x) L, sched.arcUsed e.1 e.2 k = 1) →
      ∀ a ∈ L, sched.startTime (.customer x) k < sched.startTime (.customer a) k
  | [], _, _, a, ha => by cases ha
  | y :: rest, x, hact, a, ha => by
      have hxy : sched.arcUsed (.customer x) (.customer y) k = 1 :=
        hact (.customer x, .customer y) (by simp [routeArcsFrom])
      have hstep := startTime_step_of_arcUsed_eq_one hprop hxy
      simp only [nodeMeanDuration_customer] at hstep
      have hlt_xy : sched.startTime (.customer x) k < sched.startTime (.customer y) k := by
        linarith [hpos x (.customer y)]
      rcases List.mem_cons.mp ha with rfl | ha_rest
      · exact hlt_xy
      · have hrest : ∀ e ∈ routeArcsFrom (.customer y) rest, sched.arcUsed e.1 e.2 k = 1 :=
          fun e he ↦ hact e (by simp [routeArcsFrom, he])
        exact hlt_xy.trans
          (startTime_lt_of_routeArcsFrom_active hprop hpos k rest y hrest a ha_rest)

private lemma nodup_of_routeArcsFrom_active {N K : Type*} {net : CVRPTWNetwork N K}
    {μ : N → ℝ} {bigM : ℝ} {sched : RoutingSchedule N K}
    (hprop : PropagatesStartTimes net μ bigM sched)
    (hpos : ∀ (i : N) (v : DepotVertex N), 0 < μ i + net.travelTime (.customer i) v)
    (k : K) :
    ∀ (L : List N) (u : DepotVertex N),
      (∀ e ∈ routeArcsFrom u L, sched.arcUsed e.1 e.2 k = 1) → L.Nodup
  | [], _, _ => List.nodup_nil
  | x :: rest, u, hact => by
      have hrest : ∀ e ∈ routeArcsFrom (.customer x) rest, sched.arcUsed e.1 e.2 k = 1 :=
        fun e he ↦ hact e (by simp [routeArcsFrom, he])
      rw [List.nodup_cons]
      refine ⟨fun hx ↦ lt_irrefl _
        (startTime_lt_of_routeArcsFrom_active hprop hpos k rest x hrest x hx),
        nodup_of_routeArcsFrom_active hprop hpos k rest (.customer x) hrest⟩

/-- Under big-`M` propagation with strictly positive customer increments, every extracted vehicle
route `routesOfSchedule sched k` is duplicate-free. -/
theorem routesOfSchedule_nodup {N K : Type*} [Fintype N] [Fintype K]
    {net : CVRPTWNetwork N K} {μ : N → ℝ} {bigM : ℝ} {sched : RoutingSchedule N K}
    (hunit : HasUnitDepotFlow sched) (hbnd : HasDepotBoundary sched)
    (hcons : ConservesCustomerFlow sched) (hvisit : VisitsEachCustomerOnce sched)
    (hbin : IsBinaryArcSchedule net sched) (hloop : net.graph.IsLoopless)
    (hprop : PropagatesStartTimes net μ bigM sched)
    (hpos : ∀ (i : N) (v : DepotVertex N), 0 < μ i + net.travelTime (.customer i) v) :
    ∀ k : K, (routesOfSchedule sched k).Nodup := by
  classical
  have htrack := tracksRouteFamily_routesOfSchedule
    hunit hbnd hcons hvisit hbin hloop hprop hpos
  intro k
  refine nodup_of_routeArcsFrom_active hprop hpos k (routesOfSchedule sched k) .startDepot
    fun e he ↦ ?_
  rw [← routeArcs_eq_routeArcsFrom] at he
  simp [tracksRouteFamily_iff.mp htrack e.1 e.2 k, he]

/-- The extracted routes `routesOfSchedule sched` form a partition of the customer set `N`: every
customer belongs to `routesOfSchedule sched k` for a unique vehicle `k`. -/
theorem routesOfSchedule_partition {N K : Type*} [Fintype N] [Fintype K]
    {net : CVRPTWNetwork N K} {μ : N → ℝ} {bigM : ℝ} {sched : RoutingSchedule N K}
    (hunit : HasUnitDepotFlow sched) (hbnd : HasDepotBoundary sched)
    (hcons : ConservesCustomerFlow sched) (hvisit : VisitsEachCustomerOnce sched)
    (hbin : IsBinaryArcSchedule net sched) (hloop : net.graph.IsLoopless)
    (hprop : PropagatesStartTimes net μ bigM sched)
    (hpos : ∀ (i : N) (v : DepotVertex N), 0 < μ i + net.travelTime (.customer i) v) :
    ∀ i : N, ∃! k : K, i ∈ routesOfSchedule sched k := by
  classical
  intro i
  have htrack := tracksRouteFamily_routesOfSchedule
    hunit hbnd hcons hvisit hbin hloop hprop hpos
  have hex : ∃ k : K, ∃ v : DepotVertex N, sched.arcUsed (.customer i) v k = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ k : K, ∀ v : DepotVertex N, sched.arcUsed (.customer i) v k = 0 := fun k v ↦
      ((isBinaryArcSchedule_iff.mp hbin).1 (.customer i) v k).1.resolve_right (hnone k v)
    have hsum := visitsEachCustomerOnce_iff.mp hvisit i
    simp [hzero] at hsum
  rcases hex with ⟨k₀, v₀, hkv⟩
  refine ⟨k₀, mem_routesOfSchedule_of_arcUsed hunit hbnd hcons hvisit hbin hprop hpos
    k₀ i v₀ hkv, fun k hk ↦ ?_⟩
  by_contra hne
  have hex_arc : ∀ k' : K, i ∈ routesOfSchedule sched k' →
      ∃ v : DepotVertex N, sched.arcUsed (.customer i) v k' = 1 := by
    intro k' hk'
    have hfst : DepotVertex.customer i ∈
        (routeArcs (routesOfSchedule sched k')).map Prod.fst := by
      rw [routeArcs_eq_routeArcsFrom, map_fst_routeArcsFrom]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem hk')
    rcases List.mem_map.mp hfst with ⟨e, he_mem, he_fst⟩
    have he_eq : (DepotVertex.customer i, e.2) ∈ routeArcs (routesOfSchedule sched k') := by
      rcases e with ⟨e₁, e₂⟩; dsimp only at he_fst; subst he_fst; exact he_mem
    exact ⟨e.2, by simp [tracksRouteFamily_iff.mp htrack (.customer i) e.2 k', he_eq]⟩
  rcases hex_arc k hk with ⟨v₁, hv₁⟩
  rcases hex_arc k₀
    (mem_routesOfSchedule_of_arcUsed hunit hbnd hcons hvisit hbin hprop hpos k₀ i v₀ hkv)
    with ⟨v₂, hv₂⟩
  have hsum_le : (∑ v : DepotVertex N, sched.arcUsed (.customer i) v k) +
      (∑ v : DepotVertex N, sched.arcUsed (.customer i) v k₀) ≤
      ∑ k' : K, ∑ v : DepotVertex N, sched.arcUsed (.customer i) v k' := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun k' : K ↦ ∑ v : DepotVertex N, sched.arcUsed (.customer i) v k') (Finset.mem_univ k)]
    exact add_le_add le_rfl
      (Finset.single_le_sum
        (fun k' _ ↦ Finset.sum_nonneg fun v _ ↦ arcUsed_nonneg hbin (.customer i) v k')
        (Finset.mem_erase.mpr ⟨fun h ↦ hne h.symm, Finset.mem_univ k₀⟩))
  have h1 : (1 : ℝ) ≤ ∑ v : DepotVertex N, sched.arcUsed (.customer i) v k :=
    hv₁ ▸ Finset.single_le_sum
      (fun v _ ↦ arcUsed_nonneg hbin (.customer i) v k) (Finset.mem_univ v₁)
  have h2 : (1 : ℝ) ≤ ∑ v : DepotVertex N, sched.arcUsed (.customer i) v k₀ :=
    hv₂ ▸ Finset.single_le_sum
      (fun v _ ↦ arcUsed_nonneg hbin (.customer i) v k₀) (Finset.mem_univ v₂)
  linarith [visitsEachCustomerOnce_iff.mp hvisit i]

/-- Total arc travel cost of a feasible MIP schedule `sched` equals the fleet sum of
`routeTravelCost` along `routesOfSchedule sched`. -/
theorem totalArcTravelCost_eq_sum_routeTravelCost {N K : Type*} [Fintype N] [Fintype K]
    {net : CVRPTWNetwork N K} {μ : N → ℝ} {bigM : ℝ}
    {sched : RoutingSchedule N K}
    (hunit : HasUnitDepotFlow sched) (hbnd : HasDepotBoundary sched)
    (hcons : ConservesCustomerFlow sched) (hvisit : VisitsEachCustomerOnce sched)
    (hbin : IsBinaryArcSchedule net sched) (hloop : net.graph.IsLoopless)
    (hprop : PropagatesStartTimes net μ bigM sched)
    (hpos : ∀ (i : N) (v : DepotVertex N), 0 < μ i + net.travelTime (.customer i) v) :
    totalArcTravelCost net sched =
      ∑ k : K, routeTravelCost net.travelCost (routesOfSchedule sched k) := by
  classical
  have htrack := tracksRouteFamily_routesOfSchedule
    hunit hbnd hcons hvisit hbin hloop hprop hpos
  have hnd := routesOfSchedule_nodup hunit hbnd hcons hvisit hbin hloop hprop hpos
  rw [totalArcTravelCost_apply]
  simp_rw [tracksRouteFamily_iff.mp htrack]
  exact Finset.sum_congr rfl fun k _ ↦ sum_routeArcs_weight (hnd k) net.travelCost

/-- If a feasible MIP schedule `sched` satisfies `RespectsVehicleCapacity`, then each extracted
route `routesOfSchedule sched k` has total demand at most `net.capacity`. -/
theorem routesOfSchedule_capacity_le {N K : Type*} [Fintype N] [Fintype K]
    {net : CVRPTWNetwork N K} {μ : N → ℝ} {bigM : ℝ} {sched : RoutingSchedule N K}
    (hunit : HasUnitDepotFlow sched) (hbnd : HasDepotBoundary sched)
    (hcons : ConservesCustomerFlow sched) (hvisit : VisitsEachCustomerOnce sched)
    (hbin : IsBinaryArcSchedule net sched) (hloop : net.graph.IsLoopless)
    (hprop : PropagatesStartTimes net μ bigM sched)
    (hpos : ∀ (i : N) (v : DepotVertex N), 0 < μ i + net.travelTime (.customer i) v)
    (hcap : RespectsVehicleCapacity net sched) :
    ∀ k : K, ((routesOfSchedule sched k).map net.demand).sum ≤ net.capacity := by
  classical
  intro k
  have htrack := tracksRouteFamily_routesOfSchedule
    hunit hbnd hcons hvisit hbin hloop hprop hpos
  have hnd := routesOfSchedule_nodup hunit hbnd hcons hvisit hbin hloop hprop hpos k
  have h1 : (∑ i : N, net.demand i * ∑ v : DepotVertex N, sched.arcUsed (.customer i) v k) =
      ∑ i : N, if i ∈ routesOfSchedule sched k then net.demand i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc : (∑ v : DepotVertex N, sched.arcUsed (.customer i) v k) =
        ∑ v : DepotVertex N,
          if (.customer i, v) ∈ routeArcs (routesOfSchedule sched k) then 1 else 0 :=
      Finset.sum_congr rfl fun v _ ↦ tracksRouteFamily_iff.mp htrack (.customer i) v k
    rw [hc.trans (sum_routeArcs_customer_left hnd i)]
    split_ifs <;> ring
  have h2 : (∑ i : N, if i ∈ routesOfSchedule sched k then net.demand i else 0) =
      ((routesOfSchedule sched k).map net.demand).sum := by
    rw [← List.sum_toFinset net.demand hnd,
      ← Finset.sum_subset (Finset.subset_univ (routesOfSchedule sched k).toFinset)]
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [List.mem_toFinset.mp hi]
    · intro i _ hi; simp [List.mem_toFinset.not.mp hi]
  rw [← h2, ← h1]
  exact respectsVehicleCapacity_iff.mp hcap k

/-- Reconstructing `scheduleOfRoutes` from the extracted routes `routesOfSchedule sched` recovers
the exact arc incidence tensor `sched.arcUsed`. -/
theorem scheduleOfRoutes_arcUsed_routesOfSchedule {N K : Type*} [Fintype N] [Fintype K]
    [DecidableEq N] {net : CVRPTWNetwork N K} {μ : N → ℝ} {bigM : ℝ}
    {sched : RoutingSchedule N K}
    (hunit : HasUnitDepotFlow sched) (hbnd : HasDepotBoundary sched)
    (hcons : ConservesCustomerFlow sched) (hvisit : VisitsEachCustomerOnce sched)
    (hbin : IsBinaryArcSchedule net sched) (hloop : net.graph.IsLoopless)
    (hprop : PropagatesStartTimes net μ bigM sched)
    (hpos : ∀ (i : N) (v : DepotVertex N), 0 < μ i + net.travelTime (.customer i) v) :
    (scheduleOfRoutes net μ (routesOfSchedule sched)
      (fun k ↦ sched.startTime .startDepot k)).arcUsed = sched.arcUsed := by
  have htrack := tracksRouteFamily_routesOfSchedule
    hunit hbnd hcons hvisit hbin hloop hprop hpos
  ext u v k
  rw [scheduleOfRoutes_arcUsed, ← tracksRouteFamily_iff.mp htrack u v k]

end Papers.arxiv_2601_07514
