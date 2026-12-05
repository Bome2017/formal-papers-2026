module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart van Rossum, Rui Chen, and Andrea Lodi,
   "Enforcing TSP-Optimality in Fair Vehicle Routing by Cutting Planes", arXiv:2604.23748 (v1),
   https://arxiv.org/abs/2604.23748v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23748.Formulation

import Mathlib.Tactic.Linarith

/-!
# TSP-Optimality Cuts, BFS Separation, and Primal Heuristic Pool

Formalization of Sections 4.1, 4.2, and 4.4 of Bart van Rossum, Rui Chen, and Andrea Lodi,
*Enforcing TSP-Optimality in Fair Vehicle Routing by Cutting Planes* (`arXiv:2604.23748v1`):

1. **Arc indicators, arc flows, and arc-set flows** (`arcInd`, `arcFlow`, `arcSetFlow`,
   `arcFlow_solIndicator`, `arcFlow_solIndicator_eq_one_iff`):
   directed arc usage indicators along routes, induced arc flows `x_a = ∑_r 1_{a ∈ r} x_r`,
   arc-set flows `x(A) = ∑_{a ∈ A} x_a`, and binary evaluation on customer-partitioning route sets.
2. **Customer degree and flow conservation identities** (`sum_arcFlow_out_customer_eq_one`,
   `sum_arcFlow_in_customer_eq_one`, `arcSetFlow_le_one_of_common_fst`,
   `arcSetFlow_le_one_of_common_snd`, `arcFlow_le_one_of_fst_mem_customers`,
   `arcFlow_le_one_of_snd_mem_customers`, `existsUnique_arcFlow_out_eq_one`,
   `existsUnique_arcFlow_in_eq_one`):
   unit in-degree and out-degree at every customer node under `(1b)`, upper bounds on common-tail
   and common-head arc sets, and unique active incident arcs for binary assignments.
3. **TSP-optimality cuts `\eqref{eq:tsp_cut}`** (`pathArcSet`, `IsTSPCutSatisfied`,
   `tsp_cut_valid_of_isFVRPTSPSolution`, `tsp_cut_valid_of_isTSPMILPFeasible`,
   `isTSPMILPFeasible_iff_forall_tspCut`):
   validity of `∑_{a ∈ A(P)} x_a ≤ |A(P)| - 1` for every TSP-violating path `P` whose interior
   avoids the depot `\eqref{aspt:depot}`, and exact characterization of `IsTSPMILPFeasible` among
   MILP-feasible points via all TSP-optimality cuts.
4. **Breadth-first search (BFS) separation and pruning** (`cutViolationDeficit`,
   `cutViolationDeficit_append_singleton_le`, `not_isTSPViolatingPath_of_length_le_two`,
   `violates_tsp_cut_and_violating_iff_heldKarp`):
   non-increasing violation deficit `x(A(P)) - |A(P)|` under single-vertex path extensions when
   `x_a ≤ 1` (justifying BFS pruning whenever `x(A(P)) ≤ |A(P)| - 1`), absence of TSP-violating
   paths of length at most `2`, and exact Held–Karp separation test for candidate paths of length
   at least `3`.
5. **Restricted master primal heuristic pool** (`tspOptimalPool`,
   `isTSPMILPFeasible_of_support_subset_tspOptimalPool`):
   converting all columns in the restricted master pool to their TSP-optimal counterparts before
   invoking the restricted master heuristic guarantees F-CVRP-TSP feasibility of any integral
   solution supported on the converted pool.

## Main declarations

- `Papers.arxiv_2604_23748.arcInd`, `Papers.arxiv_2604_23748.arcFlow`,
  `Papers.arxiv_2604_23748.arcSetFlow`, `Papers.arxiv_2604_23748.arcFlow_solIndicator`,
  `Papers.arxiv_2604_23748.arcFlow_solIndicator_eq_one_iff`
- `Papers.arxiv_2604_23748.sum_arcFlow_out_customer_eq_one`,
  `Papers.arxiv_2604_23748.sum_arcFlow_in_customer_eq_one`,
  `Papers.arxiv_2604_23748.arcSetFlow_le_one_of_common_fst`,
  `Papers.arxiv_2604_23748.arcSetFlow_le_one_of_common_snd`,
  `Papers.arxiv_2604_23748.arcFlow_le_one_of_fst_mem_customers`,
  `Papers.arxiv_2604_23748.arcFlow_le_one_of_snd_mem_customers`,
  `Papers.arxiv_2604_23748.existsUnique_arcFlow_out_eq_one`,
  `Papers.arxiv_2604_23748.existsUnique_arcFlow_in_eq_one`
- `Papers.arxiv_2604_23748.pathArcSet`, `Papers.arxiv_2604_23748.IsTSPCutSatisfied`,
  `Papers.arxiv_2604_23748.tsp_cut_valid_of_isFVRPTSPSolution`,
  `Papers.arxiv_2604_23748.tsp_cut_valid_of_isTSPMILPFeasible`,
  `Papers.arxiv_2604_23748.isTSPMILPFeasible_iff_forall_tspCut`
- `Papers.arxiv_2604_23748.cutViolationDeficit`,
  `Papers.arxiv_2604_23748.cutViolationDeficit_append_singleton_le`,
  `Papers.arxiv_2604_23748.not_isTSPViolatingPath_of_length_le_two`,
  `Papers.arxiv_2604_23748.violates_tsp_cut_and_violating_iff_heldKarp`
- `Papers.arxiv_2604_23748.tspOptimalPool`,
  `Papers.arxiv_2604_23748.isTSPMILPFeasible_of_support_subset_tspOptimalPool`

## Source correspondence

- `main.tex` (`\label{subsec:cuts}`, `\eqref{eq:tsp_cut}`):
  `arcInd`, `arcFlow`, `arcSetFlow`, `pathArcSet`, `IsTSPCutSatisfied`,
  `tsp_cut_valid_of_isFVRPTSPSolution`, `tsp_cut_valid_of_isTSPMILPFeasible`,
  `isTSPMILPFeasible_iff_forall_tspCut`.
- `main.tex`:
  `cutViolationDeficit`, `cutViolationDeficit_append_singleton_le`,
  `not_isTSPViolatingPath_of_length_le_two`, `violates_tsp_cut_and_violating_iff_heldKarp`.
- `main.tex`:
  `tspOptimalPool`, `isTSPMILPFeasible_of_support_subset_tspOptimalPool`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Optimization

namespace Papers.arxiv_2604_23748

section ArcFlows
variable {V : Type*}

/-- Binary arc traversal indicator equal to `1` iff directed arc `a` is traversed by route `r`. -/
def arcInd [DecidableEq V] (I : CVRPInstance V) (r : Route V) (a : V × V) : ℝ :=
  if a ∈ r.arcs I then 1 else 0

lemma arcInd_def [DecidableEq V] (I : CVRPInstance V) (r : Route V) (a : V × V) :
    arcInd I r a = if a ∈ r.arcs I then 1 else 0 := rfl

@[simp] theorem arcInd_eq_one_iff [DecidableEq V] {I : CVRPInstance V} {r : Route V}
    {a : V × V} :
    arcInd I r a = 1 ↔ a ∈ r.arcs I := by
  rw [arcInd_def]; split_ifs with h <;> simp [h]

@[simp] theorem arcInd_eq_zero_iff [DecidableEq V] {I : CVRPInstance V} {r : Route V}
    {a : V × V} :
    arcInd I r a = 0 ↔ a ∉ r.arcs I := by
  rw [arcInd_def]; split_ifs with h <;> simp [h]

theorem arcInd_nonneg [DecidableEq V] (I : CVRPInstance V) (r : Route V) (a : V × V) :
    0 ≤ arcInd I r a := by
  rw [arcInd_def]; split_ifs <;> norm_num

theorem arcInd_le_one [DecidableEq V] (I : CVRPInstance V) (r : Route V) (a : V × V) :
    arcInd I r a ≤ 1 := by
  rw [arcInd_def]; split_ifs <;> norm_num

/-- Total induced flow `x_a = ∑_{r : a ∈ r} x_r` over directed arc `a`. -/
noncomputable def arcFlow [Fintype V] [DecidableEq V] (I : CVRPInstance V)
    (x : FeasibleRoute I → ℝ) (a : V × V) : ℝ :=
  ∑ r : FeasibleRoute I, arcInd I r.1 a * x r

lemma arcFlow_def [Fintype V] [DecidableEq V] (I : CVRPInstance V) (x : FeasibleRoute I → ℝ)
    (a : V × V) :
    arcFlow I x a = ∑ r : FeasibleRoute I, arcInd I r.1 a * x r := rfl

theorem arcFlow_nonneg [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {x : FeasibleRoute I → ℝ} (hx : ∀ r, 0 ≤ x r) (a : V × V) :
    0 ≤ arcFlow I x a := by
  rw [arcFlow_def]
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (arcInd_nonneg I r.1 a) (hx r)

/-- Total induced flow `x(A) = ∑_{a ∈ A} x_a` across a finite arc set `A`. -/
noncomputable def arcSetFlow [Fintype V] [DecidableEq V] (I : CVRPInstance V)
    (x : FeasibleRoute I → ℝ) (A : Finset (V × V)) : ℝ :=
  ∑ a ∈ A, arcFlow I x a

lemma arcSetFlow_def [Fintype V] [DecidableEq V] (I : CVRPInstance V) (x : FeasibleRoute I → ℝ)
    (A : Finset (V × V)) :
    arcSetFlow I x A = ∑ a ∈ A, arcFlow I x a := rfl

theorem arcSetFlow_nonneg [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {x : FeasibleRoute I → ℝ} (hx : ∀ r, 0 ≤ x r) (A : Finset (V × V)) :
    0 ≤ arcSetFlow I x A :=
  Finset.sum_nonneg fun a _ ↦ arcFlow_nonneg hx a

/-- On a binary route indicator `solIndicator S`, `arcFlow` counts how many routes in `S` traverse
arc `a`. -/
theorem arcFlow_solIndicator [Fintype V] [DecidableEq V] (I : CVRPInstance V)
    (S : Finset (FeasibleRoute I)) (a : V × V) :
    arcFlow I (solIndicator S) a = (((S.filter fun r ↦ a ∈ r.1.arcs I).card : ℝ)) := by
  rw [arcFlow_def, sum_mul_solIndicator, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [arcInd_def]
  split_ifs <;> simp

private lemma mem_customers_of_mem_vertices_of_ne_depot {I : CVRPInstance V} {r : Route V}
    {v : V} (hv : v ∈ r.vertices I) (hdep : v ≠ I.depot) : v ∈ r.customers := by
  rw [r.vertices_def] at hv
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
  rcases hv with h0 | hc | h0
  · exact absurd h0 hdep
  · exact hc
  · exact absurd h0 hdep

private lemma mem_customers_of_mem_arcs_of_ne_depot [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {r : Route V} (hr : r.IsFeasibleRoute I) {a : V × V}
    (ha : a ∈ r.arcs I) (hne : a.1 ≠ I.depot ∨ a.2 ≠ I.depot) :
    ∃ c ∈ I.customers, c ∈ r.customers ∧ (c = a.1 ∨ c = a.2) := by
  rcases hne with h1 | h2
  · have hc1 := mem_customers_of_mem_vertices_of_ne_depot
      (fst_mem_of_mem_pathArcs (r.arcs_def I ▸ ha)) h1
    exact ⟨a.1, hr.mem_customers hc1, hc1, Or.inl rfl⟩
  · have hc2 := mem_customers_of_mem_vertices_of_ne_depot
      (snd_mem_of_mem_pathArcs (r.arcs_def I ▸ ha)) h2
    exact ⟨a.2, hr.mem_customers hc2, hc2, Or.inr rfl⟩

private lemma card_filter_arcs_le_one_of_partition [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {S : Finset (FeasibleRoute I)}
    (hpart : ∀ i ∈ I.customers, ∃! r ∈ S, i ∈ r.1.customers)
    {a : V × V} (ha : a.1 ≠ I.depot ∨ a.2 ≠ I.depot) :
    (S.filter fun r ↦ a ∈ r.1.arcs I).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ ?_
  rw [Finset.mem_filter] at hr₁ hr₂
  obtain ⟨c, hcI, hcr₁, hca⟩ := mem_customers_of_mem_arcs_of_ne_depot r₁.2 hr₁.2 ha
  have hc_dep : c ≠ I.depot := (CVRPInstance.mem_customers_iff).mp hcI
  have hcr₂ : c ∈ r₂.1.customers := by
    rcases hca with hca1 | hca2
    · rw [hca1] at hc_dep ⊢
      exact mem_customers_of_mem_vertices_of_ne_depot
        (fst_mem_of_mem_pathArcs (r₂.1.arcs_def I ▸ hr₂.2)) hc_dep
    · rw [hca2] at hc_dep ⊢
      exact mem_customers_of_mem_vertices_of_ne_depot
        (snd_mem_of_mem_pathArcs (r₂.1.arcs_def I ▸ hr₂.2)) hc_dep
  obtain ⟨r₀, _, hr₀uniq⟩ := hpart c hcI
  exact (hr₀uniq r₁ ⟨hr₁.1, hcr₁⟩).trans (hr₀uniq r₂ ⟨hr₂.1, hcr₂⟩).symm

/-- For any customer-partitioning route set `S` and non-depot-loop arc `a`, `arcFlow I
(solIndicator S) a` equals `1` iff some route in `S` traverses `a`. -/
theorem arcFlow_solIndicator_eq_one_iff [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {S : Finset (FeasibleRoute I)}
    (hpart : ∀ i ∈ I.customers, ∃! r ∈ S, i ∈ r.1.customers)
    {a : V × V} (ha : a.1 ≠ I.depot ∨ a.2 ≠ I.depot) :
    arcFlow I (solIndicator S) a = 1 ↔ ∃ r ∈ S, a ∈ r.1.arcs I := by
  rw [arcFlow_solIndicator]
  have hle := card_filter_arcs_le_one_of_partition hpart ha
  constructor
  · intro h1
    have hcard : (S.filter fun r ↦ a ∈ r.1.arcs I).card = 1 :=
      Nat.cast_injective (h1.trans Nat.cast_one.symm)
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (hcard ▸ Nat.zero_lt_one)
    exact ⟨r, (Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2⟩
  · rintro ⟨r, hrS, hra⟩
    have hpos : 1 ≤ (S.filter fun r ↦ a ∈ r.1.arcs I).card :=
      Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hrS, hra⟩⟩
    simp [le_antisymm hle hpos]

/-- `arcFlow I (solIndicator S) a` equals `0` iff no route in `S` traverses `a`. -/
theorem arcFlow_solIndicator_eq_zero_iff [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {S : Finset (FeasibleRoute I)} {a : V × V} :
    arcFlow I (solIndicator S) a = 0 ↔ ¬ ∃ r ∈ S, a ∈ r.1.arcs I := by
  rw [arcFlow_solIndicator]
  constructor
  · intro h0 hex
    have hcard0 : (S.filter fun r ↦ a ∈ r.1.arcs I).card = 0 :=
      Nat.cast_injective (h0.trans Nat.cast_zero.symm)
    obtain ⟨r, hrS, hra⟩ := hex
    have hpos : 0 < (S.filter fun r ↦ a ∈ r.1.arcs I).card :=
      Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hrS, hra⟩⟩
    omega
  · intro hno
    have hemp : S.filter (fun r ↦ a ∈ r.1.arcs I) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun hrS hra ↦ hno ⟨r, hrS, hra⟩
    simp [hemp]

end ArcFlows

section DegreeAndFlowConservation
variable {V : Type*}

/-- Every customer visited by a feasible route `r` has a unique outgoing arc `(v, w)` in `r`. -/
theorem Route.IsFeasibleRoute.existsUnique_out_arc {I : CVRPInstance V} {r : Route V}
    (hr : r.IsFeasibleRoute I) {v : V} (hv : v ∈ r.customers) :
    ∃! w : V, (v, w) ∈ r.arcs I := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have hlen : (r.vertices I).length = r.customers.length + 2 := r.length_vertices_eq I
  have hj1 : j + 1 < (r.vertices I).length := by omega
  have hj2 : j + 2 < (r.vertices I).length := by omega
  have hLj1 : (r.vertices I)[j + 1]'hj1 = r.customers[j] := by
    simp [Route.vertices_def, List.getElem_append_left hj]
  refine ⟨(r.vertices I)[j + 2]'hj2, ?_, ?_⟩
  · dsimp only
    rw [Route.arcs_def, mem_pathArcs_iff_exists]
    exact ⟨j + 1, hj2, hLj1, rfl⟩
  · intro w hw
    rw [Route.arcs_def, mem_pathArcs_iff_exists] at hw
    obtain ⟨i, hi, hi1, hi2⟩ := hw
    have hidl : i < (r.vertices I).dropLast.length := by rw [List.length_dropLast]; omega
    have hjdl : j + 1 < (r.vertices I).dropLast.length := by rw [List.length_dropLast]; omega
    have hdl_eq : (r.vertices I).dropLast[i]'hidl = (r.vertices I).dropLast[j + 1]'hjdl := by
      simp only [List.getElem_dropLast]
      exact hi1.trans hLj1.symm
    have hidx : (⟨i, hidl⟩ : Fin (r.vertices I).dropLast.length) = ⟨j + 1, hjdl⟩ :=
      (List.nodup_iff_injective_getElem.mp hr.vertices_dropLast_nodup) hdl_eq
    have hi_eq : i = j + 1 := Fin.mk.inj hidx
    subst hi_eq
    exact hi2.symm

/-- Every customer visited by a feasible route `r` has a unique incoming arc `(u, v)` in `r`. -/
theorem Route.IsFeasibleRoute.existsUnique_in_arc {I : CVRPInstance V} {r : Route V}
    (hr : r.IsFeasibleRoute I) {v : V} (hv : v ∈ r.customers) :
    ∃! u : V, (u, v) ∈ r.arcs I := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have hlen : (r.vertices I).length = r.customers.length + 2 := r.length_vertices_eq I
  have hj1 : j + 1 < (r.vertices I).length := by omega
  have hLj1 : (r.vertices I)[j + 1]'hj1 = r.customers[j] := by
    simp [Route.vertices_def, List.getElem_append_left hj]
  refine ⟨(r.vertices I)[j]'(by omega), ?_, ?_⟩
  · dsimp only
    rw [Route.arcs_def, mem_pathArcs_iff_exists]
    exact ⟨j, hj1, rfl, hLj1⟩
  · intro u hu
    rw [Route.arcs_def, mem_pathArcs_iff_exists] at hu
    obtain ⟨i, hi, hi1, hi2⟩ := hu
    have hitl : i < (r.vertices I).tail.length := by rw [List.length_tail]; omega
    have hjtl : j < (r.vertices I).tail.length := by rw [List.length_tail]; omega
    have htl_eq : (r.vertices I).tail[i]'hitl = (r.vertices I).tail[j]'hjtl := by
      rw [List.getElem_tail, List.getElem_tail]
      exact hi2.trans hLj1.symm
    have hidx : (⟨i, hitl⟩ : Fin (r.vertices I).tail.length) = ⟨j, hjtl⟩ :=
      (List.nodup_iff_injective_getElem.mp hr.vertices_tail_nodup) htl_eq
    have hi_eq : i = j := Fin.mk.inj hidx
    subst hi_eq
    exact hi1.symm

/-- A feasible route `r` has no outgoing arcs from a non-depot vertex `v ∉ r.customers`. -/
theorem Route.IsFeasibleRoute.notMem_arcs_out_of_notMem {I : CVRPInstance V} {r : Route V}
    (_ : r.IsFeasibleRoute I) {v : V} (hv_dep : v ≠ I.depot) (hv : v ∉ r.customers) (w : V) :
    (v, w) ∉ r.arcs I := fun ha ↦
  hv (mem_customers_of_mem_vertices_of_ne_depot
    (fst_mem_of_mem_pathArcs (r.arcs_def I ▸ ha)) hv_dep)

/-- A feasible route `r` has no incoming arcs into a non-depot vertex `v ∉ r.customers`. -/
theorem Route.IsFeasibleRoute.notMem_arcs_in_of_notMem {I : CVRPInstance V} {r : Route V}
    (_ : r.IsFeasibleRoute I) {v : V} (hv_dep : v ≠ I.depot) (hv : v ∉ r.customers) (u : V) :
    (u, v) ∉ r.arcs I := fun ha ↦
  hv (mem_customers_of_mem_vertices_of_ne_depot
    (snd_mem_of_mem_pathArcs (r.arcs_def I ▸ ha)) hv_dep)

/-- Total outgoing arc indicator at customer `v ∈ I.customers` on feasible route `r` equals
`r.customerInd v`. -/
theorem Route.IsFeasibleRoute.sum_arcInd_out_eq_customerInd [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {r : Route V} (hr : r.IsFeasibleRoute I) {v : V}
    (hv : v ∈ I.customers) :
    ∑ w : V, arcInd I r (v, w) = r.customerInd v := by
  by_cases hmem : v ∈ r.customers
  · obtain ⟨w₀, hw₀, hw₀uniq⟩ := hr.existsUnique_out_arc hmem
    have hzero : ∀ w ∈ (Finset.univ : Finset V), w ≠ w₀ → arcInd I r (v, w) = 0 :=
      fun w _ hne ↦ arcInd_eq_zero_iff.mpr fun ha ↦ hne (hw₀uniq w ha)
    rw [Finset.sum_eq_single w₀ hzero (fun hnot ↦ (hnot (Finset.mem_univ w₀)).elim),
      arcInd_eq_one_iff.mpr hw₀, Route.customerInd_eq_one_iff.mpr hmem]
  · have hv_dep : v ≠ I.depot := (CVRPInstance.mem_customers_iff).mp hv
    have hsum0 : ∑ w : V, arcInd I r (v, w) = 0 := Finset.sum_eq_zero fun w _ ↦
      arcInd_eq_zero_iff.mpr (hr.notMem_arcs_out_of_notMem hv_dep hmem w)
    rw [hsum0, Route.customerInd_eq_zero_iff.mpr hmem]

/-- Total incoming arc indicator at customer `v ∈ I.customers` on feasible route `r` equals
`r.customerInd v`. -/
theorem Route.IsFeasibleRoute.sum_arcInd_in_eq_customerInd [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {r : Route V} (hr : r.IsFeasibleRoute I) {v : V}
    (hv : v ∈ I.customers) :
    ∑ u : V, arcInd I r (u, v) = r.customerInd v := by
  by_cases hmem : v ∈ r.customers
  · obtain ⟨u₀, hu₀, hu₀uniq⟩ := hr.existsUnique_in_arc hmem
    have hzero : ∀ u ∈ (Finset.univ : Finset V), u ≠ u₀ → arcInd I r (u, v) = 0 :=
      fun u _ hne ↦ arcInd_eq_zero_iff.mpr fun ha ↦ hne (hu₀uniq u ha)
    rw [Finset.sum_eq_single u₀ hzero (fun hnot ↦ (hnot (Finset.mem_univ u₀)).elim),
      arcInd_eq_one_iff.mpr hu₀, Route.customerInd_eq_one_iff.mpr hmem]
  · have hv_dep : v ≠ I.depot := (CVRPInstance.mem_customers_iff).mp hv
    have hsum0 : ∑ u : V, arcInd I r (u, v) = 0 := Finset.sum_eq_zero fun u _ ↦
      arcInd_eq_zero_iff.mpr (hr.notMem_arcs_in_of_notMem hv_dep hmem u)
    rw [hsum0, Route.customerInd_eq_zero_iff.mpr hmem]

/-- Customer out-degree conservation: any route assignment `x` satisfying the customer-partitioning
equations has total outgoing flow `∑_w x_{(v, w)} = 1` at every customer `v ∈ I.customers`. -/
theorem sum_arcFlow_out_customer_eq_one [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {x : FeasibleRoute I → ℝ}
    (hx : ∀ i ∈ I.customers, ∑ r : FeasibleRoute I, r.1.customerInd i * x r = 1)
    {v : V} (hv : v ∈ I.customers) :
    ∑ w : V, arcFlow I x (v, w) = 1 := by
  simp only [arcFlow_def]
  rw [Finset.sum_comm]
  have hterm : ∀ r : FeasibleRoute I,
      ∑ w : V, arcInd I r.1 (v, w) * x r = r.1.customerInd v * x r := fun r ↦ by
    rw [← Finset.sum_mul, r.2.sum_arcInd_out_eq_customerInd hv]
  simp_rw [hterm]
  exact hx v hv

/-- Customer in-degree conservation: any route assignment `x` satisfying the customer-partitioning
equations has total incoming flow `∑_u x_{(u, v)} = 1` at every customer `v ∈ I.customers`. -/
theorem sum_arcFlow_in_customer_eq_one [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {x : FeasibleRoute I → ℝ}
    (hx : ∀ i ∈ I.customers, ∑ r : FeasibleRoute I, r.1.customerInd i * x r = 1)
    {v : V} (hv : v ∈ I.customers) :
    ∑ u : V, arcFlow I x (u, v) = 1 := by
  simp only [arcFlow_def]
  rw [Finset.sum_comm]
  have hterm : ∀ r : FeasibleRoute I,
      ∑ u : V, arcInd I r.1 (u, v) * x r = r.1.customerInd v * x r := fun r ↦ by
    rw [← Finset.sum_mul, r.2.sum_arcInd_in_eq_customerInd hv]
  simp_rw [hterm]
  exact hx v hv

/-- Any set of arcs sharing a common customer tail `v ∈ I.customers` has total flow at most `1`
under any nonnegative assignment satisfying the customer-partitioning equations. -/
theorem arcSetFlow_le_one_of_common_fst [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {x : FeasibleRoute I → ℝ} (hx_nn : ∀ r, 0 ≤ x r)
    (hx : ∀ i ∈ I.customers, ∑ r : FeasibleRoute I, r.1.customerInd i * x r = 1)
    {v : V} (hv : v ∈ I.customers) {A : Finset (V × V)} (hA : ∀ a ∈ A, a.1 = v) :
    arcSetFlow I x A ≤ 1 := by
  rw [arcSetFlow_def]
  have hinj : Set.InjOn (Prod.snd : V × V → V) (A : Set (V × V)) := fun a₁ ha₁ a₂ ha₂ heq ↦
    Prod.ext ((hA a₁ ha₁).trans (hA a₂ ha₂).symm) heq
  have hsum_img : ∑ a ∈ A, arcFlow I x a = ∑ w ∈ A.image Prod.snd, arcFlow I x (v, w) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun a ha ↦ by rw [← hA a ha]
  rw [hsum_img, ← sum_arcFlow_out_customer_eq_one hx hv]
  exact Finset.sum_le_univ_sum_of_nonneg fun w ↦ arcFlow_nonneg hx_nn (v, w)

/-- Any set of arcs sharing a common customer head `v ∈ I.customers` has total flow at most `1`
under any nonnegative assignment satisfying the customer-partitioning equations. -/
theorem arcSetFlow_le_one_of_common_snd [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {x : FeasibleRoute I → ℝ} (hx_nn : ∀ r, 0 ≤ x r)
    (hx : ∀ i ∈ I.customers, ∑ r : FeasibleRoute I, r.1.customerInd i * x r = 1)
    {v : V} (hv : v ∈ I.customers) {A : Finset (V × V)} (hA : ∀ a ∈ A, a.2 = v) :
    arcSetFlow I x A ≤ 1 := by
  rw [arcSetFlow_def]
  have hinj : Set.InjOn (Prod.fst : V × V → V) (A : Set (V × V)) := fun a₁ ha₁ a₂ ha₂ heq ↦
    Prod.ext heq ((hA a₁ ha₁).trans (hA a₂ ha₂).symm)
  have hsum_img : ∑ a ∈ A, arcFlow I x a = ∑ u ∈ A.image Prod.fst, arcFlow I x (u, v) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun a ha ↦ by rw [← hA a ha]
  rw [hsum_img, ← sum_arcFlow_in_customer_eq_one hx hv]
  exact Finset.sum_le_univ_sum_of_nonneg fun u ↦ arcFlow_nonneg hx_nn (u, v)

/-- Every arc leaving a customer node has flow at most `1` under any nonnegative assignment
satisfying the customer-partitioning equations. -/
theorem arcFlow_le_one_of_fst_mem_customers [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {x : FeasibleRoute I → ℝ} (hx_nn : ∀ r, 0 ≤ x r)
    (hx : ∀ i ∈ I.customers, ∑ r : FeasibleRoute I, r.1.customerInd i * x r = 1)
    {a : V × V} (ha : a.1 ∈ I.customers) :
    arcFlow I x a ≤ 1 := by
  simpa [arcSetFlow_def] using
    arcSetFlow_le_one_of_common_fst hx_nn hx ha (A := {a}) (by simp)

/-- Every arc entering a customer node has flow at most `1` under any nonnegative assignment
satisfying the customer-partitioning equations. -/
theorem arcFlow_le_one_of_snd_mem_customers [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {x : FeasibleRoute I → ℝ} (hx_nn : ∀ r, 0 ≤ x r)
    (hx : ∀ i ∈ I.customers, ∑ r : FeasibleRoute I, r.1.customerInd i * x r = 1)
    {a : V × V} (ha : a.2 ∈ I.customers) :
    arcFlow I x a ≤ 1 := by
  simpa [arcSetFlow_def] using
    arcSetFlow_le_one_of_common_snd hx_nn hx ha (A := {a}) (by simp)

private lemma existsUnique_route_of_binary_partition [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {x : FeasibleRoute I → ℝ} (hx_bin : ∀ r, IsBinary (x r))
    (hx_part : ∀ i ∈ I.customers, ∑ r : FeasibleRoute I, r.1.customerInd i * x r = 1)
    {i : V} (hi : i ∈ I.customers) :
    ∃! r ∈ selectedRoutes x, i ∈ r.1.customers := by
  have hsum : ∑ r ∈ selectedRoutes x, r.1.customerInd i = ((1 : ℕ) : ℝ) := by
    rw [← sum_mul_binary_eq_sum_selected hx_bin (fun r ↦ r.1.customerInd i), Nat.cast_one]
    exact hx_part i hi
  have hcard_eq : ∑ r ∈ selectedRoutes x, r.1.customerInd i =
      (((selectedRoutes x).filter (fun r ↦ i ∈ r.1.customers)).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Route.customerInd_def]
    split_ifs <;> simp
  have hcard1 : ((selectedRoutes x).filter (fun r ↦ i ∈ r.1.customers)).card = 1 :=
    Nat.cast_injective (hcard_eq.symm.trans hsum)
  obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hcard1
  refine ⟨r₀, ?_, ?_⟩
  · have hmem : r₀ ∈ (selectedRoutes x).filter (fun r ↦ i ∈ r.1.customers) := by
      rw [hr₀]; exact Finset.mem_singleton_self r₀
    simpa [Finset.mem_filter] using hmem
  · intro r hr
    have hmem : r ∈ (selectedRoutes x).filter (fun r ↦ i ∈ r.1.customers) :=
      Finset.mem_filter.mpr hr
    rw [hr₀, Finset.mem_singleton] at hmem
    exact hmem

/-- Every customer `v ∈ I.customers` has a unique active outgoing arc `(v, w)` with flow `1` in
any binary assignment satisfying the customer-partitioning equations. -/
theorem existsUnique_arcFlow_out_eq_one [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {x : FeasibleRoute I → ℝ} (hx_bin : ∀ r, IsBinary (x r))
    (hx_part : ∀ i ∈ I.customers, ∑ r : FeasibleRoute I, r.1.customerInd i * x r = 1)
    {v : V} (hv : v ∈ I.customers) :
    ∃! w : V, arcFlow I x (v, w) = 1 := by
  have hpart : ∀ i ∈ I.customers, ∃! r ∈ selectedRoutes x, i ∈ r.1.customers :=
    fun i hi ↦ existsUnique_route_of_binary_partition hx_bin hx_part hi
  have hx_eq : x = solIndicator (selectedRoutes x) := (solIndicator_selectedRoutes hx_bin).symm
  obtain ⟨r₀, ⟨hr₀S, hvr₀⟩, _⟩ := hpart v hv
  obtain ⟨w₀, hw₀, _⟩ := r₀.2.existsUnique_out_arc hvr₀
  have hv_dep : (v, w₀).1 ≠ I.depot ∨ (v, w₀).2 ≠ I.depot :=
    Or.inl ((CVRPInstance.mem_customers_iff).mp hv)
  refine ⟨w₀, ?_, ?_⟩
  · beta_reduce
    rw [hx_eq, arcFlow_solIndicator_eq_one_iff hpart hv_dep]
    exact ⟨r₀, hr₀S, hw₀⟩
  · intro w hw
    have hv_dep' : (v, w).1 ≠ I.depot ∨ (v, w).2 ≠ I.depot :=
      Or.inl ((CVRPInstance.mem_customers_iff).mp hv)
    rw [hx_eq, arcFlow_solIndicator_eq_one_iff hpart hv_dep'] at hw
    obtain ⟨r, hrS, hvw⟩ := hw
    have hvr := mem_customers_of_mem_vertices_of_ne_depot
      (fst_mem_of_mem_pathArcs (r.1.arcs_def I ▸ hvw)) ((CVRPInstance.mem_customers_iff).mp hv)
    obtain ⟨r₁, _, hr₁uniq⟩ := hpart v hv
    have hr_eq : r = r₀ := (hr₁uniq r ⟨hrS, hvr⟩).trans (hr₁uniq r₀ ⟨hr₀S, hvr₀⟩).symm
    subst hr_eq
    obtain ⟨w₁, _, hw₁uniq⟩ := r.2.existsUnique_out_arc hvr
    exact (hw₁uniq w hvw).trans (hw₁uniq w₀ hw₀).symm

/-- Every customer `v ∈ I.customers` has a unique active incoming arc `(u, v)` with flow `1` in
any binary assignment satisfying the customer-partitioning equations. -/
theorem existsUnique_arcFlow_in_eq_one [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {x : FeasibleRoute I → ℝ} (hx_bin : ∀ r, IsBinary (x r))
    (hx_part : ∀ i ∈ I.customers, ∑ r : FeasibleRoute I, r.1.customerInd i * x r = 1)
    {v : V} (hv : v ∈ I.customers) :
    ∃! u : V, arcFlow I x (u, v) = 1 := by
  have hpart : ∀ i ∈ I.customers, ∃! r ∈ selectedRoutes x, i ∈ r.1.customers :=
    fun i hi ↦ existsUnique_route_of_binary_partition hx_bin hx_part hi
  have hx_eq : x = solIndicator (selectedRoutes x) := (solIndicator_selectedRoutes hx_bin).symm
  obtain ⟨r₀, ⟨hr₀S, hvr₀⟩, _⟩ := hpart v hv
  obtain ⟨u₀, hu₀, _⟩ := r₀.2.existsUnique_in_arc hvr₀
  have hv_dep : (u₀, v).1 ≠ I.depot ∨ (u₀, v).2 ≠ I.depot :=
    Or.inr ((CVRPInstance.mem_customers_iff).mp hv)
  refine ⟨u₀, ?_, ?_⟩
  · beta_reduce
    rw [hx_eq, arcFlow_solIndicator_eq_one_iff hpart hv_dep]
    exact ⟨r₀, hr₀S, hu₀⟩
  · intro u hu
    have hv_dep' : (u, v).1 ≠ I.depot ∨ (u, v).2 ≠ I.depot :=
      Or.inr ((CVRPInstance.mem_customers_iff).mp hv)
    rw [hx_eq, arcFlow_solIndicator_eq_one_iff hpart hv_dep'] at hu
    obtain ⟨r, hrS, huv⟩ := hu
    have hvr := mem_customers_of_mem_vertices_of_ne_depot
      (snd_mem_of_mem_pathArcs (r.1.arcs_def I ▸ huv)) ((CVRPInstance.mem_customers_iff).mp hv)
    obtain ⟨r₁, _, hr₁uniq⟩ := hpart v hv
    have hr_eq : r = r₀ := (hr₁uniq r ⟨hrS, hvr⟩).trans (hr₁uniq r₀ ⟨hr₀S, hvr₀⟩).symm
    subst hr_eq
    obtain ⟨u₁, _, hu₁uniq⟩ := r.2.existsUnique_in_arc hvr
    exact (hu₁uniq u huv).trans (hu₁uniq u₀ hu₀).symm

end DegreeAndFlowConservation

section TSPOptimalityCuts
variable {V : Type*}

/-- The finite arc set `A(P) = {(v_1, v_2), ..., (v_{p-1}, v_p)}` of a vertex path `P`. -/
def pathArcSet [DecidableEq V] (P : List V) : Finset (V × V) :=
  (pathArcs P).toFinset

lemma pathArcSet_def [DecidableEq V] (P : List V) :
    pathArcSet P = (pathArcs P).toFinset := rfl

@[simp] theorem mem_pathArcSet_iff [DecidableEq V] {P : List V} {a : V × V} :
    a ∈ pathArcSet P ↔ a ∈ pathArcs P :=
  List.mem_toFinset

theorem IsRouteSubpath.pathArcSet_card [DecidableEq V] {I : CVRPInstance V} {P : List V}
    (hP : IsRouteSubpath I P) :
    (pathArcSet P).card = P.length - 1 := by
  rw [pathArcSet_def, List.toFinset_card_of_nodup hP.pathArcs_nodup, pathArcs_length]

/-- Satisfaction of the TSP-optimality cut `∑_{a ∈ A(P)} x_a ≤ |A(P)| - 1` associated with
path `P`. -/
def IsTSPCutSatisfied [Fintype V] [DecidableEq V] (I : CVRPInstance V) (P : List V)
    (x : FeasibleRoute I → ℝ) : Prop :=
  arcSetFlow I x (pathArcSet P) ≤ ((pathArcSet P).card : ℝ) - 1

lemma isTSPCutSatisfied_def [Fintype V] [DecidableEq V] (I : CVRPInstance V) (P : List V)
    (x : FeasibleRoute I → ℝ) :
    IsTSPCutSatisfied I P x =
      (arcSetFlow I x (pathArcSet P) ≤ ((pathArcSet P).card : ℝ) - 1) := rfl

@[simp, grind =] theorem isTSPCutSatisfied_iff [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {P : List V} {x : FeasibleRoute I → ℝ} :
    IsTSPCutSatisfied I P x ↔ arcSetFlow I x (pathArcSet P) ≤ ((pathArcSet P).card : ℝ) - 1 :=
  Iff.rfl

private lemma getElem_mem_pathInterior {P : List V} {m : ℕ} (hm1 : 1 ≤ m)
    (hm2 : m + 1 < P.length) :
    P[m]'(by omega) ∈ Digraph.pathInterior P := by
  rw [Digraph.pathInterior_def]
  have hlen : m - 1 < P.tail.dropLast.length := by
    rw [List.length_dropLast, List.length_tail]; omega
  have heq : P.tail.dropLast[m - 1]'hlen = P[m]'(by omega) := by
    rw [List.getElem_dropLast, List.getElem_tail]
    congr 1; omega
  exact heq ▸ List.getElem_mem hlen

private lemma IsRouteSubpath.arc_endpoint_ne_depot {I : CVRPInstance V} {P : List V}
    (hP : IsRouteSubpath I P) {a : V × V} (ha : a ∈ pathArcs P) :
    a.1 ≠ I.depot ∨ a.2 ≠ I.depot := by
  rw [mem_pathArcs_iff_exists] at ha
  obtain ⟨i, hi, h1, h2⟩ := ha
  by_cases hi1 : i + 1 < P.length - 1
  · right
    rw [← h2]
    exact hP.2.2.1 _ (getElem_mem_pathInterior (by omega) (by omega))
  · by_cases hi0 : 1 ≤ i
    · left
      rw [← h1]
      exact hP.2.2.1 _ (getElem_mem_pathInterior hi0 hi)
    · have hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hlen2 : P.length = 2 := by omega
      by_cases hboth : a.1 = I.depot ∧ a.2 = I.depot
      · have hhead : P.head hne = P[0]'(by omega) := List.head_eq_getElem_zero hne
        have hlast : P.getLast hne = P[1]'(by omega) := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        have hhl : P.head hne = P.getLast hne := by
          rw [hhead, hlast]
          have hi_eq : i = 0 := by omega
          subst hi_eq
          exact h1.trans (hboth.1.trans (hboth.2.symm.trans h2.symm))
        have := (hP.2.2.2.2.2 hne hhl).1
        omega
      · exact not_and_or.mp hboth

private lemma exists_infix_of_subset_arcs {I : CVRPInstance V} {r : Route V}
    (hr : r.IsFeasibleRoute I) {P : List V} (hP : IsRouteSubpath I P)
    (hall : ∀ a ∈ pathArcs P, a ∈ r.arcs I) :
    ∃ pre suf : List V, pre ++ P ++ suf = r.vertices I := by
  have h2 := hP.1
  have ha0 : (P[0]'(by omega), P[1]'(by omega)) ∈ pathArcs P :=
    mem_pathArcs_iff_exists.mpr ⟨0, by omega, rfl, rfl⟩
  obtain ⟨k, hk1, hLk, hLk1⟩ := mem_pathArcs_iff_exists.mp (r.arcs_def I ▸ hall _ ha0)
  have hmatch : ∀ (m : ℕ) (hm : m < P.length),
      ∃ (hkm : k + m < (r.vertices I).length), (r.vertices I)[k + m]'hkm = P[m] := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨by omega, by simpa using hLk⟩
    | succ m ih =>
      intro hm
      cases m with
      | zero => exact ⟨hk1, hLk1⟩
      | succ m' =>
        obtain ⟨_, hLkm⟩ := ih (by omega)
        have hv_dep : P[m' + 1]'(by omega) ≠ I.depot :=
          hP.2.2.1 _ (getElem_mem_pathInterior (by omega) hm)
        have ham : (P[m' + 1]'(by omega), P[m' + 2]'hm) ∈ pathArcs P :=
          mem_pathArcs_iff_exists.mpr ⟨m' + 1, hm, rfl, rfl⟩
        obtain ⟨j, hj1, hLj, hLj1⟩ := mem_pathArcs_iff_exists.mp (r.arcs_def I ▸ hall _ ham)
        have hkm_lt : k + (m' + 1) < (r.vertices I).length - 1 := by
          by_contra hge
          have heq_last : k + (m' + 1) = (r.vertices I).length - 1 := by omega
          have hlast_dep : (r.vertices I)[(r.vertices I).length - 1]'(by omega) = I.depot :=
            Option.some.inj <| by
              rw [← List.getLast_eq_getElem (r.vertices_ne_nil I),
                ← List.getLast?_eq_some_getLast (r.vertices_ne_nil I), r.vertices_getLast?]
          have : P[m' + 1]'(by omega) = I.depot := by
            rw [← hLkm]; simpa [heq_last] using hlast_dep
          exact hv_dep this
        have hkmdl : k + (m' + 1) < (r.vertices I).dropLast.length := by
          rw [List.length_dropLast]; omega
        have hjdl : j < (r.vertices I).dropLast.length := by rw [List.length_dropLast]; omega
        have hdl_eq : (r.vertices I).dropLast[k + (m' + 1)]'hkmdl =
            (r.vertices I).dropLast[j]'hjdl := by
          simp only [List.getElem_dropLast]
          exact hLkm.trans hLj.symm
        have hidx : (⟨k + (m' + 1), hkmdl⟩ : Fin (r.vertices I).dropLast.length) = ⟨j, hjdl⟩ :=
          (List.nodup_iff_injective_getElem.mp hr.vertices_dropLast_nodup) hdl_eq
        have hkj : k + (m' + 1) = j := Fin.mk.inj hidx
        refine ⟨by omega, ?_⟩
        have hidx_eq : k + (m' + 2) = j + 1 := by omega
        simpa [hidx_eq] using hLj1
  have hkP : k + P.length ≤ (r.vertices I).length := by
    have := (hmatch (P.length - 1) (by omega)).1
    omega
  refine ⟨(r.vertices I).take k, (r.vertices I).drop (k + P.length), ?_⟩
  have hdrop : (r.vertices I).drop k = P ++ (r.vertices I).drop (k + P.length) := by
    refine List.ext_getElem (by simp; omega) fun m hm1 hm2 ↦ ?_
    rw [List.getElem_drop]
    by_cases hmP : m < P.length
    · rw [List.getElem_append_left hmP]
      exact (hmatch m hmP).2
    · rw [List.getElem_append_right (by omega), List.getElem_drop]
      congr 1; omega
  rw [List.append_assoc, ← hdrop, List.take_append_drop]

private lemma forall_eq_one_of_sum_gt_card_sub_one {α : Type*} (A : Finset α)
    (f : α → ℝ) (hbin : ∀ a ∈ A, IsBinary (f a))
    (hgt : (A.card : ℝ) - 1 < ∑ a ∈ A, f a) :
    ∀ a ∈ A, f a = 1 := by
  classical
  intro a₀ ha₀
  by_contra hne
  have hf0 : f a₀ = 0 := (hbin a₀ ha₀).eq_zero_of_ne_one hne
  have herase_le : ∑ a ∈ A.erase a₀, f a ≤ ((A.erase a₀).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    exact Finset.sum_le_sum fun a ha ↦ (hbin a (Finset.mem_of_mem_erase ha)).le_one
  have hsum_eq : ∑ a ∈ A, f a = f a₀ + ∑ a ∈ A.erase a₀, f a :=
    (Finset.add_sum_erase A f ha₀).symm
  have hcard_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨a₀, ha₀⟩
  have hcard_erase : ((A.erase a₀).card : ℝ) = (A.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem ha₀, Nat.cast_sub hcard_pos, Nat.cast_one]
  linarith

/-- Validity of the TSP-optimality cut on every feasible F-CVRP-TSP solution `S`: for any
TSP-violating route subpath `P`, `solIndicator S` satisfies `∑_{a ∈ A(P)} x_a ≤ |A(P)| - 1`. -/
theorem tsp_cut_valid_of_isFVRPTSPSolution [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {S : Finset (FeasibleRoute I)} (hS : IsFVRPTSPSolution I S) {P : List V}
    (hP : IsTSPViolatingPath I P) :
    IsTSPCutSatisfied I P (solIndicator S) := by
  by_contra hviol
  rw [isTSPCutSatisfied_iff, not_le] at hviol
  have hsub := hP.1
  have hpart : ∀ i ∈ I.customers, ∃! r ∈ S, i ∈ r.1.customers :=
    fun i hi ↦ hS.isFeasibleSolution.existsUnique_route hi
  have hall_one : ∀ a ∈ pathArcSet P, arcFlow I (solIndicator S) a = 1 := by
    refine forall_eq_one_of_sum_gt_card_sub_one (pathArcSet P)
      (fun a ↦ arcFlow I (solIndicator S) a) ?_ hviol
    intro a ha
    have hne := hsub.arc_endpoint_ne_depot (mem_pathArcSet_iff.mp ha)
    rw [arcFlow_solIndicator]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
      (card_filter_arcs_le_one_of_partition hpart hne) with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  have hall_in_S : ∀ a ∈ pathArcs P, ∃ r ∈ S, a ∈ r.1.arcs I := fun a ha ↦
    (arcFlow_solIndicator_eq_one_iff hpart (hsub.arc_endpoint_ne_depot ha)).mp
      (hall_one a (mem_pathArcSet_iff.mpr ha))
  have h2 := hsub.1
  obtain ⟨r₀, hr₀S, ha0r₀⟩ := hall_in_S _
    (mem_pathArcs_iff_exists.mpr ⟨0, by omega, rfl, rfl⟩)
  have hall_r₀ : ∀ a ∈ pathArcs P, a ∈ r₀.1.arcs I := by
    intro a ha
    rw [mem_pathArcs_iff_exists] at ha
    obtain ⟨i, hi, h1, h2'⟩ := ha
    have ha_eq : a = (P[i]'(by omega), P[i + 1]'hi) := Prod.ext h1.symm h2'.symm
    rw [ha_eq]
    suffices h : ∀ (k : ℕ) (hk : k + 1 < P.length),
        ∃ r' ∈ S, (P[k]'(by omega), P[k + 1]'hk) ∈ r'.1.arcs I ∧ r' = r₀ by
      obtain ⟨r', _, har', hr'eq⟩ := h i hi
      exact hr'eq ▸ har'
    intro k
    induction k with
    | zero => intro _; exact ⟨r₀, hr₀S, ha0r₀, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨r₁, hr₁S, har₁, hr₁eq⟩ := ih (by omega)
      subst hr₁eq
      obtain ⟨r₂, hr₂S, har₂⟩ := hall_in_S (P[k + 1]'(by omega), P[k + 2]'hk)
        (mem_pathArcs_iff_exists.mpr ⟨k + 1, hk, rfl, rfl⟩)
      have hv_dep : P[k + 1]'(by omega) ≠ I.depot :=
        hsub.2.2.1 _ (getElem_mem_pathInterior (by omega) hk)
      have hvr₁ := mem_customers_of_mem_vertices_of_ne_depot
        (snd_mem_of_mem_pathArcs (r₁.1.arcs_def I ▸ har₁)) hv_dep
      have hvr₂ := mem_customers_of_mem_vertices_of_ne_depot
        (fst_mem_of_mem_pathArcs (r₂.1.arcs_def I ▸ har₂)) hv_dep
      exact ⟨r₂, hr₂S, har₂, hS.isFeasibleSolution.eq_of_mem_mem hr₂S hr₁S hvr₂ hvr₁⟩
  obtain ⟨pre, suf, heq⟩ := exists_infix_of_subset_arcs r₀.2 hsub hall_r₀
  exact not_isTSPOptimalRoute_of_infix_isTSPViolatingPath r₀.2 heq hP (hS.tspOptimal hr₀S)

/-- Validity of the TSP-optimality cut on every F-CVRP-TSP MILP-feasible solution
`(η, γ, x)`. -/
theorem tsp_cut_valid_of_isTSPMILPFeasible [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {M η γ : ℝ} {x : FeasibleRoute I → ℝ} (hx : IsTSPMILPFeasible I M η γ x)
    {P : List V} (hP : IsTSPViolatingPath I P) :
    IsTSPCutSatisfied I P x := by
  have hx_eq : x = solIndicator (selectedRoutes x) :=
    (solIndicator_selectedRoutes hx.isMILPFeasible.binary).symm
  rw [hx_eq]
  exact tsp_cut_valid_of_isFVRPTSPSolution hx.isFVRPTSPSolution_selectedRoutes hP

/-- Exact characterization of F-CVRP-TSP MILP feasibility: an MILP-feasible integer solution
satisfies all TSP-optimality cuts iff every selected route is TSP-optimal. -/
theorem isTSPMILPFeasible_iff_forall_tspCut [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {M η γ : ℝ} {x : FeasibleRoute I → ℝ} (hx : IsMILPFeasible I M η γ x) :
    (∀ P : List V, IsTSPViolatingPath I P → IsTSPCutSatisfied I P x) ↔
      IsTSPMILPFeasible I M η γ x := by
  constructor
  · intro hcuts
    refine ⟨hx, fun r hr1 ↦ ?_⟩
    by_contra hnot_opt
    have hviol_path : IsTSPViolatingPath I (r.1.vertices I) :=
      (isTSPViolatingRoute_iff_isTSPViolatingPath_vertices r.2).mp
        (isTSPViolatingRoute_iff_not_isTSPOptimalRoute.mpr hnot_opt)
    have hcut := hcuts (r.1.vertices I) hviol_path
    rw [isTSPCutSatisfied_iff] at hcut
    have hge_card : ((pathArcSet (r.1.vertices I)).card : ℝ) ≤
        arcSetFlow I x (pathArcSet (r.1.vertices I)) := by
      rw [arcSetFlow_def, Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have har : a ∈ r.1.arcs I := by
        rw [r.1.arcs_def I]; exact mem_pathArcSet_iff.mp ha
      rw [arcFlow_def]
      have hterm : arcInd I r.1 a * x r = 1 := by
        rw [arcInd_eq_one_iff.mpr har, hr1, mul_one]
      rw [← hterm]
      exact Finset.single_le_sum
        (fun r' _ ↦ mul_nonneg (arcInd_nonneg I r'.1 a) (hx.binary r').nonneg)
        (Finset.mem_univ r)
    linarith
  · exact fun htsp P hP ↦ tsp_cut_valid_of_isTSPMILPFeasible htsp hP

end TSPOptimalityCuts

section BFSSeparation
variable {V : Type*}

/-- Cut violation deficit `x(A(P)) - |A(P)|` used during breadth-first search separation:
the TSP-optimality cut is satisfied iff `cutViolationDeficit I x P ≤ -1`. -/
noncomputable def cutViolationDeficit [Fintype V] [DecidableEq V] (I : CVRPInstance V)
    (x : FeasibleRoute I → ℝ) (P : List V) : ℝ :=
  arcSetFlow I x (pathArcSet P) - ((pathArcSet P).card : ℝ)

lemma cutViolationDeficit_def [Fintype V] [DecidableEq V] (I : CVRPInstance V)
    (x : FeasibleRoute I → ℝ) (P : List V) :
    cutViolationDeficit I x P = arcSetFlow I x (pathArcSet P) - ((pathArcSet P).card : ℝ) := rfl

theorem isTSPCutSatisfied_iff_cutViolationDeficit_le_neg_one [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {x : FeasibleRoute I → ℝ} {P : List V} :
    IsTSPCutSatisfied I P x ↔ cutViolationDeficit I x P ≤ -1 := by
  rw [isTSPCutSatisfied_iff, cutViolationDeficit_def]
  constructor <;> intro h <;> linarith

/-- BFS pruning monotonicity: when `x_a ≤ 1` for every arc `a`, appending a vertex `v` to a
nonempty partial path `P` cannot increase `cutViolationDeficit I x P`. Consequently, once
`x(A(P)) ≤ |A(P)| - 1`, no extension of `P` can ever violate the TSP-optimality cut. -/
theorem cutViolationDeficit_append_singleton_le [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {x : FeasibleRoute I → ℝ} (hx1 : ∀ a : V × V, arcFlow I x a ≤ 1)
    {P : List V} (hP : P ≠ []) (v : V) :
    cutViolationDeficit I x (P ++ [v]) ≤ cutViolationDeficit I x P := by
  rw [cutViolationDeficit_def, cutViolationDeficit_def]
  have hset : pathArcSet (P ++ [v]) = insert (P.getLast hP, v) (pathArcSet P) := by
    ext a
    simp only [mem_pathArcSet_iff, pathArcs_append_singleton hP v, List.mem_append,
      List.mem_singleton, Finset.mem_insert]
    tauto
  rw [hset]
  by_cases hmem : (P.getLast hP, v) ∈ pathArcSet P
  · rw [Finset.insert_eq_of_mem hmem]
  · rw [arcSetFlow_def, Finset.sum_insert hmem, ← arcSetFlow_def,
      Finset.card_insert_of_notMem hmem, Nat.cast_add, Nat.cast_one]
    linarith [hx1 (P.getLast hP, v)]

/-- No path of length at most `2` is TSP-violating (justifying checking Held–Karp only for
candidate paths of length `≥ 3` during separation). -/
theorem not_isTSPViolatingPath_of_length_le_two {I : CVRPInstance V} {P : List V}
    (hlen : P.length ≤ 2) :
    ¬ IsTSPViolatingPath I P := by
  intro hP
  have h2 : 2 ≤ P.length := hP.1.1
  obtain ⟨_, P', hP'len, hP'head, hP'last, _, hP'mem, hP'lt⟩ := hP
  cases P with
  | nil => simp at h2
  | cons a rest =>
    cases rest with
    | nil => simp at h2
    | cons b rest' =>
      cases rest' with
      | cons c _ => simp at hlen
      | nil =>
        have hint_nil : Digraph.pathInterior P' = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro v hv
          have := (hP'mem v).mp hv
          simp [Digraph.pathInterior_def] at this
        have hP'ne : P' ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hP'_eq : P' = [a, b] := by
          cases P' with
          | nil => exact absurd rfl hP'ne
          | cons p₀ prest =>
            cases prest with
            | nil => simp at hP'len
            | cons p₁ prest' =>
              have hp0 : p₀ = a := Option.some.inj (by simpa using hP'head)
              have hne : p₁ :: prest' ≠ [] := List.cons_ne_nil _ _
              have hplast : (p₁ :: prest').getLast hne = b := Option.some.inj <| by
                simpa [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne] using hP'last
              have hdl : (p₁ :: prest').dropLast = [] := by
                simpa [Digraph.pathInterior_def] using hint_nil
              have htail : p₁ :: prest' = [b] := by
                rw [← List.dropLast_append_getLast hne, hdl, hplast, List.nil_append]
              rw [hp0, htail]
        rw [hP'_eq] at hP'lt
        exact lt_irrefl _ hP'lt

/-- Exact BFS separation test: for an admissible route subpath `P` of length `≥ 3`, `P` defines a
violated TSP-optimality cut iff `|A(P)| - 1 < x(A(P))` and the Held–Karp shortest path between its
endpoints over its interior vertices is strictly shorter than `P`. -/
theorem violates_tsp_cut_and_violating_iff_heldKarp [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {x : FeasibleRoute I → ℝ} {P : List V}
    (hsub : IsRouteSubpath I P) (hlen : 3 ≤ P.length) :
    (¬ IsTSPCutSatisfied I P x ∧ IsTSPViolatingPath I P) ↔
      ((pathArcSet P).card : ℝ) - 1 < arcSetFlow I x (pathArcSet P) ∧
        ∃ s t : V, P.head? = some s ∧ P.getLast? = some t ∧
          heldKarpDP I.dist s (Digraph.pathInterior P).toFinset t < pathWeight I.dist P := by
  rw [isTSPCutSatisfied_iff, not_le, isTSPViolatingPath_iff_heldKarpDP_lt]
  exact ⟨fun ⟨hcut, _, hex⟩ ↦ ⟨hcut, hex⟩,
    fun ⟨hcut, hex⟩ ↦ ⟨hcut, ⟨Nat.le_of_succ_le hlen, hsub.2⟩, hex⟩⟩

end BFSSeparation

section PrimalHeuristicPool
variable {V : Type*}

/-- The TSP-optimal column pool obtained by converting every route in a restricted master pool
`R'` into its TSP-optimal counterpart via Held–Karp postprocessing. -/
noncomputable def tspOptimalPool [DecidableEq V] (I : CVRPInstance V)
    (R' : Finset (FeasibleRoute I)) : Finset (FeasibleRoute I) :=
  R'.image (postprocessRoute I)

lemma tspOptimalPool_def [DecidableEq V] (I : CVRPInstance V)
    (R' : Finset (FeasibleRoute I)) :
    tspOptimalPool I R' = R'.image (postprocessRoute I) := rfl

@[simp] theorem mem_tspOptimalPool_iff [DecidableEq V] {I : CVRPInstance V}
    {R' : Finset (FeasibleRoute I)} {r : FeasibleRoute I} :
    r ∈ tspOptimalPool I R' ↔ ∃ r₀ ∈ R', postprocessRoute I r₀ = r :=
  Finset.mem_image

theorem isTSPOptimalRoute_of_mem_tspOptimalPool [DecidableEq V] {I : CVRPInstance V}
    {R' : Finset (FeasibleRoute I)} {r : FeasibleRoute I}
    (hr : r ∈ tspOptimalPool I R') :
    IsTSPOptimalRoute I r.1 := by
  obtain ⟨r₀, _, rfl⟩ := mem_tspOptimalPool_iff.mp hr
  exact postprocessRoute_isTSPOptimalRoute I r₀

/-- Soundness of the modified restricted master heuristic: any MILP-feasible integer solution
supported on `tspOptimalPool I R'` is automatically feasible for the F-CVRP-TSP MILP and induces
a feasible F-CVRP-TSP solution. -/
theorem isTSPMILPFeasible_of_support_subset_tspOptimalPool [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {M η γ : ℝ} {x : FeasibleRoute I → ℝ}
    {R' : Finset (FeasibleRoute I)}
    (hx : IsMILPFeasible I M η γ x) (hsub : selectedRoutes x ⊆ tspOptimalPool I R') :
    IsTSPMILPFeasible I M η γ x ∧ IsFVRPTSPSolution I (selectedRoutes x) := by
  have htsp : IsTSPMILPFeasible I M η γ x :=
    ⟨hx, fun r hr1 ↦ isTSPOptimalRoute_of_mem_tspOptimalPool
      (hsub (mem_selectedRoutes_iff.mpr hr1))⟩
  exact ⟨htsp, htsp.isFVRPTSPSolution_selectedRoutes⟩

end PrimalHeuristicPool

end Papers.arxiv_2604_23748
