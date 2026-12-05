module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Beck, Francesca Giancola, Ivana
   Ljubić, Sara Mattia, "Modeling Network Congestion under Demand Uncertainty Using Wardrop
   Principles", arXiv:2608.18708, https://arxiv.org/abs/2608.18708. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18708.BigM
public import Papers.arxiv_2608_18708.BlockCutPaths

import TauCeti.Combinatorics.Network.Acyclic
import TauCeti.Combinatorics.Network.Decomposition


/-!
# Variable Fixing and Improved Flow Bounds via Block-Cut and Reachability Preprocessing

This module formalizes Sections 4.1–4.2 of `arXiv:2608.18708` (with Section 4.3 cycle-elimination
constraints, counterexamples, and the joint witness in
`Papers.arxiv_2608_18708.CycleElimination`):

1. **Block localization & MINLP acyclicity (`prop:partitions-paths` (ii))**:
   `partitions_paths_ue`, `partitions_paths_so`, `isAcyclic_of_isUeMinlp`, `isAcyclic_of_isSoMinlp`.
2. **Fixing variables outside block paths (`cor:fix-vars-outside-blocks-path`)**:
   `commodityBlockArcs`, `originBlocks`, `originBlockArcs`, `fix_comFlow_outside_blocks_path`, and
   `zeroOutsideBlocks` feasibility/optimality preservation.
3. **Fixing variables on unreachable nodes (`lem:fix-vars-unreachable`,
   `cor:fix-vars-unreachable`)**: `reachableNodes`, `fix_comFlow_unreachable_incoming`,
   `fix_comFlow_unreachable_of_isAcyclic`, `fix_comFlow_unreachable_of_minlp`,
   `outFlow_sub_inFlow_eq_zero_of_notMem_reachableNodes`, and `zeroUnreachable` preservation.
4. **Tightened block-cut flow bounds (`prop:tightened-flow-bounds`)**:
   `tightenedComFlowBound`, `tightenedArcFlowBound`, `tightened_flow_bounds_of_isAcyclic`,
   `tightened_flow_bounds_ue`, `tightened_flow_bounds_so`, and `ueFlowSet`/`soFlowSet` corollaries.

## Main declarations

- `Papers.arxiv_2608_18708.partitions_paths_ue`, `Papers.arxiv_2608_18708.partitions_paths_so`,
  `Papers.arxiv_2608_18708.isAcyclic_of_isUeMinlp`,
  `Papers.arxiv_2608_18708.isAcyclic_of_isSoMinlp`.
- `Papers.arxiv_2608_18708.commodityBlockArcs`, `Papers.arxiv_2608_18708.originBlocks`,
  `Papers.arxiv_2608_18708.originBlockArcs`, `Papers.arxiv_2608_18708.zeroOutsideBlocks`,
  `Papers.arxiv_2608_18708.fix_comFlow_outside_blocks_path`,
  `Papers.arxiv_2608_18708.zeroOutsideBlocks_preserves_ueMinlpOptimal`,
  `Papers.arxiv_2608_18708.zeroOutsideBlocks_preserves_soMinlpOptimal`.
- `Papers.arxiv_2608_18708.reachableNodes`, `Papers.arxiv_2608_18708.zeroUnreachable`,
  `Papers.arxiv_2608_18708.fix_comFlow_unreachable_incoming`,
  `Papers.arxiv_2608_18708.fix_comFlow_unreachable_of_isAcyclic`,
  `Papers.arxiv_2608_18708.fix_comFlow_unreachable_of_minlp`,
  `Papers.arxiv_2608_18708.zeroUnreachable_preserves_ueMinlpOptimal`,
  `Papers.arxiv_2608_18708.zeroUnreachable_preserves_soMinlpOptimal`.
- `Papers.arxiv_2608_18708.tightenedComFlowBound`,
  `Papers.arxiv_2608_18708.tightenedArcFlowBound`,
  `Papers.arxiv_2608_18708.tightened_flow_bounds_ue`,
  `Papers.arxiv_2608_18708.tightened_flow_bounds_so`.

## Source correspondence

Corresponds to `arXiv:2608.18708` (`tightening.tex`):
`\label{prop:partitions-paths}`, and
`\label{prop:tightened-flow-bounds}`.

## Formalization Notes

- At `tightening.tex:181-203` (`cor:fix-vars-outside-blocks-path`) and `tightening.tex:233-242`
  (`cor:fix-vars-unreachable`), `x^s_a = 0` holds unconditionally for all feasible/optimal MINLP
  solutions, while `y^s_a` does not appear in `L(f)` and can equal `1` when the reduced cost is `0`;
  zeroing `y^s_a` preserves feasibility and optimality (counterexamples in `CycleElimination`).
- At `tightening.tex:210-226` (`lem:fix-vars-unreachable`), flow conservation and nonnegativity
  force `x^s_a = 0` on arcs entering `V_s` from `V \ V_s` (`fix_comFlow_unreachable_incoming`),
  whereas an unreachable directed cycle can carry positive circulation unless cycle flows are ruled
  out (`fix_comFlow_unreachable_of_isAcyclic`; counterexample in `CycleElimination`).
-/

public section

namespace Papers.arxiv_2608_18708

open Finset Relation Set TauCeti

section BlockAndReachableDefs
variable {V : Type*}

/-- Non-loop arcs of `G` whose undirected edge lies in some block on the `Bs`–`Bt` block-cut path
(`\arcs_{\mathcal{B}_k}` in `tightening.tex:274-275`). -/
def commodityBlockArcs (G : Digraph V) (Bs Bt : G.toSimpleGraphInclusive.BlockVertex) :
    Set (Arc G) :=
  {a | a.1.1 ≠ a.1.2 ∧
    ∃ B ∈ blocksBetween G.toSimpleGraphInclusive Bs Bt, a.1.1 ∈ (B : Set V) ∧ a.1.2 ∈ (B : Set V)}

lemma commodityBlockArcs_def (G : Digraph V) (Bs Bt : G.toSimpleGraphInclusive.BlockVertex) :
    commodityBlockArcs G Bs Bt = {a | a.1.1 ≠ a.1.2 ∧
      ∃ B ∈ blocksBetween G.toSimpleGraphInclusive Bs Bt,
        a.1.1 ∈ (B : Set V) ∧ a.1.2 ∈ (B : Set V)} := by rw [commodityBlockArcs]

@[simp, grind =] lemma mem_commodityBlockArcs_iff {G : Digraph V}
    {Bs Bt : G.toSimpleGraphInclusive.BlockVertex} {a : Arc G} :
    a ∈ commodityBlockArcs G Bs Bt ↔ a.1.1 ≠ a.1.2 ∧
      ∃ B ∈ blocksBetween G.toSimpleGraphInclusive Bs Bt,
        a.1.1 ∈ (B : Set V) ∧ a.1.2 ∈ (B : Set V) := by
  rw [commodityBlockArcs_def, Set.mem_ofPred_eq]

/-- Union `\mathcal{B}_s = \bigcup_{k \in K_s} \mathcal{B}_k` of blocks on block-cut paths from `Bs`
to `Bt k` across commodities originating at `s` (`tightening.tex:194`). -/
def originBlocks (N : TrafficNetwork V) (s : ↥N.origins)
    (Bs : N.graph.toSimpleGraphInclusive.BlockVertex)
    (Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex) :
    Set N.graph.toSimpleGraphInclusive.BlockVertex :=
  {B | ∃ k : ↥N.commodities, k.1.1 = s.1 ∧
    B ∈ blocksBetween N.graph.toSimpleGraphInclusive Bs (Bt k)}

lemma originBlocks_def (N : TrafficNetwork V) (s : ↥N.origins)
    (Bs : N.graph.toSimpleGraphInclusive.BlockVertex)
    (Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex) :
    originBlocks N s Bs Bt = {B | ∃ k : ↥N.commodities, k.1.1 = s.1 ∧
      B ∈ blocksBetween N.graph.toSimpleGraphInclusive Bs (Bt k)} := by rw [originBlocks]

@[simp, grind =] lemma mem_originBlocks_iff {N : TrafficNetwork V} {s : ↥N.origins}
    {Bs : N.graph.toSimpleGraphInclusive.BlockVertex}
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    {B : N.graph.toSimpleGraphInclusive.BlockVertex} :
    B ∈ originBlocks N s Bs Bt ↔ ∃ k : ↥N.commodities, k.1.1 = s.1 ∧
      B ∈ blocksBetween N.graph.toSimpleGraphInclusive Bs (Bt k) := by
  rw [originBlocks_def, Set.mem_ofPred_eq]

/-- Non-loop arcs `\arcs_{\mathcal{B}_s}` whose undirected edge lies in some block of
`originBlocks N s Bs Bt` (`tightening.tex:196-197`). -/
def originBlockArcs (N : TrafficNetwork V) (s : ↥N.origins)
    (Bs : N.graph.toSimpleGraphInclusive.BlockVertex)
    (Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex) : Set (Arc N.graph) :=
  {a | a.1.1 ≠ a.1.2 ∧ ∃ B ∈ originBlocks N s Bs Bt, a.1.1 ∈ (B : Set V) ∧ a.1.2 ∈ (B : Set V)}

lemma originBlockArcs_def (N : TrafficNetwork V) (s : ↥N.origins)
    (Bs : N.graph.toSimpleGraphInclusive.BlockVertex)
    (Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex) :
    originBlockArcs N s Bs Bt = {a | a.1.1 ≠ a.1.2 ∧
      ∃ B ∈ originBlocks N s Bs Bt, a.1.1 ∈ (B : Set V) ∧ a.1.2 ∈ (B : Set V)} := by
  rw [originBlockArcs]

@[simp, grind =] lemma mem_originBlockArcs_iff {N : TrafficNetwork V} {s : ↥N.origins}
    {Bs : N.graph.toSimpleGraphInclusive.BlockVertex}
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex} {a : Arc N.graph} :
    a ∈ originBlockArcs N s Bs Bt ↔
      a.1.1 ≠ a.1.2 ∧ ∃ B ∈ originBlocks N s Bs Bt, a.1.1 ∈ (B : Set V) ∧ a.1.2 ∈ (B : Set V) := by
  rw [originBlockArcs_def, Set.mem_ofPred_eq]

/-- `originBlockArcs` is the union of `commodityBlockArcs` over commodities originating at `s`. -/
theorem mem_originBlockArcs_iff_exists_commodity {N : TrafficNetwork V} {s : ↥N.origins}
    {Bs : N.graph.toSimpleGraphInclusive.BlockVertex}
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex} {a : Arc N.graph} :
    a ∈ originBlockArcs N s Bs Bt ↔
      ∃ k : ↥N.commodities, k.1.1 = s.1 ∧ a ∈ commodityBlockArcs N.graph Bs (Bt k) := by
  simp only [mem_originBlockArcs_iff, mem_originBlocks_iff, mem_commodityBlockArcs_iff]
  exact ⟨fun ⟨hne, B, ⟨k, hks, hB⟩, ha1, ha2⟩ ↦ ⟨k, hks, hne, B, hB, ha1, ha2⟩,
    fun ⟨k, hks, hne, B, hB, ha1, ha2⟩ ↦ ⟨hne, B, ⟨k, hks, hB⟩, ha1, ha2⟩⟩

/-- Projection zeroing a binary indicator vector `y` on all arcs outside `originBlockArcs`. -/
noncomputable def zeroOutsideBlocks (N : TrafficNetwork V)
    (Bs : ↥N.origins → N.graph.toSimpleGraphInclusive.BlockVertex)
    (Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex)
    (y : ↥N.origins → Arc N.graph → ℝ) : ↥N.origins → Arc N.graph → ℝ :=
  fun s a ↦ by classical exact if a ∈ originBlockArcs N s (Bs s) Bt then y s a else 0

lemma zeroOutsideBlocks_apply_of_mem {N : TrafficNetwork V}
    {Bs : ↥N.origins → N.graph.toSimpleGraphInclusive.BlockVertex}
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    (y : ↥N.origins → Arc N.graph → ℝ) {s : ↥N.origins} {a : Arc N.graph}
    (ha : a ∈ originBlockArcs N s (Bs s) Bt) : zeroOutsideBlocks N Bs Bt y s a = y s a := by
  classical rw [zeroOutsideBlocks]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ha)

@[simp] lemma zeroOutsideBlocks_apply_of_notMem {N : TrafficNetwork V}
    {Bs : ↥N.origins → N.graph.toSimpleGraphInclusive.BlockVertex}
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    (y : ↥N.origins → Arc N.graph → ℝ) {s : ↥N.origins} {a : Arc N.graph}
    (ha : a ∉ originBlockArcs N s (Bs s) Bt) : zeroOutsideBlocks N Bs Bt y s a = 0 := by
  classical rw [zeroOutsideBlocks]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (ha h)

/-- Vertices `V_s` reachable by a dipath from `s` in `G` (`tightening.tex:215-217`). -/
def reachableNodes (G : Digraph V) (s : V) : Set V := {v | ReflTransGen G.Adj s v}

lemma reachableNodes_def (G : Digraph V) (s : V) :
    reachableNodes G s = {v | ReflTransGen G.Adj s v} := by rw [reachableNodes]

@[simp, grind =] lemma mem_reachableNodes_iff {G : Digraph V} {s v : V} :
    v ∈ reachableNodes G s ↔ ReflTransGen G.Adj s v := by rw [reachableNodes_def, Set.mem_ofPred_eq]

/-- Every origin `s` is reachable from itself. -/
theorem self_mem_reachableNodes (G : Digraph V) (s : V) : s ∈ reachableNodes G s :=
  mem_reachableNodes_iff.mpr ReflTransGen.refl

/-- `reachableNodes G s` is closed under outgoing arcs of `G`. -/
theorem mem_reachableNodes_of_adj {G : Digraph V} {s u v : V}
    (hu : u ∈ reachableNodes G s) (huv : G.Adj u v) : v ∈ reachableNodes G s :=
  mem_reachableNodes_iff.mpr ((mem_reachableNodes_iff.mp hu).tail huv)

/-- Projection zeroing `y` on arcs whose tail is not reachable from `s`. -/
noncomputable def zeroUnreachable (N : TrafficNetwork V)
    (y : ↥N.origins → Arc N.graph → ℝ) : ↥N.origins → Arc N.graph → ℝ :=
  fun s a ↦ by classical exact if a.1.1 ∈ reachableNodes N.graph s.1 then y s a else 0

lemma zeroUnreachable_apply_of_mem {N : TrafficNetwork V}
    (y : ↥N.origins → Arc N.graph → ℝ) {s : ↥N.origins} {a : Arc N.graph}
    (ha : a.1.1 ∈ reachableNodes N.graph s.1) : zeroUnreachable N y s a = y s a := by
  classical rw [zeroUnreachable]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ha)

@[simp] lemma zeroUnreachable_apply_of_notMem {N : TrafficNetwork V}
    (y : ↥N.origins → Arc N.graph → ℝ) {s : ↥N.origins} {a : Arc N.graph}
    (ha : a.1.1 ∉ reachableNodes N.graph s.1) : zeroUnreachable N y s a = 0 := by
  classical rw [zeroUnreachable]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (ha h)

/-- Net demand vanishes at `v ∉ reachableNodes N.graph s.1` when origin-`s` destinations are
reachable (`as:graph`). -/
theorem netDemand_eq_zero_of_notMem_reachableNodes [DecidableEq V] {N : TrafficNetwork V}
    (d : ↥N.commodities → ℝ) {s : ↥N.origins}
    (hreach : ∀ k ∈ N.commodities, k.1 = s.1 → k.2 ∈ reachableNodes N.graph s.1)
    {v : V} (hv : v ∉ reachableNodes N.graph s.1) : netDemand N d s.1 v = 0 := by
  have hvs : v ≠ s.1 := fun h ↦ hv (h ▸ self_mem_reachableNodes N.graph s.1)
  rw [netDemand_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hvs h), zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs with hk
  · have hk2 : k.1.2 ∈ reachableNodes N.graph s.1 := hreach k.1 k.2 (congrArg Prod.fst hk)
    have hkv : k.1.2 = v := congrArg Prod.snd hk
    exact False.elim (hv (hkv ▸ hk2))
  · rfl

/-- Tightened origin-`s` arc-flow upper bound
`\bar{x}^s_a = \sum_{k \in K_s} d_k \mathbf{1}_{a \in \arcs_{\mathcal{B}_k}}`
(`prop:tightened-flow-bounds`, `tightening.tex:281-282`). -/
noncomputable def tightenedComFlowBound (N : TrafficNetwork V)
    (Bs : N.graph.toSimpleGraphInclusive.BlockVertex)
    (Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex)
    (d : ↥N.commodities → ℝ) (s : ↥N.origins) (a : Arc N.graph) : ℝ :=
  by classical exact ∑ k : ↥N.commodities,
    if k.1.1 = s.1 ∧ a ∈ commodityBlockArcs N.graph Bs (Bt k) then d k else 0

lemma tightenedComFlowBound_def (N : TrafficNetwork V)
    (Bs : N.graph.toSimpleGraphInclusive.BlockVertex)
    (Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex)
    (d : ↥N.commodities → ℝ) (s : ↥N.origins) (a : Arc N.graph) :
    tightenedComFlowBound N Bs Bt d s a =
      by classical exact ∑ k : ↥N.commodities,
        if k.1.1 = s.1 ∧ a ∈ commodityBlockArcs N.graph Bs (Bt k) then d k else 0 := by
  rw [tightenedComFlowBound]

/-- Tightened aggregate arc-flow upper bound
`\bar{f}_a = \sum_{s \in S} \sum_{k \in K_s} d_k \mathbf{1}_{a \in \arcs_{\mathcal{B}_k}}`
(`prop:tightened-flow-bounds`, `tightening.tex:286-288`). -/
noncomputable def tightenedArcFlowBound (N : TrafficNetwork V)
    (Bs : ↥N.origins → N.graph.toSimpleGraphInclusive.BlockVertex)
    (Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex)
    (d : ↥N.commodities → ℝ) (a : Arc N.graph) : ℝ :=
  ∑ s : ↥N.origins, tightenedComFlowBound N (Bs s) Bt d s a

lemma tightenedArcFlowBound_def (N : TrafficNetwork V)
    (Bs : ↥N.origins → N.graph.toSimpleGraphInclusive.BlockVertex)
    (Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex)
    (d : ↥N.commodities → ℝ) (a : Arc N.graph) :
    tightenedArcFlowBound N Bs Bt d a = ∑ s : ↥N.origins, tightenedComFlowBound N (Bs s) Bt d s a :=
  by rw [tightenedArcFlowBound]

/-- `tightenedComFlowBound` vanishes outside `originBlockArcs`. -/
theorem tightenedComFlowBound_eq_zero_of_notMem {N : TrafficNetwork V}
    {Bs : N.graph.toSimpleGraphInclusive.BlockVertex}
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    (d : ↥N.commodities → ℝ) {s : ↥N.origins} {a : Arc N.graph}
    (ha : a ∉ originBlockArcs N s Bs Bt) : tightenedComFlowBound N Bs Bt d s a = 0 := by
  classical rw [tightenedComFlowBound_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs with hk
  · exact False.elim (ha (mem_originBlockArcs_iff_exists_commodity.mpr ⟨k, hk.1, hk.2⟩))
  · rfl

/-- `tightenedComFlowBound` sharpens the unpartitioned origin-`s` demand sum when `d ≥ 0`. -/
theorem tightenedComFlowBound_le_origin_demand [DecidableEq V] {N : TrafficNetwork V}
    (Bs : N.graph.toSimpleGraphInclusive.BlockVertex)
    (Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex)
    {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k) (s : ↥N.origins) (a : Arc N.graph) :
    tightenedComFlowBound N Bs Bt d s a ≤ ∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0 := by
  classical rw [tightenedComFlowBound_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hks : k.1.1 = s.1
  · by_cases ha : a ∈ commodityBlockArcs N.graph Bs (Bt k) <;> simp [hks, ha, hd k]
  · simp [hks]

/-- `tightenedArcFlowBound` sharpens the total demand `∑ k, d k` when `d ≥ 0`. -/
theorem tightenedArcFlowBound_le_total_demand {N : TrafficNetwork V}
    (Bs : ↥N.origins → N.graph.toSimpleGraphInclusive.BlockVertex)
    (Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex)
    {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k) (a : Arc N.graph) :
    tightenedArcFlowBound N Bs Bt d a ≤ ∑ k : ↥N.commodities, d k := by
  have := Classical.typeDecidableEq V
  rw [tightenedArcFlowBound_def]
  have hsum : ∑ s : ↥N.origins, (∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0) =
      ∑ k : ↥N.commodities, d k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single ⟨k.1.1, (N.commodities_subset k.2).1⟩]
    · simp
    · intro s _ hne; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne (Subtype.ext h.symm))
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  rw [← hsum]
  exact Finset.sum_le_sum fun s _ ↦ tightenedComFlowBound_le_origin_demand (Bs s) Bt hd s a

end BlockAndReachableDefs

section ListDecompositionHelpers

private lemma list_sum_map_assignment_eq_sum_filter_weight {V : Type*} {Q : V → V → Type*}
    [DecidableEq V] [∀ u v, DecidableEq (Q u v)] {u v : V} (e : Q u v)
    (l : List (WeightedWalk Q ℝ)) (hpath : ∀ p ∈ l, p.walk.IsPath) :
    (l.map fun p ↦ p.assignment e).sum =
      ((l.filter fun p ↦ (⟨u, v, e⟩ : Σ x y, Q x y) ∈ p.walk.arrows).map
        WeightedWalk.weight).sum := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    have ih' := ih fun q hq ↦ hpath q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hmem : (⟨u, v, e⟩ : Σ x y, Q x y) ∈ p.walk.arrows
    · simp only [hmem, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [WeightedWalk.assignment_def,
        walkAssignment_eq_of_mem (hpath p List.mem_cons_self).nodup_arrows _ hmem, ih']
    · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [WeightedWalk.assignment_def, walkAssignment_eq_zero_of_notMem p.walk p.weight hmem,
        zero_add, ih']

private lemma list_sum_filter_weight_le {V : Type*} {Q : V → V → Type*}
    (l : List (WeightedWalk Q ℝ)) (P : WeightedWalk Q ℝ → Bool) (hw : ∀ p ∈ l, 0 ≤ p.weight) :
    ((l.filter P).map WeightedWalk.weight).sum ≤ (l.map WeightedWalk.weight).sum := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    have ih' := ih fun q hq ↦ hw q (List.mem_cons_of_mem _ hq)
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    cases P p
    · simpa using ih'.trans (le_add_of_nonneg_left (hw p List.mem_cons_self))
    · simpa using add_le_add_left ih' p.weight

private lemma list_sum_weight_eq_finset_sum_target {V : Type*} {Q : V → V → Type*}
    [Fintype V] [DecidableEq V] (l : List (WeightedWalk Q ℝ)) :
    (l.map WeightedWalk.weight).sum =
      ∑ t : V, ((l.filter fun p ↦ p.target = t).map WeightedWalk.weight).sum := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have hsplit : ∀ t : V, (((p :: ps).filter fun q ↦ q.target = t).map WeightedWalk.weight).sum =
        (if p.target = t then p.weight else 0) +
          ((ps.filter fun q ↦ q.target = t).map WeightedWalk.weight).sum := fun t ↦ by
      rw [List.filter_cons]; by_cases ht : p.target = t <;> simp [ht]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq]; simp

end ListDecompositionHelpers

section FiniteNetworkTightening
variable {V : Type*} [Fintype V] [DecidableEq V] {N : TrafficNetwork V}
  {Mval Nval : ↥N.origins → Arc N.graph → ℝ}
  {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
  {τ : ↥N.origins → V → ℝ} {y : ↥N.origins → Arc N.graph → ℝ}

/-- **Proposition `prop:partitions-paths` (ii) for User Equilibrium**: under `HasRegularCosts`, any
positive-flow dipath of `x s` with both endpoints in a block `B` lies entirely in `B`. -/
theorem partitions_paths_ue (hreg : HasRegularCosts N) (hue : IsUserEquilibrium N d f x)
    (s : ↥N.origins) {B : Set V} (hB : N.graph.toSimpleGraphInclusive.IsBlock B)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) {p : ArrowWalk N.graph.AdjHom u v}
    (hpos : ∀ a ∈ p.arrows, 0 < x s ⟨(a.1, a.2.1), a.2.2.down⟩) : ∀ w ∈ p.vertices, w ∈ B :=
  partitions_paths_of_isAcyclic (isAcyclic_of_isUserEquilibrium hreg hue s) hB hu hv hpos

/-- **Proposition `prop:partitions-paths` (ii) for System Optimum**: under `HasRegularCosts`, any
positive-flow dipath of `x s` with both endpoints in a block `B` lies entirely in `B`. -/
theorem partitions_paths_so (hreg : HasRegularCosts N) (hso : IsSystemOptimum N d f x)
    (s : ↥N.origins) {B : Set V} (hB : N.graph.toSimpleGraphInclusive.IsBlock B)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) {p : ArrowWalk N.graph.AdjHom u v}
    (hpos : ∀ a ∈ p.arrows, 0 < x s ⟨(a.1, a.2.1), a.2.2.down⟩) : ∀ w ∈ p.vertices, w ∈ B :=
  partitions_paths_of_isAcyclic (isAcyclic_of_isSystemOptimum hreg hso s) hB hu hv hpos

/-- Every feasible UE Big-$M$ MINLP tuple has acyclic origin-aggregated flows under
`HasRegularCosts`. -/
theorem isAcyclic_of_isUeMinlp (hreg : HasRegularCosts N) (h : IsUeMinlp N Mval Nval d f x τ y)
    (s : ↥N.origins) : (toAssignment N.graph (x s)).IsAcyclic :=
  isAcyclic_of_isUserEquilibrium hreg (isUserEquilibrium_of_isUeKkt hreg (isUeKkt_of_isUeMinlp h).2)
    s

/-- Every feasible SO Big-$M$ MINLP tuple has acyclic origin-aggregated flows under
`HasRegularCosts`. -/
theorem isAcyclic_of_isSoMinlp (hreg : HasRegularCosts N) (h : IsSoMinlp N Mval Nval d f x τ y)
    (s : ↥N.origins) : (toAssignment N.graph (x s)).IsAcyclic :=
  isAcyclic_of_isSystemOptimum hreg (isSystemOptimum_of_isSoKkt hreg (isSoKkt_of_isSoMinlp h).2) s

private lemma restrictBinary_preserves_ueMinlp (hM : ∀ s a, 0 ≤ Mval s a)
    {y' : ↥N.origins → Arc N.graph → ℝ} (h : IsUeMinlp N Mval Nval d f x τ y)
    (hy' : ∀ s a, y' s a = y s a ∨ (y' s a = 0 ∧ x s a = 0)) :
    IsUeMinlp N Mval Nval d f x τ y' := by
  refine isUeMinlp_iff.mpr ⟨h.mem_uncertainty, h.feasible, fun s a ↦ ?_, fun s a ↦ ?_, fun s a ↦ ?_⟩
  · exact (hy' s a).elim (fun heq ↦ heq ▸ h.binary s a) (fun hp ↦ hp.1 ▸ Optimization.isBinary_zero)
  · refine ⟨h.reducedCost_nonneg s a, (hy' s a).elim (fun heq ↦ heq ▸ h.reducedCost_le s a) ?_⟩
    rintro ⟨hy0, -⟩; rw [hy0, sub_zero, mul_one]
    exact (h.reducedCost_le s a).trans <| by
      simpa using mul_le_mul_of_nonneg_left (sub_le_self 1 (h.binary s a).nonneg) (hM s a)
  · exact (hy' s a).elim (fun heq ↦ heq ▸ h.comFlow_le s a) (fun hp ↦ by rw [hp.2, hp.1, mul_zero])

private lemma restrictBinary_preserves_soMinlp (hM : ∀ s a, 0 ≤ Mval s a)
    {y' : ↥N.origins → Arc N.graph → ℝ} (h : IsSoMinlp N Mval Nval d f x τ y)
    (hy' : ∀ s a, y' s a = y s a ∨ (y' s a = 0 ∧ x s a = 0)) :
    IsSoMinlp N Mval Nval d f x τ y' := by
  refine isSoMinlp_iff.mpr ⟨h.mem_uncertainty, h.feasible, fun s a ↦ ?_, fun s a ↦ ?_, fun s a ↦ ?_⟩
  · exact (hy' s a).elim (fun heq ↦ heq ▸ h.binary s a) (fun hp ↦ hp.1 ▸ Optimization.isBinary_zero)
  · refine ⟨h.reducedCost_nonneg s a, (hy' s a).elim (fun heq ↦ heq ▸ h.reducedCost_le s a) ?_⟩
    rintro ⟨hy0, -⟩; rw [hy0, sub_zero, mul_one]
    exact (h.reducedCost_le s a).trans <| by
      simpa using mul_le_mul_of_nonneg_left (sub_le_self 1 (h.binary s a).nonneg) (hM s a)
  · exact (hy' s a).elim (fun heq ↦ heq ▸ h.comFlow_le s a) (fun hp ↦ by rw [hp.2, hp.1, mul_zero])

/-- For any feasible flow with nonnegative demand and acyclic `x s`, `x s a = 0` outside
`originBlockArcs`. -/
theorem fix_comFlow_outside_blocks_path_of_isAcyclic (hd : ∀ k, 0 ≤ d k)
    (hf : IsFeasibleFlow N d f x) {s : ↥N.origins} (hacyc : (toAssignment N.graph (x s)).IsAcyclic)
    {Bs : N.graph.toSimpleGraphInclusive.BlockVertex} (hsB : s.1 ∈ (Bs : Set V))
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    (htB : ∀ k : ↥N.commodities, k.1.1 = s.1 → k.1.2 ∈ (Bt k : Set V))
    {a : Arc N.graph} (ha : a ∉ originBlockArcs N s Bs Bt) : x s a = 0 := by
  rcases (hf.comFlow_nonneg s a).eq_or_lt with h0 | hpos
  · exact h0.symm
  · exfalso
    have hne : a.1.1 ≠ a.1.2 := fun heq ↦ by
      rcases a with ⟨⟨u, v⟩, hadj⟩; dsimp at heq; subst heq
      have hloop := hacyc.apply_eq_zero_of_loop
        (nonneg_toAssignment_iff.mpr (hf.comFlow_nonneg s)) (⟨hadj⟩ : N.graph.AdjHom u u)
      exact hpos.ne' (toAssignment_apply N.graph (x s) _ ▸ hloop)
    obtain ⟨k, B, hks, _, ha1, ha2, hB_mem⟩ :=
      exists_commodity_path_blocks_of_pos_of_isAcyclic hf hd hacyc hpos hsB
    exact ha (mem_originBlockArcs_iff.mpr
      ⟨hne, B, mem_originBlocks_iff.mpr ⟨k, hks, hB_mem (Bt k) (htB k hks)⟩, ha1, ha2⟩)

/-- **Corollary `cor:fix-vars-outside-blocks-path` (UE flow part)**: in any feasible UE Big-$M$
MINLP tuple, `x s a = 0` outside `originBlockArcs`. -/
theorem fix_comFlow_outside_blocks_path_ueMinlp (hunc : HasUncertaintyAssumptions N)
    (hreg : HasRegularCosts N) (h : IsUeMinlp N Mval Nval d f x τ y)
    {s : ↥N.origins} {Bs : N.graph.toSimpleGraphInclusive.BlockVertex} (hsB : s.1 ∈ (Bs : Set V))
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    (htB : ∀ k : ↥N.commodities, k.1.1 = s.1 → k.1.2 ∈ (Bt k : Set V))
    {a : Arc N.graph} (ha : a ∉ originBlockArcs N s Bs Bt) : x s a = 0 :=
  fix_comFlow_outside_blocks_path_of_isAcyclic (hunc.nonneg h.mem_uncertainty) h.feasible
    (isAcyclic_of_isUeMinlp hreg h s) hsB htB ha

/-- **Corollary `cor:fix-vars-outside-blocks-path` (SO flow part)**: in any feasible SO Big-$M$
MINLP tuple, `x s a = 0` outside `originBlockArcs`. -/
theorem fix_comFlow_outside_blocks_path_soMinlp (hunc : HasUncertaintyAssumptions N)
    (hreg : HasRegularCosts N) (h : IsSoMinlp N Mval Nval d f x τ y)
    {s : ↥N.origins} {Bs : N.graph.toSimpleGraphInclusive.BlockVertex} (hsB : s.1 ∈ (Bs : Set V))
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    (htB : ∀ k : ↥N.commodities, k.1.1 = s.1 → k.1.2 ∈ (Bt k : Set V))
    {a : Arc N.graph} (ha : a ∉ originBlockArcs N s Bs Bt) : x s a = 0 :=
  fix_comFlow_outside_blocks_path_of_isAcyclic (hunc.nonneg h.mem_uncertainty) h.feasible
    (isAcyclic_of_isSoMinlp hreg h s) hsB htB ha

/-- **Corollary `cor:fix-vars-outside-blocks-path` (combined UE/SO MINLP flow part)**: `x s a = 0`
whenever `a ∉ originBlockArcs`. -/
theorem fix_comFlow_outside_blocks_path (hunc : HasUncertaintyAssumptions N)
    (hreg : HasRegularCosts N)
    (h : IsUeMinlp N Mval Nval d f x τ y ∨ IsSoMinlp N Mval Nval d f x τ y)
    {s : ↥N.origins} {Bs : N.graph.toSimpleGraphInclusive.BlockVertex} (hsB : s.1 ∈ (Bs : Set V))
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    (htB : ∀ k : ↥N.commodities, k.1.1 = s.1 → k.1.2 ∈ (Bt k : Set V))
    {a : Arc N.graph} (ha : a ∉ originBlockArcs N s Bs Bt) : x s a = 0 :=
  h.elim (fun hue ↦ fix_comFlow_outside_blocks_path_ueMinlp hunc hreg hue hsB htB ha)
    (fun hso ↦ fix_comFlow_outside_blocks_path_soMinlp hunc hreg hso hsB htB ha)

/-- Zeroing `y` outside `originBlockArcs` preserves UE MINLP feasibility whenever `Mval ≥ 0`. -/
theorem zeroOutsideBlocks_preserves_ueMinlp (hunc : HasUncertaintyAssumptions N)
    (hreg : HasRegularCosts N) (hM : ∀ s a, 0 ≤ Mval s a)
    {Bs : ↥N.origins → N.graph.toSimpleGraphInclusive.BlockVertex}
    (hsB : ∀ s : ↥N.origins, s.1 ∈ (Bs s : Set V))
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    (htB : ∀ k : ↥N.commodities, k.1.2 ∈ (Bt k : Set V)) (h : IsUeMinlp N Mval Nval d f x τ y) :
    IsUeMinlp N Mval Nval d f x τ (zeroOutsideBlocks N Bs Bt y) :=
  restrictBinary_preserves_ueMinlp hM h fun s a ↦ by
    by_cases ha : a ∈ originBlockArcs N s (Bs s) Bt
    · exact Or.inl (zeroOutsideBlocks_apply_of_mem y ha)
    · exact Or.inr ⟨zeroOutsideBlocks_apply_of_notMem y ha,
        fix_comFlow_outside_blocks_path_ueMinlp hunc hreg h (hsB s) (fun k _ ↦ htB k) ha⟩

/-- Zeroing `y` outside `originBlockArcs` preserves UE MINLP optimality whenever `Mval ≥ 0`. -/
theorem zeroOutsideBlocks_preserves_ueMinlpOptimal (hunc : HasUncertaintyAssumptions N)
    (hreg : HasRegularCosts N) (hM : ∀ s a, 0 ≤ Mval s a)
    {Bs : ↥N.origins → N.graph.toSimpleGraphInclusive.BlockVertex}
    (hsB : ∀ s : ↥N.origins, s.1 ∈ (Bs s : Set V))
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    (htB : ∀ k : ↥N.commodities, k.1.2 ∈ (Bt k : Set V))
    (h : IsUeMinlpOptimal N Mval Nval d f x τ y) :
    IsUeMinlpOptimal N Mval Nval d f x τ (zeroOutsideBlocks N Bs Bt y) :=
  isUeMinlpOptimal_iff.mpr
    ⟨zeroOutsideBlocks_preserves_ueMinlp hunc hreg hM hsB htB h.minlp, fun _ _ _ _ _ ↦ h.le_latency⟩

/-- Zeroing `y` outside `originBlockArcs` preserves SO MINLP feasibility whenever `Mval ≥ 0`. -/
theorem zeroOutsideBlocks_preserves_soMinlp (hunc : HasUncertaintyAssumptions N)
    (hreg : HasRegularCosts N) (hM : ∀ s a, 0 ≤ Mval s a)
    {Bs : ↥N.origins → N.graph.toSimpleGraphInclusive.BlockVertex}
    (hsB : ∀ s : ↥N.origins, s.1 ∈ (Bs s : Set V))
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    (htB : ∀ k : ↥N.commodities, k.1.2 ∈ (Bt k : Set V)) (h : IsSoMinlp N Mval Nval d f x τ y) :
    IsSoMinlp N Mval Nval d f x τ (zeroOutsideBlocks N Bs Bt y) :=
  restrictBinary_preserves_soMinlp hM h fun s a ↦ by
    by_cases ha : a ∈ originBlockArcs N s (Bs s) Bt
    · exact Or.inl (zeroOutsideBlocks_apply_of_mem y ha)
    · exact Or.inr ⟨zeroOutsideBlocks_apply_of_notMem y ha,
        fix_comFlow_outside_blocks_path_soMinlp hunc hreg h (hsB s) (fun k _ ↦ htB k) ha⟩

/-- Zeroing `y` outside `originBlockArcs` preserves SO MINLP optimality whenever `Mval ≥ 0`. -/
theorem zeroOutsideBlocks_preserves_soMinlpOptimal (hunc : HasUncertaintyAssumptions N)
    (hreg : HasRegularCosts N) (hM : ∀ s a, 0 ≤ Mval s a)
    {Bs : ↥N.origins → N.graph.toSimpleGraphInclusive.BlockVertex}
    (hsB : ∀ s : ↥N.origins, s.1 ∈ (Bs s : Set V))
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    (htB : ∀ k : ↥N.commodities, k.1.2 ∈ (Bt k : Set V))
    (h : IsSoMinlpOptimal N Mval Nval d f x τ y) :
    IsSoMinlpOptimal N Mval Nval d f x τ (zeroOutsideBlocks N Bs Bt y) :=
  isSoMinlpOptimal_iff.mpr
    ⟨zeroOutsideBlocks_preserves_soMinlp hunc hreg hM hsB htB h.minlp, fun _ _ _ _ _ ↦ h.le_latency⟩

/-- Redundant flow-conservation equation (`tightening.tex:244-252`): under `IsCommodityConnected`,
`outFlow - inFlow = 0` at every `v ∉ reachableNodes N.graph s.1`. -/
theorem outFlow_sub_inFlow_eq_zero_of_notMem_reachableNodes (hconn : IsCommodityConnected N)
    (hf : IsFeasibleFlow N d f x) (s : ↥N.origins) {v : V} (hv : v ∉ reachableNodes N.graph s.1) :
    outFlow N.graph (x s) v - inFlow N.graph (x s) v = 0 := by
  rw [hf.flow_conservation s v]
  exact netDemand_eq_zero_of_notMem_reachableNodes d
    (fun k hk hks ↦ mem_reachableNodes_iff.mpr (hks ▸ isCommodityConnected_iff.mp hconn k hk)) hv

/-- **Lemma `lem:fix-vars-unreachable` (boundary cut part, without acyclicity)**: for any feasible
flow `(f, x)` whose origin-`s` commodities have destinations in `reachableNodes N.graph s.1`, every
arc entering `reachableNodes N.graph s.1` from outside satisfies `x s a = 0`. -/
theorem fix_comFlow_unreachable_incoming (hf : IsFeasibleFlow N d f x) {s : ↥N.origins}
    (hreach : ∀ k ∈ N.commodities, k.1 = s.1 → k.2 ∈ reachableNodes N.graph s.1)
    {a : Arc N.graph} (hi : a.1.1 ∉ reachableNodes N.graph s.1)
    (hj : a.1.2 ∈ reachableNodes N.graph s.1) : x s a = 0 := by
  classical
  let g := toAssignment N.graph (x s)
  have hg0 : 0 ≤ g := nonneg_toAssignment_iff.mpr (hf.comFlow_nonneg s)
  let S : Finset V := (reachableNodes N.graph s.1).toFinset
  have hout0 : arrowSum g S Sᶜ = 0 := arrowSum_compl_eq_zero_of_forall_mem g fun _ _ e hu ↦ by
    rw [Set.mem_toFinset] at hu ⊢; exact mem_reachableNodes_of_adj hu e.down
  have hexc_compl : ∑ v ∈ Sᶜ, excessAt g v = 0 := Finset.sum_eq_zero fun v hv ↦ by
    rw [hf.excessAt_eq_neg_netDemand s v,
      netDemand_eq_zero_of_notMem_reachableNodes d hreach (by simpa [S] using hv), neg_zero]
  have hexc_S : ∑ v ∈ S, excessAt g v = 0 := by
    have htot := sum_excessAt g; rwa [← Finset.sum_add_sum_compl S, hexc_compl, add_zero] at htot
  have hin0 : arrowSum g Sᶜ S = 0 := by
    have hcut := sum_excessAt_eq_arrowSum_sub g S; rwa [hexc_S, hout0, sub_zero, eq_comm] at hcut
  exact (arrowSum_eq_zero_iff_of_nonneg hg0).mp hin0 a.1.1 (by simpa [S] using hi)
    a.1.2 (by simpa [S] using hj) ⟨a.2⟩

/-- **Lemma `lem:fix-vars-unreachable` (acyclic origin-flow repair)**: for any feasible flow
`(f, x)` with nonnegative demands and acyclic `x s`, `x s a = 0` whenever
`a.1.1 ∉ reachableNodes N.graph s.1`. -/
theorem fix_comFlow_unreachable_of_isAcyclic (hd : ∀ k, 0 ≤ d k) (hf : IsFeasibleFlow N d f x)
    {s : ↥N.origins} (hacyc : (toAssignment N.graph (x s)).IsAcyclic)
    {a : Arc N.graph} (hi : a.1.1 ∉ reachableNodes N.graph s.1) : x s a = 0 := by
  rcases (hf.comFlow_nonneg s a).eq_or_lt with h0 | hpos
  · exact h0.symm
  · obtain ⟨_, _, _, ha_mem, _⟩ :=
      exists_isPath_mem_arrows_of_comFlow_pos_of_isAcyclic hf hd hacyc hpos
    obtain ⟨pL, _, _⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha_mem
    exact False.elim (hi (mem_reachableNodes_iff.mpr
      (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨pL⟩)))

/-- **Corollary `cor:fix-vars-unreachable` (UE/SO MINLP flow part)**: `x s a = 0` whenever
`a.1.1 ∉ reachableNodes N.graph s.1`. -/
theorem fix_comFlow_unreachable_of_minlp (hunc : HasUncertaintyAssumptions N)
    (hreg : HasRegularCosts N)
    (h : IsUeMinlp N Mval Nval d f x τ y ∨ IsSoMinlp N Mval Nval d f x τ y)
    {s : ↥N.origins} {a : Arc N.graph} (hi : a.1.1 ∉ reachableNodes N.graph s.1) : x s a = 0 :=
  h.elim (fun hue ↦ fix_comFlow_unreachable_of_isAcyclic (hunc.nonneg hue.mem_uncertainty)
      hue.feasible (isAcyclic_of_isUeMinlp hreg hue s) hi)
    (fun hso ↦ fix_comFlow_unreachable_of_isAcyclic (hunc.nonneg hso.mem_uncertainty)
      hso.feasible (isAcyclic_of_isSoMinlp hreg hso s) hi)

/-- Zeroing `y` on arcs leaving unreachable nodes preserves UE MINLP feasibility when `Mval ≥ 0`. -/
theorem zeroUnreachable_preserves_ueMinlp (hunc : HasUncertaintyAssumptions N)
    (hreg : HasRegularCosts N) (hM : ∀ s a, 0 ≤ Mval s a) (h : IsUeMinlp N Mval Nval d f x τ y) :
    IsUeMinlp N Mval Nval d f x τ (zeroUnreachable N y) :=
  restrictBinary_preserves_ueMinlp hM h fun s a ↦ by
    by_cases ha : a.1.1 ∈ reachableNodes N.graph s.1
    · exact Or.inl (zeroUnreachable_apply_of_mem y ha)
    · exact Or.inr ⟨zeroUnreachable_apply_of_notMem y ha,
        fix_comFlow_unreachable_of_minlp hunc hreg (Or.inl h) ha⟩

/-- Zeroing `y` on arcs leaving unreachable nodes preserves UE MINLP optimality when `Mval ≥ 0`. -/
theorem zeroUnreachable_preserves_ueMinlpOptimal (hunc : HasUncertaintyAssumptions N)
    (hreg : HasRegularCosts N) (hM : ∀ s a, 0 ≤ Mval s a)
    (h : IsUeMinlpOptimal N Mval Nval d f x τ y) :
    IsUeMinlpOptimal N Mval Nval d f x τ (zeroUnreachable N y) :=
  isUeMinlpOptimal_iff.mpr
    ⟨zeroUnreachable_preserves_ueMinlp hunc hreg hM h.minlp, fun _ _ _ _ _ ↦ h.le_latency⟩

/-- Zeroing `y` on arcs leaving unreachable nodes preserves SO MINLP feasibility when `Mval ≥ 0`. -/
theorem zeroUnreachable_preserves_soMinlp (hunc : HasUncertaintyAssumptions N)
    (hreg : HasRegularCosts N) (hM : ∀ s a, 0 ≤ Mval s a) (h : IsSoMinlp N Mval Nval d f x τ y) :
    IsSoMinlp N Mval Nval d f x τ (zeroUnreachable N y) :=
  restrictBinary_preserves_soMinlp hM h fun s a ↦ by
    by_cases ha : a.1.1 ∈ reachableNodes N.graph s.1
    · exact Or.inl (zeroUnreachable_apply_of_mem y ha)
    · exact Or.inr ⟨zeroUnreachable_apply_of_notMem y ha,
        fix_comFlow_unreachable_of_minlp hunc hreg (Or.inr h) ha⟩

/-- Zeroing `y` on arcs leaving unreachable nodes preserves SO MINLP optimality when `Mval ≥ 0`. -/
theorem zeroUnreachable_preserves_soMinlpOptimal (hunc : HasUncertaintyAssumptions N)
    (hreg : HasRegularCosts N) (hM : ∀ s a, 0 ≤ Mval s a)
    (h : IsSoMinlpOptimal N Mval Nval d f x τ y) :
    IsSoMinlpOptimal N Mval Nval d f x τ (zeroUnreachable N y) :=
  isSoMinlpOptimal_iff.mpr
    ⟨zeroUnreachable_preserves_soMinlp hunc hreg hM h.minlp, fun _ _ _ _ _ ↦ h.le_latency⟩

private lemma comFlow_le_tightenedComFlowBound_of_isAcyclic (hd : ∀ k, 0 ≤ d k)
    (hf : IsFeasibleFlow N d f x) {s : ↥N.origins} (hacyc : (toAssignment N.graph (x s)).IsAcyclic)
    {Bs : N.graph.toSimpleGraphInclusive.BlockVertex} (hsB : s.1 ∈ (Bs : Set V))
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    (htB : ∀ k : ↥N.commodities, k.1.1 = s.1 → k.1.2 ∈ (Bt k : Set V)) (a : Arc N.graph) :
    x s a ≤ tightenedComFlowBound N Bs Bt d s a := by
  classical
  let g := toAssignment N.graph (x s)
  obtain ⟨D⟩ := nonempty_pathCycleDecomposition (nonneg_toAssignment_iff.mpr (hf.comFlow_nonneg s))
  let e₀ : N.graph.AdjHom a.1.1 a.1.2 := ⟨a.2⟩
  let actPaths := D.paths.filter fun p ↦ (⟨a.1.1, a.1.2, e₀⟩ : Σ u v, N.graph.AdjHom u v) ∈
    p.walk.arrows
  have hxa : x s a = (actPaths.map WeightedWalk.weight).sum := by
    calc x s a = g e₀ := (toAssignment_apply N.graph (x s) e₀).symm
      _ = D.pathAssignment e₀ := by rw [D.pathAssignment_eq_of_isAcyclic hacyc]
      _ = (D.paths.map fun p ↦ p.assignment e₀).sum := by
            simp only [D.pathAssignment_def, Pi.list_sum_apply, List.map_map, Function.comp_def]
      _ = (actPaths.map WeightedWalk.weight).sum :=
            list_sum_map_assignment_eq_sum_filter_weight e₀ D.paths D.isPath_walk
  have hp_loc : ∀ p ∈ actPaths, ∀ Bt' : N.graph.toSimpleGraphInclusive.BlockVertex,
      p.target ∈ (Bt' : Set V) → a ∈ commodityBlockArcs N.graph Bs Bt' := by
    intro p hp Bt' ht'
    obtain ⟨hpD, ha_mem⟩ := List.mem_filter.mp hp
    replace ha_mem : (⟨a.1.1, a.1.2, e₀⟩ : Σ u v, N.graph.AdjHom u v) ∈ p.walk.arrows :=
      of_decide_eq_true ha_mem
    have hsrc : p.source = s.1 := by
      by_contra hne
      have hneg := D.excessAt_source_neg p hpD
      rw [hf.excessAt_eq_neg_netDemand s p.source] at hneg
      linarith [netDemand_nonpos_of_ne N hd hne]
    have hwalk := D.isPath_walk p hpD
    rcases p with ⟨src, tgt, walk, wt⟩; dsimp at hsrc ht' hwalk ha_mem; subst hsrc
    have hne : a.1.1 ≠ a.1.2 := fun heq ↦ by
      obtain ⟨pL, pR, rfl⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha_mem
      have hnd := (ArrowWalk.isPath_def _).mp hwalk
      rw [ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp, ← List.singleton_append,
        ← List.append_assoc, @Quiver.Path.dropLast_append_end_eq V ⟨N.graph.AdjHom⟩ _ _ pL,
        List.nodup_append] at hnd
      exact hnd.2.2 _ (@Quiver.Path.end_mem_vertices V ⟨N.graph.AdjHom⟩ _ _ pL)
        _ (@Quiver.Path.start_mem_vertices V ⟨N.graph.AdjHom⟩ _ _ pR) heq
    obtain ⟨B, hB, ha1, ha2⟩ :=
      exists_isBlock_mem_blocksBetween_of_mem_arrows_isPath hwalk ha_mem hsB ht'
    exact mem_commodityBlockArcs_iff.mpr ⟨hne, B, hB, ha1, ha2⟩
  have hbound_t : ∀ t : V,
      ((actPaths.filter fun p ↦ p.target = t).map WeightedWalk.weight).sum ≤
        ∑ k : ↥N.commodities,
          if k.1 = (s.1, t) ∧ a ∈ commodityBlockArcs N.graph Bs (Bt k) then d k else 0 := fun t ↦ by
    rcases List.eq_nil_or_concat (actPaths.filter fun p ↦ p.target = t) with hnil | ⟨ps, p₀, hcon⟩
    · rw [hnil, List.map_nil, List.sum_nil]
      exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hd k; exact le_rfl]
    · have hp₀_mem : p₀ ∈ actPaths.filter fun p ↦ p.target = t := by
        rw [hcon, List.concat_eq_append]
        exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      obtain ⟨hp₀_act, hp₀_tgt⟩ := List.mem_filter.mp hp₀_mem
      have ht_eq : p₀.target = t := of_decide_eq_true hp₀_tgt
      have hfilt_eq : actPaths.filter (fun p ↦ p.target = t) =
          (D.paths.filter fun p ↦ p.target = t).filter fun p ↦
            (⟨a.1.1, a.1.2, e₀⟩ : Σ u v, N.graph.AdjHom u v) ∈ p.walk.arrows := by
        dsimp [actPaths]; rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun _ _ ↦ Bool.and_comm _ _
      have hsub_sum : ((actPaths.filter fun p ↦ p.target = t).map WeightedWalk.weight).sum ≤
          ((D.paths.filter fun p ↦ p.target = t).map WeightedWalk.weight).sum := by
        rw [hfilt_eq]
        exact list_sum_filter_weight_le _ _ fun q hq ↦
          (D.weight_pos_of_mem_paths q (List.mem_filter.mp hq).1).le
      have hexc_le : (excessAt g t)⁺ ≤ ∑ k : ↥N.commodities, if k.1 = (s.1, t) then d k else 0 := by
        rw [hf.excessAt_eq_neg_netDemand s t, netDemand_def]
        have hsup0 :
            0 ≤ (if t = s.1 then ∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0 else 0) := by
          split_ifs
          · exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hd k; exact le_rfl]
          · exact le_rfl
        exact max_le (by linarith)
          (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hd k; exact le_rfl])
      have hsum_eq : (∑ k : ↥N.commodities, if k.1 = (s.1, t) then d k else 0) =
          ∑ k : ↥N.commodities,
            if k.1 = (s.1, t) ∧ a ∈ commodityBlockArcs N.graph Bs (Bt k) then d k else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hkt : k.1 = (s.1, t)
        · have ht_k : p₀.target ∈ (Bt k : Set V) := by
            have hkt2 : k.1.2 = t := congrArg Prod.snd hkt
            rw [ht_eq, ← hkt2]; exact htB k (congrArg Prod.fst hkt)
          simp [hkt, hp_loc p₀ hp₀_act (Bt k) ht_k]
        · simp [hkt]
      exact hsub_sum.trans ((D.sum_weight_filter_target_eq_posPart t).trans_le
        (hexc_le.trans_eq hsum_eq))
  have hsum_comm : (∑ t : V, ∑ k : ↥N.commodities,
      if k.1 = (s.1, t) ∧ a ∈ commodityBlockArcs N.graph Bs (Bt k) then d k else 0) =
      tightenedComFlowBound N Bs Bt d s a := by
    rw [Finset.sum_comm, tightenedComFlowBound_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k.1.2]
    · rcases k with ⟨⟨u, w⟩, hk⟩; by_cases hu : u = s.1 <;> simp [hu]
    · intro t _ hne
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne (congrArg Prod.snd h.1).symm)
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  rw [hxa, list_sum_weight_eq_finset_sum_target actPaths, ← hsum_comm]
  exact Finset.sum_le_sum fun t _ ↦ hbound_t t

/-- **Proposition `prop:tightened-flow-bounds` for acyclic feasible flows**: if every origin
component `x s` is acyclic, then `0 ≤ x s a ≤ tightenedComFlowBound` and
`0 ≤ f a ≤ tightenedArcFlowBound`. -/
theorem tightened_flow_bounds_of_isAcyclic (hd : ∀ k, 0 ≤ d k) (hf : IsFeasibleFlow N d f x)
    (hacyc : ∀ s : ↥N.origins, (toAssignment N.graph (x s)).IsAcyclic)
    {Bs : ↥N.origins → N.graph.toSimpleGraphInclusive.BlockVertex}
    (hsB : ∀ s : ↥N.origins, s.1 ∈ (Bs s : Set V))
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    (htB : ∀ k : ↥N.commodities, k.1.2 ∈ (Bt k : Set V)) :
    (∀ s a, 0 ≤ x s a ∧ x s a ≤ tightenedComFlowBound N (Bs s) Bt d s a) ∧
      ∀ a, 0 ≤ f a ∧ f a ≤ tightenedArcFlowBound N Bs Bt d a := by
  refine ⟨fun s a ↦ ⟨hf.comFlow_nonneg s a,
    comFlow_le_tightenedComFlowBound_of_isAcyclic hd hf (hacyc s) (hsB s)
      (fun k _ ↦ htB k) a⟩, fun a ↦ ⟨hf.arcFlow_nonneg a, ?_⟩⟩
  rw [hf.flow_eq_sum a, tightenedArcFlowBound_def]
  exact Finset.sum_le_sum fun s _ ↦
    comFlow_le_tightenedComFlowBound_of_isAcyclic hd hf (hacyc s) (hsB s) (fun k _ ↦ htB k) a

/-- **Proposition `prop:tightened-flow-bounds` (User Equilibrium)**: every UE solution `(f, x)` for
`d ∈ N.uncertainty` satisfies `0 ≤ x s a ≤ tightenedComFlowBound` and
`0 ≤ f a ≤ tightenedArcFlowBound`. -/
theorem tightened_flow_bounds_ue (hunc : HasUncertaintyAssumptions N) (hreg : HasRegularCosts N)
    (hd : d ∈ N.uncertainty) (hue : IsUserEquilibrium N d f x)
    {Bs : ↥N.origins → N.graph.toSimpleGraphInclusive.BlockVertex}
    (hsB : ∀ s : ↥N.origins, s.1 ∈ (Bs s : Set V))
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    (htB : ∀ k : ↥N.commodities, k.1.2 ∈ (Bt k : Set V)) :
    (∀ s a, 0 ≤ x s a ∧ x s a ≤ tightenedComFlowBound N (Bs s) Bt d s a) ∧
      ∀ a, 0 ≤ f a ∧ f a ≤ tightenedArcFlowBound N Bs Bt d a :=
  tightened_flow_bounds_of_isAcyclic (hunc.nonneg hd) hue.feasible
    (isAcyclic_of_isUserEquilibrium hreg hue) hsB htB

/-- **Proposition `prop:tightened-flow-bounds` (System Optimum)**: every SO solution `(f, x)` for
`d ∈ N.uncertainty` satisfies `0 ≤ x s a ≤ tightenedComFlowBound` and
`0 ≤ f a ≤ tightenedArcFlowBound`. -/
theorem tightened_flow_bounds_so (hunc : HasUncertaintyAssumptions N) (hreg : HasRegularCosts N)
    (hd : d ∈ N.uncertainty) (hso : IsSystemOptimum N d f x)
    {Bs : ↥N.origins → N.graph.toSimpleGraphInclusive.BlockVertex}
    (hsB : ∀ s : ↥N.origins, s.1 ∈ (Bs s : Set V))
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    (htB : ∀ k : ↥N.commodities, k.1.2 ∈ (Bt k : Set V)) :
    (∀ s a, 0 ≤ x s a ∧ x s a ≤ tightenedComFlowBound N (Bs s) Bt d s a) ∧
      ∀ a, 0 ≤ f a ∧ f a ≤ tightenedArcFlowBound N Bs Bt d a :=
  tightened_flow_bounds_of_isAcyclic (hunc.nonneg hd) hso.feasible
    (isAcyclic_of_isSystemOptimum hreg hso) hsB htB

/-- Aggregate arc-flow bound from `prop:tightened-flow-bounds` directly for `f ∈ ueFlowSet N d`. -/
theorem arcFlow_le_tightenedArcFlowBound_of_mem_ueFlowSet (hunc : HasUncertaintyAssumptions N)
    (hreg : HasRegularCosts N) (hd : d ∈ N.uncertainty) (hf : f ∈ ueFlowSet N d)
    {Bs : ↥N.origins → N.graph.toSimpleGraphInclusive.BlockVertex}
    (hsB : ∀ s : ↥N.origins, s.1 ∈ (Bs s : Set V))
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    (htB : ∀ k : ↥N.commodities, k.1.2 ∈ (Bt k : Set V)) (a : Arc N.graph) :
    0 ≤ f a ∧ f a ≤ tightenedArcFlowBound N Bs Bt d a :=
  let ⟨_, hue⟩ := mem_ueFlowSet_iff.mp hf
  (tightened_flow_bounds_ue hunc hreg hd hue hsB htB).2 a

/-- Aggregate arc-flow bound from `prop:tightened-flow-bounds` directly for `f ∈ soFlowSet N d`. -/
theorem arcFlow_le_tightenedArcFlowBound_of_mem_soFlowSet (hunc : HasUncertaintyAssumptions N)
    (hreg : HasRegularCosts N) (hd : d ∈ N.uncertainty) (hf : f ∈ soFlowSet N d)
    {Bs : ↥N.origins → N.graph.toSimpleGraphInclusive.BlockVertex}
    (hsB : ∀ s : ↥N.origins, s.1 ∈ (Bs s : Set V))
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    (htB : ∀ k : ↥N.commodities, k.1.2 ∈ (Bt k : Set V)) (a : Arc N.graph) :
    0 ≤ f a ∧ f a ≤ tightenedArcFlowBound N Bs Bt d a :=
  let ⟨_, hso⟩ := mem_soFlowSet_iff.mp hf
  (tightened_flow_bounds_so hunc hreg hd hso hsB htB).2 a

end FiniteNetworkTightening

end Papers.arxiv_2608_18708
