module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Suguira, Kam-Fung Cheung, Michael
   G. H. Bell, Hitomi Nakanishi, Fumitaka Kurauchi, Supun Perera, Yogi Vidyattama, "Urban
   transit network design using spanning tree: A case study of Canberra transit network",
   arXiv:2604.15754, https://arxiv.org/abs/2604.15754. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Spanning-Tree Edge Swapping and Candidate-Link Bounds (`arXiv:2604.15754`, Section 2.2)

Formalizes the graph-theoretic foundations of the Link Swapping with Tabu Search algorithm from
Section 2.2 of Suguira et al. (`arXiv:2604.15754`, `spt_tabu_search.tex` lines 304–369):

1. **Two-component partition on edge deletion** (`lem:tree_divided_two_subnetworks`,
   `lem:subnetworks_disjoint`): deleting an edge `s(u, v)` of a spanning tree `T` disconnects
   `T` into two nonempty, vertex- and edge-disjoint induced subtrees on `T.bridgeReachSet u v`
   and `T.bridgeReachSet v u` partitioning `V` and `T.edgeSet \ {s(u, v)}`, and yields
   `(T.deleteEdges {s(u, v)}).ConnectedComponent ≃ Bool`.
2. **Subgraphs of a spanning tree** (`lem:subgraph_of_tree_is_tree`): every subgraph of a tree is
   acyclic, and every *connected* subgraph (or connected induced subgraph) of a tree is itself a
   tree with `|E| + 1 = |V|`. A counterexample on `pathGraph 3` demonstrates why connectedness is
   required.
3. **Edge-swap tree preservation** (`lem:connected_graph_is_tree`, `prop:swapping_procedure`):
   `swapEdgeGraph T u v b₁ b₂ = (T.deleteEdges {s(u, v)}) ⊔ SimpleGraph.edge b₁ b₂` is a tree
   whenever `b₁ ∈ T.bridgeReachSet u v` and `b₂ ∈ T.bridgeReachSet v u`, lifting to
   `G.SpanningTree` and `G.IsSpanningTree` when `G.Adj b₁ b₂`.
4. **Candidate-link counts and quadratic maximum**
   (`eq:number_of_links_to_reconnect_subnetworks`, `lem:max_number_of_links`,
   `eq:number_of_swapping_link_pairs`): exact product `K_a = |V₁| * |V₂|`, the sharp bound
   `C(n - k, 1) * C(k, 1) ≤ ⌊n/2⌋ * ⌈n/2⌉` attained iff `k = ⌊n/2⌋` or `k = ⌈n/2⌉`, and the
   total swap-pair count `l_T`.

## Main declarations

- `Papers.arxiv_2604_15754.tree_deleteEdge_not_connected`,
  `Papers.arxiv_2604_15754.tree_deleteEdge_partition`,
  `Papers.arxiv_2604_15754.equivBool_connectedComponent_deleteEdge`,
  `Papers.arxiv_2604_15754.card_connectedComponent_deleteEdge_eq_two`
- `Papers.arxiv_2604_15754.subgraph_of_isTree_isAcyclic`,
  `Papers.arxiv_2604_15754.connected_subgraph_isSubtree_of_isTree`,
  `Papers.arxiv_2604_15754.card_edgeFinset_connected_subgraph_of_isTree`,
  `Papers.arxiv_2604_15754.connected_induce_isTree_of_isTree`,
  `Papers.arxiv_2604_15754.disconnected_subgraph_not_isTree_counterexample`
- `Papers.arxiv_2604_15754.swapEdgeGraph`, `Papers.arxiv_2604_15754.isTree_swapEdgeGraph`,
  `Papers.arxiv_2604_15754.swapSpanningTree`,
  `Papers.arxiv_2604_15754.isSpanningTree_swap_finset`,
  `Papers.arxiv_2604_15754.swapping_procedure_prop`
- `Papers.arxiv_2604_15754.choose_one_mul_choose_one_le_floor_ceil`,
  `Papers.arxiv_2604_15754.choose_one_mul_choose_one_eq_iff`,
  `Papers.arxiv_2604_15754.card_cut_pairs_eq`,
  `Papers.arxiv_2604_15754.card_cut_pairs_le_max`,
  `Papers.arxiv_2604_15754.totalSwapPairsCount`,
  `Papers.arxiv_2604_15754.totalSwapPairsCount_le`

## Formalization Notes

- `lem:subgraph_of_tree_is_tree` (`spt_tabu_search.tex` line 315) omits the connectedness
  hypothesis; formalized with connectedness (and general acyclicity), with counterexample
  `disconnected_subgraph_not_isTree_counterexample`.
-/

public section

namespace Papers.arxiv_2604_15754

open SimpleGraph

/-! ### Section 1: Deletion of an Edge from a Spanning Tree (`lem:tree_divided_two_subnetworks`,
`lem:subnetworks_disjoint`) -/

section EdgeDeletion

variable {V : Type*} {T : SimpleGraph V}

/-- Deleting an edge `s(u, v)` from a tree `T` disconnects `u` and `v` and produces a
non-connected graph (`lem:tree_divided_two_subnetworks`). -/
theorem tree_deleteEdge_not_connected (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    ¬ (T.deleteEdges {s(u, v)}).Reachable u v ∧
      ¬ (T.deleteEdges {s(u, v)}).Connected := by
  have hbr : T.IsBridge s(u, v) := hT.isBridge_of_adj hadj
  have hnreach : ¬ (T.deleteEdges {s(u, v)}).Reachable u v := isBridge_iff.mp hbr
  exact ⟨hnreach, fun hc ↦ hnreach (hc u v)⟩

/-- Deleting an edge `s(u, v)` from a tree `T` partitions the vertex set `V` into the two
nonempty, disjoint vertex sets `T.bridgeReachSet u v` and `T.bridgeReachSet v u`, each inducing a
tree whose edge sets are disjoint and cover `T.edgeSet \ {s(u, v)}`
(`lem:tree_divided_two_subnetworks`, `lem:subnetworks_disjoint`). -/
theorem tree_deleteEdge_partition (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    (T.bridgeReachSet u v).Nonempty ∧
      (T.bridgeReachSet v u).Nonempty ∧
      Disjoint (T.bridgeReachSet u v) (T.bridgeReachSet v u) ∧
      T.bridgeReachSet u v ∪ T.bridgeReachSet v u = Set.univ ∧
      (T.induce (T.bridgeReachSet u v)).IsTree ∧
      (T.induce (T.bridgeReachSet v u)).IsTree ∧
      Disjoint
        (Sym2.map Subtype.val '' (T.induce (T.bridgeReachSet u v)).edgeSet)
        (Sym2.map Subtype.val '' (T.induce (T.bridgeReachSet v u)).edgeSet) ∧
      Sym2.map Subtype.val '' (T.induce (T.bridgeReachSet u v)).edgeSet ∪
        Sym2.map Subtype.val '' (T.induce (T.bridgeReachSet v u)).edgeSet =
        T.edgeSet \ {s(u, v)} := by
  have hbr : T.IsBridge s(u, v) := hT.isBridge_of_adj hadj
  have hdisj := hbr.disjoint_bridgeReachSet
  have hunion := hT.connected.preconnected.bridgeReachSet_union_swap u v
  refine ⟨T.bridgeReachSet_nonempty u v, T.bridgeReachSet_nonempty v u, hdisj, hunion,
    hT.isTree_induce_bridgeReachSet u v, hT.isTree_induce_bridgeReachSet v u, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro e ⟨e₁, _, rfl⟩ ⟨e₂, _, heq⟩
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    simp only [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨hac, _⟩ | ⟨had, _⟩
    · exact Set.disjoint_left.mp hdisj a.2 (by rw [← hac]; exact c.2)
    · exact Set.disjoint_left.mp hdisj b.2 (by rw [← had]; exact c.2)
  · ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Set.mem_union, Set.mem_image, Set.mem_sdiff, mem_edgeSet,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨e', he', heq⟩ | ⟨e', he', heq⟩)
      · induction e' using Sym2.ind with | _ a b =>
        simp only [mem_edgeSet, comap_adj, Function.Embedding.coe_subtype] at he'
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        have hadj_xy : T.Adj x y := by
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he'
          · exact he'.symm
        have hx : x ∈ T.bridgeReachSet u v := by
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact a.2; exact b.2]
        have hy : y ∈ T.bridgeReachSet u v := by
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact b.2; exact a.2]
        refine ⟨hadj_xy, fun hs ↦ hbr.notMem_bridgeReachSet ?_⟩
        have hv : v ∈ s(x, y) := by rw [hs]; exact Sym2.mem_mk_right u v
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
      · induction e' using Sym2.ind with | _ a b =>
        simp only [mem_edgeSet, comap_adj, Function.Embedding.coe_subtype] at he'
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        have hadj_xy : T.Adj x y := by
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he'
          · exact he'.symm
        have hx : x ∈ T.bridgeReachSet v u := by
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact a.2; exact b.2]
        have hy : y ∈ T.bridgeReachSet v u := by
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact b.2; exact a.2]
        refine ⟨hadj_xy, fun hs ↦ hbr.notMem_bridgeReachSet_swap ?_⟩
        have hu : u ∈ s(x, y) := by rw [hs]; exact Sym2.mem_mk_left u v
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
    · rintro ⟨hadj_xy, hne⟩
      rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap u v x with hx | hx
      · have hy : y ∈ T.bridgeReachSet u v := (hadj_xy.mem_bridgeReachSet_iff hne).mp hx
        exact Or.inl ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hadj_xy, by simp⟩
      · have hne' : s(x, y) ≠ s(v, u) := by rwa [Sym2.eq_swap (a := v)]
        have hy : y ∈ T.bridgeReachSet v u := (hadj_xy.mem_bridgeReachSet_iff hne').mp hx
        exact Or.inr ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hadj_xy, by simp⟩

/-- Explicit equivalence between the connected components of `T.deleteEdges {s(u, v)}` and `Bool`,
sending vertices in `T.bridgeReachSet u v` to `true` and vertices in `T.bridgeReachSet v u` to
`false`. -/
noncomputable def equivBool_connectedComponent_deleteEdge (hT : T.IsTree) {u v : V}
    (hadj : T.Adj u v) : (T.deleteEdges {s(u, v)}).ConnectedComponent ≃ Bool := by
  classical
  have hbr : T.IsBridge s(u, v) := hT.isBridge_of_adj hadj
  refine
    { toFun := ConnectedComponent.lift (fun x ↦ decide (x ∈ T.bridgeReachSet u v))
        fun x y p _ ↦ ?_
      invFun := fun b ↦
        if b then (T.deleteEdges {s(u, v)}).connectedComponentMk u
        else (T.deleteEdges {s(u, v)}).connectedComponentMk v
      left_inv := ?_
      right_inv := ?_ }
  · have hreach : (T.deleteEdges {s(u, v)}).Reachable x y := ⟨p⟩
    have hiff : x ∈ T.bridgeReachSet u v ↔ y ∈ T.bridgeReachSet u v := by
      simp only [mem_bridgeReachSet]
      exact ⟨fun hx ↦ hx.trans hreach, fun hy ↦ hy.trans hreach.symm⟩
    simp [hiff]
  · intro c
    refine c.ind (fun x ↦ ?_)
    simp only [ConnectedComponent.lift_mk]
    by_cases hx : x ∈ T.bridgeReachSet u v
    · simp only [hx, decide_true, ↓reduceIte, ConnectedComponent.eq]
      exact mem_bridgeReachSet.mp hx
    · have hxv : x ∈ T.bridgeReachSet v u :=
        (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr x).mpr hx
      simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, ConnectedComponent.eq]
      rw [mem_bridgeReachSet, Sym2.eq_swap] at hxv
      exact hxv
  · intro b
    cases b
    · have hnv : v ∉ T.bridgeReachSet u v := hbr.notMem_bridgeReachSet
      simp only [Bool.false_eq_true, ↓reduceIte, ConnectedComponent.lift_mk,
        decide_eq_false_iff_not]
      exact hnv
    · simp

/-- Deleting an edge `s(u, v)` from a tree `T` produces exactly `2` connected components
(`lem:tree_divided_two_subnetworks`). -/
theorem card_connectedComponent_deleteEdge_eq_two (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    Nat.card (T.deleteEdges {s(u, v)}).ConnectedComponent = 2 := by
  rw [Nat.card_congr (equivBool_connectedComponent_deleteEdge hT hadj)]
  simp

end EdgeDeletion

/-! ### Section 2: Subgraphs of a Spanning Tree (`lem:subgraph_of_tree_is_tree`) -/

section SubgraphsOfTrees

variable {V : Type*} {T : SimpleGraph V}

/-- Every subgraph of a tree `T` is acyclic. -/
theorem subgraph_of_isTree_isAcyclic (hT : T.IsTree) (H : T.Subgraph) : H.coe.IsAcyclic :=
  hT.isAcyclic.subgraph H

/-- Every *connected* subgraph of a tree `T` is a subtree, i.e., `H.coe.IsTree`
(repaired `lem:subgraph_of_tree_is_tree`). -/
theorem connected_subgraph_isSubtree_of_isTree (hT : T.IsTree) {H : T.Subgraph}
    (hconn : H.Connected) : H.IsSubtree :=
  (H.isSubtree_iff_connected_of_isAcyclic hT.isAcyclic).mpr hconn

/-- Every finite *connected* subgraph `H` of a tree `T` satisfies `|E(H)| + 1 = |V(H)|`, matching
the counting argument in the proof of `lem:subgraph_of_tree_is_tree`. -/
theorem card_edgeFinset_connected_subgraph_of_isTree (hT : T.IsTree) {H : T.Subgraph}
    (hconn : H.Connected) [Fintype H.verts] [Fintype H.coe.edgeSet] :
    H.coe.edgeFinset.card + 1 = Fintype.card H.verts :=
  (connected_subgraph_isSubtree_of_isTree hT hconn).isTree.card_edgeFinset

/-- Every connected induced subgraph of a tree `T` is a tree. -/
theorem connected_induce_isTree_of_isTree (hT : T.IsTree) {S : Set V}
    (hconn : (T.induce S).Connected) : (T.induce S).IsTree :=
  ⟨hconn, hT.isAcyclic.induce S⟩

/-- Counterexample showing that the literal statement of `lem:subgraph_of_tree_is_tree` without a
connectedness hypothesis fails: on `pathGraph 3` (which is a tree), the spanning edgeless subgraph
`(⊤ : (pathGraph 3).Subgraph).deleteEdges (pathGraph 3).edgeSet` is a valid subgraph that is not
a tree. -/
theorem disconnected_subgraph_not_isTree_counterexample :
    (pathGraph 3).IsTree ∧
      ∃ H : (pathGraph 3).Subgraph, H.verts = Set.univ ∧ ¬ H.coe.IsTree := by
  refine ⟨isTree_pathGraph.mpr (by decide),
    (⊤ : (pathGraph 3).Subgraph).deleteEdges (pathGraph 3).edgeSet, by simp, fun h ↦ ?_⟩
  have hreach := h.connected ⟨0, by simp⟩ ⟨2, by simp⟩
  obtain ⟨p⟩ := hreach
  cases p with
  | @cons _ b _ hadj _ =>
    rw [Subgraph.coe_adj, Subgraph.deleteEdges_adj] at hadj
    exact hadj.2 ((pathGraph 3).mem_edgeSet.mpr hadj.1)

end SubgraphsOfTrees

/-! ### Section 3: Link Swapping Preserves Spanning Trees (`lem:connected_graph_is_tree`,
`prop:swapping_procedure`) -/

section EdgeSwap

variable {V : Type*} {T : SimpleGraph V}

/-- The graph obtained from `T` by deleting the edge `s(u, v)` and inserting the edge
`s(b₁, b₂)`. -/
@[expose] def swapEdgeGraph (T : SimpleGraph V) (u v b₁ b₂ : V) : SimpleGraph V :=
  (T.deleteEdges {s(u, v)}) ⊔ SimpleGraph.edge b₁ b₂

/-- Definitional formula for `swapEdgeGraph`. -/
theorem swapEdgeGraph_def (T : SimpleGraph V) (u v b₁ b₂ : V) :
    swapEdgeGraph T u v b₁ b₂ = (T.deleteEdges {s(u, v)}) ⊔ SimpleGraph.edge b₁ b₂ :=
  rfl

/-- Adjacency characterization for `swapEdgeGraph`. -/
@[simp, grind =]
theorem swapEdgeGraph_adj (T : SimpleGraph V) (u v b₁ b₂ x y : V) :
    (swapEdgeGraph T u v b₁ b₂).Adj x y ↔
      (T.Adj x y ∧ s(x, y) ≠ s(u, v)) ∨ (x ≠ y ∧ s(x, y) = s(b₁, b₂)) := by
  simp only [swapEdgeGraph_def, sup_adj, deleteEdges_adj, edge_adj]
  constructor
  · rintro (h | ⟨h, hne⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hne, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  · rintro (h | ⟨hne, h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨?_, hne⟩
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩

/-- Decidability of adjacency for `swapEdgeGraph`. -/
instance instDecidableRelSwapEdgeGraphAdj (T : SimpleGraph V) [DecidableEq V]
    [DecidableRel T.Adj] (u v b₁ b₂ : V) :
    DecidableRel (swapEdgeGraph T u v b₁ b₂).Adj :=
  inferInstanceAs <| DecidableRel ((T.deleteEdges {s(u, v)}) ⊔ SimpleGraph.edge b₁ b₂).Adj

/-- If `T ≤ G` and `G.Adj b₁ b₂`, then `swapEdgeGraph T u v b₁ b₂ ≤ G`. -/
theorem swapEdgeGraph_le_of_adj {G : SimpleGraph V} (hTG : T ≤ G) {u v b₁ b₂ : V}
    (hb : G.Adj b₁ b₂) : swapEdgeGraph T u v b₁ b₂ ≤ G :=
  sup_le ((deleteEdges_le _).trans hTG) (by rw [edge_le_iff]; exact Or.inr hb)

/-- Edge set of `swapEdgeGraph T u v b₁ b₂` when `b₁ ≠ b₂`. -/
theorem edgeSet_swapEdgeGraph (T : SimpleGraph V) {u v b₁ b₂ : V} (hb : b₁ ≠ b₂) :
    (swapEdgeGraph T u v b₁ b₂).edgeSet = insert s(b₁, b₂) (T.edgeSet \ {s(u, v)}) := by
  rw [swapEdgeGraph_def, edgeSet_sup, edgeSet_deleteEdges, edgeSet_edge_of_ne hb, Set.union_comm,
    Set.insert_eq]

/-- Reconnecting across the bridge cut `(T.bridgeReachSet u v, T.bridgeReachSet v u)` preserves
acyclicity (`lem:connected_graph_is_tree`). -/
theorem isAcyclic_swapEdgeGraph (hT : T.IsTree) {u v b₁ b₂ : V} (hadj : T.Adj u v)
    (hb₁ : b₁ ∈ T.bridgeReachSet u v) (hb₂ : b₂ ∈ T.bridgeReachSet v u) :
    (swapEdgeGraph T u v b₁ b₂).IsAcyclic := by
  have hbr : T.IsBridge s(u, v) := hT.isBridge_of_adj hadj
  have hdisj := hbr.disjoint_bridgeReachSet
  have hnreach : ¬ (T.deleteEdges {s(u, v)}).Reachable b₁ b₂ := by
    intro hreach
    have h1 : b₂ ∈ T.bridgeReachSet u v :=
      mem_bridgeReachSet.mpr ((mem_bridgeReachSet.mp hb₁).trans hreach)
    exact Set.disjoint_left.mp hdisj h1 hb₂
  rw [swapEdgeGraph_def]
  exact (hT.isAcyclic.anti (deleteEdges_le _)).sup_edge_of_not_reachable hnreach

/-- Reconnecting across the bridge cut `(T.bridgeReachSet u v, T.bridgeReachSet v u)` yields a
connected graph (`lem:connected_graph_is_tree`). -/
theorem connected_swapEdgeGraph (hT : T.IsTree) {u v b₁ b₂ : V} (hadj : T.Adj u v)
    (hb₁ : b₁ ∈ T.bridgeReachSet u v) (hb₂ : b₂ ∈ T.bridgeReachSet v u) :
    (swapEdgeGraph T u v b₁ b₂).Connected := by
  have hbr : T.IsBridge s(u, v) := hT.isBridge_of_adj hadj
  have hdisj := hbr.disjoint_bridgeReachSet
  have hne : b₁ ≠ b₂ := fun h ↦ Set.disjoint_left.mp hdisj hb₁ (h ▸ hb₂)
  have hb_adj : (swapEdgeGraph T u v b₁ b₂).Adj b₁ b₂ :=
    (swapEdgeGraph_adj T u v b₁ b₂ b₁ b₂).mpr (Or.inr ⟨hne, rfl⟩)
  have hsub : T.deleteEdges {s(u, v)} ≤ swapEdgeGraph T u v b₁ b₂ := le_sup_left
  refine (connected_iff_exists_forall_reachable _).mpr ⟨b₁, fun x ↦ ?_⟩
  rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap u v x with hx | hx
  · have hr1 : (T.deleteEdges {s(u, v)}).Reachable b₁ x :=
      reachable_deleteEdges_of_mem_bridgeReachSet hb₁ hx
    exact hr1.mono hsub
  · have hr2 : (T.deleteEdges {s(u, v)}).Reachable b₂ x := by
      rw [mem_bridgeReachSet, Sym2.eq_swap] at hb₂ hx
      exact hb₂.symm.trans hx
    exact hb_adj.reachable.trans (hr2.mono hsub)

/-- **Lemma 4 (`lem:connected_graph_is_tree`)**: deleting an edge `s(u, v)` from a tree `T` and
connecting a vertex `b₁ ∈ T.bridgeReachSet u v` to a vertex `b₂ ∈ T.bridgeReachSet v u` produces
a tree `swapEdgeGraph T u v b₁ b₂`. -/
theorem isTree_swapEdgeGraph (hT : T.IsTree) {u v b₁ b₂ : V} (hadj : T.Adj u v)
    (hb₁ : b₁ ∈ T.bridgeReachSet u v) (hb₂ : b₂ ∈ T.bridgeReachSet v u) :
    (swapEdgeGraph T u v b₁ b₂).IsTree :=
  ⟨connected_swapEdgeGraph hT hadj hb₁ hb₂, isAcyclic_swapEdgeGraph hT hadj hb₁ hb₂⟩

/-- On a finite vertex type, `swapEdgeGraph T u v b₁ b₂` has `|V| - 1` edges, matching the
edge-count verification in the proof of `lem:connected_graph_is_tree`. -/
theorem card_edgeFinset_swapEdgeGraph [Fintype V] (hT : T.IsTree) {u v b₁ b₂ : V}
    (hadj : T.Adj u v) (hb₁ : b₁ ∈ T.bridgeReachSet u v) (hb₂ : b₂ ∈ T.bridgeReachSet v u)
    [Fintype (swapEdgeGraph T u v b₁ b₂).edgeSet] :
    (swapEdgeGraph T u v b₁ b₂).edgeFinset.card + 1 = Fintype.card V :=
  (isTree_swapEdgeGraph hT hadj hb₁ hb₂).card_edgeFinset

/-- Bundled `G.SpanningTree` obtained by swapping an edge `s(u, v)` of `T` for an edge
`G.Adj b₁ b₂` crossing the induced cut `(T.bridgeReachSet u v, T.bridgeReachSet v u)`. -/
@[expose] def swapSpanningTree {G : SimpleGraph V} (T : G.SpanningTree) {u v b₁ b₂ : V}
    (hadj : T.toSimpleGraph.Adj u v) (hbG : G.Adj b₁ b₂)
    (hb₁ : b₁ ∈ T.toSimpleGraph.bridgeReachSet u v)
    (hb₂ : b₂ ∈ T.toSimpleGraph.bridgeReachSet v u) : G.SpanningTree where
  toSimpleGraph := swapEdgeGraph T.toSimpleGraph u v b₁ b₂
  le := swapEdgeGraph_le_of_adj T.le hbG
  isTree := isTree_swapEdgeGraph T.isTree hadj hb₁ hb₂

@[simp, grind =]
theorem swapSpanningTree_toSimpleGraph {G : SimpleGraph V} (T : G.SpanningTree) {u v b₁ b₂ : V}
    (hadj : T.toSimpleGraph.Adj u v) (hbG : G.Adj b₁ b₂)
    (hb₁ : b₁ ∈ T.toSimpleGraph.bridgeReachSet u v)
    (hb₂ : b₂ ∈ T.toSimpleGraph.bridgeReachSet v u) :
    (swapSpanningTree T hadj hbG hb₁ hb₂).toSimpleGraph =
      swapEdgeGraph T.toSimpleGraph u v b₁ b₂ :=
  rfl

/-- Bridge to `PaperLib.Optimization.Combinatorial.SpanningTree`: `Finset`-level swap
`(T.erase s(u, v)) ∪ {s(b₁, b₂)}` preserves `G.IsSpanningTree` when `b₁, b₂` lie on opposite
sides of `s(u, v)` (`lem:connected_graph_is_tree`). -/
theorem isSpanningTree_swap_finset [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {T : Finset (Sym2 V)} (hT : G.IsSpanningTree T) {u v b₁ b₂ : V}
    (huv : s(u, v) ∈ T) (hbG : G.Adj b₁ b₂)
    (hb₁ : b₁ ∈ (fromEdgeSet (T : Set (Sym2 V))).bridgeReachSet u v)
    (hb₂ : b₂ ∈ (fromEdgeSet (T : Set (Sym2 V))).bridgeReachSet v u) :
    G.IsSpanningTree (((T.erase s(u, v)) ∪ {s(b₁, b₂)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
  have := Fintype.ofFinite V
  have hedgeT : (fromEdgeSet (T : Set (Sym2 V))).edgeSet = (T : Set (Sym2 V)) := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left.mpr
      (Set.disjoint_left.mpr fun _ he ↦ G.not_isDiag_of_mem_edgeSet (hT.1 he))]
  by_cases hmem : s(b₁, b₂) ∈ T
  · have hbr := hT.2.isBridge_of_adj (by
      rw [← mem_edgeSet, hedgeT]; exact huv)
    have hnot : s(b₁, b₂) ∉ (T : Set (Sym2 V)) \ {s(u, v)} := by
      have hadjT : (fromEdgeSet (T : Set (Sym2 V))).Adj b₁ b₂ := by
        rw [← mem_edgeSet, hedgeT]; exact hmem
      intro hdiff
      have hne : s(b₁, b₂) ≠ s(u, v) := hdiff.2
      have hb₂' := (hadjT.mem_bridgeReachSet_iff hne).mp hb₁
      exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet hb₂' hb₂
    have heq : s(b₁, b₂) = s(u, v) := by
      by_contra hne
      exact hnot ⟨hmem, hne⟩
    have hins : ((T.erase s(u, v) ∪ {s(b₁, b₂)} : Finset (Sym2 V)) : Set (Sym2 V)) = T := by
      rw [heq]
      ext e
      simp only [Finset.coe_union, Finset.coe_erase, Finset.coe_singleton, Set.mem_union,
        Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
      constructor
      · rintro (⟨h, _⟩ | rfl) <;> [exact h; exact huv]
      · intro h
        by_cases h' : e = s(u, v)
        · exact Or.inr h'
        · exact Or.inl ⟨h, h'⟩
    rwa [hins]
  · have hcr : s(b₁, b₂).Crosses ((fromEdgeSet (T : Set (Sym2 V))).edgeSide u v) := by
      rw [Sym2.crosses_mk_iff]
      refine Or.inl ⟨?_, ?_⟩
      · have hb₁' : b₁ ∈ ((fromEdgeSet (T : Set (Sym2 V))).edgeSide u v : Set V) := by
          rw [coe_edgeSide_eq_bridgeReachSet]; exact hb₁
        exact Finset.mem_coe.mp hb₁'
      · have hbr := hT.2.isBridge_of_adj (by
          rw [← mem_edgeSet, hedgeT]; exact huv)
        have hnot : b₂ ∉ (fromEdgeSet (T : Set (Sym2 V))).bridgeReachSet u v :=
          Set.disjoint_left.mp hbr.disjoint_bridgeReachSet.symm hb₂
        have hnot' : b₂ ∉ ((fromEdgeSet (T : Set (Sym2 V))).edgeSide u v : Set V) := by
          rw [coe_edgeSide_eq_bridgeReachSet]; exact hnot
        exact fun h ↦ hnot' (Finset.mem_coe.mpr h)
    have hres := hT.sdiff_singleton_union_singleton_of_crosses_edgeSide huv (G.mem_edgeSet.mpr hbG)
      hmem hcr
    rwa [← Finset.sdiff_singleton_eq_erase]

/-- **Proposition 1 (`prop:swapping_procedure`)**: Removing an edge `s(u, v)` from a spanning
tree `T` partitions `V` into two disjoint induced trees (`T.bridgeReachSet u v` and
`T.bridgeReachSet v u`), and adding any edge `s(b₁, b₂)` connecting a node in one subnetwork to
a node in the other yields a spanning tree (`swapEdgeGraph T u v b₁ b₂`). -/
theorem swapping_procedure_prop {G : SimpleGraph V} (T : G.SpanningTree) {u v : V}
    (hadj : T.toSimpleGraph.Adj u v) :
    Disjoint (T.toSimpleGraph.bridgeReachSet u v) (T.toSimpleGraph.bridgeReachSet v u) ∧
      T.toSimpleGraph.bridgeReachSet u v ∪ T.toSimpleGraph.bridgeReachSet v u = Set.univ ∧
      (T.toSimpleGraph.induce (T.toSimpleGraph.bridgeReachSet u v)).IsTree ∧
      (T.toSimpleGraph.induce (T.toSimpleGraph.bridgeReachSet v u)).IsTree ∧
      ∀ {b₁ b₂ : V}, G.Adj b₁ b₂ →
        b₁ ∈ T.toSimpleGraph.bridgeReachSet u v →
        b₂ ∈ T.toSimpleGraph.bridgeReachSet v u →
        (swapEdgeGraph T.toSimpleGraph u v b₁ b₂) ≤ G ∧
          (swapEdgeGraph T.toSimpleGraph u v b₁ b₂).IsTree := by
  have hpart := tree_deleteEdge_partition T.isTree hadj
  refine ⟨hpart.2.2.1, hpart.2.2.2.1, hpart.2.2.2.2.1, hpart.2.2.2.2.2.1, ?_⟩
  intro b₁ b₂ hbG hb₁ hb₂
  exact ⟨swapEdgeGraph_le_of_adj T.le hbG, isTree_swapEdgeGraph T.isTree hadj hb₁ hb₂⟩

end EdgeSwap

/-! ### Section 4: Counting Candidate Swapping Links (`eq:number_of_links_to_reconnect_subnetworks`,
`lem:max_number_of_links`, `eq:number_of_swapping_link_pairs`) -/

section CandidateCounts

variable {V : Type*} {T : SimpleGraph V}

/-- **Lemma 5 (`lem:max_number_of_links`)**: for all `n k : ℕ`,
`C(n - k, 1) * C(k, 1) ≤ ⌊n / 2⌋ * ⌈n / 2⌉`. -/
theorem choose_one_mul_choose_one_le_floor_ceil (n k : ℕ) :
    Nat.choose (n - k) 1 * Nat.choose k 1 ≤ (n / 2) * ((n + 1) / 2) := by
  simp only [Nat.choose_one_right]
  by_cases hkn : k ≤ n
  · zify [hkn]
    rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hq1 : (n : ℤ) / 2 = q := by omega
      have hq2 : ((n : ℤ) + 1) / 2 = q := by omega
      have hnq : (n : ℤ) = q + q := by omega
      rw [hq1, hq2, hnq]
      have hsq : 0 ≤ ((k : ℤ) - (q : ℤ)) ^ 2 := sq_nonneg _
      nlinarith
    · have hq1 : (n : ℤ) / 2 = q := by omega
      have hq2 : ((n : ℤ) + 1) / 2 = q + 1 := by omega
      have hnq : (n : ℤ) = 2 * q + 1 := by omega
      rw [hq1, hq2, hnq]
      have hdiff : 0 ≤ ((k : ℤ) - (q : ℤ)) * ((k : ℤ) - ((q : ℤ) + 1)) := by
        rcases le_or_gt (k : ℤ) (q : ℤ) with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        · exact mul_nonneg (by omega) (by omega)
      nlinarith
  · have hsub : n - k = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hkn)
    simp [hsub]

/-- Lemma 5 attainment: equality holds at both `k = ⌊n / 2⌋` and `k = ⌈n / 2⌉`. -/
theorem choose_one_mul_choose_one_eq_max_at_floor_and_ceil (n : ℕ) :
    Nat.choose (n - n / 2) 1 * Nat.choose (n / 2) 1 = (n / 2) * ((n + 1) / 2) ∧
      Nat.choose (n - (n + 1) / 2) 1 * Nat.choose ((n + 1) / 2) 1 = (n / 2) * ((n + 1) / 2) := by
  simp only [Nat.choose_one_right]
  rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq1 : n / 2 = q := by omega
    have hq2 : (n + 1) / 2 = q := by omega
    rw [hq1, hq2]
    have hsub : n - q = q := by omega
    rw [hsub]
    exact ⟨rfl, rfl⟩
  · have hq1 : n / 2 = q := by omega
    have hq2 : (n + 1) / 2 = q + 1 := by omega
    rw [hq1, hq2]
    have hsub1 : n - q = q + 1 := by omega
    have hsub2 : n - (q + 1) = q := by omega
    rw [hsub1, hsub2]
    exact ⟨mul_comm _ _, rfl⟩

/-- Lemma 5 characterization for `k ≤ n`: equality holds iff `k = ⌊n / 2⌋` or `k = ⌈n / 2⌉`. -/
theorem choose_one_mul_choose_one_eq_iff {n k : ℕ} (hk : k ≤ n) :
    Nat.choose (n - k) 1 * Nat.choose k 1 = (n / 2) * ((n + 1) / 2) ↔
      k = n / 2 ∨ k = (n + 1) / 2 := by
  constructor
  · intro heq
    simp only [Nat.choose_one_right] at heq
    zify [hk] at heq
    rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hq1 : n / 2 = q := by omega
      have hq2 : (n + 1) / 2 = q := by omega
      have hq1z : (n : ℤ) / 2 = q := by omega
      have hq2z : ((n : ℤ) + 1) / 2 = q := by omega
      have hnq : (n : ℤ) = q + q := by omega
      rw [hq1z, hq2z, hnq] at heq
      rw [hq1, hq2]
      have hsq : ((k : ℤ) - (q : ℤ)) ^ 2 = 0 := by nlinarith
      have hkq : (k : ℤ) - (q : ℤ) = 0 := sq_eq_zero_iff.mp hsq
      omega
    · have hq1 : n / 2 = q := by omega
      have hq2 : (n + 1) / 2 = q + 1 := by omega
      have hq1z : (n : ℤ) / 2 = q := by omega
      have hq2z : ((n : ℤ) + 1) / 2 = q + 1 := by omega
      have hnq : (n : ℤ) = 2 * q + 1 := by omega
      rw [hq1z, hq2z, hnq] at heq
      rw [hq1, hq2]
      have hmul : ((k : ℤ) - (q : ℤ)) * ((k : ℤ) - ((q : ℤ) + 1)) = 0 := by nlinarith
      rcases mul_eq_zero.mp hmul with h1 | h2 <;> omega
  · rintro (rfl | rfl)
    · exact (choose_one_mul_choose_one_eq_max_at_floor_and_ceil n).1
    · exact (choose_one_mul_choose_one_eq_max_at_floor_and_ceil n).2

/-- **Equation (12)** (`eq:number_of_links_to_reconnect_subnetworks`): the number of candidate
reconnecting pairs `(b₁, b₂) ∈ V₁ × V₂` across the edge cut of `s(u, v)` equals `|V₁| * |V₂|`
and equals `(Fintype.card V - |V₁|) * |V₁|`. -/
theorem card_cut_pairs_eq [Fintype V] (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    ((Set.toFinite (T.bridgeReachSet u v)).toFinset ×ˢ
        (Set.toFinite (T.bridgeReachSet v u)).toFinset).card =
      (T.bridgeReachSet u v).ncard * (T.bridgeReachSet v u).ncard ∧
      (T.bridgeReachSet u v).ncard * (T.bridgeReachSet v u).ncard =
        (Fintype.card V - (T.bridgeReachSet u v).ncard) * (T.bridgeReachSet u v).ncard := by
  have hsum := hT.ncard_bridgeReachSet_add_swap hadj
  refine ⟨?_, ?_⟩
  · rw [Finset.card_product, ← Set.ncard_eq_toFinset_card (T.bridgeReachSet u v) (Set.toFinite _),
      ← Set.ncard_eq_toFinset_card (T.bridgeReachSet v u) (Set.toFinite _)]
  · have h2 : (T.bridgeReachSet v u).ncard = Fintype.card V - (T.bridgeReachSet u v).ncard := by
      omega
    rw [h2, mul_comm]

/-- Maximum number of candidate reconnecting links after deleting one edge
(`eq:number_of_links_to_reconnect_subnetworks` combined with `lem:max_number_of_links`). -/
theorem card_cut_pairs_le_max [Fintype V] (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    (T.bridgeReachSet u v).ncard * (T.bridgeReachSet v u).ncard ≤
      (Fintype.card V / 2) * ((Fintype.card V + 1) / 2) := by
  have hsum := hT.ncard_bridgeReachSet_add_swap hadj
  have h2 : (T.bridgeReachSet v u).ncard = Fintype.card V - (T.bridgeReachSet u v).ncard := by
    omega
  rw [h2, mul_comm]
  simpa only [Nat.choose_one_right] using
    choose_one_mul_choose_one_le_floor_ceil (Fintype.card V) (T.bridgeReachSet u v).ncard

/-- Total number of candidate swapping link pairs `l_T` over all edges of a finite spanning
tree `T` (`eq:number_of_swapping_link_pairs`). -/
@[expose] noncomputable def totalSwapPairsCount [Fintype V] (T : SimpleGraph V) : ℕ :=
  by
    classical
    exact ∑ e ∈ T.edgeFinset,
      (T.bridgeReachSet e.out.1 e.out.2).ncard * (T.bridgeReachSet e.out.2 e.out.1).ncard

/-- Definitional expansion of `totalSwapPairsCount`. -/
theorem totalSwapPairsCount_def [Fintype V] [DecidableRel T.Adj] :
    totalSwapPairsCount T = ∑ e ∈ T.edgeFinset,
      (T.bridgeReachSet e.out.1 e.out.2).ncard * (T.bridgeReachSet e.out.2 e.out.1).ncard := by
  classical
  simp only [totalSwapPairsCount]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext e
  simp

/-- Each edge `s(u, v) ∈ T.edgeFinset` contributes `(T.bridgeReachSet u v).ncard *
(T.bridgeReachSet v u).ncard` to `totalSwapPairsCount T`. -/
theorem cut_pair_prod_symm (T : SimpleGraph V) (e : Sym2 V) :
    (T.bridgeReachSet e.out.1 e.out.2).ncard * (T.bridgeReachSet e.out.2 e.out.1).ncard =
      Sym2.lift ⟨fun x y ↦ (T.bridgeReachSet x y).ncard * (T.bridgeReachSet y x).ncard,
        fun _ _ ↦ mul_comm _ _⟩ e := by
  have hout := Sym2.mk_fst_out_snd_out e
  conv_rhs => rw [← hout]
  rfl

/-- **Equation (13)** upper bound: for any finite tree `T`, the total number of swapping link pairs
is at most `(|V| - 1) * ⌊|V| / 2⌋ * ⌈|V| / 2⌉`. -/
theorem totalSwapPairsCount_le [Fintype V] (hT : T.IsTree) :
    totalSwapPairsCount T ≤
      (Fintype.card V - 1) * ((Fintype.card V / 2) * ((Fintype.card V + 1) / 2)) := by
  classical
  rw [totalSwapPairsCount_def]
  have hterm : ∀ e ∈ T.edgeFinset,
      (T.bridgeReachSet e.out.1 e.out.2).ncard * (T.bridgeReachSet e.out.2 e.out.1).ncard ≤
        (Fintype.card V / 2) * ((Fintype.card V + 1) / 2) := by
    intro e he
    have he' : e ∈ T.edgeSet := (T.mem_edgeFinset).mp he
    have hadj : T.Adj e.out.1 e.out.2 := by
      have hout := Sym2.mk_fst_out_snd_out e
      rw [← mem_edgeSet, hout]
      exact he'
    exact card_cut_pairs_le_max hT hadj
  calc
    ∑ e ∈ T.edgeFinset,
        (T.bridgeReachSet e.out.1 e.out.2).ncard * (T.bridgeReachSet e.out.2 e.out.1).ncard
      ≤ ∑ _e ∈ T.edgeFinset, (Fintype.card V / 2) * ((Fintype.card V + 1) / 2) :=
        Finset.sum_le_sum hterm
    _ = T.edgeFinset.card * ((Fintype.card V / 2) * ((Fintype.card V + 1) / 2)) := by
        simp
    _ = (Fintype.card V - 1) * ((Fintype.card V / 2) * ((Fintype.card V + 1) / 2)) := by
        have hcard := hT.card_edgeFinset
        have hsub : T.edgeFinset.card = Fintype.card V - 1 := by omega
        rw [hsub]

end CandidateCounts

end Papers.arxiv_2604_15754
