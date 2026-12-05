module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Maximum Spanning
   Trees of Random Geometric Graphs With Independent Edge Weights", arXiv:2608.08529 (v1),
   https://arxiv.org/abs/2608.08529v1. Original paper copyright (c) 2026 Ghurumuruhan Ganesan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08529/README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Maximum-Weight Spanning Trees, Partition Stitching, and Deletion Stability

This module develops deterministic combinatorial foundations for maximum-weight spanning trees
on finite simple graphs (`SimpleGraph V` with `[Fintype V]` and real edge weights
`w : Sym2 V → ℝ`), supporting the segmentation, iterative path, and martingale-difference
estimates for weighted random geometric graphs:

* **Graph weights and single-edge deletion**: `Papers.arxiv_2608_08529.deleteEdge` and
  `Papers.arxiv_2608_08529.graphWeight` (defined via `Classical` predicates so no
  `[DecidableEq V]` or `[DecidableRel G.Adj]` leaks into public signatures), with monotonicity,
  edge insertion, edge deletion, disjoint supremum, and embedding/equivalence transfer lemmas.
* **Largest components and maximum spanning tree weight**:
  `Papers.arxiv_2608_08529.isLargestComponent` and
  `Papers.arxiv_2608_08529.maxSpanningTreeWeight`, characterization on connected graphs
  (`Papers.arxiv_2608_08529.maxSpanningTreeWeight_eq_sSup_of_connected`), attainment, upper
  bounds, weight monotonicity, and permutation invariance.
* **Forest extension and chain partition stitching**:
  `Papers.arxiv_2608_08529.IsAcyclic.exists_le_isTree_le_of_connected`,
  `Papers.arxiv_2608_08529.graphWeight_le_maxSpanningTreeWeight_of_isAcyclic`, and
  `Papers.arxiv_2608_08529.sum_maxSpanningTreeWeight_induce_le_of_chain` stitching optimal
  spanning trees on connected partition cells via cross edges into a global spanning tree.
* **Stability under vertex and edge deletion**: upper and lower bounds for deleting a single
  vertex `v₀` (`Papers.arxiv_2608_08529.maxSpanningTreeWeight_induce_compl_singleton_le`,
  `Papers.arxiv_2608_08529.maxSpanningTreeWeight_le_induce_compl_singleton_add`) and for deleting
  a single edge `e₀` (`Papers.arxiv_2608_08529.sub_maxSpanningTreeWeight_deleteEdge_nonneg`,
  `Papers.arxiv_2608_08529.sub_maxSpanningTreeWeight_deleteEdge_le`).
* **Simple-path forests**: `Papers.arxiv_2608_08529.fromEdgeSet_path_le`,
  `Papers.arxiv_2608_08529.fromEdgeSet_path_isAcyclic`, and
  `Papers.arxiv_2608_08529.graphWeight_fromEdgeSet_path` for injective vertex sequences.

## Main declarations

* `Papers.arxiv_2608_08529.deleteEdge`, `Papers.arxiv_2608_08529.deleteEdge_def`,
  `Papers.arxiv_2608_08529.deleteEdge_adj`,
  `Papers.arxiv_2608_08529.edgeSet_deleteEdge`, `Papers.arxiv_2608_08529.deleteEdge_le`,
  `Papers.arxiv_2608_08529.deleteEdge_mono`,
  `Papers.arxiv_2608_08529.deleteEdge_eq_self`
* `Papers.arxiv_2608_08529.graphWeight`, `Papers.arxiv_2608_08529.graphWeight_def`,
  `Papers.arxiv_2608_08529.graphWeight_eq_sum_edgeFinset`,
  `Papers.arxiv_2608_08529.graphWeight_bot`,
  `Papers.arxiv_2608_08529.graphWeight_eq_zero_of_subsingleton`,
  `Papers.arxiv_2608_08529.graphWeight_nonneg`,
  `Papers.arxiv_2608_08529.graphWeight_mono_edge`,
  `Papers.arxiv_2608_08529.graphWeight_le_of_le`,
  `Papers.arxiv_2608_08529.graphWeight_add_edge`,
  `Papers.arxiv_2608_08529.graphWeight_sub_edge`,
  `Papers.arxiv_2608_08529.graphWeight_deleteEdge_of_notMem`,
  `Papers.arxiv_2608_08529.graphWeight_map_embedding`,
  `Papers.arxiv_2608_08529.graphWeight_map`,
  `Papers.arxiv_2608_08529.graphWeight_sup_of_disjoint`,
  `Papers.arxiv_2608_08529.graphWeight_iSup_of_pairwise_disjoint`
* `Papers.arxiv_2608_08529.isLargestComponent`,
  `Papers.arxiv_2608_08529.isLargestComponent_def`,
  `Papers.arxiv_2608_08529.isLargestComponent_iff`,
  `Papers.arxiv_2608_08529.exists_isLargestComponent`,
  `Papers.arxiv_2608_08529.connected_isLargestComponent`
* `Papers.arxiv_2608_08529.maxSpanningTreeWeight`,
  `Papers.arxiv_2608_08529.maxSpanningTreeWeight_def`,
  `Papers.arxiv_2608_08529.maxSpanningTreeWeight_nonneg`,
  `Papers.arxiv_2608_08529.maxSpanningTreeWeight_eq_zero_of_subsingleton`,
  `Papers.arxiv_2608_08529.maxSpanningTreeWeight_eq_sSup_of_connected`,
  `Papers.arxiv_2608_08529.exists_isTree_le_weight_eq_maxSpanningTreeWeight_of_connected`,
  `Papers.arxiv_2608_08529.graphWeight_le_maxSpanningTreeWeight_of_isTree_of_connected`,
  `Papers.arxiv_2608_08529.maxSpanningTreeWeight_mono_weight`,
  `Papers.arxiv_2608_08529.maxSpanningTreeWeight_le_graphWeight_pos`,
  `Papers.arxiv_2608_08529.maxSpanningTreeWeight_le_graphWeight`,
  `Papers.arxiv_2608_08529.maxSpanningTreeWeight_map`
* `Papers.arxiv_2608_08529.IsAcyclic.exists_le_isTree_le_of_connected`,
  `Papers.arxiv_2608_08529.graphWeight_le_maxSpanningTreeWeight_of_isAcyclic`,
  `Papers.arxiv_2608_08529.sum_maxSpanningTreeWeight_induce_le_of_chain`
* `Papers.arxiv_2608_08529.maxSpanningTreeWeight_induce_compl_singleton_le`,
  `Papers.arxiv_2608_08529.maxSpanningTreeWeight_le_induce_compl_singleton_add`,
  `Papers.arxiv_2608_08529.sub_maxSpanningTreeWeight_deleteEdge_nonneg`,
  `Papers.arxiv_2608_08529.sub_maxSpanningTreeWeight_deleteEdge_le`,
  `Papers.arxiv_2608_08529.abs_sub_maxSpanningTreeWeight_deleteEdge_le`
* `Papers.arxiv_2608_08529.fromEdgeSet_path_le`,
  `Papers.arxiv_2608_08529.fromEdgeSet_path_isAcyclic`,
  `Papers.arxiv_2608_08529.graphWeight_fromEdgeSet_path`

## Source correspondence

* Section 2: `Papers.arxiv_2608_08529.graphWeight`,
  `Papers.arxiv_2608_08529.isLargestComponent`, `Papers.arxiv_2608_08529.maxSpanningTreeWeight`.
* Proof of Theorem 1(a) (`\label{thm_mst_max}`, Eq. `\eqref{neha_tits}`, path construction
  `\eqref{wj_def}`): `Papers.arxiv_2608_08529.sum_maxSpanningTreeWeight_induce_le_of_chain`,
  `Papers.arxiv_2608_08529.fromEdgeSet_path_isAcyclic`,
  `Papers.arxiv_2608_08529.graphWeight_fromEdgeSet_path`,
  `Papers.arxiv_2608_08529.IsAcyclic.exists_le_isTree_le_of_connected`,
  `Papers.arxiv_2608_08529.graphWeight_le_maxSpanningTreeWeight_of_isAcyclic`.
* Proof of Theorem 2 (`\label{thm_var_est}`, Step 1 `\eqref{gest_ax}` and Step 2
  `\eqref{tim_one}`–`\eqref{tim_two}`): `Papers.arxiv_2608_08529.deleteEdge`,
  `Papers.arxiv_2608_08529.maxSpanningTreeWeight_induce_compl_singleton_le`,
  `Papers.arxiv_2608_08529.maxSpanningTreeWeight_le_induce_compl_singleton_add`,
  `Papers.arxiv_2608_08529.sub_maxSpanningTreeWeight_deleteEdge_nonneg`,
  `Papers.arxiv_2608_08529.sub_maxSpanningTreeWeight_deleteEdge_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2608_08529

open SimpleGraph

/-! ### 1. Single-Edge Deletion and Edge-Weighted Graph Sums -/

section DeleteEdge

variable {V : Type*}

/-- Remove a single unordered pair `e₀ : Sym2 V` from the edge set of `G`. -/
def deleteEdge (G : SimpleGraph V) (e₀ : Sym2 V) : SimpleGraph V :=
  G.deleteEdges {e₀}

/-- Definitional formula for `deleteEdge`. -/
theorem deleteEdge_def (G : SimpleGraph V) (e₀ : Sym2 V) :
    (deleteEdge G) e₀ = G.deleteEdges {e₀} :=
  rfl

/-- Adjacency characterization for `deleteEdge`. -/
@[simp, grind =]
theorem deleteEdge_adj (G : SimpleGraph V) (e₀ : Sym2 V) (u v : V) :
    ((deleteEdge G) e₀).Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ e₀ := by
  rw [deleteEdge_def, deleteEdges_adj, Set.mem_singleton_iff]

/-- Edge set of `deleteEdge`. -/
@[simp, grind =]
theorem edgeSet_deleteEdge (G : SimpleGraph V) (e₀ : Sym2 V) :
    ((deleteEdge G) e₀).edgeSet = G.edgeSet \ {e₀} := by
  rw [deleteEdge_def, edgeSet_deleteEdges]

/-- Deleting an edge produces a spanning subgraph. -/
theorem deleteEdge_le (G : SimpleGraph V) (e₀ : Sym2 V) : (deleteEdge G) e₀ ≤ G :=
  deleteEdges_le _

/-- Deleting an edge is monotone with respect to subgraph ordering. -/
theorem deleteEdge_mono {G H : SimpleGraph V} (hGH : G ≤ H) (e₀ : Sym2 V) :
    (deleteEdge G) e₀ ≤ (deleteEdge H) e₀ :=
  deleteEdges_mono hGH

/-- Deleting a non-edge leaves the graph unchanged. -/
theorem deleteEdge_eq_self {G : SimpleGraph V} {e₀ : Sym2 V} (he : e₀ ∉ G.edgeSet) :
    (deleteEdge G) e₀ = G := by
  rw [deleteEdge_def, deleteEdges_eq_self]
  exact Set.disjoint_singleton_right.mpr he

end DeleteEdge

section GraphWeight

variable {V W : Type*}

/-- The total edge weight `∑ e ∈ G.edgeSet, w e` of a simple graph `G` on a finite vertex type
`V` with edge weight function `w : Sym2 V → ℝ`. -/
noncomputable def graphWeight [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ :=
  let _ := Fintype.ofFinite V
  let _ := Classical.decEq V
  let _ := Classical.decPred (· ∈ G.edgeSet)
  ∑ e ∈ Finset.univ.filter (· ∈ G.edgeSet), w e

/-- Definitional formula for `graphWeight`. -/
theorem graphWeight_def [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    (graphWeight G) w =
      let _ := Fintype.ofFinite V
      let _ := Classical.decEq V
      let _ := Classical.decPred (· ∈ G.edgeSet)
      ∑ e ∈ Finset.univ.filter (· ∈ G.edgeSet), w e :=
  rfl

private lemma graphWeight_eq_sum_filter [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    [Fintype (Sym2 V)] [DecidablePred (· ∈ G.edgeSet)] :
    (graphWeight G) w = ∑ e ∈ Finset.univ.filter (· ∈ G.edgeSet), w e := by
  rw [graphWeight_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp

/-- `graphWeight` equals the sum of `w` over `G.edgeFinset`. -/
theorem graphWeight_eq_sum_edgeFinset [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) : (graphWeight G) w = ∑ e ∈ G.edgeFinset, w e := by
  let _ := Fintype.ofFinite V
  classical
  rw [graphWeight_eq_sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp

/-- The empty graph has edge weight `0`. -/
@[simp, grind =]
theorem graphWeight_bot [Finite V] (w : Sym2 V → ℝ) :
    (graphWeight (⊥ : SimpleGraph V)) w = 0 := by
  let _ := Fintype.ofFinite V
  classical
  rw [graphWeight_eq_sum_filter]
  simp

/-- On a subsingleton vertex type, every graph has edge weight `0`. -/
theorem graphWeight_eq_zero_of_subsingleton [Finite V] [Subsingleton V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) : (graphWeight G) w = 0 := by
  have hbot : G = ⊥ := by
    ext u v
    simp [Subsingleton.elim u v]
  rw [hbot, graphWeight_bot]

/-- A graph with nonnegative edge weights on `G.edgeSet` has nonnegative `graphWeight`. -/
theorem graphWeight_nonneg [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) : 0 ≤ (graphWeight G) w := by
  let _ := Fintype.ofFinite V
  classical
  rw [graphWeight_eq_sum_filter]
  exact Finset.sum_nonneg fun e he ↦ hw e (Finset.mem_filter.mp he).2

/-- Monotonicity of `graphWeight` with respect to pointwise edge weights on
`G.edgeSet`. -/
theorem graphWeight_mono_edge [Finite V] {G : SimpleGraph V} {w₁ w₂ : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, w₁ e ≤ w₂ e) : (graphWeight G) w₁ ≤ (graphWeight G) w₂ := by
  let _ := Fintype.ofFinite V
  classical
  rw [graphWeight_eq_sum_filter, graphWeight_eq_sum_filter]
  exact Finset.sum_le_sum fun e he ↦ hw e (Finset.mem_filter.mp he).2

/-- Monotonicity of `graphWeight` under subgraph inclusion when edge weights are
nonnegative on the larger graph. -/
theorem graphWeight_le_of_le [Finite V] {G H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hGH : G ≤ H) (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) : (graphWeight G) w ≤ (graphWeight H) w := by
  let _ := Fintype.ofFinite V
  classical
  rw [graphWeight_eq_sum_filter, graphWeight_eq_sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun e he ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ e, edgeSet_mono hGH (Finset.mem_filter.mp he).2⟩)
    (fun e he _ ↦ hw e (Finset.mem_filter.mp he).2)

/-- Adding a new non-loop edge `{u, v}` increases `graphWeight` by `w s(u, v)`. -/
theorem graphWeight_add_edge [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) {u v : V}
    (huv : u ≠ v) (hadj : ¬ G.Adj u v) :
    (graphWeight (G ⊔ edge u v)) w = (graphWeight G) w + w s(u, v) := by
  let _ := Fintype.ofFinite V
  classical
  rw [graphWeight_eq_sum_filter, graphWeight_eq_sum_filter]
  have hnot : s(u, v) ∉ Finset.univ.filter (· ∈ G.edgeSet) := by
    simp [mem_edgeSet, hadj]
  have hfilt : Finset.univ.filter (· ∈ (G ⊔ edge u v).edgeSet) =
      insert s(u, v) (Finset.univ.filter (· ∈ G.edgeSet)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, edgeSet_sup,
      edgeSet_edge_of_ne huv, Set.mem_union, Set.mem_singleton_iff, or_comm]
  rw [hfilt, Finset.sum_insert hnot, add_comm]

/-- Deleting an existing edge `e₀ ∈ G.edgeSet` decreases `graphWeight` by `w e₀`. -/
theorem graphWeight_sub_edge [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) {e₀ : Sym2 V}
    (he : e₀ ∈ G.edgeSet) : (graphWeight ((deleteEdge G) e₀)) w = (graphWeight G) w - w e₀ := by
  let _ := Fintype.ofFinite V
  classical
  rw [graphWeight_eq_sum_filter, graphWeight_eq_sum_filter]
  have hmem : e₀ ∈ Finset.univ.filter (· ∈ G.edgeSet) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  have hfilt : Finset.univ.filter (· ∈ ((deleteEdge G) e₀).edgeSet) =
      (Finset.univ.filter (· ∈ G.edgeSet)).erase e₀ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeSet_deleteEdge, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_erase, ne_eq]
    exact and_comm
  rw [hfilt, ← Finset.add_sum_erase _ w hmem]
  ring

/-- Deleting a pair `e₀ ∉ G.edgeSet` leaves `graphWeight` unchanged. -/
theorem graphWeight_deleteEdge_of_notMem [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {e₀ : Sym2 V} (he : e₀ ∉ G.edgeSet) : (graphWeight ((deleteEdge G) e₀)) w = (graphWeight G) w :=
    by
  rw [deleteEdge_eq_self he]

/-- Pushing a graph forward along an embedding `f : V ↪ W` pulls edge weights back along
`Sym2.map f`. -/
theorem graphWeight_map_embedding [Finite V] [Finite W] (G : SimpleGraph V) (f : V ↪ W)
    (w : Sym2 W → ℝ) : (graphWeight (G.map f)) w = (graphWeight G) (fun e ↦ w (e.map f)) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  classical
  rw [graphWeight_eq_sum_filter, graphWeight_eq_sum_filter]
  refine (Finset.sum_bij (fun e _ ↦ e.map f) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ ?_)
    (fun e' he' ↦ ?_) (fun _ _ ↦ rfl)).symm
  · rw [Finset.mem_filter] at he ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [edgeSet_map]
    exact ⟨e, he.2, rfl⟩
  · exact Sym2.map.injective f.injective h
  · rw [Finset.mem_filter, edgeSet_map, Set.mem_image] at he'
    obtain ⟨e, heG, rfl⟩ := he'.2
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heG⟩, rfl⟩

/-- Pushing a graph forward along an equivalence `e : V ≃ W` pulls edge weights back along
`Sym2.map e`. -/
theorem graphWeight_map [Finite V] [Finite W] (G : SimpleGraph V) (e : V ≃ W)
    (w : Sym2 W → ℝ) : (graphWeight (G.map e)) w = (graphWeight G) (fun x ↦ w (x.map e)) :=
  graphWeight_map_embedding G e.toEmbedding w

/-- Disjoint graphs have additive `graphWeight`. -/
theorem graphWeight_sup_of_disjoint [Finite V] {G H : SimpleGraph V} (hdj : Disjoint G H)
    (w : Sym2 V → ℝ) : (graphWeight (G ⊔ H)) w = (graphWeight G) w + (graphWeight H) w := by
  let _ := Fintype.ofFinite V
  classical
  rw [graphWeight_eq_sum_filter, graphWeight_eq_sum_filter, graphWeight_eq_sum_filter]
  have hfilt : Finset.univ.filter (· ∈ (G ⊔ H).edgeSet) =
      Finset.univ.filter (· ∈ G.edgeSet) ∪ Finset.univ.filter (· ∈ H.edgeSet) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeSet_sup, Set.mem_union,
      Finset.mem_union]
  have hdjF : Disjoint (Finset.univ.filter (· ∈ G.edgeSet))
      (Finset.univ.filter (· ∈ H.edgeSet)) := by
    rw [Finset.disjoint_left]
    intro e heG heH
    exact (disjoint_edgeSet.mpr hdj).le_bot
      ⟨(Finset.mem_filter.mp heG).2, (Finset.mem_filter.mp heH).2⟩
  rw [hfilt, Finset.sum_union hdjF]

/-- Pairwise disjoint graphs have additive `graphWeight` over finite suprema. -/
theorem graphWeight_iSup_of_pairwise_disjoint [Finite V] {ι : Type*} [Fintype ι]
    {T : ι → SimpleGraph V} (hdj : Pairwise fun i j ↦ Disjoint (T i) (T j))
    (w : Sym2 V → ℝ) : (graphWeight (⨆ i, T i)) w = ∑ i, (graphWeight (T i)) w := by
  let _ := Fintype.ofFinite V
  classical
  rw [graphWeight_eq_sum_filter]
  have hfilt : Finset.univ.filter (· ∈ (⨆ i, T i).edgeSet) =
      Finset.univ.biUnion (fun i ↦ Finset.univ.filter (· ∈ (T i).edgeSet)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeSet_iSup, Set.mem_iUnion,
      Finset.mem_biUnion]
  have hpw : Set.PairwiseDisjoint (Finset.univ : Finset ι)
      (fun i ↦ Finset.univ.filter (· ∈ (T i).edgeSet)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e hei hej
    exact (disjoint_edgeSet.mpr (hdj hij)).le_bot
      ⟨(Finset.mem_filter.mp hei).2, (Finset.mem_filter.mp hej).2⟩
  rw [hfilt, Finset.sum_biUnion hpw]
  exact Finset.sum_congr rfl fun i _ ↦ (graphWeight_eq_sum_filter (T i) w).symm

end GraphWeight

/-! ### 2. Largest Connected Components and Maximum Spanning Tree Weight -/

section LargestComponent

variable {V : Type*}

/-- A connected component `C` of `G` is largest if every connected component `C'` of `G` has
vertex cardinality `Nat.card C'.supp ≤ Nat.card C.supp`. -/
def isLargestComponent (G : SimpleGraph V) (C : G.ConnectedComponent) : Prop :=
  ∀ C' : G.ConnectedComponent, Nat.card C'.supp ≤ Nat.card C.supp

/-- Definitional equality for `isLargestComponent`. -/
theorem isLargestComponent_def (G : SimpleGraph V) (C : G.ConnectedComponent) :
    (isLargestComponent G) C =
      ∀ C' : G.ConnectedComponent, Nat.card C'.supp ≤ Nat.card C.supp :=
  rfl

/-- Characterization of `isLargestComponent`. -/
@[simp, grind =]
theorem isLargestComponent_iff (G : SimpleGraph V) (C : G.ConnectedComponent) :
    (isLargestComponent G) C ↔
      ∀ C' : G.ConnectedComponent, Nat.card C'.supp ≤ Nat.card C.supp :=
  Iff.rfl

/-- Every finite nonempty simple graph admits a largest connected component. -/
theorem exists_isLargestComponent [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ C : G.ConnectedComponent, (isLargestComponent G) C := by
  let _ := Fintype.ofFinite G.ConnectedComponent
  obtain ⟨C, _, hmax⟩ := Finset.univ.exists_max_image
    (fun C : G.ConnectedComponent ↦ Nat.card C.supp) Finset.univ_nonempty
  exact ⟨C, fun C' ↦ hmax C' (Finset.mem_univ C')⟩

/-- In a connected graph, every connected component is largest. -/
theorem connected_isLargestComponent {G : SimpleGraph V} (hG : G.Connected)
    (C : G.ConnectedComponent) : (isLargestComponent G) C := by
  have hsub : Subsingleton G.ConnectedComponent := ⟨fun C₁ C₂ ↦ by
    obtain ⟨u, rfl⟩ := C₁.exists_rep
    obtain ⟨v, rfl⟩ := C₂.exists_rep
    exact ConnectedComponent.eq.mpr (hG u v)⟩
  intro C'
  rw [Subsingleton.elim C' C]

end LargestComponent

section MaxSpanningTreeWeight

variable {V W : Type*}

private lemma isAcyclic_map_embedding {A : SimpleGraph V} (f : V ↪ W) (hA : A.IsAcyclic) :
    (A.map f).IsAcyclic := by
  classical
  have hrange : ∀ {x y : W} (p : (A.map f).Walk x y), ¬ p.Nil →
      ∀ z ∈ p.support, z ∈ Set.range f := by
    intro x y p hnil
    induction p with
    | nil => exact (hnil Walk.Nil.nil).elim
    | @cons a b d hadj rest ih =>
      obtain ⟨a', b', _, rfl, rfl⟩ := (map_adj f A a b).mp hadj
      intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨a', rfl⟩
      · cases rest with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at hz
          exact hz ▸ ⟨b', rfl⟩
        | cons hadj' rest' =>
          exact ih (by simp) z hz
  have hiso : A ≃g (A.map f).induce (Set.range f) :=
    { toEquiv := Equiv.ofInjective f f.injective
      map_rel_iff' := by
        intro x y
        change (A.map f).Adj (f x) (f y) ↔ A.Adj x y
        exact map_adj_apply }
  have hind_acyc : ((A.map f).induce (Set.range f)).IsAcyclic :=
    (hiso.isAcyclic_iff).mp hA
  intro v c hc
  have hsupp : ∀ z ∈ c.support, z ∈ Set.range f := hrange c hc.not_nil
  have hc_ind : (c.induce (Set.range f) hsupp).IsCycle := by
    rw [← Walk.isCycle_map_iff_of_injective
      (f := (Embedding.induce (G := A.map f) (Set.range f)).toHom)
      (Embedding.induce (G := A.map f) (Set.range f)).injective, Walk.map_induce]
    exact hc
  exact hind_acyc (c.induce (Set.range f) hsupp) hc_ind

private lemma bddAbove_graphWeight_isTree_pairs [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    BddAbove {r : ℝ | ∃ (C : G.ConnectedComponent) (T : SimpleGraph C.supp),
      (isLargestComponent G) C ∧ T.IsTree ∧ T ≤ G.induce C.supp ∧
        r = graphWeight (T.map (Function.Embedding.subtype _)) w} := by
  refine ⟨(graphWeight (⊤ : SimpleGraph V)) (fun e ↦ max (w e) 0), ?_⟩
  rintro r ⟨C, T, -, -, -, rfl⟩
  have h1 : (graphWeight (T.map (Function.Embedding.subtype _))) w ≤
      (graphWeight (T.map (Function.Embedding.subtype _))) (fun e ↦ max (w e) 0) :=
    graphWeight_mono_edge fun e _ ↦ le_max_left _ _
  have h2 : (graphWeight (T.map (Function.Embedding.subtype _))) (fun e ↦ max (w e) 0) ≤
      (graphWeight (⊤ : SimpleGraph V)) (fun e ↦ max (w e) 0) :=
    graphWeight_le_of_le le_top fun e _ ↦ le_max_right _ _
  exact h1.trans h2

/-- The maximum total edge weight among spanning trees of a largest connected component of `G`
(equal to `0` if `V` is empty). -/
noncomputable def maxSpanningTreeWeight [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (C : G.ConnectedComponent) (T : SimpleGraph C.supp),
    (isLargestComponent G) C ∧ T.IsTree ∧ T ≤ G.induce C.supp ∧
      r = graphWeight (T.map (Function.Embedding.subtype _)) w}

/-- Definitional formula for `maxSpanningTreeWeight`. -/
theorem maxSpanningTreeWeight_def [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    (maxSpanningTreeWeight G) w =
      sSup {r : ℝ | ∃ (C : G.ConnectedComponent) (T : SimpleGraph C.supp),
        (isLargestComponent G) C ∧ T.IsTree ∧ T ≤ G.induce C.supp ∧
          r = graphWeight (T.map (Function.Embedding.subtype _)) w} :=
  rfl

/-- If every edge of `G` has nonnegative weight, then `(maxSpanningTreeWeight G) w ≥ 0`. -/
theorem maxSpanningTreeWeight_nonneg [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) : 0 ≤ (maxSpanningTreeWeight G) w := by
  rw [maxSpanningTreeWeight_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨C, T, -, -, hTG, rfl⟩
  refine graphWeight_nonneg fun e he ↦ hw e ?_
  exact edgeSet_mono (map_le_iff_le_comap.mpr hTG) he

/-- On a vertex type of cardinality at most `1`, `maxSpanningTreeWeight` equals `0`. -/
theorem maxSpanningTreeWeight_eq_zero_of_subsingleton [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (hV : Fintype.card V ≤ 1) : (maxSpanningTreeWeight G) w = 0 := by
  have _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV
  rw [maxSpanningTreeWeight_def]
  rcases isEmpty_or_nonempty V with hEmpty | _
  · have hemp : {r : ℝ | ∃ (C : G.ConnectedComponent) (T : SimpleGraph C.supp),
        (isLargestComponent G) C ∧ T.IsTree ∧ T ≤ G.induce C.supp ∧
          r = graphWeight (T.map (Function.Embedding.subtype _)) w} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro C
      exact hEmpty.elim C.nonempty_supp.some
    rw [hemp, Real.sSup_empty]
  · refine le_antisymm ?_ ?_
    · refine Real.sSup_le ?_ le_rfl
      rintro r ⟨C, T, -, -, -, rfl⟩
      rw [graphWeight_eq_zero_of_subsingleton]
    · refine Real.sSup_nonneg ?_
      rintro r ⟨C, T, -, -, -, rfl⟩
      rw [graphWeight_eq_zero_of_subsingleton]

/-- When `G` is connected, `(maxSpanningTreeWeight G) w` equals the supremum of `(graphWeight T) w`
over all spanning trees `T ≤ G`. -/
theorem maxSpanningTreeWeight_eq_sSup_of_connected [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (w : Sym2 V → ℝ) :
    (maxSpanningTreeWeight G) w =
      sSup {r : ℝ | ∃ T : SimpleGraph V, T.IsTree ∧ T ≤ G ∧ r = (graphWeight T) w} := by
  have _ : Nonempty V := hG.nonempty
  rw [maxSpanningTreeWeight_def]
  congr 1
  ext r
  constructor
  · rintro ⟨C, T, -, hT, hTG, rfl⟩
    obtain ⟨u, rfl⟩ := C.exists_rep
    have hsupp : (G.connectedComponentMk u).supp = Set.univ := by
      ext v
      simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
      exact ConnectedComponent.eq.mpr (hG v u)
    let e : (G.connectedComponentMk u).supp ≃ V :=
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, hsupp ▸ Set.mem_univ v⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hiso : T ≃g T.map (Function.Embedding.subtype _) :=
      { toEquiv := e
        map_rel_iff' := by
          intro x y
          change (T.map (Function.Embedding.subtype _)).Adj x.1 y.1 ↔ T.Adj x y
          exact map_adj_apply }
    exact ⟨T.map (Function.Embedding.subtype _), hiso.isTree_iff.mp hT,
      map_le_iff_le_comap.mpr hTG, rfl⟩
  · rintro ⟨T, hT, hTG, rfl⟩
    let C : G.ConnectedComponent := G.connectedComponentMk hG.nonempty.some
    have hsupp : C.supp = Set.univ := by
      ext v
      simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
      exact ConnectedComponent.eq.mpr (hG v hG.nonempty.some)
    let e : C.supp ≃ V :=
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, hsupp ▸ Set.mem_univ v⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let T' : SimpleGraph C.supp := T.induce C.supp
    have hiso : T' ≃g T :=
      { toEquiv := e
        map_rel_iff' := by
          intro x y
          rfl }
    have hmap : T'.map (Function.Embedding.subtype _) = T := by
      rw [spanningCoe_induce_eq_self]
      intro v _
      exact hsupp ▸ Set.mem_univ v
    exact ⟨C, T', (connected_isLargestComponent hG) C, hiso.isTree_iff.mpr hT, comap_monotone _ hTG,
      by rw [hmap]⟩

/-- A finite connected graph admits a spanning tree achieving `maxSpanningTreeWeight`. -/
theorem exists_isTree_le_weight_eq_maxSpanningTreeWeight_of_connected [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (w : Sym2 V → ℝ) :
    ∃ T : SimpleGraph V, T.IsTree ∧ T ≤ G ∧ (graphWeight T) w = (maxSpanningTreeWeight G) w := by
  classical
  let S : Set ℝ := {r : ℝ | ∃ T : SimpleGraph V, T.IsTree ∧ T ≤ G ∧ r = (graphWeight T) w}
  have hS_ne : S.Nonempty := by
    obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    exact ⟨(graphWeight T) w, T, hT, hTG, rfl⟩
  have hS_fin : S.Finite := by
    refine (Set.finite_range (fun T : SimpleGraph V ↦ (graphWeight T) w)).subset ?_
    rintro r ⟨T, -, -, rfl⟩
    exact ⟨T, rfl⟩
  let F : Finset ℝ := hS_fin.toFinset
  have hF_ne : F.Nonempty := (Set.Finite.toFinset_nonempty hS_fin).mpr hS_ne
  obtain ⟨r₀, hr₀F, hr₀max⟩ := F.exists_max_image id hF_ne
  have hr₀S : r₀ ∈ S := hS_fin.mem_toFinset.mp hr₀F
  have hsSup : sSup S = r₀ := by
    refine le_antisymm ?_ (le_csSup hS_fin.bddAbove hr₀S)
    exact csSup_le hS_ne fun r hr ↦ hr₀max r (hS_fin.mem_toFinset.mpr hr)
  obtain ⟨T, hT, hTG, hEq⟩ := hr₀S
  refine ⟨T, hT, hTG, ?_⟩
  rw [maxSpanningTreeWeight_eq_sSup_of_connected hG, hsSup, hEq]

/-- Every spanning tree `T ≤ G` of a finite connected graph has weight at most
`(maxSpanningTreeWeight G) w`. -/
theorem graphWeight_le_maxSpanningTreeWeight_of_isTree_of_connected [Finite V]
    {G T : SimpleGraph V} {w : Sym2 V → ℝ} (hG : G.Connected) (hT : T.IsTree) (hTG : T ≤ G) :
    (graphWeight T) w ≤ (maxSpanningTreeWeight G) w := by
  rw [maxSpanningTreeWeight_eq_sSup_of_connected hG]
  have hS_fin : {r : ℝ | ∃ T' : SimpleGraph V, T'.IsTree ∧ T' ≤ G ∧ r = (graphWeight T') w}.Finite
  :=
    (Set.finite_range (fun T' : SimpleGraph V ↦ (graphWeight T') w)).subset
      (fun r ⟨T', _, _, hr⟩ ↦ ⟨T', hr.symm⟩)
  exact le_csSup hS_fin.bddAbove ⟨T, hT, hTG, rfl⟩

private lemma nonempty_graphWeight_isTree_pairs [Finite V] [Nonempty V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) :
    {r : ℝ | ∃ (C : G.ConnectedComponent) (T : SimpleGraph C.supp),
      (isLargestComponent G) C ∧ T.IsTree ∧ T ≤ G.induce C.supp ∧
        r = graphWeight (T.map (Function.Embedding.subtype _)) w}.Nonempty := by
  obtain ⟨C, hC⟩ := exists_isLargestComponent G
  have hCconn : (G.induce C.supp).Connected := C.connected_toSimpleGraph
  obtain ⟨T, hTG, hT⟩ := hCconn.exists_isTree_le
  exact ⟨(graphWeight (T.map (Function.Embedding.subtype _))) w, C, T, hC, hT, hTG, rfl⟩

/-- `maxSpanningTreeWeight` is monotone with respect to edge weights on `G.edgeSet`.
-/
theorem maxSpanningTreeWeight_mono_weight [Finite V] {G : SimpleGraph V} {w₁ w₂ : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, w₁ e ≤ w₂ e) :
    (maxSpanningTreeWeight G) w₁ ≤ (maxSpanningTreeWeight G) w₂ := by
  let _ := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with _ | _
  · rw [maxSpanningTreeWeight_eq_zero_of_subsingleton G w₁ (by simp [Fintype.card_eq_zero]),
      maxSpanningTreeWeight_eq_zero_of_subsingleton G w₂ (by simp [Fintype.card_eq_zero])]
  · rw [maxSpanningTreeWeight_def, maxSpanningTreeWeight_def]
    refine csSup_le (nonempty_graphWeight_isTree_pairs G w₁) ?_
    rintro r ⟨C, T, hC, hT, hTG, rfl⟩
    have hle : (graphWeight (T.map (Function.Embedding.subtype _))) w₁ ≤
        (graphWeight (T.map (Function.Embedding.subtype _))) w₂ :=
      graphWeight_mono_edge fun e he ↦
        hw e (edgeSet_mono (map_le_iff_le_comap.mpr hTG) he)
    exact hle.trans (le_csSup (bddAbove_graphWeight_isTree_pairs G w₂) ⟨C, T, hC, hT, hTG, rfl⟩)

/-- Upper bound for `maxSpanningTreeWeight` by the sum of positive parts of all potential edge
weights on `⊤`. -/
theorem maxSpanningTreeWeight_le_graphWeight_pos [Finite V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) :
    (maxSpanningTreeWeight G) w ≤ (graphWeight (⊤ : SimpleGraph V)) (fun e ↦ max (w e) 0) := by
  let _ := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with _ | _
  · rw [maxSpanningTreeWeight_eq_zero_of_subsingleton G w (by simp [Fintype.card_eq_zero])]
    exact graphWeight_nonneg fun e _ ↦ le_max_right _ _
  · rw [maxSpanningTreeWeight_def]
    refine csSup_le (nonempty_graphWeight_isTree_pairs G w) ?_
    rintro r ⟨_, T, -, -, -, rfl⟩
    exact (graphWeight_mono_edge fun e _ ↦ le_max_left _ _).trans
      (graphWeight_le_of_le le_top fun e _ ↦ le_max_right _ _)

/-- When edge weights are nonnegative on `G.edgeSet`, `(maxSpanningTreeWeight G) w ≤ (graphWeight G)
w`.
-/
theorem maxSpanningTreeWeight_le_graphWeight [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) : (maxSpanningTreeWeight G) w ≤ (graphWeight G) w := by
  let _ := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with _ | _
  · rw [maxSpanningTreeWeight_eq_zero_of_subsingleton G w (by simp [Fintype.card_eq_zero])]
    exact graphWeight_nonneg hw
  · rw [maxSpanningTreeWeight_def]
    refine csSup_le (nonempty_graphWeight_isTree_pairs G w) ?_
    rintro r ⟨_, T, -, -, hTG, rfl⟩
    exact graphWeight_le_of_le (map_le_iff_le_comap.mpr hTG) hw

private def mapConnectedComponentSuppEquiv {G : SimpleGraph V} (e : V ≃ W)
    (C : G.ConnectedComponent) :
    C.supp ≃ (C.map (Iso.map e G).toHom).supp :=
  let φ : G ≃g G.map e := Iso.map e G
  have hmem : ∀ v : V, v ∈ C.supp ↔ e v ∈ (C.map φ.toHom).supp := by
    intro v
    induction C using ConnectedComponent.ind with | _ u =>
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff,
        ConnectedComponent.map_mk φ.toHom, show e v = φ.toHom v from rfl,
        ConnectedComponent.eq, ConnectedComponent.eq]
      exact ⟨fun ⟨p⟩ ↦ ⟨p.map φ.toHom⟩,
        fun ⟨p⟩ ↦ ⟨(p.map φ.symm.toHom).copy (by simp) (by simp)⟩⟩
  { toFun := fun v ↦ ⟨e v.1, (hmem v.1).mp v.2⟩
    invFun := fun u ↦ ⟨e.symm u.1, (hmem (e.symm u.1)).mpr (by simp)⟩
    left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
    right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (e.apply_symm_apply u) }

private lemma map_subtype_map_equiv {s : Set V} {t : Set W}
    (e : V ≃ W) (eC : s ≃ t) (hcompat : ∀ x : s, e x.1 = (eC x).1)
    (T : SimpleGraph s) :
    (T.map eC).map (Function.Embedding.subtype _) =
      (T.map (Function.Embedding.subtype _)).map e := by
  ext u v
  simp only [map_adj', Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨_, a', b', ⟨_, a, b, hab, rfl, rfl⟩, ha', hb'⟩
    refine ⟨?_, a.1, b.1, ⟨?_, a, b, hab, rfl, rfl⟩, ?_, ?_⟩
    · intro huv
      apply (eC.injective.ne hab.ne)
      exact Subtype.ext (ha'.trans (huv.trans hb'.symm))
    · exact Subtype.val_injective.ne hab.ne
    · exact (hcompat a).trans ha'
    · exact (hcompat b).trans hb'
  · rintro ⟨huv, x, y, ⟨_, a, b, hab, rfl, rfl⟩, hx, hy⟩
    refine ⟨huv, eC a, eC b, ⟨eC.injective.ne hab.ne, a, b, hab, rfl, rfl⟩, ?_, ?_⟩
    · exact (hcompat a).symm.trans hx
    · exact (hcompat b).symm.trans hy

private lemma cast_supp_val {G : SimpleGraph W} {C₁ C₂ : G.ConnectedComponent}
    (h : C₁ = C₂) (x : C₁.supp) :
    (Equiv.cast (congrArg (fun D : G.ConnectedComponent ↦ ↥D.supp) h) x).1 = x.1 := by
  subst h
  rfl

/-- Pushing a graph forward along an equivalence `e : V ≃ W` pulls `maxSpanningTreeWeight`
back along `Sym2.map e`. -/
theorem maxSpanningTreeWeight_map [Finite V] [Finite W] (G : SimpleGraph V) (e : V ≃ W)
    (w : Sym2 W → ℝ) :
    (maxSpanningTreeWeight (G.map e)) w = (maxSpanningTreeWeight G) (fun x ↦ w (x.map e)) := by
  let φ : G ≃g G.map e := Iso.map e G
  let compEquiv : G.ConnectedComponent ≃ (G.map e).ConnectedComponent :=
    { toFun := ConnectedComponent.map φ.toHom
      invFun := ConnectedComponent.map φ.symm.toHom
      left_inv := fun C ↦ C.ind fun v ↦ by simp
      right_inv := fun C' ↦ C'.ind fun u ↦ by simp }
  have hcard_eq : ∀ C : G.ConnectedComponent, Nat.card (compEquiv C).supp = Nat.card C.supp :=
    fun C ↦ Nat.card_congr (mapConnectedComponentSuppEquiv e C).symm
  have hlargest : ∀ C : G.ConnectedComponent,
      (isLargestComponent (G.map e)) (compEquiv C) ↔ (isLargestComponent G) C := by
    intro C
    simp only [isLargestComponent_iff]
    constructor
    · intro h C'
      simpa only [hcard_eq C, hcard_eq C'] using h (compEquiv C')
    · intro h C'
      rw [← compEquiv.apply_symm_apply C', hcard_eq C, hcard_eq (compEquiv.symm C')]
      exact h (compEquiv.symm C')
  rw [maxSpanningTreeWeight_def, maxSpanningTreeWeight_def]
  congr 1
  ext r
  constructor
  · rintro ⟨C', T', hC', hT', hTG', rfl⟩
    let C : G.ConnectedComponent := compEquiv.symm C'
    have hCeq : compEquiv C = C' := compEquiv.apply_symm_apply C'
    let eC : C.supp ≃ C'.supp :=
      (mapConnectedComponentSuppEquiv e C).trans
        (Equiv.cast (congrArg (fun D : (G.map e).ConnectedComponent ↦ ↥D.supp) hCeq))
    have hcompat : ∀ x : C.supp, e x.1 = (eC x).1 := fun x ↦
      (cast_supp_val hCeq (mapConnectedComponentSuppEquiv e C x)).symm
    let T : SimpleGraph C.supp := T'.map eC.symm
    have hiso : T' ≃g T := Iso.map eC.symm T'
    have hle : T ≤ G.induce C.supp := by
      intro x y hxy
      rw [map_adj'] at hxy
      obtain ⟨_, a, b, hab, ha, hb⟩ := hxy
      have hadj' : ((G.map e).induce C'.supp).Adj a b := hTG' hab
      have hax : e x.1 = a.1 := by rw [hcompat x, ← ha, eC.apply_symm_apply]
      have hby : e y.1 = b.1 := by rw [hcompat y, ← hb, eC.apply_symm_apply]
      have hadj_map : (G.map e).Adj (e x.1) (e y.1) := by rwa [hax, hby]
      exact (φ.map_adj_iff).mp hadj_map
    have hT_map : T.map eC = T' := by
      change (T'.map eC.symm).map eC = T'
      rw [map_map]
      simp
    have hmap_eq : (T'.map (Function.Embedding.subtype _)) =
        (T.map (Function.Embedding.subtype _)).map e := by
      conv_lhs => rw [← hT_map]
      exact map_subtype_map_equiv e eC hcompat T
    refine ⟨C, T, (hlargest C).mp (hCeq.symm ▸ hC'), hiso.isTree_iff.mp hT', hle, ?_⟩
    rw [hmap_eq, graphWeight_map]
  · rintro ⟨C, T, hC, hT, hTG, rfl⟩
    let C' : (G.map e).ConnectedComponent := compEquiv C
    let eC : C.supp ≃ C'.supp := mapConnectedComponentSuppEquiv e C
    have hcompat : ∀ x : C.supp, e x.1 = (eC x).1 := fun _ ↦ rfl
    let T' : SimpleGraph C'.supp := T.map eC
    have hiso : T ≃g T' := Iso.map eC T
    have hle : T' ≤ (G.map e).induce C'.supp := by
      intro x y hxy
      rw [map_adj'] at hxy
      obtain ⟨_, a, b, hab, ha, hb⟩ := hxy
      have hadj : G.Adj a.1 b.1 := hTG hab
      change (G.map e).Adj x.1 y.1
      rw [← ha, ← hb, ← hcompat a, ← hcompat b]
      exact φ.map_rel_iff.mpr hadj
    have hmap_eq : (T'.map (Function.Embedding.subtype _)) =
        (T.map (Function.Embedding.subtype _)).map e :=
      map_subtype_map_equiv e eC hcompat T
    refine ⟨C', T', (hlargest C).mpr hC, hiso.isTree_iff.mp hT, hle, ?_⟩
    rw [hmap_eq, graphWeight_map]

end MaxSpanningTreeWeight

/-! ### 3. Forest Extension and Chain Partition Stitching -/

section ForestStitching

variable {V : Type*}

/-- Every acyclic subgraph `A ≤ G` of a connected graph `G` extends to a spanning tree `T` with
`A ≤ T ≤ G`. -/
theorem IsAcyclic.exists_le_isTree_le_of_connected {G A : SimpleGraph V} (hA : A.IsAcyclic)
    (hAG : A ≤ G) (hG : G.Connected) :
    ∃ T : SimpleGraph V, A ≤ T ∧ T ≤ G ∧ T.IsTree :=
  hG.exists_isTree_le_of_le_of_isAcyclic hAG hA

/-- Any acyclic subgraph `A ≤ G` of a finite connected graph with nonnegative edge weights has
`(graphWeight A) w ≤ (maxSpanningTreeWeight G) w`. -/
theorem graphWeight_le_maxSpanningTreeWeight_of_isAcyclic [Finite V] {G A : SimpleGraph V}
    {w : Sym2 V → ℝ} (hG : G.Connected) (hAG : A ≤ G) (hA : A.IsAcyclic)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    (graphWeight A) w ≤ (maxSpanningTreeWeight G) w := by
  obtain ⟨T, hAT, hTG, hT⟩ := IsAcyclic.exists_le_isTree_le_of_connected hA hAG hG
  exact (graphWeight_le_of_le hAT fun e he ↦ hw e (edgeSet_mono hTG he)).trans
    (graphWeight_le_maxSpanningTreeWeight_of_isTree_of_connected hG hT hTG)

/-- **Partition stitching**: if `part : V → Fin N` partitions `V` into connected induced
subgraphs `G.induce {v | part v = i}` with at least one `G`-edge connecting cell `i` to cell
`i + 1` for every `i + 1 < N`, and edge weights are nonnegative on `G.edgeSet`, then the sum of
maximum spanning tree weights of the cells is at most `(maxSpanningTreeWeight G) w`. -/
theorem sum_maxSpanningTreeWeight_induce_le_of_chain [Finite V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {N : ℕ} (part : V → Fin N)
    (hcell : ∀ i : Fin N, (G.induce {v | part v = i}).Connected)
    (hcross : ∀ i : Fin N, ∀ hi : i.1 + 1 < N,
      ∃ u v : V, part u = i ∧ part v = ⟨i.1 + 1, hi⟩ ∧ G.Adj u v)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    ∑ i : Fin N,
      (maxSpanningTreeWeight (G.induce {v | part v = i})) (fun e ↦ w (e.map Subtype.val)) ≤
        (maxSpanningTreeWeight G) w := by
  let _ := Fintype.ofFinite V
  classical
  cases N with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact maxSpanningTreeWeight_nonneg hw
  | succ M =>
    have hT_ex : ∀ i : Fin (M + 1), ∃ T : SimpleGraph {v | part v = i},
        T.IsTree ∧ T ≤ G.induce {v | part v = i} ∧
          (graphWeight T) (fun e ↦ w (e.map Subtype.val)) =
            (maxSpanningTreeWeight (G.induce {v | part v = i})) (fun e ↦ w (e.map Subtype.val)) :=
      fun i ↦ exists_isTree_le_weight_eq_maxSpanningTreeWeight_of_connected (hcell i) _
    let T : ∀ i : Fin (M + 1), SimpleGraph {v | part v = i} := fun i ↦ (hT_ex i).choose
    have hT_tree : ∀ i, (T i).IsTree := fun i ↦ (hT_ex i).choose_spec.1
    have hT_le : ∀ i, T i ≤ G.induce {v | part v = i} := fun i ↦ (hT_ex i).choose_spec.2.1
    have hT_wt : ∀ i, (graphWeight (T i)) (fun e ↦ w (e.map Subtype.val)) =
        (maxSpanningTreeWeight (G.induce {v | part v = i})) (fun e ↦ w (e.map Subtype.val)) :=
      fun i ↦ (hT_ex i).choose_spec.2.2
    let Tmap : Fin (M + 1) → SimpleGraph V := fun i ↦ (T i).map (Function.Embedding.subtype _)
    have hTmap_le : ∀ i, Tmap i ≤ G := fun i ↦ map_le_iff_le_comap.mpr (hT_le i)
    have hcr_ex : ∀ j : Fin M,
        ∃ u v : V, part u = j.castSucc ∧ part v = j.succ ∧ G.Adj u v :=
      fun j ↦ hcross j.castSucc (by simp only [Fin.val_castSucc]; omega)
    let u : Fin M → V := fun j ↦ (hcr_ex j).choose
    let v : Fin M → V := fun j ↦ (hcr_ex j).choose_spec.choose
    have hu_part : ∀ j, part (u j) = j.castSucc := fun j ↦ (hcr_ex j).choose_spec.choose_spec.1
    have hv_part : ∀ j, part (v j) = j.succ := fun j ↦ (hcr_ex j).choose_spec.choose_spec.2.1
    have huv_adj : ∀ j, G.Adj (u j) (v j) := fun j ↦ (hcr_ex j).choose_spec.choose_spec.2.2
    let Ecross : Fin M → SimpleGraph V := fun j ↦ edge (u j) (v j)
    have hEcross_le : ∀ j, Ecross j ≤ G := by
      intro j a b hab
      rw [edge_adj] at hab
      rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv_adj j
      · exact (huv_adj j).symm
    let T_tot : SimpleGraph V := (⨆ i, Tmap i) ⊔ (⨆ j, Ecross j)
    have hTtot_le : T_tot ≤ G :=
      sup_le (iSup_le hTmap_le) (iSup_le hEcross_le)
    have hpwT : Pairwise fun i₁ i₂ ↦ Disjoint (Tmap i₁) (Tmap i₂) := by
      intro i₁ i₂ hne
      rw [disjoint_iff, eq_bot_iff]
      intro a b ⟨ha₁, ha₂⟩
      rw [map_adj] at ha₁ ha₂
      obtain ⟨a₁, _, _, ha₁_eq, _⟩ := ha₁
      obtain ⟨a₂, _, _, ha₂_eq, _⟩ := ha₂
      have h1 : part a = i₁ := ha₁_eq ▸ a₁.2
      have h2 : part a = i₂ := ha₂_eq ▸ a₂.2
      exact hne (h1.symm.trans h2)
    have hpwE : Pairwise fun j₁ j₂ ↦ Disjoint (Ecross j₁) (Ecross j₂) := by
      intro j₁ j₂ hne
      rw [disjoint_iff, eq_bot_iff]
      intro a b ⟨h₁, h₂⟩
      have hs₁ : s(a, b) = s(u j₁, v j₁) := by
        rw [edge_adj] at h₁
        rcases h₁.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap]
      have hs₂ : s(a, b) = s(u j₂, v j₂) := by
        rw [edge_adj] at h₂
        rcases h₂.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap]
      rcases Sym2.eq_iff.mp (hs₁.symm.trans hs₂) with ⟨hu, _⟩ | ⟨huv1, hvu1⟩
      · have hp : j₁.castSucc = j₂.castSucc := (hu_part j₁).symm.trans (hu ▸ hu_part j₂)
        exact hne (Fin.ext (by simpa using congrArg Fin.val hp))
      · have hp1 : part (u j₁) = part (v j₂) := congrArg part huv1
        have hp2 : part (v j₁) = part (u j₂) := congrArg part hvu1
        rw [hu_part, hv_part] at hp1 hp2
        have hv1 := congrArg Fin.val hp1
        have hv2 := congrArg Fin.val hp2
        simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2
        omega
    have hdjTE : Disjoint (⨆ i, Tmap i) (⨆ j, Ecross j) := by
      rw [disjoint_iff, eq_bot_iff]
      intro a b ⟨hT_adj, hE_adj⟩
      rw [iSup_adj] at hT_adj hE_adj
      obtain ⟨i, hi⟩ := hT_adj
      obtain ⟨j, hj⟩ := hE_adj
      rw [map_adj] at hi
      obtain ⟨a', b', _, rfl, rfl⟩ := hi
      have hpart_eq : part a'.1 = part b'.1 := a'.2.trans b'.2.symm
      rcases (edge_adj (u j) (v j) a'.1 b'.1).mp hj with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩
      · rw [h1, h2, hu_part, hv_part] at hpart_eq
        have hval := congrArg Fin.val hpart_eq
        simp only [Fin.val_castSucc, Fin.val_succ] at hval
        omega
      · rw [h1, h2, hv_part, hu_part] at hpart_eq
        have hval := congrArg Fin.val hpart_eq
        simp only [Fin.val_castSucc, Fin.val_succ] at hval
        omega
    have hcell_reach : ∀ i : Fin (M + 1), ∀ x y : V,
        part x = i → part y = i → T_tot.Reachable x y := by
      intro i x y hx hy
      have hsub : Tmap i ≤ T_tot := le_trans (le_iSup Tmap i) le_sup_left
      have hr : (T i).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := (hT_tree i).connected ⟨x, hx⟩ ⟨y, hy⟩
      exact (hr.map (Embedding.spanningCoe (T i)).toHom).mono hsub
    obtain ⟨⟨x₀, hx₀⟩⟩ := (hcell 0).nonempty
    have hreach_ind : ∀ k : ℕ, ∀ hk : k < M + 1, ∀ x : V,
        part x = ⟨k, hk⟩ → T_tot.Reachable x₀ x := by
      intro k
      induction k with
      | zero =>
        intro hk x hx
        exact hcell_reach 0 x₀ x hx₀ (Fin.ext (by simpa using congrArg Fin.val hx))
      | succ k ih =>
        intro hk x hx
        let j : Fin M := ⟨k, by omega⟩
        have hreach_u : T_tot.Reachable x₀ (u j) :=
          ih (by omega) (u j) (Fin.ext (by simpa [j] using congrArg Fin.val (hu_part j)))
        have hadj_uv : T_tot.Adj (u j) (v j) :=
          (le_sup_right : (⨆ j, Ecross j) ≤ T_tot)
            (le_iSup Ecross j
              ((edge_adj (u j) (v j) (u j) (v j)).mpr ⟨Or.inl ⟨rfl, rfl⟩, (huv_adj j).ne⟩))
        have hreach_vx : T_tot.Reachable (v j) x :=
          hcell_reach ⟨k + 1, hk⟩ (v j) x
            (Fin.ext (by simpa [j] using congrArg Fin.val (hv_part j))) hx
        exact hreach_u.trans (hadj_uv.reachable.trans hreach_vx)
    have hTtot_conn : T_tot.Connected :=
      let _ : Nonempty V := ⟨x₀⟩
      Connected.mk fun a b ↦
        (hreach_ind (part a).1 (part a).2 a (Fin.eta _ _)).symm.trans
          (hreach_ind (part b).1 (part b).2 b (Fin.eta _ _))
    let F : SimpleGraph V → Finset (Sym2 V) := fun H ↦ Finset.univ.filter (· ∈ H.edgeSet)
    have hF_card : ∀ H : SimpleGraph V, Nat.card H.edgeSet = (F H).card := by
      intro H
      have hcoe : (F H : Set (Sym2 V)) = H.edgeSet := by
        ext e
        simp [F]
      rw [← hcoe, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hF_Ttot : F T_tot = F (⨆ i, Tmap i) ∪ F (⨆ j, Ecross j) := by
      ext e
      simp [F, T_tot, edgeSet_sup]
    have hF_dj : Disjoint (F (⨆ i, Tmap i)) (F (⨆ j, Ecross j)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
      exact (disjoint_edgeSet.mpr hdjTE).le_bot ⟨he1, he2⟩
    have hF_iSupT : F (⨆ i, Tmap i) = Finset.univ.biUnion (fun i ↦ F (Tmap i)) := by
      ext e
      simp [F, edgeSet_iSup]
    have hF_iSupE : F (⨆ j, Ecross j) = Finset.univ.biUnion (fun j ↦ F (Ecross j)) := by
      ext e
      simp [F, edgeSet_iSup]
    have hcard_iSupT : (F (⨆ i, Tmap i)).card = ∑ i : Fin (M + 1), (F (Tmap i)).card := by
      rw [hF_iSupT]
      refine Finset.card_biUnion fun i₁ _ i₂ _ hne ↦ ?_
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
      exact (disjoint_edgeSet.mpr (hpwT hne)).le_bot ⟨he1, he2⟩
    have hcard_iSupE : (F (⨆ j, Ecross j)).card = ∑ j : Fin M, (F (Ecross j)).card := by
      rw [hF_iSupE]
      refine Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ ?_
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
      exact (disjoint_edgeSet.mpr (hpwE hne)).le_bot ⟨he1, he2⟩
    have hcard_Tmap : ∀ i : Fin (M + 1), (F (Tmap i)).card + 1 = Fintype.card {v | part v = i} := by
      intro i
      rw [← hF_card (Tmap i), Nat.card_coe_set_eq]
      have himg : (Tmap i).edgeSet.ncard = (T i).edgeSet.ncard := by
        change ((T i).map (Function.Embedding.subtype _)).edgeSet.ncard = (T i).edgeSet.ncard
        rw [edgeSet_map]
        exact Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
      rw [himg, (hT_tree i).ncard_edgeSet_add_one, Nat.card_eq_fintype_card]
    have hcard_Ecross : ∀ j : Fin M, (F (Ecross j)).card = 1 := by
      intro j
      have hsing : F (Ecross j) = {s(u j, v j)} := by
        ext e
        simp [F, Ecross, edgeSet_edge_of_ne (huv_adj j).ne]
      rw [hsing, Finset.card_singleton]
    have hsum_cells : ∑ i : Fin (M + 1), Fintype.card {v | part v = i} = Fintype.card V := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv part)
    have hTtot_card : Nat.card T_tot.edgeSet + 1 = Nat.card V := by
      rw [hF_card, hF_Ttot, Finset.card_union_of_disjoint hF_dj, hcard_iSupT, hcard_iSupE]
      simp_rw [hcard_Ecross, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]
      have hsum_add : ∑ i : Fin (M + 1), ((F (Tmap i)).card + 1) =
          (∑ i : Fin (M + 1), (F (Tmap i)).card) + (M + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
      have hsum_eq : ∑ i : Fin (M + 1), ((F (Tmap i)).card + 1) = Fintype.card V := by
        simpa only [hcard_Tmap] using hsum_cells
      rw [Nat.card_eq_fintype_card]
      omega
    have hTtot_tree : T_tot.IsTree := isTree_iff_connected_and_card.mpr ⟨hTtot_conn, hTtot_card⟩
    have hG_conn : G.Connected := hTtot_conn.mono hTtot_le
    have hwt_sum : ∑ i : Fin (M + 1), (graphWeight (Tmap i)) w ≤ (graphWeight T_tot) w := by
      rw [show T_tot = (⨆ i, Tmap i) ⊔ (⨆ j, Ecross j) from rfl,
        graphWeight_sup_of_disjoint hdjTE, graphWeight_iSup_of_pairwise_disjoint hpwT]
      have hcross_nn : 0 ≤ (graphWeight (⨆ j, Ecross j)) w :=
        graphWeight_nonneg fun e he ↦ hw e (edgeSet_mono (iSup_le hEcross_le) he)
      linarith
    have hwt_eq : ∀ i, (maxSpanningTreeWeight (G.induce {v | part v = i}))
        (fun e ↦ w (e.map Subtype.val)) = (graphWeight (Tmap i)) w := by
      intro i
      rw [← hT_wt i]
      exact (graphWeight_map_embedding (T i) (Function.Embedding.subtype _) w).symm
    simp_rw [hwt_eq]
    exact hwt_sum.trans (graphWeight_le_maxSpanningTreeWeight_of_isTree_of_connected hG_conn
      hTtot_tree hTtot_le)

end ForestStitching

/-! ### 4. Stability Under Vertex and Edge Deletion -/

section DeletionStability

variable {V : Type*}

/-- Deleting a vertex `v₀` whose induced complement `G.induce {v₀}ᶜ` is connected cannot increase
the maximum spanning tree weight when edge weights are nonnegative. -/
theorem maxSpanningTreeWeight_induce_compl_singleton_le [Finite V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} (v₀ : V) (hG : G.Connected) (hGc : (G.induce ({v₀}ᶜ : Set V)).Connected)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    (maxSpanningTreeWeight (G.induce ({v₀}ᶜ : Set V))) (fun e ↦ w (e.map Subtype.val)) ≤
      (maxSpanningTreeWeight G) w := by
  classical
  obtain ⟨T', hT'tree, hT'le, hT'wt⟩ :=
    exists_isTree_le_weight_eq_maxSpanningTreeWeight_of_connected hGc
      (fun e ↦ w (e.map Subtype.val))
  let A : SimpleGraph V := T'.map (Function.Embedding.subtype _)
  have hAG : A ≤ G := map_le_iff_le_comap.mpr hT'le
  have hAacyc : A.IsAcyclic := isAcyclic_map_embedding _ hT'tree.isAcyclic
  have hAwt : (graphWeight A) w = (graphWeight T') (fun e ↦ w (e.map Subtype.val)) :=
    graphWeight_map_embedding T' (Function.Embedding.subtype _) w
  rw [← hT'wt, ← hAwt]
  exact graphWeight_le_maxSpanningTreeWeight_of_isAcyclic hG hAG hAacyc hw

/-- Deleting a vertex `v₀` decreases the maximum spanning tree weight by at most
`(G.neighborSet v₀).ncard * L` whenever `0 ≤ w e ≤ L` on `G.edgeSet` and `G.induce {v₀}ᶜ` is
connected. -/
theorem maxSpanningTreeWeight_le_induce_compl_singleton_add [Finite V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {L : ℝ} (v₀ : V) (hG : G.Connected)
    (hGc : (G.induce ({v₀}ᶜ : Set V)).Connected) (hL : 0 ≤ L)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e ∧ w e ≤ L) :
    (maxSpanningTreeWeight G) w ≤
      (maxSpanningTreeWeight (G.induce ({v₀}ᶜ : Set V))) (fun e ↦ w (e.map Subtype.val)) +
        ((G.neighborSet v₀).ncard : ℝ) * L := by
  let _ := Fintype.ofFinite V
  classical
  obtain ⟨T, hTtree, hTG, hTwt⟩ :=
    exists_isTree_le_weight_eq_maxSpanningTreeWeight_of_connected hG w
  let T' : SimpleGraph ({v₀}ᶜ : Set V) := T.induce ({v₀}ᶜ : Set V)
  have hT'le : T' ≤ G.induce ({v₀}ᶜ : Set V) := comap_monotone _ hTG
  have hT'acyc : T'.IsAcyclic := hTtree.isAcyclic.induce _
  have hw_sub : ∀ e ∈ (G.induce ({v₀}ᶜ : Set V)).edgeSet, 0 ≤ w (e.map Subtype.val) := by
    intro e he
    refine (hw (e.map Subtype.val) ?_).1
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeSet, comap_adj] at he
      exact G.mem_edgeSet.mpr he
  have hT'wt_le : (graphWeight T') (fun e ↦ w (e.map Subtype.val)) ≤
      (maxSpanningTreeWeight (G.induce ({v₀}ᶜ : Set V))) (fun e ↦ w (e.map Subtype.val)) :=
    graphWeight_le_maxSpanningTreeWeight_of_isAcyclic hGc hT'le hT'acyc hw_sub
  let A : SimpleGraph V := T'.map (Function.Embedding.subtype _)
  let F_T : Finset (Sym2 V) := Finset.univ.filter (· ∈ T.edgeSet)
  let F_A : Finset (Sym2 V) := Finset.univ.filter (· ∈ A.edgeSet)
  let I : Finset (Sym2 V) := Finset.univ.filter (fun e ↦ e ∈ T.edgeSet ∧ v₀ ∈ e)
  have hmem_A : ∀ e : Sym2 V, e ∈ A.edgeSet ↔ e ∈ T.edgeSet ∧ v₀ ∉ e := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeSet]
      dsimp only [A]
      rw [map_adj]
      simp only [T', Function.Embedding.coe_subtype, comap_adj, Sym2.mem_iff, not_or]
      constructor
      · rintro ⟨a, b, hab, hax, hby⟩
        rw [← hax, ← hby]
        exact ⟨hab, (Set.mem_compl_singleton_iff.mp a.2).symm,
          (Set.mem_compl_singleton_iff.mp b.2).symm⟩
      · rintro ⟨hab, hx, hy⟩
        exact ⟨⟨x, Set.mem_compl_singleton_iff.mpr (Ne.symm hx)⟩,
          ⟨y, Set.mem_compl_singleton_iff.mpr (Ne.symm hy)⟩, hab, rfl, rfl⟩
  have hpart : F_T = F_A ∪ I := by
    ext e
    simp only [F_T, F_A, I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      hmem_A e]
    tauto
  have hdj : Disjoint F_A I := by
    rw [Finset.disjoint_left]
    intro e heA heI
    have h1 := (hmem_A e).mp (Finset.mem_filter.mp heA).2
    have h2 := (Finset.mem_filter.mp heI).2
    exact h1.2 h2.2
  have hT_split : (graphWeight T) w = (graphWeight A) w + ∑ e ∈ I, w e := by
    rw [graphWeight_eq_sum_filter, graphWeight_eq_sum_filter]
    change ∑ e ∈ F_T, w e = ∑ e ∈ F_A, w e + ∑ e ∈ I, w e
    rw [hpart, Finset.sum_union hdj]
  have hAwt : (graphWeight A) w = (graphWeight T') (fun e ↦ w (e.map Subtype.val)) :=
    graphWeight_map_embedding T' (Function.Embedding.subtype _) w
  have hI_sub : I ⊆ (T.neighborFinset v₀).image (fun u ↦ s(v₀, u)) := by
    intro e he
    obtain ⟨heT, hv₀⟩ := (Finset.mem_filter.mp he).2
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeSet] at heT
      rw [Sym2.mem_iff] at hv₀
      rw [Finset.mem_image]
      rcases hv₀ with rfl | rfl
      · exact ⟨y, (T.mem_neighborFinset v₀ y).mpr heT, rfl⟩
      · exact ⟨x, (T.mem_neighborFinset v₀ x).mpr heT.symm, Sym2.eq_swap⟩
  have hI_card : I.card ≤ (G.neighborSet v₀).ncard := by
    calc I.card ≤ ((T.neighborFinset v₀).image (fun u ↦ s(v₀, u))).card :=
          Finset.card_le_card hI_sub
      _ ≤ (T.neighborFinset v₀).card := Finset.card_image_le
      _ = (T.neighborSet v₀).ncard := by rw [T.card_neighborFinset_eq_degree, T.ncard_neighborSet]
      _ ≤ (G.neighborSet v₀).ncard :=
          Set.ncard_le_ncard (fun u hu ↦ hTG hu) (Set.toFinite _)
  have hI_sum : ∑ e ∈ I, w e ≤ ((G.neighborSet v₀).ncard : ℝ) * L := by
    calc ∑ e ∈ I, w e ≤ ∑ _e ∈ I, L :=
          Finset.sum_le_sum fun e he ↦ (hw e (edgeSet_mono hTG (Finset.mem_filter.mp he).2.1)).2
      _ = (I.card : ℝ) * L := by simp
      _ ≤ ((G.neighborSet v₀).ncard : ℝ) * L :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI_card) hL
  linarith [hTwt, hT_split, hAwt, hT'wt_le, hI_sum]

/-- Deleting a single edge `e₀` cannot increase `maxSpanningTreeWeight` when `((deleteEdge G) e₀)`
is
connected. -/
theorem sub_maxSpanningTreeWeight_deleteEdge_nonneg [Finite V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} (e₀ : Sym2 V) (hdel : ((deleteEdge G) e₀).Connected) :
    0 ≤ (maxSpanningTreeWeight G) w - (maxSpanningTreeWeight ((deleteEdge G) e₀)) w := by
  obtain ⟨T', hT'tree, hT'le, hT'wt⟩ :=
    exists_isTree_le_weight_eq_maxSpanningTreeWeight_of_connected hdel w
  have hG : G.Connected := hdel.mono (deleteEdge_le G e₀)
  have hle : (maxSpanningTreeWeight ((deleteEdge G) e₀)) w ≤ (maxSpanningTreeWeight G) w := by
    rw [← hT'wt]
    exact graphWeight_le_maxSpanningTreeWeight_of_isTree_of_connected hG hT'tree
      (hT'le.trans (deleteEdge_le G e₀))
  linarith

/-- Deleting an edge `e₀` reduces `maxSpanningTreeWeight` by at most `w e₀` if `e₀` lies in a
given optimal spanning tree `T_opt` of `G`, and by `0` otherwise. -/
theorem sub_maxSpanningTreeWeight_deleteEdge_le [Finite V] {G T_opt : SimpleGraph V}
    {w : Sym2 V → ℝ} (e₀ : Sym2 V) (hdel : ((deleteEdge G) e₀).Connected)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hT : T_opt.IsTree) (hTG : T_opt ≤ G)
    (hopt : (graphWeight T_opt) w = (maxSpanningTreeWeight G) w) :
    (maxSpanningTreeWeight G) w - (maxSpanningTreeWeight ((deleteEdge G) e₀)) w ≤
      let _ := Classical.decPred (· ∈ T_opt.edgeSet)
      if e₀ ∈ T_opt.edgeSet then w e₀ else 0 := by
  classical
  by_cases he : e₀ ∈ T_opt.edgeSet
  · rw [ite_eq_left he]
    have hsub_le : (deleteEdge T_opt) e₀ ≤ (deleteEdge G) e₀ := deleteEdge_mono hTG e₀
    have hacyc : ((deleteEdge T_opt) e₀).IsAcyclic := hT.isAcyclic.anti (deleteEdge_le _ _)
    have hw_del : ∀ e ∈ ((deleteEdge G) e₀).edgeSet, 0 ≤ w e :=
      fun e he' ↦ hw e (edgeSet_mono (deleteEdge_le _ _) he')
    have hle := graphWeight_le_maxSpanningTreeWeight_of_isAcyclic hdel hsub_le hacyc hw_del
    rw [graphWeight_sub_edge T_opt w he, hopt] at hle
    linarith
  · rw [ite_eq_right he]
    have hTdel : T_opt ≤ (deleteEdge G) e₀ := by
      intro u v huv
      refine (deleteEdge_adj G e₀ u v).mpr ⟨hTG huv, fun heq ↦ he ?_⟩
      rwa [← heq, mem_edgeSet]
    have hle := graphWeight_le_maxSpanningTreeWeight_of_isTree_of_connected (w := w) hdel hT hTdel
    rw [hopt] at hle
    linarith

/-- Absolute-difference bound for deleting an edge `e₀`. -/
theorem abs_sub_maxSpanningTreeWeight_deleteEdge_le [Finite V] {G T_opt : SimpleGraph V}
    {w : Sym2 V → ℝ} (e₀ : Sym2 V) (hdel : ((deleteEdge G) e₀).Connected)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hT : T_opt.IsTree) (hTG : T_opt ≤ G)
    (hopt : (graphWeight T_opt) w = (maxSpanningTreeWeight G) w) :
    |(maxSpanningTreeWeight G) w - (maxSpanningTreeWeight ((deleteEdge G) e₀)) w| ≤
      let _ := Classical.decPred (· ∈ T_opt.edgeSet)
      if e₀ ∈ T_opt.edgeSet then w e₀ else 0 := by
  classical
  dsimp only
  have h0 : (0 : ℝ) ≤ if e₀ ∈ T_opt.edgeSet then w e₀ else 0 := by
    split_ifs with h
    · exact hw e₀ (edgeSet_mono hTG h)
    · exact le_rfl
  have hle := sub_maxSpanningTreeWeight_deleteEdge_le e₀ hdel hw hT hTG hopt
  dsimp only at hle
  exact abs_le.mpr
    ⟨by linarith [sub_maxSpanningTreeWeight_deleteEdge_nonneg (w := w) e₀ hdel, h0], hle⟩

end DeletionStability

/-! ### 5. Simple-Path Forests and Their Weights -/

section SimplePath

variable {V : Type*}

/-- A consecutive-edge path on `v : Fin k → V` whose consecutive pairs are adjacent in `G` defines
a subgraph of `G`. -/
theorem fromEdgeSet_path_le {G : SimpleGraph V} {k : ℕ} {v : Fin k → V}
    (hadj : ∀ j : Fin (k - 1), G.Adj (v ⟨j.1, by omega⟩) (v ⟨j.1 + 1, by omega⟩)) :
    fromEdgeSet {e : Sym2 V |
      ∃ j : Fin (k - 1), e = s(v ⟨j.1, by omega⟩, v ⟨j.1 + 1, by omega⟩)} ≤ G := by
  refine G.fromEdgeSet_le.mpr ?_
  rintro e ⟨⟨j, rfl⟩, -⟩
  exact G.mem_edgeSet.mpr (hadj j)

private lemma path_edges_disjoint_diag {k : ℕ} {v : Fin k → V} (hv : Function.Injective v) :
    Disjoint {e : Sym2 V |
      ∃ j : Fin (k - 1), e = s(v ⟨j.1, by omega⟩, v ⟨j.1 + 1, by omega⟩)} Sym2.diagSet := by
  rw [Set.disjoint_left]
  rintro e ⟨j, rfl⟩ hdiag
  rw [Sym2.mem_diagSet, Sym2.mk_isDiag_iff] at hdiag
  have hfin := congrArg Fin.val (hv hdiag)
  dsimp only at hfin
  omega

/-- The graph formed by consecutive edges along an injective sequence `v : Fin k → V` is
acyclic. -/
theorem fromEdgeSet_path_isAcyclic {k : ℕ} {v : Fin k → V} (hv : Function.Injective v) :
    (fromEdgeSet {e : Sym2 V |
      ∃ j : Fin (k - 1), e = s(v ⟨j.1, by omega⟩, v ⟨j.1 + 1, by omega⟩)}).IsAcyclic := by
  classical
  let h : V → ℕ := fun x ↦ if hx : ∃ i : Fin k, v i = x then hx.choose.1 else 0
  have hh : ∀ i : Fin k, h (v i) = i.1 := by
    intro i
    have hex : ∃ i' : Fin k, v i' = v i := ⟨i, rfl⟩
    simp only [h, dite_eq_left hex]
    exact congrArg Fin.val (hv hex.choose_spec)
  refine isAcyclic_of_forall_adj_le_eq h ?_
  intro x y z hxy hxz hy hz
  rw [fromEdgeSet_adj] at hxy hxz
  obtain ⟨⟨j₁, hxy_eq⟩, hxy_ne⟩ := hxy.1, hxy.2
  obtain ⟨⟨j₂, hxz_eq⟩, hxz_ne⟩ := hxz.1, hxz.2
  have hj₁ : x = v ⟨j₁.1 + 1, by omega⟩ ∧ y = v ⟨j₁.1, by omega⟩ := by
    rcases Sym2.eq_iff.mp hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hh, hh] at hy
      dsimp only at hy
      omega
    · exact ⟨rfl, rfl⟩
  have hj₂ : x = v ⟨j₂.1 + 1, by omega⟩ ∧ z = v ⟨j₂.1, by omega⟩ := by
    rcases Sym2.eq_iff.mp hxz_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hh, hh] at hz
      dsimp only at hz
      omega
    · exact ⟨rfl, rfl⟩
  have hj_eq : j₁.1 = j₂.1 := by
    have hfin := congrArg Fin.val (hv (hj₁.1.symm.trans hj₂.1))
    dsimp only at hfin
    omega
  rw [hj₁.2, hj₂.2]
  exact congrArg v (Fin.ext hj_eq)

/-- The total edge weight of the path graph on an injective sequence `v : Fin k → V` equals the
sum of weights along the `k - 1` consecutive pairs. -/
theorem graphWeight_fromEdgeSet_path [Finite V] {k : ℕ} {v : Fin k → V}
    (hv : Function.Injective v) (w : Sym2 V → ℝ) :
    (graphWeight (fromEdgeSet {e : Sym2 V |
      ∃ j : Fin (k - 1), e = s(v ⟨j.1, by omega⟩, v ⟨j.1 + 1, by omega⟩)})) w =
        ∑ j : Fin (k - 1), w s(v ⟨j.1, by omega⟩, v ⟨j.1 + 1, by omega⟩) := by
  let _ := Fintype.ofFinite V
  classical
  let S : Set (Sym2 V) :=
    {e : Sym2 V | ∃ j : Fin (k - 1), e = s(v ⟨j.1, by omega⟩, v ⟨j.1 + 1, by omega⟩)}
  have hES : (fromEdgeSet S).edgeSet = S := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left.mpr (path_edges_disjoint_diag hv)]
  rw [graphWeight_eq_sum_filter]
  refine (Finset.sum_bij (fun j _ ↦ s(v ⟨j.1, by omega⟩, v ⟨j.1 + 1, by omega⟩))
    (fun j _ ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_) (fun e he ↦ ?_) (fun _ _ ↦ rfl)).symm
  · rw [Finset.mem_filter, hES]
    exact ⟨Finset.mem_univ _, j, rfl⟩
  · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by simpa using congrArg Fin.val (hv h1))
    · have ha := congrArg Fin.val (hv h1)
      have hb := congrArg Fin.val (hv h2)
      dsimp only at ha hb
      omega
  · rw [Finset.mem_filter, hES] at he
    obtain ⟨j, rfl⟩ := he.2
    exact ⟨j, Finset.mem_univ j, rfl⟩

end SimplePath

end Papers.arxiv_2608_08529

end
