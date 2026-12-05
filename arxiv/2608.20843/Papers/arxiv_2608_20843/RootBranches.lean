module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxuan Luo, Tingzeng Wu, Hong-Jian Lai,
   "On the Greedoid Tutte Polynomial for simple rooted graphs", arXiv:2608.20843,
   https://arxiv.org/abs/2608.20843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20843.RootedGraph

import TauCeti.Combinatorics.Graph.Simple

/-!
# Root-Branch Decomposition, Direct-Sum Product, and $K_2$ Characterization

This module develops under standard Lean axioms the root-branch decomposition of simple rooted
graphs, the greedoid direct-sum factorization of $T(\Gamma(G); x, y)$, and the characterization of
single-edge $K_2$ root branches for `arXiv:2608.20843`:

1. **Root branches over connected components of $G - r$**: for each connected component $C$ of
   $G - r$, the rooted induced subgraph $G_C = (G[V(C) \cup \{r\}], r)$
   (`RootedGraph.rootBranch`), recovery $G_C - r = C$ (`RootedGraph.deleteRoot_rootBranch`),
   connectedness (`RootedGraph.rootBranch_connected`), vertex intersection
   $V(G_{C_1}) \cap V(G_{C_2}) = \{r\}$ (`RootedGraph.vertexSet_rootBranch_inter`), and the
   disjoint edge partition $E(G) = \bigsqcup_C E(G_C)$ on loopless rooted multigraphs.
2. **Greedoid direct-sum decomposition and Tutte product formula**: the finite component set
   `RootedGraph.rootBranchFinset`, the direct-sum identity
   $\mathcal{F}(G) = \bigoplus_C \mathcal{F}(G_C)$
   (`RootedGraph.feasibleFinsets_eq_greedoidPiDirectSum_rootBranch`), the product formula
   $T(\Gamma(G); x, y) = \prod_C T(\Gamma(G_C); x, y)$
   (`RootedGraph.greedoidTuttePoly_eq_prod_rootBranch`), and $\mathrm{ord}_x$ additivity across
   root branches (`RootedGraph.ordX_greedoidTuttePoly_eq_sum_rootBranch`).
3. **$K_2$ characterization and bijection with root-adjacent leaves**: multigraph isomorphism to
   $K_2$ (`RootedGraph.IsIsoK2`, `RootedGraph.isIsoK2_iff_exists`, `RootedGraph.isIsoK2_iff`), the
   evaluation $T(\Gamma(K_2); x, y) = x$ (`RootedGraph.greedoidTuttePoly_eq_X_zero_of_isIsoK2`),
   the equivalence between $G_C \cong K_2$ and $V(C) = \{v\}$ with $v \in L_r(G)$
   (`RootedGraph.isIsoK2_rootBranch_iff`), and the bijection counting $K_2$ root branches by
   $\ell_r(G)$ (`RootedGraph.card_filter_isIsoK2_rootBranch_eq_rootLeafCount`,
   `RootedGraph.ncard_isIsoK2_rootBranch_eq_rootLeafCount`,
   `RootedGraph.sum_ite_isIsoK2_rootBranch_eq_rootLeafCount`).

## Main declarations

* `Papers.arxiv_2608_20843.RootedGraph.rootBranch`,
  `Papers.arxiv_2608_20843.RootedGraph.deleteRoot_rootBranch`,
  `Papers.arxiv_2608_20843.RootedGraph.deleteRoot_rootBranch_connected`,
  `Papers.arxiv_2608_20843.RootedGraph.rootBranch_connected`: root branch
  $G_C = G[V(C) \cup \{r\}]$, root-deletion recovery, and connectedness.
* `Papers.arxiv_2608_20843.RootedGraph.vertexSet_rootBranch_inter`,
  `Papers.arxiv_2608_20843.RootedGraph.existsUnique_mem_edgeSet_rootBranch`,
  `Papers.arxiv_2608_20843.RootedGraph.edgeSet_eq_iUnion_rootBranch`,
  `Papers.arxiv_2608_20843.RootedGraph.disjoint_edgeSet_rootBranch`: vertex intersection and
  disjoint edge partition across root branches.
* `Papers.arxiv_2608_20843.RootedGraph.rootBranchFinset`,
  `Papers.arxiv_2608_20843.RootedGraph.feasibleFinsets_eq_greedoidPiDirectSum_rootBranch`,
  `Papers.arxiv_2608_20843.RootedGraph.greedoidTuttePoly_eq_prod_rootBranch`,
  `Papers.arxiv_2608_20843.RootedGraph.ordX_greedoidTuttePoly_eq_sum_rootBranch`: direct-sum
  decomposition of $\Gamma(G)$ and product factorization of $T(\Gamma(G); x, y)$.
* `Papers.arxiv_2608_20843.RootedGraph.IsIsoK2`,
  `Papers.arxiv_2608_20843.RootedGraph.isIsoK2_iff_exists`,
  `Papers.arxiv_2608_20843.RootedGraph.isIsoK2_iff`,
  `Papers.arxiv_2608_20843.RootedGraph.greedoidTuttePoly_eq_X_zero_of_isIsoK2`,
  `Papers.arxiv_2608_20843.RootedGraph.evalXZero_greedoidTuttePoly_of_isIsoK2`,
  `Papers.arxiv_2608_20843.RootedGraph.ordX_greedoidTuttePoly_of_isIsoK2`: $K_2$ isomorphism
  predicate, structural criteria, and greedoid Tutte evaluation $T(\Gamma(K_2); x, y) = x$.
* `Papers.arxiv_2608_20843.RootedGraph.isIsoK2_rootBranch_iff`,
  `Papers.arxiv_2608_20843.RootedGraph.card_filter_isIsoK2_rootBranch_eq_rootLeafCount`,
  `Papers.arxiv_2608_20843.RootedGraph.ncard_isIsoK2_rootBranch_eq_rootLeafCount`,
  `Papers.arxiv_2608_20843.RootedGraph.sum_ite_isIsoK2_rootBranch_eq_rootLeafCount`:
  bijection between $K_2$ root branches and root-adjacent leaves in $L_r(G)$.

## Source correspondence

Source file:
`On_the_Greedoid_Tutte_polynomial_for_simple_rooted_graphs.tex`:

* , , and
  (via `Greedoid.IsGreedoid.greedoidTuttePoly_greedoidDirectSum` and
  `Greedoid.IsGreedoid.greedoidTuttePoly_greedoidPiDirectSum`): `RootedGraph.rootBranch`,
  `RootedGraph.deleteRoot_rootBranch`, `RootedGraph.deleteRoot_rootBranch_connected`,
  `RootedGraph.rootBranch_connected`, `RootedGraph.vertexSet_rootBranch_inter`,
  `RootedGraph.existsUnique_mem_edgeSet_rootBranch`, `RootedGraph.edgeSet_eq_iUnion_rootBranch`,
  `RootedGraph.disjoint_edgeSet_rootBranch`, `RootedGraph.rootBranchFinset`,
  `RootedGraph.rootBranchFinset_nonempty`, `RootedGraph.edgeFinset_eq_biUnion_rootBranch`,
  `RootedGraph.pairwiseDisjoint_edgeFinset_rootBranch`,
  `RootedGraph.feasibleFinsets_eq_greedoidPiDirectSum_rootBranch`,
  `RootedGraph.greedoidTuttePoly_eq_prod_rootBranch`,
  `RootedGraph.ordX_greedoidTuttePoly_eq_sum_rootBranch`.
* Post- $K_2$ computation and root-leaf correspondence (lines 620–628):
  `RootedGraph.IsIsoK2`, `RootedGraph.isIsoK2_iff_exists`, `RootedGraph.isIsoK2_iff`,
  `RootedGraph.greedoidTuttePoly_eq_X_zero_of_isIsoK2`,
  `RootedGraph.evalXZero_greedoidTuttePoly_of_isIsoK2`,
  `RootedGraph.ordX_greedoidTuttePoly_of_isIsoK2`, `RootedGraph.isIsoK2_rootBranch_iff`,
  `RootedGraph.card_filter_isIsoK2_rootBranch_eq_rootLeafCount`,
  `RootedGraph.ncard_isIsoK2_rootBranch_eq_rootLeafCount`,
  `RootedGraph.sum_ite_isIsoK2_rootBranch_eq_rootLeafCount`,
  `RootedGraph.sum_ordX_rootBranch_eq_rootLeafCount_of_forall_not_isIsoK2`.

## Formalization Notes

None.
-/

public section

open Set Function PaperLib
open scoped BigOperators Graph Sym2

namespace Papers.arxiv_2608_20843

private theorem exists_crossing_edge_of_walk {α β : Type*} {H : Graph α β} {S : Set α}
    {u w : α} (p : H.Walk u w) (hu : u ∈ S) (hw : w ∉ S) :
    ∃ e x y, e ∈ p.edges ∧ H.IsLink e x y ∧ x ∈ S ∧ y ∉ S := by
  induction p with
  | nil => exact (hw hu).elim
  | @cons x z w e h q ih =>
    by_cases hz : z ∈ S
    · obtain ⟨e', x', y', he', hlink, hx', hy'⟩ := ih hz hw
      exact ⟨e', x', y', by rw [Graph.Walk.edges_cons]; exact List.mem_cons_of_mem e he',
        hlink, hx', hy'⟩
    · exact ⟨e, x, z, by rw [Graph.Walk.edges_cons]; exact List.mem_cons_self, h, hu, hz⟩

namespace RootedGraph

/-! ### Part 1: Root Branches and Edge Partition over Components of $G - r$ -/

section RootBranchStructure

variable {α β : Type*}

/-- For a connected component `C` of `G.deleteRoot`, the *root branch* `G.rootBranch C` is the
rooted induced subgraph $(G[V(C) \cup \{r\}], r)$. -/
def rootBranch (G : RootedGraph α β) (C : G.deleteRoot.ConnectedComponent) : RootedGraph α β where
  graph := G.graph.induce (V(C.1) ∪ {G.root})
  root := G.root
  root_mem := mem_union_right _ (mem_singleton G.root)

/-- Unfolding characterization of `RootedGraph.rootBranch`. -/
theorem rootBranch_def (G : RootedGraph α β) (C : G.deleteRoot.ConnectedComponent) :
    G.rootBranch C =
      { graph := G.graph.induce (V(C.1) ∪ {G.root})
        root := G.root
        root_mem := mem_union_right _ (mem_singleton G.root) } := by
  rw [rootBranch]

@[simp]
theorem rootBranch_graph (G : RootedGraph α β) (C : G.deleteRoot.ConnectedComponent) :
    (G.rootBranch C).graph = G.graph.induce (V(C.1) ∪ {G.root}) := by rw [rootBranch]

@[simp]
theorem rootBranch_root (G : RootedGraph α β) (C : G.deleteRoot.ConnectedComponent) :
    (G.rootBranch C).root = G.root := by rw [rootBranch]

theorem vertexSet_rootBranch (G : RootedGraph α β) (C : G.deleteRoot.ConnectedComponent) :
    V((G.rootBranch C).graph) = V(C.1) ∪ {G.root} := by
  rw [rootBranch_graph, Graph.vertexSet_induce]

theorem root_notMem_component (G : RootedGraph α β) (C : G.deleteRoot.ConnectedComponent) :
    G.root ∉ V(C.1) :=
  fun hr ↦ G.root_notMem_vertexSet_deleteRoot (C.2.le.vertexSet_mono hr)

theorem vertexSet_component_subset (G : RootedGraph α β) (C : G.deleteRoot.ConnectedComponent) :
    V(C.1) ⊆ V(G.graph) :=
  C.2.le.vertexSet_mono.trans G.deleteRoot_le_graph.vertexSet_mono

theorem rootBranch_le_graph (G : RootedGraph α β) (C : G.deleteRoot.ConnectedComponent) :
    (G.rootBranch C).graph ≤ G.graph := by
  rw [rootBranch_graph]
  exact G.graph.induce_le (union_subset (G.vertexSet_component_subset C)
    (singleton_subset_iff.mpr G.root_mem))

theorem rootBranch_isInducedSubgraph (G : RootedGraph α β)
    (C : G.deleteRoot.ConnectedComponent) : (G.rootBranch C).graph ≤i G.graph := by
  refine ⟨G.rootBranch_le_graph C, fun e x y hxy hx hy ↦ ?_⟩
  rw [G.vertexSet_rootBranch C] at hx hy
  rw [G.rootBranch_graph C, Graph.induce_isLink]
  exact ⟨hxy, hx, hy⟩

/-- Finiteness of `V(G.graph)` transfers to every root branch `G.rootBranch C`. -/
instance instFiniteVertexSetRootBranch (G : RootedGraph α β) [Finite V(G.graph)]
    (C : G.deleteRoot.ConnectedComponent) : Finite V((G.rootBranch C).graph) :=
  ((Set.toFinite V(G.graph)).subset (G.rootBranch_le_graph C).vertexSet_mono).to_subtype

/-- Finiteness of `E(G.graph)` transfers to every root branch `G.rootBranch C`. -/
instance instFiniteEdgeSetRootBranch (G : RootedGraph α β) [Finite E(G.graph)]
    (C : G.deleteRoot.ConnectedComponent) : Finite E((G.rootBranch C).graph) :=
  ((Set.toFinite E(G.graph)).subset (G.rootBranch_le_graph C).edgeSet_mono).to_subtype

/-- Simplicity of `G.graph` transfers to every root branch `G.rootBranch C`. -/
instance instSimpleRootBranch (G : RootedGraph α β) [G.graph.Simple]
    (C : G.deleteRoot.ConnectedComponent) : (G.rootBranch C).graph.Simple :=
  Graph.Simple.anti (G.rootBranch_le_graph C)

/-- Looplessness of `G.graph` transfers to every root branch `G.rootBranch C`. -/
instance instLooplessRootBranch (G : RootedGraph α β) [G.graph.Loopless]
    (C : G.deleteRoot.ConnectedComponent) : (G.rootBranch C).graph.Loopless :=
  Graph.Loopless.anti (G.rootBranch_le_graph C)

/-- On a finite-vertex rooted multigraph, `V((G.rootBranch C).graph).ncard = V(C.1).ncard + 1`. -/
theorem ncard_vertexSet_rootBranch (G : RootedGraph α β) [Finite V(G.graph)]
    (C : G.deleteRoot.ConnectedComponent) :
    V((G.rootBranch C).graph).ncard = V(C.1).ncard + 1 := by
  have hfinC : V(C.1).Finite := (Set.toFinite V(G.graph)).subset (G.vertexSet_component_subset C)
  rw [G.vertexSet_rootBranch C, union_comm, singleton_union,
    Set.ncard_insert_of_notMem (G.root_notMem_component C) hfinC]

/-- Every root branch of a finite-vertex rooted multigraph has at least two vertices. -/
theorem two_le_ncard_vertexSet_rootBranch (G : RootedGraph α β) [Finite V(G.graph)]
    (C : G.deleteRoot.ConnectedComponent) : 2 ≤ V((G.rootBranch C).graph).ncard := by
  have hfinC : V(C.1).Finite := (Set.toFinite V(G.graph)).subset (G.vertexSet_component_subset C)
  have hpos : 0 < V(C.1).ncard := (Set.ncard_pos hfinC).mpr C.2.nonempty
  rw [G.ncard_vertexSet_rootBranch C]; omega

/-- Deleting the root from `G.rootBranch C` recovers the connected component `C.1`. -/
@[simp]
theorem deleteRoot_rootBranch (G : RootedGraph α β) (C : G.deleteRoot.ConnectedComponent) :
    (G.rootBranch C).deleteRoot = C.1 := by
  have hrC : G.root ∉ V(C.1) := G.root_notMem_component C
  refine Graph.ext ?_ fun e x y ↦ ?_
  · ext v
    simp only [vertexSet_deleteRoot, rootBranch_root, rootBranch_graph, Graph.vertexSet_induce,
      mem_sdiff, mem_union, mem_singleton_iff]
    exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne, fun hv ↦ ⟨Or.inl hv, fun hvr ↦ hrC (hvr ▸ hv)⟩⟩
  · simp only [deleteRoot_isLink, rootBranch_root, rootBranch_graph, Graph.induce_isLink,
      mem_union, mem_singleton_iff]
    refine ⟨?_, fun hxyC ↦ ?_⟩
    · rintro ⟨⟨hxy, hx, hy⟩, hxr, hyr⟩
      exact C.2.isInducedSubgraph.isLink_of_mem_mem
        ((G.deleteRoot_isLink e x y).mpr ⟨hxy, hxr, hyr⟩)
        (hx.resolve_right hxr) (hy.resolve_right hyr)
    · rcases (G.deleteRoot_isLink e x y).mp (hxyC.mono C.2.le) with ⟨hxyG, hxr, hyr⟩
      exact ⟨⟨hxyG, Or.inl hxyC.left_mem, Or.inl hxyC.right_mem⟩, hxr, hyr⟩

/-- Deleting the root from any root branch `G.rootBranch C` yields a connected graph. -/
theorem deleteRoot_rootBranch_connected (G : RootedGraph α β)
    (C : G.deleteRoot.ConnectedComponent) : ((G.rootBranch C).deleteRoot).Connected := by
  rw [G.deleteRoot_rootBranch C]; exact C.2.connected

/-- When `G.graph` is connected, every root branch `G.rootBranch C` is connected. -/
theorem rootBranch_connected (G : RootedGraph α β) (hconn : G.graph.Connected)
    (C : G.deleteRoot.ConnectedComponent) : (G.rootBranch C).graph.Connected := by
  obtain ⟨v₀, hv₀⟩ := C.2.nonempty
  obtain ⟨-, ⟨p⟩⟩ :=
    Graph.reachable_def.mp (hconn.reachable (G.vertexSet_component_subset C hv₀) G.root_mem)
  obtain ⟨e, x, y, -, hxyG, hxC, hy_not_C⟩ :=
    exists_crossing_edge_of_walk p hv₀ (G.root_notMem_component C)
  have hy_eq : y = G.root := by
    by_contra hyr
    have hxr : x ≠ G.root := fun h ↦ G.root_notMem_component C (h ▸ hxC)
    have hxy_del : G.deleteRoot.IsLink e x y := (G.deleteRoot_isLink e x y).mpr ⟨hxyG, hxr, hyr⟩
    exact hy_not_C ((C.2.isClosedSubgraph.mem_iff_of_isLink hxy_del).mp hxC)
  subst hy_eq
  have hrx : (G.rootBranch C).graph.Reachable G.root x := by
    refine Graph.IsLink.reachable (e := e) ?_
    rw [G.rootBranch_graph C, Graph.induce_isLink]
    exact ⟨hxyG.symm, Or.inr (mem_singleton G.root), Or.inl hxC⟩
  have hC_le : C.1 ≤ (G.rootBranch C).graph :=
    G.deleteRoot_rootBranch C ▸ (G.rootBranch C).deleteRoot_le_graph
  rw [Graph.connected_iff_forall_reachable]
  have hreach : ∀ z ∈ V((G.rootBranch C).graph), (G.rootBranch C).graph.Reachable G.root z := by
    intro z hz
    rw [G.vertexSet_rootBranch C, mem_union, mem_singleton_iff] at hz
    rcases hz with hzC | rfl
    · exact hrx.trans ((C.2.connected.reachable hxC hzC).mono hC_le)
    · exact Graph.Reachable.refl (G.rootBranch C).root_mem
  exact ⟨(G.rootBranch C).vertexSet_nonempty,
    fun a b ha hb ↦ (hreach a ha).symm.trans (hreach b hb)⟩

/-- Distinct root branches share only the root vertex `G.root`. -/
theorem vertexSet_rootBranch_inter (G : RootedGraph α β) {C₁ C₂ : G.deleteRoot.ConnectedComponent}
    (hne : C₁ ≠ C₂) : V((G.rootBranch C₁).graph) ∩ V((G.rootBranch C₂).graph) = {G.root} := by
  ext v
  simp only [rootBranch_graph, Graph.vertexSet_induce, mem_inter_iff, mem_union,
    mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨Or.inr rfl, Or.inr rfl⟩⟩
  rintro ⟨hv₁ | hvr₁, hv₂ | hvr₂⟩
  · exact (hne (Graph.ConnectedComponent.eq_of_mem_of_mem hv₁ hv₂)).elim
  · exact hvr₂
  · exact hvr₁
  · exact hvr₁

/-- In a loopless rooted multigraph, every edge `e ∈ E(G.graph)` belongs to a unique root
branch. -/
theorem existsUnique_mem_edgeSet_rootBranch (G : RootedGraph α β) [G.graph.Loopless] {e : β}
    (he : e ∈ E(G.graph)) :
    ∃! C : G.deleteRoot.ConnectedComponent, e ∈ E((G.rootBranch C).graph) := by
  obtain ⟨x, y, hxy⟩ := G.graph.exists_isLink_of_mem_edgeSet he
  have hne : x ≠ y := hxy.ne
  by_cases hxr : x = G.root
  · subst hxr
    have hyr : y ≠ G.root := hne.symm
    have hy_del : y ∈ V(G.deleteRoot) :=
      (G.mem_vertexSet_deleteRoot_iff y).mpr ⟨hxy.right_mem, hyr⟩
    let C := G.deleteRoot.connectedComponentOf y hy_del
    refine ⟨C, ?_, fun C' heC' ↦ ?_⟩
    · refine Graph.IsLink.edge_mem (x := G.root) (y := y) ?_
      rw [G.rootBranch_graph C, Graph.induce_isLink]
      exact ⟨hxy, Or.inr (mem_singleton G.root),
        Or.inl (Graph.mem_vertexSet_connectedComponentOf_self hy_del)⟩
    · obtain ⟨a, b, habC'⟩ := (G.rootBranch C').graph.exists_isLink_of_mem_edgeSet heC'
      rw [G.rootBranch_graph C', Graph.induce_isLink] at habC'
      rcases habC' with ⟨hab, ha, hb⟩
      have hyC' : y ∈ V(C'.1) ∪ {G.root} := by
        rcases hxy.right_eq_or_eq hab with rfl | rfl <;> assumption
      exact Graph.ConnectedComponent.eq_of_mem_of_mem (hyC'.resolve_right hyr)
        (Graph.mem_vertexSet_connectedComponentOf_self hy_del)
  · have hx_del : x ∈ V(G.deleteRoot) :=
      (G.mem_vertexSet_deleteRoot_iff x).mpr ⟨hxy.left_mem, hxr⟩
    let C := G.deleteRoot.connectedComponentOf x hx_del
    have hxC : x ∈ V(C.1) := Graph.mem_vertexSet_connectedComponentOf_self hx_del
    have hy_mem : y ∈ V(C.1) ∪ {G.root} := by
      by_cases hyr : y = G.root
      · exact Or.inr (mem_singleton_iff.mpr hyr)
      · exact Or.inl ((C.2.isClosedSubgraph.mem_iff_of_isLink
          ((G.deleteRoot_isLink e x y).mpr ⟨hxy, hxr, hyr⟩)).mp hxC)
    refine ⟨C, ?_, fun C' heC' ↦ ?_⟩
    · refine Graph.IsLink.edge_mem (x := x) (y := y) ?_
      rw [G.rootBranch_graph C, Graph.induce_isLink]
      exact ⟨hxy, Or.inl hxC, hy_mem⟩
    · obtain ⟨a, b, habC'⟩ := (G.rootBranch C').graph.exists_isLink_of_mem_edgeSet heC'
      rw [G.rootBranch_graph C', Graph.induce_isLink] at habC'
      rcases habC' with ⟨hab, ha, hb⟩
      have hxC' : x ∈ V(C'.1) ∪ {G.root} := by
        rcases hxy.left_eq_or_eq hab with rfl | rfl <;> assumption
      exact Graph.ConnectedComponent.eq_of_mem_of_mem (hxC'.resolve_right hxr) hxC

/-- Edge-set decomposition $E(G) = \bigcup_C E(G_C)$ across all root branches of a loopless rooted
multigraph. -/
theorem edgeSet_eq_iUnion_rootBranch (G : RootedGraph α β) [G.graph.Loopless] :
    E(G.graph) = ⋃ C : G.deleteRoot.ConnectedComponent, E((G.rootBranch C).graph) := by
  ext e; simp only [mem_iUnion]
  exact ⟨fun he ↦ let ⟨C, hC, _⟩ := G.existsUnique_mem_edgeSet_rootBranch he; ⟨C, hC⟩,
    fun ⟨C, hC⟩ ↦ (G.rootBranch_le_graph C).edgeSet_mono hC⟩

/-- Distinct root branches of a loopless rooted multigraph have disjoint edge sets. -/
theorem disjoint_edgeSet_rootBranch (G : RootedGraph α β) [G.graph.Loopless]
    {C₁ C₂ : G.deleteRoot.ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint E((G.rootBranch C₁).graph) E((G.rootBranch C₂).graph) := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  obtain ⟨_, -, huniq⟩ :=
    G.existsUnique_mem_edgeSet_rootBranch ((G.rootBranch_le_graph C₁).edgeSet_mono he₁)
  exact hne ((huniq C₁ he₁).trans (huniq C₂ he₂).symm)

end RootBranchStructure

/-! ### Part 2: Finite Root-Branch Direct Sum and Tutte Product Formula -/

section DirectSumProduct

variable {α β : Type*}

/-- The finite set of connected components of `G.deleteRoot` when `V(G.graph)` is finite. -/
noncomputable def rootBranchFinset (G : RootedGraph α β) [Finite V(G.graph)] :
    Finset G.deleteRoot.ConnectedComponent :=
  (Set.toFinite (Set.univ : Set G.deleteRoot.ConnectedComponent)).toFinset

/-- Unfolding characterization of `RootedGraph.rootBranchFinset`. -/
theorem rootBranchFinset_def (G : RootedGraph α β) [Finite V(G.graph)] :
    G.rootBranchFinset =
      (Set.toFinite (Set.univ : Set G.deleteRoot.ConnectedComponent)).toFinset := by
  rw [rootBranchFinset]

@[simp]
theorem mem_rootBranchFinset (G : RootedGraph α β) [Finite V(G.graph)]
    (C : G.deleteRoot.ConnectedComponent) : C ∈ G.rootBranchFinset := by
  simp [rootBranchFinset_def]

/-- When `2 ≤ V(G.graph).ncard`, `G.rootBranchFinset` is nonempty. -/
theorem rootBranchFinset_nonempty (G : RootedGraph α β) [Finite V(G.graph)]
    (hV : 2 ≤ V(G.graph).ncard) : G.rootBranchFinset.Nonempty := by
  have hne : (V(G.graph) \ {G.root}).Nonempty := by
    by_contra hemp
    have hEq : V(G.graph) = {G.root} := by
      ext v; simp only [mem_singleton_iff]
      exact ⟨fun hv ↦ by_contra fun hvr ↦ hemp ⟨v, hv, hvr⟩, fun h ↦ h ▸ G.root_mem⟩
    rw [hEq, Set.ncard_singleton] at hV; omega
  obtain ⟨v, hv⟩ := hne
  rw [← G.vertexSet_deleteRoot] at hv
  exact ⟨G.deleteRoot.connectedComponentOf v hv, G.mem_rootBranchFinset _⟩

theorem edgeFinset_eq_biUnion_rootBranch (G : RootedGraph α β) [Finite V(G.graph)]
    [G.graph.Simple] [DecidableEq β] :
    G.edgeFinset = G.rootBranchFinset.biUnion (fun C ↦ (G.rootBranch C).edgeFinset) := by
  ext e
  simp only [mem_edgeFinset, Finset.mem_biUnion, mem_rootBranchFinset, true_and]
  rw [G.edgeSet_eq_iUnion_rootBranch, mem_iUnion]

theorem pairwiseDisjoint_edgeFinset_rootBranch (G : RootedGraph α β) [Finite V(G.graph)]
    [G.graph.Simple] :
    (G.rootBranchFinset : Set G.deleteRoot.ConnectedComponent).PairwiseDisjoint
      (fun C ↦ (G.rootBranch C).edgeFinset) := by
  intro C₁ _ C₂ _ hne
  change Disjoint (G.rootBranch C₁).edgeFinset (G.rootBranch C₂).edgeFinset
  rw [← Finset.disjoint_coe, (G.rootBranch C₁).coe_edgeFinset, (G.rootBranch C₂).coe_edgeFinset]
  exact G.disjoint_edgeSet_rootBranch hne

/-- **Direct-Sum Decomposition of Feasible Sets**: On a finite simple rooted graph `G`, the
feasible family `G.feasibleFinsets` equals the indexed greedoid direct sum of
`(G.rootBranch C).feasibleFinsets` across `C ∈ G.rootBranchFinset`. -/
theorem feasibleFinsets_eq_greedoidPiDirectSum_rootBranch (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple] [DecidableEq β] :
    G.feasibleFinsets =
      Greedoid.greedoidPiDirectSum G.rootBranchFinset
        (fun C ↦ (G.rootBranch C).feasibleFinsets) := by
  ext F
  rw [Greedoid.mem_greedoidPiDirectSum_iff]
  constructor
  · intro hF
    have hF_feas : G.IsFeasible (F : Set β) := (G.mem_feasibleFinsets_iff F).mp hF
    rcases (G.isFeasible_iff (F : Set β)).mp hF_feas with ⟨hF_sub_E, hT_tree, _⟩
    let T : Graph α β := G.rootComp (F : Set β)
    have hT_le : T ≤ G.graph := G.rootComp_le_graph (F : Set β)
    have hET : E(T) = (F : Set β) := hF_feas.edgeSet_rootComp_eq
    refine ⟨fun C ↦ F ∩ (G.rootBranch C).edgeFinset, fun C _ ↦ ?_, ?_⟩
    · rw [(G.rootBranch C).mem_feasibleFinsets_iff, (G.rootBranch C).isFeasible_iff_exists_isTree,
        G.rootBranch_root C]
      let BC : Graph α β := (G.rootBranch C).graph
      let TC : Graph α β := T.induce (V(T) ∩ V(BC))
      have hVTC : V(TC) = V(T) ∩ V(BC) := Graph.vertexSet_induce _ _
      have hTC_le_T : TC ≤ T := T.induce_le inter_subset_left
      have hTC_le_BC : TC ≤ BC :=
        (G.rootBranch_isInducedSubgraph C).le_of_le_subset (hTC_le_T.trans hT_le)
          (hVTC ▸ inter_subset_right)
      have hrTC : G.root ∈ V(TC) :=
        hVTC ▸ ⟨G.root_mem_vertexSet_rootComp (F : Set β), (G.rootBranch C).root_mem⟩
      have hETC : E(TC) = ((F ∩ (G.rootBranch C).edgeFinset : Finset β) : Set β) := by
        ext e
        simp only [Finset.coe_inter, Finset.mem_coe, mem_inter_iff, mem_edgeFinset]
        refine ⟨fun heTC ↦ ⟨Finset.mem_coe.mp (hET ▸ hTC_le_T.edgeSet_mono heTC),
          hTC_le_BC.edgeSet_mono heTC⟩, ?_⟩
        rintro ⟨heF, heBC⟩
        obtain ⟨x, y, hxyT⟩ := T.exists_isLink_of_mem_edgeSet (hET.symm ▸ Finset.mem_coe.mpr heF)
        obtain ⟨a, b, habBC⟩ := BC.exists_isLink_of_mem_edgeSet heBC
        have habG : G.graph.IsLink e a b := habBC.mono (G.rootBranch_le_graph C)
        have haBC : a ∈ V(BC) := habBC.left_mem
        have hbBC : b ∈ V(BC) := habBC.right_mem
        have hxyG : G.graph.IsLink e x y := hxyT.mono hT_le
        have hxBC : x ∈ V(BC) := by rcases hxyG.left_eq_or_eq habG with rfl | rfl <;> assumption
        have hyBC : y ∈ V(BC) := by rcases hxyG.right_eq_or_eq habG with rfl | rfl <;> assumption
        refine Graph.IsLink.edge_mem (x := x) (y := y) ?_
        rw [Graph.induce_isLink]
        exact ⟨hxyT, ⟨hxyT.left_mem, hxBC⟩, ⟨hxyT.right_mem, hyBC⟩⟩
      have hTC_conn : TC.Connected := by
        rw [Graph.connected_iff_forall_reachable]
        have hreach : ∀ v ∈ V(TC), TC.Reachable G.root v := by
          intro v hv
          rcases eq_or_ne v G.root with rfl | hvr
          · exact Graph.Reachable.refl hrTC
          · rw [hVTC] at hv
            rcases hv with ⟨hvT, hvBC⟩
            have hvC : v ∈ V(C.1) := by
              change v ∈ V((G.rootBranch C).graph) at hvBC
              rw [G.vertexSet_rootBranch C, mem_union, mem_singleton_iff] at hvBC
              exact hvBC.resolve_right hvr
            obtain ⟨p, hp⟩ :=
              (hT_tree.connected.reachable (G.root_mem_vertexSet_rootComp (F : Set β))
                hvT).exists_isPath
            cases p with
            | nil => exact (hvr rfl).elim
            | @cons _ u₀ _ e₀ h₀ q =>
              obtain ⟨_, hr_not_q⟩ := (Graph.Walk.isPath_cons e₀ h₀ q).mp hp
              have hq_del_edges : ∀ f ∈ q.edges, f ∈ E(G.deleteRoot) := by
                intro f hf
                obtain ⟨a, b, hab⟩ := T.exists_isLink_of_mem_edgeSet (q.edges_subset_edgeSet hf)
                have ha_ne : a ≠ G.root :=
                  fun h ↦ hr_not_q (h ▸ q.mem_support_of_isLink_of_mem_edges hab hf)
                have hb_ne : b ≠ G.root :=
                  fun h ↦ hr_not_q (h ▸ q.mem_support_of_isLink_of_mem_edges hab.symm hf)
                exact ((G.deleteRoot_isLink f a b).mpr ⟨hab.mono hT_le, ha_ne, hb_ne⟩).edge_mem
              let q_del : G.deleteRoot.Walk u₀ v :=
                (q.mapLe hT_le).transfer G.deleteRoot_le_graph
                  (fun f hf ↦ hq_del_edges f (by simpa using hf))
              have hu₀_del : u₀ ∈ V(G.deleteRoot) :=
                (G.mem_vertexSet_deleteRoot_iff u₀).mpr
                  ⟨hT_le.vertexSet_mono h₀.right_mem, fun h ↦ hr_not_q (h ▸ q.start_mem_support)⟩
              have hsupp_C : ∀ z ∈ q.support, z ∈ V(C.1) := fun z hz ↦
                C.2.isClosedSubgraph.mem_vertexSet_of_reachable hvC
                  ((q_del.reachable_walkGraph_of_mem_support q_del.end_mem_support
                    (by simpa [q_del] using hz)).mono (q_del.walkGraph_le hu₀_del))
              let p₀ : T.Walk G.root v := Graph.Walk.cons e₀ h₀ q
              have hp₀_TC : ∀ f ∈ p₀.edges, f ∈ E(TC) := by
                intro f hf
                obtain ⟨a, b, hab⟩ := T.exists_isLink_of_mem_edgeSet (p₀.edges_subset_edgeSet hf)
                have hmem_BC : ∀ w ∈ p₀.support, w ∈ V(BC) := by
                  intro w hw
                  change w ∈ V((G.rootBranch C).graph)
                  rw [G.vertexSet_rootBranch C]
                  rw [Graph.Walk.support_cons, List.mem_cons] at hw
                  exact hw.elim (fun h ↦ Or.inr (mem_singleton_iff.mpr h)) (Or.inl ∘ hsupp_C w)
                refine Graph.IsLink.edge_mem (x := a) (y := b) ?_
                rw [Graph.induce_isLink]
                exact ⟨hab,
                  ⟨hab.left_mem, hmem_BC a (p₀.mem_support_of_isLink_of_mem_edges hab hf)⟩,
                  ⟨hab.right_mem, hmem_BC b (p₀.mem_support_of_isLink_of_mem_edges hab.symm hf)⟩⟩
              exact (p₀.transfer hTC_le_T hp₀_TC).reachable hrTC
        exact ⟨⟨G.root, hrTC⟩, fun a b ha hb ↦ (hreach a ha).symm.trans (hreach b hb)⟩
      exact ⟨TC, hTC_le_BC, hrTC,
        (Graph.isTree_def TC).mpr ⟨hTC_conn, hT_tree.isForest.anti hTC_le_T⟩, hETC⟩
    · have hF_sub : F ⊆ G.edgeFinset := by
        rw [← Finset.coe_subset, G.coe_edgeFinset]; exact hF_sub_E
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_inter, mem_rootBranchFinset, true_and]
      refine ⟨fun heF ↦ ?_, fun ⟨_, heF, _⟩ ↦ heF⟩
      have heE : e ∈ G.edgeFinset := hF_sub heF
      rw [G.edgeFinset_eq_biUnion_rootBranch, Finset.mem_biUnion] at heE
      obtain ⟨C, _, heC⟩ := heE
      exact ⟨C, heF, heC⟩
  · rintro ⟨f, hf, rfl⟩
    let TC : G.deleteRoot.ConnectedComponent → Graph α β :=
      fun C ↦ (G.rootBranch C).rootComp (f C : Set β)
    have hf_feas : ∀ C, (G.rootBranch C).IsFeasible (f C : Set β) :=
      fun C ↦ ((G.rootBranch C).mem_feasibleFinsets_iff (f C)).mp
        (hf C (G.mem_rootBranchFinset C))
    have hTC_tree : ∀ C, (TC C).IsTree :=
      fun C ↦ (((G.rootBranch C).isFeasible_iff _).mp (hf_feas C)).2.1
    have hETC : ∀ C, E(TC C) = (f C : Set β) := fun C ↦ (hf_feas C).edgeSet_rootComp_eq
    have hTC_le_BC : ∀ C, TC C ≤ (G.rootBranch C).graph :=
      fun C ↦ (G.rootBranch C).rootComp_le_graph (f C : Set β)
    have hTC_le_G : ∀ C, TC C ≤ G.graph :=
      fun C ↦ (hTC_le_BC C).trans (G.rootBranch_le_graph C)
    have hf_sub : ∀ C ∈ G.rootBranchFinset, f C ⊆ (G.rootBranch C).edgeFinset := by
      intro C _
      rw [← Finset.coe_subset, (G.rootBranch C).coe_edgeFinset]
      exact (((G.rootBranch C).isFeasible_iff _).mp (hf_feas C)).1
    have hf_disj :
        (G.rootBranchFinset : Set G.deleteRoot.ConnectedComponent).PairwiseDisjoint f :=
      fun C₁ hC₁ C₂ hC₂ hne ↦
        (G.pairwiseDisjoint_edgeFinset_rootBranch hC₁ hC₂ hne).mono (hf_sub C₁ hC₁)
          (hf_sub C₂ hC₂)
    classical
    have hfinV : ∀ C, V(TC C).Finite :=
      fun C ↦ (Set.toFinite V((G.rootBranch C).graph)).subset (hTC_le_BC C).vertexSet_mono
    have hfinW : ∀ C, (V(TC C) \ {G.root}).Finite := fun C ↦ (hfinV C).sdiff
    let W : G.deleteRoot.ConnectedComponent → Finset α := fun C ↦ (hfinW C).toFinset
    have hW_sub_C : ∀ C, (W C : Set α) ⊆ V(C.1) := by
      intro C v hv
      simp only [W, Finset.mem_coe, Set.Finite.mem_toFinset, mem_sdiff, mem_singleton_iff] at hv
      have hvBC : v ∈ V((G.rootBranch C).graph) := (hTC_le_BC C).vertexSet_mono hv.1
      rw [G.vertexSet_rootBranch C, mem_union, mem_singleton_iff] at hvBC
      exact hvBC.resolve_right hv.2
    have hW_disj :
        (G.rootBranchFinset : Set G.deleteRoot.ConnectedComponent).PairwiseDisjoint W := by
      intro C₁ _ C₂ _ hne
      change Disjoint (W C₁) (W C₂)
      rw [← Finset.disjoint_coe, Set.disjoint_left]
      exact fun _ hv₁ hv₂ ↦
        hne (Graph.ConnectedComponent.eq_of_mem_of_mem (hW_sub_C C₁ hv₁) (hW_sub_C C₂ hv₂))
    have hr_not_W : G.root ∉ G.rootBranchFinset.biUnion W := by
      simp only [Finset.mem_biUnion, mem_rootBranchFinset, true_and, not_exists]
      exact fun C hrW ↦ (G.root_notMem_component C) (hW_sub_C C hrW)
    have hW_card : ∀ C, (W C).card = (f C).card := by
      intro C
      have hinstV : Finite V(TC C) := (hfinV C).to_subtype
      have hcardV : V(TC C).ncard = (f C).card + 1 := by
        rw [@Graph.IsTree.ncard_vertexSet_eq_ncard_edgeSet_add_one _ _ (TC C) hinstV (hTC_tree C),
          hETC C, Set.ncard_coe_finset]
      have hrTC : G.root ∈ V(TC C) :=
        G.rootBranch_root C ▸ (G.rootBranch C).root_mem_vertexSet_rootComp (f C : Set β)
      have hsdiff := Set.ncard_sdiff_singleton_add_one hrTC (hfinV C)
      have hW_ncard : (W C).card = (V(TC C) \ {G.root}).ncard :=
        (Set.ncard_eq_toFinset_card _ (hfinW C)).symm
      omega
    let VFin : Finset α := insert G.root (G.rootBranchFinset.biUnion W)
    let F_all : Finset β := G.rootBranchFinset.biUnion f
    let T : Graph α β := (G.graph.induce (VFin : Set α)).restrict (F_all : Set β)
    have hVT : V(T) = (VFin : Set α) := by
      simp [T, Graph.vertexSet_restrict, Graph.vertexSet_induce]
    have hVFin_sub : (VFin : Set α) ⊆ V(G.graph) := by
      intro v hv
      simp only [VFin, Finset.coe_insert, Finset.coe_biUnion, mem_insert_iff, mem_iUnion] at hv
      exact hv.elim (fun h ↦ h ▸ G.root_mem)
        fun ⟨C, _, hvW⟩ ↦ G.vertexSet_component_subset C (hW_sub_C C hvW)
    have hT_le_G : T ≤ G.graph := Graph.restrict_le.trans (G.graph.induce_le hVFin_sub)
    have hTC_le_T : ∀ C, TC C ≤ T := by
      intro C
      have hV_sub : V(TC C) ⊆ (VFin : Set α) := by
        intro v hv
        by_cases hvr : v = G.root
        · exact hvr ▸ Finset.mem_insert_self G.root _
        · refine Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨C, G.mem_rootBranchFinset C, ?_⟩)
          simp only [W, Set.Finite.mem_toFinset]; exact ⟨hv, hvr⟩
      refine ⟨by rwa [hVT], fun e x y hxy ↦ ?_⟩
      rw [Graph.restrict_isLink, Graph.induce_isLink]
      have he_fC : e ∈ f C := Finset.mem_coe.mp (hETC C ▸ hxy.edge_mem)
      exact ⟨Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨C, G.mem_rootBranchFinset C, he_fC⟩),
        hxy.mono (hTC_le_G C), hV_sub hxy.left_mem, hV_sub hxy.right_mem⟩
    have hET : E(T) = (F_all : Set β) := by
      refine Subset.antisymm (Graph.edgeSet_restrict _ _ ▸ inter_subset_right) fun e he ↦ ?_
      rw [Finset.mem_coe, Finset.mem_biUnion] at he
      obtain ⟨C, _, heC⟩ := he
      exact (hTC_le_T C).edgeSet_mono (hETC C ▸ Finset.mem_coe.mpr heC)
    have hrT : G.root ∈ V(T) := hVT ▸ Finset.mem_insert_self G.root _
    have hT_conn : T.Connected := by
      rw [Graph.connected_iff_forall_reachable]
      have hreach : ∀ v ∈ V(T), T.Reachable G.root v := by
        intro v hv
        rw [hVT, Finset.mem_coe, Finset.mem_insert] at hv
        rcases hv with rfl | hv_bi
        · exact Graph.Reachable.refl hrT
        · obtain ⟨C, _, hvW⟩ := Finset.mem_biUnion.mp hv_bi
          simp only [W, Set.Finite.mem_toFinset] at hvW
          have hrTC : G.root ∈ V(TC C) :=
            G.rootBranch_root C ▸ (G.rootBranch C).root_mem_vertexSet_rootComp (f C : Set β)
          exact ((hTC_tree C).connected.reachable hrTC hvW.1).mono (hTC_le_T C)
      exact ⟨⟨G.root, hrT⟩, fun a b ha hb ↦ (hreach a ha).symm.trans (hreach b hb)⟩
    have hVT_fin : Finite V(T) := (hVT ▸ VFin.finite_toSet).to_subtype
    have hET_fin : Finite E(T) := (hET ▸ F_all.finite_toSet).to_subtype
    have hT_tree : T.IsTree := by
      rw [@Graph.isTree_iff_connected_and_ncard_vertexSet_eq _ _ T hVT_fin hET_fin]
      refine ⟨hT_conn, ?_⟩
      rw [hVT, Set.ncard_coe_finset, hET, Set.ncard_coe_finset,
        Finset.card_insert_of_notMem hr_not_W, Finset.card_biUnion hW_disj,
        Finset.card_biUnion hf_disj]
      simp_rw [hW_card]
    rw [G.mem_feasibleFinsets_iff, G.isFeasible_iff_exists_isTree]
    exact ⟨T, hT_le_G, hrT, hT_tree, hET⟩

/-- **Root-Branch Product Formula**: For any finite simple rooted graph `G`, the greedoid Tutte
polynomial factors across its root branches:
$T(\Gamma(G); x, y) = \prod_C T(\Gamma(G_C); x, y)$. -/
theorem greedoidTuttePoly_eq_prod_rootBranch (G : RootedGraph α β) [Finite V(G.graph)]
    [G.graph.Simple] :
    G.greedoidTuttePoly = ∏ C ∈ G.rootBranchFinset, (G.rootBranch C).greedoidTuttePoly := by
  classical
  rw [G.greedoidTuttePoly_def, G.edgeFinset_eq_biUnion_rootBranch,
    G.feasibleFinsets_eq_greedoidPiDirectSum_rootBranch,
    Greedoid.IsGreedoid.greedoidTuttePoly_greedoidPiDirectSum
      (fun C _ ↦ (G.rootBranch C).isGreedoid) G.pairwiseDisjoint_edgeFinset_rootBranch]
  exact Finset.prod_congr rfl fun C _ ↦ ((G.rootBranch C).greedoidTuttePoly_def).symm

/-- Additivity of `ordX` across the root branches of a finite simple rooted graph `G`. -/
theorem ordX_greedoidTuttePoly_eq_sum_rootBranch (G : RootedGraph α β) [Finite V(G.graph)]
    [G.graph.Simple] :
    ordX G.greedoidTuttePoly =
      ∑ C ∈ G.rootBranchFinset, ordX (G.rootBranch C).greedoidTuttePoly := by
  rw [G.greedoidTuttePoly_eq_prod_rootBranch,
    ordX_prod _ _ (fun C _ ↦ (G.rootBranch C).greedoidTuttePoly_ne_zero)]

end DirectSumProduct

/-! ### Part 3: $K_2$ Characterization and Bijection with Root-Adjacent Leaves -/

section K2Characterization

variable {α β : Type*}

/-- A multigraph `H` is isomorphic to $K_2$ (`RootedGraph.IsIsoK2 H`) when there exists a
multigraph isomorphism `H.Iso (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)))`. -/
def IsIsoK2 (H : Graph α β) : Prop :=
  Nonempty (H.Iso (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))))

/-- Unfolding characterization of `RootedGraph.IsIsoK2`. -/
theorem isIsoK2_def (H : Graph α β) :
    IsIsoK2 H = Nonempty (H.Iso (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)))) := by
  rw [IsIsoK2]

private theorem edgeSet_ofSimpleGraph_top_fin2 :
    E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))) = {s((0 : Fin 2), 1)} := by
  ext p
  induction p using Sym2.ind with
  | _ a b => fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap]

/-- Explicit single-edge characterization of `RootedGraph.IsIsoK2`. -/
theorem isIsoK2_iff_exists (H : Graph α β) :
    IsIsoK2 H ↔ ∃ (u v : α) (e : β), u ≠ v ∧ V(H) = {u, v} ∧ E(H) = {e} ∧ H.IsLink e u v := by
  let K2 : Graph (Fin 2) (Sym2 (Fin 2)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
  have hEK2 : E(K2) = {s((0 : Fin 2), 1)} := edgeSet_ofSimpleGraph_top_fin2
  rw [isIsoK2_def]
  constructor
  · rintro ⟨Φ⟩
    let u₀ : V(H) := Φ.vertexEquiv.symm ⟨0, trivial⟩
    let v₀ : V(H) := Φ.vertexEquiv.symm ⟨1, trivial⟩
    have heK2_mem : s((0 : Fin 2), 1) ∈ E(K2) := hEK2 ▸ mem_singleton _
    let e₀ : E(H) := Φ.edgeEquiv.symm ⟨s(0, 1), heK2_mem⟩
    have huv : u₀.1 ≠ v₀.1 := fun hEq ↦
      absurd (congrArg Subtype.val (Φ.vertexEquiv.symm.injective (Subtype.ext hEq))) (by decide)
    have hVH : V(H) = {u₀.1, v₀.1} := by
      ext x; simp only [mem_insert_iff, mem_singleton_iff]
      refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ u₀.2) (fun h ↦ h ▸ v₀.2)⟩
      let y := Φ.vertexEquiv ⟨x, hx⟩
      have hx_eq : (⟨x, hx⟩ : V(H)) = Φ.vertexEquiv.symm y :=
        (Φ.vertexEquiv.symm_apply_apply _).symm
      rcases y with ⟨i, _⟩
      fin_cases i
      · exact Or.inl (congrArg Subtype.val hx_eq)
      · exact Or.inr (congrArg Subtype.val hx_eq)
    have hEH : E(H) = {e₀.1} := by
      ext f; simp only [mem_singleton_iff]
      refine ⟨fun hf ↦ ?_, fun h ↦ h ▸ e₀.2⟩
      let g := Φ.edgeEquiv ⟨f, hf⟩
      have hg : g.1 = s(0, 1) := mem_singleton_iff.mp (hEK2 ▸ g.2)
      have hf_eq : (⟨f, hf⟩ : E(H)) = e₀ :=
        (Φ.edgeEquiv.symm_apply_apply ⟨f, hf⟩).symm.trans
          (congrArg Φ.edgeEquiv.symm (Subtype.ext hg))
      exact congrArg Subtype.val hf_eq
    have hlink : H.IsLink e₀.1 u₀.1 v₀.1 :=
      (Φ.map_isLink_iff e₀ u₀ v₀).mp (by simp [u₀, v₀, e₀])
    exact ⟨u₀.1, v₀.1, e₀.1, huv, hVH, hEH, hlink⟩
  · rintro ⟨u, v, e, huv, hVH, hEH, hlink⟩
    have hu : u ∈ V(H) := hVH ▸ mem_insert u {v}
    have hv : v ∈ V(H) := hVH ▸ mem_insert_of_mem u (mem_singleton v)
    have he : e ∈ E(H) := hEH ▸ mem_singleton e
    let vFun : V(K2) → V(H) := fun i ↦ if i.1 = 0 then ⟨u, hu⟩ else ⟨v, hv⟩
    have hvBij : Function.Bijective vFun := by
      refine ⟨fun ⟨ia, _⟩ ⟨ib, _⟩ hab ↦ ?_, fun ⟨xval, hx⟩ ↦ ?_⟩
      · fin_cases ia <;> fin_cases ib
        · rfl
        · exact (huv (congrArg Subtype.val hab)).elim
        · exact (huv (congrArg Subtype.val hab).symm).elim
        · rfl
      · rcases (by simpa [hVH] using hx : xval = u ∨ xval = v) with rfl | rfl
        · exact ⟨⟨0, trivial⟩, rfl⟩
        · exact ⟨⟨1, trivial⟩, rfl⟩
    let eFun : E(K2) → E(H) := fun _ ↦ ⟨e, he⟩
    have heK2_eq : ∀ x : E(K2), x.1 = s(0, 1) := fun x ↦ by
      have hm : x.1 ∈ ({s(0, 1)} : Set (Sym2 (Fin 2))) := hEK2 ▸ x.2
      exact mem_singleton_iff.mp hm
    have heBij : Function.Bijective eFun :=
      ⟨fun a b _ ↦ Subtype.ext ((heK2_eq a).trans (heK2_eq b).symm),
       fun f ↦ ⟨⟨s(0, 1), hEK2.symm ▸ mem_singleton _⟩,
        Subtype.ext (by
          have hm : f.1 ∈ ({e} : Set β) := hEH ▸ f.2
          exact (mem_singleton_iff.mp hm).symm)⟩⟩
    have hnot_uu : ¬ H.IsLoopAt e u := by
      rw [← Graph.isLink_self_iff]; intro huu
      rcases hlink.symm.left_eq_or_eq huu with hvu | hvu <;> exact huv hvu.symm
    have hnot_vv : ¬ H.IsLoopAt e v := by
      rw [← Graph.isLink_self_iff]; intro hvv
      rcases hlink.left_eq_or_eq hvv with huv' | huv' <;> exact huv huv'
    let Ψ : K2.Iso H :=
      { vertexEquiv := Equiv.ofBijective vFun hvBij
        edgeEquiv := Equiv.ofBijective eFun heBij
        map_isLink_iff := fun f ⟨ia, _⟩ ⟨ib, _⟩ ↦ by
          have hf : f.1 = s(0, 1) := heK2_eq f
          fin_cases ia <;> fin_cases ib
          · change H.IsLink e u u ↔ K2.IsLink f.1 0 0; rw [hf]; simp [K2, hnot_uu]
          · change H.IsLink e u v ↔ K2.IsLink f.1 0 1; rw [hf]; simp [K2, hlink]
          · change H.IsLink e v u ↔ K2.IsLink f.1 1 0
            rw [hf]; simp [K2, hlink.symm, Sym2.eq_swap]
          · change H.IsLink e v v ↔ K2.IsLink f.1 1 1; rw [hf]; simp [K2, hnot_vv] }
    exact ⟨Ψ.symm⟩

/-- Simple-connected characterization of `RootedGraph.IsIsoK2`: a multigraph `H` is isomorphic to
$K_2$ if and only if `H` is simple, connected, and has `V(H).ncard = 2`. -/
theorem isIsoK2_iff (H : Graph α β) :
    IsIsoK2 H ↔ H.Simple ∧ H.Connected ∧ V(H).ncard = 2 := by
  rw [isIsoK2_iff_exists]
  constructor
  · rintro ⟨u, v, e, huv, hVH, hEH, hlink⟩
    have hSimple : H.Simple :=
      { not_isLoopAt := fun f x hloop ↦ by
          have hfe : f = e := by simpa [hEH] using hloop.edge_mem
          subst hfe; rw [← Graph.isLink_self_iff] at hloop
          rcases hlink.left_eq_or_eq hloop with rfl | rfl <;>
            (rcases hlink.symm.left_eq_or_eq hloop with hvu | hvu <;> exact huv hvu.symm)
        eq_of_isLink := fun f₁ f₂ _ _ hf₁ hf₂ ↦
          (by simpa [hEH] using hf₁.edge_mem : f₁ = e).trans
            (by simpa [hEH] using hf₂.edge_mem : f₂ = e).symm }
    have hConn : H.Connected := by
      rw [Graph.connected_iff_forall_reachable, hVH]
      refine ⟨⟨u, mem_insert u {v}⟩, fun a b ha hb ↦ ?_⟩
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact Graph.Reachable.refl hlink.left_mem
      · exact mem_singleton_iff.mp hb ▸ hlink.reachable
      · exact mem_singleton_iff.mp ha ▸ hlink.symm.reachable
      · rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb]
        exact Graph.Reachable.refl hlink.right_mem
    exact ⟨hSimple, hConn, hVH ▸ Set.ncard_pair huv⟩
  · rintro ⟨hSimple, hConn, hcard⟩
    obtain ⟨u, v, huv, hVH⟩ := Set.ncard_eq_two.mp hcard
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp
      (hConn.reachable (hVH ▸ mem_insert u {v}) (hVH ▸ mem_insert_of_mem u (mem_singleton v)))
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ e hlink _ =>
      have hw : w = v := by
        have hwV : w ∈ V(H) := hlink.right_mem
        rw [hVH, mem_insert_iff, mem_singleton_iff] at hwV
        exact hwV.resolve_left (Ne.symm hlink.ne)
      subst w
      have hEH : E(H) = {e} := by
        ext f; simp only [mem_singleton_iff]
        refine ⟨fun hf ↦ ?_, fun hfe ↦ hfe ▸ hlink.edge_mem⟩
        obtain ⟨a, b, hab⟩ := H.exists_isLink_of_mem_edgeSet hf
        have ha : a = u ∨ a = v := by simpa [hVH] using hab.left_mem
        have hb : b = u ∨ b = v := by simpa [hVH] using hab.right_mem
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab.ne rfl).elim
        · exact hab.eq hlink
        · exact hab.symm.eq hlink
        · exact (hab.ne rfl).elim
      exact ⟨u, v, e, huv, hVH, hEH, hlink⟩

/-- **Greedoid Tutte Polynomial of $K_2$**: Whenever `IsIsoK2 G.graph`, the greedoid Tutte
polynomial $T(\Gamma(G); x, y)$ equals $x$ (`MvPolynomial.X 0`). -/
theorem greedoidTuttePoly_eq_X_zero_of_isIsoK2 (G : RootedGraph α β) [Finite E(G.graph)]
    (hK2 : IsIsoK2 G.graph) : G.greedoidTuttePoly = MvPolynomial.X 0 := by
  classical
  obtain ⟨_, hConn, hcard⟩ := (isIsoK2_iff G.graph).mp hK2
  obtain ⟨_, _, e, -, -, hEG, -⟩ := (isIsoK2_iff_exists G.graph).mp hK2
  have hedge : G.edgeFinset = {e} := by ext f; simp [hEG]
  have hfull : G.fullGreedoidRank = 1 := by
    rw [G.fullGreedoidRank_eq_ncard_vertexSet_sub_one hConn, hcard]
  have hr_single : Greedoid.greedoidRank G.feasibleFinsets {e} = 1 := by
    rw [← hedge, ← G.greedoidRank_def, ← G.fullGreedoidRank_def, hfull]
  have hpow : ({e} : Finset β).powerset = {∅, {e}} := by ext A; simp [Finset.subset_singleton_iff]
  rw [G.greedoidTuttePoly_def, Greedoid.greedoidTuttePoly_def, hedge, hpow,
    Finset.sum_pair (Finset.empty_ne_singleton e), Greedoid.greedoidRank_empty, hr_single,
    Finset.card_empty, Finset.card_singleton]
  ring

@[simp]
theorem evalXZero_greedoidTuttePoly_of_isIsoK2 (G : RootedGraph α β) [Finite E(G.graph)]
    (hK2 : IsIsoK2 G.graph) : evalXZero G.greedoidTuttePoly = 0 := by
  rw [G.greedoidTuttePoly_eq_X_zero_of_isIsoK2 hK2, evalXZero_X_zero]

@[simp]
theorem ordX_greedoidTuttePoly_of_isIsoK2 (G : RootedGraph α β) [Finite E(G.graph)]
    (hK2 : IsIsoK2 G.graph) : ordX G.greedoidTuttePoly = 1 := by
  rw [G.greedoidTuttePoly_eq_X_zero_of_isIsoK2 hK2, ordX_X_zero]

/-- **Characterization of Single-Edge Root Branches**: In a simple rooted multigraph `G`, a root
branch `G.rootBranch C` is isomorphic to $K_2$ if and only if `V(C.1) = {v}` for some
root-adjacent leaf `v ∈ G.rootLeafSet`. -/
theorem isIsoK2_rootBranch_iff (G : RootedGraph α β) [G.graph.Simple]
    (C : G.deleteRoot.ConnectedComponent) :
    IsIsoK2 (G.rootBranch C).graph ↔ ∃ v ∈ G.rootLeafSet, V(C.1) = {v} := by
  constructor
  · intro hK2
    obtain ⟨_, hConn, hcard⟩ := (isIsoK2_iff (G.rootBranch C).graph).mp hK2
    rw [G.vertexSet_rootBranch C, union_comm, singleton_union] at hcard
    have hfin_ins : (insert G.root V(C.1)).Finite := Set.finite_of_ncard_pos (by omega)
    have hfin_C : V(C.1).Finite := hfin_ins.subset (subset_insert G.root V(C.1))
    rw [Set.ncard_insert_of_notMem (G.root_notMem_component C) hfin_C] at hcard
    obtain ⟨v, hv_eq⟩ := Set.ncard_eq_one.mp (by omega : V(C.1).ncard = 1)
    have hvC : v ∈ V(C.1) := hv_eq ▸ mem_singleton v
    have hvBC : v ∈ V((G.rootBranch C).graph) := G.vertexSet_rootBranch C ▸ Or.inl hvC
    have hvr : v ≠ G.root := fun h ↦ G.root_notMem_component C (h ▸ hvC)
    have hadj_BC : (G.rootBranch C).graph.Adj G.root v := by
      obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hConn.reachable (G.rootBranch C).root_mem hvBC)
      cases p with
      | nil => exact (hvr rfl).elim
      | @cons _ w _ e hlink _ =>
        have hw : w = v := by
          have hwV : w ∈ V(C.1) ∪ {G.root} := G.vertexSet_rootBranch C ▸ hlink.right_mem
          exact hwV.elim (fun hwC ↦ by rwa [hv_eq, mem_singleton_iff] at hwC)
            fun hwr ↦ (hlink.ne (mem_singleton_iff.mp hwr).symm).elim
        subst w; exact hlink.adj
    obtain ⟨e₀, he₀⟩ := hadj_BC.mono (G.rootBranch_le_graph C)
    have hleaf : G.graph.IsLeaf v := by
      rw [Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt]
      refine ⟨⟨e₀, he₀.inc_right, fun f ⟨w, hfw⟩ ↦ ?_⟩, fun f ↦ G.graph.not_isLoopAt f v⟩
      have hwr : w = G.root := by
        by_contra hne_r
        have hfw_del : G.deleteRoot.IsLink f v w :=
          (G.deleteRoot_isLink f v w).mpr ⟨hfw, hvr, hne_r⟩
        have hwC : w ∈ V(C.1) := (C.2.isClosedSubgraph.mem_iff_of_isLink hfw_del).mp hvC
        rw [hv_eq, mem_singleton_iff] at hwC
        exact hfw.ne hwC.symm
      subst w; exact hfw.symm.eq he₀
    exact ⟨v, (G.mem_rootLeafSet_iff_isLeaf v).mpr ⟨hvr, ⟨e₀, he₀⟩, hleaf⟩, hv_eq⟩
  · rintro ⟨v, hv_leaf, hv_eq⟩
    rcases (G.mem_rootLeafSet_iff v).mp hv_leaf with ⟨hvr, ⟨e, he⟩, _⟩
    rw [isIsoK2_iff]
    refine ⟨inferInstance, ?_, ?_⟩
    · have hlink_BC : (G.rootBranch C).graph.IsLink e G.root v := by
        rw [G.rootBranch_graph C, Graph.induce_isLink]
        exact ⟨he, Or.inr (mem_singleton G.root), Or.inl (hv_eq ▸ mem_singleton v)⟩
      rw [Graph.connected_iff_forall_reachable, G.vertexSet_rootBranch C, hv_eq]
      refine ⟨⟨G.root, Or.inr (mem_singleton G.root)⟩, fun a b ha hb ↦ ?_⟩
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb]
      · exact Graph.Reachable.refl hlink_BC.right_mem
      · exact hlink_BC.symm.reachable
      · exact hlink_BC.reachable
      · exact Graph.Reachable.refl hlink_BC.left_mem
    · rw [G.vertexSet_rootBranch C, hv_eq, singleton_union, Set.ncard_pair hvr]

/-- **Count of $K_2$ Root Branches Equals $\ell_r(G)$**: In any finite simple rooted graph `G`,
the number of root branches isomorphic to $K_2$ equals `G.rootLeafCount`. -/
theorem card_filter_isIsoK2_rootBranch_eq_rootLeafCount (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple]
    [DecidablePred (fun C : G.deleteRoot.ConnectedComponent ↦ IsIsoK2 (G.rootBranch C).graph)] :
    (G.rootBranchFinset.filter (fun C ↦ IsIsoK2 (G.rootBranch C).graph)).card =
      G.rootLeafCount := by
  have hleaf_fin : G.rootLeafSet.Finite :=
    (Set.toFinite V(G.graph)).subset G.rootLeafSet_subset_vertexSet
  rw [G.rootLeafCount_def, Set.ncard_eq_toFinset_card G.rootLeafSet hleaf_fin]
  have hv_del : ∀ {v : α}, v ∈ G.rootLeafSet → v ∈ V(G.deleteRoot) := fun {v} hv ↦
    let ⟨hvr, hadj, _⟩ := (G.mem_rootLeafSet_iff v).mp hv
    (G.mem_vertexSet_deleteRoot_iff v).mpr ⟨hadj.right_mem, hvr⟩
  have hcomp_singleton : ∀ {v : α} (hv : v ∈ G.rootLeafSet),
      V((G.deleteRoot.connectedComponentOf v (hv_del hv)).1) = {v} := by
    intro v hv
    rcases (G.mem_rootLeafSet_iff_isLeaf v).mp hv with ⟨_, ⟨e₀, he₀⟩, hleaf⟩
    obtain ⟨⟨_, -, huniq⟩, -⟩ := Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt.mp hleaf
    ext w
    simp only [Graph.mem_vertexSet_connectedComponentOf_iff, mem_singleton_iff]
    refine ⟨fun hr ↦ ?_, fun hEq ↦ by subst w; exact Graph.Reachable.refl (hv_del hv)⟩
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr
    cases p with
    | nil => rfl
    | @cons _ u _ e hlink _ =>
      rcases (G.deleteRoot_isLink e v u).mp hlink with ⟨hlinkG, _, hur⟩
      have he_eq : e = e₀ := (huniq e hlinkG.inc_left).trans (huniq e₀ he₀.inc_right).symm
      subst he_eq
      exact (hlinkG.right_eq_or_eq he₀.symm).elim
        (fun huv ↦ (hlinkG.ne huv.symm).elim) fun hur' ↦ (hur hur').elim
  symm
  refine Finset.card_bij
    (fun v hv ↦ G.deleteRoot.connectedComponentOf v (hv_del (hleaf_fin.mem_toFinset.mp hv)))
    (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ hEq ↦ ?_) (fun C hC ↦ ?_)
  · have hvL : v ∈ G.rootLeafSet := hleaf_fin.mem_toFinset.mp hv
    exact Finset.mem_filter.mpr ⟨G.mem_rootBranchFinset _,
      (G.isIsoK2_rootBranch_iff _).mpr ⟨v, hvL, hcomp_singleton hvL⟩⟩
  · have hV_eq := congrArg (fun C : G.deleteRoot.ConnectedComponent ↦ V(C.1)) hEq
    rw [hcomp_singleton (hleaf_fin.mem_toFinset.mp hv₁),
      hcomp_singleton (hleaf_fin.mem_toFinset.mp hv₂)] at hV_eq
    exact mem_singleton_iff.mp (hV_eq ▸ mem_singleton v₁)
  · obtain ⟨v, hvL, hv_eq⟩ := (G.isIsoK2_rootBranch_iff C).mp (Finset.mem_filter.mp hC).2
    exact ⟨v, hleaf_fin.mem_toFinset.mpr hvL,
      (Graph.ConnectedComponent.eq_connectedComponentOf (hv_eq ▸ mem_singleton v)).symm⟩

/-- Decidability-free cardinal version of `card_filter_isIsoK2_rootBranch_eq_rootLeafCount`. -/
theorem ncard_isIsoK2_rootBranch_eq_rootLeafCount (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple] :
    {C : G.deleteRoot.ConnectedComponent | IsIsoK2 (G.rootBranch C).graph}.ncard =
      G.rootLeafCount := by
  classical
  have hset : {C : G.deleteRoot.ConnectedComponent | IsIsoK2 (G.rootBranch C).graph} =
      ((G.rootBranchFinset.filter (fun C ↦ IsIsoK2 (G.rootBranch C).graph) :
        Finset G.deleteRoot.ConnectedComponent) : Set G.deleteRoot.ConnectedComponent) := by
    ext C; simp
  rw [hset, Set.ncard_coe_finset, G.card_filter_isIsoK2_rootBranch_eq_rootLeafCount]

/-- Indicator-sum version of `card_filter_isIsoK2_rootBranch_eq_rootLeafCount`. -/
theorem sum_ite_isIsoK2_rootBranch_eq_rootLeafCount (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple]
    [DecidablePred (fun C : G.deleteRoot.ConnectedComponent ↦ IsIsoK2 (G.rootBranch C).graph)] :
    (∑ C ∈ G.rootBranchFinset, if IsIsoK2 (G.rootBranch C).graph then (1 : ℕ) else 0) =
      G.rootLeafCount := by
  rw [Finset.sum_boole, Nat.cast_id, G.card_filter_isIsoK2_rootBranch_eq_rootLeafCount]

/-- Reduction of `G.RootLeafOrderIdentity` on a finite simple rooted graph `G` to vanishing of
`ordX (G.rootBranch C).greedoidTuttePoly` on non-$K_2$ root branches. -/
theorem sum_ordX_rootBranch_eq_rootLeafCount_of_forall_not_isIsoK2 (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple]
    (hnonK2 : ∀ C ∈ G.rootBranchFinset,
      ¬ IsIsoK2 (G.rootBranch C).graph → ordX (G.rootBranch C).greedoidTuttePoly = 0) :
    (∑ C ∈ G.rootBranchFinset, ordX (G.rootBranch C).greedoidTuttePoly) =
      G.rootLeafCount := by
  classical
  rw [← G.sum_ite_isIsoK2_rootBranch_eq_rootLeafCount]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  split_ifs with hK2
  · exact (G.rootBranch C).ordX_greedoidTuttePoly_of_isIsoK2 hK2
  · exact hnonK2 C hC hK2

end K2Characterization

end RootedGraph

end Papers.arxiv_2608_20843
