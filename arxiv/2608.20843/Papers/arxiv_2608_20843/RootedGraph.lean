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

public import PaperLib.Combinatorics.Graph.Tree
public import PaperLib.Combinatorics.Matroid.Greedoid.TuttePolynomial
public import Papers.arxiv_2608_20843.GraphTutte

import TauCeti.Combinatorics.Graph.Simple

/-!
# Rooted Multigraph Branching Greedoids and Root-Component Reduction

This module develops under standard Lean axioms the rooted-graph branching greedoid theory and
outside-component structural reductions for `arXiv:2608.20843`:

1. **Rooted multigraphs and root-adjacent leaves**: the rooted multigraph structure `RootedGraph`,
   the canonical lift `RootedGraph.ofSimpleGraph` from `SimpleGraph`, and the root-adjacent leaf
   locus $L_r(G)$ (`RootedGraph.rootLeafSet`) and count $\ell_r(G)$ (`RootedGraph.rootLeafCount`),
   respecting the multigraph convention that each loop contributes $2$ to vertex degree.
2. **Root components, feasible edge sets, greedoid axioms, bases, and rank**: the root connected
   component $C_G(A)$ (`RootedGraph.rootComp`) of the spanning edge restriction $G \mid A$, the
   feasible edge family $\mathcal{F}(G)$ (`RootedGraph.IsFeasible`,
   `RootedGraph.feasibleFinsets`), the proof that $\Gamma(G) = (E(G), \mathcal{F}(G))$ is a finite
   greedoid (`RootedGraph.isGreedoid`), greedoid bases (`RootedGraph.IsBasis`), the rank formula
   $\rho_{\Gamma(G)}(A) = |V(C_G(A))| - 1$
   (`RootedGraph.greedoidRank_eq_ncard_vertexSet_rootComp_sub_one`), the Gordon–McMahon greedoid
   Tutte polynomial $T(\Gamma(G); x, y)$ (`RootedGraph.greedoidTuttePoly`), and the Gordon–McMahon
   root-leaf $x$-order identity $\mathrm{ord}_x T(\Gamma(G); x, y) = \ell_r(G)$
   (`RootedGraph.RootLeafOrderIdentity`).
3. **Greedoid loop characterization and root-component reduction**: the path-avoidance
   characterization of greedoid loops (`RootedGraph.isGreedoidLoop_iff_not_exists_isPath`) and the
   factorization $T(\Gamma(G); x, y) = y^q T(\Gamma(G_r); x, y)$ reducing both
   $\mathrm{ord}_x T(\Gamma(G); x, y)$ and $\ell_r(G)$ to the root connected component $G_r$
   (`RootedGraph.greedoidTuttePoly_eq_mul_rootComponent`,
   `RootedGraph.ordX_greedoidTuttePoly_eq_rootComponent`,
   `RootedGraph.rootLeafCount_rootComponent`).
4. **Root deletion**: the root-deleted induced subgraph $G - r = G[V(G) \setminus \{r\}]$
   (`RootedGraph.deleteRoot`) and its vertex-set, link, induced-subgraph, finiteness,
   looplessness, and simplicity API.

## Main declarations

* `Papers.arxiv_2608_20843.RootedGraph`, `Papers.arxiv_2608_20843.RootedGraph.ofSimpleGraph`,
  `Papers.arxiv_2608_20843.RootedGraph.rootLeafSet`,
  `Papers.arxiv_2608_20843.RootedGraph.rootLeafCount`: rooted multigraphs, simple-graph lift,
  and root-adjacent leaf invariants $L_r(G)$ and $\ell_r(G)$.
* `Papers.arxiv_2608_20843.RootedGraph.rootComp`,
  `Papers.arxiv_2608_20843.RootedGraph.IsFeasible`,
  `Papers.arxiv_2608_20843.RootedGraph.feasibleFinsets`,
  `Papers.arxiv_2608_20843.RootedGraph.isGreedoid`,
  `Papers.arxiv_2608_20843.RootedGraph.IsBasis`,
  `Papers.arxiv_2608_20843.RootedGraph.greedoidRank`,
  `Papers.arxiv_2608_20843.RootedGraph.fullGreedoidRank`,
  `Papers.arxiv_2608_20843.RootedGraph.greedoidTuttePoly`,
  `Papers.arxiv_2608_20843.RootedGraph.RootLeafOrderIdentity`: root component $C_G(A)$,
  branching greedoid $\Gamma(G)$, bases, rank function, greedoid Tutte polynomial, and root-leaf
  $x$-order identity.
* `Papers.arxiv_2608_20843.RootedGraph.greedoidRank_eq_ncard_vertexSet_rootComp_sub_one`,
  `Papers.arxiv_2608_20843.RootedGraph.fullGreedoidRank_eq_ncard_vertexSet_sub_one`: rank
  formula $\rho_{\Gamma(G)}(A) = |V(C_G(A))| - 1$ and connected specialization
  $\rho(\Gamma(G)) = |V(G)| - 1$.
* `Papers.arxiv_2608_20843.RootedGraph.isGreedoidLoop_iff_not_exists_isPath`: characterization
  of loops of $\Gamma(G)$ as edges belonging to no path starting at the root.
* `Papers.arxiv_2608_20843.RootedGraph.rootComponent`,
  `Papers.arxiv_2608_20843.RootedGraph.greedoidTuttePoly_eq_mul_rootComponent`,
  `Papers.arxiv_2608_20843.RootedGraph.ordX_greedoidTuttePoly_eq_rootComponent`,
  `Papers.arxiv_2608_20843.RootedGraph.rootLeafSet_rootComponent`,
  `Papers.arxiv_2608_20843.RootedGraph.rootLeafCount_rootComponent`: reduction from $G$ to its
  root connected component $G_r$.
* `Papers.arxiv_2608_20843.RootedGraph.deleteRoot`,
  `Papers.arxiv_2608_20843.RootedGraph.deleteRoot_eq_induce`,
  `Papers.arxiv_2608_20843.RootedGraph.deleteRoot_isInducedSubgraph`: root-deleted induced
  subgraph $G - r$ and structural transfer instances.

## Source correspondence

Source file:
`On_the_Greedoid_Tutte_polynomial_for_simple_rooted_graphs.tex`:

*  and : `RootedGraph`,
  `RootedGraph.ofSimpleGraph`, `RootedGraph.rootComp`, `RootedGraph.IsFeasible`,
  `RootedGraph.edgeFinset`, `RootedGraph.feasibleFinsets`, `RootedGraph.isGreedoid`,
  `RootedGraph.IsBasis`, `RootedGraph.isBasis_iff_mem_and_card_eq_fullGreedoidRank`,
  `RootedGraph.greedoidRank`, `RootedGraph.fullGreedoidRank`, `RootedGraph.greedoidTuttePoly`,
  `RootedGraph.aeval_two_two_greedoidTuttePoly`, `RootedGraph.greedoidTuttePoly_ne_zero`,
  `RootedGraph.greedoidTuttePoly_of_edgeSet_eq_empty`,
  `RootedGraph.greedoidTuttePoly_of_vertexSet_eq_singleton_root`,
  `RootedGraph.evalXZero_greedoidTuttePoly`.
*  and  (root-leaf invariants and identity predicate):
  `RootedGraph.rootLeafSet`, `RootedGraph.rootLeafSet_def`, `RootedGraph.mem_rootLeafSet_iff`,
  `RootedGraph.mem_rootLeafSet_iff_isLeaf`, `RootedGraph.rootLeafCount`,
  `RootedGraph.rootLeafCount_def`, `RootedGraph.rootLeafSet_ofSimpleGraph`,
  `RootedGraph.rootLeafCount_ofSimpleGraph`, `RootedGraph.RootLeafOrderIdentity`,
  `RootedGraph.rootLeafOrderIdentity_def`, `RootedGraph.rootLeafOrderIdentity_iff`.
* : `RootedGraph.greedoidRank_eq_ncard_vertexSet_rootComp_sub_one`,
  `RootedGraph.fullGreedoidRank_eq_ncard_vertexSet_sub_one`.
* : `RootedGraph.greedoidRank_union_eq_of_forall_insert`.
* : `RootedGraph.isGreedoidLoop_iff_not_exists_isPath`.
*  and : `RootedGraph.rootComponent`,
  `RootedGraph.greedoidTuttePoly_eq_mul_rootComponent`,
  `RootedGraph.ordX_greedoidTuttePoly_eq_rootComponent`, `RootedGraph.rootLeafSet_rootComponent`,
  `RootedGraph.rootLeafCount_rootComponent`.
*  (root-deleted subgraph $G - r$): `RootedGraph.deleteRoot`,
  `RootedGraph.deleteRoot_def`, `RootedGraph.deleteRoot_eq_induce`,
  `RootedGraph.vertexSet_deleteRoot`, `RootedGraph.mem_vertexSet_deleteRoot_iff`,
  `RootedGraph.root_notMem_vertexSet_deleteRoot`, `RootedGraph.deleteRoot_isLink`,
  `RootedGraph.deleteRoot_le_graph`, `RootedGraph.deleteRoot_isInducedSubgraph`.

## Formalization Notes

None.
-/

public section

open Set Function PaperLib
open scoped BigOperators Graph Sym2

namespace Papers.arxiv_2608_20843

/-! ### Part 1: Private Graph-Theoretic Helpers -/

section PrivateHelpers

private theorem degree_eq_one_iff_isLeaf {α β : Type*} (H : Graph α β) (v : α) :
    H.degree v = 1 ↔ H.IsLeaf v := by
  constructor
  · intro hdeg
    have hne_top : H.eDegree v ≠ ⊤ := by
      intro htop
      rw [H.degree_def, htop] at hdeg
      exact absurd hdeg (by decide)
    have hfin : (H.incidenceSet v).Finite :=
      (H.finite_incidenceSet_iff_eDegree_ne_top v).mpr hne_top
    exact (H.isLeaf_iff_degree_eq_one hfin).mpr hdeg
  · intro hleaf
    rw [H.degree_def, H.isLeaf_iff_eDegree_eq_one.mp hleaf]
    rfl

private theorem finite_vertexSet_of_connected_of_finite_edgeSet {α β : Type*} {H : Graph α β}
    (hconn : H.Connected) (hE : E(H).Finite) : V(H).Finite := by
  obtain ⟨r, hr⟩ := hconn.nonempty
  have hinc_fin : ∀ e ∈ E(H), {x : α | H.Inc e x}.Finite := by
    intro e he
    obtain ⟨a, b, hab⟩ := H.exists_isLink_of_mem_edgeSet he
    refine ((Set.finite_singleton b).insert a).subset ?_
    intro x hx
    rcases Graph.Inc.eq_or_eq_of_isLink hx hab with rfl | rfl
    · exact mem_insert x {b}
    · exact mem_insert_of_mem a (mem_singleton x)
  let S : Set α := insert r (⋃ e ∈ E(H), {x : α | H.Inc e x})
  have hS_fin : S.Finite := (hE.biUnion hinc_fin).insert r
  refine hS_fin.subset fun v hv ↦ ?_
  obtain ⟨-, ⟨q⟩⟩ := Graph.reachable_def.mp (hconn.reachable hv hr)
  cases q with
  | nil => exact mem_insert r _
  | @cons _ u _ e h _ =>
    exact mem_insert_of_mem r (mem_biUnion h.edge_mem h.inc_left)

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

private theorem isTree_walkGraph_of_isPath {α β : Type*} {H : Graph α β} {u v : α}
    {p : H.Walk u v} (hp : p.IsPath) : (H.walkGraph p).IsTree := by
  classical
  have hV_eq : V(H.walkGraph p) = (p.support.toFinset : Set α) := by
    ext a
    simp
  have hE_eq : E(H.walkGraph p) = (p.edges.toFinset : Set β) := by
    ext e
    simp
  have hV_fin : Finite V(H.walkGraph p) := by
    rw [hV_eq]
    exact Finset.finite_toSet _
  have hE_fin : Finite E(H.walkGraph p) := by
    rw [hE_eq]
    exact Finset.finite_toSet _
  rw [@Graph.isTree_iff_connected_and_ncard_vertexSet_eq _ _ (H.walkGraph p) hV_fin hE_fin]
  refine ⟨p.connected_walkGraph, ?_⟩
  rw [hV_eq, hE_eq, Set.ncard_coe_finset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hp.support_nodup,
    List.toFinset_card_of_nodup ((Graph.Walk.isTrail_def p).mp hp.isTrail),
    p.length_support, p.length_edges]

private theorem degree_eq_of_isClosedSubgraph {α β : Type*} {K H : Graph α β} (hKH : K ≤c H)
    {v : α} (hv : v ∈ V(K)) : K.degree v = H.degree v := by
  have hinc : K.incidenceSet v = H.incidenceSet v := by
    ext e
    simp only [Graph.mem_incidenceSet]
    exact hKH.inc_congr hv
  have hloop : K.loopSet v = H.loopSet v := by
    ext e
    simp only [Graph.mem_loopSet, ← Graph.isLink_self_iff]
    exact hKH.isLink_congr hv
  rw [K.degree_def, H.degree_def, K.eDegree_def, H.eDegree_def, hinc, hloop]

end PrivateHelpers

/-! ### Part 2: Rooted Multigraphs, Simple-Graph Lift, and Root-Adjacent Leaves -/

/-- A rooted multigraph $G = (V(G), E(G), r(G))$ consists of a multigraph `graph : Graph α β`
together with a distinguished root vertex `root ∈ V(graph)`. -/
@[ext]
structure RootedGraph (α β : Type*) where
  /-- The underlying multigraph. -/
  graph : Graph α β
  /-- The distinguished root vertex. -/
  root : α
  /-- Proof that `root` is an actual vertex of `graph`. -/
  root_mem : root ∈ V(graph)

namespace RootedGraph

section BasicAndLeaves

variable {α β : Type*}

/-- Every rooted multigraph has a nonempty vertex set witnessed by its root. -/
theorem vertexSet_nonempty (G : RootedGraph α β) : V(G.graph).Nonempty :=
  ⟨G.root, G.root_mem⟩

/-- Every simple rooted multigraph on a finite vertex set automatically has a finite edge set. -/
instance instFiniteEdgeSetOfSimple (G : RootedGraph α β) [Finite V(G.graph)] [G.graph.Simple] :
    Finite E(G.graph) :=
  G.graph.edgeEndsEquiv.finite_iff.mpr inferInstance

/-- Lifts a simple graph `H : SimpleGraph α` with chosen root `r : α` to a rooted multigraph on
edge type `Sym2 α`. -/
def ofSimpleGraph (H : SimpleGraph α) (r : α) : RootedGraph α (Sym2 α) where
  graph := Graph.ofSimpleGraph H
  root := r
  root_mem := by simp

@[simp]
theorem ofSimpleGraph_graph (H : SimpleGraph α) (r : α) :
    (ofSimpleGraph H r).graph = Graph.ofSimpleGraph H := by
  rw [ofSimpleGraph]

@[simp]
theorem ofSimpleGraph_root (H : SimpleGraph α) (r : α) :
    (ofSimpleGraph H r).root = r := by
  rw [ofSimpleGraph]

/-- The multigraph underlying `RootedGraph.ofSimpleGraph H r` is simple. -/
instance instSimpleOfSimpleGraph (H : SimpleGraph α) (r : α) :
    (ofSimpleGraph H r).graph.Simple := by
  rw [ofSimpleGraph_graph]
  infer_instance

/-- When `α` is finite, `RootedGraph.ofSimpleGraph H r` has a finite vertex set. -/
instance instFiniteVertexSetOfSimpleGraph (H : SimpleGraph α) [Finite α] (r : α) :
    Finite V((ofSimpleGraph H r).graph) := by
  simp only [ofSimpleGraph_graph, Graph.vertexSet_ofSimpleGraph]
  infer_instance

/-- The set $L_r(G) = \{v \in V(G) \setminus \{r\} : r v \in E(G),\ d_G(v) = 1\}$ of leaf vertices
of `G` adjacent to the root `G.root` (with loops counted twice in `Graph.degree`). -/
def rootLeafSet (G : RootedGraph α β) : Set α :=
  {v ∈ V(G.graph) \ {G.root} | G.graph.Adj G.root v ∧ G.graph.degree v = 1}

/-- Unfolding characterization of `RootedGraph.rootLeafSet`. -/
theorem rootLeafSet_def (G : RootedGraph α β) :
    G.rootLeafSet =
      {v ∈ V(G.graph) \ {G.root} | G.graph.Adj G.root v ∧ G.graph.degree v = 1} := by
  rw [rootLeafSet]

/-- The number $\ell_r(G) = |L_r(G)|$ of leaf vertices of `G` adjacent to `G.root`. -/
noncomputable def rootLeafCount (G : RootedGraph α β) : ℕ :=
  G.rootLeafSet.ncard

/-- Unfolding characterization of `RootedGraph.rootLeafCount`. -/
theorem rootLeafCount_def (G : RootedGraph α β) :
    G.rootLeafCount = G.rootLeafSet.ncard := by
  rw [rootLeafCount]

@[simp, grind =]
theorem mem_rootLeafSet_iff (G : RootedGraph α β) (v : α) :
    v ∈ G.rootLeafSet ↔ v ≠ G.root ∧ G.graph.Adj G.root v ∧ G.graph.degree v = 1 := by
  rw [rootLeafSet_def]
  simp only [mem_ofPred_eq, mem_sdiff, mem_singleton_iff]
  exact ⟨fun ⟨⟨_, hne⟩, hadj, hdeg⟩ ↦ ⟨hne, hadj, hdeg⟩,
    fun ⟨hne, hadj, hdeg⟩ ↦ ⟨⟨hadj.right_mem, hne⟩, hadj, hdeg⟩⟩

/-- Equivalence of membership in `G.rootLeafSet` with `Graph.IsLeaf`. -/
theorem mem_rootLeafSet_iff_isLeaf (G : RootedGraph α β) (v : α) :
    v ∈ G.rootLeafSet ↔ v ≠ G.root ∧ G.graph.Adj G.root v ∧ G.graph.IsLeaf v := by
  rw [G.mem_rootLeafSet_iff v, degree_eq_one_iff_isLeaf]

theorem rootLeafSet_subset_vertexSet (G : RootedGraph α β) :
    G.rootLeafSet ⊆ V(G.graph) :=
  fun _ hv ↦ (G.mem_rootLeafSet_iff _).mp hv |>.2.1.right_mem

theorem root_notMem_rootLeafSet (G : RootedGraph α β) : G.root ∉ G.rootLeafSet :=
  fun h ↦ ((G.mem_rootLeafSet_iff G.root).mp h).1 rfl

/-- On a locally finite simple graph `H`, `(ofSimpleGraph H r).rootLeafSet` coincides with
`{v | H.Adj r v ∧ H.degree v = 1}`. -/
@[simp]
theorem rootLeafSet_ofSimpleGraph (H : SimpleGraph α) (r : α) [∀ v, Fintype (H.neighborSet v)] :
    (ofSimpleGraph H r).rootLeafSet = {v : α | H.Adj r v ∧ H.degree v = 1} := by
  ext v
  rw [mem_rootLeafSet_iff, ofSimpleGraph_graph, ofSimpleGraph_root, Graph.ofSimpleGraph_adj_iff,
    Graph.degree_ofSimpleGraph]
  exact ⟨fun ⟨_, hadj, hdeg⟩ ↦ ⟨hadj, hdeg⟩, fun ⟨hadj, hdeg⟩ ↦ ⟨hadj.ne.symm, hadj, hdeg⟩⟩

/-- On a locally finite simple graph `H`, `(ofSimpleGraph H r).rootLeafCount` counts vertices `v`
with `H.Adj r v` and `H.degree v = 1`. -/
@[simp]
theorem rootLeafCount_ofSimpleGraph (H : SimpleGraph α) (r : α) [∀ v, Fintype (H.neighborSet v)] :
    (ofSimpleGraph H r).rootLeafCount = {v : α | H.Adj r v ∧ H.degree v = 1}.ncard := by
  rw [rootLeafCount_def, rootLeafSet_ofSimpleGraph]

theorem rootLeafSet_of_vertexSet_eq_singleton_root {G : RootedGraph α β}
    (hV : V(G.graph) = {G.root}) : G.rootLeafSet = ∅ := by
  ext v
  simp only [mem_empty_iff_false, iff_false]
  intro hv
  have hvV : v ∈ V(G.graph) := G.rootLeafSet_subset_vertexSet hv
  rw [hV, mem_singleton_iff] at hvV
  exact ((G.mem_rootLeafSet_iff v).mp hv).1 hvV

theorem rootLeafCount_of_vertexSet_eq_singleton_root {G : RootedGraph α β}
    (hV : V(G.graph) = {G.root}) : G.rootLeafCount = 0 := by
  rw [rootLeafCount_def, G.rootLeafSet_of_vertexSet_eq_singleton_root hV, ncard_empty]

end BasicAndLeaves

/-! ### Part 3: Root Component $C_G(A)$, Feasible Sets $\mathcal{F}(G)$, Greedoid Proof & Rank -/

section GreedoidAndRank

variable {α β : Type*}

/-- For an edge subset `A : Set β`, the *root component* $C_G(A)$ is the connected component of
the spanning edge restriction `G.graph.restrict A` containing `G.root`. -/
noncomputable def rootComp (G : RootedGraph α β) (A : Set β) : Graph α β :=
  ((G.graph.restrict A).connectedComponentOf G.root (by simp [G.root_mem])).1

/-- Unfolding characterization of `RootedGraph.rootComp`. -/
theorem rootComp_def (G : RootedGraph α β) (A : Set β) :
    G.rootComp A =
      ((G.graph.restrict A).connectedComponentOf G.root (by simp [G.root_mem])).1 := by
  rw [rootComp]

theorem rootComp_isConnectedComponentOf (G : RootedGraph α β) (A : Set β) :
    (G.rootComp A).IsConnectedComponentOf (G.graph.restrict A) := by
  rw [rootComp_def]
  exact ((G.graph.restrict A).connectedComponentOf G.root (by simp [G.root_mem])).2

theorem rootComp_isClosedSubgraph (G : RootedGraph α β) (A : Set β) :
    G.rootComp A ≤c G.graph.restrict A :=
  (G.rootComp_isConnectedComponentOf A).isClosedSubgraph

theorem rootComp_le_restrict (G : RootedGraph α β) (A : Set β) :
    G.rootComp A ≤ G.graph.restrict A :=
  (G.rootComp_isConnectedComponentOf A).le

theorem rootComp_le_graph (G : RootedGraph α β) (A : Set β) :
    G.rootComp A ≤ G.graph :=
  (G.rootComp_le_restrict A).trans Graph.restrict_le

/-- The root component $C_G(A)$ is always connected. -/
theorem rootComp_connected (G : RootedGraph α β) (A : Set β) :
    (G.rootComp A).Connected :=
  (G.rootComp_isConnectedComponentOf A).connected

theorem root_mem_vertexSet_rootComp (G : RootedGraph α β) (A : Set β) :
    G.root ∈ V(G.rootComp A) := by
  rw [rootComp_def]
  exact Graph.mem_vertexSet_connectedComponentOf_self (by simp [G.root_mem])

@[simp]
theorem mem_vertexSet_rootComp_iff (G : RootedGraph α β) (A : Set β) (v : α) :
    v ∈ V(G.rootComp A) ↔ (G.graph.restrict A).Reachable G.root v := by
  rw [rootComp_def]
  exact Graph.mem_vertexSet_connectedComponentOf_iff (by simp [G.root_mem])

theorem vertexSet_rootComp_subset (G : RootedGraph α β) (A : Set β) :
    V(G.rootComp A) ⊆ V(G.graph) := by
  simpa using (G.rootComp_le_restrict A).vertexSet_mono

/-- Every edge of $C_G(A)$ belongs to $A \cap E(G)$. -/
theorem edgeSet_rootComp_subset (G : RootedGraph α β) (A : Set β) :
    E(G.rootComp A) ⊆ A ∩ E(G.graph) := by
  intro e he
  have hmem := (G.rootComp_le_restrict A).edgeSet_mono he
  rw [Graph.edgeSet_restrict] at hmem
  exact ⟨hmem.2, hmem.1⟩

@[simp]
theorem rootComp_inter_edgeSet (G : RootedGraph α β) (A : Set β) :
    G.rootComp (A ∩ E(G.graph)) = G.rootComp A := by
  have hcomp := G.rootComp_isConnectedComponentOf (A ∩ E(G.graph))
  rw [Graph.restrict_inter_edgeSet] at hcomp
  exact hcomp.eq_of_mem_of_mem (G.rootComp_isConnectedComponentOf A)
    (G.root_mem_vertexSet_rootComp (A ∩ E(G.graph)))
    (G.root_mem_vertexSet_rootComp A)

/-- Monotonicity of $V(C_G(A))$ with respect to edge-set inclusion $A \subseteq B$. -/
theorem rootComp_mono_vertexSet (G : RootedGraph α β) {A B : Set β} (hAB : A ⊆ B) :
    V(G.rootComp A) ⊆ V(G.rootComp B) := by
  intro v hv
  rw [G.mem_vertexSet_rootComp_iff] at hv ⊢
  exact hv.mono (G.graph.restrict_mono_right hAB)

theorem rootComp_mono (G : RootedGraph α β) {A B : Set β} (hAB : A ⊆ B) :
    G.rootComp A ≤ G.rootComp B := by
  refine (G.rootComp_isClosedSubgraph B).isInducedSubgraph.le_of_le_subset ?_
    (G.rootComp_mono_vertexSet hAB)
  exact (G.rootComp_le_restrict A).trans (G.graph.restrict_mono_right hAB)

/-- Uniqueness criterion for $C_G(A)$: any connected closed subgraph of `G.graph.restrict A`
containing `G.root` equals `G.rootComp A`. -/
private theorem rootComp_eq_of_isClosedSubgraph {G : RootedGraph α β} {A : Set β} {H : Graph α β}
    (hconn : H.Connected) (hr : G.root ∈ V(H)) (hcl : H ≤c G.graph.restrict A) :
    G.rootComp A = H := by
  have hH_comp : H.IsConnectedComponentOf (G.graph.restrict A) := by
    rw [Graph.isConnectedComponentOf_iff]
    refine ⟨hcl, ⟨G.root, hr⟩, fun K hK hKne hKH ↦ ?_⟩
    exact hconn.ext_of_isClosedSubgraph (hK.anti_right hKH hcl.le) hKne
  exact (G.rootComp_isConnectedComponentOf A).eq_of_mem_of_mem hH_comp
    (G.root_mem_vertexSet_rootComp A) hr

/-- Any connected subgraph `H ≤ G.graph` containing `G.root` with edge set `E(H) = A` coincides
with `G.rootComp A`. -/
theorem rootComp_eq_of_connected_of_edgeSet_eq {G : RootedGraph α β} {A : Set β} {H : Graph α β}
    (hle : H ≤ G.graph) (hr : G.root ∈ V(H)) (hconn : H.Connected) (hE : E(H) = A) :
    G.rootComp A = H := by
  have hle_res : H ≤ G.graph.restrict A := by
    refine ⟨by simpa using hle.vertexSet_mono, fun e x y hxy ↦ ?_⟩
    rw [Graph.restrict_isLink]
    exact ⟨hE ▸ hxy.edge_mem, hxy.mono hle⟩
  have hcl : H ≤c G.graph.restrict A := by
    refine Graph.IsClosedSubgraph.mk' hle_res fun e x hinc _ ↦ ?_
    have he := hinc.edge_mem
    rw [Graph.edgeSet_restrict, ← hE] at he
    exact he.2
  exact rootComp_eq_of_isClosedSubgraph hconn hr hcl

@[simp]
theorem rootComp_empty (G : RootedGraph α β) :
    G.rootComp ∅ = Graph.noEdge {G.root} β :=
  rootComp_eq_of_connected_of_edgeSet_eq
    (Graph.noEdge_le_iff.mpr (singleton_subset_iff.mpr G.root_mem))
    (mem_singleton G.root) (Graph.isTree_noEdge_singleton G.root).connected
    (Graph.edgeSet_noEdge {G.root} β)

@[simp]
theorem rootComp_edgeSet_of_connected {G : RootedGraph α β} (hconn : G.graph.Connected) :
    G.rootComp E(G.graph) = G.graph :=
  rootComp_eq_of_connected_of_edgeSet_eq le_rfl G.root_mem hconn rfl

/-- An edge subset `A ⊆ E(G)` is *feasible* (`G.IsFeasible A`) if the root component $C_G(A)$ is a
tree and contains all edges of `A`. -/
def IsFeasible (G : RootedGraph α β) (A : Set β) : Prop :=
  A ⊆ E(G.graph) ∧ (G.rootComp A).IsTree ∧ A ⊆ E(G.rootComp A)

/-- Unfolding characterization of `RootedGraph.IsFeasible`. -/
theorem isFeasible_def (G : RootedGraph α β) (A : Set β) :
    G.IsFeasible A = (A ⊆ E(G.graph) ∧ (G.rootComp A).IsTree ∧ A ⊆ E(G.rootComp A)) := by
  rw [IsFeasible]

/-- Logical characterization of `RootedGraph.IsFeasible`. -/
@[simp, grind =]
theorem isFeasible_iff (G : RootedGraph α β) (A : Set β) :
    G.IsFeasible A ↔ A ⊆ E(G.graph) ∧ (G.rootComp A).IsTree ∧ A ⊆ E(G.rootComp A) := by
  rw [IsFeasible]

/-- For every feasible edge set `A`, the edge set of $C_G(A)$ equals `A`. -/
theorem IsFeasible.edgeSet_rootComp_eq {G : RootedGraph α β} {A : Set β} (hA : G.IsFeasible A) :
    E(G.rootComp A) = A :=
  Subset.antisymm ((G.edgeSet_rootComp_subset A).trans inter_subset_left)
    ((G.isFeasible_iff A).mp hA).2.2

/-- An edge set `A` is feasible in `G` if and only if `A` is the edge set of a tree subgraph
`T ≤ G.graph` containing `G.root`. -/
theorem isFeasible_iff_exists_isTree (G : RootedGraph α β) (A : Set β) :
    G.IsFeasible A ↔ ∃ T : Graph α β, T ≤ G.graph ∧ G.root ∈ V(T) ∧ T.IsTree ∧ E(T) = A := by
  constructor
  · intro hA
    exact ⟨G.rootComp A, G.rootComp_le_graph A, G.root_mem_vertexSet_rootComp A,
      ((G.isFeasible_iff A).mp hA).2.1, hA.edgeSet_rootComp_eq⟩
  · rintro ⟨T, hT_le, hr, hT_tree, rfl⟩
    have hrc : G.rootComp E(T) = T :=
      rootComp_eq_of_connected_of_edgeSet_eq hT_le hr hT_tree.connected rfl
    rw [isFeasible_iff, hrc]
    exact ⟨hT_le.edgeSet_mono, hT_tree, Subset.rfl⟩

/-- The empty edge set is always feasible. -/
theorem isFeasible_empty (G : RootedGraph α β) : G.IsFeasible ∅ := by
  rw [isFeasible_iff]
  simp [Graph.isTree_noEdge_singleton]

/-- The finite ground set `E(G.graph)` as a `Finset β` when `[Finite E(G.graph)]`. -/
noncomputable def edgeFinset (G : RootedGraph α β) [Finite E(G.graph)] : Finset β :=
  (Set.toFinite E(G.graph)).toFinset

/-- Unfolding characterization of `RootedGraph.edgeFinset`. -/
theorem edgeFinset_def (G : RootedGraph α β) [Finite E(G.graph)] :
    G.edgeFinset = (Set.toFinite E(G.graph)).toFinset := by
  rw [edgeFinset]

@[simp]
theorem mem_edgeFinset (G : RootedGraph α β) [Finite E(G.graph)] (e : β) :
    e ∈ G.edgeFinset ↔ e ∈ E(G.graph) := by
  rw [edgeFinset_def]
  exact Set.Finite.mem_toFinset _

@[simp]
theorem coe_edgeFinset (G : RootedGraph α β) [Finite E(G.graph)] :
    (G.edgeFinset : Set β) = E(G.graph) := by
  rw [edgeFinset_def]
  exact Set.Finite.coe_toFinset _

@[simp]
theorem card_edgeFinset (G : RootedGraph α β) [Finite E(G.graph)] :
    G.edgeFinset.card = E(G.graph).ncard := by
  rw [edgeFinset_def]
  exact (Set.ncard_eq_toFinset_card E(G.graph) (Set.toFinite E(G.graph))).symm

/-- The family $\mathcal{F}(G)$ of finite feasible edge sets of `G`. -/
def feasibleFinsets (G : RootedGraph α β) : Set (Finset β) :=
  {F : Finset β | G.IsFeasible (F : Set β)}

/-- Unfolding characterization of `RootedGraph.feasibleFinsets`. -/
theorem feasibleFinsets_def (G : RootedGraph α β) :
    G.feasibleFinsets = {F : Finset β | G.IsFeasible (F : Set β)} := by
  rw [feasibleFinsets]

@[simp, grind =]
theorem mem_feasibleFinsets_iff (G : RootedGraph α β) (F : Finset β) :
    F ∈ G.feasibleFinsets ↔ G.IsFeasible (F : Set β) := by
  rw [feasibleFinsets]
  rfl

theorem empty_mem_feasibleFinsets (G : RootedGraph α β) : ∅ ∈ G.feasibleFinsets := by
  simp

/-- **Branching Greedoid Theorem**: For every rooted multigraph `G` with finitely many edges,
`(G.edgeFinset, G.feasibleFinsets)` satisfies the greedoid axioms. -/
theorem isGreedoid (G : RootedGraph α β) [DecidableEq β] [Finite E(G.graph)] :
    Greedoid.IsGreedoid G.edgeFinset G.feasibleFinsets := by
  refine ⟨?_, G.empty_mem_feasibleFinsets, ?_⟩
  · intro F hF
    rw [← Finset.coe_subset, G.coe_edgeFinset]
    exact ((G.isFeasible_iff _).mp ((G.mem_feasibleFinsets_iff F).mp hF)).1
  · intro F₁ F₂ hF₁ hF₂ hlt
    have hF₁' : G.IsFeasible (F₁ : Set β) := (G.mem_feasibleFinsets_iff F₁).mp hF₁
    have hF₂' : G.IsFeasible (F₂ : Set β) := (G.mem_feasibleFinsets_iff F₂).mp hF₂
    let T₁ : Graph α β := G.rootComp (F₁ : Set β)
    let T₂ : Graph α β := G.rootComp (F₂ : Set β)
    have hT₁_tree : T₁.IsTree := ((G.isFeasible_iff _).mp hF₁').2.1
    have hT₂_tree : T₂.IsTree := ((G.isFeasible_iff _).mp hF₂').2.1
    have hE₁ : E(T₁) = (F₁ : Set β) := hF₁'.edgeSet_rootComp_eq
    have hE₂ : E(T₂) = (F₂ : Set β) := hF₂'.edgeSet_rootComp_eq
    have hV₁_fin : V(T₁).Finite :=
      finite_vertexSet_of_connected_of_finite_edgeSet hT₁_tree.connected
        (hE₁ ▸ F₁.finite_toSet)
    have hV₂_fin : V(T₂).Finite :=
      finite_vertexSet_of_connected_of_finite_edgeSet hT₂_tree.connected
        (hE₂ ▸ F₂.finite_toSet)
    have hV₁_inst : Finite V(T₁) := hV₁_fin.to_subtype
    have hV₂_inst : Finite V(T₂) := hV₂_fin.to_subtype
    have hcard₁ : V(T₁).ncard = F₁.card + 1 := by
      rw [@Graph.IsTree.ncard_vertexSet_eq_ncard_edgeSet_add_one _ _ T₁ hV₁_inst hT₁_tree, hE₁,
        Set.ncard_coe_finset]
    have hcard₂ : V(T₂).ncard = F₂.card + 1 := by
      rw [@Graph.IsTree.ncard_vertexSet_eq_ncard_edgeSet_add_one _ _ T₂ hV₂_inst hT₂_tree, hE₂,
        Set.ncard_coe_finset]
    have hnot_sub : ¬ V(T₂) ⊆ V(T₁) := by
      intro hsub
      have hle := Set.ncard_le_ncard hsub hV₁_fin
      omega
    obtain ⟨w, hw₂, hw₁⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp
      (hT₂_tree.connected.reachable (G.root_mem_vertexSet_rootComp (F₂ : Set β)) hw₂)
    obtain ⟨e, x, y, hep, hxy_T₂, hx₁, hy₁⟩ :=
      exists_crossing_edge_of_walk p (G.root_mem_vertexSet_rootComp (F₁ : Set β)) hw₁
    have heF₂ : e ∈ F₂ := by
      have heE₂ : e ∈ E(T₂) := p.edges_subset_edgeSet hep
      rwa [hE₂, Finset.mem_coe] at heE₂
    have hxy_G : G.graph.IsLink e x y :=
      Graph.IsLink.mono (G.rootComp_le_graph (F₂ : Set β)) hxy_T₂
    have heF₁ : e ∉ F₁ := by
      intro he_in
      have heE₁ : e ∈ E(T₁) := by rwa [hE₁, Finset.mem_coe]
      have hxy_T₁ : T₁.IsLink e x y :=
        ((G.rootComp_le_graph (F₁ : Set β)).isLink_iff heE₁).mpr hxy_G
      exact hy₁ hxy_T₁.right_mem
    refine ⟨e, Finset.mem_sdiff.mpr ⟨heF₂, heF₁⟩, ?_⟩
    rw [G.mem_feasibleFinsets_iff, G.isFeasible_iff_exists_isTree]
    have hT₁_le : T₁ ≤ G.graph := G.rootComp_le_graph (F₁ : Set β)
    let pw : G.graph.Walk x y := Graph.IsLink.toWalk hxy_G
    have hw_le : G.graph.walkGraph pw ≤ G.graph :=
      pw.walkGraph_le (Graph.IsLink.left_mem hxy_G)
    let hcompat := Graph.Compatible.of_le_le hT₁_le hw_le
    let T' : Graph α β := hcompat.union
    have hVT' : V(T') = insert y V(T₁) := by
      ext z
      simp only [T', pw, Graph.Compatible.vertexSet_union, Graph.Walk.vertexSet_walkGraph,
        Graph.IsLink.support_toWalk, List.mem_cons, List.not_mem_nil, or_false, mem_ofPred_eq,
        mem_union, mem_insert_iff]
      exact ⟨fun h ↦ h.elim Or.inr fun h' ↦ h'.elim (fun hzx ↦ Or.inr (hzx ▸ hx₁)) Or.inl,
        fun h ↦ h.elim (fun hzy ↦ Or.inr (Or.inr hzy)) Or.inl⟩
    have hET' : E(T') = ((insert e F₁ : Finset β) : Set β) := by
      ext f
      rw [Graph.Compatible.edgeSet_union, hE₁, Graph.Walk.edgeSet_walkGraph,
        Graph.IsLink.edges_toWalk]
      simp [or_comm]
    have hVT'_fin : Finite V(T') := by
      rw [hVT']
      exact (hV₁_fin.insert y).to_subtype
    have hET'_fin : Finite E(T') := by
      rw [hET']
      exact Finset.finite_toSet _
    have hT'_conn : T'.Connected := by
      rw [Graph.connected_iff_forall_reachable]
      have hrT' : G.root ∈ V(T') := hcompat.left_le_union.vertexSet_mono
        (G.root_mem_vertexSet_rootComp (F₁ : Set β))
      have hreach_root : ∀ z ∈ V(T'), T'.Reachable G.root z := by
        intro z hz
        rw [hVT', mem_insert_iff] at hz
        rcases hz with hzy | hz₁
        · subst hzy
          have hrx : T'.Reachable G.root x :=
            (hT₁_tree.connected.reachable
              (G.root_mem_vertexSet_rootComp (F₁ : Set β)) hx₁).mono hcompat.left_le_union
          have hxy_T' : T'.IsLink e x z :=
            hcompat.union_isLink.mpr (Or.inr ((pw.walkGraph_isLink e x z).mpr
              ⟨hxy_G, by simp [pw, Graph.IsLink.edges_toWalk]⟩))
          exact hrx.trans hxy_T'.reachable
        · exact (hT₁_tree.connected.reachable
            (G.root_mem_vertexSet_rootComp (F₁ : Set β)) hz₁).mono hcompat.left_le_union
      exact ⟨⟨G.root, hrT'⟩, fun a b ha hb ↦ (hreach_root a ha).symm.trans (hreach_root b hb)⟩
    have hT'_tree : T'.IsTree := by
      rw [@Graph.isTree_iff_connected_and_ncard_vertexSet_eq _ _ T' hVT'_fin hET'_fin]
      refine ⟨hT'_conn, ?_⟩
      rw [hVT', Set.ncard_insert_of_notMem hy₁ hV₁_fin, hcard₁, hET', Set.ncard_coe_finset,
        Finset.card_insert_of_notMem heF₁]
    exact ⟨T', Graph.IsSubgraph.union_le hT₁_le hw_le,
      hcompat.left_le_union.vertexSet_mono (G.root_mem_vertexSet_rootComp (F₁ : Set β)),
      hT'_tree, hET'⟩

/-- The greedoid rank $\rho_{\Gamma(G)}(A)$ of a finite edge set `A : Finset β` in `G`. -/
noncomputable def greedoidRank (G : RootedGraph α β) (A : Finset β) : ℕ :=
  Greedoid.greedoidRank G.feasibleFinsets A

/-- Unfolding characterization of `RootedGraph.greedoidRank`. -/
theorem greedoidRank_def (G : RootedGraph α β) (A : Finset β) :
    G.greedoidRank A = Greedoid.greedoidRank G.feasibleFinsets A := by
  rw [greedoidRank]

@[simp]
theorem greedoidRank_empty (G : RootedGraph α β) : G.greedoidRank ∅ = 0 := by
  rw [greedoidRank_def]
  exact Greedoid.greedoidRank_empty G.feasibleFinsets

/-- The full greedoid rank $\rho(\Gamma(G)) = \rho_{\Gamma(G)}(E(G))$ of a finite-edge rooted
multigraph `G`. -/
noncomputable def fullGreedoidRank (G : RootedGraph α β) [Finite E(G.graph)] : ℕ :=
  G.greedoidRank G.edgeFinset

/-- Unfolding characterization of `RootedGraph.fullGreedoidRank`. -/
theorem fullGreedoidRank_def (G : RootedGraph α β) [Finite E(G.graph)] :
    G.fullGreedoidRank = G.greedoidRank G.edgeFinset := by
  rw [fullGreedoidRank]

/-- A finite edge set `A : Finset β` is a *basis* of $\Gamma(G)$ (`G.IsBasis A`) if it is a
maximum-cardinality feasible set in `G.feasibleFinsets`. -/
def IsBasis (G : RootedGraph α β) (A : Finset β) : Prop :=
  Greedoid.IsGreedoidBase G.feasibleFinsets A

/-- Unfolding characterization of `RootedGraph.IsBasis`. -/
theorem isBasis_def (G : RootedGraph α β) (A : Finset β) :
    G.IsBasis A = Greedoid.IsGreedoidBase G.feasibleFinsets A := by
  rw [IsBasis]

/-- Logical characterization of `RootedGraph.IsBasis`. -/
@[simp, grind =]
theorem isBasis_iff (G : RootedGraph α β) (A : Finset β) :
    G.IsBasis A ↔ Greedoid.IsGreedoidBase G.feasibleFinsets A := by
  rw [IsBasis]

/-- On a finite-edge rooted multigraph `G`, a finite edge set `A` is a basis of $\Gamma(G)$ if and
only if `A ∈ G.feasibleFinsets` and `A.card = G.fullGreedoidRank`. -/
theorem isBasis_iff_mem_and_card_eq_fullGreedoidRank (G : RootedGraph α β) [Finite E(G.graph)]
    (A : Finset β) :
    G.IsBasis A ↔ A ∈ G.feasibleFinsets ∧ A.card = G.fullGreedoidRank := by
  classical
  rw [IsBasis, G.isGreedoid.isGreedoidBase_iff_mem_and_card_eq_greedoidRank,
    G.fullGreedoidRank_def, G.greedoidRank_def]

/-- Rank-union property on $\Gamma(G)$: if inserting each edge `b ∈ B` into `A` leaves
`G.greedoidRank` unchanged, then `G.greedoidRank (A ∪ B) = G.greedoidRank A`. -/
theorem greedoidRank_union_eq_of_forall_insert (G : RootedGraph α β) [DecidableEq β]
    [Finite E(G.graph)] {A B : Finset β}
    (hB : ∀ b ∈ B, G.greedoidRank (insert b A) = G.greedoidRank A) :
    G.greedoidRank (A ∪ B) = G.greedoidRank A := by
  simp only [greedoidRank_def] at hB ⊢
  exact G.isGreedoid.greedoidRank_union_eq_of_forall_insert hB

/-- **Root-Component Rank Formula**: For any rooted multigraph `G` and finite edge set `A`,
$\rho_{\Gamma(G)}(A) = |V(C_G(A))| - 1$. -/
theorem greedoidRank_eq_ncard_vertexSet_rootComp_sub_one (G : RootedGraph α β) (A : Finset β) :
    G.greedoidRank A = V(G.rootComp (A : Set β)).ncard - 1 := by
  let C : Graph α β := G.rootComp (A : Set β)
  change G.greedoidRank A = V(C).ncard - 1
  have hEC_sub : E(C) ⊆ (A : Set β) :=
    (G.edgeSet_rootComp_subset (A : Set β)).trans inter_subset_left
  have hVC_fin : V(C).Finite :=
    finite_vertexSet_of_connected_of_finite_edgeSet (G.rootComp_connected (A : Set β))
      (A.finite_toSet.subset hEC_sub)
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hF, hFA, hFcard⟩ :=
      Greedoid.exists_mem_subset_card_eq_greedoidRank G.empty_mem_feasibleFinsets A
    have hF' : G.IsFeasible (F : Set β) := (G.mem_feasibleFinsets_iff F).mp hF
    rw [G.greedoidRank_def, ← hFcard]
    let TF : Graph α β := G.rootComp (F : Set β)
    have hVTF_sub : V(TF) ⊆ V(C) := G.rootComp_mono_vertexSet (Finset.coe_subset.mpr hFA)
    have hVTF_inst : Finite V(TF) := (hVC_fin.subset hVTF_sub).to_subtype
    have hcardTF : V(TF).ncard = F.card + 1 := by
      rw [@Graph.IsTree.ncard_vertexSet_eq_ncard_edgeSet_add_one _ _ TF hVTF_inst
          ((G.isFeasible_iff _).mp hF').2.1,
        hF'.edgeSet_rootComp_eq, Set.ncard_coe_finset]
    have hle : V(TF).ncard ≤ V(C).ncard := Set.ncard_le_ncard hVTF_sub hVC_fin
    omega
  · obtain ⟨T, hT⟩ := (G.rootComp_connected (A : Set β)).exists_isSpanningTree
    have hET_subA : E(T) ⊆ (A : Set β) := hT.le.edgeSet_mono.trans hEC_sub
    have hET_fin : E(T).Finite := A.finite_toSet.subset hET_subA
    let F : Finset β := hET_fin.toFinset
    have hF_coe : (F : Set β) = E(T) := hET_fin.coe_toFinset
    have hFA : F ⊆ A := by
      rw [← Finset.coe_subset, hF_coe]
      exact hET_subA
    have hF_mem : F ∈ G.feasibleFinsets := by
      rw [G.mem_feasibleFinsets_iff, G.isFeasible_iff_exists_isTree]
      exact ⟨T, hT.le.trans (G.rootComp_le_graph (A : Set β)),
        hT.vertexSet_eq.symm ▸ G.root_mem_vertexSet_rootComp (A : Set β),
        hT.isTree, hF_coe.symm⟩
    have hVT_inst : Finite V(T) := (hT.vertexSet_eq ▸ hVC_fin).to_subtype
    have hcardT : V(C).ncard = F.card + 1 := by
      rw [← hT.vertexSet_eq,
        @Graph.IsTree.ncard_vertexSet_eq_ncard_edgeSet_add_one _ _ T hVT_inst hT.isTree,
        ← hF_coe, Set.ncard_coe_finset]
    have hle := Greedoid.le_greedoidRank_of_mem_of_subset hF_mem hFA
    rw [G.greedoidRank_def]
    omega

/-- When `G.graph` is connected, the full greedoid rank equals `V(G.graph).ncard - 1`. -/
theorem fullGreedoidRank_eq_ncard_vertexSet_sub_one (G : RootedGraph α β) [Finite E(G.graph)]
    (hconn : G.graph.Connected) :
    G.fullGreedoidRank = V(G.graph).ncard - 1 := by
  rw [G.fullGreedoidRank_def, G.greedoidRank_eq_ncard_vertexSet_rootComp_sub_one,
    G.coe_edgeFinset, G.rootComp_edgeSet_of_connected hconn]

/-- The Gordon–McMahon greedoid Tutte polynomial $T(\Gamma(G); x, y) \in \mathbb{Z}[x, y]$ of a
finite-edge rooted multigraph `G`. -/
noncomputable def greedoidTuttePoly (G : RootedGraph α β) [Finite E(G.graph)] :
    MvPolynomial (Fin 2) ℤ :=
  Greedoid.greedoidTuttePoly G.edgeFinset G.feasibleFinsets

/-- Unfolding characterization of `RootedGraph.greedoidTuttePoly`. -/
theorem greedoidTuttePoly_def (G : RootedGraph α β) [Finite E(G.graph)] :
    G.greedoidTuttePoly = Greedoid.greedoidTuttePoly G.edgeFinset G.feasibleFinsets := by
  rw [greedoidTuttePoly]

/-- Evaluating $T(\Gamma(G); x, y)$ at $(2, 2)$ yields $2^{|E(G)|}$. -/
theorem aeval_two_two_greedoidTuttePoly (G : RootedGraph α β) [Finite E(G.graph)] :
    MvPolynomial.aeval ![2, 2] G.greedoidTuttePoly = (2 : ℤ) ^ E(G.graph).ncard := by
  rw [G.greedoidTuttePoly_def, Greedoid.aeval_two_two_greedoidTuttePoly, G.card_edgeFinset]

/-- The greedoid Tutte polynomial $T(\Gamma(G); x, y)$ of a finite-edge rooted multigraph is never
zero. -/
theorem greedoidTuttePoly_ne_zero (G : RootedGraph α β) [Finite E(G.graph)] :
    G.greedoidTuttePoly ≠ 0 := by
  rw [G.greedoidTuttePoly_def]
  exact Greedoid.greedoidTuttePoly_ne_zero G.edgeFinset G.feasibleFinsets

/-- When `E(G.graph) = ∅`, the greedoid Tutte polynomial $T(\Gamma(G); x, y)$ equals `1`. -/
theorem greedoidTuttePoly_of_edgeSet_eq_empty (G : RootedGraph α β) [Finite E(G.graph)]
    (hE : E(G.graph) = ∅) : G.greedoidTuttePoly = 1 := by
  have hemp : G.edgeFinset = ∅ := by
    ext e
    simp [hE]
  rw [G.greedoidTuttePoly_def, hemp, Greedoid.greedoidTuttePoly_empty]

theorem edgeSet_eq_empty_of_vertexSet_eq_singleton_root (G : RootedGraph α β) [G.graph.Loopless]
    (hV : V(G.graph) = {G.root}) : E(G.graph) = ∅ := by
  ext e
  simp only [mem_empty_iff_false, iff_false]
  intro he
  obtain ⟨u, v, huv⟩ := G.graph.exists_isLink_of_mem_edgeSet he
  have hu : u = G.root := by simpa [hV] using huv.left_mem
  have hv : v = G.root := by simpa [hV] using huv.right_mem
  exact huv.ne (hu.trans hv.symm)

theorem greedoidTuttePoly_of_vertexSet_eq_singleton_root (G : RootedGraph α β) [G.graph.Loopless]
    [Finite E(G.graph)] (hV : V(G.graph) = {G.root}) :
    G.greedoidTuttePoly = 1 :=
  G.greedoidTuttePoly_of_edgeSet_eq_empty (G.edgeSet_eq_empty_of_vertexSet_eq_singleton_root hV)

/-- Specialization of $T(\Gamma(G); x, y)$ at $x = 0$ in `Polynomial ℤ`. -/
theorem evalXZero_greedoidTuttePoly (G : RootedGraph α β) [Finite E(G.graph)] :
    evalXZero G.greedoidTuttePoly =
      ∑ A ∈ G.edgeFinset.powerset,
        (-1 : Polynomial ℤ) ^ (G.fullGreedoidRank - G.greedoidRank A) *
          (Polynomial.X - 1) ^ (A.card - G.greedoidRank A) := by
  rw [G.greedoidTuttePoly_def, Greedoid.greedoidTuttePoly_def, evalXZero_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp [G.fullGreedoidRank_def, G.greedoidRank_def]

/-- The Gordon–McMahon root-leaf $x$-order identity
$\mathrm{ord}_x T(\Gamma(G); x, y) = \ell_r(G)$ for a finite-edge rooted multigraph `G`. -/
def RootLeafOrderIdentity (G : RootedGraph α β) [Finite E(G.graph)] : Prop :=
  ordX G.greedoidTuttePoly = G.rootLeafCount

/-- Unfolding characterization of `RootedGraph.RootLeafOrderIdentity`. -/
theorem rootLeafOrderIdentity_def (G : RootedGraph α β) [Finite E(G.graph)] :
    G.RootLeafOrderIdentity = (ordX G.greedoidTuttePoly = G.rootLeafCount) := by
  rw [RootLeafOrderIdentity]

/-- Logical characterization of `RootedGraph.RootLeafOrderIdentity`. -/
@[simp, grind =]
theorem rootLeafOrderIdentity_iff (G : RootedGraph α β) [Finite E(G.graph)] :
    G.RootLeafOrderIdentity ↔ ordX G.greedoidTuttePoly = G.rootLeafCount := by
  rw [RootLeafOrderIdentity]

end GreedoidAndRank

/-! ### Part 4: Greedoid Loops and Root-Starting Paths -/

section GreedoidLoops

variable {α β : Type*}

/-- **Greedoid Loop Characterization**: An edge `e` is a loop of the branching greedoid
`G.feasibleFinsets` if and only if there is no path in `G.graph` starting at `G.root` and
traversing `e`. -/
theorem isGreedoidLoop_iff_not_exists_isPath (G : RootedGraph α β) (e : β) :
    Greedoid.IsGreedoidLoop G.feasibleFinsets e ↔
      ¬ ∃ (v : α) (p : G.graph.Walk G.root v), p.IsPath ∧ e ∈ p.edges := by
  constructor
  · rintro hloop ⟨v, p, hp, hep⟩
    classical
    let F : Finset β := p.edges.toFinset
    have hF_mem : F ∈ G.feasibleFinsets := by
      rw [G.mem_feasibleFinsets_iff, G.isFeasible_iff_exists_isTree]
      refine ⟨G.graph.walkGraph p, p.walkGraph_le G.root_mem, by simp,
        isTree_walkGraph_of_isPath hp, ?_⟩
      ext f
      simp [F]
    exact hloop hF_mem (List.mem_toFinset.mpr hep)
  · intro hnopath F hF heF
    have hF' : G.IsFeasible (F : Set β) := (G.mem_feasibleFinsets_iff F).mp hF
    let T : Graph α β := G.rootComp (F : Set β)
    have hT_le : T ≤ G.graph := G.rootComp_le_graph (F : Set β)
    have hT_tree : T.IsTree := ((G.isFeasible_iff _).mp hF').2.1
    have heT : e ∈ E(T) := by rwa [hF'.edgeSet_rootComp_eq, Finset.mem_coe]
    obtain ⟨u, v, huv⟩ := T.exists_isLink_of_mem_edgeSet heT
    obtain ⟨pu, hpu⟩ :=
      (hT_tree.connected.reachable (G.root_mem_vertexSet_rootComp (F : Set β))
        huv.left_mem).exists_isPath
    obtain ⟨pv, hpv⟩ :=
      (hT_tree.connected.reachable (G.root_mem_vertexSet_rootComp (F : Set β))
        huv.right_mem).exists_isPath
    by_cases heu : e ∈ pu.edges
    · exact hnopath ⟨u, pu.mapLe hT_le, hpu.mapLe hT_le, by simpa using heu⟩
    · by_cases hev : e ∈ pv.edges
      · exact hnopath ⟨v, pv.mapLe hT_le, hpv.mapLe hT_le, by simpa using hev⟩
      · have hbr : T.IsBridge e := hT_tree.isForest.isBridge heT
        refine hbr.not_reachable_deleteEdges huv ?_
        let q : T.Walk u v := pu.reverse.append pv
        have hq_avoid : ∀ f ∈ q.edges, f ∈ E(T.deleteEdges {e}) := by
          intro f hf
          rw [Graph.edgeSet_deleteEdges, mem_sdiff, mem_singleton_iff]
          refine ⟨q.edges_subset_edgeSet hf, fun hfe ↦ ?_⟩
          subst hfe
          simp only [q, Graph.Walk.edges_append, Graph.Walk.edges_reverse, List.mem_append,
            List.mem_reverse] at hf
          exact hf.elim heu hev
        exact (q.transfer Graph.deleteEdges_le hq_avoid).reachable
          (by simpa using huv.left_mem)

end GreedoidLoops

/-! ### Part 5: Reduction to the Root Connected Component $G_r$ -/

section RootComponent

variable {α β : Type*}

/-- The *root connected component* $G_r = (C_G(E(G)), r(G))$ of a rooted multigraph `G`. -/
noncomputable def rootComponent (G : RootedGraph α β) : RootedGraph α β where
  graph := G.rootComp E(G.graph)
  root := G.root
  root_mem := G.root_mem_vertexSet_rootComp E(G.graph)

@[simp]
theorem rootComponent_graph (G : RootedGraph α β) :
    G.rootComponent.graph = G.rootComp E(G.graph) := by
  rw [rootComponent]

@[simp]
theorem rootComponent_root (G : RootedGraph α β) :
    G.rootComponent.root = G.root := by
  rw [rootComponent]

theorem rootComponent_graph_eq_connectedComponentOf (G : RootedGraph α β) :
    G.rootComponent.graph = (G.graph.connectedComponentOf G.root G.root_mem).1 := by
  have hcomp₁ := G.rootComp_isConnectedComponentOf E(G.graph)
  rw [Graph.restrict_self] at hcomp₁
  rw [G.rootComponent_graph]
  exact hcomp₁.eq_of_mem_of_mem (G.graph.connectedComponentOf G.root G.root_mem).2
    (G.root_mem_vertexSet_rootComp E(G.graph))
    (Graph.mem_vertexSet_connectedComponentOf_self G.root_mem)

theorem rootComponent_isClosedSubgraph (G : RootedGraph α β) :
    G.rootComponent.graph ≤c G.graph := by
  rw [G.rootComponent_graph_eq_connectedComponentOf]
  exact (G.graph.connectedComponentOf G.root G.root_mem).2.isClosedSubgraph

theorem rootComponent_le_graph (G : RootedGraph α β) :
    G.rootComponent.graph ≤ G.graph :=
  G.rootComponent_isClosedSubgraph.le

/-- The underlying multigraph of `G.rootComponent` is always connected. -/
theorem rootComponent_connected (G : RootedGraph α β) :
    G.rootComponent.graph.Connected := by
  rw [rootComponent_graph]
  exact G.rootComp_connected E(G.graph)

/-- Simplicity passes from `G.graph` to `G.rootComponent.graph`. -/
instance instSimpleRootComponent (G : RootedGraph α β) [G.graph.Simple] :
    G.rootComponent.graph.Simple :=
  Graph.Simple.anti G.rootComponent_le_graph

/-- Finiteness of the vertex set passes from `G.graph` to `G.rootComponent.graph`. -/
instance instFiniteVertexSetRootComponent (G : RootedGraph α β) [Finite V(G.graph)] :
    Finite V(G.rootComponent.graph) :=
  ((Set.toFinite V(G.graph)).subset G.rootComponent_le_graph.vertexSet_mono).to_subtype

/-- Finiteness of the edge set passes from `G.graph` to `G.rootComponent.graph`. -/
instance instFiniteEdgeSetRootComponent (G : RootedGraph α β) [Finite E(G.graph)] :
    Finite E(G.rootComponent.graph) :=
  ((Set.toFinite E(G.graph)).subset G.rootComponent_le_graph.edgeSet_mono).to_subtype

@[simp]
theorem feasibleFinsets_rootComponent (G : RootedGraph α β) :
    G.rootComponent.feasibleFinsets = G.feasibleFinsets := by
  ext F
  simp only [mem_feasibleFinsets_iff, isFeasible_iff_exists_isTree, rootComponent_root]
  constructor
  · rintro ⟨T, hT_le, hr, hT_tree, hE⟩
    exact ⟨T, hT_le.trans G.rootComponent_le_graph, hr, hT_tree, hE⟩
  · rintro ⟨T, hT_le, hr, hT_tree, hE⟩
    refine ⟨T, ?_, hr, hT_tree, hE⟩
    refine G.rootComponent_isClosedSubgraph.isInducedSubgraph.le_of_le_subset hT_le ?_
    intro v hv
    exact G.rootComponent_isClosedSubgraph.mem_vertexSet_of_reachable G.rootComponent.root_mem
      ((hT_tree.connected.reachable hr hv).mono hT_le)

/-- **Outside-Component Tutte Factorization**: Letting $G_r = C_G(E(G))$ be `G.rootComponent` and
$q = |E(G) \setminus E(G_r)|$, we have $T(\Gamma(G); x, y) = y^q T(\Gamma(G_r); x, y)$. -/
theorem greedoidTuttePoly_eq_mul_rootComponent (G : RootedGraph α β) [Finite E(G.graph)] :
    G.greedoidTuttePoly =
      MvPolynomial.X 1 ^ (E(G.graph) \ E(G.rootComponent.graph)).ncard *
        G.rootComponent.greedoidTuttePoly := by
  classical
  let Er : Finset β := G.rootComponent.edgeFinset
  let L : Finset β := G.edgeFinset \ Er
  have hsub : Er ⊆ G.edgeFinset := by
    rw [← Finset.coe_subset, G.rootComponent.coe_edgeFinset, G.coe_edgeFinset]
    exact G.rootComponent_le_graph.edgeSet_mono
  have hunion : Er ∪ L = G.edgeFinset := Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint Er L := disjoint_sdiff_self_right
  have hcardL : L.card = (E(G.graph) \ E(G.rootComponent.graph)).ncard := by
    have hcoeL : (L : Set β) = E(G.graph) \ E(G.rootComponent.graph) := by
      simp [L, Er]
    rw [← Set.ncard_coe_finset, hcoeL]
  have hloops : ∀ e ∈ L, Greedoid.IsGreedoidLoop G.rootComponent.feasibleFinsets e := by
    intro e heL
    rw [G.feasibleFinsets_rootComponent, G.isGreedoidLoop_iff_not_exists_isPath]
    rintro ⟨v, p, -, hep⟩
    rcases Finset.mem_sdiff.mp heL with ⟨heG, he_not_Er⟩
    rw [G.mem_edgeFinset] at heG
    rw [G.rootComponent.mem_edgeFinset] at he_not_Er
    obtain ⟨a, b, hab⟩ := G.graph.exists_isLink_of_mem_edgeSet heG
    have ha_supp : a ∈ p.support := p.mem_support_of_isLink_of_mem_edges hab hep
    obtain ⟨q, _, rfl⟩ := Graph.Walk.mem_support_iff_exists_append.mp ha_supp
    have ha_Gr : a ∈ V(G.rootComponent.graph) :=
      G.rootComponent_isClosedSubgraph.mem_vertexSet_of_reachable G.rootComponent.root_mem
        (q.reachable G.root_mem)
    exact he_not_Er ((G.rootComponent_isClosedSubgraph.isLink_congr ha_Gr).mpr hab).edge_mem
  have hfact := G.rootComponent.isGreedoid.greedoidTuttePoly_union_loops hdisj hloops
  rw [hunion, hcardL, ← G.rootComponent.greedoidTuttePoly_def, G.feasibleFinsets_rootComponent,
    ← G.greedoidTuttePoly_def] at hfact
  exact hfact

/-- **Outside-Component $x$-Valuation Invariance**:
$\mathrm{ord}_x T(\Gamma(G); x, y) = \mathrm{ord}_x T(\Gamma(G_r); x, y)$. -/
theorem ordX_greedoidTuttePoly_eq_rootComponent (G : RootedGraph α β) [Finite E(G.graph)] :
    ordX G.greedoidTuttePoly = ordX G.rootComponent.greedoidTuttePoly := by
  rw [G.greedoidTuttePoly_eq_mul_rootComponent,
    ordX_mul (pow_ne_zero _ (MvPolynomial.X_ne_zero 1)) G.rootComponent.greedoidTuttePoly_ne_zero,
    ordX_X_one_pow, zero_add]

/-- The set of root-adjacent leaves of `G` coincides with that of `G.rootComponent`. -/
theorem rootLeafSet_rootComponent (G : RootedGraph α β) :
    G.rootLeafSet = G.rootComponent.rootLeafSet := by
  ext v
  simp only [mem_rootLeafSet_iff, rootComponent_root]
  have hcl := G.rootComponent_isClosedSubgraph
  have hr : G.root ∈ V(G.rootComponent.graph) := G.rootComponent.root_mem
  constructor
  · rintro ⟨hne, hadj, hdeg⟩
    have hv : v ∈ V(G.rootComponent.graph) := (hcl.mem_iff_of_adj hadj).mp hr
    exact ⟨hne, (hcl.adj_congr hr).mpr hadj, (degree_eq_of_isClosedSubgraph hcl hv).trans hdeg⟩
  · rintro ⟨hne, hadj, hdeg⟩
    have hv : v ∈ V(G.rootComponent.graph) := hadj.right_mem
    exact ⟨hne, hadj.mono hcl.le, (degree_eq_of_isClosedSubgraph hcl hv).symm.trans hdeg⟩

/-- The count $\ell_r(G)$ of root-adjacent leaves coincides with $\ell_r(G_r)$. -/
theorem rootLeafCount_rootComponent (G : RootedGraph α β) :
    G.rootLeafCount = G.rootComponent.rootLeafCount := by
  rw [rootLeafCount_def, rootLeafCount_def, G.rootLeafSet_rootComponent]

end RootComponent

/-! ### Part 6: Root-Deleted Induced Subgraph $G - r$ -/

section DeleteRoot

variable {α β : Type*}

/-- The root-deleted subgraph $G - r = G[V(G) \setminus \{r\}]$ of a rooted multigraph `G`. -/
def deleteRoot (G : RootedGraph α β) : Graph α β :=
  G.graph.deleteVerts {G.root}

/-- Unfolding characterization of `RootedGraph.deleteRoot`. -/
theorem deleteRoot_def (G : RootedGraph α β) :
    G.deleteRoot = G.graph.deleteVerts {G.root} := by
  rw [deleteRoot]

/-- Characterization of `G.deleteRoot` as the induced subgraph on `V(G.graph) \ {G.root}`. -/
theorem deleteRoot_eq_induce (G : RootedGraph α β) :
    G.deleteRoot = G.graph.induce (V(G.graph) \ {G.root}) := by
  refine Graph.ext (by simp [deleteRoot_def]) fun e x y ↦ ?_
  simp only [deleteRoot_def, Graph.deleteVerts_isLink, Graph.induce_isLink, mem_sdiff,
    mem_singleton_iff]
  exact ⟨fun ⟨h, hxr, hyr⟩ ↦ ⟨h, ⟨h.left_mem, hxr⟩, ⟨h.right_mem, hyr⟩⟩,
    fun ⟨h, ⟨_, hxr⟩, ⟨_, hyr⟩⟩ ↦ ⟨h, hxr, hyr⟩⟩

@[simp]
theorem vertexSet_deleteRoot (G : RootedGraph α β) :
    V(G.deleteRoot) = V(G.graph) \ {G.root} := by
  rw [deleteRoot_def, Graph.vertexSet_deleteVerts]

theorem mem_vertexSet_deleteRoot_iff (G : RootedGraph α β) (v : α) :
    v ∈ V(G.deleteRoot) ↔ v ∈ V(G.graph) ∧ v ≠ G.root := by
  simp [vertexSet_deleteRoot]

theorem root_notMem_vertexSet_deleteRoot (G : RootedGraph α β) :
    G.root ∉ V(G.deleteRoot) := by
  simp

@[simp]
theorem deleteRoot_isLink (G : RootedGraph α β) (e : β) (u v : α) :
    G.deleteRoot.IsLink e u v ↔ G.graph.IsLink e u v ∧ u ≠ G.root ∧ v ≠ G.root := by
  simp [deleteRoot_def]

theorem deleteRoot_le_graph (G : RootedGraph α β) : G.deleteRoot ≤ G.graph := by
  rw [deleteRoot_def]
  exact Graph.deleteVerts_le

theorem deleteRoot_isInducedSubgraph (G : RootedGraph α β) : G.deleteRoot ≤i G.graph := by
  refine ⟨G.deleteRoot_le_graph, fun e x y hxy hx hy ↦ ?_⟩
  rw [G.mem_vertexSet_deleteRoot_iff] at hx hy
  exact (G.deleteRoot_isLink e x y).mpr ⟨hxy, hx.2, hy.2⟩

/-- Finiteness of `V(G.graph)` transfers to `V(G.deleteRoot)`. -/
instance instFiniteVertexSetDeleteRoot (G : RootedGraph α β) [Finite V(G.graph)] :
    Finite V(G.deleteRoot) :=
  ((Set.toFinite V(G.graph)).subset G.deleteRoot_le_graph.vertexSet_mono).to_subtype

/-- Finiteness of `E(G.graph)` transfers to `E(G.deleteRoot)`. -/
instance instFiniteEdgeSetDeleteRoot (G : RootedGraph α β) [Finite E(G.graph)] :
    Finite E(G.deleteRoot) :=
  ((Set.toFinite E(G.graph)).subset G.deleteRoot_le_graph.edgeSet_mono).to_subtype

/-- Simplicity of `G.graph` transfers to `G.deleteRoot`. -/
instance instSimpleDeleteRoot (G : RootedGraph α β) [G.graph.Simple] :
    G.deleteRoot.Simple :=
  Graph.Simple.anti G.deleteRoot_le_graph

/-- Looplessness of `G.graph` transfers to `G.deleteRoot`. -/
instance instLooplessDeleteRoot (G : RootedGraph α β) [G.graph.Loopless] :
    G.deleteRoot.Loopless :=
  Graph.Loopless.anti G.deleteRoot_le_graph

end DeleteRoot

end RootedGraph

end Papers.arxiv_2608_20843
