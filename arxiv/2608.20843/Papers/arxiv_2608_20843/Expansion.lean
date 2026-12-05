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
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut

/-!
# Root-Connected Vertex Expansions and Edge-Cut Identities

This module establishes under standard Lean axioms the root-degree bounds, induced root-extension
subgraphs, root-connected vertex family, edge-cut decompositions, and $x = 0$ expansion formula
for the greedoid Tutte polynomial in `arXiv:2608.20843`:

1. **Root degree bounds**: for a connected simple rooted graph $G$ whose root-deleted subgraph
   $H = G - r$ has $s = |V(H)| \ge 1$ vertices, the root degree $k = d_G(r)$ satisfies
   $1 \le k \le s$ (`RootedGraph.one_le_degree_root_of_connected`,
   `RootedGraph.degree_root_le_ncard_deleteRoot`).
2. **Induced root-extension subgraphs and root-connected sets**: for $U \subseteq V(H)$, the
   induced subgraph $J_U = G[\{r\} \cup U]$ (`RootedGraph.inducedWithRoot`), the root-connected
   vertex family $\mathcal{A}(G) = \{U \subseteq V(H) : J_U \text{ is connected}\}$
   (`RootedGraph.IsRootConnectedSet`, `RootedGraph.rootConnectedFinsets`), and the base evaluation
   $T(J_\varnothing; 1, y) = 1$ (`RootedGraph.evalXOne_graphTuttePoly_inducedWithRoot_empty`).
3. **Root-to-$U$ edges and edge-cut decompositions**: the root-incident edge set $E_G(\{r\}, U)$
   (`RootedGraph.rootEdges`) and count $a_G(U)$ (`RootedGraph.rootEdgeCount`), the upper bound
   $a_G(U) \le |U|$ (`RootedGraph.rootEdgeCount_le_ncard`) and full-degree characterization when
   $d_G(r) = |V(H)|$, the disjoint edge decompositions
   $|E(J_U)| = |E(H[U])| + a_G(U)$ (`RootedGraph.ncard_edgeSet_inducedWithRoot`) and
   $|E(H)| = |E(H[U])| + |E(H[V(H) \setminus U])| + |\delta_H(U)|$
   (`RootedGraph.ncard_edgeSet_deleteRoot_eq`) reusing canonical `Graph.edgeCut`, and the positive
   cut bound $1 \le |\delta_H(U)|$ for nonempty proper $U \subsetneq V(H)$ when $H$ is connected
   (`RootedGraph.one_le_ncard_edgeCut_deleteRoot`).
4. **Expansion formula at $x = 0$**: the fiberwise bijection partitioning $A \subseteq E(G)$ by
   $U_A = V(C_G(A)) \setminus \{r\} \in \mathcal{A}(G)$ into pairs $(A_U, A_{\overline{U}})$ with
   $J_U \mid A_U$ connected and $A_{\overline{U}} \subseteq E(H[V(H) \setminus U])$, yielding
   $$T(\Gamma(G); 0, y) = \sum_{U \in \mathcal{A}(G)} (-1)^{s - |U|}
     y^{|E(H[V(H) \setminus U])|} T(J_U; 1, y)$$
   (`RootedGraph.evalXZero_greedoidTuttePoly_eq_sum_rootConnectedFinsets`).

## Main declarations

* `Papers.arxiv_2608_20843.RootedGraph.one_le_degree_root_of_connected`,
  `Papers.arxiv_2608_20843.RootedGraph.degree_root_le_ncard_deleteRoot`: root degree bounds
  $1 \le d_G(r) \le |V(G - r)|$.
* `Papers.arxiv_2608_20843.RootedGraph.inducedWithRoot`,
  `Papers.arxiv_2608_20843.RootedGraph.IsRootConnectedSet`,
  `Papers.arxiv_2608_20843.RootedGraph.deleteRootFinset`,
  `Papers.arxiv_2608_20843.RootedGraph.rootConnectedFinsets`: induced root-extension subgraphs
  $J_U = G[\{r\} \cup U]$ and the root-connected vertex family $\mathcal{A}(G)$.
* `Papers.arxiv_2608_20843.RootedGraph.rootEdges`,
  `Papers.arxiv_2608_20843.RootedGraph.rootEdgeCount`,
  `Papers.arxiv_2608_20843.RootedGraph.rootEdgeCount_le_ncard`,
  `Papers.arxiv_2608_20843.RootedGraph.ncard_edgeSet_inducedWithRoot`,
  `Papers.arxiv_2608_20843.RootedGraph.ncard_edgeSet_deleteRoot_eq`,
  `Papers.arxiv_2608_20843.RootedGraph.one_le_ncard_edgeCut_deleteRoot`: root-edge counts
  $a_G(U)$ and edge-cut decompositions with `G.deleteRoot.edgeCut`.
* `Papers.arxiv_2608_20843.RootedGraph.evalXZero_greedoidTuttePoly_eq_sum_rootConnectedFinsets`:
  expansion of $T(\Gamma(G); 0, y)$ over $U \in \mathcal{A}(G)$.

## Source correspondence

Source file:
`On_the_Greedoid_Tutte_polynomial_for_simple_rooted_graphs.tex`:

*  preliminaries and :
  `RootedGraph.ncard_vertexSet_eq_ncard_deleteRoot_add_one`,
  `RootedGraph.one_le_degree_root_of_connected`, `RootedGraph.degree_root_le_ncard_deleteRoot`,
  `RootedGraph.inducedWithRoot`, `RootedGraph.evalXOne_graphTuttePoly_inducedWithRoot_empty`,
  `RootedGraph.IsRootConnectedSet`, `RootedGraph.deleteRootFinset`,
  `RootedGraph.rootConnectedFinsets`, `RootedGraph.rootEdges`, `RootedGraph.rootEdgeCount`,
  `RootedGraph.rootEdgeCount_le_ncard`, `RootedGraph.rootEdgeCount_deleteRoot_eq_degree_root`,
  `RootedGraph.adj_root_of_degree_root_eq_ncard_deleteRoot`,
  `RootedGraph.rootEdgeCount_eq_ncard_of_degree_root_eq`,
  `RootedGraph.ncard_edgeSet_inducedWithRoot`, `RootedGraph.ncard_edgeSet_deleteRoot_eq`,
  `RootedGraph.edgeCut_deleteRoot_empty`, `RootedGraph.edgeCut_deleteRoot_self`,
  `RootedGraph.edgeCut_deleteRoot_compl`, `RootedGraph.one_le_ncard_edgeCut_deleteRoot`.
*  and :
  `RootedGraph.isRootConnectedSet_vertexSet_rootComp_sdiff`,
  `RootedGraph.edgeCut_insert_root_eq_union`,
  `RootedGraph.evalXZero_greedoidTuttePoly_eq_sum_rootConnectedFinsets`.

## Formalization Notes

None.
-/

public section

open Set Function
open scoped BigOperators Graph Sym2

namespace Papers.arxiv_2608_20843

/-! ### Part 1: Private Combinatorial and Algebraic Helpers -/

section PrivateHelpers

private theorem sum_powerset_pow {R β : Type*} [CommSemiring R] (s : Finset β) (r : R) :
    ∑ A ∈ s.powerset, r ^ A.card = (1 + r) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s hes ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem hes, pow_succ,
      ← ih]
    · have himg :
          ∑ A ∈ s.powerset.image (insert e), r ^ A.card =
            r * ∑ A ∈ s.powerset, r ^ A.card := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun A hA ↦ ?_
          have heA : e ∉ A := fun h ↦ hes (Finset.mem_powerset.mp hA h)
          rw [Finset.card_insert_of_notMem heA, pow_succ']
        · intro A₁ hA₁ A₂ hA₂ hEq
          have he₁ : e ∉ A₁ := fun h ↦ hes (Finset.mem_powerset.mp hA₁ h)
          have he₂ : e ∉ A₂ := fun h ↦ hes (Finset.mem_powerset.mp hA₂ h)
          have h₁ : A₁ = (insert e A₁).erase e := (Finset.erase_insert he₁).symm
          have h₂ : A₂ = (insert e A₂).erase e := (Finset.erase_insert he₂).symm
          rw [h₁, hEq, ← h₂]
      rw [himg, ih]
      ring
    · rw [Finset.disjoint_left]
      intro A hA hAimg
      rcases Finset.mem_image.mp hAimg with ⟨B, _, rfl⟩
      exact hes (Finset.mem_powerset.mp hA (Finset.mem_insert_self e B))

private theorem rootComp_eq_of_isClosedSubgraph' {α β : Type*} {G : RootedGraph α β}
    {A : Set β} {H : Graph α β} (hconn : H.Connected) (hr : G.root ∈ V(H))
    (hcl : H ≤c G.graph.restrict A) : G.rootComp A = H := by
  have hH_comp : H.IsConnectedComponentOf (G.graph.restrict A) := by
    rw [Graph.isConnectedComponentOf_iff]
    refine ⟨hcl, ⟨G.root, hr⟩, fun K hK hKne hKH ↦ ?_⟩
    exact hconn.ext_of_isClosedSubgraph (hK.anti_right hKH hcl.le) hKne
  exact (G.rootComp_isConnectedComponentOf A).eq_of_mem_of_mem hH_comp
    (G.root_mem_vertexSet_rootComp A) hr

end PrivateHelpers

namespace RootedGraph

/-! ### Part 2: Induced Root-Extension Subgraphs $J_U = G[\{r\} \cup U]$ -/

section InducedWithRoot

variable {α β : Type*}

/-- Vertex-count relation $|V(G)| = |V(G - r)| + 1$ for a finite rooted multigraph `G`. -/
theorem ncard_vertexSet_eq_ncard_deleteRoot_add_one (G : RootedGraph α β) [Finite V(G.graph)] :
    V(G.graph).ncard = V(G.deleteRoot).ncard + 1 := by
  have hsub : ({G.root} : Set α) ⊆ V(G.graph) := singleton_subset_iff.mpr G.root_mem
  have h := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite V(G.graph))
  rw [G.vertexSet_deleteRoot]
  simpa [Set.ncard_singleton] using h.symm

/-- Vertex-count formula $|V(G - r)| = |V(G)| - 1$ for a finite rooted multigraph `G`. -/
theorem ncard_deleteRoot_eq_ncard_vertexSet_sub_one (G : RootedGraph α β) [Finite V(G.graph)] :
    V(G.deleteRoot).ncard = V(G.graph).ncard - 1 := by
  rw [G.ncard_vertexSet_eq_ncard_deleteRoot_add_one]
  omega

/-- For a vertex subset `U : Set α`, `G.inducedWithRoot U` is the subgraph $J_U = G[\{r\} \cup U]$
of `G.graph` induced by `insert G.root U`. -/
def inducedWithRoot (G : RootedGraph α β) (U : Set α) : Graph α β :=
  G.graph.induce (insert G.root U)

/-- Unfolding characterization of `RootedGraph.inducedWithRoot`. -/
theorem inducedWithRoot_def (G : RootedGraph α β) (U : Set α) :
    G.inducedWithRoot U = G.graph.induce (insert G.root U) := by
  rw [inducedWithRoot]

@[simp]
theorem vertexSet_inducedWithRoot (G : RootedGraph α β) (U : Set α) :
    V(G.inducedWithRoot U) = insert G.root U := by
  simp [inducedWithRoot_def]

theorem root_mem_vertexSet_inducedWithRoot (G : RootedGraph α β) (U : Set α) :
    G.root ∈ V(G.inducedWithRoot U) := by
  simp

/-- For a finite subset `U ⊆ V(G.deleteRoot)`, the induced subgraph $J_U = G[\{r\} \cup U]$ has
`U.ncard + 1` vertices. -/
theorem ncard_vertexSet_inducedWithRoot (G : RootedGraph α β) {U : Set α}
    (hU : U ⊆ V(G.deleteRoot)) (hfin : U.Finite) :
    V(G.inducedWithRoot U).ncard = U.ncard + 1 := by
  have hrU : G.root ∉ U := fun hr ↦ G.root_notMem_vertexSet_deleteRoot (hU hr)
  rw [G.vertexSet_inducedWithRoot, Set.ncard_insert_of_notMem hrU hfin]

/-- Finset version of `ncard_vertexSet_inducedWithRoot`. -/
theorem ncard_vertexSet_inducedWithRoot_coe (G : RootedGraph α β) {U : Finset α}
    (hU : (U : Set α) ⊆ V(G.deleteRoot)) :
    V(G.inducedWithRoot (U : Set α)).ncard = U.card + 1 := by
  rw [G.ncard_vertexSet_inducedWithRoot hU U.finite_toSet, Set.ncard_coe_finset]

@[simp]
theorem inducedWithRoot_isLink (G : RootedGraph α β) (U : Set α) (e : β) (u v : α) :
    (G.inducedWithRoot U).IsLink e u v ↔
      G.graph.IsLink e u v ∧ (u = G.root ∨ u ∈ U) ∧ (v = G.root ∨ v ∈ U) := by
  simp [inducedWithRoot_def]

theorem inducedWithRoot_le_graph (G : RootedGraph α β) {U : Set α} (hU : U ⊆ V(G.graph)) :
    G.inducedWithRoot U ≤ G.graph := by
  rw [inducedWithRoot_def]
  exact G.graph.induce_le (insert_subset G.root_mem hU)

theorem inducedWithRoot_isInducedSubgraph (G : RootedGraph α β) {U : Set α}
    (hU : U ⊆ V(G.graph)) : G.inducedWithRoot U ≤i G.graph := by
  refine ⟨G.inducedWithRoot_le_graph hU, fun e x y hxy hx hy ↦ ?_⟩
  rw [G.vertexSet_inducedWithRoot, mem_insert_iff] at hx hy
  exact (G.inducedWithRoot_isLink U e x y).mpr ⟨hxy, hx, hy⟩

/-- Finiteness of `U` transfers to `V(G.inducedWithRoot U)`. -/
instance instFiniteVertexSetInducedWithRoot (G : RootedGraph α β) (U : Set α) [Finite U] :
    Finite V(G.inducedWithRoot U) := by
  rw [G.vertexSet_inducedWithRoot]
  exact ((Set.toFinite U).insert G.root).to_subtype

/-- Finiteness of `E(G.graph)` transfers to `E(G.inducedWithRoot U)`. -/
instance instFiniteEdgeSetInducedWithRoot (G : RootedGraph α β) (U : Set α) [Finite E(G.graph)] :
    Finite E(G.inducedWithRoot U) := by
  refine ((Set.toFinite E(G.graph)).subset fun e he ↦ ?_).to_subtype
  obtain ⟨x, y, hxy⟩ := (G.inducedWithRoot U).exists_isLink_of_mem_edgeSet he
  exact ((G.inducedWithRoot_isLink U e x y).mp hxy).1.edge_mem

/-- Looplessness of `G.graph` transfers to `G.inducedWithRoot U`. -/
instance instLooplessInducedWithRoot (G : RootedGraph α β) (U : Set α) [G.graph.Loopless] :
    (G.inducedWithRoot U).Loopless where
  not_isLoopAt e x hloop := by
    rw [← Graph.isLink_self_iff, G.inducedWithRoot_isLink] at hloop
    exact hloop.1.ne rfl

/-- Simplicity of `G.graph` transfers to `G.inducedWithRoot U`. -/
instance instSimpleInducedWithRoot (G : RootedGraph α β) (U : Set α) [G.graph.Simple] :
    (G.inducedWithRoot U).Simple where
  eq_of_isLink e₁ e₂ x y h₁ h₂ :=
    (((G.inducedWithRoot_isLink U e₁ x y).mp h₁).1).eq
      (((G.inducedWithRoot_isLink U e₂ x y).mp h₂).1)

@[simp]
theorem inducedWithRoot_empty (G : RootedGraph α β) :
    G.inducedWithRoot ∅ = G.graph.induce {G.root} := by
  rw [inducedWithRoot_def, insert_empty_eq]

@[simp]
theorem inducedWithRoot_vertexSet_sdiff (G : RootedGraph α β) :
    G.inducedWithRoot (V(G.graph) \ {G.root}) = G.graph := by
  rw [inducedWithRoot_def, insert_sdiff_singleton, insert_eq_of_mem G.root_mem,
    G.graph.induce_vertexSet]

/-- Reconstructing `G.graph` as $J_{V(G - r)} = G[\{r\} \cup V(G - r)]$. -/
theorem inducedWithRoot_deleteRoot (G : RootedGraph α β) :
    G.inducedWithRoot V(G.deleteRoot) = G.graph := by
  rw [G.vertexSet_deleteRoot, G.inducedWithRoot_vertexSet_sdiff]

/-- When `G.graph` is loopless, $J_\varnothing = G[\{r\}]$ has no edges. -/
theorem edgeSet_inducedWithRoot_empty (G : RootedGraph α β) [G.graph.Loopless] :
    E(G.inducedWithRoot ∅) = ∅ := by
  ext e
  simp only [mem_empty_iff_false, iff_false]
  intro he
  obtain ⟨x, y, hxy⟩ := (G.inducedWithRoot ∅).exists_isLink_of_mem_edgeSet he
  rw [G.inducedWithRoot_isLink] at hxy
  rcases hxy with ⟨hlink, hxr, hyr⟩
  simp only [mem_empty_iff_false, or_false] at hxr hyr
  exact hlink.ne (hxr.trans hyr.symm)

/-- When `G.graph` is loopless, $T(J_\varnothing; 1, y) = 1$. -/
theorem evalXOne_graphTuttePoly_inducedWithRoot_empty (G : RootedGraph α β) [G.graph.Loopless] :
    evalXOne (graphTuttePoly (G.inducedWithRoot ∅)) = 1 :=
  evalXOne_graphTuttePoly_of_edgeSet_eq_empty G.edgeSet_inducedWithRoot_empty

end InducedWithRoot

/-! ### Part 3: Family of Root-Connected Vertex Sets $\mathcal{A}(G)$ -/

section RootConnectedSets

variable {α β : Type*}

/-- A subset `U ⊆ V(G.deleteRoot)` is *root-connected* (`G.IsRootConnectedSet U`) if the induced
subgraph $J_U = G[\{r\} \cup U]$ is connected. -/
def IsRootConnectedSet (G : RootedGraph α β) (U : Set α) : Prop :=
  U ⊆ V(G.deleteRoot) ∧ (G.inducedWithRoot U).Connected

/-- Unfolding characterization of `RootedGraph.IsRootConnectedSet`. -/
theorem isRootConnectedSet_def (G : RootedGraph α β) (U : Set α) :
    G.IsRootConnectedSet U = (U ⊆ V(G.deleteRoot) ∧ (G.inducedWithRoot U).Connected) := by
  rw [IsRootConnectedSet]

/-- Logical characterization of `RootedGraph.IsRootConnectedSet`. -/
@[simp, grind =]
theorem isRootConnectedSet_iff (G : RootedGraph α β) (U : Set α) :
    G.IsRootConnectedSet U ↔ U ⊆ V(G.deleteRoot) ∧ (G.inducedWithRoot U).Connected := by
  rw [IsRootConnectedSet]

theorem IsRootConnectedSet.subset_deleteRoot {G : RootedGraph α β} {U : Set α}
    (hU : G.IsRootConnectedSet U) : U ⊆ V(G.deleteRoot) :=
  ((G.isRootConnectedSet_iff U).mp hU).1

theorem IsRootConnectedSet.subset_vertexSet {G : RootedGraph α β} {U : Set α}
    (hU : G.IsRootConnectedSet U) : U ⊆ V(G.graph) :=
  hU.subset_deleteRoot.trans G.deleteRoot_le_graph.vertexSet_mono

theorem IsRootConnectedSet.connected {G : RootedGraph α β} {U : Set α}
    (hU : G.IsRootConnectedSet U) : (G.inducedWithRoot U).Connected :=
  ((G.isRootConnectedSet_iff U).mp hU).2

/-- The empty vertex set $\varnothing$ always belongs to $\mathcal{A}(G)$, since $J_\varnothing$
has the single vertex `G.root`. -/
theorem isRootConnectedSet_empty (G : RootedGraph α β) : G.IsRootConnectedSet ∅ := by
  rw [G.isRootConnectedSet_iff]
  refine ⟨empty_subset _, ?_⟩
  rw [Graph.connected_iff_forall_reachable]
  have hr : G.root ∈ V(G.inducedWithRoot ∅) := G.root_mem_vertexSet_inducedWithRoot ∅
  refine ⟨⟨G.root, hr⟩, fun a b ha hb ↦ ?_⟩
  rw [G.vertexSet_inducedWithRoot, insert_empty_eq, mem_singleton_iff] at ha hb
  subst ha hb
  exact Graph.Reachable.refl hr

/-- When `G.graph` is connected, the full root-deleted vertex set `V(G.deleteRoot)` is
root-connected. -/
theorem isRootConnectedSet_deleteRoot {G : RootedGraph α β} (hconn : G.graph.Connected) :
    G.IsRootConnectedSet V(G.deleteRoot) := by
  rw [G.isRootConnectedSet_iff, G.inducedWithRoot_deleteRoot]
  exact ⟨Subset.rfl, hconn⟩

/-- The finite vertex ground set `V(G.deleteRoot)` as a `Finset α` when `[Finite V(G.graph)]`. -/
noncomputable def deleteRootFinset (G : RootedGraph α β) [Finite V(G.graph)] : Finset α :=
  (Set.toFinite V(G.deleteRoot)).toFinset

/-- Unfolding characterization of `RootedGraph.deleteRootFinset`. -/
theorem deleteRootFinset_def (G : RootedGraph α β) [Finite V(G.graph)] :
    G.deleteRootFinset = (Set.toFinite V(G.deleteRoot)).toFinset := by
  rw [deleteRootFinset]

@[simp]
theorem mem_deleteRootFinset (G : RootedGraph α β) [Finite V(G.graph)] (v : α) :
    v ∈ G.deleteRootFinset ↔ v ∈ V(G.deleteRoot) := by
  rw [deleteRootFinset_def]
  exact Set.Finite.mem_toFinset _

@[simp]
theorem coe_deleteRootFinset (G : RootedGraph α β) [Finite V(G.graph)] :
    (G.deleteRootFinset : Set α) = V(G.deleteRoot) := by
  rw [deleteRootFinset_def]
  exact Set.Finite.coe_toFinset _

@[simp]
theorem card_deleteRootFinset (G : RootedGraph α β) [Finite V(G.graph)] :
    G.deleteRootFinset.card = V(G.deleteRoot).ncard := by
  rw [deleteRootFinset_def]
  exact (Set.ncard_eq_toFinset_card V(G.deleteRoot) (Set.toFinite V(G.deleteRoot))).symm

/-- The finite family $\mathcal{A}(G) = \{U \subseteq V(G - r) : J_U \text{ is connected}\}$ of
root-connected vertex subsets of a finite rooted multigraph `G`. -/
noncomputable def rootConnectedFinsets (G : RootedGraph α β) [Finite V(G.graph)] :
    Finset (Finset α) :=
  @Finset.filter (Finset α) (fun U ↦ (G.inducedWithRoot (U : Set α)).Connected)
    (fun _ ↦ Classical.propDecidable _) G.deleteRootFinset.powerset

/-- Unfolding characterization of `RootedGraph.rootConnectedFinsets`. -/
theorem rootConnectedFinsets_def (G : RootedGraph α β) [Finite V(G.graph)] :
    G.rootConnectedFinsets =
      @Finset.filter (Finset α) (fun U ↦ (G.inducedWithRoot (U : Set α)).Connected)
        (fun _ ↦ Classical.propDecidable _) G.deleteRootFinset.powerset := by
  rw [rootConnectedFinsets]

@[simp]
theorem mem_rootConnectedFinsets_iff (G : RootedGraph α β) [Finite V(G.graph)] (U : Finset α) :
    U ∈ G.rootConnectedFinsets ↔ G.IsRootConnectedSet (U : Set α) := by
  classical
  rw [rootConnectedFinsets_def, Finset.mem_filter, Finset.mem_powerset,
    ← Finset.coe_subset, G.coe_deleteRootFinset, G.isRootConnectedSet_iff]

theorem empty_mem_rootConnectedFinsets (G : RootedGraph α β) [Finite V(G.graph)] :
    ∅ ∈ G.rootConnectedFinsets := by
  rw [G.mem_rootConnectedFinsets_iff, Finset.coe_empty]
  exact G.isRootConnectedSet_empty

theorem deleteRootFinset_mem_rootConnectedFinsets {G : RootedGraph α β} [Finite V(G.graph)]
    (hconn : G.graph.Connected) : G.deleteRootFinset ∈ G.rootConnectedFinsets := by
  rw [G.mem_rootConnectedFinsets_iff, G.coe_deleteRootFinset]
  exact G.isRootConnectedSet_deleteRoot hconn

end RootConnectedSets

/-! ### Part 4: Root Degree Bounds, Root-to-$U$ Edges $a_G(U)$, and Cut Decompositions -/

section RootEdgesAndCuts

variable {α β : Type*}

/-- For a connected finite-edge rooted multigraph `G` with `1 ≤ V(G.deleteRoot).ncard`, the root
vertex has degree at least `1`. -/
theorem one_le_degree_root_of_connected (G : RootedGraph α β) [Finite E(G.graph)]
    (hconn : G.graph.Connected) (hs : 1 ≤ V(G.deleteRoot).ncard) :
    1 ≤ G.graph.degree G.root := by
  have hne : V(G.deleteRoot).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨v, hv⟩ := hne
  obtain ⟨hvG, hvr⟩ := (G.mem_vertexSet_deleteRoot_iff v).mp hv
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hconn.reachable G.root_mem hvG)
  have hinc_fin : (G.graph.incidenceSet G.root).Finite :=
    (Set.toFinite E(G.graph)).subset (G.graph.incidenceSet_subset_edgeSet G.root)
  rw [G.graph.degree_eq_ncard_add_ncard hinc_fin]
  cases p with
  | nil => exact (hvr rfl).elim
  | @cons _ u _ e hlink _ =>
    have he : e ∈ G.graph.incidenceSet G.root := hlink.inc_left
    have hpos : 0 < (G.graph.incidenceSet G.root).ncard :=
      Set.ncard_pos hinc_fin |>.mpr ⟨e, he⟩
    omega

/-- Variant of `one_le_degree_root_of_connected` phrased via `2 ≤ V(G.graph).ncard`. -/
theorem one_le_degree_root_of_two_le_ncard_vertexSet (G : RootedGraph α β) [Finite V(G.graph)]
    [Finite E(G.graph)] (hconn : G.graph.Connected) (hn : 2 ≤ V(G.graph).ncard) :
    1 ≤ G.graph.degree G.root := by
  have hs : 1 ≤ V(G.deleteRoot).ncard := by
    have h := G.ncard_vertexSet_eq_ncard_deleteRoot_add_one
    omega
  exact G.one_le_degree_root_of_connected hconn hs

/-- The set $E_G(\{r\}, U)$ of edges of `G.graph` linking `G.root` to some vertex in `U`. -/
def rootEdges (G : RootedGraph α β) (U : Set α) : Set β :=
  {e | ∃ u ∈ U, G.graph.IsLink e G.root u}

/-- Unfolding characterization of `RootedGraph.rootEdges`. -/
theorem rootEdges_def (G : RootedGraph α β) (U : Set α) :
    G.rootEdges U = {e | ∃ u ∈ U, G.graph.IsLink e G.root u} := by
  rw [rootEdges]

@[simp, grind =]
theorem mem_rootEdges_iff (G : RootedGraph α β) (U : Set α) (e : β) :
    e ∈ G.rootEdges U ↔ ∃ u ∈ U, G.graph.IsLink e G.root u := by
  rw [rootEdges]
  rfl

/-- The number $a_G(U) = |E_G(\{r\}, U)|$ of edges of `G.graph` between `G.root` and `U`. -/
noncomputable def rootEdgeCount (G : RootedGraph α β) (U : Set α) : ℕ :=
  (G.rootEdges U).ncard

/-- Unfolding characterization of `RootedGraph.rootEdgeCount`. -/
theorem rootEdgeCount_def (G : RootedGraph α β) (U : Set α) :
    G.rootEdgeCount U = (G.rootEdges U).ncard := by
  rw [rootEdgeCount]

theorem rootEdges_subset_edgeSet (G : RootedGraph α β) (U : Set α) :
    G.rootEdges U ⊆ E(G.graph) :=
  fun _ ⟨_, _, hlink⟩ ↦ hlink.edge_mem

@[simp]
theorem rootEdges_empty (G : RootedGraph α β) : G.rootEdges ∅ = ∅ := by
  ext e
  simp

@[simp]
theorem rootEdgeCount_empty (G : RootedGraph α β) : G.rootEdgeCount ∅ = 0 := by
  rw [rootEdgeCount_def, G.rootEdges_empty, ncard_empty]

theorem rootEdges_mono (G : RootedGraph α β) {U W : Set α} (hUW : U ⊆ W) :
    G.rootEdges U ⊆ G.rootEdges W :=
  fun _ ⟨u, hu, hlink⟩ ↦ ⟨u, hUW hu, hlink⟩

/-- On a loopless rooted multigraph `G`, the root-to-$V(G - r)$ edge set coincides with the
incidence set `G.graph.incidenceSet G.root`. -/
theorem rootEdges_deleteRoot_eq_incidenceSet (G : RootedGraph α β) [G.graph.Loopless] :
    G.rootEdges V(G.deleteRoot) = G.graph.incidenceSet G.root := by
  ext e
  simp only [mem_rootEdges_iff, Graph.mem_incidenceSet]
  constructor
  · rintro ⟨u, _, hlink⟩
    exact hlink.inc_left
  · rintro ⟨u, hlink⟩
    exact ⟨u, (G.mem_vertexSet_deleteRoot_iff u).mpr ⟨hlink.right_mem, hlink.ne.symm⟩, hlink⟩

/-- On a finite-edge loopless rooted multigraph `G`, $a_G(V(G - r)) = d_G(r)$. -/
theorem rootEdgeCount_deleteRoot_eq_degree_root (G : RootedGraph α β) [Finite E(G.graph)]
    [G.graph.Loopless] : G.rootEdgeCount V(G.deleteRoot) = G.graph.degree G.root := by
  have hinc_fin : (G.graph.incidenceSet G.root).Finite :=
    (Set.toFinite E(G.graph)).subset (G.graph.incidenceSet_subset_edgeSet G.root)
  have hloop_empty : G.graph.loopSet G.root = ∅ := by
    ext e
    simp only [Graph.mem_loopSet, mem_empty_iff_false, iff_false]
    exact G.graph.not_isLoopAt e G.root
  rw [rootEdgeCount_def, G.rootEdges_deleteRoot_eq_incidenceSet,
    G.graph.degree_eq_ncard_add_ncard hinc_fin, hloop_empty, ncard_empty, add_zero]

/-- On a simple rooted graph `G`, `G.rootEdgeCount U` equals the number of vertices in `U`
adjacent to `G.root`. -/
private theorem rootEdgeCount_eq_ncard_adj (G : RootedGraph α β) [G.graph.Simple] (U : Set α) :
    G.rootEdgeCount U = {u ∈ U | G.graph.Adj G.root u}.ncard := by
  rw [rootEdgeCount_def]
  refine Set.ncard_congr
    (fun e he ↦ Classical.choose ((G.mem_rootEdges_iff U e).mp he)) ?_ ?_ ?_
  · intro e he
    have hspec := Classical.choose_spec ((G.mem_rootEdges_iff U e).mp he)
    exact ⟨hspec.1, ⟨e, hspec.2⟩⟩
  · intro e₁ e₂ he₁ he₂ hEq
    have h₁ := (Classical.choose_spec ((G.mem_rootEdges_iff U e₁).mp he₁)).2
    have h₂ := (Classical.choose_spec ((G.mem_rootEdges_iff U e₂).mp he₂)).2
    rw [← hEq] at h₂
    exact h₁.eq h₂
  · intro u ⟨huU, e, hlink⟩
    have he : e ∈ G.rootEdges U := (G.mem_rootEdges_iff U e).mpr ⟨u, huU, hlink⟩
    refine ⟨e, he, ?_⟩
    have hspec := (Classical.choose_spec ((G.mem_rootEdges_iff U e).mp he)).2
    rcases hspec.eq_and_eq_or_eq_and_eq hlink with ⟨-, hEq⟩ | ⟨hroot, -⟩
    · exact hEq
    · exact (hlink.ne hroot).elim

/-- For any simple finite rooted graph `G` and `U ⊆ V(G.deleteRoot)`, $a_G(U) \le |U|$. -/
theorem rootEdgeCount_le_ncard (G : RootedGraph α β) [Finite V(G.graph)] [G.graph.Simple]
    {U : Set α} (hU : U ⊆ V(G.deleteRoot)) : G.rootEdgeCount U ≤ U.ncard := by
  have hU_fin : U.Finite := (Set.toFinite V(G.deleteRoot)).subset hU
  rw [G.rootEdgeCount_eq_ncard_adj U]
  exact Set.ncard_le_ncard (fun _ hu ↦ hu.1) hU_fin

/-- On any simple finite rooted graph `G`, $d_G(r) \le |V(G - r)|$. -/
theorem degree_root_le_ncard_deleteRoot (G : RootedGraph α β) [Finite V(G.graph)]
    [G.graph.Simple] : G.graph.degree G.root ≤ V(G.deleteRoot).ncard := by
  rw [← G.rootEdgeCount_deleteRoot_eq_degree_root]
  exact G.rootEdgeCount_le_ncard Subset.rfl

/-- When `G` is simple and $d_G(r) = |V(G - r)|$, `G.root` is adjacent to every vertex of
`G.deleteRoot`. -/
theorem adj_root_of_degree_root_eq_ncard_deleteRoot (G : RootedGraph α β) [Finite V(G.graph)]
    [G.graph.Simple] (hdeg : G.graph.degree G.root = V(G.deleteRoot).ncard) {v : α}
    (hv : v ∈ V(G.deleteRoot)) : G.graph.Adj G.root v := by
  have hcount : {u ∈ V(G.deleteRoot) | G.graph.Adj G.root u}.ncard = V(G.deleteRoot).ncard := by
    rw [← G.rootEdgeCount_eq_ncard_adj, G.rootEdgeCount_deleteRoot_eq_degree_root, hdeg]
  have hEq : {u ∈ V(G.deleteRoot) | G.graph.Adj G.root u} = V(G.deleteRoot) :=
    Set.eq_of_subset_of_ncard_le (fun _ hu ↦ hu.1) (le_of_eq hcount.symm)
      (Set.toFinite V(G.deleteRoot))
  have hv' : v ∈ {u ∈ V(G.deleteRoot) | G.graph.Adj G.root u} := hEq.symm ▸ hv
  exact hv'.2

/-- When `G` is simple and $d_G(r) = |V(G - r)|$, every subset `U ⊆ V(G.deleteRoot)` satisfies
$a_G(U) = |U|$. -/
theorem rootEdgeCount_eq_ncard_of_degree_root_eq (G : RootedGraph α β) [Finite V(G.graph)]
    [G.graph.Simple] (hdeg : G.graph.degree G.root = V(G.deleteRoot).ncard) {U : Set α}
    (hU : U ⊆ V(G.deleteRoot)) : G.rootEdgeCount U = U.ncard := by
  rw [G.rootEdgeCount_eq_ncard_adj U]
  have hEq : {u ∈ U | G.graph.Adj G.root u} = U := by
    ext u
    exact ⟨fun hu ↦ hu.1,
      fun hu ↦ ⟨hu, G.adj_root_of_degree_root_eq_ncard_deleteRoot hdeg (hU hu)⟩⟩
  rw [hEq]

/-- When `G` is simple and $d_G(r) = |V(G - r)|$, every subset `U ⊆ V(G.deleteRoot)` is
root-connected. -/
theorem isRootConnectedSet_of_degree_root_eq_ncard_deleteRoot (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple] (hdeg : G.graph.degree G.root = V(G.deleteRoot).ncard)
    {U : Set α} (hU : U ⊆ V(G.deleteRoot)) : G.IsRootConnectedSet U := by
  rw [G.isRootConnectedSet_iff]
  refine ⟨hU, ?_⟩
  rw [Graph.connected_iff_forall_reachable]
  have hr : G.root ∈ V(G.inducedWithRoot U) := G.root_mem_vertexSet_inducedWithRoot U
  have hreach : ∀ z ∈ V(G.inducedWithRoot U), (G.inducedWithRoot U).Reachable G.root z := by
    intro z hz
    rw [G.vertexSet_inducedWithRoot, mem_insert_iff] at hz
    rcases hz with rfl | hzU
    · exact Graph.Reachable.refl hr
    · obtain ⟨e, hlink⟩ := G.adj_root_of_degree_root_eq_ncard_deleteRoot hdeg (hU hzU)
      have hlink' : (G.inducedWithRoot U).IsLink e G.root z :=
        (G.inducedWithRoot_isLink U e G.root z).mpr ⟨hlink, Or.inl rfl, Or.inr hzU⟩
      exact hlink'.reachable
  exact ⟨⟨G.root, hr⟩, fun a b ha hb ↦ (hreach a ha).symm.trans (hreach b hb)⟩

/-- When `G` is simple and $d_G(r) = |V(G - r)|$, every subset of `G.deleteRootFinset` belongs to
`G.rootConnectedFinsets`. -/
theorem rootConnectedFinsets_eq_powerset_of_degree_root_eq (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple]
    (hdeg : G.graph.degree G.root = V(G.deleteRoot).ncard) :
    G.rootConnectedFinsets = G.deleteRootFinset.powerset := by
  ext U
  rw [G.mem_rootConnectedFinsets_iff, Finset.mem_powerset, ← Finset.coe_subset,
    G.coe_deleteRootFinset]
  exact ⟨fun h ↦ h.subset_deleteRoot,
    G.isRootConnectedSet_of_degree_root_eq_ncard_deleteRoot hdeg⟩

/-- Set-level decomposition $E(J_U) = E(H[U]) \cup E_G(\{r\}, U)$ for loopless `G` and
`U ⊆ V(G.deleteRoot)`. -/
theorem edgeSet_inducedWithRoot_eq_union (G : RootedGraph α β) [G.graph.Loopless] {U : Set α}
    (hU : U ⊆ V(G.deleteRoot)) :
    E(G.inducedWithRoot U) = E(G.deleteRoot.induce U) ∪ G.rootEdges U := by
  ext e
  simp only [Graph.edgeSet_induce, G.inducedWithRoot_def, mem_union, G.mem_rootEdges_iff,
    mem_ofPred_eq, mem_insert_iff, G.deleteRoot_isLink]
  constructor
  · rintro ⟨x, y, hxy, rfl | hxU, rfl | hyU⟩
    · exact (hxy.ne rfl).elim
    · exact Or.inr ⟨y, hyU, hxy⟩
    · exact Or.inr ⟨x, hxU, hxy.symm⟩
    · have hxr : x ≠ G.root := ((G.mem_vertexSet_deleteRoot_iff x).mp (hU hxU)).2
      have hyr : y ≠ G.root := ((G.mem_vertexSet_deleteRoot_iff y).mp (hU hyU)).2
      exact Or.inl ⟨x, y, ⟨hxy, hxr, hyr⟩, hxU, hyU⟩
  · rintro (⟨x, y, ⟨hxy, -, -⟩, hxU, hyU⟩ | ⟨u, huU, hlink⟩)
    · exact ⟨x, y, hxy, Or.inr hxU, Or.inr hyU⟩
    · exact ⟨G.root, u, hlink, Or.inl rfl, Or.inr huU⟩

/-- Disjointness of $E(H[U])$ and $E_G(\{r\}, U)$. -/
theorem disjoint_edgeSet_induce_rootEdges (G : RootedGraph α β) (U : Set α) :
    Disjoint E(G.deleteRoot.induce U) (G.rootEdges U) := by
  rw [Set.disjoint_left]
  rintro e ⟨x, y, hxy_del, -, -⟩ ⟨u, _, hlink_r⟩
  rcases (G.deleteRoot_isLink e x y).mp hxy_del with ⟨hxy, hxr, hyr⟩
  rcases hlink_r.inc_left.eq_or_eq_of_isLink hxy with hrx | hry
  · exact hxr hrx.symm
  · exact hyr hry.symm

/-- Disjoint edge-count identity $|E(J_U)| = |E(H[U])| + a_G(U)$ for loopless finite-edge `G` and
`U ⊆ V(G.deleteRoot)`. -/
theorem ncard_edgeSet_inducedWithRoot (G : RootedGraph α β) [Finite E(G.graph)]
    [G.graph.Loopless] {U : Set α} (hU : U ⊆ V(G.deleteRoot)) :
    E(G.inducedWithRoot U).ncard = E(G.deleteRoot.induce U).ncard + G.rootEdgeCount U := by
  have h₁ : E(G.deleteRoot.induce U).Finite :=
    (Set.toFinite E(G.deleteRoot)).subset (G.deleteRoot.induce_le hU).edgeSet_mono
  have h₂ : (G.rootEdges U).Finite :=
    (Set.toFinite E(G.graph)).subset (G.rootEdges_subset_edgeSet U)
  rw [G.edgeSet_inducedWithRoot_eq_union hU, G.rootEdgeCount_def,
    Set.ncard_union_eq (G.disjoint_edgeSet_induce_rootEdges U) h₁ h₂]

/-- Disjoint three-part edge-count decomposition
$|E(H)| = |E(H[U])| + |E(H[V(H) \setminus U])| + |\delta_H(U)|$ for $H = G - r$ and
`U ⊆ V(G.deleteRoot)`. -/
theorem ncard_edgeSet_deleteRoot_eq (G : RootedGraph α β) [Finite E(G.graph)] {U : Set α}
    (hU : U ⊆ V(G.deleteRoot)) :
    E(G.deleteRoot).ncard =
      E(G.deleteRoot.induce U).ncard +
        E(G.deleteRoot.induce (V(G.deleteRoot) \ U)).ncard +
        (G.deleteRoot.edgeCut U).ncard := by
  let H := G.deleteRoot
  let E₁ := E(H.induce U)
  let E₂ := E(H.induce (V(H) \ U))
  let E₃ := H.edgeCut U
  have hE : E(H) = E₁ ∪ E₂ ∪ E₃ := by
    ext e
    constructor
    · intro he
      obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet he
      by_cases hx : x ∈ U
      · by_cases hy : y ∈ U
        · exact Or.inl (Or.inl ⟨x, y, hxy, hx, hy⟩)
        · exact Or.inr (Graph.mem_edgeCut_iff.mpr ⟨x, y, hxy, hx, hy⟩)
      · by_cases hy : y ∈ U
        · exact Or.inr (Graph.mem_edgeCut_iff.mpr ⟨y, x, hxy.symm, hy, hx⟩)
        · exact Or.inl (Or.inr ⟨x, y, hxy, ⟨hxy.left_mem, hx⟩, ⟨hxy.right_mem, hy⟩⟩)
    · rintro ((he₁ | he₂) | he₃)
      · exact (H.induce_le hU).edgeSet_mono he₁
      · exact (H.induce_le sdiff_subset).edgeSet_mono he₂
      · exact H.edgeCut_subset_edgeSet he₃
  have hdisj₁₂ : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    rintro e ⟨x₁, y₁, h₁, hx₁, -⟩ ⟨x₂, y₂, h₂, ⟨-, hx₂⟩, ⟨-, hy₂⟩⟩
    rcases h₁.inc_left.eq_or_eq_of_isLink h₂ with rfl | rfl
    · exact hx₂ hx₁
    · exact hy₂ hx₁
  have hdisj₁₂_₃ : Disjoint (E₁ ∪ E₂) E₃ := by
    rw [Set.disjoint_left]
    rintro e (⟨x₁, y₁, h₁, hx₁, hy₁⟩ | ⟨x₁, y₁, h₁, ⟨-, hx₁⟩, ⟨-, hy₁⟩⟩) he₃
    · obtain ⟨x₃, y₃, h₃, hx₃, hy₃⟩ := Graph.mem_edgeCut_iff.mp he₃
      rcases h₃.inc_right.eq_or_eq_of_isLink h₁ with rfl | rfl
      · exact hy₃ hx₁
      · exact hy₃ hy₁
    · obtain ⟨x₃, y₃, h₃, hx₃, -⟩ := Graph.mem_edgeCut_iff.mp he₃
      rcases h₃.inc_left.eq_or_eq_of_isLink h₁ with rfl | rfl
      · exact hx₁ hx₃
      · exact hy₁ hx₃
  have hfin₁ : E₁.Finite := (Set.toFinite E(H)).subset (H.induce_le hU).edgeSet_mono
  have hfin₂ : E₂.Finite := (Set.toFinite E(H)).subset (H.induce_le sdiff_subset).edgeSet_mono
  have hfin₃ : E₃.Finite := (Set.toFinite E(H)).subset H.edgeCut_subset_edgeSet
  rw [hE, Set.ncard_union_eq hdisj₁₂_₃ (hfin₁.union hfin₂) hfin₃,
    Set.ncard_union_eq hdisj₁₂ hfin₁ hfin₂]

/-- The edge cut $\delta_H(\varnothing)$ of `G.deleteRoot` is empty. -/
theorem edgeCut_deleteRoot_empty (G : RootedGraph α β) : G.deleteRoot.edgeCut ∅ = ∅ :=
  G.deleteRoot.edgeCut_empty

/-- The edge cut $\delta_H(V(H))$ of `G.deleteRoot` is empty. -/
theorem edgeCut_deleteRoot_self (G : RootedGraph α β) :
    G.deleteRoot.edgeCut V(G.deleteRoot) = ∅ :=
  G.deleteRoot.edgeCut_vertexSet

/-- Complement symmetry $\delta_H(V(H) \setminus U) = \delta_H(U)$ on `G.deleteRoot`. -/
theorem edgeCut_deleteRoot_compl (G : RootedGraph α β) (U : Set α) :
    G.deleteRoot.edgeCut (V(G.deleteRoot) \ U) = G.deleteRoot.edgeCut U :=
  G.deleteRoot.edgeCut_vertexSet_diff

/-- For a connected root-deleted subgraph $H = G - r$ and any nonempty proper subset
`U ⊆ V(G.deleteRoot)`, the edge cut $\delta_H(U)$ has size at least `1`. -/
theorem one_le_ncard_edgeCut_deleteRoot (G : RootedGraph α β) [Finite E(G.graph)]
    (hconn : G.deleteRoot.Connected) {U : Set α} (hU : U ⊆ V(G.deleteRoot))
    (hne : U.Nonempty) (hproper : U ≠ V(G.deleteRoot)) :
    1 ≤ (G.deleteRoot.edgeCut U).ncard := by
  obtain ⟨u, hu⟩ := hne
  have hnot_sub : ¬ V(G.deleteRoot) ⊆ U := fun hsub ↦ hproper (Subset.antisymm hU hsub)
  obtain ⟨v, hvH, hvU⟩ := Set.not_subset.mp hnot_sub
  have hcut_ne : (G.deleteRoot.edgeCut U).Nonempty :=
    (hconn.reachable (hU hu) hvH).edgeCut_nonempty hu hvU
  have hcut_fin : (G.deleteRoot.edgeCut U).Finite :=
    (Set.toFinite E(G.deleteRoot)).subset G.deleteRoot.edgeCut_subset_edgeSet
  have hpos : 0 < (G.deleteRoot.edgeCut U).ncard := (Set.ncard_pos hcut_fin).mpr hcut_ne
  omega

end RootEdgesAndCuts

/-! ### Part 5: Expansion Formula for $T(\Gamma(G); 0, y)$ over $\mathcal{A}(G)$ -/

section ExpansionFormula

variable {α β : Type*}

/-- For every edge set `A : Set β`, the non-root vertex set $U_A = V(C_G(A)) \setminus \{r\}$ of
the root component $C_G(A)$ belongs to $\mathcal{A}(G)$. -/
theorem isRootConnectedSet_vertexSet_rootComp_sdiff (G : RootedGraph α β) (A : Set β) :
    G.IsRootConnectedSet (V(G.rootComp A) \ {G.root}) := by
  let U := V(G.rootComp A) \ {G.root}
  rw [G.isRootConnectedSet_iff]
  have hsub : U ⊆ V(G.deleteRoot) := by
    rw [G.vertexSet_deleteRoot]
    exact sdiff_le_sdiff_right (G.vertexSet_rootComp_subset A)
  refine ⟨hsub, ?_⟩
  have hVU : V(G.inducedWithRoot U) = V(G.rootComp A) := by
    rw [G.vertexSet_inducedWithRoot, insert_sdiff_singleton,
      insert_eq_of_mem (G.root_mem_vertexSet_rootComp A)]
  have hle : G.rootComp A ≤ G.inducedWithRoot U := by
    refine ⟨le_of_eq hVU.symm, fun e x y hxy ↦ ?_⟩
    have hxyG : G.graph.IsLink e x y := hxy.mono (G.rootComp_le_graph A)
    have hx : x ∈ insert G.root U := by
      rw [← G.vertexSet_inducedWithRoot, hVU]
      exact hxy.left_mem
    have hy : y ∈ insert G.root U := by
      rw [← G.vertexSet_inducedWithRoot, hVU]
      exact hxy.right_mem
    exact (G.inducedWithRoot_isLink U e x y).mpr
      ⟨hxyG, mem_insert_iff.mp hx, mem_insert_iff.mp hy⟩
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨G.root, G.root_mem_vertexSet_inducedWithRoot U⟩, fun x y hx hy ↦ ?_⟩
  rw [hVU] at hx hy
  exact ((G.rootComp_connected A).reachable hx hy).mono hle

/-- Decomposition of the edge cut $\delta_G(\{r\} \cup U)$ in `G.graph` as
$\delta_H(U) \cup E_G(\{r\}, V(H) \setminus U)$ for `U ⊆ V(G.deleteRoot)`. -/
theorem edgeCut_insert_root_eq_union (G : RootedGraph α β) {U : Set α}
    (hU : U ⊆ V(G.deleteRoot)) :
    G.graph.edgeCut (insert G.root U) =
      G.deleteRoot.edgeCut U ∪ G.rootEdges (V(G.deleteRoot) \ U) := by
  ext e
  simp only [Graph.mem_edgeCut_iff, mem_union, G.mem_rootEdges_iff, G.deleteRoot_isLink,
    G.mem_vertexSet_deleteRoot_iff, mem_sdiff, mem_insert_iff, not_or]
  constructor
  · rintro ⟨x, y, hxy, rfl | hxU, hyr, hyU⟩
    · exact Or.inr ⟨y, ⟨⟨hxy.right_mem, hyr⟩, hyU⟩, hxy⟩
    · have hxr : x ≠ G.root := ((G.mem_vertexSet_deleteRoot_iff x).mp (hU hxU)).2
      exact Or.inl ⟨x, y, ⟨hxy, hxr, hyr⟩, hxU, hyU⟩
  · rintro (⟨x, y, ⟨hxy, -, hyr⟩, hxU, hyU⟩ | ⟨y, ⟨⟨-, hyr⟩, hyU⟩, hxy⟩)
    · exact ⟨x, y, hxy, Or.inr hxU, hyr, hyU⟩
    · exact ⟨G.root, y, hxy, Or.inl rfl, hyr, hyU⟩

/-- Disjointness of $E(J_U)$ and $E(H[V(H) \setminus U])$ for any `U : Set α`. -/
private theorem disjoint_edgeSet_inducedWithRoot_compl (G : RootedGraph α β) (U : Set α) :
    Disjoint E(G.inducedWithRoot U) E(G.deleteRoot.induce (V(G.deleteRoot) \ U)) := by
  rw [Set.disjoint_left]
  rintro e ⟨x₁, y₁, h₁, hx₁, -⟩ ⟨x₂, y₂, h₂_del, ⟨-, hx₂U⟩, ⟨-, hy₂U⟩⟩
  rcases (G.deleteRoot_isLink e x₂ y₂).mp h₂_del with ⟨h₂, hx₂r, hy₂r⟩
  have hx₂_not : x₂ ∉ insert G.root U := by simp [hx₂r, hx₂U]
  have hy₂_not : y₂ ∉ insert G.root U := by simp [hy₂r, hy₂U]
  rcases h₁.inc_left.eq_or_eq_of_isLink h₂ with rfl | rfl
  · exact hx₂_not hx₁
  · exact hy₂_not hx₁

/-- Forward direction of the expansion bijection: if `A ⊆ E(G.graph)` satisfies
`V(G.rootComp A) = insert G.root U` for `U ⊆ V(G.deleteRoot)`, then `A` splits into
`A ∩ E(J_U)` and `A ∩ E(H[V(H) \ U])` with `(J_U.restrict (A ∩ E(J_U))) = G.rootComp A`. -/
private theorem split_of_vertexSet_rootComp_eq (G : RootedGraph α β) {U : Set α}
    (_hU : U ⊆ V(G.deleteRoot)) {A : Set β} (hAE : A ⊆ E(G.graph))
    (hVA : V(G.rootComp A) = insert G.root U) :
    A = (A ∩ E(G.inducedWithRoot U)) ∪
        (A ∩ E(G.deleteRoot.induce (V(G.deleteRoot) \ U))) ∧
      (G.inducedWithRoot U).restrict (A ∩ E(G.inducedWithRoot U)) = G.rootComp A := by
  let S := insert G.root U
  have hcl := G.rootComp_isClosedSubgraph A
  refine ⟨?_, ?_⟩
  · refine Subset.antisymm (fun e heA ↦ ?_)
      (union_subset inter_subset_left inter_subset_left)
    obtain ⟨x, y, hxy⟩ := G.graph.exists_isLink_of_mem_edgeSet (hAE heA)
    have hxy_res : (G.graph.restrict A).IsLink e x y := by
      rw [Graph.restrict_isLink]
      exact ⟨heA, hxy⟩
    have hiff : x ∈ S ↔ y ∈ S := by
      change x ∈ insert G.root U ↔ y ∈ insert G.root U
      rw [← hVA]
      exact hcl.mem_iff_of_isLink hxy_res
    by_cases hxS : x ∈ S
    · have hyS : y ∈ S := hiff.mp hxS
      exact Or.inl ⟨heA, x, y, hxy, hxS, hyS⟩
    · have hyS : y ∉ S := fun hy ↦ hxS (hiff.mpr hy)
      change x ∉ insert G.root U at hxS
      change y ∉ insert G.root U at hyS
      rw [mem_insert_iff, not_or] at hxS hyS
      have hx_del : x ∈ V(G.deleteRoot) \ U :=
        ⟨(G.mem_vertexSet_deleteRoot_iff x).mpr ⟨hxy.left_mem, hxS.1⟩, hxS.2⟩
      have hy_del : y ∈ V(G.deleteRoot) \ U :=
        ⟨(G.mem_vertexSet_deleteRoot_iff y).mpr ⟨hxy.right_mem, hyS.1⟩, hyS.2⟩
      exact Or.inr ⟨heA, x, y, (G.deleteRoot_isLink e x y).mpr ⟨hxy, hxS.1, hyS.1⟩,
        hx_del, hy_del⟩
  · refine Graph.ext ?_ fun e x y ↦ ?_
    · rw [Graph.vertexSet_restrict, G.vertexSet_inducedWithRoot, hVA]
    · rw [Graph.restrict_isLink, G.inducedWithRoot_isLink]
      constructor
      · rintro ⟨⟨heA, -⟩, hxy, hx, hy⟩
        have hxy_res : (G.graph.restrict A).IsLink e x y := by
          rw [Graph.restrict_isLink]
          exact ⟨heA, hxy⟩
        have hx' : x ∈ V(G.rootComp A) := by rwa [hVA, mem_insert_iff]
        have hy' : y ∈ V(G.rootComp A) := by rwa [hVA, mem_insert_iff]
        exact hcl.isInducedSubgraph.isLink_of_mem_mem hxy_res hx' hy'
      · intro hxy_rc
        have hxy_res : (G.graph.restrict A).IsLink e x y := hxy_rc.mono hcl.le
        rw [Graph.restrict_isLink] at hxy_res
        rcases hxy_res with ⟨heA, hxy⟩
        have hx : x ∈ insert G.root U := hVA ▸ hxy_rc.left_mem
        have hy : y ∈ insert G.root U := hVA ▸ hxy_rc.right_mem
        exact ⟨⟨heA, x, y, hxy, hx, hy⟩, hxy, mem_insert_iff.mp hx, mem_insert_iff.mp hy⟩

/-- Backward direction of the expansion bijection: if `A₁ ⊆ E(J_U)` makes `J_U.restrict A₁`
connected and `A₂ ⊆ E(H[V(H) \ U])` with `U ⊆ V(G.deleteRoot)`, then
`G.rootComp (A₁ ∪ A₂) = (G.inducedWithRoot U).restrict A₁`. -/
private theorem rootComp_union_eq_restrict_inducedWithRoot (G : RootedGraph α β) {U : Set α}
    (hU : U ⊆ V(G.deleteRoot)) {A₁ A₂ : Set β}
    (hA₁ : A₁ ⊆ E(G.inducedWithRoot U))
    (hconn₁ : ((G.inducedWithRoot U).restrict A₁).Connected)
    (hA₂ : A₂ ⊆ E(G.deleteRoot.induce (V(G.deleteRoot) \ U))) :
    G.rootComp (A₁ ∪ A₂) = (G.inducedWithRoot U).restrict A₁ := by
  let J := G.inducedWithRoot U
  let H₀ := J.restrict A₁
  have hUG : U ⊆ V(G.graph) := hU.trans G.deleteRoot_le_graph.vertexSet_mono
  have hJ_le : J ≤ G.graph := G.inducedWithRoot_le_graph hUG
  have hle : H₀ ≤ G.graph.restrict (A₁ ∪ A₂) := by
    refine ⟨?_, fun e x y hxy ↦ ?_⟩
    · rw [Graph.vertexSet_restrict, Graph.vertexSet_restrict]
      exact hJ_le.vertexSet_mono
    · change (J.restrict A₁).IsLink e x y at hxy
      rw [Graph.restrict_isLink] at hxy ⊢
      exact ⟨Or.inl hxy.1, hxy.2.mono hJ_le⟩
  have hcl : H₀ ≤c G.graph.restrict (A₁ ∪ A₂) := by
    refine Graph.IsClosedSubgraph.mk' hle fun e x hinc hxH₀ ↦ ?_
    obtain ⟨y, hxy_res⟩ := hinc
    rw [Graph.restrict_isLink] at hxy_res
    rcases hxy_res with ⟨he₁ | he₂, hxyG⟩
    · obtain ⟨x', y', hxyJ⟩ := J.exists_isLink_of_mem_edgeSet (hA₁ he₁)
      have hxyG' : G.graph.IsLink e x' y' := hxyJ.mono hJ_le
      have hyV : y ∈ V(J) := by
        rcases hxyG.eq_and_eq_or_eq_and_eq hxyG' with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact hxyJ.right_mem
        · exact hxyJ.left_mem
      have hxV : x ∈ V(J) := by rwa [Graph.vertexSet_restrict] at hxH₀
      have hxyJ_xy : J.IsLink e x y :=
        (G.inducedWithRoot_isInducedSubgraph hUG).isLink_of_mem_mem hxyG hxV hyV
      have hxyH₀ : H₀.IsLink e x y := by
        change (J.restrict A₁).IsLink e x y
        rw [Graph.restrict_isLink]
        exact ⟨he₁, hxyJ_xy⟩
      exact hxyH₀.edge_mem
    · obtain ⟨x', y', hxy_del, ⟨-, hx'U⟩, ⟨-, hy'U⟩⟩ := hA₂ he₂
      rcases (G.deleteRoot_isLink e x' y').mp hxy_del with ⟨hxyG', hx'r, hy'r⟩
      rw [Graph.vertexSet_restrict, G.vertexSet_inducedWithRoot] at hxH₀
      rcases hxyG.inc_left.eq_or_eq_of_isLink hxyG' with rfl | rfl
      · rcases mem_insert_iff.mp hxH₀ with hxr | hxU
        · exact (hx'r hxr).elim
        · exact (hx'U hxU).elim
      · rcases mem_insert_iff.mp hxH₀ with hxr | hxU
        · exact (hy'r hxr).elim
        · exact (hy'U hxU).elim
  have hrH₀ : G.root ∈ V(H₀) := by
    rw [Graph.vertexSet_restrict]
    exact G.root_mem_vertexSet_inducedWithRoot U
  exact rootComp_eq_of_isClosedSubgraph' hconn₁ hrH₀ hcl

/-- **Expansion Formula for $T(\Gamma(G); 0, y)$**: For any connected simple finite rooted graph
`G`, evaluating the greedoid Tutte polynomial $T(\Gamma(G); x, y)$ at $x = 0$ yields
$$\sum_{U \in \mathcal{A}(G)} (-1)^{|V(G - r)| - |U|}
  y^{|E((G - r)[V(G - r) \setminus U])|} T(G[\{r\} \cup U]; 1, y).$$ -/
theorem evalXZero_greedoidTuttePoly_eq_sum_rootConnectedFinsets
    (G : RootedGraph α β) [Finite V(G.graph)] [G.graph.Simple]
    (hconn : G.graph.Connected) :
    evalXZero G.greedoidTuttePoly =
      ∑ U ∈ G.rootConnectedFinsets,
        (-1 : Polynomial ℤ) ^ (V(G.deleteRoot).ncard - U.card) *
          Polynomial.X ^ E(G.deleteRoot.induce (V(G.deleteRoot) \ (U : Set α))).ncard *
          evalXOne (graphTuttePoly (G.inducedWithRoot (U : Set α))) := by
  classical
  have huOf_fin : ∀ A : Finset β, (V(G.rootComp (A : Set β)) \ {G.root}).Finite :=
    fun A ↦ (Set.toFinite V(G.deleteRoot)).subset
      (G.isRootConnectedSet_vertexSet_rootComp_sdiff (A : Set β)).subset_deleteRoot
  let uOf : Finset β → Finset α := fun A ↦ (huOf_fin A).toFinset
  have huOf_coe : ∀ A : Finset β, (uOf A : Set α) = V(G.rootComp (A : Set β)) \ {G.root} :=
    fun A ↦ (huOf_fin A).coe_toFinset
  have huOf_mem : ∀ A ∈ G.edgeFinset.powerset, uOf A ∈ G.rootConnectedFinsets := by
    intro A _
    rw [G.mem_rootConnectedFinsets_iff, huOf_coe]
    exact G.isRootConnectedSet_vertexSet_rootComp_sdiff (A : Set β)
  have hfull : G.fullGreedoidRank = V(G.deleteRoot).ncard := by
    rw [G.fullGreedoidRank_eq_ncard_vertexSet_sub_one hconn,
      G.ncard_deleteRoot_eq_ncard_vertexSet_sub_one]
  rw [G.evalXZero_greedoidTuttePoly,
    ← Finset.sum_fiberwise_of_maps_to huOf_mem]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hU_rc : G.IsRootConnectedSet (U : Set α) := (G.mem_rootConnectedFinsets_iff U).mp hU
  have hU_sub : (U : Set α) ⊆ V(G.deleteRoot) := hU_rc.subset_deleteRoot
  have hrU : G.root ∉ (U : Set α) := fun hr ↦ G.root_notMem_vertexSet_deleteRoot (hU_sub hr)
  let J := G.inducedWithRoot (U : Set α)
  let K := G.deleteRoot.induce (V(G.deleteRoot) \ (U : Set α))
  have hEJ_fin : E(J).Finite := Set.toFinite E(J)
  have hEK_fin : E(K).Finite :=
    (Set.toFinite E(G.deleteRoot)).subset (G.deleteRoot.induce_le sdiff_subset).edgeSet_mono
  let S₁ : Finset (Finset β) :=
    Finset.filter (fun A₁ : Finset β ↦
      @Decidable.decide ((J.restrict (A₁ : Set β)).Connected) (Classical.propDecidable _) = true)
      hEJ_fin.toFinset.powerset
  let S₂ : Finset (Finset β) := hEK_fin.toFinset.powerset
  have hJ_le : J ≤ G.graph := G.inducedWithRoot_le_graph hU_rc.subset_vertexSet
  have hK_le : K ≤ G.graph :=
    (G.deleteRoot.induce_le sdiff_subset).trans G.deleteRoot_le_graph
  have hdisj_JK : Disjoint E(J) E(K) := G.disjoint_edgeSet_inducedWithRoot_compl (U : Set α)
  have huOf_eq_iff : ∀ A : Finset β,
      uOf A = U ↔ V(G.rootComp (A : Set β)) = insert G.root (U : Set α) := by
    intro A
    rw [← Finset.coe_inj, huOf_coe]
    constructor
    · intro hEq
      rw [← hEq, insert_sdiff_singleton,
        insert_eq_of_mem (G.root_mem_vertexSet_rootComp (A : Set β))]
    · intro hEq
      rw [hEq, insert_sdiff_self_of_notMem hrU]
  have hbij :
      ∑ A ∈ G.edgeFinset.powerset.filter (fun A ↦ uOf A = U),
          (-1 : Polynomial ℤ) ^ (G.fullGreedoidRank - G.greedoidRank A) *
            (Polynomial.X - 1) ^ (A.card - G.greedoidRank A) =
        ∑ P ∈ S₁ ×ˢ S₂,
          (-1 : Polynomial ℤ) ^ (V(G.deleteRoot).ncard - U.card) *
            ((Polynomial.X - 1 : Polynomial ℤ) ^ (P.1.card - U.card) *
              (Polynomial.X - 1 : Polynomial ℤ) ^ P.2.card) := by
    refine (Finset.sum_bij (fun (P : Finset β × Finset β) _ ↦ P.1 ∪ P.2) ?_ ?_ ?_ ?_).symm
    · rintro ⟨A₁, A₂⟩ hP
      dsimp only
      rcases Finset.mem_product.mp hP with ⟨hA₁_mem, hA₂_mem⟩
      rcases Finset.mem_filter.mp hA₁_mem with ⟨hA₁_pow, hA₁_conn⟩
      rw [decide_eq_true_eq] at hA₁_conn
      have hA₁_sub : (A₁ : Set β) ⊆ E(J) := by
        rw [← hEJ_fin.coe_toFinset]
        exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hA₁_pow)
      have hA₂_sub : (A₂ : Set β) ⊆ E(K) := by
        rw [← hEK_fin.coe_toFinset]
        exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hA₂_mem)
      rw [Finset.mem_filter, Finset.mem_powerset, ← Finset.coe_subset, G.coe_edgeFinset,
        Finset.coe_union, huOf_eq_iff, Finset.coe_union]
      refine ⟨union_subset (hA₁_sub.trans hJ_le.edgeSet_mono)
        (hA₂_sub.trans hK_le.edgeSet_mono), ?_⟩
      have hrc := G.rootComp_union_eq_restrict_inducedWithRoot hU_sub hA₁_sub hA₁_conn hA₂_sub
      rw [hrc, Graph.vertexSet_restrict, G.vertexSet_inducedWithRoot]
    · rintro ⟨A₁, A₂⟩ hP ⟨B₁, B₂⟩ hQ hEq
      dsimp only at hEq
      rcases Finset.mem_product.mp hP with ⟨hA₁_mem, hA₂_mem⟩
      rcases Finset.mem_product.mp hQ with ⟨hB₁_mem, hB₂_mem⟩
      have hA₁_sub : A₁ ⊆ hEJ_fin.toFinset :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hA₁_mem).1
      have hA₂_sub : A₂ ⊆ hEK_fin.toFinset := Finset.mem_powerset.mp hA₂_mem
      have hB₁_sub : B₁ ⊆ hEJ_fin.toFinset :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hB₁_mem).1
      have hB₂_sub : B₂ ⊆ hEK_fin.toFinset := Finset.mem_powerset.mp hB₂_mem
      have hdisj_fin : Disjoint hEJ_fin.toFinset hEK_fin.toFinset := by
        rw [← Finset.disjoint_coe, hEJ_fin.coe_toFinset, hEK_fin.coe_toFinset]
        exact hdisj_JK
      have h₁ : A₁ = B₁ := by
        have hinter := congrArg (fun X ↦ X ∩ hEJ_fin.toFinset) hEq
        simpa only [Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr hA₁_sub, Finset.inter_eq_left.mpr hB₁_sub,
          Finset.disjoint_iff_inter_eq_empty.mp
            (Disjoint.mono_left hA₂_sub hdisj_fin.symm),
          Finset.disjoint_iff_inter_eq_empty.mp
            (Disjoint.mono_left hB₂_sub hdisj_fin.symm),
          Finset.union_empty] using hinter
      have h₂ : A₂ = B₂ := by
        have hinter := congrArg (fun X ↦ X ∩ hEK_fin.toFinset) hEq
        simpa only [Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr hA₂_sub, Finset.inter_eq_left.mpr hB₂_sub,
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hA₁_sub hdisj_fin),
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hB₁_sub hdisj_fin),
          Finset.empty_union] using hinter
      exact Prod.ext h₁ h₂
    · intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hA_pow, hA_u⟩
      have hAE : (A : Set β) ⊆ E(G.graph) := by
        rw [← G.coe_edgeFinset]
        exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hA_pow)
      have hVA : V(G.rootComp (A : Set β)) = insert G.root (U : Set α) :=
        (huOf_eq_iff A).mp hA_u
      obtain ⟨hsplit, hres_eq⟩ := G.split_of_vertexSet_rootComp_eq hU_sub hAE hVA
      let A₁ : Finset β := A ∩ hEJ_fin.toFinset
      let A₂ : Finset β := A ∩ hEK_fin.toFinset
      have hA₁_coe : (A₁ : Set β) = (A : Set β) ∩ E(J) := by
        simp [A₁, hEJ_fin.coe_toFinset]
      have hA₂_coe : (A₂ : Set β) = (A : Set β) ∩ E(K) := by
        simp [A₂, hEK_fin.coe_toFinset]
      refine ⟨(A₁, A₂), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
        rw [decide_eq_true_eq, hA₁_coe, hres_eq]
        exact G.rootComp_connected (A : Set β)
      · exact Finset.mem_powerset.mpr Finset.inter_subset_right
      · dsimp only
        apply Finset.coe_inj.mp
        rw [Finset.coe_union, hA₁_coe, hA₂_coe, ← hsplit]
    · rintro ⟨A₁, A₂⟩ hP
      dsimp only
      rcases Finset.mem_product.mp hP with ⟨hA₁_mem, hA₂_mem⟩
      rcases Finset.mem_filter.mp hA₁_mem with ⟨hA₁_pow, hA₁_conn⟩
      rw [decide_eq_true_eq] at hA₁_conn
      have hA₁_sub : (A₁ : Set β) ⊆ E(J) := by
        rw [← hEJ_fin.coe_toFinset]
        exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hA₁_pow)
      have hA₂_sub : (A₂ : Set β) ⊆ E(K) := by
        rw [← hEK_fin.coe_toFinset]
        exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hA₂_mem)
      have hdisj_A : Disjoint A₁ A₂ := by
        rw [← Finset.disjoint_coe]
        exact Disjoint.mono hA₁_sub hA₂_sub hdisj_JK
      have hrc := G.rootComp_union_eq_restrict_inducedWithRoot hU_sub hA₁_sub hA₁_conn hA₂_sub
      have hrk : G.greedoidRank (A₁ ∪ A₂) = U.card := by
        rw [G.greedoidRank_eq_ncard_vertexSet_rootComp_sub_one, Finset.coe_union, hrc,
          Graph.vertexSet_restrict, G.ncard_vertexSet_inducedWithRoot_coe hU_sub]
        omega
      obtain ⟨T₁, hT₁⟩ := hA₁_conn.exists_isSpanningTree
      have hVT₁ : Finite V(T₁) := by
        rw [hT₁.vertexSet_eq, Graph.vertexSet_restrict]
        infer_instance
      have hT₁_card :=
        @Graph.IsTree.ncard_vertexSet_eq_ncard_edgeSet_add_one _ _ T₁ hVT₁ hT₁.isTree
      rw [hT₁.vertexSet_eq, Graph.vertexSet_restrict,
        G.ncard_vertexSet_inducedWithRoot_coe hU_sub] at hT₁_card
      have hT₁_sub : E(T₁) ⊆ (A₁ : Set β) :=
        hT₁.le.edgeSet_mono.trans (by rw [Graph.edgeSet_restrict]; exact inter_subset_right)
      have hU_le_A₁ : U.card ≤ A₁.card := by
        have hle := Set.ncard_le_ncard hT₁_sub A₁.finite_toSet
        rw [Set.ncard_coe_finset] at hle
        omega
      have hcard_sub :
          (A₁ ∪ A₂).card - U.card = (A₁.card - U.card) + A₂.card := by
        rw [Finset.card_union_of_disjoint hdisj_A]
        omega
      rw [hfull, hrk, hcard_sub, pow_add]
  rw [hbij, Finset.sum_product]
  have hfactor :
      (∑ A₁ ∈ S₁, ∑ A₂ ∈ S₂,
          (-1 : Polynomial ℤ) ^ (V(G.deleteRoot).ncard - U.card) *
            ((Polynomial.X - 1 : Polynomial ℤ) ^ (A₁.card - U.card) *
              (Polynomial.X - 1 : Polynomial ℤ) ^ A₂.card)) =
        (-1 : Polynomial ℤ) ^ (V(G.deleteRoot).ncard - U.card) *
          (∑ A₂ ∈ S₂, (Polynomial.X - 1 : Polynomial ℤ) ^ A₂.card) *
          (∑ A₁ ∈ S₁, (Polynomial.X - 1 : Polynomial ℤ) ^ (A₁.card - U.card)) := by
    have h₁ :
        (∑ A₁ ∈ S₁, ∑ A₂ ∈ S₂,
            (-1 : Polynomial ℤ) ^ (V(G.deleteRoot).ncard - U.card) *
              ((Polynomial.X - 1 : Polynomial ℤ) ^ (A₁.card - U.card) *
                (Polynomial.X - 1 : Polynomial ℤ) ^ A₂.card)) =
          (-1 : Polynomial ℤ) ^ (V(G.deleteRoot).ncard - U.card) *
            ((∑ A₁ ∈ S₁, (Polynomial.X - 1 : Polynomial ℤ) ^ (A₁.card - U.card)) *
              (∑ A₂ ∈ S₂, (Polynomial.X - 1 : Polynomial ℤ) ^ A₂.card)) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A₁ _ ↦ ?_
      rw [Finset.mul_sum]
    rw [h₁]
    ring
  rw [hfactor]
  have hsum₂ :
      (∑ A₂ ∈ S₂, (Polynomial.X - 1 : Polynomial ℤ) ^ A₂.card) =
        Polynomial.X ^ E(K).ncard := by
    have hp := sum_powerset_pow hEK_fin.toFinset (Polynomial.X - 1 : Polynomial ℤ)
    have hcardK : hEK_fin.toFinset.card = E(K).ncard :=
      (Set.ncard_eq_toFinset_card E(K) hEK_fin).symm
    have hX : (1 : Polynomial ℤ) + (Polynomial.X - 1) = Polynomial.X := by ring
    simpa only [S₂, hX, hcardK] using hp
  have hsum₁ :
      (∑ A₁ ∈ S₁, (Polynomial.X - 1 : Polynomial ℤ) ^ (A₁.card - U.card)) =
        evalXOne (graphTuttePoly J) := by
    rw [evalXOne_graphTuttePoly_eq_finset_sum_connected J hEJ_fin hU_rc.connected]
    refine Finset.sum_congr rfl fun A₁ _ ↦ ?_
    rw [Set.ncard_coe_finset, G.ncard_vertexSet_inducedWithRoot_coe hU_sub]
    rfl
  rw [hsum₂, hsum₁]

end ExpansionFormula

end RootedGraph

end Papers.arxiv_2608_20843
