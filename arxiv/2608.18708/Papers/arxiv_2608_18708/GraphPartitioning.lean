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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Papers.arxiv_2608_18708.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest


/-!
# Graph Partitioning, Block-Cut Trees, and Path Localization within Blocks

This module develops the graph-partitioning bridges and block-localization theorem
(`prop:partitions-paths`) of Section 4.1 of the paper (see
`Papers.arxiv_2608_18708.BlockCutPaths` for block-cut tree path localization):

1. **Undirected partitioning notions and canonical bridges**: `underlyingSimpleGraph`,
   `IsConnectedComponent`, `IsArticulationNode`, `IsBridgeEdge`, `IsTwoConnected`,
   `IsTrivialBlock`, `IsNontrivialBlock`, and `BlockCutTree`, together with equivalences connecting
   them to Mathlib and `TauCeti` graph-connectivity predicates and component-count criteria.
2. **Block-localization of directed paths (`prop:partitions-paths`)**: lifting simple directed
   paths to simple undirected paths, showing that any dipath with endpoints in a block `B` that
   leaves `B` contains a directed cycle through a cut vertex of `B`, and deducing
   `partitions_paths_exists`, `partitions_paths_isPath`, `partitions_paths_of_isAcyclic`, and
   `partitions_paths_arc_mem_of_isAcyclic`.

## Main declarations

- `Papers.arxiv_2608_18708.underlyingSimpleGraph`,
  `Papers.arxiv_2608_18708.IsConnectedComponent`,
  `Papers.arxiv_2608_18708.isConnectedComponent_iff_eq_supp`,
  `Papers.arxiv_2608_18708.IsArticulationNode`,
  `Papers.arxiv_2608_18708.isArticulationNode_iff_card_connectedComponent_lt`,
  `Papers.arxiv_2608_18708.IsBridgeEdge`,
  `Papers.arxiv_2608_18708.isBridgeEdge_iff_card_connectedComponent_lt`,
  `Papers.arxiv_2608_18708.IsTwoConnected`,
  `Papers.arxiv_2608_18708.isTwoConnected_iff_isVertexConnected_two`,
  `Papers.arxiv_2608_18708.IsTrivialBlock`, `Papers.arxiv_2608_18708.IsNontrivialBlock`,
  `Papers.arxiv_2608_18708.BlockCutTree`.
- `Papers.arxiv_2608_18708.arrowWalkToSimpleGraphWalk`,
  `Papers.arxiv_2608_18708.exists_isCycle_of_notMem_isBlock`,
  `Papers.arxiv_2608_18708.partitions_paths_isPath`,
  `Papers.arxiv_2608_18708.partitions_paths_exists`,
  `Papers.arxiv_2608_18708.partitions_paths_of_isAcyclic`,
  `Papers.arxiv_2608_18708.partitions_paths_arc_mem_of_isAcyclic`.

## Source correspondence

Corresponds to `arXiv:2608.18708`:
- `tightening.tex`: `\label{def:connected-component}`, and `\label{prop:partitions-paths}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_18708

open Relation Set TauCeti

section GraphPartitioningDefs
variable {V : Type*}

/-- The underlying simple undirected graph `\underline{G}` of a digraph `G` obtained by
forgetting arc orientations and suppressing parallel/loop edges (`tightening.tex:21-24`). -/
abbrev underlyingSimpleGraph (G : Digraph V) : SimpleGraph V := G.toSimpleGraphInclusive

/-- Definitional unfolding of `underlyingSimpleGraph`. -/
lemma underlyingSimpleGraph_def (G : Digraph V) :
    underlyingSimpleGraph G = G.toSimpleGraphInclusive := rfl

/-- Adjacency characterization of `underlyingSimpleGraph G`. -/
theorem underlyingSimpleGraph_adj (G : Digraph V) (u v : V) :
    (underlyingSimpleGraph G).Adj u v ↔ u ≠ v ∧ (G.Adj u v ∨ G.Adj v u) := by
  rw [underlyingSimpleGraph_def, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

/-- A distinct-endpoint digraph arc `(u, v)` projects to an undirected edge of
`G.toSimpleGraphInclusive`. -/
theorem toSimpleGraphInclusive_adj_of_adj {G : Digraph V} {u v : V} (h : G.Adj u v) (hne : u ≠ v) :
    G.toSimpleGraphInclusive.Adj u v :=
  (underlyingSimpleGraph_adj G u v).mpr ⟨hne, Or.inl h⟩

/-- Directed reachability in `G` implies undirected reachability in `underlyingSimpleGraph G`. -/
theorem reachable_underlyingSimpleGraph_of_reflTransGen {G : Digraph V} {u v : V}
    (h : ReflTransGen G.Adj u v) : (underlyingSimpleGraph G).Reachable u v := by
  induction h with
  | refl => exact SimpleGraph.Reachable.rfl
  | @tail b c _ hbc ih =>
    by_cases hne : b = c
    · exact hne ▸ ih
    · exact ih.trans (toSimpleGraphInclusive_adj_of_adj hbc hne).reachable

/-- A connected component of a simple graph `G` as a maximal nonempty subset of pairwise
reachable vertices (`def:connected-component`). -/
def IsConnectedComponent (G : SimpleGraph V) (C : Set V) : Prop :=
  Maximal (fun S : Set V ↦ S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, G.Reachable u v) C

/-- Definitional unfolding of `IsConnectedComponent`. -/
lemma isConnectedComponent_def (G : SimpleGraph V) (C : Set V) :
    IsConnectedComponent G C =
      Maximal (fun S : Set V ↦ S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, G.Reachable u v) C := by
  rw [IsConnectedComponent]

/-- Maximal-subset characterization of `IsConnectedComponent`. -/
@[simp, grind =] lemma isConnectedComponent_iff {G : SimpleGraph V} {C : Set V} :
    IsConnectedComponent G C ↔
      C.Nonempty ∧ (∀ u ∈ C, ∀ v ∈ C, G.Reachable u v) ∧
        ∀ ⦃S : Set V⦄, S.Nonempty → (∀ u ∈ S, ∀ v ∈ S, G.Reachable u v) → C ⊆ S → C = S := by
  rw [isConnectedComponent_def, maximal_subset_iff]
  constructor
  · rintro ⟨⟨hne, hconn⟩, hmax⟩
    exact ⟨hne, hconn, fun _ hSne hSconn hCS ↦ hmax ⟨hSne, hSconn⟩ hCS⟩
  · rintro ⟨hne, hconn, hmax⟩
    exact ⟨⟨hne, hconn⟩, fun _ ⟨hSne, hSconn⟩ hCS ↦ hmax hSne hSconn hCS⟩

/-- Equivalence between `IsConnectedComponent G C` and supports of `G.ConnectedComponent`. -/
theorem isConnectedComponent_iff_eq_supp {G : SimpleGraph V} {C : Set V} :
    IsConnectedComponent G C ↔ ∃ c : G.ConnectedComponent, c.supp = C := by
  rw [isConnectedComponent_iff]
  constructor
  · rintro ⟨⟨u, hu⟩, hconn, hmax⟩
    refine ⟨G.connectedComponentMk u, (hmax ?_ ?_ fun v hv ↦ ?_).symm⟩
    · exact (G.connectedComponentMk u).nonempty_supp
    · exact fun a ha b hb ↦ (G.connectedComponentMk u).reachable_of_mem_supp ha hb
    · rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact hconn v hv u hu
  · rintro ⟨c, rfl⟩
    refine ⟨c.nonempty_supp, fun u hu v hv ↦ c.reachable_of_mem_supp hu hv, ?_⟩
    intro S ⟨u, huS⟩ hSconn hsub
    apply Set.Subset.antisymm hsub
    intro v hvS
    obtain ⟨w, hwC⟩ := c.nonempty_supp
    have hwu : G.Reachable w u := hSconn w (hsub hwC) u huS
    have huv : G.Reachable u v := hSconn u huS v hvS
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hwC ⊢
    exact (SimpleGraph.ConnectedComponent.sound (hwu.trans huv).symm).trans hwC

/-- The support of any `G.ConnectedComponent` satisfies `IsConnectedComponent`. -/
theorem isConnectedComponent_supp (G : SimpleGraph V) (c : G.ConnectedComponent) :
    IsConnectedComponent G c.supp :=
  isConnectedComponent_iff_eq_supp.mpr ⟨c, rfl⟩

/-- The connected component containing vertex `v` satisfies `IsConnectedComponent`. -/
theorem isConnectedComponent_connectedComponentMk (G : SimpleGraph V) (v : V) :
    IsConnectedComponent G (G.connectedComponentMk v).supp :=
  isConnectedComponent_supp G (G.connectedComponentMk v)

/-- Equivalence with Mathlib's `Maximal (fun S ↦ (G.induce S).Connected) C`. -/
theorem isConnectedComponent_iff_maximal_connected_induce {G : SimpleGraph V} {C : Set V} :
    IsConnectedComponent G C ↔ Maximal (fun S : Set V ↦ (G.induce S).Connected) C := by
  rw [isConnectedComponent_iff_eq_supp, SimpleGraph.ConnectedComponent.maximal_connected_induce_iff]

/-- An articulation node (cut node) of `G` (`def:articulation-node`). -/
def IsArticulationNode (G : SimpleGraph V) (v : V) : Prop := G.IsCutVertex v

/-- Definitional unfolding of `IsArticulationNode`. -/
lemma isArticulationNode_def (G : SimpleGraph V) (v : V) :
    IsArticulationNode G v = G.IsCutVertex v := by
  rw [IsArticulationNode]

/-- Equivalence characterization of `IsArticulationNode`. -/
@[simp, grind =] lemma isArticulationNode_iff {G : SimpleGraph V} {v : V} :
    IsArticulationNode G v ↔ G.IsCutVertex v := by
  rw [isArticulationNode_def]

/-- Vertex-deletion separation characterization of `IsArticulationNode`. -/
theorem isArticulationNode_iff_exists_not_reachable_induce_compl {G : SimpleGraph V} {v : V} :
    IsArticulationNode G v ↔
      ∃ (u w : V) (hu : u ≠ v) (hw : w ≠ v),
        G.Reachable u w ∧ ¬(G.induce {v}ᶜ).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
  rw [isArticulationNode_iff, SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  constructor
  · rintro ⟨u, w, hu, hw, hreach, hall⟩
    refine ⟨u, w, hu, hw, hreach, fun hdel ↦ ?_⟩
    rw [SimpleGraph.reachable_induce_iff] at hdel
    obtain ⟨p, hp⟩ := hdel
    exact hp v (hall p) rfl
  · rintro ⟨u, w, hu, hw, hreach, hnot⟩
    refine ⟨u, w, hu, hw, hreach, fun p ↦ ?_⟩
    by_contra hv
    apply hnot
    rw [SimpleGraph.reachable_induce_iff]
    exact ⟨p, fun x hx hxv ↦ hv (hxv ▸ hx)⟩

private def deleteVertsSingletonIsoInduceCompl (G : SimpleGraph V) (v : V) :
    ((Graph.ofSimpleGraph G).deleteVerts {v}).toSimpleGraph ≃g G.induce {v}ᶜ where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1, by simpa [Graph.vertexSet_deleteVerts] using x.2⟩
      invFun := fun x ↦ ⟨x.1, by
        rw [Graph.vertexSet_deleteVerts, Graph.vertexSet_ofSimpleGraph]
        exact ⟨Set.mem_univ _, x.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {x y} := by
    have hx : (x : V) ∉ ({v} : Set V) := by simpa [Graph.vertexSet_deleteVerts] using x.2
    have hy : (y : V) ∉ ({v} : Set V) := by simpa [Graph.vertexSet_deleteVerts] using y.2
    rw [SimpleGraph.induce_adj, Graph.toSimpleGraph_adj]
    simp only [Equiv.coe_fn_mk, Graph.Adj, Graph.deleteVerts_isLink,
      Graph.ofSimpleGraph_isLink, Set.mem_singleton_iff]
    constructor
    · intro hadj
      exact ⟨fun h ↦ hadj.ne (congrArg Subtype.val h), s(x.1, y.1),
        ⟨rfl, G.mem_edgeSet.mpr hadj⟩, hx, hy⟩
    · rintro ⟨-, b, ⟨rfl, hb⟩, -, -⟩
      exact G.mem_edgeSet.mp hb

/-- In a finite graph, `v` is an articulation node if and only if removing `v` strictly increases
the number of connected components (`def:articulation-node`). -/
theorem isArticulationNode_iff_card_connectedComponent_lt [Finite V] {G : SimpleGraph V} {v : V} :
    IsArticulationNode G v ↔
      Nat.card G.ConnectedComponent < Nat.card (G.induce {v}ᶜ).ConnectedComponent := by
  rw [isArticulationNode_iff, SimpleGraph.isCutVertex_def,
    Graph.isCutVertex_iff_componentCount_lt_componentCount_deleteVerts,
    Graph.componentCount_ofSimpleGraph, Graph.componentCount_eq_natCard_toSimpleGraph,
    Nat.card_congr (deleteVertsSingletonIsoInduceCompl G v).connectedComponentEquiv]

/-- A bridge edge (cut edge) of `G` (`def:bridge`). -/
def IsBridgeEdge (G : SimpleGraph V) (e : Sym2 V) : Prop := G.IsBridge e

/-- Definitional unfolding of `IsBridgeEdge`. -/
lemma isBridgeEdge_def (G : SimpleGraph V) (e : Sym2 V) : IsBridgeEdge G e = G.IsBridge e := by
  rw [IsBridgeEdge]

/-- Equivalence characterization of `IsBridgeEdge`. -/
@[simp, grind =] lemma isBridgeEdge_iff {G : SimpleGraph V} {e : Sym2 V} :
    IsBridgeEdge G e ↔ G.IsBridge e := by
  rw [isBridgeEdge_def]

/-- In a finite graph, an edge `e ∈ G.edgeSet` is a bridge if and only if deleting `e` strictly
increases the number of connected components (`def:bridge`). -/
theorem isBridgeEdge_iff_card_connectedComponent_lt [Finite V] {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    IsBridgeEdge G e ↔
      Nat.card G.ConnectedComponent < Nat.card (G.deleteEdges {e}).ConnectedComponent := by
  cases e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := (G.mem_edgeSet).mp he
  let f : (G.deleteEdges {s(u, v)}).ConnectedComponent → G.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (G.deleteEdges_le {s(u, v)}))
  have hsurj : Function.Surjective f :=
    SimpleGraph.ConnectedComponent.surjective_map_ofLE (G.deleteEdges_le {s(u, v)})
  rw [isBridgeEdge_iff]
  constructor
  · intro hb
    have hninj : ¬Function.Injective f := by
      intro hinj
      have hmk :
          f ((G.deleteEdges {s(u, v)}).connectedComponentMk u) =
            f ((G.deleteEdges {s(u, v)}).connectedComponentMk v) := by
        simp only [f, SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.Hom.ofLE_apply,
          SimpleGraph.ConnectedComponent.eq]
        exact huv.reachable
      have hreach : (G.deleteEdges {s(u, v)}).Reachable u v :=
        SimpleGraph.ConnectedComponent.exact (hinj hmk)
      exact SimpleGraph.isBridge_iff.mp hb hreach
    have hle : Nat.card G.ConnectedComponent ≤
        Nat.card (G.deleteEdges {s(u, v)}).ConnectedComponent :=
      Nat.card_le_card_of_surjective f hsurj
    refine lt_of_le_of_ne hle fun hcard ↦ hninj ?_
    exact ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard.symm⟩).1
  · intro hlt
    have hninj : ¬Function.Injective f := fun hinj ↦
      hlt.not_ge (Nat.card_le_card_of_injective f hinj)
    obtain ⟨c₁, c₂, hfc, hne⟩ := Function.not_injective_iff.mp hninj
    induction c₁ using SimpleGraph.ConnectedComponent.ind with | _ x =>
    induction c₂ using SimpleGraph.ConnectedComponent.ind with | _ y =>
    have hxy : G.Reachable x y := by
      simpa only [f, SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.Hom.ofLE_apply,
        SimpleGraph.ConnectedComponent.eq] using hfc
    have hnxy : ¬(G.deleteEdges {s(u, v)}).Reachable x y := fun h ↦
      hne (SimpleGraph.ConnectedComponent.sound h)
    by_contra hnb
    exact hnxy (hxy.reachable_deleteEdges_of_not_isBridge hnb)

/-- The endpoints of a bridge edge form a block of `G`. -/
theorem IsBridgeEdge.isBlock_pair {G : SimpleGraph V} {u v : V} (hb : IsBridgeEdge G s(u, v))
    (h : G.Adj u v) : G.IsBlock {u, v} :=
  (isBridgeEdge_iff.mp hb).isBlock_pair h

/-- A finite simple graph is `2`-connected if it is connected, has at least three vertices, and
contains no articulation node (`def:2-connected`). -/
def IsTwoConnected [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ 3 ≤ Fintype.card V ∧ ∀ v, ¬G.IsCutVertex v

/-- Definitional unfolding of `IsTwoConnected`. -/
lemma isTwoConnected_def [Fintype V] (G : SimpleGraph V) :
    IsTwoConnected G = (G.Connected ∧ 3 ≤ Fintype.card V ∧ ∀ v, ¬G.IsCutVertex v) := by
  rw [IsTwoConnected]

/-- Equivalence characterization of `IsTwoConnected`. -/
@[simp, grind =] lemma isTwoConnected_iff [Fintype V] {G : SimpleGraph V} :
    IsTwoConnected G ↔ G.Connected ∧ 3 ≤ Fintype.card V ∧ ∀ v, ¬G.IsCutVertex v := by
  rw [isTwoConnected_def]

/-- `IsTwoConnected` coincides with `G.IsVertexConnected 2` on a finite vertex type. -/
theorem isTwoConnected_iff_isVertexConnected_two [Fintype V] {G : SimpleGraph V} :
    IsTwoConnected G ↔ G.IsVertexConnected 2 := by
  rw [isTwoConnected_iff, SimpleGraph.isVertexConnected_two_iff, ENat.card_eq_coe_fintype_card]
  have hcast : (3 : ℕ∞) ≤ (Fintype.card V : ℕ∞) ↔ 3 ≤ Fintype.card V := Nat.cast_le
  tauto

/-- A `2`-connected graph in the sense of `def:2-connected` is `2`-vertex-connected. -/
theorem IsTwoConnected.isVertexConnected_two [Fintype V] {G : SimpleGraph V}
    (h : IsTwoConnected G) : G.IsVertexConnected 2 :=
  isTwoConnected_iff_isVertexConnected_two.mp h

private def induceUnivIso (G : SimpleGraph V) : G.induce (Set.univ : Set V) ≃g G where
  toEquiv := Equiv.Set.univ V
  map_rel_iff' := .rfl

private theorem induce_univ_isCutVertex_iff (G : SimpleGraph V) (v : (Set.univ : Set V)) :
    (G.induce Set.univ).IsCutVertex v ↔ G.IsCutVertex v.1 := by
  let e := induceUnivIso G
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support,
    SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  constructor
  · rintro ⟨a, b, ha, hb, hreach, hall⟩
    refine ⟨a.1, b.1, fun h ↦ ha (Subtype.ext h), fun h ↦ hb (Subtype.ext h),
      hreach.map e.toHom, fun p ↦ ?_⟩
    have hmem : v ∈ (p.map e.symm.toHom).support := hall (p.map e.symm.toHom)
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
    obtain ⟨x, hx, hxv⟩ := hmem
    exact (congrArg Subtype.val hxv : x = v.1) ▸ hx
  · rintro ⟨a, b, ha, hb, hreach, hall⟩
    refine ⟨⟨a, Set.mem_univ a⟩, ⟨b, Set.mem_univ b⟩, fun h ↦ ha (congrArg Subtype.val h),
      fun h ↦ hb (congrArg Subtype.val h), hreach.map e.symm.toHom, fun p ↦ ?_⟩
    have hmem : v.1 ∈ (p.map e.toHom).support := hall (p.map e.toHom)
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
    obtain ⟨x, hx, hxv⟩ := hmem
    exact (Subtype.ext hxv : x = v) ▸ hx

/-- The entire vertex set is a block of `G` if and only if `G` is connected and has no cut
vertex (`tightening.tex:66-67`). -/
theorem isBlock_univ_iff {G : SimpleGraph V} :
    G.IsBlock Set.univ ↔ G.Connected ∧ ∀ v, ¬G.IsCutVertex v := by
  let e := induceUnivIso G
  rw [SimpleGraph.isBlock_iff]
  constructor
  · rintro ⟨hconn, hcut, -⟩
    exact ⟨e.connected_iff.mp hconn, fun v ↦ by
      simpa only [induce_univ_isCutVertex_iff] using hcut ⟨v, Set.mem_univ v⟩⟩
  · rintro ⟨hconn, hcut⟩
    refine ⟨e.connected_iff.mpr hconn, fun v ↦ ?_, fun C _ _ hsub ↦ ?_⟩
    · rw [induce_univ_isCutVertex_iff]; exact hcut v.1
    · exact (Set.univ_subset_iff.mp hsub).symm

/-- If `G` is connected and has no cut vertex, then `Set.univ` is a block of `G`. -/
theorem isBlock_univ_of_connected_no_cut {G : SimpleGraph V} (hconn : G.Connected)
    (hcut : ∀ v, ¬G.IsCutVertex v) : G.IsBlock Set.univ :=
  isBlock_univ_iff.mpr ⟨hconn, hcut⟩

/-- Characterization of `IsTwoConnected` via `G.IsBlock Set.univ` and `3 ≤ Fintype.card V`. -/
theorem isTwoConnected_iff_isBlock_univ [Fintype V] {G : SimpleGraph V} :
    IsTwoConnected G ↔ G.IsBlock Set.univ ∧ 3 ≤ Fintype.card V := by
  rw [isTwoConnected_iff, isBlock_univ_iff]
  tauto

/-- A trivial block (bridge block) has exactly two vertices (`def:block`). -/
def IsTrivialBlock (G : SimpleGraph V) (B : Set V) : Prop := G.IsBlock B ∧ B.encard = 2

/-- Definitional unfolding of `IsTrivialBlock`. -/
lemma isTrivialBlock_def (G : SimpleGraph V) (B : Set V) :
    IsTrivialBlock G B = (G.IsBlock B ∧ B.encard = 2) := by
  rw [IsTrivialBlock]

/-- Equivalence characterization of `IsTrivialBlock`. -/
@[simp, grind =] lemma isTrivialBlock_iff {G : SimpleGraph V} {B : Set V} :
    IsTrivialBlock G B ↔ G.IsBlock B ∧ B.encard = 2 := by
  rw [isTrivialBlock_def]

/-- A nontrivial block has at least three vertices (`def:block`). -/
def IsNontrivialBlock (G : SimpleGraph V) (B : Set V) : Prop := G.IsBlock B ∧ 3 ≤ B.encard

/-- Definitional unfolding of `IsNontrivialBlock`. -/
lemma isNontrivialBlock_def (G : SimpleGraph V) (B : Set V) :
    IsNontrivialBlock G B = (G.IsBlock B ∧ 3 ≤ B.encard) := by
  rw [IsNontrivialBlock]

/-- Equivalence characterization of `IsNontrivialBlock`. -/
@[simp, grind =] lemma isNontrivialBlock_iff {G : SimpleGraph V} {B : Set V} :
    IsNontrivialBlock G B ↔ G.IsBlock B ∧ 3 ≤ B.encard := by
  rw [isNontrivialBlock_def]

/-- Trivial blocks are precisely the two-element vertex sets of bridge edges (`def:block`). -/
theorem isTrivialBlock_iff_exists_isBridge {G : SimpleGraph V} {B : Set V} :
    IsTrivialBlock G B ↔ ∃ u v, G.Adj u v ∧ G.IsBridge s(u, v) ∧ B = {u, v} := by
  rw [isTrivialBlock_iff]
  constructor
  · rintro ⟨hB, hcard⟩
    obtain ⟨u, v, huv, rfl⟩ := Set.encard_eq_two.mp hcard
    obtain ⟨w, hwB, huw⟩ := hB.exists_adj_of_mem_of_ne (by simp) (by simp) huv
    have hwv : w = v := by
      rcases Set.mem_insert_iff.mp hwB with rfl | hw
      · exact False.elim (G.loopless.irrefl _ huw)
      · exact Set.mem_singleton_iff.mp hw
    subst hwv
    refine ⟨u, w, huw, ?_, rfl⟩
    by_contra hnb
    obtain ⟨x, c, hc, hce⟩ :=
      SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.mp
        ⟨huw, SimpleGraph.isBridge_iff.not_left.mp hnb⟩
    have hvc : (c.toSubgraph.coe).IsVertexConnected 2 := hc.isVertexConnected_two_toSubgraph
    have hle : c.toSubgraph.coe ≤ G.induce c.toSubgraph.verts :=
      fun a b hab ↦ SimpleGraph.induce_adj.mpr (c.toSubgraph.adj_sub hab)
    have hvc_ind : (G.induce c.toSubgraph.verts).IsVertexConnected 2 := hvc.mono hle
    rw [SimpleGraph.isVertexConnected_two_iff, ENat.card_coe_set_eq] at hvc_ind
    have hsub : ({u, w} : Set V) ⊆ c.toSubgraph.verts := by
      intro z hz
      rw [SimpleGraph.Walk.mem_verts_toSubgraph]
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact c.fst_mem_support_of_mem_edges hce
      · rw [Set.mem_singleton_iff.mp hz]
        exact c.snd_mem_support_of_mem_edges hce
    have heq := hB.eq_of_subset hvc_ind.2.1 hvc_ind.2.2 hsub
    rw [← heq, hcard] at hvc_ind
    exact absurd hvc_ind.1 (by decide)
  · rintro ⟨u, v, hadj, hb, rfl⟩
    exact ⟨hb.isBlock_pair hadj, Set.encard_pair hadj.ne⟩

/-- Nontrivial blocks are the maximal `2`-vertex-connected induced subgraphs. -/
theorem isNontrivialBlock_iff_maximal_isVertexConnected_two {G : SimpleGraph V} {B : Set V} :
    IsNontrivialBlock G B ↔ Maximal (fun C ↦ (G.induce C).IsVertexConnected 2) B := by
  rw [isNontrivialBlock_iff,
    SimpleGraph.isBlock_and_three_le_encard_iff_maximal_isVertexConnected_two]

/-- Any finite nontrivial block induces a `2`-connected graph (`def:block`). -/
theorem IsNontrivialBlock.isTwoConnected {G : SimpleGraph V} {B : Set V} [Fintype B]
    (hB : IsNontrivialBlock G B) : IsTwoConnected (G.induce B) :=
  isTwoConnected_iff_isVertexConnected_two.mpr (hB.1.isVertexConnected_two hB.2)

/-- Every edge of a finite simple graph lies in a unique block (`tightening.tex:67-68`). -/
theorem existsUnique_isBlock_of_adj [Finite V] {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    ∃! B, G.IsBlock B ∧ {u, v} ⊆ B :=
  h.existsUnique_isBlock_superset_pair

/-- Two distinct blocks meet in at most one vertex (`tightening.tex:68`). -/
theorem isBlock_inter_subsingleton {G : SimpleGraph V} {B C : Set V} (hB : G.IsBlock B)
    (hC : G.IsBlock C) (hBC : B ≠ C) : (B ∩ C).Subsingleton :=
  hB.inter_subsingleton hC hBC

/-- A vertex shared by two distinct blocks is an articulation node (`tightening.tex:68-69`). -/
theorem isArticulationNode_of_mem_inter_blocks {G : SimpleGraph V} {B C : Set V} {v : V}
    (hB : G.IsBlock B) (hC : G.IsBlock C) (hBC : B ≠ C) (hvB : v ∈ B) (hvC : v ∈ C) :
    IsArticulationNode G v :=
  isArticulationNode_iff.mpr (hB.isCutVertex_of_ne hC hBC hvB hvC)

/-- In a finite graph, `v` is an articulation node if and only if it belongs to two distinct
blocks. -/
theorem isArticulationNode_iff_exists_isBlock_ne [Finite V] {G : SimpleGraph V} {v : V} :
    IsArticulationNode G v ↔ ∃ B C, G.IsBlock B ∧ G.IsBlock C ∧ B ≠ C ∧ v ∈ B ∧ v ∈ C := by
  rw [isArticulationNode_iff, SimpleGraph.isCutVertex_iff_exists_isBlock_ne]

/-- The block-cut graph (forest) of `G`, whose vertices are the blocks and articulation nodes of
`G` (`def:block-cut-tree`). -/
abbrev BlockCutTree (G : SimpleGraph V) : SimpleGraph G.BlockCutVertex := G.blockCutGraph

/-- Definitional unfolding of `BlockCutTree`. -/
lemma blockCutTree_def (G : SimpleGraph V) : BlockCutTree G = G.blockCutGraph := rfl

/-- Adjacency between a block and a cut vertex in `BlockCutTree G` (`def:block-cut-tree`). -/
lemma blockCutTree_adj_block_cutVertex (G : SimpleGraph V) (B : G.BlockVertex) (v : G.CutVertex) :
    (BlockCutTree G).Adj (.inl B) (.inr v) ↔ (v : V) ∈ (B : Set V) :=
  G.blockCutGraph_adj_block_cutVertex B v

/-- Adjacency between a cut vertex and a block in `BlockCutTree G` (`def:block-cut-tree`). -/
lemma blockCutTree_adj_cutVertex_block (G : SimpleGraph V) (v : G.CutVertex) (B : G.BlockVertex) :
    (BlockCutTree G).Adj (.inr v) (.inl B) ↔ (v : V) ∈ (B : Set V) :=
  G.blockCutGraph_adj_cutVertex_block v B

/-- The block-cut incidence graph is acyclic for any simple graph. -/
theorem blockCutTree_isAcyclic (G : SimpleGraph V) : (BlockCutTree G).IsAcyclic :=
  G.blockCutGraph_isAcyclic

/-- The block-cut incidence graph of a finite simple graph is a tree if and only if `G` is
connected (`def:block-cut-tree`). -/
theorem blockCutTree_isTree_iff [Finite V] (G : SimpleGraph V) :
    (BlockCutTree G).IsTree ↔ G.Connected :=
  G.blockCutGraph_isTree_iff

end GraphPartitioningDefs

section PartitionsPaths
variable {V : Type*}

/-- Lift a simple directed walk `p : ArrowWalk G.AdjHom u v` (`p.IsPath`) to an undirected walk in
`G.toSimpleGraphInclusive`. -/
def arrowWalkToSimpleGraphWalk {G : Digraph V} {u : V} :
    ∀ {v : V} (p : ArrowWalk G.AdjHom u v), p.IsPath → G.toSimpleGraphInclusive.Walk u v
  | _, @Quiver.Path.nil _ .(_) _, _ => SimpleGraph.Walk.nil
  | _, @Quiver.Path.cons _ .(_) _ y z q e, hp =>
    let q' : ArrowWalk G.AdjHom u y := q
    let e' : G.AdjHom y z := e
    have hp' : (q'.cons e').IsPath := hp
    have hq : q'.IsPath := hp'.of_cons
    have hzq : z ∉ q'.vertices := hp'.target_notMem_vertices_of_cons
    have hyz : y ≠ z := fun hyz ↦ hzq (hyz ▸ @Quiver.Path.end_mem_vertices V ⟨G.AdjHom⟩ u y q')
    (arrowWalkToSimpleGraphWalk q' hq).concat (toSimpleGraphInclusive_adj_of_adj e'.down hyz)

/-- The undirected support of `arrowWalkToSimpleGraphWalk p hp` equals `p.vertices`. -/
theorem support_arrowWalkToSimpleGraphWalk {G : Digraph V} {u v : V}
    (p : ArrowWalk G.AdjHom u v) (hp : p.IsPath) :
    (arrowWalkToSimpleGraphWalk p hp).support = p.vertices := by
  induction p with
  | nil => rfl
  | @cons y z q e ih =>
    change ArrowWalk G.AdjHom u y at q
    change G.AdjHom y z at e
    have hp' : (q.cons e).IsPath := hp
    rw [arrowWalkToSimpleGraphWalk, SimpleGraph.Walk.support_concat, ih hp'.of_cons,
      ArrowWalk.vertices_cons, List.concat_eq_append]

/-- The undirected walk `arrowWalkToSimpleGraphWalk p hp` is a simple undirected path. -/
theorem isPath_arrowWalkToSimpleGraphWalk {G : Digraph V} {u v : V}
    (p : ArrowWalk G.AdjHom u v) (hp : p.IsPath) :
    (arrowWalkToSimpleGraphWalk p hp).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, support_arrowWalkToSimpleGraphWalk]
  exact (ArrowWalk.isPath_def p).mp hp

private theorem exists_first_arrow_of_length_pos {Q : V → V → Type*} {s t : V}
    (p : ArrowWalk Q s t) (hp : 0 < p.length) :
    ∃ (w : V) (e : Q s w), ⟨s, w, e⟩ ∈ p.arrows := by
  induction p with
  | nil => simp at hp
  | @cons y z q e ih =>
    change ArrowWalk Q s y at q
    change Q y z at e
    rcases Nat.eq_zero_or_pos q.length with hq | hq
    · obtain rfl : s = y := @Quiver.Path.eq_of_length_zero V ⟨Q⟩ s y q hq
      exact ⟨z, e, by simp [ArrowWalk.arrows_cons]⟩
    · obtain ⟨w, e', hw⟩ := ih hq
      exact ⟨w, e', by simp [ArrowWalk.arrows_cons, hw]⟩

private theorem exists_arrow_out_of_mem_arrows_of_isCycle {Q : V → V → Type*} {v x y : V}
    {c : ArrowWalk Q v v} (hc : c.IsCycle) {e : Q x y} (he : ⟨x, y, e⟩ ∈ c.arrows) :
    ∃ (z : V) (e' : Q y z), ⟨y, z, e'⟩ ∈ c.arrows := by
  obtain ⟨c₁, c₂, rfl⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
  rcases Nat.eq_zero_or_pos c₂.length with h2 | h2
  · obtain rfl : y = v := @Quiver.Path.eq_of_length_zero V ⟨Q⟩ y v c₂ h2
    exact exists_first_arrow_of_length_pos _ ((ArrowWalk.isCycle_def _).mp hc).1
  · obtain ⟨z, e', hz⟩ := exists_first_arrow_of_length_pos c₂ h2
    refine ⟨z, e', ?_⟩
    simp [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, hz]

/-- No simple directed path can contain all arrows of a directed cycle. -/
theorem not_isPath_of_isCycle_arrows_subset {Q : V → V → Type*} {s t v : V}
    {p : ArrowWalk Q s t} {c : ArrowWalk Q v v} (hc : c.IsCycle)
    (hsub : c.arrows ⊆ p.arrows) : ¬p.IsPath := by
  induction p with
  | nil =>
    intro _
    exact hc.arrows_ne_nil (List.subset_nil.mp (by simpa [ArrowWalk.arrows_nil] using hsub))
  | @cons z t' q e ih =>
    change ArrowWalk Q s z at q
    change Q z t' at e
    intro hp
    have hp' : (q.cons e).IsPath := hp
    rw [ArrowWalk.arrows_cons] at hsub
    by_cases he : ⟨z, t', e⟩ ∈ c.arrows
    · obtain ⟨w, e', hw⟩ := exists_arrow_out_of_mem_arrows_of_isCycle hc he
      have hmem := hsub hw
      rw [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | hmem
      · exact hp'.target_notMem_vertices_of_cons
          (ArrowWalk.source_mem_vertices_of_mem_arrows q hmem)
      · obtain rfl : t' = z := (Sigma.mk.inj_iff.1 hmem).1
        exact hp'.target_notMem_vertices_of_cons (@Quiver.Path.end_mem_vertices V ⟨Q⟩ s t' q)
    · refine ih (fun a ha ↦ ?_) hp'.of_cons
      exact (List.mem_append.mp (hsub ha)).resolve_right fun h ↦
        he (List.mem_singleton.mp h ▸ ha)

private theorem isCutVertex_of_adj_notMem_isBlock {G : SimpleGraph V} {B : Set V}
    (hB : G.IsBlock B) {w y : V} (hwB : w ∈ B) (hyB : y ∉ B) (hadj : G.Adj w y) :
    G.IsCutVertex w := by
  classical
  have hiso : ¬G.IsIsolated w := fun h ↦ h y hadj
  obtain ⟨a, haB, haw⟩ := (hB.nontrivial_of_not_isIsolated hwB hiso).exists_ne w
  have hyw : y ≠ w := fun h ↦ hyB (h ▸ hwB)
  have hawReach : G.Reachable a w :=
    (hB.connected.preconnected ⟨a, haB⟩ ⟨w, hwB⟩).map (SimpleGraph.Embedding.induce B).toHom
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨a, y, haw, hyw, hawReach.trans hadj.reachable, fun p ↦ ?_⟩
  by_contra hwp
  let q : G.Walk y a := p.reverse.bypass
  have hq : q.IsPath := p.reverse.bypass_isPath
  have hwq : w ∉ q.support := fun h ↦ hwp <| by
    simpa [SimpleGraph.Walk.support_reverse] using p.reverse.support_bypass_subset_support h
  let ear : G.Walk w a := SimpleGraph.Walk.cons hadj q
  have hear : ear.IsPath := (SimpleGraph.Walk.cons_isPath_iff hadj q).mpr ⟨hq, hwq⟩
  have hconn : (G.induce (B ∪ {z | z ∈ ear.support})).Connected :=
    SimpleGraph.induce_union_connected hB.connected.preconnected
      ear.connected_induce_support.preconnected ⟨w, hwB, ear.start_mem_support⟩
  have hcut := hear.not_isCutVertex_induce_union_support hB.connected hB.not_isCutVertex hwB haB
  have heq := hB.eq_of_subset hconn hcut Set.subset_union_left
  have hyEar : y ∈ ear.support := by
    rw [SimpleGraph.Walk.support_cons]
    exact List.mem_cons_of_mem _ q.start_mem_support
  exact hyB (heq ▸ Or.inr hyEar)

/-- If a directed walk between two vertices of a block `B` visits a vertex outside `B`, then its
arrows contain a directed cycle through an articulation node belonging to `B`, and hence the walk
is not a simple directed path (`prop:partitions-paths` core lemma). -/
theorem exists_isCycle_of_notMem_isBlock {G : Digraph V} {B : Set V}
    (hB : G.toSimpleGraphInclusive.IsBlock B) {u v z : V} (hu : u ∈ B) (hv : v ∈ B)
    (p : ArrowWalk G.AdjHom u v) (hzp : z ∈ p.vertices) (hzB : z ∉ B) :
    ∃ (w : V) (c : ArrowWalk G.AdjHom w w),
      c.IsCycle ∧ c.arrows ⊆ p.arrows ∧ w ∈ B ∧ G.toSimpleGraphInclusive.IsCutVertex w ∧
        ¬p.IsPath := by
  classical
  obtain ⟨p₁, p₂, rfl⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.AdjHom⟩ _ _ p z hzp
  obtain ⟨w, y, e₁, he₁, hwB, hyB⟩ :=
    ArrowWalk.exists_mem_arrows_source_mem_target_notMem p₁ hu hzB
  obtain ⟨q₁, q₂, rfl⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he₁
  let r : ArrowWalk G.AdjHom y v := q₂.comp p₂
  obtain ⟨r', hr', hr'_sub⟩ := ArrowWalk.exists_isPath_arrows_subset r
  have hr_sub : r.arrows ⊆ (q₁.comp (((ArrowWalk.nil w).cons e₁).comp q₂) |>.comp p₂).arrows := by
    intro a ha
    have : a ∈ r.arrows := ha
    simp only [r, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
      List.nil_append, List.mem_append] at this ⊢
    rcases this with h | h
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr h
  have hadj_wy : G.toSimpleGraphInclusive.Adj w y :=
    toSimpleGraphInclusive_adj_of_adj e₁.down fun h ↦ hyB (h ▸ hwB)
  have hw_r' : w ∈ r'.vertices := by
    by_contra hwn
    let rw_undir := arrowWalkToSimpleGraphWalk r' hr'
    have hwn_undir : w ∉ rw_undir.support := by
      rwa [support_arrowWalkToSimpleGraphWalk r' hr']
    let ear : G.toSimpleGraphInclusive.Walk w v := SimpleGraph.Walk.cons hadj_wy rw_undir
    have hear : ear.IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff hadj_wy rw_undir).mpr
        ⟨isPath_arrowWalkToSimpleGraphWalk r' hr', hwn_undir⟩
    have hconn : (G.toSimpleGraphInclusive.induce (B ∪ {x | x ∈ ear.support})).Connected :=
      SimpleGraph.induce_union_connected hB.connected.preconnected
        ear.connected_induce_support.preconnected ⟨w, hwB, ear.start_mem_support⟩
    have hcut := hear.not_isCutVertex_induce_union_support hB.connected hB.not_isCutVertex hwB hv
    have heq := hB.eq_of_subset hconn hcut Set.subset_union_left
    have hyEar : y ∈ ear.support := by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ rw_undir.start_mem_support
    exact hyB (heq ▸ Or.inr hyEar)
  obtain ⟨r₁', r₂', hr'_eq⟩ :
      ∃ (r₁' : ArrowWalk G.AdjHom y w) (r₂' : ArrowWalk G.AdjHom w v), r' = r₁'.comp r₂' :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.AdjHom⟩ _ _ r' w hw_r'
  have hr₁' : r₁'.IsPath := (hr'_eq ▸ hr').of_comp_left
  let c : ArrowWalk G.AdjHom w w := ((ArrowWalk.nil w).cons e₁).comp r₁'
  have hc_cyc : c.IsCycle := by
    rw [ArrowWalk.isCycle_def]
    refine ⟨?_, ?_⟩
    · simp [c, @Quiver.Path.length_comp V ⟨G.AdjHom⟩, @Quiver.Path.length_cons V ⟨G.AdjHom⟩]
    · rw [ArrowWalk.vertices_nil_cons_comp, List.tail_cons]
      exact (ArrowWalk.isPath_def r₁').mp hr₁'
  have hc_sub : c.arrows ⊆ (q₁.comp (((ArrowWalk.nil w).cons e₁).comp q₂) |>.comp p₂).arrows := by
    intro a ha
    simp only [c, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
      List.nil_append, List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | ha
    · simp [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons]
    · refine hr_sub (hr'_sub ?_)
      rw [hr'_eq, ArrowWalk.arrows_comp]
      exact List.mem_append_left _ ha
  exact ⟨w, c, hc_cyc, hc_sub, hwB, isCutVertex_of_adj_notMem_isBlock hB hwB hyB hadj_wy,
    not_isPath_of_isCycle_arrows_subset hc_cyc hc_sub⟩

/-- **Proposition `prop:partitions-paths` (ii) for simple dipaths**: any simple directed path
between two vertices of a block `B` lies entirely in `G[B]`. -/
theorem partitions_paths_isPath {G : Digraph V} {B : Set V}
    (hB : G.toSimpleGraphInclusive.IsBlock B) {u v : V} (hu : u ∈ B) (hv : v ∈ B)
    {p : ArrowWalk G.AdjHom u v} (hp : p.IsPath) : ∀ w ∈ p.vertices, w ∈ B := by
  intro z hzp
  by_contra hzB
  obtain ⟨_, _, _, _, _, _, hnp⟩ := exists_isCycle_of_notMem_isBlock hB hu hv p hzp hzB
  exact hnp hp

/-- **Proposition `prop:partitions-paths` (i)**: if `u, v ∈ B` and there exists a dipath from `u`
to `v` in `G`, then there exists a simple dipath from `u` to `v` entirely contained in `G[B]`. -/
theorem partitions_paths_exists {G : Digraph V} {B : Set V}
    (hB : G.toSimpleGraphInclusive.IsBlock B) {u v : V} (hu : u ∈ B) (hv : v ∈ B)
    (hreach : ReflTransGen G.Adj u v) :
    ∃ p : ArrowWalk G.AdjHom u v, p.IsPath ∧ ∀ w ∈ p.vertices, w ∈ B := by
  obtain ⟨p₀⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hreach
  obtain ⟨p, hp, _⟩ := ArrowWalk.exists_isPath_arrows_subset p₀
  exact ⟨p, hp, partitions_paths_isPath hB hu hv hp⟩

/-- **Proposition `prop:partitions-paths` (ii) for acyclic arc flows**: for any acyclic assignment
`g` on `G`, every positive-flow dipath between two vertices of a block `B` is entirely contained
in `G[B]`. -/
theorem partitions_paths_of_isAcyclic {G : Digraph V} {g : Arc G → ℝ}
    (hacyc : (toAssignment G g).IsAcyclic) {B : Set V} (hB : G.toSimpleGraphInclusive.IsBlock B)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) {p : ArrowWalk G.AdjHom u v}
    (hpos : ∀ a ∈ p.arrows, 0 < g ⟨(a.1, a.2.1), a.2.2.down⟩) :
    ∀ w ∈ p.vertices, w ∈ B := by
  intro z hzp
  by_contra hzB
  obtain ⟨w, c, hc, hsub, -⟩ := exists_isCycle_of_notMem_isBlock hB hu hv p hzp hzB
  exact (isAcyclic_toAssignment_iff.mp hacyc) c hc fun a ha ↦ hpos a (hsub ha)

/-- Every arc traversed by a positive-flow dipath of an acyclic assignment with both endpoints in
a block `B` has both endpoints in `B`. -/
theorem partitions_paths_arc_mem_of_isAcyclic {G : Digraph V} {g : Arc G → ℝ}
    (hacyc : (toAssignment G g).IsAcyclic) {B : Set V} (hB : G.toSimpleGraphInclusive.IsBlock B)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) {p : ArrowWalk G.AdjHom u v}
    (hpos : ∀ a ∈ p.arrows, 0 < g ⟨(a.1, a.2.1), a.2.2.down⟩) {a : Σ x y, G.AdjHom x y}
    (ha : a ∈ p.arrows) : a.1 ∈ B ∧ a.2.1 ∈ B := by
  have hmem := partitions_paths_of_isAcyclic hacyc hB hu hv hpos
  refine ⟨hmem a.1 (ArrowWalk.source_mem_vertices_of_mem_arrows p ha), hmem a.2.1 ?_⟩
  rw [ArrowWalk.vertices_eq_cons_map_target_arrows]
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun x ↦ x.2.1) ha)

end PartitionsPaths

end Papers.arxiv_2608_18708
