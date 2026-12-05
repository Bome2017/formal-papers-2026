module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinfeng Zhu, "Paths maximize the expected
   range of graph-indexed random walks", arXiv:2609.19728, https://arxiv.org/abs/2609.19728.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Zero-Edge Sets, Graphic Rank, Quotient Graphs, and Contractions

This module develops the combinatorial graph infrastructure for zero-edge contraction of integer
height functions:

* **Zero-edge sets and graphic rank**: `zeroEdgeSet`, `edgeSubgraph`, `componentCount`, and
  `graphicRank`, together with monotonicity, forest rank equalities, and spanning-tree
  subgraph estimates.
* **Simple quotient graphs**: `quotientGraph` (the simple quotient graph $S / A$ on the
  connected components of $(V(S), A)$), connectedness preservation, and path-graph isomorphism
  for quotients of paths.
* **Extending a local forest**: `subgraphEdgeFinset` and `exists_extend_local_forest`,
  constructing a fixed edge set $F \subseteq E(S) \setminus E(C)$ of cardinality $|V(S)| - |V(C)|$
  satisfying $\mathrm{rk}_S(A) \ge \mathrm{rk}_C(A \cap E(C)) + |A \cap F|$ for all
  $A \subseteq E(S)$.
* **Single-edge contraction**: `contractEdgeSetoid` and `contractEdgeGraph` ($G / \{u, v\}$),
  connectedness and bipartiteness preservation, and forest-image rank/acyclicity preservation.
* **One-point union rank additivity**: `inducedEdgeFinset` and `graphicRank_onePointUnion`,
  proving that graphic rank adds across graphs glued at a single articulation vertex.

## Source correspondence

* Section 1 & Section 2 (`zeroEdgeSet`, `componentCount`, `graphicRank`, `quotientGraph`).
* Section 3 (`exists_extend_local_forest`, corresponding to `\label{lem:extend}`).
* Section 2 & Section 4 (`contractEdgeGraph`, `contractEdge_isAcyclic_map`, used in
  `\label{lem:reflection}` and `\label{lem:lazy-forest}`).
* Section 4 (`graphicRank_onePointUnion`, corresponding to `\label{eq:block-ranks}`).

-/

@[expose] public section

namespace Papers.arxiv_2609_19728

open Finset SimpleGraph

/-! ## Section 1: Zero-Edge Sets, Component Counts, and Graphic Rank -/

/-- The finset of edges of `G` on whose endpoints an integer function `g` takes equal values. -/
noncomputable def zeroEdgeSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) (g : V → ℤ) : Finset (Sym2 V) := by
  classical
  exact G.edgeSet.toFinset.filter
    (fun e ↦ (Sym2.lift ⟨fun u v ↦ decide (g u = g v),
      fun _ _ ↦ by simp only [eq_comm]⟩ e : Bool))

/-- Definitional characterization of `zeroEdgeSet` in terms of `G.edgeFinset`. -/
theorem zeroEdgeSet_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (g : V → ℤ) :
    zeroEdgeSet G g = G.edgeFinset.filter
      (fun e ↦ (Sym2.lift ⟨fun u v ↦ decide (g u = g v),
        fun _ _ ↦ by simp only [eq_comm]⟩ e : Bool) = true) := by
  classical
  ext e
  unfold zeroEdgeSet
  induction e using Sym2.inductionOn with | _ u v =>
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Set.mem_toFinset, SimpleGraph.mem_edgeFinset]

/-- Membership in `zeroEdgeSet G g` for an arbitrary pair `e : Sym2 V`. -/
@[simp]
theorem mem_zeroEdgeSet_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {g : V → ℤ} {e : Sym2 V} :
    e ∈ zeroEdgeSet G g ↔
      e ∈ G.edgeSet ∧ Sym2.lift ⟨fun u v ↦ g u = g v, fun _ _ ↦ propext eq_comm⟩ e := by
  classical
  simp only [zeroEdgeSet, Finset.mem_filter, Set.mem_toFinset]
  induction e using Sym2.inductionOn with | _ u v =>
  simp

/-- Membership in `zeroEdgeSet G g` for an unordered pair `s(u, v)`. -/
theorem mk_mem_zeroEdgeSet_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {g : V → ℤ} {u v : V} :
    s(u, v) ∈ zeroEdgeSet G g ↔ G.Adj u v ∧ g u = g v := by
  simp only [mem_zeroEdgeSet_iff, SimpleGraph.mem_edgeSet, Sym2.lift_mk]

/-- Every edge in `zeroEdgeSet G g` belongs to `G.edgeFinset`. -/
theorem zeroEdgeSet_subset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (g : V → ℤ) :
    zeroEdgeSet G g ⊆ G.edgeFinset := fun _ he ↦
  SimpleGraph.mem_edgeFinset.mpr (mem_zeroEdgeSet_iff.mp he).1

/-- As a set, `zeroEdgeSet G g` is contained in `G.edgeSet`. -/
theorem coe_zeroEdgeSet_subset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (g : V → ℤ) :
    (zeroEdgeSet G g : Set (Sym2 V)) ⊆ G.edgeSet := fun _ he ↦ (mem_zeroEdgeSet_iff.mp he).1

/-- The simple spanning subgraph on `V` generated by a finite edge set `A : Finset (Sym2 V)`. -/
def edgeSubgraph {V : Type*} (A : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (A : Set (Sym2 V))

/-- Definitional equation for `edgeSubgraph`. -/
theorem edgeSubgraph_def {V : Type*} (A : Finset (Sym2 V)) :
    edgeSubgraph A = SimpleGraph.fromEdgeSet (A : Set (Sym2 V)) := rfl

/-- Adjacency in `edgeSubgraph A`: two distinct vertices are adjacent iff their pair is in `A`. -/
@[simp]
theorem edgeSubgraph_adj {V : Type*} (A : Finset (Sym2 V)) (u v : V) :
    (edgeSubgraph A).Adj u v ↔ s(u, v) ∈ A ∧ u ≠ v := Iff.rfl

/-- The edge set of `edgeSubgraph A` equals `A` when `A` contains no diagonal pairs. -/
theorem edgeSet_edgeSubgraph_of_loopless {V : Type*} {A : Finset (Sym2 V)}
    (hA : ∀ e ∈ A, ¬e.IsDiag) : (edgeSubgraph A).edgeSet = (A : Set (Sym2 V)) := by
  rw [edgeSubgraph_def, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  exact fun e he ↦ hA e he

/-- If `(A : Set (Sym2 V)) ⊆ G.edgeSet`, then `edgeSubgraph A ≤ G`. -/
theorem edgeSubgraph_le_of_subset {V : Type*} {G : SimpleGraph V} {A : Finset (Sym2 V)}
    (hA : (A : Set (Sym2 V)) ⊆ G.edgeSet) : edgeSubgraph A ≤ G := by
  rw [edgeSubgraph_def, SimpleGraph.fromEdgeSet_le]; exact Set.sdiff_subset.trans hA

/-- Monotonicity of `edgeSubgraph` under finset inclusion. -/
@[gcongr]
theorem edgeSubgraph_mono {V : Type*} {A B : Finset (Sym2 V)} (hAB : A ⊆ B) :
    edgeSubgraph A ≤ edgeSubgraph B :=
  SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr hAB)

/-- The number of connected components of the spanning subgraph `(V, A)`. -/
noncomputable def componentCount {V : Type*} (A : Finset (Sym2 V)) : ℕ :=
  Nat.card (edgeSubgraph A).ConnectedComponent

/-- Definitional characterization of `componentCount A` for any `Fintype` instance. -/
theorem componentCount_def {V : Type*} (A : Finset (Sym2 V))
    [Fintype (edgeSubgraph A).ConnectedComponent] :
    componentCount A = Fintype.card (edgeSubgraph A).ConnectedComponent :=
  Nat.card_eq_fintype_card

/-- Expressing `componentCount A` via `Nat.card`. -/
theorem componentCount_eq_natCard {V : Type*} (A : Finset (Sym2 V)) :
    componentCount A = Nat.card (edgeSubgraph A).ConnectedComponent := rfl

/-- The graphic rank $\mathrm{rk}(A) = |V| - k(A)$ of an edge set $A$ on vertex type $V$. -/
noncomputable def graphicRank (V : Type*) [Fintype V] (A : Finset (Sym2 V)) : ℕ :=
  Fintype.card V - componentCount A

/-- Definitional characterization of `graphicRank V A`. -/
theorem graphicRank_def (V : Type*) [Fintype V] (A : Finset (Sym2 V)) :
    graphicRank V A = Fintype.card V - componentCount A := rfl

/-- A nonempty vertex type has at least one connected component in `edgeSubgraph A`. -/
theorem componentCount_pos {V : Type*} [Finite V] [Nonempty V] (A : Finset (Sym2 V)) :
    0 < componentCount A := by
  rw [componentCount_eq_natCard]
  have : Finite (edgeSubgraph A).ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  have : Nonempty (edgeSubgraph A).ConnectedComponent :=
    ⟨(edgeSubgraph A).connectedComponentMk (Classical.arbitrary V)⟩
  exact Nat.card_pos

/-- The number of connected components of `edgeSubgraph A` is at most `Fintype.card V`. -/
theorem componentCount_le_card {V : Type*} [Fintype V] (A : Finset (Sym2 V)) :
    componentCount A ≤ Fintype.card V := by
  rw [componentCount_eq_natCard, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective _ Quot.mk_surjective

/-- Graphic rank plus component count equals the number of vertices. -/
theorem graphicRank_add_componentCount {V : Type*} [Fintype V] (A : Finset (Sym2 V)) :
    graphicRank V A + componentCount A = Fintype.card V :=
  Nat.sub_add_cancel (componentCount_le_card A)

/-- On a nonempty vertex type, the graphic rank is strictly less than `Fintype.card V`. -/
theorem graphicRank_lt_card {V : Type*} [Fintype V] [Nonempty V] (A : Finset (Sym2 V)) :
    graphicRank V A < Fintype.card V := by
  have := componentCount_pos A; have := componentCount_le_card A; rw [graphicRank_def]; omega

/-- Adding edges cannot increase the number of connected components. -/
theorem componentCount_anti {V : Type*} [Finite V] {A B : Finset (Sym2 V)} (hAB : A ⊆ B) :
    componentCount B ≤ componentCount A := by
  rw [componentCount_eq_natCard, componentCount_eq_natCard]
  exact Nat.card_le_card_of_surjective
    (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (edgeSubgraph_mono hAB)))
    (fun C ↦ by
      rcases C.exists_rep with ⟨v, rfl⟩
      exact ⟨(edgeSubgraph A).connectedComponentMk v, rfl⟩)

/-- Graphic rank is monotone under finset inclusion. -/
theorem graphicRank_mono {V : Type*} [Fintype V] {A B : Finset (Sym2 V)} (hAB : A ⊆ B) :
    graphicRank V A ≤ graphicRank V B :=
  Nat.sub_le_sub_left (componentCount_anti hAB) (Fintype.card V)

/-- Two edge sets with the same reachability relation have the same component count. -/
theorem componentCount_eq_of_reachable_eq {V : Type*} {A B : Finset (Sym2 V)}
    (h : (edgeSubgraph A).Reachable = (edgeSubgraph B).Reachable) :
    componentCount A = componentCount B := by
  rw [componentCount_eq_natCard, componentCount_eq_natCard]
  exact Nat.card_congr ((edgeSubgraph A).connectedComponentEquivOfReachableEq h)

private theorem isAcyclic_of_ncard_edgeSet_add_card_connectedComponent
    {W : Type*} [Finite W] (H : SimpleGraph W)
    (h : H.edgeSet.ncard + Nat.card H.ConnectedComponent = Nat.card W) : H.IsAcyclic := by
  obtain ⟨J, hJH, hJacyc, hJreach⟩ := H.exists_isAcyclic_reachable_eq_le
  have hcomp : Nat.card J.ConnectedComponent = Nat.card H.ConnectedComponent :=
    Nat.card_congr (J.connectedComponentEquivOfReachableEq hJreach)
  have hJeq := hJacyc.ncard_edgeSet_add_card_connectedComponent
  have hedge : J.edgeSet = H.edgeSet :=
    Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hJH) (by omega) (Set.toFinite _)
  rw [← SimpleGraph.edgeSet_inj.mp hedge]; exact hJacyc

/-- For an acyclic loopless edge set `F`, `componentCount F + F.card = Fintype.card V`. -/
theorem componentCount_eq_card_sub_of_isAcyclic {V : Type*} [Fintype V] {F : Finset (Sym2 V)}
    (hF_diag : ∀ e ∈ F, ¬e.IsDiag) (hF : (edgeSubgraph F).IsAcyclic) :
    componentCount F + F.card = Fintype.card V := by
  have h := hF.ncard_edgeSet_add_card_connectedComponent
  rw [edgeSet_edgeSubgraph_of_loopless hF_diag, Set.ncard_coe_finset,
    ← componentCount_eq_natCard, Nat.card_eq_fintype_card] at h
  omega

/-- For an acyclic subset `F` of a graph's edges, `componentCount F + F.card = Fintype.card V`. -/
theorem componentCount_eq_card_sub_of_subset_isAcyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {F : Finset (Sym2 V)}
    (hFG : F ⊆ G.edgeFinset) (hF : (edgeSubgraph F).IsAcyclic) :
    componentCount F + F.card = Fintype.card V :=
  componentCount_eq_card_sub_of_isAcyclic
    (fun e he ↦ G.not_isDiag_of_mem_edgeFinset (e := e) (hFG he)) hF

/-- For an acyclic loopless edge set `F`, the graphic rank equals `F.card`. -/
theorem graphicRank_eq_card_of_isAcyclic {V : Type*} [Fintype V] {F : Finset (Sym2 V)}
    (hF_diag : ∀ e ∈ F, ¬e.IsDiag) (hF : (edgeSubgraph F).IsAcyclic) :
    graphicRank V F = F.card := by
  have := componentCount_eq_card_sub_of_isAcyclic hF_diag hF; rw [graphicRank_def]; omega

/-- For an acyclic subset `F` of a graph's edges, the graphic rank equals `F.card`. -/
theorem graphicRank_eq_card_of_subset_isAcyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {F : Finset (Sym2 V)}
    (hFG : F ⊆ G.edgeFinset) (hF : (edgeSubgraph F).IsAcyclic) :
    graphicRank V F = F.card :=
  graphicRank_eq_card_of_isAcyclic
    (fun e he ↦ G.not_isDiag_of_mem_edgeFinset (e := e) (hFG he)) hF

/-- Any acyclic loopless subset `F ⊆ A` satisfies `F.card ≤ graphicRank V A`. -/
theorem card_le_graphicRank_of_isAcyclic {V : Type*} [Fintype V] {F A : Finset (Sym2 V)}
    (hFA : F ⊆ A) (hF_diag : ∀ e ∈ F, ¬e.IsDiag) (hF : (edgeSubgraph F).IsAcyclic) :
    F.card ≤ graphicRank V A := by
  rw [← graphicRank_eq_card_of_isAcyclic hF_diag hF]; exact graphicRank_mono hFA

/-- Any acyclic subset `F ⊆ A ∩ G.edgeFinset` satisfies `F.card ≤ graphicRank V A`. -/
theorem card_le_graphicRank_of_subset_isAcyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {F A : Finset (Sym2 V)}
    (hFA : F ⊆ A) (hFG : F ⊆ G.edgeFinset) (hF : (edgeSubgraph F).IsAcyclic) :
    F.card ≤ graphicRank V A :=
  card_le_graphicRank_of_isAcyclic hFA
    (fun e he ↦ G.not_isDiag_of_mem_edgeFinset (e := e) (hFG he)) hF

/-- Any subset of the edge set of a tree spans an acyclic graph whose rank equals its size. -/
theorem isAcyclic_edgeSubgraph_of_subset_edgeSet_isTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {A : Finset (Sym2 V)}
    (hA : (A : Set (Sym2 V)) ⊆ T.edgeSet) :
    (edgeSubgraph A).IsAcyclic ∧ graphicRank V A = A.card := by
  have hacyc : (edgeSubgraph A).IsAcyclic := hT.isAcyclic.anti (edgeSubgraph_le_of_subset hA)
  exact ⟨hacyc,
    graphicRank_eq_card_of_isAcyclic (fun e he ↦ T.not_isDiag_of_mem_edgeSet (e := e) (hA he))
      hacyc⟩

/-- Any subset of `T.edgeFinset` for a tree `T ≤ G` spans an acyclic graph of rank `A.card`. -/
theorem isAcyclic_edgeSubgraph_of_subset_isTree {V : Type*} [Fintype V]
    {G T : SimpleGraph V} [Fintype T.edgeSet] (_hTG : T ≤ G) (hT : T.IsTree)
    {A : Finset (Sym2 V)} (hA : A ⊆ T.edgeFinset) :
    (edgeSubgraph A).IsAcyclic ∧ graphicRank V A = A.card :=
  isAcyclic_edgeSubgraph_of_subset_edgeSet_isTree hT
    (fun _ he ↦ SimpleGraph.mem_edgeFinset.mp (hA he))

/-! ## Section 2: Simple Quotient Graph $S / A$ -/

private theorem connected_map_of_surjective {V W : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {f : V → W} (hf : Function.Surjective f) : (G.map f).Connected := by
  obtain ⟨v₀⟩ := hG.nonempty
  have : Nonempty W := ⟨f v₀⟩
  refine SimpleGraph.Connected.mk fun a b ↦ ?_
  obtain ⟨u, rfl⟩ := hf a
  obtain ⟨v, rfl⟩ := hf b
  obtain ⟨p⟩ := hG.preconnected u v
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons x y z hadj q ih =>
    by_cases hxy : f x = f y
    · rw [hxy]; exact ih
    · exact (SimpleGraph.map_adj_apply' hadj hxy).reachable.trans ih

/-- The simple quotient graph $S / A$ on the connected components of $(V(S), A)$, obtained by
contracting each component to a vertex and deleting loops and repeated edges. -/
def quotientGraph {V : Type*} (S : SimpleGraph V) (A : Finset (Sym2 V)) :
    SimpleGraph (edgeSubgraph A).ConnectedComponent where
  Adj C₁ C₂ := C₁ ≠ C₂ ∧ ∃ u v,
    (edgeSubgraph A).connectedComponentMk u = C₁ ∧
    (edgeSubgraph A).connectedComponentMk v = C₂ ∧ S.Adj u v
  symm.symm _ _ := by rintro ⟨hne, u, v, hu, hv, hadj⟩; exact ⟨hne.symm, v, u, hv, hu, hadj.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional equality between `quotientGraph S A` and
`S.map (edgeSubgraph A).connectedComponentMk`. -/
theorem quotientGraph_def {V : Type*} (S : SimpleGraph V) (A : Finset (Sym2 V)) :
    quotientGraph S A = S.map (edgeSubgraph A).connectedComponentMk := by
  ext C₁ C₂; simp only [quotientGraph, SimpleGraph.map_adj']; tauto

/-- Characterization of adjacency in the simple quotient graph `quotientGraph S A`. -/
@[simp]
theorem quotientGraph_adj {V : Type*} (S : SimpleGraph V) (A : Finset (Sym2 V))
    (C₁ C₂ : (edgeSubgraph A).ConnectedComponent) :
    (quotientGraph S A).Adj C₁ C₂ ↔
      C₁ ≠ C₂ ∧ ∃ u v, (edgeSubgraph A).connectedComponentMk u = C₁ ∧
        (edgeSubgraph A).connectedComponentMk v = C₂ ∧ S.Adj u v :=
  Iff.rfl

/-- Contracting an edge subset of a connected graph yields a connected quotient graph. -/
theorem quotientGraph_connected {V : Type*} {S : SimpleGraph V} (hS : S.Connected)
    (A : Finset (Sym2 V)) : (quotientGraph S A).Connected := by
  rw [quotientGraph_def]; exact connected_map_of_surjective hS Quot.mk_surjective

/-- A graph isomorphism `φ : S ≃g S'` induces an isomorphism between quotient graphs. -/
theorem quotientGraph_iso_of_iso {V W : Type*}
    {S : SimpleGraph V} {S' : SimpleGraph W} (φ : S ≃g S') (A : Finset (Sym2 V)) :
    Nonempty (quotientGraph S A ≃g
      quotientGraph S' (A.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩)) := by
  classical
  let A' := A.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩
  have hadj : ∀ u v : V, (edgeSubgraph A).Adj u v ↔ (edgeSubgraph A').Adj (φ u) (φ v) := by
    intro u v
    simp only [edgeSubgraph_adj, A', Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hmem, hne⟩; exact ⟨⟨s(u, v), hmem, Sym2.map_mk φ u v⟩, φ.injective.ne hne⟩
    · rintro ⟨⟨e, hmem, he⟩, hne⟩
      rw [Sym2.map.injective φ.injective (he.trans (Sym2.map_mk φ u v).symm)] at hmem
      exact ⟨hmem, fun huv ↦ hne (congrArg φ huv)⟩
  let ψ : edgeSubgraph A ≃g edgeSubgraph A' :=
    { toEquiv := φ.toEquiv, map_rel_iff' := fun {u v} ↦ (hadj u v).symm }
  let eComp : (edgeSubgraph A).ConnectedComponent ≃ (edgeSubgraph A').ConnectedComponent :=
    { toFun := SimpleGraph.ConnectedComponent.map ψ.toHom
      invFun := SimpleGraph.ConnectedComponent.map ψ.symm.toHom
      left_inv := fun C ↦ C.ind fun u ↦ by simp
      right_inv := fun C ↦ C.ind fun w ↦ by simp }
  refine ⟨{ toEquiv := eComp, map_rel_iff' := ?_ }⟩
  intro C₁ C₂
  induction C₁ using SimpleGraph.ConnectedComponent.ind with | _ u₁ =>
  induction C₂ using SimpleGraph.ConnectedComponent.ind with | _ u₂ =>
  simp only [Equiv.coe_fn_mk, quotientGraph_adj, eComp]
  constructor
  · rintro ⟨hne, w₁, w₂, hw₁, hw₂, hadj'⟩
    refine ⟨fun h ↦ hne (congrArg _ h), φ.symm w₁, φ.symm w₂, ?_, ?_, φ.symm.map_rel_iff.mpr hadj'⟩
    · have h := congrArg (SimpleGraph.ConnectedComponent.map ψ.symm.toHom) hw₁.symm
      rw [SimpleGraph.ConnectedComponent.map_mk] at h
      rw [SimpleGraph.ConnectedComponent.map_mk] at h
      rw [SimpleGraph.ConnectedComponent.map_mk] at h
      change (edgeSubgraph A).connectedComponentMk (φ.symm (φ u₁)) =
        (edgeSubgraph A).connectedComponentMk (φ.symm w₁) at h
      rw [φ.symm_apply_apply] at h
      exact h.symm
    · have h := congrArg (SimpleGraph.ConnectedComponent.map ψ.symm.toHom) hw₂.symm
      rw [SimpleGraph.ConnectedComponent.map_mk] at h
      rw [SimpleGraph.ConnectedComponent.map_mk] at h
      rw [SimpleGraph.ConnectedComponent.map_mk] at h
      change (edgeSubgraph A).connectedComponentMk (φ.symm (φ u₂)) =
        (edgeSubgraph A).connectedComponentMk (φ.symm w₂) at h
      rw [φ.symm_apply_apply] at h
      exact h.symm
  · rintro ⟨hne, v₁, v₂, hv₁, hv₂, hadj'⟩
    refine ⟨fun h ↦ hne (eComp.injective h), φ v₁, φ v₂, ?_, ?_, φ.map_rel_iff.mpr hadj'⟩
    · exact congrArg (SimpleGraph.ConnectedComponent.map ψ.toHom) hv₁
    · exact congrArg (SimpleGraph.ConnectedComponent.map ψ.toHom) hv₂

private theorem walk_mem_support_of_between_pathGraph {n : ℕ}
    {A : Finset (Sym2 (Fin n))} (hA : (A : Set (Sym2 (Fin n))) ⊆ (pathGraph n).edgeSet)
    {u w : Fin n} (p : (edgeSubgraph A).Walk u w) (y : Fin n)
    (hbet : ((u : ℕ) ≤ (y : ℕ) ∧ (y : ℕ) ≤ (w : ℕ)) ∨
      ((w : ℕ) ≤ (y : ℕ) ∧ (y : ℕ) ≤ (u : ℕ))) : y ∈ p.support := by
  match p with
  | .nil =>
    have hy : y = u := Fin.ext (by omega)
    subst hy; exact SimpleGraph.Walk.start_mem_support .nil
  | .cons (v := v') hadj q =>
    have hadjP : (pathGraph n).Adj u v' := edgeSubgraph_le_of_subset hA hadj
    rw [SimpleGraph.pathGraph_adj] at hadjP
    by_cases hy : y = u
    · subst hy; exact SimpleGraph.Walk.start_mem_support _
    · have hy_ne : (y : ℕ) ≠ (u : ℕ) := fun h ↦ hy (Fin.ext h)
      exact List.mem_cons_of_mem u (walk_mem_support_of_between_pathGraph hA q y (by omega))

private theorem reachable_of_le_of_le_pathGraph {n : ℕ}
    {A : Finset (Sym2 (Fin n))} (hA : (A : Set (Sym2 (Fin n))) ⊆ (pathGraph n).edgeSet)
    {u y w : Fin n} (hreach : (edgeSubgraph A).Reachable u w) (huy : u ≤ y) (hyw : y ≤ w) :
    (edgeSubgraph A).Reachable u y := by
  obtain ⟨p⟩ := hreach
  exact SimpleGraph.Walk.reachable_of_mem_support p.start_mem_support
    (walk_mem_support_of_between_pathGraph hA p y (Or.inl ⟨huy, hyw⟩))

private theorem exists_nat_in_comp {n : ℕ} (A : Finset (Sym2 (Fin n)))
    (C : (edgeSubgraph A).ConnectedComponent) :
    ∃ k : ℕ, ∃ hk : k < n, (edgeSubgraph A).connectedComponentMk ⟨k, hk⟩ = C := by
  obtain ⟨⟨k, hk⟩, h⟩ := C.exists_rep; exact ⟨k, hk, h⟩

private theorem exists_rev_nat_in_comp {n : ℕ} (A : Finset (Sym2 (Fin n)))
    (C : (edgeSubgraph A).ConnectedComponent) :
    ∃ k : ℕ, ∃ hk : n - 1 - k < n,
      (edgeSubgraph A).connectedComponentMk ⟨n - 1 - k, hk⟩ = C := by
  obtain ⟨⟨m, hm⟩, h⟩ := C.exists_rep
  refine ⟨n - 1 - m, by omega, ?_⟩
  have hfin : (⟨n - 1 - (n - 1 - m), by omega⟩ : Fin n) = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
  rwa [hfin]

private noncomputable def compMin {n : ℕ} (A : Finset (Sym2 (Fin n)))
    (C : (edgeSubgraph A).ConnectedComponent) : Fin n := by
  classical
  exact ⟨Nat.find (exists_nat_in_comp A C), (Nat.find_spec (exists_nat_in_comp A C)).1⟩

private noncomputable def compMax {n : ℕ} (A : Finset (Sym2 (Fin n)))
    (C : (edgeSubgraph A).ConnectedComponent) : Fin n := by
  classical
  exact ⟨n - 1 - Nat.find (exists_rev_nat_in_comp A C),
    (Nat.find_spec (exists_rev_nat_in_comp A C)).1⟩

private theorem mk_compMin {n : ℕ} (A : Finset (Sym2 (Fin n)))
    (C : (edgeSubgraph A).ConnectedComponent) :
    (edgeSubgraph A).connectedComponentMk (compMin A C) = C := by
  classical
  exact (Nat.find_spec (exists_nat_in_comp A C)).2

private theorem mk_compMax {n : ℕ} (A : Finset (Sym2 (Fin n)))
    (C : (edgeSubgraph A).ConnectedComponent) :
    (edgeSubgraph A).connectedComponentMk (compMax A C) = C := by
  classical
  exact (Nat.find_spec (exists_rev_nat_in_comp A C)).2

private theorem compMin_le_of_mk_eq {n : ℕ} (A : Finset (Sym2 (Fin n)))
    {C : (edgeSubgraph A).ConnectedComponent} {x : Fin n}
    (hx : (edgeSubgraph A).connectedComponentMk x = C) : compMin A C ≤ x := by
  classical
  exact Nat.find_le ⟨x.isLt, hx⟩

private theorem le_compMax_of_mk_eq {n : ℕ} (A : Finset (Sym2 (Fin n)))
    {C : (edgeSubgraph A).ConnectedComponent} {x : Fin n}
    (hx : (edgeSubgraph A).connectedComponentMk x = C) : x ≤ compMax A C := by
  classical
  have hle : Nat.find (exists_rev_nat_in_comp A C) ≤ n - 1 - x.1 := by
    refine Nat.find_le ⟨by omega, ?_⟩
    have hfin : (⟨n - 1 - (n - 1 - x.1), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
    rwa [hfin]
  change x.1 ≤ n - 1 - Nat.find (exists_rev_nat_in_comp A C)
  have hlt := (Nat.find_spec (exists_rev_nat_in_comp A C)).1
  have hxlt := x.isLt
  omega

private theorem compMin_le_compMax {n : ℕ} (A : Finset (Sym2 (Fin n)))
    (C : (edgeSubgraph A).ConnectedComponent) : compMin A C ≤ compMax A C :=
  compMin_le_of_mk_eq A (mk_compMax A C)

private theorem mk_eq_iff_compMin_le_and_le_compMax {n : ℕ}
    {A : Finset (Sym2 (Fin n))} (hA : (A : Set (Sym2 (Fin n))) ⊆ (pathGraph n).edgeSet)
    (C : (edgeSubgraph A).ConnectedComponent) (x : Fin n) :
    (edgeSubgraph A).connectedComponentMk x = C ↔ compMin A C ≤ x ∧ x ≤ compMax A C := by
  refine ⟨fun hx ↦ ⟨compMin_le_of_mk_eq A hx, le_compMax_of_mk_eq A hx⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  have hreach : (edgeSubgraph A).Reachable (compMin A C) (compMax A C) :=
    SimpleGraph.ConnectedComponent.exact ((mk_compMin A C).trans (mk_compMax A C).symm)
  exact (SimpleGraph.ConnectedComponent.sound
    (reachable_of_le_of_le_pathGraph hA hreach hlo hhi)).symm.trans (mk_compMin A C)

private theorem compMax_lt_compMin_or_of_ne {n : ℕ}
    {A : Finset (Sym2 (Fin n))} (hA : (A : Set (Sym2 (Fin n))) ⊆ (pathGraph n).edgeSet)
    {C₁ C₂ : (edgeSubgraph A).ConnectedComponent} (hne : C₁ ≠ C₂) :
    (compMax A C₁ : ℕ) < compMin A C₂ ∨ (compMax A C₂ : ℕ) < compMin A C₁ := by
  by_contra hnot
  push Not at hnot
  have h1 : (compMin A C₁ : ℕ) ≤ compMax A C₁ := compMin_le_compMax A C₁
  have h2 : (compMin A C₂ : ℕ) ≤ compMax A C₂ := compMin_le_compMax A C₂
  let z : Fin n := max (compMin A C₁) (compMin A C₂)
  have hz_val : (z : ℕ) = max (compMin A C₁ : ℕ) (compMin A C₂ : ℕ) := Fin.val_max _ _
  have hz1 : compMin A C₁ ≤ z ∧ z ≤ compMax A C₁ := by
    change (compMin A C₁ : ℕ) ≤ z ∧ (z : ℕ) ≤ compMax A C₁; omega
  have hz2 : compMin A C₂ ≤ z ∧ z ≤ compMax A C₂ := by
    change (compMin A C₂ : ℕ) ≤ z ∧ (z : ℕ) ≤ compMax A C₂; omega
  exact hne (((mk_eq_iff_compMin_le_and_le_compMax hA C₁ z).mpr hz1).symm.trans
    ((mk_eq_iff_compMin_le_and_le_compMax hA C₂ z).mpr hz2))

private theorem quotientGraph_pathGraph_adj_iff {n : ℕ}
    {A : Finset (Sym2 (Fin n))} (hA : (A : Set (Sym2 (Fin n))) ⊆ (pathGraph n).edgeSet)
    (C₁ C₂ : (edgeSubgraph A).ConnectedComponent) :
    (quotientGraph (pathGraph n) A).Adj C₁ C₂ ↔
      (compMax A C₁ : ℕ) + 1 = compMin A C₂ ∨ (compMax A C₂ : ℕ) + 1 = compMin A C₁ := by
  constructor
  · rintro ⟨hne, u, v, hu, hv, hadj⟩
    obtain ⟨hu1, hu2⟩ := (mk_eq_iff_compMin_le_and_le_compMax hA C₁ u).mp hu
    obtain ⟨hv1, hv2⟩ := (mk_eq_iff_compMin_le_and_le_compMax hA C₂ v).mp hv
    rw [SimpleGraph.pathGraph_adj] at hadj
    change (compMin A C₁ : ℕ) ≤ u at hu1; change (u : ℕ) ≤ compMax A C₁ at hu2
    change (compMin A C₂ : ℕ) ≤ v at hv1; change (v : ℕ) ≤ compMax A C₂ at hv2
    rcases compMax_lt_compMin_or_of_ne hA hne with hlt | hlt <;>
      rcases hadj with hadj | hadj <;> omega
  · rintro (h | h)
    · have h1 : (compMin A C₁ : ℕ) ≤ compMax A C₁ := compMin_le_compMax A C₁
      have hne : C₁ ≠ C₂ := by rintro rfl; omega
      refine ⟨hne, compMax A C₁, compMin A C₂, mk_compMax A C₁, mk_compMin A C₂, ?_⟩
      rw [SimpleGraph.pathGraph_adj]; exact Or.inl h
    · have h2 : (compMin A C₂ : ℕ) ≤ compMax A C₂ := compMin_le_compMax A C₂
      have hne : C₁ ≠ C₂ := by rintro rfl; omega
      refine ⟨hne, compMin A C₁, compMax A C₂, mk_compMin A C₁, mk_compMax A C₂, ?_⟩
      rw [SimpleGraph.pathGraph_adj]; exact Or.inr h

private theorem quotientGraph_pathGraph_degree_le_two {n : ℕ}
    {A : Finset (Sym2 (Fin n))} (hA : (A : Set (Sym2 (Fin n))) ⊆ (pathGraph n).edgeSet)
    [DecidableRel (quotientGraph (pathGraph n) A).Adj]
    [Fintype (edgeSubgraph A).ConnectedComponent]
    (C₁ : (edgeSubgraph A).ConnectedComponent) :
    (quotientGraph (pathGraph n) A).degree C₁ ≤ 2 := by
  classical
  let s₁ : Finset (edgeSubgraph A).ConnectedComponent :=
    if h : (compMax A C₁ : ℕ) + 1 < n then
      {(edgeSubgraph A).connectedComponentMk ⟨(compMax A C₁ : ℕ) + 1, h⟩} else ∅
  let s₂ : Finset (edgeSubgraph A).ConnectedComponent :=
    if h : 0 < (compMin A C₁ : ℕ) then
      {(edgeSubgraph A).connectedComponentMk ⟨(compMin A C₁ : ℕ) - 1, by omega⟩} else ∅
  have hsub : (quotientGraph (pathGraph n) A).neighborFinset C₁ ⊆ s₁ ∪ s₂ := by
    intro C₂ hC₂
    rw [SimpleGraph.mem_neighborFinset, quotientGraph_pathGraph_adj_iff hA] at hC₂
    rw [Finset.mem_union]
    rcases hC₂ with h | h
    · left
      have hlt : (compMax A C₁ : ℕ) + 1 < n := h ▸ (compMin A C₂).isLt
      have hmk : (edgeSubgraph A).connectedComponentMk ⟨(compMax A C₁ : ℕ) + 1, hlt⟩ = C₂ := by
        rw [(Fin.ext h : (⟨(compMax A C₁ : ℕ) + 1, hlt⟩ : Fin n) = compMin A C₂), mk_compMin]
      simpa [s₁, hlt] using hmk.symm
    · right
      have hpos : 0 < (compMin A C₁ : ℕ) := by omega
      have hmk :
          (edgeSubgraph A).connectedComponentMk ⟨(compMin A C₁ : ℕ) - 1, by omega⟩ = C₂ := by
        have hfin : (⟨(compMin A C₁ : ℕ) - 1, by omega⟩ : Fin n) = compMax A C₂ :=
          Fin.ext (by simp; omega)
        rw [hfin, mk_compMax]
      simpa [s₂, hpos] using hmk.symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hs1 : s₁.card ≤ 1 := by by_cases h : (compMax A C₁ : ℕ) + 1 < n <;> simp [s₁, h]
  have hs2 : s₂.card ≤ 1 := by by_cases h : 0 < (compMin A C₁ : ℕ) <;> simp [s₂, h]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le s₁ s₂).trans (by omega))

private theorem quotientGraph_pathGraph_isAcyclic {n : ℕ}
    {A : Finset (Sym2 (Fin n))} (hA : (A : Set (Sym2 (Fin n))) ⊆ (pathGraph n).edgeSet) :
    (quotientGraph (pathGraph n) A).IsAcyclic := by
  refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun C ↦ (compMin A C : ℕ)) ?_
  intro C₁ C₂ C₃ h12 h13 hle2 hle3
  rw [quotientGraph_pathGraph_adj_iff hA] at h12 h13
  have h1 : (compMin A C₁ : ℕ) ≤ compMax A C₁ := compMin_le_compMax A C₁
  have h2 : (compMin A C₂ : ℕ) ≤ compMax A C₂ := compMin_le_compMax A C₂
  have h3 : (compMin A C₃ : ℕ) ≤ compMax A C₃ := compMin_le_compMax A C₃
  have hfin : compMax A C₂ = compMax A C₃ := Fin.ext (by omega)
  rw [← mk_compMax A C₂, ← mk_compMax A C₃, hfin]

/-- Any quotient graph `(pathGraph n) / A` of a connected path graph is isomorphic to a path
graph. -/
theorem quotientGraph_pathGraph_iso_of_subset_edgeSet {V : Type*}
    {S : SimpleGraph V} (hS : S.Connected) {n : ℕ} (φ : S ≃g pathGraph n)
    {A : Finset (Sym2 V)} (hA : (A : Set (Sym2 V)) ⊆ S.edgeSet) :
    Nonempty (quotientGraph S A ≃g pathGraph (componentCount A)) := by
  classical
  let A' := A.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩
  have hA' : (A' : Set (Sym2 (Fin n))) ⊆ (pathGraph n).edgeSet := by
    intro e he
    simp only [A', Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    exact φ.map_mem_edgeSet_iff.mpr (hA he₀)
  obtain ⟨ψ⟩ := quotientGraph_iso_of_iso φ A
  have hP : (pathGraph n).Connected := φ.connected_iff.mp hS
  have hTree : (quotientGraph (pathGraph n) A').IsTree :=
    ⟨quotientGraph_connected hP A', quotientGraph_pathGraph_isAcyclic hA'⟩
  have hfin : Finite (edgeSubgraph A').ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  let _ : Fintype (edgeSubgraph A').ConnectedComponent := Fintype.ofFinite _
  obtain ⟨χ⟩ := hTree.nonempty_iso_pathGraph_of_degree_le_two
    (quotientGraph_pathGraph_degree_le_two hA')
  have hcard : Fintype.card (edgeSubgraph A').ConnectedComponent = componentCount A := by
    rw [← Nat.card_eq_fintype_card, componentCount_eq_natCard]
    exact Nat.card_congr ψ.toEquiv.symm
  rw [hcard] at χ
  exact ⟨ψ.trans χ⟩

/-- Any quotient graph `S / A` of a graph `S ≃g pathGraph n` is isomorphic to
`pathGraph (componentCount A)`. -/
theorem quotientGraph_pathGraph_iso {V : Type*}
    {S : SimpleGraph V} [Fintype S.edgeSet] (hS : S.Connected) {n : ℕ} (φ : S ≃g pathGraph n)
    {A : Finset (Sym2 V)} (hA : A ⊆ S.edgeFinset) :
    Nonempty (quotientGraph S A ≃g pathGraph (componentCount A)) :=
  quotientGraph_pathGraph_iso_of_subset_edgeSet hS φ
    (fun _ he ↦ SimpleGraph.mem_edgeFinset.mp (hA he))

/-! ## Section 3: Extending a Local Forest -/

/-- The finite set of edges of a subgraph `C : S.Subgraph` when the ambient vertex type is
finite. -/
noncomputable def subgraphEdgeFinset {V : Type*} [Fintype V]
    {S : SimpleGraph V} (C : S.Subgraph) : Finset (Sym2 V) := by
  classical
  exact C.edgeSet.toFinset

/-- Definitional characterization of `subgraphEdgeFinset C`. -/
theorem subgraphEdgeFinset_def {V : Type*} [Fintype V]
    {S : SimpleGraph V} (C : S.Subgraph) [Fintype C.edgeSet] :
    subgraphEdgeFinset C = C.edgeSet.toFinset := by
  classical
  ext e
  simp only [subgraphEdgeFinset, Set.mem_toFinset]

/-- Membership in `subgraphEdgeFinset C` is equivalent to membership in `C.edgeSet`. -/
@[simp]
theorem mem_subgraphEdgeFinset_iff {V : Type*} [Fintype V]
    {S : SimpleGraph V} {C : S.Subgraph} {e : Sym2 V} :
    e ∈ subgraphEdgeFinset C ↔ e ∈ C.edgeSet := by
  classical
  simp only [subgraphEdgeFinset, Set.mem_toFinset]

/-- Identification of `subgraphEdgeFinset C` with `C.spanningCoe.edgeFinset`. -/
theorem subgraphEdgeFinset_eq_spanningCoe_edgeFinset {V : Type*} [Fintype V]
    {S : SimpleGraph V} (C : S.Subgraph) [Fintype C.spanningCoe.edgeSet] :
    subgraphEdgeFinset C = C.spanningCoe.edgeFinset := by
  ext e
  simp only [mem_subgraphEdgeFinset_iff, SimpleGraph.mem_edgeFinset,
    SimpleGraph.Subgraph.edgeSet_spanningCoe]

private def collapseSetoid {V : Type*} (U : Set V) : Setoid V where
  r x y := x = y ∨ (x ∈ U ∧ y ∈ U)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by rintro x y (rfl | ⟨hx, hy⟩); exacts [Or.inl rfl, Or.inr ⟨hy, hx⟩]
      trans := by
        rintro x y z h1 h2
        rcases h1 with rfl | ⟨hx, hy⟩ <;> rcases h2 with rfl | ⟨hy', hz⟩
        exacts [Or.inl rfl, Or.inr ⟨hy', hz⟩, Or.inr ⟨hx, hy⟩, Or.inr ⟨hx, hz⟩] }

private theorem collapseSetoid_eq_iff {V : Type*} (U : Set V) (x y : V) :
    Quot.mk (collapseSetoid U) x = Quot.mk (collapseSetoid U) y ↔ x = y ∨ (x ∈ U ∧ y ∈ U) :=
  Quotient.eq (r := collapseSetoid U)

private theorem card_quot_collapseSetoid {V : Type*} [Fintype V] (U : Set V)
    [Fintype U] [Fintype (Quot (collapseSetoid U))] (v₀ : U) :
    Fintype.card (Quot (collapseSetoid U)) - 1 + Fintype.card U = Fintype.card V := by
  classical
  let e : Quot (collapseSetoid U) ≃ Unit ⊕ {x : V // x ∉ U} :=
    { toFun := Quot.lift
        (fun x ↦ if hx : x ∈ U then Sum.inl () else Sum.inr ⟨x, hx⟩)
        (fun x y (hxy : x = y ∨ (x ∈ U ∧ y ∈ U)) ↦ by
          rcases hxy with rfl | ⟨hx, hy⟩; exacts [rfl, by simp only [hx, hy, ↓reduceDIte]])
      invFun := Sum.elim (fun _ ↦ Quot.mk (collapseSetoid U) v₀.1)
        (fun x ↦ Quot.mk (collapseSetoid U) x.1)
      left_inv := fun q ↦ by
        rcases Quot.exists_rep q with ⟨x, rfl⟩
        by_cases hx : x ∈ U
        · simp only [hx, ↓reduceDIte, Sum.elim_inl]; exact Quot.sound (Or.inr ⟨v₀.2, hx⟩)
        · simp only [hx, ↓reduceDIte, Sum.elim_inr]
      right_inv := by rintro (⟨⟩ | ⟨x, hx⟩); exacts [by simp [v₀.2], by simp [hx]] }
  have hcard1 : Fintype.card (Quot (collapseSetoid U)) = 1 + Fintype.card {x : V // x ∉ U} := by
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit]
  have hcard2 : Fintype.card V = Fintype.card U + Fintype.card {x : V // x ∉ U} := by
    have he2 : V ≃ U ⊕ {x : V // x ∉ U} :=
      { toFun := fun x ↦ if hx : x ∈ U then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun x ↦ by by_cases hx : x ∈ U <;> simp [hx]
        right_inv := by rintro (⟨x, hx⟩ | ⟨x, hx⟩) <;> simp [hx] }
    rw [Fintype.card_congr he2, Fintype.card_sum]
  have : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨v₀⟩
  omega

private theorem exists_local_forest_and_spanning_tree {V : Type*} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} (C : S.Subgraph) [Fintype C.verts] (hC : C.coe.Connected)
    (A : Finset (Sym2 V)) :
    ∃ J T_C : Finset (Sym2 V),
      J ⊆ A ∩ subgraphEdgeFinset C ∧ J ⊆ T_C ∧ (T_C : Set (Sym2 V)) ⊆ C.edgeSet ∧
      T_C.card + 1 = Fintype.card C.verts ∧
      componentCount J = componentCount (A ∩ subgraphEdgeFinset C) ∧
      (∀ a b : V, a ∈ C.verts → b ∈ C.verts → (edgeSubgraph T_C).Reachable a b) := by
  classical
  let AC : Finset (Sym2 V) := A ∩ subgraphEdgeFinset C
  let H_C : SimpleGraph C.verts := (edgeSubgraph AC).induce C.verts
  obtain ⟨J_g, hJH, hJacyc, hJreach⟩ := H_C.exists_isAcyclic_reachable_eq_le
  have hHC_le : H_C ≤ C.coe := fun u v huv ↦
    mem_subgraphEdgeFinset_iff.mp (Finset.mem_inter.mp huv.1).2
  obtain ⟨T_g, hJT, hTC_le, hTtree⟩ :=
    hC.exists_isTree_le_of_le_of_isAcyclic (hJH.trans hHC_le) hJacyc
  let emb : Sym2 C.verts ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let J : Finset (Sym2 V) := J_g.edgeFinset.map emb
  let T_C : Finset (Sym2 V) := T_g.edgeFinset.map emb
  have hJAC : J ⊆ AC := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    induction e' using Sym2.inductionOn with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, J_g.mem_edgeSet] at he'
    exact (hJH he').1
  have hJTC : J ⊆ T_C := Finset.map_subset_map.mpr (SimpleGraph.edgeFinset_mono hJT)
  have hTC_edge : (T_C : Set (Sym2 V)) ⊆ C.edgeSet := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he)
    induction e' using Sym2.inductionOn with | _ u v =>
    exact hTC_le (SimpleGraph.mem_edgeFinset.mp he')
  have hTC_card : T_C.card + 1 = Fintype.card C.verts := by
    rw [Finset.card_map]; exact hTtree.card_edgeFinset
  have hreach_eq : (edgeSubgraph J).Reachable = (edgeSubgraph AC).Reachable := by
    ext u v
    refine ⟨SimpleGraph.Reachable.mono (edgeSubgraph_mono hJAC), fun h ↦ ?_⟩
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons x y z hadj q ih =>
      have hxy : (edgeSubgraph J).Reachable x y := by
        rw [edgeSubgraph_adj] at hadj
        have hmemC : s(x, y) ∈ C.edgeSet :=
          mem_subgraphEdgeFinset_iff.mp (Finset.mem_inter.mp hadj.1).2
        have hx : x ∈ C.verts := C.mem_verts_of_mem_edge hmemC (Sym2.mem_mk_left x y)
        have hy : y ∈ C.verts := C.mem_verts_of_mem_edge hmemC (Sym2.mem_mk_right x y)
        have hHC_adj : H_C.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
        obtain ⟨pJ⟩ := (hJreach ▸ hHC_adj.reachable : J_g.Reachable ⟨x, hx⟩ ⟨y, hy⟩)
        refine ⟨pJ.map ⟨Subtype.val, fun {a b} hab ↦ ?_⟩⟩
        exact ⟨Finset.mem_map.mpr ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab,
          Sym2.map_mk _ a b⟩, fun h ↦ hab.ne (Subtype.ext h)⟩
      exact hxy.trans ih
  have hTC_reach : ∀ a b : V, a ∈ C.verts → b ∈ C.verts → (edgeSubgraph T_C).Reachable a b := by
    intro a b ha hb
    obtain ⟨pT⟩ := hTtree.connected ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨pT.map ⟨Subtype.val, fun {u v} huv ↦ ?_⟩⟩
    exact ⟨Finset.mem_map.mpr ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv,
      Sym2.map_mk _ u v⟩, fun h ↦ huv.ne (Subtype.ext h)⟩
  exact ⟨J, T_C, hJAC, hJTC, hTC_edge, hTC_card, componentCount_eq_of_reachable_eq hreach_eq,
    hTC_reach⟩

/-- Extending a local forest: given a connected graph `S` and a connected subgraph `C`, there
exists a fixed edge set `F ⊆ E(S) \ E(C)` of cardinality `|V(S)| - |V(C)|` such that
`rk(A ∩ E(C)) + |A ∩ F| ≤ rk(A)` for every edge set `A`. -/
theorem exists_extend_local_forest {V : Type*} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} (hS : S.Connected) (C : S.Subgraph) [Fintype C.verts]
    (hC : C.coe.Connected) :
    ∃ F : Finset (Sym2 V), (F : Set (Sym2 V)) ⊆ S.edgeSet ∧
      Disjoint F (subgraphEdgeFinset C) ∧
      F.card + Fintype.card C.verts = Fintype.card V ∧
      ∀ A : Finset (Sym2 V),
        graphicRank V (A ∩ subgraphEdgeFinset C) + (A ∩ F).card ≤ graphicRank V A := by
  classical
  let q : V → Quot (collapseSetoid C.verts) := Quot.mk (collapseSetoid C.verts)
  let S_Q : SimpleGraph (Quot (collapseSetoid C.verts)) := S.map q
  have hS_Q : S_Q.Connected := connected_map_of_surjective hS Quot.mk_surjective
  obtain ⟨T_Q, hTQ_le, hTQ_tree⟩ := hS_Q.exists_isTree_le
  have hfinQ : Finite (Quot (collapseSetoid C.verts)) :=
    Finite.of_surjective _ Quot.mk_surjective
  let _ : Fintype (Quot (collapseSetoid C.verts)) := Fintype.ofFinite _
  let _ : Fintype T_Q.edgeSet := Fintype.ofFinite _
  have h_ex : ∀ e ∈ T_Q.edgeFinset, ∃ x y : V,
      s(q x, q y) = e ∧ q x ≠ q y ∧ S.Adj x y := by
    intro e he
    have heS : e ∈ S_Q.edgeSet :=
      SimpleGraph.edgeSet_mono hTQ_le (SimpleGraph.mem_edgeFinset.mp he)
    rw [← e.out_eq, S_Q.mem_edgeSet, SimpleGraph.map_adj'] at heS
    obtain ⟨hne, x, y, hadj, hx, hy⟩ := heS
    refine ⟨x, y, ?_, ?_, hadj⟩
    · rw [hx, hy]; exact e.out_eq
    · rw [hx, hy]; exact hne
  let liftEdge : T_Q.edgeFinset → Sym2 V := fun e ↦
    let hx := Classical.choose (h_ex e.1 e.2)
    let hy := Classical.choose (Classical.choose_spec (h_ex e.1 e.2))
    s(hx, hy)
  have h_lift_spec : ∀ e : T_Q.edgeFinset,
      Sym2.map q (liftEdge e) = e.1 ∧ q (Classical.choose (h_ex e.1 e.2)) ≠
        q (Classical.choose (Classical.choose_spec (h_ex e.1 e.2))) ∧
      S.Adj (Classical.choose (h_ex e.1 e.2))
        (Classical.choose (Classical.choose_spec (h_ex e.1 e.2))) := by
    intro e
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (Classical.choose_spec (h_ex e.1 e.2))
    exact ⟨(Sym2.map_mk q _ _).trans h1, h2, h3⟩
  have h_lift_inj : Function.Injective liftEdge := by
    intro e₁ e₂ heq
    have hmap := congrArg (Sym2.map q) heq
    rw [(h_lift_spec e₁).1, (h_lift_spec e₂).1] at hmap
    exact Subtype.ext hmap
  let F : Finset (Sym2 V) := T_Q.edgeFinset.attach.image liftEdge
  have hF_edge : (F : Set (Sym2 V)) ⊆ S.edgeSet := by
    intro e he; obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp he; exact (h_lift_spec e').2.2
  have hF_disj : Disjoint F (subgraphEdgeFinset C) := by
    rw [Finset.disjoint_left]
    intro e heF heC
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp heF
    rw [mem_subgraphEdgeFinset_iff, C.mem_edgeSet] at heC
    exact (h_lift_spec e').2.1 (Quot.sound (Or.inr ⟨C.edge_vert heC, C.edge_vert heC.symm⟩))
  obtain ⟨v₀⟩ := hC.nonempty
  have hF_card : F.card + Fintype.card C.verts = Fintype.card V := by
    rw [Finset.card_image_of_injective _ h_lift_inj, Finset.card_attach]
    have hTQ_card := hTQ_tree.card_edgeFinset
    have hQ_card := card_quot_collapseSetoid C.verts v₀
    omega
  refine ⟨F, hF_edge, hF_disj, hF_card, fun A ↦ ?_⟩
  obtain ⟨J, T_C, hJAC, hJTC, hTC_edge, hTC_card, hcomp_eq, hTC_reach⟩ :=
    exists_local_forest_and_spanning_tree C hC A
  have hTC_disj : Disjoint T_C F := by
    rw [Finset.disjoint_left]
    intro e heT heF
    exact Finset.disjoint_left.mp hF_disj heF (mem_subgraphEdgeFinset_iff.mpr (hTC_edge heT))
  have h_loopless : ∀ K : Finset (Sym2 V), K ⊆ T_C ∪ F → ∀ e ∈ K, ¬e.IsDiag := by
    intro K hK e he
    rcases Finset.mem_union.mp (hK he) with heT | heF
    · exact S.not_isDiag_of_mem_edgeSet (e := e) (C.edgeSet_subset (hTC_edge heT))
    · exact S.not_isDiag_of_mem_edgeSet (e := e) (hF_edge heF)
  have h_tree_graph : (edgeSubgraph (T_C ∪ F)).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    refine ⟨?_, ?_⟩
    · have : Nonempty V := hS.nonempty
      refine SimpleGraph.Connected.mk fun u v ↦ ?_
      have hreachQ : ∀ a b : V, q a = q b → (edgeSubgraph (T_C ∪ F)).Reachable a b := by
        intro a b hab
        rcases (collapseSetoid_eq_iff C.verts a b).mp hab with rfl | ⟨ha, hb⟩
        · exact SimpleGraph.Reachable.rfl
        · exact (hTC_reach a b ha hb).mono (edgeSubgraph_mono Finset.subset_union_left)
      obtain ⟨pQ⟩ := hTQ_tree.connected (q u) (q v)
      have h_walk : ∀ (c₁ c₂ : Quot (collapseSetoid C.verts)) (pw : T_Q.Walk c₁ c₂)
          (x y : V), q x = c₁ → q y = c₂ → (edgeSubgraph (T_C ∪ F)).Reachable x y := by
        intro c₁ c₂ pw
        induction pw with
        | nil => intro x y hx hy; exact hreachQ x y (hx.trans hy.symm)
        | @cons c₁ c₂ c₃ hadj pw ih =>
          intro x y hx hy
          let e' : T_Q.edgeFinset := ⟨s(c₁, c₂), SimpleGraph.mem_edgeFinset.mpr hadj⟩
          let a := Classical.choose (h_ex e'.1 e'.2)
          let b := Classical.choose (Classical.choose_spec (h_ex e'.1 e'.2))
          have hab_adj : (edgeSubgraph (T_C ∪ F)).Adj a b :=
            (edgeSubgraph_adj (T_C ∪ F) a b).mpr
              ⟨Finset.mem_union_right T_C
                (Finset.mem_image.mpr ⟨e', Finset.mem_attach _ e', rfl⟩),
                fun h ↦ (h_lift_spec e').2.1 (congrArg q h)⟩
          have hqab : s(q a, q b) = s(c₁, c₂) := (h_lift_spec e').1
          rw [Sym2.eq_iff] at hqab
          rcases hqab with ⟨hqa, hqb⟩ | ⟨hqa, hqb⟩
          · exact (hreachQ x a (hx.trans hqa.symm)).trans
              (hab_adj.reachable.trans (ih b y hqb hy))
          · exact (hreachQ x b (hx.trans hqb.symm)).trans
              (hab_adj.symm.reachable.trans (ih a y hqa hy))
      exact h_walk (q u) (q v) pQ u v rfl rfl
    · rw [edgeSet_edgeSubgraph_of_loopless (h_loopless (T_C ∪ F) Subset.rfl),
        Set.ncard_coe_finset, Finset.card_union_of_disjoint hTC_disj]
      omega
  have hJ_sub : J ⊆ T_C ∪ F := hJTC.trans Finset.subset_union_left
  have hJ_rank : J.card = graphicRank V (A ∩ subgraphEdgeFinset C) := by
    rw [← graphicRank_eq_card_of_isAcyclic (h_loopless J hJ_sub)
      (h_tree_graph.isAcyclic.anti (edgeSubgraph_mono hJ_sub)),
      graphicRank_def, graphicRank_def, hcomp_eq]
  have hJF_sub : J ∪ (A ∩ F) ⊆ T_C ∪ F :=
    Finset.union_subset_union hJTC Finset.inter_subset_right
  have hle := card_le_graphicRank_of_isAcyclic
    (Finset.union_subset (hJAC.trans Finset.inter_subset_left) Finset.inter_subset_left)
    (h_loopless (J ∪ (A ∩ F)) hJF_sub)
    (h_tree_graph.isAcyclic.anti (edgeSubgraph_mono hJF_sub))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right Finset.inter_subset_right
    (Finset.disjoint_of_subset_left hJTC hTC_disj)), hJ_rank] at hle
  exact hle

/-- Extending a local forest using `C.spanningCoe.edgeFinset`. -/
theorem exists_extend_local_forest_spanningCoe {V : Type*} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} (hS : S.Connected) (C : S.Subgraph) [Fintype C.verts]
    [Fintype C.spanningCoe.edgeSet] (hC : C.coe.Connected) :
    ∃ F : Finset (Sym2 V), (F : Set (Sym2 V)) ⊆ S.edgeSet ∧
      Disjoint F C.spanningCoe.edgeFinset ∧
      F.card + Fintype.card C.verts = Fintype.card V ∧
      ∀ A : Finset (Sym2 V),
        graphicRank V (A ∩ C.spanningCoe.edgeFinset) + (A ∩ F).card ≤ graphicRank V A := by
  simpa only [← subgraphEdgeFinset_eq_spanningCoe_edgeFinset C] using
    exists_extend_local_forest hS C hC

/-- Extending a local forest without requiring an explicit `Fintype C.verts` instance. -/
theorem exists_extend_local_forest_natCard {V : Type*} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} (hS : S.Connected) (C : S.Subgraph) (hC : C.coe.Connected) :
    ∃ F : Finset (Sym2 V), (F : Set (Sym2 V)) ⊆ S.edgeSet ∧
      Disjoint F (subgraphEdgeFinset C) ∧
      F.card + Nat.card C.verts = Fintype.card V ∧
      ∀ A : Finset (Sym2 V),
        graphicRank V (A ∩ subgraphEdgeFinset C) + (A ∩ F).card ≤ graphicRank V A := by
  classical
  simpa only [Nat.card_eq_fintype_card] using exists_extend_local_forest hS C hC

/-! ## Section 4: Single-Edge Contraction $G / \{u, v\}$ -/

/-- The equivalence relation on vertices `V` identifying `u` and `v`. -/
def contractEdgeSetoid {V : Type*} (u v : V) : Setoid V where
  r x y := x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [Or.inl rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)]
      trans := by
        rintro x y z h1 h2
        rcases h1 with rfl | ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩ <;>
          rcases h2 with rfl | ⟨hyu', hzv⟩ | ⟨hyv', hzu⟩ <;>
          simp_all }

/-- Definitional characterization of the relation `(contractEdgeSetoid u v).r`. -/
@[simp]
theorem contractEdgeSetoid_iff {V : Type*} (u v x y : V) :
    (contractEdgeSetoid u v).r x y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) :=
  Iff.rfl

/-- Quotient equality in `Quot (contractEdgeSetoid u v)` expressed in terms of `u` and `v`. -/
@[simp]
theorem quot_mk_contractEdgeSetoid_eq_iff {V : Type*} (u v x y : V) :
    Quot.mk (contractEdgeSetoid u v) x = Quot.mk (contractEdgeSetoid u v) y ↔
      x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  change (Quotient.mk (contractEdgeSetoid u v) x = Quotient.mk (contractEdgeSetoid u v) y) ↔ _
  exact Quotient.eq (r := contractEdgeSetoid u v)

/-- The contracted pair `u` and `v` become equal in `Quot (contractEdgeSetoid u v)`. -/
theorem quot_mk_contractEdgeSetoid_self {V : Type*} (u v : V) :
    Quot.mk (contractEdgeSetoid u v) u = Quot.mk (contractEdgeSetoid u v) v :=
  Quot.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Decidability of `contractEdgeSetoid u v` when vertex equality is decidable. -/
instance instDecidableRelContractEdgeSetoid {V : Type*} [DecidableEq V] (u v : V) :
    DecidableRel (contractEdgeSetoid u v).r :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)))

/-- Decidable equality on `Quot (contractEdgeSetoid u v)`. -/
instance instDecidableEqQuotContractEdgeSetoid {V : Type*} [DecidableEq V] (u v : V) :
    DecidableEq (Quot (contractEdgeSetoid u v)) :=
  Quotient.decidableEq

/-- Finiteness of `Quot (contractEdgeSetoid u v)` when `V` is finite with decidable equality. -/
instance instFintypeQuotContractEdgeSetoid {V : Type*} [Fintype V] [DecidableEq V] (u v : V) :
    Fintype (Quot (contractEdgeSetoid u v)) :=
  Quotient.fintype (contractEdgeSetoid u v)

/-- The simple graph $G / \{u, v\}$ obtained by identifying `u` and `v` and removing self-loops
and parallel edges. -/
def contractEdgeGraph {V : Type*} (G : SimpleGraph V) (u v : V) :
    SimpleGraph (Quot (contractEdgeSetoid u v)) :=
  G.map (Quot.mk (contractEdgeSetoid u v))

/-- Definitional equality for `contractEdgeGraph G u v`. -/
theorem contractEdgeGraph_def {V : Type*} (G : SimpleGraph V) (u v : V) :
    contractEdgeGraph G u v = G.map (Quot.mk (contractEdgeSetoid u v)) := by
  unfold contractEdgeGraph; rfl

/-- Characterization of adjacency in the contracted graph `contractEdgeGraph G u v`. -/
@[simp]
theorem contractEdgeGraph_adj {V : Type*} (G : SimpleGraph V) (u v : V)
    (a b : Quot (contractEdgeSetoid u v)) :
    (contractEdgeGraph G u v).Adj a b ↔
      a ≠ b ∧ ∃ x y : V, Quot.mk (contractEdgeSetoid u v) x = a ∧
        Quot.mk (contractEdgeSetoid u v) y = b ∧ G.Adj x y := by
  rw [contractEdgeGraph_def, SimpleGraph.map_adj']; tauto

/-- Contracting two vertices of a connected graph yields a connected graph. -/
theorem contractEdgeGraph_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (u v : V) : (contractEdgeGraph G u v).Connected := by
  rw [contractEdgeGraph_def]; exact connected_map_of_surjective hG Quot.mk_surjective

/-- Contracting two vertices in the same bipartition class preserves bipartiteness. -/
theorem contractEdgeGraph_isBipartiteWith {V : Type*} {G : SimpleGraph V} {B W : Set V}
    (hBW : G.IsBipartiteWith B W) {u v : V} (hu : u ∈ B) (hv : v ∈ B) :
    (contractEdgeGraph G u v).IsBipartiteWith
      (Quot.mk (contractEdgeSetoid u v) '' B)
      (Quot.mk (contractEdgeSetoid u v) '' W) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro z ⟨b, hb, hbz⟩ ⟨w, hw, hwz⟩
    rcases (quot_mk_contractEdgeSetoid_eq_iff u v b w).mp (hbz.trans hwz.symm) with
      rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact Set.disjoint_left.mp hBW.disjoint ‹_› ‹_›
  · intro a b hadj
    obtain ⟨_, x, y, rfl, rfl, hxy⟩ := (contractEdgeGraph_adj G u v a b).mp hadj
    rcases hBW.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    exacts [Or.inl ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, Or.inr ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩]

private theorem card_quot_contractEdgeSetoid {V : Type*} [Finite V] {u v : V} (hne : u ≠ v) :
    Nat.card (Quot (contractEdgeSetoid u v)) + 1 = Nat.card V := by
  classical
  let e : Quot (contractEdgeSetoid u v) ≃ {x : V // x ≠ v} :=
    { toFun := Quot.lift (fun x ↦ if h : x = v then ⟨u, hne⟩ else ⟨x, h⟩)
        (fun x y (hxy : x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) ↦ by
          rcases hxy with rfl | ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
          · rfl
          · simp [hxu, hyv, hne]
          · simp [hxv, hyu, hne])
      invFun := fun x ↦ Quot.mk (contractEdgeSetoid u v) x.1
      left_inv := fun q ↦ by
        rcases Quot.exists_rep q with ⟨x, rfl⟩
        by_cases hx : x = v <;> simp [hx]
      right_inv := fun ⟨x, hx⟩ ↦ by simp [hx] }
  have huniq : Nat.card {x : V // x = v} = 1 :=
    @Nat.card_unique _ ⟨⟨v, rfl⟩⟩ ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
  have hsum := Nat.card_congr (Equiv.sumCompl (fun x : V ↦ x = v))
  rw [Nat.card_sum, huniq] at hsum
  rw [Nat.card_congr e]
  simp only [ne_eq] at *
  omega

private theorem not_triangle_of_isAcyclic {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  have hpath : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc .nil)).IsPath := by
    simp only [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.IsPath.nil,
      SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false, not_or]
    exact ⟨⟨trivial, hbc.ne⟩, hab.ne, hac.ne⟩
  exact hbc.ne (hG.eq_snd_of_adj_start hpath hac (by simp)).symm

private theorem contractEdge_pair_eq_aux {V : Type*} [DecidableEq V] {F : Finset (Sym2 V)}
    (hF : (edgeSubgraph F).IsAcyclic) {u v a₁ b₁ a₂ b₂ : V}
    (hmem : s(u, v) ∈ F) (hne : u ≠ v)
    (he₁ : s(a₁, b₁) ∈ F.erase s(u, v)) (he₂ : s(a₂, b₂) ∈ F.erase s(u, v))
    (ha₁b₁ : a₁ ≠ b₁) (ha₂b₂ : a₂ ≠ b₂)
    (hq1 : Quot.mk (contractEdgeSetoid u v) a₁ = Quot.mk (contractEdgeSetoid u v) a₂)
    (hq2 : Quot.mk (contractEdgeSetoid u v) b₁ = Quot.mk (contractEdgeSetoid u v) b₂) :
    s(a₁, b₁) = s(a₂, b₂) := by
  rw [Finset.mem_erase] at he₁ he₂
  have huv_adj : (edgeSubgraph F).Adj u v := (edgeSubgraph_adj F u v).mpr ⟨hmem, hne⟩
  by_cases ha : a₁ = a₂
  · subst ha
    by_cases hb : b₁ = b₂
    · subst hb; rfl
    · exfalso
      have hadj1 : (edgeSubgraph F).Adj a₁ b₁ := (edgeSubgraph_adj F a₁ b₁).mpr ⟨he₁.2, ha₁b₁⟩
      have hadj2 : (edgeSubgraph F).Adj a₁ b₂ := (edgeSubgraph_adj F a₁ b₂).mpr ⟨he₂.2, ha₂b₂⟩
      rcases (quot_mk_contractEdgeSetoid_eq_iff u v b₁ b₂).mp hq2 |>.resolve_left hb with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [not_triangle_of_isAcyclic hF hadj1 hadj2 huv_adj,
        not_triangle_of_isAcyclic hF hadj1 hadj2 huv_adj.symm]
  · have hauv : (a₁ = u ∧ a₂ = v) ∨ (a₁ = v ∧ a₂ = u) :=
      (quot_mk_contractEdgeSetoid_eq_iff u v a₁ a₂).mp hq1 |>.resolve_left ha
    by_cases hb : b₁ = b₂
    · subst hb
      exfalso
      have hadj1 : (edgeSubgraph F).Adj b₁ a₁ :=
        (edgeSubgraph_adj F b₁ a₁).mpr ⟨Sym2.eq_swap ▸ he₁.2, ha₁b₁.symm⟩
      have hadj2 : (edgeSubgraph F).Adj b₁ a₂ :=
        (edgeSubgraph_adj F b₁ a₂).mpr ⟨Sym2.eq_swap ▸ he₂.2, ha₂b₂.symm⟩
      rcases hauv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [not_triangle_of_isAcyclic hF hadj1 hadj2 huv_adj,
        not_triangle_of_isAcyclic hF hadj1 hadj2 huv_adj.symm]
    · have hbuv : (b₁ = u ∧ b₂ = v) ∨ (b₁ = v ∧ b₂ = u) :=
        (quot_mk_contractEdgeSetoid_eq_iff u v b₁ b₂).mp hq2 |>.resolve_left hb
      exfalso
      rcases hauv with ⟨ha1, _⟩ | ⟨ha1, _⟩ <;> rcases hbuv with ⟨hb1, _⟩ | ⟨hb1, _⟩
      · exact ha₁b₁ (ha1.trans hb1.symm)
      · exact he₁.1 (by rw [ha1, hb1])
      · exact he₁.1 (by rw [ha1, hb1, Sym2.eq_swap])
      · exact ha₁b₁ (ha1.trans hb1.symm)

private theorem injOn_sym2Map_contractEdge_erase {V : Type*} [DecidableEq V]
    {F : Finset (Sym2 V)} (hF_diag : ∀ e ∈ F, ¬e.IsDiag) (hF : (edgeSubgraph F).IsAcyclic)
    {u v : V} (hmem : s(u, v) ∈ F) (hne : u ≠ v) :
    Set.InjOn (Sym2.map (Quot.mk (contractEdgeSetoid u v))) (F.erase s(u, v) : Set (Sym2 V)) := by
  intro e₁ he₁ e₂ he₂ heq
  rw [Finset.mem_coe] at he₁ he₂
  induction e₁ using Sym2.inductionOn with | _ a₁ b₁ =>
  induction e₂ using Sym2.inductionOn with | _ a₂ b₂ =>
  have ha₁b₁ : a₁ ≠ b₁ := fun h ↦ hF_diag s(a₁, b₁) (Finset.mem_of_mem_erase he₁) (by simp [h])
  have ha₂b₂ : a₂ ≠ b₂ := fun h ↦ hF_diag s(a₂, b₂) (Finset.mem_of_mem_erase he₂) (by simp [h])
  rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
  rcases heq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
  · exact contractEdge_pair_eq_aux hF hmem hne he₁ he₂ ha₁b₁ ha₂b₂ hq1 hq2
  · have he₂' : s(b₂, a₂) ∈ F.erase s(u, v) := Sym2.eq_swap (a := a₂) (b := b₂) ▸ he₂
    rw [Sym2.eq_swap (a := a₂) (b := b₂)]
    exact contractEdge_pair_eq_aux hF hmem hne he₁ he₂' ha₁b₁ ha₂b₂.symm hq1 hq2

private theorem reachable_edgeSubgraph_contractEdge_iff {V : Type*} [DecidableEq V]
    {F : Finset (Sym2 V)} {u v : V} (hmem : s(u, v) ∈ F) (hne : u ≠ v) (x y : V) :
    (edgeSubgraph ((F.erase s(u, v)).image
        (Sym2.map (Quot.mk (contractEdgeSetoid u v))))).Reachable
      (Quot.mk (contractEdgeSetoid u v) x) (Quot.mk (contractEdgeSetoid u v) y) ↔
      (edgeSubgraph F).Reachable x y := by
  let q := Quot.mk (contractEdgeSetoid u v)
  let F' := (F.erase s(u, v)).image (Sym2.map q)
  have hq_reach : ∀ a b : V, q a = q b → (edgeSubgraph F).Reachable a b := by
    intro a b hab
    rcases (quot_mk_contractEdgeSetoid_eq_iff u v a b).mp hab with rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact SimpleGraph.Reachable.rfl
    · rw [ha, hb]; exact ((edgeSubgraph_adj F u v).mpr ⟨hmem, hne⟩).reachable
    · rw [ha, hb]
      exact ((edgeSubgraph_adj F v u).mpr ⟨Sym2.eq_swap ▸ hmem, hne.symm⟩).reachable
  constructor
  · rintro ⟨p⟩
    have hwalk : ∀ (c₁ c₂ : Quot (contractEdgeSetoid u v)) (pw : (edgeSubgraph F').Walk c₁ c₂)
        (a b : V), q a = c₁ → q b = c₂ → (edgeSubgraph F).Reachable a b := by
      intro c₁ c₂ pw
      induction pw with
      | nil => intro a b ha hb; exact hq_reach a b (ha.trans hb.symm)
      | @cons c₁ c₂ c₃ hadj pw ih =>
        intro a b ha hb
        rw [edgeSubgraph_adj] at hadj
        obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hadj.1
        induction e using Sym2.inductionOn with | _ x₁ x₂ =>
        rw [Finset.mem_erase] at he
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        have hx12 : x₁ ≠ x₂ := by
          rintro rfl; exact hadj.2 (by rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
        have hadjF : (edgeSubgraph F).Adj x₁ x₂ := (edgeSubgraph_adj F x₁ x₂).mpr ⟨he.2, hx12⟩
        rcases heq with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · exact (hq_reach a x₁ (ha.trans hx1.symm)).trans (hadjF.reachable.trans (ih x₂ b hx2 hb))
        · exact (hq_reach a x₂ (ha.trans hx2.symm)).trans
            (hadjF.symm.reachable.trans (ih x₁ b hx1 hb))
    exact hwalk (q x) (q y) p x y rfl rfl
  · rintro ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons a b c hadj pw ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_cases hqab : Quot.mk (contractEdgeSetoid u v) a = Quot.mk (contractEdgeSetoid u v) b
      · rw [hqab]
      · rw [edgeSubgraph_adj] at hadj
        have hne_uv : s(a, b) ≠ s(u, v) := by
          intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            exact hqab (by rw [ha, hb, quot_mk_contractEdgeSetoid_self])
        have hadj' : (edgeSubgraph F').Adj (q a) (q b) := by
          rw [edgeSubgraph_adj]
          exact ⟨Finset.mem_image.mpr ⟨s(a, b), Finset.mem_erase.mpr ⟨hne_uv, hadj.1⟩,
            Sym2.map_mk q a b⟩, hqab⟩
        exact hadj'.reachable

/-- Contracting an edge `s(u, v)` of a loopless forest `F` produces an acyclic edge set `F'` of
cardinality `F.card - 1` on the quotient vertex type. -/
theorem contractEdge_isAcyclic_map {V : Type*} [Finite V] [DecidableEq V]
    {F : Finset (Sym2 V)} (hF_diag : ∀ e ∈ F, ¬e.IsDiag) (hF : (edgeSubgraph F).IsAcyclic)
    {u v : V} (hmem : s(u, v) ∈ F) (hne : u ≠ v) :
    let F' := (F.erase s(u, v)).image (Sym2.map (Quot.mk (contractEdgeSetoid u v)))
    F'.card = F.card - 1 ∧ (edgeSubgraph F').IsAcyclic := by
  have := Fintype.ofFinite V
  let q := Quot.mk (contractEdgeSetoid u v)
  let F' := (F.erase s(u, v)).image (Sym2.map q)
  have hinj := injOn_sym2Map_contractEdge_erase hF_diag hF hmem hne
  have hcardF' : F'.card = F.card - 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hmem]
  have hdiagF' : ∀ e' ∈ F', ¬e'.IsDiag := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    rw [Finset.mem_erase] at he
    induction e using Sym2.inductionOn with | _ a b =>
    have hab : a ≠ b := fun h ↦ hF_diag s(a, b) he.2 (by simp [h])
    rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
    intro hqab
    rcases (quot_mk_contractEdgeSetoid_eq_iff u v a b).mp hqab with hab' | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hab hab'
    · exact he.1 (by rw [ha, hb])
    · exact he.1 (by rw [ha, hb, Sym2.eq_swap])
  have hcomp_eq : Nat.card (edgeSubgraph F').ConnectedComponent = componentCount F := by
    rw [componentCount_eq_natCard]
    let eComp : (edgeSubgraph F').ConnectedComponent ≃ (edgeSubgraph F).ConnectedComponent :=
      { toFun := Quot.lift
          (Quot.lift (fun x ↦ (edgeSubgraph F).connectedComponentMk x)
            (fun x y hxy ↦ SimpleGraph.ConnectedComponent.sound
              ((reachable_edgeSubgraph_contractEdge_iff hmem hne x y).mp (by rw [Quot.sound hxy]))))
          (fun c₁ c₂ hc ↦ by
            rcases Quot.exists_rep c₁ with ⟨x, rfl⟩
            rcases Quot.exists_rep c₂ with ⟨y, rfl⟩
            exact SimpleGraph.ConnectedComponent.sound
              ((reachable_edgeSubgraph_contractEdge_iff hmem hne x y).mp hc))
        invFun := Quot.lift
          (fun x ↦ (edgeSubgraph F').connectedComponentMk (q x))
          (fun x y hxy ↦ SimpleGraph.ConnectedComponent.sound
            ((reachable_edgeSubgraph_contractEdge_iff hmem hne x y).mpr hxy))
        left_inv := fun comp ↦ comp.ind (fun c ↦ Quot.inductionOn c (fun _ ↦ rfl))
        right_inv := fun comp ↦ comp.ind (fun _ ↦ rfl) }
    exact Nat.card_congr eComp
  have hacycF' : (edgeSubgraph F').IsAcyclic := by
    refine isAcyclic_of_ncard_edgeSet_add_card_connectedComponent (edgeSubgraph F') ?_
    rw [edgeSet_edgeSubgraph_of_loopless hdiagF', Set.ncard_coe_finset, hcomp_eq]
    have hF_eq := componentCount_eq_card_sub_of_isAcyclic hF_diag hF
    have hQ_eq := card_quot_contractEdgeSetoid hne
    have hposF : 1 ≤ F.card := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
    rw [← Nat.card_eq_fintype_card] at hF_eq
    omega
  exact ⟨hcardF', hacycF'⟩

/-- Contracting an edge `s(u, v)` of a forest `F ⊆ G.edgeFinset` yields an acyclic edge set `F'`
of size `F.card - 1` contained in `(contractEdgeGraph G u v).edgeFinset`. -/
theorem contractEdge_isAcyclic_map_of_subset {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {u v : V}
    [Fintype (contractEdgeGraph G u v).edgeSet] {F : Finset (Sym2 V)}
    (hFG : F ⊆ G.edgeFinset) (hF : (edgeSubgraph F).IsAcyclic)
    (hmem : s(u, v) ∈ F) (hne : u ≠ v) :
    let F' := (F.erase s(u, v)).image (Sym2.map (Quot.mk (contractEdgeSetoid u v)))
    F'.card = F.card - 1 ∧ (edgeSubgraph F').IsAcyclic ∧
      F' ⊆ (contractEdgeGraph G u v).edgeFinset := by
  have hF_diag : ∀ e ∈ F, ¬e.IsDiag := fun e he ↦ G.not_isDiag_of_mem_edgeFinset (e := e) (hFG he)
  obtain ⟨hcard, hacyc⟩ := contractEdge_isAcyclic_map hF_diag hF hmem hne
  refine ⟨hcard, hacyc, fun e' he' ↦ ?_⟩
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
  rw [Finset.mem_erase] at he
  induction e using Sym2.inductionOn with | _ a b =>
  have hadj : G.Adj a b := (G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp (hFG he.2))
  have hne_q : Quot.mk (contractEdgeSetoid u v) a ≠ Quot.mk (contractEdgeSetoid u v) b := by
    intro hq
    rcases (quot_mk_contractEdgeSetoid_eq_iff u v a b).mp hq with hab | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hadj.ne hab
    · exact he.1 (by rw [ha, hb])
    · exact he.1 (by rw [ha, hb, Sym2.eq_swap])
  rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, contractEdgeGraph_adj]
  exact ⟨hne_q, a, b, rfl, rfl, hadj⟩

/-! ## Section 5: One-Point Union Rank Additivity -/

/-- The preimage of an edge finset `A : Finset (Sym2 V)` along the inclusion `U ↪ V`. -/
def inducedEdgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (U : Set V) [DecidablePred (· ∈ U)] (A : Finset (Sym2 V)) : Finset (Sym2 U) :=
  Finset.univ.filter (fun e ↦ Sym2.map Subtype.val e ∈ A)

/-- Definitional characterization of `inducedEdgeFinset U A` via `Finset.preimage`. -/
theorem inducedEdgeFinset_def {V : Type*} [Fintype V] [DecidableEq V]
    (U : Set V) [DecidablePred (· ∈ U)] (A : Finset (Sym2 V)) :
    inducedEdgeFinset U A =
      A.preimage (Sym2.map Subtype.val) (Sym2.map.injective Subtype.val_injective).injOn := by
  ext e
  simp only [inducedEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_preimage]

/-- Membership in `inducedEdgeFinset U A` for an arbitrary pair `e : Sym2 U`. -/
@[simp]
theorem mem_inducedEdgeFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {U : Set V} [DecidablePred (· ∈ U)] {A : Finset (Sym2 V)} {e : Sym2 U} :
    e ∈ inducedEdgeFinset U A ↔ Sym2.map Subtype.val e ∈ A := by
  simp only [inducedEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership in `inducedEdgeFinset U A` for an unordered pair `s(x, y)`. -/
theorem mk_mem_inducedEdgeFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {U : Set V} [DecidablePred (· ∈ U)] {A : Finset (Sym2 V)} {x y : U} :
    s(x, y) ∈ inducedEdgeFinset U A ↔ s((x : V), (y : V)) ∈ A := by
  simp only [mem_inducedEdgeFinset_iff, Sym2.map_mk]

private theorem adj_left_of_onePointUnion {V : Type*} [DecidableEq V]
    {V₁ V₂ : Set V} {c : V} (hInter : V₁ ∩ V₂ = {c})
    {A₁ A₂ : Finset (Sym2 V)}
    (hA₁ : ∀ e ∈ A₁, ∀ v ∈ e, v ∈ V₁) (hA₂ : ∀ e ∈ A₂, ∀ v ∈ e, v ∈ V₂)
    {x y : V} (hx : x ∈ V₁) (hne_c : x ≠ c) (hadj : (edgeSubgraph (A₁ ∪ A₂)).Adj x y) :
    s(x, y) ∈ A₁ ∧ y ∈ V₁ := by
  have hadj' := (edgeSubgraph_adj (A₁ ∪ A₂) x y).mp hadj
  have hmemA₁ : s(x, y) ∈ A₁ := by
    rcases Finset.mem_union.mp hadj'.1 with h1 | h2
    · exact h1
    · have hx2 : x ∈ V₂ := hA₂ s(x, y) h2 x (Sym2.mem_mk_left x y)
      exact absurd (Set.mem_singleton_iff.mp (hInter ▸ Set.mem_inter hx hx2)) hne_c
  exact ⟨hmemA₁, hA₁ s(x, y) hmemA₁ y (Sym2.mem_mk_right x y)⟩

private theorem walk_to_cut_in_part_aux {V : Type*} [Fintype V] [DecidableEq V]
    {V₁ V₂ : Set V} [DecidablePred (· ∈ V₁)]
    {c : V} (hInter : V₁ ∩ V₂ = {c})
    {A₁ A₂ : Finset (Sym2 V)}
    (hA₁ : ∀ e ∈ A₁, ∀ v ∈ e, v ∈ V₁) (hA₂ : ∀ e ∈ A₂, ∀ v ∈ e, v ∈ V₂)
    {x z : V} (p : (edgeSubgraph (A₁ ∪ A₂)).Walk x z)
    (hx : x ∈ V₁) (hp : p.IsPath) (hzc : z = c) :
    (edgeSubgraph (inducedEdgeFinset V₁ A₁)).Reachable ⟨x, hx⟩
      ⟨c, (hInter ▸ Set.mem_singleton c : c ∈ V₁ ∩ V₂).1⟩ := by
  induction p with
  | nil => subst hzc; exact SimpleGraph.Reachable.rfl
  | @cons x y z' hadj q ih =>
    subst hzc
    have hne_c : x ≠ z' := by
      rintro rfl
      exact ((SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp).2 q.end_mem_support
    obtain ⟨hmemA₁, hy⟩ := adj_left_of_onePointUnion hInter hA₁ hA₂ hx hne_c hadj
    have hadj₁ : (edgeSubgraph (inducedEdgeFinset V₁ A₁)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      rw [edgeSubgraph_adj, mk_mem_inducedEdgeFinset_iff]
      exact ⟨hmemA₁, fun h ↦ hadj.ne (congrArg Subtype.val h)⟩
    exact hadj₁.reachable.trans (ih hy hp.of_cons rfl)

private theorem walk_avoiding_cut_in_part {V : Type*} [Fintype V] [DecidableEq V]
    {V₁ V₂ : Set V} [DecidablePred (· ∈ V₁)]
    {c : V} (hInter : V₁ ∩ V₂ = {c})
    {A₁ A₂ : Finset (Sym2 V)}
    (hA₁ : ∀ e ∈ A₁, ∀ v ∈ e, v ∈ V₁) (hA₂ : ∀ e ∈ A₂, ∀ v ∈ e, v ∈ V₂)
    {x z : V} (hx : x ∈ V₁) (hnr : ¬(edgeSubgraph (A₁ ∪ A₂)).Reachable x c)
    (p : (edgeSubgraph (A₁ ∪ A₂)).Walk x z) :
    ∃ hz : z ∈ V₁, (edgeSubgraph (inducedEdgeFinset V₁ A₁)).Reachable ⟨x, hx⟩ ⟨z, hz⟩ := by
  induction p with
  | nil => exact ⟨hx, SimpleGraph.Reachable.rfl⟩
  | @cons x y z hadj q ih =>
    have hne_c : x ≠ c := fun h ↦ hnr (h ▸ SimpleGraph.Reachable.rfl)
    obtain ⟨hmemA₁, hy⟩ := adj_left_of_onePointUnion hInter hA₁ hA₂ hx hne_c hadj
    have hnry : ¬(edgeSubgraph (A₁ ∪ A₂)).Reachable y c :=
      fun hry ↦ hnr (hadj.reachable.trans hry)
    obtain ⟨hz, hyz⟩ := ih hy hnry
    have hadj₁ : (edgeSubgraph (inducedEdgeFinset V₁ A₁)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      rw [edgeSubgraph_adj, mk_mem_inducedEdgeFinset_iff]
      exact ⟨hmemA₁, fun h ↦ hadj.ne (congrArg Subtype.val h)⟩
    exact ⟨hz, hadj₁.reachable.trans hyz⟩

private theorem reachable_induced_iff_of_onePointUnion {V : Type*} [Fintype V] [DecidableEq V]
    {V₁ V₂ : Set V} [DecidablePred (· ∈ V₁)]
    {c : V} (hInter : V₁ ∩ V₂ = {c})
    {A₁ A₂ : Finset (Sym2 V)}
    (hA₁ : ∀ e ∈ A₁, ∀ v ∈ e, v ∈ V₁) (hA₂ : ∀ e ∈ A₂, ∀ v ∈ e, v ∈ V₂)
    {x y : V} (hx : x ∈ V₁) (hy : y ∈ V₁) :
    (edgeSubgraph (inducedEdgeFinset V₁ A₁)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ ↔
      (edgeSubgraph (A₁ ∪ A₂)).Reachable x y := by
  let G := edgeSubgraph (A₁ ∪ A₂)
  constructor
  · rintro ⟨p⟩
    refine ⟨p.map ⟨Subtype.val, fun {a b} hab ↦ ?_⟩⟩
    rw [edgeSubgraph_adj, mk_mem_inducedEdgeFinset_iff] at hab
    exact (edgeSubgraph_adj (A₁ ∪ A₂) a.1 b.1).mpr
      ⟨Finset.mem_union_left A₂ hab.1, fun h ↦ hab.2 (Subtype.ext h)⟩
  · intro hxy
    by_cases hxc : G.Reachable x c
    · have hyc : G.Reachable y c := hxy.symm.trans hxc
      obtain ⟨px, hpx⟩ := hxc.exists_isPath
      obtain ⟨py, hpy⟩ := hyc.exists_isPath
      exact (walk_to_cut_in_part_aux hInter hA₁ hA₂ px hx hpx rfl).trans
        (walk_to_cut_in_part_aux hInter hA₁ hA₂ py hy hpy rfl).symm
    · obtain ⟨p⟩ := hxy
      obtain ⟨_, hreach⟩ := walk_avoiding_cut_in_part hInter hA₁ hA₂ hx hxc p
      exact hreach

private noncomputable def onePointUnionComponentEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (V₁ V₂ : Set V) [DecidablePred (· ∈ V₁)] [DecidablePred (· ∈ V₂)]
    (c : V) (hUnion : V₁ ∪ V₂ = Set.univ) (hInter : V₁ ∩ V₂ = {c})
    (A₁ A₂ : Finset (Sym2 V))
    (hA₁ : ∀ e ∈ A₁, ∀ v ∈ e, v ∈ V₁) (hA₂ : ∀ e ∈ A₂, ∀ v ∈ e, v ∈ V₂) :
    Option (edgeSubgraph (A₁ ∪ A₂)).ConnectedComponent ≃
      (edgeSubgraph (inducedEdgeFinset V₁ A₁)).ConnectedComponent ⊕
      (edgeSubgraph (inducedEdgeFinset V₂ A₂)).ConnectedComponent := by
  classical
  let G := edgeSubgraph (A₁ ∪ A₂)
  let G₁ := edgeSubgraph (inducedEdgeFinset V₁ A₁)
  let G₂ := edgeSubgraph (inducedEdgeFinset V₂ A₂)
  have hc₁ : c ∈ V₁ := (hInter ▸ Set.mem_singleton c : c ∈ V₁ ∩ V₂).1
  have hc₂ : c ∈ V₂ := (hInter ▸ Set.mem_singleton c : c ∈ V₁ ∩ V₂).2
  let C₀ : G.ConnectedComponent := G.connectedComponentMk c
  let C₁₀ : G₁.ConnectedComponent := G₁.connectedComponentMk ⟨c, hc₁⟩
  let C₂₀ : G₂.ConnectedComponent := G₂.connectedComponentMk ⟨c, hc₂⟩
  have hInter' : V₂ ∩ V₁ = {c} := Set.inter_comm V₂ V₁ ▸ hInter
  have hreach_comm : ∀ a b : V, (edgeSubgraph (A₂ ∪ A₁)).Reachable a b ↔ G.Reachable a b := by
    rw [Finset.union_comm A₂ A₁]; intro a b; rfl
  let ι₁ : G₁.ConnectedComponent → G.ConnectedComponent :=
    Quot.lift (fun x : V₁ ↦ G.connectedComponentMk x.1)
      (fun x y hxy ↦ SimpleGraph.ConnectedComponent.sound
        ((reachable_induced_iff_of_onePointUnion hInter hA₁ hA₂ x.2 y.2).mp hxy))
  let ι₂ : G₂.ConnectedComponent → G.ConnectedComponent :=
    Quot.lift (fun x : V₂ ↦ G.connectedComponentMk x.1)
      (fun x y hxy ↦ SimpleGraph.ConnectedComponent.sound
        ((hreach_comm x.1 y.1).mp
          ((reachable_induced_iff_of_onePointUnion hInter' hA₂ hA₁ x.2 y.2).mp hxy)))
  have hι₁_inj : Function.Injective ι₁ := fun a b hab ↦
    a.ind (fun x ↦ b.ind (fun y h ↦ SimpleGraph.ConnectedComponent.sound
      ((reachable_induced_iff_of_onePointUnion hInter hA₁ hA₂ x.2 y.2).mpr
        (SimpleGraph.ConnectedComponent.exact h)))) hab
  have hι₂_inj : Function.Injective ι₂ := fun a b hab ↦
    a.ind (fun x ↦ b.ind (fun y h ↦ SimpleGraph.ConnectedComponent.sound
      ((reachable_induced_iff_of_onePointUnion hInter' hA₂ hA₁ x.2 y.2).mpr
        ((hreach_comm x.1 y.1).mpr (SimpleGraph.ConnectedComponent.exact h))))) hab
  have h_disj : ∀ (a : G₁.ConnectedComponent) (b : G₂.ConnectedComponent),
      a ≠ C₁₀ → ι₁ a = ι₂ b → False := by
    intro a b ha hab
    induction a using SimpleGraph.ConnectedComponent.ind with | _ x =>
    induction b using SimpleGraph.ConnectedComponent.ind with | _ y =>
    have hxy : G.Reachable x.1 y.1 := SimpleGraph.ConnectedComponent.exact hab
    have hnr : ¬G.Reachable x.1 c := fun hxc ↦ ha (SimpleGraph.ConnectedComponent.sound
      ((reachable_induced_iff_of_onePointUnion hInter hA₁ hA₂ x.2 hc₁).mpr hxc))
    have hxy' : G.Reachable x.1 y.1 := hxy
    obtain ⟨p⟩ := hxy'
    obtain ⟨hy1, _⟩ := walk_avoiding_cut_in_part hInter hA₁ hA₂ x.2 hnr p
    have hy_eq : y.1 = c := Set.mem_singleton_iff.mp (hInter ▸ Set.mem_inter hy1 y.2)
    rw [hy_eq] at hxy
    exact hnr hxy
  have h_cover : ∀ C : G.ConnectedComponent,
      (∃ a : G₁.ConnectedComponent, ι₁ a = C) ∨ (∃ b : G₂.ConnectedComponent, ι₂ b = C) := by
    intro C
    obtain ⟨x, rfl⟩ := C.exists_rep
    rcases (hUnion ▸ Set.mem_univ x : x ∈ V₁ ∪ V₂) with hx1 | hx2
    · exact Or.inl ⟨G₁.connectedComponentMk ⟨x, hx1⟩, rfl⟩
    · exact Or.inr ⟨G₂.connectedComponentMk ⟨x, hx2⟩, rfl⟩
  have hι₁_c : ι₁ C₁₀ = C₀ := rfl
  have hι₂_c : ι₂ C₂₀ = C₀ := rfl
  let toFun : Option G.ConnectedComponent → G₁.ConnectedComponent ⊕ G₂.ConnectedComponent
    | none => Sum.inl C₁₀
    | some C =>
      if hC : C = C₀ then Sum.inr C₂₀
      else if h1 : ∃ a : G₁.ConnectedComponent, ι₁ a = C then Sum.inl (Classical.choose h1)
      else Sum.inr (Classical.choose ((h_cover C).resolve_left h1))
  let invFun : G₁.ConnectedComponent ⊕ G₂.ConnectedComponent → Option G.ConnectedComponent
    | Sum.inl a => if a = C₁₀ then none else some (ι₁ a)
    | Sum.inr b => some (ι₂ b)
  refine ⟨toFun, invFun, ?_, ?_⟩
  · rintro (_ | C)
    · simp [toFun, invFun]
    · by_cases hC : C = C₀
      · subst hC; simp [toFun, invFun, hι₂_c]
      · by_cases h1 : ∃ a : G₁.ConnectedComponent, ι₁ a = C
        · have ha_ne : Classical.choose h1 ≠ C₁₀ := fun heq ↦
            hC ((Classical.choose_spec h1).symm.trans (heq ▸ hι₁_c))
          simp [toFun, invFun, hC, h1, ha_ne, Classical.choose_spec h1]
        · have h2 := (h_cover C).resolve_left h1
          simp [toFun, invFun, hC, h1, Classical.choose_spec h2]
  · rintro (a | b)
    · by_cases ha : a = C₁₀
      · subst ha; simp [toFun, invFun]
      · have hne : ι₁ a ≠ C₀ := fun h ↦ ha (hι₁_inj (h.trans hι₁_c.symm))
        have h1 : ∃ a' : G₁.ConnectedComponent, ι₁ a' = ι₁ a := ⟨a, rfl⟩
        have hch : Classical.choose h1 = a := hι₁_inj (Classical.choose_spec h1)
        simp [toFun, invFun, ha, hne, h1, hch]
    · by_cases hb : b = C₂₀
      · subst hb; simp [toFun, invFun, hι₂_c]
      · have hne : ι₂ b ≠ C₀ := fun h ↦ hb (hι₂_inj (h.trans hι₂_c.symm))
        have h1 : ¬∃ a : G₁.ConnectedComponent, ι₁ a = ι₂ b := by
          rintro ⟨a, hab⟩
          by_cases ha : a = C₁₀
          · exact hne (hab.symm.trans (ha ▸ hι₁_c))
          · exact h_disj a b ha hab
        have h2 := (h_cover (ι₂ b)).resolve_left h1
        have hch : Classical.choose h2 = b := hι₂_inj (Classical.choose_spec h2)
        simp [toFun, invFun, hne, h1, hch]

/-- One-point union rank additivity: when `V₁ ∪ V₂ = Set.univ`, `V₁ ∩ V₂ = {c}`, every edge in
`A₁` has both endpoints in `V₁`, and every edge in `A₂` has both endpoints in `V₂`, the graphic
rank of `A₁ ∪ A₂` on `V` equals the sum of the graphic ranks of the induced edge sets on `V₁` and
`V₂`. -/
theorem graphicRank_onePointUnion {V : Type*} [Fintype V] [DecidableEq V]
    (V₁ V₂ : Set V) [DecidablePred (· ∈ V₁)] [DecidablePred (· ∈ V₂)]
    (c : V) (hUnion : V₁ ∪ V₂ = Set.univ) (hInter : V₁ ∩ V₂ = {c})
    (A₁ A₂ : Finset (Sym2 V))
    (hA₁ : ∀ e ∈ A₁, ∀ v ∈ e, v ∈ V₁) (hA₂ : ∀ e ∈ A₂, ∀ v ∈ e, v ∈ V₂) :
    graphicRank V (A₁ ∪ A₂) =
      graphicRank V₁ (inducedEdgeFinset V₁ A₁) + graphicRank V₂ (inducedEdgeFinset V₂ A₂) := by
  classical
  have hcomp : componentCount (A₁ ∪ A₂) + 1 =
      componentCount (inducedEdgeFinset V₁ A₁) + componentCount (inducedEdgeFinset V₂ A₂) := by
    rw [componentCount_eq_natCard, componentCount_eq_natCard, componentCount_eq_natCard]
    let optEquiv : Option (edgeSubgraph (A₁ ∪ A₂)).ConnectedComponent ≃
        (edgeSubgraph (A₁ ∪ A₂)).ConnectedComponent ⊕ Unit :=
      { toFun := fun x ↦ Option.elim x (Sum.inr ()) Sum.inl
        invFun := Sum.elim some (fun _ ↦ none)
        left_inv := by rintro (_ | _) <;> rfl
        right_inv := by rintro (_ | ⟨⟩) <;> rfl }
    have heq := Nat.card_congr
      (optEquiv.symm.trans (onePointUnionComponentEquiv V₁ V₂ c hUnion hInter A₁ A₂ hA₁ hA₂))
    have hunit : Nat.card Unit = 1 := Nat.card_unique
    rw [Nat.card_sum, Nat.card_sum, hunit] at heq
    exact heq
  have hvert : Fintype.card V + 1 = Fintype.card V₁ + Fintype.card V₂ := by
    have hunion_fin : V₁.toFinset ∪ V₂.toFinset = Finset.univ := by
      ext x; simpa using (hUnion ▸ Set.mem_univ x : x ∈ V₁ ∪ V₂)
    have hinter_fin : V₁.toFinset ∩ V₂.toFinset = {c} := by
      ext x; simpa using (by rw [hInter] : x ∈ V₁ ∩ V₂ ↔ x ∈ ({c} : Set V))
    have hcard_u := Finset.card_union_add_card_inter V₁.toFinset V₂.toFinset
    rw [hunion_fin, hinter_fin, Finset.card_univ, Finset.card_singleton,
      Set.toFinset_card, Set.toFinset_card] at hcard_u
    exact hcard_u
  have := componentCount_le_card (inducedEdgeFinset V₁ A₁)
  have := componentCount_le_card (inducedEdgeFinset V₂ A₂)
  rw [graphicRank_def, graphicRank_def, graphicRank_def]; omega

/-- One-point union rank additivity formulated with `Set.sym2` inclusions. -/
theorem graphicRank_onePointUnion_of_subset_sym2 {V : Type*} [Fintype V] [DecidableEq V]
    (V₁ V₂ : Set V) [DecidablePred (· ∈ V₁)] [DecidablePred (· ∈ V₂)]
    (c : V) (hUnion : V₁ ∪ V₂ = Set.univ) (hInter : V₁ ∩ V₂ = {c})
    (A₁ A₂ : Finset (Sym2 V))
    (hA₁ : (A₁ : Set (Sym2 V)) ⊆ V₁.sym2) (hA₂ : (A₂ : Set (Sym2 V)) ⊆ V₂.sym2) :
    graphicRank V (A₁ ∪ A₂) =
      graphicRank V₁ (inducedEdgeFinset V₁ A₁) + graphicRank V₂ (inducedEdgeFinset V₂ A₂) := by
  refine graphicRank_onePointUnion V₁ V₂ c hUnion hInter A₁ A₂ ?_ ?_
  · intro e he; induction e using Sym2.inductionOn with | _ a b =>
    have := Set.mk_mem_sym2_iff.mp (hA₁ he)
    intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> tauto
  · intro e he; induction e using Sym2.inductionOn with | _ a b =>
    have := Set.mk_mem_sym2_iff.mp (hA₂ he)
    intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> tauto

end Papers.arxiv_2609_19728
