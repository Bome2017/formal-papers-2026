module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeanne Clelland, Kristopher Tapp, "Bonsai:
   A class of effective methods for independent sampling of graph partitions", arXiv:2603.18347,
   https://arxiv.org/abs/2603.18347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18347.Defs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Tree Cutting, Gluing Bijection, and Quotient Multigraph Spanning-Tree Formulas

This module develops the core graph-theoretic machinery shared across Sections 3–4 and Appendix A
of Clelland and Tapp (`arXiv:2603.18347`):

1. **Component partitions under edge deletion** (`componentFinset`, `liftedComponentPartition`,
   `card_liftedComponentPartition_eq_card_add_one`,
   `card_connectedComponent_deleteEdges_singleton`): deleting `S ⊆ E(T)` from a finite tree `T`
   produces `|S| + 1` connected components, each inducing a tree.
2. **Master gluing/cutting bijection** (`gluedTree`, `restrictTreeToPart`,
   `quotientSpanningTreeOfCut`, `cutPairsWithPred`, `card_cutPairsWithPred`): for any connected
   partition `P` of `U`, spanning trees `T` of `G[U]` equipped with an edge cut `S ⊆ E(T)` whose
   components equal `P` biject with pairs `(Q, (T_D)_{D ∈ P})` of a spanning tree `Q` of `G / P`
   and spanning trees `T_D` of each `G[D]`.
3. **Quotient multigraph formulas** (Appendix A): exact closed forms for `C(A | B)`,
   `interEdgeCount` over unions, and `C(D₁ | D₂ | D₃) = e₁₂ e₁₃ + e₁₂ e₂₃ + e₁₃ e₂₃`.

## Main definitions

* `Papers.arxiv_2603_18347.componentFinset`
* `Papers.arxiv_2603_18347.liftedComponentPartition`
* `Papers.arxiv_2603_18347.restrictTreeToPart`
* `Papers.arxiv_2603_18347.gluedTree`
* `Papers.arxiv_2603_18347.quotientSpanningTreeOfCut`
* `Papers.arxiv_2603_18347.cutPairsWithPred`

## Main results

* `Papers.arxiv_2603_18347.card_liftedComponentPartition_eq_card_add_one`
* `Papers.arxiv_2603_18347.card_connectedComponent_deleteEdges_singleton`
* `Papers.arxiv_2603_18347.card_cutPairsWithPred`
* `Papers.arxiv_2603_18347.quotientSpanningTreeCount_pair`
* `Papers.arxiv_2603_18347.interEdgeCount_biUnion`
* `Papers.arxiv_2603_18347.quotientSpanningTreeCount_triple`
-/

public section

namespace Papers.arxiv_2603_18347

open scoped Graph

/-! ### Component Finsets and Tree Edge Deletion -/

section TreeEdgeDeletion

variable {V W : Type*}

/-- The vertex finset of a connected component `c` of a finite simple graph `H`. -/
noncomputable def componentFinset [Fintype W] (H : SimpleGraph W) (c : H.ConnectedComponent) :
    Finset W := by
  classical
  exact Finset.univ.filter fun v ↦ H.connectedComponentMk v = c

/-- Membership in `componentFinset H c`. -/
@[simp]
theorem mem_componentFinset [Fintype W] {H : SimpleGraph W} {c : H.ConnectedComponent} {v : W} :
    v ∈ componentFinset H c ↔ H.connectedComponentMk v = c := by
  classical
  simp [componentFinset]

/-- Every connected component finset is nonempty. -/
theorem componentFinset_nonempty [Fintype W] (H : SimpleGraph W) (c : H.ConnectedComponent) :
    (componentFinset H c).Nonempty := by
  obtain ⟨v, hv⟩ := c.nonempty_supp
  exact ⟨v, mem_componentFinset.mpr hv⟩

/-- Distinct connected components have disjoint vertex finsets. -/
theorem disjoint_componentFinset [Fintype W] {H : SimpleGraph W} {c₁ c₂ : H.ConnectedComponent}
    (hne : c₁ ≠ c₂) : Disjoint (componentFinset H c₁) (componentFinset H c₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_componentFinset] at hv₁ hv₂
  exact hne (hv₁.symm.trans hv₂)

/-- `componentFinset H` is injective on connected components. -/
theorem componentFinset_injective [Fintype W] (H : SimpleGraph W) :
    Function.Injective (componentFinset H) := by
  intro c₁ c₂ hEq
  obtain ⟨v, hv⟩ := componentFinset_nonempty H c₁
  have hv₂ : v ∈ componentFinset H c₂ := hEq ▸ hv
  rw [mem_componentFinset] at hv hv₂
  exact hv.symm.trans hv₂

/-- The finite set of all connected components of a finite simple graph `H`. -/
noncomputable def connectedComponentsFinset [Fintype W] (H : SimpleGraph W) :
    Finset H.ConnectedComponent := by
  classical
  exact Finset.univ.image H.connectedComponentMk

/-- Every connected component belongs to `connectedComponentsFinset H`. -/
@[simp]
theorem mem_connectedComponentsFinset [Fintype W] (H : SimpleGraph W) (c : H.ConnectedComponent) :
    c ∈ connectedComponentsFinset H := by
  classical
  obtain ⟨v, hv⟩ := c.nonempty_supp
  exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hv⟩

/-- The cardinality of `connectedComponentsFinset H` equals `Nat.card H.ConnectedComponent`. -/
theorem card_connectedComponentsFinset [Fintype W] (H : SimpleGraph W) :
    (connectedComponentsFinset H).card = Nat.card H.ConnectedComponent := by
  have hfin : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk fun c ↦ c.nonempty_supp
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  congr 1
  ext c
  simp

/-- The vertex set of `H` induced on a connected component finset is connected. -/
theorem connected_induce_componentFinset [Fintype W] (H : SimpleGraph W)
    (c : H.ConnectedComponent) :
    (H.induce (componentFinset H c : Set W)).Connected := by
  classical
  obtain ⟨v₀, hv₀⟩ := componentFinset_nonempty H c
  have : Nonempty (componentFinset H c : Set W) := ⟨⟨v₀, hv₀⟩⟩
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  have hreach : H.Reachable x.1 y.1 := by
    have hx : H.connectedComponentMk x.1 = c := mem_componentFinset.mp x.2
    have hy : H.connectedComponentMk y.1 = c := mem_componentFinset.mp y.2
    exact SimpleGraph.ConnectedComponent.exact (hx.trans hy.symm)
  obtain ⟨w⟩ := hreach
  have hw : ∀ z ∈ w.support, z ∈ (componentFinset H c : Set W) := by
    intro z hz
    rw [Finset.mem_coe, mem_componentFinset]
    have hxz : H.Reachable x.1 z := (w.takeUntil z hz).reachable
    exact (SimpleGraph.ConnectedComponent.sound hxz.symm).trans (mem_componentFinset.mp x.2)
  exact ⟨(w.induce (componentFinset H c : Set W) hw).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩

/-- The partition of a vertex subset `U ⊆ V` into the connected components of `T.deleteEdges S`,
lifted to `Finset V`. -/
noncomputable def liftedComponentPartition [DecidableEq V] {U : Finset V}
    (T : SimpleGraph (U : Set V)) (S : Set (Sym2 (U : Set V))) : Finset (Finset V) := by
  classical
  exact (connectedComponentsFinset (T.deleteEdges S)).image fun c ↦
    (componentFinset (T.deleteEdges S) c).image Subtype.val

/-- Membership characterization for `liftedComponentPartition`. -/
theorem mem_liftedComponentPartition [DecidableEq V] {U : Finset V}
    {T : SimpleGraph (U : Set V)} {S : Set (Sym2 (U : Set V))} {D : Finset V} :
    D ∈ liftedComponentPartition T S ↔
      ∃ c : (T.deleteEdges S).ConnectedComponent,
        (componentFinset (T.deleteEdges S) c).image Subtype.val = D := by
  classical
  simp [liftedComponentPartition]

/-- Lifting component finsets from `U` to `V` is injective on connected components. -/
theorem liftedComponent_injective [DecidableEq V] {U : Finset V}
    (T : SimpleGraph (U : Set V)) (S : Set (Sym2 (U : Set V))) :
    Function.Injective (fun c : (T.deleteEdges S).ConnectedComponent ↦
      (componentFinset (T.deleteEdges S) c).image Subtype.val) := by
  intro c₁ c₂ hEq
  dsimp only at hEq
  apply componentFinset_injective (T.deleteEdges S)
  ext x
  have hmem : x.1 ∈ (componentFinset (T.deleteEdges S) c₁).image Subtype.val ↔
      x.1 ∈ (componentFinset (T.deleteEdges S) c₂).image Subtype.val := by rw [hEq]
  simpa [Finset.mem_image, Subtype.val_injective.eq_iff] using hmem

/-- Every component of `T.deleteEdges S` lifts to a nonempty connected subset of `U`, forming a
connected partition of `U` in `G` whenever `T ≤ G.induce U`. -/
theorem isConnectedPartition_liftedComponentPartition [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {T : SimpleGraph (U : Set V)} (hTG : T ≤ G.induce (U : Set V))
    (S : Set (Sym2 (U : Set V))) :
    IsConnectedPartition G U (liftedComponentPartition T S) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨c, rfl⟩ := mem_liftedComponentPartition.mp hD
    exact (componentFinset_nonempty _ c).image Subtype.val
  · intro D₁ hD₁ D₂ hD₂ hne
    obtain ⟨c₁, rfl⟩ := mem_liftedComponentPartition.mp (Finset.mem_coe.mp hD₁)
    obtain ⟨c₂, rfl⟩ := mem_liftedComponentPartition.mp (Finset.mem_coe.mp hD₂)
    have hcne : c₁ ≠ c₂ := fun h ↦
      hne (congrArg (fun c ↦ (componentFinset (T.deleteEdges S) c).image Subtype.val) h)
    rw [Function.onFun, id_eq, Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [id_eq, Finset.mem_image] at hv₁ hv₂
    obtain ⟨x₁, hx₁, rfl⟩ := hv₁
    obtain ⟨x₂, hx₂, hxEq⟩ := hv₂
    have hsub : x₁ = x₂ := Subtype.ext hxEq.symm
    subst hsub
    exact Finset.disjoint_left.mp (disjoint_componentFinset hcne) hx₁ hx₂
  · ext v
    simp only [Finset.mem_biUnion, mem_liftedComponentPartition, id_eq]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, hv⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
      exact x.2
    · intro hv
      refine ⟨(componentFinset (T.deleteEdges S)
          ((T.deleteEdges S).connectedComponentMk ⟨v, hv⟩)).image Subtype.val,
        ⟨_, rfl⟩, Finset.mem_image.mpr ⟨⟨v, hv⟩, mem_componentFinset.mpr rfl, rfl⟩⟩
  · intro D hD
    obtain ⟨c, rfl⟩ := mem_liftedComponentPartition.mp hD
    have hconn := connected_induce_componentFinset (T.deleteEdges S) c
    set C := componentFinset (T.deleteEdges S) c
    let e : (C : Set (U : Set V)) ≃ ((C.image Subtype.val : Finset V) : Set V) :=
      { toFun := fun x ↦ ⟨x.1.1, by
          rw [Finset.mem_coe, Finset.mem_image]
          exact ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦
          have hy : y.1 ∈ U := by
            obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp y.2)
            exact hx ▸ x.2
          ⟨⟨y.1, hy⟩, by
            obtain ⟨x, hxC, hx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp y.2)
            have : x = ⟨y.1, hy⟩ := Subtype.ext hx
            exact this ▸ hxC⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    let hhom : ((T.deleteEdges S).induce (C : Set (U : Set V))) →g
        (G.induce ((C.image Subtype.val : Finset V) : Set V)) :=
      { toFun := e
        map_rel' := fun {a b} hab ↦ hTG (SimpleGraph.deleteEdges_le S hab) }
    have : Nonempty ((C.image Subtype.val : Finset V) : Set V) := ⟨e hconn.nonempty.some⟩
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    obtain ⟨w⟩ := hconn (e.symm x) (e.symm y)
    exact ⟨(w.map hhom).copy (e.apply_symm_apply x) (e.apply_symm_apply y)⟩

/-- Deleting `S ⊆ E(T)` from a finite tree `T` produces exactly `S.card + 1` connected
components. -/
theorem card_liftedComponentPartition_eq_card_add_one [DecidableEq V] {U : Finset V}
    {T : SimpleGraph (U : Set V)} (hT : T.IsTree) {S : Finset (Sym2 (U : Set V))}
    (hST : (S : Set (Sym2 (U : Set V))) ⊆ T.edgeSet) :
    (liftedComponentPartition T (S : Set (Sym2 (U : Set V)))).card = S.card + 1 := by
  classical
  have hinj := liftedComponent_injective T (S : Set (Sym2 (U : Set V)))
  rw [liftedComponentPartition, Finset.card_image_of_injective _ hinj,
    card_connectedComponentsFinset]
  have hacyc : (T.deleteEdges (S : Set (Sym2 (U : Set V)))).IsAcyclic :=
    hT.isAcyclic.anti (SimpleGraph.deleteEdges_le _)
  have h1 := hacyc.ncard_edgeSet_add_card_connectedComponent
  have h2 := hT.ncard_edgeSet_add_one
  have hdel : (T.deleteEdges (S : Set (Sym2 (U : Set V)))).edgeSet = T.edgeSet \ S :=
    T.edgeSet_deleteEdges _
  have hsub := Set.ncard_sdiff_add_ncard_of_subset hST (Set.toFinite T.edgeSet)
  rw [Set.ncard_coe_finset] at hsub
  rw [hdel] at h1
  omega

/-- Deleting a single edge `e ∈ E(T)` from a finite tree `T` leaves exactly `2` connected
components. -/
theorem card_connectedComponent_deleteEdges_singleton [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) {e : Sym2 W} (he : e ∈ T.edgeSet) :
    Nat.card (T.deleteEdges {e}).ConnectedComponent = 2 := by
  have hacyc : (T.deleteEdges {e}).IsAcyclic := hT.isAcyclic.anti (SimpleGraph.deleteEdges_le _)
  have h1 := hacyc.ncard_edgeSet_add_card_connectedComponent
  have h2 := hT.ncard_edgeSet_add_one
  have hdel : (T.deleteEdges {e}).edgeSet = T.edgeSet \ {e} := T.edgeSet_deleteEdges {e}
  have hsub := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr he)
    (Set.toFinite T.edgeSet)
  rw [Set.ncard_singleton] at hsub
  rw [hdel] at h1
  omega

/-- In a tree `T` with an edge `s(u, v)`, every connected component of `T.deleteEdges {s(u, v)}`
is either the component of `u` or the component of `v`, and these two components are distinct. -/
theorem connectedComponent_deleteEdges_singleton_eq_or [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) {u v : W} (huv : T.Adj u v) :
    let H := T.deleteEdges {s(u, v)}
    H.connectedComponentMk u ≠ H.connectedComponentMk v ∧
      ∀ c : H.ConnectedComponent,
        c = H.connectedComponentMk u ∨ c = H.connectedComponentMk v := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  intro H
  have hbr : T.IsBridge s(u, v) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv
  have hne : H.connectedComponentMk u ≠ H.connectedComponentMk v := fun hEq ↦
    (SimpleGraph.isBridge_iff.mp hbr) (SimpleGraph.ConnectedComponent.exact hEq)
  refine ⟨hne, fun c ↦ ?_⟩
  have hcard : (connectedComponentsFinset H).card = 2 := by
    rw [card_connectedComponentsFinset]
    exact card_connectedComponent_deleteEdges_singleton hT huv
  have hpair : ({H.connectedComponentMk u, H.connectedComponentMk v} :
      Finset H.ConnectedComponent) = connectedComponentsFinset H := by
    apply Finset.eq_of_subset_of_card_le
    · intro x _
      exact mem_connectedComponentsFinset H x
    · rw [Finset.card_pair hne, hcard]
  have hc : c ∈ ({H.connectedComponentMk u, H.connectedComponentMk v} :
      Finset H.ConnectedComponent) := hpair ▸ mem_connectedComponentsFinset H c
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hc

/-- For any edge `s(u, v)` of a finite tree `T`, the two component finsets of
`T.deleteEdges {s(u, v)}` are disjoint and their union is `Finset.univ`. -/
theorem union_componentFinset_deleteEdges_singleton [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {u v : W} (huv : T.Adj u v) :
    let H := T.deleteEdges {s(u, v)}
    Disjoint (componentFinset H (H.connectedComponentMk u))
        (componentFinset H (H.connectedComponentMk v)) ∧
      componentFinset H (H.connectedComponentMk u) ∪
        componentFinset H (H.connectedComponentMk v) = Finset.univ := by
  intro H
  obtain ⟨hne, hall⟩ := connectedComponent_deleteEdges_singleton_eq_or hT huv
  refine ⟨disjoint_componentFinset hne, ?_⟩
  ext w
  simp only [Finset.mem_union, mem_componentFinset, Finset.mem_univ, iff_true]
  exact hall (H.connectedComponentMk w)

/-- Deleting an edge set `S` from a tree `T` leaves each connected component inducing a tree. -/
theorem isTree_induce_componentFinset [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (S : Set (Sym2 W)) (c : (T.deleteEdges S).ConnectedComponent) :
    ((T.deleteEdges S).induce (componentFinset (T.deleteEdges S) c : Set W)).IsTree :=
  ⟨connected_induce_componentFinset (T.deleteEdges S) c,
    (hT.isAcyclic.anti (SimpleGraph.deleteEdges_le S)).induce _⟩

/-- Deleting `S ⊆ E(T)` from a tree `T` cannot leave any edge of `S` with both endpoints inside
the same connected component of `T.deleteEdges S`. -/
theorem not_mem_same_component_of_mem_deleteEdges {T : SimpleGraph W} (hT : T.IsTree)
    {S : Set (Sym2 W)} {u v : W} (huv : T.Adj u v) (hS : s(u, v) ∈ S) :
    (T.deleteEdges S).connectedComponentMk u ≠ (T.deleteEdges S).connectedComponentMk v := by
  intro hEq
  have hreach : (T.deleteEdges S).Reachable u v := SimpleGraph.ConnectedComponent.exact hEq
  have hreach' : (T.deleteEdges {s(u, v)}).Reachable u v :=
    hreach.mono (SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.mpr hS))
  have hbr : T.IsBridge s(u, v) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv
  exact (SimpleGraph.isBridge_iff.mp hbr) hreach'

end TreeEdgeDeletion

/-! ### Master Gluing and Cutting Bijection -/

section MasterBijection

variable {V : Type*}

/-- Restrict a graph `T` on `(U : Set V)` to a subset `D ⊆ U`. -/
def restrictTreeToPart {U D : Finset V} (hDU : D ⊆ U) (T : SimpleGraph (U : Set V)) :
    SimpleGraph (D : Set V) :=
  T.comap fun x ↦ ⟨x.1, hDU x.2⟩

@[simp]
theorem restrictTreeToPart_adj {U D : Finset V} (hDU : D ⊆ U) (T : SimpleGraph (U : Set V))
    (x y : (D : Set V)) :
    (restrictTreeToPart hDU T).Adj x y ↔ T.Adj ⟨x.1, hDU x.2⟩ ⟨y.1, hDU y.2⟩ := by
  rfl

/-- If `T` is a spanning tree of `G[U]` and `D` is a part of `liftedComponentPartition T S`,
then `restrictTreeToPart _ T` is a spanning tree of `G[D]`. -/
theorem isSpanningTree_restrictTreeToPart [DecidableEq V] {G : SimpleGraph V} {U D : Finset V}
    {T : SimpleGraph (U : Set V)} (hT : SimpleGraph.IsSpanningTree (G.induce (U : Set V)) T)
    {S : Set (Sym2 (U : Set V))} (hD : D ∈ liftedComponentPartition T S)
    (hDU : D ⊆ U) :
    SimpleGraph.IsSpanningTree (G.induce (D : Set V)) (restrictTreeToPart hDU T) := by
  classical
  refine ⟨fun x y hxy ↦ hT.1 hxy, ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := mem_liftedComponentPartition.mp hD
    have hconn := connected_induce_componentFinset (T.deleteEdges S) c
    have : Nonempty ((componentFinset (T.deleteEdges S) c).image Subtype.val : Set V) := by
      obtain ⟨x, hx⟩ := componentFinset_nonempty (T.deleteEdges S) c
      exact ⟨⟨x.1, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩⟩
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    have hxC : (⟨x.1, hDU x.2⟩ : (U : Set V)) ∈ componentFinset (T.deleteEdges S) c := by
      obtain ⟨a, ha, haEq⟩ := Finset.mem_image.mp x.2
      have : a = ⟨x.1, hDU x.2⟩ := Subtype.ext haEq
      exact this ▸ ha
    have hyC : (⟨y.1, hDU y.2⟩ : (U : Set V)) ∈ componentFinset (T.deleteEdges S) c := by
      obtain ⟨a, ha, haEq⟩ := Finset.mem_image.mp y.2
      have : a = ⟨y.1, hDU y.2⟩ := Subtype.ext haEq
      exact this ▸ ha
    obtain ⟨w⟩ := hconn ⟨⟨x.1, hDU x.2⟩, hxC⟩ ⟨⟨y.1, hDU y.2⟩, hyC⟩
    let f : ((T.deleteEdges S).induce
        (componentFinset (T.deleteEdges S) c : Set (U : Set V))) →g restrictTreeToPart hDU T :=
      { toFun := fun z ↦ ⟨z.1.1, Finset.mem_image.mpr ⟨z.1, z.2, rfl⟩⟩
        map_rel' := fun hab ↦ SimpleGraph.deleteEdges_le S hab }
    exact ⟨(w.map f).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
  · exact hT.2.isAcyclic.of_comap
      ⟨fun (x : (D : Set V)) ↦ (⟨x.1, hDU x.2⟩ : (U : Set V)),
        fun _ _ h ↦ Subtype.ext (congrArg (fun z : (U : Set V) ↦ z.1) h)⟩

/-- Glue a quotient spanning tree `Q` of `G / P` with piece spanning trees `piece D` of `G[D]`
for `D ∈ P` into a simple graph on `U`. -/
def gluedTree [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {P : Finset (Finset V)}
    (_hP : IsConnectedPartition G U P) (Q : Graph (Finset V) (Sym2 V))
    (piece : (D : P) → SimpleGraph (D.1 : Set V)) : SimpleGraph (U : Set V) where
  Adj x y :=
    (∃ (D : P) (hx : x.1 ∈ D.1) (hy : y.1 ∈ D.1), (piece D).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
      (x ≠ y ∧ s(x.1, y.1) ∈ E(Q))
  symm := ⟨by
    rintro x y (⟨D, hx, hy, hadj⟩ | ⟨hne, heQ⟩)
    · exact Or.inl ⟨D, hy, hx, hadj.symm⟩
    · exact Or.inr ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨by
    rintro x (⟨D, hx, _, hadj⟩ | ⟨hne, _⟩)
    · exact (piece D).loopless.irrefl ⟨x.1, hx⟩ hadj
    · exact hne rfl⟩

/-- The set of cut edges in `U` lifted from the edge set of a quotient spanning tree `Q`. -/
def liftedCutEdgeSet {U : Finset V} (Q : Graph (Finset V) (Sym2 V)) :
    Set (Sym2 (U : Set V)) :=
  { e : Sym2 (U : Set V) | Sym2.map Subtype.val e ∈ E(Q) }

/-- Membership in `liftedCutEdgeSet Q`. -/
@[simp]
theorem mem_liftedCutEdgeSet {U : Finset V} {Q : Graph (Finset V) (Sym2 V)}
    {e : Sym2 (U : Set V)} :
    e ∈ liftedCutEdgeSet (U := U) Q ↔ Sym2.map Subtype.val e ∈ E(Q) := by
  rfl

private lemma not_mem_edgeSet_quotient_of_same_part [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {P : Finset (Finset V)} (hP : IsConnectedPartition G U P)
    {Q : Graph (Finset V) (Sym2 V)}
    (hQ : Q.IsSpanningTree (quotientMultigraph G P hP.pairwiseDisjoint))
    {D : Finset V} (hDP : D ∈ P) {a b : V} (ha : a ∈ D) (hb : b ∈ D) :
    s(a, b) ∉ E(Q) := by
  intro heQ
  obtain ⟨D₁, D₂, hlink⟩ := Q.exists_isLink_of_mem_edgeSet heQ
  obtain ⟨hD₁, hD₂, hne, _, u, hu, v, hv, heq⟩ :=
    quotientMultigraph_isLink_iff.mp (hlink.mono hQ.le)
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 : D = D₁ := by
      by_contra h
      exact Finset.disjoint_left.mp (hP.pairwiseDisjoint hDP hD₁ h) ha hu
    have h2 : D = D₂ := by
      by_contra h
      exact Finset.disjoint_left.mp (hP.pairwiseDisjoint hDP hD₂ h) hb hv
    exact hne (h1.symm.trans h2)
  · have h1 : D = D₂ := by
      by_contra h
      exact Finset.disjoint_left.mp (hP.pairwiseDisjoint hDP hD₂ h) ha hv
    have h2 : D = D₁ := by
      by_contra h
      exact Finset.disjoint_left.mp (hP.pairwiseDisjoint hDP hD₁ h) hb hu
    exact hne (h2.symm.trans h1)

/-- Gluing a quotient spanning tree `Q` of `G / P` and spanning trees `piece D` of each `G[D]`
produces a spanning tree of `G[U]`. -/
theorem isSpanningTree_gluedTree [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {P : Finset (Finset V)} (hP : IsConnectedPartition G U P)
    {Q : Graph (Finset V) (Sym2 V)}
    (hQ : Q.IsSpanningTree (quotientMultigraph G P hP.pairwiseDisjoint))
    {piece : (D : P) → SimpleGraph (D.1 : Set V)}
    (hpiece : ∀ D : P, SimpleGraph.IsSpanningTree (G.induce (D.1 : Set V)) (piece D)) :
    SimpleGraph.IsSpanningTree (G.induce (U : Set V)) (gluedTree hP Q piece) := by
  classical
  set T := gluedTree hP Q piece
  have hQverts : V(Q) = (P : Set (Finset V)) := by
    rw [hQ.vertexSet_eq, quotientMultigraph_vertexSet]
  have hle : T ≤ G.induce (U : Set V) := by
    rintro x y (⟨D, hx, hy, hadj⟩ | ⟨_, heQ⟩)
    · exact (hpiece D).1 hadj
    · exact (hQ.le.edgeSet_mono.trans quotientMultigraph_edgeSet_subset) heQ
  have hPne : P.Nonempty := by
    obtain ⟨D, hD⟩ := hQ.isTree.nonempty
    exact ⟨D, Finset.mem_coe.mp (hQverts ▸ hD)⟩
  have hconn : T.Connected := by
    obtain ⟨D₀, hD₀⟩ := hPne
    obtain ⟨v₀, hv₀⟩ := hP.nonempty D₀ hD₀
    have : Nonempty (U : Set V) := ⟨⟨v₀, hP.subset_of_mem hD₀ hv₀⟩⟩
    have hwithin : ∀ (D : P) (a b : (U : Set V)), a.1 ∈ D.1 → b.1 ∈ D.1 → T.Reachable a b := by
      intro D a b ha hb
      obtain ⟨w⟩ := (hpiece D).2.connected ⟨a.1, ha⟩ ⟨b.1, hb⟩
      let f : piece D →g T :=
        { toFun := fun z ↦ ⟨z.1, hP.subset_of_mem D.2 z.2⟩
          map_rel' := fun {z₁ z₂} hz ↦ Or.inl ⟨D, z₁.2, z₂.2, hz⟩ }
      exact ⟨(w.map f).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    obtain ⟨Dx, ⟨hDx, hx⟩, _⟩ := hP.existsUnique_mem x.2
    obtain ⟨Dy, ⟨hDy, hy⟩, _⟩ := hP.existsUnique_mem y.2
    have hDxQ : Dx ∈ V(Q) := hQverts ▸ Finset.mem_coe.mpr hDx
    have hDyQ : Dy ∈ V(Q) := hQverts ▸ Finset.mem_coe.mpr hDy
    obtain ⟨w⟩ := (hQ.isTree.connected.reachable hDxQ hDyQ).exists_isPath
    suffices ∀ {D₁ D₂ : Finset V} (p : Q.Walk D₁ D₂) (hD₁ : D₁ ∈ P) (hD₂ : D₂ ∈ P)
        (a b : (U : Set V)), a.1 ∈ D₁ → b.1 ∈ D₂ → T.Reachable a b from
      this w hDx hDy x y hx hy
    intro D₁ D₂ p
    induction p with
    | nil =>
      intro hD₁ _ a b ha hb
      exact hwithin ⟨_, hD₁⟩ a b ha hb
    | @cons D₁ D' D₂ e hlink tail ih =>
      intro hD₁ hD₂ a b ha hb
      obtain ⟨_, hD', hneD, _, u, hu, v, hv, heq⟩ :=
        quotientMultigraph_isLink_iff.mp (hlink.mono hQ.le)
      let uU : (U : Set V) := ⟨u, hP.subset_of_mem hD₁ hu⟩
      let vU : (U : Set V) := ⟨v, hP.subset_of_mem hD' hv⟩
      have huv_ne : uU ≠ vU := fun hEq ↦ by
        have : u = v := congrArg Subtype.val hEq
        subst this
        exact Finset.disjoint_left.mp (hP.pairwiseDisjoint hD₁ hD' hneD) hu hv
      have hadj : T.Adj uU vU := Or.inr ⟨huv_ne, heq ▸ hlink.edge_mem⟩
      exact (hwithin ⟨D₁, hD₁⟩ a uU ha hu).trans (hadj.reachable.trans (ih hD' hD₂ vU b hv hb))
  refine ⟨hle, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩⟩
  let mapInt : (Σ D : P, (piece D).edgeFinset) → Sym2 (U : Set V) :=
    fun ⟨D, e⟩ ↦ Sym2.map (fun z : (D.1 : Set V) ↦ (⟨z.1, hP.subset_of_mem D.2 z.2⟩ : (U : Set V)))
      e.1
  have hQsubU : ∀ e ∈ E(Q), ∃ u : (U : Set V), ∃ v : (U : Set V),
      u ≠ v ∧ Sym2.map Subtype.val s(u, v) = e := by
    intro e heQ
    obtain ⟨D₁, D₂, hlink⟩ := Q.exists_isLink_of_mem_edgeSet heQ
    obtain ⟨hD₁, hD₂, hne, _, u, hu, v, hv, rfl⟩ :=
      quotientMultigraph_isLink_iff.mp (hlink.mono hQ.le)
    refine ⟨⟨u, hP.subset_of_mem hD₁ hu⟩, ⟨v, hP.subset_of_mem hD₂ hv⟩, ?_, rfl⟩
    intro hEq
    have : u = v := congrArg Subtype.val hEq
    subst this
    exact Finset.disjoint_left.mp (hP.pairwiseDisjoint hD₁ hD₂ hne) hu hv
  have hEqFin : T.edgeFinset =
      (Finset.univ.image mapInt) ∪
        (T.edgeFinset.filter fun e ↦ Sym2.map Subtype.val e ∈ E(Q)) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro (⟨D, hx, hy, hadj⟩ | ⟨hne, heQ⟩)
        · left
          refine ⟨⟨D, ⟨s(⟨x.1, hx⟩, ⟨y.1, hy⟩), SimpleGraph.mem_edgeFinset.mpr hadj⟩⟩, ?_⟩
          rfl
        · right
          exact ⟨Or.inr ⟨hne, heQ⟩, heQ⟩
      · rintro (⟨⟨D, ⟨e', he'⟩⟩, hmap⟩ | ⟨hTadj, _⟩)
        · induction e' using Sym2.ind with
          | _ a b =>
            have hadj : (piece D).Adj a b := SimpleGraph.mem_edgeFinset.mp he'
            change s((⟨a.1, hP.subset_of_mem D.2 a.2⟩ : (U : Set V)),
              ⟨b.1, hP.subset_of_mem D.2 b.2⟩) = s(x, y) at hmap
            rcases Sym2.eq_iff.mp hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · have ha' : a.1 = x.1 := congrArg Subtype.val ha
              have hb' : b.1 = y.1 := congrArg Subtype.val hb
              have hx : x.1 ∈ D.1 := ha' ▸ a.2
              have hy : y.1 ∈ D.1 := hb' ▸ b.2
              exact Or.inl ⟨D, hx, hy, by
                convert hadj using 1 <;> exact Subtype.ext (by simp [ha', hb'])⟩
            · have ha' : a.1 = y.1 := congrArg Subtype.val ha
              have hb' : b.1 = x.1 := congrArg Subtype.val hb
              have hx : x.1 ∈ D.1 := hb' ▸ b.2
              have hy : y.1 ∈ D.1 := ha' ▸ a.2
              exact Or.inl ⟨D, hx, hy, by
                convert hadj.symm using 1 <;> exact Subtype.ext (by simp [ha', hb'])⟩
        · exact hTadj
  have hdisjFin : Disjoint (Finset.univ.image mapInt)
      (T.edgeFinset.filter fun e ↦ Sym2.map Subtype.val e ∈ E(Q)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1
    simp only [Finset.mem_filter] at h2
    obtain ⟨⟨D, ⟨e', _⟩⟩, rfl⟩ := h1
    induction e' using Sym2.ind with
    | _ a b =>
      have heQ : s(a.1, b.1) ∈ E(Q) := h2.2
      exact not_mem_edgeSet_quotient_of_same_part hP hQ D.2 a.2 b.2 heQ
  have hmapIntInj : Function.Injective mapInt := by
    rintro ⟨D₁, ⟨e₁, he₁⟩⟩ ⟨D₂, ⟨e₂, he₂⟩⟩ hEq
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        change s((⟨a₁.1, hP.subset_of_mem D₁.2 a₁.2⟩ : (U : Set V)),
            ⟨b₁.1, hP.subset_of_mem D₁.2 b₁.2⟩) =
          s(⟨a₂.1, hP.subset_of_mem D₂.2 a₂.2⟩, ⟨b₂.1, hP.subset_of_mem D₂.2 b₂.2⟩) at hEq
        have hDEq : D₁ = D₂ := by
          apply Subtype.ext
          rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · have ha : a₁.1 = a₂.1 := congrArg Subtype.val h1
            by_contra hne
            exact Finset.disjoint_left.mp (hP.pairwiseDisjoint D₁.2 D₂.2 hne) a₁.2 (ha ▸ a₂.2)
          · have ha : a₁.1 = b₂.1 := congrArg Subtype.val h1
            by_contra hne
            exact Finset.disjoint_left.mp (hP.pairwiseDisjoint D₁.2 D₂.2 hne) a₁.2 (ha ▸ b₂.2)
        subst hDEq
        congr 1
        apply Subtype.ext
        change s(a₁, b₁) = s(a₂, b₂)
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact congrArg₂ (fun x y ↦ s(x, y))
            (Subtype.ext (congrArg (fun z : (U : Set V) ↦ z.1) h1))
            (Subtype.ext (congrArg (fun z : (U : Set V) ↦ z.1) h2))
        · rw [Sym2.eq_swap (a := a₂)]
          exact congrArg₂ (fun x y ↦ s(x, y))
            (Subtype.ext (congrArg (fun z : (U : Set V) ↦ z.1) h1))
            (Subtype.ext (congrArg (fun z : (U : Set V) ↦ z.1) h2))
  have hcardInt : (Finset.univ.image mapInt).card = ∑ D ∈ P, (D.card - 1) := by
    rw [Finset.card_image_of_injective _ hmapIntInj, Finset.card_univ, Fintype.card_sigma]
    rw [← Finset.sum_coe_sort P (fun D ↦ D.card - 1)]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    have hDtree := (hpiece D).2.card_edgeFinset
    have hcardD : Fintype.card (D.1 : Set V) = D.1.card := Fintype.card_coe D.1
    rw [hcardD] at hDtree
    rw [Fintype.card_coe]
    omega
  have hcardQ : (T.edgeFinset.filter fun e ↦ Sym2.map Subtype.val e ∈ E(Q)).card = P.card - 1 := by
    have hbij : (T.edgeFinset.filter fun e ↦ Sym2.map Subtype.val e ∈ E(Q)).card =
        E(Q).ncard := by
      have : Finite V(Q) := by rw [hQverts]; exact Finite.of_fintype _
      have _ : E(Q).Finite := hQ.isTree.finite_edgeSet
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_congr (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
      · intro e he
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      · intro e₁ e₂ _ _ hEq
        exact Sym2.map.injective Subtype.val_injective hEq
      · intro e heQ
        obtain ⟨u, v, huv, rfl⟩ := hQsubU e heQ
        refine ⟨s(u, v), ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet]
        exact ⟨Or.inr ⟨huv, heQ⟩, heQ⟩
    rw [hbij]
    have : Finite V(Q) := by rw [hQverts]; exact Finite.of_fintype _
    have hQtree := hQ.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [hQverts, Set.ncard_coe_finset] at hQtree
    omega
  have hsum : (∑ D ∈ P, (D.card - 1)) + P.card = U.card := by
    have h1 : ∑ D ∈ P, (D.card - 1 + 1) = ∑ D ∈ P, D.card := by
      refine Finset.sum_congr rfl fun D hD ↦ ?_
      have hpos : 1 ≤ D.card := Finset.card_pos.mpr (hP.nonempty D hD)
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
    rw [h1, ← hP.card_eq_sum]
  have hPpos : 1 ≤ P.card := Finset.card_pos.mpr hPne
  have hcardU : Fintype.card (U : Set V) = U.card := Fintype.card_coe U
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hEqFin,
    Finset.card_union_of_disjoint hdisjFin, hcardInt, hcardQ, Nat.card_eq_fintype_card, hcardU]
  omega

/-- Deleting the lifted edges of `Q` from `gluedTree hP Q piece` yields `P` as its component
partition. -/
theorem liftedComponentPartition_gluedTree [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {P : Finset (Finset V)} (hP : IsConnectedPartition G U P)
    {Q : Graph (Finset V) (Sym2 V)}
    (hQ : Q.IsSpanningTree (quotientMultigraph G P hP.pairwiseDisjoint))
    {piece : (D : P) → SimpleGraph (D.1 : Set V)}
    (hpiece : ∀ D : P, SimpleGraph.IsSpanningTree (G.induce (D.1 : Set V)) (piece D)) :
    liftedComponentPartition (gluedTree hP Q piece) (liftedCutEdgeSet Q) = P := by
  classical
  set T := gluedTree hP Q piece
  set H := T.deleteEdges (liftedCutEdgeSet Q)
  have hreach_iff : ∀ x y : (U : Set V),
      H.Reachable x y ↔ ∃ D ∈ P, x.1 ∈ D ∧ y.1 ∈ D := by
    intro x y
    constructor
    · rintro ⟨w⟩
      induction w with
      | @nil a =>
        obtain ⟨D, ⟨hDP, haD⟩, _⟩ := hP.existsUnique_mem a.2
        exact ⟨D, hDP, haD, haD⟩
      | @cons a b c hab _ ih =>
        obtain ⟨hTab, hnotQ⟩ := (SimpleGraph.deleteEdges_adj).mp hab
        have hsame : ∃ D ∈ P, a.1 ∈ D ∧ b.1 ∈ D := by
          rcases hTab with ⟨D, ha, hb, _⟩ | ⟨_, heQ⟩
          · exact ⟨D.1, D.2, ha, hb⟩
          · exact False.elim (hnotQ heQ)
        obtain ⟨D₁, hD₁, ha, hb₁⟩ := hsame
        obtain ⟨D₂, hD₂, hb₂, hc⟩ := ih
        have hEq : D₁ = D₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hP.pairwiseDisjoint hD₁ hD₂ hne) hb₁ hb₂
        exact ⟨D₁, hD₁, ha, hEq ▸ hc⟩
    · rintro ⟨D, hDP, hx, hy⟩
      obtain ⟨w⟩ := (hpiece ⟨D, hDP⟩).2.connected ⟨x.1, hx⟩ ⟨y.1, hy⟩
      let f : piece ⟨D, hDP⟩ →g H :=
        { toFun := fun z ↦ ⟨z.1, hP.subset_of_mem hDP z.2⟩
          map_rel' := fun {a b} hab ↦ by
            rw [SimpleGraph.deleteEdges_adj]
            exact ⟨Or.inl ⟨⟨D, hDP⟩, a.2, b.2, hab⟩,
              fun heQ ↦ not_mem_edgeSet_quotient_of_same_part hP hQ hDP a.2 b.2 heQ⟩ }
      exact ⟨(w.map f).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
  ext D
  rw [mem_liftedComponentPartition]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨x, hx⟩ := componentFinset_nonempty H c
    obtain ⟨D₀, ⟨hD₀, hxD₀⟩, _⟩ := hP.existsUnique_mem x.2
    have hEq : (componentFinset H c).image Subtype.val = D₀ := by
      ext v
      simp only [Finset.mem_image, mem_componentFinset]
      constructor
      · rintro ⟨y, hyc, rfl⟩
        have hxy : H.Reachable x y :=
          SimpleGraph.ConnectedComponent.exact ((mem_componentFinset.mp hx).trans hyc.symm)
        obtain ⟨D', hD', hxD', hyD'⟩ := (hreach_iff x y).mp hxy
        have hEqD : D' = D₀ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hP.pairwiseDisjoint hD' hD₀ hne) hxD' hxD₀
        exact hEqD ▸ hyD'
      · intro hv
        refine ⟨⟨v, hP.subset_of_mem hD₀ hv⟩, ?_, rfl⟩
        have hxy : H.Reachable x ⟨v, hP.subset_of_mem hD₀ hv⟩ :=
          (hreach_iff x _).mpr ⟨D₀, hD₀, hxD₀, hv⟩
        exact (SimpleGraph.ConnectedComponent.sound hxy.symm).trans (mem_componentFinset.mp hx)
    exact hEq ▸ hD₀
  · intro hDP
    obtain ⟨v₀, hv₀⟩ := hP.nonempty D hDP
    refine ⟨H.connectedComponentMk ⟨v₀, hP.subset_of_mem hDP hv₀⟩, ?_⟩
    ext v
    simp only [Finset.mem_image, mem_componentFinset]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨D', hD', hyD', hv₀D'⟩ := (hreach_iff y _).mp (SimpleGraph.ConnectedComponent.exact hy)
      have hEqD : D' = D := by
        by_contra hne
        exact Finset.disjoint_left.mp (hP.pairwiseDisjoint hD' hDP hne) hv₀D' hv₀
      exact hEqD ▸ hyD'
    · intro hv
      refine ⟨⟨v, hP.subset_of_mem hDP hv⟩, ?_, rfl⟩
      exact SimpleGraph.ConnectedComponent.sound ((hreach_iff _ _).mpr ⟨D, hDP, hv, hv₀⟩)

/-- Restricting `gluedTree hP Q piece` back to any part `D ∈ P` recovers `piece D`. -/
theorem restrictTreeToPart_gluedTree [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {P : Finset (Finset V)} (hP : IsConnectedPartition G U P)
    {Q : Graph (Finset V) (Sym2 V)}
    (hQ : Q.IsSpanningTree (quotientMultigraph G P hP.pairwiseDisjoint))
    {piece : (D : P) → SimpleGraph (D.1 : Set V)} (D : P) :
    restrictTreeToPart (hP.subset_of_mem D.2) (gluedTree hP Q piece) = piece D := by
  ext x y
  simp only [restrictTreeToPart_adj, gluedTree]
  constructor
  · rintro (⟨D', hx', hy', hadj⟩ | ⟨_, heQ⟩)
    · have hDEq : D' = D := by
        apply Subtype.ext
        by_contra hne
        exact Finset.disjoint_left.mp (hP.pairwiseDisjoint D'.2 D.2 hne) hx' x.2
      subst hDEq
      exact hadj
    · exact False.elim (not_mem_edgeSet_quotient_of_same_part hP hQ D.2 x.2 y.2 heQ)
  · intro hadj
    exact Or.inl ⟨D, x.2, y.2, hadj⟩

/-- Every edge of `liftedCutEdgeSet Q` lies in `(gluedTree hP Q piece).edgeSet`. -/
theorem liftedCutEdgeSet_subset_gluedTree [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {P : Finset (Finset V)} (hP : IsConnectedPartition G U P)
    {Q : Graph (Finset V) (Sym2 V)}
    (hQ : Q.IsSpanningTree (quotientMultigraph G P hP.pairwiseDisjoint))
    (piece : (D : P) → SimpleGraph (D.1 : Set V)) :
    liftedCutEdgeSet (U := U) Q ⊆ (gluedTree hP Q piece).edgeSet := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have heQ : s(x.1, y.1) ∈ E(Q) := he
    have hne : x ≠ y := by
      intro hEq
      subst hEq
      have heG : s(x.1, x.1) ∈ G.edgeSet :=
        (hQ.le.edgeSet_mono.trans quotientMultigraph_edgeSet_subset) heQ
      exact G.loopless.irrefl x.1 heG
    exact Or.inr ⟨hne, heQ⟩

/-- Given a spanning tree `T` of `G[U]` and cut edges `S ⊆ E(T)` whose deletion produces the
connected partition `P`, restrict `quotientMultigraph G P` to the lifted images of `S`. -/
def quotientSpanningTreeOfCut [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {P : Finset (Finset V)} (hP : IsConnectedPartition G U P)
    (S : Set (Sym2 (U : Set V))) : Graph (Finset V) (Sym2 V) :=
  (quotientMultigraph G P hP.pairwiseDisjoint).restrict (Sym2.map Subtype.val '' S)

private lemma image_cut_subset_quotient_edgeSet [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {P : Finset (Finset V)} (hP : IsConnectedPartition G U P)
    {T : SimpleGraph (U : Set V)} (hT : SimpleGraph.IsSpanningTree (G.induce (U : Set V)) T)
    {S : Set (Sym2 (U : Set V))} (hST : S ⊆ T.edgeSet)
    (hpart : liftedComponentPartition T S = P) :
    Sym2.map Subtype.val '' S ⊆ E(quotientMultigraph G P hP.pairwiseDisjoint) := by
  rintro _ ⟨e, heS, rfl⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hadjT : T.Adj x y := hST heS
    have hneComp := not_mem_same_component_of_mem_deleteEdges hT.2 hadjT heS
    set Dx := (componentFinset (T.deleteEdges S)
      ((T.deleteEdges S).connectedComponentMk x)).image Subtype.val
    set Dy := (componentFinset (T.deleteEdges S)
      ((T.deleteEdges S).connectedComponentMk y)).image Subtype.val
    have hDxP : Dx ∈ P := hpart ▸ mem_liftedComponentPartition.mpr ⟨_, rfl⟩
    have hDyP : Dy ∈ P := hpart ▸ mem_liftedComponentPartition.mpr ⟨_, rfl⟩
    have hneD : Dx ≠ Dy := fun hEq ↦ hneComp (liftedComponent_injective T S hEq)
    have hlink : (quotientMultigraph G P hP.pairwiseDisjoint).IsLink s(x.1, y.1) Dx Dy :=
      quotientMultigraph_isLink_iff.mpr
        ⟨hDxP, hDyP, hneD, hT.1 hadjT, x.1, Finset.mem_image.mpr ⟨x, by simp, rfl⟩,
          y.1, Finset.mem_image.mpr ⟨y, by simp, rfl⟩, rfl⟩
    exact hlink.edge_mem

/-- `quotientSpanningTreeOfCut hP S` is a spanning tree of `G / P` whenever `S ⊆ E(T)` cuts a
spanning tree `T` of `G[U]` into the partition `P`. -/
theorem isSpanningTree_quotientSpanningTreeOfCut [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {P : Finset (Finset V)} (hP : IsConnectedPartition G U P)
    {T : SimpleGraph (U : Set V)} (hT : SimpleGraph.IsSpanningTree (G.induce (U : Set V)) T)
    {S : Finset (Sym2 (U : Set V))} (hST : (S : Set (Sym2 (U : Set V))) ⊆ T.edgeSet)
    (hpart : liftedComponentPartition T (S : Set (Sym2 (U : Set V))) = P) :
    (quotientSpanningTreeOfCut hP (S : Set (Sym2 (U : Set V)))).IsSpanningTree
      (quotientMultigraph G P hP.pairwiseDisjoint) := by
  classical
  set M := quotientMultigraph G P hP.pairwiseDisjoint
  set Q := quotientSpanningTreeOfCut hP (S : Set (Sym2 (U : Set V)))
  have hQspan : Q ≤s M := M.restrict_isSpanningSubgraph _
  have hSsubM := image_cut_subset_quotient_edgeSet hP hT hST hpart
  have hEQ : E(Q) = Sym2.map Subtype.val '' (S : Set (Sym2 (U : Set V))) := by
    rw [show Q = M.restrict (Sym2.map Subtype.val '' (S : Set (Sym2 (U : Set V)))) from rfl,
      Graph.edgeSet_restrict, Set.inter_eq_right.mpr hSsubM]
  have hconn : Q.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    obtain ⟨v₀⟩ := hT.2.connected.nonempty
    obtain ⟨D₀, ⟨hD₀, _⟩, _⟩ := hP.existsUnique_mem v₀.2
    refine ⟨⟨D₀, by simpa [Q, quotientSpanningTreeOfCut] using hD₀⟩, fun A B hA hB ↦ ?_⟩
    have hAP : A ∈ P := by simpa [Q, quotientSpanningTreeOfCut] using hA
    have hBP : B ∈ P := by simpa [Q, quotientSpanningTreeOfCut] using hB
    obtain ⟨a, haA⟩ := hP.nonempty A hAP
    obtain ⟨b, hbB⟩ := hP.nonempty B hBP
    obtain ⟨w⟩ := hT.2.connected ⟨a, hP.subset_of_mem hAP haA⟩ ⟨b, hP.subset_of_mem hBP hbB⟩
    suffices ∀ {x y : (U : Set V)} (p : T.Walk x y) {Dx Dy : Finset V},
        Dx ∈ P → Dy ∈ P → x.1 ∈ Dx → y.1 ∈ Dy → Q.Reachable Dx Dy from
      this w hAP hBP haA hbB
    intro x y p
    induction p with
    | @nil u =>
      intro Dx Dy hDx hDy hx hy
      obtain ⟨D, _, huniq⟩ := hP.existsUnique_mem u.2
      have hEq : Dx = Dy := (huniq Dx ⟨hDx, hx⟩).trans (huniq Dy ⟨hDy, hy⟩).symm
      subst hEq
      exact Graph.Reachable.refl (by simpa [Q, quotientSpanningTreeOfCut] using hDx)
    | @cons x z y hxz tail ih =>
      intro Dx Dy hDx hDy hx hy
      obtain ⟨Dz, ⟨hDz, hz⟩, _⟩ := hP.existsUnique_mem z.2
      have hstep : Q.Reachable Dx Dz := by
        by_cases hEq : Dx = Dz
        · subst hEq
          exact Graph.Reachable.refl (by simpa [Q, quotientSpanningTreeOfCut] using hDx)
        · have hsS : s(x, z) ∈ (S : Set (Sym2 (U : Set V))) := by
            by_contra hnotS
            have hadjDel : (T.deleteEdges (S : Set _)).Adj x z :=
              (SimpleGraph.deleteEdges_adj).mpr ⟨hxz, hnotS⟩
            set C := (componentFinset (T.deleteEdges (S : Set _))
              ((T.deleteEdges (S : Set _)).connectedComponentMk x)).image Subtype.val
            have hCP : C ∈ P := hpart ▸ mem_liftedComponentPartition.mpr ⟨_, rfl⟩
            have hxC : x.1 ∈ C := Finset.mem_image.mpr ⟨x, by simp, rfl⟩
            have hzC : z.1 ∈ C := Finset.mem_image.mpr
              ⟨z, mem_componentFinset.mpr (SimpleGraph.ConnectedComponent.sound
                hadjDel.reachable.symm), rfl⟩
            obtain ⟨_, _, hux⟩ := hP.existsUnique_mem x.2
            obtain ⟨_, _, huz⟩ := hP.existsUnique_mem z.2
            have h1 : Dx = C := (hux Dx ⟨hDx, hx⟩).trans (hux C ⟨hCP, hxC⟩).symm
            have h2 : Dz = C := (huz Dz ⟨hDz, hz⟩).trans (huz C ⟨hCP, hzC⟩).symm
            exact hEq (h1.trans h2.symm)
          have hlinkQ : Q.IsLink s(x.1, z.1) Dx Dz :=
            ⟨⟨s(x, z), hsS, rfl⟩, quotientMultigraph_isLink_iff.mpr
              ⟨hDx, hDz, hEq, hT.1 hxz, x.1, hx, z.1, hz, rfl⟩⟩
          exact hlinkQ.reachable
      exact hstep.trans (ih hDz hDy hz hy)
  have : Finite V(Q) := by
    rw [hQspan.vertexSet_eq, quotientMultigraph_vertexSet]
    exact Finite.of_fintype _
  have : Finite E(Q) := by
    rw [hEQ]
    exact Set.Finite.to_subtype (Set.Finite.image _ (Finset.finite_toSet S))
  refine (Graph.isSpanningTree_def Q M).mpr
    ⟨hQspan, (Graph.isTree_iff_connected_and_ncard_vertexSet_eq).mpr ⟨hconn, ?_⟩⟩
  rw [hQspan.vertexSet_eq, quotientMultigraph_vertexSet, Set.ncard_coe_finset, hEQ,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    Set.ncard_coe_finset, ← hpart,
    card_liftedComponentPartition_eq_card_add_one hT.2 hST]

/-- Reconstructing `T` by gluing `quotientSpanningTreeOfCut hP S` and `restrictTreeToPart _ T`
recovers `T` identically. -/
theorem gluedTree_quotientSpanningTreeOfCut_restrict [DecidableEq V]
    {G : SimpleGraph V} {U : Finset V} {P : Finset (Finset V)}
    (hP : IsConnectedPartition G U P) {T : SimpleGraph (U : Set V)}
    (hT : SimpleGraph.IsSpanningTree (G.induce (U : Set V)) T)
    {S : Finset (Sym2 (U : Set V))} (hST : (S : Set (Sym2 (U : Set V))) ⊆ T.edgeSet)
    (hpart : liftedComponentPartition T (S : Set (Sym2 (U : Set V))) = P) :
    gluedTree hP (quotientSpanningTreeOfCut hP (S : Set (Sym2 (U : Set V))))
      (fun D ↦ restrictTreeToPart (hP.subset_of_mem D.2) T) = T := by
  classical
  ext x y
  simp only [gluedTree, restrictTreeToPart_adj]
  constructor
  · rintro (⟨_, _, _, hadj⟩ | ⟨_, heQ⟩)
    · exact hadj
    · rw [quotientSpanningTreeOfCut, Graph.edgeSet_restrict] at heQ
      obtain ⟨_, e, heS, hmap⟩ := heQ
      have heq : e = s(x, y) := Sym2.map.injective Subtype.val_injective hmap
      exact hST (heq ▸ heS)
  · intro hadj
    by_cases hS : s(x, y) ∈ (S : Set (Sym2 (U : Set V)))
    · right
      refine ⟨hadj.ne, ?_⟩
      rw [quotientSpanningTreeOfCut, Graph.edgeSet_restrict]
      exact ⟨image_cut_subset_quotient_edgeSet hP hT hST hpart ⟨s(x, y), hS, rfl⟩,
        s(x, y), hS, rfl⟩
    · left
      have hadjDel : (T.deleteEdges (S : Set _)).Adj x y :=
        (SimpleGraph.deleteEdges_adj).mpr ⟨hadj, hS⟩
      set C := (componentFinset (T.deleteEdges (S : Set _))
        ((T.deleteEdges (S : Set _)).connectedComponentMk x)).image Subtype.val
      have hCP : C ∈ P := hpart ▸ mem_liftedComponentPartition.mpr ⟨_, rfl⟩
      have hxC : x.1 ∈ C := Finset.mem_image.mpr ⟨x, by simp, rfl⟩
      have hyC : y.1 ∈ C := Finset.mem_image.mpr
        ⟨y, mem_componentFinset.mpr (SimpleGraph.ConnectedComponent.sound hadjDel.reachable.symm),
          rfl⟩
      exact ⟨⟨C, hCP⟩, hxC, hyC, hadj⟩

/-- The finite set of cut-tree pairs `(T, S)` where `T` is a spanning tree of `G[U]`, `S ⊆ E(T)`
cuts `T` into `P`, and every restricted piece tree `T|_D` satisfies `pred D`. -/
noncomputable def cutPairsWithPred [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {P : Finset (Finset V)} (hP : IsConnectedPartition G U P)
    (pred : (D : Finset V) → SimpleGraph (D : Set V) → Prop) :
    Finset (SimpleGraph (U : Set V) × Finset (Sym2 (U : Set V))) := by
  classical
  exact ((spanningTrees (G.induce (U : Set V))) ×ˢ
      ((G.induce (U : Set V)).edgeFinset.powerset)).filter fun p ↦
    (p.2 : Set (Sym2 (U : Set V))) ⊆ p.1.edgeSet ∧
      liftedComponentPartition p.1 (p.2 : Set (Sym2 (U : Set V))) = P ∧
      ∀ (D : Finset V) (hD : D ∈ P),
        pred D (restrictTreeToPart (hP.subset_of_mem hD) p.1)

/-- Membership characterization for `cutPairsWithPred`. -/
theorem mem_cutPairsWithPred [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {P : Finset (Finset V)} {hP : IsConnectedPartition G U P}
    {pred : (D : Finset V) → SimpleGraph (D : Set V) → Prop}
    {T : SimpleGraph (U : Set V)} {S : Finset (Sym2 (U : Set V))} :
    (T, S) ∈ cutPairsWithPred hP pred ↔
      SimpleGraph.IsSpanningTree (G.induce (U : Set V)) T ∧
      (S : Set (Sym2 (U : Set V))) ⊆ T.edgeSet ∧
      liftedComponentPartition T (S : Set (Sym2 (U : Set V))) = P ∧
      ∀ (D : Finset V) (hD : D ∈ P),
        pred D (restrictTreeToPart (hP.subset_of_mem hD) T) := by
  classical
  simp only [cutPairsWithPred, Finset.mem_filter, Finset.mem_product, mem_spanningTrees,
    Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hT, _⟩, hST, hpart, hpred⟩
    exact ⟨hT, hST, hpart, hpred⟩
  · rintro ⟨hT, hST, hpart, hpred⟩
    refine ⟨⟨hT, fun e he ↦ ?_⟩, hST, hpart, hpred⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact SimpleGraph.edgeSet_mono hT.1 (hST he)

/-- **Master Cutting/Gluing Counting Identity**: for any connected partition `P` of `U` and any
predicate `pred D` on spanning trees of `G[D]`, the number of cut-tree pairs `(T, S)` equals
`ST(G / P) * ∏ D ∈ P, #{T_D ∈ ST(G[D]) | pred D T_D}`. -/
theorem card_cutPairsWithPred [Fintype V] [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {P : Finset (Finset V)} (hP : IsConnectedPartition G U P)
    (pred : (D : Finset V) → SimpleGraph (D : Set V) → Prop)
    [∀ D, DecidablePred (pred D)] :
    (cutPairsWithPred hP pred).card =
      quotientSpanningTreeCount G P hP.pairwiseDisjoint *
        ∏ D ∈ P, ((inducedSpanningTrees G D).filter (pred D)).card := by
  classical
  let pieceFinset : (D : P) → Finset (SimpleGraph (D.1 : Set V)) :=
    fun D ↦ (inducedSpanningTrees G D.1).filter (pred D.1)
  have hRHS :
      quotientSpanningTreeCount G P hP.pairwiseDisjoint *
        ∏ D ∈ P, ((inducedSpanningTrees G D).filter (pred D)).card =
      ((quotientSpanningTrees G P hP.pairwiseDisjoint) ×ˢ
        (Fintype.piFinset pieceFinset)).card := by
    rw [Finset.card_product, Fintype.card_piFinset, quotientSpanningTreeCount_eq_card]
    congr 1
    exact (Finset.prod_coe_sort P fun D ↦ ((inducedSpanningTrees G D).filter (pred D)).card).symm
  rw [hRHS]
  refine Finset.card_bij
    (fun (p : SimpleGraph (U : Set V) × Finset (Sym2 (U : Set V))) _ ↦
      (quotientSpanningTreeOfCut hP (p.2 : Set (Sym2 (U : Set V))),
        fun D : P ↦ restrictTreeToPart (hP.subset_of_mem D.2) p.1))
    ?_ ?_ ?_
  · intro ⟨T, S⟩ hp
    obtain ⟨hT, hST, hpart, hpred⟩ := mem_cutPairsWithPred.mp hp
    rw [Finset.mem_product]
    refine ⟨mem_quotientSpanningTrees.mpr
        (isSpanningTree_quotientSpanningTreeOfCut hP hT hST hpart), ?_⟩
    rw [Fintype.mem_piFinset]
    intro D
    simp only [pieceFinset, Finset.mem_filter, mem_inducedSpanningTrees]
    have hDmem : D.1 ∈ liftedComponentPartition T (S : Set (Sym2 (U : Set V))) := by
      rw [hpart]; exact D.2
    exact ⟨isSpanningTree_restrictTreeToPart hT hDmem (hP.subset_of_mem D.2), hpred D.1 D.2⟩
  · intro ⟨T₁, S₁⟩ h₁ ⟨T₂, S₂⟩ h₂ hEq
    obtain ⟨hT₁, hST₁, hpart₁, _⟩ := mem_cutPairsWithPred.mp h₁
    obtain ⟨hT₂, hST₂, hpart₂, _⟩ := mem_cutPairsWithPred.mp h₂
    have hQEq : quotientSpanningTreeOfCut hP (S₁ : Set (Sym2 (U : Set V))) =
        quotientSpanningTreeOfCut hP (S₂ : Set (Sym2 (U : Set V))) :=
      congrArg Prod.fst hEq
    have hpieceEq : (fun D : P ↦ restrictTreeToPart (hP.subset_of_mem D.2) T₁) =
        (fun D : P ↦ restrictTreeToPart (hP.subset_of_mem D.2) T₂) :=
      congrArg Prod.snd hEq
    have hTEq : T₁ = T₂ := by
      calc T₁ = gluedTree hP (quotientSpanningTreeOfCut hP (S₁ : Set _))
              (fun D ↦ restrictTreeToPart (hP.subset_of_mem D.2) T₁) :=
            (gluedTree_quotientSpanningTreeOfCut_restrict hP hT₁ hST₁ hpart₁).symm
        _ = gluedTree hP (quotientSpanningTreeOfCut hP (S₂ : Set _))
              (fun D ↦ restrictTreeToPart (hP.subset_of_mem D.2) T₂) := by
            rw [hQEq, hpieceEq]
        _ = T₂ := gluedTree_quotientSpanningTreeOfCut_restrict hP hT₂ hST₂ hpart₂
    have hSEq : S₁ = S₂ := by
      have hE₁ : E(quotientSpanningTreeOfCut hP (S₁ : Set _)) =
          Sym2.map Subtype.val '' (S₁ : Set (Sym2 (U : Set V))) := by
        rw [quotientSpanningTreeOfCut, Graph.edgeSet_restrict,
          Set.inter_eq_right.mpr (image_cut_subset_quotient_edgeSet hP hT₁ hST₁ hpart₁)]
      have hE₂ : E(quotientSpanningTreeOfCut hP (S₂ : Set _)) =
          Sym2.map Subtype.val '' (S₂ : Set (Sym2 (U : Set V))) := by
        rw [quotientSpanningTreeOfCut, Graph.edgeSet_restrict,
          Set.inter_eq_right.mpr (image_cut_subset_quotient_edgeSet hP hT₂ hST₂ hpart₂)]
      have himg : Sym2.map Subtype.val '' (S₁ : Set (Sym2 (U : Set V))) =
          Sym2.map Subtype.val '' (S₂ : Set (Sym2 (U : Set V))) := by
        rw [← hE₁, ← hE₂, hQEq]
      exact Finset.coe_injective
        ((Set.image_injective.mpr (Sym2.map.injective Subtype.val_injective)) himg)
    exact Prod.ext hTEq hSEq
  · intro ⟨Q, piece⟩ hQp
    rw [Finset.mem_product, mem_quotientSpanningTrees, Fintype.mem_piFinset] at hQp
    obtain ⟨hQ, hpieceAll⟩ := hQp
    have hpiece : ∀ D : P, SimpleGraph.IsSpanningTree (G.induce (D.1 : Set V)) (piece D) :=
      fun D ↦ mem_inducedSpanningTrees.mp (Finset.mem_filter.mp (hpieceAll D)).1
    have hpred : ∀ D : P, pred D.1 (piece D) :=
      fun D ↦ (Finset.mem_filter.mp (hpieceAll D)).2
    set T := gluedTree hP Q piece
    set S : Finset (Sym2 (U : Set V)) :=
      (G.induce (U : Set V)).edgeFinset.filter fun e ↦ Sym2.map Subtype.val e ∈ E(Q)
    have hScoe : (S : Set (Sym2 (U : Set V))) = liftedCutEdgeSet (U := U) Q := by
      ext e
      simp only [S, Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        liftedCutEdgeSet, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro heQ
      induction e using Sym2.ind with
      | _ x y =>
        exact (hQ.le.edgeSet_mono.trans quotientMultigraph_edgeSet_subset) heQ
    have hT : SimpleGraph.IsSpanningTree (G.induce (U : Set V)) T :=
      isSpanningTree_gluedTree hP hQ hpiece
    have hST : (S : Set (Sym2 (U : Set V))) ⊆ T.edgeSet := by
      rw [hScoe]
      exact liftedCutEdgeSet_subset_gluedTree hP hQ piece
    have hpart : liftedComponentPartition T (S : Set (Sym2 (U : Set V))) = P := by
      rw [hScoe]
      exact liftedComponentPartition_gluedTree hP hQ hpiece
    refine ⟨(T, S), mem_cutPairsWithPred.mpr ⟨hT, hST, hpart, fun D hD ↦ ?_⟩, ?_⟩
    · rw [restrictTreeToPart_gluedTree hP hQ ⟨D, hD⟩]
      exact hpred ⟨D, hD⟩
    · apply Prod.ext
      · apply eq_of_isSpanningTree_quotient_edgeSet_eq
          (isSpanningTree_quotientSpanningTreeOfCut hP hT hST hpart) hQ
        rw [quotientSpanningTreeOfCut, Graph.edgeSet_restrict, hScoe]
        ext e
        simp only [Set.mem_inter_iff, Set.mem_image, liftedCutEdgeSet, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, _, heQ, rfl⟩
          exact heQ
        · intro heQ
          refine ⟨hQ.le.edgeSet_mono heQ, ?_⟩
          obtain ⟨D₁, D₂, hlink⟩ := Q.exists_isLink_of_mem_edgeSet heQ
          obtain ⟨hD₁, hD₂, _, _, u, hu, v, hv, rfl⟩ :=
            quotientMultigraph_isLink_iff.mp (hlink.mono hQ.le)
          exact ⟨s(⟨u, hP.subset_of_mem hD₁ hu⟩, ⟨v, hP.subset_of_mem hD₂ hv⟩), heQ, rfl⟩
      · funext D
        exact restrictTreeToPart_gluedTree hP hQ D

end MasterBijection

/-! ### Quotient Multigraph Pair and Triple Counting Formulas (Appendix A) -/

section QuotientFormulas

variable {V : Type*}

/-- For two disjoint nonempty subsets `A, B ⊆ V`, the number `C(A | B)` of spanning trees of the
2-vertex quotient multigraph equals the inter-edge count `interEdgeCount G A B` (Appendix A). -/
theorem quotientSpanningTreeCount_pair [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hAB : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hdisj : (({A, B} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id) :
    quotientSpanningTreeCount G {A, B} hdisj = interEdgeCount G A B := by
  classical
  have hne : A ≠ B := fun hEq ↦ by
    subst hEq
    obtain ⟨a, ha⟩ := hA
    exact Finset.disjoint_left.mp hAB ha ha
  set M := quotientMultigraph G {A, B} hdisj
  have hcardV : V(M).ncard = 2 := by
    rw [quotientMultigraph_vertexSet, Set.ncard_coe_finset, Finset.card_pair hne]
  have hEM : E(M) = (interEdges G A B : Set (Sym2 V)) := by
    ext e
    simp only [Finset.mem_coe, mem_interEdges]
    constructor
    · intro he
      obtain ⟨D₁, D₂, hlink⟩ := M.exists_isLink_of_mem_edgeSet he
      obtain ⟨h1, h2, h12, heG, u, hu, v, hv, rfl⟩ := quotientMultigraph_isLink_iff.mp hlink
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact False.elim (h12 rfl)
      · exact ⟨heG, u, hu, v, hv, rfl⟩
      · exact ⟨heG, v, hv, u, hu, Sym2.eq_swap⟩
      · exact False.elim (h12 rfl)
    · rintro ⟨heG, u, hu, v, hv, rfl⟩
      have hlink : M.IsLink s(u, v) A B :=
        quotientMultigraph_isLink_iff.mpr
          ⟨Finset.mem_insert_self A {B}, Finset.mem_insert_of_mem (Finset.mem_singleton_self B),
            hne, heG, u, hu, v, hv, rfl⟩
      exact hlink.edge_mem
  rw [quotientSpanningTreeCount_eq_card, interEdgeCount_eq_card]
  have hbij : (quotientSpanningTrees G {A, B} hdisj).card =
      ((interEdges G A B).image fun e ↦ ({e} : Finset (Sym2 V))).card := by
    refine Finset.card_bij (fun Q _ ↦ E(Q).toFinset) ?_ ?_ ?_
    · intro Q hQ
      rw [mem_quotientSpanningTrees] at hQ
      have : Finite V(Q) := by
        rw [hQ.vertexSet_eq, quotientMultigraph_vertexSet]
        exact Finite.of_fintype _
      have hEcard : E(Q).ncard = 1 := by
        have h := hQ.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
        rw [hQ.vertexSet_eq, hcardV] at h
        omega
      obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hEcard
      have heM : e ∈ E(M) := hQ.le.edgeSet_mono (he ▸ Set.mem_singleton e)
      rw [Finset.mem_image]
      refine ⟨e, Finset.mem_coe.mp (hEM ▸ heM), ?_⟩
      ext x
      simp [he]
    · intro Q₁ h₁ Q₂ h₂ hEq
      rw [mem_quotientSpanningTrees] at h₁ h₂
      apply eq_of_isSpanningTree_quotient_edgeSet_eq h₁ h₂
      have hcoe := congrArg (fun s : Finset (Sym2 V) ↦ (s : Set (Sym2 V))) hEq
      simpa only [Set.coe_toFinset] using hcoe
    · intro s hs
      rw [Finset.mem_image] at hs
      obtain ⟨e, heI, rfl⟩ := hs
      have heM : e ∈ E(M) := hEM ▸ Finset.mem_coe.mpr heI
      obtain ⟨heG, u, hu, v, hv, rfl⟩ := mem_interEdges.mp heI
      set Q := M.restrict ({s(u, v)} : Set (Sym2 V))
      have hQlink : Q.IsLink s(u, v) A B :=
        ⟨Set.mem_singleton _, quotientMultigraph_isLink_iff.mpr
          ⟨Finset.mem_insert_self A {B}, Finset.mem_insert_of_mem (Finset.mem_singleton_self B),
            hne, heG, u, hu, v, hv, rfl⟩⟩
      have hQconn : Q.Connected := by
        rw [Graph.connected_iff_forall_reachable]
        refine ⟨⟨A, by simp [Q, M]⟩, fun X Y hX hY ↦ ?_⟩
        simp only [Q, M, Graph.vertexSet_restrict, quotientMultigraph_vertexSet, Finset.mem_coe,
          Finset.mem_insert, Finset.mem_singleton] at hX hY
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact Graph.Reachable.refl (by simp [Q, M])
        · exact hQlink.reachable
        · exact hQlink.symm.reachable
        · exact Graph.Reachable.refl (by simp [Q, M])
      have hEQ : E(Q) = {s(u, v)} := by
        rw [Graph.edgeSet_restrict, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr heM)]
      have : Finite V(Q) := by
        rw [Graph.vertexSet_restrict, quotientMultigraph_vertexSet]
        exact Finite.of_fintype _
      have : Finite E(Q) := by rw [hEQ]; exact Set.Finite.to_subtype (Set.finite_singleton _)
      have hQtree : Q.IsSpanningTree M := by
        refine (Graph.isSpanningTree_def Q M).mpr ⟨M.restrict_isSpanningSubgraph _,
          (Graph.isTree_iff_connected_and_ncard_vertexSet_eq).mpr ⟨hQconn, ?_⟩⟩
        rw [Graph.vertexSet_restrict, hcardV, hEQ, Set.ncard_singleton]
      refine ⟨Q, mem_quotientSpanningTrees.mpr hQtree, ?_⟩
      ext x
      simp [hEQ]
  rw [hbij, Finset.card_image_of_injective _ Finset.singleton_injective]

/-- Inter-edge counts decompose additively over disjoint unions of districts (Appendix A). -/
theorem interEdgeCount_biUnion [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C₁ C₂ : Finset (Finset V)}
    (h₁ : (C₁ : Set (Finset V)).PairwiseDisjoint id)
    (h₂ : (C₂ : Set (Finset V)).PairwiseDisjoint id)
    (h₁₂ : Disjoint (C₁.biUnion id) (C₂.biUnion id)) :
    interEdgeCount G (C₁.biUnion id) (C₂.biUnion id) =
      ∑ D₁ ∈ C₁, ∑ D₂ ∈ C₂, interEdgeCount G D₁ D₂ := by
  classical
  have hbi : interEdges G (C₁.biUnion id) (C₂.biUnion id) =
      (C₁ ×ˢ C₂).biUnion fun p ↦ interEdges G p.1 p.2 := by
    ext e
    simp only [mem_interEdges, Finset.mem_biUnion, Finset.mem_product, id_eq]
    constructor
    · rintro ⟨heG, u, ⟨D₁, hD₁, hu⟩, v, ⟨D₂, hD₂, hv⟩, rfl⟩
      exact ⟨(D₁, D₂), ⟨hD₁, hD₂⟩, heG, u, hu, v, hv, rfl⟩
    · rintro ⟨⟨D₁, D₂⟩, ⟨hD₁, hD₂⟩, heG, u, hu, v, hv, rfl⟩
      exact ⟨heG, u, ⟨D₁, hD₁, hu⟩, v, ⟨D₂, hD₂, hv⟩, rfl⟩
  have hpairDisj : ((C₁ ×ˢ C₂ : Finset (Finset V × Finset V)) :
      Set (Finset V × Finset V)).PairwiseDisjoint fun p ↦ interEdges G p.1 p.2 := by
    rintro ⟨A₁, B₁⟩ hAB₁ ⟨A₂, B₂⟩ hAB₂ hne
    simp only [Finset.mem_coe, Finset.mem_product] at hAB₁ hAB₂
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨_, u₁, hu₁, v₁, hv₁, heq₁⟩ := mem_interEdges.mp he₁
    obtain ⟨_, u₂, hu₂, v₂, hv₂, heq₂⟩ := mem_interEdges.mp he₂
    have hsym : s(u₁, v₁) = s(u₂, v₂) := heq₁.symm.trans heq₂
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hA : A₁ = A₂ := by
        by_contra h
        exact Finset.disjoint_left.mp (h₁ hAB₁.1 hAB₂.1 h) hu₁ hu₂
      have hB : B₁ = B₂ := by
        by_contra h
        exact Finset.disjoint_left.mp (h₂ hAB₁.2 hAB₂.2 h) hv₁ hv₂
      exact hne (Prod.ext hA hB)
    · have hu₁C₁ : u₁ ∈ C₁.biUnion id := Finset.mem_biUnion.mpr ⟨A₁, hAB₁.1, hu₁⟩
      have hu₁C₂ : u₁ ∈ C₂.biUnion id := Finset.mem_biUnion.mpr ⟨B₂, hAB₂.2, hv₂⟩
      exact Finset.disjoint_left.mp h₁₂ hu₁C₁ hu₁C₂
  rw [interEdgeCount_eq_card, hbi,
    Finset.card_biUnion (fun a ha b hb hne ↦ hpairDisj ha hb hne), Finset.sum_product]
  simp only [interEdgeCount_eq_card]

/-- For three pairwise disjoint nonempty subsets `D₁, D₂, D₃ ⊆ V`, the number
`C(D₁ | D₂ | D₃)` of spanning trees of the 3-vertex quotient multigraph equals
`e₁₂ * e₁₃ + e₁₂ * e₂₃ + e₁₃ * e₂₃` (Appendix A, line 726). -/
theorem quotientSpanningTreeCount_triple [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D₁ D₂ D₃ : Finset V} (h₁ : D₁.Nonempty) (h₂ : D₂.Nonempty) (h₃ : D₃.Nonempty)
    (h₁₂ : Disjoint D₁ D₂) (h₁₃ : Disjoint D₁ D₃) (h₂₃ : Disjoint D₂ D₃)
    (hdisj : (({D₁, D₂, D₃} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id) :
    quotientSpanningTreeCount G {D₁, D₂, D₃} hdisj =
      interEdgeCount G D₁ D₂ * interEdgeCount G D₁ D₃ +
      interEdgeCount G D₁ D₂ * interEdgeCount G D₂ D₃ +
      interEdgeCount G D₁ D₃ * interEdgeCount G D₂ D₃ := by
  classical
  have hne₁₂ : D₁ ≠ D₂ := fun h ↦ by
    obtain ⟨a, ha⟩ := h₁; exact Finset.disjoint_left.mp h₁₂ ha (h ▸ ha)
  have hne₁₃ : D₁ ≠ D₃ := fun h ↦ by
    obtain ⟨a, ha⟩ := h₁; exact Finset.disjoint_left.mp h₁₃ ha (h ▸ ha)
  have hne₂₃ : D₂ ≠ D₃ := fun h ↦ by
    obtain ⟨a, ha⟩ := h₂; exact Finset.disjoint_left.mp h₂₃ ha (h ▸ ha)
  let P : Finset (Finset V) := {D₁, D₂, D₃}
  set M := quotientMultigraph G P hdisj
  have hcardV : V(M).ncard = 3 := by
    rw [quotientMultigraph_vertexSet, Set.ncard_coe_finset,
      Finset.card_insert_of_notMem (by simp [hne₁₂, hne₁₃]), Finset.card_pair hne₂₃]
  set E₁₂ := interEdges G D₁ D₂
  set E₁₃ := interEdges G D₁ D₃
  set E₂₃ := interEdges G D₂ D₃
  have hdisj12_13 : Disjoint E₁₂ E₁₃ := by
    rw [Finset.disjoint_left]
    intro e hA hB
    obtain ⟨_, u₁, hu₁, v₁, hv₁, heq₁⟩ := mem_interEdges.mp hA
    obtain ⟨_, u₂, hu₂, v₂, hv₂, heq₂⟩ := mem_interEdges.mp hB
    rcases Sym2.eq_iff.mp (heq₁.symm.trans heq₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp h₂₃ hv₁ hv₂
    · exact Finset.disjoint_left.mp h₁₃ hu₁ hv₂
  have hdisj12_23 : Disjoint E₁₂ E₂₃ := by
    rw [Finset.disjoint_left]
    intro e hA hB
    obtain ⟨_, u₁, hu₁, v₁, hv₁, heq₁⟩ := mem_interEdges.mp hA
    obtain ⟨_, u₂, hu₂, v₂, hv₂, heq₂⟩ := mem_interEdges.mp hB
    rcases Sym2.eq_iff.mp (heq₁.symm.trans heq₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp h₁₂ hu₁ hu₂
    · exact Finset.disjoint_left.mp h₁₃ hu₁ hv₂
  have hdisj13_23 : Disjoint E₁₃ E₂₃ := by
    rw [Finset.disjoint_left]
    intro e hA hB
    obtain ⟨_, u₁, hu₁, v₁, hv₁, heq₁⟩ := mem_interEdges.mp hA
    obtain ⟨_, u₂, hu₂, v₂, hv₂, heq₂⟩ := mem_interEdges.mp hB
    rcases Sym2.eq_iff.mp (heq₁.symm.trans heq₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp h₁₂ hu₁ hu₂
    · exact Finset.disjoint_left.mp h₂₃ hu₂ hv₁
  let pairSet : Finset (Sym2 V) → Finset (Sym2 V) → Finset (Finset (Sym2 V)) :=
    fun X Y ↦ (X ×ˢ Y).image fun p ↦ ({p.1, p.2} : Finset (Sym2 V))
  have hpairCard : ∀ {X Y : Finset (Sym2 V)}, Disjoint X Y →
      (pairSet X Y).card = X.card * Y.card := by
    intro X Y hXY
    rw [← Finset.card_product]
    refine Finset.card_image_of_injOn fun ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
    have hmem : a₁ ∈ ({a₂, b₂} : Finset (Sym2 V)) := hEq ▸ Finset.mem_insert_self a₁ {b₁}
    have hmem2 : b₁ ∈ ({a₂, b₂} : Finset (Sym2 V)) :=
      hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hmem2
    have ha : a₁ = a₂ :=
      hmem.resolve_right fun h ↦ Finset.disjoint_left.mp hXY h1.1 (h ▸ h2.2)
    have hb : b₁ = b₂ :=
      hmem2.resolve_left fun h ↦ Finset.disjoint_left.mp hXY (h ▸ h2.1) h1.2
    exact Prod.ext ha hb
  have hdisjP1 : Disjoint (pairSet E₁₂ E₁₃) (pairSet E₁₂ E₂₃) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [pairSet, Finset.mem_image, Finset.mem_product] at hs1 hs2
    obtain ⟨⟨a₁, b₁⟩, ⟨ha₁, hb₁⟩, rfl⟩ := hs1
    obtain ⟨⟨a₂, b₂⟩, ⟨ha₂, hb₂⟩, hEq⟩ := hs2
    have hb₁' : b₁ ∈ ({a₂, b₂} : Finset (Sym2 V)) :=
      hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
    rcases Finset.mem_insert.mp hb₁' with rfl | hb₁'
    · exact Finset.disjoint_left.mp hdisj12_13 ha₂ hb₁
    · exact Finset.disjoint_left.mp hdisj13_23 hb₁ (Finset.mem_singleton.mp hb₁' ▸ hb₂)
  have hdisjP2 : Disjoint (pairSet E₁₂ E₁₃ ∪ pairSet E₁₂ E₂₃) (pairSet E₁₃ E₂₃) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_union, pairSet, Finset.mem_image, Finset.mem_product] at hs1 hs2
    obtain ⟨⟨a₂, b₂⟩, ⟨ha₂, hb₂⟩, rfl⟩ := hs2
    rcases hs1 with ⟨⟨a₁, b₁⟩, ⟨ha₁, _⟩, hEq⟩ | ⟨⟨a₁, b₁⟩, ⟨ha₁, _⟩, hEq⟩
    · have ha₁' : a₁ ∈ ({a₂, b₂} : Finset (Sym2 V)) :=
        hEq ▸ Finset.mem_insert_self a₁ {b₁}
      rcases Finset.mem_insert.mp ha₁' with rfl | ha₁'
      · exact Finset.disjoint_left.mp hdisj12_13 ha₁ ha₂
      · exact Finset.disjoint_left.mp hdisj12_23 ha₁ (Finset.mem_singleton.mp ha₁' ▸ hb₂)
    · have ha₁' : a₁ ∈ ({a₂, b₂} : Finset (Sym2 V)) :=
        hEq ▸ Finset.mem_insert_self a₁ {b₁}
      rcases Finset.mem_insert.mp ha₁' with rfl | ha₁'
      · exact Finset.disjoint_left.mp hdisj12_13 ha₁ ha₂
      · exact Finset.disjoint_left.mp hdisj12_23 ha₁ (Finset.mem_singleton.mp ha₁' ▸ hb₂)
  have hlink_of_mem : ∀ {X Y : Finset V} {e : Sym2 V}, X ∈ P → Y ∈ P → X ≠ Y →
      e ∈ interEdges G X Y → M.IsLink e X Y := by
    intro X Y e hXP hYP hXY he
    obtain ⟨heG, u, hu, v, hv, rfl⟩ := mem_interEdges.mp he
    exact quotientMultigraph_isLink_iff.mpr ⟨hXP, hYP, hXY, heG, u, hu, v, hv, rfl⟩
  have hD₁P : D₁ ∈ P := by simp [P]
  have hD₂P : D₂ ∈ P := by simp [P]
  have hD₃P : D₃ ∈ P := by simp [P]
  have hmem_buckets : ∀ {e : Sym2 V}, e ∈ E(M) → e ∈ E₁₂ ∨ e ∈ E₁₃ ∨ e ∈ E₂₃ := by
    intro e he
    obtain ⟨X, Y, hlink⟩ := M.exists_isLink_of_mem_edgeSet he
    obtain ⟨hXP, hYP, hXY, heG, u, hu, v, hv, rfl⟩ := quotientMultigraph_isLink_iff.mp hlink
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hXP hYP
    rcases hXP with rfl | rfl | rfl <;> rcases hYP with rfl | rfl | rfl
    · exact False.elim (hXY rfl)
    · exact Or.inl (mem_interEdges.mpr ⟨heG, u, hu, v, hv, rfl⟩)
    · exact Or.inr (Or.inl (mem_interEdges.mpr ⟨heG, u, hu, v, hv, rfl⟩))
    · exact Or.inl (mem_interEdges.mpr ⟨heG, v, hv, u, hu, Sym2.eq_swap⟩)
    · exact False.elim (hXY rfl)
    · exact Or.inr (Or.inr (mem_interEdges.mpr ⟨heG, u, hu, v, hv, rfl⟩))
    · exact Or.inr (Or.inl (mem_interEdges.mpr ⟨heG, v, hv, u, hu, Sym2.eq_swap⟩))
    · exact Or.inr (Or.inr (mem_interEdges.mpr ⟨heG, v, hv, u, hu, Sym2.eq_swap⟩))
    · exact False.elim (hXY rfl)
  let target := pairSet E₁₂ E₁₃ ∪ pairSet E₁₂ E₂₃ ∪ pairSet E₁₃ E₂₃
  have htargetCard : target.card =
      interEdgeCount G D₁ D₂ * interEdgeCount G D₁ D₃ +
      interEdgeCount G D₁ D₂ * interEdgeCount G D₂ D₃ +
      interEdgeCount G D₁ D₃ * interEdgeCount G D₂ D₃ := by
    rw [Finset.card_union_of_disjoint hdisjP2, Finset.card_union_of_disjoint hdisjP1,
      hpairCard hdisj12_13, hpairCard hdisj12_23, hpairCard hdisj13_23]
    simp only [interEdgeCount_eq_card, E₁₂, E₁₃, E₂₃]
  rw [← htargetCard, quotientSpanningTreeCount_eq_card]
  refine Finset.card_bij (fun Q _ ↦ E(Q).toFinset) ?_ ?_ ?_
  · intro Q hQ
    rw [mem_quotientSpanningTrees] at hQ
    have : Finite V(Q) := by
      rw [hQ.vertexSet_eq, quotientMultigraph_vertexSet]
      exact Finite.of_fintype _
    have hEcard : E(Q).ncard = 2 := by
      have h := hQ.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
      rw [hQ.vertexSet_eq, hcardV] at h
      omega
    have hEfinCard : E(Q).toFinset.card = 2 := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      exact hEcard
    obtain ⟨e₁, e₂, he₁₂, hEqSet⟩ := Finset.card_eq_two.mp hEfinCard
    have he₁Q : e₁ ∈ E(Q) := Set.mem_toFinset.mp (hEqSet ▸ Finset.mem_insert_self e₁ {e₂})
    have he₂Q : e₂ ∈ E(Q) :=
      Set.mem_toFinset.mp (hEqSet ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂))
    have hsimp := hQ.isTree.simple
    have hnot_same : ∀ {X Y : Finset V}, X ∈ P → Y ∈ P → X ≠ Y →
        ¬ (e₁ ∈ interEdges G X Y ∧ e₂ ∈ interEdges G X Y) := by
      rintro X Y hXP hYP hXY ⟨h1, h2⟩
      have hl1 : Q.IsLink e₁ X Y := (hQ.le.isLink_iff he₁Q).mpr (hlink_of_mem hXP hYP hXY h1)
      have hl2 : Q.IsLink e₂ X Y := (hQ.le.isLink_iff he₂Q).mpr (hlink_of_mem hXP hYP hXY h2)
      exact he₁₂ (hsimp.eq_of_isLink hl1 hl2)
    have hb₁ := hmem_buckets (hQ.le.edgeSet_mono he₁Q)
    have hb₂ := hmem_buckets (hQ.le.edgeSet_mono he₂Q)
    rw [hEqSet]
    simp only [target, Finset.mem_union, pairSet, Finset.mem_image, Finset.mem_product]
    rcases hb₁ with h1 | h1 | h1 <;> rcases hb₂ with h2 | h2 | h2
    · exact False.elim (hnot_same hD₁P hD₂P hne₁₂ ⟨h1, h2⟩)
    · exact Or.inl (Or.inl ⟨(e₁, e₂), ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨(e₁, e₂), ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl (Or.inl ⟨(e₂, e₁), ⟨h2, h1⟩, Finset.pair_comm e₂ e₁⟩)
    · exact False.elim (hnot_same hD₁P hD₃P hne₁₃ ⟨h1, h2⟩)
    · exact Or.inr ⟨(e₁, e₂), ⟨h1, h2⟩, rfl⟩
    · exact Or.inl (Or.inr ⟨(e₂, e₁), ⟨h2, h1⟩, Finset.pair_comm e₂ e₁⟩)
    · exact Or.inr ⟨(e₂, e₁), ⟨h2, h1⟩, Finset.pair_comm e₂ e₁⟩
    · exact False.elim (hnot_same hD₂P hD₃P hne₂₃ ⟨h1, h2⟩)
  · intro Q₁ h₁ Q₂ h₂ hEq
    rw [mem_quotientSpanningTrees] at h₁ h₂
    apply eq_of_isSpanningTree_quotient_edgeSet_eq h₁ h₂
    have hcoe := congrArg (fun s : Finset (Sym2 V) ↦ (s : Set (Sym2 V))) hEq
    simpa only [Set.coe_toFinset] using hcoe
  · intro s hs
    have hbuild : ∀ {A B C : Finset V} {e₁ e₂ : Sym2 V},
        A ∈ P → B ∈ P → C ∈ P → A ≠ B → B ≠ C → A ≠ C →
        M.IsLink e₁ A B → M.IsLink e₂ B C → e₁ ≠ e₂ →
        ∃ Q, ∃ (_ : Q ∈ quotientSpanningTrees G {D₁, D₂, D₃} hdisj),
          E(Q).toFinset = {e₁, e₂} := by
      intro A B C e₁ e₂ hAP hBP hCP hAB hBC hAC hl₁ hl₂ hene
      set Q := M.restrict ({e₁, e₂} : Set (Sym2 V))
      have hEQ : E(Q) = {e₁, e₂} := by
        rw [Graph.edgeSet_restrict, Set.inter_eq_right.mpr]
        intro e he
        rcases he with rfl | rfl
        · exact hl₁.edge_mem
        · exact hl₂.edge_mem
      have hQl₁ : Q.IsLink e₁ A B := ⟨Set.mem_insert e₁ {e₂}, hl₁⟩
      have hQl₂ : Q.IsLink e₂ B C := ⟨Set.mem_insert_of_mem e₁ (Set.mem_singleton e₂), hl₂⟩
      have hPeq : P = {A, B, C} := by
        have hsub : ({A, B, C} : Finset (Finset V)) ⊆ P := by
          intro Y hY
          simp only [Finset.mem_insert, Finset.mem_singleton] at hY
          rcases hY with rfl | rfl | rfl <;> assumption
        have hcard3 : ({A, B, C} : Finset (Finset V)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hAB, hAC]), Finset.card_pair hBC]
        have hPcard : P.card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hne₁₂, hne₁₃]), Finset.card_pair hne₂₃]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hQconn : Q.Connected := by
        rw [Graph.connected_iff_forall_reachable]
        refine ⟨⟨A, by simpa [Q, M] using hAP⟩, fun X Y hX hY ↦ ?_⟩
        have hX' : X ∈ ({A, B, C} : Finset (Finset V)) := by
          rw [← hPeq]; simpa [Q, M] using hX
        have hY' : Y ∈ ({A, B, C} : Finset (Finset V)) := by
          rw [← hPeq]; simpa [Q, M] using hY
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX' hY'
        rcases hX' with rfl | rfl | rfl <;> rcases hY' with rfl | rfl | rfl
        · exact Graph.Reachable.refl (by simpa [Q, M] using hAP)
        · exact hQl₁.reachable
        · exact hQl₁.reachable.trans hQl₂.reachable
        · exact hQl₁.symm.reachable
        · exact Graph.Reachable.refl (by simpa [Q, M] using hBP)
        · exact hQl₂.reachable
        · exact hQl₂.symm.reachable.trans hQl₁.symm.reachable
        · exact hQl₂.symm.reachable
        · exact Graph.Reachable.refl (by simpa [Q, M] using hCP)
      have : Finite V(Q) := by
        rw [Graph.vertexSet_restrict, quotientMultigraph_vertexSet]
        exact Finite.of_fintype _
      have : Finite E(Q) := by
        rw [hEQ]
        exact Set.Finite.to_subtype ((Set.finite_singleton e₂).insert e₁)
      have hQtree : Q.IsSpanningTree M := by
        refine (Graph.isSpanningTree_def Q M).mpr ⟨M.restrict_isSpanningSubgraph _,
          (Graph.isTree_iff_connected_and_ncard_vertexSet_eq).mpr ⟨hQconn, ?_⟩⟩
        rw [Graph.vertexSet_restrict, hcardV, hEQ, Set.ncard_pair hene]
      refine ⟨Q, mem_quotientSpanningTrees.mpr hQtree, ?_⟩
      ext e
      simp [hEQ]
    simp only [target, Finset.mem_union, pairSet, Finset.mem_image, Finset.mem_product] at hs
    rcases hs with (⟨⟨e₁, e₂⟩, ⟨h1, h2⟩, rfl⟩ | ⟨⟨e₁, e₂⟩, ⟨h1, h2⟩, rfl⟩) |
        ⟨⟨e₁, e₂⟩, ⟨h1, h2⟩, rfl⟩
    · exact hbuild hD₂P hD₁P hD₃P hne₁₂.symm hne₁₃ hne₂₃
        (hlink_of_mem hD₁P hD₂P hne₁₂ h1).symm (hlink_of_mem hD₁P hD₃P hne₁₃ h2)
        (fun h ↦ Finset.disjoint_left.mp hdisj12_13 h1 (h ▸ h2))
    · exact hbuild hD₁P hD₂P hD₃P hne₁₂ hne₂₃ hne₁₃
        (hlink_of_mem hD₁P hD₂P hne₁₂ h1) (hlink_of_mem hD₂P hD₃P hne₂₃ h2)
        (fun h ↦ Finset.disjoint_left.mp hdisj12_23 h1 (h ▸ h2))
    · exact hbuild hD₁P hD₃P hD₂P hne₁₃ hne₂₃.symm hne₁₂
        (hlink_of_mem hD₁P hD₃P hne₁₃ h1) (hlink_of_mem hD₂P hD₃P hne₂₃ h2).symm
        (fun h ↦ Finset.disjoint_left.mp hdisj13_23 h1 (h ▸ h2))

end QuotientFormulas

end Papers.arxiv_2603_18347
