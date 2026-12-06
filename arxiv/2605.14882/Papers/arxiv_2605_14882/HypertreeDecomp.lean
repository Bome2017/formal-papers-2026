module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, "Perturbation of
   the largest matching root of hypergraphs", arXiv:2605.14882,
   https://arxiv.org/abs/2605.14882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14882.HypertreeBasics

/-!
# Rooted Subtree Decomposition and Matching Polynomial Recurrences for `k`-Trees

This module formalizes the rooted child subtree `childTree T u e w` of a `k`-tree `T`, its local
degree/incidence and disjointness laws, and the vertex-deletion and edge-vertex-deletion matching
polynomial product recurrences in Lean with standard axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2605.14882»`:
- `childTree`, `edgeChildrenFinset`, `card_edgeChildrenFinset`.
- `IsKTree.childTree_eq_induce_deleteEdge`, `IsKTree.childTree_vertexSet`,
  `IsKTree.isKTree_childTree`, `IsKTree.childTree_size_lt`, `IsKTree.disjoint_childTree_vertexSet`,
  `IsKTree.iUnion_childTree_vertexSet`, `IsKTree.incEdges_childTree_of_ne`,
  `IsKTree.incEdges_eq_insert_childTree`.
- `IsKTree.matchingPoly_deleteVert_eq_prod_childTree`,
  `IsKTree.matchingPoly_deleteEdgeVerts_eq_prod_childTree`.

## Source correspondence

- `arXiv:2605.14882v1`, Section 2.1 and Section 2.3 (lines 990, 996–999).

## Formalization notes

None.
-/

public section

open scoped Finset
open Hypergraph Polynomial

namespace Papers.arxiv_2605_14882

section RootedDecomposition

variable {V : Type*}

private lemma matchingPoly_eq_prod_induce_of_partition {ι : Type*} {k : ℕ} (hk : 1 ≤ k)
    {G : Hypergraph V} (hG : IsKGraph k G) (S : Finset ι) (B : ι → Set V)
    (hdisj : (S : Set ι).PairwiseDisjoint B)
    (hV : ∀ x, x ∈ V(G) ↔ ∃ i ∈ S, x ∈ B i)
    (hE : ∀ f ∈ E(G), ∃ i ∈ S, f ⊆ B i) :
    matchingPoly k G = ∏ i ∈ S, matchingPoly k (G.induce (B i)) := by
  classical
  induction S using Finset.induction_on generalizing G with
  | empty =>
    have hemp : V(G) = ∅ := Set.ext fun x ↦ by simp [hV x]
    have h0 : G.order = 0 := by simp [order_def, hemp]
    rw [matchingPoly_of_order_eq_zero k h0, Finset.prod_empty]
  | @insert i₀ S hi₀ ih =>
    let U : Set V := ⋃ i ∈ S, B i
    have hdB : Disjoint (B i₀) U := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (Finset.mem_insert_self i₀ S) (Finset.mem_insert_of_mem hi)
        (fun heq ↦ hi₀ (heq ▸ hi))
    have hdV : Disjoint V(G.induce (B i₀)) V(G.induce U) :=
      hdB.mono Set.inter_subset_right Set.inter_subset_right
    have hG_eq : G = unionDisjoint (G.induce (B i₀)) (G.induce U) := by
      ext x
      · simp only [unionDisjoint_vertexSet, induce_vertexSet, Set.mem_union, Set.mem_inter_iff,
          Set.mem_iUnion, U]
        constructor
        · intro hx
          obtain ⟨i, hi_ins, hxi⟩ := (hV x).mp hx
          rcases Finset.mem_insert.mp hi_ins with rfl | hiS
          · exact Or.inl ⟨hx, hxi⟩
          · exact Or.inr ⟨hx, i, hiS, hxi⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · simp only [unionDisjoint_edgeSet, mem_induce_edgeSet_iff, Set.mem_union]
        constructor
        · intro hf
          obtain ⟨i, hi_ins, hfi⟩ := hE x hf
          rcases Finset.mem_insert.mp hi_ins with rfl | hiS
          · exact Or.inl ⟨hf, hfi⟩
          · exact Or.inr ⟨hf, hfi.trans (Set.subset_biUnion_of_mem hiS)⟩
        · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
    have hG₀ : IsKGraph k (G.induce (B i₀)) := hG.of_isSubhypergraph (G.isSubhypergraph_induce _)
    have hGU : IsKGraph k (G.induce U) := hG.of_isSubhypergraph (G.isSubhypergraph_induce _)
    have hconv : matchingPoly k G =
        matchingPoly k (G.induce (B i₀)) * matchingPoly k (G.induce U) := by
      conv_lhs => rw [hG_eq]
      exact matchingPoly_unionDisjoint hk hG₀ hGU hdV
    rw [hconv, Finset.prod_insert hi₀]
    congr 1
    rw [ih hGU (hdisj.subset (Finset.subset_insert i₀ S)) ?_ ?_]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hsubU : B i ⊆ U := Set.subset_biUnion_of_mem hi
      congr 1; ext x
      · simp only [induce_vertexSet, Set.mem_inter_iff]
        exact ⟨fun ⟨⟨hxG, _⟩, hxB⟩ ↦ ⟨hxG, hxB⟩, fun ⟨hxG, hxB⟩ ↦ ⟨⟨hxG, hsubU hxB⟩, hxB⟩⟩
      · simp only [mem_induce_edgeSet_iff]
        exact ⟨fun ⟨⟨hfG, _⟩, hfB⟩ ↦ ⟨hfG, hfB⟩,
          fun ⟨hfG, hfB⟩ ↦ ⟨⟨hfG, hfB.trans hsubU⟩, hfB⟩⟩
    · intro x
      simp only [induce_vertexSet, Set.mem_inter_iff, Set.mem_iUnion, U]
      exact ⟨fun ⟨_, i, hiS, hxi⟩ ↦ ⟨i, hiS, hxi⟩,
        fun ⟨i, hiS, hxi⟩ ↦ ⟨(hV x).mpr ⟨i, Finset.mem_insert_of_mem hiS, hxi⟩, i, hiS, hxi⟩⟩
    · intro f hf
      obtain ⟨hfG, hfU⟩ := mem_induce_edgeSet_iff.mp hf
      obtain ⟨i, hi_ins, hfi⟩ := hE f hfG
      rcases Finset.mem_insert.mp hi_ins with rfl | hiS
      · obtain ⟨x, hxf⟩ := hG.hasNonemptyEdges hk f hfG
        exact (Set.disjoint_left.mp hdB (hfi hxf) (hfU hxf)).elim
      · exact ⟨i, hiS, hfi⟩

/-- Rooted child subtree `T_{e, w}` of `T` from root `u` across incident hyperedge `e` to
`w ∈ e \ {u}`, defined as `T.induce ((T.deleteEdge e).componentOf w \ {u})`. -/
@[nolint defsWithUnderscore]
def childTree (T : Hypergraph V) (u : V) (e : Set V) (w : V) : Hypergraph V :=
  T.induce ((T.deleteEdge e).componentOf w \ {u})

lemma childTree_def (T : Hypergraph V) (u : V) (e : Set V) (w : V) :
    childTree T u e w = T.induce ((T.deleteEdge e).componentOf w \ {u}) := by rfl

private lemma notMem_componentOf_deleteEdge_root {T : Hypergraph V} (hA : T.IsAcyclic)
    {u : V} {e : Set V} (he : e ∈ T.incEdges u) {w : V} (hw : w ∈ e \ {u}) :
    u ∉ (T.deleteEdge e).componentOf w := by
  rw [mem_componentOf_iff]
  exact hA.not_vertReachable_deleteEdge_of_mem he.1 hw.1 he.2 hw.2

theorem IsKTree.childTree_eq_induce_deleteEdge {k : ℕ} {T : Hypergraph V} (hT : IsKTree k T)
    {u : V} {e : Set V} (he : e ∈ T.incEdges u) {w : V} (hw : w ∈ e \ {u}) :
    childTree T u e w = T.induce ((T.deleteEdge e).componentOf w) := by
  rw [childTree_def, sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr
    (notMem_componentOf_deleteEdge_root hT.isAcyclic he hw))]

theorem IsKTree.childTree_vertexSet {k : ℕ} {T : Hypergraph V} (hT : IsKTree k T)
    {u : V} {e : Set V} (he : e ∈ T.incEdges u) {w : V} (hw : w ∈ e \ {u}) :
    V(childTree T u e w) = (T.deleteEdge e).componentOf w := by
  have hsub : (T.deleteEdge e).componentOf w ⊆ V(T) :=
    (T.deleteEdge e).componentOf_subset_vertexSet w
  rw [hT.childTree_eq_induce_deleteEdge he hw, induce_vertexSet, Set.inter_eq_right.mpr hsub]

theorem IsKTree.mem_childTree_vertexSet_self {k : ℕ} {T : Hypergraph V} (hT : IsKTree k T)
    {u : V} {e : Set V} (he : e ∈ T.incEdges u) {w : V} (hw : w ∈ e \ {u}) :
    w ∈ V(childTree T u e w) := by
  rw [hT.childTree_vertexSet he hw]
  exact (T.deleteEdge e).mem_componentOf_self (T.mem_vertexSet_of_mem_edgeSet he.1 hw.1)

theorem IsKTree.notMem_childTree_vertexSet_root {k : ℕ} {T : Hypergraph V} (_hT : IsKTree k T)
    (u : V) (e : Set V) (w : V) : u ∉ V(childTree T u e w) := by
  simp [childTree_def]

theorem IsKTree.isSubhypergraph_childTree {k : ℕ} {T : Hypergraph V} (_hT : IsKTree k T)
    (u : V) (e : Set V) (w : V) : (childTree T u e w).IsSubhypergraph T :=
  T.isSubhypergraph_induce _

theorem IsKTree.isKTree_childTree {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V} (hT : IsKTree k T)
    {u : V} {e : Set V} (he : e ∈ T.incEdges u) {w : V} (hw : w ∈ e \ {u}) :
    IsKTree k (childTree T u e w) := by
  rw [hT.childTree_eq_induce_deleteEdge he hw]
  exact isKTree_induce_componentOf_deleteEdge hk hT he.1 hw.1

theorem IsKTree.childTree_size_lt {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V} (hT : IsKTree k T)
    {u : V} {e : Set V} (he : e ∈ T.incEdges u) {w : V} (hw : w ∈ e \ {u}) :
    (childTree T u e w).size < T.size := by
  rw [hT.childTree_eq_induce_deleteEdge he hw]
  exact size_induce_componentOf_deleteEdge_lt hk hT he.1 hw.1

theorem IsKTree.componentOf_deleteVert_eq {k : ℕ} {T : Hypergraph V} (hT : IsKTree k T)
    {u : V} {e : Set V} (he : e ∈ T.incEdges u) {w : V} (hw : w ∈ e \ {u}) :
    (deleteVert T u).componentOf w = (T.deleteEdge e).componentOf w := by
  let C := (T.deleteEdge e).componentOf w
  have huC : u ∉ C := notMem_componentOf_deleteEdge_root hT.isAcyclic he hw
  have hsub_del : (deleteVert T u).IsSubhypergraph (T.deleteEdge e) := by
    refine ⟨(isSubhypergraph_deleteVert T u).1, fun f hf ↦ ?_⟩
    obtain ⟨hfT, hfu⟩ := mem_deleteVert_edgeSet_iff.mp hf
    exact mem_deleteEdge_edgeSet_iff.mpr ⟨hfT, fun hfe ↦ hfu (hfe ▸ he.2)⟩
  ext x
  simp only [mem_componentOf_iff]
  constructor
  · exact fun h ↦ h.of_isSubhypergraph hsub_del
  · rintro ⟨_, hx_mem, hrel⟩
    clear hx_mem
    have hw_del : w ∈ V(deleteVert T u) := by
      rw [deleteVert_vertexSet]; exact ⟨T.mem_vertexSet_of_mem_edgeSet he.1 hw.1, hw.2⟩
    induction hrel with
    | refl => exact VertReachable.refl hw_del
    | @tail a b _ hadj ih =>
      obtain ⟨f, hf, ha, hb⟩ := hadj
      have ha_del : (T.deleteEdge e).VertReachable w a := ih.of_isSubhypergraph hsub_del
      have hfu : u ∉ f := fun huf ↦ huC <| mem_componentOf_iff.mpr <|
        ha_del.trans (VertReachable.of_mem_edgeSet hf ha huf)
      exact ih.trans (VertReachable.of_mem_edgeSet (H := deleteVert T u)
        (mem_deleteVert_edgeSet_iff.mpr ⟨(mem_deleteEdge_edgeSet_iff.mp hf).1, hfu⟩) ha hb)

theorem IsKTree.childTree_eq_induce_deleteVert {k : ℕ} {T : Hypergraph V} (hT : IsKTree k T)
    {u : V} {e : Set V} (he : e ∈ T.incEdges u) {w : V} (hw : w ∈ e \ {u}) :
    childTree T u e w = (deleteVert T u).induce ((deleteVert T u).componentOf w) := by
  rw [hT.componentOf_deleteVert_eq he hw, hT.childTree_eq_induce_deleteEdge he hw]
  have huC : u ∉ (T.deleteEdge e).componentOf w :=
    notMem_componentOf_deleteEdge_root hT.isAcyclic he hw
  ext x
  · simp only [induce_vertexSet, deleteVert_vertexSet, Set.mem_inter_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨hxT, hxC⟩ ↦ ⟨⟨hxT, fun hxu ↦ huC (hxu ▸ hxC)⟩, hxC⟩,
      fun ⟨⟨hxT, _⟩, hxC⟩ ↦ ⟨hxT, hxC⟩⟩
  · simp only [mem_induce_edgeSet_iff, mem_deleteVert_edgeSet_iff]
    exact ⟨fun ⟨hfT, hfC⟩ ↦ ⟨⟨hfT, fun huf ↦ huC (hfC huf)⟩, hfC⟩,
      fun ⟨⟨hfT, _⟩, hfC⟩ ↦ ⟨hfT, hfC⟩⟩

private lemma vertReachable_of_mem_walk_vertices {G : Hypergraph V} :
    ∀ {a b z : V} (p : G.Walk a b), z ∈ p.vertices → G.VertReachable a z
  | _, _, _, .nil ha, hz => by
    simp only [Walk.vertices_nil, List.mem_singleton] at hz; subst hz
    exact VertReachable.refl ha
  | _, _, _, .cons f hf ha hb _ r, hz => by
    rcases List.mem_cons.mp hz with rfl | hzr
    · exact VertReachable.refl (G.mem_vertexSet_of_mem_edgeSet hf ha)
    · exact (VertReachable.of_mem_edgeSet hf ha hb).trans
        (vertReachable_of_mem_walk_vertices r hzr)

/-- Distinct `(e₁, w₁) ≠ (e₂, w₂)` with `e_i ∈ T.incEdges u` and `w_i ∈ e_i \ {u}` determine
vertex-disjoint child subtrees `childTree T u e_i w_i`. -/
theorem IsKTree.disjoint_childTree_vertexSet {k : ℕ} {T : Hypergraph V} (hT : IsKTree k T)
    {u : V} {e₁ e₂ : Set V} (he₁ : e₁ ∈ T.incEdges u) (he₂ : e₂ ∈ T.incEdges u)
    {w₁ w₂ : V} (hw₁ : w₁ ∈ e₁ \ {u}) (hw₂ : w₂ ∈ e₂ \ {u})
    (hne : (e₁, w₁) ≠ (e₂, w₂)) :
    Disjoint V(childTree T u e₁ w₁) V(childTree T u e₂ w₂) := by
  rw [hT.childTree_vertexSet he₁ hw₁, hT.childTree_vertexSet he₂ hw₂]
  by_cases he12 : e₁ = e₂
  · subst he12
    have hw12 : w₁ ≠ w₂ := fun h ↦ hne (congrArg (Prod.mk e₁) h)
    exact hT.isAcyclic.disjoint_componentOf_deleteEdge he₁.1 hw₁.1 hw₂.1 hw12
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨p₁, hp₁, -⟩ :=
      (T.deleteEdge e₁).exists_isPath_length_eq_dist (mem_componentOf_iff.mp hx₁)
    obtain ⟨p₂, hp₂, -⟩ :=
      (T.deleteEdge e₂).exists_isPath_length_eq_dist (mem_componentOf_iff.mp hx₂)
    have hu_not₁ : u ∉ p₁.vertices := fun hm ↦
      notMem_componentOf_deleteEdge_root hT.isAcyclic he₁ hw₁
        (mem_componentOf_iff.mpr (vertReachable_of_mem_walk_vertices p₁ hm))
    have hu_not₂ : u ∉ p₂.vertices := fun hm ↦
      notMem_componentOf_deleteEdge_root hT.isAcyclic he₂ hw₂
        (mem_componentOf_iff.mpr (vertReachable_of_mem_walk_vertices p₂ hm))
    let P₁ : T.Walk u x := Walk.cons e₁ he₁.1 he₁.2 hw₁.1 (Ne.symm hw₁.2)
      (p₁.ofSubhypergraph (T.isSubhypergraph_deleteEdge e₁))
    let P₂ : T.Walk u x := Walk.cons e₂ he₂.1 he₂.2 hw₂.1 (Ne.symm hw₂.2)
      (p₂.ofSubhypergraph (T.isSubhypergraph_deleteEdge e₂))
    have hP₁ : P₁.IsPath := by
      refine ⟨List.nodup_cons.mpr ⟨by simpa using hu_not₁, by simpa using hp₁.1⟩,
        List.nodup_cons.mpr ⟨?_, by simpa using hp₁.2⟩⟩
      intro hm; rw [Walk.edges_ofSubhypergraph] at hm
      exact (p₁.mem_edgeSet_of_mem_edges hm).2 rfl
    have hP₂ : P₂.IsPath := by
      refine ⟨List.nodup_cons.mpr ⟨by simpa using hu_not₂, by simpa using hp₂.1⟩,
        List.nodup_cons.mpr ⟨?_, by simpa using hp₂.2⟩⟩
      intro hm; rw [Walk.edges_ofSubhypergraph] at hm
      exact (p₂.mem_edgeSet_of_mem_edges hm).2 rfl
    have heq := congrArg Walk.edges (hT.isHypertree.unique_isPath hP₁ hP₂)
    simp only [P₁, P₂, Walk.edges_cons, List.cons.injEq] at heq
    exact he12 heq.1

private lemma walk_vertReachable_deleteEdge_of_notMem {G : Hypergraph V} {e : Set V} :
    ∀ {a b : V} (q : G.Walk a b), e ∉ q.edges → (G.deleteEdge e).VertReachable a b
  | _, _, .nil ha, _ => VertReachable.refl ha
  | _, _, .cons _f hf ha hb _ r, hnot =>
    (VertReachable.of_mem_edgeSet (H := G.deleteEdge e)
      (mem_deleteEdge_edgeSet_iff.mpr ⟨hf, fun h ↦ hnot (h ▸ List.mem_cons_self)⟩) ha hb).trans
      (walk_vertReachable_deleteEdge_of_notMem r (fun h ↦ hnot (List.mem_cons_of_mem _ h)))

private lemma exists_incEdge_mem_childTree_of_mem_deleteVert {k : ℕ} {T : Hypergraph V}
    (hT : IsKTree k T) {u : V} (hu : u ∈ V(T)) {x : V} (hx : x ∈ V(deleteVert T u)) :
    ∃ e ∈ T.incEdges u, ∃ w ∈ e \ {u}, x ∈ V(childTree T u e w) := by
  rw [deleteVert_vertexSet] at hx
  obtain ⟨hxT, hxu⟩ := hx
  obtain ⟨p, hp, -⟩ := hT.isConnected.exists_isPath_length_eq_dist hu hxT
  cases p with
  | nil _ => exact (hxu rfl).elim
  | @cons _ w _ e he hue hwe huw q =>
    have he_inc : e ∈ T.incEdges u := ⟨he, hue⟩
    have hw_diff : w ∈ e \ {u} := ⟨hwe, huw.symm⟩
    refine ⟨e, he_inc, w, hw_diff, ?_⟩
    rw [hT.childTree_vertexSet he_inc hw_diff, mem_componentOf_iff]
    exact walk_vertReachable_deleteEdge_of_notMem q (List.nodup_cons.mp hp.2).1

/-- The vertex sets of `childTree T u e w` over `e ∈ T.incEdges u` and `w ∈ e \ {u}` cover
`V(deleteVert T u)`. -/
theorem IsKTree.iUnion_childTree_vertexSet {k : ℕ} {T : Hypergraph V} (hT : IsKTree k T)
    {u : V} (hu : u ∈ V(T)) :
    (⋃ e ∈ T.incEdges u, ⋃ w ∈ e \ {u}, V(childTree T u e w)) = V(deleteVert T u) := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨?_, exists_incEdge_mem_childTree_of_mem_deleteVert hT hu⟩
  rintro ⟨e, he, w, hw, hx⟩
  rw [hT.childTree_vertexSet he hw] at hx
  rw [deleteVert_vertexSet]
  exact ⟨(T.deleteEdge e).componentOf_subset_vertexSet w hx,
    fun hxu ↦ notMem_componentOf_deleteEdge_root hT.isAcyclic he hw (hxu ▸ hx)⟩

/-- Local incidence relation between `T` and `childTree T u e w` at non-child vertices
`v ∈ V(childTree T u e w) \ {w}`. -/
theorem IsKTree.incEdges_childTree_of_ne {k : ℕ} {T : Hypergraph V} (hT : IsKTree k T)
    {u : V} {e : Set V} (he : e ∈ T.incEdges u) {w : V} (hw : w ∈ e \ {u})
    {v : V} (hv : v ∈ V(childTree T u e w)) (hvw : v ≠ w) :
    (childTree T u e w).incEdges v = T.incEdges v := by
  rw [hT.childTree_eq_induce_deleteEdge he hw]
  rw [hT.childTree_vertexSet he hw] at hv
  ext f
  simp only [mem_incEdges_iff, mem_induce_edgeSet_iff]
  refine ⟨fun ⟨⟨hfT, _⟩, hvf⟩ ↦ ⟨hfT, hvf⟩, fun ⟨hfT, hvf⟩ ↦ ⟨⟨hfT, ?_⟩, hvf⟩⟩
  have hfe : f ≠ e := fun hfe ↦ by
    subst hfe
    exact hT.isAcyclic.not_vertReachable_deleteEdge_of_mem he.1 hw.1 hvf hvw.symm
      (mem_componentOf_iff.mp hv)
  have hf_del : f ∈ E(T.deleteEdge e) := mem_deleteEdge_edgeSet_iff.mpr ⟨hfT, hfe⟩
  exact fun z hzf ↦ mem_componentOf_iff.mpr <|
    (mem_componentOf_iff.mp hv).trans (VertReachable.of_mem_edgeSet hf_del hvf hzf)

/-- Local incidence relation between `T` and `childTree T u e w` at the child root `w`:
`T.incEdges w = insert e ((childTree T u e w).incEdges w)` with
`e ∉ (childTree T u e w).incEdges w`. -/
theorem IsKTree.incEdges_eq_insert_childTree {k : ℕ} {T : Hypergraph V} (hT : IsKTree k T)
    {u : V} {e : Set V} (he : e ∈ T.incEdges u) {w : V} (hw : w ∈ e \ {u}) :
    T.incEdges w = insert e ((childTree T u e w).incEdges w) ∧
      e ∉ (childTree T u e w).incEdges w := by
  have he_not : e ∉ (childTree T u e w).incEdges w := fun hm ↦
    hT.notMem_childTree_vertexSet_root u e w
      ((childTree T u e w).mem_vertexSet_of_mem_edgeSet hm.1 he.2)
  refine ⟨?_, he_not⟩
  rw [hT.childTree_eq_induce_deleteEdge he hw]
  ext f
  simp only [Set.mem_insert_iff, mem_incEdges_iff, mem_induce_edgeSet_iff]
  constructor
  · rintro ⟨hfT, hwf⟩
    by_cases hfe : f = e
    · exact Or.inl hfe
    · right
      have hf_del : f ∈ E(T.deleteEdge e) := mem_deleteEdge_edgeSet_iff.mpr ⟨hfT, hfe⟩
      exact ⟨⟨hfT, (T.deleteEdge e).subset_componentOf_of_mem_edgeSet hf_del hwf⟩, hwf⟩
  · rintro (rfl | ⟨⟨hfT, _⟩, hwf⟩)
    · exact ⟨he.1, hw.1⟩
    · exact ⟨hfT, hwf⟩

/-- Finset of children `w ∈ e \ {u}` in `V(H)` for a hypergraph `H` with finite vertex set. -/
@[nolint defsWithUnderscore]
noncomputable def edgeChildrenFinset {H : Hypergraph V} (hfin : V(H).Finite) (u : V)
    (e : Set V) : Finset V := by
  classical exact hfin.toFinset.filter (fun w ↦ w ∈ e ∧ w ≠ u)

lemma edgeChildrenFinset_def {H : Hypergraph V} (hfin : V(H).Finite) (u : V) (e : Set V) :
    edgeChildrenFinset hfin u e =
      by classical exact hfin.toFinset.filter (fun w ↦ w ∈ e ∧ w ≠ u) := by rfl

@[simp, grind =] theorem mem_edgeChildrenFinset_iff {H : Hypergraph V} {hfin : V(H).Finite}
    {u w : V} {e : Set V} :
    w ∈ edgeChildrenFinset hfin u e ↔ w ∈ V(H) ∧ w ∈ e \ {u} := by
  classical simp [edgeChildrenFinset_def, Set.mem_sdiff, Set.mem_singleton_iff]

theorem mem_edgeChildrenFinset_iff_of_mem_edgeSet {H : Hypergraph V} {hfin : V(H).Finite}
    {u w : V} {e : Set V} (he : e ∈ E(H)) :
    w ∈ edgeChildrenFinset hfin u e ↔ w ∈ e \ {u} := by
  rw [mem_edgeChildrenFinset_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨H.mem_vertexSet_of_mem_edgeSet he h.1, h⟩⟩

theorem card_edgeChildrenFinset {k : ℕ} (_hk : 1 ≤ k) {H : Hypergraph V} (hH : IsKGraph k H)
    {u : V} {e : Set V} (he : e ∈ H.incEdges u) :
    (edgeChildrenFinset hH.finite_vertexSet u e).card = k - 1 := by
  classical
  have hef : e.Finite := hH.isUniform.finite_of_mem he.1
  have hes : (e \ {u}).Finite := hef.sdiff
  have hfeq : edgeChildrenFinset hH.finite_vertexSet u e = hes.toFinset := by
    ext w; rw [mem_edgeChildrenFinset_iff_of_mem_edgeSet he.1, Set.Finite.mem_toFinset]
  have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr he.2) hef
  rw [Set.ncard_singleton, hH.isUniform.ncard_eq he.1] at hadd
  rw [hfeq, ← Set.ncard_eq_toFinset_card (e \ {u}) hes]
  omega

/-- **Rooted `k`-tree matching polynomial recurrence (`deleteVert`)**: for `2 ≤ k`, `IsKTree k T`,
and `u ∈ V(T)`, `matchingPoly k (deleteVert T u)` equals the product over `e ∈ T.incEdges u` and
`w ∈ e \ {u}` of `matchingPoly k (childTree T u e w)`. -/
theorem IsKTree.matchingPoly_deleteVert_eq_prod_childTree {k : ℕ} (hk : 2 ≤ k)
    {T : Hypergraph V} (hT : IsKTree k T) {u : V} (hu : u ∈ V(T)) :
    matchingPoly k (deleteVert T u) =
      ∏ e ∈ (T.finite_incEdges hT.isKGraph.finite_vertexSet u).toFinset,
        ∏ w ∈ edgeChildrenFinset hT.isKGraph.finite_vertexSet u e,
          matchingPoly k (childTree T u e w) := by
  classical
  let hVfin := hT.isKGraph.finite_vertexSet
  let incF := (T.finite_incEdges hVfin u).toFinset
  let wFin : Set V → Finset V := edgeChildrenFinset hVfin u
  let S := incF.sigma wFin
  have hmem_S : ∀ {p : Σ _ : Set V, V}, p ∈ S ↔ p.1 ∈ T.incEdges u ∧ p.2 ∈ p.1 \ {u} := by
    intro ⟨e, w⟩
    simp only [S, incF, wFin, Finset.mem_sigma, Set.Finite.mem_toFinset, mem_edgeChildrenFinset_iff]
    exact ⟨fun ⟨he, _, hw⟩ ↦ ⟨he, hw⟩,
      fun ⟨he, hw⟩ ↦ ⟨he, ⟨T.mem_vertexSet_of_mem_edgeSet he.1 hw.1, hw⟩⟩⟩
  let B : (Σ _ : Set V, V) → Set V := fun p ↦ V(childTree T u p.1 p.2)
  have hdisj : (S : Set (Σ _ : Set V, V)).PairwiseDisjoint B := fun p₁ hp₁ p₂ hp₂ hne ↦ by
    obtain ⟨he₁, hw₁⟩ := hmem_S.mp hp₁
    obtain ⟨he₂, hw₂⟩ := hmem_S.mp hp₂
    exact hT.disjoint_childTree_vertexSet he₁ he₂ hw₁ hw₂
      (fun heq ↦ hne (Sigma.ext (Prod.mk.inj heq).1 (heq_of_eq (Prod.mk.inj heq).2)))
  have hV_part : ∀ x, x ∈ V(deleteVert T u) ↔ ∃ p ∈ S, x ∈ B p := fun x ↦ by
    constructor
    · intro hx
      obtain ⟨e, he, w, hw, hxC⟩ := exists_incEdge_mem_childTree_of_mem_deleteVert hT hu hx
      exact ⟨⟨e, w⟩, hmem_S.mpr ⟨he, hw⟩, hxC⟩
    · rintro ⟨⟨e, w⟩, hp, hxC⟩
      obtain ⟨he, hw⟩ := hmem_S.mp hp
      rw [← hT.iUnion_childTree_vertexSet hu]
      exact Set.mem_biUnion he (Set.mem_biUnion hw hxC)
  have hE_part : ∀ f ∈ E(deleteVert T u), ∃ p ∈ S, f ⊆ B p := fun f hf ↦ by
    obtain ⟨hfT, hfu⟩ := mem_deleteVert_edgeSet_iff.mp hf
    obtain ⟨z, hzf⟩ := hT.isKGraph.hasNonemptyEdges (by omega) f hfT
    have hz_del : z ∈ V(deleteVert T u) := by
      rw [deleteVert_vertexSet]
      exact ⟨T.mem_vertexSet_of_mem_edgeSet hfT hzf, fun hzu ↦ hfu (hzu ▸ hzf)⟩
    obtain ⟨e, he, w, hw, hzC⟩ := exists_incEdge_mem_childTree_of_mem_deleteVert hT hu hz_del
    refine ⟨⟨e, w⟩, hmem_S.mpr ⟨he, hw⟩, ?_⟩
    dsimp only [B]
    rw [hT.childTree_vertexSet he hw] at hzC ⊢
    have hfe : f ≠ e := fun hfe ↦ hfu (hfe ▸ he.2)
    have hf_del : f ∈ E(T.deleteEdge e) := mem_deleteEdge_edgeSet_iff.mpr ⟨hfT, hfe⟩
    exact fun y hyf ↦ mem_componentOf_iff.mpr <|
      (mem_componentOf_iff.mp hzC).trans (VertReachable.of_mem_edgeSet hf_del hzf hyf)
  rw [matchingPoly_eq_prod_induce_of_partition (by omega) (hT.isKGraph.deleteVert u) S B
    hdisj hV_part hE_part, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun e he ↦ Finset.prod_congr rfl fun w hw ↦ ?_
  have he_inc : e ∈ T.incEdges u := (Set.Finite.mem_toFinset _).mp he
  have hw_diff : w ∈ e \ {u} := (mem_edgeChildrenFinset_iff_of_mem_edgeSet he_inc.1).mp hw
  have hsub_eq : (deleteVert T u).induce (B ⟨e, w⟩) = childTree T u e w := by
    dsimp only [B]
    rw [hT.childTree_vertexSet he_inc hw_diff,
      ← hT.componentOf_deleteVert_eq he_inc hw_diff,
      ← hT.childTree_eq_induce_deleteVert he_inc hw_diff]
  rw [hsub_eq]

/-- **Rooted `k`-tree matching polynomial recurrence (`deleteEdgeVerts`)**: for `2 ≤ k`,
`IsKTree k T`, `u ∈ V(T)`, and `e ∈ T.incEdges u`, `matchingPoly k (deleteEdgeVerts T e)` factors
into the product of `matchingPoly k (childTree T u e' w')` for `e' ≠ e` and
`matchingPoly k (deleteVert (childTree T u e w) w)` for `w ∈ e \ {u}`. -/
theorem IsKTree.matchingPoly_deleteEdgeVerts_eq_prod_childTree [DecidableEq (Set V)]
    {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V} (hT : IsKTree k T) {u : V} (hu : u ∈ V(T))
    {e : Set V} (he : e ∈ T.incEdges u) :
    matchingPoly k (deleteEdgeVerts T e) =
      (∏ e' ∈ (T.finite_incEdges hT.isKGraph.finite_vertexSet u).toFinset.erase e,
        ∏ w' ∈ edgeChildrenFinset hT.isKGraph.finite_vertexSet u e',
          matchingPoly k (childTree T u e' w')) *
        ∏ w ∈ edgeChildrenFinset hT.isKGraph.finite_vertexSet u e,
          matchingPoly k (deleteVert (childTree T u e w) w) := by
  let hVfin := hT.isKGraph.finite_vertexSet
  let incF := (T.finite_incEdges hVfin u).toFinset
  let wFin : Set V → Finset V := edgeChildrenFinset hVfin u
  let S := incF.sigma wFin
  have hmem_S : ∀ {p : Σ _ : Set V, V}, p ∈ S ↔ p.1 ∈ T.incEdges u ∧ p.2 ∈ p.1 \ {u} := by
    intro ⟨f, w⟩
    simp only [S, incF, wFin, Finset.mem_sigma, Set.Finite.mem_toFinset, mem_edgeChildrenFinset_iff]
    exact ⟨fun ⟨hf, _, hw⟩ ↦ ⟨hf, hw⟩,
      fun ⟨hf, hw⟩ ↦ ⟨hf, ⟨T.mem_vertexSet_of_mem_edgeSet hf.1 hw.1, hw⟩⟩⟩
  let B : (Σ _ : Set V, V) → Set V := fun p ↦
    if p.1 = e then V(childTree T u e p.2) \ {p.2} else V(childTree T u p.1 p.2)
  have hB_sub : ∀ {p : Σ _ : Set V, V}, p ∈ S → B p ⊆ V(childTree T u p.1 p.2) := fun {p} _ ↦ by
    dsimp only [B]; split_ifs with hpe
    · subst hpe; exact Set.sdiff_subset
    · exact Set.Subset.rfl
  have hB_disj_e : ∀ {p : Σ _ : Set V, V}, p ∈ S → Disjoint (B p) e := by
    intro ⟨f, w⟩ hp
    obtain ⟨hf_inc, hw_diff⟩ := hmem_S.mp hp
    dsimp only [B]; split_ifs with hfe
    · subst hfe
      rw [Set.disjoint_left]
      intro x ⟨hxC, hxw⟩ hxe
      have hxu : x ≠ u := fun h ↦ hT.notMem_childTree_vertexSet_root u f w (h ▸ hxC)
      have hxC' : x ∈ V(childTree T u f x) := hT.mem_childTree_vertexSet_self hf_inc ⟨hxe, hxu⟩
      exact Set.disjoint_left.mp
        (hT.disjoint_childTree_vertexSet hf_inc hf_inc hw_diff ⟨hxe, hxu⟩
          (fun h ↦ hxw (Prod.mk.inj h).2.symm)) hxC hxC'
    · rw [Set.disjoint_left]
      intro x hxC hxe
      have hxu : x ≠ u := fun h ↦ hT.notMem_childTree_vertexSet_root u f w (h ▸ hxC)
      have hxC' : x ∈ V(childTree T u e x) := hT.mem_childTree_vertexSet_self he ⟨hxe, hxu⟩
      exact Set.disjoint_left.mp
        (hT.disjoint_childTree_vertexSet hf_inc he hw_diff ⟨hxe, hxu⟩
          (fun h ↦ hfe (Prod.mk.inj h).1)) hxC hxC'
  have hdisj : (S : Set (Σ _ : Set V, V)).PairwiseDisjoint B := fun p₁ hp₁ p₂ hp₂ hne ↦ by
    obtain ⟨hf₁, hw₁⟩ := hmem_S.mp hp₁
    obtain ⟨hf₂, hw₂⟩ := hmem_S.mp hp₂
    exact (hT.disjoint_childTree_vertexSet hf₁ hf₂ hw₁ hw₂
      (fun heq ↦ hne (Sigma.ext (Prod.mk.inj heq).1 (heq_of_eq (Prod.mk.inj heq).2)))).mono
      (hB_sub hp₁) (hB_sub hp₂)
  have hV_part : ∀ x, x ∈ V(deleteEdgeVerts T e) ↔ ∃ p ∈ S, x ∈ B p := fun x ↦ by
    rw [deleteEdgeVerts_vertexSet]
    constructor
    · rintro ⟨hxT, hxe⟩
      have hx_del : x ∈ V(deleteVert T u) := by
        rw [deleteVert_vertexSet]; exact ⟨hxT, fun hxu ↦ hxe (hxu ▸ he.2)⟩
      obtain ⟨f, hf, w, hw, hxC⟩ := exists_incEdge_mem_childTree_of_mem_deleteVert hT hu hx_del
      refine ⟨⟨f, w⟩, hmem_S.mpr ⟨hf, hw⟩, ?_⟩
      dsimp only [B]; split_ifs with hfe
      · subst hfe; exact ⟨hxC, fun hxw ↦ hxe (hxw ▸ hw.1)⟩
      · exact hxC
    · rintro ⟨p, hp, hxB⟩
      exact ⟨(hT.isSubhypergraph_childTree u p.1 p.2).1 (hB_sub hp hxB),
        Set.disjoint_left.mp (hB_disj_e hp) hxB⟩
  have hE_part : ∀ g ∈ E(deleteEdgeVerts T e), ∃ p ∈ S, g ⊆ B p := fun g hg ↦ by
    obtain ⟨hgT, hdge⟩ := mem_deleteEdgeVerts_edgeSet_iff.mp hg
    have hgu : u ∉ g := fun hug ↦ Set.disjoint_left.mp hdge hug he.2
    obtain ⟨z, hzg⟩ := hT.isKGraph.hasNonemptyEdges (by omega) g hgT
    have hz_del : z ∈ V(deleteVert T u) := by
      rw [deleteVert_vertexSet]
      exact ⟨T.mem_vertexSet_of_mem_edgeSet hgT hzg, fun hzu ↦ hgu (hzu ▸ hzg)⟩
    obtain ⟨f, hf, w, hw, hzC⟩ := exists_incEdge_mem_childTree_of_mem_deleteVert hT hu hz_del
    have hgf : g ≠ f := fun hgf ↦ hgu (hgf ▸ hf.2)
    have hg_subC : g ⊆ V(childTree T u f w) := by
      rw [hT.childTree_vertexSet hf hw] at hzC ⊢
      have hg_del : g ∈ E(T.deleteEdge f) := mem_deleteEdge_edgeSet_iff.mpr ⟨hgT, hgf⟩
      exact fun y hyg ↦ mem_componentOf_iff.mpr <|
        (mem_componentOf_iff.mp hzC).trans (VertReachable.of_mem_edgeSet hg_del hzg hyg)
    refine ⟨⟨f, w⟩, hmem_S.mpr ⟨hf, hw⟩, ?_⟩
    dsimp only [B]; split_ifs with hfe
    · subst hfe
      exact Set.subset_sdiff.mpr ⟨hg_subC, Set.disjoint_singleton_right.mpr fun hwg ↦
        Set.disjoint_left.mp hdge hwg hw.1⟩
    · exact hg_subC
  rw [matchingPoly_eq_prod_induce_of_partition (by omega) (hT.isKGraph.deleteEdgeVerts e) S B
    hdisj hV_part hE_part, Finset.prod_sigma]
  have he_mem : e ∈ incF := (Set.Finite.mem_toFinset _).mpr he
  rw [← Finset.prod_erase_mul _ _ he_mem]
  congr 1
  · refine Finset.prod_congr rfl fun f hf ↦ Finset.prod_congr rfl fun w hw ↦ ?_
    obtain ⟨hfe, hf_mem⟩ := Finset.mem_erase.mp hf
    have hf_inc : f ∈ T.incEdges u := (Set.Finite.mem_toFinset _).mp hf_mem
    have hw_diff : w ∈ f \ {u} := (mem_edgeChildrenFinset_iff_of_mem_edgeSet hf_inc.1).mp hw
    have hpS : (⟨f, w⟩ : Σ _ : Set V, V) ∈ S := hmem_S.mpr ⟨hf_inc, hw_diff⟩
    have hdisj_f : Disjoint V(childTree T u f w) e := by simpa [B, hfe] using hB_disj_e hpS
    have hsub_f : (deleteEdgeVerts T e).induce (B ⟨f, w⟩) = childTree T u f w := by
      have hBf : B ⟨f, w⟩ = V(childTree T u f w) := by simp [B, hfe]
      rw [hBf]; ext x
      · simp only [induce_vertexSet, deleteEdgeVerts_vertexSet, Set.mem_inter_iff, Set.mem_sdiff]
        exact ⟨fun ⟨_, hxC⟩ ↦ hxC,
          fun hxC ↦ ⟨⟨(hT.isSubhypergraph_childTree u f w).1 hxC,
            Set.disjoint_left.mp hdisj_f hxC⟩, hxC⟩⟩
      · simp only [mem_induce_edgeSet_iff, mem_deleteEdgeVerts_edgeSet_iff]
        have hE_child : x ∈ E(childTree T u f w) ↔ x ∈ E(T) ∧ x ⊆ V(childTree T u f w) := by
          conv_lhs => rw [hT.childTree_eq_induce_deleteEdge hf_inc hw_diff]
          rw [mem_induce_edgeSet_iff, ← hT.childTree_vertexSet hf_inc hw_diff]
        rw [hE_child]
        exact ⟨fun ⟨⟨hgT, _⟩, hgC⟩ ↦ ⟨hgT, hgC⟩,
          fun ⟨hgT, hgC⟩ ↦ ⟨⟨hgT, hdisj_f.mono_left hgC⟩, hgC⟩⟩
    rw [hsub_f]
  · refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hw_diff : w ∈ e \ {u} := (mem_edgeChildrenFinset_iff_of_mem_edgeSet he.1).mp hw
    have hpS : (⟨e, w⟩ : Σ _ : Set V, V) ∈ S := hmem_S.mpr ⟨he, hw_diff⟩
    have hdisj_w : Disjoint (V(childTree T u e w) \ {w}) e := by simpa [B] using hB_disj_e hpS
    have hsub_w : (deleteEdgeVerts T e).induce (B ⟨e, w⟩) = deleteVert (childTree T u e w) w := by
      have hBw : B ⟨e, w⟩ = V(childTree T u e w) \ {w} := by simp [B]
      rw [hBw]; ext x
      · simp only [induce_vertexSet, deleteEdgeVerts_vertexSet, deleteVert_vertexSet,
          Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, hxCw⟩ ↦ hxCw,
          fun hxCw ↦ ⟨⟨(hT.isSubhypergraph_childTree u e w).1 hxCw.1,
            Set.disjoint_left.mp hdisj_w hxCw⟩, hxCw⟩⟩
      · simp only [mem_induce_edgeSet_iff, mem_deleteEdgeVerts_edgeSet_iff,
          mem_deleteVert_edgeSet_iff]
        have hE_child : x ∈ E(childTree T u e w) ↔ x ∈ E(T) ∧ x ⊆ V(childTree T u e w) := by
          conv_lhs => rw [hT.childTree_eq_induce_deleteEdge he hw_diff]
          rw [mem_induce_edgeSet_iff, ← hT.childTree_vertexSet he hw_diff]
        rw [hE_child, Set.subset_sdiff, Set.disjoint_singleton_right]
        exact ⟨fun ⟨⟨hgT, _⟩, hgC, hgw⟩ ↦ ⟨⟨hgT, hgC⟩, hgw⟩,
          fun ⟨⟨hgT, hgC⟩, hgw⟩ ↦ ⟨⟨hgT, hdisj_w.mono_left (Set.subset_sdiff.mpr
            ⟨hgC, Set.disjoint_singleton_right.mpr hgw⟩)⟩, hgC, hgw⟩⟩
    rw [hsub_w]

end RootedDecomposition

end Papers.arxiv_2605_14882
