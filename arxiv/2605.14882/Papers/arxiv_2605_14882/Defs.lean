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

public import PaperLib.Combinatorics.Hypergraph.Metric
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.Order.IntermediateValue

/-!
# Matching Polynomials, Largest Matching Roots, Shifting, and Coalescence of `k`-Graphs

Foundational hypergraph operations, matching polynomial identities, largest matching root API,
Erdős–Ko–Rado shifting, and vertex coalescence for finite `k`-uniform hypergraphs (`k`-graphs).

## Main declarations

- `IsKGraph`, `IsSpanningSubhypergraph`, `IsProperSubhypergraph`, `IsProperSpanningSubhypergraph`,
  `deleteEdgeVerts`, `deleteVert`, `disjointUnion`, `unionDisjoint`,
  `disjointUnionIsoUnionDisjoint`.
- `IsMatching`, `IsRMatching`, `matchingCount`, `matchingPoly`, `largestMatchingRoot`.
- `shiftEdge`, `shiftHypergraph`, `coalesce`, `coalesceMulti`.

## Source correspondence

- `arXiv:2605.14882v1`, Section 1.1 (Eq. (1)), Definition 1.3, Section 2.1
  & Lemma 2.1, and Section 2.3 (lines 176–205, 697–716, 861–899, 1001–1005).
-/

public section

open scoped Finset
open Hypergraph Polynomial

namespace Papers.arxiv_2605_14882

section KGraphsAndOperations

variable {V V₁ V₂ : Type*}

/-- A finite `k`-uniform hypergraph (`k`-graph): `V(H)` is finite and `H` is `k`-uniform. -/
@[nolint defsWithUnderscore]
def IsKGraph (k : ℕ) (H : Hypergraph V) : Prop := V(H).Finite ∧ H.IsUniform k
lemma isKGraph_def (k : ℕ) (H : Hypergraph V) : IsKGraph k H ↔ V(H).Finite ∧ H.IsUniform k := by rfl
@[simp, grind =] theorem isKGraph_iff {k : ℕ} {H : Hypergraph V} :
    IsKGraph k H ↔ V(H).Finite ∧ H.IsUniform k := by rfl
theorem IsKGraph.finite_vertexSet {k : ℕ} {H : Hypergraph V} (h : IsKGraph k H) :
    V(H).Finite := h.1
theorem IsKGraph.isUniform {k : ℕ} {H : Hypergraph V} (h : IsKGraph k H) : H.IsUniform k := h.2
theorem IsKGraph.finite_edgeSet {k : ℕ} {H : Hypergraph V} (h : IsKGraph k H) : E(H).Finite :=
  H.finite_edgeSet_of_finite_vertexSet h.1
theorem IsKGraph.hasNonemptyEdges {k : ℕ} {H : Hypergraph V} (h : IsKGraph k H) (hk : 1 ≤ k) :
    H.HasNonemptyEdges := h.2.hasNonemptyEdges hk
theorem isKGraph_bot (k : ℕ) : IsKGraph k (⊥ : Hypergraph V) := ⟨Set.finite_empty, bot_isUniform k⟩
theorem isKGraph_trivialOn (k : ℕ) {s : Set V} (hs : s.Finite) : IsKGraph k (trivialOn s) :=
  ⟨hs, trivialOn_isUniform s k⟩
theorem IsKGraph.of_isSubhypergraph {k : ℕ} {G H : Hypergraph V} (hH : IsKGraph k H)
    (hsub : G.IsSubhypergraph H) : IsKGraph k G :=
  ⟨hH.finite_vertexSet.subset hsub.1, fun e he ↦ hH.isUniform e (hsub.2 he)⟩

/-- Hypergraph isomorphisms preserve the `k`-graph property in both directions. -/
theorem Iso.isKGraph_iff {k : ℕ} {G : Hypergraph V₁} {H : Hypergraph V₂} (φ : G.Iso H) :
    IsKGraph k G ↔ IsKGraph k H := by
  have hfin : V(G).Finite ↔ V(H).Finite := by
    rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]
    exact ⟨fun _ ↦ Finite.of_equiv _ φ.toEquiv, fun _ ↦ Finite.of_equiv _ φ.toEquiv.symm⟩
  exact and_congr hfin φ.isUniform_iff

/-- `G` is a *spanning subhypergraph* of `H` if `V(G) = V(H)` and `E(G) ⊆ E(H)`. -/
@[nolint defsWithUnderscore]
def IsSpanningSubhypergraph (G H : Hypergraph V) : Prop := V(G) = V(H) ∧ E(G) ⊆ E(H)
lemma isSpanningSubhypergraph_def (G H : Hypergraph V) :
    IsSpanningSubhypergraph G H ↔ V(G) = V(H) ∧ E(G) ⊆ E(H) := by rfl
@[simp, grind =] theorem isSpanningSubhypergraph_iff {G H : Hypergraph V} :
    IsSpanningSubhypergraph G H ↔ V(G) = V(H) ∧ E(G) ⊆ E(H) := by rfl
theorem IsSpanningSubhypergraph.isSubhypergraph {G H : Hypergraph V}
    (h : IsSpanningSubhypergraph G H) : G.IsSubhypergraph H := ⟨h.1.le, h.2⟩
theorem IsSpanningSubhypergraph.refl (H : Hypergraph V) : IsSpanningSubhypergraph H H :=
  ⟨rfl, Set.Subset.rfl⟩
theorem IsSpanningSubhypergraph.trans {G H K : Hypergraph V}
    (h₁ : IsSpanningSubhypergraph G H) (h₂ : IsSpanningSubhypergraph H K) :
    IsSpanningSubhypergraph G K := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- `G` is a *proper subhypergraph* of `H` if `G` is a subhypergraph of `H` and `G ≠ H`. -/
@[nolint defsWithUnderscore]
def IsProperSubhypergraph (G H : Hypergraph V) : Prop := G.IsSubhypergraph H ∧ G ≠ H
lemma isProperSubhypergraph_def (G H : Hypergraph V) :
    IsProperSubhypergraph G H ↔ G.IsSubhypergraph H ∧ G ≠ H := by rfl
@[simp, grind =] theorem isProperSubhypergraph_iff {G H : Hypergraph V} :
    IsProperSubhypergraph G H ↔ G.IsSubhypergraph H ∧ G ≠ H := by rfl
theorem IsProperSubhypergraph.isSubhypergraph {G H : Hypergraph V}
    (h : IsProperSubhypergraph G H) : G.IsSubhypergraph H := h.1

/-- `G` is a *proper spanning subhypergraph* of `H` if `G` is spanning and `G ≠ H`. -/
@[nolint defsWithUnderscore]
def IsProperSpanningSubhypergraph (G H : Hypergraph V) : Prop :=
  IsSpanningSubhypergraph G H ∧ G ≠ H
lemma isProperSpanningSubhypergraph_def (G H : Hypergraph V) :
    IsProperSpanningSubhypergraph G H ↔ IsSpanningSubhypergraph G H ∧ G ≠ H := by rfl
@[simp, grind =] theorem isProperSpanningSubhypergraph_iff {G H : Hypergraph V} :
    IsProperSpanningSubhypergraph G H ↔ IsSpanningSubhypergraph G H ∧ G ≠ H := by rfl
theorem IsProperSpanningSubhypergraph.isProperSubhypergraph {G H : Hypergraph V}
    (h : IsProperSpanningSubhypergraph G H) : IsProperSubhypergraph G H :=
  ⟨h.1.isSubhypergraph, h.2⟩
theorem isProperSpanningSubhypergraph_iff_ssubset {G H : Hypergraph V} :
    IsProperSpanningSubhypergraph G H ↔ V(G) = V(H) ∧ E(G) ⊂ E(H) := by
  rw [isProperSpanningSubhypergraph_def, isSpanningSubhypergraph_def, ssubset_iff_subset_ne]
  exact ⟨fun ⟨⟨hV, hE⟩, hne⟩ ↦ ⟨hV, hE, fun hEe ↦ hne (Hypergraph.ext hV hEe)⟩,
    fun ⟨hV, hE, hEe⟩ ↦ ⟨⟨hV, hE⟩, fun heq ↦ hEe (congrArg Hypergraph.edgeSet heq)⟩⟩
theorem isProperSpanningSubhypergraph_deleteEdge {H : Hypergraph V} {e : Set V} (he : e ∈ E(H)) :
    IsProperSpanningSubhypergraph (H.deleteEdge e) H :=
  isProperSpanningSubhypergraph_iff_ssubset.mpr ⟨rfl, Set.sdiff_subset, fun hsub ↦ (hsub he).2 rfl⟩

/-- Deletion of all vertices of `e` and their incident hyperedges (`H - e`). -/
@[nolint defsWithUnderscore]
def deleteEdgeVerts (H : Hypergraph V) (e : Set V) : Hypergraph V := H.induce (V(H) \ e)
lemma deleteEdgeVerts_def (H : Hypergraph V) (e : Set V) :
    deleteEdgeVerts H e = H.induce (V(H) \ e) := by rfl
@[simp] theorem deleteEdgeVerts_vertexSet (H : Hypergraph V) (e : Set V) :
    V(deleteEdgeVerts H e) = V(H) \ e := by ext x; simp [deleteEdgeVerts_def]
theorem deleteEdgeVerts_edgeSet (H : Hypergraph V) (e : Set V) :
    E(deleteEdgeVerts H e) = {f ∈ E(H) | f ⊆ V(H) \ e} := by rfl
@[simp, grind =] theorem mem_deleteEdgeVerts_edgeSet_iff {H : Hypergraph V} {e f : Set V} :
    f ∈ E(deleteEdgeVerts H e) ↔ f ∈ E(H) ∧ Disjoint f e := by
  simp only [deleteEdgeVerts_def, mem_induce_edgeSet_iff, Set.subset_sdiff]
  exact ⟨fun ⟨hf, _, hd⟩ ↦ ⟨hf, hd⟩, fun ⟨hf, hd⟩ ↦ ⟨hf, H.subset_vertexSet_of_mem_edgeSet hf, hd⟩⟩
theorem isSubhypergraph_deleteEdgeVerts (H : Hypergraph V) (e : Set V) :
    (deleteEdgeVerts H e).IsSubhypergraph H := H.isSubhypergraph_induce (V(H) \ e)
theorem IsKGraph.deleteEdgeVerts {k : ℕ} {H : Hypergraph V} (hH : IsKGraph k H) (e : Set V) :
    IsKGraph k (Papers.arxiv_2605_14882.deleteEdgeVerts H e) :=
  hH.of_isSubhypergraph (isSubhypergraph_deleteEdgeVerts H e)
theorem order_deleteEdgeVerts {k : ℕ} {H : Hypergraph V} (hH : IsKGraph k H) {e : Set V}
    (he : e ∈ E(H)) : (deleteEdgeVerts H e).order + k = H.order := by
  rw [order_def, order_def, deleteEdgeVerts_vertexSet, ← hH.isUniform.ncard_eq he]
  exact Set.ncard_sdiff_add_ncard_of_subset (H.subset_vertexSet_of_mem_edgeSet he)
    hH.finite_vertexSet
theorem isProperSubhypergraph_deleteEdgeVerts {k : ℕ} {H : Hypergraph V} (hk : 1 ≤ k)
    (hH : IsKGraph k H) {e : Set V} (he : e ∈ E(H)) :
    IsProperSubhypergraph (deleteEdgeVerts H e) H := by
  refine ⟨isSubhypergraph_deleteEdgeVerts H e, fun heq ↦ ?_⟩
  obtain ⟨v, hv⟩ := hH.hasNonemptyEdges hk e he
  have hv' : v ∈ V(deleteEdgeVerts H e) := heq.symm ▸ H.mem_vertexSet_of_mem_edgeSet he hv
  exact (deleteEdgeVerts_vertexSet H e ▸ hv').2 hv

/-- Single-vertex deletion (`H - u`): the subhypergraph induced on `V(H) \ {u}`. -/
@[nolint defsWithUnderscore]
def deleteVert (H : Hypergraph V) (u : V) : Hypergraph V := H.induce (V(H) \ {u})
lemma deleteVert_def (H : Hypergraph V) (u : V) : deleteVert H u = H.induce (V(H) \ {u}) := by rfl
lemma deleteVert_eq_deleteEdgeVerts (H : Hypergraph V) (u : V) :
    deleteVert H u = deleteEdgeVerts H {u} := by rfl
@[simp] theorem deleteVert_vertexSet (H : Hypergraph V) (u : V) :
    V(deleteVert H u) = V(H) \ {u} := by ext x; simp [deleteVert_def]
theorem deleteVert_edgeSet (H : Hypergraph V) (u : V) :
    E(deleteVert H u) = {e ∈ E(H) | u ∉ e} := by ext e; simp [deleteVert_eq_deleteEdgeVerts]
@[simp, grind =] theorem mem_deleteVert_edgeSet_iff {H : Hypergraph V} {u : V} {e : Set V} :
    e ∈ E(deleteVert H u) ↔ e ∈ E(H) ∧ u ∉ e := by simp [deleteVert_eq_deleteEdgeVerts]
theorem isSubhypergraph_deleteVert (H : Hypergraph V) (u : V) :
    (deleteVert H u).IsSubhypergraph H := H.isSubhypergraph_induce (V(H) \ {u})
theorem IsKGraph.deleteVert {k : ℕ} {H : Hypergraph V} (hH : IsKGraph k H) (u : V) :
    IsKGraph k (Papers.arxiv_2605_14882.deleteVert H u) :=
  hH.of_isSubhypergraph (isSubhypergraph_deleteVert H u)
theorem order_deleteVert {H : Hypergraph V} (hV : V(H).Finite) {u : V} (hu : u ∈ V(H)) :
    (deleteVert H u).order + 1 = H.order := by
  rw [order_def, order_def, deleteVert_vertexSet, ← Set.ncard_singleton u]
  exact Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hu) hV

/-- Union of two hypergraphs on `V` (`vertexSet := V(G) ∪ V(H)`, `edgeSet := E(G) ∪ E(H)`). -/
@[nolint defsWithUnderscore]
def unionDisjoint (G H : Hypergraph V) : Hypergraph V where
  vertexSet := V(G) ∪ V(H)
  edgeSet := E(G) ∪ E(H)
  subset_vertexSet_of_mem_edgeSet' := fun _ h ↦ h.elim
    (fun he ↦ (G.subset_vertexSet_of_mem_edgeSet he).trans Set.subset_union_left)
    (fun he ↦ (H.subset_vertexSet_of_mem_edgeSet he).trans Set.subset_union_right)
lemma unionDisjoint_def (G H : Hypergraph V) :
    V(unionDisjoint G H) = V(G) ∪ V(H) ∧ E(unionDisjoint G H) = E(G) ∪ E(H) := ⟨by rfl, by rfl⟩
@[simp] theorem unionDisjoint_vertexSet (G H : Hypergraph V) :
    V(unionDisjoint G H) = V(G) ∪ V(H) := by rfl
@[simp] theorem unionDisjoint_edgeSet (G H : Hypergraph V) :
    E(unionDisjoint G H) = E(G) ∪ E(H) := by rfl
@[grind =] theorem mem_unionDisjoint_vertexSet_iff {G H : Hypergraph V} {x : V} :
    x ∈ V(unionDisjoint G H) ↔ x ∈ V(G) ∨ x ∈ V(H) := by rfl
@[grind =] theorem mem_unionDisjoint_edgeSet_iff {G H : Hypergraph V} {e : Set V} :
    e ∈ E(unionDisjoint G H) ↔ e ∈ E(G) ∨ e ∈ E(H) := by rfl
theorem IsKGraph.unionDisjoint {k : ℕ} {G H : Hypergraph V} (hG : IsKGraph k G)
    (hH : IsKGraph k H) : IsKGraph k (Papers.arxiv_2605_14882.unionDisjoint G H) :=
  ⟨hG.finite_vertexSet.union hH.finite_vertexSet,
    fun e h ↦ h.elim (hG.isUniform e) (hH.isUniform e)⟩
theorem order_unionDisjoint {G H : Hypergraph V} (hG : V(G).Finite) (hH : V(H).Finite)
    (hd : Disjoint V(G) V(H)) : (unionDisjoint G H).order = G.order + H.order :=
  Set.ncard_union_eq hd hG hH
private lemma disjoint_edgeSet_of_disjoint_vertexSet {G H : Hypergraph V}
    (hne : G.HasNonemptyEdges) (hd : Disjoint V(G) V(H)) : Disjoint E(G) E(H) :=
  Set.disjoint_left.mpr fun e heG heH ↦
    let ⟨_, hv⟩ := hne e heG
    Set.disjoint_left.mp hd (G.mem_vertexSet_of_mem_edgeSet heG hv)
      (H.mem_vertexSet_of_mem_edgeSet heH hv)
theorem size_unionDisjoint {k : ℕ} {G H : Hypergraph V} (hk : 1 ≤ k) (hG : IsKGraph k G)
    (hH : IsKGraph k H) (hd : Disjoint V(G) V(H)) :
    (unionDisjoint G H).size = G.size + H.size :=
  Set.ncard_union_eq (disjoint_edgeSet_of_disjoint_vertexSet (hG.hasNonemptyEdges hk) hd)
    hG.finite_edgeSet hH.finite_edgeSet

/-- External disjoint union `G ⊕ H` on `V₁ ⊕ V₂`. -/
@[nolint defsWithUnderscore]
def disjointUnion (G : Hypergraph V₁) (H : Hypergraph V₂) : Hypergraph (V₁ ⊕ V₂) :=
  unionDisjoint (G.image Sum.inl) (H.image Sum.inr)
lemma disjointUnion_def (G : Hypergraph V₁) (H : Hypergraph V₂) :
    disjointUnion G H = unionDisjoint (G.image Sum.inl) (H.image Sum.inr) := by rfl
theorem disjointUnion_vertexSet (G : Hypergraph V₁) (H : Hypergraph V₂) :
    V(disjointUnion G H) = Sum.inl '' V(G) ∪ Sum.inr '' V(H) := by rfl
theorem disjointUnion_edgeSet (G : Hypergraph V₁) (H : Hypergraph V₂) :
    E(disjointUnion G H) = Set.image Sum.inl '' E(G) ∪ Set.image Sum.inr '' E(H) := by rfl
@[simp, grind =] theorem mem_disjointUnion_vertexSet_inl {G : Hypergraph V₁} {H : Hypergraph V₂}
    {x : V₁} : Sum.inl x ∈ V(disjointUnion G H) ↔ x ∈ V(G) := by simp [disjointUnion_def]
@[simp, grind =] theorem mem_disjointUnion_vertexSet_inr {G : Hypergraph V₁} {H : Hypergraph V₂}
    {y : V₂} : Sum.inr y ∈ V(disjointUnion G H) ↔ y ∈ V(H) := by simp [disjointUnion_def]
@[simp, grind =] theorem mem_disjointUnion_edgeSet_iff {G : Hypergraph V₁} {H : Hypergraph V₂}
    {f : Set (V₁ ⊕ V₂)} : f ∈ E(disjointUnion G H) ↔
      (∃ e ∈ E(G), Sum.inl '' e = f) ∨ (∃ e ∈ E(H), Sum.inr '' e = f) := by rfl

private noncomputable def isoImageOfInjOn (G : Hypergraph V₁) (f : V₁ → V₂)
    (hf : Set.InjOn f V(G)) : G.Iso (G.image f) := by
  let g : V(G) → V(G.image f) := fun x ↦ ⟨f x.1, Set.mem_image_of_mem f x.2⟩
  have hbij : Function.Bijective g :=
    ⟨fun x y h ↦ Subtype.ext (hf x.2 y.2 (congrArg Subtype.val h)),
      fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let eqv := Equiv.ofBijective g hbij
  have happ : ∀ x : V(G), (eqv x : V₂) = f x.1 :=
    fun x ↦ congrArg Subtype.val (Equiv.ofBijective_apply g hbij x)
  have hmap_eq : ∀ s ⊆ V(G), Hypergraph.mapSet eqv s = f '' s := fun s hs ↦ Set.ext fun y ↦ by
    simp only [Hypergraph.mem_mapSet_iff, Set.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x.1, hx, (happ x).symm.trans hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hs hx⟩, hx, (happ ⟨x, hs hx⟩).trans hxy⟩⟩
  refine Iso.ofBijectiveEdges eqv (fun e he ↦ ?_) (fun e' he' ↦ ?_)
  · rw [hmap_eq e (G.subset_vertexSet_of_mem_edgeSet he)]; exact Set.mem_image_of_mem _ he
  · rcases he' with ⟨e, he, rfl⟩
    have hsub := G.subset_vertexSet_of_mem_edgeSet he
    rw [← hmap_eq e hsub, Hypergraph.mapSet_symm_mapSet eqv hsub]; exact he

private lemma disjoint_image_inl_inr (G : Hypergraph V₁) (H : Hypergraph V₂) :
    Disjoint V(G.image (Sum.inl : V₁ → V₁ ⊕ V₂)) V(H.image (Sum.inr : V₂ → V₁ ⊕ V₂)) := by
  rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h

theorem IsKGraph.disjointUnion {k : ℕ} {G : Hypergraph V₁} {H : Hypergraph V₂}
    (hG : IsKGraph k G) (hH : IsKGraph k H) :
    IsKGraph k (Papers.arxiv_2605_14882.disjointUnion G H) := by
  let φG := isoImageOfInjOn G (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective.injOn
  let φH := isoImageOfInjOn H (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective.injOn
  exact ((Iso.isKGraph_iff φG).mp hG).unionDisjoint ((Iso.isKGraph_iff φH).mp hH)

theorem order_disjointUnion {G : Hypergraph V₁} {H : Hypergraph V₂} (hG : V(G).Finite)
    (hH : V(H).Finite) : (disjointUnion G H).order = G.order + H.order := by
  let φG := isoImageOfInjOn G (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective.injOn
  let φH := isoImageOfInjOn H (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective.injOn
  rw [disjointUnion_def, order_unionDisjoint (hG.image _) (hH.image _) (disjoint_image_inl_inr G H),
    ← φG.order_eq, ← φH.order_eq]

theorem size_disjointUnion {k : ℕ} {G : Hypergraph V₁} {H : Hypergraph V₂} (hk : 1 ≤ k)
    (hG : IsKGraph k G) (hH : IsKGraph k H) : (disjointUnion G H).size = G.size + H.size := by
  let φG := isoImageOfInjOn G (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective.injOn
  let φH := isoImageOfInjOn H (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective.injOn
  rw [disjointUnion_def, size_unionDisjoint hk ((Iso.isKGraph_iff φG).mp hG)
    ((Iso.isKGraph_iff φH).mp hH) (disjoint_image_inl_inr G H), ← φG.size_eq, ← φH.size_eq]

/-- Canonical hypergraph isomorphism `(disjointUnion G H).Iso (unionDisjoint G H)` when
`Disjoint V(G) V(H)`. -/
@[nolint defsWithUnderscore]
noncomputable def disjointUnionIsoUnionDisjoint {G H : Hypergraph V}
    (hd : Disjoint V(G) V(H)) : (disjointUnion G H).Iso (unionDisjoint G H) := by
  let toFun : V(disjointUnion G H) → V(unionDisjoint G H) := fun x ↦
    match x.1, x.2 with
    | Sum.inl a, hx => ⟨a, Or.inl (mem_disjointUnion_vertexSet_inl.mp hx)⟩
    | Sum.inr b, hx => ⟨b, Or.inr (mem_disjointUnion_vertexSet_inr.mp hx)⟩
  have hbij : Function.Bijective toFun := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨z, hz⟩ ↦ hz.elim
      (fun hzG ↦ ⟨⟨Sum.inl z, mem_disjointUnion_vertexSet_inl.mpr hzG⟩, rfl⟩)
      (fun hzH ↦ ⟨⟨Sum.inr z, mem_disjointUnion_vertexSet_inr.mpr hzH⟩, rfl⟩)⟩
    rcases x with ⟨a | a, hx⟩ <;> rcases y with ⟨b | b, hy⟩
    · exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val hxy))
    · have hab : a = b := by simpa [toFun] using congrArg Subtype.val hxy
      exact (Set.disjoint_left.mp hd (mem_disjointUnion_vertexSet_inl.mp hx)
        (hab ▸ mem_disjointUnion_vertexSet_inr.mp hy)).elim
    · have hab : a = b := by simpa [toFun] using congrArg Subtype.val hxy
      exact (Set.disjoint_left.mp hd (mem_disjointUnion_vertexSet_inl.mp hy)
        (hab.symm ▸ mem_disjointUnion_vertexSet_inr.mp hx)).elim
    · exact Subtype.ext (congrArg Sum.inr (congrArg Subtype.val hxy))
  let eqv := Equiv.ofBijective toFun hbij
  have hmap_inl : ∀ s ⊆ V(G), Hypergraph.mapSet eqv (Sum.inl '' s) = s :=
    fun s hs ↦ Set.ext fun z ↦ by
      simp only [Hypergraph.mem_mapSet_iff, eqv]
      refine ⟨?_, fun hz ↦ ⟨⟨Sum.inl z, mem_disjointUnion_vertexSet_inl.mpr (hs hz)⟩,
        Set.mem_image_of_mem _ hz, rfl⟩⟩
      rintro ⟨⟨a | _, _⟩, hmem, hval⟩
      · have ha : a = z := by simpa [toFun] using hval
        subst ha; simpa using hmem
      · simp at hmem
  have hmap_inr : ∀ s ⊆ V(H), Hypergraph.mapSet eqv (Sum.inr '' s) = s :=
    fun s hs ↦ Set.ext fun z ↦ by
      simp only [Hypergraph.mem_mapSet_iff, eqv]
      refine ⟨?_, fun hz ↦ ⟨⟨Sum.inr z, mem_disjointUnion_vertexSet_inr.mpr (hs hz)⟩,
        Set.mem_image_of_mem _ hz, rfl⟩⟩
      rintro ⟨⟨_ | b, _⟩, hmem, hval⟩
      · simp at hmem
      · have hb : b = z := by simpa [toFun] using hval
        subst hb; simpa using hmem
  refine Iso.ofBijectiveEdges eqv ?_ ?_
  · rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · rw [hmap_inl e (G.subset_vertexSet_of_mem_edgeSet he)]; exact Or.inl he
    · rw [hmap_inr e (H.subset_vertexSet_of_mem_edgeSet he)]; exact Or.inr he
  · rintro e (he | he)
    · have hsub : Sum.inl '' e ⊆ V(disjointUnion G H) :=
        (Set.image_mono (G.subset_vertexSet_of_mem_edgeSet he)).trans Set.subset_union_left
      rw [← hmap_inl e (G.subset_vertexSet_of_mem_edgeSet he),
        Hypergraph.mapSet_symm_mapSet eqv hsub]; exact Or.inl ⟨e, he, rfl⟩
    · have hsub : Sum.inr '' e ⊆ V(disjointUnion G H) :=
        (Set.image_mono (H.subset_vertexSet_of_mem_edgeSet he)).trans Set.subset_union_right
      rw [← hmap_inr e (H.subset_vertexSet_of_mem_edgeSet he),
        Hypergraph.mapSet_symm_mapSet eqv hsub]; exact Or.inr ⟨e, he, rfl⟩

end KGraphsAndOperations

section MatchingPolynomial

variable {V V₁ V₂ : Type*}

/-- A *matching* in `H` is a family `M ⊆ E(H)` of pairwise vertex-disjoint hyperedges. -/
@[nolint defsWithUnderscore]
def IsMatching (H : Hypergraph V) (M : Set (Set V)) : Prop := M ⊆ E(H) ∧ M.PairwiseDisjoint id
lemma isMatching_def (H : Hypergraph V) (M : Set (Set V)) :
    IsMatching H M ↔ M ⊆ E(H) ∧ M.PairwiseDisjoint id := by rfl
@[simp, grind =] theorem isMatching_iff {H : Hypergraph V} {M : Set (Set V)} :
    IsMatching H M ↔ M ⊆ E(H) ∧ M.PairwiseDisjoint id := by rfl
theorem isMatching_empty (H : Hypergraph V) : IsMatching H ∅ :=
  ⟨Set.empty_subset _, Set.pairwiseDisjoint_empty⟩

/-- An *`r`-matching* in `H` is a finite matching `M` of cardinality `r`. -/
@[nolint defsWithUnderscore]
def IsRMatching (H : Hypergraph V) (r : ℕ) (M : Set (Set V)) : Prop :=
  IsMatching H M ∧ M.Finite ∧ M.ncard = r
lemma isRMatching_def (H : Hypergraph V) (r : ℕ) (M : Set (Set V)) :
    IsRMatching H r M ↔ IsMatching H M ∧ M.Finite ∧ M.ncard = r := by rfl
@[simp, grind =] theorem isRMatching_iff {H : Hypergraph V} {r : ℕ} {M : Set (Set V)} :
    IsRMatching H r M ↔ IsMatching H M ∧ M.Finite ∧ M.ncard = r := by rfl
theorem isRMatching_zero_iff {H : Hypergraph V} {M : Set (Set V)} :
    IsRMatching H 0 M ↔ M = ∅ :=
  ⟨fun ⟨_, hfin, h0⟩ ↦ (Set.ncard_eq_zero hfin).mp h0,
    fun h ↦ h ▸ ⟨isMatching_empty H, Set.finite_empty, Set.ncard_empty (Set V)⟩⟩
theorem finite_setOf_isRMatching {H : Hypergraph V} (hV : V(H).Finite) (r : ℕ) :
    {M | IsRMatching H r M}.Finite :=
  (H.finite_edgeSet_of_finite_vertexSet hV).powerset.subset fun _ hM ↦ hM.1.1

/-- Number `p(H, r)` of `r`-matchings in `H`. -/
@[nolint defsWithUnderscore]
noncomputable def matchingCount (H : Hypergraph V) (r : ℕ) : ℕ := {M | IsRMatching H r M}.ncard
lemma matchingCount_def (H : Hypergraph V) (r : ℕ) :
    matchingCount H r = {M | IsRMatching H r M}.ncard := by rfl
@[simp] theorem matchingCount_zero (H : Hypergraph V) : matchingCount H 0 = 1 := by
  have heq : {M | IsRMatching H 0 M} = {∅} := by ext M; exact isRMatching_zero_iff
  rw [matchingCount_def, heq, Set.ncard_singleton]
@[simp] theorem matchingCount_one (H : Hypergraph V) : matchingCount H 1 = H.size := by
  have heq : {M | IsRMatching H 1 M} = (fun e : Set V ↦ ({e} : Set (Set V))) '' E(H) := by
    ext M; simp only [Set.mem_ofPred_eq, isRMatching_def, isMatching_def, Set.mem_image]
    refine ⟨fun ⟨⟨hsub, _⟩, _, h1⟩ ↦ ?_, ?_⟩
    · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp h1
      exact ⟨e, hsub (Set.mem_singleton e), rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨Set.singleton_subset_iff.mpr he, Set.pairwiseDisjoint_singleton e id⟩,
        Set.finite_singleton e, Set.ncard_singleton e⟩
  rw [matchingCount_def, heq, Set.ncard_image_of_injective _ Set.singleton_injective, size_def]
theorem matchingCount_eq_zero_of_edgeless {H : Hypergraph V} (hE : E(H) = ∅) {r : ℕ}
    (hr : 1 ≤ r) : matchingCount H r = 0 := by
  have heq : {M | IsRMatching H r M} = ∅ := Set.ext fun M ↦ by
    simp only [Set.mem_ofPred_eq, isRMatching_def, isMatching_def, hE, Set.subset_empty_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨rfl, _⟩, _, hc⟩; rw [Set.ncard_empty] at hc; omega
  rw [matchingCount_def, heq, Set.ncard_empty]

private lemma ncard_sUnion_of_isRMatching {k r : ℕ} {H : Hypergraph V} (hH : IsKGraph k H)
    {M : Set (Set V)} (hM : IsRMatching H r M) : (⋃₀ M).Finite ∧ (⋃₀ M).ncard = k * r := by
  classical
  have hsub : ⋃₀ M ⊆ V(H) :=
    Set.sUnion_subset fun e he ↦ H.subset_vertexSet_of_mem_edgeSet (hM.1.1 he)
  have hfin : (⋃₀ M).Finite := hH.finite_vertexSet.subset hsub
  refine ⟨hfin, ?_⟩
  let V₀ := hH.finite_vertexSet.toFinset; let M₀ := hM.2.1.toFinset
  have hbij : hfin.toFinset = M₀.biUnion (fun e ↦ V₀.filter (· ∈ e)) := Finset.ext fun x ↦ by
    simp only [Set.Finite.mem_toFinset, Set.mem_sUnion, Finset.mem_biUnion,
      Finset.mem_filter, M₀, V₀]
    exact ⟨fun ⟨e, he, hx⟩ ↦ ⟨e, he, hsub ⟨e, he, hx⟩, hx⟩, fun ⟨e, he, _, hx⟩ ↦ ⟨e, he, hx⟩⟩
  have hdisj : (M₀ : Set (Set V)).PairwiseDisjoint (fun e ↦ V₀.filter (· ∈ e)) := by
    intro e₁ he₁ e₂ he₂ hne
    have hd : Disjoint e₁ e₂ := hM.1.2 (by simpa [M₀] using he₁) (by simpa [M₀] using he₂) hne
    change Disjoint (V₀.filter (· ∈ e₁)) (V₀.filter (· ∈ e₂))
    exact Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      Set.disjoint_left.mp hd (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
  have hcard_e : ∀ e ∈ M₀, (V₀.filter (· ∈ e)).card = k := fun e he ↦ by
    have heE : e ∈ E(H) := hM.1.1 ((Set.Finite.mem_toFinset _).mp he)
    have he_fin : e.Finite := hH.isUniform.finite_of_mem heE
    have hfeq : V₀.filter (· ∈ e) = he_fin.toFinset := Finset.ext fun x ↦ by
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, V₀]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨H.mem_vertexSet_of_mem_edgeSet heE h, h⟩⟩
    rw [hfeq, ← Set.ncard_eq_toFinset_card e he_fin, hH.isUniform.ncard_eq heE]
  rw [Set.ncard_eq_toFinset_card _ hfin, hbij, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl hcard_e, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card M hM.2.1, hM.2.2, mul_comm]

theorem matchingCount_eq_zero_of_order_lt {k r : ℕ} {H : Hypergraph V} (hH : IsKGraph k H)
    (hlt : H.order < k * r) : matchingCount H r = 0 := by
  have heq : {M | IsRMatching H r M} = ∅ := Set.ext fun M ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hM
    have hsub : ⋃₀ M ⊆ V(H) :=
      Set.sUnion_subset fun e he ↦ H.subset_vertexSet_of_mem_edgeSet (hM.1.1 he)
    have hle : (⋃₀ M).ncard ≤ H.order := Set.ncard_le_ncard hsub hH.finite_vertexSet
    rw [(ncard_sUnion_of_isRMatching hH hM).2] at hle; omega
  rw [matchingCount_def, heq, Set.ncard_empty]

private lemma isRMatching_image_mapSet {G : Hypergraph V₁} {H : Hypergraph V₂} (φ : G.Iso H)
    {r : ℕ} {M : Set (Set V₁)} (hM : IsRMatching G r M) : IsRMatching H r (φ.mapSet '' M) := by
  have hinj : Set.InjOn φ.mapSet M := fun e₁ he₁ e₂ he₂ heq ↦ by
    rw [← φ.symm_mapSet_mapSet (G.subset_vertexSet_of_mem_edgeSet (hM.1.1 he₁)),
      ← φ.symm_mapSet_mapSet (G.subset_vertexSet_of_mem_edgeSet (hM.1.1 he₂)), heq]
  refine ⟨⟨?_, ?_⟩, hM.2.1.image _, (hinj.ncard_image).trans hM.2.2⟩
  · rintro _ ⟨e, he, rfl⟩; exact φ.mapSet_mem_edgeSet (hM.1.1 he)
  · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
    have hd := hM.1.2 he₁ he₂ (fun h ↦ hne (h ▸ rfl))
    change Disjoint (φ.mapSet e₁) (φ.mapSet e₂)
    exact Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦
      Set.disjoint_left.mp hd (φ.mem_mapSet_iff.mp hy₁).2 (φ.mem_mapSet_iff.mp hy₂).2

theorem Iso.matchingCount_eq {G : Hypergraph V₁} {H : Hypergraph V₂} (φ : G.Iso H) (r : ℕ) :
    matchingCount G r = matchingCount H r := by
  let eqv : {M | IsRMatching G r M} ≃ {N | IsRMatching H r N} :=
    { toFun := fun M ↦ ⟨φ.mapSet '' M.1, isRMatching_image_mapSet φ M.2⟩
      invFun := fun N ↦ ⟨φ.symm.mapSet '' N.1, isRMatching_image_mapSet φ.symm N.2⟩
      left_inv := fun ⟨M, hM⟩ ↦ Subtype.ext <| Set.ext fun e ↦ by
        simp only [Set.mem_image]
        refine ⟨?_, fun he ↦ ⟨φ.mapSet e, ⟨e, he, rfl⟩,
          φ.symm_mapSet_mapSet (G.subset_vertexSet_of_mem_edgeSet (hM.1.1 he))⟩⟩
        rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩
        rwa [φ.symm_mapSet_mapSet (G.subset_vertexSet_of_mem_edgeSet (hM.1.1 he'))]
      right_inv := fun ⟨N, hN⟩ ↦ Subtype.ext <| Set.ext fun f ↦ by
        simp only [Set.mem_image]
        refine ⟨?_, fun hf ↦ ⟨φ.symm.mapSet f, ⟨f, hf, rfl⟩,
          φ.mapSet_symm_mapSet (H.subset_vertexSet_of_mem_edgeSet (hN.1.1 hf))⟩⟩
        rintro ⟨_, ⟨f', hf', rfl⟩, rfl⟩
        rwa [φ.mapSet_symm_mapSet (H.subset_vertexSet_of_mem_edgeSet (hN.1.1 hf'))] }
  rw [matchingCount_def, matchingCount_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr eqv

/-- The *matching polynomial* `μ(H, x) = ∑_{r ≥ 0} (-1)^r p(H, r) X^{|V(H)| - k r}`. -/
@[nolint defsWithUnderscore]
noncomputable def matchingPoly (k : ℕ) (H : Hypergraph V) : Polynomial ℝ :=
  ∑ r ∈ Finset.range (H.order + 1),
    if k * r ≤ H.order then
      Polynomial.C ((-1 : ℝ) ^ r * (matchingCount H r : ℝ)) * Polynomial.X ^ (H.order - k * r)
    else 0
lemma matchingPoly_def (k : ℕ) (H : Hypergraph V) :
    matchingPoly k H = ∑ r ∈ Finset.range (H.order + 1),
      if k * r ≤ H.order then
        Polynomial.C ((-1 : ℝ) ^ r * (matchingCount H r : ℝ)) * Polynomial.X ^ (H.order - k * r)
      else 0 := by rfl
theorem matchingPoly_eq_sum_div {k : ℕ} (hk : 1 ≤ k) (H : Hypergraph V) :
    matchingPoly k H = ∑ r ∈ Finset.range (H.order / k + 1),
      Polynomial.C ((-1 : ℝ) ^ r * (matchingCount H r : ℝ)) *
        Polynomial.X ^ (H.order - k * r) := by
  have hsub : Finset.range (H.order / k + 1) ⊆ Finset.range (H.order + 1) :=
    Finset.range_mono (Nat.succ_le_succ (Nat.div_le_self H.order k))
  rw [matchingPoly_def, ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' : r ≤ H.order / k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hkr : k * r ≤ H.order := mul_comm r k ▸ (Nat.le_div_iff_mul_le hk).mp hr'
    simp [hkr]
  · intro r _ hrnot
    have hgt : H.order / k < r := not_le.mp fun hle ↦
      hrnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    have hkr : ¬ k * r ≤ H.order := fun hle ↦
      (not_le_of_gt hgt) ((Nat.le_div_iff_mul_le hk).mpr (mul_comm k r ▸ hle))
    simp [hkr]
theorem matchingPoly_of_order_eq_zero (k : ℕ) {H : Hypergraph V} (h0 : H.order = 0) :
    matchingPoly k H = 1 := by simp [matchingPoly_def, h0]
@[simp] theorem matchingPoly_bot (k : ℕ) : matchingPoly k (⊥ : Hypergraph V) = 1 :=
  matchingPoly_of_order_eq_zero k bot_order
theorem matchingPoly_edgeless (k : ℕ) {H : Hypergraph V} (hE : E(H) = ∅) :
    matchingPoly k H = Polynomial.X ^ H.order := by
  rw [matchingPoly_def, Finset.sum_eq_single 0]
  · simp
  · intro r _ hr0; simp [matchingCount_eq_zero_of_edgeless hE (Nat.pos_of_ne_zero hr0)]
  · simp
theorem Iso.matchingPoly_eq {k : ℕ} {G : Hypergraph V₁} {H : Hypergraph V₂} (φ : G.Iso H) :
    matchingPoly k G = matchingPoly k H := by
  rw [matchingPoly_def, matchingPoly_def, φ.order_eq]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [Iso.matchingCount_eq φ r]

private lemma coeff_matchingPoly_order {k : ℕ} (hk : 1 ≤ k) (H : Hypergraph V) :
    (matchingPoly k H).coeff H.order = 1 := by
  rw [matchingPoly_eq_sum_div hk H, ← lcoeff_apply, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro r hr hr0
    have hr' : r ≤ H.order / k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hkr : k * r ≤ H.order := mul_comm r k ▸ (Nat.le_div_iff_mul_le hk).mp hr'
    have hpos : 1 ≤ k * r := Nat.mul_pos hk (Nat.pos_of_ne_zero hr0)
    have hne : H.order ≠ H.order - k * r := by omega
    rw [lcoeff_apply, coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero]
  · simp

private lemma coeff_matchingPoly_eq_zero_of_gt {k : ℕ} (H : Hypergraph V) {d : ℕ}
    (hd : H.order < d) : (matchingPoly k H).coeff d = 0 := by
  rw [matchingPoly_def, ← lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  split_ifs with hkr
  · have hne : d ≠ H.order - k * r := by omega
    rw [lcoeff_apply, coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero]
  · simp

@[simp] theorem natDegree_matchingPoly {k : ℕ} (hk : 1 ≤ k) (H : Hypergraph V) :
    (matchingPoly k H).natDegree = H.order := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun _ hd ↦ coeff_matchingPoly_eq_zero_of_gt H hd) ?_
  rw [coeff_matchingPoly_order hk H]; exact one_ne_zero
theorem monic_matchingPoly {k : ℕ} (hk : 1 ≤ k) (H : Hypergraph V) :
    (matchingPoly k H).Monic := by
  rw [Monic.def, leadingCoeff, natDegree_matchingPoly hk H, coeff_matchingPoly_order hk H]
theorem matchingPoly_ne_zero {k : ℕ} (hk : 1 ≤ k) (H : Hypergraph V) : matchingPoly k H ≠ 0 :=
  (monic_matchingPoly hk H).ne_zero

private lemma matchingCount_unionDisjoint {k : ℕ} {G H : Hypergraph V} (hk : 1 ≤ k)
    (hG : IsKGraph k G) (hH : IsKGraph k H) (hd : Disjoint V(G) V(H)) (r : ℕ) :
    matchingCount (unionDisjoint G H) r =
      ∑ p ∈ Finset.antidiagonal r, matchingCount G p.1 * matchingCount H p.2 := by
  classical
  have hdE : Disjoint E(G) E(H) :=
    disjoint_edgeSet_of_disjoint_vertexSet (hG.hasNonemptyEdges hk) hd
  have hfinGH := finite_setOf_isRMatching (hG.unionDisjoint hH).finite_vertexSet r
  let S := hfinGH.toFinset
  let f : Set (Set V) → ℕ × ℕ := fun M ↦ ((M ∩ E(G)).ncard, (M ∩ E(H)).ncard)
  have hf_mem : ∀ M ∈ S, f M ∈ Finset.antidiagonal r := fun M hM ↦ by
    have hMr : IsRMatching (unionDisjoint G H) r M := (Set.Finite.mem_toFinset _).mp hM
    have hsplit : (M ∩ E(G)) ∪ (M ∩ E(H)) = M := by
      rw [← Set.inter_union_distrib_left, ← unionDisjoint_edgeSet, Set.inter_eq_left.mpr hMr.1.1]
    have hdM : Disjoint (M ∩ E(G)) (M ∩ E(H)) :=
      hdE.mono Set.inter_subset_right Set.inter_subset_right
    rw [Finset.mem_antidiagonal, ← Set.ncard_union_eq hdM (hMr.2.1.subset Set.inter_subset_left)
      (hMr.2.1.subset Set.inter_subset_left), hsplit, hMr.2.2]
  rw [matchingCount_def, Set.ncard_eq_toFinset_card _ hfinGH]
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise hf_mem]
  refine Finset.sum_congr rfl fun ⟨r₁, r₂⟩ hp ↦ ?_
  have hr₁₂ : r₁ + r₂ = r := Finset.mem_antidiagonal.mp hp
  rw [matchingCount_def,
    Set.ncard_eq_toFinset_card _ (finite_setOf_isRMatching hG.finite_vertexSet r₁),
    matchingCount_def,
    Set.ncard_eq_toFinset_card _ (finite_setOf_isRMatching hH.finite_vertexSet r₂),
    ← Finset.card_product]
  refine Finset.card_bij (fun M _ ↦ (M ∩ E(G), M ∩ E(H))) (fun M hM ↦ ?_)
    (fun M₁ hM₁ M₂ hM₂ heq ↦ ?_) (fun ⟨A, B⟩ hAB ↦ ?_)
  · obtain ⟨hMS, hfM⟩ := Finset.mem_filter.mp hM
    have hMr : IsRMatching (unionDisjoint G H) r M := (Set.Finite.mem_toFinset _).mp hMS
    obtain ⟨hc₁, hc₂⟩ := Prod.mk.inj hfM
    exact Finset.mem_product.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr ⟨⟨Set.inter_subset_right,
          hMr.1.2.subset Set.inter_subset_left⟩, hMr.2.1.subset Set.inter_subset_left, hc₁⟩,
        (Set.Finite.mem_toFinset _).mpr ⟨⟨Set.inter_subset_right,
          hMr.1.2.subset Set.inter_subset_left⟩, hMr.2.1.subset Set.inter_subset_left, hc₂⟩⟩
  · have h₁ : IsRMatching (unionDisjoint G H) r M₁ :=
      (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hM₁).1
    have h₂ : IsRMatching (unionDisjoint G H) r M₂ :=
      (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hM₂).1
    obtain ⟨heqG, heqH⟩ := Prod.mk.inj heq
    calc M₁ = (M₁ ∩ E(G)) ∪ (M₁ ∩ E(H)) := by
          rw [← Set.inter_union_distrib_left, ← unionDisjoint_edgeSet, Set.inter_eq_left.mpr h₁.1.1]
      _ = (M₂ ∩ E(G)) ∪ (M₂ ∩ E(H)) := by rw [heqG, heqH]
      _ = M₂ := by
          rw [← Set.inter_union_distrib_left, ← unionDisjoint_edgeSet, Set.inter_eq_left.mpr h₂.1.1]
  · obtain ⟨hAS₁, hBS₂⟩ := Finset.mem_product.mp hAB
    have hA : IsRMatching G r₁ A := (Set.Finite.mem_toFinset _).mp hAS₁
    have hB : IsRMatching H r₂ B := (Set.Finite.mem_toFinset _).mp hBS₂
    have hdAB : Disjoint A B := hdE.mono hA.1.1 hB.1.1
    have hAG : (A ∪ B) ∩ E(G) = A := by
      rw [Set.union_inter_distrib_right, Set.inter_eq_left.mpr hA.1.1,
        (hdE.symm.mono_left hB.1.1).inter_eq, Set.union_empty]
    have hBH : (A ∪ B) ∩ E(H) = B := by
      rw [Set.union_inter_distrib_right, (hdE.mono_left hA.1.1).inter_eq,
        Set.inter_eq_left.mpr hB.1.1, Set.empty_union]
    have hpd : (A ∪ B).PairwiseDisjoint id := by
      rintro e₁ (he₁ | he₁) e₂ (he₂ | he₂) hne
      · exact hA.1.2 he₁ he₂ hne
      · exact hd.mono (G.subset_vertexSet_of_mem_edgeSet (hA.1.1 he₁))
          (H.subset_vertexSet_of_mem_edgeSet (hB.1.1 he₂))
      · exact hd.symm.mono (H.subset_vertexSet_of_mem_edgeSet (hB.1.1 he₁))
          (G.subset_vertexSet_of_mem_edgeSet (hA.1.1 he₂))
      · exact hB.1.2 he₁ he₂ hne
    have hAB_match : IsRMatching (unionDisjoint G H) r (A ∪ B) :=
      ⟨⟨Set.union_subset_union hA.1.1 hB.1.1, hpd⟩, hA.2.1.union hB.2.1,
        by rw [Set.ncard_union_eq hdAB hA.2.1 hB.2.1, hA.2.2, hB.2.2, hr₁₂]⟩
    refine ⟨A ∪ B, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hAB_match, ?_⟩,
      Prod.ext hAG hBH⟩
    simp only [f, hAG, hBH, hA.2.2, hB.2.2]

private noncomputable def matchingTerm (k : ℕ) (H : Hypergraph V) (r : ℕ) : Polynomial ℝ :=
  if k * r ≤ H.order then
    Polynomial.C ((-1 : ℝ) ^ r * (matchingCount H r : ℝ)) * Polynomial.X ^ (H.order - k * r)
  else 0

private lemma matchingPoly_eq_sum_range_of_le {k N : ℕ} (hk : 1 ≤ k) {H : Hypergraph V}
    (hN : H.order ≤ N) : matchingPoly k H = ∑ r ∈ Finset.range (N + 1), matchingTerm k H r := by
  rw [matchingPoly_def, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))]
  · rfl
  · intro r _ hrnot
    have hgt : H.order < r := not_le.mp fun hle ↦
      hrnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    have hkr : ¬ k * r ≤ H.order := by have := Nat.le_mul_of_pos_left r hk; omega
    simp [matchingTerm, hkr]

/-- Multiplicativity of the matching polynomial on `unionDisjoint` (`1 ≤ k`). -/
theorem matchingPoly_unionDisjoint {k : ℕ} {G H : Hypergraph V} (hk : 1 ≤ k)
    (hG : IsKGraph k G) (hH : IsKGraph k H) (hd : Disjoint V(G) V(H)) :
    matchingPoly k (unionDisjoint G H) = matchingPoly k G * matchingPoly k H := by
  set N := (unionDisjoint G H).order
  have hN : N = G.order + H.order := order_unionDisjoint hG.finite_vertexSet hH.finite_vertexSet hd
  have hterm_mul : ∀ r₁ r₂ : ℕ, matchingTerm k G r₁ * matchingTerm k H r₂ =
      if k * (r₁ + r₂) ≤ N then
        Polynomial.C ((-1 : ℝ) ^ (r₁ + r₂) *
          ((matchingCount G r₁ : ℝ) * (matchingCount H r₂ : ℝ))) *
          Polynomial.X ^ (N - k * (r₁ + r₂))
      else 0 := fun r₁ r₂ ↦ by
    by_cases h₁ : k * r₁ ≤ G.order
    · by_cases h₂ : k * r₂ ≤ H.order
      · have h₁₂ : k * (r₁ + r₂) ≤ N := by rw [hN, mul_add]; omega
        have hexp : (G.order - k * r₁) + (H.order - k * r₂) = N - k * (r₁ + r₂) := by
          rw [hN, mul_add]; omega
        simp only [matchingTerm, h₁, h₂, h₁₂, ↓reduceIte]
        rw [mul_mul_mul_comm, ← C_mul, ← pow_add, hexp, pow_add (-1 : ℝ)]; congr 2; ring
      · simp only [matchingTerm, h₂, ↓reduceIte, mul_zero]
        split_ifs
        · simp [matchingCount_eq_zero_of_order_lt hH (not_le.mp h₂)]
        · rfl
    · simp only [matchingTerm, h₁, ↓reduceIte, zero_mul]
      split_ifs
      · simp [matchingCount_eq_zero_of_order_lt hG (not_le.mp h₁)]
      · rfl
  rw [matchingPoly_eq_sum_range_of_le hk (hN ▸ Nat.le_add_right G.order H.order : G.order ≤ N),
    matchingPoly_eq_sum_range_of_le hk (hN ▸ Nat.le_add_left H.order G.order : H.order ≤ N),
    Finset.sum_mul_sum, ← Finset.sum_product']
  have hprod : ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
      matchingTerm k G p.1 * matchingTerm k H p.2 =
      ∑ r ∈ Finset.range (N + 1), ∑ p ∈ Finset.antidiagonal r,
        matchingTerm k G p.1 * matchingTerm k H p.2 := by
    rw [← Finset.sum_biUnion]
    · symm; refine Finset.sum_subset (fun p hp ↦ ?_) (fun p _ hpnot ↦ ?_)
      · obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hp
        have hr' : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hp' : p.1 + p.2 = r := Finset.mem_antidiagonal.mp hpr
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩
      · have hgt : N < p.1 + p.2 := not_le.mp fun hle ↦ hpnot (Finset.mem_biUnion.mpr
          ⟨p.1 + p.2, Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
            Finset.mem_antidiagonal.mpr rfl⟩)
        have hkr : ¬ k * (p.1 + p.2) ≤ N := by
          have := Nat.le_mul_of_pos_left (p.1 + p.2) hk; omega
        rw [hterm_mul]; simp [hkr]
    · intro r₁ _ r₂ _ hne
      change Disjoint (Finset.antidiagonal r₁) (Finset.antidiagonal r₂)
      exact Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
        hne ((Finset.mem_antidiagonal.mp hp₁).symm.trans (Finset.mem_antidiagonal.mp hp₂))
  rw [hprod, matchingPoly_def]
  change (∑ r ∈ Finset.range (N + 1), if k * r ≤ N then
      Polynomial.C ((-1 : ℝ) ^ r * (matchingCount (unionDisjoint G H) r : ℝ)) *
        Polynomial.X ^ (N - k * r) else 0) = _
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hinner : ∀ p ∈ Finset.antidiagonal r, matchingTerm k G p.1 * matchingTerm k H p.2 =
      if k * r ≤ N then Polynomial.C ((-1 : ℝ) ^ r *
        ((matchingCount G p.1 : ℝ) * (matchingCount H p.2 : ℝ))) *
          Polynomial.X ^ (N - k * r) else 0 :=
    fun p hp ↦ by rw [hterm_mul, Finset.mem_antidiagonal.mp hp]
  rw [Finset.sum_congr rfl hinner]
  split_ifs with hkr
  · rw [matchingCount_unionDisjoint hk hG hH hd r, Nat.cast_sum, Finset.mul_sum, map_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.cast_mul]
  · simp

/-- Multiplicativity of the matching polynomial on `disjointUnion` (`1 ≤ k`). -/
theorem matchingPoly_disjointUnion {k : ℕ} {G : Hypergraph V₁} {H : Hypergraph V₂} (hk : 1 ≤ k)
    (hG : IsKGraph k G) (hH : IsKGraph k H) :
    matchingPoly k (disjointUnion G H) = matchingPoly k G * matchingPoly k H := by
  let φG := isoImageOfInjOn G (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective.injOn
  let φH := isoImageOfInjOn H (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective.injOn
  rw [disjointUnion_def, matchingPoly_unionDisjoint hk ((Iso.isKGraph_iff φG).mp hG)
    ((Iso.isKGraph_iff φH).mp hH) (disjoint_image_inl_inr G H),
    ← Iso.matchingPoly_eq φG, ← Iso.matchingPoly_eq φH]

private lemma matchingCount_succ_eq_deleteEdge_add_deleteEdgeVerts {k : ℕ} {H : Hypergraph V}
    (hk : 1 ≤ k) (hH : IsKGraph k H) {e : Set V} (he : e ∈ E(H)) (r : ℕ) :
    matchingCount H (r + 1) =
      matchingCount (H.deleteEdge e) (r + 1) + matchingCount (deleteEdgeVerts H e) r := by
  classical
  have he_ne : e.Nonempty := hH.hasNonemptyEdges hk e he
  let S := {M | IsRMatching H (r + 1) M}
  let S₁ := {M ∈ S | e ∉ M}; let S₂ := {M ∈ S | e ∈ M}
  have hfinS : S.Finite := finite_setOf_isRMatching hH.finite_vertexSet (r + 1)
  have hunion : S₁ ∪ S₂ = S := Set.ext fun M ↦ by
    simp only [S₁, S₂, Set.mem_union, Set.mem_sep_iff]
    exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ (em (e ∈ M)).symm.imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂.2
  have hS₁ : S₁ = {M | IsRMatching (H.deleteEdge e) (r + 1) M} := Set.ext fun M ↦ by
    simp only [S₁, S, Set.mem_ofPred_eq, isRMatching_def, isMatching_def,
      deleteEdge_edgeSet, Set.subset_sdiff, Set.disjoint_singleton_right]; tauto
  have hinj : Set.InjOn (insert e) {M' | IsRMatching (deleteEdgeVerts H e) r M'} := by
    intro M₁ hM₁ M₂ hM₂ heq
    have he₁ : e ∉ M₁ := fun hm ↦ (Set.not_disjoint_iff_nonempty_inter.mpr (by simpa using he_ne))
      (mem_deleteEdgeVerts_edgeSet_iff.mp (hM₁.1.1 hm)).2
    have he₂ : e ∉ M₂ := fun hm ↦ (Set.not_disjoint_iff_nonempty_inter.mpr (by simpa using he_ne))
      (mem_deleteEdgeVerts_edgeSet_iff.mp (hM₂.1.1 hm)).2
    ext f; have hiff := Set.ext_iff.mp heq f
    by_cases hfe : f = e
    · subst hfe; simp [he₁, he₂]
    · simpa [Set.mem_insert_iff, hfe] using hiff
  have hS₂ : S₂ = (insert e) '' {M' | IsRMatching (deleteEdgeVerts H e) r M'} := Set.ext fun M ↦ by
    simp only [S₂, S, Set.mem_ofPred_eq, Set.mem_image]; constructor
    · rintro ⟨hM, heM⟩
      refine ⟨M \ {e}, ⟨⟨fun f hf ↦ ?_, hM.1.2.subset Set.sdiff_subset⟩, hM.2.1.sdiff, ?_⟩,
        Set.insert_sdiff_self_of_mem heM⟩
      · obtain ⟨hfM, hfe⟩ := Set.mem_sdiff_singleton.mp hf
        exact mem_deleteEdgeVerts_edgeSet_iff.mpr ⟨hM.1.1 hfM, hM.1.2 hfM heM hfe⟩
      · have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr heM) hM.2.1
        rw [Set.ncard_singleton, hM.2.2] at hadd; omega
    · rintro ⟨M', hM', rfl⟩
      have heM' : e ∉ M' := fun hm ↦
        (Set.not_disjoint_iff_nonempty_inter.mpr (by simpa using he_ne))
          (mem_deleteEdgeVerts_edgeSet_iff.mp (hM'.1.1 hm)).2
      refine ⟨⟨⟨Set.insert_subset he (hM'.1.1.trans (isSubhypergraph_deleteEdgeVerts H e).2), ?_⟩,
        hM'.2.1.insert e, by rw [Set.ncard_insert_of_notMem heM' hM'.2.1, hM'.2.2]⟩,
        Set.mem_insert e M'⟩
      rw [Set.pairwiseDisjoint_insert]
      exact ⟨hM'.1.2, fun f hf _ ↦ (mem_deleteEdgeVerts_edgeSet_iff.mp (hM'.1.1 hf)).2.symm⟩
  rw [matchingCount_def]; change S.ncard = _
  rw [← hunion, Set.ncard_union_eq hdisj (hfinS.subset fun _ h ↦ h.1) (hfinS.subset fun _ h ↦ h.1),
    hS₁, hS₂, hinj.ncard_image, matchingCount_def, matchingCount_def]

/-- Edge-deletion recurrence for the matching polynomial (`1 ≤ k`, `e ∈ E(H)`). -/
theorem matchingPoly_eq_deleteEdge_sub_deleteEdgeVerts {k : ℕ} {H : Hypergraph V} (hk : 1 ≤ k)
    (hH : IsKGraph k H) {e : Set V} (he : e ∈ E(H)) :
    matchingPoly k H =
      matchingPoly k (H.deleteEdge e) - matchingPoly k (deleteEdgeVerts H e) := by
  have hord_verts : (deleteEdgeVerts H e).order + k = H.order := order_deleteEdgeVerts hH he
  have hsplit : ∀ P : Hypergraph V, P.order = H.order →
      matchingPoly k P = Polynomial.X ^ H.order + ∑ m ∈ Finset.range H.order,
        if k * (m + 1) ≤ H.order then Polynomial.C ((-1 : ℝ) ^ (m + 1) *
          (matchingCount P (m + 1) : ℝ)) * Polynomial.X ^ (H.order - k * (m + 1)) else 0 :=
    fun P hP ↦ by rw [matchingPoly_def, hP, Finset.sum_range_succ']; simp [add_comm]
  rw [hsplit H rfl, hsplit (H.deleteEdge e) rfl]
  have hverts_sum : matchingPoly k (deleteEdgeVerts H e) = ∑ m ∈ Finset.range H.order,
      if k * (m + 1) ≤ H.order then Polynomial.C ((-1 : ℝ) ^ m *
        (matchingCount (deleteEdgeVerts H e) m : ℝ)) * Polynomial.X ^ (H.order - k * (m + 1))
      else 0 := by
    rw [matchingPoly_eq_sum_range_of_le hk (by omega : (deleteEdgeVerts H e).order ≤ H.order - 1)]
    have hrng : H.order - 1 + 1 = H.order := by omega
    rw [hrng]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hiff : (k * m ≤ (deleteEdgeVerts H e).order) ↔ (k * (m + 1) ≤ H.order) := by
      rw [mul_add, mul_one]; omega
    have hsub : (deleteEdgeVerts H e).order - k * m = H.order - k * (m + 1) := by
      rw [mul_add, mul_one]; omega
    simp only [matchingTerm, hiff]; rw [hsub]
  rw [hverts_sum]
  suffices ∀ a b c : Polynomial ℝ, b - c = a →
      Polynomial.X ^ H.order + a = (Polynomial.X ^ H.order + b) - c by
    apply this; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hkm
    · rw [matchingCount_succ_eq_deleteEdge_add_deleteEdgeVerts hk hH he m, Nat.cast_add, pow_succ,
        ← sub_mul, ← C_sub]; congr 2; ring
    · simp
  intro _ _ _ h; rw [← h]; ring

/-- Vertex-deletion recurrence for the matching polynomial (`1 ≤ k`, `u ∈ V(H)`). -/
theorem matchingPoly_eq_X_mul_deleteVert_sub_sum_incEdges {k : ℕ} {H : Hypergraph V} (hk : 1 ≤ k)
    (hH : IsKGraph k H) {u : V} (hu : u ∈ V(H)) :
    matchingPoly k H = Polynomial.X * matchingPoly k (deleteVert H u) -
      ∑ e ∈ (H.finite_incEdges hH.finite_vertexSet u).toFinset,
        matchingPoly k (deleteEdgeVerts H e) := by
  classical
  suffices ∀ n : ℕ, ∀ H : Hypergraph V, ∀ hH : IsKGraph k H, u ∈ V(H) →
      (H.finite_incEdges hH.finite_vertexSet u).toFinset.card = n →
      matchingPoly k H = Polynomial.X * matchingPoly k (deleteVert H u) -
        ∑ e ∈ (H.finite_incEdges hH.finite_vertexSet u).toFinset,
          matchingPoly k (deleteEdgeVerts H e) from this _ H hH hu rfl
  intro n; induction n with
  | zero =>
    intro H hH hu hcard
    have hemp : (H.finite_incEdges hH.finite_vertexSet u).toFinset = ∅ :=
      Finset.card_eq_zero.mp hcard
    have hnot_inc : ∀ e ∈ E(H), u ∉ e := fun e he hue ↦ by
      have : e ∈ (H.finite_incEdges hH.finite_vertexSet u).toFinset :=
        (Set.Finite.mem_toFinset _).mpr ⟨he, hue⟩
      simp [hemp] at this
    have hE_eq : E(deleteVert H u) = E(H) := Set.ext fun e ↦
      ⟨fun h ↦ (mem_deleteVert_edgeSet_iff.mp h).1,
        fun he ↦ mem_deleteVert_edgeSet_iff.mpr ⟨he, hnot_inc e he⟩⟩
    have hmc : ∀ r, matchingCount (deleteVert H u) r = matchingCount H r := fun r ↦ by
      simp only [matchingCount_def, isRMatching_def, isMatching_def, hE_eq]
    have hord : (deleteVert H u).order + 1 = H.order := order_deleteVert hH.finite_vertexSet hu
    rw [hemp, Finset.sum_empty, sub_zero,
      matchingPoly_eq_sum_range_of_le hk (by omega : (deleteVert H u).order ≤ H.order),
      matchingPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hkr : k * r ≤ (deleteVert H u).order
    · have hkr' : k * r ≤ H.order := by omega
      have hexp : (deleteVert H u).order - k * r + 1 = H.order - k * r := by omega
      simp only [matchingTerm, hkr, hkr', ↓reduceIte]; rw [hmc r, ← hexp, pow_succ]; ring
    · simp only [matchingTerm, hkr, ↓reduceIte, mul_zero]
      split_ifs
      · rw [← hmc r, matchingCount_eq_zero_of_order_lt (hH.deleteVert u) (not_le.mp hkr)]; simp
      · rfl
  | succ m ih =>
    intro H hH hu hcard
    set I := (H.finite_incEdges hH.finite_vertexSet u).toFinset
    obtain ⟨e, he_fin⟩ := Finset.card_pos.mp (hcard ▸ Nat.succ_pos m : 0 < I.card)
    obtain ⟨heE, hue⟩ := mem_incEdges_iff.mp ((Set.Finite.mem_toFinset _).mp he_fin)
    let H' := H.deleteEdge e
    have hH' : IsKGraph k H' := hH.of_isSubhypergraph (H.isSubhypergraph_deleteEdge e)
    have hinc_eq : (H'.finite_incEdges hH'.finite_vertexSet u).toFinset = I.erase e := by
      ext f; simp [H', I, mem_incEdges_iff, and_left_comm, and_comm]
    have hcard' : (H'.finite_incEdges hH'.finite_vertexSet u).toFinset.card = m := by
      rw [hinc_eq, Finset.card_erase_of_mem he_fin, hcard]; rfl
    have hdelV : deleteVert H' u = deleteVert H u := by
      ext x; · simp [H']
      · simp only [mem_deleteVert_edgeSet_iff, mem_deleteEdge_edgeSet_iff, H']
        exact ⟨fun ⟨⟨hx, _⟩, hxu⟩ ↦ ⟨hx, hxu⟩,
          fun ⟨hx, hxu⟩ ↦ ⟨⟨hx, fun hxe ↦ hxu (hxe ▸ hue)⟩, hxu⟩⟩
    have hdelEV : ∀ f ∈ I.erase e,
        matchingPoly k (deleteEdgeVerts H' f) = matchingPoly k (deleteEdgeVerts H f) := by
      intro f hf
      have huf : u ∈ f := (mem_incEdges_iff.mp ((Set.Finite.mem_toFinset _).mp
        (Finset.mem_of_mem_erase hf))).2
      congr 1; ext x; · simp [H']
      · simp only [mem_deleteEdgeVerts_edgeSet_iff, mem_deleteEdge_edgeSet_iff, H']
        exact ⟨fun ⟨⟨hg, _⟩, hd⟩ ↦ ⟨hg, hd⟩,
          fun ⟨hg, hd⟩ ↦ ⟨⟨hg, fun hge ↦ Set.disjoint_left.mp hd (hge ▸ hue) huf⟩, hd⟩⟩
    have hsum_ins : ∑ f ∈ I, matchingPoly k (deleteEdgeVerts H f) =
        matchingPoly k (deleteEdgeVerts H e) +
          ∑ f ∈ I.erase e, matchingPoly k (deleteEdgeVerts H f) := by
      rw [← Finset.sum_erase_add _ _ he_fin, add_comm]
    rw [matchingPoly_eq_deleteEdge_sub_deleteEdgeVerts hk hH heE,
      ih H' hH' hu hcard', hdelV, hinc_eq, Finset.sum_congr rfl hdelEV, hsum_ins]; ring

private lemma sum_matchingCount_deleteVert {k r : ℕ} {H : Hypergraph V} (hH : IsKGraph k H) :
    ∑ v ∈ hH.finite_vertexSet.toFinset, matchingCount (deleteVert H v) r =
      (H.order - k * r) * matchingCount H r := by
  classical
  let V₀ := hH.finite_vertexSet.toFinset
  let ℳ := (finite_setOf_isRMatching hH.finite_vertexSet r).toFinset
  have hmc_v : ∀ v ∈ V₀,
      matchingCount (deleteVert H v) r = ∑ M ∈ ℳ, if v ∉ ⋃₀ M then 1 else 0 := fun v _ ↦ by
    rw [matchingCount_def,
      Set.ncard_eq_toFinset_card _ (finite_setOf_isRMatching (hH.deleteVert v).finite_vertexSet r),
      ← Finset.card_filter]; congr 1; ext M
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_ofPred_eq, isRMatching_def,
      isMatching_def, deleteVert_edgeSet, Set.mem_sUnion, not_exists, not_and, ℳ]
    exact ⟨fun ⟨⟨hsub, hpd⟩, hf, hc⟩ ↦ ⟨⟨⟨fun e he ↦ (hsub he).1, hpd⟩, hf, hc⟩,
        fun e he ↦ (hsub he).2⟩,
      fun ⟨⟨⟨hsub, hpd⟩, hf, hc⟩, hnot⟩ ↦ ⟨⟨fun e he ↦ ⟨hsub he, hnot e he⟩, hpd⟩, hf, hc⟩⟩
  have hcount_M : ∀ M ∈ ℳ, (∑ v ∈ V₀, if v ∉ ⋃₀ M then 1 else 0) = H.order - k * r :=
    fun M hM ↦ by
      have hMr : IsRMatching H r M := (Set.Finite.mem_toFinset _).mp hM
      have hsub : ⋃₀ M ⊆ V(H) :=
        Set.sUnion_subset fun e he ↦ H.subset_vertexSet_of_mem_edgeSet (hMr.1.1 he)
      obtain ⟨_, hcardU⟩ := ncard_sUnion_of_isRMatching hH hMr
      have hdiff_fin : (V(H) \ ⋃₀ M).Finite := hH.finite_vertexSet.sdiff
      have hfeq : V₀.filter (· ∉ ⋃₀ M) = hdiff_fin.toFinset := Finset.ext fun v ↦ by simp [V₀]
      have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub hH.finite_vertexSet
      rw [← Finset.card_filter, hfeq, ← Set.ncard_eq_toFinset_card _ hdiff_fin]
      rw [hcardU] at hadd; rw [order_def]; omega
  rw [Finset.sum_congr rfl hmc_v, Finset.sum_comm, Finset.sum_congr rfl hcount_M,
    Finset.sum_const, smul_eq_mul, mul_comm, matchingCount_def,
    Set.ncard_eq_toFinset_card _ (finite_setOf_isRMatching hH.finite_vertexSet r)]

/-- Derivative identity for the matching polynomial (`1 ≤ k`). -/
theorem derivative_matchingPoly_eq_sum_deleteVert {k : ℕ} {H : Hypergraph V} (hk : 1 ≤ k)
    (hH : IsKGraph k H) : Polynomial.derivative (matchingPoly k H) =
      ∑ v ∈ hH.finite_vertexSet.toFinset, matchingPoly k (deleteVert H v) := by
  by_cases h0 : H.order = 0
  · have hemp : V(H) = ∅ := (Set.ncard_eq_zero hH.finite_vertexSet).mp h0
    have htf : hH.finite_vertexSet.toFinset = ∅ := Finset.ext fun v ↦ by simp [hemp]
    rw [matchingPoly_of_order_eq_zero k h0, derivative_one, htf, Finset.sum_empty]
  · have hpos : 1 ≤ H.order := Nat.pos_of_ne_zero h0
    have hsum_v : ∀ v ∈ hH.finite_vertexSet.toFinset, matchingPoly k (deleteVert H v) =
        ∑ r ∈ Finset.range H.order, if k * r ≤ H.order - 1 then
          Polynomial.C ((-1 : ℝ) ^ r * (matchingCount (deleteVert H v) r : ℝ)) *
            Polynomial.X ^ (H.order - 1 - k * r) else 0 := fun v hv ↦ by
      have hvV : v ∈ V(H) := (Set.Finite.mem_toFinset _).mp hv
      have hord : (deleteVert H v).order = H.order - 1 := by
        have := order_deleteVert hH.finite_vertexSet hvV; omega
      have hrng : (deleteVert H v).order + 1 = H.order := by omega
      rw [matchingPoly_def, hrng, hord]
    rw [Finset.sum_congr rfl hsum_v, Finset.sum_comm, matchingPoly_def, map_sum,
      Finset.sum_range_succ]
    have hlast : derivative (if k * H.order ≤ H.order then Polynomial.C ((-1 : ℝ) ^ H.order *
        (matchingCount H H.order : ℝ)) * Polynomial.X ^ (H.order - k * H.order) else 0) = 0 := by
      split_ifs with hkn
      · simp [le_antisymm hkn (Nat.le_mul_of_pos_left _ hk)]
      · simp
    rw [hlast, add_zero]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hkr : k * r ≤ H.order - 1
    · have hkr' : k * r ≤ H.order := by omega
      have hexp : H.order - k * r = (H.order - 1 - k * r) + 1 := by omega
      simp only [hkr, hkr', ↓reduceIte]
      rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, ← Nat.cast_sum,
        sum_matchingCount_deleteVert hH, Nat.cast_mul, derivative_C_mul,
        hexp, derivative_X_pow, Nat.add_sub_cancel, ← hexp, ← mul_assoc, ← C_mul]
      congr 2; ring
    · simp only [hkr, ↓reduceIte, Finset.sum_const_zero]
      split_ifs with hkr'
      · have heq : H.order - k * r = 0 := by omega
        simp [heq]
      · simp

end MatchingPolynomial

section LargestMatchingRoot

variable {V V₁ V₂ : Type*}

private def rootNormSet (k : ℕ) (H : Hypergraph V) : Set ℝ :=
  {t : ℝ | ∃ z : ℂ, Polynomial.aeval z (matchingPoly k H) = 0 ∧ ‖z‖ = t}

/-- The *largest matching root* `λ(H)`: maximum modulus among complex zeros of `matchingPoly k H`.
-/
@[nolint defsWithUnderscore]
noncomputable def largestMatchingRoot (k : ℕ) (H : Hypergraph V) : ℝ :=
  sSup {t : ℝ | ∃ z : ℂ, Polynomial.aeval z (matchingPoly k H) = 0 ∧ ‖z‖ = t}
lemma largestMatchingRoot_def (k : ℕ) (H : Hypergraph V) :
    largestMatchingRoot k H =
      sSup {t : ℝ | ∃ z : ℂ, Polynomial.aeval z (matchingPoly k H) = 0 ∧ ‖z‖ = t} := by rfl

private lemma finite_rootNormSet {k : ℕ} (hk : 1 ≤ k) (H : Hypergraph V) :
    (rootNormSet k H).Finite := by
  let Q : Polynomial ℂ := (matchingPoly k H).map (algebraMap ℝ ℂ)
  have hQ_ne : Q ≠ 0 := ((monic_matchingPoly hk H).map (algebraMap ℝ ℂ)).ne_zero
  refine (Q.roots.toFinset.finite_toSet.image (fun z : ℂ ↦ ‖z‖)).subset fun _ ⟨z, hz, ht⟩ ↦ ?_
  exact ⟨z, Multiset.mem_toFinset.mpr ((mem_roots hQ_ne).mpr (by
    rw [IsRoot.def, eval_map, ← aeval_def]; exact hz)), ht⟩

theorem largestMatchingRoot_of_order_eq_zero (k : ℕ) {H : Hypergraph V} (h0 : H.order = 0) :
    largestMatchingRoot k H = 0 := by
  have hemp : {t : ℝ | ∃ z : ℂ, Polynomial.aeval z (matchingPoly k H) = 0 ∧ ‖z‖ = t} = ∅ :=
    Set.ext fun t ↦ by simp [matchingPoly_of_order_eq_zero k h0]
  rw [largestMatchingRoot_def, hemp, Real.sSup_empty]
@[simp] theorem largestMatchingRoot_bot (k : ℕ) : largestMatchingRoot k (⊥ : Hypergraph V) = 0 :=
  largestMatchingRoot_of_order_eq_zero k bot_order
theorem largestMatchingRoot_nonneg (k : ℕ) (H : Hypergraph V) : 0 ≤ largestMatchingRoot k H := by
  rw [largestMatchingRoot_def]; exact Real.sSup_nonneg fun _ ⟨z, _, ht⟩ ↦ ht ▸ norm_nonneg z
theorem norm_le_largestMatchingRoot_of_aeval_eq_zero {k : ℕ} {H : Hypergraph V} (hk : 1 ≤ k)
    {z : ℂ} (hz : Polynomial.aeval z (matchingPoly k H) = 0) :
    ‖z‖ ≤ largestMatchingRoot k H := le_csSup (finite_rootNormSet hk H).bddAbove ⟨z, hz, rfl⟩
theorem abs_le_largestMatchingRoot_of_eval_eq_zero {k : ℕ} {H : Hypergraph V} (hk : 1 ≤ k)
    {x : ℝ} (hx : (matchingPoly k H).eval x = 0) : |x| ≤ largestMatchingRoot k H := by
  have hz : Polynomial.aeval (x : ℂ) (matchingPoly k H) = 0 := by
    have heq : Polynomial.aeval (x : ℂ) (matchingPoly k H) =
        (((matchingPoly k H).eval x : ℝ) : ℂ) := by
      rw [aeval_def, eval₂_eq_sum_range, eval_eq_sum_range]; push_cast; rfl
    rw [heq, hx, Complex.ofReal_zero]
  simpa [Complex.norm_real] using norm_le_largestMatchingRoot_of_aeval_eq_zero hk hz

theorem exists_complex_root_norm_eq_largestMatchingRoot {k : ℕ} {H : Hypergraph V} (hk : 1 ≤ k)
    (hH : IsKGraph k H) (hne : V(H).Nonempty) :
    ∃ z : ℂ, Polynomial.aeval z (matchingPoly k H) = 0 ∧ ‖z‖ = largestMatchingRoot k H := by
  let Q : Polynomial ℂ := (matchingPoly k H).map (algebraMap ℝ ℂ)
  have hdeg : 0 < Q.degree := by
    rw [degree_eq_natDegree ((monic_matchingPoly hk H).map (algebraMap ℝ ℂ)).ne_zero,
      (monic_matchingPoly hk H).natDegree_map, natDegree_matchingPoly hk H]
    exact_mod_cast (Set.ncard_pos hH.finite_vertexSet).mpr hne
  obtain ⟨z₀, hz₀⟩ := Complex.exists_root hdeg
  have hmem₀ : ‖z₀‖ ∈ rootNormSet k H := ⟨z₀, by rw [aeval_def, ← eval_map]; exact hz₀, rfl⟩
  exact Set.Nonempty.csSup_mem ⟨‖z₀‖, hmem₀⟩ (finite_rootNormSet hk H)

theorem Iso.largestMatchingRoot_eq {k : ℕ} {G : Hypergraph V₁} {H : Hypergraph V₂} (φ : G.Iso H) :
    largestMatchingRoot k G = largestMatchingRoot k H := by
  rw [largestMatchingRoot_def, largestMatchingRoot_def, Iso.matchingPoly_eq φ]

private lemma csSup_union_nonneg {S₁ S₂ : Set ℝ} (h₁ : BddAbove S₁) (h₂ : BddAbove S₂)
    (hn₁ : ∀ x ∈ S₁, 0 ≤ x) (hn₂ : ∀ x ∈ S₂, 0 ≤ x) :
    sSup (S₁ ∪ S₂) = max (sSup S₁) (sSup S₂) := by
  rcases S₁.eq_empty_or_nonempty with rfl | hne₁
  · rw [Set.empty_union, Real.sSup_empty, max_eq_right (Real.sSup_nonneg hn₂)]
  · rcases S₂.eq_empty_or_nonempty with rfl | hne₂
    · rw [Set.union_empty, Real.sSup_empty, max_eq_left (Real.sSup_nonneg hn₁)]
    · exact csSup_union h₁ hne₁ h₂ hne₂

theorem largestMatchingRoot_unionDisjoint {k : ℕ} {G H : Hypergraph V} (hk : 1 ≤ k)
    (hG : IsKGraph k G) (hH : IsKGraph k H) (hd : Disjoint V(G) V(H)) :
    largestMatchingRoot k (unionDisjoint G H) =
      max (largestMatchingRoot k G) (largestMatchingRoot k H) := by
  have hunion : rootNormSet k (unionDisjoint G H) = rootNormSet k G ∪ rootNormSet k H := by
    ext t; simp only [rootNormSet, Set.mem_ofPred_eq, Set.mem_union,
      matchingPoly_unionDisjoint hk hG hH hd, map_mul, mul_eq_zero]
    exact ⟨fun ⟨z, hz, ht⟩ ↦ hz.elim (fun h ↦ Or.inl ⟨z, h, ht⟩) (fun h ↦ Or.inr ⟨z, h, ht⟩),
      fun h ↦ h.elim (fun ⟨z, hz, ht⟩ ↦ ⟨z, Or.inl hz, ht⟩)
        (fun ⟨z, hz, ht⟩ ↦ ⟨z, Or.inr hz, ht⟩)⟩
  change sSup (rootNormSet k (unionDisjoint G H)) =
    max (sSup (rootNormSet k G)) (sSup (rootNormSet k H))
  rw [hunion]
  exact csSup_union_nonneg (finite_rootNormSet hk G).bddAbove (finite_rootNormSet hk H).bddAbove
    (fun _ ⟨z, _, ht⟩ ↦ ht ▸ norm_nonneg z) (fun _ ⟨z, _, ht⟩ ↦ ht ▸ norm_nonneg z)

theorem largestMatchingRoot_disjointUnion {k : ℕ} {G : Hypergraph V₁} {H : Hypergraph V₂}
    (hk : 1 ≤ k) (hG : IsKGraph k G) (hH : IsKGraph k H) :
    largestMatchingRoot k (disjointUnion G H) =
      max (largestMatchingRoot k G) (largestMatchingRoot k H) := by
  let φG := isoImageOfInjOn G (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective.injOn
  let φH := isoImageOfInjOn H (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective.injOn
  rw [disjointUnion_def, largestMatchingRoot_unionDisjoint hk ((Iso.isKGraph_iff φG).mp hG)
    ((Iso.isKGraph_iff φH).mp hH) (disjoint_image_inl_inr G H),
    ← Iso.largestMatchingRoot_eq φG, ← Iso.largestMatchingRoot_eq φH]

/-- For `1 ≤ k`, `matchingPoly k H` is strictly positive at every `x > largestMatchingRoot k H`. -/
theorem eval_matchingPoly_pos_of_gt_largestMatchingRoot {k : ℕ} {H : Hypergraph V} (hk : 1 ≤ k)
    {x : ℝ} (hx : largestMatchingRoot k H < x) : 0 < (matchingPoly k H).eval x := by
  by_cases h0 : H.order = 0
  · rw [matchingPoly_of_order_eq_zero k h0, eval_one]; exact zero_lt_one
  · by_contra hle; push Not at hle
    let P := matchingPoly k H
    have hdeg : 0 < P.degree := by
      rw [degree_eq_natDegree (matchingPoly_ne_zero hk H), natDegree_matchingPoly hk H]
      exact_mod_cast Nat.pos_of_ne_zero h0
    have hlc : 0 ≤ P.leadingCoeff := by
      rw [(monic_matchingPoly hk H).leadingCoeff]; exact zero_le_one
    obtain ⟨b, hpb, hxb⟩ := (((P.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc).eventually_gt_atTop
      0).and (Filter.eventually_ge_atTop x)).exists
    obtain ⟨y, ⟨hxy, _⟩, hy_root⟩ := isPreconnected_Icc.intermediate_value
      (Set.left_mem_Icc.mpr hxb) (Set.right_mem_Icc.mpr hxb) P.continuousOn ⟨hle, hpb.le⟩
    have hy_le : |y| ≤ largestMatchingRoot k H :=
      abs_le_largestMatchingRoot_of_eval_eq_zero hk hy_root
    have hy_pos : 0 ≤ y := (largestMatchingRoot_nonneg k H).trans (hx.le.trans hxy)
    linarith [abs_of_nonneg hy_pos]

end LargestMatchingRoot

section ShiftingAndCoalescence

variable {V : Type*}

/-- Erdős–Ko–Rado `(u, v)`-shift of an edge `e` in `H`. -/
@[nolint defsWithUnderscore]
noncomputable def shiftEdge (H : Hypergraph V) (u v : V) (e : Set V) : Set V := by
  classical exact if u ∈ V(H) ∧ v ∈ e ∧ u ∉ e ∧ (e \ {v}) ∪ {u} ∉ E(H) then (e \ {v}) ∪ {u} else e
lemma shiftEdge_def (H : Hypergraph V) (u v : V) (e : Set V) : shiftEdge H u v e = by
    classical
    exact if u ∈ V(H) ∧ v ∈ e ∧ u ∉ e ∧ (e \ {v}) ∪ {u} ∉ E(H) then (e \ {v}) ∪ {u} else e := by rfl
@[simp] theorem shiftEdge_of_mem_vertexSet {H : Hypergraph V} {u : V} (hu : u ∈ V(H)) (v : V)
    (e : Set V) : shiftEdge H u v e = by
      classical exact if v ∈ e ∧ u ∉ e ∧ (e \ {v}) ∪ {u} ∉ E(H) then (e \ {v}) ∪ {u} else e := by
  classical simp [shiftEdge_def, hu]
theorem shiftEdge_of_mem_left {H : Hypergraph V} {u v : V} {e : Set V} (hu : u ∈ e) :
    shiftEdge H u v e = e := by classical simp [shiftEdge_def, hu]
theorem shiftEdge_of_notMem_right {H : Hypergraph V} {u v : V} {e : Set V} (hv : v ∉ e) :
    shiftEdge H u v e = e := by classical simp [shiftEdge_def, hv]
private lemma shiftEdge_subset_vertexSet {H : Hypergraph V} {u v : V} {e : Set V}
    (he : e ∈ E(H)) : shiftEdge H u v e ⊆ V(H) := by
  classical rw [shiftEdge_def]; split_ifs with h
  · exact Set.union_subset (Set.sdiff_subset.trans (H.subset_vertexSet_of_mem_edgeSet he))
      (Set.singleton_subset_iff.mpr h.1)
  · exact H.subset_vertexSet_of_mem_edgeSet he

/-- The `(u, v)`-shifted hypergraph `𝕊_{uv}(H)`. -/
@[nolint defsWithUnderscore]
noncomputable def shiftHypergraph (H : Hypergraph V) (u v : V) : Hypergraph V where
  vertexSet := V(H)
  edgeSet := shiftEdge H u v '' E(H)
  subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, he, heq⟩ ↦ heq ▸ shiftEdge_subset_vertexSet he
lemma shiftHypergraph_def (H : Hypergraph V) (u v : V) :
    V(shiftHypergraph H u v) = V(H) ∧ E(shiftHypergraph H u v) = shiftEdge H u v '' E(H) :=
  ⟨by rfl, by rfl⟩
@[simp] theorem shiftHypergraph_vertexSet (H : Hypergraph V) (u v : V) :
    V(shiftHypergraph H u v) = V(H) := by rfl
@[simp, grind =] theorem mem_shiftHypergraph_edgeSet {H : Hypergraph V} {u v : V} {f : Set V} :
    f ∈ E(shiftHypergraph H u v) ↔ ∃ e ∈ E(H), shiftEdge H u v e = f := by rfl

theorem injOn_shiftEdge (H : Hypergraph V) (u v : V) : Set.InjOn (shiftEdge H u v) E(H) := by
  classical intro e₁ he₁ e₂ he₂ heq
  rw [shiftEdge_def, shiftEdge_def] at heq; split_ifs at heq with h₁ h₂ h₂
  · obtain ⟨_, hv₁, hu₁, _⟩ := h₁; obtain ⟨_, hv₂, hu₂, _⟩ := h₂
    ext x; by_cases hxv : x = v
    · subst hxv; simp [hv₁, hv₂]
    · by_cases hxu : x = u
      · subst hxu; simp [hu₁, hu₂]
      · simpa [hxv, hxu] using Set.ext_iff.mp heq x
  · exact (h₁.2.2.2 (heq ▸ he₂)).elim
  · exact (h₂.2.2.2 (heq.symm ▸ he₁)).elim
  · exact heq
@[simp] theorem shiftHypergraph_size (H : Hypergraph V) (u v : V) :
    (shiftHypergraph H u v).size = H.size := (injOn_shiftEdge H u v).ncard_image
@[simp] theorem shiftHypergraph_order (H : Hypergraph V) (u v : V) :
    (shiftHypergraph H u v).order = H.order := by rfl

theorem IsKGraph.shiftHypergraph {k : ℕ} {H : Hypergraph V} (hH : IsKGraph k H) (u v : V) :
    IsKGraph k (Papers.arxiv_2605_14882.shiftHypergraph H u v) := by
  classical refine ⟨hH.finite_vertexSet, fun _ ⟨e, he, hse⟩ ↦ hse ▸ ?_⟩
  rw [shiftEdge_def]; split_ifs with h
  · obtain ⟨_, hve, hue, _⟩ := h
    have hef : e.Finite := hH.isUniform.finite_of_mem he
    have heq_ins : (e \ {v}) ∪ {u} = insert u (e \ {v}) := Set.ext fun x ↦ by simp
    have hnot : u ∉ e \ {v} := fun hm ↦ hue hm.1
    have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hve) hef
    rw [Set.ncard_singleton, hH.isUniform.ncard_eq he] at hadd
    refine ⟨hef.sdiff.union (Set.finite_singleton u), ?_⟩
    rw [heq_ins, Set.ncard_insert_of_notMem hnot hef.sdiff]; omega
  · exact hH.isUniform e he

theorem shiftHypergraph_deleteEdge {H : Hypergraph V} {u v : V} {e : Set V}
    (hu : u ∈ e) (hv : v ∉ e) (hpartner : (e \ {u}) ∪ {v} ∉ E(H)) :
    shiftHypergraph (H.deleteEdge e) u v = (shiftHypergraph H u v).deleteEdge e := by
  classical
  have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
  have hno_hit : ∀ f ∈ E(H), v ∈ f → u ∉ f → (f \ {v}) ∪ {u} ≠ e := fun f hf hvf huf heq ↦
    hpartner <| (show (e \ {u}) ∪ {v} = f by
      rw [← heq]; ext x; by_cases hxu : x = u
      · subst hxu; simp [huf, huv]
      · by_cases hxv : x = v
        · subst hxv; simp [hvf]
        · simp [hxu, hxv]) ▸ hf
  have hse_eq : ∀ f ∈ E(H) \ {e}, shiftEdge (H.deleteEdge e) u v f = shiftEdge H u v f := by
    intro f hf; obtain ⟨hfE, _⟩ := Set.mem_sdiff_singleton.mp hf
    rw [shiftEdge_def, shiftEdge_def, deleteEdge_vertexSet, deleteEdge_edgeSet]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact (h₂ ⟨h₁.1, h₁.2.1, h₁.2.2.1,
        fun hmE ↦ h₁.2.2.2 ⟨hmE, hno_hit f hfE h₁.2.1 h₁.2.2.1⟩⟩).elim
    · exact (h₁ ⟨h₂.1, h₂.2.1, h₂.2.2.1, fun hm ↦ h₂.2.2.2 hm.1⟩).elim
    · rfl
  ext x; · rfl
  · simp only [mem_shiftHypergraph_edgeSet, mem_deleteEdge_edgeSet_iff]; constructor
    · rintro ⟨f, ⟨hfE, hfe⟩, rfl⟩
      rw [hse_eq f ⟨hfE, hfe⟩]; refine ⟨⟨f, hfE, rfl⟩, fun hhit ↦ ?_⟩
      rw [shiftEdge_def] at hhit; split_ifs at hhit with h
      · exact hno_hit f hfE h.2.1 h.2.2.1 hhit
      · exact hfe hhit
    · rintro ⟨⟨f, hfE, rfl⟩, hne⟩
      have hfe : f ≠ e := fun h ↦ by subst h; exact hne (shiftEdge_of_mem_left hu)
      exact ⟨f, ⟨hfE, hfe⟩, hse_eq f ⟨hfE, hfe⟩⟩

theorem isSpanningSubhypergraph_deleteEdgeVerts_shiftHypergraph {H : Hypergraph V} {u v : V}
    {e : Set V} (hu : u ∈ e) :
    IsSpanningSubhypergraph (deleteEdgeVerts (shiftHypergraph H u v) e) (deleteEdgeVerts H e) := by
  classical refine ⟨by simp, fun g hg ↦ ?_⟩
  obtain ⟨⟨f, hfE, rfl⟩, hdisj⟩ := mem_deleteEdgeVerts_edgeSet_iff.mp hg
  have hse : shiftEdge H u v f = f := by
    rw [shiftEdge_def] at hdisj ⊢; split_ifs at hdisj ⊢
    · exact (Set.disjoint_left.mp hdisj (Set.mem_union_right _ (Set.mem_singleton u)) hu).elim
    · rfl
  rw [hse] at hdisj ⊢; exact mem_deleteEdgeVerts_edgeSet_iff.mpr ⟨hfE, hdisj⟩

/-- Vertex identification map sending `w` to `u` and fixing all other vertices. -/
@[nolint defsWithUnderscore]
noncomputable def coalesceMap (u w x : V) : V := by classical exact if x = w then u else x
lemma coalesceMap_def (u w x : V) :
    coalesceMap u w x = by classical exact if x = w then u else x := by rfl
@[simp] theorem coalesceMap_self (u w : V) : coalesceMap u w w = u := by
  classical simp [coalesceMap_def]
theorem coalesceMap_of_ne {u w x : V} (hx : x ≠ w) : coalesceMap u w x = x := by
  classical simp [coalesceMap_def, hx]
private lemma injOn_coalesceMap {G H : Hypergraph V} {u w : V} (hu : u ∈ V(G))
    (hd : Disjoint V(G) V(H)) : Set.InjOn (coalesceMap u w) V(H) := by
  classical intro x hx y hy heq; rw [coalesceMap_def, coalesceMap_def] at heq
  split_ifs at heq with hxw hyw hyw
  · exact hxw.trans hyw.symm
  · exact (Set.disjoint_left.mp hd hu (heq ▸ hy)).elim
  · exact (Set.disjoint_left.mp hd hu (heq.symm ▸ hx)).elim
  · exact heq
private lemma isConnected_image {α β : Type*} {H : Hypergraph α} (hH : H.IsConnected)
    (f : α → β) : (H.image f).IsConnected := by
  rw [isConnected_def] at hH ⊢; obtain ⟨⟨u₀, hu₀⟩, hreach⟩ := hH
  refine ⟨⟨f u₀, Set.mem_image_of_mem f hu₀⟩, fun _ ⟨x, hx, hfx⟩ _ ⟨y, hy, hfy⟩ ↦ hfx ▸ hfy ▸ ?_⟩
  refine ⟨Set.mem_image_of_mem f hx, Set.mem_image_of_mem f hy, ?_⟩
  have hrel := (hreach hx hy).2.2; clear hx hy hfx hfy
  induction hrel with
  | refl => exact .refl
  | tail _ hadj ih =>
    obtain ⟨e, he, ha, hb⟩ := hadj
    exact ih.tail ⟨f '' e, Set.mem_image_of_mem _ he, Set.mem_image_of_mem f ha,
      Set.mem_image_of_mem f hb⟩

/-- Single-vertex hypergraph coalescence `G(u) * H(w)`: identifies `w ∈ V(H)` with `u ∈ V(G)`. -/
@[nolint defsWithUnderscore]
noncomputable def coalesce (G : Hypergraph V) (u : V) (H : Hypergraph V) (w : V) : Hypergraph V :=
  unionDisjoint G (H.image (coalesceMap u w))
lemma coalesce_def (G : Hypergraph V) (u : V) (H : Hypergraph V) (w : V) :
    coalesce G u H w = unionDisjoint G (H.image (coalesceMap u w)) := by rfl
@[simp] theorem coalesce_vertexSet (G : Hypergraph V) (u : V) (H : Hypergraph V) (w : V) :
    V(coalesce G u H w) = V(G) ∪ coalesceMap u w '' V(H) := by rfl
@[simp] theorem coalesce_edgeSet (G : Hypergraph V) (u : V) (H : Hypergraph V) (w : V) :
    E(coalesce G u H w) = E(G) ∪ Set.image (coalesceMap u w) '' E(H) := by rfl
theorem coalesce_vertexSet_of_mem {G : Hypergraph V} {u : V} (hu : u ∈ V(G)) (H : Hypergraph V)
    (w : V) : V(coalesce G u H w) = V(G) ∪ (V(H) \ {w}) := by
  classical
  ext x
  simp only [coalesce_vertexSet, Set.mem_union, Set.mem_image, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro (hxG | ⟨y, hyH, rfl⟩)
    · exact Or.inl hxG
    · rw [coalesceMap_def]; split_ifs with hyw; exacts [Or.inl hu, Or.inr ⟨hyH, hyw⟩]
  · rintro (hxG | ⟨hxH, hxw⟩)
    · exact Or.inl hxG
    · exact Or.inr ⟨x, hxH, coalesceMap_of_ne hxw⟩
theorem IsKGraph.coalesce {k : ℕ} {G H : Hypergraph V} (hG : IsKGraph k G) (hH : IsKGraph k H)
    {u : V} (hu : u ∈ V(G)) (w : V) (hd : Disjoint V(G) V(H)) :
    IsKGraph k (Papers.arxiv_2605_14882.coalesce G u H w) :=
  hG.unionDisjoint ((Iso.isKGraph_iff (isoImageOfInjOn H _ (injOn_coalesceMap hu hd))).mp hH)
theorem IsConnected.coalesce {G H : Hypergraph V} (hG : G.IsConnected) (hH : H.IsConnected)
    {u w : V} (hu : u ∈ V(G)) (hw : w ∈ V(H)) :
    (Papers.arxiv_2605_14882.coalesce G u H w).IsConnected := by
  let C := Papers.arxiv_2605_14882.coalesce G u H w
  have hH' := isConnected_image hH (coalesceMap u w)
  have huH' : u ∈ V(H.image (coalesceMap u w)) := ⟨w, hw, coalesceMap_self u w⟩
  have hreach_u : ∀ x ∈ V(C), C.VertReachable x u := fun _ hx ↦ hx.elim
    (fun hxG ↦ (hG.2 hxG hu).of_isSubhypergraph ⟨Set.subset_union_left, Set.subset_union_left⟩)
    (fun hxH' ↦ (hH'.2 hxH' huH').of_isSubhypergraph
      ⟨Set.subset_union_right, Set.subset_union_right⟩)
  exact ⟨⟨u, Or.inl hu⟩, fun x hx y hy ↦ (hreach_u x hx).trans (hreach_u y hy).symm⟩
theorem coalesce_order {G H : Hypergraph V} (hG : V(G).Finite) (hH : V(H).Finite)
    {u w : V} (hu : u ∈ V(G)) (hw : w ∈ V(H)) (hd : Disjoint V(G) V(H)) :
    (coalesce G u H w).order + 1 = G.order + H.order := by
  rw [order_def, coalesce_vertexSet_of_mem hu H w,
    Set.ncard_union_eq (hd.mono_right Set.sdiff_subset) hG hH.sdiff]
  have hadd := order_deleteVert hH hw
  rw [order_def, deleteVert_vertexSet] at hadd; rw [order_def]; omega
theorem coalesce_size {k : ℕ} {G H : Hypergraph V} (hk : 2 ≤ k) (hG : IsKGraph k G)
    (hH : IsKGraph k H) {u : V} (hu : u ∈ V(G)) (w : V) (hd : Disjoint V(G) V(H)) :
    (coalesce G u H w).size = G.size + H.size := by
  let φ := isoImageOfInjOn H (coalesceMap u w) (injOn_coalesceMap hu hd)
  have hdE : Disjoint E(G) (Set.image (coalesceMap u w) '' E(H)) := by
    rw [Set.disjoint_left]; rintro _ heG ⟨e, heH, rfl⟩
    have hcard : 2 ≤ e.ncard := hH.isUniform.ncard_eq heH ▸ hk
    obtain ⟨y, hy, hyw⟩ : ∃ y ∈ e, y ≠ w := by
      by_contra hall; push Not at hall
      have hsub_w : e ⊆ {w} := fun y hy ↦ Set.mem_singleton_iff.mpr (hall y hy)
      have := (Set.ncard_le_ncard hsub_w (Set.finite_singleton w)).trans_eq (Set.ncard_singleton w)
      omega
    exact Set.disjoint_left.mp hd
      (G.mem_vertexSet_of_mem_edgeSet heG ⟨y, hy, coalesceMap_of_ne hyw⟩)
      (H.mem_vertexSet_of_mem_edgeSet heH hy)
  rw [size_def, coalesce_edgeSet,
    Set.ncard_union_eq hdE hG.finite_edgeSet (hH.finite_edgeSet.image _), ← size_def]
  change G.size + (H.image (coalesceMap u w)).size = G.size + H.size; rw [← φ.size_eq]

/-- Multi-vertex coalescence `T(u₁, …, uₛ) * (F₁(v₁), …, Fₛ(vₛ))`. -/
@[nolint defsWithUnderscore]
noncomputable def coalesceMulti {s : ℕ} (T : Hypergraph V) (u : Fin s → V)
    (F : Fin s → Hypergraph V) (v : Fin s → V) : Hypergraph V where
  vertexSet := V(T) ∪ ⋃ i : Fin s, coalesceMap (u i) (v i) '' V(F i)
  edgeSet := E(T) ∪ ⋃ i : Fin s, Set.image (coalesceMap (u i) (v i)) '' E(F i)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro f (hf | ⟨_, ⟨i, rfl⟩, e, he, rfl⟩)
    · exact (T.subset_vertexSet_of_mem_edgeSet hf).trans Set.subset_union_left
    · exact (Set.image_mono ((F i).subset_vertexSet_of_mem_edgeSet he)).trans
        ((Set.subset_iUnion (fun j ↦ coalesceMap (u j) (v j) '' V(F j)) i).trans
          Set.subset_union_right)
lemma coalesceMulti_def {s : ℕ} (T : Hypergraph V) (u : Fin s → V) (F : Fin s → Hypergraph V)
    (v : Fin s → V) :
    V(coalesceMulti T u F v) = V(T) ∪ ⋃ i : Fin s, coalesceMap (u i) (v i) '' V(F i) ∧
      E(coalesceMulti T u F v) =
        E(T) ∪ ⋃ i : Fin s, Set.image (coalesceMap (u i) (v i)) '' E(F i) := ⟨by rfl, by rfl⟩
@[simp] theorem coalesceMulti_vertexSet {s : ℕ} (T : Hypergraph V) (u : Fin s → V)
    (F : Fin s → Hypergraph V) (v : Fin s → V) :
    V(coalesceMulti T u F v) = V(T) ∪ ⋃ i : Fin s, coalesceMap (u i) (v i) '' V(F i) := by rfl
@[simp] theorem coalesceMulti_edgeSet {s : ℕ} (T : Hypergraph V) (u : Fin s → V)
    (F : Fin s → Hypergraph V) (v : Fin s → V) :
    E(coalesceMulti T u F v) =
      E(T) ∪ ⋃ i : Fin s, Set.image (coalesceMap (u i) (v i)) '' E(F i) := by rfl
theorem coalesceMulti_vertexSet_of_mem {s : ℕ} {T : Hypergraph V} {u : Fin s → V}
    (hu : ∀ i, u i ∈ V(T)) (F : Fin s → Hypergraph V) (v : Fin s → V) :
    V(coalesceMulti T u F v) = V(T) ∪ ⋃ i : Fin s, (V(F i) \ {v i}) := by
  classical
  ext x
  simp only [coalesceMulti_vertexSet, Set.mem_union, Set.mem_iUnion, Set.mem_image,
    Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro (hxT | ⟨i, y, hyF, rfl⟩)
    · exact Or.inl hxT
    · rw [coalesceMap_def]; split_ifs with hyv; exacts [Or.inl (hu i), Or.inr ⟨i, hyF, hyv⟩]
  · rintro (hxT | ⟨i, hxF, hxv⟩)
    · exact Or.inl hxT
    · exact Or.inr ⟨i, x, hxF, coalesceMap_of_ne hxv⟩
theorem IsKGraph.coalesceMulti {k s : ℕ} {T : Hypergraph V} {u : Fin s → V}
    {F : Fin s → Hypergraph V} {v : Fin s → V} (hT : IsKGraph k T)
    (hF : ∀ i, IsKGraph k (F i)) (hu : ∀ i, u i ∈ V(T)) (hdTF : ∀ i, Disjoint V(T) V(F i)) :
    IsKGraph k (Papers.arxiv_2605_14882.coalesceMulti T u F v) := by
  refine ⟨hT.finite_vertexSet.union (Set.finite_iUnion fun i ↦ (hF i).finite_vertexSet.image _),
    fun f hf ↦ hf.elim (hT.isUniform f) fun ⟨_, ⟨i, rfl⟩, fh⟩ ↦ ?_⟩
  let φ := isoImageOfInjOn (F i) (coalesceMap (u i) (v i)) (injOn_coalesceMap (hu i) (hdTF i))
  exact ((Iso.isKGraph_iff φ).mp (hF i)).isUniform f fh
theorem IsConnected.coalesceMulti {s : ℕ} {T : Hypergraph V} {u : Fin s → V}
    {F : Fin s → Hypergraph V} {v : Fin s → V} (hT : T.IsConnected)
    (hF : ∀ i, (F i).IsConnected) (hu : ∀ i, u i ∈ V(T)) (hv : ∀ i, v i ∈ V(F i)) :
    (Papers.arxiv_2605_14882.coalesceMulti T u F v).IsConnected := by
  let C := Papers.arxiv_2605_14882.coalesceMulti T u F v
  obtain ⟨u₀, hu₀⟩ := hT.1
  have hsubT : T.IsSubhypergraph C := ⟨Set.subset_union_left, Set.subset_union_left⟩
  have hreach₀ : ∀ x ∈ V(C), C.VertReachable x u₀ := by
    rintro x (hxT | ⟨_, ⟨i, rfl⟩, hx_img⟩)
    · exact (hT.2 hxT hu₀).of_isSubhypergraph hsubT
    · have hsub_i : ((F i).image (coalesceMap (u i) (v i))).IsSubhypergraph C :=
        ⟨(Set.subset_iUnion (fun j ↦ coalesceMap (u j) (v j) '' V(F j)) i).trans
            Set.subset_union_right,
          (Set.subset_iUnion (fun j ↦ Set.image (coalesceMap (u j) (v j)) '' E(F j)) i).trans
            Set.subset_union_right⟩
      exact (((isConnected_image (hF i) _).2 hx_img
        ⟨v i, hv i, coalesceMap_self (u i) (v i)⟩).of_isSubhypergraph hsub_i).trans
        ((hT.2 (hu i) hu₀).of_isSubhypergraph hsubT)
  exact ⟨⟨u₀, Or.inl hu₀⟩, fun x hx y hy ↦ (hreach₀ x hx).trans (hreach₀ y hy).symm⟩

private lemma ncard_iUnion_fin {α : Type*} {s : ℕ} {A : Fin s → Set α}
    (hfin : ∀ i, (A i).Finite) (hd : Pairwise fun i j ↦ Disjoint (A i) (A j)) :
    (⋃ i : Fin s, A i).ncard = ∑ i : Fin s, (A i).ncard := by
  classical
  have hU : (⋃ i : Fin s, A i).Finite := Set.finite_iUnion hfin
  have hfeq : hU.toFinset = Finset.univ.biUnion (fun i ↦ (hfin i).toFinset) := by ext x; simp
  have hdisj : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint
      (fun i ↦ (hfin i).toFinset) := fun i _ j _ hij ↦ by
    change Disjoint (hfin i).toFinset (hfin j).toFinset
    exact Finset.disjoint_left.mpr fun _ hxi hxj ↦
      Set.disjoint_left.mp (hd hij) ((Set.Finite.mem_toFinset _).mp hxi)
        ((Set.Finite.mem_toFinset _).mp hxj)
  rw [Set.ncard_eq_toFinset_card _ hU, hfeq, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun i _ ↦ (Set.ncard_eq_toFinset_card _ (hfin i)).symm

theorem coalesceMulti_order {s : ℕ} {T : Hypergraph V} {u : Fin s → V}
    {F : Fin s → Hypergraph V} {v : Fin s → V} (hT : V(T).Finite)
    (hF : ∀ i, V(F i).Finite) (hu : ∀ i, u i ∈ V(T)) (hv : ∀ i, v i ∈ V(F i))
    (hdTF : ∀ i, Disjoint V(T) V(F i)) (hdFF : Pairwise fun i j ↦ Disjoint V(F i) V(F j)) :
    (coalesceMulti T u F v).order + s = T.order + ∑ i : Fin s, (F i).order := by
  rw [order_def, coalesceMulti_vertexSet_of_mem hu F v,
    Set.ncard_union_eq (Set.disjoint_iUnion_right.mpr fun i ↦ (hdTF i).mono_right Set.sdiff_subset)
      hT (Set.finite_iUnion fun i ↦ (hF i).sdiff),
    ncard_iUnion_fin (fun i ↦ (hF i).sdiff)
      (fun _ _ hij ↦ (hdFF hij).mono Set.sdiff_subset Set.sdiff_subset)]
  have hsum_add : (∑ i : Fin s, (V(F i) \ {v i}).ncard) + s = ∑ i : Fin s, (F i).order := by
    calc (∑ i : Fin s, (V(F i) \ {v i}).ncard) + s
        = (∑ i : Fin s, (V(F i) \ {v i}).ncard) + ∑ _i : Fin s, 1 := by simp
      _ = ∑ i : Fin s, ((V(F i) \ {v i}).ncard + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin s, (F i).order := Finset.sum_congr rfl fun i _ ↦ by
          have h := order_deleteVert (hF i) (hv i)
          rwa [order_def, deleteVert_vertexSet] at h
  rw [order_def]; omega

theorem coalesceMulti_size {k s : ℕ} {T : Hypergraph V} {u : Fin s → V}
    {F : Fin s → Hypergraph V} {v : Fin s → V} (hk : 2 ≤ k) (hT : IsKGraph k T)
    (hF : ∀ i, IsKGraph k (F i)) (hu : ∀ i, u i ∈ V(T))
    (hdTF : ∀ i, Disjoint V(T) V(F i)) (hdFF : Pairwise fun i j ↦ Disjoint V(F i) V(F j)) :
    (coalesceMulti T u F v).size = T.size + ∑ i : Fin s, (F i).size := by
  let E_i : Fin s → Set (Set V) := fun i ↦ Set.image (coalesceMap (u i) (v i)) '' E(F i)
  have hwitness : ∀ (i : Fin s) {f : Set V}, f ∈ E_i i → ∃ x ∈ f, x ∈ V(F i) ∧ x ≠ v i := by
    rintro i _ ⟨e, he, rfl⟩
    have hcard : 2 ≤ e.ncard := (hF i).isUniform.ncard_eq he ▸ hk
    obtain ⟨x, hx, hxv⟩ : ∃ x ∈ e, x ≠ v i := by
      by_contra hall; push Not at hall
      have hsub : e ⊆ {v i} := fun y hy ↦ Set.mem_singleton_iff.mpr (hall y hy)
      have := (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)
      omega
    exact ⟨x, ⟨x, hx, coalesceMap_of_ne hxv⟩, (F i).mem_vertexSet_of_mem_edgeSet he hx, hxv⟩
  have hdTE : Disjoint E(T) (⋃ i : Fin s, E_i i) :=
    Set.disjoint_iUnion_right.mpr fun i ↦ Set.disjoint_left.mpr fun f hfT hfE ↦
      let ⟨x, hxf, hxF, _⟩ := hwitness i hfE
      Set.disjoint_left.mp (hdTF i) (T.mem_vertexSet_of_mem_edgeSet hfT hxf) hxF
  have hdEE : Pairwise fun i j : Fin s ↦ Disjoint (E_i i) (E_i j) := fun i j hij ↦ by
    change Disjoint (E_i i) (E_i j)
    rw [Set.disjoint_left]; rintro f hfi ⟨e', he', rfl⟩
    obtain ⟨x, ⟨y, hy, hyx⟩, hxFi, _⟩ := hwitness i hfi
    classical rw [coalesceMap_def] at hyx; split_ifs at hyx
    · exact Set.disjoint_left.mp (hdTF i) (hyx ▸ hu j) hxFi
    · exact Set.disjoint_left.mp (hdFF hij) hxFi (hyx ▸ (F j).mem_vertexSet_of_mem_edgeSet he' hy)
  have hfinE : ∀ i, (E_i i).Finite := fun i ↦ (hF i).finite_edgeSet.image _
  rw [size_def, coalesceMulti_edgeSet,
    Set.ncard_union_eq hdTE hT.finite_edgeSet (Set.finite_iUnion hfinE),
    ncard_iUnion_fin hfinE hdEE, ← size_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  let φ := isoImageOfInjOn (F i) (coalesceMap (u i) (v i)) (injOn_coalesceMap (hu i) (hdTF i))
  exact φ.size_eq.symm

end ShiftingAndCoalescence

end Papers.arxiv_2605_14882
