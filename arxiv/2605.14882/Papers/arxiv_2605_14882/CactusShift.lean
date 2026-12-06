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

public import Papers.arxiv_2605_14882.CactusStructure
public import Papers.arxiv_2605_14882.StarAndPendant

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Pendant `k`-Trees, Cactus Decompositions, and Linear `3`-Cycle Shifts

This module develops the combinatorial cactus decomposition and shifting-invariance lemmas used in
Section 4.2 of `arXiv:2605.14882v1`:
- Pendant `k`-trees (`IsPendantKTree`), maximal pendant `k`-trees (`IsMaximalPendantKTree`),
  complement and external coalescence characterizations (`isPendantKTree_iff_complement`,
  `isPendantKTree_iff_exists_coalesce`, `IsPendantKTree.exists_coalesce_iso`), edge predicates
  (`EdgeInCycle`, `EdgeInPendantKTree`), and existence of maximal pendant `k`-trees containing a
  given edge (`exists_maximal_pendantKTree_of_edge`).
- Single- and multi-vertex coalescence invariance for `k`-cacti and linear `k`-cacti
  (`coalesce_isKCactus_and_cycleCount`, `coalesceMulti_isKCactus_and_cycleCount`).
- Lemma 4.4(a) multi-vertex tree decomposition for edges outside all cycles and pendant `k`-trees
  (`exists_coalesceMulti_of_not_cycle_not_pendant`).
- Lemma 4.4(b) single-cut decomposition at a cycle vertex of cycle-degree `1` and total degree `> 1`
  (`exists_coalesce_of_cycle_deg_one`).
- Remark 4.7 on shifting linear `3`-cycles (`not_isLinear_shiftHypergraph_linearThreeCycle`,
  `shiftHypergraph_linearThreeCycle_of_two`).

All results are proved under standard Lean axioms.

## Source correspondence

- `arXiv:2605.14882v1`, Section 4.1 (lines 1378–1382) and Section 4.2 (Lemma 4.4(a)–(b),
  lines 1440–1476; Remark 4.7, lines 1602–1607).

## Formalization notes

None in this module.
-/

public section

open scoped Finset
open Hypergraph

namespace Papers.arxiv_2605_14882

section SharedHelpers

variable {V V₁ V₂ V₃ α : Type*}

private noncomputable def isoImageOfInjOn (G : Hypergraph V₁) (f : V₁ → V₂)
    (hf : Set.InjOn f V(G)) : G.Iso (G.image f) := by
  let g : V(G) → V(G.image f) := fun x ↦ ⟨f x.1, Set.mem_image_of_mem f x.2⟩
  have hbij : Function.Bijective g :=
    ⟨fun x y h ↦ Subtype.ext (hf x.2 y.2 (congrArg Subtype.val h)),
      fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let eqv := Equiv.ofBijective g hbij
  have hmap : ∀ s ⊆ V(G), Hypergraph.mapSet eqv s = f '' s := fun s hs ↦ Set.ext fun y ↦ by
    simp only [Hypergraph.mem_mapSet_iff, Set.mem_image, eqv, Equiv.ofBijective_apply, g]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x.1, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hs hx⟩, hx, hxy⟩⟩
  refine Iso.ofBijectiveEdges eqv
    (fun e he ↦ by rw [hmap e (G.subset_vertexSet_of_mem_edgeSet he)]; exact ⟨e, he, rfl⟩)
    fun e' ⟨e, he, h⟩ ↦ by
      have hsub := G.subset_vertexSet_of_mem_edgeSet he
      rw [← h, ← hmap e hsub, Hypergraph.mapSet_symm_mapSet eqv hsub]; exact he

private lemma isoImageOfInjOn_apply (G : Hypergraph V₁) (f : V₁ → V₂) (hf : Set.InjOn f V(G))
    (x : V(G)) : (isoImageOfInjOn G f hf).apply x = f x.1 := rfl

private noncomputable def isoImageEq (G : Hypergraph V₁) (H : Hypergraph V₂) (f : V₁ → V₂)
    (hf : Set.InjOn f V(G)) (hEq : G.image f = H) : G.Iso H :=
  (isoImageOfInjOn G f hf).trans (by subst hEq; exact Iso.refl _)

private lemma isoImageEq_apply (G : Hypergraph V₁) (H : Hypergraph V₂) (f : V₁ → V₂)
    (hf : Set.InjOn f V(G)) (hEq : G.image f = H) (x : V(G)) :
    (isoImageEq G H f hf hEq).apply x = f x.1 := by
  subst hEq
  rw [isoImageEq, Iso.trans_apply, Iso.refl_apply, ← Iso.apply_def, isoImageOfInjOn_apply]

private lemma isoImageEq_mapSet (G : Hypergraph V₁) (H : Hypergraph V₂) (f : V₁ → V₂)
    (hf : Set.InjOn f V(G)) (hEq : G.image f = H) {s : Set V₁} (hs : s ⊆ V(G)) :
    (isoImageEq G H f hf hEq).mapSet s = f '' s := by
  subst hEq; ext y; simp only [Iso.mapSet_def, Hypergraph.mem_mapSet_iff, Set.mem_image]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x.1, hx, by simpa [← Iso.apply_def, isoImageEq_apply] using hxy⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hs hx⟩, hx, by simpa [← Iso.apply_def, isoImageEq_apply] using hxy⟩⟩

private lemma image_image_eq_of_comp (G : Hypergraph V₁) {f : V₁ → V₂} {g : V₂ → V₃} {h : V₁ → V₃}
    (hcomp : ∀ x, g (f x) = h x) : (G.image f).image g = G.image h := by
  ext z
  · simp only [image_vertexSet, Set.image_image, hcomp]
  · simp only [image_edgeSet, Set.mem_image]
    exact ⟨fun ⟨_, ⟨e, he, rfl⟩, hze⟩ ↦ ⟨e, he, by simpa only [Set.image_image, hcomp] using hze⟩,
      fun ⟨e, he, hze⟩ ↦ ⟨f '' e, ⟨e, he, rfl⟩, by simpa only [Set.image_image, hcomp] using hze⟩⟩

private noncomputable def liftRoot (v : V) (r : α) : V → V ⊕ α := by
  classical exact fun x ↦ if x = v then Sum.inr r else Sum.inl x

private lemma liftRoot_eq_inl_iff {v x y : V} {r : α} :
    liftRoot v r x = Sum.inl y ↔ x ≠ v ∧ x = y := by
  classical by_cases h : x = v <;> simp [liftRoot, h]

private lemma liftRoot_eq_iff {v₁ v₂ x y : V} {r₁ r₂ : α} :
    liftRoot v₁ r₁ x = liftRoot v₂ r₂ y ↔
      (x = v₁ ∧ y = v₂ ∧ r₁ = r₂) ∨ (x ≠ v₁ ∧ y ≠ v₂ ∧ x = y) := by
  classical by_cases hx : x = v₁ <;> by_cases hy : y = v₂ <;> simp [liftRoot, hx, hy]

private lemma liftRoot_injective (v : V) (r : α) : Function.Injective (liftRoot v r) :=
  fun _ _ hxy ↦ (liftRoot_eq_iff.mp hxy).elim (fun ⟨hx, hy, _⟩ ↦ hx.trans hy.symm) fun h ↦ h.2.2

private lemma coalesceMap_liftRoot (v : V) (r : α) (x : V) :
    coalesceMap (Sum.inl v) (Sum.inr r) (liftRoot v r x) = Sum.inl x := by
  classical
  dsimp only [liftRoot]; split_ifs with hxv
  · subst hxv; exact coalesceMap_self _ _
  · exact coalesceMap_of_ne (by simp)

private def cutComplement (H B : Hypergraph V) (v : V)
    (hcut : ∀ e ∈ E(H) \ E(B), e ∩ V(B) ⊆ {v}) : Hypergraph V where
  vertexSet := V(H) \ (V(B) \ {v})
  edgeSet := E(H) \ E(B)
  subset_vertexSet_of_mem_edgeSet' := fun e he _ hxe ↦
    ⟨H.mem_vertexSet_of_mem_edgeSet he.1 hxe, fun ⟨hxB, hxv⟩ ↦ hxv (hcut e he ⟨hxe, hxB⟩)⟩

private lemma cutComplement_spec {H B : Hypergraph V} {v : V} (hsub : B.IsSubhypergraph H)
    (hv : v ∈ V(B)) (hcut : ∀ e ∈ E(H) \ E(B), e ∩ V(B) ⊆ {v}) :
    let G := cutComplement H B v hcut
    V(H) = V(G) ∪ V(B) ∧ V(G) ∩ V(B) = {v} ∧ E(H) = E(G) ∪ E(B) ∧ Disjoint E(G) E(B) := by
  refine ⟨?_, ?_, ?_, Set.disjoint_sdiff_left⟩
  · ext x; simp only [cutComplement, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ (em (x ∈ V(B))).symm.imp (fun h ↦ ⟨hx, fun h' ↦ h h'.1⟩) id,
      fun h ↦ h.elim And.left (fun hxB ↦ hsub.1 hxB)⟩
  · ext _; simp only [cutComplement, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨_, hnot⟩, hxB⟩ ↦ by_contra fun hxv ↦ hnot ⟨hxB, hxv⟩, ?_⟩
    rintro rfl; exact ⟨⟨hsub.1 hv, fun h ↦ h.2 rfl⟩, hv⟩
  · ext e; simp only [cutComplement, Set.mem_union, Set.mem_sdiff]
    exact ⟨fun he ↦ (em (e ∈ E(B))).symm.imp (⟨he, ·⟩) id,
      fun h ↦ h.elim And.left (fun heB ↦ hsub.2 heB)⟩

private lemma injOn_coalesceMap_disj {G H : Hypergraph V} {u w : V} (hu : u ∈ V(G))
    (hd : Disjoint V(G) V(H)) : Set.InjOn (coalesceMap u w) V(H) := by
  intro x hx y hy heq
  by_cases hxw : x = w <;> by_cases hyw : y = w
  · exact hxw.trans hyw.symm
  · rw [hxw, coalesceMap_self, coalesceMap_of_ne hyw] at heq
    exact (Set.disjoint_left.mp hd (heq ▸ hu) hy).elim
  · rw [hyw, coalesceMap_self, coalesceMap_of_ne hxw] at heq
    exact (Set.disjoint_left.mp hd (heq.symm ▸ hu) hx).elim
  · rwa [coalesceMap_of_ne hxw, coalesceMap_of_ne hyw] at heq

private lemma inter_image_coalesceMap_eq {G H : Hypergraph V} {u w : V} (hu : u ∈ V(G))
    (hw : w ∈ V(H)) (hd : Disjoint V(G) V(H)) :
    V(G) ∩ V(H.image (coalesceMap u w)) = {u} := by
  ext x; simp only [Set.mem_inter_iff, image_vertexSet, Set.mem_image, Set.mem_singleton_iff]
  refine ⟨?_, by rintro rfl; exact ⟨hu, w, hw, coalesceMap_self _ w⟩⟩
  rintro ⟨hxG, y, hyH, rfl⟩
  by_cases hyw : y = w
  · rw [hyw, coalesceMap_self]
  · rw [coalesceMap_of_ne hyw] at hxG; exact (Set.disjoint_left.mp hd hxG hyH).elim

private lemma exists_mem_ne_of_two_le_uniform {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hu : H.IsUniform k) {e : Set V} (he : e ∈ E(H)) (x : V) : ∃ y ∈ e, y ≠ x := by
  by_contra hall; push Not at hall
  have hle := (Set.ncard_le_ncard (fun y hy ↦ Set.mem_singleton_iff.mpr (hall y hy))
    (Set.finite_singleton x)).trans_eq (Set.ncard_singleton x)
  have hcard := hu.ncard_eq he; omega

private lemma isKGraph_of_isKCactus {k : ℕ} {H : Hypergraph V} (h : IsKCactus k H) :
    IsKGraph k H := isKGraph_iff.mpr ⟨h.finite_vertexSet, h.isUniform⟩

private lemma isKCactus_of_isKTree {k : ℕ} {T : Hypergraph V} (h : IsKTree k T) :
    IsKCactus k T :=
  (IsHypertree.isLinearKCactus h.isKGraph.finite_vertexSet h.isKGraph.isUniform h.isHypertree).1

end SharedHelpers

/-! ### Section 1: Pendant `k`-Trees and Maximal Pendant `k`-Trees -/

section PendantKTrees

variable {V V₁ V₂ : Type*}

/-- A subhypergraph `T` of `H` is a *pendant `k`-tree* of `H` with root `v` if `T` is a `k`-tree
with `v ∈ V(T)` and `H` decomposes as a single-vertex gluing of a `k`-graph `G` and `T` at `v`
with disjoint edge sets. -/
@[nolint defsWithUnderscore]
def IsPendantKTree (k : ℕ) (H T : Hypergraph V) (v : V) : Prop :=
  IsKTree k T ∧ T.IsSubhypergraph H ∧ v ∈ V(T) ∧
    ∃ G : Hypergraph V, IsKGraph k G ∧ V(H) = V(G) ∪ V(T) ∧
      V(G) ∩ V(T) = {v} ∧ E(H) = E(G) ∪ E(T) ∧ Disjoint E(G) E(T)

lemma isPendantKTree_def (k : ℕ) (H T : Hypergraph V) (v : V) :
    IsPendantKTree k H T v ↔ IsKTree k T ∧ T.IsSubhypergraph H ∧ v ∈ V(T) ∧
      ∃ G : Hypergraph V, IsKGraph k G ∧ V(H) = V(G) ∪ V(T) ∧
        V(G) ∩ V(T) = {v} ∧ E(H) = E(G) ∪ E(T) ∧ Disjoint E(G) E(T) := Iff.rfl

@[simp, grind =] theorem isPendantKTree_iff {k : ℕ} {H T : Hypergraph V} {v : V} :
    IsPendantKTree k H T v ↔ IsKTree k T ∧ T.IsSubhypergraph H ∧ v ∈ V(T) ∧
      ∃ G : Hypergraph V, IsKGraph k G ∧ V(H) = V(G) ∪ V(T) ∧
        V(G) ∩ V(T) = {v} ∧ E(H) = E(G) ∪ E(T) ∧ Disjoint E(G) E(T) := Iff.rfl

/-- Complement characterization of pendant `k`-trees: `T` is a pendant `k`-tree of `H` at `v` iff
`H` is a `k`-graph, `T` is a `k`-tree subhypergraph containing `v`, and every hyperedge of
`E(H) \ E(T)` meets `V(T)` at most in `{v}`. -/
theorem isPendantKTree_iff_complement {k : ℕ} {H T : Hypergraph V} {v : V} :
    IsPendantKTree k H T v ↔
      IsKGraph k H ∧ IsKTree k T ∧ T.IsSubhypergraph H ∧ v ∈ V(T) ∧
        ∀ e ∈ E(H) \ E(T), e ∩ V(T) ⊆ {v} := by
  rw [isPendantKTree_def]
  constructor
  · rintro ⟨hT, hsub, hv, G, hG, hVu, hVi, hEu, _⟩
    refine ⟨isKGraph_iff.mpr ⟨hVu ▸ hG.finite_vertexSet.union hT.isKGraph.finite_vertexSet,
      fun e he ↦ (hEu ▸ he).elim (hG.isUniform e) (hT.isKGraph.isUniform e)⟩, hT, hsub, hv,
      fun e ⟨heH, heT⟩ x ⟨hxe, hxT⟩ ↦
        hVi ▸ ⟨G.mem_vertexSet_of_mem_edgeSet ((hEu ▸ heH).resolve_right heT) hxe, hxT⟩⟩
  · rintro ⟨hH, hT, hsub, hv, hcut⟩
    let G := cutComplement H T v hcut
    have hG : IsKGraph k G :=
      isKGraph_iff.mpr ⟨hH.finite_vertexSet.subset Set.sdiff_subset, fun e he ↦ hH.isUniform e he.1⟩
    exact ⟨hT, hsub, hv, G, hG, cutComplement_spec hsub hv hcut⟩

private noncomputable def isoSubOfMapSet {H : Hypergraph V₁} {K : Hypergraph V₂} (φ : H.Iso K)
    {T : Hypergraph V₁} (hsub : T.IsSubhypergraph H) {T' : Hypergraph V₂}
    (hV : φ.mapSet V(T) = V(T')) (hE : φ.mapSet '' E(T) = E(T')) : T.Iso T' := by
  let g : V(T) → V(T') := fun x ↦ ⟨φ.apply ⟨x.1, hsub.1 x.2⟩, hV ▸ φ.apply_mem_mapSet_iff.mpr x.2⟩
  have hbij : Function.Bijective g := by
    refine ⟨fun x y hxy ↦ Subtype.ext ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have hxy' : (g x).1 = (g y).1 := congrArg Subtype.val hxy
      dsimp only [g] at hxy'; rw [Iso.apply_def, Iso.apply_def] at hxy'
      exact congrArg (Subtype.val : V(H) → V₁) (φ.toEquiv.injective (Subtype.ext hxy'))
    · obtain ⟨hyK, hxT⟩ := φ.mem_mapSet_iff.mp (hV.symm ▸ hy)
      exact ⟨⟨(φ.toEquiv.symm ⟨y, hyK⟩).1, hxT⟩, Subtype.ext (by simp [g, Iso.apply_def])⟩
  let eqv := Equiv.ofBijective g hbij
  have hmap : ∀ s ⊆ V(T), Hypergraph.mapSet eqv s = φ.mapSet s := fun s hs ↦ Set.ext fun y ↦ by
    simp only [Hypergraph.mem_mapSet_iff, Iso.mapSet_def, eqv, Equiv.ofBijective_apply, g]
    exact ⟨fun ⟨x, hxs, hxy⟩ ↦ ⟨⟨x.1, hsub.1 x.2⟩, hxs, hxy⟩,
      fun ⟨x, hxs, hxy⟩ ↦ ⟨⟨x.1, hs hxs⟩, hxs, hxy⟩⟩
  refine Iso.ofBijectiveEdges eqv
    (fun e he ↦ by rw [hmap e (T.subset_vertexSet_of_mem_edgeSet he), ← hE]; exact ⟨e, he, rfl⟩)
    fun f hf ↦ by
      obtain ⟨e, heT, hfe⟩ := (hE.symm ▸ hf : f ∈ φ.mapSet '' E(T))
      have heV := T.subset_vertexSet_of_mem_edgeSet heT
      rw [← hfe, ← hmap e heV, Hypergraph.mapSet_symm_mapSet eqv heV]; exact heT

/-- External coalescence characterization of pendant `k`-trees (faithful to Section 4.1):
`T` is a pendant `k`-tree of `H` at `v` iff `H` is isomorphic to `coalesce G' u' T' v'`
for vertex-disjoint `k`-graph `G'` and `k`-tree `T'` by an isomorphism mapping `v` to `u'` and `T`
onto the coalesced copy of `T'`. -/
theorem isPendantKTree_iff_exists_coalesce {k : ℕ} {H T : Hypergraph V} {v : V} :
    IsPendantKTree k H T v ↔
      ∃ (hsub : T.IsSubhypergraph H) (hv : v ∈ V(T))
        (G' T' : Hypergraph (V ⊕ V)) (u' v' : V ⊕ V),
        Disjoint V(G') V(T') ∧ IsKGraph k G' ∧ IsKTree k T' ∧ u' ∈ V(G') ∧ v' ∈ V(T') ∧
        ∃ φ : H.Iso (coalesce G' u' T' v'),
          φ.apply ⟨v, hsub.1 hv⟩ = u' ∧
          φ.mapSet V(T) = coalesceMap u' v' '' V(T') ∧
          φ.mapSet '' E(T) = Set.image (coalesceMap u' v') '' E(T') := by
  classical
  constructor
  · intro hP
    obtain ⟨hT, hsub, hv, G, hG, hVu, hVi, hEu, _⟩ := (isPendantKTree_def k H T v).mp hP
    let G' : Hypergraph (V ⊕ V) := G.image Sum.inl
    let T' : Hypergraph (V ⊕ V) := T.image Sum.inr
    let u' : V ⊕ V := Sum.inl v
    let v' : V ⊕ V := Sum.inr v
    have hvG : v ∈ V(G) := (hVi.symm ▸ Set.mem_singleton v : v ∈ V(G) ∩ V(T)).1
    have hd : Disjoint V(G') V(T') := Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ by
      rw [← h1] at h2; cases h2
    have hG' : IsKGraph k G' :=
      (Iso.isKGraph_iff (isoImageOfInjOn G Sum.inl Sum.inl_injective.injOn)).mp hG
    have hT' : IsKTree k T' :=
      (Iso.isKTree_iff (isoImageOfInjOn T Sum.inr Sum.inr_injective.injOn)).mp hT
    let f : V → V ⊕ V := fun x ↦ if x ∈ V(G) then Sum.inl x else Sum.inr x
    have hf_inj : Function.Injective f := fun x y hxy ↦ by
      dsimp only [f] at hxy; split_ifs at hxy <;> simp_all
    have hf_T : ∀ x ∈ V(T), coalesceMap u' v' (Sum.inr x) = f x := fun x hxT ↦ by
      dsimp only [f]
      by_cases hxv : x = v
      · subst hxv; rw [coalesceMap_self, ite_eq_left_iff.mpr fun h ↦ (h hvG).elim]
      · have hxG : x ∉ V(G) := fun h ↦ hxv (Set.mem_singleton_iff.mp (hVi ▸ ⟨h, hxT⟩))
        rw [coalesceMap_of_ne (fun h ↦ hxv (Sum.inr_injective h)),
          ite_eq_right_iff.mpr fun h ↦ (hxG h).elim]
    have hC_eq : H.image f = coalesce G' u' T' v' := by
      ext x
      · simp only [image_vertexSet, coalesce_vertexSet, G', T', Set.mem_union, Set.mem_image]
        refine ⟨fun ⟨a, haH, hax⟩ ↦ (hVu ▸ haH).elim
            (fun haG ↦ Or.inl ⟨a, haG, by simpa only [f, haG, ↓reduceIte] using hax⟩)
            (fun haT ↦ Or.inr ⟨Sum.inr a, ⟨a, haT, rfl⟩, (hf_T a haT).trans hax⟩), ?_⟩
        rintro (⟨a, haG, rfl⟩ | ⟨_, ⟨a, haT, rfl⟩, rfl⟩)
        · exact ⟨a, hVu ▸ Or.inl haG, by simp [f, haG]⟩
        · exact ⟨a, hsub.1 haT, (hf_T a haT).symm⟩
      · simp only [image_edgeSet, coalesce_edgeSet, G', T', Set.mem_union, Set.mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨e, heH, rfl⟩
          rcases (hEu ▸ heH) with heG | heT
          · exact Or.inl ⟨e, heG, Set.image_congr fun a ha ↦ by
              simp [f, G.mem_vertexSet_of_mem_edgeSet heG ha]⟩
          · exact Or.inr ⟨Sum.inr '' e, ⟨e, heT, rfl⟩, by
              rw [Set.image_image]
              exact Set.image_congr fun a ha ↦ hf_T a (T.mem_vertexSet_of_mem_edgeSet heT ha)⟩
        · rintro (⟨e, heG, rfl⟩ | ⟨_, ⟨e, heT, rfl⟩, rfl⟩)
          · exact ⟨e, hEu ▸ Or.inl heG, Set.image_congr fun a ha ↦ by
              simp [f, G.mem_vertexSet_of_mem_edgeSet heG ha]⟩
          · exact ⟨e, hsub.2 heT, by
              rw [Set.image_image]
              exact Set.image_congr fun a ha ↦
                (hf_T a (T.mem_vertexSet_of_mem_edgeSet heT ha)).symm⟩
    let φ : H.Iso (coalesce G' u' T' v') := isoImageEq H _ f hf_inj.injOn hC_eq
    refine ⟨hsub, hv, G', T', u', v', hd, hG', hT', ⟨v, hvG, rfl⟩, ⟨v, hv, rfl⟩, φ,
      by rw [isoImageEq_apply]; simp [f, u', hvG], ?_, ?_⟩
    · rw [isoImageEq_mapSet _ _ _ _ _ hsub.1]; ext z
      simp only [T', image_vertexSet, Set.mem_image]
      exact ⟨fun ⟨a, haT, haz⟩ ↦ ⟨Sum.inr a, ⟨a, haT, rfl⟩, (hf_T a haT).trans haz⟩,
        fun ⟨_, ⟨a, haT, rfl⟩, haz⟩ ↦ ⟨a, haT, (hf_T a haT).symm.trans haz⟩⟩
    · ext e'; simp only [T', image_edgeSet, Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨e, heT, rfl⟩
        rw [isoImageEq_mapSet _ _ _ _ _ ((T.subset_vertexSet_of_mem_edgeSet heT).trans hsub.1)]
        exact ⟨Sum.inr '' e, ⟨e, heT, rfl⟩, by
          rw [Set.image_image]
          exact Set.image_congr fun a ha ↦ hf_T a (T.mem_vertexSet_of_mem_edgeSet heT ha)⟩
      · rintro ⟨_, ⟨e, heT, rfl⟩, rfl⟩
        exact ⟨e, heT, by
          rw [isoImageEq_mapSet _ _ _ _ _ ((T.subset_vertexSet_of_mem_edgeSet heT).trans hsub.1),
            Set.image_image]
          exact Set.image_congr fun a ha ↦ (hf_T a (T.mem_vertexSet_of_mem_edgeSet heT ha)).symm⟩
  · rintro ⟨hsub, hv, G', T', u', v', hd, hG', hT', hu', hv', φ, hφv, hφV, hφE⟩
    let T_img : Hypergraph (V ⊕ V) := T'.image (coalesceMap u' v')
    have hT_img : IsKTree k T_img :=
      (Iso.isKTree_iff (isoImageOfInjOn T' _ (injOn_coalesceMap_disj hu' hd))).mp hT'
    have hH : IsKGraph k H := (Iso.isKGraph_iff φ).mpr (hG'.coalesce hT'.isKGraph hu' v' hd)
    have hT : IsKTree k T := (Iso.isKTree_iff (isoSubOfMapSet φ hsub hφV hφE)).mpr hT_img
    refine isPendantKTree_iff_complement.mpr ⟨hH, hT, hsub, hv, fun e ⟨heH, heT⟩ x ⟨hxe, hxT⟩ ↦ ?_⟩
    have hf_notT : φ.mapSet e ∉ Set.image (coalesceMap u' v') '' E(T') := by
      rw [← hφE]; rintro ⟨e₁, he₁T, heq⟩
      have he1 : e₁ = e := by
        rw [← φ.symm_mapSet_mapSet ((T.subset_vertexSet_of_mem_edgeSet he₁T).trans hsub.1),
          ← φ.symm_mapSet_mapSet (H.subset_vertexSet_of_mem_edgeSet heH), heq]
      exact heT (he1 ▸ he₁T)
    have hfG' : φ.mapSet e ∈ E(G') :=
      (coalesce_edgeSet G' u' T' v' ▸ φ.mapSet_mem_edgeSet heH).resolve_right hf_notT
    have hx_inter : φ.apply ⟨x, hsub.1 hxT⟩ ∈ V(G') ∩ V(T_img) :=
      ⟨G'.mem_vertexSet_of_mem_edgeSet hfG' (φ.apply_mem_mapSet_iff.mpr hxe),
        by rw [image_vertexSet, ← hφV]; exact φ.apply_mem_mapSet_iff.mpr hxT⟩
    have hxu' : φ.apply ⟨x, hsub.1 hxT⟩ = u' :=
      Set.mem_singleton_iff.mp (inter_image_coalesceMap_eq hu' hv' hd ▸ hx_inter)
    have hxv : (⟨x, hsub.1 hxT⟩ : V(H)) = ⟨v, hsub.1 hv⟩ :=
      φ.toEquiv.injective (Subtype.ext (hxu'.trans hφv.symm))
    exact Set.mem_singleton_iff.mpr (congrArg Subtype.val hxv)

/-- Every pendant `k`-tree decomposition yields an external coalescence isomorphism with
`Nonempty (H.Iso (coalesce G' u' T' v')) ∧ Nonempty (T.Iso T')`. -/
theorem IsPendantKTree.exists_coalesce_iso {k : ℕ} {H T : Hypergraph V} {v : V}
    (hP : IsPendantKTree k H T v) :
    ∃ (G' T' : Hypergraph (V ⊕ V)) (u' v' : V ⊕ V),
      Disjoint V(G') V(T') ∧ IsKGraph k G' ∧ IsKTree k T' ∧ u' ∈ V(G') ∧ v' ∈ V(T') ∧
      Nonempty (H.Iso (coalesce G' u' T' v')) ∧ Nonempty (T.Iso T') := by
  obtain ⟨hsub, _, G', T', u', v', hd, hG', hT', hu', hv', φ, _, hφV, hφE⟩ :=
    isPendantKTree_iff_exists_coalesce.mp hP
  exact ⟨G', T', u', v', hd, hG', hT', hu', hv', ⟨φ⟩,
    ⟨(isoSubOfMapSet φ hsub hφV hφE).trans
      (isoImageOfInjOn T' _ (injOn_coalesceMap_disj hu' hd)).symm⟩⟩

/-- A pendant `k`-tree `T` of `H` at `v` is *maximal* if no other pendant `k`-tree `T'` of `H`
strictly contains `T`. -/
@[nolint defsWithUnderscore]
def IsMaximalPendantKTree (k : ℕ) (H T : Hypergraph V) (v : V) : Prop :=
  IsPendantKTree k H T v ∧ ∀ T' v', IsPendantKTree k H T' v' → T.IsSubhypergraph T' → T = T'

lemma isMaximalPendantKTree_def (k : ℕ) (H T : Hypergraph V) (v : V) :
    IsMaximalPendantKTree k H T v ↔
      IsPendantKTree k H T v ∧
        ∀ T' v', IsPendantKTree k H T' v' → T.IsSubhypergraph T' → T = T' := Iff.rfl

@[simp, grind =] theorem isMaximalPendantKTree_iff {k : ℕ} {H T : Hypergraph V} {v : V} :
    IsMaximalPendantKTree k H T v ↔
      IsPendantKTree k H T v ∧
        ∀ T' v', IsPendantKTree k H T' v' → T.IsSubhypergraph T' → T = T' := Iff.rfl

/-- An edge `e` lies in a Berge cycle of `H`. -/
@[nolint defsWithUnderscore]
def EdgeInCycle (H : Hypergraph V) (e : Set V) : Prop :=
  ∃ C : BergeCycle H, e ∈ C.edgeSet

lemma edgeInCycle_def (H : Hypergraph V) (e : Set V) :
    EdgeInCycle H e ↔ ∃ C : BergeCycle H, e ∈ C.edgeSet := Iff.rfl

@[simp, grind =] theorem edgeInCycle_iff {H : Hypergraph V} {e : Set V} :
    EdgeInCycle H e ↔ ∃ C : BergeCycle H, e ∈ C.edgeSet := Iff.rfl

/-- An edge `e` lies in some pendant `k`-tree of `H`. -/
@[nolint defsWithUnderscore]
def EdgeInPendantKTree (k : ℕ) (H : Hypergraph V) (e : Set V) : Prop :=
  ∃ T v, IsPendantKTree k H T v ∧ e ∈ E(T)

lemma edgeInPendantKTree_def (k : ℕ) (H : Hypergraph V) (e : Set V) :
    EdgeInPendantKTree k H e ↔ ∃ T v, IsPendantKTree k H T v ∧ e ∈ E(T) := Iff.rfl

@[simp, grind =] theorem edgeInPendantKTree_iff {k : ℕ} {H : Hypergraph V} {e : Set V} :
    EdgeInPendantKTree k H e ↔ ∃ T v, IsPendantKTree k H T v ∧ e ∈ E(T) := Iff.rfl

/-- Every hyperedge of a `k`-graph `H` lying in some pendant `k`-tree lies in a maximal pendant
`k`-tree of `H`. -/
theorem exists_maximal_pendantKTree_of_edge {k : ℕ} {H : Hypergraph V} (hH : IsKGraph k H)
    {e : Set V} (he : EdgeInPendantKTree k H e) :
    ∃ T v, IsMaximalPendantKTree k H T v ∧ e ∈ E(T) := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ T v, IsPendantKTree k H T v ∧ e ∈ E(T) ∧ T.order + T.size = n
  have hle_N : ∀ T : Hypergraph V, T.IsSubhypergraph H → T.order + T.size ≤ H.order + H.size :=
    fun T hsub ↦ Nat.add_le_add (Set.ncard_le_ncard hsub.1 hH.finite_vertexSet)
      (Set.ncard_le_ncard hsub.2 hH.finite_edgeSet)
  obtain ⟨T₀, v₀, hP₀, he₀⟩ := he
  let S : Finset ℕ := (Finset.range (H.order + H.size + 1)).filter P
  have hS_ne : S.Nonempty := ⟨T₀.order + T₀.size, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle_N T₀ hP₀.2.1)), T₀, v₀, hP₀, he₀, rfl⟩⟩
  obtain ⟨T, v, hPT, heT, hcard⟩ := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  refine ⟨T, v, ⟨hPT, fun T' v' hPT' hsub ↦ ?_⟩, heT⟩
  have hm_ge : T'.order + T'.size ≤ S.max' hS_ne := S.le_max' _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle_N T' hPT'.2.1)), T', v', hPT', hsub.2 heT, rfl⟩)
  have hVle := Set.ncard_le_ncard hsub.1 hPT'.1.isKGraph.finite_vertexSet
  have hEle := Set.ncard_le_ncard hsub.2 hPT'.1.isKGraph.finite_edgeSet
  rw [order_def, size_def] at hcard hm_ge
  exact Hypergraph.ext
    (Set.eq_of_subset_of_ncard_le hsub.1 (by omega) hPT'.1.isKGraph.finite_vertexSet)
    (Set.eq_of_subset_of_ncard_le hsub.2 (by omega) hPT'.1.isKGraph.finite_edgeSet)

end PendantKTrees

/-! ### Section 2: Cactus and Cycle-Count Invariance under Coalescence -/

section CoalesceCactusInvariance

variable {V : Type*}

/-- Single-vertex coalescence of vertex-disjoint `k`-cacti preserves `IsKCactus`, adds cycle counts,
and preserves linearity. -/
theorem coalesce_isKCactus_and_cycleCount {k : ℕ} {G H : Hypergraph V} (hG : IsKCactus k G)
    (hH : IsKCactus k H) {u w : V} (hu : u ∈ V(G)) (hw : w ∈ V(H)) (hd : Disjoint V(G) V(H)) :
    IsKCactus k (coalesce G u H w) ∧
      cycleCount (coalesce G u H w) = cycleCount G + cycleCount H ∧
      (IsLinearKCactus k (coalesce G u H w) ↔ IsLinearKCactus k G ∧ IsLinearKCactus k H) := by
  let H' := H.image (coalesceMap u w)
  let φ : H.Iso H' := isoImageOfInjOn H (coalesceMap u w) (injOn_coalesceMap_disj hu hd)
  have hVu : V(coalesce G u H w) = V(G) ∪ V(H') := coalesce_vertexSet G u H w
  have hVi : V(G) ∩ V(H') = {u} := inter_image_coalesceMap_eq hu hw hd
  have hEu : E(coalesce G u H w) = E(G) ∪ E(H') := coalesce_edgeSet G u H w
  have hH' : IsKCactus k H' := (Iso.isKCactus_iff φ).mp hH
  have hC : IsKCactus k (coalesce G u H w) :=
    (isKCactus_iff_of_single_cut hVu hVi hEu).mpr ⟨hG, hH'⟩
  exact ⟨hC, by rw [cycleCount_eq_add_of_single_cut hC.finite_vertexSet hVu hVi hEu,
    Iso.cycleCount_eq φ], by rw [isLinearKCactus_iff_of_single_cut hVu hVi hEu,
    Iso.isLinearKCactus_iff φ]⟩

/-- Multi-vertex coalescence of pairwise vertex-disjoint `k`-cacti onto a `k`-cactus `T` preserves
`IsKCactus`, adds cycle counts, and preserves linearity. -/
theorem coalesceMulti_isKCactus_and_cycleCount {k s : ℕ} {T : Hypergraph V} (hT : IsKCactus k T)
    {u : Fin s → V} {F : Fin s → Hypergraph V} {v : Fin s → V}
    (hF : ∀ i, IsKCactus k (F i)) (hu : ∀ i, u i ∈ V(T)) (hv : ∀ i, v i ∈ V(F i))
    (hdTF : ∀ i, Disjoint V(T) V(F i)) (hdFF : Pairwise fun i j ↦ Disjoint V(F i) V(F j)) :
    IsKCactus k (coalesceMulti T u F v) ∧
      cycleCount (coalesceMulti T u F v) = cycleCount T + ∑ i : Fin s, cycleCount (F i) ∧
      (IsLinearKCactus k (coalesceMulti T u F v) ↔
        IsLinearKCactus k T ∧ ∀ i, IsLinearKCactus k (F i)) := by
  induction s with
  | zero =>
    have heq : coalesceMulti T u F v = T := by
      ext x; · simp [coalesceMulti_vertexSet]
      · simp [coalesceMulti_edgeSet]
    rw [heq]; simp [hT]
  | succ n ih =>
    let u' : Fin n → V := fun i ↦ u i.castSucc
    let F' : Fin n → Hypergraph V := fun i ↦ F i.castSucc
    let v' : Fin n → V := fun i ↦ v i.castSucc
    obtain ⟨hC', hcc', hlin'⟩ := ih (fun i ↦ hF i.castSucc) (fun i ↦ hu i.castSucc)
      (fun i ↦ hv i.castSucc) (fun i ↦ hdTF i.castSucc)
      fun i j hij ↦ hdFF fun h ↦ hij (Fin.castSucc_injective n h)
    let H₁ := coalesceMulti T u' F' v'
    let H₂ := (F (Fin.last n)).image (coalesceMap (u (Fin.last n)) (v (Fin.last n)))
    let φ : (F (Fin.last n)).Iso H₂ :=
      isoImageOfInjOn _ _ (injOn_coalesceMap_disj (hu (Fin.last n)) (hdTF (Fin.last n)))
    have hex : ∀ P : Fin (n + 1) → Prop,
        (∃ i, P i) ↔ (∃ i : Fin n, P i.castSucc) ∨ P (Fin.last n) := fun P ↦
      ⟨fun ⟨i, hi⟩ ↦ Fin.lastCases (motive := fun j ↦ P j → _)
          Or.inr (fun j hj ↦ Or.inl ⟨j, hj⟩) i hi,
        fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨j.castSucc, hj⟩) fun h' ↦ ⟨Fin.last n, h'⟩⟩
    have hall : ∀ Q : Fin (n + 1) → Prop,
        (∀ i, Q i) ↔ (∀ i : Fin n, Q i.castSucc) ∧ Q (Fin.last n) := fun Q ↦
      ⟨fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last n)⟩, fun ⟨h1, h2⟩ i ↦ Fin.lastCases h2 h1 i⟩
    have hVu : V(coalesceMulti T u F v) = V(H₁) ∪ V(H₂) := by
      ext x; simp only [coalesceMulti_vertexSet, H₁, H₂, image_vertexSet, Set.mem_union,
        Set.mem_iUnion, hex, u', F', v']; tauto
    have hEu : E(coalesceMulti T u F v) = E(H₁) ∪ E(H₂) := by
      ext e; simp only [coalesceMulti_edgeSet, H₁, H₂, image_edgeSet, Set.mem_union,
        Set.mem_iUnion, hex, u', F', v']; tauto
    have hVi : V(H₁) ∩ V(H₂) = {u (Fin.last n)} := by
      ext x; simp only [Set.mem_inter_iff, H₁, coalesceMulti_vertexSet_of_mem (u := u')
        (fun i ↦ hu i.castSucc) F' v', H₂, image_vertexSet, Set.mem_union, Set.mem_iUnion,
        Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image]
      refine ⟨?_, by rintro rfl; exact ⟨Or.inl (hu (Fin.last n)), v (Fin.last n),
        hv (Fin.last n), coalesceMap_self _ _⟩⟩
      rintro ⟨hx₁, y, hyF, rfl⟩
      by_cases hyv : y = v (Fin.last n)
      · rw [hyv, coalesceMap_self]
      · rw [coalesceMap_of_ne hyv] at hx₁
        exact hx₁.elim (fun hxT ↦ (Set.disjoint_left.mp (hdTF (Fin.last n)) hxT hyF).elim)
          fun ⟨i, hxFi, _⟩ ↦
            (Set.disjoint_left.mp (hdFF (Fin.castSucc_lt_last i).ne) hxFi hyF).elim
    have hC : IsKCactus k (coalesceMulti T u F v) := (isKCactus_iff_of_single_cut hVu hVi hEu).mpr
      ⟨hC', (Iso.isKCactus_iff φ).mp (hF (Fin.last n))⟩
    exact ⟨hC, by
      rw [cycleCount_eq_add_of_single_cut hC.finite_vertexSet hVu hVi hEu]
      change cycleCount (coalesceMulti T u' F' v') + cycleCount H₂ = _
      rw [hcc', ← Iso.cycleCount_eq φ, Fin.sum_univ_castSucc, add_assoc], by
      rw [isLinearKCactus_iff_of_single_cut hVu hVi hEu]
      change IsLinearKCactus k (coalesceMulti T u' F' v') ∧ IsLinearKCactus k H₂ ↔ _
      rw [hlin', ← Iso.isLinearKCactus_iff φ, hall]; tauto⟩

end CoalesceCactusInvariance

/-! ### Section 3: Lemma 4.4(a) Combinatorial Tree-Cactus Decomposition -/

section NonCycleNonPendantDecomposition

variable {V : Type*}

private def liftWalkEdges' {G₁ G₂ : Hypergraph V} :
    ∀ {a b : V} (w : G₁.Walk a b), b ∈ V(G₂) → (∀ e ∈ w.edges, e ∈ E(G₂)) → G₂.Walk a b
  | _, _, .nil _, hb, _ => .nil hb
  | _, _, .cons e _ ha hc hac p, hb, hE => .cons e (hE e List.mem_cons_self) ha hc hac
      (liftWalkEdges' p hb fun f hf ↦ hE f (List.mem_cons_of_mem _ hf))

private lemma liftWalkEdges'_vertices {G₁ G₂ : Hypergraph V} {a b : V} (w : G₁.Walk a b)
    (hb : b ∈ V(G₂)) (hE : ∀ e ∈ w.edges, e ∈ E(G₂)) :
    (liftWalkEdges' w hb hE).vertices = w.vertices := by induction w <;> simp [liftWalkEdges', *]

private lemma liftWalkEdges'_edges {G₁ G₂ : Hypergraph V} {a b : V} (w : G₁.Walk a b)
    (hb : b ∈ V(G₂)) (hE : ∀ e ∈ w.edges, e ∈ E(G₂)) :
    (liftWalkEdges' w hb hE).edges = w.edges := by induction w <;> simp [liftWalkEdges', *]

private lemma reach_left_of_edges {G : Hypergraph V} :
    ∀ {a b : V} (w : G.Walk a b) {f : Set V}, f ∈ w.edges → ∀ z ∈ f, G.VertReachable a z
  | _, _, .nil _, _, hf, _, _ => by simp at hf
  | _, _, .cons e he ha hb _ p, _, hf, z, hzf => (List.mem_cons.mp hf).elim
      (fun hfe ↦ VertReachable.of_mem_edgeSet he ha (hfe ▸ hzf))
      fun hfp ↦ (VertReachable.of_mem_edgeSet he ha hb).trans (reach_left_of_edges p hfp z hzf)

private lemma isConnected_induce_componentOf (G : Hypergraph V) {u : V} (hu : u ∈ V(G)) :
    (G.induce (G.componentOf u)).IsConnected := by
  have hreach_u : ∀ z ∈ V(G.induce (G.componentOf u)),
      (G.induce (G.componentOf u)).VertReachable u z := fun z hz ↦ by
    obtain ⟨p⟩ := vertReachable_iff_exists_walk.mp (mem_componentOf_iff.mp hz.2)
    exact vertReachable_iff_exists_walk.mpr ⟨liftWalkEdges' p hz fun e he ↦
      ⟨p.mem_edgeSet_of_mem_edges he, fun w hwe ↦
        mem_componentOf_iff.mpr (reach_left_of_edges p he w hwe)⟩⟩
  exact ⟨⟨u, hu, G.mem_componentOf_self hu⟩,
    fun _ hx _ hy ↦ (hreach_u _ hx).symm.trans (hreach_u _ hy)⟩

private lemma split_walk_at' {G : Hypergraph V} :
    ∀ {a b x : V} (p : G.Walk a b), x ∈ p.vertices →
      ∃ (p₁ : G.Walk a x) (p₂ : G.Walk x b), p₁.append p₂ = p
  | _, _, _, .nil ha, hx => by
    simp only [Walk.vertices_nil, List.mem_singleton] at hx; subst hx; exact ⟨.nil ha, .nil ha, rfl⟩
  | _, _, x, .cons e he ha hc hac q, hx => by
    rcases List.mem_cons.mp hx with rfl | hxq
    · exact ⟨.nil (G.mem_vertexSet_of_mem_edgeSet he ha), .cons e he ha hc hac q, rfl⟩
    · obtain ⟨q₁, q₂, hq⟩ := split_walk_at' q hxq; exact ⟨.cons e he ha hc hac q₁, q₂, hq ▸ rfl⟩

private lemma isPath_append_left' {G : Hypergraph V} {a b c : V} {p₁ : G.Walk a b}
    {p₂ : G.Walk b c} (hp : (p₁.append p₂).IsPath) : p₁.IsPath := by
  obtain ⟨hvt, hed⟩ := hp
  rw [Walk.vertices_append, ← List.cons_append, ← Walk.vertices_eq_cons_tail] at hvt
  rw [Walk.edges_append] at hed; exact ⟨hvt.of_append_left, hed.of_append_left⟩

private lemma exists_min_return_path' {G : Hypergraph V} {S : Set V} :
    ∀ (n : ℕ) {a b : V} (p : G.Walk a b), p.length ≤ n → p.IsPath → a ∈ S → b ∈ S → a ≠ b →
      ∃ a₁ ∈ S, ∃ b₁ ∈ S, a₁ ≠ b₁ ∧ ∃ q : G.Walk a₁ b₁,
        q.IsPath ∧ ∀ x ∈ q.vertices, x ≠ a₁ → x ≠ b₁ → x ∉ S
  | 0, _, _, p, hn, _, _, _, hab => by
    cases p with | nil _ => exact (hab rfl).elim | cons _ _ _ _ _ _ => simp at hn
  | n + 1, a, b, p, hn, hp, ha, hb, hab => by
    by_cases hint : ∀ x ∈ p.vertices, x ≠ a → x ≠ b → x ∉ S
    · exact ⟨a, ha, b, hb, hab, p, hp, hint⟩
    · push Not at hint; obtain ⟨x, hxp, hxa, hxb, hxS⟩ := hint
      obtain ⟨p₁, p₂, hp_eq⟩ := split_walk_at' p hxp
      have hp₂_len : 1 ≤ p₂.length := by
        cases p₂ with | nil _ => exact (hxb rfl).elim | cons _ _ _ _ _ _ => exact Nat.succ_pos _
      have hsum : p₁.length + p₂.length ≤ n + 1 := by rw [← Walk.length_append, hp_eq]; exact hn
      exact exists_min_return_path' n p₁ (by omega)
        (isPath_append_left' (hp_eq.symm ▸ hp)) ha hxS hxa.symm

private lemma eq_of_connected_empty_edges {G : Hypergraph V} (hconn : G.IsConnected)
    (hemp : E(G) = ∅) {u x : V} (hu : u ∈ V(G)) (hx : x ∈ V(G)) : x = u := by
  obtain ⟨p⟩ := vertReachable_iff_exists_walk.mp (hconn.2 hx hu)
  cases p with | nil _ => rfl | cons _ he _ _ _ _ => exact (hemp ▸ he).elim

private lemma exists_incEdge_of_connected_nonempty {k : ℕ} (hk : 2 ≤ k) {G : Hypergraph V}
    (hG : IsKCactus k G) (hne : E(G).Nonempty) {u : V} (hu : u ∈ V(G)) : ∃ g ∈ E(G), u ∈ g := by
  obtain ⟨f, hf⟩ := hne
  by_cases huf : u ∈ f
  · exact ⟨f, hf, huf⟩
  · obtain ⟨z, hzf, _⟩ := exists_mem_ne_of_two_le_uniform hk hG.isUniform hf u
    obtain ⟨p⟩ := vertReachable_iff_exists_walk.mp
      (hG.isConnected.2 hu (G.mem_vertexSet_of_mem_edgeSet hf hzf))
    cases p with | nil _ => exact (huf hzf).elim | cons g hg hu' _ _ _ => exact ⟨g, hg, hu'⟩

/-- Combinatorial decomposition for Lemma 4.4(a): in a `k`-cactus `H` (`2 ≤ k`), any hyperedge `e`
that belongs neither to a Berge cycle nor to a pendant `k`-tree yields a multi-vertex coalescence
`H ≃ T(w₁, …, wₛ) * (F₁(v₁), …, Fₛ(vₛ))` with `s ≥ 2`, `T` a `k`-tree, `w` injective, each `Fᵢ` a
`k`-cactus containing a cycle, and re-attaching all `Fᵢ` at any single `w i₀` preserves `IsKCactus`,
`size`, `cycleCount`, and linearity. -/
theorem exists_coalesceMulti_of_not_cycle_not_pendant {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hH : IsKCactus k H) {e : Set V} (he : e ∈ E(H)) (hnc : ¬ EdgeInCycle H e)
    (hnp : ¬ EdgeInPendantKTree k H e) :
    ∃ (s : ℕ) (_ : 2 ≤ s) (T : Hypergraph (V ⊕ Fin s)) (w : Fin s → V ⊕ Fin s)
      (F : Fin s → Hypergraph (V ⊕ Fin s)) (v : Fin s → V ⊕ Fin s),
      IsKTree k T ∧ Function.Injective w ∧ (∀ i, w i ∈ V(T)) ∧
        (∀ i, IsKCactus k (F i) ∧ E(F i).Nonempty ∧ 0 < cycleCount (F i) ∧
          v i ∈ V(F i) ∧ Disjoint V(T) V(F i)) ∧
        (Pairwise fun i j ↦ Disjoint V(F i) V(F j)) ∧
        Nonempty (H.Iso (coalesceMulti T w F v)) ∧
        ∀ i₀ : Fin s,
          let H' := coalesceMulti T (fun _ ↦ w i₀) F v
          IsKCactus k H' ∧ H'.size = H.size ∧ cycleCount H' = cycleCount H ∧
            (H.IsLinear → H'.IsLinear) := by
  classical
  let E_cyc : Set (Set V) := {f ∈ E(H) | EdgeInCycle H f}
  let H_ac : Hypergraph V := H.spanningSub (E(H) \ E_cyc)
  have hHac_sub : H_ac.IsSubhypergraph H := H.isSubhypergraph_spanningSub _
  have hHac_edge : E(H_ac) = E(H) \ E_cyc := spanningSub_eq_of_subset Set.sdiff_subset
  have hHac_acyc : H_ac.IsAcyclic := by
    intro u p hp
    cases p with
    | nil _ => simp at hp
    | cons f hf ha hb hab q =>
      have hC : EdgeInCycle H f :=
        ⟨(BergeCycle.ofWalk (.cons f hf ha hb hab q) hp).ofSubhypergraph hHac_sub,
          by rw [BergeCycle.ofSubhypergraph_edgeSet, BergeCycle.edgeSet_ofWalk]; simp⟩
      exact (hHac_edge ▸ hf).2 ⟨hHac_sub.2 hf, hC⟩
  have he_ac : e ∈ E(H_ac) := hHac_edge.symm ▸ ⟨he, fun h ↦ hnc h.2⟩
  obtain ⟨x₀, hx₀e⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hH.isUniform.ncard_eq he]; omega)
  have hx₀V : x₀ ∈ V(H_ac) := H_ac.mem_vertexSet_of_mem_edgeSet he_ac hx₀e
  let T₀ : Hypergraph V := H_ac.induce (H_ac.componentOf x₀)
  have hT₀_sub_ac : T₀.IsSubhypergraph H_ac := H_ac.isSubhypergraph_induce _
  have hT₀_sub : T₀.IsSubhypergraph H := hT₀_sub_ac.trans hHac_sub
  have hT₀_V : V(T₀) = H_ac.componentOf x₀ :=
    Set.inter_eq_self_of_subset_right (H_ac.componentOf_subset_vertexSet x₀)
  have hT₀_E : E(T₀) = {f ∈ E(H_ac) | f ⊆ V(T₀)} := by
    rw [induce_edgeSet, hT₀_V]
  have he_T₀ : e ∈ E(T₀) := by
    rw [hT₀_E, hT₀_V]; exact ⟨he_ac, H_ac.subset_componentOf_of_mem_edgeSet he_ac hx₀e⟩
  have hT₀_k : IsKGraph k T₀ := isKGraph_iff.mpr
    ⟨hH.finite_vertexSet.subset hT₀_sub.1, fun f hf ↦ hH.isUniform f (hT₀_sub.2 hf)⟩
  have hT₀_tree : IsKTree k T₀ := isKTree_iff.mpr
    ⟨hT₀_k, isConnected_induce_componentOf H_ac hx₀V, hT₀_k.hasNonemptyEdges (by omega),
      fun _ _ hp ↦ hHac_acyc _ (hp.ofSubhypergraph hT₀_sub_ac)⟩
  have htouch_cyc : ∀ f ∈ E(H) \ E(T₀), (f ∩ V(T₀)).Nonempty → EdgeInCycle H f := by
    rintro f ⟨hfH, hfT₀⟩ ⟨z, hzf, hzT₀⟩
    by_contra hfnc
    have hfac : f ∈ E(H_ac) := hHac_edge.symm ▸ ⟨hfH, fun h ↦ hfnc h.2⟩
    have hfsub : f ⊆ V(T₀) := fun y hyf ↦ by
      rw [hT₀_V, mem_componentOf_iff] at hzT₀ ⊢
      exact hzT₀.trans (VertReachable.of_mem_edgeSet hfac hzf hyf)
    exact hfT₀ (hT₀_E.symm ▸ ⟨hfac, hfsub⟩)
  let H_rem : Hypergraph V := H.spanningSub (E(H) \ E(T₀))
  have hHrem_sub : H_rem.IsSubhypergraph H := H.isSubhypergraph_spanningSub _
  have hHrem_edge : E(H_rem) = E(H) \ E(T₀) := spanningSub_eq_of_subset Set.sdiff_subset
  have hno_ret : ∀ u ∈ V(T₀), ∀ v ∈ V(T₀), u ≠ v → ¬ H_rem.VertReachable u v := by
    intro u hu v hv huv hreach
    obtain ⟨p₀, hp₀⟩ := vertReachable_iff_exists_isPath.mp hreach
    obtain ⟨a, haT, b, hbT, hab, q, hq, hq_int⟩ :=
      exists_min_return_path' p₀.length p₀ le_rfl hp₀ hu hv huv
    have hconnT := hT₀_tree.isConnected; rw [isConnected_iff_exists_isPath] at hconnT
    obtain ⟨r, hr⟩ := hconnT.2 hbT haT
    have hq_len : 1 ≤ q.length := by
      cases q with | nil _ => exact (hab rfl).elim | cons _ _ _ _ _ _ => exact Nat.succ_pos _
    have hr_len : 1 ≤ r.length := by
      cases r with | nil _ => exact (hab.symm rfl).elim | cons _ _ _ _ _ _ => exact Nat.succ_pos _
    let W : H.Walk a a :=
      (q.ofSubhypergraph hHrem_sub).append (r.ofSubhypergraph hT₀_sub)
    have hW_ed : W.edges.Nodup := by
      simp only [W, Walk.edges_append, Walk.edges_ofSubhypergraph]
      refine List.Nodup.append hq.2 hr.2 fun f hfq hfr ↦ ?_
      exact (hHrem_edge ▸ q.mem_edgeSet_of_mem_edges hfq).2 (r.mem_edgeSet_of_mem_edges hfr)
    have hW_vt : W.vertices.tail.Nodup := by
      simp only [W, Walk.vertices_tail_append, Walk.vertices_ofSubhypergraph]
      have hq_t : q.vertices.tail.Nodup := by
        have h := hq.1; rw [q.vertices_eq_cons_tail, List.nodup_cons] at h; exact h.2
      have hr_t : r.vertices.tail.Nodup := by
        have h := hr.1; rw [r.vertices_eq_cons_tail, List.nodup_cons] at h; exact h.2
      refine List.Nodup.append hq_t hr_t fun x hxq hxr ↦ ?_
      have hxa : x ≠ a := fun h ↦ by
        have hnd := hq.1; rw [q.vertices_eq_cons_tail, List.nodup_cons] at hnd
        exact hnd.1 (h ▸ hxq)
      have hxb : x ≠ b := fun h ↦ by
        have hnd := hr.1; rw [r.vertices_eq_cons_tail, List.nodup_cons] at hnd
        exact hnd.1 (h ▸ hxr)
      exact hq_int x (List.mem_of_mem_tail hxq) hxa hxb
        (r.mem_vertexSet_of_mem_vertices (List.mem_of_mem_tail hxr))
    have hW_cyc : W.IsCycle := Walk.isCycle_iff.mpr
      ⟨by simp only [W, Walk.length_append, Walk.length_ofSubhypergraph]; omega, hW_vt, hW_ed⟩
    cases r with
    | nil _ => simp at hr_len
    | cons f hf _ _ _ _ =>
      have hf_cyc : EdgeInCycle H f := ⟨BergeCycle.ofWalk W hW_cyc, by
        rw [BergeCycle.edgeSet_ofWalk, Set.mem_ofPred_eq]; simp [W, Walk.edges_ofSubhypergraph]⟩
      exact (hHac_edge ▸ hT₀_sub_ac.2 hf).2 ⟨hT₀_sub.2 hf, hf_cyc⟩
  let B : V → Hypergraph V := fun u ↦ H_rem.induce (H_rem.componentOf u)
  have hB_V : ∀ u, V(B u) = H_rem.componentOf u := fun u ↦
    Set.inter_eq_self_of_subset_right (H_rem.componentOf_subset_vertexSet u)
  have hB_E : ∀ u, E(B u) = {f ∈ E(H) \ E(T₀) | f ⊆ V(B u)} := fun u ↦ by
    simp only [B, induce_edgeSet, hHrem_edge, hB_V]
  have hB_sub : ∀ u, (B u).IsSubhypergraph H := fun u ↦
    (H_rem.isSubhypergraph_induce _).trans hHrem_sub
  have hB_mem : ∀ {u}, u ∈ V(T₀) → u ∈ V(B u) := fun hu ↦ by
    rw [hB_V]; exact H_rem.mem_componentOf_self (hT₀_sub.1 hu)
  have hB_inter : ∀ {u}, u ∈ V(T₀) → V(T₀) ∩ V(B u) = {u} := fun {u} hu ↦ by
    ext x; simp only [Set.mem_inter_iff, hB_V, mem_componentOf_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxT, hux⟩ ↦ by_contra fun hxu ↦ hno_ret u hu x hxT (Ne.symm hxu) hux, ?_⟩
    rintro rfl; exact ⟨hu, VertReachable.refl (hT₀_sub.1 hu)⟩
  have hB_disj : ∀ {u v}, u ∈ V(T₀) → v ∈ V(T₀) → u ≠ v → Disjoint V(B u) V(B v) :=
    fun {u v} hu hv huv ↦ by
      rw [hB_V, hB_V]
      exact (H_rem.disjoint_or_eq_componentOf u v).resolve_right fun heq ↦
        hno_ret u hu v hv huv ((H_rem.componentOf_eq_componentOf_iff (hT₀_sub.1 hu)).mp heq)
  have hB_cact : ∀ {u}, u ∈ V(T₀) → IsKCactus k (B u) := fun {u} hu ↦ by
    refine ⟨hH.finite_vertexSet.subset (hB_sub u).1, fun f hf ↦ hH.isUniform f ((hB_sub u).2 hf),
      isConnected_induce_componentOf H_rem (hT₀_sub.1 hu), fun C₁ C₂ hne ↦ by
        simpa using hH.ncard_inter_vertexSet_le_one
          (fun h ↦ hne (BergeCycle.ofSubhypergraph_injective (hB_sub u) h))⟩
  have hB_biUnion_V : (⋃ u ∈ V(T₀), V(B u)) = V(H) := by
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun u _ ↦ (hB_sub u).1) ?_
    have hwalk : ∀ {x y : V}, H.Walk x y → y ∈ (⋃ u ∈ V(T₀), V(B u)) →
        x ∈ (⋃ u ∈ V(T₀), V(B u)) := by
      intro x y p hy; induction p with
      | nil _ => exact hy
      | @cons a b _ f hf ha hb _ q ih =>
        obtain ⟨u, huT, hbu⟩ := Set.mem_iUnion₂.mp (ih hy)
        by_cases hfT : f ∈ E(T₀)
        · exact Set.mem_iUnion₂.mpr ⟨a, T₀.mem_vertexSet_of_mem_edgeSet hfT ha,
            hB_mem (T₀.mem_vertexSet_of_mem_edgeSet hfT ha)⟩
        · refine Set.mem_iUnion₂.mpr ⟨u, huT, ?_⟩
          rw [hB_V, mem_componentOf_iff] at hbu ⊢
          exact hbu.trans (VertReachable.of_mem_edgeSet (hHrem_edge.symm ▸ ⟨hf, hfT⟩) hb ha)
    intro x hx
    have hx₀T : x₀ ∈ V(T₀) := T₀.mem_vertexSet_of_mem_edgeSet he_T₀ hx₀e
    obtain ⟨p⟩ := vertReachable_iff_exists_walk.mp (hH.isConnected.2 hx (hT₀_sub.1 hx₀T))
    exact hwalk p (Set.mem_iUnion₂.mpr ⟨x₀, hx₀T, hB_mem hx₀T⟩)
  have hB_edges : ∀ f ∈ E(H) \ E(T₀), ∃ u ∈ V(T₀), f ∈ E(B u) := by
    rintro f ⟨hfH, hfT₀⟩
    obtain ⟨z, hzf⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hH.isUniform.ncard_eq hfH]; omega)
    obtain ⟨u, huT, hzu⟩ :=
      Set.mem_iUnion₂.mp (hB_biUnion_V.symm ▸ H.mem_vertexSet_of_mem_edgeSet hfH hzf)
    refine ⟨u, huT, ?_⟩; rw [hB_E]; refine ⟨⟨hfH, hfT₀⟩, fun y hyf ↦ ?_⟩
    rw [hB_V, mem_componentOf_iff] at hzu ⊢
    exact hzu.trans (VertReachable.of_mem_edgeSet (hHrem_edge.symm ▸ ⟨hfH, hfT₀⟩) hzf hyf)
  have hB_cyc_pos : ∀ {u}, u ∈ V(T₀) → E(B u).Nonempty → 0 < cycleCount (B u) := by
    intro u hu hne
    obtain ⟨g, hgB, hug⟩ := exists_incEdge_of_connected_nonempty hk (hB_cact hu) hne (hB_mem hu)
    obtain ⟨C, hgC⟩ := htouch_cyc g (hB_E u ▸ hgB).1 ⟨u, hug, hu⟩
    have hCE_rem : C.edgeSet ⊆ E(H_rem) := fun f hfC ↦ hHrem_edge.symm.subset
      ⟨C.edgeSet_subset hfC, fun hfT₀ ↦
        (hHac_edge ▸ hT₀_sub_ac.2 hfT₀).2 ⟨C.edgeSet_subset hfC, C, hfC⟩⟩
    have hCsub_rem : C.toHypergraph.IsSubhypergraph H_rem :=
      ⟨by rw [BergeCycle.toHypergraph_vertexSet, spanningSub_vertexSet]; exact C.vertexSet_subset,
        by rwa [BergeCycle.toHypergraph_edgeSet]⟩
    have huC : u ∈ V(C.toHypergraph) := by
      rw [BergeCycle.toHypergraph_vertexSet, BergeCycle.mem_vertexSet_iff]; exact ⟨g, hgC, hug⟩
    have hCV_B : C.vertexSet ⊆ V(B u) := fun y hyC ↦ by
      rw [hB_V, mem_componentOf_iff]
      have hyV : y ∈ V(C.toHypergraph) := by rwa [BergeCycle.toHypergraph_vertexSet]
      exact (C.isConnected_toHypergraph.2 huC hyV).of_isSubhypergraph hCsub_rem
    have hCE_B : C.edgeSet ⊆ E(B u) := fun f hfC ↦ by
      rw [hB_E]; exact ⟨hHrem_edge ▸ hCE_rem hfC, fun y hyf ↦ hCV_B (Set.mem_sUnion_of_mem hyf hfC)⟩
    rcases C.exists_eq_ofWalk with ⟨a, p, hp, hCeq⟩
    have haB : a ∈ V(B u) := hCV_B (C.traceVerts_subset_vertexSet
      (by rw [hCeq, BergeCycle.traceVerts_ofWalk]; exact p.start_mem_vertices))
    let pB := liftWalkEdges' (G₂ := B u) p haB fun f hf ↦
      hCE_B (by rw [hCeq, BergeCycle.edgeSet_ofWalk]; exact hf)
    have hpB : pB.IsCycle := by
      rw [Walk.isCycle_iff, ← pB.length_edges, liftWalkEdges'_edges, liftWalkEdges'_vertices,
        p.length_edges, ← Walk.isCycle_iff]; exact hp
    exact (cycleCount_pos_iff_nonempty (hB_cact hu).finite_vertexSet).mpr ⟨.ofWalk pB hpB⟩
  let W_att : Set V := {u ∈ V(T₀) | E(B u).Nonempty}
  have hW_fin : W_att.Finite := (hH.finite_vertexSet.subset hT₀_sub.1).subset fun _ h ↦ h.1
  let s := W_att.ncard
  have hs_ge2 : 2 ≤ s := by
    by_contra hlt; push Not at hlt
    have hle1 : s ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hs0 | hs1
    · have hWe : W_att = ∅ := (Set.ncard_eq_zero hW_fin).mp hs0
      have hPT : IsPendantKTree k H T₀ x₀ := isPendantKTree_iff_complement.mpr
        ⟨isKGraph_of_isKCactus hH, hT₀_tree, hT₀_sub, T₀.mem_vertexSet_of_mem_edgeSet he_T₀ hx₀e,
          fun f hf ↦ by
            obtain ⟨u, huT, hfB⟩ := hB_edges f hf
            exact (Set.eq_empty_iff_forall_notMem.mp hWe u ⟨huT, f, hfB⟩).elim⟩
      exact hnp ⟨T₀, x₀, hPT, he_T₀⟩
    · obtain ⟨v₀, hv₀_eq⟩ := Set.ncard_eq_one.mp hs1
      have hv₀_mem : v₀ ∈ W_att := hv₀_eq.symm ▸ Set.mem_singleton v₀
      have hPT : IsPendantKTree k H T₀ v₀ := isPendantKTree_iff_complement.mpr
        ⟨isKGraph_of_isKCactus hH, hT₀_tree, hT₀_sub, hv₀_mem.1, fun f hf x ⟨hxf, hxT⟩ ↦ by
          obtain ⟨u, huT, hfB⟩ := hB_edges f hf
          have huv : u = v₀ := Set.mem_singleton_iff.mp (hv₀_eq ▸ (⟨huT, f, hfB⟩ : u ∈ W_att))
          subst huv
          exact hB_inter huT ▸ ⟨hxT, (hB_E u ▸ hfB).2 hxf⟩⟩
      exact hnp ⟨T₀, v₀, hPT, he_T₀⟩
  obtain ⟨eW⟩ := equivFin_of_ncard hW_fin (rfl : W_att.ncard = s)
  let w₀ : Fin s → V := fun i ↦ (eW.symm i).1
  have hw₀_att : ∀ i, w₀ i ∈ W_att := fun i ↦ (eW.symm i).2
  have hw₀_inj : Function.Injective w₀ := fun i j hij ↦
    eW.symm.injective (Subtype.ext hij)
  let T : Hypergraph (V ⊕ Fin s) := T₀.image Sum.inl
  let w : Fin s → V ⊕ Fin s := fun i ↦ Sum.inl (w₀ i)
  let F : Fin s → Hypergraph (V ⊕ Fin s) := fun i ↦ (B (w₀ i)).image (liftRoot (w₀ i) i)
  let v : Fin s → V ⊕ Fin s := fun i ↦ Sum.inr i
  let φT : T₀.Iso T := isoImageOfInjOn T₀ Sum.inl Sum.inl_injective.injOn
  let φF : ∀ i, (B (w₀ i)).Iso (F i) := fun i ↦
    isoImageOfInjOn (B (w₀ i)) (liftRoot (w₀ i) i) (liftRoot_injective (w₀ i) i).injOn
  have hT_tree : IsKTree k T := (Iso.isKTree_iff φT).mp hT₀_tree
  have hw_inj : Function.Injective w := Sum.inl_injective.comp hw₀_inj
  have hw_mem : ∀ i, w i ∈ V(T) := fun i ↦ ⟨w₀ i, (hw₀_att i).1, rfl⟩
  have hv_mem : ∀ i, v i ∈ V(F i) := fun i ↦
    ⟨w₀ i, hB_mem (hw₀_att i).1, by simp [liftRoot, v]⟩
  have hdTF : ∀ i, Disjoint V(T) V(F i) := fun i ↦ Set.disjoint_left.mpr fun _ ⟨x, hxT, h1⟩
      ⟨y, hyB, h2⟩ ↦ by
    obtain ⟨hyw, rfl⟩ := liftRoot_eq_inl_iff.mp (h2.trans h1.symm)
    exact hyw (Set.mem_singleton_iff.mp (hB_inter (hw₀_att i).1 ▸ ⟨hxT, hyB⟩))
  have hdFF : Pairwise fun i j ↦ Disjoint V(F i) V(F j) := fun i j hij ↦
    Set.disjoint_left.mpr fun _ ⟨x, hxB, h1⟩ ⟨y, hyB, h2⟩ ↦
      (liftRoot_eq_iff.mp (h1.trans h2.symm)).elim (fun ⟨_, _, h⟩ ↦ hij h)
        fun ⟨_, _, hxy⟩ ↦ Set.disjoint_left.mp
          (hB_disj (hw₀_att i).1 (hw₀_att j).1 (fun h ↦ hij (hw₀_inj h))) hxB (hxy ▸ hyB)
  have hFi_img : ∀ i, (F i).image (coalesceMap (w i) (v i)) = (B (w₀ i)).image Sum.inl := fun i ↦
    image_image_eq_of_comp (B (w₀ i)) (coalesceMap_liftRoot (w₀ i) i)
  have hcoal_eq : coalesceMulti T w F v = H.image Sum.inl := by
    ext z
    · simp only [coalesceMulti_vertexSet, image_vertexSet, Set.mem_union, Set.mem_iUnion,
        show ∀ i, coalesceMap (w i) (v i) '' V(F i) = Sum.inl '' V(B (w₀ i)) from
          fun i ↦ congrArg Hypergraph.vertexSet (hFi_img i), T, Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro (⟨x, hxT, rfl⟩ | ⟨i, x, hxB, rfl⟩)
        exacts [⟨x, hT₀_sub.1 hxT, rfl⟩, ⟨x, (hB_sub (w₀ i)).1 hxB, rfl⟩]
      · rintro ⟨x, hxH, rfl⟩
        obtain ⟨u, huT, hxu⟩ := Set.mem_iUnion₂.mp (hB_biUnion_V.symm ▸ hxH)
        by_cases huW : u ∈ W_att
        · exact Or.inr ⟨eW ⟨u, huW⟩, x, by simpa [w₀] using hxu, rfl⟩
        · have hemp : E(B u) = ∅ := Set.not_nonempty_iff_eq_empty.mp fun h ↦ huW ⟨huT, h⟩
          exact Or.inl ⟨x, (eq_of_connected_empty_edges (hB_cact huT).isConnected hemp
            (hB_mem huT) hxu) ▸ huT, rfl⟩
    · simp only [coalesceMulti_edgeSet, image_edgeSet, Set.mem_union, Set.mem_iUnion,
        show ∀ i, Set.image (coalesceMap (w i) (v i)) '' E(F i) =
            Set.image Sum.inl '' E(B (w₀ i)) from
          fun i ↦ congrArg Hypergraph.edgeSet (hFi_img i), T, Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro (⟨f, hfT, rfl⟩ | ⟨i, f, hfB, rfl⟩)
        exacts [⟨f, hT₀_sub.2 hfT, rfl⟩, ⟨f, (hB_sub (w₀ i)).2 hfB, rfl⟩]
      · rintro ⟨f, hfH, rfl⟩
        by_cases hfT : f ∈ E(T₀)
        · exact Or.inl ⟨f, hfT, rfl⟩
        · obtain ⟨u, huT, hfB⟩ := hB_edges f ⟨hfH, hfT⟩
          exact Or.inr ⟨eW ⟨u, huT, f, hfB⟩, f, by simpa [w₀] using hfB, rfl⟩
  let φH : H.Iso (coalesceMulti T w F v) :=
    hcoal_eq.symm ▸ isoImageOfInjOn H Sum.inl Sum.inl_injective.injOn
  have hF_prop : ∀ i, IsKCactus k (F i) ∧ E(F i).Nonempty ∧ 0 < cycleCount (F i) ∧
      v i ∈ V(F i) ∧ Disjoint V(T) V(F i) := fun i ↦
    ⟨(Iso.isKCactus_iff (φF i)).mp (hB_cact (hw₀_att i).1),
      let ⟨f, hf⟩ := (hw₀_att i).2; ⟨liftRoot (w₀ i) i '' f, f, hf, rfl⟩,
      by rw [← Iso.cycleCount_eq (φF i)]; exact hB_cyc_pos (hw₀_att i).1 (hw₀_att i).2,
      hv_mem i, hdTF i⟩
  obtain ⟨_, hcc_orig, hlin_orig⟩ := coalesceMulti_isKCactus_and_cycleCount
    (isKCactus_of_isKTree hT_tree) (fun i ↦ (hF_prop i).1) hw_mem hv_mem hdTF hdFF
  have hsize_orig : (coalesceMulti T w F v).size = T.size + ∑ i : Fin s, (F i).size :=
    coalesceMulti_size hk hT_tree.isKGraph (fun i ↦ isKGraph_of_isKCactus (hF_prop i).1)
      hw_mem hdTF hdFF
  refine ⟨s, hs_ge2, T, w, F, v, hT_tree, hw_inj, hw_mem, hF_prop, hdFF, ⟨φH⟩, fun i₀ ↦ ?_⟩
  obtain ⟨hC', hcc', hlin'⟩ := coalesceMulti_isKCactus_and_cycleCount
    (isKCactus_of_isKTree hT_tree) (fun i ↦ (hF_prop i).1)
    (fun _ ↦ hw_mem i₀) hv_mem hdTF hdFF
  have hsize' : (coalesceMulti T (fun _ ↦ w i₀) F v).size = T.size + ∑ i : Fin s, (F i).size :=
    coalesceMulti_size hk hT_tree.isKGraph (fun i ↦ isKGraph_of_isKCactus (hF_prop i).1)
      (fun _ ↦ hw_mem i₀) hdTF hdFF
  exact ⟨hC', by rw [hsize', ← hsize_orig, ← φH.size_eq],
    by rw [hcc', ← hcc_orig, ← Iso.cycleCount_eq φH],
    fun hlinH ↦ (hlin'.mpr (hlin_orig.mp ((Iso.isLinearKCactus_iff φH).mp ⟨hH, hlinH⟩))).isLinear⟩

end NonCycleNonPendantDecomposition

/-! ### Section 4: Lemma 4.4(b) Combinatorial Degree-One Cycle-Vertex Decomposition -/

section CycleDegreeOneDecomposition

variable {V : Type*}

/-- Combinatorial decomposition for Lemma 4.4(b): if a vertex `v ∈ C.vertexSet` of a cycle `C` in a
`k`-cactus `H` (`2 ≤ k`) satisfies `C.toHypergraph.degree v = 1` and `1 < H.degree v`, then `H`
decomposes on `V ⊕ Unit` as `H ≃ coalesce H₁ u_v H₂ root₂` where `u_v'` is adjacent to `u_v` in
`H₁` with `1 < H₁.degree u_v'`, `H₁.degree u_v = 1`, `E(H₂).Nonempty`, and re-attaching `H₂` at
`u_v'` preserves `IsKCactus`, `size`, `cycleCount`, and linearity. -/
theorem exists_coalesce_of_cycle_deg_one {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hH : IsKCactus k H) {C : BergeCycle H} {v : V} (hv : v ∈ C.vertexSet)
    (hdegC : C.toHypergraph.degree v = 1) (hdegH : 1 < H.degree v) :
    ∃ (H₁ H₂ : Hypergraph (V ⊕ Unit)) (u_v u_v' root₂ : V ⊕ Unit),
      Disjoint V(H₁) V(H₂) ∧ IsKCactus k H₁ ∧ IsKCactus k H₂ ∧ E(H₂).Nonempty ∧
        u_v ∈ V(H₁) ∧ u_v' ∈ V(H₁) ∧ root₂ ∈ V(H₂) ∧
        u_v' ≠ u_v ∧ H₁.Adj u_v' u_v ∧ 1 < H₁.degree u_v' ∧ H₁.degree u_v = 1 ∧
        Nonempty (H.Iso (coalesce H₁ u_v H₂ root₂)) ∧
        let H' := coalesce H₁ u_v' H₂ root₂
        IsKCactus k H' ∧ H'.size = H.size ∧ cycleCount H' = cycleCount H ∧
          (H.IsLinear → H'.IsLinear) := by
  classical
  have hv_not_tr : v ∉ C.traceVerts := fun htr ↦ by
    have := hH.degree_toHypergraph_eq_two htr; omega
  let B₂ : Hypergraph V := branchAt H C v
  have hB₂_sub : B₂.IsSubhypergraph H := branchAt_isSubhypergraph H C v
  have hv_B₂ : v ∈ V(B₂) := mem_branchAt_vertexSet_self hv
  have hcut_edge : ∀ e ∈ E(H) \ E(B₂), e ∩ V(B₂) ⊆ {v} := by
    rintro e ⟨heH, heB₂⟩ x ⟨hxe, hxB₂⟩
    rcases (hH.edgeSet_eq_cycle_union_biUnion_branchAt C ▸ heH) with heC | heU
    · exact hH.cycle_inter_branchAt_vertexSet hv ▸ ⟨Set.mem_sUnion_of_mem hxe heC, hxB₂⟩
    · obtain ⟨u, huC, heBu⟩ := Set.mem_iUnion₂.mp heU
      by_cases huv : u = v
      · subst huv; exact (heB₂ heBu).elim
      · exact (Set.disjoint_left.mp (hH.disjoint_branchAt_vertexSet huC hv huv)
          ((branchAt H C u).mem_vertexSet_of_mem_edgeSet heBu hxe) hxB₂).elim
  let B₁ : Hypergraph V := cutComplement H B₂ v hcut_edge
  obtain ⟨hVu, hVi, hEu, _⟩ := cutComplement_spec hB₂_sub hv_B₂ hcut_edge
  obtain ⟨hB₁, hB₂⟩ := (isKCactus_iff_of_single_cut hVu hVi hEu).mp hH
  have hv_B₁ : v ∈ V(B₁) := (hVi.symm ▸ Set.mem_singleton v : v ∈ V(B₁) ∩ V(B₂)).1
  have hCsub_B₁ : C.toHypergraph.IsSubhypergraph B₁ :=
    ⟨fun x hxC ↦ ⟨C.vertexSet_subset (C.toHypergraph_vertexSet ▸ hxC), fun ⟨hx₂, hxv⟩ ↦
        hxv (hH.cycle_inter_branchAt_vertexSet hv ▸ ⟨C.toHypergraph_vertexSet ▸ hxC, hx₂⟩)⟩,
      fun e heC ↦ ⟨C.edgeSet_subset (C.toHypergraph_edgeSet ▸ heC),
        Set.disjoint_left.mp (disjoint_cycle_branchAt_edgeSet H C v)
          (C.toHypergraph_edgeSet ▸ heC)⟩⟩
  have hinc_B₁_v : B₁.incEdges v = C.toHypergraph.incEdges v := by
    ext e; simp only [mem_incEdges_iff, B₁, cutComplement, Set.mem_sdiff]
    refine ⟨fun ⟨⟨heH, heB₂⟩, hve⟩ ↦ ?_, fun ⟨heC, hve⟩ ↦ ⟨hCsub_B₁.2 heC, hve⟩⟩
    have hmem : e ∈ C.toHypergraph.incEdges v ∪ B₂.incEdges v :=
      hH.incEdges_eq_cycle_union_branchAt hv ▸ (⟨heH, hve⟩ : e ∈ H.incEdges v)
    exact hmem.resolve_right fun h ↦ heB₂ h.1
  have hdeg_B₁_v : B₁.degree v = 1 := by rw [degree_def, hinc_B₁_v, ← degree_def, hdegC]
  have hB₂_ne : E(B₂).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hinc_eq : H.incEdges v = C.toHypergraph.incEdges v := by
      rw [hH.incEdges_eq_cycle_union_branchAt hv,
        show B₂.incEdges v = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun e he ↦
          (hemp ▸ he.1).elim, Set.union_empty]
    have hdeg_eq : H.degree v = 1 := by rw [degree_def, hinc_eq, ← degree_def, hdegC]
    omega
  obtain ⟨e₀, he₀C, hve₀⟩ := BergeCycle.mem_vertexSet_iff.mp hv
  obtain ⟨v', hv'e₀_inc⟩ := BergeCycle.mem_edgeSet_iff.mp he₀C
  obtain ⟨hv'e₀, hv'_tr, _⟩ := C.mem_of_mem_inc hv'e₀_inc
  have hv'_ne : v' ≠ v := fun h ↦ hv_not_tr (h ▸ hv'_tr)
  have he₀_B₁ : e₀ ∈ E(B₁) := hCsub_B₁.2 (C.toHypergraph_edgeSet.symm ▸ he₀C)
  have hv'_B₁ : v' ∈ V(B₁) := B₁.mem_vertexSet_of_mem_edgeSet he₀_B₁ hv'e₀
  have hdeg_B₁_v' : 1 < B₁.degree v' := by
    have hle := Set.ncard_le_ncard (fun f ⟨hfC, hv'f⟩ ↦ ⟨hCsub_B₁.2 hfC, hv'f⟩ :
      C.toHypergraph.incEdges v' ⊆ B₁.incEdges v')
      ((B₁.finite_edgeSet_of_finite_vertexSet hB₁.finite_vertexSet).subset fun _ h ↦ h.1)
    rw [← degree_def, ← degree_def, hH.degree_toHypergraph_eq_two hv'_tr] at hle; omega
  let H₁ : Hypergraph (V ⊕ Unit) := B₁.image Sum.inl
  let u_v : V ⊕ Unit := Sum.inl v
  let u_v' : V ⊕ Unit := Sum.inl v'
  let H₂ : Hypergraph (V ⊕ Unit) := B₂.image (liftRoot v ())
  let root₂ : V ⊕ Unit := Sum.inr ()
  let φ₁ : B₁.Iso H₁ := isoImageOfInjOn B₁ Sum.inl Sum.inl_injective.injOn
  let φ₂ : B₂.Iso H₂ := isoImageOfInjOn B₂ (liftRoot v ()) (liftRoot_injective v ()).injOn
  have hH₁ : IsKCactus k H₁ := (Iso.isKCactus_iff φ₁).mp hB₁
  have hH₂ : IsKCactus k H₂ := (Iso.isKCactus_iff φ₂).mp hB₂
  have hu_v : u_v ∈ V(H₁) := ⟨v, hv_B₁, rfl⟩
  have hu_v' : u_v' ∈ V(H₁) := ⟨v', hv'_B₁, rfl⟩
  have hroot₂ : root₂ ∈ V(H₂) := ⟨v, hv_B₂, by simp [liftRoot, root₂]⟩
  have hd12 : Disjoint V(H₁) V(H₂) := Set.disjoint_left.mpr fun _ ⟨x, hx₁, h1⟩ ⟨y, hy₂, h2⟩ ↦ by
    obtain ⟨hyv, rfl⟩ := liftRoot_eq_inl_iff.mp (h2.trans h1.symm)
    exact hyv (Set.mem_singleton_iff.mp (hVi ▸ ⟨hx₁, hy₂⟩))
  have hH₂_img : H₂.image (coalesceMap u_v root₂) = B₂.image Sum.inl :=
    image_image_eq_of_comp B₂ (coalesceMap_liftRoot v ())
  have hcoal_eq : coalesce H₁ u_v H₂ root₂ = H.image Sum.inl := by
    ext z
    · rw [coalesce_vertexSet, show coalesceMap u_v root₂ '' V(H₂) = Sum.inl '' V(B₂) from
        congrArg Hypergraph.vertexSet hH₂_img]
      simp only [H₁, B₁, image_vertexSet, hVu, Set.image_union]
    · rw [coalesce_edgeSet, show Set.image (coalesceMap u_v root₂) '' E(H₂) =
        Set.image Sum.inl '' E(B₂) from congrArg Hypergraph.edgeSet hH₂_img]
      simp only [H₁, B₁, image_edgeSet, hEu, Set.image_union]
  let φH : H.Iso (coalesce H₁ u_v H₂ root₂) :=
    hcoal_eq.symm ▸ isoImageOfInjOn H Sum.inl Sum.inl_injective.injOn
  obtain ⟨_, hcc_orig, hlin_orig⟩ :=
    coalesce_isKCactus_and_cycleCount hH₁ hH₂ hu_v hroot₂ hd12
  obtain ⟨hC', hcc', hlin'⟩ :=
    coalesce_isKCactus_and_cycleCount hH₁ hH₂ hu_v' hroot₂ hd12
  have hsize_orig : (coalesce H₁ u_v H₂ root₂).size = H₁.size + H₂.size :=
    coalesce_size hk (isKGraph_of_isKCactus hH₁) (isKGraph_of_isKCactus hH₂) hu_v root₂ hd12
  have hsize' : (coalesce H₁ u_v' H₂ root₂).size = H₁.size + H₂.size :=
    coalesce_size hk (isKGraph_of_isKCactus hH₁) (isKGraph_of_isKCactus hH₂) hu_v' root₂ hd12
  refine ⟨H₁, H₂, u_v, u_v', root₂, hd12, hH₁, hH₂,
    let ⟨f, hf⟩ := hB₂_ne; ⟨liftRoot v () '' f, f, hf, rfl⟩,
    hu_v, hu_v', hroot₂, fun h ↦ hv'_ne (Sum.inl.inj h),
    ⟨Sum.inl '' e₀, ⟨e₀, he₀_B₁, rfl⟩, ⟨v', hv'e₀, rfl⟩, ⟨v, hve₀, rfl⟩⟩,
    by change 1 < H₁.degree (φ₁.apply ⟨v', hv'_B₁⟩); rw [Iso.degree_eq φ₁]; exact hdeg_B₁_v',
    by change H₁.degree (φ₁.apply ⟨v, hv_B₁⟩) = 1; rw [Iso.degree_eq φ₁, hdeg_B₁_v],
    ⟨φH⟩, hC', by rw [hsize', ← hsize_orig, ← φH.size_eq],
    by rw [hcc', ← hcc_orig, ← Iso.cycleCount_eq φH],
    fun hlinH ↦ (hlin'.mpr (hlin_orig.mp ((Iso.isLinearKCactus_iff φH).mp ⟨hH, hlinH⟩))).isLinear⟩

end CycleDegreeOneDecomposition

/-! ### Section 5: Remark 4.7 (Shifting a Linear `3`-Cycle) -/

section RemarkLinearThreeCycle

variable {V : Type*}

/-- Remark 4.7 (`3 ≤ k`): for a linear `k`-graph `H` whose edge set is a `3`-cycle
`(v₀, e₁, v₁, e₂, v₂, e₃, v₀)`, the `(v₁, v₀)`-shifted hypergraph `shiftHypergraph H v₁ v₀` is
not linear. -/
theorem not_isLinear_shiftHypergraph_linearThreeCycle {k : ℕ} (hk : 3 ≤ k) {H : Hypergraph V}
    (hH : IsKGraph k H) (hlin : H.IsLinear) {v₀ v₁ v₂ : V} {e₁ e₂ e₃ : Set V}
    (hE : E(H) = {e₁, e₂, e₃}) (hv01 : v₀ ≠ v₁) (hv12 : v₁ ≠ v₂) (hv20 : v₂ ≠ v₀)
    (he23 : e₂ ≠ e₃) (he31 : e₃ ≠ e₁)
    (hv0e1 : v₀ ∈ e₁) (hv1e1 : v₁ ∈ e₁) (hv1e2 : v₁ ∈ e₂) (hv2e2 : v₂ ∈ e₂)
    (hv2e3 : v₂ ∈ e₃) (hv0e3 : v₀ ∈ e₃) :
    ¬ (shiftHypergraph H v₁ v₀).IsLinear := by
  classical
  have he₁ : e₁ ∈ E(H) := hE.symm ▸ Set.mem_insert _ _
  have he₂ : e₂ ∈ E(H) := hE.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have he₃ : e₃ ∈ E(H) := hE.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  have hv₁_not_e₃ : v₁ ∉ e₃ := fun h ↦
    hv01.symm (hlin.inter_subsingleton he₁ he₃ he31.symm ⟨hv1e1, h⟩ ⟨hv0e1, hv0e3⟩)
  have hv₀_not_e₂ : v₀ ∉ e₂ := fun h ↦
    hv20 (hlin.inter_subsingleton he₂ he₃ he23 ⟨hv2e2, hv2e3⟩ ⟨h, hv0e3⟩)
  have hfin3 : e₃.Finite := hH.isUniform.finite_of_mem he₃
  have hdiff_pos : 0 < (e₃ \ {v₀, v₂}).ncard := by
    have hadd := Set.ncard_sdiff_add_ncard_of_subset
      (Set.insert_subset hv0e3 (Set.singleton_subset_iff.mpr hv2e3)) hfin3
    rw [Set.ncard_pair hv20.symm, hH.isUniform.ncard_eq he₃] at hadd; omega
  obtain ⟨z, hze₃, hz_not⟩ := (Set.ncard_pos hfin3.sdiff).mp hdiff_pos
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz_not
  have hz_not_e₁ : z ∉ e₁ := fun h ↦
    hz_not.1 (hlin.inter_subsingleton he₁ he₃ he31.symm ⟨h, hze₃⟩ ⟨hv0e1, hv0e3⟩)
  have hz_not_e₂ : z ∉ e₂ := fun h ↦
    hz_not.2 (hlin.inter_subsingleton he₂ he₃ he23 ⟨h, hze₃⟩ ⟨hv2e2, hv2e3⟩)
  let e₃' : Set V := (e₃ \ {v₀}) ∪ {v₁}
  have hze₃' : z ∈ e₃' := Or.inl ⟨hze₃, hz_not.1⟩
  have he₃'_not_H : e₃' ∉ E(H) := by
    rw [hE]; rintro (h | h | h)
    exacts [hz_not_e₁ (h ▸ hze₃'), hz_not_e₂ (h ▸ hze₃'), hv₁_not_e₃ (h ▸ Or.inr rfl)]
  have he₂_sh : e₂ ∈ E(shiftHypergraph H v₁ v₀) :=
    mem_shiftHypergraph_edgeSet.mpr ⟨e₂, he₂, shiftEdge_of_notMem_right hv₀_not_e₂⟩
  have he₃'_sh : e₃' ∈ E(shiftHypergraph H v₁ v₀) := mem_shiftHypergraph_edgeSet.mpr ⟨e₃, he₃, by
    rw [shiftEdge_def]
    exact ite_eq_left_iff.mpr fun hnot ↦
      (hnot ⟨H.mem_vertexSet_of_mem_edgeSet he₁ hv1e1, hv0e3, hv₁_not_e₃, he₃'_not_H⟩).elim⟩
  intro hlin_sh
  exact hv12 (hlin_sh.inter_subsingleton he₂_sh he₃'_sh (fun h ↦ hz_not_e₂ (h ▸ hze₃'))
    ⟨hv1e2, Or.inr rfl⟩ ⟨hv2e2, Or.inl ⟨hv2e3, hv20⟩⟩)

/-- Remark 4.7 (`k = 2`): for a `2`-graph `H` whose edge set is a `3`-cycle
`(v₀, e₁, v₁, e₂, v₂, e₃, v₀)`, the `(v₁, v₀)`-shifted graph `shiftHypergraph H v₁ v₀` equals `H`
itself (and hence remains a linear `3`-cycle). -/
theorem shiftHypergraph_linearThreeCycle_of_two {H : Hypergraph V} (hH : IsKGraph 2 H)
    {v₀ v₁ v₂ : V} {e₁ e₂ e₃ : Set V} (hE : E(H) = {e₁, e₂, e₃})
    (hv01 : v₀ ≠ v₁) (hv12 : v₁ ≠ v₂) (hv20 : v₂ ≠ v₀)
    (hv1e1 : v₁ ∈ e₁) (hv1e2 : v₁ ∈ e₂) (hv2e2 : v₂ ∈ e₂)
    (hv2e3 : v₂ ∈ e₃) (hv0e3 : v₀ ∈ e₃) :
    shiftHypergraph H v₁ v₀ = H := by
  classical
  have he₂ : e₂ ∈ E(H) := hE.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have he₃ : e₃ ∈ E(H) := hE.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  have he₂_eq : e₂ = {v₁, v₂} := eq_pair_of_isUniform_two hH.isUniform he₂ hv1e2 hv2e2 hv12
  have he₃_eq : e₃ = {v₂, v₀} := eq_pair_of_isUniform_two hH.isUniform he₃ hv2e3 hv0e3 hv20
  have hsh1 : shiftEdge H v₁ v₀ e₁ = e₁ := shiftEdge_of_mem_left hv1e1
  have hsh2 : shiftEdge H v₁ v₀ e₂ = e₂ :=
    shiftEdge_of_notMem_right (by simp [he₂_eq, hv01, hv20.symm])
  have hsh3 : shiftEdge H v₁ v₀ e₃ = e₃ := by
    have hmem : (e₃ \ {v₀}) ∪ {v₁} ∈ E(H) := by
      have heq : (e₃ \ {v₀}) ∪ {v₁} = e₂ := by
        rw [he₃_eq, he₂_eq]; ext x
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        aesop
      rwa [heq]
    rw [shiftEdge_def]; exact ite_eq_right_iff.mpr fun h ↦ (h.2.2.2 hmem).elim
  ext x
  · simp [shiftHypergraph_vertexSet]
  · simp only [mem_shiftHypergraph_edgeSet, hE, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨f, rfl | rfl | rfl, rfl⟩
      exacts [Or.inl hsh1, Or.inr (Or.inl hsh2), Or.inr (Or.inr hsh3)]
    · rintro (h | h | h)
      exacts [⟨e₁, Or.inl rfl, hsh1.trans h.symm⟩, ⟨e₂, Or.inr (Or.inl rfl), hsh2.trans h.symm⟩,
        ⟨e₃, Or.inr (Or.inr rfl), hsh3.trans h.symm⟩]

end RemarkLinearThreeCycle

end Papers.arxiv_2605_14882
