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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_14882.Defs

import Mathlib.Data.Fintype.Card

/-!
# The `k`-th Power of a Graph and Its Matching Polynomial Root Identity

This module formalizes the `k`-th power `G^{(k)}` of a `2`-graph `G`, its order, size, linearity,
connectedness, isomorphism functoriality, matching counts, matching polynomial identity, and largest
matching root identity `λ(G^{(k)}) = λ(G)^{2 / k}` in Lean with standard axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2605.14882»`:
- **Graph powers & invariants**: `graphPowerEdge`, `graphPower`, `graphPowerTwoIso`,
  `IsKGraph.graphPower`, `order_graphPower`, `size_graphPower`, `isLinear_graphPower`,
  `isConnected_graphPower_iff`, `Iso.graphPowerIso`, `matchingCount_graphPower`.
- **Matching polynomial & largest matching root**: `largestMatchingRoot_edgeless`,
  `largestMatchingRoot_pos_of_edgeSet_nonempty`, `eval_matchingPoly_graphPower`,
  `largestMatchingRoot_graphPower`.

## Source correspondence

- `arXiv:2605.14882v1`, Section 4: definition of `G^{(k)}` (lines 1614–1620) and
  Lemma 4.8 (lines 1624–1645).
-/

public section

open scoped Finset
open Hypergraph Polynomial

namespace Papers.arxiv_2605_14882

section GraphPowerBasics

variable {V V₁ V₂ : Type*}

/-- Lifted hyperedge adjoining `k - 2` private vertices `Sum.inr (e, i)` to `Sum.inl '' e`. -/
@[nolint defsWithUnderscore]
def graphPowerEdge (k : ℕ) (e : Set V) : Set (V ⊕ (Set V × Fin (k - 2))) :=
  (Sum.inl '' e) ∪ {p | ∃ i : Fin (k - 2), p = Sum.inr (e, i)}

lemma graphPowerEdge_def (k : ℕ) (e : Set V) :
    graphPowerEdge k e = (Sum.inl '' e) ∪ {p | ∃ i : Fin (k - 2), p = Sum.inr (e, i)} := by rfl
@[simp, grind =] theorem mem_graphPowerEdge_inl {k : ℕ} {e : Set V} {v : V} :
    Sum.inl v ∈ graphPowerEdge k e ↔ v ∈ e := by simp [graphPowerEdge_def]
@[simp, grind =] theorem mem_graphPowerEdge_inr {k : ℕ} {e e' : Set V} {i : Fin (k - 2)} :
    Sum.inr (e', i) ∈ graphPowerEdge k e ↔ e' = e := by simp [graphPowerEdge_def, eq_comm]
@[simp] theorem preimage_inl_graphPowerEdge (k : ℕ) (e : Set V) :
    Sum.inl ⁻¹' graphPowerEdge k e = e := by ext v; simp
theorem graphPowerEdge_injective (k : ℕ) :
    Function.Injective (graphPowerEdge k : Set V → Set (V ⊕ (Set V × Fin (k - 2)))) :=
  fun e₁ e₂ h ↦ by rw [← preimage_inl_graphPowerEdge k e₁, ← preimage_inl_graphPowerEdge k e₂, h]

/-- Two distinct lifted hyperedges meet purely along `Sum.inl '' (e₁ ∩ e₂)`. -/
theorem inter_graphPowerEdge_of_ne {k : ℕ} {e₁ e₂ : Set V} (hne : e₁ ≠ e₂) :
    graphPowerEdge k e₁ ∩ graphPowerEdge k e₂ = Sum.inl '' (e₁ ∩ e₂) := by
  ext p; cases p with
  | inl v => simp
  | inr q =>
    rcases q with ⟨e, i⟩
    simp only [Set.mem_inter_iff, mem_graphPowerEdge_inr, Set.mem_image, reduceCtorEq, and_false,
      exists_false, iff_false, not_and]
    rintro rfl rfl; exact hne rfl

@[simp] theorem disjoint_graphPowerEdge_iff {k : ℕ} {e₁ e₂ : Set V} (hne : e₁ ≠ e₂) :
    Disjoint (graphPowerEdge k e₁) (graphPowerEdge k e₂) ↔ Disjoint e₁ e₂ := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.disjoint_iff_inter_eq_empty,
    inter_graphPowerEdge_of_ne hne, Set.image_eq_empty]

/-- The `k`-th power `G^{(k)}` of a hypergraph `G`, adjoining `k - 2` private vertices
`Sum.inr (e, i)` (`i : Fin (k - 2)`) to each hyperedge `e ∈ E(G)`. -/
@[nolint defsWithUnderscore]
def graphPower (k : ℕ) (G : Hypergraph V) : Hypergraph (V ⊕ (Set V × Fin (k - 2))) where
  vertexSet := (Sum.inl '' V(G)) ∪ {p | ∃ e ∈ E(G), ∃ i : Fin (k - 2), p = Sum.inr (e, i)}
  edgeSet := (fun e ↦ (Sum.inl '' e) ∪ {p | ∃ i : Fin (k - 2), p = Sum.inr (e, i)}) '' E(G)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, he, rfl⟩ p (⟨v, hv, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨v, G.mem_vertexSet_of_mem_edgeSet he hv, rfl⟩
    · exact Or.inr ⟨e, he, i, rfl⟩

lemma graphPower_def (k : ℕ) (G : Hypergraph V) :
    V(graphPower k G) =
        (Sum.inl '' V(G)) ∪ {p | ∃ e ∈ E(G), ∃ i : Fin (k - 2), p = Sum.inr (e, i)} ∧
      E(graphPower k G) =
        (fun e ↦ (Sum.inl '' e) ∪ {p | ∃ i : Fin (k - 2), p = Sum.inr (e, i)}) '' E(G) :=
  ⟨by rfl, by rfl⟩
theorem graphPower_vertexSet (k : ℕ) (G : Hypergraph V) :
    V(graphPower k G) =
      (Sum.inl '' V(G)) ∪ {p | ∃ e ∈ E(G), ∃ i : Fin (k - 2), p = Sum.inr (e, i)} := by rfl
@[simp] theorem graphPower_edgeSet (k : ℕ) (G : Hypergraph V) :
    E(graphPower k G) =
      (fun e ↦ (Sum.inl '' e) ∪ {p | ∃ i : Fin (k - 2), p = Sum.inr (e, i)}) '' E(G) := by rfl
theorem graphPower_edgeSet_eq_image (k : ℕ) (G : Hypergraph V) :
    E(graphPower k G) = graphPowerEdge k '' E(G) := by rfl
@[simp, grind =] theorem mem_graphPower_vertexSet_inl {k : ℕ} {G : Hypergraph V} {v : V} :
    Sum.inl v ∈ V(graphPower k G) ↔ v ∈ V(G) := by simp [graphPower_vertexSet]
@[simp, grind =] theorem mem_graphPower_vertexSet_inr {k : ℕ} {G : Hypergraph V} {e : Set V}
    {i : Fin (k - 2)} : Sum.inr (e, i) ∈ V(graphPower k G) ↔ e ∈ E(G) := by
  simp [graphPower_vertexSet]
@[grind =] theorem mem_graphPower_edgeSet_iff {k : ℕ} {G : Hypergraph V}
    {f : Set (V ⊕ (Set V × Fin (k - 2)))} :
    f ∈ E(graphPower k G) ↔ ∃ e ∈ E(G), graphPowerEdge k e = f := by rfl
theorem preimage_inl_mem_edgeSet_of_mem_graphPower {k : ℕ} {G : Hypergraph V}
    {f : Set (V ⊕ (Set V × Fin (k - 2)))} (hf : f ∈ E(graphPower k G)) :
    Sum.inl ⁻¹' f ∈ E(G) := by obtain ⟨e, he, rfl⟩ := mem_graphPower_edgeSet_iff.mp hf; simpa
theorem graphPowerEdge_preimage_inl {k : ℕ} {G : Hypergraph V}
    {f : Set (V ⊕ (Set V × Fin (k - 2)))} (hf : f ∈ E(graphPower k G)) :
    graphPowerEdge k (Sum.inl ⁻¹' f) = f := by
  obtain ⟨e, _, rfl⟩ := mem_graphPower_edgeSet_iff.mp hf; simp

/-- When `k = 2`, `graphPower 2 G` is canonically isomorphic to `G` via `Sum.inl`. -/
@[nolint defsWithUnderscore]
noncomputable def graphPowerTwoIso (G : Hypergraph V) : G.Iso (graphPower 2 G) := by
  let toFun : V(G) → V(graphPower 2 G) :=
    fun x ↦ ⟨Sum.inl x.1, mem_graphPower_vertexSet_inl.mpr x.2⟩
  have hbij : Function.Bijective toFun := by
    refine ⟨fun _ _ h ↦ Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨v | ⟨_, i⟩, hp⟩
    · exact ⟨⟨v, mem_graphPower_vertexSet_inl.mp hp⟩, rfl⟩
    · exact Fin.elim0 i
  let eqv := Equiv.ofBijective toFun hbij
  have hmap : ∀ s ⊆ V(G), Hypergraph.mapSet eqv s = graphPowerEdge 2 s := fun s hs ↦ by
    ext p; cases p with
    | inl v =>
      simp only [Hypergraph.mem_mapSet_iff, mem_graphPowerEdge_inl, eqv]
      refine ⟨fun ⟨x, hx, hxv⟩ ↦ ?_, fun hv ↦ ⟨⟨v, hs hv⟩, hv, rfl⟩⟩
      have hxv' : x.1 = v := by simpa [toFun] using hxv
      exact hxv' ▸ hx
    | inr q => exact Fin.elim0 q.2
  refine Iso.ofBijectiveEdges eqv (fun e he ↦ ?_) (fun f hf ↦ ?_)
  · rw [hmap e (G.subset_vertexSet_of_mem_edgeSet he)]
    exact mem_graphPower_edgeSet_iff.mpr ⟨e, he, rfl⟩
  · obtain ⟨e, he, rfl⟩ := mem_graphPower_edgeSet_iff.mp hf
    have hsub := G.subset_vertexSet_of_mem_edgeSet he
    rw [← hmap e hsub, Hypergraph.mapSet_symm_mapSet eqv hsub]; exact he

private lemma finite_and_ncard_inr_fiber (k : ℕ) (e : Set V) :
    {p : V ⊕ (Set V × Fin (k - 2)) | ∃ i : Fin (k - 2), p = Sum.inr (e, i)}.Finite ∧
      {p : V ⊕ (Set V × Fin (k - 2)) | ∃ i : Fin (k - 2), p = Sum.inr (e, i)}.ncard = k - 2 := by
  let g : Fin (k - 2) → V ⊕ (Set V × Fin (k - 2)) := fun i ↦ Sum.inr (e, i)
  have hg : Function.Injective g := fun _ _ h ↦ (Prod.mk.inj (Sum.inr_injective h)).2
  have heq : {p | ∃ i : Fin (k - 2), p = Sum.inr (e, i)} = g '' Set.univ := by
    ext p; simp [g, eq_comm]
  rw [heq]; exact ⟨Set.finite_univ.image g,
    (Set.ncard_image_of_injective Set.univ hg).trans (by simp [Set.ncard_univ])⟩

/-- For `2 ≤ k`, the `k`-th power of a `2`-graph is a `k`-graph. -/
theorem IsKGraph.graphPower {k : ℕ} {G : Hypergraph V} (hk : 2 ≤ k) (hG : IsKGraph 2 G) :
    IsKGraph k (Papers.arxiv_2605_14882.graphPower k G) := by
  have hfin_inr : {p : V ⊕ (Set V × Fin (k - 2)) |
      ∃ e ∈ E(G), ∃ i : Fin (k - 2), p = Sum.inr (e, i)}.Finite := by
    have heq : {p : V ⊕ (Set V × Fin (k - 2)) |
        ∃ e ∈ E(G), ∃ i : Fin (k - 2), p = Sum.inr (e, i)} =
        (fun q : Set V × Fin (k - 2) ↦ Sum.inr q) '' (E(G) ×ˢ Set.univ) := by
      ext p; simp [eq_comm]
    rw [heq]; exact (hG.finite_edgeSet.prod Set.finite_univ).image _
  refine isKGraph_iff.mpr ⟨(hG.finite_vertexSet.image Sum.inl).union hfin_inr, fun f hf ↦ ?_⟩
  obtain ⟨e, he, rfl⟩ := mem_graphPower_edgeSet_iff.mp hf
  obtain ⟨he_fin, he_card⟩ := hG.isUniform e he
  obtain ⟨hfib_fin, hfib_card⟩ := finite_and_ncard_inr_fiber k e
  have hdisj : Disjoint (Sum.inl '' e)
      {p : V ⊕ (Set V × Fin (k - 2)) | ∃ i : Fin (k - 2), p = Sum.inr (e, i)} := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, h⟩; cases h
  rw [graphPowerEdge_def]; refine ⟨(he_fin.image Sum.inl).union hfib_fin, ?_⟩
  rw [Set.ncard_union_eq hdisj (he_fin.image Sum.inl) hfib_fin,
    Set.ncard_image_of_injective e Sum.inl_injective, he_card, hfib_card]; omega

/-- The size (number of hyperedges) of `graphPower k G` equals `G.size`. -/
@[simp] theorem size_graphPower (k : ℕ) (G : Hypergraph V) : (graphPower k G).size = G.size := by
  rw [size_def, size_def, graphPower_edgeSet_eq_image,
    Set.ncard_image_of_injective E(G) (graphPowerEdge_injective k)]

/-- The order of `graphPower k G` equals `G.order + (k - 2) * G.size` for any `2`-graph `G`. -/
theorem order_graphPower {k : ℕ} {G : Hypergraph V} (hG : IsKGraph 2 G) :
    (graphPower k G).order = G.order + (k - 2) * G.size := by
  let R : Set (V ⊕ (Set V × Fin (k - 2))) :=
    {p | ∃ e ∈ E(G), ∃ i : Fin (k - 2), p = Sum.inr (e, i)}
  have hR_eq : R = (fun q : Set V × Fin (k - 2) ↦ (Sum.inr q : V ⊕ (Set V × Fin (k - 2)))) ''
      (E(G) ×ˢ (Set.univ : Set (Fin (k - 2)))) := by ext p; simp [R, eq_comm]
  have hfinR : R.Finite := hR_eq ▸ (hG.finite_edgeSet.prod Set.finite_univ).image _
  have hdisj : Disjoint (Sum.inl '' V(G)) R := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, _, h⟩; cases h
  have hcardR : R.ncard = (k - 2) * G.size := by
    classical
    rw [hR_eq, Set.ncard_image_of_injective _ Sum.inr_injective]
    have hprod_fin : (E(G) ×ˢ (Set.univ : Set (Fin (k - 2)))).Finite :=
      hG.finite_edgeSet.prod Set.finite_univ
    have htf : hprod_fin.toFinset = hG.finite_edgeSet.toFinset ×ˢ Finset.univ := by ext x; simp
    rw [Set.ncard_eq_toFinset_card _ hprod_fin, htf, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, ← Set.ncard_eq_toFinset_card E(G) hG.finite_edgeSet, size_def, mul_comm]
  rw [order_def, order_def, graphPower_vertexSet,
    Set.ncard_union_eq hdisj (hG.finite_vertexSet.image Sum.inl) hfinR,
    Set.ncard_image_of_injective V(G) Sum.inl_injective, hcardR]

/-- The `k`-th power of any `2`-graph `G` is a linear hypergraph. -/
theorem isLinear_graphPower {k : ℕ} {G : Hypergraph V} (hG : IsKGraph 2 G) :
    (graphPower k G).IsLinear := by
  rw [isLinear_def]; intro f₁ hf₁ f₂ hf₂ hne
  obtain ⟨e₁, he₁, rfl⟩ := mem_graphPower_edgeSet_iff.mp hf₁
  obtain ⟨e₂, he₂, rfl⟩ := mem_graphPower_edgeSet_iff.mp hf₂
  have hne_e : e₁ ≠ e₂ := fun h ↦ hne (congrArg (graphPowerEdge k) h)
  rw [inter_graphPowerEdge_of_ne hne_e]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  by_contra hxy_inl
  have hpair : ({x, y} : Set V).ncard = 2 := Set.ncard_pair fun h ↦ hxy_inl (congrArg Sum.inl h)
  have heq₁ : ({x, y} : Set V) = e₁ := Set.eq_of_subset_of_ncard_le
    (Set.insert_subset hx.1 (Set.singleton_subset_iff.mpr hy.1))
    (by rw [hpair, (hG.isUniform e₁ he₁).2]) (hG.isUniform e₁ he₁).1
  have heq₂ : ({x, y} : Set V) = e₂ := Set.eq_of_subset_of_ncard_le
    (Set.insert_subset hx.2 (Set.singleton_subset_iff.mpr hy.2))
    (by rw [hpair, (hG.isUniform e₂ he₂).2]) (hG.isUniform e₂ he₂).1
  exact hne_e (heq₁.symm.trans heq₂)

private lemma vertReachable_graphPower_inl {k : ℕ} {G : Hypergraph V} {u v : V}
    (h : G.VertReachable u v) : (graphPower k G).VertReachable (Sum.inl u) (Sum.inl v) := by
  refine ⟨mem_graphPower_vertexSet_inl.mpr h.1, mem_graphPower_vertexSet_inl.mpr h.2.1, ?_⟩
  have hrel := h.2.2; clear h; induction hrel with
  | refl => exact .refl
  | tail _ hadj ih =>
    obtain ⟨e, he, ha, hb⟩ := hadj
    exact ih.tail ⟨graphPowerEdge k e, mem_graphPower_edgeSet_iff.mpr ⟨e, he, rfl⟩,
      mem_graphPowerEdge_inl.mpr ha, mem_graphPowerEdge_inl.mpr hb⟩

/-- Connectedness is preserved and reflected by `graphPower k` for any `2`-graph `G`. -/
theorem isConnected_graphPower_iff {k : ℕ} {G : Hypergraph V} (hG : IsKGraph 2 G) :
    (graphPower k G).IsConnected ↔ G.IsConnected := by
  have hne_edges : G.HasNonemptyEdges := hG.hasNonemptyEdges (by decide)
  rw [isConnected_def, isConnected_def]; constructor
  · rintro ⟨⟨p₀, hp₀⟩, hreach⟩
    have hVG : V(G).Nonempty := by
      rcases hp₀ with ⟨u, hu, rfl⟩ | ⟨e, he, _, rfl⟩
      · exact ⟨u, hu⟩
      · obtain ⟨u, hu⟩ := hne_edges e he; exact ⟨u, G.mem_vertexSet_of_mem_edgeSet he hu⟩
    refine ⟨hVG, fun u hu v hv ↦ ?_⟩
    let C := G.componentOf u
    let S : Set (V ⊕ (Set V × Fin (k - 2))) :=
      (Sum.inl '' C) ∪ {p | ∃ e ∈ E(G), e ⊆ C ∧ ∃ i : Fin (k - 2), p = Sum.inr (e, i)}
    have hclosed : ∀ {p q}, p ∈ S → (graphPower k G).Adj p q → q ∈ S := by
      rintro p q hpS ⟨f, hf, hpe, hqe⟩
      obtain ⟨e, he, rfl⟩ := mem_graphPower_edgeSet_iff.mp hf
      have heC : e ⊆ C := by
        cases p with
        | inl x =>
          have hxC : x ∈ C := by
            rcases hpS with ⟨y, hyC, hyv⟩ | ⟨_, _, _, _, h⟩
            · exact Sum.inl_injective hyv ▸ hyC
            · cases h
          have hcomp_eq : G.componentOf x = C :=
            ((G.componentOf_eq_componentOf_iff hu).mpr (G.mem_componentOf_iff.mp hxC)).symm
          exact hcomp_eq ▸ G.subset_componentOf_of_mem_edgeSet he (mem_graphPowerEdge_inl.mp hpe)
        | inr r =>
          rcases r with ⟨e', _⟩; obtain rfl : e' = e := mem_graphPowerEdge_inr.mp hpe
          rcases hpS with ⟨_, _, h⟩ | ⟨_, _, he''C, _, hinj⟩
          · cases h
          · exact (Prod.mk.inj (Sum.inr_injective hinj)).1 ▸ he''C
      cases q with
      | inl y => exact Or.inl ⟨y, heC (mem_graphPowerEdge_inl.mp hqe), rfl⟩
      | inr r =>
        rcases r with ⟨e', i⟩; obtain rfl : e' = e := mem_graphPowerEdge_inr.mp hqe
        exact Or.inr ⟨e', he, heC, i, rfl⟩
    have hmemS : ∀ {a b}, Relation.ReflTransGen (graphPower k G).Adj a b → a ∈ S → b ∈ S := by
      intro a b hr; induction hr with
      | refl => exact id
      | tail _ hadj ih => exact fun ha ↦ hclosed (ih ha) hadj
    have hvS : Sum.inl v ∈ S := hmemS ((hreach (mem_graphPower_vertexSet_inl.mpr hu)
      (mem_graphPower_vertexSet_inl.mpr hv)).2.2) (Or.inl ⟨u, G.mem_componentOf_self hu, rfl⟩)
    rcases hvS with ⟨w, hwC, hwv⟩ | ⟨_, _, _, _, h⟩
    · exact G.mem_componentOf_iff.mp (Sum.inl_injective hwv ▸ hwC)
    · cases h
  · rintro ⟨⟨u₀, hu₀⟩, hreach⟩
    have hto_u₀ : ∀ p ∈ V(graphPower k G), (graphPower k G).VertReachable p (Sum.inl u₀) := by
      rintro p (⟨u, hu, rfl⟩ | ⟨e, he, i, rfl⟩)
      · exact vertReachable_graphPower_inl (hreach hu hu₀)
      · obtain ⟨u, hue⟩ := hne_edges e he
        exact (VertReachable.of_mem_edgeSet (mem_graphPower_edgeSet_iff.mpr ⟨e, he, rfl⟩)
          (mem_graphPowerEdge_inr.mpr rfl) (mem_graphPowerEdge_inl.mpr hue)).trans
          (vertReachable_graphPower_inl (hreach (G.mem_vertexSet_of_mem_edgeSet he hue) hu₀))
    exact ⟨⟨Sum.inl u₀, mem_graphPower_vertexSet_inl.mpr hu₀⟩,
      fun p hp q hq ↦ (hto_u₀ p hp).trans (hto_u₀ q hq).symm⟩

private noncomputable def graphPowerVertMap {k : ℕ} {G : Hypergraph V₁} {H : Hypergraph V₂}
    (φ : G.Iso H) : V(graphPower k G) → V(graphPower k H) := fun p ↦
  match p.1, p.2 with
  | Sum.inl v, hp =>
    let w := φ.toEquiv ⟨v, mem_graphPower_vertexSet_inl.mp hp⟩
    ⟨Sum.inl w.1, mem_graphPower_vertexSet_inl.mpr w.2⟩
  | Sum.inr (e, i), hp =>
    have he := mem_graphPower_vertexSet_inr.mp hp
    ⟨Sum.inr (φ.mapSet e, i), mem_graphPower_vertexSet_inr.mpr (φ.mapSet_mem_edgeSet he)⟩

private lemma graphPowerVertMap_symm {k : ℕ} {G : Hypergraph V₁} {H : Hypergraph V₂}
    (φ : G.Iso H) (p : V(graphPower k G)) :
    graphPowerVertMap φ.symm (graphPowerVertMap φ p) = p := by
  rcases p with ⟨v | ⟨e, i⟩, hp⟩
  · exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val (φ.toEquiv.symm_apply_apply _)))
  · have hsub := G.subset_vertexSet_of_mem_edgeSet (mem_graphPower_vertexSet_inr.mp hp)
    exact Subtype.ext (congrArg (fun s ↦ Sum.inr (s, i)) (φ.symm_mapSet_mapSet hsub))

/-- Functoriality of `graphPower k` on hypergraph isomorphisms. -/
@[nolint defsWithUnderscore]
noncomputable def Iso.graphPowerIso {k : ℕ} {G : Hypergraph V₁} {H : Hypergraph V₂}
    (φ : G.Iso H) : (graphPower k G).Iso (graphPower k H) := by
  let eqv : V(graphPower k G) ≃ V(graphPower k H) :=
    ⟨graphPowerVertMap φ, graphPowerVertMap φ.symm,
      graphPowerVertMap_symm φ, graphPowerVertMap_symm φ.symm⟩
  have hmap_edge : ∀ e ∈ E(G),
      Hypergraph.mapSet eqv (graphPowerEdge k e) = graphPowerEdge k (φ.mapSet e) := by
    intro e he; ext q; cases q with
    | inl w =>
      simp only [Hypergraph.mem_mapSet_iff, mem_graphPowerEdge_inl, φ.mem_mapSet_iff]
      constructor
      · rintro ⟨⟨v | ⟨_, _⟩, hp⟩, hmem, hval⟩
        · dsimp [eqv, graphPowerVertMap] at hval
          obtain rfl := Sum.inl_injective hval
          exact ⟨(φ.toEquiv ⟨v, _⟩).2, by simpa using mem_graphPowerEdge_inl.mp hmem⟩
        · dsimp [eqv, graphPowerVertMap] at hval; cases hval
      · rintro ⟨hwH, hv_mem⟩
        let x := φ.toEquiv.symm ⟨w, hwH⟩
        refine ⟨⟨Sum.inl x.1, mem_graphPower_vertexSet_inl.mpr x.2⟩,
          mem_graphPowerEdge_inl.mpr hv_mem, ?_⟩
        dsimp [eqv, graphPowerVertMap]
        exact congrArg Sum.inl (congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨w, hwH⟩))
    | inr r =>
      rcases r with ⟨f, i⟩
      simp only [Hypergraph.mem_mapSet_iff, mem_graphPowerEdge_inr]
      constructor
      · rintro ⟨⟨v | ⟨e', _⟩, _⟩, hmem, hval⟩
        · dsimp [eqv, graphPowerVertMap] at hval; cases hval
        · obtain rfl : e' = e := mem_graphPowerEdge_inr.mp hmem
          dsimp [eqv, graphPowerVertMap] at hval
          exact (Prod.mk.inj (Sum.inr_injective hval)).1.symm
      · rintro rfl
        exact ⟨⟨Sum.inr (e, i), mem_graphPower_vertexSet_inr.mpr he⟩,
          mem_graphPowerEdge_inr.mpr rfl, rfl⟩
  refine Iso.ofBijectiveEdges eqv (fun g hg ↦ ?_) (fun g hg ↦ ?_)
  · obtain ⟨e, he, rfl⟩ := mem_graphPower_edgeSet_iff.mp hg; rw [hmap_edge e he]
    exact mem_graphPower_edgeSet_iff.mpr ⟨φ.mapSet e, φ.mapSet_mem_edgeSet he, rfl⟩
  · obtain ⟨f, hf, rfl⟩ := mem_graphPower_edgeSet_iff.mp hg
    have hf' := φ.symm_mapSet_mem_edgeSet hf
    have hf_eq : graphPowerEdge k f =
        Hypergraph.mapSet eqv (graphPowerEdge k (φ.symm.mapSet f)) := by
      rw [hmap_edge _ hf', φ.mapSet_symm_mapSet (H.subset_vertexSet_of_mem_edgeSet hf)]
    have hsub := (graphPower k G).subset_vertexSet_of_mem_edgeSet
      (mem_graphPower_edgeSet_iff.mpr ⟨_, hf', rfl⟩)
    rw [hf_eq, Hypergraph.mapSet_symm_mapSet eqv hsub]
    exact mem_graphPower_edgeSet_iff.mpr ⟨φ.symm.mapSet f, hf', rfl⟩

/-- The `r`-matching count `p(G^{(k)}, r)` of `graphPower k G` equals `p(G, r)` for every `r`. -/
@[simp] theorem matchingCount_graphPower (k : ℕ) (G : Hypergraph V) (r : ℕ) :
    matchingCount (graphPower k G) r = matchingCount G r := by
  have hiff : ∀ M : Set (Set V),
      IsRMatching (graphPower k G) r (graphPowerEdge k '' M) ↔ IsRMatching G r M := fun M ↦ by
    simp only [isRMatching_iff, isMatching_iff, graphPower_edgeSet_eq_image,
      Set.image_subset_image_iff (graphPowerEdge_injective k),
      Set.finite_image_iff (graphPowerEdge_injective k).injOn,
      Set.ncard_image_of_injective M (graphPowerEdge_injective k)]
    refine and_congr_left fun _ ↦ and_congr_right fun _ ↦ ⟨fun hpd e₁ he₁ e₂ he₂ hne ↦ ?_, ?_⟩
    · exact (disjoint_graphPowerEdge_iff hne).mp
        (hpd (Set.mem_image_of_mem _ he₁) (Set.mem_image_of_mem _ he₂)
          ((graphPowerEdge_injective k).ne hne))
    · rintro hpd _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
      have hne_e : e₁ ≠ e₂ := fun h ↦ hne (congrArg _ h)
      exact (disjoint_graphPowerEdge_iff hne_e).mpr (hpd he₁ he₂ hne_e)
  have himg : {N | IsRMatching (graphPower k G) r N} =
      Set.image (graphPowerEdge k) '' {M | IsRMatching G r M} := by
    ext N; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
    · intro hN
      have hsub : N ⊆ E(graphPower k G) := (isMatching_iff.mp (isRMatching_iff.mp hN).1).1
      rw [graphPower_edgeSet_eq_image] at hsub
      let M : Set (Set V) := graphPowerEdge k ⁻¹' N
      have hMN : graphPowerEdge k '' M = N :=
        Set.image_preimage_eq_of_subset (hsub.trans (Set.image_subset_range _ _))
      exact ⟨M, (hiff M).mp (hMN.symm ▸ hN), hMN⟩
    · rintro ⟨M, hM, rfl⟩; exact (hiff M).mpr hM
  rw [matchingCount_def, matchingCount_def, himg,
    Set.ncard_image_of_injective _ (Set.image_injective.mpr (graphPowerEdge_injective k))]

end GraphPowerBasics

section MatchingPolyAndLargestRoot

variable {V : Type*}

private lemma matchingCount_eq_zero_of_size_lt {H : Hypergraph V} (hE : E(H).Finite) {r : ℕ}
    (hlt : H.size < r) : matchingCount H r = 0 := by
  have heq : {M | IsRMatching H r M} = ∅ := Set.ext fun M ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro hM
    obtain ⟨hmatch, _, hcard⟩ := isRMatching_iff.mp hM
    have hle : M.ncard ≤ H.size := by
      rw [size_def]; exact Set.ncard_le_ncard (isMatching_iff.mp hmatch).1 hE
    omega
  rw [matchingCount_def, heq, Set.ncard_empty]

private lemma bounds_of_matchingCount_ne_zero {k r : ℕ} {G : Hypergraph V} (hk : 2 ≤ k)
    (hG : IsKGraph 2 G) (hmc : matchingCount G r ≠ 0) :
    2 * r ≤ G.order ∧ r ≤ G.size ∧ k * r ≤ (graphPower k G).order := by
  have h2r : 2 * r ≤ G.order := by
    by_contra hlt; exact hmc (matchingCount_eq_zero_of_order_lt hG (not_le.mp hlt))
  have hrs : r ≤ G.size := by
    by_contra hlt; exact hmc (matchingCount_eq_zero_of_size_lt hG.finite_edgeSet (not_le.mp hlt))
  have hN := order_graphPower (k := k) hG
  have hk_split : k * r = 2 * r + (k - 2) * r := by
    calc k * r = (2 + (k - 2)) * r := by rw [Nat.add_sub_of_le hk]
      _ = 2 * r + (k - 2) * r := add_mul _ _ _
  have hm_le := Nat.mul_le_mul_left (k - 2) hrs
  exact ⟨h2r, hrs, by omega⟩

private lemma coeff_matchingPoly_sub_k {k : ℕ} {H : Hypergraph V} (hk : 1 ≤ k)
    (hH : IsKGraph k H) (hne : E(H).Nonempty) :
    (matchingPoly k H).coeff (H.order - k) = -(H.size : ℝ) := by
  obtain ⟨e₀, he₀⟩ := hne
  have hk_le : k ≤ H.order := by
    rw [order_def, ← hH.isUniform.ncard_eq he₀]
    exact Set.ncard_le_ncard (H.subset_vertexSet_of_mem_edgeSet he₀) hH.finite_vertexSet
  have h1_mem : 1 ∈ Finset.range (H.order / k + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hk).mpr (by omega)))
  rw [matchingPoly_eq_sum_div hk H, ← lcoeff_apply, map_sum, Finset.sum_eq_single 1]
  · simp
  · intro r hr hr1
    have hkr : k * r ≤ H.order := mul_comm r k ▸
      (Nat.le_div_iff_mul_le hk).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    have hne_deg : H.order - k ≠ H.order - k * r := fun heq ↦
      hr1 (Nat.eq_of_mul_eq_mul_left hk (by omega : k * r = k * 1))
    rw [lcoeff_apply, coeff_C_mul, coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ (hne_deg h).elim, mul_zero]
  · intro hnot; exact (hnot h1_mem).elim

private lemma monic_eq_X_pow_of_forall_eval_zero_imp_eq_zero :
    ∀ (n : ℕ) (P : Polynomial ℂ), P.Monic → P.natDegree = n →
      (∀ z : ℂ, P.eval z = 0 → z = 0) → P = Polynomial.X ^ n
  | 0, P, hmon, hdeg, _ => by
    rw [pow_zero]; ext d; rcases eq_or_ne d 0 with rfl | hd
    · rw [← hdeg, ← leadingCoeff, hmon.leadingCoeff, hdeg, coeff_one, ite_eq_left rfl]
    · rw [coeff_one, ite_eq_right_iff.mpr fun h ↦ (hd h).elim,
        coeff_eq_zero_of_natDegree_lt (by omega)]
  | m + 1, P, hmon, hdeg, hroots => by
    have hpos : 0 < P.degree := by
      rw [degree_eq_natDegree hmon.ne_zero, hdeg]; exact_mod_cast Nat.succ_pos m
    obtain ⟨z₀, hz₀⟩ := Complex.exists_root hpos
    have hdvd : Polynomial.X - Polynomial.C 0 ∣ P := dvd_iff_isRoot.mpr (hroots z₀ hz₀ ▸ hz₀)
    rw [C_0, sub_zero] at hdvd; obtain ⟨Q, rfl⟩ := hdvd
    have hdegQ : Q.natDegree = m := by
      have := natDegree_X_mul (right_ne_zero_of_mul hmon.ne_zero); omega
    have hmonQ : Q.Monic := by
      have hlc : (Polynomial.X * Q).leadingCoeff = 1 := hmon.leadingCoeff
      rwa [leadingCoeff_mul, monic_X.leadingCoeff, one_mul] at hlc
    rw [monic_eq_X_pow_of_forall_eval_zero_imp_eq_zero m Q hmonQ hdegQ
      (fun z hz ↦ hroots z (by simp [hz])), pow_succ']

/-- An edgeless hypergraph has largest matching root `0`. -/
theorem largestMatchingRoot_edgeless (k : ℕ) {H : Hypergraph V} (hE : E(H) = ∅) :
    largestMatchingRoot k H = 0 := by
  by_cases h0 : H.order = 0
  · exact largestMatchingRoot_of_order_eq_zero k h0
  · have hset : {t : ℝ | ∃ z : ℂ, Polynomial.aeval z (matchingPoly k H) = 0 ∧ ‖z‖ = t} = {0} := by
      ext t; simp only [Set.mem_ofPred_eq, matchingPoly_edgeless k hE, map_pow, aeval_X,
        pow_eq_zero_iff h0, Set.mem_singleton_iff]
      exact ⟨fun ⟨z, hz, ht⟩ ↦ by subst hz; simpa using ht.symm, fun ht ↦ ⟨0, rfl, by simp [ht]⟩⟩
    rw [largestMatchingRoot_def, hset, csSup_singleton]

/-- Every `k`-graph (`1 ≤ k`) with at least one hyperedge has strictly positive largest matching
root. -/
theorem largestMatchingRoot_pos_of_edgeSet_nonempty {k : ℕ} {H : Hypergraph V} (hk : 1 ≤ k)
    (hH : IsKGraph k H) (hne : E(H).Nonempty) : 0 < largestMatchingRoot k H := by
  refine lt_of_le_of_ne (largestMatchingRoot_nonneg k H) fun hzero ↦ ?_
  let Q : Polynomial ℂ := (matchingPoly k H).map (algebraMap ℝ ℂ)
  have hmonQ : Q.Monic := (monic_matchingPoly hk H).map (algebraMap ℝ ℂ)
  have hdegQ : Q.natDegree = H.order :=
    ((monic_matchingPoly hk H).natDegree_map (algebraMap ℝ ℂ)).trans (natDegree_matchingPoly hk H)
  have hrootsQ : ∀ z : ℂ, Q.eval z = 0 → z = 0 := fun z hz ↦ by
    have haev : Polynomial.aeval z (matchingPoly k H) = 0 := by rw [aeval_def, ← eval_map]; exact hz
    exact norm_le_zero_iff.mp
      ((norm_le_largestMatchingRoot_of_aeval_eq_zero hk haev).trans_eq hzero.symm)
  have hQ_eq := monic_eq_X_pow_of_forall_eval_zero_imp_eq_zero H.order Q hmonQ hdegQ hrootsQ
  obtain ⟨e₀, he₀⟩ := hne
  have hk_le : k ≤ H.order := by
    rw [order_def, ← hH.isUniform.ncard_eq he₀]
    exact Set.ncard_le_ncard (H.subset_vertexSet_of_mem_edgeSet he₀) hH.finite_vertexSet
  have hsz_pos : 0 < H.size := (Set.ncard_pos hH.finite_edgeSet).mpr ⟨e₀, he₀⟩
  have hcoeffQ : Q.coeff (H.order - k) = -((H.size : ℕ) : ℂ) := by
    rw [coeff_map, coeff_matchingPoly_sub_k hk hH ⟨e₀, he₀⟩]; simp
  rw [hQ_eq, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ by omega] at hcoeffQ
  exact hsz_pos.ne' (Nat.cast_eq_zero.mp (neg_eq_zero.mp hcoeffQ.symm))

private lemma matchingPoly_graphPower_eq_sum_order {k : ℕ} {G : Hypergraph V} (hG : IsKGraph 2 G) :
    matchingPoly k (graphPower k G) = ∑ r ∈ Finset.range (G.order + 1),
      if k * r ≤ (graphPower k G).order then
        Polynomial.C ((-1 : ℝ) ^ r * (matchingCount G r : ℝ)) *
          Polynomial.X ^ ((graphPower k G).order - k * r)
      else 0 := by
  have hN := order_graphPower (k := k) hG
  have hsub : Finset.range (G.order + 1) ⊆ Finset.range ((graphPower k G).order + 1) :=
    Finset.range_mono (Nat.succ_le_succ (by omega))
  rw [matchingPoly_def, ← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun r _ ↦ by rw [matchingCount_graphPower]
  · intro r _ hrnot
    have hgt : G.order < r := not_le.mp fun hle ↦
      hrnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    have hmc : matchingCount G r = 0 := matchingCount_eq_zero_of_order_lt hG (by omega)
    split_ifs <;> simp [hmc]

/-- Matching polynomial evaluation identity for the `k`-th power of a `2`-graph `G` (`2 ≤ k`,
`0 < x`): `μ(G^{(k)}, x) = x^{(1 - k / 2) |V(G)| + (k - 2) |E(G)|} μ(G, x^{k / 2})`. -/
theorem eval_matchingPoly_graphPower {k : ℕ} {G : Hypergraph V} (hk : 2 ≤ k)
    (hG : IsKGraph 2 G) {x : ℝ} (hx : 0 < x) :
    (matchingPoly k (graphPower k G)).eval x =
      x ^ ((1 - (k : ℝ) / 2) * (G.order : ℝ) + ((k : ℝ) - 2) * (G.size : ℝ)) *
        (matchingPoly 2 G).eval (x ^ ((k : ℝ) / 2)) := by
  have hN := order_graphPower (k := k) hG
  rw [← coe_evalRingHom, ← coe_evalRingHom, matchingPoly_graphPower_eq_sum_order hG,
    matchingPoly_def, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hmc : matchingCount G r = 0
  · split_ifs <;> simp [hmc]
  · obtain ⟨h2r, _, hkr⟩ := bounds_of_matchingCount_ne_zero hk hG hmc
    simp only [hkr, h2r, ↓reduceIte, coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
    set c : ℝ := (-1 : ℝ) ^ r * (matchingCount G r : ℝ)
    set α : ℝ := (1 - (k : ℝ) / 2) * (G.order : ℝ) + ((k : ℝ) - 2) * (G.size : ℝ)
    rw [← Real.rpow_natCast x ((graphPower k G).order - k * r),
      ← Real.rpow_natCast (x ^ ((k : ℝ) / 2)), ← Real.rpow_mul hx.le,
      mul_left_comm (x ^ α) c _, ← Real.rpow_add hx]
    congr 2
    rw [Nat.cast_sub hkr, hN, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_sub h2r]
    push_cast; ring

private lemma aeval_C_mul_X_pow (c : ℝ) (d : ℕ) (z : ℂ) :
    Polynomial.aeval z (Polynomial.C c * Polynomial.X ^ d) = (algebraMap ℝ ℂ) c * z ^ d := by
  rw [map_mul, aeval_C, map_pow, aeval_X]

private lemma pow_mul_aeval_sq_matchingPoly_graphPower {k : ℕ} {G : Hypergraph V} (hk : 2 ≤ k)
    (hG : IsKGraph 2 G) (u : ℂ) :
    u ^ (k * G.order) * Polynomial.aeval (u ^ 2) (matchingPoly k (graphPower k G)) =
      u ^ (2 * (graphPower k G).order) * Polynomial.aeval (u ^ k) (matchingPoly 2 G) := by
  rw [matchingPoly_graphPower_eq_sum_order hG, matchingPoly_def, map_sum, map_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hmc : matchingCount G r = 0
  · split_ifs <;> simp [hmc]
  · obtain ⟨h2r, _, hkr⟩ := bounds_of_matchingCount_ne_zero hk hG hmc
    simp only [hkr, h2r, ↓reduceIte]
    rw [aeval_C_mul_X_pow, aeval_C_mul_X_pow, ← pow_mul, ← pow_mul]
    set cr : ℂ := (algebraMap ℝ ℂ) ((-1 : ℝ) ^ r * (matchingCount G r : ℝ))
    have hexp : k * G.order + 2 * ((graphPower k G).order - k * r) =
        2 * (graphPower k G).order + k * (G.order - 2 * r) := by
      rw [Nat.mul_sub, Nat.mul_sub]
      have := Nat.mul_le_mul_left 2 hkr; have := Nat.mul_le_mul_left k h2r
      have : 2 * (k * r) = k * (2 * r) := by ring
      omega
    calc u ^ (k * G.order) * (cr * u ^ (2 * ((graphPower k G).order - k * r)))
        = cr * u ^ (k * G.order + 2 * ((graphPower k G).order - k * r)) := by rw [pow_add]; ring
      _ = cr * u ^ (2 * (graphPower k G).order + k * (G.order - 2 * r)) := by rw [hexp]
      _ = u ^ (2 * (graphPower k G).order) * (cr * u ^ (k * (G.order - 2 * r))) := by
          rw [pow_add]; ring

private lemma exists_complex_pow_eq {m : ℕ} (hm : 1 ≤ m) (w : ℂ) : ∃ u : ℂ, u ^ m = w := by
  have hdeg : 0 < (Polynomial.X ^ m - Polynomial.C w).degree := by
    rw [degree_X_pow_sub_C hm w]; exact_mod_cast hm
  obtain ⟨u, hu⟩ := Complex.exists_root hdeg
  exact ⟨u, sub_eq_zero.mp (by simpa using hu)⟩

/-- Largest matching root identity for the `k`-th power of a `2`-graph `G` (`2 ≤ k`):
`λ(G^{(k)}) = λ(G)^{2 / k}`. -/
theorem largestMatchingRoot_graphPower {k : ℕ} {G : Hypergraph V} (hk : 2 ≤ k)
    (hG : IsKGraph 2 G) :
    largestMatchingRoot k (graphPower k G) = (largestMatchingRoot 2 G) ^ ((2 : ℝ) / (k : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hexp_pos : (0 : ℝ) < (2 : ℝ) / (k : ℝ) := by positivity
  rcases E(G).eq_empty_or_nonempty with hE | ⟨e₀, he₀⟩
  · rw [largestMatchingRoot_edgeless k (by simp [hE]), largestMatchingRoot_edgeless 2 hE,
      Real.zero_rpow hexp_pos.ne']
  · obtain ⟨v₀, hv₀⟩ := hG.hasNonemptyEdges (by decide) e₀ he₀
    have hv₀G : v₀ ∈ V(G) := G.mem_vertexSet_of_mem_edgeSet he₀ hv₀
    have hneV_gp : V(graphPower k G).Nonempty :=
      ⟨Sum.inl v₀, mem_graphPower_vertexSet_inl.mpr hv₀G⟩
    have hneE_gp : E(graphPower k G).Nonempty :=
      ⟨graphPowerEdge k e₀, mem_graphPower_edgeSet_iff.mpr ⟨e₀, he₀, rfl⟩⟩
    have hG_gp : IsKGraph k (graphPower k G) := hG.graphPower hk
    have hpos_G := largestMatchingRoot_pos_of_edgeSet_nonempty (by decide) hG ⟨e₀, he₀⟩
    have hpos_gp := largestMatchingRoot_pos_of_edgeSet_nonempty hk1 hG_gp hneE_gp
    refine le_antisymm ?_ ?_
    · obtain ⟨z, hz_root, hz_norm⟩ :=
        exists_complex_root_norm_eq_largestMatchingRoot hk1 hG_gp hneV_gp
      obtain ⟨u, rfl⟩ := exists_complex_pow_eq (by decide : 1 ≤ 2) z
      have hu_ne : u ≠ 0 := by
        rintro rfl; rw [sq, zero_mul, norm_zero] at hz_norm; exact hpos_gp.ne hz_norm
      have hid := pow_mul_aeval_sq_matchingPoly_graphPower hk hG u
      rw [hz_root, mul_zero] at hid
      have haevG := (mul_eq_zero.mp hid.symm).resolve_left (pow_ne_zero _ hu_ne)
      have hle := norm_le_largestMatchingRoot_of_aeval_eq_zero (by decide) haevG
      rw [norm_pow] at hle
      have hrpow := Real.rpow_le_rpow (pow_nonneg (norm_nonneg u) k) hle hexp_pos.le
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg u),
        mul_div_cancel₀ _ hk_pos.ne', Real.rpow_two, ← norm_pow, hz_norm] at hrpow
    · obtain ⟨w, hw_root, hw_norm⟩ :=
        exists_complex_root_norm_eq_largestMatchingRoot (by decide) hG ⟨v₀, hv₀G⟩
      obtain ⟨u, rfl⟩ := exists_complex_pow_eq hk1 w
      have hu_ne : u ≠ 0 := by
        rintro rfl; rw [zero_pow (by omega), norm_zero] at hw_norm; exact hpos_G.ne hw_norm
      have hid := pow_mul_aeval_sq_matchingPoly_graphPower hk hG u
      rw [hw_root, mul_zero] at hid
      have haev_gp := (mul_eq_zero.mp hid).resolve_left (pow_ne_zero _ hu_ne)
      have hle := norm_le_largestMatchingRoot_of_aeval_eq_zero hk1 haev_gp
      rw [norm_pow] at hle
      have heq_lhs : (largestMatchingRoot 2 G) ^ ((2 : ℝ) / (k : ℝ)) = ‖u‖ ^ 2 := by
        rw [← hw_norm, norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg u),
          mul_div_cancel₀ _ hk_pos.ne', Real.rpow_two]
      rwa [heq_lhs]

end MatchingPolyAndLargestRoot

end Papers.arxiv_2605_14882
