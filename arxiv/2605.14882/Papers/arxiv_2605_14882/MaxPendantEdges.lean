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

public import Papers.arxiv_2605_14882.Shifting
public import Papers.arxiv_2605_14882.StarAndPendant

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Maximizing `k`-Graphs with a Given Number of Pendant Edges

Formalization of Section 5 of `arXiv:2605.14882v1` under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2605.14882»`:
- **Complete `k`-graph**: `completeKGraph`, `isUniform_completeKGraph`, `isKGraph_completeKGraph`,
  `completeKGraph_order`, `completeKGraph_isConnected`.
- **Extremal model `𝒦_{n,p}^{(k)}`**: `completeKGraphStarEdge`, `completeKGraphStar`,
  `completeKGraphStar_order`, `isUniform_completeKGraphStar`, `isKGraph_completeKGraphStar`,
  `completeKGraphStar_isConnected`, `completeKGraphStar_iso_of_coalesce`,
  `completeKGraphStar_iso_coalesce`.
- **Pendant edges and Theorem 5.1**: `pendantEdges`, `Iso.pendantEdges_ncard_eq`,
  `pendantEdges_completeKGraphStar_ncard`, `largestMatchingRoot_le_completeKGraphStar`,
  `largestMatchingRoot_eq_completeKGraphStar_iff`.

## Source correspondence

- `arXiv:2605.14882v1`, Section 5 (lines 1732–1769): definitions of `\mathcal{K}_n^{(k)}` and
  `\mathcal{K}_{n,p}^{(k)} = \mathcal{K}_n^{(k)}(u) \ast \mathcal{S}_p^{(k)}(v)`, uniqueness up
  to isomorphism, and Theorem 5.1.
-/

public section

open scoped Finset
open Hypergraph

namespace Papers.arxiv_2605_14882

variable {V V₁ V₂ : Type*}

/-! ### Finite-set and isomorphism helpers -/

section Helpers

private lemma exists_subset_ncard_eq {α : Type*} {s : Set α} (hs : s.Finite) {m : ℕ}
    (hm : m ≤ s.ncard) : ∃ t ⊆ s, t.ncard = m := by
  classical
  have hm' : m ≤ hs.toFinset.card := by rwa [← Set.ncard_eq_toFinset_card s hs]
  obtain ⟨f, hfs, hfc⟩ := Finset.exists_subset_card_eq hm'
  exact ⟨(f : Set α), fun _ hx ↦ hs.mem_toFinset.mp (hfs hx), by rw [Set.ncard_coe_finset, hfc]⟩

private lemma exists_kSubset_containing_pair {α : Type*} {U : Set α} (hU : U.Finite) {k : ℕ}
    (hk : 2 ≤ k) (hUk : k ≤ U.ncard) {x y : α} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ s ⊆ U, s.ncard = k ∧ x ∈ s ∧ y ∈ s := by
  classical
  have hsub : ({x, y} : Set α) ⊆ U := Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  have hpair_le : ({x, y} : Set α).ncard ≤ 2 := by
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [Set.ncard_pair hxy]
  have hdiff : k - ({x, y} : Set α).ncard ≤ (U \ {x, y}).ncard := by
    have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub hU; omega
  obtain ⟨t, htU, htc⟩ := exists_subset_ncard_eq hU.sdiff hdiff
  have hdisj : Disjoint ({x, y} : Set α) t :=
    Set.disjoint_right.mpr fun _ hz ↦ (htU hz).2
  refine ⟨{x, y} ∪ t, Set.union_subset hsub (htU.trans Set.sdiff_subset), ?_,
    Or.inl (Set.mem_insert x _), Or.inl (Set.mem_insert_of_mem x rfl)⟩
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (hU.sdiff.subset htU), htc]; omega

private lemma exists_two_kSubsets_containing {α : Type*} {U : Set α} (hU : U.Finite) {k : ℕ}
    (hk : 2 ≤ k) (hUk : k + 1 ≤ U.ncard) {x : α} (hx : x ∈ U) :
    ∃ s₁ s₂, s₁ ⊆ U ∧ s₁.ncard = k ∧ x ∈ s₁ ∧
      s₂ ⊆ U ∧ s₂.ncard = k ∧ x ∈ s₂ ∧ s₁ ≠ s₂ := by
  classical
  have hdiff : k ≤ (U \ {x}).ncard := by
    have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hx) hU
    rw [Set.ncard_singleton] at hadd; omega
  obtain ⟨t, htU, htc⟩ := exists_subset_ncard_eq hU.sdiff hdiff
  have hfin_t : t.Finite := hU.sdiff.subset htU
  obtain ⟨a, ha', b, hb', hab⟩ := Finset.one_lt_card.mp
    (by rw [← Set.ncard_eq_toFinset_card t hfin_t]; omega : 1 < hfin_t.toFinset.card)
  have ha : a ∈ t := hfin_t.mem_toFinset.mp ha'
  have hb : b ∈ t := hfin_t.mem_toFinset.mp hb'
  have hcard : ∀ z ∈ t, (insert x (t \ {z})).ncard = k := fun z hz ↦ by
    have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hz) hfin_t
    rw [Set.ncard_singleton, htc] at hadd
    rw [Set.ncard_insert_of_notMem (s := t \ {z}) (fun h ↦ (htU h.1).2 rfl) hfin_t.sdiff]; omega
  refine ⟨insert x (t \ {a}), insert x (t \ {b}),
    Set.insert_subset hx ((Set.sdiff_subset.trans htU).trans Set.sdiff_subset), hcard a ha,
    Set.mem_insert x _,
    Set.insert_subset hx ((Set.sdiff_subset.trans htU).trans Set.sdiff_subset), hcard b hb,
    Set.mem_insert x _, fun heq ↦ ?_⟩
  have ha2 : a ∈ insert x (t \ {b}) := Set.mem_insert_of_mem x ⟨ha, hab⟩
  rw [← heq] at ha2; rcases ha2 with rfl | ⟨_, hna⟩
  · exact (htU ha).2 rfl
  · exact hna rfl

private noncomputable def isoImageOfInjOn' (G : Hypergraph V₁) (f : V₁ → V₂)
    (hf : Set.InjOn f V(G)) : G.Iso (G.image f) := by
  let g : V(G) → V(G.image f) := fun x ↦ ⟨f x.1, Set.mem_image_of_mem f x.2⟩
  let eqv := Equiv.ofBijective g ⟨fun x y h ↦ Subtype.ext (hf x.2 y.2 (congrArg Subtype.val h)),
    fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have hmap : ∀ s ⊆ V(G), Hypergraph.mapSet eqv s = f '' s := fun s hs ↦ Set.ext fun y ↦ by
    simp only [Hypergraph.mem_mapSet_iff, Set.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x.1, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hs hx⟩, hx, hxy⟩⟩
  refine Iso.ofBijectiveEdges eqv (fun e he ↦ ?_) (fun e' he' ↦ ?_)
  · rw [hmap e (G.subset_vertexSet_of_mem_edgeSet he)]; exact Set.mem_image_of_mem _ he
  · rcases he' with ⟨e, he, rfl⟩
    have hsub := G.subset_vertexSet_of_mem_edgeSet he
    rw [← hmap e hsub, Hypergraph.mapSet_symm_mapSet eqv hsub]; exact he

private lemma finite_and_ncard_inr_leaves (k n p : ℕ) (i : Fin p) :
    {q : Fin n ⊕ (Fin p × Fin (k - 1)) | ∃ j : Fin (k - 1), q = Sum.inr (i, j)}.Finite ∧
      {q : Fin n ⊕ (Fin p × Fin (k - 1)) |
        ∃ j : Fin (k - 1), q = Sum.inr (i, j)}.ncard = k - 1 := by
  let g : Fin (k - 1) → Fin n ⊕ (Fin p × Fin (k - 1)) := fun j ↦ Sum.inr (i, j)
  have hg : Function.Injective g := fun _ _ h ↦ (Prod.mk.inj (Sum.inr_injective h)).2
  have heq : {q | ∃ j : Fin (k - 1), q = Sum.inr (i, j)} = g '' Set.univ := by
    ext q; simp [g, eq_comm]
  rw [heq]; exact ⟨Set.finite_univ.image g,
    (Set.ncard_image_of_injective Set.univ hg).trans (by simp [Set.ncard_univ])⟩

end Helpers

/-! ### Complete `k`-graph `𝒦_n^{(k)}` and extremal model `𝒦_{n,p}^{(k)}` -/

section CompleteKGraphAndModel

/-- The complete `k`-graph `𝒦_n^{(k)}` of order `n`, with vertex set `Fin n` and edge set
consisting of all `k`-element subsets of `Fin n`. -/
@[nolint defsWithUnderscore]
def completeKGraph (k n : ℕ) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := {e : Set (Fin n) | e.ncard = k}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma completeKGraph_def (k n : ℕ) :
    V(completeKGraph k n) = Set.univ ∧ E(completeKGraph k n) = {e : Set (Fin n) | e.ncard = k} :=
  ⟨by rfl, by rfl⟩

@[simp] theorem completeKGraph_vertexSet (k n : ℕ) : V(completeKGraph k n) = Set.univ := by rfl

@[simp] theorem completeKGraph_edgeSet (k n : ℕ) :
    E(completeKGraph k n) = {e : Set (Fin n) | e.ncard = k} := by rfl

@[grind =] theorem mem_completeKGraph_edgeSet_iff {k n : ℕ} {e : Set (Fin n)} :
    e ∈ E(completeKGraph k n) ↔ e.ncard = k := Iff.rfl

/-- `completeKGraph k n` is `k`-uniform. -/
theorem isUniform_completeKGraph (k n : ℕ) : (completeKGraph k n).IsUniform k := by
  rw [isUniform_def]; intro e he; exact ⟨Set.toFinite e, he⟩

/-- `completeKGraph k n` is a finite `k`-graph. -/
theorem isKGraph_completeKGraph (k n : ℕ) : IsKGraph k (completeKGraph k n) :=
  isKGraph_iff.mpr ⟨Set.finite_univ, isUniform_completeKGraph k n⟩

/-- The order of `completeKGraph k n` is `n`. -/
@[simp] theorem completeKGraph_order (k n : ℕ) : (completeKGraph k n).order = n := by
  rw [order_def, completeKGraph_vertexSet, Set.ncard_univ, Nat.card_fin]

/-- For `2 ≤ k` and `k ≤ n`, `completeKGraph k n` is connected. -/
theorem completeKGraph_isConnected {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    (completeKGraph k n).IsConnected := by
  refine ⟨⟨⟨0, by omega⟩, Set.mem_univ _⟩, fun x _ y _ ↦ ?_⟩
  obtain ⟨s, _, hsc, hxs, hys⟩ := exists_kSubset_containing_pair
    (U := (Set.univ : Set (Fin n))) Set.finite_univ hk (by simpa [Set.ncard_univ])
    (Set.mem_univ x) (Set.mem_univ y)
  exact VertReachable.of_mem_edgeSet (mem_completeKGraph_edgeSet_iff.mpr hsc) hxs hys

/-- The `i`-th pendant hyperedge of `completeKGraphStar k n p` (for `0 < n`), attaching `k - 1`
leaves `Sum.inr (i, j)` to the root vertex `Sum.inl ⟨0, hn⟩`. -/
@[nolint defsWithUnderscore]
def completeKGraphStarEdge (k n p : ℕ) (hn : 0 < n) (i : Fin p) :
    Set (Fin n ⊕ (Fin p × Fin (k - 1))) :=
  insert (Sum.inl ⟨0, hn⟩) {q | ∃ j : Fin (k - 1), q = Sum.inr (i, j)}

lemma completeKGraphStarEdge_def (k n p : ℕ) (hn : 0 < n) (i : Fin p) :
    completeKGraphStarEdge k n p hn i =
      insert (Sum.inl ⟨0, hn⟩) {q | ∃ j : Fin (k - 1), q = Sum.inr (i, j)} := by rfl

@[simp] theorem mem_completeKGraphStarEdge_inl (k n p : ℕ) (hn : 0 < n) (i : Fin p) (x : Fin n) :
    Sum.inl x ∈ completeKGraphStarEdge k n p hn i ↔ x = ⟨0, hn⟩ := by
  rw [completeKGraphStarEdge_def]; simp

@[simp, grind =] theorem mem_completeKGraphStarEdge_inr (k n p : ℕ) (hn : 0 < n)
    (i i' : Fin p) (j : Fin (k - 1)) :
    Sum.inr (i', j) ∈ completeKGraphStarEdge k n p hn i ↔ i' = i := by
  rw [completeKGraphStarEdge_def]; simp [eq_comm]

theorem completeKGraphStarEdge_injective {k : ℕ} (hk : 2 ≤ k) (n p : ℕ) (hn : 0 < n) :
    Function.Injective (completeKGraphStarEdge k n p hn) := fun i₁ i₂ heq ↦
  (mem_completeKGraphStarEdge_inr k n p hn i₂ i₁ ⟨0, by omega⟩).mp
    (heq ▸ (mem_completeKGraphStarEdge_inr k n p hn i₁ i₁ ⟨0, by omega⟩).mpr rfl)

/-- The extremal `k`-graph `𝒦_{n,p}^{(k)} = 𝒦_n^{(k)}(u) * 𝒮_p^{(k)}(v)`, formed from a complete
`k`-graph on `Fin n` and `p` pendant hyperedges attached at `Sum.inl ⟨0, _⟩`. -/
@[nolint defsWithUnderscore]
def completeKGraphStar (k n p : ℕ) : Hypergraph (Fin n ⊕ (Fin p × Fin (k - 1))) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ s : Set (Fin n), s.ncard = k ∧ e = Sum.inl '' s} ∪
    {e | ∃ (hn : 0 < n) (i : Fin p), e = completeKGraphStarEdge k n p hn i}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma completeKGraphStar_def (k n p : ℕ) :
    V(completeKGraphStar k n p) = Set.univ ∧
      E(completeKGraphStar k n p) =
        {e | ∃ s : Set (Fin n), s.ncard = k ∧ e = Sum.inl '' s} ∪
          {e | ∃ (hn : 0 < n) (i : Fin p), e = completeKGraphStarEdge k n p hn i} :=
  ⟨by rfl, by rfl⟩

@[simp] theorem completeKGraphStar_vertexSet (k n p : ℕ) :
    V(completeKGraphStar k n p) = Set.univ := by rfl

@[simp] theorem completeKGraphStar_edgeSet (k n p : ℕ) :
    E(completeKGraphStar k n p) =
      {e | ∃ s : Set (Fin n), s.ncard = k ∧ e = Sum.inl '' s} ∪
        {e | ∃ (hn : 0 < n) (i : Fin p), e = completeKGraphStarEdge k n p hn i} := by rfl

@[grind =] theorem mem_completeKGraphStar_edgeSet_iff {k n p : ℕ}
    {e : Set (Fin n ⊕ (Fin p × Fin (k - 1)))} :
    e ∈ E(completeKGraphStar k n p) ↔
      (∃ s : Set (Fin n), s.ncard = k ∧ e = Sum.inl '' s) ∨
        (∃ (hn : 0 < n) (i : Fin p), e = completeKGraphStarEdge k n p hn i) := Iff.rfl

/-- The order of `completeKGraphStar k n p` is `n + p * (k - 1)`. -/
@[simp] theorem completeKGraphStar_order (k n p : ℕ) :
    (completeKGraphStar k n p).order = n + p * (k - 1) := by
  rw [order_def, completeKGraphStar_vertexSet, Set.ncard_univ, Nat.card_sum, Nat.card_prod,
    Nat.card_fin, Nat.card_fin, Nat.card_fin]

/-- For `1 ≤ k`, `completeKGraphStar k n p` is `k`-uniform. -/
theorem isUniform_completeKGraphStar {k : ℕ} (hk : 1 ≤ k) (n p : ℕ) :
    (completeKGraphStar k n p).IsUniform k := by
  rw [isUniform_def]; intro e he
  rcases mem_completeKGraphStar_edgeSet_iff.mp he with ⟨s, hsc, rfl⟩ | ⟨hn, i, rfl⟩
  · exact ⟨(Set.toFinite s).image _,
      (Set.ncard_image_of_injective s Sum.inl_injective).trans hsc⟩
  · obtain ⟨hfin, hcard⟩ := finite_and_ncard_inr_leaves k n p i
    refine ⟨by rw [completeKGraphStarEdge_def]; exact hfin.insert _, ?_⟩
    rw [completeKGraphStarEdge_def, Set.ncard_insert_of_notMem (by rintro ⟨_, h⟩; cases h) hfin,
      hcard]
    omega

/-- For `1 ≤ k`, `completeKGraphStar k n p` is a finite `k`-graph. -/
theorem isKGraph_completeKGraphStar {k : ℕ} (hk : 1 ≤ k) (n p : ℕ) :
    IsKGraph k (completeKGraphStar k n p) :=
  isKGraph_iff.mpr ⟨Set.finite_univ, isUniform_completeKGraphStar hk n p⟩

/-- For `2 ≤ k` and `k ≤ n`, `completeKGraphStar k n p` is connected. -/
theorem completeKGraphStar_isConnected {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (p : ℕ) :
    (completeKGraphStar k n p).IsConnected := by
  have hn0 : 0 < n := by omega
  let r₀ : Fin n ⊕ (Fin p × Fin (k - 1)) := Sum.inl ⟨0, hn0⟩
  have hreach : ∀ z : Fin n ⊕ (Fin p × Fin (k - 1)),
      (completeKGraphStar k n p).VertReachable r₀ z := by
    rintro (x | ⟨i, j⟩)
    · obtain ⟨s, _, hsc, h0s, hxs⟩ := exists_kSubset_containing_pair
        (U := (Set.univ : Set (Fin n))) Set.finite_univ hk (by simpa [Set.ncard_univ])
        (Set.mem_univ ⟨0, hn0⟩) (Set.mem_univ x)
      exact VertReachable.of_mem_edgeSet
        (mem_completeKGraphStar_edgeSet_iff.mpr (Or.inl ⟨s, hsc, rfl⟩))
        (Set.mem_image_of_mem _ h0s) (Set.mem_image_of_mem _ hxs)
    · exact VertReachable.of_mem_edgeSet
        (mem_completeKGraphStar_edgeSet_iff.mpr (Or.inr ⟨hn0, i, rfl⟩))
        ((mem_completeKGraphStarEdge_inl k n p hn0 i _).mpr rfl)
        ((mem_completeKGraphStarEdge_inr k n p hn0 i i j).mpr rfl)
  exact ⟨⟨r₀, Set.mem_univ _⟩, fun x _ y _ ↦ (hreach x).symm.trans (hreach y)⟩

/-- Uniqueness up to isomorphism of `𝒦_{n,p}^{(k)}`: for any `G ≃ completeKGraph k n` and
`S ≃ kStar k p` on disjoint vertex sets, with `u ∈ V(G)` and `v ∈ V(S)` corresponding to the
center of `kStar k p`, the coalescence `G(u) * S(v)` is isomorphic to `completeKGraphStar k n p`. -/
theorem completeKGraphStar_iso_of_coalesce {k n p : ℕ} {G S : Hypergraph V}
    (hd : Disjoint V(G) V(S)) {u v : V} (hu : u ∈ V(G)) (hv : v ∈ V(S))
    (φG : G.Iso (completeKGraph k n)) (φS : S.Iso (kStar k p))
    (hcenter : (φS.toEquiv ⟨v, hv⟩).1 = kStarCenter k p) :
    Nonempty ((coalesce G u S v).Iso (completeKGraphStar k n p)) := by
  classical
  let u₀ : Fin n := (φG.toEquiv ⟨u, hu⟩).1
  have hn : 0 < n := Nat.zero_lt_of_lt u₀.isLt
  let σ : Fin n ≃ Fin n := Equiv.swap u₀ ⟨0, hn⟩
  have hV_coal : V(coalesce G u S v) = V(G) ∪ (V(S) \ {v}) := coalesce_vertexSet_of_mem hu S v
  have hmemS : ∀ z : Unit ⊕ (Fin p × Fin (k - 1)), z ∈ V(kStar k p) :=
    fun _ ↦ kStar_vertexSet k p ▸ Set.mem_univ _
  have hnot_v : ∀ ij : Fin p × Fin (k - 1),
      (φS.toEquiv.symm ⟨Sum.inr ij, hmemS _⟩).1 ≠ v := fun ij h ↦ by
    have h1 : (φS.toEquiv (φS.toEquiv.symm ⟨Sum.inr ij, hmemS _⟩)).1 = Sum.inr ij := by simp
    have h2 : φS.toEquiv.symm ⟨Sum.inr ij, hmemS _⟩ = ⟨v, hv⟩ := Subtype.ext h
    rw [h2, hcenter, kStar_center_def] at h1; cases h1
  have hu_eq : (φG.toEquiv.symm ⟨σ ⟨0, hn⟩, Set.mem_univ _⟩).1 = u := by
    have hsub : (⟨σ ⟨0, hn⟩, Set.mem_univ _⟩ : V(completeKGraph k n)) = φG.toEquiv ⟨u, hu⟩ :=
      Subtype.ext (Equiv.swap_apply_right u₀ ⟨0, hn⟩)
    exact congrArg Subtype.val (hsub ▸ φG.toEquiv.symm_apply_apply ⟨u, hu⟩)
  let fwd : V(completeKGraphStar k n p) → V(coalesce G u S v) := fun y ↦ match y.1 with
    | Sum.inl a => ⟨(φG.toEquiv.symm ⟨σ a, Set.mem_univ _⟩).1,
        hV_coal ▸ Or.inl (φG.toEquiv.symm ⟨σ a, Set.mem_univ _⟩).2⟩
    | Sum.inr ij => ⟨(φS.toEquiv.symm ⟨Sum.inr ij, hmemS _⟩).1,
        hV_coal ▸ Or.inr ⟨(φS.toEquiv.symm ⟨Sum.inr ij, hmemS _⟩).2, hnot_v ij⟩⟩
  have hbij : Function.Bijective fwd := ⟨by
    rintro ⟨a₁ | ij₁, _⟩ ⟨a₂ | ij₂, _⟩ heq
    all_goals have hval := congrArg Subtype.val heq; dsimp [fwd] at hval
    · exact Subtype.ext (congrArg Sum.inl
        (σ.injective (congrArg Subtype.val (φG.toEquiv.symm.injective (Subtype.ext hval)))))
    · exact (Set.disjoint_left.mp hd (φG.toEquiv.symm ⟨σ a₁, Set.mem_univ _⟩).2
        (hval ▸ (φS.toEquiv.symm ⟨Sum.inr ij₂, hmemS _⟩).2)).elim
    · exact (Set.disjoint_left.mp hd (φG.toEquiv.symm ⟨σ a₂, Set.mem_univ _⟩).2
        (hval.symm ▸ (φS.toEquiv.symm ⟨Sum.inr ij₁, hmemS _⟩).2)).elim
    · exact Subtype.ext (congrArg Sum.inr
        (Sum.inr_injective (congrArg Subtype.val (φS.toEquiv.symm.injective (Subtype.ext hval)))))
    , by
    rintro ⟨x, hx⟩
    rcases (hV_coal ▸ hx : x ∈ V(G) ∪ (V(S) \ {v})) with hxG | ⟨hxS, hxv⟩
    · refine ⟨⟨Sum.inl (σ (φG.toEquiv ⟨x, hxG⟩).1), Set.mem_univ _⟩, Subtype.ext ?_⟩
      change (φG.toEquiv.symm ⟨σ (σ (φG.toEquiv ⟨x, hxG⟩).1), Set.mem_univ _⟩).1 = x
      simp only [σ, Equiv.swap_apply_self]
      exact congrArg Subtype.val (φG.toEquiv.symm_apply_apply ⟨x, hxG⟩)
    · cases hq : (φS.toEquiv ⟨x, hxS⟩).1 with
      | inl u' =>
        cases u'
        have hsub : φS.toEquiv ⟨x, hxS⟩ = φS.toEquiv ⟨v, hv⟩ :=
          Subtype.ext (hq.trans (hcenter.trans (kStar_center_def k p)).symm)
        exact (hxv (congrArg Subtype.val (φS.toEquiv.injective hsub))).elim
      | inr ij =>
        refine ⟨⟨Sum.inr ij, Set.mem_univ _⟩, Subtype.ext ?_⟩
        change (φS.toEquiv.symm ⟨Sum.inr ij, hmemS _⟩).1 = x
        have hsub : φS.toEquiv ⟨x, hxS⟩ = ⟨Sum.inr ij, hmemS _⟩ := Subtype.ext hq
        exact congrArg Subtype.val
          ((congrArg φS.toEquiv.symm hsub).symm.trans (φS.toEquiv.symm_apply_apply ⟨x, hxS⟩))⟩
  let eqv : V(completeKGraphStar k n p) ≃ V(coalesce G u S v) := Equiv.ofBijective fwd hbij
  have hmap_inl : ∀ s : Set (Fin n),
      Hypergraph.mapSet eqv (Sum.inl '' s) = φG.symm.mapSet (σ '' s) := fun s ↦ by
    ext x; simp only [Hypergraph.mem_mapSet_iff, Set.mem_image, φG.symm.mem_mapSet_iff]; constructor
    · rintro ⟨⟨a | ij, _⟩, ⟨b, hbs, hab⟩, rfl⟩
      · obtain rfl := Sum.inl_injective hab
        refine ⟨(φG.toEquiv.symm ⟨σ b, Set.mem_univ _⟩).2, b, hbs, ?_⟩
        change σ b = (φG.toEquiv (φG.toEquiv.symm ⟨σ b, Set.mem_univ _⟩)).1
        rw [φG.toEquiv.apply_symm_apply]
      · cases hab
    · rintro ⟨hxG, b, hbs, hb⟩
      refine ⟨⟨Sum.inl b, Set.mem_univ _⟩, ⟨b, hbs, rfl⟩, ?_⟩
      change (φG.toEquiv.symm ⟨σ b, Set.mem_univ _⟩).1 = x
      have hsub : (⟨σ b, Set.mem_univ _⟩ : V(completeKGraph k n)) = φG.toEquiv ⟨x, hxG⟩ :=
        Subtype.ext hb
      exact congrArg Subtype.val (hsub ▸ φG.toEquiv.symm_apply_apply ⟨x, hxG⟩)
  have hmap_pend : ∀ i : Fin p, Hypergraph.mapSet eqv (completeKGraphStarEdge k n p hn i) =
      coalesceMap u v '' φS.symm.mapSet (kStarEdge k p i) := fun i ↦ by
    ext x; simp only [Hypergraph.mem_mapSet_iff, Set.mem_image, φS.symm.mem_mapSet_iff]; constructor
    · rintro ⟨⟨a | ⟨i', j⟩, _⟩, hy, rfl⟩
      · obtain rfl := (mem_completeKGraphStarEdge_inl k n p hn i a).mp hy
        refine ⟨v, ⟨hv, ?_⟩, (coalesceMap_self u v).trans hu_eq.symm⟩
        change (φS.toEquiv ⟨v, hv⟩).1 ∈ kStarEdge k p i
        rw [hcenter]; exact kStar_center_mem_kStarEdge k p i
      · obtain rfl := (mem_completeKGraphStarEdge_inr k n p hn i i' j).mp hy
        refine ⟨(φS.toEquiv.symm ⟨Sum.inr (i', j), hmemS _⟩).1,
          ⟨(φS.toEquiv.symm ⟨Sum.inr (i', j), hmemS _⟩).2, ?_⟩, coalesceMap_of_ne (hnot_v _)⟩
        change (φS.toEquiv (φS.toEquiv.symm ⟨Sum.inr (i', j), hmemS _⟩)).1 ∈ kStarEdge k p i'
        rw [φS.toEquiv.apply_symm_apply]; exact (mem_kStarEdge_inr k p i' i' j).mpr rfl
    · rintro ⟨w, ⟨hwS, hwe⟩, rfl⟩
      change (φS.toEquiv ⟨w, hwS⟩).1 ∈ kStarEdge k p i at hwe
      cases hq : (φS.toEquiv ⟨w, hwS⟩).1 with
      | inl u' =>
        cases u'
        have hwv : w = v := congrArg Subtype.val (φS.toEquiv.injective
          (Subtype.ext (hq.trans (hcenter.trans (kStar_center_def k p)).symm)))
        rw [hwv, coalesceMap_self]
        exact ⟨⟨Sum.inl ⟨0, hn⟩, Set.mem_univ _⟩,
          (mem_completeKGraphStarEdge_inl k n p hn i _).mpr rfl, hu_eq⟩
      | inr ij =>
        rw [hq] at hwe
        have hw_eq : (φS.toEquiv.symm ⟨Sum.inr ij, hmemS _⟩).1 = w := by
          have hsub : φS.toEquiv ⟨w, hwS⟩ = ⟨Sum.inr ij, hmemS _⟩ := Subtype.ext hq
          exact congrArg Subtype.val
            ((congrArg φS.toEquiv.symm hsub).symm.trans (φS.toEquiv.symm_apply_apply ⟨w, hwS⟩))
        rw [coalesceMap_of_ne (hw_eq ▸ hnot_v ij)]
        exact ⟨⟨Sum.inr ij, Set.mem_univ _⟩,
          (mem_completeKGraphStarEdge_inr k n p hn i ij.1 ij.2).mpr
            ((mem_kStarEdge_inr k p i ij.1 ij.2).mp hwe), hw_eq⟩
  exact ⟨(Iso.ofBijectiveEdges eqv (fun e he ↦ by
    rw [coalesce_edgeSet]
    rcases mem_completeKGraphStar_edgeSet_iff.mp he with ⟨s, hsc, rfl⟩ | ⟨_, i, rfl⟩
    · rw [hmap_inl s]
      exact Or.inl (φG.symm_mapSet_mem_edgeSet (by
        rw [mem_completeKGraph_edgeSet_iff, Set.ncard_image_of_injective s σ.injective]; exact hsc))
    · rw [hmap_pend i]
      exact Or.inr ⟨_, φS.symm_mapSet_mem_edgeSet (mem_kStar_edgeSet_iff.mpr ⟨i, rfl⟩), rfl⟩)
    (fun e he ↦ by
      rw [coalesce_edgeSet] at he
      rcases he with heG | ⟨f, hfS, rfl⟩
      · let s : Set (Fin n) := σ '' φG.mapSet e
        have he_eq : e = φG.symm.mapSet (σ '' s) := by
          have : σ '' s = φG.mapSet e := by simp [s, ← Set.image_comp, σ]
          rw [this, φG.symm_mapSet_mapSet (G.subset_vertexSet_of_mem_edgeSet heG)]
        rw [he_eq, ← hmap_inl s, Hypergraph.mapSet_symm_mapSet eqv (Set.subset_univ _)]
        refine mem_completeKGraphStar_edgeSet_iff.mpr (Or.inl ⟨s, ?_, rfl⟩)
        rw [Set.ncard_image_of_injective _ σ.injective]
        exact mem_completeKGraph_edgeSet_iff.mp (φG.mapSet_mem_edgeSet heG)
      · obtain ⟨i, hi⟩ := mem_kStar_edgeSet_iff.mp (φS.mapSet_mem_edgeSet hfS)
        have hf_eq : f = φS.symm.mapSet (kStarEdge k p i) := by
          rw [hi, φS.symm_mapSet_mapSet (S.subset_vertexSet_of_mem_edgeSet hfS)]
        rw [hf_eq, ← hmap_pend i, Hypergraph.mapSet_symm_mapSet eqv (Set.subset_univ _)]
        exact mem_completeKGraphStar_edgeSet_iff.mpr (Or.inr ⟨hn, i, rfl⟩))).symm⟩

/-- `completeKGraphStar k n p` is isomorphic to the coalescence
`𝒦_n^{(k)}(u) * 𝒮_p^{(k)}(v)` for any vertex `u : Fin n`. -/
theorem completeKGraphStar_iso_coalesce (k n p : ℕ) (u : Fin n) :
    Nonempty ((completeKGraphStar k n p).Iso
      (coalesce ((completeKGraph k n).image Sum.inl) (Sum.inl u)
        ((kStar k p).image Sum.inr) (Sum.inr (kStarCenter k p)))) := by
  let fL : Fin n → Fin n ⊕ (Unit ⊕ (Fin p × Fin (k - 1))) := Sum.inl
  let fR : Unit ⊕ (Fin p × Fin (k - 1)) → Fin n ⊕ (Unit ⊕ (Fin p × Fin (k - 1))) := Sum.inr
  let φG := (isoImageOfInjOn' (completeKGraph k n) fL Sum.inl_injective.injOn).symm
  let φS := (isoImageOfInjOn' (kStar k p) fR Sum.inr_injective.injOn).symm
  have hd : Disjoint V((completeKGraph k n).image fL) V((kStar k p).image fR) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ by cases h1.trans h2.symm
  have hu : fL u ∈ V((completeKGraph k n).image fL) := ⟨u, Set.mem_univ _, rfl⟩
  have hv : fR (kStarCenter k p) ∈ V((kStar k p).image fR) :=
    ⟨kStarCenter k p, kStar_center_mem_vertexSet k p, rfl⟩
  have hcenter : (φS.toEquiv ⟨fR (kStarCenter k p), hv⟩).1 = kStarCenter k p :=
    congrArg Subtype.val
      (φS.symm.toEquiv.symm_apply_apply ⟨kStarCenter k p, kStar_center_mem_vertexSet k p⟩)
  exact (completeKGraphStar_iso_of_coalesce hd hu hv φG φS hcenter).map Iso.symm

end CompleteKGraphAndModel

/-! ### Pendant edges and extremal characterization -/

section PendantEdgesAndExtremal

/-- The set of pendant edges of a `k`-graph `H`. -/
@[nolint defsWithUnderscore]
def pendantEdges (k : ℕ) (H : Hypergraph V) : Set (Set V) :=
  {e ∈ E(H) | IsPendantEdge k H e}

lemma pendantEdges_def (k : ℕ) (H : Hypergraph V) :
    pendantEdges k H = {e ∈ E(H) | IsPendantEdge k H e} := by rfl

@[simp, grind =] theorem mem_pendantEdges_iff {k : ℕ} {H : Hypergraph V} {e : Set V} :
    e ∈ pendantEdges k H ↔ e ∈ E(H) ∧ k - 1 ≤ {v ∈ e | H.degree v = 1}.ncard := by
  rw [pendantEdges_def]; simp

theorem mem_pendantEdges_iff_isPendantEdge {k : ℕ} {H : Hypergraph V} {e : Set V} :
    e ∈ pendantEdges k H ↔ IsPendantEdge k H e :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨(isPendantEdge_iff.mp h).1, h⟩⟩

/-- Hypergraph isomorphisms preserve the number of pendant edges. -/
theorem Iso.pendantEdges_ncard_eq {k : ℕ} {G : Hypergraph V₁} {H : Hypergraph V₂} (φ : G.Iso H) :
    (pendantEdges k G).ncard = (pendantEdges k H).ncard := by
  have heq : pendantEdges k H = φ.mapSet '' pendantEdges k G := by
    ext f; simp only [mem_pendantEdges_iff_isPendantEdge, Set.mem_image]
    constructor
    · intro hf
      have hfE : f ∈ E(H) := (Papers.arxiv_2605_14882.isPendantEdge_iff.mp hf).1
      refine ⟨φ.symm.mapSet f, ?_,
        φ.mapSet_symm_mapSet (H.subset_vertexSet_of_mem_edgeSet hfE)⟩
      exact (Iso.isPendantEdge_iff φ (φ.symm.mapSet_subset_vertexSet _)).mpr
        ((φ.mapSet_symm_mapSet (H.subset_vertexSet_of_mem_edgeSet hfE)).symm ▸ hf)
    · rintro ⟨e, he, rfl⟩
      have heE : e ∈ E(G) := (Papers.arxiv_2605_14882.isPendantEdge_iff.mp he).1
      exact (Iso.isPendantEdge_iff φ (G.subset_vertexSet_of_mem_edgeSet heE)).mp he
  have hinj : Set.InjOn φ.mapSet (pendantEdges k G) := fun e₁ he₁ e₂ he₂ h ↦ by
    rw [← φ.symm_mapSet_mapSet (G.subset_vertexSet_of_mem_edgeSet he₁.1),
      ← φ.symm_mapSet_mapSet (G.subset_vertexSet_of_mem_edgeSet he₂.1), h]
  rw [heq, hinj.ncard_image]

/-- For `2 ≤ k` and `k + 1 ≤ n`, `completeKGraphStar k n p` has exactly `p` pendant edges. -/
theorem pendantEdges_completeKGraphStar_ncard {k n p : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    (pendantEdges k (completeKGraphStar k n p)).ncard = p := by
  have hn0 : 0 < n := by omega
  let G := completeKGraphStar k n p
  have hdeg_inl : ∀ x : Fin n, 2 ≤ G.degree (Sum.inl x) := fun x ↦ by
    obtain ⟨s₁, s₂, _, hs₁c, hxs₁, _, hs₂c, hxs₂, hne⟩ := exists_two_kSubsets_containing
      (U := (Set.univ : Set (Fin n))) Set.finite_univ hk (by simpa [Set.ncard_univ])
      (Set.mem_univ x)
    have hsub : ({Sum.inl '' s₁, Sum.inl '' s₂} :
        Set (Set (Fin n ⊕ (Fin p × Fin (k - 1))))) ⊆ G.incEdges (Sum.inl x) := by
      rintro e (rfl | rfl)
      · exact ⟨Or.inl ⟨s₁, hs₁c, rfl⟩, Set.mem_image_of_mem _ hxs₁⟩
      · exact ⟨Or.inl ⟨s₂, hs₂c, rfl⟩, Set.mem_image_of_mem _ hxs₂⟩
    have hne' : (Sum.inl '' s₁ : Set (Fin n ⊕ (Fin p × Fin (k - 1)))) ≠ Sum.inl '' s₂ :=
      fun h ↦ hne (Set.image_injective.mpr Sum.inl_injective h)
    exact (Set.ncard_pair hne').symm.trans_le
      (Set.ncard_le_ncard hsub (G.finite_incEdges Set.finite_univ _))
  have hdeg_inr : ∀ (i : Fin p) (j : Fin (k - 1)), G.degree (Sum.inr (i, j)) = 1 := fun i j ↦ by
    have heq : G.incEdges (Sum.inr (i, j)) = {completeKGraphStarEdge k n p hn0 i} := by
      ext e; simp only [mem_incEdges_iff, G, mem_completeKGraphStar_edgeSet_iff,
        Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ h ▸ ⟨Or.inr ⟨hn0, i, rfl⟩,
        (mem_completeKGraphStarEdge_inr k n p hn0 i i j).mpr rfl⟩⟩
      rintro ⟨⟨s, _, rfl⟩ | ⟨_, i', rfl⟩, hmem⟩
      · rcases hmem with ⟨_, _, h⟩; cases h
      · rw [(mem_completeKGraphStarEdge_inr k n p hn0 i' i j).mp hmem]
    rw [degree_def, heq, Set.ncard_singleton]
  have hpe : pendantEdges k G = Set.range (completeKGraphStarEdge k n p hn0) := by
    ext e; simp only [mem_pendantEdges_iff, Set.mem_range, G, mem_completeKGraphStar_edgeSet_iff]
    constructor
    · rintro ⟨⟨s, _, rfl⟩ | ⟨_, i, rfl⟩, hcard⟩
      · have hemp : {v ∈ Sum.inl '' s | G.degree v = 1} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨⟨x, _, hxv⟩, hdeg⟩ ↦ by
            have := hxv ▸ hdeg_inl x; omega
        rw [hemp, Set.ncard_empty] at hcard; omega
      · exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨Or.inr ⟨hn0, i, rfl⟩, ?_⟩
      obtain ⟨_, hcard⟩ := finite_and_ncard_inr_leaves k n p i
      have hsub : {q : Fin n ⊕ (Fin p × Fin (k - 1)) | ∃ j : Fin (k - 1), q = Sum.inr (i, j)} ⊆
          {v ∈ completeKGraphStarEdge k n p hn0 i | G.degree v = 1} := by
        rintro _ ⟨j, rfl⟩
        exact ⟨(mem_completeKGraphStarEdge_inr k n p hn0 i i j).mpr rfl, hdeg_inr i j⟩
      have hfin_e := (isUniform_completeKGraphStar (k := k) (by omega) n p).finite_of_mem
        (mem_completeKGraphStar_edgeSet_iff.mpr (Or.inr ⟨hn0, i, rfl⟩))
      exact hcard.symm.trans_le (Set.ncard_le_ncard hsub (hfin_e.subset fun _ ⟨h, _⟩ ↦ h))
  rw [hpe, Set.ncard_range_of_injective (completeKGraphStarEdge_injective hk n p hn0), Nat.card_fin]

/-! #### Semi-complete pendant hypergraphs (Steps 1 and 2 of Theorem 5.1) -/

private def semiComplete (k : ℕ) {p : ℕ} (U : Set V) (L : Fin p → Set V) (r : Fin p → V)
    (hr : ∀ i, r i ∈ U) : Hypergraph V where
  vertexSet := U ∪ ⋃ i : Fin p, L i
  edgeSet := {s : Set V | s ⊆ U ∧ s.ncard = k} ∪ Set.range (fun i ↦ insert (r i) (L i))
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e (⟨heU, _⟩ | ⟨i, rfl⟩)
    · exact heU.trans Set.subset_union_left
    · exact Set.insert_subset (Or.inl (hr i))
        ((Set.subset_iUnion L i).trans Set.subset_union_right)

private lemma isKGraph_semiComplete {k p : ℕ} (hk : 1 ≤ k) {U : Set V} (hU : U.Finite)
    {L : Fin p → Set V} (hLf : ∀ i, (L i).Finite) (hLc : ∀ i, (L i).ncard = k - 1)
    (hLU : ∀ i, Disjoint (L i) U) {r : Fin p → V} (hr : ∀ i, r i ∈ U) :
    IsKGraph k (semiComplete k U L r hr) := by
  refine isKGraph_iff.mpr ⟨hU.union (Set.finite_iUnion hLf), ?_⟩
  rw [isUniform_def]
  rintro e (⟨heU, hec⟩ | ⟨i, rfl⟩)
  · exact ⟨hU.subset heU, hec⟩
  · have hri : r i ∉ L i := fun h ↦ Set.disjoint_left.mp (hLU i) h (hr i)
    refine ⟨(hLf i).insert _, ?_⟩
    rw [Set.ncard_insert_of_notMem hri (hLf i), hLc i]; omega

private lemma isConnected_semiComplete {k p : ℕ} (hk : 2 ≤ k) {U : Set V} (hU : U.Finite)
    (hUk : k ≤ U.ncard) {L : Fin p → Set V} {r : Fin p → V} (hr : ∀ i, r i ∈ U) :
    (semiComplete k U L r hr).IsConnected := by
  have hUne : U.Nonempty := (Set.ncard_pos hU).mp (by omega)
  obtain ⟨u₀, hu₀⟩ := hUne
  let K := semiComplete k U L r hr
  have hreachU : ∀ x ∈ U, K.VertReachable u₀ x := fun x hx ↦ by
    obtain ⟨s, hsU, hsc, hu₀s, hxs⟩ := exists_kSubset_containing_pair hU hk hUk hu₀ hx
    exact VertReachable.of_mem_edgeSet (Or.inl ⟨hsU, hsc⟩) hu₀s hxs
  have hreach : ∀ x ∈ V(K), K.VertReachable u₀ x := fun x hx ↦ by
    rcases hx with hxU | hxW
    · exact hreachU x hxU
    · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxW
      exact (hreachU (r i) (hr i)).trans
        (VertReachable.of_mem_edgeSet (Or.inr ⟨i, rfl⟩)
          (Set.mem_insert (r i) (L i)) (Set.mem_insert_of_mem (r i) hxi))
  exact ⟨⟨u₀, Or.inl hu₀⟩, fun x hx y hy ↦ (hreach x hx).symm.trans (hreach y hy)⟩

private lemma semiComplete_edge_unique_of_mem_leaf {k p : ℕ} {U : Set V} {L : Fin p → Set V}
    (hLU : ∀ i, Disjoint (L i) U) (hLL : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    {r : Fin p → V} (hr : ∀ i, r i ∈ U) {i : Fin p} {x : V} (hx : x ∈ L i)
    {f : Set V} (hf : f ∈ E(semiComplete k U L r hr)) (hxf : x ∈ f) :
    f = insert (r i) (L i) := by
  rcases hf with ⟨hfU, _⟩ | ⟨j, rfl⟩
  · exact (Set.disjoint_left.mp (hLU i) hx (hfU hxf)).elim
  · rcases hxf with rfl | hxj
    · exact (Set.disjoint_left.mp (hLU i) hx (hr j)).elim
    · have hij : i = j := by_contra fun hne ↦ Set.disjoint_left.mp (hLL i j hne) hx hxj
      rw [hij]

private lemma shiftHypergraph_semiComplete {k p : ℕ} (hk : 2 ≤ k) {U : Set V} (hU : U.Finite)
    {L : Fin p → Set V} (hLf : ∀ i, (L i).Finite) (hLc : ∀ i, (L i).ncard = k - 1)
    (hLU : ∀ i, Disjoint (L i) U) (hLL : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    {r : Fin p → V} (hr : ∀ i, r i ∈ U) {u v : V} (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v) :
    let r' : Fin p → V := fun i ↦ by classical exact if r i = v then u else r i
    have hr' : ∀ i, r' i ∈ U := fun i ↦ by classical dsimp [r']; split_ifs; exacts [huU, hr i]
    shiftHypergraph (semiComplete k U L r hr) u v = semiComplete k U L r' hr' := by
  classical
  intro r' hr'; let K := semiComplete k U L r hr
  have hshift_U : ∀ s : Set V, s ⊆ U → s.ncard = k → shiftEdge K u v s = s := fun s hsU hsc ↦ by
    rw [shiftEdge_def]; split_ifs with h
    · exfalso; obtain ⟨_, hvs, hus, hnot⟩ := h; have hfs : s.Finite := hU.subset hsU
      have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hvs) hfs
      rw [Set.ncard_singleton, hsc] at hadd
      refine hnot (Or.inl ⟨Set.union_subset (Set.sdiff_subset.trans hsU)
        (Set.singleton_subset_iff.mpr huU), ?_⟩)
      rw [Set.union_singleton, Set.ncard_insert_of_notMem (s := s \ {v})
        (fun h' ↦ hus h'.1) hfs.sdiff]; omega
    · rfl
  have hshift_pend : ∀ i : Fin p,
      shiftEdge K u v (insert (r i) (L i)) = insert (r' i) (L i) := fun i ↦ by
    by_cases hrv : r i = v
    · have hri' : r' i = u := by simp [r', hrv]
      rw [hri']
      have hu_not : u ∉ insert (r i) (L i) := by
        rintro (h | h); exacts [huv (h.trans hrv), Set.disjoint_left.mp (hLU i) h huU]
      have hrepl : (insert (r i) (L i) \ {v}) ∪ {u} = insert u (L i) := by
        rw [hrv, Set.insert_sdiff_self_of_notMem (fun h ↦ Set.disjoint_left.mp (hLU i) h hvU),
          Set.union_singleton]
      have hnotE : (insert (r i) (L i) \ {v}) ∪ {u} ∉ E(K) := fun hmem ↦ by
        rw [hrepl] at hmem
        obtain ⟨x, hxL⟩ := (Set.ncard_pos (hLf i)).mp (by rw [hLc i]; omega)
        have heq := semiComplete_edge_unique_of_mem_leaf hLU hLL hr hxL hmem
          (Set.mem_insert_of_mem u hxL)
        exact hu_not (heq ▸ Set.mem_insert u (L i))
      rw [shiftEdge_def]; split_ifs with h
      · exact hrepl
      · exact (h ⟨Or.inl huU, hrv ▸ Set.mem_insert _ _, hu_not, hnotE⟩).elim
    · have hri' : r' i = r i := by simp [r', hrv]
      rw [hri']; refine shiftEdge_of_notMem_right ?_
      rintro (h | h); exacts [hrv h.symm, Set.disjoint_left.mp (hLU i) h hvU]
  ext x
  · simp [shiftHypergraph_vertexSet, semiComplete]
  · simp only [mem_shiftHypergraph_edgeSet]; constructor
    · rintro ⟨g, ⟨hgU, hgc⟩ | ⟨i, rfl⟩, rfl⟩
      · rw [hshift_U g hgU hgc]; exact Or.inl ⟨hgU, hgc⟩
      · rw [hshift_pend i]; exact Or.inr ⟨i, rfl⟩
    · rintro (⟨hxU, hxc⟩ | ⟨i, rfl⟩)
      · exact ⟨x, Or.inl ⟨hxU, hxc⟩, hshift_U x hxU hxc⟩
      · exact ⟨insert (r i) (L i), Or.inr ⟨i, rfl⟩, hshift_pend i⟩

private lemma largestMatchingRoot_lt_semiComplete_shift {k p : ℕ} (hk : 2 ≤ k) {U : Set V}
    (hU : U.Finite) (hUk : k ≤ U.ncard) {L : Fin p → Set V} (hLf : ∀ i, (L i).Finite)
    (hLc : ∀ i, (L i).ncard = k - 1) (hLU : ∀ i, Disjoint (L i) U)
    (hLL : ∀ i j, i ≠ j → Disjoint (L i) (L j)) {r : Fin p → V} (hr : ∀ i, r i ∈ U)
    {i_s i_t : Fin p} (hne : r i_s ≠ r i_t) :
    let r' : Fin p → V := fun i ↦ by classical exact if r i = r i_t then r i_s else r i
    have hr' : ∀ i, r' i ∈ U := fun i ↦ by classical dsimp [r']; split_ifs <;> exact hr _
    largestMatchingRoot k (semiComplete k U L r hr) <
      largestMatchingRoot k (semiComplete k U L r' hr') := by
  classical
  intro r' hr'; let K := semiComplete k U L r hr
  rw [← shiftHypergraph_semiComplete hk hU hLf hLc hLU hLL hr (hr i_s) (hr i_t) hne]
  have hdisj : Disjoint (insert (r i_s) (L i_s)) (insert (r i_t) (L i_t)) := by
    rw [Set.disjoint_left]; rintro z (rfl | hzL) (hzv | hzL')
    · exact hne hzv
    · exact Set.disjoint_left.mp (hLU i_t) hzL' (hr i_s)
    · exact Set.disjoint_left.mp (hLU i_s) hzL (hzv ▸ hr i_t)
    · exact Set.disjoint_left.mp (hLL i_s i_t (fun h ↦ hne (congrArg r h))) hzL hzL'
  have hpartner : ∀ {j : Fin p} {b : V}, b ∈ U → r j ≠ b →
      (insert (r j) (L j) \ {r j}) ∪ {b} ∉ E(K) := fun {j b} hbU hab hmem ↦ by
    rw [Set.insert_sdiff_self_of_notMem (fun h ↦ Set.disjoint_left.mp (hLU j) h (hr j)),
      Set.union_singleton] at hmem
    obtain ⟨x, hxL⟩ := (Set.ncard_pos (hLf j)).mp (by rw [hLc j]; omega)
    have heq := semiComplete_edge_unique_of_mem_leaf hLU hLL hr hxL hmem
      (Set.mem_insert_of_mem b hxL)
    rcases (heq ▸ Set.mem_insert b (L j)) with h | h
    · exact hab h.symm
    · exact Set.disjoint_left.mp (hLU j) h hbU
  exact largestMatchingRoot_lt_shiftHypergraph_of_disjoint_edges hk
    (isKGraph_semiComplete (by omega) hU hLf hLc hLU hr) (isConnected_semiComplete hk hU hUk hr)
    (Or.inl (hr i_s)) (Or.inl (hr i_t)) ⟨Or.inr ⟨i_s, rfl⟩, Set.mem_insert _ _⟩
    ⟨Or.inr ⟨i_t, rfl⟩, Set.mem_insert _ _⟩ hdisj
    (hpartner (hr i_t) hne) (hpartner (hr i_s) hne.symm)

private lemma semiComplete_iso_completeKGraphStar {k p : ℕ} (hp : 1 ≤ p) {U : Set V}
    (hU : U.Finite) (hUk : 1 ≤ U.ncard) {L : Fin p → Set V} (hLf : ∀ i, (L i).Finite)
    (hLc : ∀ i, (L i).ncard = k - 1) (hLU : ∀ i, Disjoint (L i) U)
    (hLL : ∀ i j, i ≠ j → Disjoint (L i) (L j)) {r : Fin p → V} (hr : ∀ i, r i ∈ U)
    (hconst : ∀ i j, r i = r j) :
    Nonempty ((semiComplete k U L r hr).Iso (completeKGraphStar k U.ncard p)) := by
  classical
  let m := U.ncard; have hm : 0 < m := by omega
  let i₀ : Fin p := ⟨0, by omega⟩; let v₀ : V := r i₀
  have hreq : ∀ i : Fin p, r i = v₀ := fun i ↦ hconst i i₀
  let eU₀ : ↥U ≃ Fin m := Classical.choice (equivFin_of_ncard hU rfl)
  let eU : ↥U ≃ Fin m := eU₀.trans (Equiv.swap (eU₀ ⟨v₀, hr i₀⟩) ⟨0, hm⟩)
  have heU0 : (eU.symm ⟨0, hm⟩).1 = v₀ := by
    have h : eU ⟨v₀, hr i₀⟩ = ⟨0, hm⟩ := by simp [eU]
    rw [← h, eU.symm_apply_apply]
  let eL : ∀ i : Fin p, ↥(L i) ≃ Fin (k - 1) :=
    fun i ↦ Classical.choice (equivFin_of_ncard (hLf i) (hLc i))
  let K := semiComplete k U L r hr
  let fwd : V(completeKGraphStar k m p) → V(K) := fun y ↦ match y.1 with
    | Sum.inl a => ⟨(eU.symm a).1, Or.inl (eU.symm a).2⟩
    | Sum.inr (i, j) => ⟨((eL i).symm j).1, Or.inr (Set.mem_iUnion.mpr ⟨i, ((eL i).symm j).2⟩)⟩
  have hbij : Function.Bijective fwd := ⟨by
    rintro ⟨a₁ | ⟨i₁, j₁⟩, _⟩ ⟨a₂ | ⟨i₂, j₂⟩, _⟩ heq
    all_goals have hval := congrArg Subtype.val heq; dsimp [fwd] at hval
    · exact Subtype.ext (congrArg Sum.inl (eU.symm.injective (Subtype.ext hval)))
    · exact (Set.disjoint_left.mp (hLU i₂) ((eL i₂).symm j₂).2 (hval ▸ (eU.symm a₁).2)).elim
    · exact (Set.disjoint_left.mp (hLU i₁) ((eL i₁).symm j₁).2 (hval ▸ (eU.symm a₂).2)).elim
    · obtain rfl : i₁ = i₂ := by_contra fun hne ↦
        Set.disjoint_left.mp (hLL i₁ i₂ hne) ((eL i₁).symm j₁).2 (hval ▸ ((eL i₂).symm j₂).2)
      exact Subtype.ext (congrArg (fun j ↦ Sum.inr (i₁, j))
        ((eL i₁).symm.injective (Subtype.ext hval)))
    , by
    rintro ⟨x, hxU | hxW⟩
    · refine ⟨⟨Sum.inl (eU ⟨x, hxU⟩), Set.mem_univ _⟩, Subtype.ext ?_⟩
      change (eU.symm (eU ⟨x, hxU⟩)).1 = x; exact congrArg Subtype.val (eU.symm_apply_apply _)
    · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxW
      refine ⟨⟨Sum.inr (i, eL i ⟨x, hxi⟩), Set.mem_univ _⟩, Subtype.ext ?_⟩
      change ((eL i).symm (eL i ⟨x, hxi⟩)).1 = x
      exact congrArg Subtype.val ((eL i).symm_apply_apply _)⟩
  let eqv : V(completeKGraphStar k m p) ≃ V(K) := Equiv.ofBijective fwd hbij
  have hmap_inl : ∀ s : Set (Fin m),
      Hypergraph.mapSet eqv (Sum.inl '' s) = (fun a ↦ (eU.symm a).1) '' s := fun s ↦ by
    ext x; simp only [Hypergraph.mem_mapSet_iff, Set.mem_image]; constructor
    · rintro ⟨⟨a | ⟨_, _⟩, _⟩, ⟨b, hbs, hab⟩, rfl⟩
      · exact ⟨a, Sum.inl_injective hab ▸ hbs, rfl⟩
      · cases hab
    · exact fun ⟨a, has, hax⟩ ↦ ⟨⟨Sum.inl a, Set.mem_univ _⟩, ⟨a, has, rfl⟩, hax⟩
  have hmap_pend : ∀ i : Fin p,
      Hypergraph.mapSet eqv (completeKGraphStarEdge k m p hm i) = insert (r i) (L i) := fun i ↦ by
    ext x; simp only [Hypergraph.mem_mapSet_iff, Set.mem_insert_iff]; constructor
    · rintro ⟨⟨a | ⟨i', j⟩, _⟩, hy, rfl⟩
      · obtain rfl := (mem_completeKGraphStarEdge_inl k m p hm i a).mp hy
        exact Or.inl (heU0.trans (hreq i).symm)
      · obtain rfl := (mem_completeKGraphStarEdge_inr k m p hm i i' j).mp hy
        exact Or.inr ((eL i').symm j).2
    · rintro (rfl | hxL)
      · exact ⟨⟨Sum.inl ⟨0, hm⟩, Set.mem_univ _⟩,
          (mem_completeKGraphStarEdge_inl k m p hm i _).mpr rfl, heU0.trans (hreq i).symm⟩
      · exact ⟨⟨Sum.inr (i, eL i ⟨x, hxL⟩), Set.mem_univ _⟩,
          (mem_completeKGraphStarEdge_inr k m p hm i i _).mpr rfl,
          congrArg Subtype.val ((eL i).symm_apply_apply ⟨x, hxL⟩)⟩
  have hinj_eU : Function.Injective (fun a : Fin m ↦ (eU.symm a).1) :=
    fun _ _ h ↦ eU.symm.injective (Subtype.ext h)
  exact ⟨(Iso.ofBijectiveEdges eqv (fun e he ↦ by
    rcases mem_completeKGraphStar_edgeSet_iff.mp he with ⟨s, hsc, rfl⟩ | ⟨_, i, rfl⟩
    · rw [hmap_inl s]
      exact Or.inl ⟨by rintro _ ⟨a, _, rfl⟩; exact (eU.symm a).2,
        (Set.ncard_image_of_injective s hinj_eU).trans hsc⟩
    · exact hmap_pend i ▸ Or.inr ⟨i, rfl⟩)
    (fun e he ↦ by
      rcases he with ⟨heU, hec⟩ | ⟨i, rfl⟩
      · let s : Set (Fin m) := {a : Fin m | (eU.symm a).1 ∈ e}
        have himg : (fun a ↦ (eU.symm a).1) '' s = e := by
          ext x; simp only [Set.mem_image, s, Set.mem_ofPred_eq]
          exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha,
            fun hxe ↦ ⟨eU ⟨x, heU hxe⟩, by simpa using hxe, by simp⟩⟩
        rw [← himg, ← hmap_inl s, Hypergraph.mapSet_symm_mapSet eqv (Set.subset_univ _)]
        exact mem_completeKGraphStar_edgeSet_iff.mpr
          (Or.inl ⟨s, by rw [← Set.ncard_image_of_injective s hinj_eU, himg, hec], rfl⟩)
      · dsimp only; rw [← hmap_pend i, Hypergraph.mapSet_symm_mapSet eqv (Set.subset_univ _)]
        exact mem_completeKGraphStar_edgeSet_iff.mpr (Or.inr ⟨hm, i, rfl⟩))).symm⟩

private lemma semiComplete_le_and_lt_completeKGraphStar {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p)
    {U : Set V} (hU : U.Finite) (hUk : k ≤ U.ncard) {L : Fin p → Set V} (hLf : ∀ i, (L i).Finite)
    (hLc : ∀ i, (L i).ncard = k - 1) (hLU : ∀ i, Disjoint (L i) U)
    (hLL : ∀ i j, i ≠ j → Disjoint (L i) (L j)) :
    ∀ (c : ℕ) (r : Fin p → V) (hr : ∀ i, r i ∈ U),
      (by classical exact (Finset.univ.image r).card) = c →
        largestMatchingRoot k (semiComplete k U L r hr) ≤
          largestMatchingRoot k (completeKGraphStar k U.ncard p) ∧
        ((∀ i j, r i = r j) →
          Nonempty ((semiComplete k U L r hr).Iso (completeKGraphStar k U.ncard p))) ∧
        ((∃ i j, r i ≠ r j) →
          largestMatchingRoot k (semiComplete k U L r hr) <
            largestMatchingRoot k (completeKGraphStar k U.ncard p)) := by
  classical
  intro c; induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro r hr hc
    by_cases hall : ∀ i j : Fin p, r i = r j
    · obtain ⟨φ⟩ := semiComplete_iso_completeKGraphStar hp hU (by omega) hLf hLc hLU hLL hr hall
      exact ⟨(Iso.largestMatchingRoot_eq φ).le, fun _ ↦ ⟨φ⟩, fun ⟨i, j, h⟩ ↦ (h (hall i j)).elim⟩
    · push Not at hall; obtain ⟨i_s, i_t, hne⟩ := hall
      let r' : Fin p → V := fun i ↦ if r i = r i_t then r i_s else r i
      have hr' : ∀ i, r' i ∈ U := fun i ↦ by dsimp [r']; split_ifs <;> exact hr _
      have hsub_img : Finset.univ.image r' ⊆ (Finset.univ.image r).erase (r i_t) := by
        intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        refine Finset.mem_erase.mpr ⟨by dsimp [r']; split_ifs with h; exacts [hne, h], ?_⟩
        dsimp [r']; split_ifs
        · exact Finset.mem_image.mpr ⟨i_s, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hcard_lt : (Finset.univ.image r').card < c :=
        hc ▸ (Finset.card_le_card hsub_img).trans_lt
          (Finset.card_erase_lt_of_mem (Finset.mem_image.mpr ⟨i_t, Finset.mem_univ _, rfl⟩))
      have hlt : largestMatchingRoot k (semiComplete k U L r hr) <
          largestMatchingRoot k (completeKGraphStar k U.ncard p) :=
        (largestMatchingRoot_lt_semiComplete_shift hk hU hUk hLf hLc hLU hLL hr hne).trans_le
          (ih _ hcard_lt r' hr' rfl).1
      exact ⟨hlt.le, fun h ↦ (hne (h i_s i_t)).elim, fun _ ↦ hlt⟩

private lemma extract_pendant_decomp {k p n : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hH : IsKGraph k H) (hord : H.order = n) (hpend : (pendantEdges k H).ncard = p) :
    ∃ (U : Set V) (L : Fin p → Set V) (r : Fin p → V) (hr : ∀ i, r i ∈ U),
      U.Finite ∧ U.ncard = n - p * (k - 1) ∧ (∀ i, (L i).Finite) ∧
      (∀ i, (L i).ncard = k - 1) ∧ (∀ i, Disjoint (L i) U) ∧
      (∀ i j, i ≠ j → Disjoint (L i) (L j)) ∧ H.IsSubhypergraph (semiComplete k U L r hr) := by
  classical
  let P := pendantEdges k H
  have hP_fin : P.Finite := hH.finite_edgeSet.subset fun _ h ↦ h.1
  let eEquiv : Fin p ≃ ↥P := (Classical.choice (equivFin_of_ncard hP_fin hpend)).symm
  have hex_L : ∀ i : Fin p, ∃ s ⊆ {x ∈ (eEquiv i).1 | H.degree x = 1}, s.ncard = k - 1 := fun i ↦
    exists_subset_ncard_eq ((hH.isUniform.finite_of_mem (eEquiv i).2.1).subset
      (t := {x ∈ (eEquiv i).1 | H.degree x = 1}) fun _ h ↦ h.1)
      (mem_pendantEdges_iff.mp (eEquiv i).2).2
  let L : Fin p → Set V := fun i ↦ Classical.choose (hex_L i)
  have hL_deg1 : ∀ i, L i ⊆ {x ∈ (eEquiv i).1 | H.degree x = 1} :=
    fun i ↦ (Classical.choose_spec (hex_L i)).1
  have hLc : ∀ i, (L i).ncard = k - 1 := fun i ↦ (Classical.choose_spec (hex_L i)).2
  have hL_sub : ∀ i, L i ⊆ (eEquiv i).1 := fun i _ hx ↦ (hL_deg1 i hx).1
  have hLf : ∀ i, (L i).Finite :=
    fun i ↦ (hH.isUniform.finite_of_mem (eEquiv i).2.1).subset (hL_sub i)
  have hex_r : ∀ i : Fin p, ∃ x : V, (eEquiv i).1 \ L i = {x} := fun i ↦ by
    have hadd := Set.ncard_sdiff_add_ncard_of_subset (hL_sub i)
      (hH.isUniform.finite_of_mem (eEquiv i).2.1)
    rw [hLc i, hH.isUniform.ncard_eq (eEquiv i).2.1] at hadd; exact Set.ncard_eq_one.mp (by omega)
  let r : Fin p → V := fun i ↦ Classical.choose (hex_r i)
  have hr_sdiff : ∀ i, (eEquiv i).1 \ L i = {r i} := fun i ↦ Classical.choose_spec (hex_r i)
  have hr_mem : ∀ i, r i ∈ (eEquiv i).1 := fun i ↦ (hr_sdiff i ▸ Set.mem_singleton (r i)).1
  have hr_notL : ∀ i, r i ∉ L i := fun i ↦ (hr_sdiff i ▸ Set.mem_singleton (r i)).2
  have he_eq : ∀ i, (eEquiv i).1 = insert (r i) (L i) := fun i ↦ by
    rw [← Set.union_singleton, ← hr_sdiff i, Set.union_comm, Set.sdiff_union_of_subset (hL_sub i)]
  have hdeg1_uniq : ∀ {i : Fin p} {x : V}, x ∈ L i → ∀ {f : Set V}, f ∈ E(H) → x ∈ f →
      f = (eEquiv i).1 := fun {i x} hxL {f} hfE hxf ↦ by
    obtain ⟨g, hg⟩ := Set.ncard_eq_one.mp (degree_def H x ▸ (hL_deg1 i hxL).2)
    have h1 : f ∈ ({g} : Set (Set V)) := hg ▸ ⟨hfE, hxf⟩
    have h2 : (eEquiv i).1 ∈ ({g} : Set (Set V)) := hg ▸ ⟨(eEquiv i).2.1, hL_sub i hxL⟩
    exact (Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm
  have hLL : ∀ i j, i ≠ j → Disjoint (L i) (L j) := fun i j hij ↦
    Set.disjoint_left.mpr fun x hxi hxj ↦
      hij (eEquiv.injective (Subtype.ext (hdeg1_uniq hxi (eEquiv j).2.1 (hL_sub j hxj)).symm))
  let W : Set V := ⋃ i : Fin p, L i
  let U : Set V := V(H) \ W
  have hWV : W ⊆ V(H) := Set.iUnion_subset fun i ↦
    (hL_sub i).trans (H.subset_vertexSet_of_mem_edgeSet (eEquiv i).2.1)
  have hr : ∀ i, r i ∈ U := fun i ↦
    ⟨H.mem_vertexSet_of_mem_edgeSet (eEquiv i).2.1 (hr_mem i), fun hrW ↦ by
      obtain ⟨j, hrj⟩ := Set.mem_iUnion.mp hrW
      exact hr_notL i
        ((eEquiv.injective (Subtype.ext (hdeg1_uniq hrj (eEquiv i).2.1 (hr_mem i)))) ▸ hrj)⟩
  have hW_ncard : W.ncard = p * (k - 1) := by
    let Lfin : Fin p → Finset V := fun i ↦ (hLf i).toFinset
    have hW_eq : W = ((Finset.univ.biUnion Lfin : Finset V) : Set V) := by ext x; simp [W, Lfin]
    have hpw : ((Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint Lfin :=
      fun i _ j _ hij ↦ Finset.disjoint_iff_ne.mpr fun a ha b hb hab ↦ Set.disjoint_left.mp
        (hLL i j hij) ((hLf i).mem_toFinset.mp ha) (hab ▸ (hLf j).mem_toFinset.mp hb)
    rw [hW_eq, Set.ncard_coe_finset, Finset.card_biUnion hpw,
      Finset.sum_congr rfl fun i _ ↦ (Set.ncard_eq_toFinset_card (L i) (hLf i)).symm.trans (hLc i),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hU_ncard : U.ncard = n - p * (k - 1) := by
    have hadd := Set.ncard_sdiff_add_ncard_of_subset hWV hH.finite_vertexSet
    change U.ncard + W.ncard = H.order at hadd; rw [hord, hW_ncard] at hadd; omega
  refine ⟨U, L, r, hr, hH.finite_vertexSet.sdiff, hU_ncard, hLf, hLc,
    fun i ↦ Set.disjoint_left.mpr fun x hxi hxU ↦ hxU.2 (Set.mem_iUnion.mpr ⟨i, hxi⟩), hLL,
    ⟨fun x hx ↦ (em (x ∈ W)).elim Or.inr fun hxW ↦ Or.inl ⟨hx, hxW⟩, fun f hf ↦ ?_⟩⟩
  by_cases hfP : f ∈ P
  · exact Or.inr ⟨eEquiv.symm ⟨f, hfP⟩, by dsimp only; rw [← he_eq, eEquiv.apply_symm_apply]⟩
  · refine Or.inl ⟨fun x hxf ↦ ⟨H.mem_vertexSet_of_mem_edgeSet hf hxf, fun hxW ↦ ?_⟩,
      hH.isUniform.ncard_eq hf⟩
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxW
    exact hfP (hdeg1_uniq hxi hf hxf ▸ (eEquiv i).2)

/-- Upper bound on the largest matching root: among all `n`-vertex `k`-graphs with `p` pendant
edges (`2 ≤ k`, `1 ≤ p`, `p * (k - 1) + k + 1 ≤ n`), `completeKGraphStar k (n - p * (k - 1)) p`
maximizes the largest matching root. -/
theorem largestMatchingRoot_le_completeKGraphStar {k p n : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p)
    (hn : p * (k - 1) + k + 1 ≤ n) {H : Hypergraph V} (hH : IsKGraph k H) (hord : H.order = n)
    (hpend : (pendantEdges k H).ncard = p) :
    largestMatchingRoot k H ≤ largestMatchingRoot k (completeKGraphStar k (n - p * (k - 1)) p) := by
  obtain ⟨U, L, r, hr, hU_fin, hU_ncard, hLf, hLc, hLU, hLL, hsub⟩ :=
    extract_pendant_decomp hk hH hord hpend
  have h1 := largestMatchingRoot_le_of_isSubhypergraph hk
    (isKGraph_semiComplete (by omega) hU_fin hLf hLc hLU hr) hsub
  have h2 := (semiComplete_le_and_lt_completeKGraphStar hk hp hU_fin (by omega) hLf hLc hLU hLL
    _ r hr rfl).1
  rw [hU_ncard] at h2; exact h1.trans h2

/-- Extremal uniqueness: among all `n`-vertex `k`-graphs with `p` pendant edges (`2 ≤ k`,
`1 ≤ p`, `p * (k - 1) + k + 1 ≤ n`), `completeKGraphStar k (n - p * (k - 1)) p` is the unique
`k`-graph (up to isomorphism) attaining the maximum largest matching root. -/
theorem largestMatchingRoot_eq_completeKGraphStar_iff {k p n : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p)
    (hn : p * (k - 1) + k + 1 ≤ n) {H : Hypergraph V} (hH : IsKGraph k H) (hord : H.order = n)
    (hpend : (pendantEdges k H).ncard = p) :
    largestMatchingRoot k H = largestMatchingRoot k (completeKGraphStar k (n - p * (k - 1)) p) ↔
      Nonempty (H.Iso (completeKGraphStar k (n - p * (k - 1)) p)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ Iso.largestMatchingRoot_eq φ⟩
  obtain ⟨U, L, r, hr, hU_fin, hU_ncard, hLf, hLc, hLU, hLL, hsub⟩ :=
    extract_pendant_decomp hk hH hord hpend
  let K := semiComplete k U L r hr
  have hK : IsKGraph k K := isKGraph_semiComplete (by omega) hU_fin hLf hLc hLU hr
  have hConn : K.IsConnected := isConnected_semiComplete hk hU_fin (by omega) hr
  have hEne : E(K).Nonempty := ⟨_, Or.inr ⟨⟨0, by omega⟩, rfl⟩⟩
  have h1 := largestMatchingRoot_le_of_isSubhypergraph hk hK hsub
  obtain ⟨h2_le, h2_iso, h2_lt⟩ := semiComplete_le_and_lt_completeKGraphStar hk hp hU_fin
    (by omega) hLf hLc hLU hLL _ r hr rfl
  rw [hU_ncard] at h2_le h2_iso h2_lt
  have hHK : H = K := by_contra fun hne ↦
    ((IsConnected.largestMatchingRoot_lt_of_isProperSubhypergraph hk hK hConn hEne hsub
      hne).trans_le h2_le).ne heq
  have hconst : ∀ i j, r i = r j := by_contra fun hne ↦ by
    push Not at hne; exact (h1.trans_lt (h2_lt hne)).ne heq
  rw [hHK]; exact h2_iso hconst

/-- Concrete non-degenerate joint-hypothesis witness for Theorem 5.1 (`k = 3`, `p = 2`, `n = 8`):
`completeKGraphStar 3 4 2` is a `3`-graph of order `8` with `2` pendant edges. -/
theorem nonvacuity_completeKGraphStar :
    IsKGraph 3 (completeKGraphStar 3 4 2) ∧ (completeKGraphStar 3 4 2).order = 8 ∧
      (pendantEdges 3 (completeKGraphStar 3 4 2)).ncard = 2 :=
  ⟨isKGraph_completeKGraphStar (by decide) 4 2,
    by rw [completeKGraphStar_order],
    pendantEdges_completeKGraphStar_ncard (by decide) (by decide)⟩

end PendantEdgesAndExtremal

end Papers.arxiv_2605_14882
