module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Nakamigawa, "Star Decompositions of
   a Cyclic Polygon", arXiv:2601.14585, https://arxiv.org/abs/2601.14585. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_14585.StarDecomposition

import Mathlib.Data.Finset.Sort

/-!
# Mutually Independent Stars, Vertex Splitting, and Linkable Pairs of Two Stars

Formalization of Observation `obs_linkable_observation` from Section 2 of Tomoki Nakamigawa,
*Star Decompositions of a Cyclic Polygon* (`arXiv:2601.14585`), together with unconditional
crossing and point-sharing properties of linkable pairs between arbitrary stars.

## Main declarations

- `CyclicPolygon.Crosses`, `CyclicPolygon.crosses_iff_openSegment_inter_nonempty`:
  interior chord crossing predicate on `Circle × Circle` and equivalence with open segment
  intersection in `ℂ`.
- `CyclicPolygon.IsLinkableBetween`, `CyclicPolygon.linkableBetweenPairs`:
  linkable pairs `(v₁, v₂)` between two stars `S₁` and `S₂`.
- `CyclicPolygon.MutuallyIndependent`:
  non-overlapping angle condition between two cyclic polygons at all shared vertices.
- `CyclicPolygon.IsLinkableBetween.notMem_vertices`,
  `CyclicPolygon.IsLinkableBetween.edgesSharePoint`,
  `CyclicPolygon.IsLinkableBetween.crosses_of_ne`:
  vertex disjointness, edge point-sharing, and mutual crossing of distinct linkable pairs between
  arbitrary stars.
- `CyclicPolygon.obs_linkable_observation`:
  vertex splitting reducing two mutually independent stars to vertex-disjoint isomorphic copies
  preserving crossings and linkable pairs.

## Source correspondence

- `scr2512.tex` (`arXiv:2601.14585`, Section 2):
  - Crossing of diagonals/edges: `CyclicPolygon.Crosses`.
  - Observation \ref{obs_linkable_observation}: `CyclicPolygon.obs_linkable_observation`.

## Formalization notes

None.
-/

@[expose] public section

open Real Set

namespace Papers.arxiv_2601_14585

namespace CyclicPolygon

section CrossingsAndLinkableBetween

/-- Two directed chords `e` and `f` on `Circle` *cross* if their endpoints are pairwise distinct
and separate each other along `Circle` (equivalently, their open chords intersect in `ℂ`). -/
def Crosses (e f : Circle × Circle) : Prop :=
  Circle.Separates e.1 e.2 f.1 f.2

/-- Definitional equation for `CyclicPolygon.Crosses`. -/
lemma crosses_def (e f : Circle × Circle) : Crosses e f = Circle.Separates e.1 e.2 f.1 f.2 := rfl

@[simp, grind =]
lemma crosses_iff {e f : Circle × Circle} : Crosses e f ↔ Circle.Separates e.1 e.2 f.1 f.2 :=
  Iff.rfl

lemma crosses_comm {e f : Circle × Circle} : Crosses e f ↔ Crosses f e :=
  Circle.separates_comm _ _ _ _

lemma crosses_swap_left {a b : Circle} {f : Circle × Circle} :
    Crosses (b, a) f ↔ Crosses (a, b) f :=
  Circle.separates_swap_left _ _ _ _

lemma crosses_swap_right {e : Circle × Circle} {c d : Circle} :
    Crosses e (d, c) ↔ Crosses e (c, d) :=
  Circle.separates_swap_right _ _ _ _

lemma Crosses.ne_endpoints {e f : Circle × Circle} (h : Crosses e f) :
    e.1 ≠ e.2 ∧ f.1 ≠ f.2 ∧ e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 := by
  have hc := h.notMem_pair_left
  have hd := h.notMem_pair_right
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc hd
  exact ⟨h.ne_left, h.ne_right, Ne.symm hc.1, Ne.symm hd.1, Ne.symm hc.2, Ne.symm hd.2⟩

lemma Crosses.edgesSharePoint {e f : Circle × Circle} (h : Crosses e f) : EdgesSharePoint e f :=
  Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- Equivalence between `CyclicPolygon.Crosses` and interior intersection of chords in `ℂ`. -/
theorem crosses_iff_openSegment_inter_nonempty {e f : Circle × Circle}
    (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2) (h11 : e.1 ≠ f.1) (h12 : e.1 ≠ f.2)
    (h21 : e.2 ≠ f.1) (h22 : e.2 ≠ f.2) :
    Crosses e f ↔
      (openSegment ℝ (e.1 : ℂ) (e.2 : ℂ) ∩ openSegment ℝ (f.1 : ℂ) (f.2 : ℂ)).Nonempty :=
  Circle.separates_iff_openSegment_inter_nonempty he hf h11 h12 h21 h22

/-- A pair `(v₁, v₂)` is a *linkable pair* of stars `S₁` and `S₂` if `v₁ ∈ S₁.vertices`,
`v₂ ∈ S₂.vertices`, and the chord `v₁ v₂` splits both `∠ (S₁.prev v₁) v₁ (S₁.next v₁)` and
`∠ (S₂.prev v₂) v₂ (S₂.next v₂)`. -/
def IsLinkableBetween (S₁ S₂ : CyclicPolygon) (v₁ v₂ : Circle) : Prop :=
  v₁ ∈ S₁.vertices ∧ v₂ ∈ S₂.vertices ∧
    Circle.IsStrictCyclicTriple (S₁.next v₁) v₂ (S₁.prev v₁) ∧
    Circle.IsStrictCyclicTriple (S₂.next v₂) v₁ (S₂.prev v₂)

/-- Definitional equation for `CyclicPolygon.IsLinkableBetween`. -/
lemma isLinkableBetween_def (S₁ S₂ : CyclicPolygon) (v₁ v₂ : Circle) :
    IsLinkableBetween S₁ S₂ v₁ v₂ = (v₁ ∈ S₁.vertices ∧ v₂ ∈ S₂.vertices ∧
      Circle.IsStrictCyclicTriple (S₁.next v₁) v₂ (S₁.prev v₁) ∧
      Circle.IsStrictCyclicTriple (S₂.next v₂) v₁ (S₂.prev v₂)) := rfl

@[simp, grind =]
lemma isLinkableBetween_iff {S₁ S₂ : CyclicPolygon} {v₁ v₂ : Circle} :
    IsLinkableBetween S₁ S₂ v₁ v₂ ↔ v₁ ∈ S₁.vertices ∧ v₂ ∈ S₂.vertices ∧
      Circle.IsStrictCyclicTriple (S₁.next v₁) v₂ (S₁.prev v₁) ∧
      Circle.IsStrictCyclicTriple (S₂.next v₂) v₁ (S₂.prev v₂) := Iff.rfl

lemma IsLinkableBetween.symm {S₁ S₂ : CyclicPolygon} {v₁ v₂ : Circle}
    (h : IsLinkableBetween S₁ S₂ v₁ v₂) : IsLinkableBetween S₂ S₁ v₂ v₁ :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

lemma isLinkableBetween_comm {S₁ S₂ : CyclicPolygon} {v₁ v₂ : Circle} :
    IsLinkableBetween S₁ S₂ v₁ v₂ ↔ IsLinkableBetween S₂ S₁ v₂ v₁ :=
  ⟨IsLinkableBetween.symm, IsLinkableBetween.symm⟩

/-- The finite set of all linkable pairs `(v₁, v₂) ∈ S₁.vertices × S₂.vertices`. -/
noncomputable def linkableBetweenPairs (S₁ S₂ : CyclicPolygon) : Finset (Circle × Circle) := by
  classical
  exact (S₁.vertices.product S₂.vertices).filter fun p ↦ IsLinkableBetween S₁ S₂ p.1 p.2

@[simp, grind =]
lemma mem_linkableBetweenPairs_iff {S₁ S₂ : CyclicPolygon} {p : Circle × Circle} :
    p ∈ linkableBetweenPairs S₁ S₂ ↔ IsLinkableBetween S₁ S₂ p.1 p.2 := by
  classical
  change p ∈ (S₁.vertices.product S₂.vertices).filter
    (fun p ↦ IsLinkableBetween S₁ S₂ p.1 p.2) ↔ _
  simp only [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_product.mpr ⟨h.1, h.2.1⟩, h⟩⟩

/-- Two cyclic polygons `S₁` and `S₂` are *mutually independent* if at every shared vertex their
interior angles are not overlapped. -/
def MutuallyIndependent (S₁ S₂ : CyclicPolygon) : Prop :=
  ∀ v ∈ S₁.vertices, v ∈ S₂.vertices →
    ¬ AreOverlapped (S₁.prev v) v (S₁.next v) (S₂.prev v) v (S₂.next v)

lemma mutuallyIndependent_symm {S₁ S₂ : CyclicPolygon} :
    MutuallyIndependent S₁ S₂ ↔ MutuallyIndependent S₂ S₁ := by
  simp only [MutuallyIndependent, areOverlapped_symm]
  exact ⟨fun h v hv₂ hv₁ ↦ h v hv₁ hv₂, fun h v hv₁ hv₂ ↦ h v hv₂ hv₁⟩

lemma MutuallyIndependent.ne {S₁ S₂ : CyclicPolygon} (h : MutuallyIndependent S₁ S₂) :
    S₁ ≠ S₂ := by
  rintro rfl
  obtain ⟨v, hv⟩ := S₁.nonempty
  exact h v hv hv ⟨rfl, S₁.prev v, Or.inl rfl, Or.inl rfl⟩

lemma AreIndependent.mutuallyIndependent {F : Finset CyclicPolygon} (hF : AreIndependent F)
    {S₁ S₂ : CyclicPolygon} (h₁ : S₁ ∈ F) (h₂ : S₂ ∈ F) (hne : S₁ ≠ S₂) :
    MutuallyIndependent S₁ S₂ :=
  fun v hv₁ hv₂ ↦ hF S₁ h₁ S₂ h₂ hne v hv₁ hv₂

end CrossingsAndLinkableBetween

section StarWedgesAndCrossing

private lemma edgesSharePoint_swap_left {a b : Circle} {f : Circle × Circle}
    (h : EdgesSharePoint (b, a) f) : EdgesSharePoint (a, b) f := by
  rw [edgesSharePoint_def] at h ⊢
  rcases h with h1 | h1 | h1 | h1 | h1
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((Circle.separates_swap_left a b f.1 f.2).mp h1))))

lemma IsKStar.card_openArc_next {S : CyclicPolygon} {k : ℕ} (hS : S.IsKStar k)
    {v : Circle} (hv : v ∈ S.vertices) :
    (openArc S.vertices v (S.next v)).card = k - 1 := by
  have hk : 1 ≤ k := hS.1
  have hlen := hS.2.2 (v, S.next v) (S.next_edge_mem hv)
  rw [edgeLength_eq_openArc_add_one] at hlen
  dsimp only at hlen
  omega

lemma IsKStar.card_openArc_prev {S : CyclicPolygon} {k : ℕ} (hS : S.IsKStar k)
    {v : Circle} (hv : v ∈ S.vertices) :
    (openArc S.vertices (S.prev v) v).card = k - 1 := by
  have hk : 1 ≤ k := hS.1
  have hlen := hS.2.2 (S.prev v, v) (S.prev_edge_mem hv)
  rw [edgeLength_eq_openArc_add_one] at hlen
  dsimp only at hlen
  omega

lemma IsKStar.notMem_of_mem_wedge {S : CyclicPolygon} {k : ℕ} (hS : S.IsKStar k)
    {v x : Circle} (hv : v ∈ S.vertices)
    (hx : Circle.IsStrictCyclicTriple (S.next v) x (S.prev v)) :
    x ∉ S.vertices := by
  intro hxS
  have hmem : x ∈ openArc S.vertices (S.next v) (S.prev v) := mem_openArc_iff.mpr ⟨hxS, hx⟩
  rw [hS.openArc_next_prev_eq_empty hv] at hmem
  simp at hmem

private lemma mem_openArc_union_openArc_iff {V : Finset Circle} {v x y : Circle}
    (hv : v ∈ V) (hxV : x ∉ V) :
    y ∈ openArc V v x ∨ y ∈ openArc V x v ↔ y ≠ v ∧ y ∈ V := by
  simp only [mem_openArc_iff]
  constructor
  · rintro (⟨hyV, hy⟩ | ⟨hyV, hy⟩)
    · exact ⟨hy.ne_one_two.symm, hyV⟩
    · exact ⟨hy.ne_two_three, hyV⟩
  · rintro ⟨hyv, hyV⟩
    have hyx : y ≠ x := fun h ↦ hxV (h ▸ hyV)
    have hvx : v ≠ x := fun h ↦ hxV (h ▸ hv)
    rcases Circle.isStrictCyclicTriple_or_swap_of_ne hyv.symm hyx hvx.symm with h | h
    · exact Or.inl ⟨hyV, h⟩
    · exact Or.inr ⟨hyV, h.rotate⟩

lemma IsKStar.card_openArc_of_mem_wedge {S : CyclicPolygon} {k : ℕ} (hS : S.IsKStar k)
    {v x : Circle} (hv : v ∈ S.vertices)
    (hx : Circle.IsStrictCyclicTriple (S.next v) x (S.prev v)) :
    (openArc S.vertices v x).card = k ∧ (openArc S.vertices x v).card = k := by
  classical
  have hxS : x ∉ S.vertices := hS.notMem_of_mem_wedge hv hx
  have htr := S.prev_vertex_next_isStrictCyclicTriple hv
  have hnx : Circle.angleDiff v (S.next v) < Circle.angleDiff v (S.prev v) :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate).2
  have hx_mem := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hnx).mp hx
  have hvn_pos : 0 < Circle.angleDiff v (S.next v) := Circle.angleDiff_pos (S.next_ne hv)
  have heq_arc : openArc S.vertices v x = insert (S.next v) (openArc S.vertices v (S.next v)) := by
    ext y
    simp only [Finset.mem_insert, mem_openArc_iff]
    constructor
    · rintro ⟨hyS, hy_tr⟩
      rcases eq_or_ne y (S.next v) with rfl | hyn
      · exact Or.inl rfl
      · right
        refine ⟨hyS, ?_⟩
        have hy_ang := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hy_tr
        have hlt : Circle.angleDiff v y < Circle.angleDiff v (S.next v) := by
          by_contra hge
          have hgt : Circle.angleDiff v (S.next v) < Circle.angleDiff v y :=
            lt_of_le_of_ne (not_lt.mp hge) (Circle.angleDiff_ne_of_ne hyn.symm)
          have hy_in : y ∈ openArc S.vertices (S.next v) (S.prev v) :=
            mem_openArc_iff.mpr ⟨hyS, (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hnx).mpr
              ⟨hgt, hy_ang.2.trans hx_mem.2⟩⟩
          rw [hS.openArc_next_prev_eq_empty hv] at hy_in
          simp at hy_in
        exact Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hy_ang.1, hlt⟩
    · rintro (rfl | ⟨hyS, hy_tr⟩)
      · exact ⟨S.next_mem hv,
          Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hvn_pos, hx_mem.1⟩⟩
      · have hy_ang := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hy_tr
        exact ⟨hyS, Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
          ⟨hy_ang.1, hy_ang.2.trans hx_mem.1⟩⟩
  have hnot_in : S.next v ∉ openArc S.vertices v (S.next v) := by
    simp only [mem_openArc_iff, not_and]
    exact fun _ h ↦ h.ne_two_three rfl
  have hc1 : (openArc S.vertices v x).card = k := by
    rw [heq_arc, Finset.card_insert_of_notMem hnot_in, hS.card_openArc_next hv]
    have hk : 1 ≤ k := hS.1
    omega
  have hun : openArc S.vertices v x ∪ openArc S.vertices x v = S.vertices.erase v := by
    ext y
    rw [Finset.mem_union, Finset.mem_erase]
    exact mem_openArc_union_openArc_iff hv hxS
  have hcard_un := Finset.card_union_of_disjoint (openArc_disjoint_openArc S.vertices v x)
  rw [hun, Finset.card_erase_of_mem hv, hS.2.1, hc1] at hcard_un
  exact ⟨hc1, by omega⟩

lemma IsKStar.mem_wedge_of_card_openArc {S : CyclicPolygon} {k : ℕ} (hS : S.IsKStar k)
    {v x : Circle} (hv : v ∈ S.vertices) (hxS : x ∉ S.vertices)
    (hcard : (openArc S.vertices v x).card = k) :
    Circle.IsStrictCyclicTriple (S.next v) x (S.prev v) := by
  classical
  have hnx : x ≠ S.next v := fun h ↦ hxS (h ▸ S.next_mem hv)
  have hpx : x ≠ S.prev v := fun h ↦ hxS (h ▸ S.prev_mem hv)
  have htr := S.prev_vertex_next_isStrictCyclicTriple hv
  have hnp : Circle.angleDiff v (S.next v) < Circle.angleDiff v (S.prev v) :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate).2
  rw [Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hnp]
  constructor
  · by_contra hle
    have hlt : Circle.angleDiff v x < Circle.angleDiff v (S.next v) :=
      lt_of_le_of_ne (not_lt.mp hle) (Circle.angleDiff_ne_of_ne hnx)
    have hsub : openArc S.vertices v x ⊆ openArc S.vertices v (S.next v) := by
      intro y hy
      obtain ⟨hyS, hy_tr⟩ := mem_openArc_iff.mp hy
      have hy_ang := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hy_tr
      exact mem_openArc_iff.mpr ⟨hyS,
        Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hy_ang.1, hy_ang.2.trans hlt⟩⟩
    have hc := Finset.card_le_card hsub
    rw [hcard, hS.card_openArc_next hv] at hc
    have hk : 1 ≤ k := hS.1
    omega
  · by_contra hle
    have hlt : Circle.angleDiff v (S.prev v) < Circle.angleDiff v x :=
      lt_of_le_of_ne (not_lt.mp hle) (Circle.angleDiff_ne_of_ne hpx.symm)
    have hsub : openArc S.vertices x v ⊆ openArc S.vertices (S.prev v) v := by
      intro y hy
      obtain ⟨hyS, hy_tr⟩ := mem_openArc_iff.mp hy
      have hy_ang := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hy_tr.rotate.rotate
      have hvn_pos : 0 < Circle.angleDiff v (S.prev v) := Circle.angleDiff_pos (S.prev_ne hv).symm
      exact mem_openArc_iff.mpr ⟨hyS,
        (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hvn_pos, hlt.trans hy_ang.2⟩).rotate⟩
    have hun : openArc S.vertices v x ∪ openArc S.vertices x v = S.vertices.erase v := by
      ext y
      rw [Finset.mem_union, Finset.mem_erase]
      exact mem_openArc_union_openArc_iff hv hxS
    have hcard_un := Finset.card_union_of_disjoint (openArc_disjoint_openArc S.vertices v x)
    rw [hun, Finset.card_erase_of_mem hv, hS.2.1, hcard] at hcard_un
    have hc := Finset.card_le_card hsub
    rw [hS.card_openArc_prev hv] at hc
    have hk : 1 ≤ k := hS.1
    omega

/-- For any linkable pair `(v₁, v₂)` between two stars `S₁` and `S₂`, `v₁ ∉ S₂.vertices`,
`v₂ ∉ S₁.vertices`, and `v₁ ≠ v₂`. -/
theorem IsLinkableBetween.notMem_vertices {S₁ S₂ : CyclicPolygon} (hS₁ : S₁.IsStar)
    (hS₂ : S₂.IsStar) {v₁ v₂ : Circle} (h : IsLinkableBetween S₁ S₂ v₁ v₂) :
    v₁ ∉ S₂.vertices ∧ v₂ ∉ S₁.vertices ∧ v₁ ≠ v₂ := by
  obtain ⟨k₁, hk₁⟩ := hS₁
  obtain ⟨k₂, hk₂⟩ := hS₂
  have hv₂ : v₂ ∉ S₁.vertices := hk₁.notMem_of_mem_wedge h.1 h.2.2.1
  have hv₁ : v₁ ∉ S₂.vertices := hk₂.notMem_of_mem_wedge h.2.1 h.2.2.2
  exact ⟨hv₁, hv₂, fun heq ↦ hv₂ (heq ▸ h.1)⟩

private lemma not_both_in_half_star_arc {S : CyclicPolygon} {k : ℕ} (hS : S.IsKStar k)
    {p q : Circle} (hpq_card : (openArc S.vertices p q).card = k)
    {a b : Circle} (ha : a ∈ S.vertices) (hb : b ∈ S.vertices) (hab : a ≠ b)
    (ha_arc : (openArc S.vertices a b).card = k - 1)
    (ha_in : a ∈ openArc S.vertices p q) (hb_in : b ∈ openArc S.vertices p q) : False := by
  classical
  have hk : 1 ≤ k := hS.1
  have hsum_ab := card_openArc_add_card_openArc ha hb hab
  rw [hS.2.1, ha_arc] at hsum_ab
  have ha_ang := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp (mem_openArc_iff.mp ha_in).2
  have hb_ang := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp (mem_openArc_iff.mp hb_in).2
  rcases lt_or_gt_of_ne (Circle.angleDiff_ne_of_ne hab) with hab_lt | hba_lt
  · have hsub : insert a (insert b (openArc S.vertices a b)) ⊆ openArc S.vertices p q := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact ha_in
      rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact hb_in
      · obtain ⟨hxS, hx_tr⟩ := mem_openArc_iff.mp hx2
        have hx_ang := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hab_lt).mp hx_tr
        exact mem_openArc_iff.mpr ⟨hxS, Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
          ⟨ha_ang.1.trans hx_ang.1, hx_ang.2.trans hb_ang.2⟩⟩
    have ha_not : a ∉ openArc S.vertices a b := by
      simp only [mem_openArc_iff, not_and]; exact fun _ h ↦ h.ne_one_two rfl
    have hb_not : b ∉ openArc S.vertices a b := by
      simp only [mem_openArc_iff, not_and]; exact fun _ h ↦ h.ne_two_three rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hab, ha_not]),
      Finset.card_insert_of_notMem hb_not, ha_arc] at hc
    omega
  · have hsub : insert b (openArc S.vertices b a) ⊆ openArc S.vertices p q := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hb_in
      · obtain ⟨hxS, hx_tr⟩ := mem_openArc_iff.mp hx2
        have hx_ang := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hba_lt).mp hx_tr
        exact mem_openArc_iff.mpr ⟨hxS, Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
          ⟨hb_ang.1.trans hx_ang.1, hx_ang.2.trans ha_ang.2⟩⟩
    have hb_not : b ∉ openArc S.vertices b a := by
      simp only [mem_openArc_iff, not_and]; exact fun _ h ↦ h.ne_one_two rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hb_not] at hc
    omega

private lemma edgesSharePoint_of_mem_wedge {S : CyclicPolygon} {k : ℕ} (hS : S.IsKStar k)
    {v x : Circle} (hv : v ∈ S.vertices)
    (hx : Circle.IsStrictCyclicTriple (S.next v) x (S.prev v))
    {e : Circle × Circle} (he : e ∈ S.edges) : EdgesSharePoint (v, x) e := by
  by_cases hshare : v = e.1 ∨ v = e.2 ∨ x = e.1 ∨ x = e.2
  · rw [edgesSharePoint_def]; tauto
  push Not at hshare
  rcases hshare with ⟨h11, h12, h21, h22⟩
  refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
  have hxS : x ∉ S.vertices := hS.notMem_of_mem_wedge hv hx
  have he1 : e.1 ∈ S.vertices := (S.edges_subset _ he).1
  have he2 : e.2 ∈ S.vertices := (S.edges_subset _ he).2
  have hene : e.1 ≠ e.2 := S.ne_of_edge_mem he
  have hvx : v ≠ x := fun h ↦ hxS (h ▸ hv)
  have hlen : (openArc S.vertices e.1 e.2).card = k - 1 := by
    have hl := hS.2.2 e he
    rw [edgeLength_eq_openArc_add_one] at hl
    omega
  obtain ⟨hcvx, hcxv⟩ := hS.card_openArc_of_mem_wedge hv hx
  rcases Circle.isStrictCyclicTriple_or_swap_of_ne hvx h21 h11.symm with h1_xv | h1_vx <;>
  rcases Circle.isStrictCyclicTriple_or_swap_of_ne hvx h22 h12.symm with h2_xv | h2_vx
  · exact (not_both_in_half_star_arc hS hcxv he1 he2 hene hlen
      (mem_openArc_iff.mpr ⟨he1, h1_xv.rotate⟩)
      (mem_openArc_iff.mpr ⟨he2, h2_xv.rotate⟩)).elim
  · exact Circle.separates_iff.mpr (Or.inr ⟨h2_vx, h1_xv.rotate⟩)
  · exact Circle.separates_iff.mpr (Or.inl ⟨h1_vx, h2_xv.rotate⟩)
  · exact (not_both_in_half_star_arc hS hcvx he1 he2 hene hlen
      (mem_openArc_iff.mpr ⟨he1, h1_vx⟩)
      (mem_openArc_iff.mpr ⟨he2, h2_vx⟩)).elim

/-- Every diagonal coming from a linkable pair `(v₁, v₂)` of stars `S₁` and `S₂` shares a common
point with every edge of `S₁` and every edge of `S₂`. -/
theorem IsLinkableBetween.edgesSharePoint {S₁ S₂ : CyclicPolygon} (hS₁ : S₁.IsStar)
    (hS₂ : S₂.IsStar) {v₁ v₂ : Circle} (h : IsLinkableBetween S₁ S₂ v₁ v₂)
    {e : Circle × Circle} (he : e ∈ S₁.edges ∨ e ∈ S₂.edges) :
    EdgesSharePoint (v₁, v₂) e := by
  obtain ⟨k₁, hk₁⟩ := hS₁
  obtain ⟨k₂, hk₂⟩ := hS₂
  rcases he with he₁ | he₂
  · exact edgesSharePoint_of_mem_wedge hk₁ h.1 h.2.2.1 he₁
  · exact edgesSharePoint_swap_left (edgesSharePoint_of_mem_wedge hk₂ h.2.1 h.2.2.2 he₂)

private lemma unique_wedge_vertex {S : CyclicPolygon} (hS : S.IsStar) {u v x : Circle}
    (hu : u ∈ S.vertices) (hv : v ∈ S.vertices)
    (hux : Circle.IsStrictCyclicTriple (S.next u) x (S.prev u))
    (hvx : Circle.IsStrictCyclicTriple (S.next v) x (S.prev v)) : u = v := by
  classical
  by_contra huv
  obtain ⟨k, hk⟩ := hS
  have hxu : x ≠ u := fun h ↦ hk.notMem_of_mem_wedge hu hux (h ▸ hu)
  have hxv : x ≠ v := fun h ↦ hk.notMem_of_mem_wedge hv hvx (h ▸ hv)
  obtain ⟨hcu, _⟩ := hk.card_openArc_of_mem_wedge hu hux
  obtain ⟨hcv, _⟩ := hk.card_openArc_of_mem_wedge hv hvx
  rcases Circle.isStrictCyclicTriple_or_swap_of_ne huv hxv.symm hxu with htr | htr
  · have hsub : insert v (openArc S.vertices v x) ⊆ openArc S.vertices u x := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact mem_openArc_iff.mpr ⟨hv, htr⟩
      · obtain ⟨hyS, hy_tr⟩ := mem_openArc_iff.mp hy'
        exact mem_openArc_iff.mpr ⟨hyS,
          (htr.rotate.rotate.trans hy_tr.rotate.rotate).rotate⟩
    have hv_not : v ∉ openArc S.vertices v x := by
      simp only [mem_openArc_iff, not_and]; exact fun _ h ↦ h.ne_one_two rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv_not, hcu, hcv] at hc
    omega
  · have htr' : Circle.IsStrictCyclicTriple v u x := htr.rotate.rotate
    have hsub : insert u (openArc S.vertices u x) ⊆ openArc S.vertices v x := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact mem_openArc_iff.mpr ⟨hu, htr'⟩
      · obtain ⟨hyS, hy_tr⟩ := mem_openArc_iff.mp hy'
        exact mem_openArc_iff.mpr ⟨hyS,
          (htr'.rotate.rotate.trans hy_tr.rotate.rotate).rotate⟩
    have hu_not : u ∉ openArc S.vertices u x := by
      simp only [mem_openArc_iff, not_and]; exact fun _ h ↦ h.ne_one_two rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu_not, hcu, hcv] at hc
    omega

/-- Any two distinct linkable pairs `(u₁, u₂)` and `(v₁, v₂)` between arbitrary stars `S₁` and
`S₂` have pairwise distinct endpoints and their diagonals cross each other. -/
theorem IsLinkableBetween.crosses_of_ne {S₁ S₂ : CyclicPolygon} (hS₁ : S₁.IsStar)
    (hS₂ : S₂.IsStar) {u₁ u₂ v₁ v₂ : Circle}
    (hu : IsLinkableBetween S₁ S₂ u₁ u₂) (hv : IsLinkableBetween S₁ S₂ v₁ v₂)
    (hne : (u₁, u₂) ≠ (v₁, v₂)) :
    u₁ ≠ v₁ ∧ u₂ ≠ v₂ ∧ Crosses (u₁, u₂) (v₁, v₂) := by
  classical
  have huv₁ : u₁ ≠ v₁ := by
    intro heq
    apply hne
    refine Prod.ext heq ?_
    exact unique_wedge_vertex hS₂ hu.2.1 hv.2.1 hu.2.2.2 (heq ▸ hv.2.2.2)
  have huv₂ : u₂ ≠ v₂ := by
    intro heq
    apply hne
    refine Prod.ext ?_ heq
    exact unique_wedge_vertex hS₁ hu.1 hv.1 hu.2.2.1 (heq ▸ hv.2.2.1)
  obtain ⟨hu₁_n, hu₂_n, hu₁₂⟩ := hu.notMem_vertices hS₁ hS₂
  obtain ⟨hv₁_n, hv₂_n, hv₁₂⟩ := hv.notMem_vertices hS₁ hS₂
  have hu₁_v₂ : u₁ ≠ v₂ := fun h ↦ hv₂_n (h ▸ hu.1)
  have hv₁_u₂ : v₁ ≠ u₂ := fun h ↦ hu₂_n (h ▸ hv.1)
  refine ⟨huv₁, huv₂, ?_⟩
  obtain ⟨k₁, hk₁⟩ := hS₁
  obtain ⟨k₂, hk₂⟩ := hS₂
  obtain ⟨hc1a, hc1b⟩ := hk₁.card_openArc_of_mem_wedge hu.1 hu.2.2.1
  obtain ⟨hc2b, hc2a⟩ := hk₂.card_openArc_of_mem_wedge hu.2.1 hu.2.2.2
  obtain ⟨hd1a, hd1b⟩ := hk₁.card_openArc_of_mem_wedge hv.1 hv.2.2.1
  obtain ⟨hd2b, hd2a⟩ := hk₂.card_openArc_of_mem_wedge hv.2.1 hv.2.2.2
  have hcheck_S2 : ∀ {p q a b : Circle},
      (openArc S₂.vertices p q).card = k₂ → (openArc S₂.vertices a b).card = k₂ →
      b ∈ S₂.vertices → Circle.IsStrictCyclicTriple p a b → Circle.IsStrictCyclicTriple p b q →
      False := by
    intro p q a b hcpq hcab hbS hpa hbq
    have hpa_lt := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hpa
    have hbq_lt := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hbq
    have hsub : insert b (openArc S₂.vertices a b) ⊆ openArc S₂.vertices p q := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact mem_openArc_iff.mpr ⟨hbS, Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
          ⟨hpa_lt.1.trans hpa_lt.2, hbq_lt.2⟩⟩
      · obtain ⟨hyS, hy_tr⟩ := mem_openArc_iff.mp hy'
        have hy_ab := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hpa_lt.2).mp hy_tr
        exact mem_openArc_iff.mpr ⟨hyS, Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
          ⟨hpa_lt.1.trans hy_ab.1, hy_ab.2.trans hbq_lt.2⟩⟩
    have hb_not : b ∉ openArc S₂.vertices a b := by
      simp only [mem_openArc_iff, not_and]; exact fun _ h ↦ h.ne_two_three rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hb_not, hcpq, hcab] at hc
    omega
  have hcheck_S1 : ∀ {p q a b : Circle},
      (openArc S₁.vertices p q).card = k₁ → (openArc S₁.vertices b a).card = k₁ →
      a ∈ S₁.vertices → Circle.IsStrictCyclicTriple p b a → Circle.IsStrictCyclicTriple p a q →
      False := by
    intro p q a b hcpq hcba haS hpb haq
    have hpb_lt := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hpb
    have haq_lt := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp haq
    have hsub : insert a (openArc S₁.vertices b a) ⊆ openArc S₁.vertices p q := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact mem_openArc_iff.mpr ⟨haS, Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
          ⟨hpb_lt.1.trans hpb_lt.2, haq_lt.2⟩⟩
      · obtain ⟨hyS, hy_tr⟩ := mem_openArc_iff.mp hy'
        have hy_ba := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hpb_lt.2).mp hy_tr
        exact mem_openArc_iff.mpr ⟨hyS, Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
          ⟨hpb_lt.1.trans hy_ba.1, hy_ba.2.trans haq_lt.2⟩⟩
    have ha_not : a ∉ openArc S₁.vertices b a := by
      simp only [mem_openArc_iff, not_and]; exact fun _ h ↦ h.ne_two_three rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem ha_not, hcpq, hcba] at hc
    omega
  rw [crosses_iff, Circle.separates_iff]
  rcases Circle.isStrictCyclicTriple_or_swap_of_ne huv₁ hv₁_u₂ hu₁₂.symm with hv1_12 | hv1_21 <;>
  rcases Circle.isStrictCyclicTriple_or_swap_of_ne hu₁_v₂ huv₂.symm hu₁₂.symm with hv2_12 | hv2_21
  · exfalso
    rcases lt_or_gt_of_ne (Circle.angleDiff_ne_of_ne hv₁₂) with hlt | hlt
    · have h12 : Circle.IsStrictCyclicTriple u₁ v₁ v₂ :=
        Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
          ⟨(Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hv1_12).1, hlt⟩
      exact hcheck_S2 hc2a hd2a hv.2.1 h12 hv2_12
    · have h21 : Circle.IsStrictCyclicTriple u₁ v₂ v₁ :=
        Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
          ⟨(Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hv2_12).1, hlt⟩
      exact hcheck_S1 hc1a hd1b hv.1 h21 hv1_12
  · exact Or.inl ⟨hv1_12, hv2_21.rotate⟩
  · exact Or.inr ⟨hv2_12, hv1_21.rotate⟩
  · exfalso
    have hv1' : Circle.IsStrictCyclicTriple u₂ v₁ u₁ := hv1_21.rotate
    have hv2' : Circle.IsStrictCyclicTriple u₂ v₂ u₁ := hv2_21.rotate
    rcases lt_or_gt_of_ne (Circle.angleDiff_ne_of_ne hv₁₂) with hlt | hlt
    · have h12 : Circle.IsStrictCyclicTriple u₂ v₁ v₂ :=
        Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
          ⟨(Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hv1').1, hlt⟩
      exact hcheck_S2 hc2b hd2a hv.2.1 h12 hv2'
    · have h21 : Circle.IsStrictCyclicTriple u₂ v₂ v₁ :=
        Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
          ⟨(Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hv2').1, hlt⟩
      exact hcheck_S1 hc1b hd1b hv.1 h21 hv1'

end StarWedgesAndCrossing

section VertexSplitting

private lemma angleDiff_eq_of_exp_mul {x y : Circle} {θ : ℝ} (h₀ : 0 ≤ θ) (h₂ : θ < 2 * Real.pi)
    (hexp : Circle.exp θ * x = y) : Circle.angleDiff x y = θ := by
  have heq : Circle.exp (Circle.angleDiff x y) = Circle.exp θ :=
    mul_right_cancel ((Circle.exp_angleDiff_mul (x := x) (y := y)).trans hexp.symm)
  exact Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
    ⟨Circle.angleDiff_nonneg x y, Circle.angleDiff_lt_two_pi x y⟩ ⟨h₀, h₂⟩ heq

private noncomputable def sharedVertexCount (S₁ S₂ : CyclicPolygon) : ℕ := by
  classical
  exact (S₁.vertices ∩ S₂.vertices).card

private lemma branch1_split {S₁ S₂ : CyclicPolygon} (hS₁ : S₁.IsStar) (hS₂ : S₂.IsStar)
    (hindep : MutuallyIndependent S₁ S₂) {v : Circle}
    (hv₁ : v ∈ S₁.vertices) (hv₂ : v ∈ S₂.vertices)
    (hu₁₂ : Circle.IsStrictCyclicTriple (S₁.prev v) v (S₂.prev v)) :
    ∃ S₂' : CyclicPolygon, ∃ φ : Circle → Circle,
      S₂'.IsStar ∧ MutuallyIndependent S₁ S₂' ∧
      sharedVertexCount S₁ S₂' < sharedVertexCount S₁ S₂ ∧
      Set.BijOn φ S₂.vertices S₂'.vertices ∧
      (∀ a ∈ S₂.vertices, ∀ b ∈ S₂.vertices, ((a, b) ∈ S₂.edges ↔ (φ a, φ b) ∈ S₂'.edges)) ∧
      (∀ e₁ ∈ S₁.edges, ∀ e₂ ∈ S₂.edges,
        (Crosses e₁ e₂ ↔ Crosses e₁ (φ e₂.1, φ e₂.2))) ∧
      (∀ a ∈ S₁.vertices, ∀ b ∈ S₂.vertices,
        (IsLinkableBetween S₁ S₂ a b ↔ IsLinkableBetween S₁ S₂' a (φ b))) := by
  classical
  let W : Finset Circle := S₁.vertices ∪ S₂.vertices
  let A : Finset Circle := W.erase v
  have hA_ne : A.Nonempty := by
    have h3 : 3 ≤ S₁.vertices.card := S₁.three_le_card_vertices
    have hne : (S₁.vertices.erase v).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hv₁]
      omega
    exact hne.mono (Finset.erase_subset_erase v Finset.subset_union_left)
  let δ : ℝ := Finset.min' (A.image (Circle.angleDiff v)) (Finset.image_nonempty.mpr hA_ne)
  have hδ_mem : δ ∈ A.image (Circle.angleDiff v) := Finset.min'_mem _ _
  have hδ_le : ∀ a ∈ A, δ ≤ Circle.angleDiff v a := fun a ha ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ ha)
  have hδ_pos : 0 < δ := by
    obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp hδ_mem
    rw [← ha_eq]
    exact Circle.angleDiff_pos (Finset.mem_erase.mp ha).1.symm
  have hδ_lt : δ < 2 * Real.pi := by
    obtain ⟨a, ha⟩ := hA_ne
    calc
      δ ≤ Circle.angleDiff v a := hδ_le a ha
      _ < 2 * Real.pi := Circle.angleDiff_lt_two_pi v a
  let v₂ : Circle := Circle.exp (δ / 2) * v
  have hv_v2 : Circle.angleDiff v v₂ = δ / 2 :=
    angleDiff_eq_of_exp_mul (by linarith) (by linarith) rfl
  have hv₂_notW : v₂ ∉ W := by
    intro hmem
    by_cases hv2v : v₂ = v
    · have h0 := congrArg (Circle.angleDiff v) hv2v
      rw [hv_v2, Circle.angleDiff_self'] at h0
      linarith
    · have hle := hδ_le v₂ (Finset.mem_erase.mpr ⟨hv2v, hmem⟩)
      linarith
  have hv_A_pos : ∀ {a : Circle}, a ∈ A → 0 < Circle.angleDiff v a := fun ha ↦
    Circle.angleDiff_pos (Finset.mem_erase.mp ha).1.symm
  have hv_v2_lt : ∀ {a : Circle}, a ∈ A → Circle.angleDiff v v₂ < Circle.angleDiff v a := by
    intro a ha
    have hle := hδ_le a ha
    linarith
  have hv₂_shift : ∀ {a : Circle}, a ∈ A →
      Circle.angleDiff v₂ a = Circle.angleDiff v a - δ / 2 := by
    intro a ha
    rw [Circle.angleDiff_eq_sub_of_le (hv_v2_lt ha).le, hv_v2]
  have htrip_vv2 : ∀ {a : Circle}, a ∈ A → Circle.IsStrictCyclicTriple v v₂ a := fun ha ↦
    Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨by linarith, hv_v2_lt ha⟩
  have htrip_v2_iff : ∀ {a b : Circle}, a ∈ A → b ∈ A →
      (Circle.IsStrictCyclicTriple v₂ a b ↔ Circle.IsStrictCyclicTriple v a b) := by
    intro a b ha hb
    rw [Circle.isStrictCyclicTriple_iff_angleDiff_lt,
      Circle.isStrictCyclicTriple_iff_angleDiff_lt, hv₂_shift ha, hv₂_shift hb]
    have ha_ge : δ ≤ Circle.angleDiff v a := hδ_le a ha
    constructor
    · rintro ⟨_, hab⟩
      exact ⟨hv_A_pos ha, by linarith⟩
    · rintro ⟨_, hab⟩
      exact ⟨by linarith, by linarith⟩
  let φ : Circle → Circle := fun x ↦ if x = v then v₂ else x
  have hφ_of_ne : ∀ {x : Circle}, x ≠ v → φ x = x := fun h ↦ by
    dsimp only [φ]
    split_ifs with h'
    · exact absurd h' h
    · rfl
  have hφ_v : φ v = v₂ := by
    dsimp only [φ]
    split_ifs with h'
    · rfl
    · exact absurd rfl h'
  have hφ_inj : Set.InjOn φ W := by
    intro a ha b hb hab
    by_cases hav : a = v <;> by_cases hbv : b = v
    · exact hav.trans hbv.symm
    · rw [hav, hφ_v, hφ_of_ne hbv] at hab
      exact (hv₂_notW (hab ▸ hb)).elim
    · rw [hφ_of_ne hav, hbv, hφ_v] at hab
      exact (hv₂_notW (hab.symm ▸ ha)).elim
    · rwa [hφ_of_ne hav, hφ_of_ne hbv] at hab
  have hφ_inj2 : Set.InjOn φ S₂.vertices := hφ_inj.mono Finset.subset_union_right
  have htrip_rot2 : ∀ {x y z : Circle},
      Circle.IsStrictCyclicTriple x y z ↔ Circle.IsStrictCyclicTriple z x y :=
    fun {_ _ _} ↦ ⟨fun h ↦ h.rotate.rotate, fun h ↦ h.rotate⟩
  have hφ_trip : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W,
      (Circle.IsStrictCyclicTriple (φ a) (φ b) (φ c) ↔ Circle.IsStrictCyclicTriple a b c) := by
    intro a ha b hb c hc
    by_cases hav : a = v
    · by_cases hbv : b = v
      · simp only [hav, hbv, hφ_v]
        exact ⟨fun h ↦ absurd rfl h.ne_one_two, fun h ↦ absurd rfl h.ne_one_two⟩
      · by_cases hcv : c = v
        · simp only [hav, hcv, hφ_v]
          exact ⟨fun h ↦ absurd rfl h.ne_three_one, fun h ↦ absurd rfl h.ne_three_one⟩
        · rw [hav, hφ_v, hφ_of_ne hbv, hφ_of_ne hcv]
          exact htrip_v2_iff (Finset.mem_erase.mpr ⟨hbv, hb⟩) (Finset.mem_erase.mpr ⟨hcv, hc⟩)
    · by_cases hbv : b = v
      · by_cases hcv : c = v
        · simp only [hbv, hcv, hφ_v]
          exact ⟨fun h ↦ absurd rfl h.ne_two_three, fun h ↦ absurd rfl h.ne_two_three⟩
        · rw [hφ_of_ne hav, hbv, hφ_v, hφ_of_ne hcv,
            Circle.isStrictCyclicTriple_iff_rotate,
            Circle.isStrictCyclicTriple_iff_rotate (x := a)]
          exact htrip_v2_iff (Finset.mem_erase.mpr ⟨hcv, hc⟩) (Finset.mem_erase.mpr ⟨hav, ha⟩)
      · by_cases hcv : c = v
        · rw [hφ_of_ne hav, hφ_of_ne hbv, hcv, hφ_v,
            htrip_rot2 (x := a), htrip_rot2 (x := a)]
          exact htrip_v2_iff (Finset.mem_erase.mpr ⟨hav, ha⟩) (Finset.mem_erase.mpr ⟨hbv, hb⟩)
        · rw [hφ_of_ne hav, hφ_of_ne hbv, hφ_of_ne hcv]
  let S₂' : CyclicPolygon :=
    { vertices := S₂.vertices.image φ
      edges := S₂.edges.image (fun e ↦ (φ e.1, φ e.2))
      nonempty := ⟨φ v, Finset.mem_image_of_mem _ hv₂⟩
      edges_subset := by
        rintro ⟨a', b'⟩ h
        obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp h
        rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
        exact ⟨Finset.mem_image_of_mem _ (S₂.edges_subset _ hab).1,
          Finset.mem_image_of_mem _ (S₂.edges_subset _ hab).2⟩
      indeg_eq_one := by
        rintro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨φ (S₂.prev y), Finset.mem_image.mpr ⟨(S₂.prev y, y), S₂.prev_edge_mem hy, rfl⟩, ?_⟩
        rintro u hu
        obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp hu
        rcases Prod.ext_iff.mp heq with ⟨rfl, hbφ⟩
        have hby : b = y := hφ_inj2 (S₂.edges_subset _ hab).2 hy hbφ
        subst hby
        rw [eq_prev_of_edge_mem hab]
      outdeg_eq_one := by
        rintro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨φ (S₂.next y), Finset.mem_image.mpr ⟨(y, S₂.next y), S₂.next_edge_mem hy, rfl⟩, ?_⟩
        rintro w hw
        obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp hw
        rcases Prod.ext_iff.mp heq with ⟨haφ, rfl⟩
        have hay : a = y := hφ_inj2 (S₂.edges_subset _ hab).1 hy haφ
        subst hay
        rw [eq_next_of_edge_mem hab]
      anticlockwise := by
        rintro x y z hxy hyz
        obtain ⟨⟨a, b⟩, hab, heq1⟩ := Finset.mem_image.mp hxy
        obtain ⟨⟨c, d⟩, hcd, heq2⟩ := Finset.mem_image.mp hyz
        rcases Prod.ext_iff.mp heq1 with ⟨hxφ, hyφ⟩
        rcases Prod.ext_iff.mp heq2 with ⟨hcb, hzφ⟩
        dsimp only at hxφ hyφ hcb hzφ
        have hbc : c = b :=
          hφ_inj2 (S₂.edges_subset _ hcd).1 (S₂.edges_subset _ hab).2 (hcb.trans hyφ.symm)
        rw [hbc] at hcd
        rw [← hxφ, ← hyφ, ← hzφ]
        exact (hφ_trip a (Finset.mem_union_right _ (S₂.edges_subset _ hab).1)
          b (Finset.mem_union_right _ (S₂.edges_subset _ hab).2)
          d (Finset.mem_union_right _ (S₂.edges_subset _ hcd).2)).mpr
          (S₂.anticlockwise a b d hab hcd) }
  have hS₂'_edges : ∀ a ∈ S₂.vertices, ∀ b ∈ S₂.vertices,
      ((a, b) ∈ S₂.edges ↔ (φ a, φ b) ∈ S₂'.edges) := by
    intro a ha b hb
    constructor
    · intro hab
      exact Finset.mem_image.mpr ⟨(a, b), hab, rfl⟩
    · intro h
      obtain ⟨⟨c, d⟩, hcd, heq⟩ := Finset.mem_image.mp h
      rcases Prod.ext_iff.mp heq with ⟨hca, hdb⟩
      have h1 : c = a := hφ_inj2 (S₂.edges_subset _ hcd).1 ha hca
      have h2 : d = b := hφ_inj2 (S₂.edges_subset _ hcd).2 hb hdb
      subst h1; subst h2
      exact hcd
  have hS₂'_prev : ∀ b ∈ S₂.vertices, S₂'.prev (φ b) = φ (S₂.prev b) := by
    intro b hb
    refine (eq_prev_of_edge_mem ?_).symm
    exact (hS₂'_edges (S₂.prev b) (S₂.prev_mem hb) b hb).mp (S₂.prev_edge_mem hb)
  have hS₂'_next : ∀ b ∈ S₂.vertices, S₂'.next (φ b) = φ (S₂.next b) := by
    intro b hb
    refine (eq_next_of_edge_mem ?_).symm
    exact (hS₂'_edges b hb (S₂.next b) (S₂.next_mem hb)).mp (S₂.next_edge_mem hb)
  have hS₂'_star : S₂'.IsStar := by
    obtain ⟨k₂, hk₂_pos, hk₂_card, hk₂_len⟩ := hS₂
    refine ⟨k₂, hk₂_pos, ?_, ?_⟩
    · change (S₂.vertices.image φ).card = 2 * k₂ + 1
      rw [Finset.card_image_of_injOn hφ_inj2, hk₂_card]
    · rintro ⟨a', b'⟩ he'
      obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp he'
      rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      have ha : a ∈ S₂.vertices := (S₂.edges_subset _ hab).1
      have hb : b ∈ S₂.vertices := (S₂.edges_subset _ hab).2
      rw [edgeLength_eq_openArc_add_one]
      have harc : openArc S₂'.vertices (φ a) (φ b) = (openArc S₂.vertices a b).image φ := by
        ext y
        dsimp only [S₂']
        simp only [mem_openArc_iff, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, htr⟩
          refine ⟨x, ⟨hx, ?_⟩, rfl⟩
          exact (hφ_trip a (Finset.mem_union_right _ ha) x (Finset.mem_union_right _ hx)
            b (Finset.mem_union_right _ hb)).mp htr
        · rintro ⟨x, ⟨hx, htr⟩, rfl⟩
          refine ⟨⟨x, hx, rfl⟩, ?_⟩
          exact (hφ_trip a (Finset.mem_union_right _ ha) x (Finset.mem_union_right _ hx)
            b (Finset.mem_union_right _ hb)).mpr htr
      have hlen := hk₂_len (a, b) hab
      rw [edgeLength_eq_openArc_add_one] at hlen
      rw [harc, Finset.card_image_of_injOn (hφ_inj2.mono (openArc_subset S₂.vertices a b))]
      exact hlen
  let u₁ := S₁.prev v
  let w₁ := S₁.next v
  let u₂ := S₂.prev v
  let w₂ := S₂.next v
  have htr₁ : Circle.angleDiff v w₁ < Circle.angleDiff v u₁ :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
      (S₁.prev_vertex_next_isStrictCyclicTriple hv₁).rotate).2
  have htr₂ : Circle.angleDiff v w₂ < Circle.angleDiff v u₂ :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
      (S₂.prev_vertex_next_isStrictCyclicTriple hv₂).rotate).2
  have hu₂_u₁ : Circle.angleDiff v u₂ < Circle.angleDiff v u₁ :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hu₁₂.rotate).2
  have hu₂_le_w₁ : Circle.angleDiff v u₂ ≤ Circle.angleDiff v w₁ := by
    by_contra hlt
    have hw₁_u₂ : Circle.angleDiff v w₁ < Circle.angleDiff v u₂ := not_le.mp hlt
    have hov : AreOverlapped u₁ v w₁ u₂ v w₂ := by
      refine ⟨rfl, u₂, Or.inr ?_, Or.inl rfl⟩
      exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htr₁).mpr ⟨hw₁_u₂, hu₂_u₁⟩
    exact hindep v hv₁ hv₂ hov
  have hw₂_pos : 0 < Circle.angleDiff v w₂ := Circle.angleDiff_pos (S₂.next_ne hv₂)
  have hw₂_A : w₂ ∈ A := Finset.mem_erase.mpr
    ⟨(S₂.next_ne hv₂).symm, Finset.mem_union_right _ (S₂.next_mem hv₂)⟩
  have hu₂_A : u₂ ∈ A := Finset.mem_erase.mpr
    ⟨S₂.prev_ne hv₂, Finset.mem_union_right _ (S₂.prev_mem hv₂)⟩
  have hv₂_lt_w₂ : Circle.angleDiff v v₂ < Circle.angleDiff v w₂ := hv_v2_lt hw₂_A
  have hv_inter : S₁.vertices ∩ S₂'.vertices = (S₁.vertices ∩ S₂.vertices).erase v := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_erase, S₂']
    rw [Finset.mem_image]
    constructor
    · rintro ⟨hx₁, y, hy₂, rfl⟩
      by_cases hyv : y = v
      · exfalso
        rw [hyv, hφ_v] at hx₁
        exact hv₂_notW (Finset.mem_union_left _ hx₁)
      · rw [hφ_of_ne hyv] at hx₁ ⊢
        exact ⟨hyv, hx₁, hy₂⟩
    · rintro ⟨hxv, hx₁, hx₂⟩
      exact ⟨hx₁, x, hx₂, hφ_of_ne hxv⟩
  have hcard_lt : sharedVertexCount S₁ S₂' < sharedVertexCount S₁ S₂ := by
    dsimp only [sharedVertexCount]
    rw [hv_inter, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hv₁, hv₂⟩)]
    have hpos : 0 < (S₁.vertices ∩ S₂.vertices).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv₁, hv₂⟩⟩
    omega
  have hindep' : MutuallyIndependent S₁ S₂' := by
    intro x hx₁ hx₂'
    have hx_mem := Finset.mem_inter.mpr ⟨hx₁, hx₂'⟩
    rw [hv_inter, Finset.mem_erase, Finset.mem_inter] at hx_mem
    obtain ⟨hxv, _, hx₂⟩ := hx_mem
    rw [← hφ_of_ne hxv, hS₂'_prev x hx₂, hS₂'_next x hx₂, hφ_of_ne hxv,
      areOverlapped_iff_endpoints]
    rintro ⟨_, heq | htr_a | htr_b⟩
    · have hne_pv : S₂.prev x ≠ v := by
        intro hpv
        rw [hpv, hφ_v] at heq
        exact hv₂_notW (heq ▸ Finset.mem_union_left _ (S₁.prev_mem hx₁))
      rw [hφ_of_ne hne_pv] at heq
      exact hindep x hx₁ hx₂ (areOverlapped_iff_endpoints.mpr ⟨rfl, Or.inl heq⟩)
    · by_cases hx₁v : S₁.prev x = v
      · have hne_pv : S₂.prev x ≠ v := by
          intro hpv
          have h1 : S₁.prev x = S₂.prev x := hx₁v.trans hpv.symm
          exact hindep x hx₁ hx₂ (areOverlapped_iff_endpoints.mpr ⟨rfl, Or.inl h1⟩)
        rw [hφ_of_ne hne_pv] at htr_a
        by_cases hnxv : S₂.next x = v
        · rw [hnxv, hφ_v, hx₁v] at htr_a
          have htr_bad : Circle.IsStrictCyclicTriple v v₂ (S₂.prev x) :=
            htrip_vv2 (Finset.mem_erase.mpr
              ⟨hne_pv, Finset.mem_union_right _ (S₂.prev_mem hx₂)⟩)
          exact htr_bad.rotate.rotate.asymm htr_a
        · rw [hφ_of_ne hnxv] at htr_a
          exact hindep x hx₁ hx₂ (areOverlapped_iff_endpoints.mpr ⟨rfl, Or.inr (Or.inl htr_a)⟩)
      · have htri :
            Circle.IsStrictCyclicTriple (φ (S₂.next x)) (φ (S₁.prev x)) (φ (S₂.prev x)) := by
          rwa [hφ_of_ne hx₁v]
        have htri' := (hφ_trip (S₂.next x) (Finset.mem_union_right _ (S₂.next_mem hx₂))
          (S₁.prev x) (Finset.mem_union_left _ (S₁.prev_mem hx₁))
          (S₂.prev x) (Finset.mem_union_right _ (S₂.prev_mem hx₂))).mp htri
        exact hindep x hx₁ hx₂ (areOverlapped_iff_endpoints.mpr ⟨rfl, Or.inr (Or.inl htri')⟩)
    · by_cases hpxv : S₂.prev x = v
      · have hx_w2 : x = w₂ := by dsimp only [w₂]; rw [← hpxv, S₂.next_prev hx₂]
        have hnx₁ : S₁.next x ≠ v := by
          intro hnx
          have hx_u1 : x = u₁ := by dsimp only [u₁]; rw [← hnx, S₁.prev_next hx₁]
          have heq_wu : Circle.angleDiff v w₂ = Circle.angleDiff v u₁ := by
            rw [← hx_w2, hx_u1]
          linarith
        have hpx₁ : S₁.prev x ≠ v := by
          intro hpx
          have h1 : S₁.prev x = S₂.prev x := hpx.trans hpxv.symm
          exact hindep x hx₁ hx₂ (areOverlapped_iff_endpoints.mpr ⟨rfl, Or.inl h1⟩)
        rw [hpxv, hφ_v] at htr_b
        have htr_b' : Circle.IsStrictCyclicTriple (S₁.next x) v (S₁.prev x) := by
          have ha : S₁.next x ∈ A :=
            Finset.mem_erase.mpr ⟨hnx₁, Finset.mem_union_left S₂.vertices (S₁.next_mem hx₁)⟩
          have hb : S₁.prev x ∈ A :=
            Finset.mem_erase.mpr ⟨hpx₁, Finset.mem_union_left S₂.vertices (S₁.prev_mem hx₁)⟩
          rw [Circle.isStrictCyclicTriple_iff_rotate (x := S₁.next x)]
          exact (htrip_v2_iff hb ha).mp htr_b.rotate
        exact hindep x hx₁ hx₂
          (areOverlapped_iff_endpoints.mpr ⟨rfl, Or.inr (Or.inr (hpxv ▸ htr_b'))⟩)
      · rw [hφ_of_ne hpxv] at htr_b
        exact hindep x hx₁ hx₂ (areOverlapped_iff_endpoints.mpr ⟨rfl, Or.inr (Or.inr htr_b)⟩)
  have hcross : ∀ e₁ ∈ S₁.edges, ∀ e₂ ∈ S₂.edges,
      (Crosses e₁ e₂ ↔ Crosses e₁ (φ e₂.1, φ e₂.2)) := by
    intro ⟨a₁, b₁⟩ he₁ ⟨a₂, b₂⟩ he₂
    have ha₁ : a₁ ∈ W := Finset.mem_union_left _ (S₁.edges_subset _ he₁).1
    have hb₁ : b₁ ∈ W := Finset.mem_union_left _ (S₁.edges_subset _ he₁).2
    have ha₂ : a₂ ∈ W := Finset.mem_union_right _ (S₂.edges_subset _ he₂).1
    have hb₂ : b₂ ∈ W := Finset.mem_union_right _ (S₂.edges_subset _ he₂).2
    by_cases h1v : a₁ = v ∨ b₁ = v
    · by_cases h2v : a₂ = v ∨ b₂ = v
      · have hc_lhs : ¬ Crosses (a₁, b₁) (a₂, b₂) := by
          intro hc
          have hne := hc.ne_endpoints
          dsimp only at hne
          rcases h1v with ha1v | hb1v <;> rcases h2v with ha2v | hb2v
          · exact hne.2.2.1 (ha1v.trans ha2v.symm)
          · exact hne.2.2.2.1 (ha1v.trans hb2v.symm)
          · exact hne.2.2.2.2.1 (hb1v.trans ha2v.symm)
          · exact hne.2.2.2.2.2 (hb1v.trans hb2v.symm)
        have hc_rhs : ¬ Crosses (a₁, b₁) (φ a₂, φ b₂) := by
          have hnot_sep_of : ∀ {y₁ y₂ : Circle},
              y₁ ∈ ({u₁, w₁} : Finset Circle) → y₂ ∈ ({u₂, w₂} : Finset Circle) →
              ¬ Circle.Separates v y₁ v₂ y₂ := by
            intro y₁ y₂ hy₁ hy₂ hsep
            have hy₁_ge : Circle.angleDiff v w₁ ≤ Circle.angleDiff v y₁ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁
              rcases hy₁ with rfl | rfl <;> linarith
            have hy₂_le : Circle.angleDiff v y₂ ≤ Circle.angleDiff v u₂ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy₂
              rcases hy₂ with rfl | rfl <;> linarith
            have hy₂_pos : Circle.angleDiff v v₂ < Circle.angleDiff v y₂ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy₂
              rcases hy₂ with rfl | rfl
              · exact hv_v2_lt hu₂_A
              · exact hv₂_lt_w₂
            rw [Circle.separates_iff] at hsep
            rcases hsep with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
            · have h1 := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp ht1
              have h2 := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp ht2.rotate.rotate
              linarith
            · have h1 := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp ht1
              have h2 := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp ht2.rotate.rotate
              linarith
          rcases h1v with ha1v | hb1v <;> rcases h2v with ha2v | hb2v
          · have hb₁_eq : b₁ = w₁ := by
              dsimp only [w₁]; rw [← ha1v]; exact eq_next_of_edge_mem he₁
            have hb₂_eq : b₂ = w₂ := by
              dsimp only [w₂]; rw [← ha2v]; exact eq_next_of_edge_mem he₂
            rw [ha1v, hb₁_eq, ha2v, hφ_v, hb₂_eq, hφ_of_ne (S₂.next_ne hv₂).symm, crosses_iff]
            exact hnot_sep_of (by simp [u₁, w₁]) (by simp [u₂, w₂])
          · have hb₁_eq : b₁ = w₁ := by
              dsimp only [w₁]; rw [← ha1v]; exact eq_next_of_edge_mem he₁
            have ha₂_eq : a₂ = u₂ := by
              dsimp only [u₂]; rw [← hb2v]; exact eq_prev_of_edge_mem he₂
            rw [ha1v, hb₁_eq, hb2v, ha₂_eq, hφ_of_ne (S₂.prev_ne hv₂), hφ_v, crosses_iff,
              Circle.separates_swap_right]
            exact hnot_sep_of (by simp [u₁, w₁]) (by simp [u₂, w₂])
          · have ha₁_eq : a₁ = u₁ := by
              dsimp only [u₁]; rw [← hb1v]; exact eq_prev_of_edge_mem he₁
            have hb₂_eq : b₂ = w₂ := by
              dsimp only [w₂]; rw [← ha2v]; exact eq_next_of_edge_mem he₂
            rw [hb1v, ha₁_eq, ha2v, hb₂_eq, hφ_v, hφ_of_ne (S₂.next_ne hv₂).symm, crosses_iff,
              Circle.separates_swap_left]
            exact hnot_sep_of (by simp [u₁, w₁]) (by simp [u₂, w₂])
          · have ha₁_eq : a₁ = u₁ := by
              dsimp only [u₁]; rw [← hb1v]; exact eq_prev_of_edge_mem he₁
            have ha₂_eq : a₂ = u₂ := by
              dsimp only [u₂]; rw [← hb2v]; exact eq_prev_of_edge_mem he₂
            rw [hb1v, ha₁_eq, hb2v, ha₂_eq, hφ_of_ne (S₂.prev_ne hv₂), hφ_v, crosses_iff,
              Circle.separates_swap_left, Circle.separates_swap_right]
            exact hnot_sep_of (by simp [u₁, w₁]) (by simp [u₂, w₂])
        exact ⟨fun h ↦ (hc_lhs h).elim, fun h ↦ (hc_rhs h).elim⟩
      · push Not at h2v
        rw [hφ_of_ne h2v.1, hφ_of_ne h2v.2]
    · push Not at h1v
      rw [crosses_iff, crosses_iff]
      dsimp only
      rw [Circle.separates_iff, Circle.separates_iff]
      conv_rhs =>
        rw [← hφ_of_ne h1v.1, ← hφ_of_ne h1v.2,
          hφ_trip a₁ ha₁ a₂ ha₂ b₁ hb₁, hφ_trip b₁ hb₁ b₂ hb₂ a₁ ha₁,
          hφ_trip a₁ ha₁ b₂ hb₂ b₁ hb₁, hφ_trip b₁ hb₁ a₂ ha₂ a₁ ha₁]
  have hlink : ∀ a ∈ S₁.vertices, ∀ b ∈ S₂.vertices,
      (IsLinkableBetween S₁ S₂ a b ↔ IsLinkableBetween S₁ S₂' a (φ b)) := by
    intro a ha b hb
    by_cases hbv : b = v
    · rw [hbv]
      have hl_false : ¬ IsLinkableBetween S₁ S₂ a v := fun h ↦
        (h.notMem_vertices hS₁ hS₂).2.1 hv₁
      have hr_false : ¬ IsLinkableBetween S₁ S₂' a (φ v) := by
        intro h
        rw [hφ_v, isLinkableBetween_iff] at h
        have hsn : S₂'.next v₂ = w₂ := by
          rw [← hφ_v, hS₂'_next v hv₂, hφ_of_ne (S₂.next_ne hv₂).symm]
        have hsp : S₂'.prev v₂ = u₂ := by
          rw [← hφ_v, hS₂'_prev v hv₂, hφ_of_ne (S₂.prev_ne hv₂)]
        rw [hsn, hsp] at h
        have htr2_v : Circle.IsStrictCyclicTriple w₂ a u₂ := h.2.2.2
        have hav : a ≠ v := by
          intro hav
          rw [hav] at h
          have ht := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htr₁).mp h.2.2.1
          linarith
        have hpa : S₁.prev a ≠ v := by
          intro hp
          have ha_eq : a = w₁ := by dsimp only [w₁]; rw [← hp, S₁.next_prev ha]
          rw [ha_eq] at htr2_v
          have ht := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htr₂).mp htr2_v
          linarith
        have hna : S₁.next a ≠ v := by
          intro hn
          have ha_eq : a = u₁ := by dsimp only [u₁]; rw [← hn, S₁.prev_next ha]
          rw [ha_eq] at htr2_v
          have ht := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htr₂).mp htr2_v
          linarith
        have htr1 : Circle.IsStrictCyclicTriple (S₁.next a) v (S₁.prev a) := by
          rw [Circle.isStrictCyclicTriple_iff_rotate (x := S₁.next a)]
          have hv2_rot : Circle.IsStrictCyclicTriple v₂ (S₁.prev a) (S₁.next a) :=
            h.2.2.1.rotate
          exact (htrip_v2_iff
            (Finset.mem_erase.mpr ⟨hpa, Finset.mem_union_left _ (S₁.prev_mem ha)⟩)
            (Finset.mem_erase.mpr ⟨hna, Finset.mem_union_left _ (S₁.next_mem ha)⟩)).mp hv2_rot
        exact hl_false ⟨ha, hv₂, htr1, htr2_v⟩
      exact ⟨fun h ↦ (hl_false h).elim, fun h ↦ (hr_false h).elim⟩
    · by_cases hav : a = v
      · rw [hav]
        have hl_false : ¬ IsLinkableBetween S₁ S₂ v b := fun h ↦
          (h.notMem_vertices hS₁ hS₂).1 hv₂
        have hr_false : ¬ IsLinkableBetween S₁ S₂' v (φ b) := by
          intro h
          have hb_eq : φ b = b := hφ_of_ne hbv
          have hsn : S₂'.next b = φ (S₂.next b) := by
            conv_lhs => rw [← hb_eq]
            exact hS₂'_next b hb
          have hsp : S₂'.prev b = φ (S₂.prev b) := by
            conv_lhs => rw [← hb_eq]
            exact hS₂'_prev b hb
          rw [hb_eq, isLinkableBetween_iff, hsn, hsp] at h
          have hpb : S₂.prev b ≠ v := by
            intro hp
            have hb_eq' : b = w₂ := by dsimp only [w₂]; rw [← hp, S₂.next_prev hb]
            rw [hb_eq'] at h
            have ht := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htr₁).mp h.2.2.1
            linarith
          have hnb : S₂.next b ≠ v := by
            intro hn
            have hb_eq' : b = u₂ := by dsimp only [u₂]; rw [← hn, S₂.prev_next hb]
            rw [hb_eq'] at h
            have ht := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htr₁).mp h.2.2.1
            linarith
          rw [hφ_of_ne hnb, hφ_of_ne hpb] at h
          exact hl_false ⟨hv₁, hb, h.2.2.1, h.2.2.2⟩
        exact ⟨fun h ↦ (hl_false h).elim, fun h ↦ (hr_false h).elim⟩
      · have hb_eq : φ b = b := hφ_of_ne hbv
        have ha_eq : φ a = a := hφ_of_ne hav
        have hnext_b : S₂'.next b = φ (S₂.next b) := by
          conv_lhs => rw [← hb_eq]
          exact hS₂'_next b hb
        have hprev_b : S₂'.prev b = φ (S₂.prev b) := by
          conv_lhs => rw [← hb_eq]
          exact hS₂'_prev b hb
        have hb₂' : b ∈ S₂'.vertices := hb_eq ▸ Finset.mem_image_of_mem _ hb
        rw [isLinkableBetween_iff, isLinkableBetween_iff, hb_eq, hnext_b, hprev_b]
        have hW : a ∈ W ∧ b ∈ W ∧ S₁.next a ∈ W ∧ S₁.prev a ∈ W ∧
            S₂.next b ∈ W ∧ S₂.prev b ∈ W :=
          ⟨Finset.mem_union_left _ ha, Finset.mem_union_right _ hb,
            Finset.mem_union_left _ (S₁.next_mem ha), Finset.mem_union_left _ (S₁.prev_mem ha),
            Finset.mem_union_right _ (S₂.next_mem hb), Finset.mem_union_right _ (S₂.prev_mem hb)⟩
        refine and_congr_right fun _ ↦
          and_congr ⟨fun _ ↦ hb₂', fun _ ↦ hb⟩ (and_congr Iff.rfl ?_)
        conv_rhs =>
          rw [← ha_eq, hφ_trip (S₂.next b) hW.2.2.2.2.1 a hW.1 (S₂.prev b) hW.2.2.2.2.2]
  refine ⟨S₂', φ, hS₂'_star, hindep', hcard_lt, ⟨?_, hφ_inj2, ?_⟩, hS₂'_edges, hcross, hlink⟩
  · intro x hx
    exact Finset.mem_image_of_mem _ hx
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x, hx, rfl⟩

/-- **Observation (`obs_linkable_observation`)**: Given two mutually independent stars `S₁` and
`S₂`, there exist vertex-disjoint, mutually independent stars `S₁'` and `S₂'` isomorphic as
directed graphs to `S₁` and `S₂` respectively, preserving edge crossings and linkable pairs. -/
theorem obs_linkable_observation {S₁ S₂ : CyclicPolygon} (hS₁ : S₁.IsStar) (hS₂ : S₂.IsStar)
    (hindep : MutuallyIndependent S₁ S₂) :
    ∃ S₁' S₂' : CyclicPolygon, ∃ φ₁ : Circle → Circle, ∃ φ₂ : Circle → Circle,
      S₁'.IsStar ∧ S₂'.IsStar ∧ MutuallyIndependent S₁' S₂' ∧
      Disjoint S₁'.vertices S₂'.vertices ∧
      Set.BijOn φ₁ S₁.vertices S₁'.vertices ∧
      Set.BijOn φ₂ S₂.vertices S₂'.vertices ∧
      (∀ u ∈ S₁.vertices, ∀ v ∈ S₁.vertices, ((u, v) ∈ S₁.edges ↔ (φ₁ u, φ₁ v) ∈ S₁'.edges)) ∧
      (∀ u ∈ S₂.vertices, ∀ v ∈ S₂.vertices, ((u, v) ∈ S₂.edges ↔ (φ₂ u, φ₂ v) ∈ S₂'.edges)) ∧
      (∀ e₁ ∈ S₁.edges, ∀ e₂ ∈ S₂.edges,
        (Crosses e₁ e₂ ↔ Crosses (φ₁ e₁.1, φ₁ e₁.2) (φ₂ e₂.1, φ₂ e₂.2))) ∧
      (∀ v₁ ∈ S₁.vertices, ∀ v₂ ∈ S₂.vertices,
        (IsLinkableBetween S₁ S₂ v₁ v₂ ↔ IsLinkableBetween S₁' S₂' (φ₁ v₁) (φ₂ v₂))) := by
  classical
  suffices h : ∀ (n : ℕ) (S₁ S₂ : CyclicPolygon),
      sharedVertexCount S₁ S₂ = n →
      S₁.IsStar → S₂.IsStar → MutuallyIndependent S₁ S₂ →
      ∃ S₁' S₂' : CyclicPolygon, ∃ φ₁ φ₂ : Circle → Circle,
        S₁'.IsStar ∧ S₂'.IsStar ∧ MutuallyIndependent S₁' S₂' ∧
        Disjoint S₁'.vertices S₂'.vertices ∧
        Set.BijOn φ₁ S₁.vertices S₁'.vertices ∧
        Set.BijOn φ₂ S₂.vertices S₂'.vertices ∧
        (∀ u ∈ S₁.vertices, ∀ v ∈ S₁.vertices, ((u, v) ∈ S₁.edges ↔ (φ₁ u, φ₁ v) ∈ S₁'.edges)) ∧
        (∀ u ∈ S₂.vertices, ∀ v ∈ S₂.vertices, ((u, v) ∈ S₂.edges ↔ (φ₂ u, φ₂ v) ∈ S₂'.edges)) ∧
        (∀ e₁ ∈ S₁.edges, ∀ e₂ ∈ S₂.edges,
          (Crosses e₁ e₂ ↔ Crosses (φ₁ e₁.1, φ₁ e₁.2) (φ₂ e₂.1, φ₂ e₂.2))) ∧
        (∀ v₁ ∈ S₁.vertices, ∀ v₂ ∈ S₂.vertices,
          (IsLinkableBetween S₁ S₂ v₁ v₂ ↔ IsLinkableBetween S₁' S₂' (φ₁ v₁) (φ₂ v₂))) from
    h _ S₁ S₂ rfl hS₁ hS₂ hindep
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S₁ S₂ hcard hS₁ hS₂ hindep
    by_cases hdisj : Disjoint S₁.vertices S₂.vertices
    · refine ⟨S₁, S₂, id, id, hS₁, hS₂, hindep, hdisj, Set.bijOn_id _, Set.bijOn_id _,
        fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ _ ↦ Iff.rfl,
        fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ _ ↦ Iff.rfl⟩
    · rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨v, hv₁, hv₂⟩ := hdisj
      have hne_prev : S₁.prev v ≠ S₂.prev v := fun heq ↦
        hindep v hv₁ hv₂ (areOverlapped_iff_endpoints.mpr ⟨rfl, Or.inl heq⟩)
      rcases Circle.isStrictCyclicTriple_or_swap_of_ne (S₁.prev_ne hv₁) (S₂.prev_ne hv₂).symm
        hne_prev.symm with hu₁₂ | hu₂₁
      · obtain ⟨S₂a, φa, hS₂a, hindepa, hlt_a, hbij_a, hedges_a, hcross_a, hlink_a⟩ :=
          branch1_split hS₁ hS₂ hindep hv₁ hv₂ hu₁₂
        obtain ⟨S₁', S₂', ψ₁, ψ₂, hS₁', hS₂', hindep', hdisj', hbij₁', hbij₂', he₁', he₂',
          hc', hl'⟩ := ih (sharedVertexCount S₁ S₂a) (hcard ▸ hlt_a) S₁ S₂a rfl
          hS₁ hS₂a hindepa
        refine ⟨S₁', S₂', ψ₁, ψ₂ ∘ φa, hS₁', hS₂', hindep', hdisj', hbij₁', hbij₂'.comp hbij_a,
          he₁', ?_, ?_, ?_⟩
        · intro u hu w hw
          exact (hedges_a u hu w hw).trans (he₂' (φa u) (hbij_a.mapsTo hu) (φa w)
            (hbij_a.mapsTo hw))
        · intro e₁ he₁ e₂ he₂
          have he₂a : (φa e₂.1, φa e₂.2) ∈ S₂a.edges :=
            (hedges_a e₂.1 (S₂.edges_subset _ he₂).1 e₂.2 (S₂.edges_subset _ he₂).2).mp he₂
          exact (hcross_a e₁ he₁ e₂ he₂).trans (hc' e₁ he₁ (φa e₂.1, φa e₂.2) he₂a)
        · intro v₁ hv₁' v₂ hv₂'
          exact (hlink_a v₁ hv₁' v₂ hv₂').trans (hl' v₁ hv₁' (φa v₂) (hbij_a.mapsTo hv₂'))
      · have hu₂₁' : Circle.IsStrictCyclicTriple (S₂.prev v) v (S₁.prev v) := hu₂₁.rotate
        obtain ⟨S₁a, φa, hS₁a, hindepa, hlt_a, hbij_a, hedges_a, hcross_a, hlink_a⟩ :=
          branch1_split hS₂ hS₁ (mutuallyIndependent_symm.mp hindep) hv₂ hv₁ hu₂₁'
        have hlt_a' : sharedVertexCount S₁a S₂ < n := by
          dsimp only [sharedVertexCount] at hlt_a hcard ⊢
          rw [← hcard]
          simpa only [Finset.inter_comm] using hlt_a
        obtain ⟨S₁', S₂', ψ₁, ψ₂, hS₁', hS₂', hindep', hdisj', hbij₁', hbij₂', he₁', he₂',
          hc', hl'⟩ := ih (sharedVertexCount S₁a S₂) hlt_a' S₁a S₂ rfl
          hS₁a hS₂ (mutuallyIndependent_symm.mpr hindepa)
        refine ⟨S₁', S₂', ψ₁ ∘ φa, ψ₂, hS₁', hS₂', hindep', hdisj', hbij₁'.comp hbij_a, hbij₂',
          ?_, he₂', ?_, ?_⟩
        · intro u hu w hw
          exact (hedges_a u hu w hw).trans (he₁' (φa u) (hbij_a.mapsTo hu) (φa w)
            (hbij_a.mapsTo hw))
        · intro e₁ he₁ e₂ he₂
          have he₁a : (φa e₁.1, φa e₁.2) ∈ S₁a.edges :=
            (hedges_a e₁.1 (S₁.edges_subset _ he₁).1 e₁.2 (S₁.edges_subset _ he₁).2).mp he₁
          rw [crosses_comm, hcross_a e₂ he₂ e₁ he₁, crosses_comm]
          exact hc' (φa e₁.1, φa e₁.2) he₁a e₂ he₂
        · intro v₁ hv₁' v₂ hv₂'
          rw [isLinkableBetween_comm, hlink_a v₂ hv₂' v₁ hv₁', isLinkableBetween_comm]
          exact hl' (φa v₁) (hbij_a.mapsTo hv₁') v₂ hv₂'

end VertexSplitting

end CyclicPolygon

end Papers.arxiv_2601_14585

