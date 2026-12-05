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

public import Papers.arxiv_2601_14585.PathSplitting

/-!
# Star Subdivision Along Two Linkable Pairs

Formalization of Lemma `la_star_subdivision` and its lift to star decompositions from Section 2
of Tomoki Nakamigawa, *Star Decompositions of a Cyclic Polygon* (`arXiv:2601.14585`).

## Main declarations

- `CyclicPolygon.la_star_subdivision`:
  Lemma `la_star_subdivision` subdividing two stars along two distinct linkable pairs.
- `CyclicPolygon.isLinkableBetween_mem_sdiff`:
  any linkable pair between distinct stars of a star decomposition `D` belongs to
  `P.linkablePairs \ D`.
- `CyclicPolygon.IsStarDecomp.starSubdivision`:
  subdividing two stars in a star decomposition `D` with two linkable pairs produces a strictly
  larger star decomposition of `P`.

## Source correspondence

- `scr2512.tex` (`arXiv:2601.14585`, Section 2):
  - Lemma \ref{la_star_subdivision}: `CyclicPolygon.la_star_subdivision`,
    `CyclicPolygon.IsStarDecomp.starSubdivision`.

## Formalization notes

None.
-/

@[expose] public section

open Real Set

namespace Papers.arxiv_2601_14585

namespace CyclicPolygon

section StarSubdivisionSection

private noncomputable def closedSubdivArc (S₁ S₂ : CyclicPolygon) (p q : Circle) :
    Finset Circle := by
  classical
  exact closedArc (S₁.vertices ∪ S₂.vertices) p q

private lemma edgesSharePoint_swap_left' {a b : Circle} {f : Circle × Circle}
    (h : EdgesSharePoint (b, a) f) : EdgesSharePoint (a, b) f := by
  rw [edgesSharePoint_def] at h ⊢
  rcases h with h1 | h1 | h1 | h1 | h1
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((Circle.separates_swap_left a b f.1 f.2).mp h1))))

private lemma edgesSharePoint_swap_right' {e : Circle × Circle} {c d : Circle}
    (h : EdgesSharePoint e (d, c)) : EdgesSharePoint e (c, d) :=
  edgesSharePoint_symm (edgesSharePoint_swap_left' (edgesSharePoint_symm h))

private lemma path_mem_four_regions_of_linkable {S₁ S₂ : CyclicPolygon}
    (hS₁ : S₁.IsStar) (hS₂ : S₂.IsStar) {u₁ u₂ v₁ v₂ : Circle}
    (hu : IsLinkableBetween S₁ S₂ u₁ u₂) (hv : IsLinkableBetween S₁ S₂ v₁ v₂)
    (huv : (u₁, u₂) ≠ (v₁, v₂))
    {p₁ p₂ p₃ p₄ : Circle} (hq : CyclicQuad p₁ p₂ p₃ p₄)
    (hquad : (p₁ = u₁ ∧ p₂ = v₁ ∧ p₃ = u₂ ∧ p₄ = v₂) ∨
      (p₁ = u₁ ∧ p₂ = v₂ ∧ p₃ = u₂ ∧ p₄ = v₁)) :
    (∀ v ∈ pathInt S₂ u₂ v₂,
        Circle.IsStrictCyclicTriple p₂ v p₃ ∨ Circle.IsStrictCyclicTriple p₄ v p₁) ∧
      (∀ e ∈ pathEdges S₂ u₂ v₂,
        (e.1 ∈ closedSubdivArc S₁ S₂ p₂ p₃ ∧ e.2 ∈ closedSubdivArc S₁ S₂ p₄ p₁) ∨
        (e.1 ∈ closedSubdivArc S₁ S₂ p₄ p₁ ∧ e.2 ∈ closedSubdivArc S₁ S₂ p₂ p₃)) ∧
      (∀ v ∈ pathInt S₁ v₁ u₁,
        Circle.IsStrictCyclicTriple p₁ v p₂ ∨ Circle.IsStrictCyclicTriple p₃ v p₄) ∧
      (∀ e ∈ pathEdges S₁ v₁ u₁,
        (e.1 ∈ closedSubdivArc S₁ S₂ p₁ p₂ ∧ e.2 ∈ closedSubdivArc S₁ S₂ p₃ p₄) ∨
        (e.1 ∈ closedSubdivArc S₁ S₂ p₃ p₄ ∧ e.2 ∈ closedSubdivArc S₁ S₂ p₁ p₂)) := by
  classical
  obtain ⟨hu₁₂, hv₁₂, hcross⟩ := hu.crosses_of_ne hS₁ hS₂ hv huv
  obtain ⟨hu₁_n2, hu₂_n1, hu_ne⟩ := hu.notMem_vertices hS₁ hS₂
  obtain ⟨hv₁_n2, hv₂_n1, hv_ne⟩ := hv.notMem_vertices hS₁ hS₂
  set V := S₁.vertices ∪ S₂.vertices
  have hV_arc : ∀ p q : Circle, closedSubdivArc S₁ S₂ p q = closedArc V p q :=
    fun _ _ ↦ rfl
  have hne12 : p₁ ≠ p₂ := hq.triple₁₂₃.ne_one_two
  have hne23 : p₂ ≠ p₃ := hq.triple₁₂₃.ne_two_three
  have hne34 : p₃ ≠ p₄ := hq.triple₁₃₄.ne_two_three
  have hne14 : p₁ ≠ p₄ := hq.triple₁₃₄.ne_three_one.symm
  have hcross13 : ∀ {x y : Circle}, (x, y) ∈ S₁.edges ∨ (x, y) ∈ S₂.edges →
      x ∉ ({u₁, u₂, v₁, v₂} : Finset Circle) → y ∉ ({u₁, u₂, v₁, v₂} : Finset Circle) →
      Circle.Separates p₁ p₃ x y ∧ Circle.Separates p₂ p₄ x y := by
    intro x y hxy hx_n hy_n
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_n hy_n
    have hsp_u := hu.edgesSharePoint hS₁ hS₂ hxy
    have hsp_v := hv.edgesSharePoint hS₁ hS₂ hxy
    rw [edgesSharePoint_def] at hsp_u hsp_v
    have hsep_u : Circle.Separates x y u₁ u₂ := by
      rcases hsp_u with h | h | h | h | h
      · exact (hx_n.1 h.symm).elim
      · exact (hy_n.1 h.symm).elim
      · exact (hx_n.2.1 h.symm).elim
      · exact (hy_n.2.1 h.symm).elim
      · exact (Circle.separates_comm _ _ _ _).mp h
    have hsep_v : Circle.Separates x y v₁ v₂ := by
      rcases hsp_v with h | h | h | h | h
      · exact (hx_n.2.2.1 h.symm).elim
      · exact (hy_n.2.2.1 h.symm).elim
      · exact (hx_n.2.2.2 h.symm).elim
      · exact (hy_n.2.2.2 h.symm).elim
      · exact (Circle.separates_comm _ _ _ _).mp h
    rw [Circle.separates_comm] at hsep_u hsep_v
    rcases hquad with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨hsep_u, hsep_v⟩
    · exact ⟨hsep_u, (Circle.separates_swap_left _ _ _ _).mp hsep_v⟩
  have hcross_left : ∀ {x y : Circle}, (x, y) ∈ S₁.edges ∨ (x, y) ∈ S₂.edges →
      (x = p₁ ∨ x = p₃) → y ∉ ({p₁, p₂, p₃, p₄} : Finset Circle) →
      Circle.Separates p₂ p₄ x y := by
    intro x y hxy hx hy
    have hy' : y ∉ ({u₁, u₂, v₁, v₂} : Finset Circle) := by
      rcases hquad with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        simpa [or_comm, or_left_comm] using hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
    have hsp_v := hv.edgesSharePoint hS₁ hS₂ hxy
    rw [edgesSharePoint_def] at hsp_v
    have hx_nv : x ≠ v₁ ∧ x ≠ v₂ := by
      rcases hquad with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rcases hx with rfl | rfl
      · exact ⟨hne12, hne14⟩
      · exact ⟨hne23.symm, hne34⟩
      · exact ⟨hne14, hne12⟩
      · exact ⟨hne34, hne23.symm⟩
    have hsep_v : Circle.Separates v₁ v₂ x y := by
      rcases hsp_v with h | h | h | h | h
      · exact (hx_nv.1 h.symm).elim
      · exact (hy'.2.2.1 h.symm).elim
      · exact (hx_nv.2 h.symm).elim
      · exact (hy'.2.2.2 h.symm).elim
      · exact h
    rcases hquad with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact hsep_v
    · exact (Circle.separates_swap_left _ _ _ _).mp hsep_v
  have hcross_right : ∀ {x y : Circle}, (x, y) ∈ S₁.edges ∨ (x, y) ∈ S₂.edges →
      (x = p₂ ∨ x = p₄) → y ∉ ({p₁, p₂, p₃, p₄} : Finset Circle) →
      Circle.Separates p₁ p₃ x y := by
    intro x y hxy hx hy
    have hy' : y ∉ ({u₁, u₂, v₁, v₂} : Finset Circle) := by
      rcases hquad with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        simpa [or_comm, or_left_comm] using hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
    have hsp_u := hu.edgesSharePoint hS₁ hS₂ hxy
    rw [edgesSharePoint_def] at hsp_u
    have hx_nu : x ≠ u₁ ∧ x ≠ u₂ := by
      rcases hquad with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rcases hx with rfl | rfl
      · exact ⟨hne12.symm, hne23⟩
      · exact ⟨hne14.symm, hne34.symm⟩
      · exact ⟨hne12.symm, hne23⟩
      · exact ⟨hne14.symm, hne34.symm⟩
    have hsep_u : Circle.Separates u₁ u₂ x y := by
      rcases hsp_u with h | h | h | h | h
      · exact (hx_nu.1 h.symm).elim
      · exact (hy'.1 h.symm).elim
      · exact (hx_nu.2 h.symm).elim
      · exact (hy'.2.1 h.symm).elim
      · exact h
    rcases hquad with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> exact hsep_u
  have hp2_not : ∀ x ∈ pathInt S₂ u₂ v₂, x ∉ ({u₁, u₂, v₁, v₂} : Finset Circle) := by
    intro x hx
    have hx2 : x ∈ S₂.vertices := pathInt_subset hu.2.1 hx
    have hnot := notMem_pathInt_endpoints hS₂ hu.2.1 hv.2.1 hv₁₂
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hu₁_n2 (h ▸ hx2), fun h ↦ hnot.1 (h ▸ hx),
      fun h ↦ hv₁_n2 (h ▸ hx2), fun h ↦ hnot.2 (h ▸ hx)⟩
  have hq1_not : ∀ x ∈ pathInt S₁ v₁ u₁, x ∉ ({u₁, u₂, v₁, v₂} : Finset Circle) := by
    intro x hx
    have hx1 : x ∈ S₁.vertices := pathInt_subset hv.1 hx
    have hnot := notMem_pathInt_endpoints hS₁ hv.1 hu.1 hu₁₂.symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hnot.2 (h ▸ hx), fun h ↦ hu₂_n1 (h ▸ hx1),
      fun h ↦ hnot.1 (h ▸ hx), fun h ↦ hv₂_n1 (h ▸ hx1)⟩
  have hp_not' : ∀ x, x ∉ ({u₁, u₂, v₁, v₂} : Finset Circle) →
      x ∉ ({p₁, p₂, p₃, p₄} : Finset Circle) := by
    intro x hx
    rcases hquad with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simpa [or_comm, or_left_comm] using hx
  have hS2_next : S₂.next u₂ ≠ v₂ → Circle.IsStrictCyclicTriple p₄ (S₂.next u₂) p₁ := by
    intro hne
    have hyV : S₂.next u₂ ∈ S₂.vertices := S₂.next_mem hu.2.1
    have hynot : S₂.next u₂ ∉ ({p₁, p₂, p₃, p₄} : Finset Circle) := by
      apply hp_not'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hu₁_n2 (h ▸ hyV), (S₂.next_ne hu.2.1).symm,
        fun h ↦ hv₁_n2 (h ▸ hyV), hne⟩
    have hbw := (isStrictCyclicTriple_between_of_wedge
      (S₂.prev_vertex_next_isStrictCyclicTriple hu.2.1) hu.2.2.2).2
    rcases hquad with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hy31 : Circle.IsStrictCyclicTriple p₃ (S₂.next p₃) p₁ := hbw.rotate
      have hsep := hcross_left (Or.inr (S₂.next_edge_mem hu.2.1)) (Or.inr rfl) hynot
      have hy42 : Circle.IsStrictCyclicTriple p₄ (S₂.next p₃) p₂ := by
        rcases Circle.separates_iff.mp hsep with ⟨_, h'⟩ | ⟨_, h'⟩
        · exact h'
        · exact (hq.rotate.triple₁₂₃.asymm h').elim
      have ha := hq.angleDiff_lt
      have hy3 := hq.triple₃₁_iff.mp hy31
      rcases hq.triple₄₂_iff.mp hy42 with hlt | hgt
      · exfalso; linarith
      · exact hq.triple₄_iff.mpr hgt
    · have hy31 : Circle.IsStrictCyclicTriple p₃ (S₂.next p₃) p₁ := hbw.rotate
      have hsep := hcross_left (Or.inr (S₂.next_edge_mem hu.2.1)) (Or.inr rfl) hynot
      have hy42 : Circle.IsStrictCyclicTriple p₄ (S₂.next p₃) p₂ := by
        rcases Circle.separates_iff.mp hsep with ⟨_, h'⟩ | ⟨_, h'⟩
        · exact h'
        · exact (hq.rotate.triple₁₂₃.asymm h').elim
      have ha := hq.angleDiff_lt
      have hy3 := hq.triple₃₁_iff.mp hy31
      rcases hq.triple₄₂_iff.mp hy42 with hlt | hgt
      · exfalso; linarith
      · exact hq.triple₄_iff.mpr hgt
  have hP2_step : (∀ v ∈ pathInt S₂ u₂ v₂,
      Circle.IsStrictCyclicTriple p₂ v p₃ ∨ Circle.IsStrictCyclicTriple p₄ v p₁) ∧
      (∀ e ∈ pathEdges S₂ u₂ v₂,
        (e.1 ∈ closedSubdivArc S₁ S₂ p₂ p₃ ∧ e.2 ∈ closedSubdivArc S₁ S₂ p₄ p₁) ∨
        (e.1 ∈ closedSubdivArc S₁ S₂ p₄ p₁ ∧ e.2 ∈ closedSubdivArc S₁ S₂ p₂ p₃)) := by
    have hres := path_alternating_aux hS₂ hu.2.1 hv.2.1 hv₁₂
      (A := fun z ↦ z ∈ closedSubdivArc S₁ S₂ p₂ p₃)
      (B := fun z ↦ z ∈ closedSubdivArc S₁ S₂ p₄ p₁)
      (OA := fun z ↦ z ∈ V ∧ Circle.IsStrictCyclicTriple p₂ z p₃)
      (OB := fun z ↦ z ∈ V ∧ Circle.IsStrictCyclicTriple p₄ z p₁)
      (fun z hz ↦ by rw [hV_arc]; exact closedArc_of_lt hz.1 hz.2)
      (fun z hz ↦ by rw [hV_arc]; exact closedArc_of_lt hz.1 hz.2)
      ?_ ?_ ?_ ?_
    · refine ⟨fun v hv ↦ ?_, hres.2⟩
      rcases hres.1 v hv with h | h
      · exact Or.inl h.2
      · exact Or.inr h.2
    · intro heq
      rcases hquad with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · left
        rw [hV_arc, hV_arc, h3, h4]
        exact ⟨mem_closedArc_iff.mpr (Or.inr (Or.inl rfl)),
          mem_closedArc_iff.mpr (Or.inl rfl)⟩
      · exfalso
        have hbw := (isStrictCyclicTriple_between_of_wedge
          (S₂.prev_vertex_next_isStrictCyclicTriple hu.2.1) hu.2.2.2).2
        rw [heq, ← h1, ← h3, ← h2] at hbw
        exact hq.triple₁₂₃.asymm hbw.rotate
    · intro hne
      have hu₂A : u₂ ∈ closedSubdivArc S₁ S₂ p₂ p₃ := by
        rw [hV_arc]
        rcases hquad with ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩
        · rw [h3]; exact mem_closedArc_iff.mpr (Or.inr (Or.inl rfl))
        · rw [h3]; exact mem_closedArc_iff.mpr (Or.inr (Or.inl rfl))
      exact Or.inl ⟨hu₂A,
        Finset.mem_union_right _ (S₂.next_mem hu.2.1), hS2_next hne⟩
    · intro x hx_in ⟨_, hOA⟩
      have hx2 : x ∈ S₂.vertices := pathInt_subset hu.2.1 hx_in
      have hne_pair := hcross13 (Or.inr (S₂.next_edge_mem hx2)) (hp2_not x hx_in)
      constructor
      · intro hnb
        have hbw := (isStrictCyclicTriple_between_of_wedge
          (S₂.prev_vertex_next_isStrictCyclicTriple hv.2.1) hv.2.2.2).1
        have hpx : S₂.prev v₂ = x := (eq_prev_of_edge_mem (hnb ▸ S₂.next_edge_mem hx2)).symm
        have h1x2 : Circle.IsStrictCyclicTriple x v₂ v₁ := hpx ▸ hbw
        rcases hquad with ⟨_, _, _, h4⟩ | ⟨_, h2, _, h4⟩
        · rw [hV_arc, h4]; exact mem_closedArc_iff.mpr (Or.inl rfl)
        · exfalso
          have ha := hq.angleDiff_lt
          have hx2' := hq.triple₂_iff.mp hOA
          rw [← h2, ← h4] at h1x2
          rcases hq.triple₄₂_iff.mp h1x2.rotate.rotate with hlt | hgt <;> linarith
      · intro hnb
        have hynot : S₂.next x ∉ ({u₁, u₂, v₁, v₂} : Finset Circle) := by
          have hy2 : S₂.next x ∈ S₂.vertices := S₂.next_mem hx2
          have hxn : S₂.next x ≠ u₂ := by
            intro h
            obtain ⟨i, hi0, hil, rfl⟩ := mem_pathInt_iff.mp hx_in
            rw [← Function.iterate_succ_apply' S₂.next i u₂] at h
            have hspec := pathLen_spec hS₂ hu.2.1 hv.2.1 hv₁₂
            exact (IsStar.next_iterate_card hS₂ hu.2.1).2 (i + 1) (by omega)
              (by omega) h
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hu₁_n2 (h ▸ hy2), hxn, fun h ↦ hv₁_n2 (h ▸ hy2), hnb⟩
        have hsep := hne_pair hynot
        exact ⟨Finset.mem_union_right _ (S₂.next_mem hx2),
          hq.mem_openArc₄_of_mem_openArc₂ hOA hsep.1 hsep.2⟩
    · intro x hx_in ⟨_, hOB⟩
      have hx2 : x ∈ S₂.vertices := pathInt_subset hu.2.1 hx_in
      have hne_pair := hcross13 (Or.inr (S₂.next_edge_mem hx2)) (hp2_not x hx_in)
      constructor
      · intro hnb
        have hbw := (isStrictCyclicTriple_between_of_wedge
          (S₂.prev_vertex_next_isStrictCyclicTriple hv.2.1) hv.2.2.2).1
        have hpx : S₂.prev v₂ = x := (eq_prev_of_edge_mem (hnb ▸ S₂.next_edge_mem hx2)).symm
        have h1x2 : Circle.IsStrictCyclicTriple x v₂ v₁ := hpx ▸ hbw
        rcases hquad with ⟨_, h2, _, h4⟩ | ⟨_, h2, _, _⟩
        · exfalso
          have ha := hq.angleDiff_lt
          have hx4 := hq.triple₄_iff.mp hOB
          rw [← h2, ← h4] at h1x2
          have hx24 := hq.triple₂₄_iff.mp h1x2.rotate.rotate
          linarith
        · rw [hV_arc, h2]; exact mem_closedArc_iff.mpr (Or.inl rfl)
      · intro hnb
        have hynot : S₂.next x ∉ ({u₁, u₂, v₁, v₂} : Finset Circle) := by
          have hy2 : S₂.next x ∈ S₂.vertices := S₂.next_mem hx2
          have hxn : S₂.next x ≠ u₂ := by
            intro h
            obtain ⟨i, hi0, hil, rfl⟩ := mem_pathInt_iff.mp hx_in
            rw [← Function.iterate_succ_apply' S₂.next i u₂] at h
            have hspec := pathLen_spec hS₂ hu.2.1 hv.2.1 hv₁₂
            exact (IsStar.next_iterate_card hS₂ hu.2.1).2 (i + 1) (by omega)
              (by omega) h
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hu₁_n2 (h ▸ hy2), hxn, fun h ↦ hv₁_n2 (h ▸ hy2), hnb⟩
        have hsep := hne_pair hynot
        exact ⟨Finset.mem_union_right _ (S₂.next_mem hx2),
          hq.mem_openArc₂_of_mem_openArc₄ hOB hsep.1 hsep.2⟩
  have hQ1_step : (∀ v ∈ pathInt S₁ v₁ u₁,
      Circle.IsStrictCyclicTriple p₁ v p₂ ∨ Circle.IsStrictCyclicTriple p₃ v p₄) ∧
      (∀ e ∈ pathEdges S₁ v₁ u₁,
        (e.1 ∈ closedSubdivArc S₁ S₂ p₁ p₂ ∧ e.2 ∈ closedSubdivArc S₁ S₂ p₃ p₄) ∨
        (e.1 ∈ closedSubdivArc S₁ S₂ p₃ p₄ ∧ e.2 ∈ closedSubdivArc S₁ S₂ p₁ p₂)) := by
    have hres := path_alternating_aux hS₁ hv.1 hu.1 hu₁₂.symm
      (A := fun z ↦ z ∈ closedSubdivArc S₁ S₂ p₁ p₂)
      (B := fun z ↦ z ∈ closedSubdivArc S₁ S₂ p₃ p₄)
      (OA := fun z ↦ z ∈ V ∧ Circle.IsStrictCyclicTriple p₁ z p₂)
      (OB := fun z ↦ z ∈ V ∧ Circle.IsStrictCyclicTriple p₃ z p₄)
      (fun z hz ↦ by rw [hV_arc]; exact closedArc_of_lt hz.1 hz.2)
      (fun z hz ↦ by rw [hV_arc]; exact closedArc_of_lt hz.1 hz.2)
      ?_ ?_ ?_ ?_
    · refine ⟨fun v hv ↦ ?_, hres.2⟩
      rcases hres.1 v hv with h | h
      · exact Or.inl h.2
      · exact Or.inr h.2
    · intro heq
      rcases hquad with ⟨h1, h2, h3, _⟩ | ⟨h1, _, _, h4⟩
      · exfalso
        have hbw := (isStrictCyclicTriple_between_of_wedge
          (S₁.prev_vertex_next_isStrictCyclicTriple hu.1) hu.2.2.1).1
        have hpu : S₁.prev u₁ = v₁ := (eq_prev_of_edge_mem (heq ▸ S₁.next_edge_mem hv.1)).symm
        have htr : Circle.IsStrictCyclicTriple v₁ u₁ u₂ := hpu ▸ hbw
        rw [← h1, ← h2, ← h3] at htr
        exact hq.triple₁₂₃.asymm htr.rotate.rotate
      · right
        rw [hV_arc, hV_arc, h4, h1]
        exact ⟨mem_closedArc_iff.mpr (Or.inr (Or.inl rfl)),
          mem_closedArc_iff.mpr (Or.inl rfl)⟩
    · intro hne
      have hyV : S₁.next v₁ ∈ S₁.vertices := S₁.next_mem hv.1
      have hynot : S₁.next v₁ ∉ ({p₁, p₂, p₃, p₄} : Finset Circle) := by
        apply hp_not'
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne, fun h ↦ hu₂_n1 (h ▸ hyV), (S₁.next_ne hv.1).symm, fun h ↦ hv₂_n1 (h ▸ hyV)⟩
      have ha := hq.angleDiff_lt
      rcases hquad with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · have hbw := (isStrictCyclicTriple_between_of_wedge
          (S₁.prev_vertex_next_isStrictCyclicTriple hv.1) hv.2.2.1).2
        have hsep := hcross_right (Or.inl (S₁.next_edge_mem hv.1)) (Or.inl rfl) hynot
        have hy31 : Circle.IsStrictCyclicTriple p₃ (S₁.next p₂) p₁ := by
          rcases Circle.separates_iff.mp hsep with ⟨_, h'⟩ | ⟨_, h'⟩
          · exact h'
          · exact (hq.triple₁₂₃.asymm h').elim
        have hy3 := hq.triple₃₁_iff.mp hy31
        have hy24 := hq.triple₂₄_iff.mp hbw.rotate
        have hv1_A : p₂ ∈ closedSubdivArc S₁ S₂ p₁ p₂ := by
          rw [hV_arc]; exact mem_closedArc_iff.mpr (Or.inr (Or.inl rfl))
        exact Or.inl ⟨hv1_A, Finset.mem_union_left _ hyV, hq.triple₃_iff.mpr ⟨hy3, hy24.2⟩⟩
      · have hbw := (isStrictCyclicTriple_between_of_wedge
          (S₁.prev_vertex_next_isStrictCyclicTriple hv.1) hv.2.2.1).2
        have hsep := hcross_right (Or.inl (S₁.next_edge_mem hv.1)) (Or.inr rfl) hynot
        have hy13 : Circle.IsStrictCyclicTriple p₁ (S₁.next p₄) p₃ := by
          rcases Circle.separates_iff.mp hsep with ⟨h, _⟩ | ⟨h, _⟩
          · exact (hq.triple₁₃₄.asymm h.rotate).elim
          · exact h
        have hy13' := hq.triple₁₃_iff.mp hy13
        rcases hq.triple₄₂_iff.mp hbw.rotate with hlt | hgt
        · have hv1_B : p₄ ∈ closedSubdivArc S₁ S₂ p₃ p₄ := by
            rw [hV_arc]; exact mem_closedArc_iff.mpr (Or.inr (Or.inl rfl))
          exact Or.inr ⟨hv1_B, Finset.mem_union_left _ hyV, hq.triple₁_iff.mpr ⟨hy13'.1, hlt⟩⟩
        · exfalso; linarith
    · intro x hx_in ⟨_, hOA⟩
      have hx1 : x ∈ S₁.vertices := pathInt_subset hv.1 hx_in
      have hne_pair := hcross13 (Or.inl (S₁.next_edge_mem hx1)) (hq1_not x hx_in)
      constructor
      · intro hnb
        exfalso
        have hbw := (isStrictCyclicTriple_between_of_wedge
          (S₁.prev_vertex_next_isStrictCyclicTriple hu.1) hu.2.2.1).1
        have hpx : S₁.prev u₁ = x := (eq_prev_of_edge_mem (hnb ▸ S₁.next_edge_mem hx1)).symm
        have htr : Circle.IsStrictCyclicTriple x u₁ u₂ := hpx ▸ hbw
        have ha := hq.angleDiff_lt
        have hx1' := hq.triple₁_iff.mp hOA
        rcases hquad with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · have hx31 := hq.triple₃₁_iff.mp htr.rotate.rotate
          linarith
        · have hx31 := hq.triple₃₁_iff.mp htr.rotate.rotate
          linarith
      · intro hnb
        have hynot : S₁.next x ∉ ({u₁, u₂, v₁, v₂} : Finset Circle) := by
          have hy1 : S₁.next x ∈ S₁.vertices := S₁.next_mem hx1
          have hxn : S₁.next x ≠ v₁ := by
            intro h
            obtain ⟨i, hi0, hil, rfl⟩ := mem_pathInt_iff.mp hx_in
            rw [← Function.iterate_succ_apply' S₁.next i v₁] at h
            have hspec := pathLen_spec hS₁ hv.1 hu.1 hu₁₂.symm
            exact (IsStar.next_iterate_card hS₁ hv.1).2 (i + 1) (by omega)
              (by omega) h
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hnb, fun h ↦ hu₂_n1 (h ▸ hy1), hxn, fun h ↦ hv₂_n1 (h ▸ hy1)⟩
        have hsep := hne_pair hynot
        exact ⟨Finset.mem_union_left _ (S₁.next_mem hx1),
          hq.mem_openArc₃_of_mem_openArc₁ hOA hsep.1 hsep.2⟩
    · intro x hx_in ⟨_, hOB⟩
      have hx1 : x ∈ S₁.vertices := pathInt_subset hv.1 hx_in
      have hne_pair := hcross13 (Or.inl (S₁.next_edge_mem hx1)) (hq1_not x hx_in)
      constructor
      · intro hnb
        rcases hquad with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
          · rw [hV_arc]; exact mem_closedArc_iff.mpr (Or.inl rfl)
      · intro hnb
        have hynot : S₁.next x ∉ ({u₁, u₂, v₁, v₂} : Finset Circle) := by
          have hy1 : S₁.next x ∈ S₁.vertices := S₁.next_mem hx1
          have hxn : S₁.next x ≠ v₁ := by
            intro h
            obtain ⟨i, hi0, hil, rfl⟩ := mem_pathInt_iff.mp hx_in
            rw [← Function.iterate_succ_apply' S₁.next i v₁] at h
            have hspec := pathLen_spec hS₁ hv.1 hu.1 hu₁₂.symm
            exact (IsStar.next_iterate_card hS₁ hv.1).2 (i + 1) (by omega)
              (by omega) h
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hnb, fun h ↦ hu₂_n1 (h ▸ hy1), hxn, fun h ↦ hv₂_n1 (h ▸ hy1)⟩
        have hsep := hne_pair hynot
        exact ⟨Finset.mem_union_left _ (S₁.next_mem hx1),
          hq.mem_openArc₁_of_mem_openArc₃ hOB hsep.1 hsep.2⟩
  exact ⟨hP2_step.1, hP2_step.2, hQ1_step.1, hQ1_step.2⟩

private lemma subdiv_regions {S₁ S₂ : CyclicPolygon} (hS₁ : S₁.IsStar) (hS₂ : S₂.IsStar)
    {u₁ u₂ v₁ v₂ : Circle} (hu : IsLinkableBetween S₁ S₂ u₁ u₂)
    (hv : IsLinkableBetween S₁ S₂ v₁ v₂) (huv : (u₁, u₂) ≠ (v₁, v₂)) :
    Disjoint (pathInt S₂ u₂ v₂) (pathInt S₁ v₁ u₁) ∧
      ∀ e ∈ pathEdges S₂ u₂ v₂, ∀ f ∈ pathEdges S₁ v₁ u₁, EdgesSharePoint e f := by
  classical
  have hca : ∀ p q : Circle,
      closedSubdivArc S₁ S₂ p q = closedArc (S₁.vertices ∪ S₂.vertices) p q :=
    fun _ _ ↦ rfl
  obtain ⟨_, _, hcross⟩ := hu.crosses_of_ne hS₁ hS₂ hv huv
  rcases Circle.separates_iff.mp hcross with ⟨huv1, _⟩ | ⟨huv2, _⟩
  · have hq := cyclicQuad_of_separates hcross huv1
    obtain ⟨hp2, hp2e, hq1, hq1e⟩ :=
      path_mem_four_regions_of_linkable hS₁ hS₂ hu hv huv hq (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx2 hx1
      exact hq.disjoint_openArc_even_odd ⟨hp2 x hx2, hq1 x hx1⟩
    · intro e he f hf
      have hpe := hp2e e he
      have hqf := hq1e f hf
      simp only [hca] at hpe hqf
      rcases hpe with ⟨he1, he2⟩ | ⟨he1, he2⟩ <;> rcases hqf with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
      · exact edgesSharePoint_of_mem_closedArc_alternating hq.triple₁₂₃ hq.triple₁₃₄
          he1 he2 hf1 hf2
      · exact edgesSharePoint_swap_right' (edgesSharePoint_of_mem_closedArc_alternating
          hq.triple₁₂₃ hq.triple₁₃₄ he1 he2 hf2 hf1)
      · exact edgesSharePoint_swap_left' (edgesSharePoint_of_mem_closedArc_alternating
          hq.triple₁₂₃ hq.triple₁₃₄ he2 he1 hf1 hf2)
      · exact edgesSharePoint_swap_left' (edgesSharePoint_swap_right'
          (edgesSharePoint_of_mem_closedArc_alternating hq.triple₁₂₃ hq.triple₁₃₄
            he2 he1 hf2 hf1))
  · have hq := cyclicQuad_of_separates
      ((Circle.separates_swap_right _ _ _ _).mp hcross) huv2
    obtain ⟨hp2, hp2e, hq1, hq1e⟩ :=
      path_mem_four_regions_of_linkable hS₁ hS₂ hu hv huv hq (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx2 hx1
      exact hq.disjoint_openArc_even_odd ⟨hp2 x hx2, hq1 x hx1⟩
    · intro e he f hf
      have hpe := hp2e e he
      have hqf := hq1e f hf
      simp only [hca] at hpe hqf
      rcases hpe with ⟨he1, he2⟩ | ⟨he1, he2⟩ <;> rcases hqf with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
      · exact edgesSharePoint_of_mem_closedArc_alternating hq.triple₁₂₃ hq.triple₁₃₄
          he1 he2 hf1 hf2
      · exact edgesSharePoint_swap_right' (edgesSharePoint_of_mem_closedArc_alternating
          hq.triple₁₂₃ hq.triple₁₃₄ he1 he2 hf2 hf1)
      · exact edgesSharePoint_swap_left' (edgesSharePoint_of_mem_closedArc_alternating
          hq.triple₁₂₃ hq.triple₁₃₄ he2 he1 hf1 hf2)
      · exact edgesSharePoint_swap_left' (edgesSharePoint_swap_right'
          (edgesSharePoint_of_mem_closedArc_alternating hq.triple₁₂₃ hq.triple₁₃₄
            he2 he1 hf2 hf1))

private noncomputable def subdivEdges (S₁ S₂ : CyclicPolygon) (u₁ u₂ v₁ v₂ : Circle) :
    Finset (Circle × Circle) := by
  classical
  exact insert (u₁, u₂) (insert (v₂, v₁) (pathEdges S₂ u₂ v₂ ∪ pathEdges S₁ v₁ u₁))

private lemma subdivEdges_spec {S₁ S₂ : CyclicPolygon} (hS₁ : S₁.IsStar) (hS₂ : S₂.IsStar)
    {u₁ u₂ v₁ v₂ : Circle} (hu : IsLinkableBetween S₁ S₂ u₁ u₂)
    (hv : IsLinkableBetween S₁ S₂ v₁ v₂) (huv : (u₁, u₂) ≠ (v₁, v₂)) :
    ∃ hC : IsCycleEdges (subdivEdges S₁ S₂ u₁ u₂ v₁ v₂),
      (cycleOfEdges (subdivEdges S₁ S₂ u₁ u₂ v₁ v₂) hC).IsStar ∧
      (∀ x : Circle, x ∈ (cycleOfEdges (subdivEdges S₁ S₂ u₁ u₂ v₁ v₂) hC).vertices ↔
        x = u₁ ∨ x = u₂ ∨ x = v₂ ∨ x = v₁ ∨ x ∈ pathInt S₂ u₂ v₂ ∨ x ∈ pathInt S₁ v₁ u₁) ∧
      ∀ w ∈ (cycleOfEdges (subdivEdges S₁ S₂ u₁ u₂ v₁ v₂) hC).vertices,
        (w ∈ S₁.vertices ∧ ∀ t,
          (t = (cycleOfEdges (subdivEdges S₁ S₂ u₁ u₂ v₁ v₂) hC).prev w ∨
            Circle.IsStrictCyclicTriple
              ((cycleOfEdges (subdivEdges S₁ S₂ u₁ u₂ v₁ v₂) hC).next w) t
              ((cycleOfEdges (subdivEdges S₁ S₂ u₁ u₂ v₁ v₂) hC).prev w)) →
          (t = S₁.prev w ∨ Circle.IsStrictCyclicTriple (S₁.next w) t (S₁.prev w))) ∨
        (w ∈ S₂.vertices ∧ ∀ t,
          (t = (cycleOfEdges (subdivEdges S₁ S₂ u₁ u₂ v₁ v₂) hC).prev w ∨
            Circle.IsStrictCyclicTriple
              ((cycleOfEdges (subdivEdges S₁ S₂ u₁ u₂ v₁ v₂) hC).next w) t
              ((cycleOfEdges (subdivEdges S₁ S₂ u₁ u₂ v₁ v₂) hC).prev w)) →
          (t = S₂.prev w ∨ Circle.IsStrictCyclicTriple (S₂.next w) t (S₂.prev w))) := by
  classical
  obtain ⟨hu₁₂, hv₁₂, hcross⟩ := hu.crosses_of_ne hS₁ hS₂ hv huv
  obtain ⟨hu₁_n2, hu₂_n1, hu_ne⟩ := hu.notMem_vertices hS₁ hS₂
  obtain ⟨hv₁_n2, hv₂_n1, hv_ne⟩ := hv.notMem_vertices hS₁ hS₂
  obtain ⟨hdisj_int, hshare_paths⟩ := subdiv_regions hS₁ hS₂ hu hv huv
  have hu₁_nv₂ : u₁ ≠ v₂ := fun h ↦ hv₂_n1 (h ▸ hu.1)
  have hv₁_nu₂ : v₁ ≠ u₂ := fun h ↦ hu₂_n1 (h ▸ hv.1)
  have hnot_p2 := notMem_pathInt_endpoints hS₂ hu.2.1 hv.2.1 hv₁₂
  have hnot_q1 := notMem_pathInt_endpoints hS₁ hv.1 hu.1 hu₁₂.symm
  set E := subdivEdges S₁ S₂ u₁ u₂ v₁ v₂
  have hmem_E : ∀ e : Circle × Circle, e ∈ E ↔
      e = (u₁, u₂) ∨ e = (v₂, v₁) ∨ e ∈ pathEdges S₂ u₂ v₂ ∨ e ∈ pathEdges S₁ v₁ u₁ := by
    intro e; simp [E, subdivEdges]
  have hV_mem : ∀ x : Circle, x ∈ edgeVertices E ↔
      x = u₁ ∨ x = u₂ ∨ x = v₂ ∨ x = v₁ ∨ x ∈ pathInt S₂ u₂ v₂ ∨ x ∈ pathInt S₁ v₁ u₁ := by
    intro x
    rw [mem_edgeVertices_iff]
    constructor
    · rintro ⟨w, hw⟩
      rcases (hmem_E _).mp hw with heq | heq | hw | hw
      · exact Or.inl (Prod.ext_iff.mp heq).1
      · exact Or.inr (Or.inr (Or.inl (Prod.ext_iff.mp heq).1))
      · have h := ((mem_pathEdges_iff_mem_pathInt hS₂ hu.2.1 hv.2.1 hv₁₂
          (pathEdges_subset hu.2.1 hw)).mp hw).1
        rcases h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · have h := ((mem_pathEdges_iff_mem_pathInt hS₁ hv.1 hu.1 hu₁₂.symm
          (pathEdges_subset hv.1 hw)).mp hw).1
        rcases h with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · rintro (hu1 | hu2 | hv2 | hv1 | hx | hx)
      · rw [hu1]; exact ⟨u₂, (hmem_E _).mpr (Or.inl rfl)⟩
      · rw [hu2]
        have hx : u₂ ∈ edgeVertices (pathEdges S₂ u₂ v₂) :=
          (mem_edgeVertices_pathEdges_iff hS₂ hu.2.1 hv.2.1 hv₁₂).mpr (Or.inl rfl)
        obtain ⟨w, hw⟩ := mem_edgeVertices_iff.mp hx
        exact ⟨w, (hmem_E _).mpr (Or.inr (Or.inr (Or.inl hw)))⟩
      · rw [hv2]; exact ⟨v₁, (hmem_E _).mpr (Or.inr (Or.inl rfl))⟩
      · rw [hv1]
        have hx : v₁ ∈ edgeVertices (pathEdges S₁ v₁ u₁) :=
          (mem_edgeVertices_pathEdges_iff hS₁ hv.1 hu.1 hu₁₂.symm).mpr (Or.inl rfl)
        obtain ⟨w, hw⟩ := mem_edgeVertices_iff.mp hx
        exact ⟨w, (hmem_E _).mpr (Or.inr (Or.inr (Or.inr hw)))⟩
      · have hx' : x ∈ edgeVertices (pathEdges S₂ u₂ v₂) :=
          (mem_edgeVertices_pathEdges_iff hS₂ hu.2.1 hv.2.1 hv₁₂).mpr (Or.inr hx)
        obtain ⟨w, hw⟩ := mem_edgeVertices_iff.mp hx'
        exact ⟨w, (hmem_E _).mpr (Or.inr (Or.inr (Or.inl hw)))⟩
      · have hx' : x ∈ edgeVertices (pathEdges S₁ v₁ u₁) :=
          (mem_edgeVertices_pathEdges_iff hS₁ hv.1 hu.1 hu₁₂.symm).mpr (Or.inr hx)
        obtain ⟨w, hw⟩ := mem_edgeVertices_iff.mp hx'
        exact ⟨w, (hmem_E _).mpr (Or.inr (Or.inr (Or.inr hw)))⟩
  have he2_mem : ∀ e ∈ E, e.2 ∈ edgeVertices E := by
    intro e he
    rw [hV_mem]
    rcases (hmem_E e).mp he with rfl | rfl | hw | hw
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · have h := ((mem_pathEdges_iff_mem_pathInt hS₂ hu.2.1 hv.2.1 hv₁₂
        (pathEdges_subset hu.2.1 hw)).mp hw).2
      rcases h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · have h := ((mem_pathEdges_iff_mem_pathInt hS₁ hv.1 hu.1 hu₁₂.symm
        (pathEdges_subset hv.1 hw)).mp hw).2
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hS1_end : ∀ e ∈ pathEdges S₁ v₁ u₁,
      e.1 ∈ S₁.vertices ∧ e.2 ∈ S₁.vertices ∧ e.1 ≠ u₁ ∧ e.2 ≠ v₁ ∧
      (e.1 = v₁ ∨ e.1 ∈ pathInt S₁ v₁ u₁) ∧ (e.2 = u₁ ∨ e.2 ∈ pathInt S₁ v₁ u₁) := by
    intro e he
    have heS := pathEdges_subset hv.1 he
    have hm := (mem_pathEdges_iff_mem_pathInt hS₁ hv.1 hu.1 hu₁₂.symm heS).mp he
    refine ⟨(S₁.edges_subset _ heS).1, (S₁.edges_subset _ heS).2, ?_, ?_, hm.1, hm.2⟩
    · rintro h; rcases hm.1 with h' | h'
      · exact hu₁₂ (h.symm.trans h')
      · exact hnot_q1.2 (h ▸ h')
    · rintro h; rcases hm.2 with h' | h'
      · exact hu₁₂ (h'.symm.trans h)
      · exact hnot_q1.1 (h ▸ h')
  have hS2_end : ∀ e ∈ pathEdges S₂ u₂ v₂,
      e.1 ∈ S₂.vertices ∧ e.2 ∈ S₂.vertices ∧ e.1 ≠ v₂ ∧ e.2 ≠ u₂ ∧
      (e.1 = u₂ ∨ e.1 ∈ pathInt S₂ u₂ v₂) ∧ (e.2 = v₂ ∨ e.2 ∈ pathInt S₂ u₂ v₂) := by
    intro e he
    have heS := pathEdges_subset hu.2.1 he
    have hm := (mem_pathEdges_iff_mem_pathInt hS₂ hu.2.1 hv.2.1 hv₁₂ heS).mp he
    refine ⟨(S₂.edges_subset _ heS).1, (S₂.edges_subset _ heS).2, ?_, ?_, hm.1, hm.2⟩
    · rintro h; rcases hm.1 with h' | h'
      · exact hv₁₂ (h'.symm.trans h)
      · exact hnot_p2.2 (h ▸ h')
    · rintro h; rcases hm.2 with h' | h'
      · exact hv₁₂ (h.symm.trans h')
      · exact hnot_p2.1 (h ▸ h')
  have hp2_first : (u₂, S₂.next u₂) ∈ pathEdges S₂ u₂ v₂ :=
    next_start_mem_pathEdges hS₂ hu.2.1 hv.2.1 hv₁₂
  have hp2_last : (S₂.prev v₂, v₂) ∈ pathEdges S₂ u₂ v₂ :=
    prev_end_mem_pathEdges hS₂ hu.2.1 hv.2.1 hv₁₂
  have hq1_first : (v₁, S₁.next v₁) ∈ pathEdges S₁ v₁ u₁ :=
    next_start_mem_pathEdges hS₁ hv.1 hu.1 hu₁₂.symm
  have hq1_last : (S₁.prev u₁, u₁) ∈ pathEdges S₁ v₁ u₁ :=
    prev_end_mem_pathEdges hS₁ hv.1 hu.1 hu₁₂.symm
  have hp2_in : ∀ {y : Circle}, y ∈ pathInt S₂ u₂ v₂ → (S₂.prev y, y) ∈ pathEdges S₂ u₂ v₂ :=
    fun hy2 ↦ (pathEdges_mem_of_mem_pathInt hu.2.1 hy2).1
  have hp2_out : ∀ {x : Circle}, x ∈ pathInt S₂ u₂ v₂ → (x, S₂.next x) ∈ pathEdges S₂ u₂ v₂ :=
    fun hx2 ↦ (pathEdges_mem_of_mem_pathInt hu.2.1 hx2).2
  have hq1_in : ∀ {y : Circle}, y ∈ pathInt S₁ v₁ u₁ → (S₁.prev y, y) ∈ pathEdges S₁ v₁ u₁ :=
    fun hy1 ↦ (pathEdges_mem_of_mem_pathInt hv.1 hy1).1
  have hq1_out : ∀ {x : Circle}, x ∈ pathInt S₁ v₁ u₁ → (x, S₁.next x) ∈ pathEdges S₁ v₁ u₁ :=
    fun hx1 ↦ (pathEdges_mem_of_mem_pathInt hv.1 hx1).2
  have hindeg : ∀ y ∈ edgeVertices E, ∃! x, (x, y) ∈ E := by
    intro y hy
    rw [hV_mem] at hy
    rcases hy with hy_u1 | hy_u2 | hy_v2 | hy_v1 | hy2 | hy1
    · rw [hy_u1]
      refine ⟨S₁.prev u₁, (hmem_E _).mpr (Or.inr (Or.inr (Or.inr hq1_last))), ?_⟩
      rintro x hx
      rcases (hmem_E _).mp hx with heq | heq | he2 | he1
      · exact (hu_ne (Prod.ext_iff.mp heq).2).elim
      · exact (hu₁₂ (Prod.ext_iff.mp heq).2).elim
      · exact (hu₁_n2 (hS2_end _ he2).2.1).elim
      · exact eq_prev_of_edge_mem (pathEdges_subset hv.1 he1)
    · rw [hy_u2]
      refine ⟨u₁, (hmem_E _).mpr (Or.inl rfl), ?_⟩
      rintro x hx
      rcases (hmem_E _).mp hx with heq | heq | he2 | he1
      · exact (Prod.ext_iff.mp heq).1
      · exact (hv₁_nu₂ (Prod.ext_iff.mp heq).2.symm).elim
      · exact ((hS2_end _ he2).2.2.2.1 rfl).elim
      · exact (hu₂_n1 (hS1_end _ he1).2.1).elim
    · rw [hy_v2]
      refine ⟨S₂.prev v₂, (hmem_E _).mpr (Or.inr (Or.inr (Or.inl hp2_last))), ?_⟩
      rintro x hx
      rcases (hmem_E _).mp hx with heq | heq | he2 | he1
      · exact (hv₁₂ (Prod.ext_iff.mp heq).2.symm).elim
      · exact (hv_ne.symm (Prod.ext_iff.mp heq).2).elim
      · exact eq_prev_of_edge_mem (pathEdges_subset hu.2.1 he2)
      · exact (hv₂_n1 (hS1_end _ he1).2.1).elim
    · rw [hy_v1]
      refine ⟨v₂, (hmem_E _).mpr (Or.inr (Or.inl rfl)), ?_⟩
      rintro x hx
      rcases (hmem_E _).mp hx with heq | heq | he2 | he1
      · exact (hv₁_nu₂ (Prod.ext_iff.mp heq).2).elim
      · exact (Prod.ext_iff.mp heq).1
      · exact (hv₁_n2 (hS2_end _ he2).2.1).elim
      · exact ((hS1_end _ he1).2.2.2.1 rfl).elim
    · have hyS2 := pathInt_subset hu.2.1 hy2
      refine ⟨S₂.prev y, (hmem_E _).mpr (Or.inr (Or.inr (Or.inl (hp2_in hy2)))), ?_⟩
      rintro x hx
      rcases (hmem_E _).mp hx with heq | heq | he2 | he1
      · have hyu : y = u₂ := (Prod.ext_iff.mp heq).2
        exact (hnot_p2.1 (hyu ▸ hy2)).elim
      · exact (hv₁_n2 ((show y = v₁ from (Prod.ext_iff.mp heq).2) ▸ hyS2)).elim
      · exact eq_prev_of_edge_mem (pathEdges_subset hu.2.1 he2)
      · exact (Finset.disjoint_left.mp hdisj_int hy2 (by
          rcases (hS1_end _ he1).2.2.2.2.2 with heq | hin
          · exact (hu₁_n2 (heq ▸ hyS2)).elim
          · exact hin)).elim
    · have hyS1 := pathInt_subset hv.1 hy1
      refine ⟨S₁.prev y, (hmem_E _).mpr (Or.inr (Or.inr (Or.inr (hq1_in hy1)))), ?_⟩
      rintro x hx
      rcases (hmem_E _).mp hx with heq | heq | he2 | he1
      · exact (hu₂_n1 ((show y = u₂ from (Prod.ext_iff.mp heq).2) ▸ hyS1)).elim
      · have hyv : y = v₁ := (Prod.ext_iff.mp heq).2
        exact (hnot_q1.1 (hyv ▸ hy1)).elim
      · exact (Finset.disjoint_left.mp hdisj_int (by
          rcases (hS2_end _ he2).2.2.2.2.2 with heq | hin
          · exact (hv₂_n1 (heq ▸ hyS1)).elim
          · exact hin) hy1).elim
      · exact eq_prev_of_edge_mem (pathEdges_subset hv.1 he1)
  have houtdeg : ∀ x ∈ edgeVertices E, ∃! w, (x, w) ∈ E := by
    intro x hx
    rw [hV_mem] at hx
    rcases hx with hx_u1 | hx_u2 | hx_v2 | hx_v1 | hx2 | hx1
    · rw [hx_u1]
      refine ⟨u₂, (hmem_E _).mpr (Or.inl rfl), ?_⟩
      rintro w hw
      rcases (hmem_E _).mp hw with heq | heq | he2 | he1
      · exact (Prod.ext_iff.mp heq).2
      · exact (hu₁_nv₂ (Prod.ext_iff.mp heq).1).elim
      · exact (hu₁_n2 (hS2_end _ he2).1).elim
      · exact ((hS1_end _ he1).2.2.1 rfl).elim
    · rw [hx_u2]
      refine ⟨S₂.next u₂, (hmem_E _).mpr (Or.inr (Or.inr (Or.inl hp2_first))), ?_⟩
      rintro w hw
      rcases (hmem_E _).mp hw with heq | heq | he2 | he1
      · exact (hu_ne (Prod.ext_iff.mp heq).1.symm).elim
      · exact (hv₁₂ (Prod.ext_iff.mp heq).1).elim
      · exact eq_next_of_edge_mem (pathEdges_subset hu.2.1 he2)
      · exact (hu₂_n1 (hS1_end _ he1).1).elim
    · rw [hx_v2]
      refine ⟨v₁, (hmem_E _).mpr (Or.inr (Or.inl rfl)), ?_⟩
      rintro w hw
      rcases (hmem_E _).mp hw with heq | heq | he2 | he1
      · exact (hu₁_nv₂ (Prod.ext_iff.mp heq).1.symm).elim
      · exact (Prod.ext_iff.mp heq).2
      · exact ((hS2_end _ he2).2.2.1 rfl).elim
      · exact (hv₂_n1 (hS1_end _ he1).1).elim
    · rw [hx_v1]
      refine ⟨S₁.next v₁, (hmem_E _).mpr (Or.inr (Or.inr (Or.inr hq1_first))), ?_⟩
      rintro w hw
      rcases (hmem_E _).mp hw with heq | heq | he2 | he1
      · exact (hu₁₂ (Prod.ext_iff.mp heq).1.symm).elim
      · exact (hv_ne.symm (Prod.ext_iff.mp heq).1.symm).elim
      · exact (hv₁_n2 (hS2_end _ he2).1).elim
      · exact eq_next_of_edge_mem (pathEdges_subset hv.1 he1)
    · have hxS2 := pathInt_subset hu.2.1 hx2
      refine ⟨S₂.next x, (hmem_E _).mpr (Or.inr (Or.inr (Or.inl (hp2_out hx2)))), ?_⟩
      rintro w hw
      rcases (hmem_E _).mp hw with heq | heq | he2 | he1
      · exact (hu₁_n2 ((show x = u₁ from (Prod.ext_iff.mp heq).1) ▸ hxS2)).elim
      · exact (hnot_p2.2 ((show x = v₂ from (Prod.ext_iff.mp heq).1) ▸ hx2)).elim
      · exact eq_next_of_edge_mem (pathEdges_subset hu.2.1 he2)
      · exact (Finset.disjoint_left.mp hdisj_int hx2 (by
          rcases (hS1_end _ he1).2.2.2.2.1 with heq | hin
          · exact (hv₁_n2 (heq ▸ hxS2)).elim
          · exact hin)).elim
    · have hxS1 := pathInt_subset hv.1 hx1
      refine ⟨S₁.next x, (hmem_E _).mpr (Or.inr (Or.inr (Or.inr (hq1_out hx1)))), ?_⟩
      rintro w hw
      rcases (hmem_E _).mp hw with heq | heq | he2 | he1
      · exact (hnot_q1.2 ((show x = u₁ from (Prod.ext_iff.mp heq).1) ▸ hx1)).elim
      · exact (hv₂_n1 ((show x = v₂ from (Prod.ext_iff.mp heq).1) ▸ hxS1)).elim
      · exact (Finset.disjoint_left.mp hdisj_int (by
          rcases (hS2_end _ he2).2.2.2.2.1 with heq | hin
          · exact (hu₂_n1 (heq ▸ hxS1)).elim
          · exact hin) hx1).elim
      · exact eq_next_of_edge_mem (pathEdges_subset hv.1 he1)
  have hanti : ∀ u v w : Circle, (u, v) ∈ E → (v, w) ∈ E → Circle.IsStrictCyclicTriple u v w := by
    intro u v w huv_E hvw_E
    have hv_mem : v ∈ edgeVertices E := he2_mem _ huv_E
    rw [hV_mem] at hv_mem
    rcases hv_mem with hv_eq | hv_eq | hv_eq | hv_eq | hv2 | hv1
    · rw [hv_eq] at huv_E hvw_E
      have hu_eq : u = S₁.prev u₁ := (hindeg u₁ (he2_mem _ huv_E)).unique huv_E
        ((hmem_E _).mpr (Or.inr (Or.inr (Or.inr hq1_last))))
      have hw_eq : w = u₂ := (houtdeg u₁ (he2_mem _ huv_E)).unique hvw_E
        ((hmem_E _).mpr (Or.inl rfl))
      rw [hv_eq, hu_eq, hw_eq]
      exact (isStrictCyclicTriple_between_of_wedge
        (S₁.prev_vertex_next_isStrictCyclicTriple hu.1) hu.2.2.1).1
    · rw [hv_eq] at huv_E hvw_E
      have hu_eq : u = u₁ := (hindeg u₂ (he2_mem _ huv_E)).unique huv_E
        ((hmem_E _).mpr (Or.inl rfl))
      have hw_eq : w = S₂.next u₂ := (houtdeg u₂ (he2_mem _ huv_E)).unique hvw_E
        ((hmem_E _).mpr (Or.inr (Or.inr (Or.inl hp2_first))))
      rw [hv_eq, hu_eq, hw_eq]
      exact (isStrictCyclicTriple_between_of_wedge
        (S₂.prev_vertex_next_isStrictCyclicTriple hu.2.1) hu.2.2.2).2
    · rw [hv_eq] at huv_E hvw_E
      have hu_eq : u = S₂.prev v₂ := (hindeg v₂ (he2_mem _ huv_E)).unique huv_E
        ((hmem_E _).mpr (Or.inr (Or.inr (Or.inl hp2_last))))
      have hw_eq : w = v₁ := (houtdeg v₂ (he2_mem _ huv_E)).unique hvw_E
        ((hmem_E _).mpr (Or.inr (Or.inl rfl)))
      rw [hv_eq, hu_eq, hw_eq]
      exact (isStrictCyclicTriple_between_of_wedge
        (S₂.prev_vertex_next_isStrictCyclicTriple hv.2.1) hv.2.2.2).1
    · rw [hv_eq] at huv_E hvw_E
      have hu_eq : u = v₂ := (hindeg v₁ (he2_mem _ huv_E)).unique huv_E
        ((hmem_E _).mpr (Or.inr (Or.inl rfl)))
      have hw_eq : w = S₁.next v₁ := (houtdeg v₁ (he2_mem _ huv_E)).unique hvw_E
        ((hmem_E _).mpr (Or.inr (Or.inr (Or.inr hq1_first))))
      rw [hv_eq, hu_eq, hw_eq]
      exact (isStrictCyclicTriple_between_of_wedge
        (S₁.prev_vertex_next_isStrictCyclicTriple hv.1) hv.2.2.1).2
    · have hu_eq : u = S₂.prev v := (hindeg v (he2_mem _ huv_E)).unique huv_E
        ((hmem_E _).mpr (Or.inr (Or.inr (Or.inl (hp2_in hv2)))))
      have hw_eq : w = S₂.next v := (houtdeg v (he2_mem _ huv_E)).unique hvw_E
        ((hmem_E _).mpr (Or.inr (Or.inr (Or.inl (hp2_out hv2)))))
      rw [hu_eq, hw_eq]
      exact S₂.prev_vertex_next_isStrictCyclicTriple (pathInt_subset hu.2.1 hv2)
    · have hu_eq : u = S₁.prev v := (hindeg v (he2_mem _ huv_E)).unique huv_E
        ((hmem_E _).mpr (Or.inr (Or.inr (Or.inr (hq1_in hv1)))))
      have hw_eq : w = S₁.next v := (houtdeg v (he2_mem _ huv_E)).unique hvw_E
        ((hmem_E _).mpr (Or.inr (Or.inr (Or.inr (hq1_out hv1)))))
      rw [hu_eq, hw_eq]
      exact S₁.prev_vertex_next_isStrictCyclicTriple (pathInt_subset hv.1 hv1)
  have hC : IsCycleEdges E := ⟨⟨(u₁, u₂), (hmem_E _).mpr (Or.inl rfl)⟩, he2_mem, hindeg,
    houtdeg, hanti⟩
  set C := cycleOfEdges E hC
  have hstar : C.IsStar := by
    rw [isStar_iff_forall_edgesSharePoint]
    intro e he f hf
    change e ∈ E at he
    change f ∈ E at hf
    rcases (hmem_E e).mp he with rfl | rfl | he2 | he1 <;>
    rcases (hmem_E f).mp hf with rfl | rfl | hf2 | hf1
    · exact Or.inl rfl
    · exact edgesSharePoint_swap_right' hcross.edgesSharePoint
    · exact hu.edgesSharePoint hS₁ hS₂ (Or.inr (pathEdges_subset hu.2.1 hf2))
    · exact hu.edgesSharePoint hS₁ hS₂ (Or.inl (pathEdges_subset hv.1 hf1))
    · exact edgesSharePoint_symm (edgesSharePoint_swap_right' hcross.edgesSharePoint)
    · exact Or.inl rfl
    · exact edgesSharePoint_swap_left' (hv.edgesSharePoint hS₁ hS₂
        (Or.inr (pathEdges_subset hu.2.1 hf2)))
    · exact edgesSharePoint_swap_left' (hv.edgesSharePoint hS₁ hS₂
        (Or.inl (pathEdges_subset hv.1 hf1)))
    · exact edgesSharePoint_symm (hu.edgesSharePoint hS₁ hS₂
        (Or.inr (pathEdges_subset hu.2.1 he2)))
    · exact edgesSharePoint_symm (edgesSharePoint_swap_left' (hv.edgesSharePoint hS₁ hS₂
        (Or.inr (pathEdges_subset hu.2.1 he2))))
    · obtain ⟨k₂, hk₂⟩ := hS₂
      exact hk₂.edgesSharePoint (pathEdges_subset hu.2.1 he2) (pathEdges_subset hu.2.1 hf2)
    · exact hshare_paths e he2 f hf1
    · exact edgesSharePoint_symm (hu.edgesSharePoint hS₁ hS₂
        (Or.inl (pathEdges_subset hv.1 he1)))
    · exact edgesSharePoint_symm (edgesSharePoint_swap_left' (hv.edgesSharePoint hS₁ hS₂
        (Or.inl (pathEdges_subset hv.1 he1))))
    · exact edgesSharePoint_symm (hshare_paths f hf2 e he1)
    · obtain ⟨k₁, hk₁⟩ := hS₁
      exact hk₁.edgesSharePoint (pathEdges_subset hv.1 he1) (pathEdges_subset hv.1 hf1)
  have harc_sub : ∀ w ∈ C.vertices,
      (w ∈ S₁.vertices ∧ ∀ t,
        (t = C.prev w ∨ Circle.IsStrictCyclicTriple (C.next w) t (C.prev w)) →
        (t = S₁.prev w ∨ Circle.IsStrictCyclicTriple (S₁.next w) t (S₁.prev w))) ∨
      (w ∈ S₂.vertices ∧ ∀ t,
        (t = C.prev w ∨ Circle.IsStrictCyclicTriple (C.next w) t (C.prev w)) →
        (t = S₂.prev w ∨ Circle.IsStrictCyclicTriple (S₂.next w) t (S₂.prev w))) := by
    intro w hw
    have hwE : w ∈ edgeVertices E := hw
    rw [hV_mem] at hwE
    have hc_pn : ∀ {p q : Circle}, (p, w) ∈ E → (w, q) ∈ E → C.prev w = p ∧ C.next w = q :=
      fun hp hq ↦ ⟨(eq_prev_of_edge_mem hp).symm, (eq_next_of_edge_mem hq).symm⟩
    rcases hwE with rfl | rfl | rfl | rfl | hw2 | hw1
    · left
      obtain ⟨hp, hn⟩ := hc_pn ((hmem_E _).mpr (Or.inr (Or.inr (Or.inr hq1_last))))
        ((hmem_E _).mpr (Or.inl rfl))
      refine ⟨hu.1, fun t ht ↦ ?_⟩
      rw [hp, hn] at ht
      rcases ht with rfl | htr
      · exact Or.inl rfl
      · exact Or.inr (hu.2.2.1.rotate.rotate.trans htr.rotate.rotate).rotate
    · right
      obtain ⟨hp, hn⟩ := hc_pn ((hmem_E _).mpr (Or.inl rfl))
        ((hmem_E _).mpr (Or.inr (Or.inr (Or.inl hp2_first))))
      refine ⟨hu.2.1, fun t ht ↦ ?_⟩
      rw [hp, hn] at ht
      rcases ht with rfl | htr
      · exact Or.inr hu.2.2.2
      · exact Or.inr (htr.trans hu.2.2.2)
    · right
      obtain ⟨hp, hn⟩ := hc_pn ((hmem_E _).mpr (Or.inr (Or.inr (Or.inl hp2_last))))
        ((hmem_E _).mpr (Or.inr (Or.inl rfl)))
      refine ⟨hv.2.1, fun t ht ↦ ?_⟩
      rw [hp, hn] at ht
      rcases ht with rfl | htr
      · exact Or.inl rfl
      · exact Or.inr (hv.2.2.2.rotate.rotate.trans htr.rotate.rotate).rotate
    · left
      obtain ⟨hp, hn⟩ := hc_pn ((hmem_E _).mpr (Or.inr (Or.inl rfl)))
        ((hmem_E _).mpr (Or.inr (Or.inr (Or.inr hq1_first))))
      refine ⟨hv.1, fun t ht ↦ ?_⟩
      rw [hp, hn] at ht
      rcases ht with rfl | htr
      · exact Or.inr hv.2.2.1
      · exact Or.inr (htr.trans hv.2.2.1)
    · right
      obtain ⟨hp, hn⟩ := hc_pn ((hmem_E _).mpr (Or.inr (Or.inr (Or.inl (hp2_in hw2)))))
        ((hmem_E _).mpr (Or.inr (Or.inr (Or.inl (hp2_out hw2)))))
      refine ⟨pathInt_subset hu.2.1 hw2, fun t ht ↦ ?_⟩
      rwa [hp, hn] at ht
    · left
      obtain ⟨hp, hn⟩ := hc_pn ((hmem_E _).mpr (Or.inr (Or.inr (Or.inr (hq1_in hw1)))))
        ((hmem_E _).mpr (Or.inr (Or.inr (Or.inr (hq1_out hw1)))))
      refine ⟨pathInt_subset hv.1 hw1, fun t ht ↦ ?_⟩
      rwa [hp, hn] at ht
  exact ⟨hC, hstar, hV_mem, harc_sub⟩

private lemma subdiv_mutuallyIndependent {S₁ S₂ : CyclicPolygon} (hS₁ : S₁.IsStar) (hS₂ : S₂.IsStar)
    (hindep : MutuallyIndependent S₁ S₂) {u₁ u₂ v₁ v₂ : Circle}
    (hu : IsLinkableBetween S₁ S₂ u₁ u₂) (hv : IsLinkableBetween S₁ S₂ v₁ v₂)
    (huv : (u₁, u₂) ≠ (v₁, v₂))
    {hC₁ : IsCycleEdges (subdivEdges S₁ S₂ u₁ u₂ v₁ v₂)}
    {hC₂ : IsCycleEdges (subdivEdges S₂ S₁ u₂ u₁ v₂ v₁)}
    (hV₁ : ∀ x : Circle, x ∈ (cycleOfEdges (subdivEdges S₁ S₂ u₁ u₂ v₁ v₂) hC₁).vertices ↔
      x = u₁ ∨ x = u₂ ∨ x = v₂ ∨ x = v₁ ∨ x ∈ pathInt S₂ u₂ v₂ ∨ x ∈ pathInt S₁ v₁ u₁)
    (hV₂ : ∀ x : Circle, x ∈ (cycleOfEdges (subdivEdges S₂ S₁ u₂ u₁ v₂ v₁) hC₂).vertices ↔
      x = u₂ ∨ x = u₁ ∨ x = v₁ ∨ x = v₂ ∨ x ∈ pathInt S₁ u₁ v₁ ∨ x ∈ pathInt S₂ v₂ u₂) :
    MutuallyIndependent
      (cycleOfEdges (subdivEdges S₁ S₂ u₁ u₂ v₁ v₂) hC₁)
      (cycleOfEdges (subdivEdges S₂ S₁ u₂ u₁ v₂ v₁) hC₂) := by
  classical
  obtain ⟨hu₁₂, hv₁₂, _⟩ := hu.crosses_of_ne hS₁ hS₂ hv huv
  set S₁' := cycleOfEdges (subdivEdges S₁ S₂ u₁ u₂ v₁ v₂) hC₁
  set S₂' := cycleOfEdges (subdivEdges S₂ S₁ u₂ u₁ v₂ v₁) hC₂
  have hmem_S₁' : ∀ {a b : Circle}, (a, b) ∈ pathEdges S₁ v₁ u₁ → (a, b) ∈ S₁'.edges :=
    fun h ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  have hmem_S₂' : ∀ {a b : Circle}, (a, b) ∈ pathEdges S₁ u₁ v₁ → (a, b) ∈ S₂'.edges :=
    fun h ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have hmem_S₁'_2 : ∀ {a b : Circle}, (a, b) ∈ pathEdges S₂ u₂ v₂ → (a, b) ∈ S₁'.edges :=
    fun h ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have hmem_S₂'_2 : ∀ {a b : Circle}, (a, b) ∈ pathEdges S₂ v₂ u₂ → (a, b) ∈ S₂'.edges :=
    fun h ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  have hmem_u12 : (u₁, u₂) ∈ S₁'.edges := Finset.mem_insert_self _ _
  have hmem_u21 : (u₂, u₁) ∈ S₂'.edges := Finset.mem_insert_self _ _
  have hmem_v21 : (v₂, v₁) ∈ S₁'.edges :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hmem_v12 : (v₁, v₂) ∈ S₂'.edges :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  intro w hw1 hw2
  by_cases hwu₁ : w = u₁
  · rw [hwu₁]
    have hp1 : S₁'.prev u₁ = S₁.prev u₁ :=
      (eq_prev_of_edge_mem (hmem_S₁' (prev_end_mem_pathEdges hS₁ hv.1 hu.1 hu₁₂.symm))).symm
    have hn1 : S₁'.next u₁ = u₂ := (eq_next_of_edge_mem hmem_u12).symm
    have hp2 : S₂'.prev u₁ = u₂ := (eq_prev_of_edge_mem hmem_u21).symm
    have hn2 : S₂'.next u₁ = S₁.next u₁ :=
      (eq_next_of_edge_mem (hmem_S₂' (next_start_mem_pathEdges hS₁ hu.1 hv.1 hu₁₂))).symm
    rw [hp1, hn1, hp2, hn2]
    exact not_areOverlapped_split hu.2.2.1
  by_cases hwv₁ : w = v₁
  · rw [hwv₁]
    have hp1 : S₁'.prev v₁ = v₂ := (eq_prev_of_edge_mem hmem_v21).symm
    have hn1 : S₁'.next v₁ = S₁.next v₁ :=
      (eq_next_of_edge_mem (hmem_S₁' (next_start_mem_pathEdges hS₁ hv.1 hu.1 hu₁₂.symm))).symm
    have hp2 : S₂'.prev v₁ = S₁.prev v₁ :=
      (eq_prev_of_edge_mem (hmem_S₂' (prev_end_mem_pathEdges hS₁ hu.1 hv.1 hu₁₂))).symm
    have hn2 : S₂'.next v₁ = v₂ := (eq_next_of_edge_mem hmem_v12).symm
    rw [hp1, hn1, hp2, hn2, areOverlapped_symm]
    exact not_areOverlapped_split hv.2.2.1
  by_cases hwu₂ : w = u₂
  · rw [hwu₂]
    have hp1 : S₁'.prev u₂ = u₁ := (eq_prev_of_edge_mem hmem_u12).symm
    have hn1 : S₁'.next u₂ = S₂.next u₂ :=
      (eq_next_of_edge_mem (hmem_S₁'_2 (next_start_mem_pathEdges hS₂ hu.2.1 hv.2.1 hv₁₂))).symm
    have hp2 : S₂'.prev u₂ = S₂.prev u₂ :=
      (eq_prev_of_edge_mem (hmem_S₂'_2 (prev_end_mem_pathEdges hS₂ hv.2.1 hu.2.1 hv₁₂.symm))).symm
    have hn2 : S₂'.next u₂ = u₁ := (eq_next_of_edge_mem hmem_u21).symm
    rw [hp1, hn1, hp2, hn2, areOverlapped_symm]
    exact not_areOverlapped_split hu.2.2.2
  by_cases hwv₂ : w = v₂
  · rw [hwv₂]
    have hp1 : S₁'.prev v₂ = S₂.prev v₂ :=
      (eq_prev_of_edge_mem (hmem_S₁'_2 (prev_end_mem_pathEdges hS₂ hu.2.1 hv.2.1 hv₁₂))).symm
    have hn1 : S₁'.next v₂ = v₁ := (eq_next_of_edge_mem hmem_v21).symm
    have hp2 : S₂'.prev v₂ = v₁ := (eq_prev_of_edge_mem hmem_v12).symm
    have hn2 : S₂'.next v₂ = S₂.next v₂ :=
      (eq_next_of_edge_mem (hmem_S₂'_2
        (next_start_mem_pathEdges hS₂ hv.2.1 hu.2.1 hv₁₂.symm))).symm
    rw [hp1, hn1, hp2, hn2]
    exact not_areOverlapped_split hv.2.2.2
  have hw1' : w ∈ pathInt S₂ u₂ v₂ ∨ w ∈ pathInt S₁ v₁ u₁ := by
    have hwE : w ∈ S₁'.vertices := hw1
    rw [hV₁] at hwE
    rcases hwE with h | h | h | h | h | h
    · exact (hwu₁ h).elim
    · exact (hwu₂ h).elim
    · exact (hwv₂ h).elim
    · exact (hwv₁ h).elim
    · exact Or.inl h
    · exact Or.inr h
  have hw2' : w ∈ pathInt S₁ u₁ v₁ ∨ w ∈ pathInt S₂ v₂ u₂ := by
    have hwE : w ∈ S₂'.vertices := hw2
    rw [hV₂] at hwE
    rcases hwE with h | h | h | h | h | h
    · exact (hwu₂ h).elim
    · exact (hwu₁ h).elim
    · exact (hwv₁ h).elim
    · exact (hwv₂ h).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases hw1' with hw1_2 | hw1_1 <;> rcases hw2' with hw2_1 | hw2_2
  · obtain ⟨hp1, hn1⟩ := pathEdges_mem_of_mem_pathInt hu.2.1 hw1_2
    obtain ⟨hp2, hn2⟩ := pathEdges_mem_of_mem_pathInt hu.1 hw2_1
    rw [(eq_prev_of_edge_mem (hmem_S₁'_2 hp1)).symm,
      (eq_next_of_edge_mem (hmem_S₁'_2 hn1)).symm,
      (eq_prev_of_edge_mem (hmem_S₂' hp2)).symm,
      (eq_next_of_edge_mem (hmem_S₂' hn2)).symm]
    exact (mutuallyIndependent_symm.mp hindep) w
      (pathInt_subset hu.2.1 hw1_2) (pathInt_subset hu.1 hw2_1)
  · exact (Finset.disjoint_left.mp (pathInt_disjoint_symm hS₂ hu.2.1 hv.2.1 hv₁₂)
      hw1_2 hw2_2).elim
  · exact (Finset.disjoint_left.mp (pathInt_disjoint_symm hS₁ hu.1 hv.1 hu₁₂)
      hw2_1 hw1_1).elim
  · obtain ⟨hp1, hn1⟩ := pathEdges_mem_of_mem_pathInt hv.1 hw1_1
    obtain ⟨hp2, hn2⟩ := pathEdges_mem_of_mem_pathInt hv.2.1 hw2_2
    rw [(eq_prev_of_edge_mem (hmem_S₁' hp1)).symm,
      (eq_next_of_edge_mem (hmem_S₁' hn1)).symm,
      (eq_prev_of_edge_mem (hmem_S₂'_2 hp2)).symm,
      (eq_next_of_edge_mem (hmem_S₂'_2 hn2)).symm]
    exact hindep w (pathInt_subset hv.1 hw1_1) (pathInt_subset hv.2.1 hw2_2)

/-- **Lemma (`la_star_subdivision`)**: Given two distinct, mutually independent stars `S₁` and `S₂`
with two distinct linkable pairs `(u₁, u₂)` and `(v₁, v₂)`, subdividing along those diagonals
produces a new pair of mutually independent stars `S₁'` and `S₂'` whose edges and vertices
partition `S₁.edges ∪ S₂.edges ∪ {(u₁, u₂), (u₂, u₁), (v₁, v₂), (v₂, v₁)}`. -/
theorem la_star_subdivision {S₁ S₂ : CyclicPolygon} (hS₁ : S₁.IsStar) (hS₂ : S₂.IsStar)
    (hindep : MutuallyIndependent S₁ S₂) {u₁ u₂ v₁ v₂ : Circle}
    (hu : IsLinkableBetween S₁ S₂ u₁ u₂) (hv : IsLinkableBetween S₁ S₂ v₁ v₂)
    (huv : (u₁, u₂) ≠ (v₁, v₂)) :
    ∃ S₁' S₂' : CyclicPolygon, S₁'.IsStar ∧ S₂'.IsStar ∧ MutuallyIndependent S₁' S₂' ∧
      (∀ x : Circle, x ∈ S₁'.vertices ∨ x ∈ S₂'.vertices ↔
        x ∈ S₁.vertices ∨ x ∈ S₂.vertices) ∧
      (∀ e : Circle × Circle, e ∈ S₁'.edges ∨ e ∈ S₂'.edges ↔
        e ∈ S₁.edges ∨ e ∈ S₂.edges ∨
          e = (u₁, u₂) ∨ e = (u₂, u₁) ∨ e = (v₁, v₂) ∨ e = (v₂, v₁)) := by
  obtain ⟨hu₁₂, hv₁₂, _⟩ := hu.crosses_of_ne hS₁ hS₂ hv huv
  have huv_sym : (u₂, u₁) ≠ (v₂, v₁) :=
    fun h ↦ huv (Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
  obtain ⟨hC₁, hstar₁, hV₁, _⟩ := subdivEdges_spec hS₁ hS₂ hu hv huv
  obtain ⟨hC₂, hstar₂, hV₂, _⟩ := subdivEdges_spec hS₂ hS₁ hu.symm hv.symm huv_sym
  set S₁' := cycleOfEdges (subdivEdges S₁ S₂ u₁ u₂ v₁ v₂) hC₁
  set S₂' := cycleOfEdges (subdivEdges S₂ S₁ u₂ u₁ v₂ v₁) hC₂
  have h12_edges : ∀ e : Circle × Circle, e ∈ S₁'.edges ∨ e ∈ S₂'.edges ↔
      e ∈ S₁.edges ∨ e ∈ S₂.edges ∨
        e = (u₁, u₂) ∨ e = (u₂, u₁) ∨ e = (v₁, v₂) ∨ e = (v₂, v₁) := by
    intro e
    change e ∈ subdivEdges S₁ S₂ u₁ u₂ v₁ v₂ ∨ e ∈ subdivEdges S₂ S₁ u₂ u₁ v₂ v₁ ↔ _
    classical
    simp only [subdivEdges, Finset.mem_insert, Finset.mem_union,
      ← mem_pathEdges_or_symm hS₁ hu.1 hv.1 hu₁₂,
      ← mem_pathEdges_or_symm hS₂ hu.2.1 hv.2.1 hv₁₂]
    tauto
  have h12_verts : ∀ x : Circle, x ∈ S₁'.vertices ∨ x ∈ S₂'.vertices ↔
      x ∈ S₁.vertices ∨ x ∈ S₂.vertices := by
    intro x
    rw [hV₁ x, hV₂ x, ← mem_pathInt_or_symm hS₁ hu.1 hv.1 hu₁₂,
      ← mem_pathInt_or_symm hS₂ hu.2.1 hv.2.1 hv₁₂]
    tauto
  exact ⟨S₁', S₂', hstar₁, hstar₂,
    subdiv_mutuallyIndependent hS₁ hS₂ hindep hu hv huv hV₁ hV₂, h12_verts, h12_edges⟩

/-- Any linkable pair `(u₁, u₂)` between distinct stars `S₁, S₂` of a star decomposition `D`
gives a diagonal `s(u₁, u₂) ∈ P.linkablePairs` not yet in `D`. -/
theorem isLinkableBetween_mem_sdiff {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S₁ S₂ : CyclicPolygon}
    (hS₁_mem : S₁ ∈ P.starDecompStars D) (hS₂_mem : S₂ ∈ P.starDecompStars D)
    {u₁ u₂ : Circle} (hu : IsLinkableBetween S₁ S₂ u₁ u₂) :
    s(u₁, u₂) ∈ P.linkablePairs ∧ s(u₁, u₂) ∉ D := by
  have hS₁ : S₁.IsStar := hD.star_of_mem hS₁_mem
  have hS₂ : S₂.IsStar := hD.star_of_mem hS₂_mem
  obtain ⟨_, _, hu_ne⟩ := hu.notMem_vertices hS₁ hS₂
  have hv₁ : u₁ ∈ P.vertices := by
    have he : (S₁.prev u₁, u₁) ∈ P.allEdges D := by
      rw [← hD.biUnion_edges, mem_familyEdges_iff]
      exact ⟨S₁, hS₁_mem, S₁.prev_edge_mem hu.1⟩
    exact (mem_vertices_of_mem_allEdges hD.1 he).2
  have hv₂ : u₂ ∈ P.vertices := by
    have he : (S₂.prev u₂, u₂) ∈ P.allEdges D := by
      rw [← hD.biUnion_edges, mem_familyEdges_iff]
      exact ⟨S₂, hS₂_mem, S₂.prev_edge_mem hu.2.1⟩
    exact (mem_vertices_of_mem_allEdges hD.1 he).2
  have hnot_mem : s(u₁, u₂) ∉ D := by
    intro hmem
    have he12 : (u₁, u₂) ∈ P.allEdges D :=
      mem_allEdges_iff.mpr (Or.inr ((mem_directedDiags_of_subset hD.1).mpr hmem))
    obtain ⟨T, hT_mem, he12_T⟩ := mem_familyEdges_iff.mp (hD.biUnion_edges.symm ▸ he12)
    have hTS₁ : T ≠ S₁ := fun h ↦ (hu.notMem_vertices hS₁ hS₂).2.1
      (h ▸ (T.edges_subset _ he12_T).2)
    have hT_v₁ : u₁ ∈ T.vertices := (T.edges_subset _ he12_T).1
    have he_next : T.next u₁ = u₂ := (eq_next_of_edge_mem he12_T).symm
    have hbw : Circle.IsStrictCyclicTriple (S₁.next u₁) (T.next u₁) (S₁.prev u₁) := by
      rw [he_next]; exact hu.2.2.1
    have hov : AreOverlapped (S₁.prev u₁) u₁ (S₁.next u₁) (T.prev u₁) u₁ (T.next u₁) := by
      have htr_T := T.prev_vertex_next_isStrictCyclicTriple hT_v₁
      have htr_S := S₁.prev_vertex_next_isStrictCyclicTriple hu.1
      have hlt_S := (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr_S.rotate).2
      have hlt_T := (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr_T.rotate).2
      have htn_S := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hlt_S).mp hbw
      by_cases h_ge : Circle.angleDiff u₁ (T.prev u₁) ≤ Circle.angleDiff u₁ (S₁.prev u₁)
      · exact ⟨rfl, T.prev u₁, by
          rcases eq_or_lt_of_le h_ge with heq | hlt
          · exact Or.inl (by
              by_contra hne
              exact Circle.angleDiff_ne_of_ne hne heq)
          · exact Or.inr ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hlt_S).mpr
              ⟨htn_S.1.trans hlt_T, hlt⟩), Or.inl rfl⟩
      · have hlt := not_le.mp h_ge
        exact ⟨rfl, S₁.prev u₁, Or.inl rfl, Or.inr
          ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hlt_T).mpr
            ⟨by linarith [htn_S.2], hlt⟩)⟩
    exact hD.areIndependent S₁ hS₁_mem T hT_mem hTS₁.symm u₁ hu.1 hT_v₁ hov
  have hP_wedge : ∀ {S : CyclicPolygon} (hS_mem : S ∈ P.starDecompStars D)
      {a b : Circle} (ha : a ∈ S.vertices) (haP : a ∈ P.vertices)
      (hbw : Circle.IsStrictCyclicTriple (S.next a) b (S.prev a)),
      Circle.IsStrictCyclicTriple (P.next a) b (P.prev a) := by
    intro S hS_mem a b ha haP hbw
    have he_in : (S.prev a, a) ∈ P.allEdges D :=
      hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S, hS_mem, S.prev_edge_mem ha⟩
    have he_out : (a, S.next a) ∈ P.allEdges D :=
      hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S, hS_mem, S.next_edge_mem ha⟩
    have htr := P.prev_vertex_next_isStrictCyclicTriple haP
    have htr_S := S.prev_vertex_next_isStrictCyclicTriple ha
    have hbound_prev : Circle.angleDiff a (P.next a) < Circle.angleDiff a (S.prev a) ∧
        Circle.angleDiff a (S.prev a) ≤ Circle.angleDiff a (P.prev a) := by
      rcases mem_allEdges_iff.mp he_in with h | h
      · rw [eq_prev_of_edge_mem h]
        exact ⟨(Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate).2, le_rfl⟩
      · have hd := (mem_directedDiags_of_subset hD.1).mp h
        have hlink := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD.1 hd))
        have htr_d := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo
          (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate).2).mp hlink.symm.2.2.1
        exact ⟨htr_d.1, htr_d.2.le⟩
    have hbound_next : Circle.angleDiff a (P.next a) ≤ Circle.angleDiff a (S.next a) ∧
        Circle.angleDiff a (S.next a) < Circle.angleDiff a (P.prev a) := by
      rcases mem_allEdges_iff.mp he_out with h | h
      · rw [eq_next_of_edge_mem h]
        exact ⟨le_rfl, (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate).2⟩
      · have hd := (mem_directedDiags_of_subset hD.1).mp h
        have hlink := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD.1 hd))
        have htr_d := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo
          (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate).2).mp hlink.2.2.1
        exact ⟨htr_d.1.le, htr_d.2⟩
    have hlt_sn : Circle.angleDiff a (S.next a) < Circle.angleDiff a (S.prev a) :=
      (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr_S.rotate).2
    have hmem_b := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hlt_sn).mp hbw
    exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo
      (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate).2).mpr
      ⟨hbound_next.1.trans_lt hmem_b.1, hmem_b.2.trans_le hbound_prev.2⟩
  exact ⟨mem_linkablePairs_iff.mpr (isDiag_mk_iff.mpr
    ⟨hv₁, hv₂, hP_wedge hS₁_mem hu.1 hv₁ hu.2.2.1, hP_wedge hS₂_mem hu.2.1 hv₂ hu.2.2.2⟩),
    hnot_mem⟩

/-- Lifting `la_star_subdivision` to star decompositions: inserting two distinct linkable pairs
between distinct stars `S₁` and `S₂` of `P.starDecompStars D` produces a star decomposition
`insert s(u₁, u₂) (insert s(v₁, v₂) D)` with `s(u₁, u₂), s(v₁, v₂) ∉ D`. -/
theorem IsStarDecomp.starSubdivision {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S₁ S₂ : CyclicPolygon}
    (hS₁_mem : S₁ ∈ P.starDecompStars D) (hS₂_mem : S₂ ∈ P.starDecompStars D) (hne : S₁ ≠ S₂)
    {u₁ u₂ v₁ v₂ : Circle} (hu : IsLinkableBetween S₁ S₂ u₁ u₂)
    (hv : IsLinkableBetween S₁ S₂ v₁ v₂) (huv : (u₁, u₂) ≠ (v₁, v₂)) :
    (by
      classical
      exact P.IsStarDecomp (insert s(u₁, u₂) (insert s(v₁, v₂) D))) ∧
      s(u₁, u₂) ∈ P.linkablePairs ∧ s(u₁, u₂) ∉ D ∧
      s(v₁, v₂) ∈ P.linkablePairs ∧ s(v₁, v₂) ∉ D := by
  classical
  have hS₁ : S₁.IsStar := hD.star_of_mem hS₁_mem
  have hS₂ : S₂.IsStar := hD.star_of_mem hS₂_mem
  obtain ⟨hu_link, hu_notD⟩ := isLinkableBetween_mem_sdiff hD hS₁_mem hS₂_mem hu
  obtain ⟨hv_link, hv_notD⟩ := isLinkableBetween_mem_sdiff hD hS₁_mem hS₂_mem hv
  set D' : Finset (Sym2 Circle) := insert s(u₁, u₂) (insert s(v₁, v₂) D)
  have hD'_sub : D' ⊆ P.linkablePairs :=
    Finset.insert_subset_iff.mpr ⟨hu_link, Finset.insert_subset_iff.mpr ⟨hv_link, hD.1⟩⟩
  have huv_sym : (u₂, u₁) ≠ (v₂, v₁) :=
    fun h ↦ huv (Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
  obtain ⟨hC₁, hstar₁, hV₁, harc₁⟩ := subdivEdges_spec hS₁ hS₂ hu hv huv
  obtain ⟨hC₂, hstar₂, hV₂, harc₂⟩ := subdivEdges_spec hS₂ hS₁ hu.symm hv.symm huv_sym
  set S₁' := cycleOfEdges (subdivEdges S₁ S₂ u₁ u₂ v₁ v₂) hC₁
  set S₂' := cycleOfEdges (subdivEdges S₂ S₁ u₂ u₁ v₂ v₁) hC₂
  set R := ((P.starDecompStars D).erase S₁).erase S₂
  set F' := insert S₁' (insert S₂' R)
  have hS12_edges : S₁'.edges ∪ S₂'.edges =
      S₁.edges ∪ S₂.edges ∪ {(u₁, u₂), (u₂, u₁), (v₁, v₂), (v₂, v₁)} := by
    change subdivEdges S₁ S₂ u₁ u₂ v₁ v₂ ∪ subdivEdges S₂ S₁ u₂ u₁ v₂ v₁ = _
    obtain ⟨hu₁₂, hv₁₂, _⟩ := hu.crosses_of_ne hS₁ hS₂ hv huv
    ext e
    simp only [subdivEdges, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      ← mem_pathEdges_or_symm hS₁ hu.1 hv.1 hu₁₂,
      ← mem_pathEdges_or_symm hS₂ hu.2.1 hv.2.1 hv₁₂]
    tauto
  have hfam_R : familyEdges R ∪ (S₁.edges ∪ S₂.edges) = P.allEdges D := by
    ext e
    rw [Finset.mem_union, mem_familyEdges_iff, ← hD.biUnion_edges, mem_familyEdges_iff]
    constructor
    · rintro (⟨T, hTR, heT⟩ | he12)
      · exact ⟨T, (Finset.mem_erase.mp (Finset.mem_erase.mp hTR).2).2, heT⟩
      · rcases Finset.mem_union.mp he12 with he1 | he2
        · exact ⟨S₁, hS₁_mem, he1⟩
        · exact ⟨S₂, hS₂_mem, he2⟩
    · rintro ⟨T, hT, heT⟩
      by_cases hTS2 : T = S₂
      · exact Or.inr (Finset.mem_union_right _ (hTS2 ▸ heT))
      by_cases hTS1 : T = S₁
      · exact Or.inr (Finset.mem_union_left _ (hTS1 ▸ heT))
      exact Or.inl ⟨T, Finset.mem_erase.mpr ⟨hTS2, Finset.mem_erase.mpr ⟨hTS1, hT⟩⟩, heT⟩
  have hfam_F' : familyEdges F' = P.allEdges D' := by
    ext e
    rw [mem_familyEdges_iff, mem_allEdges_iff]
    have hm_all : e ∈ P.allEdges D ↔ e ∈ familyEdges R ∨ e ∈ S₁.edges ∨ e ∈ S₂.edges := by
      rw [← hfam_R, Finset.mem_union, Finset.mem_union, or_comm]
    have hm_dir : e ∈ directedDiags D' ↔
        e = (u₁, u₂) ∨ e = (u₂, u₁) ∨ e = (v₁, v₂) ∨ e = (v₂, v₁) ∨ e ∈ directedDiags D := by
      rw [mem_directedDiags_iff, mem_directedDiags_iff]
      simp only [D', Finset.mem_insert, Sym2.eq_iff]
      constructor
      · rintro ⟨(h1 | h2 | hD_e), hne_e⟩
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hD_e, hne_e⟩)))
      · rintro (rfl | rfl | rfl | rfl | ⟨hD_e, hne_e⟩)
        · exact ⟨Or.inl (Or.inl ⟨rfl, rfl⟩), (hu.notMem_vertices hS₁ hS₂).2.2⟩
        · exact ⟨Or.inl (Or.inr ⟨rfl, rfl⟩), (hu.notMem_vertices hS₁ hS₂).2.2.symm⟩
        · exact ⟨Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)), (hv.notMem_vertices hS₁ hS₂).2.2⟩
        · exact ⟨Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩)), (hv.notMem_vertices hS₁ hS₂).2.2.symm⟩
        · exact ⟨Or.inr (Or.inr hD_e), hne_e⟩
    have hm_edge4 : e ∈ ({(u₁, u₂), (u₂, u₁), (v₁, v₂), (v₂, v₁)} :
          Finset (Circle × Circle)) ↔
        e = (u₁, u₂) ∨ e = (u₂, u₁) ∨ e = (v₁, v₂) ∨ e = (v₂, v₁) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨T, hT, heT⟩
      simp only [F', Finset.mem_insert] at hT
      rcases hT with rfl | rfl | hTR
      · have hmem : e ∈ S₁.edges ∪ S₂.edges ∪ {(u₁, u₂), (u₂, u₁), (v₁, v₂), (v₂, v₁)} :=
          hS12_edges ▸ Finset.mem_union_left _ heT
        rcases Finset.mem_union.mp hmem with he12 | he4
        · rcases Finset.mem_union.mp he12 with he1 | he2
          · exact (mem_allEdges_iff.mp (hm_all.mpr (Or.inr (Or.inl he1)))).imp_right
              (hm_dir.mpr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr)
          · exact (mem_allEdges_iff.mp (hm_all.mpr (Or.inr (Or.inr he2)))).imp_right
              (hm_dir.mpr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr)
        · exact Or.inr (hm_dir.mpr (by
            rcases hm_edge4.mp he4 with rfl | rfl | rfl | rfl <;> simp))
      · have hmem : e ∈ S₁.edges ∪ S₂.edges ∪ {(u₁, u₂), (u₂, u₁), (v₁, v₂), (v₂, v₁)} :=
          hS12_edges ▸ Finset.mem_union_right _ heT
        rcases Finset.mem_union.mp hmem with he12 | he4
        · rcases Finset.mem_union.mp he12 with he1 | he2
          · exact (mem_allEdges_iff.mp (hm_all.mpr (Or.inr (Or.inl he1)))).imp_right
              (hm_dir.mpr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr)
          · exact (mem_allEdges_iff.mp (hm_all.mpr (Or.inr (Or.inr he2)))).imp_right
              (hm_dir.mpr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr)
        · exact Or.inr (hm_dir.mpr (by
            rcases hm_edge4.mp he4 with rfl | rfl | rfl | rfl <;> simp))
      · exact (mem_allEdges_iff.mp (hm_all.mpr
          (Or.inl (mem_familyEdges_iff.mpr ⟨T, hTR, heT⟩)))).imp_right
          (hm_dir.mpr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr)
    · intro h
      have hor4 : e ∈ P.allEdges D ∨ e = (u₁, u₂) ∨ e = (u₂, u₁) ∨ e = (v₁, v₂) ∨
          e = (v₂, v₁) := by
        rcases h with hE | hD'
        · exact Or.inl (mem_allEdges_iff.mpr (Or.inl hE))
        · rcases hm_dir.mp hD' with h1 | h2 | h3 | h4 | h5
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
          · exact Or.inl (mem_allEdges_iff.mpr (Or.inr h5))
      have hsub_u : e ∈ S₁'.edges ∪ S₂'.edges → ∃ T ∈ F', e ∈ T.edges := by
        intro he
        rcases Finset.mem_union.mp he with he1 | he2
        · exact ⟨S₁', Finset.mem_insert_self _ _, he1⟩
        · exact ⟨S₂', Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), he2⟩
      rcases hor4 with h_all | he4
      · rcases hm_all.mp h_all with hR | h1 | h2
        · obtain ⟨T, hTR, heT⟩ := mem_familyEdges_iff.mp hR
          exact ⟨T, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hTR), heT⟩
        · exact hsub_u (hS12_edges.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ h1))
        · exact hsub_u (hS12_edges.symm ▸ Finset.mem_union_left _ (Finset.mem_union_right _ h2))
      · exact hsub_u (hS12_edges.symm ▸ Finset.mem_union_right _ (hm_edge4.mpr he4))
  have h12_indep : MutuallyIndependent S₁' S₂' :=
    subdiv_mutuallyIndependent hS₁ hS₂
      (hD.areIndependent.mutuallyIndependent hS₁_mem hS₂_mem hne) hu hv huv hV₁ hV₂
  have h1_indep_R : ∀ T ∈ R, MutuallyIndependent S₁' T := by
    intro T hT w hw1 hwT ⟨_, t, ht1, htT⟩
    have hTS₁ : T ≠ S₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).1
    have hTS₂ : T ≠ S₂ := (Finset.mem_erase.mp hT).1
    have hT_mem : T ∈ P.starDecompStars D :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).2
    rcases harc₁ w hw1 with ⟨hwS₁, hs⟩ | ⟨hwS₂, hs⟩
    · exact hD.areIndependent S₁ hS₁_mem T hT_mem hTS₁.symm w hwS₁ hwT
        ⟨rfl, t, hs t ht1, htT⟩
    · exact hD.areIndependent S₂ hS₂_mem T hT_mem hTS₂.symm w hwS₂ hwT
        ⟨rfl, t, hs t ht1, htT⟩
  have h2_indep_R : ∀ T ∈ R, MutuallyIndependent S₂' T := by
    intro T hT w hw2 hwT ⟨_, t, ht2, htT⟩
    have hTS₁ : T ≠ S₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).1
    have hTS₂ : T ≠ S₂ := (Finset.mem_erase.mp hT).1
    have hT_mem : T ∈ P.starDecompStars D :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).2
    rcases harc₂ w hw2 with ⟨hwS₂, hs⟩ | ⟨hwS₁, hs⟩
    · exact hD.areIndependent S₂ hS₂_mem T hT_mem hTS₂.symm w hwS₂ hwT
        ⟨rfl, t, hs t ht2, htT⟩
    · exact hD.areIndependent S₁ hS₁_mem T hT_mem hTS₁.symm w hwS₁ hwT
        ⟨rfl, t, hs t ht2, htT⟩
  have hF'_indep : AreIndependent F' := by
    intro A hA B hB hAB w hwA hwB
    simp only [F', Finset.mem_insert] at hA hB
    rcases hA with rfl | rfl | hAR <;> rcases hB with rfl | rfl | hBR
    · exact (hAB rfl).elim
    · exact h12_indep w hwA hwB
    · exact h1_indep_R B hBR w hwA hwB
    · exact (mutuallyIndependent_symm.mp h12_indep) w hwA hwB
    · exact (hAB rfl).elim
    · exact h2_indep_R B hBR w hwA hwB
    · exact (mutuallyIndependent_symm.mp (h1_indep_R A hAR)) w hwA hwB
    · exact (mutuallyIndependent_symm.mp (h2_indep_R A hAR)) w hwA hwB
    · have hA_mem : A ∈ P.starDecompStars D :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp hAR).2).2
      have hB_mem : B ∈ P.starDecompStars D :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp hBR).2).2
      exact hD.areIndependent A hA_mem B hB_mem hAB w hwA hwB
  have hF'_star : ∀ S ∈ F', S.IsStar := by
    intro S hS
    simp only [F', Finset.mem_insert] at hS
    rcases hS with rfl | rfl | hSR
    · exact hstar₁
    · exact hstar₂
    · exact hD.star_of_mem (Finset.mem_erase.mp (Finset.mem_erase.mp hSR).2).2
  exact ⟨isStarDecomp_iff_exists_independent_partition.mpr
    ⟨hD'_sub, F', hF'_star, hfam_F', hF'_indep⟩, hu_link, hu_notD, hv_link, hv_notD⟩

end StarSubdivisionSection

end CyclicPolygon

end Papers.arxiv_2601_14585
