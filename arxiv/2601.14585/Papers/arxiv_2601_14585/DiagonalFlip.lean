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

public import Papers.arxiv_2601_14585.StarSubdivision

/-!
# Double Stars and Diagonal Flips

Formalization of double stars, Lemma `la_diagonal_flip`, and its lift to star decompositions from
Section 2 of Tomoki Nakamigawa, *Star Decompositions of a Cyclic Polygon* (`arXiv:2601.14585`).

## Main declarations

- `CyclicPolygon.IsDoubleStar`:
  a pair of mutually independent stars sharing a common diagonal `(u₁, u₂)`.
- `CyclicPolygon.flipEdges`:
  the explicit directed edge set of the flipped star obtained by replacing `(u₁, u₂)` with
  `(v₁, v₂)`.
- `CyclicPolygon.la_diagonal_flip_explicit`, `CyclicPolygon.la_diagonal_flip`:
  Lemma `la_diagonal_flip` replacing a common diagonal of a double star with a linkable pair.
- `CyclicPolygon.IsStarDecomp.diagonalFlip`:
  lifting `la_diagonal_flip` to a diagonal flip between star decompositions of a cyclic polygon.

## Source correspondence

- `scr2512.tex` (`arXiv:2601.14585`, Section 2):
  - Double star definition: `CyclicPolygon.IsDoubleStar`.
  - Lemma \ref{la_diagonal_flip}: `CyclicPolygon.la_diagonal_flip_explicit`,
    `CyclicPolygon.la_diagonal_flip`, `CyclicPolygon.IsStarDecomp.diagonalFlip`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_14585

open Real Set

namespace CyclicPolygon

section DoubleStar

/-- A pair of stars `(S₁, S₂)` together with a shared diagonal `(u₁, u₂)` forms a *double star* if
`S₁` and `S₂` are mutually independent stars with `(u₁, u₂) ∈ S₁.edges` and `(u₂, u₁) ∈ S₂.edges`.
-/
def IsDoubleStar (S₁ S₂ : CyclicPolygon) (u₁ u₂ : Circle) : Prop :=
  S₁.IsStar ∧ S₂.IsStar ∧ MutuallyIndependent S₁ S₂ ∧
    (u₁, u₂) ∈ S₁.edges ∧ (u₂, u₁) ∈ S₂.edges

/-- Definitional equation for `CyclicPolygon.IsDoubleStar`. -/
lemma isDoubleStar_def (S₁ S₂ : CyclicPolygon) (u₁ u₂ : Circle) :
    IsDoubleStar S₁ S₂ u₁ u₂ = (S₁.IsStar ∧ S₂.IsStar ∧ MutuallyIndependent S₁ S₂ ∧
      (u₁, u₂) ∈ S₁.edges ∧ (u₂, u₁) ∈ S₂.edges) := by
  rw [IsDoubleStar]

@[simp, grind =]
lemma isDoubleStar_iff {S₁ S₂ : CyclicPolygon} {u₁ u₂ : Circle} :
    IsDoubleStar S₁ S₂ u₁ u₂ ↔ S₁.IsStar ∧ S₂.IsStar ∧ MutuallyIndependent S₁ S₂ ∧
      (u₁, u₂) ∈ S₁.edges ∧ (u₂, u₁) ∈ S₂.edges := by
  rw [IsDoubleStar]

/-- Swapping the two stars and reversing the shared diagonal of a double star yields a double star.
-/
lemma IsDoubleStar.symm {S₁ S₂ : CyclicPolygon} {u₁ u₂ : Circle}
    (h : IsDoubleStar S₁ S₂ u₁ u₂) : IsDoubleStar S₂ S₁ u₂ u₁ := by
  rw [isDoubleStar_iff] at h ⊢
  exact ⟨h.2.1, h.1, mutuallyIndependent_symm.mp h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩

/-- The directed edge set of the first star obtained by replacing the shared diagonal `(u₁, u₂)` of
a double star `(S₁, S₂)` with a linkable pair `(v₁, v₂)`:
`v₁ → v₂ → v₂⁺ → ... → u₂⁻ → u₂ → u₂⁺ → ... → v₁⁻ → v₁`. -/
noncomputable def flipEdges (S₁ S₂ : CyclicPolygon) (_u₁ u₂ v₁ v₂ : Circle) :
    Finset (Circle × Circle) := by
  classical
  exact insert (v₁, v₂) (pathEdges S₂ v₂ u₂ ∪ pathEdges S₁ u₂ v₁)

/-- Definitional equation for `CyclicPolygon.flipEdges`. -/
lemma flipEdges_def (S₁ S₂ : CyclicPolygon) (u₁ u₂ v₁ v₂ : Circle) :
    flipEdges S₁ S₂ u₁ u₂ v₁ v₂ =
      (by classical exact insert (v₁, v₂) (pathEdges S₂ v₂ u₂ ∪ pathEdges S₁ u₂ v₁)) := by
  rw [flipEdges]

@[simp, grind =]
lemma mem_flipEdges_iff {S₁ S₂ : CyclicPolygon} {u₁ u₂ v₁ v₂ : Circle} {e : Circle × Circle} :
    e ∈ flipEdges S₁ S₂ u₁ u₂ v₁ v₂ ↔
      e = (v₁, v₂) ∨ e ∈ pathEdges S₂ v₂ u₂ ∨ e ∈ pathEdges S₁ u₂ v₁ := by
  classical
  rw [flipEdges_def]
  simp only [Finset.mem_insert, Finset.mem_union]

end DoubleStar

section DiagonalFlipSection

private noncomputable def closedFlipArc (S₁ S₂ : CyclicPolygon) (p q : Circle) :
    Finset Circle := by
  classical
  exact closedArc (S₁.vertices ∪ S₂.vertices) p q

private lemma edgesSharePoint_swap_left'' {a b : Circle} {f : Circle × Circle}
    (h : EdgesSharePoint (b, a) f) : EdgesSharePoint (a, b) f := by
  rw [edgesSharePoint_def] at h ⊢
  rcases h with h1 | h1 | h1 | h1 | h1
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((Circle.separates_swap_left a b f.1 f.2).mp h1))))

private lemma edgesSharePoint_swap_right'' {e : Circle × Circle} {c d : Circle}
    (h : EdgesSharePoint e (d, c)) : EdgesSharePoint e (c, d) :=
  edgesSharePoint_symm (edgesSharePoint_swap_left'' (edgesSharePoint_symm h))

private lemma pathLen_eq_one_of_edge {S : CyclicPolygon} (hS : S.IsStar) {a b : Circle}
    (hab : (a, b) ∈ S.edges) : pathLen S a b = 1 := by
  have ha : a ∈ S.vertices := (S.edges_subset _ hab).1
  have hb : b ∈ S.vertices := (S.edges_subset _ hab).2
  have hspec := pathLen_spec hS ha hb (S.ne_of_edge_mem hab)
  have hle : pathLen S a b ≤ 1 := by
    by_contra hgt
    exact hspec.2.2.2 1 (by omega) (eq_next_of_edge_mem hab).symm
  omega

private lemma rev_edge_notMem_edges {S : CyclicPolygon} {a b : Circle}
    (hab : (a, b) ∈ S.edges) : (b, a) ∉ S.edges := by
  intro hba
  have hb : b ∈ S.vertices := (S.edges_subset _ hab).2
  have hp : S.prev b = a := (eq_prev_of_edge_mem hab).symm
  have hn : S.next b = a := (eq_next_of_edge_mem hba).symm
  exact (S.prev_vertex_next_isStrictCyclicTriple hb).ne_three_one (hn.trans hp.symm)

private lemma mem_pathInt_of_edge_and_ne {S : CyclicPolygon} (hS : S.IsStar) {a b v : Circle}
    (hab : (a, b) ∈ S.edges) (hv : v ∈ S.vertices) (hva : v ≠ a) (hvb : v ≠ b) :
    v ∈ pathInt S b a := by
  have ha : a ∈ S.vertices := (S.edges_subset _ hab).1
  have hb : b ∈ S.vertices := (S.edges_subset _ hab).2
  have hne : a ≠ b := S.ne_of_edge_mem hab
  rcases (mem_pathInt_or_symm hS ha hb hne).mpr hv with rfl | rfl | hv_ab | hv_ba
  · exact (hva rfl).elim
  · exact (hvb rfl).elim
  · obtain ⟨i, hi0, hil, _⟩ := mem_pathInt_iff.mp hv_ab
    have h1 := pathLen_eq_one_of_edge hS hab
    omega
  · exact hv_ba

private lemma pathInt_disjoint_split {S : CyclicPolygon} (hS : S.IsStar) {a b x : Circle}
    (ha : a ∈ S.vertices) (hb : b ∈ S.vertices) (hab : a ≠ b) (hx : x ∈ pathInt S a b) :
    Disjoint (pathInt S a x) (pathInt S x b) := by
  have hdisj := (pathEdges_split_of_mem_pathInt hS ha hb hab hx).2.2.1
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  exact Finset.disjoint_left.mp hdisj (pathEdges_mem_of_mem_pathInt ha hw1).2
    (pathEdges_mem_of_mem_pathInt (pathInt_subset ha hx) hw2).2

private lemma doubleStar_verts {S₁ S₂ : CyclicPolygon} {u₁ u₂ : Circle}
    (hDS : IsDoubleStar S₁ S₂ u₁ u₂) :
    u₁ ∈ S₁.vertices ∧ u₂ ∈ S₁.vertices ∧ u₂ ∈ S₂.vertices ∧ u₁ ∈ S₂.vertices := by
  have ⟨_, _, _, h12, h21⟩ := isDoubleStar_iff.mp hDS
  exact ⟨(S₁.edges_subset _ h12).1, (S₁.edges_subset _ h12).2,
    (S₂.edges_subset _ h21).1, (S₂.edges_subset _ h21).2⟩

private lemma doubleStar_linkable_basics {S₁ S₂ : CyclicPolygon} {u₁ u₂ v₁ v₂ : Circle}
    (hDS : IsDoubleStar S₁ S₂ u₁ u₂) (hv : IsLinkableBetween S₁ S₂ v₁ v₂) :
    v₁ ≠ u₁ ∧ v₁ ≠ u₂ ∧ v₂ ≠ u₁ ∧ v₂ ≠ u₂ ∧ v₁ ≠ v₂ ∧ u₁ ≠ u₂ ∧
      Circle.Separates u₁ u₂ v₁ v₂ ∧
      v₁ ∈ pathInt S₁ u₂ u₁ ∧ v₂ ∈ pathInt S₂ u₁ u₂ := by
  have ⟨hS₁, hS₂, _, h12, h21⟩ := isDoubleStar_iff.mp hDS
  obtain ⟨hu₁_1, hu₂_1, hu₂_2, hu₁_2⟩ := doubleStar_verts hDS
  have hu_ne : u₁ ≠ u₂ := S₁.ne_of_edge_mem h12
  obtain ⟨hv₁_n2, hv₂_n1, hv_ne⟩ := hv.notMem_vertices hS₁ hS₂
  have hv₁u₁ : v₁ ≠ u₁ := fun h ↦ hv₁_n2 (h ▸ hu₁_2)
  have hv₁u₂ : v₁ ≠ u₂ := fun h ↦ hv₁_n2 (h ▸ hu₂_2)
  have hv₂u₁ : v₂ ≠ u₁ := fun h ↦ hv₂_n1 (h ▸ hu₁_1)
  have hv₂u₂ : v₂ ≠ u₂ := fun h ↦ hv₂_n1 (h ▸ hu₂_1)
  have hsep : Circle.Separates u₁ u₂ v₁ v₂ := by
    have hsp := hv.edgesSharePoint hS₁ hS₂ (Or.inl h12)
    rw [edgesSharePoint_def] at hsp
    rcases hsp with h | h | h | h | h
    · exact (hv₁u₁ h).elim
    · exact (hv₁u₂ h).elim
    · exact (hv₂u₁ h).elim
    · exact (hv₂u₂ h).elim
    · exact (Circle.separates_comm _ _ _ _).mp h
  have hv₁_in : v₁ ∈ pathInt S₁ u₂ u₁ := mem_pathInt_of_edge_and_ne hS₁ h12 hv.1 hv₁u₁ hv₁u₂
  have hv₂_in : v₂ ∈ pathInt S₂ u₁ u₂ := mem_pathInt_of_edge_and_ne hS₂ h21 hv.2.1 hv₂u₂ hv₂u₁
  exact ⟨hv₁u₁, hv₁u₂, hv₂u₁, hv₂u₂, hv_ne, hu_ne, hsep, hv₁_in, hv₂_in⟩

private lemma path_mem_four_regions_of_doubleStar {S₁ S₂ : CyclicPolygon} {u₁ u₂ v₁ v₂ : Circle}
    (hDS : IsDoubleStar S₁ S₂ u₁ u₂) (hv : IsLinkableBetween S₁ S₂ v₁ v₂)
    {p₁ p₂ p₃ p₄ : Circle} (hq : CyclicQuad p₁ p₂ p₃ p₄)
    (hquad : (p₁ = u₁ ∧ p₂ = v₁ ∧ p₃ = u₂ ∧ p₄ = v₂) ∨
      (p₁ = u₁ ∧ p₂ = v₂ ∧ p₃ = u₂ ∧ p₄ = v₁)) :
    (∀ v ∈ pathInt S₂ v₂ u₂,
        Circle.IsStrictCyclicTriple p₁ v p₂ ∨ Circle.IsStrictCyclicTriple p₃ v p₄) ∧
      (∀ e ∈ pathEdges S₂ v₂ u₂,
        (e.1 ∈ closedFlipArc S₁ S₂ p₁ p₂ ∧ e.2 ∈ closedFlipArc S₁ S₂ p₃ p₄) ∨
        (e.1 ∈ closedFlipArc S₁ S₂ p₃ p₄ ∧ e.2 ∈ closedFlipArc S₁ S₂ p₁ p₂)) ∧
      (∀ v ∈ pathInt S₁ u₂ v₁,
        Circle.IsStrictCyclicTriple p₂ v p₃ ∨ Circle.IsStrictCyclicTriple p₄ v p₁) ∧
      (∀ e ∈ pathEdges S₁ u₂ v₁,
        (e.1 ∈ closedFlipArc S₁ S₂ p₂ p₃ ∧ e.2 ∈ closedFlipArc S₁ S₂ p₄ p₁) ∨
        (e.1 ∈ closedFlipArc S₁ S₂ p₄ p₁ ∧ e.2 ∈ closedFlipArc S₁ S₂ p₂ p₃)) := by
  classical
  have ⟨hS₁, hS₂, _, h12, h21⟩ := isDoubleStar_iff.mp hDS
  obtain ⟨hu₁_1, hu₂_1, hu₂_2, hu₁_2⟩ := doubleStar_verts hDS
  obtain ⟨hv₁_n2, hv₂_n1, _⟩ := hv.notMem_vertices hS₁ hS₂
  obtain ⟨hv₁u₁, hv₁u₂, hv₂u₁, hv₂u₂, _, hu_ne, _, hv₁_in, hv₂_in⟩ :=
    doubleStar_linkable_basics hDS hv
  set V := S₁.vertices ∪ S₂.vertices
  have hV_arc : ∀ p q : Circle, closedFlipArc S₁ S₂ p q = closedArc V p q := fun _ _ ↦ rfl
  have hne12 : p₁ ≠ p₂ := hq.triple₁₂₃.ne_one_two
  have hne23 : p₂ ≠ p₃ := hq.triple₁₂₃.ne_two_three
  have hne34 : p₃ ≠ p₄ := hq.triple₁₃₄.ne_two_three
  have hne14 : p₁ ≠ p₄ := hq.triple₁₃₄.ne_three_one.symm
  have hsp_u_edge : ∀ {x y : Circle}, (x, y) ∈ S₁.edges ∨ (x, y) ∈ S₂.edges →
      EdgesSharePoint (u₁, u₂) (x, y) := by
    intro x y hxy
    rcases hxy with hxy1 | hxy2
    · obtain ⟨k₁, hk₁⟩ := hS₁; exact hk₁.edgesSharePoint h12 hxy1
    · obtain ⟨k₂, hk₂⟩ := hS₂; exact edgesSharePoint_swap_left'' (hk₂.edgesSharePoint h21 hxy2)
  have hcross13 : ∀ {x y : Circle}, (x, y) ∈ S₁.edges ∨ (x, y) ∈ S₂.edges →
      x ∉ ({u₁, u₂, v₁, v₂} : Finset Circle) → y ∉ ({u₁, u₂, v₁, v₂} : Finset Circle) →
      Circle.Separates p₁ p₃ x y ∧ Circle.Separates p₂ p₄ x y := by
    intro x y hxy hx_n hy_n
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_n hy_n
    have hsp_u := hsp_u_edge hxy
    have hsp_v := hv.edgesSharePoint hS₁ hS₂ hxy
    rw [edgesSharePoint_def] at hsp_u hsp_v
    have hsep_u : Circle.Separates u₁ u₂ x y := by
      rcases hsp_u with h | h | h | h | h
      · exact (hx_n.1 h.symm).elim
      · exact (hy_n.1 h.symm).elim
      · exact (hx_n.2.1 h.symm).elim
      · exact (hy_n.2.1 h.symm).elim
      · exact h
    have hsep_v : Circle.Separates v₁ v₂ x y := by
      rcases hsp_v with h | h | h | h | h
      · exact (hx_n.2.2.1 h.symm).elim
      · exact (hy_n.2.2.1 h.symm).elim
      · exact (hx_n.2.2.2 h.symm).elim
      · exact (hy_n.2.2.2 h.symm).elim
      · exact h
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
    have hsp_u := hsp_u_edge hxy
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
  have hp_not' : ∀ x, x ∉ ({u₁, u₂, v₁, v₂} : Finset Circle) →
      x ∉ ({p₁, p₂, p₃, p₄} : Finset Circle) := by
    intro x hx
    rcases hquad with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simpa [or_comm, or_left_comm] using hx
  have hsplit1 := pathEdges_split_of_mem_pathInt hS₁ hu₂_1 hu₁_1 hu_ne.symm hv₁_in
  have hsplit2 := pathEdges_split_of_mem_pathInt hS₂ hu₁_2 hu₂_2 hu_ne hv₂_in
  have hnot_12 := notMem_pathInt_endpoints hS₂ hu₁_2 hu₂_2 hu_ne
  have hnot_21 := notMem_pathInt_endpoints hS₁ hu₂_1 hu₁_1 hu_ne.symm
  have hnot_q2 := notMem_pathInt_endpoints hS₂ hv.2.1 hu₂_2 hv₂u₂
  have hnot_p1 := notMem_pathInt_endpoints hS₁ hu₂_1 hv.1 hv₁u₂.symm
  have hq2_not : ∀ x ∈ pathInt S₂ v₂ u₂, x ∉ ({u₁, u₂, v₁, v₂} : Finset Circle) := by
    intro x hx
    have hx2 : x ∈ S₂.vertices := pathInt_subset hv.2.1 hx
    have hx_12 : x ∈ pathInt S₂ u₁ u₂ := (hsplit2.2.2.2 x).mpr (Or.inr (Or.inr hx))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hnot_12.1 (h ▸ hx_12), fun h ↦ hnot_q2.2 (h ▸ hx),
      fun h ↦ hv₁_n2 (h ▸ hx2), fun h ↦ hnot_q2.1 (h ▸ hx)⟩
  have hq2_next_not : ∀ x ∈ pathInt S₂ v₂ u₂, S₂.next x ≠ u₂ →
      S₂.next x ∉ ({u₁, u₂, v₁, v₂} : Finset Circle) := by
    intro x hx_in hnb
    have hx2 : x ∈ S₂.vertices := pathInt_subset hv.2.1 hx_in
    have hy2 : S₂.next x ∈ S₂.vertices := S₂.next_mem hx2
    have hxv : S₂.next x ≠ v₂ := by
      intro h
      obtain ⟨i, hi0, hil, rfl⟩ := mem_pathInt_iff.mp hx_in
      rw [← Function.iterate_succ_apply' S₂.next i v₂] at h
      have hspec := pathLen_spec hS₂ hv.2.1 hu₂_2 hv₂u₂
      exact (IsStar.next_iterate_card hS₂ hv.2.1).2 (i + 1) (by omega) (by omega) h
    have hxu1 : S₂.next x ≠ u₁ := by
      intro h
      have hx_12 : x ∈ pathInt S₂ u₁ u₂ := (hsplit2.2.2.2 x).mpr (Or.inr (Or.inr hx_in))
      have h2 := ((mem_pathEdges_iff_mem_pathInt hS₂ hu₁_2 hu₂_2 hu_ne
        (S₂.next_edge_mem hx2)).mp (pathEdges_mem_of_mem_pathInt hu₁_2 hx_12).2).2
      rw [h] at h2
      rcases h2 with h2 | h2
      · exact hu_ne h2
      · exact hnot_12.1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxu1, hnb, fun h ↦ hv₁_n2 (h ▸ hy2), hxv⟩
  have hp1_not : ∀ x ∈ pathInt S₁ u₂ v₁, x ∉ ({u₁, u₂, v₁, v₂} : Finset Circle) := by
    intro x hx
    have hx1 : x ∈ S₁.vertices := pathInt_subset hu₂_1 hx
    have hx_21 : x ∈ pathInt S₁ u₂ u₁ := (hsplit1.2.2.2 x).mpr (Or.inr (Or.inl hx))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hnot_21.2 (h ▸ hx_21), fun h ↦ hnot_p1.1 (h ▸ hx),
      fun h ↦ hnot_p1.2 (h ▸ hx), fun h ↦ hv₂_n1 (h ▸ hx1)⟩
  have hp1_next_not : ∀ x ∈ pathInt S₁ u₂ v₁, S₁.next x ≠ v₁ →
      S₁.next x ∉ ({u₁, u₂, v₁, v₂} : Finset Circle) := by
    intro x hx_in hnb
    have hx1 : x ∈ S₁.vertices := pathInt_subset hu₂_1 hx_in
    have hy1 : S₁.next x ∈ S₁.vertices := S₁.next_mem hx1
    have hxu2 : S₁.next x ≠ u₂ := by
      intro h
      obtain ⟨i, hi0, hil, rfl⟩ := mem_pathInt_iff.mp hx_in
      rw [← Function.iterate_succ_apply' S₁.next i u₂] at h
      have hspec := pathLen_spec hS₁ hu₂_1 hv.1 hv₁u₂.symm
      exact (IsStar.next_iterate_card hS₁ hu₂_1).2 (i + 1) (by omega) (by omega) h
    have hxu1 : S₁.next x ≠ u₁ := by
      intro h
      have h2' := ((mem_pathEdges_iff_mem_pathInt hS₁ hu₂_1 hv.1 hv₁u₂.symm
        (S₁.next_edge_mem hx1)).mp (pathEdges_mem_of_mem_pathInt hu₂_1 hx_in).2).2
      rw [h] at h2'
      rcases h2' with h2' | h2'
      · exact hv₁u₁ h2'.symm
      · exact hnot_21.2 ((hsplit1.2.2.2 u₁).mpr (Or.inr (Or.inl h2')))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxu1, hxu2, hnb, fun h ↦ hv₂_n1 (h ▸ hy1)⟩
  have hQ2_step : (∀ v ∈ pathInt S₂ v₂ u₂,
      Circle.IsStrictCyclicTriple p₁ v p₂ ∨ Circle.IsStrictCyclicTriple p₃ v p₄) ∧
      (∀ e ∈ pathEdges S₂ v₂ u₂,
        (e.1 ∈ closedFlipArc S₁ S₂ p₁ p₂ ∧ e.2 ∈ closedFlipArc S₁ S₂ p₃ p₄) ∨
        (e.1 ∈ closedFlipArc S₁ S₂ p₃ p₄ ∧ e.2 ∈ closedFlipArc S₁ S₂ p₁ p₂)) := by
    have hres := path_alternating_aux hS₂ hv.2.1 hu₂_2 hv₂u₂
      (A := fun z ↦ z ∈ closedFlipArc S₁ S₂ p₁ p₂)
      (B := fun z ↦ z ∈ closedFlipArc S₁ S₂ p₃ p₄)
      (OA := fun z ↦ z ∈ V ∧ Circle.IsStrictCyclicTriple p₁ z p₂)
      (OB := fun z ↦ z ∈ V ∧ Circle.IsStrictCyclicTriple p₃ z p₄)
      (fun z hz ↦ by rw [hV_arc]; exact closedArc_of_lt hz.1 hz.2)
      (fun z hz ↦ by rw [hV_arc]; exact closedArc_of_lt hz.1 hz.2)
      ?_ ?_ ?_ ?_
    · refine ⟨fun v hv_in ↦ ?_, hres.2⟩
      rcases hres.1 v hv_in with h | h
      · exact Or.inl h.2
      · exact Or.inr h.2
    · intro heq
      rcases hquad with ⟨h1, _, h3, h4⟩ | ⟨_, h2, h3, _⟩
      · exfalso
        have hp : S₂.prev u₂ = v₂ := (eq_prev_of_edge_mem (heq ▸ S₂.next_edge_mem hv.2.1)).symm
        have hn : S₂.next u₂ = u₁ := (eq_next_of_edge_mem h21).symm
        have htr := S₂.prev_vertex_next_isStrictCyclicTriple hu₂_2
        rw [hp, hn, ← h1, ← h3, ← h4] at htr
        exact hq.triple₁₃₄.asymm htr
      · left
        rw [hV_arc, hV_arc, h2, h3]
        exact ⟨mem_closedArc_iff.mpr (Or.inr (Or.inl rfl)),
          mem_closedArc_iff.mpr (Or.inl rfl)⟩
    · intro hne
      have hyV : S₂.next v₂ ∈ S₂.vertices := S₂.next_mem hv.2.1
      have hynot_u1 : S₂.next v₂ ≠ u₁ := by
        intro h
        have hm := (pathEdges_mem_of_mem_pathInt hu₁_2 hv₂_in).2
        have h2 := ((mem_pathEdges_iff_mem_pathInt hS₂ hu₁_2 hu₂_2 hu_ne
          (S₂.next_edge_mem hv.2.1)).mp hm).2
        rw [h] at h2
        rcases h2 with h2 | h2
        · exact hu_ne h2
        · exact hnot_12.1 h2
      have hynot : S₂.next v₂ ∉ ({p₁, p₂, p₃, p₄} : Finset Circle) := by
        apply hp_not'
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hynot_u1, hne, fun h ↦ hv₁_n2 (h ▸ hyV), (S₂.next_ne hv.2.1).symm⟩
      have ha := hq.angleDiff_lt
      have hbw := (isStrictCyclicTriple_between_of_wedge
        (S₂.prev_vertex_next_isStrictCyclicTriple hv.2.1) hv.2.2.2).2
      rcases hquad with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · have hsep := hcross_right (Or.inr (S₂.next_edge_mem hv.2.1)) (Or.inr rfl) hynot
        have hy13 : Circle.IsStrictCyclicTriple p₁ (S₂.next p₄) p₃ := by
          rcases Circle.separates_iff.mp hsep with ⟨h, _⟩ | ⟨h, _⟩
          · exact (hq.triple₁₃₄.asymm h.rotate).elim
          · exact h
        have hy13' := hq.triple₁₃_iff.mp hy13
        rcases hq.triple₄₂_iff.mp hbw.rotate with hlt | hgt
        · have hv2_B : p₄ ∈ closedFlipArc S₁ S₂ p₃ p₄ := by
            rw [hV_arc]; exact mem_closedArc_iff.mpr (Or.inr (Or.inl rfl))
          exact Or.inr ⟨hv2_B, Finset.mem_union_right _ hyV, hq.triple₁_iff.mpr ⟨hy13'.1, hlt⟩⟩
        · exfalso; linarith
      · have hsep := hcross_right (Or.inr (S₂.next_edge_mem hv.2.1)) (Or.inl rfl) hynot
        have hy31 : Circle.IsStrictCyclicTriple p₃ (S₂.next p₂) p₁ := by
          rcases Circle.separates_iff.mp hsep with ⟨_, h'⟩ | ⟨_, h'⟩
          · exact h'
          · exact (hq.triple₁₂₃.asymm h').elim
        have hy3 := hq.triple₃₁_iff.mp hy31
        have hy24 := hq.triple₂₄_iff.mp hbw.rotate
        have hv2_A : p₂ ∈ closedFlipArc S₁ S₂ p₁ p₂ := by
          rw [hV_arc]; exact mem_closedArc_iff.mpr (Or.inr (Or.inl rfl))
        exact Or.inl ⟨hv2_A, Finset.mem_union_right _ hyV, hq.triple₃_iff.mpr ⟨hy3, hy24.2⟩⟩
    · intro x hx_in ⟨_, hOA⟩
      have hx2 : x ∈ S₂.vertices := pathInt_subset hv.2.1 hx_in
      constructor
      · intro _
        rcases hquad with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
          · rw [hV_arc]; exact mem_closedArc_iff.mpr (Or.inl rfl)
      · intro hnb
        have hsep := hcross13 (Or.inr (S₂.next_edge_mem hx2))
          (hq2_not x hx_in) (hq2_next_not x hx_in hnb)
        exact ⟨Finset.mem_union_right _ (S₂.next_mem hx2),
          hq.mem_openArc₃_of_mem_openArc₁ hOA hsep.1 hsep.2⟩
    · intro x hx_in ⟨_, hOB⟩
      have hx2 : x ∈ S₂.vertices := pathInt_subset hv.2.1 hx_in
      constructor
      · intro hnb
        exfalso
        have hp : S₂.prev u₂ = x := (eq_prev_of_edge_mem (hnb ▸ S₂.next_edge_mem hx2)).symm
        have hn : S₂.next u₂ = u₁ := (eq_next_of_edge_mem h21).symm
        have htr := S₂.prev_vertex_next_isStrictCyclicTriple hu₂_2
        rw [hp, hn] at htr
        have ha := hq.angleDiff_lt
        have hx3 := hq.triple₃_iff.mp hOB
        rcases hquad with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
          · have hx13 := hq.triple₁₃_iff.mp htr.rotate.rotate
            linarith
      · intro hnb
        have hsep := hcross13 (Or.inr (S₂.next_edge_mem hx2))
          (hq2_not x hx_in) (hq2_next_not x hx_in hnb)
        exact ⟨Finset.mem_union_right _ (S₂.next_mem hx2),
          hq.mem_openArc₁_of_mem_openArc₃ hOB hsep.1 hsep.2⟩
  have hP1_step : (∀ v ∈ pathInt S₁ u₂ v₁,
      Circle.IsStrictCyclicTriple p₂ v p₃ ∨ Circle.IsStrictCyclicTriple p₄ v p₁) ∧
      (∀ e ∈ pathEdges S₁ u₂ v₁,
        (e.1 ∈ closedFlipArc S₁ S₂ p₂ p₃ ∧ e.2 ∈ closedFlipArc S₁ S₂ p₄ p₁) ∨
        (e.1 ∈ closedFlipArc S₁ S₂ p₄ p₁ ∧ e.2 ∈ closedFlipArc S₁ S₂ p₂ p₃)) := by
    have hres := path_alternating_aux hS₁ hu₂_1 hv.1 hv₁u₂.symm
      (A := fun z ↦ z ∈ closedFlipArc S₁ S₂ p₂ p₃)
      (B := fun z ↦ z ∈ closedFlipArc S₁ S₂ p₄ p₁)
      (OA := fun z ↦ z ∈ V ∧ Circle.IsStrictCyclicTriple p₂ z p₃)
      (OB := fun z ↦ z ∈ V ∧ Circle.IsStrictCyclicTriple p₄ z p₁)
      (fun z hz ↦ by rw [hV_arc]; exact closedArc_of_lt hz.1 hz.2)
      (fun z hz ↦ by rw [hV_arc]; exact closedArc_of_lt hz.1 hz.2)
      ?_ ?_ ?_ ?_
    · refine ⟨fun v hv_in ↦ ?_, hres.2⟩
      rcases hres.1 v hv_in with h | h
      · exact Or.inl h.2
      · exact Or.inr h.2
    · intro heq
      rcases hquad with ⟨h1, h2, h3, _⟩ | ⟨_, _, h3, h4⟩
      · exfalso
        have hp : S₁.prev u₂ = u₁ := (eq_prev_of_edge_mem h12).symm
        have htr := S₁.prev_vertex_next_isStrictCyclicTriple hu₂_1
        rw [hp, heq, ← h1, ← h2, ← h3] at htr
        exact hq.triple₁₂₃.asymm htr.rotate
      · left
        rw [hV_arc, hV_arc, h3, h4]
        exact ⟨mem_closedArc_iff.mpr (Or.inr (Or.inl rfl)),
          mem_closedArc_iff.mpr (Or.inl rfl)⟩
    · intro hne
      have hyV : S₁.next u₂ ∈ S₁.vertices := S₁.next_mem hu₂_1
      have hp : S₁.prev u₂ = u₁ := (eq_prev_of_edge_mem h12).symm
      have htr := S₁.prev_vertex_next_isStrictCyclicTriple hu₂_1
      rw [hp] at htr
      have hynot : S₁.next u₂ ∉ ({p₁, p₂, p₃, p₄} : Finset Circle) := by
        apply hp_not'
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨htr.ne_three_one, (S₁.next_ne hu₂_1).symm, hne, fun h ↦ hv₂_n1 (h ▸ hyV)⟩
      have ha := hq.angleDiff_lt
      have hu₂_A : u₂ ∈ closedFlipArc S₁ S₂ p₂ p₃ := by
        rw [hV_arc]
        rcases hquad with ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩ <;>
          · rw [h3]; exact mem_closedArc_iff.mpr (Or.inr (Or.inl rfl))
      have hy4 : Circle.IsStrictCyclicTriple p₄ (S₁.next u₂) p₁ := by
        rcases hquad with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        · have hsep := hcross_left (Or.inl (S₁.next_edge_mem hu₂_1)) (Or.inr rfl) hynot
          have hy42 : Circle.IsStrictCyclicTriple p₄ (S₁.next p₃) p₂ := by
            rcases Circle.separates_iff.mp hsep with ⟨_, h'⟩ | ⟨_, h'⟩
            · exact h'
            · exact (hq.rotate.triple₁₂₃.asymm h').elim
          have hy3 := hq.triple₃₁_iff.mp htr.rotate
          rcases hq.triple₄₂_iff.mp hy42 with hlt | hgt
          · exfalso; linarith
          · exact hq.triple₄_iff.mpr hgt
      exact Or.inl ⟨hu₂_A, Finset.mem_union_left _ hyV, hy4⟩
    · intro x hx_in ⟨_, hOA⟩
      have hx1 : x ∈ S₁.vertices := pathInt_subset hu₂_1 hx_in
      constructor
      · intro hnb
        have hbw := (isStrictCyclicTriple_between_of_wedge
          (S₁.prev_vertex_next_isStrictCyclicTriple hv.1) hv.2.2.1).1
        have hpx : S₁.prev v₁ = x := (eq_prev_of_edge_mem (hnb ▸ S₁.next_edge_mem hx1)).symm
        have htr : Circle.IsStrictCyclicTriple x v₁ v₂ := hpx ▸ hbw
        rcases hquad with ⟨_, h2, _, h4⟩ | ⟨_, _, _, h4⟩
        · exfalso
          have ha := hq.angleDiff_lt
          have hx2 := hq.triple₂_iff.mp hOA
          rw [← h2, ← h4] at htr
          rcases hq.triple₄₂_iff.mp htr.rotate.rotate with hlt | hgt <;> linarith
        · rw [hV_arc, h4]; exact mem_closedArc_iff.mpr (Or.inl rfl)
      · intro hnb
        have hsep := hcross13 (Or.inl (S₁.next_edge_mem hx1))
          (hp1_not x hx_in) (hp1_next_not x hx_in hnb)
        exact ⟨Finset.mem_union_left _ (S₁.next_mem hx1),
          hq.mem_openArc₄_of_mem_openArc₂ hOA hsep.1 hsep.2⟩
    · intro x hx_in ⟨_, hOB⟩
      have hx1 : x ∈ S₁.vertices := pathInt_subset hu₂_1 hx_in
      constructor
      · intro hnb
        have hbw := (isStrictCyclicTriple_between_of_wedge
          (S₁.prev_vertex_next_isStrictCyclicTriple hv.1) hv.2.2.1).1
        have hpx : S₁.prev v₁ = x := (eq_prev_of_edge_mem (hnb ▸ S₁.next_edge_mem hx1)).symm
        have htr : Circle.IsStrictCyclicTriple x v₁ v₂ := hpx ▸ hbw
        rcases hquad with ⟨_, h2, _, _⟩ | ⟨_, h2, _, h4⟩
        · rw [hV_arc, h2]; exact mem_closedArc_iff.mpr (Or.inl rfl)
        · exfalso
          have ha := hq.angleDiff_lt
          have hx4 := hq.triple₄_iff.mp hOB
          rw [← h4, ← h2] at htr
          have hx24 := hq.triple₂₄_iff.mp htr.rotate.rotate
          linarith
      · intro hnb
        have hsep := hcross13 (Or.inl (S₁.next_edge_mem hx1))
          (hp1_not x hx_in) (hp1_next_not x hx_in hnb)
        exact ⟨Finset.mem_union_left _ (S₁.next_mem hx1),
          hq.mem_openArc₂_of_mem_openArc₄ hOB hsep.1 hsep.2⟩
  exact ⟨hQ2_step.1, hQ2_step.2, hP1_step.1, hP1_step.2⟩

private lemma flip_regions_of_quad {S₁ S₂ : CyclicPolygon} {u₁ u₂ v₁ v₂ p₁ p₂ p₃ p₄ : Circle}
    (hDS : IsDoubleStar S₁ S₂ u₁ u₂) (hv : IsLinkableBetween S₁ S₂ v₁ v₂)
    (hq : CyclicQuad p₁ p₂ p₃ p₄)
    (hquad : (p₁ = u₁ ∧ p₂ = v₁ ∧ p₃ = u₂ ∧ p₄ = v₂) ∨
      (p₁ = u₁ ∧ p₂ = v₂ ∧ p₃ = u₂ ∧ p₄ = v₁)) :
    Disjoint (pathInt S₂ v₂ u₂) (pathInt S₁ u₂ v₁) ∧
      ∀ e ∈ pathEdges S₂ v₂ u₂, ∀ f ∈ pathEdges S₁ u₂ v₁, EdgesSharePoint e f := by
  classical
  have hca : ∀ p q : Circle,
      closedFlipArc S₁ S₂ p q = closedArc (S₁.vertices ∪ S₂.vertices) p q := fun _ _ ↦ rfl
  obtain ⟨hq2, hq2e, hp1, hp1e⟩ := path_mem_four_regions_of_doubleStar hDS hv hq hquad
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx2 hx1
    exact hq.disjoint_openArc_even_odd ⟨hp1 x hx1, hq2 x hx2⟩
  · intro e he f hf
    have hqe := hq2e e he
    have hpf := hp1e f hf
    simp only [hca] at hqe hpf
    rcases hpf with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩ <;> rcases hqe with ⟨he1, he2⟩ | ⟨he1, he2⟩
    · exact edgesSharePoint_symm
        (edgesSharePoint_of_mem_closedArc_alternating hq.triple₁₂₃ hq.triple₁₃₄ hf1 hf2 he1 he2)
    · exact edgesSharePoint_symm (edgesSharePoint_swap_right''
        (edgesSharePoint_of_mem_closedArc_alternating hq.triple₁₂₃ hq.triple₁₃₄ hf1 hf2 he2 he1))
    · exact edgesSharePoint_symm (edgesSharePoint_swap_left''
        (edgesSharePoint_of_mem_closedArc_alternating hq.triple₁₂₃ hq.triple₁₃₄ hf2 hf1 he1 he2))
    · exact edgesSharePoint_symm (edgesSharePoint_swap_left'' (edgesSharePoint_swap_right''
        (edgesSharePoint_of_mem_closedArc_alternating hq.triple₁₂₃ hq.triple₁₃₄ hf2 hf1 he2 he1)))

private lemma flip_regions {S₁ S₂ : CyclicPolygon} {u₁ u₂ v₁ v₂ : Circle}
    (hDS : IsDoubleStar S₁ S₂ u₁ u₂) (hv : IsLinkableBetween S₁ S₂ v₁ v₂) :
    Disjoint (pathInt S₂ v₂ u₂) (pathInt S₁ u₂ v₁) ∧
      ∀ e ∈ pathEdges S₂ v₂ u₂, ∀ f ∈ pathEdges S₁ u₂ v₁, EdgesSharePoint e f := by
  obtain ⟨_, _, _, _, _, _, hsep, _, _⟩ := doubleStar_linkable_basics hDS hv
  rcases Circle.separates_iff.mp hsep with ⟨huv1, _⟩ | ⟨huv2, _⟩
  · exact flip_regions_of_quad hDS hv (cyclicQuad_of_separates hsep huv1)
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  · exact flip_regions_of_quad hDS hv
      (cyclicQuad_of_separates ((Circle.separates_swap_right _ _ _ _).mp hsep) huv2)
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩)

private lemma flipEdges_spec {S₁ S₂ : CyclicPolygon} {u₁ u₂ v₁ v₂ : Circle}
    (hDS : IsDoubleStar S₁ S₂ u₁ u₂) (hv : IsLinkableBetween S₁ S₂ v₁ v₂) :
    ∃ hC : IsCycleEdges (flipEdges S₁ S₂ u₁ u₂ v₁ v₂),
      (cycleOfEdges (flipEdges S₁ S₂ u₁ u₂ v₁ v₂) hC).IsStar ∧
      (∀ x : Circle, x ∈ (cycleOfEdges (flipEdges S₁ S₂ u₁ u₂ v₁ v₂) hC).vertices ↔
        x = v₁ ∨ x = v₂ ∨ x = u₂ ∨ x ∈ pathInt S₂ v₂ u₂ ∨ x ∈ pathInt S₁ u₂ v₁) ∧
      ∀ w ∈ (cycleOfEdges (flipEdges S₁ S₂ u₁ u₂ v₁ v₂) hC).vertices, ∀ t : Circle,
        (t = (cycleOfEdges (flipEdges S₁ S₂ u₁ u₂ v₁ v₂) hC).prev w ∨
          Circle.IsStrictCyclicTriple
            ((cycleOfEdges (flipEdges S₁ S₂ u₁ u₂ v₁ v₂) hC).next w) t
            ((cycleOfEdges (flipEdges S₁ S₂ u₁ u₂ v₁ v₂) hC).prev w)) →
        (w ∈ S₁.vertices ∧
          (t = S₁.prev w ∨ Circle.IsStrictCyclicTriple (S₁.next w) t (S₁.prev w))) ∨
        (w ∈ S₂.vertices ∧
          (t = S₂.prev w ∨ Circle.IsStrictCyclicTriple (S₂.next w) t (S₂.prev w))) := by
  classical
  have ⟨hS₁, hS₂, _, h12, h21⟩ := isDoubleStar_iff.mp hDS
  have hu₂_1 : u₂ ∈ S₁.vertices := (S₁.edges_subset _ h12).2
  have hu₂_2 : u₂ ∈ S₂.vertices := (S₂.edges_subset _ h21).1
  obtain ⟨hv₁_n2, hv₂_n1, _⟩ := hv.notMem_vertices hS₁ hS₂
  obtain ⟨_, hv₁u₂, _, hv₂u₂, hv_ne, _, _, _, _⟩ := doubleStar_linkable_basics hDS hv
  obtain ⟨hdisj_int, hshare_paths⟩ := flip_regions hDS hv
  have hnot_q2 := notMem_pathInt_endpoints hS₂ hv.2.1 hu₂_2 hv₂u₂
  have hnot_p1 := notMem_pathInt_endpoints hS₁ hu₂_1 hv.1 hv₁u₂.symm
  set E := flipEdges S₁ S₂ u₁ u₂ v₁ v₂
  have hmem_E : ∀ e : Circle × Circle, e ∈ E ↔
      e = (v₁, v₂) ∨ e ∈ pathEdges S₂ v₂ u₂ ∨ e ∈ pathEdges S₁ u₂ v₁ :=
    fun _ ↦ mem_flipEdges_iff
  have hV_mem : ∀ x : Circle, x ∈ edgeVertices E ↔
      x = v₁ ∨ x = v₂ ∨ x = u₂ ∨ x ∈ pathInt S₂ v₂ u₂ ∨ x ∈ pathInt S₁ u₂ v₁ := by
    intro x
    rw [mem_edgeVertices_iff]
    constructor
    · rintro ⟨w, hw⟩
      rcases (hmem_E _).mp hw with heq | hw | hw
      · exact Or.inl (Prod.ext_iff.mp heq).1
      · have h := ((mem_pathEdges_iff_mem_pathInt hS₂ hv.2.1 hu₂_2 hv₂u₂
          (pathEdges_subset hv.2.1 hw)).mp hw).1
        rcases h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · have h := ((mem_pathEdges_iff_mem_pathInt hS₁ hu₂_1 hv.1 hv₁u₂.symm
          (pathEdges_subset hu₂_1 hw)).mp hw).1
        rcases h with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · rintro (hx_v1 | hx_v2 | hx_u2 | hx | hx)
      · rw [hx_v1]; exact ⟨v₂, (hmem_E _).mpr (Or.inl rfl)⟩
      · rw [hx_v2]
        have hx' : v₂ ∈ edgeVertices (pathEdges S₂ v₂ u₂) :=
          (mem_edgeVertices_pathEdges_iff hS₂ hv.2.1 hu₂_2 hv₂u₂).mpr (Or.inl rfl)
        obtain ⟨w, hw⟩ := mem_edgeVertices_iff.mp hx'
        exact ⟨w, (hmem_E _).mpr (Or.inr (Or.inl hw))⟩
      · rw [hx_u2]
        have hx' : u₂ ∈ edgeVertices (pathEdges S₁ u₂ v₁) :=
          (mem_edgeVertices_pathEdges_iff hS₁ hu₂_1 hv.1 hv₁u₂.symm).mpr (Or.inl rfl)
        obtain ⟨w, hw⟩ := mem_edgeVertices_iff.mp hx'
        exact ⟨w, (hmem_E _).mpr (Or.inr (Or.inr hw))⟩
      · have hx' : x ∈ edgeVertices (pathEdges S₂ v₂ u₂) :=
          (mem_edgeVertices_pathEdges_iff hS₂ hv.2.1 hu₂_2 hv₂u₂).mpr (Or.inr hx)
        obtain ⟨w, hw⟩ := mem_edgeVertices_iff.mp hx'
        exact ⟨w, (hmem_E _).mpr (Or.inr (Or.inl hw))⟩
      · have hx' : x ∈ edgeVertices (pathEdges S₁ u₂ v₁) :=
          (mem_edgeVertices_pathEdges_iff hS₁ hu₂_1 hv.1 hv₁u₂.symm).mpr (Or.inr hx)
        obtain ⟨w, hw⟩ := mem_edgeVertices_iff.mp hx'
        exact ⟨w, (hmem_E _).mpr (Or.inr (Or.inr hw))⟩
  have he2_mem : ∀ e ∈ E, e.2 ∈ edgeVertices E := by
    intro e he
    rw [hV_mem]
    rcases (hmem_E e).mp he with rfl | hw | hw
    · exact Or.inr (Or.inl rfl)
    · have h := ((mem_pathEdges_iff_mem_pathInt hS₂ hv.2.1 hu₂_2 hv₂u₂
        (pathEdges_subset hv.2.1 hw)).mp hw).2
      rcases h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · have h := ((mem_pathEdges_iff_mem_pathInt hS₁ hu₂_1 hv.1 hv₁u₂.symm
        (pathEdges_subset hu₂_1 hw)).mp hw).2
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hS2_end : ∀ e ∈ pathEdges S₂ v₂ u₂,
      e.1 ∈ S₂.vertices ∧ e.2 ∈ S₂.vertices ∧ e.1 ≠ u₂ ∧ e.2 ≠ v₂ ∧
      (e.1 = v₂ ∨ e.1 ∈ pathInt S₂ v₂ u₂) ∧ (e.2 = u₂ ∨ e.2 ∈ pathInt S₂ v₂ u₂) := by
    intro e he
    have heS := pathEdges_subset hv.2.1 he
    have hm := (mem_pathEdges_iff_mem_pathInt hS₂ hv.2.1 hu₂_2 hv₂u₂ heS).mp he
    refine ⟨(S₂.edges_subset _ heS).1, (S₂.edges_subset _ heS).2, ?_, ?_, hm.1, hm.2⟩
    · rintro h; rcases hm.1 with h' | h'
      · exact hv₂u₂ (h'.symm.trans h)
      · exact hnot_q2.2 (h ▸ h')
    · rintro h; rcases hm.2 with h' | h'
      · exact hv₂u₂ (h.symm.trans h')
      · exact hnot_q2.1 (h ▸ h')
  have hS1_end : ∀ e ∈ pathEdges S₁ u₂ v₁,
      e.1 ∈ S₁.vertices ∧ e.2 ∈ S₁.vertices ∧ e.1 ≠ v₁ ∧ e.2 ≠ u₂ ∧
      (e.1 = u₂ ∨ e.1 ∈ pathInt S₁ u₂ v₁) ∧ (e.2 = v₁ ∨ e.2 ∈ pathInt S₁ u₂ v₁) := by
    intro e he
    have heS := pathEdges_subset hu₂_1 he
    have hm := (mem_pathEdges_iff_mem_pathInt hS₁ hu₂_1 hv.1 hv₁u₂.symm heS).mp he
    refine ⟨(S₁.edges_subset _ heS).1, (S₁.edges_subset _ heS).2, ?_, ?_, hm.1, hm.2⟩
    · rintro h; rcases hm.1 with h' | h'
      · exact hv₁u₂ (h.symm.trans h')
      · exact hnot_p1.2 (h ▸ h')
    · rintro h; rcases hm.2 with h' | h'
      · exact hv₁u₂ (h'.symm.trans h)
      · exact hnot_p1.1 (h ▸ h')
  have hq2_first : (v₂, S₂.next v₂) ∈ pathEdges S₂ v₂ u₂ :=
    next_start_mem_pathEdges hS₂ hv.2.1 hu₂_2 hv₂u₂
  have hq2_last : (S₂.prev u₂, u₂) ∈ pathEdges S₂ v₂ u₂ :=
    prev_end_mem_pathEdges hS₂ hv.2.1 hu₂_2 hv₂u₂
  have hp1_first : (u₂, S₁.next u₂) ∈ pathEdges S₁ u₂ v₁ :=
    next_start_mem_pathEdges hS₁ hu₂_1 hv.1 hv₁u₂.symm
  have hp1_last : (S₁.prev v₁, v₁) ∈ pathEdges S₁ u₂ v₁ :=
    prev_end_mem_pathEdges hS₁ hu₂_1 hv.1 hv₁u₂.symm
  have hq2_in : ∀ {y : Circle}, y ∈ pathInt S₂ v₂ u₂ → (S₂.prev y, y) ∈ pathEdges S₂ v₂ u₂ :=
    fun hy2 ↦ (pathEdges_mem_of_mem_pathInt hv.2.1 hy2).1
  have hq2_out : ∀ {x : Circle}, x ∈ pathInt S₂ v₂ u₂ → (x, S₂.next x) ∈ pathEdges S₂ v₂ u₂ :=
    fun hx2 ↦ (pathEdges_mem_of_mem_pathInt hv.2.1 hx2).2
  have hp1_in : ∀ {y : Circle}, y ∈ pathInt S₁ u₂ v₁ → (S₁.prev y, y) ∈ pathEdges S₁ u₂ v₁ :=
    fun hy1 ↦ (pathEdges_mem_of_mem_pathInt hu₂_1 hy1).1
  have hp1_out : ∀ {x : Circle}, x ∈ pathInt S₁ u₂ v₁ → (x, S₁.next x) ∈ pathEdges S₁ u₂ v₁ :=
    fun hx1 ↦ (pathEdges_mem_of_mem_pathInt hu₂_1 hx1).2
  have hindeg : ∀ y ∈ edgeVertices E, ∃! x, (x, y) ∈ E := by
    intro y hy
    rw [hV_mem] at hy
    rcases hy with hy_v1 | hy_v2 | hy_u2 | hy2 | hy1
    · rw [hy_v1]
      refine ⟨S₁.prev v₁, (hmem_E _).mpr (Or.inr (Or.inr hp1_last)), ?_⟩
      rintro x hx
      rcases (hmem_E _).mp hx with heq | he2 | he1
      · exact (hv_ne (Prod.ext_iff.mp heq).2).elim
      · exact (hv₁_n2 (hS2_end _ he2).2.1).elim
      · exact eq_prev_of_edge_mem (pathEdges_subset hu₂_1 he1)
    · rw [hy_v2]
      refine ⟨v₁, (hmem_E _).mpr (Or.inl rfl), ?_⟩
      rintro x hx
      rcases (hmem_E _).mp hx with heq | he2 | he1
      · exact (Prod.ext_iff.mp heq).1
      · exact ((hS2_end _ he2).2.2.2.1 rfl).elim
      · exact (hv₂_n1 (hS1_end _ he1).2.1).elim
    · rw [hy_u2]
      refine ⟨S₂.prev u₂, (hmem_E _).mpr (Or.inr (Or.inl hq2_last)), ?_⟩
      rintro x hx
      rcases (hmem_E _).mp hx with heq | he2 | he1
      · exact (hv₂u₂ (Prod.ext_iff.mp heq).2.symm).elim
      · exact eq_prev_of_edge_mem (pathEdges_subset hv.2.1 he2)
      · exact ((hS1_end _ he1).2.2.2.1 rfl).elim
    · have hyS2 := pathInt_subset hv.2.1 hy2
      refine ⟨S₂.prev y, (hmem_E _).mpr (Or.inr (Or.inl (hq2_in hy2))), ?_⟩
      rintro x hx
      rcases (hmem_E _).mp hx with heq | he2 | he1
      · exact (hnot_q2.1 ((show y = v₂ from (Prod.ext_iff.mp heq).2) ▸ hy2)).elim
      · exact eq_prev_of_edge_mem (pathEdges_subset hv.2.1 he2)
      · exact (Finset.disjoint_left.mp hdisj_int hy2 (by
          rcases (hS1_end _ he1).2.2.2.2.2 with heq | hin
          · exact (hv₁_n2 (heq ▸ hyS2)).elim
          · exact hin)).elim
    · have hyS1 := pathInt_subset hu₂_1 hy1
      refine ⟨S₁.prev y, (hmem_E _).mpr (Or.inr (Or.inr (hp1_in hy1))), ?_⟩
      rintro x hx
      rcases (hmem_E _).mp hx with heq | he2 | he1
      · exact (hv₂_n1 ((show y = v₂ from (Prod.ext_iff.mp heq).2) ▸ hyS1)).elim
      · exact (Finset.disjoint_left.mp hdisj_int (by
          rcases (hS2_end _ he2).2.2.2.2.2 with heq | hin
          · exact (hnot_p1.1 (heq ▸ hy1)).elim
          · exact hin) hy1).elim
      · exact eq_prev_of_edge_mem (pathEdges_subset hu₂_1 he1)
  have houtdeg : ∀ x ∈ edgeVertices E, ∃! w, (x, w) ∈ E := by
    intro x hx
    rw [hV_mem] at hx
    rcases hx with hx_v1 | hx_v2 | hx_u2 | hx2 | hx1
    · rw [hx_v1]
      refine ⟨v₂, (hmem_E _).mpr (Or.inl rfl), ?_⟩
      rintro w hw
      rcases (hmem_E _).mp hw with heq | he2 | he1
      · exact (Prod.ext_iff.mp heq).2
      · exact (hv₁_n2 (hS2_end _ he2).1).elim
      · exact ((hS1_end _ he1).2.2.1 rfl).elim
    · rw [hx_v2]
      refine ⟨S₂.next v₂, (hmem_E _).mpr (Or.inr (Or.inl hq2_first)), ?_⟩
      rintro w hw
      rcases (hmem_E _).mp hw with heq | he2 | he1
      · exact (hv_ne (Prod.ext_iff.mp heq).1.symm).elim
      · exact eq_next_of_edge_mem (pathEdges_subset hv.2.1 he2)
      · exact (hv₂_n1 (hS1_end _ he1).1).elim
    · rw [hx_u2]
      refine ⟨S₁.next u₂, (hmem_E _).mpr (Or.inr (Or.inr hp1_first)), ?_⟩
      rintro w hw
      rcases (hmem_E _).mp hw with heq | he2 | he1
      · exact (hv₁u₂ (Prod.ext_iff.mp heq).1.symm).elim
      · exact ((hS2_end _ he2).2.2.1 rfl).elim
      · exact eq_next_of_edge_mem (pathEdges_subset hu₂_1 he1)
    · have hxS2 := pathInt_subset hv.2.1 hx2
      refine ⟨S₂.next x, (hmem_E _).mpr (Or.inr (Or.inl (hq2_out hx2))), ?_⟩
      rintro w hw
      rcases (hmem_E _).mp hw with heq | he2 | he1
      · exact (hv₁_n2 ((show x = v₁ from (Prod.ext_iff.mp heq).1) ▸ hxS2)).elim
      · exact eq_next_of_edge_mem (pathEdges_subset hv.2.1 he2)
      · exact (Finset.disjoint_left.mp hdisj_int hx2 (by
          rcases (hS1_end _ he1).2.2.2.2.1 with heq | hin
          · exact (hnot_q2.2 (heq ▸ hx2)).elim
          · exact hin)).elim
    · have hxS1 := pathInt_subset hu₂_1 hx1
      refine ⟨S₁.next x, (hmem_E _).mpr (Or.inr (Or.inr (hp1_out hx1))), ?_⟩
      rintro w hw
      rcases (hmem_E _).mp hw with heq | he2 | he1
      · exact (hnot_p1.2 ((show x = v₁ from (Prod.ext_iff.mp heq).1) ▸ hx1)).elim
      · exact (Finset.disjoint_left.mp hdisj_int (by
          rcases (hS2_end _ he2).2.2.2.2.1 with heq | hin
          · exact (hv₂_n1 (heq ▸ hxS1)).elim
          · exact hin) hx1).elim
      · exact eq_next_of_edge_mem (pathEdges_subset hu₂_1 he1)
  have hu2_lt1 : 0 < Circle.angleDiff u₂ (S₁.next u₂) ∧
      Circle.angleDiff u₂ (S₁.next u₂) < Circle.angleDiff u₂ u₁ := by
    have htr := S₁.prev_vertex_next_isStrictCyclicTriple hu₂_1
    rw [(eq_prev_of_edge_mem h12).symm] at htr
    exact Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate
  have hu2_lt2 : 0 < Circle.angleDiff u₂ u₁ ∧
      Circle.angleDiff u₂ u₁ < Circle.angleDiff u₂ (S₂.prev u₂) := by
    have htr := S₂.prev_vertex_next_isStrictCyclicTriple hu₂_2
    rw [(eq_next_of_edge_mem h21).symm] at htr
    exact Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate
  have hanti : ∀ u v w : Circle, (u, v) ∈ E → (v, w) ∈ E → Circle.IsStrictCyclicTriple u v w := by
    intro u v w huv_E hvw_E
    have hv_mem : v ∈ edgeVertices E := he2_mem _ huv_E
    rw [hV_mem] at hv_mem
    rcases hv_mem with hv_eq | hv_eq | hv_eq | hv2 | hv1
    · rw [hv_eq] at huv_E hvw_E
      have hu_eq : u = S₁.prev v₁ := (hindeg v₁ (he2_mem _ huv_E)).unique huv_E
        ((hmem_E _).mpr (Or.inr (Or.inr hp1_last)))
      have hw_eq : w = v₂ := (houtdeg v₁ (he2_mem _ huv_E)).unique hvw_E
        ((hmem_E _).mpr (Or.inl rfl))
      rw [hv_eq, hu_eq, hw_eq]
      exact (isStrictCyclicTriple_between_of_wedge
        (S₁.prev_vertex_next_isStrictCyclicTriple hv.1) hv.2.2.1).1
    · rw [hv_eq] at huv_E hvw_E
      have hu_eq : u = v₁ := (hindeg v₂ (he2_mem _ huv_E)).unique huv_E
        ((hmem_E _).mpr (Or.inl rfl))
      have hw_eq : w = S₂.next v₂ := (houtdeg v₂ (he2_mem _ huv_E)).unique hvw_E
        ((hmem_E _).mpr (Or.inr (Or.inl hq2_first)))
      rw [hv_eq, hu_eq, hw_eq]
      exact (isStrictCyclicTriple_between_of_wedge
        (S₂.prev_vertex_next_isStrictCyclicTriple hv.2.1) hv.2.2.2).2
    · rw [hv_eq] at huv_E hvw_E
      have hu_eq : u = S₂.prev u₂ := (hindeg u₂ (he2_mem _ huv_E)).unique huv_E
        ((hmem_E _).mpr (Or.inr (Or.inl hq2_last)))
      have hw_eq : w = S₁.next u₂ := (houtdeg u₂ (he2_mem _ huv_E)).unique hvw_E
        ((hmem_E _).mpr (Or.inr (Or.inr hp1_first)))
      rw [hv_eq, hu_eq, hw_eq]
      exact (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
        ⟨hu2_lt1.1, hu2_lt1.2.trans hu2_lt2.2⟩).rotate.rotate
    · have hu_eq : u = S₂.prev v := (hindeg v (he2_mem _ huv_E)).unique huv_E
        ((hmem_E _).mpr (Or.inr (Or.inl (hq2_in hv2))))
      have hw_eq : w = S₂.next v := (houtdeg v (he2_mem _ huv_E)).unique hvw_E
        ((hmem_E _).mpr (Or.inr (Or.inl (hq2_out hv2))))
      rw [hu_eq, hw_eq]
      exact S₂.prev_vertex_next_isStrictCyclicTriple (pathInt_subset hv.2.1 hv2)
    · have hu_eq : u = S₁.prev v := (hindeg v (he2_mem _ huv_E)).unique huv_E
        ((hmem_E _).mpr (Or.inr (Or.inr (hp1_in hv1))))
      have hw_eq : w = S₁.next v := (houtdeg v (he2_mem _ huv_E)).unique hvw_E
        ((hmem_E _).mpr (Or.inr (Or.inr (hp1_out hv1))))
      rw [hu_eq, hw_eq]
      exact S₁.prev_vertex_next_isStrictCyclicTriple (pathInt_subset hu₂_1 hv1)
  have hC : IsCycleEdges E := ⟨⟨(v₁, v₂), (hmem_E _).mpr (Or.inl rfl)⟩, he2_mem, hindeg,
    houtdeg, hanti⟩
  set C := cycleOfEdges E hC
  have hstar : C.IsStar := by
    rw [isStar_iff_forall_edgesSharePoint]
    intro e he f hf
    change e ∈ E at he
    change f ∈ E at hf
    rcases (hmem_E e).mp he with rfl | he2 | he1 <;>
    rcases (hmem_E f).mp hf with rfl | hf2 | hf1
    · exact Or.inl rfl
    · exact hv.edgesSharePoint hS₁ hS₂ (Or.inr (pathEdges_subset hv.2.1 hf2))
    · exact hv.edgesSharePoint hS₁ hS₂ (Or.inl (pathEdges_subset hu₂_1 hf1))
    · exact edgesSharePoint_symm (hv.edgesSharePoint hS₁ hS₂
        (Or.inr (pathEdges_subset hv.2.1 he2)))
    · obtain ⟨k₂, hk₂⟩ := hS₂
      exact hk₂.edgesSharePoint (pathEdges_subset hv.2.1 he2) (pathEdges_subset hv.2.1 hf2)
    · exact hshare_paths e he2 f hf1
    · exact edgesSharePoint_symm (hv.edgesSharePoint hS₁ hS₂
        (Or.inl (pathEdges_subset hu₂_1 he1)))
    · exact edgesSharePoint_symm (hshare_paths f hf2 e he1)
    · obtain ⟨k₁, hk₁⟩ := hS₁
      exact hk₁.edgesSharePoint (pathEdges_subset hu₂_1 he1) (pathEdges_subset hu₂_1 hf1)
  have harc_sub : ∀ w ∈ C.vertices, ∀ t : Circle,
      (t = C.prev w ∨ Circle.IsStrictCyclicTriple (C.next w) t (C.prev w)) →
      (w ∈ S₁.vertices ∧ (t = S₁.prev w ∨ Circle.IsStrictCyclicTriple (S₁.next w) t (S₁.prev w))) ∨
      (w ∈ S₂.vertices ∧
        (t = S₂.prev w ∨ Circle.IsStrictCyclicTriple (S₂.next w) t (S₂.prev w))) := by
    intro w hw t ht
    have hwE : w ∈ edgeVertices E := hw
    rw [hV_mem] at hwE
    have hc_pn : ∀ {p q : Circle}, (p, w) ∈ E → (w, q) ∈ E → C.prev w = p ∧ C.next w = q :=
      fun hp hq ↦ ⟨(eq_prev_of_edge_mem hp).symm, (eq_next_of_edge_mem hq).symm⟩
    rcases hwE with hw_eq | hw_eq | hw_eq | hw2 | hw1
    · left
      rw [hw_eq] at ht ⊢
      obtain ⟨hp, hn⟩ := hc_pn (hw_eq.symm ▸ (hmem_E _).mpr (Or.inr (Or.inr hp1_last)))
        (hw_eq.symm ▸ (hmem_E _).mpr (Or.inl rfl))
      rw [hw_eq] at hp hn
      refine ⟨hv.1, ?_⟩
      rw [hp, hn] at ht
      rcases ht with rfl | htr
      · exact Or.inl rfl
      · exact Or.inr (hv.2.2.1.rotate.rotate.trans htr.rotate.rotate).rotate
    · right
      rw [hw_eq] at ht ⊢
      obtain ⟨hp, hn⟩ := hc_pn (hw_eq.symm ▸ (hmem_E _).mpr (Or.inl rfl))
        (hw_eq.symm ▸ (hmem_E _).mpr (Or.inr (Or.inl hq2_first)))
      rw [hw_eq] at hp hn
      refine ⟨hv.2.1, ?_⟩
      rw [hp, hn] at ht
      rcases ht with rfl | htr
      · exact Or.inr hv.2.2.2
      · exact Or.inr (htr.trans hv.2.2.2)
    · rw [hw_eq] at ht ⊢
      obtain ⟨hp, hn⟩ := hc_pn (hw_eq.symm ▸ (hmem_E _).mpr (Or.inr (Or.inl hq2_last)))
        (hw_eq.symm ▸ (hmem_E _).mpr (Or.inr (Or.inr hp1_first)))
      rw [hw_eq] at hp hn
      rw [hp, hn] at ht
      rcases ht with rfl | htr
      · exact Or.inr ⟨hu₂_2, Or.inl rfl⟩
      · have hmem_t := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo
          (hu2_lt1.2.trans hu2_lt2.2)).mp htr
        have hp1 : S₁.prev u₂ = u₁ := (eq_prev_of_edge_mem h12).symm
        have hn2 : S₂.next u₂ = u₁ := (eq_next_of_edge_mem h21).symm
        rcases lt_trichotomy (Circle.angleDiff u₂ t) (Circle.angleDiff u₂ u₁) with hlt | heq | hgt
        · left
          refine ⟨hu₂_1, Or.inr ?_⟩
          rw [hp1]
          exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hu2_lt1.2).mpr ⟨hmem_t.1, hlt⟩
        · left
          refine ⟨hu₂_1, Or.inl ?_⟩
          rw [hp1]
          by_contra hne
          exact Circle.angleDiff_ne_of_ne hne heq
        · right
          refine ⟨hu₂_2, Or.inr ?_⟩
          rw [hn2]
          exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hu2_lt2.2).mpr ⟨hgt, hmem_t.2⟩
    · right
      obtain ⟨hp, hn⟩ := hc_pn ((hmem_E _).mpr (Or.inr (Or.inl (hq2_in hw2))))
        ((hmem_E _).mpr (Or.inr (Or.inl (hq2_out hw2))))
      refine ⟨pathInt_subset hv.2.1 hw2, ?_⟩
      rwa [hp, hn] at ht
    · left
      obtain ⟨hp, hn⟩ := hc_pn ((hmem_E _).mpr (Or.inr (Or.inr (hp1_in hw1))))
        ((hmem_E _).mpr (Or.inr (Or.inr (hp1_out hw1))))
      refine ⟨pathInt_subset hu₂_1 hw1, ?_⟩
      rwa [hp, hn] at ht
  exact ⟨hC, hstar, hV_mem, harc_sub⟩

private lemma flip_mutuallyIndependent {S₁ S₂ : CyclicPolygon} {u₁ u₂ v₁ v₂ : Circle}
    (hDS : IsDoubleStar S₁ S₂ u₁ u₂) (hv : IsLinkableBetween S₁ S₂ v₁ v₂)
    {hC₁ : IsCycleEdges (flipEdges S₁ S₂ u₁ u₂ v₁ v₂)}
    {hC₂ : IsCycleEdges (flipEdges S₂ S₁ u₂ u₁ v₂ v₁)}
    (hV₁ : ∀ x : Circle, x ∈ (cycleOfEdges (flipEdges S₁ S₂ u₁ u₂ v₁ v₂) hC₁).vertices ↔
      x = v₁ ∨ x = v₂ ∨ x = u₂ ∨ x ∈ pathInt S₂ v₂ u₂ ∨ x ∈ pathInt S₁ u₂ v₁)
    (hV₂ : ∀ x : Circle, x ∈ (cycleOfEdges (flipEdges S₂ S₁ u₂ u₁ v₂ v₁) hC₂).vertices ↔
      x = v₂ ∨ x = v₁ ∨ x = u₁ ∨ x ∈ pathInt S₁ v₁ u₁ ∨ x ∈ pathInt S₂ u₁ v₂) :
    MutuallyIndependent
      (cycleOfEdges (flipEdges S₁ S₂ u₁ u₂ v₁ v₂) hC₁)
      (cycleOfEdges (flipEdges S₂ S₁ u₂ u₁ v₂ v₁) hC₂) := by
  classical
  have ⟨hS₁, hS₂, hindep, _, _⟩ := isDoubleStar_iff.mp hDS
  obtain ⟨hu₁_1, hu₂_1, hu₂_2, hu₁_2⟩ := doubleStar_verts hDS
  obtain ⟨hv₁u₁, hv₁u₂, hv₂u₁, hv₂u₂, _, hu_ne, _, hv₁_in, hv₂_in⟩ :=
    doubleStar_linkable_basics hDS hv
  have hsplit1 := pathEdges_split_of_mem_pathInt hS₁ hu₂_1 hu₁_1 hu_ne.symm hv₁_in
  have hsplit2 := pathEdges_split_of_mem_pathInt hS₂ hu₁_2 hu₂_2 hu_ne hv₂_in
  have hnot_21 := notMem_pathInt_endpoints hS₁ hu₂_1 hu₁_1 hu_ne.symm
  have hnot_12 := notMem_pathInt_endpoints hS₂ hu₁_2 hu₂_2 hu_ne
  set S₁' := cycleOfEdges (flipEdges S₁ S₂ u₁ u₂ v₁ v₂) hC₁
  set S₂' := cycleOfEdges (flipEdges S₂ S₁ u₂ u₁ v₂ v₁) hC₂
  have hmem_S₁'_2 : ∀ {a b : Circle}, (a, b) ∈ pathEdges S₂ v₂ u₂ → (a, b) ∈ S₁'.edges :=
    fun h ↦ (mem_flipEdges_iff (u₁ := u₁)).mpr (Or.inr (Or.inl h))
  have hmem_S₁'_1 : ∀ {a b : Circle}, (a, b) ∈ pathEdges S₁ u₂ v₁ → (a, b) ∈ S₁'.edges :=
    fun h ↦ (mem_flipEdges_iff (u₁ := u₁)).mpr (Or.inr (Or.inr h))
  have hmem_S₂'_1 : ∀ {a b : Circle}, (a, b) ∈ pathEdges S₁ v₁ u₁ → (a, b) ∈ S₂'.edges :=
    fun h ↦ (mem_flipEdges_iff (u₁ := u₂)).mpr (Or.inr (Or.inl h))
  have hmem_S₂'_2 : ∀ {a b : Circle}, (a, b) ∈ pathEdges S₂ u₁ v₂ → (a, b) ∈ S₂'.edges :=
    fun h ↦ (mem_flipEdges_iff (u₁ := u₂)).mpr (Or.inr (Or.inr h))
  have hmem_v12 : (v₁, v₂) ∈ S₁'.edges := (mem_flipEdges_iff (u₁ := u₁)).mpr (Or.inl rfl)
  have hmem_v21 : (v₂, v₁) ∈ S₂'.edges := (mem_flipEdges_iff (u₁ := u₂)).mpr (Or.inl rfl)
  intro w hw1 hw2
  by_cases hwv₁ : w = v₁
  · rw [hwv₁]
    have hp1 : S₁'.prev v₁ = S₁.prev v₁ :=
      (eq_prev_of_edge_mem (hmem_S₁'_1 (prev_end_mem_pathEdges hS₁ hu₂_1 hv.1 hv₁u₂.symm))).symm
    have hn1 : S₁'.next v₁ = v₂ := (eq_next_of_edge_mem hmem_v12).symm
    have hp2 : S₂'.prev v₁ = v₂ := (eq_prev_of_edge_mem hmem_v21).symm
    have hn2 : S₂'.next v₁ = S₁.next v₁ :=
      (eq_next_of_edge_mem (hmem_S₂'_1 (next_start_mem_pathEdges hS₁ hv.1 hu₁_1 hv₁u₁))).symm
    rw [hp1, hn1, hp2, hn2]
    exact not_areOverlapped_split hv.2.2.1
  by_cases hwv₂ : w = v₂
  · rw [hwv₂]
    have hp1 : S₁'.prev v₂ = v₁ := (eq_prev_of_edge_mem hmem_v12).symm
    have hn1 : S₁'.next v₂ = S₂.next v₂ :=
      (eq_next_of_edge_mem (hmem_S₁'_2 (next_start_mem_pathEdges hS₂ hv.2.1 hu₂_2 hv₂u₂))).symm
    have hp2 : S₂'.prev v₂ = S₂.prev v₂ :=
      (eq_prev_of_edge_mem (hmem_S₂'_2 (prev_end_mem_pathEdges hS₂ hu₁_2 hv.2.1 hv₂u₁.symm))).symm
    have hn2 : S₂'.next v₂ = v₁ := (eq_next_of_edge_mem hmem_v21).symm
    rw [hp1, hn1, hp2, hn2, areOverlapped_symm]
    exact not_areOverlapped_split hv.2.2.2
  have hwu₂ : w ≠ u₂ := by
    intro h
    rw [h] at hw2
    rcases (hV₂ u₂).mp hw2 with h' | h' | h' | h' | h'
    · exact hv₂u₂ h'.symm
    · exact hv₁u₂ h'.symm
    · exact hu_ne h'.symm
    · exact hnot_21.1 ((hsplit1.2.2.2 u₂).mpr (Or.inr (Or.inr h')))
    · exact hnot_12.2 ((hsplit2.2.2.2 u₂).mpr (Or.inr (Or.inl h')))
  have hwu₁ : w ≠ u₁ := by
    intro h
    rw [h] at hw1
    rcases (hV₁ u₁).mp hw1 with h' | h' | h' | h' | h'
    · exact hv₁u₁ h'.symm
    · exact hv₂u₁ h'.symm
    · exact hu_ne h'
    · exact hnot_12.1 ((hsplit2.2.2.2 u₁).mpr (Or.inr (Or.inr h')))
    · exact hnot_21.2 ((hsplit1.2.2.2 u₁).mpr (Or.inr (Or.inl h')))
  have hw1' : w ∈ pathInt S₂ v₂ u₂ ∨ w ∈ pathInt S₁ u₂ v₁ := by
    rcases (hV₁ w).mp hw1 with h | h | h | h | h
    · exact (hwv₁ h).elim
    · exact (hwv₂ h).elim
    · exact (hwu₂ h).elim
    · exact Or.inl h
    · exact Or.inr h
  have hw2' : w ∈ pathInt S₁ v₁ u₁ ∨ w ∈ pathInt S₂ u₁ v₂ := by
    rcases (hV₂ w).mp hw2 with h | h | h | h | h
    · exact (hwv₂ h).elim
    · exact (hwv₁ h).elim
    · exact (hwu₁ h).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases hw1' with hw1_2 | hw1_1 <;> rcases hw2' with hw2_1 | hw2_2
  · obtain ⟨hp1, hn1⟩ := pathEdges_mem_of_mem_pathInt hv.2.1 hw1_2
    obtain ⟨hp2, hn2⟩ := pathEdges_mem_of_mem_pathInt hv.1 hw2_1
    rw [(eq_prev_of_edge_mem (hmem_S₁'_2 hp1)).symm,
      (eq_next_of_edge_mem (hmem_S₁'_2 hn1)).symm,
      (eq_prev_of_edge_mem (hmem_S₂'_1 hp2)).symm,
      (eq_next_of_edge_mem (hmem_S₂'_1 hn2)).symm]
    exact (mutuallyIndependent_symm.mp hindep) w
      (pathInt_subset hv.2.1 hw1_2) (pathInt_subset hv.1 hw2_1)
  · exact (Finset.disjoint_left.mp
      (pathInt_disjoint_split hS₂ hu₁_2 hu₂_2 hu_ne hv₂_in) hw2_2 hw1_2).elim
  · exact (Finset.disjoint_left.mp
      (pathInt_disjoint_split hS₁ hu₂_1 hu₁_1 hu_ne.symm hv₁_in) hw1_1 hw2_1).elim
  · obtain ⟨hp1, hn1⟩ := pathEdges_mem_of_mem_pathInt hu₂_1 hw1_1
    obtain ⟨hp2, hn2⟩ := pathEdges_mem_of_mem_pathInt hu₁_2 hw2_2
    rw [(eq_prev_of_edge_mem (hmem_S₁'_1 hp1)).symm,
      (eq_next_of_edge_mem (hmem_S₁'_1 hn1)).symm,
      (eq_prev_of_edge_mem (hmem_S₂'_2 hp2)).symm,
      (eq_next_of_edge_mem (hmem_S₂'_2 hn2)).symm]
    exact hindep w (pathInt_subset hu₂_1 hw1_1) (pathInt_subset hu₁_2 hw2_2)

private lemma flipEdges_union_eq {S₁ S₂ : CyclicPolygon} {u₁ u₂ v₁ v₂ : Circle}
    (hDS : IsDoubleStar S₁ S₂ u₁ u₂) (hv : IsLinkableBetween S₁ S₂ v₁ v₂) :
    (by
      classical
      exact flipEdges S₁ S₂ u₁ u₂ v₁ v₂ ∪ flipEdges S₂ S₁ u₂ u₁ v₂ v₁ =
        ((S₁.edges ∪ S₂.edges) \ {(u₁, u₂), (u₂, u₁)}) ∪ {(v₁, v₂), (v₂, v₁)}) := by
  classical
  have ⟨hS₁, hS₂, _, h12, h21⟩ := isDoubleStar_iff.mp hDS
  obtain ⟨hu₁_1, hu₂_1, hu₂_2, hu₁_2⟩ := doubleStar_verts hDS
  obtain ⟨_, _, _, _, _, hu_ne, _, hv₁_in, hv₂_in⟩ := doubleStar_linkable_basics hDS hv
  have hsplit1 := pathEdges_split_of_mem_pathInt hS₁ hu₂_1 hu₁_1 hu_ne.symm hv₁_in
  have hsplit2 := pathEdges_split_of_mem_pathInt hS₂ hu₁_2 hu₂_2 hu_ne hv₂_in
  have hsing1 := pathEdges_eq_singleton_of_edge hS₁ h12
  have hsing2 := pathEdges_eq_singleton_of_edge hS₂ h21
  have hdisj1 := pathEdges_disjoint_symm hS₁ hu₁_1 hu₂_1 hu_ne
  have hdisj2 := pathEdges_disjoint_symm hS₂ hu₂_2 hu₁_2 hu_ne.symm
  have hnot_u21_S1 : (u₂, u₁) ∉ S₁.edges := rev_edge_notMem_edges h12
  have hnot_u12_S2 : (u₁, u₂) ∉ S₂.edges := rev_edge_notMem_edges h21
  ext e
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
    mem_flipEdges_iff, not_or]
  have hE1 : e ∈ S₁.edges ↔
      e = (u₁, u₂) ∨ e ∈ pathEdges S₁ u₂ v₁ ∨ e ∈ pathEdges S₁ v₁ u₁ := by
    rw [← mem_pathEdges_or_symm hS₁ hu₁_1 hu₂_1 hu_ne, hsing1, Finset.mem_singleton,
      hsplit1.2.1 e]
  have hE2 : e ∈ S₂.edges ↔
      e = (u₂, u₁) ∨ e ∈ pathEdges S₂ u₁ v₂ ∨ e ∈ pathEdges S₂ v₂ u₂ := by
    rw [← mem_pathEdges_or_symm hS₂ hu₂_2 hu₁_2 hu_ne.symm, hsing2, Finset.mem_singleton,
      hsplit2.2.1 e]
  have hne1_p : ∀ h : e ∈ pathEdges S₁ u₂ v₁ ∨ e ∈ pathEdges S₁ v₁ u₁,
      e ≠ (u₁, u₂) ∧ e ≠ (u₂, u₁) := by
    intro h
    have h21_e : e ∈ pathEdges S₁ u₂ u₁ := (hsplit1.2.1 e).mpr h
    refine ⟨fun heq ↦ Finset.disjoint_left.mp hdisj1
      (by rw [hsing1, heq]; exact Finset.mem_singleton_self _) h21_e,
      fun heq ↦ hnot_u21_S1 (heq ▸ pathEdges_subset hu₂_1 h21_e)⟩
  have hne2_p : ∀ h : e ∈ pathEdges S₂ u₁ v₂ ∨ e ∈ pathEdges S₂ v₂ u₂,
      e ≠ (u₁, u₂) ∧ e ≠ (u₂, u₁) := by
    intro h
    have h12_e : e ∈ pathEdges S₂ u₁ u₂ := (hsplit2.2.1 e).mpr h
    refine ⟨fun heq ↦ hnot_u12_S2 (heq ▸ pathEdges_subset hu₁_2 h12_e),
      fun heq ↦ Finset.disjoint_left.mp hdisj2
        (by rw [hsing2, heq]; exact Finset.mem_singleton_self _) h12_e⟩
  constructor
  · rintro ((rfl | h2 | h1) | (rfl | h1 | h2))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨Or.inr (hE2.mpr (Or.inr (Or.inr h2))), hne2_p (Or.inr h2)⟩
    · exact Or.inl ⟨Or.inl (hE1.mpr (Or.inr (Or.inl h1))), hne1_p (Or.inl h1)⟩
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ⟨Or.inl (hE1.mpr (Or.inr (Or.inr h1))), hne1_p (Or.inr h1)⟩
    · exact Or.inl ⟨Or.inr (hE2.mpr (Or.inr (Or.inl h2))), hne2_p (Or.inl h2)⟩
  · rintro (⟨h1 | h2, hne1, hne2⟩ | rfl | rfl)
    · rcases hE1.mp h1 with rfl | h1a | h1b
      · exact (hne1 rfl).elim
      · exact Or.inl (Or.inr (Or.inr h1a))
      · exact Or.inr (Or.inr (Or.inl h1b))
    · rcases hE2.mp h2 with rfl | h2a | h2b
      · exact (hne2 rfl).elim
      · exact Or.inr (Or.inr (Or.inr h2a))
      · exact Or.inl (Or.inr (Or.inl h2b))
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)

/-- Explicit form of Lemma `la_diagonal_flip`: flipping the common diagonal `(u₁, u₂)` of a double
star `(S₁, S₂)` along a linkable pair `(v₁, v₂)` produces a double star `(S₁', S₂')` with shared
diagonal `(v₁, v₂)` and explicit edge sets `flipEdges S₁ S₂ u₁ u₂ v₁ v₂` and
`flipEdges S₂ S₁ u₂ u₁ v₂ v₁`. -/
theorem la_diagonal_flip_explicit {S₁ S₂ : CyclicPolygon} {u₁ u₂ v₁ v₂ : Circle}
    (hDS : IsDoubleStar S₁ S₂ u₁ u₂) (hv : IsLinkableBetween S₁ S₂ v₁ v₂) :
    ∃ S₁' S₂' : CyclicPolygon, IsDoubleStar S₁' S₂' v₁ v₂ ∧
      S₁'.edges = flipEdges S₁ S₂ u₁ u₂ v₁ v₂ ∧
      S₂'.edges = flipEdges S₂ S₁ u₂ u₁ v₂ v₁ ∧
      (by classical exact S₁'.vertices ∪ S₂'.vertices = S₁.vertices ∪ S₂.vertices) ∧
      (by
        classical
        exact S₁'.edges ∪ S₂'.edges =
          ((S₁.edges ∪ S₂.edges) \ {(u₁, u₂), (u₂, u₁)}) ∪ {(v₁, v₂), (v₂, v₁)}) := by
  classical
  have ⟨hS₁, hS₂, _, h12, h21⟩ := isDoubleStar_iff.mp hDS
  obtain ⟨hu₁_1, hu₂_1, hu₂_2, hu₁_2⟩ := doubleStar_verts hDS
  obtain ⟨_, _, _, _, _, hu_ne, _, hv₁_in, hv₂_in⟩ := doubleStar_linkable_basics hDS hv
  have hsplit1 := pathEdges_split_of_mem_pathInt hS₁ hu₂_1 hu₁_1 hu_ne.symm hv₁_in
  have hsplit2 := pathEdges_split_of_mem_pathInt hS₂ hu₁_2 hu₂_2 hu_ne hv₂_in
  obtain ⟨hC₁, hstar₁, hV₁, _⟩ := flipEdges_spec hDS hv
  obtain ⟨hC₂, hstar₂, hV₂, _⟩ := flipEdges_spec hDS.symm hv.symm
  set S₁' := cycleOfEdges (flipEdges S₁ S₂ u₁ u₂ v₁ v₂) hC₁
  set S₂' := cycleOfEdges (flipEdges S₂ S₁ u₂ u₁ v₂ v₁) hC₂
  have hDS' : IsDoubleStar S₁' S₂' v₁ v₂ := isDoubleStar_iff.mpr
    ⟨hstar₁, hstar₂, flip_mutuallyIndependent hDS hv hV₁ hV₂,
      (mem_flipEdges_iff (u₁ := u₁)).mpr (Or.inl rfl),
      (mem_flipEdges_iff (u₁ := u₂)).mpr (Or.inl rfl)⟩
  have hverts : S₁'.vertices ∪ S₂'.vertices = S₁.vertices ∪ S₂.vertices := by
    have hlen1 := pathLen_eq_one_of_edge hS₁ h12
    have hlen2 := pathLen_eq_one_of_edge hS₂ h21
    ext x
    rw [Finset.mem_union, Finset.mem_union, hV₁ x, hV₂ x]
    have hx1 : x ∈ S₁.vertices ↔
        x = u₁ ∨ x = u₂ ∨ x = v₁ ∨ x ∈ pathInt S₁ u₂ v₁ ∨ x ∈ pathInt S₁ v₁ u₁ := by
      rw [← mem_pathInt_or_symm hS₁ hu₁_1 hu₂_1 hu_ne, hsplit1.2.2.2 x]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · obtain ⟨i, hi0, hil, _⟩ := mem_pathInt_iff.mp h; omega
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
    have hx2 : x ∈ S₂.vertices ↔
        x = u₂ ∨ x = u₁ ∨ x = v₂ ∨ x ∈ pathInt S₂ u₁ v₂ ∨ x ∈ pathInt S₂ v₂ u₂ := by
      rw [← mem_pathInt_or_symm hS₂ hu₂_2 hu₁_2 hu_ne.symm, hsplit2.2.2.2 x]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · obtain ⟨i, hi0, hil, _⟩ := mem_pathInt_iff.mp h; omega
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
    rw [hx1, hx2]
    constructor
    · rintro ((rfl | rfl | rfl | h | h) | (rfl | rfl | rfl | h | h))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · rintro ((rfl | rfl | rfl | h | h) | (rfl | rfl | rfl | h | h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  exact ⟨S₁', S₂', hDS', rfl, rfl, hverts, flipEdges_union_eq hDS hv⟩

/-- **Lemma (`la_diagonal_flip`)**: Given a double star `(S₁, S₂)` with common diagonal `(u₁, u₂)`
and a linkable pair `(v₁, v₂)` of `S₁` and `S₂`, there exists a double star `(S₁', S₂')` with
common diagonal `(v₁, v₂)` such that `S₁'.vertices ∪ S₂'.vertices = S₁.vertices ∪ S₂.vertices` and
`S₁'.edges ∪ S₂'.edges = ((S₁.edges ∪ S₂.edges) \ {(u₁, u₂), (u₂, u₁)}) ∪ {(v₁, v₂), (v₂, v₁)}`. -/
theorem la_diagonal_flip {S₁ S₂ : CyclicPolygon} {u₁ u₂ v₁ v₂ : Circle}
    (hDS : IsDoubleStar S₁ S₂ u₁ u₂) (hv : IsLinkableBetween S₁ S₂ v₁ v₂) :
    ∃ S₁' S₂' : CyclicPolygon, IsDoubleStar S₁' S₂' v₁ v₂ ∧
      (by classical exact S₁'.vertices ∪ S₂'.vertices = S₁.vertices ∪ S₂.vertices) ∧
      (by
        classical
        exact S₁'.edges ∪ S₂'.edges =
          ((S₁.edges ∪ S₂.edges) \ {(u₁, u₂), (u₂, u₁)}) ∪ {(v₁, v₂), (v₂, v₁)}) := by
  obtain ⟨S₁', S₂', hDS', _, _, hV, hE⟩ := la_diagonal_flip_explicit hDS hv
  exact ⟨S₁', S₂', hDS', hV, hE⟩

/-- Lifting `la_diagonal_flip` to star decompositions: replacing a diagonal `s(u₁, u₂) ∈ D` shared
by stars `S₁, S₂ ∈ P.starDecompStars D` with a linkable pair `s(v₁, v₂)` between `S₁` and `S₂`
produces a star decomposition `flipDiags D s(u₁, u₂) s(v₁, v₂)` obtained by a diagonal flip from
`D`, replacing `S₁, S₂` by the flipped stars `S₁', S₂'`. -/
theorem IsStarDecomp.diagonalFlip {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S₁ S₂ : CyclicPolygon}
    (hS₁_mem : S₁ ∈ P.starDecompStars D) (hS₂_mem : S₂ ∈ P.starDecompStars D)
    {u₁ u₂ v₁ v₂ : Circle} (h12 : (u₁, u₂) ∈ S₁.edges) (h21 : (u₂, u₁) ∈ S₂.edges)
    (he : s(u₁, u₂) ∈ D) (hv : IsLinkableBetween S₁ S₂ v₁ v₂) :
    P.IsStarDecomp (flipDiags D s(u₁, u₂) s(v₁, v₂)) ∧
      s(v₁, v₂) ∈ P.linkablePairs ∧ s(v₁, v₂) ∉ D ∧
      P.IsDiagFlip D (flipDiags D s(u₁, u₂) s(v₁, v₂)) ∧
      ∃ S₁' S₂' : CyclicPolygon,
        S₁'.edges = flipEdges S₁ S₂ u₁ u₂ v₁ v₂ ∧
        S₂'.edges = flipEdges S₂ S₁ u₂ u₁ v₂ v₁ ∧
        (by
          classical
          exact P.starDecompStars (flipDiags D s(u₁, u₂) s(v₁, v₂)) =
            insert S₁' (insert S₂' (((P.starDecompStars D).erase S₁).erase S₂))) := by
  classical
  have hS₁ : S₁.IsStar := hD.star_of_mem hS₁_mem
  have hS₂ : S₂.IsStar := hD.star_of_mem hS₂_mem
  have hne : S₁ ≠ S₂ := fun h ↦ rev_edge_notMem_edges h12 (h ▸ h21)
  have hindep : MutuallyIndependent S₁ S₂ :=
    hD.areIndependent.mutuallyIndependent hS₁_mem hS₂_mem hne
  have hDS : IsDoubleStar S₁ S₂ u₁ u₂ := isDoubleStar_iff.mpr ⟨hS₁, hS₂, hindep, h12, h21⟩
  obtain ⟨hv_link, hv_notD⟩ := isLinkableBetween_mem_sdiff hD hS₁_mem hS₂_mem hv
  obtain ⟨_, _, _, _, hv_ne, _, _, _, _⟩ := doubleStar_linkable_basics hDS hv
  set D' : Finset (Sym2 Circle) := flipDiags D s(u₁, u₂) s(v₁, v₂)
  have hD'_sub : D' ⊆ P.linkablePairs := by
    intro d hd
    rcases mem_flipDiags_iff.mp hd with rfl | ⟨hdD, _⟩
    · exact hv_link
    · exact hD.1 hdD
  obtain ⟨hC₁, hstar₁, hV₁, harc₁⟩ := flipEdges_spec hDS hv
  obtain ⟨hC₂, hstar₂, hV₂, harc₂⟩ := flipEdges_spec hDS.symm hv.symm
  set S₁' := cycleOfEdges (flipEdges S₁ S₂ u₁ u₂ v₁ v₂) hC₁
  set S₂' := cycleOfEdges (flipEdges S₂ S₁ u₂ u₁ v₂ v₁) hC₂
  set R := ((P.starDecompStars D).erase S₁).erase S₂
  set F' := insert S₁' (insert S₂' R)
  have hS12_edges : S₁'.edges ∪ S₂'.edges =
      ((S₁.edges ∪ S₂.edges) \ {(u₁, u₂), (u₂, u₁)}) ∪ {(v₁, v₂), (v₂, v₁)} :=
    flipEdges_union_eq hDS hv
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
  have hnot_P_12 : (u₁, u₂) ∉ P.edges := by
    intro hmem
    have hdiag := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD.1 he))
    exact hdiag.2.2.1.ne_one_two (eq_next_of_edge_mem hmem).symm
  have hnot_P_21 : (u₂, u₁) ∉ P.edges := by
    intro hmem
    have hdiag := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD.1 he))
    exact hdiag.2.2.2.ne_one_two (eq_next_of_edge_mem hmem).symm
  have hnot_R_12 : (u₁, u₂) ∉ familyEdges R := by
    intro hmem
    obtain ⟨T, hTR, heT⟩ := mem_familyEdges_iff.mp hmem
    have hTS₁ : T ≠ S₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hTR).2).1
    have hT_mem : T ∈ P.starDecompStars D :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hTR).2).2
    exact Finset.disjoint_left.mp (hD.pairwiseDisjoint_edges hT_mem hS₁_mem hTS₁) heT h12
  have hnot_R_21 : (u₂, u₁) ∉ familyEdges R := by
    intro hmem
    obtain ⟨T, hTR, heT⟩ := mem_familyEdges_iff.mp hmem
    have hTS₂ : T ≠ S₂ := (Finset.mem_erase.mp hTR).1
    have hT_mem : T ∈ P.starDecompStars D :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hTR).2).2
    exact Finset.disjoint_left.mp (hD.pairwiseDisjoint_edges hT_mem hS₂_mem hTS₂) heT h21
  have hfam_F' : familyEdges F' = P.allEdges D' := by
    ext e
    have hm_all : e ∈ P.allEdges D ↔ e ∈ familyEdges R ∨ e ∈ S₁.edges ∨ e ∈ S₂.edges := by
      rw [← hfam_R, Finset.mem_union, Finset.mem_union]
    have hm_F' : e ∈ familyEdges F' ↔
        (e ∈ S₁'.edges ∨ e ∈ S₂'.edges) ∨ e ∈ familyEdges R := by
      simp only [F', mem_familyEdges_iff, Finset.mem_insert]
      constructor
      · rintro ⟨T, rfl | rfl | hTR, heT⟩
        · exact Or.inl (Or.inl heT)
        · exact Or.inl (Or.inr heT)
        · exact Or.inr ⟨T, hTR, heT⟩
      · rintro ((he1 | he2) | ⟨T, hTR, heT⟩)
        · exact ⟨S₁', Or.inl rfl, he1⟩
        · exact ⟨S₂', Or.inr (Or.inl rfl), he2⟩
        · exact ⟨T, Or.inr (Or.inr hTR), heT⟩
    have hm_S12 : e ∈ S₁'.edges ∨ e ∈ S₂'.edges ↔
        ((e ∈ S₁.edges ∨ e ∈ S₂.edges) ∧ e ≠ (u₁, u₂) ∧ e ≠ (u₂, u₁)) ∨
          e = (v₁, v₂) ∨ e = (v₂, v₁) := by
      rw [← Finset.mem_union, hS12_edges]
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        not_or]
    have hm_dir : e ∈ directedDiags D' ↔
        (e = (v₁, v₂) ∨ e = (v₂, v₁)) ∨
          (e ∈ directedDiags D ∧ e ≠ (u₁, u₂) ∧ e ≠ (u₂, u₁)) := by
      rw [mem_directedDiags_iff, mem_directedDiags_iff]
      simp only [D', mem_flipDiags_iff]
      constructor
      · rintro ⟨(hv_eq | ⟨hD_e, hu_ne'⟩), hne_e⟩
        · rcases Sym2.eq_iff.mp hv_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (Or.inl (Prod.ext h1 h2))
          · exact Or.inl (Or.inr (Prod.ext h1 h2))
        · exact Or.inr ⟨⟨hD_e, hne_e⟩,
            fun h ↦ hu_ne' (Sym2.eq_iff.mpr (Or.inl (Prod.ext_iff.mp h))),
            fun h ↦ hu_ne' (Sym2.eq_iff.mpr (Or.inr (Prod.ext_iff.mp h)))⟩
      · rintro ((rfl | rfl) | ⟨⟨hD_e, hne_e⟩, hne1, hne2⟩)
        · exact ⟨Or.inl rfl, hv_ne⟩
        · exact ⟨Or.inl (Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)), hv_ne.symm⟩
        · refine ⟨Or.inr ⟨hD_e, ?_⟩, hne_e⟩
          intro h
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hne1 (Prod.ext h1 h2)
          · exact hne2 (Prod.ext h1 h2)
    have hm_all' : e ∈ P.allEdges D ↔ e ∈ P.edges ∨ e ∈ directedDiags D := mem_allEdges_iff
    have he_ne_R : e ∈ familyEdges R → e ≠ (u₁, u₂) ∧ e ≠ (u₂, u₁) :=
      fun h ↦ ⟨fun heq ↦ hnot_R_12 (heq ▸ h), fun heq ↦ hnot_R_21 (heq ▸ h)⟩
    have he_ne_P : e ∈ P.edges → e ≠ (u₁, u₂) ∧ e ≠ (u₂, u₁) :=
      fun h ↦ ⟨fun heq ↦ hnot_P_12 (heq ▸ h), fun heq ↦ hnot_P_21 (heq ▸ h)⟩
    have hm_lhs : ((e ∈ S₁'.edges ∨ e ∈ S₂'.edges) ∨ e ∈ familyEdges R) ↔
        ((e ∈ familyEdges R ∨ e ∈ S₁.edges ∨ e ∈ S₂.edges) ∧ e ≠ (u₁, u₂) ∧ e ≠ (u₂, u₁)) ∨
          e = (v₁, v₂) ∨ e = (v₂, v₁) := by
      rw [hm_S12]
      constructor
      · rintro ((⟨h12_e, hne'⟩ | hv_e) | hR)
        · exact Or.inl ⟨Or.inr h12_e, hne'⟩
        · exact Or.inr hv_e
        · exact Or.inl ⟨Or.inl hR, he_ne_R hR⟩
      · rintro (⟨hR | h12_e, hne'⟩ | hv_e)
        · exact Or.inr hR
        · exact Or.inl (Or.inl ⟨h12_e, hne'⟩)
        · exact Or.inl (Or.inr hv_e)
    have hm_rhs : (e ∈ P.edges ∨ (e = (v₁, v₂) ∨ e = (v₂, v₁)) ∨
          (e ∈ directedDiags D ∧ e ≠ (u₁, u₂) ∧ e ≠ (u₂, u₁))) ↔
        ((e ∈ P.edges ∨ e ∈ directedDiags D) ∧ e ≠ (u₁, u₂) ∧ e ≠ (u₂, u₁)) ∨
          e = (v₁, v₂) ∨ e = (v₂, v₁) := by
      constructor
      · rintro (hP | hv_e | ⟨hD_e, hne'⟩)
        · exact Or.inl ⟨Or.inl hP, he_ne_P hP⟩
        · exact Or.inr hv_e
        · exact Or.inl ⟨Or.inr hD_e, hne'⟩
      · rintro (⟨hP | hD_e, hne'⟩ | hv_e)
        · exact Or.inl hP
        · exact Or.inr (Or.inr ⟨hD_e, hne'⟩)
        · exact Or.inr (Or.inl hv_e)
    rw [hm_F', mem_allEdges_iff, hm_dir, hm_lhs, hm_rhs, ← hm_all, ← hm_all']
  have h12_indep : MutuallyIndependent S₁' S₂' :=
    flip_mutuallyIndependent hDS hv hV₁ hV₂
  have h1_indep_R : ∀ T ∈ R, MutuallyIndependent S₁' T := by
    intro T hT w hw1 hwT ⟨_, t, ht1, htT⟩
    have hTS₁ : T ≠ S₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).1
    have hTS₂ : T ≠ S₂ := (Finset.mem_erase.mp hT).1
    have hT_mem : T ∈ P.starDecompStars D :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).2
    rcases harc₁ w hw1 t ht1 with ⟨hwS₁, hs⟩ | ⟨hwS₂, hs⟩
    · exact hD.areIndependent S₁ hS₁_mem T hT_mem hTS₁.symm w hwS₁ hwT ⟨rfl, t, hs, htT⟩
    · exact hD.areIndependent S₂ hS₂_mem T hT_mem hTS₂.symm w hwS₂ hwT ⟨rfl, t, hs, htT⟩
  have h2_indep_R : ∀ T ∈ R, MutuallyIndependent S₂' T := by
    intro T hT w hw2 hwT ⟨_, t, ht2, htT⟩
    have hTS₁ : T ≠ S₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).1
    have hTS₂ : T ≠ S₂ := (Finset.mem_erase.mp hT).1
    have hT_mem : T ∈ P.starDecompStars D :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).2
    rcases harc₂ w hw2 t ht2 with ⟨hwS₂, hs⟩ | ⟨hwS₁, hs⟩
    · exact hD.areIndependent S₂ hS₂_mem T hT_mem hTS₂.symm w hwS₂ hwT ⟨rfl, t, hs, htT⟩
    · exact hD.areIndependent S₁ hS₁_mem T hT_mem hTS₁.symm w hwS₁ hwT ⟨rfl, t, hs, htT⟩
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
  have hD'_decomp : P.IsStarDecomp D' :=
    isStarDecomp_iff_exists_independent_partition.mpr ⟨hD'_sub, F', hF'_star, hfam_F', hF'_indep⟩
  have hstars_eq : P.starDecompStars D' = F' :=
    starDecompStars_eq_of_partition hD'_sub hF'_star hfam_F' hF'_indep
  exact ⟨hD'_decomp, hv_link, hv_notD,
    ⟨hD, hD'_decomp, s(u₁, u₂), he, s(v₁, v₂), hv_notD, rfl⟩,
    ⟨S₁', S₂', rfl, rfl, hstars_eq⟩⟩

end DiagonalFlipSection

end CyclicPolygon

end Papers.arxiv_2601_14585
