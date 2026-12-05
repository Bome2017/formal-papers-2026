module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Fabien Feschet,
   Yan Gerard, "Shadoks Approach to Parallel Reconfiguration of Triangulations",
   arXiv:2603.21293, https://arxiv.org/abs/2603.21293. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21293.CrossingBound
public import Papers.arxiv_2603_21293.CrossingString

/-!
# Crossing-String Geometry Foundations

This module defines the geometric crossing string `PlanarTriangulation.crossingString`
(`main.tex:278`) and proves the triangle-persistence, sleeve-coverage, anchor-splitting, and local
lemmas used in `CrossingBridge.lean` to show `minRewriteLen (T₀.crossingString a b) ≤
edgeInsertionDist T₀ s(a, b)` (`main.tex:307`).

## Main definitions

* `Papers.arxiv_2603_21293.crossingPairSym`: classifies the interior triangle shared by two
  consecutive crossed edges along `a b` as `.up` (`▼`, uncrossed edge on the `+` side) or `.down`
  (`.down`, `▲`, uncrossed edge on the `-` side).
* `Papers.arxiv_2603_21293.PlanarTriangulation.crossingString`: the geometric crossing string
  `s(ab, T)` (`main.tex:278`).

## Main results

* `Papers.arxiv_2603_21293.PlanarTriangulation.mem_tris_of_edges_subset`: a triangle of `T` whose
  three edges lie in `T'` belongs to `T'.tris`.
* `Papers.arxiv_2603_21293.PlanarTriangulation.crossingString_wellFormed`,
  `Papers.arxiv_2603_21293.PlanarTriangulation.crossingString_eq_nil_iff`, and
  `Papers.arxiv_2603_21293.PlanarTriangulation.crossingString_length`.
-/

public section

namespace Papers.arxiv_2603_21293

open EuclideanGeometry Set

/-! ### Triangle Persistence, Quad Extraction, and Edge Classification -/

/-- Any edge of a 3-vertex triangle `{p, q, r}` is one of `s(p, q)`, `s(q, r)`, or `s(r, p)`. -/
theorem triEdges_triple_mem {p q r : EuclideanSpace ℝ (Fin 2)}
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ triEdges ({p, q, r} : Finset _)) :
    e = s(p, q) ∨ e = s(q, r) ∨ e = s(r, p) := by
  rcases e with ⟨x, y⟩
  obtain ⟨hx, hy, hxy⟩ := mk_mem_triEdges_iff.mp he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact Or.inl rfl
  · exact Or.inr (Or.inr Sym2.eq_swap)
  · exact Or.inl Sym2.eq_swap
  · exact absurd rfl hxy
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl Sym2.eq_swap)
  · exact absurd rfl hxy

/-- If a triangle `{a, b, c} ∈ T.tris` has all three of its edges in another triangulation `T'` of
the same point set `S` in affine general position, then `{a, b, c} ∈ T'.tris`. -/
theorem PlanarTriangulation.mem_tris_of_edges_subset {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} {a b c : EuclideanSpace ℝ (Fin 2)}
    (ht : ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (hab : s(a, b) ∈ T'.edges) (hbc : s(b, c) ∈ T'.edges) (hca : s(c, a) ∈ T'.edges) :
    ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T'.tris := by
  have haS : a ∈ S := T.subset_pts _ ht (by simp)
  have hcS : c ∈ S := T.subset_pts _ ht (by simp)
  have hΔ : orient a b c ≠ 0 := T.orient_ne_zero_of_mem_tris ht
  obtain ⟨w, hw_tri, hw_side⟩ := T'.exists_tri_on_side hab (subset_convexHull ℝ _ hcS) hΔ
  by_cases hwc : w = c
  · rwa [hwc] at hw_tri
  · exfalso
    have hwS : w ∈ S := T'.subset_pts _ hw_tri (by simp)
    have hwa : w ≠ a := by rintro rfl; simp at hw_side
    have hwb : w ≠ b := by rintro rfl; simp at hw_side
    have hca_ne : c ≠ a := by rintro rfl; simp at hΔ
    have hcb_ne : c ≠ b := by rintro rfl; simp at hΔ
    have haw : s(a, w) ∈ T'.edges :=
      T'.mk_mem_edges_iff.mpr ⟨hwa.symm, _, hw_tri, by simp, by simp⟩
    have hbw : s(b, w) ∈ T'.edges :=
      T'.mk_mem_edges_iff.mpr ⟨hwb.symm, _, hw_tri, by simp, by simp⟩
    have hc_not : c ∉ convexHull ℝ ({a, b, w} : Set _) := fun hm ↦ by
      have := T'.empty_tri _ hw_tri c hcS (by simpa using hm)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact hca_ne rfl
      · exact hcb_ne rfl
      · exact hwc rfl
    have hw_not : w ∉ convexHull ℝ ({a, b, c} : Set _) := fun hm ↦ by
      have := T.empty_tri _ ht w hwS (by simpa using hm)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact hwa rfl
      · exact hwb rfl
      · exact hwc rfl
    exact hwc (T'.eq_of_same_side_empty_noncrossing hgp haS hcS hwS
      (Sym2.eq_swap ▸ hca) hbc haw hbw hw_side hc_not hw_not)

/-- Enhanced `quad_of_removed`: both flipped triangles `{x, y, u}` and `{x, y, v}` lie in
`T'.tris`. -/
theorem IsParallelFlip.quad_flipped_tris {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} (hpf : IsParallelFlip T T')
    {u v : EuclideanSpace ℝ (Fin 2)} (he : s(u, v) ∈ T.edges) (hnot : s(u, v) ∉ T'.edges) :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      ({u, v, x} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris ∧
      ({u, v, y} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris ∧
      0 < orient u v x ∧ orient u v y < 0 ∧
      SegmentsCross u v x y ∧
      s(x, y) ∈ T'.edges ∧ s(x, y) ∉ T.edges ∧
      ({x, y, u} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T'.tris ∧
      ({x, y, v} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T'.tris := by
  obtain ⟨x, y, h1, h2, hxpos, hyneg, hcr, hxy_in, hxy_not, hux, hvx, huy, hvy⟩ :=
    hpf.quad_of_removed hgp he hnot
  obtain ⟨u', v', ht1', ht2', _, _, hcr', htu', htv'⟩ :=
    hpf.exists_removed_of_added hgp hxy_in hxy_not
  have hxy_ne : x ≠ y := (T'.endpoints_of_mem_edges hxy_in).2.2
  have hu'v'_eq : s(u', v') = s(u, v) := by
    have hside : orient x y u' * orient x y v' < 0 :=
      ((segmentsCross_iff_orient hgp (T.subset_pts _ ht1' (by simp))
        (T.subset_pts _ ht1' (by simp)) (T'.subset_pts _ htu' (by simp))
        (T'.subset_pts _ htu' (by simp))
        (by rintro rfl; have := T.orient_ne_zero_of_mem_tris ht1'; simp at this)
        hxy_ne).mp hcr').2
    have hux_in : s(x, u') ∈ T.edges :=
      T.mk_mem_edges_iff.mpr ⟨by rintro rfl; simp at hside, _, ht1', by simp, by simp⟩
    have huy_in : s(y, u') ∈ T.edges :=
      T.mk_mem_edges_iff.mpr ⟨by rintro rfl; simp at hside, _, ht2', by simp, by simp⟩
    have hvx_in : s(x, v') ∈ T.edges :=
      T.mk_mem_edges_iff.mpr ⟨by rintro rfl; simp at hside, _, ht1', by simp, by simp⟩
    have hvy_in : s(y, v') ∈ T.edges :=
      T.mk_mem_edges_iff.mpr ⟨by rintro rfl; simp at hside, _, ht2', by simp, by simp⟩
    exact (eq_other_diag_of_cross_and_boundary_in_edges hgp htu' htv' hside
      hux_in huy_in hvx_in hvy_in he hcr.symm).symm
  have htris' : ({x, y, u} : Finset _) ∈ T'.tris ∧ ({x, y, v} : Finset _) ∈ T'.tris := by
    rcases Sym2.eq_iff.mp hu'v'_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨htu', htv'⟩
    · exact ⟨htv', htu'⟩
  exact ⟨x, y, h1, h2, hxpos, hyneg, hcr, hxy_in, hxy_not, htris'.1, htris'.2⟩

private lemma third_vertex_eq_of_finset_eq {p q r s : EuclideanSpace ℝ (Fin 2)}
    (heq : ({p, q, r} : Finset _) = {p, q, s}) (hrp : r ≠ p) (hrq : r ≠ q) : r = s := by
  have hr : r ∈ ({p, q, s} : Finset _) := heq ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h | h | h
  · exact absurd h hrp
  · exact absurd h hrq
  · exact h

/-- Given a triangle `{p, q, r} ∈ T.tris` whose edge `s(p, q)` is removed in `IsParallelFlip T T'`,
extract the opposite triangle `{p, q, z} ∈ T.tris` and the flipped triangles `{r, z, p}` and
`{r, z, q}` in `T'.tris`. -/
theorem IsParallelFlip.other_tri_of_removed {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} (hpf : IsParallelFlip T T')
    {p q r : EuclideanSpace ℝ (Fin 2)} (ht : ({p, q, r} : Finset _) ∈ T.tris)
    (hnot : s(p, q) ∉ T'.edges) :
    ∃ z : EuclideanSpace ℝ (Fin 2),
      ({p, q, z} : Finset _) ∈ T.tris ∧ SegmentsCross p q r z ∧ s(r, z) ∈ T'.edges ∧
      ({r, z, p} : Finset _) ∈ T'.tris ∧ ({r, z, q} : Finset _) ∈ T'.tris := by
  have hΔ : orient p q r ≠ 0 := T.orient_ne_zero_of_mem_tris ht
  have hpq : p ≠ q := by rintro rfl; simp at hΔ
  have hrp : r ≠ p := by rintro rfl; simp at hΔ
  have hrq : r ≠ q := by rintro rfl; simp at hΔ
  have hpq_in : s(p, q) ∈ T.edges := T.mk_mem_edges_iff.mpr ⟨hpq, _, ht, by simp, by simp⟩
  obtain ⟨x, y, hx_tri, hy_tri, hx_or, hy_or, hsc, hxy_in, _, htx, hty⟩ :=
    hpf.quad_flipped_tris hgp hpq_in hnot
  rcases T.eq_of_mem_tris_containing_edge hx_tri hy_tri (mul_neg_of_pos_of_neg hx_or hy_or)
      ht (by simp) (by simp) with h | h
  · have hrx := third_vertex_eq_of_finset_eq h hrp hrq
    subst hrx
    exact ⟨y, hy_tri, hsc, hxy_in, htx, hty⟩
  · have hry := third_vertex_eq_of_finset_eq h hrp hrq
    subst hry
    exact ⟨x, hx_tri, hsc.swap_right, Sym2.eq_swap ▸ hxy_in,
      by convert htx using 1; ext v; simp [or_comm, or_left_comm],
      by convert hty using 1; ext v; simp [or_comm, or_left_comm]⟩

/-- Given two distinct triangles `{u, v, w₁}` and `{u, v, w₂}` in `T.tris` sharing a removed edge
`s(u, v) ∉ T'.edges`, extract the flipped diagonal `s(w₁, w₂) ∈ T'.edges` and both flipped
triangles `{w₁, w₂, u}` and `{w₁, w₂, v}` in `T'.tris`. -/
theorem IsParallelFlip.quad_of_two_tris_removed {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} (hpf : IsParallelFlip T T')
    {u v w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (ht1 : ({u, v, w₁} : Finset _) ∈ T.tris) (ht2 : ({u, v, w₂} : Finset _) ∈ T.tris)
    (hw12 : w₁ ≠ w₂) (hnot : s(u, v) ∉ T'.edges) :
    SegmentsCross u v w₁ w₂ ∧ s(w₁, w₂) ∈ T'.edges ∧
      ({w₁, w₂, u} : Finset _) ∈ T'.tris ∧ ({w₁, w₂, v} : Finset _) ∈ T'.tris := by
  have hΔ1 : orient u v w₁ ≠ 0 := T.orient_ne_zero_of_mem_tris ht1
  have hΔ2 : orient u v w₂ ≠ 0 := T.orient_ne_zero_of_mem_tris ht2
  have huv : u ≠ v := by rintro rfl; simp at hΔ1
  have hw1u : w₁ ≠ u := by rintro rfl; simp at hΔ1
  have hw1v : w₁ ≠ v := by rintro rfl; simp at hΔ1
  have hw2u : w₂ ≠ u := by rintro rfl; simp at hΔ2
  have hw2v : w₂ ≠ v := by rintro rfl; simp at hΔ2
  have huv_in : s(u, v) ∈ T.edges := T.mk_mem_edges_iff.mpr ⟨huv, _, ht1, by simp, by simp⟩
  obtain ⟨x, y, hx_tri, hy_tri, hx_or, hy_or, hsc, hxy_in, _, htx, hty⟩ :=
    hpf.quad_flipped_tris hgp huv_in hnot
  have h1 := T.eq_of_mem_tris_containing_edge hx_tri hy_tri (mul_neg_of_pos_of_neg hx_or hy_or)
    ht1 (by simp) (by simp)
  have h2 := T.eq_of_mem_tris_containing_edge hx_tri hy_tri (mul_neg_of_pos_of_neg hx_or hy_or)
    ht2 (by simp) (by simp)
  rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
  · exact absurd
      ((third_vertex_eq_of_finset_eq h1' hw1u hw1v).trans
        (third_vertex_eq_of_finset_eq h2' hw2u hw2v).symm) hw12
  · have e1 := third_vertex_eq_of_finset_eq h1' hw1u hw1v
    have e2 := third_vertex_eq_of_finset_eq h2' hw2u hw2v
    subst e1; subst e2
    exact ⟨hsc, hxy_in, htx, hty⟩
  · have e1 := third_vertex_eq_of_finset_eq h1' hw1u hw1v
    have e2 := third_vertex_eq_of_finset_eq h2' hw2u hw2v
    subst e1; subst e2
    exact ⟨hsc.swap_right, Sym2.eq_swap ▸ hxy_in,
      by convert htx using 1; ext p; simp [or_comm, or_left_comm],
      by convert hty using 1; ext p; simp [or_comm, or_left_comm]⟩
  · exact absurd
      ((third_vertex_eq_of_finset_eq h1' hw1u hw1v).trans
        (third_vertex_eq_of_finset_eq h2' hw2u hw2v).symm) hw12

/-! ### Geometric Crossing String Definition -/

/-- Interior triangle symbol for two consecutive crossed edges `e₁, e₂` along `a b`:
`.up` (`▼`, uncrossed edge on the `+` side) if their shared endpoint has `orient a b v < 0`,
and `.down` (`▲`, uncrossed edge on the `-` side) otherwise (`main.tex:278`). -/
noncomputable def crossingPairSym (a b : EuclideanSpace ℝ (Fin 2))
    (e₁ e₂ : Sym2 (EuclideanSpace ℝ (Fin 2))) : CrossingSym := by
  classical
  exact if ∃ v : EuclideanSpace ℝ (Fin 2), v ∈ e₁ ∧ v ∈ e₂ ∧ orient a b v < 0 then .up else .down

/-- Sequence of interior symbols between consecutive crossed edges in a list `L`. -/
noncomputable def crossingInteriorSyms (a b : EuclideanSpace ℝ (Fin 2)) :
    List (Sym2 (EuclideanSpace ℝ (Fin 2))) → List CrossingSym
  | [] => []
  | [_] => []
  | e₁ :: e₂ :: rest => crossingPairSym a b e₁ e₂ :: crossingInteriorSyms a b (e₂ :: rest)

@[simp]
theorem crossingInteriorSyms_nil (a b : EuclideanSpace ℝ (Fin 2)) :
    crossingInteriorSyms a b [] = [] := by rfl

@[simp]
theorem crossingInteriorSyms_singleton (a b : EuclideanSpace ℝ (Fin 2))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    crossingInteriorSyms a b [e] = [] := by rfl

@[simp]
theorem crossingInteriorSyms_cons_cons (a b : EuclideanSpace ℝ (Fin 2))
    (e₁ e₂ : Sym2 (EuclideanSpace ℝ (Fin 2))) (rest : List (Sym2 (EuclideanSpace ℝ (Fin 2)))) :
    crossingInteriorSyms a b (e₁ :: e₂ :: rest) =
      crossingPairSym a b e₁ e₂ :: crossingInteriorSyms a b (e₂ :: rest) := by rfl

/-- The geometric **crossing string** `s(ab, T)` (`main.tex:278`) of a segment `a b` in a
triangulation `T`: empty when `T.crossingSeq a b = []`, otherwise `◁ w ▷` where `w` records the
side of each interior triangle's uncrossed edge. -/
noncomputable def PlanarTriangulation.crossingString {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S) (a b : EuclideanSpace ℝ (Fin 2)) : List CrossingSym :=
  match T.crossingSeq a b with
  | [] => []
  | e :: rest => .left :: crossingInteriorSyms a b (e :: rest) ++ [.right]

theorem PlanarTriangulation.crossingString_of_crossingSeq_cons
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : PlanarTriangulation S)
    {a b : EuclideanSpace ℝ (Fin 2)} {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    {rest : List (Sym2 (EuclideanSpace ℝ (Fin 2)))} (hL : T.crossingSeq a b = e :: rest) :
    T.crossingString a b = .left :: crossingInteriorSyms a b (e :: rest) ++ [.right] := by
  unfold PlanarTriangulation.crossingString; rw [hL]

theorem crossingPairSym_isInterior (a b : EuclideanSpace ℝ (Fin 2))
    (e₁ e₂ : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    (crossingPairSym a b e₁ e₂).isInterior = true := by
  classical
  unfold crossingPairSym
  split_ifs <;> rfl

theorem crossingInteriorSyms_isInterior (a b : EuclideanSpace ℝ (Fin 2))
    (L : List (Sym2 (EuclideanSpace ℝ (Fin 2)))) :
    ∀ c ∈ crossingInteriorSyms a b L, c.isInterior = true := by
  match L with
  | [] => simp [crossingInteriorSyms]
  | [_] => simp [crossingInteriorSyms]
  | e₁ :: e₂ :: rest =>
    intro c hc
    simp only [crossingInteriorSyms, List.mem_cons] at hc
    rcases hc with rfl | hc'
    · exact crossingPairSym_isInterior a b e₁ e₂
    · exact crossingInteriorSyms_isInterior a b (e₂ :: rest) c hc'

theorem crossingInteriorSyms_length (a b : EuclideanSpace ℝ (Fin 2))
    (L : List (Sym2 (EuclideanSpace ℝ (Fin 2)))) :
    (crossingInteriorSyms a b L).length = L.length - 1 := by
  match L with
  | [] => rfl
  | [_] => rfl
  | e₁ :: e₂ :: rest =>
    simp [crossingInteriorSyms, crossingInteriorSyms_length a b (e₂ :: rest)]

theorem crossingInteriorSyms_append_cons (a b : EuclideanSpace ℝ (Fin 2))
    (L₁ : List (Sym2 (EuclideanSpace ℝ (Fin 2)))) (e : Sym2 (EuclideanSpace ℝ (Fin 2)))
    (L₂ : List (Sym2 (EuclideanSpace ℝ (Fin 2)))) :
    crossingInteriorSyms a b (L₁ ++ e :: L₂) =
      crossingInteriorSyms a b (L₁ ++ [e]) ++ crossingInteriorSyms a b (e :: L₂) := by
  induction L₁ with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp [crossingInteriorSyms]
    | cons y ys =>
      simp only [List.cons_append, crossingInteriorSyms]
      congr 1

/-- Every geometric crossing string is well-formed (`∅` or `◁ w ▷` with `w ⊆ {▼, ▲}`). -/
theorem PlanarTriangulation.crossingString_wellFormed {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S) (a b : EuclideanSpace ℝ (Fin 2)) :
    IsWellFormed (T.crossingString a b) := by
  unfold PlanarTriangulation.crossingString
  cases hL : T.crossingSeq a b with
  | nil => exact isWellFormed_nil
  | cons e rest => exact isWellFormed_of_interior (crossingInteriorSyms_isInterior a b (e :: rest))

/-- `T.crossingString a b` is empty iff `T.crossingCount s(a, b) = 0`. -/
theorem PlanarTriangulation.crossingString_eq_nil_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S) (a b : EuclideanSpace ℝ (Fin 2)) :
    T.crossingString a b = [] ↔ T.crossingCount s(a, b) = 0 := by
  have hlen := T.crossingSeq_length a b
  unfold PlanarTriangulation.crossingString
  cases hL : T.crossingSeq a b with
  | nil =>
    rw [hL] at hlen; simpa using hlen.symm
  | cons e rest =>
    rw [hL] at hlen
    simp only [List.cons_append, reduceCtorEq, false_iff]
    simp only [List.length_cons] at hlen
    omega

/-- If `s(a, b) ∈ T.edges`, then `T.crossingString a b = []`. -/
theorem PlanarTriangulation.crossingString_eq_nil_of_mem_edges
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : PlanarTriangulation S)
    {a b : EuclideanSpace ℝ (Fin 2)} (he : s(a, b) ∈ T.edges) :
    T.crossingString a b = [] :=
  (T.crossingString_eq_nil_iff a b).mpr (T.crossingCount_eq_zero_of_mem_edges he)

/-- When `T.crossingCount s(a, b) ≠ 0`, `T.crossingString a b` has length
`T.crossingCount s(a, b) + 1` (`main.tex:278`). -/
theorem PlanarTriangulation.crossingString_length {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S) {a b : EuclideanSpace ℝ (Fin 2)}
    (hne : T.crossingCount s(a, b) ≠ 0) :
    (T.crossingString a b).length = T.crossingCount s(a, b) + 1 := by
  have hlen := T.crossingSeq_length a b
  unfold PlanarTriangulation.crossingString
  cases hL : T.crossingSeq a b with
  | nil => rw [hL] at hlen; exact absurd hlen.symm hne
  | cons e rest =>
    rw [hL] at hlen
    simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil,
      crossingInteriorSyms_length]
    simp only [List.length_cons] at hlen
    omega

/-! ### Signed Endpoints, Sleeve Triangles, and Open-Interval Crossings -/

/-- Every edge crossing `s(a, b)` has a canonical ordered endpoint pair `(u, v)` with
`0 < orient a b u` and `orient a b v < 0`. -/
theorem crossing_signed_endpoints {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T : PlanarTriangulation S}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ T.crossingEdges s(a, b)) :
    ∃ u v : EuclideanSpace ℝ (Fin 2),
      e = s(u, v) ∧ u ∈ S ∧ v ∈ S ∧ u ≠ v ∧
      0 < orient a b u ∧ orient a b v < 0 ∧
      orient u v a < 0 ∧ 0 < orient u v b := by
  rcases e with ⟨c, d⟩
  obtain ⟨h_in, h_cr⟩ := T.mem_crossingEdges_iff.mp he
  obtain ⟨hcS, hdS, hcd⟩ := T.endpoints_of_mem_edges h_in
  obtain ⟨h1, h2⟩ :=
    (segmentsCross_iff_orient hgp ha hb hcS hdS hab hcd).mp ((edgeCrosses_mk ..).mp h_cr)
  have hdet : ∀ p q : EuclideanSpace ℝ (Fin 2),
      orient p q b - orient p q a = orient a b p - orient a b q := fun p q ↦ by
    simp only [orient_eq]; ring
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul h1.ne) with hc_neg | hc_pos
  · have hd_pos : 0 < orient a b d := pos_of_mul_neg_right h1 hc_neg.le
    have hdiff : 0 < orient d c b - orient d c a := by rw [hdet]; linarith
    have h2' : orient d c a * orient d c b < 0 := by
      rw [orient_swap_12 c d a, orient_swap_12 c d b]; linarith
    have hda_neg : orient d c a < 0 := by
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul h2'.ne) with h | h
      · exact h
      · have := neg_of_mul_neg_right h2' h.le; linarith
    have hdb_pos : 0 < orient d c b := pos_of_mul_neg_right h2' hda_neg.le
    exact ⟨d, c, Sym2.eq_swap, hdS, hcS, hcd.symm, hd_pos, hc_neg, hda_neg, hdb_pos⟩
  · have hd_neg : orient a b d < 0 := neg_of_mul_neg_right h1 hc_pos.le
    have hdiff : 0 < orient c d b - orient c d a := by rw [hdet]; linarith
    have hca_neg : orient c d a < 0 := by
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul h2.ne) with h | h
      · exact h
      · have := neg_of_mul_neg_right h2 h.le; linarith
    have hcb_pos : 0 < orient c d b := pos_of_mul_neg_right h2 hca_neg.le
    exact ⟨c, d, rfl, hcS, hdS, hcd, hc_pos, hd_neg, hca_neg, hcb_pos⟩

theorem crossingPairSym_eq_up {a b u₁ u₂ v : EuclideanSpace ℝ (Fin 2)}
    (hv : orient a b v < 0) :
    crossingPairSym a b s(u₁, v) s(u₂, v) = .up := by
  classical
  unfold crossingPairSym
  split_ifs with h
  · rfl
  · exact absurd ⟨v, by simp, by simp, hv⟩ h

theorem crossingPairSym_eq_down {a b u v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hu : 0 < orient a b u) (hv₁ : orient a b v₁ < 0) (hv₂ : orient a b v₂ < 0) (hne : v₁ ≠ v₂) :
    crossingPairSym a b s(u, v₁) s(u, v₂) = .down := by
  classical
  unfold crossingPairSym
  split_ifs with h
  · exfalso
    rcases h with ⟨w, hw1, hw2, hwneg⟩
    simp only [Sym2.mem_iff] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h' | h'
    · linarith
    · rw [h'] at hu; linarith
    · rw [h'] at hv₁; linarith
    · exact hne h'
  · rfl

/-- No edge `s(x, y)` with `0 ≤ orient a b x * orient a b y` can cross `s(a, b)`. -/
theorem not_crossing_of_same_side {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T' : PlanarTriangulation S}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b x y : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hside : 0 ≤ orient a b x * orient a b y) :
    s(x, y) ∉ T'.crossingEdges s(a, b) := by
  intro hcr
  obtain ⟨h_in, he_cr⟩ := T'.mem_crossingEdges_iff.mp hcr
  obtain ⟨hxS, hyS, hxy⟩ := T'.endpoints_of_mem_edges h_in
  obtain ⟨h1, _⟩ :=
    (segmentsCross_iff_orient hgp ha hb hxS hyS hab hxy).mp ((edgeCrosses_mk ..).mp he_cr)
  linarith

/-- Any edge `e' ∈ T'.crossingEdges s(a, b)` whose crossing parameter lies in an open interval
`(θ₁, θ₂)` covered by two triangles `t₁, t₂ ∈ T'.tris` must be an edge of `t₁` or `t₂`. -/
theorem mem_triEdges_of_crossParam_in_covered_interval
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {T' : PlanarTriangulation S}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {θ₁ θ₂ : ℝ} {t₁ t₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (ht₁ : t₁ ∈ T'.tris) (ht₂ : t₂ ∈ T'.tris)
    (hcov : ∀ θ : ℝ, θ₁ < θ → θ < θ₂ →
      (1 - θ) • a + θ • b ∈ convexHull ℝ (t₁ : Set _) ∪ convexHull ℝ (t₂ : Set _))
    {e' : Sym2 (EuclideanSpace ℝ (Fin 2))} (he' : e' ∈ T'.crossingEdges s(a, b))
    (hgt : θ₁ < edgeCrossParam a b e') (hlt : edgeCrossParam a b e' < θ₂) :
    e' ∈ triEdges t₁ ∨ e' ∈ triEdges t₂ := by
  rcases e' with ⟨x, y⟩
  obtain ⟨he'_in, he'_cr⟩ := T'.mem_crossingEdges_iff.mp he'
  obtain ⟨hxS, hyS, hxy⟩ := T'.endpoints_of_mem_edges he'_in
  obtain ⟨h1, h2⟩ :=
    (segmentsCross_iff_orient hgp ha hb hxS hyS hab hxy).mp ((edgeCrosses_mk ..).mp he'_cr)
  obtain ⟨_, _, hmem_xy⟩ := crossParam_mem_openSegment h1 h2
  simp only [edgeCrossParam_mk] at hgt hlt
  obtain ⟨_, t_e, ht_e, hxe, hye⟩ := T'.mk_mem_edges_iff.mp he'_in
  rcases hcov _ hgt hlt with h | h
  · left
    obtain ⟨hx1, hy1⟩ :=
      T'.endpoints_mem_of_openSegment_mem_convexHull ht_e ht₁ hxe hye hxy hmem_xy h
    exact mk_mem_triEdges_iff.mpr ⟨hx1, hy1, hxy⟩
  · right
    obtain ⟨hx2, hy2⟩ :=
      T'.endpoints_mem_of_openSegment_mem_convexHull ht_e ht₂ hxe hye hxy hmem_xy h
    exact mk_mem_triEdges_iff.mpr ⟨hx2, hy2, hxy⟩

/-- Convex-combination crossing lemma: if `(1 - θ) • a + θ • b ∈ openSegment ℝ x y` for
`θ ∈ (0, 1)` with `orient a b x * orient a b y < 0`, then `SegmentsCross a b x y` and
`edgeCrossParam a b s(x, y) = θ`. -/
theorem segmentsCross_and_param_of_inter {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b x y : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (hab : a ≠ b) (hxy : x ≠ y) (hsign : orient a b x * orient a b y < 0)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hmem : (1 - θ) • a + θ • b ∈ openSegment ℝ x y) :
    SegmentsCross a b x y ∧ edgeCrossParam a b s(x, y) = θ := by
  have hne_pair : s(a, b) ≠ s(x, y) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hsign
  have hsc : SegmentsCross a b x y :=
    segmentsCross_intro hne_pair
      ⟨(1 - θ) • a + θ • b, by rw [openSegment_eq_image]; exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩, hmem⟩
  obtain ⟨_, h2⟩ := (segmentsCross_iff_orient hgp ha hb hx hy hab hxy).mp hsc
  have h0 : orient x y ((1 - θ) • a + θ • b) = 0 :=
    orient_eq_zero_of_mem_convexHull_pair
      (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ x y hmem)
  exact ⟨hsc, by rw [edgeCrossParam_mk]; exact (eq_crossParam_of_orient_zero h2 h0).symm⟩

/-- **First sleeve triangle lemma**: when `s(a, b) ∉ T.edges`, `T.crossingSeq a b` is nonempty,
its first edge `e₀ = s(u, v)` forms `{a, u, v} ∈ T.tris`, and `[0, edgeCrossParam a b e₀]`
lies in `convexHull ℝ (({a, u, v} : Finset _) : Set _)`. -/
theorem PlanarTriangulation.exists_first_sleeve_tri {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S)
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hnot : s(a, b) ∉ T.edges) :
    ∃ (e₀ : Sym2 (EuclideanSpace ℝ (Fin 2))) (rest : List (Sym2 (EuclideanSpace ℝ (Fin 2))))
      (u v : EuclideanSpace ℝ (Fin 2)),
      T.crossingSeq a b = e₀ :: rest ∧ e₀ = s(u, v) ∧
      0 < orient a b u ∧ orient a b v < 0 ∧
      ({a, u, v} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris ∧
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ edgeCrossParam a b e₀ →
        (1 - θ) • a + θ • b ∈ convexHull ℝ (({a, u, v} : Finset _) : Set _) := by
  obtain ⟨c, d, ht_cd, hcd_cr⟩ := T.exists_tri_with_vertex_crossing_opp hgp ha hb hab hnot
  have hcd_ne : c ≠ d := by rintro rfl; have := T.orient_ne_zero_of_mem_tris ht_cd; simp at this
  have hcd_in : s(c, d) ∈ T.edges := T.mk_mem_edges_iff.mpr ⟨hcd_ne, _, ht_cd, by simp, by simp⟩
  have hcd_mem : s(c, d) ∈ T.crossingEdges s(a, b) :=
    T.mem_crossingEdges_iff.mpr ⟨hcd_in, (edgeCrosses_mk ..).mpr hcd_cr⟩
  obtain ⟨u, v, huv_eq, _, _, _, hu_pos, hv_neg, hua_neg, hub_pos⟩ :=
    crossing_signed_endpoints hgp ha hb hab hcd_mem
  have ht_uv : ({a, u, v} : Finset _) ∈ T.tris := by
    rcases Sym2.eq_iff.mp huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ht_cd
    · convert ht_cd using 1; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have huv_mem : s(u, v) ∈ T.crossingEdges s(a, b) := huv_eq ▸ hcd_mem
  have h1 : orient a b u * orient a b v < 0 := mul_neg_of_pos_of_neg hu_pos hv_neg
  have h2 : orient u v a * orient u v b < 0 := mul_neg_of_neg_of_pos hua_neg hub_pos
  obtain ⟨ht0_pos, _, hp0_open⟩ := crossParam_mem_openSegment h1 h2
  let θ₀ := crossParam a b u v
  have hcov : ∀ θ : ℝ, 0 ≤ θ → θ ≤ θ₀ →
      (1 - θ) • a + θ • b ∈ convexHull ℝ (({a, u, v} : Finset _) : Set _) := by
    intro θ hθ0 hθ1
    have ha_in : a ∈ convexHull ℝ (({a, u, v} : Finset _) : Set _) :=
      subset_convexHull ℝ _ (by simp)
    have hp0_in : (1 - θ₀) • a + θ₀ • b ∈ convexHull ℝ (({a, u, v} : Finset _) : Set _) :=
      convexHull_mono (s := ({u, v} : Set _)) (by
          intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl <;> simp)
        (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ u v hp0_open)
    let α := θ / θ₀
    have hα0 : 0 ≤ α := div_nonneg hθ0 ht0_pos.le
    have hα1 : α ≤ 1 := (div_le_one ht0_pos).mpr hθ1
    have hcomb := convex_convexHull ℝ _ ha_in hp0_in
      (show 0 ≤ 1 - α by linarith) hα0 (by ring)
    convert hcomb using 1
    ext i; simp only [α, θ₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [ht0_pos.ne']; ring
  have hmin : ∀ e ∈ T.crossingEdges s(a, b), edgeCrossParam a b s(u, v) ≤ edgeCrossParam a b e := by
    intro e he
    by_contra hlt
    have hlt' : edgeCrossParam a b e < θ₀ := by simpa [θ₀] using not_le.mp hlt
    have hpos_e : 0 < edgeCrossParam a b e := by
      rcases e with ⟨x, y⟩
      obtain ⟨he_in, he_cr⟩ := T.mem_crossingEdges_iff.mp he
      obtain ⟨hxS, hyS, hxy⟩ := T.endpoints_of_mem_edges he_in
      obtain ⟨hx1, hx2⟩ :=
        (segmentsCross_iff_orient hgp ha hb hxS hyS hab hxy).mp ((edgeCrosses_mk ..).mp he_cr)
      simpa using (crossParam_mem_openSegment hx1 hx2).1
    have he_tri : e ∈ triEdges ({a, u, v} : Finset _) := by
      rcases mem_triEdges_of_crossParam_in_covered_interval hgp ha hb hab ht_uv ht_uv
        (fun θ h1' h2' ↦ Or.inl (hcov θ h1'.le h2'.le)) he hpos_e hlt' with h | h <;> exact h
    rcases triEdges_triple_mem he_tri with rfl | rfl | rfl
    · exact not_crossing_of_same_side hgp ha hb hab (by simp) he
    · simp only [edgeCrossParam_mk] at hlt'; exact lt_irrefl _ hlt'
    · exact not_crossing_of_same_side hgp ha hb hab (by simp) he
  cases hL : T.crossingSeq a b with
  | nil =>
    have h0 := (T.mem_crossingSeq_iff).mpr huv_mem
    rw [hL] at h0; simp at h0
  | cons e₀ rest =>
    have he₀_mem : e₀ ∈ T.crossingEdges s(a, b) := (T.mem_crossingSeq_iff).mp (by simp [hL])
    have hpw := T.crossingSeq_pairwise_lt hgp ha hb hab
    rw [hL] at hpw
    have he₀_eq : e₀ = s(u, v) := by
      have hsuv_L : s(u, v) ∈ e₀ :: rest := hL ▸ (T.mem_crossingSeq_iff).mpr huv_mem
      rcases List.mem_cons.mp hsuv_L with heq | hrest
      · exact heq.symm
      · exfalso
        have hlt := (List.pairwise_cons.mp hpw).1 s(u, v) hrest
        exact not_le_of_gt hlt (hmin e₀ he₀_mem)
    exact ⟨e₀, rest, u, v, rfl, he₀_eq, hu_pos, hv_neg, ht_uv,
      fun θ h1' h2' ↦ hcov θ h1' (by simpa [he₀_eq, θ₀] using h2')⟩

/-- **Last sleeve triangle lemma**: when `s(a, b) ∉ T.edges`, the last edge `e_last = s(u, v)` of
`T.crossingSeq a b` forms `{b, u, v} ∈ T.tris`. -/
theorem PlanarTriangulation.exists_last_sleeve_tri {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S)
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hnot : s(a, b) ∉ T.edges) :
    ∃ (init : List (Sym2 (EuclideanSpace ℝ (Fin 2)))) (e_last : Sym2 (EuclideanSpace ℝ (Fin 2)))
      (u v : EuclideanSpace ℝ (Fin 2)),
      T.crossingSeq a b = init ++ [e_last] ∧ e_last = s(u, v) ∧
      0 < orient a b u ∧ orient a b v < 0 ∧
      ({b, u, v} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris := by
  have hnot_ba : s(b, a) ∉ T.edges := by rwa [Sym2.eq_swap]
  obtain ⟨e₀, rest, u', v', hL_ba, he₀_eq, hu'_pos, hv'_neg, ht_ba, _⟩ :=
    T.exists_first_sleeve_tri hgp hb ha hab.symm hnot_ba
  have hu_pos : 0 < orient a b v' := by rw [orient_swap_12 b a v']; linarith
  have hv_neg : orient a b u' < 0 := by rw [orient_swap_12 b a u']; linarith
  have ht_uv : ({b, v', u'} : Finset _) ∈ T.tris := by
    convert ht_ba using 1; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have he₀_ba : e₀ ∈ T.crossingEdges s(b, a) := (T.mem_crossingSeq_iff).mp (by simp [hL_ba])
  have he₀_ab : e₀ ∈ T.crossingEdges s(a, b) := by simpa only [Sym2.eq_swap] using he₀_ba
  have hparam_swap : ∀ e ∈ T.crossingEdges s(a, b),
      edgeCrossParam b a e = 1 - edgeCrossParam a b e := by
    intro e he; rcases e with ⟨x, y⟩
    obtain ⟨he_in, he_cr⟩ := T.mem_crossingEdges_iff.mp he
    obtain ⟨hxS, hyS, hxy⟩ := T.endpoints_of_mem_edges he_in
    obtain ⟨_, h2⟩ :=
      (segmentsCross_iff_orient hgp ha hb hxS hyS hab hxy).mp ((edgeCrosses_mk ..).mp he_cr)
    have hdenom : orient x y a - orient x y b ≠ 0 := by
      intro h0; have := sub_eq_zero.mp h0; rw [this] at h2; nlinarith [sq_nonneg (orient x y b)]
    simp only [edgeCrossParam_mk]; exact crossParam_swap_left hdenom
  have hmax : ∀ e ∈ T.crossingEdges s(a, b), edgeCrossParam a b e ≤ edgeCrossParam a b e₀ := by
    intro e he
    have he_ba : e ∈ T.crossingEdges s(b, a) := by simpa only [Sym2.eq_swap] using he
    have hmem_ba : e ∈ e₀ :: rest := hL_ba ▸ (T.mem_crossingSeq_iff).mpr he_ba
    have hle_ba : edgeCrossParam b a e₀ ≤ edgeCrossParam b a e := by
      rcases List.mem_cons.mp hmem_ba with rfl | hrest
      · exact le_rfl
      · have hpw := T.crossingSeq_pairwise_lt hgp hb ha hab.symm
        rw [hL_ba] at hpw
        exact ((List.pairwise_cons.mp hpw).1 e hrest).le
    rw [hparam_swap e₀ he₀_ab, hparam_swap e he] at hle_ba
    linarith
  have hL_ne : T.crossingSeq a b ≠ [] := by
    intro h0; have := (T.mem_crossingSeq_iff).mpr he₀_ab; rw [h0] at this; simp at this
  let init := (T.crossingSeq a b).dropLast
  let e_last := (T.crossingSeq a b).getLast hL_ne
  have hL_eq : T.crossingSeq a b = init ++ [e_last] :=
    (List.dropLast_append_getLast hL_ne).symm
  have he_last_mem : e_last ∈ T.crossingEdges s(a, b) :=
    (T.mem_crossingSeq_iff).mp (by rw [hL_eq]; simp)
  have he_last_eq : e_last = e₀ := by
    have he₀_in : e₀ ∈ init ++ [e_last] := hL_eq ▸ (T.mem_crossingSeq_iff).mpr he₀_ab
    rcases List.mem_append.mp he₀_in with hinit | hlast
    · exfalso
      have hpw := T.crossingSeq_pairwise_lt hgp ha hb hab
      rw [hL_eq, List.pairwise_append] at hpw
      exact not_le_of_gt (hpw.2.2 e₀ hinit e_last (by simp)) (hmax e_last he_last_mem)
    · exact (List.mem_singleton.mp hlast).symm
  exact ⟨init, e_last, v', u', hL_eq, he_last_eq.trans (he₀_eq.trans Sym2.eq_swap),
    hu_pos, hv_neg, ht_uv⟩

/-- Coverage of `[edgeCrossParam a b e₁, edgeCrossParam a b e₂]` by a triangle `t` containing
both crossing edges `e₁` and `e₂`. -/
theorem sleeve_tri_covers_interval {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T : PlanarTriangulation S} {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {t : Finset (EuclideanSpace ℝ (Fin 2))}
    {e₁ e₂ : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (h1 : e₁ ∈ T.crossingEdges s(a, b)) (h2 : e₂ ∈ T.crossingEdges s(a, b))
    (h1t : e₁ ∈ triEdges t) (h2t : e₂ ∈ triEdges t)
    (hlt : edgeCrossParam a b e₁ < edgeCrossParam a b e₂) :
    ∀ θ : ℝ, edgeCrossParam a b e₁ ≤ θ → θ ≤ edgeCrossParam a b e₂ →
      (1 - θ) • a + θ • b ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hpt_in : ∀ {e}, e ∈ T.crossingEdges s(a, b) → e ∈ triEdges t →
      (1 - edgeCrossParam a b e) • a + edgeCrossParam a b e • b ∈
        convexHull ℝ (t : Set _) := by
    intro e he het
    rcases e with ⟨x, y⟩
    obtain ⟨hx_t, hy_t, hxy⟩ := mk_mem_triEdges_iff.mp het
    obtain ⟨he_in, he_cr⟩ := T.mem_crossingEdges_iff.mp he
    obtain ⟨hxS, hyS, _⟩ := T.endpoints_of_mem_edges he_in
    obtain ⟨ha', hb'⟩ :=
      (segmentsCross_iff_orient hgp ha hb hxS hyS hab hxy).mp ((edgeCrosses_mk ..).mp he_cr)
    obtain ⟨_, _, hopen⟩ := crossParam_mem_openSegment ha' hb'
    rw [edgeCrossParam_mk]
    exact convexHull_mono (s := ({x, y} : Set _)) (by
        intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl
        · exact Finset.mem_coe.mpr hx_t
        · exact Finset.mem_coe.mpr hy_t)
      (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ x y hopen)
  have hp1 := hpt_in h1 h1t
  have hp2 := hpt_in h2 h2t
  intro θ hθ1 hθ2
  let θ₁ := edgeCrossParam a b e₁
  let θ₂ := edgeCrossParam a b e₂
  let α := (θ - θ₁) / (θ₂ - θ₁)
  have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
  have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hcomb := convex_convexHull ℝ _ hp1 hp2
    (show 0 ≤ 1 - α by linarith) hα0 (by ring)
  convert hcomb using 1
  ext i; simp only [α, θ₁, θ₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [(show θ₂ - θ₁ ≠ 0 by linarith)]; ring

/-! ### Exact Local Flip Analysis for Uncrossed and Crossed Edges -/

/-- Flipping `a u` of `{a, u, v}` produces `v z` with `0 < orient a b z` crossing `a b`
strictly before `s(u, v)`. -/
theorem rev_left_up_crossing {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b u v z : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ S) (hb : b ∈ S) (hv : v ∈ S) (hz : z ∈ S) (hab : a ≠ b)
    (hu_pos : 0 < orient a b u) (hv_neg : orient a b v < 0)
    (hua_neg : orient u v a < 0) (hub_pos : 0 < orient u v b)
    (hcross : SegmentsCross a u v z) :
    0 < orient a b z ∧ SegmentsCross a b v z ∧
      edgeCrossParam a b s(v, z) < edgeCrossParam a b s(u, v) := by
  have hvz : v ≠ z := by
    intro h; subst h
    rcases hcross.exists_inter with ⟨p, hp1, hp2⟩
    rw [openSegment_same, Set.mem_singleton_iff] at hp2; rw [hp2] at hp1
    have h0 : orient a u v = 0 :=
      orient_eq_zero_of_mem_convexHull_pair
        (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ a u hp1)
    have : orient u v a = orient a u v := by rw [orient_cyclic, orient_cyclic]
    linarith
  rcases hcross.exists_inter with ⟨p, hp_au, hp_vz⟩
  rw [openSegment_eq_image] at hp_au hp_vz
  rcases hp_au with ⟨t, ⟨ht0, ht1⟩, hpt_au⟩
  rcases hp_vz with ⟨τ, ⟨hτ0, hτ1⟩, hpt_vz⟩
  dsimp only at hpt_au hpt_vz
  have hp_pos : 0 < orient a b p := by
    rw [← hpt_au, orient_affine_comb a b a u (1 - t) t (by ring), orient_self_13, mul_zero,
      zero_add]
    exact mul_pos ht0 hu_pos
  have hz_pos : 0 < orient a b z := by
    have hlin := orient_affine_comb a b v z (1 - τ) τ (by ring)
    rw [hpt_vz] at hlin
    have hneg : (1 - τ) * orient a b v < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hτ1) hv_neg
    have hmul : 0 < τ * orient a b z := by linarith
    exact pos_of_mul_pos_right hmul hτ0.le
  let s := (-orient a b v) / (t * orient a b u - orient a b v)
  have htu_pos : 0 < t * orient a b u := mul_pos ht0 hu_pos
  have hden : 0 < t * orient a b u - orient a b v := by linarith
  have hs0 : 0 < s := div_pos (by linarith) hden
  have hs1 : s < 1 := (div_lt_one hden).mpr (by linarith)
  have h1 : orient a b u * orient a b v < 0 := mul_neg_of_pos_of_neg hu_pos hv_neg
  have h2 : orient u v a * orient u v b < 0 := mul_neg_of_neg_of_pos hua_neg hub_pos
  obtain ⟨hθ0_pos, hθ0_lt, _⟩ := crossParam_mem_openSegment h1 h2
  have hpt0 := pt_crossParam_eq_uv h2
  let θ₀ := crossParam a b u v
  let lam := 1 - s * (1 - t)
  have hst_lt : s * (1 - t) < 1 :=
    (mul_lt_of_lt_one_left (sub_pos.mpr ht1) hs1).trans (by linarith)
  have hlam0 : 0 < lam := sub_pos.mpr hst_lt
  have hlam1 : lam < 1 := sub_lt_self 1 (mul_pos hs0 (sub_pos.mpr ht1))
  have hpt_eq : (1 - lam * θ₀) • a + (lam * θ₀) • b = (1 - s * τ) • v + (s * τ) • z := by
    have hstep1 : (1 - lam * θ₀) • a + (lam * θ₀) • b =
        (1 - lam) • a + lam • ((1 - θ₀) • a + θ₀ • b) := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hstep1, hpt0]
    have hden_uv : orient a b u - orient a b v ≠ 0 := by linarith
    have hc1 : lam * (1 - orient a b u / (orient a b u - orient a b v)) = s * t := by
      dsimp only [lam, s]; field_simp [hden.ne', hden_uv]; ring
    have hc2 : lam * (orient a b u / (orient a b u - orient a b v)) = 1 - s := by
      dsimp only [lam, s]; field_simp [hden.ne', hden_uv]; ring
    have hstep2 : (1 - s) • v + s • p = (1 - s * τ) • v + (s * τ) • z := by
      rw [← hpt_vz]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [← hstep2, ← hpt_au]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (u i) * hc1 + (v i) * hc2
  have hsτ_lt : s * τ < 1 := (mul_lt_of_lt_one_left hτ0 hs1).trans hτ1
  have hmem_vz : (1 - lam * θ₀) • a + (lam * θ₀) • b ∈ openSegment ℝ v z := by
    rw [hpt_eq, openSegment_eq_image]
    exact ⟨s * τ, ⟨mul_pos hs0 hτ0, hsτ_lt⟩, rfl⟩
  have hsign_vz : orient a b v * orient a b z < 0 := mul_neg_of_neg_of_pos hv_neg hz_pos
  have hlamθ_lt : lam * θ₀ < 1 := (mul_lt_of_lt_one_left hθ0_pos hlam1).trans hθ0_lt
  obtain ⟨hsc, hparam⟩ := segmentsCross_and_param_of_inter hgp ha hb hv hz hab hvz hsign_vz
    (mul_pos hlam0 hθ0_pos) hlamθ_lt hmem_vz
  exact ⟨hz_pos, hsc, by rw [hparam, edgeCrossParam_mk]; exact mul_lt_of_lt_one_left hθ0_pos hlam1⟩

/-- Symmetric counterpart of `rev_left_up_crossing`: flipping `a v` of `{a, u, v}` produces
`u z` with `orient a b z < 0` crossing `a b` strictly before `s(u, v)`. -/
theorem rev_left_down_crossing {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b u v z : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ S) (hb : b ∈ S) (hu : u ∈ S) (hz : z ∈ S) (hab : a ≠ b)
    (hu_pos : 0 < orient a b u) (hv_neg : orient a b v < 0)
    (hua_neg : orient u v a < 0) (hub_pos : 0 < orient u v b)
    (hcross : SegmentsCross a v u z) :
    orient a b z < 0 ∧ SegmentsCross a b u z ∧
      edgeCrossParam a b s(u, z) < edgeCrossParam a b s(u, v) := by
  have huz : u ≠ z := by
    intro h; subst h
    rcases hcross.exists_inter with ⟨p, hp1, hp2⟩
    rw [openSegment_same, Set.mem_singleton_iff] at hp2; rw [hp2] at hp1
    have h0 : orient a v u = 0 :=
      orient_eq_zero_of_mem_convexHull_pair
        (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ a v hp1)
    have : orient u v a = -orient a v u := by rw [orient_cyclic, orient_swap_12]
    linarith
  rcases hcross.exists_inter with ⟨p, hp_av, hp_uz⟩
  rw [openSegment_eq_image] at hp_av hp_uz
  rcases hp_av with ⟨t, ⟨ht0, ht1⟩, hpt_av⟩
  rcases hp_uz with ⟨τ, ⟨hτ0, hτ1⟩, hpt_uz⟩
  dsimp only at hpt_av hpt_uz
  have hp_neg : orient a b p < 0 := by
    rw [← hpt_av, orient_affine_comb a b a v (1 - t) t (by ring), orient_self_13, mul_zero,
      zero_add]
    exact mul_neg_of_pos_of_neg ht0 hv_neg
  have hz_neg : orient a b z < 0 := by
    have hlin := orient_affine_comb a b u z (1 - τ) τ (by ring)
    rw [hpt_uz] at hlin
    have hpos : 0 < (1 - τ) * orient a b u := mul_pos (sub_pos.mpr hτ1) hu_pos
    have hmul : τ * orient a b z < 0 := by linarith
    exact neg_of_mul_neg_right hmul hτ0.le
  let s := orient a b u / (orient a b u - t * orient a b v)
  have htv_neg : t * orient a b v < 0 := mul_neg_of_pos_of_neg ht0 hv_neg
  have hden : 0 < orient a b u - t * orient a b v := by linarith
  have hs0 : 0 < s := div_pos hu_pos hden
  have hs1 : s < 1 := (div_lt_one hden).mpr (by linarith)
  have h1 : orient a b u * orient a b v < 0 := mul_neg_of_pos_of_neg hu_pos hv_neg
  have h2 : orient u v a * orient u v b < 0 := mul_neg_of_neg_of_pos hua_neg hub_pos
  obtain ⟨hθ0_pos, hθ0_lt, _⟩ := crossParam_mem_openSegment h1 h2
  have hpt0 := pt_crossParam_eq_uv h2
  let θ₀ := crossParam a b u v
  let lam := 1 - s * (1 - t)
  have hst_lt : s * (1 - t) < 1 :=
    (mul_lt_of_lt_one_left (sub_pos.mpr ht1) hs1).trans (by linarith)
  have hlam0 : 0 < lam := sub_pos.mpr hst_lt
  have hlam1 : lam < 1 := sub_lt_self 1 (mul_pos hs0 (sub_pos.mpr ht1))
  have hpt_eq : (1 - lam * θ₀) • a + (lam * θ₀) • b = (1 - s * τ) • u + (s * τ) • z := by
    have hstep1 : (1 - lam * θ₀) • a + (lam * θ₀) • b =
        (1 - lam) • a + lam • ((1 - θ₀) • a + θ₀ • b) := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hstep1, hpt0]
    have hden_uv : orient a b u - orient a b v ≠ 0 := by linarith
    have hc1 : lam * (1 - orient a b u / (orient a b u - orient a b v)) = 1 - s := by
      dsimp only [lam, s]; field_simp [hden.ne', hden_uv]; ring
    have hc2 : lam * (orient a b u / (orient a b u - orient a b v)) = s * t := by
      dsimp only [lam, s]; field_simp [hden.ne', hden_uv]; ring
    have hstep2 : (1 - s) • u + s • p = (1 - s * τ) • u + (s * τ) • z := by
      rw [← hpt_uz]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [← hstep2, ← hpt_av]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (u i) * hc1 + (v i) * hc2
  have hsτ_lt : s * τ < 1 := (mul_lt_of_lt_one_left hτ0 hs1).trans hτ1
  have hmem_uz : (1 - lam * θ₀) • a + (lam * θ₀) • b ∈ openSegment ℝ u z := by
    rw [hpt_eq, openSegment_eq_image]
    exact ⟨s * τ, ⟨mul_pos hs0 hτ0, hsτ_lt⟩, rfl⟩
  have hsign_uz : orient a b u * orient a b z < 0 := mul_neg_of_pos_of_neg hu_pos hz_neg
  have hlamθ_lt : lam * θ₀ < 1 := (mul_lt_of_lt_one_left hθ0_pos hlam1).trans hθ0_lt
  obtain ⟨hsc, hparam⟩ := segmentsCross_and_param_of_inter hgp ha hb hu hz hab huz hsign_uz
    (mul_pos hlam0 hθ0_pos) hlamθ_lt hmem_uz
  exact ⟨hz_neg, hsc, by rw [hparam, edgeCrossParam_mk]; exact mul_lt_of_lt_one_left hθ0_pos hlam1⟩

/-- Flipping `u₁ u₂` of an interior `.up` triangle `{u₁, u₂, v}` produces `v z` with
`0 < orient a b z` crossing `a b` strictly between `s(u₁, v)` and `s(u₂, v)`. -/
theorem rev_merge_up_crossing {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b u₁ u₂ v z : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ S) (hb : b ∈ S) (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (hv : v ∈ S) (hz : z ∈ S)
    (hab : a ≠ b) (hu₁₂ : u₁ ≠ u₂)
    (h1_pos : 0 < orient a b u₁) (h2_pos : 0 < orient a b u₂) (hv_neg : orient a b v < 0)
    (h1a : orient u₁ v a < 0) (h1b : 0 < orient u₁ v b)
    (h2a : orient u₂ v a < 0) (h2b : 0 < orient u₂ v b)
    (hlt : crossParam a b u₁ v < crossParam a b u₂ v)
    (hcross : SegmentsCross u₁ u₂ v z) :
    0 < orient a b z ∧ SegmentsCross a b v z ∧
      edgeCrossParam a b s(u₁, v) < edgeCrossParam a b s(v, z) ∧
      edgeCrossParam a b s(v, z) < edgeCrossParam a b s(u₂, v) := by
  have hvz : v ≠ z := by
    intro h; subst h
    rcases hcross.exists_inter with ⟨p, hp1, hp2⟩
    rw [openSegment_same, Set.mem_singleton_iff] at hp2; rw [hp2] at hp1
    have h0 : orient u₁ u₂ v = 0 :=
      orient_eq_zero_of_mem_convexHull_pair
        (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ u₁ u₂ hp1)
    exact (inAffineGeneralPosition_iff_orient_ne_zero _).mp hgp u₁ hu₁ u₂ hu₂ v hv hu₁₂
      (by rintro rfl; linarith) (by rintro rfl; linarith) h0
  rcases hcross.exists_inter with ⟨p, hp_u, hp_vz⟩
  rw [openSegment_eq_image] at hp_u hp_vz
  rcases hp_u with ⟨t, ⟨ht0, ht1⟩, hpt_u⟩
  rcases hp_vz with ⟨τ, ⟨hτ0, hτ1⟩, hpt_vz⟩
  dsimp only at hpt_u hpt_vz
  have hp_val : orient a b p = (1 - t) * orient a b u₁ + t * orient a b u₂ := by
    rw [← hpt_u, orient_affine_comb a b u₁ u₂ (1 - t) t (by ring)]
  have hp_pos : 0 < orient a b p := by
    rw [hp_val]; exact add_pos (mul_pos (sub_pos.mpr ht1) h1_pos) (mul_pos ht0 h2_pos)
  have hz_pos : 0 < orient a b z := by
    have hlin := orient_affine_comb a b v z (1 - τ) τ (by ring)
    rw [hpt_vz] at hlin
    have hneg : (1 - τ) * orient a b v < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hτ1) hv_neg
    exact pos_of_mul_pos_right (by linarith) hτ0.le
  let s := (-orient a b v) / (orient a b p - orient a b v)
  have hden : 0 < orient a b p - orient a b v := by linarith
  have hs0 : 0 < s := div_pos (by linarith) hden
  have hs1 : s < 1 := (div_lt_one hden).mpr (by linarith)
  have h1s := mul_neg_of_pos_of_neg h1_pos hv_neg
  have h1t := mul_neg_of_neg_of_pos h1a h1b
  have h2s := mul_neg_of_pos_of_neg h2_pos hv_neg
  have h2t := mul_neg_of_neg_of_pos h2a h2b
  obtain ⟨hθ1_0, _, _⟩ := crossParam_mem_openSegment h1s h1t
  obtain ⟨_, hθ2_1, _⟩ := crossParam_mem_openSegment h2s h2t
  have hpt1 := pt_crossParam_eq_uv h1t
  have hpt2 := pt_crossParam_eq_uv h2t
  let θ₁ := crossParam a b u₁ v
  let θ₂ := crossParam a b u₂ v
  let α₁ := s * (1 - t) * (orient a b u₁ - orient a b v) / (-orient a b v)
  let α₂ := s * t * (orient a b u₂ - orient a b v) / (-orient a b v)
  have hα1_pos : 0 < α₁ :=
    div_pos (mul_pos (mul_pos hs0 (sub_pos.mpr ht1)) (by linarith)) (by linarith)
  have hα2_pos : 0 < α₂ := div_pos (mul_pos (mul_pos hs0 ht0) (by linarith)) (by linarith)
  have hvnz : -orient a b v ≠ 0 := by linarith
  have hα_sum : α₁ + α₂ = 1 := by
    dsimp only [α₁, α₂, s]; field_simp [hden.ne', hvnz, hv_neg.ne]; rw [hp_val]; ring
  let θ_new := α₁ * θ₁ + α₂ * θ₂
  have hθ_gt : θ₁ < θ_new := by
    have : θ_new - θ₁ = α₂ * (θ₂ - θ₁) := by dsimp only [θ_new]; linear_combination θ₁ * hα_sum
    linarith [mul_pos hα2_pos (sub_pos.mpr hlt)]
  have hθ_lt : θ_new < θ₂ := by
    have : θ₂ - θ_new = α₁ * (θ₂ - θ₁) := by dsimp only [θ_new]; linear_combination -θ₂ * hα_sum
    linarith [mul_pos hα1_pos (sub_pos.mpr hlt)]
  have hpt_eq : (1 - θ_new) • a + θ_new • b = (1 - s * τ) • v + (s * τ) • z := by
    have hstep1 : (1 - θ_new) • a + θ_new • b =
        α₁ • ((1 - θ₁) • a + θ₁ • b) + α₂ • ((1 - θ₂) • a + θ₂ • b) := by
      ext i; simp only [θ_new, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination -(a i) * hα_sum
    rw [hstep1, hpt1, hpt2]
    have hstep2 : (1 - s) • v + s • p = (1 - s * τ) • v + (s * τ) • z := by
      rw [← hpt_vz]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [← hstep2, ← hpt_u]
    have hd1 : orient a b u₁ - orient a b v ≠ 0 := by linarith
    have hd2 : orient a b u₂ - orient a b v ≠ 0 := by linarith
    have hc1 : α₁ * (1 - orient a b u₁ / (orient a b u₁ - orient a b v)) = s * (1 - t) := by
      dsimp only [α₁]; field_simp [hd1, hvnz, hv_neg.ne]; ring
    have hc2 : α₂ * (1 - orient a b u₂ / (orient a b u₂ - orient a b v)) = s * t := by
      dsimp only [α₂]; field_simp [hd2, hvnz, hv_neg.ne]; ring
    have hc3 : α₁ * (orient a b u₁ / (orient a b u₁ - orient a b v)) +
        α₂ * (orient a b u₂ / (orient a b u₂ - orient a b v)) = 1 - s := by
      dsimp only [α₁, α₂, s]; field_simp [hd1, hd2, hvnz, hv_neg.ne, hden.ne']; rw [hp_val]; ring
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (u₁ i) * hc1 + (u₂ i) * hc2 + (v i) * hc3
  have hsτ_lt : s * τ < 1 := (mul_lt_of_lt_one_left hτ0 hs1).trans hτ1
  have hmem_vz : (1 - θ_new) • a + θ_new • b ∈ openSegment ℝ v z := by
    rw [hpt_eq, openSegment_eq_image]; exact ⟨s * τ, ⟨mul_pos hs0 hτ0, hsτ_lt⟩, rfl⟩
  have hsign_vz : orient a b v * orient a b z < 0 := mul_neg_of_neg_of_pos hv_neg hz_pos
  obtain ⟨hsc, hparam⟩ := segmentsCross_and_param_of_inter hgp ha hb hv hz hab hvz hsign_vz
    (by linarith) (by linarith) hmem_vz
  exact ⟨hz_pos, hsc, by simpa [hparam, θ₁] using hθ_gt, by simpa [hparam, θ₂] using hθ_lt⟩

/-- Symmetric counterpart of `rev_merge_up_crossing` for `.down` triangles `{u, v₁, v₂}`. -/
theorem rev_merge_down_crossing {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b u v₁ v₂ z : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ S) (hb : b ∈ S) (hu : u ∈ S) (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S) (hz : z ∈ S)
    (hab : a ≠ b) (hv₁₂ : v₁ ≠ v₂)
    (hu_pos : 0 < orient a b u) (h1_neg : orient a b v₁ < 0) (h2_neg : orient a b v₂ < 0)
    (h1a : orient u v₁ a < 0) (h1b : 0 < orient u v₁ b)
    (h2a : orient u v₂ a < 0) (h2b : 0 < orient u v₂ b)
    (hlt : crossParam a b u v₁ < crossParam a b u v₂)
    (hcross : SegmentsCross v₁ v₂ u z) :
    orient a b z < 0 ∧ SegmentsCross a b u z ∧
      edgeCrossParam a b s(u, v₁) < edgeCrossParam a b s(u, z) ∧
      edgeCrossParam a b s(u, z) < edgeCrossParam a b s(u, v₂) := by
  have huz : u ≠ z := by
    intro h; subst h
    rcases hcross.exists_inter with ⟨p, hp1, hp2⟩
    rw [openSegment_same, Set.mem_singleton_iff] at hp2; rw [hp2] at hp1
    have h0 : orient v₁ v₂ u = 0 :=
      orient_eq_zero_of_mem_convexHull_pair
        (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ v₁ v₂ hp1)
    exact (inAffineGeneralPosition_iff_orient_ne_zero _).mp hgp v₁ hv₁ v₂ hv₂ u hu hv₁₂
      (by rintro rfl; linarith) (by rintro rfl; linarith) h0
  rcases hcross.exists_inter with ⟨p, hp_v, hp_uz⟩
  rw [openSegment_eq_image] at hp_v hp_uz
  rcases hp_v with ⟨t, ⟨ht0, ht1⟩, hpt_v⟩
  rcases hp_uz with ⟨τ, ⟨hτ0, hτ1⟩, hpt_uz⟩
  dsimp only at hpt_v hpt_uz
  have hp_val : orient a b p = (1 - t) * orient a b v₁ + t * orient a b v₂ := by
    rw [← hpt_v, orient_affine_comb a b v₁ v₂ (1 - t) t (by ring)]
  have hp_neg : orient a b p < 0 := by
    rw [hp_val]
    exact add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr ht1) h1_neg)
      (mul_neg_of_pos_of_neg ht0 h2_neg)
  have hz_neg : orient a b z < 0 := by
    have hlin := orient_affine_comb a b u z (1 - τ) τ (by ring)
    rw [hpt_uz] at hlin
    have hpos : 0 < (1 - τ) * orient a b u := mul_pos (sub_pos.mpr hτ1) hu_pos
    exact neg_of_mul_neg_right (by linarith) hτ0.le
  let s := orient a b u / (orient a b u - orient a b p)
  have hden : 0 < orient a b u - orient a b p := by linarith
  have hs0 : 0 < s := div_pos hu_pos hden
  have hs1 : s < 1 := (div_lt_one hden).mpr (by linarith)
  have h1s := mul_neg_of_pos_of_neg hu_pos h1_neg
  have h1t := mul_neg_of_neg_of_pos h1a h1b
  have h2s := mul_neg_of_pos_of_neg hu_pos h2_neg
  have h2t := mul_neg_of_neg_of_pos h2a h2b
  obtain ⟨hθ1_0, _, _⟩ := crossParam_mem_openSegment h1s h1t
  obtain ⟨_, hθ2_1, _⟩ := crossParam_mem_openSegment h2s h2t
  have hpt1 := pt_crossParam_eq_uv h1t
  have hpt2 := pt_crossParam_eq_uv h2t
  let θ₁ := crossParam a b u v₁
  let θ₂ := crossParam a b u v₂
  let α₁ := s * (1 - t) * (orient a b u - orient a b v₁) / orient a b u
  let α₂ := s * t * (orient a b u - orient a b v₂) / orient a b u
  have hα1_pos : 0 < α₁ :=
    div_pos (mul_pos (mul_pos hs0 (sub_pos.mpr ht1)) (by linarith)) hu_pos
  have hα2_pos : 0 < α₂ := div_pos (mul_pos (mul_pos hs0 ht0) (by linarith)) hu_pos
  have hα_sum : α₁ + α₂ = 1 := by
    dsimp only [α₁, α₂, s]; field_simp [hden.ne', hu_pos.ne']; rw [hp_val]; ring
  let θ_new := α₁ * θ₁ + α₂ * θ₂
  have hθ_gt : θ₁ < θ_new := by
    have : θ_new - θ₁ = α₂ * (θ₂ - θ₁) := by dsimp only [θ_new]; linear_combination θ₁ * hα_sum
    linarith [mul_pos hα2_pos (sub_pos.mpr hlt)]
  have hθ_lt : θ_new < θ₂ := by
    have : θ₂ - θ_new = α₁ * (θ₂ - θ₁) := by dsimp only [θ_new]; linear_combination -θ₂ * hα_sum
    linarith [mul_pos hα1_pos (sub_pos.mpr hlt)]
  have hpt_eq : (1 - θ_new) • a + θ_new • b = (1 - s * τ) • u + (s * τ) • z := by
    have hstep1 : (1 - θ_new) • a + θ_new • b =
        α₁ • ((1 - θ₁) • a + θ₁ • b) + α₂ • ((1 - θ₂) • a + θ₂ • b) := by
      ext i; simp only [θ_new, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination -(a i) * hα_sum
    rw [hstep1, hpt1, hpt2]
    have hstep2 : (1 - s) • u + s • p = (1 - s * τ) • u + (s * τ) • z := by
      rw [← hpt_uz]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [← hstep2, ← hpt_v]
    have hd1 : orient a b u - orient a b v₁ ≠ 0 := by linarith
    have hd2 : orient a b u - orient a b v₂ ≠ 0 := by linarith
    have hc1 : α₁ * (orient a b u / (orient a b u - orient a b v₁)) = s * (1 - t) := by
      dsimp only [α₁]; field_simp [hd1, hu_pos.ne']
    have hc2 : α₂ * (orient a b u / (orient a b u - orient a b v₂)) = s * t := by
      dsimp only [α₂]; field_simp [hd2, hu_pos.ne']
    have hc3 : α₁ * (1 - orient a b u / (orient a b u - orient a b v₁)) +
        α₂ * (1 - orient a b u / (orient a b u - orient a b v₂)) = 1 - s := by
      dsimp only [α₁, α₂, s]; field_simp [hd1, hd2, hu_pos.ne', hden.ne']; rw [hp_val]; ring
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (v₁ i) * hc1 + (v₂ i) * hc2 + (u i) * hc3
  have hsτ_lt : s * τ < 1 := (mul_lt_of_lt_one_left hτ0 hs1).trans hτ1
  have hmem_uz : (1 - θ_new) • a + θ_new • b ∈ openSegment ℝ u z := by
    rw [hpt_eq, openSegment_eq_image]; exact ⟨s * τ, ⟨mul_pos hs0 hτ0, hsτ_lt⟩, rfl⟩
  have hsign_uz : orient a b u * orient a b z < 0 := mul_neg_of_pos_of_neg hu_pos hz_neg
  obtain ⟨hsc, hparam⟩ := segmentsCross_and_param_of_inter hgp ha hb hu hz hab huz hsign_uz
    (by linarith) (by linarith) hmem_uz
  exact ⟨hz_neg, hsc, by simpa [hparam, θ₁] using hθ_gt, by simpa [hparam, θ₂] using hθ_lt⟩

/-- Flipping a crossing edge `u v` separating `w₁` (`0 < orient a b w₁`) and `w₂`
(`orient a b w₂ < 0`) yields a new crossing edge `w₁ w₂` strictly between `s(w₁, v)` and
`s(u, w₂)`. -/
theorem swap_up_down_crossing {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b u v w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ S) (hb : b ∈ S) (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S) (hab : a ≠ b)
    (hu_pos : 0 < orient a b u) (hv_neg : orient a b v < 0)
    (hw1_pos : 0 < orient a b w₁) (hw2_neg : orient a b w₂ < 0)
    (h1a : orient w₁ v a < 0) (h1b : 0 < orient w₁ v b)
    (hma : orient u v a < 0) (hmb : 0 < orient u v b)
    (h2a : orient u w₂ a < 0) (h2b : 0 < orient u w₂ b)
    (hlt1 : crossParam a b w₁ v < crossParam a b u v)
    (hlt2 : crossParam a b u v < crossParam a b u w₂)
    (hcross : SegmentsCross u v w₁ w₂) :
    SegmentsCross a b w₁ w₂ ∧
      edgeCrossParam a b s(w₁, v) < edgeCrossParam a b s(w₁, w₂) ∧
      edgeCrossParam a b s(w₁, w₂) < edgeCrossParam a b s(u, w₂) := by
  have hw12 : w₁ ≠ w₂ := by rintro rfl; linarith
  rcases hcross.exists_inter with ⟨p, hp_uv, hp_w⟩
  rw [openSegment_eq_image] at hp_uv hp_w
  rcases hp_uv with ⟨t, ⟨ht0, ht1⟩, hpt_uv⟩
  rcases hp_w with ⟨τ, ⟨hτ0, hτ1⟩, hpt_w⟩
  dsimp only at hpt_uv hpt_w
  have h1s := mul_neg_of_pos_of_neg hw1_pos hv_neg
  have h1t := mul_neg_of_neg_of_pos h1a h1b
  have hms := mul_neg_of_pos_of_neg hu_pos hv_neg
  have hmt := mul_neg_of_neg_of_pos hma hmb
  have h2s := mul_neg_of_pos_of_neg hu_pos hw2_neg
  have h2t := mul_neg_of_neg_of_pos h2a h2b
  obtain ⟨hθ1_0, _, _⟩ := crossParam_mem_openSegment h1s h1t
  obtain ⟨hθm_0, hθm_1, _⟩ := crossParam_mem_openSegment hms hmt
  obtain ⟨_, hθ2_1, _⟩ := crossParam_mem_openSegment h2s h2t
  have hpt1 := pt_crossParam_eq_uv h1t
  have hptm := pt_crossParam_eq_uv hmt
  have hpt2 := pt_crossParam_eq_uv h2t
  have hsign_w : orient a b w₁ * orient a b w₂ < 0 := mul_neg_of_pos_of_neg hw1_pos hw2_neg
  have hp_val : orient a b p = (1 - t) * orient a b u + t * orient a b v := by
    rw [← hpt_uv, orient_affine_comb a b u v (1 - t) t (by ring)]
  rcases lt_trichotomy (orient a b p) 0 with hp_neg | hp_zero | hp_pos
  · let s := orient a b w₁ / (orient a b w₁ - orient a b p)
    have hden : 0 < orient a b w₁ - orient a b p := by linarith
    have hs0 : 0 < s := div_pos hw1_pos hden
    have hs1 : s < 1 := (div_lt_one hden).mpr (by linarith)
    let θ₁ := crossParam a b w₁ v
    let θm := crossParam a b u v
    let α₁ := (1 - s) * (orient a b w₁ - orient a b v) / (-orient a b v)
    let α₂ := s * (1 - t) * (orient a b u - orient a b v) / (-orient a b v)
    have hα1_pos : 0 < α₁ := div_pos (mul_pos (sub_pos.mpr hs1) (by linarith)) (by linarith)
    have hα2_pos : 0 < α₂ :=
      div_pos (mul_pos (mul_pos hs0 (sub_pos.mpr ht1)) (by linarith)) (by linarith)
    have hvnz : -orient a b v ≠ 0 := by linarith
    have hα_sum : α₁ + α₂ = 1 := by
      dsimp only [α₁, α₂, s]; field_simp [hden.ne', hvnz, hv_neg.ne]; rw [hp_val]; ring
    let θ_new := α₁ * θ₁ + α₂ * θm
    have hθ_gt : θ₁ < θ_new := by
      have : θ_new - θ₁ = α₂ * (θm - θ₁) := by dsimp only [θ_new]; linear_combination θ₁ * hα_sum
      linarith [mul_pos hα2_pos (sub_pos.mpr hlt1)]
    have hθ_lt : θ_new < θm := by
      have : θm - θ_new = α₁ * (θm - θ₁) := by dsimp only [θ_new]; linear_combination -θm * hα_sum
      linarith [mul_pos hα1_pos (sub_pos.mpr hlt1)]
    have hpt_eq : (1 - θ_new) • a + θ_new • b = (1 - s * τ) • w₁ + (s * τ) • w₂ := by
      have hstep1 : (1 - θ_new) • a + θ_new • b =
          α₁ • ((1 - θ₁) • a + θ₁ • b) + α₂ • ((1 - θm) • a + θm • b) := by
        ext i; simp only [θ_new, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination -(a i) * hα_sum
      rw [hstep1, hpt1, hptm]
      have hstep2 : (1 - s) • w₁ + s • p = (1 - s * τ) • w₁ + (s * τ) • w₂ := by
        rw [← hpt_w]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [← hstep2, ← hpt_uv]
      have hd1 : orient a b w₁ - orient a b v ≠ 0 := by linarith
      have hdm : orient a b u - orient a b v ≠ 0 := by linarith
      have hc1 : α₁ * (1 - orient a b w₁ / (orient a b w₁ - orient a b v)) = 1 - s := by
        dsimp only [α₁]; field_simp [hd1, hvnz, hv_neg.ne]; ring
      have hc2 : α₂ * (1 - orient a b u / (orient a b u - orient a b v)) = s * (1 - t) := by
        dsimp only [α₂]; field_simp [hdm, hvnz, hv_neg.ne]; ring
      have hc3 : α₁ * (orient a b w₁ / (orient a b w₁ - orient a b v)) +
          α₂ * (orient a b u / (orient a b u - orient a b v)) = s * t := by
        dsimp only [α₁, α₂, s]; field_simp [hd1, hdm, hvnz, hv_neg.ne, hden.ne']; rw [hp_val]; ring
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (w₁ i) * hc1 + (u i) * hc2 + (v i) * hc3
    have hsτ_lt : s * τ < 1 := (mul_lt_of_lt_one_left hτ0 hs1).trans hτ1
    have hmem_w : (1 - θ_new) • a + θ_new • b ∈ openSegment ℝ w₁ w₂ := by
      rw [hpt_eq, openSegment_eq_image]; exact ⟨s * τ, ⟨mul_pos hs0 hτ0, hsτ_lt⟩, rfl⟩
    obtain ⟨hsc, hparam⟩ := segmentsCross_and_param_of_inter hgp ha hb hw₁ hw₂ hab hw12 hsign_w
      (by linarith) (by linarith) hmem_w
    exact ⟨hsc, by simpa [hparam, θ₁] using hθ_gt, by simpa [hparam] using hθ_lt.trans hlt2⟩
  · have ht_eq : t = orient a b u / (orient a b u - orient a b v) := by
      have hd : orient a b u - orient a b v ≠ 0 := by linarith
      rw [eq_div_iff hd]; linarith
    have hp_eq : (1 - crossParam a b u v) • a + crossParam a b u v • b = p := by
      rw [hptm, ← hpt_uv, ht_eq]
    have hmem_w : (1 - crossParam a b u v) • a + crossParam a b u v • b ∈ openSegment ℝ w₁ w₂ := by
      rw [hp_eq, openSegment_eq_image]; exact ⟨τ, ⟨hτ0, hτ1⟩, hpt_w⟩
    obtain ⟨hsc, hparam⟩ := segmentsCross_and_param_of_inter hgp ha hb hw₁ hw₂ hab hw12 hsign_w
      hθm_0 hθm_1 hmem_w
    exact ⟨hsc, by simpa [hparam] using hlt1, by simpa [hparam] using hlt2⟩
  · let s := orient a b p / (orient a b p - orient a b w₂)
    have hden : 0 < orient a b p - orient a b w₂ := by linarith
    have hs0 : 0 < s := div_pos hp_pos hden
    have hs1 : s < 1 := (div_lt_one hden).mpr (by linarith)
    let θm := crossParam a b u v
    let θ₂ := crossParam a b u w₂
    let α₁ := (1 - s) * t * (orient a b u - orient a b v) / orient a b u
    let α₂ := s * (orient a b u - orient a b w₂) / orient a b u
    have hα1_pos : 0 < α₁ :=
      div_pos (mul_pos (mul_pos (sub_pos.mpr hs1) ht0) (by linarith)) hu_pos
    have hα2_pos : 0 < α₂ := div_pos (mul_pos hs0 (by linarith)) hu_pos
    have hα_sum : α₁ + α₂ = 1 := by
      dsimp only [α₁, α₂, s]; field_simp [hden.ne', hu_pos.ne']; rw [hp_val]; ring
    let θ_new := α₁ * θm + α₂ * θ₂
    have hθ_gt : θm < θ_new := by
      have : θ_new - θm = α₂ * (θ₂ - θm) := by dsimp only [θ_new]; linear_combination θm * hα_sum
      linarith [mul_pos hα2_pos (sub_pos.mpr hlt2)]
    have hθ_lt : θ_new < θ₂ := by
      have : θ₂ - θ_new = α₁ * (θ₂ - θm) := by dsimp only [θ_new]; linear_combination -θ₂ * hα_sum
      linarith [mul_pos hα1_pos (sub_pos.mpr hlt2)]
    have hpt_eq : (1 - θ_new) • a + θ_new • b =
        (1 - (τ + s * (1 - τ))) • w₁ + (τ + s * (1 - τ)) • w₂ := by
      have hstep1 : (1 - θ_new) • a + θ_new • b =
          α₁ • ((1 - θm) • a + θm • b) + α₂ • ((1 - θ₂) • a + θ₂ • b) := by
        ext i; simp only [θ_new, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination -(a i) * hα_sum
      rw [hstep1, hptm, hpt2]
      have hstep2 : (1 - s) • p + s • w₂ =
          (1 - (τ + s * (1 - τ))) • w₁ + (τ + s * (1 - τ)) • w₂ := by
        rw [← hpt_w]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [← hstep2, ← hpt_uv]
      have hdm : orient a b u - orient a b v ≠ 0 := by linarith
      have hd2 : orient a b u - orient a b w₂ ≠ 0 := by linarith
      have hc1 : α₁ * (orient a b u / (orient a b u - orient a b v)) = (1 - s) * t := by
        dsimp only [α₁]; field_simp [hdm, hu_pos.ne']
      have hc2 : α₂ * (orient a b u / (orient a b u - orient a b w₂)) = s := by
        dsimp only [α₂]; field_simp [hd2, hu_pos.ne']
      have hc3 : α₁ * (1 - orient a b u / (orient a b u - orient a b v)) +
          α₂ * (1 - orient a b u / (orient a b u - orient a b w₂)) = (1 - s) * (1 - t) := by
        dsimp only [α₁, α₂, s]; field_simp [hdm, hd2, hu_pos.ne', hden.ne']; rw [hp_val]; ring
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (v i) * hc1 + (w₂ i) * hc2 + (u i) * hc3
    have hτs0 : 0 < τ + s * (1 - τ) := add_pos hτ0 (mul_pos hs0 (sub_pos.mpr hτ1))
    have hτs1 : τ + s * (1 - τ) < 1 := by
      have := mul_lt_of_lt_one_left (sub_pos.mpr hτ1) hs1; linarith
    have hmem_w : (1 - θ_new) • a + θ_new • b ∈ openSegment ℝ w₁ w₂ := by
      rw [hpt_eq, openSegment_eq_image]; exact ⟨τ + s * (1 - τ), ⟨hτs0, hτs1⟩, rfl⟩
    obtain ⟨hsc, hparam⟩ := segmentsCross_and_param_of_inter hgp ha hb hw₁ hw₂ hab hw12 hsign_w
      (by linarith) (by linarith) hmem_w
    exact ⟨hsc, by simpa [hparam] using hlt1.trans hθ_gt, by simpa [hparam, θ₂] using hθ_lt⟩

/-- Vertical reflection `(x, y) ↦ (x, -y)` in `ℝ²`, reversing all orientations while preserving
crossing parameters and segment intersections. -/
private def reflectY (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p 0 else -p 1)

private lemma reflectY_involutive (p : EuclideanSpace ℝ (Fin 2)) : reflectY (reflectY p) = p := by
  ext i; fin_cases i <;> simp [reflectY]

private lemma reflectY_injective : Function.Injective reflectY :=
  Function.LeftInverse.injective reflectY_involutive

private lemma reflectY_affine (p q : EuclideanSpace ℝ (Fin 2)) (α β : ℝ) :
    reflectY (α • p + β • q) = α • reflectY p + β • reflectY q := by
  ext i; fin_cases i <;> simp [reflectY]; ring

private lemma orient_reflectY (p q r : EuclideanSpace ℝ (Fin 2)) :
    orient (reflectY p) (reflectY q) (reflectY r) = -orient p q r := by
  simp only [orient_eq, reflectY]; norm_num; ring

private lemma segmentsCross_reflectY {p q r s : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsCross p q r s) :
    SegmentsCross (reflectY p) (reflectY q) (reflectY r) (reflectY s) := by
  have hne : s(reflectY p, reflectY q) ≠ s(reflectY r, reflectY s) := by
    intro heq; apply h.ne_pair
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [reflectY_injective h1, reflectY_injective h2]
    · rw [reflectY_injective h1, reflectY_injective h2, Sym2.eq_swap]
  rcases h.exists_inter with ⟨z, hz1, hz2⟩
  rw [openSegment_eq_image] at hz1 hz2
  rcases hz1 with ⟨t₁, ht1, rfl⟩; rcases hz2 with ⟨t₂, ht2, hzt⟩
  dsimp only at hzt
  refine segmentsCross_intro hne ⟨reflectY ((1 - t₁) • p + t₁ • q), ?_, ?_⟩
  · rw [openSegment_eq_image]; exact ⟨t₁, ht1, (reflectY_affine p q (1 - t₁) t₁).symm⟩
  · rw [openSegment_eq_image]; exact ⟨t₂, ht2, by dsimp only; rw [← reflectY_affine, hzt]⟩

private lemma crossParam_reflectY {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h1 : orient a b c * orient a b d < 0) (h2 : orient c d a * orient c d b < 0) :
    crossParam (reflectY a) (reflectY b) (reflectY c) (reflectY d) = crossParam a b c d := by
  obtain ⟨_, _, hmem⟩ := crossParam_mem_openSegment h1 h2
  have h0 : orient c d ((1 - crossParam a b c d) • a + crossParam a b c d • b) = 0 :=
    orient_eq_zero_of_mem_convexHull_pair
      (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ c d hmem)
  have h0' : orient (reflectY c) (reflectY d)
      ((1 - crossParam a b c d) • reflectY a + crossParam a b c d • reflectY b) = 0 := by
    rw [← reflectY_affine, orient_reflectY, h0, neg_zero]
  have h2' : orient (reflectY c) (reflectY d) (reflectY a) *
      orient (reflectY c) (reflectY d) (reflectY b) < 0 := by
    rw [orient_reflectY, orient_reflectY]; linarith
  exact (eq_crossParam_of_orient_zero h2' h0').symm

/-- Symmetric counterpart of `swap_up_down_crossing` for `.down` followed by `.up`, obtained via
vertical reflection `reflectY`. -/
theorem swap_down_up_crossing {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b u v w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ S) (hb : b ∈ S) (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S) (hab : a ≠ b)
    (hu_pos : 0 < orient a b u) (hv_neg : orient a b v < 0)
    (hw1_neg : orient a b w₁ < 0) (hw2_pos : 0 < orient a b w₂)
    (h1a : orient u w₁ a < 0) (h1b : 0 < orient u w₁ b)
    (hma : orient u v a < 0) (hmb : 0 < orient u v b)
    (h2a : orient w₂ v a < 0) (h2b : 0 < orient w₂ v b)
    (hlt1 : crossParam a b u w₁ < crossParam a b u v)
    (hlt2 : crossParam a b u v < crossParam a b w₂ v)
    (hcross : SegmentsCross u v w₁ w₂) :
    SegmentsCross a b w₁ w₂ ∧
      edgeCrossParam a b s(u, w₁) < edgeCrossParam a b s(w₁, w₂) ∧
      edgeCrossParam a b s(w₁, w₂) < edgeCrossParam a b s(w₂, v) := by
  classical
  let S' := S.image reflectY
  have hgp' : EuclideanSpace.InAffineGeneralPosition (S' : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [inAffineGeneralPosition_iff_orient_ne_zero]
    intro p hp q hq r hr hpq hpr hqr h0
    simp only [S', Finset.coe_image, Set.mem_image] at hp hq hr
    rcases hp with ⟨p', hp', rfl⟩; rcases hq with ⟨q', hq', rfl⟩; rcases hr with ⟨r', hr', rfl⟩
    rw [orient_reflectY, neg_eq_zero] at h0
    exact (inAffineGeneralPosition_iff_orient_ne_zero _).mp hgp p' hp' q' hq' r' hr'
      (fun h ↦ hpq (congrArg reflectY h)) (fun h ↦ hpr (congrArg reflectY h))
      (fun h ↦ hqr (congrArg reflectY h)) h0
  have hcp1 := crossParam_reflectY (mul_neg_of_pos_of_neg hu_pos hw1_neg)
    (mul_neg_of_neg_of_pos h1a h1b)
  have hcpm := crossParam_reflectY (mul_neg_of_pos_of_neg hu_pos hv_neg)
    (mul_neg_of_neg_of_pos hma hmb)
  have hcp2 := crossParam_reflectY (mul_neg_of_pos_of_neg hw2_pos hv_neg)
    (mul_neg_of_neg_of_pos h2a h2b)
  obtain ⟨hcr', hgt', hlt'⟩ := swap_up_down_crossing hgp'
    (Finset.mem_image_of_mem reflectY ha) (Finset.mem_image_of_mem reflectY hb)
    (Finset.mem_image_of_mem reflectY hw₁) (Finset.mem_image_of_mem reflectY hw₂)
    (fun h ↦ hab (reflectY_injective h))
    (by rw [orient_reflectY]; linarith) (by rw [orient_reflectY]; linarith)
    (by rw [orient_reflectY]; linarith) (by rw [orient_reflectY]; linarith)
    (by rw [orient_swap_12, orient_reflectY]; linarith)
    (by rw [orient_swap_12, orient_reflectY]; linarith)
    (by rw [orient_swap_12, orient_reflectY]; linarith)
    (by rw [orient_swap_12, orient_reflectY]; linarith)
    (by rw [orient_swap_12, orient_reflectY]; linarith)
    (by rw [orient_swap_12, orient_reflectY]; linarith)
    (by rw [crossParam_swap_right (c := reflectY u) (d := reflectY w₁),
          crossParam_swap_right (c := reflectY u) (d := reflectY v), hcp1, hcpm]; exact hlt1)
    (by rw [crossParam_swap_right (c := reflectY u) (d := reflectY v),
          crossParam_swap_right (c := reflectY w₂) (d := reflectY v), hcpm, hcp2]; exact hlt2)
    (segmentsCross_reflectY hcross.swap_left)
  have hcr : SegmentsCross a b w₁ w₂ := by
    have := segmentsCross_reflectY hcr'
    rwa [reflectY_involutive, reflectY_involutive, reflectY_involutive, reflectY_involutive] at this
  have hw12 : w₁ ≠ w₂ := by rintro rfl; linarith
  obtain ⟨hw_or1, hw_or2⟩ := (segmentsCross_iff_orient hgp ha hb hw₁ hw₂ hab hw12).mp hcr
  have hcpw := crossParam_reflectY hw_or1 hw_or2
  simp only [edgeCrossParam_mk] at hgt' hlt' ⊢
  rw [crossParam_swap_right (c := reflectY u) (d := reflectY w₁), hcp1, hcpw] at hgt'
  rw [crossParam_swap_right (c := reflectY w₂) (d := reflectY v), hcpw, hcp2] at hlt'
  exact ⟨hcr, hgt', hlt'⟩

/-! ### Open-Interval Filtering and Anchor Splitting -/

/-- Edges of `T'.crossingSeq a b` with crossing parameter strictly inside `(θ₁, θ₂)`. -/
noncomputable def crossingSeqBetween {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T' : PlanarTriangulation S) (a b : EuclideanSpace ℝ (Fin 2)) (θ₁ θ₂ : ℝ) :
    List (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (T'.crossingSeq a b).filter
    (fun e ↦ decide (θ₁ < edgeCrossParam a b e ∧ edgeCrossParam a b e < θ₂))

theorem mem_crossingSeqBetween_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T' : PlanarTriangulation S} {a b : EuclideanSpace ℝ (Fin 2)} {θ₁ θ₂ : ℝ}
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    e ∈ crossingSeqBetween T' a b θ₁ θ₂ ↔
      e ∈ T'.crossingEdges s(a, b) ∧ θ₁ < edgeCrossParam a b e ∧ edgeCrossParam a b e < θ₂ := by
  classical
  simp [crossingSeqBetween, T'.mem_crossingSeq_iff]

theorem crossingSeqBetween_eq_nil {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T' : PlanarTriangulation S} {a b : EuclideanSpace ℝ (Fin 2)} {θ₁ θ₂ : ℝ}
    (h : ∀ e ∈ T'.crossingEdges s(a, b),
      ¬ (θ₁ < edgeCrossParam a b e ∧ edgeCrossParam a b e < θ₂)) :
    crossingSeqBetween T' a b θ₁ θ₂ = [] := by
  classical
  unfold crossingSeqBetween
  rw [List.filter_eq_nil_iff]
  intro e he
  simp only [decide_eq_true_eq]
  exact h e ((T'.mem_crossingSeq_iff).mp he)

theorem crossingSeqBetween_eq_singleton {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T' : PlanarTriangulation S} {a b : EuclideanSpace ℝ (Fin 2)} {θ₁ θ₂ : ℝ}
    {e_star : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (he_star : e_star ∈ T'.crossingEdges s(a, b))
    (hgt : θ₁ < edgeCrossParam a b e_star) (hlt : edgeCrossParam a b e_star < θ₂)
    (huniq : ∀ e ∈ T'.crossingEdges s(a, b),
      θ₁ < edgeCrossParam a b e → edgeCrossParam a b e < θ₂ → e = e_star) :
    crossingSeqBetween T' a b θ₁ θ₂ = [e_star] := by
  classical
  have hnd : (crossingSeqBetween T' a b θ₁ θ₂).Nodup := (T'.crossingSeq_nodup a b).filter _
  have hmem : ∀ e, e ∈ crossingSeqBetween T' a b θ₁ θ₂ ↔ e = e_star := by
    intro e; rw [mem_crossingSeqBetween_iff]
    exact ⟨fun ⟨he, h1, h2⟩ ↦ huniq e he h1 h2, fun h ↦ h ▸ ⟨he_star, hgt, hlt⟩⟩
  cases h : crossingSeqBetween T' a b θ₁ θ₂ with
  | nil => have := (hmem e_star).mpr rfl; rw [h] at this; simp at this
  | cons x xs =>
    have hx : x = e_star := (hmem x).mp (by simp [h])
    subst hx
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hy : y = x := (hmem y).mp (by simp [h])
      rw [h, List.nodup_cons] at hnd
      exact absurd (by simp [hy]) hnd.1

/-- Two strictly increasing lists under `edgeCrossParam a b` with the same elements are equal. -/
theorem list_eq_of_pairwise_crossParam {a b : EuclideanSpace ℝ (Fin 2)}
    {A B : List (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hA : A.Pairwise (fun e₁ e₂ ↦ edgeCrossParam a b e₁ < edgeCrossParam a b e₂))
    (hB : B.Pairwise (fun e₁ e₂ ↦ edgeCrossParam a b e₁ < edgeCrossParam a b e₂))
    (hmem : ∀ e, e ∈ A ↔ e ∈ B) : A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons y ys => exfalso; exact absurd ((hmem y).mpr (by simp)) (by simp)
  | cons x xs ih =>
    cases B with
    | nil => exfalso; exact absurd ((hmem x).mp (by simp)) (by simp)
    | cons y ys =>
      rw [List.pairwise_cons] at hA hB
      have hxy : x = y := by
        by_contra hne
        exact lt_asymm
          (hA.1 y ((List.mem_cons.mp ((hmem y).mpr (by simp))).resolve_left (Ne.symm hne)))
          (hB.1 x ((List.mem_cons.mp ((hmem x).mp (by simp))).resolve_left hne))
      subst hxy; congr 1
      apply ih hA.2 hB.2
      intro e; constructor
      · intro he
        have hne : e ≠ x := fun h ↦ lt_irrefl _ (h ▸ hA.1 e he)
        exact (List.mem_cons.mp ((hmem e).mp (List.mem_cons_of_mem x he))).resolve_left hne
      · intro he
        have hne : e ≠ x := fun h ↦ lt_irrefl _ (h ▸ hB.1 e he)
        exact (List.mem_cons.mp ((hmem e).mpr (List.mem_cons_of_mem x he))).resolve_left hne

/-- Splitting `crossingSeqBetween T' a b θ_low 1` at an anchor edge `k ∈ T'.crossingEdges s(a, b)`
with `θ_low < edgeCrossParam a b k`. -/
theorem crossingSeqBetween_split_at {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T' : PlanarTriangulation S}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {θ_low : ℝ} {k : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (hk_mem : k ∈ T'.crossingEdges s(a, b)) (hk_gt : θ_low < edgeCrossParam a b k) :
    crossingSeqBetween T' a b θ_low 1 =
      crossingSeqBetween T' a b θ_low (edgeCrossParam a b k) ++
        k :: crossingSeqBetween T' a b (edgeCrossParam a b k) 1 := by
  classical
  have hk_lt1 : edgeCrossParam a b k < 1 := by
    rcases k with ⟨c, d⟩
    obtain ⟨h_in, h_cr⟩ := T'.mem_crossingEdges_iff.mp hk_mem
    obtain ⟨hcS, hdS, hcd⟩ := T'.endpoints_of_mem_edges h_in
    obtain ⟨h1, h2⟩ :=
      (segmentsCross_iff_orient hgp ha hb hcS hdS hab hcd).mp ((edgeCrosses_mk ..).mp h_cr)
    simpa using (crossParam_mem_openSegment h1 h2).2.1
  have hpw_all := T'.crossingSeq_pairwise_lt hgp ha hb hab
  have hpw_lhs : (crossingSeqBetween T' a b θ_low 1).Pairwise
      (fun e₁ e₂ ↦ edgeCrossParam a b e₁ < edgeCrossParam a b e₂) := hpw_all.filter _
  have hpw_rhs : (crossingSeqBetween T' a b θ_low (edgeCrossParam a b k) ++
      k :: crossingSeqBetween T' a b (edgeCrossParam a b k) 1).Pairwise
      (fun e₁ e₂ ↦ edgeCrossParam a b e₁ < edgeCrossParam a b e₂) := by
    rw [List.pairwise_append]
    refine ⟨hpw_all.filter _, ?_, ?_⟩
    · rw [List.pairwise_cons]
      exact ⟨fun e he ↦ (mem_crossingSeqBetween_iff.mp he).2.1, hpw_all.filter _⟩
    · intro e₁ he₁ e₂ he₂
      have h1 := (mem_crossingSeqBetween_iff.mp he₁).2.2
      rcases List.mem_cons.mp he₂ with rfl | he₂'
      · exact h1
      · exact h1.trans (mem_crossingSeqBetween_iff.mp he₂').2.1
  apply list_eq_of_pairwise_crossParam hpw_lhs hpw_rhs
  intro e
  simp only [List.mem_append, List.mem_cons, mem_crossingSeqBetween_iff]
  constructor
  · rintro ⟨he, h1, h2⟩
    rcases lt_trichotomy (edgeCrossParam a b e) (edgeCrossParam a b k) with h | h | h
    · exact Or.inl ⟨he, h1, h⟩
    · exact Or.inr (Or.inl (T'.edgeCrossParam_injOn_crossingEdges hgp ha hb hab he hk_mem h))
    · exact Or.inr (Or.inr ⟨he, h, h2⟩)
  · rintro (⟨he, h1, h2⟩ | rfl | ⟨he, h1, h2⟩)
    · exact ⟨he, h1, h2.trans hk_lt1⟩
    · exact ⟨hk_mem, hk_gt, hk_lt1⟩
    · exact ⟨he, hk_gt.trans h1, h2⟩

theorem crossingSeqBetween_zero_one {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T' : PlanarTriangulation S}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    crossingSeqBetween T' a b 0 1 = T'.crossingSeq a b := by
  classical
  unfold crossingSeqBetween
  rw [List.filter_eq_self]
  intro e he
  rw [decide_eq_true_eq]
  have he' := (T'.mem_crossingSeq_iff).mp he
  rcases e with ⟨c, d⟩
  obtain ⟨h_in, h_cr⟩ := T'.mem_crossingEdges_iff.mp he'
  obtain ⟨hcS, hdS, hcd⟩ := T'.endpoints_of_mem_edges h_in
  obtain ⟨h1, h2⟩ :=
    (segmentsCross_iff_orient hgp ha hb hcS hdS hab hcd).mp ((edgeCrosses_mk ..).mp h_cr)
  obtain ⟨h0, h1', _⟩ := crossParam_mem_openSegment h1 h2
  exact ⟨by simpa using h0, by simpa using h1'⟩

end Papers.arxiv_2603_21293
