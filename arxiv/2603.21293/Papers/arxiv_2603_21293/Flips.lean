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

public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2603_21293.Triangulation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Unit Flips, Parallel Flips, Flip Paths, Reconfiguration Instances, and Conjecture 3

This module formalizes unit flips, parallel flips, flip paths, flip distance, reconfiguration
instances, solutions, objective value (`main.tex:118-126`), and the Happy Edges Conjecture
(`\label{c:happy}`, `main.tex:250-252`).

## Main definitions

* `Papers.arxiv_2603_21293.IsUnitFlip`, `Papers.arxiv_2603_21293.IsParallelFlip`: unit and
  parallel flips (`main.tex:118-122`).
* `Papers.arxiv_2603_21293.FlipPath`, `Papers.arxiv_2603_21293.flipDist`,
  `Papers.arxiv_2603_21293.edgeInsertionDist`: parallel flip paths and minimum distances.
* `Papers.arxiv_2603_21293.ReconfigInstance`, `Papers.arxiv_2603_21293.ReconfigSolution`,
  `Papers.arxiv_2603_21293.ReconfigSolution.objectiveValue`: CG:SHOP 2026 reconfiguration
  instances and solutions (`main.tex:125-126`).
* `Papers.arxiv_2603_21293.HappyEdgesConjecture`: Conjecture 3.

## Main results

* `Papers.arxiv_2603_21293.isUnitFlip_iff_quad`: equivalence between edge-replacement and empty
  convex quadrilateral descriptions of a unit flip.
* `Papers.arxiv_2603_21293.IsParallelFlip.quad_of_removed`,
  `Papers.arxiv_2603_21293.IsParallelFlip.exists_removed_of_added`,
  `Papers.arxiv_2603_21293.IsParallelFlip.symm`: symmetry and quadrilateral decomposition of
  parallel flips.
* `Papers.arxiv_2603_21293.exists_parallelFlip_of_disjoint_quads`: constructive simultaneous
  flipping of triangle-disjoint empty convex quadrilaterals.
-/

public section

namespace Papers.arxiv_2603_21293

open EuclideanGeometry Set

/-! ### Unit Flips -/

/-- A **unit flip** (`main.tex:118-119`): replaces a single diagonal `e ∈ T.edges` by a crossing
diagonal `e' ∉ T.edges` to form `T'`. -/
@[expose] def IsUnitFlip {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T T' : PlanarTriangulation S) (e e' : Sym2 (EuclideanSpace ℝ (Fin 2))) : Prop :=
  e ∈ T.edges ∧ e' ∉ T.edges ∧ EdgeCrosses e e' ∧
    T'.edges = insert e' (T.edges.erase e)

/-- Symmetry of unit flips. -/
theorem IsUnitFlip.symm {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T T' : PlanarTriangulation S} {e e' : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (h : IsUnitFlip T T' e e') : IsUnitFlip T' T e' e := by
  classical
  rcases h with ⟨he, he', hcross, hed⟩
  have hne : e ≠ e' := fun h ↦ by subst h; exact not_edgeCrosses_self e hcross
  refine ⟨by rw [hed]; simp, ?_, hcross.symm, ?_⟩
  · rw [hed]; simp [hne]
  · ext f
    rw [hed]
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases hfe : f = e
    · subst hfe; simp [he, hne]
    · by_cases hfe' : f = e'
      · subst hfe'; simp [he', hne.symm]
      · simp [hfe, hfe']

private lemma mul_neg_of_mul_neg_of_mul_pos {a b c : ℝ}
    (hab : a * b < 0) (hbc : 0 < b * c) : a * c < 0 := by
  have hb : 0 < b ^ 2 := sq_pos_of_ne_zero (right_ne_zero_of_mul hab.ne)
  have hprod : (a * c) * b ^ 2 < 0 := by
    have : (a * c) * b ^ 2 = (a * b) * (b * c) := by ring
    rw [this]; exact mul_neg_of_neg_of_pos hab hbc
  nlinarith

private lemma mul_pos_of_mul_neg_of_mul_neg {a b c : ℝ}
    (hab : a * b < 0) (hac : a * c < 0) : 0 < b * c := by
  have ha : 0 < a ^ 2 := sq_pos_of_ne_zero (left_ne_zero_of_mul hab.ne)
  have hprod : 0 < (b * c) * a ^ 2 := by
    have : (b * c) * a ^ 2 = (a * b) * (a * c) := by ring
    rw [this]; exact mul_pos_of_neg_of_neg hab hac
  nlinarith

private lemma endpoint_eq_of_cross_and_tri_sides {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} {u v z p q : EuclideanSpace ℝ (Fin 2)}
    (hz_tri : ({u, v, z} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (huz : s(u, z) ∈ T'.edges) (hvz : s(v, z) ∈ T'.edges)
    (hpq_in : s(p, q) ∈ T'.edges) (hpq_cross : SegmentsCross u v p q)
    (hsame : 0 < orient u v z * orient u v p) :
    p = z := by
  by_contra hpz
  obtain ⟨hpS, hqS, hpq⟩ := T'.endpoints_of_mem_edges hpq_in
  have huS : u ∈ S := T.subset_pts _ hz_tri (by simp)
  have hvS : v ∈ S := T.subset_pts _ hz_tri (by simp)
  have hzS : z ∈ S := T.subset_pts _ hz_tri (by simp)
  have hne_z : orient u v z ≠ 0 := T.orient_ne_zero_of_mem_tris hz_tri
  have huv : u ≠ v := by rintro rfl; simp at hne_z
  obtain ⟨h_uvpq, h_pquv⟩ := (segmentsCross_iff_orient hgp huS hvS hpS hqS huv hpq).mp hpq_cross
  obtain ⟨hup, huq, hvp, hvq⟩ :=
    disjoint_endpoints_of_segmentsCross hgp huS hvS hpS hqS huv hpq hpq_cross
  have hp_not : p ∉ convexHull ℝ ({u, v, z} : Set (EuclideanSpace ℝ (Fin 2))) := fun hm ↦ by
    have := T.empty_tri _ hz_tri p hpS (by simpa using hm)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact hup rfl
    · exact hvp rfl
    · exact hpz rfl
  have hqz : q ≠ z := by rintro rfl; nlinarith
  have hne_pqz : orient p q z ≠ 0 :=
    (inAffineGeneralPosition_iff_orient_ne_zero _).mp hgp p hpS q hqS z hzS hpq hpz hqz
  rcases hpq_cross.exists_inter with ⟨w, hw1, hw2⟩
  rw [openSegment_eq_image] at hw1 hw2
  rcases hw1 with ⟨r, ⟨hr0, hr1⟩, hrw⟩
  rcases hw2 with ⟨s, ⟨hs0, hs1⟩, hsw⟩
  have heq_w : (1 - s) • p + s • q = (1 - r) • u + r • v := hsw.trans hrw.symm
  have hplucker :
      orient p q u * orient v z p + orient p q v * orient z u p +
        orient p q z * orient u v p = 0 := by
    simp only [orient_eq]; ring
  rcases lt_or_gt_of_ne hne_z with hzneg | hzpos
  · have hp_neg : orient u v p < 0 := by nlinarith
    have hfail : 0 < orient v z p ∨ 0 < orient z u p := by
      by_contra h; push Not at h
      exact hp_not ((mem_convexHull_triple_iff_orient hne_z).mpr
        (Or.inr ⟨hzneg, h.1, h.2, hp_neg.le⟩))
    have hw_vz : orient v z ((1 - s) • p + s • q) < 0 := by
      rw [heq_w, orient_affine_comb v z u v (1 - r) r (by ring), orient_self_13, mul_zero,
        add_zero, orient_cyclic, orient_cyclic]; nlinarith
    have hw_zu : orient z u ((1 - s) • p + s • q) < 0 := by
      rw [heq_w, orient_affine_comb z u u v (1 - r) r (by ring), orient_self_23, mul_zero,
        zero_add, orient_cyclic]; nlinarith
    rcases hfail with hvz_pos | hzu_pos
    · by_cases hside_v : orient p q v * orient p q z < 0
      · have hq_vz : orient v z q < 0 := by
          rw [orient_affine_comb v z p q (1 - s) s (by ring)] at hw_vz; nlinarith
        exact T'.edges_noncrossing hpq_in hvz
          ((edgeCrosses_mk ..).mpr
            (segmentsCross_of_orient hside_v (mul_neg_of_pos_of_neg hvz_pos hq_vz)))
      · have hside_u : orient p q u * orient p q z < 0 := by
          have h0 : 0 < orient p q v * orient p q z :=
            lt_of_le_of_ne (not_lt.mp hside_v)
              (mul_ne_zero (right_ne_zero_of_mul h_pquv.ne) hne_pqz).symm
          exact mul_neg_of_mul_neg_of_mul_pos h_pquv h0
        have hzu_pos' : 0 < orient z u p := by
          rcases lt_or_gt_of_ne (left_ne_zero_of_mul h_pquv.ne) with hu_neg | hu_pos
          · have hv_pos : 0 < orient p q v := pos_of_mul_neg_right h_pquv hu_neg.le
            have hz_pos' : 0 < orient p q z := pos_of_mul_neg_right hside_u hu_neg.le
            have h1 := mul_neg_of_neg_of_pos hu_neg hvz_pos
            have h2 := mul_neg_of_pos_of_neg hz_pos' hp_neg
            exact pos_of_mul_pos_right (by linarith [hplucker] : 0 < orient p q v * orient z u p)
              hv_pos.le
          · have hv_neg : orient p q v < 0 := neg_of_mul_neg_right h_pquv hu_pos.le
            have hz_neg' : orient p q z < 0 := neg_of_mul_neg_right hside_u hu_pos.le
            have h1 := mul_pos hu_pos hvz_pos
            have h2 := mul_pos_of_neg_of_neg hz_neg' hp_neg
            exact pos_of_mul_neg_right (by linarith [hplucker] : orient p q v * orient z u p < 0)
              hv_neg.le
        have hq_zu : orient z u q < 0 := by
          rw [orient_affine_comb z u p q (1 - s) s (by ring)] at hw_zu
          have h1 : 0 < (1 - s) * orient z u p := mul_pos (by linarith) hzu_pos'
          exact neg_of_mul_neg_right (by linarith : s * orient z u q < 0) hs0.le
        have h_uz : orient u z p * orient u z q < 0 := by
          rw [orient_swap_12 z u p, orient_swap_12 z u q]
          exact mul_neg_of_neg_of_pos (neg_neg_of_pos hzu_pos') (neg_pos_of_neg hq_zu)
        exact T'.edges_noncrossing hpq_in huz
          ((edgeCrosses_mk ..).mpr (segmentsCross_of_orient hside_u h_uz))
    · by_cases hside_u : orient p q u * orient p q z < 0
      · have hq_zu : orient z u q < 0 := by
          rw [orient_affine_comb z u p q (1 - s) s (by ring)] at hw_zu
          have h1 : 0 < (1 - s) * orient z u p := mul_pos (by linarith) hzu_pos
          exact neg_of_mul_neg_right (by linarith : s * orient z u q < 0) hs0.le
        have h_uz : orient u z p * orient u z q < 0 := by
          rw [orient_swap_12 z u p, orient_swap_12 z u q]
          exact mul_neg_of_neg_of_pos (neg_neg_of_pos hzu_pos) (neg_pos_of_neg hq_zu)
        exact T'.edges_noncrossing hpq_in huz
          ((edgeCrosses_mk ..).mpr (segmentsCross_of_orient hside_u h_uz))
      · have hside_v : orient p q v * orient p q z < 0 := by
          have h0 : 0 < orient p q u * orient p q z :=
            lt_of_le_of_ne (not_lt.mp hside_u)
              (mul_ne_zero (left_ne_zero_of_mul h_pquv.ne) hne_pqz).symm
          exact mul_neg_of_mul_neg_of_mul_pos (by rwa [mul_comm]) h0
        have hvz_pos' : 0 < orient v z p := by
          rcases lt_or_gt_of_ne (left_ne_zero_of_mul h_pquv.ne) with hu_neg | hu_pos
          · have hv_pos : 0 < orient p q v := pos_of_mul_neg_right h_pquv hu_neg.le
            have hz_neg' : orient p q z < 0 := neg_of_mul_neg_right hside_v hv_pos.le
            have h1 := mul_pos hv_pos hzu_pos
            have h2 := mul_pos_of_neg_of_neg hz_neg' hp_neg
            exact pos_of_mul_neg_right (by linarith [hplucker] : orient p q u * orient v z p < 0)
              hu_neg.le
          · have hv_neg : orient p q v < 0 := neg_of_mul_neg_right h_pquv hu_pos.le
            have hz_pos' : 0 < orient p q z := pos_of_mul_neg_right hside_v hv_neg.le
            have h1 := mul_neg_of_neg_of_pos hv_neg hzu_pos
            have h2 := mul_neg_of_pos_of_neg hz_pos' hp_neg
            exact pos_of_mul_pos_right (by linarith [hplucker] : 0 < orient p q u * orient v z p)
              hu_pos.le
        have hq_vz : orient v z q < 0 := by
          rw [orient_affine_comb v z p q (1 - s) s (by ring)] at hw_vz
          have h1 : 0 < (1 - s) * orient v z p := mul_pos (by linarith) hvz_pos'
          exact neg_of_mul_neg_right (by linarith : s * orient v z q < 0) hs0.le
        exact T'.edges_noncrossing hpq_in hvz
          ((edgeCrosses_mk ..).mpr
            (segmentsCross_of_orient hside_v (mul_neg_of_pos_of_neg hvz_pos' hq_vz)))
  · have hp_pos : 0 < orient u v p := pos_of_mul_pos_right hsame hzpos.le
    have hfail : orient v z p < 0 ∨ orient z u p < 0 := by
      by_contra h; push Not at h
      exact hp_not ((mem_convexHull_triple_iff_orient hne_z).mpr
        (Or.inl ⟨hzpos, h.1, h.2, hp_pos.le⟩))
    have hw_vz : 0 < orient v z ((1 - s) • p + s • q) := by
      rw [heq_w, orient_affine_comb v z u v (1 - r) r (by ring), orient_self_13, mul_zero,
        add_zero, orient_cyclic, orient_cyclic]
      exact mul_pos (by linarith) hzpos
    have hw_zu : 0 < orient z u ((1 - s) • p + s • q) := by
      rw [heq_w, orient_affine_comb z u u v (1 - r) r (by ring), orient_self_23, mul_zero,
        zero_add, orient_cyclic]
      exact mul_pos hr0 hzpos
    rcases hfail with hvz_neg | hzu_neg
    · by_cases hside_v : orient p q v * orient p q z < 0
      · have hq_vz : 0 < orient v z q := by
          rw [orient_affine_comb v z p q (1 - s) s (by ring)] at hw_vz
          have h1 : (1 - s) * orient v z p < 0 := mul_neg_of_pos_of_neg (by linarith) hvz_neg
          exact pos_of_mul_pos_right (by linarith : 0 < s * orient v z q) hs0.le
        exact T'.edges_noncrossing hpq_in hvz
          ((edgeCrosses_mk ..).mpr
            (segmentsCross_of_orient hside_v (mul_neg_of_neg_of_pos hvz_neg hq_vz)))
      · have hside_u : orient p q u * orient p q z < 0 := by
          have h0 : 0 < orient p q v * orient p q z :=
            lt_of_le_of_ne (not_lt.mp hside_v)
              (mul_ne_zero (right_ne_zero_of_mul h_pquv.ne) hne_pqz).symm
          exact mul_neg_of_mul_neg_of_mul_pos h_pquv h0
        have hzu_neg' : orient z u p < 0 := by
          rcases lt_or_gt_of_ne (left_ne_zero_of_mul h_pquv.ne) with hu_neg | hu_pos
          · have hv_pos : 0 < orient p q v := pos_of_mul_neg_right h_pquv hu_neg.le
            have hz_pos' : 0 < orient p q z := pos_of_mul_neg_right hside_u hu_neg.le
            have h1 := mul_pos_of_neg_of_neg hu_neg hvz_neg
            have h2 := mul_pos hz_pos' hp_pos
            exact neg_of_mul_neg_right (by linarith [hplucker] : orient p q v * orient z u p < 0)
              hv_pos.le
          · have hv_neg : orient p q v < 0 := neg_of_mul_neg_right h_pquv hu_pos.le
            have hz_neg' : orient p q z < 0 := neg_of_mul_neg_right hside_u hu_pos.le
            have h1 := mul_neg_of_pos_of_neg hu_pos hvz_neg
            have h2 := mul_neg_of_neg_of_pos hz_neg' hp_pos
            exact neg_of_mul_pos_right (by linarith [hplucker] : 0 < orient p q v * orient z u p)
              hv_neg.le
        have hq_zu : 0 < orient z u q := by
          rw [orient_affine_comb z u p q (1 - s) s (by ring)] at hw_zu
          have h1 : (1 - s) * orient z u p < 0 := mul_neg_of_pos_of_neg (by linarith) hzu_neg'
          exact pos_of_mul_pos_right (by linarith : 0 < s * orient z u q) hs0.le
        have h_uz : orient u z p * orient u z q < 0 := by
          rw [orient_swap_12 z u p, orient_swap_12 z u q]
          exact mul_neg_of_pos_of_neg (neg_pos_of_neg hzu_neg') (neg_neg_of_pos hq_zu)
        exact T'.edges_noncrossing hpq_in huz
          ((edgeCrosses_mk ..).mpr (segmentsCross_of_orient hside_u h_uz))
    · by_cases hside_u : orient p q u * orient p q z < 0
      · have hq_zu : 0 < orient z u q := by
          rw [orient_affine_comb z u p q (1 - s) s (by ring)] at hw_zu
          have h1 : (1 - s) * orient z u p < 0 := mul_neg_of_pos_of_neg (by linarith) hzu_neg
          exact pos_of_mul_pos_right (by linarith : 0 < s * orient z u q) hs0.le
        have h_uz : orient u z p * orient u z q < 0 := by
          rw [orient_swap_12 z u p, orient_swap_12 z u q]
          exact mul_neg_of_pos_of_neg (neg_pos_of_neg hzu_neg) (neg_neg_of_pos hq_zu)
        exact T'.edges_noncrossing hpq_in huz
          ((edgeCrosses_mk ..).mpr (segmentsCross_of_orient hside_u h_uz))
      · have hside_v : orient p q v * orient p q z < 0 := by
          have h0 : 0 < orient p q u * orient p q z :=
            lt_of_le_of_ne (not_lt.mp hside_u)
              (mul_ne_zero (left_ne_zero_of_mul h_pquv.ne) hne_pqz).symm
          exact mul_neg_of_mul_neg_of_mul_pos (by rwa [mul_comm]) h0
        have hvz_neg' : orient v z p < 0 := by
          rcases lt_or_gt_of_ne (left_ne_zero_of_mul h_pquv.ne) with hu_neg | hu_pos
          · have hv_pos : 0 < orient p q v := pos_of_mul_neg_right h_pquv hu_neg.le
            have hz_neg' : orient p q z < 0 := neg_of_mul_neg_right hside_v hv_pos.le
            have h1 := mul_neg_of_pos_of_neg hv_pos hzu_neg
            have h2 := mul_neg_of_neg_of_pos hz_neg' hp_pos
            exact neg_of_mul_pos_right (by linarith [hplucker] : 0 < orient p q u * orient v z p)
              hu_neg.le
          · have hv_neg : orient p q v < 0 := neg_of_mul_neg_right h_pquv hu_pos.le
            have hz_pos' : 0 < orient p q z := pos_of_mul_neg_right hside_v hv_neg.le
            have h1 := mul_pos_of_neg_of_neg hv_neg hzu_neg
            have h2 := mul_pos hz_pos' hp_pos
            exact neg_of_mul_neg_right (by linarith [hplucker] : orient p q u * orient v z p < 0)
              hu_pos.le
        have hq_vz : 0 < orient v z q := by
          rw [orient_affine_comb v z p q (1 - s) s (by ring)] at hw_vz
          have h1 : (1 - s) * orient v z p < 0 := mul_neg_of_pos_of_neg (by linarith) hvz_neg'
          exact pos_of_mul_pos_right (by linarith : 0 < s * orient v z q) hs0.le
        exact T'.edges_noncrossing hpq_in hvz
          ((edgeCrosses_mk ..).mpr
            (segmentsCross_of_orient hside_v (mul_neg_of_neg_of_pos hvz_neg' hq_vz)))

/-- If an edge `s(a, b) ∈ T'.edges` crosses `s(u, v)` without crossing any of the four boundary
edges of the two triangles `{u, v, x}, {u, v, y} ∈ T.tris` (which all persist in `T'.edges`), then
`s(a, b) = s(x, y)`. -/
theorem eq_other_diag_of_cross_and_boundary_in_edges {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} {u v x y a b : EuclideanSpace ℝ (Fin 2)}
    (h1 : ({u, v, x} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (h2 : ({u, v, y} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (hside : orient u v x * orient u v y < 0)
    (hux : s(u, x) ∈ T'.edges) (hvx : s(v, x) ∈ T'.edges)
    (huy : s(u, y) ∈ T'.edges) (hvy : s(v, y) ∈ T'.edges)
    (hab_in : s(a, b) ∈ T'.edges) (hcross : SegmentsCross u v a b) :
    s(a, b) = s(x, y) := by
  obtain ⟨haS, hbS, hab⟩ := T'.endpoints_of_mem_edges hab_in
  have huS : u ∈ S := T.subset_pts _ h1 (by simp)
  have hvS : v ∈ S := T.subset_pts _ h1 (by simp)
  have huv : u ≠ v := by rintro rfl; simp at hside
  obtain ⟨huv_ab, _⟩ := (segmentsCross_iff_orient hgp huS hvS haS hbS huv hab).mp hcross
  have hne_x : orient u v x ≠ 0 := left_ne_zero_of_mul hside.ne
  have hne_a : orient u v a ≠ 0 := left_ne_zero_of_mul huv_ab.ne
  rcases lt_or_gt_of_ne (mul_ne_zero hne_x hne_a) with hxa_neg | hxa_pos
  · have hya_pos : 0 < orient u v y * orient u v a :=
      mul_pos_of_mul_neg_of_mul_neg hside hxa_neg
    have hxb_pos : 0 < orient u v x * orient u v b :=
      mul_pos_of_mul_neg_of_mul_neg (by linarith) huv_ab
    have ha_y : a = y := endpoint_eq_of_cross_and_tri_sides hgp h2 huy hvy hab_in hcross hya_pos
    have hb_x : b = x := endpoint_eq_of_cross_and_tri_sides hgp h1 hux hvx
      (Sym2.eq_swap ▸ hab_in) hcross.swap_right hxb_pos
    rw [ha_y, hb_x, Sym2.eq_swap]
  · have hya_neg : orient u v y * orient u v a < 0 :=
      mul_neg_of_mul_neg_of_mul_pos (by rwa [mul_comm]) hxa_pos
    have hyb_pos : 0 < orient u v y * orient u v b :=
      mul_pos_of_mul_neg_of_mul_neg (by rwa [mul_comm]) huv_ab
    have ha_x : a = x := endpoint_eq_of_cross_and_tri_sides hgp h1 hux hvx hab_in hcross hxa_pos
    have hb_y : b = y := endpoint_eq_of_cross_and_tri_sides hgp h2 huy hvy
      (Sym2.eq_swap ▸ hab_in) hcross.swap_right hyb_pos
    rw [ha_x, hb_y]

private lemma quad_boundary_ne_diag {u v z : EuclideanSpace ℝ (Fin 2)}
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) :
    s(u, z) ≠ s(u, v) ∧ s(v, z) ≠ s(u, v) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hvz h2.symm
    · exact huv h1
  · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact huv h1.symm
    · exact huz h2.symm

/-- Equivalence between edge-replacement `IsUnitFlip` and the empty convex quadrilateral
characterization (`main.tex:119`). -/
theorem isUnitFlip_iff_quad {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} {e e' : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    IsUnitFlip T T' e e' ↔
      ∃ u v x y : EuclideanSpace ℝ (Fin 2),
        e = s(u, v) ∧ e' = s(x, y) ∧
        ∃ (h1 : ({u, v, x} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
          (h2 : ({u, v, y} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
          (hcross : SegmentsCross u v x y),
          T' = T.unitFlip hgp h1 h2 hcross := by
  constructor
  · rintro ⟨he, he', hcross, hed⟩
    rcases e with ⟨u, v⟩
    rcases e' with ⟨a, b⟩
    have hsc : SegmentsCross u v a b := (edgeCrosses_mk ..).mp hcross
    have huv_not : s(u, v) ∉ T'.edges := by
      rw [hed]; simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨fun h ↦ hsc.ne_pair h, fun h _ ↦ h rfl⟩
    have hnh : ¬ IsHullEdge S u v := fun hh ↦ huv_not (T'.mem_edges_of_isHullEdge hgp hh)
    obtain ⟨x, y, h1, h2, hxpos, hyneg⟩ := T.exists_two_tris_of_not_isHullEdge he hnh
    have hmem_other : ∀ {p q : EuclideanSpace ℝ (Fin 2)},
        s(p, q) ∈ T.edges → s(p, q) ≠ s(u, v) → s(p, q) ∈ T'.edges := fun hpq hne ↦ by
      rw [hed]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hpq⟩)
    have hux_ne : u ≠ x := by rintro rfl; simp at hxpos
    have hvx_ne : v ≠ x := by rintro rfl; simp at hxpos
    have huy_ne : u ≠ y := by rintro rfl; simp at hyneg
    have hvy_ne : v ≠ y := by rintro rfl; simp at hyneg
    have huv_ne : u ≠ v := by rintro rfl; simp at hxpos
    obtain ⟨hn1, hn2⟩ := quad_boundary_ne_diag huv_ne hux_ne hvx_ne
    obtain ⟨hn3, hn4⟩ := quad_boundary_ne_diag huv_ne huy_ne hvy_ne
    have hux : s(u, x) ∈ T'.edges :=
      hmem_other (T.mk_mem_edges_iff.mpr ⟨hux_ne, _, h1, by simp, by simp⟩) hn1
    have hvx : s(v, x) ∈ T'.edges :=
      hmem_other (T.mk_mem_edges_iff.mpr ⟨hvx_ne, _, h1, by simp, by simp⟩) hn2
    have huy : s(u, y) ∈ T'.edges :=
      hmem_other (T.mk_mem_edges_iff.mpr ⟨huy_ne, _, h2, by simp, by simp⟩) hn3
    have hvy : s(v, y) ∈ T'.edges :=
      hmem_other (T.mk_mem_edges_iff.mpr ⟨hvy_ne, _, h2, by simp, by simp⟩) hn4
    have hab_in : s(a, b) ∈ T'.edges := by rw [hed]; exact Finset.mem_insert_self _ _
    have hab_eq : s(a, b) = s(x, y) :=
      eq_other_diag_of_cross_and_boundary_in_edges hgp h1 h2 (mul_neg_of_pos_of_neg hxpos hyneg)
        hux hvx huy hvy hab_in hsc
    have hcross' : SegmentsCross u v x y := (edgeCrosses_mk ..).mp (hab_eq ▸ hcross)
    refine ⟨u, v, x, y, rfl, hab_eq, h1, h2, hcross', ?_⟩
    apply PlanarTriangulation.ext_edges hgp
    have hed' : T'.edges = insert s(x, y) (T.edges.erase s(u, v)) := by
      have : T'.edges = insert s(a, b) (T.edges.erase s(u, v)) := hed
      rwa [hab_eq] at this
    rw [hed', T.unitFlip_edges hgp h1 h2 hcross']
  · rintro ⟨u, v, x, y, rfl, rfl, h1, h2, hcross, rfl⟩
    have huv : u ≠ v := by rintro rfl; have := T.orient_ne_zero_of_mem_tris h1; simp at this
    have he : s(u, v) ∈ T.edges := T.mk_mem_edges_iff.mpr ⟨huv, _, h1, by simp, by simp⟩
    have hce : EdgeCrosses s(u, v) s(x, y) := (edgeCrosses_mk ..).mpr hcross
    have he' : s(x, y) ∉ T.edges := fun h ↦ T.edges_noncrossing he h hce
    exact ⟨he, he', hce, T.unitFlip_edges hgp h1 h2 hcross⟩

/-! ### Parallel Flips -/

/-- A **parallel flip** (`main.tex:122`): `T'` is obtained from `T` by simultaneously replacing a
subset `E = T.edges \ T'.edges` of edges such that no two edges of `E` belong to the same triangle
of `T`. -/
def IsParallelFlip {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T T' : PlanarTriangulation S) : Prop :=
  ∀ t ∈ T.tris, ∀ e₁ ∈ triEdges t, ∀ e₂ ∈ triEdges t,
    e₁ ∉ T'.edges → e₂ ∉ T'.edges → e₁ = e₂

/-- Eliminator for `IsParallelFlip`: at most one edge of any triangle `t ∈ T.tris` is removed. -/
theorem IsParallelFlip.eq_of_not_mem_edges {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T T' : PlanarTriangulation S} (hpf : IsParallelFlip T T')
    {t : Finset (EuclideanSpace ℝ (Fin 2))} (ht : t ∈ T.tris)
    {e₁ e₂ : Sym2 (EuclideanSpace ℝ (Fin 2))} (h1 : e₁ ∈ triEdges t) (h2 : e₂ ∈ triEdges t)
    (h1' : e₁ ∉ T'.edges) (h2' : e₂ ∉ T'.edges) : e₁ = e₂ :=
  hpf t ht e₁ h1 e₂ h2 h1' h2'

/-- Every triangulation maps to itself via the empty parallel flip. -/
theorem IsParallelFlip.refl {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : PlanarTriangulation S) :
    IsParallelFlip T T := by
  intro t ht e₁ he₁ _ _ h₁ _
  rcases e₁ with ⟨a, b⟩
  obtain ⟨ha, hb, hab⟩ := mk_mem_triEdges_iff.mp he₁
  exact absurd (T.mk_mem_edges_iff.mpr ⟨hab, t, ht, ha, hb⟩) h₁

/-- Every unit flip is a parallel flip. -/
theorem IsUnitFlip.isParallelFlip {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T T' : PlanarTriangulation S} {e e' : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (h : IsUnitFlip T T' e e') : IsParallelFlip T T' := by
  rcases h with ⟨_, _, _, hed⟩
  intro t ht e₁ he₁ e₂ he₂ h₁ h₂
  have hmem : ∀ f ∈ triEdges t, f ∈ T.edges := fun f hf ↦ by
    rcases f with ⟨a, b⟩
    obtain ⟨ha, hb, hab⟩ := mk_mem_triEdges_iff.mp hf
    exact T.mk_mem_edges_iff.mpr ⟨hab, t, ht, ha, hb⟩
  have h1_eq : e₁ = e := by
    by_contra hne
    exact h₁ (by rw [hed]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hmem e₁ he₁⟩))
  have h2_eq : e₂ = e := by
    by_contra hne
    exact h₂ (by rw [hed]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hmem e₂ he₂⟩))
  exact h1_eq.trans h2_eq.symm

/-- Structural quad lemma for a parallel flip: every removed edge `s(u, v) ∈ T.edges \ T'.edges`
is the diagonal of an empty convex quadrilateral `(u, x, v, y)` in `T` whose four boundary edges
persist in `T'` and whose opposite diagonal `s(x, y)` lies in `T'.edges \ T.edges`. -/
theorem IsParallelFlip.quad_of_removed {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} (hpf : IsParallelFlip T T')
    {u v : EuclideanSpace ℝ (Fin 2)} (he : s(u, v) ∈ T.edges) (hnot : s(u, v) ∉ T'.edges) :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      ({u, v, x} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris ∧
      ({u, v, y} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris ∧
      0 < orient u v x ∧ orient u v y < 0 ∧
      SegmentsCross u v x y ∧
      s(x, y) ∈ T'.edges ∧ s(x, y) ∉ T.edges ∧
      s(u, x) ∈ T'.edges ∧ s(v, x) ∈ T'.edges ∧
      s(u, y) ∈ T'.edges ∧ s(v, y) ∈ T'.edges := by
  obtain ⟨hu, hv, huv⟩ := T.endpoints_of_mem_edges he
  have hnh : ¬ IsHullEdge S u v := fun hh ↦ hnot (T'.mem_edges_of_isHullEdge hgp hh)
  obtain ⟨x, y, h1, h2, hxpos, hyneg⟩ := T.exists_two_tris_of_not_isHullEdge he hnh
  have hux_ne : u ≠ x := by rintro rfl; simp at hxpos
  have hvx_ne : v ≠ x := by rintro rfl; simp at hxpos
  have huy_ne : u ≠ y := by rintro rfl; simp at hyneg
  have hvy_ne : v ≠ y := by rintro rfl; simp at hyneg
  have hkeep : ∀ {t : Finset (EuclideanSpace ℝ (Fin 2))}, t ∈ T.tris →
      s(u, v) ∈ triEdges t → ∀ {e : Sym2 (EuclideanSpace ℝ (Fin 2))},
        e ∈ triEdges t → e ≠ s(u, v) → e ∈ T'.edges := fun {t} ht huv_t {e} he_t hne ↦ by
    by_contra hmiss
    exact hne (hpf t ht e he_t s(u, v) huv_t hmiss hnot)
  have huv1 : s(u, v) ∈ triEdges {u, v, x} := mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩
  have huv2 : s(u, v) ∈ triEdges {u, v, y} := mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩
  obtain ⟨hn1, hn2⟩ := quad_boundary_ne_diag huv hux_ne hvx_ne
  obtain ⟨hn3, hn4⟩ := quad_boundary_ne_diag huv huy_ne hvy_ne
  have hux : s(u, x) ∈ T'.edges :=
    hkeep h1 huv1 (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hux_ne⟩) hn1
  have hvx : s(v, x) ∈ T'.edges :=
    hkeep h1 huv1 (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hvx_ne⟩) hn2
  have huy : s(u, y) ∈ T'.edges :=
    hkeep h2 huv2 (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huy_ne⟩) hn3
  have hvy : s(v, y) ∈ T'.edges :=
    hkeep h2 huv2 (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hvy_ne⟩) hn4
  obtain ⟨e', he'_in, he'_cross⟩ := T'.exists_crossing_of_not_mem_edges hgp hu hv huv hnot
  rcases e' with ⟨a, b⟩
  have hab_eq : s(a, b) = s(x, y) :=
    eq_other_diag_of_cross_and_boundary_in_edges hgp h1 h2 (mul_neg_of_pos_of_neg hxpos hyneg)
      hux hvx huy hvy he'_in ((edgeCrosses_mk ..).mp he'_cross)
  have hxy_in : s(x, y) ∈ T'.edges := hab_eq ▸ he'_in
  have hce : EdgeCrosses s(u, v) s(x, y) := hab_eq ▸ he'_cross
  have hcross : SegmentsCross u v x y := (edgeCrosses_mk ..).mp hce
  have hxy_not : s(x, y) ∉ T.edges := fun h ↦ T.edges_noncrossing he h hce
  exact ⟨x, y, h1, h2, hxpos, hyneg, hcross, hxy_in, hxy_not, hux, hvx, huy, hvy⟩

/-- In a parallel flip `T → T'`, every newly added edge `e' ∈ T'.edges \ T.edges` crosses a unique
removed edge `e ∈ T.edges \ T'.edges`, and its two incident triangles in `T'` are the flipped quad
triangles. -/
theorem IsParallelFlip.exists_removed_of_added {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} (hpf : IsParallelFlip T T')
    {x y : EuclideanSpace ℝ (Fin 2)} (he' : s(x, y) ∈ T'.edges) (hnot : s(x, y) ∉ T.edges) :
    ∃ u v : EuclideanSpace ℝ (Fin 2),
      ({u, v, x} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris ∧
      ({u, v, y} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris ∧
      s(u, v) ∈ T.edges ∧ s(u, v) ∉ T'.edges ∧ SegmentsCross u v x y ∧
      ({x, y, u} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T'.tris ∧
      ({x, y, v} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T'.tris := by
  obtain ⟨hxS, hyS, hxy⟩ := T'.endpoints_of_mem_edges he'
  obtain ⟨e, he_in, he_cross⟩ := T.exists_crossing_of_not_mem_edges hgp hxS hyS hxy hnot
  rcases e with ⟨u, v⟩
  have he_not : s(u, v) ∉ T'.edges := fun h ↦ T'.edges_noncrossing he' h he_cross
  have hsc_uv : SegmentsCross u v x y := (edgeCrosses_mk ..).mp he_cross.symm
  obtain ⟨x', y', h1, h2, hx'pos, hy'neg, hcross', hx'y'_in, _, hux', hvx', huy', hvy'⟩ :=
    hpf.quad_of_removed hgp he_in he_not
  have heq : s(x, y) = s(x', y') :=
    eq_other_diag_of_cross_and_boundary_in_edges hgp h1 h2 (mul_neg_of_pos_of_neg hx'pos hy'neg)
      hux' hvx' huy' hvy' he' hsc_uv
  have hquad : ({u, v, x} : Finset _) ∈ T.tris ∧ ({u, v, y} : Finset _) ∈ T.tris ∧
      s(u, x) ∈ T'.edges ∧ s(v, x) ∈ T'.edges ∧ s(u, y) ∈ T'.edges ∧ s(v, y) ∈ T'.edges := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2, hux', hvx', huy', hvy'⟩
    · exact ⟨h2, h1, huy', hvy', hux', hvx'⟩
  rcases hquad with ⟨ht1, ht2, hux, hvx, huy, hvy⟩
  have huS : u ∈ S := T.subset_pts _ ht1 (by simp)
  have hvS : v ∈ S := T.subset_pts _ ht1 (by simp)
  have huv : u ≠ v := (T.endpoints_of_mem_edges he_in).2.2
  obtain ⟨h1_or, h2_or⟩ := (segmentsCross_iff_orient hgp huS hvS hxS hyS huv hxy).mp hsc_uv
  have hqu := convexQuad_union_eq h1_or h2_or
  have htri_in : ∀ {a b : EuclideanSpace ℝ (Fin 2)},
      (a = u ∧ b = v ∨ a = v ∧ b = u) →
      ({x, y, a} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T'.tris := by
    intro a b hab_eq
    have haS : a ∈ S := by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hax : s(x, a) ∈ T'.edges := by
      rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rwa [Sym2.eq_swap]
    have hay : s(y, a) ∈ T'.edges := by
      rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rwa [Sym2.eq_swap]
    have hne_a : orient x y a ≠ 0 := by
      rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact left_ne_zero_of_mul h2_or.ne
      · exact right_ne_zero_of_mul h2_or.ne
    obtain ⟨w, hw_tri, hw_side⟩ := T'.exists_tri_on_side he' (subset_convexHull ℝ _ haS) hne_a
    by_cases hwa : w = a
    · rwa [hwa] at hw_tri
    · exfalso
      have hwS : w ∈ S := T'.subset_pts _ hw_tri (by simp)
      have hwx_ne : w ≠ x := by rintro rfl; simp at hw_side
      have hwy_ne : w ≠ y := by rintro rfl; simp at hw_side
      have hax_ne : a ≠ x := by rintro rfl; simp at hne_a
      have hay_ne : a ≠ y := by rintro rfl; simp at hne_a
      have hwx : s(x, w) ∈ T'.edges :=
        T'.mk_mem_edges_iff.mpr ⟨hwx_ne.symm, _, hw_tri, by simp, by simp⟩
      have hwy : s(y, w) ∈ T'.edges :=
        T'.mk_mem_edges_iff.mpr ⟨hwy_ne.symm, _, hw_tri, by simp, by simp⟩
      have ha_not : a ∉ convexHull ℝ ({x, y, w} : Set _) := fun hm ↦ by
        have := T'.empty_tri _ hw_tri a haS (by simpa using hm)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact hax_ne rfl
        · exact hay_ne rfl
        · exact hwa rfl
      have hw_not : w ∉ convexHull ℝ ({x, y, a} : Set _) := fun hm ↦ by
        have hwm : w ∈ convexHull ℝ ({u, v, x} : Set _) ∪ convexHull ℝ ({u, v, y} : Set _) := by
          rw [hqu]
          rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl hm
          · exact Or.inr hm
        rcases hwm with h | h
        · have := T.empty_tri _ ht1 w hwS (by simpa using h)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hwa rfl
            · nlinarith
          · rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · nlinarith
            · exact hwa rfl
          · exact hwx_ne rfl
        · have := T.empty_tri _ ht2 w hwS (by simpa using h)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hwa rfl
            · nlinarith
          · rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · nlinarith
            · exact hwa rfl
          · exact hwy_ne rfl
      exact hwa (T'.eq_of_same_side_empty_noncrossing hgp hxS haS hwS
        hax hay hwx hwy hw_side ha_not hw_not)
  exact ⟨u, v, ht1, ht2, he_in, he_not, hsc_uv, htri_in (Or.inl ⟨rfl, rfl⟩),
    htri_in (Or.inr ⟨rfl, rfl⟩)⟩

/-- **Symmetry of parallel flips**: under affine general position, if `T'` is obtained from `T` by a
parallel flip, then `T` is obtained from `T'` by a parallel flip. -/
theorem IsParallelFlip.symm {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} (hpf : IsParallelFlip T T') :
    IsParallelFlip T' T := by
  intro t ht e₁ he₁ e₂ he₂ h₁ h₂
  rcases e₁ with ⟨x, y⟩
  have hxy_in : s(x, y) ∈ T'.edges := by
    obtain ⟨hx, hy, hne⟩ := mk_mem_triEdges_iff.mp he₁
    exact T'.mk_mem_edges_iff.mpr ⟨hne, t, ht, hx, hy⟩
  obtain ⟨u, v, ht1, ht2, huv_in, huv_not, hcross, htu, htv⟩ :=
    hpf.exists_removed_of_added hgp hxy_in h₁
  have huS : u ∈ S := T.subset_pts _ ht1 (by simp)
  have hvS : v ∈ S := T.subset_pts _ ht1 (by simp)
  have hxS : x ∈ S := T.subset_pts _ ht1 (by simp)
  have hyS : y ∈ S := T.subset_pts _ ht2 (by simp)
  have huv : u ≠ v := (T.endpoints_of_mem_edges huv_in).2.2
  have hxy : x ≠ y := (T'.endpoints_of_mem_edges hxy_in).2.2
  obtain ⟨_, h2_or⟩ := (segmentsCross_iff_orient hgp huS hvS hxS hyS huv hxy).mp hcross
  obtain ⟨hx_t, hy_t, _⟩ := mk_mem_triEdges_iff.mp he₁
  have ht_cases := T'.eq_of_mem_tris_containing_edge htu htv h2_or ht hx_t hy_t
  have hother : ∀ f ∈ triEdges t, f ≠ s(x, y) → f ∈ T.edges := by
    intro f hf hne
    rcases f with ⟨a, b⟩
    obtain ⟨ha, hb, hab⟩ := mk_mem_triEdges_iff.mp hf
    rcases ht_cases with rfl | rfl <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact absurd rfl hne
      · exact T.mk_mem_edges_iff.mpr ⟨hab, _, ht1, by simp, by simp⟩
      · exact absurd Sym2.eq_swap hne
      · exact absurd rfl hab
      · exact T.mk_mem_edges_iff.mpr ⟨hab, _, ht2, by simp, by simp⟩
      · exact T.mk_mem_edges_iff.mpr ⟨hab, _, ht1, by simp, by simp⟩
      · exact T.mk_mem_edges_iff.mpr ⟨hab, _, ht2, by simp, by simp⟩
      · exact absurd rfl hab
  by_contra hne
  exact h₂ (hother e₂ he₂ (Ne.symm hne))

/-- Constructive multi-quad simultaneous parallel flip: given a list `F` of triangle-disjoint
flippable quads `(u, v, x, y)` in `T`, flipping all of them yields a triangulation `T'` with
`IsParallelFlip T T'` whose edge set replaces `{s(u, v)}` by `{s(x, y)}`. -/
theorem exists_parallelFlip_of_disjoint_quads {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    (T : PlanarTriangulation S)
    (F : List (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (hvalid : ∀ q ∈ F,
      ({q.1, q.2.1, q.2.2.1} : Finset _) ∈ T.tris ∧
      ({q.1, q.2.1, q.2.2.2} : Finset _) ∈ T.tris ∧
      SegmentsCross q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hdisj : F.Pairwise fun q₁ q₂ ↦
      ({q₁.1, q₁.2.1, q₁.2.2.1} : Finset _) ≠ {q₂.1, q₂.2.1, q₂.2.2.1} ∧
      ({q₁.1, q₁.2.1, q₁.2.2.1} : Finset _) ≠ {q₂.1, q₂.2.1, q₂.2.2.2} ∧
      ({q₁.1, q₁.2.1, q₁.2.2.2} : Finset _) ≠ {q₂.1, q₂.2.1, q₂.2.2.1} ∧
      ({q₁.1, q₁.2.1, q₁.2.2.2} : Finset _) ≠ {q₂.1, q₂.2.1, q₂.2.2.2}) :
    ∃ T' : PlanarTriangulation S,
      IsParallelFlip T T' ∧
      (∀ e : Sym2 (EuclideanSpace ℝ (Fin 2)),
        e ∈ T'.edges ↔
          (e ∈ T.edges ∧ ∀ q ∈ F, e ≠ s(q.1, q.2.1)) ∨
          (∃ q ∈ F, e = s(q.2.2.1, q.2.2.2))) := by
  classical
  have hmain : ∀ (L : List (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
      (T₀ : PlanarTriangulation S),
      (∀ q ∈ L,
        ({q.1, q.2.1, q.2.2.1} : Finset _) ∈ T₀.tris ∧
        ({q.1, q.2.1, q.2.2.2} : Finset _) ∈ T₀.tris ∧
        SegmentsCross q.1 q.2.1 q.2.2.1 q.2.2.2) →
      (L.Pairwise fun q₁ q₂ ↦
        ({q₁.1, q₁.2.1, q₁.2.2.1} : Finset _) ≠ {q₂.1, q₂.2.1, q₂.2.2.1} ∧
        ({q₁.1, q₁.2.1, q₁.2.2.1} : Finset _) ≠ {q₂.1, q₂.2.1, q₂.2.2.2} ∧
        ({q₁.1, q₁.2.1, q₁.2.2.2} : Finset _) ≠ {q₂.1, q₂.2.1, q₂.2.2.1} ∧
        ({q₁.1, q₁.2.1, q₁.2.2.2} : Finset _) ≠ {q₂.1, q₂.2.1, q₂.2.2.2}) →
      ∃ T' : PlanarTriangulation S,
        (∀ e : Sym2 (EuclideanSpace ℝ (Fin 2)),
          e ∈ T'.edges ↔
            (e ∈ T₀.edges ∧ ∀ q ∈ L, e ≠ s(q.1, q.2.1)) ∨
            (∃ q ∈ L, e = s(q.2.2.1, q.2.2.2))) := by
    intro L
    induction L with
    | nil =>
      intro T₀ _ _
      exact ⟨T₀, fun e ↦ by simp⟩
    | cons q rest ih =>
      intro T₀ hval hpw
      rcases q with ⟨u, v, x, y⟩
      obtain ⟨h1, h2, hcross⟩ := hval (u, v, x, y) (List.mem_cons_self ..)
      rcases List.pairwise_cons.mp hpw with ⟨hhead, hrest_pw⟩
      let T₁ := T₀.unitFlip hgp h1 h2 hcross
      have hrest_val : ∀ q' ∈ rest,
          ({q'.1, q'.2.1, q'.2.2.1} : Finset _) ∈ T₁.tris ∧
          ({q'.1, q'.2.1, q'.2.2.2} : Finset _) ∈ T₁.tris ∧
          SegmentsCross q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 := by
        intro q' hq'
        obtain ⟨hq1, hq2, hqc⟩ := hval q' (List.mem_cons_of_mem _ hq')
        obtain ⟨hd1, hd2, hd3, hd4⟩ := hhead q' hq'
        rw [PlanarTriangulation.unitFlip_tris]
        refine ⟨?_, ?_, hqc⟩
        · exact Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨hq1, by simp [Ne.symm hd1, Ne.symm hd3]⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨hq2, by simp [Ne.symm hd2, Ne.symm hd4]⟩)
      obtain ⟨T', hT'⟩ := ih T₁ hrest_val hrest_pw
      have huv_in : s(u, v) ∈ T₀.edges := by
        have huv : u ≠ v := by rintro rfl; have := T₀.orient_ne_zero_of_mem_tris h1; simp at this
        exact T₀.mk_mem_edges_iff.mpr ⟨huv, _, h1, by simp, by simp⟩
      have hxy_not : s(x, y) ∉ T₀.edges :=
        fun h ↦ T₀.edges_noncrossing huv_in h ((edgeCrosses_mk ..).mpr hcross)
      have hxy_ne_rest : ∀ q' ∈ rest, s(x, y) ≠ s(q'.1, q'.2.1) := by
        intro q' hq' heq
        obtain ⟨hq1, _, _⟩ := hval q' (List.mem_cons_of_mem _ hq')
        have hne' : q'.1 ≠ q'.2.1 := by
          rintro h; have := T₀.orient_ne_zero_of_mem_tris hq1; simp [h] at this
        exact hxy_not (heq ▸ T₀.mk_mem_edges_iff.mpr ⟨hne', _, hq1, by simp, by simp⟩)
      refine ⟨T', fun e ↦ ?_⟩
      rw [hT' e, T₀.unitFlip_edges hgp h1 h2 hcross]
      simp only [Finset.mem_insert, Finset.mem_erase, List.mem_cons, forall_eq_or_imp,
        exists_eq_or_imp]
      constructor
      · rintro (⟨rfl | ⟨hne_uv, he0⟩, hrest⟩ | ⟨q', hq', rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨he0, hne_uv, hrest⟩
        · exact Or.inr (Or.inr ⟨q', hq', rfl⟩)
      · rintro (⟨he0, hne_uv, hrest⟩ | (rfl | ⟨q', hq', rfl⟩))
        · exact Or.inl ⟨Or.inr ⟨hne_uv, he0⟩, hrest⟩
        · exact Or.inl ⟨Or.inl rfl, hxy_ne_rest⟩
        · exact Or.inr ⟨q', hq', rfl⟩
  obtain ⟨T', hT'⟩ := hmain F T hvalid hdisj
  refine ⟨T', ?_, hT'⟩
  intro t ht e₁ he₁ e₂ he₂ h₁ h₂
  have hmem_e : ∀ {e : Sym2 (EuclideanSpace ℝ (Fin 2))},
      e ∈ triEdges t → e ∉ T'.edges → ∃ q ∈ F, e = s(q.1, q.2.1) := by
    intro e he hnot
    have he_in : e ∈ T.edges := by
      rcases e with ⟨a, b⟩
      obtain ⟨ha, hb, hab⟩ := mk_mem_triEdges_iff.mp he
      exact T.mk_mem_edges_iff.mpr ⟨hab, t, ht, ha, hb⟩
    by_contra hnone
    push Not at hnone
    exact hnot ((hT' e).mpr (Or.inl ⟨he_in, hnone⟩))
  obtain ⟨q₁, hq₁, rfl⟩ := hmem_e he₁ h₁
  obtain ⟨q₂, hq₂, rfl⟩ := hmem_e he₂ h₂
  have htri_of : ∀ {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)},
      q ∈ F → s(q.1, q.2.1) ∈ triEdges t →
      t = {q.1, q.2.1, q.2.2.1} ∨ t = {q.1, q.2.1, q.2.2.2} := by
    intro q hq hqt
    obtain ⟨h1, h2, hcross⟩ := hvalid q hq
    obtain ⟨ha, hb, hab⟩ := mk_mem_triEdges_iff.mp hqt
    have huS : q.1 ∈ S := T.subset_pts _ h1 (by simp)
    have hvS : q.2.1 ∈ S := T.subset_pts _ h1 (by simp)
    have hxS : q.2.2.1 ∈ S := T.subset_pts _ h1 (by simp)
    have hyS : q.2.2.2 ∈ S := T.subset_pts _ h2 (by simp)
    have hxy : q.2.2.1 ≠ q.2.2.2 := by
      rintro heq
      rcases hcross.exists_inter with ⟨z, hz1, hz2⟩
      rw [heq, openSegment_eq_image] at hz2
      rcases hz2 with ⟨r, _, hr⟩
      dsimp only at hr
      have hzr : z = q.2.2.2 := by rw [← hr, ← add_smul, sub_add_cancel, one_smul]
      have hx_uv : q.2.2.2 ∈ convexHull ℝ ({q.1, q.2.1} : Set _) := by
        rw [convexHull_pair]; exact hzr ▸ openSegment_subset_segment ℝ q.1 q.2.1 hz1
      exact T.orient_ne_zero_of_mem_tris h2 (orient_eq_zero_of_mem_convexHull_pair hx_uv)
    obtain ⟨h1_or, _⟩ := (segmentsCross_iff_orient hgp huS hvS hxS hyS hab hxy).mp hcross
    exact T.eq_of_mem_tris_containing_edge h1 h2 h1_or ht ha hb
  have ht1 := htri_of hq₁ he₁
  have ht2 := htri_of hq₂ he₂
  by_contra hne
  have hneq : q₁ ≠ q₂ := fun h ↦ hne (by rw [h])
  have hrel :
      ({q₁.1, q₁.2.1, q₁.2.2.1} : Finset _) ≠ {q₂.1, q₂.2.1, q₂.2.2.1} ∧
      ({q₁.1, q₁.2.1, q₁.2.2.1} : Finset _) ≠ {q₂.1, q₂.2.1, q₂.2.2.2} ∧
      ({q₁.1, q₁.2.1, q₁.2.2.2} : Finset _) ≠ {q₂.1, q₂.2.1, q₂.2.2.1} ∧
      ({q₁.1, q₁.2.1, q₁.2.2.2} : Finset _) ≠ {q₂.1, q₂.2.1, q₂.2.2.2} := by
    clear hvalid hmain hT' hmem_e htri_of ht1 ht2 hne
    induction hdisj with
    | nil => simp at hq₁
    | cons hhd _ ih =>
      rcases List.mem_cons.mp hq₁ with rfl | hq₁' <;>
        rcases List.mem_cons.mp hq₂ with rfl | hq₂'
      · exact absurd rfl hneq
      · exact hhd _ hq₂'
      · have h := hhd _ hq₁'
        exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
      · exact ih hq₁' hq₂'
  rcases ht1 with rfl | rfl <;> rcases ht2 with h | h
  · exact hrel.1 h
  · exact hrel.2.1 h
  · exact hrel.2.2.1 h
  · exact hrel.2.2.2 h

/-! ### Flip Paths, Distances, Reconfiguration Instances, Solutions, and Conjecture 3 -/

/-- A parallel **flip path** of length `ℓ` from `T₀` to `Tℓ` (`main.tex:123`). -/
structure FlipPath {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T₀ Tℓ : PlanarTriangulation S) (ℓ : ℕ) where
  /-- The sequence of `ℓ + 1` triangulations `T₀, …, Tℓ`. -/
  tri : Fin (ℓ + 1) → PlanarTriangulation S
  /-- Initial triangulation matches `T₀`. -/
  start_eq : tri 0 = T₀
  /-- Terminal triangulation matches `Tℓ`. -/
  end_eq : tri (Fin.last ℓ) = Tℓ
  /-- Every consecutive pair is related by a parallel flip. -/
  step : ∀ i : Fin ℓ, IsParallelFlip (tri i.castSucc) (tri i.succ)

namespace FlipPath

/-- Length-`0` constant path. -/
@[expose] def refl {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : PlanarTriangulation S) :
    FlipPath T T 0 where
  tri := fun _ ↦ T
  start_eq := rfl
  end_eq := rfl
  step := fun i ↦ Fin.elim0 i

/-- Length-`1` path from a single parallel flip. -/
@[expose] def single {S : Finset (EuclideanSpace ℝ (Fin 2))} {T T' : PlanarTriangulation S}
    (h : IsParallelFlip T T') : FlipPath T T' 1 where
  tri := ![T, T']
  start_eq := rfl
  end_eq := rfl
  step := fun i ↦ by fin_cases i; exact h

/-- Reversing a parallel flip path (using `IsParallelFlip.symm`). -/
@[expose] def symm {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T₀ Tℓ : PlanarTriangulation S} {ℓ : ℕ} (P : FlipPath T₀ Tℓ ℓ) : FlipPath Tℓ T₀ ℓ where
  tri := fun i ↦ P.tri i.rev
  start_eq := by simpa [Fin.rev_zero] using P.end_eq
  end_eq := by simpa [Fin.rev_last] using P.start_eq
  step := fun i ↦ by
    have h1 : (i.castSucc : Fin (ℓ + 1)).rev = i.rev.succ := by
      ext; simp [Fin.rev]; omega
    have h2 : (i.succ : Fin (ℓ + 1)).rev = i.rev.castSucc := by
      ext; simp [Fin.rev]
    rw [h1, h2]
    exact (P.step i.rev).symm hgp

/-- Concatenation of parallel flip paths. -/
@[expose] def trans {S : Finset (EuclideanSpace ℝ (Fin 2))} {T₀ T₁ T₂ : PlanarTriangulation S}
    {ℓ₁ ℓ₂ : ℕ} (P : FlipPath T₀ T₁ ℓ₁) (Q : FlipPath T₁ T₂ ℓ₂) :
    FlipPath T₀ T₂ (ℓ₁ + ℓ₂) where
  tri := fun i ↦
    if h : i.val ≤ ℓ₁ then P.tri ⟨i.val, Nat.lt_succ_of_le h⟩
    else Q.tri ⟨i.val - ℓ₁, by omega⟩
  start_eq := by simp [P.start_eq]
  end_eq := by
    simp only [Fin.val_last]
    split_ifs with h
    · have h2 : ℓ₂ = 0 := by omega
      subst h2
      have hQ0 : T₁ = T₂ := Q.start_eq.symm.trans Q.end_eq
      have hidx : (⟨ℓ₁ + 0, Nat.lt_succ_of_le h⟩ : Fin (ℓ₁ + 1)) = Fin.last ℓ₁ := by ext; simp
      rw [hidx, P.end_eq, hQ0]
    · have hidx : (⟨ℓ₁ + ℓ₂ - ℓ₁, by omega⟩ : Fin (ℓ₂ + 1)) = Fin.last ℓ₂ := by ext; simp
      rw [hidx, Q.end_eq]
  step := fun i ↦ by
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases h1 : i.val < ℓ₁
    · have hle1 : i.val ≤ ℓ₁ := h1.le
      have hle2 : i.val + 1 ≤ ℓ₁ := h1
      simp only [hle1, hle2, ↓reduceDIte]
      exact P.step ⟨i.val, h1⟩
    · by_cases heq : i.val = ℓ₁
      · have hle1 : i.val ≤ ℓ₁ := heq.le
        have hnot2 : ¬ (i.val + 1 ≤ ℓ₁) := by omega
        simp only [hle1, hnot2, ↓reduceDIte]
        have hP : P.tri ⟨i.val, Nat.lt_succ_of_le hle1⟩ = Q.tri 0 := by
          have : (⟨i.val, Nat.lt_succ_of_le hle1⟩ : Fin (ℓ₁ + 1)) = Fin.last ℓ₁ := by
            ext; exact heq
          rw [this, P.end_eq, Q.start_eq]
        rw [hP]
        have hQ : (⟨i.val + 1 - ℓ₁, by omega⟩ : Fin (ℓ₂ + 1)) =
            (⟨0, by omega⟩ : Fin ℓ₂).succ := by
          ext; simp [heq]
        rw [hQ]
        exact Q.step ⟨0, by omega⟩
      · have hnot1 : ¬ (i.val ≤ ℓ₁) := by omega
        have hnot2 : ¬ (i.val + 1 ≤ ℓ₁) := by omega
        simp only [hnot1, hnot2, ↓reduceDIte]
        have hlt : i.val - ℓ₁ < ℓ₂ := by omega
        have hc1 : (⟨i.val - ℓ₁, by omega⟩ : Fin (ℓ₂ + 1)) =
            (⟨i.val - ℓ₁, hlt⟩ : Fin ℓ₂).castSucc := rfl
        have hc2 : (⟨i.val + 1 - ℓ₁, by omega⟩ : Fin (ℓ₂ + 1)) =
            (⟨i.val - ℓ₁, hlt⟩ : Fin ℓ₂).succ := by
          ext; simp; omega
        rw [hc1, hc2]
        exact Q.step ⟨i.val - ℓ₁, hlt⟩

/-- Prefix of a flip path up to step `k ≤ ℓ`. -/
def take {S : Finset (EuclideanSpace ℝ (Fin 2))} {T₀ Tℓ : PlanarTriangulation S}
    {ℓ : ℕ} (P : FlipPath T₀ Tℓ ℓ) (k : ℕ) (hk : k ≤ ℓ) :
    FlipPath T₀ (P.tri ⟨k, Nat.lt_succ_of_le hk⟩) k where
  tri := fun i ↦ P.tri ⟨i.val, by omega⟩
  start_eq := P.start_eq
  end_eq := rfl
  step := fun i ↦ P.step ⟨i.val, by omega⟩

/-- Suffix of a flip path starting at step `k ≤ ℓ`. -/
def drop {S : Finset (EuclideanSpace ℝ (Fin 2))} {T₀ Tℓ : PlanarTriangulation S}
    {ℓ : ℕ} (P : FlipPath T₀ Tℓ ℓ) (k : ℕ) (hk : k ≤ ℓ) :
    FlipPath (P.tri ⟨k, Nat.lt_succ_of_le hk⟩) Tℓ (ℓ - k) where
  tri := fun i ↦ P.tri ⟨k + i.val, by omega⟩
  start_eq := by simp
  end_eq := by
    have hidx : (⟨k + (Fin.last (ℓ - k)).val, by omega⟩ : Fin (ℓ + 1)) = Fin.last ℓ := by
      ext; simp; omega
    rw [hidx, P.end_eq]
  step := fun i ↦ by
    have h := P.step ⟨k + i.val, by omega⟩
    have hc1 : (⟨k + i.val, by omega⟩ : Fin ℓ).castSucc = ⟨k + i.castSucc.val, by omega⟩ := rfl
    have hc2 : (⟨k + i.val, by omega⟩ : Fin ℓ).succ = ⟨k + i.succ.val, by omega⟩ := by
      ext; simp; omega
    rwa [hc1, hc2] at h

/-- The initial triangulation of a length-`1` flip path is `T`. -/
theorem single_tri_zero {S : Finset (EuclideanSpace ℝ (Fin 2))} {T T' : PlanarTriangulation S}
    (h : IsParallelFlip T T') : (FlipPath.single h).tri 0 = T :=
  rfl

/-- The terminal triangulation of a length-`1` flip path is `T'`. -/
theorem single_tri_one {S : Finset (EuclideanSpace ℝ (Fin 2))} {T T' : PlanarTriangulation S}
    (h : IsParallelFlip T T') : (FlipPath.single h).tri 1 = T' :=
  rfl

/-- Prefix lookup in a concatenated flip path `P.trans Q`. -/
theorem trans_tri_of_le {S : Finset (EuclideanSpace ℝ (Fin 2))} {T₀ T₁ T₂ : PlanarTriangulation S}
    {ℓ₁ ℓ₂ : ℕ} (P : FlipPath T₀ T₁ ℓ₁) (Q : FlipPath T₁ T₂ ℓ₂)
    {i : Fin (ℓ₁ + ℓ₂ + 1)} (h : i.val ≤ ℓ₁) :
    (P.trans Q).tri i = P.tri ⟨i.val, Nat.lt_succ_of_le h⟩ :=
  dite_eq_left h

/-- Suffix lookup in a concatenated flip path `P.trans Q`. -/
theorem trans_tri_of_gt {S : Finset (EuclideanSpace ℝ (Fin 2))} {T₀ T₁ T₂ : PlanarTriangulation S}
    {ℓ₁ ℓ₂ : ℕ} (P : FlipPath T₀ T₁ ℓ₁) (Q : FlipPath T₁ T₂ ℓ₂)
    {i : Fin (ℓ₁ + ℓ₂ + 1)} (h : ℓ₁ < i.val) :
    (P.trans Q).tri i = Q.tri ⟨i.val - ℓ₁, by omega⟩ :=
  dite_eq_right (Nat.not_le.mpr h)

end FlipPath

/-- The **parallel flip distance** `d(T, T')` between two triangulations of `S`. -/
noncomputable def flipDist {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T T' : PlanarTriangulation S) : ℕ :=
  sInf { ℓ : ℕ | Nonempty (FlipPath T T' ℓ) }

/-- Upper bound on `flipDist` from an explicit `FlipPath`. -/
theorem flipDist_le {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T T' : PlanarTriangulation S} {ℓ : ℕ} (P : FlipPath T T' ℓ) :
    flipDist T T' ≤ ℓ :=
  Nat.sInf_le ⟨P⟩

/-- Attainment of `flipDist` whenever a `FlipPath` exists. -/
theorem exists_shortest_flipPath {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T T' : PlanarTriangulation S} (h : ∃ ℓ, Nonempty (FlipPath T T' ℓ)) :
    Nonempty (FlipPath T T' (flipDist T T')) :=
  Nat.sInf_mem (s := { ℓ : ℕ | Nonempty (FlipPath T T' ℓ) }) h

/-- Symmetry of `flipDist` under affine general position. -/
theorem flipDist_symm {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    (T T' : PlanarTriangulation S) :
    flipDist T T' = flipDist T' T := by
  have hset : { ℓ : ℕ | Nonempty (FlipPath T T' ℓ) } = { ℓ : ℕ | Nonempty (FlipPath T' T ℓ) } := by
    ext ℓ; exact ⟨fun ⟨P⟩ ↦ ⟨P.symm hgp⟩, fun ⟨P⟩ ↦ ⟨P.symm hgp⟩⟩
  simp only [flipDist, hset]

/-- Triangle inequality for `flipDist` when both endpoints are reachable. -/
theorem flipDist_triangle {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T₁ T₂ T₃ : PlanarTriangulation S}
    (h12 : ∃ ℓ, Nonempty (FlipPath T₁ T₂ ℓ)) (h23 : ∃ ℓ, Nonempty (FlipPath T₂ T₃ ℓ)) :
    flipDist T₁ T₃ ≤ flipDist T₁ T₂ + flipDist T₂ T₃ := by
  obtain ⟨P⟩ := exists_shortest_flipPath h12
  obtain ⟨Q⟩ := exists_shortest_flipPath h23
  exact flipDist_le (P.trans Q)

/-- `b(e, T₀)` (`main.tex:267`): the minimum number of parallel flips from `T₀` to a triangulation
containing edge `e`. -/
noncomputable def edgeInsertionDist {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T₀ : PlanarTriangulation S) (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  sInf { ℓ : ℕ | ∃ T' : PlanarTriangulation S, e ∈ T'.edges ∧ Nonempty (FlipPath T₀ T' ℓ) }

/-- Upper bound on `edgeInsertionDist` from any path ending at a triangulation containing `e`. -/
theorem edgeInsertionDist_le {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T₀ T' : PlanarTriangulation S} {e : Sym2 (EuclideanSpace ℝ (Fin 2))} {ℓ : ℕ}
    (he : e ∈ T'.edges) (P : FlipPath T₀ T' ℓ) :
    edgeInsertionDist T₀ e ≤ ℓ :=
  Nat.sInf_le ⟨T', he, ⟨P⟩⟩

/-- Attainment of `edgeInsertionDist` whenever `e` is reachable from `T₀`. -/
theorem exists_shortest_edgeInsertion {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T₀ : PlanarTriangulation S} {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (h : ∃ ℓ, ∃ T' : PlanarTriangulation S, e ∈ T'.edges ∧ Nonempty (FlipPath T₀ T' ℓ)) :
    ∃ T' : PlanarTriangulation S,
      e ∈ T'.edges ∧ Nonempty (FlipPath T₀ T' (edgeInsertionDist T₀ e)) :=
  Nat.sInf_mem
    (s := { ℓ : ℕ | ∃ T' : PlanarTriangulation S, e ∈ T'.edges ∧ Nonempty (FlipPath T₀ T' ℓ) }) h

/-- A CG:SHOP 2026 **reconfiguration instance** (`main.tex:125`): a finite planar point set `S` in
affine general position together with `numInputs` input triangulations of `S`. -/
structure ReconfigInstance where
  /-- Common finite point set `S ⊂ ℝ²`. -/
  pts : Finset (EuclideanSpace ℝ (Fin 2))
  /-- Standing general-position assumption. -/
  generalPosition : EuclideanSpace.InAffineGeneralPosition
    (pts : Set (EuclideanSpace ℝ (Fin 2)))
  /-- Number of input triangulations `|𝒯|`. -/
  numInputs : ℕ
  /-- Input triangulations `T₁, …, T_{|𝒯|}`. -/
  inputs : Fin numInputs → PlanarTriangulation pts

/-- A **solution** to a reconfiguration instance (`main.tex:125`): a common center triangulation
and parallel flip paths from each input triangulation to the center. -/
structure ReconfigSolution (I : ReconfigInstance) where
  /-- Common target triangulation ("center"). -/
  center : PlanarTriangulation I.pts
  /-- Length `ℓ_i` of the `i`-th path. -/
  lengths : Fin I.numInputs → ℕ
  /-- Parallel flip path `P_i` from `I.inputs i` to `center` of length `lengths i`. -/
  paths : ∀ i : Fin I.numInputs, FlipPath (I.inputs i) center (lengths i)

/-- The **objective value** of a solution (`main.tex:126`): the sum of its path lengths. -/
@[expose] def ReconfigSolution.objectiveValue {I : ReconfigInstance}
    (sol : ReconfigSolution I) : ℕ :=
  ∑ i : Fin I.numInputs, sol.lengths i

/-- Summing `sol.lengths (g a)` over any finite set `E` whose fibers under `g` have size at most
`1` is bounded above by `sol.objectiveValue`. -/
theorem ReconfigSolution.sum_lengths_le_objectiveValue {I : ReconfigInstance}
    (sol : ReconfigSolution I) {α : Type*} (E : Finset α)
    (g : α → Fin I.numInputs)
    (hfib : ∀ i : Fin I.numInputs, (E.filter (fun a ↦ g a = i)).card ≤ 1) :
    ∑ a ∈ E, sol.lengths (g a) ≤ sol.objectiveValue := by
  rw [ReconfigSolution.objectiveValue]
  have hpart : ∑ a ∈ E, sol.lengths (g a) =
      ∑ i : Fin I.numInputs, ∑ _a ∈ E.filter (fun a ↦ g a = i), sol.lengths i := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := E) (t := Finset.univ) (g := g)
      (fun _ _ ↦ Finset.mem_univ _) (f := fun a ↦ sol.lengths (g a))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
    rw [(Finset.mem_filter.mp ha).2]
  rw [hpart]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_const, smul_eq_mul]
  calc (E.filter (fun a ↦ g a = i)).card * sol.lengths i
      ≤ 1 * sol.lengths i := Nat.mul_le_mul_right _ (hfib i)
    _ = sol.lengths i := one_mul _

/-- **Conjecture 3 (`\label{c:happy}`, `main.tex:250-252`, Happy Edges Conjecture for parallel
flips)**: for every pair of triangulations `T, T'` of `S`, there exists a shortest parallel flip
path between `T` and `T'` in which every edge common to `T` and `T'` appears in all intermediate
triangulations. -/
@[expose] def HappyEdgesConjecture (S : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ T T' : PlanarTriangulation S,
    ∃ P : FlipPath T T' (flipDist T T'),
      ∀ e ∈ T.edges, e ∈ T'.edges →
        ∀ i : Fin (flipDist T T' + 1), e ∈ (P.tri i).edges

end Papers.arxiv_2603_21293
