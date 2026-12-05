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

public import Papers.arxiv_2603_21293.Defs

import Mathlib.Data.Finset.Card

/-!
# Triangulation Structural Geometry and Constructive Unit Flips

This module proves the core geometric properties of `PlanarTriangulation`: non-crossing edges,
unique triangles per side of an edge, convex-hull boundary edges, ray-exit maximality, edge-set
extensionality, empty convex quadrilateral decompositions, and constructive unit diagonal flips.

## Main definitions

* `Papers.arxiv_2603_21293.IsHullEdge`: supporting-line characterization of convex hull edges.
* `Papers.arxiv_2603_21293.IsEmptyConvexQuad`: empty convex quadrilateral in `S`.
* `Papers.arxiv_2603_21293.PlanarTriangulation.unitFlip`: constructive diagonal flip in an empty
  convex quadrilateral.

## Main results

* `Papers.arxiv_2603_21293.PlanarTriangulation.edges_noncrossing`: edges of a triangulation never
  cross.
* `Papers.arxiv_2603_21293.PlanarTriangulation.exists_tri_with_vertex_crossing_opp`: any non-edge
  segment between points of `S` exits a triangle across its opposite edge.
* `Papers.arxiv_2603_21293.PlanarTriangulation.ext_edges`: triangulations with equal edge sets
  are equal.
* `Papers.arxiv_2603_21293.PlanarTriangulation.unitFlip_edges`: `unitFlip` replaces `s(u, v)` by
  `s(x, y)` in `T.edges`.
-/

public section

namespace Papers.arxiv_2603_21293

open EuclideanGeometry Set

/-! ### Helper Geometry Identities -/

/-- Directional derivative formula for `orient` along a ray `x + t • d`. -/
theorem orient_add_smul (a b x d : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    orient a b (x + t • d) = orient a b x + t * planarCross (b - a) d := by
  simp only [orient_eq, planarCross_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- `orient a b` vanishes on `convexHull ℝ {a, b}`. -/
theorem orient_eq_zero_of_mem_convexHull_pair {a b x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))) :
    orient a b x = 0 := by
  rw [convexHull_pair, segment_eq_image] at hx
  rcases hx with ⟨t, _, rfl⟩
  rw [orient_affine_comb a b a b (1 - t) t (by ring), orient_self_13, orient_self_23]
  ring

/-- Membership in `convexHull ℝ U` for `U ⊆ {a, b}` implies `orient a b x = 0`. -/
theorem orient_eq_zero_of_mem_convexHull_subset_pair {a b x : EuclideanSpace ℝ (Fin 2)}
    {U : Finset (EuclideanSpace ℝ (Fin 2))} (hU : U ⊆ {a, b})
    (hx : x ∈ convexHull ℝ (U : Set (EuclideanSpace ℝ (Fin 2)))) :
    orient a b x = 0 := by
  have hsub : (U : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {a, b} := by
    intro p hp; simpa using hU hp
  exact orient_eq_zero_of_mem_convexHull_pair (convexHull_mono hsub hx)

namespace PlanarTriangulation

/-- If `a, b` are distinct vertices of `t₁ ∈ T.tris` and `z ∈ openSegment ℝ a b` lies in
`convexHull ℝ t₂` for `t₂ ∈ T.tris`, then both `a` and `b` belong to `t₂`. -/
theorem endpoints_mem_of_openSegment_mem_convexHull
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : PlanarTriangulation S)
    {t₁ t₂ : Finset (EuclideanSpace ℝ (Fin 2))} (ht₁ : t₁ ∈ T.tris) (ht₂ : t₂ ∈ T.tris)
    {a b z : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ t₁) (hb : b ∈ t₁) (hab : a ≠ b)
    (hz_seg : z ∈ openSegment ℝ a b)
    (hz₂ : z ∈ convexHull ℝ (t₂ : Set (EuclideanSpace ℝ (Fin 2)))) :
    a ∈ t₂ ∧ b ∈ t₂ := by
  obtain ⟨c, hca, hcb, ht₁_eq⟩ := T.exists_third_vertex ht₁ ha hb hab
  have hne : orient a b c ≠ 0 := T.orient_ne_zero_of_mem_tris (ht₁_eq ▸ ht₁)
  have hz₁ : z ∈ convexHull ℝ (t₁ : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hsub : ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (t₁ : Set _) := by
      rintro p (rfl | rfl) <;> assumption
    exact convexHull_mono hsub
      (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ a b hz_seg)
  have hz_inter : z ∈ convexHull ℝ ((t₁ ∩ t₂ : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) := by
    rw [← T.inter_eq t₁ ht₁ t₂ ht₂]
    exact ⟨hz₁, hz₂⟩
  rw [openSegment_eq_image] at hz_seg
  rcases hz_seg with ⟨s, ⟨hs0, hs1⟩, rfl⟩
  constructor
  · by_contra ha2
    have hsub : t₁ ∩ t₂ ⊆ {b, c} := by
      intro p hp
      rcases Finset.mem_inter.mp hp with ⟨hp1, hp2⟩
      rw [ht₁_eq] at hp1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 ⊢
      rcases hp1 with rfl | rfl | rfl
      · exact False.elim (ha2 hp2)
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h0 := orient_eq_zero_of_mem_convexHull_subset_pair hsub hz_inter
    rw [orient_affine_comb b c a b (1 - s) s (by ring), orient_self_13, mul_zero, add_zero,
      orient_cyclic, orient_cyclic] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · linarith
    · exact hne h2
  · by_contra hb2
    have hsub : t₁ ∩ t₂ ⊆ {c, a} := by
      intro p hp
      rcases Finset.mem_inter.mp hp with ⟨hp1, hp2⟩
      rw [ht₁_eq] at hp1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 ⊢
      rcases hp1 with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact False.elim (hb2 hp2)
      · exact Or.inl rfl
    have h0 := orient_eq_zero_of_mem_convexHull_subset_pair hsub hz_inter
    rw [orient_affine_comb c a a b (1 - s) s (by ring), orient_self_23, mul_zero, zero_add,
      orient_cyclic] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · linarith
    · exact hne h2

/-- Edges of a planar triangulation never cross. -/
theorem edges_noncrossing {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : PlanarTriangulation S)
    {e₁ e₂ : Sym2 (EuclideanSpace ℝ (Fin 2))} (h₁ : e₁ ∈ T.edges) (h₂ : e₂ ∈ T.edges) :
    ¬ EdgeCrosses e₁ e₂ := by
  rcases e₁ with ⟨a, b⟩
  rcases e₂ with ⟨c, d⟩
  intro hcross
  have hsc : SegmentsCross a b c d := (edgeCrosses_mk ..).mp hcross
  have hne_pair := hsc.ne_pair
  rcases hsc.exists_inter with ⟨z, hz₁, hz₂⟩
  obtain ⟨hab, t₁, ht₁, ha1, hb1⟩ := T.mk_mem_edges_iff.mp h₁
  obtain ⟨hcd, t₂, ht₂, hc2, hd2⟩ := T.mk_mem_edges_iff.mp h₂
  have hz_t₂ : z ∈ convexHull ℝ (t₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hsub : ({c, d} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (t₂ : Set _) := by
      rintro p (rfl | rfl) <;> assumption
    exact convexHull_mono hsub
      (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ c d hz₂)
  obtain ⟨ha2, hb2⟩ := T.endpoints_mem_of_openSegment_mem_convexHull ht₁ ht₂ ha1 hb1 hab hz₁ hz_t₂
  obtain ⟨w, hwa, hwb, ht₂_eq⟩ := T.exists_third_vertex ht₂ ha2 hb2 hab
  have hor : orient a b w ≠ 0 := T.orient_ne_zero_of_mem_tris (ht₂_eq ▸ ht₂)
  rw [ht₂_eq] at hc2 hd2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc2 hd2
  rw [openSegment_eq_image] at hz₁ hz₂
  rcases hz₁ with ⟨s, ⟨hs0, hs1⟩, hsz⟩
  rcases hz₂ with ⟨r, ⟨hr0, hr1⟩, hrz⟩
  have heq : (1 - s) • a + s • b = (1 - r) • c + r • d := hsz.trans hrz.symm
  have h0 : (1 - r) * orient a b c + r * orient a b d = 0 := by
    have h := congrArg (orient a b) heq
    rw [orient_affine_comb a b a b (1 - s) s (by ring), orient_self_13, orient_self_23,
      mul_zero, mul_zero, add_zero, orient_affine_comb a b c d (1 - r) r (by ring)] at h
    exact h.symm
  rcases hc2 with rfl | rfl | rfl <;> rcases hd2 with rfl | rfl | rfl
  · exact hcd rfl
  · exact hne_pair rfl
  · simp only [orient_self_13, mul_zero, zero_add] at h0
    exact (mul_eq_zero.mp h0).elim (fun hr ↦ by linarith) hor
  · exact hne_pair Sym2.eq_swap
  · exact hcd rfl
  · simp only [orient_self_23, mul_zero, zero_add] at h0
    exact (mul_eq_zero.mp h0).elim (fun hr ↦ by linarith) hor
  · simp only [orient_self_13, mul_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0).elim (fun hr ↦ by linarith) hor
  · simp only [orient_self_23, mul_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0).elim (fun hr ↦ by linarith) hor
  · exact hcd rfl

/-- Shared geometric uniqueness lemma: if two empty triangles `{a, b, c}` and `{a, b, d}` on the
same strict side of `a b` share all four sides `a c, b c, a d, b d` in `T.edges`, and
`d ∉ convexHull {a, b, c}`, `c ∉ convexHull {a, b, d}`, then `d = c`. -/
theorem eq_of_same_side_empty_noncrossing
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S)
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b c d : EuclideanSpace ℝ (Fin 2)}
    (haS : a ∈ S) (hcS : c ∈ S) (hdS : d ∈ S)
    (hac : s(a, c) ∈ T.edges) (hbc : s(b, c) ∈ T.edges)
    (had : s(a, d) ∈ T.edges) (hbd : s(b, d) ∈ T.edges)
    (hside : 0 < orient a b d * orient a b c)
    (hc_not : c ∉ convexHull ℝ ({a, b, d} : Set (EuclideanSpace ℝ (Fin 2))))
    (hd_not : d ∉ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    d = c := by
  by_contra hdc
  have hne_c : orient a b c ≠ 0 := right_ne_zero_of_mul hside.ne'
  have hne_d : orient a b d ≠ 0 := left_ne_zero_of_mul hside.ne'
  have hac_ne : a ≠ c := by rintro rfl; simp at hne_c
  have had_ne : a ≠ d := by rintro rfl; simp at hne_d
  have hne_acd : orient a c d ≠ 0 :=
    (inAffineGeneralPosition_iff_orient_ne_zero _).mp hgp a haS c hcS d hdS hac_ne had_ne
      (Ne.symm hdc)
  rcases lt_or_gt_of_ne hne_c with hneg | hpos
  · have hd_neg : orient a b d < 0 := by nlinarith
    rcases lt_or_gt_of_ne hne_acd with hacd_neg | hacd_pos
    · have h_da : orient d a c < 0 := by rwa [orient_cyclic]
      have h_bdc : 0 < orient b d c := by
        by_contra hle; push Not at hle
        exact hc_not ((mem_convexHull_triple_iff_orient hne_d).mpr
          (Or.inr ⟨hd_neg, hle, h_da.le, hneg.le⟩))
      exact T.edges_noncrossing hac hbd ((edgeCrosses_mk ..).mpr (segmentsCross_of_orient
        (by rw [orient_swap_23 a b c]; nlinarith)
        (by have : orient b d a = orient a b d := by rw [orient_cyclic, orient_cyclic]
            rw [this]; nlinarith)))
    · have h_ca : orient c a d < 0 := by rw [orient_cyclic, orient_swap_23]; linarith
      have h_bcd : 0 < orient b c d := by
        by_contra hle; push Not at hle
        exact hd_not ((mem_convexHull_triple_iff_orient hne_c).mpr
          (Or.inr ⟨hneg, hle, h_ca.le, hd_neg.le⟩))
      exact T.edges_noncrossing had hbc ((edgeCrosses_mk ..).mpr (segmentsCross_of_orient
        (by rw [orient_swap_23 a b d, orient_swap_23 a c d]; nlinarith)
        (by have : orient b c a = orient a b c := by rw [orient_cyclic, orient_cyclic]
            rw [this]; nlinarith)))
  · have hd_pos : 0 < orient a b d := by nlinarith
    rcases lt_or_gt_of_ne hne_acd with hacd_neg | hacd_pos
    · have h_ca : 0 < orient c a d := by rw [orient_cyclic, orient_swap_23]; linarith
      have h_bcd : orient b c d < 0 := by
        by_contra hge; push Not at hge
        exact hd_not ((mem_convexHull_triple_iff_orient hne_c).mpr
          (Or.inl ⟨hpos, hge, h_ca.le, hd_pos.le⟩))
      exact T.edges_noncrossing had hbc ((edgeCrosses_mk ..).mpr (segmentsCross_of_orient
        (by rw [orient_swap_23 a b d, orient_swap_23 a c d]; nlinarith)
        (by have : orient b c a = orient a b c := by rw [orient_cyclic, orient_cyclic]
            rw [this]; nlinarith)))
    · have h_da : 0 < orient d a c := by rwa [orient_cyclic]
      have h_bdc : orient b d c < 0 := by
        by_contra hge; push Not at hge
        exact hc_not ((mem_convexHull_triple_iff_orient hne_d).mpr
          (Or.inl ⟨hd_pos, hge, h_da.le, hpos.le⟩))
      exact T.edges_noncrossing hac hbd ((edgeCrosses_mk ..).mpr (segmentsCross_of_orient
        (by rw [orient_swap_23 a b c]; nlinarith)
        (by have : orient b d a = orient a b d := by rw [orient_cyclic, orient_cyclic]
            rw [this]; nlinarith)))

private lemma exists_pos_ray_mem_tri {u v w d : EuclideanSpace ℝ (Fin 2)}
    (hd : 0 < orient u v w * planarCross (v - u) d) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, 0 < t → t ≤ τ →
      (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v + t • d ∈
        convexHull ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let m : EuclideanSpace ℝ (Fin 2) := (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v
  have hne : orient u v w ≠ 0 := left_ne_zero_of_mul hd.ne'
  have hm_vw : orient v w m = (2⁻¹ : ℝ) * orient u v w := by
    dsimp only [m]
    rw [orient_affine_comb v w u v 2⁻¹ 2⁻¹ (by norm_num), orient_self_13, mul_zero, add_zero,
      orient_cyclic, orient_cyclic]
  have hm_wu : orient w u m = (2⁻¹ : ℝ) * orient u v w := by
    dsimp only [m]
    rw [orient_affine_comb w u u v 2⁻¹ 2⁻¹ (by norm_num), orient_self_23, mul_zero, zero_add,
      orient_cyclic]
  have hm_uv : orient u v m = 0 := by
    dsimp only [m]
    rw [orient_affine_comb u v u v 2⁻¹ 2⁻¹ (by norm_num), orient_self_13, orient_self_23]
    ring
  let M : ℝ := |planarCross (w - v) d| + |planarCross (u - w) d| + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  let τ : ℝ := |orient u v w| / (4 * M)
  have hτ : 0 < τ := div_pos (abs_pos.mpr hne) (by positivity)
  refine ⟨τ, hτ, fun t ht0 htτ ↦ ?_⟩
  rw [mem_convexHull_triple_iff_orient hne]
  have h1 : orient v w (m + t • d) = (2⁻¹ : ℝ) * orient u v w + t * planarCross (w - v) d := by
    rw [orient_add_smul, hm_vw]
  have h2 : orient w u (m + t • d) = (2⁻¹ : ℝ) * orient u v w + t * planarCross (u - w) d := by
    rw [orient_add_smul, hm_wu]
  have h3 : orient u v (m + t • d) = t * planarCross (v - u) d := by
    rw [orient_add_smul, hm_uv, zero_add]
  have hbound1 : |t * planarCross (w - v) d| ≤ |orient u v w| / 4 := by
    rw [abs_mul, abs_of_pos ht0]
    have hleM : |planarCross (w - v) d| ≤ M := by
      dsimp only [M]; linarith [abs_nonneg (planarCross (u - w) d)]
    have hmul : t * |planarCross (w - v) d| ≤ τ * M :=
      mul_le_mul htτ hleM (abs_nonneg _) hτ.le
    have hτM : τ * M = |orient u v w| / 4 := by
      dsimp only [τ]; field_simp [hM.ne']
    linarith
  have hbound2 : |t * planarCross (u - w) d| ≤ |orient u v w| / 4 := by
    rw [abs_mul, abs_of_pos ht0]
    have hleM : |planarCross (u - w) d| ≤ M := by
      dsimp only [M]; linarith [abs_nonneg (planarCross (w - v) d)]
    have hmul : t * |planarCross (u - w) d| ≤ τ * M :=
      mul_le_mul htτ hleM (abs_nonneg _) hτ.le
    have hτM : τ * M = |orient u v w| / 4 := by
      dsimp only [τ]; field_simp [hM.ne']
    linarith
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · right
    have hdneg : planarCross (v - u) d < 0 := by nlinarith
    have habs : |orient u v w| = -orient u v w := abs_of_neg hneg
    rw [habs] at hbound1 hbound2
    have hb1 := (abs_le.mp hbound1).2
    have hb2 := (abs_le.mp hbound2).2
    refine ⟨hneg, ?_, ?_, ?_⟩
    · rw [h1]; linarith
    · rw [h2]; linarith
    · rw [h3]; nlinarith
  · left
    have hdpos : 0 < planarCross (v - u) d := by nlinarith
    have habs : |orient u v w| = orient u v w := abs_of_pos hpos
    rw [habs] at hbound1 hbound2
    have hb1 := (abs_le.mp hbound1).1
    have hb2 := (abs_le.mp hbound2).1
    refine ⟨hpos, ?_, ?_, ?_⟩
    · rw [h1]; linarith
    · rw [h2]; linarith
    · rw [h3]; nlinarith

/-- At most one triangle of `T` lies on a given strict side of an edge `u v`. -/
theorem tri_unique_on_side {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : PlanarTriangulation S)
    {u v w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : ({u, v, w₁} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (h₂ : ({u, v, w₂} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (hside : 0 < orient u v w₁ * orient u v w₂) :
    w₁ = w₂ := by
  by_contra hne
  have huv : u ≠ v := by rintro rfl; simp at hside
  let d₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(v 1 - u 1), v 0 - u 0]
  have hcross0 : planarCross (v - u) d₀ = (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    simp only [planarCross_def, d₀, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hcross0_pos : 0 < planarCross (v - u) d₀ := by
    rw [hcross0]
    by_contra hle
    push Not at hle
    have h0 : v 0 - u 0 = 0 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
    have h1 : v 1 - u 1 = 0 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
    apply huv; ext i; fin_cases i
    · simp only [Fin.zero_eta]; linarith
    · simp only [Fin.mk_one]; linarith
  let sgn : ℝ := if 0 < orient u v w₁ then 1 else -1
  let d : EuclideanSpace ℝ (Fin 2) := sgn • d₀
  have hd_cross : planarCross (v - u) d = sgn * planarCross (v - u) d₀ := by
    simp only [d, planarCross_def, PiLp.smul_apply, smul_eq_mul]; ring
  have hd₁ : 0 < orient u v w₁ * planarCross (v - u) d := by
    rw [hd_cross]; dsimp only [sgn]
    split_ifs with hp
    · nlinarith
    · have hlt : orient u v w₁ < 0 :=
        lt_of_le_of_ne (not_lt.mp hp) (left_ne_zero_of_mul hside.ne')
      nlinarith
  have hd₂ : 0 < orient u v w₂ * planarCross (v - u) d := by
    rw [hd_cross]; dsimp only [sgn]
    split_ifs with hp
    · have hp2 : 0 < orient u v w₂ := by nlinarith
      nlinarith
    · have hlt1 : orient u v w₁ < 0 :=
        lt_of_le_of_ne (not_lt.mp hp) (left_ne_zero_of_mul hside.ne')
      have hlt2 : orient u v w₂ < 0 := by nlinarith
      nlinarith
  obtain ⟨τ₁, hτ₁, hmem₁⟩ := exists_pos_ray_mem_tri hd₁
  obtain ⟨τ₂, hτ₂, hmem₂⟩ := exists_pos_ray_mem_tri hd₂
  let t := min τ₁ τ₂
  have ht0 : 0 < t := lt_min hτ₁ hτ₂
  have hp1 := hmem₁ t ht0 (min_le_left _ _)
  have hp2 := hmem₂ t ht0 (min_le_right _ _)
  have hinter : ({u, v, w₁} : Finset (EuclideanSpace ℝ (Fin 2))) ∩ {u, v, w₂} = {u, v} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx1 | hx1 | hx1, hx2 | hx2 | hx2⟩ <;> simp_all
    · rintro (rfl | rfl) <;> simp
  have hmem_inter : (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v + t • d ∈
      convexHull ℝ (({u, v} : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) := by
    rw [← hinter, ← T.inter_eq _ h₁ _ h₂]
    exact ⟨by simpa using hp1, by simpa using hp2⟩
  have h0 := orient_eq_zero_of_mem_convexHull_subset_pair (Finset.Subset.refl {u, v}) hmem_inter
  rw [orient_add_smul] at h0
  have hm0 : orient u v ((2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v) = 0 := by
    rw [orient_affine_comb u v u v 2⁻¹ 2⁻¹ (by norm_num), orient_self_13, orient_self_23]; ring
  rw [hm0, zero_add] at h0
  rcases mul_eq_zero.mp h0 with ht | hcd
  · linarith
  · rw [hcd, mul_zero] at hd₁; linarith

/-- Given an edge `s(u, v) ∈ T.edges` and a point `q ∈ convexHull ℝ S` strictly off line `u v`,
there exists a triangle `{u, v, w} ∈ T.tris` on the same strict side of `u v` as `q`. -/
theorem exists_tri_on_side {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : PlanarTriangulation S)
    {u v q : EuclideanSpace ℝ (Fin 2)} (he : s(u, v) ∈ T.edges)
    (hq : q ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hor : orient u v q ≠ 0) :
    ∃ w : EuclideanSpace ℝ (Fin 2),
      ({u, v, w} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris ∧
      0 < orient u v w * orient u v q := by
  obtain ⟨huv, t₀, ht₀, hu0, hv0⟩ := T.mk_mem_edges_iff.mp he
  let m : EuclideanSpace ℝ (Fin 2) := (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v
  have hm_open : m ∈ openSegment ℝ u v := by
    rw [openSegment_eq_image]
    exact ⟨2⁻¹, ⟨by norm_num, by norm_num⟩, by dsimp only [m]; norm_num⟩
  have hm_hull : m ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ (T.subset_pts t₀ ht₀ hu0))
      (subset_convexHull ℝ _ (T.subset_pts t₀ ht₀ hv0)) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t, ht, δ, hδ0, _, hray⟩ := T.exists_tri_eventually_on_ray hm_hull hq
  have hm_t : m ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa using hray 0 le_rfl hδ0.le
  obtain ⟨hu_t, hv_t⟩ :=
    T.endpoints_mem_of_openSegment_mem_convexHull ht₀ ht hu0 hv0 huv hm_open hm_t
  obtain ⟨w, hwu, hwv, ht_eq⟩ := T.exists_third_vertex ht hu_t hv_t huv
  have ht' : ({u, v, w} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris := ht_eq ▸ ht
  have hne_w : orient u v w ≠ 0 := T.orient_ne_zero_of_mem_tris ht'
  have hp_t : (1 - δ) • m + δ • q ∈ convexHull ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa [ht_eq] using hray δ hδ0.le le_rfl
  have hor_p : orient u v ((1 - δ) • m + δ • q) = δ * orient u v q := by
    rw [orient_affine_comb u v m q (1 - δ) δ (by ring)]
    have hm0 : orient u v m = 0 := by
      dsimp only [m]
      rw [orient_affine_comb u v u v 2⁻¹ 2⁻¹ (by norm_num), orient_self_13, orient_self_23]; ring
    rw [hm0, mul_zero, zero_add]
  have hsign := (mem_convexHull_triple_iff_orient hne_w).mp hp_t
  rw [hor_p] at hsign
  refine ⟨w, ht', ?_⟩
  rcases hsign with ⟨hwpos, _, _, hppos⟩ | ⟨hwneg, _, _, hpneg⟩
  · have hqpos : 0 < orient u v q := by
      rcases lt_or_gt_of_ne hor with h | h
      · exfalso; nlinarith
      · exact h
    exact mul_pos hwpos hqpos
  · have hqneg : orient u v q < 0 := by
      rcases lt_or_gt_of_ne hor with h | h
      · exact h
      · exfalso; nlinarith
    exact mul_pos_of_neg_of_neg hwneg hqneg

/-- **Ray-exit lemma / maximality**: under general position, if `u, v ∈ S` are distinct and
`s(u, v) ∉ T.edges`, there is a triangle `{u, a, b} ∈ T.tris` such that `u v` strictly crosses its
opposite edge `a b`. -/
theorem exists_tri_with_vertex_crossing_opp {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S)
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (hnot : s(u, v) ∉ T.edges) :
    ∃ a b : EuclideanSpace ℝ (Fin 2),
      ({u, a, b} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris ∧ SegmentsCross u v a b := by
  obtain ⟨t, ht, δ, hδ0, _, hray⟩ :=
    T.exists_tri_eventually_on_ray (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hv)
  have hu_t : u ∈ t := T.empty_tri t ht u hu (by simpa using hray 0 le_rfl hδ0.le)
  obtain ⟨a, b, c, hab, hac, hbc, ht_eq⟩ := T.exists_triple_of_mem_tris ht
  have hu_cases : u = a ∨ u = b ∨ u = c := by
    have := hu_t; rw [ht_eq] at this; simpa using this
  have htriple : ∃ x y : EuclideanSpace ℝ (Fin 2),
      x ≠ u ∧ y ≠ u ∧ x ≠ y ∧ t = {u, x, y} := by
    rcases hu_cases with rfl | rfl | rfl
    · exact ⟨b, c, hab.symm, hac.symm, hbc, ht_eq⟩
    · refine ⟨a, c, hab, hbc.symm, hac, ?_⟩
      rw [ht_eq]; ext p; simp [or_left_comm]
    · refine ⟨a, b, hac, hbc, hab, ?_⟩
      rw [ht_eq]; ext p; simp [or_comm, or_left_comm]
  rcases htriple with ⟨x, y, hxu, hyu, hxy, ht_u⟩
  have ht' : ({u, x, y} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris := ht_u ▸ ht
  have hxS : x ∈ S := T.subset_pts _ ht' (by simp)
  have hyS : y ∈ S := T.subset_pts _ ht' (by simp)
  have hvx : v ≠ x := fun h ↦ hnot (T.mk_mem_edges_iff.mpr ⟨huv, _, ht', by simp, by simp [h]⟩)
  have hvy : v ≠ y := fun h ↦ hnot (T.mk_mem_edges_iff.mpr ⟨huv, _, ht', by simp, by simp [h]⟩)
  have hgp' := (inAffineGeneralPosition_iff_orient_ne_zero _).mp hgp
  have hne_uxy : orient u x y ≠ 0 := T.orient_ne_zero_of_mem_tris ht'
  have hne_yuv : orient y u v ≠ 0 := hgp' y hyS u hu v hv hyu hvy.symm huv
  have hne_uxv : orient u x v ≠ 0 := hgp' u hu x hxS v hv hxu.symm huv hvx.symm
  have hp_mem :
      (1 - δ) • u + δ • v ∈ convexHull ℝ ({u, x, y} : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa [ht_u] using hray δ hδ0.le le_rfl
  have hv_not : v ∉ convexHull ℝ ({u, x, y} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hvm
    have hv_in := T.empty_tri _ ht' v hv (by simpa using hvm)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
    rcases hv_in with rfl | rfl | rfl
    · exact huv rfl
    · exact hvx rfl
    · exact hvy rfl
  have h_yu : orient y u ((1 - δ) • u + δ • v) = δ * orient y u v := by
    rw [orient_affine_comb y u u v (1 - δ) δ (by ring), orient_self_23, mul_zero, zero_add]
  have h_ux : orient u x ((1 - δ) • u + δ • v) = δ * orient u x v := by
    rw [orient_affine_comb u x u v (1 - δ) δ (by ring), orient_self_13, mul_zero, zero_add]
  have hsign := (mem_convexHull_triple_iff_orient hne_uxy).mp hp_mem
  rw [h_yu, h_ux] at hsign
  refine ⟨x, y, ht', segmentsCross_of_orient ?_ ?_⟩
  · rcases hsign with ⟨hpos, _, hyu_nn, hux_nn⟩ | ⟨hneg, _, hyu_np, hux_np⟩
    · have h1 : 0 < orient y u v := lt_of_le_of_ne (by nlinarith) hne_yuv.symm
      have h2 : 0 < orient u x v := lt_of_le_of_ne (by nlinarith) hne_uxv.symm
      have hx' : orient u v x = -orient u x v := orient_swap_23 u x v
      have hy' : orient u v y = orient y u v := by rw [orient_cyclic, orient_cyclic]
      rw [hx', hy']; nlinarith
    · have h1 : orient y u v < 0 := lt_of_le_of_ne (by nlinarith) hne_yuv
      have h2 : orient u x v < 0 := lt_of_le_of_ne (by nlinarith) hne_uxv
      have hx' : orient u v x = -orient u x v := orient_swap_23 u x v
      have hy' : orient u v y = orient y u v := by rw [orient_cyclic, orient_cyclic]
      rw [hx', hy']; nlinarith
  · rcases hsign with ⟨hpos, _, hyu_nn, hux_nn⟩ | ⟨hneg, _, hyu_np, hux_np⟩
    · have h1 : 0 ≤ orient y u v := by nlinarith
      have h2 : 0 ≤ orient u x v := by nlinarith
      have hxyv_neg : orient x y v < 0 := by
        by_contra hge
        push Not at hge
        exact hv_not ((mem_convexHull_triple_iff_orient hne_uxy).mpr (Or.inl ⟨hpos, hge, h1, h2⟩))
      have hxyu_pos : 0 < orient x y u := by rw [orient_cyclic, orient_cyclic]; exact hpos
      exact mul_neg_of_pos_of_neg hxyu_pos hxyv_neg
    · have h1 : orient y u v ≤ 0 := by nlinarith
      have h2 : orient u x v ≤ 0 := by nlinarith
      have hxyv_pos : 0 < orient x y v := by
        by_contra hle
        push Not at hle
        exact hv_not ((mem_convexHull_triple_iff_orient hne_uxy).mpr (Or.inr ⟨hneg, hle, h1, h2⟩))
      have hxyu_neg : orient x y u < 0 := by rw [orient_cyclic, orient_cyclic]; exact hneg
      exact mul_neg_of_neg_of_pos hxyu_neg hxyv_pos

/-- Maximality: under general position, any non-edge segment between distinct points of `S`
crosses at least one edge of `T`. -/
theorem exists_crossing_of_not_mem_edges {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S)
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (hnot : s(u, v) ∉ T.edges) :
    ∃ e ∈ T.edges, EdgeCrosses s(u, v) e := by
  obtain ⟨a, b, ht, hcross⟩ := T.exists_tri_with_vertex_crossing_opp hgp hu hv huv hnot
  have hab : a ≠ b := by
    rintro rfl
    have hne := T.orient_ne_zero_of_mem_tris ht
    simp at hne
  exact ⟨s(a, b), T.mk_mem_edges_iff.mpr ⟨hab, _, ht, by simp, by simp⟩,
    (edgeCrosses_mk ..).mpr hcross⟩

/-- Extensionality by edge sets under affine general position. -/
theorem ext_edges {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T₁ T₂ : PlanarTriangulation S} (he : T₁.edges = T₂.edges) :
    T₁ = T₂ := by
  have hsub : ∀ {A B : PlanarTriangulation S}, A.edges = B.edges → A.tris ⊆ B.tris := by
    intro A B hAB t ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := A.exists_triple_of_mem_tris ht
    have h_ab : s(a, b) ∈ B.edges := hAB ▸ A.mk_mem_edges_iff.mpr ⟨hab, _, ht, by simp, by simp⟩
    have h_ac : s(a, c) ∈ B.edges := hAB ▸ A.mk_mem_edges_iff.mpr ⟨hac, _, ht, by simp, by simp⟩
    have h_bc : s(b, c) ∈ B.edges := hAB ▸ A.mk_mem_edges_iff.mpr ⟨hbc, _, ht, by simp, by simp⟩
    have hcS : c ∈ S := A.subset_pts _ ht (by simp)
    have hne : orient a b c ≠ 0 := A.orient_ne_zero_of_mem_tris ht
    obtain ⟨d, hd_tri, hside⟩ := B.exists_tri_on_side h_ab (subset_convexHull ℝ _ hcS) hne
    by_cases hdc : d = c
    · rwa [hdc] at hd_tri
    · exfalso
      have hdS : d ∈ S := B.subset_pts _ hd_tri (by simp)
      have haS : a ∈ S := A.subset_pts _ ht (by simp)
      have hda : d ≠ a := by rintro rfl; simp at hside
      have hdb : d ≠ b := by rintro rfl; simp at hside
      have h_ad : s(a, d) ∈ B.edges :=
        B.mk_mem_edges_iff.mpr ⟨hda.symm, _, hd_tri, by simp, by simp⟩
      have h_bd : s(b, d) ∈ B.edges :=
        B.mk_mem_edges_iff.mpr ⟨hdb.symm, _, hd_tri, by simp, by simp⟩
      have hc_not : c ∉ convexHull ℝ ({a, b, d} : Set (EuclideanSpace ℝ (Fin 2))) := fun hm ↦ by
        have := B.empty_tri _ hd_tri c hcS (by simpa using hm)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact hac rfl
        · exact hbc rfl
        · exact hdc rfl
      have hd_not : d ∉ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := fun hm ↦ by
        have := A.empty_tri _ ht d hdS (by simpa using hm)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact hda rfl
        · exact hdb rfl
        · exact hdc rfl
      exact hdc (B.eq_of_same_side_empty_noncrossing hgp haS hcS hdS
        h_ac h_bc h_ad h_bd hside hc_not hd_not)
  exact PlanarTriangulation.ext (Finset.Subset.antisymm (hsub he) (hsub he.symm))

end PlanarTriangulation

/-! ### Convex Hull Boundary Edges -/

/-- A segment `u v` between distinct points of `S` is a **convex hull edge** if all points of `S`
lie in one closed half-plane bounded by line `u v`. -/
def IsHullEdge (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  u ∈ S ∧ v ∈ S ∧ u ≠ v ∧
    ((∀ p ∈ S, 0 ≤ orient u v p) ∨ (∀ p ∈ S, orient u v p ≤ 0))

/-- Every convex hull edge of `S` (under affine general position) belongs to every triangulation
of `S`. -/
theorem PlanarTriangulation.mem_edges_of_isHullEdge {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S)
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {u v : EuclideanSpace ℝ (Fin 2)} (hh : IsHullEdge S u v) :
    s(u, v) ∈ T.edges := by
  rcases hh with ⟨hu, hv, huv, hhalf⟩
  let m : EuclideanSpace ℝ (Fin 2) := (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v
  have hm_hull : m ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hv)
      (by norm_num) (by norm_num) (by norm_num)
  rw [← T.union_eq, Set.mem_iUnion₂] at hm_hull
  rcases hm_hull with ⟨t, ht, hmt⟩
  obtain ⟨a, b, c, hab, hac, hbc, ht_eq⟩ := T.exists_triple_of_mem_tris ht
  rw [ht_eq, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
    mem_convexHull_triple_iff_bary] at hmt
  rcases hmt with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hm_eq⟩
  have hm0 : orient u v m = 0 := by
    dsimp only [m]
    rw [orient_affine_comb u v u v 2⁻¹ 2⁻¹ (by norm_num), orient_self_13, orient_self_23]; ring
  rw [hm_eq, orient_bary3 u v a b c hsum] at hm0
  have haS : a ∈ S := T.subset_pts t ht (by simp [ht_eq])
  have hbS : b ∈ S := T.subset_pts t ht (by simp [ht_eq])
  have hcS : c ∈ S := T.subset_pts t ht (by simp [ht_eq])
  have hzero_of_pos : ∀ {p : EuclideanSpace ℝ (Fin 2)},
      p ∈ S → orient u v p = 0 → p = u ∨ p = v :=
    fun {p} hp h0 ↦ by
      by_contra h
      push Not at h
      exact (inAffineGeneralPosition_iff_orient_ne_zero _).mp hgp u hu v hv p hp huv h.1.symm
        h.2.symm h0
  have hprod0 : w₀ * orient u v a = 0 ∧ w₁ * orient u v b = 0 ∧ w₂ * orient u v c = 0 := by
    rcases hhalf with hnn | hnp
    · have h0 := mul_nonneg hw₀ (hnn a haS)
      have h1 := mul_nonneg hw₁ (hnn b hbS)
      have h2 := mul_nonneg hw₂ (hnn c hcS)
      exact ⟨by linarith, by linarith, by linarith⟩
    · have h0 := mul_nonpos_of_nonneg_of_nonpos hw₀ (hnp a haS)
      have h1 := mul_nonpos_of_nonneg_of_nonpos hw₁ (hnp b hbS)
      have h2 := mul_nonpos_of_nonneg_of_nonpos hw₂ (hnp c hcS)
      exact ⟨by linarith, by linarith, by linarith⟩
  have hmem_uv : ∀ {p : EuclideanSpace ℝ (Fin 2)} {w : ℝ},
      p ∈ S → w * orient u v p = 0 → w ≠ 0 → p = u ∨ p = v :=
    fun hp hmul hw ↦ hzero_of_pos hp ((mul_eq_zero.mp hmul).resolve_left hw)
  have hu_in : u ∈ t := by
    by_contra hu_not
    have ha_ne : a ≠ u := fun h ↦ hu_not (by simp [ht_eq, h])
    have hb_ne : b ≠ u := fun h ↦ hu_not (by simp [ht_eq, h])
    have hc_ne : c ≠ u := fun h ↦ hu_not (by simp [ht_eq, h])
    have hwa : w₀ = 0 ∨ a = v := by_cases Or.inl
      (fun hw ↦ Or.inr ((hmem_uv haS hprod0.1 hw).resolve_left ha_ne))
    have hwb : w₁ = 0 ∨ b = v := by_cases Or.inl
      (fun hw ↦ Or.inr ((hmem_uv hbS hprod0.2.1 hw).resolve_left hb_ne))
    have hwc : w₂ = 0 ∨ c = v := by_cases Or.inl
      (fun hw ↦ Or.inr ((hmem_uv hcS hprod0.2.2 hw).resolve_left hc_ne))
    have hm_v : m = v := by
      rw [hm_eq]
      have h0' : w₀ • a = w₀ • v := hwa.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
      have h1' : w₁ • b = w₁ • v := hwb.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
      have h2' : w₂ • c = w₂ • v := hwc.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
      rw [h0', h1', h2', ← add_smul, ← add_smul, hsum, one_smul]
    apply huv; ext i
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) hm_v
    simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; linarith
  have hv_in : v ∈ t := by
    by_contra hv_not
    have ha_ne : a ≠ v := fun h ↦ hv_not (by simp [ht_eq, h])
    have hb_ne : b ≠ v := fun h ↦ hv_not (by simp [ht_eq, h])
    have hc_ne : c ≠ v := fun h ↦ hv_not (by simp [ht_eq, h])
    have hwa : w₀ = 0 ∨ a = u := by_cases Or.inl
      (fun hw ↦ Or.inr ((hmem_uv haS hprod0.1 hw).resolve_right ha_ne))
    have hwb : w₁ = 0 ∨ b = u := by_cases Or.inl
      (fun hw ↦ Or.inr ((hmem_uv hbS hprod0.2.1 hw).resolve_right hb_ne))
    have hwc : w₂ = 0 ∨ c = u := by_cases Or.inl
      (fun hw ↦ Or.inr ((hmem_uv hcS hprod0.2.2 hw).resolve_right hc_ne))
    have hm_u : m = u := by
      rw [hm_eq]
      have h0' : w₀ • a = w₀ • u := hwa.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
      have h1' : w₁ • b = w₁ • u := hwb.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
      have h2' : w₂ • c = w₂ • u := hwc.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
      rw [h0', h1', h2', ← add_smul, ← add_smul, hsum, one_smul]
    apply huv; ext i
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) hm_u
    simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; linarith
  exact T.mk_mem_edges_iff.mpr ⟨huv, t, ht, hu_in, hv_in⟩

/-- Every non-hull edge of `T` is shared by two triangles on opposite sides of `u v`. -/
theorem PlanarTriangulation.exists_two_tris_of_not_isHullEdge
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : PlanarTriangulation S)
    {u v : EuclideanSpace ℝ (Fin 2)} (he : s(u, v) ∈ T.edges) (hnh : ¬ IsHullEdge S u v) :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      ({u, v, x} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris ∧
      ({u, v, y} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris ∧
      0 < orient u v x ∧ orient u v y < 0 := by
  obtain ⟨hu, hv, huv⟩ := T.endpoints_of_mem_edges he
  have hboth : (∃ p ∈ S, 0 < orient u v p) ∧ (∃ q ∈ S, orient u v q < 0) := by
    by_contra h
    apply hnh
    refine ⟨hu, hv, huv, ?_⟩
    by_cases hp : ∃ p ∈ S, 0 < orient u v p
    · left
      intro q hq
      by_contra hneg
      exact h ⟨hp, q, hq, not_le.mp hneg⟩
    · right
      intro p hpS
      exact not_lt.mp (fun hpos ↦ hp ⟨p, hpS, hpos⟩)
  rcases hboth with ⟨⟨p, hpS, hpos⟩, ⟨q, hqS, hneg⟩⟩
  obtain ⟨x, hx_tri, hx_side⟩ :=
    T.exists_tri_on_side he (subset_convexHull ℝ _ hpS) hpos.ne'
  obtain ⟨y, hy_tri, hy_side⟩ :=
    T.exists_tri_on_side he (subset_convexHull ℝ _ hqS) hneg.ne
  exact ⟨x, y, hx_tri, hy_tri, by nlinarith, by nlinarith⟩

/-- Any triangle of `T` containing an edge `s(u, v)` whose two adjacent triangles are `{u, v, x}`
and `{u, v, y}` (on opposite sides of `u v`) must equal one of them. -/
theorem PlanarTriangulation.eq_of_mem_tris_containing_edge
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : PlanarTriangulation S)
    {u v x y : EuclideanSpace ℝ (Fin 2)}
    (hx : ({u, v, x} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (hy : ({u, v, y} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (hside : orient u v x * orient u v y < 0)
    {t : Finset (EuclideanSpace ℝ (Fin 2))} (ht : t ∈ T.tris) (hu : u ∈ t) (hv : v ∈ t) :
    t = {u, v, x} ∨ t = {u, v, y} := by
  have huv : u ≠ v := by rintro rfl; simp at hside
  obtain ⟨w, _, _, rfl⟩ := T.exists_third_vertex ht hu hv huv
  have hne : orient u v w ≠ 0 := T.orient_ne_zero_of_mem_tris ht
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hside.ne) with hxneg | hxpos
  · have hypos : 0 < orient u v y := by nlinarith
    rcases lt_or_gt_of_ne hne with hwneg | hwpos
    · left; rw [T.tri_unique_on_side ht hx (mul_pos_of_neg_of_neg hwneg hxneg)]
    · right; rw [T.tri_unique_on_side ht hy (mul_pos hwpos hypos)]
  · have hyneg : orient u v y < 0 := by nlinarith
    rcases lt_or_gt_of_ne hne with hwneg | hwpos
    · right; rw [T.tri_unique_on_side ht hy (mul_pos_of_neg_of_neg hwneg hyneg)]
    · left; rw [T.tri_unique_on_side ht hx (mul_pos hwpos hxpos)]

/-! ### Empty Convex Quadrilaterals and Constructive Unit Flips -/

/-- Four points `u, u₂, v, v₂ ∈ S` form an **empty convex quadrilateral** with diagonals `u v` and
`u₂ v₂` (`main.tex:119`). -/
@[expose] def IsEmptyConvexQuad (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (u u₂ v v₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  u ∈ S ∧ u₂ ∈ S ∧ v ∈ S ∧ v₂ ∈ S ∧ SegmentsCross u v u₂ v₂ ∧
    ∀ p ∈ S, p ∈ convexHull ℝ ({u, u₂, v, v₂} : Set (EuclideanSpace ℝ (Fin 2))) →
      p ∈ ({u, u₂, v, v₂} : Finset (EuclideanSpace ℝ (Fin 2)))

/-- Convex-quad diagonal decomposition: when `orient u v x * orient u v y < 0` and
`orient x y u * orient x y v < 0`, the union of the two triangles on diagonal `u v` equals the
union of the two triangles on diagonal `x y`. -/
theorem convexQuad_union_eq {u v x y : EuclideanSpace ℝ (Fin 2)}
    (h1 : orient u v x * orient u v y < 0) (h2 : orient x y u * orient x y v < 0) :
    convexHull ℝ ({u, v, x} : Set (EuclideanSpace ℝ (Fin 2))) ∪
      convexHull ℝ ({u, v, y} : Set (EuclideanSpace ℝ (Fin 2))) =
    convexHull ℝ ({x, y, u} : Set (EuclideanSpace ℝ (Fin 2))) ∪
      convexHull ℝ ({x, y, v} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hsub : ∀ {a b c d : EuclideanSpace ℝ (Fin 2)},
      orient a b c * orient a b d < 0 → orient c d a * orient c d b < 0 →
      convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        convexHull ℝ ({c, d, a} : Set (EuclideanSpace ℝ (Fin 2))) ∪
          convexHull ℝ ({c, d, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro a b c d hab hcd p hp
    rcases (mem_convexHull_triple_iff_bary).mp hp with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
    have hcross : SegmentsCross a b c d := segmentsCross_of_orient hab hcd
    rcases hcross.exists_inter with ⟨z, hzab, hzcd⟩
    have hz_cd : z ∈ segment ℝ c d := openSegment_subset_segment ℝ c d hzcd
    have hz_pair : z ∈ convexHull ℝ ({c, d} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rwa [convexHull_pair]
    rw [openSegment_eq_image] at hzab
    rcases hzab with ⟨lam, ⟨hlam0, hlam1⟩, hlamz⟩
    have hz_in_cda : z ∈ convexHull ℝ ({c, d, a} : Set (EuclideanSpace ℝ (Fin 2))) :=
      convexHull_mono (by rintro q (rfl | rfl) <;> simp) hz_pair
    have hz_in_cdb : z ∈ convexHull ℝ ({c, d, b} : Set (EuclideanSpace ℝ (Fin 2))) :=
      convexHull_mono (by rintro q (rfl | rfl) <;> simp) hz_pair
    by_cases hcmp : w₁ * (1 - lam) ≤ w₀ * lam
    · left
      have hsub_azc : convexHull ℝ ({a, z, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          convexHull ℝ ({c, d, a} : Set (EuclideanSpace ℝ (Fin 2))) :=
        convexHull_min (by
          rintro q (rfl | rfl | rfl)
          · exact subset_convexHull ℝ _ (by simp)
          · exact hz_in_cda
          · exact subset_convexHull ℝ _ (by simp)) (convex_convexHull ℝ _)
      apply hsub_azc
      rw [mem_convexHull_triple_iff_bary]
      refine ⟨w₀ - w₁ * (1 - lam) / lam, w₁ / lam, w₂, ?_, by positivity, hw₂, ?_, ?_⟩
      · rw [sub_nonneg, div_le_iff₀ hlam0]; linarith
      · field_simp [hlam0.ne']; linear_combination lam * hsum
      · rw [← hlamz]; ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hlam0.ne']; ring
    · right
      have hsub_bzc : convexHull ℝ ({b, z, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          convexHull ℝ ({c, d, b} : Set (EuclideanSpace ℝ (Fin 2))) :=
        convexHull_min (by
          rintro q (rfl | rfl | rfl)
          · exact subset_convexHull ℝ _ (by simp)
          · exact hz_in_cdb
          · exact subset_convexHull ℝ _ (by simp)) (convex_convexHull ℝ _)
      apply hsub_bzc
      rw [mem_convexHull_triple_iff_bary]
      have h1lam : 0 < 1 - lam := by linarith
      refine ⟨w₁ - w₀ * lam / (1 - lam), w₀ / (1 - lam), w₂, ?_, by positivity, hw₂, ?_, ?_⟩
      · rw [sub_nonneg, div_le_iff₀ h1lam]; linarith
      · field_simp [h1lam.ne']; linear_combination (1 - lam) * hsum
      · rw [← hlamz]; ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h1lam.ne']; ring
  apply Set.Subset.antisymm
  · refine Set.union_subset (hsub h1 h2) ?_
    have h2' : orient y x u * orient y x v < 0 := by
      rw [orient_swap_12 x y u, orient_swap_12 x y v]; nlinarith
    have h1' : orient u v y * orient u v x < 0 := by linarith
    have h := hsub h1' h2'
    have hs1 : ({y, x, u} : Set (EuclideanSpace ℝ (Fin 2))) = {x, y, u} := by
      ext p; simp [or_left_comm]
    have hs2 : ({y, x, v} : Set (EuclideanSpace ℝ (Fin 2))) = {x, y, v} := by
      ext p; simp [or_left_comm]
    simpa only [hs1, hs2] using h
  · refine Set.union_subset (hsub h2 h1) ?_
    have h1' : orient v u x * orient v u y < 0 := by
      rw [orient_swap_12 u v x, orient_swap_12 u v y]; nlinarith
    have h2' : orient x y v * orient x y u < 0 := by linarith
    have h := hsub h2' h1'
    have hs1 : ({v, u, x} : Set (EuclideanSpace ℝ (Fin 2))) = {u, v, x} := by
      ext p; simp [or_left_comm]
    have hs2 : ({v, u, y} : Set (EuclideanSpace ℝ (Fin 2))) = {u, v, y} := by
      ext p; simp [or_left_comm]
    simpa only [hs1, hs2] using h

/-- The two triangles on opposite sides of diagonal `x y` intersect exactly in `convexHull {x, y}`.
-/
theorem convexQuad_inter_eq {x y u v : EuclideanSpace ℝ (Fin 2)}
    (h : orient x y u * orient x y v < 0) :
    convexHull ℝ ({x, y, u} : Set (EuclideanSpace ℝ (Fin 2))) ∩
      convexHull ℝ ({x, y, v} : Set (EuclideanSpace ℝ (Fin 2))) =
    convexHull ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 2))) := by
  apply Set.Subset.antisymm
  · rintro p ⟨hpu, hpv⟩
    have hne_u : orient x y u ≠ 0 := left_ne_zero_of_mul h.ne
    have hne_v : orient x y v ≠ 0 := right_ne_zero_of_mul h.ne
    have hsu := (mem_convexHull_triple_iff_orient hne_u).mp hpu
    have hsv := (mem_convexHull_triple_iff_orient hne_v).mp hpv
    have h0 : orient x y p = 0 := by
      rcases hsu with ⟨hu, _, _, hp1⟩ | ⟨hu, _, _, hp1⟩ <;>
        rcases hsv with ⟨hv, _, _, hp2⟩ | ⟨hv, _, _, hp2⟩ <;> nlinarith
    rcases (mem_convexHull_triple_iff_bary).mp hpu with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
    have hw₂0 : w₂ = 0 := by
      rw [orient_bary3 x y x y u hsum, orient_self_13, orient_self_23, mul_zero, mul_zero,
        zero_add, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_right hne_u
    rw [hw₂0, zero_smul, add_zero]
    rw [hw₂0, add_zero] at hsum
    rw [convexHull_pair, segment_eq_image]
    refine ⟨w₁, ⟨hw₁, by linarith⟩, ?_⟩
    have hw₀' : w₀ = 1 - w₁ := by linarith
    rw [hw₀']
  · exact Set.subset_inter (convexHull_mono (by rintro q (rfl | rfl) <;> simp))
      (convexHull_mono (by rintro q (rfl | rfl) <;> simp))

private lemma ne_of_segmentsCross_tri {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S) {u v x y : EuclideanSpace ℝ (Fin 2)}
    (h1 : ({u, v, x} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (hcross : SegmentsCross u v x y) :
    u ≠ v ∧ x ≠ y := by
  refine ⟨by rintro rfl; have := T.orient_ne_zero_of_mem_tris h1; simp at this, ?_⟩
  rintro rfl
  rcases hcross.exists_inter with ⟨z, hz1, hz2⟩
  rw [openSegment_eq_image] at hz2
  rcases hz2 with ⟨t, _, hzx⟩
  dsimp only at hzx
  have hzx' : z = x := by rw [← hzx, ← add_smul, sub_add_cancel, one_smul]
  have hx_uv : x ∈ convexHull ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [convexHull_pair]; exact hzx' ▸ openSegment_subset_segment ℝ u v hz1
  exact T.orient_ne_zero_of_mem_tris h1 (orient_eq_zero_of_mem_convexHull_pair hx_uv)

/-- Constructive unit flip of diagonal `u v` to `x y` inside an empty convex quadrilateral formed by
adjacent triangles `{u, v, x}` and `{u, v, y}` of `T`. -/
noncomputable def PlanarTriangulation.unitFlip {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S)
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {u v x y : EuclideanSpace ℝ (Fin 2)}
    (h1 : ({u, v, x} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (h2 : ({u, v, y} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (hcross : SegmentsCross u v x y) :
    PlanarTriangulation S := by
  classical
  have huS : u ∈ S := T.subset_pts _ h1 (by simp)
  have hvS : v ∈ S := T.subset_pts _ h1 (by simp)
  have hxS : x ∈ S := T.subset_pts _ h1 (by simp)
  have hyS : y ∈ S := T.subset_pts _ h2 (by simp)
  obtain ⟨huv, hxy⟩ := ne_of_segmentsCross_tri T h1 hcross
  obtain ⟨h1_or, h2_or⟩ := (segmentsCross_iff_orient hgp huS hvS hxS hyS huv hxy).mp hcross
  obtain ⟨hux, huy, hvx, hvy⟩ :=
    disjoint_endpoints_of_segmentsCross hgp huS hvS hxS hyS huv hxy hcross
  have hqunion := convexQuad_union_eq h1_or h2_or
  let q₁ : Finset (EuclideanSpace ℝ (Fin 2)) := {u, v, x}
  let q₂ : Finset (EuclideanSpace ℝ (Fin 2)) := {u, v, y}
  let n₁ : Finset (EuclideanSpace ℝ (Fin 2)) := {x, y, u}
  let n₂ : Finset (EuclideanSpace ℝ (Fin 2)) := {x, y, v}
  have h_empty_new : ∀ (a b : EuclideanSpace ℝ (Fin 2)),
      (a = u ∧ b = v ∨ a = v ∧ b = u) →
      ∀ p ∈ S, p ∈ convexHull ℝ ({x, y, a} : Set (EuclideanSpace ℝ (Fin 2))) →
        p ∈ ({x, y, a} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) p hpS hpm
    · have hpm_u : p ∈ convexHull ℝ ({a, b, x} : Set _) ∪ convexHull ℝ ({a, b, y} : Set _) := by
        rw [hqunion]; exact Or.inl hpm
      have hp_four : p ∈ ({a, b, x, y} : Finset (EuclideanSpace ℝ (Fin 2))) := by
        rcases hpm_u with h | h
        · have := T.empty_tri _ h1 p hpS (by simpa using h)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
        · have := T.empty_tri _ h2 p hpS (by simpa using h)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_four ⊢
      rcases hp_four with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exfalso
        have hne := left_ne_zero_of_mul h2_or.ne
        have hs := (mem_convexHull_triple_iff_orient hne).mp hpm
        rcases hs with ⟨hu', _, _, hv'⟩ | ⟨hu', _, _, hv'⟩ <;> nlinarith
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hpm_u : p ∈ convexHull ℝ ({b, a, x} : Set _) ∪ convexHull ℝ ({b, a, y} : Set _) := by
        rw [hqunion]; exact Or.inr hpm
      have hp_four : p ∈ ({b, a, x, y} : Finset (EuclideanSpace ℝ (Fin 2))) := by
        rcases hpm_u with h | h
        · have := T.empty_tri _ h1 p hpS (by simpa using h)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
        · have := T.empty_tri _ h2 p hpS (by simpa using h)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_four ⊢
      rcases hp_four with rfl | rfl | rfl | rfl
      · exfalso
        have hne := right_ne_zero_of_mul h2_or.ne
        have hs := (mem_convexHull_triple_iff_orient hne).mp hpm
        rcases hs with ⟨hv', _, _, hu'⟩ | ⟨hv', _, _, hu'⟩ <;> nlinarith
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have h_old_new_inter : ∀ t ∈ T.tris \ {q₁, q₂}, ∀ (a b : EuclideanSpace ℝ (Fin 2)),
      (a = u ∧ b = v ∨ a = v ∧ b = u) →
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) ∩
        convexHull ℝ ({x, y, a} : Set (EuclideanSpace ℝ (Fin 2))) =
      convexHull ℝ ((t ∩ {x, y, a} : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) := by
    intro t ht a b hab_eq
    rcases Finset.mem_sdiff.mp ht with ⟨ht_tri, ht_not⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht_not
    have hnot_uv : ¬ (u ∈ t ∧ v ∈ t) := fun ⟨hu_t, hv_t⟩ ↦ by
      rcases T.eq_of_mem_tris_containing_edge h1 h2 h1_or ht_tri hu_t hv_t with h | h
      · exact ht_not.1 h
      · exact ht_not.2 h
    apply Set.Subset.antisymm
    · rintro p ⟨hpt, hpn⟩
      have hpa : orient x y a ≠ 0 ∧ orient x y a * orient x y b < 0 := by
        rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨left_ne_zero_of_mul h2_or.ne, h2_or⟩
        · exact ⟨right_ne_zero_of_mul h2_or.ne, by linarith⟩
      have hp_q : p ∈ convexHull ℝ (q₁ : Set _) ∪ convexHull ℝ (q₂ : Set _) := by
        have hq1_coe : (q₁ : Set (EuclideanSpace ℝ (Fin 2))) = {u, v, x} := by simp [q₁]
        have hq2_coe : (q₂ : Set (EuclideanSpace ℝ (Fin 2))) = {u, v, y} := by simp [q₂]
        rw [hq1_coe, hq2_coe, hqunion]
        rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hpn
        · exact Or.inr hpn
      have hhandle : ∀ {z : EuclideanSpace ℝ (Fin 2)},
          ({u, v, z} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris →
          (z = x ∨ z = y) →
          p ∈ convexHull ℝ (({u, v, z} : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) →
          p ∈ convexHull ℝ ((t ∩ {x, y, a} : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) := by
        intro z hz_tri hzx hpz
        have hp_int : p ∈ convexHull ℝ ((t ∩ {u, v, z} : Finset _) : Set _) := by
          rw [← T.inter_eq t ht_tri _ hz_tri]; exact ⟨hpt, hpz⟩
        have hz_in : z ∈ ({x, y, a} : Finset (EuclideanSpace ℝ (Fin 2))) := by
          rcases hzx with rfl | rfl <;> simp
        by_cases hb_in : b ∈ t
        · have ha_not : a ∉ t := by
            rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact fun h ↦ hnot_uv ⟨h, hb_in⟩
            · exact fun h ↦ hnot_uv ⟨hb_in, h⟩
          have hsub_bz : t ∩ {u, v, z} ⊆ {b, z} := by
            intro r hr
            rcases Finset.mem_inter.mp hr with ⟨hrt, hrq⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hrq ⊢
            rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hrq with rfl | rfl | rfl
              · exact False.elim (ha_not hrt)
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rcases hrq with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact False.elim (ha_not hrt)
              · exact Or.inr rfl
          have hp_seg : p ∈ segment ℝ b z := by
            rw [← convexHull_pair]
            exact convexHull_mono (by intro r hr; simpa using hsub_bz hr) hp_int
          rw [segment_eq_image] at hp_seg
          rcases hp_seg with ⟨lam, ⟨hlam0, hlam1⟩, hp_eq⟩
          have hz_or : orient x y z = 0 := by rcases hzx with rfl | rfl <;> simp
          have hp_or : orient x y p = (1 - lam) * orient x y b := by
            rw [← hp_eq, orient_affine_comb x y b z (1 - lam) lam (by ring), hz_or, mul_zero,
              add_zero]
          have hsign_p := (mem_convexHull_triple_iff_orient hpa.1).mp hpn
          have hlam1_eq : lam = 1 := by
            by_contra hlt
            have h1lam : 0 < 1 - lam :=
              lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr (Ne.symm hlt)).symm
            rcases hsign_p with ⟨ha_pos, _, _, hp_nn⟩ | ⟨ha_neg, _, _, hp_np⟩
            · have hb_neg : orient x y b < 0 := by nlinarith [hpa.2]
              rw [hp_or] at hp_nn; nlinarith
            · have hb_pos : 0 < orient x y b := by nlinarith [hpa.2]
              rw [hp_or] at hp_np; nlinarith
          have hpz_eq : p = z := by rw [← hp_eq, hlam1_eq]; simp
          have hz_t : z ∈ t := by
            by_contra hz_not
            have hsub_b : t ∩ {u, v, z} ⊆ {b} := by
              intro r hr
              have hr2 := hsub_bz hr
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr2 ⊢
              rcases hr2 with rfl | rfl
              · rfl
              · exact False.elim (hz_not (Finset.mem_inter.mp hr).1)
            have hp_b : p ∈ convexHull ℝ ({b} : Set (EuclideanSpace ℝ (Fin 2))) :=
              convexHull_mono (by intro r hr; simpa using hsub_b hr) hp_int
            rw [convexHull_singleton, Set.mem_singleton_iff, hpz_eq] at hp_b
            rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hzx with rfl | rfl
            · exact hvx hp_b.symm
            · exact hvy hp_b.symm
            · exact hux hp_b.symm
            · exact huy hp_b.symm
          rw [hpz_eq]
          exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hz_t, hz_in⟩))
        · have hsub_in : t ∩ {u, v, z} ⊆ t ∩ {x, y, a} := by
            intro r hr
            rcases Finset.mem_inter.mp hr with ⟨hrt, hrq⟩
            refine Finset.mem_inter.mpr ⟨hrt, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hrq ⊢
            rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hrq with rfl | rfl | rfl
              · exact Or.inr (Or.inr rfl)
              · exact False.elim (hb_in hrt)
              · rcases hzx with rfl | rfl <;> simp
            · rcases hrq with rfl | rfl | rfl
              · exact False.elim (hb_in hrt)
              · exact Or.inr (Or.inr rfl)
              · rcases hzx with rfl | rfl <;> simp
          exact convexHull_mono (by intro r hr; exact Finset.mem_coe.mpr (hsub_in hr)) hp_int
      rcases hp_q with h | h
      · exact hhandle h1 (Or.inl rfl) h
      · exact hhandle h2 (Or.inr rfl) h
    · exact Set.subset_inter
        (convexHull_mono (by intro r hr; exact Finset.mem_coe.mpr (Finset.mem_inter.mp hr).1))
        (convexHull_mono (by
          intro r hr; have := (Finset.mem_inter.mp hr).2; simpa using this))
  refine
    { tris := (T.tris \ {q₁, q₂}) ∪ {n₁, n₂}
      subset_pts := fun t ht ↦ ?_
      card_eq_three := fun t ht ↦ ?_
      not_collinear := fun t ht ↦ ?_
      empty_tri := fun t ht p hpS hpm ↦ ?_
      inter_eq := fun t₁ ht₁ t₂ ht₂ ↦ ?_
      union_eq := ?_ }
  · rcases Finset.mem_union.mp ht with ht | ht
    · exact T.subset_pts t (Finset.mem_sdiff.mp ht).1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;>
      · intro p hp; simp only [n₁, n₂, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
  · rcases Finset.mem_union.mp ht with ht | ht
    · exact T.card_eq_three t (Finset.mem_sdiff.mp ht).1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · simp only [n₁]
        rw [Finset.card_insert_of_notMem (by simp [hxy, hux.symm]), Finset.card_pair huy.symm]
      · simp only [n₂]
        rw [Finset.card_insert_of_notMem (by simp [hxy, hvx.symm]), Finset.card_pair hvy.symm]
  · rcases Finset.mem_union.mp ht with ht | ht
    · exact T.not_collinear t (Finset.mem_sdiff.mp ht).1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · simp only [n₁, Finset.coe_insert, Finset.coe_singleton]
        exact (orient_ne_zero_iff_not_collinear x y u).mp (left_ne_zero_of_mul h2_or.ne)
      · simp only [n₂, Finset.coe_insert, Finset.coe_singleton]
        exact (orient_ne_zero_iff_not_collinear x y v).mp (right_ne_zero_of_mul h2_or.ne)
  · rcases Finset.mem_union.mp ht with ht | ht
    · exact T.empty_tri t (Finset.mem_sdiff.mp ht).1 p hpS hpm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact h_empty_new u v (Or.inl ⟨rfl, rfl⟩) p hpS (by simpa [n₁] using hpm)
      · exact h_empty_new v u (Or.inr ⟨rfl, rfl⟩) p hpS (by simpa [n₂] using hpm)
  · rcases Finset.mem_union.mp ht₁ with h₁' | h₁' <;>
      rcases Finset.mem_union.mp ht₂ with h₂' | h₂'
    · exact T.inter_eq t₁ (Finset.mem_sdiff.mp h₁').1 t₂ (Finset.mem_sdiff.mp h₂').1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h₂'
      rcases h₂' with rfl | rfl
      · exact (by simpa only [n₁, Finset.coe_insert, Finset.coe_singleton] using
          h_old_new_inter t₁ h₁' u v (Or.inl ⟨rfl, rfl⟩))
      · exact (by simpa only [n₂, Finset.coe_insert, Finset.coe_singleton] using
          h_old_new_inter t₁ h₁' v u (Or.inr ⟨rfl, rfl⟩))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h₁'
      rw [Set.inter_comm, Finset.inter_comm]
      rcases h₁' with rfl | rfl
      · exact (by simpa only [n₁, Finset.coe_insert, Finset.coe_singleton] using
          h_old_new_inter t₂ h₂' u v (Or.inl ⟨rfl, rfl⟩))
      · exact (by simpa only [n₂, Finset.coe_insert, Finset.coe_singleton] using
          h_old_new_inter t₂ h₂' v u (Or.inr ⟨rfl, rfl⟩))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h₁' h₂'
      rcases h₁' with rfl | rfl <;> rcases h₂' with rfl | rfl
      · simp only [Set.inter_self, Finset.inter_self]
      · have hint : n₁ ∩ n₂ = {x, y} := by
          ext p; simp only [n₁, n₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp1 | hp1 | hp1, hp2 | hp2 | hp2⟩ <;> simp_all
          · rintro (rfl | rfl) <;> simp
        rw [hint]
        simpa only [n₁, n₂, Finset.coe_insert, Finset.coe_singleton] using convexQuad_inter_eq h2_or
      · have hint : n₂ ∩ n₁ = {x, y} := by
          ext p; simp only [n₁, n₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp1 | hp1 | hp1, hp2 | hp2 | hp2⟩ <;> simp_all
          · rintro (rfl | rfl) <;> simp
        rw [hint, Set.inter_comm]
        simpa only [n₁, n₂, Finset.coe_insert, Finset.coe_singleton] using convexQuad_inter_eq h2_or
      · simp only [Set.inter_self, Finset.inter_self]
  · rw [← T.union_eq]
    ext p
    simp only [Set.mem_iUnion, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨t, ⟨ht, _, _⟩ | (rfl | rfl), hp⟩
      · exact ⟨t, ht, hp⟩
      · have hp' : p ∈ convexHull ℝ ({x, y, u} : Set _) := by
          simpa only [n₁, Finset.coe_insert, Finset.coe_singleton] using hp
        have hpm : p ∈ convexHull ℝ ({u, v, x} : Set _) ∪ convexHull ℝ ({u, v, y} : Set _) := by
          rw [hqunion]; exact Or.inl hp'
        rcases hpm with h | h
        · exact ⟨q₁, h1, by simpa only [q₁, Finset.coe_insert, Finset.coe_singleton] using h⟩
        · exact ⟨q₂, h2, by simpa only [q₂, Finset.coe_insert, Finset.coe_singleton] using h⟩
      · have hp' : p ∈ convexHull ℝ ({x, y, v} : Set _) := by
          simpa only [n₂, Finset.coe_insert, Finset.coe_singleton] using hp
        have hpm : p ∈ convexHull ℝ ({u, v, x} : Set _) ∪ convexHull ℝ ({u, v, y} : Set _) := by
          rw [hqunion]; exact Or.inr hp'
        rcases hpm with h | h
        · exact ⟨q₁, h1, by simpa only [q₁, Finset.coe_insert, Finset.coe_singleton] using h⟩
        · exact ⟨q₂, h2, by simpa only [q₂, Finset.coe_insert, Finset.coe_singleton] using h⟩
    · rintro ⟨t, ht, hp⟩
      by_cases ht1 : t = q₁
      · subst ht1
        have hp' : p ∈ convexHull ℝ ({u, v, x} : Set _) := by
          simpa only [q₁, Finset.coe_insert, Finset.coe_singleton] using hp
        have hpm : p ∈ convexHull ℝ ({x, y, u} : Set _) ∪ convexHull ℝ ({x, y, v} : Set _) := by
          rw [← hqunion]; exact Or.inl hp'
        rcases hpm with h | h
        · exact ⟨n₁, Or.inr (Or.inl rfl),
            by simpa only [n₁, Finset.coe_insert, Finset.coe_singleton] using h⟩
        · exact ⟨n₂, Or.inr (Or.inr rfl),
            by simpa only [n₂, Finset.coe_insert, Finset.coe_singleton] using h⟩
      · by_cases ht2 : t = q₂
        · subst ht2
          have hp' : p ∈ convexHull ℝ ({u, v, y} : Set _) := by
            simpa only [q₂, Finset.coe_insert, Finset.coe_singleton] using hp
          have hpm : p ∈ convexHull ℝ ({x, y, u} : Set _) ∪ convexHull ℝ ({x, y, v} : Set _) := by
            rw [← hqunion]; exact Or.inr hp'
          rcases hpm with h | h
          · exact ⟨n₁, Or.inr (Or.inl rfl),
              by simpa only [n₁, Finset.coe_insert, Finset.coe_singleton] using h⟩
          · exact ⟨n₂, Or.inr (Or.inr rfl),
              by simpa only [n₂, Finset.coe_insert, Finset.coe_singleton] using h⟩
        · exact ⟨t, Or.inl ⟨ht, ht1, ht2⟩, hp⟩

/-- Triangle set of `T.unitFlip`. -/
theorem PlanarTriangulation.unitFlip_tris {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S)
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {u v x y : EuclideanSpace ℝ (Fin 2)}
    (h1 : ({u, v, x} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (h2 : ({u, v, y} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (hcross : SegmentsCross u v x y) :
    (T.unitFlip hgp h1 h2 hcross).tris =
      (T.tris \ {{u, v, x}, {u, v, y}}) ∪ {{x, y, u}, {x, y, v}} := by
  classical
  rfl

/-- The edge set of `T.unitFlip` replaces `s(u, v)` by `s(x, y)`. -/
theorem PlanarTriangulation.unitFlip_edges {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S)
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {u v x y : EuclideanSpace ℝ (Fin 2)}
    (h1 : ({u, v, x} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (h2 : ({u, v, y} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (hcross : SegmentsCross u v x y) :
    (T.unitFlip hgp h1 h2 hcross).edges =
      insert s(x, y) (T.edges.erase s(u, v)) := by
  classical
  have huS : u ∈ S := T.subset_pts _ h1 (by simp)
  have hvS : v ∈ S := T.subset_pts _ h1 (by simp)
  have hxS : x ∈ S := T.subset_pts _ h1 (by simp)
  have hyS : y ∈ S := T.subset_pts _ h2 (by simp)
  obtain ⟨huv, hxy⟩ := ne_of_segmentsCross_tri T h1 hcross
  obtain ⟨h1_or, _⟩ := (segmentsCross_iff_orient hgp huS hvS hxS hyS huv hxy).mp hcross
  obtain ⟨hux, huy, hvx, hvy⟩ :=
    disjoint_endpoints_of_segmentsCross hgp huS hvS hxS hyS huv hxy hcross
  ext e
  rcases e with ⟨a, b⟩
  rw [PlanarTriangulation.mk_mem_edges_iff, PlanarTriangulation.unitFlip_tris,
    Finset.mem_insert, Finset.mem_erase, PlanarTriangulation.mk_mem_edges_iff]
  constructor
  · rintro ⟨hab, t, ht, ha, hb⟩
    rcases Finset.mem_union.mp ht with ht | ht
    · rcases Finset.mem_sdiff.mp ht with ⟨ht_tri, ht_not⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht_not
      right
      refine ⟨?_, hab, t, ht_tri, ha, hb⟩
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases T.eq_of_mem_tris_containing_edge h1 h2 h1_or ht_tri ha hb with rfl | rfl
        · exact ht_not.1 rfl
        · exact ht_not.2 rfl
      · rcases T.eq_of_mem_tris_containing_edge h1 h2 h1_or ht_tri hb ha with rfl | rfl
        · exact ht_not.1 rfl
        · exact ht_not.2 rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      have hpair_ne : ∀ {p q : EuclideanSpace ℝ (Fin 2)},
          (p = x ∨ p = y) → (q = u ∨ q = v) → s(p, q) ≠ s(u, v) ∧ s(q, p) ≠ s(u, v) := by
        intro p q hp hq
        have h1' : s(p, q) ≠ s(u, v) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨hp', _⟩ | ⟨hp', _⟩ <;> rcases hp with h | h
          · exact hux (hp'.symm.trans h)
          · exact huy (hp'.symm.trans h)
          · exact hvx (hp'.symm.trans h)
          · exact hvy (hp'.symm.trans h)
        exact ⟨h1', by rwa [Sym2.eq_swap]⟩
      rcases ht with rfl | rfl <;>
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hab ⊢
        · exact absurd rfl hab
        · exact Or.inl rfl
        · exact Or.inr ⟨(hpair_ne (Or.inl rfl) (by tauto)).1, hab, {u, v, x}, h1, by simp, by simp⟩
        · exact Or.inl Sym2.eq_swap
        · exact absurd rfl hab
        · exact Or.inr ⟨(hpair_ne (Or.inr rfl) (by tauto)).1, hab, {u, v, y}, h2, by simp, by simp⟩
        · exact Or.inr ⟨(hpair_ne (Or.inl rfl) (by tauto)).2, hab, {u, v, x}, h1, by simp, by simp⟩
        · exact Or.inr ⟨(hpair_ne (Or.inr rfl) (by tauto)).2, hab, {u, v, y}, h2, by simp, by simp⟩
        · exact absurd rfl hab
  · rintro (heq | ⟨hne_uv, hab, t, ht_tri, ha, hb⟩)
    · rcases Sym2.eq_iff.mp heq with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · rw [ha', hb']; exact ⟨hxy, {x, y, u}, Finset.mem_union_right _ (by simp), by simp, by simp⟩
      · rw [ha', hb']
        exact ⟨hxy.symm, {x, y, u}, Finset.mem_union_right _ (by simp), by simp, by simp⟩
    · by_cases ht1 : t = {u, v, x}
      · rw [ht1] at ha hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hab hne_uv ⊢
        · exact absurd rfl hab
        · exact absurd rfl hne_uv
        · exact ⟨hab, {x, y, u}, Finset.mem_union_right _ (by simp), by simp, by simp⟩
        · exact absurd Sym2.eq_swap hne_uv
        · exact absurd rfl hab
        · exact ⟨hab, {x, y, v}, Finset.mem_union_right _ (by simp), by simp, by simp⟩
        · exact ⟨hab, {x, y, u}, Finset.mem_union_right _ (by simp), by simp, by simp⟩
        · exact ⟨hab, {x, y, v}, Finset.mem_union_right _ (by simp), by simp, by simp⟩
        · exact absurd rfl hab
      · by_cases ht2 : t = {u, v, y}
        · rw [ht2] at ha hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
            rw [ha, hb] at hab hne_uv ⊢
          · exact absurd rfl hab
          · exact absurd rfl hne_uv
          · exact ⟨hab, {x, y, u}, Finset.mem_union_right _ (by simp), by simp, by simp⟩
          · exact absurd Sym2.eq_swap hne_uv
          · exact absurd rfl hab
          · exact ⟨hab, {x, y, v}, Finset.mem_union_right _ (by simp), by simp, by simp⟩
          · exact ⟨hab, {x, y, u}, Finset.mem_union_right _ (by simp), by simp, by simp⟩
          · exact ⟨hab, {x, y, v}, Finset.mem_union_right _ (by simp), by simp, by simp⟩
          · exact absurd rfl hab
        · exact ⟨hab, t, Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨ht_tri, by simp [ht1, ht2]⟩), ha, hb⟩

end Papers.arxiv_2603_21293
