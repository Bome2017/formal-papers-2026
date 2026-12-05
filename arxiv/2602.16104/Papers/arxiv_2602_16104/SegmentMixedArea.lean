module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren Gerrity, Ivan Soprunov, "On the
   discrete Heine-Shephard problem for four lattice polygons", arXiv:2602.16104,
   https://arxiv.org/abs/2602.16104. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16104.MixedArea
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.MixedVolume.Positivity

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Segment Mixed Areas and Vanishing Characterization

This module formalizes segment area and mixed area determinant formulas, the zero-mixed-area
characterization (`normMixedArea_eq_zero_iff`), and the lattice-segment characterization of
zero-area nonempty lattice polygons from Section 2 of `arXiv:2602.16104`
(`HS-problem-four-polygons-2-9-26.tex`).

## Main declarations

- `normVol2_segment`, `normVol2_latticeSeg`: zero area of segments.
- `normMixedArea_segment_zero`, `normMixedArea_segment`, `normMixedArea_latticeSeg`,
  `normMixedArea_latticeSeg_zero`: determinant formulas for mixed areas of segments.
- `normMixedArea_eq_zero_iff`, `normMixedArea_eq_zero_iff_latticePolygon`: `V(P, Q) = 0` iff one
  body is a point or both are parallel nondegenerate segments.
- `IsLatticePolygon.extremePoints_subset_range`,
  `IsLatticePolygon.eq_latticeSeg_of_normVol2_eq_zero`, `volumeReal_segment_fin_one`:
  extreme-point and 1-dimensional volume helpers.

## Source correspondence (`HS-problem-four-polygons-2-9-26.tex`)

- Section 2 (`\label{e:polarization-2}` and following paragraph): `normMixedArea_latticeSeg`,
  `normMixedArea_eq_zero_iff`, `normMixedArea_eq_zero_iff_latticePolygon`,
  `IsLatticePolygon.eq_latticeSeg_of_normVol2_eq_zero`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Sections 4 and 6).
-/

public section

open AlgebraicGeometry MeasureTheory Metric Set
open scoped BigOperators Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_16104

/-! ### Segments, 1D segment length volume, and zero-area polygons -/

/-- Any line segment in `ℝ²` has zero normalized area. -/
theorem normVol2_segment (a b : EuclideanSpace ℝ (Fin 2)) : normVol2 (segment ℝ a b) = 0 := by
  rw [normVol2_def]
  let s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := affineSpan ℝ ({a, b} : Set _)
  have hs_ne : (s : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨a, subset_affineSpan ℝ _ (by simp)⟩
  have hs_ne_top : s ≠ ⊤ := by
    intro htop
    have hdir : s.direction = ⊤ :=
      (AffineSubspace.direction_eq_top_iff_of_nonempty hs_ne).mpr htop
    have hfin : Module.finrank ℝ s.direction = 2 := by
      rw [hdir, finrank_top, finrank_euclideanSpace_fin]
    have hv : s.direction = ℝ ∙ (a - b) := by
      rw [show s = affineSpan ℝ ({a, b} : Set _) from rfl, direction_affineSpan,
        vectorSpan_pair]
      rfl
    have hle : Module.finrank ℝ s.direction ≤ 1 := by
      rw [hv]
      by_cases hab : a - b = 0
      · rw [hab, Submodule.span_zero_singleton, finrank_bot]
        exact zero_le_one
      · rw [finrank_span_singleton hab]
    omega
  have hsub : segment ℝ a b ⊆ (s : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← convexHull_pair]
    exact convexHull_subset_affineSpan _
  have h0 : volume.real (segment ℝ a b) = 0 := by
    refine measureReal_mono_null hsub ?_ ?_
    · rw [Measure.real, Measure.addHaar_affineSubspace volume s hs_ne_top, ENNReal.toReal_zero]
    · rw [Measure.addHaar_affineSubspace volume s hs_ne_top]; exact ENNReal.zero_ne_top
  rw [h0, mul_zero]

/-- Any lattice segment has zero normalized area. -/
theorem normVol2_latticeSeg (a b : Fin 2 → ℤ) : normVol2 (latticeSeg a b) = 0 := by
  rw [latticeSeg_def]
  exact normVol2_segment _ _

/-- One-dimensional Lebesgue volume of a closed segment in `EuclideanSpace ℝ (Fin 1)` equals the
distance between its endpoints. -/
theorem volumeReal_segment_fin_one (p q : EuclideanSpace ℝ (Fin 1)) :
    volume.real (segment ℝ p q) = ‖q - p‖ := by
  have hseg_icc : segment ℝ p q =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (min (p 0) (q 0)) (max (p 0) (q 0))} := by
    ext x
    constructor
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hmin_le : min (p 0) (q 0) ≤ s * p 0 + t * q 0 := by
        have h1 : s * min (p 0) (q 0) ≤ s * p 0 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hs
        have h2 : t * min (p 0) (q 0) ≤ t * q 0 :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) ht
        calc min (p 0) (q 0) = (s + t) * min (p 0) (q 0) := by rw [hst, one_mul]
          _ = s * min (p 0) (q 0) + t * min (p 0) (q 0) := by ring
          _ ≤ s * p 0 + t * q 0 := add_le_add h1 h2
      have hle_max : s * p 0 + t * q 0 ≤ max (p 0) (q 0) := by
        have h1 : s * p 0 ≤ s * max (p 0) (q 0) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hs
        have h2 : t * q 0 ≤ t * max (p 0) (q 0) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) ht
        calc s * p 0 + t * q 0 ≤ s * max (p 0) (q 0) + t * max (p 0) (q 0) := add_le_add h1 h2
          _ = (s + t) * max (p 0) (q 0) := by ring
          _ = max (p 0) (q 0) := by rw [hst, one_mul]
      exact ⟨hmin_le, hle_max⟩
    · intro hx
      simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hx
      by_cases hpq : p 0 = q 0
      · have heq : p = q := by ext i; fin_cases i; exact hpq
        rw [← hpq, min_self, max_self] at hx
        have hxp0 : x 0 = p 0 := le_antisymm hx.2 hx.1
        have hxp : x = p := by ext i; fin_cases i; exact hxp0
        rw [hxp, heq]; exact left_mem_segment ℝ q q
      · let t : ℝ := (x 0 - p 0) / (q 0 - p 0)
        have ht_bnd : t ∈ Icc (0 : ℝ) 1 := by
          rcases lt_or_gt_of_ne hpq with hlt1 | hgt1
          · rw [min_eq_left hlt1.le, max_eq_right hlt1.le] at hx
            exact ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt1).le,
              (div_le_one (sub_pos.mpr hlt1)).mpr (by linarith [hx.2])⟩
          · rw [min_eq_right hgt1.le, max_eq_left hgt1.le] at hx
            exact ⟨div_nonneg_of_nonpos (by linarith [hx.2]) (by linarith),
              (div_le_one_of_neg (sub_neg.mpr hgt1)).mpr (by linarith [hx.1])⟩
        refine ⟨1 - t, t, sub_nonneg.mpr ht_bnd.2, ht_bnd.1, by ring, ?_⟩
        have hx0 : (1 - t) * p 0 + t * q 0 = x 0 := by
          dsimp only [t]
          field_simp [sub_ne_zero.mpr (Ne.symm hpq)]
          ring
        ext i; fin_cases i
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hx0
  rw [hseg_icc]
  have hmv := Convex.mixedVolume_Icc_fin_one (min_le_max : min (p 0) (q 0) ≤ max (p 0) (q 0))
  rw [Convex.mixedVolume_fin_one] at hmv
  rw [hmv]
  have hnorm1 : ‖q - p‖ = |q 0 - p 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  rw [hnorm1, max_sub_min_eq_abs, abs_sub_comm]

/-- Normalized mixed area of two segments starting at `0` equals `|x 0 * y 1 - x 1 * y 0|`. -/
theorem normMixedArea_segment_zero (x y : EuclideanSpace ℝ (Fin 2)) :
    normMixedArea (segment ℝ 0 x) (segment ℝ 0 y) = |x 0 * y 1 - x 1 * y 0| := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![x 0, y 0; x 1, y 1]
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanLin M
  have hTe0 : T (EuclideanSpace.basisFun (Fin 2) ℝ 0) = x := by
    ext i
    rw [show T = Matrix.toEuclideanLin M from rfl, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct]
  have hTe1 : T (EuclideanSpace.basisFun (Fin 2) ℝ 1) = y := by
    ext i
    rw [show T = Matrix.toEuclideanLin M from rfl, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct]
  have himg0 : T '' segment ℝ 0 (EuclideanSpace.basisFun (Fin 2) ℝ 0) = segment ℝ 0 x := by
    rw [← T.coe_toAffineMap, image_segment, LinearMap.coe_toAffineMap, map_zero, hTe0]
  have himg1 : T '' segment ℝ 0 (EuclideanSpace.basisFun (Fin 2) ℝ 1) = segment ℝ 0 y := by
    rw [← T.coe_toAffineMap, image_segment, LinearMap.coe_toAffineMap, map_zero, hTe1]
  have hdet : LinearMap.det T = x 0 * y 1 - x 1 * y 0 := by
    rw [show T = Matrix.toEuclideanLin M from rfl, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) M).det = _
    rw [Matrix.det_toEuclideanCLM, Matrix.det_fin_two]
    simp [M]
    ring
  rw [← himg0, ← himg1, normMixedArea_image_linearMap, hdet, normMixedArea_def]
  have hbasis : ![segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.basisFun (Fin 2) ℝ 0),
      segment ℝ 0 (EuclideanSpace.basisFun (Fin 2) ℝ 1)] =
      fun i : Fin 2 ↦ segment ℝ 0 (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    funext i; fin_cases i <;> rfl
  rw [hbasis, Convex.mixedVolume_pos_orthogonal_segments_fin_two.1]
  ring

/-- Normalized mixed area of two arbitrary closed segments in `ℝ²`. -/
theorem normMixedArea_segment (a b c d : EuclideanSpace ℝ (Fin 2)) :
    normMixedArea (segment ℝ a b) (segment ℝ c d) =
      |(b 0 - a 0) * (d 1 - c 1) - (b 1 - a 1) * (d 0 - c 0)| := by
  have hvadd : ∀ u v : EuclideanSpace ℝ (Fin 2), segment ℝ u v = u +ᵥ segment ℝ 0 (v - u) := by
    intro u v
    simp [vadd_eq_add]
  rw [hvadd a b, hvadd c d, normMixedArea_vadd, normMixedArea_segment_zero]
  simp

/-- Normalized mixed area of two lattice segments equals `|intDet2 (b - a) (d - c)|`. -/
theorem normMixedArea_latticeSeg (a b c d : Fin 2 → ℤ) :
    normMixedArea (latticeSeg a b) (latticeSeg c d) =
      |(Polygon.intDet2 (b - a) (d - c) : ℝ)| := by
  rw [latticeSeg_def, latticeSeg_def, normMixedArea_segment, Polygon.intDet2_def]
  simp only [AlgebraicGeometry.intToEuclidean_apply, Pi.sub_apply]
  norm_cast

/-- Normalized mixed area of `latticeSeg 0 u` and `latticeSeg 0 v` equals `|u 0 * v 1 - u 1 * v 0|`.
-/
theorem normMixedArea_latticeSeg_zero (u v : Fin 2 → ℤ) :
    normMixedArea (latticeSeg 0 u) (latticeSeg 0 v) = |(u 0 * v 1 - u 1 * v 0 : ℝ)| := by
  rw [normMixedArea_latticeSeg, Polygon.intDet2_def]
  simp

private lemma segment_of_convex_compact_finrank_one {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hcomp : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K)
    (hrank : Module.finrank ℝ (vectorSpan ℝ K) = 1) :
    ∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧ K = segment ℝ a b := by
  let x₀ := hne.some
  have hx₀ : x₀ ∈ K := hne.some_mem
  have hne_sub : ¬ K.Subsingleton := by
    intro hsub
    have h0 : Module.finrank ℝ (vectorSpan ℝ K) = 0 := by
      rw [← Convex.affineDim_def, Convex.affineDim_eq_zero_iff_subsingleton]; exact hsub
    omega
  rw [Set.not_subsingleton_iff] at hne_sub
  obtain ⟨p, hpK, q, hqK, hpq⟩ := hne_sub
  let d : EuclideanSpace ℝ (Fin 2) := q - p
  have hd : d ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hd_mem : d ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hqK hpK
  have hspan : vectorSpan ℝ K = ℝ ∙ d := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · exact (Submodule.span_singleton_le_iff_mem d (vectorSpan ℝ K)).mpr hd_mem
    · rw [hrank, finrank_span_singleton hd]
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪x - x₀, d⟫ / ⟪d, d⟫
  have hφ_cont : Continuous φ := by fun_prop
  obtain ⟨a, haK, ha_min⟩ := hcomp.exists_isMinOn hne hφ_cont.continuousOn
  obtain ⟨b, hbK, hb_max⟩ := hcomp.exists_isMaxOn hne hφ_cont.continuousOn
  have hdd_pos : 0 < ⟪d, d⟫ := real_inner_self_pos.mpr hd
  have hdecomp : ∀ x ∈ K, x = x₀ + φ x • d := fun x hxK ↦ by
    have hx_mem : x - x₀ ∈ ℝ ∙ d := hspan ▸ vsub_mem_vectorSpan ℝ hxK hx₀
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hx_mem
    have ht_eq : t = φ x := by
      have h1 : ⟪x - x₀, d⟫ = t * ⟪d, d⟫ := by rw [← ht, real_inner_smul_left]
      simp only [φ, h1, mul_div_cancel_right₀ _ hdd_pos.ne']
    rw [← ht_eq]
    calc x = x₀ + (x - x₀) := by abel
      _ = x₀ + t • d := by rw [← ht]
  have hab_ne : a ≠ b := by
    intro hab
    have hconst : ∀ x ∈ K, φ x = φ a := fun x hxK ↦
      le_antisymm (hab ▸ hb_max hxK) (ha_min hxK)
    have hx_eq_a : ∀ x ∈ K, x = a := fun x hxK ↦ by
      rw [hdecomp x hxK, hdecomp a haK, hconst x hxK]
    exact hpq (by rw [hx_eq_a p hpK, hx_eq_a q hqK])
  refine ⟨a, b, hab_ne, Set.Subset.antisymm (fun x hxK ↦ ?_) (hconv.segment_subset haK hbK)⟩
  have hle : φ a ≤ φ x ∧ φ x ≤ φ b := ⟨ha_min hxK, hb_max hxK⟩
  have hlt : φ a < φ b := by
    refine lt_of_le_of_ne (ha_min hbK) fun heq ↦ hab_ne ?_
    rw [hdecomp a haK, hdecomp b hbK, heq]
  let t : ℝ := (φ x - φ a) / (φ b - φ a)
  refine ⟨1 - t, t, sub_nonneg.mpr ((div_le_one (sub_pos.mpr hlt)).mpr (by linarith)),
    div_nonneg (sub_nonneg.mpr hle.1) (sub_pos.mpr hlt).le, by ring, ?_⟩
  rw [hdecomp a haK, hdecomp b hbK, hdecomp x hxK]
  have hscalar : (1 - t) * φ a + t * φ b = φ x := by
    dsimp only [t]
    field_simp [(sub_pos.mpr hlt).ne']
    ring
  calc (1 - t) • (x₀ + φ a • d) + t • (x₀ + φ b • d)
      = x₀ + ((1 - t) * φ a + t * φ b) • d := by module
    _ = x₀ + φ x • d := by rw [hscalar]

/-- Characterization of `V(K, L) = 0` for convex bodies in `ℝ²`: either `K` is a singleton,
`L` is a singleton, or `K` and `L` are parallel nondegenerate segments. -/
theorem normMixedArea_eq_zero_iff (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    normMixedArea (K : Set (EuclideanSpace ℝ (Fin 2))) (L : Set (EuclideanSpace ℝ (Fin 2))) = 0 ↔
      (∃ x, (K : Set (EuclideanSpace ℝ (Fin 2))) = {x}) ∨
      (∃ y, (L : Set (EuclideanSpace ℝ (Fin 2))) = {y}) ∨
        (∃ a b c d : EuclideanSpace ℝ (Fin 2), a ≠ b ∧ c ≠ d ∧
          (K : Set (EuclideanSpace ℝ (Fin 2))) = segment ℝ a b ∧
          (L : Set (EuclideanSpace ℝ (Fin 2))) = segment ℝ c d ∧
          ∃ t : ℝ, d - c = t • (b - a)) := by
  constructor
  · intro h0
    have hnot : ¬ (0 < Convex.mixedVolume ![(K : Set (EuclideanSpace ℝ (Fin 2))),
        (L : Set (EuclideanSpace ℝ (Fin 2)))]) := by
      rw [normMixedArea_def] at h0; linarith
    rw [Convex.mixedVolume_pos_iff ![(K : Set (EuclideanSpace ℝ (Fin 2))),
        (L : Set (EuclideanSpace ℝ (Fin 2)))]
      (fun i ↦ by fin_cases i <;> [exact K.nonempty; exact L.nonempty])
      (fun i ↦ by fin_cases i <;> [exact K.isCompact; exact L.isCompact])
      (fun i ↦ by fin_cases i <;> [exact K.convex; exact L.convex])] at hnot
    push Not at hnot
    obtain ⟨I, hI⟩ := hnot
    by_cases hK0 : Module.finrank ℝ (vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 2)))) = 0
    · left
      rw [← Convex.affineDim_def, Convex.affineDim_eq_zero_iff_subsingleton] at hK0
      obtain ⟨x, hx⟩ := K.nonempty
      exact ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ hK0 hy hx⟩⟩
    · by_cases hL0 : Module.finrank ℝ (vectorSpan ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) = 0
      · right; left
        rw [← Convex.affineDim_def, Convex.affineDim_eq_zero_iff_subsingleton] at hL0
        obtain ⟨y, hy⟩ := L.nonempty
        exact ⟨y, Set.eq_singleton_iff_unique_mem.mpr ⟨hy, fun z hz ↦ hL0 hz hy⟩⟩
      · have hI01 : I = Finset.univ := by
          have hcard2 : 2 ≤ I.card := by
            by_contra hc
            have hle1 : I.card ≤ 1 := by omega
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0c | h1c
            · omega
            · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1c
              rw [hi, Finset.sum_singleton, Finset.card_singleton] at hI
              fin_cases i
              · change Module.finrank ℝ
                  (vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 2)))) < 1 at hI
                exact hK0 (Nat.lt_one_iff.mp hI)
              · change Module.finrank ℝ
                  (vectorSpan ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) < 1 at hI
                exact hL0 (Nat.lt_one_iff.mp hI)
          exact Finset.eq_univ_of_card I (le_antisymm (Finset.card_le_univ _)
            (by simpa using hcard2))
        subst hI01
        have hsum : (∑ i ∈ Finset.univ, ![(K : Set (EuclideanSpace ℝ (Fin 2))),
            (L : Set (EuclideanSpace ℝ (Fin 2)))] i) =
            (K : Set (EuclideanSpace ℝ (Fin 2))) + (L : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [Fin.sum_univ_two]; rfl
        rw [Finset.card_univ, Fintype.card_fin, hsum,
          Convex.vectorSpan_add_eq_sup K.nonempty L.nonempty] at hI
        have hK_le : Module.finrank ℝ (vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 2)))) ≤ 1 := by
          have h1 := (Submodule.finrank_mono
            (le_sup_left : vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 2))) ≤
              vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 2))) ⊔
                vectorSpan ℝ (L : Set (EuclideanSpace ℝ (Fin 2))))).trans_lt hI
          exact Nat.lt_succ_iff.mp h1
        have hL_le : Module.finrank ℝ (vectorSpan ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) ≤ 1 := by
          have h1 := (Submodule.finrank_mono
            (le_sup_right : vectorSpan ℝ (L : Set (EuclideanSpace ℝ (Fin 2))) ≤
              vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 2))) ⊔
                vectorSpan ℝ (L : Set (EuclideanSpace ℝ (Fin 2))))).trans_lt hI
          exact Nat.lt_succ_iff.mp h1
        have hK1 : Module.finrank ℝ (vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 2)))) = 1 := by
          omega
        have hL1 : Module.finrank ℝ (vectorSpan ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) = 1 := by
          omega
        obtain ⟨a, b, hab, hKseg⟩ := segment_of_convex_compact_finrank_one
          K.isCompact K.nonempty K.convex hK1
        obtain ⟨c, d, hcd, hLseg⟩ := segment_of_convex_compact_finrank_one
          L.isCompact L.nonempty L.convex hL1
        have hsup1 : Module.finrank ℝ ↥(vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 2))) ⊔
            vectorSpan ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) = 1 := by
          have hge : 1 ≤ Module.finrank ℝ ↥(vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 2))) ⊔
              vectorSpan ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) := by
            have hm := Submodule.finrank_mono
              (le_sup_left : vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 2))) ≤
                vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 2))) ⊔
                  vectorSpan ℝ (L : Set (EuclideanSpace ℝ (Fin 2))))
            omega
          exact le_antisymm (Nat.lt_succ_iff.mp hI) hge
        have hKeqSup : vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 2))) =
            vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 2))) ⊔
              vectorSpan ℝ (L : Set (EuclideanSpace ℝ (Fin 2))) :=
          Submodule.eq_of_le_of_finrank_eq le_sup_left (by rw [hK1, hsup1])
        have hdc_mem : d - c ∈ vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [hKeqSup]
          exact Submodule.mem_sup_right (vsub_mem_vectorSpan ℝ
            (hLseg ▸ right_mem_segment ℝ c d) (hLseg ▸ left_mem_segment ℝ c d))
        have hK_span : vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 2))) = ℝ ∙ (b - a) := by
          refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
          · exact (Submodule.span_singleton_le_iff_mem (b - a)
              (vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 2))))).mpr
              (vsub_mem_vectorSpan ℝ (hKseg ▸ right_mem_segment ℝ a b)
                (hKseg ▸ left_mem_segment ℝ a b))
          · rw [hK1, finrank_span_singleton (sub_ne_zero.mpr hab.symm)]
        rw [hK_span, Submodule.mem_span_singleton] at hdc_mem
        obtain ⟨t, ht⟩ := hdc_mem
        exact Or.inr (Or.inr ⟨a, b, c, d, hab, hcd, hKseg, hLseg, t, ht.symm⟩)
  · rintro (⟨x, hK⟩ | ⟨y, hL⟩ | ⟨a, b, c, d, _, _, hK, hL, t, hpar⟩)
    · have hsub : (K : Set (EuclideanSpace ℝ (Fin 2))) =
          x +ᵥ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [hK]; ext z; simp [vadd_eq_add]
      have h_le : normMixedArea (K : Set (EuclideanSpace ℝ (Fin 2)))
            (L : Set (EuclideanSpace ℝ (Fin 2))) =
          normMixedArea ({0} : Set (EuclideanSpace ℝ (Fin 2)))
            (L : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [hsub]
        simpa using normMixedArea_vadd x 0
          ({0} : Set (EuclideanSpace ℝ (Fin 2))) (L : Set (EuclideanSpace ℝ (Fin 2)))
      rw [h_le]
      have hsm : (0 : ℝ) • ({0} : Set (EuclideanSpace ℝ (Fin 2))) = {0} := by
        ext z; simp
      have hz := normMixedArea_smul_left (le_refl (0 : ℝ))
        (0 : ConvexBody (EuclideanSpace ℝ (Fin 2))) L
      simpa [ConvexBody.coe_zero, Set.singleton_zero, hsm] using hz
    · rw [normMixedArea_comm]
      have hsub : (L : Set (EuclideanSpace ℝ (Fin 2))) =
          y +ᵥ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [hL]; ext z; simp [vadd_eq_add]
      have h_le : normMixedArea (L : Set (EuclideanSpace ℝ (Fin 2)))
            (K : Set (EuclideanSpace ℝ (Fin 2))) =
          normMixedArea ({0} : Set (EuclideanSpace ℝ (Fin 2)))
            (K : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [hsub]
        simpa using normMixedArea_vadd y 0
          ({0} : Set (EuclideanSpace ℝ (Fin 2))) (K : Set (EuclideanSpace ℝ (Fin 2)))
      rw [h_le]
      have hsm : (0 : ℝ) • ({0} : Set (EuclideanSpace ℝ (Fin 2))) = {0} := by
        ext z; simp
      have hz := normMixedArea_smul_left (le_refl (0 : ℝ))
        (0 : ConvexBody (EuclideanSpace ℝ (Fin 2))) K
      simpa [ConvexBody.coe_zero, Set.singleton_zero, hsm] using hz
    · rw [hK, hL, normMixedArea_segment]
      have h0 : d 0 - c 0 = t * (b 0 - a 0) := by simpa using congrArg (fun z ↦ z 0) hpar
      have h1 : d 1 - c 1 = t * (b 1 - a 1) := by simpa using congrArg (fun z ↦ z 1) hpar
      rw [h0, h1]
      simp [show (b 0 - a 0) * (t * (b 1 - a 1)) - (b 1 - a 1) * (t * (b 0 - a 0)) = 0 by ring]

private lemma left_mem_extremePoints_segment (a b : EuclideanSpace ℝ (Fin 2)) :
    a ∈ (segment ℝ a b).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨left_mem_segment ℝ a b, fun x₁ hx₁ x₂ hx₂ hopen ↦ ?_⟩
  by_cases hab : a = b
  · rw [← hab, segment_same] at hx₁; exact hx₁
  · rcases hx₁ with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
    rcases hx₂ with ⟨s₂, t₂, hs₂, ht₂, hst₂, rfl⟩
    rcases hopen with ⟨c₁, c₂, hc₁, hc₂, hc₁₂, hmix⟩
    have hcoeff : c₁ * t₁ + c₂ * t₂ = 0 := by
      have hsub : ((c₁ * t₁ + c₂ * t₂) : ℝ) • (b - a) = 0 := by
        have hsum : (c₁ * s₁ + c₂ * s₂) + (c₁ * t₁ + c₂ * t₂) = 1 := by
          calc (c₁ * s₁ + c₂ * s₂) + (c₁ * t₁ + c₂ * t₂)
              = c₁ * (s₁ + t₁) + c₂ * (s₂ + t₂) := by ring
            _ = 1 := by rw [hst₁, hst₂, mul_one, mul_one, hc₁₂]
        calc ((c₁ * t₁ + c₂ * t₂) : ℝ) • (b - a)
            = (c₁ * s₁ + c₂ * s₂ + (c₁ * t₁ + c₂ * t₂)) • a +
                (c₁ * t₁ + c₂ * t₂) • (b - a) - a := by rw [hsum, one_smul]; abel
          _ = c₁ • (s₁ • a + t₁ • b) + c₂ • (s₂ • a + t₂ • b) - a := by module
          _ = a - a := by rw [hmix]
          _ = 0 := sub_self a
      exact (smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr (Ne.symm hab))
    have ht₁0 : t₁ = 0 := by
      have h1 : 0 ≤ c₁ * t₁ := mul_nonneg hc₁.le ht₁
      have h2 : 0 ≤ c₂ * t₂ := mul_nonneg hc₂.le ht₂
      have hct : c₁ * t₁ = 0 := by linarith
      exact (mul_eq_zero.mp hct).resolve_left hc₁.ne'
    have hs₁1 : s₁ = 1 := by linarith
    simp [hs₁1, ht₁0]

private lemma right_mem_extremePoints_segment (a b : EuclideanSpace ℝ (Fin 2)) :
    b ∈ (segment ℝ a b).extremePoints ℝ := by
  rw [segment_symm]
  exact left_mem_extremePoints_segment b a

/-- Every extreme point of a lattice polygon lies in the integer lattice. -/
theorem IsLatticePolygon.extremePoints_subset_range {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) :
    P.extremePoints ℝ ⊆ Set.range (AlgebraicGeometry.intToEuclidean 2) := by
  rw [isLatticePolygon_iff] at hP
  obtain ⟨⟨S, rfl⟩, _⟩ := hP
  intro x hx
  rw [AlgebraicGeometry.latticePolytope_def] at hx
  rcases extremePoints_convexHull_subset hx with ⟨z, _, rfl⟩
  exact ⟨z, rfl⟩

/-- A nonempty lattice polygon with `normVol2 P = 0` is a lattice segment (possibly degenerate to a
point). -/
theorem IsLatticePolygon.eq_latticeSeg_of_normVol2_eq_zero {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (h0 : normVol2 P = 0) : IsLatticeSeg P := by
  have hvol0 : volume P = 0 := by
    rw [normVol2_def] at h0
    have hr : volume.real P = 0 := by linarith
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hr
    exact hr.resolve_right hP.isCompact.measure_lt_top.ne
  have hint : interior P = ∅ := by
    by_contra hne
    have hpos : 0 < volume (interior P) :=
      isOpen_interior.measure_pos volume (Set.nonempty_iff_ne_empty.mpr hne)
    have hle : volume (interior P) ≤ volume P := measure_mono interior_subset
    rw [hvol0] at hle
    exact hpos.not_ge hle
  have hrank_le : Module.finrank ℝ (vectorSpan ℝ P) ≤ 1 := by
    by_contra hgt
    have h2 : Module.finrank ℝ (vectorSpan ℝ P) = 2 := by
      have hle := Submodule.finrank_le (vectorSpan ℝ P)
      rw [finrank_euclideanSpace_fin] at hle
      omega
    have htop : affineSpan ℝ P = ⊤ := by
      obtain ⟨x₀, hx₀⟩ := hP.nonempty
      rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x₀, subset_affineSpan ℝ P hx₀⟩,
        direction_affineSpan]
      exact Submodule.eq_top_of_finrank_eq (by simpa [finrank_euclideanSpace_fin] using h2)
    have hne_int := hP.convex.interior_nonempty_iff_affineSpan_eq_top.mpr htop
    rw [hint] at hne_int
    exact Set.not_nonempty_empty hne_int
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrank_le with h0r | h1r
  · rw [← Convex.affineDim_def, Convex.affineDim_eq_zero_iff_subsingleton] at h0r
    obtain ⟨x, hxP⟩ := hP.nonempty
    have hPx : P = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hxP, fun y hy ↦ h0r hy hxP⟩
    have hxext : x ∈ P.extremePoints ℝ := by
      rw [hPx]
      exact mem_extremePoints_iff_left.mpr ⟨rfl, fun _ hx₁ _ _ _ ↦ hx₁⟩
    obtain ⟨a, rfl⟩ := hP.extremePoints_subset_range hxext
    rw [isLatticeSeg_iff]
    refine ⟨a, a, ?_⟩
    rw [latticeSeg_def, segment_same, hPx]
  · obtain ⟨x, y, hxy, hseg⟩ := segment_of_convex_compact_finrank_one
      hP.isCompact hP.nonempty hP.convex h1r
    have hxext : x ∈ P.extremePoints ℝ := by
      rw [hseg]
      exact left_mem_extremePoints_segment x y
    have hyext : y ∈ P.extremePoints ℝ := by
      rw [hseg]
      exact right_mem_extremePoints_segment x y
    obtain ⟨a, rfl⟩ := hP.extremePoints_subset_range hxext
    obtain ⟨b, rfl⟩ := hP.extremePoints_subset_range hyext
    rw [isLatticeSeg_iff]
    exact ⟨a, b, by rw [latticeSeg_def]; exact hseg⟩

/-- Characterization of `V(P, Q) = 0` for nonempty lattice polygons `P, Q`. -/
theorem normMixedArea_eq_zero_iff_latticePolygon {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (hQ : IsLatticePolygon Q) :
    normMixedArea P Q = 0 ↔
      (∃ a : Fin 2 → ℤ, P = {AlgebraicGeometry.intToEuclidean 2 a}) ∨
      (∃ b : Fin 2 → ℤ, Q = {AlgebraicGeometry.intToEuclidean 2 b}) ∨
      (∃ a b c d : Fin 2 → ℤ, a ≠ b ∧ c ≠ d ∧ P = latticeSeg a b ∧ Q = latticeSeg c d ∧
        (b 0 - a 0) * (d 1 - c 1) = (b 1 - a 1) * (d 0 - c 0)) := by
  rw [← hP.coe_toConvexBody, ← hQ.coe_toConvexBody, normMixedArea_eq_zero_iff,
    hP.coe_toConvexBody, hQ.coe_toConvexBody]
  constructor
  · rintro (⟨x, hx⟩ | ⟨y, hy⟩ | ⟨a, b, c, d, hab, hcd, hPa, hQc, t, hpar⟩)
    · have hxext : x ∈ P.extremePoints ℝ := by
        rw [hx]; exact mem_extremePoints_iff_left.mpr ⟨rfl, fun _ h₁ _ _ _ ↦ h₁⟩
      obtain ⟨z, rfl⟩ := hP.extremePoints_subset_range hxext
      exact Or.inl ⟨z, hx⟩
    · have hyext : y ∈ Q.extremePoints ℝ := by
        rw [hy]; exact mem_extremePoints_iff_left.mpr ⟨rfl, fun _ h₁ _ _ _ ↦ h₁⟩
      obtain ⟨z, rfl⟩ := hQ.extremePoints_subset_range hyext
      exact Or.inr (Or.inl ⟨z, hy⟩)
    · have haext : a ∈ P.extremePoints ℝ := by
        rw [hPa]; exact left_mem_extremePoints_segment a b
      have hbext : b ∈ P.extremePoints ℝ := by
        rw [hPa]; exact right_mem_extremePoints_segment a b
      have hcext : c ∈ Q.extremePoints ℝ := by
        rw [hQc]; exact left_mem_extremePoints_segment c d
      have hdext : d ∈ Q.extremePoints ℝ := by
        rw [hQc]; exact right_mem_extremePoints_segment c d
      obtain ⟨za, rfl⟩ := hP.extremePoints_subset_range haext
      obtain ⟨zb, rfl⟩ := hP.extremePoints_subset_range hbext
      obtain ⟨zc, rfl⟩ := hQ.extremePoints_subset_range hcext
      obtain ⟨zd, rfl⟩ := hQ.extremePoints_subset_range hdext
      have hzab : za ≠ zb := fun h ↦ hab (congrArg _ h)
      have hzcd : zc ≠ zd := fun h ↦ hcd (congrArg _ h)
      have h0 : ((zd 0 - zc 0 : ℤ) : ℝ) = t * ((zb 0 - za 0 : ℤ) : ℝ) := by
        simpa using congrArg (fun z ↦ z 0) hpar
      have h1 : ((zd 1 - zc 1 : ℤ) : ℝ) = t * ((zb 1 - za 1 : ℤ) : ℝ) := by
        simpa using congrArg (fun z ↦ z 1) hpar
      have hdetR : ((zb 0 - za 0 : ℤ) : ℝ) * ((zd 1 - zc 1 : ℤ) : ℝ) =
          ((zb 1 - za 1 : ℤ) : ℝ) * ((zd 0 - zc 0 : ℤ) : ℝ) := by
        rw [h0, h1]; ring
      rw [← latticeSeg_def] at hPa
      rw [← latticeSeg_def] at hQc
      exact Or.inr (Or.inr ⟨za, zb, zc, zd, hzab, hzcd, hPa, hQc, by exact_mod_cast hdetR⟩)
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩ | ⟨a, b, c, d, hab, hcd, hPseg, hQseg, hdet⟩)
    · exact Or.inl ⟨_, ha⟩
    · exact Or.inr (Or.inl ⟨_, hb⟩)
    · have ha' : AlgebraicGeometry.intToEuclidean 2 a ≠ AlgebraicGeometry.intToEuclidean 2 b :=
        fun h ↦ hab ((AlgebraicGeometry.intToEuclidean_injective 2) h)
      have hc' : AlgebraicGeometry.intToEuclidean 2 c ≠ AlgebraicGeometry.intToEuclidean 2 d :=
        fun h ↦ hcd ((AlgebraicGeometry.intToEuclidean_injective 2) h)
      have hdiff_ne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have hdetRR : (((b 0 : ℤ) : ℝ) - (a 0 : ℝ)) * (((d 1 : ℤ) : ℝ) - (c 1 : ℝ)) =
          (((b 1 : ℤ) : ℝ) - (a 1 : ℝ)) * (((d 0 : ℤ) : ℝ) - (c 0 : ℝ)) := by
        exact_mod_cast hdet
      rw [latticeSeg_def] at hPseg
      rw [latticeSeg_def] at hQseg
      refine Or.inr (Or.inr ⟨_, _, _, _, ha', hc', hPseg, hQseg, ?_⟩)
      by_cases h0 : b 0 - a 0 = 0
      · have h1 : b 1 - a 1 ≠ 0 := fun h ↦ hdiff_ne (funext fun i ↦ by fin_cases i <;> assumption)
        have hd0 : d 0 - c 0 = 0 := by
          have hmul : (b 1 - a 1) * (d 0 - c 0) = 0 := by
            rw [← hdet, h0, zero_mul]
          exact (mul_eq_zero.mp hmul).resolve_left h1
        have h0R : ((b 0 : ℤ) : ℝ) - (a 0 : ℝ) = 0 := by exact_mod_cast h0
        have hd0R : ((d 0 : ℤ) : ℝ) - (c 0 : ℝ) = 0 := by exact_mod_cast hd0
        have hb1R : ((b 1 : ℤ) : ℝ) - (a 1 : ℝ) ≠ 0 := by exact_mod_cast h1
        refine ⟨(((d 1 : ℤ) : ℝ) - (c 1 : ℝ)) / (((b 1 : ℤ) : ℝ) - (a 1 : ℝ)), ?_⟩
        ext i
        fin_cases i
        · simp [h0R, hd0R]
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            AlgebraicGeometry.intToEuclidean_apply]
          exact (div_mul_cancel₀ _ hb1R).symm
      · have hb0R : ((b 0 : ℤ) : ℝ) - (a 0 : ℝ) ≠ 0 := by exact_mod_cast h0
        have heq1 : ((d 1 : ℤ) : ℝ) - (c 1 : ℝ) =
            (((d 0 : ℤ) : ℝ) - (c 0 : ℝ)) / (((b 0 : ℤ) : ℝ) - (a 0 : ℝ)) *
              (((b 1 : ℤ) : ℝ) - (a 1 : ℝ)) := by
          field_simp
          linarith
        refine ⟨(((d 0 : ℤ) : ℝ) - (c 0 : ℝ)) / (((b 0 : ℤ) : ℝ) - (a 0 : ℝ)), ?_⟩
        ext i
        fin_cases i
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            AlgebraicGeometry.intToEuclidean_apply]
          exact (div_mul_cancel₀ _ hb0R).symm
        · simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            AlgebraicGeometry.intToEuclidean_apply] using heq1

end Papers.arxiv_2602_16104
