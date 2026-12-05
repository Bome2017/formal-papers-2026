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

public import Papers.arxiv_2602_16104.SegmentMixedArea
public import PaperLib.Geometry.Convex.MixedVolume.SurfaceAreaMeasure
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Geometry.Convex.SupportFunction

import TauCeti.Analysis.Convex.Extreme

/-!
# Outer Normals and Support-Function Formulas (2.3)–(2.4)

This module defines the support faces `outerSupportFace` and primitive outer normals
`primitiveOuterNormals` of a planar lattice polygon, and establishes the boundary support-function
formulas `(2.3)` and `(2.4)` for normalized mixed area from Section 2 of `arXiv:2602.16104`
(`HS-problem-four-polygons-2-9-26.tex`).

## Main declarations

- `outerSupportFace`, `primitiveOuterNormals`, `mem_primitiveOuterNormals_iff`: primitive outer
  normals `U_Q` and supporting edges `Q^u`.
- `normMixedArea_eq_sum_supportVal_mul_latticeSegLength`,
  `normMixedArea_eq_sum_supportVal_normalized`,
  `normMixedArea_eq_sum_supportVal_mul_latticeSegLength_latticePolygon`,
  `normMixedArea_eq_sum_supportVal_normalized_latticePolygon`: support-function formulas `(2.3)`
  and `(2.4)`.

## Source correspondence (`HS-problem-four-polygons-2-9-26.tex`)

- Section 2:
  `outerSupportFace`, `primitiveOuterNormals`,
  `normMixedArea_eq_sum_supportVal_mul_latticeSegLength`,
  `normMixedArea_eq_sum_supportVal_normalized`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Sections 4 and 6).
-/

public section

open AlgebraicGeometry MeasureTheory Metric Set
open scoped BigOperators Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_16104

/-! ### Outer normals, support-function formulas (2.3)–(2.4), and integrality -/

/-- The support face `Q^u = {x ∈ Q : ∀ y ∈ Q, ⟪y, u⟫ ≤ ⟪x, u⟫}` in integer direction `u`. -/
noncomputable def outerSupportFace (Q : Set (EuclideanSpace ℝ (Fin 2))) (u : Fin 2 → ℤ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Convex.supportFaceSet Q (AlgebraicGeometry.intToEuclidean 2 u)

/-- Definitional unfolding of `outerSupportFace`. -/
theorem outerSupportFace_def (Q : Set (EuclideanSpace ℝ (Fin 2))) (u : Fin 2 → ℤ) :
    outerSupportFace Q u = Convex.supportFaceSet Q (AlgebraicGeometry.intToEuclidean 2 u) := (rfl)

private lemma exists_lattice_direction_of_unit_pos {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hQ : IsLatticePolygon Q) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hpos : 0 < volume.real (Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2)
      hQ.toConvexBody : Set (EuclideanSpace ℝ (Fin 1)))) :
    ∃ z₁ z₂ : Fin 2 → ℤ, z₁ ≠ z₂ ∧
      Convex.supportFaceSet Q u.1 = latticeSeg z₁ z₂ ∧
      ∃ n : Fin 2 → ℤ, n ≠ 0 ∧
        (volume.real (Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2)
          hQ.toConvexBody : Set (EuclideanSpace ℝ (Fin 1)))) • u.1 =
          AlgebraicGeometry.intToEuclidean 2 n ∧
        Int.gcd (n 0) (n 1) = latticeSegLength (latticeSeg z₁ z₂) := by
  let Qb := hQ.toConvexBody
  have hQb_coe : (Qb : Set (EuclideanSpace ℝ (Fin 2))) = Q := hQ.coe_toConvexBody
  let hu := mem_sphere_zero_iff_norm.mp u.2
  have hface := Convex.isFace_supportFaceSet Q u.1
  have heq_conv : Convex.supportFaceSet Q u.1 =
      convexHull ℝ (Q.extremePoints ℝ ∩ Convex.supportFaceSet Q u.1) :=
    hface.eq_convexHull_extremePoints hQ.isPolytope
  have hSfin : (Q.extremePoints ℝ ∩ Convex.supportFaceSet Q u.1).Finite :=
    hQ.isPolytope.extremePoints_finite.inter_of_left _
  have hS_ne : (Q.extremePoints ℝ ∩ Convex.supportFaceSet Q u.1).Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty.mp h0, convexHull_empty] at heq_conv
    have hne := Convex.supportFaceSet_nonempty hQ.isCompact hQ.nonempty u.1
    rw [heq_conv] at hne
    exact Set.not_nonempty_empty hne
  let e := Convex.orthogonalHyperplaneEquiv hu
  let v₀ : EuclideanSpace ℝ (Fin 2) := (e.symm (EuclideanSpace.single 0 1) : _)
  have hv₀_orth : ⟪v₀, u.1⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp
      (Submodule.coe_mem (e.symm (EuclideanSpace.single 0 1)))
  have hproj : ∀ x ∈ Convex.supportFaceSet Q u.1,
      x = Qb.innerSupportFun u.1 • u.1 + ⟪x, v₀⟫ • v₀ := by
    intro x hx
    have hxu : ⟪x, u.1⟫ = Qb.innerSupportFun u.1 :=
      (Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun Qb u.1 x).mp
        (hQb_coe.symm ▸ hx) |>.2
    let y : EuclideanSpace ℝ (Fin 2) := x - Qb.innerSupportFun u.1 • u.1
    have hy_orth : y ∈ (ℝ ∙ u.1)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      simp [y, inner_sub_left, real_inner_smul_left, hxu, hu]
    let y' : (ℝ ∙ u.1)ᗮ := ⟨y, hy_orth⟩
    have hfin1 : e y' = (⟪x, v₀⟫) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      have hi : (e y') 0 = ⟪x, v₀⟫ := by
        have h0 : (e y') 0 = ⟪e y', EuclideanSpace.single 0 1⟫ := by
          simp [EuclideanSpace.inner_single_right]
        rw [h0, e.inner_map_eq_flip]
        change ⟪y, v₀⟫ = ⟪x, v₀⟫
        simp [y, inner_sub_left, real_inner_smul_left, real_inner_comm v₀ u.1, hv₀_orth]
      ext i
      fin_cases i
      simpa [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single] using hi
    have hy'_eq : y' = ⟪x, v₀⟫ • e.symm (EuclideanSpace.single 0 1) := by
      apply e.injective
      simpa [map_smul] using hfin1
    have hy_eq : y = ⟪x, v₀⟫ • v₀ := congrArg Subtype.val hy'_eq
    calc x = Qb.innerSupportFun u.1 • u.1 + y := by simp [y]
      _ = Qb.innerSupportFun u.1 • u.1 + ⟪x, v₀⟫ • v₀ := by rw [hy_eq]
  let Sfin : Finset (EuclideanSpace ℝ (Fin 2)) := hSfin.toFinset
  have hSfin_ne : Sfin.Nonempty := by simpa [Sfin] using hS_ne
  obtain ⟨a, haS, ha_min⟩ := Sfin.exists_mem_eq_inf' hSfin_ne (fun x ↦ ⟪x, v₀⟫)
  obtain ⟨b, hbS, hb_max⟩ := Sfin.exists_mem_eq_sup' hSfin_ne (fun x ↦ ⟪x, v₀⟫)
  have haS' : a ∈ Q.extremePoints ℝ ∩ Convex.supportFaceSet Q u.1 := hSfin.mem_toFinset.mp haS
  have hbS' : b ∈ Q.extremePoints ℝ ∩ Convex.supportFaceSet Q u.1 := hSfin.mem_toFinset.mp hbS
  have ha_le : ∀ x ∈ Q.extremePoints ℝ ∩ Convex.supportFaceSet Q u.1, ⟪a, v₀⟫ ≤ ⟪x, v₀⟫ := by
    intro x hx
    rw [← ha_min]
    exact Finset.inf'_le (fun z ↦ ⟪z, v₀⟫) (hSfin.mem_toFinset.mpr hx)
  have hle_b : ∀ x ∈ Q.extremePoints ℝ ∩ Convex.supportFaceSet Q u.1, ⟪x, v₀⟫ ≤ ⟪b, v₀⟫ := by
    intro x hx
    rw [← hb_max]
    exact Finset.le_sup' (fun z ↦ ⟪z, v₀⟫) (hSfin.mem_toFinset.mpr hx)
  have hlt : ⟪a, v₀⟫ < ⟪b, v₀⟫ := by
    have hle : ⟪a, v₀⟫ ≤ ⟪b, v₀⟫ := ha_le b hbS'
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hsub : Convex.supportFaceSet Q u.1 = {a} := by
      apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr haS'.2)
      rw [heq_conv]
      refine convexHull_min (fun x hx ↦ ?_) (convex_singleton a)
      have hx_eq : ⟪x, v₀⟫ = ⟪a, v₀⟫ := le_antisymm ((hle_b x hx).trans heq.symm.le) (ha_le x hx)
      rw [Set.mem_singleton_iff, hproj x hx.2, hproj a haS'.2, hx_eq]
    have hfb_sub : (Convex.facetBody hu Qb : Set (EuclideanSpace ℝ (Fin 1))) ⊆
        {e ⟨a - Qb.innerSupportFun u.1 • u.1, by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
          have hau := (Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun Qb u.1 a).mp
            (hQb_coe.symm ▸ haS'.2) |>.2
          simp [inner_sub_left, real_inner_smul_left, hau, hu]⟩} := by
      intro p hp
      rw [Convex.coe_facetBody] at hp
      rcases hp with ⟨y, hy, rfl⟩
      have hmem_face : (y : EuclideanSpace ℝ (Fin 2)) + Qb.innerSupportFun u.1 • u.1 ∈
          Convex.supportFaceSet Q u.1 := by
        rw [← hQb_coe, Convex.supportFaceSet_eq_vadd_facetShadow Qb hu]
        exact ⟨(y : EuclideanSpace ℝ (Fin 2)), ⟨y, hy, rfl⟩, by simp [vadd_eq_add, add_comm]⟩
      rw [hsub, Set.mem_singleton_iff] at hmem_face
      simp only [Set.mem_singleton_iff]
      congr 1
      apply Subtype.ext
      change (y : EuclideanSpace ℝ (Fin 2)) = a - Qb.innerSupportFun u.1 • u.1
      rw [← hmem_face]
      abel
    have hvol0 : volume.real (Convex.facetBody hu Qb : Set (EuclideanSpace ℝ (Fin 1))) = 0 :=
      measureReal_mono_null hfb_sub
        (by rw [Measure.real, measure_singleton, ENNReal.toReal_zero]) (by simp)
    linarith
  have hseg_eq : Convex.supportFaceSet Q u.1 = segment ℝ a b := by
    apply Set.Subset.antisymm
    · rw [heq_conv]
      refine convexHull_min (fun x hx ↦ ?_) (convex_segment a b)
      let t : ℝ := (⟪x, v₀⟫ - ⟪a, v₀⟫) / (⟪b, v₀⟫ - ⟪a, v₀⟫)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (ha_le x hx)) (sub_pos.mpr hlt).le
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hle_b x hx])
      refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, by ring, ?_⟩
      rw [hproj a haS'.2, hproj b hbS'.2, hproj x hx.2]
      have hsc : (1 - t) * ⟪a, v₀⟫ + t * ⟪b, v₀⟫ = ⟪x, v₀⟫ := by
        dsimp only [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
      calc (1 - t) • (Qb.innerSupportFun u.1 • u.1 + ⟪a, v₀⟫ • v₀) +
            t • (Qb.innerSupportFun u.1 • u.1 + ⟪b, v₀⟫ • v₀)
          = Qb.innerSupportFun u.1 • u.1 + ((1 - t) * ⟪a, v₀⟫ + t * ⟪b, v₀⟫) • v₀ := by module
        _ = Qb.innerSupportFun u.1 • u.1 + ⟪x, v₀⟫ • v₀ := by rw [hsc]
    · exact (Convex.convex_supportFaceSet hQ.convex u.1).segment_subset haS'.2 hbS'.2
  obtain ⟨z₁, hz₁⟩ := hQ.extremePoints_subset_range haS'.1
  obtain ⟨z₂, hz₂⟩ := hQ.extremePoints_subset_range hbS'.1
  have hz_ne : z₁ ≠ z₂ := by
    intro h
    rw [h, hz₂] at hz₁
    linarith [hz₁.symm ▸ hlt]
  have hseg_lat : Convex.supportFaceSet Q u.1 = latticeSeg z₁ z₂ := by
    rw [hseg_eq, latticeSeg_def, hz₁, hz₂]
  have hvol_facet :
      volume.real (Convex.facetBody hu Qb : Set (EuclideanSpace ℝ (Fin 1))) = ‖b - a‖ := by
    have ha_orth : a - Qb.innerSupportFun u.1 • u.1 ∈ (ℝ ∙ u.1)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      have hau := (Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun Qb u.1 a).mp
        (hQb_coe.symm ▸ haS'.2) |>.2
      simp [inner_sub_left, real_inner_smul_left, hau, hu]
    have hb_orth : b - Qb.innerSupportFun u.1 • u.1 ∈ (ℝ ∙ u.1)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      have hbu := (Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun Qb u.1 b).mp
        (hQb_coe.symm ▸ hbS'.2) |>.2
      simp [inner_sub_left, real_inner_smul_left, hbu, hu]
    let pa : EuclideanSpace ℝ (Fin 1) := e ⟨a - Qb.innerSupportFun u.1 • u.1, ha_orth⟩
    let pb : EuclideanSpace ℝ (Fin 1) := e ⟨b - Qb.innerSupportFun u.1 • u.1, hb_orth⟩
    have hfb_seg : (Convex.facetBody hu Qb : Set (EuclideanSpace ℝ (Fin 1))) = segment ℝ pa pb := by
      have hsv := Convex.supportFaceSet_eq_vadd_facetShadow Qb hu
      conv_lhs at hsv => rw [hQb_coe, hseg_eq]
      ext p
      rw [Convex.coe_facetBody]
      simp only [Set.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hmem : Qb.innerSupportFun u.1 • u.1 +ᵥ (y : EuclideanSpace ℝ (Fin 2)) ∈
            segment ℝ a b := by
          rw [hsv]
          exact ⟨(y : EuclideanSpace ℝ (Fin 2)), ⟨y, hy, rfl⟩, rfl⟩
        rcases hmem with ⟨s, t, hs, ht, hst, hpab⟩
        refine ⟨s, t, hs, ht, hst, ?_⟩
        have hy_eq : (y : EuclideanSpace ℝ (Fin 2)) =
            s • (a - Qb.innerSupportFun u.1 • u.1) + t • (b - Qb.innerSupportFun u.1 • u.1) := by
          have h1 : (y : EuclideanSpace ℝ (Fin 2)) =
              s • a + t • b - Qb.innerSupportFun u.1 • u.1 := by
            rw [hpab]; simp [vadd_eq_add]
          rw [h1]
          calc s • a + t • b - Qb.innerSupportFun u.1 • u.1
              = s • a + t • b - (s + t) • (Qb.innerSupportFun u.1 • u.1) := by rw [hst, one_smul]
            _ = s • (a - Qb.innerSupportFun u.1 • u.1) +
                  t • (b - Qb.innerSupportFun u.1 • u.1) := by module
        have hy'_eq : y = s • ⟨a - Qb.innerSupportFun u.1 • u.1, ha_orth⟩ +
            t • ⟨b - Qb.innerSupportFun u.1 • u.1, hb_orth⟩ := Subtype.ext hy_eq
        rw [hy'_eq, map_add, map_smul, map_smul]
      · rintro ⟨s, t, hs, ht, hst, hp⟩
        let y' : (ℝ ∙ u.1)ᗮ := s • ⟨a - Qb.innerSupportFun u.1 • u.1, ha_orth⟩ +
            t • ⟨b - Qb.innerSupportFun u.1 • u.1, hb_orth⟩
        refine ⟨y', ?_, ?_⟩
        · have hy_vadd : Qb.innerSupportFun u.1 • u.1 +ᵥ (y' : EuclideanSpace ℝ (Fin 2)) ∈
              segment ℝ a b := by
            refine ⟨s, t, hs, ht, hst, ?_⟩
            simp only [vadd_eq_add, Submodule.coe_add, y']
            change s • a + t • b = Qb.innerSupportFun u.1 • u.1 +
              (s • (a - Qb.innerSupportFun u.1 • u.1) + t • (b - Qb.innerSupportFun u.1 • u.1))
            calc s • a + t • b
                = (s + t) • (Qb.innerSupportFun u.1 • u.1) +
                    (s • (a - Qb.innerSupportFun u.1 • u.1) +
                      t • (b - Qb.innerSupportFun u.1 • u.1)) := by module
              _ = Qb.innerSupportFun u.1 • u.1 +
                    (s • (a - Qb.innerSupportFun u.1 • u.1) +
                      t • (b - Qb.innerSupportFun u.1 • u.1)) := by rw [hst, one_smul]
          rw [hsv] at hy_vadd
          rcases hy_vadd with ⟨w, ⟨y0, hy0, rfl⟩, hw⟩
          simp only [vadd_eq_add] at hw
          have hwy : (y0 : EuclideanSpace ℝ (Fin 2)) = y' := add_left_cancel hw
          exact Subtype.ext hwy ▸ hy0
        · rw [← hp]
          dsimp only [pa, pb, y']
          rw [map_add, map_smul, map_smul]
    have hnorm_pa_pb : ‖pb - pa‖ = ‖b - a‖ := by
      rw [← map_sub e, e.norm_map]
      change ‖(b - Qb.innerSupportFun u.1 • u.1) - (a - Qb.innerSupportFun u.1 • u.1)‖ = ‖b - a‖
      congr 1
      abel
    rw [hfb_seg, volumeReal_segment_fin_one, hnorm_pa_pb]
  let w : Fin 2 → ℤ := z₂ - z₁
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hz_ne)
  let dx : ℝ := ((w 0 : ℤ) : ℝ)
  let dy : ℝ := ((w 1 : ℤ) : ℝ)
  have hba0 : (b - a) 0 = dx := by simp [w, dx, ← hz₁, ← hz₂]
  have hba1 : (b - a) 1 = dy := by simp [w, dy, ← hz₁, ← hz₂]
  have horth_ba : u.1 0 * dx + u.1 1 * dy = 0 := by
    have hau := (Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun Qb u.1 a).mp
      (hQb_coe.symm ▸ haS'.2) |>.2
    have hbu := (Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun Qb u.1 b).mp
      (hQb_coe.symm ▸ hbS'.2) |>.2
    have h0 : ⟪b - a, u.1⟫ = 0 := by rw [inner_sub_left, hau, hbu, sub_self]
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h0
    simpa [hba0, hba1, mul_comm] using h0
  have hunorm : u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
    have h1 : ‖u.1‖ ^ 2 = 1 := by rw [hu, one_pow]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two] at h1
    simp only [RCLike.inner_apply, conj_trivial] at h1
    nlinarith
  have hL_sq : volume.real (Convex.facetBody hu Qb : Set (EuclideanSpace ℝ (Fin 1))) ^ 2 =
      dx ^ 2 + dy ^ 2 := by
    rw [hvol_facet, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, hba0, hba1]
    ring
  let s : ℝ := u.1 0 * dy - u.1 1 * dx
  have hs_sq : s ^ 2 =
      volume.real (Convex.facetBody hu Qb : Set (EuclideanSpace ℝ (Fin 1))) ^ 2 := by
    rw [hL_sq]; dsimp only [s]; nlinarith [hunorm, horth_ba]
  have hs_eq : s = volume.real (Convex.facetBody hu Qb : Set (EuclideanSpace ℝ (Fin 1))) ∨
      s = -volume.real (Convex.facetBody hu Qb : Set (EuclideanSpace ℝ (Fin 1))) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hs_sq
  have hsdy : s * dy = u.1 0 *
      volume.real (Convex.facetBody hu Qb : Set (EuclideanSpace ℝ (Fin 1))) ^ 2 := by
    rw [hL_sq]
    calc s * dy = (u.1 0 * dy - u.1 1 * dx) * dy := rfl
      _ = u.1 0 * (dx ^ 2 + dy ^ 2) - dx * (u.1 0 * dx + u.1 1 * dy) := by ring
      _ = u.1 0 * (dx ^ 2 + dy ^ 2) := by rw [horth_ba, mul_zero, sub_zero]
  have hsdx : s * (-dx) = u.1 1 *
      volume.real (Convex.facetBody hu Qb : Set (EuclideanSpace ℝ (Fin 1))) ^ 2 := by
    rw [hL_sq]
    calc s * (-dx) = (u.1 0 * dy - u.1 1 * dx) * (-dx) := rfl
      _ = u.1 1 * (dx ^ 2 + dy ^ 2) - dy * (u.1 0 * dx + u.1 1 * dy) := by ring
      _ = u.1 1 * (dx ^ 2 + dy ^ 2) := by rw [horth_ba, mul_zero, sub_zero]
  have hpos_ne : volume.real (Convex.facetBody hu Qb : Set (EuclideanSpace ℝ (Fin 1))) ≠ 0 :=
    hpos.ne'
  refine ⟨z₁, z₂, hz_ne, hseg_lat, ?_⟩
  rcases hs_eq with hs_pos | hs_neg
  · have h_0 : volume.real (Convex.facetBody hu Qb : Set (EuclideanSpace ℝ (Fin 1))) * u.1 0 =
        dy :=
      mul_left_cancel₀ hpos_ne (by
        rw [← mul_assoc, ← sq, mul_comm (_ ^ 2), ← hsdy, hs_pos])
    have h_1 : volume.real (Convex.facetBody hu Qb : Set (EuclideanSpace ℝ (Fin 1))) * u.1 1 =
        -dx :=
      mul_left_cancel₀ hpos_ne (by
        rw [← mul_assoc, ← sq, mul_comm (_ ^ 2), ← hsdx, hs_pos])
    refine ⟨![w 1, -w 0], fun h0 ↦ hw_ne (funext fun i ↦ by
        fin_cases i
        · exact neg_eq_zero.mp (congrFun h0 1)
        · exact congrFun h0 0), ?_, ?_⟩
    · ext i
      fin_cases i
      · simpa [PiLp.smul_apply, smul_eq_mul, AlgebraicGeometry.intToEuclidean_apply] using h_0
      · simpa [PiLp.smul_apply, smul_eq_mul, AlgebraicGeometry.intToEuclidean_apply] using h_1
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, latticeSegLength_latticeSeg, w]
      rw [Int.gcd_neg, Int.gcd_comm]
      rfl
  · have h_0 : volume.real (Convex.facetBody hu Qb : Set (EuclideanSpace ℝ (Fin 1))) * u.1 0 =
        -dy :=
      mul_left_cancel₀ hpos_ne (by
        rw [← mul_assoc, ← sq, mul_comm (_ ^ 2), ← hsdy, hs_neg, neg_mul, mul_neg])
    have h_1 : volume.real (Convex.facetBody hu Qb : Set (EuclideanSpace ℝ (Fin 1))) * u.1 1 =
        dx :=
      mul_left_cancel₀ hpos_ne (by
        rw [← mul_assoc, ← sq, mul_comm (_ ^ 2), ← hsdx, hs_neg]; ring)
    refine ⟨![-w 1, w 0], fun h0 ↦ hw_ne (funext fun i ↦ by
        fin_cases i
        · exact congrFun h0 1
        · exact neg_eq_zero.mp (congrFun h0 0)), ?_, ?_⟩
    · ext i
      fin_cases i
      · simpa [PiLp.smul_apply, smul_eq_mul, AlgebraicGeometry.intToEuclidean_apply] using h_0
      · simpa [PiLp.smul_apply, smul_eq_mul, AlgebraicGeometry.intToEuclidean_apply] using h_1
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, latticeSegLength_latticeSeg, w]
      rw [Int.gcd_comm, Int.gcd_neg]
      rfl

private lemma facetBody_pos_of_supportFaceSet_nontrivial
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : IsLatticePolygon Q)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hnt : (Convex.supportFaceSet Q u.1).Nontrivial) :
    0 < volume.real (Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) hQ.toConvexBody :
      Set (EuclideanSpace ℝ (Fin 1))) := by
  let Qb := hQ.toConvexBody
  let hu := mem_sphere_zero_iff_norm.mp u.2
  obtain ⟨a, ha, b, hb, hab⟩ := hnt
  rw [← hQ.coe_toConvexBody] at ha hb
  rw [Convex.supportFaceSet_eq_vadd_facetShadow Qb hu] at ha hb
  rcases ha with ⟨_, ⟨y₁, hy₁, rfl⟩, hy₁_eq⟩
  rcases hb with ⟨_, ⟨y₂, hy₂, rfl⟩, hy₂_eq⟩
  let e := Convex.orthogonalHyperplaneEquiv hu
  let p₁ := e y₁
  let p₂ := e y₂
  have hp_ne : p₁ ≠ p₂ := fun h ↦ hab (by rw [← hy₁_eq, ← hy₂_eq, e.injective h])
  have hseg_sub : segment ℝ p₁ p₂ ⊆
      (Convex.facetBody hu Qb : Set (EuclideanSpace ℝ (Fin 1))) :=
    (Convex.facetBody hu Qb).convex.segment_subset
      (by rw [Convex.coe_facetBody]; exact ⟨y₁, hy₁, rfl⟩)
      (by rw [Convex.coe_facetBody]; exact ⟨y₂, hy₂, rfl⟩)
  have hvol_pos : 0 < volume.real (segment ℝ p₁ p₂) := by
    rw [volumeReal_segment_fin_one]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hp_ne.symm)
  exact hvol_pos.trans_le
    (measureReal_mono hseg_sub ((Convex.facetBody hu Qb).isCompact.measure_lt_top.ne))

private noncomputable def unitOfPrim {v : Fin 2 → ℤ} (hv : LatticePolytope.IsPrimitiveVec v) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨‖AlgebraicGeometry.intToEuclidean 2 v‖⁻¹ • AlgebraicGeometry.intToEuclidean 2 v, by
    have hne : AlgebraicGeometry.intToEuclidean 2 v ≠ 0 := by
      simpa [AlgebraicGeometry.intToEuclidean_eq_zero_iff] using hv.ne_zero
    rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩

private lemma prim_eq_of_pos_ray {u v : Fin 2 → ℤ} (hu : LatticePolytope.IsPrimitiveVec u)
    (hv : LatticePolytope.IsPrimitiveVec v) {r : ℝ} (hr : 0 < r)
    (heq : AlgebraicGeometry.intToEuclidean 2 u =
      r • AlgebraicGeometry.intToEuclidean 2 v) :
    u = v := by
  have hcast : LatticePolytope.intCast u = r • LatticePolytope.intCast v := by
    funext i
    simpa [AlgebraicGeometry.intToEuclidean_apply, LatticePolytope.intCast_apply] using
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) heq
  obtain ⟨k, hk, hkuv⟩ := hv.exists_int_smul_of_intCast_eq hcast
  rcases hu.eq_one_or_neg_one_of_eq_smul hkuv with rfl | hkneg
  · simpa using hkuv
  · exfalso; linarith [show (k : ℝ) = -1 from by simp [hkneg]]

private lemma unitOfPrim_injective :
    ∀ {u v : Fin 2 → ℤ} (hu : LatticePolytope.IsPrimitiveVec u)
      (hv : LatticePolytope.IsPrimitiveVec v),
      unitOfPrim hu = unitOfPrim hv → u = v := by
  intro u v hu hv hfv
  have heq : ‖AlgebraicGeometry.intToEuclidean 2 u‖⁻¹ • AlgebraicGeometry.intToEuclidean 2 u =
      ‖AlgebraicGeometry.intToEuclidean 2 v‖⁻¹ • AlgebraicGeometry.intToEuclidean 2 v :=
    congrArg Subtype.val hfv
  have hnu : 0 < ‖AlgebraicGeometry.intToEuclidean 2 u‖ := norm_pos_iff.mpr
    (by simpa [AlgebraicGeometry.intToEuclidean_eq_zero_iff] using hu.ne_zero)
  have hnv : 0 < ‖AlgebraicGeometry.intToEuclidean 2 v‖ := norm_pos_iff.mpr
    (by simpa [AlgebraicGeometry.intToEuclidean_eq_zero_iff] using hv.ne_zero)
  have huv_r : AlgebraicGeometry.intToEuclidean 2 u =
      (‖AlgebraicGeometry.intToEuclidean 2 u‖ / ‖AlgebraicGeometry.intToEuclidean 2 v‖) •
        AlgebraicGeometry.intToEuclidean 2 v := by
    calc AlgebraicGeometry.intToEuclidean 2 u
        = ‖AlgebraicGeometry.intToEuclidean 2 u‖ •
            (‖AlgebraicGeometry.intToEuclidean 2 u‖⁻¹ • AlgebraicGeometry.intToEuclidean 2 u) := by
          rw [smul_smul, mul_inv_cancel₀ hnu.ne', one_smul]
      _ = ‖AlgebraicGeometry.intToEuclidean 2 u‖ •
            (‖AlgebraicGeometry.intToEuclidean 2 v‖⁻¹ • AlgebraicGeometry.intToEuclidean 2 v) := by
          rw [heq]
      _ = (‖AlgebraicGeometry.intToEuclidean 2 u‖ / ‖AlgebraicGeometry.intToEuclidean 2 v‖) •
            AlgebraicGeometry.intToEuclidean 2 v := by
          rw [smul_smul, div_eq_mul_inv]
  exact prim_eq_of_pos_ray hu hv (div_pos hnu hnv) huv_r

private lemma isPolytope_singleton_tuple {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hQ : IsLatticePolygon Q) (a : Fin 1) :
    Convex.IsPolytope ((![hQ.toConvexBody] a : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [Fin.eq_zero a]
  simpa [hQ.coe_toConvexBody] using hQ.isPolytope

private lemma facetBody_mv_fin_one {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : IsLatticePolygon Q)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Convex.mixedVolume (fun a : Fin 1 ↦
      ((Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) (![hQ.toConvexBody] a) :
        ConvexBody (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1)))) =
      volume.real (Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) hQ.toConvexBody :
        Set (EuclideanSpace ℝ (Fin 1))) := by
  have heq : (fun a : Fin 1 ↦
      ((Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) (![hQ.toConvexBody] a) :
        ConvexBody (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1)))) =
      fun _ ↦ (Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) hQ.toConvexBody :
        Set (EuclideanSpace ℝ (Fin 1))) := by
    funext a; fin_cases a; rfl
  rw [heq, Convex.mixedVolume_fin_one]

private lemma integral_sum_dirac_sphere (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ)
    (hf : Continuous f) (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ)
    (hc : ∀ u, 0 ≤ c u) (s : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    (∫ u, f u ∂(∑ v ∈ s, ENNReal.ofReal (c v) • Measure.dirac v)) = ∑ v ∈ s, c v * f v := by
  classical
  have hfin : ∀ t : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      IsFiniteMeasure (∑ v ∈ t, ENNReal.ofReal (c v) • Measure.dirac v) := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; infer_instance
    | insert b t hb ih_t =>
      rw [Finset.sum_insert hb]
      have : IsFiniteMeasure (ENNReal.ofReal (c b) • Measure.dirac b) := ⟨by simp⟩
      exact isFiniteMeasureAdd
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : IsFiniteMeasure (ENNReal.ofReal (c a) • Measure.dirac a) := ⟨by simp⟩
    have h2 : IsFiniteMeasure (∑ v ∈ s, ENNReal.ofReal (c v) • Measure.dirac v) := hfin s
    have hi1 : Integrable f (ENNReal.ofReal (c a) • Measure.dirac a) :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable f (∑ v ∈ s, ENNReal.ofReal (c v) • Measure.dirac v) :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_dirac _ a,
      ENNReal.toReal_ofReal (hc a), ih, Finset.sum_insert ha, smul_eq_mul]

private lemma mem_dirac_of_facetBody_pos {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hQ : IsLatticePolygon Q)
    (U : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hU : Convex.mixedSurfaceAreaMeasure ![hQ.toConvexBody] =
      ∑ u ∈ U, ENNReal.ofReal (Convex.mixedVolume fun a : Fin 1 ↦
        ((Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) (![hQ.toConvexBody] a) :
          ConvexBody (EuclideanSpace ℝ (Fin 1))) :
          Set (EuclideanSpace ℝ (Fin 1)))) • Measure.dirac u)
    (u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hu₀_pos : 0 < volume.real (Convex.facetBody (mem_sphere_zero_iff_norm.mp u₀.2)
      hQ.toConvexBody : Set (EuclideanSpace ℝ (Fin 1)))) :
    u₀ ∈ U := by
  let Qb := hQ.toConvexBody
  have hmeas_pos : 0 < (Convex.mixedSurfaceAreaMeasure ![Qb]) ({u₀} : Set _) := by
    rw [Convex.mixedSurfaceAreaMeasure_polytope_singleton ![Qb]
      (isPolytope_singleton_tuple hQ) u₀, ENNReal.ofReal_pos, facetBody_mv_fin_one hQ u₀]
    exact hu₀_pos
  by_contra hnot
  have hzero : ∀ s : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1), u₀ ∉ s →
      (∑ v ∈ s, ENNReal.ofReal (Convex.mixedVolume fun a : Fin 1 ↦
        ((Convex.facetBody (mem_sphere_zero_iff_norm.mp v.2) (![Qb] a) :
          ConvexBody (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1)))) •
        Measure.dirac v) ({u₀} : Set _) = 0 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hvs ih =>
      rw [Finset.sum_insert hvs, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (fun h ↦ hs (by rw [Set.mem_singleton_iff.mp h]; simp)),
        mul_zero, zero_add]
      exact ih fun h ↦ hs (Finset.mem_insert_of_mem h)
  have hsum0 := hzero U hnot
  rw [← hU] at hsum0
  exact hmeas_pos.ne' hsum0

private lemma finite_primitiveOuterNormals (Q : Set (EuclideanSpace ℝ (Fin 2)))
    (hQ : IsLatticePolygon Q) :
    ({u : Fin 2 → ℤ |
      LatticePolytope.IsPrimitiveVec u ∧ (outerSupportFace Q u).Nontrivial}).Finite := by
  classical
  let Qb := hQ.toConvexBody
  obtain ⟨U, hU⟩ := Convex.exists_finset_mixedSurfaceAreaMeasure_polytope_eq_sum_dirac
    ![Qb] (isPolytope_singleton_tuple hQ)
  let f : {u : Fin 2 → ℤ //
      LatticePolytope.IsPrimitiveVec u ∧ (outerSupportFace Q u).Nontrivial} →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun u ↦ unitOfPrim u.2.1
  have hf_inj : Function.Injective f := fun ⟨_, hu⟩ ⟨_, hv⟩ hfv ↦
    Subtype.ext (unitOfPrim_injective hu.1 hv.1 hfv)
  have hmemU : ∀ u : {u : Fin 2 → ℤ //
      LatticePolytope.IsPrimitiveVec u ∧ (outerSupportFace Q u).Nontrivial}, f u ∈ U := by
    intro u
    have hu_nontriv := u.2.2
    rw [outerSupportFace_def] at hu_nontriv
    have hne : AlgebraicGeometry.intToEuclidean 2 u.1 ≠ 0 := by
      simpa [AlgebraicGeometry.intToEuclidean_eq_zero_iff] using u.2.1.ne_zero
    have hface_eq : Convex.supportFaceSet Q (f u).1 =
        Convex.supportFaceSet Q (AlgebraicGeometry.intToEuclidean 2 u.1) :=
      Convex.supportFaceSet_smul_dir_of_pos Q _ (inv_pos.mpr (norm_pos_iff.mpr hne))
    have hvol_pos := facetBody_pos_of_supportFaceSet_nontrivial hQ (f u) (hface_eq ▸ hu_nontriv)
    exact mem_dirac_of_facetBody_pos hQ U hU (f u) hvol_pos
  have hsub_fin : Finite {u : Fin 2 → ℤ //
      LatticePolytope.IsPrimitiveVec u ∧ (outerSupportFace Q u).Nontrivial} :=
    Finite.of_injective (fun u ↦ (⟨f u, hmemU u⟩ : U)) fun u₁ u₂ h ↦
      hf_inj (congrArg Subtype.val h)
  exact Set.toFinite _

/-- The finite set `U_Q` of primitive outer normals to the sides of a lattice polygon `Q` (with
both `u` and `-u` included when `Q` is a nondegenerate lattice segment, and `∅` when `Q` is a
point). -/
noncomputable def primitiveOuterNormals (Q : Set (EuclideanSpace ℝ (Fin 2))) :
    Finset (Fin 2 → ℤ) :=
  @dite _ ({u : Fin 2 → ℤ |
      LatticePolytope.IsPrimitiveVec u ∧ (outerSupportFace Q u).Nontrivial}.Finite)
    (Classical.propDecidable _) (fun h ↦ h.toFinset) (fun _ ↦ ∅)

/-- Definitional unfolding of `primitiveOuterNormals`. -/
theorem primitiveOuterNormals_def (Q : Set (EuclideanSpace ℝ (Fin 2))) :
    primitiveOuterNormals Q =
      @dite _ ({u : Fin 2 → ℤ |
          LatticePolytope.IsPrimitiveVec u ∧ (outerSupportFace Q u).Nontrivial}.Finite)
        (Classical.propDecidable _) (fun h ↦ h.toFinset) (fun _ ↦ ∅) :=
  (rfl)

/-- Membership in `primitiveOuterNormals Q` for a nonempty lattice polygon `Q`. -/
theorem mem_primitiveOuterNormals_iff {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hQ : IsLatticePolygon Q) {u : Fin 2 → ℤ} :
    u ∈ primitiveOuterNormals Q ↔
      LatticePolytope.IsPrimitiveVec u ∧ (outerSupportFace Q u).Nontrivial := by
  rw [primitiveOuterNormals_def, dite_eq_left (finite_primitiveOuterNormals Q hQ),
    Set.Finite.mem_toFinset]
  rfl

/-- Support-function formula `(2.3)` for normalized mixed area:
`V(K, Q) = ∑ u ∈ U_Q, h_K(u) * Vol₁(Q^u)`. -/
theorem normMixedArea_eq_sum_supportVal_mul_latticeSegLength
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hQ : IsLatticePolygon Q) :
    normMixedArea (K : Set _) Q =
      ∑ u ∈ primitiveOuterNormals Q,
        supportVal (K : Set _) (AlgebraicGeometry.intToEuclidean 2 u) *
          (latticeSegLength (outerSupportFace Q u) : ℝ) := by
  classical
  let Qb := hQ.toConvexBody
  obtain ⟨U, hU⟩ := Convex.exists_finset_mixedSurfaceAreaMeasure_polytope_eq_sum_dirac
    ![Qb] (isPolytope_singleton_tuple hQ)
  have hint_mv : normMixedArea (K : Set _) Q =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        K.innerSupportFun u.1 ∂(Convex.mixedSurfaceAreaMeasure ![Qb]) := by
    rw [normMixedArea_def]
    have heq : ![(K : Set _), Q] =
        Fin.cons (K : Set _) (fun i : Fin 1 ↦ ((![Qb] i : ConvexBody _) : Set _)) := by
      funext i; fin_cases i
      · rfl
      · exact hQ.coe_toConvexBody.symm
    rw [heq, Convex.mixedVolume_eq_inv_mul_integral_mixedSurfaceAreaMeasure K ![Qb]]
    ring
  have hsum_dirac :
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        K.innerSupportFun u.1 ∂(Convex.mixedSurfaceAreaMeasure ![Qb])) =
      ∑ u ∈ U,
        volume.real (Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) Qb :
          Set (EuclideanSpace ℝ (Fin 1))) * K.innerSupportFun u.1 := by
    have hcont : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        K.innerSupportFun u.1 := by
      rw [← Convex.supportFunOnSphere_def K]
      exact (Convex.supportFunOnSphere K).continuous
    have hc : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        0 ≤ Convex.mixedVolume (fun a : Fin 1 ↦
          ((Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) (![Qb] a) :
            ConvexBody (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1)))) :=
      fun _ ↦ Convex.mixedVolume_nonneg _
    rw [hU, integral_sum_dirac_sphere _ hcont _ hc U]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [facetBody_mv_fin_one hQ u]
  rw [hint_mv, hsum_dirac]
  let Upos : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    U.filter fun u ↦ 0 < volume.real (Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) Qb :
      Set (EuclideanSpace ℝ (Fin 1)))
  have hsum_filt :
      (∑ u ∈ U, volume.real (Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) Qb :
          Set (EuclideanSpace ℝ (Fin 1))) * K.innerSupportFun u.1) =
        ∑ u ∈ Upos, volume.real (Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) Qb :
          Set (EuclideanSpace ℝ (Fin 1))) * K.innerSupportFun u.1 := by
    rw [← Finset.sum_filter_add_sum_filter_not U
      (fun u ↦ 0 < volume.real (Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) Qb :
        Set (EuclideanSpace ℝ (Fin 1))))]
    have hzero : (∑ u ∈ U.filter (fun u ↦ ¬ 0 < volume.real
        (Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) Qb :
          Set (EuclideanSpace ℝ (Fin 1)))),
        volume.real (Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) Qb :
          Set (EuclideanSpace ℝ (Fin 1))) * K.innerSupportFun u.1) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hle0 : volume.real (Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) Qb :
          Set (EuclideanSpace ℝ (Fin 1))) ≤ 0 := by
        simpa using (Finset.mem_filter.mp hu).2
      rw [le_antisymm hle0 MeasureTheory.measureReal_nonneg, zero_mul]
    rw [hzero, add_zero]
  rw [hsum_filt]
  have hdir : ∀ u ∈ Upos,
      ∃ (u_prim : Fin 2 → ℤ), u_prim ∈ primitiveOuterNormals Q ∧
        (∃ r : ℝ, 0 < r ∧ AlgebraicGeometry.intToEuclidean 2 u_prim = r • u.1) ∧
        volume.real (Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) Qb :
          Set (EuclideanSpace ℝ (Fin 1))) * K.innerSupportFun u.1 =
          supportVal (K : Set _) (AlgebraicGeometry.intToEuclidean 2 u_prim) *
            (latticeSegLength (outerSupportFace Q u_prim) : ℝ) := by
    intro u hu
    have hpos : 0 < volume.real (Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) Qb :
        Set (EuclideanSpace ℝ (Fin 1))) := (Finset.mem_filter.mp hu).2
    obtain ⟨z₁, z₂, hz_ne, hface_lat, n, hn_ne, hn_eq, hgcd_n⟩ :=
      exists_lattice_direction_of_unit_pos hQ u hpos
    obtain ⟨g, u_prim, hg_pos, hu_prim, hnu_eq, _⟩ :=
      LatticePolytope.exists_primitiveVec_direction hn_ne
    have hg_eq_gcd : g = Int.gcd (n 0) (n 1) := by
      have hn0 : n 0 = (g : ℤ) * u_prim 0 := by simpa using congrFun hnu_eq 0
      have hn1 : n 1 = (g : ℤ) * u_prim 1 := by simpa using congrFun hnu_eq 1
      have hgcd_u : Int.gcd (u_prim 0) (u_prim 1) = 1 := by
        have hp := LatticePolytope.isPrimitiveVec_iff.mp hu_prim
        rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
          Finset.gcd_insert, Finset.gcd_singleton] at hp
        simp only [normalize_apply, normUnit_eq_one, Units.val_one, mul_one] at hp
        rw [Int.gcd_def]
        exact (show GCDMonoid.gcd (u_prim 0).natAbs (u_prim 1).natAbs =
          (u_prim 0).natAbs.gcd (u_prim 1).natAbs from rfl).symm.trans hp
      rw [hn0, hn1, Int.gcd_mul_left, Int.natAbs_natCast, hgcd_u, mul_one]
    have hg_eq_len : g = latticeSegLength (latticeSeg z₁ z₂) := by rw [hg_eq_gcd, hgcd_n]
    have hsmul_prim : AlgebraicGeometry.intToEuclidean 2 u_prim =
        ((g : ℝ)⁻¹ * volume.real (Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) Qb :
          Set (EuclideanSpace ℝ (Fin 1)))) • u.1 := by
      have hcast_n : AlgebraicGeometry.intToEuclidean 2 n =
          (g : ℝ) • AlgebraicGeometry.intToEuclidean 2 u_prim := by
        ext i; simp [hnu_eq]
      rw [hcast_n] at hn_eq
      have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have hscl := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ (g : ℝ)⁻¹ • x) hn_eq
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hgR, one_smul] at hscl
      exact hscl.symm
    have hr_pos : 0 < (g : ℝ)⁻¹ * volume.real (Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2)
        Qb : Set (EuclideanSpace ℝ (Fin 1))) := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hg_pos)) hpos
    have hface_eq : outerSupportFace Q u_prim = Convex.supportFaceSet Q u.1 := by
      rw [outerSupportFace_def, hsmul_prim, Convex.supportFaceSet_smul_dir_of_pos Q u.1 hr_pos]
    have hu_mem : u_prim ∈ primitiveOuterNormals Q := by
      rw [mem_primitiveOuterNormals_iff hQ]
      refine ⟨hu_prim, ?_⟩
      rw [hface_eq, hface_lat, latticeSeg_def]
      exact ⟨AlgebraicGeometry.intToEuclidean 2 z₁, left_mem_segment _ _ _,
        AlgebraicGeometry.intToEuclidean 2 z₂, right_mem_segment _ _ _,
        fun h ↦ hz_ne (AlgebraicGeometry.intToEuclidean_injective 2 h)⟩
    refine ⟨u_prim, hu_mem, ⟨_, hr_pos, hsmul_prim⟩, ?_⟩
    rw [hface_eq, hface_lat, ← hg_eq_len, supportVal_coe_convexBody,
      ← K.innerSupportFun_smul_of_nonneg u.1 hpos.le, hn_eq,
      show AlgebraicGeometry.intToEuclidean 2 n =
        (g : ℝ) • AlgebraicGeometry.intToEuclidean 2 u_prim from by ext i; simp [hnu_eq],
      K.innerSupportFun_smul_of_nonneg _ (Nat.cast_nonneg g), mul_comm]
  choose dir hdir_mem hdir_ray hdir_eq using hdir
  refine Finset.sum_bij (fun u hu ↦ dir u hu) hdir_mem ?_ ?_ ?_
  · intro u₁ hu₁ u₂ hu₂ hdir12
    rcases hdir_ray u₁ hu₁ with ⟨r₁, hr₁, heq₁⟩
    rcases hdir_ray u₂ hu₂ with ⟨r₂, hr₂, heq₂⟩
    rw [hdir12] at heq₁
    have heq_unit : u₁.1 = u₂.1 := by
      have hn₁ : ‖r₁ • u₁.1‖ = r₁ := by
        rw [norm_smul, Real.norm_of_nonneg hr₁.le, mem_sphere_zero_iff_norm.mp u₁.2, mul_one]
      have hn₂ : ‖r₂ • u₂.1‖ = r₂ := by
        rw [norm_smul, Real.norm_of_nonneg hr₂.le, mem_sphere_zero_iff_norm.mp u₂.2, mul_one]
      have hr12 : r₁ = r₂ := by rw [← hn₁, ← hn₂, ← heq₁, ← heq₂]
      rw [hr12, heq₂] at heq₁
      exact smul_right_injective _ hr₂.ne' heq₁.symm
    exact Subtype.ext heq_unit
  · intro v hv
    have hv_nontriv : (outerSupportFace Q v).Nontrivial :=
      (mem_primitiveOuterNormals_iff hQ).mp hv |>.2
    have hv_prim : LatticePolytope.IsPrimitiveVec v :=
      (mem_primitiveOuterNormals_iff hQ).mp hv |>.1
    have hve_ne : AlgebraicGeometry.intToEuclidean 2 v ≠ 0 := by
      simpa [AlgebraicGeometry.intToEuclidean_eq_zero_iff] using hv_prim.ne_zero
    let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := unitOfPrim hv_prim
    have hface_eq : Convex.supportFaceSet Q u₀.1 = outerSupportFace Q v := by
      rw [outerSupportFace_def]
      exact Convex.supportFaceSet_smul_dir_of_pos Q _ (inv_pos.mpr (norm_pos_iff.mpr hve_ne))
    have hu₀_pos := facetBody_pos_of_supportFaceSet_nontrivial hQ u₀ (hface_eq ▸ hv_nontriv)
    have hu₀_Upos : u₀ ∈ Upos :=
      Finset.mem_filter.mpr ⟨mem_dirac_of_facetBody_pos hQ U hU u₀ hu₀_pos, hu₀_pos⟩
    refine ⟨u₀, hu₀_Upos, ?_⟩
    rcases hdir_ray u₀ hu₀_Upos with ⟨r, hr, heq_r⟩
    have hv_ray : AlgebraicGeometry.intToEuclidean 2 v =
        ‖AlgebraicGeometry.intToEuclidean 2 v‖ • u₀.1 := by
      simp [u₀, unitOfPrim, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hve_ne)]
    have heq_euc : AlgebraicGeometry.intToEuclidean 2 (dir u₀ hu₀_Upos) =
        (r / ‖AlgebraicGeometry.intToEuclidean 2 v‖) • AlgebraicGeometry.intToEuclidean 2 v := by
      calc AlgebraicGeometry.intToEuclidean 2 (dir u₀ hu₀_Upos)
          = r • u₀.1 := heq_r
        _ = (r / ‖AlgebraicGeometry.intToEuclidean 2 v‖) •
              (‖AlgebraicGeometry.intToEuclidean 2 v‖ • u₀.1) := by
            rw [smul_smul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hve_ne)]
        _ = (r / ‖AlgebraicGeometry.intToEuclidean 2 v‖) •
              AlgebraicGeometry.intToEuclidean 2 v := by rw [← hv_ray]
    have hdir_prim : LatticePolytope.IsPrimitiveVec (dir u₀ hu₀_Upos) :=
      ((mem_primitiveOuterNormals_iff hQ).mp (hdir_mem u₀ hu₀_Upos)).1
    exact prim_eq_of_pos_ray hdir_prim hv_prim (div_pos hr (norm_pos_iff.mpr hve_ne)) heq_euc
  · exact hdir_eq

/-- Normalized outer-normal formula `(2.4)`:
`V(K, Q) = ∑ u ∈ U_Q, h_K(Vol₁(Q^u) • u)`. -/
theorem normMixedArea_eq_sum_supportVal_normalized
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hQ : IsLatticePolygon Q) :
    normMixedArea (K : Set _) Q =
      ∑ u ∈ primitiveOuterNormals Q,
        supportVal (K : Set _)
          (AlgebraicGeometry.intToEuclidean 2
            ((latticeSegLength (outerSupportFace Q u) : ℤ) • u)) := by
  rw [normMixedArea_eq_sum_supportVal_mul_latticeSegLength K hQ]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hcast : AlgebraicGeometry.intToEuclidean 2
      ((latticeSegLength (outerSupportFace Q u) : ℤ) • u) =
      (latticeSegLength (outerSupportFace Q u) : ℝ) • AlgebraicGeometry.intToEuclidean 2 u := by
    ext i; simp
  simp_rw [hcast, supportVal_coe_convexBody]
  rw [K.innerSupportFun_smul_of_nonneg _ (Nat.cast_nonneg _), mul_comm]

/-- Lattice-polygon version of `(2.3)`. -/
theorem normMixedArea_eq_sum_supportVal_mul_latticeSegLength_latticePolygon
    {P Q : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsLatticePolygon P) (hQ : IsLatticePolygon Q) :
    normMixedArea P Q =
      ∑ u ∈ primitiveOuterNormals Q,
        supportVal P (AlgebraicGeometry.intToEuclidean 2 u) *
          (latticeSegLength (outerSupportFace Q u) : ℝ) := by
  simpa [hP.coe_toConvexBody] using
    normMixedArea_eq_sum_supportVal_mul_latticeSegLength hP.toConvexBody hQ

/-- Lattice-polygon version of `(2.4)`. -/
theorem normMixedArea_eq_sum_supportVal_normalized_latticePolygon
    {P Q : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsLatticePolygon P) (hQ : IsLatticePolygon Q) :
    normMixedArea P Q =
      ∑ u ∈ primitiveOuterNormals Q,
        supportVal P
          (AlgebraicGeometry.intToEuclidean 2
            ((latticeSegLength (outerSupportFace Q u) : ℤ) • u)) := by
  simpa [hP.coe_toConvexBody] using
    normMixedArea_eq_sum_supportVal_normalized hP.toConvexBody hQ

end Papers.arxiv_2602_16104
