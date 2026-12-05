module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "The Probability That
   the Incenter of a Triangle Lies in a Random Diameter Disk", arXiv:2608.27491 (v1),
   https://arxiv.org/abs/2608.27491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27491.BoundaryIntegrals
public import Papers.arxiv_2608_27491.DirectionalConeMeasure
public import Papers.arxiv_2608_27491.TriangleTrigonometry

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Local Side Frames and Boundary Side-Pair Measures

Formalization of the local orthonormal side-frame geometry, affine rescaling, and exact
two-dimensional boundary arclength measures `sidePair_measure_eq` for same-side (`k₁ = k₂`,
`\eqref{eq:sameside}`) and adjacent-side (`k₁ ≠ k₂`, `\eqref{eq:adjacent}`) pairs in Stanley
Rabinowitz, *The Probability That the Incenter of a Triangle Lies in a Random Diameter Disk*
(`arXiv:2608.27491v1`), proved under standard Lean axioms.
-/

@[expose] public section

open Affine EuclideanGeometry Module Set MeasureTheory
open scoped RealInnerProductSpace ENNReal Real Pointwise

namespace Papers.arxiv_2608_27491
/-! ### Section 3: Local Orthonormal Side Frames and Exact Formula (Theorem 3.1) -/

section ExactFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def angleVertex (t : Affine.Triangle ℝ E) : Fin 3 → ℝ
  | 0 => angleA t
  | 1 => angleB t
  | 2 => angleC t

private noncomputable def cotStart (t : Affine.Triangle ℝ E) (k : Fin 3) : ℝ :=
  Real.cot (angleVertex t k / 2)

private noncomputable def cotEnd (t : Affine.Triangle ℝ E) (k : Fin 3) : ℝ :=
  cotStart t (finRotate 3 k)

private noncomputable def sideTouchpoint (t : Affine.Triangle ℝ E) (k : Fin 3) : E :=
  t.touchpoint ∅ (finRotate 3 (finRotate 3 k))

private noncomputable def sideNormal (t : Affine.Triangle ℝ E) (k : Fin 3) : E :=
  t.inradius⁻¹ • (sideTouchpoint t k - t.incenter)

private noncomputable def sideTangent (t : Affine.Triangle ℝ E) (k : Fin 3) : E :=
  (t.toPolygon.edgeLength k)⁻¹ • t.toPolygon.edgeVec k

private lemma dist_vertex_touchpoint_eq (t : Affine.Triangle ℝ E) {v i j : Fin 3}
    (hvi : v ≠ i) (hvj : v ≠ j) :
    dist (t.points v) (t.touchpoint ∅ i) = dist (t.points v) (t.touchpoint ∅ j) := by
  have hm : ∀ k : Fin 3, v ≠ k → t.points v ∈ affineSpan ℝ (Set.range (t.faceOpposite k).points) :=
    fun k hvk ↦ subset_affineSpan ℝ _
      (t.range_faceOpposite_points k ▸ mem_image_of_mem _ (by simp [hvk]))
  exact (t.isTangentAt_insphere_touchpoint i).dist_eq_of_mem_of_mem
    (t.isTangentAt_insphere_touchpoint j) (hm i hvi) (hm j hvj)

private lemma dist_start_sideTouchpoint (t : Affine.Triangle ℝ E) (k : Fin 3) :
    dist (t.toPolygon k) (sideTouchpoint t k) = t.inradius * cotStart t k := by
  have hr : t.inradius ≠ 0 := t.inradius_pos.ne'
  fin_cases k
  · change dist (t.toPolygon 0) (sideTouchpoint t 0) = t.inradius * cotStart t 0
    simp only [t.toPolygon_vertices, sideTouchpoint, cotStart, angleVertex,
      show finRotate 3 (finRotate 3 0) = 2 by decide]
    rw [dist_vertex_touchpoint_eq t (v := 0) (i := 2) (j := 1) (by decide) (by decide),
      dist_point_zero_touchpoint_one, cot_half_angleA_eq]
    exact (mul_div_cancel₀ _ hr).symm
  · change dist (t.toPolygon 1) (sideTouchpoint t 1) = t.inradius * cotStart t 1
    simp only [t.toPolygon_vertices, sideTouchpoint, cotStart, angleVertex,
      show finRotate 3 (finRotate 3 1) = 0 by decide]
    rw [dist_vertex_touchpoint_eq t (v := 1) (i := 0) (j := 2) (by decide) (by decide),
      dist_point_one_touchpoint_two, cot_half_angleB_eq]
    exact (mul_div_cancel₀ _ hr).symm
  · change dist (t.toPolygon 2) (sideTouchpoint t 2) = t.inradius * cotStart t 2
    simp only [t.toPolygon_vertices, sideTouchpoint, cotStart, angleVertex,
      show finRotate 3 (finRotate 3 2) = 1 by decide]
    rw [dist_vertex_touchpoint_eq t (v := 2) (i := 1) (j := 0) (by decide) (by decide),
      dist_point_two_touchpoint_zero, cot_half_angleC_eq]
    exact (mul_div_cancel₀ _ hr).symm

private lemma edgeLength_eq_inradius_mul_cot_sum (t : Affine.Triangle ℝ E) (k : Fin 3) :
    t.toPolygon.edgeLength k = t.inradius * (cotStart t k + cotEnd t k) := by
  have hr : t.inradius ≠ 0 := t.inradius_pos.ne'
  have hsbtw : Sbtw ℝ (t.toPolygon k) (sideTouchpoint t k) (t.toPolygon (finRotate 3 k)) := by
    fin_cases k
    · simpa [t.toPolygon_vertices, sideTouchpoint, show finRotate 3 0 = 1 by decide,
        show finRotate 3 (finRotate 3 0) = 2 by decide] using
        t.sbtw_touchpoint_empty (by decide : (0 : Fin 3) ≠ 2) (by decide) (by decide)
    · simpa [t.toPolygon_vertices, sideTouchpoint, show finRotate 3 1 = 2 by decide,
        show finRotate 3 (finRotate 3 1) = 0 by decide] using
        t.sbtw_touchpoint_empty (by decide : (1 : Fin 3) ≠ 0) (by decide) (by decide)
    · simpa [t.toPolygon_vertices, sideTouchpoint, show finRotate 3 2 = 0 by decide,
        show finRotate 3 (finRotate 3 2) = 1 by decide] using
        t.sbtw_touchpoint_empty (by decide : (2 : Fin 3) ≠ 1) (by decide) (by decide)
  have hsplit : t.toPolygon.edgeLength k =
      dist (t.toPolygon k) (sideTouchpoint t k) +
        dist (sideTouchpoint t k) (t.toPolygon (finRotate 3 k)) := by
    rcases hsbtw.1 with ⟨a, ha, ha_eq⟩
    rw [← ha_eq, Polygon.edgeLength_def,
      dist_comm ((Triangle.toPolygon t).vertices k)
        (AffineMap.lineMap ((Triangle.toPolygon t).vertices k)
          ((Triangle.toPolygon t).vertices ((finRotate 3) k)) a),
      dist_lineMap_left, dist_lineMap_right, Real.norm_of_nonneg ha.1,
      Real.norm_of_nonneg (sub_nonneg.mpr ha.2)]
    ring
  have hend :
      dist (sideTouchpoint t k) (t.toPolygon (finRotate 3 k)) = t.inradius * cotEnd t k := by
    fin_cases k
    · change dist (sideTouchpoint t 0) (t.toPolygon (finRotate 3 0)) = t.inradius * cotEnd t 0
      simp only [t.toPolygon_vertices, sideTouchpoint, cotEnd, cotStart, angleVertex,
        show finRotate 3 0 = 1 by decide, show finRotate 3 1 = 2 by decide]
      rw [dist_comm, dist_point_one_touchpoint_two, cot_half_angleB_eq]
      exact (mul_div_cancel₀ _ hr).symm
    · change dist (sideTouchpoint t 1) (t.toPolygon (finRotate 3 1)) = t.inradius * cotEnd t 1
      simp only [t.toPolygon_vertices, sideTouchpoint, cotEnd, cotStart, angleVertex,
        show finRotate 3 1 = 2 by decide, show finRotate 3 2 = 0 by decide]
      rw [dist_comm, dist_point_two_touchpoint_zero, cot_half_angleC_eq]
      exact (mul_div_cancel₀ _ hr).symm
    · change dist (sideTouchpoint t 2) (t.toPolygon (finRotate 3 2)) = t.inradius * cotEnd t 2
      simp only [t.toPolygon_vertices, sideTouchpoint, cotEnd, cotStart, angleVertex,
        show finRotate 3 2 = 0 by decide, show finRotate 3 0 = 1 by decide]
      rw [dist_comm, dist_point_zero_touchpoint_one, cot_half_angleA_eq]
      exact (mul_div_cancel₀ _ hr).symm
  rw [hsplit, dist_start_sideTouchpoint, hend, mul_add]

private lemma sideTouchpoint_eq_add_tangent (t : Affine.Triangle ℝ E) (k : Fin 3) :
    sideTouchpoint t k = t.toPolygon k + (t.inradius * cotStart t k) • sideTangent t k := by
  have hsbtw : Sbtw ℝ (t.toPolygon k) (sideTouchpoint t k) (t.toPolygon (finRotate 3 k)) := by
    fin_cases k
    · simpa [t.toPolygon_vertices, sideTouchpoint, show finRotate 3 0 = 1 by decide,
        show finRotate 3 (finRotate 3 0) = 2 by decide] using
        t.sbtw_touchpoint_empty (by decide : (0 : Fin 3) ≠ 2) (by decide) (by decide)
    · simpa [t.toPolygon_vertices, sideTouchpoint, show finRotate 3 1 = 2 by decide,
        show finRotate 3 (finRotate 3 1) = 0 by decide] using
        t.sbtw_touchpoint_empty (by decide : (1 : Fin 3) ≠ 0) (by decide) (by decide)
    · simpa [t.toPolygon_vertices, sideTouchpoint, show finRotate 3 2 = 0 by decide,
        show finRotate 3 (finRotate 3 2) = 1 by decide] using
        t.sbtw_touchpoint_empty (by decide : (2 : Fin 3) ≠ 1) (by decide) (by decide)
  rcases hsbtw.1 with ⟨a, ha, ha_eq⟩
  have hlen_pos : 0 < t.toPolygon.edgeLength k := by
    rw [Polygon.edgeLength_def, t.toPolygon_vertices]
    exact dist_pos.mpr (t.independent.injective.ne (by fin_cases k <;> decide))
  have hdist_a : dist (t.toPolygon k) (sideTouchpoint t k) = a * t.toPolygon.edgeLength k := by
    rw [dist_comm, ← ha_eq, dist_lineMap_left, Real.norm_of_nonneg ha.1, Polygon.edgeLength_def,
      dist_comm]
  rw [dist_start_sideTouchpoint] at hdist_a
  have ha_val : a = (t.inradius * cotStart t k) / t.toPolygon.edgeLength k :=
    (eq_div_iff hlen_pos.ne').mpr hdist_a.symm
  rw [← ha_eq, ha_val, AffineMap.lineMap_apply_module, sideTangent, Polygon.edgeVec_def,
    vsub_eq_sub, smul_smul, div_eq_mul_inv, sub_smul, one_smul, smul_sub]
  abel

private lemma edgeArcParam_sub_incenter (t : Affine.Triangle ℝ E) (k : Fin 3) (u : ℝ) :
    edgeArcParam t.toPolygon k u - t.incenter =
      t.inradius • (sideNormal t k + ((u - t.inradius * cotStart t k) / t.inradius) •
        sideTangent t k) := by
  have hr : t.inradius ≠ 0 := t.inradius_pos.ne'
  have harc : edgeArcParam t.toPolygon k u = t.toPolygon k + u • sideTangent t k := by
    simp only [edgeArcParam_def, sideTangent, smul_smul, div_eq_mul_inv]
  have htouch := sideTouchpoint_eq_add_tangent t k
  have hsplit : edgeArcParam t.toPolygon k u - t.incenter =
      (sideTouchpoint t k - t.incenter) + (u - t.inradius * cotStart t k) • sideTangent t k := by
    rw [harc, htouch, sub_smul]
    abel
  rw [hsplit, smul_add, sideNormal, smul_smul, mul_inv_cancel₀ hr, one_smul, smul_smul,
    mul_div_cancel₀ _ hr]

private lemma sideNormal_frame_properties (t : Affine.Triangle ℝ E) (k : Fin 3) :
    ‖sideNormal t k‖ = 1 ∧ ‖sideTangent t k‖ = 1 ∧ ⟪sideNormal t k, sideTangent t k⟫ = 0 := by
  have hr_pos : 0 < t.inradius := t.inradius_pos
  have hlen_pos : 0 < t.toPolygon.edgeLength k := by
    rw [edgeLength_eq_inradius_mul_cot_sum]
    have hc1 : 0 < cotStart t k := by
      fin_cases k <;> [exact cot_half_angleA_pos t; exact cot_half_angleB_pos t;
        exact cot_half_angleC_pos t]
    have hc2 : 0 < cotEnd t k := by
      fin_cases k <;> [exact cot_half_angleB_pos t; exact cot_half_angleC_pos t;
        exact cot_half_angleA_pos t]
    positivity
  let opp := finRotate 3 (finRotate 3 k)
  have htan := t.isTangentAt_insphere_touchpoint opp
  have hdist_T : ‖sideTouchpoint t k - t.incenter‖ = t.inradius := by
    rw [← dist_eq_norm]
    exact Metric.mem_sphere.mp htan.mem_sphere
  have hn_norm : ‖sideNormal t k‖ = 1 := by
    rw [sideNormal, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), hdist_T,
      inv_mul_cancel₀ hr_pos.ne']
  have hτ_norm : ‖sideTangent t k‖ = 1 := by
    rw [sideTangent, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlen_pos),
      ← t.toPolygon.edgeLength_eq_norm_edgeVec, inv_mul_cancel₀ hlen_pos.ne']
  have horth : ⟪sideNormal t k, sideTangent t k⟫ = 0 := by
    have hk1 : t.toPolygon k ∈ affineSpan ℝ (Set.range (t.faceOpposite opp).points) := by
      refine subset_affineSpan ℝ _ ?_
      rw [Simplex.range_faceOpposite_points, t.toPolygon_vertices]
      exact mem_image_of_mem _ (by fin_cases k <;> simp [opp])
    have hk2 : t.toPolygon (finRotate 3 k) ∈
        affineSpan ℝ (Set.range (t.faceOpposite opp).points) := by
      refine subset_affineSpan ℝ _ ?_
      rw [Simplex.range_faceOpposite_points, t.toPolygon_vertices]
      exact mem_image_of_mem _ (by fin_cases k <;> simp [opp])
    have h1 : ⟪t.toPolygon k -ᵥ sideTouchpoint t k, sideTouchpoint t k -ᵥ t.incenter⟫ = 0 :=
      htan.inner_left_eq_zero_of_mem hk1
    have h2 : ⟪t.toPolygon (finRotate 3 k) -ᵥ sideTouchpoint t k,
        sideTouchpoint t k -ᵥ t.incenter⟫ = 0 :=
      htan.inner_left_eq_zero_of_mem hk2
    have horth_raw : ⟪sideTouchpoint t k - t.incenter, t.toPolygon.edgeVec k⟫ = 0 := by
      have hdiff : t.toPolygon.edgeVec k =
          (t.toPolygon (finRotate 3 k) -ᵥ sideTouchpoint t k) -
            (t.toPolygon k -ᵥ sideTouchpoint t k) := by
        rw [Polygon.edgeVec_def, vsub_sub_vsub_cancel_right]
      rw [real_inner_comm, ← vsub_eq_sub, hdiff, inner_sub_left, h2, h1, sub_zero]
    rw [sideNormal, sideTangent, inner_smul_left, inner_smul_right, conj_trivial, horth_raw,
      mul_zero, mul_zero]
  exact ⟨hn_norm, hτ_norm, horth⟩

private lemma adjacent_frame_relations (t : Affine.Triangle ℝ E) (k : Fin 3) :
    let k' := finRotate 3 k
    let θ := angleVertex t k'
    let z := cotEnd t k
    sideNormal t k + z • sideTangent t k = sideNormal t k' + z • (-sideTangent t k') ∧
    ⟪sideTangent t k, -sideTangent t k'⟫ = Real.cos θ ∧
    ⟪sideNormal t k', sideTangent t k⟫ = Real.sin θ ∧
    ⟪sideNormal t k, -sideTangent t k'⟫ = Real.sin θ ∧
    ⟪sideNormal t k, sideNormal t k'⟫ = -Real.cos θ := by
  intro k' θ z
  have hr : t.inradius ≠ 0 := t.inradius_pos.ne'
  obtain ⟨hn1, hτ1, ho1⟩ := sideNormal_frame_properties t k
  obtain ⟨hn2, hτ2, ho2⟩ := sideNormal_frame_properties t k'
  have hV_eq1 : t.toPolygon k' - t.incenter =
      t.inradius • (sideNormal t k + z • sideTangent t k) := by
    have hlen_k : t.toPolygon.edgeLength k ≠ 0 := by
      rw [edgeLength_eq_inradius_mul_cot_sum]
      have hc1 : 0 < cotStart t k := by
        fin_cases k <;> [exact cot_half_angleA_pos t; exact cot_half_angleB_pos t;
          exact cot_half_angleC_pos t]
      have hc2 : 0 < cotEnd t k := by
        fin_cases k <;> [exact cot_half_angleB_pos t; exact cot_half_angleC_pos t;
          exact cot_half_angleA_pos t]
      positivity
    have hV : t.toPolygon k' = t.toPolygon k + t.toPolygon.edgeLength k • sideTangent t k := by
      simp only [sideTangent, Polygon.edgeVec_def, vsub_eq_sub, smul_smul,
        mul_inv_cancel₀ hlen_k, one_smul]
      abel
    have hT := sideTouchpoint_eq_add_tangent t k
    have hlen_sum := edgeLength_eq_inradius_mul_cot_sum t k
    have hsplit : t.toPolygon k' - t.incenter =
        (sideTouchpoint t k - t.incenter) + (t.inradius * z) • sideTangent t k := by
      rw [hV, hT, hlen_sum, mul_add, add_smul]
      dsimp [z]
      abel
    rw [hsplit, smul_add, sideNormal, smul_smul, mul_inv_cancel₀ hr, one_smul, smul_smul]
  have hV_eq2 : t.toPolygon k' - t.incenter =
      t.inradius • (sideNormal t k' + z • (-sideTangent t k')) := by
    have hT := sideTouchpoint_eq_add_tangent t k'
    have hz_eq : cotStart t k' = z := rfl
    have hsplit : t.toPolygon k' - t.incenter =
        (sideTouchpoint t k' - t.incenter) + (t.inradius * z) • (-sideTangent t k') := by
      rw [hT, hz_eq, smul_neg]
      abel
    rw [hsplit, smul_add, sideNormal, smul_smul, mul_inv_cancel₀ hr, one_smul, smul_smul]
  have hframe_eq :
      sideNormal t k + z • sideTangent t k = sideNormal t k' + z • (-sideTangent t k') :=
    smul_right_injective E hr (hV_eq1.symm.trans hV_eq2)
  have hcos_τ : ⟪sideTangent t k, -sideTangent t k'⟫ = Real.cos θ := by
    have hτ1_neg : -sideTangent t k =
        (dist (t.toPolygon k') (t.toPolygon k))⁻¹ • (t.toPolygon k - t.toPolygon k') := by
      rw [dist_comm, ← Polygon.edgeLength_def, sideTangent, Polygon.edgeVec_def, vsub_eq_sub,
        ← smul_neg, neg_sub]
    have hτ2_pos : sideTangent t k' =
        (dist (t.toPolygon k') (t.toPolygon (finRotate 3 k')))⁻¹ •
          (t.toPolygon (finRotate 3 k') - t.toPolygon k') := by
      rw [← Polygon.edgeLength_def, sideTangent, Polygon.edgeVec_def, vsub_eq_sub]
    have hneg_in : ⟪sideTangent t k, -sideTangent t k'⟫ = ⟪-sideTangent t k, sideTangent t k'⟫ := by
      rw [inner_neg_left, inner_neg_right]
    rw [hneg_in, hτ1_neg, hτ2_pos, inner_smul_left, inner_smul_right, conj_trivial, ← vsub_eq_sub,
      ← vsub_eq_sub, ← mul_assoc, ← mul_inv, mul_comm (dist (t.toPolygon k') _), inv_mul_eq_div]
    dsimp [k', θ, angleVertex]
    have hcos_cot : ∀ {α : ℝ}, 0 < α → α < Real.pi →
        Real.cos α = 1 - 2 / (Real.cot (α / 2) ^ 2 + 1) := by
      intro α h0 hπ
      have hs : Real.sin (α / 2) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
      have hc := Real.cos_two_mul' (α / 2)
      rw [show 2 * (α / 2) = α by ring] at hc
      have h2 : Real.sin (α / 2) ^ 2 + Real.cos (α / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      rw [Real.cot_eq_cos_div_sin, hc]
      field_simp [hs]
      generalize Real.cos (α / 2) = c at h2 ⊢
      generalize Real.sin (α / 2) = s at h2 ⊢
      linear_combination (c ^ 2 - s ^ 2) * h2
    have hdC : dist (t.points 0) (t.points 1) = sideC t := by
      have h := edgeLength_eq_inradius_mul_cot_sum t 0
      simp only [Polygon.edgeLength_def, t.toPolygon_vertices, cotStart, cotEnd, angleVertex,
        show finRotate 3 0 = 1 by decide, cot_half_angleA_eq, cot_half_angleB_eq,
        semiperimeter_eq] at h
      rw [h]; field_simp [hr]; ring
    have hdA : dist (t.points 1) (t.points 2) = sideA t := by
      have h := edgeLength_eq_inradius_mul_cot_sum t 1
      simp only [Polygon.edgeLength_def, t.toPolygon_vertices, cotStart, cotEnd, angleVertex,
        show finRotate 3 1 = 2 by decide, cot_half_angleB_eq, cot_half_angleC_eq,
        semiperimeter_eq] at h
      rw [h]; field_simp [hr]; ring
    have hdB : dist (t.points 2) (t.points 0) = sideB t := by
      have h := edgeLength_eq_inradius_mul_cot_sum t 2
      simp only [Polygon.edgeLength_def, t.toPolygon_vertices, cotStart, cotEnd, angleVertex,
        show finRotate 3 2 = 0 by decide, cot_half_angleC_eq, cot_half_angleA_eq,
        semiperimeter_eq] at h
      rw [h]; field_simp [hr]; ring
    have hlaw : ∀ p₁ p₂ p₃ : E,
        ⟪p₁ - p₂, p₃ - p₂⟫ / (dist p₁ p₂ * dist p₃ p₂) =
          (dist p₁ p₂ ^ 2 + dist p₃ p₂ ^ 2 - dist p₁ p₃ ^ 2) / (2 * dist p₁ p₂ * dist p₃ p₂) := by
      intro p₁ p₂ p₃
      have hsub : dist p₁ p₃ ^ 2 =
          dist p₁ p₂ ^ 2 - 2 * ⟪p₁ - p₂, p₃ - p₂⟫ + dist p₃ p₂ ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_right p₁ p₃ p₂,
          norm_sub_sq_real]
      have hin : ⟪p₁ - p₂, p₃ - p₂⟫ =
          (dist p₁ p₂ ^ 2 + dist p₃ p₂ ^ 2 - dist p₁ p₃ ^ 2) / 2 := by linarith
      rw [hin]; ring
    have hr2s : t.inradius ^ 2 * t.toPolygon.semiperimeter =
        (t.toPolygon.semiperimeter - sideA t) * (t.toPolygon.semiperimeter - sideB t) *
          (t.toPolygon.semiperimeter - sideC t) := by
      have hp := pairwise_cot_half_eq t
      rw [cot_half_angleA_eq, cot_half_angleB_eq, cot_half_angleC_eq] at hp
      have hK := volume_eq_inradius_mul_semiperimeter t
      have hR := four_mul_circumradius_mul_volume t
      have hmul : (((t.toPolygon.semiperimeter - sideA t) / t.inradius) *
          ((t.toPolygon.semiperimeter - sideB t) / t.inradius) +
          ((t.toPolygon.semiperimeter - sideB t) / t.inradius) *
            ((t.toPolygon.semiperimeter - sideC t) / t.inradius) +
          ((t.toPolygon.semiperimeter - sideC t) / t.inradius) *
            ((t.toPolygon.semiperimeter - sideA t) / t.inradius)) *
          (t.inradius ^ 2 * t.toPolygon.semiperimeter) =
          (1 + 4 * t.circumradius / t.inradius) * (t.inradius ^ 2 * t.toPolygon.semiperimeter) :=
        congrArg (· * (t.inradius ^ 2 * t.toPolygon.semiperimeter)) hp
      have hlhs : (((t.toPolygon.semiperimeter - sideA t) / t.inradius) *
          ((t.toPolygon.semiperimeter - sideB t) / t.inradius) +
          ((t.toPolygon.semiperimeter - sideB t) / t.inradius) *
            ((t.toPolygon.semiperimeter - sideC t) / t.inradius) +
          ((t.toPolygon.semiperimeter - sideC t) / t.inradius) *
            ((t.toPolygon.semiperimeter - sideA t) / t.inradius)) *
          (t.inradius ^ 2 * t.toPolygon.semiperimeter) =
          ((t.toPolygon.semiperimeter - sideA t) * (t.toPolygon.semiperimeter - sideB t) +
            (t.toPolygon.semiperimeter - sideB t) * (t.toPolygon.semiperimeter - sideC t) +
            (t.toPolygon.semiperimeter - sideC t) * (t.toPolygon.semiperimeter - sideA t)) *
            t.toPolygon.semiperimeter := by
        field_simp [hr]
      have hrhs : (1 + 4 * t.circumradius / t.inradius) *
          (t.inradius ^ 2 * t.toPolygon.semiperimeter) =
          t.inradius ^ 2 * t.toPolygon.semiperimeter + sideA t * sideB t * sideC t := by
        calc
          (1 + 4 * t.circumradius / t.inradius) * (t.inradius ^ 2 * t.toPolygon.semiperimeter)
            = t.inradius ^ 2 * t.toPolygon.semiperimeter +
                4 * t.circumradius * (t.inradius * t.toPolygon.semiperimeter) := by
                field_simp [hr]
          _ = t.inradius ^ 2 * t.toPolygon.semiperimeter + sideA t * sideB t * sideC t := by
                rw [← hK, hR]
      have hsem := semiperimeter_eq t
      linarith [show
          ((t.toPolygon.semiperimeter - sideA t) * (t.toPolygon.semiperimeter - sideB t) +
            (t.toPolygon.semiperimeter - sideB t) * (t.toPolygon.semiperimeter - sideC t) +
            (t.toPolygon.semiperimeter - sideC t) * (t.toPolygon.semiperimeter - sideA t)) *
            t.toPolygon.semiperimeter - sideA t * sideB t * sideC t =
          (t.toPolygon.semiperimeter - sideA t) * (t.toPolygon.semiperimeter - sideB t) *
            (t.toPolygon.semiperimeter - sideC t) by
          linear_combination
            t.toPolygon.semiperimeter ^ 2 *
              (by linarith : 2 * t.toPolygon.semiperimeter - (sideA t + sideB t + sideC t) = 0)]
    have ha_ne : sideA t ≠ 0 := (sideA_pos t).ne'
    have hb_ne : sideB t ≠ 0 := (sideB_pos t).ne'
    have hc_ne : sideC t ≠ 0 := (sideC_pos t).ne'
    have hs_ne : t.toPolygon.semiperimeter ≠ 0 := (semiperimeter_pos t).ne'
    have hsem := semiperimeter_eq t
    have hr2 : t.inradius ^ 2 =
        ((t.toPolygon.semiperimeter - sideA t) * (t.toPolygon.semiperimeter - sideB t) *
          (t.toPolygon.semiperimeter - sideC t)) / t.toPolygon.semiperimeter :=
      (eq_div_iff hs_ne).mpr hr2s
    have habc_ne : sideA t + sideB t + sideC t ≠ 0 := by
      have := sideA_pos t; have := sideB_pos t; have := sideC_pos t; positivity
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin 3) = 0 := rfl
      rw [hk0]
      simp only [show finRotate 3 0 = 1 by decide, show finRotate 3 1 = 2 by decide]
      rw [dist_comm (t.points 1) (t.points 2), dist_comm (t.points 1) (t.points 0), mul_comm,
        hlaw, dist_comm (t.points 2) (t.points 1), dist_comm (t.points 0) (t.points 2),
        hdA, hdC, hdB, hcos_cot (angleB_pos t) (angleB_lt_pi t), cot_half_angleB_eq]
      have hden : ((t.toPolygon.semiperimeter - sideB t) / t.inradius) ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hr, ha_ne, hc_ne, hs_ne, hden]
      rw [hr2, hsem]
      field_simp [habc_ne]
      ring
    · have hk1 : (⟨1, hk⟩ : Fin 3) = 1 := rfl
      rw [hk1]
      simp only [show finRotate 3 1 = 2 by decide, show finRotate 3 2 = 0 by decide]
      rw [dist_comm (t.points 2) (t.points 0), dist_comm (t.points 2) (t.points 1), mul_comm,
        hlaw, dist_comm (t.points 0) (t.points 2), dist_comm (t.points 1) (t.points 0),
        hdB, hdA, hdC, hcos_cot (angleC_pos t) (angleC_lt_pi t), cot_half_angleC_eq]
      have hden : ((t.toPolygon.semiperimeter - sideC t) / t.inradius) ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hr, ha_ne, hb_ne, hs_ne, hden]
      rw [hr2, hsem]
      field_simp [habc_ne]
      ring
    · have hk2 : (⟨2, hk⟩ : Fin 3) = 2 := rfl
      rw [hk2]
      simp only [show finRotate 3 2 = 0 by decide, show finRotate 3 0 = 1 by decide]
      rw [dist_comm (t.points 0) (t.points 1), dist_comm (t.points 0) (t.points 2), mul_comm,
        hlaw, dist_comm (t.points 1) (t.points 0), dist_comm (t.points 2) (t.points 1),
        hdC, hdB, hdA, hcos_cot (angleA_pos t) (angleA_lt_pi t), cot_half_angleA_eq]
      have hden : ((t.toPolygon.semiperimeter - sideA t) / t.inradius) ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hr, hb_ne, hc_ne, hs_ne, hden]
      rw [hr2, hsem]
      field_simp [habc_ne]
      ring
    · omega
  have hθ_pos : 0 < θ := by
    fin_cases k <;> [exact angleB_pos t; exact angleC_pos t; exact angleA_pos t]
  have hθ_lt : θ < Real.pi := by
    fin_cases k <;> [exact angleB_lt_pi t; exact angleC_lt_pi t; exact angleA_lt_pi t]
  have hsin_half : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hz_def : z = Real.cot (θ / 2) := rfl
  have hz_trig1 : z * (1 - Real.cos θ) = Real.sin θ := by
    rw [hz_def, Real.cot_eq_cos_div_sin]
    have h1 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      simpa [two_mul] using Real.sin_two_mul (θ / 2)
    have h2 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have hc := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hc
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [h1, h2]
    field_simp
  have hz_trig2 : 1 - z * Real.sin θ = -Real.cos θ := by
    rw [hz_def, Real.cot_eq_cos_div_sin]
    have h1 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      simpa [two_mul] using Real.sin_two_mul (θ / 2)
    have hc := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc
    rw [h1, hc]
    field_simp
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hn2_τ1 : ⟪sideNormal t k', sideTangent t k⟫ = Real.sin θ := by
    have h1 := congrArg (fun v : E ↦ ⟪v, sideTangent t k⟫) hframe_eq
    rw [inner_add_left, inner_smul_left, conj_trivial, ho1, real_inner_self_eq_norm_sq, hτ1,
      one_pow, mul_one, zero_add, inner_add_left, inner_smul_left, conj_trivial,
      real_inner_comm (sideTangent t k) (-sideTangent t _), hcos_τ] at h1
    linarith
  have hn1_τ2 : ⟪sideNormal t k, -sideTangent t k'⟫ = Real.sin θ := by
    have h1 := congrArg (fun v : E ↦ ⟪v, -sideTangent t k'⟫) hframe_eq
    have ho2' : ⟪sideNormal t k', -sideTangent t k'⟫ = 0 := by rw [inner_neg_right, ho2, neg_zero]
    have hτ2' : ⟪-sideTangent t k', -sideTangent t k'⟫ = 1 := by
      rw [inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, hτ2, one_pow]
    rw [inner_add_left, inner_smul_left, conj_trivial, hcos_τ, inner_add_left, inner_smul_left,
      conj_trivial, ho2', hτ2', mul_one, zero_add] at h1
    linarith
  have hn1_n2 : ⟪sideNormal t k, sideNormal t k'⟫ = -Real.cos θ := by
    have h1 := congrArg (fun v : E ↦ ⟪v, sideNormal t k'⟫) hframe_eq
    rw [inner_add_left, inner_smul_left, conj_trivial,
      real_inner_comm (sideNormal t _) (sideTangent t k), hn2_τ1,
      inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hn2, one_pow,
      inner_neg_left, real_inner_comm (sideNormal t _) (sideTangent t _), ho2, neg_zero,
      mul_zero, add_zero] at h1
    linarith
  exact ⟨hframe_eq, hcos_τ, hn2_τ1, hn1_τ2, hn1_n2⟩

private lemma volume_real_prod_affine_rescale {a₁ b₁ a₂ b₂ r : ℝ} (hr : 0 < r)
    (P : ℝ × ℝ → Prop) :
    (volume.prod volume).real
      {p : ℝ × ℝ | p.1 ∈ Icc 0 (r * (a₁ + b₁)) ∧ p.2 ∈ Icc 0 (r * (a₂ + b₂)) ∧
        P (p.1 - r * a₁, p.2 - r * a₂)} =
    r ^ 2 * (volume.prod volume).real
      {q : ℝ × ℝ | q.1 ∈ Icc (-a₁) b₁ ∧ q.2 ∈ Icc (-a₂) b₂ ∧ P (r * q.1, r * q.2)} := by
  let S : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q.1 ∈ Icc (-a₁) b₁ ∧ q.2 ∈ Icc (-a₂) b₂ ∧ P (r * q.1, r * q.2)}
  have hT_eq :
      {p : ℝ × ℝ | p.1 ∈ Icc 0 (r * (a₁ + b₁)) ∧ p.2 ∈ Icc 0 (r * (a₂ + b₂)) ∧
        P (p.1 - r * a₁, p.2 - r * a₂)} =
      (fun z : ℝ × ℝ ↦ (r * a₁, r * a₂) + z) '' (r • S) := by
    ext p
    simp only [mem_image, mem_smul_set, mem_ofPred_eq, mem_Icc]
    refine ⟨fun ⟨⟨hp1_0, hp1_hi⟩, ⟨hp2_0, hp2_hi⟩, hPp⟩ ↦ ?_, ?_⟩
    · refine ⟨(p.1 - r * a₁, p.2 - r * a₂),
        ⟨((p.1 - r * a₁) / r, (p.2 - r * a₂) / r),
          ⟨⟨(le_div_iff₀ hr).mpr (by linarith), (div_le_iff₀ hr).mpr (by linarith)⟩,
           ⟨(le_div_iff₀ hr).mpr (by linarith), (div_le_iff₀ hr).mpr (by linarith)⟩,
           by simpa [mul_div_cancel₀ _ hr.ne'] using hPp⟩,
          Prod.ext (mul_div_cancel₀ _ hr.ne') (mul_div_cancel₀ _ hr.ne')⟩,
        Prod.ext (by simp) (by simp)⟩
    · rintro ⟨_, ⟨⟨q₁, q₂⟩, ⟨⟨hq1_lo, hq1_hi⟩, ⟨hq2_lo, hq2_hi⟩, hPq⟩, rfl⟩, rfl⟩
      refine ⟨⟨by simp; nlinarith, by simp; nlinarith⟩,
        ⟨by simp; nlinarith, by simp; nlinarith⟩, ?_⟩
      simpa [S, Prod.smul_mk, smul_eq_mul, add_sub_cancel_left] using hPq
  rw [Measure.real_def, Measure.real_def, hT_eq]
  have htrans :
      (volume.prod volume) ((fun z : ℝ × ℝ ↦ (r * a₁, r * a₂) + z) '' (r • S)) =
        (volume.prod volume) (r • S) := by
    have hpre : (fun z : ℝ × ℝ ↦ (r * a₁, r * a₂) + z) '' (r • S) =
        (fun z : ℝ × ℝ ↦ (-r * a₁, -r * a₂) + z) ⁻¹' (r • S) := by
      ext z
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩
        convert hw using 1
        exact Prod.ext (by simp) (by simp)
      · intro hz
        refine ⟨(-r * a₁, -r * a₂) + z, hz, Prod.ext (by simp) (by simp)⟩
    rw [hpre]
    exact (measurePreserving_add_left (volume.prod volume) (-r * a₁, -r * a₂)).measure_preimage_emb
      (Homeomorph.addLeft (-r * a₁, -r * a₂)).measurableEmbedding (r • S)
  rw [htrans, Measure.addHaar_smul (volume.prod volume) r S, finrank_prod,
    Module.finrank_self, abs_of_nonneg (pow_nonneg hr.le _), show (1 : ℕ) + 1 = 2 by decide,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r)]

/-- Exact two-dimensional arclength measure of the favorable boundary pairs on sides
`k₁, k₂` of a triangle `t` (Section 3, `\eqref{eq:sameside}` and `\eqref{eq:adjacent}`). -/
theorem sidePair_measure_eq (t : Affine.Triangle ℝ E) (k₁ k₂ : Fin 3) :
    (volume.prod volume).real
      {u : ℝ × ℝ | u.1 ∈ Icc 0 (t.toPolygon.edgeLength k₁) ∧
        u.2 ∈ Icc 0 (t.toPolygon.edgeLength k₂) ∧
        ⟪edgeArcParam t.toPolygon k₁ u.1 - t.incenter,
          edgeArcParam t.toPolygon k₂ u.2 - t.incenter⟫ ≤ 0} =
    t.inradius ^ 2 *
      let x := Real.cot (angleA t / 2)
      let y := Real.cot (angleB t / 2)
      let z := Real.cot (angleC t / 2)
      let q := x * y + y * z + z * x
      match k₁, k₂ with
      | 0, 0 => 2 * (x * y - 1 - Real.log (x * y))
      | 1, 1 => 2 * (y * z - 1 - Real.log (y * z))
      | 2, 2 => 2 * (z * x - 1 - Real.log (z * x))
      | 0, 1 | 1, 0 => q - 1 + 2 * Real.log y - 2 * gamma (Real.cos (angleB t))
      | 1, 2 | 2, 1 => q - 1 + 2 * Real.log z - 2 * gamma (Real.cos (angleC t))
      | 2, 0 | 0, 2 => q - 1 + 2 * Real.log x - 2 * gamma (Real.cos (angleA t)) := by
  suffices hraw :
      (volume.prod volume).real
        {u : ℝ × ℝ | u.1 ∈ Icc 0 (t.toPolygon.edgeLength k₁) ∧
          u.2 ∈ Icc 0 (t.toPolygon.edgeLength k₂) ∧
          ⟪edgeArcParam t.toPolygon k₁ u.1 - t.incenter,
            edgeArcParam t.toPolygon k₂ u.2 - t.incenter⟫ ≤ 0} =
      t.inradius ^ 2 *
        if k₁ = k₂ then
          2 * (cotStart t k₁ * cotEnd t k₁ - 1 - Real.log (cotStart t k₁ * cotEnd t k₁))
        else if k₂ = finRotate 3 k₁ then
          (Real.cot (angleA t / 2) * Real.cot (angleB t / 2) +
            Real.cot (angleB t / 2) * Real.cot (angleC t / 2) +
            Real.cot (angleC t / 2) * Real.cot (angleA t / 2)) - 1 +
            2 * Real.log (cotEnd t k₁) - 2 * gamma (Real.cos (angleVertex t k₂))
        else
          (Real.cot (angleA t / 2) * Real.cot (angleB t / 2) +
            Real.cot (angleB t / 2) * Real.cot (angleC t / 2) +
            Real.cot (angleC t / 2) * Real.cot (angleA t / 2)) - 1 +
            2 * Real.log (cotEnd t k₂) - 2 * gamma (Real.cos (angleVertex t k₁)) by
    rw [hraw]
    fin_cases k₁ <;> fin_cases k₂ <;>
      simp [cotStart, cotEnd, angleVertex, show finRotate 3 0 = 1 by decide,
        show finRotate 3 1 = 2 by decide, show finRotate 3 2 = 0 by decide]
  have hr_pos : 0 < t.inradius := t.inradius_pos
  have hinner_scale : ∀ u : ℝ × ℝ,
      ⟪edgeArcParam t.toPolygon k₁ u.1 - t.incenter,
        edgeArcParam t.toPolygon k₂ u.2 - t.incenter⟫ ≤ 0 ↔
      ⟪sideNormal t k₁ + ((u.1 - t.inradius * cotStart t k₁) / t.inradius) • sideTangent t k₁,
        sideNormal t k₂ +
          ((u.2 - t.inradius * cotStart t k₂) / t.inradius) • sideTangent t k₂⟫ ≤ 0 := by
    intro u
    rw [edgeArcParam_sub_incenter, edgeArcParam_sub_incenter, inner_smul_left, inner_smul_right,
      conj_trivial]
    exact ⟨fun h ↦ nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right h hr_pos) hr_pos,
      fun h ↦ mul_nonpos_of_nonneg_of_nonpos hr_pos.le
        (mul_nonpos_of_nonneg_of_nonpos hr_pos.le h)⟩
  have hset_eq :
      {u : ℝ × ℝ | u.1 ∈ Icc 0 (t.toPolygon.edgeLength k₁) ∧
        u.2 ∈ Icc 0 (t.toPolygon.edgeLength k₂) ∧
        ⟪edgeArcParam t.toPolygon k₁ u.1 - t.incenter,
          edgeArcParam t.toPolygon k₂ u.2 - t.incenter⟫ ≤ 0} =
      {u : ℝ × ℝ | u.1 ∈ Icc 0 (t.inradius * (cotStart t k₁ + cotEnd t k₁)) ∧
        u.2 ∈ Icc 0 (t.inradius * (cotStart t k₂ + cotEnd t k₂)) ∧
        ⟪sideNormal t k₁ + ((u.1 - t.inradius * cotStart t k₁) / t.inradius) • sideTangent t k₁,
          sideNormal t k₂ + ((u.2 - t.inradius * cotStart t k₂) / t.inradius) •
            sideTangent t k₂⟫ ≤ 0} := by
    ext u
    simp only [mem_ofPred_eq, edgeLength_eq_inradius_mul_cot_sum, hinner_scale]
  rw [hset_eq]
  let P : ℝ × ℝ → Prop := fun w ↦
    ⟪sideNormal t k₁ + (w.1 / t.inradius) • sideTangent t k₁,
      sideNormal t k₂ + (w.2 / t.inradius) • sideTangent t k₂⟫ ≤ 0
  rw [volume_real_prod_affine_rescale hr_pos P]
  have hP_simp : ∀ q : ℝ × ℝ, P (t.inradius * q.1, t.inradius * q.2) ↔
      ⟪sideNormal t k₁ + q.1 • sideTangent t k₁,
        sideNormal t k₂ + q.2 • sideTangent t k₂⟫ ≤ 0 := by
    intro q; dsimp [P]; rw [mul_div_cancel_left₀ _ hr_pos.ne', mul_div_cancel_left₀ _ hr_pos.ne']
  simp_rw [hP_simp]
  congr 1
  split_ifs with h12 hrot
  · subst h12
    obtain ⟨hn, hτ, ho⟩ := sideNormal_frame_properties t k₁
    have hdot : ∀ q : ℝ × ℝ,
        ⟪sideNormal t k₁ + q.1 • sideTangent t k₁, sideNormal t k₁ + q.2 • sideTangent t k₁⟫ =
          1 + q.1 * q.2 := by
      intro q
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_self_eq_norm_sq, hn, one_pow, hτ]
      rw [real_inner_comm (sideNormal t k₁) (sideTangent t k₁), ho]
      ring
    simp_rw [hdot]
    have hc1 : 0 < cotStart t k₁ := by
      fin_cases k₁ <;> [exact cot_half_angleA_pos t; exact cot_half_angleB_pos t;
        exact cot_half_angleC_pos t]
    have hc2 : 0 < cotEnd t k₁ := by
      fin_cases k₁ <;> [exact cot_half_angleB_pos t; exact cot_half_angleC_pos t;
        exact cot_half_angleA_pos t]
    have hc12 : 1 < cotStart t k₁ * cotEnd t k₁ := by
      have hx := cot_half_angleA_pos t
      have hy := cot_half_angleB_pos t
      have hz := cot_half_angleC_pos t
      have hp := prod_cot_half_eq_sum_cot_half t
      fin_cases k₁
      · have hmul : 0 < Real.cot (angleC t / 2) *
            (Real.cot (angleA t / 2) * Real.cot (angleB t / 2) - 1) := by linarith
        have hsub := pos_of_mul_pos_right hmul hz.le
        simpa [cotStart, cotEnd, angleVertex, show finRotate 3 0 = 1 by decide] using
          show 1 < Real.cot (angleA t / 2) * Real.cot (angleB t / 2) by linarith
      · simpa [cotStart, cotEnd, angleVertex, show finRotate 3 1 = 2 by decide] using
          one_lt_cot_half_angleB_mul_cot_half_angleC t
      · have hmul : 0 < Real.cot (angleB t / 2) *
            (Real.cot (angleC t / 2) * Real.cot (angleA t / 2) - 1) := by linarith
        have hsub := pos_of_mul_pos_right hmul hy.le
        simpa [cotStart, cotEnd, angleVertex, show finRotate 3 2 = 0 by decide] using
          show 1 < Real.cot (angleC t / 2) * Real.cot (angleA t / 2) by linarith
    rw [volume_real_sameSide_favorable hc1 hc2 hc12]
  · subst hrot
    obtain ⟨_, hcos_τ, hn2_τ1, hn1_τ2, hn1_n2⟩ := adjacent_frame_relations t k₁
    set k₂ := finRotate 3 k₁
    set θ := angleVertex t k₂
    set z := cotEnd t k₁
    have hdot : ∀ q : ℝ × ℝ,
        ⟪sideNormal t k₁ + q.1 • sideTangent t k₁, sideNormal t k₂ + q.2 • sideTangent t k₂⟫ =
          -Real.cos θ + Real.sin θ * (q.1 + -q.2) + Real.cos θ * q.1 * (-q.2) := by
      intro q
      have hrew : sideNormal t k₂ + q.2 • sideTangent t k₂ =
          sideNormal t k₂ + (-q.2) • (-sideTangent t k₂) := by rw [smul_neg, neg_smul, neg_neg]
      rw [hrew]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
        hn1_n2, hn1_τ2, hcos_τ]
      rw [real_inner_comm (sideNormal t _) (sideTangent t _), hn2_τ1]
      ring
    simp_rw [hdot]
    let flip : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, -q.2)
    have hflip_mp : MeasurePreserving flip (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
    have hflip_pre :
        {q : ℝ × ℝ | q.1 ∈ Icc (-cotStart t k₁) (cotEnd t k₁) ∧
          q.2 ∈ Icc (-cotStart t k₂) (cotEnd t k₂) ∧
          -Real.cos θ + Real.sin θ * (q.1 + -q.2) + Real.cos θ * q.1 * (-q.2) ≤ 0} =
        flip ⁻¹' {w : ℝ × ℝ | w.1 ∈ Icc (-cotStart t k₁) z ∧
          w.2 ∈ Icc (-cotEnd t k₂) (cotStart t k₂) ∧
          -Real.cos θ + Real.sin θ * (w.1 + w.2) + Real.cos θ * w.1 * w.2 ≤ 0} := by
      ext q
      simp only [flip, mem_preimage, mem_ofPred_eq, mem_Icc, z]
      constructor
      · rintro ⟨hq1, ⟨hq2_lo, hq2_hi⟩, hd⟩
        exact ⟨hq1, ⟨by linarith, by linarith⟩, hd⟩
      · rintro ⟨hq1, ⟨hw2_lo, hw2_hi⟩, hd⟩
        exact ⟨hq1, ⟨by linarith, by linarith⟩, hd⟩
    rw [Measure.real_def, hflip_pre, hflip_mp.measure_preimage_emb
      (Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.neg ℝ)).measurableEmbedding,
      ← Measure.real_def]
    dsimp [k₂, θ, z]
    rcases k₁ with ⟨_ | _ | _ | k, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin 3) = 0 := rfl
      rw [hk0]
      have hsum_ang : angleA t + angleC t + angleB t = Real.pi := by
        linarith [angleA_add_angleB_add_angleC t]
      have hres := volume_real_adjacentSide_favorable (angleA_pos t) (angleC_pos t) (angleB_pos t)
        hsum_ang
      simp only [cotStart, cotEnd, angleVertex, show finRotate 3 0 = 1 by decide,
        show finRotate 3 1 = 2 by decide]
      have hswap_eq :
          {w : ℝ × ℝ | w.1 ∈ Icc (-Real.cot (angleA t / 2)) (Real.cot (angleB t / 2)) ∧
            w.2 ∈ Icc (-Real.cot (angleC t / 2)) (Real.cot (angleB t / 2)) ∧
            -Real.cos (angleB t) + Real.sin (angleB t) * (w.1 + w.2) +
              Real.cos (angleB t) * w.1 * w.2 ≤ 0} =
          Prod.swap ⁻¹'
            {p : ℝ × ℝ | p.1 ∈ Icc (-Real.cot (angleC t / 2)) (Real.cot (angleB t / 2)) ∧
              p.2 ∈ Icc (-Real.cot (angleA t / 2)) (Real.cot (angleB t / 2)) ∧
              -Real.cos (angleB t) + Real.sin (angleB t) * (p.1 + p.2) +
                Real.cos (angleB t) * p.1 * p.2 ≤ 0} := by
        ext w
        simp only [mem_preimage, Prod.fst_swap, Prod.snd_swap, mem_ofPred_eq, mem_Icc]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by linarith⟩
        · rintro ⟨h2, h1, h3⟩; exact ⟨h1, h2, by linarith⟩
      rw [Measure.real_def, hswap_eq,
        Measure.measurePreserving_swap.measure_preimage_emb
          (Homeomorph.prodComm ℝ ℝ).measurableEmbedding, ← Measure.real_def, hres]
      ring
    · have hk1 : (⟨1, hk⟩ : Fin 3) = 1 := rfl
      rw [hk1]
      have hsum_ang : angleB t + angleA t + angleC t = Real.pi := by
        linarith [angleA_add_angleB_add_angleC t]
      have hres := volume_real_adjacentSide_favorable (angleB_pos t) (angleA_pos t) (angleC_pos t)
        hsum_ang
      simp only [cotStart, cotEnd, angleVertex, show finRotate 3 1 = 2 by decide,
        show finRotate 3 2 = 0 by decide]
      have hswap_eq :
          {w : ℝ × ℝ | w.1 ∈ Icc (-Real.cot (angleB t / 2)) (Real.cot (angleC t / 2)) ∧
            w.2 ∈ Icc (-Real.cot (angleA t / 2)) (Real.cot (angleC t / 2)) ∧
            -Real.cos (angleC t) + Real.sin (angleC t) * (w.1 + w.2) +
              Real.cos (angleC t) * w.1 * w.2 ≤ 0} =
          Prod.swap ⁻¹'
            {p : ℝ × ℝ | p.1 ∈ Icc (-Real.cot (angleA t / 2)) (Real.cot (angleC t / 2)) ∧
              p.2 ∈ Icc (-Real.cot (angleB t / 2)) (Real.cot (angleC t / 2)) ∧
              -Real.cos (angleC t) + Real.sin (angleC t) * (p.1 + p.2) +
                Real.cos (angleC t) * p.1 * p.2 ≤ 0} := by
        ext w
        simp only [mem_preimage, Prod.fst_swap, Prod.snd_swap, mem_ofPred_eq, mem_Icc]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by linarith⟩
        · rintro ⟨h2, h1, h3⟩; exact ⟨h1, h2, by linarith⟩
      rw [Measure.real_def, hswap_eq,
        Measure.measurePreserving_swap.measure_preimage_emb
          (Homeomorph.prodComm ℝ ℝ).measurableEmbedding, ← Measure.real_def, hres]
      ring
    · have hk2 : (⟨2, hk⟩ : Fin 3) = 2 := rfl
      rw [hk2]
      have hsum_ang : angleC t + angleB t + angleA t = Real.pi := by
        linarith [angleA_add_angleB_add_angleC t]
      have hres := volume_real_adjacentSide_favorable (angleC_pos t) (angleB_pos t) (angleA_pos t)
        hsum_ang
      simp only [cotStart, cotEnd, angleVertex, show finRotate 3 2 = 0 by decide,
        show finRotate 3 0 = 1 by decide]
      have hswap_eq :
          {w : ℝ × ℝ | w.1 ∈ Icc (-Real.cot (angleC t / 2)) (Real.cot (angleA t / 2)) ∧
            w.2 ∈ Icc (-Real.cot (angleB t / 2)) (Real.cot (angleA t / 2)) ∧
            -Real.cos (angleA t) + Real.sin (angleA t) * (w.1 + w.2) +
              Real.cos (angleA t) * w.1 * w.2 ≤ 0} =
          Prod.swap ⁻¹'
            {p : ℝ × ℝ | p.1 ∈ Icc (-Real.cot (angleB t / 2)) (Real.cot (angleA t / 2)) ∧
              p.2 ∈ Icc (-Real.cot (angleC t / 2)) (Real.cot (angleA t / 2)) ∧
              -Real.cos (angleA t) + Real.sin (angleA t) * (p.1 + p.2) +
                Real.cos (angleA t) * p.1 * p.2 ≤ 0} := by
        ext w
        simp only [mem_preimage, Prod.fst_swap, Prod.snd_swap, mem_ofPred_eq, mem_Icc]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by linarith⟩
        · rintro ⟨h2, h1, h3⟩; exact ⟨h1, h2, by linarith⟩
      rw [Measure.real_def, hswap_eq,
        Measure.measurePreserving_swap.measure_preimage_emb
          (Homeomorph.prodComm ℝ ℝ).measurableEmbedding, ← Measure.real_def, hres]
      ring
    · omega
  · have hk1_eq : k₁ = finRotate 3 k₂ := by
      clear *- h12 hrot; revert k₁ k₂ h12 hrot; decide
    subst hk1_eq
    obtain ⟨_, hcos_τ, hn2_τ1, hn1_τ2, hn1_n2⟩ := adjacent_frame_relations t k₂
    set k₁ := finRotate 3 k₂
    set θ := angleVertex t k₁
    set z := cotEnd t k₂
    have hdot : ∀ q : ℝ × ℝ,
        ⟪sideNormal t k₁ + q.1 • sideTangent t k₁, sideNormal t k₂ + q.2 • sideTangent t k₂⟫ =
          -Real.cos θ + Real.sin θ * (q.2 + -q.1) + Real.cos θ * q.2 * (-q.1) := by
      intro q
      rw [real_inner_comm]
      have hrew : sideNormal t k₁ + q.1 • sideTangent t k₁ =
          sideNormal t k₁ + (-q.1) • (-sideTangent t k₁) := by rw [smul_neg, neg_smul, neg_neg]
      rw [hrew]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
        hn1_n2, hn1_τ2, hcos_τ]
      rw [real_inner_comm (sideNormal t _) (sideTangent t _), hn2_τ1]
      ring
    simp_rw [hdot]
    let swapFlip : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.2, -q.1)
    have hsf_mp : MeasurePreserving swapFlip (volume.prod volume) (volume.prod volume) :=
      Measure.measurePreserving_swap.comp
        ((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume))
    have hsf_pre :
        {q : ℝ × ℝ | q.1 ∈ Icc (-cotStart t k₁) (cotEnd t k₁) ∧
          q.2 ∈ Icc (-cotStart t k₂) (cotEnd t k₂) ∧
          -Real.cos θ + Real.sin θ * (q.2 + -q.1) + Real.cos θ * q.2 * (-q.1) ≤ 0} =
        swapFlip ⁻¹' {w : ℝ × ℝ | w.1 ∈ Icc (-cotStart t k₂) z ∧
          w.2 ∈ Icc (-cotEnd t k₁) (cotStart t k₁) ∧
          -Real.cos θ + Real.sin θ * (w.1 + w.2) + Real.cos θ * w.1 * w.2 ≤ 0} := by
      ext q
      simp only [swapFlip, mem_preimage, mem_ofPred_eq, mem_Icc, z]
      constructor
      · rintro ⟨⟨hq1_lo, hq1_hi⟩, hq2, hd⟩
        exact ⟨hq2, ⟨by linarith, by linarith⟩, hd⟩
      · rintro ⟨hq2, ⟨hw2_lo, hw2_hi⟩, hd⟩
        exact ⟨⟨by linarith, by linarith⟩, hq2, hd⟩
    have hsf_emb : MeasurableEmbedding swapFlip := by
      have he : swapFlip =
          (Homeomorph.prodComm ℝ ℝ).toMeasurableEquiv ∘
            (Homeomorph.prodCongr (Homeomorph.neg ℝ) (Homeomorph.refl ℝ)).toMeasurableEquiv := rfl
      rw [he]
      exact (Homeomorph.prodComm ℝ ℝ).measurableEmbedding.comp
        (Homeomorph.prodCongr (Homeomorph.neg ℝ) (Homeomorph.refl ℝ)).measurableEmbedding
    rw [Measure.real_def, hsf_pre, hsf_mp.measure_preimage_emb hsf_emb, ← Measure.real_def]
    dsimp [k₁, θ, z]
    rcases k₂ with ⟨_ | _ | _ | k, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin 3) = 0 := rfl
      rw [hk0]
      have hsum_ang : angleA t + angleC t + angleB t = Real.pi := by
        linarith [angleA_add_angleB_add_angleC t]
      have hres := volume_real_adjacentSide_favorable (angleA_pos t) (angleC_pos t) (angleB_pos t)
        hsum_ang
      simp only [cotStart, cotEnd, angleVertex, show finRotate 3 0 = 1 by decide,
        show finRotate 3 1 = 2 by decide]
      have hswap_eq :
          {w : ℝ × ℝ | w.1 ∈ Icc (-Real.cot (angleA t / 2)) (Real.cot (angleB t / 2)) ∧
            w.2 ∈ Icc (-Real.cot (angleC t / 2)) (Real.cot (angleB t / 2)) ∧
            -Real.cos (angleB t) + Real.sin (angleB t) * (w.1 + w.2) +
              Real.cos (angleB t) * w.1 * w.2 ≤ 0} =
          Prod.swap ⁻¹'
            {p : ℝ × ℝ | p.1 ∈ Icc (-Real.cot (angleC t / 2)) (Real.cot (angleB t / 2)) ∧
              p.2 ∈ Icc (-Real.cot (angleA t / 2)) (Real.cot (angleB t / 2)) ∧
              -Real.cos (angleB t) + Real.sin (angleB t) * (p.1 + p.2) +
                Real.cos (angleB t) * p.1 * p.2 ≤ 0} := by
        ext w
        simp only [mem_preimage, Prod.fst_swap, Prod.snd_swap, mem_ofPred_eq, mem_Icc]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by linarith⟩
        · rintro ⟨h2, h1, h3⟩; exact ⟨h1, h2, by linarith⟩
      rw [Measure.real_def, hswap_eq,
        Measure.measurePreserving_swap.measure_preimage_emb
          (Homeomorph.prodComm ℝ ℝ).measurableEmbedding, ← Measure.real_def, hres]
      ring
    · have hk1 : (⟨1, hk⟩ : Fin 3) = 1 := rfl
      rw [hk1]
      have hsum_ang : angleB t + angleA t + angleC t = Real.pi := by
        linarith [angleA_add_angleB_add_angleC t]
      have hres := volume_real_adjacentSide_favorable (angleB_pos t) (angleA_pos t) (angleC_pos t)
        hsum_ang
      simp only [cotStart, cotEnd, angleVertex, show finRotate 3 1 = 2 by decide,
        show finRotate 3 2 = 0 by decide]
      have hswap_eq :
          {w : ℝ × ℝ | w.1 ∈ Icc (-Real.cot (angleB t / 2)) (Real.cot (angleC t / 2)) ∧
            w.2 ∈ Icc (-Real.cot (angleA t / 2)) (Real.cot (angleC t / 2)) ∧
            -Real.cos (angleC t) + Real.sin (angleC t) * (w.1 + w.2) +
              Real.cos (angleC t) * w.1 * w.2 ≤ 0} =
          Prod.swap ⁻¹'
            {p : ℝ × ℝ | p.1 ∈ Icc (-Real.cot (angleA t / 2)) (Real.cot (angleC t / 2)) ∧
              p.2 ∈ Icc (-Real.cot (angleB t / 2)) (Real.cot (angleC t / 2)) ∧
              -Real.cos (angleC t) + Real.sin (angleC t) * (p.1 + p.2) +
                Real.cos (angleC t) * p.1 * p.2 ≤ 0} := by
        ext w
        simp only [mem_preimage, Prod.fst_swap, Prod.snd_swap, mem_ofPred_eq, mem_Icc]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by linarith⟩
        · rintro ⟨h2, h1, h3⟩; exact ⟨h1, h2, by linarith⟩
      rw [Measure.real_def, hswap_eq,
        Measure.measurePreserving_swap.measure_preimage_emb
          (Homeomorph.prodComm ℝ ℝ).measurableEmbedding, ← Measure.real_def, hres]
      ring
    · have hk2 : (⟨2, hk⟩ : Fin 3) = 2 := rfl
      rw [hk2]
      have hsum_ang : angleB t + angleC t + angleA t = Real.pi := by
        linarith [angleA_add_angleB_add_angleC t]
      have hres := volume_real_adjacentSide_favorable (angleB_pos t) (angleC_pos t) (angleA_pos t)
        hsum_ang
      rw [show angleVertex t ((finRotate 3) 2) = angleA t by
        simp [angleVertex, show finRotate 3 2 = 0 by decide]]
      convert hres using 2
      · ext w
        simp [cotStart, cotEnd, angleVertex, show finRotate 3 2 = 0 by decide,
          show finRotate 3 0 = 1 by decide]
      · simp [cotStart, cotEnd, angleVertex, show finRotate 3 2 = 0 by decide]
        ring
    · omega
end ExactFormula

end Papers.arxiv_2608_27491
