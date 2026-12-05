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

public import PaperLib.Geometry.Polygon.SignedArea
public import Papers.arxiv_2608_27491.BoundaryIntegrals
public import Papers.arxiv_2608_27491.IncenterCharacterization
public import Papers.arxiv_2608_27491.SidePairIntegrals
public import Papers.arxiv_2608_27491.TriangleTrigonometry

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Exact Spherical Depth of a Triangle's Incenter

Formalization of Sections 1 and 3 (`\eqref{eq:thales}`, Theorem 3.1 `\label{thm:formula}`,
half-angle cotangent Remark, and equilateral specialization `\eqref{eq:eqvalue}`) of Stanley
Rabinowitz, *The Probability That the Incenter of a Triangle Lies in a Random Diameter Disk*
(`arXiv:2608.27491v1`), proved under standard Lean axioms:

* **Thales' theorem (`\eqref{eq:thales}`)**: `mem_closedBall_midpoint_iff_inner_nonpos`,
  `mem_ball_midpoint_iff_inner_neg`, and `inner_sub_nonpos_iff_inner_dir_nonpos`.
* **Spherical depth definition and open/closed equivalence**: `sphericalDepth`,
  `sphericalDepth_def`, `sphericalDepth_eq_measure_inner_nonpos`, and
  `sphericalDepth_eq_measure_ball`.
* **Exact spherical depth formula (Theorem 3.1, `\label{thm:formula}`, `\eqref{eq:mainformula}`)**:
  `sphericalDepth_eq`, together with the half-angle cotangent representation
  `sphericalDepth_eq_halfAngleGamma` and the equilateral specialization
  `sphericalDepth_eq_of_isEquilateral` (`1 / 3 + Real.log 3 / 6`, `\eqref{eq:eqvalue}`).
-/

@[expose] public section

open Affine EuclideanGeometry Module Set MeasureTheory
open scoped RealInnerProductSpace ENNReal Real Pointwise

namespace Papers.arxiv_2608_27491

/-! ### Section 1: Thales' Theorem and Spherical Depth Definition -/

section ThalesAndDefinition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Thales' theorem (`\eqref{eq:thales}`, closed disk)**: a point `I` lies in the closed disk
with diameter `PQ` if and only if `⟪P - I, Q - I⟫ ≤ 0`. -/
theorem mem_closedBall_midpoint_iff_inner_nonpos (I P Q : E) :
    I ∈ Metric.closedBall (midpoint ℝ P Q) (dist P Q / 2) ↔ ⟪P - I, Q - I⟫ ≤ 0 := by
  rw [Metric.mem_closedBall, dist_eq_norm, dist_eq_norm]
  have hnonneg1 : 0 ≤ ‖I - midpoint ℝ P Q‖ := norm_nonneg _
  have hnonneg2 : 0 ≤ ‖P - Q‖ / 2 := by positivity
  have hsq_iff : ‖I - midpoint ℝ P Q‖ ≤ ‖P - Q‖ / 2 ↔
      ‖I - midpoint ℝ P Q‖ ^ 2 ≤ (‖P - Q‖ / 2) ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ hnonneg1 h 2,
      fun h ↦ (sq_le_sq₀ hnonneg1 hnonneg2).mp h⟩
  rw [hsq_iff]
  have hmid : I - midpoint ℝ P Q = (-1 / 2 : ℝ) • ((P - I) + (Q - I)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hdiff : P - Q = (P - I) - (Q - I) := (sub_sub_sub_cancel_right P Q I).symm
  rw [hmid, hdiff, norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), mul_pow,
    div_pow, norm_add_sq_real (P - I) (Q - I), norm_sub_sq_real (P - I) (Q - I)]
  constructor <;> intro h <;> linarith

/-- **Thales' theorem (`\eqref{eq:thales}`, open disk)**: a point `I` lies in the open disk
with diameter `PQ` if and only if `⟪P - I, Q - I⟫ < 0`. -/
theorem mem_ball_midpoint_iff_inner_neg (I P Q : E) :
    I ∈ Metric.ball (midpoint ℝ P Q) (dist P Q / 2) ↔ ⟪P - I, Q - I⟫ < 0 := by
  rw [Metric.mem_ball, dist_eq_norm, dist_eq_norm]
  have hnonneg1 : 0 ≤ ‖I - midpoint ℝ P Q‖ := norm_nonneg _
  have hnonneg2 : 0 ≤ ‖P - Q‖ / 2 := by positivity
  have hsq_iff : ‖I - midpoint ℝ P Q‖ < ‖P - Q‖ / 2 ↔
      ‖I - midpoint ℝ P Q‖ ^ 2 < (‖P - Q‖ / 2) ^ 2 :=
    ⟨fun h ↦ pow_lt_pow_left₀ h hnonneg1 (by decide),
      fun h ↦ (sq_lt_sq₀ hnonneg1 hnonneg2).mp h⟩
  rw [hsq_iff]
  have hmid : I - midpoint ℝ P Q = (-1 / 2 : ℝ) • ((P - I) + (Q - I)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hdiff : P - Q = (P - I) - (Q - I) := (sub_sub_sub_cancel_right P Q I).symm
  rw [hmid, hdiff, norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), mul_pow,
    div_pow, norm_add_sq_real (P - I) (Q - I), norm_sub_sq_real (P - I) (Q - I)]
  constructor <;> intro h <;> linarith

/-- For `P ≠ I` and `Q ≠ I`, `⟪P - I, Q - I⟫ ≤ 0` depends only on the unit directions
`dir I P` and `dir I Q`. -/
theorem inner_sub_nonpos_iff_inner_dir_nonpos {I P Q : E} (hP : P ≠ I) (hQ : Q ≠ I) :
    ⟪P - I, Q - I⟫ ≤ 0 ↔ ⟪dir I P, dir I Q⟫ ≤ 0 := by
  have hnP : 0 < ‖P - I‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hP)
  have hnQ : 0 < ‖Q - I‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hQ)
  rw [dir_def, dir_def, inner_smul_left, inner_smul_right, conj_trivial]
  exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnP.le)
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnQ.le) h),
    fun h ↦ nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right h (inv_pos.mpr hnP))
      (inv_pos.mpr hnQ)⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Spherical depth `\mathcal{D}(ABC) = \Pr\{I \in \mathrm{disk}(PQ)\}` of the incenter
`t.incenter` with respect to the uniform area measure on `t.toPolygon.hull ℝ`
(Sections 1 and 3, `\eqref{eq:thales}`). -/
noncomputable def sphericalDepth (t : Affine.Triangle ℝ E) : ℝ :=
  (MeasureTheory.Measure.prod (uniformAreaMeasure t.toPolygon)
    (uniformAreaMeasure t.toPolygon)).real
    {p : E × E | t.incenter ∈ Metric.closedBall (midpoint ℝ p.1 p.2) (dist p.1 p.2 / 2)}

/-- Definitional unfolding of `sphericalDepth`. -/
theorem sphericalDepth_def (t : Affine.Triangle ℝ E) :
    sphericalDepth t =
      (MeasureTheory.Measure.prod (uniformAreaMeasure t.toPolygon)
        (uniformAreaMeasure t.toPolygon)).real
        {p : E × E | t.incenter ∈ Metric.closedBall (midpoint ℝ p.1 p.2) (dist p.1 p.2 / 2)} :=
  rfl

/-- Equivalent inner-product formulation of `sphericalDepth`:
`\mathcal{D}(ABC) = \Pr\{(P - I) \cdot (Q - I) \le 0\}`. -/
theorem sphericalDepth_eq_measure_inner_nonpos (t : Affine.Triangle ℝ E) :
    sphericalDepth t =
      (MeasureTheory.Measure.prod (uniformAreaMeasure t.toPolygon)
        (uniformAreaMeasure t.toPolygon)).real
        {p : E × E | ⟪p.1 - t.incenter, p.2 - t.incenter⟫ ≤ 0} := by
  rw [sphericalDepth_def]
  congr 2
  ext p
  exact mem_closedBall_midpoint_iff_inner_nonpos t.incenter p.1 p.2

end ThalesAndDefinition

/-! ### Section 2: Orientation, Incenter Interiority, and Boundary Transfer -/

section BoundaryReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_pos_orientation (t : Affine.Triangle ℝ E) :
    ∃ o : Orientation ℝ E (Fin 2), 0 < t.toPolygon.signedArea o := by
  let b : OrthonormalBasis (Fin 2) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr (Fact.out : Module.finrank ℝ E = 2))
  let o₀ : Orientation ℝ E (Fin 2) := b.toBasis.orientation
  rcases lt_or_gt_of_ne (t.signedArea_toPolygon_ne_zero o₀) with hlt | hgt
  · exact ⟨-o₀, by simp [hlt]⟩
  · exact ⟨o₀, hgt⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma incenter_mem_interior_closedInterior {o : Orientation ℝ E (Fin 2)}
    (t : Affine.Triangle ℝ E) (ht : 0 < t.toPolygon.signedArea o) :
    t.incenter ∈ interior t.closedInterior := by
  have hconv : t.toPolygon.IsStrictlyPosConvex o :=
    (t.toPolygon_isStrictlyPosConvex_iff o).mpr ht
  rw [← t.toPolygon_hull_eq_closedInterior, hconv.interior_hull_eq_iInter_openEdgeHalfPlane,
    mem_iInter]
  intro i
  refine Polygon.mem_openEdgeHalfPlane_iff.mpr ?_
  have hsum : ∑ j : Fin 3, t.excenterWeights ∅ j = 1 :=
    t.excenterExists_empty.sum_excenterWeights_eq_one
  have hcomb : t.incenter = Finset.univ.affineCombination ℝ t.points (t.excenterWeights ∅) := by
    rw [← t.excenter_empty, t.excenter_eq_affineCombination]
  have hvsub : t.incenter -ᵥ t.toPolygon i =
      ∑ j : Fin 3, t.excenterWeights ∅ j • (t.points j -ᵥ t.toPolygon i) := by
    rw [hcomb, Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
      Finset.univ (t.excenterWeights ∅) t.points hsum (t.toPolygon i), vadd_vsub,
      Finset.weightedVSubOfPoint_apply]
  rw [hvsub, map_sum]
  let opp : Fin 3 := finRotate 3 (finRotate 3 i)
  have hopp_ne_i : opp ≠ i := by fin_cases i <;> decide
  have hopp_ne_rot : opp ≠ finRotate 3 i := by fin_cases i <;> decide
  have hopp_pos : 0 < o.areaForm (t.toPolygon.edgeVec i) (t.points opp -ᵥ t.toPolygon i) :=
    Polygon.mem_openEdgeHalfPlane_iff.mp
      (hconv.vertex_mem_openEdgeHalfPlane i opp hopp_ne_i hopp_ne_rot)
  have hterm : ∀ j : Fin 3,
      o.areaForm (t.toPolygon.edgeVec i) (t.excenterWeights ∅ j • (t.points j -ᵥ t.toPolygon i)) =
        if j = opp then
          t.excenterWeights ∅ opp *
            o.areaForm (t.toPolygon.edgeVec i) (t.points opp -ᵥ t.toPolygon i)
        else 0 := by
    intro j
    rw [map_smul, smul_eq_mul]
    by_cases hj : j = opp
    · subst hj; simp
    · simp only [hj, ↓reduceIte]
      have hj_edge : j = i ∨ j = finRotate 3 i := by
        clear hopp_pos hvsub hcomb hsum; revert i j; decide
      rcases hj_edge with rfl | rfl
      · simp [t.toPolygon_vertices]
      · have hv : t.points (finRotate 3 i) -ᵥ t.toPolygon i = t.toPolygon.edgeVec i := by
          simp [Polygon.edgeVec_def, t.toPolygon_vertices]
        rw [hv, o.areaForm_apply_self, mul_zero]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact mul_pos (t.excenterWeights_empty_pos opp) hopp_pos

private lemma sideDist_incenter_eq_inradius {o : Orientation ℝ E (Fin 2)}
    (t : Affine.Triangle ℝ E) (ht : 0 < t.toPolygon.signedArea o) (i : Fin 3) :
    sideDist o t.toPolygon t.incenter i = t.inradius := by
  have hconv : t.toPolygon.IsStrictlyPosConvex o :=
    (t.toPolygon_isStrictlyPosConvex_iff o).mpr ht
  have hI_int : t.incenter ∈ interior (t.toPolygon.hull ℝ) := by
    rw [t.toPolygon_hull_eq_closedInterior]
    exact incenter_mem_interior_closedInterior t ht
  have hperim_pos : 0 < t.toPolygon.perimeter := perimeter_pos_of_isStrictlyPosConvex hconv
  have hsum_d : ∑ j : Fin 3, sideDist o t.toPolygon t.incenter j * t.toPolygon.edgeLength j =
      2 * (t.inradius * t.toPolygon.semiperimeter) := by
    have hvol_eq : (μHE[2] : Measure E) = volume := by
      rw [← (Fact.out : Module.finrank ℝ E = 2),
        InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    have hvol_t : volume.real (t.toPolygon.hull ℝ) = t.volume := by
      rw [← hvol_eq, hconv.euclideanHausdorffMeasure_real_hull_eq_signedArea, ← abs_of_pos ht,
        t.abs_signedArea_toPolygon_eq_volume]
    rw [sum_sideDist_mul_edgeLength hconv t.incenter, hvol_t, volume_eq_inradius_mul_semiperimeter]
  have hall_eq : ∀ j : Fin 3,
      sideDist o t.toPolygon t.incenter j = sideDist o t.toPolygon t.incenter i :=
    fun j ↦ (coneMeasure_eq_normalizedArclengthMeasure_iff hconv hI_int).mp
      ((coneMeasure_eq_normalizedArclengthMeasure_iff_tangential hconv hI_int).mpr ?_) j i
  · simp_rw [hall_eq] at hsum_d
    rw [← Finset.mul_sum, ← Polygon.perimeter_def, Polygon.semiperimeter_def] at hsum_d
    have hmul : sideDist o t.toPolygon t.incenter i * t.toPolygon.perimeter =
        t.inradius * t.toPolygon.perimeter := by linarith
    exact mul_right_cancel₀ hperim_pos.ne' hmul
  · refine ⟨t.inradius, t.inradius_pos, fun k ↦ ?_⟩
    let opp := finRotate 3 (finRotate 3 k)
    have htan := t.isTangentAt_insphere_touchpoint opp
    have hspan_eq : affineSpan ℝ (Set.range (t.faceOpposite opp).points) =
        affineSpan ℝ (t.toPolygon.edgeSet ℝ k) := by
      rw [affineSpan_edgeSet_eq, Affine.Simplex.range_faceOpposite_points]
      fin_cases k
      · simp only [opp, t.toPolygon_vertices]
        refine le_antisymm (affineSpan_le.mpr ?_) (affineSpan_pair_le_of_mem_of_mem
          (subset_affineSpan ℝ _ ⟨0, by simp, rfl⟩)
          (subset_affineSpan ℝ _ ⟨1, by simp, rfl⟩))
        rintro _ ⟨j, hj, rfl⟩; fin_cases j
        · exact left_mem_affineSpan_pair ℝ _ _
        · exact right_mem_affineSpan_pair ℝ _ _
        · simp at hj
      · simp only [opp, t.toPolygon_vertices]
        refine le_antisymm (affineSpan_le.mpr ?_) (affineSpan_pair_le_of_mem_of_mem
          (subset_affineSpan ℝ _ ⟨1, by simp, rfl⟩)
          (subset_affineSpan ℝ _ ⟨2, by simp, rfl⟩))
        rintro _ ⟨j, hj, rfl⟩; fin_cases j
        · simp at hj
        · exact left_mem_affineSpan_pair ℝ _ _
        · exact right_mem_affineSpan_pair ℝ _ _
      · simp only [opp, t.toPolygon_vertices]
        refine le_antisymm (affineSpan_le.mpr ?_) (affineSpan_pair_le_of_mem_of_mem
          (subset_affineSpan ℝ _ ⟨2, by simp, rfl⟩)
          (subset_affineSpan ℝ _ ⟨0, by simp, rfl⟩))
        rintro _ ⟨j, hj, rfl⟩; fin_cases j
        · exact right_mem_affineSpan_pair ℝ _ _
        · simp at hj
        · exact left_mem_affineSpan_pair ℝ _ _
    refine ⟨t.touchpoint ∅ opp, ?_, hspan_eq ▸ htan⟩
    have hsbtw : Sbtw ℝ (t.toPolygon k) (t.touchpoint ∅ opp) (t.toPolygon (finRotate 3 k)) := by
      fin_cases k
      · simpa [opp, show finRotate 3 (finRotate 3 0) = 2 by decide,
          show finRotate 3 0 = 1 by decide, t.toPolygon_vertices] using
          t.sbtw_touchpoint_empty (by decide : (0 : Fin 3) ≠ 2) (by decide) (by decide)
      · simpa [opp, show finRotate 3 (finRotate 3 1) = 0 by decide,
          show finRotate 3 1 = 2 by decide, t.toPolygon_vertices] using
          t.sbtw_touchpoint_empty (by decide : (1 : Fin 3) ≠ 0) (by decide) (by decide)
      · simpa [opp, show finRotate 3 (finRotate 3 2) = 1 by decide,
          show finRotate 3 2 = 0 by decide, t.toPolygon_vertices] using
          t.sbtw_touchpoint_empty (by decide : (2 : Fin 3) ≠ 1) (by decide) (by decide)
    rcases hsbtw.1 with ⟨a, ha, ha_eq⟩
    rw [← ha_eq]
    exact t.toPolygon.edgePath_mem_edgeSet k ⟨ha.1, ha.2⟩

private lemma map_finTwo_pi_eq_prod {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] :
    Measure.map (fun f : Fin 2 → α ↦ (f 0, f 1)) (Measure.pi (fun _ : Fin 2 ↦ μ)) =
      μ.prod μ := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) (hs.prod ht)]
  have hpre : (fun f : Fin 2 → α ↦ (f 0, f 1)) ⁻¹' (s ×ˢ t) =
      Set.univ.pi (fun i : Fin 2 ↦ if i = 0 then s else t) := by
    ext f
    simp only [mem_preimage, mem_prod, mem_pi, mem_univ, forall_true_left, Fin.forall_fin_two]
    rfl
  rw [hpre, Measure.pi_pi]
  simp [Fin.prod_univ_two]

private lemma volume_real_line_eq_zero (a b : E) :
    volume (line[ℝ, a, b] : Set E) = 0 := by
  refine Measure.addHaar_affineSubspace volume line[ℝ, a, b] fun htop ↦ ?_
  have hfin : Module.finrank ℝ E = 2 := Fact.out
  have hdir : Module.finrank ℝ line[ℝ, a, b].direction ≤ 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    by_cases hab : a -ᵥ b = 0
    · rw [hab, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · exact (finrank_span_singleton hab).le
  rw [htop, AffineSubspace.direction_top, finrank_top, hfin] at hdir
  omega

end BoundaryReduction

section BoundaryBallEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Open vs. closed diameter-disk equivalence (Section 3, line 223)**: the boundary circle
has probability zero for two independent uniform interior points, so open and closed containment
give the exact same spherical depth. -/
theorem sphericalDepth_eq_measure_ball [Fact (Module.finrank ℝ E = 2)] (t : Affine.Triangle ℝ E) :
    sphericalDepth t =
      (MeasureTheory.Measure.prod (uniformAreaMeasure t.toPolygon)
        (uniformAreaMeasure t.toPolygon)).real
        {p : E × E | t.incenter ∈ Metric.ball (midpoint ℝ p.1 p.2) (dist p.1 p.2 / 2)} := by
  rw [sphericalDepth_eq_measure_inner_nonpos]
  obtain ⟨o, ht⟩ := exists_pos_orientation t
  have hconv : t.toPolygon.IsStrictlyPosConvex o :=
    (t.toPolygon_isStrictlyPosConvex_iff o).mpr ht
  set μ := uniformAreaMeasure t.toPolygon
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformAreaMeasure hconv
  set S_le : Set (E × E) := {p : E × E | ⟪p.1 - t.incenter, p.2 - t.incenter⟫ ≤ 0}
  set S_lt : Set (E × E) := {p : E × E | ⟪p.1 - t.incenter, p.2 - t.incenter⟫ < 0}
  have hS_lt_eq : S_lt =
      {p : E × E | t.incenter ∈ Metric.ball (midpoint ℝ p.1 p.2) (dist p.1 p.2 / 2)} := by
    ext p; exact (mem_ball_midpoint_iff_inner_neg t.incenter p.1 p.2).symm
  rw [← hS_lt_eq]
  have hsub : S_lt ⊆ S_le := fun _ hp ↦ le_of_lt (show ⟪_ - t.incenter, _ - t.incenter⟫ < 0 from hp)
  have hdiff : S_le \ S_lt = {p : E × E | ⟪p.1 - t.incenter, p.2 - t.incenter⟫ = 0} := by
    ext p; simp only [S_le, S_lt, mem_sdiff, mem_ofPred_eq, not_lt]; exact le_antisymm_iff.symm
  have hdiff_meas : MeasurableSet (S_le \ S_lt) := by
    rw [hdiff]
    exact isClosed_eq
      (continuous_inner.comp ((continuous_fst.sub continuous_const).prodMk
        (continuous_snd.sub continuous_const))) continuous_const |>.measurableSet
  have hdiff_null : (μ.prod μ) (S_le \ S_lt) = 0 := by
    rw [Measure.prod_apply hdiff_meas,
      lintegral_eq_zero_iff' (measurable_measure_prodMk_left (ν := μ) hdiff_meas).aemeasurable,
      hdiff]
    change ∀ᵐ P ∂μ, μ (Prod.mk P ⁻¹' {p : E × E | ⟪p.1 - t.incenter, p.2 - t.incenter⟫ = 0}) = 0
    have hI_null : μ {t.incenter} = 0 := by
      dsimp only [μ]
      rw [uniformAreaMeasure_def, smul_apply, Measure.restrict_apply (measurableSet_singleton _),
        smul_eq_mul]
      have hsing : volume ({t.incenter} : Set E) = 0 :=
        measure_mono_null (singleton_subset_iff.mpr (left_mem_affineSpan_pair ℝ _ _))
          (volume_real_line_eq_zero t.incenter t.incenter)
      rw [measure_mono_null inter_subset_left hsing, mul_zero]
    have hae : ∀ᵐ P ∂μ, P ≠ t.incenter := by
      rw [ae_iff]
      simpa using hI_null
    filter_upwards [hae] with P hPI
    let u := o.rightAngleRotation (P - t.incenter)
    have hv_orth : ⟪P - t.incenter, u⟫ = 0 := by
      have h := o.inner_rightAngleRotation_right (P - t.incenter) (P - t.incenter)
      rwa [o.areaForm_apply_self, neg_zero] at h
    have hu_norm : ‖u‖ = ‖P - t.incenter‖ := o.rightAngleRotation.norm_map _
    have hu_inner : ⟪u, u⟫ = ‖P - t.incenter‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, hu_norm]
    have hv_sub : {Q : E | ⟪P - t.incenter, Q - t.incenter⟫ = 0} ⊆
        (line[ℝ, t.incenter, t.incenter + u] : Set E) := by
      intro Q hQ
      dsimp only [mem_ofPred_eq] at hQ
      have hlin : LinearIndependent ℝ ![P - t.incenter, u] := by
        refine (o.areaForm_ne_zero_iff_linearIndependent).mp ?_
        have h := o.inner_rightAngleRotation_right (P - t.incenter) u
        rw [show o.rightAngleRotation u = -(P - t.incenter) from
          o.rightAngleRotation_rightAngleRotation (P - t.incenter),
          inner_neg_right, real_inner_self_eq_norm_sq] at h
        have hpos : 0 < ‖P - t.incenter‖ ^ 2 :=
          pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hPI)) 2
        linarith
      have hfin : Module.finrank ℝ E = 2 := Fact.out
      let B : Basis (Fin 2) ℝ E := Basis.mk hlin (Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card hlin).trans (by rw [Fintype.card_fin, hfin]))).ge
      let c : ℝ := ⟪Q - t.incenter, u⟫ / ‖P - t.incenter‖ ^ 2
      have hQ_eq : Q - t.incenter = c • u := by
        suffices hw : (Q - t.incenter) - c • u = 0 from sub_eq_zero.mp hw
        set w := (Q - t.incenter) - c • u
        have hw1 : ⟪P - t.incenter, w⟫ = 0 := by
          dsimp [w]; rw [inner_sub_right, inner_smul_right, hQ, hv_orth, mul_zero, sub_zero]
        have hw2 : ⟪u, w⟫ = 0 := by
          dsimp [w]
          rw [inner_sub_right, inner_smul_right, hu_inner, real_inner_comm]
          dsimp [c]
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_pos_iff.mpr (sub_ne_zero.mpr hPI)).ne'),
            sub_self]
        have hw_orth : ∀ v : E, ⟪v, w⟫ = 0 := by
          intro v
          rw [← B.sum_repr v, sum_inner]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [inner_smul_left]
          fin_cases k <;> simp [B, hw1, hw2]
        have hww := hw_orth w
        rw [real_inner_self_eq_norm_sq] at hww
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hww)
      have hline_mem : t.incenter + c • u ∈ line[ℝ, t.incenter, t.incenter + u] := by
        have hlm := AffineMap.lineMap_mem_affineSpan_pair c t.incenter (t.incenter + u)
        have hlm_eq : AffineMap.lineMap t.incenter (t.incenter + u) c = t.incenter + c • u := by
          rw [AffineMap.lineMap_apply_module]
          module
        rwa [hlm_eq] at hlm
      have hQ_is : Q = t.incenter + c • u := eq_add_of_sub_eq' hQ_eq
      rwa [hQ_is]
    have hpre_eq : Prod.mk P ⁻¹' {p : E × E | ⟪p.1 - t.incenter, p.2 - t.incenter⟫ = 0} =
        {Q : E | ⟪P - t.incenter, Q - t.incenter⟫ = 0} := rfl
    dsimp only [μ]
    rw [hpre_eq, uniformAreaMeasure_def, smul_apply,
      Measure.restrict_apply' t.toPolygon.isCompact_hull.isClosed.measurableSet, smul_eq_mul]
    have hvol0 : volume ({Q : E | ⟪P - t.incenter, Q - t.incenter⟫ = 0} ∩
        t.toPolygon.hull ℝ) = 0 :=
      measure_mono_null (inter_subset_left.trans hv_sub) (volume_real_line_eq_zero _ _)
    rw [hvol0, mul_zero]
  have hunion : S_le = S_lt ∪ (S_le \ S_lt) := (union_sdiff_cancel hsub).symm
  have heq_m : (μ.prod μ) S_le = (μ.prod μ) S_lt :=
    le_antisymm
      (hunion ▸ (measure_union_le S_lt (S_le \ S_lt)).trans (by simp [hdiff_null]))
      (measure_mono hsub)
  rw [Measure.real_def, Measure.real_def, heq_m]

end BoundaryBallEquiv

section BoundaryReduction2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma prod_uniformAreaMeasure_real_inner_nonpos_eq_arclength (t : Affine.Triangle ℝ E) :
    (MeasureTheory.Measure.prod (uniformAreaMeasure t.toPolygon)
      (uniformAreaMeasure t.toPolygon)).real
      {p : E × E | ⟪p.1 - t.incenter, p.2 - t.incenter⟫ ≤ 0} =
    (MeasureTheory.Measure.prod (normalizedArclengthMeasure t.toPolygon)
      (normalizedArclengthMeasure t.toPolygon)).real
      {p : E × E | ⟪p.1 - t.incenter, p.2 - t.incenter⟫ ≤ 0} := by
  obtain ⟨o, ht⟩ := exists_pos_orientation t
  have hconv : t.toPolygon.IsStrictlyPosConvex o :=
    (t.toPolygon_isStrictlyPosConvex_iff o).mpr ht
  have hI_int : t.incenter ∈ interior (t.toPolygon.hull ℝ) := by
    rw [t.toPolygon_hull_eq_closedInterior]
    exact incenter_mem_interior_closedInterior t ht
  have hside : ∀ i j : Fin 3,
      sideDist o t.toPolygon t.incenter i = sideDist o t.toPolygon t.incenter j := by
    intro i j
    rw [sideDist_incenter_eq_inradius t ht i, sideDist_incenter_eq_inradius t ht j]
  have hpi := map_pi_dir_uniformAreaMeasure_eq_normalizedArclengthMeasure hconv hI_int hside 2
  have : IsProbabilityMeasure (uniformAreaMeasure t.toPolygon) :=
    isProbabilityMeasure_uniformAreaMeasure hconv
  have : IsProbabilityMeasure (normalizedArclengthMeasure t.toPolygon) :=
    isProbabilityMeasure_normalizedArclengthMeasure hconv
  let φ : (Fin 2 → E) → E × E := fun f ↦ (f 0, f 1)
  have hφ_meas : Measurable φ := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  let ψ : (E × E) → E × E := fun p ↦ (dir t.incenter p.1, dir t.incenter p.2)
  have hψ_meas : Measurable ψ :=
    ((measurable_dir t.incenter).comp measurable_fst).prodMk
      ((measurable_dir t.incenter).comp measurable_snd)
  have hm_pi : Measurable (fun f : Fin 2 → E ↦ fun j ↦ dir t.incenter (f j)) :=
    Measurable.of_eval fun j ↦ (measurable_dir t.incenter).comp (measurable_pi_apply j)
  have hprod_map :
      Measure.map ψ ((uniformAreaMeasure t.toPolygon).prod (uniformAreaMeasure t.toPolygon)) =
        Measure.map ψ ((normalizedArclengthMeasure t.toPolygon).prod
          (normalizedArclengthMeasure t.toPolygon)) := by
    rw [← map_finTwo_pi_eq_prod (uniformAreaMeasure t.toPolygon),
      ← map_finTwo_pi_eq_prod (normalizedArclengthMeasure t.toPolygon),
      Measure.map_map hψ_meas hφ_meas, Measure.map_map hψ_meas hφ_meas]
    have hcomp : ψ ∘ φ = φ ∘ (fun f : Fin 2 → E ↦ fun j ↦ dir t.incenter (f j)) := rfl
    rw [hcomp, ← Measure.map_map hφ_meas hm_pi, ← Measure.map_map hφ_meas hm_pi, hpi]
  let D : Set (E × E) := {q : E × E | ⟪q.1, q.2⟫ ≤ 0}
  have hD_meas : MeasurableSet D :=
    isClosed_le continuous_inner continuous_const |>.measurableSet
  have hpre_eq : ∀ p : E × E, p.1 ≠ t.incenter → p.2 ≠ t.incenter →
      (p ∈ ψ ⁻¹' D ↔ ⟪p.1 - t.incenter, p.2 - t.incenter⟫ ≤ 0) := by
    intro p hp1 hp2
    exact (inner_sub_nonpos_iff_inner_dir_nonpos hp1 hp2).symm
  have hI_null_u : (uniformAreaMeasure t.toPolygon) {t.incenter} = 0 := by
    rw [uniformAreaMeasure_def, smul_apply,
      Measure.restrict_apply (measurableSet_singleton _), smul_eq_mul]
    have hsing : volume ({t.incenter} : Set E) = 0 :=
      measure_mono_null (singleton_subset_iff.mpr (left_mem_affineSpan_pair ℝ _ _))
        (volume_real_line_eq_zero t.incenter t.incenter)
    rw [measure_mono_null inter_subset_left hsing, mul_zero]
  have hI_not_bdry : t.incenter ∉ t.toPolygon.boundary ℝ := by
    rw [← hconv.frontier_hull_eq_boundary]
    exact fun h ↦ h.2 hI_int
  have hI_null_a : (normalizedArclengthMeasure t.toPolygon) {t.incenter} = 0 := by
    rw [normalizedArclengthMeasure_def, measure_finset_sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [smul_apply, Measure.map_apply (measurable_edgeArcParam t.toPolygon k)
      (measurableSet_singleton _), smul_eq_mul]
    have hlen : 0 < t.toPolygon.edgeLength k :=
      (t.toPolygon.edgeLength_pos_iff k).mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges k)
    have hemp : edgeArcParam t.toPolygon k ⁻¹' {t.incenter} ∩
        Set.Icc 0 (t.toPolygon.edgeLength k) = ∅ := by
      ext s
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro hs_eq hs_icc
      exact hI_not_bdry (hs_eq ▸ edgeArcParam_mem_boundary hlen hs_icc)
    rw [Measure.restrict_apply' measurableSet_Icc, hemp, measure_empty, mul_zero]
  have hae_u : {p : E × E | ⟪p.1 - t.incenter, p.2 - t.incenter⟫ ≤ 0} =ᵐ[
      (uniformAreaMeasure t.toPolygon).prod (uniformAreaMeasure t.toPolygon)] ψ ⁻¹' D := by
    have hnull1 : ((uniformAreaMeasure t.toPolygon).prod (uniformAreaMeasure t.toPolygon))
        ({t.incenter} ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, hI_null_u, zero_mul]
    have hnull2 : ((uniformAreaMeasure t.toPolygon).prod (uniformAreaMeasure t.toPolygon))
        (Set.univ ×ˢ {t.incenter}) = 0 := by
      rw [Measure.prod_prod, hI_null_u, mul_zero]
    filter_upwards [compl_mem_ae_iff.mpr (measure_union_null hnull1 hnull2)] with p hp
    simp only [mem_compl_iff, mem_union, mem_prod, mem_singleton_iff, mem_univ, and_true,
      true_and, not_or] at hp
    exact (hpre_eq p hp.1 hp.2).symm
  have hae_a : {p : E × E | ⟪p.1 - t.incenter, p.2 - t.incenter⟫ ≤ 0} =ᵐ[
      (normalizedArclengthMeasure t.toPolygon).prod (normalizedArclengthMeasure t.toPolygon)]
      ψ ⁻¹' D := by
    have hnull1 : ((normalizedArclengthMeasure t.toPolygon).prod
        (normalizedArclengthMeasure t.toPolygon)) ({t.incenter} ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, hI_null_a, zero_mul]
    have hnull2 : ((normalizedArclengthMeasure t.toPolygon).prod
        (normalizedArclengthMeasure t.toPolygon)) (Set.univ ×ˢ {t.incenter}) = 0 := by
      rw [Measure.prod_prod, hI_null_a, mul_zero]
    filter_upwards [compl_mem_ae_iff.mpr (measure_union_null hnull1 hnull2)] with p hp
    simp only [mem_compl_iff, mem_union, mem_prod, mem_singleton_iff, mem_univ, and_true,
      true_and, not_or] at hp
    exact (hpre_eq p hp.1 hp.2).symm
  rw [Measure.real_def, Measure.real_def, measure_congr hae_u, measure_congr hae_a,
    ← Measure.map_apply hψ_meas hD_meas, ← Measure.map_apply hψ_meas hD_meas, hprod_map]

end BoundaryReduction2


/-! ### Section 3: Exact Spherical Depth Formula (Theorem 3.1) -/

section MainFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma lintegral_finset_sum_measure {α : Type*} [MeasurableSpace α]
    {ι : Type*} (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    (∫⁻ x, f x ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma lintegral_finset_sum_fn {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Theorem 3.1 (`\label{thm:formula}`, `\eqref{eq:mainformula}`)**: For every nondegenerate
triangle `t`, the spherical depth of its incenter equals
`(r / s) ^ 2 * (8 * R / r - 1 - Γ(cos A) - Γ(cos B) - Γ(cos C))`. -/
theorem sphericalDepth_eq (t : Affine.Triangle ℝ E) :
    sphericalDepth t =
      (t.inradius / t.toPolygon.semiperimeter) ^ 2 *
        (8 * t.circumradius / t.inradius - 1 -
          gamma (Real.cos (angleA t)) - gamma (Real.cos (angleB t)) -
          gamma (Real.cos (angleC t))) := by
  rw [sphericalDepth_eq_measure_inner_nonpos,
    prod_uniformAreaMeasure_real_inner_nonpos_eq_arclength]
  obtain ⟨o, ht⟩ := exists_pos_orientation t
  have hconv : t.toPolygon.IsStrictlyPosConvex o :=
    (t.toPolygon_isStrictlyPosConvex_iff o).mpr ht
  have hperim_pos : 0 < t.toPolygon.perimeter := perimeter_pos_of_isStrictlyPosConvex hconv
  have : IsProbabilityMeasure (normalizedArclengthMeasure t.toPolygon) :=
    isProbabilityMeasure_normalizedArclengthMeasure hconv
  set D : Set (E × E) := {p : E × E | ⟪p.1 - t.incenter, p.2 - t.incenter⟫ ≤ 0}
  have hD_meas : MeasurableSet D :=
    isClosed_le
      (continuous_inner.comp ((continuous_fst.sub continuous_const).prodMk
        (continuous_snd.sub continuous_const))) continuous_const |>.measurableSet
  have hprod_sum :
      (normalizedArclengthMeasure t.toPolygon).prod (normalizedArclengthMeasure t.toPolygon) D =
        ∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
          (ENNReal.ofReal ((1 / t.toPolygon.perimeter) * (1 / t.toPolygon.perimeter)) *
            (((volume.restrict (Set.Icc 0 (t.toPolygon.edgeLength k₁))).prod
              (volume.restrict (Set.Icc 0 (t.toPolygon.edgeLength k₂)))).map
              (fun u : ℝ × ℝ ↦
                (edgeArcParam t.toPolygon k₁ u.1, edgeArcParam t.toPolygon k₂ u.2))) D) := by
    have hfin_edge : ∀ k : Fin 3, IsFiniteMeasure
        ((volume.restrict (Set.Icc 0 (t.toPolygon.edgeLength k))).map
          (edgeArcParam t.toPolygon k)) := fun k ↦ by
      have : IsFiniteMeasure (volume.restrict (Set.Icc 0 (t.toPolygon.edgeLength k))) :=
        ⟨by simp [Real.volume_Icc]⟩
      infer_instance
    rw [Measure.prod_apply hD_meas, normalizedArclengthMeasure_def]
    simp_rw [measure_finset_sum_apply, smul_apply, smul_eq_mul]
    rw [lintegral_finset_sum_measure]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [lintegral_finset_sum_fn _ _ _ fun k₂ _ ↦
      (measurable_measure_prodMk_left hD_meas).const_mul _]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_smul_measure, smul_eq_mul]
    have hm1 := measurable_edgeArcParam t.toPolygon k₁
    have hm2 := measurable_edgeArcParam t.toPolygon k₂
    have hm12 : Measurable (fun u : ℝ × ℝ ↦
        (edgeArcParam t.toPolygon k₁ u.1, edgeArcParam t.toPolygon k₂ u.2)) :=
      (hm1.comp measurable_fst).prodMk (hm2.comp measurable_snd)
    rw [lintegral_map (measurable_measure_prodMk_left hD_meas) hm1]
    simp_rw [Measure.map_apply hm2 (measurable_prodMk_left hD_meas)]
    have hprod_eq :
        (∫⁻ a,
          (volume.restrict (Set.Icc 0 (t.toPolygon.edgeLength k₂)))
            (edgeArcParam t.toPolygon k₂ ⁻¹'
              (Prod.mk (edgeArcParam t.toPolygon k₁ a) ⁻¹' D))
          ∂volume.restrict (Set.Icc 0 (t.toPolygon.edgeLength k₁))) =
        ((volume.restrict (Set.Icc 0 (t.toPolygon.edgeLength k₁))).prod
          (volume.restrict (Set.Icc 0 (t.toPolygon.edgeLength k₂))))
          ((fun u : ℝ × ℝ ↦
            (edgeArcParam t.toPolygon k₁ u.1, edgeArcParam t.toPolygon k₂ u.2)) ⁻¹' D) := by
      rw [Measure.prod_apply (hm12 hD_meas)]
      exact lintegral_congr fun a ↦ rfl
    rw [hprod_eq, ← Measure.map_apply hm12 hD_meas, ← mul_assoc,
      ← ENNReal.ofReal_mul (one_div_nonneg.mpr hperim_pos.le)]
  rw [Measure.real_def, hprod_sum]
  have hterm_real : ∀ k₁ k₂ : Fin 3,
      (ENNReal.ofReal ((1 / t.toPolygon.perimeter) * (1 / t.toPolygon.perimeter)) *
        (((volume.restrict (Set.Icc 0 (t.toPolygon.edgeLength k₁))).prod
          (volume.restrict (Set.Icc 0 (t.toPolygon.edgeLength k₂)))).map
          (fun u : ℝ × ℝ ↦
            (edgeArcParam t.toPolygon k₁ u.1, edgeArcParam t.toPolygon k₂ u.2))) D).toReal =
      (1 / t.toPolygon.perimeter) ^ 2 *
        (volume.prod volume).real
          {u : ℝ × ℝ | u.1 ∈ Icc 0 (t.toPolygon.edgeLength k₁) ∧
            u.2 ∈ Icc 0 (t.toPolygon.edgeLength k₂) ∧
            ⟪edgeArcParam t.toPolygon k₁ u.1 - t.incenter,
              edgeArcParam t.toPolygon k₂ u.2 - t.incenter⟫ ≤ 0} := by
    intro k₁ k₂
    have hm1 := measurable_edgeArcParam t.toPolygon k₁
    have hm2 := measurable_edgeArcParam t.toPolygon k₂
    have hm12 : Measurable (fun u : ℝ × ℝ ↦
        (edgeArcParam t.toPolygon k₁ u.1, edgeArcParam t.toPolygon k₂ u.2)) :=
      (hm1.comp measurable_fst).prodMk (hm2.comp measurable_snd)
    rw [Measure.map_apply hm12 hD_meas, Measure.prod_restrict,
      Measure.restrict_apply (hm12 hD_meas), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ← sq, Measure.real_def]
    congr 1
    refine congrArg ENNReal.toReal (congrArg (volume.prod volume) ?_)
    ext u
    simp only [D, mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq]
    tauto
  rw [ENNReal.toReal_sum (fun k₁ _ ↦ ENNReal.sum_ne_top.mpr fun k₂ _ ↦ by
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    have hm1 := measurable_edgeArcParam t.toPolygon k₁
    have hm2 := measurable_edgeArcParam t.toPolygon k₂
    have hm12 : Measurable (fun u : ℝ × ℝ ↦
        (edgeArcParam t.toPolygon k₁ u.1, edgeArcParam t.toPolygon k₂ u.2)) :=
      (hm1.comp measurable_fst).prodMk (hm2.comp measurable_snd)
    rw [Measure.map_apply hm12 hD_meas]
    refine ((measure_mono (Set.subset_univ _)).trans_lt ?_).ne
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc]))]
  have hinner_sum : ∀ k₁ : Fin 3,
      (∑ k₂ : Fin 3,
        ENNReal.ofReal ((1 / t.toPolygon.perimeter) * (1 / t.toPolygon.perimeter)) *
          (((volume.restrict (Set.Icc 0 (t.toPolygon.edgeLength k₁))).prod
            (volume.restrict (Set.Icc 0 (t.toPolygon.edgeLength k₂)))).map
            (fun u : ℝ × ℝ ↦
              (edgeArcParam t.toPolygon k₁ u.1, edgeArcParam t.toPolygon k₂ u.2))) D).toReal =
      ∑ k₂ : Fin 3,
        (1 / t.toPolygon.perimeter) ^ 2 *
          (volume.prod volume).real
            {u : ℝ × ℝ | u.1 ∈ Icc 0 (t.toPolygon.edgeLength k₁) ∧
              u.2 ∈ Icc 0 (t.toPolygon.edgeLength k₂) ∧
              ⟪edgeArcParam t.toPolygon k₁ u.1 - t.incenter,
                edgeArcParam t.toPolygon k₂ u.2 - t.incenter⟫ ≤ 0} := by
    intro k₁
    rw [ENNReal.toReal_sum (fun k₂ _ ↦ by
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      have hm1 := measurable_edgeArcParam t.toPolygon k₁
      have hm2 := measurable_edgeArcParam t.toPolygon k₂
      have hm12 : Measurable (fun u : ℝ × ℝ ↦
          (edgeArcParam t.toPolygon k₁ u.1, edgeArcParam t.toPolygon k₂ u.2)) :=
        (hm1.comp measurable_fst).prodMk (hm2.comp measurable_snd)
      rw [Measure.map_apply hm12 hD_meas]
      refine ((measure_mono (Set.subset_univ _)).trans_lt ?_).ne
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
        Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc]))]
    exact Finset.sum_congr rfl fun k₂ _ ↦ hterm_real k₁ k₂
  simp_rw [hinner_sum, sidePair_measure_eq, Fin.sum_univ_three]
  set x := Real.cot (angleA t / 2) with hx_def
  set y := Real.cot (angleB t / 2) with hy_def
  set z := Real.cot (angleC t / 2) with hz_def
  set p := x + y + z
  set q := x * y + y * z + z * x
  have hx_pos : 0 < x := cot_half_angleA_pos t
  have hy_pos : 0 < y := cot_half_angleB_pos t
  have hz_pos : 0 < z := cot_half_angleC_pos t
  have hxyz : x * y * z = p := prod_cot_half_eq_sum_cot_half t
  have hsame := sum_sameSide_favorable hx_pos hy_pos hz_pos hxyz rfl
  have hadj := sum_adjacentSide_favorable hx_def hy_def hz_def hx_pos hy_pos hz_pos hxyz rfl
  simp only [← hx_def, ← hy_def, ← hz_def] at hadj
  have hq_eq : q = 1 + 4 * t.circumradius / t.inradius :=
    pairwise_cot_half_eq t
  have hperim_eq : t.toPolygon.perimeter = 2 * t.toPolygon.semiperimeter := by
    rw [Polygon.semiperimeter_def]; ring
  have hr_ne : t.inradius ≠ 0 := t.inradius_pos.ne'
  have hs_ne : t.toPolygon.semiperimeter ≠ 0 := (semiperimeter_pos t).ne'
  have hcomb :
      ((1 / t.toPolygon.perimeter) ^ 2 * (t.inradius ^ 2 * (2 * (x * y - 1 - Real.log (x * y)))) +
        (1 / t.toPolygon.perimeter) ^ 2 *
          (t.inradius ^ 2 * (q - 1 + 2 * Real.log y - 2 * gamma (Real.cos (angleB t)))) +
        (1 / t.toPolygon.perimeter) ^ 2 *
          (t.inradius ^ 2 * (q - 1 + 2 * Real.log x - 2 * gamma (Real.cos (angleA t))))) +
      ((1 / t.toPolygon.perimeter) ^ 2 *
          (t.inradius ^ 2 * (q - 1 + 2 * Real.log y - 2 * gamma (Real.cos (angleB t)))) +
        (1 / t.toPolygon.perimeter) ^ 2 * (t.inradius ^ 2 * (2 * (y * z - 1 - Real.log (y * z)))) +
        (1 / t.toPolygon.perimeter) ^ 2 *
          (t.inradius ^ 2 * (q - 1 + 2 * Real.log z - 2 * gamma (Real.cos (angleC t))))) +
      ((1 / t.toPolygon.perimeter) ^ 2 *
          (t.inradius ^ 2 * (q - 1 + 2 * Real.log x - 2 * gamma (Real.cos (angleA t)))) +
        (1 / t.toPolygon.perimeter) ^ 2 *
          (t.inradius ^ 2 * (q - 1 + 2 * Real.log z - 2 * gamma (Real.cos (angleC t)))) +
        (1 / t.toPolygon.perimeter) ^ 2 * (t.inradius ^ 2 * (2 * (z * x - 1 - Real.log (z * x))))) =
      (t.inradius / t.toPolygon.perimeter) ^ 2 *
        (8 * q - 12 -
          4 * (gamma (Real.cos (angleA t)) + gamma (Real.cos (angleB t)) +
            gamma (Real.cos (angleC t)))) := by
    dsimp [q] at hsame hadj ⊢
    linear_combination
      (t.inradius / t.toPolygon.perimeter) ^ 2 * hsame +
      (t.inradius / t.toPolygon.perimeter) ^ 2 * hadj
  rw [hcomb, hq_eq, hperim_eq]
  field_simp [hr_ne, hs_ne]
  ring

/-- **Half-angle cotangent formula (Remark after Theorem 3.1)**: in terms of
`x = cot(A/2)`, `y = cot(B/2)`, `z = cot(C/2)`,
`\mathcal{D}(ABC) = (2(xy + yz + zx) - 3 - G(x) - G(y) - G(z)) / (x + y + z)^2`. -/
theorem sphericalDepth_eq_halfAngleGamma (t : Affine.Triangle ℝ E) :
    sphericalDepth t =
      (2 * (Real.cot (angleA t / 2) * Real.cot (angleB t / 2) +
            Real.cot (angleB t / 2) * Real.cot (angleC t / 2) +
            Real.cot (angleC t / 2) * Real.cot (angleA t / 2)) - 3 -
        halfAngleGamma (Real.cot (angleA t / 2)) -
        halfAngleGamma (Real.cot (angleB t / 2)) -
        halfAngleGamma (Real.cot (angleC t / 2))) /
        (Real.cot (angleA t / 2) + Real.cot (angleB t / 2) +
          Real.cot (angleC t / 2)) ^ 2 := by
  rw [sphericalDepth_eq, pairwise_cot_half_eq, sum_cot_half_eq_semiperimeter_div_inradius,
    gamma_cos_eq_halfAngleGamma (angleA_pos t) (angleA_lt_pi t),
    gamma_cos_eq_halfAngleGamma (angleB_pos t) (angleB_lt_pi t),
    gamma_cos_eq_halfAngleGamma (angleC_pos t) (angleC_lt_pi t)]
  have hr_ne : t.inradius ≠ 0 := t.inradius_pos.ne'
  have hs_ne : t.toPolygon.semiperimeter ≠ 0 := (semiperimeter_pos t).ne'
  field_simp [hr_ne, hs_ne]
  ring

/-- **Equilateral specialization (`\eqref{eq:eqvalue}`)**: for every equilateral triangle `t`,
`\mathcal{D}(ABC) = 1 / 3 + log 3 / 6`. -/
theorem sphericalDepth_eq_of_isEquilateral (t : Affine.Triangle ℝ E)
    (heq : t.toPolygon.IsEquilateral) :
    sphericalDepth t = 1 / 3 + Real.log 3 / 6 := by
  rw [sphericalDepth_eq]
  obtain ⟨hA, hB, hC⟩ := (isEquilateral_iff_angles_eq_pi_div_three t).mp heq
  obtain ⟨hR, hs⟩ := isEquilateral_inradius_circumradius_semiperimeter t heq
  rw [hA, hB, hC, Real.cos_pi_div_three, gamma_half, hR, hs]
  have hr_ne : t.inradius ≠ 0 := t.inradius_pos.ne'
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  rw [div_pow, mul_pow, mul_pow, hsq3]
  field_simp [hr_ne]
  ring

end MainFormula

end Papers.arxiv_2608_27491
