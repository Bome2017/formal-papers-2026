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

public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2608_27491.DirectionalConeMeasure

/-!
# Tangential Polygons, Incenter Characterization, and Multi-Point Transfer

Formalization of Corollaries 2.2, 2.3, and 2.4 (`\label{cor:tangential}`, `\label{cor:incenter}`,
`\label{cor:multi}`) of Stanley Rabinowitz, *The Probability That the Incenter of a Triangle Lies
in a Random Diameter Disk* (`arXiv:2608.27491v1`), under standard Lean axioms:

* **Tangential polygons (Corollary 2.2, `\label{cor:tangential}`)**:
  `coneMeasure_eq_normalizedArclengthMeasure_iff` and
  `coneMeasure_eq_normalizedArclengthMeasure_iff_tangential`.
* **Probabilistic characterization of the incenter (Corollary 2.3, `\label{cor:incenter}`)**:
  `eq_incenter_iff_map_dir_eq`.
* **Multi-point directional transfer (Corollary 2.4, `\label{cor:multi}`)**:
  `map_pi_dir_uniformAreaMeasure_eq` and
  `map_pi_dir_uniformAreaMeasure_eq_normalizedArclengthMeasure`.
-/

@[expose] public section

open Module Set MeasureTheory
open scoped RealInnerProductSpace ENNReal EuclideanGeometry

namespace Papers.arxiv_2608_27491

section Corollaries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]

private lemma dir_injOn_boundary {o : Orientation ℝ E (Fin 2)} {n : ℕ} {poly : Polygon E n}
    (hconv : poly.IsStrictlyPosConvex o) {O : E} (hO : O ∈ interior (poly.hull ℝ)) :
    Set.InjOn (dir O) (poly.boundary ℝ) := by
  intro x₁ hx₁ x₂ hx₂ hdir
  have hne1 : x₁ ≠ O := fun h ↦ by
    rw [← hconv.frontier_hull_eq_boundary, h] at hx₁; exact hx₁.2 hO
  have hne2 : x₂ ≠ O := fun h ↦ by
    rw [← hconv.frontier_hull_eq_boundary, h] at hx₂; exact hx₂.2 hO
  have hn1 : 0 < ‖x₁ - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
  have hn2 : 0 < ‖x₂ - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne2)
  have hscale : x₂ - O = (‖x₂ - O‖ / ‖x₁ - O‖) • (x₁ - O) := by
    have h1 := congrArg (fun v : E ↦ ‖x₂ - O‖ • v) hdir
    simp only [dir_def, smul_smul, mul_inv_cancel₀ hn2.ne', one_smul] at h1
    exact h1.symm
  set r : ℝ := ‖x₂ - O‖ / ‖x₁ - O‖
  have hr_pos : 0 < r := div_pos hn2 hn1
  have hr1 : r = 1 := by
    rcases lt_trichotomy r 1 with hlt | heq | hgt
    · have hx2_int := (poly.convex_hull ℝ).combo_interior_self_mem_interior hO
        (poly.boundary_subset_hull ℝ hx₁) (sub_pos.mpr hlt) hr_pos.le (sub_add_cancel 1 r)
      have hx2_eq : (1 - r) • O + r • x₁ = x₂ := by
        have h1 : x₂ = O + r • (x₁ - O) := eq_add_of_sub_eq' hscale
        rw [h1]
        module
      rw [← hconv.frontier_hull_eq_boundary] at hx₂
      exact (hx₂.2 (hx2_eq ▸ hx2_int)).elim
    · exact heq
    · have hr'_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
      have hx1_int := (poly.convex_hull ℝ).combo_interior_self_mem_interior hO
        (poly.boundary_subset_hull ℝ hx₂) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt)) hr'_pos.le
        (sub_add_cancel 1 r⁻¹)
      have hx1_eq : (1 - r⁻¹) • O + r⁻¹ • x₂ = x₁ := by
        rw [sub_smul, one_smul, show x₂ = O + r • (x₁ - O) from eq_add_of_sub_eq' hscale,
          smul_add, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]; abel
      rw [← hconv.frontier_hull_eq_boundary] at hx₁
      exact (hx₁.2 (hx1_eq ▸ hx1_int)).elim
  rw [hr1, one_smul] at hscale
  exact sub_left_injective hscale.symm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma coneMeasure_eq_normalizedArclengthMeasure_of_sideDist_eq
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {poly : Polygon E n}
    (hconv : poly.IsStrictlyPosConvex o) {O : E} (hO : O ∈ interior (poly.hull ℝ))
    (hside : ∀ i j : Fin n, sideDist o poly O i = sideDist o poly O j) :
    coneMeasure o poly O = normalizedArclengthMeasure poly := by
  have hperim_pos : 0 < poly.perimeter := perimeter_pos_of_isStrictlyPosConvex hconv
  have hn3 : 3 ≤ n := hconv.three_le
  let i₀ : Fin n := ⟨0, by omega⟩
  set d : ℝ := sideDist o poly O i₀
  have hd_all : ∀ i : Fin n, sideDist o poly O i = d := fun i ↦ hside i i₀
  have hsum_d : d * poly.perimeter = 2 * volume.real (poly.hull ℝ) := by
    rw [← sum_sideDist_mul_edgeLength hconv O, Polygon.perimeter_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hd_all i]
  have hd_pos : 0 < d := sideDist_pos hconv hO i₀
  rw [coneMeasure_def, normalizedArclengthMeasure_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  rw [hd_all i, ← hsum_d, div_eq_div_iff (mul_ne_zero hd_pos.ne' hperim_pos.ne') hperim_pos.ne']
  ring

private lemma map_dir_coneMeasure_eq_iff_sideDist_eq
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {poly : Polygon E n}
    (hconv : poly.IsStrictlyPosConvex o) {O : E} (hO : O ∈ interior (poly.hull ℝ)) :
    MeasureTheory.Measure.map (dir O) (coneMeasure o poly O) =
        MeasureTheory.Measure.map (dir O) (normalizedArclengthMeasure poly) ↔
      ∀ i j : Fin n, sideDist o poly O i = sideDist o poly O j := by
  have hperim_pos : 0 < poly.perimeter := perimeter_pos_of_isStrictlyPosConvex hconv
  have hvol_eq : (μHE[2] : Measure E) = volume := by
    rw [← (Fact.out : Module.finrank ℝ E = 2),
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have hvol_real : volume.real (poly.hull ℝ) = poly.signedArea o :=
    hvol_eq ▸ hconv.euclideanHausdorffMeasure_real_hull_eq_signedArea
  have harea_pos : 0 < 2 * volume.real (poly.hull ℝ) := by
    rw [hvol_real]; linarith [hconv.signedArea_pos]
  refine ⟨fun hmap ↦ ?_, fun hside ↦
    congrArg _ (coneMeasure_eq_normalizedArclengthMeasure_of_sideDist_eq hconv hO hside)⟩
  have hweight : ∀ i : Fin n,
      sideDist o poly O i / (2 * volume.real (poly.hull ℝ)) = 1 / poly.perimeter := by
    intro i
    have hlen : 0 < poly.edgeLength i :=
      (poly.edgeLength_pos_iff i).mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges i)
    let g : ℝ → E := dir O ∘ edgeArcParam poly i
    let U : Set E := g '' Set.Ioo 0 (poly.edgeLength i)
    have hg_cont : ContinuousOn g (Set.Icc 0 (poly.edgeLength i)) := by
      intro s hs
      have hmem_bdry : edgeArcParam poly i s ∈ poly.boundary ℝ := edgeArcParam_mem_boundary hlen hs
      have hneO : edgeArcParam poly i s - O ≠ 0 := fun h0 ↦ by
        rw [← hconv.frontier_hull_eq_boundary] at hmem_bdry
        exact hmem_bdry.2 ((sub_eq_zero.mp h0) ▸ hO)
      have harc : Continuous (edgeArcParam poly i) :=
        continuous_const.add ((continuous_id.div_const _).smul continuous_const)
      exact ((((harc.continuousAt.sub continuousAt_const).norm.inv₀
        (norm_ne_zero_iff.mpr hneO)).smul
        (harc.continuousAt.sub continuousAt_const))).continuousWithinAt
    have hg_inj : Set.InjOn g (Set.Icc 0 (poly.edgeLength i)) := fun _ hs₁ _ hs₂ hgs ↦
      injective_edgeArcParam hlen (dir_injOn_boundary hconv hO
        (edgeArcParam_mem_boundary hlen hs₁) (edgeArcParam_mem_boundary hlen hs₂) hgs)
    have hU_eq : U = (g '' Set.Icc 0 (poly.edgeLength i)) \ (g '' {0, poly.edgeLength i}) := by
      ext z
      simp only [U, mem_image, mem_Ioo, mem_sdiff, mem_Icc, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun ⟨s, ⟨hs0, hs1⟩, hsz⟩ ↦ ⟨⟨s, ⟨hs0.le, hs1.le⟩, hsz⟩, ?_⟩,
        fun ⟨⟨s, ⟨hs0, hs1⟩, hsz⟩, hnot⟩ ↦ ⟨s, ⟨lt_of_le_of_ne hs0 fun h0 ↦
          hnot ⟨0, Or.inl rfl, h0 ▸ hsz⟩, lt_of_le_of_ne hs1 fun h1 ↦
          hnot ⟨poly.edgeLength i, Or.inr rfl, h1 ▸ hsz⟩⟩, hsz⟩⟩
      rintro ⟨t, rfl | rfl, htz⟩
      · linarith [hg_inj ⟨le_rfl, hlen.le⟩ ⟨hs0.le, hs1.le⟩ (htz.trans hsz.symm)]
      · linarith [hg_inj ⟨hlen.le, le_rfl⟩ ⟨hs0.le, hs1.le⟩ (htz.trans hsz.symm)]
    have hU_meas : MeasurableSet U := by
      rw [hU_eq]
      exact (isCompact_Icc.image_of_continuousOn hg_cont).isClosed.measurableSet.diff
        ((Set.toFinite _).image g).isClosed.measurableSet
    have hpre : ∀ k : Fin n,
        (dir O ∘ edgeArcParam poly k) ⁻¹' U ∩ Set.Icc 0 (poly.edgeLength k) =
          if k = i then Set.Ioo 0 (poly.edgeLength i) else ∅ := by
      intro k
      have hlen_k : 0 < poly.edgeLength k :=
        (poly.edgeLength_pos_iff k).mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges k)
      split_ifs with hki
      · subst hki; ext s
        simp only [U, g, mem_inter_iff, mem_preimage, mem_image, mem_Ioo, mem_Icc,
          Function.comp_apply]
        refine ⟨?_, fun hs ↦ ⟨⟨s, hs, rfl⟩, hs.1.le, hs.2.le⟩⟩
        rintro ⟨⟨t, ⟨ht0, ht1⟩, hts⟩, hs0, hs1⟩
        have heq := dir_injOn_boundary hconv hO (edgeArcParam_mem_boundary hlen_k ⟨ht0.le, ht1.le⟩)
          (edgeArcParam_mem_boundary hlen_k ⟨hs0, hs1⟩) hts
        rw [← injective_edgeArcParam hlen_k heq]; exact ⟨ht0, ht1⟩
      · ext s; simp only [U, g, mem_inter_iff, mem_preimage, mem_image, mem_Ioo, mem_Icc,
          Function.comp_apply, mem_empty_iff_false, iff_false, not_and]
        rintro ⟨t, ⟨ht0, ht1⟩, hts⟩ hs0 hs1
        have heq := dir_injOn_boundary hconv hO (edgeArcParam_mem_boundary hlen ⟨ht0.le, ht1.le⟩)
          (edgeArcParam_mem_boundary hlen_k ⟨hs0, hs1⟩) hts
        have hinter := hconv.isSimple.eq_vertex_of_mem_edgeSet (Ne.symm hki)
          (edgeArcParam_mem_edgeSet hlen ⟨ht0.le, ht1.le⟩)
          (heq ▸ edgeArcParam_mem_edgeSet hlen_k ⟨hs0, hs1⟩)
        have hv_ne : poly.edgeVec i ≠ 0 := by
          rw [← norm_ne_zero_iff, ← poly.edgeLength_eq_norm_edgeVec]; exact hlen.ne'
        rcases hinter with ⟨rfl, h_end⟩ | ⟨_, h_start⟩
        · have h_end' : poly i + (t / poly.edgeLength i) • poly.edgeVec i = poly (finRotate n i) :=
            h_end
          have h1 : (t / poly.edgeLength i) • poly.edgeVec i = (1 : ℝ) • poly.edgeVec i := by
            rw [one_smul, Polygon.edgeVec_def, vsub_eq_sub]
            exact eq_sub_of_add_eq' h_end'
          linarith [(div_eq_one_iff_eq hlen.ne').mp (smul_left_injective ℝ hv_ne h1)]
        · have h_start' : poly i + (t / poly.edgeLength i) • poly.edgeVec i = poly i := h_start
          have h0 : (t / poly.edgeLength i) • poly.edgeVec i = (0 : ℝ) • poly.edgeVec i := by
            rw [zero_smul]
            exact add_eq_left.mp h_start'
          linarith [(div_eq_zero_iff.mp (smul_left_injective ℝ hv_ne h0)).resolve_right hlen.ne']
    have heval := congrArg (fun μ : Measure E ↦ μ U) hmap
    have hmap1 : Measure.map (dir O) (coneMeasure o poly O) =
        ∑ k : Fin n, Measure.map (dir O)
          (ENNReal.ofReal (sideDist o poly O k / (2 * volume.real (poly.hull ℝ))) •
            Measure.map (edgeArcParam poly k)
              (volume.restrict (Set.Icc 0 (poly.edgeLength k)))) :=
      Measure.map_finset_sum (measurable_dir O).aemeasurable
    have hmap2 : Measure.map (dir O) (normalizedArclengthMeasure poly) =
        ∑ k : Fin n, Measure.map (dir O)
          (ENNReal.ofReal (1 / poly.perimeter) •
            Measure.map (edgeArcParam poly k)
              (volume.restrict (Set.Icc 0 (poly.edgeLength k)))) :=
      Measure.map_finset_sum (measurable_dir O).aemeasurable
    rw [hmap1, hmap2, measure_finset_sum_apply, measure_finset_sum_apply] at heval
    have hterm_map : ∀ (w : Fin n → ℝ) (k : Fin n),
        (Measure.map (dir O) (ENNReal.ofReal (w k) •
          Measure.map (edgeArcParam poly k) (volume.restrict (Set.Icc 0 (poly.edgeLength k))))) U =
        ENNReal.ofReal (w k) * (if k = i then ENNReal.ofReal (poly.edgeLength i) else 0) := by
      intro w k
      rw [Measure.map_smul, smul_apply, smul_eq_mul,
        Measure.map_map (measurable_dir O) (measurable_edgeArcParam poly k),
        Measure.map_apply ((measurable_dir O).comp (measurable_edgeArcParam poly k)) hU_meas,
        Measure.restrict_apply' measurableSet_Icc, hpre]
      · split_ifs <;> simp [Real.volume_Ioo]
      · exact (measurable_dir O).aemeasurable
    have hsum_w : ∀ w : Fin n → ℝ,
        (∑ k : Fin n, (Measure.map (dir O) (ENNReal.ofReal (w k) •
          Measure.map (edgeArcParam poly k) (volume.restrict (Set.Icc 0 (poly.edgeLength k))))) U) =
        ENNReal.ofReal (w i) * ENNReal.ofReal (poly.edgeLength i) := fun w ↦ by
      simp [hterm_map w]
    rw [hsum_w, hsum_w] at heval
    have hcancel := (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr hlen).ne'
      ENNReal.ofReal_ne_top).mp heval
    exact (ENNReal.ofReal_eq_ofReal_iff
      (div_nonneg (sideDist_pos hconv hO i).le harea_pos.le)
      (one_div_nonneg.mpr hperim_pos.le)).mp hcancel
  intro i j
  have hi := hweight i; have hj := hweight j
  rw [div_eq_div_iff harea_pos.ne' hperim_pos.ne'] at hi hj
  exact mul_right_cancel₀ hperim_pos.ne' (hi.trans hj.symm)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma inner_edgeVec_signs_of_equal_sideDist {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {poly : Polygon E n} (hconv : poly.IsStrictlyPosConvex o) {O : E}
    (hO : O ∈ interior (poly.hull ℝ)) (i : Fin n)
    (heq_adj : sideDist o poly O i = sideDist o poly O ((finRotate n).symm i)) :
    0 < ⟪O - poly i, poly.edgeVec i⟫ ∧
      ⟪O - poly i, poly.edgeVec ((finRotate n).symm i)⟫ < 0 := by
  let j : Fin n := (finRotate n).symm i
  have hj_rot : finRotate n j = i := (finRotate n).apply_symm_apply i
  have hlen_i : 0 < poly.edgeLength i :=
    (poly.edgeLength_pos_iff i).mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges i)
  have hlen_j : 0 < poly.edgeLength j :=
    (poly.edgeLength_pos_iff j).mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges j)
  have hturn : 0 < o.areaForm (poly.edgeVec j) (poly.edgeVec i) := by
    simpa [hj_rot] using hconv.areaForm_edgeVec_pos j
  have hlin := (o.areaForm_ne_zero_iff_linearIndependent).mp hturn.ne'
  have hfin : Module.finrank ℝ E = 2 := Fact.out
  let B : Basis (Fin 2) ℝ E := Basis.mk hlin (Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card hlin).trans (by rw [Fintype.card_fin, hfin]))).ge
  let a : ℝ := o.areaForm (poly.edgeVec j) (O - poly i) /
    o.areaForm (poly.edgeVec j) (poly.edgeVec i)
  let b : ℝ := o.areaForm (poly.edgeVec i) (O - poly i) /
    o.areaForm (poly.edgeVec j) (poly.edgeVec i)
  have hO_i : 0 < o.areaForm (poly.edgeVec i) (O - poly i) := by
    have := sideDist_pos hconv hO i
    rw [sideDist_def, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    exact pos_of_mul_pos_right this (inv_nonneg.mpr hlen_i.le)
  have hdecomp : O - poly i = a • poly.edgeVec i - b • poly.edgeVec j := by
    suffices hw : (O - poly i) - (a • poly.edgeVec i - b • poly.edgeVec j) = 0 from
      sub_eq_zero.mp hw
    set w := (O - poly i) - (a • poly.edgeVec i - b • poly.edgeVec j)
    have hwi : o.areaForm (poly.edgeVec i) w = 0 := by
      dsimp [w]
      rw [map_sub, map_sub (o.areaForm _) (a • _), map_smul, map_smul, o.areaForm_apply_self,
        smul_zero, zero_sub, sub_neg_eq_add, o.areaForm_swap (poly.edgeVec i) (poly.edgeVec j),
        smul_eq_mul, mul_neg]
      dsimp [b]
      rw [div_mul_cancel₀ _ hturn.ne']
      ring
    have hwj : o.areaForm (poly.edgeVec j) w = 0 := by
      dsimp [w]
      rw [map_sub, map_sub (o.areaForm _) (a • _), map_smul, map_smul, o.areaForm_apply_self,
        smul_zero, sub_zero, smul_eq_mul]
      dsimp [a]
      rw [div_mul_cancel₀ _ hturn.ne']
      ring
    have hw_all : o.areaForm w = 0 := by
      apply B.ext; intro k; fin_cases k <;> simp [B, o.areaForm_swap w, hwj, hwi]
    have hw_rot : o.areaForm w (o.rightAngleRotation w) = 0 := by
      rw [hw_all, LinearMap.zero_apply]
    rw [o.areaForm_rightAngleRotation_right, real_inner_self_eq_norm_sq] at hw_rot
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hw_rot)
  have hratio : a * poly.edgeLength i = b * poly.edgeLength j := by
    have hij := heq_adj
    rw [sideDist_def, sideDist_def, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at hij
    have hsub_j : O - poly j = (O - poly i) + poly.edgeVec j := by
      rw [Polygon.edgeVec_def, vsub_eq_sub, hj_rot]; abel
    rw [hsub_j, map_add, o.areaForm_apply_self, add_zero,
      show o.areaForm (poly.edgeVec i) (O - poly i) =
        b * o.areaForm (poly.edgeVec j) (poly.edgeVec i) from (div_mul_cancel₀ _ hturn.ne').symm,
      show o.areaForm (poly.edgeVec j) (O - poly i) =
        a * o.areaForm (poly.edgeVec j) (poly.edgeVec i) from (div_mul_cancel₀ _ hturn.ne').symm]
      at hij
    have hcancel := mul_right_cancel₀ hturn.ne' (by linarith :
      (poly.edgeLength i)⁻¹ * b * o.areaForm (poly.edgeVec j) (poly.edgeVec i) =
        (poly.edgeLength j)⁻¹ * a * o.areaForm (poly.edgeVec j) (poly.edgeVec i))
    rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff hlen_i.ne' hlen_j.ne'] at hcancel
    linarith
  let c : ℝ := b / poly.edgeLength i
  have hc_pos : 0 < c := div_pos (div_pos hO_i hturn) hlen_i
  let ui : E := (poly.edgeLength i)⁻¹ • poly.edgeVec i
  let uj : E := (poly.edgeLength j)⁻¹ • poly.edgeVec j
  have hui_norm : ‖ui‖ = 1 := by
    dsimp [ui]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlen_i),
      ← poly.edgeLength_eq_norm_edgeVec, inv_mul_cancel₀ hlen_i.ne']
  have huj_norm : ‖uj‖ = 1 := by
    dsimp [uj]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlen_j),
      ← poly.edgeLength_eq_norm_edgeVec, inv_mul_cancel₀ hlen_j.ne']
  have hinner_lt : ⟪uj, ui⟫ < 1 := by
    have hle := real_inner_le_norm uj ui
    rw [huj_norm, hui_norm, mul_one] at hle
    refine lt_of_le_of_ne hle fun heq_in ↦ ?_
    have hnorm_diff : ‖uj - ui‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, huj_norm, hui_norm, heq_in]; ring
    have hui_uj : uj = ui := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_diff))
    have h0 : o.areaForm uj ui = 0 := hui_uj ▸ o.areaForm_apply_self ui
    dsimp [ui, uj] at h0
    rw [map_smul, smul_eq_mul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact inv_ne_zero hlen_i.ne' h1
    · rcases mul_eq_zero.mp h2 with h3 | h4
      · exact inv_ne_zero hlen_j.ne' h3
      · exact hturn.ne' h4
  have hv_ui : poly.edgeVec i = poly.edgeLength i • ui := by
    dsimp [ui]; rw [smul_smul, mul_inv_cancel₀ hlen_i.ne', one_smul]
  have hv_uj : poly.edgeVec j = poly.edgeLength j • uj := by
    dsimp [uj]; rw [smul_smul, mul_inv_cancel₀ hlen_j.ne', one_smul]
  have hdecomp_u : O - poly i =
      (c * poly.edgeLength i * poly.edgeLength j) • (ui - uj) := by
    have ha_eq : a = c * poly.edgeLength j := by
      dsimp [c]; rw [div_mul_eq_mul_div, ← hratio, mul_div_cancel_right₀ _ hlen_i.ne']
    have hb_eq : b = c * poly.edgeLength i := by
      dsimp [c]; rw [div_mul_cancel₀ _ hlen_i.ne']
    have h1 : a • poly.edgeVec i = (c * poly.edgeLength i * poly.edgeLength j) • ui := by
      rw [ha_eq, hv_ui, smul_smul, mul_right_comm c (poly.edgeLength j) (poly.edgeLength i)]
    have h2 : b • poly.edgeVec j = (c * poly.edgeLength i * poly.edgeLength j) • uj := by
      rw [hb_eq, hv_uj, smul_smul]
    rw [hdecomp, h1, h2, smul_sub]
  have hui_inner : ⟪ui, ui⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hui_norm, one_pow]
  have huj_inner : ⟪uj, uj⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, huj_norm, one_pow]
  refine ⟨?_, ?_⟩
  · have hdot : ⟪O - poly i, ui⟫ = c * poly.edgeLength i * poly.edgeLength j * (1 - ⟪uj, ui⟫) := by
      rw [hdecomp_u, inner_smul_left, inner_sub_left, hui_inner]
      simp only [conj_trivial]
    rw [hv_ui, inner_smul_right, hdot]
    exact mul_pos hlen_i (mul_pos (mul_pos (mul_pos hc_pos hlen_i) hlen_j) (sub_pos.mpr hinner_lt))
  · have hdot : ⟪O - poly i, uj⟫ = c * poly.edgeLength i * poly.edgeLength j * (⟪ui, uj⟫ - 1) := by
      rw [hdecomp_u, inner_smul_left, inner_sub_left, huj_inner]
      simp only [conj_trivial]
    change 0 > ⟪O - poly i, poly.edgeVec j⟫
    rw [hv_uj, inner_smul_right, hdot, real_inner_comm]
    exact mul_neg_of_pos_of_neg hlen_j
      (mul_neg_of_pos_of_neg (mul_pos (mul_pos hc_pos hlen_i) hlen_j) (sub_neg.mpr hinner_lt))

/-- **Corollary 2.2 (`\label{cor:tangential}`, part 1)**: `coneMeasure o poly O` equals
`normalizedArclengthMeasure poly` if and only if all perpendicular distances `sideDist o poly O i`
are equal. -/
theorem coneMeasure_eq_normalizedArclengthMeasure_iff
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {poly : Polygon E n}
    (hconv : poly.IsStrictlyPosConvex o) {O : E} (hO : O ∈ interior (poly.hull ℝ)) :
    coneMeasure o poly O = normalizedArclengthMeasure poly ↔
      ∀ i j : Fin n, sideDist o poly O i = sideDist o poly O j :=
  ⟨fun h ↦ (map_dir_coneMeasure_eq_iff_sideDist_eq hconv hO).mp (congrArg _ h),
    coneMeasure_eq_normalizedArclengthMeasure_of_sideDist_eq hconv hO⟩

/-- **Corollary 2.2 (`\label{cor:tangential}`, part 2)**: `coneMeasure o poly O` equals
`normalizedArclengthMeasure poly` if and only if `poly` is tangential with an incircle centered
at `O` touching every side `poly.edgeSet ℝ i`. -/
theorem coneMeasure_eq_normalizedArclengthMeasure_iff_tangential
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {poly : Polygon E n}
    (hconv : poly.IsStrictlyPosConvex o) {O : E} (hO : O ∈ interior (poly.hull ℝ)) :
    coneMeasure o poly O = normalizedArclengthMeasure poly ↔
      ∃ ρ > 0, ∀ i : Fin n, ∃ P ∈ poly.edgeSet ℝ i,
        (⟨O, ρ⟩ : EuclideanGeometry.Sphere E).IsTangentAt P (affineSpan ℝ (poly.edgeSet ℝ i)) := by
  rw [coneMeasure_eq_normalizedArclengthMeasure_iff hconv hO]
  refine ⟨fun hside ↦ ?_, fun ⟨ρ, _, htan⟩ i j ↦ ?_⟩
  · have hn3 : 3 ≤ n := hconv.three_le
    let i₀ : Fin n := ⟨0, by omega⟩
    refine ⟨sideDist o poly O i₀, sideDist_pos hconv hO i₀, fun i ↦ ?_⟩
    have hL : affineSpan ℝ (poly.edgeSet ℝ i) = line[ℝ, poly i, poly (finRotate n i)] :=
      affineSpan_edgeSet_eq poly i
    have hlen_i : 0 < poly.edgeLength i :=
      (poly.edgeLength_pos_iff i).mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges i)
    have hv_i : poly.edgeVec i ≠ 0 := by
      rw [← norm_ne_zero_iff, ← poly.edgeLength_eq_norm_edgeVec]; exact hlen_i.ne'
    have hsq_ne : ‖poly.edgeVec i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_i)
    let t : ℝ := ⟪O - poly i, poly.edgeVec i⟫ / ‖poly.edgeVec i‖ ^ 2
    let P : E := poly i + t • poly.edgeVec i
    have hP_lineMap : AffineMap.lineMap (poly i) (poly (finRotate n i)) t = P := by
      dsimp [P]
      rw [AffineMap.lineMap_apply_module, Polygon.edgeVec_def, vsub_eq_sub]
      module
    have hP_line : P ∈ line[ℝ, poly i, poly (finRotate n i)] :=
      hP_lineMap ▸ AffineMap.lineMap_mem_affineSpan_pair t (poly i) (poly (finRotate n i))
    have hP_space : P ∈ affineSpan ℝ (poly.edgeSet ℝ i) := hL ▸ hP_line
    have ht_inner : ⟪O - poly i, poly.edgeVec i⟫ = t * ‖poly.edgeVec i‖ ^ 2 := by
      dsimp [t]; rw [div_mul_cancel₀ _ hsq_ne]
    have horth : ⟪poly.edgeVec i, O - P⟫ = 0 := by
      have hsplit : O - P = (O - poly i) - t • poly.edgeVec i := by dsimp [P]; abel
      rw [hsplit, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
      exact sub_eq_zero.mpr ht_inner
    have hdist_P : dist O P = sideDist o poly O i₀ := by
      rw [← sideDist_eq_dist_of_inner_eq_zero hconv hO i hP_space horth, hside i i₀]
    have ht_pos : 0 < t := by
      have h1 := (inner_edgeVec_signs_of_equal_sideDist hconv hO i (hside _ _)).1
      rw [ht_inner] at h1
      exact pos_of_mul_pos_left h1 (sq_nonneg _)
    have ht_lt1 : t < 1 := by
      have hrot_conv : poly.rotate.IsStrictlyPosConvex o :=
        (Polygon.isStrictlyPosConvex_rotate_iff o poly).mpr hconv
      have hrot_O : O ∈ interior (poly.rotate.hull ℝ) := by simpa using hO
      have hside_rot : sideDist o poly.rotate O i =
          sideDist o poly.rotate O ((finRotate n).symm i) := by
        simp only [sideDist_def, Polygon.edgeLength_rotate, Polygon.edgeVec_rotate,
          Polygon.rotate_apply, Equiv.apply_symm_apply]
        exact hside (finRotate n i) i
      have h2 := (inner_edgeVec_signs_of_equal_sideDist hrot_conv hrot_O i hside_rot).2
      simp only [Polygon.rotate_apply, Polygon.edgeVec_rotate, Equiv.apply_symm_apply] at h2
      have hsub : O - poly (finRotate n i) = (O - poly i) - poly.edgeVec i := by
        rw [Polygon.edgeVec_def, vsub_eq_sub]; abel
      rw [hsub, inner_sub_left, ht_inner, real_inner_self_eq_norm_sq] at h2
      have hsq_pos : 0 < ‖poly.edgeVec i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_i)
      nlinarith
    refine ⟨P, hP_lineMap ▸ poly.edgePath_mem_edgeSet i ⟨ht_pos.le, ht_lt1.le⟩, ?_⟩
    refine ⟨Metric.mem_sphere.mpr (by rw [dist_comm]; exact hdist_P), hP_space, fun x hx ↦ ?_⟩
    rw [EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left]
    have hdir : (affineSpan ℝ (poly.edgeSet ℝ i)).direction = ℝ ∙ poly.edgeVec i := by
      rw [hL, direction_affineSpan, vectorSpan_pair, ← neg_vsub_eq_vsub_rev, ← Polygon.edgeVec_def]
      ext y
      simp only [Submodule.mem_span_singleton]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨-a, by rw [← ha, neg_smul, smul_neg]⟩,
        fun ⟨a, ha⟩ ↦ ⟨-a, by rw [← ha, neg_smul, smul_neg, neg_neg]⟩⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hdir ▸ AffineSubspace.vsub_mem_direction hx hP_space)
    rw [← hc, vsub_eq_sub, inner_smul_left, starRingEnd_apply, star_trivial,
      ← neg_sub O P, inner_neg_right, horth, neg_zero, mul_zero]
  · obtain ⟨Pi, _, htan_i⟩ := htan i
    obtain ⟨Pj, _, htan_j⟩ := htan j
    have horth_i : ⟪poly.edgeVec i, O - Pi⟫ = 0 := by
      have h1 := htan_i.inner_left_eq_zero_of_mem
        (subset_affineSpan ℝ _ (poly.apply_mem_edgeSet_self ℝ i))
      have h2 := htan_i.inner_left_eq_zero_of_mem
        ((affineSpan_edgeSet_eq poly i).symm ▸
          right_mem_affineSpan_pair ℝ (poly i) (poly (finRotate n i)))
      have hdiff : poly.edgeVec i =
          (poly (finRotate n i) -ᵥ Pi) - (poly i -ᵥ Pi) := by
        rw [Polygon.edgeVec_def, vsub_sub_vsub_cancel_right]
      have hneg : ⟪poly.edgeVec i, Pi -ᵥ O⟫ = 0 := by
        rw [hdiff, inner_sub_left, h2, h1, sub_zero]
      rw [vsub_eq_sub, ← neg_sub O Pi, inner_neg_right, neg_eq_zero] at hneg
      exact hneg
    have horth_j : ⟪poly.edgeVec j, O - Pj⟫ = 0 := by
      have h1 := htan_j.inner_left_eq_zero_of_mem
        (subset_affineSpan ℝ _ (poly.apply_mem_edgeSet_self ℝ j))
      have h2 := htan_j.inner_left_eq_zero_of_mem
        ((affineSpan_edgeSet_eq poly j).symm ▸
          right_mem_affineSpan_pair ℝ (poly j) (poly (finRotate n j)))
      have hdiff : poly.edgeVec j =
          (poly (finRotate n j) -ᵥ Pj) - (poly j -ᵥ Pj) := by
        rw [Polygon.edgeVec_def, vsub_sub_vsub_cancel_right]
      have hneg : ⟪poly.edgeVec j, Pj -ᵥ O⟫ = 0 := by
        rw [hdiff, inner_sub_left, h2, h1, sub_zero]
      rw [vsub_eq_sub, ← neg_sub O Pj, inner_neg_right, neg_eq_zero] at hneg
      exact hneg
    rw [sideDist_eq_dist_of_inner_eq_zero hconv hO i htan_i.mem_space horth_i,
      sideDist_eq_dist_of_inner_eq_zero hconv hO j htan_j.mem_space horth_j,
      dist_comm O Pi, dist_comm O Pj,
      Metric.mem_sphere.mp htan_i.mem_sphere, Metric.mem_sphere.mp htan_j.mem_sphere]

omit [Fact (Module.finrank ℝ E = 2)] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma affineSpan_triangle_edgeSet_eq (t : Affine.Triangle ℝ E) (k : Fin 3) :
    affineSpan ℝ (t.toPolygon.edgeSet ℝ (finRotate 3 k)) =
      affineSpan ℝ (Set.range (t.faceOpposite k).points) := by
  rw [affineSpan_edgeSet_eq, Affine.Simplex.range_faceOpposite_points]
  have hrot0 : finRotate 3 0 = 1 := by decide
  have hrot1 : finRotate 3 1 = 2 := by decide
  have hrot2 : finRotate 3 2 = 0 := by decide
  fin_cases k
  · simp only [t.toPolygon_vertices]
    refine le_antisymm (affineSpan_pair_le_of_mem_of_mem
      (subset_affineSpan ℝ _ ⟨1, by simp, rfl⟩)
      (subset_affineSpan ℝ _ ⟨2, by simp, rfl⟩)) (affineSpan_le.mpr ?_)
    rintro _ ⟨j, hj, rfl⟩; fin_cases j
    · simp at hj
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
  · simp only [t.toPolygon_vertices]
    refine le_antisymm (affineSpan_pair_le_of_mem_of_mem
      (subset_affineSpan ℝ _ ⟨2, by simp, rfl⟩)
      (subset_affineSpan ℝ _ ⟨0, by simp, rfl⟩)) (affineSpan_le.mpr ?_)
    rintro _ ⟨j, hj, rfl⟩; fin_cases j
    · exact right_mem_affineSpan_pair ℝ _ _
    · simp at hj
    · exact left_mem_affineSpan_pair ℝ _ _
  · simp only [t.toPolygon_vertices]
    refine le_antisymm (affineSpan_pair_le_of_mem_of_mem
      (subset_affineSpan ℝ _ ⟨0, by simp, rfl⟩)
      (subset_affineSpan ℝ _ ⟨1, by simp, rfl⟩)) (affineSpan_le.mpr ?_)
    rintro _ ⟨j, hj, rfl⟩; fin_cases j
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
    · simp at hj

/-- **Corollary 2.3 (`\label{cor:incenter}`)**: For an interior point `O` of a positively oriented
triangle `t`, `O` is the incenter of `t` if and only if the direction from `O` to a uniform
interior point has the same law as the direction from `O` to a boundary point chosen uniformly by
arclength. -/
theorem eq_incenter_iff_map_dir_eq
    {o : Orientation ℝ E (Fin 2)} (t : Affine.Triangle ℝ E)
    (ht : 0 < t.toPolygon.signedArea o) {O : E} (hO : O ∈ interior t.closedInterior) :
    O = t.incenter ↔
      MeasureTheory.Measure.map (dir O) (uniformAreaMeasure t.toPolygon) =
        MeasureTheory.Measure.map (dir O) (normalizedArclengthMeasure t.toPolygon) := by
  have hconv : t.toPolygon.IsStrictlyPosConvex o :=
    (t.toPolygon_isStrictlyPosConvex_iff o).mpr ht
  have hO_hull : O ∈ interior (t.toPolygon.hull ℝ) := by
    rwa [t.toPolygon_hull_eq_closedInterior]
  rw [map_dir_uniformAreaMeasure_eq_map_dir_coneMeasure hconv hO_hull,
    map_dir_coneMeasure_eq_iff_sideDist_eq hconv hO_hull]
  have hO_span : O ∈ affineSpan ℝ (Set.range t.points) :=
    t.closedInterior_subset_affineSpan (interior_subset hO)
  obtain ⟨w, hw_sum, hO_comb⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hO_span
  have hsinf_eq : ∀ k : Fin 3, t.signedInfDist k O = sideDist o t.toPolygon O (finRotate 3 k) := by
    intro k
    let i := finRotate 3 k
    have hO_pos : 0 < o.areaForm (t.toPolygon.edgeVec i) (O -ᵥ t.toPolygon i) := by
      rw [hconv.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter] at hO_hull
      exact Polygon.mem_openEdgeHalfPlane_iff.mp (hO_hull i)
    have htk_pos : 0 < o.areaForm (t.toPolygon.edgeVec i) (t.points k -ᵥ t.toPolygon i) := by
      have hk_ne_i : k ≠ i := by fin_cases k <;> decide
      have hk_ne_rot : k ≠ finRotate 3 i := by fin_cases k <;> decide
      exact Polygon.mem_openEdgeHalfPlane_iff.mp
        (hconv.vertex_mem_openEdgeHalfPlane i k hk_ne_i hk_ne_rot)
    have hvsub_sum : O -ᵥ t.toPolygon i = ∑ j : Fin 3, w j • (t.points j -ᵥ t.toPolygon i) := by
      rw [hO_comb, Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
        Finset.univ w t.points hw_sum (t.toPolygon i), vadd_vsub,
        Finset.weightedVSubOfPoint_apply]
    have harea_expand : o.areaForm (t.toPolygon.edgeVec i) (O -ᵥ t.toPolygon i) =
        w k * o.areaForm (t.toPolygon.edgeVec i) (t.points k -ᵥ t.toPolygon i) := by
      rw [hvsub_sum, map_sum]
      have hterm : ∀ j : Fin 3,
          o.areaForm (t.toPolygon.edgeVec i) (w j • (t.points j -ᵥ t.toPolygon i)) =
            if j = k then w k * o.areaForm (t.toPolygon.edgeVec i) (t.points k -ᵥ t.toPolygon i)
            else 0 := by
        intro j
        rw [map_smul, smul_eq_mul]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp only [hjk, ↓reduceIte]
          have hj_edge : j = i ∨ j = finRotate 3 i := by
            clear hO_pos htk_pos hvsub_sum hO_comb hw_sum
            revert k j; decide
          rcases hj_edge with rfl | rfl
          · simp [t.toPolygon_vertices]
          · have hv : t.points (finRotate 3 i) -ᵥ t.toPolygon i = t.toPolygon.edgeVec i := by
              simp [Polygon.edgeVec_def, t.toPolygon_vertices]
            rw [hv, o.areaForm_apply_self, mul_zero]
      simp_rw [hterm]
      simp
    have hwk_pos : 0 < w k := by
      rw [harea_expand] at hO_pos
      exact pos_of_mul_pos_left hO_pos htk_pos.le
    have hspan_eq : affineSpan ℝ (Set.range (t.faceOpposite k).points) =
        affineSpan ℝ (t.toPolygon.edgeSet ℝ i) :=
      (affineSpan_triangle_edgeSet_eq t k).symm
    have hfoot_mem : t.altitudeFoot k ∈ affineSpan ℝ (t.toPolygon.edgeSet ℝ i) :=
      hspan_eq ▸ t.altitudeFoot_mem_affineSpan_faceOpposite k
    have horth_foot : ⟪t.toPolygon.edgeVec i, t.points k - t.altitudeFoot k⟫ = 0 := by
      have hk1 : k ≠ i := by fin_cases k <;> decide
      have hk2 : k ≠ finRotate 3 i := by fin_cases k <;> decide
      have h1 := t.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hk1
      have h2 := t.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hk2
      have hdiff : t.toPolygon.edgeVec i =
          (t.points (finRotate 3 i) -ᵥ t.altitudeFoot k) - (t.points i -ᵥ t.altitudeFoot k) := by
        simp [Polygon.edgeVec_def, t.toPolygon_vertices]
      rw [← vsub_eq_sub, hdiff, inner_sub_left, h2, h1, sub_zero]
    have hfoot_dist : o.areaForm (t.toPolygon.edgeVec i) (t.points k -ᵥ t.toPolygon i) /
        t.toPolygon.edgeLength i = ‖t.points k -ᵥ t.altitudeFoot k‖ := by
      have hlen_ne : t.toPolygon.edgeLength i ≠ 0 :=
        ((t.toPolygon.edgeLength_pos_iff i).mpr
          (hconv.isWeaklyPosConvex.hasNondegenerateEdges i)).ne'
      have harea_k : o.areaForm (t.toPolygon.edgeVec i) (t.points k -ᵥ t.toPolygon i) =
          o.areaForm (t.toPolygon.edgeVec i) (t.points k - t.altitudeFoot k) := by
        have hdir : (affineSpan ℝ (t.toPolygon.edgeSet ℝ i)).direction =
            ℝ ∙ t.toPolygon.edgeVec i := by
          rw [affineSpan_edgeSet_eq, direction_affineSpan, vectorSpan_pair, ← neg_vsub_eq_vsub_rev,
            ← Polygon.edgeVec_def]
          ext y
          simp only [Submodule.mem_span_singleton]
          exact ⟨fun ⟨a, ha⟩ ↦ ⟨-a, by rw [← ha, neg_smul, smul_neg]⟩,
            fun ⟨a, ha⟩ ↦ ⟨-a, by rw [← ha, neg_smul, smul_neg, neg_neg]⟩⟩
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          (hdir ▸ AffineSubspace.vsub_mem_direction hfoot_mem
            (subset_affineSpan ℝ _ (t.toPolygon.apply_mem_edgeSet_self ℝ i)))
        have hsplit : t.points k -ᵥ t.toPolygon i =
            (t.points k - t.altitudeFoot k) + (t.altitudeFoot k -ᵥ t.toPolygon i) := by
          rw [vsub_eq_sub, vsub_eq_sub]; abel
        rw [hsplit, map_add, ← hc, map_smul, o.areaForm_apply_self, smul_zero, add_zero]
      have hlag := o.inner_mul_inner_add_areaForm_mul_areaForm (t.toPolygon.edgeVec i)
        (t.points k - t.altitudeFoot k) (t.points k - t.altitudeFoot k)
      rw [horth_foot, zero_mul, zero_add, real_inner_self_eq_norm_sq] at hlag
      have hlen_eq : t.toPolygon.edgeLength i = ‖t.toPolygon.edgeVec i‖ :=
        t.toPolygon.edgeLength_eq_norm_edgeVec i
      have hsq : (o.areaForm (t.toPolygon.edgeVec i) (t.points k -ᵥ t.toPolygon i) /
          t.toPolygon.edgeLength i) ^ 2 = ‖t.points k -ᵥ t.altitudeFoot k‖ ^ 2 := by
        rw [harea_k, div_pow,
          show (o.areaForm (t.toPolygon.edgeVec i) (t.points k - t.altitudeFoot k)) ^ 2 =
            o.areaForm (t.toPolygon.edgeVec i) (t.points k - t.altitudeFoot k) *
              o.areaForm (t.toPolygon.edgeVec i) (t.points k - t.altitudeFoot k) from sq _,
          hlag, hlen_eq, mul_div_cancel_left₀ _ (pow_ne_zero 2 (hlen_eq ▸ hlen_ne)), vsub_eq_sub]
      have hnonneg : 0 ≤ o.areaForm (t.toPolygon.edgeVec i) (t.points k -ᵥ t.toPolygon i) /
          t.toPolygon.edgeLength i :=
        div_nonneg htk_pos.le (t.toPolygon.edgeLength_nonneg i)
      exact (sq_eq_sq₀ hnonneg (norm_nonneg _)).mp hsq
    calc
      t.signedInfDist k O
          = w k * ‖t.points k -ᵥ t.altitudeFoot k‖ := by
            rw [hO_comb, t.signedInfDist_affineCombination k hw_sum]
            rfl
      _ = w k * (o.areaForm (t.toPolygon.edgeVec i) (t.points k -ᵥ t.toPolygon i) /
            t.toPolygon.edgeLength i) := by
            rw [hfoot_dist]
      _ = (t.toPolygon.edgeLength i)⁻¹ *
            o.areaForm (t.toPolygon.edgeVec i) (O -ᵥ t.toPolygon i) := by
            rw [harea_expand]; ring
      _ = sideDist o t.toPolygon O i := by
            rw [sideDist_def, map_smul, LinearMap.smul_apply, smul_eq_mul, vsub_eq_sub]
  rw [← t.exists_forall_signedInfDist_eq_iff_eq_incenter hO_span]
  simp_rw [hsinf_eq]
  refine ⟨fun ⟨r, hr⟩ i j ↦ ?_, fun hside ↦ ⟨sideDist o t.toPolygon O 0, fun k ↦ hside _ 0⟩⟩
  rw [← (finRotate 3).apply_symm_apply i, ← (finRotate 3).apply_symm_apply j, hr, hr]

/-- **Corollary 2.4 (`\label{cor:multi}`, part 1)**: For any `m : ℕ`, `m` independent uniform
interior points of `poly` induce the same joint law of directions from `O` as `m` independent
boundary points distributed according to `coneMeasure o poly O`. -/
theorem map_pi_dir_uniformAreaMeasure_eq
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {poly : Polygon E n}
    (hconv : poly.IsStrictlyPosConvex o) {O : E} (hO : O ∈ interior (poly.hull ℝ)) (m : ℕ) :
    MeasureTheory.Measure.map (fun p : Fin m → E ↦ fun j ↦ dir O (p j))
        (MeasureTheory.Measure.pi (fun _ : Fin m ↦ uniformAreaMeasure poly)) =
      MeasureTheory.Measure.map (fun x : Fin m → E ↦ fun j ↦ dir O (x j))
        (MeasureTheory.Measure.pi (fun _ : Fin m ↦ coneMeasure o poly O)) := by
  have : IsProbabilityMeasure (uniformAreaMeasure poly) :=
    isProbabilityMeasure_uniformAreaMeasure hconv
  have : IsProbabilityMeasure (coneMeasure o poly O) :=
    isProbabilityMeasure_coneMeasure hconv hO
  have : IsProbabilityMeasure ((uniformAreaMeasure poly).map (dir O)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_dir O).aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure ((coneMeasure o poly O).map (dir O)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_dir O).aemeasurable).mpr ‹_›
  rw [Measure.pi_map_pi (fun _ ↦ (measurable_dir O).aemeasurable),
    Measure.pi_map_pi (fun _ ↦ (measurable_dir O).aemeasurable),
    map_dir_uniformAreaMeasure_eq_map_dir_coneMeasure hconv hO]

/-- **Corollary 2.4 (`\label{cor:multi}`, part 2)**: When all perpendicular distances
`sideDist o poly O i` are equal (i.e., `poly` is tangential with incircle centered at `O`), the
independent boundary points in Corollary 2.4 may be chosen uniformly by arclength. -/
theorem map_pi_dir_uniformAreaMeasure_eq_normalizedArclengthMeasure
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {poly : Polygon E n}
    (hconv : poly.IsStrictlyPosConvex o) {O : E} (hO : O ∈ interior (poly.hull ℝ))
    (hside : ∀ i j : Fin n, sideDist o poly O i = sideDist o poly O j) (m : ℕ) :
    MeasureTheory.Measure.map (fun p : Fin m → E ↦ fun j ↦ dir O (p j))
        (MeasureTheory.Measure.pi (fun _ : Fin m ↦ uniformAreaMeasure poly)) =
      MeasureTheory.Measure.map (fun x : Fin m → E ↦ fun j ↦ dir O (x j))
        (MeasureTheory.Measure.pi (fun _ : Fin m ↦ normalizedArclengthMeasure poly)) := by
  rw [map_pi_dir_uniformAreaMeasure_eq hconv hO m,
    (coneMeasure_eq_normalizedArclengthMeasure_iff hconv hO).mpr hside]

end Corollaries

end Papers.arxiv_2608_27491
