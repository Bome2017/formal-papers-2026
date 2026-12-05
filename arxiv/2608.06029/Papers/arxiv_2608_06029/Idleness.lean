module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia,
   "Ollivier--Ricci Idleness Functions and Edge-Connectivity of Hypergraphs"
   (arXiv metadata title: "Lin--Lu--Yau Curvature and Edge-Connectivity of Hypergraphs"),
   arXiv:2608.06029, https://arxiv.org/abs/2608.06029.
   Original paper copyright (c) 2026 Qing Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2608_06029.HypergraphIdleness
public import Papers.arxiv_2608_06029.GraphIdlenessBridge
public import Papers.arxiv_2608_06029.GraphIdlenessIntervals

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff

/-!
# Uniform-Linear Two-Section Reduction and ORCHID Random-Walk Comparison

Completes Section 3 by identifying the `α`-lazy equal-edges Ollivier--Ricci curvature and
Lin--Lu--Yau curvature of any locally finite `r`-uniform linear hypergraph with those of its
`2`-section `twoSection H`, deducing the refined endpoint linearity intervals and `2`-piece
equal-degree collapse, and comparing the equal-nodes (EN), equal-edges (EE), and weighted-edges
(WE) ORCHID random-walk curvatures.

## Main declarations

- `Papers.arxiv_2608_06029.eeStepProb_eq_twoSection_of_isUniform_isLinear`,
  `Papers.arxiv_2608_06029.ollivierRicci_eq_twoSection_of_isUniform_isLinear`,
  `Papers.arxiv_2608_06029.linLuYauCurvature_eq_twoSection_of_isUniform_isLinear`:
  identification of step probabilities, `α`-lazy Ollivier--Ricci curvature, and Lin--Lu--Yau
  curvature with `twoSection H` on `r`-uniform linear hypergraphs.
- `Papers.arxiv_2608_06029.ollivierRicci_isAffineOn_low_of_isUniform_isLinear`,
  `Papers.arxiv_2608_06029.ollivierRicci_isAffineOn_high_of_isUniform_isLinear`,
  `Papers.arxiv_2608_06029.ollivierRicci_isPiecewiseAffineOnIcc_two_of_degree_eq`:
  refined endpoint linearity intervals and equal-degree `2`-piece collapse on `r`-uniform linear
  hypergraphs.
- `Papers.arxiv_2608_06029.enStepProb_eq_eeStepProb_of_isUniform_isLinear`,
  `Papers.arxiv_2608_06029.walkOllivierRicci_en_eq_ee_of_isUniform_isLinear`,
  `Papers.arxiv_2608_06029.walkOllivierRicci_we_eq_ee_of_isUniform`,
  `Papers.arxiv_2608_06029.walkLinLuYau_en_eq_ee_of_isUniform_isLinear`,
  `Papers.arxiv_2608_06029.walkLinLuYau_we_eq_ee_of_isUniform`,
  `Papers.arxiv_2608_06029.walkLinLuYau_ge_div_one_sub`: ORCHID walk coincidences and
  concavity-based Lin--Lu--Yau lower bound.

## Source correspondence

- `\\label{cor:uniform-linear-idleness}`, `\\label{eq:2section-curvature}`:
  `ollivierRicci_eq_twoSection_of_isUniform_isLinear`,
  `linLuYauCurvature_eq_twoSection_of_isUniform_isLinear`,
  `ollivierRicci_isAffineOn_low_of_isUniform_isLinear`,
  `ollivierRicci_isAffineOn_high_of_isUniform_isLinear`,
  `ollivierRicci_isPiecewiseAffineOnIcc_two_of_degree_eq`.
- `\\label{subsec:other-walks}` (model coincidences and sign consequences):
  `enStepProb_eq_eeStepProb_of_isUniform_isLinear`,
  `walkOllivierRicci_en_eq_ee_of_isUniform_isLinear`,
  `walkOllivierRicci_we_eq_ee_of_isUniform`, `walkLinLuYau_en_eq_ee_of_isUniform_isLinear`,
  `walkLinLuYau_we_eq_ee_of_isUniform`, `walkLinLuYau_ge_div_one_sub`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Hypergraph ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2608_06029

section UniformLinearTwoSection

variable {V : Type*}

/-- On an `r`-uniform linear hypergraph, `eeStepProb H x z` equals
`(((r - 1) * H.degree x : ℕ) : ℝ)⁻¹` when `HAdj H x z` holds and `0` otherwise. -/
theorem eeStepProb_eq_twoSection_of_isUniform_isLinear {H : Hypergraph V} {r : ℕ}
    (hu : H.IsUniform r) (hlin : H.IsLinear) (x z : V) :
    eeStepProb H x z =
      let _ := Classical.propDecidable
      if HAdj H x z then (((r - 1) * H.degree x : ℕ) : ℝ)⁻¹ else 0 := by
  classical
  rw [eeStepProb_def]
  dsimp only
  by_cases hadj : HAdj H x z
  · rw [ite_eq_left hadj, ite_eq_left hadj]
    obtain ⟨e, ⟨heE, hxe, hze⟩, huniq⟩ := hadj.existsUnique_edge_of_isLinear hlin
    have hset : {f ∈ E(H) | x ∈ f ∧ z ∈ f} = {e} := by
      ext f; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hf ↦ huniq f hf, fun hf ↦ hf ▸ ⟨heE, hxe, hze⟩⟩
    rw [hset, finsum_mem_singleton, hu.ncard_eq heE]
    push_cast
    ring
  · rw [ite_eq_right hadj, ite_eq_right hadj]

/-- On a locally finite `r`-uniform linear hypergraph, the `α`-lazy EE Ollivier--Ricci
curvature agrees with the `α`-lazy Ollivier--Ricci curvature of `twoSection H` for all
`α ∈ Set.Icc 0 1` and adjacent vertices `HAdj H x y`. -/
theorem ollivierRicci_eq_twoSection_of_isUniform_isLinear {H : Hypergraph V} {r : ℕ}
    (hLF : IsLocallyFinite H) (hu : H.IsUniform r) (hlin : H.IsLinear)
    {x y : V} (hxy : HAdj H x y) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    let _ := twoSectionLocallyFinite hLF
      (isFiniteLoopless_of_isUniform hu (hxy.two_le_of_isUniform hu))
    ollivierRicci H α x y =
      graphLazyOllivierRicci (twoSection H) α ⟨x, hxy.mem_left⟩ ⟨y, hxy.mem_right⟩ := by
  classical
  have hr2 : 2 ≤ r := hxy.two_le_of_isUniform hu
  have hFL := isFiniteLoopless_of_isUniform hu hr2
  let _ := twoSectionLocallyFinite hLF hFL
  have hP := isNeighborStepKernel_eeStepProb hLF hFL
  have hmap_W : TauCeti.wassersteinEDist 1
      (graphLazyMeasure (twoSection H) α ⟨x, hxy.mem_left⟩)
      (graphLazyMeasure (twoSection H) α ⟨y, hxy.mem_right⟩) =
      wassersteinEDist1 H (lazyEEMeasure H α x) (lazyEEMeasure H α y) := by
    let φ : HypergraphMetric H → SimpleGraph.WithGraphMetric (twoSection H) :=
      fun z ↦ SimpleGraph.toGraphMetric (twoSection H) (ofHypergraphMetric H z)
    have hmap : ∀ {u : V} (hu_mem : u ∈ V(H)) (hniso : ¬ H.IsIsolated u)
        (hdeg_pos : 0 < (twoSection H).degree ⟨u, hu_mem⟩),
        (lazyEEMeasure H α u).map φ = graphLazyMeasure (twoSection H) α ⟨u, hu_mem⟩ := by
      intro u hu_mem hniso hdeg_pos
      have _ := isProbabilityMeasure_lazyWalkMeasure hLF hFL hP hα hu_mem hniso
      let μ₁ := (lazyEEMeasure H α u).map φ
      let μ₂ := graphLazyMeasure (twoSection H) α ⟨u, hu_mem⟩
      have hdeg_eq : (twoSection H).degree ⟨u, hu_mem⟩ = (r - 1) * H.degree u := by
        rw [twoSection_degree_eq_ncard_neighborSet, ncard_neighborSet_eq_mul hLF hu hlin]
      have hsingleton : ∀ z : V(H),
          μ₁ {SimpleGraph.toGraphMetric (twoSection H) z} =
            μ₂ {SimpleGraph.toGraphMetric (twoSection H) z} := fun z ↦ by
        dsimp only [μ₁, μ₂]
        rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton _),
          graphLazyMeasure_singleton (twoSection H) hα hdeg_pos z]
        have hpre : φ ⁻¹' {SimpleGraph.toGraphMetric (twoSection H) z} =
            {toHypergraphMetric H z} := by
          ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, φ]
          constructor
          · intro hw
            exact (ofHypergraphMetric H).injective
              ((SimpleGraph.toGraphMetric (twoSection H)).injective hw)
          · intro hw; rw [hw, ofHypergraphMetric_toHypergraphMetric]
        rw [hpre, lazyEEMeasure_def, lazyWalkMeasure_singleton, lazyStepWeight_def,
          eeStepProb_eq_twoSection_of_isUniform_isLinear hu hlin, hdeg_eq]
        dsimp only
        by_cases hzu : z = ⟨u, hu_mem⟩
        · have hzu1 : z.1 = u := congrArg Subtype.val hzu
          rw [ite_eq_left hzu1, ite_eq_left hzu]
        · have hzu1 : z.1 ≠ u := fun h ↦ hzu (Subtype.ext h)
          by_cases hadj : HAdj H u z.1
          · have hadj2 : (twoSection H).Adj ⟨u, hu_mem⟩ z := twoSection_adj.mpr hadj
            rw [ite_eq_right hzu1, ite_eq_left hadj, ite_eq_right hzu, ite_eq_left hadj2,
              div_eq_mul_inv]
          · have hadj2 : ¬ (twoSection H).Adj ⟨u, hu_mem⟩ z := by rwa [twoSection_adj]
            rw [ite_eq_right hzu1, ite_eq_right hadj, ite_eq_right hzu, ite_eq_right hadj2,
              mul_zero]
      let S : Finset (SimpleGraph.WithGraphMetric (twoSection H)) :=
        (closedBallFinset hLF hFL ⟨u, hu_mem⟩).image (SimpleGraph.toGraphMetric (twoSection H))
      have hsupp₁ : μ₁ (S : Set (SimpleGraph.WithGraphMetric (twoSection H)))ᶜ = 0 := by
        dsimp only [μ₁]
        rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.compl (Finset.measurableSet _))]
        obtain ⟨_, hsupp, _⟩ := hP u hu_mem hniso
        obtain ⟨B, _, _, hmemB, hmeas⟩ := lazyWalkMeasure_eq_finset_sum hLF hFL hsupp α hu_mem
        have happly : ∀ (s : Finset V(H)) (μ : V(H) → Measure (HypergraphMetric H))
            (t : Set (HypergraphMetric H)), (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
          intro s μ t; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        rw [lazyEEMeasure_def, hmeas, happly]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases h0 : lazyStepWeight (eeStepProb H) α u z.1 = 0
        · simp [h0]
        · have hz_cb : z ∈ closedBallFinset hLF hFL ⟨u, hu_mem⟩ := by
            by_cases hzu : z.1 = u
            · exact (mem_closedBallFinset_iff hLF hFL ⟨u, hu_mem⟩ z).mpr
                (Or.inl (Subtype.ext hzu))
            · rw [lazyStepWeight_def] at h0; dsimp only at h0; rw [ite_eq_right hzu] at h0
              exact (mem_closedBallFinset_iff hLF hFL ⟨u, hu_mem⟩ z).mpr
                (Or.inr (hsupp z.1 (right_ne_zero_of_mul h0)))
          have hzS : φ (toHypergraphMetric H z) ∈ (S : Set _) :=
            Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, hz_cb, rfl⟩)
          simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.mem_preimage, hzS]
      have hsupp₂ : μ₂ (S : Set (SimpleGraph.WithGraphMetric (twoSection H)))ᶜ = 0 := by
        dsimp only [μ₂]
        rw [graphLazyMeasure_def, SimpleGraph.neighborUniformMeasure_def]
        simp only [add_apply, smul_apply, smul_eq_mul]
        have huS : SimpleGraph.toGraphMetric (twoSection H) ⟨u, hu_mem⟩ ∈ S :=
          Finset.mem_image.mpr ⟨⟨u, hu_mem⟩,
            (mem_closedBallFinset_iff hLF hFL ⟨u, hu_mem⟩ ⟨u, hu_mem⟩).mpr (Or.inl rfl), rfl⟩
        have hdir : Measure.dirac (SimpleGraph.toGraphMetric (twoSection H) ⟨u, hu_mem⟩)
            (S : Set (SimpleGraph.WithGraphMetric (twoSection H)))ᶜ = 0 := by
          rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
            Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Finset.mem_coe.mpr huS))]
        have hsum : (∑ w ∈ (twoSection H).neighborFinset ⟨u, hu_mem⟩,
            Measure.dirac (SimpleGraph.toGraphMetric (twoSection H) w))
            (S : Set (SimpleGraph.WithGraphMetric (twoSection H)))ᶜ = 0 := by
          have happly : ∀ s : Finset V(H),
              ∀ μ : V(H) → Measure (SimpleGraph.WithGraphMetric (twoSection H)),
              ∀ t : Set (SimpleGraph.WithGraphMetric (twoSection H)),
              (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
            intro s μ t; induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => simp [Finset.sum_insert ha, ih]
          rw [happly]
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          have hw_adj : HAdj H u w.1 :=
            twoSection_adj.mp (((twoSection H).mem_neighborFinset ⟨u, hu_mem⟩ w).mp hw)
          have hwS : SimpleGraph.toGraphMetric (twoSection H) w ∈ S :=
            Finset.mem_image.mpr ⟨w, (mem_closedBallFinset_iff hLF hFL ⟨u, hu_mem⟩ w).mpr
              (Or.inr hw_adj), rfl⟩
          rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
            Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Finset.mem_coe.mpr hwS))]
        rw [hdir, hsum]
        simp
      ext t _
      rw [measure_eq_sum_singletons_of_compl_finset μ₁ S hsupp₁ t,
        measure_eq_sum_singletons_of_compl_finset μ₂ S hsupp₂ t]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hs
      by_cases hmem : SimpleGraph.toGraphMetric (twoSection H) z ∈ t
      · rw [ite_eq_left hmem, ite_eq_left hmem, hsingleton z]
      · rw [ite_eq_right hmem, ite_eq_right hmem]
    have hxy2 : (twoSection H).Adj ⟨x, hxy.mem_left⟩ ⟨y, hxy.mem_right⟩ := twoSection_adj.mpr hxy
    have hdeg_x : 0 < (twoSection H).degree ⟨x, hxy.mem_left⟩ :=
      (twoSection H).degree_pos_of_adj hxy2
    have hdeg_y : 0 < (twoSection H).degree ⟨y, hxy.mem_right⟩ :=
      (twoSection H).degree_pos_of_adj hxy2.symm
    have hm : MeasurableEmbedding φ :=
      { injective := fun a b hab ↦
          (ofHypergraphMetric H).injective
            ((SimpleGraph.toGraphMetric (twoSection H)).injective hab)
        measurable := Measurable.of_discrete
        measurableSet_image' := fun _ _ ↦ MeasurableSet.of_discrete }
    have hiso : Isometry φ := fun a b ↦ by
      dsimp only [φ]
      rw [SimpleGraph.edist_withGraphMetric, SimpleGraph.ofGraphMetric_toGraphMetric,
        SimpleGraph.ofGraphMetric_toGraphMetric,
        ← toHypergraphMetric_ofHypergraphMetric H a,
        ← toHypergraphMetric_ofHypergraphMetric H b,
        edist_toHypergraphMetric, twoSection_edist]
      simp
    rw [← hmap hxy.mem_left hxy.not_isIsolated_left hdeg_x,
      ← hmap hxy.mem_right hxy.symm.not_isIsolated_left hdeg_y,
      TauCeti.wassersteinEDist_map_eq hm hiso, wassersteinEDist1_def]
  dsimp only
  rw [ollivierRicci_of_hAdj α hxy, graphLazyOllivierRicci_def, wassersteinDist1_def, hmap_W,
    SimpleGraph.dist_eq_one_iff_adj.mpr (twoSection_adj.mpr hxy), Nat.cast_one, div_one]

/-- On a locally finite `r`-uniform linear hypergraph, the Lin--Lu--Yau curvature agrees with
that of `twoSection H` across every adjacent pair `HAdj H x y`. -/
theorem linLuYauCurvature_eq_twoSection_of_isUniform_isLinear {H : Hypergraph V} {r : ℕ}
    (hLF : IsLocallyFinite H) (hu : H.IsUniform r) (hlin : H.IsLinear)
    {x y : V} (hxy : HAdj H x y) :
    let _ := twoSectionLocallyFinite hLF
      (isFiniteLoopless_of_isUniform hu (hxy.two_le_of_isUniform hu))
    linLuYauCurvature H x y =
      (twoSection H).linLuYauRicci ⟨x, hxy.mem_left⟩ ⟨y, hxy.mem_right⟩ := by
  have hr2 : 2 ≤ r := hxy.two_le_of_isUniform hu
  have hFL := isFiniteLoopless_of_isUniform hu hr2
  let _ := twoSectionLocallyFinite hLF hFL
  have hlim : linLuYauCurvature H x y =
      graphLazyLinLuYau (twoSection H) ⟨x, hxy.mem_left⟩ ⟨y, hxy.mem_right⟩ := by
    have htend : Tendsto (fun α : ℝ ↦
        ollivierRicci H α x y / (1 - α)) (nhdsWithin 1 (Set.Iio 1))
        (𝓝 (linLuYauCurvature H x y)) := by
      have hev : ∀ᶠ α in nhdsWithin (1 : ℝ) (Set.Iio 1),
          ollivierRicci H α x y / (1 - α) = linLuYauCurvature H x y := by
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with α hα
        exact (linLuYauCurvature_eq_div_one_sub hLF hFL hxy ⟨hα.1.le, hα.2⟩).symm
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have hev2 : ∀ᶠ α in nhdsWithin (1 : ℝ) (Set.Iio 1),
        ollivierRicci H α x y / (1 - α) =
          graphLazyOllivierRicci (twoSection H) α ⟨x, hxy.mem_left⟩ ⟨y, hxy.mem_right⟩ /
            (1 - α) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with α hα
      rw [ollivierRicci_eq_twoSection_of_isUniform_isLinear hLF hu hlin hxy ⟨hα.1.le, hα.2.le⟩]
    rw [graphLazyLinLuYau_def]
    exact (htend.congr' hev2).limUnder_eq.symm
  rw [hlim, graphLazyLinLuYau_eq_linLuYauRicci (twoSection H) (twoSection_adj.mpr hxy)]

/-- Low-idleness linearity interval on a locally finite `r`-uniform linear hypergraph:
`α ↦ ollivierRicci H α x y` is affine on
`[0, 1 / (Nat.lcm (H.degree x) (H.degree y) * (r - 1) + 1)]`. -/
theorem ollivierRicci_isAffineOn_low_of_isUniform_isLinear {H : Hypergraph V} {r : ℕ}
    (hLF : IsLocallyFinite H) (hu : H.IsUniform r) (hlin : H.IsLinear)
    {x y : V} (hxy : HAdj H x y) :
    IsAffineOn
      (Set.Icc 0 (1 / ((Nat.lcm (H.degree x) (H.degree y) * (r - 1) : ℕ) + 1 : ℝ)))
      (fun α ↦ ollivierRicci H α x y) := by
  have hr2 : 2 ≤ r := hxy.two_le_of_isUniform hu
  have hFL := isFiniteLoopless_of_isUniform hu hr2
  let _ := twoSectionLocallyFinite hLF hFL
  have hxy2 : (twoSection H).Adj ⟨x, hxy.mem_left⟩ ⟨y, hxy.mem_right⟩ := twoSection_adj.mpr hxy
  have hlow := graphLazyOllivierRicci_isAffineOn_low (twoSection H) hxy2
  have hdx : (twoSection H).degree ⟨x, hxy.mem_left⟩ = (r - 1) * H.degree x := by
    rw [twoSection_degree_eq_ncard_neighborSet, ncard_neighborSet_eq_mul hLF hu hlin]
  have hdy : (twoSection H).degree ⟨y, hxy.mem_right⟩ = (r - 1) * H.degree y := by
    rw [twoSection_degree_eq_ncard_neighborSet, ncard_neighborSet_eq_mul hLF hu hlin]
  have hlcm : Nat.lcm ((twoSection H).degree ⟨x, hxy.mem_left⟩)
      ((twoSection H).degree ⟨y, hxy.mem_right⟩) = Nat.lcm (H.degree x) (H.degree y) * (r - 1) := by
    rw [hdx, hdy, mul_comm (r - 1), mul_comm (r - 1), Nat.lcm_mul_right]
  rw [hlcm] at hlow
  obtain ⟨m, c, hmc⟩ := hlow
  refine ⟨m, c, fun α hα ↦ ?_⟩
  have hle1 : (1 : ℝ) / ((Nat.lcm (H.degree x) (H.degree y) * (r - 1) : ℕ) + 1 : ℝ) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    linarith [show (0 : ℝ) ≤ (Nat.lcm (H.degree x) (H.degree y) * (r - 1) : ℕ) from
      Nat.cast_nonneg _]
  have hα01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1, hα.2.trans hle1⟩
  dsimp only
  rw [ollivierRicci_eq_twoSection_of_isUniform_isLinear hLF hu hlin hxy hα01]
  simpa using hmc α (by simpa using hα)

/-- High-idleness linearity interval on a locally finite `r`-uniform linear hypergraph:
`α ↦ ollivierRicci H α x y` is affine on
`[1 / (max (H.degree x) (H.degree y) * (r - 1) + 1), 1]`. -/
theorem ollivierRicci_isAffineOn_high_of_isUniform_isLinear {H : Hypergraph V} {r : ℕ}
    (hLF : IsLocallyFinite H) (hu : H.IsUniform r) (hlin : H.IsLinear)
    {x y : V} (hxy : HAdj H x y) :
    IsAffineOn
      (Set.Icc (1 / ((max (H.degree x) (H.degree y) * (r - 1) : ℕ) + 1 : ℝ)) 1)
      (fun α ↦ ollivierRicci H α x y) := by
  have hr2 : 2 ≤ r := hxy.two_le_of_isUniform hu
  have hFL := isFiniteLoopless_of_isUniform hu hr2
  let _ := twoSectionLocallyFinite hLF hFL
  have hxy2 : (twoSection H).Adj ⟨x, hxy.mem_left⟩ ⟨y, hxy.mem_right⟩ := twoSection_adj.mpr hxy
  have hhigh := graphLazyOllivierRicci_isAffineOn_high (twoSection H) hxy2
  have hdx : (twoSection H).degree ⟨x, hxy.mem_left⟩ = (r - 1) * H.degree x := by
    rw [twoSection_degree_eq_ncard_neighborSet, ncard_neighborSet_eq_mul hLF hu hlin]
  have hdy : (twoSection H).degree ⟨y, hxy.mem_right⟩ = (r - 1) * H.degree y := by
    rw [twoSection_degree_eq_ncard_neighborSet, ncard_neighborSet_eq_mul hLF hu hlin]
  have hmax : max ((twoSection H).degree ⟨x, hxy.mem_left⟩)
      ((twoSection H).degree ⟨y, hxy.mem_right⟩) = max (H.degree x) (H.degree y) * (r - 1) := by
    rw [hdx, hdy, mul_comm (r - 1), mul_comm (r - 1)]
    rcases le_total (H.degree x) (H.degree y) with hle | hle
    · rw [max_eq_right hle, max_eq_right (Nat.mul_le_mul_right (r - 1) hle)]
    · rw [max_eq_left hle, max_eq_left (Nat.mul_le_mul_right (r - 1) hle)]
  rw [hmax] at hhigh
  obtain ⟨m, c, hmc⟩ := hhigh
  refine ⟨m, c, fun α hα ↦ ?_⟩
  have hge0 : (0 : ℝ) ≤ 1 / ((max (H.degree x) (H.degree y) * (r - 1) : ℕ) + 1 : ℝ) := by positivity
  have hα01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hge0.trans hα.1, hα.2⟩
  dsimp only
  rw [ollivierRicci_eq_twoSection_of_isUniform_isLinear hLF hu hlin hxy hα01]
  simpa using hmc α (by simpa using hα)

/-- Equal-degree two-piece collapse on a locally finite `r`-uniform linear hypergraph: if
`H.degree x = H.degree y`, then `α ↦ ollivierRicci H α x y` has at most `2` affine pieces on
`[0, 1]`. -/
theorem ollivierRicci_isPiecewiseAffineOnIcc_two_of_degree_eq {H : Hypergraph V} {r : ℕ}
    (hLF : IsLocallyFinite H) (hu : H.IsUniform r) (hlin : H.IsLinear)
    {x y : V} (hxy : HAdj H x y) (hdeg : H.degree x = H.degree y) :
    IsPiecewiseAffineOnIcc 2 0 1 (fun α ↦ ollivierRicci H α x y) := by
  let t : ℝ := 1 / ((H.degree x * (r - 1) : ℕ) + 1 : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    linarith [show (0 : ℝ) ≤ (H.degree x * (r - 1) : ℕ) from Nat.cast_nonneg _]
  have hlow := ollivierRicci_isAffineOn_low_of_isUniform_isLinear hLF hu hlin hxy
  have hhigh := ollivierRicci_isAffineOn_high_of_isUniform_isLinear hLF hu hlin hxy
  rw [hdeg, Nat.lcm_self] at hlow
  rw [hdeg, max_self] at hhigh
  refine ⟨![0, t, 1], rfl, rfl, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  · intro i; fin_cases i
    · simpa [t, hdeg] using hlow
    · simpa [t, hdeg] using hhigh

end UniformLinearTwoSection

section ORCHIDWalkComparison

variable {V : Type*}

/-- On a locally finite `r`-uniform linear hypergraph, `enStepProb` coincides with `eeStepProb`. -/
theorem enStepProb_eq_eeStepProb_of_isUniform_isLinear {H : Hypergraph V} {r : ℕ}
    (hLF : IsLocallyFinite H) (hu : H.IsUniform r) (hlin : H.IsLinear) (x z : V) :
    enStepProb H x z = eeStepProb H x z := by
  classical
  rw [enStepProb_def, eeStepProb_eq_twoSection_of_isUniform_isLinear hu hlin]
  rw [ncard_neighborSet_eq_mul hLF hu hlin]

/-- On a locally finite `r`-uniform linear hypergraph, the lazy equal-nodes measure
`lazyENMeasure` coincides with the lazy equal-edges measure `lazyEEMeasure`. -/
theorem lazyENMeasure_eq_lazyEEMeasure_of_isUniform_isLinear {H : Hypergraph V} {r : ℕ}
    (hLF : IsLocallyFinite H) (hu : H.IsUniform r) (hlin : H.IsLinear)
    (α : ℝ) (x : V) : lazyENMeasure H α x = lazyEEMeasure H α x := by
  have hP : enStepProb H x = eeStepProb H x :=
    funext fun z ↦ enStepProb_eq_eeStepProb_of_isUniform_isLinear hLF hu hlin x z
  simp [lazyENMeasure_def, lazyEEMeasure_def, lazyWalkMeasure_def, lazyStepWeight_def, hP]

/-- On a locally finite `r`-uniform hypergraph, the lazy weighted-edges measure
`lazyWEMeasure` coincides with the lazy equal-edges measure `lazyEEMeasure`. -/
theorem lazyWEMeasure_eq_lazyEEMeasure_of_isUniform {H : Hypergraph V} {r : ℕ}
    (hLF : IsLocallyFinite H) (hu : H.IsUniform r) (α : ℝ) (x : V) :
    lazyWEMeasure H α x = lazyEEMeasure H α x := by
  have hP : weStepProb H x = eeStepProb H x :=
    funext fun z ↦ (eeStepProb_eq_weStepProb_of_isUniform hLF hu x z).symm
  simp [lazyWEMeasure_def, lazyEEMeasure_def, lazyWalkMeasure_def, lazyStepWeight_def, hP]

/-- On a locally finite `r`-uniform linear hypergraph, the EN and EE `α`-lazy Ollivier--Ricci
curvatures coincide across every vertex pair `(x, y)`. -/
theorem walkOllivierRicci_en_eq_ee_of_isUniform_isLinear {H : Hypergraph V} {r : ℕ}
    (hLF : IsLocallyFinite H) (hu : H.IsUniform r) (hlin : H.IsLinear) (α : ℝ) (x y : V) :
    walkOllivierRicci H (enStepProb H) α x y = ollivierRicci H α x y := by
  rw [ollivierRicci_def, walkOllivierRicci_def, walkOllivierRicci_def,
    ← lazyENMeasure_def, ← lazyENMeasure_def, ← lazyEEMeasure_def, ← lazyEEMeasure_def,
    lazyENMeasure_eq_lazyEEMeasure_of_isUniform_isLinear hLF hu hlin α x,
    lazyENMeasure_eq_lazyEEMeasure_of_isUniform_isLinear hLF hu hlin α y]

/-- On a locally finite `r`-uniform hypergraph, the WE and EE `α`-lazy Ollivier--Ricci curvatures
coincide across every vertex pair `(x, y)`. -/
theorem walkOllivierRicci_we_eq_ee_of_isUniform {H : Hypergraph V} {r : ℕ}
    (hLF : IsLocallyFinite H) (hu : H.IsUniform r) (α : ℝ) (x y : V) :
    walkOllivierRicci H (weStepProb H) α x y = ollivierRicci H α x y := by
  rw [ollivierRicci_def, walkOllivierRicci_def, walkOllivierRicci_def,
    ← lazyWEMeasure_def, ← lazyWEMeasure_def, ← lazyEEMeasure_def, ← lazyEEMeasure_def,
    lazyWEMeasure_eq_lazyEEMeasure_of_isUniform hLF hu α x,
    lazyWEMeasure_eq_lazyEEMeasure_of_isUniform hLF hu α y]

/-- On a locally finite `r`-uniform linear hypergraph, the EN and EE Lin--Lu--Yau curvatures
coincide across every vertex pair `(x, y)`. -/
theorem walkLinLuYau_en_eq_ee_of_isUniform_isLinear {H : Hypergraph V} {r : ℕ}
    (hLF : IsLocallyFinite H) (hu : H.IsUniform r) (hlin : H.IsLinear) (x y : V) :
    walkLinLuYau H (enStepProb H) x y = linLuYauCurvature H x y := by
  rw [walkLinLuYau_def, linLuYauCurvature_def]
  congr 1; ext α
  rw [walkOllivierRicci_en_eq_ee_of_isUniform_isLinear hLF hu hlin α x y, ollivierRicci_def]

/-- On a locally finite `r`-uniform hypergraph, the WE and EE Lin--Lu--Yau curvatures coincide
across every vertex pair `(x, y)`. -/
theorem walkLinLuYau_we_eq_ee_of_isUniform {H : Hypergraph V} {r : ℕ}
    (hLF : IsLocallyFinite H) (hu : H.IsUniform r) (x y : V) :
    walkLinLuYau H (weStepProb H) x y = linLuYauCurvature H x y := by
  rw [walkLinLuYau_def, linLuYauCurvature_def]
  congr 1; ext α
  rw [walkOllivierRicci_we_eq_ee_of_isUniform hLF hu α x y, ollivierRicci_def]

/-- Concavity lower bound for `walkLinLuYau` from any idleness `α ∈ Set.Ico 0 1`:
`walkOllivierRicci H P α x y / (1 - α) ≤ walkLinLuYau H P x y`. -/
theorem walkLinLuYau_ge_div_one_sub {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    {x y : V} (hxy : HAdj H x y) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    walkOllivierRicci H P α x y / (1 - α) ≤ walkLinLuYau H P x y := by
  have hconc : ConcaveOn ℝ (Set.Icc 0 1) (fun t ↦ walkOllivierRicci H P t x y) := by
    have hconv := convexOn_wassersteinDist1_lazyWalkMeasure hLF hFL hP hxy
    have hconc0 : ConcaveOn ℝ (Set.Icc 0 1)
        (fun t ↦ 1 - wassersteinDist1 H (lazyWalkMeasure H P t x) (lazyWalkMeasure H P t y)) := by
      have hc := ConcaveOn.add_const hconv.neg (1 : ℝ)
      refine hc.congr fun t _ ↦ ?_
      simp [sub_eq_add_neg, add_comm]
    simpa [walkOllivierRicci_def, hxy.dist_eq_one] using hconc0
  have hκ1 : walkOllivierRicci H P 1 x y = 0 := walkOllivierRicci_one_of_hAdj P hxy
  have hslope : ∀ t : ℝ, t ∈ Set.Ioo (max α (1 / 2)) 1 →
      walkOllivierRicci H P α x y / (1 - α) ≤ walkOllivierRicci H P t x y / (1 - t) := by
    intro t ht
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    let u : ℝ := (1 - t) / (1 - α)
    have hu0 : 0 ≤ u := div_nonneg h1t_pos.le h1α_pos.le
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr ((div_le_one h1α_pos).mpr (by
      have := (le_max_left α (1 / 2)).trans_lt ht.1
      linarith))
    have hcomb : u • α + (1 - u) • (1 : ℝ) = t := by
      simp only [smul_eq_mul, u]; field_simp [h1α_pos.ne']; ring
    have hge := hconc.2 ⟨hα.1, hα.2.le⟩ ⟨zero_le_one, le_rfl⟩ hu0 hu1 (add_sub_cancel u 1)
    dsimp only at hge
    rw [hcomb, hκ1, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hge
    rw [div_le_div_iff₀ h1α_pos h1t_pos]
    have hmul : walkOllivierRicci H P α x y * (1 - t) =
        (u * walkOllivierRicci H P α x y) * (1 - α) := by
      dsimp only [u]; field_simp [h1α_pos.ne']
    linarith [mul_le_mul_of_nonneg_right hge h1α_pos.le]
  let t₀ : ℝ := (1 + max α (1 / 2)) / 2
  have ht₀_mem : t₀ ∈ Set.Ioo (max α (1 / 2)) 1 := by
    have hlt : max α (1 / 2) < 1 := max_lt hα.2 (by norm_num)
    dsimp only [t₀]
    exact ⟨by linarith, by linarith⟩
  have ht₀_ico : t₀ ∈ Set.Ico (1 / 2 : ℝ) 1 :=
    ⟨(le_max_right α (1 / 2)).trans ht₀_mem.1.le, ht₀_mem.2⟩
  rw [walkLinLuYau_eq_div_one_sub hLF hFL hP hxy ht₀_ico]
  exact hslope t₀ ht₀_mem

end ORCHIDWalkComparison

end Papers.arxiv_2608_06029

