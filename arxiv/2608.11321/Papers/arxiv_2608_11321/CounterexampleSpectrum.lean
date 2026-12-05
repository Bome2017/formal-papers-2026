module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lucas S. Sibemberg,
   Alexander Van Werde, "Spectral graph clustering with inhomogeneous latent geometry",
   arXiv:2608.11321 (v1), https://arxiv.org/abs/2608.11321. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11321.SpectralMeasure
public import Papers.arxiv_2608_11321.DBSCAN
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Appendix A Counterexample Model and Spectral Structure

Explicit construction and exact spectral decomposition of the two-cluster proportional-rows
counterexample model `propRowsCounterModel` (`X = [0, 1]`, `μ = Uniform([0, 1])`,
`K(x, y) = (1 + x)(1 + y) / 4`, `P = [[1, 2/3], [2/3, 4/9]]`, `q = (1/2, 1/2)`) for
Avrachenkov, Sibemberg, and Van Werde, *Spectral graph clustering with inhomogeneous latent
geometry* (`arXiv:2608.11321v1`), Appendix A, proved under standard Lean axioms:

* `propRowsCounterModel` satisfies all standing model assumptions and literal Assumption 4
  (`propRowsCounterModel_hasDistinctRows`), while violating `HasNonProportionalRows`.
* Exact spectrum: `tildeP` has eigenvalues `{13/18, 0}`; `kernelOp` is rank 1 with top eigenvalue
  `7/12` and positive top eigenfunction `u_star(x) = √(3/7) (1 + x)`.
* On `B_counter = (1/4, 1)` we have `0 ∉ closure B_counter`, `spectralMeasure (frontier B_counter)
  = 0`, `spectralCount B_counter = 1`, and the sole continuous eigenfunction
  `tensorEigenfunCont p.1 p.2` is proportional to `(1 + x₀) (1 if s = 0 else 2/3)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2608_11321

/-! ### 1. Unit Interval `[0, 1] ⊆ ℝ¹`, Normalized Lebesgue Measure, and Model Construction -/

/-- Closed unit interval `[0, 1]` embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def counterLatentSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1}

lemma counterLatentSet_def :
    counterLatentSet = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp]
lemma mem_counterLatentSet {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ counterLatentSet ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Lebesgue probability measure on `counterLatentSet = [0, 1] ⊆ ℝ¹`. -/
noncomputable def counterLatentMeasure : Measure counterLatentSet :=
  (volume : Measure (EuclideanSpace ℝ (Fin 1))).comap Subtype.val

lemma counterLatentMeasure_def :
    counterLatentMeasure =
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).comap Subtype.val := by rfl

private lemma volume_preimage_eval0 {t : Set ℝ} (ht : MeasurableSet t) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      ((fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℝ)) ⁻¹' t) = volume t := by
  have hpre : ((fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℝ)) ⁻¹' t) =
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm ⁻¹'
        (MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' t) := by ext x; rfl
  have hm1 : MeasurableSet (MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' t) :=
    ht.preimage (MeasurableEquiv.funUnique (Fin 1) ℝ).measurable
  rw [hpre,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).measure_preimage
      hm1.nullMeasurableSet]
  exact (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).measure_preimage
    ht.nullMeasurableSet

private lemma counterLatentSet_eq_image :
    counterLatentSet =
      (EuclideanSpace.equiv (Fin 1) ℝ).symm ''
        (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) := by
  ext x
  simp only [mem_counterLatentSet, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies]
  refine ⟨fun hx ↦ ⟨EuclideanSpace.equiv (Fin 1) ℝ x, fun i ↦ by fin_cases i; exact hx,
    (EuclideanSpace.equiv (Fin 1) ℝ).symm_apply_apply x⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩; exact hy 0

private lemma isCompact_counterLatentSet : IsCompact counterLatentSet := by
  rw [counterLatentSet_eq_image]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous

private lemma isConnected_counterLatentSet : IsConnected counterLatentSet := by
  rw [counterLatentSet_eq_image]
  exact (isConnected_univ_pi.mpr fun _ ↦ isConnected_Icc zero_le_one).image _
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.continuousOn

private lemma isClosed_counterLatentSet : IsClosed counterLatentSet :=
  isClosed_Icc.preimage ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous)

private lemma isProbabilityMeasure_counterLatentMeasure :
    IsProbabilityMeasure counterLatentMeasure := by
  refine ⟨?_⟩
  have hemb := MeasurableEmbedding.subtype_coe isClosed_counterLatentSet.measurableSet
  have hpre : counterLatentSet =
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℝ)) ⁻¹' Set.Icc 0 1 := rfl
  rw [counterLatentMeasure_def, Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ hs ↦ hemb.measurableSet_image.mpr hs) volume MeasurableSet.univ,
    Subtype.coe_image_univ, hpre, volume_preimage_eval0 measurableSet_Icc, Real.volume_Icc]
  norm_num

private lemma isOpenPosMeasure_counterLatentMeasure :
    counterLatentMeasure.IsOpenPosMeasure := by
  have hemb := MeasurableEmbedding.subtype_coe isClosed_counterLatentSet.measurableSet
  let e0 : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  refine ⟨fun U hU hU_ne ↦ ?_⟩
  rcases isOpen_induced_iff.mp hU with ⟨V, hV_open, rfl⟩
  rcases hU_ne with ⟨⟨x₀, hx₀⟩, hx₀V⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (e0.isOpen_image.mpr hV_open)
    (x₀ 0) ⟨x₀, hx₀V, rfl⟩
  let a : ℝ := max 0 (x₀ 0 - δ / 2)
  let b : ℝ := min 1 (x₀ 0 + δ / 2)
  rcases mem_counterLatentSet.mp hx₀ with ⟨hx₀_lo, hx₀_hi⟩
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    refine ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hpre_sub : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℝ)) ⁻¹' Set.Ioo a b ⊆
      Subtype.val '' (Subtype.val ⁻¹' V : Set counterLatentSet) := by
    intro y hy
    have hyIcc : y 0 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans (le_max_left _ _) hy.1.le, le_trans hy.2.le (min_le_left _ _)⟩
    have hy_ball : y 0 ∈ Metric.ball (x₀ 0) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have ha2 : x₀ 0 - δ / 2 < y 0 := lt_of_le_of_lt (le_max_right _ _) hy.1
      have hb2 : y 0 < x₀ 0 + δ / 2 := lt_of_lt_of_le hy.2 (min_le_right _ _)
      constructor <;> linarith
    rcases hball hy_ball with ⟨z, hzV, hz0⟩
    have hyz : y = z := by
      apply (EuclideanSpace.equiv (Fin 1) ℝ).injective; ext i; fin_cases i; exact hz0.symm
    exact ⟨⟨y, mem_counterLatentSet.mpr hyIcc⟩, hyz ▸ hzV, rfl⟩
  rw [counterLatentMeasure_def, Measure.comap_apply Subtype.val Subtype.coe_injective
    (fun _ hs ↦ hemb.measurableSet_image.mpr hs) volume hU.measurableSet]
  have hvol_pos : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  rw [← volume_preimage_eval0 measurableSet_Ioo] at hvol_pos
  exact ne_of_gt (lt_of_lt_of_le hvol_pos (measure_mono hpre_sub))

lemma map_counterLatentMeasure :
    Measure.map (fun x : counterLatentSet ↦ (x.1 0 : ℝ)) counterLatentMeasure =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have hemb := MeasurableEmbedding.subtype_coe isClosed_counterLatentSet.measurableSet
  have hm : Measurable fun x : counterLatentSet ↦ (x.1 0 : ℝ) :=
    (((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
      continuous_subtype_val).measurable
  ext s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply hs, counterLatentMeasure_def,
    Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ ht ↦ hemb.measurableSet_image.mpr ht) volume (hs.preimage hm)]
  have himg : (Subtype.val : counterLatentSet → EuclideanSpace ℝ (Fin 1)) ''
      ((fun x : counterLatentSet ↦ (x.1 0 : ℝ)) ⁻¹' s) =
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℝ)) ⁻¹' (s ∩ Set.Icc (0 : ℝ) 1) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
    exact ⟨fun ⟨⟨z, hz⟩, hzs, hzy⟩ ↦ hzy ▸ ⟨hzs, mem_counterLatentSet.mp hz⟩,
      fun ⟨hys, hy⟩ ↦ ⟨⟨y, mem_counterLatentSet.mpr hy⟩, hys, rfl⟩⟩
  rw [himg, volume_preimage_eval0 (hs.inter measurableSet_Icc)]

private lemma integral_counterLatentMeasure {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x : counterLatentSet, f (x.1 0) ∂counterLatentMeasure = ∫ t in (0 : ℝ)..1, f t := by
  have hm : AEMeasurable (fun x : counterLatentSet ↦ (x.1 0 : ℝ)) counterLatentMeasure :=
    (((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
      continuous_subtype_val).measurable.aemeasurable
  have h1 : ∫ x : counterLatentSet, f (x.1 0) ∂counterLatentMeasure =
      ∫ t : ℝ, f t ∂(Measure.map (fun x : counterLatentSet ↦ (x.1 0 : ℝ))
        counterLatentMeasure) :=
    (integral_map hm hf.aestronglyMeasurable).symm
  rw [h1, map_counterLatentMeasure, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- Latent space `([0, 1], Uniform([0, 1]))` with kernel `K(x, y) = (1 + x₀)(1 + y₀) / 4`. -/
noncomputable def counterLatentSpace : LatentSpaceModel 1 where
  hd := le_rfl
  X := counterLatentSet
  hX_compact := isCompact_counterLatentSet
  hX_connected := isConnected_counterLatentSet
  μ := counterLatentMeasure
  hμ_prob := isProbabilityMeasure_counterLatentMeasure
  hμ_openPos := isOpenPosMeasure_counterLatentMeasure
  K x y := ((1 + x.1 0) * (1 + y.1 0)) / 4
  hK_meas := by
    have hx : Continuous fun p : counterLatentSet × counterLatentSet ↦ p.1.1 0 :=
      ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
        (continuous_subtype_val.comp continuous_fst)
    have hy : Continuous fun p : counterLatentSet × counterLatentSet ↦ p.2.1 0 :=
      ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
        (continuous_subtype_val.comp continuous_snd)
    exact (((continuous_const.add hx).mul (continuous_const.add hy)).div_const 4).measurable
  hK_mem x y := by
    have hx := mem_counterLatentSet.mp x.2; have hy := mem_counterLatentSet.mp y.2
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  hK_symm x y := by ring
  hK_cont x := by
    have : IsProbabilityMeasure counterLatentMeasure := isProbabilityMeasure_counterLatentMeasure
    have : CompactSpace counterLatentSet := isCompact_iff_compactSpace.mp isCompact_counterLatentSet
    have hcoord : Continuous fun y : counterLatentSet ↦ y.1 0 :=
      ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
        continuous_subtype_val
    have hle : ∀ x' : counterLatentSet,
        ∫ y : counterLatentSet, (((1 + x.1 0) * (1 + y.1 0)) / 4 -
          ((1 + x'.1 0) * (1 + y.1 0)) / 4) ^ 2 ∂counterLatentMeasure ≤
          (x.1 0 - x'.1 0) ^ 2 := fun x' ↦ by
      have hsub : ∀ y : counterLatentSet,
          (((1 + x.1 0) * (1 + y.1 0)) / 4 - ((1 + x'.1 0) * (1 + y.1 0)) / 4) ^ 2 ≤
            (x.1 0 - x'.1 0) ^ 2 := fun y ↦ by
        have hy := mem_counterLatentSet.mp y.2
        have hfac : ((1 + x.1 0) * (1 + y.1 0)) / 4 - ((1 + x'.1 0) * (1 + y.1 0)) / 4 =
            (x.1 0 - x'.1 0) * ((1 + y.1 0) / 4) := by ring
        rw [hfac, mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [hy.1, hy.2])
      have hint : Integrable (fun y : counterLatentSet ↦ (((1 + x.1 0) * (1 + y.1 0)) / 4 -
          ((1 + x'.1 0) * (1 + y.1 0)) / 4) ^ 2) counterLatentMeasure :=
        ((((continuous_const.mul (continuous_const.add hcoord)).div_const 4).sub
          ((continuous_const.mul (continuous_const.add hcoord)).div_const 4)).pow 2
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc ∫ y : counterLatentSet, (((1 + x.1 0) * (1 + y.1 0)) / 4 -
              ((1 + x'.1 0) * (1 + y.1 0)) / 4) ^ 2 ∂counterLatentMeasure
          ≤ ∫ _ : counterLatentSet, (x.1 0 - x'.1 0) ^ 2 ∂counterLatentMeasure :=
            integral_mono hint (integrable_const _) hsub
        _ = (x.1 0 - x'.1 0) ^ 2 := by simp
    have htend : Tendsto (fun x' : counterLatentSet ↦ (x.1 0 - x'.1 0) ^ 2) (nhds x) (nhds 0) := by
      have hcont : Continuous fun x' : counterLatentSet ↦ (x.1 0 - x'.1 0) ^ 2 :=
        (continuous_const.sub hcoord).pow 2
      simpa using (hcont.continuousAt (x := x)).tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall hle)
  hK_pos x := by
    have : IsProbabilityMeasure counterLatentMeasure := isProbabilityMeasure_counterLatentMeasure
    have : CompactSpace counterLatentSet := isCompact_iff_compactSpace.mp isCompact_counterLatentSet
    have hle : ∀ y : counterLatentSet, (1 / 4 : ℝ) ≤ ((1 + x.1 0) * (1 + y.1 0)) / 4 := fun y ↦ by
      nlinarith [(mem_counterLatentSet.mp x.2).1, (mem_counterLatentSet.mp y.2).1]
    have hy : Continuous fun y : counterLatentSet ↦ y.1 0 :=
      ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
        continuous_subtype_val
    have hint : Integrable (fun y : counterLatentSet ↦ ((1 + x.1 0) * (1 + y.1 0)) / 4)
        counterLatentMeasure :=
      ((continuous_const.mul (continuous_const.add hy)).div_const 4).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpos : (0 : ℝ) < ∫ _ : counterLatentSet, (1 / 4 : ℝ) ∂counterLatentMeasure := by norm_num
    exact lt_of_lt_of_le hpos (integral_mono (integrable_const _) hint hle)

@[simp]
lemma counterLatentSpace_X : counterLatentSpace.X = counterLatentSet := by rfl

@[simp]
lemma counterLatentSpace_μ_map :
    counterLatentSpace.μ.map Subtype.val = counterLatentMeasure.map Subtype.val := by rfl

@[simp]
lemma counterLatentSpace_K (x y : counterLatentSpace.X) :
    counterLatentSpace.K x y = ((1 + x.1 0) * (1 + y.1 0)) / 4 := by rfl

/-- Appendix A counterexample model with distinct but proportional rows of `P = [[1, 2/3],
[2/3, 4/9]]` and equal cluster weights `q = (1/2, 1/2)`. -/
noncomputable def propRowsCounterModel : MultiClusterModel 1 2 where
  toLatentSpaceModel := counterLatentSpace
  hk := le_rfl
  P := !![(1 : ℝ), 2 / 3; 2 / 3, 4 / 9]
  hP_symm := by ext i j; fin_cases i <;> fin_cases j <;> simp
  hP_mem i j := by fin_cases i <;> fin_cases j <;> norm_num
  q := ![1 / 2, 1 / 2]
  hq_pos i := by fin_cases i <;> norm_num
  hq_sum := by norm_num

lemma propRowsCounterModel_X : propRowsCounterModel.X = counterLatentSet := by rfl

@[simp]
lemma propRowsCounterModel_P :
    propRowsCounterModel.P = !![(1 : ℝ), 2 / 3; 2 / 3, 4 / 9] := by rfl

@[simp]
lemma propRowsCounterModel_q (s : Fin 2) : propRowsCounterModel.q s = 1 / 2 := by
  fin_cases s <;> rfl

@[simp]
lemma propRowsCounterModel_toLatentSpaceModel :
    propRowsCounterModel.toLatentSpaceModel = counterLatentSpace := by rfl

lemma mem_propRowsCounterModel_X (x : propRowsCounterModel.X) :
    x.1 0 ∈ Set.Icc (0 : ℝ) 1 :=
  mem_counterLatentSet.mp (propRowsCounterModel_X ▸ x.2)

lemma propRowsCounterModel_latentClusterMeasure_prod_Ioo_pos (s : Fin 2) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    0 < propRowsCounterModel.latentClusterMeasure
      {z : propRowsCounterModel.X × Fin 2 | z.2 = s ∧ z.1.1 0 ∈ Set.Ioo a b} := by
  rw [propRowsCounterModel.latentClusterMeasure_def]
  change 0 < (counterLatentMeasure.prod propRowsCounterModel.clusterMeasure)
    {z : counterLatentSet × Fin 2 | z.2 = s ∧ z.1.1 0 ∈ Set.Ioo a b}
  have heq : {z : counterLatentSet × Fin 2 | z.2 = s ∧ z.1.1 0 ∈ Set.Ioo a b} =
      ({x : counterLatentSet | x.1 0 ∈ Set.Ioo a b} : Set counterLatentSet) ×ˢ
        ({s} : Set (Fin 2)) := by
    ext ⟨x, t⟩; exact ⟨fun ⟨ht, hx⟩ ↦ ⟨hx, ht⟩, fun ⟨hx, ht⟩ ↦ ⟨ht, hx⟩⟩
  rw [heq, Measure.prod_prod, propRowsCounterModel.clusterMeasure_singleton s]
  have h1 : 0 < counterLatentMeasure {x : counterLatentSet | x.1 0 ∈ Set.Ioo a b} := by
    have hm : Measurable fun x : counterLatentSet ↦ (x.1 0 : ℝ) :=
      (((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
        continuous_subtype_val).measurable
    have h := congrArg (fun μ : Measure ℝ ↦ μ (Set.Ioo a b)) map_counterLatentMeasure
    rw [Measure.map_apply hm measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)),
      Real.volume_Ioo] at h
    change 0 < counterLatentMeasure ((fun x : counterLatentSet ↦ (x.1 0 : ℝ)) ⁻¹' Set.Ioo a b)
    rw [h]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact ENNReal.mul_pos h1.ne' (ENNReal.ofReal_pos.mpr (propRowsCounterModel.hq_pos s)).ne'

theorem propRowsCounterModel_hasDistinctRows : HasDistinctRows propRowsCounterModel.P := by
  rw [hasDistinctRows_iff]
  intro s t hst heq
  have h0 := congrFun heq 0
  fin_cases s <;> fin_cases t <;> simp at hst h0
  all_goals norm_num at h0

theorem propRowsCounterModel_not_hasNonProportionalRows :
    ¬ HasNonProportionalRows propRowsCounterModel.P := by
  rw [hasNonProportionalRows_iff]
  intro h
  refine h 0 1 (by decide) (3 / 2) (by norm_num) ?_
  ext j
  fin_cases j <;> simp; norm_num

/-! ### 2. Exact Spectral Structure of `propRowsCounterModel` -/

theorem propRowsCounterModel_tildeP :
    propRowsCounterModel.tildeP = !![(1 / 2 : ℝ), 1 / 3; 1 / 3, 2 / 9] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MultiClusterModel.tildeP_apply] <;> norm_num

theorem propRowsCounterModel_blockEigenvalues_cases :
    (propRowsCounterModel.blockEigenvalues 0 = 13 / 18 ∧
      propRowsCounterModel.blockEigenvalues 1 = 0) ∨
    (propRowsCounterModel.blockEigenvalues 0 = 0 ∧
      propRowsCounterModel.blockEigenvalues 1 = 13 / 18) := by
  have hsq : √(1 / 2 : ℝ) * √(1 / 2 : ℝ) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have hP00 : (!![(1 : ℝ), 2 / 3; 2 / 3, 4 / 9]) 0 0 = 1 := by simp
  have hP01 : (!![(1 : ℝ), 2 / 3; 2 / 3, 4 / 9]) 0 1 = 2 / 3 := by simp
  have hP10 : (!![(1 : ℝ), 2 / 3; 2 / 3, 4 / 9]) 1 0 = 2 / 3 := by simp
  have hP11 : (!![(1 : ℝ), 2 / 3; 2 / 3, 4 / 9]) 1 1 = 4 / 9 := by simp
  have h00 : √(1 / 2 : ℝ) * (1 : ℝ) * √(1 / 2 : ℝ) = 1 / 2 := by linear_combination hsq
  have h01 : √(1 / 2 : ℝ) * (2 / 3 : ℝ) * √(1 / 2 : ℝ) = 1 / 3 := by
    linear_combination (2 / 3 : ℝ) * hsq
  have h11 : √(1 / 2 : ℝ) * (4 / 9 : ℝ) * √(1 / 2 : ℝ) = 2 / 9 := by
    linear_combination (4 / 9 : ℝ) * hsq
  have htr : propRowsCounterModel.blockEigenvalues 0 +
      propRowsCounterModel.blockEigenvalues 1 = 13 / 18 := by
    have h := propRowsCounterModel.symmBlockMatrix_isHermitian.trace_eq_sum_eigenvalues
    simp only [Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
      MultiClusterModel.symmBlockMatrix_apply, propRowsCounterModel_P, propRowsCounterModel_q,
      RCLike.ofReal_real_eq_id, id_eq, ← MultiClusterModel.blockEigenvalues_apply, hP00, hP11] at h
    linarith [h, h00, h11]
  have hdet : propRowsCounterModel.blockEigenvalues 0 *
      propRowsCounterModel.blockEigenvalues 1 = 0 := by
    have h := propRowsCounterModel.symmBlockMatrix_isHermitian.det_eq_prod_eigenvalues
    simp only [Fin.prod_univ_two, Matrix.det_fin_two, MultiClusterModel.symmBlockMatrix_apply,
      propRowsCounterModel_P, propRowsCounterModel_q, RCLike.ofReal_real_eq_id, id_eq,
      ← MultiClusterModel.blockEigenvalues_apply, hP00, hP01, hP10, hP11] at h
    linarith [h, h00, h01, h11]
  rcases mul_eq_zero.mp hdet with h0 | h1
  · exact Or.inr ⟨h0, by linarith⟩
  · exact Or.inl ⟨by linarith, h1⟩

theorem propRowsCounterModel_blockEigenvalues_multiset :
    Finset.univ.val.map propRowsCounterModel.blockEigenvalues = {13 / 18, 0} := by
  have huniv : (Finset.univ : Finset (Fin 2)).val = {0, 1} := by decide
  rw [huniv]
  rcases propRowsCounterModel_blockEigenvalues_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [h0, h1]
  · simpa [h0, h1] using Multiset.pair_comm (0 : ℝ) (13 / 18)

theorem propRowsCounterModel_existsUnique_nonzero_blockEigenvalue :
    ∃! j : Fin 2, propRowsCounterModel.blockEigenvalues j ≠ 0 := by
  rcases propRowsCounterModel_blockEigenvalues_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨0, by dsimp only; rw [h0]; norm_num, fun j hj ↦ ?_⟩
    fin_cases j <;> first | rfl | exact absurd h1 hj
  · refine ⟨1, by dsimp only; rw [h1]; norm_num, fun j hj ↦ ?_⟩
    fin_cases j <;> first | exact absurd h0 hj | rfl

theorem propRowsCounterModel_blockRightEigenvec_of_nonzero {j : Fin 2}
    (hj : propRowsCounterModel.blockEigenvalues j ≠ 0) :
    propRowsCounterModel.blockEigenvalues j = 13 / 18 ∧
      propRowsCounterModel.blockRightEigenvec j 0 ≠ 0 ∧
      ∀ s : Fin 2, propRowsCounterModel.blockRightEigenvec j s =
        propRowsCounterModel.blockRightEigenvec j 0 * (if s = 0 then (1 : ℝ) else 2 / 3) := by
  have hτ : propRowsCounterModel.blockEigenvalues j = 13 / 18 := by
    rcases propRowsCounterModel_blockEigenvalues_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · fin_cases j <;> first | exact h0 | exact (hj h1).elim
    · fin_cases j <;> first | exact (hj h0).elim | exact h1
  have hM00 : (!![(1 / 2 : ℝ), 1 / 3; 1 / 3, 2 / 9]) 0 0 = 1 / 2 := by simp
  have hM01 : (!![(1 / 2 : ℝ), 1 / 3; 1 / 3, 2 / 9]) 0 1 = 1 / 3 := by simp
  have hmv := congrFun (propRowsCounterModel.tildeP_mulVec_blockRightEigenvec j) 0
  rw [propRowsCounterModel_tildeP, hτ] at hmv
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    hM00, hM01] at hmv
  have hr1 : propRowsCounterModel.blockRightEigenvec j 1 =
      (2 / 3 : ℝ) * propRowsCounterModel.blockRightEigenvec j 0 := by linarith
  have hnorm := propRowsCounterModel.blockRightEigenvec_orthonormal j j
  simp only [Fin.sum_univ_two, propRowsCounterModel_q, ↓reduceIte] at hnorm
  have hr0_ne : propRowsCounterModel.blockRightEigenvec j 0 ≠ 0 := by
    intro h0; rw [h0, hr1, h0] at hnorm; norm_num at hnorm
  refine ⟨hτ, hr0_ne, fun s ↦ ?_⟩
  fin_cases s <;> simp [hr1]; ring

/-- Normalized positive top eigenfunction `u_*(x) = √(3/7) (1 + x₀)` of `propRowsCounterModel`. -/
noncomputable def u_star (x : propRowsCounterModel.X) : ℝ :=
  √(3 / 7 : ℝ) * (1 + x.1 0)

lemma u_star_def (x : propRowsCounterModel.X) :
    u_star x = √(3 / 7 : ℝ) * (1 + x.1 0) := by rfl

@[simp]
lemma u_star_apply (x : propRowsCounterModel.X) :
    u_star x = √(3 / 7 : ℝ) * (1 + x.1 0) := by rfl

lemma u_star_pos (x : propRowsCounterModel.X) : 0 < u_star x :=
  mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith [(mem_counterLatentSet.mp x.2).1])

lemma continuous_u_star : Continuous u_star :=
  continuous_const.mul (continuous_const.add (((continuous_apply 0).comp
    (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp continuous_subtype_val))

lemma integral_u_star_sq :
    ∫ x : propRowsCounterModel.X, u_star x ^ 2 ∂propRowsCounterModel.μ = 1 := by
  have heq : (fun x : propRowsCounterModel.X ↦ u_star x ^ 2) =
      fun x : propRowsCounterModel.X ↦ (3 / 7 : ℝ) * (1 + x.1 0) ^ 2 := by
    ext x; simp only [u_star_apply, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 7)]
  rw [heq]
  change ∫ x : counterLatentSet, (3 / 7 : ℝ) * (1 + x.1 0) ^ 2 ∂counterLatentMeasure = 1
  rw [integral_counterLatentMeasure (f := fun t : ℝ ↦ (3 / 7 : ℝ) * (1 + t) ^ 2) (by fun_prop),
    intervalIntegral.integral_const_mul]
  have hint : ∫ t in (0 : ℝ)..1, (1 + t) ^ 2 = 7 / 3 := by
    simp_rw [add_comm (1 : ℝ)]
    rw [intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ t ^ 2) (1 : ℝ), integral_pow]
    norm_num
  rw [hint]; norm_num

/-- `L²(X, μ)` class of `u_star`. -/
noncomputable def u_star_Lp : Lp ℝ 2 propRowsCounterModel.μ :=
  have : IsProbabilityMeasure propRowsCounterModel.μ := propRowsCounterModel.hμ_prob
  have : CompactSpace propRowsCounterModel.X := propRowsCounterModel.compactSpace
  (continuous_u_star.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) :
    MemLp u_star 2 propRowsCounterModel.μ).toLp u_star

lemma coeFn_u_star_Lp :
    (u_star_Lp : propRowsCounterModel.X → ℝ) =ᵐ[propRowsCounterModel.μ] u_star := by
  have : IsProbabilityMeasure propRowsCounterModel.μ := propRowsCounterModel.hμ_prob
  have : CompactSpace propRowsCounterModel.X := propRowsCounterModel.compactSpace
  exact (continuous_u_star.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) :
    MemLp u_star 2 propRowsCounterModel.μ).coeFn_toLp

lemma norm_u_star_Lp : ‖u_star_Lp‖ = 1 := by
  have hsq : ‖u_star_Lp‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc ∫ x, ⟪(u_star_Lp : propRowsCounterModel.X → ℝ) x,
            (u_star_Lp : propRowsCounterModel.X → ℝ) x⟫_ℝ ∂propRowsCounterModel.μ
        = ∫ x, u_star x ^ 2 ∂propRowsCounterModel.μ :=
          integral_congr_ae (coeFn_u_star_Lp.mono fun x hx ↦ by
            simp only [RCLike.inner_apply, conj_trivial, hx, sq])
      _ = 1 := integral_u_star_sq
  nlinarith [norm_nonneg u_star_Lp]

lemma propRowsCounterModel_K_eq_u_star (x y : propRowsCounterModel.X) :
    propRowsCounterModel.K x y = (7 / 12 : ℝ) * u_star x * u_star y := by
  change ((1 + x.1 0) * (1 + y.1 0)) / 4 =
    (7 / 12 : ℝ) * (√(3 / 7 : ℝ) * (1 + x.1 0)) * (√(3 / 7 : ℝ) * (1 + y.1 0))
  have hsq : √(3 / 7 : ℝ) * √(3 / 7 : ℝ) = 3 / 7 := Real.mul_self_sqrt (by norm_num)
  linear_combination (7 / 12 : ℝ) * (1 + x.1 0) * (1 + y.1 0) * hsq.symm

theorem propRowsCounterModel_kernelOp_apply (f : Lp ℝ 2 propRowsCounterModel.μ) :
    propRowsCounterModel.toLatentSpaceModel.kernelOp f =
      ((7 / 12 : ℝ) * ⟪u_star_Lp, f⟫_ℝ) • u_star_Lp := by
  have : IsProbabilityMeasure propRowsCounterModel.μ := propRowsCounterModel.hμ_prob
  apply Lp.ext
  have hL : (propRowsCounterModel.toLatentSpaceModel.kernelOp f : propRowsCounterModel.X → ℝ)
      =ᵐ[propRowsCounterModel.μ]
      fun x ↦ ∫ y, propRowsCounterModel.kernelLp (x, y) * f y ∂propRowsCounterModel.μ := by
    rw [propRowsCounterModel.toLatentSpaceModel.kernelOp_def]
    exact coeFn_hilbertSchmidtIntegralCLM propRowsCounterModel.kernelLp f
  have hR : ((((7 / 12 : ℝ) * ⟪u_star_Lp, f⟫_ℝ) • u_star_Lp :
        Lp ℝ 2 propRowsCounterModel.μ) : propRowsCounterModel.X → ℝ)
      =ᵐ[propRowsCounterModel.μ]
      fun x ↦ ((7 / 12 : ℝ) * ⟪u_star_Lp, f⟫_ℝ) * u_star x := by
    filter_upwards [Lp.coeFn_smul ((7 / 12 : ℝ) * ⟪u_star_Lp, f⟫_ℝ) u_star_Lp,
      coeFn_u_star_Lp] with x h1 h2
    simp only [h1, h2, Pi.smul_apply, smul_eq_mul]
  have hinner : ⟪u_star_Lp, f⟫_ℝ =
      ∫ y, u_star y * (f : propRowsCounterModel.X → ℝ) y ∂propRowsCounterModel.μ := by
    rw [L2.inner_def]
    exact integral_congr_ae (coeFn_u_star_Lp.mono fun y hy ↦ by
      simp only [RCLike.inner_apply, conj_trivial, hy, mul_comm])
  filter_upwards [hL, hR, Measure.ae_ae_of_ae_prod propRowsCounterModel.coeFn_kernelLp]
    with x hxL hxR hxK
  rw [hxL, hxR, hinner]
  calc ∫ y, propRowsCounterModel.kernelLp (x, y) * (f : propRowsCounterModel.X → ℝ) y
        ∂propRowsCounterModel.μ
      = ∫ y, ((7 / 12 : ℝ) * u_star x) * (u_star y * (f : propRowsCounterModel.X → ℝ) y)
          ∂propRowsCounterModel.μ :=
        integral_congr_ae (hxK.mono fun y hy ↦ by
          dsimp only at hy ⊢; rw [hy, Function.uncurry, propRowsCounterModel_K_eq_u_star]; ring)
    _ = ((7 / 12 : ℝ) * u_star x) *
          ∫ y, u_star y * (f : propRowsCounterModel.X → ℝ) y ∂propRowsCounterModel.μ :=
        integral_const_mul _ _
    _ = ((7 / 12 : ℝ) *
          ∫ y, u_star y * (f : propRowsCounterModel.X → ℝ) y ∂propRowsCounterModel.μ) *
          u_star x := by ring

theorem propRowsCounterModel_topEigenvalue :
    propRowsCounterModel.toLatentSpaceModel.topEigenvalue = 7 / 12 := by
  have hKu : propRowsCounterModel.toLatentSpaceModel.kernelOp u_star_Lp =
      (7 / 12 : ℝ) • u_star_Lp := by
    rw [propRowsCounterModel_kernelOp_apply, real_inner_self_eq_norm_sq, norm_u_star_Lp,
      one_pow, mul_one]
  have hu_ne : u_star_Lp ≠ 0 := fun h0 ↦ by
    have := norm_u_star_Lp; rw [h0, norm_zero] at this; norm_num at this
  have hlow : 7 / 12 ≤ propRowsCounterModel.toLatentSpaceModel.topEigenvalue :=
    propRowsCounterModel.toLatentSpaceModel.eigenvalue_le_topEigenvalue
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hKu, hu_ne⟩)
  have hup : propRowsCounterModel.toLatentSpaceModel.topEigenvalue ≤ 7 / 12 := by
    have heig := propRowsCounterModel.toLatentSpaceModel.kernelOp_topEigenfun
    rw [propRowsCounterModel_kernelOp_apply] at heig
    have hnorm := congrArg norm heig
    have hntop : ‖propRowsCounterModel.topEigenfun‖ = 1 :=
      propRowsCounterModel.toLatentSpaceModel.norm_topEigenfun
    have hpos : 0 ≤ propRowsCounterModel.topEigenvalue :=
      propRowsCounterModel.toLatentSpaceModel.topEigenvalue_pos.le
    rw [norm_smul, norm_smul, hntop, mul_one, Real.norm_of_nonneg hpos,
      norm_u_star_Lp, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 12)] at hnorm
    have hcs := abs_real_inner_le_norm u_star_Lp
      propRowsCounterModel.toLatentSpaceModel.topEigenfun
    change |⟪u_star_Lp, propRowsCounterModel.topEigenfun⟫_ℝ| ≤
      ‖u_star_Lp‖ * ‖propRowsCounterModel.topEigenfun‖ at hcs
    rw [norm_u_star_Lp, hntop, mul_one] at hcs
    calc propRowsCounterModel.toLatentSpaceModel.topEigenvalue
        = (7 / 12 : ℝ) * |⟪u_star_Lp, propRowsCounterModel.topEigenfun⟫_ℝ| := hnorm.symm
      _ ≤ (7 / 12 : ℝ) * 1 := mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ = 7 / 12 := mul_one _
  exact le_antisymm hup hlow

theorem propRowsCounterModel_topEigenfun :
    propRowsCounterModel.toLatentSpaceModel.topEigenfun = u_star_Lp := by
  have hKu : propRowsCounterModel.toLatentSpaceModel.kernelOp u_star_Lp =
      propRowsCounterModel.toLatentSpaceModel.topEigenvalue • u_star_Lp := by
    rw [propRowsCounterModel_topEigenvalue, propRowsCounterModel_kernelOp_apply,
      real_inner_self_eq_norm_sq, norm_u_star_Lp, one_pow, mul_one]
  obtain ⟨t, ht⟩ := propRowsCounterModel.toLatentSpaceModel.topEigenvalue_simple hKu
  have ht_abs : |t| = 1 := by
    have hnorm := congrArg norm ht
    rw [norm_u_star_Lp, norm_smul, propRowsCounterModel.toLatentSpaceModel.norm_topEigenfun,
      mul_one, Real.norm_eq_abs] at hnorm
    exact hnorm.symm
  have hae : (propRowsCounterModel.toLatentSpaceModel.topEigenfunCont :
      propRowsCounterModel.X → ℝ) =ᵐ[propRowsCounterModel.μ] fun x ↦ t * u_star x := by
    have hcoe : (u_star_Lp : propRowsCounterModel.X → ℝ) =ᵐ[propRowsCounterModel.μ]
        ((t • propRowsCounterModel.toLatentSpaceModel.topEigenfun :
          Lp ℝ 2 propRowsCounterModel.μ) : propRowsCounterModel.X → ℝ) :=
      Filter.EventuallyEq.of_eq (congrArg (fun v : Lp ℝ 2 propRowsCounterModel.μ ↦
        (v : propRowsCounterModel.X → ℝ)) ht)
    have ht_smul : (u_star_Lp : propRowsCounterModel.X → ℝ) =ᵐ[propRowsCounterModel.μ]
        fun x ↦ t * (propRowsCounterModel.toLatentSpaceModel.topEigenfun :
          propRowsCounterModel.X → ℝ) x := by
      filter_upwards [hcoe, Lp.coeFn_smul t
        propRowsCounterModel.toLatentSpaceModel.topEigenfun] with x h1 h2
      simpa [Pi.smul_apply, smul_eq_mul] using h1.trans h2
    filter_upwards [propRowsCounterModel.toLatentSpaceModel.topEigenfunCont_ae_eq,
      ht_smul, coeFn_u_star_Lp] with x h1 h2 h3
    have ht2 : t * t = 1 := by rw [← sq, ← sq_abs, ht_abs, one_pow]
    let topVal : ℝ :=
      (propRowsCounterModel.toLatentSpaceModel.topEigenfun : propRowsCounterModel.X → ℝ) x
    calc (propRowsCounterModel.toLatentSpaceModel.topEigenfunCont : propRowsCounterModel.X → ℝ) x
        = topVal := h1
      _ = t * (t * topVal) := by linear_combination -topVal * ht2
      _ = t * u_star x := by rw [← h2, h3]
  have : propRowsCounterModel.μ.IsOpenPosMeasure := propRowsCounterModel.hμ_openPos
  have hcont_eq := Measure.eq_of_ae_eq hae
    propRowsCounterModel.toLatentSpaceModel.topEigenfunCont.continuous
    (continuous_const.mul continuous_u_star)
  obtain ⟨x₀⟩ := propRowsCounterModel.nonempty
  have hx0 := congrFun hcont_eq x₀
  have ht_pos : 0 < t := by
    nlinarith [hx0, propRowsCounterModel.toLatentSpaceModel.lem_strictPos x₀, u_star_pos x₀]
  have ht1 : t = 1 := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ht_abs with h | h <;> linarith
  rw [ht1, one_smul] at ht
  exact ht.symm

theorem propRowsCounterModel_topEigenfunCont (x : propRowsCounterModel.X) :
    propRowsCounterModel.toLatentSpaceModel.topEigenfunCont x = u_star x := by
  have : propRowsCounterModel.μ.IsOpenPosMeasure := propRowsCounterModel.hμ_openPos
  have hcoe : (propRowsCounterModel.toLatentSpaceModel.topEigenfun :
      propRowsCounterModel.X → ℝ) =ᵐ[propRowsCounterModel.μ] u_star :=
    (Filter.EventuallyEq.of_eq (congrArg (fun v : Lp ℝ 2 propRowsCounterModel.μ ↦
      (v : propRowsCounterModel.X → ℝ)) propRowsCounterModel_topEigenfun)).trans coeFn_u_star_Lp
  have hae : (propRowsCounterModel.toLatentSpaceModel.topEigenfunCont :
      propRowsCounterModel.X → ℝ) =ᵐ[propRowsCounterModel.μ] u_star := by
    filter_upwards [propRowsCounterModel.toLatentSpaceModel.topEigenfunCont_ae_eq, hcoe]
      with y h1 h2
    exact h1.trans h2
  exact congrFun (Measure.eq_of_ae_eq hae
    propRowsCounterModel.toLatentSpaceModel.topEigenfunCont.continuous continuous_u_star) x

theorem propRowsCounterModel_kernelEigenvalues_cases
    (i : propRowsCounterModel.toLatentSpaceModel.kernelEigenIdx) :
    propRowsCounterModel.toLatentSpaceModel.kernelEigenvalues i = 7 / 12 ∨
      propRowsCounterModel.toLatentSpaceModel.kernelEigenvalues i = 0 := by
  by_cases hi : propRowsCounterModel.toLatentSpaceModel.kernelEigenvalues i = 0
  · exact Or.inr hi
  · refine Or.inl ?_
    have heig := propRowsCounterModel.toLatentSpaceModel.kernelOp_kernelEigenbasis i
    rw [propRowsCounterModel_kernelOp_apply] at heig
    have hinner_ne :
        ⟪u_star_Lp, propRowsCounterModel.toLatentSpaceModel.kernelEigenbasis i⟫_ℝ ≠ 0 :=
      fun h0 ↦ by
        have hb0 : propRowsCounterModel.toLatentSpaceModel.kernelEigenvalues i •
            propRowsCounterModel.toLatentSpaceModel.kernelEigenbasis i = 0 := by
          simpa [h0] using heig.symm
        have hb_ne : propRowsCounterModel.toLatentSpaceModel.kernelEigenbasis i ≠ 0 := fun h ↦ by
          have := propRowsCounterModel.toLatentSpaceModel.kernelEigenbasis.orthonormal.1 i
          rw [h, norm_zero] at this; norm_num at this
        exact (smul_ne_zero hi hb_ne) hb0
    have hcoeff := congrArg (fun v : Lp ℝ 2 propRowsCounterModel.μ ↦ ⟪u_star_Lp, v⟫_ℝ) heig
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_u_star_Lp, one_pow,
      mul_one] at hcoeff
    exact (mul_right_cancel₀ hinner_ne hcoeff).symm

theorem propRowsCounterModel_contRep_of_nonzero
    {i : propRowsCounterModel.toLatentSpaceModel.kernelEigenIdx}
    (hi : propRowsCounterModel.toLatentSpaceModel.kernelEigenvalues i ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x : propRowsCounterModel.X,
      propRowsCounterModel.toLatentSpaceModel.contRep
        (propRowsCounterModel.toLatentSpaceModel.kernelEigenvalues i)
        (propRowsCounterModel.toLatentSpaceModel.kernelEigenbasis i) x = c * u_star x := by
  have hκ : propRowsCounterModel.toLatentSpaceModel.kernelEigenvalues i = 7 / 12 :=
    (propRowsCounterModel_kernelEigenvalues_cases i).resolve_right hi
  have heig : propRowsCounterModel.toLatentSpaceModel.kernelOp
      (propRowsCounterModel.toLatentSpaceModel.kernelEigenbasis i) =
      propRowsCounterModel.toLatentSpaceModel.topEigenvalue •
        propRowsCounterModel.toLatentSpaceModel.kernelEigenbasis i := by
    rw [propRowsCounterModel_topEigenvalue, ← hκ]
    exact propRowsCounterModel.toLatentSpaceModel.kernelOp_kernelEigenbasis i
  obtain ⟨c, hc⟩ := propRowsCounterModel.toLatentSpaceModel.topEigenvalue_simple heig
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have := propRowsCounterModel.toLatentSpaceModel.kernelEigenbasis.orthonormal.1 i
    simp [hc, hc0] at this
  refine ⟨c, hc_ne, fun x ↦ ?_⟩
  have : propRowsCounterModel.μ.IsOpenPosMeasure := propRowsCounterModel.hμ_openPos
  have hcoe : (propRowsCounterModel.toLatentSpaceModel.kernelEigenbasis i :
      propRowsCounterModel.X → ℝ) =ᵐ[propRowsCounterModel.μ]
      ((c • u_star_Lp : Lp ℝ 2 propRowsCounterModel.μ) : propRowsCounterModel.X → ℝ) :=
    Filter.EventuallyEq.of_eq (congrArg (fun v : Lp ℝ 2 propRowsCounterModel.μ ↦
      (v : propRowsCounterModel.X → ℝ)) (by rw [hc, propRowsCounterModel_topEigenfun]))
  have hae : propRowsCounterModel.toLatentSpaceModel.contRep
      (propRowsCounterModel.toLatentSpaceModel.kernelEigenvalues i)
      (propRowsCounterModel.toLatentSpaceModel.kernelEigenbasis i) =ᵐ[propRowsCounterModel.μ]
      fun y ↦ c * u_star y := by
    filter_upwards [propRowsCounterModel.toLatentSpaceModel.contRep_ae_eq hi
        (propRowsCounterModel.toLatentSpaceModel.kernelOp_kernelEigenbasis i),
      hcoe, Lp.coeFn_smul c u_star_Lp, coeFn_u_star_Lp] with y h1 h2 h3 h4
    simpa [Pi.smul_apply, smul_eq_mul, h4] using h1.trans (h2.trans h3)
  exact congrFun (Measure.eq_of_ae_eq hae
    (propRowsCounterModel.toLatentSpaceModel.continuous_contRep _ _)
    (continuous_const.mul continuous_u_star)) x

/-! ### 3. Test Interval `B_counter = (1/4, 1)` and Rank-1 Tensor Spectral Analysis -/

/-- Test interval `B = (1 / 4, 1)` isolating the sole nonzero eigenvalue `91 / 216`. -/
noncomputable def B_counter : Set ℝ := Set.Ioo (1 / 4 : ℝ) 1

lemma B_counter_def : B_counter = Set.Ioo (1 / 4 : ℝ) 1 := by rfl

@[simp]
lemma mem_B_counter {x : ℝ} : x ∈ B_counter ↔ (1 / 4 : ℝ) < x ∧ x < 1 := by rfl

lemma measurableSet_B_counter : MeasurableSet B_counter := measurableSet_Ioo

lemma zero_notMem_closure_B_counter : (0 : ℝ) ∉ closure B_counter := by
  rw [B_counter_def, closure_Ioo (by norm_num : (1 / 4 : ℝ) ≠ 1)]
  norm_num

lemma propRowsCounterModel_blockEigenvaluePair_cases
    (p : Fin 2 × propRowsCounterModel.toLatentSpaceModel.kernelEigenIdx) :
    propRowsCounterModel.blockEigenvaluePair p = 91 / 216 ∨
      propRowsCounterModel.blockEigenvaluePair p = 0 := by
  rw [MultiClusterModel.blockEigenvaluePair_apply]
  have hp1 : p.1 = 0 ∨ p.1 = 1 := by
    cases p.1 with | mk v hv => interval_cases v <;> [left; right] <;> rfl
  have hτ : propRowsCounterModel.blockEigenvalues p.1 = 13 / 18 ∨
      propRowsCounterModel.blockEigenvalues p.1 = 0 := by
    rcases propRowsCounterModel_blockEigenvalues_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      rcases hp1 with hs | hs <;> simp [hs, h0, h1]
  rcases hτ with hτ | hτ <;> rcases propRowsCounterModel_kernelEigenvalues_cases p.2 with hκ | hκ
  · left; rw [hτ, hκ]; norm_num
  all_goals right; rw [hτ, hκ]; norm_num

theorem propRowsCounterModel_spectralMeasure_frontier_B_counter :
    propRowsCounterModel.spectralMeasure (frontier B_counter) = 0 := by
  have hfront : frontier B_counter = {1 / 4, 1} := by
    rw [B_counter_def, frontier_Ioo (by norm_num : (1 / 4 : ℝ) < 1)]
  have h0_cl : (0 : ℝ) ∉ closure (frontier B_counter) := by
    rw [isClosed_frontier.closure_eq, hfront]; norm_num
  rw [propRowsCounterModel.spectralMeasure_apply_eq_card isClosed_frontier.measurableSet h0_cl]
  have hfin_empty :
      (propRowsCounterModel.finite_blockEigenvaluePair_mem h0_cl).toFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    change propRowsCounterModel.blockEigenvaluePair p ∈ frontier B_counter at hp
    rw [hfront] at hp
    rcases propRowsCounterModel_blockEigenvaluePair_cases p with h | h <;>
      rw [h] at hp <;> norm_num at hp
  rw [hfin_empty, Finset.card_empty, Nat.cast_zero]

theorem propRowsCounterModel_nonzero_blockEigenvalue_mul_top_mem_B_counter
    (j : Fin 2) (hj : propRowsCounterModel.blockEigenvalues j ≠ 0) :
    propRowsCounterModel.blockEigenvalues j *
      propRowsCounterModel.toLatentSpaceModel.topEigenvalue ∈ B_counter := by
  have hτ := (propRowsCounterModel_blockRightEigenvec_of_nonzero hj).1
  rw [hτ, propRowsCounterModel_topEigenvalue, mem_B_counter]
  norm_num

theorem propRowsCounterModel_existsUnique_blockEigenvaluePair_mem_B_counter :
    ∃! p : Fin 2 × propRowsCounterModel.toLatentSpaceModel.kernelEigenIdx,
      propRowsCounterModel.blockEigenvaluePair p ∈ B_counter := by
  obtain ⟨j₀, hj₀, hj₀_uniq⟩ := propRowsCounterModel_existsUnique_nonzero_blockEigenvalue
  obtain ⟨i₀, hi₀, hi₀_uniq⟩ :=
    propRowsCounterModel.toLatentSpaceModel.existsUnique_kernelEigenIdx_topEigenvalue
  refine ⟨(j₀, i₀), ?_, fun p hp ↦ ?_⟩
  · dsimp only
    rw [MultiClusterModel.blockEigenvaluePair_apply, hi₀]
    exact propRowsCounterModel_nonzero_blockEigenvalue_mul_top_mem_B_counter j₀ hj₀
  · dsimp only at hp
    have hpair : propRowsCounterModel.blockEigenvaluePair p = 91 / 216 := by
      rcases propRowsCounterModel_blockEigenvaluePair_cases p with h | h
      · exact h
      · rw [h, mem_B_counter] at hp; linarith
    have hτ_ne : propRowsCounterModel.blockEigenvalues p.1 ≠ 0 := fun h0 ↦ by
      rw [MultiClusterModel.blockEigenvaluePair_apply, h0, zero_mul] at hpair; norm_num at hpair
    have hκ_ne : propRowsCounterModel.toLatentSpaceModel.kernelEigenvalues p.2 ≠ 0 := fun h0 ↦ by
      rw [MultiClusterModel.blockEigenvaluePair_apply, h0, mul_zero] at hpair; norm_num at hpair
    have hκ_eq : propRowsCounterModel.toLatentSpaceModel.kernelEigenvalues p.2 =
        propRowsCounterModel.toLatentSpaceModel.topEigenvalue := by
      rw [propRowsCounterModel_topEigenvalue]
      exact (propRowsCounterModel_kernelEigenvalues_cases p.2).resolve_right hκ_ne
    exact Prod.ext (hj₀_uniq p.1 hτ_ne) (hi₀_uniq p.2 hκ_eq)

theorem propRowsCounterModel_spectralCount_B_counter :
    propRowsCounterModel.spectralCount B_counter = 1 := by
  rw [propRowsCounterModel.spectralCount_eq_card measurableSet_B_counter
    zero_notMem_closure_B_counter]
  obtain ⟨p₀, hp₀, hp₀_uniq⟩ := propRowsCounterModel_existsUnique_blockEigenvaluePair_mem_B_counter
  have hfin : (propRowsCounterModel.finite_blockEigenvaluePair_mem
      zero_notMem_closure_B_counter).toFinset = {p₀} := by
    ext p
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    exact ⟨fun hp ↦ hp₀_uniq p hp, fun hp ↦ hp ▸ hp₀⟩
  rw [hfin, Finset.card_singleton]

theorem propRowsCounterModel_spectralMeasure_B_counter :
    propRowsCounterModel.spectralMeasure B_counter = 1 := by
  rw [propRowsCounterModel.spectralMeasure_apply_eq_card measurableSet_B_counter
      zero_notMem_closure_B_counter,
    ← propRowsCounterModel.spectralCount_eq_card measurableSet_B_counter
      zero_notMem_closure_B_counter,
    propRowsCounterModel_spectralCount_B_counter, Nat.cast_one]

/-- Every continuous tensor eigenfunction of `propRowsCounterModel` for a pair
`p` with `blockEigenvaluePair p ∈ B_counter` is a nonzero scalar multiple of the 1D limiting
coordinate `(x, s) ↦ (1 + x₀) · (1 if s = 0 else 2/3)`. -/
theorem propRowsCounterModel_tensorEigenfunCont_eq_proportional
    {p : Fin 2 × propRowsCounterModel.toLatentSpaceModel.kernelEigenIdx}
    (hpB : propRowsCounterModel.blockEigenvaluePair p ∈ B_counter) :
    ∃ α : ℝ, α ≠ 0 ∧ ∀ z : propRowsCounterModel.X × Fin 2,
      propRowsCounterModel.tensorEigenfunCont p.1 p.2 z =
        α * ((1 + z.1.1 0) * (if z.2 = 0 then (1 : ℝ) else 2 / 3)) := by
  have : IsProbabilityMeasure propRowsCounterModel.μ := propRowsCounterModel.hμ_prob
  have : IsProbabilityMeasure propRowsCounterModel.clusterMeasure :=
    propRowsCounterModel.isProbabilityMeasure_clusterMeasure
  have : IsProbabilityMeasure propRowsCounterModel.latentClusterMeasure :=
    propRowsCounterModel.isProbabilityMeasure_latentClusterMeasure
  have : propRowsCounterModel.μ.IsOpenPosMeasure := propRowsCounterModel.hμ_openPos
  let raw : propRowsCounterModel.X × Fin 2 → ℝ := fun z ↦
    (1 + z.1.1 0) * (if z.2 = 0 then (1 : ℝ) else 2 / 3)
  have hpair : propRowsCounterModel.blockEigenvaluePair p = 91 / 216 :=
    (propRowsCounterModel_blockEigenvaluePair_cases p).resolve_right fun h ↦ by
      rw [h, mem_B_counter] at hpB; linarith
  have hκ_ne : propRowsCounterModel.toLatentSpaceModel.kernelEigenvalues p.2 ≠ 0 := fun h0 ↦ by
    rw [MultiClusterModel.blockEigenvaluePair_apply, h0, mul_zero] at hpair; norm_num at hpair
  have hker : ∀ z₁ z₂ : propRowsCounterModel.X × Fin 2,
      propRowsCounterModel.blockKernel z₁ z₂ = (1 / 4 : ℝ) * raw z₁ * raw z₂ := by
    intro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩
    rw [MultiClusterModel.blockKernel_apply]
    have hK : propRowsCounterModel.K x₁ x₂ = ((1 + x₁.1 0) * (1 + x₂.1 0)) / 4 := rfl
    have hP : propRowsCounterModel.P s₁ s₂ =
        (if s₁ = 0 then (1 : ℝ) else 2 / 3) * (if s₂ = 0 then (1 : ℝ) else 2 / 3) := by
      fin_cases s₁ <;> fin_cases s₂ <;> simp [propRowsCounterModel_P]; norm_num
    rw [hK, hP]; simp only [raw]; ring
  let g : Lp ℝ 2 propRowsCounterModel.latentClusterMeasure :=
    propRowsCounterModel.tensorEigenfun p.1 p.2
  have heig : propRowsCounterModel.blockKernelOp g = (91 / 216 : ℝ) • g := by
    dsimp only [g]; rw [propRowsCounterModel.blockKernelOp_tensorEigenfun p.1 p.2, hpair]
  have hL : (propRowsCounterModel.blockKernelOp g : propRowsCounterModel.X × Fin 2 → ℝ) =ᵐ[
      propRowsCounterModel.latentClusterMeasure]
      fun z ↦ ∫ w, propRowsCounterModel.blockKernelLp (z, w) * (g : _ → ℝ) w
        ∂propRowsCounterModel.latentClusterMeasure := by
    rw [propRowsCounterModel.blockKernelOp_def]
    exact coeFn_hilbertSchmidtIntegralCLM propRowsCounterModel.blockKernelLp g
  have hR : (((91 / 216 : ℝ) • g : Lp ℝ 2 propRowsCounterModel.latentClusterMeasure) :
      propRowsCounterModel.X × Fin 2 → ℝ) =ᵐ[propRowsCounterModel.latentClusterMeasure]
      fun z ↦ (91 / 216 : ℝ) * (g : propRowsCounterModel.X × Fin 2 → ℝ) z := by
    filter_upwards [Lp.coeFn_smul (91 / 216 : ℝ) g] with z hz
    simpa [Pi.smul_apply, smul_eq_mul] using hz
  let c₁ : ℝ := (1 / 4 : ℝ) * ∫ w, raw w * (g : _ → ℝ) w ∂propRowsCounterModel.latentClusterMeasure
  let α : ℝ := (216 / 91 : ℝ) * c₁
  have hcont_ae : propRowsCounterModel.tensorEigenfunCont p.1 p.2 =ᵐ[
      propRowsCounterModel.latentClusterMeasure] fun z ↦ α * raw z := by
    have hcoe_eq : (propRowsCounterModel.blockKernelOp g :
        propRowsCounterModel.X × Fin 2 → ℝ) =ᵐ[propRowsCounterModel.latentClusterMeasure]
        ((91 / 216 : ℝ) • g : Lp ℝ 2 propRowsCounterModel.latentClusterMeasure) :=
      Filter.EventuallyEq.of_eq (congrArg (fun v : Lp ℝ 2
        propRowsCounterModel.latentClusterMeasure ↦ (v : propRowsCounterModel.X × Fin 2 → ℝ)) heig)
    filter_upwards [hcoe_eq, hL, hR,
      Measure.ae_ae_of_ae_prod propRowsCounterModel.coeFn_blockKernelLp,
      propRowsCounterModel.tensorEigenfunCont_ae_eq hκ_ne] with z h0 hzL hzR hzK hzT
    have hz_op : ∫ w, propRowsCounterModel.blockKernelLp (z, w) * (g : _ → ℝ) w
        ∂propRowsCounterModel.latentClusterMeasure = c₁ * raw z := by
      calc ∫ w, propRowsCounterModel.blockKernelLp (z, w) * (g : _ → ℝ) w
            ∂propRowsCounterModel.latentClusterMeasure
          = ∫ w, ((1 / 4 : ℝ) * raw z) * (raw w * (g : _ → ℝ) w)
              ∂propRowsCounterModel.latentClusterMeasure :=
            integral_congr_ae (hzK.mono fun w hw ↦ by
              dsimp only at hw ⊢; rw [hw, Function.uncurry, hker]; ring)
        _ = ((1 / 4 : ℝ) * raw z) * ∫ w, raw w * (g : _ → ℝ) w
              ∂propRowsCounterModel.latentClusterMeasure := integral_const_mul _ _
        _ = c₁ * raw z := by dsimp only [c₁]; ring
    have hmul : (91 / 216 : ℝ) * propRowsCounterModel.tensorEigenfunCont p.1 p.2 z =
        c₁ * raw z := by
      dsimp only [g] at hzR h0 hzL; rw [hzT, ← hzR, ← h0]; exact hzL.trans hz_op
    dsimp only [α]; linarith
  have hswap : ∀ᵐ s ∂propRowsCounterModel.clusterMeasure,
      ∀ᵐ x ∂propRowsCounterModel.μ,
        propRowsCounterModel.tensorEigenfunCont p.1 p.2 (x, s) = α * raw (x, s) := by
    rw [propRowsCounterModel.latentClusterMeasure_def] at hcont_ae
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := propRowsCounterModel.clusterMeasure)
        (ν := propRowsCounterModel.μ)).quasiMeasurePreserving.ae hcont_ae)
  have hslice_all : ∀ s : Fin 2, ∀ x : propRowsCounterModel.X,
      propRowsCounterModel.tensorEigenfunCont p.1 p.2 (x, s) = α * raw (x, s) := by
    intro s
    have hslice_ae : (fun x : propRowsCounterModel.X ↦
        propRowsCounterModel.tensorEigenfunCont p.1 p.2 (x, s)) =ᵐ[propRowsCounterModel.μ]
        fun x ↦ α * raw (x, s) := by
      by_contra hnot
      have hzero : propRowsCounterModel.clusterMeasure {s} = 0 :=
        measure_mono_null (fun t ht ↦ by simp only [Set.mem_singleton_iff] at ht; rwa [ht])
          (ae_iff.mp hswap)
      rw [propRowsCounterModel.clusterMeasure_singleton s] at hzero
      exact (ENNReal.ofReal_pos.mpr (propRowsCounterModel.hq_pos s)).ne' hzero
    have hcont_raw : Continuous fun x : propRowsCounterModel.X ↦ α * raw (x, s) := by
      have hx : Continuous fun x : propRowsCounterModel.X ↦ x.1 0 :=
        ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
          continuous_subtype_val
      dsimp only [raw]
      by_cases hs : s = 0
      · simp only [hs, ↓reduceIte]
        exact continuous_const.mul ((continuous_const.add hx).mul continuous_const)
      · simp only [hs, ↓reduceIte]
        exact continuous_const.mul ((continuous_const.add hx).mul continuous_const)
    exact congrFun (Measure.eq_of_ae_eq hslice_ae
      (propRowsCounterModel.continuous_tensorEigenfunCont_fst p.1 p.2 s) hcont_raw)
  have hα_ne : α ≠ 0 := by
    intro hα0
    have hg0 : g = 0 := by
      apply Lp.ext
      filter_upwards [propRowsCounterModel.tensorEigenfunCont_ae_eq hκ_ne,
        Lp.coeFn_zero ℝ 2 propRowsCounterModel.latentClusterMeasure] with z hz1 hz2
      have htz := hslice_all z.2 z.1
      rw [hα0, zero_mul] at htz
      exact (hz1.symm.trans (by simpa using htz)).trans hz2.symm
    have hnorm := propRowsCounterModel.blockEigenbasis.orthonormal.1 p
    rw [propRowsCounterModel.blockEigenbasis_apply p] at hnorm
    change ‖g‖ = 1 at hnorm
    rw [hg0, norm_zero] at hnorm; norm_num at hnorm
  exact ⟨α, hα_ne, fun z ↦ hslice_all z.2 z.1⟩

end Papers.arxiv_2608_11321
