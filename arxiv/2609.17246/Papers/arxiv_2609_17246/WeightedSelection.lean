module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sheldy Ombrosi and Guillermo Rey,
"Improved weighted bounds for the strong maximal function", arXiv:2609.17246 (v1),
https://arxiv.org/abs/2609.17246. Original paper copyright (c) 2026 Sheldy Ombrosi and
Guillermo Rey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.StrongMaximal.StrongWeight
public import Papers.arxiv_2609_17246.PairwiseIntersections

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted $(P_2)$ Rectangle Selection in Dimension Two

This module formalizes Corollary 2.3 of Ombrosi–Rey
(`arXiv:2609.17246v1`, Section 2), establishing weighted $(P_2)$ rectangle selection in dimension
two with quantitative bound `2 ^ (1 + 2 * p) * [w]_{A_p(\mathcal{R}_2)}`:

1. **Two-dimensional Tonelli slicing and dyadic Lebesgue differentiation**: product-measure
   slicing on `Fin 2 → ℝ` via `Measure.volume_preserving_finTwoArrow` and almost-everywhere
   convergence of averages over shrinking `DyadicGrid` intervals via
   `VitaliFamily.ae_tendsto_lintegral_div`.
2. **Almost-everywhere 1D coordinate-slice inheritance**: for `1 < p` and any dyadic strong
   Muckenhoupt weight `w ∈ A_p(\mathcal{R}_2)`, Lebesgue-almost every horizontal and vertical slice
   belongs to the one-dimensional dyadic Muckenhoupt class `A_p(\mathcal{D}_i)` with characteristic
   bounded by `dyadicStrongMuckenhouptConst 𝒟 p w`.
3. **Weighted directional strip bounds**: combining the one-dimensional dyadic weak-type `(p, p)`
   inequality (`rpow_mul_withDensity_le_dyadicMaximal1D_le`) on almost every coordinate slice with
   Tonelli's theorem yields weighted level-set bounds for the directional dyadic maximal operators.
4. **Weighted $(P_2)$ selection (`p2_weighted_selection`)**: extracting maximal rectangles `ℱ`,
   applying unweighted variational selection (`p2_variational_selection`), covering `rectShadow ℰ`
   by the two directional `1 / 4`-maximal strips (`rectShadow_sdiff_subset_maximal_strip`), and
   summing the two directional strip bounds at level `t = 1 / 4`.
5. **Concrete two-dimensional benchmark**: verifying `p2_weighted_selection` on a nested and
   crossing family of two-dimensional dyadic rectangles under the unit weight `w = 1`.

## Main declarations

* `Papers.arxiv_2609_17246.ae_dyadicMuckenhouptConst1D_slice0_le`,
  `Papers.arxiv_2609_17246.ae_isDyadicMuckenhouptWeight1D_slice0`,
  `Papers.arxiv_2609_17246.ae_dyadicMuckenhouptConst1D_slice1_le`,
  `Papers.arxiv_2609_17246.ae_isDyadicMuckenhouptWeight1D_slice1`: almost-everywhere
  one-dimensional coordinate-slice inheritance in dimension two.
* `Papers.arxiv_2609_17246.rpow_mul_withDensity_le_dyadicMaximal1D_slice0`,
  `Papers.arxiv_2609_17246.rpow_mul_withDensity_le_dyadicMaximal1D_slice1`: weighted directional
  strip weak-type `(p, p)` bounds on `Fin 2 → ℝ`.
* `Papers.arxiv_2609_17246.p2_weighted_selection`:
  Corollary 2.3, weighted $(P_2)$ selection from an arbitrary
  finite family of two-dimensional dyadic rectangles.
* `Papers.arxiv_2609_17246.dyadicStrongMuckenhouptConst_const_one`,
  `Papers.arxiv_2609_17246.isDyadicStrongMuckenhouptWeight_const_one`,
  `Papers.arxiv_2609_17246.p2_weighted_selection_nested_and_crossing_benchmark`: concrete
  benchmark evaluation.

## Source correspondence

* `\label{p2_weighted_selection}` (`arXiv:2609.17246v1`, Section 2, lines 441–503):
  `Papers.arxiv_2609_17246.ae_dyadicMuckenhouptConst1D_slice0_le`,
  `Papers.arxiv_2609_17246.ae_isDyadicMuckenhouptWeight1D_slice0`,
  `Papers.arxiv_2609_17246.ae_dyadicMuckenhouptConst1D_slice1_le`,
  `Papers.arxiv_2609_17246.ae_isDyadicMuckenhouptWeight1D_slice1`,
  `Papers.arxiv_2609_17246.rpow_mul_withDensity_le_dyadicMaximal1D_slice0`,
  `Papers.arxiv_2609_17246.rpow_mul_withDensity_le_dyadicMaximal1D_slice1`,
  `Papers.arxiv_2609_17246.p2_weighted_selection`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_17246

/-! ### 1. Tonelli Slicing and Dyadic Interval Lebesgue Differentiation -/

section SlicingAndDifferentiation

private def swapFin2 (z : Fin 2 → ℝ) : Fin 2 → ℝ := ![z 1, z 0]

private lemma swapFin2_involutive (z : Fin 2 → ℝ) : swapFin2 (swapFin2 z) = z := by
  ext i
  fin_cases i <;> rfl

private lemma swapFin2_vec (x y : ℝ) : swapFin2 ![x, y] = ![y, x] := by
  ext i
  fin_cases i <;> rfl

private lemma measurable_vec_left (y : ℝ) : Measurable fun x : ℝ ↦ (![x, y] : Fin 2 → ℝ) :=
  measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop

private lemma swapFin2_eq_comp :
    swapFin2 =
      (@MeasurableEquiv.finTwoArrow ℝ _).symm ∘ Prod.swap ∘ (@MeasurableEquiv.finTwoArrow ℝ _) := by
  ext z i
  fin_cases i <;> rfl

private lemma measurePreserving_swapFin2 :
    MeasurePreserving swapFin2 (volume : Measure (Fin 2 → ℝ)) volume := by
  rw [swapFin2_eq_comp]
  exact ((volume_preserving_finTwoArrow ℝ).symm.comp
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))).comp
    (volume_preserving_finTwoArrow ℝ)

private lemma measurableEmbedding_swapFin2 : MeasurableEmbedding swapFin2 := by
  have heq : swapFin2 =
      ((@MeasurableEquiv.finTwoArrow ℝ _).trans
        (MeasurableEquiv.prodComm.trans (@MeasurableEquiv.finTwoArrow ℝ _).symm)) := by
    ext z i
    fin_cases i <;> rfl
  rw [heq]
  exact MeasurableEquiv.measurableEmbedding _

private lemma lintegral_finTwoArrow_eq_right {g : (Fin 2 → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂volume = ∫⁻ y, ∫⁻ x, g ![x, y] ∂volume ∂volume := by
  have he : MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _).symm volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  rw [← he.lintegral_comp_emb (@MeasurableEquiv.finTwoArrow ℝ _).symm.measurableEmbedding]
  exact lintegral_prod_symm' (fun p : ℝ × ℝ ↦ g ![p.1, p.2])
    (hg.comp (@MeasurableEquiv.finTwoArrow ℝ _).symm.measurable)

private lemma ae_slice0_not_mem_of_measure_zero {A : Set (Fin 2 → ℝ)} (hA : MeasurableSet A)
    (hA0 : volume A = 0) :
    ∀ᵐ y ∂volume, ∀ᵐ x ∂volume, ![x, y] ∉ A := by
  have hprod_meas :
      Measurable fun p : ℝ × ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ![p.1, p.2] :=
    (measurable_const.indicator hA).comp (@MeasurableEquiv.finTwoArrow ℝ _).symm.measurable
  have hint0 :
      ∫⁻ y, ∫⁻ x, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ![x, y] ∂volume ∂volume = 0 := by
    rw [← lintegral_finTwoArrow_eq_right (measurable_const.indicator hA)]
    simp [lintegral_indicator, hA, hA0]
  have hae := (lintegral_eq_zero_iff hprod_meas.lintegral_prod_left').mp hint0
  filter_upwards [hae] with y hy
  have hslice_meas : MeasurableSet {x : ℝ | ![x, y] ∈ A} :=
    hA.preimage (measurable_vec_left y)
  have hvol0 : volume {x : ℝ | ![x, y] ∈ A} = 0 := by
    have hcongr : (fun x : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ![x, y]) =
        {x : ℝ | ![x, y] ∈ A}.indicator 1 := by
      ext x
      by_cases hx : ![x, y] ∈ A <;> simp [hx]
    have hy' : ∫⁻ x, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ![x, y] ∂volume = 0 := hy
    rwa [hcongr, lintegral_indicator_one hslice_meas] at hy'
  exact ae_iff.mpr (by simpa using hvol0)

private lemma withDensity_eq_lintegral_slice0 {w : (Fin 2 → ℝ) → ℝ≥0∞}
    (hw : AEMeasurable w volume) {E : Set (Fin 2 → ℝ)} (hE : MeasurableSet E) :
    (volume.withDensity w) E =
      ∫⁻ y, (volume.withDensity (fun x ↦ w ![x, y])) {x : ℝ | ![x, y] ∈ E} ∂volume := by
  let w₀ : (Fin 2 → ℝ) → ℝ≥0∞ := hw.mk w
  have hw₀m : Measurable w₀ := hw.measurable_mk
  have hw₀ae : w =ᵐ[volume] w₀ := hw.ae_eq_mk
  let N : Set (Fin 2 → ℝ) := toMeasurable volume {z | w z ≠ w₀ z}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hw₀ae
  have hae_slice : ∀ᵐ y ∂volume,
      (volume.withDensity (fun x ↦ w ![x, y])) {x : ℝ | ![x, y] ∈ E} =
        (volume.withDensity (fun x ↦ w₀ ![x, y])) {x : ℝ | ![x, y] ∈ E} := by
    filter_upwards [ae_slice0_not_mem_of_measure_zero hNm hN0] with y hy
    have hslice_ae : (fun x : ℝ ↦ w ![x, y]) =ᵐ[volume] (fun x : ℝ ↦ w₀ ![x, y]) := by
      filter_upwards [hy] with x hx
      by_contra hne
      exact hx (subset_toMeasurable _ _ hne)
    rw [withDensity_congr_ae hslice_ae]
  rw [withDensity_congr_ae hw₀ae, withDensity_apply _ hE, ← lintegral_indicator hE,
    lintegral_finTwoArrow_eq_right (hw₀m.indicator hE)]
  refine lintegral_congr_ae ?_
  filter_upwards [hae_slice] with y hy
  rw [hy]
  have hEm : MeasurableSet {x : ℝ | ![x, y] ∈ E} := hE.preimage (measurable_vec_left y)
  have hcongr : (fun x : ℝ ↦ E.indicator w₀ ![x, y]) =
      {x : ℝ | ![x, y] ∈ E}.indicator (fun x : ℝ ↦ w₀ ![x, y]) := by
    ext x
    by_cases hx : ![x, y] ∈ E <;> simp [hx]
  rw [hcongr, lintegral_indicator hEm, withDensity_apply _ hEm]

private noncomputable def lebVitaliFamily1D : VitaliFamily (volume : Measure ℝ) :=
  Vitali.vitaliFamily (volume : Measure ℝ) 6 fun x ↦ by
    refine Filter.Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
    rw [Real.volume_closedBall, Real.volume_closedBall,
      show 2 * (3 * r) = 6 * r by ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
    calc 6 * ENNReal.ofReal r
      _ = 6 * (1 * ENNReal.ofReal r) := by ring
      _ ≤ 6 * (2 * ENNReal.ofReal r) := by gcongr; norm_num

private lemma tendsto_dyadicClosure_lebVitaliFamily1D (G : DyadicGrid) (y : ℝ) :
    Tendsto
      (fun N : ℕ ↦
        Icc (G.origin (-(N : ℤ)) + (G.index (-(N : ℤ)) y : ℝ) * (2 : ℝ) ^ (-(N : ℤ)))
          (G.origin (-(N : ℤ)) + ((G.index (-(N : ℤ)) y : ℝ) + 1) * (2 : ℝ) ^ (-(N : ℤ))))
      atTop (lebVitaliFamily1D.filterAt y) := by
  let a : ℕ → ℝ := fun N ↦
    G.origin (-(N : ℤ)) + (G.index (-(N : ℤ)) y : ℝ) * (2 : ℝ) ^ (-(N : ℤ))
  let b : ℕ → ℝ := fun N ↦
    G.origin (-(N : ℤ)) + ((G.index (-(N : ℤ)) y : ℝ) + 1) * (2 : ℝ) ^ (-(N : ℤ))
  let r : ℕ → ℝ := fun N ↦ (2 : ℝ) ^ (-(N : ℤ))
  have hr_pos : ∀ N : ℕ, 0 < r N := fun N ↦ zpow_pos two_pos _
  have hab : ∀ N : ℕ, b N - a N = r N := fun N ↦ by
    dsimp [a, b, r]
    ring
  have hy_mem : ∀ N : ℕ, y ∈ Ico (a N) (b N) := fun N ↦ by
    simpa [DyadicGrid.interval_def, a, b] using G.mem_interval_index (-(N : ℤ)) y
  have hsub_ball : ∀ N : ℕ, Icc (a N) (b N) ⊆ closedBall y (r N) := by
    intro N t ht
    rw [mem_closedBall, Real.dist_eq, abs_le]
    have hya : a N ≤ y := (hy_mem N).1
    have hyb : y ≤ b N := (hy_mem N).2.le
    have hba : b N - a N = r N := hab N
    constructor <;> linarith [ht.1, ht.2]
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ ((1 / 2 : ℝ)) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine hpow.congr fun N ↦ ?_
    dsimp [r]
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [lebVitaliFamily1D.tendsto_filterAt_iff]
  refine ⟨Eventually.of_forall fun N ↦ ?_, fun ε hε ↦ ?_⟩
  · refine ⟨isClosed_Icc, ?_, r N, hsub_ball N, ?_⟩
    · rw [interior_Icc]
      exact nonempty_Ioo.mpr (by linarith [hab N, hr_pos N])
    · rw [Real.volume_closedBall, Real.volume_Icc, hab N,
        show 2 * (3 * r N) = 6 * r N by ring,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
  · filter_upwards [(tendsto_order.1 hr_tendsto).2 ε hε] with N hN
    exact (hsub_ball N).trans (closedBall_subset_closedBall hN.le)

private lemma ae_tendsto_setLAverage_dyadicInterval (G : DyadicGrid) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f volume) (h'f : (∫⁻ t, f t ∂volume) ≠ ∞) :
    ∀ᵐ y ∂volume,
      Tendsto
        (fun N : ℕ ↦ ⨍⁻ t in G.interval (-(N : ℤ)) (G.index (-(N : ℤ)) y), f t ∂volume)
        atTop (𝓝 (f y)) := by
  filter_upwards [lebVitaliFamily1D.ae_tendsto_lintegral_div hf h'f] with y hy
  refine (hy.comp (tendsto_dyadicClosure_lebVitaliFamily1D G y)).congr fun N ↦ ?_
  dsimp [Function.comp_def]
  rw [setLAverage_eq, DyadicGrid.interval_def, Measure.restrict_congr_set Ico_ae_eq_Icc.symm,
    measure_congr Ico_ae_eq_Icc.symm]

end SlicingAndDifferentiation

/-! ### 2. Almost-Everywhere 1D Coordinate-Slice Inheritance in Dimension Two -/

section SliceInheritance

private lemma measurable_setLIntegral_slice0 {g : (Fin 2 → ℝ) → ℝ≥0∞} (hg : Measurable g)
    {I : Set ℝ} (hIm : MeasurableSet I) :
    Measurable fun y : ℝ ↦ ∫⁻ x in I, g ![x, y] ∂volume := by
  have heq : (fun y : ℝ ↦ ∫⁻ x in I, g ![x, y] ∂volume) =
      fun y : ℝ ↦ ∫⁻ x, I.indicator (fun x ↦ g ![x, y]) x ∂volume := by
    ext y
    rw [lintegral_indicator hIm]
  rw [heq]
  have hprod : Measurable fun p : ℝ × ℝ ↦ I.indicator (fun x ↦ g ![x, p.2]) p.1 := by
    have hc : (fun p : ℝ × ℝ ↦ I.indicator (fun x ↦ g ![x, p.2]) p.1) =
        (I ×ˢ univ).indicator (fun p : ℝ × ℝ ↦ g ![p.1, p.2]) := by
      ext ⟨x, y⟩
      by_cases hx : x ∈ I <;> simp [hx]
    rw [hc]
    exact (hg.comp (@MeasurableEquiv.finTwoArrow ℝ _).symm.measurable).indicator
      (hIm.prod MeasurableSet.univ)
  exact hprod.lintegral_prod_left'

private lemma lintegral_setLAverage_slice0_eq {𝒟 : Fin 2 → DyadicGrid}
    {g : (Fin 2 → ℝ) → ℝ≥0∞} (hg : Measurable g) (k₀ m₀ k₁ m₁ : ℤ) :
    ∫⁻ y in (𝒟 1).interval k₁ m₁, (⨍⁻ x in (𝒟 0).interval k₀ m₀, g ![x, y] ∂volume) ∂volume =
      (volume ((𝒟 0).interval k₀ m₀))⁻¹ *
        ∫⁻ z in dyadicRect 𝒟 ![k₀, k₁] ![m₀, m₁], g z ∂volume := by
  set I : Set ℝ := (𝒟 0).interval k₀ m₀
  set J : Set ℝ := (𝒟 1).interval k₁ m₁
  set R : Set (Fin 2 → ℝ) := dyadicRect 𝒟 ![k₀, k₁] ![m₀, m₁]
  have hIm : MeasurableSet I := (𝒟 0).measurableSet_interval k₀ m₀
  have hJm : MeasurableSet J := (𝒟 1).measurableSet_interval k₁ m₁
  have hRm : MeasurableSet R := measurableSet_dyadicRect 𝒟 ![k₀, k₁] ![m₀, m₁]
  have hR_mem : ∀ x y : ℝ, ![x, y] ∈ R ↔ x ∈ I ∧ y ∈ J := by
    intro x y
    simp only [R, dyadicRect_def, mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rfl
  simp_rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul _ (measurable_setLIntegral_slice0 hg hIm)]
  congr 1
  rw [← lintegral_indicator hJm, ← lintegral_indicator hRm,
    lintegral_finTwoArrow_eq_right (hg.indicator hRm)]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ J
  · simp only [indicator_of_mem hy]
    rw [← lintegral_indicator hIm]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ I
    · simp [hx, (hR_mem x y).mpr ⟨hx, hy⟩]
    · simp [hx, show ![x, y] ∉ R from fun h ↦ hx ((hR_mem x y).mp h).1]
  · simp only [indicator_of_notMem hy]
    symm
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun x ↦ ?_)
    simp [show ![x, y] ∉ R from fun h ↦ hy ((hR_mem x y).mp h).2]

private lemma setLAverage_dyadicRect_lt_top {d : ℕ} {𝒟 : Fin d → DyadicGrid} {p : ℝ} (hp : 1 < p)
    {w : (Fin d → ℝ) → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ z ∂volume, 0 < w z ∧ w z < ∞)
    (hw_const : dyadicStrongMuckenhouptConst 𝒟 p w < ∞) (k m : Fin d → ℤ) :
    (⨍⁻ z in dyadicRect 𝒟 k m, w z ∂volume) < ∞ ∧
      (⨍⁻ z in dyadicRect 𝒟 k m, w z ^ (-(1 / (p - 1))) ∂volume) < ∞ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set R : Set (Fin d → ℝ) := dyadicRect 𝒟 k m
  have hR0 : 0 < volume R := volume_dyadicRect_pos 𝒟 k m
  have hRtop : volume R ≠ ∞ := volume_dyadicRect_ne_top 𝒟 k m
  have hprod_lt :
      (⨍⁻ z in R, w z ∂volume) *
          (⨍⁻ z in R, w z ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) < ∞ :=
    (mul_rpow_setLAverage_dyadicRect_le 𝒟 p w k m).trans_lt hw_const
  have hw_avg_pos : 0 < ⨍⁻ z in R, w z ∂volume := by
    rw [setLAverage_eq]
    refine ENNReal.div_pos (pos_iff_ne_zero.mp ?_) hRtop
    rw [lintegral_congr_ae (ae_restrict_of_ae hw_meas.ae_eq_mk),
      lintegral_pos_iff_support hw_meas.measurable_mk]
    by_contra h0
    have huniv : (volume.restrict R) univ = 0 := by
      rw [← union_compl_self (Function.support (hw_meas.mk w))]
      refine measure_union_null (nonpos_iff_eq_zero.mp (not_lt.mp h0)) (ae_iff.mpr ?_)
      have hae : ∀ᵐ z ∂volume.restrict R, z ∈ Function.support (hw_meas.mk w) := by
        filter_upwards [ae_restrict_of_ae hw_pos,
          ae_restrict_of_ae hw_meas.ae_eq_mk] with z hz hmk
        exact Function.mem_support.mpr (hmk ▸ hz.1.ne')
      exact ae_iff.mp hae
    rw [Measure.restrict_apply_univ] at huniv
    exact hR0.ne' huniv
  have hdual_avg_pos : 0 < ⨍⁻ z in R, w z ^ (-(1 / (p - 1))) ∂volume := by
    rw [setLAverage_eq]
    refine ENNReal.div_pos (pos_iff_ne_zero.mp ?_) hRtop
    have hdual_meas : AEMeasurable (fun z ↦ w z ^ (-(1 / (p - 1)))) volume :=
      hw_meas.pow_const _
    rw [lintegral_congr_ae (ae_restrict_of_ae hdual_meas.ae_eq_mk),
      lintegral_pos_iff_support hdual_meas.measurable_mk]
    by_contra h0
    have huniv : (volume.restrict R) univ = 0 := by
      rw [← union_compl_self (Function.support (hdual_meas.mk _))]
      refine measure_union_null (nonpos_iff_eq_zero.mp (not_lt.mp h0)) (ae_iff.mpr ?_)
      have hae : ∀ᵐ z ∂volume.restrict R, z ∈ Function.support (hdual_meas.mk _) := by
        filter_upwards [ae_restrict_of_ae hw_pos,
          ae_restrict_of_ae hdual_meas.ae_eq_mk] with z hz hmk
        refine Function.mem_support.mpr (hmk ▸ ?_)
        rw [ENNReal.rpow_neg]
        exact (ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hz.2.ne)).ne'
      exact ae_iff.mp hae
    rw [Measure.restrict_apply_univ] at huniv
    exact hR0.ne' huniv
  refine ⟨?_, ?_⟩
  · by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hdual_rpow_pos : (⨍⁻ z in R, w z ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) ≠ 0 :=
      (ENNReal.rpow_pos hdual_avg_pos (by
        by_contra hinf
        rw [htop, hinf, ENNReal.top_rpow_of_pos hp1, ENNReal.top_mul_top] at hprod_lt
        exact lt_irrefl ∞ hprod_lt)).ne'
    rw [htop, ENNReal.top_mul hdual_rpow_pos] at hprod_lt
    exact lt_irrefl ∞ hprod_lt
  · by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hp1, ENNReal.mul_top hw_avg_pos.ne'] at hprod_lt
    exact lt_irrefl ∞ hprod_lt

private lemma ae_slice0_dyadicMuckenhoupt_measurable {𝒟 : Fin 2 → DyadicGrid} {p : ℝ} (hp : 1 < p)
    {w₀ : (Fin 2 → ℝ) → ℝ≥0∞} (hw₀m : Measurable w₀)
    (hw₀_pos : ∀ᵐ z ∂volume, 0 < w₀ z ∧ w₀ z < ∞)
    (hw₀_const : dyadicStrongMuckenhouptConst 𝒟 p w₀ < ∞) :
    ∀ᵐ y ∂volume,
      dyadicMuckenhouptConst1D (𝒟 0) p (fun x ↦ w₀ ![x, y]) ≤
        dyadicStrongMuckenhouptConst 𝒟 p w₀ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let σ₀ : (Fin 2 → ℝ) → ℝ≥0∞ := fun z ↦ w₀ z ^ (-(1 / (p - 1)))
  have hσ₀m : Measurable σ₀ := hw₀m.pow_const _
  let Bad : Set (Fin 2 → ℝ) := toMeasurable volume {z | ¬(0 < w₀ z ∧ w₀ z < ∞)}
  have hBad_meas : MeasurableSet Bad := measurableSet_toMeasurable _ _
  have hBad0 : volume Bad = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hw₀_pos
  have hae_pos_y : ∀ᵐ y ∂volume, ∀ᵐ x ∂volume, 0 < w₀ ![x, y] ∧ w₀ ![x, y] < ∞ := by
    filter_upwards [ae_slice0_not_mem_of_measure_zero hBad_meas hBad0] with y hy
    filter_upwards [hy] with x hx
    by_contra hnot
    exact hx (subset_toMeasurable _ _ hnot)
  have h_pair : ∀ k₀ m₀ : ℤ, ∀ᵐ y ∂volume,
      (⨍⁻ x in (𝒟 0).interval k₀ m₀, w₀ ![x, y] ∂volume) *
        (⨍⁻ x in (𝒟 0).interval k₀ m₀, w₀ ![x, y] ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) ≤
      dyadicStrongMuckenhouptConst 𝒟 p w₀ := by
    intro k₀ m₀
    let I : Set ℝ := (𝒟 0).interval k₀ m₀
    have hIm : MeasurableSet I := (𝒟 0).measurableSet_interval k₀ m₀
    have hI0 : 0 < volume I := (𝒟 0).volume_interval_pos k₀ m₀
    have hItop : volume I ≠ ∞ := (𝒟 0).volume_interval_ne_top k₀ m₀
    let F : ℝ → ℝ≥0∞ := fun y ↦ ⨍⁻ x in I, w₀ ![x, y] ∂volume
    let G : ℝ → ℝ≥0∞ := fun y ↦ ⨍⁻ x in I, σ₀ ![x, y] ∂volume
    have hF_meas : Measurable F := by
      simpa only [F, setLAverage_eq] using
        (measurable_setLIntegral_slice0 hw₀m hIm).div_const (volume I)
    have hG_meas : Measurable G := by
      simpa only [G, setLAverage_eq] using
        (measurable_setLIntegral_slice0 hσ₀m hIm).div_const (volume I)
    have h_on_J : ∀ m₁ : ℤ, ∀ᵐ y ∂volume,
        y ∈ (𝒟 1).interval 0 m₁ → F y * G y ^ (p - 1) ≤ dyadicStrongMuckenhouptConst 𝒟 p w₀ := by
      intro m₁
      let J : Set ℝ := (𝒟 1).interval 0 m₁
      have hJm : MeasurableSet J := (𝒟 1).measurableSet_interval 0 m₁
      have hJtop : volume J ≠ ∞ := (𝒟 1).volume_interval_ne_top 0 m₁
      have hR₀_vol : volume (dyadicRect 𝒟 ![k₀, 0] ![m₀, m₁]) = volume I * volume J := by
        rw [volume_dyadicRect, Fin.prod_univ_two]
        simp [I, J]
      have hF_int : (∫⁻ y, J.indicator F y ∂volume) ≠ ∞ := by
        rw [lintegral_indicator hJm, lintegral_setLAverage_slice0_eq hw₀m k₀ m₀ 0 m₁,
          ← measure_mul_setLAverage w₀ (volume_dyadicRect_ne_top 𝒟 ![k₀, 0] ![m₀, m₁]),
          hR₀_vol, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hI0.ne' hItop, one_mul]
        exact ENNReal.mul_ne_top hJtop
          (setLAverage_dyadicRect_lt_top hp hw₀m.aemeasurable hw₀_pos hw₀_const
            ![k₀, 0] ![m₀, m₁]).1.ne
      have hG_int : (∫⁻ y, J.indicator G y ∂volume) ≠ ∞ := by
        rw [lintegral_indicator hJm, lintegral_setLAverage_slice0_eq hσ₀m k₀ m₀ 0 m₁,
          ← measure_mul_setLAverage σ₀ (volume_dyadicRect_ne_top 𝒟 ![k₀, 0] ![m₀, m₁]),
          hR₀_vol, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hI0.ne' hItop, one_mul]
        exact ENNReal.mul_ne_top hJtop
          (setLAverage_dyadicRect_lt_top hp hw₀m.aemeasurable hw₀_pos hw₀_const
            ![k₀, 0] ![m₀, m₁]).2.ne
      filter_upwards [ae_tendsto_setLAverage_dyadicInterval (𝒟 1)
          (hF_meas.indicator hJm).aemeasurable hF_int,
        ae_tendsto_setLAverage_dyadicInterval (𝒟 1)
          (hG_meas.indicator hJm).aemeasurable hG_int,
        hae_pos_y] with y hFy hGy hy_pos hyJ
      rw [indicator_of_mem hyJ] at hFy hGy
      have hsub_J : ∀ N : ℕ, (𝒟 1).interval (-(N : ℤ)) ((𝒟 1).index (-(N : ℤ)) y) ⊆ J := by
        intro N
        have hsub := (𝒟 1).interval_subset_interval_index (j := -(N : ℤ)) (k := 0) (by omega)
          ((𝒟 1).mem_interval_index (-(N : ℤ)) y)
        rwa [(𝒟 1).mem_interval_iff.mp hyJ] at hsub
      have hFy' :
          Tendsto
            (fun N : ℕ ↦
              ⨍⁻ z in dyadicRect 𝒟 ![k₀, -(N : ℤ)] ![m₀, (𝒟 1).index (-(N : ℤ)) y], w₀ z ∂volume)
            atTop (𝓝 (F y)) := by
        refine hFy.congr fun N ↦ ?_
        set JN : Set ℝ := (𝒟 1).interval (-(N : ℤ)) ((𝒟 1).index (-(N : ℤ)) y)
        have hJNm : MeasurableSet JN := (𝒟 1).measurableSet_interval _ _
        have hRN_vol : volume (dyadicRect 𝒟 ![k₀, -(N : ℤ)] ![m₀, (𝒟 1).index (-(N : ℤ)) y]) =
            volume I * volume JN := by
          rw [volume_dyadicRect, Fin.prod_univ_two]
          simp [I, JN]
        rw [setLAverage_eq, setLAverage_eq, hRN_vol,
          ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (.inl hI0.ne') (.inl hItop), mul_comm (volume I)⁻¹ (volume JN)⁻¹,
          mul_assoc]
        congr 1
        have hcongr_J : ∫⁻ t in JN, J.indicator F t ∂volume = ∫⁻ t in JN, F t ∂volume :=
          setLIntegral_congr_fun hJNm fun t ht ↦ indicator_of_mem (hsub_J N ht) F
        rw [hcongr_J,
          lintegral_setLAverage_slice0_eq hw₀m k₀ m₀ (-(N : ℤ)) ((𝒟 1).index (-(N : ℤ)) y)]
      have hGy' :
          Tendsto
            (fun N : ℕ ↦
              ⨍⁻ z in dyadicRect 𝒟 ![k₀, -(N : ℤ)] ![m₀, (𝒟 1).index (-(N : ℤ)) y],
                σ₀ z ∂volume)
            atTop (𝓝 (G y)) := by
        refine hGy.congr fun N ↦ ?_
        set JN : Set ℝ := (𝒟 1).interval (-(N : ℤ)) ((𝒟 1).index (-(N : ℤ)) y)
        have hJNm : MeasurableSet JN := (𝒟 1).measurableSet_interval _ _
        have hRN_vol : volume (dyadicRect 𝒟 ![k₀, -(N : ℤ)] ![m₀, (𝒟 1).index (-(N : ℤ)) y]) =
            volume I * volume JN := by
          rw [volume_dyadicRect, Fin.prod_univ_two]
          simp [I, JN]
        rw [setLAverage_eq, setLAverage_eq, hRN_vol,
          ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (.inl hI0.ne') (.inl hItop), mul_comm (volume I)⁻¹ (volume JN)⁻¹,
          mul_assoc]
        congr 1
        have hcongr_J : ∫⁻ t in JN, J.indicator G t ∂volume = ∫⁻ t in JN, G t ∂volume :=
          setLIntegral_congr_fun hJNm fun t ht ↦ indicator_of_mem (hsub_J N ht) G
        rw [hcongr_J,
          lintegral_setLAverage_slice0_eq hσ₀m k₀ m₀ (-(N : ℤ)) ((𝒟 1).index (-(N : ℤ)) y)]
      have hF_ne0 : F y ≠ 0 := by
        dsimp only [F]
        rw [setLAverage_eq]
        refine (ENNReal.div_pos (pos_iff_ne_zero.mp ?_) hItop).ne'
        change 0 < ∫⁻ x in I, (w₀ ∘ fun x ↦ ![x, y]) x ∂volume
        rw [lintegral_pos_iff_support (hw₀m.comp (measurable_vec_left y))]
        by_contra h0
        have huniv : (volume.restrict I) univ = 0 := by
          rw [← union_compl_self (Function.support (w₀ ∘ fun x ↦ ![x, y]))]
          refine measure_union_null (nonpos_iff_eq_zero.mp (not_lt.mp h0)) (ae_iff.mpr ?_)
          have hae : ∀ᵐ x ∂volume.restrict I, x ∈ Function.support (w₀ ∘ fun x ↦ ![x, y]) := by
            filter_upwards [ae_restrict_of_ae hy_pos] with x hx
            exact Function.mem_support.mpr hx.1.ne'
          exact ae_iff.mp hae
        rw [Measure.restrict_apply_univ] at huniv
        exact hI0.ne' huniv
      have hG_ne0 : G y ≠ 0 := by
        dsimp only [G]
        rw [setLAverage_eq]
        refine (ENNReal.div_pos (pos_iff_ne_zero.mp ?_) hItop).ne'
        change 0 < ∫⁻ x in I, (σ₀ ∘ fun x ↦ ![x, y]) x ∂volume
        rw [lintegral_pos_iff_support (hσ₀m.comp (measurable_vec_left y))]
        by_contra h0
        have huniv : (volume.restrict I) univ = 0 := by
          rw [← union_compl_self (Function.support (σ₀ ∘ fun x ↦ ![x, y]))]
          refine measure_union_null (nonpos_iff_eq_zero.mp (not_lt.mp h0)) (ae_iff.mpr ?_)
          have hae : ∀ᵐ x ∂volume.restrict I, x ∈ Function.support (σ₀ ∘ fun x ↦ ![x, y]) := by
            filter_upwards [ae_restrict_of_ae hy_pos] with x hx
            refine Function.mem_support.mpr ?_
            dsimp [Function.comp_def, σ₀]
            rw [ENNReal.rpow_neg]
            exact (ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hx.2.ne)).ne'
          exact ae_iff.mp hae
        rw [Measure.restrict_apply_univ] at huniv
        exact hI0.ne' huniv
      have hGp_ne0 : G y ^ (p - 1) ≠ 0 := by
        intro h0
        rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨hG0, _⟩ | ⟨_, hlt⟩
        · exact hG_ne0 hG0
        · linarith
      have hGp_tendsto :
          Tendsto
            (fun N : ℕ ↦
              (⨍⁻ z in dyadicRect 𝒟 ![k₀, -(N : ℤ)] ![m₀, (𝒟 1).index (-(N : ℤ)) y],
                σ₀ z ∂volume) ^ (p - 1))
            atTop (𝓝 (G y ^ (p - 1))) :=
        (ENNReal.continuous_rpow_const.tendsto (G y)).comp hGy'
      have hprod_tendsto :
          Tendsto
            (fun N : ℕ ↦
              (⨍⁻ z in dyadicRect 𝒟 ![k₀, -(N : ℤ)] ![m₀, (𝒟 1).index (-(N : ℤ)) y], w₀ z ∂volume) *
                (⨍⁻ z in dyadicRect 𝒟 ![k₀, -(N : ℤ)] ![m₀, (𝒟 1).index (-(N : ℤ)) y],
                  σ₀ z ∂volume) ^ (p - 1))
            atTop (𝓝 (F y * G y ^ (p - 1))) :=
        ENNReal.Tendsto.mul hFy' (.inl hF_ne0) hGp_tendsto (.inl hGp_ne0)
      exact le_of_tendsto hprod_tendsto (Eventually.of_forall fun N ↦
        mul_rpow_setLAverage_dyadicRect_le 𝒟 p w₀ ![k₀, -(N : ℤ)] ![m₀, (𝒟 1).index (-(N : ℤ)) y])
    have hall_m₁ : ∀ᵐ y ∂volume, ∀ m₁ : ℤ,
        y ∈ (𝒟 1).interval 0 m₁ → F y * G y ^ (p - 1) ≤ dyadicStrongMuckenhouptConst 𝒟 p w₀ :=
      ae_all_iff.mpr h_on_J
    filter_upwards [hall_m₁] with y hy
    exact hy ((𝒟 1).index 0 y) ((𝒟 1).mem_interval_index 0 y)
  have hall_km : ∀ᵐ y ∂volume, ∀ k₀ m₀ : ℤ,
      (⨍⁻ x in (𝒟 0).interval k₀ m₀, w₀ ![x, y] ∂volume) *
        (⨍⁻ x in (𝒟 0).interval k₀ m₀, w₀ ![x, y] ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) ≤
      dyadicStrongMuckenhouptConst 𝒟 p w₀ :=
    ae_all_iff.mpr fun k₀ ↦ ae_all_iff.mpr fun m₀ ↦ h_pair k₀ m₀
  filter_upwards [hall_km] with y hy
  exact dyadicMuckenhouptConst1D_le_iff.mpr fun k₀ m₀ ↦ hy k₀ m₀

/-- For `1 < p` and a two-dimensional dyadic strong Muckenhoupt weight `w`, Lebesgue-almost every
horizontal slice `x ↦ w ![x, y]` has one-dimensional dyadic `A_p(𝒟 0)` characteristic bounded by
`dyadicStrongMuckenhouptConst 𝒟 p w`. -/
theorem ae_dyadicMuckenhouptConst1D_slice0_le {𝒟 : Fin 2 → DyadicGrid} {p : ℝ} (hp : 1 < p)
    {w : (Fin 2 → ℝ) → ℝ≥0∞} (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w) :
    ∀ᵐ y ∂volume,
      dyadicMuckenhouptConst1D (𝒟 0) p (fun x ↦ w ![x, y]) ≤
        dyadicStrongMuckenhouptConst 𝒟 p w := by
  let w₀ : (Fin 2 → ℝ) → ℝ≥0∞ := hw.1.mk w
  have hw₀m : Measurable w₀ := hw.1.measurable_mk
  have hw₀ae : w =ᵐ[volume] w₀ := hw.1.ae_eq_mk
  have hw₀_pos : ∀ᵐ z ∂volume, 0 < w₀ z ∧ w₀ z < ∞ := by
    filter_upwards [hw.2.1, hw₀ae] with z hz hmk
    rwa [← hmk]
  have hw₀_const : dyadicStrongMuckenhouptConst 𝒟 p w₀ < ∞ := by
    rw [dyadicStrongMuckenhouptConst_congr_ae 𝒟 p hw₀ae.symm]
    exact hw.2.2
  let N : Set (Fin 2 → ℝ) := toMeasurable volume {z | w z ≠ w₀ z}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hw₀ae
  filter_upwards [ae_slice0_dyadicMuckenhoupt_measurable hp hw₀m hw₀_pos hw₀_const,
    ae_slice0_not_mem_of_measure_zero hNm hN0] with y hy hNy
  have hslice_ae : (fun x : ℝ ↦ w ![x, y]) =ᵐ[volume] (fun x : ℝ ↦ w₀ ![x, y]) := by
    filter_upwards [hNy] with x hx
    by_contra hne
    exact hx (subset_toMeasurable _ _ hne)
  rw [dyadicMuckenhouptConst1D_congr_ae (𝒟 0) p hslice_ae,
    dyadicStrongMuckenhouptConst_congr_ae 𝒟 p hw₀ae]
  exact hy

/-- For `1 < p` and a two-dimensional dyadic strong Muckenhoupt weight `w`, Lebesgue-almost every
horizontal slice `x ↦ w ![x, y]` belongs to `IsDyadicMuckenhouptWeight1D (𝒟 0) p`. -/
theorem ae_isDyadicMuckenhouptWeight1D_slice0 {𝒟 : Fin 2 → DyadicGrid} {p : ℝ} (hp : 1 < p)
    {w : (Fin 2 → ℝ) → ℝ≥0∞} (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w) :
    ∀ᵐ y ∂volume, IsDyadicMuckenhouptWeight1D (𝒟 0) p (fun x ↦ w ![x, y]) := by
  let w₀ : (Fin 2 → ℝ) → ℝ≥0∞ := hw.1.mk w
  have hw₀m : Measurable w₀ := hw.1.measurable_mk
  have hw₀ae : w =ᵐ[volume] w₀ := hw.1.ae_eq_mk
  let N : Set (Fin 2 → ℝ) := toMeasurable volume {z | w z ≠ w₀ z ∨ ¬(0 < w z ∧ w z < ∞)}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by
    refine (measure_toMeasurable _).trans ?_
    have hset : {z | w z ≠ w₀ z ∨ ¬(0 < w z ∧ w z < ∞)} =
        {z | ¬(w z = w₀ z ∧ 0 < w z ∧ w z < ∞)} := by
      ext z
      simp only [mem_ofPred_eq]
      tauto
    rw [hset]
    refine (ae_iff (μ := volume)).mp ?_
    filter_upwards [hw₀ae, hw.2.1] with z hmk hz
    exact ⟨hmk, hz⟩
  filter_upwards [ae_dyadicMuckenhouptConst1D_slice0_le hp hw,
    ae_slice0_not_mem_of_measure_zero hNm hN0] with y hy_const hNy
  have hslice_ae : (fun x : ℝ ↦ w ![x, y]) =ᵐ[volume] (fun x : ℝ ↦ w₀ ![x, y]) := by
    filter_upwards [hNy] with x hx
    by_contra hne
    exact hx (subset_toMeasurable _ _ (Or.inl hne))
  have hslice_pos : ∀ᵐ x ∂volume, 0 < w ![x, y] ∧ w ![x, y] < ∞ := by
    filter_upwards [hNy] with x hx
    by_contra hnot
    exact hx (subset_toMeasurable _ _ (Or.inr hnot))
  exact ⟨(hw₀m.comp (measurable_vec_left y)).aemeasurable.congr hslice_ae.symm, hslice_pos,
    hy_const.trans_lt hw.2.2⟩

private lemma dyadicStrongMuckenhouptConst_swapFin2 (𝒟 : Fin 2 → DyadicGrid) (p : ℝ)
    (w : (Fin 2 → ℝ) → ℝ≥0∞) :
    dyadicStrongMuckenhouptConst (fun i : Fin 2 ↦ 𝒟 (1 - i)) p (fun z ↦ w (swapFin2 z)) =
      dyadicStrongMuckenhouptConst 𝒟 p w := by
  let e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun k ↦ ![k 1, k 0]
      invFun := fun k ↦ ![k 1, k 0]
      left_inv := fun k ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun k ↦ by ext i; fin_cases i <;> rfl }
  rw [dyadicStrongMuckenhouptConst_def, dyadicStrongMuckenhouptConst_def, ← e.iSup_comp]
  refine iSup_congr fun k ↦ ?_
  rw [← e.iSup_comp]
  refine iSup_congr fun m ↦ ?_
  set R : Set (Fin 2 → ℝ) := dyadicRect (fun i : Fin 2 ↦ 𝒟 (1 - i)) (e k) (e m)
  set R' : Set (Fin 2 → ℝ) := dyadicRect 𝒟 k m
  have hpre : swapFin2 ⁻¹' R' = R := by
    ext z
    simp only [mem_preimage, R, R', e, swapFin2, dyadicRect_def, mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    tauto
  have hvol : volume R = volume R' := by
    rw [← hpre]
    exact measurePreserving_swapFin2.measure_preimage
      (measurableSet_dyadicRect 𝒟 k m).nullMeasurableSet
  have havg : ∀ g : (Fin 2 → ℝ) → ℝ≥0∞,
      ⨍⁻ z in R, g (swapFin2 z) ∂volume = ⨍⁻ z in R', g z ∂volume := fun g ↦ by
    rw [setLAverage_eq, setLAverage_eq, hvol, ← hpre]
    congr 1
    exact measurePreserving_swapFin2.setLIntegral_comp_preimage_emb
      measurableEmbedding_swapFin2 g R'
  rw [havg w, havg (fun z ↦ w z ^ (-(1 / (p - 1))))]

private lemma isDyadicStrongMuckenhouptWeight_swapFin2 {𝒟 : Fin 2 → DyadicGrid} {p : ℝ}
    {w : (Fin 2 → ℝ) → ℝ≥0∞} (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w) :
    IsDyadicStrongMuckenhouptWeight (fun i : Fin 2 ↦ 𝒟 (1 - i)) p (fun z ↦ w (swapFin2 z)) := by
  refine ⟨hw.1.comp_quasiMeasurePreserving measurePreserving_swapFin2.quasiMeasurePreserving,
    measurePreserving_swapFin2.quasiMeasurePreserving.ae hw.2.1, ?_⟩
  rw [dyadicStrongMuckenhouptConst_swapFin2]
  exact hw.2.2

/-- For `1 < p` and a two-dimensional dyadic strong Muckenhoupt weight `w`, Lebesgue-almost every
vertical slice `y ↦ w ![x, y]` has one-dimensional dyadic `A_p(𝒟 1)` characteristic bounded by
`dyadicStrongMuckenhouptConst 𝒟 p w`. -/
theorem ae_dyadicMuckenhouptConst1D_slice1_le {𝒟 : Fin 2 → DyadicGrid} {p : ℝ} (hp : 1 < p)
    {w : (Fin 2 → ℝ) → ℝ≥0∞} (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w) :
    ∀ᵐ x ∂volume,
      dyadicMuckenhouptConst1D (𝒟 1) p (fun y ↦ w ![x, y]) ≤
        dyadicStrongMuckenhouptConst 𝒟 p w := by
  have h := ae_dyadicMuckenhouptConst1D_slice0_le hp (isDyadicStrongMuckenhouptWeight_swapFin2 hw)
  rw [dyadicStrongMuckenhouptConst_swapFin2] at h
  have h𝒟1 : 𝒟 (1 - 0) = 𝒟 1 := by simp
  rw [h𝒟1] at h
  filter_upwards [h] with x hx
  simpa only [swapFin2_vec] using hx

/-- For `1 < p` and a two-dimensional dyadic strong Muckenhoupt weight `w`, Lebesgue-almost every
vertical slice `y ↦ w ![x, y]` belongs to `IsDyadicMuckenhouptWeight1D (𝒟 1) p`. -/
theorem ae_isDyadicMuckenhouptWeight1D_slice1 {𝒟 : Fin 2 → DyadicGrid} {p : ℝ} (hp : 1 < p)
    {w : (Fin 2 → ℝ) → ℝ≥0∞} (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w) :
    ∀ᵐ x ∂volume, IsDyadicMuckenhouptWeight1D (𝒟 1) p (fun y ↦ w ![x, y]) := by
  have h := ae_isDyadicMuckenhouptWeight1D_slice0 hp (isDyadicStrongMuckenhouptWeight_swapFin2 hw)
  have h𝒟1 : 𝒟 (1 - 0) = 𝒟 1 := by simp
  rw [h𝒟1] at h
  filter_upwards [h] with x hx
  simpa only [swapFin2_vec] using hx

end SliceInheritance

/-! ### 3. Weighted Directional Strip Bounds -/

section WeightedDirectionalStrips

private lemma measurableSet_dyadicMaximal1D_strip0 (G : DyadicGrid) {E : Set (Fin 2 → ℝ)}
    (hE : MeasurableSet E) (t : ℝ) :
    MeasurableSet
      {z : Fin 2 → ℝ |
        ENNReal.ofReal t ≤
          dyadicMaximal1D G (fun s ↦ E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, z 1]) (z 0)} := by
  refine measurableSet_le measurable_const ?_
  have hterm : ∀ k m : ℤ, Measurable fun z : Fin 2 → ℝ ↦
      (G.interval k m).indicator
        (fun _ ↦ ⨍⁻ s in G.interval k m,
          ‖E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, z 1]‖ₑ ∂volume) (z 0) := by
    intro k m
    let I : Set ℝ := G.interval k m
    have hIm : MeasurableSet I := G.measurableSet_interval k m
    have hprod : Measurable fun p : (Fin 2 → ℝ) × ℝ ↦
        I.indicator (fun s ↦ ‖E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, p.1 1]‖ₑ) p.2 := by
      have hcongr : (fun p : (Fin 2 → ℝ) × ℝ ↦
          I.indicator (fun s ↦ ‖E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, p.1 1]‖ₑ) p.2) =
          (univ ×ˢ I).indicator
            (fun p : (Fin 2 → ℝ) × ℝ ↦
              ‖E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![p.2, p.1 1]‖ₑ) := by
        ext ⟨z, s⟩
        by_cases hs : s ∈ I <;> simp [hs]
      rw [hcongr]
      refine Measurable.indicator ?_ (MeasurableSet.univ.prod hIm)
      have hvec : Measurable fun p : (Fin 2 → ℝ) × ℝ ↦ (![p.2, p.1 1] : Fin 2 → ℝ) :=
        measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop
      exact ((measurable_const.indicator hE).comp hvec).eNorm
    have hint_meas : Measurable fun z : Fin 2 → ℝ ↦
        ∫⁻ s in I, ‖E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, z 1]‖ₑ ∂volume := by
      have heq : (fun z : Fin 2 → ℝ ↦
          ∫⁻ s in I, ‖E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, z 1]‖ₑ ∂volume) =
          fun z : Fin 2 → ℝ ↦
            ∫⁻ s, I.indicator
              (fun s ↦ ‖E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, z 1]‖ₑ) s ∂volume := by
        ext z
        rw [lintegral_indicator hIm]
      rw [heq]
      exact hprod.lintegral_prod_right'
    have havg_meas : Measurable fun z : Fin 2 → ℝ ↦
        ⨍⁻ s in I, ‖E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, z 1]‖ₑ ∂volume := by
      simpa only [setLAverage_eq] using hint_meas.div_const (volume I)
    have hset_meas : MeasurableSet {z : Fin 2 → ℝ | z 0 ∈ I} := hIm.preimage (measurable_pi_apply 0)
    have hind_eq : (fun z : Fin 2 → ℝ ↦
        I.indicator
          (fun _ ↦ ⨍⁻ s in I, ‖E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, z 1]‖ₑ ∂volume) (z 0)) =
        {z : Fin 2 → ℝ | z 0 ∈ I}.indicator
          (fun z : Fin 2 → ℝ ↦
            ⨍⁻ s in I, ‖E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, z 1]‖ₑ ∂volume) := by
      ext z
      by_cases hz : z 0 ∈ I <;> simp [hz]
    rw [hind_eq]
    exact havg_meas.indicator hset_meas
  have hk_eq : ∀ k : ℤ,
      (fun z : Fin 2 → ℝ ↦
        ⨍⁻ s in G.interval k (G.index k (z 0)),
          ‖E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, z 1]‖ₑ ∂volume) =
      fun z : Fin 2 → ℝ ↦
        ⨆ m : ℤ, (G.interval k m).indicator
          (fun _ ↦ ⨍⁻ s in G.interval k m,
            ‖E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, z 1]‖ₑ ∂volume) (z 0) := by
    intro k
    ext z
    refine le_antisymm ?_ ?_
    · exact le_iSup_of_le (G.index k (z 0)) (by simp [G.mem_interval_index k (z 0)])
    · refine iSup_le fun m ↦ ?_
      by_cases hm : z 0 ∈ G.interval k m
      · rw [indicator_of_mem hm, G.mem_interval_iff.mp hm]
      · simp [hm]
  have hmax_eq :
      (fun z : Fin 2 → ℝ ↦
        dyadicMaximal1D G (fun s ↦ E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, z 1]) (z 0)) =
      fun z : Fin 2 → ℝ ↦
        ⨆ k : ℤ, ⨆ m : ℤ, (G.interval k m).indicator
          (fun _ ↦ ⨍⁻ s in G.interval k m,
            ‖E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, z 1]‖ₑ ∂volume) (z 0) := by
    ext z
    rw [dyadicMaximal1D_def]
    exact iSup_congr fun k ↦ congrFun (hk_eq k) z
  rw [hmax_eq]
  exact Measurable.iSup fun k ↦ Measurable.iSup fun m ↦ hterm k m

/-- **Weighted horizontal directional strip bound.** For `1 < p`, a two-dimensional dyadic strong
Muckenhoupt weight `w`, any measurable `E : Set (Fin 2 → ℝ)`, and `t > 0`,
`ENNReal.ofReal t ^ p * (volume.withDensity w) {z | ENNReal.ofReal t ≤ M₁(1_E)(z)} ≤
dyadicStrongMuckenhouptConst 𝒟 p w * (volume.withDensity w) E`. -/
theorem rpow_mul_withDensity_le_dyadicMaximal1D_slice0 {𝒟 : Fin 2 → DyadicGrid} {p : ℝ} (hp : 1 < p)
    {w : (Fin 2 → ℝ) → ℝ≥0∞} (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w)
    {E : Set (Fin 2 → ℝ)} (hE : MeasurableSet E) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ^ p *
        (volume.withDensity w)
          {z : Fin 2 → ℝ |
            ENNReal.ofReal t ≤
              dyadicMaximal1D (𝒟 0)
                (fun s ↦ E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, z 1]) (z 0)} ≤
      dyadicStrongMuckenhouptConst 𝒟 p w * (volume.withDensity w) E := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let S₀ : Set (Fin 2 → ℝ) :=
    {z : Fin 2 → ℝ |
      ENNReal.ofReal t ≤
        dyadicMaximal1D (𝒟 0) (fun s ↦ E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, z 1]) (z 0)}
  have hS₀m : MeasurableSet S₀ := measurableSet_dyadicMaximal1D_strip0 (𝒟 0) hE t
  rw [withDensity_eq_lintegral_slice0 hw.1 hS₀m, withDensity_eq_lintegral_slice0 hw.1 hE,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top),
    ← lintegral_const_mul' _ _ hw.2.2.ne]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_isDyadicMuckenhouptWeight1D_slice0 hp hw,
    ae_dyadicMuckenhouptConst1D_slice0_le hp hw] with y hwy hyC
  let f_y : ℝ → ℝ := fun s ↦ E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, y]
  have hslice_S₀ :
      {x : ℝ | ![x, y] ∈ S₀} = {x : ℝ | ENNReal.ofReal t ≤ dyadicMaximal1D (𝒟 0) f_y x} := by
    ext x
    simp [S₀, f_y]
  have hslice_Em : MeasurableSet {x : ℝ | ![x, y] ∈ E} := hE.preimage (measurable_vec_left y)
  have hint_fy : ∫⁻ x, ‖f_y x‖ₑ ^ p ∂(volume.withDensity (fun x ↦ w ![x, y])) =
      (volume.withDensity (fun x ↦ w ![x, y])) {x : ℝ | ![x, y] ∈ E} := by
    have hcongr : (fun x : ℝ ↦ ‖f_y x‖ₑ ^ p) =
        {x : ℝ | ![x, y] ∈ E}.indicator 1 := by
      ext x
      by_cases hx : ![x, y] ∈ E
      · simp [f_y, hx, ENNReal.one_rpow]
      · simp [f_y, hx, ENNReal.zero_rpow_of_pos hp_pos]
    rw [hcongr, lintegral_indicator_one hslice_Em]
  rw [hslice_S₀]
  exact (rpow_mul_withDensity_le_dyadicMaximal1D_le hp hwy.1 hwy.2.1 f_y ht).trans
    (hint_fy ▸ mul_le_mul_left hyC _)

/-- **Weighted vertical directional strip bound.** For `1 < p`, a two-dimensional dyadic strong
Muckenhoupt weight `w`, any measurable `E : Set (Fin 2 → ℝ)`, and `t > 0`,
`ENNReal.ofReal t ^ p * (volume.withDensity w) {z | ENNReal.ofReal t ≤ M₂(1_E)(z)} ≤
dyadicStrongMuckenhouptConst 𝒟 p w * (volume.withDensity w) E`. -/
theorem rpow_mul_withDensity_le_dyadicMaximal1D_slice1 {𝒟 : Fin 2 → DyadicGrid} {p : ℝ} (hp : 1 < p)
    {w : (Fin 2 → ℝ) → ℝ≥0∞} (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w)
    {E : Set (Fin 2 → ℝ)} (hE : MeasurableSet E) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ^ p *
        (volume.withDensity w)
          {z : Fin 2 → ℝ |
            ENNReal.ofReal t ≤
              dyadicMaximal1D (𝒟 1)
                (fun s ↦ E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![z 0, s]) (z 1)} ≤
      dyadicStrongMuckenhouptConst 𝒟 p w * (volume.withDensity w) E := by
  let 𝒟' : Fin 2 → DyadicGrid := fun i ↦ 𝒟 (1 - i)
  let w' : (Fin 2 → ℝ) → ℝ≥0∞ := fun z ↦ w (swapFin2 z)
  let E' : Set (Fin 2 → ℝ) := swapFin2 ⁻¹' E
  have hE'm : MeasurableSet E' := hE.preimage measurePreserving_swapFin2.measurable
  have h := rpow_mul_withDensity_le_dyadicMaximal1D_slice0 (𝒟 := 𝒟') hp
    (isDyadicStrongMuckenhouptWeight_swapFin2 hw) hE'm ht
  rw [dyadicStrongMuckenhouptConst_swapFin2] at h
  have hwith : ∀ S : Set (Fin 2 → ℝ), MeasurableSet S →
      (volume.withDensity w') (swapFin2 ⁻¹' S) = (volume.withDensity w) S := by
    intro S hSm
    rw [withDensity_apply _ (hSm.preimage measurePreserving_swapFin2.measurable),
      withDensity_apply _ hSm,
      ← measurePreserving_swapFin2.setLIntegral_comp_preimage_emb measurableEmbedding_swapFin2 w S]
  have hstrip_pre :
      swapFin2 ⁻¹'
        {z : Fin 2 → ℝ |
          ENNReal.ofReal t ≤
            dyadicMaximal1D (𝒟 1) (fun s ↦ E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![z 0, s]) (z 1)} =
      {z : Fin 2 → ℝ |
        ENNReal.ofReal t ≤
          dyadicMaximal1D (𝒟' 0) (fun s ↦ E'.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, z 1]) (z 0)} := by
    ext z
    have h𝒟'0 : 𝒟' 0 = 𝒟 1 := by simp [𝒟']
    have hswap0 : swapFin2 z 0 = z 1 := rfl
    have hswap1 : swapFin2 z 1 = z 0 := rfl
    have hind : (fun s : ℝ ↦ E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![z 1, s]) =
        fun s : ℝ ↦ E'.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, z 1] := by
      ext s
      by_cases hs : ![z 1, s] ∈ E
      · have hs' : ![s, z 1] ∈ E' := by
          change swapFin2 ![s, z 1] ∈ E
          rwa [swapFin2_vec]
        simp [hs, hs']
      · have hs' : ![s, z 1] ∉ E' := by
          change swapFin2 ![s, z 1] ∉ E
          rwa [swapFin2_vec]
        simp [hs, hs']
    simp only [mem_preimage, mem_ofPred_eq, h𝒟'0, hswap0, hswap1, hind]
  rw [← hwith E hE,
    ← hwith _ (by
      have hcongr :
          {z : Fin 2 → ℝ |
            ENNReal.ofReal t ≤
              dyadicMaximal1D (𝒟 1) (fun s ↦ E.indicator (1 : (Fin 2 → ℝ) → ℝ) ![z 0, s]) (z 1)} =
          swapFin2 ⁻¹'
            {z : Fin 2 → ℝ |
              ENNReal.ofReal t ≤
                dyadicMaximal1D (𝒟' 0)
                  (fun s ↦ E'.indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, z 1]) (z 0)} := by
        rw [← hstrip_pre]
        ext z
        simp [swapFin2_involutive]
      rw [hcongr]
      exact (measurableSet_dyadicMaximal1D_strip0 (𝒟' 0) hE'm t).preimage
        measurePreserving_swapFin2.measurable),
    hstrip_pre]
  exact h

end WeightedDirectionalStrips

/-! ### 4. Weighted $(P_2)$ Selection (Corollary 2.3) -/

section WeightedSelection

/-- **Weighted $(P_2)$ Selection (`\label{p2_weighted_selection}`, Corollary 2.3).**
Given `1 < p`, a two-dimensional dyadic strong Muckenhoupt weight `w ∈ A_p(\mathcal{R}_2)`, and any
finite family `ℰ` of two-dimensional dyadic rectangles over `𝒟`, there exists a subcollection
`𝒢 ⊆ ℰ` satisfying Property `(P_2)` with respect to Lebesgue measure such that
`w(sh(ℰ)) ≤ 2 ^ (1 + 2 * p) * [w]_{A_p(\mathcal{R}_2)} * w(sh(𝒢))`. -/
theorem p2_weighted_selection {𝒟 : Fin 2 → DyadicGrid} {p : ℝ} (hp : 1 < p)
    {w : (Fin 2 → ℝ) → ℝ≥0∞} (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w)
    (ℰ : Finset (Set (Fin 2 → ℝ))) (hℰ : ∀ R ∈ ℰ, IsDyadicRect 𝒟 R) :
    ∃ 𝒢 ⊆ ℰ, IsP2Family volume 𝒢 ∧
      (volume.withDensity w) (rectShadow ℰ) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (1 + 2 * p)) * dyadicStrongMuckenhouptConst 𝒟 p w *
          (volume.withDensity w) (rectShadow 𝒢) := by
  let ℱ : Finset (Set (Fin 2 → ℝ)) := maximalRects ℰ
  have hℱℰ : ℱ ⊆ ℰ := maximalRects_subset ℰ
  have hℱ_rect : ∀ R ∈ ℱ, IsAxisParallelRect 2 R := fun R hR ↦
    (hℰ R (hℱℰ hR)).isAxisParallelRect
  obtain ⟨𝒢, h𝒢ℱ, hP2, hrem⟩ := p2_variational_selection ℱ hℱ_rect
  have h𝒢ℰ : 𝒢 ⊆ ℰ := h𝒢ℱ.trans hℱℰ
  refine ⟨𝒢, h𝒢ℰ, hP2, ?_⟩
  let S₁ : Set (Fin 2 → ℝ) :=
    {z : Fin 2 → ℝ |
      ENNReal.ofReal (1 / 4) ≤
        dyadicMaximal1D (𝒟 0)
          (fun s ↦ (rectShadow 𝒢).indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, z 1]) (z 0)}
  let S₂ : Set (Fin 2 → ℝ) :=
    {z : Fin 2 → ℝ |
      ENNReal.ofReal (1 / 4) ≤
        dyadicMaximal1D (𝒟 1)
          (fun t ↦ (rectShadow 𝒢).indicator (1 : (Fin 2 → ℝ) → ℝ) ![z 0, t]) (z 1)}
  have hq_eq : ENNReal.ofReal (1 / 4) = (1 / 4 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have hcov : rectShadow ℰ ⊆ S₁ ∪ S₂ := by
    intro x hx
    rcases rectShadow_sdiff_subset_maximal_strip hℰ h𝒢ℱ hrem hx with h1 | h2
    · left
      dsimp only [S₁, mem_ofPred_eq]
      rwa [hq_eq]
    · right
      dsimp only [S₂, mem_ofPred_eq]
      rwa [hq_eq]
  have h𝒢_meas : MeasurableSet (rectShadow 𝒢) :=
    MeasurableSet.biUnion 𝒢.countable_toSet fun R hR ↦ (hℰ R (h𝒢ℰ hR)).measurableSet
  have hS₁_bound :
      ENNReal.ofReal (1 / 4) ^ p * (volume.withDensity w) S₁ ≤
        dyadicStrongMuckenhouptConst 𝒟 p w * (volume.withDensity w) (rectShadow 𝒢) :=
    rpow_mul_withDensity_le_dyadicMaximal1D_slice0 hp hw h𝒢_meas (by norm_num)
  have hS₂_bound :
      ENNReal.ofReal (1 / 4) ^ p * (volume.withDensity w) S₂ ≤
        dyadicStrongMuckenhouptConst 𝒟 p w * (volume.withDensity w) (rectShadow 𝒢) :=
    rpow_mul_withDensity_le_dyadicMaximal1D_slice1 hp hw h𝒢_meas (by norm_num)
  have hsum_bound :
      ENNReal.ofReal (1 / 4) ^ p * (volume.withDensity w) (rectShadow ℰ) ≤
        2 * (dyadicStrongMuckenhouptConst 𝒟 p w * (volume.withDensity w) (rectShadow 𝒢)) := by
    calc ENNReal.ofReal (1 / 4) ^ p * (volume.withDensity w) (rectShadow ℰ)
      _ ≤ ENNReal.ofReal (1 / 4) ^ p * (volume.withDensity w) (S₁ ∪ S₂) :=
          mul_le_mul_right (measure_mono hcov) _
      _ ≤ ENNReal.ofReal (1 / 4) ^ p *
            ((volume.withDensity w) S₁ + (volume.withDensity w) S₂) :=
          mul_le_mul_right (measure_union_le S₁ S₂) _
      _ = ENNReal.ofReal (1 / 4) ^ p * (volume.withDensity w) S₁ +
            ENNReal.ofReal (1 / 4) ^ p * (volume.withDensity w) S₂ :=
          mul_add _ _ _
      _ ≤ dyadicStrongMuckenhouptConst 𝒟 p w * (volume.withDensity w) (rectShadow 𝒢) +
            dyadicStrongMuckenhouptConst 𝒟 p w * (volume.withDensity w) (rectShadow 𝒢) :=
          add_le_add hS₁_bound hS₂_bound
      _ = 2 * (dyadicStrongMuckenhouptConst 𝒟 p w * (volume.withDensity w) (rectShadow 𝒢)) :=
          (two_mul _).symm
  have hrpow_quarter : ENNReal.ofReal (1 / 4 : ℝ) ^ p = ENNReal.ofReal ((1 / 4 : ℝ) ^ p) :=
    ENNReal.ofReal_rpow_of_pos (by norm_num)
  have hcancel :
      ENNReal.ofReal ((2 : ℝ) ^ (2 * p)) * ENNReal.ofReal (1 / 4) ^ p = 1 := by
    rw [hrpow_quarter, ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
      show (2 : ℝ) ^ (2 * p) * (1 / 4 : ℝ) ^ p = 1 by
        rw [Real.rpow_mul two_pos.le, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
          ← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num,
      ENNReal.ofReal_one]
  have hconst_eq :
      ENNReal.ofReal ((2 : ℝ) ^ (2 * p)) *
          (2 * (dyadicStrongMuckenhouptConst 𝒟 p w * (volume.withDensity w) (rectShadow 𝒢))) =
        ENNReal.ofReal ((2 : ℝ) ^ (1 + 2 * p)) * dyadicStrongMuckenhouptConst 𝒟 p w *
          (volume.withDensity w) (rectShadow 𝒢) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
      show (2 : ℝ) ^ (2 * p) * 2 = (2 : ℝ) ^ (1 + 2 * p) by
        conv_lhs => rhs; rw [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add two_pos, add_comm]]
  calc (volume.withDensity w) (rectShadow ℰ)
    _ = (ENNReal.ofReal ((2 : ℝ) ^ (2 * p)) * ENNReal.ofReal (1 / 4) ^ p) *
          (volume.withDensity w) (rectShadow ℰ) := by
        rw [hcancel, one_mul]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * p)) *
          (ENNReal.ofReal (1 / 4) ^ p * (volume.withDensity w) (rectShadow ℰ)) :=
        mul_assoc _ _ _
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * p)) *
          (2 * (dyadicStrongMuckenhouptConst 𝒟 p w * (volume.withDensity w) (rectShadow 𝒢))) :=
        mul_le_mul_right hsum_bound _
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + 2 * p)) * dyadicStrongMuckenhouptConst 𝒟 p w *
          (volume.withDensity w) (rectShadow 𝒢) :=
        hconst_eq

end WeightedSelection

/-! ### 5. Concrete Two-Dimensional Benchmarks -/

section Benchmarks

/-- The constant unit weight `w ≡ 1` has `dyadicStrongMuckenhouptConst 𝒟 p (fun _ ↦ 1) = 1` for
every grid tuple `𝒟` and `1 < p`. -/
theorem dyadicStrongMuckenhouptConst_const_one {d : ℕ} (𝒟 : Fin d → DyadicGrid) {p : ℝ}
    (hp : 1 < p) :
    dyadicStrongMuckenhouptConst 𝒟 p (fun _ : Fin d → ℝ ↦ (1 : ℝ≥0∞)) = 1 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine le_antisymm ?_ (one_le_dyadicStrongMuckenhouptConst hp aemeasurable_const
    (.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩))
  refine dyadicStrongMuckenhouptConst_le_iff.mpr fun k m ↦ ?_
  have hR0 : (volume (dyadicRect 𝒟 k m)) ≠ 0 := (volume_dyadicRect_pos 𝒟 k m).ne'
  have hRtop : (volume (dyadicRect 𝒟 k m)) ≠ ∞ := volume_dyadicRect_ne_top 𝒟 k m
  simp only [ENNReal.one_rpow, setLAverage_one hR0 hRtop, mul_one, le_refl]

/-- The constant unit weight `w ≡ 1` belongs to `IsDyadicStrongMuckenhouptWeight 𝒟 p` for every
grid tuple `𝒟` and `1 < p`. -/
theorem isDyadicStrongMuckenhouptWeight_const_one {d : ℕ} (𝒟 : Fin d → DyadicGrid) {p : ℝ}
    (hp : 1 < p) :
    IsDyadicStrongMuckenhouptWeight 𝒟 p (fun _ : Fin d → ℝ ↦ (1 : ℝ≥0∞)) := by
  refine ⟨aemeasurable_const, .of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩, ?_⟩
  rw [dyadicStrongMuckenhouptConst_const_one 𝒟 hp]
  exact ENNReal.one_lt_top

/-- Concrete benchmark on `ℝ²` for Corollary 2.3 (`p2_weighted_selection`): for the three
standard dyadic rectangles `R₁ = [0, 1) × [0, 1)`, `R₂ = [0, 2) × [0, 2)`, and
`R₃ = [1, 2) × [0, 4)`, `ℰ = {R₁, R₂, R₃}` fails `(P₂)` (since `R₁ ⊆ R₂`), `rectShadow ℰ` has
unit-weighted measure `6`, and `p2_weighted_selection` at `p = 2, w ≡ 1` produces a `(P₂)`
subfamily `𝒢 ⊆ ℰ` satisfying `6 ≤ 32 * 1 * volume (rectShadow 𝒢)`. -/
theorem p2_weighted_selection_nested_and_crossing_benchmark :
    let _ := Classical.decEq (Set (Fin 2 → ℝ))
    let 𝒟 : Fin 2 → DyadicGrid := fun _ ↦ DyadicGrid.standard
    let R₁ : Set (Fin 2 → ℝ) := dyadicRect 𝒟 ![0, 0] ![0, 0]
    let R₂ : Set (Fin 2 → ℝ) := dyadicRect 𝒟 ![1, 1] ![0, 0]
    let R₃ : Set (Fin 2 → ℝ) := dyadicRect 𝒟 ![0, 2] ![1, 0]
    let ℰ : Finset (Set (Fin 2 → ℝ)) := {R₁, R₂, R₃}
    let w : (Fin 2 → ℝ) → ℝ≥0∞ := fun _ ↦ 1
    (∀ R ∈ ℰ, IsDyadicRect 𝒟 R) ∧
      ¬ IsP2Family volume ℰ ∧
      (volume.withDensity w) (rectShadow ℰ) = 6 ∧
      ∃ 𝒢 ⊆ ℰ, IsP2Family volume 𝒢 ∧
        (volume.withDensity w) (rectShadow ℰ) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (1 + 2 * (2 : ℝ))) * dyadicStrongMuckenhouptConst 𝒟 2 w *
            (volume.withDensity w) (rectShadow 𝒢) := by
  classical
  let 𝒟 : Fin 2 → DyadicGrid := fun _ ↦ DyadicGrid.standard
  let R₁ : Set (Fin 2 → ℝ) := dyadicRect 𝒟 ![0, 0] ![0, 0]
  let R₂ : Set (Fin 2 → ℝ) := dyadicRect 𝒟 ![1, 1] ![0, 0]
  let R₃ : Set (Fin 2 → ℝ) := dyadicRect 𝒟 ![0, 2] ![1, 0]
  let ℰ : Finset (Set (Fin 2 → ℝ)) := {R₁, R₂, R₃}
  let w : (Fin 2 → ℝ) → ℝ≥0∞ := fun _ ↦ 1
  have hℰ : ∀ R ∈ ℰ, IsDyadicRect 𝒟 R := by
    intro R hR
    simp only [ℰ, Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl <;> exact dyadicRect_isDyadicRect _ _ _
  have hR₁_eq : R₁ = Set.univ.pi ![Ico (0 : ℝ) 1, Ico 0 1] := by
    ext z
    simp [R₁, 𝒟, dyadicRect_def, DyadicGrid.interval_def, Fin.forall_fin_two]
  have hR₂_eq : R₂ = Set.univ.pi ![Ico (0 : ℝ) 2, Ico 0 2] := by
    ext z
    simp only [R₂, 𝒟, dyadicRect_def, DyadicGrid.interval_def, DyadicGrid.standard_origin,
      mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hR₃_eq : R₃ = Set.univ.pi ![Ico (1 : ℝ) 2, Ico 0 4] := by
    ext z
    simp only [R₃, 𝒟, dyadicRect_def, DyadicGrid.interval_def, DyadicGrid.standard_origin,
      mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hR₁_sub_R₂ : R₁ ⊆ R₂ := by
    rw [hR₁_eq, hR₂_eq]
    intro z hz
    simp only [mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mem_Ico] at hz ⊢
    exact ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, ⟨hz.2.1, by linarith [hz.2.2]⟩⟩
  have hR₁_ne_R₂ : R₁ ≠ R₂ := by
    intro heq
    have hpt : (![1, 1] : Fin 2 → ℝ) ∈ R₂ := by
      rw [hR₂_eq]
      simp [Fin.forall_fin_two]
    rw [← heq, hR₁_eq] at hpt
    have h0 := hpt 0 trivial
    simp at h0
  have hvol1 : volume R₁ = 1 := by
    rw [hR₁_eq, volume_pi_pi, Fin.prod_univ_two]
    simp
  have hvol2 : volume R₂ = 4 := by
    rw [hR₂_eq, volume_pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.volume_Ico]
    norm_num
  have hvol3 : volume R₃ = 4 := by
    rw [hR₃_eq, volume_pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.volume_Ico]
    norm_num
  have hnotP2 : ¬ IsP2Family volume ℰ := by
    rw [isP2Family_iff]
    push Not
    refine ⟨R₁, by simp [ℰ], ?_⟩
    have hR₂_mem_erase : R₂ ∈ ℰ.erase R₁ :=
      Finset.mem_erase.mpr ⟨hR₁_ne_R₂.symm, by simp [ℰ]⟩
    have hinter_eq : R₁ ∩ rectShadow (ℰ.erase R₁) = R₁ :=
      inter_eq_left.mpr (hR₁_sub_R₂.trans (subset_rectShadow hR₂_mem_erase))
    rw [hinter_eq, hvol1]
    norm_num
  have hsh_eq : rectShadow ℰ = R₂ ∪ R₃ := by
    ext z
    simp only [ℰ, mem_rectShadow_iff, Finset.mem_insert, Finset.mem_singleton, mem_union]
    constructor
    · rintro ⟨R, rfl | rfl | rfl, hz⟩
      · exact Or.inl (hR₁_sub_R₂ hz)
      · exact Or.inl hz
      · exact Or.inr hz
    · rintro (hz | hz)
      · exact ⟨R₂, Or.inr (Or.inl rfl), hz⟩
      · exact ⟨R₃, Or.inr (Or.inr rfl), hz⟩
  have hinter_23 : R₂ ∩ R₃ = Set.univ.pi ![Ico (1 : ℝ) 2, Ico 0 2] := by
    ext z
    rw [hR₂_eq, hR₃_eq]
    simp only [mem_inter_iff, mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_Ico]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, ⟨⟨h4, _⟩, ⟨_, _⟩⟩⟩
      exact ⟨⟨h4, h1⟩, ⟨h2, h3⟩⟩
    · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨h2, h3⟩⟩, ⟨⟨h0, h1⟩, ⟨h2, by linarith⟩⟩⟩
  have hvol_inter_23 : volume (R₂ ∩ R₃) = 2 := by
    rw [hinter_23, volume_pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.volume_Ico]
    norm_num
  have hsh_vol : (volume.withDensity w) (rectShadow ℰ) = 6 := by
    have hwith : volume.withDensity w = volume := withDensity_one
    rw [hwith, hsh_eq]
    have hadd : volume (R₂ ∪ R₃) + volume (R₂ ∩ R₃) = volume R₂ + volume R₃ :=
      measure_union_add_inter R₂ (measurableSet_dyadicRect 𝒟 ![0, 2] ![1, 0])
    rw [hvol2, hvol3, hvol_inter_23] at hadd
    have hunion : volume (R₂ ∪ R₃) + 2 = 6 + 2 := by
      rw [hadd]
      norm_num
    exact (ENNReal.add_left_inj (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp hunion
  exact ⟨hℰ, hnotP2, hsh_vol,
    p2_weighted_selection (by norm_num : (1 : ℝ) < 2)
      (isDyadicStrongMuckenhouptWeight_const_one 𝒟 (by norm_num : (1 : ℝ) < 2)) ℰ hℰ⟩

end Benchmarks

end Papers.arxiv_2609_17246
