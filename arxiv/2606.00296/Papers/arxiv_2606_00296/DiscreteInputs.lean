module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Unique Subedi and Ambuj Tewari, "Is Zero-Shot Super-Resolution Possible in Operator Learning?",
arXiv:2606.00296 (v1), https://arxiv.org/abs/2606.00296. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_00296.GridBounds
public import Papers.arxiv_2606_00296.Regularity

/-!
# Discrete-Input Zero-Shot Super-Resolution Generalization Bounds

This module formalizes the discrete-input generalization analysis from Section 7 and Appendix H of
Unique Subedi and Ambuj Tewari, *"Is Zero-Shot Super-Resolution Possible in Operator Learning?"*
(`arXiv:2606.00296v1`):

1. **Relaxed triangle inequalities and compact-support discretization invariance** (Section 7):
   `Papers.arxiv_2606_00296.pointwiseGridMSE_triangle_le`,
   `Papers.arxiv_2606_00296.gridError_triangle_le`, and
   `Papers.arxiv_2606_00296.discreteDiscretizationInvariant_of_compact_support`.
2. **Discrete-input zero-shot generalization bounds** (Section 7 and Appendix H):
   `Papers.arxiv_2606_00296.discreteInput_generalization_bound` (with leading discretization-error
   term `4 * (ε₁ + ε₂)`),
   `Papers.arxiv_2606_00296.discreteInput_uniformGrid_generalization_bound`, and
   `Papers.arxiv_2606_00296.discreteInput_superResolution_limit`.

## Main declarations

* `Papers.arxiv_2606_00296.pointwiseGridMSE_triangle_le`,
  `Papers.arxiv_2606_00296.gridError_triangle_le`
* `Papers.arxiv_2606_00296.discreteDiscretizationInvariant_of_compact_support`
* `Papers.arxiv_2606_00296.discreteInput_generalization_bound`,
  `Papers.arxiv_2606_00296.discreteInput_uniformGrid_generalization_bound`,
  `Papers.arxiv_2606_00296.discreteInput_superResolution_limit`

## Source correspondence

* Section 7 and
  Appendix H of `arXiv:2606.00296v1`.

## Formalization Notes

* Statement discrepancy in `\label{thm:ub-discreteinp}`: the display in Section 7 states a leading
  discretization-error term of `2 * (ε₁ + ε₂)`, whereas the derivation in Appendix H applies
  `(a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2)` twice and yields `4 * (ε₁ + ε₂)`.
  `Papers.arxiv_2606_00296.discreteInput_generalization_bound` formalizes the derived
  `4 * (ε₁ + ε₂)` bound, and `Papers.arxiv_2606_00296.discreteInput_bound_two_counterexample`
  in `Papers/arxiv_2606_00296/Witnesses.lean` exhibits a concrete witness where the `2 * (ε₁ + ε₂)`
  expression evaluates to `6` while the discrete-input test error is `9`.
-/

@[expose] public section

namespace Papers.arxiv_2606_00296

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal NNReal BigOperators

/-! ### 1. Relaxed Triangle Inequalities and Compact-Support Bridge -/

/-- Relaxed triangle inequality for pointwise mean squared error over a finite grid `Ygrid`:
`pointwiseGridMSE w₁ w₃ Ygrid` is at most
`2 * pointwiseGridMSE w₁ w₂ Ygrid + 2 * pointwiseGridMSE w₂ w₃ Ygrid`. -/
theorem pointwiseGridMSE_triangle_le {Y : Type*} (w₁ w₂ w₃ : Y → ℝ) (Ygrid : Finset Y) :
    pointwiseGridMSE w₁ w₃ Ygrid ≤
      2 * pointwiseGridMSE w₁ w₂ Ygrid + 2 * pointwiseGridMSE w₂ w₃ Ygrid := by
  rw [pointwiseGridMSE_eq, pointwiseGridMSE_eq, pointwiseGridMSE_eq]
  have hpt : ∀ y ∈ Ygrid,
      (w₁ y - w₃ y) ^ 2 ≤ 2 * (w₁ y - w₂ y) ^ 2 + 2 * (w₂ y - w₃ y) ^ 2 := by
    intro y _
    have hsq : ((w₁ y - w₂ y) + (w₂ y - w₃ y)) ^ 2 ≤
        2 * ((w₁ y - w₂ y) ^ 2 + (w₂ y - w₃ y) ^ 2) := add_sq_le
    have heq : w₁ y - w₃ y = (w₁ y - w₂ y) + (w₂ y - w₃ y) := by ring
    linarith
  have hsum : ∑ y ∈ Ygrid, (w₁ y - w₃ y) ^ 2 ≤
      2 * ∑ y ∈ Ygrid, (w₁ y - w₂ y) ^ 2 + 2 * ∑ y ∈ Ygrid, (w₂ y - w₃ y) ^ 2 := by
    calc
      ∑ y ∈ Ygrid, (w₁ y - w₃ y) ^ 2
          ≤ ∑ y ∈ Ygrid, (2 * (w₁ y - w₂ y) ^ 2 + 2 * (w₂ y - w₃ y) ^ 2) :=
        Finset.sum_le_sum hpt
      _ = 2 * ∑ y ∈ Ygrid, (w₁ y - w₂ y) ^ 2 + 2 * ∑ y ∈ Ygrid, (w₂ y - w₃ y) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hinv : 0 ≤ ((Ygrid.card : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg _)
  calc
    ((Ygrid.card : ℝ)⁻¹) * ∑ y ∈ Ygrid, (w₁ y - w₃ y) ^ 2
        ≤ ((Ygrid.card : ℝ)⁻¹) *
            (2 * ∑ y ∈ Ygrid, (w₁ y - w₂ y) ^ 2 + 2 * ∑ y ∈ Ygrid, (w₂ y - w₃ y) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum hinv
    _ = 2 * (((Ygrid.card : ℝ)⁻¹) * ∑ y ∈ Ygrid, (w₁ y - w₂ y) ^ 2) +
          2 * (((Ygrid.card : ℝ)⁻¹) * ∑ y ∈ Ygrid, (w₂ y - w₃ y) ^ 2) := by ring

/-- Relaxed triangle inequality for expected grid error over a finite grid `Ygrid` under `μ`. -/
theorem gridError_triangle_le {V Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (F₁ F₂ F₃ : V → Y → ℝ) (Ygrid : Finset Y)
    (h₁₂ : Integrable (fun v ↦ pointwiseGridMSE (F₁ v) (F₂ v) Ygrid) μ)
    (h₂₃ : Integrable (fun v ↦ pointwiseGridMSE (F₂ v) (F₃ v) Ygrid) μ)
    (h₁₃ : AEStronglyMeasurable (fun v ↦ pointwiseGridMSE (F₁ v) (F₃ v) Ygrid) μ) :
    gridError μ F₁ F₃ Ygrid ≤ 2 * gridError μ F₁ F₂ Ygrid + 2 * gridError μ F₂ F₃ Ygrid := by
  have hrhs_int : Integrable
      (fun v ↦ 2 * pointwiseGridMSE (F₁ v) (F₂ v) Ygrid +
        2 * pointwiseGridMSE (F₂ v) (F₃ v) Ygrid) μ :=
    (h₁₂.const_mul 2).add (h₂₃.const_mul 2)
  have hpt : ∀ v, pointwiseGridMSE (F₁ v) (F₃ v) Ygrid ≤
      2 * pointwiseGridMSE (F₁ v) (F₂ v) Ygrid + 2 * pointwiseGridMSE (F₂ v) (F₃ v) Ygrid :=
    fun v ↦ pointwiseGridMSE_triangle_le (F₁ v) (F₂ v) (F₃ v) Ygrid
  have hint₁₃ : Integrable (fun v ↦ pointwiseGridMSE (F₁ v) (F₃ v) Ygrid) μ :=
    hrhs_int.mono' h₁₃ (Eventually.of_forall fun v ↦ by
      rw [Real.norm_of_nonneg (pointwiseGridMSE_nonneg (F₁ v) (F₃ v) Ygrid)]
      exact hpt v)
  rw [gridError_eq, gridError_eq, gridError_eq]
  have hmono : ∫ v, pointwiseGridMSE (F₁ v) (F₃ v) Ygrid ∂μ ≤
      ∫ v, (2 * pointwiseGridMSE (F₁ v) (F₂ v) Ygrid +
        2 * pointwiseGridMSE (F₂ v) (F₃ v) Ygrid) ∂μ :=
    integral_mono hint₁₃ hrhs_int hpt
  have hrhs_eq :
      ∫ v, (2 * pointwiseGridMSE (F₁ v) (F₂ v) Ygrid +
        2 * pointwiseGridMSE (F₂ v) (F₃ v) Ygrid) ∂μ =
      2 * ∫ v, pointwiseGridMSE (F₁ v) (F₂ v) Ygrid ∂μ +
        2 * ∫ v, pointwiseGridMSE (F₂ v) (F₃ v) Ygrid ∂μ := by
    rw [integral_add (h₁₂.const_mul 2) (h₂₃.const_mul 2),
      integral_const_mul, integral_const_mul]
  exact hmono.trans_eq hrhs_eq

/-- Uniform discretization invariance on a compact subset `A` supporting a probability measure `μ`
implies expected discrete discretization invariance `DiscreteDiscretizationInvariant`. -/
theorem discreteDiscretizationInvariant_of_compact_support
    {V X Y : Type*} [MeasurableSpace V] [TopologicalSpace V]
    (μ : Measure V) [IsProbabilityMeasure μ]
    (F : V → Y → ℝ) (restrictInput : Finset X → V → V)
    (Xseq : ℕ → Finset X) (Ygrid : Finset Y)
    {A : Set V} (hA : IsCompact A) (hsupp : ∀ᵐ v ∂μ, v ∈ A)
    (hInv : DiscretizationInvariant (fun v (y : Ygrid) ↦ F v y) restrictInput Xseq)
    (hint : ∀ k,
      Integrable (fun v ↦ pointwiseGridMSE (F v) (F (restrictInput (Xseq k) v)) Ygrid) μ) :
    DiscreteDiscretizationInvariant μ F restrictInput Xseq Ygrid := by
  refine ⟨hint, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  set δ : ℝ := Real.sqrt (ε / 2)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨K, hK⟩ := hInv A hA δ hδ_pos
  refine ⟨K, fun k hk ↦ ?_⟩
  have hae : ∀ᵐ v ∂μ,
      pointwiseGridMSE (F v) (F (restrictInput (Xseq k) v)) Ygrid ≤ ε / 2 := by
    filter_upwards [hsupp] with v hv
    have hdist : dist (fun y : Ygrid ↦ F (restrictInput (Xseq k) v) y)
        (fun y : Ygrid ↦ F v y) ≤ δ := hK k hk v hv
    refine pointwiseGridMSE_le_of_forall (by positivity) fun y hy ↦ ?_
    have hcoord : |F v y - F (restrictInput (Xseq k) v) y| ≤ δ := by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact (dist_le_pi_dist
        (fun z : Ygrid ↦ F (restrictInput (Xseq k) v) z)
        (fun z : Ygrid ↦ F v z) ⟨y, hy⟩).trans hdist
    calc
      (F v y - F (restrictInput (Xseq k) v) y) ^ 2
          = |F v y - F (restrictInput (Xseq k) v) y| ^ 2 := (sq_abs _).symm
      _ ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcoord 2
      _ = ε / 2 := Real.sq_sqrt (by positivity)
  have hgrid_le :
      gridError μ F (fun v ↦ F (restrictInput (Xseq k) v)) Ygrid ≤ ε / 2 := by
    rw [gridError_eq]
    have hmono := integral_mono_ae (hint k) (integrable_const (ε / 2)) hae
    simpa [measure_univ] using hmono
  have hnonneg :
      0 ≤ gridError μ F (fun v ↦ F (restrictInput (Xseq k) v)) Ygrid :=
    gridError_nonneg μ F _ Ygrid
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-! ### 2. Discrete-Input Zero-Shot Generalization Bounds -/

private lemma integrable_pointwiseGridMSE_of_assign {V E : Type*} [MeasurableSpace V]
    [PseudoMetricSpace E] [DecidableEq E]
    (μ : Measure V) [IsFiniteMeasure μ]
    {Y : Set E} {Ytrain Ytest : Finset E}
    (hTest : Ytest.Nonempty) (hSub : Ytrain ⊆ Ytest)
    (hTrainY : (Ytrain : Set E) ⊆ Y) (hTestY : (Ytest : Set E) ⊆ Y)
    {F₁ G : V → E → ℝ} {c α : ℝ≥0} (hα : 0 < α)
    (hF₁ : ∀ v, HolderOnWith c α (F₁ v) Y)
    (hG : ∀ v, HolderOnWith c α (G v) Y)
    (hintTrain : Integrable (fun v ↦ pointwiseGridMSE (F₁ v) (G v) Ytrain) μ)
    (hmeasTest : AEStronglyMeasurable (fun v ↦ pointwiseGridMSE (F₁ v) (G v) Ytest) μ)
    (φ : E → E) {B : ℝ} {K : ℕ}
    (hφ_mem : ∀ y ∈ Ytest \ Ytrain, φ y ∈ Ytrain)
    (hφ_dist : ∀ y ∈ Ytest \ Ytrain, dist y (φ y) ≤ B)
    (hφ_card : ∀ z ∈ Ytrain, (Ytest.filter (fun y ↦ y ∉ Ytrain ∧ φ y = z)).card ≤ K) :
    Integrable (fun v ↦ pointwiseGridMSE (F₁ v) (G v) Ytest) μ := by
  set A : ℝ := ((Ytrain.card : ℝ) / (Ytest.card : ℝ)) * (1 + 2 * (K : ℝ))
  set C : ℝ := (1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
    (8 * (c : ℝ) ^ 2 * B ^ (2 * (α : ℝ)))
  have hrhs_int : Integrable
      (fun v ↦ A * pointwiseGridMSE (F₁ v) (G v) Ytrain + C) μ :=
    (hintTrain.const_mul A).add (integrable_const C)
  exact hrhs_int.mono' hmeasTest (Eventually.of_forall fun v ↦ by
    rw [Real.norm_of_nonneg (pointwiseGridMSE_nonneg (F₁ v) (G v) Ytest)]
    exact pointwiseGridMSE_le_of_assign hTest hSub hTrainY hTestY hα (hF₁ v) (hG v)
      φ hφ_mem hφ_dist hφ_card)

private lemma integrable_pointwiseGridMSE_of_nn {V E : Type*} [MeasurableSpace V] [MetricSpace E]
    (μ : Measure V) [IsFiniteMeasure μ]
    {Y : Set E} {Ytrain Ytest : Finset E}
    (hTrain : Ytrain.Nonempty) (hSub : Ytrain ⊆ Ytest)
    (hTrainY : (Ytrain : Set E) ⊆ Y) (hTestY : (Ytest : Set E) ⊆ Y)
    {F₁ G : V → E → ℝ} {c α : ℝ≥0} (hα : 0 < α)
    (hF₁ : ∀ v, HolderOnWith c α (F₁ v) Y)
    (hG : ∀ v, HolderOnWith c α (G v) Y)
    (hintTrain : Integrable (fun v ↦ pointwiseGridMSE (F₁ v) (G v) Ytrain) μ)
    (hmeasTest : AEStronglyMeasurable (fun v ↦ pointwiseGridMSE (F₁ v) (G v) Ytest) μ) :
    Integrable (fun v ↦ pointwiseGridMSE (F₁ v) (G v) Ytest) μ := by
  classical
  have hTest : Ytest.Nonempty := hTrain.mono hSub
  obtain ⟨nn, hnn, hload⟩ := exists_isNearestNeighborMap_nnLoad_eq Ytrain Ytest hTrain
  refine integrable_pointwiseGridMSE_of_assign μ hTest hSub hTrainY hTestY hα hF₁ hG
    hintTrain hmeasTest nn
    (B := Metric.directedHausdorffDist (Ytest : Set E) (Ytrain : Set E))
    (K := loadBalancingFactor Ytrain Ytest hTrain - 1)
    (fun y hy ↦ hnn.mem_train (Finset.mem_sdiff.mp hy).1)
    (fun y hy ↦ hnn.dist_le_directedHausdorffDist hTrain hTest (Finset.mem_sdiff.mp hy).1)
    (fun z hz ↦ ?_)
  have hz_not : z ∉ Ytest.filter (fun y ↦ y ∉ Ytrain ∧ nn y = z) := by simp [hz]
  have hsub_filt :
      insert z (Ytest.filter (fun y ↦ y ∉ Ytrain ∧ nn y = z)) ⊆
        Ytest.filter (fun y ↦ nn y = z) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact Finset.mem_filter.mpr ⟨hSub hz, hnn.self_eq hz (hSub hz)⟩
    · exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hy').1, (Finset.mem_filter.mp hy').2.2⟩
  have hcard :
      (Ytest.filter (fun y ↦ y ∉ Ytrain ∧ nn y = z)).card + 1 ≤
        loadBalancingFactor Ytrain Ytest hTrain := by
    rw [← Finset.card_insert_of_notMem hz_not, ← hload]
    exact le_trans (Finset.card_le_card hsub_filt)
      (card_filter_le_nnLoad Ytrain Ytest hTrain nn hz)
  omega

private lemma discreteInput_discretization_pair_le {V X Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (Fhat : V → Y → ℝ) (restrictInput : Finset X → V → V)
    (X₁ X₂ : Finset X) (Ytest : Finset Y) {ε₁ ε₂ : ℝ}
    (hDisc₁ : HasDiscreteDiscretizationError μ Fhat restrictInput X₁ Ytest ε₁)
    (hDisc₂ : HasDiscreteDiscretizationError μ Fhat restrictInput X₂ Ytest ε₂)
    (hmeas₁₂ : AEStronglyMeasurable (fun v ↦
      pointwiseGridMSE (Fhat (restrictInput X₂ v)) (Fhat (restrictInput X₁ v)) Ytest) μ) :
    gridError μ (fun v ↦ Fhat (restrictInput X₂ v)) (fun v ↦ Fhat (restrictInput X₁ v)) Ytest ≤
      2 * (ε₁ + ε₂) := by
  have hint₂' :
      Integrable (fun v ↦ pointwiseGridMSE (Fhat (restrictInput X₂ v)) (Fhat v) Ytest) μ := by
    simpa only [pointwiseGridMSE_symm] using hDisc₂.integrable
  have htri := gridError_triangle_le μ
    (fun v ↦ Fhat (restrictInput X₂ v)) Fhat (fun v ↦ Fhat (restrictInput X₁ v))
    Ytest hint₂' hDisc₁.integrable hmeas₁₂
  have h1 : gridError μ Fhat (fun v ↦ Fhat (restrictInput X₁ v)) Ytest ≤ ε₁ :=
    hDisc₁.gridError_le
  have h2 : gridError μ (fun v ↦ Fhat (restrictInput X₂ v)) Fhat Ytest ≤ ε₂ := by
    rw [gridError_symm]
    exact hDisc₂.gridError_le
  linarith

/-- Discrete-input zero-shot generalization bound: for a probability measure `μ`, operators
`Fhat`, `G` whose outputs on `Y ⊆ ℝ^d` are uniformly `(c, α)`-Hölder continuous with `0 < α`,
and an input restriction map `restrictInput` with discrete discretization errors `ε₁`, `ε₂` on
`(Xseq k₁, Ytest)` and `(Xseq k₂, Ytest)`, the test-grid error on `(Xseq k₂, Ytest)` is bounded by
`4 * (ε₁ + ε₂)` plus twice the continuous-input zero-shot generalization bound from `Ytrain` to
`Ytest` evaluated at `Xseq k₁`. -/
theorem discreteInput_generalization_bound {V X : Type*} {d : ℕ} [MeasurableSpace V]
    (μ : Measure V) [IsProbabilityMeasure μ]
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {Ytrain Ytest : Finset (EuclideanSpace ℝ (Fin d))}
    (hTrain : Ytrain.Nonempty) (hSub : Ytrain ⊆ Ytest)
    (hTrainY : (Ytrain : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    (hTestY : (Ytest : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    {Fhat G : V → EuclideanSpace ℝ (Fin d) → ℝ} {c α : ℝ≥0} (hα : 0 < α)
    (hFhat : ∀ v, HolderOnWith c α (Fhat v) Y)
    (hG : ∀ v, HolderOnWith c α (G v) Y)
    (restrictInput : Finset X → V → V) (Xseq : ℕ → Finset X)
    (k₁ k₂ : ℕ) {ε₁ ε₂ : ℝ}
    (hDisc₁ : HasDiscreteDiscretizationError μ Fhat restrictInput (Xseq k₁) Ytest ε₁)
    (hDisc₂ : HasDiscreteDiscretizationError μ Fhat restrictInput (Xseq k₂) Ytest ε₂)
    (hintTrain :
      Integrable (fun v ↦ pointwiseGridMSE (Fhat (restrictInput (Xseq k₁) v)) (G v) Ytrain) μ)
    (hmeasTest₁ : AEStronglyMeasurable
      (fun v ↦ pointwiseGridMSE (Fhat (restrictInput (Xseq k₁) v)) (G v) Ytest) μ)
    (hmeasTest₂ : AEStronglyMeasurable
      (fun v ↦ pointwiseGridMSE (Fhat (restrictInput (Xseq k₂) v)) (G v) Ytest) μ)
    (hmeas₁₂ : AEStronglyMeasurable (fun v ↦
      pointwiseGridMSE (Fhat (restrictInput (Xseq k₂) v)) (Fhat (restrictInput (Xseq k₁) v))
        Ytest) μ) :
    discreteInputGridError μ Fhat G restrictInput (Xseq k₂) Ytest ≤
      4 * (ε₁ + ε₂) +
      2 * ((Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
        (2 * (loadBalancingFactor Ytrain Ytest hTrain : ℝ) - 1) *
        discreteInputGridError μ Fhat G restrictInput (Xseq k₁) Ytrain +
      16 * (1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
        ((c : ℝ) ^ 2 *
          Metric.directedHausdorffDist (Ytest : Set (EuclideanSpace ℝ (Fin d)))
            (Ytrain : Set (EuclideanSpace ℝ (Fin d))) ^ (2 * (α : ℝ))) := by
  rw [discreteInputGridError_eq, discreteInputGridError_eq]
  have hintTest₁ :
      Integrable (fun v ↦ pointwiseGridMSE (Fhat (restrictInput (Xseq k₁) v)) (G v) Ytest) μ :=
    integrable_pointwiseGridMSE_of_nn μ hTrain hSub hTrainY hTestY hα
      (fun v ↦ hFhat (restrictInput (Xseq k₁) v)) hG hintTrain hmeasTest₁
  have hint₁₂ : Integrable (fun v ↦
      pointwiseGridMSE (Fhat (restrictInput (Xseq k₂) v)) (Fhat (restrictInput (Xseq k₁) v))
        Ytest) μ := by
    have hint₂' :
        Integrable (fun v ↦ pointwiseGridMSE (Fhat (restrictInput (Xseq k₂) v)) (Fhat v) Ytest) μ :=
      by simpa only [pointwiseGridMSE_symm] using hDisc₂.integrable
    refine ((hint₂'.const_mul 2).add (hDisc₁.integrable.const_mul 2)).mono' hmeas₁₂
      (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (pointwiseGridMSE_nonneg _ _ _)]
    exact pointwiseGridMSE_triangle_le _ (Fhat v) _ Ytest
  have htri := gridError_triangle_le μ
    (fun v ↦ Fhat (restrictInput (Xseq k₂) v))
    (fun v ↦ Fhat (restrictInput (Xseq k₁) v))
    G Ytest hint₁₂ hintTest₁ hmeasTest₂
  have hpair := discreteInput_discretization_pair_le μ Fhat restrictInput
    (Xseq k₁) (Xseq k₂) Ytest hDisc₁ hDisc₂ hmeas₁₂
  have hub := zeroShot_generalization_bound μ hTrain hSub hTrainY hTestY hα
    (fun v ↦ hFhat (restrictInput (Xseq k₁) v)) hG hintTrain hmeasTest₁
  have hmul :
      2 * gridError μ (fun v ↦ Fhat (restrictInput (Xseq k₁) v)) G Ytest ≤
        2 * ((Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
          (2 * (loadBalancingFactor Ytrain Ytest hTrain : ℝ) - 1) *
          gridError μ (fun v ↦ Fhat (restrictInput (Xseq k₁) v)) G Ytrain +
        16 * (1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
          ((c : ℝ) ^ 2 *
            Metric.directedHausdorffDist (Ytest : Set (EuclideanSpace ℝ (Fin d)))
              (Ytrain : Set (EuclideanSpace ℝ (Fin d))) ^ (2 * (α : ℝ))) := by
    calc
      2 * gridError μ (fun v ↦ Fhat (restrictInput (Xseq k₁) v)) G Ytest
          ≤ 2 * (((Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
              (2 * (loadBalancingFactor Ytrain Ytest hTrain : ℝ) - 1) *
              gridError μ (fun v ↦ Fhat (restrictInput (Xseq k₁) v)) G Ytrain +
            (1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
              (8 * (c : ℝ) ^ 2 *
                Metric.directedHausdorffDist (Ytest : Set (EuclideanSpace ℝ (Fin d)))
                  (Ytrain : Set (EuclideanSpace ℝ (Fin d))) ^ (2 * (α : ℝ)))) :=
        mul_le_mul_of_nonneg_left hub (by norm_num)
      _ = 2 * ((Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
            (2 * (loadBalancingFactor Ytrain Ytest hTrain : ℝ) - 1) *
            gridError μ (fun v ↦ Fhat (restrictInput (Xseq k₁) v)) G Ytrain +
          16 * (1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
            ((c : ℝ) ^ 2 *
              Metric.directedHausdorffDist (Ytest : Set (EuclideanSpace ℝ (Fin d)))
                (Ytrain : Set (EuclideanSpace ℝ (Fin d))) ^ (2 * (α : ℝ))) := by
        ring
  linarith

/-- Specialization of the discrete-input zero-shot generalization bound to nested uniform grids
`uniformGrid d N₁ hN₁` and `uniformGrid d N₂ hN₂` with `N₂ = m * N₁`. -/
theorem discreteInput_uniformGrid_generalization_bound
    {V X : Type*} {d : ℕ} [MeasurableSpace V]
    (μ : Measure V) [IsProbabilityMeasure μ]
    {Y : Set (EuclideanSpace ℝ (Fin d))} {N₁ N₂ m : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hm : 0 < m) (hEq : N₂ = m * N₁)
    (hTrainY : (uniformGrid d N₁ hN₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    (hTestY : (uniformGrid d N₂ hN₂ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    {Fhat G : V → EuclideanSpace ℝ (Fin d) → ℝ} {c α : ℝ≥0} (hα : 0 < α)
    (hFhat : ∀ v, HolderOnWith c α (Fhat v) Y)
    (hG : ∀ v, HolderOnWith c α (G v) Y)
    (restrictInput : Finset X → V → V) (Xseq : ℕ → Finset X)
    (k₁ k₂ : ℕ) {ε₁ ε₂ : ℝ}
    (hDisc₁ :
      HasDiscreteDiscretizationError μ Fhat restrictInput (Xseq k₁) (uniformGrid d N₂ hN₂) ε₁)
    (hDisc₂ :
      HasDiscreteDiscretizationError μ Fhat restrictInput (Xseq k₂) (uniformGrid d N₂ hN₂) ε₂)
    (hintTrain :
      Integrable (fun v ↦
        pointwiseGridMSE (Fhat (restrictInput (Xseq k₁) v)) (G v) (uniformGrid d N₁ hN₁)) μ)
    (hmeasTest₁ : AEStronglyMeasurable (fun v ↦
      pointwiseGridMSE (Fhat (restrictInput (Xseq k₁) v)) (G v) (uniformGrid d N₂ hN₂)) μ)
    (hmeasTest₂ : AEStronglyMeasurable (fun v ↦
      pointwiseGridMSE (Fhat (restrictInput (Xseq k₂) v)) (G v) (uniformGrid d N₂ hN₂)) μ)
    (hmeas₁₂ : AEStronglyMeasurable (fun v ↦
      pointwiseGridMSE (Fhat (restrictInput (Xseq k₂) v)) (Fhat (restrictInput (Xseq k₁) v))
        (uniformGrid d N₂ hN₂)) μ) :
    discreteInputGridError μ Fhat G restrictInput (Xseq k₂) (uniformGrid d N₂ hN₂) ≤
      4 * (ε₁ + ε₂) +
      4 * discreteInputGridError μ Fhat G restrictInput (Xseq k₁) (uniformGrid d N₁ hN₁) +
      16 * (1 - 1 / (m : ℝ) ^ d) *
        ((c : ℝ) ^ 2 * (Real.sqrt d / (N₁ : ℝ)) ^ (2 * (α : ℝ))) := by
  rw [discreteInputGridError_eq, discreteInputGridError_eq]
  have hSub : uniformGrid d N₁ hN₁ ⊆ uniformGrid d N₂ hN₂ :=
    uniformGrid_subset_of_dvd d hN₁ hN₂ hm hEq
  have hintTest₁ : Integrable (fun v ↦
      pointwiseGridMSE (Fhat (restrictInput (Xseq k₁) v)) (G v) (uniformGrid d N₂ hN₂)) μ :=
    integrable_pointwiseGridMSE_of_nn μ (uniformGrid_nonempty d N₁ hN₁) hSub hTrainY hTestY hα
      (fun v ↦ hFhat (restrictInput (Xseq k₁) v)) hG hintTrain hmeasTest₁
  have hint₁₂ : Integrable (fun v ↦
      pointwiseGridMSE (Fhat (restrictInput (Xseq k₂) v)) (Fhat (restrictInput (Xseq k₁) v))
        (uniformGrid d N₂ hN₂)) μ := by
    have hint₂' : Integrable (fun v ↦
        pointwiseGridMSE (Fhat (restrictInput (Xseq k₂) v)) (Fhat v) (uniformGrid d N₂ hN₂)) μ := by
      simpa only [pointwiseGridMSE_symm] using hDisc₂.integrable
    refine ((hint₂'.const_mul 2).add (hDisc₁.integrable.const_mul 2)).mono' hmeas₁₂
      (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (pointwiseGridMSE_nonneg _ _ _)]
    exact pointwiseGridMSE_triangle_le _ (Fhat v) _ (uniformGrid d N₂ hN₂)
  have htri := gridError_triangle_le μ
    (fun v ↦ Fhat (restrictInput (Xseq k₂) v))
    (fun v ↦ Fhat (restrictInput (Xseq k₁) v))
    G (uniformGrid d N₂ hN₂) hint₁₂ hintTest₁ hmeasTest₂
  have hpair := discreteInput_discretization_pair_le μ Fhat restrictInput
    (Xseq k₁) (Xseq k₂) (uniformGrid d N₂ hN₂) hDisc₁ hDisc₂ hmeas₁₂
  have href := uniformGrid_generalization_bound_refined μ hN₁ hN₂ hm hEq hTrainY hTestY hα
    (fun v ↦ hFhat (restrictInput (Xseq k₁) v)) hG hintTrain hmeasTest₁
  have hmul :
      2 * gridError μ (fun v ↦ Fhat (restrictInput (Xseq k₁) v)) G (uniformGrid d N₂ hN₂) ≤
        4 * gridError μ (fun v ↦ Fhat (restrictInput (Xseq k₁) v)) G (uniformGrid d N₁ hN₁) +
        16 * (1 - 1 / (m : ℝ) ^ d) *
          ((c : ℝ) ^ 2 * (Real.sqrt d / (N₁ : ℝ)) ^ (2 * (α : ℝ))) := by
    calc
      2 * gridError μ (fun v ↦ Fhat (restrictInput (Xseq k₁) v)) G (uniformGrid d N₂ hN₂)
          ≤ 2 * (2 * gridError μ (fun v ↦ Fhat (restrictInput (Xseq k₁) v)) G
              (uniformGrid d N₁ hN₁) +
            (1 - 1 / (m : ℝ) ^ d) *
              (8 * (c : ℝ) ^ 2 * (Real.sqrt d / (N₁ : ℝ)) ^ (2 * (α : ℝ)))) :=
        mul_le_mul_of_nonneg_left href (by norm_num)
      _ = 4 * gridError μ (fun v ↦ Fhat (restrictInput (Xseq k₁) v)) G (uniformGrid d N₁ hN₁) +
          16 * (1 - 1 / (m : ℝ) ^ d) *
            ((c : ℝ) ^ 2 * (Real.sqrt d / (N₁ : ℝ)) ^ (2 * (α : ℝ))) := by
        ring
  linarith

/-- Asymptotic discrete-input super-resolution bound: when `Fhat` satisfies
`DiscreteDiscretizationInvariant μ Fhat restrictInput Xseq Ytest`, for every `δ > 0` there exists
an input-resolution threshold `K` such that for all `k₁, k₂ ≥ K`, the discrete discretization-error
contribution `4 * (ε_{k₁} + ε_{k₂})` is absorbed into `+ δ`. -/
theorem discreteInput_superResolution_limit
    {V X : Type*} {d : ℕ} [MeasurableSpace V]
    (μ : Measure V) [IsProbabilityMeasure μ]
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {Ytrain Ytest : Finset (EuclideanSpace ℝ (Fin d))}
    (hTrain : Ytrain.Nonempty) (hSub : Ytrain ⊆ Ytest)
    (hTrainY : (Ytrain : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    (hTestY : (Ytest : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    {Fhat G : V → EuclideanSpace ℝ (Fin d) → ℝ} {c α : ℝ≥0} (hα : 0 < α)
    (hFhat : ∀ v, HolderOnWith c α (Fhat v) Y)
    (hG : ∀ v, HolderOnWith c α (G v) Y)
    (restrictInput : Finset X → V → V) (Xseq : ℕ → Finset X)
    (hInv : DiscreteDiscretizationInvariant μ Fhat restrictInput Xseq Ytest)
    (hintTrain : ∀ k,
      Integrable (fun v ↦ pointwiseGridMSE (Fhat (restrictInput (Xseq k) v)) (G v) Ytrain) μ)
    (hmeasTest : ∀ k, AEStronglyMeasurable
      (fun v ↦ pointwiseGridMSE (Fhat (restrictInput (Xseq k) v)) (G v) Ytest) μ)
    (hmeasPair : ∀ k₁ k₂, AEStronglyMeasurable (fun v ↦
      pointwiseGridMSE (Fhat (restrictInput (Xseq k₂) v)) (Fhat (restrictInput (Xseq k₁) v))
        Ytest) μ) :
    ∀ δ > 0, ∃ K : ℕ, ∀ k₁ ≥ K, ∀ k₂ ≥ K,
      discreteInputGridError μ Fhat G restrictInput (Xseq k₂) Ytest ≤
        2 * ((Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
          (2 * (loadBalancingFactor Ytrain Ytest hTrain : ℝ) - 1) *
          discreteInputGridError μ Fhat G restrictInput (Xseq k₁) Ytrain +
        16 * (1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
          ((c : ℝ) ^ 2 *
            Metric.directedHausdorffDist (Ytest : Set (EuclideanSpace ℝ (Fin d)))
              (Ytrain : Set (EuclideanSpace ℝ (Fin d))) ^ (2 * (α : ℝ))) +
        δ := by
  intro δ hδ
  set ε : ℕ → ℝ := fun k ↦ gridError μ Fhat (fun v ↦ Fhat (restrictInput (Xseq k) v)) Ytest
  have htend : Tendsto ε atTop (𝓝 0) :=
    ((discreteDiscretizationInvariant_iff μ Fhat restrictInput Xseq Ytest).mp hInv).2
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend (δ / 8) (by positivity)
  refine ⟨K, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
  have hDisc₁ : HasDiscreteDiscretizationError μ Fhat restrictInput (Xseq k₁) Ytest (ε k₁) :=
    (hasDiscreteDiscretizationError_iff μ Fhat restrictInput (Xseq k₁) Ytest (ε k₁)).mpr
      ⟨((discreteDiscretizationInvariant_iff μ Fhat restrictInput Xseq Ytest).mp hInv).1 k₁,
        le_rfl⟩
  have hDisc₂ : HasDiscreteDiscretizationError μ Fhat restrictInput (Xseq k₂) Ytest (ε k₂) :=
    (hasDiscreteDiscretizationError_iff μ Fhat restrictInput (Xseq k₂) Ytest (ε k₂)).mpr
      ⟨((discreteDiscretizationInvariant_iff μ Fhat restrictInput Xseq Ytest).mp hInv).1 k₂,
        le_rfl⟩
  have hub := discreteInput_generalization_bound μ hTrain hSub hTrainY hTestY hα hFhat hG
    restrictInput Xseq k₁ k₂ hDisc₁ hDisc₂ (hintTrain k₁) (hmeasTest k₁) (hmeasTest k₂)
    (hmeasPair k₁ k₂)
  have hε₁_nonneg : 0 ≤ ε k₁ := gridError_nonneg μ Fhat _ Ytest
  have hε₂_nonneg : 0 ≤ ε k₂ := gridError_nonneg μ Fhat _ Ytest
  have hε₁_lt : ε k₁ < δ / 8 := by
    simpa [Real.dist_eq, abs_of_nonneg hε₁_nonneg] using hK k₁ hk₁
  have hε₂_lt : ε k₂ < δ / 8 := by
    simpa [Real.dist_eq, abs_of_nonneg hε₂_nonneg] using hK k₂ hk₂
  linarith

end Papers.arxiv_2606_00296

end
