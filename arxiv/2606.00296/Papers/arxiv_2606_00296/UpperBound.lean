module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Unique Subedi and Ambuj Tewari, "Is Zero-Shot Super-Resolution Possible in Operator Learning?",
arXiv:2606.00296 (v1), https://arxiv.org/abs/2606.00296. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2606_00296.Defs

/-!
# Zero-Shot Super-Resolution Generalization Upper Bounds

This module formalizes the positive zero-shot super-resolution generalization bounds under Hölder
output regularity from Section 5 and Appendix B of Unique Subedi and Ambuj Tewari, *"Is Zero-Shot
Super-Resolution Possible in Operator Learning?"* (`arXiv:2606.00296v1`):

1. **Hölder continuity helpers**: pointwise oscillation bound
   `Papers.arxiv_2606_00296.dist_le_of_holderOnWith` and squared-error comparison across grid
   points `Papers.arxiv_2606_00296.sq_sub_le_of_holderOnWith`.
2. **General grid-assignment bounds**: pointwise and expected mean squared error bounds
   `Papers.arxiv_2606_00296.pointwiseGridMSE_le_of_assign` and
   `Papers.arxiv_2606_00296.gridError_le_of_assign` for arbitrary maps `φ : E → E` sending
   unseen test points `Ytest \ Ytrain` into `Ytrain`.
3. **Zero-shot generalization bound**: nearest-neighbor bounds
   `Papers.arxiv_2606_00296.pointwiseGridMSE_le_of_nn` and
   `Papers.arxiv_2606_00296.zeroShot_generalization_bound_of_nn`, metric-space load-balanced
   bound `Papers.arxiv_2606_00296.zeroShot_generalization_bound_metric`, Euclidean headline
   bound `Papers.arxiv_2606_00296.zeroShot_generalization_bound`, exact self-grid recovery
   `Papers.arxiv_2606_00296.zeroShot_generalization_bound_rhs_self` and
   `Papers.arxiv_2606_00296.zeroShot_generalization_bound_self`, and asymptotic vanishing of
   test error `Papers.arxiv_2606_00296.tendsto_zeroShot_generalization_bound`.

## Main declarations

* `Papers.arxiv_2606_00296.dist_le_of_holderOnWith`,
  `Papers.arxiv_2606_00296.sq_sub_le_of_holderOnWith`
* `Papers.arxiv_2606_00296.pointwiseGridMSE_le_of_assign`,
  `Papers.arxiv_2606_00296.gridError_le_of_assign`
* `Papers.arxiv_2606_00296.pointwiseGridMSE_le_of_nn`,
  `Papers.arxiv_2606_00296.zeroShot_generalization_bound_of_nn`
* `Papers.arxiv_2606_00296.zeroShot_generalization_bound_metric`,
  `Papers.arxiv_2606_00296.zeroShot_generalization_bound`
* `Papers.arxiv_2606_00296.zeroShot_generalization_bound_rhs_self`,
  `Papers.arxiv_2606_00296.zeroShot_generalization_bound_self`
* `Papers.arxiv_2606_00296.tendsto_zeroShot_generalization_bound`

## Source correspondence

* Section 5 (`\label{sec:upper}`, Theorem 2 `\label{thm:ub}`) and Appendix B:
  `zeroShot_generalization_bound_metric`, `zeroShot_generalization_bound`,
  `zeroShot_generalization_bound_rhs_self`, `zeroShot_generalization_bound_self`,
  `tendsto_zeroShot_generalization_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_00296

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal NNReal BigOperators

/-! ### 1. Hölder Continuity Helpers -/

/-- Pointwise oscillation bound for a real-valued function that is `(c, α)`-Hölder continuous on
a subset `s` of a pseudometric space. -/
theorem dist_le_of_holderOnWith {E : Type*} [PseudoMetricSpace E] {c α : ℝ≥0}
    {f : E → ℝ} {s : Set E} (hf : HolderOnWith c α f s) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) :
    |f x - f y| ≤ (c : ℝ) * dist x y ^ (α : ℝ) := by
  simpa [Real.dist_eq] using hf.dist_le hx hy

/-- Squared pointwise difference comparison between two `(c, α)`-Hölder continuous functions on
`s`: `(w₁ x - w₂ x) ^ 2 ≤ 2 * (w₁ y - w₂ y) ^ 2 + 8 * c ^ 2 * dist x y ^ (2 * α)`. -/
theorem sq_sub_le_of_holderOnWith {E : Type*} [PseudoMetricSpace E] {c α : ℝ≥0}
    {w₁ w₂ : E → ℝ} {s : Set E} (hw₁ : HolderOnWith c α w₁ s)
    (hw₂ : HolderOnWith c α w₂ s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    (w₁ x - w₂ x) ^ 2 ≤
      2 * (w₁ y - w₂ y) ^ 2 + 8 * (c : ℝ) ^ 2 * dist x y ^ (2 * (α : ℝ)) := by
  have h₁ : |w₁ x - w₁ y| ≤ (c : ℝ) * dist x y ^ (α : ℝ) :=
    dist_le_of_holderOnWith hw₁ hx hy
  have h₂ : |w₂ x - w₂ y| ≤ (c : ℝ) * dist x y ^ (α : ℝ) :=
    dist_le_of_holderOnWith hw₂ hx hy
  have htri : |w₁ x - w₂ x| ≤ |w₁ y - w₂ y| + 2 * ((c : ℝ) * dist x y ^ (α : ℝ)) := by
    calc
      |w₁ x - w₂ x|
          = |(w₁ x - w₁ y) + (w₁ y - w₂ y) + (w₂ y - w₂ x)| := by ring_nf
      _ ≤ |(w₁ x - w₁ y) + (w₁ y - w₂ y)| + |w₂ y - w₂ x| := abs_add_le _ _
      _ ≤ (|w₁ x - w₁ y| + |w₁ y - w₂ y|) + |w₂ x - w₂ y| := by
        rw [abs_sub_comm (w₂ y) (w₂ x)]
        gcongr
        exact abs_add_le _ _
      _ ≤ (c : ℝ) * dist x y ^ (α : ℝ) + |w₁ y - w₂ y| +
            (c : ℝ) * dist x y ^ (α : ℝ) := by
        gcongr
      _ = |w₁ y - w₂ y| + 2 * ((c : ℝ) * dist x y ^ (α : ℝ)) := by ring
  have hrpow : (dist x y ^ (α : ℝ)) ^ 2 = dist x y ^ (2 * (α : ℝ)) := by
    rw [← Real.rpow_natCast (dist x y ^ (α : ℝ)) 2, ← Real.rpow_mul dist_nonneg]
    norm_num [mul_comm]
  calc
    (w₁ x - w₂ x) ^ 2 = |w₁ x - w₂ x| ^ 2 := (sq_abs _).symm
    _ ≤ (|w₁ y - w₂ y| + 2 * ((c : ℝ) * dist x y ^ (α : ℝ))) ^ 2 := by gcongr
    _ ≤ 2 * (|w₁ y - w₂ y| ^ 2 + (2 * ((c : ℝ) * dist x y ^ (α : ℝ))) ^ 2) :=
      add_sq_le
    _ = 2 * (w₁ y - w₂ y) ^ 2 + 8 * (c : ℝ) ^ 2 * (dist x y ^ (α : ℝ)) ^ 2 := by
      rw [sq_abs]
      ring
    _ = 2 * (w₁ y - w₂ y) ^ 2 + 8 * (c : ℝ) ^ 2 * dist x y ^ (2 * (α : ℝ)) := by
      rw [hrpow]

/-! ### 2. General Assignment-Map Pointwise and Expected MSE Bounds -/

/-- Pointwise test-grid MSE bound induced by an arbitrary assignment map `φ : E → E` sending
unseen test points `Ytest \ Ytrain` into `Ytrain` within radius `B` and fiber cardinality at most
`K` over each `z ∈ Ytrain`. -/
theorem pointwiseGridMSE_le_of_assign {E : Type*} [PseudoMetricSpace E] [DecidableEq E]
    {Y : Set E} {Ytrain Ytest : Finset E}
    (hTest : Ytest.Nonempty) (hSub : Ytrain ⊆ Ytest)
    (hTrainY : (Ytrain : Set E) ⊆ Y) (hTestY : (Ytest : Set E) ⊆ Y)
    {w₁ w₂ : E → ℝ} {c α : ℝ≥0} (hα : 0 < α)
    (hw₁ : HolderOnWith c α w₁ Y) (hw₂ : HolderOnWith c α w₂ Y)
    (φ : E → E) {B : ℝ} {K : ℕ}
    (hφ_mem : ∀ y ∈ Ytest \ Ytrain, φ y ∈ Ytrain)
    (hφ_dist : ∀ y ∈ Ytest \ Ytrain, dist y (φ y) ≤ B)
    (hφ_card : ∀ z ∈ Ytrain, (Ytest.filter (fun y ↦ y ∉ Ytrain ∧ φ y = z)).card ≤ K) :
    pointwiseGridMSE w₁ w₂ Ytest ≤
      ((Ytrain.card : ℝ) / (Ytest.card : ℝ)) * (1 + 2 * (K : ℝ)) *
        pointwiseGridMSE w₁ w₂ Ytrain +
      (1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
        (8 * (c : ℝ) ^ 2 * B ^ (2 * (α : ℝ))) := by
  rw [pointwiseGridMSE_eq, pointwiseGridMSE_eq]
  have hsplit : ∑ y ∈ Ytest, (w₁ y - w₂ y) ^ 2 =
      ∑ y ∈ Ytrain, (w₁ y - w₂ y) ^ 2 +
        ∑ y ∈ Ytest \ Ytrain, (w₁ y - w₂ y) ^ 2 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSub]
  have hsdiff_le : ∑ y ∈ Ytest \ Ytrain, (w₁ y - w₂ y) ^ 2 ≤
      2 * ∑ y ∈ Ytest \ Ytrain, (w₁ (φ y) - w₂ (φ y)) ^ 2 +
        ((Ytest \ Ytrain).card : ℝ) * (8 * (c : ℝ) ^ 2 * B ^ (2 * (α : ℝ))) := by
    have hpt : ∀ y ∈ Ytest \ Ytrain, (w₁ y - w₂ y) ^ 2 ≤
        2 * (w₁ (φ y) - w₂ (φ y)) ^ 2 + 8 * (c : ℝ) ^ 2 * B ^ (2 * (α : ℝ)) := by
      intro y hy
      have hy_mem := Finset.mem_sdiff.mp hy
      have hyY : y ∈ Y := hTestY hy_mem.1
      have hφY : φ y ∈ Y := hTrainY (hφ_mem y hy)
      have hsq := sq_sub_le_of_holderOnWith hw₁ hw₂ hyY hφY
      have hrpow : dist y (φ y) ^ (2 * (α : ℝ)) ≤ B ^ (2 * (α : ℝ)) :=
        Real.rpow_le_rpow dist_nonneg (hφ_dist y hy) (by positivity)
      have hc_nonneg : 0 ≤ 8 * (c : ℝ) ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left hrpow hc_nonneg]
    calc
      ∑ y ∈ Ytest \ Ytrain, (w₁ y - w₂ y) ^ 2
          ≤ ∑ y ∈ Ytest \ Ytrain,
              (2 * (w₁ (φ y) - w₂ (φ y)) ^ 2 +
                8 * (c : ℝ) ^ 2 * B ^ (2 * (α : ℝ))) :=
        Finset.sum_le_sum hpt
      _ = 2 * ∑ y ∈ Ytest \ Ytrain, (w₁ (φ y) - w₂ (φ y)) ^ 2 +
            ((Ytest \ Ytrain).card : ℝ) * (8 * (c : ℝ) ^ 2 * B ^ (2 * (α : ℝ))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hfiber : ∑ y ∈ Ytest \ Ytrain, (w₁ (φ y) - w₂ (φ y)) ^ 2 ≤
      (K : ℝ) * ∑ z ∈ Ytrain, (w₁ z - w₂ z) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to hφ_mem
      (fun y ↦ (w₁ (φ y) - w₂ (φ y)) ^ 2)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    have hfilt : (Ytest \ Ytrain).filter (fun y ↦ φ y = z) =
        Ytest.filter (fun y ↦ y ∉ Ytrain ∧ φ y = z) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_sdiff, and_assoc]
    have hcong : ∑ y ∈ (Ytest \ Ytrain).filter (fun y ↦ φ y = z),
        (w₁ (φ y) - w₂ (φ y)) ^ 2 =
        ((Ytest.filter (fun y ↦ y ∉ Ytrain ∧ φ y = z)).card : ℝ) *
          (w₁ z - w₂ z) ^ 2 := by
      rw [hfilt, Finset.sum_congr rfl (fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2.2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hcong]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hφ_card z hz)) (sq_nonneg _)
  have hsum_le : ∑ y ∈ Ytest, (w₁ y - w₂ y) ^ 2 ≤
      (1 + 2 * (K : ℝ)) * ∑ z ∈ Ytrain, (w₁ z - w₂ z) ^ 2 +
        ((Ytest \ Ytrain).card : ℝ) * (8 * (c : ℝ) ^ 2 * B ^ (2 * (α : ℝ))) := by
    linarith
  have hne2 : (Ytest.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hTest.card_pos.ne'
  have hinv_nonneg : 0 ≤ ((Ytest.card : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hterm1 : ((Ytest.card : ℝ)⁻¹) *
      ((1 + 2 * (K : ℝ)) * ∑ z ∈ Ytrain, (w₁ z - w₂ z) ^ 2) =
      ((Ytrain.card : ℝ) / (Ytest.card : ℝ)) * (1 + 2 * (K : ℝ)) *
        (((Ytrain.card : ℝ)⁻¹) * ∑ z ∈ Ytrain, (w₁ z - w₂ z) ^ 2) := by
    rcases Ytrain.eq_empty_or_nonempty with rfl | hTrain
    · simp
    · have hne1 : (Ytrain.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hTrain.card_pos.ne'
      rw [div_eq_mul_inv]
      calc
        ((Ytest.card : ℝ)⁻¹) * ((1 + 2 * (K : ℝ)) * ∑ z ∈ Ytrain, (w₁ z - w₂ z) ^ 2)
            = ((Ytest.card : ℝ)⁻¹) * ((1 + 2 * (K : ℝ)) *
                (((Ytrain.card : ℝ) * ((Ytrain.card : ℝ)⁻¹)) *
                  ∑ z ∈ Ytrain, (w₁ z - w₂ z) ^ 2)) := by
              rw [mul_inv_cancel₀ hne1, one_mul]
        _ = (Ytrain.card : ℝ) * ((Ytest.card : ℝ)⁻¹) * (1 + 2 * (K : ℝ)) *
              (((Ytrain.card : ℝ)⁻¹) * ∑ z ∈ Ytrain, (w₁ z - w₂ z) ^ 2) := by
            ring
  have hcard_sdiff : ((Ytest \ Ytrain).card : ℝ) =
      (Ytest.card : ℝ) - (Ytrain.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hSub, Nat.cast_sub (Finset.card_le_card hSub)]
  have hterm2 : ((Ytest.card : ℝ)⁻¹) * ((Ytest \ Ytrain).card : ℝ) =
      1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ) := by
    rw [hcard_sdiff, mul_sub, inv_mul_cancel₀ hne2, div_eq_mul_inv, mul_comm]
  calc
    ((Ytest.card : ℝ)⁻¹) * ∑ y ∈ Ytest, (w₁ y - w₂ y) ^ 2
        ≤ ((Ytest.card : ℝ)⁻¹) *
            ((1 + 2 * (K : ℝ)) * ∑ z ∈ Ytrain, (w₁ z - w₂ z) ^ 2 +
              ((Ytest \ Ytrain).card : ℝ) * (8 * (c : ℝ) ^ 2 * B ^ (2 * (α : ℝ)))) :=
      mul_le_mul_of_nonneg_left hsum_le hinv_nonneg
    _ = ((Ytest.card : ℝ)⁻¹) * ((1 + 2 * (K : ℝ)) * ∑ z ∈ Ytrain, (w₁ z - w₂ z) ^ 2) +
          (((Ytest.card : ℝ)⁻¹) * ((Ytest \ Ytrain).card : ℝ)) *
            (8 * (c : ℝ) ^ 2 * B ^ (2 * (α : ℝ))) := by
      ring
    _ = ((Ytrain.card : ℝ) / (Ytest.card : ℝ)) * (1 + 2 * (K : ℝ)) *
          (((Ytrain.card : ℝ)⁻¹) * ∑ z ∈ Ytrain, (w₁ z - w₂ z) ^ 2) +
        (1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
          (8 * (c : ℝ) ^ 2 * B ^ (2 * (α : ℝ))) := by
      rw [hterm1, hterm2]

/-- Expected test-grid MSE bound induced by an assignment map `φ : E → E` under probability
measure `μ`. -/
theorem gridError_le_of_assign {V E : Type*} [MeasurableSpace V] [PseudoMetricSpace E]
    [DecidableEq E] (μ : Measure V) [IsProbabilityMeasure μ]
    {Y : Set E} {Ytrain Ytest : Finset E}
    (hTest : Ytest.Nonempty) (hSub : Ytrain ⊆ Ytest)
    (hTrainY : (Ytrain : Set E) ⊆ Y) (hTestY : (Ytest : Set E) ⊆ Y)
    {Fhat G : V → E → ℝ} {c α : ℝ≥0} (hα : 0 < α)
    (hFhat : ∀ v, HolderOnWith c α (Fhat v) Y)
    (hG : ∀ v, HolderOnWith c α (G v) Y)
    (hint : Integrable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) Ytrain) μ)
    (hmeasTest : AEStronglyMeasurable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) Ytest) μ)
    (φ : E → E) {B : ℝ} {K : ℕ}
    (hφ_mem : ∀ y ∈ Ytest \ Ytrain, φ y ∈ Ytrain)
    (hφ_dist : ∀ y ∈ Ytest \ Ytrain, dist y (φ y) ≤ B)
    (hφ_card : ∀ z ∈ Ytrain, (Ytest.filter (fun y ↦ y ∉ Ytrain ∧ φ y = z)).card ≤ K) :
    gridError μ Fhat G Ytest ≤
      ((Ytrain.card : ℝ) / (Ytest.card : ℝ)) * (1 + 2 * (K : ℝ)) *
        gridError μ Fhat G Ytrain +
      (1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
        (8 * (c : ℝ) ^ 2 * B ^ (2 * (α : ℝ))) := by
  set A : ℝ := ((Ytrain.card : ℝ) / (Ytest.card : ℝ)) * (1 + 2 * (K : ℝ))
  set C : ℝ := (1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
    (8 * (c : ℝ) ^ 2 * B ^ (2 * (α : ℝ)))
  have hrhs_int : Integrable
      (fun v ↦ A * pointwiseGridMSE (Fhat v) (G v) Ytrain + C) μ :=
    (hint.const_mul A).add (integrable_const C)
  have hpt : ∀ v, pointwiseGridMSE (Fhat v) (G v) Ytest ≤
      A * pointwiseGridMSE (Fhat v) (G v) Ytrain + C := fun v ↦
    pointwiseGridMSE_le_of_assign hTest hSub hTrainY hTestY hα (hFhat v) (hG v)
      φ hφ_mem hφ_dist hφ_card
  have hintTest : Integrable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) Ytest) μ :=
    hrhs_int.mono' hmeasTest (Eventually.of_forall fun v ↦ by
      rw [Real.norm_of_nonneg (pointwiseGridMSE_nonneg (Fhat v) (G v) Ytest)]
      exact hpt v)
  rw [gridError_eq, gridError_eq]
  have hmono : ∫ v, pointwiseGridMSE (Fhat v) (G v) Ytest ∂μ ≤
      ∫ v, (A * pointwiseGridMSE (Fhat v) (G v) Ytrain + C) ∂μ :=
    integral_mono hintTest hrhs_int hpt
  have hrhs_eq : ∫ v, (A * pointwiseGridMSE (Fhat v) (G v) Ytrain + C) ∂μ =
      A * ∫ v, pointwiseGridMSE (Fhat v) (G v) Ytrain ∂μ + C := by
    simp [integral_add, hint.const_mul A, integrable_const C, integral_const_mul]
  exact hmono.trans_eq hrhs_eq

/-! ### 3. Zero-Shot Super-Resolution Generalization Bound -/

private lemma card_sdiff_filter_nn_le {E : Type*} [MetricSpace E]
    {Ytrain Ytest : Finset E} (hSub : Ytrain ⊆ Ytest)
    {nn : E → E} (hnn : IsNearestNeighborMap Ytrain Ytest nn)
    [DecidableEq E] (hTrain : Ytrain.Nonempty) {z : E} (hz : z ∈ Ytrain) :
    (Ytest.filter (fun y ↦ y ∉ Ytrain ∧ nn y = z)).card ≤
      nnLoad Ytrain Ytest hTrain nn - 1 := by
  have hz_not : z ∉ Ytest.filter (fun y ↦ y ∉ Ytrain ∧ nn y = z) := by
    simp [hz]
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
        nnLoad Ytrain Ytest hTrain nn := by
    rw [← Finset.card_insert_of_notMem hz_not]
    exact le_trans (Finset.card_le_card hsub_filt)
      (card_filter_le_nnLoad Ytrain Ytest hTrain nn hz)
  omega

/-- Pointwise test-grid MSE bound in terms of the training-grid MSE, nearest-neighbor load
`nnLoad`, and directed Hausdorff coverage `Metric.directedHausdorffDist` for a nearest-neighbor map
`nn`. -/
theorem pointwiseGridMSE_le_of_nn {E : Type*} [MetricSpace E]
    {Y : Set E} {Ytrain Ytest : Finset E}
    (hTrain : Ytrain.Nonempty) (hSub : Ytrain ⊆ Ytest)
    (hTrainY : (Ytrain : Set E) ⊆ Y) (hTestY : (Ytest : Set E) ⊆ Y)
    {w₁ w₂ : E → ℝ} {c α : ℝ≥0} (hα : 0 < α)
    (hw₁ : HolderOnWith c α w₁ Y) (hw₂ : HolderOnWith c α w₂ Y)
    {nn : E → E} (hnn : IsNearestNeighborMap Ytrain Ytest nn) [DecidableEq E] :
    pointwiseGridMSE w₁ w₂ Ytest ≤
      ((Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
        (2 * (nnLoad Ytrain Ytest hTrain nn : ℝ) - 1) *
        pointwiseGridMSE w₁ w₂ Ytrain +
      (1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
        (8 * (c : ℝ) ^ 2 *
          Metric.directedHausdorffDist (Ytest : Set E) (Ytrain : Set E) ^ (2 * (α : ℝ))) := by
  have hTest : Ytest.Nonempty := hTrain.mono hSub
  have hle := pointwiseGridMSE_le_of_assign hTest hSub hTrainY hTestY hα hw₁ hw₂ nn
    (fun y hy ↦ hnn.mem_train (Finset.mem_sdiff.mp hy).1)
    (fun y hy ↦ hnn.dist_le_directedHausdorffDist hTrain hTest (Finset.mem_sdiff.mp hy).1)
    (fun z hz ↦ card_sdiff_filter_nn_le hSub hnn hTrain hz)
  have hload_ge : 1 ≤ nnLoad Ytrain Ytest hTrain nn := one_le_nnLoad hTrain hSub hnn
  have hcoeff : 1 + 2 * ((nnLoad Ytrain Ytest hTrain nn - 1 : ℕ) : ℝ) =
      2 * (nnLoad Ytrain Ytest hTrain nn : ℝ) - 1 := by
    rw [Nat.cast_sub hload_ge, Nat.cast_one]
    ring
  simpa [hcoeff] using hle

/-- Expected test-grid MSE bound in terms of the training-grid MSE, nearest-neighbor load
`nnLoad`, and directed Hausdorff coverage `Metric.directedHausdorffDist` for a nearest-neighbor map
`nn`. -/
theorem zeroShot_generalization_bound_of_nn {V E : Type*} [MeasurableSpace V] [MetricSpace E]
    (μ : Measure V) [IsProbabilityMeasure μ]
    {Y : Set E} {Ytrain Ytest : Finset E}
    (hTrain : Ytrain.Nonempty) (hSub : Ytrain ⊆ Ytest)
    (hTrainY : (Ytrain : Set E) ⊆ Y) (hTestY : (Ytest : Set E) ⊆ Y)
    {Fhat G : V → E → ℝ} {c α : ℝ≥0} (hα : 0 < α)
    (hFhat : ∀ v, HolderOnWith c α (Fhat v) Y)
    (hG : ∀ v, HolderOnWith c α (G v) Y)
    (hint : Integrable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) Ytrain) μ)
    (hmeasTest : AEStronglyMeasurable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) Ytest) μ)
    {nn : E → E} (hnn : IsNearestNeighborMap Ytrain Ytest nn) [DecidableEq E] :
    gridError μ Fhat G Ytest ≤
      ((Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
        (2 * (nnLoad Ytrain Ytest hTrain nn : ℝ) - 1) *
        gridError μ Fhat G Ytrain +
      (1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
        (8 * (c : ℝ) ^ 2 *
          Metric.directedHausdorffDist (Ytest : Set E) (Ytrain : Set E) ^ (2 * (α : ℝ))) := by
  have hTest : Ytest.Nonempty := hTrain.mono hSub
  have hle := gridError_le_of_assign μ hTest hSub hTrainY hTestY hα hFhat hG hint hmeasTest nn
    (fun y hy ↦ hnn.mem_train (Finset.mem_sdiff.mp hy).1)
    (fun y hy ↦ hnn.dist_le_directedHausdorffDist hTrain hTest (Finset.mem_sdiff.mp hy).1)
    (fun z hz ↦ card_sdiff_filter_nn_le hSub hnn hTrain hz)
  have hload_ge : 1 ≤ nnLoad Ytrain Ytest hTrain nn := one_le_nnLoad hTrain hSub hnn
  have hcoeff : 1 + 2 * ((nnLoad Ytrain Ytest hTrain nn - 1 : ℕ) : ℝ) =
      2 * (nnLoad Ytrain Ytest hTrain nn : ℝ) - 1 := by
    rw [Nat.cast_sub hload_ge, Nat.cast_one]
    ring
  simpa [hcoeff] using hle

/-- Zero-shot super-resolution generalization bound over any metric space `E` in terms of the
load-balancing factor `loadBalancingFactor` and directed Hausdorff coverage
`Metric.directedHausdorffDist`. -/
theorem zeroShot_generalization_bound_metric {V E : Type*} [MeasurableSpace V] [MetricSpace E]
    (μ : Measure V) [IsProbabilityMeasure μ]
    {Y : Set E} {Ytrain Ytest : Finset E}
    (hTrain : Ytrain.Nonempty) (hSub : Ytrain ⊆ Ytest)
    (hTrainY : (Ytrain : Set E) ⊆ Y) (hTestY : (Ytest : Set E) ⊆ Y)
    {Fhat G : V → E → ℝ} {c α : ℝ≥0} (hα : 0 < α)
    (hFhat : ∀ v, HolderOnWith c α (Fhat v) Y)
    (hG : ∀ v, HolderOnWith c α (G v) Y)
    (hint : Integrable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) Ytrain) μ)
    (hmeasTest : AEStronglyMeasurable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) Ytest) μ) :
    gridError μ Fhat G Ytest ≤
      ((Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
        (2 * (loadBalancingFactor Ytrain Ytest hTrain : ℝ) - 1) *
        gridError μ Fhat G Ytrain +
      (1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
        (8 * (c : ℝ) ^ 2 *
          Metric.directedHausdorffDist (Ytest : Set E) (Ytrain : Set E) ^ (2 * (α : ℝ))) := by
  classical
  obtain ⟨nn, hnn, hload⟩ := exists_isNearestNeighborMap_nnLoad_eq Ytrain Ytest hTrain
  simpa [hload] using
    zeroShot_generalization_bound_of_nn μ hTrain hSub hTrainY hTestY hα hFhat hG hint hmeasTest
      hnn

/-- Zero-shot super-resolution generalization bound on `Y ⊆ ℝ^d`: for a probability measure `μ`
and operators `Fhat`, `G` whose outputs on `Y` are uniformly `(c, α)`-Hölder continuous with
`0 < α`, the expected test-grid error on `Ytest ⊇ Ytrain` is bounded by the weighted training-grid
error scaled by `2 * ν - 1` plus the extrapolation error `8 * c ^ 2 * β ^ (2 * α)`, where `β` is
`Metric.directedHausdorffDist (Ytest : Set _) (Ytrain : Set _)` and `ν` is
`loadBalancingFactor Ytrain Ytest hTrain`. -/
theorem zeroShot_generalization_bound {V : Type*} {d : ℕ} [MeasurableSpace V]
    (μ : Measure V) [IsProbabilityMeasure μ]
    {Y : Set (EuclideanSpace ℝ (Fin d))} {Ytrain Ytest : Finset (EuclideanSpace ℝ (Fin d))}
    (hTrain : Ytrain.Nonempty) (hSub : Ytrain ⊆ Ytest)
    (hTrainY : (Ytrain : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    (hTestY : (Ytest : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    {Fhat G : V → EuclideanSpace ℝ (Fin d) → ℝ} {c α : ℝ≥0} (hα : 0 < α)
    (hFhat : ∀ v, HolderOnWith c α (Fhat v) Y)
    (hG : ∀ v, HolderOnWith c α (G v) Y)
    (hint : Integrable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) Ytrain) μ)
    (hmeasTest : AEStronglyMeasurable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) Ytest) μ) :
    gridError μ Fhat G Ytest ≤
      ((Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
        (2 * (loadBalancingFactor Ytrain Ytest hTrain : ℝ) - 1) *
        gridError μ Fhat G Ytrain +
      (1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
        (8 * (c : ℝ) ^ 2 *
          Metric.directedHausdorffDist (Ytest : Set (EuclideanSpace ℝ (Fin d)))
            (Ytrain : Set (EuclideanSpace ℝ (Fin d))) ^ (2 * (α : ℝ))) :=
  zeroShot_generalization_bound_metric μ hTrain hSub hTrainY hTestY hα hFhat hG hint hmeasTest

/-- Exact simplification of the generalization upper bound right-hand side when `Ytest = Ytrain`,
showing that `ν = 1`, `β = 0`, and the bound reduces identically to `gridError μ Fhat G Ytrain`. -/
theorem zeroShot_generalization_bound_rhs_self {V E : Type*} [MeasurableSpace V] [MetricSpace E]
    (μ : Measure V) (Fhat G : V → E → ℝ)
    (Ytrain : Finset E) (hTrain : Ytrain.Nonempty) (c α : ℝ≥0) :
    ((Ytrain.card : ℝ) / (Ytrain.card : ℝ)) *
        (2 * (loadBalancingFactor Ytrain Ytrain hTrain : ℝ) - 1) *
        gridError μ Fhat G Ytrain +
      (1 - (Ytrain.card : ℝ) / (Ytrain.card : ℝ)) *
        (8 * (c : ℝ) ^ 2 *
          Metric.directedHausdorffDist (Ytrain : Set E) (Ytrain : Set E) ^ (2 * (α : ℝ))) =
      gridError μ Fhat G Ytrain := by
  have hne : (Ytrain.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hTrain.card_pos.ne'
  rw [loadBalancingFactor_self, Metric.directedHausdorffDist_self, div_self hne]
  norm_num

/-- Exact self-grid recovery (`Ytest = Ytrain`): the generalization bound holds at `Ytest = Ytrain`
and its right-hand side reduces identically to `gridError μ Fhat G Ytrain`. -/
theorem zeroShot_generalization_bound_self {V : Type*} {d : ℕ} [MeasurableSpace V]
    (μ : Measure V) [IsProbabilityMeasure μ]
    {Y : Set (EuclideanSpace ℝ (Fin d))} {Ytrain : Finset (EuclideanSpace ℝ (Fin d))}
    (hTrain : Ytrain.Nonempty)
    (hTrainY : (Ytrain : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    {Fhat G : V → EuclideanSpace ℝ (Fin d) → ℝ} {c α : ℝ≥0} (hα : 0 < α)
    (hFhat : ∀ v, HolderOnWith c α (Fhat v) Y)
    (hG : ∀ v, HolderOnWith c α (G v) Y)
    (hint : Integrable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) Ytrain) μ) :
    gridError μ Fhat G Ytrain ≤
      ((Ytrain.card : ℝ) / (Ytrain.card : ℝ)) *
        (2 * (loadBalancingFactor Ytrain Ytrain hTrain : ℝ) - 1) *
        gridError μ Fhat G Ytrain +
      (1 - (Ytrain.card : ℝ) / (Ytrain.card : ℝ)) *
        (8 * (c : ℝ) ^ 2 *
          Metric.directedHausdorffDist (Ytrain : Set (EuclideanSpace ℝ (Fin d)))
            (Ytrain : Set (EuclideanSpace ℝ (Fin d))) ^ (2 * (α : ℝ))) ∧
    ((Ytrain.card : ℝ) / (Ytrain.card : ℝ)) *
        (2 * (loadBalancingFactor Ytrain Ytrain hTrain : ℝ) - 1) *
        gridError μ Fhat G Ytrain +
      (1 - (Ytrain.card : ℝ) / (Ytrain.card : ℝ)) *
        (8 * (c : ℝ) ^ 2 *
          Metric.directedHausdorffDist (Ytrain : Set (EuclideanSpace ℝ (Fin d)))
            (Ytrain : Set (EuclideanSpace ℝ (Fin d))) ^ (2 * (α : ℝ))) =
      gridError μ Fhat G Ytrain :=
  ⟨zeroShot_generalization_bound μ hTrain Finset.Subset.rfl hTrainY hTrainY hα hFhat hG hint
      hint.aestronglyMeasurable,
    zeroShot_generalization_bound_rhs_self μ Fhat G Ytrain hTrain c α⟩

/-- Asymptotic vanishing of test-grid generalization error as `n → ∞` and coverage `β → 0`
under uniformly bounded load-balancing factor `ν ≤ ν₀`. -/
theorem tendsto_zeroShot_generalization_bound {V E : Type*} [MeasurableSpace V] [MetricSpace E]
    (μ : Measure V) [IsProbabilityMeasure μ]
    {Y : Set E} (Fhat : ℕ → V → E → ℝ) (G : V → E → ℝ)
    {c α : ℝ≥0} (hα : 0 < α)
    (hFhat : ∀ n v, HolderOnWith c α (Fhat n v) Y)
    (hG : ∀ v, HolderOnWith c α (G v) Y)
    (hint : ∀ n (Ytrain : Finset E), (Ytrain : Set E) ⊆ Y →
      Integrable (fun v ↦ pointwiseGridMSE (Fhat n v) (G v) Ytrain) μ)
    (hConv : TendstoUniformlyOn
      (fun n (Ytrain : Finset E) ↦ gridError μ (Fhat n) G Ytrain)
      (fun _ ↦ 0) atTop {Ytrain : Finset E | Ytrain.Nonempty ∧ (Ytrain : Set E) ⊆ Y})
    (ν₀ : ℕ) :
    ∀ ε > 0, ∃ n₀ : ℕ, ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ n ≥ n₀, ∀ (Ytrain Ytest : Finset E) (hTrain : Ytrain.Nonempty),
        Ytrain ⊆ Ytest →
        (Ytrain : Set E) ⊆ Y → (Ytest : Set E) ⊆ Y →
        loadBalancingFactor Ytrain Ytest hTrain ≤ ν₀ →
        Metric.directedHausdorffDist (Ytest : Set E) (Ytrain : Set E) ≤ β₀ →
        gridError μ (Fhat n) G Ytest ≤ ε := by
  intro ε hε
  set M : ℝ := 2 * (ν₀ : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hδ_pos : 0 < ε / (2 * M) := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hConv
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hConv (ε / (2 * M)) hδ_pos)
  set C : ℝ := 8 * (c : ℝ) ^ 2 + 1
  have hC_pos : 0 < C := by positivity
  have hq_pos : 0 < ε / (2 * C) := by positivity
  set β₀ : ℝ := (ε / (2 * C)) ^ (1 / (2 * (α : ℝ)))
  have hβ₀_pos : 0 < β₀ := Real.rpow_pos_of_pos hq_pos _
  refine ⟨n₀, β₀, hβ₀_pos, fun n hn Ytrain Ytest hTrain hSub hTrainY hTestY hν hβ ↦ ?_⟩
  have hTest : Ytest.Nonempty := hTrain.mono hSub
  have hub := zeroShot_generalization_bound_metric μ hTrain hSub hTrainY hTestY hα
    (hFhat n) hG (hint n Ytrain hTrainY) (hint n Ytest hTestY).aestronglyMeasurable
  have hratio_nonneg : 0 ≤ (Ytrain.card : ℝ) / (Ytest.card : ℝ) := by positivity
  have hratio_le : (Ytrain.card : ℝ) / (Ytest.card : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hTest.card_pos)]
    exact Nat.cast_le.mpr (Finset.card_le_card hSub)
  have hload_ge : 1 ≤ loadBalancingFactor Ytrain Ytest hTrain :=
    one_le_loadBalancingFactor hTrain hSub
  have hν_nonneg : 0 ≤ 2 * (loadBalancingFactor Ytrain Ytest hTrain : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ loadBalancingFactor Ytrain Ytest hTrain := Nat.one_le_cast.mpr hload_ge
    linarith
  have hν_le : 2 * (loadBalancingFactor Ytrain Ytest hTrain : ℝ) - 1 ≤ M := by
    have h1 : (loadBalancingFactor Ytrain Ytest hTrain : ℝ) ≤ ν₀ := Nat.cast_le.mpr hν
    dsimp [M]
    linarith
  have hE_nonneg : 0 ≤ gridError μ (Fhat n) G Ytrain :=
    gridError_nonneg μ (Fhat n) G Ytrain
  have hE_lt : gridError μ (Fhat n) G Ytrain < ε / (2 * M) := by
    have hdist := hn₀ n hn Ytrain ⟨hTrain, hTrainY⟩
    simpa [Real.dist_eq, abs_of_nonneg hE_nonneg] using hdist
  have hterm1 : ((Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
      (2 * (loadBalancingFactor Ytrain Ytest hTrain : ℝ) - 1) *
      gridError μ (Fhat n) G Ytrain ≤ ε / 2 := by
    calc
      ((Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
          (2 * (loadBalancingFactor Ytrain Ytest hTrain : ℝ) - 1) *
          gridError μ (Fhat n) G Ytrain
          ≤ 1 * M * (ε / (2 * M)) := by
            gcongr
      _ = ε / 2 := by
        have hM_ne : M ≠ 0 := hM_pos.ne'
        field_simp [hM_ne]
  have hβ_nonneg : 0 ≤ Metric.directedHausdorffDist (Ytest : Set E) (Ytrain : Set E) :=
    Metric.directedHausdorffDist_nonneg
  have hrpow_le :
      Metric.directedHausdorffDist (Ytest : Set E) (Ytrain : Set E) ^ (2 * (α : ℝ)) ≤
        ε / (2 * C) := by
    calc
      Metric.directedHausdorffDist (Ytest : Set E) (Ytrain : Set E) ^ (2 * (α : ℝ))
          ≤ β₀ ^ (2 * (α : ℝ)) :=
        Real.rpow_le_rpow hβ_nonneg hβ (by positivity)
      _ = ε / (2 * C) := by
        dsimp [β₀]
        rw [← Real.rpow_mul hq_pos.le]
        have h2α_ne : 2 * (α : ℝ) ≠ 0 := by positivity
        rw [one_div_mul_cancel h2α_ne, Real.rpow_one]
  have hterm2 : (1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
      (8 * (c : ℝ) ^ 2 *
        Metric.directedHausdorffDist (Ytest : Set E) (Ytrain : Set E) ^ (2 * (α : ℝ))) ≤
      ε / 2 := by
    have hc_le : 8 * (c : ℝ) ^ 2 ≤ C := by
      dsimp [C]
      linarith
    calc
      (1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
          (8 * (c : ℝ) ^ 2 *
            Metric.directedHausdorffDist (Ytest : Set E) (Ytrain : Set E) ^ (2 * (α : ℝ)))
          ≤ 1 * (C * (ε / (2 * C))) := by
            have h1_nonneg : 0 ≤ 1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ) :=
              sub_nonneg.mpr hratio_le
            have h1_le : 1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ) ≤ 1 :=
              sub_le_self 1 hratio_nonneg
            gcongr
      _ = ε / 2 := by
        have hC_ne : C ≠ 0 := hC_pos.ne'
        field_simp [hC_ne]
  linarith

end Papers.arxiv_2606_00296

end
