module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Unique Subedi and Ambuj Tewari, "Is Zero-Shot Super-Resolution Possible in Operator Learning?",
arXiv:2606.00296 (v1), https://arxiv.org/abs/2606.00296. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_00296.DiscreteInputs
public import Papers.arxiv_2606_00296.Regularity

/-!
# Counterexample and Intended-Domain FNO Instantiation Witnesses

This module provides compiling witnesses validating the tightness and joint non-vacuity of the
main results in Unique Subedi and Ambuj Tewari, *"Is Zero-Shot Super-Resolution Possible in
Operator Learning?"* (`arXiv:2606.00296v1`):

1. **Counterexample to the `2 * (ε₁ + ε₂)` discrete-input leading coefficient**:
   `Papers.arxiv_2606_00296.discreteInput_bound_two_counterexample` constructs a 1D witness on
   `[0, 1)` with dyadic input grids `Xseq k` of cardinality `2 ^ (k + 1)` and left-grid-point
   input restriction where `ε₁ = 1`, `ε₂ = 1`, `ε_k = 0` for `k ≥ 2`, the training error is `1`,
   the test error is `9`, and the `2 * (ε₁ + ε₂)` formula evaluates to `6 < 9`.
2. **Concrete non-degenerate 2D FNO intended-domain witness**:
   `Papers.arxiv_2606_00296.intendedDomain_fno_superResolution_witness` instantiates both
   `Papers.arxiv_2606_00296.NeuralOperatorLayer` (`fnoLayer`) and
   `Papers.arxiv_2606_00296.SkipNeuralOperatorLayer` (`fnoSkipLayer`) on `[0, 1)^2` with
   non-zero Fourier modes `{(1, 0), (0, 1)}`, non-zero complex weights, non-zero Hölder bias
   `y ↦ y 0`, uniform grids `N₁ = 4`, `m = 2`, `N₂ = 8`, and a non-zero `L²` input function,
   jointly satisfying all hypotheses of `Papers.arxiv_2606_00296.fnoLayer_eval_holderOnWith`,
   `Papers.arxiv_2606_00296.fnoSkipLayer_eval_holderOnWith`, and
   `Papers.arxiv_2606_00296.uniformGrid_generalization_bound_refined`.

## Main declarations

* `Papers.arxiv_2606_00296.discreteInput_bound_two_counterexample`
* `Papers.arxiv_2606_00296.intendedDomain_fno_superResolution_witness`

## Source correspondence

* Section 6.2.2 and Section 7 (`\label{thm:ub-discreteinp}`, Appendix H).

## Formalization Notes

* Demonstrates via `Papers.arxiv_2606_00296.discreteInput_bound_two_counterexample` that the
  leading discretization-error coefficient in `\label{thm:ub-discreteinp}` must be `4 * (ε₁ + ε₂)`
  as derived in Appendix H rather than `2 * (ε₁ + ε₂)` as printed in Section 7.
-/

@[expose] public section

namespace Papers.arxiv_2606_00296

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal NNReal BigOperators

/-! ### 1. Counterexample to the `2 * (ε₁ + ε₂)` Leading Coefficient -/

private noncomputable def cePoint (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ t)

@[simp]
private lemma cePoint_apply (t : ℝ) (j : Fin 1) : cePoint t j = t := rfl

private noncomputable def ceRestrict
    (Xgrid : Finset (EuclideanSpace ℝ (Fin 1)))
    (v : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  v (cePoint (((Int.floor ((Xgrid.card : ℝ) * x 0) : ℤ) : ℝ) / (Xgrid.card : ℝ)))

private noncomputable def ceXseq (k : ℕ) : Finset (EuclideanSpace ℝ (Fin 1)) :=
  uniformGrid 1 (2 ^ (k + 1)) (by positivity)

private lemma ceXseq_subset (k : ℕ) : ceXseq k ⊆ ceXseq (k + 1) :=
  uniformGrid_subset_of_dvd 1 (by positivity) (by positivity) (by positivity : 0 < 2)
    (pow_succ' 2 (k + 1))

private lemma ceRestrict_mem_uniformGrid (M : ℕ) (hM : 0 < M)
    {x : EuclideanSpace ℝ (Fin 1)} (hx0 : 0 ≤ x 0) (hx1 : x 0 < 1) :
    cePoint (((Int.floor (((uniformGrid 1 M hM).card : ℝ) * x 0) : ℤ) : ℝ) /
      ((uniformGrid 1 M hM).card : ℝ)) ∈ uniformGrid 1 M hM := by
  rw [card_uniformGrid, pow_one]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hq0 : 0 ≤ (M : ℝ) * x 0 := mul_nonneg (Nat.cast_nonneg M) hx0
  have hqM : (M : ℝ) * x 0 < M := mul_lt_of_lt_one_right hM_pos hx1
  have hn0 : 0 ≤ Int.floor ((M : ℝ) * x 0) := Int.floor_nonneg.mpr hq0
  have hnM : Int.floor ((M : ℝ) * x 0) < M := Int.floor_lt.mpr hqM
  have htoNat : (Int.floor ((M : ℝ) * x 0)).toNat < M :=
    (Int.toNat_lt hn0).mpr (by exact_mod_cast hnM)
  rw [mem_uniformGrid_iff]
  refine ⟨fun _ ↦ ⟨(Int.floor ((M : ℝ) * x 0)).toNat, htoNat⟩, ?_⟩
  ext j
  simp only [uniformGridPoint_apply, cePoint_apply]
  have hcast : ((Int.floor ((M : ℝ) * x 0)).toNat : ℝ) = (Int.floor ((M : ℝ) * x 0) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn0
  rw [hcast]

private lemma ceRestrict_ceXseq_zero (v : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ceRestrict (ceXseq 0) v (cePoint (1 / 4)) = v (cePoint 0) ∧
    ceRestrict (ceXseq 0) v (cePoint (1 / 8)) = v (cePoint 0) := by
  simp only [ceRestrict, ceXseq, card_uniformGrid, pow_one, cePoint_apply]
  have h1 : Int.floor (((2 ^ 1 : ℕ) : ℝ) * (1 / 4 : ℝ)) = 0 :=
    Int.floor_eq_iff.mpr (by norm_num)
  have h2 : Int.floor (((2 ^ 1 : ℕ) : ℝ) * (1 / 8 : ℝ)) = 0 :=
    Int.floor_eq_iff.mpr (by norm_num)
  rw [h1, h2]
  simp

private lemma ceRestrict_ceXseq_one (v : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ceRestrict (ceXseq 1) v (cePoint (1 / 4)) = v (cePoint (1 / 4)) ∧
    ceRestrict (ceXseq 1) v (cePoint (1 / 8)) = v (cePoint 0) := by
  simp only [ceRestrict, ceXseq, card_uniformGrid, pow_one, cePoint_apply]
  have h1 : Int.floor (((2 ^ 2 : ℕ) : ℝ) * (1 / 4 : ℝ)) = 1 :=
    Int.floor_eq_iff.mpr (by norm_num)
  have h2 : Int.floor (((2 ^ 2 : ℕ) : ℝ) * (1 / 8 : ℝ)) = 0 :=
    Int.floor_eq_iff.mpr (by norm_num)
  rw [h1, h2]
  norm_num

private lemma ceRestrict_ceXseq_ge_two {k : ℕ} (hk : 2 ≤ k)
    (v : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ceRestrict (ceXseq k) v (cePoint (1 / 4)) = v (cePoint (1 / 4)) ∧
    ceRestrict (ceXseq k) v (cePoint (1 / 8)) = v (cePoint (1 / 8)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [ceRestrict, ceXseq, card_uniformGrid, pow_one, cePoint_apply]
  have hmul1 : ((2 ^ (m + 2 + 1) : ℕ) : ℝ) * (1 / 4 : ℝ) =
      (((2 ^ (m + 1) : ℕ) : ℤ) : ℝ) := by
    push_cast
    ring
  have hmul2 : ((2 ^ (m + 2 + 1) : ℕ) : ℝ) * (1 / 8 : ℝ) =
      (((2 ^ m : ℕ) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hmul1, Int.floor_intCast, hmul2, Int.floor_intCast]
  have hdiv1 : (((2 ^ (m + 1) : ℕ) : ℤ) : ℝ) / ((2 ^ (m + 2 + 1) : ℕ) : ℝ) = 1 / 4 := by
    rw [← hmul1, mul_div_cancel_left₀ _ (by positivity)]
  have hdiv2 : (((2 ^ m : ℕ) : ℤ) : ℝ) / ((2 ^ (m + 2 + 1) : ℕ) : ℝ) = 1 / 8 := by
    rw [← hmul2, mul_div_cancel_left₀ _ (by positivity)]
  rw [hdiv1, hdiv2]
  exact ⟨rfl, rfl⟩

private noncomputable def ceV₀ (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (x 0) ^ 2

private noncomputable def ceFhat (v : EuclideanSpace ℝ (Fin 1) → ℝ)
    (_ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 + 32 * v (cePoint (1 / 4)) - 64 * v (cePoint (1 / 8))

private def ceG (_ : EuclideanSpace ℝ (Fin 1) → ℝ) (_ : EuclideanSpace ℝ (Fin 1)) : ℝ := 0

private lemma ceFhat_measurable (y : EuclideanSpace ℝ (Fin 1)) :
    Measurable (fun v : EuclideanSpace ℝ (Fin 1) → ℝ ↦ ceFhat v y) :=
  (measurable_const.add ((measurable_pi_apply _).const_mul 32)).sub
    ((measurable_pi_apply _).const_mul 64)

private lemma ceFhat_restrict_measurable (Xgrid : Finset (EuclideanSpace ℝ (Fin 1)))
    (y : EuclideanSpace ℝ (Fin 1)) :
    Measurable (fun v : EuclideanSpace ℝ (Fin 1) → ℝ ↦ ceFhat (ceRestrict Xgrid v) y) :=
  (measurable_const.add ((measurable_pi_apply _).const_mul 32)).sub
    ((measurable_pi_apply _).const_mul 64)

private lemma stronglyMeasurable_ceMSE
    {F₁ F₂ : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hF₁ : ∀ y, Measurable (fun v ↦ F₁ v y))
    (hF₂ : ∀ y, Measurable (fun v ↦ F₂ v y))
    (Ygrid : Finset (EuclideanSpace ℝ (Fin 1))) :
    StronglyMeasurable (fun v ↦ pointwiseGridMSE (F₁ v) (F₂ v) Ygrid) := by
  simp_rw [pointwiseGridMSE_eq]
  refine Measurable.stronglyMeasurable ?_
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum Ygrid fun y _ ↦ ?_
  exact ((hF₁ y).sub (hF₂ y)).pow_const 2

private lemma gridError_dirac_ce
    {F₁ F₂ : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hF₁ : ∀ y, Measurable (fun v ↦ F₁ v y))
    (hF₂ : ∀ y, Measurable (fun v ↦ F₂ v y))
    (Ygrid : Finset (EuclideanSpace ℝ (Fin 1))) :
    gridError (Measure.dirac ceV₀) F₁ F₂ Ygrid = pointwiseGridMSE (F₁ ceV₀) (F₂ ceV₀) Ygrid := by
  rw [gridError_eq]
  exact integral_dirac' _ ceV₀ (stronglyMeasurable_ceMSE hF₁ hF₂ Ygrid)

private lemma pointwiseGridMSE_unit_const (c₁ c₂ : ℝ)
    {w₁ w₂ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hw₁ : ∀ y, w₁ y = c₁) (hw₂ : ∀ y, w₂ y = c₂) :
    pointwiseGridMSE w₁ w₂ (uniformGrid 1 1 Nat.one_pos) = (c₁ - c₂) ^ 2 := by
  rw [pointwiseGridMSE_eq]
  have hsum : ∑ y ∈ uniformGrid 1 1 Nat.one_pos, (w₁ y - w₂ y) ^ 2 = (c₁ - c₂) ^ 2 := by
    rw [Finset.sum_congr rfl (fun y _ ↦ by rw [hw₁ y, hw₂ y]), Finset.sum_const,
      card_uniformGrid, pow_one, one_nsmul]
  rw [hsum, card_uniformGrid, pow_one]
  norm_num

/-- Explicit 1D counterexample showing that the `2 * (ε₁ + ε₂)` leading discretization-error
coefficient stated in the source display can fail: on `Y = [0, 1)` with `Ytrain = Ytest` of
cardinality `1`, dyadic input grids `Xseq k` of cardinality `2 ^ (k + 1)`, left-grid-point input
restriction, `v₀(x) = x₀ ^ 2` under `μ = Dirac(v₀)`, `G = 0`, and
`Fhat(v)(y) = 1 + 32 * v(1 / 4) - 64 * v(1 / 8)`, all regularity and discretization-invariance
hypotheses hold with `ε₁ = 1`, `ε₂ = 1`, and `ε_k = 0` for `k ≥ 2`, the training error at `k₁ = 0`
is `1`, the test error at `k₂ = 1` is `9`, and the `2 * (ε₁ + ε₂)` formula evaluates to `6 < 9`. -/
theorem discreteInput_bound_two_counterexample :
    ∃ (Y : Set (EuclideanSpace ℝ (Fin 1)))
      (Ytrain Ytest : Finset (EuclideanSpace ℝ (Fin 1)))
      (hTrain : Ytrain.Nonempty)
      (Xseq : ℕ → Finset (EuclideanSpace ℝ (Fin 1)))
      (restrictInput : Finset (EuclideanSpace ℝ (Fin 1)) →
        (EuclideanSpace ℝ (Fin 1) → ℝ) → (EuclideanSpace ℝ (Fin 1) → ℝ))
      (μ : Measure (EuclideanSpace ℝ (Fin 1) → ℝ))
      (Fhat G : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsProbabilityMeasure μ ∧
      Ytrain ⊆ Ytest ∧
      (Ytrain : Set (EuclideanSpace ℝ (Fin 1))) ⊆ Y ∧
      (Ytest : Set (EuclideanSpace ℝ (Fin 1))) ⊆ Y ∧
      (∀ k, Xseq k ⊆ Xseq (k + 1)) ∧
      (∀ k v₁ v₂, (∀ x ∈ Xseq k, v₁ x = v₂ x) →
        ∀ x ∈ Y, restrictInput (Xseq k) v₁ x = restrictInput (Xseq k) v₂ x) ∧
      (∀ v, HolderOnWith 1 1 (Fhat v) Y) ∧
      (∀ v, HolderOnWith 1 1 (G v) Y) ∧
      HasDiscreteDiscretizationError μ Fhat restrictInput (Xseq 0) Ytest 1 ∧
      HasDiscreteDiscretizationError μ Fhat restrictInput (Xseq 1) Ytest 1 ∧
      (∀ k ≥ 2, HasDiscreteDiscretizationError μ Fhat restrictInput (Xseq k) Ytest 0) ∧
      DiscreteDiscretizationInvariant μ Fhat restrictInput Xseq Ytest ∧
      discreteInputGridError μ Fhat G restrictInput (Xseq 0) Ytrain = 1 ∧
      discreteInputGridError μ Fhat G restrictInput (Xseq 1) Ytest = 9 ∧
      Integrable (fun v ↦ pointwiseGridMSE (Fhat (restrictInput (Xseq 0) v)) (G v) Ytrain) μ ∧
      AEStronglyMeasurable
        (fun v ↦ pointwiseGridMSE (Fhat (restrictInput (Xseq 0) v)) (G v) Ytest) μ ∧
      AEStronglyMeasurable
        (fun v ↦ pointwiseGridMSE (Fhat (restrictInput (Xseq 1) v)) (G v) Ytest) μ ∧
      AEStronglyMeasurable (fun v ↦
        pointwiseGridMSE (Fhat (restrictInput (Xseq 1) v)) (Fhat (restrictInput (Xseq 0) v)) Ytest)
        μ ∧
      2 * ((1 : ℝ) + 1) +
        2 * ((Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
          (2 * (loadBalancingFactor Ytrain Ytest hTrain : ℝ) - 1) *
          discreteInputGridError μ Fhat G restrictInput (Xseq 0) Ytrain +
        16 * (1 - (Ytrain.card : ℝ) / (Ytest.card : ℝ)) *
          ((1 : ℝ) ^ 2 *
            Metric.directedHausdorffDist (Ytest : Set (EuclideanSpace ℝ (Fin 1)))
              (Ytrain : Set (EuclideanSpace ℝ (Fin 1))) ^ (2 * (1 : ℝ))) = 6 ∧
      (6 : ℝ) < discreteInputGridError μ Fhat G restrictInput (Xseq 1) Ytest := by
  let Y : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Set.Ico (0 : ℝ) 1}
  let Yunit : Finset (EuclideanSpace ℝ (Fin 1)) := uniformGrid 1 1 Nat.one_pos
  have hTrain : Yunit.Nonempty := uniformGrid_nonempty 1 1 Nat.one_pos
  refine ⟨Y, Yunit, Yunit, hTrain, ceXseq, ceRestrict, Measure.dirac ceV₀,
    ceFhat, ceG, ?_⟩
  have hYunit_sub : (Yunit : Set (EuclideanSpace ℝ (Fin 1))) ⊆ Y := by
    intro y hy
    exact uniformGrid_subset_unitCube 1 1 Nat.one_pos hy 0
  have hceV₀_val : ∀ y, ceFhat ceV₀ y = 2 := by
    intro y
    simp only [ceFhat, ceV₀, cePoint_apply]
    norm_num
  have hce0_val : ∀ y, ceFhat (ceRestrict (ceXseq 0) ceV₀) y = 1 := by
    intro y
    simp only [ceFhat, (ceRestrict_ceXseq_zero ceV₀).1, (ceRestrict_ceXseq_zero ceV₀).2,
      ceV₀, cePoint_apply]
    norm_num
  have hce1_val : ∀ y, ceFhat (ceRestrict (ceXseq 1) ceV₀) y = 3 := by
    intro y
    simp only [ceFhat, (ceRestrict_ceXseq_one ceV₀).1, (ceRestrict_ceXseq_one ceV₀).2,
      ceV₀, cePoint_apply]
    norm_num
  have hce_ge2_val : ∀ k ≥ 2, ∀ y, ceFhat (ceRestrict (ceXseq k) ceV₀) y = 2 := by
    intro k hk y
    simp only [ceFhat, (ceRestrict_ceXseq_ge_two hk ceV₀).1,
      (ceRestrict_ceXseq_ge_two hk ceV₀).2, ceV₀, cePoint_apply]
    norm_num
  have hint_disc : ∀ k,
      Integrable (fun v ↦ pointwiseGridMSE (ceFhat v) (ceFhat (ceRestrict (ceXseq k) v)) Yunit)
        (Measure.dirac ceV₀) := fun k ↦
    integrable_dirac'
      (stronglyMeasurable_ceMSE ceFhat_measurable (ceFhat_restrict_measurable (ceXseq k)) Yunit)
      eNorm_lt_top
  have hDisc0 : HasDiscreteDiscretizationError (Measure.dirac ceV₀) ceFhat ceRestrict
      (ceXseq 0) Yunit 1 := by
    refine ⟨hint_disc 0, ?_⟩
    rw [gridError_dirac_ce ceFhat_measurable (ceFhat_restrict_measurable (ceXseq 0)),
      pointwiseGridMSE_unit_const 2 1 hceV₀_val hce0_val]
    norm_num
  have hDisc1 : HasDiscreteDiscretizationError (Measure.dirac ceV₀) ceFhat ceRestrict
      (ceXseq 1) Yunit 1 := by
    refine ⟨hint_disc 1, ?_⟩
    rw [gridError_dirac_ce ceFhat_measurable (ceFhat_restrict_measurable (ceXseq 1)),
      pointwiseGridMSE_unit_const 2 3 hceV₀_val hce1_val]
    norm_num
  have hDiscGe2 : ∀ k ≥ 2, HasDiscreteDiscretizationError (Measure.dirac ceV₀) ceFhat ceRestrict
      (ceXseq k) Yunit 0 := by
    intro k hk
    refine ⟨hint_disc k, ?_⟩
    rw [gridError_dirac_ce ceFhat_measurable (ceFhat_restrict_measurable (ceXseq k)),
      pointwiseGridMSE_unit_const 2 2 hceV₀_val (hce_ge2_val k hk)]
    norm_num
  have hceG_meas : ∀ y, Measurable (fun v : EuclideanSpace ℝ (Fin 1) → ℝ ↦ ceG v y) :=
    fun _ ↦ measurable_const
  have hceG_val : ∀ y, ceG ceV₀ y = 0 := fun _ ↦ rfl
  have hInv : DiscreteDiscretizationInvariant (Measure.dirac ceV₀) ceFhat ceRestrict
      ceXseq Yunit := by
    refine ⟨hint_disc, tendsto_atTop_of_eventually_const (i₀ := 2) fun k hk ↦ ?_⟩
    exact le_antisymm (hDiscGe2 k hk).gridError_le (gridError_nonneg _ _ _ _)
  have hTrainErr : discreteInputGridError (Measure.dirac ceV₀) ceFhat ceG
      ceRestrict (ceXseq 0) Yunit = 1 := by
    rw [discreteInputGridError_eq,
      gridError_dirac_ce (ceFhat_restrict_measurable (ceXseq 0)) hceG_meas,
      pointwiseGridMSE_unit_const 1 0 hce0_val hceG_val]
    norm_num
  have hTestErr : discreteInputGridError (Measure.dirac ceV₀) ceFhat ceG
      ceRestrict (ceXseq 1) Yunit = 9 := by
    rw [discreteInputGridError_eq,
      gridError_dirac_ce (ceFhat_restrict_measurable (ceXseq 1)) hceG_meas,
      pointwiseGridMSE_unit_const 3 0 hce1_val hceG_val]
    norm_num
  have hRhs :
      2 * ((1 : ℝ) + 1) +
        2 * ((Yunit.card : ℝ) / (Yunit.card : ℝ)) *
          (2 * (loadBalancingFactor Yunit Yunit hTrain : ℝ) - 1) *
          discreteInputGridError (Measure.dirac ceV₀) ceFhat ceG ceRestrict (ceXseq 0) Yunit +
        16 * (1 - (Yunit.card : ℝ) / (Yunit.card : ℝ)) *
          ((1 : ℝ) ^ 2 *
            Metric.directedHausdorffDist (Yunit : Set (EuclideanSpace ℝ (Fin 1)))
              (Yunit : Set (EuclideanSpace ℝ (Fin 1))) ^ (2 * (1 : ℝ))) = 6 := by
    rw [hTrainErr, loadBalancingFactor_self, Metric.directedHausdorffDist_self,
      div_self (Nat.cast_ne_zero.mpr hTrain.card_pos.ne')]
    norm_num
  refine ⟨Measure.dirac.isProbabilityMeasure, Finset.Subset.rfl, hYunit_sub, hYunit_sub,
    ceXseq_subset, ?_, ?_, ?_, hDisc0, hDisc1, hDiscGe2, hInv, hTrainErr, hTestErr, ?_, ?_, ?_, ?_,
    hRhs, ?_⟩
  · intro k v₁ v₂ hv x hx
    exact hv _ (ceRestrict_mem_uniformGrid (2 ^ (k + 1)) (by positivity) hx.1 hx.2)
  · intro v y₁ _ y₂ _
    simp [ceFhat]
  · intro v y₁ _ y₂ _
    simp [ceG]
  · exact integrable_dirac'
      (stronglyMeasurable_ceMSE (ceFhat_restrict_measurable (ceXseq 0)) (fun _ ↦ measurable_const)
        Yunit)
      eNorm_lt_top
  · exact (stronglyMeasurable_ceMSE (ceFhat_restrict_measurable (ceXseq 0))
      (fun _ ↦ measurable_const) Yunit).aestronglyMeasurable
  · exact (stronglyMeasurable_ceMSE (ceFhat_restrict_measurable (ceXseq 1))
      (fun _ ↦ measurable_const) Yunit).aestronglyMeasurable
  · exact (stronglyMeasurable_ceMSE (ceFhat_restrict_measurable (ceXseq 1))
      (ceFhat_restrict_measurable (ceXseq 0)) Yunit).aestronglyMeasurable
  · linarith

/-! ### 2. Concrete Non-Degenerate Intended-Domain Instantiation Witness -/

private def fnoWitnessDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | ∀ j : Fin 2, y j ∈ Set.Ico (0 : ℝ) 1}

private lemma fnoWitnessDomain_measurableSet : MeasurableSet fnoWitnessDomain := by
  have heq : fnoWitnessDomain =
      ⋂ j : Fin 2, (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) ⁻¹' Set.Ico 0 1 := by
    ext y
    simp [fnoWitnessDomain]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).measurable

private lemma fnoWitnessDomain_isBounded : Bornology.IsBounded fnoWitnessDomain := by
  have hsub :
      fnoWitnessDomain ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 2) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖y‖ ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (by norm_num)]
      calc
        ∑ j : Fin 2, ‖y j‖ ^ 2 ≤ ∑ _j : Fin 2, (1 : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj := hy j
          rw [Real.norm_eq_abs, abs_of_nonneg hj.1]
          exact pow_le_pow_left₀ hj.1 hj.2.le 2
        _ = 2 := by norm_num
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg 2)
  exact Metric.isBounded_closedBall.subset hsub

private lemma fnoWitnessDomain_volume_eq : volume fnoWitnessDomain = 1 := by
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹' fnoWitnessDomain =
      Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [fnoWitnessDomain]
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    fnoWitnessDomain_measurableSet.nullMeasurableSet, hpre, volume_pi_pi]
  simp

private lemma fnoWitnessDomain_volume_real_eq : volume.real fnoWitnessDomain = 1 := by
  rw [Measure.real_def, fnoWitnessDomain_volume_eq, ENNReal.toReal_one]

private def fnoMode1 : Fin 2 → ℤ := fun j ↦ if j = 0 then 1 else 0

private def fnoMode2 : Fin 2 → ℤ := fun j ↦ if j = 0 then 0 else 1

private lemma fnoMode1_ne_zero : fnoMode1 ≠ 0 := by
  intro h
  have h0 : fnoMode1 0 = 0 := congrFun h 0
  simp [fnoMode1] at h0

private lemma fnoMode2_ne_zero : fnoMode2 ≠ 0 := by
  intro h
  have h1 : fnoMode2 1 = 0 := congrFun h 1
  simp [fnoMode2] at h1

private lemma fnoMode1_ne_fnoMode2 : fnoMode1 ≠ fnoMode2 := by
  intro h
  have h0 : fnoMode1 0 = fnoMode2 0 := congrFun h 0
  simp [fnoMode1, fnoMode2] at h0

private def fnoModes : Finset (Fin 2 → ℤ) := {fnoMode1, fnoMode2}

private def fnoWeights : (Fin 2 → ℤ) → ℂ :=
  fun m ↦ if m = fnoMode1 then 1 else if m = fnoMode2 then Complex.I else 0

private lemma norm_modeVec_eq_one (m : Fin 2 → ℤ)
    (hm : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun j ↦ (m j : ℝ))‖ ^ 2 = 1) :
    ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun j ↦ (m j : ℝ))‖ = 1 := by
  have hsq : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun j ↦ (m j : ℝ))‖ ^ 2 = (1 : ℝ) ^ 2 := by
    simpa using hm
  exact le_antisymm (le_of_sq_le_sq hsq.le zero_le_one)
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

private lemma fnoLipschitzConst_witness :
    fnoLipschitzConst fnoModes fnoWeights = NNReal.mk (4 * Real.pi) (by positivity) := by
  rw [← NNReal.coe_inj, fnoLipschitzConst_eq, fnoModes, Finset.sum_pair fnoMode1_ne_fnoMode2]
  have hw1 : ‖fnoWeights fnoMode1‖ = 1 := by simp [fnoWeights]
  have hw2 : ‖fnoWeights fnoMode2‖ = 1 := by
    simp [fnoWeights, fnoMode1_ne_fnoMode2.symm]
  have hn1 : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun j ↦ (fnoMode1 j : ℝ))‖ = 1 := by
    refine norm_modeVec_eq_one fnoMode1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [fnoMode1]
  have hn2 : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun j ↦ (fnoMode2 j : ℝ))‖ = 1 := by
    refine norm_modeVec_eq_one fnoMode2 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [fnoMode2]
  rw [hw1, hw2, hn1, hn2]
  change 2 * Real.pi * (1 * 1 + 1 * 1) = 4 * Real.pi
  ring

private def fnoBias (y : EuclideanSpace ℝ (Fin 2)) : ℝ := y 0

private lemma fnoBias_meas :
    AEStronglyMeasurable fnoBias (volume.restrict fnoWitnessDomain) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).aestronglyMeasurable

private lemma fnoBias_holder : HolderOnWith 1 1 fnoBias fnoWitnessDomain := by
  have hLip : LipschitzWith 1 fnoBias := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [NNReal.coe_one, one_mul]
    exact PiLp.dist_apply_le y₁ y₂ 0
  exact hLip.holderWith.holderOnWith fnoWitnessDomain

private lemma fnoBias_ne_zero : fnoBias ≠ 0 := by
  intro h
  have h0 : fnoBias ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun _ ↦ 1)) = 0 := congrFun h _
  simp [fnoBias] at h0

private lemma memLp_const_one_witness :
    MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 2
      (volume.restrict fnoWitnessDomain) := by
  refine memLp_of_holderOnWith_of_pos fnoWitnessDomain_isBounded fnoWitnessDomain_measurableSet
    (c := 0) (α := 1) zero_lt_one ?_
  intro y₁ _ y₂ _
  simp

private noncomputable def fnoInputWitness :
    MeasureTheory.Lp ℝ 2 (volume.restrict fnoWitnessDomain) :=
  memLp_const_one_witness.toLp (fun _ ↦ (1 : ℝ))

private lemma nnnorm_fnoInputWitness : ‖fnoInputWitness‖₊ = 1 := by
  rw [← NNReal.coe_inj, coe_nnNorm, fnoInputWitness, Lp.norm_toLp,
    eLpNorm_const' (1 : ℝ) two_ne_zero ENNReal.coe_ne_top]
  simp [fnoWitnessDomain_volume_eq]

private lemma fnoInputWitness_ne_zero : fnoInputWitness ≠ 0 := by
  intro h
  have hn : ‖fnoInputWitness‖₊ = 0 := by simp [h]
  rw [nnnorm_fnoInputWitness] at hn
  exact one_ne_zero hn

private noncomputable def fnoGroundLayer :
    NeuralOperatorLayer 2 fnoWitnessDomain 1 :=
  fnoLayer fnoWitnessDomain_isBounded {0} (fun _ ↦ 1) fnoBias le_rfl
    fnoBias_meas fnoBias_holder

private lemma fnoGroundLayer_eval_holderOnWith
    (w : MeasureTheory.Lp ℝ 2 (volume.restrict fnoWitnessDomain)) (hw : ‖w‖₊ ≤ 1) :
    HolderOnWith (NNReal.mk (4 * Real.pi + 1) (by positivity)) 1
      (fnoGroundLayer.eval w) fnoWitnessDomain := by
  have hraw := fnoLayer_eval_holderOnWith fnoWitnessDomain_isBounded {0} (fun _ ↦ 1) fnoBias
    le_rfl fnoBias_meas fnoBias_holder w
  let c : ℝ≥0 := NNReal.mk (4 * Real.pi + 1) (by positivity)
  have hconst_le :
      fnoLipschitzConst {0} (fun _ : Fin 2 → ℤ ↦ (1 : ℂ)) *
        (Metric.diam fnoWitnessDomain).toNNReal ^ (1 - ((1 : ℝ≥0) : ℝ)) *
        NNReal.sqrt (volume.real fnoWitnessDomain).toNNReal * ‖w‖₊ + 1 ≤ c := by
    rw [← NNReal.coe_le_coe]
    have hzero_vec : (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := rfl
    have hlip0 : (fnoLipschitzConst {0} (fun _ : Fin 2 → ℤ ↦ (1 : ℂ)) : ℝ) = 0 := by
      rw [fnoLipschitzConst_eq, Finset.sum_singleton]
      simp only [Pi.zero_apply, Int.cast_zero, hzero_vec, norm_zero, mul_zero]
    have hw_r : (‖w‖₊ : ℝ) ≤ 1 := hw
    dsimp only [c]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, sub_self, NNReal.rpow_zero,
      mul_one, fnoWitnessDomain_volume_real_eq, Real.toNNReal_one, NNReal.sqrt_one,
      hlip0, zero_mul, zero_add]
    change (1 : ℝ) ≤ 4 * Real.pi + 1
    linarith [Real.pi_pos]
  exact hraw.mono_const hconst_le

private lemma fnoGroundLayer_eval_zero_ne_zero :
    fnoGroundLayer.eval fnoInputWitness 0 ≠ 0 := by
  rw [fnoGroundLayer, NeuralOperatorLayer.eval_apply, fnoLayer_k, fnoLayer_b]
  have hk_eq : ∀ x, fnoKernelReal {0} (fun _ : Fin 2 → ℤ ↦ (1 : ℂ)) 0 x = 1 := by
    intro x
    simp [fnoKernelReal_eq, fnoKernel_eq]
  have hint_eq :
      (∫ x in fnoWitnessDomain,
        fnoKernelReal {0} (fun _ : Fin 2 → ℤ ↦ (1 : ℂ)) 0 x * fnoInputWitness x) = 1 := by
    simp_rw [hk_eq, one_mul]
    have hae : (fnoInputWitness : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict fnoWitnessDomain]
        fun _ ↦ (1 : ℝ) :=
      memLp_const_one_witness.coeFn_toLp
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one]
    simp [Measure.real_def, fnoWitnessDomain_volume_eq]
  rw [hint_eq]
  have hb0 : fnoBias 0 = 0 := rfl
  rw [hb0, add_zero, Real.relu_def]
  norm_num

/-- Concrete non-degenerate 2D FNO super-resolution witness on `Y = [0, 1)^2` instantiating
both `NeuralOperatorLayer` (`fnoLayer`) and `SkipNeuralOperatorLayer` (`fnoSkipLayer`) with
non-zero Fourier modes `{(1, 0), (0, 1)}`, non-zero complex weights, non-zero Hölder bias
`y ↦ y 0`, uniform grids `N₁ = 4`, `m = 2`, `N₂ = 8`, and a non-zero `L²(Y)` input function,
jointly satisfying all hypotheses of `fnoLayer_eval_holderOnWith`,
`fnoSkipLayer_eval_holderOnWith`, and `uniformGrid_generalization_bound_refined` with explicit
Hölder constant `4 * π + 1` and extrapolation error bound `(3 / 4) * (4 * π + 1) ^ 2`. -/
theorem intendedDomain_fno_superResolution_witness :
    ∃ (Y : Set (EuclideanSpace ℝ (Fin 2)))
      (hY : Bornology.IsBounded Y)
      (hY_meas : MeasurableSet Y)
      (modes : Finset (Fin 2 → ℤ))
      (weights : (Fin 2 → ℤ) → ℂ)
      (b : EuclideanSpace ℝ (Fin 2) → ℝ)
      (hb_meas : AEStronglyMeasurable b (volume.restrict Y))
      (hb_holder : HolderOnWith 1 1 b Y)
      (v : MeasureTheory.Lp ℝ 2 (volume.restrict Y)),
      let V := {w : MeasureTheory.Lp ℝ 2 (volume.restrict Y) // ‖w‖₊ ≤ 1}
      let mV : MeasurableSpace V := borel V
      ∃ (μ : Measure V)
        (Fhat G : V → EuclideanSpace ℝ (Fin 2) → ℝ),
        Y = {y : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, y j ∈ Set.Ico (0 : ℝ) 1} ∧
        modes.card = 2 ∧
        (∀ m ∈ modes, m ≠ 0) ∧
        (∀ m ∈ modes, weights m ≠ 0) ∧
        b = (fun y ↦ y 0) ∧
        b ≠ 0 ∧
        v ≠ 0 ∧
        ‖v‖₊ = 1 ∧
        IsProbabilityMeasure μ ∧
        G ≠ 0 ∧
        (let layer : NeuralOperatorLayer 2 Y 1 :=
           fnoLayer hY modes weights b le_rfl hb_meas hb_holder
         let skipLayer : SkipNeuralOperatorLayer 2 Y 1 :=
           fnoSkipLayer hY 1 modes weights b le_rfl hb_meas hb_holder
         let c : ℝ≥0 := NNReal.mk (4 * Real.pi + 1) (by positivity)
         let hN₁ : 0 < (4 : ℕ) := by decide
         let hN₂ : 0 < (8 : ℕ) := by decide
         HolderOnWith c 1 (layer.eval v) Y ∧
         skipLayer.skipWeight = 1 ∧
         (∃ cv : ℝ≥0, HolderOnWith cv 1 (skipLayer.eval (fun _ ↦ 1)) Y) ∧
         (uniformGrid 2 4 hN₁ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Y ∧
         (uniformGrid 2 8 hN₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Y ∧
         (∀ w, HolderOnWith c 1 (Fhat w) Y) ∧
         (∀ w, HolderOnWith c 1 (G w) Y) ∧
         Integrable (fun w ↦ pointwiseGridMSE (Fhat w) (G w) (uniformGrid 2 4 hN₁)) μ ∧
         gridError μ Fhat G (uniformGrid 2 8 hN₂) ≤
           2 * gridError μ Fhat G (uniformGrid 2 4 hN₁) +
           (1 - 1 / (2 : ℝ) ^ 2) *
             (8 * (c : ℝ) ^ 2 * (Real.sqrt 2 / (4 : ℝ)) ^ (2 * (1 : ℝ))) ∧
         gridError μ Fhat G (uniformGrid 2 8 hN₂) ≤
           2 * gridError μ Fhat G (uniformGrid 2 4 hN₁) +
           (3 / 4 : ℝ) * (4 * Real.pi + 1) ^ 2) := by
  let V : Type := {w : MeasureTheory.Lp ℝ 2 (volume.restrict fnoWitnessDomain) // ‖w‖₊ ≤ 1}
  let mV : MeasurableSpace V := borel V
  have hOpens : OpensMeasurableSpace V := ⟨le_rfl⟩
  let vBall : V := ⟨fnoInputWitness, le_of_eq nnnorm_fnoInputWitness⟩
  let layer := fnoLayer fnoWitnessDomain_isBounded fnoModes fnoWeights fnoBias le_rfl
    fnoBias_meas fnoBias_holder
  let skipLayer := fnoSkipLayer fnoWitnessDomain_isBounded 1 fnoModes fnoWeights fnoBias le_rfl
    fnoBias_meas fnoBias_holder
  let Fhat : V → EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ layer.eval w.1
  let G : V → EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ fnoGroundLayer.eval w.1
  let μ : Measure V := Measure.dirac vBall
  refine ⟨fnoWitnessDomain, fnoWitnessDomain_isBounded, fnoWitnessDomain_measurableSet,
    fnoModes, fnoWeights, fnoBias, fnoBias_meas, fnoBias_holder, fnoInputWitness,
    μ, Fhat, G, ?_⟩
  have hmodes_card : fnoModes.card = 2 := Finset.card_pair fnoMode1_ne_fnoMode2
  have hmodes_ne : ∀ m ∈ fnoModes, m ≠ 0 := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact fnoMode1_ne_zero
    · rw [Finset.mem_singleton.mp hm']
      exact fnoMode2_ne_zero
  have hweights_ne : ∀ m ∈ fnoModes, fnoWeights m ≠ 0 := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · simp [fnoWeights]
    · rw [Finset.mem_singleton.mp hm']
      simp [fnoWeights, fnoMode1_ne_fnoMode2.symm]
  have hG_ne : G ≠ 0 := by
    intro h
    have h0 : G vBall 0 = 0 := congrFun (congrFun h vBall) 0
    exact fnoGroundLayer_eval_zero_ne_zero h0
  refine ⟨rfl, hmodes_card, hmodes_ne, hweights_ne, rfl, fnoBias_ne_zero,
    fnoInputWitness_ne_zero, nnnorm_fnoInputWitness, Measure.dirac.isProbabilityMeasure, hG_ne, ?_⟩
  dsimp only
  let c : ℝ≥0 := NNReal.mk (4 * Real.pi + 1) (by positivity)
  let hN₁ : 0 < (4 : ℕ) := by decide
  let hN₂ : 0 < (8 : ℕ) := by decide
  let hm : 0 < (2 : ℕ) := by decide
  have hSkip_holder : ∃ cv : ℝ≥0,
      HolderOnWith cv 1 (skipLayer.eval (fun _ ↦ 1)) fnoWitnessDomain :=
    ⟨_, fnoSkipLayer_eval_holderOnWith fnoWitnessDomain_isBounded 1 fnoModes fnoWeights fnoBias
      le_rfl fnoBias_meas fnoBias_holder memLp_const_one_witness (cv := 0)
      (fun _ _ _ _ ↦ by simp)⟩
  have hFhat_holder : ∀ w : V, HolderOnWith c 1 (Fhat w) fnoWitnessDomain := by
    intro w
    have hraw := fnoLayer_eval_holderOnWith fnoWitnessDomain_isBounded fnoModes fnoWeights fnoBias
      le_rfl fnoBias_meas fnoBias_holder w.1
    have hconst_le :
        fnoLipschitzConst fnoModes fnoWeights *
          (Metric.diam fnoWitnessDomain).toNNReal ^ (1 - ((1 : ℝ≥0) : ℝ)) *
          NNReal.sqrt (volume.real fnoWitnessDomain).toNNReal * ‖w.1‖₊ + 1 ≤ c := by
      rw [← NNReal.coe_le_coe]
      have hlip : (fnoLipschitzConst fnoModes fnoWeights : ℝ) = 4 * Real.pi := by
        rw [fnoLipschitzConst_witness]
        rfl
      have hw_r : (‖w.1‖₊ : ℝ) ≤ 1 := w.2
      dsimp only [c]
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, sub_self, NNReal.rpow_zero,
        mul_one, fnoWitnessDomain_volume_real_eq, Real.toNNReal_one, NNReal.sqrt_one, hlip]
      have hmul : 4 * Real.pi * (‖w.1‖₊ : ℝ) ≤ 4 * Real.pi :=
        mul_le_of_le_one_right (by positivity) hw_r
      exact add_le_add_left hmul 1
    exact hraw.mono_const hconst_le
  have hG_holder : ∀ w : V, HolderOnWith c 1 (G w) fnoWitnessDomain :=
    fun w ↦ fnoGroundLayer_eval_holderOnWith w.1 w.2
  have hTrainSub : (uniformGrid 2 4 hN₁ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fnoWitnessDomain :=
    uniformGrid_subset_unitCube 2 4 hN₁
  have hTestSub : (uniformGrid 2 8 hN₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fnoWitnessDomain :=
    uniformGrid_subset_unitCube 2 8 hN₂
  have hint : Integrable (fun w ↦ pointwiseGridMSE (Fhat w) (G w) (uniformGrid 2 4 hN₁)) μ :=
    integrable_dirac eNorm_lt_top
  have hmeasTest :
      AEStronglyMeasurable (fun w ↦ pointwiseGridMSE (Fhat w) (G w) (uniformGrid 2 8 hN₂)) μ :=
    (integrable_dirac eNorm_lt_top :
      Integrable (fun w ↦ pointwiseGridMSE (Fhat w) (G w) (uniformGrid 2 8 hN₂))
        μ).aestronglyMeasurable
  have hub := uniformGrid_generalization_bound_refined μ hN₁ hN₂ hm rfl hTrainSub hTestSub
    (c := c) (α := 1) zero_lt_one hFhat_holder hG_holder hint hmeasTest
  have hsimp :
      2 * gridError μ Fhat G (uniformGrid 2 4 hN₁) +
        (1 - 1 / (2 : ℝ) ^ 2) *
          (8 * (c : ℝ) ^ 2 * (Real.sqrt 2 / (4 : ℝ)) ^ (2 * (1 : ℝ))) =
      2 * gridError μ Fhat G (uniformGrid 2 4 hN₁) +
        (3 / 4 : ℝ) * (4 * Real.pi + 1) ^ 2 := by
    have hsq2 : (Real.sqrt 2 / (4 : ℝ)) ^ (2 * (1 : ℝ)) = 1 / 8 := by
      norm_num [div_pow]
    rw [hsq2]
    have hc_r : (c : ℝ) = 4 * Real.pi + 1 := rfl
    rw [hc_r]
    ring
  refine ⟨hFhat_holder vBall, rfl, hSkip_holder, hTrainSub, hTestSub, hFhat_holder, hG_holder,
    hint, hub, ?_⟩
  exact hub.trans_eq hsimp

end Papers.arxiv_2606_00296

end
