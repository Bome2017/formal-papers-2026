module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Unique Subedi and Ambuj Tewari, "Is Zero-Shot Super-Resolution Possible in Operator Learning?",
arXiv:2606.00296 (v1), https://arxiv.org/abs/2606.00296. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.IntegralOperator.RegularKernel
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2606_00296.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Rademacher Rank-One Integral Operators on `L²([0, 1))`

This module constructs the Rademacher rank-one integral operator family `\mathcal{G}` on
`L²([0, 1))` and establishes the coarse-grid recovery part of the lower-bound construction from
Section 4 and Appendices A.1–A.2 of Unique Subedi and Ambuj Tewari, *"Is Zero-Shot
Super-Resolution Possible in Operator Learning?"* (`arXiv:2606.00296v1`), reusing
`MeasureTheory.rankOneKernelCLM` from `PaperLib`:

1. **Uniform Lebesgue measure and 1D grids on `[0, 1)`**:
   `Papers.arxiv_2606_00296.unitIntervalMeasure`,
   `Papers.arxiv_2606_00296.unitIntervalGrid`, and rational subtype
   `Papers.arxiv_2606_00296.QUnit`.
2. **Rademacher kernels and weighted first moment**:
   `Papers.arxiv_2606_00296.rademacherKernelFun`,
   `Papers.arxiv_2606_00296.rademacherKernelFun_ae_eq_id`,
   `Papers.arxiv_2606_00296.memLp_rademacherKernelFun`,
   `Papers.arxiv_2606_00296.weightedMoment`, and
   `Papers.arxiv_2606_00296.weightedMoment_ge_of_ae_ge`.
3. **Rademacher rank-one operator class and coarse-grid learning** (Appendices A.1–A.2):
   `Papers.arxiv_2606_00296.rankOneIntegralOp`,
   `Papers.arxiv_2606_00296.rankOneIntegralOp_opNorm_le_one`,
   `Papers.arxiv_2606_00296.rankOneIntegralOp_isRankOne`,
   `Papers.arxiv_2606_00296.rankOneOperatorClass`,
   `Papers.arxiv_2606_00296.singleSampleOperator`,
   `Papers.arxiv_2606_00296.singleSampleEstimator`, and
   `Papers.arxiv_2606_00296.impossibility_part_one`.

## Main declarations

* `Papers.arxiv_2606_00296.unitIntervalMeasure`, `Papers.arxiv_2606_00296.unitIntervalGrid`,
  `Papers.arxiv_2606_00296.QUnit`, `Papers.arxiv_2606_00296.rademacherKernelFun`
* `Papers.arxiv_2606_00296.weightedMoment`, `Papers.arxiv_2606_00296.weightedMomentCLM`,
  `Papers.arxiv_2606_00296.weightedMoment_ge_of_ae_ge`
* `Papers.arxiv_2606_00296.rankOneIntegralOp`,
  `Papers.arxiv_2606_00296.rankOneIntegralOp_opNorm_le_one`,
  `Papers.arxiv_2606_00296.rankOneIntegralOp_isRankOne`,
  `Papers.arxiv_2606_00296.rankOneOperatorClass`
* `Papers.arxiv_2606_00296.singleSampleSign`,
  `Papers.arxiv_2606_00296.singleSampleOperator`,
  `Papers.arxiv_2606_00296.singleSampleEstimator`,
  `Papers.arxiv_2606_00296.measurable_singleSampleEstimator`,
  `Papers.arxiv_2606_00296.impossibility_part_one`

## Source correspondence

* Appendix A.1: `unitIntervalMeasure`, `QUnit`, `rademacherKernelFun`,
  `weightedMoment`, `rankOneIntegralOp`, `rankOneIntegralOp_opNorm_le_one`,
  `rankOneIntegralOp_isRankOne`, `rankOneOperatorClass`.
* Section 4 and Appendix A.2 (`\label{thm:lb-general}`, part (i)):
  `singleSampleOperator`, `singleSampleEstimator`, `impossibility_part_one`.

## Formalization Notes

See `Papers/arxiv_2606_00296/LowerBound.lean` and `README.md#formalization-notes` for the
positivity vs. modulus discrepancy (`a ≤ v x ≤ 1` vs. `a ≤ |v x| ≤ 1`) in `\label{thm:lb-general}`.
-/

@[expose] public section

namespace Papers.arxiv_2606_00296

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal NNReal BigOperators

/-! ### 1. Uniform Lebesgue Measure and 1D Grids on `[0, 1)` -/

/-- Uniform Lebesgue probability measure on `[0, 1)`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

/-- Definitional equation for `unitIntervalMeasure`. -/
theorem unitIntervalMeasure_eq :
    unitIntervalMeasure = volume.restrict (Set.Ico (0 : ℝ) 1) := rfl

/-- `unitIntervalMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUnitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure := by
  rw [isProbabilityMeasure_iff, unitIntervalMeasure_eq,
    Measure.restrict_apply_univ, Real.volume_Ico]
  norm_num

/-- `unitIntervalMeasure` assigns zero measure to singletons. -/
instance instNullSingletonClassUnitIntervalMeasure :
    NullSingletonClass unitIntervalMeasure := by
  refine ⟨fun x ↦ le_antisymm ?_ bot_le⟩
  rw [unitIntervalMeasure_eq]
  exact le_trans (Measure.restrict_apply_le _ _) (by simp)

/-- Borel measurable space on `L²(unitIntervalMeasure)`. -/
noncomputable scoped instance instMeasurableSpaceLpUnitInterval :
    MeasurableSpace (MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :=
  borel _

/-- `L²(unitIntervalMeasure)` is a Borel space. -/
scoped instance instBorelSpaceLpUnitInterval :
    BorelSpace (MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :=
  ⟨rfl⟩

/-- Uniform `N`-point grid `{0, 1 / N, ..., (N - 1) / N}` on `[0, 1)`. -/
noncomputable def unitIntervalGrid (N : ℕ) (hN : 0 < N) : Finset ℝ :=
  Finset.univ.map
    ⟨fun k : Fin N ↦ (k : ℝ) / (N : ℝ), fun k₁ k₂ h ↦ by
      ext
      exact Nat.cast_injective
        ((div_left_inj₀ (Nat.cast_ne_zero.mpr hN.ne')).mp h)⟩

/-- Definitional equation for `unitIntervalGrid`. -/
theorem unitIntervalGrid_eq (N : ℕ) (hN : 0 < N) :
    unitIntervalGrid N hN =
      Finset.univ.map
        ⟨fun k : Fin N ↦ (k : ℝ) / (N : ℝ), fun k₁ k₂ h ↦ by
          ext
          exact Nat.cast_injective
            ((div_left_inj₀ (Nat.cast_ne_zero.mpr hN.ne')).mp h)⟩ := rfl

/-- The cardinality of `unitIntervalGrid N hN` is `N`. -/
@[simp]
theorem card_unitIntervalGrid (N : ℕ) (hN : 0 < N) :
    (unitIntervalGrid N hN).card = N := by
  rw [unitIntervalGrid_eq, Finset.card_map, Finset.card_fin]

/-- Membership characterization for `unitIntervalGrid`. -/
theorem mem_unitIntervalGrid_iff (N : ℕ) (hN : 0 < N) (y : ℝ) :
    y ∈ unitIntervalGrid N hN ↔ ∃ k : Fin N, (k : ℝ) / (N : ℝ) = y := by
  rw [unitIntervalGrid_eq, Finset.mem_map]
  simp only [Finset.mem_univ, true_and]
  rfl

/-- If `N₂ = m * N₁` with `0 < N₁` and `0 < m`, then `unitIntervalGrid N₁ hN₁` is a subset of
`unitIntervalGrid N₂ hN₂`. -/
theorem unitIntervalGrid_subset_of_dvd {N₁ N₂ m : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hm : 0 < m) (hEq : N₂ = m * N₁) :
    unitIntervalGrid N₁ hN₁ ⊆ unitIntervalGrid N₂ hN₂ := by
  intro y hy
  rw [mem_unitIntervalGrid_iff] at hy ⊢
  obtain ⟨k, rfl⟩ := hy
  refine ⟨⟨m * k.val, ?_⟩, ?_⟩
  · rw [hEq]
    exact Nat.mul_lt_mul_of_pos_left k.isLt hm
  · simp only [Nat.cast_mul, hEq]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hm_ne]

/-- Every point of `unitIntervalGrid N hN` belongs to `[0, 1)`. -/
theorem unitIntervalGrid_subset_Ico (N : ℕ) (hN : 0 < N) :
    (unitIntervalGrid N hN : Set ℝ) ⊆ Set.Ico 0 1 := by
  intro y hy
  obtain ⟨k, rfl⟩ := (mem_unitIntervalGrid_iff N hN y).mp hy
  rw [Set.mem_Ico]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact ⟨by positivity, (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr k.isLt)⟩

/-- Every point of `unitIntervalGrid N hN` is rational. -/
theorem unitIntervalGrid_subset_rat (N : ℕ) (hN : 0 < N) :
    (unitIntervalGrid N hN : Set ℝ) ⊆ Set.range ((↑) : ℚ → ℝ) := by
  intro y hy
  obtain ⟨k, rfl⟩ := (mem_unitIntervalGrid_iff N hN y).mp hy
  refine ⟨(k : ℚ) / (N : ℚ), ?_⟩
  push_cast
  rfl

/-! ### 2. Rademacher Kernels and Weighted First Moment -/

/-- Countable subtype of rational numbers in `[0, 1)`. -/
abbrev QUnit : Type :=
  {y : ℝ // y ∈ Set.Ico (0 : ℝ) 1 ∧ y ∈ Set.range ((↑) : ℚ → ℝ)}

/-- Rademacher-modified kernel function `f_ξ : ℝ → ℝ` taking values `±1` according to `ξ` on
`ℚ ∩ [0, 1)` and `y` elsewhere. -/
noncomputable def rademacherKernelFun (ξ : QUnit → Bool) (y : ℝ) : ℝ := by
  classical
  exact if hy : y ∈ Set.Ico (0 : ℝ) 1 ∧ y ∈ Set.range ((↑) : ℚ → ℝ) then
    if ξ ⟨y, hy⟩ then 1 else -1
  else y

/-- Evaluation of `rademacherKernelFun` at rational points in `[0, 1)`. -/
@[simp]
theorem rademacherKernelFun_of_mem (ξ : QUnit → Bool) {y : ℝ}
    (hy : y ∈ Set.Ico (0 : ℝ) 1 ∧ y ∈ Set.range ((↑) : ℚ → ℝ)) :
    rademacherKernelFun ξ y = if ξ ⟨y, hy⟩ then 1 else -1 := by
  apply dite_eq_left

/-- Evaluation of `rademacherKernelFun` outside `ℚ ∩ [0, 1)`. -/
theorem rademacherKernelFun_of_notMem (ξ : QUnit → Bool) {y : ℝ}
    (hy : ¬ (y ∈ Set.Ico (0 : ℝ) 1 ∧ y ∈ Set.range ((↑) : ℚ → ℝ))) :
    rademacherKernelFun ξ y = y := by
  apply dite_eq_right
  intro h
  exact False.elim (hy h)

/-- Definitional equation for `rademacherKernelFun`. -/
theorem rademacherKernelFun_eq (ξ : QUnit → Bool) (y : ℝ)
    [Decidable (y ∈ Set.Ico (0 : ℝ) 1 ∧ y ∈ Set.range ((↑) : ℚ → ℝ))] :
    rademacherKernelFun ξ y =
      if hy : y ∈ Set.Ico (0 : ℝ) 1 ∧ y ∈ Set.range ((↑) : ℚ → ℝ) then
        if ξ ⟨y, hy⟩ then 1 else -1
      else y := by
  by_cases hy : y ∈ Set.Ico (0 : ℝ) 1 ∧ y ∈ Set.range ((↑) : ℚ → ℝ)
  · rw [rademacherKernelFun_of_mem ξ hy]
    symm
    apply dite_eq_left
  · rw [rademacherKernelFun_of_notMem ξ hy]
    symm
    apply dite_eq_right
    intro h
    exact False.elim (hy h)

/-- Since `ℚ ∩ [0, 1)` is countable, `rademacherKernelFun ξ` agrees almost everywhere with the
identity function under `unitIntervalMeasure`. -/
theorem rademacherKernelFun_ae_eq_id (ξ : QUnit → Bool) :
    rademacherKernelFun ξ =ᵐ[unitIntervalMeasure] id := by
  let S : Set ℝ := {y | y ∈ Set.Ico (0 : ℝ) 1 ∧ y ∈ Set.range ((↑) : ℚ → ℝ)}
  have hS_count : S.Countable :=
    (Set.countable_range ((↑) : ℚ → ℝ)).mono fun _ hy ↦ hy.2
  have hS_meas : unitIntervalMeasure S = 0 := hS_count.measure_zero unitIntervalMeasure
  have hae : ∀ᵐ y ∂unitIntervalMeasure, y ∉ S := compl_mem_ae_iff.mpr hS_meas
  filter_upwards [hae] with y hy
  exact rademacherKernelFun_of_notMem ξ hy

/-- The identity function on `ℝ` is square-integrable under `unitIntervalMeasure`. -/
theorem memLp_id_unitInterval : MemLp (id : ℝ → ℝ) 2 unitIntervalMeasure := by
  refine MemLp.of_bound continuous_id.aestronglyMeasurable 1 ?_
  rw [unitIntervalMeasure_eq]
  refine ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ ?_
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2.le

/-- Integral of `x ^ 2` over `[0, 1)` under `unitIntervalMeasure`. -/
theorem integral_sq_unitInterval :
    ∫ x : ℝ, x ^ 2 ∂unitIntervalMeasure = 1 / 3 := by
  rw [unitIntervalMeasure_eq, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  norm_num

/-- Integral of `x` over `[0, 1)` under `unitIntervalMeasure`. -/
theorem integral_id_unitInterval :
    ∫ x : ℝ, x ∂unitIntervalMeasure = 1 / 2 := by
  rw [unitIntervalMeasure_eq, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

/-- Every `rademacherKernelFun ξ` belongs to `L²(unitIntervalMeasure)`. -/
theorem memLp_rademacherKernelFun (ξ : QUnit → Bool) :
    MemLp (rademacherKernelFun ξ) 2 unitIntervalMeasure :=
  memLp_id_unitInterval.ae_eq (rademacherKernelFun_ae_eq_id ξ).symm

/-- The `L²` norm of `rademacherKernelFun ξ` on `[0, 1)` equals `√(1 / 3)`. -/
theorem norm_toLp_rademacherKernelFun (ξ : QUnit → Bool) :
    ‖(memLp_rademacherKernelFun ξ).toLp (rademacherKernelFun ξ)‖ = Real.sqrt (1 / 3) := by
  set fLp := (memLp_rademacherKernelFun ξ).toLp (rademacherKernelFun ξ)
  rw [norm_eq_sqrt_real_inner, L2.inner_def]
  have hcoe : (fLp : ℝ →ₘ[unitIntervalMeasure] ℝ) =ᵐ[unitIntervalMeasure]
      rademacherKernelFun ξ :=
    MemLp.coeFn_toLp (memLp_rademacherKernelFun ξ)
  have hae : (fun y ↦ inner ℝ (fLp y) (fLp y)) =ᵐ[unitIntervalMeasure] fun y : ℝ ↦ y ^ 2 := by
    filter_upwards [hcoe, rademacherKernelFun_ae_eq_id ξ] with y hy₁ hy₂
    rw [hy₁, hy₂, id_eq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hae, integral_sq_unitInterval]

private lemma norm_idLp :
    ‖memLp_id_unitInterval.toLp (id : ℝ → ℝ)‖ = Real.sqrt (1 / 3) := by
  set uLp := memLp_id_unitInterval.toLp (id : ℝ → ℝ)
  rw [norm_eq_sqrt_real_inner, L2.inner_def]
  have hcoe : (uLp : ℝ →ₘ[unitIntervalMeasure] ℝ) =ᵐ[unitIntervalMeasure] id :=
    MemLp.coeFn_toLp memLp_id_unitInterval
  have hae : (fun y ↦ inner ℝ (uLp y) (uLp y)) =ᵐ[unitIntervalMeasure] fun y : ℝ ↦ y ^ 2 := by
    filter_upwards [hcoe] with y hy
    rw [hy, id_eq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hae, integral_sq_unitInterval]

/-- Weighted first-moment functional `v ↦ ∫₀¹ x v(x) dx` on `L²([0, 1))`. -/
noncomputable def weightedMoment (v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) : ℝ :=
  ∫ x, x * v x ∂unitIntervalMeasure

/-- Definitional equation for `weightedMoment`. -/
theorem weightedMoment_eq (v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :
    weightedMoment v = ∫ x, x * v x ∂unitIntervalMeasure := rfl

private lemma weightedMoment_eq_inner (v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :
    weightedMoment v = inner ℝ (memLp_id_unitInterval.toLp (id : ℝ → ℝ)) v := by
  rw [weightedMoment_eq, L2.inner_def]
  have hcoe : (memLp_id_unitInterval.toLp (id : ℝ → ℝ) :
      ℝ →ₘ[unitIntervalMeasure] ℝ) =ᵐ[unitIntervalMeasure] id :=
    MemLp.coeFn_toLp memLp_id_unitInterval
  refine integral_congr_ae ?_
  filter_upwards [hcoe] with x hx
  rw [hx, id_eq, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Cauchy-Schwarz bound for `weightedMoment`. -/
theorem abs_weightedMoment_le (v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :
    |weightedMoment v| ≤ Real.sqrt (1 / 3) * ‖v‖ := by
  rw [weightedMoment_eq_inner, ← norm_idLp]
  exact abs_real_inner_le_norm (memLp_id_unitInterval.toLp (id : ℝ → ℝ)) v

/-- Continuous linear functional bundling `weightedMoment`. -/
noncomputable def weightedMomentCLM :
    MeasureTheory.Lp ℝ 2 unitIntervalMeasure →L[ℝ] ℝ :=
  innerSL ℝ (memLp_id_unitInterval.toLp (id : ℝ → ℝ))

/-- Evaluation of `weightedMomentCLM`. -/
@[simp]
theorem weightedMomentCLM_apply (v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :
    weightedMomentCLM v = weightedMoment v := by
  simp [weightedMomentCLM, weightedMoment_eq_inner]

/-- Continuity of `weightedMoment`. -/
theorem continuous_weightedMoment : Continuous weightedMoment := by
  have hfun : weightedMoment = weightedMomentCLM := by
    ext v
    exact (weightedMomentCLM_apply v).symm
  rw [hfun]
  exact weightedMomentCLM.continuous

/-- If `a ≤ v x` almost everywhere on `[0, 1)`, then `a / 2 ≤ weightedMoment v`. -/
theorem weightedMoment_ge_of_ae_ge {v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure} {a : ℝ}
    (hv : ∀ᵐ x ∂unitIntervalMeasure, a ≤ v x) :
    a / 2 ≤ weightedMoment v := by
  rw [weightedMoment_eq]
  have hx_nonneg : ∀ᵐ x ∂unitIntervalMeasure, (0 : ℝ) ≤ x := by
    rw [unitIntervalMeasure_eq]
    exact ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ hx.1
  have hae : ∀ᵐ x ∂unitIntervalMeasure, x * a ≤ x * v x := by
    filter_upwards [hx_nonneg, hv] with x hx0 hxv
    exact mul_le_mul_of_nonneg_left hxv hx0
  have hint₁ : Integrable (fun x : ℝ ↦ x * a) unitIntervalMeasure :=
    memLp_id_unitInterval.integrable_mul (q := 2) (memLp_const a)
  have hint₂ : Integrable (fun x : ℝ ↦ x * v x) unitIntervalMeasure :=
    memLp_id_unitInterval.integrable_mul (q := 2) (Lp.memLp v)
  have hmono : ∫ x : ℝ, x * a ∂unitIntervalMeasure ≤ ∫ x : ℝ, x * v x ∂unitIntervalMeasure :=
    integral_mono_ae hint₁ hint₂ hae
  have hleft : ∫ x : ℝ, x * a ∂unitIntervalMeasure = a / 2 := by
    rw [integral_mul_const, integral_id_unitInterval]
    ring
  exact hleft ▸ hmono

/-! ### 3. Rademacher Rank-One Operator Class and Coarse-Grid Learning -/

private instance instFactOneLeTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩

/-- Rank-one integral operator `(G_ξ v)(y) = f_ξ(y) * ∫₀¹ x v(x) dx` built via
`MeasureTheory.rankOneKernelCLM` and bundled as an `EvaluatedCLM`. -/
noncomputable def rankOneIntegralOp (ξ : QUnit → Bool) :
    EvaluatedCLM unitIntervalMeasure unitIntervalMeasure where
  toCLM := MeasureTheory.rankOneKernelCLM
    (memLp_rademacherKernelFun ξ) memLp_id_unitInterval
  toFun := fun v y ↦ rademacherKernelFun ξ y * weightedMoment v
  ae_eq := fun v ↦ by
    have hcoe := MeasureTheory.coeFn_rankOneKernelCLM
      (memLp_rademacherKernelFun ξ) memLp_id_unitInterval v
    filter_upwards [hcoe] with y hy
    rw [hy, weightedMoment_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [id_eq]
    ring

private lemma rankOneIntegralOp_toCLM (ξ : QUnit → Bool) :
    (rankOneIntegralOp ξ).toCLM =
      MeasureTheory.rankOneKernelCLM (memLp_rademacherKernelFun ξ) memLp_id_unitInterval := rfl

/-- Pointwise evaluation formula for `rankOneIntegralOp`. -/
@[simp]
theorem rankOneIntegralOp_toFun (ξ : QUnit → Bool)
    (v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) (y : ℝ) :
    (rankOneIntegralOp ξ).toFun v y = rademacherKernelFun ξ y * weightedMoment v := rfl

/-- Every operator `rankOneIntegralOp ξ` has operator norm at most `1` (since `1 / 3 ≤ 1`). -/
theorem rankOneIntegralOp_opNorm_le_one (ξ : QUnit → Bool) :
    (rankOneIntegralOp ξ).opNorm ≤ 1 := by
  rw [EvaluatedCLM.opNorm_eq, rankOneIntegralOp_toCLM]
  have hle := MeasureTheory.norm_rankOneKernelCLM_le
    (memLp_rademacherKernelFun ξ) memLp_id_unitInterval
  have hf_norm :
      (eLpNorm (rademacherKernelFun ξ) 2 unitIntervalMeasure).toReal = Real.sqrt (1 / 3) := by
    rw [← Lp.norm_toLp (rademacherKernelFun ξ) (memLp_rademacherKernelFun ξ)]
    exact norm_toLp_rademacherKernelFun ξ
  have hid_norm :
      (eLpNorm (id : ℝ → ℝ) 2 unitIntervalMeasure).toReal = Real.sqrt (1 / 3) := by
    rw [← Lp.norm_toLp (id : ℝ → ℝ) memLp_id_unitInterval]
    exact norm_idLp
  rw [ENNReal.toReal_mul, hf_norm, hid_norm, Real.mul_self_sqrt (by norm_num)] at hle
  linarith

/-- Every operator `rankOneIntegralOp ξ` has rank `1`. -/
theorem rankOneIntegralOp_isRankOne (ξ : QUnit → Bool) :
    (rankOneIntegralOp ξ).IsRankOne := by
  rw [EvaluatedCLM.isRankOne_iff, EvaluatedCLM.rank_eq, rankOneIntegralOp_toCLM]
  set fLp := (memLp_rademacherKernelFun ξ).toLp (rademacherKernelFun ξ)
  have hrange : LinearMap.range
      (MeasureTheory.rankOneKernelCLM
        (memLp_rademacherKernelFun ξ) memLp_id_unitInterval).toLinearMap =
      Submodule.span ℝ {fLp} := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      simp only [ContinuousLinearMap.coe_coe, MeasureTheory.rankOneKernelCLM_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton fLp))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨(3 : ℝ) • (memLp_id_unitInterval.toLp (id : ℝ → ℝ)), ?_⟩
      simp only [ContinuousLinearMap.coe_coe, MeasureTheory.rankOneKernelCLM_apply]
      have hcoe : (memLp_id_unitInterval.toLp (id : ℝ → ℝ) :
          ℝ →ₘ[unitIntervalMeasure] ℝ) =ᵐ[unitIntervalMeasure] id :=
        MemLp.coeFn_toLp memLp_id_unitInterval
      have hint_id : (∫ x, x * (memLp_id_unitInterval.toLp (id : ℝ → ℝ)) x ∂unitIntervalMeasure) =
          1 / 3 := by
        have hae : (fun x ↦ x * (memLp_id_unitInterval.toLp (id : ℝ → ℝ)) x) =ᵐ[unitIntervalMeasure]
            fun x : ℝ ↦ x ^ 2 := by
          filter_upwards [hcoe] with x hx
          rw [hx, id_eq, sq]
        rw [integral_congr_ae hae, integral_sq_unitInterval]
      have hsmul :
          (∫ x, id x * ((3 : ℝ) • memLp_id_unitInterval.toLp (id : ℝ → ℝ)) x
            ∂unitIntervalMeasure) = 1 := by
        have hae : (fun x ↦ id x * ((3 : ℝ) • memLp_id_unitInterval.toLp (id : ℝ → ℝ)) x)
            =ᵐ[unitIntervalMeasure]
            fun x ↦ 3 * (x * (memLp_id_unitInterval.toLp (id : ℝ → ℝ)) x) := by
          filter_upwards [Lp.coeFn_smul (3 : ℝ) (memLp_id_unitInterval.toLp (id : ℝ → ℝ))]
            with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul, id_eq]
          ring
        rw [integral_congr_ae hae, integral_const_mul, hint_id]
        norm_num
      rw [hsmul, one_smul]
  rw [hrange]
  have hf_ne : fLp ≠ 0 := by
    intro h0
    have hnorm : ‖fLp‖ = Real.sqrt (1 / 3) := norm_toLp_rademacherKernelFun ξ
    rw [h0, norm_zero] at hnorm
    have hpos : (0 : ℝ) < Real.sqrt (1 / 3) := Real.sqrt_pos.mpr (by norm_num)
    linarith
  exact finrank_span_singleton hf_ne

/-- The class `\mathcal{G}` of Rademacher rank-one integral operators on `L²([0, 1))`. -/
noncomputable def rankOneOperatorClass :
    Set (EvaluatedCLM unitIntervalMeasure unitIntervalMeasure) :=
  Set.range rankOneIntegralOp

/-- Membership characterization for `rankOneOperatorClass`. -/
theorem mem_rankOneOperatorClass_iff
    (G : EvaluatedCLM unitIntervalMeasure unitIntervalMeasure) :
    G ∈ rankOneOperatorClass ↔ ∃ ξ : QUnit → Bool, rankOneIntegralOp ξ = G := Iff.rfl

/-- Sign assignment on `ℚ ∩ [0, 1)` extracted from a single training pair `(v₁, w₁)` observed
on `unitIntervalGrid N₁ hN₁`. -/
noncomputable def singleSampleSign (N₁ : ℕ) (hN₁ : 0 < N₁)
    (sample : MeasureTheory.Lp ℝ 2 unitIntervalMeasure × (unitIntervalGrid N₁ hN₁ → ℝ))
    (q : QUnit) : Bool := by
  classical
  exact if hq : q.1 ∈ unitIntervalGrid N₁ hN₁ then
    decide (0 ≤ sample.2 ⟨q.1, hq⟩ / weightedMoment sample.1)
  else true

/-- Single-sample rank-one operator `G_{ξ'}` in `rankOneOperatorClass` trained from one sample
`(v₁, w₁)` observed on `unitIntervalGrid N₁ hN₁`. -/
noncomputable def singleSampleOperator (N₁ : ℕ) (hN₁ : 0 < N₁)
    (sample : MeasureTheory.Lp ℝ 2 unitIntervalMeasure × (unitIntervalGrid N₁ hN₁ → ℝ)) :
    EvaluatedCLM unitIntervalMeasure unitIntervalMeasure :=
  rankOneIntegralOp (singleSampleSign N₁ hN₁ sample)

/-- Definitional equation for `singleSampleOperator`. -/
theorem singleSampleOperator_eq (N₁ : ℕ) (hN₁ : 0 < N₁)
    (sample : MeasureTheory.Lp ℝ 2 unitIntervalMeasure × (unitIntervalGrid N₁ hN₁ → ℝ)) :
    singleSampleOperator N₁ hN₁ sample =
      rankOneIntegralOp (singleSampleSign N₁ hN₁ sample) := rfl

/-- `singleSampleOperator` belongs to `rankOneOperatorClass`. -/
theorem singleSampleOperator_mem_rankOneOperatorClass (N₁ : ℕ) (hN₁ : 0 < N₁)
    (sample : MeasureTheory.Lp ℝ 2 unitIntervalMeasure × (unitIntervalGrid N₁ hN₁ → ℝ)) :
    singleSampleOperator N₁ hN₁ sample ∈ rankOneOperatorClass :=
  ⟨singleSampleSign N₁ hN₁ sample, rfl⟩

/-- Pointwise estimator induced by `singleSampleOperator`. -/
noncomputable def singleSampleEstimator (N₁ : ℕ) (hN₁ : 0 < N₁)
    (sample : MeasureTheory.Lp ℝ 2 unitIntervalMeasure × (unitIntervalGrid N₁ hN₁ → ℝ)) :
    MeasureTheory.Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ :=
  (singleSampleOperator N₁ hN₁ sample).toFun

/-- Definitional equation for `singleSampleEstimator`. -/
theorem singleSampleEstimator_eq (N₁ : ℕ) (hN₁ : 0 < N₁)
    (sample : MeasureTheory.Lp ℝ 2 unitIntervalMeasure × (unitIntervalGrid N₁ hN₁ → ℝ)) :
    singleSampleEstimator N₁ hN₁ sample =
      (singleSampleOperator N₁ hN₁ sample).toFun := rfl

/-- Pointwise evaluation of `singleSampleEstimator` on `unitIntervalGrid N₁ hN₁`. -/
@[simp]
theorem singleSampleEstimator_of_mem (N₁ : ℕ) (hN₁ : 0 < N₁)
    (sample : MeasureTheory.Lp ℝ 2 unitIntervalMeasure × (unitIntervalGrid N₁ hN₁ → ℝ))
    (v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) {y : ℝ} (hy : y ∈ unitIntervalGrid N₁ hN₁) :
    singleSampleEstimator N₁ hN₁ sample v y =
      (if 0 ≤ sample.2 ⟨y, hy⟩ / weightedMoment sample.1 then (1 : ℝ) else -1) *
        weightedMoment v := by
  have hyQ : y ∈ Set.Ico (0 : ℝ) 1 ∧ y ∈ Set.range ((↑) : ℚ → ℝ) :=
    ⟨unitIntervalGrid_subset_Ico N₁ hN₁ hy, unitIntervalGrid_subset_rat N₁ hN₁ hy⟩
  rw [singleSampleEstimator_eq, singleSampleOperator_eq, rankOneIntegralOp_toFun,
    rademacherKernelFun_of_mem _ hyQ]
  have hsign : singleSampleSign N₁ hN₁ sample ⟨y, hyQ⟩ =
      decide (0 ≤ sample.2 ⟨y, hy⟩ / weightedMoment sample.1) := by
    rw [singleSampleSign]
    apply dite_eq_left
  rw [hsign]
  by_cases hnonneg : 0 ≤ sample.2 ⟨y, hy⟩ / weightedMoment sample.1
  · simp [hnonneg]
  · simp [hnonneg]

/-- Joint measurability of `singleSampleEstimator` in `(samples, v)` for any sample projection
`i₀ : Fin n`. -/
theorem measurable_singleSampleEstimator (N₁ : ℕ) (hN₁ : 0 < N₁) (n : ℕ) (i₀ : Fin n) :
    Measurable (Function.uncurry fun
      (samples : Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure × (unitIntervalGrid N₁ hN₁ → ℝ))
      (v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) ↦
      singleSampleEstimator N₁ hN₁ (samples i₀) v) := by
  refine measurable_pi_iff.mpr fun y ↦ ?_
  dsimp only [Function.uncurry_def]
  by_cases hy : y ∈ unitIntervalGrid N₁ hN₁
  · simp_rw [singleSampleEstimator_of_mem N₁ hN₁ _ _ hy]
    have hq : Measurable (fun p : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
        (unitIntervalGrid N₁ hN₁ → ℝ)) × MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦
        (p.1 i₀).2 (⟨y, hy⟩ : unitIntervalGrid N₁ hN₁) / weightedMoment (p.1 i₀).1) := by
      have hnum : Measurable (fun p : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
          (unitIntervalGrid N₁ hN₁ → ℝ)) × MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦
          (p.1 i₀).2 (⟨y, hy⟩ : unitIntervalGrid N₁ hN₁)) :=
        (measurable_pi_apply (⟨y, hy⟩ : unitIntervalGrid N₁ hN₁)).comp
          (measurable_snd.comp ((measurable_pi_apply i₀).comp measurable_fst))
      have hden : Measurable (fun p : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
          (unitIntervalGrid N₁ hN₁ → ℝ)) × MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦
          weightedMoment (p.1 i₀).1) :=
        continuous_weightedMoment.measurable.comp
          (measurable_fst.comp ((measurable_pi_apply i₀).comp measurable_fst))
      exact hnum.div hden
    have hite : Measurable (fun p : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
        (unitIntervalGrid N₁ hN₁ → ℝ)) × MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦
        if 0 ≤ (p.1 i₀).2 (⟨y, hy⟩ : unitIntervalGrid N₁ hN₁) / weightedMoment (p.1 i₀).1
        then (1 : ℝ) else -1) :=
      Measurable.ite (measurableSet_Ici.preimage hq) measurable_const measurable_const
    have hwm : Measurable (fun p : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
        (unitIntervalGrid N₁ hN₁ → ℝ)) × MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦
        weightedMoment p.2) :=
      continuous_weightedMoment.measurable.comp measurable_snd
    exact hite.mul hwm
  · by_cases hyQ : y ∈ Set.Ico (0 : ℝ) 1 ∧ y ∈ Set.range ((↑) : ℚ → ℝ)
    · have hsign : ∀ sample, singleSampleSign N₁ hN₁ sample ⟨y, hyQ⟩ = true := by
        intro sample
        rw [singleSampleSign]
        apply dite_eq_right
        intro h
        exact False.elim (hy h)
      have hfun : (fun p : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
          (unitIntervalGrid N₁ hN₁ → ℝ)) × MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦
          singleSampleEstimator N₁ hN₁ (p.1 i₀) p.2 y) =
          fun p ↦ weightedMoment p.2 := by
        ext p
        rw [singleSampleEstimator_eq, singleSampleOperator_eq, rankOneIntegralOp_toFun,
          rademacherKernelFun_of_mem _ hyQ, hsign (p.1 i₀)]
        simp
      rw [hfun]
      exact continuous_weightedMoment.measurable.comp measurable_snd
    · have hfun : (fun p : (Fin n → MeasureTheory.Lp ℝ 2 unitIntervalMeasure ×
          (unitIntervalGrid N₁ hN₁ → ℝ)) × MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦
          singleSampleEstimator N₁ hN₁ (p.1 i₀) p.2 y) =
          fun p ↦ y * weightedMoment p.2 := by
        ext p
        rw [singleSampleEstimator_eq, singleSampleOperator_eq, rankOneIntegralOp_toFun,
          rademacherKernelFun_of_notMem _ hyQ]
      rw [hfun]
      exact (continuous_const.mul continuous_weightedMoment).measurable.comp measurable_snd

/-- Perfect learning on the coarse training grid: for every `G ∈ rankOneOperatorClass`,
`singleSampleOperator` trained on a single draw `(v₁, G v₁|_{Y₁})` belongs to
`rankOneOperatorClass`, achieves zero expected MSE on `Y₁ = unitIntervalGrid N₁ hN₁` for `μ`-a.e.
`v₁`, and achieves zero expected error over `v₁ ~ μ`. -/
theorem impossibility_part_one
    (μ : Measure (MeasureTheory.Lp ℝ 2 unitIntervalMeasure))
    {a : ℝ} (ha : 0 < a)
    (hsupp : ∀ᵐ v ∂μ, ∀ᵐ x ∂unitIntervalMeasure, a ≤ v x ∧ v x ≤ 1)
    {G : EvaluatedCLM unitIntervalMeasure unitIntervalMeasure}
    (hG : G ∈ rankOneOperatorClass)
    (N₁ : ℕ) (hN₁ : 0 < N₁) :
    (∀ sample, singleSampleOperator N₁ hN₁ sample ∈ rankOneOperatorClass) ∧
    (∀ᵐ v₁ ∂μ,
      gridError μ
        (singleSampleEstimator N₁ hN₁
          (v₁, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun v₁ y.1))
        G.toFun (unitIntervalGrid N₁ hN₁) = 0) ∧
    (∫ v₁,
      gridError μ
        (singleSampleEstimator N₁ hN₁
          (v₁, fun y : unitIntervalGrid N₁ hN₁ ↦ G.toFun v₁ y.1))
        G.toFun (unitIntervalGrid N₁ hN₁) ∂μ = 0) := by
  obtain ⟨ξ, rfl⟩ := (mem_rankOneOperatorClass_iff G).mp hG
  have hae : ∀ᵐ v₁ ∂μ,
      gridError μ
        (singleSampleEstimator N₁ hN₁
          (v₁, fun y : unitIntervalGrid N₁ hN₁ ↦ (rankOneIntegralOp ξ).toFun v₁ y.1))
        (rankOneIntegralOp ξ).toFun (unitIntervalGrid N₁ hN₁) = 0 := by
    filter_upwards [hsupp] with v₁ hv₁
    have hwm_pos : 0 < weightedMoment v₁ := by
      have hge := weightedMoment_ge_of_ae_ge (hv₁.mono fun _ hx ↦ hx.1)
      linarith
    have hwm_ne : weightedMoment v₁ ≠ 0 := hwm_pos.ne'
    have hpt : ∀ v : MeasureTheory.Lp ℝ 2 unitIntervalMeasure,
        pointwiseGridMSE
          (singleSampleEstimator N₁ hN₁
            (v₁, fun y : unitIntervalGrid N₁ hN₁ ↦ (rankOneIntegralOp ξ).toFun v₁ y.1) v)
          ((rankOneIntegralOp ξ).toFun v) (unitIntervalGrid N₁ hN₁) = 0 := by
      intro v
      rw [pointwiseGridMSE_eq]
      have hsum : ∑ y ∈ unitIntervalGrid N₁ hN₁,
          (singleSampleEstimator N₁ hN₁
            (v₁, fun y : unitIntervalGrid N₁ hN₁ ↦ (rankOneIntegralOp ξ).toFun v₁ y.1) v y -
            (rankOneIntegralOp ξ).toFun v y) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hyQ : y ∈ Set.Ico (0 : ℝ) 1 ∧ y ∈ Set.range ((↑) : ℚ → ℝ) :=
          ⟨unitIntervalGrid_subset_Ico N₁ hN₁ hy, unitIntervalGrid_subset_rat N₁ hN₁ hy⟩
        rw [singleSampleEstimator_of_mem N₁ hN₁ _ v hy]
        dsimp only
        simp_rw [rankOneIntegralOp_toFun, mul_div_cancel_right₀ _ hwm_ne,
          rademacherKernelFun_of_mem ξ hyQ]
        cases ξ ⟨y, hyQ⟩ <;> norm_num
      rw [hsum, mul_zero]
    simp_rw [gridError_eq, hpt, integral_zero]
  exact ⟨singleSampleOperator_mem_rankOneOperatorClass N₁ hN₁, hae, integral_eq_zero_of_ae hae⟩

end Papers.arxiv_2606_00296

end
