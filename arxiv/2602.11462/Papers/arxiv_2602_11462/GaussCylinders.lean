module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ying Wai Lee, "Quantitative longest-run laws for
partial quotients", arXiv:2602.11462 (v1), https://arxiv.org/abs/2602.11462. Original paper
copyright (c) 2026 Ying Wai Lee, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2602_11462/README.md. -/

public import PaperLib.Algebra.GeneralisedGaussKuzmin.TailMixing
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Continued-Fraction Cylinders, Metallic Ratios, and Quantitative Gauss Mixing

This module formalizes the domain `UnitIrrational` (`[0, 1) \ ℚ`), the Gauss map and Gauss and
Lebesgue probability measures on `UnitIrrational`, continued-fraction partial quotients and
expansion uniqueness, rank-`k` cylinder sets, metallic ratios, and the quantitative mixing and
constant-word cylinder measure estimates for the Gauss dynamical system.

## Main declarations

- `Papers.arxiv_2602_11462.UnitIrrational`, `Papers.arxiv_2602_11462.goldenRatioSubOne`,
  `Papers.arxiv_2602_11462.unitGaussMap`, `Papers.arxiv_2602_11462.unitGaussMeasure`,
  `Papers.arxiv_2602_11462.unitLebesgueMeasure`: the irrational unit interval `[0, 1) \ ℚ`, its
  canonical golden-ratio inhabitant, the restricted Gauss transformation, and the induced Gauss and
  Lebesgue probability measures.
- `Papers.arxiv_2602_11462.unitFirstDigit`, `Papers.arxiv_2602_11462.cfPartQuot`,
  `Papers.arxiv_2602_11462.existsUnique_pos_cfExpansion`: positive partial quotients on
  `UnitIrrational` and existence and uniqueness of the positive continued-fraction expansion.
- `Papers.arxiv_2602_11462.cfWordCylinder`, `Papers.arxiv_2602_11462.cfConstCylinder`,
  `Papers.arxiv_2602_11462.diam_cfWordCylinder`, `Papers.arxiv_2602_11462.cfMetallicRatio`:
  rank-`k` general and constant-word cylinder sets, convergent diameter formula, and metallic
  ratios.
- `Papers.arxiv_2602_11462.cfHeadSigma`, `Papers.arxiv_2602_11462.cfTailSigma`,
  `Papers.arxiv_2602_11462.abs_unitGaussMeasure_real_cfHeadSigma_inter_cfTailSigma_sub_le`,
  `Papers.arxiv_2602_11462.exists_unitGaussMeasure_psiMixing`: finite-horizon and tail
  partial-quotient `σ`-algebras on `UnitIrrational` and quantitative exponential `ψ`-mixing under
  `unitGaussMeasure`.
- `Papers.arxiv_2602_11462.unitGaussMeasure_real_cfConstCylinder_explicit_bounds`,
  `Papers.arxiv_2602_11462.exists_unitGaussMeasure_cfConstCylinder_bounds`: explicit two-sided
  exponential Gauss-measure bounds for constant-word cylinders.
- `Papers.arxiv_2602_11462.summable_unitGaussMeasure_real_cfConstCylinder`,
  `Papers.arxiv_2602_11462.tsum_unitGaussMeasure_real_cfConstCylinder_le`,
  `Papers.arxiv_2602_11462.tsum_subtype_unitGaussMeasure_real_cfConstCylinder_le`: summability and
  golden-ratio exponential upper bound for constant-word cylinder measures summed over all digits.

## Source correspondence

- Source file: `main_0108.tex` (`arXiv:2602.11462v1`)
  - Section 2 (lines 59–63):
    `Papers.arxiv_2602_11462.existsUnique_pos_cfExpansion`,
    `Papers.arxiv_2602_11462.cfMetallicRatio`.
  - Section 5: `Papers.arxiv_2602_11462.unitGaussMeasure_real_eq_integral`.
  - Section 5:
    `Papers.arxiv_2602_11462.abs_unitGaussMeasure_real_cfHeadSigma_inter_cfTailSigma_sub_le`,
    `Papers.arxiv_2602_11462.exists_unitGaussMeasure_psiMixing`.
  - Section 5: `Papers.arxiv_2602_11462.diam_cfWordCylinder`.
  - Section 5:
    `Papers.arxiv_2602_11462.unitGaussMeasure_real_cfConstCylinder_explicit_bounds`,
    `Papers.arxiv_2602_11462.exists_unitGaussMeasure_cfConstCylinder_bounds`.
  - Section 5:
    `Papers.arxiv_2602_11462.summable_unitGaussMeasure_real_cfConstCylinder`,
    `Papers.arxiv_2602_11462.tsum_unitGaussMeasure_real_cfConstCylinder_le`,
    `Papers.arxiv_2602_11462.tsum_subtype_unitGaussMeasure_real_cfConstCylinder_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_11462

open Filter Function GenContFract MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Irrational Unit Interval, Gauss Map, and Gauss/Lebesgue Measures -/

section DomainAndMeasures

/-- The irrational numbers in the half-open unit interval `[0, 1) \ ℚ`. -/
abbrev UnitIrrational : Type :=
  {x : ℝ // x ∈ Ico (0 : ℝ) 1 ∧ Irrational x}

/-- The underlying set `{x : ℝ | x ∈ [0, 1) ∧ Irrational x}` of `UnitIrrational` is Borel
measurable. -/
theorem measurableSet_unitIrrational :
    MeasurableSet {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} := by
  have hirr : {x : ℝ | Irrational x} = (range (Rat.cast : ℚ → ℝ))ᶜ := by
    ext x
    exact ⟨fun hx hm ↦ hx hm, fun hx hm ↦ hx hm⟩
  have hset : {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} =
      Ico (0 : ℝ) 1 ∩ {x : ℝ | Irrational x} := rfl
  rw [hset, hirr]
  exact measurableSet_Ico.inter (countable_range _).measurableSet.compl

/-- Coercion `(Subtype.val : UnitIrrational → ℝ)` is a measurable embedding into `ℝ`. -/
theorem measurableEmbedding_unitIrrational_coe :
    MeasurableEmbedding (Subtype.val : UnitIrrational → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_unitIrrational

/-- The complement of `{x : ℝ | x ∈ [0, 1) ∧ Irrational x}` has `gaussMeasure` zero. -/
theorem gaussMeasure_compl_unitIrrational :
    gaussMeasure {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x}ᶜ = 0 := by
  have hsub : {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x}ᶜ ⊆
      (Icc (0 : ℝ) 1)ᶜ ∪ {1} ∪ range (Rat.cast : ℚ → ℝ) := by
    intro x hx
    by_cases hx01 : x ∈ Ico (0 : ℝ) 1
    · right
      have hnot : ¬ Irrational x := fun hirr ↦ hx ⟨hx01, hirr⟩
      obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hnot
      exact ⟨q, hq.symm⟩
    · left
      by_cases hx1 : x = 1
      · exact Or.inr hx1
      · left
        intro hIcc
        exact hx01 ⟨hIcc.1, lt_of_le_of_ne hIcc.2 hx1⟩
  have hrat : gaussMeasure (range (Rat.cast : ℚ → ℝ)) = 0 := by
    apply gaussMeasure_absolutelyContinuous_volume_restrict_Icc
    rw [Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono_null inter_subset_left ((countable_range _).measure_zero volume)
  exact measure_mono_null hsub <|
    measure_union_null (measure_union_null gaussMeasure_compl_Icc (gaussMeasure_singleton 1)) hrat

/-- The rational points in `[0, 1)` form a Lebesgue null set. -/
theorem volume_Ico_diff_unitIrrational :
    volume (Ico (0 : ℝ) 1 \ {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x}) = 0 := by
  have hsub : Ico (0 : ℝ) 1 \ {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} ⊆
      range (Rat.cast : ℚ → ℝ) := by
    intro x ⟨hx01, hnot⟩
    have hnot_irr : ¬ Irrational x := fun hirr ↦ hnot ⟨hx01, hirr⟩
    obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hnot_irr
    exact ⟨q, hq.symm⟩
  exact measure_mono_null hsub ((countable_range _).measure_zero volume)

/-- Canonical golden-ratio inhabitant `φ - 1 = (√5 - 1) / 2` of `UnitIrrational`. -/
noncomputable def goldenRatioSubOne : UnitIrrational :=
  ⟨Real.goldenRatio - 1,
    ⟨by linarith [Real.one_lt_goldenRatio], by linarith [Real.goldenRatio_lt_two]⟩,
    by simpa using Real.goldenRatio_irrational.sub_natCast 1⟩

/-- Definitional unfolding of `Papers.arxiv_2602_11462.goldenRatioSubOne`. -/
theorem goldenRatioSubOne_def :
    (goldenRatioSubOne : ℝ) = Real.goldenRatio - 1 := by rfl

@[simp, grind =]
theorem coe_goldenRatioSubOne : (goldenRatioSubOne : ℝ) = Real.goldenRatio - 1 := by rfl

/-- `UnitIrrational` is nonempty, witnessed by `goldenRatioSubOne`. -/
theorem nonempty_unitIrrational : Nonempty UnitIrrational :=
  ⟨goldenRatioSubOne⟩

/-- The Gauss transformation `T(x) = 1 / x - ⌊1 / x⌋` restricted to `UnitIrrational`. -/
noncomputable def unitGaussMap (x : UnitIrrational) : UnitIrrational :=
  ⟨gaussMap x.1, gaussMap_mem_Ico x.1, Irrational.gaussMap x.2.2⟩

/-- Definitional unfolding of `Papers.arxiv_2602_11462.unitGaussMap`. -/
theorem unitGaussMap_def (x : UnitIrrational) :
    unitGaussMap x = ⟨gaussMap x.1, gaussMap_mem_Ico x.1, Irrational.gaussMap x.2.2⟩ := by rfl

@[simp, grind =]
theorem coe_unitGaussMap (x : UnitIrrational) :
    ((unitGaussMap x : UnitIrrational) : ℝ) = gaussMap x.1 := by rfl

/-- Explicit floor formula `(unitGaussMap x : ℝ) = 1 / x - ⌊1 / x⌋` on `UnitIrrational`. -/
theorem coe_unitGaussMap_eq_inv_sub_floor (x : UnitIrrational) :
    ((unitGaussMap x : UnitIrrational) : ℝ) = 1 / (x : ℝ) - ⌊1 / (x : ℝ)⌋ := by
  rw [coe_unitGaussMap, gaussMap_eq_fract_inv, Int.fract, one_div]

@[simp, grind =]
theorem coe_iterate_unitGaussMap (k : ℕ) (x : UnitIrrational) :
    ((unitGaussMap^[k] x : UnitIrrational) : ℝ) = gaussMap^[k] x.1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, coe_unitGaussMap]

/-- Measurability of `unitGaussMap` on `UnitIrrational`. -/
theorem measurable_unitGaussMap : Measurable unitGaussMap :=
  (measurable_gaussMap.comp measurable_subtype_coe).subtype_mk

/-- The Gauss Borel probability measure on `UnitIrrational`, defined as the pullback of
`gaussMeasure` along `(Subtype.val : UnitIrrational → ℝ)`. -/
noncomputable def unitGaussMeasure : Measure UnitIrrational :=
  Measure.comap Subtype.val gaussMeasure

/-- Definitional unfolding of `Papers.arxiv_2602_11462.unitGaussMeasure`. -/
theorem unitGaussMeasure_def :
    unitGaussMeasure = Measure.comap Subtype.val gaussMeasure := by rfl

/-- Evaluation of `unitGaussMeasure` on a measurable subset `A ⊆ UnitIrrational`. -/
theorem unitGaussMeasure_apply {A : Set UnitIrrational} (hA : MeasurableSet A) :
    unitGaussMeasure A = gaussMeasure (Subtype.val '' A) := by
  rw [unitGaussMeasure_def]
  exact Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs ↦ measurableEmbedding_unitIrrational_coe.measurableSet_image.mpr hs) gaussMeasure hA

private lemma gaussMeasure_inter_unitIrrational (E : Set ℝ) :
    gaussMeasure (E ∩ {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x}) = gaussMeasure E := by
  have hdiff : gaussMeasure (E \ {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x}) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) gaussMeasure_compl_unitIrrational
  have hadd := measure_inter_add_sdiff E (μ := gaussMeasure) measurableSet_unitIrrational
  rwa [hdiff, add_zero] at hadd

/-- For any Borel set `E ⊆ ℝ`, `unitGaussMeasure (Subtype.val ⁻¹' E) = gaussMeasure E`. -/
theorem unitGaussMeasure_preimage {E : Set ℝ} (hE : MeasurableSet E) :
    unitGaussMeasure (Subtype.val ⁻¹' E) = gaussMeasure E := by
  have hrange : range (Subtype.val : UnitIrrational → ℝ) =
      {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} := by
    ext y
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  rw [unitGaussMeasure_apply (hE.preimage measurable_subtype_coe),
    image_preimage_eq_inter_range, hrange]
  exact gaussMeasure_inter_unitIrrational E

/-- Integral formula for `unitGaussMeasure.real A`: for every measurable set `A ⊆ UnitIrrational`,
`unitGaussMeasure.real A = (Real.log 2)⁻¹ * ∫ x in Subtype.val '' A, (1 + x)⁻¹`. -/
theorem unitGaussMeasure_real_eq_integral {A : Set UnitIrrational} (hA : MeasurableSet A) :
    unitGaussMeasure.real A = (Real.log 2)⁻¹ * ∫ x in Subtype.val '' A, (1 + x)⁻¹ := by
  have himg : MeasurableSet (Subtype.val '' A) :=
    measurableEmbedding_unitIrrational_coe.measurableSet_image.mpr hA
  have hsub : Subtype.val '' A ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, _, rfl⟩
    exact Ico_subset_Icc_self x.2.1
  rw [measureReal_def, unitGaussMeasure_apply hA, ← measureReal_def, gaussMeasure_def,
    genGaussMeasure_real_apply zero_lt_one himg, inter_eq_left.mpr hsub]
  have hfun : ∀ x : ℝ, genGaussDensity 1 x = (Real.log 2)⁻¹ * (1 + x)⁻¹ := fun x ↦ by
    rw [genGaussDensity_def, genGaussNormConst_one, div_eq_mul_inv]
  simp_rw [hfun]
  rw [integral_const_mul]

/-- `unitGaussMeasure` is a probability measure on `UnitIrrational`. -/
instance isProbabilityMeasure_unitGaussMeasure : IsProbabilityMeasure unitGaussMeasure := by
  refine ⟨?_⟩
  have hpre : (univ : Set UnitIrrational) = Subtype.val ⁻¹' univ := rfl
  rw [hpre, unitGaussMeasure_preimage MeasurableSet.univ, measure_univ]

/-- Invariance of `unitGaussMeasure` under `unitGaussMap`. -/
theorem measurePreserving_unitGaussMap :
    MeasurePreserving unitGaussMap unitGaussMeasure unitGaussMeasure := by
  refine ⟨measurable_unitGaussMap, ?_⟩
  ext A hA
  rw [Measure.map_apply measurable_unitGaussMap hA,
    unitGaussMeasure_apply (hA.preimage measurable_unitGaussMap), unitGaussMeasure_apply hA]
  have himg : MeasurableSet (Subtype.val '' A) :=
    measurableEmbedding_unitIrrational_coe.measurableSet_image.mpr hA
  have hset : Subtype.val '' (unitGaussMap ⁻¹' A) =
      (gaussMap ⁻¹' (Subtype.val '' A)) ∩ {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} := by
    ext y
    constructor
    · rintro ⟨x, hxA, rfl⟩
      exact ⟨⟨unitGaussMap x, hxA, rfl⟩, x.2⟩
    · rintro ⟨⟨z, hzA, hzy⟩, hy⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      have heq : unitGaussMap ⟨y, hy⟩ = z := Subtype.ext hzy.symm
      rwa [mem_preimage, heq]
  rw [hset, gaussMeasure_inter_unitIrrational,
    measurePreserving_gaussMap.measure_preimage himg.nullMeasurableSet]

/-- The Lebesgue probability measure on `UnitIrrational`, defined as the pullback of `volume`
along `(Subtype.val : UnitIrrational → ℝ)`. -/
noncomputable def unitLebesgueMeasure : Measure UnitIrrational :=
  Measure.comap Subtype.val volume

/-- Definitional unfolding of `Papers.arxiv_2602_11462.unitLebesgueMeasure`. -/
theorem unitLebesgueMeasure_def :
    unitLebesgueMeasure = Measure.comap Subtype.val volume := by rfl

/-- Evaluation of `unitLebesgueMeasure` on a measurable subset `A ⊆ UnitIrrational`. -/
theorem unitLebesgueMeasure_apply {A : Set UnitIrrational} (hA : MeasurableSet A) :
    unitLebesgueMeasure A = volume (Subtype.val '' A) := by
  rw [unitLebesgueMeasure_def]
  exact Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs ↦ measurableEmbedding_unitIrrational_coe.measurableSet_image.mpr hs) volume hA

/-- `unitLebesgueMeasure` is a probability measure on `UnitIrrational`. -/
instance isProbabilityMeasure_unitLebesgueMeasure : IsProbabilityMeasure unitLebesgueMeasure := by
  refine ⟨?_⟩
  have hrange : range (Subtype.val : UnitIrrational → ℝ) =
      {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} := by
    ext y
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  rw [unitLebesgueMeasure_apply MeasurableSet.univ, image_univ, hrange]
  have hsub : {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} ⊆ Ico (0 : ℝ) 1 := fun _ hx ↦ hx.1
  have hvol : volume {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} = volume (Ico (0 : ℝ) 1) := by
    refine le_antisymm (measure_mono hsub) ?_
    calc volume (Ico (0 : ℝ) 1)
        = volume ({x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} ∪
            (Ico (0 : ℝ) 1 \ {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x})) := by
          rw [Set.union_sdiff_self, union_eq_self_of_subset_left hsub]
      _ ≤ volume {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} +
            volume (Ico (0 : ℝ) 1 \ {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x}) :=
          measure_union_le _ _
      _ = volume {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} := by
          rw [volume_Ico_diff_unitIrrational, add_zero]
  rw [hvol, Real.volume_Ico]
  norm_num

/-- `unitGaussMeasure` is absolutely continuous with respect to `unitLebesgueMeasure`. -/
theorem unitGaussMeasure_absolutelyContinuous_unitLebesgueMeasure :
    unitGaussMeasure ≪ unitLebesgueMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hvol ↦ ?_
  rw [unitLebesgueMeasure_apply hA] at hvol
  rw [unitGaussMeasure_apply hA]
  apply gaussMeasure_absolutelyContinuous_volume_restrict_Icc
  rw [Measure.restrict_apply' measurableSet_Icc]
  exact measure_mono_null inter_subset_left hvol

/-- `unitLebesgueMeasure` is absolutely continuous with respect to `unitGaussMeasure`. -/
theorem unitLebesgueMeasure_absolutelyContinuous_unitGaussMeasure :
    unitLebesgueMeasure ≪ unitGaussMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hg ↦ ?_
  rw [unitGaussMeasure_apply hA] at hg
  rw [unitLebesgueMeasure_apply hA]
  have hsub : Subtype.val '' A ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, _, rfl⟩
    exact Ico_subset_Icc_self x.2.1
  have hres := volume_restrict_Icc_absolutelyContinuous_gaussMeasure hg
  rwa [Measure.restrict_apply' measurableSet_Icc, inter_eq_left.mpr hsub] at hres

/-- `unitGaussMeasure` and `unitLebesgueMeasure` have identical almost-everywhere filters. -/
theorem ae_unitGaussMeasure_eq_ae_unitLebesgueMeasure :
    ae unitGaussMeasure = ae unitLebesgueMeasure :=
  le_antisymm unitGaussMeasure_absolutelyContinuous_unitLebesgueMeasure.ae_le
    unitLebesgueMeasure_absolutelyContinuous_unitGaussMeasure.ae_le

end DomainAndMeasures

/-! ### 2. Partial Quotients and Continued-Fraction Expansion Uniqueness -/

section PartialQuotients

/-- The first continued-fraction partial quotient `a₁(x)` on `UnitIrrational`. -/
noncomputable def unitFirstDigit (x : UnitIrrational) : ℕ :=
  cfDigit x.1 1

/-- Definitional unfolding of `Papers.arxiv_2602_11462.unitFirstDigit`. -/
theorem unitFirstDigit_def (x : UnitIrrational) :
    unitFirstDigit x = cfDigit x.1 1 := by rfl

/-- Every `x : UnitIrrational` has `1 ≤ unitFirstDigit x`. -/
theorem one_le_unitFirstDigit (x : UnitIrrational) : 1 ≤ unitFirstDigit x := by
  rw [unitFirstDigit_def]
  exact (irrational_iff_forall_one_le_cfDigit x.2.1).mp x.2.2 1 le_rfl

/-- Integer floor representation `(unitFirstDigit x : ℤ) = ⌊1 / x⌋`. -/
theorem unitFirstDigit_cast_int (x : UnitIrrational) :
    (unitFirstDigit x : ℤ) = ⌊1 / (x : ℝ)⌋ := by
  rw [unitFirstDigit_def, cfDigit_succ_cast_int x.2.1 0, Function.iterate_zero_apply,
    gaussDigit_eq_floor_inv, one_div]

/-- Measurability of `unitFirstDigit : UnitIrrational → ℕ`. -/
theorem measurable_unitFirstDigit : Measurable unitFirstDigit := by
  have heq : unitFirstDigit = fun x : UnitIrrational ↦ cfDigit x.1 1 :=
    funext unitFirstDigit_def
  rw [heq]
  exact (measurable_cfDigit 1).comp measurable_subtype_coe

/-- The `n`-th partial quotient `aₙ(x) = a₁(Tⁿ⁻¹(x))` on `UnitIrrational`. -/
noncomputable def cfPartQuot (x : UnitIrrational) (n : ℕ) : ℕ :=
  unitFirstDigit (unitGaussMap^[n - 1] x)

/-- Definitional unfolding of `Papers.arxiv_2602_11462.cfPartQuot`. -/
theorem cfPartQuot_def (x : UnitIrrational) (n : ℕ) :
    cfPartQuot x n = unitFirstDigit (unitGaussMap^[n - 1] x) := by rfl

/-- For `1 ≤ n`, `cfPartQuot x n` agrees with `cfDigit x.1 n`. -/
theorem cfPartQuot_eq_cfDigit (x : UnitIrrational) {n : ℕ} (hn : 1 ≤ n) :
    cfPartQuot x n = cfDigit x.1 n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cfPartQuot_def, Nat.add_sub_cancel, unitFirstDigit_def, coe_iterate_unitGaussMap,
    cfDigit_succ, cfDigit_succ, Function.iterate_zero_apply]

/-- Every partial quotient `cfPartQuot x n` on `UnitIrrational` is at least `1`. -/
theorem one_le_cfPartQuot (x : UnitIrrational) (n : ℕ) : 1 ≤ cfPartQuot x n :=
  one_le_unitFirstDigit (unitGaussMap^[n - 1] x)

/-- For `1 ≤ n`, `(cfPartQuot x n : ℤ) = ⌊1 / Tⁿ⁻¹(x)⌋`. -/
theorem cfPartQuot_cast_int (x : UnitIrrational) {n : ℕ} (hn : 1 ≤ n) :
    (cfPartQuot x n : ℤ) = ⌊1 / ((unitGaussMap^[n - 1] x : UnitIrrational) : ℝ)⌋ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cfPartQuot_def, Nat.add_sub_cancel, unitFirstDigit_cast_int]

/-- Measurability of `x ↦ cfPartQuot x n` on `UnitIrrational`. -/
theorem measurable_cfPartQuot (n : ℕ) : Measurable (fun x : UnitIrrational ↦ cfPartQuot x n) := by
  have heq : (fun x : UnitIrrational ↦ cfPartQuot x n) =
      unitFirstDigit ∘ (unitGaussMap^[n - 1]) :=
    funext fun x ↦ cfPartQuot_def x n
  rw [heq]
  exact measurable_unitFirstDigit.comp (measurable_unitGaussMap.iterate (n - 1))

/-- Existence and uniqueness of the positive continued-fraction expansion `[0; a₁, a₂, …]` for
every `x ∈ [0, 1) \ ℚ`. -/
theorem existsUnique_pos_cfExpansion (x : UnitIrrational) :
    ∃! a : ℕ → ℕ, a 0 = 0 ∧ (∀ n ≥ 1, 1 ≤ a n) ∧ infEvalInt 0 a = x.1 := by
  refine ⟨cfDigit x.1, ⟨cfDigit_zero x.1, ?_, ?_⟩, ?_⟩
  · exact (irrational_iff_forall_one_le_cfDigit x.2.1).mp x.2.2
  · exact (eq_infEvalInt_of_one_le_cfDigit x.2.1
      ((irrational_iff_forall_one_le_cfDigit x.2.1).mp x.2.2)).symm
  · rintro a ⟨ha0, ha_pos, ha_eval⟩
    ext n
    rcases n with _ | k
    · rw [ha0, cfDigit_zero]
    · have hdig := cfDigit_infEvalInt_zero ha_pos (n := k + 1) (by omega)
      rw [ha_eval] at hdig
      exact hdig.symm

end PartialQuotients

/-! ### 3. Rank-`k` Cylinders, Diameter Formula, and Metallic Ratios -/

section CylindersAndMetallic

/-- The rank-`k` cylinder event `Δ(d₁, …, dₖ) = ⋂_{r=1}^k {x ∈ [0, 1) \ ℚ : a_r(x) = d_r}` on
`UnitIrrational`. -/
def cfWordCylinder (k : ℕ) (d : ℕ → ℕ) : Set UnitIrrational :=
  ⋂ r ∈ Finset.Icc 1 k, {x : UnitIrrational | cfPartQuot x r = d r}

/-- Definitional unfolding of `Papers.arxiv_2602_11462.cfWordCylinder`. -/
theorem cfWordCylinder_def (k : ℕ) (d : ℕ → ℕ) :
    cfWordCylinder k d =
      ⋂ r ∈ Finset.Icc 1 k, {x : UnitIrrational | cfPartQuot x r = d r} := by rfl

@[simp, grind =]
theorem mem_cfWordCylinder_iff {k : ℕ} {d : ℕ → ℕ} {x : UnitIrrational} :
    x ∈ cfWordCylinder k d ↔ ∀ r, 1 ≤ r → r ≤ k → cfPartQuot x r = d r := by
  simp only [cfWordCylinder, mem_iInter, Finset.mem_Icc, mem_ofPred_eq, and_imp]

/-- The constant-word cylinder event `Δ_k(m) = ⋂_{r=1}^k {x ∈ [0, 1) \ ℚ : a_r(x) = m}` on
`UnitIrrational`. -/
def cfConstCylinder (k m : ℕ) : Set UnitIrrational :=
  cfWordCylinder k (fun _ ↦ m)

/-- Definitional unfolding of `Papers.arxiv_2602_11462.cfConstCylinder`. -/
theorem cfConstCylinder_def (k m : ℕ) :
    cfConstCylinder k m = cfWordCylinder k (fun _ ↦ m) := by rfl

@[simp, grind =]
theorem mem_cfConstCylinder_iff {k m : ℕ} {x : UnitIrrational} :
    x ∈ cfConstCylinder k m ↔ ∀ r, 1 ≤ r → r ≤ k → cfPartQuot x r = m := by
  rw [cfConstCylinder_def, mem_cfWordCylinder_iff]

/-- Every rank-`k` cylinder `cfWordCylinder k d` is measurable in `UnitIrrational`. -/
theorem measurableSet_cfWordCylinder (k : ℕ) (d : ℕ → ℕ) :
    MeasurableSet (cfWordCylinder k d) := by
  rw [cfWordCylinder_def]
  exact Finset.measurableSet_biInter _ fun r _ ↦
    (measurableSet_singleton (d r)).preimage (measurable_cfPartQuot r)

/-- Every constant-word cylinder `cfConstCylinder k m` is measurable in `UnitIrrational`. -/
theorem measurableSet_cfConstCylinder (k m : ℕ) :
    MeasurableSet (cfConstCylinder k m) :=
  measurableSet_cfWordCylinder k (fun _ ↦ m)

/-- At digit `0`, `cfConstCylinder k 0` is empty whenever `1 ≤ k`, since all partial quotients on
`UnitIrrational` are positive. -/
theorem cfConstCylinder_zero_eq_empty {k : ℕ} (hk : 1 ≤ k) :
    cfConstCylinder k 0 = ∅ := by
  ext x
  simp only [mem_cfConstCylinder_iff, mem_empty_iff_false, iff_false]
  intro h
  have h1 := one_le_cfPartQuot x 1
  rw [h 1 le_rfl hk] at h1
  omega

/-- For positive word digits `1 ≤ d r` (`1 ≤ r ≤ k`), the ambient image of `cfWordCylinder k d`
equals `{x ∈ [0, 1) | Irrational x} ∩ cylinder d k`. -/
theorem image_coe_cfWordCylinder_eq_inter_cylinder {k : ℕ} {d : ℕ → ℕ}
    (hd : ∀ r, 1 ≤ r → r ≤ k → 1 ≤ d r) :
    Subtype.val '' cfWordCylinder k d =
      {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} ∩ cylinder d k := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.2, (mem_cylinder_iff_of_irrational x.2.1 x.2.2 hd).mpr fun r hr1 hrk ↦ ?_⟩
    rw [← cfPartQuot_eq_cfDigit x hr1]
    exact mem_cfWordCylinder_iff.mp hx r hr1 hrk
  · rintro ⟨hy, hcyl⟩
    refine ⟨⟨y, hy⟩, mem_cfWordCylinder_iff.mpr fun r hr1 hrk ↦ ?_, rfl⟩
    rw [cfPartQuot_eq_cfDigit ⟨y, hy⟩ hr1]
    exact (mem_cylinder_iff_of_irrational hy.1 hy.2 hd).mp hcyl r hr1 hrk

/-- For positive word digits `1 ≤ d r` (`1 ≤ r ≤ k`), the ambient image of `cfWordCylinder k d`
equals `{x ∈ [0, 1) | Irrational x} ∩ openCylinder d k`. -/
theorem image_coe_cfWordCylinder_eq_inter_openCylinder {k : ℕ} {d : ℕ → ℕ}
    (hd : ∀ r, 1 ≤ r → r ≤ k → 1 ≤ d r) :
    Subtype.val '' cfWordCylinder k d =
      {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} ∩ openCylinder d k := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.2, (mem_openCylinder_iff_of_irrational x.2.1 x.2.2 hd).mpr fun r hr1 hrk ↦ ?_⟩
    rw [← cfPartQuot_eq_cfDigit x hr1]
    exact mem_cfWordCylinder_iff.mp hx r hr1 hrk
  · rintro ⟨hy, hcyl⟩
    refine ⟨⟨y, hy⟩, mem_cfWordCylinder_iff.mpr fun r hr1 hrk ↦ ?_, rfl⟩
    rw [cfPartQuot_eq_cfDigit ⟨y, hy⟩ hr1]
    exact (mem_openCylinder_iff_of_irrational hy.1 hy.2 hd).mp hcyl r hr1 hrk

/-- For positive word digits `1 ≤ d r` (`1 ≤ r ≤ k`), `unitGaussMeasure (cfWordCylinder k d)`
coincides with `gaussMeasure (cylinder d k)`. -/
theorem unitGaussMeasure_cfWordCylinder {k : ℕ} {d : ℕ → ℕ}
    (hd : ∀ r, 1 ≤ r → r ≤ k → 1 ≤ d r) :
    unitGaussMeasure (cfWordCylinder k d) = gaussMeasure (cylinder d k) := by
  rw [unitGaussMeasure_apply (measurableSet_cfWordCylinder k d),
    image_coe_cfWordCylinder_eq_inter_cylinder hd, inter_comm]
  exact gaussMeasure_inter_unitIrrational (cylinder d k)

/-- For positive word digits `1 ≤ d r` (`1 ≤ r ≤ k`), the Lebesgue measure of
`Subtype.val '' cfWordCylinder k d` equals `volume (cylinder d k)`. -/
theorem volume_image_cfWordCylinder {k : ℕ} {d : ℕ → ℕ}
    (hd : ∀ r, 1 ≤ r → r ≤ k → 1 ≤ d r) :
    volume (Subtype.val '' cfWordCylinder k d) = volume (cylinder d k) := by
  rw [image_coe_cfWordCylinder_eq_inter_openCylinder hd]
  have hsub : {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} ∩ openCylinder d k ⊆
      openCylinder d k := inter_subset_right
  have hdiff : openCylinder d k \
      ({x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} ∩ openCylinder d k) ⊆
      Ico (0 : ℝ) 1 \ {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} := by
    intro y ⟨hy_open, hnot⟩
    have hy01 : y ∈ Ico (0 : ℝ) 1 :=
      Ioo_subset_Ico_self (openCylinder_subset_Ioo_zero_one hd hy_open)
    exact ⟨hy01, fun hy_irr ↦ hnot ⟨hy_irr, hy_open⟩⟩
  have hvol_open : volume ({x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} ∩ openCylinder d k) =
      volume (openCylinder d k) := by
    refine le_antisymm (measure_mono hsub) ?_
    calc volume (openCylinder d k)
        = volume (({x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} ∩ openCylinder d k) ∪
            (openCylinder d k \
              ({x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} ∩ openCylinder d k))) := by
          rw [Set.union_sdiff_self, union_eq_self_of_subset_left hsub]
      _ ≤ volume ({x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} ∩ openCylinder d k) +
            volume (openCylinder d k \
              ({x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} ∩ openCylinder d k)) :=
          measure_union_le _ _
      _ = volume ({x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} ∩ openCylinder d k) := by
          rw [measure_mono_null hdiff volume_Ico_diff_unitIrrational, add_zero]
  rw [hvol_open, volume_openCylinder hd, volume_cylinder hd]

/-- Convergent diameter formula for a rank-`k` cylinder on `UnitIrrational`: for positive word
digits `1 ≤ d r` (`1 ≤ r ≤ k`),
`Metric.diam (cfWordCylinder k d) = 1 / (q_k * (q_k + q_{k-1}))`. -/
theorem diam_cfWordCylinder {k : ℕ} {d : ℕ → ℕ}
    (hd : ∀ r, 1 ≤ r → r ≤ k → 1 ≤ d r) :
    Metric.diam (cfWordCylinder k d) =
      1 / ((cfDenSeq d k : ℝ) * ((cfDenSeq d k : ℝ) + (cfDenPrev d k : ℝ))) := by
  have hiso : Isometry (Subtype.val : UnitIrrational → ℝ) := fun _ _ ↦ rfl
  rw [← hiso.diam_image, image_coe_cfWordCylinder_eq_inter_openCylinder hd]
  have hsub : {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} ∩ openCylinder d k ⊆
      closedCylinder d k :=
    inter_subset_right.trans (openCylinder_subset_closedCylinder d k)
  have hcl : closedCylinder d k ⊆
      closure ({x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} ∩ openCylinder d k) := by
    rw [← closure_openCylinder hd]
    have hover : openCylinder d k ⊆
        closure (openCylinder d k ∩ {x : ℝ | Irrational x}) := by
      intro y hy
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_openCylinder d k) y hy
      let r := min ε δ
      have hr : 0 < r := lt_min hε hδ
      obtain ⟨z, hz, hyz, hzr⟩ := exists_irrational_btwn (show y < y + r / 2 by linarith)
      have hz_ball : dist z y < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith [min_le_right ε δ]
      have hz_eps : dist y z < ε := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
        linarith [min_le_left ε δ]
      exact ⟨z, ⟨hball hz_ball, hz⟩, hz_eps⟩
    have heq_inter : openCylinder d k ∩ {x : ℝ | Irrational x} =
        {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} ∩ openCylinder d k := by
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨hyo, hyi⟩ ↦
        ⟨⟨Ioo_subset_Ico_self (openCylinder_subset_Ioo_zero_one hd hyo), hyi⟩, hyo⟩,
        fun ⟨⟨_, hyi⟩, hyo⟩ ↦ ⟨hyo, hyi⟩⟩
    rw [← heq_inter]
    exact closure_minimal hover isClosed_closure
  have hcl_eq : closure ({x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ Irrational x} ∩ openCylinder d k) =
      closedCylinder d k :=
    Subset.antisymm (closure_minimal hsub (isClosed_closedCylinder d k)) hcl
  rw [← Metric.diam_closure, hcl_eq, diam_closedCylinder hd]

/-- The `m`-th metallic ratio `τ(m) = (m + √(m² + 4)) / 2`. -/
noncomputable def cfMetallicRatio (m : ℕ) : ℝ :=
  ((m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 4)) / 2

/-- Definitional unfolding of `Papers.arxiv_2602_11462.cfMetallicRatio`. -/
theorem cfMetallicRatio_def (m : ℕ) :
    cfMetallicRatio m = ((m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 4)) / 2 := by rfl

@[simp, grind =]
theorem cfMetallicRatio_one : cfMetallicRatio 1 = Real.goldenRatio := by
  rw [cfMetallicRatio_def, Real.goldenRatio]
  norm_num

/-- Strict positivity `0 < cfMetallicRatio m` for every `m : ℕ`. -/
theorem cfMetallicRatio_pos (m : ℕ) : 0 < cfMetallicRatio m := by
  rw [cfMetallicRatio_def]
  have hsq : 0 < Real.sqrt ((m : ℝ) ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- For `1 ≤ m`, `Real.goldenRatio ≤ cfMetallicRatio m`. -/
theorem goldenRatio_le_cfMetallicRatio {m : ℕ} (hm : 1 ≤ m) :
    Real.goldenRatio ≤ cfMetallicRatio m := by
  rw [← cfMetallicRatio_one, cfMetallicRatio_def, cfMetallicRatio_def, Nat.cast_one]
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hsq : Real.sqrt ((1 : ℝ) ^ 2 + 4) ≤ Real.sqrt ((m : ℝ) ^ 2 + 4) :=
    Real.sqrt_le_sqrt (by nlinarith)
  exact div_le_div_of_nonneg_right (add_le_add hm1 hsq) (by norm_num)

/-- For `1 ≤ m`, `1 < cfMetallicRatio m`. -/
theorem one_lt_cfMetallicRatio {m : ℕ} (hm : 1 ≤ m) : 1 < cfMetallicRatio m :=
  Real.one_lt_goldenRatio.trans_le (goldenRatio_le_cfMetallicRatio hm)

/-- Quadratic identity `cfMetallicRatio m ^ 2 = m * cfMetallicRatio m + 1`. -/
theorem cfMetallicRatio_sq (m : ℕ) :
    cfMetallicRatio m ^ 2 = (m : ℝ) * cfMetallicRatio m + 1 := by
  rw [cfMetallicRatio_def]
  have hnn : 0 ≤ (m : ℝ) ^ 2 + 4 := by positivity
  have hsq : Real.sqrt ((m : ℝ) ^ 2 + 4) ^ 2 = (m : ℝ) ^ 2 + 4 := Real.sq_sqrt hnn
  nlinarith

end CylindersAndMetallic

/-! ### 4. Quantitative Mixing and Constant-Word Cylinder Estimates -/

section MixingAndCylinderBounds

/-- Finite-horizon partial-quotient `σ`-algebra `σ(a₁, …, a_r)` on `UnitIrrational`. -/
@[instance_reducible]
noncomputable def cfHeadSigma (r : ℕ) : MeasurableSpace UnitIrrational :=
  ⨆ j ∈ Finset.Icc 1 r, MeasurableSpace.comap (fun x ↦ cfPartQuot x j) inferInstance

/-- Definitional unfolding of `Papers.arxiv_2602_11462.cfHeadSigma`. -/
theorem cfHeadSigma_def (r : ℕ) :
    cfHeadSigma r =
      ⨆ j ∈ Finset.Icc 1 r, MeasurableSpace.comap (fun x ↦ cfPartQuot x j) inferInstance := by
  rfl

/-- Tail partial-quotient `σ`-algebra `σ(a_m, a_{m+1}, …)` on `UnitIrrational`. -/
@[instance_reducible]
noncomputable def cfTailSigma (m : ℕ) : MeasurableSpace UnitIrrational :=
  ⨆ j : ℕ, MeasurableSpace.comap (fun x ↦ cfPartQuot x (m + j)) inferInstance

/-- Definitional unfolding of `Papers.arxiv_2602_11462.cfTailSigma`. -/
theorem cfTailSigma_def (m : ℕ) :
    cfTailSigma m =
      ⨆ j : ℕ, MeasurableSpace.comap (fun x ↦ cfPartQuot x (m + j)) inferInstance := by rfl

private lemma cfHeadSigma_le_comap_digitSigmaAlgebra (r : ℕ) :
    cfHeadSigma r ≤ MeasurableSpace.comap Subtype.val (digitSigmaAlgebra r) := by
  rw [cfHeadSigma_def, iSup₂_le_iff]
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hfun : (fun x : UnitIrrational ↦ cfPartQuot x j) =
      (fun y : ℝ ↦ cfDigit y j) ∘ Subtype.val :=
    funext fun x ↦ cfPartQuot_eq_cfDigit x hj.1
  rw [hfun, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_cfDigit_digitSigmaAlgebra hj.1 hj.2).comap_le

private lemma cfTailSigma_le_comap_tailSigmaAlgebra {m : ℕ} (hm : 1 ≤ m) :
    cfTailSigma m ≤ MeasurableSpace.comap Subtype.val (tailSigmaAlgebra m) := by
  rw [cfTailSigma_def, iSup_le_iff]
  intro j
  have hfun : (fun x : UnitIrrational ↦ cfPartQuot x (m + j)) =
      (fun y : ℝ ↦ cfDigit y (m + j)) ∘ Subtype.val :=
    funext fun x ↦ cfPartQuot_eq_cfDigit x (by omega)
  rw [hfun, ← MeasurableSpace.comap_comp]
  have h_meas : Measurable[tailSigmaAlgebra m] (fun y : ℝ ↦ cfDigit y (m + j)) := by
    rw [tailSigmaAlgebra_def]
    exact Measurable.mono (measurable_iff_comap_le.mpr (le_iSup
      (fun k : ℕ ↦ MeasurableSpace.comap (fun x : ℝ ↦ cfDigit x (m + k)) inferInstance) j))
      le_rfl le_rfl
  exact MeasurableSpace.comap_mono h_meas.comap_le

/-- Explicit quantitative exponential `ψ`-mixing of `unitGaussMeasure` across a gap `g ≥ 1` with
constants `C₀ = 12` and `θ = 23 / 24`: for all `r ≥ 1`, `g ≥ 1`, `A ∈ cfHeadSigma r`, and
`B ∈ cfTailSigma (r + g + 1)`,
`|unitGaussMeasure.real (A ∩ B) - unitGaussMeasure.real A * unitGaussMeasure.real B| ≤
  12 * (23 / 24) ^ g * unitGaussMeasure.real A * unitGaussMeasure.real B`. -/
theorem abs_unitGaussMeasure_real_cfHeadSigma_inter_cfTailSigma_sub_le
    {r g : ℕ} (hr : 1 ≤ r) (hg : 1 ≤ g) {A B : Set UnitIrrational}
    (hA : MeasurableSet[cfHeadSigma r] A)
    (hB : MeasurableSet[cfTailSigma (r + g + 1)] B) :
    |unitGaussMeasure.real (A ∩ B) - unitGaussMeasure.real A * unitGaussMeasure.real B| ≤
      12 * (23 / 24 : ℝ) ^ g * unitGaussMeasure.real A * unitGaussMeasure.real B := by
  have hA_comap : MeasurableSet[MeasurableSpace.comap Subtype.val (digitSigmaAlgebra r)] A :=
    cfHeadSigma_le_comap_digitSigmaAlgebra r A hA
  obtain ⟨A', hA', rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA_comap
  have hrg1 : 1 ≤ r + g + 1 :=
    Nat.le_add_right_of_le (Nat.le_trans (by decide : 1 ≤ 2) (Nat.add_le_add hr hg))
  have hB_comap : MeasurableSet[MeasurableSpace.comap Subtype.val
      (tailSigmaAlgebra (r + g + 1))] B :=
    cfTailSigma_le_comap_tailSigmaAlgebra hrg1 B hB
  obtain ⟨B₀, hB₀, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB_comap
  have hB₀_iter : MeasurableSet[MeasurableSpace.comap (gaussMap^[r + g]) inferInstance] B₀ := by
    have hle := tailSigmaAlgebra_le_comap_iterate_gaussMap (r + g + 1)
    rw [Nat.add_sub_cancel] at hle
    exact hle B₀ hB₀
  obtain ⟨B', hB', rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB₀_iter
  have hA'_borel : MeasurableSet A' := digitSigmaAlgebra_le r A' hA'
  have hB₀_borel : MeasurableSet (gaussMap^[r + g] ⁻¹' B') :=
    hB'.preimage (measurable_gaussMap.iterate (r + g))
  have h_muA : unitGaussMeasure.real (Subtype.val ⁻¹' A') = gaussMeasure.real A' := by
    rw [measureReal_def, measureReal_def, unitGaussMeasure_preimage hA'_borel]
  have h_muB : unitGaussMeasure.real (Subtype.val ⁻¹' (gaussMap^[r + g] ⁻¹' B')) =
      gaussMeasure.real B' := by
    rw [measureReal_def, measureReal_def, unitGaussMeasure_preimage hB₀_borel,
      (measurePreserving_gaussMap.iterate (r + g)).measure_preimage hB'.nullMeasurableSet]
  have h_muAB : unitGaussMeasure.real
      ((Subtype.val ⁻¹' A') ∩ (Subtype.val ⁻¹' (gaussMap^[r + g] ⁻¹' B'))) =
      gaussMeasure.real (A' ∩ gaussMap^[r + g] ⁻¹' B') := by
    rw [← preimage_inter, measureReal_def, measureReal_def,
      unitGaussMeasure_preimage (hA'_borel.inter hB₀_borel)]
  rw [h_muAB, h_muA, h_muB]
  exact abs_gaussMeasure_real_digitSigmaAlgebra_inter_preimage_sub_le r g hA' hB'

/-- Quantitative exponential `ψ`-mixing for partial quotients on `UnitIrrational` under
`unitGaussMeasure`: there exist `C₀ > 0` and `θ ∈ (0, 1)` such that for all `r, g ≥ 1` and events
`A ∈ cfHeadSigma r` and `B ∈ cfTailSigma (r + g + 1)`,
`|unitGaussMeasure.real (A ∩ B) - unitGaussMeasure.real A * unitGaussMeasure.real B| ≤
  C₀ * θ ^ g * unitGaussMeasure.real A * unitGaussMeasure.real B`. -/
theorem exists_unitGaussMeasure_psiMixing :
    ∃ C₀ > (0 : ℝ), ∃ θ ∈ Ioo (0 : ℝ) 1,
      ∀ r ≥ 1, ∀ g ≥ 1, ∀ A B : Set UnitIrrational,
        MeasurableSet[cfHeadSigma r] A → MeasurableSet[cfTailSigma (r + g + 1)] B →
          |unitGaussMeasure.real (A ∩ B) - unitGaussMeasure.real A * unitGaussMeasure.real B| ≤
            C₀ * θ ^ g * unitGaussMeasure.real A * unitGaussMeasure.real B := by
  refine ⟨12, by norm_num, 23 / 24, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro r hr g hg A B hA hB
  exact abs_unitGaussMeasure_real_cfHeadSigma_inter_cfTailSigma_sub_le hr hg hA hB

private lemma cfDenSeq_const_binet (m k : ℕ) :
    (cfDenSeq (fun _ ↦ m) k : ℝ) =
      (cfMetallicRatio m ^ (k + 1) - (-cfMetallicRatio m) ^ (-(k + 1 : ℤ))) /
        Real.sqrt ((m : ℝ) ^ 2 + 4) := by
  set τ := cfMetallicRatio m
  set s := Real.sqrt ((m : ℝ) ^ 2 + 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hτ_pos : 0 < τ := cfMetallicRatio_pos m
  have hτ_ne : τ ≠ 0 := hτ_pos.ne'
  have hτ_sq : τ ^ 2 = (m : ℝ) * τ + 1 := cfMetallicRatio_sq m
  have hs_sq : s ^ 2 = (m : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hτ_add_inv : τ + τ⁻¹ = s := by
    have hmul : τ * (τ + τ⁻¹) = τ * s := by
      have h1 : τ * (τ + τ⁻¹) = τ ^ 2 + 1 := by
        rw [mul_add, ← sq, mul_inv_cancel₀ hτ_ne]
      rw [h1, hτ_sq]
      dsimp only [τ, s]
      rw [cfMetallicRatio_def]
      nlinarith [hs_sq]
    exact mul_left_cancel₀ hτ_ne hmul
  let u : ℝ := -τ⁻¹
  have hu_pow : ∀ n : ℕ, (-τ) ^ (-(n : ℤ)) = u ^ n := fun n ↦ by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    congr 1
    dsimp only [u]
    field_simp [hτ_ne]
  have hu_sq : u ^ 2 = (m : ℝ) * u + 1 := by
    have hmul : τ ^ 2 * u ^ 2 = τ ^ 2 * ((m : ℝ) * u + 1) := by
      dsimp only [u]
      have h1 : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ_ne
      calc τ ^ 2 * (-τ⁻¹) ^ 2 = (τ * τ⁻¹) ^ 2 := by ring
        _ = 1 := by rw [h1, one_pow]
        _ = τ ^ 2 - (m : ℝ) * τ := by linarith [hτ_sq]
        _ = τ ^ 2 - (m : ℝ) * τ * (τ * τ⁻¹) := by rw [h1, mul_one]
        _ = τ ^ 2 * ((m : ℝ) * (-τ⁻¹) + 1) := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hτ_ne) hmul
  suffices h : ∀ n : ℕ, (cfDenSeq (fun _ ↦ m) n : ℝ) = (τ ^ (n + 1) - u ^ (n + 1)) / s by
    have hn := h k
    have hz : (-(k + 1 : ℤ)) = -(((k + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [hn, hz, hu_pow (k + 1)]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | j
    · simp only [cfDenSeq_zero, Nat.cast_one, zero_add, pow_one, u]
      rw [sub_neg_eq_add, hτ_add_inv, div_self hs_pos.ne']
    · rw [cfDenSeq_one]
      have h2 : τ ^ 2 - u ^ 2 = (m : ℝ) * s := by
        rw [hτ_sq, hu_sq]
        have hdiff : τ - u = s := by
          dsimp only [u]
          linarith [hτ_add_inv]
        linear_combination (m : ℝ) * hdiff
      rw [h2, mul_div_cancel_right₀ _ hs_pos.ne']
    · rw [cfDenSeq_add_two, Nat.cast_add, Nat.cast_mul, ih (j + 1) (by omega), ih j (by omega)]
      have hrec_τ : (m : ℝ) * τ ^ (j + 2) + τ ^ (j + 1) = τ ^ (j + 3) := by
        calc (m : ℝ) * τ ^ (j + 2) + τ ^ (j + 1)
            = τ ^ (j + 1) * ((m : ℝ) * τ + 1) := by ring
          _ = τ ^ (j + 1) * τ ^ 2 := by rw [← hτ_sq]
          _ = τ ^ (j + 3) := by ring
      have hrec_u : (m : ℝ) * u ^ (j + 2) + u ^ (j + 1) = u ^ (j + 3) := by
        calc (m : ℝ) * u ^ (j + 2) + u ^ (j + 1)
            = u ^ (j + 1) * ((m : ℝ) * u + 1) := by ring
          _ = u ^ (j + 1) * u ^ 2 := by rw [← hu_sq]
          _ = u ^ (j + 3) := by ring
      have hden_eq : (τ ^ (j + 2) - u ^ (j + 2)) / s * (m : ℝ) +
          (τ ^ (j + 1) - u ^ (j + 1)) / s =
          (((m : ℝ) * τ ^ (j + 2) + τ ^ (j + 1)) - ((m : ℝ) * u ^ (j + 2) + u ^ (j + 1))) / s := by
        ring
      rw [mul_comm (m : ℝ), hden_eq, hrec_τ, hrec_u]

private lemma cfDenSeq_const_bounds {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ((m : ℝ) / Real.sqrt ((m : ℝ) ^ 2 + 4)) * cfMetallicRatio m ^ k ≤
        (cfDenSeq (fun _ ↦ m) k : ℝ) ∧
      (cfDenSeq (fun _ ↦ m) k : ℝ) ≤ cfMetallicRatio m ^ k := by
  set τ := cfMetallicRatio m
  set s := Real.sqrt ((m : ℝ) ^ 2 + 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hτ1 : 1 < τ := one_lt_cfMetallicRatio hm
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs_sq : s ^ 2 = (m : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hτ_sub_inv : τ - τ⁻¹ = (m : ℝ) := by
    have hmul : τ * (τ - τ⁻¹) = τ * (m : ℝ) := by
      rw [mul_sub, ← sq, mul_inv_cancel₀ hτ_pos.ne', cfMetallicRatio_sq m]
      ring
    exact mul_left_cancel₀ hτ_pos.ne' hmul
  have hτ_add_inv : τ + τ⁻¹ = s := by
    have hmul : τ * (τ + τ⁻¹) = τ * s := by
      rw [mul_add, ← sq, mul_inv_cancel₀ hτ_pos.ne', cfMetallicRatio_sq m]
      dsimp only [τ, s]
      rw [cfMetallicRatio_def]
      nlinarith [hs_sq]
    exact mul_left_cancel₀ hτ_pos.ne' hmul
  have habs_conj : |(-τ) ^ (-(k + 1 : ℤ))| = (τ⁻¹) ^ (k + 1) := by
    have hz : (-(k + 1 : ℤ)) = -(((k + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [hz, zpow_neg, zpow_natCast, abs_inv, abs_pow, abs_neg, abs_of_pos hτ_pos, inv_pow]
  have hpow_le : (τ⁻¹) ^ k ≤ τ ^ k := by
    exact pow_le_pow_left₀ (inv_nonneg.mpr hτ_pos.le)
      ((inv_lt_one_of_one_lt₀ hτ1).le.trans hτ1.le) k
  have hconj_le : |(-τ) ^ (-(k + 1 : ℤ))| ≤ τ⁻¹ * τ ^ k := by
    rw [habs_conj, pow_succ']
    exact mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hτ_pos.le)
  rw [cfDenSeq_const_binet m k]
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs_pos]
    have hlow : (-τ) ^ (-(k + 1 : ℤ)) ≤ τ⁻¹ * τ ^ k := (le_abs_self _).trans hconj_le
    calc (m : ℝ) * τ ^ k = (τ - τ⁻¹) * τ ^ k := by rw [hτ_sub_inv]
      _ = τ ^ (k + 1) - τ⁻¹ * τ ^ k := by ring
      _ ≤ τ ^ (k + 1) - (-τ) ^ (-(k + 1 : ℤ)) := by linarith
  · rw [div_le_iff₀ hs_pos]
    have hhigh : -((-τ) ^ (-(k + 1 : ℤ))) ≤ τ⁻¹ * τ ^ k := (neg_le_abs _).trans hconj_le
    calc τ ^ (k + 1) - (-τ) ^ (-(k + 1 : ℤ))
        ≤ τ ^ (k + 1) + τ⁻¹ * τ ^ k := by linarith
      _ = τ ^ k * (τ + τ⁻¹) := by ring
      _ = τ ^ k * s := by rw [hτ_add_inv]

private lemma diam_cfConstCylinder_bounds {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (cfMetallicRatio m / (cfMetallicRatio m + 1)) * cfMetallicRatio m ^ (-(2 * (k : ℤ))) ≤
        Metric.diam (cfConstCylinder k m) ∧
      Metric.diam (cfConstCylinder k m) ≤
        (((m : ℝ) ^ 2 + 4) * cfMetallicRatio m / ((cfMetallicRatio m + 1) * (m : ℝ) ^ 2)) *
          cfMetallicRatio m ^ (-(2 * (k : ℤ))) := by
  have hd : ∀ r, 1 ≤ r → r ≤ k → 1 ≤ (fun _ : ℕ ↦ m) r := fun _ _ _ ↦ hm
  rw [cfConstCylinder_def, diam_cfWordCylinder hd, cfDenPrev_eq_sub_one _ hk]
  set τ := cfMetallicRatio m
  set s := Real.sqrt ((m : ℝ) ^ 2 + 4)
  have hτ_pos : 0 < τ := cfMetallicRatio_pos m
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs_sq : s ^ 2 = (m : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  obtain ⟨hqk_lo, hqk_hi⟩ := cfDenSeq_const_bounds hm k
  obtain ⟨hqk1_lo, hqk1_hi⟩ := cfDenSeq_const_bounds hm (k - 1)
  have hqk_pos : (0 : ℝ) < cfDenSeq (fun _ ↦ m) k := Nat.cast_pos.mpr (cfDenSeq_pos hd)
  have hqk1_nn : (0 : ℝ) ≤ cfDenSeq (fun _ ↦ m) (k - 1) := Nat.cast_nonneg _
  have hτk_eq : τ ^ k = τ * τ ^ (k - 1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, pow_succ']
  have hzpow : τ ^ (-(2 * (k : ℤ))) = 1 / (τ ^ k) ^ 2 := by
    rw [zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_mul', one_div]
  refine ⟨?_, ?_⟩
  · have hden_hi : (cfDenSeq (fun _ ↦ m) k : ℝ) *
        ((cfDenSeq (fun _ ↦ m) k : ℝ) + (cfDenSeq (fun _ ↦ m) (k - 1) : ℝ)) ≤
        ((τ + 1) / τ) * (τ ^ k) ^ 2 := by
      have hsum_hi : (cfDenSeq (fun _ ↦ m) k : ℝ) + (cfDenSeq (fun _ ↦ m) (k - 1) : ℝ) ≤
          τ ^ k + τ ^ (k - 1) := add_le_add hqk_hi hqk1_hi
      calc (cfDenSeq (fun _ ↦ m) k : ℝ) *
              ((cfDenSeq (fun _ ↦ m) k : ℝ) + (cfDenSeq (fun _ ↦ m) (k - 1) : ℝ))
          ≤ τ ^ k * (τ ^ k + τ ^ (k - 1)) :=
            mul_le_mul hqk_hi hsum_hi (by positivity) (pow_nonneg hτ_pos.le k)
        _ = ((τ + 1) / τ) * (τ ^ k) ^ 2 := by
            rw [hτk_eq]
            field_simp [hτ_pos.ne']
    have h1 : 1 / (((τ + 1) / τ) * (τ ^ k) ^ 2) ≤
        1 / ((cfDenSeq (fun _ ↦ m) k : ℝ) *
          ((cfDenSeq (fun _ ↦ m) k : ℝ) + (cfDenSeq (fun _ ↦ m) (k - 1) : ℝ))) :=
      one_div_le_one_div_of_le (by positivity) hden_hi
    refine le_trans (le_of_eq ?_) h1
    rw [hzpow]
    field_simp [hτ_pos.ne', (by positivity : τ + 1 ≠ 0)]
  · have hc_pos : 0 < (m : ℝ) / s := div_pos hm_pos hs_pos
    have hden_lo : ((m : ℝ) / s) ^ 2 * ((τ + 1) / τ) * (τ ^ k) ^ 2 ≤
        (cfDenSeq (fun _ ↦ m) k : ℝ) *
          ((cfDenSeq (fun _ ↦ m) k : ℝ) + (cfDenSeq (fun _ ↦ m) (k - 1) : ℝ)) := by
      have hsum_lo : ((m : ℝ) / s) * (τ ^ k + τ ^ (k - 1)) ≤
          (cfDenSeq (fun _ ↦ m) k : ℝ) + (cfDenSeq (fun _ ↦ m) (k - 1) : ℝ) := by
        linarith
      have hprod : (((m : ℝ) / s) * τ ^ k) * (((m : ℝ) / s) * (τ ^ k + τ ^ (k - 1))) ≤
          (cfDenSeq (fun _ ↦ m) k : ℝ) *
            ((cfDenSeq (fun _ ↦ m) k : ℝ) + (cfDenSeq (fun _ ↦ m) (k - 1) : ℝ)) :=
        mul_le_mul hqk_lo hsum_lo (by positivity) hqk_pos.le
      refine le_trans (le_of_eq ?_) hprod
      rw [hτk_eq]
      field_simp [hτ_pos.ne', hs_pos.ne']
    have h2 : 1 / ((cfDenSeq (fun _ ↦ m) k : ℝ) *
          ((cfDenSeq (fun _ ↦ m) k : ℝ) + (cfDenSeq (fun _ ↦ m) (k - 1) : ℝ))) ≤
        1 / (((m : ℝ) / s) ^ 2 * ((τ + 1) / τ) * (τ ^ k) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hden_lo
    refine h2.trans (le_of_eq ?_)
    rw [hzpow]
    field_simp [hτ_pos.ne', hs_pos.ne', hm_pos.ne', (by positivity : τ + 1 ≠ 0)]
    rw [hs_sq]

private lemma unitGaussMeasure_real_cfWordCylinder_bounds {k : ℕ} {d : ℕ → ℕ}
    (hd : ∀ r, 1 ≤ r → r ≤ k → 1 ≤ d r) :
    (1 / (2 * Real.log 2)) * Metric.diam (cfWordCylinder k d) ≤
        unitGaussMeasure.real (cfWordCylinder k d) ∧
      unitGaussMeasure.real (cfWordCylinder k d) ≤
        (1 / Real.log 2) * Metric.diam (cfWordCylinder k d) := by
  have hmeas : MeasurableSet (cfWordCylinder k d) := measurableSet_cfWordCylinder k d
  have himg_meas : MeasurableSet (Subtype.val '' cfWordCylinder k d) :=
    measurableEmbedding_unitIrrational_coe.measurableSet_image.mpr hmeas
  have hsub : Subtype.val '' cfWordCylinder k d ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, _, rfl⟩
    exact Ico_subset_Icc_self x.2.1
  have hfin : volume (Subtype.val '' cfWordCylinder k d) < ⊤ :=
    (measure_mono hsub).trans_lt measure_Icc_lt_top
  have hint_inv : IntegrableOn (fun x : ℝ ↦ (1 + x)⁻¹) (Subtype.val '' cfWordCylinder k d)
      volume := by
    refine (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) ?_).integrableOn_Icc.mono_set
      hsub
    intro x hx
    dsimp
    linarith [hx.1]
  have hvol_eq : volume.real (Subtype.val '' cfWordCylinder k d) =
      Metric.diam (cfWordCylinder k d) := by
    rw [measureReal_def, volume_image_cfWordCylinder hd, toReal_volume_cylinder hd,
      diam_cfWordCylinder hd]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [unitGaussMeasure_real_eq_integral hmeas]
  refine ⟨?_, ?_⟩
  · have hlo : ∫ _ in Subtype.val '' cfWordCylinder k d, (1 / 2 : ℝ) ≤
        ∫ x in Subtype.val '' cfWordCylinder k d, (1 + x)⁻¹ := by
      refine setIntegral_mono_on (integrableOn_const hfin.ne) hint_inv himg_meas fun x hx ↦ ?_
      have hx_icc := hsub hx
      rw [one_div]
      exact inv_anti₀ (by linarith [hx_icc.1]) (by linarith [hx_icc.2])
    rw [setIntegral_const, smul_eq_mul, hvol_eq] at hlo
    calc 1 / (2 * Real.log 2) * Metric.diam (cfWordCylinder k d)
        = (Real.log 2)⁻¹ * (Metric.diam (cfWordCylinder k d) * (1 / 2)) := by ring
      _ ≤ (Real.log 2)⁻¹ * ∫ x in Subtype.val '' cfWordCylinder k d, (1 + x)⁻¹ :=
          mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hlog_pos.le)
  · have hhi : ∫ x in Subtype.val '' cfWordCylinder k d, (1 + x)⁻¹ ≤
        ∫ _ in Subtype.val '' cfWordCylinder k d, (1 : ℝ) := by
      refine setIntegral_mono_on hint_inv (integrableOn_const hfin.ne) himg_meas fun x hx ↦ ?_
      have hx_icc := hsub hx
      exact inv_le_one_of_one_le₀ (by linarith [hx_icc.1])
    rw [setIntegral_const, smul_eq_mul, mul_one, hvol_eq] at hhi
    calc (Real.log 2)⁻¹ * ∫ x in Subtype.val '' cfWordCylinder k d, (1 + x)⁻¹
        ≤ (Real.log 2)⁻¹ * Metric.diam (cfWordCylinder k d) :=
          mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hlog_pos.le)
      _ = (1 / Real.log 2) * Metric.diam (cfWordCylinder k d) := by ring

/-- Explicit two-sided exponential Gauss-measure bounds for constant-word cylinders: for all
`m ≥ 1` and `k ≥ 1`,
`1 / (2 * log 2) * (τ / (τ + 1)) * τ ^ (-2k) ≤ unitGaussMeasure.real (cfConstCylinder k m) ≤
  ((m² + 4) * τ / ((τ + 1) * m² * log 2)) * τ ^ (-2k)` where `τ = cfMetallicRatio m`. -/
theorem unitGaussMeasure_real_cfConstCylinder_explicit_bounds {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    1 / (2 * Real.log 2) * (cfMetallicRatio m / (cfMetallicRatio m + 1)) *
        cfMetallicRatio m ^ (-(2 * (k : ℤ))) ≤
      unitGaussMeasure.real (cfConstCylinder k m) ∧
    unitGaussMeasure.real (cfConstCylinder k m) ≤
      (((m : ℝ) ^ 2 + 4) * cfMetallicRatio m /
          ((cfMetallicRatio m + 1) * (m : ℝ) ^ 2 * Real.log 2)) *
        cfMetallicRatio m ^ (-(2 * (k : ℤ))) := by
  have hd : ∀ r, 1 ≤ r → r ≤ k → 1 ≤ (fun _ : ℕ ↦ m) r := fun _ _ _ ↦ hm
  obtain ⟨hdiam_lo, hdiam_hi⟩ := diam_cfConstCylinder_bounds hm hk
  obtain ⟨hmu_lo, hmu_hi⟩ := unitGaussMeasure_real_cfWordCylinder_bounds hd
  rw [← cfConstCylinder_def] at hmu_lo hmu_hi
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨?_, ?_⟩
  · calc 1 / (2 * Real.log 2) * (cfMetallicRatio m / (cfMetallicRatio m + 1)) *
            cfMetallicRatio m ^ (-(2 * (k : ℤ)))
        = 1 / (2 * Real.log 2) *
            ((cfMetallicRatio m / (cfMetallicRatio m + 1)) *
              cfMetallicRatio m ^ (-(2 * (k : ℤ)))) := by ring
      _ ≤ 1 / (2 * Real.log 2) * Metric.diam (cfConstCylinder k m) :=
          mul_le_mul_of_nonneg_left hdiam_lo (by positivity)
      _ ≤ unitGaussMeasure.real (cfConstCylinder k m) := hmu_lo
  · calc unitGaussMeasure.real (cfConstCylinder k m)
        ≤ (1 / Real.log 2) * Metric.diam (cfConstCylinder k m) := hmu_hi
      _ ≤ (1 / Real.log 2) *
            ((((m : ℝ) ^ 2 + 4) * cfMetallicRatio m / ((cfMetallicRatio m + 1) * (m : ℝ) ^ 2)) *
              cfMetallicRatio m ^ (-(2 * (k : ℤ)))) :=
          mul_le_mul_of_nonneg_left hdiam_hi (by positivity)
      _ = (((m : ℝ) ^ 2 + 4) * cfMetallicRatio m /
            ((cfMetallicRatio m + 1) * (m : ℝ) ^ 2 * Real.log 2)) *
          cfMetallicRatio m ^ (-(2 * (k : ℤ))) := by
          have hτ_pos : 0 < cfMetallicRatio m := cfMetallicRatio_pos m
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          field_simp [hlog_pos.ne', hm_pos.ne', (by positivity : cfMetallicRatio m + 1 ≠ 0)]

/-- Two-sided exponential Gauss-measure bounds for constant-word cylinders: for every `m ≥ 1`,
there exist `cMinus > 0` and `cPlus > 0` such that for all `k ≥ 1`,
`cMinus * τ ^ (-2k) ≤ unitGaussMeasure.real (cfConstCylinder k m) ≤ cPlus * τ ^ (-2k)` where
`τ = cfMetallicRatio m`. -/
theorem exists_unitGaussMeasure_cfConstCylinder_bounds {m : ℕ} (hm : 1 ≤ m) :
    ∃ cMinus > (0 : ℝ), ∃ cPlus > (0 : ℝ), ∀ (k : ℕ), k ≥ 1 →
      cMinus * cfMetallicRatio m ^ (-(2 * (k : ℤ))) ≤
          unitGaussMeasure.real (cfConstCylinder k m) ∧
        unitGaussMeasure.real (cfConstCylinder k m) ≤
          cPlus * cfMetallicRatio m ^ (-(2 * (k : ℤ))) := by
  have hτ_pos : 0 < cfMetallicRatio m := cfMetallicRatio_pos m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 / (2 * Real.log 2) * (cfMetallicRatio m / (cfMetallicRatio m + 1)), by positivity,
    ((m : ℝ) ^ 2 + 4) * cfMetallicRatio m /
      ((cfMetallicRatio m + 1) * (m : ℝ) ^ 2 * Real.log 2), by positivity, ?_⟩
  intro k hk
  exact unitGaussMeasure_real_cfConstCylinder_explicit_bounds hm hk

private lemma pairwise_disjoint_cfConstCylinder {k : ℕ} (hk : 1 ≤ k) :
    Pairwise (Disjoint on fun m : ℕ ↦ cfConstCylinder k m) := by
  intro m₁ m₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  have h1 := mem_cfConstCylinder_iff.mp hx₁ 1 le_rfl hk
  have h2 := mem_cfConstCylinder_iff.mp hx₂ 1 le_rfl hk
  exact hne (h1.symm.trans h2)

private lemma hasSum_unitGaussMeasure_real_cfConstCylinder {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun m : ℕ ↦ unitGaussMeasure.real (cfConstCylinder k m))
      (unitGaussMeasure.real (⋃ m : ℕ, cfConstCylinder k m)) := by
  have hU : unitGaussMeasure (⋃ m : ℕ, cfConstCylinder k m) =
      ∑' m : ℕ, unitGaussMeasure (cfConstCylinder k m) :=
    measure_iUnion (pairwise_disjoint_cfConstCylinder hk)
      (fun m ↦ measurableSet_cfConstCylinder k m)
  have hfin : (∑' m : ℕ, unitGaussMeasure (cfConstCylinder k m)) ≠ ⊤ :=
    hU ▸ measure_ne_top unitGaussMeasure _
  have hsum : Summable (fun m : ℕ ↦ (unitGaussMeasure (cfConstCylinder k m)).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp <| by
      simpa only [ENNReal.coe_toNNReal (measure_ne_top unitGaussMeasure _)] using hfin
  have hreal_sum : Summable (fun m : ℕ ↦ unitGaussMeasure.real (cfConstCylinder k m)) := by
    simpa only [measureReal_def, ENNReal.toReal] using NNReal.summable_coe.mpr hsum
  rw [measureReal_def, hU, ENNReal.tsum_toReal_eq fun m ↦ measure_ne_top unitGaussMeasure _]
  exact hreal_sum.hasSum

/-- Summability of constant-word cylinder Gauss measures `m ↦ μ(Δ_k(m))` for every `k ≥ 1`. -/
theorem summable_unitGaussMeasure_real_cfConstCylinder {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun m : ℕ ↦ unitGaussMeasure.real (cfConstCylinder k m)) :=
  (hasSum_unitGaussMeasure_real_cfConstCylinder hk).summable

private lemma goldenRatio_sum_const_le_one :
    (1 / Real.log 2) *
      (2 / (3 * Real.goldenRatio) + (Real.pi ^ 4 / 90 - 1) * Real.goldenRatio ^ 2) ≤ 1 := by
  set φ := Real.goldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  have hpi4 : Real.pi ^ 4 < (3.1416 : ℝ) ^ 4 := pow_lt_pow_left₀ hpi hpi_nn (by norm_num)
  have hsqrt5_gt : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt5_lt : Real.sqrt 5 < 2.2361 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have hφ_gt : (1.618 : ℝ) < φ := by
    dsimp only [φ]
    rw [Real.goldenRatio]
    linarith
  have hφ_lt : φ < 1.61805 := by
    dsimp only [φ]
    rw [Real.goldenRatio]
    linarith
  have hterm1 : 2 / (3 * φ) < 2 / (3 * 1.618) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  have hφ_sq : φ ^ 2 < 2.61805 := by
    rw [Real.goldenRatio_sq]
    linarith
  have hzeta_pos : 0 < Real.pi ^ 4 / 90 - 1 := by
    have hp_d2 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hp97 : (3.14 : ℝ) ^ 4 < Real.pi ^ 4 := pow_lt_pow_left₀ hp_d2 (by norm_num) (by norm_num)
    linarith
  have hterm2 : (Real.pi ^ 4 / 90 - 1) * φ ^ 2 <
      ((3.1416 : ℝ) ^ 4 / 90 - 1) * 2.61805 :=
    mul_lt_mul (by linarith) hφ_sq.le (sq_pos_of_pos hφ_pos) (by norm_num)
  have hnum_lt : 2 / (3 * (1.618 : ℝ)) + ((3.1416 : ℝ) ^ 4 / 90 - 1) * 2.61805 < 0.693 := by
    norm_num
  rw [div_mul_eq_mul_div, one_mul, div_le_one hlog2_pos]
  linarith

private lemma diam_cfConstCylinder_one_le {k : ℕ} (hk : 2 ≤ k) :
    Metric.diam (cfConstCylinder k 1) ≤ Real.goldenRatio ^ (-(2 * (k : ℤ) - 1)) := by
  have hd : ∀ r, 1 ≤ r → r ≤ k → 1 ≤ (fun _ : ℕ ↦ 1) r := fun _ _ _ ↦ le_rfl
  rw [cfConstCylinder_def, diam_cfWordCylinder hd, cfDenPrev_eq_sub_one _ (by omega)]
  set φ := Real.goldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hfib_eq : ∀ n : ℕ, cfDenSeq (fun _ ↦ 1) n = Nat.fib (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | j
      · simp
      · simp
      · rw [cfDenSeq_add_two, one_mul, ih (j + 1) (by omega), ih j (by omega),
          Nat.add_comm, ← Nat.fib_add_two]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hm_sub : 2 + m - 1 = m + 1 := by omega
  rw [hm_sub, hfib_eq (2 + m), hfib_eq (m + 1)]
  set n := m + 2
  have hn_eq : 2 + m + 1 = n + 1 := by dsimp [n]; omega
  rw [hn_eq]
  have hsum_fib : (Nat.fib (n + 1) : ℝ) + (Nat.fib n : ℝ) = (Nat.fib (n + 2) : ℝ) := by
    rw [← Nat.cast_add, Nat.add_comm, ← Nat.fib_add_two]
  rw [hsum_fib]
  have hprod_ge : φ ^ (2 * n - 1) ≤ (Nat.fib (n + 1) : ℝ) * (Nat.fib (n + 2) : ℝ) := by
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hψ_abs : |Real.goldenConj| = φ⁻¹ := by
      rw [abs_of_neg Real.goldenConj_neg, ← Real.inv_goldenRatio]
    have hψ_lt1 : |Real.goldenConj| < 1 := by
      rw [hψ_abs]
      exact inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
    rw [Real.coe_fib_eq (n + 1), Real.coe_fib_eq (n + 2), div_mul_div_comm, ← sq, hs5]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
    have hφψ : φ * Real.goldenConj = -1 := Real.goldenRatio_mul_goldenConj
    have hcross : φ ^ (n + 1) * Real.goldenConj ^ (n + 2) +
        Real.goldenConj ^ (n + 1) * φ ^ (n + 2) =
        (-1 : ℝ) ^ (n + 1) * (Real.goldenConj + φ) := by
      have hp : φ ^ (n + 1) * Real.goldenConj ^ (n + 1) = (-1 : ℝ) ^ (n + 1) := by
        rw [← mul_pow, hφψ]
      calc φ ^ (n + 1) * Real.goldenConj ^ (n + 2) + Real.goldenConj ^ (n + 1) * φ ^ (n + 2)
          = (φ ^ (n + 1) * Real.goldenConj ^ (n + 1)) * Real.goldenConj +
              (φ ^ (n + 1) * Real.goldenConj ^ (n + 1)) * φ := by ring
        _ = (-1 : ℝ) ^ (n + 1) * (Real.goldenConj + φ) := by rw [hp]; ring
    have hsum1 : Real.goldenConj + φ = 1 := by rw [add_comm]; exact Real.goldenRatio_add_goldenConj
    rw [hsum1, mul_one] at hcross
    have hn_exp : (n + 1) + (n + 2) = 2 * n + 3 := by omega
    have hexp : (φ ^ (n + 1) - Real.goldenConj ^ (n + 1)) *
        (φ ^ (n + 2) - Real.goldenConj ^ (n + 2)) =
        φ ^ (2 * n + 3) - (-1 : ℝ) ^ (n + 1) + Real.goldenConj ^ (2 * n + 3) := by
      calc (φ ^ (n + 1) - Real.goldenConj ^ (n + 1)) *
              (φ ^ (n + 2) - Real.goldenConj ^ (n + 2))
          = φ ^ (n + 1) * φ ^ (n + 2) -
              (φ ^ (n + 1) * Real.goldenConj ^ (n + 2) +
                Real.goldenConj ^ (n + 1) * φ ^ (n + 2)) +
              Real.goldenConj ^ (n + 1) * Real.goldenConj ^ (n + 2) := by ring
        _ = φ ^ (2 * n + 3) - (-1 : ℝ) ^ (n + 1) + Real.goldenConj ^ (2 * n + 3) := by
            rw [hcross, ← pow_add, ← pow_add, hn_exp]
    rw [hexp]
    have hφ4 : φ ^ 4 = 3 * φ + 2 := by
      have h2 := Real.goldenRatio_sq
      calc φ ^ 4 = (φ ^ 2) ^ 2 := by ring
        _ = (φ + 1) ^ 2 := by rw [h2]
        _ = φ ^ 2 + 2 * φ + 1 := by ring
        _ = 3 * φ + 2 := by linarith
    have hφ4_gt6 : 6.8 < φ ^ 4 := by
      have hsqrt5_gt : (2.236 : ℝ) < Real.sqrt 5 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      have hφ_gt : (1.618 : ℝ) < φ := by
        dsimp only [φ]
        rw [Real.goldenRatio]
        linarith
      linarith
    have hpow_split : φ ^ (2 * n + 3) = φ ^ (2 * n - 1) * φ ^ 4 := by
      have hexp_split : 2 * n + 3 = (2 * n - 1) + 4 := by omega
      rw [hexp_split, pow_add]
    have hφ3_gt4 : 4 ≤ φ ^ (2 * n - 1) := by
      have hφ_gt : (1.6 : ℝ) < φ := by
        have hsqrt5_gt : (2.23 : ℝ) < Real.sqrt 5 := by
          rw [Real.lt_sqrt (by norm_num)]
          norm_num
        dsimp only [φ]
        rw [Real.goldenRatio]
        linarith
      have h3_le : 3 ≤ 2 * n - 1 := by omega
      have hpow3 : (1.6 : ℝ) ^ 3 ≤ φ ^ 3 := pow_le_pow_left₀ (by norm_num) hφ_gt.le 3
      have hmono : φ ^ 3 ≤ φ ^ (2 * n - 1) :=
        pow_le_pow_right₀ Real.one_lt_goldenRatio.le h3_le
      linarith [show (4 : ℝ) ≤ (1.6 : ℝ) ^ 3 by norm_num]
    have hrem1 : (-1 : ℝ) ^ (n + 1) ≤ 1 := by
      have := abs_le.mp (by simp : |(-1 : ℝ) ^ (n + 1)| ≤ 1)
      exact this.2
    have hrem2 : -1 ≤ Real.goldenConj ^ (2 * n + 3) := by
      have hle1 : |Real.goldenConj ^ (2 * n + 3)| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) hψ_lt1.le
      exact (abs_le.mp hle1).1
    rw [hpow_split]
    nlinarith
  have hzpow_eq : φ ^ (-(2 * ((2 + m : ℕ) : ℤ) - 1)) = 1 / φ ^ (2 * n - 1) := by
    have hexp_eq : -(2 * ((2 + m : ℕ) : ℤ) - 1) = -(((2 * n - 1 : ℕ) : ℤ)) := by
      dsimp [n]
      omega
    rw [hexp_eq, zpow_neg, zpow_natCast, one_div]
  rw [hzpow_eq]
  exact one_div_le_one_div_of_le (pow_pos hφ_pos _) hprod_ge

private lemma unitGaussMeasure_real_cfConstCylinder_one_le {k : ℕ} (hk : 2 ≤ k) :
    unitGaussMeasure.real (cfConstCylinder k 1) ≤
      (2 / (3 * Real.log 2)) * Metric.diam (cfConstCylinder k 1) := by
  have hd1 : ∀ r, 1 ≤ r → r ≤ k → 1 ≤ (fun _ : ℕ ↦ 1) r := fun _ _ _ ↦ le_rfl
  have hmeas1 : MeasurableSet (cfConstCylinder k 1) := measurableSet_cfConstCylinder k 1
  have himg1_meas : MeasurableSet (Subtype.val '' cfConstCylinder k 1) :=
    measurableEmbedding_unitIrrational_coe.measurableSet_image.mpr hmeas1
  have hsub_half : Subtype.val '' cfConstCylinder k 1 ⊆ Icc (1 / 2 : ℝ) 1 := by
    rw [cfConstCylinder_def, image_coe_cfWordCylinder_eq_inter_cylinder hd1]
    intro y ⟨_, hy_cyl⟩
    have hy_cl2 : y ∈ closedCylinder (fun _ ↦ 1) 2 :=
      cylinder_mono_subset_closedCylinder hk hd1 hy_cyl
    have hL2 : cylinderLeft (fun _ ↦ 1) 2 = 1 / 2 := by
      rw [cylinderLeft_of_even _ even_two]
      have hp2 : cfNumSeqInt 0 (fun _ ↦ 1) 2 = 1 := by
        rw [show (2 : ℕ) = 0 + 2 from rfl, cfNumSeqInt_add_two, cfNumSeqInt_one,
          cfNumSeqInt_zero]
        norm_num
      have hq2 : cfDenSeq (fun _ ↦ 1) 2 = 2 := by
        rw [show (2 : ℕ) = 0 + 2 from rfl, cfDenSeq_add_two, cfDenSeq_one, cfDenSeq_zero]
      rw [hp2, hq2]
      norm_num
    have hsub01 : closedCylinder (fun _ ↦ 1) 2 ⊆ Icc (0 : ℝ) 1 :=
      closedCylinder_subset_Icc_zero_one fun _ _ _ ↦ le_rfl
    have hy_bounds : cylinderLeft (fun _ ↦ 1) 2 ≤ y := by
      rw [closedCylinder_def] at hy_cl2
      exact hy_cl2.1
    exact ⟨hL2 ▸ hy_bounds, (hsub01 hy_cl2).2⟩
  have hsub01 : Subtype.val '' cfConstCylinder k 1 ⊆ Icc (0 : ℝ) 1 :=
    hsub_half.trans (Icc_subset_Icc (by norm_num) le_rfl)
  have hfin1 : volume (Subtype.val '' cfConstCylinder k 1) < ⊤ :=
    (measure_mono hsub01).trans_lt measure_Icc_lt_top
  have hint1 : IntegrableOn (fun x : ℝ ↦ (1 + x)⁻¹) (Subtype.val '' cfConstCylinder k 1)
      volume := by
    refine (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) ?_).integrableOn_Icc
      |>.mono_set hsub01
    intro x hx
    dsimp
    linarith [hx.1]
  have hvol1 : volume.real (Subtype.val '' cfConstCylinder k 1) =
      Metric.diam (cfConstCylinder k 1) := by
    rw [cfConstCylinder_def, measureReal_def, volume_image_cfWordCylinder hd1,
      toReal_volume_cylinder hd1, diam_cfWordCylinder hd1]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [unitGaussMeasure_real_eq_integral hmeas1]
  have hint_le : ∫ x in Subtype.val '' cfConstCylinder k 1, (1 + x)⁻¹ ≤
      ∫ _ in Subtype.val '' cfConstCylinder k 1, (2 / 3 : ℝ) := by
    refine setIntegral_mono_on hint1 (integrableOn_const hfin1.ne) himg1_meas fun x hx ↦ ?_
    have hx_half := hsub_half hx
    have hpos : 0 < 1 + x := by linarith [hx_half.1]
    rw [inv_eq_one_div, div_le_div_iff₀ hpos (by norm_num)]
    linarith [hx_half.1]
  rw [setIntegral_const, smul_eq_mul, hvol1] at hint_le
  calc (Real.log 2)⁻¹ * ∫ x in Subtype.val '' cfConstCylinder k 1, (1 + x)⁻¹
      ≤ (Real.log 2)⁻¹ * (Metric.diam (cfConstCylinder k 1) * (2 / 3)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hlog_pos.le)
    _ = (2 / (3 * Real.log 2)) * Metric.diam (cfConstCylinder k 1) := by ring

private lemma unitGaussMeasure_real_cfConstCylinder_add_two_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    unitGaussMeasure.real (cfConstCylinder k (n + 2)) ≤
      ((4 : ℝ) ^ (-((k - 2 : ℕ) : ℤ)) / Real.log 2) * (1 / ((n + 2 : ℕ) : ℝ) ^ 4) := by
  set m := n + 2
  have hm1 : 1 ≤ m := by omega
  have hd_m : ∀ r, 1 ≤ r → r ≤ k → 1 ≤ (fun _ : ℕ ↦ m) r := fun _ _ _ ↦ hm1
  have hmu_le := (unitGaussMeasure_real_cfWordCylinder_bounds hd_m).2
  rw [← cfConstCylinder_def] at hmu_le
  have hq_ge : (m : ℝ) ^ k ≤ (cfDenSeq (fun _ ↦ m) k : ℝ) := by
    have hnat : ∀ r : ℕ, m ^ r ≤ cfDenSeq (fun _ ↦ m) r := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ihr =>
        rcases r with _ | _ | s
        · simp
        · simp
        · rw [cfDenSeq_add_two]
          have hs := ihr (s + 1) (by omega)
          calc m ^ (s + 2) = m * m ^ (s + 1) := by ring
            _ ≤ m * cfDenSeq (fun _ ↦ m) (s + 1) := Nat.mul_le_mul_left m hs
            _ ≤ m * cfDenSeq (fun _ ↦ m) (s + 1) + cfDenSeq (fun _ ↦ m) s :=
                Nat.le_add_right _ _
    exact_mod_cast hnat k
  have hdiam_le : Metric.diam (cfConstCylinder k m) ≤ 1 / (m : ℝ) ^ (2 * k) := by
    rw [cfConstCylinder_def, diam_cfWordCylinder hd_m]
    have hqk_pos : (0 : ℝ) < cfDenSeq (fun _ ↦ m) k := Nat.cast_pos.mpr (cfDenSeq_pos hd_m)
    have hprev_nn : (0 : ℝ) ≤ cfDenPrev (fun _ ↦ m) k := Nat.cast_nonneg _
    have hm_pos : (0 : ℝ) < m := by positivity
    have hsq_le : (m : ℝ) ^ (2 * k) ≤
        (cfDenSeq (fun _ ↦ m) k : ℝ) *
          ((cfDenSeq (fun _ ↦ m) k : ℝ) + (cfDenPrev (fun _ ↦ m) k : ℝ)) := by
      calc (m : ℝ) ^ (2 * k) = ((m : ℝ) ^ k) ^ 2 := by rw [pow_mul']
        _ ≤ (cfDenSeq (fun _ ↦ m) k : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hq_ge 2
        _ ≤ (cfDenSeq (fun _ ↦ m) k : ℝ) *
              ((cfDenSeq (fun _ ↦ m) k : ℝ) + (cfDenPrev (fun _ ↦ m) k : ℝ)) := by nlinarith
    exact one_div_le_one_div_of_le (pow_pos hm_pos (2 * k)) hsq_le
  have hpow_le : 1 / (m : ℝ) ^ (2 * k) ≤
      (4 : ℝ) ^ (-((k - 2 : ℕ) : ℤ)) * (1 / (m : ℝ) ^ 4) := by
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hm4 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have h4pow : (4 : ℝ) ^ (k - 2) * (m : ℝ) ^ 4 ≤ (m : ℝ) ^ (2 * k) := by
      calc (4 : ℝ) ^ (k - 2) * (m : ℝ) ^ 4
          ≤ ((m : ℝ) ^ 2) ^ (k - 2) * (m : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hm4 (k - 2))
              (by positivity)
        _ = (m : ℝ) ^ (2 * k) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) h4pow
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc unitGaussMeasure.real (cfConstCylinder k m)
      ≤ (1 / Real.log 2) * Metric.diam (cfConstCylinder k m) := hmu_le
    _ ≤ (1 / Real.log 2) * ((4 : ℝ) ^ (-((k - 2 : ℕ) : ℤ)) * (1 / (m : ℝ) ^ 4)) :=
        mul_le_mul_of_nonneg_left (hdiam_le.trans hpow_le) (by positivity)
    _ = ((4 : ℝ) ^ (-((k - 2 : ℕ) : ℤ)) / Real.log 2) * (1 / (m : ℝ) ^ 4) := by ring

/-- Summed constant-word cylinder bound under `unitGaussMeasure`: for every `k ≥ 1`,
`(∑' m : ℕ, unitGaussMeasure.real (cfConstCylinder k m)) ≤ Real.goldenRatio ^ (-2 * (k - 1))`. -/
theorem tsum_unitGaussMeasure_real_cfConstCylinder_le {k : ℕ} (hk : 1 ≤ k) :
    (∑' m : ℕ, unitGaussMeasure.real (cfConstCylinder k m)) ≤
      Real.goldenRatio ^ (-2 * ((k : ℤ) - 1)) := by
  have hhas := hasSum_unitGaussMeasure_real_cfConstCylinder hk
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [hhas.tsum_eq]
    have hle := measureReal_mono (μ := unitGaussMeasure)
      (subset_univ (⋃ m : ℕ, cfConstCylinder 1 m))
    simp only [probReal_univ, Nat.cast_one, sub_self, mul_zero, zpow_zero] at hle ⊢
    exact hle
  · have hk_ge2 : 2 ≤ k := hk2
    have h0 : unitGaussMeasure.real (cfConstCylinder k 0) = 0 := by
      rw [cfConstCylinder_zero_eq_empty hk, measureReal_empty]
    have h1_bound := unitGaussMeasure_real_cfConstCylinder_one_le hk_ge2
    have hm_bound := unitGaussMeasure_real_cfConstCylinder_add_two_le hk_ge2
    have hshift1 := (hasSum_nat_add_iff' 2).mpr hhas
    have hsum_tail : (∑' m : ℕ, unitGaussMeasure.real (cfConstCylinder k m)) =
        unitGaussMeasure.real (cfConstCylinder k 0) +
          unitGaussMeasure.real (cfConstCylinder k 1) +
          ∑' n : ℕ, unitGaussMeasure.real (cfConstCylinder k (n + 2)) := by
      have hs := hshift1.tsum_eq
      rw [← hhas.tsum_eq] at hs
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
      linarith
    have hzeta4_shift : HasSum (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ) ^ 4) (Real.pi ^ 4 / 90 - 1) := by
      have hz := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_four
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one] at hz
      convert hz using 1
      norm_num
    have htail_le : (∑' n : ℕ, unitGaussMeasure.real (cfConstCylinder k (n + 2))) ≤
        ((4 : ℝ) ^ (-((k - 2 : ℕ) : ℤ)) / Real.log 2) * (Real.pi ^ 4 / 90 - 1) := by
      have hmaj := hzeta4_shift.mul_left ((4 : ℝ) ^ (-((k - 2 : ℕ) : ℤ)) / Real.log 2)
      calc (∑' n : ℕ, unitGaussMeasure.real (cfConstCylinder k (n + 2)))
          ≤ ∑' n : ℕ, ((4 : ℝ) ^ (-((k - 2 : ℕ) : ℤ)) / Real.log 2) *
              (1 / ((n + 2 : ℕ) : ℝ) ^ 4) :=
            hshift1.summable.tsum_le_tsum hm_bound hmaj.summable
        _ = ((4 : ℝ) ^ (-((k - 2 : ℕ) : ℤ)) / Real.log 2) * (Real.pi ^ 4 / 90 - 1) := hmaj.tsum_eq
    set φ := Real.goldenRatio
    have hφ_pos : 0 < φ := Real.goldenRatio_pos
    have h4_le_φ : (4 : ℝ) ^ (-((k - 2 : ℕ) : ℤ)) ≤ φ ^ (-(2 * ((k - 2 : ℕ) : ℤ))) := by
      have hφ2_lt4 : φ ^ 2 ≤ 4 := by
        have hlt2 := Real.goldenRatio_lt_two
        nlinarith [Real.goldenRatio_pos]
      rw [zpow_neg, zpow_neg, zpow_natCast,
        show (2 * ((k - 2 : ℕ) : ℤ)) = ((2 * (k - 2) : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, pow_mul]
      exact inv_anti₀ (pow_pos (sq_pos_of_pos hφ_pos) (k - 2))
        (pow_le_pow_left₀ (by positivity) hφ2_lt4 (k - 2))
    have hzeta_nn : 0 ≤ Real.pi ^ 4 / 90 - 1 := by
      have hp_d2 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hp97 : (3.14 : ℝ) ^ 4 < Real.pi ^ 4 :=
        pow_lt_pow_left₀ hp_d2 (by norm_num) (by norm_num)
      linarith
    have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hdiam1 := diam_cfConstCylinder_one_le hk_ge2
    have hexp1 : φ ^ (-(2 * (k : ℤ) - 1)) = φ⁻¹ * φ ^ (-2 * ((k : ℤ) - 1)) := by
      have h1 : -(2 * (k : ℤ) - 1) = -1 + (-2 * ((k : ℤ) - 1)) := by ring
      rw [h1, zpow_add₀ hφ_pos.ne', zpow_neg_one]
    have hexp2 : φ ^ (-(2 * ((k - 2 : ℕ) : ℤ))) = φ ^ 2 * φ ^ (-2 * ((k : ℤ) - 1)) := by
      have h1 : -(2 * ((k - 2 : ℕ) : ℤ)) = (2 : ℕ) + (-2 * ((k : ℤ) - 1)) := by omega
      rw [h1, zpow_add₀ hφ_pos.ne', zpow_natCast]
    have h_const := goldenRatio_sum_const_le_one
    calc (∑' m : ℕ, unitGaussMeasure.real (cfConstCylinder k m))
        = unitGaussMeasure.real (cfConstCylinder k 1) +
            ∑' n : ℕ, unitGaussMeasure.real (cfConstCylinder k (n + 2)) := by
          rw [hsum_tail, h0, zero_add]
      _ ≤ (2 / (3 * Real.log 2)) * Metric.diam (cfConstCylinder k 1) +
            ((4 : ℝ) ^ (-((k - 2 : ℕ) : ℤ)) / Real.log 2) * (Real.pi ^ 4 / 90 - 1) :=
          add_le_add h1_bound htail_le
      _ ≤ (2 / (3 * Real.log 2)) * φ ^ (-(2 * (k : ℤ) - 1)) +
            (φ ^ (-(2 * ((k - 2 : ℕ) : ℤ))) / Real.log 2) * (Real.pi ^ 4 / 90 - 1) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left hdiam1 (by positivity))
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4_le_φ hlog_pos.le) hzeta_nn)
      _ = ((1 / Real.log 2) *
            (2 / (3 * φ) + (Real.pi ^ 4 / 90 - 1) * φ ^ 2)) *
            φ ^ (-2 * ((k : ℤ) - 1)) := by
          rw [hexp1, hexp2]
          field_simp [hlog_pos.ne', hφ_pos.ne']
      _ ≤ 1 * φ ^ (-2 * ((k : ℤ) - 1)) :=
          mul_le_mul_of_nonneg_right h_const (zpow_nonneg hφ_pos.le _)
      _ = φ ^ (-2 * ((k : ℤ) - 1)) := one_mul _

/-- Subtype `tsum` equality for positive digits `{m : ℕ // 1 ≤ m}` (`1 ≤ k`), since
`cfConstCylinder k 0 = ∅`. -/
theorem tsum_subtype_unitGaussMeasure_real_cfConstCylinder_eq {k : ℕ} (hk : 1 ≤ k) :
    (∑' m : {m : ℕ // 1 ≤ m}, unitGaussMeasure.real (cfConstCylinder k m.1)) =
      ∑' m : ℕ, unitGaussMeasure.real (cfConstCylinder k m) := by
  have hhas := hasSum_unitGaussMeasure_real_cfConstCylinder hk
  have h0 : unitGaussMeasure.real (cfConstCylinder k 0) = 0 := by
    rw [cfConstCylinder_zero_eq_empty hk, measureReal_empty]
  have hshift := (hasSum_nat_add_iff' 1).mpr hhas
  simp only [Finset.sum_range_one, h0, sub_zero] at hshift
  let e : ℕ ≃ {m : ℕ // 1 ≤ m} :=
    { toFun := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
      invFun := fun m ↦ m.1 - 1
      left_inv := fun n ↦ Nat.add_sub_cancel n 1
      right_inv := fun m ↦ Subtype.ext (Nat.sub_add_cancel m.2) }
  rw [← e.tsum_eq]
  exact hshift.tsum_eq.trans hhas.tsum_eq.symm

/-- Subtype `tsum` corollary of `tsum_unitGaussMeasure_real_cfConstCylinder_le` over positive
digits `{m : ℕ // 1 ≤ m}`. -/
theorem tsum_subtype_unitGaussMeasure_real_cfConstCylinder_le {k : ℕ} (hk : 1 ≤ k) :
    (∑' m : {m : ℕ // 1 ≤ m}, unitGaussMeasure.real (cfConstCylinder k m.1)) ≤
      Real.goldenRatio ^ (-2 * ((k : ℤ) - 1)) := by
  rw [tsum_subtype_unitGaussMeasure_real_cfConstCylinder_eq hk]
  exact tsum_unitGaussMeasure_real_cfConstCylinder_le hk

end MixingAndCylinderBounds

end Papers.arxiv_2602_11462
