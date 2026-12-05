module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Arnold and Eugenio Clerico, "Optimal e-values for testing the mean of a bounded random
variable against a composite alternative", arXiv:2601.11347, https://arxiv.org/abs/2601.11347.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2601.11347/README.md. -/

public import PaperLib.Statistics.CoinBetting.MixtureMartingale
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Preliminaries for Optimal E-Values in Bounded Mean Testing (arXiv:2601.11347)

Formalizes Section 2 ("Preliminaries") of Sebastian Arnold and Eugenio Clerico, *"Optimal e-values
for testing the mean of a bounded random variable against a composite alternative"*
(`arXiv.tex`, lines 179--200, `arXiv:2601.11347`), on genuine Borel
probability measures over the compact interval $\mathcal{X} = [a, b]$.

## Main declarations

- **Interval probability measures and mixtures**:
  `diracIcc`, `mixProbMeas`, `twoPointIcc`, `uniformSubIcc`, `map_coe_uniformSubIcc`,
  `integrable_of_bounded_Icc`, `integrable_coe_Icc`, `integral_diracIcc`,
  `integral_mixProbMeas`, `integral_twoPointIcc`, `lintegral_diracIcc`, `lintegral_mixProbMeas`,
  `lintegral_twoPointIcc`, `measure_singleton_diracIcc_pos`, `measure_singleton_mixProbMeas`,
  `integral_uniformSubIcc`.
- **Expectation of $X$ and mean-testing hypotheses**:
  `probMean`, `probMean_mem_Icc`, `probMean_diracIcc`, `probMean_mixProbMeas`,
  `probMean_twoPointIcc`, `probMean_uniformSubIcc`, `eq_diracIcc_left_of_probMean_eq`,
  `eq_diracIcc_right_of_probMean_eq`, `pointMeanHyp`, `leMeanHyp`, `geMeanHyp`, `gtMeanHyp`,
  `ltMeanHyp`, `neMeanHyp`, `meanInSetHyp`.
- **E-variables and Markov calibration**:
  `IsEVariableFor`, `isEVariableFor_one`, `isEVariableFor_anti`, `isEVariableFor_iUnion`,
  `isEVariableFor_iff_lintegral_le_one`, `IsEVariableFor.measureReal_ge_le`.
- **Absolute continuity (AC) assumption and failure of AC**:
  `IsDominatedPair`, `diracIcc_mem_pointMeanHyp`, `uniformSubIcc_symm_mem_pointMeanHyp`,
  `mixProbMeas_mem_pointMeanHyp`, `not_isDominatedPair_pointMeanHyp`,
  `not_isDominatedPair_leMeanHyp`, `not_isDominatedPair_geMeanHyp`.

## Source correspondence

`arXiv.tex` (`arXiv:2601.11347`):
- **Section 2 (*Notations and definitions*, lines 181--182)**:
  `probMean`, `IsEVariableFor`, `diracIcc`, `IsEVariableFor.measureReal_ge_le`.
- **Section 2 (*The absolute continuity (AC) assumption*, lines 184--185)**:
  `IsDominatedPair`.
- **Section 2 (*Testing the mean of a bounded variable*, lines 198--200)**:
  `pointMeanHyp`, `leMeanHyp`, `geMeanHyp`, `diracIcc_mem_pointMeanHyp`,
  `uniformSubIcc_symm_mem_pointMeanHyp`, `mixProbMeas_mem_pointMeanHyp`,
  `not_isDominatedPair_pointMeanHyp`, `not_isDominatedPair_leMeanHyp`,
  `not_isDominatedPair_geMeanHyp`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_11347

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Bounded-interval Borel probability measures and mixtures -/

section IntervalMeasures

/-- The Dirac probability measure at a point `x : Set.Icc a b` as a `ProbabilityMeasure`. -/
noncomputable def diracIcc {a b : ℝ} (x : Set.Icc a b) : ProbabilityMeasure (Set.Icc a b) :=
  (Measure.dirac x).toProbabilityMeasure

/-- Definitional expansion of `diracIcc`. -/
lemma diracIcc_def {a b : ℝ} (x : Set.Icc a b) :
    diracIcc x = (Measure.dirac x).toProbabilityMeasure :=
  rfl

/-- Coercion of `diracIcc x` to a `Measure` is `Measure.dirac x`. -/
@[simp, grind =]
lemma toMeasure_diracIcc {a b : ℝ} (x : Set.Icc a b) :
    (diracIcc x : Measure (Set.Icc a b)) = Measure.dirac x :=
  rfl

/-- Mixing two probability measures with weight `w ∈ [0, 1]` yields a probability measure. -/
theorem isProbabilityMeasure_mixProbMeas {Ω : Type*} [MeasurableSpace Ω] {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (P Q : ProbabilityMeasure Ω) :
    IsProbabilityMeasure
      (ENNReal.ofReal w • (P : Measure Ω) + ENNReal.ofReal (1 - w) • (Q : Measure Ω)) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hw.1 (sub_nonneg.mpr hw.2), add_sub_cancel, ENNReal.ofReal_one]

/-- Convex combination `w * P + (1 - w) * Q` of two probability measures for `w ∈ [0, 1]`. -/
noncomputable def mixProbMeas {Ω : Type*} [MeasurableSpace Ω] (w : ℝ)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (P Q : ProbabilityMeasure Ω) : ProbabilityMeasure Ω :=
  let _ : IsProbabilityMeasure
      (ENNReal.ofReal w • (P : Measure Ω) + ENNReal.ofReal (1 - w) • (Q : Measure Ω)) :=
    isProbabilityMeasure_mixProbMeas hw P Q
  (ENNReal.ofReal w • (P : Measure Ω) +
    ENNReal.ofReal (1 - w) • (Q : Measure Ω)).toProbabilityMeasure

/-- Definitional expansion of `mixProbMeas`. -/
lemma mixProbMeas_def {Ω : Type*} [MeasurableSpace Ω] (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (P Q : ProbabilityMeasure Ω) :
    mixProbMeas w hw P Q =
      @Measure.toProbabilityMeasure Ω _
        (ENNReal.ofReal w • (P : Measure Ω) + ENNReal.ofReal (1 - w) • (Q : Measure Ω))
        (isProbabilityMeasure_mixProbMeas hw P Q) :=
  rfl

/-- Underlying measure of `mixProbMeas w hw P Q`. -/
@[simp, grind =]
lemma toMeasure_mixProbMeas {Ω : Type*} [MeasurableSpace Ω] {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (P Q : ProbabilityMeasure Ω) :
    (mixProbMeas w hw P Q : Measure Ω) =
      ENNReal.ofReal w • (P : Measure Ω) + ENNReal.ofReal (1 - w) • (Q : Measure Ω) :=
  rfl

/-- Mixing with weight `0` yields the second probability measure. -/
@[simp]
lemma mixProbMeas_zero {Ω : Type*} [MeasurableSpace Ω] (h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (P Q : ProbabilityMeasure Ω) : mixProbMeas 0 h0 P Q = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  simp

/-- Mixing with weight `1` yields the first probability measure. -/
@[simp]
lemma mixProbMeas_one {Ω : Type*} [MeasurableSpace Ω] (h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (P Q : ProbabilityMeasure Ω) : mixProbMeas 1 h1 P Q = P := by
  apply ProbabilityMeasure.toMeasure_injective
  simp

/-- Two-point discrete probability measure `w * δ_x + (1 - w) * δ_y` on `Set.Icc a b`. -/
noncomputable def twoPointIcc {a b : ℝ} (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (x y : Set.Icc a b) : ProbabilityMeasure (Set.Icc a b) :=
  mixProbMeas w hw (diracIcc x) (diracIcc y)

/-- Definitional expansion of `twoPointIcc`. -/
lemma twoPointIcc_def {a b : ℝ} (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (x y : Set.Icc a b) :
    twoPointIcc w hw x y = mixProbMeas w hw (diracIcc x) (diracIcc y) :=
  rfl

/-- Underlying measure of `twoPointIcc w hw x y`. -/
@[simp, grind =]
lemma toMeasure_twoPointIcc {a b : ℝ} {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (x y : Set.Icc a b) :
    (twoPointIcc w hw x y : Measure (Set.Icc a b)) =
      ENNReal.ofReal w • Measure.dirac x + ENNReal.ofReal (1 - w) • Measure.dirac y :=
  rfl

/-- Pullback of `uniformIccMeasure c d` onto `Set.Icc a b` is a probability measure whenever
`a ≤ c < d ≤ b`. -/
theorem isProbabilityMeasure_comap_uniformIccMeasure {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d)
    (hdb : d ≤ b) :
    IsProbabilityMeasure ((uniformIccMeasure c d).comap (Subtype.val : Set.Icc a b → ℝ)) := by
  refine ⟨?_⟩
  rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_univ, Subtype.range_coe]
  exact le_antisymm
    ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    ((uniformIccMeasure_Icc_eq_one hcd.le).symm.trans_le
      (measure_mono (Set.Icc_subset_Icc hac hdb)))

/-- Uniform Borel probability measure on a subinterval `[c, d] ⊆ [a, b]` with `c < d`. -/
noncomputable def uniformSubIcc {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    ProbabilityMeasure (Set.Icc a b) :=
  let _ : IsProbabilityMeasure
      ((uniformIccMeasure c d).comap (Subtype.val : Set.Icc a b → ℝ)) :=
    isProbabilityMeasure_comap_uniformIccMeasure hac hcd hdb
  ((uniformIccMeasure c d).comap (Subtype.val : Set.Icc a b → ℝ)).toProbabilityMeasure

/-- Definitional expansion of `uniformSubIcc`. -/
lemma uniformSubIcc_def {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    uniformSubIcc hac hcd hdb =
      @Measure.toProbabilityMeasure (Set.Icc a b) _
        ((uniformIccMeasure c d).comap (Subtype.val : Set.Icc a b → ℝ))
        (isProbabilityMeasure_comap_uniformIccMeasure hac hcd hdb) :=
  rfl

/-- Underlying measure of `uniformSubIcc hac hcd hdb`. -/
@[simp, grind =]
lemma toMeasure_uniformSubIcc {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    (uniformSubIcc hac hcd hdb : Measure (Set.Icc a b)) =
      (uniformIccMeasure c d).comap (Subtype.val : Set.Icc a b → ℝ) :=
  rfl

private lemma uniformIccMeasure_Icc_superset_eq_one {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d)
    (hdb : d ≤ b) : uniformIccMeasure c d (Set.Icc a b) = 1 :=
  le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    ((uniformIccMeasure_Icc_eq_one hcd.le).symm.trans_le
      (measure_mono (Set.Icc_subset_Icc hac hdb)))

/-- Pushing `uniformSubIcc hac hcd hdb` forward along `Subtype.val : Set.Icc a b → ℝ` recovers
`uniformIccMeasure c d`. -/
theorem map_coe_uniformSubIcc {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    (uniformSubIcc hac hcd hdb : Measure (Set.Icc a b)).map Subtype.val =
      uniformIccMeasure c d := by
  rw [toMeasure_uniformSubIcc, map_comap_subtype_coe measurableSet_Icc]
  exact Measure.restrict_eq_self_of_ae_mem
    (mem_ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Icc).mpr
      (uniformIccMeasure_Icc_superset_eq_one hac hcd hdb)))

/-- Every bounded `AEStronglyMeasurable` real function on `Set.Icc a b` is integrable under any
probability measure `P`. -/
theorem integrable_of_bounded_Icc {a b : ℝ} (P : ProbabilityMeasure (Set.Icc a b))
    {f : Set.Icc a b → ℝ} (hf : AEStronglyMeasurable f (P : Measure (Set.Icc a b)))
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f (P : Measure (Set.Icc a b)) :=
  Integrable.of_bound hf C (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

/-- The coordinate inclusion `Subtype.val : Set.Icc a b → ℝ` is integrable under any probability
measure on `Set.Icc a b`. -/
theorem integrable_coe_Icc {a b : ℝ} (P : ProbabilityMeasure (Set.Icc a b)) :
    Integrable (fun x : Set.Icc a b ↦ (x : ℝ)) (P : Measure (Set.Icc a b)) := by
  refine integrable_of_bounded_Icc P measurable_subtype_coe.aestronglyMeasurable
    (C := max |a| |b|) fun x ↦ abs_le.mpr ?_
  have hlo : -max |a| |b| ≤ a := by linarith [neg_le_abs a, le_max_left |a| |b|]
  have hhi : b ≤ max |a| |b| := by linarith [le_abs_self b, le_max_right |a| |b|]
  exact ⟨hlo.trans x.2.1, x.2.2.trans hhi⟩

/-- Bochner integral against `diracIcc x`. -/
@[grind =]
theorem integral_diracIcc {a b : ℝ} (x : Set.Icc a b) (f : Set.Icc a b → ℝ) :
    ∫ y, f y ∂(diracIcc x : Measure (Set.Icc a b)) = f x := by
  rw [toMeasure_diracIcc, integral_dirac]

/-- Bochner integral against `mixProbMeas w hw P Q` for `P`- and `Q`-integrable `f`. -/
theorem integral_mixProbMeas {Ω : Type*} [MeasurableSpace Ω] {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) {P Q : ProbabilityMeasure Ω} {f : Ω → ℝ}
    (hP : Integrable f (P : Measure Ω)) (hQ : Integrable f (Q : Measure Ω)) :
    ∫ x, f x ∂(mixProbMeas w hw P Q : Measure Ω) =
      w * ∫ x, f x ∂(P : Measure Ω) + (1 - w) * ∫ x, f x ∂(Q : Measure Ω) := by
  rw [toMeasure_mixProbMeas,
    integral_add_measure (hP.smul_measure ENNReal.ofReal_ne_top)
      (hQ.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hw.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hw.2)]

/-- Bochner integral against `twoPointIcc w hw x y`. -/
@[grind =]
theorem integral_twoPointIcc {a b : ℝ} {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (x y : Set.Icc a b) (f : Set.Icc a b → ℝ) :
    ∫ z, f z ∂(twoPointIcc w hw x y : Measure (Set.Icc a b)) = w * f x + (1 - w) * f y := by
  rw [twoPointIcc_def, integral_mixProbMeas hw (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_diracIcc, integral_diracIcc]

/-- Lebesgue integral against `diracIcc x`. -/
@[grind =]
theorem lintegral_diracIcc {a b : ℝ} (x : Set.Icc a b) (f : Set.Icc a b → ℝ≥0∞) :
    ∫⁻ y, f y ∂(diracIcc x : Measure (Set.Icc a b)) = f x := by
  rw [toMeasure_diracIcc, lintegral_dirac]

/-- Lebesgue integral against `mixProbMeas w hw P Q`. -/
@[grind =]
theorem lintegral_mixProbMeas {Ω : Type*} [MeasurableSpace Ω] {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (P Q : ProbabilityMeasure Ω) (f : Ω → ℝ≥0∞) :
    ∫⁻ x, f x ∂(mixProbMeas w hw P Q : Measure Ω) =
      ENNReal.ofReal w * ∫⁻ x, f x ∂(P : Measure Ω) +
        ENNReal.ofReal (1 - w) * ∫⁻ x, f x ∂(Q : Measure Ω) := by
  rw [toMeasure_mixProbMeas, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, smul_eq_mul, smul_eq_mul]

/-- Lebesgue integral against `twoPointIcc w hw x y`. -/
@[grind =]
theorem lintegral_twoPointIcc {a b : ℝ} {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (x y : Set.Icc a b) (f : Set.Icc a b → ℝ≥0∞) :
    ∫⁻ z, f z ∂(twoPointIcc w hw x y : Measure (Set.Icc a b)) =
      ENNReal.ofReal w * f x + ENNReal.ofReal (1 - w) * f y := by
  rw [twoPointIcc_def, lintegral_mixProbMeas, lintegral_diracIcc, lintegral_diracIcc]

/-- A Dirac probability measure assigns positive (unit) mass to its atom. -/
theorem measure_singleton_diracIcc_pos {a b : ℝ} (x : Set.Icc a b) :
    0 < (diracIcc x : Measure (Set.Icc a b)) {x} := by
  simp

/-- Singleton mass under a convex mixture `mixProbMeas w hw P Q`. -/
@[grind =]
theorem measure_singleton_mixProbMeas {Ω : Type*} [MeasurableSpace Ω] {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (P Q : ProbabilityMeasure Ω) (x : Ω) :
    (mixProbMeas w hw P Q : Measure Ω) {x} =
      ENNReal.ofReal w * (P : Measure Ω) {x} + ENNReal.ofReal (1 - w) * (Q : Measure Ω) {x} := by
  simp

/-- Every singleton has zero mass under `uniformSubIcc hac hcd hdb`. -/
theorem measure_singleton_uniformSubIcc {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (x : Set.Icc a b) : (uniformSubIcc hac hcd hdb : Measure (Set.Icc a b)) {x} = 0 := by
  rw [toMeasure_uniformSubIcc, comap_subtype_coe_apply measurableSet_Icc, Set.image_singleton,
    uniformIccMeasure_of_lt hcd]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton (x : ℝ)),
    measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]

/-- Bochner integral of `f ∘ Subtype.val` against `uniformSubIcc hac hcd hdb`. -/
theorem integral_uniformSubIcc {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (f : ℝ → ℝ) :
    ∫ x : Set.Icc a b, f (x : ℝ) ∂(uniformSubIcc hac hcd hdb : Measure (Set.Icc a b)) =
      (d - c)⁻¹ * ∫ x in c..d, f x := by
  rw [toMeasure_uniformSubIcc, integral_subtype_comap measurableSet_Icc f,
    Measure.restrict_eq_self_of_ae_mem
      (mem_ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Icc).mpr
        (uniformIccMeasure_Icc_superset_eq_one hac hcd hdb))),
    uniformIccMeasure_of_lt hcd, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_pos.mpr hcd).le, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hcd.le]

end IntervalMeasures

/-! ### Mean functional and mean-testing hypothesis classes -/

section ProbMeanAndHyps

/-- The expectation $\mathbb{E}_P[X]$ of the canonical bounded coordinate $X(x) = x$ under
a Borel probability measure $P$ on $[a, b]$. -/
noncomputable def probMean {a b : ℝ} (P : ProbabilityMeasure (Set.Icc a b)) : ℝ :=
  ∫ x : Set.Icc a b, (x : ℝ) ∂(P : Measure (Set.Icc a b))

/-- Definitional expansion of `probMean`. -/
lemma probMean_def {a b : ℝ} (P : ProbabilityMeasure (Set.Icc a b)) :
    probMean P = ∫ x : Set.Icc a b, (x : ℝ) ∂(P : Measure (Set.Icc a b)) :=
  rfl

/-- The mean `probMean P` of any Borel probability measure on `Set.Icc a b` lies in
`Set.Icc a b`. -/
theorem probMean_mem_Icc {a b : ℝ} (P : ProbabilityMeasure (Set.Icc a b)) :
    probMean P ∈ Set.Icc a b := by
  have hint : Integrable (fun x : Set.Icc a b ↦ (x : ℝ)) (P : Measure (Set.Icc a b)) :=
    integrable_coe_Icc P
  refine ⟨?_, ?_⟩
  · calc
      a = ∫ _ : Set.Icc a b, a ∂(P : Measure (Set.Icc a b)) := by simp
      _ ≤ probMean P :=
        integral_mono (integrable_const a) hint fun x ↦ x.2.1
  · calc
      probMean P ≤ ∫ _ : Set.Icc a b, b ∂(P : Measure (Set.Icc a b)) :=
        integral_mono hint (integrable_const b) fun x ↦ x.2.2
      _ = b := by simp

/-- Mean of a Dirac measure on `Set.Icc a b`. -/
@[simp, grind =]
theorem probMean_diracIcc {a b : ℝ} (x : Set.Icc a b) : probMean (diracIcc x) = (x : ℝ) := by
  rw [probMean_def, integral_diracIcc]

/-- Affinity of `probMean` under `mixProbMeas`. -/
@[simp, grind =]
theorem probMean_mixProbMeas {a b : ℝ} {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (P Q : ProbabilityMeasure (Set.Icc a b)) :
    probMean (mixProbMeas w hw P Q) = w * probMean P + (1 - w) * probMean Q := by
  rw [probMean_def, integral_mixProbMeas hw (integrable_coe_Icc P) (integrable_coe_Icc Q)]
  rfl

/-- Mean of a two-point measure on `Set.Icc a b`. -/
@[simp, grind =]
theorem probMean_twoPointIcc {a b : ℝ} {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (x y : Set.Icc a b) :
    probMean (twoPointIcc w hw x y) = w * (x : ℝ) + (1 - w) * (y : ℝ) := by
  rw [twoPointIcc_def, probMean_mixProbMeas, probMean_diracIcc, probMean_diracIcc]

/-- Mean of `uniformSubIcc hac hcd hdb` is the midpoint `(c + d) / 2`. -/
@[simp, grind =]
theorem probMean_uniformSubIcc {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    probMean (uniformSubIcc hac hcd hdb) = (c + d) / 2 := by
  have h := integral_uniformSubIcc hac hcd hdb id
  simp only [id_eq, integral_id] at h
  rw [probMean_def, h]
  have hne : d - c ≠ 0 := (sub_pos.mpr hcd).ne'
  field_simp [hne]
  ring

private lemma eq_diracIcc_of_ae_eq {a b : ℝ} {P : ProbabilityMeasure (Set.Icc a b)}
    {x₀ : Set.Icc a b} (hae : ∀ᵐ x ∂(P : Measure (Set.Icc a b)), x = x₀) :
    P = diracIcc x₀ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_diracIcc]
  have hcompl : (P : Measure (Set.Icc a b)) ({x₀}ᶜ) = 0 := by
    simpa [Set.compl_def, Set.mem_singleton_iff] using ae_iff.mp hae
  ext s hs
  by_cases hx₀ : x₀ ∈ s
  · rw [Measure.dirac_apply_of_mem hx₀]
    have hsc : (P : Measure (Set.Icc a b)) sᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx₀)) hcompl
    have huniv := measure_add_measure_compl (μ := (P : Measure (Set.Icc a b))) hs
    rw [hsc, add_zero, measure_univ] at huniv
    exact huniv
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hx₀]
    exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hx₀) hcompl

/-- If `probMean P = a`, then `P` is the Dirac mass at the left endpoint `a`. -/
theorem eq_diracIcc_left_of_probMean_eq {a b : ℝ} (hab : a ≤ b)
    {P : ProbabilityMeasure (Set.Icc a b)} (h : probMean P = a) :
    P = diracIcc ⟨a, left_mem_Icc.mpr hab⟩ := by
  have hint : Integrable (fun x : Set.Icc a b ↦ (x : ℝ) - a) (P : Measure (Set.Icc a b)) :=
    (integrable_coe_Icc P).sub (integrable_const a)
  have h0 : ∫ x : Set.Icc a b, ((x : ℝ) - a) ∂(P : Measure (Set.Icc a b)) = 0 := by
    rw [integral_sub (integrable_coe_Icc P) (integrable_const a), integral_const, smul_eq_mul,
      probReal_univ, one_mul, ← probMean_def, h, sub_self]
  have hae : ∀ᵐ (x : Set.Icc a b) ∂(P : Measure (Set.Icc a b)), (x : ℝ) - a = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr x.2.1) hint).mp h0
  have hae' : ∀ᵐ x ∂(P : Measure (Set.Icc a b)), x = ⟨a, left_mem_Icc.mpr hab⟩ :=
    hae.mono fun _ hx ↦ Subtype.ext (sub_eq_zero.mp hx)
  exact eq_diracIcc_of_ae_eq hae'

/-- If `probMean P = b`, then `P` is the Dirac mass at the right endpoint `b`. -/
theorem eq_diracIcc_right_of_probMean_eq {a b : ℝ} (hab : a ≤ b)
    {P : ProbabilityMeasure (Set.Icc a b)} (h : probMean P = b) :
    P = diracIcc ⟨b, right_mem_Icc.mpr hab⟩ := by
  have hint : Integrable (fun x : Set.Icc a b ↦ b - (x : ℝ)) (P : Measure (Set.Icc a b)) :=
    (integrable_const b).sub (integrable_coe_Icc P)
  have h0 : ∫ x : Set.Icc a b, (b - (x : ℝ)) ∂(P : Measure (Set.Icc a b)) = 0 := by
    rw [integral_sub (integrable_const b) (integrable_coe_Icc P), integral_const, smul_eq_mul,
      probReal_univ, one_mul, ← probMean_def, h, sub_self]
  have hae : ∀ᵐ (x : Set.Icc a b) ∂(P : Measure (Set.Icc a b)), b - (x : ℝ) = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr x.2.2) hint).mp h0
  have hae' : ∀ᵐ x ∂(P : Measure (Set.Icc a b)), x = ⟨b, right_mem_Icc.mpr hab⟩ :=
    hae.mono fun _ hx ↦ Subtype.ext (sub_eq_zero.mp hx).symm
  exact eq_diracIcc_of_ae_eq hae'

/-- Point-mean hypothesis `{P ∈ 𝒫([a, b]) | probMean P = μ}`. -/
def pointMeanHyp (a b μ : ℝ) : Set (ProbabilityMeasure (Set.Icc a b)) :=
  {P | probMean P = μ}

/-- Definitional expansion of `pointMeanHyp`. -/
lemma pointMeanHyp_def (a b μ : ℝ) :
    pointMeanHyp a b μ = {P | probMean P = μ} :=
  rfl

/-- Membership characterization for `pointMeanHyp`. -/
@[simp, grind =]
lemma mem_pointMeanHyp_iff {a b μ : ℝ} {P : ProbabilityMeasure (Set.Icc a b)} :
    P ∈ pointMeanHyp a b μ ↔ probMean P = μ :=
  Iff.rfl

/-- One-sided upper-bounded mean hypothesis `{P ∈ 𝒫([a, b]) | probMean P ≤ μ}`. -/
def leMeanHyp (a b μ : ℝ) : Set (ProbabilityMeasure (Set.Icc a b)) :=
  {P | probMean P ≤ μ}

/-- Definitional expansion of `leMeanHyp`. -/
lemma leMeanHyp_def (a b μ : ℝ) :
    leMeanHyp a b μ = {P | probMean P ≤ μ} :=
  rfl

/-- Membership characterization for `leMeanHyp`. -/
@[simp, grind =]
lemma mem_leMeanHyp_iff {a b μ : ℝ} {P : ProbabilityMeasure (Set.Icc a b)} :
    P ∈ leMeanHyp a b μ ↔ probMean P ≤ μ :=
  Iff.rfl

/-- One-sided lower-bounded mean hypothesis `{P ∈ 𝒫([a, b]) | μ ≤ probMean P}`. -/
def geMeanHyp (a b μ : ℝ) : Set (ProbabilityMeasure (Set.Icc a b)) :=
  {P | μ ≤ probMean P}

/-- Definitional expansion of `geMeanHyp`. -/
lemma geMeanHyp_def (a b μ : ℝ) :
    geMeanHyp a b μ = {P | μ ≤ probMean P} :=
  rfl

/-- Membership characterization for `geMeanHyp`. -/
@[simp, grind =]
lemma mem_geMeanHyp_iff {a b μ : ℝ} {P : ProbabilityMeasure (Set.Icc a b)} :
    P ∈ geMeanHyp a b μ ↔ μ ≤ probMean P :=
  Iff.rfl

/-- Strict right-tail mean hypothesis `{P ∈ 𝒫([a, b]) | μ < probMean P}`. -/
def gtMeanHyp (a b μ : ℝ) : Set (ProbabilityMeasure (Set.Icc a b)) :=
  {P | μ < probMean P}

/-- Definitional expansion of `gtMeanHyp`. -/
lemma gtMeanHyp_def (a b μ : ℝ) :
    gtMeanHyp a b μ = {P | μ < probMean P} :=
  rfl

/-- Membership characterization for `gtMeanHyp`. -/
@[simp, grind =]
lemma mem_gtMeanHyp_iff {a b μ : ℝ} {P : ProbabilityMeasure (Set.Icc a b)} :
    P ∈ gtMeanHyp a b μ ↔ μ < probMean P :=
  Iff.rfl

/-- Strict left-tail mean hypothesis `{P ∈ 𝒫([a, b]) | probMean P < μ}`. -/
def ltMeanHyp (a b μ : ℝ) : Set (ProbabilityMeasure (Set.Icc a b)) :=
  {P | probMean P < μ}

/-- Definitional expansion of `ltMeanHyp`. -/
lemma ltMeanHyp_def (a b μ : ℝ) :
    ltMeanHyp a b μ = {P | probMean P < μ} :=
  rfl

/-- Membership characterization for `ltMeanHyp`. -/
@[simp, grind =]
lemma mem_ltMeanHyp_iff {a b μ : ℝ} {P : ProbabilityMeasure (Set.Icc a b)} :
    P ∈ ltMeanHyp a b μ ↔ probMean P < μ :=
  Iff.rfl

/-- Agnostic mean hypothesis `{P ∈ 𝒫([a, b]) | probMean P ≠ μ}`. -/
def neMeanHyp (a b μ : ℝ) : Set (ProbabilityMeasure (Set.Icc a b)) :=
  {P | probMean P ≠ μ}

/-- Definitional expansion of `neMeanHyp`. -/
lemma neMeanHyp_def (a b μ : ℝ) :
    neMeanHyp a b μ = {P | probMean P ≠ μ} :=
  rfl

/-- Membership characterization for `neMeanHyp`. -/
@[simp, grind =]
lemma mem_neMeanHyp_iff {a b μ : ℝ} {P : ProbabilityMeasure (Set.Icc a b)} :
    P ∈ neMeanHyp a b μ ↔ probMean P ≠ μ :=
  Iff.rfl

/-- Set-valued mean hypothesis `{P ∈ 𝒫([a, b]) | probMean P ∈ J}`. -/
def meanInSetHyp (a b : ℝ) (J : Set ℝ) : Set (ProbabilityMeasure (Set.Icc a b)) :=
  {P | probMean P ∈ J}

/-- Definitional expansion of `meanInSetHyp`. -/
lemma meanInSetHyp_def (a b : ℝ) (J : Set ℝ) :
    meanInSetHyp a b J = {P | probMean P ∈ J} :=
  rfl

/-- Membership characterization for `meanInSetHyp`. -/
@[simp, grind =]
lemma mem_meanInSetHyp_iff {a b : ℝ} {J : Set ℝ} {P : ProbabilityMeasure (Set.Icc a b)} :
    P ∈ meanInSetHyp a b J ↔ probMean P ∈ J :=
  Iff.rfl

/-- Point-mean hypothesis is contained in the upper-bounded mean hypothesis. -/
lemma pointMeanHyp_subset_leMeanHyp (a b μ : ℝ) :
    pointMeanHyp a b μ ⊆ leMeanHyp a b μ := fun _ h ↦ h.le

/-- Point-mean hypothesis is contained in the lower-bounded mean hypothesis. -/
lemma pointMeanHyp_subset_geMeanHyp (a b μ : ℝ) :
    pointMeanHyp a b μ ⊆ geMeanHyp a b μ := fun _ h ↦ h.ge

/-- Strict right-tail mean hypothesis is contained in the lower-bounded mean hypothesis. -/
lemma gtMeanHyp_subset_geMeanHyp (a b μ : ℝ) :
    gtMeanHyp a b μ ⊆ geMeanHyp a b μ := fun _ h ↦
  mem_geMeanHyp_iff.mpr (mem_gtMeanHyp_iff.mp h).le

/-- Strict left-tail mean hypothesis is contained in the upper-bounded mean hypothesis. -/
lemma ltMeanHyp_subset_leMeanHyp (a b μ : ℝ) :
    ltMeanHyp a b μ ⊆ leMeanHyp a b μ := fun _ h ↦
  mem_leMeanHyp_iff.mpr (mem_ltMeanHyp_iff.mp h).le

/-- Strict right-tail mean hypothesis is contained in the agnostic mean hypothesis. -/
lemma gtMeanHyp_subset_neMeanHyp (a b μ : ℝ) :
    gtMeanHyp a b μ ⊆ neMeanHyp a b μ := fun _ h ↦ h.ne'

/-- Strict left-tail mean hypothesis is contained in the agnostic mean hypothesis. -/
lemma ltMeanHyp_subset_neMeanHyp (a b μ : ℝ) :
    ltMeanHyp a b μ ⊆ neMeanHyp a b μ := fun _ h ↦ h.ne

/-- Monotonicity of `leMeanHyp` in the threshold `μ`. -/
lemma leMeanHyp_mono {a b μ₁ μ₂ : ℝ} (h : μ₁ ≤ μ₂) :
    leMeanHyp a b μ₁ ⊆ leMeanHyp a b μ₂ := fun _ hP ↦ hP.trans h

/-- Antitonicity of `geMeanHyp` in the threshold `μ`. -/
lemma geMeanHyp_anti {a b μ₁ μ₂ : ℝ} (h : μ₁ ≤ μ₂) :
    geMeanHyp a b μ₂ ⊆ geMeanHyp a b μ₁ := fun _ hP ↦ h.trans hP

/-- Antitonicity of `gtMeanHyp` in the threshold `μ`. -/
lemma gtMeanHyp_anti {a b μ₁ μ₂ : ℝ} (h : μ₁ ≤ μ₂) :
    gtMeanHyp a b μ₂ ⊆ gtMeanHyp a b μ₁ := fun _ hP ↦ h.trans_lt hP

/-- Monotonicity of `ltMeanHyp` in the threshold `μ`. -/
lemma ltMeanHyp_mono {a b μ₁ μ₂ : ℝ} (h : μ₁ ≤ μ₂) :
    ltMeanHyp a b μ₁ ⊆ ltMeanHyp a b μ₂ := fun _ hP ↦ hP.trans_le h

/-- Monotonicity of `meanInSetHyp` in the target set `J`. -/
lemma meanInSetHyp_mono {a b : ℝ} {J₁ J₂ : Set ℝ} (h : J₁ ⊆ J₂) :
    meanInSetHyp a b J₁ ⊆ meanInSetHyp a b J₂ := fun _ hP ↦ h hP

/-- `leMeanHyp a b μ` is the union of `pointMeanHyp a b μ'` over `μ' ∈ Set.Icc a μ`. -/
theorem leMeanHyp_eq_iUnion_pointMeanHyp (a b μ : ℝ) :
    leMeanHyp a b μ = ⋃ μ' ∈ Set.Icc a μ, pointMeanHyp a b μ' := by
  ext P
  simp only [mem_leMeanHyp_iff, Set.mem_iUnion, mem_pointMeanHyp_iff, Set.mem_Icc, exists_prop]
  exact ⟨fun h ↦ ⟨probMean P, ⟨(probMean_mem_Icc P).1, h⟩, rfl⟩,
    fun ⟨_, ⟨_, hμ'⟩, hP⟩ ↦ hP ▸ hμ'⟩

/-- `geMeanHyp a b μ` is the union of `pointMeanHyp a b μ'` over `μ' ∈ Set.Icc μ b`. -/
theorem geMeanHyp_eq_iUnion_pointMeanHyp (a b μ : ℝ) :
    geMeanHyp a b μ = ⋃ μ' ∈ Set.Icc μ b, pointMeanHyp a b μ' := by
  ext P
  simp only [mem_geMeanHyp_iff, Set.mem_iUnion, mem_pointMeanHyp_iff, Set.mem_Icc, exists_prop]
  exact ⟨fun h ↦ ⟨probMean P, ⟨h, (probMean_mem_Icc P).2⟩, rfl⟩,
    fun ⟨_, ⟨hμ', _⟩, hP⟩ ↦ hP ▸ hμ'⟩

/-- `meanInSetHyp a b J` is the union of `pointMeanHyp a b μ'` over `μ' ∈ J`. -/
theorem meanInSetHyp_eq_iUnion_pointMeanHyp (a b : ℝ) (J : Set ℝ) :
    meanInSetHyp a b J = ⋃ μ' ∈ J, pointMeanHyp a b μ' := by
  ext P
  simp

end ProbMeanAndHyps

/-! ### E-variables for a composite hypothesis and Markov calibration -/

section EVariableFor

/-- An e-variable for a composite hypothesis `PSet ⊆ ProbabilityMeasure Ω` is a measurable,
everywhere nonnegative real-valued function `E : Ω → ℝ` satisfying `IsEVariable E (P : Measure Ω)`
for every `P ∈ PSet`. -/
def IsEVariableFor {Ω : Type*} [MeasurableSpace Ω] (PSet : Set (ProbabilityMeasure Ω))
    (E : Ω → ℝ) : Prop :=
  Measurable E ∧ (∀ x, 0 ≤ E x) ∧ ∀ P ∈ PSet, IsEVariable E (P : Measure Ω)

/-- Definitional expansion of `IsEVariableFor`. -/
lemma isEVariableFor_def {Ω : Type*} [MeasurableSpace Ω]
    (PSet : Set (ProbabilityMeasure Ω)) (E : Ω → ℝ) :
    IsEVariableFor PSet E =
      (Measurable E ∧ (∀ x, 0 ≤ E x) ∧ ∀ P ∈ PSet, IsEVariable E (P : Measure Ω)) :=
  rfl

/-- Characterization of `IsEVariableFor`. -/
lemma isEVariableFor_iff {Ω : Type*} [MeasurableSpace Ω]
    {PSet : Set (ProbabilityMeasure Ω)} {E : Ω → ℝ} :
    IsEVariableFor PSet E ↔
      Measurable E ∧ (∀ x, 0 ≤ E x) ∧ ∀ P ∈ PSet, IsEVariable E (P : Measure Ω) :=
  Iff.rfl

section Projections

variable {Ω : Type*} [MeasurableSpace Ω] {PSet : Set (ProbabilityMeasure Ω)} {E : Ω → ℝ}

/-- Every e-variable for `PSet` is Borel measurable. -/
protected lemma IsEVariableFor.measurable (h : IsEVariableFor PSet E) : Measurable E :=
  h.1

/-- Every e-variable for `PSet` is everywhere nonnegative. -/
protected lemma IsEVariableFor.nonneg (h : IsEVariableFor PSet E) : ∀ x, 0 ≤ E x :=
  h.2.1

/-- Every e-variable for `PSet` is an e-variable under each `P ∈ PSet`. -/
protected lemma IsEVariableFor.isEVariable (h : IsEVariableFor PSet E)
    {P : ProbabilityMeasure Ω} (hP : P ∈ PSet) : IsEVariable E (P : Measure Ω) :=
  h.2.2 P hP

/-- Every e-variable for `PSet` is integrable under each `P ∈ PSet`. -/
protected lemma IsEVariableFor.integrable (h : IsEVariableFor PSet E)
    {P : ProbabilityMeasure Ω} (hP : P ∈ PSet) : Integrable E (P : Measure Ω) :=
  (h.isEVariable hP).integrable

/-- Every e-variable for `PSet` has expectation at most `1` under each `P ∈ PSet`. -/
protected lemma IsEVariableFor.integral_le_one (h : IsEVariableFor PSet E)
    {P : ProbabilityMeasure Ω} (hP : P ∈ PSet) : ∫ x, E x ∂(P : Measure Ω) ≤ 1 :=
  (h.isEVariable hP).integral_le_one

/-- Domination closure for `IsEVariableFor`: any measurable, nonnegative function pointwise
bounded by an e-variable for `PSet` is again an e-variable for `PSet`. -/
protected theorem IsEVariableFor.mono {E₁ E₂ : Ω → ℝ} (h : IsEVariableFor PSet E₂)
    (hm : Measurable E₁) (hnn : ∀ x, 0 ≤ E₁ x) (hle : ∀ x, E₁ x ≤ E₂ x) :
    IsEVariableFor PSet E₁ :=
  ⟨hm, hnn, fun _ hP ↦
    (h.isEVariable hP).mono hm.stronglyMeasurable.aestronglyMeasurable
      (Eventually.of_forall hnn) (Eventually.of_forall hle)⟩

/-- Congruence under pointwise equality for `IsEVariableFor`. -/
protected lemma IsEVariableFor.congr {E₁ E₂ : Ω → ℝ} (h : IsEVariableFor PSet E₁)
    (heq : ∀ x, E₁ x = E₂ x) : IsEVariableFor PSet E₂ :=
  (funext heq) ▸ h

/-- Markov tail calibration for `IsEVariableFor` (`ℝ≥0∞` form): for `0 < c` and `P ∈ PSet`,
`P {x | c ≤ E x} ≤ ENNReal.ofReal (1 / c)`. -/
theorem IsEVariableFor.measure_ge_le (h : IsEVariableFor PSet E)
    {P : ProbabilityMeasure Ω} (hP : P ∈ PSet) {c : ℝ} (hc : 0 < c) :
    (P : Measure Ω) {x | c ≤ E x} ≤ ENNReal.ofReal (1 / c) :=
  (h.isEVariable hP).measure_ge_le hc

/-- Markov tail calibration for `IsEVariableFor`: for `0 < c` and `P ∈ PSet`,
`P.real {x | c ≤ E x} ≤ 1 / c`. -/
theorem IsEVariableFor.measureReal_ge_le (h : IsEVariableFor PSet E)
    {P : ProbabilityMeasure Ω} (hP : P ∈ PSet) {c : ℝ} (hc : 0 < c) :
    (P : Measure Ω).real {x | c ≤ E x} ≤ 1 / c :=
  (h.isEVariable hP).measureReal_ge_le hc

/-- Reciprocal Markov calibration for `IsEVariableFor`: for `0 < α` and `P ∈ PSet`,
`P.real {x | 1 / α ≤ E x} ≤ α`. -/
theorem IsEVariableFor.measureReal_one_div_le (h : IsEVariableFor PSet E)
    {P : ProbabilityMeasure Ω} (hP : P ∈ PSet) {α : ℝ} (hα : 0 < α) :
    (P : Measure Ω).real {x | 1 / α ≤ E x} ≤ α :=
  (h.isEVariable hP).measureReal_one_div_le hα

end Projections

/-- The constant function `1` is an e-variable for every hypothesis `PSet`. -/
@[simp]
lemma isEVariableFor_one {Ω : Type*} [MeasurableSpace Ω] (PSet : Set (ProbabilityMeasure Ω)) :
    IsEVariableFor PSet 1 :=
  ⟨measurable_const, fun _ ↦ zero_le_one, fun P _ ↦ isEVariable_one (P : Measure Ω)⟩

/-- The identically zero function is an e-variable for every hypothesis `PSet`. -/
@[simp]
lemma isEVariableFor_zero {Ω : Type*} [MeasurableSpace Ω] (PSet : Set (ProbabilityMeasure Ω)) :
    IsEVariableFor PSet 0 :=
  ⟨measurable_const, fun _ ↦ le_rfl, fun P _ ↦ isEVariable_zero (P : Measure Ω)⟩

/-- Antitonicity of `IsEVariableFor` in the hypothesis set. -/
theorem isEVariableFor_anti {Ω : Type*} [MeasurableSpace Ω]
    {PSet₁ PSet₂ : Set (ProbabilityMeasure Ω)} (hsub : PSet₁ ⊆ PSet₂) {E : Ω → ℝ}
    (h : IsEVariableFor PSet₂ E) : IsEVariableFor PSet₁ E :=
  ⟨h.measurable, h.nonneg, fun _ hP ↦ h.isEVariable (hsub hP)⟩

/-- `E` is an e-variable for `PSet₁ ∪ PSet₂` iff it is an e-variable for both `PSet₁` and
`PSet₂`. -/
theorem isEVariableFor_union {Ω : Type*} [MeasurableSpace Ω]
    (PSet₁ PSet₂ : Set (ProbabilityMeasure Ω)) (E : Ω → ℝ) :
    IsEVariableFor (PSet₁ ∪ PSet₂) E ↔ IsEVariableFor PSet₁ E ∧ IsEVariableFor PSet₂ E :=
  ⟨fun h ↦ ⟨isEVariableFor_anti Set.subset_union_left h,
      isEVariableFor_anti Set.subset_union_right h⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁.measurable, h₁.nonneg, fun _ hP ↦
      hP.elim (fun h1 ↦ h₁.isEVariable h1) (fun h2 ↦ h₂.isEVariable h2)⟩⟩

/-- `E` is an e-variable for a nonempty indexed union of hypotheses iff it is an e-variable for
each component hypothesis. -/
theorem isEVariableFor_iUnion {Ω ι : Type*} [MeasurableSpace Ω] [Nonempty ι]
    (PSet : ι → Set (ProbabilityMeasure Ω)) (E : Ω → ℝ) :
    IsEVariableFor (⋃ i, PSet i) E ↔ ∀ i, IsEVariableFor (PSet i) E := by
  refine ⟨fun h i ↦ isEVariableFor_anti (Set.subset_iUnion PSet i) h, fun h ↦ ?_⟩
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨(h i₀).measurable, (h i₀).nonneg, fun P hP ↦ ?_⟩
  rcases Set.mem_iUnion.mp hP with ⟨i, hi⟩
  exact (h i).isEVariable hi

/-- `E` is an e-variable for a nonempty bounded union `⋃ i ∈ s, PSet i` iff it is an e-variable
for each `PSet i` with `i ∈ s`. -/
theorem isEVariableFor_biUnion {Ω ι : Type*} [MeasurableSpace Ω] {s : Set ι} (hs : s.Nonempty)
    (PSet : ι → Set (ProbabilityMeasure Ω)) (E : Ω → ℝ) :
    IsEVariableFor (⋃ i ∈ s, PSet i) E ↔ ∀ i ∈ s, IsEVariableFor (PSet i) E := by
  refine ⟨fun h i hi ↦ isEVariableFor_anti (Set.subset_biUnion_of_mem hi) h, fun h ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hs
  refine ⟨(h i₀ hi₀).measurable, (h i₀ hi₀).nonneg, fun P hP ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp hP with ⟨i, hi, hPi⟩
  exact (h i hi).isEVariable hPi

/-- Characterization of `IsEVariableFor` using Lebesgue integrals
`∫⁻ x, ENNReal.ofReal (E x) ∂P`. -/
theorem isEVariableFor_iff_lintegral_le_one {Ω : Type*} [MeasurableSpace Ω]
    {PSet : Set (ProbabilityMeasure Ω)} {E : Ω → ℝ} :
    IsEVariableFor PSet E ↔
      Measurable E ∧ (∀ x, 0 ≤ E x) ∧
        ∀ P ∈ PSet, ∫⁻ x, ENNReal.ofReal (E x) ∂(P : Measure Ω) ≤ 1 := by
  refine ⟨fun h ↦ ⟨h.measurable, h.nonneg, fun P hP ↦ ?_⟩,
    fun ⟨hm, hnn, hlin⟩ ↦ ⟨hm, hnn, fun P hP ↦ ?_⟩⟩
  · have hE := h.isEVariable hP
    rw [← ofReal_integral_eq_lintegral_ofReal hE.integrable hE.ae_nonneg, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hE.integral_le_one
  · have hne : ∫⁻ x, ENNReal.ofReal (E x) ∂(P : Measure Ω) ≠ ⊤ :=
      ((hlin P hP).trans_lt ENNReal.one_lt_top).ne
    have hint : Integrable E (P : Measure Ω) :=
      (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
        (Eventually.of_forall hnn)).mp hne
    have hae : 0 ≤ᵐ[(P : Measure Ω)] E := Eventually.of_forall hnn
    refine ⟨hint, hae, (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp ?_⟩
    rw [ofReal_integral_eq_lintegral_ofReal hint hae, ENNReal.ofReal_one]
    exact hlin P hP

end EVariableFor

/-! ### Absolute continuity assumption and failure of domination for mean hypotheses -/

section AbsoluteContinuity

/-- The absolute continuity (AC) assumption for a pair `(PSet, QSet)`: there exists a single
$\sigma$-finite dominating reference measure `ρ` such that every `P ∈ PSet` and every `Q ∈ QSet`
is absolutely continuous with respect to `ρ`. -/
def IsDominatedPair {Ω : Type*} [MeasurableSpace Ω]
    (PSet QSet : Set (ProbabilityMeasure Ω)) : Prop :=
  ∃ ρ : Measure Ω, SigmaFinite ρ ∧
    (∀ P ∈ PSet, (P : Measure Ω) ≪ ρ) ∧ (∀ Q ∈ QSet, (Q : Measure Ω) ≪ ρ)

/-- Definitional expansion of `IsDominatedPair`. -/
lemma isDominatedPair_def {Ω : Type*} [MeasurableSpace Ω]
    (PSet QSet : Set (ProbabilityMeasure Ω)) :
    IsDominatedPair PSet QSet =
      (∃ ρ : Measure Ω, SigmaFinite ρ ∧
        (∀ P ∈ PSet, (P : Measure Ω) ≪ ρ) ∧ (∀ Q ∈ QSet, (Q : Measure Ω) ≪ ρ)) :=
  rfl

/-- Characterization of `IsDominatedPair`. -/
lemma isDominatedPair_iff {Ω : Type*} [MeasurableSpace Ω]
    {PSet QSet : Set (ProbabilityMeasure Ω)} :
    IsDominatedPair PSet QSet ↔
      ∃ ρ : Measure Ω, SigmaFinite ρ ∧
        (∀ P ∈ PSet, (P : Measure Ω) ≪ ρ) ∧ (∀ Q ∈ QSet, (Q : Measure Ω) ≪ ρ) :=
  Iff.rfl

/-- `IsDominatedPair` is antitone in both hypothesis sets. -/
theorem IsDominatedPair.anti {Ω : Type*} [MeasurableSpace Ω]
    {PSet₁ PSet₂ QSet₁ QSet₂ : Set (ProbabilityMeasure Ω)}
    (hP : PSet₁ ⊆ PSet₂) (hQ : QSet₁ ⊆ QSet₂) (h : IsDominatedPair PSet₂ QSet₂) :
    IsDominatedPair PSet₁ QSet₁ := by
  obtain ⟨ρ, hρ, hPρ, hQρ⟩ := h
  exact ⟨ρ, hρ, fun P hPm ↦ hPρ P (hP hPm), fun Q hQm ↦ hQρ Q (hQ hQm)⟩

/-- Symmetry of `IsDominatedPair`. -/
theorem IsDominatedPair.symm {Ω : Type*} [MeasurableSpace Ω]
    {PSet QSet : Set (ProbabilityMeasure Ω)} (h : IsDominatedPair PSet QSet) :
    IsDominatedPair QSet PSet := by
  obtain ⟨ρ, hρ, hPρ, hQρ⟩ := h
  exact ⟨ρ, hρ, hQρ, hPρ⟩

/-- The Dirac measure at `μ₀ ∈ [a, b]` lies in `pointMeanHyp a b μ₀`. -/
theorem diracIcc_mem_pointMeanHyp {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Icc a b) :
    diracIcc ⟨μ₀, hμ₀⟩ ∈ pointMeanHyp a b μ₀ := by
  simp

/-- The symmetric uniform measure on `[μ₀ - r, μ₀ + r] ⊆ [a, b]` (`0 < r`) lies in
`pointMeanHyp a b μ₀`. -/
theorem uniformSubIcc_symm_mem_pointMeanHyp {a b μ₀ r : ℝ} (hr : 0 < r)
    (hlo : a ≤ μ₀ - r) (hhi : μ₀ + r ≤ b) :
    uniformSubIcc hlo (by linarith) hhi ∈ pointMeanHyp a b μ₀ := by
  rw [mem_pointMeanHyp_iff, probMean_uniformSubIcc]
  ring

/-- Any convex mixture of two measures in `pointMeanHyp a b μ₀` lies in `pointMeanHyp a b μ₀`. -/
theorem mixProbMeas_mem_pointMeanHyp {a b μ₀ : ℝ} {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    {P Q : ProbabilityMeasure (Set.Icc a b)}
    (hP : P ∈ pointMeanHyp a b μ₀) (hQ : Q ∈ pointMeanHyp a b μ₀) :
    mixProbMeas w hw P Q ∈ pointMeanHyp a b μ₀ := by
  rw [mem_pointMeanHyp_iff, probMean_mixProbMeas, mem_pointMeanHyp_iff.mp hP,
    mem_pointMeanHyp_iff.mp hQ]
  ring

private lemma exists_pointMeanHyp_singleton_pos {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (x : Set.Icc a b) :
    ∃ P ∈ pointMeanHyp a b μ₀, 0 < (P : Measure (Set.Icc a b)) {x} := by
  have hab : a ≤ b := (hμ₀.1.trans hμ₀.2).le
  rcases lt_trichotomy (x : ℝ) μ₀ with hlt | heq | hgt
  · have hden : 0 < b - (x : ℝ) := sub_pos.mpr (hlt.trans hμ₀.2)
    let w : ℝ := (b - μ₀) / (b - (x : ℝ))
    have hw0 : 0 < w := div_pos (sub_pos.mpr hμ₀.2) hden
    have hw1 : w < 1 := (div_lt_one hden).mpr (by linarith)
    have hw : w ∈ Set.Icc (0 : ℝ) 1 := ⟨hw0.le, hw1.le⟩
    refine ⟨twoPointIcc w hw x ⟨b, right_mem_Icc.mpr hab⟩, ?_, ?_⟩
    · rw [mem_pointMeanHyp_iff, probMean_twoPointIcc]
      change w * (x : ℝ) + (1 - w) * b = μ₀
      have hne : b - (x : ℝ) ≠ 0 := hden.ne'
      dsimp only [w]
      field_simp [hne]
      ring
    · rw [toMeasure_twoPointIcc]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_singleton x), mul_one]
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hw0) le_self_add
  · refine ⟨diracIcc x, ?_, measure_singleton_diracIcc_pos x⟩
    simp [heq]
  · have hden : 0 < (x : ℝ) - a := sub_pos.mpr (hμ₀.1.trans hgt)
    let w : ℝ := ((x : ℝ) - μ₀) / ((x : ℝ) - a)
    have hw0 : 0 < w := div_pos (sub_pos.mpr hgt) hden
    have hw1 : w < 1 := (div_lt_one hden).mpr (by linarith [hμ₀.1])
    have hw : w ∈ Set.Icc (0 : ℝ) 1 := ⟨hw0.le, hw1.le⟩
    refine ⟨twoPointIcc w hw ⟨a, left_mem_Icc.mpr hab⟩ x, ?_, ?_⟩
    · rw [mem_pointMeanHyp_iff, probMean_twoPointIcc]
      change w * a + (1 - w) * (x : ℝ) = μ₀
      have hne : (x : ℝ) - a ≠ 0 := hden.ne'
      dsimp only [w]
      field_simp [hne]
      ring
    · rw [toMeasure_twoPointIcc]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_singleton x), mul_one]
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (sub_pos.mpr hw1)) le_add_self

/-- Failure of the AC assumption for `pointMeanHyp a b μ₀` whenever `μ₀ ∈ Set.Ioo a b`:
no σ-finite measure dominates all measures on `[a, b]` with mean `μ₀`. -/
theorem not_isDominatedPair_pointMeanHyp {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (QSet : Set (ProbabilityMeasure (Set.Icc a b))) :
    ¬ IsDominatedPair (pointMeanHyp a b μ₀) QSet := by
  rintro ⟨ρ, _, hPρ, _⟩
  have hcnt : Set.Countable {x : Set.Icc a b | 0 < ρ {x}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion measurableSet_singleton
      (fun _ _ hne ↦ Set.disjoint_singleton.mpr hne)
  have huniv : {x : Set.Icc a b | 0 < ρ {x}} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨P, hP, hpos⟩ := exists_pointMeanHyp_singleton_pos hμ₀ x
    exact pos_iff_ne_zero.mpr fun h0 ↦ hpos.ne' (hPρ P hP h0)
  rw [huniv, Set.countable_univ_iff] at hcnt
  have hIcc : (Set.Icc a b).Countable := Set.countable_coe_iff.mp hcnt
  have hle : b ≤ a := Cardinal.Real.Icc_countable_iff.mp hIcc
  linarith [hμ₀.1, hμ₀.2]

/-- Failure of the AC assumption for `leMeanHyp a b μ₀` whenever `μ₀ ∈ Set.Ioo a b`. -/
theorem not_isDominatedPair_leMeanHyp {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (QSet : Set (ProbabilityMeasure (Set.Icc a b))) :
    ¬ IsDominatedPair (leMeanHyp a b μ₀) QSet :=
  fun h ↦ not_isDominatedPair_pointMeanHyp hμ₀ QSet
    (h.anti (pointMeanHyp_subset_leMeanHyp a b μ₀) Subset.rfl)

/-- Failure of the AC assumption for `geMeanHyp a b μ₀` whenever `μ₀ ∈ Set.Ioo a b`. -/
theorem not_isDominatedPair_geMeanHyp {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (QSet : Set (ProbabilityMeasure (Set.Icc a b))) :
    ¬ IsDominatedPair (geMeanHyp a b μ₀) QSet :=
  fun h ↦ not_isDominatedPair_pointMeanHyp hμ₀ QSet
    (h.anti (pointMeanHyp_subset_geMeanHyp a b μ₀) Subset.rfl)

end AbsoluteContinuity

end Papers.arxiv_2601_11347
