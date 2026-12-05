module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar,
   "Classifier-Based Nonparametric Sequential Hypothesis Testing", arXiv:2603.20135 (v1),
   https://arxiv.org/abs/2603.20135v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.InformationBound
public import Papers.arxiv_2603_20135.ErrataAndWitnesses
public import Papers.arxiv_2603_20135.MinimaxLowerBound
public import Papers.arxiv_2603_20135.OfflineTraining
public import Papers.arxiv_2603_20135.RoundIdentification
public import Papers.arxiv_2603_20135.SequentialTest

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.Statistics.CoinBetting.BinaryInverse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Intended-Domain Non-Vacuity Witnesses for Minimax and Offline Sample Bounds

Joint intended-domain non-vacuity witnesses for the minimax tail-error lower bound over
`distinguishableSet 𝒢` (Section 3.2.2, Theorem 3.12) and the offline ERM / permutation-invariant
sample-complexity theorems (Section 3.2.1, Propositions 3.9 and 3.10) — including both finite
permutation-closed classes and the uncountable real-threshold VC-1 class `realThresholdClass` on `ℝ`
satisfying `IsCountablyApproximatedClass` — from Chia-Yu Hsu and Shubhanshu Shekhar,
*Classifier-Based Nonparametric Sequential Hypothesis Testing* (`arXiv:2603.20135v1`), proved under
standard Lean axioms.

## Main declarations

* Two-environment minimax capacity-limit witness on `Fin 4` with `L = 2`:
  `minimaxWitnessClassifierZero`, `minimaxWitnessClassifierOne`, `minimaxWitnessClass`,
  `isSeparableClassifier_minimaxWitnessClassifierZero_of_mem_distinguishableSet`,
  `uniformlyAchievableTests_minimaxWitnessClass_nonempty`, `minimaxWitnessTupleZero`,
  `minimaxWitnessTupleOne`, `minimaxWitnessFamily`, `hasClassifierCapacityLimit_minimaxWitness`,
  `exists_minimaxTailError_distinguishableSet_witness`.
* Offline ERM attainability (including uncountable `realThresholdClass` on `ℝ`) and finite-sample
  `(α, 1 - β)` sample-size lower bound witnesses:
  `Papers.arxiv_2603_20135.prop33PermClass`,
  `Papers.arxiv_2603_20135.hasVCDimLe_labelPreimageFamily_prop33PermClass`,
  `Papers.arxiv_2603_20135.exists_erm_separable_of_explicit_vc_sample_bound_witness`,
  `Papers.arxiv_2603_20135.realThresholdClassifier`,
  `Papers.arxiv_2603_20135.realThresholdClass`,
  `Papers.arxiv_2603_20135.not_countable_realThresholdClass`,
  `Papers.arxiv_2603_20135.isCountablyApproximatedClass_realThresholdClass`,
  `Papers.arxiv_2603_20135.hasVCDimLe_labelPreimageFamily_realThresholdClass`,
  `Papers.arxiv_2603_20135.exists_uncountable_realThresholdClass_erm_witness`,
  `Papers.arxiv_2603_20135.exists_erm_and_sample_lower_bound_witness`.

## Source correspondence

* Section 3.2.1, Propositions 3.9 and 3.10 and Section 3.2.2, Assumption 3.11 and Theorem 3.12.

## Formalization Notes

None (source-errata counterexamples reside in `Papers/arxiv_2603_20135/ErrataAndWitnesses.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2603_20135

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 5. Intended-domain joint non-vacuity witnesses -/

section NonVacuityWitnesses

private lemma klDiv_fintype_eq_ofReal_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h0 : ∀ x : α, ν.real {x} = 0 → μ.real {x} = 0) :
    klDiv μ ν = ENNReal.ofReal (∑ x : α, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) := by
  have hac : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hνx : ν {x} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hs
    exact ((ENNReal.toReal_eq_zero_iff _).mp (h0 x (by simp [measureReal_def, hνx]))).resolve_right
      (measure_ne_top _ _)
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun x _ ↦ ?_)
  by_cases hνr : ν.real {x} = 0
  · simp [h0 x hνr]
  · have hνx : ν {x} ≠ 0 := fun h ↦ hνr (by simp [measureReal_def, h])
    simp only [smul_eq_mul]
    rw [Measure.llr_eq_log_real_div_real_singleton μ ν x hνx (measure_ne_top ν _)]

/-- Three-class classifier `g₀ : Fin 4 → Fin 3 := ![0, 0, 1, 2]` merging `{0, 1}`. -/
def minimaxWitnessClassifierZero : Fin 4 → Fin 3 := ![0, 0, 1, 2]
theorem minimaxWitnessClassifierZero_def : minimaxWitnessClassifierZero = ![0, 0, 1, 2] := rfl

/-- Binary-collapsing classifier `g₁ : Fin 4 → Fin 3 := ![0, 1, 1, 1]` merging `{1, 2, 3}`. -/
def minimaxWitnessClassifierOne : Fin 4 → Fin 3 := ![0, 1, 1, 1]
theorem minimaxWitnessClassifierOne_def : minimaxWitnessClassifierOne = ![0, 1, 1, 1] := rfl

/-- Two-classifier hypothesis class `{g₀, g₁}` on `Fin 4 → Fin 3`. -/
def minimaxWitnessClass : Set (Fin 4 → Fin 3) :=
  {minimaxWitnessClassifierZero, minimaxWitnessClassifierOne}
theorem minimaxWitnessClass_def :
    minimaxWitnessClass = {minimaxWitnessClassifierZero, minimaxWitnessClassifierOne} := rfl

/-- Because `minimaxWitnessClassifierOne` never outputs label `2`, every tuple in
`distinguishableSet minimaxWitnessClass` admits `minimaxWitnessClassifierZero` as separable. -/
theorem isSeparableClassifier_minimaxWitnessClassifierZero_of_mem_distinguishableSet
    {Q : Fin 3 → Measure (Fin 4)} (hQ : Q ∈ distinguishableSet minimaxWitnessClass) :
    IsSeparableClassifier Q minimaxWitnessClassifierZero := by
  obtain ⟨_, g, hg_mem, _, hg_sep⟩ := mem_distinguishableSet_iff.mp hQ
  rcases hg_mem with rfl | rfl; · exact hg_sep
  exfalso; have hlt := isSeparableClassifier_iff.mp hg_sep 2 0 (by decide)
  have h22 : confusionProb Q minimaxWitnessClassifierOne 2 2 = 0 := by
    rw [confusionProb_def, show {x : Fin 4 | minimaxWitnessClassifierOne x = 2} = ∅ by
      ext x; fin_cases x <;> decide, measureReal_empty]
  linarith [confusionProb_nonneg Q minimaxWitnessClassifierOne 2 0]

/-- For every training sample size `N` and level `α ∈ (0, 1)`, the uniformly achievable policy
class `uniformlyAchievableTests (N := N) minimaxWitnessClass (distinguishableSet ...) α` is
nonempty. -/
theorem uniformlyAchievableTests_minimaxWitnessClass_nonempty (N : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (uniformlyAchievableTests (N := N) minimaxWitnessClass
      (distinguishableSet minimaxWitnessClass) α).Nonempty := by
  let φ : (Fin 3 → Fin N → Fin 4) → Fin 4 → Fin 3 := fun _ ↦ minimaxWitnessClassifierZero
  have hφ : Measurable (fun p : (Fin 3 → Fin N → Fin 4) × Fin 4 ↦ φ p.1 p.2) :=
    (Measurable.of_discrete : Measurable minimaxWitnessClassifierZero).comp measurable_snd
  refine ⟨(φ, fun ω ↦ classifierStoppingTime (φ ω.1) α ω.2),
    mem_uniformlyAchievableTests_iff.mpr ⟨isClassifierSeqTest_classifierStoppingTime
      (fun _ ↦ Or.inl rfl) hφ α, fun Q hQ ↦ ?_⟩⟩
  have := (mem_distinguishableSet_iff.mp hQ).1
  exact isLevelAlphaPowerOne_classifierStoppingTime Q hφ
    (fun _ ↦ isSeparableClassifier_minimaxWitnessClassifierZero_of_mem_distinguishableSet hQ) hα

/-- Weighted discrete measure `∑ x : Fin 4, ENNReal.ofReal (w x) • Measure.dirac x` on `Fin 4`. -/
noncomputable def weightedFin4Measure (w : Fin 4 → ℝ) : Measure (Fin 4) :=
  ∑ x : Fin 4, ENNReal.ofReal (w x) • Measure.dirac x
theorem weightedFin4Measure_def (w : Fin 4 → ℝ) :
    weightedFin4Measure w = ∑ x : Fin 4, ENNReal.ofReal (w x) • Measure.dirac x := rfl

private lemma isProbabilityMeasure_weightedFin4Measure {w : Fin 4 → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hsum : w 0 + w 1 + w 2 + w 3 = 1) : IsProbabilityMeasure (weightedFin4Measure w) := by
  constructor
  simp only [weightedFin4Measure_def, Fin.sum_univ_four, add_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (hw 0) (hw 1), ← ENNReal.ofReal_add (add_nonneg (hw 0) (hw 1)) (hw 2),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (hw 0) (hw 1)) (hw 2)) (hw 3), hsum,
    ENNReal.ofReal_one]

private lemma weightedFin4Measure_real_singleton {w : Fin 4 → ℝ} (hw : ∀ x, 0 ≤ w x) (x : Fin 4) :
    (weightedFin4Measure w).real {x} = w x := by
  simp only [weightedFin4Measure_def, measureReal_def, Fin.sum_univ_four, add_apply, smul_apply,
    smul_eq_mul]
  fin_cases x <;> simp [ENNReal.toReal_ofReal (hw _)]

/-- First environment `P₀ : Fin 3 → Measure (Fin 4)` in the two-point minimax witness. -/
noncomputable def minimaxWitnessTupleZero : Fin 3 → Measure (Fin 4)
  | 0 => weightedFin4Measure ![3 / 10, 5 / 10, 1 / 10, 1 / 10]
  | 1 => weightedFin4Measure ![1 / 20, 1 / 20, 8 / 10, 1 / 10]
  | 2 => weightedFin4Measure ![1 / 10, 1 / 10, 1 / 10, 7 / 10]

@[simp] theorem minimaxWitnessTupleZero_zero :
    minimaxWitnessTupleZero 0 = weightedFin4Measure ![3 / 10, 5 / 10, 1 / 10, 1 / 10] := rfl
@[simp] theorem minimaxWitnessTupleZero_one :
    minimaxWitnessTupleZero 1 = weightedFin4Measure ![1 / 20, 1 / 20, 8 / 10, 1 / 10] := rfl
@[simp] theorem minimaxWitnessTupleZero_two :
    minimaxWitnessTupleZero 2 = weightedFin4Measure ![1 / 10, 1 / 10, 1 / 10, 7 / 10] := rfl

/-- Second environment `P₁ : Fin 3 → Measure (Fin 4)` in the two-point minimax witness. -/
noncomputable def minimaxWitnessTupleOne : Fin 3 → Measure (Fin 4)
  | 0 => weightedFin4Measure ![15 / 20, 1 / 20, 2 / 20, 2 / 20]
  | 1 => weightedFin4Measure ![1 / 100, 34 / 100, 55 / 100, 10 / 100]
  | 2 => weightedFin4Measure ![1 / 10, 1 / 10, 1 / 10, 7 / 10]

@[simp] theorem minimaxWitnessTupleOne_zero :
    minimaxWitnessTupleOne 0 = weightedFin4Measure ![15 / 20, 1 / 20, 2 / 20, 2 / 20] := rfl
@[simp] theorem minimaxWitnessTupleOne_one :
    minimaxWitnessTupleOne 1 = weightedFin4Measure ![1 / 100, 34 / 100, 55 / 100, 10 / 100] := rfl
@[simp] theorem minimaxWitnessTupleOne_two :
    minimaxWitnessTupleOne 2 = weightedFin4Measure ![1 / 10, 1 / 10, 1 / 10, 7 / 10] := rfl

/-- Parameterized family `ν ↦ P_ν` interpolating `minimaxWitnessTupleZero` (`ν ≤ 1 / 2`) and
`minimaxWitnessTupleOne` (`ν > 1 / 2`). -/
noncomputable def minimaxWitnessFamily (ν : ℝ) : Fin 3 → Measure (Fin 4) :=
  if ν ≤ 1 / 2 then minimaxWitnessTupleZero else minimaxWitnessTupleOne
theorem minimaxWitnessFamily_def (ν : ℝ) : minimaxWitnessFamily ν =
    (if ν ≤ 1 / 2 then minimaxWitnessTupleZero else minimaxWitnessTupleOne) := rfl

instance instIsProbabilityMeasureMinimaxWitnessTupleZero (θ : Fin 3) :
    IsProbabilityMeasure (minimaxWitnessTupleZero θ) := by
  fin_cases θ <;> exact isProbabilityMeasure_weightedFin4Measure
    (fun x ↦ by fin_cases x <;> norm_num) (by norm_num)

instance instIsProbabilityMeasureMinimaxWitnessTupleOne (θ : Fin 3) :
    IsProbabilityMeasure (minimaxWitnessTupleOne θ) := by
  fin_cases θ <;> exact isProbabilityMeasure_weightedFin4Measure
    (fun x ↦ by fin_cases x <;> norm_num) (by norm_num)

private lemma confusionProb_fin4_eq_sum (Q : Fin 3 → Measure (Fin 4))
    (g : Fin 4 → Fin 3) (θ m : Fin 3) [IsFiniteMeasure (Q θ)] :
    confusionProb Q g θ m = ∑ x : Fin 4, if g x = m then (Q θ).real {x} else 0 := by
  rw [confusionProb_def, ← Set.Finite.coe_toFinset (Set.toFinite {x : Fin 4 | g x = m}),
    measureReal_def, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top (Q θ) _]
  simp_rw [← measureReal_def]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl

private lemma confusionProb_witness_eval :
    (∀ m, confusionProb minimaxWitnessTupleZero minimaxWitnessClassifierZero 0 m =
      ![8 / 10, 1 / 10, 1 / 10] m) ∧
    (∀ m, confusionProb minimaxWitnessTupleZero minimaxWitnessClassifierZero 1 m =
      ![1 / 10, 8 / 10, 1 / 10] m) ∧
    (∀ m, confusionProb minimaxWitnessTupleZero minimaxWitnessClassifierZero 2 m =
      ![2 / 10, 1 / 10, 7 / 10] m) ∧
    (∀ m, confusionProb minimaxWitnessTupleZero minimaxWitnessClassifierOne 0 m =
      ![3 / 10, 7 / 10, 0] m) ∧
    (∀ m, confusionProb minimaxWitnessTupleZero minimaxWitnessClassifierOne 1 m =
      ![1 / 20, 19 / 20, 0] m) ∧
    (∀ m, confusionProb minimaxWitnessTupleOne minimaxWitnessClassifierZero 0 m =
      ![8 / 10, 1 / 10, 1 / 10] m) ∧
    (∀ m, confusionProb minimaxWitnessTupleOne minimaxWitnessClassifierZero 1 m =
      ![35 / 100, 55 / 100, 10 / 100] m) ∧
    (∀ m, confusionProb minimaxWitnessTupleOne minimaxWitnessClassifierZero 2 m =
      ![2 / 10, 1 / 10, 7 / 10] m) ∧
    (∀ m, confusionProb minimaxWitnessTupleOne minimaxWitnessClassifierOne 0 m =
      ![75 / 100, 25 / 100, 0] m) ∧
    (∀ m, confusionProb minimaxWitnessTupleOne minimaxWitnessClassifierOne 1 m =
      ![1 / 100, 99 / 100, 0] m) := by
  have hr (w : Fin 4 → ℝ) (hw : ∀ y, 0 ≤ w y) (x : Fin 4) :
      (weightedFin4Measure w).real {x} = w x := weightedFin4Measure_real_singleton hw x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    { intro m
      rw [confusionProb_fin4_eq_sum, Fin.sum_univ_four]
      simp only [minimaxWitnessTupleZero_zero, minimaxWitnessTupleZero_one,
        minimaxWitnessTupleZero_two, minimaxWitnessTupleOne_zero, minimaxWitnessTupleOne_one,
        minimaxWitnessTupleOne_two, minimaxWitnessClassifierZero_def,
        minimaxWitnessClassifierOne_def]
      repeat rw [hr _ (fun y ↦ by fin_cases y <;> norm_num)]
      fin_cases m <;> simp <;> norm_num }

/-- `minimaxWitnessTupleZero` belongs to `distinguishableSet minimaxWitnessClass`. -/
theorem minimaxWitnessTupleZero_mem_distinguishableSet :
    minimaxWitnessTupleZero ∈ distinguishableSet minimaxWitnessClass := by
  obtain ⟨h0, h1, h2, _⟩ := confusionProb_witness_eval
  refine ⟨instIsProbabilityMeasureMinimaxWitnessTupleZero, minimaxWitnessClassifierZero,
    Or.inl rfl, Measurable.of_discrete, isSeparableClassifier_iff.mpr fun θ m hm ↦ ?_⟩
  fin_cases θ <;> fin_cases m <;> simp_all <;> norm_num

/-- `minimaxWitnessTupleOne` belongs to `distinguishableSet minimaxWitnessClass`. -/
theorem minimaxWitnessTupleOne_mem_distinguishableSet :
    minimaxWitnessTupleOne ∈ distinguishableSet minimaxWitnessClass := by
  obtain ⟨_, _, _, _, _, h0, h1, h2, _⟩ := confusionProb_witness_eval
  refine ⟨instIsProbabilityMeasureMinimaxWitnessTupleOne, minimaxWitnessClassifierZero,
    Or.inl rfl, Measurable.of_discrete, isSeparableClassifier_iff.mpr fun θ m hm ↦ ?_⟩
  fin_cases θ <;> fin_cases m <;> simp_all <;> norm_num

private lemma witness_raw_klDiv_ne_top :
    (∀ i : Fin 3, klDiv (minimaxWitnessTupleZero i) (minimaxWitnessTupleOne i) ≠ ⊤) ∧
      klDiv (minimaxWitnessTupleZero 0) (minimaxWitnessTupleZero 1) ≠ ⊤ ∧
      klDiv (minimaxWitnessTupleOne 0) (minimaxWitnessTupleOne 1) ≠ ⊤ := by
  have hw (w : Fin 4 → ℝ) (hw0 : ∀ y, 0 ≤ w y) (hwpos : ∀ y, 0 < w y) (x : Fin 4) :
      0 < (weightedFin4Measure w).real {x} := by
    rw [weightedFin4Measure_real_singleton hw0]; exact hwpos x
  have hpos0 (i : Fin 3) (x : Fin 4) : 0 < (minimaxWitnessTupleZero i).real {x} := by
    fin_cases i <;> exact hw _ (fun y ↦ by fin_cases y <;> norm_num)
      (fun y ↦ by fin_cases y <;> norm_num) x
  have hpos1 (i : Fin 3) (x : Fin 4) : 0 < (minimaxWitnessTupleOne i).real {x} := by
    fin_cases i <;> exact hw _ (fun y ↦ by fin_cases y <;> norm_num)
      (fun y ↦ by fin_cases y <;> norm_num) x
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · rw [klDiv_fintype_eq_ofReal_sum _ _ (fun x hx ↦ absurd hx (hpos1 i x).ne')]
    exact ENNReal.ofReal_ne_top
  · rw [klDiv_fintype_eq_ofReal_sum _ _ (fun x hx ↦ absurd hx (hpos0 1 x).ne')]
    exact ENNReal.ofReal_ne_top
  · rw [klDiv_fintype_eq_ofReal_sum _ _ (fun x hx ↦ absurd hx (hpos1 1 x).ne')]
    exact ENNReal.ofReal_ne_top

/-- On `minimaxWitnessClass = {g₀, g₁}`, the two environments `minimaxWitnessTupleZero` and
`minimaxWitnessTupleOne` satisfy `HasClassifierCapacityLimit` at `θ = 1` with `B = 1 / 2`. -/
theorem hasClassifierCapacityLimit_minimaxWitness :
    HasClassifierCapacityLimit minimaxWitnessClass minimaxWitnessTupleZero
      minimaxWitnessTupleOne 1 (1 / 2) := by
  obtain ⟨hp0_g0_0, hp0_g0_1, _, hp0_g1_0, hp0_g1_1, hp1_g0_0, hp1_g0_1, _, hp1_g1_0, hp1_g1_1⟩ :=
    confusionProb_witness_eval
  obtain ⟨_, hkl0_fin, hkl1_fin⟩ := witness_raw_klDiv_ne_top
  have h𝒢_meas : ∀ g ∈ minimaxWitnessClass, Measurable g := fun _ _ ↦ Measurable.of_discrete
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 70 / 100 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hcm (Q : Fin 3 → Measure (Fin 4)) (g : Fin 4 → Fin 3) (θ m : Fin 3) :
      (confusionMeasure Q g θ).real {m} = confusionProb Q g θ m :=
    confusionMeasure_real_singleton Q Measurable.of_discrete θ m
  have hP0_g0 : (144 / 100 : ℝ) ≤ (klDiv (confusionMeasure minimaxWitnessTupleZero
      minimaxWitnessClassifierZero 0)
      (confusionMeasure minimaxWitnessTupleZero minimaxWitnessClassifierZero 1)).toReal := by
    rw [klDiv_fintype_eq_ofReal_sum _ _ fun m hm ↦ by
      rw [hcm, hp0_g0_1] at hm; fin_cases m <;> norm_num at hm, Fin.sum_univ_three]
    simp only [hcm, hp0_g0_0, hp0_g0_1]
    have hlog8 : Real.log ((8 / 10 : ℝ) / (1 / 10)) = 3 * Real.log 2 := by
      rw [show (8 / 10 : ℝ) / (1 / 10) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have hlog18 : Real.log ((1 / 10 : ℝ) / (8 / 10)) = -3 * Real.log 2 := by
      rw [show (1 / 10 : ℝ) / (8 / 10) = (2 ^ 3 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      norm_num
    refine (ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 144 / 100)).symm.trans_le
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal ?_))
    dsimp; rw [hlog8, hlog18, div_self (by norm_num : (1 / 10 : ℝ) ≠ 0), Real.log_one]; linarith
  have hP0_g1 : (klDiv (confusionMeasure minimaxWitnessTupleZero minimaxWitnessClassifierOne 0)
      (confusionMeasure minimaxWitnessTupleZero minimaxWitnessClassifierOne 1)).toReal ≤
        63 / 100 := by
    rw [klDiv_fintype_eq_ofReal_sum _ _ fun m hm ↦ by
      rw [hcm, hp0_g1_1] at hm; rw [hcm, hp0_g1_0]; fin_cases m <;> simp_all, Fin.sum_univ_three]
    simp only [hcm, hp0_g1_0, hp0_g1_1]
    have hlog6 : Real.log ((3 / 10 : ℝ) / (1 / 20)) < 21 / 10 := by
      have h := Real.log_lt_log (by norm_num) (by norm_num : (3 / 10 : ℝ) / (1 / 20) < 2 ^ 3)
      rw [Real.log_pow] at h; norm_num at h; linarith
    have hlog14 : Real.log ((7 / 10 : ℝ) / (19 / 20)) ≤ 0 :=
      Real.log_nonpos (by norm_num) (by norm_num)
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal ?_)).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
    dsimp; linarith
  have hP1_g0 : (klDiv (confusionMeasure minimaxWitnessTupleOne minimaxWitnessClassifierZero 0)
      (confusionMeasure minimaxWitnessTupleOne minimaxWitnessClassifierZero 1)).toReal ≤
        103 / 100 := by
    rw [klDiv_fintype_eq_ofReal_sum _ _ fun m hm ↦ by
      rw [hcm, hp1_g0_1] at hm; fin_cases m <;> norm_num at hm, Fin.sum_univ_three]
    simp only [hcm, hp1_g0_0, hp1_g0_1]
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (8 / 10) / (35 / 100))
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 / 10) / (55 / 100))
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal ?_)).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
    dsimp; rw [show (1 / 10 : ℝ) / (10 / 100) = 1 by norm_num, Real.log_one]; linarith
  have hP1_g1 : (275 / 100 : ℝ) ≤ (klDiv (confusionMeasure minimaxWitnessTupleOne
      minimaxWitnessClassifierOne 0)
      (confusionMeasure minimaxWitnessTupleOne minimaxWitnessClassifierOne 1)).toReal := by
    rw [klDiv_fintype_eq_ofReal_sum _ _ fun m hm ↦ by
      rw [hcm, hp1_g1_1] at hm; rw [hcm, hp1_g1_0]; fin_cases m <;> simp_all, Fin.sum_univ_three]
    simp only [hcm, hp1_g1_0, hp1_g1_1]
    have hlog75 : 6 * Real.log 2 < Real.log ((75 / 100 : ℝ) / (1 / 100)) := by
      have h := Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) ^ 6 < 75)
      rw [Real.log_pow] at h; norm_num at h
      simpa only [show (75 / 100 : ℝ) / (1 / 100) = 75 by norm_num] using h
    have hlog25 : -2 * Real.log 2 < Real.log ((25 / 100 : ℝ) / (99 / 100)) := by
      have h := Real.log_lt_log (by norm_num)
        (by norm_num : ((2 : ℝ) ^ 2)⁻¹ < (25 / 100) / (99 / 100))
      rw [Real.log_inv, Real.log_pow] at h; norm_num at h; linarith
    refine (ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 275 / 100)).symm.trans_le
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal ?_))
    dsimp; linarith
  have hsub0 (g : Fin 4 → Fin 3) :
      classifierKLSuboptimality minimaxWitnessClass minimaxWitnessTupleZero 1 g =
        optimalClassifierKL minimaxWitnessClass minimaxWitnessTupleZero 1 -
          (klDiv (confusionMeasure minimaxWitnessTupleZero g 0)
            (confusionMeasure minimaxWitnessTupleZero g 1)).toReal :=
    classifierKLSuboptimality_def _ _ _ _
  have hsub1 (g : Fin 4 → Fin 3) :
      classifierKLSuboptimality minimaxWitnessClass minimaxWitnessTupleOne 1 g =
        optimalClassifierKL minimaxWitnessClass minimaxWitnessTupleOne 1 -
          (klDiv (confusionMeasure minimaxWitnessTupleOne g 0)
            (confusionMeasure minimaxWitnessTupleOne g 1)).toReal :=
    classifierKLSuboptimality_def _ _ _ _
  have hopt0 : (144 / 100 : ℝ) ≤
      optimalClassifierKL minimaxWitnessClass minimaxWitnessTupleZero 1 :=
    hP0_g0.trans (toReal_klDiv_confusionMeasure_le_optimalClassifierKL h𝒢_meas hkl0_fin
      (Or.inl rfl : minimaxWitnessClassifierZero ∈ minimaxWitnessClass))
  have hmem1 : minimaxWitnessClassifierOne ∈ minimaxWitnessClass := Or.inr rfl
  have hopt1 : (275 / 100 : ℝ) ≤
      optimalClassifierKL minimaxWitnessClass minimaxWitnessTupleOne 1 :=
    hP1_g1.trans (toReal_klDiv_confusionMeasure_le_optimalClassifierKL h𝒢_meas hkl1_fin hmem1)
  rw [hasClassifierCapacityLimit_iff, twoPointCapacityGap_def]
  refine ⟨by norm_num, lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 3 / 5)
    (le_csInf ⟨_, minimaxWitnessClassifierZero, Or.inl rfl, rfl⟩ ?_)⟩
  rintro _ ⟨g, rfl | rfl, rfl⟩
  · have hnn := classifierKLSuboptimality_nonneg h𝒢_meas hkl0_fin
      (Or.inl rfl : minimaxWitnessClassifierZero ∈ minimaxWitnessClass)
    dsimp only; rw [hsub1 minimaxWitnessClassifierZero]; linarith
  · have hnn := classifierKLSuboptimality_nonneg h𝒢_meas hkl1_fin hmem1
    dsimp only; rw [hsub0 minimaxWitnessClassifierOne]; linarith

/-- Joint non-vacuity witness for `minimaxTailError_distinguishableSet_log_ge`: on `𝒳 = Fin 4`,
`L = 2`, and `minimaxWitnessClass`, every hypothesis of the minimax tail-error lower bound over
`distinguishableSet minimaxWitnessClass` holds simultaneously for all `N, n : ℕ` and
`α ∈ (0, 1)`. -/
theorem exists_minimaxTailError_distinguishableSet_witness (N n : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (𝒢 : Set (Fin 4 → Fin 3)) (P : ℝ → Fin 3 → Measure (Fin 4)) (M : ℝ) (θ : Fin 3),
      θ ≠ 0 ∧ (∀ g ∈ 𝒢, Measurable g) ∧ P 0 ∈ distinguishableSet 𝒢 ∧ P 1 ∈ distinguishableSet 𝒢 ∧
        (uniformlyAchievableTests (N := N) 𝒢 (distinguishableSet 𝒢) α).Nonempty ∧ 0 < M ∧
        (∀ i, klDiv (P 0 i) (P 1 i) ≠ ⊤ ∧ (klDiv (P 0 i) (P 1 i)).toReal ≤ M * (1 : ℝ) ^ 2) ∧
        klDiv (P 0 0) (P 0 θ) ≠ ⊤ ∧ klDiv (P 1 0) (P 1 θ) ≠ ⊤ ∧
        HasClassifierCapacityLimit 𝒢 (P 0) (P 1) θ (1 / 2) ∧
        0 < minimaxTailError (N := N) 𝒢 (distinguishableSet 𝒢) α θ n ∧
        -(1 / (1 - α)) * ((n : ℝ) *
          (max (klDiv (P 0 0) (P 0 θ)).toReal (klDiv (P 1 0) (P 1 θ)).toReal -
            ((1 / 2 : ℝ) / 4) * Real.exp (-(N : ℝ) * M * ((2 : ℝ) + 1) * (1 : ℝ) ^ 2)) +
              Real.log 2) ≤
          Real.log (minimaxTailError (N := N) 𝒢 (distinguishableSet 𝒢) α θ n) := by
  obtain ⟨hkl_env_fin, hkl0_fin, hkl1_fin⟩ := witness_raw_klDiv_ne_top
  let M : ℝ := (∑ i : Fin 3, (klDiv (minimaxWitnessTupleZero i)
    (minimaxWitnessTupleOne i)).toReal) + 1
  have hP0 : minimaxWitnessFamily 0 = minimaxWitnessTupleZero :=
    ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (0 : ℝ) ≤ 1 / 2) h
  have hP1 : minimaxWitnessFamily 1 = minimaxWitnessTupleOne :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) zero_lt_one
  have hkl_env : ∀ i : Fin 3, klDiv (minimaxWitnessFamily 0 i) (minimaxWitnessFamily 1 i) ≠ ⊤ ∧
      (klDiv (minimaxWitnessFamily 0 i) (minimaxWitnessFamily 1 i)).toReal ≤ M * (1 : ℝ) ^ 2 :=
    fun i ↦ by
      rw [hP0, hP1, one_pow, mul_one]
      have hsingle : (klDiv (minimaxWitnessTupleZero i) (minimaxWitnessTupleOne i)).toReal ≤
          ∑ j : Fin 3, (klDiv (minimaxWitnessTupleZero j) (minimaxWitnessTupleOne j)).toReal :=
        Finset.single_le_sum (f := fun j : Fin 3 ↦ (klDiv (minimaxWitnessTupleZero j)
          (minimaxWitnessTupleOne j)).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_univ i)
      exact ⟨hkl_env_fin i, hsingle.trans (by dsimp [M]; linarith)⟩
  have h𝒢_meas : ∀ g ∈ minimaxWitnessClass, Measurable g := fun _ _ ↦ Measurable.of_discrete
  have hmem0 : minimaxWitnessFamily 0 ∈ distinguishableSet minimaxWitnessClass :=
    hP0 ▸ minimaxWitnessTupleZero_mem_distinguishableSet
  have hmem1 : minimaxWitnessFamily 1 ∈ distinguishableSet minimaxWitnessClass :=
    hP1 ▸ minimaxWitnessTupleOne_mem_distinguishableSet
  have hne := uniformlyAchievableTests_minimaxWitnessClass_nonempty N hα
  have hcap : HasClassifierCapacityLimit minimaxWitnessClass (minimaxWitnessFamily 0)
      (minimaxWitnessFamily 1) 1 (1 / 2) := by
    rw [hP0, hP1]; exact hasClassifierCapacityLimit_minimaxWitness
  obtain ⟨hpos, hlog⟩ := minimaxTailError_distinguishableSet_log_ge (N := N) minimaxWitnessFamily
    (ν₀ := 0) (ν₁ := 1) (δ := 1) (M := M) (B := 1 / 2) (θ := 1) n h𝒢_meas hmem0 hmem1 hne hα
    hkl_env (hP0 ▸ hkl0_fin) (hP1 ▸ hkl1_fin) hcap
  exact ⟨minimaxWitnessClass, minimaxWitnessFamily, M, 1, by decide, h𝒢_meas, hmem0, hmem1, hne,
    hM_pos, hkl_env, hP0 ▸ hkl0_fin, hP1 ▸ hkl1_fin, hcap, hpos, hlog⟩

/-- Permutation-closed two-classifier family `{id, Equiv.swap 0 1}` on `Fin 2`. -/
def prop33PermClass : Set (Fin 2 → Fin 2) := {id, ⇑(Equiv.swap (0 : Fin 2) 1)}
theorem prop33PermClass_def : prop33PermClass = {id, ⇑(Equiv.swap (0 : Fin 2) 1)} := rfl

/-- Every binary preimage family of `prop33PermClass` on `Fin 2` has VC dimension at most `2`. -/
theorem hasVCDimLe_labelPreimageFamily_prop33PermClass (m : Fin 2) :
    HasVCDimLe (labelPreimageFamily prop33PermClass m) 2 :=
  hasVCDimLe_iff.mpr fun S hS _ ↦ by have := S.card_le_univ; simp at this; omega

/-- Joint non-vacuity witness for `erm_separable_of_explicit_vc_sample_bound` on
`prop33CounterexampleTuple` and `prop33PermClass`. -/
theorem exists_erm_separable_of_explicit_vc_sample_bound_witness {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ N : ℕ, 2 ≤ N ∧ 1 - δ ≤ (offlineMeasure prop33CounterexampleTuple N).real
      {T : Fin 2 → Fin N → Fin 2 | ∀ ghat : Fin 2 → Fin 2, IsERMClassifier prop33PermClass T ghat →
        IsSeparableClassifier prop33CounterexampleTuple ghat} := by
  let γ := minSeparabilityGap prop33CounterexampleTuple id / 8
  let B : ℝ := (16 * (2 : ℝ) / γ ^ 2) * Real.log (16 * Real.exp 1 / γ ^ 2) +
    (16 / γ ^ 2) * Real.log (4 * ((1 : ℝ) + 1) ^ 2 / δ)
  let N : ℕ := max 2 ⌈B⌉₊
  have hP : prop33CounterexampleTuple ∈ distinguishableSet prop33PermClass :=
    ⟨instIsProbabilityMeasureProp33CounterexampleTuple, id, Or.inl rfl, measurable_id,
      isSeparableClassifier_prop33CounterexampleTuple⟩
  have hN_exp : max ((2 : ℕ) : ℝ)
      ((16 * ((2 : ℕ) : ℝ) / (minSeparabilityGap prop33CounterexampleTuple id / 8) ^ 2) *
          Real.log (16 * Real.exp 1 / (minSeparabilityGap prop33CounterexampleTuple id / 8) ^ 2) +
        (16 / (minSeparabilityGap prop33CounterexampleTuple id / 8) ^ 2) *
          Real.log (4 * (((1 : ℕ) : ℝ) + 1) ^ 2 / δ)) ≤
      (N : ℝ) := by
    have h1 : B ≤ (N : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 2 ⌈B⌉₊)
    refine max_le (by exact_mod_cast le_max_left 2 ⌈B⌉₊) ?_
    simpa only [Nat.cast_ofNat, Nat.cast_one] using h1
  exact ⟨N, le_max_left 2 _, erm_separable_of_explicit_vc_sample_bound_of_countable (L := 1)
    (d := 2) le_rfl (by decide) (Set.to_countable _) (fun _ _ ↦ Measurable.of_discrete)
    hasVCDimLe_labelPreimageFamily_prop33PermClass hP (Or.inl rfl)
    isSeparableClassifier_prop33CounterexampleTuple hδ hN_exp⟩

/-- Real threshold classifier `x ↦ 1_{x ≤ t}` on `ℝ` valued in `Fin 2`. -/
noncomputable def realThresholdClassifier (t : ℝ) : ℝ → Fin 2 := (Set.Iic t).indicator 1

theorem realThresholdClassifier_def (t : ℝ) :
    realThresholdClassifier t = (Set.Iic t).indicator 1 := rfl

/-- Uncountable one-dimensional threshold classifier family `{x ↦ 1_{x ≤ t} | t ∈ ℝ}` on `ℝ`. -/
noncomputable def realThresholdClass : Set (ℝ → Fin 2) := Set.range realThresholdClassifier

theorem realThresholdClass_def : realThresholdClass = Set.range realThresholdClassifier := rfl

/-- The threshold family `realThresholdClass` on `ℝ` is uncountable. -/
theorem not_countable_realThresholdClass : ¬ realThresholdClass.Countable := by
  intro hcnt
  have hinj : Function.Injective realThresholdClassifier := fun t₁ t₂ h ↦ by
    have h1 : realThresholdClassifier t₁ t₁ = 1 := by
      simp [realThresholdClassifier]
    have h2 : realThresholdClassifier t₂ t₂ = 1 := by
      simp [realThresholdClassifier]
    have ht12 : t₁ ≤ t₂ := by
      by_contra hlt
      have h0 : realThresholdClassifier t₂ t₁ = 0 :=
        Set.indicator_of_notMem (not_le.mpr (lt_of_not_ge hlt)) 1
      exact one_ne_zero (h1.symm.trans ((congrFun h t₁).trans h0))
    have ht21 : t₂ ≤ t₁ := by
      by_contra hlt
      have h0 : realThresholdClassifier t₁ t₂ = 0 :=
        Set.indicator_of_notMem (not_le.mpr (lt_of_not_ge hlt)) 1
      exact one_ne_zero (h2.symm.trans ((congrFun h.symm t₂).trans h0))
    exact le_antisymm ht12 ht21
  have huniv : (Set.univ : Set ℝ).Countable := by
    have hpre := hcnt.preimage hinj
    rwa [show realThresholdClassifier ⁻¹' realThresholdClass = Set.univ by
      ext t; simp [realThresholdClass]] at hpre
  exact Cardinal.not_countable_real huniv

/-- Although uncountable, `realThresholdClass` is countably approximated from above by rational
thresholds (`IsCountablyApproximatedClass realThresholdClass`). -/
theorem isCountablyApproximatedClass_realThresholdClass :
    IsCountablyApproximatedClass realThresholdClass := by
  refine ⟨Set.range (fun q : ℚ ↦ realThresholdClassifier (q : ℝ)),
    by rintro _ ⟨q, rfl⟩; exact ⟨(q : ℝ), rfl⟩, Set.countable_range _, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hrat : ∀ k : ℕ, ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + 1 / ((k : ℝ) + 1) :=
    fun k ↦ exists_rat_btwn (lt_add_of_pos_right t (by positivity))
  choose q hq_gt hq_lt using hrat
  refine ⟨fun k ↦ realThresholdClassifier (q k : ℝ), fun k ↦ ⟨q k, rfl⟩, fun x ↦ ?_⟩
  rcases le_or_gt x t with hle | hgt
  · exact Eventually.of_forall fun k ↦ by
      simp [realThresholdClassifier, hle, hle.trans (hq_gt k).le]
  · obtain ⟨K, hK⟩ := exists_nat_gt (1 / (x - t))
    refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    have hpos : 0 < x - t := sub_pos.mpr hgt
    have hinv_lt : 1 / ((k : ℝ) + 1) < x - t := by
      have hk_gt : 1 / (x - t) < (k : ℝ) + 1 := hK.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)
      exact (div_lt_iff₀ (by positivity)).mpr
        ((div_lt_iff₀ hpos).mp hk_gt |>.trans_eq (mul_comm _ _))
    have hqk_lt : (q k : ℝ) < x := (hq_lt k).trans (by linarith)
    simp [realThresholdClassifier, not_le.mpr hgt, not_le.mpr hqk_lt]

/-- Both label-preimage families of `realThresholdClass` have VC dimension at most `1`. -/
theorem hasVCDimLe_labelPreimageFamily_realThresholdClass (m : Fin 2) :
    HasVCDimLe (labelPreimageFamily realThresholdClass m) 1 := by
  fin_cases m
  · intro S hS hshat
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
    have hnot : ∀ {u v : ℝ}, u < v →
        ¬ ShattersSet (labelPreimageFamily realThresholdClass 0) ({u, v} : Set ℝ) := by
      intro u v huv hs
      obtain ⟨C, ⟨g, ⟨t, rfl⟩, rfl⟩, hC⟩ := hs (show ({u} : Set ℝ) ⊆ {u, v} by simp)
      have hu_in : u ∈ ({u, v} : Set ℝ) ∩ {x | realThresholdClassifier t x = 0} :=
        hC.symm ▸ Set.mem_singleton u
      have htu : t < u := not_le.mp fun hle ↦ by
        have : realThresholdClassifier t u = 1 := by simp [realThresholdClassifier, hle]
        exact one_ne_zero (this.symm.trans hu_in.2)
      have hv_in : v ∈ ({u, v} : Set ℝ) ∩ {x | realThresholdClassifier t x = 0} :=
        ⟨by simp, Set.indicator_of_notMem (not_le.mpr (htu.trans huv)) 1⟩
      rw [hC, Set.mem_singleton_iff] at hv_in
      exact huv.ne hv_in.symm
    have hpair : ShattersSet (labelPreimageFamily realThresholdClass 0) ({a, b} : Set ℝ) := by
      simpa using hshat
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hnot hlt hpair
    · rw [Set.pair_comm] at hpair; exact hnot hgt hpair
  · refine HasVCDimLe.mono_left ?_ hasVCDimLe_closedLeftHalfRays_one
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨t, Set.ext fun x ↦ ?_⟩
    by_cases hx : x ≤ t <;> simp [realThresholdClassifier, hx]

/-- Joint non-vacuity witness on the uncountable VC-1 class `realThresholdClass` on `ℝ` inhabiting
`erm_separable_of_explicit_vc_sample_bound`. -/
theorem exists_uncountable_realThresholdClass_erm_witness {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let P : Fin 2 → Measure ℝ := ![Measure.dirac (1 : ℝ), Measure.dirac (-1 : ℝ)]
    ¬ realThresholdClass.Countable ∧
      IsCountablyApproximatedClass realThresholdClass ∧
      P ∈ distinguishableSet realThresholdClass ∧
      ∃ N : ℕ, 1 ≤ N ∧ 1 - δ ≤ (offlineMeasure P N).real
        {T : Fin 2 → Fin N → ℝ |
          ∀ ghat : ℝ → Fin 2, IsERMClassifier realThresholdClass T ghat →
            IsSeparableClassifier P ghat} := by
  intro P
  have hprob : ∀ θ : Fin 2, IsProbabilityMeasure (P θ) := fun θ ↦ by
    fin_cases θ <;> (dsimp [P]; infer_instance)
  have hmeas : ∀ g ∈ realThresholdClass, Measurable g := by
    rintro _ ⟨t, rfl⟩
    exact measurable_one.indicator measurableSet_Iic
  let gstar : ℝ → Fin 2 := realThresholdClassifier 0
  have hgstar_mem : gstar ∈ realThresholdClass := ⟨0, rfl⟩
  have hgstar_sep : IsSeparableClassifier P gstar := by
    rw [isSeparableClassifier_iff]
    intro θ m hm
    fin_cases θ <;> fin_cases m
    · exact (hm rfl).elim
    · simp [confusionProb_def, P, gstar, realThresholdClassifier]
    · simp [confusionProb_def, P, gstar, realThresholdClassifier]
    · exact (hm rfl).elim
  have hP_mem : P ∈ distinguishableSet realThresholdClass :=
    ⟨hprob, gstar, hgstar_mem, hmeas gstar hgstar_mem, hgstar_sep⟩
  let γ : ℝ := minSeparabilityGap P gstar / 8
  let B : ℝ := (16 * (1 : ℝ) / γ ^ 2) * Real.log (16 * Real.exp 1 / γ ^ 2) +
    (16 / γ ^ 2) * Real.log (4 * ((1 : ℝ) + 1) ^ 2 / δ)
  let N : ℕ := max 1 ⌈B⌉₊
  have hN_exp : max ((1 : ℕ) : ℝ)
      ((16 * ((1 : ℕ) : ℝ) / (minSeparabilityGap P gstar / 8) ^ 2) *
          Real.log (16 * Real.exp 1 / (minSeparabilityGap P gstar / 8) ^ 2) +
        (16 / (minSeparabilityGap P gstar / 8) ^ 2) *
          Real.log (4 * (((1 : ℕ) : ℝ) + 1) ^ 2 / δ)) ≤
      (N : ℝ) := by
    have h1 : B ≤ (N : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 1 ⌈B⌉₊)
    refine max_le (by exact_mod_cast le_max_left 1 ⌈B⌉₊) ?_
    simpa only [Nat.cast_one] using h1
  exact ⟨not_countable_realThresholdClass, isCountablyApproximatedClass_realThresholdClass, hP_mem,
    N, le_max_left 1 _, erm_separable_of_explicit_vc_sample_bound (L := 1) (d := 1) le_rfl le_rfl
      isCountablyApproximatedClass_realThresholdClass hmeas
      hasVCDimLe_labelPreimageFamily_realThresholdClass hP_mem hgstar_mem hgstar_sep hδ hN_exp⟩

/-- End-to-end joint non-vacuity witness on `prop33CounterexampleTuple` and `prop33PermClass`
combining ERM offline training with `classifierStoppingTime` to inhabit
`training_sample_size_ge_binaryKLDiv_div_min_jeffreys` for every `α, β > 0` with `α + β < 1`. -/
theorem exists_erm_and_sample_lower_bound_witness {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < 1) :
    ∃ (N : ℕ) (π : ((Fin 2 → Fin N → Fin 2) → Fin 2 → Fin 2) ×
        (((Fin 2 → Fin N → Fin 2) × (ℕ → Fin 2)) → WithTop ℕ)),
      IsClassifierSeqTest (N := N) prop33PermClass π ∧
      (∀ σ : Equiv.Perm (Fin 2),
        (offlineOnlineMeasure (permuteTuple σ prop33CounterexampleTuple) N 0).real
            {ω | π.2 ω < ⊤} ≤ α ∧
          ∀ θ : Fin 2, θ ≠ 0 → 1 - β ≤
            (offlineOnlineMeasure (permuteTuple σ prop33CounterexampleTuple) N θ).real
              {ω | π.2 ω < ⊤}) ∧
      0 < binaryKLDiv (1 - β) α /
        (Finset.univ : Finset (Fin 2)).offDiag.inf' (offDiag_fin_nonempty (L := 1) le_rfl)
          (fun p ↦ (klDiv (prop33CounterexampleTuple p.1) (prop33CounterexampleTuple p.2)).toReal +
            (klDiv (prop33CounterexampleTuple p.2) (prop33CounterexampleTuple p.1)).toReal) ∧
      binaryKLDiv (1 - β) α /
        (Finset.univ : Finset (Fin 2)).offDiag.inf' (offDiag_fin_nonempty (L := 1) le_rfl)
          (fun p ↦ (klDiv (prop33CounterexampleTuple p.1) (prop33CounterexampleTuple p.2)).toReal +
            (klDiv (prop33CounterexampleTuple p.2) (prop33CounterexampleTuple p.1)).toReal) ≤
        (N : ℝ) := by
  let P := prop33CounterexampleTuple; let δ : ℝ := min (α / 2) β
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min (half_pos hα) hβ,
    (min_le_right _ _).trans_lt (by linarith)⟩
  let γ : ℝ := (1 / 5 : ℝ) / 8
  let B : ℝ := (16 * (2 : ℝ) / γ ^ 2) * Real.log (16 * Real.exp 1 / γ ^ 2) +
    (16 / γ ^ 2) * Real.log (4 * ((1 : ℝ) + 1) ^ 2 / δ)
  let N : ℕ := max 2 ⌈B⌉₊
  have hid_mem : (id : Fin 2 → Fin 2) ∈ prop33PermClass := Or.inl rfl
  let ghat : (Fin 2 → Fin N → Fin 2) → Fin 2 → Fin 2 :=
    fun T ↦ (exists_isERMClassifier ⟨id, hid_mem⟩ T).choose
  have hghat_erm : ∀ T, IsERMClassifier prop33PermClass T (ghat T) :=
    fun T ↦ (exists_isERMClassifier ⟨id, hid_mem⟩ T).choose_spec
  let π : ((Fin 2 → Fin N → Fin 2) → Fin 2 → Fin 2) ×
      (((Fin 2 → Fin N → Fin 2) × (ℕ → Fin 2)) → WithTop ℕ) :=
    (ghat, fun ω ↦ classifierStoppingTime (ghat ω.1) (α / 2) ω.2)
  have hφ_meas : Measurable (fun p : (Fin 2 → Fin N → Fin 2) × Fin 2 ↦ ghat p.1 p.2) :=
    Measurable.of_discrete
  have hπ_test : IsClassifierSeqTest (N := N) prop33PermClass π :=
    isClassifierSeqTest_classifierStoppingTime (fun T ↦ (hghat_erm T).1) hφ_meas (α / 2)
  have hclosed : ∀ σ : Equiv.Perm (Fin 2), ∀ g ∈ prop33PermClass,
      σ.symm ∘ g ∈ prop33PermClass := fun σ g hg ↦ by
    have hinj : Function.Injective (σ.symm ∘ g) := by
      rcases hg with rfl | rfl
      · exact σ.symm.injective
      · exact σ.symm.injective.comp (Equiv.swap 0 1).injective
    have hcases : (σ.symm ∘ g) 0 = 0 ∨ (σ.symm ∘ g) 0 = 1 := by
      have h0 := Fin.isLt ((σ.symm ∘ g) 0); omega
    rcases hcases with h0 | h0
    · left; ext x; fin_cases x
      · exact congrArg Fin.val h0
      · have h1 : (σ.symm ∘ g) 1 = 0 ∨ (σ.symm ∘ g) 1 = 1 := by
          have := Fin.isLt ((σ.symm ∘ g) 1); omega
        rcases h1 with h1 | h1
        · exact absurd (hinj (h1.trans h0.symm)) (by decide)
        · exact congrArg Fin.val h1
    · right; ext x; fin_cases x
      · exact congrArg Fin.val h0
      · have h1 : (σ.symm ∘ g) 1 = 0 ∨ (σ.symm ∘ g) 1 = 1 := by
          have := Fin.isLt ((σ.symm ∘ g) 1); omega
        rcases h1 with h1 | h1
        · exact congrArg Fin.val h1
        · exact absurd (hinj (h0.trans h1.symm)) (by decide)
  have hP_mem : P ∈ distinguishableSet prop33PermClass :=
    ⟨instIsProbabilityMeasureProp33CounterexampleTuple, id, Or.inl rfl, measurable_id,
      isSeparableClassifier_prop33CounterexampleTuple⟩
  have hperm_valid : ∀ σ : Equiv.Perm (Fin 2),
      (offlineOnlineMeasure (permuteTuple σ P) N 0).real {ω | π.2 ω < ⊤} ≤ α ∧
        ∀ θ : Fin 2, θ ≠ 0 → 1 - β ≤
          (offlineOnlineMeasure (permuteTuple σ P) N θ).real {ω | π.2 ω < ⊤} := fun σ ↦ by
    let Pσ := permuteTuple σ P
    have : ∀ r, IsProbabilityMeasure (Pσ r) := fun r ↦
      instIsProbabilityMeasureProp33CounterexampleTuple (σ r)
    have hPσ_mem := mem_distinguishableSet_permuteTuple_of_closed (hclosed σ) hP_mem
    let gstar : Fin 2 → Fin 2 := σ.symm ∘ id
    have hgstar_sep : IsSeparableClassifier Pσ gstar :=
      (isSeparableClassifier_permuteTuple_comp σ P id).mpr
        isSeparableClassifier_prop33CounterexampleTuple
    have hgap_eq : minSeparabilityGap Pσ gstar = 1 / 5 := by
      have hp (a b : Fin 2) : confusionPairGap Pσ gstar a b = confusionPairGap P id (σ a) (σ b) :=
        by
          simp only [confusionPairGap_def, confusionProb_def, gstar, Pσ]
          rw [permuteTuple_apply]
          have hpre (r : Fin 2) : {x : Fin 2 | (⇑σ.symm ∘ id) x = r} = {σ r} := by
            ext x; simp [Equiv.symm_apply_eq]
          rw [hpre a, hpre b]; rfl
      refine le_antisymm ?_ ((le_minSeparabilityGap_iff (L := 1) le_rfl).mpr fun a b hab ↦ ?_)
      · refine (minSeparabilityGap_le_confusionPairGap Pσ gstar (θ := 0) (m := 1)
          (by decide)).trans ?_
        rw [hp]; have hne := σ.injective.ne (by decide : (0 : Fin 2) ≠ 1)
        change (P (σ 0)).real {σ 0} - (P (σ 0)).real {σ 1} ≤ 1 / 5
        rw [prop33CounterexampleTuple_real_apply, prop33CounterexampleTuple_real_apply]
        split_ifs <;> simp_all; norm_num
      · rw [hp, ← minSeparabilityGap_prop33CounterexampleTuple]
        exact minSeparabilityGap_le_confusionPairGap P id (σ.injective.ne hab)
    have hN_exp' : max ((2 : ℕ) : ℝ)
        ((16 * ((2 : ℕ) : ℝ) / (minSeparabilityGap Pσ gstar / 8) ^ 2) *
            Real.log (16 * Real.exp 1 / (minSeparabilityGap Pσ gstar / 8) ^ 2) +
          (16 / (minSeparabilityGap Pσ gstar / 8) ^ 2) *
            Real.log (4 * (((1 : ℕ) : ℝ) + 1) ^ 2 / δ)) ≤
        (N : ℝ) := by
      have h1 : B ≤ (N : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 2 ⌈B⌉₊)
      refine max_le (by exact_mod_cast le_max_left 2 ⌈B⌉₊) ?_
      rw [hgap_eq]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using h1
    have herm_prob : 1 - δ ≤ (offlineMeasure Pσ N).real {T | IsSeparableClassifier Pσ (ghat T)} :=
      erm_selector_separable_of_explicit_vc_sample_bound (L := 1) (d := 2) le_rfl (by decide)
        (IsCountablyApproximatedClass.of_countable (Set.to_countable _))
        (fun _ _ ↦ Measurable.of_discrete)
        hasVCDimLe_labelPreimageFamily_prop33PermClass hPσ_mem (hclosed σ id (Or.inl rfl))
        hgstar_sep hghat_erm hδ hN_exp'
    let G : Set (Fin 2 → Fin N → Fin 2) := {T | IsSeparableClassifier Pσ (ghat T)}
    have hG_meas : MeasurableSet G := MeasurableSet.of_discrete
    have hA_meas : MeasurableSet {ω : (Fin 2 → Fin N → Fin 2) × (ℕ → Fin 2) | π.2 ω < ⊤} :=
      (isStoppingTime_classifierJointFiltration_classifierStoppingTime ghat hφ_meas
        (α / 2)).measurable' measurableSet_Iio
    have hα2 : α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hα, by linarith⟩
    refine ⟨?_, fun θ hθ ↦ ?_⟩
    · have hprod : offlineOnlineMeasure Pσ N 0 {ω | π.2 ω < ⊤} ≤
          ENNReal.ofReal (α / 2) + offlineMeasure Pσ N Gᶜ := by
        rw [offlineOnlineMeasure_def, Measure.prod_apply hA_meas]
        refine (lintegral_mono (g := fun T ↦
            ENNReal.ofReal (α / 2) + Gᶜ.indicator 1 T) fun T ↦ ?_).trans_eq ?_
        · dsimp only; by_cases hT : T ∈ G
          · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hT), add_zero]
            change onlineMeasure Pσ 0 {X | classifierStoppingTime (ghat T) (α / 2) X < ⊤} ≤ _
            rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
            exact ENNReal.ofReal_le_ofReal
              (classifierStoppingTime_null_le Pσ Measurable.of_discrete hT hα2.1)
          · rw [Set.indicator_of_mem (Set.mem_compl hT), Pi.one_apply]
            exact (prob_le_one (μ := onlineMeasure Pσ 0)).trans le_add_self
        · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator_one hG_meas.compl]
      have h1 : (offlineMeasure Pσ N).real G + (offlineMeasure Pσ N).real Gᶜ = 1 := by
        rw [← measureReal_union disjoint_compl_right hG_meas.compl, Set.union_compl_self,
          probReal_univ]
      have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩) hprod
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
        ENNReal.toReal_ofReal hα2.1.le] at htr
      change (offlineOnlineMeasure (permuteTuple σ P) N 0).real {ω | π.2 ω < ⊤} ≤ _ at htr
      have hGc : ((offlineMeasure Pσ N) Gᶜ).toReal = (offlineMeasure Pσ N).real Gᶜ := rfl
      have hδ1 : δ ≤ α / 2 := min_le_left (α / 2) β
      rw [hGc] at htr; linarith [htr, h1, herm_prob, hδ1]
    · have hprod : offlineMeasure Pσ N G ≤ offlineOnlineMeasure Pσ N θ {ω | π.2 ω < ⊤} := by
        rw [offlineOnlineMeasure_def, Measure.prod_apply hA_meas, ← lintegral_indicator_one hG_meas]
        refine lintegral_mono fun T ↦ ?_
        by_cases hT : T ∈ G
        · simp only [hT, Set.indicator_of_mem, Pi.one_apply]
          change 1 ≤ onlineMeasure Pσ θ {X | classifierStoppingTime (ghat T) (α / 2) X < ⊤}
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
            classifierStoppingTime_alt_eq_one Pσ Measurable.of_discrete hT hθ hα2,
            ENNReal.ofReal_one]
        · simp [hT]
      have htr := ENNReal.toReal_mono (measure_ne_top _ _) hprod
      have hG_real : ((offlineMeasure Pσ N) G).toReal = (offlineMeasure Pσ N).real G := rfl
      have hOn_real : ((offlineOnlineMeasure Pσ N θ) {ω | π.2 ω < ⊤}).toReal =
          (offlineOnlineMeasure (permuteTuple σ P) N θ).real {ω | π.2 ω < ⊤} := rfl
      have hδ2 : δ ≤ β := min_le_right (α / 2) β
      rw [hG_real, hOn_real] at htr; linarith [herm_prob, htr, hδ2]
  have hkl_fin : ∀ θ m : Fin 2, m ≠ θ → klDiv (P m) (P θ) ≠ ⊤ := fun _ _ _ ↦ by
    rw [klDiv_fintype_eq_ofReal_sum _ _ fun x hx ↦ by
      rw [prop33CounterexampleTuple_real_apply] at hx; split_ifs at hx <;> norm_num at hx]
    exact ENNReal.ofReal_ne_top
  have hτ_meas : Measurable π.2 := hπ_test.isStoppingTime_jointFiltration.measurable'
  have hbkl_pos : 0 < binaryKLDiv (1 - β) α :=
    (binaryKLDiv_pos_iff ⟨by linarith, by linarith⟩ ⟨hα, by linarith⟩).mpr (by linarith)
  have hminJ_pos : 0 < (Finset.univ : Finset (Fin 2)).offDiag.inf'
      (offDiag_fin_nonempty (L := 1) le_rfl)
      (fun p ↦ (klDiv (P p.1) (P p.2)).toReal + (klDiv (P p.2) (P p.1)).toReal) := by
    rw [Finset.lt_inf'_iff]; rintro ⟨m, θ⟩ hmem
    have hmθ : m ≠ θ := (Finset.mem_offDiag.mp hmem).2.2
    exact add_pos_of_pos_of_nonneg (ENNReal.toReal_pos (fun h0 ↦ ne_of_mem_distinguishableSet
      hP_mem hmθ (klDiv_eq_zero_iff.mp h0)) (hkl_fin θ m hmθ)) ENNReal.toReal_nonneg
  exact ⟨N, π, hπ_test, hperm_valid, div_pos hbkl_pos hminJ_pos,
    training_sample_size_ge_binaryKLDiv_div_min_jeffreys (L := 1) le_rfl hP_mem hα hβ.le hαβ
      hτ_meas hperm_valid hkl_fin⟩

end NonVacuityWitnesses

end Papers.arxiv_2603_20135
