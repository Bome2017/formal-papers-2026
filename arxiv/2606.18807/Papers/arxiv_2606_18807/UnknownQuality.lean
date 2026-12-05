module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Belova, Yuriy Dementiev, Danil
   Sagunov, "Learning Augmented Exact Exponential Algorithms", arXiv:2606.18807,
   https://arxiv.org/abs/2606.18807. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18807.Algorithms
public import Papers.arxiv_2606_18807.AnalyticBounds
public import Papers.arxiv_2606_18807.Concentration
public import Papers.arxiv_2606_18807.Defs
public import Papers.arxiv_2606_18807.SetInclusionFamily

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithms with Unknown Prediction Quality

This module formalizes Section 3 of Tatiana Belova, Yuriy Dementiev, and Danil Sagunov,
*"Learning Augmented Exact Exponential Algorithms"* (`arXiv:2606.18807`), unconditionally under
standard Lean axioms:

* **Lemma 8** (`main.tex:1156-1176`): simplified model sum bound for prediction-guided exhaustive
  search with unknown accuracy `ε`, showing expected-runtime base `2 - ε^2 / 4`.
* **Lemma 9** (`main.tex:1182-1205`): simplified model sum bound for prediction-guided Monotone
  Local Search with unknown accuracy `ε`, showing expected-runtime base
  `2 - 1/c - (1/8) * (2 - 1/c) * ε^2`.
* Full sequential-halving algorithms (`unknownQualityExhaustive` and `unknownQualityMls`) that
  require **no knowledge of `ε`**, stop upon encountering a feasible solution, fall back to
  deterministic exact search after `⌊log₂ n⌋ + 1` stages, and achieve expected runtime
  `(⌊log₂ n⌋ + 10) * (2 - (11/48) ε^2)^n * polyCost` (exhaustive search) and
  `C * (n + 1)^5 * (2 - 1/c - (mlsGainConst c / 8) ε^2)^n * (polyCost + 1)` (MLS) under mutual
  independence of coordinate predictions.

## Main definitions

* `Papers.arxiv_2606_18807.unknownQualityNumStages` and
  `Papers.arxiv_2606_18807.unknownQualityStageEps`: the halving schedule
  `ε_i = 2 ^ (-(i + 1))` for `i = 1, ..., ⌊log₂ n⌋ + 1` (`main.tex:1135-1139`).
* `Papers.arxiv_2606_18807.unknownQualityExhaustive` and
  `Papers.arxiv_2606_18807.unknownQualityExhaustiveCost`: sequential-halving exhaustive search
  and its exact stopped runtime cost.
* `Papers.arxiv_2606_18807.unknownQualityMls` and
  `Papers.arxiv_2606_18807.unknownQualityMlsCost`: sequential-halving Monotone Local Search and
  its exact stopped runtime cost.

## Main results

* `Papers.arxiv_2606_18807.unknown_quality_exhaustive_model_sum_le`: **Lemma 8**
  (`main.tex:1156-1176`).
* `Papers.arxiv_2606_18807.unknown_quality_mls_model_sum_le`: **Lemma 9**
  (`main.tex:1182-1205`).
* `Papers.arxiv_2606_18807.thm_unknown_quality_exhaustive`: soundness, deterministic
  completeness, and expected runtime bound for `unknownQualityExhaustive` under mutual
  independence.
* `Papers.arxiv_2606_18807.thm_unknown_quality_mls`: soundness, deterministic completeness, and
  expected runtime bound for `unknownQualityMls` under mutual independence.
* `Papers.arxiv_2606_18807.noisy_algorithms_nonvacuity_witness`: concrete non-degenerate
  joint-hypothesis inhabitation witness (Feedback Vertex Set on `K₄` with a non-deterministic
  `ε = 1/4` mutually independent noisy predictor).
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_18807

/-! ### 1. Lemmas 8 and 9: Section 3 Simplified Model Sum Bounds (`main.tex:1156-1205`) -/

section ModelSumBounds

/-- **Lemma 8** (`main.tex:1156-1176`):
For every `ε ∈ [0, 1/2]` and `n m : ℕ`,
`∑ i ∈ Icc 1 m, 2 * (2 - (1 / 2^i)^2)^n / exp (2 * (ε - 1 / 2^i)^2 * n) ≤ 2 * m * (2 - ε^2 / 4)^n`.
(Instantiating `m = ⌈log₂ n⌉` gives `O^*((2 - ε^2 / 4)^n)`.) -/
theorem unknown_quality_exhaustive_model_sum_le (n m : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    ∑ i ∈ Finset.Icc 1 m,
        2 * (2 - (1 / (2 : ℝ) ^ i) ^ 2) ^ n / Real.exp (2 * (ε - 1 / (2 : ℝ) ^ i) ^ 2 * n) ≤
      2 * (m : ℝ) * (2 - ε ^ 2 / 4) ^ n := by
  have hterm : ∀ i ∈ Finset.Icc 1 m,
      2 * (2 - (1 / (2 : ℝ) ^ i) ^ 2) ^ n / Real.exp (2 * (ε - 1 / (2 : ℝ) ^ i) ^ 2 * n) ≤
        2 * (2 - ε ^ 2 / 4) ^ n := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    set x : ℝ := 1 / (2 : ℝ) ^ i
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 1 / 2 := by
      have h2i : (2 : ℝ) ≤ (2 : ℝ) ^ i := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hi1
      exact one_div_le_one_div_of_le (by norm_num) h2i
    have hbase_nonneg : 0 ≤ 2 - x ^ 2 := by nlinarith
    by_cases hge : ε / 2 ≤ x
    · have hexp_ge1 : (1 : ℝ) ≤ Real.exp (2 * (ε - x) ^ 2 * n) :=
        Real.one_le_exp (by positivity)
      have hsq : ε ^ 2 / 4 ≤ x ^ 2 := by nlinarith
      have hpow : (2 - x ^ 2) ^ n ≤ (2 - ε ^ 2 / 4) ^ n :=
        pow_le_pow_left₀ hbase_nonneg (by linarith) n
      calc 2 * (2 - x ^ 2) ^ n / Real.exp (2 * (ε - x) ^ 2 * n)
          ≤ 2 * (2 - x ^ 2) ^ n / 1 :=
            div_le_div_of_nonneg_left (by positivity) one_pos hexp_ge1
        _ = 2 * (2 - x ^ 2) ^ n := div_one _
        _ ≤ 2 * (2 - ε ^ 2 / 4) ^ n := mul_le_mul_of_nonneg_left hpow (by norm_num)
    · push Not at hge
      have hdiff : ε / 2 ≤ ε - x := by linarith
      have hsq : ε ^ 2 / 4 ≤ (ε - x) ^ 2 := by nlinarith
      have hexp_ge : Real.exp ((ε ^ 2 / 2) * n) ≤ Real.exp (2 * (ε - x) ^ 2 * n) :=
        Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      have hnum_le : (2 - x ^ 2) ^ n ≤ (2 : ℝ) ^ n :=
        pow_le_pow_left₀ hbase_nonneg (by nlinarith) n
      have hkey := two_mul_exp_le_two_sub_sq_div_four hε0 hε1
      have hpow_eq : (2 : ℝ) ^ n / Real.exp ((ε ^ 2 / 2) * n) =
          (2 * Real.exp (-(ε ^ 2) / 2)) ^ n := by
        rw [div_eq_mul_inv, ← Real.exp_neg, mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring
      calc 2 * (2 - x ^ 2) ^ n / Real.exp (2 * (ε - x) ^ 2 * n)
          ≤ 2 * (2 : ℝ) ^ n / Real.exp (2 * (ε - x) ^ 2 * n) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le (by norm_num))
              (Real.exp_pos _).le
        _ ≤ 2 * (2 : ℝ) ^ n / Real.exp ((ε ^ 2 / 2) * n) :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hexp_ge
        _ = 2 * ((2 : ℝ) ^ n / Real.exp ((ε ^ 2 / 2) * n)) := mul_div_assoc _ _ _
        _ = 2 * (2 * Real.exp (-(ε ^ 2) / 2)) ^ n := by rw [hpow_eq]
        _ ≤ 2 * (2 - ε ^ 2 / 4) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkey n) (by norm_num)
  calc ∑ i ∈ Finset.Icc 1 m,
          2 * (2 - (1 / (2 : ℝ) ^ i) ^ 2) ^ n / Real.exp (2 * (ε - 1 / (2 : ℝ) ^ i) ^ 2 * n)
      ≤ ∑ _i ∈ Finset.Icc 1 m, 2 * (2 - ε ^ 2 / 4) ^ n := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 1 m).card : ℝ) * (2 * (2 - ε ^ 2 / 4) ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * (m : ℝ) * (2 - ε ^ 2 / 4) ^ n := by
        have hcard : (Finset.Icc 1 m).card = m := by simp [Nat.card_Icc]
        rw [hcard]
        ring

/-- **Lemma 9** (`main.tex:1182-1205`):
For every `c > 1`, `ε ∈ [0, 1/2]`, and `n m : ℕ`,
`∑ i ∈ Icc 1 m, 2 * (2 - 1/c - (1 / 2^i)^2)^n / exp (2 * (ε - 1 / 2^i)^2 * n) ≤
  2 * m * (2 - 1/c - (1/8) * (2 - 1/c) * ε^2)^n`.
(Instantiating `m = ⌈log₂ n⌉` gives `O^*((2 - 1/c - (1/8) * (2 - 1/c) * ε^2)^n)`.) -/
theorem unknown_quality_mls_model_sum_le (n m : ℕ) {c ε : ℝ}
    (hc : 1 < c) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    ∑ i ∈ Finset.Icc 1 m,
        2 * (2 - 1 / c - (1 / (2 : ℝ) ^ i) ^ 2) ^ n /
          Real.exp (2 * (ε - 1 / (2 : ℝ) ^ i) ^ 2 * n) ≤
      2 * (m : ℝ) * (2 - 1 / c - (1 / 8 : ℝ) * (2 - 1 / c) * ε ^ 2) ^ n := by
  have hc_pos : 0 < c := by linarith
  have h1c_lt1 : 1 / c < 1 := (div_lt_one hc_pos).mpr hc
  have h1c_pos : 0 < 1 / c := by positivity
  have h2mc_gt1 : 1 < 2 - 1 / c := by linarith
  have h2mc_lt2 : 2 - 1 / c < 2 := by linarith
  have hterm : ∀ i ∈ Finset.Icc 1 m,
      2 * (2 - 1 / c - (1 / (2 : ℝ) ^ i) ^ 2) ^ n /
        Real.exp (2 * (ε - 1 / (2 : ℝ) ^ i) ^ 2 * n) ≤
      2 * (2 - 1 / c - (1 / 8 : ℝ) * (2 - 1 / c) * ε ^ 2) ^ n := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    set x : ℝ := 1 / (2 : ℝ) ^ i
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 1 / 2 := by
      have h2i : (2 : ℝ) ≤ (2 : ℝ) ^ i := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hi1
      exact one_div_le_one_div_of_le (by norm_num) h2i
    have hbase_nonneg : 0 ≤ 2 - 1 / c - x ^ 2 := by nlinarith
    by_cases hge : ε / 2 ≤ x
    · have hexp_ge1 : (1 : ℝ) ≤ Real.exp (2 * (ε - x) ^ 2 * n) :=
        Real.one_le_exp (by positivity)
      have hsq : ε ^ 2 / 4 ≤ x ^ 2 := by nlinarith
      have hgain : (1 / 8 : ℝ) * (2 - 1 / c) * ε ^ 2 ≤ ε ^ 2 / 4 := by
        nlinarith [sq_nonneg ε]
      have hpow : (2 - 1 / c - x ^ 2) ^ n ≤
          (2 - 1 / c - (1 / 8 : ℝ) * (2 - 1 / c) * ε ^ 2) ^ n :=
        pow_le_pow_left₀ hbase_nonneg (by linarith) n
      calc 2 * (2 - 1 / c - x ^ 2) ^ n / Real.exp (2 * (ε - x) ^ 2 * n)
          ≤ 2 * (2 - 1 / c - x ^ 2) ^ n / 1 :=
            div_le_div_of_nonneg_left (by positivity) one_pos hexp_ge1
        _ = 2 * (2 - 1 / c - x ^ 2) ^ n := div_one _
        _ ≤ 2 * (2 - 1 / c - (1 / 8 : ℝ) * (2 - 1 / c) * ε ^ 2) ^ n :=
            mul_le_mul_of_nonneg_left hpow (by norm_num)
    · push Not at hge
      have hdiff : ε / 2 ≤ ε - x := by linarith
      have hsq : ε ^ 2 / 4 ≤ (ε - x) ^ 2 := by nlinarith
      have hexp_ge : Real.exp ((ε ^ 2 / 2) * n) ≤ Real.exp (2 * (ε - x) ^ 2 * n) :=
        Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      have hnum_le : (2 - 1 / c - x ^ 2) ^ n ≤ (2 - 1 / c) ^ n :=
        pow_le_pow_left₀ hbase_nonneg (by nlinarith) n
      have hkey : (2 - 1 / c) * Real.exp (-(ε ^ 2) / 2) ≤
          2 - 1 / c - (1 / 8 : ℝ) * (2 - 1 / c) * ε ^ 2 := by
        have h2 := two_mul_exp_le_two_sub_sq_div_four hε0 hε1
        have hmul := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ (2 - 1 / c) / 2)
        linarith
      have hpow_eq : (2 - 1 / c) ^ n / Real.exp ((ε ^ 2 / 2) * n) =
          ((2 - 1 / c) * Real.exp (-(ε ^ 2) / 2)) ^ n := by
        rw [div_eq_mul_inv, ← Real.exp_neg, mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring
      calc 2 * (2 - 1 / c - x ^ 2) ^ n / Real.exp (2 * (ε - x) ^ 2 * n)
          ≤ 2 * (2 - 1 / c) ^ n / Real.exp (2 * (ε - x) ^ 2 * n) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le (by norm_num))
              (Real.exp_pos _).le
        _ ≤ 2 * (2 - 1 / c) ^ n / Real.exp ((ε ^ 2 / 2) * n) :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hexp_ge
        _ = 2 * ((2 - 1 / c) ^ n / Real.exp ((ε ^ 2 / 2) * n)) := mul_div_assoc _ _ _
        _ = 2 * ((2 - 1 / c) * Real.exp (-(ε ^ 2) / 2)) ^ n := by rw [hpow_eq]
        _ ≤ 2 * (2 - 1 / c - (1 / 8 : ℝ) * (2 - 1 / c) * ε ^ 2) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkey n) (by norm_num)
  calc ∑ i ∈ Finset.Icc 1 m,
          2 * (2 - 1 / c - (1 / (2 : ℝ) ^ i) ^ 2) ^ n /
            Real.exp (2 * (ε - 1 / (2 : ℝ) ^ i) ^ 2 * n)
      ≤ ∑ _i ∈ Finset.Icc 1 m, 2 * (2 - 1 / c - (1 / 8 : ℝ) * (2 - 1 / c) * ε ^ 2) ^ n :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc 1 m).card : ℝ) *
          (2 * (2 - 1 / c - (1 / 8 : ℝ) * (2 - 1 / c) * ε ^ 2) ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * (m : ℝ) * (2 - 1 / c - (1 / 8 : ℝ) * (2 - 1 / c) * ε ^ 2) ^ n := by
        have hcard : (Finset.Icc 1 m).card = m := by simp [Nat.card_Icc]
        rw [hcard]
        ring

end ModelSumBounds

/-! ### 2. Measurability, Integrability, and Small-`ε` Fallback Helpers -/

section Helpers

/-- Elementary fallback inequality: for `0 ≤ u ≤ 1/2` and `n * u ≤ 1`,
`B ^ n ≤ 9 * (B * (1 - u)) ^ n` for every `B ≥ 0`. -/
private lemma pow_le_nine_mul_pow_one_sub {B u : ℝ} (hB : 0 ≤ B)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) {n : ℕ} (hnu : (n : ℝ) * u ≤ 1) :
    B ^ n ≤ 9 * (B * (1 - u)) ^ n := by
  have h1 : (1 : ℝ) ≤ (1 - u) * Real.exp (2 * u) := by
    have hpoly : (1 : ℝ) ≤ (1 - u) * (1 + 2 * u) := by nlinarith
    have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
    exact hpoly.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  have hpow : (1 : ℝ) ≤ ((1 - u) * Real.exp (2 * u)) ^ n := one_le_pow₀ h1
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  have hexp2 : Real.exp ((n : ℝ) * (2 * u)) ≤ 9 := by
    have hle2 : (n : ℝ) * (2 * u) ≤ 2 := by linarith
    have he2 : Real.exp 2 ≤ 9 := by
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      rw [hsq]
      nlinarith [Real.exp_pos (1 : ℝ)]
    exact (Real.exp_le_exp.mpr hle2).trans he2
  have h1_le : (1 : ℝ) ≤ 9 * (1 - u) ^ n := by
    have h2 : (1 - u) ^ n * Real.exp ((n : ℝ) * (2 * u)) ≤ (1 - u) ^ n * 9 :=
      mul_le_mul_of_nonneg_left hexp2 (pow_nonneg (by linarith) n)
    linarith
  calc B ^ n = B ^ n * 1 := (mul_one _).symm
    _ ≤ B ^ n * (9 * (1 - u) ^ n) := mul_le_mul_of_nonneg_left h1_le (pow_nonneg hB n)
    _ = 9 * (B * (1 - u)) ^ n := by rw [mul_pow]; ring

/-- Every fiber `{ω | P.predictedSet ω = U}` is measurable. -/
private lemma measurableSet_predictedSet_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (U : Finset (Fin n)) :
    MeasurableSet {ω | P.predictedSet ω = U} := by
  have heq : {ω | P.predictedSet ω = U} =
      ⋂ i : Fin n, {ω | P.predict i ω = decide (i ∈ U)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, P.mem_predictedSet_iff]
    constructor
    · intro h i
      have hi := h i
      by_cases hU : i ∈ U <;> cases hp : P.predict i ω <;> simp_all
    · intro h i
      have hi := h i
      by_cases hU : i ∈ U <;> cases hp : P.predict i ω <;> simp_all
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ P.measurable_predict i (measurableSet_singleton _)

/-- Any event determined by `P.predictedSet ω` is measurable. -/
private lemma measurableSet_comp_predictedSet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (q : Finset (Fin n) → Prop) :
    MeasurableSet {ω | q (P.predictedSet ω)} := by
  classical
  have heq : {ω | q (P.predictedSet ω)} =
      ⋃ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter q,
        {ω | P.predictedSet ω = U} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    exact ⟨fun h ↦ ⟨P.predictedSet ω, h, rfl⟩, fun ⟨_, hq, hU⟩ ↦ hU ▸ hq⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun U _ ↦ measurableSet_predictedSet_eq P U

/-- Any real-valued function of `P.predictedSet ω` is `μ`-integrable (since `Finset (Fin n)` is
finite). -/
private lemma integrable_comp_predictedSet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (g : Finset (Fin n) → ℝ) :
    Integrable (fun ω ↦ g (P.predictedSet ω)) μ := by
  have heq : (fun ω ↦ g (P.predictedSet ω)) =
      fun ω ↦ ∑ U : Finset (Fin n),
        Set.indicator {ω' | P.predictedSet ω' = U} (fun _ ↦ g U) ω := by
    ext ω
    rw [Finset.sum_eq_single (P.predictedSet ω)]
    · simp
    · intro U _ hU
      exact Set.indicator_of_notMem (by simpa [Set.mem_ofPred_eq] using hU.symm) _
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [heq]
  exact integrable_finsetSum _ fun U _ ↦
    (integrable_const (g U)).indicator (measurableSet_predictedSet_eq P U)

/-- Expectation bound for a gated function of `P.predictedSet ω`:
`∫ ω, (if q (P.predictedSet ω) then f (P.predictedSet ω) else 0) ∂μ ≤
  μ.real {ω | q (P.predictedSet ω)} * B` whenever `∀ U, f U ≤ B` and `0 ≤ B`. -/
private lemma integral_ite_comp_predictedSet_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (q : Finset (Fin n) → Prop) [DecidablePred q]
    (f : Finset (Fin n) → ℝ) {B : ℝ} (hf : ∀ U, f U ≤ B) :
    ∫ ω, (if q (P.predictedSet ω) then f (P.predictedSet ω) else 0) ∂μ ≤
      μ.real {ω | q (P.predictedSet ω)} * B := by
  have hms : MeasurableSet {ω | q (P.predictedSet ω)} := measurableSet_comp_predictedSet P q
  calc ∫ ω, (if q (P.predictedSet ω) then f (P.predictedSet ω) else 0) ∂μ
      ≤ ∫ ω, Set.indicator {ω' | q (P.predictedSet ω')} (fun _ ↦ B) ω ∂μ := by
        refine integral_mono (integrable_comp_predictedSet P fun U ↦ if q U then f U else 0)
          ((integrable_const B).indicator hms) fun ω ↦ ?_
        by_cases h : q (P.predictedSet ω)
        · simp [Set.indicator_of_mem, h, hf]
        · simp [Set.indicator_of_notMem, h]
    _ = μ.real {ω | q (P.predictedSet ω)} * B := by
        rw [integral_indicator_const B hms, smul_eq_mul]

/-- Expectation bound for an indicator-gated function of `P.predictedSet ω`. -/
private lemma integral_indicator_comp_predictedSet_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (q : Finset (Fin n) → Prop)
    (f : Finset (Fin n) → ℝ) {B : ℝ} (hf : ∀ U, f U ≤ B) :
    ∫ ω, Set.indicator {ω' | q (P.predictedSet ω')} (fun ω' ↦ f (P.predictedSet ω')) ω ∂μ ≤
      μ.real {ω | q (P.predictedSet ω)} * B := by
  have hms : MeasurableSet {ω | q (P.predictedSet ω)} := measurableSet_comp_predictedSet P q
  calc ∫ ω, Set.indicator {ω' | q (P.predictedSet ω')} (fun ω' ↦ f (P.predictedSet ω')) ω ∂μ
      ≤ ∫ ω, Set.indicator {ω' | q (P.predictedSet ω')} (fun _ ↦ B) ω ∂μ := by
        refine integral_mono ((integrable_comp_predictedSet P f).indicator hms)
          ((integrable_const B).indicator hms) fun ω ↦ ?_
        by_cases h : q (P.predictedSet ω)
        · simp [Set.indicator_of_mem, h, hf]
        · simp [Set.indicator_of_notMem, h]
    _ = μ.real {ω | q (P.predictedSet ω)} * B := by
        rw [integral_indicator_const B hms, smul_eq_mul]

/-- General subexponential absorption lemma: for any `0 < α₁ < α₂`, there exists `C > 0` such that
`α₁ ^ n * 2 ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) ≤ C * α₂ ^ n` for all `n : ℕ`. -/
private lemma exists_subexp_absorption_const_of_lt {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hlt : α₁ < α₂) :
    ∃ C > 0, ∀ n : ℕ,
      α₁ ^ n * (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) ≤ C * α₂ ^ n := by
  have hα₂ : 0 < α₂ := hα₁.trans hlt
  have hratio_gt1 : 1 < α₂ / α₁ := (one_lt_div hα₁).mpr hlt
  have hlog_pos : 0 < Real.logb 2 (α₂ / α₁) := Real.logb_pos (by norm_num) hratio_gt1
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ (2 * subexpSizeExp n + subexpTimeExp n + 2) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 2 * (subexpSizeExp n / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using subexpSizeExp_div_tendsto_zero.const_mul 2
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsum := (h1.add subexpTimeExp_div_tendsto_zero).add h2
    simp only [add_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    ring
  have hev := htend.eventually (gt_mem_nhds hlog_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let f : ℕ → ℝ := fun n ↦
    (α₁ / α₂) ^ n * (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2)
  have hne : (Finset.range (N₀ + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image (Finset.range (N₀ + 1)) f hne
  refine ⟨max 1 (f m), lt_of_lt_of_le one_pos (le_max_left _ _), fun n ↦ ?_⟩
  have hfn_le : f n ≤ max 1 (f m) := by
    by_cases hn : n ≤ N₀
    · exact (hm_max n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
    · push Not at hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hdiv_lt := hN₀ n hn.le
      have hexp_lt : 2 * subexpSizeExp n + subexpTimeExp n + 2 <
          (n : ℝ) * Real.logb 2 (α₂ / α₁) := by
        have := (div_lt_iff₀ hn_pos).mp hdiv_lt
        linarith
      have hpow_le : (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) ≤ (α₂ / α₁) ^ n := by
        calc (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2)
            ≤ (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (α₂ / α₁)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_lt.le
          _ = ((2 : ℝ) ^ Real.logb 2 (α₂ / α₁)) ^ n := by
              rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
          _ = (α₂ / α₁) ^ n := by
              rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      have hfn1 : f n ≤ 1 := by
        simp only [f]
        calc (α₁ / α₂) ^ n * (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2)
            ≤ (α₁ / α₂) ^ n * (α₂ / α₁) ^ n := mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = ((α₁ / α₂) * (α₂ / α₁)) ^ n := (mul_pow _ _ n).symm
          _ = 1 := by
              have : (α₁ / α₂) * (α₂ / α₁) = 1 := by field_simp [hα₁.ne', hα₂.ne']
              rw [this, one_pow]
      exact hfn1.trans (le_max_left _ _)
  have hmul := mul_le_mul_of_nonneg_right hfn_le (pow_nonneg hα₂.le n)
  have hlhs_eq : f n * α₂ ^ n =
      α₁ ^ n * (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) := by
    simp only [f, div_pow]
    field_simp [hα₂.ne']
  linarith

end Helpers

/-! ### 3. Unknown-Quality Sequential-Halving Schedule (`main.tex:1133-1139`) -/

section UnknownQualityAlgorithms

/-- Number of prediction-guided halving stages `m(n) = ⌊log₂ n⌋ + 1` before falling back to
unbiased exact search (`main.tex:1138-1139`). -/
def unknownQualityNumStages (n : ℕ) : ℕ :=
  Nat.log 2 n + 1

/-- Guessed accuracy advantage `ε_i = 2 ^ (-(i + 1))` used on stage `i` (`main.tex:1135-1138`):
`ε_1 = 1/4`, `ε_2 = 1/8`, `ε_3 = 1/16`, ... -/
noncomputable def unknownQualityStageEps (i : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ (i + 1)

private lemma unknownQualityStageEps_pos (i : ℕ) : 0 < unknownQualityStageEps i := by
  simp only [unknownQualityStageEps]
  positivity

private lemma unknownQualityStageEps_le_quarter {i : ℕ} (hi : 1 ≤ i) :
    unknownQualityStageEps i ≤ 1 / 4 := by
  simp only [unknownQualityStageEps]
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact one_div_le_one_div_of_le (by norm_num) hpow

private lemma unknownQualityStageEps_succ (i : ℕ) :
    unknownQualityStageEps i / 2 = unknownQualityStageEps (i + 1) := by
  simp only [unknownQualityStageEps, pow_succ]
  ring

private lemma unknownQualityNumStages_le_add_one (n : ℕ) :
    unknownQualityNumStages n ≤ n + 1 := by
  simp only [unknownQualityNumStages]
  have h : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  omega

private lemma lt_two_pow_unknownQualityNumStages (n : ℕ) :
    n < 2 ^ unknownQualityNumStages n := by
  simp only [unknownQualityNumStages]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Nat.lt_pow_succ_log_self (by norm_num) n

/-! #### 3.1 Unknown-Quality Exhaustive Search (`main.tex:1133-1176`) -/

/-- Sequential-halving prediction-guided exhaustive search with **unknown** `ε`
(`main.tex:1135-1139`): runs `exhaustiveSearchWithPrediction` with `ε_1 = 1/4, ε_2 = 1/8, ...`
up to stage `m(n) = ⌊log₂ n⌋ + 1`, stopping upon the first feasible solution and falling back to
unbiased brute force over all `2^n` subsets if all stages return `none`. -/
noncomputable def unknownQualityExhaustive {n : ℕ} (Φ : SubsetProblem n) (U : Finset (Fin n)) :
    Option (Finset (Fin n)) :=
  match ((List.range (unknownQualityNumStages n)).map (· + 1)).findSome?
      (fun i ↦ exhaustiveSearchWithPrediction Φ U (unknownQualityStageEps i)) with
  | some S => some S
  | none =>
      (Finset.univ : Finset (Finset (Fin n))).toList.findSome?
        fun S ↦ if Φ.feasible S then some S else none

/-- Exact stopped runtime cost of `unknownQualityExhaustive` on prediction `U`:
stage `i` incurs its candidate-enumeration cost iff all earlier stages `1, ..., i - 1` returned
`none`, and the `2^n * polyCost` brute-force fallback runs iff all `m(n)` stages returned
`none`. -/
noncomputable def unknownQualityExhaustiveCost {n : ℕ} (Φ : SubsetProblem n)
    (polyCost : ℝ) (U : Finset (Fin n)) : ℝ :=
  (∑ i ∈ Finset.Icc 1 (unknownQualityNumStages n),
    if ∀ j ∈ Finset.Icc 1 (i - 1),
        (exhaustiveSearchWithPrediction Φ U (unknownQualityStageEps j)).isNone = true
    then ((exhaustiveSearchCandidates n U (unknownQualityStageEps i)).card : ℝ) * polyCost
    else 0) +
  (if ∀ j ∈ Finset.Icc 1 (unknownQualityNumStages n),
        (exhaustiveSearchWithPrediction Φ U (unknownQualityStageEps j)).isNone = true
    then (2 : ℝ) ^ n * polyCost
    else 0)

/-- Soundness of `unknownQualityExhaustive`: every returned subset is feasible. -/
theorem unknownQualityExhaustive_sound {n : ℕ} {Φ : SubsetProblem n} {U S : Finset (Fin n)}
    (h : unknownQualityExhaustive Φ U = some S) :
    Φ.feasible S := by
  unfold unknownQualityExhaustive at h
  cases hst : ((List.range (unknownQualityNumStages n)).map (· + 1)).findSome?
      (fun i ↦ exhaustiveSearchWithPrediction Φ U (unknownQualityStageEps i)) with
  | some S' =>
    rw [hst] at h
    cases h
    rw [List.findSome?_eq_some_iff] at hst
    rcases hst with ⟨_, _, _, _, hi, _⟩
    exact exhaustiveSearchWithPrediction_sound hi
  | none =>
    rw [hst] at h
    rw [List.findSome?_eq_some_iff] at h
    rcases h with ⟨_, S', _, _, hS', _⟩
    split_ifs at hS' with hfeas
    cases hS'
    exact hfeas

/-- Deterministic completeness of `unknownQualityExhaustive`: if any feasible solution exists,
`unknownQualityExhaustive` always finds one (regardless of prediction quality). -/
theorem unknownQualityExhaustive_complete {n : ℕ} {Φ : SubsetProblem n} (U : Finset (Fin n))
    (hex : ∃ S, Φ.feasible S) :
    (unknownQualityExhaustive Φ U).isSome := by
  unfold unknownQualityExhaustive
  cases hst : ((List.range (unknownQualityNumStages n)).map (· + 1)).findSome?
      (fun i ↦ exhaustiveSearchWithPrediction Φ U (unknownQualityStageEps i)) with
  | some S => simp
  | none =>
    rcases hex with ⟨S, hS⟩
    exact list_findSome?_isSome_of_mem (Finset.mem_toList.mpr (Finset.mem_univ S)) (by simp [hS])

/-- **Section 3 Main Theorem for Unknown-Quality Exhaustive Search** (`main.tex:1129-1176`):
Without knowing `ε`, under mutual independence of coordinate predictions,
`unknownQualityExhaustive` is sound, deterministically complete, and runs in expected time at most
`(⌊log₂ n⌋ + 10) * (2 - (11 / 48) * ε ^ 2) ^ n * polyCost`. -/
theorem thm_unknown_quality_exhaustive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (Φ : SubsetProblem n) {polyCost : ℝ} (hpoly : 0 ≤ polyCost)
    {target : Finset (Fin n)} {ε : ℝ} (P : NoisyPredictor μ n target ε)
    (hS : Φ.feasible target) (hind : P.IsMutuallyIndep) :
    (∀ ω S, unknownQualityExhaustive Φ (P.predictedSet ω) = some S → Φ.feasible S) ∧
    (∀ ω, (unknownQualityExhaustive Φ (P.predictedSet ω)).isSome) ∧
    Integrable (fun ω ↦ unknownQualityExhaustiveCost Φ polyCost (P.predictedSet ω)) μ ∧
    ∫ ω, unknownQualityExhaustiveCost Φ polyCost (P.predictedSet ω) ∂μ ≤
      ((Nat.log 2 n : ℝ) + 10) * (2 - (11 / 48 : ℝ) * ε ^ 2) ^ n * polyCost := by
  classical
  have hε0 : 0 < ε := P.eps_pos
  have hε1 : ε ≤ 1 / 2 := P.eps_le_half
  refine ⟨fun _ _ h ↦ unknownQualityExhaustive_sound h,
    fun ω ↦ unknownQualityExhaustive_complete (P.predictedSet ω) ⟨target, hS⟩,
    integrable_comp_predictedSet P (unknownQualityExhaustiveCost Φ polyCost), ?_⟩
  set m := unknownQualityNumStages n
  let stagePred : ℕ → Finset (Fin n) → Prop := fun i U ↦
    ∀ j ∈ Finset.Icc 1 (i - 1),
      exhaustiveSearchWithPrediction Φ U (unknownQualityStageEps j) = none
  let stageFn : ℕ → Ω → ℝ := fun i ω ↦
    if stagePred i (P.predictedSet ω) then
      ((exhaustiveSearchCandidates n (P.predictedSet ω) (unknownQualityStageEps i)).card : ℝ) *
        polyCost
    else 0
  let fallbackFn : Ω → ℝ := fun ω ↦
    if stagePred (m + 1) (P.predictedSet ω) then (2 : ℝ) ^ n * polyCost else 0
  have hcost_eq : (fun ω ↦ unknownQualityExhaustiveCost Φ polyCost (P.predictedSet ω)) =
      fun ω ↦ (∑ i ∈ Finset.Icc 1 m, stageFn i ω) + fallbackFn ω := by
    ext ω
    simp only [unknownQualityExhaustiveCost, stageFn, fallbackFn, stagePred, m,
      Nat.add_sub_cancel, Option.isNone_iff_eq_none]
  rw [hcost_eq]
  have hint_each : ∀ i ∈ Finset.Icc 1 m, Integrable (stageFn i) μ := fun i _ ↦
    integrable_comp_predictedSet P fun U ↦
      if stagePred i U then
        ((exhaustiveSearchCandidates n U (unknownQualityStageEps i)).card : ℝ) * polyCost
      else 0
  have hint_sum : Integrable (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, stageFn i ω) μ :=
    integrable_finsetSum _ hint_each
  have hint_fb : Integrable fallbackFn μ :=
    integrable_comp_predictedSet P fun U ↦
      if stagePred (m + 1) U then (2 : ℝ) ^ n * polyCost else 0
  rw [integral_add hint_sum hint_fb, MeasureTheory.integral_finsetSum _ hint_each]
  -- Bound each stage `i ∈ Icc 1 m`.
  have hstage_le : ∀ i ∈ Finset.Icc 1 m,
      ∫ ω, stageFn i ω ∂μ ≤ (2 - (11 / 48 : ℝ) * ε ^ 2) ^ n * polyCost := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hεi0 : 0 < unknownQualityStageEps i := unknownQualityStageEps_pos i
    have hεi_le : unknownQualityStageEps i ≤ 1 / 4 := unknownQualityStageEps_le_quarter hi1
    have hcard_bd : ∀ U : Finset (Fin n),
        ((exhaustiveSearchCandidates n U (unknownQualityStageEps i)).card : ℝ) * polyCost ≤
          (2 - (11 / 12 : ℝ) * (unknownQualityStageEps i) ^ 2) ^ n * polyCost := fun U ↦
      mul_le_mul_of_nonneg_right
        (card_exhaustiveSearchCandidates_le n U hεi0.le (by linarith)) hpoly
    have hint_le := integral_ite_comp_predictedSet_le P (stagePred i)
      (fun U ↦ ((exhaustiveSearchCandidates n U (unknownQualityStageEps i)).card : ℝ) * polyCost)
      hcard_bd
    by_cases hge : ε / 2 ≤ unknownQualityStageEps i
    · have hprob_le1 : μ.real {ω | stagePred i (P.predictedSet ω)} ≤ 1 := by
        rw [Measure.real]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one]; exact prob_le_one)
      have hsq : ε ^ 2 / 4 ≤ (unknownQualityStageEps i) ^ 2 := by nlinarith
      have hbase_nn : 0 ≤ 2 - (11 / 12 : ℝ) * (unknownQualityStageEps i) ^ 2 := by nlinarith
      have hpow : (2 - (11 / 12 : ℝ) * (unknownQualityStageEps i) ^ 2) ^ n ≤
          (2 - (11 / 48 : ℝ) * ε ^ 2) ^ n :=
        pow_le_pow_left₀ hbase_nn (by linarith) n
      calc ∫ ω, stageFn i ω ∂μ
          ≤ μ.real {ω | stagePred i (P.predictedSet ω)} *
              ((2 - (11 / 12 : ℝ) * (unknownQualityStageEps i) ^ 2) ^ n * polyCost) := hint_le
        _ ≤ 1 * ((2 - (11 / 12 : ℝ) * (unknownQualityStageEps i) ^ 2) ^ n * polyCost) :=
            mul_le_mul_of_nonneg_right hprob_le1 (by positivity)
        _ = (2 - (11 / 12 : ℝ) * (unknownQualityStageEps i) ^ 2) ^ n * polyCost := one_mul _
        _ ≤ (2 - (11 / 48 : ℝ) * ε ^ 2) ^ n * polyCost := mul_le_mul_of_nonneg_right hpow hpoly
    · push Not at hge
      have hi2 : 2 ≤ i := by
        by_contra hlt2
        have hieq : i = 1 := by omega
        subst hieq
        have : unknownQualityStageEps 1 = 1 / 4 := by
          simp only [unknownQualityStageEps]
          norm_num
        linarith
      have hprev_mem : i - 1 ∈ Finset.Icc 1 (i - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hsub : {ω | stagePred i (P.predictedSet ω)} ⊆
          {ω | exhaustiveSearchWithPrediction Φ (P.predictedSet ω)
            (unknownQualityStageEps (i - 1)) = none} :=
        fun _ hω ↦ hω (i - 1) hprev_mem
      have hprev_half : unknownQualityStageEps (i - 1) / 2 = unknownQualityStageEps i := by
        have := unknownQualityStageEps_succ (i - 1)
        rwa [Nat.sub_add_cancel hi1] at this
      have hfail := exhaustiveSearchWithPrediction_failure_prob_mutual_general
        (ε' := unknownQualityStageEps (i - 1)) P hS hind (by linarith)
      have hprob_le : μ.real {ω | stagePred i (P.predictedSet ω)} ≤
          Real.exp (-(ε ^ 2) / 2 * n) := by
        have hexp_le : Real.exp (-2 * (ε - unknownQualityStageEps (i - 1) / 2) ^ 2 * n) ≤
            Real.exp (-(ε ^ 2) / 2 * n) := by
          refine Real.exp_le_exp.mpr ?_
          have hdiff : ε / 2 ≤ ε - unknownQualityStageEps (i - 1) / 2 := by linarith
          have hsq : ε ^ 2 / 4 ≤ (ε - unknownQualityStageEps (i - 1) / 2) ^ 2 := by nlinarith
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        exact ((measureReal_mono hsub).trans hfail).trans hexp_le
      have hbase_nn : 0 ≤ 2 - (11 / 12 : ℝ) * (unknownQualityStageEps i) ^ 2 := by nlinarith
      have hpow_le2 : (2 - (11 / 12 : ℝ) * (unknownQualityStageEps i) ^ 2) ^ n ≤ (2 : ℝ) ^ n :=
        pow_le_pow_left₀ hbase_nn (by nlinarith) n
      have hkey : 2 * Real.exp (-(ε ^ 2) / 2) ≤ 2 - (11 / 48 : ℝ) * ε ^ 2 := by
        have h2 := two_mul_exp_le_two_sub_sq_div_four hε0.le hε1
        nlinarith [sq_nonneg ε]
      have hcomb : Real.exp (-(ε ^ 2) / 2 * n) * (2 : ℝ) ^ n =
          (2 * Real.exp (-(ε ^ 2) / 2)) ^ n := by
        rw [mul_pow, ← Real.exp_nat_mul]
        ring_nf
      calc ∫ ω, stageFn i ω ∂μ
          ≤ μ.real {ω | stagePred i (P.predictedSet ω)} *
              ((2 - (11 / 12 : ℝ) * (unknownQualityStageEps i) ^ 2) ^ n * polyCost) := hint_le
        _ ≤ Real.exp (-(ε ^ 2) / 2 * n) * ((2 : ℝ) ^ n * polyCost) :=
            mul_le_mul hprob_le (mul_le_mul_of_nonneg_right hpow_le2 hpoly)
              (by positivity) (Real.exp_pos _).le
        _ = (Real.exp (-(ε ^ 2) / 2 * n) * (2 : ℝ) ^ n) * polyCost := by ring
        _ = (2 * Real.exp (-(ε ^ 2) / 2)) ^ n * polyCost := by rw [hcomb]
        _ ≤ (2 - (11 / 48 : ℝ) * ε ^ 2) ^ n * polyCost :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hkey n) hpoly
  -- Bound the brute-force fallback stage.
  have hfb_le : ∫ ω, fallbackFn ω ∂μ ≤ 9 * (2 - (11 / 48 : ℝ) * ε ^ 2) ^ n * polyCost := by
    have hint_le := integral_ite_comp_predictedSet_le P (stagePred (m + 1))
      (fun _ ↦ (2 : ℝ) ^ n * polyCost) (fun _ ↦ le_rfl)
    by_cases hlt : unknownQualityStageEps m < ε / 2
    · have hm1 : 1 ≤ m := Nat.succ_pos _
      have hm_mem : m ∈ Finset.Icc 1 (m + 1 - 1) := by
        simp [hm1]
      have hsub : {ω | stagePred (m + 1) (P.predictedSet ω)} ⊆
          {ω | exhaustiveSearchWithPrediction Φ (P.predictedSet ω)
            (unknownQualityStageEps m) = none} :=
        fun _ hω ↦ hω m hm_mem
      have hfail := exhaustiveSearchWithPrediction_failure_prob_mutual_general
        (ε' := unknownQualityStageEps m) P hS hind (by linarith [unknownQualityStageEps_pos m])
      have hprob_le : μ.real {ω | stagePred (m + 1) (P.predictedSet ω)} ≤
          Real.exp (-(ε ^ 2) / 2 * n) := by
        have hexp_le : Real.exp (-2 * (ε - unknownQualityStageEps m / 2) ^ 2 * n) ≤
            Real.exp (-(ε ^ 2) / 2 * n) := by
          refine Real.exp_le_exp.mpr ?_
          have hdiff : ε / 2 ≤ ε - unknownQualityStageEps m / 2 := by
            linarith [unknownQualityStageEps_pos m]
          have hsq : ε ^ 2 / 4 ≤ (ε - unknownQualityStageEps m / 2) ^ 2 := by nlinarith
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        exact ((measureReal_mono hsub).trans hfail).trans hexp_le
      have hkey : 2 * Real.exp (-(ε ^ 2) / 2) ≤ 2 - (11 / 48 : ℝ) * ε ^ 2 := by
        have h2 := two_mul_exp_le_two_sub_sq_div_four hε0.le hε1
        nlinarith [sq_nonneg ε]
      have hcomb : Real.exp (-(ε ^ 2) / 2 * n) * (2 : ℝ) ^ n =
          (2 * Real.exp (-(ε ^ 2) / 2)) ^ n := by
        rw [mul_pow, ← Real.exp_nat_mul]
        ring_nf
      have h1 : (2 * Real.exp (-(ε ^ 2) / 2)) ^ n ≤ (2 - (11 / 48 : ℝ) * ε ^ 2) ^ n :=
        pow_le_pow_left₀ (by positivity) hkey n
      have h9 : (2 - (11 / 48 : ℝ) * ε ^ 2) ^ n ≤ 9 * (2 - (11 / 48 : ℝ) * ε ^ 2) ^ n := by
        have : 0 ≤ (2 - (11 / 48 : ℝ) * ε ^ 2) ^ n := pow_nonneg (by nlinarith) n
        linarith
      calc ∫ ω, fallbackFn ω ∂μ
          ≤ μ.real {ω | stagePred (m + 1) (P.predictedSet ω)} * ((2 : ℝ) ^ n * polyCost) := hint_le
        _ ≤ Real.exp (-(ε ^ 2) / 2 * n) * ((2 : ℝ) ^ n * polyCost) :=
            mul_le_mul_of_nonneg_right hprob_le (by positivity)
        _ = (2 * Real.exp (-(ε ^ 2) / 2)) ^ n * polyCost := by rw [← mul_assoc, hcomb]
        _ ≤ (9 * (2 - (11 / 48 : ℝ) * ε ^ 2) ^ n) * polyCost :=
            mul_le_mul_of_nonneg_right (h1.trans h9) hpoly
        _ = 9 * (2 - (11 / 48 : ℝ) * ε ^ 2) ^ n * polyCost := by ring
    · push Not at hlt
      have hprob_le1 : μ.real {ω | stagePred (m + 1) (P.predictedSet ω)} ≤ 1 := by
        rw [Measure.real]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one]; exact prob_le_one)
      have hε_le : ε ≤ 1 / (2 : ℝ) ^ m := by
        simp only [unknownQualityStageEps, pow_succ] at hlt
        have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have : ε / 2 ≤ (1 / (2 : ℝ) ^ m) / 2 := by
          calc ε / 2 ≤ 1 / ((2 : ℝ) ^ m * 2) := hlt
            _ = (1 / (2 : ℝ) ^ m) / 2 := by ring
        linarith
      have hpow_bd : (2 : ℝ) ^ n ≤ 9 * (2 - (11 / 48 : ℝ) * ε ^ 2) ^ n := by
        set u : ℝ := (11 / 96 : ℝ) * ε ^ 2
        have hu0 : 0 ≤ u := by positivity
        have hu1 : u ≤ 1 / 2 := by simp only [u]; nlinarith
        have hnu : (n : ℝ) * u ≤ 1 := by
          have hn_lt : (n : ℝ) < (2 : ℝ) ^ m := by
            exact_mod_cast lt_two_pow_unknownQualityNumStages n
          have hnε : (n : ℝ) * ε ≤ 1 := by
            have h1 := mul_le_mul_of_nonneg_left hε_le (Nat.cast_nonneg (α := ℝ) n)
            have h2 : (n : ℝ) * (1 / (2 : ℝ) ^ m) ≤ 1 := by
              rw [mul_one_div, div_le_one (by positivity)]
              exact hn_lt.le
            exact h1.trans h2
          simp only [u]
          nlinarith
        have h9 := pow_le_nine_mul_pow_one_sub (B := 2) (by norm_num) hu0 hu1 hnu
        have heq : 2 * (1 - u) = 2 - (11 / 48 : ℝ) * ε ^ 2 := by simp only [u]; ring
        rwa [heq] at h9
      calc ∫ ω, fallbackFn ω ∂μ
          ≤ μ.real {ω | stagePred (m + 1) (P.predictedSet ω)} * ((2 : ℝ) ^ n * polyCost) := hint_le
        _ ≤ 1 * ((2 : ℝ) ^ n * polyCost) := mul_le_mul_of_nonneg_right hprob_le1 (by positivity)
        _ = (2 : ℝ) ^ n * polyCost := one_mul _
        _ ≤ (9 * (2 - (11 / 48 : ℝ) * ε ^ 2) ^ n) * polyCost :=
            mul_le_mul_of_nonneg_right hpow_bd hpoly
        _ = 9 * (2 - (11 / 48 : ℝ) * ε ^ 2) ^ n * polyCost := by ring
  -- Combine all `m = Nat.log 2 n + 1` stages and the fallback.
  have hsum_le : ∑ i ∈ Finset.Icc 1 m, ∫ ω, stageFn i ω ∂μ ≤
      (m : ℝ) * ((2 - (11 / 48 : ℝ) * ε ^ 2) ^ n * polyCost) := by
    calc ∑ i ∈ Finset.Icc 1 m, ∫ ω, stageFn i ω ∂μ
        ≤ ∑ _i ∈ Finset.Icc 1 m, (2 - (11 / 48 : ℝ) * ε ^ 2) ^ n * polyCost :=
          Finset.sum_le_sum hstage_le
      _ = ((Finset.Icc 1 m).card : ℝ) * ((2 - (11 / 48 : ℝ) * ε ^ 2) ^ n * polyCost) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (m : ℝ) * ((2 - (11 / 48 : ℝ) * ε ^ 2) ^ n * polyCost) := by
          have hcard : (Finset.Icc 1 m).card = m := by simp [Nat.card_Icc]
          rw [hcard]
  have hm_cast : (m : ℝ) = (Nat.log 2 n : ℝ) + 1 := by
    simp only [m, unknownQualityNumStages, Nat.cast_add, Nat.cast_one]
  rw [hm_cast] at hsum_le
  linarith

/-! #### 3.2 Unknown-Quality Monotone Local Search (`main.tex:1181-1205`) -/

/-- Sequential-halving prediction-guided Monotone Local Search with **unknown** `ε`
(`main.tex:1181-1205`): runs `noisyMlsSubset` with `ε_1 = 1/4, ε_2 = 1/8, ...` up to stage
`m(n) = ⌊log₂ n⌋ + 1`, stopping upon the first feasible solution and falling back to deterministic
`classicalMlsSubset` if all stages return `none`. -/
noncomputable def unknownQualityMls {n : ℕ} (Φ : SubsetProblem n) {c polyCost : ℝ}
    (B : ExtensionSolver Φ c polyCost) (U₀ U₁ : Finset (Fin n)) : Option (Finset (Fin n)) :=
  match ((List.range (unknownQualityNumStages n)).map (· + 1)).findSome?
      (fun i ↦ noisyMlsSubset Φ B U₀ U₁ (unknownQualityStageEps i)) with
  | some S => some S
  | none => classicalMlsSubset B

/-- Exact stopped runtime cost of `unknownQualityMls` on partition `(U₀, U₁)`:
stage `i` incurs `noisyMlsSubsetCost Φ B U₀ U₁ ε_i` iff all earlier stages `1, ..., i - 1`
returned `none`, and the deterministic `classicalMlsSubsetCost B` fallback runs iff all `m(n)`
stages returned `none`. -/
noncomputable def unknownQualityMlsCost {n : ℕ} (Φ : SubsetProblem n) {c polyCost : ℝ}
    (B : ExtensionSolver Φ c polyCost) (U₀ U₁ : Finset (Fin n)) : ℝ :=
  (∑ i ∈ Finset.Icc 1 (unknownQualityNumStages n),
    if (List.range (i - 1)).all (fun j ↦
        (noisyMlsSubset Φ B U₀ U₁ (unknownQualityStageEps (j + 1))).isNone)
    then noisyMlsSubsetCost Φ B U₀ U₁ (unknownQualityStageEps i)
    else 0) +
  (if (List.range (unknownQualityNumStages n)).all (fun j ↦
        (noisyMlsSubset Φ B U₀ U₁ (unknownQualityStageEps (j + 1))).isNone)
    then classicalMlsSubsetCost B
    else 0)

/-- Soundness of `unknownQualityMls`: every returned subset is feasible. -/
theorem unknownQualityMls_sound {n : ℕ} {Φ : SubsetProblem n} {c polyCost : ℝ}
    (hc : 1 < c) (hpoly : 0 ≤ polyCost) {B : ExtensionSolver Φ c polyCost}
    {U₀ U₁ S : Finset (Fin n)} (h : unknownQualityMls Φ B U₀ U₁ = some S) :
    Φ.feasible S := by
  unfold unknownQualityMls at h
  cases hst : ((List.range (unknownQualityNumStages n)).map (· + 1)).findSome?
      (fun i ↦ noisyMlsSubset Φ B U₀ U₁ (unknownQualityStageEps i)) with
  | some S' =>
    rw [hst] at h
    cases h
    rw [List.findSome?_eq_some_iff] at hst
    rcases hst with ⟨_, _, _, _, hi, _⟩
    exact noisyMlsSubset_sound hi
  | none =>
    rw [hst] at h
    exact (classicalMlsSubset_spec hc hpoly B).1 S h

/-- Deterministic completeness of `unknownQualityMls`: if any feasible solution exists,
`unknownQualityMls` always finds one (regardless of prediction quality). -/
theorem unknownQualityMls_complete {n : ℕ} {Φ : SubsetProblem n} {c polyCost : ℝ}
    (hc : 1 < c) (hpoly : 0 ≤ polyCost) (B : ExtensionSolver Φ c polyCost)
    (U₀ U₁ : Finset (Fin n)) (hex : ∃ S, Φ.feasible S) :
    (unknownQualityMls Φ B U₀ U₁).isSome := by
  unfold unknownQualityMls
  cases hst : ((List.range (unknownQualityNumStages n)).map (· + 1)).findSome?
      (fun i ↦ noisyMlsSubset Φ B U₀ U₁ (unknownQualityStageEps i)) with
  | some S => simp
  | none => exact (classicalMlsSubset_spec hc hpoly B).2.1 hex

/-- Shared exponential-decay inequality for Section 3 MLS:
`(2 - 1/c) * exp (-(γ/2) * ε^2) ≤ 2 - 1/c - (mlsGainConst c / 4) * ε^2`. -/
private lemma mls_unknown_exp_decay_le {c ε : ℝ} (hc : 1 < c) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (2 - 1 / c) * Real.exp (-(mlsGamma c / 2 * ε ^ 2)) ≤
      2 - 1 / c - (mlsGainConst c / 4) * ε ^ 2 := by
  have hc_pos : 0 < c := by linarith
  have h1c_lt1 : 1 / c < 1 := (div_lt_one hc_pos).mpr hc
  have h1c_pos : 0 < 1 / c := by positivity
  have hγ_pos : 0 < mlsGamma c := mlsGamma_pos hc
  have hγ_le : mlsGamma c ≤ 1 / 20 := mlsGamma_le_one_div_twenty hc
  have hgain_le : mlsGainConst c / 4 ≤ (2 - 1 / c) * (mlsGamma c / 4) := by
    have hdef : mlsGainConst c = (1 - 1 / c) * ((mlsGamma c) ^ 2 / 4) := by
      have h1 := mls_base_eq c 1
      linarith
    rw [hdef]
    have h1 : (1 - 1 / c) * ((mlsGamma c) ^ 2 / 4) / 4 ≤ (1 - 1 / c) * (mlsGamma c / 4) := by
      have : (mlsGamma c) ^ 2 / 16 ≤ mlsGamma c / 4 := by nlinarith
      nlinarith
    have h2 : (1 - 1 / c) * (mlsGamma c / 4) ≤ (2 - 1 / c) * (mlsGamma c / 4) := by nlinarith
    linarith
  have hu0 : 0 ≤ mlsGamma c / 2 * ε ^ 2 := by positivity
  have hu1 : mlsGamma c / 2 * ε ^ 2 ≤ 1 := by nlinarith
  have hexp := exp_neg_le_one_sub_half hu0 hu1
  have hmul := mul_le_mul_of_nonneg_left hexp (by linarith : 0 ≤ 2 - 1 / c)
  nlinarith

/-- Per-stage expected cost bound for `unknownQualityMls`. -/
private lemma unknownQualityMls_stage_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (Φ : SubsetProblem n) {c polyCost : ℝ}
    (hc : 1 < c) (hpoly : 0 ≤ polyCost) (B : ExtensionSolver Φ c polyCost)
    {target : Finset (Fin n)} {ε : ℝ} (P : NoisyPredictor μ n target ε)
    (hS : Φ.feasible target) (hind : P.IsMutuallyIndep) {i : ℕ} (hi1 : 1 ≤ i) :
    ∫ ω, Set.indicator
        {ω' | ∀ j ∈ Finset.Icc 1 (i - 1),
          noisyMlsSubset Φ B (P.predictedSet ω')ᶜ (P.predictedSet ω')
            (unknownQualityStageEps j) = none}
        (fun ω' ↦ noisyMlsSubsetCost Φ B (P.predictedSet ω')ᶜ (P.predictedSet ω')
          (unknownQualityStageEps i)) ω ∂μ ≤
      (40 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4 * (2 - 1 / c - (mlsGainConst c / 4) * ε ^ 2) ^ n *
        (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) * (polyCost + 1) := by
  set α₁ : ℝ := 2 - 1 / c - (mlsGainConst c / 4) * ε ^ 2
  set subE : ℝ := (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2)
  have hε0 : 0 < ε := P.eps_pos
  have hε1 : ε ≤ 1 / 2 := P.eps_le_half
  have h1c_lt1 : 1 / c < 1 := (div_lt_one (by linarith)).mpr hc
  have h2mc_nn : 0 ≤ 2 - 1 / c := by linarith
  have hγ_pos : 0 < mlsGamma c := mlsGamma_pos hc
  have hgain_pos : 0 < mlsGainConst c := mlsGainConst_pos hc
  have hα₁_pos : 0 < α₁ := by
    have h1 := mls_first_part_bound_for_mls_rate hc hε0.le hε1
    have h2 : 0 < (2 : ℝ) ^ shannonBinEntropy (mlsGamma c) := Real.rpow_pos_of_pos (by norm_num) _
    have heq := mls_base_eq c ε
    simp only [α₁]
    nlinarith [sq_nonneg ε]
  have hεi0 : 0 < unknownQualityStageEps i := unknownQualityStageEps_pos i
  have hεi_le : unknownQualityStageEps i ≤ 1 / 4 := unknownQualityStageEps_le_quarter hi1
  let stagePred : Finset (Fin n) → Prop := fun U ↦
    ∀ j ∈ Finset.Icc 1 (i - 1), noisyMlsSubset Φ B Uᶜ U (unknownQualityStageEps j) = none
  have hstage_cost : ∀ U : Finset (Fin n),
      noisyMlsSubsetCost Φ B Uᶜ U (unknownQualityStageEps i) ≤
        (20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4 *
          (2 - 1 / c - mlsGainConst c * (unknownQualityStageEps i) ^ 2) ^ n *
          subE * (polyCost + 1) := fun U ↦
    noisyMlsSubsetCost_le_subexp Φ hc hpoly B disjoint_compl_left
      (by ext x; simp) hεi0 (by linarith)
  have hint_le := integral_indicator_comp_predictedSet_le P stagePred
    (fun U ↦ noisyMlsSubsetCost Φ B Uᶜ U (unknownQualityStageEps i)) hstage_cost
  have hbase_nn : 0 ≤ 2 - 1 / c - mlsGainConst c * (unknownQualityStageEps i) ^ 2 := by
    have h1 := mls_first_part_bound_for_mls_rate hc hεi0.le (by linarith)
    have h2 : 0 < (2 : ℝ) ^ shannonBinEntropy (mlsGamma c) := Real.rpow_pos_of_pos (by norm_num) _
    have heq := mls_base_eq c (unknownQualityStageEps i)
    linarith
  by_cases hge : ε / 2 ≤ unknownQualityStageEps i
  · have hprob_le1 : μ.real {ω | stagePred (P.predictedSet ω)} ≤ 1 := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have hsq : ε ^ 2 / 4 ≤ (unknownQualityStageEps i) ^ 2 := by nlinarith
    have hpow : (2 - 1 / c - mlsGainConst c * (unknownQualityStageEps i) ^ 2) ^ n ≤ α₁ ^ n :=
      pow_le_pow_left₀ hbase_nn (by simp only [α₁]; nlinarith) n
    calc ∫ ω, Set.indicator {ω' | stagePred (P.predictedSet ω')}
            (fun ω' ↦ noisyMlsSubsetCost Φ B (P.predictedSet ω')ᶜ (P.predictedSet ω')
              (unknownQualityStageEps i)) ω ∂μ
        ≤ μ.real {ω | stagePred (P.predictedSet ω)} *
            ((20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4 *
              (2 - 1 / c - mlsGainConst c * (unknownQualityStageEps i) ^ 2) ^ n *
              subE * (polyCost + 1)) := hint_le
      _ ≤ 1 * ((20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4 * α₁ ^ n * subE * (polyCost + 1)) := by
          refine mul_le_mul hprob_le1 ?_ (by positivity) zero_le_one
          have h1 := mul_le_mul_of_nonneg_left hpow
            (by positivity : 0 ≤ (20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4)
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ subE)
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ (40 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4 * α₁ ^ n * subE * (polyCost + 1) := by
          have : 0 ≤ ((n : ℝ) + 1) ^ 4 * α₁ ^ n * subE * (polyCost + 1) := by positivity
          nlinarith
  · push Not at hge
    have hi2 : 2 ≤ i := by
      by_contra hlt2
      have hieq : i = 1 := by omega
      subst hieq
      have : unknownQualityStageEps 1 = 1 / 4 := by
        simp only [unknownQualityStageEps]
        norm_num
      linarith
    have hprev_mem : i - 1 ∈ Finset.Icc 1 (i - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hsub : {ω | stagePred (P.predictedSet ω)} ⊆
        {ω | noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω)
          (unknownQualityStageEps (i - 1)) = none} := by
      intro ω hω
      have h1 := hω (i - 1) hprev_mem
      change noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω)
        (unknownQualityStageEps (i - 1)) = none
      rw [P.predictedZeroSet_eq_compl ω]
      exact h1
    have hprev_half : unknownQualityStageEps (i - 1) / 2 = unknownQualityStageEps i := by
      have := unknownQualityStageEps_succ (i - 1)
      rwa [Nat.sub_add_cancel hi1] at this
    have hfail := noisyMlsSubset_failure_prob_mutual_general
      (ε' := unknownQualityStageEps (i - 1)) B P hS hind
      (by linarith only [hprev_half, hge, hε0])
    have hprob_le : μ.real {ω | stagePred (P.predictedSet ω)} ≤
        2 * Real.exp (-(mlsGamma c / 2 * ε ^ 2) * n) := by
      have hexp_le :
          Real.exp (-2 * (ε - unknownQualityStageEps (i - 1) / 2) ^ 2 * mlsGamma c * n) ≤
            Real.exp (-(mlsGamma c / 2 * ε ^ 2) * n) := by
        refine Real.exp_le_exp.mpr ?_
        have hdiff : ε / 2 ≤ ε - unknownQualityStageEps (i - 1) / 2 := by linarith
        have hsq : ε ^ 2 / 4 ≤ (ε - unknownQualityStageEps (i - 1) / 2) ^ 2 := by
          calc ε ^ 2 / 4 = (ε / 2) ^ 2 := by ring
            _ ≤ (ε - unknownQualityStageEps (i - 1) / 2) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hdiff 2
        have h1 : mlsGamma c / 2 * ε ^ 2 ≤
            2 * (ε - unknownQualityStageEps (i - 1) / 2) ^ 2 * mlsGamma c := by
          have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * mlsGamma c)
          linarith only [hmul]
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) n)
        linarith only [h2]
      exact ((measureReal_mono hsub).trans hfail).trans
        (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
    have hpow_le : (2 - 1 / c - mlsGainConst c * (unknownQualityStageEps i) ^ 2) ^ n ≤
        (2 - 1 / c) ^ n :=
      pow_le_pow_left₀ hbase_nn (by nlinarith [sq_nonneg (unknownQualityStageEps i)]) n
    have hcomb : Real.exp (-(mlsGamma c / 2 * ε ^ 2) * n) * (2 - 1 / c) ^ n =
        ((2 - 1 / c) * Real.exp (-(mlsGamma c / 2 * ε ^ 2))) ^ n := by
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf
    have hpow_α₁ : ((2 - 1 / c) * Real.exp (-(mlsGamma c / 2 * ε ^ 2))) ^ n ≤ α₁ ^ n :=
      pow_le_pow_left₀ (mul_nonneg h2mc_nn (Real.exp_pos _).le)
        (mls_unknown_exp_decay_le hc hε0 hε1) n
    calc ∫ ω, Set.indicator {ω' | stagePred (P.predictedSet ω')}
            (fun ω' ↦ noisyMlsSubsetCost Φ B (P.predictedSet ω')ᶜ (P.predictedSet ω')
              (unknownQualityStageEps i)) ω ∂μ
        ≤ μ.real {ω | stagePred (P.predictedSet ω)} *
            ((20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4 *
              (2 - 1 / c - mlsGainConst c * (unknownQualityStageEps i) ^ 2) ^ n *
              subE * (polyCost + 1)) := hint_le
      _ ≤ (2 * Real.exp (-(mlsGamma c / 2 * ε ^ 2) * n)) *
            ((20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4 * (2 - 1 / c) ^ n * subE * (polyCost + 1)) := by
          refine mul_le_mul hprob_le ?_ (by positivity) (by positivity)
          have h1 := mul_le_mul_of_nonneg_left hpow_le
            (by positivity : 0 ≤ (20 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4)
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ subE)
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (40 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4 *
            (Real.exp (-(mlsGamma c / 2 * ε ^ 2) * n) * (2 - 1 / c) ^ n) *
            subE * (polyCost + 1) := by ring
      _ = (40 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4 *
            ((2 - 1 / c) * Real.exp (-(mlsGamma c / 2 * ε ^ 2))) ^ n *
            subE * (polyCost + 1) := by rw [hcomb]
      _ ≤ (40 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4 * α₁ ^ n * subE * (polyCost + 1) := by
          have h1 := mul_le_mul_of_nonneg_left hpow_α₁
            (by positivity : 0 ≤ (40 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4)
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ subE)
          exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- Fallback-stage expected cost bound for `unknownQualityMls`. -/
private lemma unknownQualityMls_fallback_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (Φ : SubsetProblem n) {c polyCost : ℝ}
    (hc : 1 < c) (hpoly : 0 ≤ polyCost) (B : ExtensionSolver Φ c polyCost)
    {target : Finset (Fin n)} {ε : ℝ} (P : NoisyPredictor μ n target ε)
    (hS : Φ.feasible target) (hind : P.IsMutuallyIndep) :
    ∫ ω, Set.indicator
        {ω' | ∀ j ∈ Finset.Icc 1 (unknownQualityNumStages n),
          noisyMlsSubset Φ B (P.predictedSet ω')ᶜ (P.predictedSet ω')
            (unknownQualityStageEps j) = none}
        (fun _ ↦ classicalMlsSubsetCost B) ω ∂μ ≤
      9 * ((n : ℝ) + 1) ^ 4 * (2 - 1 / c - (mlsGainConst c / 4) * ε ^ 2) ^ n *
        (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2) * (polyCost + 1) := by
  set m := unknownQualityNumStages n
  set α₁ : ℝ := 2 - 1 / c - (mlsGainConst c / 4) * ε ^ 2
  set subE : ℝ := (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2)
  have hε0 : 0 < ε := P.eps_pos
  have hε1 : ε ≤ 1 / 2 := P.eps_le_half
  have h1c_lt1 : 1 / c < 1 := (div_lt_one (by linarith)).mpr hc
  have h1c_pos : 0 < 1 / c := by positivity
  have h2mc_nn : 0 ≤ 2 - 1 / c := by linarith
  have hpow2mc : 0 ≤ (2 - 1 / c) ^ n := pow_nonneg h2mc_nn n
  have hγ_pos : 0 < mlsGamma c := mlsGamma_pos hc
  have hγ_le : mlsGamma c ≤ 1 / 20 := mlsGamma_le_one_div_twenty hc
  have hα₁_pos : 0 < α₁ := by
    have h1 := mls_first_part_bound_for_mls_rate hc hε0.le hε1
    have h2 : 0 < (2 : ℝ) ^ shannonBinEntropy (mlsGamma c) := Real.rpow_pos_of_pos (by norm_num) _
    have heq := mls_base_eq c ε
    simp only [α₁]
    nlinarith [sq_nonneg ε]
  have hfb_cost_le : classicalMlsSubsetCost B ≤
      ((n : ℝ) + 1) ^ 4 * (2 - 1 / c) ^ n * subE * (polyCost + 1) := by
    have hspec := (classicalMlsSubset_spec hc hpoly B).2.2
    have hpoly_le : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact pow_le_pow_right₀ h1 (by decide : 2 ≤ 4)
    have h2t_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ subexpTimeExp n :=
      Real.one_le_rpow (by norm_num) (subexpTimeExp_nonneg n)
    have htp : (2 : ℝ) ^ subexpTimeExp n + polyCost ≤
        (2 : ℝ) ^ subexpTimeExp n * (polyCost + 1) := by nlinarith
    have hsub_le : (2 : ℝ) ^ subexpSizeExp n * (2 : ℝ) ^ subexpTimeExp n ≤ subE := by
      rw [← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      linarith [subexpSizeExp_nonneg n]
    calc classicalMlsSubsetCost B
        ≤ ((n : ℝ) + 1) ^ 2 * (2 - 1 / c) ^ n * (2 : ℝ) ^ subexpSizeExp n *
            ((2 : ℝ) ^ subexpTimeExp n + polyCost) := hspec
      _ ≤ ((n : ℝ) + 1) ^ 2 * (2 - 1 / c) ^ n * (2 : ℝ) ^ subexpSizeExp n *
            ((2 : ℝ) ^ subexpTimeExp n * (polyCost + 1)) :=
          mul_le_mul_of_nonneg_left htp (by positivity)
      _ = ((n : ℝ) + 1) ^ 2 * (2 - 1 / c) ^ n *
            ((2 : ℝ) ^ subexpSizeExp n * (2 : ℝ) ^ subexpTimeExp n) * (polyCost + 1) := by ring
      _ ≤ ((n : ℝ) + 1) ^ 4 * (2 - 1 / c) ^ n * subE * (polyCost + 1) := by
          have h1 := mul_le_mul_of_nonneg_right hpoly_le hpow2mc
          have h2 := mul_le_mul h1 hsub_le (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
  let fbPred : Finset (Fin n) → Prop := fun U ↦
    ∀ j ∈ Finset.Icc 1 m, noisyMlsSubset Φ B Uᶜ U (unknownQualityStageEps j) = none
  have hint_le := integral_indicator_comp_predictedSet_le P fbPred
    (fun _ ↦ classicalMlsSubsetCost B) (fun _ ↦ hfb_cost_le)
  by_cases hlt : unknownQualityStageEps m < ε / 2
  · have hm1 : 1 ≤ m := Nat.succ_pos _
    have hm_mem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩
    have hsub : {ω | fbPred (P.predictedSet ω)} ⊆
        {ω | noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω)
          (unknownQualityStageEps m) = none} := by
      intro ω hω
      have h1 := hω m hm_mem
      change noisyMlsSubset Φ B (P.predictedZeroSet ω) (P.predictedSet ω)
        (unknownQualityStageEps m) = none
      rw [P.predictedZeroSet_eq_compl ω]
      exact h1
    have hfail := noisyMlsSubset_failure_prob_mutual_general
      (ε' := unknownQualityStageEps m) B P hS hind
      (by have hpos := unknownQualityStageEps_pos m; linarith only [hlt, hpos])
    have hprob_le : μ.real {ω | fbPred (P.predictedSet ω)} ≤
        2 * Real.exp (-(mlsGamma c / 2 * ε ^ 2) * n) := by
      have hexp_le :
          Real.exp (-2 * (ε - unknownQualityStageEps m / 2) ^ 2 * mlsGamma c * n) ≤
            Real.exp (-(mlsGamma c / 2 * ε ^ 2) * n) := by
        refine Real.exp_le_exp.mpr ?_
        have hdiff : ε / 2 ≤ ε - unknownQualityStageEps m / 2 := by
          have hpos := unknownQualityStageEps_pos m
          linarith only [hlt, hpos]
        have hsq : ε ^ 2 / 4 ≤ (ε - unknownQualityStageEps m / 2) ^ 2 := by
          calc ε ^ 2 / 4 = (ε / 2) ^ 2 := by ring
            _ ≤ (ε - unknownQualityStageEps m / 2) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hdiff 2
        have h1 : mlsGamma c / 2 * ε ^ 2 ≤
            2 * (ε - unknownQualityStageEps m / 2) ^ 2 * mlsGamma c := by
          have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * mlsGamma c)
          linarith only [hmul]
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) n)
        linarith only [h2]
      exact ((measureReal_mono hsub).trans hfail).trans
        (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
    have hcomb : Real.exp (-(mlsGamma c / 2 * ε ^ 2) * n) * (2 - 1 / c) ^ n =
        ((2 - 1 / c) * Real.exp (-(mlsGamma c / 2 * ε ^ 2))) ^ n := by
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf
    have hpow_α₁ : ((2 - 1 / c) * Real.exp (-(mlsGamma c / 2 * ε ^ 2))) ^ n ≤ α₁ ^ n :=
      pow_le_pow_left₀ (mul_nonneg h2mc_nn (Real.exp_pos _).le)
        (mls_unknown_exp_decay_le hc hε0 hε1) n
    calc ∫ ω, Set.indicator {ω' | fbPred (P.predictedSet ω')}
            (fun _ ↦ classicalMlsSubsetCost B) ω ∂μ
        ≤ μ.real {ω | fbPred (P.predictedSet ω)} *
            (((n : ℝ) + 1) ^ 4 * (2 - 1 / c) ^ n * subE * (polyCost + 1)) := hint_le
      _ ≤ (2 * Real.exp (-(mlsGamma c / 2 * ε ^ 2) * n)) *
            (((n : ℝ) + 1) ^ 4 * (2 - 1 / c) ^ n * subE * (polyCost + 1)) :=
          mul_le_mul_of_nonneg_right hprob_le (by positivity)
      _ = 2 * ((n : ℝ) + 1) ^ 4 *
            (Real.exp (-(mlsGamma c / 2 * ε ^ 2) * n) * (2 - 1 / c) ^ n) *
            subE * (polyCost + 1) := by ring
      _ = 2 * ((n : ℝ) + 1) ^ 4 *
            ((2 - 1 / c) * Real.exp (-(mlsGamma c / 2 * ε ^ 2))) ^ n *
            subE * (polyCost + 1) := by rw [hcomb]
      _ ≤ 2 * ((n : ℝ) + 1) ^ 4 * α₁ ^ n * subE * (polyCost + 1) := by
          have h1 := mul_le_mul_of_nonneg_left hpow_α₁ (by positivity : 0 ≤ 2 * ((n : ℝ) + 1) ^ 4)
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ subE)
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ 9 * ((n : ℝ) + 1) ^ 4 * α₁ ^ n * subE * (polyCost + 1) := by
          have : 0 ≤ ((n : ℝ) + 1) ^ 4 * α₁ ^ n * subE * (polyCost + 1) := by positivity
          linarith
  · push Not at hlt
    have hprob_le1 : μ.real {ω | fbPred (P.predictedSet ω)} ≤ 1 := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have hε_le : ε ≤ 1 / (2 : ℝ) ^ m := by
      simp only [unknownQualityStageEps, pow_succ] at hlt
      have : ε / 2 ≤ (1 / (2 : ℝ) ^ m) / 2 := by
        calc ε / 2 ≤ 1 / ((2 : ℝ) ^ m * 2) := hlt
          _ = (1 / (2 : ℝ) ^ m) / 2 := by ring
      linarith
    have hpow_bd : (2 - 1 / c) ^ n ≤ 9 * α₁ ^ n := by
      set u : ℝ := (mlsGainConst c / 4) * ε ^ 2 / (2 - 1 / c)
      have h2mc_gt1 : 1 < 2 - 1 / c := by linarith
      have hu0 : 0 ≤ u := by
        have hgain_pos := mlsGainConst_pos hc
        positivity
      have hu_le_eps2 : u ≤ ε ^ 2 := by
        have hdef : mlsGainConst c = (1 - 1 / c) * ((mlsGamma c) ^ 2 / 4) := by
          linarith [mls_base_eq c 1]
        have hgain_lt1 : mlsGainConst c / 4 ≤ 1 := by
          rw [hdef]
          have : (mlsGamma c) ^ 2 ≤ 1 := by nlinarith
          nlinarith
        simp only [u]
        rw [div_le_iff₀ (by linarith)]
        nlinarith [sq_nonneg ε]
      have hu1 : u ≤ 1 / 2 := by nlinarith
      have hnu : (n : ℝ) * u ≤ 1 := by
        have hn_lt : (n : ℝ) < (2 : ℝ) ^ m := by
          exact_mod_cast lt_two_pow_unknownQualityNumStages n
        have hnε : (n : ℝ) * ε ≤ 1 := by
          have h1 := mul_le_mul_of_nonneg_left hε_le (Nat.cast_nonneg (α := ℝ) n)
          have h2 : (n : ℝ) * (1 / (2 : ℝ) ^ m) ≤ 1 := by
            rw [mul_one_div, div_le_one (by positivity)]
            exact hn_lt.le
          exact h1.trans h2
        calc (n : ℝ) * u ≤ (n : ℝ) * ε ^ 2 :=
              mul_le_mul_of_nonneg_left hu_le_eps2 (Nat.cast_nonneg n)
          _ = ((n : ℝ) * ε) * ε := by ring
          _ ≤ 1 * (1 / 2) := mul_le_mul hnε hε1 hε0.le zero_le_one
          _ ≤ 1 := by norm_num
      have h9 := pow_le_nine_mul_pow_one_sub (B := 2 - 1 / c) h2mc_nn hu0 hu1 hnu
      have heq : (2 - 1 / c) * (1 - u) = α₁ := by
        have h2mc_ne : (2 - 1 / c) ≠ 0 := by linarith
        simp only [u, α₁]
        rw [mul_sub, mul_one, mul_div_cancel₀ _ h2mc_ne]
      rwa [heq] at h9
    calc ∫ ω, Set.indicator {ω' | fbPred (P.predictedSet ω')}
            (fun _ ↦ classicalMlsSubsetCost B) ω ∂μ
        ≤ μ.real {ω | fbPred (P.predictedSet ω)} *
            (((n : ℝ) + 1) ^ 4 * (2 - 1 / c) ^ n * subE * (polyCost + 1)) := hint_le
      _ ≤ 1 * (((n : ℝ) + 1) ^ 4 * (2 - 1 / c) ^ n * subE * (polyCost + 1)) :=
          mul_le_mul_of_nonneg_right hprob_le1 (by positivity)
      _ = ((n : ℝ) + 1) ^ 4 * (2 - 1 / c) ^ n * subE * (polyCost + 1) := one_mul _
      _ ≤ ((n : ℝ) + 1) ^ 4 * (9 * α₁ ^ n) * subE * (polyCost + 1) := by
          have h1 := mul_le_mul_of_nonneg_left hpow_bd (by positivity : 0 ≤ ((n : ℝ) + 1) ^ 4)
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ subE)
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 9 * ((n : ℝ) + 1) ^ 4 * α₁ ^ n * subE * (polyCost + 1) := by ring

/-- **Section 3 Main Theorem for Unknown-Quality Monotone Local Search** (`main.tex:1129`,
`1181-1205`):
For every `c > 1` and `ε ∈ (0, 1/2]`, there exists a constant `C > 0` (independent of `n`, `Φ`,
`B`, and the probability space) such that without knowing `ε`, under mutual independence of
coordinate predictions, `unknownQualityMls` is sound, deterministically complete, and runs in
expected time at most
`C * (n + 1)^5 * (2 - 1/c - (mlsGainConst c / 8) * ε^2)^n * (polyCost + 1)`. -/
theorem thm_unknown_quality_mls {c ε : ℝ} (hc : 1 < c) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ} (Φ : SubsetProblem n) {polyCost : ℝ} (_hpoly : 0 ≤ polyCost)
      (B : ExtensionSolver Φ c polyCost) {target : Finset (Fin n)}
      (P : NoisyPredictor μ n target ε) (_hS : Φ.feasible target) (_hind : P.IsMutuallyIndep),
      (∀ ω S, unknownQualityMls Φ B (P.predictedZeroSet ω) (P.predictedSet ω) = some S →
        Φ.feasible S) ∧
      (∀ ω, (unknownQualityMls Φ B (P.predictedZeroSet ω) (P.predictedSet ω)).isSome) ∧
      Integrable (fun ω ↦ unknownQualityMlsCost Φ B (P.predictedZeroSet ω) (P.predictedSet ω)) μ ∧
      ∫ ω, unknownQualityMlsCost Φ B (P.predictedZeroSet ω) (P.predictedSet ω) ∂μ ≤
        C * ((n : ℝ) + 1) ^ 5 * (2 - 1 / c - (mlsGainConst c / 8) * ε ^ 2) ^ n *
          (polyCost + 1) := by
  have hgain_pos : 0 < mlsGainConst c := mlsGainConst_pos hc
  have hα₁_pos : 0 < 2 - 1 / c - (mlsGainConst c / 4) * ε ^ 2 := by
    have h1 := mls_first_part_bound_for_mls_rate hc hε0.le hε1
    have h2 : 0 < (2 : ℝ) ^ shannonBinEntropy (mlsGamma c) := Real.rpow_pos_of_pos (by norm_num) _
    have heq := mls_base_eq c ε
    nlinarith [sq_nonneg ε]
  have hα₁_lt : 2 - 1 / c - (mlsGainConst c / 4) * ε ^ 2 <
      2 - 1 / c - (mlsGainConst c / 8) * ε ^ 2 := by
    nlinarith [sq_pos_of_pos hε0]
  obtain ⟨C0, hC0_pos, hC0⟩ := exists_subexp_absorption_const_of_lt hα₁_pos hα₁_lt
  refine ⟨23 * C0, by positivity, ?_⟩
  intro Ω _ μ _ n Φ polyCost hpoly B target P hS hind
  set α₁ : ℝ := 2 - 1 / c - (mlsGainConst c / 4) * ε ^ 2
  set α₂ : ℝ := 2 - 1 / c - (mlsGainConst c / 8) * ε ^ 2
  set subE : ℝ := (2 : ℝ) ^ (2 * subexpSizeExp n + subexpTimeExp n + 2)
  have hcost_comp :
      (fun ω ↦ unknownQualityMlsCost Φ B (P.predictedZeroSet ω) (P.predictedSet ω)) =
        fun ω ↦ unknownQualityMlsCost Φ B (P.predictedSet ω)ᶜ (P.predictedSet ω) := by
    ext ω
    rw [P.predictedZeroSet_eq_compl ω]
  refine ⟨fun _ _ h ↦ unknownQualityMls_sound hc hpoly h,
    fun ω ↦ unknownQualityMls_complete hc hpoly B _ _ ⟨target, hS⟩,
    hcost_comp ▸ integrable_comp_predictedSet P (fun U ↦ unknownQualityMlsCost Φ B Uᶜ U), ?_⟩
  rw [hcost_comp]
  set m := unknownQualityNumStages n
  let stagePred : ℕ → Finset (Fin n) → Prop := fun i U ↦
    ∀ j ∈ Finset.Icc 1 (i - 1), noisyMlsSubset Φ B Uᶜ U (unknownQualityStageEps j) = none
  let stageFn : ℕ → Ω → ℝ := fun i ω ↦
    Set.indicator {ω' | stagePred i (P.predictedSet ω')}
      (fun ω' ↦ noisyMlsSubsetCost Φ B (P.predictedSet ω')ᶜ (P.predictedSet ω')
        (unknownQualityStageEps i)) ω
  let fallbackFn : Ω → ℝ := fun ω ↦
    Set.indicator {ω' | stagePred (m + 1) (P.predictedSet ω')}
      (fun _ ↦ classicalMlsSubsetCost B) ω
  have hcost_split :
      (fun ω ↦ unknownQualityMlsCost Φ B (P.predictedSet ω)ᶜ (P.predictedSet ω)) =
        fun ω ↦ (∑ i ∈ Finset.Icc 1 m, stageFn i ω) + fallbackFn ω := by
    ext ω
    have hall_iff : ∀ k : ℕ,
        ((List.range k).all fun j ↦
            (noisyMlsSubset Φ B (P.predictedSet ω)ᶜ (P.predictedSet ω)
              (unknownQualityStageEps (j + 1))).isNone) = true ↔
          ∀ j ∈ Finset.Icc 1 k,
            noisyMlsSubset Φ B (P.predictedSet ω)ᶜ (P.predictedSet ω)
              (unknownQualityStageEps j) = none := by
      intro k
      simp only [List.all_eq_true, List.mem_range, Option.isNone_iff_eq_none, Finset.mem_Icc]
      exact ⟨fun h j ⟨hj1, hj2⟩ ↦ by simpa [Nat.sub_add_cancel hj1] using h (j - 1) (by omega),
        fun h j hj ↦ h (j + 1) ⟨by omega, by omega⟩⟩
    simp only [unknownQualityMlsCost, stageFn, fallbackFn, stagePred, m, Nat.add_sub_cancel,
      Set.indicator, Set.mem_ofPred_eq, hall_iff]
  rw [hcost_split]
  have hint_each : ∀ i ∈ Finset.Icc 1 m, Integrable (stageFn i) μ := fun i _ ↦
    (integrable_comp_predictedSet P fun U ↦
      noisyMlsSubsetCost Φ B Uᶜ U (unknownQualityStageEps i)).indicator
      (measurableSet_comp_predictedSet P (stagePred i))
  have hint_sum : Integrable (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, stageFn i ω) μ :=
    integrable_finsetSum _ hint_each
  have hint_fb : Integrable fallbackFn μ :=
    (integrable_const (classicalMlsSubsetCost B)).indicator
      (measurableSet_comp_predictedSet P (stagePred (m + 1)))
  rw [integral_add hint_sum hint_fb, MeasureTheory.integral_finsetSum _ hint_each]
  have hstage_le : ∀ i ∈ Finset.Icc 1 m,
      ∫ ω, stageFn i ω ∂μ ≤
        (40 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4 * α₁ ^ n * subE * (polyCost + 1) := fun i hi ↦
    unknownQualityMls_stage_integral_le Φ hc hpoly B P hS hind (Finset.mem_Icc.mp hi).1
  have hfb_le : ∫ ω, fallbackFn ω ∂μ ≤
      9 * ((n : ℝ) + 1) ^ 4 * α₁ ^ n * subE * (polyCost + 1) := by
    simpa only [fallbackFn, stagePred, m, Nat.add_sub_cancel] using
      unknownQualityMls_fallback_integral_le Φ hc hpoly B P hS hind
  have hm_le : (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast unknownQualityNumStages_le_add_one n
  have hsum_le : ∑ i ∈ Finset.Icc 1 m, ∫ ω, stageFn i ω ∂μ ≤
      (40 / 3 : ℝ) * ((n : ℝ) + 1) ^ 5 * α₁ ^ n * subE * (polyCost + 1) := by
    calc ∑ i ∈ Finset.Icc 1 m, ∫ ω, stageFn i ω ∂μ
        ≤ ∑ _i ∈ Finset.Icc 1 m,
            (40 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4 * α₁ ^ n * subE * (polyCost + 1) :=
          Finset.sum_le_sum hstage_le
      _ = (m : ℝ) * ((40 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4 * α₁ ^ n * subE * (polyCost + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.Icc 1 m).card = m := by simp [Nat.card_Icc]
          rw [hcard]
      _ ≤ ((n : ℝ) + 1) * ((40 / 3 : ℝ) * ((n : ℝ) + 1) ^ 4 * α₁ ^ n * subE * (polyCost + 1)) :=
          mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ = (40 / 3 : ℝ) * ((n : ℝ) + 1) ^ 5 * α₁ ^ n * subE * (polyCost + 1) := by ring
  have hfb_le5 : ∫ ω, fallbackFn ω ∂μ ≤
      9 * ((n : ℝ) + 1) ^ 5 * α₁ ^ n * subE * (polyCost + 1) := by
    have hpow45 : ((n : ℝ) + 1) ^ 4 ≤ ((n : ℝ) + 1) ^ 5 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc ((n : ℝ) + 1) ^ 4 = ((n : ℝ) + 1) ^ 4 * 1 := (mul_one _).symm
        _ ≤ ((n : ℝ) + 1) ^ 4 * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((n : ℝ) + 1) ^ 5 := by ring
    have hstep := mul_le_mul_of_nonneg_left hpow45 (by norm_num : (0 : ℝ) ≤ 9)
    have hstep2 := mul_le_mul_of_nonneg_right hstep
      (by positivity : 0 ≤ α₁ ^ n * subE * (polyCost + 1))
    linarith
  have htot : (∑ i ∈ Finset.Icc 1 m, ∫ ω, stageFn i ω ∂μ) + ∫ ω, fallbackFn ω ∂μ ≤
      23 * ((n : ℝ) + 1) ^ 5 * (α₁ ^ n * subE) * (polyCost + 1) := by
    have hnonneg : 0 ≤ ((n : ℝ) + 1) ^ 5 * α₁ ^ n * subE * (polyCost + 1) := by positivity
    linarith
  have habs := hC0 n
  have hfinal := mul_le_mul_of_nonneg_left habs
    (by positivity : 0 ≤ 23 * ((n : ℝ) + 1) ^ 5)
  have hfinal2 := mul_le_mul_of_nonneg_right hfinal (by positivity : 0 ≤ polyCost + 1)
  linarith

end UnknownQualityAlgorithms

/-! ### 4. Joint Non-Vacuity Witness on Non-Degenerate Intended Domain -/

section NonVacuityWitness

/-- Concrete single-coordinate biased Bernoulli measure on `Bool` assigning probability `3/4` to
`true` and `1/4` to `false`. -/
private noncomputable def biasedBoolMeasure : Measure Bool :=
  (3 / 4 : ENNReal) • Measure.dirac true + (1 / 4 : ENNReal) • Measure.dirac false

private lemma isProbabilityMeasure_biasedBoolMeasure :
    IsProbabilityMeasure biasedBoolMeasure := by
  constructor
  simp only [biasedBoolMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.add_div, (by norm_num : (3 : ENNReal) + 1 = 4),
    ENNReal.div_self (by norm_num) (by norm_num)]

/-- Concrete non-degenerate joint-hypothesis non-vacuity witness for
`thm_exhaustive_search_with_predictions`, `thm_noisy_mls`, `thm_unknown_quality_exhaustive`, and
`thm_unknown_quality_mls`:
* Problem: Feedback Vertex Set on the complete graph `K₄` with budget `k = 2` (nontrivial: `∅`
  is infeasible, `{0, 1}` is feasible).
* Extension solver: sound and complete solver with `c = 2`, `polyCost = 16`.
* Predictor: genuine non-deterministic (`ε = 1/4`, per-coordinate correctness probability `3/4`)
  mutually independent (hence pairwise independent) noisy predictor on `Fin 4 → Bool` for target
  `{0, 1}`. -/
theorem noisy_algorithms_nonvacuity_witness :
    let Φ := feedbackVertexSetProblem (⊤ : SimpleGraph (Fin 4)) 2
    ∃ (μ : Measure (Fin 4 → Bool)) (_ : IsProbabilityMeasure μ)
      (B : ExtensionSolver Φ 2 16)
      (P : NoisyPredictor μ 4 ({0, 1} : Finset (Fin 4)) (1 / 4)),
      Φ.feasible ({0, 1} : Finset (Fin 4)) ∧
      ¬ Φ.feasible (∅ : Finset (Fin 4)) ∧
      (B.run ∅ 2).isSome ∧
      μ.real {ω | P.predict 0 ω = true} = 3 / 4 ∧
      P.IsMutuallyIndep ∧
      P.IsPairwiseIndep := by
  have : IsProbabilityMeasure biasedBoolMeasure := isProbabilityMeasure_biasedBoolMeasure
  let Φ := feedbackVertexSetProblem (⊤ : SimpleGraph (Fin 4)) 2
  -- Build a sound & complete `ExtensionSolver Φ 2 16`.
  let runB : Finset (Fin 4) → ℕ → Option (Finset (Fin 4)) := fun X r ↦
    (Finset.univ : Finset (Finset (Fin 4))).toList.findSome? fun Y ↦
      if Disjoint X Y ∧ Y.card ≤ r ∧ Φ.feasible (X ∪ Y) then some Y else none
  let B : ExtensionSolver Φ 2 16 :=
    { run := runB
      sound := fun X r Y hY ↦ by
        simp only [runB, List.findSome?_eq_some_iff] at hY
        rcases hY with ⟨_, Y', _, _, hY', _⟩
        split_ifs at hY' with hcond
        cases hY'
        exact hcond
      complete := fun X r hExt ↦ by
        obtain ⟨Y, hY⟩ := (Φ.hasExtension_iff X r).mp hExt
        exact list_findSome?_isSome_of_mem
          (Finset.mem_toList.mpr (Finset.mem_univ Y)) (by simp [hY])
      cost := fun _ _ ↦ 16
      cost_nonneg := fun _ _ ↦ by norm_num
      cost_le := fun _ r ↦ by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        linarith }
  -- Build a mutually independent noisy predictor with `ε = 1/4` for `{0, 1} ⊆ Fin 4`.
  let μ : Measure (Fin 4 → Bool) := Measure.pi fun _ : Fin 4 ↦ biasedBoolMeasure
  let target : Finset (Fin 4) := {0, 1}
  let pred : Fin 4 → (Fin 4 → Bool) → Bool := fun i ω ↦
    if i ∈ target then ω i else !(ω i)
  have hmeas_pred : ∀ i, Measurable (pred i) := by
    intro i
    have heval : Measurable (fun ω : Fin 4 → Bool ↦ ω i) := measurable_pi_apply i
    by_cases hi : i ∈ target
    · have hfn : pred i = fun ω : Fin 4 → Bool ↦ ω i := by
        funext ω; simp [pred, hi]
      rw [hfn]; exact heval
    · have hfn : pred i = Bool.not ∘ fun ω : Fin 4 → Bool ↦ ω i := by
        funext ω; simp [pred, hi]
      rw [hfn]; exact (measurable_of_finite Bool.not).comp heval
  have hacc_eq : ∀ i, μ.real {ω | pred i ω = decide (i ∈ target)} = 3 / 4 := by
    intro i
    have hset : {ω : Fin 4 → Bool | pred i ω = decide (i ∈ target)} =
        (fun ω : Fin 4 → Bool ↦ ω i) ⁻¹' {true} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, pred]
      by_cases hi : i ∈ target <;> cases h : ω i <;> simp [hi]
    rw [hset]
    have hmp := measurePreserving_eval (fun _ : Fin 4 ↦ biasedBoolMeasure) i
    have hmeas_eq : μ ((fun ω : Fin 4 → Bool ↦ ω i) ⁻¹' {true}) = biasedBoolMeasure {true} := by
      rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton true), hmp.map_eq]
    rw [Measure.real, hmeas_eq]
    have hval : biasedBoolMeasure {true} = 3 / 4 := by
      simp [biasedBoolMeasure, Measure.dirac_apply' _ (measurableSet_singleton _)]
    rw [hval]
    norm_num
  let P : NoisyPredictor μ 4 target (1 / 4) :=
    { predict := pred
      measurable_predict := hmeas_pred
      eps_pos := by norm_num
      eps_le_half := by norm_num
      accuracy := fun i ↦ by rw [hacc_eq i]; norm_num }
  have hind : P.IsMutuallyIndep := by
    refine NoisyPredictor.IsMutuallyIndep.of_iIndepFun ?_
    have hpi : iIndepFun (fun i (ω : Fin 4 → Bool) ↦ ω i) μ :=
      iIndepFun_pi (fun _ ↦ aemeasurable_id)
    have hcomp := hpi.comp (fun i (b : Bool) ↦ if i ∈ target then b else !b)
      (fun _ ↦ measurable_of_finite _)
    have heq :
        (fun i ↦ (fun b : Bool ↦ if i ∈ target then b else !b) ∘ fun ω : Fin 4 → Bool ↦ ω i) =
          P.predict := by
      ext i ω; rfl
    rwa [heq] at hcomp
  have hfeas01 : Φ.feasible target := by
    rw [feedbackVertexSetProblem_feasible_iff]
    refine ⟨by decide, ?_⟩
    intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hcard : c.support.tail.length ≤ Fintype.card {x : Fin 4 | x ∉ target} :=
      hc.support_nodup.length_le_card
    have htail : c.support.tail.length = c.length := by simp [SimpleGraph.Walk.length_support]
    have hsub : Fintype.card {x : Fin 4 | x ∉ target} = 2 := by decide
    omega
  have hnfeas0 : ¬ Φ.feasible (∅ : Finset (Fin 4)) := by
    rw [feedbackVertexSetProblem_feasible_iff]
    intro ⟨_, hacyc⟩
    let v0 : {x : Fin 4 | x ∉ (∅ : Finset (Fin 4))} := ⟨0, by simp⟩
    let v1 : {x : Fin 4 | x ∉ (∅ : Finset (Fin 4))} := ⟨1, by simp⟩
    let v2 : {x : Fin 4 | x ∉ (∅ : Finset (Fin 4))} := ⟨2, by simp⟩
    have h01 : ((⊤ : SimpleGraph (Fin 4)).induce {x : Fin 4 | x ∉ (∅ : Finset (Fin 4))}).Adj
        v0 v1 := by change (0 : Fin 4) ≠ 1; decide
    have h12 : ((⊤ : SimpleGraph (Fin 4)).induce {x : Fin 4 | x ∉ (∅ : Finset (Fin 4))}).Adj
        v1 v2 := by change (1 : Fin 4) ≠ 2; decide
    have h20 : ((⊤ : SimpleGraph (Fin 4)).induce {x : Fin 4 | x ∉ (∅ : Finset (Fin 4))}).Adj
        v2 v0 := by change (2 : Fin 4) ≠ 0; decide
    let w : ((⊤ : SimpleGraph (Fin 4)).induce {x : Fin 4 | x ∉ (∅ : Finset (Fin 4))}).Walk
        v0 v0 :=
      SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h20 .nil))
    have hcyc : w.IsCycle := by
      refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩
      · simp only [w, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
          and_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro h <;>
          exact absurd (congrArg (Sym2.map Subtype.val) h) (by decide)
      · simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
          List.nodup_nil, and_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro h <;> exact absurd (congrArg Subtype.val h) (by decide)
    exact hacyc w hcyc
  have hB_run : (B.run ∅ 2).isSome := by
    have hExt : Φ.HasExtension ∅ 2 := by
      rw [Φ.hasExtension_iff]
      exact ⟨target, Finset.disjoint_empty_left _, by decide, by simpa using hfeas01⟩
    exact B.complete ∅ 2 hExt
  have hprob0 : μ.real {ω | P.predict 0 ω = true} = 3 / 4 := by
    simpa [P, target] using hacc_eq 0
  exact ⟨μ, inferInstance, B, P, hfeas01, hnfeas0, hB_run, hprob0, hind, hind.isPairwiseIndep⟩

end NonVacuityWitness

end Papers.arxiv_2606_18807
