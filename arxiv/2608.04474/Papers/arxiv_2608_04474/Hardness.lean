module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ş. İlker Birbil, Wenhao Chi, "Local
   Violation Certification for Linear Predict-Then-Optimize Pipelines", arXiv:2608.04474 (v1),
   https://arxiv.org/abs/2608.04474. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2608_04474.Defs

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum

/-!
# Hardness of Scenario Generation (`arXiv:2608.04474v1`)

This module formalizes the sample-complexity lower bound for scenario-generation estimation of
violation rates in Predict-Then-Optimize pipelines under standard Lean axioms, corresponding to
Section 3 of Ş. İlker Birbil and Wenhao Chi, *"Local Violation Certification for Linear
Predict-Then-Optimize Pipelines"* (`arXiv:2608.04474v1`).

## Main declarations

- **Sample-fraction estimator**: `sampleViolationFraction`, `sampleViolationFraction_eq_card_div`,
  `integral_sampleViolationFraction_eq_violationRate`.
- **Zero-violation probability lower bounds**: `pow_one_sub_ge_exp_neg_two_mul`,
  `two_mul_lt_pow_one_sub`, `prob_sampleViolationFraction_eq_zero`,
  `two_mul_lt_prob_sampleViolationFraction_eq_zero`.
- **Two-hypothesis impossibility and `Ω(1 / ν₀)` sample complexity**:
  `lower_bound_randomized`, `lower_bound_deterministic`, `lower_bound_estimator`,
  `sample_complexity_omega`, `sample_complexity_omega_randomized`.
- **Localized perturbation corollaries**:
  `integral_sampleViolationFraction_localInputDist`,
  `localInputDist_prob_sampleViolationFraction_eq_zero`, `local_lower_bound`,
  `local_sample_complexity_omega`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.04474v1`), Section 3:
- : `sampleViolationFraction`, `sampleViolationFraction_eq_sum_indicator`,
  `sampleViolationFraction_eq_card_div`, and `integral_sampleViolationFraction_eq_violationRate`.
- , , :
  `exp_neg_mul_div_one_sub_le_pow_one_sub`, `exp_neg_two_mul_le_exp_neg_mul_div_one_sub`,
  `pow_one_sub_ge_exp_neg_two_mul`, `prob_sampleViolationFraction_eq_zero`, and
  `two_mul_lt_prob_sampleViolationFraction_eq_zero`.
- , : `two_mul_lt_pow_one_sub`,
  `lower_bound_randomized`, `lower_bound_deterministic`, `lower_bound_estimator`,
  `sample_complexity_omega`, and `sample_complexity_omega_randomized`.
- Localized barrier for perturbation distributions (Section 3, localized perturbation
  discussion): `integral_sampleViolationFraction_localInputDist`,
  `localInputDist_prob_sampleViolationFraction_eq_zero`, `local_lower_bound`, and
  `local_sample_complexity_omega`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_04474

open MeasureTheory Set
open scoped ENNReal

/-! ### 1. Sample-Fraction Estimator and Unbiasedness -/

section SampleEstimator

variable {X D Z : Type*}

/-- Empirical violation-fraction estimator `(1 / M) * ∑ i, V (xs i)` computed from `M` samples
`xs : Fin M → X`. -/
def sampleViolationFraction (g : X → Z → ℝ) (θ : X → D) (z : D → Z) (M : ℕ)
    (xs : Fin M → X) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, violationIndicator g θ z (xs i)

lemma sampleViolationFraction_def (g : X → Z → ℝ) (θ : X → D) (z : D → Z) (M : ℕ) :
    sampleViolationFraction g θ z M =
      fun xs ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, violationIndicator g θ z (xs i) := by
  rfl

@[simp, grind =]
lemma sampleViolationFraction_apply (g : X → Z → ℝ) (θ : X → D) (z : D → Z) (M : ℕ)
    (xs : Fin M → X) :
    sampleViolationFraction g θ z M xs =
      (M : ℝ)⁻¹ * ∑ i : Fin M, violationIndicator g θ z (xs i) := by
  rfl

lemma sampleViolationFraction_nonneg (g : X → Z → ℝ) (θ : X → D) (z : D → Z) (M : ℕ)
    (xs : Fin M → X) :
    0 ≤ sampleViolationFraction g θ z M xs := by
  rw [sampleViolationFraction_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) ?_
  exact Finset.sum_nonneg fun i _ ↦ violationIndicator_nonneg g θ z (xs i)

lemma sampleViolationFraction_le_one (g : X → Z → ℝ) (θ : X → D) (z : D → Z) (M : ℕ)
    (xs : Fin M → X) :
    sampleViolationFraction g θ z M xs ≤ 1 := by
  rw [sampleViolationFraction_apply]
  by_cases hM : M = 0
  · subst hM
    simp
  · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hsum : ∑ i : Fin M, violationIndicator g θ z (xs i) ≤ (M : ℝ) := by
      calc
        ∑ i : Fin M, violationIndicator g θ z (xs i)
            ≤ ∑ _i : Fin M, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ violationIndicator_le_one g θ z (xs i)
        _ = (M : ℝ) := by simp
    calc
      (M : ℝ)⁻¹ * ∑ i : Fin M, violationIndicator g θ z (xs i)
          ≤ (M : ℝ)⁻¹ * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hM_pos.le)
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'

lemma violationIndicator_eq_zero_iff {g : X → Z → ℝ} {θ : X → D} {z : D → Z} {x : X} :
    violationIndicator g θ z x = 0 ↔ x ∉ violationSet Set.univ g θ z := by
  rw [violationIndicator_eq_indicator_violationSet]
  by_cases hx : x ∈ violationSet Set.univ g θ z
  · simp [hx]
  · simp [hx]

lemma sampleViolationFraction_eq_zero_iff (g : X → Z → ℝ) (θ : X → D) (z : D → Z) (M : ℕ)
    (xs : Fin M → X) :
    sampleViolationFraction g θ z M xs = 0 ↔ ∀ i : Fin M, xs i ∉ violationSet Set.univ g θ z := by
  rw [sampleViolationFraction_apply]
  by_cases hM : M = 0
  · subst hM
    simp [IsEmpty.forall_iff]
  · have hM_ne : (M : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hM)
    rw [mul_eq_zero, or_iff_right hM_ne,
      Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ violationIndicator_nonneg g θ z (xs i)]
    simp [violationIndicator_eq_zero_iff]

/-- Rewrites the empirical violation fraction in terms of set indicators of the violation set. -/
lemma sampleViolationFraction_eq_sum_indicator (g : X → Z → ℝ) (θ : X → D) (z : D → Z) (M : ℕ)
    (xs : Fin M → X) :
    sampleViolationFraction g θ z M xs =
      (M : ℝ)⁻¹ *
        ∑ i : Fin M, (violationSet Set.univ g θ z).indicator (fun _ ↦ (1 : ℝ)) (xs i) := by
  rw [sampleViolationFraction_apply, violationIndicator_eq_indicator_violationSet]

/-- Expresses `sampleViolationFraction` as the count of violating draws divided by `M`. -/
lemma sampleViolationFraction_eq_card_div (g : X → Z → ℝ) (θ : X → D) (z : D → Z) (M : ℕ)
    (xs : Fin M → X)
    [DecidablePred fun i : Fin M ↦ xs i ∈ violationSet Set.univ g θ z] :
    sampleViolationFraction g θ z M xs =
      ((Finset.univ.filter fun i : Fin M ↦
        xs i ∈ violationSet Set.univ g θ z).card : ℝ) / M := by
  rw [sampleViolationFraction_eq_sum_indicator, div_eq_inv_mul]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : xs i ∈ violationSet Set.univ g θ z <;> simp [hi]

lemma measurable_violationIndicator [MeasurableSpace X] {g : X → Z → ℝ} {θ : X → D} {z : D → Z}
    (hS : MeasurableSet (violationSet Set.univ g θ z)) :
    Measurable (violationIndicator g θ z) := by
  rw [violationIndicator_eq_indicator_violationSet]
  exact measurable_const.indicator hS

lemma integrable_violationIndicator [MeasurableSpace X] (P : Measure X) [IsFiniteMeasure P]
    {g : X → Z → ℝ} {θ : X → D} {z : D → Z}
    (hS : MeasurableSet (violationSet Set.univ g θ z)) :
    Integrable (violationIndicator g θ z) P := by
  rw [violationIndicator_eq_indicator_violationSet, integrable_indicator_iff hS]
  exact integrableOn_const

lemma measurable_sampleViolationFraction [MeasurableSpace X] {g : X → Z → ℝ} {θ : X → D}
    {z : D → Z} (hS : MeasurableSet (violationSet Set.univ g θ z)) (M : ℕ) :
    Measurable (sampleViolationFraction g θ z M) := by
  rw [sampleViolationFraction_def]
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact (measurable_violationIndicator hS).comp (measurable_pi_apply i)

lemma integrable_sampleViolationFraction [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {g : X → Z → ℝ} {θ : X → D} {z : D → Z}
    (hS : MeasurableSet (violationSet Set.univ g θ z)) (M : ℕ) :
    Integrable (sampleViolationFraction g θ z M) (Measure.pi fun _ : Fin M ↦ P) := by
  refine Integrable.of_mem_Icc 0 1 (measurable_sampleViolationFraction hS M).aemeasurable ?_
  exact Filter.Eventually.of_forall fun xs ↦
    ⟨sampleViolationFraction_nonneg g θ z M xs, sampleViolationFraction_le_one g θ z M xs⟩

/-- Unbiasedness of the scenario-generation estimator: for `0 < M` i.i.d. draws from a
probability measure `P`, the expectation of `sampleViolationFraction` equals `violationRate`. -/
theorem integral_sampleViolationFraction_eq_violationRate [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (g : X → Z → ℝ) (θ : X → D) (z : D → Z)
    (hS : MeasurableSet (violationSet Set.univ g θ z)) {M : ℕ} (hM : 0 < M) :
    ∫ xs, sampleViolationFraction g θ z M xs ∂Measure.pi (fun _ : Fin M ↦ P) =
      violationRate P (violationSet Set.univ g θ z) := by
  simp_rw [sampleViolationFraction_apply]
  rw [integral_const_mul, integral_finsetSum]
  · have hcoord : ∀ i : Fin M,
        ∫ xs, violationIndicator g θ z (xs i) ∂Measure.pi (fun _ : Fin M ↦ P) =
          violationRate P (violationSet Set.univ g θ z) := by
      intro i
      rw [integral_comp_eval (measurable_violationIndicator hS).aestronglyMeasurable,
        integral_violationIndicator_eq_violationRate P g θ z hS]
    simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), one_mul]
  · intro i _
    exact integrable_comp_eval (integrable_violationIndicator P hS)

end SampleEstimator

/-! ### 2. Exponential and Zero-Violation Probability Lower Bounds -/

section ExponentialBounds

/-- Step (i) logarithmic inequality: for `t < 1`, `-t / (1 - t) ≤ log (1 - t)`. -/
lemma neg_div_one_sub_le_log_one_sub {t : ℝ} (ht : t < 1) :
    -t / (1 - t) ≤ Real.log (1 - t) := by
  have hpos : 0 < 1 - t := sub_pos.mpr ht
  have hinv_pos : 0 < (1 - t)⁻¹ := inv_pos.mpr hpos
  have hlog : Real.log (1 - t)⁻¹ ≤ (1 - t)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
  have hdiff : (1 - t)⁻¹ - 1 = t / (1 - t) := by
    field_simp [hpos.ne']
    ring
  rw [Real.log_inv, hdiff] at hlog
  linarith [show -t / (1 - t) = -(t / (1 - t)) by ring]

/-- Step (i) exponential inequality: for `ν₀ < 1`, `exp (-M * ν₀ / (1 - ν₀)) ≤ (1 - ν₀) ^ M`. -/
lemma exp_neg_mul_div_one_sub_le_pow_one_sub {ν₀ : ℝ} (hν₀ : ν₀ < 1) (M : ℕ) :
    Real.exp (-((M : ℝ) * ν₀) / (1 - ν₀)) ≤ (1 - ν₀) ^ M := by
  have hpos : 0 < 1 - ν₀ := sub_pos.mpr hν₀
  have hpow_pos : 0 < (1 - ν₀) ^ M := pow_pos hpos M
  rw [← Real.exp_log hpow_pos, Real.log_pow]
  refine Real.exp_le_exp.mpr ?_
  calc
    -((M : ℝ) * ν₀) / (1 - ν₀) = (M : ℝ) * (-ν₀ / (1 - ν₀)) := by ring
    _ ≤ (M : ℝ) * Real.log (1 - ν₀) :=
      mul_le_mul_of_nonneg_left (neg_div_one_sub_le_log_one_sub hν₀) (Nat.cast_nonneg M)

/-- Step (ii) monotonicity bound: for `ν₀ ∈ [0, 1 / 2]`,
`exp (-2 * M * ν₀) ≤ exp (-M * ν₀ / (1 - ν₀))`. -/
lemma exp_neg_two_mul_le_exp_neg_mul_div_one_sub {ν₀ : ℝ} (hν₀_nonneg : 0 ≤ ν₀)
    (hν₀_le : ν₀ ≤ 1 / 2) (M : ℕ) :
    Real.exp (-2 * (M : ℝ) * ν₀) ≤ Real.exp (-((M : ℝ) * ν₀) / (1 - ν₀)) := by
  refine Real.exp_le_exp.mpr ?_
  have hhalf : (1 / 2 : ℝ) ≤ 1 - ν₀ := by linarith
  have hinv : (1 - ν₀)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hmul : (M : ℝ) * ν₀ / (1 - ν₀) ≤ 2 * (M : ℝ) * ν₀ := by
    rw [div_eq_mul_inv]
    calc
      (M : ℝ) * ν₀ * (1 - ν₀)⁻¹ ≤ (M : ℝ) * ν₀ * 2 :=
        mul_le_mul_of_nonneg_left hinv (mul_nonneg (Nat.cast_nonneg M) hν₀_nonneg)
      _ = 2 * (M : ℝ) * ν₀ := by ring
  linarith [show -((M : ℝ) * ν₀) / (1 - ν₀) = -((M : ℝ) * ν₀ / (1 - ν₀)) by ring]

/-- Lower bound `(1 - ν₀) ^ M ≥ exp (-2 * M * ν₀)` valid for all `ν₀ ∈ [0, 1 / 2]` and `M : ℕ`. -/
theorem pow_one_sub_ge_exp_neg_two_mul {ν₀ : ℝ} (hν₀_nonneg : 0 ≤ ν₀) (hν₀_le : ν₀ ≤ 1 / 2)
    (M : ℕ) :
    Real.exp (-2 * (M : ℝ) * ν₀) ≤ (1 - ν₀) ^ M :=
  (exp_neg_two_mul_le_exp_neg_mul_div_one_sub hν₀_nonneg hν₀_le M).trans
    (exp_neg_mul_div_one_sub_le_pow_one_sub (by linarith) M)

/-- When `ν₀ ∈ (0, 1 / 2]`, `δ ∈ (0, 1 / 2)`, and `M < log (1 / (2 * δ)) / (2 * ν₀)`, we have
`2 * δ < (1 - ν₀) ^ M`. -/
theorem two_mul_lt_pow_one_sub {ν₀ δ : ℝ} (hν₀ : ν₀ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {M : ℕ}
    (hM : (M : ℝ) < Real.log (1 / (2 * δ)) / (2 * ν₀)) :
    2 * δ < (1 - ν₀) ^ M := by
  have h2ν₀_pos : 0 < 2 * ν₀ := by linarith [hν₀.1]
  have h2δ_pos : 0 < 2 * δ := by linarith [hδ.1]
  have hinv_pos : 0 < 1 / (2 * δ) := div_pos zero_lt_one h2δ_pos
  have hmul : 2 * (M : ℝ) * ν₀ < Real.log (1 / (2 * δ)) := by
    have hlt := (lt_div_iff₀ h2ν₀_pos).mp hM
    linarith
  have hexp : 2 * δ < Real.exp (-2 * (M : ℝ) * ν₀) := by
    have hneg : -Real.log (1 / (2 * δ)) < -2 * (M : ℝ) * ν₀ := by linarith
    have hexp_lt := Real.exp_lt_exp.mpr hneg
    rwa [Real.exp_neg, Real.exp_log hinv_pos, one_div, inv_inv] at hexp_lt
  exact hexp.trans_le (pow_one_sub_ge_exp_neg_two_mul hν₀.1.le hν₀.2 M)

/-- Probability under `M` i.i.d. draws from `P` that no sample lies in a measurable set `S`. -/
lemma prob_pi_all_notMem_eq {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {S : Set X} (hS : MeasurableSet S) (M : ℕ) :
    (Measure.pi fun _ : Fin M ↦ P).real {xs : Fin M → X | ∀ i : Fin M, xs i ∉ S} =
      (1 - violationRate P S) ^ M := by
  have hset : {xs : Fin M → X | ∀ i : Fin M, xs i ∉ S} = Set.pi Set.univ fun _ : Fin M ↦ Sᶜ := by
    ext xs
    simp
  rw [measureReal_def, hset, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
    ENNReal.toReal_pow, ← measureReal_def, probReal_compl_eq_one_sub hS,
    violationRate_eq_measureReal]

/-- Under `M` i.i.d. draws from `P`, the event `{ν̂_M = 0}` has probability `(1 - ν) ^ M`. -/
theorem prob_sampleViolationFraction_eq_zero {X D Z : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (g : X → Z → ℝ) (θ : X → D) (z : D → Z)
    (hS : MeasurableSet (violationSet Set.univ g θ z)) (M : ℕ) :
    (Measure.pi fun _ : Fin M ↦ P).real
        {xs : Fin M → X | sampleViolationFraction g θ z M xs = 0} =
      (1 - violationRate P (violationSet Set.univ g θ z)) ^ M := by
  have hset :
      {xs : Fin M → X | sampleViolationFraction g θ z M xs = 0} =
        {xs : Fin M → X | ∀ i : Fin M, xs i ∉ violationSet Set.univ g θ z} := by
    ext xs
    exact sampleViolationFraction_eq_zero_iff g θ z M xs
  rw [hset]
  exact prob_pi_all_notMem_eq P hS M

/-- If `P` has violation rate `ν₀ ∈ (0, 1 / 2]` and `M < log (1 / (2 * δ)) / (2 * ν₀)`, then
the zero-violation event `{ν̂_M = 0}` has probability strictly greater than `2 * δ`. -/
theorem two_mul_lt_prob_sampleViolationFraction_eq_zero {X D Z : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (g : X → Z → ℝ) (θ : X → D) (z : D → Z)
    (hS : MeasurableSet (violationSet Set.univ g θ z)) {ν₀ δ : ℝ}
    (hrate : violationRate P (violationSet Set.univ g θ z) = ν₀)
    (hν₀ : ν₀ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {M : ℕ}
    (hM : (M : ℝ) < Real.log (1 / (2 * δ)) / (2 * ν₀)) :
    2 * δ <
      (Measure.pi fun _ : Fin M ↦ P).real
        {xs : Fin M → X | sampleViolationFraction g θ z M xs = 0} := by
  rw [prob_sampleViolationFraction_eq_zero P g θ z hS M, hrate]
  exact two_mul_lt_pow_one_sub hν₀ hδ hM

end ExponentialBounds

/-! ### 3. Two-Hypothesis Distinguishing Impossibility and `Ω(1 / ν₀)` Lower Bound -/

section LowerBound

section TwoPointMeasures

private lemma univ_pi_indicator_eq_prod {X : Type*} {M : ℕ} (s : Fin M → Set X) (f : Fin M → X) :
    (Set.pi Set.univ s).indicator (1 : (Fin M → X) → ℝ≥0∞) f =
      ∏ i : Fin M, (s i).indicator 1 (f i) := by
  by_cases hmem : ∀ i : Fin M, f i ∈ s i
  · have hmem' : f ∈ Set.pi Set.univ s := fun i _ ↦ hmem i
    rw [indicator_of_mem hmem', Pi.one_apply]
    exact Eq.symm (Finset.prod_eq_one fun i _ ↦ indicator_of_mem (hmem i) 1)
  · have hnot : f ∉ Set.pi Set.univ s := fun hmem' ↦ hmem fun i ↦ hmem' i (Set.mem_univ i)
    rw [indicator_of_notMem hnot]
    push Not at hmem
    rcases hmem with ⟨i, hi⟩
    exact Eq.symm (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi 1))

variable {X : Type*} [MeasurableSpace X]

private def altPointMeasure (x_safe x_viol : X) (ν₀ : ℝ) : Measure X :=
  ENNReal.ofReal (1 - ν₀) • Measure.dirac x_safe + ENNReal.ofReal ν₀ • Measure.dirac x_viol

private lemma isProbabilityMeasure_altPointMeasure {x_safe x_viol : X} {ν₀ : ℝ}
    (hν₀_nonneg : 0 ≤ ν₀) (hν₀_le : ν₀ ≤ 1) :
    IsProbabilityMeasure (altPointMeasure x_safe x_viol ν₀) := by
  rw [isProbabilityMeasure_iff]
  have h1 : 0 ≤ 1 - ν₀ := sub_nonneg.mpr hν₀_le
  simp only [altPointMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add h1 hν₀_nonneg]
  norm_num

private lemma violationRate_dirac_of_notMem {x_safe : X} {S : Set X} (hS : MeasurableSet S)
    (hx : x_safe ∉ S) :
    violationRate (Measure.dirac x_safe) S = 0 := by
  rw [violationRate_eq_measureReal, measureReal_def, Measure.dirac_apply' x_safe hS,
    indicator_of_notMem hx]
  simp

private lemma violationRate_altPointMeasure {x_safe x_viol : X} {S : Set X} (hS : MeasurableSet S)
    (hx_safe : x_safe ∉ S) (hx_viol : x_viol ∈ S) {ν₀ : ℝ} (hν₀_nonneg : 0 ≤ ν₀) :
    violationRate (altPointMeasure x_safe x_viol ν₀) S = ν₀ := by
  rw [violationRate_eq_measureReal, measureReal_def]
  simp only [altPointMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' x_safe hS, indicator_of_notMem hx_safe, mul_zero, zero_add,
    Measure.dirac_apply_of_mem hx_viol, mul_one, ENNReal.toReal_ofReal hν₀_nonneg]

private lemma pi_dirac_eq_dirac (x : X) (M : ℕ) :
    Measure.pi (fun _ : Fin M ↦ Measure.dirac x) = Measure.dirac (fun _ : Fin M ↦ x) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), univ_pi_indicator_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.dirac_apply' x (hs i)]

private lemma pi_altPointMeasure_eq_sum (x_safe x_viol : X) (ν₀ : ℝ) (M : ℕ) :
    Measure.pi (fun _ : Fin M ↦ altPointMeasure x_safe x_viol ν₀) =
      Measure.sum (fun b : Fin M → Bool ↦
        (∏ i : Fin M, if b i then ENNReal.ofReal ν₀ else ENNReal.ofReal (1 - ν₀)) •
          Measure.dirac (fun i : Fin M ↦ if b i then x_viol else x_safe)) := by
  have : IsFiniteMeasure (altPointMeasure x_safe x_viol ν₀) := by
    refine ⟨?_⟩
    simp only [altPointMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  refine Measure.pi_eq fun s hs ↦ ?_
  have hpi : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi hs
  rw [Measure.sum_apply _ hpi, tsum_fintype]
  have hterm : ∀ b : Fin M → Bool,
      ((∏ i : Fin M, if b i then ENNReal.ofReal ν₀ else ENNReal.ofReal (1 - ν₀)) •
          Measure.dirac (fun i : Fin M ↦ if b i then x_viol else x_safe)) (Set.pi Set.univ s) =
        ∏ i : Fin M,
          (if b i then ENNReal.ofReal ν₀ else ENNReal.ofReal (1 - ν₀)) *
            (s i).indicator 1 (if b i then x_viol else x_safe) := by
    intro b
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hpi,
      univ_pi_indicator_eq_prod, ← Finset.prod_mul_distrib]
  have hprod :
      (∑ b : Fin M → Bool,
          ∏ i : Fin M,
            (if b i then ENNReal.ofReal ν₀ else ENNReal.ofReal (1 - ν₀)) *
              (s i).indicator 1 (if b i then x_viol else x_safe)) =
        ∏ i : Fin M, ∑ c : Bool,
          (if c then ENNReal.ofReal ν₀ else ENNReal.ofReal (1 - ν₀)) *
            (s i).indicator 1 (if c then x_viol else x_safe) :=
    (Fintype.prod_sum (fun i (c : Bool) ↦
      (if c then ENNReal.ofReal ν₀ else ENNReal.ofReal (1 - ν₀)) *
        (s i).indicator 1 (if c then x_viol else x_safe))).symm
  simp_rw [hterm]
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]
  simp [altPointMeasure, Measure.dirac_apply' _ (hs i)]

private lemma pow_smul_pi_dirac_le_pi_altPointMeasure (x_safe x_viol : X) (ν₀ : ℝ) (M : ℕ) :
    (ENNReal.ofReal (1 - ν₀)) ^ M • Measure.pi (fun _ : Fin M ↦ Measure.dirac x_safe) ≤
      Measure.pi (fun _ : Fin M ↦ altPointMeasure x_safe x_viol ν₀) := by
  rw [pi_dirac_eq_dirac, pi_altPointMeasure_eq_sum]
  simpa using Measure.le_sum
    (fun b : Fin M → Bool ↦
      (∏ i : Fin M, if b i then ENNReal.ofReal ν₀ else ENNReal.ofReal (1 - ν₀)) •
        Measure.dirac (fun i : Fin M ↦ if b i then x_viol else x_safe))
    (fun _ : Fin M ↦ false)

private lemma log_inv_two_mul_div_two_pos {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < Real.log (1 / (2 * δ)) / 2 := by
  have hgt : 1 < 1 / (2 * δ) := by
    rw [one_lt_div (by linarith [hδ.1])]
    linarith [hδ.2]
  exact div_pos (Real.log_pos hgt) zero_lt_two

end TwoPointMeasures

/-- Randomized distinguishing impossibility: for any non-trivial measurable violation set `S`,
`ν₀ ∈ (0, 1 / 2]`, `δ ∈ (0, 1 / 2)`, and `M < log (1 / (2 * δ)) / (2 * ν₀)`, there exist two
probability distributions `P₀, P₁` with violation rates `0` and `ν₀` such that **no** measurable
randomized test `q : (Fin M → X) → ℝ` (`0 ≤ q ≤ 1`) achieves error `≤ δ` under both hypotheses;
in fact `err₀ + err₁ > 2 * δ` and `δ < err₀ ∨ δ < err₁`. -/
theorem lower_bound_randomized {X : Type*} [MeasurableSpace X] {S : Set X} (hS : MeasurableSet S)
    (hS_ne : S.Nonempty) (hSc_ne : Sᶜ.Nonempty) {ν₀ δ : ℝ}
    (hν₀ : ν₀ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {M : ℕ}
    (hM : (M : ℝ) < Real.log (1 / (2 * δ)) / (2 * ν₀)) :
    ∃ P₀ P₁ : Measure X,
      IsProbabilityMeasure P₀ ∧
      IsProbabilityMeasure P₁ ∧
      violationRate P₀ S = 0 ∧
      violationRate P₁ S = ν₀ ∧
      ∀ (q : (Fin M → X) → ℝ), Measurable q → (∀ xs, q xs ∈ Set.Icc 0 1) →
        let err₀ : ℝ := ∫ xs, q xs ∂Measure.pi (fun _ : Fin M ↦ P₀)
        let err₁ : ℝ := ∫ xs, (1 - q xs) ∂Measure.pi (fun _ : Fin M ↦ P₁)
        2 * δ < err₀ + err₁ ∧ (δ < err₀ ∨ δ < err₁) := by
  rcases hS_ne with ⟨x_viol, hx_viol⟩
  rcases hSc_ne with ⟨x_safe, hx_safe⟩
  have h1_nonneg : 0 ≤ 1 - ν₀ := sub_nonneg.mpr (hν₀.2.trans (by norm_num))
  let P₀ : Measure X := Measure.dirac x_safe
  let P₁ : Measure X := altPointMeasure x_safe x_viol ν₀
  have hP₁ : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_altPointMeasure hν₀.1.le (hν₀.2.trans (by norm_num))
  refine ⟨P₀, P₁, Measure.dirac.isProbabilityMeasure, hP₁,
    violationRate_dirac_of_notMem hS hx_safe,
    violationRate_altPointMeasure hS hx_safe hx_viol hν₀.1.le, fun q hq_meas hq_mem ↦ ?_⟩
  have hpi₀ : Measure.pi (fun _ : Fin M ↦ P₀) = Measure.dirac (fun _ : Fin M ↦ x_safe) :=
    pi_dirac_eq_dirac x_safe M
  have herr₀ : ∫ xs, q xs ∂Measure.pi (fun _ : Fin M ↦ P₀) = q (fun _ : Fin M ↦ x_safe) := by
    rw [hpi₀, integral_dirac' q _ hq_meas.stronglyMeasurable]
  have hint : Integrable (fun xs ↦ 1 - q xs) (Measure.pi fun _ : Fin M ↦ P₁) :=
    Integrable.of_mem_Icc 0 1 (measurable_const.sub hq_meas).aemeasurable
      (Filter.Eventually.of_forall fun xs ↦
        ⟨sub_nonneg.mpr (hq_mem xs).2, sub_le_self 1 (hq_mem xs).1⟩)
  have hmono := integral_mono_measure (pow_smul_pi_dirac_le_pi_altPointMeasure x_safe x_viol ν₀ M)
    (Filter.Eventually.of_forall fun xs ↦ sub_nonneg.mpr (hq_mem xs).2) hint
  have hlhs :
      ∫ xs, (1 - q xs) ∂((ENNReal.ofReal (1 - ν₀)) ^ M • Measure.pi fun _ : Fin M ↦ P₀) =
        (1 - ν₀) ^ M * (1 - q (fun _ : Fin M ↦ x_safe)) := by
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal h1_nonneg,
      hpi₀, integral_dirac' (fun xs ↦ 1 - q xs) _ (measurable_const.sub hq_meas).stronglyMeasurable]
  have hpow_le : (1 - ν₀) ^ M ≤ 1 := pow_le_one₀ h1_nonneg (by linarith [hν₀.1])
  have hq0_nn : 0 ≤ q (fun _ : Fin M ↦ x_safe) := (hq_mem _).1
  have hsum_gt :
      2 * δ <
        (∫ xs, q xs ∂Measure.pi fun _ : Fin M ↦ P₀) +
          ∫ xs, (1 - q xs) ∂Measure.pi fun _ : Fin M ↦ P₁ := by
    calc
      2 * δ < (1 - ν₀) ^ M := two_mul_lt_pow_one_sub hν₀ hδ hM
      _ = (1 - ν₀) ^ M * q (fun _ ↦ x_safe) +
            (1 - ν₀) ^ M * (1 - q (fun _ ↦ x_safe)) := by ring
      _ ≤ q (fun _ ↦ x_safe) + (1 - ν₀) ^ M * (1 - q (fun _ ↦ x_safe)) := by
          gcongr; nlinarith
      _ ≤ (∫ xs, q xs ∂Measure.pi fun _ ↦ P₀) +
            ∫ xs, (1 - q xs) ∂(Measure.pi fun _ ↦ P₁) := by
          rw [herr₀, ← hlhs]; gcongr
  refine ⟨hsum_gt, ?_⟩
  by_contra hnot
  push Not at hnot
  linarith

/-- Deterministic distinguishing impossibility: for any non-trivial measurable violation set `S`,
`ν₀ ∈ (0, 1 / 2]`, `δ ∈ (0, 1 / 2)`, and `M < log (1 / (2 * δ)) / (2 * ν₀)`, there exist two
probability distributions `P₀, P₁` with violation rates `0` and `ν₀` such that **no**
deterministic rule `dec : (Fin M → X) → Bool` achieves error `≤ δ` (equivalently, success
probability `≥ 1 - δ`) under both hypotheses. -/
theorem lower_bound_deterministic {X : Type*} [MeasurableSpace X] {S : Set X} (hS : MeasurableSet S)
    (hS_ne : S.Nonempty) (hSc_ne : Sᶜ.Nonempty) {ν₀ δ : ℝ}
    (hν₀ : ν₀ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {M : ℕ}
    (hM : (M : ℝ) < Real.log (1 / (2 * δ)) / (2 * ν₀)) :
    ∃ P₀ P₁ : Measure X,
      IsProbabilityMeasure P₀ ∧
      IsProbabilityMeasure P₁ ∧
      violationRate P₀ S = 0 ∧
      violationRate P₁ S = ν₀ ∧
      ∀ dec : (Fin M → X) → Bool,
        let err₀ : ℝ := (Measure.pi fun _ : Fin M ↦ P₀).real {xs | dec xs = true}
        let err₁ : ℝ := (Measure.pi fun _ : Fin M ↦ P₁).real {xs | dec xs = false}
        2 * δ < err₀ + err₁ ∧ (δ < err₀ ∨ δ < err₁) := by
  rcases hS_ne with ⟨x_viol, hx_viol⟩
  rcases hSc_ne with ⟨x_safe, hx_safe⟩
  have h1_nonneg : 0 ≤ 1 - ν₀ := sub_nonneg.mpr (hν₀.2.trans (by norm_num))
  let P₀ : Measure X := Measure.dirac x_safe
  let P₁ : Measure X := altPointMeasure x_safe x_viol ν₀
  have hP₁ : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_altPointMeasure hν₀.1.le (hν₀.2.trans (by norm_num))
  refine ⟨P₀, P₁, Measure.dirac.isProbabilityMeasure, hP₁,
    violationRate_dirac_of_notMem hS hx_safe,
    violationRate_altPointMeasure hS hx_safe hx_viol hν₀.1.le, fun dec ↦ ?_⟩
  have hpi₀ : Measure.pi (fun _ : Fin M ↦ P₀) = Measure.dirac (fun _ : Fin M ↦ x_safe) :=
    pi_dirac_eq_dirac x_safe M
  have hpow_gt : 2 * δ < (1 - ν₀) ^ M := two_mul_lt_pow_one_sub hν₀ hδ hM
  have hsum_gt :
      2 * δ <
        (Measure.pi fun _ : Fin M ↦ P₀).real {xs | dec xs = true} +
          (Measure.pi fun _ : Fin M ↦ P₁).real {xs | dec xs = false} := by
    cases hdec : dec (fun _ : Fin M ↦ x_safe)
    · have h1 : (ENNReal.ofReal (1 - ν₀)) ^ M ≤
          (Measure.pi fun _ : Fin M ↦ P₁) {xs | dec xs = false} := by
        have hdir : (Measure.pi fun _ : Fin M ↦ P₀) {xs | dec xs = false} = 1 := by
          rw [hpi₀]; exact Measure.dirac_apply_of_mem hdec
        have hle := pow_smul_pi_dirac_le_pi_altPointMeasure x_safe x_viol ν₀ M {xs | dec xs = false}
        change ((ENNReal.ofReal (1 - ν₀)) ^ M • Measure.pi fun _ : Fin M ↦ P₀)
            {xs | dec xs = false} ≤
          (Measure.pi fun _ : Fin M ↦ P₁) {xs | dec xs = false} at hle
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hdir, mul_one] at hle
        exact hle
      have herr₁_ge : (1 - ν₀) ^ M ≤
          (Measure.pi fun _ : Fin M ↦ P₁).real {xs | dec xs = false} := by
        rw [measureReal_def, ← ENNReal.toReal_ofReal h1_nonneg, ← ENNReal.toReal_pow]
        exact ENNReal.toReal_mono (measure_ne_top _ _) h1
      linarith [measureReal_nonneg (μ := Measure.pi fun _ : Fin M ↦ P₀) (s := {xs | dec xs = true})]
    · have herr₀_eq : (Measure.pi fun _ : Fin M ↦ P₀).real {xs | dec xs = true} = 1 := by
        rw [measureReal_def, hpi₀, Measure.dirac_apply_of_mem hdec]; simp
      linarith [hδ.2,
        measureReal_nonneg (μ := Measure.pi fun _ : Fin M ↦ P₁) (s := {xs | dec xs = false})]
  refine ⟨hsum_gt, ?_⟩
  by_contra hnot
  push Not at hnot
  linarith

/-- Estimator-based distinguishing impossibility: no real-valued estimator `est : (Fin M → X) → ℝ`
combined with a decision rule `rule : ℝ → Bool` distinguishes `H₀ : ν = 0` from `H₁ : ν = ν₀`
with error `≤ δ` under both hypotheses when `M < log (1 / (2 * δ)) / (2 * ν₀)`. -/
theorem lower_bound_estimator {X : Type*} [MeasurableSpace X] {S : Set X} (hS : MeasurableSet S)
    (hS_ne : S.Nonempty) (hSc_ne : Sᶜ.Nonempty) {ν₀ δ : ℝ}
    (hν₀ : ν₀ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {M : ℕ}
    (hM : (M : ℝ) < Real.log (1 / (2 * δ)) / (2 * ν₀)) :
    ∃ P₀ P₁ : Measure X,
      IsProbabilityMeasure P₀ ∧
      IsProbabilityMeasure P₁ ∧
      violationRate P₀ S = 0 ∧
      violationRate P₁ S = ν₀ ∧
      ∀ (est : (Fin M → X) → ℝ) (rule : ℝ → Bool),
        let err₀ : ℝ := (Measure.pi fun _ : Fin M ↦ P₀).real {xs | rule (est xs) = true}
        let err₁ : ℝ := (Measure.pi fun _ : Fin M ↦ P₁).real {xs | rule (est xs) = false}
        2 * δ < err₀ + err₁ ∧ (δ < err₀ ∨ δ < err₁) := by
  obtain ⟨P₀, P₁, hP₀, hP₁, hr₀, hr₁, hdec⟩ :=
    lower_bound_deterministic hS hS_ne hSc_ne hν₀ hδ hM
  exact ⟨P₀, P₁, hP₀, hP₁, hr₀, hr₁, fun est rule ↦ hdec (fun xs ↦ rule (est xs))⟩

/-- Asymptotic `Ω(1 / ν₀)` sample-complexity lower bound: for any confidence level `1 - δ` with
`δ ∈ (0, 1 / 2)`, there is `c > 0` (`c = log (1 / (2 * δ)) / 2`) such that any deterministic
decision rule distinguishing rate `0` from rate `ν₀ ∈ (0, 1 / 2]` with error `≤ δ` under both
hypotheses requires `M ≥ c / ν₀`. -/
theorem sample_complexity_omega {X : Type*} [MeasurableSpace X] {S : Set X} (hS : MeasurableSet S)
    (hS_ne : S.Nonempty) (hSc_ne : Sᶜ.Nonempty) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ c > 0, ∀ {ν₀ : ℝ}, ν₀ ∈ Set.Ioc (0 : ℝ) (1 / 2) → ∀ {M : ℕ} (dec : (Fin M → X) → Bool),
      (∀ P₀ P₁ : Measure X, IsProbabilityMeasure P₀ → IsProbabilityMeasure P₁ →
        violationRate P₀ S = 0 → violationRate P₁ S = ν₀ →
        (Measure.pi fun _ : Fin M ↦ P₀).real {xs | dec xs = true} ≤ δ ∧
          (Measure.pi fun _ : Fin M ↦ P₁).real {xs | dec xs = false} ≤ δ) →
      c / ν₀ ≤ (M : ℝ) := by
  refine ⟨Real.log (1 / (2 * δ)) / 2, log_inv_two_mul_div_two_pos hδ, ?_⟩
  intro ν₀ hν₀ M dec hdist
  by_contra hlt
  push Not at hlt
  have hM : (M : ℝ) < Real.log (1 / (2 * δ)) / (2 * ν₀) := by
    rwa [show Real.log (1 / (2 * δ)) / (2 * ν₀) = (Real.log (1 / (2 * δ)) / 2) / ν₀ by ring]
  obtain ⟨P₀, P₁, hP₀, hP₁, hr₀, hr₁, hfail⟩ :=
    lower_bound_deterministic hS hS_ne hSc_ne hν₀ hδ hM
  have herr := hdist P₀ P₁ hP₀ hP₁ hr₀ hr₁
  rcases (hfail dec).2 with h0 | h1
  · exact not_le_of_gt h0 herr.1
  · exact not_le_of_gt h1 herr.2

/-- Asymptotic `Ω(1 / ν₀)` sample-complexity lower bound for measurable randomized decision
rules `q : (Fin M → X) → ℝ` (`0 ≤ q ≤ 1`). -/
theorem sample_complexity_omega_randomized {X : Type*} [MeasurableSpace X] {S : Set X}
    (hS : MeasurableSet S) (hS_ne : S.Nonempty) (hSc_ne : Sᶜ.Nonempty) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ c > 0, ∀ {ν₀ : ℝ}, ν₀ ∈ Set.Ioc (0 : ℝ) (1 / 2) → ∀ {M : ℕ} (q : (Fin M → X) → ℝ),
      Measurable q → (∀ xs, q xs ∈ Set.Icc 0 1) →
      (∀ P₀ P₁ : Measure X, IsProbabilityMeasure P₀ → IsProbabilityMeasure P₁ →
        violationRate P₀ S = 0 → violationRate P₁ S = ν₀ →
        (∫ xs, q xs ∂Measure.pi fun _ : Fin M ↦ P₀) ≤ δ ∧
          (∫ xs, (1 - q xs) ∂Measure.pi fun _ : Fin M ↦ P₁) ≤ δ) →
      c / ν₀ ≤ (M : ℝ) := by
  refine ⟨Real.log (1 / (2 * δ)) / 2, log_inv_two_mul_div_two_pos hδ, ?_⟩
  intro ν₀ hν₀ M q hq_meas hq_mem hdist
  by_contra hlt
  push Not at hlt
  have hM : (M : ℝ) < Real.log (1 / (2 * δ)) / (2 * ν₀) := by
    rwa [show Real.log (1 / (2 * δ)) / (2 * ν₀) = (Real.log (1 / (2 * δ)) / 2) / ν₀ by ring]
  obtain ⟨P₀, P₁, hP₀, hP₁, hr₀, hr₁, hfail⟩ :=
    lower_bound_randomized hS hS_ne hSc_ne hν₀ hδ hM
  have herr := hdist P₀ P₁ hP₀ hP₁ hr₀ hr₁
  rcases (hfail q hq_meas hq_mem).2 with h0 | h1
  · exact not_le_of_gt h0 herr.1
  · exact not_le_of_gt h1 herr.2

end LowerBound

/-! ### 4. Localized Sample-Complexity Barrier (`localInputDist`) -/

section LocalizedHardness

variable {ι D Z : Type*} [Fintype ι] [DecidableEq ι]

/-- Unbiasedness of `sampleViolationFraction` under `0 < M` i.i.d. draws from the local
perturbation distribution `localInputDist x₀ Sigma`. -/
theorem integral_sampleViolationFraction_localInputDist (x₀ : EuclideanSpace ℝ ι)
    (Sigma : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι → Z → ℝ) (θ : EuclideanSpace ℝ ι → D)
    (z : D → Z) (hS : MeasurableSet (violationSet Set.univ g θ z)) {M : ℕ} (hM : 0 < M) :
    ∫ xs, sampleViolationFraction g θ z M xs
        ∂Measure.pi (fun _ : Fin M ↦ localInputDist x₀ Sigma) =
      violationRate (localInputDist x₀ Sigma) (violationSet Set.univ g θ z) :=
  integral_sampleViolationFraction_eq_violationRate (localInputDist x₀ Sigma) g θ z hS hM

/-- Under `localInputDist x₀ Sigma` with rare local violation rate `ν₀ ∈ (0, 1 / 2]`, drawing
`M < log (1 / (2 * δ)) / (2 * ν₀)` i.i.d. perturbed samples yields zero empirical violations with
probability strictly greater than `2 * δ`. -/
theorem localInputDist_prob_sampleViolationFraction_eq_zero (x₀ : EuclideanSpace ℝ ι)
    (Sigma : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι → Z → ℝ) (θ : EuclideanSpace ℝ ι → D)
    (z : D → Z) (hS : MeasurableSet (violationSet Set.univ g θ z)) {ν₀ δ : ℝ}
    (hrate : violationRate (localInputDist x₀ Sigma) (violationSet Set.univ g θ z) = ν₀)
    (hν₀ : ν₀ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {M : ℕ}
    (hM : (M : ℝ) < Real.log (1 / (2 * δ)) / (2 * ν₀)) :
    2 * δ <
      (Measure.pi fun _ : Fin M ↦ localInputDist x₀ Sigma).real
        {xs : Fin M → EuclideanSpace ℝ ι | sampleViolationFraction g θ z M xs = 0} :=
  two_mul_lt_prob_sampleViolationFraction_eq_zero (localInputDist x₀ Sigma) g θ z hS hrate hν₀ hδ
    hM

private lemma nonempty_and_compl_nonempty_of_localRate (x₀ : EuclideanSpace ℝ ι)
    (Sigma : Matrix ι ι ℝ) {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S)
    (hpos : 0 < violationRate (localInputDist x₀ Sigma) S)
    (hlt : violationRate (localInputDist x₀ Sigma) S < 1) :
    S.Nonempty ∧ Sᶜ.Nonempty := by
  have hS_ne : S.Nonempty := by
    refine nonempty_of_measureReal_ne_zero (μ := localInputDist x₀ Sigma) ?_
    rw [← violationRate_eq_measureReal]
    exact hpos.ne'
  have hSc_ne : Sᶜ.Nonempty := by
    refine nonempty_of_measureReal_ne_zero (μ := localInputDist x₀ Sigma) ?_
    rw [probReal_compl_eq_one_sub hS, ← violationRate_eq_measureReal]
    linarith
  exact ⟨hS_ne, hSc_ne⟩

/-- Localized distinguishing impossibility: on `EuclideanSpace ℝ ι`, for any measurable violation
set `S` whose local violation rate under `localInputDist x₀ Sigma` lies strictly in `(0, 1)`, the
two-hypothesis lower bound applies verbatim when `M < log (1 / (2 * δ)) / (2 * ν₀)`. -/
theorem local_lower_bound (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S)
    (hpos : 0 < violationRate (localInputDist x₀ Sigma) S)
    (hlt : violationRate (localInputDist x₀ Sigma) S < 1) {ν₀ δ : ℝ}
    (hν₀ : ν₀ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {M : ℕ}
    (hM : (M : ℝ) < Real.log (1 / (2 * δ)) / (2 * ν₀)) :
    ∃ P₀ P₁ : Measure (EuclideanSpace ℝ ι),
      IsProbabilityMeasure P₀ ∧
      IsProbabilityMeasure P₁ ∧
      violationRate P₀ S = 0 ∧
      violationRate P₁ S = ν₀ ∧
      ∀ dec : (Fin M → EuclideanSpace ℝ ι) → Bool,
        let err₀ : ℝ := (Measure.pi fun _ : Fin M ↦ P₀).real {xs | dec xs = true}
        let err₁ : ℝ := (Measure.pi fun _ : Fin M ↦ P₁).real {xs | dec xs = false}
        2 * δ < err₀ + err₁ ∧ (δ < err₀ ∨ δ < err₁) := by
  rcases nonempty_and_compl_nonempty_of_localRate x₀ Sigma hS hpos hlt with ⟨hS_ne, hSc_ne⟩
  exact lower_bound_deterministic hS hS_ne hSc_ne hν₀ hδ hM

/-- Localized `Ω(1 / ν₀)` sample-complexity lower bound: whenever `S` has nontrivial local
violation rate `0 < violationRate (localInputDist x₀ Sigma) S < 1`, detecting a local violation rate
of `ν₀ ∈ (0, 1 / 2]` with error `≤ δ` requires `M ≥ c / ν₀` perturbed samples. -/
theorem local_sample_complexity_omega (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S)
    (hpos : 0 < violationRate (localInputDist x₀ Sigma) S)
    (hlt : violationRate (localInputDist x₀ Sigma) S < 1) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ c > 0, ∀ {ν₀ : ℝ}, ν₀ ∈ Set.Ioc (0 : ℝ) (1 / 2) →
      ∀ {M : ℕ} (dec : (Fin M → EuclideanSpace ℝ ι) → Bool),
        (∀ P₀ P₁ : Measure (EuclideanSpace ℝ ι), IsProbabilityMeasure P₀ →
          IsProbabilityMeasure P₁ → violationRate P₀ S = 0 → violationRate P₁ S = ν₀ →
          (Measure.pi fun _ : Fin M ↦ P₀).real {xs | dec xs = true} ≤ δ ∧
            (Measure.pi fun _ : Fin M ↦ P₁).real {xs | dec xs = false} ≤ δ) →
        c / ν₀ ≤ (M : ℝ) := by
  rcases nonempty_and_compl_nonempty_of_localRate x₀ Sigma hS hpos hlt with ⟨hS_ne, hSc_ne⟩
  exact sample_complexity_omega hS hS_ne hSc_ne hδ

end LocalizedHardness

end Papers.arxiv_2608_04474
