module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Mendo, "Efficient estimation of
   relative risk, odds ratio and their logarithms for rare events", arXiv:2604.04278 (v2),
   https://arxiv.org/abs/2604.04278, DOI: https://doi.org/10.1007/s44199-026-00191-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04278.InnerRR

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Inner Probability Transformation for Odds Ratio and Log Odds Ratio

Given two independent Bernoulli populations with success probabilities `p₁, p₂ ∈ (0, 1)`, this
module formalizes under standard Lean axioms (`arXiv:2604.04278v2`) the inner Bernoulli-factory
probability transformation for odds ratio and log odds ratio, together with the unified inner
measure indexed by `EstimatorKind`:

* the two-stream product input space `ORInputSample` with product measure `orInputMeasure p₁ p₂`,
  the sequential pairwise-comparison algorithm (`innerORHalts`, `innerORSampleCount₁`,
  `innerORSampleCount₂`, `innerOROutput`), pointwise sample-count equality
  `innerORSampleCount₁_eq_innerORSampleCount₂`, almost-sure termination
  (`orInputMeasure_innerORHalts`, `ae_orInputMeasure_innerORHalts`), and pushforward law
  (`hasLaw_innerORRun`);
* the induced joint probability measure `innerORMeasure p₁ p₂` on `ℕ × ℕ × Bool`, its output
  Bernoulli probabilities `orTransProb p₁ p₂` and `1 - orTransProb p₁ p₂`, conditional and
  unconditional `L²` integrability, and the equality of conditional and unconditional expected
  sample counts `1 / (p₁(1 - p₂) + p₂(1 - p₁))`;
* the unified inner probability measure `innerMeasure k p₁ p₂` dispatching across all four modes
  `k : EstimatorKind`.

## Main declarations

* `Papers.«arxiv-2604.04278».ORInputSample`, `Papers.«arxiv-2604.04278».orInputMeasure`,
  `Papers.«arxiv-2604.04278».innerORHalts`, `Papers.«arxiv-2604.04278».innerORSampleCount₁`,
  `Papers.«arxiv-2604.04278».innerORSampleCount₂`, `Papers.«arxiv-2604.04278».innerOROutput`,
  `Papers.«arxiv-2604.04278».innerORSampleCount₁_eq_innerORSampleCount₂`.
* `Papers.«arxiv-2604.04278».orInputMeasure_innerORHalts`,
  `Papers.«arxiv-2604.04278».ae_orInputMeasure_innerORHalts`,
  `Papers.«arxiv-2604.04278».hasLaw_innerORRun`.
* `Papers.«arxiv-2604.04278».innerORWeightReal`, `Papers.«arxiv-2604.04278».innerORMeasure`,
  `Papers.«arxiv-2604.04278».ae_innerORT₁_eq_innerORT₂`,
  `Papers.«arxiv-2604.04278».innerORMeasure_real_eventOne`,
  `Papers.«arxiv-2604.04278».innerORMeasure_real_eventZero`.
* `Papers.«arxiv-2604.04278».integral_innerRRT₁_cond_eventOne_innerORMeasure`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₁_cond_eventZero_innerORMeasure`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₁_innerORMeasure`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₂_cond_eventOne_innerORMeasure`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₂_cond_eventZero_innerORMeasure`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₂_innerORMeasure`.
* `Papers.«arxiv-2604.04278».innerMeasure`,
  `Papers.«arxiv-2604.04278».innerMeasure_real_eventOne`,
  `Papers.«arxiv-2604.04278».innerMeasure_real_eventZero`.

## Source correspondence

* `\label{algo: OR LOR, inner}` — `Papers.«arxiv-2604.04278».orInputMeasure`,
  `Papers.«arxiv-2604.04278».innerORHalts`, `Papers.«arxiv-2604.04278».innerORSampleCount₁`,
  `Papers.«arxiv-2604.04278».innerORSampleCount₂`, `Papers.«arxiv-2604.04278».innerOROutput`,
  `Papers.«arxiv-2604.04278».innerORSampleCount₁_eq_innerORSampleCount₂`,
  `Papers.«arxiv-2604.04278».hasLaw_innerORRun`.
* `\label{prop: inner OR LOR}`, `\label{eq: E vanii OR LOR}`,
  `\label{eq: Pr vanii vao 1 OR LOR}`, `\label{eq: Pr vanii vao 0 OR LOR}`,
  `\label{eq: Pr vao 1 p OR LOR}` —
  `Papers.«arxiv-2604.04278».orInputMeasure_innerORHalts`,
  `Papers.«arxiv-2604.04278».tendsto_pow_innerOR_nontermination`,
  `Papers.«arxiv-2604.04278».ae_innerORT₁_eq_innerORT₂`,
  `Papers.«arxiv-2604.04278».innerORWeightReal_diag_true`,
  `Papers.«arxiv-2604.04278».innerORWeightReal_diag_false`,
  `Papers.«arxiv-2604.04278».innerORMeasure_real_eventOne`,
  `Papers.«arxiv-2604.04278».innerORMeasure_real_eventZero`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₁_cond_eventOne_innerORMeasure`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₁_cond_eventZero_innerORMeasure`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₁_innerORMeasure`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₂_cond_eventOne_innerORMeasure`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₂_cond_eventZero_innerORMeasure`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₂_innerORMeasure`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04278

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Step-by-step sample-path model of the OR/LOR inner transformation -/

/-- Sample space `(ℕ → Bool) × (ℕ → Bool)` of an execution of the odds-ratio inner transformation:
first population sequence `x₁` and second population sequence `x₂`. -/
abbrev ORInputSample : Type := (ℕ → Bool) × (ℕ → Bool)

/-- Product input law `(bernoulliSeqMeasure p₁).prod (bernoulliSeqMeasure p₂)` governing the two
independent Bernoulli input sequences for the odds-ratio inner transformation. -/
def orInputMeasure (p₁ p₂ : ℝ) : Measure ORInputSample :=
  (bernoulliSeqMeasure p₁).prod (bernoulliSeqMeasure p₂)

theorem orInputMeasure_def :
    orInputMeasure = fun p₁ p₂ ↦ (bernoulliSeqMeasure p₁).prod (bernoulliSeqMeasure p₂) := by rfl

@[simp, grind =]
theorem orInputMeasure_apply (p₁ p₂ : ℝ) :
    orInputMeasure p₁ p₂ = (bernoulliSeqMeasure p₁).prod (bernoulliSeqMeasure p₂) := by rfl

/-- `orInputMeasure p₁ p₂` is unconditionally a probability measure. -/
instance isProbabilityMeasure_orInputMeasure (p₁ p₂ : ℝ) :
    IsProbabilityMeasure (orInputMeasure p₁ p₂) := by
  rw [orInputMeasure_apply]; infer_instance

/-- Termination predicate of the odds-ratio inner algorithm: some pair `(x₁ k, x₂ k)` disagrees. -/
abbrev innerORHalts (ω : ORInputSample) : Prop :=
  ∃ k : ℕ, ω.1 k ≠ ω.2 k

theorem innerORHalts_def : innerORHalts = fun ω : ORInputSample ↦ ∃ k : ℕ, ω.1 k ≠ ω.2 k := by rfl
theorem innerORHalts_iff (ω : ORInputSample) : innerORHalts ω ↔ ∃ k : ℕ, ω.1 k ≠ ω.2 k := by rfl

/-- Total number of samples consumed from population `1` upon termination of the odds-ratio inner
algorithm, totalized to `1` on non-halting paths. -/
def innerORSampleCount₁ (ω : ORInputSample) : ℕ :=
  let _ := Classical.propDecidable (innerORHalts ω)
  if h : innerORHalts ω then Nat.find h + 1 else 1
theorem innerORSampleCount₁_def :
    innerORSampleCount₁ = fun ω ↦
      let _ := Classical.propDecidable (innerORHalts ω)
      if h : innerORHalts ω then Nat.find h + 1 else 1 := by rfl
theorem innerORSampleCount₁_of_halts {ω : ORInputSample} (h : innerORHalts ω) :
    innerORSampleCount₁ ω = Nat.find h + 1 := by
  rw [innerORSampleCount₁_def]; exact dite_eq_left h
theorem innerORSampleCount₁_of_not_halts {ω : ORInputSample} (h : ¬ innerORHalts ω) :
    innerORSampleCount₁ ω = 1 := by
  rw [innerORSampleCount₁_def]; exact dite_eq_right h

/-- Total number of samples consumed from population `2` upon termination of the odds-ratio inner
algorithm, totalized to `1` on non-halting paths. -/
def innerORSampleCount₂ (ω : ORInputSample) : ℕ :=
  let _ := Classical.propDecidable (innerORHalts ω)
  if h : innerORHalts ω then Nat.find h + 1 else 1
theorem innerORSampleCount₂_def :
    innerORSampleCount₂ = fun ω ↦
      let _ := Classical.propDecidable (innerORHalts ω)
      if h : innerORHalts ω then Nat.find h + 1 else 1 := by rfl
theorem innerORSampleCount₂_of_halts {ω : ORInputSample} (h : innerORHalts ω) :
    innerORSampleCount₂ ω = Nat.find h + 1 := by
  rw [innerORSampleCount₂_def]; exact dite_eq_left h
theorem innerORSampleCount₂_of_not_halts {ω : ORInputSample} (h : ¬ innerORHalts ω) :
    innerORSampleCount₂ ω = 1 := by
  rw [innerORSampleCount₂_def]; exact dite_eq_right h

/-- By construction, the odds-ratio inner algorithm always consumes the same number of samples from
both populations on every sample path. -/
theorem innerORSampleCount₁_eq_innerORSampleCount₂ (ω : ORInputSample) :
    innerORSampleCount₁ ω = innerORSampleCount₂ ω := by
  rw [innerORSampleCount₁_def, innerORSampleCount₂_def]

/-- Output bit `Y` of the odds-ratio inner algorithm (`true` when `(x₁ k₀, x₂ k₀) = (true, false)`,
`false` when `(false, true)`), totalized to `true` on non-halting paths. -/
def innerOROutput (ω : ORInputSample) : Bool :=
  let _ := Classical.propDecidable (innerORHalts ω)
  if h : innerORHalts ω then ω.1 (Nat.find h) else true
theorem innerOROutput_def :
    innerOROutput = fun ω ↦
      let _ := Classical.propDecidable (innerORHalts ω)
      if h : innerORHalts ω then ω.1 (Nat.find h) else true := by rfl
theorem innerOROutput_of_halts {ω : ORInputSample} (h : innerORHalts ω) :
    innerOROutput ω = ω.1 (Nat.find h) := by
  rw [innerOROutput_def]; exact dite_eq_left h
theorem innerOROutput_of_not_halts {ω : ORInputSample} (h : ¬ innerORHalts ω) :
    innerOROutput ω = true := by
  rw [innerOROutput_def]; exact dite_eq_right h

/-! ### Joint distribution and moments of the OR/LOR inner transformation -/

private theorem measureReal_sum_dirac_of_hasSum_or {Ω : Type*} [Countable Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (s : Set Ω) {r : ℝ}
    (hsum : HasSum (s.indicator w) r) :
    (Measure.sum (fun ω ↦ ENNReal.ofReal (w ω) • Measure.dirac ω)).real s = r := by
  classical
  rw [← integral_indicator_one MeasurableSet.of_discrete,
    integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  refine (hsum.congr_fun fun ω ↦ ?_).tsum_eq
  rw [ENNReal.toReal_ofReal (hw ω), smul_eq_mul, Set.indicator_apply, Set.indicator_apply,
    Pi.one_apply]
  split_ifs <;> ring

private theorem cond_real_apply_or {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ : Measure Ω) (E A : Set Ω) :
    (cond μ E).real A = (μ.real E)⁻¹ * μ.real (E ∩ A) := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]

private theorem ae_cond_of_ae_or {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {μ : Measure Ω} (s : Set Ω) {p : Ω → Prop} (hp : ∀ᵐ ω ∂μ, p ω) :
    ∀ᵐ ω ∂(cond μ s), p ω := by
  rw [ae_iff] at hp ⊢
  rw [cond_apply MeasurableSet.of_discrete, measure_mono_null Set.inter_subset_right hp, mul_zero]

private theorem innerRREventOne_compl_eq_or : innerRREventOneᶜ = innerRREventZero := by
  ext ⟨_, _, b⟩; cases b <;> simp

private theorem measure_eq_smul_cond_add_smul_cond_or (μ : Measure (ℕ × ℕ × Bool))
    [IsFiniteMeasure μ] :
    μ = μ innerRREventOne • cond μ innerRREventOne +
        μ innerRREventZero • cond μ innerRREventZero := by
  ext t _
  simp only [add_apply, smul_apply, smul_eq_mul, mul_comm (μ _), ← innerRREventOne_compl_eq_or]
  exact (cond_add_cond_compl_eq MeasurableSet.of_discrete μ).symm

private theorem shifted_geom_moments_or {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → ℕ} {r q : ℝ}
    (hr0 : 0 ≤ r) (hq0 : 0 < q) (hrq : r + q = 1) (h0 : ν.real {ω | X ω = 0} = 0)
    (hpmf : ∀ n : ℕ, ν.real {ω | X ω = n + 1} = r ^ n * q) :
    MemLp (fun ω ↦ (X ω : ℝ)) 2 ν ∧ (∫ ω, (X ω : ℝ) ∂ν = 1 / q) := by
  have hq1 : q ≤ 1 := by linarith
  have hr_eq : r = 1 - q := by linarith
  let _ : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure 1 q) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure zero_le_one hq0 hq1
  have hsub_pmf : ∀ n : ℕ, ν.real {ω | X ω - 1 = n} = r ^ n * q := by
    intro n
    rcases n with _ | m
    · have hset : {ω | X ω - 1 = 0} = {ω | X ω = 0} ∪ {ω | X ω = 1} := by
        ext ω; simp only [mem_ofPred_eq, Set.mem_union]; omega
      have hdisj : Disjoint {ω | X ω = 0} {ω | X ω = 1} := by
        rw [Set.disjoint_iff]; rintro ω ⟨h₁, h₂⟩; simp only [mem_ofPred_eq] at h₁ h₂; omega
      rw [hset, measureReal_union hdisj MeasurableSet.of_discrete, h0, zero_add]; exact hpmf 0
    · rw [show {ω | X ω - 1 = m + 1} = {ω | X ω = (m + 1) + 1} by
        ext ω; simp only [mem_ofPred_eq]; omega, hpmf (m + 1)]
  have hlaw : ν.map (fun ω ↦ X ω - 1) = TauCeti.Probability.negativeBinomialMeasure 1 q := by
    refine Measure.ext_of_measureReal_singleton fun n ↦ ?_
    rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton zero_le_one hq0 hq1,
      TauCeti.Probability.negativeBinomialWeightReal_eq_coeff zero_le_one]
    change ν.real {ω | X ω - 1 = n} = _
    have hrpow : Real.rpow q 1 = q := Real.rpow_one q
    rw [hsub_pmf n, hr_eq, hrpow]; simp only [Ring.multichoose_one, one_mul]; ring
  have hmem0 : MemLp id (2 : ℝ≥0)
      (Measure.map (Nat.cast : ℕ → ℝ) (TauCeti.Probability.negativeBinomialMeasure 1 q)) :=
    TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2
  rw [← hlaw, Measure.map_map Measurable.of_discrete Measurable.of_discrete] at hmem0
  have hmem_sub : MemLp (fun ω ↦ ((X ω - 1 : ℕ) : ℝ)) 2 ν :=
    (memLp_map_measure_iff aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mp hmem0
  have hint0 :=
    TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure zero_le_one hq0 hq1
  rw [← hlaw, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    integral_map Measurable.of_discrete.aemeasurable (f := fun x : ℝ ↦ x)
      aestronglyMeasurable_id, ← hr_eq] at hint0
  have hae : (fun ω ↦ (X ω : ℝ)) =ᵐ[ν] fun ω ↦ ((X ω - 1 : ℕ) : ℝ) + 1 := by
    have hnull : ν {ω | X ω = 0} = 0 :=
      (measureReal_eq_zero_iff (μ := ν) (s := {ω | X ω = 0})).mp h0
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hnull
    simp only [mem_ofPred_eq] at hω ⊢
    by_contra hne; exact hω (by exact_mod_cast (show X ω = (X ω - 1) + 1 by omega))
  refine ⟨(hmem_sub.add (memLp_const (1 : ℝ))).ae_eq hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add (hmem_sub.integrable one_le_two) (integrable_const 1),
    show (∫ ω, ((X ω - 1 : ℕ) : ℝ) ∂ν) = r / q by simpa only [Function.comp_apply, one_mul]
      using hint0,
    integral_const, probReal_univ, one_smul]
  field_simp [hq0.ne']; linarith

/-- Joint probability mass function of one execution of the odds-ratio inner probability
transformation on `ℕ × ℕ × Bool`, supported on the diagonal `ω.1 = ω.2.1 ∧ 1 ≤ ω.1`. -/
def innerORWeightReal (p₁ p₂ : ℝ) (ω : ℕ × ℕ × Bool) : ℝ :=
  if ω.1 = ω.2.1 ∧ 1 ≤ ω.1 then
    if ω.2.2 then
      (1 - p₁ * (1 - p₂) - p₂ * (1 - p₁)) ^ (ω.1 - 1) * (p₁ * (1 - p₂))
    else
      (1 - p₁ * (1 - p₂) - p₂ * (1 - p₁)) ^ (ω.1 - 1) * (p₂ * (1 - p₁))
  else 0

theorem innerORWeightReal_def :
    innerORWeightReal = fun p₁ p₂ ω ↦
      if ω.1 = ω.2.1 ∧ 1 ≤ ω.1 then
        if ω.2.2 then
          (1 - p₁ * (1 - p₂) - p₂ * (1 - p₁)) ^ (ω.1 - 1) * (p₁ * (1 - p₂))
        else
          (1 - p₁ * (1 - p₂) - p₂ * (1 - p₁)) ^ (ω.1 - 1) * (p₂ * (1 - p₁))
      else 0 := by rfl

@[simp, grind =]
theorem innerORWeightReal_diag_true (p₁ p₂ : ℝ) (m : ℕ) :
    innerORWeightReal p₁ p₂ (m + 1, m + 1, true) =
      (1 - p₁ * (1 - p₂) - p₂ * (1 - p₁)) ^ m * (p₁ * (1 - p₂)) := by
  rw [innerORWeightReal_def]; simp

@[simp, grind =]
theorem innerORWeightReal_diag_false (p₁ p₂ : ℝ) (m : ℕ) :
    innerORWeightReal p₁ p₂ (m + 1, m + 1, false) =
      (1 - p₁ * (1 - p₂) - p₂ * (1 - p₁)) ^ m * (p₂ * (1 - p₁)) := by
  rw [innerORWeightReal_def]; simp

theorem innerORWeightReal_eq_zero_of_ne (p₁ p₂ : ℝ) {ω : ℕ × ℕ × Bool} (h : ω.1 ≠ ω.2.1) :
    innerORWeightReal p₁ p₂ ω = 0 := by rw [innerORWeightReal_def]; simp [h]

/-- For `p₁, p₂ ∈ (0, 1)`, the joint weights `innerORWeightReal p₁ p₂ ω` are nonnegative. -/
theorem innerORWeightReal_nonneg {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (ω : ℕ × ℕ × Bool) : 0 ≤ innerORWeightReal p₁ p₂ ω := by
  obtain ⟨hr0, _, _⟩ := or_geom_params hp₁ hp₂
  have h1 : 0 ≤ p₁ * (1 - p₂) := mul_nonneg hp₁.1.le (sub_nonneg.mpr hp₂.2.le)
  have h2 : 0 ≤ p₂ * (1 - p₁) := mul_nonneg hp₂.1.le (sub_nonneg.mpr hp₁.2.le)
  rw [innerORWeightReal_def]; dsimp only; split_ifs <;> positivity

/-- Probability measure on `ℕ × ℕ × Bool` governing one execution of the odds-ratio inner
probability transformation, totalized outside `p₁, p₂ ∈ (0, 1)` to `Measure.dirac (1, 1, true)`. -/
def innerORMeasure (p₁ p₂ : ℝ) : Measure (ℕ × ℕ × Bool) :=
  if p₁ ∈ Ioo 0 1 ∧ p₂ ∈ Ioo 0 1 then
    Measure.sum (fun ω ↦ ENNReal.ofReal (innerORWeightReal p₁ p₂ ω) • Measure.dirac ω)
  else
    Measure.dirac (1, 1, true)

theorem innerORMeasure_def :
    innerORMeasure = fun p₁ p₂ ↦
      if p₁ ∈ Ioo 0 1 ∧ p₂ ∈ Ioo 0 1 then
        Measure.sum (fun ω ↦ ENNReal.ofReal (innerORWeightReal p₁ p₂ ω) • Measure.dirac ω)
      else
        Measure.dirac (1, 1, true) := by rfl

/-- For `p₁, p₂ ∈ (0, 1)`, `innerORMeasure p₁ p₂` is the weighted Dirac sum of
`innerORWeightReal p₁ p₂`. -/
theorem innerORMeasure_eq_sum_dirac {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    innerORMeasure p₁ p₂ =
      Measure.sum (fun ω ↦ ENNReal.ofReal (innerORWeightReal p₁ p₂ ω) • Measure.dirac ω) := by
  rw [innerORMeasure_def]; exact ite_eq_left ⟨hp₁, hp₂⟩

@[simp, grind =]
theorem innerORMeasure_singleton {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (ω : ℕ × ℕ × Bool) :
    innerORMeasure p₁ p₂ {ω} = ENNReal.ofReal (innerORWeightReal p₁ p₂ ω) := by
  rw [innerORMeasure_eq_sum_dirac hp₁ hp₂]; exact Measure.sum_smul_dirac_singleton

@[simp, grind =]
theorem innerORMeasure_real_singleton {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (ω : ℕ × ℕ × Bool) :
    (innerORMeasure p₁ p₂).real {ω} = innerORWeightReal p₁ p₂ ω := by
  rw [measureReal_def, innerORMeasure_singleton hp₁ hp₂,
    ENNReal.toReal_ofReal (innerORWeightReal_nonneg hp₁ hp₂ ω)]

private theorem hasSum_indicator_innerORWeightReal (p₁ p₂ : ℝ) (b : Bool) {r : ℝ}
    (h : HasSum (fun m : ℕ ↦ innerORWeightReal p₁ p₂ (m + 1, m + 1, b)) r) :
    HasSum ({ω : ℕ × ℕ × Bool | ω.2.2 = b}.indicator (innerORWeightReal p₁ p₂)) r := by
  classical
  let g : ℕ → ℕ × ℕ × Bool := fun m ↦ (m + 1, m + 1, b)
  have hg : Function.Injective g := fun a c hgc ↦ by simpa [g] using hgc
  refine (hg.hasSum_iff ?_).mp (h.congr_fun fun m ↦ by simp [g])
  rintro ⟨t₁, t₂, b'⟩ hnot
  by_cases hb : b' = b
  · subst hb
    by_cases hdiag : t₁ = t₂ ∧ 1 ≤ t₁
    · exfalso; exact hnot ⟨t₁ - 1, by
        rcases hdiag with ⟨rfl, ht₁⟩
        simp [g, Nat.sub_add_cancel ht₁]⟩
    · rw [Set.indicator_apply]; split_ifs
      · rw [innerORWeightReal_def]; simp [hdiag]
      · rfl
  · simp [hb]

private theorem hasSum_indicator_innerORWeightReal_true {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    HasSum (innerRREventOne.indicator (innerORWeightReal p₁ p₂)) (orTransProb p₁ p₂) := by
  obtain ⟨hr0, _, hrq⟩ := or_geom_params hp₁ hp₂
  have hgeom := (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_right (p₁ * (1 - p₂))
  have hval : (1 - (1 - p₁ * (1 - p₂) - p₂ * (1 - p₁)))⁻¹ * (p₁ * (1 - p₂)) =
      orTransProb p₁ p₂ := by
    rw [orTransProb_apply,
      show 1 - (1 - p₁ * (1 - p₂) - p₂ * (1 - p₁)) = p₁ * (1 - p₂) + p₂ * (1 - p₁) by ring,
      inv_mul_eq_div]
  rw [hval] at hgeom; rw [innerRREventOne_def]
  exact hasSum_indicator_innerORWeightReal p₁ p₂ true
    (hgeom.congr_fun fun m ↦ innerORWeightReal_diag_true p₁ p₂ m)

private theorem hasSum_indicator_innerORWeightReal_false {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    HasSum (innerRREventZero.indicator (innerORWeightReal p₁ p₂)) (1 - orTransProb p₁ p₂) := by
  obtain ⟨hr0, _, hrq⟩ := or_geom_params hp₁ hp₂
  have hgeom := (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_right (p₂ * (1 - p₁))
  have hval : (1 - (1 - p₁ * (1 - p₂) - p₂ * (1 - p₁)))⁻¹ * (p₂ * (1 - p₁)) =
      1 - orTransProb p₁ p₂ := by
    rw [one_sub_orTransProb hp₁ hp₂,
      show 1 - (1 - p₁ * (1 - p₂) - p₂ * (1 - p₁)) = p₁ * (1 - p₂) + p₂ * (1 - p₁) by ring,
      inv_mul_eq_div]
  rw [hval] at hgeom; rw [innerRREventZero_def]
  exact hasSum_indicator_innerORWeightReal p₁ p₂ false
    (hgeom.congr_fun fun m ↦ innerORWeightReal_diag_false p₁ p₂ m)

/-- For `p₁, p₂ ∈ (0, 1)`, the joint weights `innerORWeightReal p₁ p₂` sum to `1`. -/
theorem hasSum_innerORWeightReal {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    HasSum (innerORWeightReal p₁ p₂) 1 := by
  have hadd := (hasSum_indicator_innerORWeightReal_true hp₁ hp₂).add
    (hasSum_indicator_innerORWeightReal_false hp₁ hp₂)
  rw [add_sub_cancel] at hadd
  exact hadd.congr_fun fun ⟨t₁, t₂, b⟩ ↦ by cases b <;> simp

/-- `innerORMeasure p₁ p₂` is unconditionally a probability measure. -/
instance isProbabilityMeasure_innerORMeasure (p₁ p₂ : ℝ) :
    IsProbabilityMeasure (innerORMeasure p₁ p₂) := by
  rw [innerORMeasure_def]; dsimp only
  split_ifs with h
  · exact (hasSum_innerORWeightReal h.1 h.2).isProbabilityMeasure_sum_dirac
      (innerORWeightReal_nonneg h.1 h.2)
  · infer_instance

/-! ### Sample-path cylinder probabilities, almost-sure termination, and pushforward law -/

private theorem innerOR_halts_diag_set (m : ℕ) (b : Bool) :
    {ω : ORInputSample | innerORHalts ω ∧
        (innerORSampleCount₁ ω, innerORSampleCount₂ ω, innerOROutput ω) = (m + 1, m + 1, b)} =
      {ω : ORInputSample | (∀ j < m, ω.1 j = ω.2 j) ∧ ω.1 m = b ∧ ω.2 m = !b} := by
  ext ⟨x₁, x₂⟩
  simp only [mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨h, hc₁, _, hout⟩
    rw [innerORSampleCount₁_of_halts h] at hc₁
    rw [innerOROutput_of_halts h] at hout
    dsimp only at hc₁ hout
    have hm : Nat.find h = m := by omega
    have hspec : x₁ m ≠ x₂ m := hm ▸ Nat.find_spec h
    have hx₁m : x₁ m = b := hm ▸ hout
    have hx₂m : x₂ m = !b := by rw [hx₁m] at hspec; cases b <;> cases hxm : x₂ m <;> simp_all
    exact ⟨fun j hjm ↦ Classical.not_not.mp (Nat.find_min h (hm ▸ hjm)), hx₁m, hx₂m⟩
  · rintro ⟨heq, hx₁m, hx₂m⟩
    have hne_m : x₁ m ≠ x₂ m := by rw [hx₁m, hx₂m]; cases b <;> decide
    have h : innerORHalts (x₁, x₂) := ⟨m, hne_m⟩
    have hfind : Nat.find h = m :=
      (Nat.find_eq_iff h).mpr ⟨hne_m, fun j hjm hnej ↦ hnej (heq j hjm)⟩
    exact ⟨h, by rw [innerORSampleCount₁_of_halts h, hfind],
      by rw [innerORSampleCount₂_of_halts h, hfind],
      by rw [innerOROutput_of_halts h, hfind]; exact hx₁m⟩

private theorem prod_prefix_subset {p : ℝ} (m : ℕ) {S : Finset ℕ} (hS : S ⊆ Finset.range m) :
    (∏ j ∈ Finset.range m, if decide (j ∈ S) = true then p else 1 - p) =
      p ^ S.card * (1 - p) ^ (m - S.card) := by
  have h1 : (∏ j ∈ Finset.range m, if decide (j ∈ S) = true then p else 1 - p) =
      (∏ j ∈ Finset.range m, if j ∈ S then p else 1 - p) :=
    Finset.prod_congr rfl fun j _ ↦ by by_cases hj : j ∈ S <;> simp [hj]
  rw [h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hfil1 : (Finset.range m).filter (· ∈ S) = S := by
    ext j; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun hj ↦ ⟨hS hj, hj⟩⟩
  have hfil2 : ((Finset.range m).filter (· ∉ S)).card = m - S.card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range m) (· ∈ S)
    rw [hfil1, Finset.card_range] at this; omega
  rw [hfil1, hfil2]

private theorem measurableSet_and_prob_innerOR_diag {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) (m : ℕ) (b : Bool) :
    MeasurableSet {ω : ORInputSample | (∀ j < m, ω.1 j = ω.2 j) ∧ ω.1 m = b ∧ ω.2 m = !b} ∧
      (orInputMeasure p₁ p₂).real
          {ω : ORInputSample | (∀ j < m, ω.1 j = ω.2 j) ∧ ω.1 m = b ∧ ω.2 m = !b} =
        innerORWeightReal p₁ p₂ (m + 1, m + 1, b) := by
  let piece₁ : Finset ℕ → Set (ℕ → Bool) := fun S ↦
    {x₁ : ℕ → Bool | ∀ j < m + 1, x₁ j = if j = m then b else decide (j ∈ S)}
  let piece₂ : Finset ℕ → Set (ℕ → Bool) := fun S ↦
    {x₂ : ℕ → Bool | ∀ j < m + 1, x₂ j = if j = m then !b else decide (j ∈ S)}
  let piece : Finset ℕ → Set ORInputSample := fun S ↦ piece₁ S ×ˢ piece₂ S
  have hset : {ω : ORInputSample | (∀ j < m, ω.1 j = ω.2 j) ∧ ω.1 m = b ∧ ω.2 m = !b} =
      ⋃ S ∈ (Finset.range m).powerset, piece S := by
    ext ⟨x₁, x₂⟩
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_powerset, piece, piece₁, piece₂, mem_prod]
    constructor
    · rintro ⟨heq, hx₁m, hx₂m⟩
      refine ⟨(Finset.range m).filter (fun j ↦ x₁ j = true), Finset.filter_subset _ _, ?_, ?_⟩
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
        · simp [hjm.ne, Finset.mem_filter, Finset.mem_range.mpr hjm]
        · simp [hx₁m]
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
        · simp [hjm.ne, Finset.mem_filter, Finset.mem_range.mpr hjm, ← heq j hjm]
        · simp [hx₂m]
    · rintro ⟨S, _, hx₁S, hx₂S⟩
      refine ⟨fun j hjm ↦ ?_, by simpa using hx₁S m (Nat.lt_succ_self m),
        by simpa using hx₂S m (Nat.lt_succ_self m)⟩
      have h1 := hx₁S j (Nat.lt_succ_of_lt hjm); have h2 := hx₂S j (Nat.lt_succ_of_lt hjm)
      simp only [hjm.ne, ↓reduceIte] at h1 h2; exact h1.trans h2.symm
  have hm : ∀ S ∈ (Finset.range m).powerset, MeasurableSet (piece S) := fun _ _ ↦
    (measurableSet_bernoulliSeq_prefix (m + 1) _).prod
      (measurableSet_bernoulliSeq_prefix (m + 1) _)
  have hd : Set.PairwiseDisjoint (↑(Finset.range m).powerset) piece := by
    intro S₁ hS₁ S₂ hS₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x₁, _⟩ ⟨hx₁_1, _⟩ ⟨hx₁_2, _⟩; apply hne; ext j
    refine ⟨fun hj₁ ↦ ?_, fun hj₂ ↦ ?_⟩
    · have hjm : j < m := Finset.mem_range.mp (Finset.mem_powerset.mp hS₁ hj₁)
      have h2 := hx₁_2 j (Nat.lt_succ_of_lt hjm)
      rw [hx₁_1 j (Nat.lt_succ_of_lt hjm)] at h2; simpa [hjm.ne, hj₁] using h2.symm
    · have hjm : j < m := Finset.mem_range.mp (Finset.mem_powerset.mp hS₂ hj₂)
      have h1 := hx₁_1 j (Nat.lt_succ_of_lt hjm)
      rw [hx₁_2 j (Nat.lt_succ_of_lt hjm)] at h1; simpa [hjm.ne, hj₂] using h1.symm
  refine ⟨by rw [hset]; exact Finset.measurableSet_biUnion _ hm, ?_⟩
  have hp₁_cc : p₁ ∈ Icc 0 1 := Ioo_subset_Icc_self hp₁
  have hp₂_cc : p₂ ∈ Icc 0 1 := Ioo_subset_Icc_self hp₂
  rw [hset, measureReal_biUnion_finset hd hm]
  have hpiece : ∀ S ∈ (Finset.range m).powerset,
      (orInputMeasure p₁ p₂).real (piece S) =
        ((p₁ * p₂) ^ S.card * ((1 - p₁) * (1 - p₂)) ^ (m - S.card)) *
          (if b then p₁ * (1 - p₂) else p₂ * (1 - p₁)) := by
    intro S hS
    have hSsub : S ⊆ Finset.range m := Finset.mem_powerset.mp hS
    rw [orInputMeasure_apply, measureReal_prod_prod,
      bernoulliSeqMeasure_real_prefix hp₁_cc (m + 1),
      bernoulliSeqMeasure_real_prefix hp₂_cc (m + 1),
      Finset.prod_range_succ, Finset.prod_range_succ]
    have hprod1 : (∏ j ∈ Finset.range m,
        if (if j = m then b else decide (j ∈ S)) = true then p₁ else 1 - p₁) =
        p₁ ^ S.card * (1 - p₁) ^ (m - S.card) := by
      rw [← prod_prefix_subset m hSsub]
      exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_range.mp hj).ne]
    have hprod2 : (∏ j ∈ Finset.range m,
        if (if j = m then !b else decide (j ∈ S)) = true then p₂ else 1 - p₂) =
        p₂ ^ S.card * (1 - p₂) ^ (m - S.card) := by
      rw [← prod_prefix_subset m hSsub]
      exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_range.mp hj).ne]
    rw [hprod1, hprod2]; cases b <;> simp [mul_pow] <;> ring
  rw [Finset.sum_congr rfl hpiece, ← Finset.sum_mul]
  have hsum_pow := Finset.sum_pow_mul_eq_add_pow (p₁ * p₂) ((1 - p₁) * (1 - p₂)) (Finset.range m)
  rw [Finset.card_range] at hsum_pow
  rw [hsum_pow, show p₁ * p₂ + (1 - p₁) * (1 - p₂) = 1 - p₁ * (1 - p₂) - p₂ * (1 - p₁) by ring]
  cases b <;> simp

private theorem innerOR_halts_eq_non_diag_empty {t₁ t₂ : ℕ} {b : Bool}
    (hdiag : ¬ (t₁ = t₂ ∧ 1 ≤ t₁)) :
    {ω : ORInputSample | innerORHalts ω ∧
      (innerORSampleCount₁ ω, innerORSampleCount₂ ω, innerOROutput ω) = (t₁, t₂, b)} = ∅ := by
  ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨h, heq⟩
  rcases Prod.mk.inj heq with ⟨hc₁, heq'⟩; rcases Prod.mk.inj heq' with ⟨hc₂, _⟩
  rw [innerORSampleCount₁_of_halts h] at hc₁
  rw [innerORSampleCount₂_of_halts h] at hc₂
  exact hdiag ⟨hc₁.symm.trans hc₂, by omega⟩

private theorem measurableSet_innerOR_halts_and_eq (q : ℕ × ℕ × Bool) :
    MeasurableSet {ω : ORInputSample | innerORHalts ω ∧
      (innerORSampleCount₁ ω, innerORSampleCount₂ ω, innerOROutput ω) = q} := by
  rcases q with ⟨t₁, t₂, b⟩
  by_cases hdiag : t₁ = t₂ ∧ 1 ≤ t₁
  · rcases hdiag with ⟨rfl, ht₁⟩
    obtain ⟨m, rfl⟩ : ∃ m, t₁ = m + 1 := ⟨t₁ - 1, (Nat.sub_add_cancel ht₁).symm⟩
    rw [innerOR_halts_diag_set]
    have hp : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
    exact (measurableSet_and_prob_innerOR_diag hp hp m b).1
  · rw [innerOR_halts_eq_non_diag_empty hdiag]; exact MeasurableSet.empty

/-- Exact sample-path probability of halting with sample counts and output `q = (t₁, t₂, b)` under
`orInputMeasure p₁ p₂` for `p₁, p₂ ∈ (0, 1)`. -/
theorem orInputMeasure_real_halts_and_eq {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (q : ℕ × ℕ × Bool) :
    (orInputMeasure p₁ p₂).real {ω | innerORHalts ω ∧
      (innerORSampleCount₁ ω, innerORSampleCount₂ ω, innerOROutput ω) = q} =
      innerORWeightReal p₁ p₂ q := by
  rcases q with ⟨t₁, t₂, b⟩
  by_cases hdiag : t₁ = t₂ ∧ 1 ≤ t₁
  · rcases hdiag with ⟨rfl, ht₁⟩
    obtain ⟨m, rfl⟩ : ∃ m, t₁ = m + 1 := ⟨t₁ - 1, (Nat.sub_add_cancel ht₁).symm⟩
    rw [innerOR_halts_diag_set]; exact (measurableSet_and_prob_innerOR_diag hp₁ hp₂ m b).2
  · rw [innerOR_halts_eq_non_diag_empty hdiag, measureReal_empty, innerORWeightReal_def]
    simp [hdiag]

private theorem measurableSet_innerORHalts :
    MeasurableSet {ω : ORInputSample | innerORHalts ω} := by
  have heq : {ω : ORInputSample | innerORHalts ω} =
      ⋃ q : ℕ × ℕ × Bool, {ω | innerORHalts ω ∧
        (innerORSampleCount₁ ω, innerORSampleCount₂ ω, innerOROutput ω) = q} := by
    ext ω; simp
  rw [heq]; exact MeasurableSet.iUnion measurableSet_innerOR_halts_and_eq

private theorem preimage_innerORRun_singleton (q : ℕ × ℕ × Bool) :
    (fun ω : ORInputSample ↦
      (innerORSampleCount₁ ω, innerORSampleCount₂ ω, innerOROutput ω)) ⁻¹' {q} =
      {ω | innerORHalts ω ∧
        (innerORSampleCount₁ ω, innerORSampleCount₂ ω, innerOROutput ω) = q} ∪
        (if q = (1, 1, true) then {ω | innerORHalts ω}ᶜ else ∅) := by
  ext ω
  simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq]
  by_cases h : innerORHalts ω
  · refine ⟨fun hq ↦ Or.inl ⟨h, hq⟩, ?_⟩
    rintro (⟨_, hq⟩ | htail)
    · exact hq
    · split_ifs at htail
      · exact False.elim (htail h)
      · exact False.elim htail
  · rw [innerORSampleCount₁_of_not_halts h, innerORSampleCount₂_of_not_halts h,
      innerOROutput_of_not_halts h]
    split_ifs with hq₀
    · subst hq₀; exact ⟨fun _ ↦ Or.inr h, fun _ ↦ rfl⟩
    · exact ⟨fun hq ↦ False.elim (hq₀ hq.symm),
        fun h2 ↦ h2.elim (fun h1 ↦ False.elim (h h1.1)) False.elim⟩

/-- For `p₁, p₂ ∈ (0, 1)`, the odds-ratio inner algorithm halts with probability `1` under
`orInputMeasure p₁ p₂`. -/
theorem orInputMeasure_innerORHalts {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    orInputMeasure p₁ p₂ {ω | innerORHalts ω} = 1 := by
  let f : ℕ × ℕ × Bool → Set ORInputSample := fun q ↦
    {ω | innerORHalts ω ∧ (innerORSampleCount₁ ω, innerORSampleCount₂ ω, innerOROutput ω) = q}
  have heq : {ω : ORInputSample | innerORHalts ω} = ⋃ q, f q := by ext ω; simp [f]
  have hdisj : Pairwise fun q₁ q₂ ↦ Disjoint (f q₁) (f q₂) := fun q₁ q₂ hne ↦
    Set.disjoint_left.mpr fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ hne (h₁.symm.trans h₂)
  rw [heq, measure_iUnion hdisj measurableSet_innerOR_halts_and_eq]
  have hterm : ∀ q, orInputMeasure p₁ p₂ (f q) = ENNReal.ofReal (innerORWeightReal p₁ p₂ q) := by
    intro q
    rw [← orInputMeasure_real_halts_and_eq hp₁ hp₂ q, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (innerORWeightReal_nonneg hp₁ hp₂)
    (hasSum_innerORWeightReal hp₁ hp₂).summable, (hasSum_innerORWeightReal hp₁ hp₂).tsum_eq,
    ENNReal.ofReal_one]

/-- Real-valued probability `(orInputMeasure p₁ p₂).real {ω | innerORHalts ω} = 1` for
`p₁, p₂ ∈ (0, 1)`. -/
theorem orInputMeasure_real_innerORHalts {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    (orInputMeasure p₁ p₂).real {ω | innerORHalts ω} = 1 := by
  rw [measureReal_def, orInputMeasure_innerORHalts hp₁ hp₂, ENNReal.toReal_one]

/-- Almost-sure termination of the odds-ratio inner algorithm under `orInputMeasure p₁ p₂` for
`p₁, p₂ ∈ (0, 1)`. -/
theorem ae_orInputMeasure_innerORHalts {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∀ᵐ ω ∂(orInputMeasure p₁ p₂), innerORHalts ω := by
  rw [ae_iff]
  change orInputMeasure p₁ p₂ ({ω | innerORHalts ω}ᶜ) = 0
  rw [measure_compl measurableSet_innerORHalts (measure_ne_top _ _),
    orInputMeasure_innerORHalts hp₁ hp₂, measure_univ, tsub_self]

/-- Measurability of the joint sample-count and output map of the odds-ratio inner algorithm. -/
theorem measurable_innerORRun :
    Measurable (fun ω : ORInputSample ↦
      (innerORSampleCount₁ ω, innerORSampleCount₂ ω, innerOROutput ω)) := by
  refine measurable_to_countable' fun q ↦ ?_
  rw [preimage_innerORRun_singleton]
  refine (measurableSet_innerOR_halts_and_eq q).union ?_
  split_ifs
  · exact measurableSet_innerORHalts.compl
  · exact MeasurableSet.empty

/-- Under `orInputMeasure p₁ p₂` for `p₁, p₂ ∈ (0, 1)`, the sample-path execution tuple
`(innerORSampleCount₁, innerORSampleCount₂, innerOROutput)` has law `innerORMeasure p₁ p₂`. -/
theorem hasLaw_innerORRun {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    HasLaw (fun ω ↦ (innerORSampleCount₁ ω, innerORSampleCount₂ ω, innerOROutput ω))
      (innerORMeasure p₁ p₂) (orInputMeasure p₁ p₂) where
  aemeasurable := measurable_innerORRun.aemeasurable
  map_eq := by
    refine Measure.ext_of_singleton fun q ↦ ?_
    rw [Measure.map_apply measurable_innerORRun MeasurableSet.of_discrete,
      innerORMeasure_singleton hp₁ hp₂]
    have hnull : orInputMeasure p₁ p₂ ({ω | innerORHalts ω}ᶜ) = 0 :=
      (ae_iff (μ := orInputMeasure p₁ p₂)).mp (ae_orInputMeasure_innerORHalts hp₁ hp₂)
    have hdisj : Disjoint
        {ω : ORInputSample | innerORHalts ω ∧
          (innerORSampleCount₁ ω, innerORSampleCount₂ ω, innerOROutput ω) = q}
        (if q = (1, 1, true) then {ω | innerORHalts ω}ᶜ else ∅) := by
      rw [Set.disjoint_left]
      rintro ω ⟨hH, _⟩ hB; split_ifs at hB
      · exact hB hH
      · exact hB
    have hmB : MeasurableSet (if q = (1, 1, true) then {ω | innerORHalts ω}ᶜ else ∅) := by
      split_ifs
      · exact measurableSet_innerORHalts.compl
      · exact MeasurableSet.empty
    have htail : orInputMeasure p₁ p₂
        (if q = (1, 1, true) then {ω | innerORHalts ω}ᶜ else ∅) = 0 := by
      split_ifs
      · exact hnull
      · simp
    rw [preimage_innerORRun_singleton, measure_union hdisj hmB, htail, add_zero,
      ← orInputMeasure_real_halts_and_eq hp₁ hp₂ q,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-! ### Output probabilities, conditional distributions, and sample-count moments -/

/-- For `p₁, p₂ ∈ (0, 1)`, the nontermination probability `(1 - p₁(1 - p₂) - p₂(1 - p₁)) ^ n`
after `n` steps of the odds-ratio inner probability transformation tends to `0`. -/
theorem tendsto_pow_innerOR_nontermination {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ (1 - p₁ * (1 - p₂) - p₂ * (1 - p₁)) ^ n) atTop (𝓝 0) := by
  obtain ⟨hr0, hq0, hrq⟩ := or_geom_params hp₁ hp₂
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hr0 (by linarith)

/-- Under `innerORMeasure p₁ p₂`, the two sample counts `T₁` and `T₂` are almost surely equal. -/
theorem ae_innerORT₁_eq_innerORT₂ (p₁ p₂ : ℝ) :
    ∀ᵐ ω ∂(innerORMeasure p₁ p₂), innerRRT₁ ω = innerRRT₂ ω := by
  rw [ae_iff]
  by_cases h : p₁ ∈ Ioo 0 1 ∧ p₂ ∈ Ioo 0 1
  · rw [← measureReal_eq_zero_iff, innerORMeasure_eq_sum_dirac h.1 h.2]
    refine measureReal_sum_dirac_of_hasSum_or (innerORWeightReal_nonneg h.1 h.2)
      {ω | ¬ innerRRT₁ ω = innerRRT₂ ω} ?_
    have h0 : ({ω : ℕ × ℕ × Bool | ¬ innerRRT₁ ω = innerRRT₂ ω}.indicator
        (innerORWeightReal p₁ p₂)) = 0 := by
      funext ⟨t₁, t₂, b⟩
      by_cases hne : t₁ = t₂
      · simp [hne]
      · simp [innerORWeightReal_eq_zero_of_ne p₁ p₂ (ω := (t₁, t₂, b)) hne]
    rw [h0]; exact hasSum_zero
  · rw [innerORMeasure_def]; dsimp only; rw [ite_eq_right h]
    simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]

/-- For `p₁, p₂ ∈ (0, 1)`, `Pr[Y = 1] = orTransProb p₁ p₂` under `innerORMeasure p₁ p₂`. -/
@[simp, grind =]
theorem innerORMeasure_real_eventOne {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    (innerORMeasure p₁ p₂).real innerRREventOne = orTransProb p₁ p₂ := by
  rw [innerORMeasure_eq_sum_dirac hp₁ hp₂]
  exact measureReal_sum_dirac_of_hasSum_or (innerORWeightReal_nonneg hp₁ hp₂) innerRREventOne
    (hasSum_indicator_innerORWeightReal_true hp₁ hp₂)

/-- For `p₁, p₂ ∈ (0, 1)`, `Pr[Y = 0] = 1 - orTransProb p₁ p₂` under `innerORMeasure p₁ p₂`. -/
@[simp, grind =]
theorem innerORMeasure_real_eventZero {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    (innerORMeasure p₁ p₂).real innerRREventZero = 1 - orTransProb p₁ p₂ := by
  rw [innerORMeasure_eq_sum_dirac hp₁ hp₂]
  exact measureReal_sum_dirac_of_hasSum_or (innerORWeightReal_nonneg hp₁ hp₂) innerRREventZero
    (hasSum_indicator_innerORWeightReal_false hp₁ hp₂)

/-- On the sequential input space `orInputMeasure p₁ p₂`, the output bit equals `true` with
probability `orTransProb p₁ p₂`. -/
theorem orInputMeasure_real_output_true {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    (orInputMeasure p₁ p₂).real {ω | innerOROutput ω = true} = orTransProb p₁ p₂ := by
  have h1 := (hasLaw_innerORRun hp₁ hp₂).measureReal_eq (p := fun q ↦ q.2.2 = true)
    MeasurableSet.of_discrete
  have h2 := innerORMeasure_real_eventOne hp₁ hp₂
  rw [innerRREventOne_def] at h2
  exact h1.trans h2

/-- On the sequential input space `orInputMeasure p₁ p₂`, the output bit equals `false` with
probability `1 - orTransProb p₁ p₂`. -/
theorem orInputMeasure_real_output_false {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    (orInputMeasure p₁ p₂).real {ω | innerOROutput ω = false} = 1 - orTransProb p₁ p₂ := by
  have h1 := (hasLaw_innerORRun hp₁ hp₂).measureReal_eq (p := fun q ↦ q.2.2 = false)
    MeasurableSet.of_discrete
  have h2 := innerORMeasure_real_eventZero hp₁ hp₂
  rw [innerRREventZero_def] at h2
  exact h1.trans h2

/-- For `p₁, p₂ ∈ (0, 1)`, `cond (innerORMeasure p₁ p₂) innerRREventOne` is a probability
measure. -/
theorem isProbabilityMeasure_cond_innerORMeasure_eventOne {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    IsProbabilityMeasure (cond (innerORMeasure p₁ p₂) innerRREventOne) := by
  refine cond_isProbabilityMeasure ?_
  rw [← measureReal_ne_zero_iff, innerORMeasure_real_eventOne hp₁ hp₂]
  exact (orTransProb_pos hp₁ hp₂).ne'

/-- For `p₁, p₂ ∈ (0, 1)`, `cond (innerORMeasure p₁ p₂) innerRREventZero` is a probability
measure. -/
theorem isProbabilityMeasure_cond_innerORMeasure_eventZero {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    IsProbabilityMeasure (cond (innerORMeasure p₁ p₂) innerRREventZero) := by
  refine cond_isProbabilityMeasure ?_
  rw [← measureReal_ne_zero_iff, innerORMeasure_real_eventZero hp₁ hp₂]
  exact (sub_pos.mpr (orTransProb_lt_one hp₁ hp₂)).ne'

private theorem hasSum_indicator_innerOR_t₁ (p₁ p₂ : ℝ) (t₁ : ℕ) (b : Bool) :
    HasSum (({ω : ℕ × ℕ × Bool | ω.2.2 = b} ∩ {ω | ω.1 = t₁}).indicator (innerORWeightReal p₁ p₂))
      (innerORWeightReal p₁ p₂ (t₁, t₁, b)) := by
  have h := hasSum_ite_eq (t₁, t₁, b) (innerORWeightReal p₁ p₂ (t₁, t₁, b))
  refine h.congr_fun fun ⟨a, c, d⟩ ↦ ?_
  by_cases heq : (a, c, d) = (t₁, t₁, b)
  · rcases Prod.mk.inj heq with ⟨ha, hcd⟩; rcases Prod.mk.inj hcd with ⟨hc, hd⟩
    rw [ha, hc, hd]; simp
  · simp only [heq, ↓reduceIte]
    by_cases hmem : d = b ∧ a = t₁
    · have hne : a ≠ c := fun hac ↦ heq (by rw [← hac, hmem.2, hmem.1])
      simp [innerORWeightReal_eq_zero_of_ne p₁ p₂ (ω := (a, c, d)) hne]
    · simp [hmem]

/-- Under `cond (innerORMeasure p₁ p₂) innerRREventOne`, `{T₁ = 0}` has probability `0`. -/
theorem innerORMeasure_cond_eventOne_real_t₁_zero {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    (cond (innerORMeasure p₁ p₂) innerRREventOne).real {ω | ω.1 = 0} = 0 := by
  rw [cond_real_apply_or, innerORMeasure_eq_sum_dirac hp₁ hp₂, innerRREventOne_def,
    measureReal_sum_dirac_of_hasSum_or (innerORWeightReal_nonneg hp₁ hp₂)
      ({ω | ω.2.2 = true} ∩ {ω | ω.1 = 0}) (hasSum_indicator_innerOR_t₁ p₁ p₂ 0 true),
    innerORWeightReal_def]
  simp

/-- Marginal conditional PMF
`Pr[T₁ = m + 1 | Y = 1] = (1 - p₁(1 - p₂) - p₂(1 - p₁)) ^ m * (p₁(1 - p₂) + p₂(1 - p₁))` for
`innerORMeasure`. -/
theorem innerORMeasure_cond_eventOne_real_t₁_succ {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) (m : ℕ) :
    (cond (innerORMeasure p₁ p₂) innerRREventOne).real {ω | ω.1 = m + 1} =
      (1 - p₁ * (1 - p₂) - p₂ * (1 - p₁)) ^ m * (p₁ * (1 - p₂) + p₂ * (1 - p₁)) := by
  rw [cond_real_apply_or, innerORMeasure_real_eventOne hp₁ hp₂, orTransProb_apply,
    innerORMeasure_eq_sum_dirac hp₁ hp₂, innerRREventOne_def,
    measureReal_sum_dirac_of_hasSum_or (innerORWeightReal_nonneg hp₁ hp₂)
      ({ω | ω.2.2 = true} ∩ {ω | ω.1 = m + 1}) (hasSum_indicator_innerOR_t₁ p₁ p₂ (m + 1) true),
    innerORWeightReal_diag_true]
  obtain ⟨_, hq0, _⟩ := or_geom_params hp₁ hp₂
  field_simp [hp₁.1.ne', (sub_pos.mpr hp₂.2).ne', hq0.ne']

/-- Under `cond (innerORMeasure p₁ p₂) innerRREventZero`, `{T₁ = 0}` has probability `0`. -/
theorem innerORMeasure_cond_eventZero_real_t₁_zero {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    (cond (innerORMeasure p₁ p₂) innerRREventZero).real {ω | ω.1 = 0} = 0 := by
  rw [cond_real_apply_or, innerORMeasure_eq_sum_dirac hp₁ hp₂, innerRREventZero_def,
    measureReal_sum_dirac_of_hasSum_or (innerORWeightReal_nonneg hp₁ hp₂)
      ({ω | ω.2.2 = false} ∩ {ω | ω.1 = 0}) (hasSum_indicator_innerOR_t₁ p₁ p₂ 0 false),
    innerORWeightReal_def]
  simp

/-- Marginal conditional PMF
`Pr[T₁ = m + 1 | Y = 0] = (1 - p₁(1 - p₂) - p₂(1 - p₁)) ^ m * (p₁(1 - p₂) + p₂(1 - p₁))` for
`innerORMeasure`. -/
theorem innerORMeasure_cond_eventZero_real_t₁_succ {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) (m : ℕ) :
    (cond (innerORMeasure p₁ p₂) innerRREventZero).real {ω | ω.1 = m + 1} =
      (1 - p₁ * (1 - p₂) - p₂ * (1 - p₁)) ^ m * (p₁ * (1 - p₂) + p₂ * (1 - p₁)) := by
  rw [cond_real_apply_or, innerORMeasure_real_eventZero hp₁ hp₂, one_sub_orTransProb hp₁ hp₂,
    innerORMeasure_eq_sum_dirac hp₁ hp₂, innerRREventZero_def,
    measureReal_sum_dirac_of_hasSum_or (innerORWeightReal_nonneg hp₁ hp₂)
      ({ω | ω.2.2 = false} ∩ {ω | ω.1 = m + 1}) (hasSum_indicator_innerOR_t₁ p₁ p₂ (m + 1) false),
    innerORWeightReal_diag_false]
  obtain ⟨_, hq0, _⟩ := or_geom_params hp₁ hp₂
  field_simp [hp₂.1.ne', (sub_pos.mpr hp₁.2).ne', hq0.ne']

private theorem innerORT₁_cond_eventOne_moments {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₁ 2 (cond (innerORMeasure p₁ p₂) innerRREventOne) ∧
      (∫ ω, innerRRT₁ ω ∂(cond (innerORMeasure p₁ p₂) innerRREventOne) =
        1 / (p₁ * (1 - p₂) + p₂ * (1 - p₁))) := by
  let _ := isProbabilityMeasure_cond_innerORMeasure_eventOne hp₁ hp₂
  obtain ⟨hr0, hq0, hrq⟩ := or_geom_params hp₁ hp₂
  simpa only [innerRRT₁_def] using shifted_geom_moments_or hr0 hq0 hrq
    (innerORMeasure_cond_eventOne_real_t₁_zero hp₁ hp₂)
    (innerORMeasure_cond_eventOne_real_t₁_succ hp₁ hp₂)

private theorem innerORT₁_cond_eventZero_moments {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₁ 2 (cond (innerORMeasure p₁ p₂) innerRREventZero) ∧
      (∫ ω, innerRRT₁ ω ∂(cond (innerORMeasure p₁ p₂) innerRREventZero) =
        1 / (p₁ * (1 - p₂) + p₂ * (1 - p₁))) := by
  let _ := isProbabilityMeasure_cond_innerORMeasure_eventZero hp₁ hp₂
  obtain ⟨hr0, hq0, hrq⟩ := or_geom_params hp₁ hp₂
  simpa only [innerRRT₁_def] using shifted_geom_moments_or hr0 hq0 hrq
    (innerORMeasure_cond_eventZero_real_t₁_zero hp₁ hp₂)
    (innerORMeasure_cond_eventZero_real_t₁_succ hp₁ hp₂)

/-- `L²` integrability of `T₁` conditioned on `Y = 1` under `innerORMeasure p₁ p₂`. -/
theorem memLp_innerRRT₁_cond_eventOne_innerORMeasure {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₁ 2 (cond (innerORMeasure p₁ p₂) innerRREventOne) :=
  (innerORT₁_cond_eventOne_moments hp₁ hp₂).1

/-- `L²` integrability of `T₁` conditioned on `Y = 0` under `innerORMeasure p₁ p₂`. -/
theorem memLp_innerRRT₁_cond_eventZero_innerORMeasure {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₁ 2 (cond (innerORMeasure p₁ p₂) innerRREventZero) :=
  (innerORT₁_cond_eventZero_moments hp₁ hp₂).1

/-- `L²` integrability of `T₂` conditioned on `Y = 1` under `innerORMeasure p₁ p₂`. -/
theorem memLp_innerRRT₂_cond_eventOne_innerORMeasure {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₂ 2 (cond (innerORMeasure p₁ p₂) innerRREventOne) :=
  (memLp_innerRRT₁_cond_eventOne_innerORMeasure hp₁ hp₂).ae_eq
    (ae_cond_of_ae_or innerRREventOne (ae_innerORT₁_eq_innerORT₂ p₁ p₂))

/-- `L²` integrability of `T₂` conditioned on `Y = 0` under `innerORMeasure p₁ p₂`. -/
theorem memLp_innerRRT₂_cond_eventZero_innerORMeasure {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₂ 2 (cond (innerORMeasure p₁ p₂) innerRREventZero) :=
  (memLp_innerRRT₁_cond_eventZero_innerORMeasure hp₁ hp₂).ae_eq
    (ae_cond_of_ae_or innerRREventZero (ae_innerORT₁_eq_innerORT₂ p₁ p₂))

/-- Unconditional `L²` integrability of `T₁` under `innerORMeasure p₁ p₂`. -/
theorem memLp_innerRRT₁_innerORMeasure {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₁ 2 (innerORMeasure p₁ p₂) := by
  rw [measure_eq_smul_cond_add_smul_cond_or (innerORMeasure p₁ p₂), memLp_add_measure]
  exact ⟨(memLp_innerRRT₁_cond_eventOne_innerORMeasure hp₁ hp₂).smul_measure (measure_ne_top _ _),
    (memLp_innerRRT₁_cond_eventZero_innerORMeasure hp₁ hp₂).smul_measure (measure_ne_top _ _)⟩

/-- Unconditional `L²` integrability of `T₂` under `innerORMeasure p₁ p₂`. -/
theorem memLp_innerRRT₂_innerORMeasure {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₂ 2 (innerORMeasure p₁ p₂) :=
  (memLp_innerRRT₁_innerORMeasure hp₁ hp₂).ae_eq (ae_innerORT₁_eq_innerORT₂ p₁ p₂)

/-- Conditional expectation `E[T₁ | Y = 1] = 1 / (p₁(1 - p₂) + p₂(1 - p₁))` under
`innerORMeasure`. -/
theorem integral_innerRRT₁_cond_eventOne_innerORMeasure {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, innerRRT₁ ω ∂(cond (innerORMeasure p₁ p₂) innerRREventOne) =
      1 / (p₁ * (1 - p₂) + p₂ * (1 - p₁)) :=
  (innerORT₁_cond_eventOne_moments hp₁ hp₂).2

/-- Conditional expectation `E[T₁ | Y = 0] = 1 / (p₁(1 - p₂) + p₂(1 - p₁))` under
`innerORMeasure`. -/
theorem integral_innerRRT₁_cond_eventZero_innerORMeasure {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, innerRRT₁ ω ∂(cond (innerORMeasure p₁ p₂) innerRREventZero) =
      1 / (p₁ * (1 - p₂) + p₂ * (1 - p₁)) :=
  (innerORT₁_cond_eventZero_moments hp₁ hp₂).2

/-- Unconditional expectation `E[T₁] = 1 / (p₁(1 - p₂) + p₂(1 - p₁))` for `innerORMeasure`. -/
theorem integral_innerRRT₁_innerORMeasure {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, innerRRT₁ ω ∂(innerORMeasure p₁ p₂) = 1 / (p₁ * (1 - p₂) + p₂ * (1 - p₁)) := by
  have hint1 : Integrable innerRRT₁ (cond (innerORMeasure p₁ p₂) innerRREventOne) :=
    (memLp_innerRRT₁_cond_eventOne_innerORMeasure hp₁ hp₂).integrable one_le_two
  have hint0 : Integrable innerRRT₁ (cond (innerORMeasure p₁ p₂) innerRREventZero) :=
    (memLp_innerRRT₁_cond_eventZero_innerORMeasure hp₁ hp₂).integrable one_le_two
  conv_lhs => rw [measure_eq_smul_cond_add_smul_cond_or (innerORMeasure p₁ p₂)]
  rw [integral_add_measure (hint1.smul_measure (measure_ne_top _ _))
      (hint0.smul_measure (measure_ne_top _ _)),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ← measureReal_def, ← measureReal_def,
    innerORMeasure_real_eventOne hp₁ hp₂, innerORMeasure_real_eventZero hp₁ hp₂,
    integral_innerRRT₁_cond_eventOne_innerORMeasure hp₁ hp₂,
    integral_innerRRT₁_cond_eventZero_innerORMeasure hp₁ hp₂]
  ring

/-- Conditional expectation `E[T₂ | Y = 1] = 1 / (p₁(1 - p₂) + p₂(1 - p₁))` under
`innerORMeasure`. -/
theorem integral_innerRRT₂_cond_eventOne_innerORMeasure {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, innerRRT₂ ω ∂(cond (innerORMeasure p₁ p₂) innerRREventOne) =
      1 / (p₁ * (1 - p₂) + p₂ * (1 - p₁)) := by
  have hae : innerRRT₂ =ᵐ[cond (innerORMeasure p₁ p₂) innerRREventOne] innerRRT₁ :=
    ae_cond_of_ae_or innerRREventOne (Filter.EventuallyEq.symm (ae_innerORT₁_eq_innerORT₂ p₁ p₂))
  rw [integral_congr_ae hae, integral_innerRRT₁_cond_eventOne_innerORMeasure hp₁ hp₂]

/-- Conditional expectation `E[T₂ | Y = 0] = 1 / (p₁(1 - p₂) + p₂(1 - p₁))` under
`innerORMeasure`. -/
theorem integral_innerRRT₂_cond_eventZero_innerORMeasure {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, innerRRT₂ ω ∂(cond (innerORMeasure p₁ p₂) innerRREventZero) =
      1 / (p₁ * (1 - p₂) + p₂ * (1 - p₁)) := by
  have hae : innerRRT₂ =ᵐ[cond (innerORMeasure p₁ p₂) innerRREventZero] innerRRT₁ :=
    ae_cond_of_ae_or innerRREventZero (Filter.EventuallyEq.symm (ae_innerORT₁_eq_innerORT₂ p₁ p₂))
  rw [integral_congr_ae hae, integral_innerRRT₁_cond_eventZero_innerORMeasure hp₁ hp₂]

/-- Unconditional expectation `E[T₂] = 1 / (p₁(1 - p₂) + p₂(1 - p₁))` for `innerORMeasure`. -/
theorem integral_innerRRT₂_innerORMeasure {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, innerRRT₂ ω ∂(innerORMeasure p₁ p₂) = 1 / (p₁ * (1 - p₂) + p₂ * (1 - p₁)) := by
  rw [integral_congr_ae (Filter.EventuallyEq.symm (ae_innerORT₁_eq_innerORT₂ p₁ p₂)),
    integral_innerRRT₁_innerORMeasure hp₁ hp₂]

/-- Conditional variance `Var[T₁ - T₂ | Y = 1] = 0` for `innerORMeasure`. -/
theorem variance_sub_innerOR_cond_eventOne (p₁ p₂ : ℝ) :
    variance (fun ω ↦ innerRRT₁ ω - innerRRT₂ ω)
      (cond (innerORMeasure p₁ p₂) innerRREventOne) = 0 := by
  have hae : (fun ω ↦ innerRRT₁ ω - innerRRT₂ ω) =ᵐ[cond (innerORMeasure p₁ p₂) innerRREventOne]
      (0 : ℕ × ℕ × Bool → ℝ) := by
    filter_upwards [ae_cond_of_ae_or innerRREventOne (ae_innerORT₁_eq_innerORT₂ p₁ p₂)] with ω hω
    simp [hω]
  rw [variance_congr hae, variance_zero]

/-- Conditional variance `Var[T₁ - T₂ | Y = 0] = 0` for `innerORMeasure`. -/
theorem variance_sub_innerOR_cond_eventZero (p₁ p₂ : ℝ) :
    variance (fun ω ↦ innerRRT₁ ω - innerRRT₂ ω)
      (cond (innerORMeasure p₁ p₂) innerRREventZero) = 0 := by
  have hae : (fun ω ↦ innerRRT₁ ω - innerRRT₂ ω) =ᵐ[cond (innerORMeasure p₁ p₂) innerRREventZero]
      (0 : ℕ × ℕ × Bool → ℝ) := by
    filter_upwards [ae_cond_of_ae_or innerRREventZero (ae_innerORT₁_eq_innerORT₂ p₁ p₂)] with ω hω
    simp [hω]
  rw [variance_congr hae, variance_zero]

/-! ### Unified inner transformation law across all four estimator modes -/

/-- Unified probability measure on `ℕ × ℕ × Bool` for one execution of the inner probability
transformation associated with `k : EstimatorKind`. -/
def innerMeasure : EstimatorKind → ℝ → ℝ → Measure (ℕ × ℕ × Bool)
  | .rr | .lrr => innerRRMeasure
  | .oddsRat | .lor => innerORMeasure

theorem innerMeasure_def (k : EstimatorKind) (p₁ p₂ : ℝ) :
    innerMeasure k p₁ p₂ = match k with
      | .rr | .lrr => innerRRMeasure p₁ p₂
      | .oddsRat | .lor => innerORMeasure p₁ p₂ := by
  cases k <;> rfl

@[simp, grind =]
theorem innerMeasure_rr (p₁ p₂ : ℝ) : innerMeasure .rr p₁ p₂ = innerRRMeasure p₁ p₂ := by rfl

@[simp, grind =]
theorem innerMeasure_lrr (p₁ p₂ : ℝ) : innerMeasure .lrr p₁ p₂ = innerRRMeasure p₁ p₂ := by rfl

@[simp, grind =]
theorem innerMeasure_oddsRat (p₁ p₂ : ℝ) :
    innerMeasure .oddsRat p₁ p₂ = innerORMeasure p₁ p₂ := by rfl

@[simp, grind =]
theorem innerMeasure_lor (p₁ p₂ : ℝ) : innerMeasure .lor p₁ p₂ = innerORMeasure p₁ p₂ := by rfl

/-- `innerMeasure k p₁ p₂` is unconditionally a probability measure for every `k`. -/
instance isProbabilityMeasure_innerMeasure (k : EstimatorKind) (p₁ p₂ : ℝ) :
    IsProbabilityMeasure (innerMeasure k p₁ p₂) := by
  cases k
  · rw [innerMeasure_rr]; infer_instance
  · rw [innerMeasure_lrr]; infer_instance
  · rw [innerMeasure_oddsRat]; infer_instance
  · rw [innerMeasure_lor]; infer_instance

/-- For `p₁, p₂ ∈ (0, 1)`, `Pr[Y = 1] = transProb k p₁ p₂` under `innerMeasure k p₁ p₂`. -/
@[simp, grind =]
theorem innerMeasure_real_eventOne (k : EstimatorKind) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    (innerMeasure k p₁ p₂).real innerRREventOne = transProb k p₁ p₂ := by
  cases k <;> simp [hp₁, hp₂]

/-- For `p₁, p₂ ∈ (0, 1)`, `Pr[Y = 0] = 1 - transProb k p₁ p₂` under `innerMeasure k p₁ p₂`. -/
@[simp, grind =]
theorem innerMeasure_real_eventZero (k : EstimatorKind) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    (innerMeasure k p₁ p₂).real innerRREventZero = 1 - transProb k p₁ p₂ := by
  cases k <;> simp [hp₁, hp₂]

/-- For `p₁, p₂ ∈ (0, 1)`, `cond (innerMeasure k p₁ p₂) innerRREventOne` is a probability
measure. -/
theorem isProbabilityMeasure_cond_innerMeasure_eventOne (k : EstimatorKind) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    IsProbabilityMeasure (cond (innerMeasure k p₁ p₂) innerRREventOne) := by
  refine cond_isProbabilityMeasure ?_
  rw [← measureReal_ne_zero_iff, innerMeasure_real_eventOne k hp₁ hp₂]
  exact (transProb_mem_Ioo k hp₁ hp₂).1.ne'

/-- For `p₁, p₂ ∈ (0, 1)`, `cond (innerMeasure k p₁ p₂) innerRREventZero` is a probability
measure. -/
theorem isProbabilityMeasure_cond_innerMeasure_eventZero (k : EstimatorKind) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    IsProbabilityMeasure (cond (innerMeasure k p₁ p₂) innerRREventZero) := by
  refine cond_isProbabilityMeasure ?_
  rw [← measureReal_ne_zero_iff, innerMeasure_real_eventZero k hp₁ hp₂]
  exact (sub_pos.mpr (transProb_mem_Ioo k hp₁ hp₂).2).ne'

/-- Unified unconditional `L²` integrability of `T₁` under `innerMeasure k p₁ p₂`. -/
theorem memLp_innerRRT₁_innerMeasure (k : EstimatorKind) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) : MemLp innerRRT₁ 2 (innerMeasure k p₁ p₂) := by
  cases k
  · exact memLp_innerRRT₁ hp₁ hp₂
  · exact memLp_innerRRT₁ hp₁ hp₂
  · exact memLp_innerRRT₁_innerORMeasure hp₁ hp₂
  · exact memLp_innerRRT₁_innerORMeasure hp₁ hp₂

/-- Unified unconditional `L²` integrability of `T₂` under `innerMeasure k p₁ p₂`. -/
theorem memLp_innerRRT₂_innerMeasure (k : EstimatorKind) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) : MemLp innerRRT₂ 2 (innerMeasure k p₁ p₂) := by
  cases k
  · exact memLp_innerRRT₂ hp₁ hp₂
  · exact memLp_innerRRT₂ hp₁ hp₂
  · exact memLp_innerRRT₂_innerORMeasure hp₁ hp₂
  · exact memLp_innerRRT₂_innerORMeasure hp₁ hp₂

end Papers.arxiv_2604_04278

end
