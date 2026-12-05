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

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2604_04278.Defs

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Inner Probability Transformation for Relative Risk and Log Relative Risk

Given two independent Bernoulli populations with success probabilities `p₁, p₂ ∈ (0, 1)`, this
module formalizes under standard Lean axioms (`arXiv:2604.04278v2`) the inner Bernoulli-factory
probability transformation for relative risk and log relative risk:

* the i.i.d. Bernoulli sequence law `bernoulliSeqMeasure` on `ℕ → Bool` and three-stream product
  space `RRInputSample` with product measure `rrInputMeasure p₁ p₂`;
* sequential execution (`rrConsumed₁`, `rrConsumed₂`, `innerRRStepSample`, `innerRRHalts`,
  `innerRRSampleCount₁`, `innerRRSampleCount₂`, `innerRROutput`), almost-sure termination
  (`rrInputMeasure_innerRRHalts`, `ae_rrInputMeasure_innerRRHalts`), and exact pushforward law
  (`hasLaw_innerRRRun`);
* the induced joint measure `innerRRMeasure p₁ p₂` on `ℕ × ℕ × Bool`, output probabilities
  `rrTransProb p₁ p₂` and `1 - rrTransProb p₁ p₂`, conditional and unconditional `L²`
  integrability and moments of `T₁` and `T₂`, and conditional variances of `T₁ - T₂`.

## Main declarations

* `Papers.«arxiv-2604.04278».bernoulliSeqMeasure`, `Papers.«arxiv-2604.04278».RRInputSample`,
  `Papers.«arxiv-2604.04278».rrInputMeasure`.
* `Papers.«arxiv-2604.04278».rrConsumed₁` (`rrConsumed₁_def`, `rrConsumed₁_apply`),
  `Papers.«arxiv-2604.04278».rrConsumed₂` (`rrConsumed₂_def`, `rrConsumed₂_apply`),
  `Papers.«arxiv-2604.04278».innerRRStepSample`, `Papers.«arxiv-2604.04278».innerRRHalts`,
  `Papers.«arxiv-2604.04278».innerRRSampleCount₁`, `Papers.«arxiv-2604.04278».innerRRSampleCount₂`,
  `Papers.«arxiv-2604.04278».innerRROutput`.
* `Papers.«arxiv-2604.04278».rrInputMeasure_innerRRHalts`,
  `Papers.«arxiv-2604.04278».ae_rrInputMeasure_innerRRHalts`,
  `Papers.«arxiv-2604.04278».hasLaw_innerRRRun`.
* `Papers.«arxiv-2604.04278».innerRRWeightReal`, `Papers.«arxiv-2604.04278».innerRRMeasure`,
  `Papers.«arxiv-2604.04278».innerRRT₁` (`innerRRT₁_def`),
  `Papers.«arxiv-2604.04278».innerRRT₂` (`innerRRT₂_def`),
  `Papers.«arxiv-2604.04278».innerRREventOne`, `Papers.«arxiv-2604.04278».innerRREventZero`.
* `Papers.«arxiv-2604.04278».integral_innerRRT₁_cond_eventOne`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₁_cond_eventZero`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₂_cond_eventOne`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₂_cond_eventZero`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₁`, `Papers.«arxiv-2604.04278».integral_innerRRT₂`,
  `Papers.«arxiv-2604.04278».variance_sub_innerRR_cond_eventOne`,
  `Papers.«arxiv-2604.04278».variance_sub_innerRR_cond_eventZero`.

## Source correspondence

* `\label{algo: RR LRR, inner}` — `Papers.«arxiv-2604.04278».rrInputMeasure`,
  `Papers.«arxiv-2604.04278».rrConsumed₁`, `Papers.«arxiv-2604.04278».rrConsumed₂`,
  `Papers.«arxiv-2604.04278».innerRRStepSample`, `Papers.«arxiv-2604.04278».innerRRHalts`,
  `Papers.«arxiv-2604.04278».innerRRSampleCount₁`, `Papers.«arxiv-2604.04278».innerRRSampleCount₂`,
  `Papers.«arxiv-2604.04278».innerRROutput`, `Papers.«arxiv-2604.04278».hasLaw_innerRRRun`.
* `\label{prop: inner RR LRR}`, `\label{eq: E vanii 1 cond vao 1}`,
  `\label{eq: E vanii 1 cond vao 0}`, `\label{eq: E vanii 2 cond vao 1}`,
  `\label{eq: E vanii 2 cond vao 0}`, `\label{eq: E vanii}`,
  `\label{eq: var vanii 1 - vanii 2 cond}` —
  `Papers.«arxiv-2604.04278».rrInputMeasure_innerRRHalts`,
  `Papers.«arxiv-2604.04278».tendsto_pow_innerRR_nontermination`,
  `Papers.«arxiv-2604.04278».innerRRMeasure_real_eventOne`,
  `Papers.«arxiv-2604.04278».innerRRMeasure_real_eventZero`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₁_cond_eventOne`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₁_cond_eventZero`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₂_cond_eventOne`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₂_cond_eventZero`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₁`,
  `Papers.«arxiv-2604.04278».integral_innerRRT₂`,
  `Papers.«arxiv-2604.04278».variance_sub_innerRR_cond_eventOne`,
  `Papers.«arxiv-2604.04278».variance_sub_innerRR_cond_eventZero`.
* `\label{eq: Pr vanii 1 vao 1}`, `\label{eq: Pr vanii 1 cond vao 1}`,
  `\label{eq: Pr vanii 2 cond vao 1}`, `\label{eq: Pr vanii 1 vanii 2 cond vao 1}`,
  `\label{eq: Pr vanii 1 vanii 2 cond vao 0}`, `\label{eq: E vanii 1 2 cond vao 1}`,
  `\label{eq: E vanii 2 2 cond vao 1}`, `\label{eq: E vanii 1 2 cond vao 0}`,
  `\label{eq: E vanii 2 2 cond vao 0}`, `\label{eq: E vanii 1 vanii 2 cond vao 1}`,
  `\label{eq: E vanii 1 vanii 2 cond vao 0}` —
  `Papers.«arxiv-2604.04278».innerRRMeasure_real_t₁_succ_and_eventOne`,
  `Papers.«arxiv-2604.04278».innerRRMeasure_cond_eventOne_real_t₁_succ`,
  `Papers.«arxiv-2604.04278».innerRRMeasure_cond_eventOne_real_t₂`,
  `Papers.«arxiv-2604.04278».innerRRMeasure_cond_eventOne_real_joint`,
  `Papers.«arxiv-2604.04278».innerRRMeasure_cond_eventZero_real_joint`,
  `Papers.«arxiv-2604.04278».integral_sq_innerRRT₁_cond_eventOne`,
  `Papers.«arxiv-2604.04278».integral_sq_innerRRT₂_cond_eventOne`,
  `Papers.«arxiv-2604.04278».integral_sq_innerRRT₁_cond_eventZero`,
  `Papers.«arxiv-2604.04278».integral_sq_innerRRT₂_cond_eventZero`,
  `Papers.«arxiv-2604.04278».integral_mul_innerRR_cond_eventOne`,
  `Papers.«arxiv-2604.04278».integral_mul_innerRR_cond_eventZero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04278

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Canonical i.i.d. Bernoulli sequence measure and prefix cylinders -/

/-- The canonical i.i.d. Bernoulli sequence law on `ℕ → Bool` with success probability `p`,
totalized outside `[0, 1]` to the Dirac measure at the constant-`true` sequence. -/
def bernoulliSeqMeasure (p : ℝ) : Measure (ℕ → Bool) :=
  if hp : p ∈ Icc 0 1 then
    Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false ⟨p, hp⟩)
  else
    Measure.dirac (fun _ ↦ true)

theorem bernoulliSeqMeasure_def :
    bernoulliSeqMeasure = fun p ↦
      if hp : p ∈ Icc 0 1 then
        Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false ⟨p, hp⟩)
      else Measure.dirac (fun _ ↦ true) := by rfl

theorem bernoulliSeqMeasure_eq_infinitePi {p : ℝ} (hp : p ∈ Icc 0 1) :
    bernoulliSeqMeasure p =
      Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false ⟨p, hp⟩) := by
  rw [bernoulliSeqMeasure_def]; exact dite_eq_left hp

/-- `bernoulliSeqMeasure p` is unconditionally a probability measure. -/
instance isProbabilityMeasure_bernoulliSeqMeasure (p : ℝ) :
    IsProbabilityMeasure (bernoulliSeqMeasure p) := by
  rw [bernoulliSeqMeasure_def]; dsimp only; split_ifs <;> infer_instance

/-- Any finite prefix cylinder `{x : ℕ → Bool | ∀ j < n, x j = v j}` is measurable. -/
theorem measurableSet_bernoulliSeq_prefix (n : ℕ) (v : ℕ → Bool) :
    MeasurableSet {x : ℕ → Bool | ∀ j < n, x j = v j} := by
  rw [show {x : ℕ → Bool | ∀ j < n, x j = v j} =
      Set.pi (Finset.range n) (fun j ↦ ({v j} : Set Bool)) by ext x; simp]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete

/-- Exact cylinder probability of `{x : ℕ → Bool | ∀ j < n, x j = v j}` under
`bernoulliSeqMeasure p` for `p ∈ [0, 1]`. -/
theorem bernoulliSeqMeasure_real_prefix {p : ℝ} (hp : p ∈ Icc 0 1) (n : ℕ) (v : ℕ → Bool) :
    (bernoulliSeqMeasure p).real {x : ℕ → Bool | ∀ j < n, x j = v j} =
      ∏ j ∈ Finset.range n, (if v j then p else 1 - p) := by
  rw [show {x : ℕ → Bool | ∀ j < n, x j = v j} =
      Set.pi (Finset.range n) (fun j ↦ ({v j} : Set Bool)) by ext x; simp,
    bernoulliSeqMeasure_eq_infinitePi hp, measureReal_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← measureReal_def]
  cases v j <;>
    simp [bernoulliMeasure_real_apply_of_notMem_of_mem,
      bernoulliMeasure_real_apply_of_mem_of_notMem]

private theorem first_true_eq_prefix (m : ℕ) :
    {x : ℕ → Bool | (∀ j < m, x j = false) ∧ x m = true} =
      {x : ℕ → Bool | ∀ j < m + 1, x j = decide (j = m)} := by
  ext x; simp only [mem_ofPred_eq, Nat.lt_succ_iff_lt_or_eq]
  exact ⟨fun ⟨h1, h2⟩ j hj ↦ hj.elim (fun hjm ↦ by simp [h1 j hjm, hjm.ne])
    (fun hjm ↦ by subst hjm; simp [h2]), fun h ↦ ⟨fun j hj ↦
      by simpa [hj.ne] using h j (Or.inl hj), by simpa using h m (Or.inr rfl)⟩⟩

private theorem bernoulliSeqMeasure_real_all_false {p : ℝ} (hp : p ∈ Icc 0 1) (t : ℕ) :
    (bernoulliSeqMeasure p).real {x : ℕ → Bool | ∀ j < t, x j = false} = (1 - p) ^ t := by
  simpa using bernoulliSeqMeasure_real_prefix hp t (fun _ ↦ false)

private theorem bernoulliSeqMeasure_real_first_true {p : ℝ} (hp : p ∈ Icc 0 1) (m : ℕ) :
    (bernoulliSeqMeasure p).real {x : ℕ → Bool | (∀ j < m, x j = false) ∧ x m = true} =
      (1 - p) ^ m * p := by
  rw [first_true_eq_prefix m, bernoulliSeqMeasure_real_prefix hp (m + 1), Finset.prod_range_succ,
    Finset.prod_congr rfl (g := fun _ ↦ 1 - p)
      (fun j hj ↦ by simp [(Finset.mem_range.mp hj).ne])]
  simp

/-! ### Step-by-step sample-path model of the RR/LRR inner transformation -/

/-- Sample space `(ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)` of an execution of the relative-risk inner
transformation: fair coin sequence `c`, first population `x₁`, and second population `x₂`. -/
abbrev RRInputSample : Type := (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)

/-- Product input law governing the fair choices and two Bernoulli input sequences. -/
def rrInputMeasure (p₁ p₂ : ℝ) : Measure RRInputSample :=
  (bernoulliSeqMeasure (1 / 2)).prod ((bernoulliSeqMeasure p₁).prod (bernoulliSeqMeasure p₂))

theorem rrInputMeasure_def :
    rrInputMeasure = fun p₁ p₂ ↦
      (bernoulliSeqMeasure (1 / 2)).prod
        ((bernoulliSeqMeasure p₁).prod (bernoulliSeqMeasure p₂)) := by rfl

@[simp, grind =]
theorem rrInputMeasure_apply (p₁ p₂ : ℝ) :
    rrInputMeasure p₁ p₂ =
      (bernoulliSeqMeasure (1 / 2)).prod
        ((bernoulliSeqMeasure p₁).prod (bernoulliSeqMeasure p₂)) := by rfl

/-- `rrInputMeasure p₁ p₂` is unconditionally a probability measure. -/
instance isProbabilityMeasure_rrInputMeasure (p₁ p₂ : ℝ) :
    IsProbabilityMeasure (rrInputMeasure p₁ p₂) := by
  rw [rrInputMeasure_apply]; infer_instance

/-- Number of samples consumed from population `1` prior to step `k`. -/
def rrConsumed₁ (c : ℕ → Bool) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j ↦ c j = true)).card

theorem rrConsumed₁_def :
    rrConsumed₁ = fun c k ↦ ((Finset.range k).filter (fun j ↦ c j = true)).card := by rfl
theorem rrConsumed₁_apply (c : ℕ → Bool) (k : ℕ) :
    rrConsumed₁ c k = ((Finset.range k).filter (fun j ↦ c j = true)).card := by rfl
@[simp, grind =] theorem rrConsumed₁_zero (c : ℕ → Bool) : rrConsumed₁ c 0 = 0 := by rfl

/-- Number of samples consumed from population `2` prior to step `k`. -/
def rrConsumed₂ (c : ℕ → Bool) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j ↦ c j = false)).card

theorem rrConsumed₂_def :
    rrConsumed₂ = fun c k ↦ ((Finset.range k).filter (fun j ↦ c j = false)).card := by rfl
theorem rrConsumed₂_apply (c : ℕ → Bool) (k : ℕ) :
    rrConsumed₂ c k = ((Finset.range k).filter (fun j ↦ c j = false)).card := by rfl
@[simp, grind =] theorem rrConsumed₂_zero (c : ℕ → Bool) : rrConsumed₂ c 0 = 0 := by rfl

/-- Before step `k`, the numbers of samples consumed from the two populations sum to `k`. -/
theorem rrConsumed₁_add_rrConsumed₂ (c : ℕ → Bool) (k : ℕ) :
    rrConsumed₁ c k + rrConsumed₂ c k = k := by
  rw [rrConsumed₁_apply, rrConsumed₂_apply,
    Finset.filter_congr (p := fun j ↦ c j = false) (q := fun j ↦ ¬ c j = true)
      (fun j _ ↦ by cases c j <;> simp),
    Finset.card_filter_add_card_filter_not, Finset.card_range]

private theorem rrConsumed₂_eq_not (c : ℕ → Bool) (k : ℕ) :
    rrConsumed₂ c k = rrConsumed₁ (fun j ↦ !c j) k := by
  rw [rrConsumed₂_apply, rrConsumed₁_apply]
  exact congrArg Finset.card (Finset.filter_congr fun j _ ↦ by cases c j <;> simp)

private theorem rrConsumed₁_succ (c : ℕ → Bool) (k : ℕ) :
    rrConsumed₁ c (k + 1) = rrConsumed₁ c k + (if c k then 1 else 0) := by
  rw [rrConsumed₁_apply, rrConsumed₁_apply, Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp

private theorem rrConsumed₂_succ (c : ℕ → Bool) (k : ℕ) :
    rrConsumed₂ c (k + 1) = rrConsumed₂ c k + (if c k then 0 else 1) := by
  rw [rrConsumed₂_eq_not, rrConsumed₂_eq_not, rrConsumed₁_succ]; cases c k <;> rfl

private theorem rrConsumed₁_lt_of_lt {c : ℕ → Bool} {j k : ℕ} (hjk : j < k) (hc : c j = true) :
    rrConsumed₁ c j < rrConsumed₁ c k := by
  have hle : rrConsumed₁ c (j + 1) ≤ rrConsumed₁ c k :=
    monotone_nat_of_le_succ (fun m ↦ by rw [rrConsumed₁_succ]; omega) hjk
  rw [rrConsumed₁_succ, hc] at hle; simp only [↓reduceIte] at hle; omega

private theorem rrConsumed₂_lt_of_lt {c : ℕ → Bool} {j k : ℕ} (hjk : j < k) (hc : c j = false) :
    rrConsumed₂ c j < rrConsumed₂ c k := by
  rw [rrConsumed₂_eq_not, rrConsumed₂_eq_not]
  exact rrConsumed₁_lt_of_lt hjk (by simp [hc])

private theorem exists_rrConsumed₁_eq_of_lt (c : ℕ → Bool) :
    ∀ k i : ℕ, i < rrConsumed₁ c k → ∃ j < k, c j = true ∧ rrConsumed₁ c j = i
  | 0, _, hi => by simp at hi
  | k + 1, i, hi => by
    rw [rrConsumed₁_succ] at hi; cases hck : c k
    · simp only [hck, Bool.false_eq_true, ↓reduceIte, add_zero] at hi
      obtain ⟨j, hjk, hcj, hij⟩ := exists_rrConsumed₁_eq_of_lt c k i hi
      exact ⟨j, Nat.lt_succ_of_lt hjk, hcj, hij⟩
    · simp only [hck, ↓reduceIte] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · obtain ⟨j, hjk, hcj, hij⟩ := exists_rrConsumed₁_eq_of_lt c k i hlt
        exact ⟨j, Nat.lt_succ_of_lt hjk, hcj, hij⟩
      · exact ⟨k, Nat.lt_succ_self k, hck, rfl⟩

private theorem exists_rrConsumed₂_eq_of_lt (c : ℕ → Bool) (k i : ℕ) (hi : i < rrConsumed₂ c k) :
    ∃ j < k, c j = false ∧ rrConsumed₂ c j = i := by
  rw [rrConsumed₂_eq_not] at hi
  obtain ⟨j, hjk, hcj, hij⟩ := exists_rrConsumed₁_eq_of_lt (fun j ↦ !c j) k i hi
  exact ⟨j, hjk, by simpa using hcj, by rwa [rrConsumed₂_eq_not]⟩

/-- Bernoulli sample inspected at step `k` of the relative-risk inner algorithm on `ω`. -/
def innerRRStepSample (ω : RRInputSample) (k : ℕ) : Bool :=
  if ω.1 k then ω.2.1 (rrConsumed₁ ω.1 k) else ω.2.2 (rrConsumed₂ ω.1 k)

theorem innerRRStepSample_def :
    innerRRStepSample = fun ω k ↦
      if ω.1 k then ω.2.1 (rrConsumed₁ ω.1 k) else ω.2.2 (rrConsumed₂ ω.1 k) := by rfl

@[simp, grind =]
theorem innerRRStepSample_apply (ω : RRInputSample) (k : ℕ) :
    innerRRStepSample ω k =
      if ω.1 k then ω.2.1 (rrConsumed₁ ω.1 k) else ω.2.2 (rrConsumed₂ ω.1 k) := by rfl
private theorem innerRRStepSample_mk (c x₁ x₂ : ℕ → Bool) (k : ℕ) :
    innerRRStepSample (c, x₁, x₂) k =
      if c k then x₁ (rrConsumed₁ c k) else x₂ (rrConsumed₂ c k) := by rfl

/-- Termination predicate of the relative-risk inner algorithm: some iteration inspects `true`. -/
abbrev innerRRHalts (ω : RRInputSample) : Prop :=
  ∃ k : ℕ, innerRRStepSample ω k = true
theorem innerRRHalts_def :
    innerRRHalts = fun ω ↦ ∃ k : ℕ, innerRRStepSample ω k = true := by rfl
theorem innerRRHalts_iff (ω : RRInputSample) :
    innerRRHalts ω ↔ ∃ k : ℕ, innerRRStepSample ω k = true := by rfl

/-- Total number of samples consumed from population `1` upon termination, totalized to `1`. -/
def innerRRSampleCount₁ (ω : RRInputSample) : ℕ :=
  let _ := Classical.propDecidable (innerRRHalts ω)
  if h : innerRRHalts ω then rrConsumed₁ ω.1 (Nat.find h + 1) else 1
theorem innerRRSampleCount₁_def :
    innerRRSampleCount₁ = fun ω ↦
      let _ := Classical.propDecidable (innerRRHalts ω)
      if h : innerRRHalts ω then rrConsumed₁ ω.1 (Nat.find h + 1) else 1 := by rfl
theorem innerRRSampleCount₁_of_halts {ω : RRInputSample} (h : innerRRHalts ω) :
    innerRRSampleCount₁ ω = rrConsumed₁ ω.1 (Nat.find h + 1) := by
  rw [innerRRSampleCount₁_def]; exact dite_eq_left h
theorem innerRRSampleCount₁_of_not_halts {ω : RRInputSample} (h : ¬ innerRRHalts ω) :
    innerRRSampleCount₁ ω = 1 := by
  rw [innerRRSampleCount₁_def]; exact dite_eq_right h

/-- Total number of samples consumed from population `2` upon termination, totalized to `0`. -/
def innerRRSampleCount₂ (ω : RRInputSample) : ℕ :=
  let _ := Classical.propDecidable (innerRRHalts ω)
  if h : innerRRHalts ω then rrConsumed₂ ω.1 (Nat.find h + 1) else 0
theorem innerRRSampleCount₂_def :
    innerRRSampleCount₂ = fun ω ↦
      let _ := Classical.propDecidable (innerRRHalts ω)
      if h : innerRRHalts ω then rrConsumed₂ ω.1 (Nat.find h + 1) else 0 := by rfl
theorem innerRRSampleCount₂_of_halts {ω : RRInputSample} (h : innerRRHalts ω) :
    innerRRSampleCount₂ ω = rrConsumed₂ ω.1 (Nat.find h + 1) := by
  rw [innerRRSampleCount₂_def]; exact dite_eq_left h
theorem innerRRSampleCount₂_of_not_halts {ω : RRInputSample} (h : ¬ innerRRHalts ω) :
    innerRRSampleCount₂ ω = 0 := by
  rw [innerRRSampleCount₂_def]; exact dite_eq_right h

/-- Output bit `Y` of the relative-risk inner algorithm (`true` for population `1`, `false` for
population `2`), totalized to `true` on non-halting paths. -/
def innerRROutput (ω : RRInputSample) : Bool :=
  let _ := Classical.propDecidable (innerRRHalts ω)
  if h : innerRRHalts ω then ω.1 (Nat.find h) else true
theorem innerRROutput_def :
    innerRROutput = fun ω ↦
      let _ := Classical.propDecidable (innerRRHalts ω)
      if h : innerRRHalts ω then ω.1 (Nat.find h) else true := by rfl
theorem innerRROutput_of_halts {ω : RRInputSample} (h : innerRRHalts ω) :
    innerRROutput ω = ω.1 (Nat.find h) := by
  rw [innerRROutput_def]; exact dite_eq_left h
theorem innerRROutput_of_not_halts {ω : RRInputSample} (h : ¬ innerRRHalts ω) :
    innerRROutput ω = true := by
  rw [innerRROutput_def]; exact dite_eq_right h

/-! ### Joint distribution and discrete-moment helpers -/

private theorem multichoose_succ_natCast (m k : ℕ) :
    (Ring.multichoose ((m + 1 : ℕ) : ℝ) k : ℝ) = (Nat.choose (m + k) m : ℝ) := by
  rw [Ring.multichoose_eq, show ((m + 1 : ℕ) : ℝ) + (k : ℝ) - 1 = ((m + k : ℕ) : ℝ) by
    push_cast; ring, Ring.choose_natCast, Nat.choose_symm_add]
private theorem hasSum_choose_add_mul_pow (m : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ (Nat.choose (m + k) m : ℝ) * x ^ k) (1 / (1 - x) ^ (m + 1)) := by
  have h := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := ((m + 1 : ℕ) : ℝ)) hx
  rw [Real.rpow_natCast] at h
  exact h.congr_fun fun k ↦ by rw [multichoose_succ_natCast]
private theorem hasSum_prod_of_nonneg {α β : Type*} {f : α × β → ℝ} {g : α → ℝ} {s : ℝ}
    (hf : ∀ p, 0 ≤ f p) (hrow : ∀ a, HasSum (fun b ↦ f (a, b)) (g a)) (hg : HasSum g s) :
    HasSum f s := by
  have hsum : Summable f := (summable_prod_of_nonneg hf).mpr
    ⟨fun a ↦ (hrow a).summable, by simpa only [fun a ↦ (hrow a).tsum_eq] using hg.summable⟩
  exact hsum.hasSum_iff.mpr ((hsum.tsum_prod' fun a ↦ (hrow a).summable).trans
    (by simpa only [fun a ↦ (hrow a).tsum_eq] using hg.tsum_eq))
private theorem measureReal_sum_dirac_of_hasSum {Ω : Type*} [Countable Ω] [MeasurableSpace Ω]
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
private theorem cond_real_apply {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ : Measure Ω) (E A : Set Ω) :
    (cond μ E).real A = (μ.real E)⁻¹ * μ.real (E ∩ A) := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
private theorem map_eq_negativeBinomialMeasure_one {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → ℕ} {r q : ℝ}
    (hr0 : 0 ≤ r) (hq0 : 0 < q) (hrq : r + q = 1)
    (hpmf : ∀ n : ℕ, ν.real {ω | X ω = n} = r ^ n * q) :
    ν.map X = TauCeti.Probability.negativeBinomialMeasure 1 q := by
  have hq1 : q ≤ 1 := by linarith
  have hr_eq : r = 1 - q := by linarith
  let _ : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure 1 q) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure zero_le_one hq0 hq1
  refine Measure.ext_of_measureReal_singleton fun n ↦ ?_
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton zero_le_one hq0 hq1,
    TauCeti.Probability.negativeBinomialWeightReal_eq_coeff zero_le_one]
  change ν.real {ω | X ω = n} = _
  have hrpow : Real.rpow q 1 = q := Real.rpow_one q
  rw [hpmf n, hr_eq, hrpow]; simp only [Ring.multichoose_one, one_mul]; ring
private theorem geom_pmf_moments {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → ℕ} {r q : ℝ}
    (hr0 : 0 ≤ r) (hq0 : 0 < q) (hrq : r + q = 1)
    (hpmf : ∀ n : ℕ, ν.real {ω | X ω = n} = r ^ n * q) :
    MemLp (fun ω ↦ (X ω : ℝ)) 2 ν ∧
      (∫ ω, (X ω : ℝ) ∂ν = r / q) ∧
      (∫ ω, (X ω : ℝ) ^ 2 ∂ν = r * (1 + r) / q ^ 2) := by
  have hq1 : q ≤ 1 := by linarith
  have hr_eq : 1 - q = r := by linarith
  have hlaw := map_eq_negativeBinomialMeasure_one hr0 hq0 hrq hpmf
  have hmem : MemLp id (2 : ℝ≥0)
      (Measure.map (Nat.cast : ℕ → ℝ) (TauCeti.Probability.negativeBinomialMeasure 1 q)) :=
    TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2
  rw [← hlaw, Measure.map_map Measurable.of_discrete Measurable.of_discrete] at hmem
  have hint1 :=
    TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure zero_le_one hq0 hq1
  rw [← hlaw, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    integral_map Measurable.of_discrete.aemeasurable (f := fun x : ℝ ↦ x)
      aestronglyMeasurable_id, hr_eq] at hint1
  have hint2 :=
    TauCeti.Probability.integral_sq_map_cast_negativeBinomialMeasure zero_le_one hq0 hq1
  rw [← hlaw, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    integral_map Measurable.of_discrete.aemeasurable (f := fun x : ℝ ↦ x ^ 2)
      (by fun_prop), hr_eq] at hint2
  refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id
    Measurable.of_discrete.aemeasurable).mp hmem,
    by simpa only [Function.comp_apply, one_mul] using hint1, ?_⟩
  calc
    ∫ ω, (X ω : ℝ) ^ 2 ∂ν = 1 * r * (1 + 1 * r) / q ^ 2 := hint2
    _ = r * (1 + r) / q ^ 2 := by ring
private theorem sub_one_geom_pmf_of_shifted {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → ℕ} {r q : ℝ}
    (h0 : ν.real {ω | X ω = 0} = 0)
    (hpmf : ∀ n : ℕ, ν.real {ω | X ω = n + 1} = r ^ n * q) (n : ℕ) :
    ν.real {ω | X ω - 1 = n} = r ^ n * q := by
  rcases n with _ | m
  · have hdisj : Disjoint {ω | X ω = 0} {ω | X ω = 1} := by
      rw [Set.disjoint_iff]; rintro ω ⟨h₁, h₂⟩; simp only [mem_ofPred_eq] at h₁ h₂; omega
    rw [show {ω | X ω - 1 = 0} = {ω | X ω = 0} ∪ {ω | X ω = 1} by
        ext ω; simp only [mem_ofPred_eq, Set.mem_union]; omega,
      measureReal_union hdisj MeasurableSet.of_discrete, h0, zero_add]
    exact hpmf 0
  · rw [show {ω | X ω - 1 = m + 1} = {ω | X ω = (m + 1) + 1} by
      ext ω; simp only [mem_ofPred_eq]; omega, hpmf (m + 1)]
private theorem ae_natCast_eq_sub_one_add_one {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → ℕ}
    (h0 : ν.real {ω | X ω = 0} = 0) :
    (fun ω ↦ (X ω : ℝ)) =ᵐ[ν] fun ω ↦ ((X ω - 1 : ℕ) : ℝ) + 1 := by
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) ((measureReal_eq_zero_iff).mp h0)
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra hne; exact hω (by exact_mod_cast (show X ω = (X ω - 1) + 1 by omega))
private theorem shifted_geom_pmf_moments {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → ℕ} {r q : ℝ}
    (hr0 : 0 ≤ r) (hq0 : 0 < q) (hrq : r + q = 1) (h0 : ν.real {ω | X ω = 0} = 0)
    (hpmf : ∀ n : ℕ, ν.real {ω | X ω = n + 1} = r ^ n * q) :
    MemLp (fun ω ↦ (X ω : ℝ)) 2 ν ∧
      (∫ ω, (X ω : ℝ) ∂ν = 1 / q) ∧
      (∫ ω, (X ω : ℝ) ^ 2 ∂ν = (1 + r) / q ^ 2) := by
  obtain ⟨hmem, hmean, hsq⟩ :=
    geom_pmf_moments hr0 hq0 hrq (sub_one_geom_pmf_of_shifted h0 hpmf)
  have hint1 : Integrable (fun ω ↦ ((X ω - 1 : ℕ) : ℝ)) ν := hmem.integrable one_le_two
  have hint2 : Integrable (fun ω ↦ ((X ω - 1 : ℕ) : ℝ) ^ 2) ν := hmem.integrable_sq
  have hint12 : Integrable (fun ω ↦ ((X ω - 1 : ℕ) : ℝ) ^ 2 + 2 * ((X ω - 1 : ℕ) : ℝ)) ν :=
    hint2.add (hint1.const_mul 2)
  have hae := ae_natCast_eq_sub_one_add_one h0
  have hae_sq : (fun ω ↦ (X ω : ℝ) ^ 2) =ᵐ[ν]
      fun ω ↦ (((X ω - 1 : ℕ) : ℝ) ^ 2 + 2 * ((X ω - 1 : ℕ) : ℝ)) + 1 := by
    filter_upwards [hae] with ω hω; rw [hω]; ring
  refine ⟨(hmem.add (memLp_const (1 : ℝ))).ae_eq hae.symm, ?_, ?_⟩
  · rw [integral_congr_ae hae, integral_add hint1 (integrable_const 1),
      hmean, integral_const, probReal_univ, one_smul]; field_simp [hq0.ne']; linarith
  · rw [integral_congr_ae hae_sq, integral_add hint12 (integrable_const 1),
      integral_add hint2 (hint1.const_mul 2), integral_const_mul,
      hsq, hmean, integral_const, probReal_univ, one_smul, show r = 1 - q by linarith]
    field_simp [hq0.ne']; ring
private theorem variance_sub_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {X Y : Ω → ℝ} (hX : MemLp X 2 ν) (hY : MemLp Y 2 ν) :
    variance (fun ω ↦ X ω - Y ω) ν =
      (∫ ω, X ω ^ 2 ∂ν) + (∫ ω, Y ω ^ 2 ∂ν) - 2 * (∫ ω, X ω * Y ω ∂ν) -
        ((∫ ω, X ω ∂ν) - (∫ ω, Y ω ∂ν)) ^ 2 := by
  have hintX2Y2 : Integrable (fun ω ↦ X ω ^ 2 + Y ω ^ 2) ν := hX.integrable_sq.add hY.integrable_sq
  have hint2XY : Integrable (fun ω ↦ 2 * (X ω * Y ω)) ν := (hX.integrable_mul hY).const_mul 2
  have hvar := variance_eq_sub (hX.sub hY)
  change variance (fun ω ↦ X ω - Y ω) ν =
    (∫ ω, (X ω - Y ω) ^ 2 ∂ν) - (∫ ω, (X ω - Y ω) ∂ν) ^ 2 at hvar
  rw [hvar, show (fun ω ↦ (X ω - Y ω) ^ 2) =
      fun ω ↦ (X ω ^ 2 + Y ω ^ 2) - 2 * (X ω * Y ω) by funext ω; ring,
    integral_sub hintX2Y2 hint2XY, integral_add hX.integrable_sq hY.integrable_sq,
    integral_const_mul, integral_sub (hX.integrable one_le_two) (hY.integrable one_le_two)]
private theorem integral_discrete_eq_tsum {Ω : Type*} [Countable Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] (f : Ω → ℝ) :
    ∫ ω, f ω ∂ν = ∑' ω, ν.real {ω} * f ω := by
  conv_lhs => rw [← Measure.sum_smul_dirac ν]
  rw [integral_sum_dirac (fun ω ↦ measure_ne_top ν {ω})]; rfl

/-- Joint probability mass function of one execution of the relative-risk inner probability
transformation on `ℕ × ℕ × Bool`. -/
def innerRRWeightReal (p₁ p₂ : ℝ) (ω : ℕ × ℕ × Bool) : ℝ :=
  if ω.2.2 then
    if 1 ≤ ω.1 then
      (Nat.choose (ω.1 + ω.2.1 - 1) (ω.1 - 1) : ℝ) *
        (1 - p₁) ^ (ω.1 - 1) * (1 - p₂) ^ ω.2.1 * p₁ / 2 ^ (ω.1 + ω.2.1)
    else 0
  else
    if 1 ≤ ω.2.1 then
      (Nat.choose (ω.1 + ω.2.1 - 1) ω.1 : ℝ) *
        (1 - p₁) ^ ω.1 * (1 - p₂) ^ (ω.2.1 - 1) * p₂ / 2 ^ (ω.1 + ω.2.1)
    else 0

theorem innerRRWeightReal_def :
    innerRRWeightReal = fun p₁ p₂ ω ↦
      if ω.2.2 then
        if 1 ≤ ω.1 then
          (Nat.choose (ω.1 + ω.2.1 - 1) (ω.1 - 1) : ℝ) *
            (1 - p₁) ^ (ω.1 - 1) * (1 - p₂) ^ ω.2.1 * p₁ / 2 ^ (ω.1 + ω.2.1)
        else 0
      else
        if 1 ≤ ω.2.1 then
          (Nat.choose (ω.1 + ω.2.1 - 1) ω.1 : ℝ) *
            (1 - p₁) ^ ω.1 * (1 - p₂) ^ (ω.2.1 - 1) * p₂ / 2 ^ (ω.1 + ω.2.1)
        else 0 := by rfl

@[simp, grind =]
theorem innerRRWeightReal_true (p₁ p₂ : ℝ) (t₁ t₂ : ℕ) :
    innerRRWeightReal p₁ p₂ (t₁, t₂, true) =
      if 1 ≤ t₁ then
        (Nat.choose (t₁ + t₂ - 1) (t₁ - 1) : ℝ) *
          (1 - p₁) ^ (t₁ - 1) * (1 - p₂) ^ t₂ * p₁ / 2 ^ (t₁ + t₂)
      else 0 := by rfl

@[simp, grind =]
theorem innerRRWeightReal_false (p₁ p₂ : ℝ) (t₁ t₂ : ℕ) :
    innerRRWeightReal p₁ p₂ (t₁, t₂, false) =
      if 1 ≤ t₂ then
        (Nat.choose (t₁ + t₂ - 1) t₁ : ℝ) *
          (1 - p₁) ^ t₁ * (1 - p₂) ^ (t₂ - 1) * p₂ / 2 ^ (t₁ + t₂)
      else 0 := by rfl

/-- Exchanging `(p₁, t₁, true)` with `(p₂, t₂, false)` leaves `innerRRWeightReal` invariant. -/
theorem innerRRWeightReal_false_eq_true_swap (p₁ p₂ : ℝ) (t₁ t₂ : ℕ) :
    innerRRWeightReal p₁ p₂ (t₁, t₂, false) = innerRRWeightReal p₂ p₁ (t₂, t₁, true) := by
  rw [innerRRWeightReal_false, innerRRWeightReal_true]
  split_ifs with ht₂
  · rw [show Nat.choose (t₁ + t₂ - 1) t₁ = Nat.choose (t₂ + t₁ - 1) (t₂ - 1) by
      rw [add_comm t₂ t₁]; apply Nat.choose_symm_of_eq_add; omega, add_comm t₁ t₂]; ring
  · rfl

/-- For `p₁, p₂ ∈ (0, 1)`, the joint weights `innerRRWeightReal p₁ p₂ ω` are nonnegative. -/
theorem innerRRWeightReal_nonneg {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (ω : ℕ × ℕ × Bool) : 0 ≤ innerRRWeightReal p₁ p₂ ω := by
  have h1 : 0 ≤ 1 - p₁ := sub_nonneg.mpr hp₁.2.le
  have h2 : 0 ≤ 1 - p₂ := sub_nonneg.mpr hp₂.2.le
  have hp₁0 : 0 ≤ p₁ := hp₁.1.le; have hp₂0 : 0 ≤ p₂ := hp₂.1.le
  rw [innerRRWeightReal_def]; dsimp only; split_ifs <;> positivity

/-- First-population sample count `T₁` as a real-valued random variable on `ℕ × ℕ × Bool`. -/
def innerRRT₁ (ω : ℕ × ℕ × Bool) : ℝ := (ω.1 : ℝ)
theorem innerRRT₁_def : innerRRT₁ = fun ω : ℕ × ℕ × Bool ↦ (ω.1 : ℝ) := by rfl
@[simp, grind =]
theorem innerRRT₁_apply (t₁ t₂ : ℕ) (b : Bool) : innerRRT₁ (t₁, t₂, b) = (t₁ : ℝ) := by rfl

/-- Second-population sample count `T₂` as a real-valued random variable on `ℕ × ℕ × Bool`. -/
def innerRRT₂ (ω : ℕ × ℕ × Bool) : ℝ := (ω.2.1 : ℝ)
theorem innerRRT₂_def : innerRRT₂ = fun ω : ℕ × ℕ × Bool ↦ (ω.2.1 : ℝ) := by rfl
@[simp, grind =]
theorem innerRRT₂_apply (t₁ t₂ : ℕ) (b : Bool) : innerRRT₂ (t₁, t₂, b) = (t₂ : ℝ) := by rfl

/-- The output event `{Y = 1}` (`ω.2.2 = true`) on `ℕ × ℕ × Bool`. -/
def innerRREventOne : Set (ℕ × ℕ × Bool) := {ω | ω.2.2 = true}
theorem innerRREventOne_def : innerRREventOne = {ω | ω.2.2 = true} := by rfl
@[simp, grind =]
theorem mem_innerRREventOne (ω : ℕ × ℕ × Bool) : ω ∈ innerRREventOne ↔ ω.2.2 = true := by rfl

/-- The output event `{Y = 0}` (`ω.2.2 = false`) on `ℕ × ℕ × Bool`. -/
def innerRREventZero : Set (ℕ × ℕ × Bool) := {ω | ω.2.2 = false}
theorem innerRREventZero_def : innerRREventZero = {ω | ω.2.2 = false} := by rfl
@[simp, grind =]
theorem mem_innerRREventZero (ω : ℕ × ℕ × Bool) : ω ∈ innerRREventZero ↔ ω.2.2 = false := by rfl

private theorem measure_eq_smul_cond_add_smul_cond (μ : Measure (ℕ × ℕ × Bool))
    [IsFiniteMeasure μ] :
    μ = μ innerRREventOne • cond μ innerRREventOne +
        μ innerRREventZero • cond μ innerRREventZero := by
  ext t _
  have hcompl : innerRREventOneᶜ = innerRREventZero := by ext ⟨_, _, b⟩; cases b <;> simp
  simp only [add_apply, smul_apply, smul_eq_mul, mul_comm (μ _), ← hcompl]
  exact (cond_add_cond_compl_eq MeasurableSet.of_discrete μ).symm

private theorem innerRREventOne_inter_singleton_true (t₁ t₂ : ℕ) :
    innerRREventOne ∩ {(t₁, t₂, true)} = {(t₁, t₂, true)} := by ext ⟨_, _, _⟩; simp
private theorem innerRREventOne_inter_singleton_false (t₁ t₂ : ℕ) :
    innerRREventOne ∩ {(t₁, t₂, false)} = ∅ := by ext ⟨_, _, _⟩; simp
private theorem innerRREventZero_inter_singleton_true (t₁ t₂ : ℕ) :
    innerRREventZero ∩ {(t₁, t₂, true)} = ∅ := by ext ⟨_, _, _⟩; simp
private theorem innerRREventZero_inter_singleton_false (t₁ t₂ : ℕ) :
    innerRREventZero ∩ {(t₁, t₂, false)} = {(t₁, t₂, false)} := by ext ⟨_, _, _⟩; simp

private theorem hasSum_indicator_bool {w : ℕ × ℕ × Bool → ℝ} (b : Bool) {r : ℝ}
    (h : HasSum (fun p : ℕ × ℕ ↦ w (p.1, p.2, b)) r) :
    HasSum ({ω : ℕ × ℕ × Bool | ω.2.2 = b}.indicator w) r := by
  have hg : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.2, b)) :=
    fun ⟨_, _⟩ ⟨_, _⟩ hgc ↦ by simpa using hgc
  refine (hg.hasSum_iff ?_).mp (h.congr_fun fun p ↦ by simp)
  rintro ⟨t₁, t₂, b'⟩ hnot
  simp [show b' ≠ b from fun heq ↦ hnot ⟨(t₁, t₂), by simp [heq]⟩]

private theorem hasSum_indicator_fst_and_bool {w : ℕ × ℕ × Bool → ℝ} (t₁ : ℕ) (b : Bool) {r : ℝ}
    (h : HasSum (fun t₂ : ℕ ↦ w (t₁, t₂, b)) r) :
    HasSum (({ω : ℕ × ℕ × Bool | ω.2.2 = b} ∩ {ω | ω.1 = t₁}).indicator w) r := by
  have hg : Function.Injective (fun t₂ : ℕ ↦ (t₁, t₂, b)) := fun _ _ hgc ↦ by simpa using hgc
  refine (hg.hasSum_iff ?_).mp (h.congr_fun fun t₂ ↦ by simp)
  rintro ⟨t₁', t₂', b'⟩ hnot
  simp [show ¬ (b' = b ∧ t₁' = t₁) by rintro ⟨rfl, rfl⟩; exact hnot ⟨t₂', rfl⟩]

private theorem hasSum_indicator_snd_and_bool {w : ℕ × ℕ × Bool → ℝ} (t₂ : ℕ) (b : Bool) {r : ℝ}
    (h : HasSum (fun t₁ : ℕ ↦ w (t₁, t₂, b)) r) :
    HasSum (({ω : ℕ × ℕ × Bool | ω.2.2 = b} ∩ {ω | ω.2.1 = t₂}).indicator w) r := by
  have hg : Function.Injective (fun t₁ : ℕ ↦ (t₁, t₂, b)) := fun _ _ hgc ↦ by simpa using hgc
  refine (hg.hasSum_iff ?_).mp (h.congr_fun fun t₁ ↦ by simp)
  rintro ⟨t₁', t₂', b'⟩ hnot
  simp [show ¬ (b' = b ∧ t₂' = t₂) by rintro ⟨rfl, rfl⟩; exact hnot ⟨t₁', rfl⟩]

/-- Probability measure on `ℕ × ℕ × Bool` governing one execution of the relative-risk inner
probability transformation, totalized outside `p₁, p₂ ∈ (0, 1)` to `Measure.dirac (1, 0, true)`. -/
def innerRRMeasure (p₁ p₂ : ℝ) : Measure (ℕ × ℕ × Bool) :=
  if p₁ ∈ Ioo 0 1 ∧ p₂ ∈ Ioo 0 1 then
    Measure.sum (fun ω ↦ ENNReal.ofReal (innerRRWeightReal p₁ p₂ ω) • Measure.dirac ω)
  else
    Measure.dirac (1, 0, true)

theorem innerRRMeasure_def :
    innerRRMeasure = fun p₁ p₂ ↦
      if p₁ ∈ Ioo 0 1 ∧ p₂ ∈ Ioo 0 1 then
        Measure.sum (fun ω ↦ ENNReal.ofReal (innerRRWeightReal p₁ p₂ ω) • Measure.dirac ω)
      else Measure.dirac (1, 0, true) := by rfl

theorem innerRRMeasure_eq_sum_dirac {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    innerRRMeasure p₁ p₂ =
      Measure.sum (fun ω ↦ ENNReal.ofReal (innerRRWeightReal p₁ p₂ ω) • Measure.dirac ω) := by
  rw [innerRRMeasure_def]; exact ite_eq_left ⟨hp₁, hp₂⟩

@[simp, grind =]
theorem innerRRMeasure_singleton {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (ω : ℕ × ℕ × Bool) :
    innerRRMeasure p₁ p₂ {ω} = ENNReal.ofReal (innerRRWeightReal p₁ p₂ ω) := by
  rw [innerRRMeasure_eq_sum_dirac hp₁ hp₂]; exact Measure.sum_smul_dirac_singleton

@[simp, grind =]
theorem innerRRMeasure_real_singleton {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (ω : ℕ × ℕ × Bool) :
    (innerRRMeasure p₁ p₂).real {ω} = innerRRWeightReal p₁ p₂ ω := by
  rw [measureReal_def, innerRRMeasure_singleton hp₁ hp₂,
    ENNReal.toReal_ofReal (innerRRWeightReal_nonneg hp₁ hp₂ ω)]

private theorem hasSum_innerRRWeightReal_true_t₂ {p₁ p₂ : ℝ} (hp₂ : p₂ ∈ Ioo 0 1) (m : ℕ) :
    HasSum (fun t₂ : ℕ ↦ innerRRWeightReal p₁ p₂ (m + 1, t₂, true))
      (((1 - p₁) / (1 + p₂)) ^ m * (p₁ / (1 + p₂))) := by
  have hx : |(1 - p₂) / 2| < 1 := by rw [abs_of_pos (by linarith [hp₂.2])]; linarith [hp₂.1]
  have h1p₂ : 0 < 1 + p₂ := by linarith [hp₂.1]
  have h := (hasSum_choose_add_mul_pow m hx).mul_left (((1 - p₁) / 2) ^ m * (p₁ / 2))
  rw [show ((1 - p₁) / 2) ^ m * (p₁ / 2) * (1 / (1 - (1 - p₂) / 2) ^ (m + 1)) =
      ((1 - p₁) / (1 + p₂)) ^ m * (p₁ / (1 + p₂)) by
    rw [show 1 - (1 - p₂) / 2 = (1 + p₂) / 2 by ring, div_pow, div_pow, div_pow, pow_succ,
      pow_succ]; field_simp [h1p₂.ne']] at h
  refine h.congr_fun fun t₂ ↦ ?_
  simp only [innerRRWeightReal_true, Nat.succ_le_succ (Nat.zero_le m), ↓reduceIte,
    show m + 1 + t₂ - 1 = m + t₂ by omega, Nat.add_sub_cancel,
    show (2 : ℝ) ^ (m + 1 + t₂) = 2 ^ m * 2 * 2 ^ t₂ by
      rw [add_assoc, pow_add, pow_add, pow_one]; ring,
    div_pow]
  field_simp

private theorem hasSum_innerRRWeightReal_true_t₁ {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (t₂ : ℕ) :
    HasSum (fun t₁ : ℕ ↦ innerRRWeightReal p₁ p₂ (t₁, t₂, true))
      (((1 - p₂) / (1 + p₁)) ^ t₂ * (p₁ / (1 + p₁))) := by
  rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, innerRRWeightReal_true]
  rw [show (if 1 ≤ 0 then (Nat.choose (0 + t₂ - 1) (0 - 1) : ℝ) * (1 - p₁) ^ (0 - 1) *
      (1 - p₂) ^ t₂ * p₁ / 2 ^ (0 + t₂) else 0) = 0 by simp, sub_zero]
  have hx : |(1 - p₁) / 2| < 1 := by rw [abs_of_pos (by linarith [hp₁.2])]; linarith [hp₁.1]
  have h1p₁ : 0 < 1 + p₁ := by linarith [hp₁.1]
  have h := (hasSum_choose_add_mul_pow t₂ hx).mul_left (((1 - p₂) / 2) ^ t₂ * (p₁ / 2))
  rw [show ((1 - p₂) / 2) ^ t₂ * (p₁ / 2) * (1 / (1 - (1 - p₁) / 2) ^ (t₂ + 1)) =
      ((1 - p₂) / (1 + p₁)) ^ t₂ * (p₁ / (1 + p₁)) by
    rw [show 1 - (1 - p₁) / 2 = (1 + p₁) / 2 by ring, div_pow, div_pow, div_pow, pow_succ,
      pow_succ]; field_simp [h1p₁.ne']] at h
  refine h.congr_fun fun m ↦ ?_
  simp only [Nat.succ_le_succ (Nat.zero_le m), ↓reduceIte, Nat.add_sub_cancel,
    show Nat.choose (m + 1 + t₂ - 1) m = Nat.choose (t₂ + m) t₂ by
      rw [show m + 1 + t₂ - 1 = t₂ + m by omega, Nat.choose_symm_add],
    show (2 : ℝ) ^ (m + 1 + t₂) = 2 ^ t₂ * 2 * 2 ^ m by
      rw [show m + 1 + t₂ = t₂ + 1 + m by omega, pow_add, pow_add, pow_one], div_pow]
  field_simp

private theorem hasSum_innerRRWeightReal_false_t₂ {p₁ p₂ : ℝ} (hp₂ : p₂ ∈ Ioo 0 1) (t₁ : ℕ) :
    HasSum (fun t₂ : ℕ ↦ innerRRWeightReal p₁ p₂ (t₁, t₂, false))
      (((1 - p₁) / (1 + p₂)) ^ t₁ * (p₂ / (1 + p₂))) := by
  simpa only [innerRRWeightReal_false_eq_true_swap] using hasSum_innerRRWeightReal_true_t₁ hp₂ t₁

private theorem hasSum_innerRRWeightReal_false_t₁ {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (k : ℕ) :
    HasSum (fun t₁ : ℕ ↦ innerRRWeightReal p₁ p₂ (t₁, k + 1, false))
      (((1 - p₂) / (1 + p₁)) ^ k * (p₂ / (1 + p₁))) := by
  simpa only [innerRRWeightReal_false_eq_true_swap] using hasSum_innerRRWeightReal_true_t₂ hp₁ k

private theorem hasSum_innerRRWeightReal_false {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    HasSum (fun p : ℕ × ℕ ↦ innerRRWeightReal p₁ p₂ (p.1, p.2, false))
      (1 - rrTransProb p₁ p₂) := by
  have hr0 : 0 ≤ (1 - p₁) / (1 + p₂) :=
    div_nonneg (sub_nonneg.mpr hp₁.2.le) (by linarith [hp₂.1])
  have hr1 : (1 - p₁) / (1 + p₂) < 1 :=
    (div_lt_one (by linarith [hp₂.1])).mpr (by linarith [hp₁.1, hp₂.1])
  have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_right (p₂ / (1 + p₂))
  rw [show (1 - (1 - p₁) / (1 + p₂))⁻¹ * (p₂ / (1 + p₂)) = 1 - rrTransProb p₁ p₂ by
    rw [one_sub_rrTransProb hp₁ hp₂]
    field_simp [(by linarith [hp₂.1] : 1 + p₂ ≠ 0), (add_pos hp₁.1 hp₂.1).ne',
      (add_pos hp₂.1 hp₁.1).ne']; ring] at hgeom
  exact hasSum_prod_of_nonneg (fun p ↦ innerRRWeightReal_nonneg hp₁ hp₂ (p.1, p.2, false))
    (fun t₁ ↦ hasSum_innerRRWeightReal_false_t₂ hp₂ t₁) hgeom

private theorem hasSum_innerRRWeightReal_true {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    HasSum (fun p : ℕ × ℕ ↦ innerRRWeightReal p₁ p₂ (p.1, p.2, true)) (rrTransProb p₁ p₂) := by
  have hswap := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (hasSum_innerRRWeightReal_false hp₂ hp₁)
  rw [one_sub_rrTransProb hp₂ hp₁, add_comm p₂ p₁, ← rrTransProb_apply] at hswap
  exact hswap.congr_fun fun p ↦ by
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
      innerRRWeightReal_false_eq_true_swap]

/-- For `p₁, p₂ ∈ (0, 1)`, the joint weights `innerRRWeightReal p₁ p₂` sum to `1`. -/
theorem hasSum_innerRRWeightReal {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    HasSum (innerRRWeightReal p₁ p₂) 1 := by
  have hadd := (hasSum_indicator_bool true (hasSum_innerRRWeightReal_true hp₁ hp₂)).add
    (hasSum_indicator_bool false (hasSum_innerRRWeightReal_false hp₁ hp₂))
  rw [add_sub_cancel] at hadd
  exact hadd.congr_fun fun ⟨_, _, b⟩ ↦ by cases b <;> simp

/-- `innerRRMeasure p₁ p₂` is unconditionally a probability measure. -/
instance isProbabilityMeasure_innerRRMeasure (p₁ p₂ : ℝ) :
    IsProbabilityMeasure (innerRRMeasure p₁ p₂) := by
  rw [innerRRMeasure_def]; dsimp only; split_ifs with h
  · exact (hasSum_innerRRWeightReal h.1 h.2).isProbabilityMeasure_sum_dirac
      (innerRRWeightReal_nonneg h.1 h.2)
  · infer_instance

/-! ### Sample-path cylinder probabilities, almost-sure termination, and pushforward law -/

private theorem measurableSet_fairChoice_event (n a : ℕ) (b₀ : Bool) :
    MeasurableSet {c : ℕ → Bool | rrConsumed₁ c n = a ∧ c n = b₀} ∧
      (bernoulliSeqMeasure (1 / 2)).real {c : ℕ → Bool | rrConsumed₁ c n = a ∧ c n = b₀} =
        (Nat.choose n a : ℝ) / 2 ^ (n + 1) := by
  let piece : Finset ℕ → Set (ℕ → Bool) := fun S ↦
    {c : ℕ → Bool | ∀ j < n + 1, c j = if j = n then b₀ else decide (j ∈ S)}
  have hset : {c : ℕ → Bool | rrConsumed₁ c n = a ∧ c n = b₀} =
      ⋃ S ∈ (Finset.range n).powersetCard a, piece S := by
    ext c; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_powersetCard, piece]
    refine ⟨fun ⟨ha, hb₀⟩ ↦ ⟨(Finset.range n).filter (fun j ↦ c j = true),
      ⟨Finset.filter_subset _ _, by rwa [← rrConsumed₁_apply]⟩, fun j hj ↦ ?_⟩, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjn | rfl
      · simp [hjn.ne, Finset.mem_filter, Finset.mem_range.mpr hjn]
      · simp [hb₀]
    · rintro ⟨S, ⟨hSsub, hScard⟩, hcS⟩
      have hfil : (Finset.range n).filter (fun j ↦ c j = true) = S := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨hjn, hcj⟩ ↦ by simpa [hjn.ne, hcj] using hcS j (Nat.lt_succ_of_lt hjn),
          fun hjS ↦ ⟨Finset.mem_range.mp (hSsub hjS),
            by simpa [(Finset.mem_range.mp (hSsub hjS)).ne, hjS] using
              hcS j (Nat.lt_succ_of_lt (Finset.mem_range.mp (hSsub hjS)))⟩⟩
      exact ⟨by rw [rrConsumed₁_apply, hfil, hScard], by simpa using hcS n (Nat.lt_succ_self n)⟩
  have hm : ∀ S ∈ (Finset.range n).powersetCard a, MeasurableSet (piece S) :=
    fun _ _ ↦ measurableSet_bernoulliSeq_prefix (n + 1) _
  have hd : Set.PairwiseDisjoint (↑((Finset.range n).powersetCard a)) piece := by
    intro S₁ hS₁ S₂ hS₂ hne; rw [Function.onFun, Set.disjoint_left]; intro c hc₁ hc₂; apply hne
    ext j; refine ⟨fun hj₁ ↦ ?_, fun hj₂ ↦ ?_⟩
    · have hjn := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hS₁).1 hj₁)
      have h2 := (hc₁ j (Nat.lt_succ_of_lt hjn)).symm.trans (hc₂ j (Nat.lt_succ_of_lt hjn))
      simpa [hjn.ne, hj₁] using h2
    · have hjn := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hS₂).1 hj₂)
      have h1 := (hc₂ j (Nat.lt_succ_of_lt hjn)).symm.trans (hc₁ j (Nat.lt_succ_of_lt hjn))
      simpa [hjn.ne, hj₂] using h1
  refine ⟨by rw [hset]; exact Finset.measurableSet_biUnion _ hm, ?_⟩
  rw [hset, measureReal_biUnion_finset hd hm,
    Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ) / 2 ^ (n + 1)) fun S _ ↦ ?_]
  · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul, mul_one_div]
  · rw [bernoulliSeqMeasure_real_prefix ⟨by norm_num, by norm_num⟩ (n + 1),
      Finset.prod_congr rfl (g := fun _ ↦ (1 / 2 : ℝ)) fun j _ ↦ by split_ifs <;> norm_num,
      Finset.prod_const, Finset.card_range, one_div_pow]

private theorem innerRR_halts_eq_true_set (m t₂ : ℕ) :
    {ω : RRInputSample | innerRRHalts ω ∧
        (innerRRSampleCount₁ ω, innerRRSampleCount₂ ω, innerRROutput ω) = (m + 1, t₂, true)} =
      {c : ℕ → Bool | rrConsumed₁ c (m + t₂) = m ∧ c (m + t₂) = true} ×ˢ
        ({x₁ : ℕ → Bool | (∀ i < m, x₁ i = false) ∧ x₁ m = true} ×ˢ
          {x₂ : ℕ → Bool | ∀ i < t₂, x₂ i = false}) := by
  ext ⟨c, x₁, x₂⟩; simp only [mem_ofPred_eq, mem_prod, Prod.mk.injEq]; constructor
  · rintro ⟨h, hc₁, hc₂, hout⟩
    rw [innerRRSampleCount₁_of_halts h] at hc₁; rw [innerRRSampleCount₂_of_halts h] at hc₂
    rw [innerRROutput_of_halts h] at hout; dsimp only at hc₁ hc₂ hout
    set k₀ := Nat.find h
    have hk₀_eq : k₀ = m + t₂ := by have := rrConsumed₁_add_rrConsumed₂ c (k₀ + 1); omega
    have hcm : rrConsumed₁ c k₀ = m := by
      have := rrConsumed₁_succ c k₀; rw [hout] at this; simp only [↓reduceIte] at this; omega
    have hspec : innerRRStepSample (c, x₁, x₂) k₀ = true := Nat.find_spec h
    rw [innerRRStepSample_mk, hout, hcm] at hspec
    refine ⟨⟨hk₀_eq ▸ hcm, hk₀_eq ▸ hout⟩, ⟨fun i hi ↦ ?_, by simpa using hspec⟩, fun i hi ↦ ?_⟩
    · obtain ⟨j, hjk₀, hcj, hij⟩ := exists_rrConsumed₁_eq_of_lt c k₀ i (by omega)
      have hmin := Nat.find_min h hjk₀; rw [innerRRStepSample_mk, hcj, hij] at hmin
      simpa using hmin
    · have := rrConsumed₁_add_rrConsumed₂ c k₀
      obtain ⟨j, hjk₀, hcj, hij⟩ := exists_rrConsumed₂_eq_of_lt c k₀ i (by omega)
      have hmin := Nat.find_min h hjk₀; rw [innerRRStepSample_mk, hcj, hij] at hmin
      simpa using hmin
  · rintro ⟨⟨hcm, hcout⟩, ⟨hx₁f, hx₁t⟩, hx₂f⟩
    set k₀ := m + t₂
    have hct₂ : rrConsumed₂ c k₀ = t₂ := by have := rrConsumed₁_add_rrConsumed₂ c k₀; omega
    have hstep_k₀ : innerRRStepSample (c, x₁, x₂) k₀ = true := by
      rw [innerRRStepSample_mk, hcout, hcm]; simpa using hx₁t
    have h : innerRRHalts (c, x₁, x₂) := ⟨k₀, hstep_k₀⟩
    have hfind : Nat.find h = k₀ := (Nat.find_eq_iff h).mpr ⟨hstep_k₀, fun j hjk₀ ↦ by
      rw [innerRRStepSample_mk]; cases hcj : c j
      · simp [hx₂f _ (hct₂ ▸ rrConsumed₂_lt_of_lt hjk₀ hcj)]
      · simp [hx₁f _ (hcm ▸ rrConsumed₁_lt_of_lt hjk₀ hcj)]⟩
    refine ⟨h, ?_, ?_, by rw [innerRROutput_of_halts h, hfind]; exact hcout⟩
    · rw [innerRRSampleCount₁_of_halts h, hfind]; dsimp only; rw [rrConsumed₁_succ, hcout, hcm]
      simp
    · rw [innerRRSampleCount₂_of_halts h, hfind]; dsimp only; rw [rrConsumed₂_succ, hcout, hct₂]
      simp
private def rrSwapInput (ω : RRInputSample) : RRInputSample :=
  (fun j ↦ !ω.1 j, ω.2.2, ω.2.1)
private theorem innerRRStepSample_swap (ω : RRInputSample) (k : ℕ) :
    innerRRStepSample (rrSwapInput ω) k = innerRRStepSample ω k := by
  rcases ω with ⟨c, x₁, x₂⟩
  simp only [rrSwapInput, innerRRStepSample_apply, ← rrConsumed₂_eq_not]
  rw [show rrConsumed₂ (fun j ↦ !c j) k = rrConsumed₁ c k by
    rw [rrConsumed₂_eq_not]; congr; funext j; simp]
  cases c k <;> rfl
private theorem innerRRHalts_and_run_swap (ω : RRInputSample) (t₁ t₂ : ℕ) (b : Bool) :
    (innerRRHalts ω ∧
        (innerRRSampleCount₁ ω, innerRRSampleCount₂ ω, innerRROutput ω) = (t₁, t₂, b)) ↔
      (innerRRHalts (rrSwapInput ω) ∧
        (innerRRSampleCount₁ (rrSwapInput ω), innerRRSampleCount₂ (rrSwapInput ω),
          innerRROutput (rrSwapInput ω)) = (t₂, t₁, !b)) := by
  have hiff : innerRRHalts (rrSwapInput ω) ↔ innerRRHalts ω := by
    simp only [innerRRHalts_iff, innerRRStepSample_swap]
  by_cases h : innerRRHalts ω
  · have h' : innerRRHalts (rrSwapInput ω) := hiff.mpr h
    have hfind : Nat.find h' = Nat.find h := (Nat.find_eq_iff h').mpr
      ⟨by rw [innerRRStepSample_swap]; exact Nat.find_spec h,
        fun j hj ↦ by rw [innerRRStepSample_swap]; exact Nat.find_min h hj⟩
    have hc₁ : innerRRSampleCount₁ (rrSwapInput ω) = innerRRSampleCount₂ ω := by
      rw [innerRRSampleCount₁_of_halts h', innerRRSampleCount₂_of_halts h, hfind]
      exact (rrConsumed₂_eq_not ω.1 _).symm
    have hc₂ : innerRRSampleCount₂ (rrSwapInput ω) = innerRRSampleCount₁ ω := by
      rw [innerRRSampleCount₂_of_halts h', innerRRSampleCount₁_of_halts h, hfind]
      dsimp [rrSwapInput]; rw [rrConsumed₂_eq_not]; congr; funext j; simp
    have hout : innerRROutput (rrSwapInput ω) = !innerRROutput ω := by
      rw [innerRROutput_of_halts h', innerRROutput_of_halts h, hfind]; rfl
    simp only [h, h', true_and, hc₁, hc₂, hout, Prod.mk.injEq, and_left_comm]
    exact ⟨fun ⟨a, c, d⟩ ↦ ⟨a, c, by rw [d]⟩,
      fun ⟨a, c, d⟩ ↦ ⟨a, c, by simpa using congrArg not d⟩⟩
  · simp [h, show ¬ innerRRHalts (rrSwapInput ω) from mt hiff.mp h]
private theorem innerRR_halts_eq_false_set (t₁ k : ℕ) :
    {ω : RRInputSample | innerRRHalts ω ∧
        (innerRRSampleCount₁ ω, innerRRSampleCount₂ ω, innerRROutput ω) = (t₁, k + 1, false)} =
      {c : ℕ → Bool | rrConsumed₁ c (t₁ + k) = t₁ ∧ c (t₁ + k) = false} ×ˢ
        ({x₁ : ℕ → Bool | ∀ i < t₁, x₁ i = false} ×ˢ
          {x₂ : ℕ → Bool | (∀ i < k, x₂ i = false) ∧ x₂ k = true}) := by
  ext ⟨c, x₁, x₂⟩
  rw [mem_ofPred_eq, innerRRHalts_and_run_swap _ t₁ (k + 1) false, Bool.not_false]
  change rrSwapInput (c, x₁, x₂) ∈ {ω | innerRRHalts ω ∧
    (innerRRSampleCount₁ ω, innerRRSampleCount₂ ω, innerRROutput ω) = (k + 1, t₁, true)} ↔ _
  rw [innerRR_halts_eq_true_set k t₁]
  simp only [rrSwapInput, mem_prod, mem_ofPred_eq, ← rrConsumed₂_eq_not, add_comm k t₁]
  have hsum := rrConsumed₁_add_rrConsumed₂ c (t₁ + k)
  refine ⟨fun ⟨⟨hc₂, hcf⟩, hx₂, hx₁⟩ ↦ ⟨⟨by omega, by simpa using hcf⟩, hx₁, hx₂⟩,
    fun ⟨⟨hc₁, hcf⟩, hx₁, hx₂⟩ ↦ ⟨⟨by omega, by simp [hcf]⟩, hx₂, hx₁⟩⟩
private theorem innerRR_halts_eq_true_zero_empty (t₂ : ℕ) :
    {ω : RRInputSample | innerRRHalts ω ∧
      (innerRRSampleCount₁ ω, innerRRSampleCount₂ ω, innerRROutput ω) = (0, t₂, true)} = ∅ := by
  ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨h, heq⟩; rcases Prod.mk.inj heq with ⟨hc₁, heq'⟩
  rw [innerRRSampleCount₁_of_halts h, rrConsumed₁_succ,
    (innerRROutput_of_halts h).symm.trans (Prod.mk.inj heq').2] at hc₁
  simp at hc₁
private theorem innerRR_halts_eq_false_zero_empty (t₁ : ℕ) :
    {ω : RRInputSample | innerRRHalts ω ∧
      (innerRRSampleCount₁ ω, innerRRSampleCount₂ ω, innerRROutput ω) = (t₁, 0, false)} = ∅ := by
  ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false,
    innerRRHalts_and_run_swap ω t₁ 0 false, Bool.not_false]
  exact fun h ↦ by
    have hmem : rrSwapInput ω ∈ {ω' | innerRRHalts ω' ∧
        (innerRRSampleCount₁ ω', innerRRSampleCount₂ ω', innerRROutput ω') = (0, t₁, true)} := h
    rw [innerRR_halts_eq_true_zero_empty] at hmem; exact hmem
private theorem measurableSet_first_true (m : ℕ) :
    MeasurableSet {x : ℕ → Bool | (∀ i < m, x i = false) ∧ x m = true} := by
  rw [first_true_eq_prefix m]; exact measurableSet_bernoulliSeq_prefix (m + 1) _
private theorem measurableSet_innerRR_halts_and_eq (q : ℕ × ℕ × Bool) :
    MeasurableSet {ω : RRInputSample | innerRRHalts ω ∧
      (innerRRSampleCount₁ ω, innerRRSampleCount₂ ω, innerRROutput ω) = q} := by
  rcases q with ⟨t₁, t₂, b⟩; cases b
  · rcases t₂ with _ | k
    · rw [innerRR_halts_eq_false_zero_empty]; exact MeasurableSet.empty
    · rw [innerRR_halts_eq_false_set]
      exact (measurableSet_fairChoice_event (t₁ + k) t₁ false).1.prod
        ((measurableSet_bernoulliSeq_prefix t₁ _).prod (measurableSet_first_true k))
  · rcases t₁ with _ | m
    · rw [innerRR_halts_eq_true_zero_empty]; exact MeasurableSet.empty
    · rw [innerRR_halts_eq_true_set]
      exact (measurableSet_fairChoice_event (m + t₂) m true).1.prod
        ((measurableSet_first_true m).prod (measurableSet_bernoulliSeq_prefix t₂ _))

/-- Exact sample-path probability of halting with sample counts and output `q = (t₁, t₂, b)` under
`rrInputMeasure p₁ p₂` for `p₁, p₂ ∈ (0, 1)`. -/
theorem rrInputMeasure_real_halts_and_eq {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (q : ℕ × ℕ × Bool) :
    (rrInputMeasure p₁ p₂).real {ω | innerRRHalts ω ∧
      (innerRRSampleCount₁ ω, innerRRSampleCount₂ ω, innerRROutput ω) = q} =
      innerRRWeightReal p₁ p₂ q := by
  have hp₁_cc := Ioo_subset_Icc_self hp₁; have hp₂_cc := Ioo_subset_Icc_self hp₂
  rcases q with ⟨t₁, t₂, b⟩; cases b
  · rcases t₂ with _ | k
    · rw [innerRR_halts_eq_false_zero_empty, measureReal_empty]; simp
    · rw [innerRR_halts_eq_false_set, rrInputMeasure_apply, measureReal_prod_prod,
        measureReal_prod_prod, (measurableSet_fairChoice_event (t₁ + k) t₁ false).2,
        bernoulliSeqMeasure_real_all_false hp₁_cc t₁,
        bernoulliSeqMeasure_real_first_true hp₂_cc k, innerRRWeightReal_false]
      simp only [Nat.succ_le_succ (Nat.zero_le k), ↓reduceIte,
        show t₁ + (k + 1) - 1 = t₁ + k by omega,
        show t₁ + k + 1 = t₁ + (k + 1) by omega, Nat.add_sub_cancel]; ring
  · rcases t₁ with _ | m
    · rw [innerRR_halts_eq_true_zero_empty, measureReal_empty]; simp
    · rw [innerRR_halts_eq_true_set, rrInputMeasure_apply, measureReal_prod_prod,
        measureReal_prod_prod, (measurableSet_fairChoice_event (m + t₂) m true).2,
        bernoulliSeqMeasure_real_first_true hp₁_cc m,
        bernoulliSeqMeasure_real_all_false hp₂_cc t₂, innerRRWeightReal_true]
      simp only [Nat.succ_le_succ (Nat.zero_le m), ↓reduceIte,
        show m + 1 + t₂ - 1 = m + t₂ by omega,
        show m + t₂ + 1 = m + 1 + t₂ by omega, Nat.add_sub_cancel]; ring

private theorem measurableSet_innerRRHalts :
    MeasurableSet {ω : RRInputSample | innerRRHalts ω} := by
  rw [show {ω : RRInputSample | innerRRHalts ω} = ⋃ q : ℕ × ℕ × Bool, {ω | innerRRHalts ω ∧
    (innerRRSampleCount₁ ω, innerRRSampleCount₂ ω, innerRROutput ω) = q} by ext ω; simp]
  exact MeasurableSet.iUnion measurableSet_innerRR_halts_and_eq
private theorem preimage_innerRRRun_singleton (q : ℕ × ℕ × Bool) :
    (fun ω : RRInputSample ↦
      (innerRRSampleCount₁ ω, innerRRSampleCount₂ ω, innerRROutput ω)) ⁻¹' {q} =
      {ω | innerRRHalts ω ∧
        (innerRRSampleCount₁ ω, innerRRSampleCount₂ ω, innerRROutput ω) = q} ∪
        (if q = (1, 0, true) then {ω | innerRRHalts ω}ᶜ else ∅) := by
  ext ω; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq]
  by_cases h : innerRRHalts ω
  · refine ⟨fun hq ↦ Or.inl ⟨h, hq⟩, fun h2 ↦ h2.elim And.right fun htail ↦ ?_⟩
    split_ifs at htail <;> exact False.elim (by first | exact htail h | exact htail)
  · rw [innerRRSampleCount₁_of_not_halts h, innerRRSampleCount₂_of_not_halts h,
      innerRROutput_of_not_halts h]
    split_ifs with hq₀
    · subst hq₀; exact ⟨fun _ ↦ Or.inr h, fun _ ↦ rfl⟩
    · exact ⟨fun hq ↦ False.elim (hq₀ hq.symm),
        fun h2 ↦ h2.elim (fun h1 ↦ False.elim (h h1.1)) False.elim⟩

/-- For `p₁, p₂ ∈ (0, 1)`, the relative-risk inner algorithm halts with probability `1` under
`rrInputMeasure p₁ p₂`. -/
theorem rrInputMeasure_innerRRHalts {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    rrInputMeasure p₁ p₂ {ω | innerRRHalts ω} = 1 := by
  let f : ℕ × ℕ × Bool → Set RRInputSample := fun q ↦
    {ω | innerRRHalts ω ∧ (innerRRSampleCount₁ ω, innerRRSampleCount₂ ω, innerRROutput ω) = q}
  have hdisj : Pairwise fun q₁ q₂ ↦ Disjoint (f q₁) (f q₂) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ hne (h₁.symm.trans h₂)
  rw [show {ω : RRInputSample | innerRRHalts ω} = ⋃ q, f q by ext ω; simp [f],
    measure_iUnion hdisj measurableSet_innerRR_halts_and_eq]
  have hterm : ∀ q, rrInputMeasure p₁ p₂ (f q) = ENNReal.ofReal (innerRRWeightReal p₁ p₂ q) :=
    fun q ↦ by rw [← rrInputMeasure_real_halts_and_eq hp₁ hp₂ q, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (innerRRWeightReal_nonneg hp₁ hp₂)
    (hasSum_innerRRWeightReal hp₁ hp₂).summable, (hasSum_innerRRWeightReal hp₁ hp₂).tsum_eq,
    ENNReal.ofReal_one]

/-- Real-valued probability `(rrInputMeasure p₁ p₂).real {ω | innerRRHalts ω} = 1`. -/
theorem rrInputMeasure_real_innerRRHalts {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    (rrInputMeasure p₁ p₂).real {ω | innerRRHalts ω} = 1 := by
  rw [measureReal_def, rrInputMeasure_innerRRHalts hp₁ hp₂, ENNReal.toReal_one]

/-- Almost-sure termination of the relative-risk inner algorithm under `rrInputMeasure p₁ p₂`. -/
theorem ae_rrInputMeasure_innerRRHalts {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∀ᵐ ω ∂(rrInputMeasure p₁ p₂), innerRRHalts ω := by
  rw [ae_iff]; change rrInputMeasure p₁ p₂ ({ω | innerRRHalts ω}ᶜ) = 0
  rw [measure_compl measurableSet_innerRRHalts (measure_ne_top _ _),
    rrInputMeasure_innerRRHalts hp₁ hp₂, measure_univ, tsub_self]

/-- Measurability of the joint sample-count and output map of the relative-risk inner algorithm. -/
theorem measurable_innerRRRun :
    Measurable (fun ω : RRInputSample ↦
      (innerRRSampleCount₁ ω, innerRRSampleCount₂ ω, innerRROutput ω)) := by
  refine measurable_to_countable' fun q ↦ ?_
  rw [preimage_innerRRRun_singleton]; refine (measurableSet_innerRR_halts_and_eq q).union ?_
  split_ifs; exacts [measurableSet_innerRRHalts.compl, MeasurableSet.empty]

/-- Under `rrInputMeasure p₁ p₂` for `p₁, p₂ ∈ (0, 1)`, `(innerRRSampleCount₁, innerRRSampleCount₂,
innerRROutput)` has law `innerRRMeasure p₁ p₂`. -/
theorem hasLaw_innerRRRun {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    HasLaw (fun ω ↦ (innerRRSampleCount₁ ω, innerRRSampleCount₂ ω, innerRROutput ω))
      (innerRRMeasure p₁ p₂) (rrInputMeasure p₁ p₂) where
  aemeasurable := measurable_innerRRRun.aemeasurable
  map_eq := Measure.ext_of_singleton fun q ↦ by
    rw [Measure.map_apply measurable_innerRRRun MeasurableSet.of_discrete,
      innerRRMeasure_singleton hp₁ hp₂, preimage_innerRRRun_singleton]
    have hnull : rrInputMeasure p₁ p₂ ({ω | innerRRHalts ω}ᶜ) = 0 :=
      (ae_iff (μ := rrInputMeasure p₁ p₂)).mp (ae_rrInputMeasure_innerRRHalts hp₁ hp₂)
    have hdisj : Disjoint {ω : RRInputSample | innerRRHalts ω ∧
        (innerRRSampleCount₁ ω, innerRRSampleCount₂ ω, innerRROutput ω) = q}
        (if q = (1, 0, true) then {ω | innerRRHalts ω}ᶜ else ∅) := by
      rw [Set.disjoint_left]; rintro ω ⟨hH, _⟩ hB
      split_ifs at hB <;> first | exact hB hH | exact hB
    have hmB : MeasurableSet (if q = (1, 0, true) then {ω | innerRRHalts ω}ᶜ else ∅) := by
      split_ifs; exacts [measurableSet_innerRRHalts.compl, MeasurableSet.empty]
    rw [measure_union hdisj hmB,
      show rrInputMeasure p₁ p₂ (if q = (1, 0, true) then {ω | innerRRHalts ω}ᶜ else ∅) = 0 by
        split_ifs; exacts [hnull, measure_empty],
      add_zero, ← rrInputMeasure_real_halts_and_eq hp₁ hp₂ q,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-! ### Output probabilities, conditional distributions, and sample-count moments -/

/-- For `p₁, p₂ ∈ (0, 1)`, the nontermination probability `(1 - (p₁ + p₂) / 2) ^ n` after `n`
steps tends to `0`. -/
theorem tendsto_pow_innerRR_nontermination {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ (1 - (p₁ + p₂) / 2) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hp₁.2, hp₂.2]) (by linarith [hp₁.1, hp₂.1])

/-- For `p₁, p₂ ∈ (0, 1)`, `Pr[Y = 1] = rrTransProb p₁ p₂` under `innerRRMeasure p₁ p₂`. -/
@[simp, grind =]
theorem innerRRMeasure_real_eventOne {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    (innerRRMeasure p₁ p₂).real innerRREventOne = rrTransProb p₁ p₂ := by
  rw [innerRRMeasure_eq_sum_dirac hp₁ hp₂, innerRREventOne_def]
  exact measureReal_sum_dirac_of_hasSum (innerRRWeightReal_nonneg hp₁ hp₂) {ω | ω.2.2 = true}
    (hasSum_indicator_bool true (hasSum_innerRRWeightReal_true hp₁ hp₂))

/-- For `p₁, p₂ ∈ (0, 1)`, `Pr[Y = 0] = 1 - rrTransProb p₁ p₂` under `innerRRMeasure p₁ p₂`. -/
@[simp, grind =]
theorem innerRRMeasure_real_eventZero {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    (innerRRMeasure p₁ p₂).real innerRREventZero = 1 - rrTransProb p₁ p₂ := by
  rw [innerRRMeasure_eq_sum_dirac hp₁ hp₂, innerRREventZero_def]
  exact measureReal_sum_dirac_of_hasSum (innerRRWeightReal_nonneg hp₁ hp₂) {ω | ω.2.2 = false}
    (hasSum_indicator_bool false (hasSum_innerRRWeightReal_false hp₁ hp₂))

/-- Output probability `(rrInputMeasure p₁ p₂).real {ω | innerRROutput ω = true} = rrTransProb`. -/
theorem rrInputMeasure_real_output_true {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    (rrInputMeasure p₁ p₂).real {ω | innerRROutput ω = true} = rrTransProb p₁ p₂ := by
  simpa [innerRREventOne_def] using
    (hasLaw_innerRRRun hp₁ hp₂).measureReal_eq (p := fun q ↦ q.2.2 = true)
      MeasurableSet.of_discrete |>.trans (innerRRMeasure_real_eventOne hp₁ hp₂)

/-- Output probability `(rrInputMeasure p₁ p₂).real {ω | innerRROutput ω = false}` equals
`1 - rrTransProb p₁ p₂`. -/
theorem rrInputMeasure_real_output_false {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    (rrInputMeasure p₁ p₂).real {ω | innerRROutput ω = false} = 1 - rrTransProb p₁ p₂ := by
  simpa [innerRREventZero_def] using
    (hasLaw_innerRRRun hp₁ hp₂).measureReal_eq (p := fun q ↦ q.2.2 = false)
      MeasurableSet.of_discrete |>.trans (innerRRMeasure_real_eventZero hp₁ hp₂)

/-- `cond (innerRRMeasure p₁ p₂) innerRREventOne` is a probability measure for `p₁, p₂ ∈ (0, 1)`. -/
theorem isProbabilityMeasure_cond_innerRRMeasure_eventOne {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    IsProbabilityMeasure (cond (innerRRMeasure p₁ p₂) innerRREventOne) := by
  refine cond_isProbabilityMeasure ?_
  rw [← measureReal_ne_zero_iff, innerRRMeasure_real_eventOne hp₁ hp₂]
  exact (rrTransProb_pos hp₁ hp₂).ne'

/-- `cond (innerRRMeasure p₁ p₂) innerRREventZero` is a probability measure for
`p₁, p₂ ∈ (0, 1)`. -/
theorem isProbabilityMeasure_cond_innerRRMeasure_eventZero {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    IsProbabilityMeasure (cond (innerRRMeasure p₁ p₂) innerRREventZero) := by
  refine cond_isProbabilityMeasure ?_
  rw [← measureReal_ne_zero_iff, innerRRMeasure_real_eventZero hp₁ hp₂]
  exact (sub_pos.mpr (rrTransProb_lt_one hp₁ hp₂)).ne'

/-- Joint conditional PMF `Pr[T₁ = t₁, T₂ = t₂ | Y = 1]` for `innerRRMeasure`. -/
theorem innerRRMeasure_cond_eventOne_real_joint {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) (t₁ t₂ : ℕ) :
    (cond (innerRRMeasure p₁ p₂) innerRREventOne).real {ω | ω.1 = t₁ ∧ ω.2.1 = t₂} =
      if 1 ≤ t₁ then
        (Nat.choose (t₁ + t₂ - 1) (t₁ - 1) : ℝ) *
          (1 - p₁) ^ (t₁ - 1) * (1 - p₂) ^ t₂ * (p₁ + p₂) / 2 ^ (t₁ + t₂)
      else 0 := by
  rw [cond_real_apply, show innerRREventOne ∩ {ω | ω.1 = t₁ ∧ ω.2.1 = t₂} = {(t₁, t₂, true)} by
      ext ⟨_, _, _⟩; simp [and_comm, and_left_comm],
    innerRRMeasure_real_eventOne hp₁ hp₂, innerRRMeasure_real_singleton hp₁ hp₂,
    innerRRWeightReal_true, rrTransProb_apply]
  split_ifs <;> [field_simp [hp₁.1.ne', (add_pos hp₁.1 hp₂.1).ne']; simp]

/-- Joint conditional PMF `Pr[T₁ = t₁, T₂ = t₂ | Y = 0]` for `innerRRMeasure`. -/
theorem innerRRMeasure_cond_eventZero_real_joint {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) (t₁ t₂ : ℕ) :
    (cond (innerRRMeasure p₁ p₂) innerRREventZero).real {ω | ω.1 = t₁ ∧ ω.2.1 = t₂} =
      if 1 ≤ t₂ then
        (Nat.choose (t₁ + t₂ - 1) t₁ : ℝ) *
          (1 - p₁) ^ t₁ * (1 - p₂) ^ (t₂ - 1) * (p₁ + p₂) / 2 ^ (t₁ + t₂)
      else 0 := by
  rw [cond_real_apply, show innerRREventZero ∩ {ω | ω.1 = t₁ ∧ ω.2.1 = t₂} = {(t₁, t₂, false)} by
      ext ⟨_, _, _⟩; simp [and_comm, and_left_comm],
    innerRRMeasure_real_eventZero hp₁ hp₂, one_sub_rrTransProb hp₁ hp₂,
    innerRRMeasure_real_singleton hp₁ hp₂, innerRRWeightReal_false]
  split_ifs <;> [field_simp [hp₂.1.ne', (add_pos hp₁.1 hp₂.1).ne']; simp]

/-- Joint probability `Pr[T₁ = m + 1, Y = 1] = ((1 - p₁) / (1 + p₂)) ^ m * (p₁ / (1 + p₂))`. -/
theorem innerRRMeasure_real_t₁_succ_and_eventOne {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) (m : ℕ) :
    (innerRRMeasure p₁ p₂).real (innerRREventOne ∩ {ω | ω.1 = m + 1}) =
      ((1 - p₁) / (1 + p₂)) ^ m * (p₁ / (1 + p₂)) := by
  rw [innerRRMeasure_eq_sum_dirac hp₁ hp₂, innerRREventOne_def]
  exact measureReal_sum_dirac_of_hasSum (innerRRWeightReal_nonneg hp₁ hp₂) _
    (hasSum_indicator_fst_and_bool (m + 1) true (hasSum_innerRRWeightReal_true_t₂ hp₂ m))

/-- Under `cond (innerRRMeasure p₁ p₂) innerRREventOne`, `{T₁ = 0}` has probability `0`. -/
theorem innerRRMeasure_cond_eventOne_real_t₁_zero {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    (cond (innerRRMeasure p₁ p₂) innerRREventOne).real {ω | ω.1 = 0} = 0 := by
  rw [cond_real_apply, innerRRMeasure_eq_sum_dirac hp₁ hp₂, innerRREventOne_def,
    measureReal_sum_dirac_of_hasSum (innerRRWeightReal_nonneg hp₁ hp₂) _
      (hasSum_indicator_fst_and_bool 0 true (r := 0) (by simp)), mul_zero]

/-- Marginal conditional PMF `Pr[T₁ = m + 1 | Y = 1]` for `innerRRMeasure`. -/
theorem innerRRMeasure_cond_eventOne_real_t₁_succ {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) (m : ℕ) :
    (cond (innerRRMeasure p₁ p₂) innerRREventOne).real {ω | ω.1 = m + 1} =
      ((1 - p₁) / (1 + p₂)) ^ m * ((p₁ + p₂) / (1 + p₂)) := by
  rw [cond_real_apply, innerRRMeasure_real_eventOne hp₁ hp₂,
    innerRRMeasure_real_t₁_succ_and_eventOne hp₁ hp₂ m, rrTransProb_apply]
  field_simp [hp₁.1.ne', (by linarith [hp₂.1] : 1 + p₂ ≠ 0), (add_pos hp₁.1 hp₂.1).ne']

/-- Marginal conditional PMF `Pr[T₁ = t | Y = 0]` for `innerRRMeasure`. -/
theorem innerRRMeasure_cond_eventZero_real_t₁ {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) (t : ℕ) :
    (cond (innerRRMeasure p₁ p₂) innerRREventZero).real {ω | ω.1 = t} =
      ((1 - p₁) / (1 + p₂)) ^ t * ((p₁ + p₂) / (1 + p₂)) := by
  rw [cond_real_apply, innerRRMeasure_real_eventZero hp₁ hp₂, one_sub_rrTransProb hp₁ hp₂,
    innerRRMeasure_eq_sum_dirac hp₁ hp₂, innerRREventZero_def,
    measureReal_sum_dirac_of_hasSum (innerRRWeightReal_nonneg hp₁ hp₂) _
      (hasSum_indicator_fst_and_bool t false (hasSum_innerRRWeightReal_false_t₂ hp₂ t))]
  field_simp [hp₂.1.ne', (by linarith [hp₂.1] : 1 + p₂ ≠ 0), (add_pos hp₁.1 hp₂.1).ne']

/-- Marginal conditional PMF `Pr[T₂ = t | Y = 1]` for `innerRRMeasure`. -/
theorem innerRRMeasure_cond_eventOne_real_t₂ {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) (t : ℕ) :
    (cond (innerRRMeasure p₁ p₂) innerRREventOne).real {ω | ω.2.1 = t} =
      ((1 - p₂) / (1 + p₁)) ^ t * ((p₁ + p₂) / (1 + p₁)) := by
  rw [cond_real_apply, innerRRMeasure_real_eventOne hp₁ hp₂, rrTransProb_apply,
    innerRRMeasure_eq_sum_dirac hp₁ hp₂, innerRREventOne_def,
    measureReal_sum_dirac_of_hasSum (innerRRWeightReal_nonneg hp₁ hp₂) _
      (hasSum_indicator_snd_and_bool t true (hasSum_innerRRWeightReal_true_t₁ hp₁ t))]
  field_simp [hp₁.1.ne', (by linarith [hp₁.1] : 1 + p₁ ≠ 0), (add_pos hp₁.1 hp₂.1).ne']

/-- Under `cond (innerRRMeasure p₁ p₂) innerRREventZero`, `{T₂ = 0}` has probability `0`. -/
theorem innerRRMeasure_cond_eventZero_real_t₂_zero {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    (cond (innerRRMeasure p₁ p₂) innerRREventZero).real {ω | ω.2.1 = 0} = 0 := by
  rw [cond_real_apply, innerRRMeasure_eq_sum_dirac hp₁ hp₂, innerRREventZero_def,
    measureReal_sum_dirac_of_hasSum (innerRRWeightReal_nonneg hp₁ hp₂) _
      (hasSum_indicator_snd_and_bool 0 false (r := 0) (by simp)), mul_zero]

/-- Marginal conditional PMF `Pr[T₂ = k + 1 | Y = 0]` for `innerRRMeasure`. -/
theorem innerRRMeasure_cond_eventZero_real_t₂_succ {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) (k : ℕ) :
    (cond (innerRRMeasure p₁ p₂) innerRREventZero).real {ω | ω.2.1 = k + 1} =
      ((1 - p₂) / (1 + p₁)) ^ k * ((p₁ + p₂) / (1 + p₁)) := by
  rw [cond_real_apply, innerRRMeasure_real_eventZero hp₁ hp₂, one_sub_rrTransProb hp₁ hp₂,
    innerRRMeasure_eq_sum_dirac hp₁ hp₂, innerRREventZero_def,
    measureReal_sum_dirac_of_hasSum (innerRRWeightReal_nonneg hp₁ hp₂) _
      (hasSum_indicator_snd_and_bool (k + 1) false (hasSum_innerRRWeightReal_false_t₁ hp₁ k))]
  field_simp [hp₂.1.ne', (by linarith [hp₁.1] : 1 + p₁ ≠ 0), (add_pos hp₁.1 hp₂.1).ne']

private theorem rr_shifted_moments {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → ℕ} {a b : ℝ}
    (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) (h0 : ν.real {ω | X ω = 0} = 0)
    (hpmf : ∀ m : ℕ, ν.real {ω | X ω = m + 1} = ((1 - a) / (1 + b)) ^ m * ((a + b) / (1 + b))) :
    MemLp (fun ω ↦ (X ω : ℝ)) 2 ν ∧
      (∫ ω, (X ω : ℝ) ∂ν = (1 + b) / (a + b)) ∧
      (∫ ω, (X ω : ℝ) ^ 2 ∂ν = (2 - a + b) * (1 + b) / (a + b) ^ 2) := by
  have h1b : 1 + b ≠ 0 := by linarith [hb.1]
  obtain ⟨hmem, hmean, hsq⟩ := shifted_geom_pmf_moments
    (div_nonneg (sub_nonneg.mpr ha.2.le) (by linarith [hb.1]))
    (div_pos (add_pos ha.1 hb.1) (by linarith [hb.1]))
    (by field_simp [h1b]; ring) h0 hpmf
  refine ⟨hmem, by rw [hmean, one_div_div], ?_⟩
  rw [hsq]; field_simp [h1b, (add_pos ha.1 hb.1).ne']; ring

private theorem rr_unshifted_moments {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → ℕ} {a b : ℝ}
    (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1)
    (hpmf : ∀ t : ℕ, ν.real {ω | X ω = t} = ((1 - a) / (1 + b)) ^ t * ((a + b) / (1 + b))) :
    MemLp (fun ω ↦ (X ω : ℝ)) 2 ν ∧
      (∫ ω, (X ω : ℝ) ∂ν = (1 - a) / (a + b)) ∧
      (∫ ω, (X ω : ℝ) ^ 2 ∂ν = (2 - a + b) * (1 - a) / (a + b) ^ 2) := by
  have h1b : 1 + b ≠ 0 := by linarith [hb.1]
  obtain ⟨hmem, hmean, hsq⟩ := geom_pmf_moments
    (div_nonneg (sub_nonneg.mpr ha.2.le) (by linarith [hb.1]))
    (div_pos (add_pos ha.1 hb.1) (by linarith [hb.1]))
    (by field_simp [h1b]; ring) hpmf
  refine ⟨hmem, by rw [hmean, div_div_div_cancel_right₀ h1b], ?_⟩
  rw [hsq]; field_simp [h1b, (add_pos ha.1 hb.1).ne']; ring

private theorem innerRRT₁_cond_eventOne_moments {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₁ 2 (cond (innerRRMeasure p₁ p₂) innerRREventOne) ∧
      (∫ ω, innerRRT₁ ω ∂(cond (innerRRMeasure p₁ p₂) innerRREventOne) =
        (1 + p₂) / (p₁ + p₂)) ∧
      (∫ ω, (innerRRT₁ ω) ^ 2 ∂(cond (innerRRMeasure p₁ p₂) innerRREventOne) =
        (2 - p₁ + p₂) * (1 + p₂) / (p₁ + p₂) ^ 2) := by
  let _ := isProbabilityMeasure_cond_innerRRMeasure_eventOne hp₁ hp₂
  exact rr_shifted_moments hp₁ hp₂ (innerRRMeasure_cond_eventOne_real_t₁_zero hp₁ hp₂)
    (innerRRMeasure_cond_eventOne_real_t₁_succ hp₁ hp₂)

private theorem innerRRT₁_cond_eventZero_moments {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₁ 2 (cond (innerRRMeasure p₁ p₂) innerRREventZero) ∧
      (∫ ω, innerRRT₁ ω ∂(cond (innerRRMeasure p₁ p₂) innerRREventZero) =
        (1 - p₁) / (p₁ + p₂)) ∧
      (∫ ω, (innerRRT₁ ω) ^ 2 ∂(cond (innerRRMeasure p₁ p₂) innerRREventZero) =
        (2 - p₁ + p₂) * (1 - p₁) / (p₁ + p₂) ^ 2) := by
  let _ := isProbabilityMeasure_cond_innerRRMeasure_eventZero hp₁ hp₂
  exact rr_unshifted_moments hp₁ hp₂ (innerRRMeasure_cond_eventZero_real_t₁ hp₁ hp₂)

private theorem innerRRT₂_cond_eventOne_moments {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₂ 2 (cond (innerRRMeasure p₁ p₂) innerRREventOne) ∧
      (∫ ω, innerRRT₂ ω ∂(cond (innerRRMeasure p₁ p₂) innerRREventOne) =
        (1 - p₂) / (p₁ + p₂)) ∧
      (∫ ω, (innerRRT₂ ω) ^ 2 ∂(cond (innerRRMeasure p₁ p₂) innerRREventOne) =
        (2 + p₁ - p₂) * (1 - p₂) / (p₁ + p₂) ^ 2) := by
  let _ := isProbabilityMeasure_cond_innerRRMeasure_eventOne hp₁ hp₂
  have h := rr_unshifted_moments hp₂ hp₁ (X := fun ω ↦ ω.2.1)
    (ν := cond (innerRRMeasure p₁ p₂) innerRREventOne) fun t ↦ by
      rw [add_comm p₂ p₁]; exact innerRRMeasure_cond_eventOne_real_t₂ hp₁ hp₂ t
  rw [add_comm p₂ p₁, show 2 - p₂ + p₁ = 2 + p₁ - p₂ by ring] at h; exact h

private theorem innerRRT₂_cond_eventZero_moments {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₂ 2 (cond (innerRRMeasure p₁ p₂) innerRREventZero) ∧
      (∫ ω, innerRRT₂ ω ∂(cond (innerRRMeasure p₁ p₂) innerRREventZero) =
        (1 + p₁) / (p₁ + p₂)) ∧
      (∫ ω, (innerRRT₂ ω) ^ 2 ∂(cond (innerRRMeasure p₁ p₂) innerRREventZero) =
        (2 + p₁ - p₂) * (1 + p₁) / (p₁ + p₂) ^ 2) := by
  let _ := isProbabilityMeasure_cond_innerRRMeasure_eventZero hp₁ hp₂
  have h := rr_shifted_moments hp₂ hp₁ (X := fun ω ↦ ω.2.1)
    (ν := cond (innerRRMeasure p₁ p₂) innerRREventZero)
    (innerRRMeasure_cond_eventZero_real_t₂_zero hp₁ hp₂) fun k ↦ by
      rw [add_comm p₂ p₁]; exact innerRRMeasure_cond_eventZero_real_t₂_succ hp₁ hp₂ k
  rw [add_comm p₂ p₁, show 2 - p₂ + p₁ = 2 + p₁ - p₂ by ring] at h; exact h

/-- `L²` integrability of `T₁` conditioned on `Y = 1` under `innerRRMeasure p₁ p₂`. -/
theorem memLp_innerRRT₁_cond_eventOne {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₁ 2 (cond (innerRRMeasure p₁ p₂) innerRREventOne) :=
  (innerRRT₁_cond_eventOne_moments hp₁ hp₂).1

/-- `L²` integrability of `T₁` conditioned on `Y = 0` under `innerRRMeasure p₁ p₂`. -/
theorem memLp_innerRRT₁_cond_eventZero {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₁ 2 (cond (innerRRMeasure p₁ p₂) innerRREventZero) :=
  (innerRRT₁_cond_eventZero_moments hp₁ hp₂).1

/-- `L²` integrability of `T₂` conditioned on `Y = 1` under `innerRRMeasure p₁ p₂`. -/
theorem memLp_innerRRT₂_cond_eventOne {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₂ 2 (cond (innerRRMeasure p₁ p₂) innerRREventOne) :=
  (innerRRT₂_cond_eventOne_moments hp₁ hp₂).1

/-- `L²` integrability of `T₂` conditioned on `Y = 0` under `innerRRMeasure p₁ p₂`. -/
theorem memLp_innerRRT₂_cond_eventZero {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₂ 2 (cond (innerRRMeasure p₁ p₂) innerRREventZero) :=
  (innerRRT₂_cond_eventZero_moments hp₁ hp₂).1

/-- Unconditional `L²` integrability of `T₁` under `innerRRMeasure p₁ p₂`. -/
theorem memLp_innerRRT₁ {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₁ 2 (innerRRMeasure p₁ p₂) := by
  rw [measure_eq_smul_cond_add_smul_cond (innerRRMeasure p₁ p₂), memLp_add_measure]
  exact ⟨(memLp_innerRRT₁_cond_eventOne hp₁ hp₂).smul_measure (measure_ne_top _ _),
    (memLp_innerRRT₁_cond_eventZero hp₁ hp₂).smul_measure (measure_ne_top _ _)⟩

/-- Unconditional `L²` integrability of `T₂` under `innerRRMeasure p₁ p₂`. -/
theorem memLp_innerRRT₂ {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₂ 2 (innerRRMeasure p₁ p₂) := by
  rw [measure_eq_smul_cond_add_smul_cond (innerRRMeasure p₁ p₂), memLp_add_measure]
  exact ⟨(memLp_innerRRT₂_cond_eventOne hp₁ hp₂).smul_measure (measure_ne_top _ _),
    (memLp_innerRRT₂_cond_eventZero hp₁ hp₂).smul_measure (measure_ne_top _ _)⟩

/-- Conditional expectation `E[T₁ | Y = 1] = (1 + p₂) / (p₁ + p₂)` for `innerRRMeasure`. -/
theorem integral_innerRRT₁_cond_eventOne {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, innerRRT₁ ω ∂(cond (innerRRMeasure p₁ p₂) innerRREventOne) = (1 + p₂) / (p₁ + p₂) :=
  (innerRRT₁_cond_eventOne_moments hp₁ hp₂).2.1

/-- Conditional expectation `E[T₁ | Y = 0] = (1 - p₁) / (p₁ + p₂)` for `innerRRMeasure`. -/
theorem integral_innerRRT₁_cond_eventZero {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, innerRRT₁ ω ∂(cond (innerRRMeasure p₁ p₂) innerRREventZero) = (1 - p₁) / (p₁ + p₂) :=
  (innerRRT₁_cond_eventZero_moments hp₁ hp₂).2.1

/-- Conditional expectation `E[T₂ | Y = 1] = (1 - p₂) / (p₁ + p₂)` for `innerRRMeasure`. -/
theorem integral_innerRRT₂_cond_eventOne {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, innerRRT₂ ω ∂(cond (innerRRMeasure p₁ p₂) innerRREventOne) = (1 - p₂) / (p₁ + p₂) :=
  (innerRRT₂_cond_eventOne_moments hp₁ hp₂).2.1

/-- Conditional expectation `E[T₂ | Y = 0] = (1 + p₁) / (p₁ + p₂)` for `innerRRMeasure`. -/
theorem integral_innerRRT₂_cond_eventZero {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, innerRRT₂ ω ∂(cond (innerRRMeasure p₁ p₂) innerRREventZero) = (1 + p₁) / (p₁ + p₂) :=
  (innerRRT₂_cond_eventZero_moments hp₁ hp₂).2.1

/-- Conditional second moment `E[T₁ ^ 2 | Y = 1] = (2 - p₁ + p₂)(1 + p₂) / (p₁ + p₂) ^ 2`. -/
theorem integral_sq_innerRRT₁_cond_eventOne {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, (innerRRT₁ ω) ^ 2 ∂(cond (innerRRMeasure p₁ p₂) innerRREventOne) =
      (2 - p₁ + p₂) * (1 + p₂) / (p₁ + p₂) ^ 2 :=
  (innerRRT₁_cond_eventOne_moments hp₁ hp₂).2.2

/-- Conditional second moment `E[T₂ ^ 2 | Y = 1] = (2 + p₁ - p₂)(1 - p₂) / (p₁ + p₂) ^ 2`. -/
theorem integral_sq_innerRRT₂_cond_eventOne {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, (innerRRT₂ ω) ^ 2 ∂(cond (innerRRMeasure p₁ p₂) innerRREventOne) =
      (2 + p₁ - p₂) * (1 - p₂) / (p₁ + p₂) ^ 2 :=
  (innerRRT₂_cond_eventOne_moments hp₁ hp₂).2.2

/-- Conditional second moment `E[T₁ ^ 2 | Y = 0] = (2 - p₁ + p₂)(1 - p₁) / (p₁ + p₂) ^ 2`. -/
theorem integral_sq_innerRRT₁_cond_eventZero {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, (innerRRT₁ ω) ^ 2 ∂(cond (innerRRMeasure p₁ p₂) innerRREventZero) =
      (2 - p₁ + p₂) * (1 - p₁) / (p₁ + p₂) ^ 2 :=
  (innerRRT₁_cond_eventZero_moments hp₁ hp₂).2.2

/-- Conditional second moment `E[T₂ ^ 2 | Y = 0] = (2 + p₁ - p₂)(1 + p₁) / (p₁ + p₂) ^ 2`. -/
theorem integral_sq_innerRRT₂_cond_eventZero {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, (innerRRT₂ ω) ^ 2 ∂(cond (innerRRMeasure p₁ p₂) innerRREventZero) =
      (2 + p₁ - p₂) * (1 + p₁) / (p₁ + p₂) ^ 2 :=
  (innerRRT₂_cond_eventZero_moments hp₁ hp₂).2.2

private theorem integral_total_eventOne_eventZero {μ : Measure (ℕ × ℕ × Bool)}
    [IsProbabilityMeasure μ] {f : ℕ × ℕ × Bool → ℝ}
    (hf1 : Integrable f (cond μ innerRREventOne))
    (hf0 : Integrable f (cond μ innerRREventZero)) :
    ∫ ω, f ω ∂μ =
      μ.real innerRREventOne * (∫ ω, f ω ∂(cond μ innerRREventOne)) +
        μ.real innerRREventZero * (∫ ω, f ω ∂(cond μ innerRREventZero)) := by
  conv_lhs => rw [measure_eq_smul_cond_add_smul_cond μ]
  rw [integral_add_measure (hf1.smul_measure (measure_ne_top _ _))
      (hf0.smul_measure (measure_ne_top _ _)),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ← measureReal_def, ← measureReal_def]

/-- Unconditional expectation `E[T₁] = 1 / (p₁ + p₂)` for `innerRRMeasure`. -/
theorem integral_innerRRT₁ {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, innerRRT₁ ω ∂(innerRRMeasure p₁ p₂) = 1 / (p₁ + p₂) := by
  rw [integral_total_eventOne_eventZero
    ((memLp_innerRRT₁_cond_eventOne hp₁ hp₂).integrable one_le_two)
    ((memLp_innerRRT₁_cond_eventZero hp₁ hp₂).integrable one_le_two),
    innerRRMeasure_real_eventOne hp₁ hp₂, innerRRMeasure_real_eventZero hp₁ hp₂,
    one_sub_rrTransProb hp₁ hp₂, rrTransProb_apply,
    integral_innerRRT₁_cond_eventOne hp₁ hp₂, integral_innerRRT₁_cond_eventZero hp₁ hp₂]
  field_simp [(add_pos hp₁.1 hp₂.1).ne']; ring

/-- Unconditional expectation `E[T₂] = 1 / (p₁ + p₂)` for `innerRRMeasure`. -/
theorem integral_innerRRT₂ {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, innerRRT₂ ω ∂(innerRRMeasure p₁ p₂) = 1 / (p₁ + p₂) := by
  rw [integral_total_eventOne_eventZero
    ((memLp_innerRRT₂_cond_eventOne hp₁ hp₂).integrable one_le_two)
    ((memLp_innerRRT₂_cond_eventZero hp₁ hp₂).integrable one_le_two),
    innerRRMeasure_real_eventOne hp₁ hp₂, innerRRMeasure_real_eventZero hp₁ hp₂,
    one_sub_rrTransProb hp₁ hp₂, rrTransProb_apply,
    integral_innerRRT₂_cond_eventOne hp₁ hp₂, integral_innerRRT₂_cond_eventZero hp₁ hp₂]
  field_simp [(add_pos hp₁.1 hp₂.1).ne']; ring

private def flipBoolEquiv : ℕ × ℕ × Bool ≃ ℕ × ℕ × Bool where
  toFun ω := (ω.1, ω.2.1, !ω.2.2)
  invFun ω := (ω.1, ω.2.1, !ω.2.2)
  left_inv := fun ⟨_, _, b⟩ ↦ by cases b <;> rfl
  right_inv := fun ⟨_, _, b⟩ ↦ by cases b <;> rfl

private def swapEquiv : ℕ × ℕ × Bool ≃ ℕ × ℕ × Bool where
  toFun ω := (ω.2.1, ω.1, !ω.2.2)
  invFun ω := (ω.2.1, ω.1, !ω.2.2)
  left_inv := fun ⟨_, _, b⟩ ↦ by cases b <;> rfl
  right_inv := fun ⟨_, _, b⟩ ↦ by cases b <;> rfl

private theorem choose_mul_succ_eq_choose_succ_mul (m k : ℕ) :
    (Nat.choose (m + k + 1) m : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (Nat.choose (m + k + 1) (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
  have h := Nat.choose_succ_right_eq (m + k + 1) m
  rw [show m + k + 1 - m = k + 1 by omega] at h; exact_mod_cast h.symm

/-- Conditional cross moment `E[T₁ T₂ | Y = 1] = (2 - p₁ + p₂)(1 - p₂) / (p₁ + p₂) ^ 2`. -/
theorem integral_mul_innerRR_cond_eventOne {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, innerRRT₁ ω * innerRRT₂ ω ∂(cond (innerRRMeasure p₁ p₂) innerRREventOne) =
      (2 - p₁ + p₂) * (1 - p₂) / (p₁ + p₂) ^ 2 := by
  let _ := isProbabilityMeasure_cond_innerRRMeasure_eventOne hp₁ hp₂
  let _ := isProbabilityMeasure_cond_innerRRMeasure_eventZero hp₁ hp₂
  have hpt : ∀ ω : ℕ × ℕ × Bool,
      (cond (innerRRMeasure p₁ p₂) innerRREventOne).real {ω} * (innerRRT₁ ω * innerRRT₂ ω) =
        ((1 - p₂) / (1 - p₁)) *
          ((cond (innerRRMeasure p₁ p₂) innerRREventZero).real {flipBoolEquiv ω} *
            (innerRRT₁ (flipBoolEquiv ω)) ^ 2) := by
    rintro ⟨t₁, t₂, b⟩; cases b
    · simp [flipBoolEquiv, cond_real_apply]
    · simp only [flipBoolEquiv, Equiv.coe_fn_mk, Bool.not_true, cond_real_apply,
        innerRREventOne_inter_singleton_true, innerRREventZero_inter_singleton_false,
        innerRRMeasure_real_eventOne hp₁ hp₂, innerRRMeasure_real_eventZero hp₁ hp₂,
        rrTransProb_apply, innerRRMeasure_real_singleton hp₁ hp₂, innerRRWeightReal_true,
        innerRRWeightReal_false, innerRRT₁_apply, innerRRT₂_apply]
      rcases t₁ with _ | m; · simp
      rcases t₂ with _ | k; · simp
      simp only [Nat.succ_le_succ (Nat.zero_le m), Nat.succ_le_succ (Nat.zero_le k), ↓reduceIte,
        show m + 1 + (k + 1) - 1 = m + k + 1 by omega, Nat.add_sub_cancel]
      have hnum : (Nat.choose (m + k + 1) m : ℝ) * (1 - p₁) ^ m * (1 - p₂) ^ (k + 1) * p₁ /
          2 ^ (m + 1 + (k + 1)) * (((m + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) =
          (Nat.choose (m + k + 1) (m + 1) : ℝ) * (1 - p₁) ^ m * (1 - p₂) ^ (k + 1) * p₁ /
            2 ^ (m + 1 + (k + 1)) * ((m + 1 : ℕ) : ℝ) ^ 2 := by
        linear_combination ((1 - p₁) ^ m * (1 - p₂) ^ (k + 1) * p₁ /
          2 ^ (m + 1 + (k + 1)) * ((m + 1 : ℕ) : ℝ)) * choose_mul_succ_eq_choose_succ_mul m k
      rw [mul_assoc ((p₁ / (p₁ + p₂))⁻¹), hnum, pow_succ' (1 - p₁) m, pow_succ' (1 - p₂) k]
      field_simp [hp₁.1.ne', hp₂.1.ne', (sub_pos.mpr hp₁.2).ne', (add_pos hp₁.1 hp₂.1).ne']; ring
  rw [integral_discrete_eq_tsum, funext hpt, tsum_mul_left,
    flipBoolEquiv.tsum_eq (fun ω ↦
      (cond (innerRRMeasure p₁ p₂) innerRREventZero).real {ω} * (innerRRT₁ ω) ^ 2),
    ← integral_discrete_eq_tsum, integral_sq_innerRRT₁_cond_eventZero hp₁ hp₂]
  field_simp [(sub_pos.mpr hp₁.2).ne', (add_pos hp₁.1 hp₂.1).ne']

/-- Conditional cross moment `E[T₁ T₂ | Y = 0] = (2 + p₁ - p₂)(1 - p₁) / (p₁ + p₂) ^ 2`. -/
theorem integral_mul_innerRR_cond_eventZero {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, innerRRT₁ ω * innerRRT₂ ω ∂(cond (innerRRMeasure p₁ p₂) innerRREventZero) =
      (2 + p₁ - p₂) * (1 - p₁) / (p₁ + p₂) ^ 2 := by
  let _ := isProbabilityMeasure_cond_innerRRMeasure_eventZero hp₁ hp₂
  let _ := isProbabilityMeasure_cond_innerRRMeasure_eventOne hp₂ hp₁
  have hpt : ∀ ω : ℕ × ℕ × Bool,
      (cond (innerRRMeasure p₁ p₂) innerRREventZero).real {ω} * (innerRRT₁ ω * innerRRT₂ ω) =
        (cond (innerRRMeasure p₂ p₁) innerRREventOne).real {swapEquiv ω} *
          (innerRRT₁ (swapEquiv ω) * innerRRT₂ (swapEquiv ω)) := by
    rintro ⟨t₁, t₂, b⟩; cases b
    · simp only [swapEquiv, Equiv.coe_fn_mk, Bool.not_false, cond_real_apply,
        innerRREventZero_inter_singleton_false, innerRREventOne_inter_singleton_true,
        innerRRMeasure_real_eventZero hp₁ hp₂, innerRRMeasure_real_eventOne hp₂ hp₁,
        rrTransProb_apply, innerRRMeasure_real_singleton hp₁ hp₂,
        innerRRMeasure_real_singleton hp₂ hp₁, innerRRWeightReal_false_eq_true_swap,
        innerRRT₁_apply, innerRRT₂_apply, add_comm p₂ p₁]
      field_simp [hp₂.1.ne', (add_pos hp₁.1 hp₂.1).ne']; ring
    · simp [swapEquiv, cond_real_apply]
  rw [integral_discrete_eq_tsum, funext hpt,
    swapEquiv.tsum_eq (fun ω ↦
      (cond (innerRRMeasure p₂ p₁) innerRREventOne).real {ω} * (innerRRT₁ ω * innerRRT₂ ω)),
    ← integral_discrete_eq_tsum, integral_mul_innerRR_cond_eventOne hp₂ hp₁]; ring

/-- Conditional variance
`Var[T₁ - T₂ | Y = 1] = 2 * (p₁ * (1 - p₂) + p₂ * (1 - p₁)) / (p₁ + p₂) ^ 2`. -/
theorem variance_sub_innerRR_cond_eventOne {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    variance (fun ω ↦ innerRRT₁ ω - innerRRT₂ ω)
        (cond (innerRRMeasure p₁ p₂) innerRREventOne) =
      2 * (p₁ * (1 - p₂) + p₂ * (1 - p₁)) / (p₁ + p₂) ^ 2 := by
  let _ := isProbabilityMeasure_cond_innerRRMeasure_eventOne hp₁ hp₂
  rw [variance_sub_of_memLp_two (memLp_innerRRT₁_cond_eventOne hp₁ hp₂)
    (memLp_innerRRT₂_cond_eventOne hp₁ hp₂),
    integral_sq_innerRRT₁_cond_eventOne hp₁ hp₂, integral_sq_innerRRT₂_cond_eventOne hp₁ hp₂,
    integral_mul_innerRR_cond_eventOne hp₁ hp₂, integral_innerRRT₁_cond_eventOne hp₁ hp₂,
    integral_innerRRT₂_cond_eventOne hp₁ hp₂]
  field_simp [(add_pos hp₁.1 hp₂.1).ne']; ring

/-- Conditional variance
`Var[T₁ - T₂ | Y = 0] = 2 * (p₁ * (1 - p₂) + p₂ * (1 - p₁)) / (p₁ + p₂) ^ 2`. -/
theorem variance_sub_innerRR_cond_eventZero {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) :
    variance (fun ω ↦ innerRRT₁ ω - innerRRT₂ ω)
        (cond (innerRRMeasure p₁ p₂) innerRREventZero) =
      2 * (p₁ * (1 - p₂) + p₂ * (1 - p₁)) / (p₁ + p₂) ^ 2 := by
  let _ := isProbabilityMeasure_cond_innerRRMeasure_eventZero hp₁ hp₂
  rw [variance_sub_of_memLp_two (memLp_innerRRT₁_cond_eventZero hp₁ hp₂)
    (memLp_innerRRT₂_cond_eventZero hp₁ hp₂),
    integral_sq_innerRRT₁_cond_eventZero hp₁ hp₂, integral_sq_innerRRT₂_cond_eventZero hp₁ hp₂,
    integral_mul_innerRR_cond_eventZero hp₁ hp₂, integral_innerRRT₁_cond_eventZero hp₁ hp₂,
    integral_innerRRT₂_cond_eventZero hp₁ hp₂]
  field_simp [(add_pos hp₁.1 hp₂.1).ne']; ring

end Papers.arxiv_2604_04278

end
