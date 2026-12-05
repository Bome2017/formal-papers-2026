module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Violetta E. Piperigou and Malvina G. Vamvakari,
"A Class of Multiparameter Signless Stirling Numbers of the First Kind and their q-Analogues",
arXiv:2606.13163 (EPTCS 445, 2026, pp. 158-163, doi:10.4204/EPTCS.445.19),
https://arxiv.org/abs/2606.13163.
Original paper copyright (c) 2026 V. E. Piperigou & M.G. Vamvakari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements, definitions, and proofs translated and formalized in
Lean 4; no endorsement by or affiliation with the original authors is implied.
See Papers/arxiv-2606.13163/README.md.
-/

public import TauCeti.Probability.Distributions.PoissonBinomial.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Chain-Composite Independent Bernoulli Trials

This file formalizes the stage-index arithmetic and the underlying stochastic model of sequential
independent Bernoulli trials with chain-composite failures used in the probabilistic derivations of
multiparameter signless Stirling numbers of the first kind, their noncentral generalizations, and
their $q$-analogues (Piperigou and Vamvakari, `arXiv:2606.13163`).

In the experiment, stage `j : Fin k` performs `n - ∑ ν < j, x ν` independent Bernoulli trials
whose success probabilities are `p j 0, p j 1, ...`, where `x ν` is the observed number of
successes in stage `ν`. The resulting random count vector `(X 0, ..., X (k - 1))` has joint
probability mass function given by the product of Poisson-binomial point masses across stages,
or equivalently as a product of elementary symmetric-type sums over failure index sets.

## Main declarations

* `Combinatorics.prefixSum`, `Combinatorics.prefixSumIncl`, `Combinatorics.remainingTrials`,
  `Combinatorics.stageFailures`, `Combinatorics.totalFailures`: stage-index arithmetic for
  sequential counts `x : Fin k → ℕ` and initial trial budget `n`.
* `ProbabilityTheory.bernoulliBoolMeasure`: Bernoulli law on `Bool` with success probability `p`.
* `ProbabilityTheory.chainTrialMeasure`: product probability measure on `Fin k → Fin n → Bool`
  representing independent Bernoulli trials indexed by stage and trial number.
* `ProbabilityTheory.chainTrialEvent` and `ProbabilityTheory.iIndepFun_chainTrialMeasure`:
  trial success events and mutual independence across all `(j, i) : Fin k × Fin n`.
* `ProbabilityTheory.chainTrialMeasure_real_iInter_stage_events`: product factorization of
  joint stage success/failure events across all `k` stages.
* `ProbabilityTheory.chainRemainingTrials` and `ProbabilityTheory.chainSuccessCount`:
  recursive sequential remaining-trial counts and stage success counts.
* `ProbabilityTheory.chainTrialMeasure_real_chainSuccessCount_eq_prod_poissonBinomial` and
  `ProbabilityTheory.chainTrialMeasure_real_chainSuccessCount_eq_prod_sum_failures`:
  joint probability mass function of `chainSuccessCount` as a product of Poisson-binomial masses
  and as a product of failure-subset sums.
* `ProbabilityTheory.sum_chainTrialMeasure_real_chainSuccessCount`: normalization of the joint
  probability mass function over the simplex `∑ j, x j ≤ n`.
* `ProbabilityTheory.iIndepFun.hasLaw_chainSuccessCount` and
  `ProbabilityTheory.iIndepFun.measureReal_chainSuccessCount_eq`: transfer of the joint law and
  point probabilities to any abstract probability space carrying independent Bernoulli trials.

## Source correspondence

* Section 2.1, Section 2.2, and Section 2.3 (lines 134–138 and 270–278 of
  `GASCOM2026_7_PIPERVAMV.tex`): stage-index budgets `n - ∑_{ν=0}^{j-1} x_ν`, total failure
  exponent `n k - ∑_{j=1}^k (k - j + 1) x_j`, independence factorization of joint stage events,
  and the general chain-composite joint probability mass function.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval
open _root_.ProbabilityTheory

namespace Papers.arxiv_2606_13163

/-! ### Stage-index arithmetic -/

namespace Combinatorics

/-- The strict prefix sum `∑ ν < j, x ν` of stage counts prior to stage `j`. -/
def prefixSum {k : ℕ} (x : Fin k → ℕ) (j : Fin k) : ℕ :=
  ∑ ν ∈ Finset.Iio j, x ν

/-- The inclusive prefix sum `∑ ν ≤ j, x ν` of stage counts up to and including stage `j`. -/
def prefixSumIncl {k : ℕ} (x : Fin k → ℕ) (j : Fin k) : ℕ :=
  ∑ ν ∈ Finset.Iic j, x ν

/-- The number of trials `n - ∑ ν < j, x ν` remaining at the start of stage `j`. -/
def remainingTrials {k : ℕ} (n : ℕ) (x : Fin k → ℕ) (j : Fin k) : ℕ :=
  n - prefixSum x j

/-- The number of failures `n - ∑ ν ≤ j, x ν` remaining after stage `j`. -/
def stageFailures {k : ℕ} (n : ℕ) (x : Fin k → ℕ) (j : Fin k) : ℕ :=
  n - prefixSumIncl x j

/-- The total number of failures `∑ j, (n - ∑ ν ≤ j, x ν)` accumulated across all stages. -/
def totalFailures {k : ℕ} (n : ℕ) (x : Fin k → ℕ) : ℕ :=
  ∑ j : Fin k, stageFailures n x j

lemma prefixSum_def {k : ℕ} (x : Fin k → ℕ) (j : Fin k) :
    prefixSum x j = ∑ ν ∈ Finset.Iio j, x ν := rfl

lemma prefixSumIncl_def {k : ℕ} (x : Fin k → ℕ) (j : Fin k) :
    prefixSumIncl x j = ∑ ν ∈ Finset.Iic j, x ν := rfl

lemma remainingTrials_def {k : ℕ} (n : ℕ) (x : Fin k → ℕ) (j : Fin k) :
    remainingTrials n x j = n - prefixSum x j := rfl

lemma stageFailures_def {k : ℕ} (n : ℕ) (x : Fin k → ℕ) (j : Fin k) :
    stageFailures n x j = n - prefixSumIncl x j := rfl

lemma totalFailures_def {k : ℕ} (n : ℕ) (x : Fin k → ℕ) :
    totalFailures n x = ∑ j : Fin k, stageFailures n x j := rfl

@[simp, grind =]
theorem prefixSumIncl_eq_prefixSum_add {k : ℕ} (x : Fin k → ℕ) (j : Fin k) :
    prefixSumIncl x j = prefixSum x j + x j := by
  have hIic : Finset.Iic j = insert j (Finset.Iio j) := by
    ext ν
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
    exact le_iff_eq_or_lt
  rw [prefixSumIncl, prefixSum, hIic, Finset.sum_insert Finset.notMem_Iio_self, add_comm]

theorem prefixSum_le_sum {k : ℕ} (x : Fin k → ℕ) (j : Fin k) :
    prefixSum x j ≤ ∑ ν, x ν :=
  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

theorem prefixSumIncl_le_sum {k : ℕ} (x : Fin k → ℕ) (j : Fin k) :
    prefixSumIncl x j ≤ ∑ ν, x ν :=
  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

@[simp]
theorem remainingTrials_le {k : ℕ} (n : ℕ) (x : Fin k → ℕ) (j : Fin k) :
    remainingTrials n x j ≤ n :=
  Nat.sub_le n (prefixSum x j)

@[simp, grind =]
theorem remainingTrials_sub_eq_stageFailures {k : ℕ} (n : ℕ) (x : Fin k → ℕ) (j : Fin k) :
    remainingTrials n x j - x j = stageFailures n x j := by
  rw [remainingTrials, stageFailures, prefixSumIncl_eq_prefixSum_add, Nat.sub_sub]

theorem le_remainingTrials_of_sum_le {k : ℕ} {n : ℕ} {x : Fin k → ℕ}
    (hx : ∑ ν, x ν ≤ n) (j : Fin k) : x j ≤ remainingTrials n x j := by
  rw [remainingTrials]
  have h1 : prefixSum x j + x j ≤ n := by
    rw [← prefixSumIncl_eq_prefixSum_add]
    exact (prefixSumIncl_le_sum x j).trans hx
  omega

theorem sum_weighted_le_mul_of_sum_le {k : ℕ} {n : ℕ} {x : Fin k → ℕ}
    (hx : ∑ j, x j ≤ n) : ∑ j : Fin k, (k - j.1) * x j ≤ n * k := by
  calc
    ∑ j : Fin k, (k - j.1) * x j ≤ ∑ j : Fin k, k * x j :=
      Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right (x j) (Nat.sub_le k j.1)
    _ = k * ∑ j : Fin k, x j := (Finset.mul_sum _ _ _).symm
    _ ≤ k * n := Nat.mul_le_mul_left k hx
    _ = n * k := Nat.mul_comm k n

private lemma sum_prefixSumIncl_eq {k : ℕ} (x : Fin k → ℕ) :
    ∑ j : Fin k, prefixSumIncl x j = ∑ ν : Fin k, (k - ν.1) * x ν := by
  simp only [prefixSumIncl]
  calc
    ∑ j : Fin k, ∑ ν ∈ Finset.Iic j, x ν
      = ∑ j : Fin k, ∑ ν : Fin k, if ν ≤ j then x ν else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext ν
          simp
    _ = ∑ ν : Fin k, ∑ j : Fin k, if ν ≤ j then x ν else 0 := Finset.sum_comm
    _ = ∑ ν : Fin k, (Finset.Ici ν).card * x ν := by
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
          congr 2
          ext j
          simp
    _ = ∑ ν : Fin k, (k - ν.1) * x ν := by
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [Fin.card_Ici]

/-- The total number of failures across all `k` stages equals `n * k - ∑ j, (k - j) * x j`
whenever `∑ j, x j ≤ n`. -/
theorem totalFailures_eq_mul_sub_sum {k : ℕ} {n : ℕ} {x : Fin k → ℕ}
    (hx : ∑ j, x j ≤ n) :
    totalFailures n x = n * k - ∑ j : Fin k, (k - j.1) * x j := by
  have hle : ∀ j : Fin k, prefixSumIncl x j ≤ n := fun j ↦ (prefixSumIncl_le_sum x j).trans hx
  have hadd : totalFailures n x + ∑ j : Fin k, prefixSumIncl x j = n * k := by
    rw [totalFailures, ← Finset.sum_add_distrib]
    calc
      ∑ j : Fin k, (stageFailures n x j + prefixSumIncl x j)
        = ∑ _j : Fin k, n := Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hle j)
      _ = k * n := by simp
      _ = n * k := Nat.mul_comm k n
  rw [sum_prefixSumIncl_eq] at hadd
  omega

@[simp, grind =]
theorem prefixSum_fin_one (x : Fin 1 → ℕ) (j : Fin 1) : prefixSum x j = 0 := by
  rw [prefixSum, Fin.eq_zero j]
  simp

@[grind =]
theorem prefixSumIncl_fin_one (x : Fin 1 → ℕ) (j : Fin 1) : prefixSumIncl x j = x 0 := by
  rw [prefixSumIncl_eq_prefixSum_add, prefixSum_fin_one, zero_add, Fin.eq_zero j]

@[simp, grind =]
theorem remainingTrials_fin_one (n : ℕ) (x : Fin 1 → ℕ) (j : Fin 1) :
    remainingTrials n x j = n := by
  rw [remainingTrials, prefixSum_fin_one, Nat.sub_zero]

@[simp, grind =]
theorem stageFailures_fin_one (n : ℕ) (x : Fin 1 → ℕ) (j : Fin 1) :
    stageFailures n x j = n - x 0 := by
  rw [stageFailures, prefixSumIncl_fin_one]

@[simp, grind =]
theorem totalFailures_fin_one (n : ℕ) (x : Fin 1 → ℕ) :
    totalFailures n x = n - x 0 := by
  simp [totalFailures]

end Combinatorics

/-! ### Chain-composite independent Bernoulli trials -/

namespace ProbabilityTheory

open MeasureTheory TauCeti.Probability

noncomputable section

/-- The Bernoulli probability measure on `Bool` assigning probability `p` to `true` and
`1 - p` to `false`. -/
def bernoulliBoolMeasure (p : unitInterval) : Measure Bool :=
  bernoulliMeasure true false p

lemma bernoulliBoolMeasure_def (p : unitInterval) :
    bernoulliBoolMeasure p = bernoulliMeasure true false p := rfl

/-- `bernoulliBoolMeasure p` is a probability measure. -/
instance isProbabilityMeasure_bernoulliBoolMeasure (p : unitInterval) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := by
  rw [bernoulliBoolMeasure_def]
  infer_instance

@[simp]
theorem bernoulliBoolMeasure_real_singleton_true (p : unitInterval) :
    (bernoulliBoolMeasure p).real {true} = (p : ℝ) := by
  rw [bernoulliBoolMeasure_def, measureReal_def,
    bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by decide)]
  simp

@[simp]
theorem bernoulliBoolMeasure_real_singleton_false (p : unitInterval) :
    (bernoulliBoolMeasure p).real {false} = 1 - (p : ℝ) := by
  rw [bernoulliBoolMeasure_def, measureReal_def,
    bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by decide) rfl]
  simp [unitInterval.coe_symm_eq]

/-- Product probability measure on `Fin k → Fin n → Bool` representing `k` stages of at most `n`
independent Bernoulli trials, where trial `i` in stage `j` has success probability `p j i`. -/
def chainTrialMeasure {k n : ℕ} (p : Fin k → ℕ → unitInterval) :
    Measure (Fin k → Fin n → Bool) :=
  Measure.pi fun j ↦ Measure.pi fun i : Fin n ↦ bernoulliBoolMeasure (p j i.1)

lemma chainTrialMeasure_def {k n : ℕ} (p : Fin k → ℕ → unitInterval) :
    chainTrialMeasure (n := n) p =
      Measure.pi fun j ↦ Measure.pi fun i : Fin n ↦ bernoulliBoolMeasure (p j i.1) := rfl

/-- `chainTrialMeasure p` is a probability measure. -/
instance isProbabilityMeasure_chainTrialMeasure {k n : ℕ} (p : Fin k → ℕ → unitInterval) :
    IsProbabilityMeasure (chainTrialMeasure (n := n) p) := by
  rw [chainTrialMeasure_def]
  infer_instance

/-- The event that trial `i` of stage `j` succeeds. -/
def chainTrialEvent {k n : ℕ} (j : Fin k) (i : Fin n) : Set (Fin k → Fin n → Bool) :=
  {ω | ω j i = true}

lemma chainTrialEvent_def {k n : ℕ} (j : Fin k) (i : Fin n) :
    chainTrialEvent j i = {ω | ω j i = true} := rfl

@[measurability]
theorem measurableSet_chainTrialEvent {k n : ℕ} (j : Fin k) (i : Fin n) :
    MeasurableSet (chainTrialEvent j i) :=
  MeasurableSet.of_discrete

private lemma stageMeasure_eval {k n : ℕ} (p : Fin k → ℕ → unitInterval) (j : Fin k) (i : Fin n) :
    MeasurePreserving (fun ω : Fin k → Fin n → Bool ↦ ω j i)
      (chainTrialMeasure (n := n) p) (bernoulliBoolMeasure (p j i.1)) := by
  have h1 : MeasurePreserving (Function.eval j) (chainTrialMeasure (n := n) p)
      (Measure.pi fun i : Fin n ↦ bernoulliBoolMeasure (p j i.1)) :=
    measurePreserving_eval (fun j ↦ Measure.pi fun i : Fin n ↦ bernoulliBoolMeasure (p j i.1)) j
  have h2 : MeasurePreserving (Function.eval i)
      (Measure.pi fun i : Fin n ↦ bernoulliBoolMeasure (p j i.1))
      (bernoulliBoolMeasure (p j i.1)) :=
    measurePreserving_eval (fun i : Fin n ↦ bernoulliBoolMeasure (p j i.1)) i
  exact h2.comp h1

@[simp]
theorem chainTrialMeasure_real_chainTrialEvent {k n : ℕ} (p : Fin k → ℕ → unitInterval)
    (j : Fin k) (i : Fin n) :
    (chainTrialMeasure (n := n) p).real (chainTrialEvent j i) = (p j i.1 : ℝ) := by
  have hmp := stageMeasure_eval (n := n) p j i
  have hpre : chainTrialEvent j i = (fun ω : Fin k → Fin n → Bool ↦ ω j i) ⁻¹' {true} := rfl
  rw [hpre, measureReal_def, hmp.measure_preimage (MeasurableSet.of_discrete).nullMeasurableSet,
    ← measureReal_def, bernoulliBoolMeasure_real_singleton_true]

@[simp]
theorem chainTrialMeasure_real_chainTrialEvent_compl {k n : ℕ} (p : Fin k → ℕ → unitInterval)
    (j : Fin k) (i : Fin n) :
    (chainTrialMeasure (n := n) p).real (chainTrialEvent j i)ᶜ = 1 - (p j i.1 : ℝ) := by
  have hmp := stageMeasure_eval (n := n) p j i
  have hpre : (chainTrialEvent j i)ᶜ = (fun ω : Fin k → Fin n → Bool ↦ ω j i) ⁻¹' {false} := by
    ext ω
    simp [chainTrialEvent]
  rw [hpre, measureReal_def, hmp.measure_preimage (MeasurableSet.of_discrete).nullMeasurableSet,
    ← measureReal_def, bernoulliBoolMeasure_real_singleton_false]

private lemma pi_uncurry_measurePreserving {k n : ℕ} (p : Fin k → ℕ → unitInterval) :
    MeasurePreserving (Function.uncurry : (Fin k → Fin n → Bool) → Fin k × Fin n → Bool)
      (chainTrialMeasure (n := n) p)
      (Measure.pi fun ji : Fin k × Fin n ↦ bernoulliBoolMeasure (p ji.1 ji.2.1)) := by
  refine ⟨Measurable.of_discrete, ?_⟩
  refine (Measure.pi_eq (μ := fun ji : Fin k × Fin n ↦ bernoulliBoolMeasure (p ji.1 ji.2.1))
    (μ' := (chainTrialMeasure (n := n) p).map Function.uncurry) fun s hs ↦ ?_).symm
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.univ_pi hs)]
  have hpre : Function.uncurry ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j : Fin k ↦ Set.univ.pi (fun i : Fin n ↦ s (j, i))) := by
    ext ω
    simp [Set.mem_pi]
  rw [hpre, chainTrialMeasure_def, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-- All trial outcomes across stages `j : Fin k` and trial indices `i : Fin n` are mutually
independent under `chainTrialMeasure p`. -/
theorem iIndepFun_chainTrialMeasure {k n : ℕ} (p : Fin k → ℕ → unitInterval) :
    iIndepFun (fun (ji : Fin k × Fin n) (ω : Fin k → Fin n → Bool) ↦ ω ji.1 ji.2)
      (chainTrialMeasure (n := n) p) := by
  have hpi : iIndepFun (fun (ji : Fin k × Fin n) (f : Fin k × Fin n → Bool) ↦ f ji)
      (Measure.pi fun ji : Fin k × Fin n ↦ bernoulliBoolMeasure (p ji.1 ji.2.1)) :=
    iIndepFun_pi (X := fun _ ↦ (id : Bool → Bool)) fun _ ↦ aemeasurable_id
  have hmp := pi_uncurry_measurePreserving (n := n) p
  have hcomp : iIndepFun (fun (ji : Fin k × Fin n) ↦
      (fun f : Fin k × Fin n → Bool ↦ f ji) ∘ Function.uncurry)
      (chainTrialMeasure (n := n) p) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi ⊢
    intro S sets hsets
    have hsets' : ∀ i ∈ S, MeasurableSet (sets i) := hsets
    have hpre_inter :
        (⋂ i ∈ S, ((fun f : Fin k × Fin n → Bool ↦ f i) ∘ Function.uncurry) ⁻¹' sets i) =
          Function.uncurry ⁻¹' (⋂ i ∈ S, (fun f : Fin k × Fin n → Bool ↦ f i) ⁻¹' sets i) := by
      ext ω
      simp
    rw [hpre_inter, hmp.measure_preimage (MeasurableSet.of_discrete).nullMeasurableSet,
      hpi S hsets']
    refine Finset.prod_congr rfl fun ji _ ↦ ?_
    have hpre_i :
        (((fun f : Fin k × Fin n → Bool ↦ f ji) ∘ Function.uncurry) ⁻¹' sets ji) =
          Function.uncurry ⁻¹' ((fun f : Fin k × Fin n → Bool ↦ f ji) ⁻¹' sets ji) := rfl
    rw [hpre_i, hmp.measure_preimage (MeasurableSet.of_discrete).nullMeasurableSet]
  exact hcomp

/-- Independence factorization for a joint choice of success sets `S j` across stages `j : Fin k`,
each restricted to the active trial window `0, ..., remainingTrials n x j - 1`. -/
theorem chainTrialMeasure_real_iInter_stage_events {k n : ℕ}
    (p : Fin k → ℕ → unitInterval) (x : Fin k → ℕ)
    (S : ∀ j : Fin k, Finset (Fin (Combinatorics.remainingTrials n x j))) :
    (chainTrialMeasure (n := n) p).real
      (⋂ j : Fin k,
        (⋂ i ∈ S j,
          chainTrialEvent j ⟨i.1, lt_of_lt_of_le i.2 (Combinatorics.remainingTrials_le n x j)⟩) ∩
        (⋂ i ∈ (S j)ᶜ,
          (chainTrialEvent j
            ⟨i.1, lt_of_lt_of_le i.2 (Combinatorics.remainingTrials_le n x j)⟩)ᶜ)) =
      ∏ j : Fin k,
        (∏ i ∈ S j, (p j i.1 : ℝ)) * (∏ i ∈ (S j)ᶜ, (1 - (p j i.1 : ℝ))) := by
  let E : Fin k → Set (Fin n → Bool) := fun j ↦
    Set.univ.pi fun i : Fin n ↦
      if h : i.1 < Combinatorics.remainingTrials n x j then
        if (⟨i.1, h⟩ : Fin (Combinatorics.remainingTrials n x j)) ∈ S j then {true} else {false}
      else Set.univ
  have hset :
      (⋂ j : Fin k,
        (⋂ i ∈ S j,
          chainTrialEvent j ⟨i.1, lt_of_lt_of_le i.2 (Combinatorics.remainingTrials_le n x j)⟩) ∩
        (⋂ i ∈ (S j)ᶜ,
          (chainTrialEvent j
            ⟨i.1, lt_of_lt_of_le i.2 (Combinatorics.remainingTrials_le n x j)⟩)ᶜ)) =
        Set.univ.pi E := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      chainTrialEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, E]
    constructor
    · intro h j i
      split_ifs with hlt hmem
      · simpa using (h j).1 ⟨i.1, hlt⟩ hmem
      · have hc : (⟨i.1, hlt⟩ : Fin (Combinatorics.remainingTrials n x j)) ∈ (S j)ᶜ := by
          simpa using hmem
        have hnt : ¬ ω j i = true := (h j).2 ⟨i.1, hlt⟩ hc
        cases hb : ω j i <;> simp_all
      · trivial
    · intro h j
      constructor
      · intro i hi
        have := h j ⟨i.1, lt_of_lt_of_le i.2 (Combinatorics.remainingTrials_le n x j)⟩
        simp only [i.2, ↓reduceDIte, Fin.eta, hi, ↓reduceIte, Set.mem_singleton_iff] at this
        exact this
      · intro i hi
        have hnot : i ∉ S j := by simpa using hi
        have := h j ⟨i.1, lt_of_lt_of_le i.2 (Combinatorics.remainingTrials_le n x j)⟩
        simp only [i.2, ↓reduceDIte, Fin.eta, hnot, ↓reduceIte, Set.mem_singleton_iff] at this
        simp [this]
  rw [hset, measureReal_def, chainTrialMeasure_def, Measure.pi_pi]
  simp only [E, Measure.pi_pi]
  rw [ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [ENNReal.toReal_prod]
  have hsplit :
      (∏ i : Fin n,
          (bernoulliBoolMeasure (p j i.1)
            (if h : i.1 < Combinatorics.remainingTrials n x j then
              if (⟨i.1, h⟩ : Fin (Combinatorics.remainingTrials n x j)) ∈ S j
              then {true} else {false}
            else Set.univ)).toReal) =
        ∏ i : Fin (Combinatorics.remainingTrials n x j),
          (bernoulliBoolMeasure (p j i.1)
            (if i ∈ S j then {true} else {false})).toReal := by
    have hr : Combinatorics.remainingTrials n x j ≤ n := Combinatorics.remainingTrials_le n x j
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin n ↦ i.1 < Combinatorics.remainingTrials n x j)]
    have htail :
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < Combinatorics.remainingTrials n x j),
            (bernoulliBoolMeasure (p j i.1)
              (if h : i.1 < Combinatorics.remainingTrials n x j then
                if (⟨i.1, h⟩ : Fin (Combinatorics.remainingTrials n x j)) ∈ S j
                then {true} else {false}
              else Set.univ)).toReal) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hnot : ¬ i.1 < Combinatorics.remainingTrials n x j := (Finset.mem_filter.mp hi).2
      rw [dite_eq_right hnot, measure_univ, ENNReal.toReal_one]
    rw [htail, mul_one]
    refine Finset.prod_bij
      (fun i (hi : i ∈ Finset.univ.filter
          fun i : Fin n ↦ i.1 < Combinatorics.remainingTrials n x j) ↦
        (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (Combinatorics.remainingTrials n x j)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ ↦ ⟨⟨b.1, lt_of_lt_of_le b.2 hr⟩, by simp [b.2], Fin.ext rfl⟩)
      (fun a ha ↦ ?_)
    have hlt : a.1 < Combinatorics.remainingTrials n x j := (Finset.mem_filter.mp ha).2
    rw [dite_eq_left hlt]
  rw [hsplit, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ S j)]
  congr 1
  · have hf : Finset.univ.filter (fun i ↦ i ∈ S j) = S j := by
      ext i
      simp
    rw [hf]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [hi, ↓reduceIte, ← measureReal_def, bernoulliBoolMeasure_real_singleton_true]
  · have hf : Finset.univ.filter (fun i ↦ i ∉ S j) = (S j)ᶜ := by
      ext i
      simp
    rw [hf]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hnot : i ∉ S j := by simpa using hi
    simp only [hnot, ↓reduceIte, ← measureReal_def, bernoulliBoolMeasure_real_singleton_false]

/-! ### Recursive sequential counts -/

/-- Auxiliary recursion computing the remaining trial budget before stage `m` on outcome matrix
`ω : Fin k → Fin n → Bool`. -/
def chainStageRem {k n : ℕ} (ω : Fin k → Fin n → Bool) : ℕ → ℕ
  | 0 => n
  | m + 1 =>
    if h : m < k then
      let rem := chainStageRem ω m
      rem - (Finset.univ.filter fun i : Fin n ↦ i.1 < rem ∧ ω ⟨m, h⟩ i = true).card
    else
      chainStageRem ω m

/-- The number of trials remaining at the start of stage `j`, defined sequentially from previous
stage outcomes. -/
def chainRemainingTrials {k : ℕ} (n : ℕ) (ω : Fin k → Fin n → Bool) (j : Fin k) : ℕ :=
  chainStageRem ω j.1

/-- The number of successes observed at stage `j` among the active trials `i < chainRemainingTrials`
in the sequential chain-composite Bernoulli experiment. -/
def chainSuccessCount {k : ℕ} (n : ℕ) (ω : Fin k → Fin n → Bool) (j : Fin k) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ i.1 < chainRemainingTrials n ω j ∧ ω j i = true).card

private lemma chainStageRem_succ {k n : ℕ} (ω : Fin k → Fin n → Bool) (m : ℕ) (hm : m < k) :
    chainStageRem ω (m + 1) =
      chainStageRem ω m - chainSuccessCount n ω ⟨m, hm⟩ := by
  change (if h : m < k then
      let rem := chainStageRem ω m
      rem - (Finset.univ.filter fun i : Fin n ↦ i.1 < rem ∧ ω ⟨m, h⟩ i = true).card
    else chainStageRem ω m) = _
  rw [dite_eq_left hm]
  rfl

private lemma chainSuccessCount_le_rem {k n : ℕ} (ω : Fin k → Fin n → Bool) (j : Fin k) :
    chainSuccessCount n ω j ≤ chainRemainingTrials n ω j := by
  have h1 : (Finset.univ.filter fun i : Fin n ↦
      i.1 < chainRemainingTrials n ω j ∧ ω j i = true).card ≤
      (Finset.univ.filter fun i : Fin n ↦ i.1 < chainRemainingTrials n ω j).card :=
    Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.1
  have h2 : (Finset.univ.filter fun i : Fin n ↦ i.1 < chainRemainingTrials n ω j).card ≤
      chainRemainingTrials n ω j := by
    calc
      (Finset.univ.filter fun i : Fin n ↦ i.1 < chainRemainingTrials n ω j).card
        = ((Finset.univ.filter fun i : Fin n ↦ i.1 < chainRemainingTrials n ω j).image
            Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range (chainRemainingTrials n ω j)).card := by
          refine Finset.card_le_card fun a ha ↦ ?_
          rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      _ = chainRemainingTrials n ω j := Finset.card_range _
  exact h1.trans h2

private lemma chainStageRem_eq_sub_sum {k n : ℕ} (ω : Fin k → Fin n → Bool) :
    ∀ m ≤ k, chainStageRem ω m =
      n - ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), chainSuccessCount n ω j
  | 0, _ => by simp [chainStageRem]
  | m + 1, hm => by
    have hm_lt : m < k := Nat.lt_of_succ_le hm
    have ih := chainStageRem_eq_sub_sum ω m (Nat.le_of_succ_le hm)
    rw [chainStageRem_succ ω m hm_lt, ih, Nat.sub_sub]
    congr 1
    have hfilt :
        Finset.univ.filter (fun j : Fin k ↦ j.1 < m + 1) =
          insert ⟨m, hm_lt⟩ (Finset.univ.filter (fun j : Fin k ↦ j.1 < m)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨m, hm_lt⟩ : Fin k) ∉ Finset.univ.filter (fun j : Fin k ↦ j.1 < m) := by
      simp
    rw [hfilt, Finset.sum_insert hnot, add_comm]

/-- The recursively tracked remaining trial count at stage `j` equals
`Combinatorics.remainingTrials n (chainSuccessCount n ω) j`. -/
theorem chainRemainingTrials_eq {k n : ℕ} (ω : Fin k → Fin n → Bool) (j : Fin k) :
    chainRemainingTrials n ω j = Combinatorics.remainingTrials n (chainSuccessCount n ω) j := by
  rw [chainRemainingTrials, chainStageRem_eq_sub_sum ω j.1 (Nat.le_of_lt j.2),
    Combinatorics.remainingTrials, Combinatorics.prefixSum]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ν
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]

/-- `chainSuccessCount n ω j` counts the successes among trials `i < chainRemainingTrials n ω j`. -/
theorem chainSuccessCount_eq_card {k n : ℕ} (ω : Fin k → Fin n → Bool) (j : Fin k) :
    chainSuccessCount n ω j =
      (Finset.univ.filter fun i : Fin n ↦ i.1 < chainRemainingTrials n ω j ∧ ω j i = true).card :=
  rfl

/-- The sum of stage success counts never exceeds the initial trial budget `n`. -/
theorem sum_chainSuccessCount_le {k n : ℕ} (ω : Fin k → Fin n → Bool) :
    ∑ j : Fin k, chainSuccessCount n ω j ≤ n := by
  have hle : ∀ m ≤ k,
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), chainSuccessCount n ω j ≤ n := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < k := Nat.lt_of_succ_le hm
      have hfilt :
          Finset.univ.filter (fun j : Fin k ↦ j.1 < m + 1) =
            insert ⟨m, hm_lt⟩ (Finset.univ.filter (fun j : Fin k ↦ j.1 < m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨m, hm_lt⟩ : Fin k) ∉ Finset.univ.filter (fun j : Fin k ↦ j.1 < m) := by
        simp
      rw [hfilt, Finset.sum_insert hnot]
      have hrem : chainStageRem ω m =
          n - ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), chainSuccessCount n ω j :=
        chainStageRem_eq_sub_sum ω m (Nat.le_of_succ_le hm)
      have hstep : chainSuccessCount n ω ⟨m, hm_lt⟩ ≤ chainStageRem ω m := by
        simpa [chainRemainingTrials] using chainSuccessCount_le_rem ω ⟨m, hm_lt⟩
      have hprev := ih (Nat.le_of_succ_le hm)
      omega
  have hall : Finset.univ.filter (fun j : Fin k ↦ j.1 < k) = Finset.univ := by
    ext j
    simp
  simpa [hall] using hle k le_rfl

/-- `chainSuccessCount n` is measurable (in fact, its domain is finite discrete). -/
@[fun_prop]
theorem measurable_chainSuccessCount {k n : ℕ} :
    Measurable (chainSuccessCount (k := k) n) :=
  Measurable.of_discrete

/-- For any valid count vector `x` with `∑ j, x j ≤ n`, the event `{ω | chainSuccessCount n ω = x}`
factors as a Cartesian product of stage-level count events over `j : Fin k`. -/
theorem setOf_chainSuccessCount_eq_pi {k n : ℕ} {x : Fin k → ℕ} (_hx : ∑ j, x j ≤ n) :
    {ω : Fin k → Fin n → Bool | chainSuccessCount n ω = x} =
      Set.univ.pi fun j : Fin k ↦
        {w : Fin n → Bool |
          (Finset.univ.filter fun i : Fin n ↦
            i.1 < Combinatorics.remainingTrials n x j ∧ w i = true).card = x j} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · intro h j
    rw [← h, chainSuccessCount_eq_card, chainRemainingTrials_eq]
  · intro h
    funext j
    suffices ∀ m ≤ k, ∀ i : Fin k, i.1 < m → chainSuccessCount n ω i = x i from
      this k le_rfl j j.2
    intro m hm
    induction m with
    | zero =>
      intro i hi
      omega
    | succ m ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact ih (Nat.le_of_succ_le hm) i hlt
      · have hpref :
            Combinatorics.prefixSum (chainSuccessCount n ω) i = Combinatorics.prefixSum x i := by
          simp only [Combinatorics.prefixSum]
          refine Finset.sum_congr rfl fun ν hν ↦ ?_
          have hνlt : ν.1 < m := by
            have hlt' : ν < i := Finset.mem_Iio.mp hν
            have : ν.1 < i.1 := hlt'
            omega
          exact ih (Nat.le_of_succ_le hm) ν hνlt
        have hrem : chainRemainingTrials n ω i = Combinatorics.remainingTrials n x i := by
          rw [chainRemainingTrials_eq, Combinatorics.remainingTrials, Combinatorics.remainingTrials,
            hpref]
        rw [chainSuccessCount_eq_card, hrem]
        exact h i

/-! ### Joint probability mass function -/

/-- The restricted stage-`j` success probability vector on `Fin (remainingTrials n x j)`. -/
def stageProb {k : ℕ} (p : Fin k → ℕ → unitInterval) (n : ℕ) (x : Fin k → ℕ) (j : Fin k) :
    Fin (Combinatorics.remainingTrials n x j) → unitInterval :=
  fun i ↦ p j i.1

lemma stageProb_def {k : ℕ} (p : Fin k → ℕ → unitInterval) (n : ℕ) (x : Fin k → ℕ) (j : Fin k)
    (i : Fin (Combinatorics.remainingTrials n x j)) :
    stageProb p n x j i = p j i.1 := rfl

private lemma stage_count_measure_eq_poissonBinomial {n r : ℕ} (hr : r ≤ n)
    (q : ℕ → unitInterval) (c : ℕ) :
    (Measure.pi fun i : Fin n ↦ bernoulliBoolMeasure (q i.1)).real
      {w : Fin n → Bool | (Finset.univ.filter fun i : Fin n ↦ i.1 < r ∧ w i = true).card = c} =
      (poissonBinomialMeasure (fun i : Fin r ↦ q i.1)).real {c} := by
  let μ : Measure (Fin n → Bool) := Measure.pi fun i : Fin n ↦ bernoulliBoolMeasure (q i.1)
  let X : Fin r → (Fin n → Bool) → ℕ := fun i w ↦
    if w ⟨i.1, lt_of_lt_of_le i.2 hr⟩ = true then 1 else 0
  have hindep : iIndepFun X μ := by
    have hpi : iIndepFun (fun (i : Fin n) (w : Fin n → Bool) ↦ w i) μ :=
      iIndepFun_pi (X := fun _ ↦ (id : Bool → Bool)) fun _ ↦ aemeasurable_id
    have hcomp : iIndepFun (fun (i : Fin n) ↦
        (fun b : Bool ↦ if b = true then (1 : ℕ) else 0) ∘ (fun w : Fin n → Bool ↦ w i)) μ :=
      hpi.comp (fun _ b ↦ if b = true then 1 else 0) (fun _ ↦ Measurable.of_discrete)
    have hinj : Function.Injective (fun i : Fin r ↦ (⟨i.1, lt_of_lt_of_le i.2 hr⟩ : Fin n)) :=
      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)
    exact hcomp.precomp hinj
  have hlaw : ∀ i : Fin r, HasLaw (X i) Ber((1 : ℕ), 0, q i.1) μ := by
    intro i
    let idx : Fin n := ⟨i.1, lt_of_lt_of_le i.2 hr⟩
    have hmp : MeasurePreserving (Function.eval idx) μ (bernoulliBoolMeasure (q i.1)) :=
      measurePreserving_eval (fun j : Fin n ↦ bernoulliBoolMeasure (q j.1)) idx
    refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
    have hfun : X i = (fun b : Bool ↦ if b = true then (1 : ℕ) else 0) ∘ Function.eval idx := rfl
    rw [hfun, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmp.map_eq,
      bernoulliBoolMeasure_def]
    have hmap : Measure.map (fun b : Bool ↦ if b = true then (1 : ℕ) else 0)
        (bernoulliMeasure true false (q i.1)) = bernoulliMeasure (1 : ℕ) 0 (q i.1) := by
      simp [map_bernoulliMeasure]
    exact hmap
  have hsum_law := hindep.hasLaw_sum_poissonBinomialMeasure hlaw
  have hsum_eq : ∀ w : Fin n → Bool,
      (∑ i : Fin r, X i w) =
        (Finset.univ.filter fun i : Fin n ↦ i.1 < r ∧ w i = true).card := by
    intro w
    simp only [X, Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun (i : Fin r) _ ↦ (⟨i.1, lt_of_lt_of_le i.2 hr⟩ : Fin n))
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨i.2, hi⟩)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact ⟨⟨b.1, hb.1⟩, by simp [hb.2], Fin.ext rfl⟩)
  have hset :
      {w : Fin n → Bool | (Finset.univ.filter fun i : Fin n ↦ i.1 < r ∧ w i = true).card = c} =
        (fun w ↦ ∑ i : Fin r, X i w) ⁻¹' {c} := by
    ext w
    simp [hsum_eq w]
  rw [hset, measureReal_def, ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton c),
    hsum_law.map_eq, ← measureReal_def]

/-- Joint probability mass function of `chainSuccessCount n` as a product of Poisson-binomial
point masses across all `k` stages, for any count vector `x` with `∑ j, x j ≤ n`. -/
theorem chainTrialMeasure_real_chainSuccessCount_eq_prod_poissonBinomial {k n : ℕ}
    (p : Fin k → ℕ → unitInterval) {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) :
    (chainTrialMeasure (n := n) p).real {ω | chainSuccessCount n ω = x} =
      ∏ j : Fin k, (poissonBinomialMeasure (stageProb p n x j)).real {x j} := by
  rw [setOf_chainSuccessCount_eq_pi hx, measureReal_def, chainTrialMeasure_def, Measure.pi_pi,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← measureReal_def]
  exact stage_count_measure_eq_poissonBinomial (Combinatorics.remainingTrials_le n x j) (p j) (x j)

private lemma poissonBinomial_real_singleton_eq_sum_failures {r c : ℕ} (hc : c ≤ r)
    (q : ℕ → unitInterval) :
    (poissonBinomialMeasure (fun i : Fin r ↦ q i.1)).real {c} =
      ∑ T ∈ (Finset.range r).powersetCard (r - c),
        (∏ i ∈ Finset.range r \ T, (q i : ℝ)) * (∏ i ∈ T, (1 - (q i : ℝ))) := by
  classical
  rw [poissonBinomialMeasure_real_singleton]
  refine Finset.sum_bij (fun (s : Finset (Fin r)) _ ↦ sᶜ.image Fin.val)
    (fun s hs ↦ ?_)
    (fun s₁ _ s₂ _ h ↦ ?_)
    (fun T hT ↦ ?_)
    (fun s _ ↦ ?_)
  · rw [Finset.mem_powersetCard] at hs ⊢
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact Finset.mem_range.mpr i.2
    · rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_compl, Fintype.card_fin,
        hs.2]
  · have hcompl : s₁ᶜ = s₂ᶜ := by
      ext i
      have : i.1 ∈ s₁ᶜ.image Fin.val ↔ i.1 ∈ s₂ᶜ.image Fin.val := by rw [h]
      simpa [Fin.val_injective.eq_iff] using this
    simpa using congrArg Compl.compl hcompl
  · rw [Finset.mem_powersetCard] at hT
    let s : Finset (Fin r) := Finset.univ.filter fun i ↦ i.1 ∉ T
    refine ⟨s, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ s, ?_⟩
      have hscompl : sᶜ.image Fin.val = T := by
        ext a
        simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
          true_and, not_not, s]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact hi
        · intro ha
          exact ⟨⟨a, Finset.mem_range.mp (hT.1 ha)⟩, ha, rfl⟩
      have hcard_compl : sᶜ.card = r - c := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hscompl, hT.2]
      have htot : s.card + sᶜ.card = r := by
        simp [Fintype.card_fin]
      omega
    · ext a
      simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
        true_and, not_not, s]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro ha
        exact ⟨⟨a, Finset.mem_range.mp (hT.1 ha)⟩, ha, rfl⟩
  · simp only [poissonBinomialWeight_def, NNReal.coe_mul, NNReal.coe_prod,
      unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    congr 1
    · have himg : Finset.range r \ sᶜ.image Fin.val = s.image Fin.val := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_image, Finset.mem_compl]
        constructor
        · rintro ⟨hlt, hnot⟩
          refine ⟨⟨a, hlt⟩, ?_, rfl⟩
          by_contra hns
          exact hnot ⟨⟨a, hlt⟩, hns, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          refine ⟨i.2, ?_⟩
          rintro ⟨j, hj, hji⟩
          have : j = i := Fin.ext hji
          subst this
          exact hj hi
      rw [himg, Finset.prod_image (fun a _ b _ h ↦ Fin.ext h)]
    · rw [Finset.prod_image (fun a _ b _ h ↦ Fin.ext h)]

/-- Joint probability mass function of `chainSuccessCount n` written as a product over stages
of sums over failure-index subsets of size `stageFailures n x j`. -/
theorem chainTrialMeasure_real_chainSuccessCount_eq_prod_sum_failures {k n : ℕ}
    (p : Fin k → ℕ → unitInterval) {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) :
    (chainTrialMeasure (n := n) p).real {ω | chainSuccessCount n ω = x} =
      ∏ j : Fin k,
        ∑ T ∈ (Finset.range (Combinatorics.remainingTrials n x j)).powersetCard
            (Combinatorics.stageFailures n x j),
          (∏ i ∈ Finset.range (Combinatorics.remainingTrials n x j) \ T, (p j i : ℝ)) *
            (∏ i ∈ T, (1 - (p j i : ℝ))) := by
  rw [chainTrialMeasure_real_chainSuccessCount_eq_prod_poissonBinomial p hx]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Combinatorics.remainingTrials_sub_eq_stageFailures n x j]
  exact poissonBinomial_real_singleton_eq_sum_failures
    (Combinatorics.le_remainingTrials_of_sum_le hx j) (p j)

/-- Count vectors whose coordinates sum to more than `n` have probability zero. -/
theorem chainTrialMeasure_real_chainSuccessCount_eq_zero_of_lt {k n : ℕ}
    (p : Fin k → ℕ → unitInterval) {x : Fin k → ℕ} (hx : n < ∑ j, x j) :
    (chainTrialMeasure (n := n) p).real {ω | chainSuccessCount n ω = x} = 0 := by
  have hempty : {ω : Fin k → Fin n → Bool | chainSuccessCount n ω = x} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have hle := sum_chainSuccessCount_le (k := k) (n := n) ω
    rw [h] at hle
    omega
  rw [hempty, measureReal_empty]

/-- The joint probability mass function of `chainSuccessCount n` sums to `1` over all count
vectors in the simplex `∑ j, x j ≤ n`. -/
theorem sum_chainTrialMeasure_real_chainSuccessCount {k n : ℕ} (p : Fin k → ℕ → unitInterval) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin (n + 1) ↦ ∑ j, (x j : ℕ) ≤ n),
      (chainTrialMeasure (n := n) p).real
        {ω | chainSuccessCount n ω = fun j ↦ (x j : ℕ)} = 1 := by
  let S : Finset (Fin k → Fin (n + 1)) :=
    Finset.univ.filter fun x : Fin k → Fin (n + 1) ↦ ∑ j, (x j : ℕ) ≤ n
  let E : (Fin k → Fin (n + 1)) → Set (Fin k → Fin n → Bool) := fun x ↦
    {ω | chainSuccessCount n ω = fun j ↦ (x j : ℕ)}
  have hdisj : (S : Set (Fin k → Fin (n + 1))).PairwiseDisjoint E := by
    intro x _ y _ hxy
    refine Set.disjoint_left.mpr fun ω hωx hωy ↦ hxy ?_
    funext j
    apply Fin.ext
    have := congrFun (hωx.symm.trans hωy) j
    exact this
  have hunion : (⋃ x ∈ S, E x) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hsum : ∑ j : Fin k, chainSuccessCount n ω j ≤ n := sum_chainSuccessCount_le ω
    let x : Fin k → Fin (n + 1) := fun j ↦
      ⟨chainSuccessCount n ω j,
        Nat.lt_succ_of_le
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hsum)⟩
    refine ⟨x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, x]
      exact hsum
    · simp [E, x]
  have hsum_meas :
      (∑ x ∈ S, (chainTrialMeasure (n := n) p).real (E x)) =
        (chainTrialMeasure (n := n) p).real (⋃ x ∈ S, E x) := by
    rw [measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  rw [hsum_meas, hunion, measureReal_def, measure_univ, ENNReal.toReal_one]

/-! ### Abstract probability space transfer -/

private lemma measure_bool_eq_of_singletons {ν₁ ν₂ : Measure Bool}
    (ht : ν₁ {true} = ν₂ {true}) (hf : ν₁ {false} = ν₂ {false}) : ν₁ = ν₂ := by
  ext s _
  by_cases hts : true ∈ s <;> by_cases hfs : false ∈ s
  · have hs : s = ({true} : Set Bool) ∪ {false} := by
      ext b
      cases b <;> simp [hts, hfs]
    rw [hs, measure_union (by simp) MeasurableSet.of_discrete,
      measure_union (by simp) MeasurableSet.of_discrete, ht, hf]
  · have hs : s = {true} := by
      ext b
      cases b <;> simp [hts, hfs]
    rw [hs, ht]
  · have hs : s = {false} := by
      ext b
      cases b <;> simp [hts, hfs]
    rw [hs, hf]
  · have hs : s = ∅ := by
      ext b
      cases b <;> simp [hts, hfs]
    rw [hs, measure_empty, measure_empty]

private lemma hasLaw_bernoulliBoolMeasure_of_real_true {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Ω → Bool} {q : unitInterval}
    (hmeas : Measurable B) (hprob : μ.real {ω | B ω = true} = (q : ℝ)) :
    HasLaw B (bernoulliBoolMeasure q) μ := by
  refine ⟨hmeas.aemeasurable, ?_⟩
  have htrue : μ.map B {true} = bernoulliBoolMeasure q {true} := by
    have h1 : (μ.map B).real {true} = (bernoulliBoolMeasure q).real {true} := by
      rw [measureReal_def, Measure.map_apply hmeas (measurableSet_singleton true),
        ← measureReal_def]
      change μ.real {ω | B ω = true} = (bernoulliBoolMeasure q).real {true}
      rw [hprob, bernoulliBoolMeasure_real_singleton_true]
    rw [measureReal_def, measureReal_def] at h1
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h1
  have hfalse : μ.map B {false} = bernoulliBoolMeasure q {false} := by
    have hcompl_set : ({false} : Set Bool) = {true}ᶜ := by
      ext b
      cases b <;> simp
    have hprob_map : IsProbabilityMeasure (μ.map B) :=
      ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    rw [hcompl_set, prob_compl_eq_one_sub (measurableSet_singleton true),
      prob_compl_eq_one_sub (measurableSet_singleton true), htrue]
  exact measure_bool_eq_of_singletons htrue hfalse

/-- Any family of mutually independent Bernoulli trials on an abstract probability space with
success probabilities `p j i` induces the canonical chain-composite success-count law. -/
theorem iIndepFun.hasLaw_chainSuccessCount {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k n : ℕ}
    {p : Fin k → ℕ → unitInterval} {B : Fin k → Fin n → Ω → Bool}
    (hindep : iIndepFun (fun (ji : Fin k × Fin n) ↦ B ji.1 ji.2) μ)
    (hmeas : ∀ j i, Measurable (B j i))
    (hprob : ∀ j i, μ.real {ω | B j i ω = true} = (p j i.1 : ℝ)) :
    HasLaw (fun ω ↦ chainSuccessCount n (fun j i ↦ B j i ω))
      ((chainTrialMeasure (n := n) p).map (chainSuccessCount n)) μ := by
  let Φ : Ω → Fin k → Fin n → Bool := fun ω j i ↦ B j i ω
  have hΦ_meas : Measurable Φ :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ hmeas j i
  have hΦ_law : HasLaw Φ (chainTrialMeasure (n := n) p) μ := by
    refine ⟨hΦ_meas.aemeasurable, ?_⟩
    have hprod_meas : Measurable (fun ω (ji : Fin k × Fin n) ↦ B ji.1 ji.2 ω) :=
      Measurable.of_eval fun ji ↦ hmeas ji.1 ji.2
    have hprod_law :
        μ.map (fun ω (ji : Fin k × Fin n) ↦ B ji.1 ji.2 ω) =
          Measure.pi fun ji : Fin k × Fin n ↦ bernoulliBoolMeasure (p ji.1 ji.2.1) := by
      have hae : ∀ ji : Fin k × Fin n, AEMeasurable (B ji.1 ji.2) μ :=
        fun ji ↦ (hmeas ji.1 ji.2).aemeasurable
      have hmap_pi := (iIndepFun_iff_map_fun_eq_pi_map hae).mp hindep
      rw [hmap_pi]
      congr 1
      funext ji
      exact (hasLaw_bernoulliBoolMeasure_of_real_true (hmeas ji.1 ji.2) (hprob ji.1 ji.2)).map_eq
    have hmp := pi_uncurry_measurePreserving (n := n) p
    have hcurry_inv : Function.curry ∘ Function.uncurry =
        (id : (Fin k → Fin n → Bool) → Fin k → Fin n → Bool) := by
      funext f
      rfl
    have hΦ_eq : Φ = Function.curry ∘ (fun ω (ji : Fin k × Fin n) ↦ B ji.1 ji.2 ω) := rfl
    calc
      μ.map Φ = (μ.map (fun ω (ji : Fin k × Fin n) ↦ B ji.1 ji.2 ω)).map Function.curry := by
        rw [hΦ_eq, ← Measure.map_map Measurable.of_discrete hprod_meas]
      _ = (Measure.pi fun ji : Fin k × Fin n ↦ bernoulliBoolMeasure (p ji.1 ji.2.1)).map
            Function.curry := by rw [hprod_law]
      _ = ((chainTrialMeasure (n := n) p).map Function.uncurry).map Function.curry := by
        rw [hmp.map_eq]
      _ = chainTrialMeasure (n := n) p := by
        rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete, hcurry_inv,
          Measure.map_id]
  have hcomp : (fun ω ↦ chainSuccessCount n (fun j i ↦ B j i ω)) = chainSuccessCount n ∘ Φ := rfl
  refine ⟨(measurable_chainSuccessCount.comp hΦ_meas).aemeasurable, ?_⟩
  rw [hcomp, ← Measure.map_map measurable_chainSuccessCount hΦ_meas, hΦ_law.map_eq]

/-- Point probabilities for `chainSuccessCount` computed on any abstract probability space carrying
mutually independent Bernoulli trials agree with those under `chainTrialMeasure p`. -/
theorem iIndepFun.measureReal_chainSuccessCount_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k n : ℕ}
    {p : Fin k → ℕ → unitInterval} {B : Fin k → Fin n → Ω → Bool}
    (hindep : iIndepFun (fun (ji : Fin k × Fin n) ↦ B ji.1 ji.2) μ)
    (hmeas : ∀ j i, Measurable (B j i))
    (hprob : ∀ j i, μ.real {ω | B j i ω = true} = (p j i.1 : ℝ))
    (x : Fin k → ℕ) :
    μ.real {ω | chainSuccessCount n (fun j i ↦ B j i ω) = x} =
      (chainTrialMeasure (n := n) p).real {ω | chainSuccessCount n ω = x} := by
  have hlaw := iIndepFun.hasLaw_chainSuccessCount hindep hmeas hprob
  have hcomp_meas : Measurable (fun ω ↦ chainSuccessCount n (fun j i ↦ B j i ω)) :=
    measurable_chainSuccessCount.comp
      (Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ hmeas j i)
  have h1 : μ {ω | chainSuccessCount n (fun j i ↦ B j i ω) = x} =
      (μ.map (fun ω ↦ chainSuccessCount n (fun j i ↦ B j i ω))) {x} := by
    rw [Measure.map_apply hcomp_meas (measurableSet_singleton x)]
    rfl
  have h2 : (chainTrialMeasure (n := n) p) {ω | chainSuccessCount n ω = x} =
      ((chainTrialMeasure (n := n) p).map (chainSuccessCount n)) {x} := by
    rw [Measure.map_apply measurable_chainSuccessCount (measurableSet_singleton x)]
    rfl
  rw [measureReal_def, measureReal_def, h1, h2, hlaw.map_eq]

end

end ProbabilityTheory

end Papers.arxiv_2606_13163
