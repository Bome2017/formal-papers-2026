module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torgeir Aambø, "Collective deterrence as a
   classification problem: Voting rules, deterrence credibility, and escalation risk",
   arXiv:2604.08482, https://arxiv.org/abs/2604.08482. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_08482/README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Binomial.Tail
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

/-!
# Collective Deterrence Model: Voting Rules, Bayesian Signalling, and Attack Conditions

This module formalizes the mathematical model of collective deterrence in Lean with standard
axioms: social choice functions and their reduction to weighted threshold rules, the Bayesian
signalling probability model over independent member signals, retaliation credibility and
escalation risk probabilities (including the closed-form Poisson-binomial and binomial tails),
and the adversary's expected payoff, deterrence threshold, and equilibrium classification.

## Main declarations

- Social choice and weighted threshold rules: `weightedScore`, `weightedThresholdRule`,
  `majorityRule`, `consensusRule`, `qualifiedMajorityRule`, `supermajorityRule`, `dictatorRule`,
  together with `majorityRule_eq_weightedThresholdRule`,
  `majorityRule_eq_weightedThresholdRule_nat`, `consensusRule_eq_weightedThresholdRule`,
  `qualifiedMajorityRule_eq_weightedThresholdRule`, `supermajorityRule_eq_weightedThresholdRule`,
  and `dictatorRule_eq_weightedThresholdRule`.
- Bayesian signalling probability model: `lawGivenAttack`, `lawGivenPeace`,
  `deterrenceJointMeasure`, `deterrenceJointMeasure_real_type_one`,
  `deterrenceJointMeasure_real_type_zero`, `deterrenceJointMeasure_cond_attack_map_snd`,
  `deterrenceJointMeasure_cond_peace_map_snd`, `iIndepFun_eval_lawGivenAttack`,
  `iIndepFun_eval_lawGivenPeace`, `lawGivenAttack_real_singleton_of_binary`,
  `lawGivenAttack_real_singleton_eq_poissonBinomialWeight`,
  `lawGivenAttack_real_singleton_eq_zero_of_exists_ne`, and `lawGivenAttack_binary_support`.
- Retaliation credibility and escalation risk: `retaliationProb`, `escalationRisk`,
  `retaliationProb_eq_sum_poissonBinomialWeight`, `escalationRisk_eq_sum_poissonBinomialWeight`,
  `retaliationProb_const_one`, `retaliationProb_const_one_eq_regularizedIncompleteBeta`,
  `escalationRisk_const_one`, and `escalationRisk_const_one_eq_regularizedIncompleteBeta`.
- Payoffs, deterrence thresholds, and equilibria: `attackExpectedPayoff`,
  `deterrenceThreshold`, `attackExpectedPayoff_pos_iff`, `deterrence_of_ge_threshold`,
  `attackExpectedPayoff_anti_cost`, `deterrenceThreshold_anti_cost`, `adversaryPayoff`,
  `IsAdversaryBestResponse`, `IsDeterrenceEquilibrium`, `isDeterrenceEquilibrium_separating_iff`,
  and `isDeterrenceEquilibrium_pooling_iff`.

## Source correspondence

- `\label{sec:social-choice-functions}` ("Social choice functions"): `majorityRule`,
  `consensusRule`, `qualifiedMajorityRule`, `supermajorityRule`, `dictatorRule`.
- `\label{sec:the-model}` ("Types and signals"): `lawGivenAttack`, `lawGivenPeace`,
  `deterrenceJointMeasure`, `iIndepFun_eval_lawGivenAttack`, `iIndepFun_eval_lawGivenPeace`.
- `\label{ssec:weighted-threshold-functions}` ("Weighted threshold functions"): `weightedScore`,
  `weightedThresholdRule`, and the rule-reduction theorems.
- "Retaliation probabilities" and `\label{ex:binomial}`: `retaliationProb`, `escalationRisk`,
  `retaliationProb_eq_sum_poissonBinomialWeight`, `retaliationProb_const_one`,
  `escalationRisk_const_one`.
- "Costs and benefits" and "Attack conditions": `attackExpectedPayoff`, `deterrenceThreshold`,
  `attackExpectedPayoff_pos_iff`, `deterrence_of_ge_threshold`, `attackExpectedPayoff_anti_cost`,
  `deterrenceThreshold_anti_cost`, `IsAdversaryBestResponse`, `IsDeterrenceEquilibrium`,
  `isDeterrenceEquilibrium_separating_iff`, `isDeterrenceEquilibrium_pooling_iff`.
- "The needed computations" (vote-vector mass formulas):
  `lawGivenAttack_real_singleton_of_binary`, `lawGivenPeace_real_singleton_of_binary`.

## Formalization Notes

In Remark 3.3 of Section 3.5 ("Attack conditions", `2-model.tex`), both equilibrium regimes are
described as separating equilibria; in fact, when `deterrenceThreshold B C < R`, neither type
attacks, so the unique best-response profile is pooling (`isDeterrenceEquilibrium_pooling_iff`).
-/

namespace Papers.arxiv_2604_08482

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval ProbabilityTheory

/-! ### Social choice functions and weighted threshold rules -/

section SocialChoice

/-- Weighted sum of coalition member votes `v` under weight vector `w`. -/
def weightedScore {ι : Type*} [Fintype ι] (w : ι → ℝ) (v : ι → ℕ) : ℝ :=
  ∑ i, w i * (v i : ℝ)

/-- Unfolding formula for `weightedScore`. -/
theorem weightedScore_def {ι : Type*} [Fintype ι] (w : ι → ℝ) (v : ι → ℕ) :
    weightedScore w v = ∑ i, w i * (v i : ℝ) :=
  rfl

/-- Evaluating `weightedScore` with unit weights sums the real-cast votes. -/
@[simp]
theorem weightedScore_const_one {ι : Type*} [Fintype ι] (v : ι → ℕ) :
    weightedScore (fun _ ↦ (1 : ℝ)) v = ∑ i, (v i : ℝ) := by
  simp [weightedScore_def]

/-- Evaluating `weightedScore` with unit weights casts the natural-number vote sum to `ℝ`. -/
theorem weightedScore_const_one_eq_natCast {ι : Type*} [Fintype ι] (v : ι → ℕ) :
    weightedScore (fun _ ↦ (1 : ℝ)) v = ((∑ i, v i : ℕ) : ℝ) := by
  simp [weightedScore_const_one]

/-- Evaluating `weightedScore` on a single-member weight vector `Pi.single j W` isolates member
`j`'s vote. -/
@[simp]
theorem weightedScore_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (W : ℝ) (v : ι → ℕ) :
    weightedScore (Pi.single j W) v = W * (v j : ℝ) := by
  rw [weightedScore_def, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- For binary votes (`0` or `1`), `weightedScore w v` equals the sum of weights over members
voting `1`. -/
theorem weightedScore_eq_sum_filter {ι : Type*} [Fintype ι]
    (w : ι → ℝ) {v : ι → ℕ} (hv : ∀ i, v i = 0 ∨ v i = 1) :
    weightedScore w v = ∑ i ∈ Finset.univ.filter (fun i ↦ v i = 1), w i := by
  rw [weightedScore_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hv i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Weighted threshold social choice rule returning `1` when `weightedScore w v` meets or
exceeds threshold `τ`, and `0` otherwise. -/
def weightedThresholdRule {ι : Type*} [Fintype ι] (w : ι → ℝ) (τ : ℝ) (v : ι → ℕ) : ℕ :=
  if τ ≤ weightedScore w v then 1 else 0

/-- Unfolding formula for `weightedThresholdRule`. -/
theorem weightedThresholdRule_def {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (τ : ℝ) (v : ι → ℕ) :
    weightedThresholdRule w τ v = if τ ≤ weightedScore w v then 1 else 0 :=
  rfl

/-- `weightedThresholdRule` outputs `1` iff the weighted score meets `τ`. -/
@[simp]
theorem weightedThresholdRule_eq_one_iff {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (τ : ℝ) (v : ι → ℕ) :
    weightedThresholdRule w τ v = 1 ↔ τ ≤ weightedScore w v := by
  rw [weightedThresholdRule_def]
  split_ifs with h <;> simp [h]

/-- `weightedThresholdRule` outputs `0` iff the weighted score is strictly below `τ`. -/
@[simp]
theorem weightedThresholdRule_eq_zero_iff {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (τ : ℝ) (v : ι → ℕ) :
    weightedThresholdRule w τ v = 0 ↔ weightedScore w v < τ := by
  rw [weightedThresholdRule_def]
  split_ifs with h
  · simp [h.not_gt]
  · simp [not_le.mp h]

/-- `weightedThresholdRule` takes values only in `{0, 1}`. -/
theorem weightedThresholdRule_mem_zero_one {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (τ : ℝ) (v : ι → ℕ) :
    weightedThresholdRule w τ v = 0 ∨ weightedThresholdRule w τ v = 1 := by
  rw [weightedThresholdRule_def]
  split_ifs <;> simp

/-- `weightedThresholdRule` is non-increasing in the threshold `τ`. -/
theorem weightedThresholdRule_antitone_threshold {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (v : ι → ℕ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    weightedThresholdRule w τ₂ v ≤ weightedThresholdRule w τ₁ v := by
  rw [weightedThresholdRule_def, weightedThresholdRule_def]
  split_ifs with h2 h1
  · exact le_rfl
  · exact absurd (hτ.trans h2) h1
  · exact zero_le_one
  · exact le_rfl

/-- Simple majority voting rule on `n` voters, returning `1` when strictly more than `n / 2`
total votes are cast. -/
def majorityRule (n : ℕ) (v : Fin n → ℕ) : ℕ :=
  if (n : ℝ) / 2 < ∑ i, (v i : ℝ) then 1 else 0

/-- Unfolding formula for `majorityRule`. -/
theorem majorityRule_def (n : ℕ) (v : Fin n → ℕ) :
    majorityRule n v = if (n : ℝ) / 2 < ∑ i, (v i : ℝ) then 1 else 0 :=
  rfl

/-- `majorityRule` outputs `1` iff the vote sum strictly exceeds `n / 2`. -/
@[simp]
theorem majorityRule_eq_one_iff (n : ℕ) (v : Fin n → ℕ) :
    majorityRule n v = 1 ↔ (n : ℝ) / 2 < ∑ i, (v i : ℝ) := by
  rw [majorityRule_def]
  split_ifs with h <;> simp [h]

/-- `majorityRule` reduces to `weightedThresholdRule` with unit weights and threshold
`(n : ℝ) / 2 + 1 / 2`. -/
theorem majorityRule_eq_weightedThresholdRule (n : ℕ) (v : Fin n → ℕ) :
    majorityRule n v =
      weightedThresholdRule (fun _ ↦ 1) ((n : ℝ) / 2 + 1 / 2) v := by
  rw [majorityRule_def, weightedThresholdRule_def, weightedScore_const_one_eq_natCast]
  have hcast : (∑ i, (v i : ℝ)) = ((∑ i, v i : ℕ) : ℝ) := by simp
  rw [hcast]
  have hiff : (n : ℝ) / 2 < ((∑ i, v i : ℕ) : ℝ) ↔
      (n : ℝ) / 2 + 1 / 2 ≤ ((∑ i, v i : ℕ) : ℝ) := by
    have h1 : (n : ℝ) / 2 < ((∑ i, v i : ℕ) : ℝ) ↔ n < 2 * ∑ i, v i := by
      constructor <;> intro h
      · exact_mod_cast (by linarith : (n : ℝ) < (2 : ℝ) * ((∑ i, v i : ℕ) : ℝ))
      · have hreal : (n : ℝ) < (2 : ℝ) * ((∑ i, v i : ℕ) : ℝ) := by exact_mod_cast h
        linarith
    have h2 : (n : ℝ) / 2 + 1 / 2 ≤ ((∑ i, v i : ℕ) : ℝ) ↔ n + 1 ≤ 2 * ∑ i, v i := by
      constructor <;> intro h
      · exact_mod_cast (by linarith : (n : ℝ) + 1 ≤ (2 : ℝ) * ((∑ i, v i : ℕ) : ℝ))
      · have hreal : (n : ℝ) + 1 ≤ (2 : ℝ) * ((∑ i, v i : ℕ) : ℝ) := by exact_mod_cast h
        linarith
    rw [h1, h2]
    omega
  simp only [hiff]

/-- `majorityRule` reduces to `weightedThresholdRule` with unit weights and integer threshold
`n / 2 + 1`. -/
theorem majorityRule_eq_weightedThresholdRule_nat (n : ℕ) (v : Fin n → ℕ) :
    majorityRule n v =
      weightedThresholdRule (fun _ ↦ 1) ((n / 2 + 1 : ℕ) : ℝ) v := by
  rw [majorityRule_def, weightedThresholdRule_def, weightedScore_const_one_eq_natCast]
  have hcast : (∑ i, (v i : ℝ)) = ((∑ i, v i : ℕ) : ℝ) := by simp
  rw [hcast]
  have hiff : (n : ℝ) / 2 < ((∑ i, v i : ℕ) : ℝ) ↔
      ((n / 2 + 1 : ℕ) : ℝ) ≤ ((∑ i, v i : ℕ) : ℝ) := by
    have h1 : (n : ℝ) / 2 < ((∑ i, v i : ℕ) : ℝ) ↔ n < 2 * ∑ i, v i := by
      constructor <;> intro h
      · exact_mod_cast (by linarith : (n : ℝ) < (2 : ℝ) * ((∑ i, v i : ℕ) : ℝ))
      · have hreal : (n : ℝ) < (2 : ℝ) * ((∑ i, v i : ℕ) : ℝ) := by exact_mod_cast h
        linarith
    have h2 : ((n / 2 + 1 : ℕ) : ℝ) ≤ ((∑ i, v i : ℕ) : ℝ) ↔ n / 2 + 1 ≤ ∑ i, v i := by
      exact_mod_cast Iff.rfl
    rw [h1, h2]
    omega
  simp only [hiff]

/-- Consensus voting rule on `n` voters, returning `1` when the vote sum equals `n`. -/
def consensusRule (n : ℕ) (v : Fin n → ℕ) : ℕ :=
  if ∑ i, v i = n then 1 else 0

/-- Unfolding formula for `consensusRule`. -/
theorem consensusRule_def (n : ℕ) (v : Fin n → ℕ) :
    consensusRule n v = if ∑ i, v i = n then 1 else 0 :=
  rfl

/-- `consensusRule` outputs `1` iff the sum of votes equals `n`. -/
@[simp]
theorem consensusRule_eq_one_iff (n : ℕ) (v : Fin n → ℕ) :
    consensusRule n v = 1 ↔ ∑ i, v i = n := by
  rw [consensusRule_def]
  split_ifs with h <;> simp [h]

/-- On binary votes (`0` or `1`), `consensusRule` reduces to `weightedThresholdRule` with unit
weights and threshold `n`. -/
theorem consensusRule_eq_weightedThresholdRule {n : ℕ} {v : Fin n → ℕ}
    (hv : ∀ i, v i = 0 ∨ v i = 1) :
    consensusRule n v = weightedThresholdRule (fun _ ↦ 1) n v := by
  rw [consensusRule_def, weightedThresholdRule_def, weightedScore_const_one_eq_natCast]
  have hle : ∑ i, v i ≤ n := by
    calc
      ∑ i, v i ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ by
        rcases hv i with h0 | h1 <;> omega
      _ = n := by simp
  have hiff : ∑ i, v i = n ↔ (n : ℝ) ≤ ((∑ i, v i : ℕ) : ℝ) := by
    have hnat : (n : ℝ) ≤ ((∑ i, v i : ℕ) : ℝ) ↔ n ≤ ∑ i, v i := by
      exact_mod_cast Iff.rfl
    rw [hnat]
    omega
  simp only [hiff]

/-- Qualified majority rule with threshold `2 / 3` of `n` voters. -/
def qualifiedMajorityRule (n : ℕ) (v : Fin n → ℕ) : ℕ :=
  if (2 : ℝ) / 3 * n ≤ ∑ i, (v i : ℝ) then 1 else 0

/-- Unfolding formula for `qualifiedMajorityRule`. -/
theorem qualifiedMajorityRule_def (n : ℕ) (v : Fin n → ℕ) :
    qualifiedMajorityRule n v = if (2 : ℝ) / 3 * n ≤ ∑ i, (v i : ℝ) then 1 else 0 :=
  rfl

/-- `qualifiedMajorityRule` reduces to `weightedThresholdRule` with unit weights and threshold
`(2 : ℝ) / 3 * n`. -/
theorem qualifiedMajorityRule_eq_weightedThresholdRule (n : ℕ) (v : Fin n → ℕ) :
    qualifiedMajorityRule n v =
      weightedThresholdRule (fun _ ↦ 1) ((2 : ℝ) / 3 * n) v := by
  rw [qualifiedMajorityRule_def, weightedThresholdRule_def, weightedScore_const_one]

/-- Supermajority rule with threshold `3 / 4` of `n` voters. -/
def supermajorityRule (n : ℕ) (v : Fin n → ℕ) : ℕ :=
  if (3 : ℝ) / 4 * n ≤ ∑ i, (v i : ℝ) then 1 else 0

/-- Unfolding formula for `supermajorityRule`. -/
theorem supermajorityRule_def (n : ℕ) (v : Fin n → ℕ) :
    supermajorityRule n v = if (3 : ℝ) / 4 * n ≤ ∑ i, (v i : ℝ) then 1 else 0 :=
  rfl

/-- `supermajorityRule` reduces to `weightedThresholdRule` with unit weights and threshold
`(3 : ℝ) / 4 * n`. -/
theorem supermajorityRule_eq_weightedThresholdRule (n : ℕ) (v : Fin n → ℕ) :
    supermajorityRule n v =
      weightedThresholdRule (fun _ ↦ 1) ((3 : ℝ) / 4 * n) v := by
  rw [supermajorityRule_def, weightedThresholdRule_def, weightedScore_const_one]

/-- Dictatorial voting rule returning the vote of the designated member `j`. -/
def dictatorRule {ι : Type*} (j : ι) (v : ι → ℕ) : ℕ :=
  v j

/-- Unfolding formula for `dictatorRule`. -/
theorem dictatorRule_def {ι : Type*} (j : ι) (v : ι → ℕ) :
    dictatorRule j v = v j :=
  rfl

/-- When member `j` casts a binary vote (`0` or `1`), `dictatorRule j` equals
`weightedThresholdRule (Pi.single j W) τ` for any positive threshold `τ ≤ W`. -/
theorem dictatorRule_eq_weightedThresholdRule_of_pos_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {j : ι} {v : ι → ℕ} {W τ : ℝ} (hτ : 0 < τ) (hτW : τ ≤ W)
    (hv : v j = 0 ∨ v j = 1) :
    dictatorRule j v = weightedThresholdRule (Pi.single j W) τ v := by
  rw [dictatorRule_def, weightedThresholdRule_def, weightedScore_single]
  rcases hv with h0 | h1
  · simp [h0, hτ.not_ge]
  · simp [h1, hτW]

/-- When member `j` casts a binary vote (`0` or `1`), `dictatorRule j` reduces to
`weightedThresholdRule (Pi.single j 1) 1`. -/
theorem dictatorRule_eq_weightedThresholdRule {ι : Type*} [Fintype ι] [DecidableEq ι]
    {j : ι} {v : ι → ℕ} (hv : v j = 0 ∨ v j = 1) :
    dictatorRule j v = weightedThresholdRule (Pi.single j 1) 1 v :=
  dictatorRule_eq_weightedThresholdRule_of_pos_le one_pos le_rfl hv

end SocialChoice

/-! ### Bayesian signalling probability model -/

section ProbabilityModel

variable {ι : Type*} [Fintype ι]

/-- Law of independent coalition votes conditional on an aggressive adversary (`T = 1`), where
each member `i` votes `1` independently with probability `p i`. -/
def lawGivenAttack (p : ι → unitInterval) : Measure (ι → ℕ) :=
  Measure.pi fun i ↦ Ber((1 : ℕ), 0, p i)

/-- Unfolding formula for `lawGivenAttack`. -/
theorem lawGivenAttack_def (p : ι → unitInterval) :
    lawGivenAttack p = Measure.pi fun i ↦ Ber((1 : ℕ), 0, p i) :=
  rfl

/-- Law of independent coalition votes conditional on a benign adversary (`T = 0`), where each
member `i` casts a false-alarm vote `1` independently with probability `q i`. -/
def lawGivenPeace (q : ι → unitInterval) : Measure (ι → ℕ) :=
  Measure.pi fun i ↦ Ber((1 : ℕ), 0, q i)

/-- Unfolding formula for `lawGivenPeace`. -/
theorem lawGivenPeace_def (q : ι → unitInterval) :
    lawGivenPeace q = Measure.pi fun i ↦ Ber((1 : ℕ), 0, q i) :=
  rfl

/-- `lawGivenAttack p` is a probability measure. -/
instance instIsProbabilityMeasureLawGivenAttack (p : ι → unitInterval) :
    IsProbabilityMeasure (lawGivenAttack p) := by
  rw [lawGivenAttack_def]
  infer_instance

/-- `lawGivenPeace q` is a probability measure. -/
instance instIsProbabilityMeasureLawGivenPeace (q : ι → unitInterval) :
    IsProbabilityMeasure (lawGivenPeace q) := by
  rw [lawGivenPeace_def]
  infer_instance

/-- Joint probability measure over `(T, v)` in the Bayesian signalling model, where `T = 1`
occurs with prior probability `π` and triggers `lawGivenAttack p`, while `T = 0` occurs with
probability `1 - π` and triggers `lawGivenPeace q`. -/
def deterrenceJointMeasure (π : unitInterval) (p q : ι → unitInterval) :
    Measure (ℕ × (ι → ℕ)) :=
  (unitInterval.toNNReal π : ℝ≥0∞) • (Measure.dirac 1).prod (lawGivenAttack p) +
    (unitInterval.toNNReal (σ π) : ℝ≥0∞) • (Measure.dirac 0).prod (lawGivenPeace q)

/-- Unfolding formula for `deterrenceJointMeasure`. -/
theorem deterrenceJointMeasure_def (π : unitInterval) (p q : ι → unitInterval) :
    deterrenceJointMeasure π p q =
      (unitInterval.toNNReal π : ℝ≥0∞) • (Measure.dirac 1).prod (lawGivenAttack p) +
        (unitInterval.toNNReal (σ π) : ℝ≥0∞) • (Measure.dirac 0).prod (lawGivenPeace q) :=
  rfl

/-- `deterrenceJointMeasure π p q` is a probability measure. -/
instance instIsProbabilityMeasureDeterrenceJointMeasure
    (π : unitInterval) (p q : ι → unitInterval) :
    IsProbabilityMeasure (deterrenceJointMeasure π p q) := by
  refine ⟨?_⟩
  rw [deterrenceJointMeasure_def, add_apply, smul_apply, smul_apply]
  have h1 : ((Measure.dirac (1 : ℕ)).prod (lawGivenAttack p)) Set.univ = 1 := measure_univ
  have h0 : ((Measure.dirac (0 : ℕ)).prod (lawGivenPeace q)) Set.univ = 1 := measure_univ
  rw [h1, h0, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.coe_add,
    unitInterval.toNNReal_add_toNNReal_symm, ENNReal.coe_one]

private lemma deterrenceJointMeasure_apply_singleton_one_prod
    (π : unitInterval) (p q : ι → unitInterval) (s : Set (ι → ℕ)) :
    deterrenceJointMeasure π p q (({1} : Set ℕ) ×ˢ s) =
      (unitInterval.toNNReal π : ℝ≥0∞) * lawGivenAttack p s := by
  rw [deterrenceJointMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.prod_prod, Measure.prod_prod, Measure.dirac_apply_of_mem (Set.mem_singleton 1),
    Measure.dirac_apply' (0 : ℕ) (measurableSet_singleton 1)]
  simp [smul_eq_mul]

private lemma deterrenceJointMeasure_apply_singleton_zero_prod
    (π : unitInterval) (p q : ι → unitInterval) (s : Set (ι → ℕ)) :
    deterrenceJointMeasure π p q (({0} : Set ℕ) ×ˢ s) =
      (unitInterval.toNNReal (σ π) : ℝ≥0∞) * lawGivenPeace q s := by
  rw [deterrenceJointMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.prod_prod, Measure.prod_prod, Measure.dirac_apply' (1 : ℕ) (measurableSet_singleton 0),
    Measure.dirac_apply_of_mem (Set.mem_singleton 0)]
  simp [smul_eq_mul]

omit [Fintype ι] in
private lemma setOf_fst_eq_eq_singleton_prod (k : ℕ) :
    {ω : ℕ × (ι → ℕ) | ω.1 = k} = ({k} : Set ℕ) ×ˢ (Set.univ : Set (ι → ℕ)) := by
  ext ω
  simp

omit [Fintype ι] in
private lemma setOf_fst_eq_inter_snd_preimage (k : ℕ) (s : Set (ι → ℕ)) :
    {ω : ℕ × (ι → ℕ) | ω.1 = k} ∩ Prod.snd ⁻¹' s = ({k} : Set ℕ) ×ˢ s := by
  ext ω
  simp

/-- Under `deterrenceJointMeasure π p q`, the prior probability that `T = 1` equals `π`. -/
@[simp]
theorem deterrenceJointMeasure_real_type_one (π : unitInterval) (p q : ι → unitInterval) :
    (deterrenceJointMeasure π p q).real {ω | ω.1 = 1} = (π : ℝ) := by
  rw [measureReal_def, setOf_fst_eq_eq_singleton_prod,
    deterrenceJointMeasure_apply_singleton_one_prod π p q Set.univ,
    measure_univ, mul_one, ENNReal.coe_toReal, unitInterval.coe_toNNReal]

/-- Under `deterrenceJointMeasure π p q`, the prior probability that `T = 0` equals `1 - π`. -/
@[simp]
theorem deterrenceJointMeasure_real_type_zero (π : unitInterval) (p q : ι → unitInterval) :
    (deterrenceJointMeasure π p q).real {ω | ω.1 = 0} = 1 - (π : ℝ) := by
  rw [measureReal_def, setOf_fst_eq_eq_singleton_prod,
    deterrenceJointMeasure_apply_singleton_zero_prod π p q Set.univ,
    measure_univ, mul_one, ENNReal.coe_toReal, unitInterval.coe_toNNReal,
    unitInterval.coe_symm_eq]

/-- When `0 < (π : ℝ)`, the conditional vote marginal of `deterrenceJointMeasure π p q` given
`T = 1` equals `lawGivenAttack p`. -/
theorem deterrenceJointMeasure_cond_attack_map_snd
    {π : unitInterval} (hπ : 0 < (π : ℝ)) (p q : ι → unitInterval) :
    ((deterrenceJointMeasure π p q)[|{ω | ω.1 = 1}]).map Prod.snd = lawGivenAttack p := by
  ext s hs
  have hs1 : MeasurableSet ({ω : ℕ × (ι → ℕ) | ω.1 = 1}) :=
    measurable_fst (measurableSet_singleton 1)
  rw [Measure.map_apply measurable_snd hs, ProbabilityTheory.cond_apply hs1,
    setOf_fst_eq_inter_snd_preimage,
    deterrenceJointMeasure_apply_singleton_one_prod π p q s,
    setOf_fst_eq_eq_singleton_prod,
    deterrenceJointMeasure_apply_singleton_one_prod π p q Set.univ,
    measure_univ, mul_one]
  have hc0 : (unitInterval.toNNReal π : ℝ≥0∞) ≠ 0 := by
    rw [ne_eq, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero, unitInterval.coe_toNNReal]
    exact hπ.ne'
  rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.coe_ne_top, one_mul]

/-- When `(π : ℝ) < 1`, the conditional vote marginal of `deterrenceJointMeasure π p q` given
`T = 0` equals `lawGivenPeace q`. -/
theorem deterrenceJointMeasure_cond_peace_map_snd
    {π : unitInterval} (hπ : (π : ℝ) < 1) (p q : ι → unitInterval) :
    ((deterrenceJointMeasure π p q)[|{ω | ω.1 = 0}]).map Prod.snd = lawGivenPeace q := by
  ext s hs
  have hs0 : MeasurableSet ({ω : ℕ × (ι → ℕ) | ω.1 = 0}) :=
    measurable_fst (measurableSet_singleton 0)
  rw [Measure.map_apply measurable_snd hs, ProbabilityTheory.cond_apply hs0,
    setOf_fst_eq_inter_snd_preimage,
    deterrenceJointMeasure_apply_singleton_zero_prod π p q s,
    setOf_fst_eq_eq_singleton_prod,
    deterrenceJointMeasure_apply_singleton_zero_prod π p q Set.univ,
    measure_univ, mul_one]
  have hc0 : (unitInterval.toNNReal (σ π) : ℝ≥0∞) ≠ 0 := by
    rw [ne_eq, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
    exact (sub_pos.mpr hπ).ne'
  rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.coe_ne_top, one_mul]

/-- Coordinate votes `fun i v ↦ v i` are mutually independent under `lawGivenAttack p`. -/
theorem iIndepFun_eval_lawGivenAttack (p : ι → unitInterval) :
    iIndepFun (fun (i : ι) (v : ι → ℕ) ↦ v i) (lawGivenAttack p) := by
  rw [lawGivenAttack_def]
  exact iIndepFun_pi (X := fun _ ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id

/-- Coordinate votes `fun i v ↦ v i` are mutually independent under `lawGivenPeace q`. -/
theorem iIndepFun_eval_lawGivenPeace (q : ι → unitInterval) :
    iIndepFun (fun (i : ι) (v : ι → ℕ) ↦ v i) (lawGivenPeace q) :=
  iIndepFun_eval_lawGivenAttack q

/-- Each coordinate vote `v i` under `lawGivenAttack p` has Bernoulli law
`Ber((1 : ℕ), 0, p i)`. -/
theorem hasLaw_eval_lawGivenAttack (p : ι → unitInterval) (i : ι) :
    HasLaw (fun v : ι → ℕ ↦ v i) Ber((1 : ℕ), 0, p i) (lawGivenAttack p) :=
  (measurePreserving_eval (fun j ↦ Ber((1 : ℕ), 0, p j)) i).hasLaw

/-- Each coordinate vote `v i` under `lawGivenPeace q` has Bernoulli law
`Ber((1 : ℕ), 0, q i)`. -/
theorem hasLaw_eval_lawGivenPeace (q : ι → unitInterval) (i : ι) :
    HasLaw (fun v : ι → ℕ ↦ v i) Ber((1 : ℕ), 0, q i) (lawGivenPeace q) :=
  hasLaw_eval_lawGivenAttack q i

/-- Under `lawGivenAttack p`, member `i` votes `1` with probability `p i`. -/
@[simp]
theorem lawGivenAttack_real_eval_eq_one (p : ι → unitInterval) (i : ι) :
    (lawGivenAttack p).real {v | v i = 1} = (p i : ℝ) := by
  have hpre : {v : ι → ℕ | v i = 1} = (fun v : ι → ℕ ↦ v i) ⁻¹' ({1} : Set ℕ) := rfl
  rw [hpre, measureReal_def,
    ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton 1),
    (hasLaw_eval_lawGivenAttack p i).map_eq, ← measureReal_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem (p i) (measurableSet_singleton 1) rfl (by simp)]

/-- Under `lawGivenPeace q`, member `i` votes `1` with probability `q i`. -/
@[simp]
theorem lawGivenPeace_real_eval_eq_one (q : ι → unitInterval) (i : ι) :
    (lawGivenPeace q).real {v | v i = 1} = (q i : ℝ) :=
  lawGivenAttack_real_eval_eq_one q i

/-- Exact singleton mass of a binary vote vector `v` under `lawGivenAttack p`. -/
theorem lawGivenAttack_real_singleton_of_binary (p : ι → unitInterval) {v : ι → ℕ}
    (hv : ∀ i, v i = 0 ∨ v i = 1) :
    (lawGivenAttack p).real {v} =
      ∏ i, (p i : ℝ) ^ (v i) * (1 - p i) ^ (1 - v i) := by
  rw [measureReal_def, lawGivenAttack_def, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def]
  rcases hv i with h0 | h1
  · rw [h0, pow_zero, one_mul, Nat.sub_zero, pow_one]
    exact bernoulliMeasure_real_apply_of_notMem_of_mem (p i) (measurableSet_singleton 0)
      (by simp) rfl
  · rw [h1, pow_one, Nat.sub_self, pow_zero, mul_one]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem (p i) (measurableSet_singleton 1)
      rfl (by simp)

/-- Exact singleton mass of a binary vote vector `v` under `lawGivenPeace q`. -/
theorem lawGivenPeace_real_singleton_of_binary (q : ι → unitInterval) {v : ι → ℕ}
    (hv : ∀ i, v i = 0 ∨ v i = 1) :
    (lawGivenPeace q).real {v} =
      ∏ i, (q i : ℝ) ^ (v i) * (1 - q i) ^ (1 - v i) :=
  lawGivenAttack_real_singleton_of_binary q hv

/-- Under `lawGivenAttack p`, the probability of a binary vote vector `v` equals
`poissonBinomialWeight p (Finset.univ.filter fun i ↦ v i = 1)`. -/
theorem lawGivenAttack_real_singleton_eq_poissonBinomialWeight
    (p : ι → unitInterval) {v : ι → ℕ} (hv : ∀ i, v i = 0 ∨ v i = 1) :
    (lawGivenAttack p).real {v} =
      (TauCeti.Probability.poissonBinomialWeight p
        (Finset.univ.filter fun i ↦ v i = 1) : ℝ) := by
  classical
  rw [lawGivenAttack_real_singleton_of_binary p hv,
    TauCeti.Probability.poissonBinomialWeight_def, NNReal.coe_mul, NNReal.coe_prod,
    NNReal.coe_prod]
  let s : Finset ι := Finset.univ.filter fun i ↦ v i = 1
  have hprod :
      (∏ i ∈ s, (unitInterval.toNNReal (p i) : ℝ)) *
          ∏ i ∈ sᶜ, (unitInterval.toNNReal (σ (p i)) : ℝ) =
        ∏ i, if i ∈ s then (p i : ℝ) else 1 - (p i : ℝ) := by
    rw [← Finset.prod_mul_prod_compl s (fun i ↦ if i ∈ s then (p i : ℝ) else 1 - (p i : ℝ))]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [hi]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hni : i ∉ s := Finset.mem_compl.mp hi
      simp [hni]
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases hv i with h0 | h1
  · have hni : i ∉ s := by simp [s, h0]
    simp [h0, hni]
  · have hi : i ∈ s := by simp [s, h1]
    simp [h1, hi]

/-- Under `lawGivenPeace q`, the probability of a binary vote vector `v` equals
`poissonBinomialWeight q (Finset.univ.filter fun i ↦ v i = 1)`. -/
theorem lawGivenPeace_real_singleton_eq_poissonBinomialWeight
    (q : ι → unitInterval) {v : ι → ℕ} (hv : ∀ i, v i = 0 ∨ v i = 1) :
    (lawGivenPeace q).real {v} =
      (TauCeti.Probability.poissonBinomialWeight q
        (Finset.univ.filter fun i ↦ v i = 1) : ℝ) :=
  lawGivenAttack_real_singleton_eq_poissonBinomialWeight q hv

/-- Any vote vector taking a value other than `0` or `1` at some coordinate has mass `0` under
`lawGivenAttack p`. -/
theorem lawGivenAttack_real_singleton_eq_zero_of_exists_ne (p : ι → unitInterval)
    {v : ι → ℕ} (hv : ∃ i, v i ≠ 0 ∧ v i ≠ 1) :
    (lawGivenAttack p).real {v} = 0 := by
  obtain ⟨i₀, hi0, hi1⟩ := hv
  rw [measureReal_def, lawGivenAttack_def, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  rw [← measureReal_def]
  exact bernoulliMeasure_real_apply_of_notMem_of_notMem (p i₀) (measurableSet_singleton (v i₀))
    (by simp [hi1.symm]) (by simp [hi0.symm])

/-- Any vote vector taking a value other than `0` or `1` at some coordinate has mass `0` under
`lawGivenPeace q`. -/
theorem lawGivenPeace_real_singleton_eq_zero_of_exists_ne (q : ι → unitInterval)
    {v : ι → ℕ} (hv : ∃ i, v i ≠ 0 ∧ v i ≠ 1) :
    (lawGivenPeace q).real {v} = 0 :=
  lawGivenAttack_real_singleton_eq_zero_of_exists_ne q hv

/-- The set of binary vote vectors `{v | ∀ i, v i = 0 ∨ v i = 1}` has full measure `1` under
`lawGivenAttack p`. -/
@[simp]
theorem lawGivenAttack_binary_support (p : ι → unitInterval) :
    lawGivenAttack p {v | ∀ i, v i = 0 ∨ v i = 1} = 1 := by
  have hset : {v : ι → ℕ | ∀ i, v i = 0 ∨ v i = 1} =
      Set.pi Set.univ (fun _ : ι ↦ ({0, 1} : Set ℕ)) := by
    ext v
    simp
  rw [lawGivenAttack_def, hset, Measure.pi_pi]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  exact bernoulliMeasure_apply_of_mem_of_mem (p i) .of_discrete (by simp) (by simp)

/-- The set of binary vote vectors `{v | ∀ i, v i = 0 ∨ v i = 1}` has full measure `1` under
`lawGivenPeace q`. -/
@[simp]
theorem lawGivenPeace_binary_support (q : ι → unitInterval) :
    lawGivenPeace q {v | ∀ i, v i = 0 ∨ v i = 1} = 1 :=
  lawGivenAttack_binary_support q

end ProbabilityModel

/-! ### Retaliation probabilities, escalation risk, and the binomial case -/

section RetaliationProbabilities

variable {ι : Type*} [Fintype ι]

private lemma measurable_weightedScore (w : ι → ℝ) : Measurable (weightedScore w) := by
  change Measurable fun v : ι → ℕ ↦ ∑ i, w i * (v i : ℝ)
  refine Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul ?_
  exact Measurable.of_discrete.comp (measurable_pi_apply i)

private lemma measurableSet_weightedScore_ge (w : ι → ℝ) (τ : ℝ) :
    MeasurableSet {v : ι → ℕ | τ ≤ weightedScore w v} :=
  measurableSet_le measurable_const (measurable_weightedScore w)

/-- Retaliation probability (deterrence credibility) `R(τ)`: the probability under
`lawGivenAttack p` that the weighted vote score meets or exceeds threshold `τ`. -/
def retaliationProb (w : ι → ℝ) (p : ι → unitInterval) (τ : ℝ) : ℝ :=
  (lawGivenAttack p).real {v | τ ≤ weightedScore w v}

/-- Unfolding formula for `retaliationProb`. -/
theorem retaliationProb_def (w : ι → ℝ) (p : ι → unitInterval) (τ : ℝ) :
    retaliationProb w p τ = (lawGivenAttack p).real {v | τ ≤ weightedScore w v} :=
  rfl

/-- Escalation risk (false-positive retaliation probability) `F(τ)`: the probability under
`lawGivenPeace q` that the weighted vote score meets or exceeds threshold `τ`. -/
def escalationRisk (w : ι → ℝ) (q : ι → unitInterval) (τ : ℝ) : ℝ :=
  (lawGivenPeace q).real {v | τ ≤ weightedScore w v}

/-- Unfolding formula for `escalationRisk`. -/
theorem escalationRisk_def (w : ι → ℝ) (q : ι → unitInterval) (τ : ℝ) :
    escalationRisk w q τ = (lawGivenPeace q).real {v | τ ≤ weightedScore w v} :=
  rfl

/-- `retaliationProb` takes values in `[0, 1]`. -/
theorem retaliationProb_mem_Icc (w : ι → ℝ) (p : ι → unitInterval) (τ : ℝ) :
    retaliationProb w p τ ∈ Set.Icc 0 1 :=
  ⟨measureReal_nonneg,
    (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def])⟩

/-- `escalationRisk` takes values in `[0, 1]`. -/
theorem escalationRisk_mem_Icc (w : ι → ℝ) (q : ι → unitInterval) (τ : ℝ) :
    escalationRisk w q τ ∈ Set.Icc 0 1 :=
  ⟨measureReal_nonneg,
    (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def])⟩

/-- `retaliationProb w p` is antitone (non-increasing) in the threshold `τ`. -/
theorem retaliationProb_antitone (w : ι → ℝ) (p : ι → unitInterval) :
    Antitone (retaliationProb w p) := by
  intro τ₁ τ₂ hτ
  rw [retaliationProb_def, retaliationProb_def]
  exact measureReal_mono (fun v hv ↦ hτ.trans hv)

/-- `escalationRisk w q` is antitone (non-increasing) in the threshold `τ`. -/
theorem escalationRisk_antitone (w : ι → ℝ) (q : ι → unitInterval) :
    Antitone (escalationRisk w q) :=
  retaliationProb_antitone w q

/-- When `0 < (π : ℝ)`, conditioning `deterrenceJointMeasure π p q` on `T = 1` gives
retaliation probability `retaliationProb w p τ`. -/
theorem deterrenceJointMeasure_cond_attack_retaliationProb {π : unitInterval} (hπ : 0 < (π : ℝ))
    (w : ι → ℝ) (p q : ι → unitInterval) (τ : ℝ) :
    ((deterrenceJointMeasure π p q)[|{ω | ω.1 = 1}]).real {ω | τ ≤ weightedScore w ω.2} =
      retaliationProb w p τ := by
  rw [retaliationProb_def, ← deterrenceJointMeasure_cond_attack_map_snd hπ p q,
    map_measureReal_apply measurable_snd (measurableSet_weightedScore_ge w τ)]
  rfl

/-- When `(π : ℝ) < 1`, conditioning `deterrenceJointMeasure π p q` on `T = 0` gives
escalation risk `escalationRisk w q τ`. -/
theorem deterrenceJointMeasure_cond_peace_escalationRisk {π : unitInterval} (hπ : (π : ℝ) < 1)
    (w : ι → ℝ) (p q : ι → unitInterval) (τ : ℝ) :
    ((deterrenceJointMeasure π p q)[|{ω | ω.1 = 0}]).real {ω | τ ≤ weightedScore w ω.2} =
      escalationRisk w q τ := by
  rw [escalationRisk_def, ← deterrenceJointMeasure_cond_peace_map_snd hπ p q,
    map_measureReal_apply measurable_snd (measurableSet_weightedScore_ge w τ)]
  rfl

private def indicatorVote (s : Finset ι) [DecidablePred (· ∈ s)] (i : ι) : ℕ :=
  if i ∈ s then 1 else 0

omit [Fintype ι] in
private lemma indicatorVote_binary (s : Finset ι) [DecidablePred (· ∈ s)] (i : ι) :
    indicatorVote s i = 0 ∨ indicatorVote s i = 1 := by
  rw [indicatorVote]
  split_ifs <;> simp

private lemma filter_indicatorVote_eq_one (s : Finset ι) [DecidablePred (· ∈ s)] :
    Finset.univ.filter (fun i ↦ indicatorVote s i = 1) = s := by
  ext i
  simp [indicatorVote]

private lemma weightedScore_indicatorVote (w : ι → ℝ) (s : Finset ι) [DecidablePred (· ∈ s)] :
    weightedScore w (indicatorVote s) = ∑ i ∈ s, w i := by
  rw [weightedScore_eq_sum_filter w (indicatorVote_binary s), filter_indicatorVote_eq_one]

/-- Exact Poisson-binomial subset-weight expansion of `retaliationProb w p τ`. -/
theorem retaliationProb_eq_sum_poissonBinomialWeight
    (w : ι → ℝ) (p : ι → unitInterval) (τ : ℝ) :
    retaliationProb w p τ =
      ∑ s ∈ Finset.univ.filter (fun s : Finset ι ↦ τ ≤ ∑ i ∈ s, w i),
        (TauCeti.Probability.poissonBinomialWeight p s : ℝ) := by
  classical
  let binSet : Set (ι → ℕ) := {v | ∀ i, v i = 0 ∨ v i = 1}
  let event : Set (ι → ℕ) := {v | τ ≤ weightedScore w v}
  have hbin : lawGivenAttack p binSet = 1 := lawGivenAttack_binary_support p
  have hbin_meas : MeasurableSet binSet := by
    have hpi : binSet = Set.pi Set.univ (fun _ : ι ↦ ({0, 1} : Set ℕ)) := by
      ext v
      simp [binSet]
    rw [hpi]
    exact MeasurableSet.univ_pi fun _ ↦ .of_discrete
  have hcompl0 : lawGivenAttack p binSetᶜ = 0 := by
    rw [measure_compl hbin_meas (measure_ne_top _ _), measure_univ, hbin, tsub_self]
  have hevent_inter :
      (lawGivenAttack p).real event = (lawGivenAttack p).real (event ∩ binSet) := by
    rw [measureReal_def, measureReal_def]
    congr 1
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    calc
      lawGivenAttack p event ≤ lawGivenAttack p (event ∩ binSet ∪ binSetᶜ) := by
        refine measure_mono fun v hv ↦ ?_
        by_cases hvb : v ∈ binSet
        · exact Or.inl ⟨hv, hvb⟩
        · exact Or.inr hvb
      _ ≤ lawGivenAttack p (event ∩ binSet) + lawGivenAttack p binSetᶜ := measure_union_le _ _
      _ = lawGivenAttack p (event ∩ binSet) := by rw [hcompl0, add_zero]
  let F : Finset (Finset ι) := Finset.univ.filter (fun s : Finset ι ↦ τ ≤ ∑ i ∈ s, w i)
  have hdecomp : event ∩ binSet = ⋃ s ∈ F, ({indicatorVote s} : Set (ι → ℕ)) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_singleton_iff, event, binSet,
      Set.mem_ofPred_eq, F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hvτ, hvbin⟩
      refine ⟨Finset.univ.filter fun i ↦ v i = 1, ?_, ?_⟩
      · rwa [← weightedScore_eq_sum_filter w hvbin]
      · ext i
        rcases hvbin i with h0 | h1
        · simp [indicatorVote, h0]
        · simp [indicatorVote, h1]
    · rintro ⟨s, hs, rfl⟩
      refine ⟨?_, indicatorVote_binary s⟩
      rwa [weightedScore_indicatorVote]
  have hdisj : Set.PairwiseDisjoint (F : Set (Finset ι))
      fun s ↦ ({indicatorVote s} : Set (ι → ℕ)) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_singleton]
    intro heq
    apply hne
    have h1 : Finset.univ.filter (fun i ↦ indicatorVote s₁ i = 1) =
        Finset.univ.filter (fun i ↦ indicatorVote s₂ i = 1) := by
      rw [heq]
    simpa only [filter_indicatorVote_eq_one] using h1
  have hmeas : ∀ s ∈ F, MeasurableSet ({indicatorVote s} : Set (ι → ℕ)) := by
    intro s _
    have hpi : ({indicatorVote s} : Set (ι → ℕ)) =
        Set.pi Set.univ fun i ↦ {indicatorVote s i} := by
      ext v
      simp [funext_iff]
    rw [hpi]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  rw [retaliationProb_def, hevent_inter, hdecomp,
    measureReal_biUnion_finset hdisj (fun s hs ↦ hmeas s hs)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [lawGivenAttack_real_singleton_eq_poissonBinomialWeight p (indicatorVote_binary s),
    filter_indicatorVote_eq_one]

/-- Exact Poisson-binomial subset-weight expansion of `escalationRisk w q τ`. -/
theorem escalationRisk_eq_sum_poissonBinomialWeight
    (w : ι → ℝ) (q : ι → unitInterval) (τ : ℝ) :
    escalationRisk w q τ =
      ∑ s ∈ Finset.univ.filter (fun s : Finset ι ↦ τ ≤ ∑ i ∈ s, w i),
        (TauCeti.Probability.poissonBinomialWeight q s : ℝ) :=
  retaliationProb_eq_sum_poissonBinomialWeight w q τ

/-- With unit weights and integer threshold `k₀ : ℕ`, `retaliationProb` equals the upper tail of
`TauCeti.Probability.poissonBinomialMeasure p`. -/
theorem retaliationProb_const_one_eq_poissonBinomialMeasure
    (p : ι → unitInterval) (k₀ : ℕ) :
    retaliationProb (fun _ ↦ 1) p (k₀ : ℝ) =
      (TauCeti.Probability.poissonBinomialMeasure p).real {k | k₀ ≤ k} := by
  have hpre : {v : ι → ℕ | (k₀ : ℝ) ≤ weightedScore (fun _ ↦ 1) v} =
      (fun v : ι → ℕ ↦ ∑ i, v i) ⁻¹' {k : ℕ | k₀ ≤ k} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [weightedScore_const_one_eq_natCast]
    exact Nat.cast_le
  have hsum_meas : Measurable (fun v : ι → ℕ ↦ ∑ i, v i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  rw [retaliationProb_def, hpre, measureReal_def,
    ← Measure.map_apply hsum_meas MeasurableSet.of_discrete, lawGivenAttack_def,
    TauCeti.Probability.map_sum_pi_bernoulliMeasure, ← measureReal_def]

/-- With unit weights and integer threshold `k₀ : ℕ`, `escalationRisk` equals the upper tail of
`TauCeti.Probability.poissonBinomialMeasure q`. -/
theorem escalationRisk_const_one_eq_poissonBinomialMeasure
    (q : ι → unitInterval) (k₀ : ℕ) :
    escalationRisk (fun _ ↦ 1) q (k₀ : ℝ) =
      (TauCeti.Probability.poissonBinomialMeasure q).real {k | k₀ ≤ k} :=
  retaliationProb_const_one_eq_poissonBinomialMeasure q k₀

/-- Binomial example: with equal weights `1`, equal resolve probabilities `p₀`, and integer
threshold `k₀ : ℕ`, `retaliationProb` equals the binomial tail sum. -/
theorem retaliationProb_const_one (p₀ : unitInterval) (k₀ : ℕ) :
    retaliationProb (fun _ : ι ↦ 1) (fun _ ↦ p₀) (k₀ : ℝ) =
      ∑ k ∈ Finset.Icc k₀ (Fintype.card ι),
        ((Fintype.card ι).choose k : ℝ) * (p₀ : ℝ) ^ k * (1 - p₀) ^ (Fintype.card ι - k) := by
  rw [retaliationProb_const_one_eq_poissonBinomialMeasure,
    TauCeti.Probability.poissonBinomialMeasure_const,
    TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta,
    ← TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta]

/-- Binomial example in closed form: with equal weights `1`, equal resolve probabilities `p₀`,
and integer threshold `k₀ : ℕ`, `retaliationProb` equals
`TauCeti.regularizedIncompleteBeta k₀ ((Fintype.card ι : ℝ) - k₀ + 1) (p₀ : ℝ)`. -/
theorem retaliationProb_const_one_eq_regularizedIncompleteBeta
    (p₀ : unitInterval) (k₀ : ℕ) :
    retaliationProb (fun _ : ι ↦ 1) (fun _ ↦ p₀) (k₀ : ℝ) =
      TauCeti.regularizedIncompleteBeta k₀ ((Fintype.card ι : ℝ) - k₀ + 1) (p₀ : ℝ) := by
  rw [retaliationProb_const_one,
    TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta]

/-- Binomial example: with equal weights `1`, equal false-alarm probabilities `q₀`, and integer
threshold `k₀ : ℕ`, `escalationRisk` equals the binomial tail sum. -/
theorem escalationRisk_const_one (q₀ : unitInterval) (k₀ : ℕ) :
    escalationRisk (fun _ : ι ↦ 1) (fun _ ↦ q₀) (k₀ : ℝ) =
      ∑ k ∈ Finset.Icc k₀ (Fintype.card ι),
        ((Fintype.card ι).choose k : ℝ) * (q₀ : ℝ) ^ k * (1 - q₀) ^ (Fintype.card ι - k) :=
  retaliationProb_const_one q₀ k₀

/-- Binomial example in closed form: with equal weights `1`, equal false-alarm probabilities `q₀`,
and integer threshold `k₀ : ℕ`, `escalationRisk` equals
`TauCeti.regularizedIncompleteBeta k₀ ((Fintype.card ι : ℝ) - k₀ + 1) (q₀ : ℝ)`. -/
theorem escalationRisk_const_one_eq_regularizedIncompleteBeta
    (q₀ : unitInterval) (k₀ : ℕ) :
    escalationRisk (fun _ : ι ↦ 1) (fun _ ↦ q₀) (k₀ : ℝ) =
      TauCeti.regularizedIncompleteBeta k₀ ((Fintype.card ι : ℝ) - k₀ + 1) (q₀ : ℝ) :=
  retaliationProb_const_one_eq_regularizedIncompleteBeta q₀ k₀

/-- For nonnegative weights `w` and nonpositive threshold `τ ≤ 0`, `retaliationProb w p τ = 1`. -/
theorem retaliationProb_eq_one_of_nonpos {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (p : ι → unitInterval) {τ : ℝ} (hτ : τ ≤ 0) :
    retaliationProb w p τ = 1 := by
  rw [retaliationProb_def, measureReal_def]
  have hsub : {v : ι → ℕ | ∀ i, v i = 0 ∨ v i = 1} ⊆ {v : ι → ℕ | τ ≤ weightedScore w v} := by
    intro v _
    refine hτ.trans ?_
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (Nat.cast_nonneg _)
  have h1 : (1 : ℝ≥0∞) ≤ lawGivenAttack p {v | τ ≤ weightedScore w v} := by
    calc
      1 = lawGivenAttack p {v | ∀ i, v i = 0 ∨ v i = 1} := (lawGivenAttack_binary_support p).symm
      _ ≤ lawGivenAttack p {v | τ ≤ weightedScore w v} := measure_mono hsub
  have hEq : lawGivenAttack p {v | τ ≤ weightedScore w v} = 1 :=
    le_antisymm prob_le_one h1
  rw [hEq, ENNReal.toReal_one]

/-- For nonnegative weights `w` and nonpositive threshold `τ ≤ 0`, `escalationRisk w q τ = 1`. -/
theorem escalationRisk_eq_one_of_nonpos {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (q : ι → unitInterval) {τ : ℝ} (hτ : τ ≤ 0) :
    escalationRisk w q τ = 1 :=
  retaliationProb_eq_one_of_nonpos hw q hτ

/-- When threshold `τ` strictly exceeds `∑ i, max (w i) 0`, `retaliationProb w p τ = 0`. -/
theorem retaliationProb_eq_zero_of_sum_lt (w : ι → ℝ) (p : ι → unitInterval) {τ : ℝ}
    (hτ : ∑ i, max (w i) 0 < τ) :
    retaliationProb w p τ = 0 := by
  classical
  rw [retaliationProb_eq_sum_poissonBinomialWeight]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hsτ : τ ≤ ∑ i ∈ s, w i := (Finset.mem_filter.mp hs).2
  have hle : ∑ i ∈ s, w i ≤ ∑ i, max (w i) 0 := by
    calc
      ∑ i ∈ s, w i ≤ ∑ i ∈ s, max (w i) 0 := Finset.sum_le_sum fun i _ ↦ le_max_left _ _
      _ ≤ ∑ i, max (w i) 0 := Finset.sum_le_univ_sum_of_nonneg fun i ↦ le_max_right _ _
  exact absurd (hτ.trans_le (hsτ.trans hle)) (lt_irrefl _)

/-- When threshold `τ` strictly exceeds `∑ i, max (w i) 0`, `escalationRisk w q τ = 0`. -/
theorem escalationRisk_eq_zero_of_sum_lt (w : ι → ℝ) (q : ι → unitInterval) {τ : ℝ}
    (hτ : ∑ i, max (w i) 0 < τ) :
    escalationRisk w q τ = 0 :=
  retaliationProb_eq_zero_of_sum_lt w q hτ

end RetaliationProbabilities

/-! ### Costs, benefits, attack conditions, and equilibria -/

section AttackConditions

/-- Expected payoff to an aggressive adversary (`T = 1`) from attacking when the coalition's
retaliation probability is `R`, attack benefit is `B`, and retaliation cost is `C`. -/
def attackExpectedPayoff (R B C : ℝ) : ℝ :=
  (1 - R) * B - R * C

/-- Unfolding formula for `attackExpectedPayoff`. -/
theorem attackExpectedPayoff_def (R B C : ℝ) :
    attackExpectedPayoff R B C = (1 - R) * B - R * C :=
  rfl

/-- Deterrence threshold `B / (B + C)` separating attack from deterrence when `0 < B + C`. -/
def deterrenceThreshold (B C : ℝ) : ℝ :=
  B / (B + C)

/-- Unfolding formula for `deterrenceThreshold`. -/
theorem deterrenceThreshold_def (B C : ℝ) :
    deterrenceThreshold B C = B / (B + C) :=
  rfl

/-- When `0 < B + C`, the aggressive adversary obtains strictly positive expected payoff from
attacking iff `R < deterrenceThreshold B C`. -/
theorem attackExpectedPayoff_pos_iff {R B C : ℝ} (hBC : 0 < B + C) :
    0 < attackExpectedPayoff R B C ↔ R < deterrenceThreshold B C := by
  rw [attackExpectedPayoff_def, deterrenceThreshold_def, lt_div_iff₀ hBC]
  constructor <;> intro h <;> linarith

/-- When `0 < B + C`, the aggressive adversary is deterred (`attackExpectedPayoff R B C ≤ 0`) iff
`deterrenceThreshold B C ≤ R`. -/
theorem deterrence_of_ge_threshold {R B C : ℝ} (hBC : 0 < B + C) :
    attackExpectedPayoff R B C ≤ 0 ↔ deterrenceThreshold B C ≤ R := by
  rw [attackExpectedPayoff_def, deterrenceThreshold_def, div_le_iff₀ hBC]
  constructor <;> intro h <;> linarith

/-- Larger retaliation cost `C` reduces `attackExpectedPayoff R B C` whenever `0 ≤ R`. -/
theorem attackExpectedPayoff_anti_cost {R B C₁ C₂ : ℝ} (hR : 0 ≤ R) (hC : C₁ ≤ C₂) :
    attackExpectedPayoff R B C₂ ≤ attackExpectedPayoff R B C₁ := by
  rw [attackExpectedPayoff_def, attackExpectedPayoff_def]
  linarith [mul_le_mul_of_nonneg_left hC hR]

/-- Larger retaliation cost `C` reduces `deterrenceThreshold B C` when `0 ≤ B` and
`0 < B + C₁`. -/
theorem deterrenceThreshold_anti_cost {B C₁ C₂ : ℝ} (hB : 0 ≤ B)
    (hBC₁ : 0 < B + C₁) (hC : C₁ ≤ C₂) :
    deterrenceThreshold B C₂ ≤ deterrenceThreshold B C₁ := by
  rw [deterrenceThreshold_def, deterrenceThreshold_def]
  exact div_le_div_of_nonneg_left hB hBC₁ (by linarith)

/-- Strictly larger retaliation cost `C` strictly lowers `deterrenceThreshold B C` when `0 < B`
and `0 < B + C₁`. -/
theorem deterrenceThreshold_strictAnti_cost {B C₁ C₂ : ℝ} (hB : 0 < B)
    (hBC₁ : 0 < B + C₁) (hC : C₁ < C₂) :
    deterrenceThreshold B C₂ < deterrenceThreshold B C₁ := by
  rw [deterrenceThreshold_def, deterrenceThreshold_def]
  exact div_lt_div_of_pos_left hB hBC₁ (by linarith)

/-- Increasing the retaliation cost from `C₁` to `C₂` enlarges the deterrence interval
`{R | deterrenceThreshold B C ≤ R}`. -/
theorem deterrence_interval_mono_cost {B C₁ C₂ : ℝ} (hB : 0 ≤ B)
    (hBC₁ : 0 < B + C₁) (hC : C₁ ≤ C₂) :
    {R | deterrenceThreshold B C₁ ≤ R} ⊆ {R | deterrenceThreshold B C₂ ≤ R} :=
  fun _ hR ↦ (deterrenceThreshold_anti_cost hB hBC₁ hC).trans hR

/-- Expected payoff to an adversary of type `aggressive` (`true` for type `T = 1`, `false` for
type `T = 0`) choosing action `attack` (`true` for attack, `false` for peace), where type
`T = 0` incurs a strictly negative penalty `-c₀ < 0` if it attacks. -/
def adversaryPayoff (R B C c₀ : ℝ) (aggressive attack : Bool) : ℝ :=
  if attack then (if aggressive then attackExpectedPayoff R B C else -c₀) else 0

/-- Unfolding formula for `adversaryPayoff`. -/
theorem adversaryPayoff_def (R B C c₀ : ℝ) (aggressive attack : Bool) :
    adversaryPayoff R B C c₀ aggressive attack =
      if attack then (if aggressive then attackExpectedPayoff R B C else -c₀) else 0 :=
  rfl

/-- Best-response predicate for a single adversary type `aggressive` choosing action `a`. -/
def IsAdversaryBestResponse (R B C c₀ : ℝ) (aggressive a : Bool) : Prop :=
  ∀ a' : Bool,
    adversaryPayoff R B C c₀ aggressive a' ≤ adversaryPayoff R B C c₀ aggressive a

/-- Equilibrium strategy profile predicate in the collective deterrence game: each adversary type
`aggressive : Bool` plays a best response given retaliation probability `R`. -/
def IsDeterrenceEquilibrium (R B C c₀ : ℝ) (strat : Bool → Bool) : Prop :=
  ∀ aggressive : Bool, IsAdversaryBestResponse R B C c₀ aggressive (strat aggressive)

private lemma isAdversaryBestResponse_false_iff {R B C c₀ : ℝ} (hc₀ : 0 < c₀) (a : Bool) :
    IsAdversaryBestResponse R B C c₀ false a ↔ a = false := by
  constructor
  · intro ha
    cases a
    · rfl
    · have h0 := ha false
      simp only [adversaryPayoff_def, Bool.false_eq_true, ↓reduceIte] at h0
      linarith
  · rintro rfl a'
    cases a' <;> simp [adversaryPayoff_def, hc₀.le]

/-- When `R < deterrenceThreshold B C` (with `0 < B + C` and `0 < c₀`), the unique equilibrium
strategy profile is separating: type `T = 1` attacks (`strat true = true`) and type `T = 0`
does not (`strat false = false`). -/
theorem isDeterrenceEquilibrium_separating_iff {R B C c₀ : ℝ}
    (hBC : 0 < B + C) (hc₀ : 0 < c₀) (hR : R < deterrenceThreshold B C) (strat : Bool → Bool) :
    IsDeterrenceEquilibrium R B C c₀ strat ↔ strat = fun aggressive ↦ aggressive := by
  have hpos : 0 < attackExpectedPayoff R B C := (attackExpectedPayoff_pos_iff hBC).mpr hR
  constructor
  · intro heq
    funext aggressive
    cases aggressive
    · exact (isAdversaryBestResponse_false_iff hc₀ (strat false)).mp (heq false)
    · have ht := heq true
      cases hst : strat true
      · have hfail := ht true
        simp only [hst, adversaryPayoff_def, Bool.false_eq_true, ↓reduceIte] at hfail
        linarith
      · rfl
  · rintro rfl aggressive a'
    cases aggressive <;> cases a' <;> simp [adversaryPayoff_def, hpos.le, hc₀.le]

/-- When `R < deterrenceThreshold B C` (with `0 < B + C` and `0 < c₀`), any equilibrium strategy
profile separates the two adversary types (`strat true ≠ strat false`). -/
theorem isDeterrenceEquilibrium_separating_ne {R B C c₀ : ℝ}
    (hBC : 0 < B + C) (hc₀ : 0 < c₀) (hR : R < deterrenceThreshold B C)
    {strat : Bool → Bool} (heq : IsDeterrenceEquilibrium R B C c₀ strat) :
    strat true ≠ strat false := by
  rw [(isDeterrenceEquilibrium_separating_iff hBC hc₀ hR strat).mp heq]
  decide

/-- When `deterrenceThreshold B C < R` (with `0 < B + C` and `0 < c₀`), the unique equilibrium
strategy profile is pooling: neither type attacks (`strat = fun _ ↦ false`). -/
theorem isDeterrenceEquilibrium_pooling_iff {R B C c₀ : ℝ}
    (hBC : 0 < B + C) (hc₀ : 0 < c₀) (hR : deterrenceThreshold B C < R) (strat : Bool → Bool) :
    IsDeterrenceEquilibrium R B C c₀ strat ↔ strat = fun _ ↦ false := by
  have hneg : attackExpectedPayoff R B C < 0 := by
    rw [attackExpectedPayoff_def]
    rw [deterrenceThreshold_def, div_lt_iff₀ hBC] at hR
    linarith
  constructor
  · intro heq
    funext aggressive
    cases aggressive
    · exact (isAdversaryBestResponse_false_iff hc₀ (strat false)).mp (heq false)
    · have ht := heq true
      cases hst : strat true
      · rfl
      · have hfail := ht false
        simp only [hst, adversaryPayoff_def, Bool.false_eq_true, ↓reduceIte] at hfail
        linarith
  · rintro rfl aggressive a'
    cases aggressive <;> cases a' <;> simp [adversaryPayoff_def, hneg.le, hc₀.le]

/-- When `deterrenceThreshold B C < R` (with `0 < B + C` and `0 < c₀`), any equilibrium strategy
profile pools the two adversary types (`strat true = strat false`). -/
theorem isDeterrenceEquilibrium_pooling_eq {R B C c₀ : ℝ}
    (hBC : 0 < B + C) (hc₀ : 0 < c₀) (hR : deterrenceThreshold B C < R)
    {strat : Bool → Bool} (heq : IsDeterrenceEquilibrium R B C c₀ strat) :
    strat true = strat false := by
  rw [(isDeterrenceEquilibrium_pooling_iff hBC hc₀ hR strat).mp heq]

end AttackConditions

end

end

end Papers.arxiv_2604_08482
