module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fauss, H. Vincent Poor, and
   Abdelhak M. Zoubir, "The Nonparametric Kiefer--Weiss Problem", arXiv:2605.31465 (v1),
   https://arxiv.org/abs/2605.31465. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# The Nonparametric Kiefer–Weiss Problem: Sequential Policies, Sample Size, and Policy Combinators

This module formalizes the sequential policies, stopping-time distributions, sample-size
feasibility characterization, and trajectory/policy combinators of Michael Fauss, H. Vincent Poor,
and Abdelhak M. Zoubir, *The Nonparametric Kiefer–Weiss Problem* (`arXiv:2605.31465v1`,
Sections 2–4, Appendix A, Appendix E, and Appendix G), verified under standard Lean axioms.

For an arbitrary measurable observation space `X`, infinite observation trajectories live in
`ℕ → X` and probability laws on trajectories are probability measures `P : Measure (ℕ → X)`:

1. **Sequence prefixes and cost cap**: finite prefix restriction `seqPrefix` onto `Fin t → X` and
   the concave `1`-Lipschitz piecewise-linear cap `kwCap z = min 1 z` (`g(z) = \min\{1, z\}`),
   together with its expectation bound `kwCap_expectation_le`.
2. **Sequential policies**: randomized stopping policies `StoppingPolicy X` (`\psi_t`), randomized
   decision policies `DecisionPolicy X` (`\delta_t`), and joint `TestingPolicy X`
   (`(\psi, \delta)`).
3. **Survival probabilities, stopping-time mass, and expected sample size**: conditional survival
   probabilities `survivalProb` and finite-prefix survival `prefixSurvivalProb`, stopping-time
   probability mass `stopMass` (`\phi_t`) and `prefixStopMass`, conditional expected sample size
   `condExpectedSampleSize` (`\mathbb{E}_\psi[\tau(\mathbf{x})] \in [0, \infty]`), unconditional
   expected sample size `expectedSampleSize` (`\mathbb{E}_{\mathbf{P}, \psi}[T]`), Markov tail
   bounds, and `\mathbb{E}_\psi[\tau(\mathbf{x})] = \sum_{t=0}^\infty t \phi_t` whenever finite.
4. **Universal vs. pointwise sample-size feasibility**: equivalence between bounding expected
   sample size over all probability measures on `ℕ → X` (`feasibleStoppingPolicies`) and bounding
   conditional expected sample size pointwise on `ℕ → X` (`pointwiseFeasibleStoppingPolicies`),
   together with deterministic fixed-sample-size policies `fixedSampleStoppingPolicy`.
5. **Policy combinators**: trajectory prepend/shift (`consSeq`, `tailSeq`), shifted and prepended
   stopping policies (`shiftStoppingPolicy`, `consStoppingPolicy`), deterministic horizon
   truncation (`truncateStoppingPolicy`), and convex policy mixtures (`mixStoppingPolicy`).

## Main declarations

* `Papers.«arxiv-2605.31465».seqPrefix`, `Papers.«arxiv-2605.31465».kwCap`,
  `Papers.«arxiv-2605.31465».abs_kwCap_sub_kwCap_le`,
  `Papers.«arxiv-2605.31465».kwCap_expectation_le`: sequence prefix projection and cost cap
  `g(z) = \min\{1, z\}`.
* `Papers.«arxiv-2605.31465».StoppingPolicy`, `Papers.«arxiv-2605.31465».DecisionPolicy`,
  `Papers.«arxiv-2605.31465».TestingPolicy`: randomized sequential stopping, decision, and testing
  policies.
* `Papers.«arxiv-2605.31465».survivalProb`, `Papers.«arxiv-2605.31465».stopMass`,
  `Papers.«arxiv-2605.31465».condExpectedSampleSize`,
  `Papers.«arxiv-2605.31465».expectedSampleSize`: survival product, stopping-time mass `\phi_t`,
  and conditional/unconditional expected sample size in `ℝ≥0∞`.
* `Papers.«arxiv-2605.31465».feasibleStoppingPolicies`,
  `Papers.«arxiv-2605.31465».pointwiseFeasibleStoppingPolicies`,
  `Papers.«arxiv-2605.31465».feasibleStoppingPolicies_eq_pointwise`,
  `Papers.«arxiv-2605.31465».fixedSampleStoppingPolicy`: universal-to-pointwise feasibility
  equivalence and deterministic fixed-sample-size policies.
* `Papers.«arxiv-2605.31465».consSeq`, `Papers.«arxiv-2605.31465».tailSeq`,
  `Papers.«arxiv-2605.31465».shiftStoppingPolicy`, `Papers.«arxiv-2605.31465».consStoppingPolicy`,
  `Papers.«arxiv-2605.31465».truncateStoppingPolicy`,
  `Papers.«arxiv-2605.31465».mixStoppingPolicy`: trajectory shift/prepend, horizon truncation, and
  convex stopping-policy mixtures.

## Source correspondence

* Section 2 (`\label{sec:notation}`):
  - Prefix truncation `\mathbf{X}_t` and cost cap `g(z) = \min\{1, z\}`: `seqPrefix`, `kwCap`,
    `concaveOn_kwCap`, `abs_kwCap_sub_kwCap_le`, `lipschitzWith_kwCap`, `kwCap_expectation_le`.
  - `\label{eq:psi_t}`, `\label{eq:delta_t}`: `StoppingPolicy`, `DecisionPolicy`, `TestingPolicy`.
  - `\label{eq:phi_t}`, `\label{eq:tau}`: `survivalProb`, `stopMass`, `prefixSurvivalProb`,
    `prefixStopMass`, `condExpectedSampleSize`, `expectedSampleSize`,
    `condExpectedSampleSize_eq_tsum_mul_stopMass`, `toReal_condExpectedSampleSize_eq_tsum`.
* Section 3.1 (`\label{sec:problem}`) and Appendix A (`\label{apx:equivalence}`):
  - `\label{eq:stopping_policy_prob}`, `\label{eq:stopping_policy_pointwise}`,
    `\label{th:equivalence}`: `feasibleStoppingPolicies`, `pointwiseFeasibleStoppingPolicies`,
    `feasibleStoppingPolicies_eq_pointwise`, `mem_feasibleStoppingPolicies_iff`,
    `fixedSampleStoppingPolicy`.
* Section 4 (`\label{sec:test}`), Appendix E (`\label{apx:rho_k_recursive}`), and Appendix G
  (`\label{apx:rho_properties}`):
  - Shifted trajectories and one-step policy recursion: `consSeq`, `tailSeq`,
    `shiftStoppingPolicy`, `consStoppingPolicy`, `survivalProb_succ_eq_mul_shift`,
    `stopMass_succ_eq_mul_shift`, `condExpectedSampleSize_eq_mul_add_shift`,
    `truncateStoppingPolicy`.
  - `\label{eq:mixed_policy}`: `mixStoppingPolicy`, `survivalProb_mixStoppingPolicy`,
    `stopMass_mixStoppingPolicy`, `condExpectedSampleSize_mixStoppingPolicy`,
    `mixStoppingPolicy_mem_feasibleStoppingPolicies`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_31465

/-! ### 1. Sequence Prefix Truncation and Cost Cap `g(z) = min 1 z` -/

section PrefixAndCap

variable {X : Type*}

/-- Finite prefix `(x 0, ..., x (t - 1))` of length `t` of an observation sequence `x : ℕ → X`. -/
def seqPrefix (t : ℕ) (x : ℕ → X) : Fin t → X := fun i ↦ x i.1

/-- Definitional unfolding of `seqPrefix`. -/
theorem seqPrefix_def (t : ℕ) (x : ℕ → X) : seqPrefix t x = fun i : Fin t ↦ x i.1 := by
  rfl

@[simp, grind =]
theorem seqPrefix_apply (t : ℕ) (x : ℕ → X) (i : Fin t) : seqPrefix t x i = x i.1 := by rfl

@[simp]
theorem seqPrefix_zero_eq (x : ℕ → X) : seqPrefix 0 x = Fin.elim0 := Subsingleton.elim _ _

/-- Coordinate projection `seqPrefix t : (ℕ → X) → (Fin t → X)` is measurable. -/
@[fun_prop]
theorem measurable_seqPrefix [MeasurableSpace X] (t : ℕ) :
    Measurable (seqPrefix (X := X) t) :=
  Measurable.of_eval fun i : Fin t ↦ measurable_pi_apply i.1

/-- Piecewise-linear Kiefer–Weiss cost cap `kwCap z = min 1 z` (`g(z) = \min\{1, z\}`). -/
def kwCap (z : ℝ) : ℝ := min 1 z

/-- Definitional unfolding of `kwCap`. -/
theorem kwCap_def (z : ℝ) : kwCap z = min 1 z := by rfl

/-- For `z ≤ 1`, `kwCap z = z`. -/
theorem kwCap_of_le_one {z : ℝ} (hz : z ≤ 1) : kwCap z = z := min_eq_right hz

/-- For `1 ≤ z`, `kwCap z = 1`. -/
theorem kwCap_of_one_le {z : ℝ} (hz : 1 ≤ z) : kwCap z = 1 := min_eq_left hz

@[simp, grind =] theorem kwCap_zero : kwCap 0 = 0 := kwCap_of_le_one zero_le_one
@[simp, grind =] theorem kwCap_one : kwCap 1 = 1 := min_self 1

/-- Nonnegativity of `kwCap z` for `0 ≤ z`. -/
theorem kwCap_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ kwCap z := le_min zero_le_one hz

/-- Global upper bound `kwCap z ≤ 1`. -/
theorem kwCap_le_one (z : ℝ) : kwCap z ≤ 1 := min_le_left 1 z

/-- Global upper bound `kwCap z ≤ z`. -/
theorem kwCap_le_self (z : ℝ) : kwCap z ≤ z := min_le_right 1 z

/-- Monotonicity of `kwCap` on `ℝ`. -/
theorem monotone_kwCap : Monotone kwCap := fun _ _ h ↦ min_le_min_left 1 h

/-- Concavity of `kwCap` on `[0, ∞)`. -/
theorem concaveOn_kwCap : ConcaveOn ℝ (Set.Ici (0 : ℝ)) kwCap :=
  (concaveOn_const (1 : ℝ) (convex_Ici 0)).inf (LinearMap.id.concaveOn (convex_Ici 0))

/-- Non-expansiveness `|kwCap z₁ - kwCap z₂| ≤ |z₁ - z₂|` on `ℝ`. -/
theorem abs_kwCap_sub_kwCap_le (z₁ z₂ : ℝ) : |kwCap z₁ - kwCap z₂| ≤ |z₁ - z₂| := by
  rw [kwCap_def, kwCap_def]
  rcases le_total 1 z₁ with h₁ | h₁ <;> rcases le_total 1 z₂ with h₂ | h₂ <;>
    simp only [min_eq_left, min_eq_right, h₁, h₂] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (z₁ - z₂), neg_le_abs (z₁ - z₂)]

/-- `kwCap` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_kwCap : LipschitzWith 1 kwCap :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    simpa [Real.dist_eq] using abs_kwCap_sub_kwCap_le z₁ z₂

/-- Continuity of `kwCap` on `ℝ`. -/
@[fun_prop] theorem continuous_kwCap : Continuous kwCap := continuous_const.min continuous_id

/-- Measurability of `kwCap`. -/
@[fun_prop] theorem measurable_kwCap : Measurable kwCap := continuous_kwCap.measurable

/-- For any probability measure `μ`, integrable nonnegative `f : Ω → ℝ` with `∫ ω, f ω ∂μ ≤ 1`,
and `0 ≤ z`, we have `∫ ω, kwCap (z * f ω) ∂μ ≤ kwCap z`. -/
theorem kwCap_expectation_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (hf0 : ∀ ω, 0 ≤ f ω)
    (hf1 : ∫ ω, f ω ∂μ ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    ∫ ω, kwCap (z * f ω) ∂μ ≤ kwCap z := by
  have hint : Integrable (fun ω ↦ kwCap (z * f ω)) μ := by
    refine Integrable.of_mem_Icc 0 1 ?_
      (Filter.Eventually.of_forall fun ω ↦
        ⟨kwCap_nonneg (mul_nonneg hz (hf0 ω)), kwCap_le_one _⟩)
    exact (continuous_kwCap.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.const_mul z)).aemeasurable
  refine le_min ?_ ?_
  · exact (integral_mono hint (integrable_const 1) fun ω ↦ kwCap_le_one _).trans_eq (by simp)
  · calc
      ∫ ω, kwCap (z * f ω) ∂μ ≤ ∫ ω, z * f ω ∂μ :=
        integral_mono hint (hf.const_mul z) fun ω ↦ kwCap_le_self _
      _ = z * ∫ ω, f ω ∂μ := integral_const_mul z f
      _ ≤ z * 1 := mul_le_mul_of_nonneg_left hf1 hz
      _ = z := mul_one z

end PrefixAndCap

/-! ### 2. Sequential Stopping, Decision, and Testing Policies -/

section Policies

/-- A randomized sequential **stopping policy** `\psi = (\psi_t)_{t \ge 0}` on a measurable sample
space `X`: at each stage `t`, `\psi_t : (Fin t → X) → ℝ` is measurable with values in `[0, 1]`. -/
@[ext]
structure StoppingPolicy (X : Type*) [MeasurableSpace X] where
  /-- Stage-`t` conditional stopping probability `\psi_t(\mathbf{x}_t)`. -/
  prob : (t : ℕ) → (Fin t → X) → ℝ
  /-- Stagewise measurability of `prob t`. -/
  measurable_prob : ∀ t, Measurable (prob t)
  /-- Range constraint `prob t u ∈ [0, 1]`. -/
  prob_mem_Icc : ∀ t u, prob t u ∈ Set.Icc (0 : ℝ) 1

namespace StoppingPolicy

variable {X : Type*} [MeasurableSpace X] (ψ : StoppingPolicy X)

/-- Nonnegativity `0 ≤ ψ.prob t u`. -/
theorem prob_nonneg (t : ℕ) (u : Fin t → X) : 0 ≤ ψ.prob t u := (ψ.prob_mem_Icc t u).1

/-- Upper bound `ψ.prob t u ≤ 1`. -/
theorem prob_le_one (t : ℕ) (u : Fin t → X) : ψ.prob t u ≤ 1 := (ψ.prob_mem_Icc t u).2

/-- Nonnegativity `0 ≤ 1 - ψ.prob t u` of the continuation probability. -/
theorem one_sub_prob_nonneg (t : ℕ) (u : Fin t → X) : 0 ≤ 1 - ψ.prob t u :=
  sub_nonneg.mpr (ψ.prob_le_one t u)

/-- Upper bound `1 - ψ.prob t u ≤ 1` of the continuation probability. -/
theorem one_sub_prob_le_one (t : ℕ) (u : Fin t → X) : 1 - ψ.prob t u ≤ 1 :=
  sub_le_self 1 (ψ.prob_nonneg t u)

/-- Measurability of `x ↦ ψ.prob t (seqPrefix t x)` on trajectory space `ℕ → X`. -/
@[fun_prop]
theorem measurable_prob_seq (t : ℕ) :
    Measurable fun x : ℕ → X ↦ ψ.prob t (seqPrefix t x) :=
  (ψ.measurable_prob t).comp (measurable_seqPrefix t)

end StoppingPolicy

/-- A randomized sequential **decision policy** `\delta = (\delta_t)_{t \ge 0}` on a measurable
sample space `X`: at each stage `t`, `\delta_t : (Fin t → X) → ℝ` is measurable with values in
`[0, 1]`. -/
@[ext]
structure DecisionPolicy (X : Type*) [MeasurableSpace X] where
  /-- Stage-`t` conditional acceptance probability `\delta_t(\mathbf{x}_t)` for `\mathcal{H}_1`. -/
  decide : (t : ℕ) → (Fin t → X) → ℝ
  /-- Stagewise measurability of `decide t`. -/
  measurable_decide : ∀ t, Measurable (decide t)
  /-- Range constraint `decide t u ∈ [0, 1]`. -/
  decide_mem_Icc : ∀ t u, decide t u ∈ Set.Icc (0 : ℝ) 1

namespace DecisionPolicy

variable {X : Type*} [MeasurableSpace X] (δ : DecisionPolicy X)

/-- Nonnegativity `0 ≤ δ.decide t u`. -/
theorem decide_nonneg (t : ℕ) (u : Fin t → X) : 0 ≤ δ.decide t u := (δ.decide_mem_Icc t u).1

/-- Upper bound `δ.decide t u ≤ 1`. -/
theorem decide_le_one (t : ℕ) (u : Fin t → X) : δ.decide t u ≤ 1 := (δ.decide_mem_Icc t u).2

/-- Nonnegativity `0 ≤ 1 - δ.decide t u` of the `\mathcal{H}_0`-acceptance probability. -/
theorem one_sub_decide_nonneg (t : ℕ) (u : Fin t → X) : 0 ≤ 1 - δ.decide t u :=
  sub_nonneg.mpr (δ.decide_le_one t u)

/-- Upper bound `1 - δ.decide t u ≤ 1` of the `\mathcal{H}_0`-acceptance probability. -/
theorem one_sub_decide_le_one (t : ℕ) (u : Fin t → X) : 1 - δ.decide t u ≤ 1 :=
  sub_le_self 1 (δ.decide_nonneg t u)

/-- Measurability of `x ↦ δ.decide t (seqPrefix t x)` on trajectory space `ℕ → X`. -/
@[fun_prop]
theorem measurable_decide_seq (t : ℕ) :
    Measurable fun x : ℕ → X ↦ δ.decide t (seqPrefix t x) :=
  (δ.measurable_decide t).comp (measurable_seqPrefix t)

end DecisionPolicy

/-- A sequential **testing policy** `(\psi, \delta)` pairing a `StoppingPolicy X` with a
`DecisionPolicy X`. -/
@[ext]
structure TestingPolicy (X : Type*) [MeasurableSpace X] where
  /-- Sequential stopping rule `\psi`. -/
  stopping : StoppingPolicy X
  /-- Terminal decision rule `\delta`. -/
  decision : DecisionPolicy X

end Policies

/-! ### 3. Survival Probability, Stopping Mass `\phi_t`, and Expected Sample Size -/

section SurvivalAndSampleSize

variable {X : Type*} [MeasurableSpace X]

/-- Conditional survival probability `\prod_{n=0}^{t-1} (1 - \psi_n(\mathbf{x}_n))` that a
sequential test governed by `ψ` has not stopped strictly before time `t` along trajectory `x`. -/
def survivalProb (ψ : StoppingPolicy X) (t : ℕ) (x : ℕ → X) : ℝ :=
  ∏ n ∈ Finset.range t, (1 - ψ.prob n (seqPrefix n x))

/-- Definitional unfolding of `survivalProb`. -/
theorem survivalProb_def (ψ : StoppingPolicy X) (t : ℕ) (x : ℕ → X) :
    survivalProb ψ t x = ∏ n ∈ Finset.range t, (1 - ψ.prob n (seqPrefix n x)) := by
  rfl

@[simp, grind =]
theorem survivalProb_zero (ψ : StoppingPolicy X) (x : ℕ → X) : survivalProb ψ 0 x = 1 := by
  simp [survivalProb_def]

/-- One-step product recursion for `survivalProb`. -/
theorem survivalProb_succ (ψ : StoppingPolicy X) (t : ℕ) (x : ℕ → X) :
    survivalProb ψ (t + 1) x = survivalProb ψ t x * (1 - ψ.prob t (seqPrefix t x)) :=
  Finset.prod_range_succ _ t

/-- Nonnegativity `0 ≤ survivalProb ψ t x`. -/
theorem survivalProb_nonneg (ψ : StoppingPolicy X) (t : ℕ) (x : ℕ → X) :
    0 ≤ survivalProb ψ t x :=
  Finset.prod_nonneg fun n _ ↦ ψ.one_sub_prob_nonneg n (seqPrefix n x)

/-- Upper bound `survivalProb ψ t x ≤ 1`. -/
theorem survivalProb_le_one (ψ : StoppingPolicy X) (t : ℕ) (x : ℕ → X) :
    survivalProb ψ t x ≤ 1 :=
  Finset.prod_le_one₀ (fun n _ ↦ ψ.one_sub_prob_nonneg n (seqPrefix n x))
    (fun n _ ↦ ψ.one_sub_prob_le_one n (seqPrefix n x))

/-- `t ↦ survivalProb ψ t x` is antitone in `t : ℕ`. -/
theorem antitone_survivalProb (ψ : StoppingPolicy X) (x : ℕ → X) :
    Antitone (fun t ↦ survivalProb ψ t x) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [survivalProb_succ]
    exact mul_le_of_le_one_right (survivalProb_nonneg ψ t x)
      (ψ.one_sub_prob_le_one t (seqPrefix t x))

/-- Measurability of `x ↦ survivalProb ψ t x` on `ℕ → X`. -/
@[fun_prop]
theorem measurable_survivalProb (ψ : StoppingPolicy X) (t : ℕ) :
    Measurable (survivalProb ψ t) := by
  have h : survivalProb ψ t = fun x ↦ ∏ n ∈ Finset.range t, (1 - ψ.prob n (seqPrefix n x)) := rfl
  rw [h]
  exact Finset.measurable_prod (Finset.range t) fun n _ ↦
    measurable_const.sub (ψ.measurable_prob_seq n)

/-- Conditional stopping-time probability mass
`\phi_t(\mathbf{x}_t) = \psi_t(\mathbf{x}_t) \prod_{n=0}^{t-1} (1 - \psi_n(\mathbf{x}_n))`. -/
def stopMass (ψ : StoppingPolicy X) (t : ℕ) (x : ℕ → X) : ℝ :=
  ψ.prob t (seqPrefix t x) * survivalProb ψ t x

/-- Definitional unfolding of `stopMass`. -/
theorem stopMass_def (ψ : StoppingPolicy X) (t : ℕ) (x : ℕ → X) :
    stopMass ψ t x = ψ.prob t (seqPrefix t x) * survivalProb ψ t x := by
  rfl

@[simp, grind =]
theorem stopMass_zero (ψ : StoppingPolicy X) (x : ℕ → X) :
    stopMass ψ 0 x = ψ.prob 0 (seqPrefix 0 x) := by simp [stopMass_def]

/-- Nonnegativity `0 ≤ stopMass ψ t x`. -/
theorem stopMass_nonneg (ψ : StoppingPolicy X) (t : ℕ) (x : ℕ → X) :
    0 ≤ stopMass ψ t x :=
  mul_nonneg (ψ.prob_nonneg t (seqPrefix t x)) (survivalProb_nonneg ψ t x)

/-- Upper bound `stopMass ψ t x ≤ 1`. -/
theorem stopMass_le_one (ψ : StoppingPolicy X) (t : ℕ) (x : ℕ → X) :
    stopMass ψ t x ≤ 1 :=
  (mul_le_of_le_one_right (ψ.prob_nonneg t (seqPrefix t x)) (survivalProb_le_one ψ t x)).trans
    (ψ.prob_le_one t (seqPrefix t x))

/-- Measurability of `x ↦ stopMass ψ t x` on `ℕ → X`. -/
@[fun_prop]
theorem measurable_stopMass (ψ : StoppingPolicy X) (t : ℕ) :
    Measurable (stopMass ψ t) :=
  (ψ.measurable_prob_seq t).mul (measurable_survivalProb ψ t)

/-- Finite-prefix survival probability evaluated directly on `u : Fin t → X`. -/
def prefixSurvivalProb (ψ : StoppingPolicy X) (t : ℕ) (u : Fin t → X) : ℝ :=
  ∏ n : Fin t, (1 - ψ.prob n.1 (fun j : Fin n.1 ↦ u ⟨j.1, lt_trans j.2 n.2⟩))

/-- Definitional unfolding of `prefixSurvivalProb`. -/
theorem prefixSurvivalProb_def (ψ : StoppingPolicy X) (t : ℕ) (u : Fin t → X) :
    prefixSurvivalProb ψ t u =
      ∏ n : Fin t, (1 - ψ.prob n.1 (fun j : Fin n.1 ↦ u ⟨j.1, lt_trans j.2 n.2⟩)) := by
  rfl

@[simp, grind =]
theorem prefixSurvivalProb_seqPrefix (ψ : StoppingPolicy X) (t : ℕ) (x : ℕ → X) :
    prefixSurvivalProb ψ t (seqPrefix t x) = survivalProb ψ t x := by
  rw [prefixSurvivalProb_def, survivalProb_def, ← Fin.prod_univ_eq_prod_range]; rfl

/-- Nonnegativity `0 ≤ prefixSurvivalProb ψ t u`. -/
theorem prefixSurvivalProb_nonneg (ψ : StoppingPolicy X) (t : ℕ) (u : Fin t → X) :
    0 ≤ prefixSurvivalProb ψ t u :=
  Finset.prod_nonneg fun n _ ↦ ψ.one_sub_prob_nonneg n.1 _

/-- Upper bound `prefixSurvivalProb ψ t u ≤ 1`. -/
theorem prefixSurvivalProb_le_one (ψ : StoppingPolicy X) (t : ℕ) (u : Fin t → X) :
    prefixSurvivalProb ψ t u ≤ 1 :=
  Finset.prod_le_one₀ (fun n _ ↦ ψ.one_sub_prob_nonneg n.1 _)
    (fun n _ ↦ ψ.one_sub_prob_le_one n.1 _)

/-- Measurability of `prefixSurvivalProb ψ t : (Fin t → X) → ℝ`. -/
@[fun_prop]
theorem measurable_prefixSurvivalProb (ψ : StoppingPolicy X) (t : ℕ) :
    Measurable (prefixSurvivalProb ψ t) := by
  have h : prefixSurvivalProb ψ t = fun u ↦
      ∏ n : Fin t, (1 - ψ.prob n.1 (fun j : Fin n.1 ↦ u ⟨j.1, lt_trans j.2 n.2⟩)) := rfl
  rw [h]
  refine Finset.measurable_prod Finset.univ fun n _ ↦ measurable_const.sub ?_
  refine (ψ.measurable_prob n.1).comp ?_
  exact Measurable.of_eval fun j : Fin n.1 ↦
    measurable_pi_apply (⟨j.1, lt_trans j.2 n.2⟩ : Fin t)

/-- Finite-prefix stopping-time mass evaluated directly on `u : Fin t → X`. -/
def prefixStopMass (ψ : StoppingPolicy X) (t : ℕ) (u : Fin t → X) : ℝ :=
  ψ.prob t u * prefixSurvivalProb ψ t u

/-- Definitional unfolding of `prefixStopMass`. -/
theorem prefixStopMass_def (ψ : StoppingPolicy X) (t : ℕ) (u : Fin t → X) :
    prefixStopMass ψ t u = ψ.prob t u * prefixSurvivalProb ψ t u := by
  rfl

@[simp, grind =]
theorem prefixStopMass_seqPrefix (ψ : StoppingPolicy X) (t : ℕ) (x : ℕ → X) :
    prefixStopMass ψ t (seqPrefix t x) = stopMass ψ t x := by
  rw [prefixStopMass_def, prefixSurvivalProb_seqPrefix, stopMass_def]

/-- Nonnegativity `0 ≤ prefixStopMass ψ t u`. -/
theorem prefixStopMass_nonneg (ψ : StoppingPolicy X) (t : ℕ) (u : Fin t → X) :
    0 ≤ prefixStopMass ψ t u :=
  mul_nonneg (ψ.prob_nonneg t u) (prefixSurvivalProb_nonneg ψ t u)

/-- Upper bound `prefixStopMass ψ t u ≤ 1`. -/
theorem prefixStopMass_le_one (ψ : StoppingPolicy X) (t : ℕ) (u : Fin t → X) :
    prefixStopMass ψ t u ≤ 1 :=
  (mul_le_of_le_one_right (ψ.prob_nonneg t u) (prefixSurvivalProb_le_one ψ t u)).trans
    (ψ.prob_le_one t u)

/-- Measurability of `prefixStopMass ψ t : (Fin t → X) → ℝ`. -/
@[fun_prop]
theorem measurable_prefixStopMass (ψ : StoppingPolicy X) (t : ℕ) :
    Measurable (prefixStopMass ψ t) :=
  (ψ.measurable_prob t).mul (measurable_prefixSurvivalProb ψ t)

/-- Telescoping identity `survivalProb ψ t x - survivalProb ψ (t + 1) x = stopMass ψ t x`. -/
theorem survivalProb_sub_succ (ψ : StoppingPolicy X) (t : ℕ) (x : ℕ → X) :
    survivalProb ψ t x - survivalProb ψ (t + 1) x = stopMass ψ t x := by
  rw [survivalProb_succ, stopMass_def]; ring

/-- Exact finite-horizon telescoping identity `\sum_{n=0}^{N-1} \phi_n(\mathbf{x}_n) = 1 - S_N`. -/
theorem sum_stopMass_range (ψ : StoppingPolicy X) (N : ℕ) (x : ℕ → X) :
    ∑ n ∈ Finset.range N, stopMass ψ n x = 1 - survivalProb ψ N x := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, ← survivalProb_sub_succ]; ring

/-- Unconditional summability of `t ↦ stopMass ψ t x` along every trajectory `x`. -/
theorem summable_stopMass (ψ : StoppingPolicy X) (x : ℕ → X) :
    Summable (fun t ↦ stopMass ψ t x) :=
  summable_of_sum_range_le (c := 1) (fun t ↦ stopMass_nonneg ψ t x) fun N ↦ by
    rw [sum_stopMass_range]; exact sub_le_self 1 (survivalProb_nonneg ψ N x)

/-- Total stopping probability along any trajectory satisfies `\sum_{t=0}^\infty \phi_t \le 1`. -/
theorem tsum_stopMass_le_one (ψ : StoppingPolicy X) (x : ℕ → X) :
    ∑' t, stopMass ψ t x ≤ 1 :=
  (summable_stopMass ψ x).tsum_le_of_sum_range_le fun N ↦ by
    rw [sum_stopMass_range]; exact sub_le_self 1 (survivalProb_nonneg ψ N x)

/-- Whenever `survivalProb ψ N x → 0` as `N → ∞`, the stopping-time distribution sums to `1`. -/
theorem tsum_stopMass_eq_one {ψ : StoppingPolicy X} {x : ℕ → X}
    (hlim : Tendsto (fun N ↦ survivalProb ψ N x) atTop (𝓝 0)) :
    ∑' t, stopMass ψ t x = 1 := by
  refine HasSum.tsum_eq ?_
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun t ↦ stopMass_nonneg ψ t x)]
  simp_rw [sum_stopMass_range]
  simpa using tendsto_const_nhds.sub hlim

/-- Conditional expected sample size `\mathbb{E}_\psi[\tau(\mathbf{x})] \in [0, \infty]` given a
trajectory `x : ℕ → X`, defined via the tail-sum formula `\sum_{t=0}^\infty S_{t+1}(x)`. -/
noncomputable def condExpectedSampleSize (ψ : StoppingPolicy X) (x : ℕ → X) : ℝ≥0∞ :=
  ∑' t : ℕ, ENNReal.ofReal (survivalProb ψ (t + 1) x)

/-- Definitional unfolding of `condExpectedSampleSize`. -/
theorem condExpectedSampleSize_def (ψ : StoppingPolicy X) (x : ℕ → X) :
    condExpectedSampleSize ψ x = ∑' t : ℕ, ENNReal.ofReal (survivalProb ψ (t + 1) x) := by
  rfl

/-- Measurability of `condExpectedSampleSize ψ : (ℕ → X) → ℝ≥0∞`. -/
@[fun_prop]
theorem measurable_condExpectedSampleSize (ψ : StoppingPolicy X) :
    Measurable (condExpectedSampleSize ψ) := by
  have h : condExpectedSampleSize ψ =
      fun x ↦ ∑' t : ℕ, ENNReal.ofReal (survivalProb ψ (t + 1) x) := rfl
  rw [h]
  exact Measurable.tsum fun t ↦ (measurable_survivalProb ψ (t + 1)).ennreal_ofReal

/-- Unconditional expected sample size `\mathbb{E}_{\mathbf{P}, \psi}[T] \in [0, \infty]` under a
trajectory measure `P : Measure (ℕ → X)`. -/
noncomputable def expectedSampleSize (P : Measure (ℕ → X)) (ψ : StoppingPolicy X) : ℝ≥0∞ :=
  ∫⁻ x, condExpectedSampleSize ψ x ∂P

/-- Definitional unfolding of `expectedSampleSize`. -/
theorem expectedSampleSize_def (P : Measure (ℕ → X)) (ψ : StoppingPolicy X) :
    expectedSampleSize P ψ = ∫⁻ x, condExpectedSampleSize ψ x ∂P := by
  rfl

/-- Tonelli interchange expressing `expectedSampleSize P ψ` as `\sum_{t=0}^\infty \int S_{t+1}`. -/
theorem expectedSampleSize_eq_tsum_lintegral (P : Measure (ℕ → X)) (ψ : StoppingPolicy X) :
    expectedSampleSize P ψ =
      ∑' t : ℕ, ∫⁻ x, ENNReal.ofReal (survivalProb ψ (t + 1) x) ∂P :=
  lintegral_tsum fun t ↦ ((measurable_survivalProb ψ (t + 1)).ennreal_ofReal).aemeasurable

/-- Finite conditional expected sample size implies real summability of
`t ↦ survivalProb ψ (t + 1) x`. -/
theorem summable_survivalProb_succ_of_condExpectedSampleSize_ne_top {ψ : StoppingPolicy X}
    {x : ℕ → X} (hfin : condExpectedSampleSize ψ x ≠ ⊤) :
    Summable (fun t ↦ survivalProb ψ (t + 1) x) := by
  let g : ℕ → ℝ≥0 := fun t ↦ ⟨survivalProb ψ (t + 1) x, survivalProb_nonneg ψ (t + 1) x⟩
  have hg_eq : (∑' t : ℕ, (g t : ℝ≥0∞)) = condExpectedSampleSize ψ x := by
    rw [condExpectedSampleSize_def]
    refine tsum_congr fun t ↦ ?_
    rw [ENNReal.ofReal_eq_coe_nnreal (survivalProb_nonneg ψ (t + 1) x)]; rfl
  exact NNReal.summable_coe.mpr
    (ENNReal.tsum_coe_ne_top_iff_summable.mp (hg_eq.trans_ne hfin))

/-- Finite conditional expected sample size implies `survivalProb ψ N x → 0` as `N → ∞`. -/
theorem tendsto_survivalProb_zero_of_condExpectedSampleSize_ne_top {ψ : StoppingPolicy X}
    {x : ℕ → X} (hfin : condExpectedSampleSize ψ x ≠ ⊤) :
    Tendsto (fun N ↦ survivalProb ψ N x) atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat 1).mp
    (summable_survivalProb_succ_of_condExpectedSampleSize_ne_top hfin).tendsto_atTop_zero

/-- Finite conditional expected sample size implies `\sum_{t=0}^\infty \phi_t(\mathbf{x}_t) = 1`. -/
theorem tsum_stopMass_eq_one_of_condExpectedSampleSize_ne_top {ψ : StoppingPolicy X} {x : ℕ → X}
    (hfin : condExpectedSampleSize ψ x ≠ ⊤) :
    ∑' t, stopMass ψ t x = 1 :=
  tsum_stopMass_eq_one (tendsto_survivalProb_zero_of_condExpectedSampleSize_ne_top hfin)

/-- Markov tail inequality in `ℝ≥0∞`: `N * survivalProb ψ N x ≤ condExpectedSampleSize ψ x`. -/
theorem mul_survivalProb_le_condExpectedSampleSize (ψ : StoppingPolicy X) (x : ℕ → X) (N : ℕ) :
    (N : ℝ≥0∞) * ENNReal.ofReal (survivalProb ψ N x) ≤ condExpectedSampleSize ψ x := by
  calc
    (N : ℝ≥0∞) * ENNReal.ofReal (survivalProb ψ N x)
      = ∑ _t ∈ Finset.range N, ENNReal.ofReal (survivalProb ψ N x) := by simp
    _ ≤ ∑ t ∈ Finset.range N, ENNReal.ofReal (survivalProb ψ (t + 1) x) :=
        Finset.sum_le_sum fun t ht ↦ ENNReal.ofReal_le_ofReal
          (antitone_survivalProb ψ x (Nat.succ_le_of_lt (Finset.mem_range.mp ht)))
    _ ≤ condExpectedSampleSize ψ x := sum_le_tsum (Finset.range N)

/-- Real Markov tail bound: if `condExpectedSampleSize ψ x ≤ ENNReal.ofReal c` with `0 ≤ c` and
`1 ≤ N`, then `survivalProb ψ N x ≤ c / N`. -/
theorem survivalProb_le_div_of_condExpectedSampleSize_le {ψ : StoppingPolicy X} {x : ℕ → X}
    {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : 1 ≤ N)
    (hbound : condExpectedSampleSize ψ x ≤ ENNReal.ofReal c) :
    survivalProb ψ N x ≤ c / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [le_div_iff₀' hNpos]
  have hle : ENNReal.ofReal ((N : ℝ) * survivalProb ψ N x) ≤ ENNReal.ofReal c := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    exact (mul_survivalProb_le_condExpectedSampleSize ψ x N).trans hbound
  exact (ENNReal.ofReal_le_ofReal_iff hc).mp hle

private lemma sum_mul_stopMass_range_succ (ψ : StoppingPolicy X) (N : ℕ) (x : ℕ → X) :
    ∑ t ∈ Finset.range (N + 1), (t : ℝ) * stopMass ψ t x =
      (∑ t ∈ Finset.range N, survivalProb ψ (t + 1) x) -
        (N : ℝ) * survivalProb ψ (N + 1) x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun t ↦ survivalProb ψ (t + 1) x) N,
      ← survivalProb_sub_succ ψ (N + 1) x]
    push_cast; ring

private lemma tendsto_mul_survivalProb_succ_zero {ψ : StoppingPolicy X} {x : ℕ → X}
    (hfin : condExpectedSampleSize ψ x ≠ ⊤) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * survivalProb ψ (N + 1) x) atTop (𝓝 0) := by
  have hsum := summable_survivalProb_succ_of_condExpectedSampleSize_ne_top hfin
  have hanti := antitone_survivalProb ψ x
  have htail : Tendsto (fun M : ℕ ↦ ∑' k : ℕ, survivalProb ψ (k + M + 1) x) atTop (𝓝 0) := by
    simpa [add_assoc] using tendsto_sum_nat_add (fun t ↦ survivalProb ψ (t + 1) x)
  have hupper : Tendsto (fun N : ℕ ↦ 2 * ∑' k : ℕ, survivalProb ψ (k + N / 2 + 1) x)
      atTop (𝓝 0) := by
    simpa using (htail.comp (Nat.tendsto_div_const_atTop (by norm_num : 2 ≠ 0))).const_mul 2
  refine squeeze_zero (fun N ↦ mul_nonneg (Nat.cast_nonneg N) (survivalProb_nonneg ψ (N + 1) x))
    (fun N ↦ ?_) hupper
  let M := N / 2
  have hlen : N ≤ 2 * (N - M + 1) := by omega
  have hblock : ((N - M + 1 : ℕ) : ℝ) * survivalProb ψ (N + 1) x ≤
      ∑ k ∈ Finset.range (N - M + 1), survivalProb ψ (k + M + 1) x := by
    calc
      ((N - M + 1 : ℕ) : ℝ) * survivalProb ψ (N + 1) x
        = ∑ _k ∈ Finset.range (N - M + 1), survivalProb ψ (N + 1) x := by simp
      _ ≤ ∑ k ∈ Finset.range (N - M + 1), survivalProb ψ (k + M + 1) x :=
        Finset.sum_le_sum fun k hk ↦ hanti (by have := Finset.mem_range.mp hk; omega)
  have hsum_shift : Summable (fun k : ℕ ↦ survivalProb ψ (k + M + 1) x) := by
    simpa [add_assoc] using
      (summable_nat_add_iff M (f := fun t ↦ survivalProb ψ (t + 1) x)).mpr hsum
  have hfin_le : ∑ k ∈ Finset.range (N - M + 1), survivalProb ψ (k + M + 1) x ≤
      ∑' k : ℕ, survivalProb ψ (k + M + 1) x :=
    hsum_shift.sum_le_tsum (Finset.range (N - M + 1)) fun k _ ↦ survivalProb_nonneg ψ _ x
  calc
    (N : ℝ) * survivalProb ψ (N + 1) x
      ≤ (2 * ((N - M + 1 : ℕ) : ℝ)) * survivalProb ψ (N + 1) x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (survivalProb_nonneg ψ (N + 1) x)
    _ = 2 * (((N - M + 1 : ℕ) : ℝ) * survivalProb ψ (N + 1) x) := by ring
    _ ≤ 2 * ∑' k : ℕ, survivalProb ψ (k + M + 1) x :=
        mul_le_mul_of_nonneg_left (hblock.trans hfin_le) zero_le_two

/-- When `condExpectedSampleSize ψ x ≠ ⊤`, `(t : ℝ) * stopMass ψ t x` has real sum equal to
`(condExpectedSampleSize ψ x).toReal`. -/
theorem hasSum_mul_stopMass_of_condExpectedSampleSize_ne_top {ψ : StoppingPolicy X} {x : ℕ → X}
    (hfin : condExpectedSampleSize ψ x ≠ ⊤) :
    HasSum (fun t : ℕ ↦ (t : ℝ) * stopMass ψ t x) (condExpectedSampleSize ψ x).toReal := by
  have hsum_surv := summable_survivalProb_succ_of_condExpectedSampleSize_ne_top hfin
  have htoReal_eq : (condExpectedSampleSize ψ x).toReal = ∑' t : ℕ, survivalProb ψ (t + 1) x := by
    rw [condExpectedSampleSize_def,
      ← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ survivalProb_nonneg ψ (t + 1) x) hsum_surv,
      ENNReal.toReal_ofReal (tsum_nonneg fun t ↦ survivalProb_nonneg ψ (t + 1) x)]
  rw [htoReal_eq,
    hasSum_iff_tendsto_nat_of_nonneg fun t ↦ mul_nonneg (Nat.cast_nonneg t) (stopMass_nonneg ψ t x)]
  have hlim_succ : Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range (N + 1), (t : ℝ) * stopMass ψ t x)
      atTop (𝓝 (∑' t : ℕ, survivalProb ψ (t + 1) x)) := by
    simp_rw [sum_mul_stopMass_range_succ]
    simpa using hsum_surv.hasSum.tendsto_sum_nat.sub (tendsto_mul_survivalProb_succ_zero hfin)
  exact (tendsto_add_atTop_iff_nat 1).mp hlim_succ

/-- Real expectation formula `(condExpectedSampleSize ψ x).toReal = ∑' t, t * stopMass ψ t x`
whenever `condExpectedSampleSize ψ x ≠ ⊤`. -/
theorem toReal_condExpectedSampleSize_eq_tsum {ψ : StoppingPolicy X} {x : ℕ → X}
    (hfin : condExpectedSampleSize ψ x ≠ ⊤) :
    (condExpectedSampleSize ψ x).toReal = ∑' t : ℕ, (t : ℝ) * stopMass ψ t x :=
  (hasSum_mul_stopMass_of_condExpectedSampleSize_ne_top hfin).tsum_eq.symm

/-- Whenever `condExpectedSampleSize ψ x ≠ ⊤`, `condExpectedSampleSize ψ x` coincides in `ℝ≥0∞`
with `∑' t : ℕ, (t : ℝ≥0∞) * ENNReal.ofReal (stopMass ψ t x)`. -/
theorem condExpectedSampleSize_eq_tsum_mul_stopMass {ψ : StoppingPolicy X} {x : ℕ → X}
    (hfin : condExpectedSampleSize ψ x ≠ ⊤) :
    condExpectedSampleSize ψ x =
      ∑' t : ℕ, (t : ℝ≥0∞) * ENNReal.ofReal (stopMass ψ t x) := by
  have hhas := hasSum_mul_stopMass_of_condExpectedSampleSize_ne_top hfin
  rw [← ENNReal.ofReal_toReal hfin, hhas.tsum_eq.symm,
    ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg (Nat.cast_nonneg t) (stopMass_nonneg ψ t x))
      hhas.summable]
  refine tsum_congr fun t ↦ ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg t), ENNReal.ofReal_natCast]

end SurvivalAndSampleSize

/-! ### 4. Feasible Policy Set `\mathcal{I}_c^\infty` and Universal–Pointwise Equivalence -/

section Feasibility

/-- Set `\mathcal{I}_c^\infty` of stopping policies whose unconditional expected sample size is at
most `c` under **every** probability measure `P` on `ℕ → X`. -/
def feasibleStoppingPolicies (X : Type*) [MeasurableSpace X] (c : ℝ) : Set (StoppingPolicy X) :=
  {ψ | ∀ (P : Measure (ℕ → X)), IsProbabilityMeasure P →
    expectedSampleSize P ψ ≤ ENNReal.ofReal c}

/-- Definitional unfolding of `feasibleStoppingPolicies`. -/
theorem feasibleStoppingPolicies_def (X : Type*) [MeasurableSpace X] (c : ℝ) :
    feasibleStoppingPolicies X c =
      {ψ | ∀ (P : Measure (ℕ → X)), IsProbabilityMeasure P →
        expectedSampleSize P ψ ≤ ENNReal.ofReal c} := by
  rfl

/-- Pointwise feasible stopping policy set: policies whose conditional expected sample size is
bounded by `c` along every sequence `x : ℕ → X`. -/
def pointwiseFeasibleStoppingPolicies (X : Type*) [MeasurableSpace X] (c : ℝ) :
    Set (StoppingPolicy X) :=
  {ψ | ∀ x : ℕ → X, condExpectedSampleSize ψ x ≤ ENNReal.ofReal c}

/-- Definitional unfolding of `pointwiseFeasibleStoppingPolicies`. -/
theorem pointwiseFeasibleStoppingPolicies_def (X : Type*) [MeasurableSpace X] (c : ℝ) :
    pointwiseFeasibleStoppingPolicies X c =
      {ψ | ∀ x : ℕ → X, condExpectedSampleSize ψ x ≤ ENNReal.ofReal c} := by
  rfl

/-- Deterministic **fixed-sample-size stopping policy** stopping with probability `1` at all times
`t ≥ N` and continuing with probability `1` at all times `t < N`. -/
def fixedSampleStoppingPolicy (X : Type*) [MeasurableSpace X] (N : ℕ) : StoppingPolicy X where
  prob t _ := if N ≤ t then 1 else 0
  measurable_prob _ := measurable_const
  prob_mem_Icc t _ := by split_ifs <;> simp

variable {X : Type*} [MeasurableSpace X]

@[simp, grind =]
theorem mem_pointwiseFeasibleStoppingPolicies_iff {c : ℝ} {ψ : StoppingPolicy X} :
    ψ ∈ pointwiseFeasibleStoppingPolicies X c ↔
      ∀ x : ℕ → X, condExpectedSampleSize ψ x ≤ ENNReal.ofReal c := Iff.rfl

/-- Equivalence of the universal probability-measure sample-size constraint and the pointwise
trajectory sample-size constraint. -/
theorem feasibleStoppingPolicies_eq_pointwise (c : ℝ) :
    feasibleStoppingPolicies X c = pointwiseFeasibleStoppingPolicies X c := by
  ext ψ
  refine ⟨fun h x ↦ ?_, fun h P hP ↦ ?_⟩
  · have hdir := h (Measure.dirac x) Measure.dirac.isProbabilityMeasure
    rwa [expectedSampleSize_def,
      lintegral_dirac' x (measurable_condExpectedSampleSize ψ)] at hdir
  · rw [expectedSampleSize_def]
    exact (lintegral_mono h).trans_eq (by simp)

@[simp, grind =]
theorem mem_feasibleStoppingPolicies_iff {c : ℝ} {ψ : StoppingPolicy X} :
    ψ ∈ feasibleStoppingPolicies X c ↔
      ∀ x : ℕ → X, condExpectedSampleSize ψ x ≤ ENNReal.ofReal c := by
  rw [feasibleStoppingPolicies_eq_pointwise, mem_pointwiseFeasibleStoppingPolicies_iff]

/-- Every policy in `feasibleStoppingPolicies X c` has finite conditional expected sample size on
every trajectory `x`. -/
theorem condExpectedSampleSize_ne_top_of_mem_feasibleStoppingPolicies {c : ℝ}
    {ψ : StoppingPolicy X} (hψ : ψ ∈ feasibleStoppingPolicies X c) (x : ℕ → X) :
    condExpectedSampleSize ψ x ≠ ⊤ :=
  ((mem_feasibleStoppingPolicies_iff.mp hψ x).trans_lt ENNReal.ofReal_lt_top).ne

/-- Every policy in `feasibleStoppingPolicies X c` terminates with conditional probability `1`
along every trajectory `x`. -/
theorem tsum_stopMass_eq_one_of_mem_feasibleStoppingPolicies {c : ℝ} {ψ : StoppingPolicy X}
    (hψ : ψ ∈ feasibleStoppingPolicies X c) (x : ℕ → X) :
    ∑' t, stopMass ψ t x = 1 :=
  tsum_stopMass_eq_one_of_condExpectedSampleSize_ne_top
    (condExpectedSampleSize_ne_top_of_mem_feasibleStoppingPolicies hψ x)

/-- Monotonicity of `feasibleStoppingPolicies X c` in the sample budget `c`. -/
theorem feasibleStoppingPolicies_mono {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    feasibleStoppingPolicies X c₁ ⊆ feasibleStoppingPolicies X c₂ := fun ψ hψ ↦ by
  rw [mem_feasibleStoppingPolicies_iff] at hψ ⊢
  exact fun x ↦ (hψ x).trans (ENNReal.ofReal_le_ofReal hc)

@[simp, grind =]
theorem fixedSampleStoppingPolicy_prob (N t : ℕ) (u : Fin t → X) :
    (fixedSampleStoppingPolicy X N).prob t u = if N ≤ t then 1 else 0 := by
  rfl

/-- Survival probability of `fixedSampleStoppingPolicy X N` equals `1` for `t ≤ N` and `0` for
`N < t`. -/
theorem survivalProb_fixedSampleStoppingPolicy (N t : ℕ) (x : ℕ → X) :
    survivalProb (fixedSampleStoppingPolicy X N) t x = if t ≤ N then 1 else 0 := by
  split_ifs with ht
  · rw [survivalProb_def]
    refine Finset.prod_eq_one fun n hn ↦ ?_
    have hnN : ¬ N ≤ n := not_le.mpr (lt_of_lt_of_le (Finset.mem_range.mp hn) ht)
    simp [hnN]
  · rw [survivalProb_def]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (not_le.mp ht)) (by simp)

/-- Stopping-time probability mass of `fixedSampleStoppingPolicy X N` is concentrated at `t = N`. -/
theorem stopMass_fixedSampleStoppingPolicy (N t : ℕ) (x : ℕ → X) :
    stopMass (fixedSampleStoppingPolicy X N) t x = if t = N then 1 else 0 := by
  rw [stopMass_def, fixedSampleStoppingPolicy_prob, survivalProb_fixedSampleStoppingPolicy]
  by_cases h1 : N ≤ t
  · by_cases h2 : t ≤ N
    · simp [le_antisymm h2 h1]
    · have hne : t ≠ N := by omega
      simp [h1, h2, hne]
  · have hne : t ≠ N := by omega
    simp [h1, hne]

/-- Conditional expected sample size of `fixedSampleStoppingPolicy X N` is identically `N`. -/
@[simp, grind =]
theorem condExpectedSampleSize_fixedSampleStoppingPolicy (N : ℕ) (x : ℕ → X) :
    condExpectedSampleSize (fixedSampleStoppingPolicy X N) x = N := by
  rw [condExpectedSampleSize_def, tsum_eq_sum (s := Finset.range N)]
  · calc
      ∑ t ∈ Finset.range N,
          ENNReal.ofReal (survivalProb (fixedSampleStoppingPolicy X N) (t + 1) x)
        = ∑ _t ∈ Finset.range N, (1 : ℝ≥0∞) :=
          Finset.sum_congr rfl fun t ht ↦ by
            have hle : t + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
            simp [survivalProb_fixedSampleStoppingPolicy, hle]
      _ = N := by simp
  · intro t ht
    have hgt : ¬ t + 1 ≤ N := by
      have hge := Nat.le_of_not_lt (Finset.mem_range.not.mp ht)
      omega
    simp [survivalProb_fixedSampleStoppingPolicy, hgt]

/-- `fixedSampleStoppingPolicy X N` belongs to `feasibleStoppingPolicies X c` whenever
`(N : ℝ) ≤ c`. -/
theorem fixedSampleStoppingPolicy_mem_feasibleStoppingPolicies {N : ℕ} {c : ℝ}
    (hNc : (N : ℝ) ≤ c) :
    fixedSampleStoppingPolicy X N ∈ feasibleStoppingPolicies X c := by
  rw [mem_feasibleStoppingPolicies_iff]
  intro x
  rw [condExpectedSampleSize_fixedSampleStoppingPolicy, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hNc

/-- For every `c ≥ 0`, `feasibleStoppingPolicies X c` is nonempty (witnessed by `N = 0`). -/
theorem nonempty_feasibleStoppingPolicies {c : ℝ} (hc : 0 ≤ c) :
    (feasibleStoppingPolicies X c).Nonempty :=
  ⟨fixedSampleStoppingPolicy X 0,
    fixedSampleStoppingPolicy_mem_feasibleStoppingPolicies (by simpa using hc)⟩

end Feasibility

/-! ### 5. Trajectory Shift/Prepend, Truncation, and Convex Policy Mixtures -/

section PolicyCombinators

/-- Prepend an initial observation `x₀` to an infinite trajectory `x : ℕ → X`. -/
def consSeq {X : Type*} (x₀ : X) (x : ℕ → X) : ℕ → X := fun n ↦ Nat.casesOn n x₀ x

/-- Definitional unfolding of `consSeq`. -/
theorem consSeq_def {X : Type*} (x₀ : X) (x : ℕ → X) :
    consSeq x₀ x = fun n ↦ Nat.casesOn n x₀ x := by
  rfl

@[simp, grind =]
theorem consSeq_zero {X : Type*} (x₀ : X) (x : ℕ → X) : consSeq x₀ x 0 = x₀ := by rfl

@[simp, grind =]
theorem consSeq_succ {X : Type*} (x₀ : X) (x : ℕ → X) (t : ℕ) :
    consSeq x₀ x (t + 1) = x t := by
  rfl

/-- Joint measurability of `(x₀, x) ↦ consSeq x₀ x`. -/
@[fun_prop]
theorem measurable_consSeq_uncurry {X : Type*} [MeasurableSpace X] :
    Measurable (fun p : X × (ℕ → X) ↦ consSeq p.1 p.2) :=
  Measurable.of_eval fun n ↦ by
    cases n with
    | zero => exact measurable_fst
    | succ t => exact (measurable_pi_apply t).comp measurable_snd

/-- Shift an infinite trajectory `x : ℕ → X` forward by one step: `tailSeq x t = x (t + 1)`. -/
def tailSeq {X : Type*} (x : ℕ → X) : ℕ → X := fun t ↦ x (t + 1)

/-- Definitional unfolding of `tailSeq`. -/
theorem tailSeq_def {X : Type*} (x : ℕ → X) : tailSeq x = fun t ↦ x (t + 1) := by rfl

@[simp, grind =]
theorem tailSeq_apply {X : Type*} (x : ℕ → X) (t : ℕ) : tailSeq x t = x (t + 1) := by rfl

@[simp, grind =]
theorem tailSeq_consSeq {X : Type*} (x₀ : X) (x : ℕ → X) : tailSeq (consSeq x₀ x) = x := by rfl

@[simp]
theorem consSeq_head_tailSeq {X : Type*} (x : ℕ → X) : consSeq (x 0) (tailSeq x) = x := by
  ext n; cases n <;> rfl

/-- Measurability of `tailSeq : (ℕ → X) → (ℕ → X)`. -/
@[fun_prop]
theorem measurable_tailSeq {X : Type*} [MeasurableSpace X] :
    Measurable (tailSeq (X := X)) :=
  Measurable.of_eval fun t ↦ measurable_pi_apply (t + 1)

/-- Prefix of length `t + 1` decomposes as `Fin.cons (x 0) (seqPrefix t (tailSeq x))`. -/
theorem seqPrefix_succ_eq_cons {X : Type*} (t : ℕ) (x : ℕ → X) :
    seqPrefix (t + 1) x = Fin.cons (x 0) (seqPrefix t (tailSeq x)) := by
  ext i; exact Fin.cases rfl (fun _ ↦ rfl) i

variable {X : Type*} [MeasurableSpace X]

/-- Shifted stopping policy conditioned on first observation `x₀`: at stage `t` on `u : Fin t → X`,
evaluates `ψ.prob (t + 1) (Fin.cons x₀ u)`. -/
def shiftStoppingPolicy (ψ : StoppingPolicy X) (x₀ : X) : StoppingPolicy X where
  prob t u := ψ.prob (t + 1) (Fin.cons x₀ u)
  measurable_prob t := (ψ.measurable_prob (t + 1)).comp
    (Measurable.of_eval fun i ↦ Fin.cases measurable_const (fun j ↦ measurable_pi_apply j) i)
  prob_mem_Icc t u := ψ.prob_mem_Icc (t + 1) (Fin.cons x₀ u)

@[simp, grind =]
theorem shiftStoppingPolicy_prob (ψ : StoppingPolicy X) (x₀ : X) (t : ℕ) (u : Fin t → X) :
    (shiftStoppingPolicy ψ x₀).prob t u = ψ.prob (t + 1) (Fin.cons x₀ u) := by
  rfl

/-- Assemble a stopping policy from initial stopping probability `η ∈ [0, 1]` and a measurable
family of continuation stopping policies `Φ : X → StoppingPolicy X`. -/
def consStoppingPolicy (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (Φ : X → StoppingPolicy X)
    (hΦ : ∀ t, Measurable (fun u : Fin (t + 1) → X ↦ (Φ (u 0)).prob t (Fin.tail u))) :
    StoppingPolicy X where
  prob t := Nat.casesOn t (fun _ ↦ η) (fun n u ↦ (Φ (u 0)).prob n (Fin.tail u))
  measurable_prob t := by cases t with | zero => exact measurable_const | succ n => exact hΦ n
  prob_mem_Icc t u := by
    cases t with | zero => exact hη | succ n => exact (Φ (u 0)).prob_mem_Icc n (Fin.tail u)

@[simp, grind =]
theorem consStoppingPolicy_prob_zero (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (Φ : X → StoppingPolicy X)
    (hΦ : ∀ t, Measurable (fun u : Fin (t + 1) → X ↦ (Φ (u 0)).prob t (Fin.tail u)))
    (u : Fin 0 → X) :
    (consStoppingPolicy η hη Φ hΦ).prob 0 u = η := by
  rfl

@[simp, grind =]
theorem consStoppingPolicy_prob_succ (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (Φ : X → StoppingPolicy X)
    (hΦ : ∀ t, Measurable (fun u : Fin (t + 1) → X ↦ (Φ (u 0)).prob t (Fin.tail u)))
    (t : ℕ) (u : Fin (t + 1) → X) :
    (consStoppingPolicy η hη Φ hΦ).prob (t + 1) u = (Φ (u 0)).prob t (Fin.tail u) := by
  rfl

@[simp]
theorem shiftStoppingPolicy_consStoppingPolicy (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (Φ : X → StoppingPolicy X)
    (hΦ : ∀ t, Measurable (fun u : Fin (t + 1) → X ↦ (Φ (u 0)).prob t (Fin.tail u))) (x₀ : X) :
    shiftStoppingPolicy (consStoppingPolicy η hη Φ hΦ) x₀ = Φ x₀ := by
  ext t u; simp

/-- One-step shift identity for `survivalProb`. -/
theorem survivalProb_succ_eq_mul_shift (ψ : StoppingPolicy X) (t : ℕ) (x : ℕ → X) :
    survivalProb ψ (t + 1) x =
      (1 - ψ.prob 0 (seqPrefix 0 x)) *
        survivalProb (shiftStoppingPolicy ψ (x 0)) t (tailSeq x) := by
  rw [survivalProb_def, Finset.prod_range_succ', mul_comm, survivalProb_def]
  congr 1
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [seqPrefix_succ_eq_cons, ← shiftStoppingPolicy_prob]

/-- One-step shift identity for `stopMass`. -/
theorem stopMass_succ_eq_mul_shift (ψ : StoppingPolicy X) (t : ℕ) (x : ℕ → X) :
    stopMass ψ (t + 1) x =
      (1 - ψ.prob 0 (seqPrefix 0 x)) *
        stopMass (shiftStoppingPolicy ψ (x 0)) t (tailSeq x) := by
  rw [stopMass_def, survivalProb_succ_eq_mul_shift, seqPrefix_succ_eq_cons,
    ← shiftStoppingPolicy_prob, stopMass_def]
  ring

/-- One-step shift recursion for `condExpectedSampleSize`. -/
theorem condExpectedSampleSize_eq_mul_add_shift (ψ : StoppingPolicy X) (x : ℕ → X) :
    condExpectedSampleSize ψ x =
      ENNReal.ofReal (1 - ψ.prob 0 (seqPrefix 0 x)) *
        (1 + condExpectedSampleSize (shiftStoppingPolicy ψ (x 0)) (tailSeq x)) := by
  have h1 : 0 ≤ 1 - ψ.prob 0 (seqPrefix 0 x) := ψ.one_sub_prob_nonneg 0 (seqPrefix 0 x)
  rw [condExpectedSampleSize_def, tsum_eq_zero_add' CompleteLattice.summable]
  have h0 : survivalProb ψ (0 + 1) x = 1 - ψ.prob 0 (seqPrefix 0 x) := by
    rw [zero_add, survivalProb_succ_eq_mul_shift, survivalProb_zero, mul_one]
  have hterm : ∀ t : ℕ, ENNReal.ofReal (survivalProb ψ (t + 1 + 1) x) =
      ENNReal.ofReal (1 - ψ.prob 0 (seqPrefix 0 x)) *
        ENNReal.ofReal (survivalProb (shiftStoppingPolicy ψ (x 0)) (t + 1) (tailSeq x)) :=
    fun t ↦ by rw [survivalProb_succ_eq_mul_shift, ENNReal.ofReal_mul h1]
  rw [h0, tsum_congr hterm, ENNReal.tsum_mul_left, ← condExpectedSampleSize_def, mul_add, mul_one]

/-- Horizon-`K` truncated stopping policy forcing stopping with probability `1` for all `t ≥ K`. -/
def truncateStoppingPolicy (ψ : StoppingPolicy X) (K : ℕ) : StoppingPolicy X where
  prob t u := if K ≤ t then 1 else ψ.prob t u
  measurable_prob t := by
    by_cases hKt : K ≤ t
    · simp [hKt, measurable_const]
    · simp [hKt, ψ.measurable_prob t]
  prob_mem_Icc t u := by
    by_cases hKt : K ≤ t
    · simp [hKt]
    · simp [hKt, ψ.prob_mem_Icc t u]

@[simp, grind =]
theorem truncateStoppingPolicy_prob (ψ : StoppingPolicy X) (K t : ℕ) (u : Fin t → X) :
    (truncateStoppingPolicy ψ K).prob t u = if K ≤ t then 1 else ψ.prob t u := by
  rfl

/-- Survival probability of `truncateStoppingPolicy ψ K` agrees with `ψ` up to `K` and vanishes
for `K < t`. -/
theorem survivalProb_truncateStoppingPolicy (ψ : StoppingPolicy X) (K t : ℕ) (x : ℕ → X) :
    survivalProb (truncateStoppingPolicy ψ K) t x =
      if t ≤ K then survivalProb ψ t x else 0 := by
  split_ifs with ht
  · simp only [survivalProb_def]
    refine Finset.prod_congr rfl fun n hn ↦ ?_
    have hnK : ¬ K ≤ n := not_le.mpr (lt_of_lt_of_le (Finset.mem_range.mp hn) ht)
    simp [hnK]
  · rw [survivalProb_def]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (not_le.mp ht)) (by simp)

/-- Stopping-time mass of `truncateStoppingPolicy ψ K` agrees with `ψ` before `K`, places the
remaining survival mass `survivalProb ψ K x` at `t = K`, and vanishes after `K`. -/
theorem stopMass_truncateStoppingPolicy (ψ : StoppingPolicy X) (K t : ℕ) (x : ℕ → X) :
    stopMass (truncateStoppingPolicy ψ K) t x =
      if t < K then stopMass ψ t x else if t = K then survivalProb ψ K x else 0 := by
  rw [stopMass_def, truncateStoppingPolicy_prob, survivalProb_truncateStoppingPolicy]
  rcases lt_trichotomy t K with hlt | rfl | hgt
  · have hle : t ≤ K := hlt.le
    have hnle : ¬ K ≤ t := not_le.mpr hlt
    simp [hlt, hle, hnle, stopMass_def]
  · simp
  · have hnlt : ¬ K < t → False := fun h ↦ h hgt
    have hnle : ¬ t ≤ K := not_le.mpr hgt
    have hne : t ≠ K := hgt.ne'
    simp [not_lt.mpr hgt.le, hnle, hne]

/-- Conditional expected sample size of `truncateStoppingPolicy ψ K` is at most that of `ψ`. -/
theorem condExpectedSampleSize_truncateStoppingPolicy_le (ψ : StoppingPolicy X) (K : ℕ)
    (x : ℕ → X) :
    condExpectedSampleSize (truncateStoppingPolicy ψ K) x ≤ condExpectedSampleSize ψ x := by
  rw [condExpectedSampleSize_def, condExpectedSampleSize_def]
  refine tsum_le_tsum fun t ↦ ENNReal.ofReal_le_ofReal ?_
  rw [survivalProb_truncateStoppingPolicy]
  split_ifs with ht
  · exact le_rfl
  · exact survivalProb_nonneg ψ (t + 1) x

/-- Truncating any feasible policy in `feasibleStoppingPolicies X c` preserves feasibility. -/
theorem truncateStoppingPolicy_mem_feasibleStoppingPolicies {ψ : StoppingPolicy X} {c : ℝ}
    (hψ : ψ ∈ feasibleStoppingPolicies X c) (K : ℕ) :
    truncateStoppingPolicy ψ K ∈ feasibleStoppingPolicies X c := by
  rw [mem_feasibleStoppingPolicies_iff] at hψ ⊢
  exact fun x ↦ (condExpectedSampleSize_truncateStoppingPolicy_le ψ K x).trans (hψ x)

/-- Convex mixture of two stopping policies `ψ₁` and `ψ₂` with weight `γ ∈ [0, 1]`, inducing exact
convex combinations of survival probabilities and stopping-time distributions. -/
noncomputable def mixStoppingPolicy (ψ₁ ψ₂ : StoppingPolicy X) (γ : ℝ)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) : StoppingPolicy X where
  prob t u :=
    let denom := γ * prefixSurvivalProb ψ₁ t u + (1 - γ) * prefixSurvivalProb ψ₂ t u
    if denom = 0 then 1
    else (γ * prefixSurvivalProb ψ₁ t u * ψ₁.prob t u +
      (1 - γ) * prefixSurvivalProb ψ₂ t u * ψ₂.prob t u) / denom
  measurable_prob t := by
    let denom : (Fin t → X) → ℝ := fun u ↦
      γ * prefixSurvivalProb ψ₁ t u + (1 - γ) * prefixSurvivalProb ψ₂ t u
    let num : (Fin t → X) → ℝ := fun u ↦
      γ * prefixSurvivalProb ψ₁ t u * ψ₁.prob t u +
        (1 - γ) * prefixSurvivalProb ψ₂ t u * ψ₂.prob t u
    have hdenom : Measurable denom :=
      (measurable_const.mul (measurable_prefixSurvivalProb ψ₁ t)).add
        (measurable_const.mul (measurable_prefixSurvivalProb ψ₂ t))
    have hnum : Measurable num :=
      ((measurable_const.mul (measurable_prefixSurvivalProb ψ₁ t)).mul (ψ₁.measurable_prob t)).add
        ((measurable_const.mul (measurable_prefixSurvivalProb ψ₂ t)).mul (ψ₂.measurable_prob t))
    exact Measurable.ite (measurableSet_eq_fun hdenom measurable_const)
      measurable_const (hnum.div hdenom)
  prob_mem_Icc t u := by
    have h1g : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
    have hS₁ : 0 ≤ prefixSurvivalProb ψ₁ t u := prefixSurvivalProb_nonneg ψ₁ t u
    have hS₂ : 0 ≤ prefixSurvivalProb ψ₂ t u := prefixSurvivalProb_nonneg ψ₂ t u
    dsimp only
    split_ifs with h0
    · simp
    · have hpos : 0 < γ * prefixSurvivalProb ψ₁ t u + (1 - γ) * prefixSurvivalProb ψ₂ t u :=
        lt_of_le_of_ne (add_nonneg (mul_nonneg hγ.1 hS₁) (mul_nonneg h1g hS₂)) (Ne.symm h0)
      refine ⟨div_nonneg (add_nonneg (mul_nonneg (mul_nonneg hγ.1 hS₁) (ψ₁.prob_nonneg t u))
        (mul_nonneg (mul_nonneg h1g hS₂) (ψ₂.prob_nonneg t u))) hpos.le, (div_le_one hpos).mpr ?_⟩
      exact add_le_add
        (mul_le_of_le_one_right (mul_nonneg hγ.1 hS₁) (ψ₁.prob_le_one t u))
        (mul_le_of_le_one_right (mul_nonneg h1g hS₂) (ψ₂.prob_le_one t u))

/-- Stagewise stopping probability formula for `mixStoppingPolicy`. -/
theorem mixStoppingPolicy_prob (ψ₁ ψ₂ : StoppingPolicy X) (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (t : ℕ) (u : Fin t → X) :
    (mixStoppingPolicy ψ₁ ψ₂ γ hγ).prob t u =
      let denom := γ * prefixSurvivalProb ψ₁ t u + (1 - γ) * prefixSurvivalProb ψ₂ t u
      if denom = 0 then 1
      else (γ * prefixSurvivalProb ψ₁ t u * ψ₁.prob t u +
        (1 - γ) * prefixSurvivalProb ψ₂ t u * ψ₂.prob t u) / denom := by
  rfl

/-- Exact convex-combination identity for `survivalProb` under `mixStoppingPolicy`. -/
theorem survivalProb_mixStoppingPolicy (ψ₁ ψ₂ : StoppingPolicy X) (γ : ℝ)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (x : ℕ → X) :
    survivalProb (mixStoppingPolicy ψ₁ ψ₂ γ hγ) t x =
      γ * survivalProb ψ₁ t x + (1 - γ) * survivalProb ψ₂ t x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [survivalProb_succ, ih, mixStoppingPolicy_prob]
    simp only [prefixSurvivalProb_seqPrefix, survivalProb_succ]
    set d := γ * survivalProb ψ₁ t x + (1 - γ) * survivalProb ψ₂ t x
    by_cases hd : d = 0
    · have h1g : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
      have hterm₁ : γ * survivalProb ψ₁ t x = 0 :=
        le_antisymm (by linarith [mul_nonneg h1g (survivalProb_nonneg ψ₂ t x)])
          (mul_nonneg hγ.1 (survivalProb_nonneg ψ₁ t x))
      have hterm₂ : (1 - γ) * survivalProb ψ₂ t x = 0 := by linarith
      calc
        d * (1 - if d = 0 then 1 else _) = 0 := by simp [hd]
        _ = (γ * survivalProb ψ₁ t x) * (1 - ψ₁.prob t (seqPrefix t x)) +
              ((1 - γ) * survivalProb ψ₂ t x) * (1 - ψ₂.prob t (seqPrefix t x)) := by
              rw [hterm₁, hterm₂]; ring
        _ = _ := by ring
    · simp only [hd, ↓reduceIte]
      have hcancel : d * (1 - (γ * survivalProb ψ₁ t x * ψ₁.prob t (seqPrefix t x) +
          (1 - γ) * survivalProb ψ₂ t x * ψ₂.prob t (seqPrefix t x)) / d) =
          d - (γ * survivalProb ψ₁ t x * ψ₁.prob t (seqPrefix t x) +
            (1 - γ) * survivalProb ψ₂ t x * ψ₂.prob t (seqPrefix t x)) := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hd]
      rw [hcancel]
      dsimp only [d]; ring

/-- Exact convex-combination identity for `stopMass` under `mixStoppingPolicy`. -/
theorem stopMass_mixStoppingPolicy (ψ₁ ψ₂ : StoppingPolicy X) (γ : ℝ)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (x : ℕ → X) :
    stopMass (mixStoppingPolicy ψ₁ ψ₂ γ hγ) t x =
      γ * stopMass ψ₁ t x + (1 - γ) * stopMass ψ₂ t x := by
  simp only [← survivalProb_sub_succ, survivalProb_mixStoppingPolicy]
  ring

/-- Exact convex-combination identity for `condExpectedSampleSize` under `mixStoppingPolicy`. -/
theorem condExpectedSampleSize_mixStoppingPolicy (ψ₁ ψ₂ : StoppingPolicy X) (γ : ℝ)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : ℕ → X) :
    condExpectedSampleSize (mixStoppingPolicy ψ₁ ψ₂ γ hγ) x =
      ENNReal.ofReal γ * condExpectedSampleSize ψ₁ x +
        ENNReal.ofReal (1 - γ) * condExpectedSampleSize ψ₂ x := by
  have h1g : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
  simp only [condExpectedSampleSize_def, survivalProb_mixStoppingPolicy]
  have hcongr : ∀ t : ℕ,
      ENNReal.ofReal (γ * survivalProb ψ₁ (t + 1) x + (1 - γ) * survivalProb ψ₂ (t + 1) x) =
        ENNReal.ofReal γ * ENNReal.ofReal (survivalProb ψ₁ (t + 1) x) +
          ENNReal.ofReal (1 - γ) * ENNReal.ofReal (survivalProb ψ₂ (t + 1) x) := fun t ↦ by
    rw [ENNReal.ofReal_add (mul_nonneg hγ.1 (survivalProb_nonneg ψ₁ (t + 1) x))
      (mul_nonneg h1g (survivalProb_nonneg ψ₂ (t + 1) x)),
      ENNReal.ofReal_mul hγ.1, ENNReal.ofReal_mul h1g]
  simp_rw [hcongr, tsum_add, ENNReal.tsum_mul_left]

/-- Convex combination of budgets for `mixStoppingPolicy`: if `ψ₁ ∈ feasibleStoppingPolicies X c₁`
and `ψ₂ ∈ feasibleStoppingPolicies X c₂` with `0 ≤ c₁` and `0 ≤ c₂`, then
`mixStoppingPolicy ψ₁ ψ₂ γ hγ ∈ feasibleStoppingPolicies X (γ * c₁ + (1 - γ) * c₂)`. -/
theorem mixStoppingPolicy_mem_feasibleStoppingPolicies {ψ₁ ψ₂ : StoppingPolicy X} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (h₁ : ψ₁ ∈ feasibleStoppingPolicies X c₁)
    (h₂ : ψ₂ ∈ feasibleStoppingPolicies X c₂) (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    mixStoppingPolicy ψ₁ ψ₂ γ hγ ∈ feasibleStoppingPolicies X (γ * c₁ + (1 - γ) * c₂) := by
  have h1g : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
  rw [mem_feasibleStoppingPolicies_iff] at h₁ h₂ ⊢
  intro x
  rw [condExpectedSampleSize_mixStoppingPolicy,
    ENNReal.ofReal_add (mul_nonneg hγ.1 hc₁) (mul_nonneg h1g hc₂),
    ENNReal.ofReal_mul hγ.1, ENNReal.ofReal_mul h1g]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁ x) zero_le)
    (mul_le_mul_of_nonneg_left (h₂ x) zero_le)

end PolicyCombinators

end Papers.arxiv_2605_31465
