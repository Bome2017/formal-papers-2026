module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fauss, H. Vincent Poor, and
   Abdelhak M. Zoubir, "The Nonparametric Kiefer--Weiss Problem", arXiv:2605.31465 (v1),
   https://arxiv.org/abs/2605.31465. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_31465.LimitedRandomness
public import Papers.arxiv_2605_31465.ExamplesModels

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Nonparametric Kiefer–Weiss Problem: Optimal Limited-Randomness Policy (Theorem 4.4)

This module formalizes Section 4.1 Theorem 4.4 (`\label{th:optimal_stopping_k}`,
`\label{eq:cont_condition}`, `\label{eq:b_opt_k}`, `\label{eq:stopping_rule_k}`) of Michael Fauss,
H. Vincent Poor, and Abdelhak M. Zoubir, *The Nonparametric Kiefer–Weiss Problem*
(`arXiv:2605.31465v1`), including source discrepancies on the literal statement of Theorem 4.4
and the sharp repaired policy construction and optimality proof under standard Lean axioms.

## Main declarations

* `contCondition`: continuation condition `\eqref{eq:cont_condition}` characterizing when
  deterministic continuation is optimal for `1 ≤ c` and `1 ≤ k`.
* `literalOptBudgetLimited`, `literalFiniteRandStepProb`, `literalZeroRandPolicy`,
  `not_mem_finiteRandStoppingPolicies_literal_of_Ioo`,
  `literalFiniteRandPolicy_not_mem_finiteRandStoppingPolicies_bernoulli`:
  literal `\eqref{eq:b_opt_k}`–`\eqref{eq:stopping_rule_k}` and proof that the literal `k = 0`
  rule violates sample-size feasibility for `0 < c < 1`, both abstractly and on the concrete
  Bernoulli(`1/3` vs `2/3`) example at `(z, c, k) = (1, 1/2, 0)`.
* `optBudgetGain`: Borel-measurable smallest-maximizer selector attaining `supRandGain` on
  `[0, ∞) × [1, ∞)`.
* `limitedRandStepProb`, `limitedRandStepState`, `limitedRandState`, `limitedRandPolicy`:
  repaired Markov limited-randomness stopping policy matching Theorem 4.4.
* `limitedRandPolicy_mem_finiteRandStoppingPolicies`,
  `condExpectedSampleSize_limitedRandPolicy_eq_of_pos`, `stoppingCost_limitedRandPolicy`,
  `isMinOn_stoppingCost_limitedRandPolicy`: repaired Theorem 4.4 establishing feasibility,
  sample-budget equalization (`k ≥ 1`), and exact optimality in `finiteRandStoppingPolicies`.

## Formalization notes

Theorem 4.4 (`manuscript.tex`, lines 293–318) contains three discrepancies corrected here:
1. At `k = 0`, `\eqref{eq:b_opt_k}` sets `b_0^*(z, c) = c`, which for `0 < c < 1` forces
   `\psi_{0,0}^* = 1 - c/c = 0` (continuing with certainty and violating
   `\mathbb{E}[\tau] \le c`), and for `c = 0` produces `0/0`. The sharp deterministic rule stops
   immediately (`\psi = 1`) when `c < 1` and continues (`\psi = 0`) when `c ≥ 1`.
2. In `\eqref{eq:b_opt_k}` (`manuscript.tex:307`), `\argmax_{b \ge 1} r_{k-1}(z, b)` omits the
   lower bound `b ≥ c` when `c ≥ 1`; maximizing over `b ≥ \max\{1, c\}` is required so that
   `1 - c / b ∈ [0, 1]`.
3. In the state update (`manuscript.tex:298`), `k_{t-1}` is a subscript typo for `k_{t+1}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_31465

/-! ### 1. Continuation Condition (`\label{eq:cont_condition}`) -/

section ContinuationCondition

variable {X : Type*} [MeasurableSpace X]

/-- Continuation condition `\eqref{eq:cont_condition}` comparing immediate deterministic
continuation against optimal single-step randomization for `1 ≤ k` and `1 ≤ c`. -/
noncomputable def contCondition (P₀ P₁ : Measure X) (z c : ℝ) (k : ℕ) : Prop :=
  ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (c - 1) k ∂P₀ ≤
    kwCap z - c * supRandGain P₀ P₁ (k - 1) z c

/-- Definitional equality for `contCondition`. -/
theorem contCondition_def (P₀ P₁ : Measure X) (z c : ℝ) (k : ℕ) :
    contCondition P₀ P₁ z c k =
      (∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (c - 1) k ∂P₀ ≤
        kwCap z - c * supRandGain P₀ P₁ (k - 1) z c) := by rfl

/-- Characterization of `contCondition`. -/
theorem contCondition_iff (P₀ P₁ : Measure X) (z c : ℝ) (k : ℕ) :
    contCondition P₀ P₁ z c k ↔
      ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (c - 1) k ∂P₀ ≤
        kwCap z - c * supRandGain P₀ P₁ (k - 1) z c := Iff.rfl

@[simp, grind =]
theorem contCondition_succ (P₀ P₁ : Measure X) (z c : ℝ) (m : ℕ) :
    contCondition P₀ P₁ z c (m + 1) ↔
      ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (c - 1) (m + 1) ∂P₀ ≤
        kwCap z - c * supRandGain P₀ P₁ m z c := by
  rw [contCondition_iff, Nat.add_sub_cancel]

/-- When `1 ≤ c` and `contCondition P₀ P₁ z c (m + 1)` holds, `finiteRandStoppingCost` attains
the deterministic-continuation branch of Lemma 4.3. -/
theorem finiteRandStoppingCost_succ_eq_integral_of_contCondition {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z)
    (hc : 1 ≤ c) {m : ℕ} (hcont : contCondition P₀ P₁ z c (m + 1)) :
    finiteRandStoppingCost P₀ P₁ z c (m + 1) =
      ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (c - 1) (m + 1) ∂P₀ := by
  rw [finiteRandStoppingCost_succ_one_le hP hz hc m,
    min_eq_left ((contCondition_succ P₀ P₁ z c m).mp hcont)]

/-- When `1 ≤ c` and `contCondition P₀ P₁ z c (m + 1)` fails, `finiteRandStoppingCost` attains
the randomized-continuation branch of Lemma 4.3. -/
theorem finiteRandStoppingCost_succ_eq_sub_of_not_contCondition {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z)
    (hc : 1 ≤ c) {m : ℕ} (hcont : ¬contCondition P₀ P₁ z c (m + 1)) :
    finiteRandStoppingCost P₀ P₁ z c (m + 1) = kwCap z - c * supRandGain P₀ P₁ m z c := by
  rw [contCondition_succ] at hcont
  rw [finiteRandStoppingCost_succ_one_le hP hz hc m, min_eq_right (le_of_not_ge hcont)]

end ContinuationCondition

/-! ### 2. Literal Theorem 4.4 Counterexample (Source Erratum) -/

section LiteralTheorem44Counterexample

/-- Literal continuation budget `\eqref{eq:b_opt_k}` from Theorem 4.4 of the source manuscript
(`manuscript.tex:305-309`), setting `b_0^*(z, c) = c` at `k = 0` and maximizing over `b ≥ 1`
otherwise. -/
noncomputable def literalOptBudgetLimited {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (z c : ℝ) (k : ℕ) : ℝ :=
  let _ := Classical.propDecidable
  if k = 0 ∨ (1 ≤ c ∧ contCondition P₀ P₁ z c k) then c
  else Classical.epsilon (fun b ↦
    1 ≤ b ∧ randGain P₀ P₁ (k - 1) z b = supRandGain P₀ P₁ (k - 1) z 1)

/-- Definitional unfolding of `literalOptBudgetLimited`. -/
theorem literalOptBudgetLimited_def {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (z c : ℝ) (k : ℕ) :
    literalOptBudgetLimited P₀ P₁ z c k =
      let _ := Classical.propDecidable
      if k = 0 ∨ (1 ≤ c ∧ contCondition P₀ P₁ z c k) then c
      else Classical.epsilon (fun b ↦
        1 ≤ b ∧ randGain P₀ P₁ (k - 1) z b = supRandGain P₀ P₁ (k - 1) z 1) := by rfl

@[simp, grind =]
theorem literalOptBudgetLimited_zero {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (z c : ℝ) :
    literalOptBudgetLimited P₀ P₁ z c 0 = c := by
  rw [literalOptBudgetLimited_def]; dsimp only
  exact ite_eq_left_of_eq_true _ _ (eq_true (Or.inl rfl))

/-- Literal stopping probability `\eqref{eq:stopping_rule_k}` from Theorem 4.4. -/
noncomputable def literalFiniteRandStepProb {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (z c : ℝ) (k : ℕ) : ℝ :=
  1 - c / literalOptBudgetLimited P₀ P₁ z c k

/-- Definitional unfolding of `literalFiniteRandStepProb`. -/
theorem literalFiniteRandStepProb_def {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (z c : ℝ) (k : ℕ) :
    literalFiniteRandStepProb P₀ P₁ z c k =
      1 - c / literalOptBudgetLimited P₀ P₁ z c k := by rfl

/-- At `k = 0` and `c ≠ 0`, the literal formula `\eqref{eq:stopping_rule_k}` yields `0`
(deterministic continuation). -/
theorem literalFiniteRandStepProb_zero_of_ne_zero {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (z : ℝ) {c : ℝ} (hc : c ≠ 0) :
    literalFiniteRandStepProb P₀ P₁ z c 0 = 0 := by
  rw [literalFiniteRandStepProb_def, literalOptBudgetLimited_zero, div_self hc, sub_self]

/-- **Source Erratum (general impossibility at `k = 0`, `0 < c < 1`)**: on any nonempty
sample space `X`, any stopping policy whose stage-`0` stopping probability matches the literal
Theorem 4.4 formula `1 - c / b_0^*(z, c) = 1 - c / c = 0` fails sample-size feasibility
(`ψ ∉ feasibleStoppingPolicies X c`, hence `ψ ∉ finiteRandStoppingPolicies X c 0`). -/
theorem not_mem_finiteRandStoppingPolicies_literal_of_Ioo {X : Type*} [MeasurableSpace X]
    [Nonempty X] (P₀ P₁ : Measure X) (z : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {ψ : StoppingPolicy X}
    (hψ : ψ.prob 0 Fin.elim0 = literalFiniteRandStepProb P₀ P₁ z c 0) :
    ψ ∉ finiteRandStoppingPolicies X c 0 := by
  intro hmem
  have hfeas := (mem_finiteRandStoppingPolicies_iff.mp hmem).1
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hprob0 : ψ.prob 0 Fin.elim0 = 0 := by
    rwa [literalFiniteRandStepProb_zero_of_ne_zero P₀ P₁ z hc0.ne'] at hψ
  have hsurv1 : survivalProb ψ 1 (fun _ ↦ x₀) = 1 := by
    rw [survivalProb_succ, survivalProb_zero, one_mul, seqPrefix_zero_eq, hprob0, sub_zero]
  let f : ℕ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (survivalProb ψ (t + 1) (fun _ ↦ x₀))
  have h1_le : (1 : ℝ≥0∞) ≤ condExpectedSampleSize ψ (fun _ ↦ x₀) := by
    rw [condExpectedSampleSize_def]
    calc (1 : ℝ≥0∞) = f 0 := by dsimp only [f]; rw [zero_add, hsurv1]; simp
      _ ≤ ∑' t : ℕ, f t := le_tsum f 0
  have hle_c : (1 : ℝ≥0∞) ≤ ENNReal.ofReal c :=
    h1_le.trans (mem_feasibleStoppingPolicies_iff.mp hfeas _)
  rw [← ENNReal.ofReal_one] at hle_c
  exact absurd ((ENNReal.ofReal_le_ofReal_iff hc0.le).mp hle_c) (not_le.mpr hc1)

/-- Explicit `StoppingPolicy Bool` implementing the literal Theorem 4.4 recursion at `k = 0`
(`b_0^*(z, c) = c`, `c_{t+1} = c_t - 1`, `k_{t+1} = 0`, and `\psi_{0,t}^* = 1 - c_t / c_t`
guarded at `c_t = 0`). -/
noncomputable def literalZeroRandPolicy (c₀ : ℝ) : StoppingPolicy Bool where
  prob t _ := if c₀ - (t : ℝ) = 0 then 1 else 1 - (c₀ - (t : ℝ)) / (c₀ - (t : ℝ))
  measurable_prob _ := measurable_const
  prob_mem_Icc t _ := by split_ifs with h <;> simp [h]

@[simp, grind =]
theorem literalZeroRandPolicy_prob (c₀ : ℝ) (t : ℕ) (u : Fin t → Bool) :
    (literalZeroRandPolicy c₀).prob t u =
      if c₀ - (t : ℝ) = 0 then 1 else 1 - (c₀ - (t : ℝ)) / (c₀ - (t : ℝ)) := by rfl

/-- **Source Erratum (concrete Bernoulli counterexample)**: the Bernoulli(`1/3` vs `2/3`)
model satisfies all standing Section 2 assumptions, `literalZeroRandPolicy (1 / 2)` matches the
literal `\eqref{eq:b_opt_k}`–`\eqref{eq:stopping_rule_k}` recursion along every stage and
trajectory at `(z, c, k) = (1, 1/2, 0)`, its conditional expected sample size satisfies
`1 ≤ condExpectedSampleSize`, and it fails `finiteRandStoppingPolicies Bool (1 / 2) 0`. -/
theorem literalFiniteRandPolicy_not_mem_finiteRandStoppingPolicies_bernoulli :
    (IsProbabilityMeasure bernoulliThirdMeasure ∧
      IsProbabilityMeasure bernoulliTwoThirdsMeasure ∧
      bernoulliTwoThirdsMeasure ≪ bernoulliThirdMeasure ∧
      0 < klDiv bernoulliThirdMeasure bernoulliTwoThirdsMeasure ∧
      klDiv bernoulliThirdMeasure bernoulliTwoThirdsMeasure ≠ ⊤) ∧
    (∀ (t : ℕ) (x : ℕ → Bool),
      (literalZeroRandPolicy (1 / 2)).prob t (seqPrefix t x) =
        literalFiniteRandStepProb bernoulliThirdMeasure bernoulliTwoThirdsMeasure
          (1 * seqLR bernoulliThirdMeasure bernoulliTwoThirdsMeasure t x)
          (1 / 2 - (t : ℝ)) 0) ∧
    ((1 : ℝ≥0∞) ≤ condExpectedSampleSize (literalZeroRandPolicy (1 / 2)) (fun _ ↦ true)) ∧
    literalZeroRandPolicy (1 / 2) ∉ finiteRandStoppingPolicies Bool (1 / 2) 0 := by
  have hne : ∀ t : ℕ, (1 / 2 : ℝ) - (t : ℝ) ≠ 0 := fun t h ↦ by
    have ht : (2 : ℝ) * t = 1 := by linarith
    have htNat : 2 * t = 1 := by exact_mod_cast ht
    omega
  have hprob0 : (literalZeroRandPolicy (1 / 2)).prob 0 Fin.elim0 =
      literalFiniteRandStepProb bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 (1 / 2) 0 := by
    rw [literalZeroRandPolicy_prob, ite_eq_right_of_eq_false _ _ (eq_false (hne 0)),
      literalFiniteRandStepProb_def, literalOptBudgetLimited_zero]; norm_num
  have hsurv : ∀ t : ℕ, survivalProb (literalZeroRandPolicy (1 / 2)) t (fun _ ↦ true) = 1 := by
    intro t; induction t with
    | zero => exact survivalProb_zero _ _
    | succ t ih =>
      rw [survivalProb_succ, ih, one_mul, literalZeroRandPolicy_prob,
        ite_eq_right_of_eq_false _ _ (eq_false (hne t)), div_self (hne t), sub_self, sub_zero]
  have hcond : (1 : ℝ≥0∞) ≤
      condExpectedSampleSize (literalZeroRandPolicy (1 / 2)) (fun _ ↦ true) := by
    rw [condExpectedSampleSize_def]
    let f : ℕ → ℝ≥0∞ := fun t ↦
      ENNReal.ofReal (survivalProb (literalZeroRandPolicy (1 / 2)) (t + 1) (fun _ ↦ true))
    calc (1 : ℝ≥0∞) = f 0 := by dsimp only [f]; rw [zero_add, hsurv 1]; simp
      _ ≤ ∑' t : ℕ, f t := le_tsum f 0
  refine ⟨standingAssumptions_bernoulli, fun t x ↦ ?_, hcond,
    not_mem_finiteRandStoppingPolicies_literal_of_Ioo
      bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 (by norm_num) (by norm_num) hprob0⟩
  rw [literalZeroRandPolicy_prob, ite_eq_right_of_eq_false _ _ (eq_false (hne t)),
    literalFiniteRandStepProb_def, literalOptBudgetLimited_zero]

end LiteralTheorem44Counterexample

/-! ### 3. Joint Continuity, Borel Measurability, and Optimal Budget Selector `optBudgetGain` -/

section MeasurableBudgetSelector

variable {X : Type*} [MeasurableSpace X]

private lemma measurable_finiteRandStoppingCost_stepLR {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z)
    (d : ℝ) (k : ℕ) :
    Measurable (fun x₀ ↦ finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) d k) :=
  ((continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_finiteRandStoppingCost_z hP d k)).measurable).comp
    ((measurable_const.mul (measurable_stepLR P₀ P₁)).subtype_mk
      (h := fun x₀ ↦ mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)))

private lemma integrable_finiteRandStoppingCost_stepLR {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z)
    (d : ℝ) (k : ℕ) :
    Integrable (fun x₀ ↦ finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) d k) P₀ :=
  Integrable.of_mem_Icc 0 1 (measurable_finiteRandStoppingCost_stepLR hP hz d k).aemeasurable
    (Eventually.of_forall fun x₀ ↦ ⟨finiteRandStoppingCost_nonneg P₀ P₁
      (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) d k,
      finiteRandStoppingCost_le_one P₀ P₁ (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) d k⟩)

private lemma integral_finiteRandStoppingCost_stepLR_le_kwCap {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z)
    (d : ℝ) (k : ℕ) :
    ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) d k ∂P₀ ≤ kwCap z :=
  (integral_mono (integrable_finiteRandStoppingCost_stepLR hP hz d k)
    (Integrable.of_mem_Icc 0 1 (measurable_kwCap.comp
      (measurable_const.mul (measurable_stepLR P₀ P₁))).aemeasurable
      (Eventually.of_forall fun x₀ ↦
        ⟨kwCap_nonneg (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)), kwCap_le_one _⟩))
    fun x₀ ↦ finiteRandStoppingCost_le_kwCap P₀ P₁
      (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) d k).trans
    (kwCap_expectation_le P₀ (integrable_stepLR P₀ P₁) (stepLR_nonneg P₀ P₁)
      (integral_stepLR_eq_one hP).le hz)

private lemma randGain_zero_eq_of_mem_Ico {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) {m : ℕ} (hm : 1 ≤ m)
    {b : ℝ} (hb : b ∈ Set.Ico (m : ℝ) (m + 1)) :
    randGain P₀ P₁ 0 z b =
      (kwCap z - ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (m - 1 : ℕ) 0 ∂P₀) /
        b := by
  rw [randGain_apply]; congr 2; refine integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
  exact finiteRandStoppingCost_zero_eq_of_mem_Ico hP (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀))
    (by rw [Nat.cast_sub hm, Nat.cast_one]; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩)

private lemma randGain_zero_antitone_Ico {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) {m : ℕ} (hm : 1 ≤ m)
    {b₁ b₂ : ℝ} (hb₁ : b₁ ∈ Set.Ico (m : ℝ) (m + 1)) (hb₂ : b₂ ∈ Set.Ico (m : ℝ) (m + 1))
    (hle : b₁ ≤ b₂) : randGain P₀ P₁ 0 z b₂ ≤ randGain P₀ P₁ 0 z b₁ := by
  rw [randGain_zero_eq_of_mem_Ico hP hz hm hb₁, randGain_zero_eq_of_mem_Ico hP hz hm hb₂]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr
    (integral_finiteRandStoppingCost_stepLR_le_kwCap hP hz _ 0))
    (zero_lt_one.trans_le ((by exact_mod_cast hm : (1 : ℝ) ≤ m).trans hb₁.1)) hle

private lemma randGain_zero_eq_mul_floor_div {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z b : ℝ} (hz : 0 ≤ z) (hb : 1 ≤ b) :
    randGain P₀ P₁ 0 z b = randGain P₀ P₁ 0 z ⌊b⌋₊ * (⌊b⌋₊ : ℝ) / b := by
  let m := ⌊b⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by simpa using hb)
  have hmpos : (m : ℝ) ≠ 0 := (zero_lt_one.trans_le (by exact_mod_cast hm)).ne'
  rw [randGain_zero_eq_of_mem_Ico hP hz hm ⟨Nat.floor_le (zero_le_one.trans hb),
      Nat.lt_floor_add_one b⟩,
    randGain_zero_eq_of_mem_Ico hP hz hm ⟨le_rfl, lt_add_one _⟩, div_mul_cancel₀ _ hmpos]

private lemma measurable_piecewise_nat {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (idx : α → ℕ) (hidx : Measurable idx) (tail : α → β)
    (htail : Measurable tail) (f : ℕ → β → γ) (hf : ∀ j, Measurable (f j)) :
    Measurable fun u ↦ f (idx u) (tail u) := fun s hs ↦ by
  rw [show (fun u ↦ f (idx u) (tail u)) ⁻¹' s =
      ⋃ j : ℕ, idx ⁻¹' {j} ∩ tail ⁻¹' (f j ⁻¹' s) by ext u; simp]
  exact MeasurableSet.iUnion fun j ↦ (hidx (measurableSet_singleton j)).inter (htail ((hf j) hs))

private lemma measurable_ciSup_of_bddAbove {α ι : Type*} [MeasurableSpace α] [Countable ι]
    [Nonempty ι] (f : ι → α → ℝ) (hf : ∀ i, Measurable (f i))
    (hbdd : ∀ x, BddAbove (Set.range (f · x))) :
    Measurable fun x ↦ ⨆ i, f i x := by
  refine measurable_of_Iic fun t ↦ ?_
  rw [show (fun x ↦ ⨆ i, f i x) ⁻¹' Set.Iic t = ⋂ i : ι, {x | f i x ≤ t} by
    ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ciSup_le_iff (hbdd x)]
  exact MeasurableSet.iInter fun i ↦ hf i measurableSet_Iic

/-- Joint continuity of `(w, d) ↦ finiteRandStoppingCost P₀ P₁ w d (m + 1)` on `[0, ∞)²`. -/
theorem continuousOn_finiteRandStoppingCost_prod_succ {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (m : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ finiteRandStoppingCost P₀ P₁ p.1 p.2 (m + 1))
      (Set.Ici 0 ×ˢ Set.Ici 0) := by
  refine Metric.continuousOn_iff.mpr fun p₀ hp₀ ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousOn_iff.mp
    (continuousOn_finiteRandStoppingCost_c hP m hp₀.1) p₀.2 hp₀.2 (ε / 2) (half_pos hε)
  refine ⟨min (ε / 2) δ₁, lt_min (half_pos hε) hδ₁, fun p hp hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have h1 := abs_finiteRandStoppingCost_sub_le hP hp.1 hp₀.1 p.2 (m + 1)
  have h2 := hcont p.2 hp.2 (hdist.2.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at h2 hdist ⊢
  have h3 : |p.1 - p₀.1| < ε / 2 := hdist.1.trans_le (min_le_left _ _)
  exact (abs_sub_le _ (finiteRandStoppingCost P₀ P₁ p₀.1 p.2 (m + 1)) _).trans_lt (by linarith)

/-- Joint continuity of `(z, b) ↦ ∫ ρ_{m+1}(z * stepLR, b - 1) ∂P₀` on `[0, ∞) × [1, ∞)`. -/
theorem continuousOn_integral_finiteRandStoppingCost_prod_succ {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (m : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      ∫ x₀, finiteRandStoppingCost P₀ P₁ (p.1 * stepLR P₀ P₁ x₀) (p.2 - 1) (m + 1) ∂P₀)
      (Set.Ici 0 ×ˢ Set.Ici 1) := by
  intro p₀ hp₀
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const 1) ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact (measurable_finiteRandStoppingCost_stepLR hP hp.1 (p.2 - 1)
      (m + 1)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with p hp
    refine Eventually.of_forall fun x₀ ↦ ?_
    have hw : 0 ≤ p.1 * stepLR P₀ P₁ x₀ := mul_nonneg hp.1 (stepLR_nonneg P₀ P₁ x₀)
    rw [Real.norm_of_nonneg (finiteRandStoppingCost_nonneg P₀ P₁ hw (p.2 - 1) (m + 1))]
    exact finiteRandStoppingCost_le_one P₀ P₁ hw (p.2 - 1) (m + 1)
  · refine Eventually.of_forall fun x₀ ↦ ?_
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 * stepLR P₀ P₁ x₀, p.2 - 1))
        (Set.Ici 0 ×ˢ Set.Ici 1) :=
      ((continuous_fst.mul continuous_const).prodMk
        (continuous_snd.sub continuous_const)).continuousOn
    have hm : MapsTo (fun p : ℝ × ℝ ↦ (p.1 * stepLR P₀ P₁ x₀, p.2 - 1))
        (Set.Ici 0 ×ˢ Set.Ici 1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
      fun p hp ↦ ⟨mul_nonneg hp.1 (stepLR_nonneg P₀ P₁ x₀), sub_nonneg.mpr hp.2⟩
    exact ((continuousOn_finiteRandStoppingCost_prod_succ hP m).comp
      hmap hm).continuousWithinAt hp₀

/-- Joint continuity of `(z, b) ↦ randGain P₀ P₁ (m + 1) z b` on `[0, ∞) × [1, ∞)`. -/
theorem continuousOn_randGain_prod_succ {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (m : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ randGain P₀ P₁ (m + 1) p.1 p.2)
      (Set.Ici 0 ×ˢ Set.Ici 1) := by
  have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ kwCap p.1 -
      ∫ x₀, finiteRandStoppingCost P₀ P₁ (p.1 * stepLR P₀ P₁ x₀) (p.2 - 1) (m + 1) ∂P₀)
      (Set.Ici 0 ×ˢ Set.Ici 1) :=
    (continuous_kwCap.comp continuous_fst).continuousOn.sub
      (continuousOn_integral_finiteRandStoppingCost_prod_succ hP m)
  exact (hnum.div continuous_snd.continuousOn fun p hp ↦
    (zero_lt_one.trans_le hp.2).ne').congr fun p _ ↦ randGain_apply P₀ P₁ (m + 1) p.1 p.2

private lemma supRandGain_zero_eq_max_iSup_nat {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z a : ℝ} (hz : 0 ≤ z) (ha : 1 ≤ a) :
    supRandGain P₀ P₁ 0 z a =
      max (randGain P₀ P₁ 0 z a)
        (⨆ n : ℕ, if 1 ≤ n ∧ a ≤ (n : ℝ) then randGain P₀ P₁ 0 z n else 0) := by
  have hbdd : BddAbove (Set.range fun n : ℕ ↦
      if 1 ≤ n ∧ a ≤ (n : ℝ) then randGain P₀ P₁ 0 z n else 0) :=
    ⟨1, fun _ ⟨n, hn⟩ ↦ hn ▸ by
      dsimp only; split_ifs with h
      · exact randGain_le_one hz (by exact_mod_cast h.1) 0
      · exact zero_le_one⟩
  refine le_antisymm ?_ (max_le (randGain_le_supRandGain P₀ P₁ hz ha (Set.mem_Ici.mpr le_rfl) 0)
    (ciSup_le fun n ↦ by
      split_ifs with h
      · exact randGain_le_supRandGain P₀ P₁ hz ha (Set.mem_Ici.mpr h.2) 0
      · exact supRandGain_nonneg hP hz ha 0))
  refine supRandGain_le P₀ P₁ 0 z a
    ((randGain_nonneg hP hz (zero_le_one.trans ha) 0).trans (le_max_left _ _)) fun b hb ↦ ?_
  by_cases hlt : b < (⌊a⌋₊ + 1 : ℝ)
  · exact (randGain_zero_antitone_Ico hP hz (Nat.le_floor (by simpa using ha))
      ⟨Nat.floor_le (zero_le_one.trans ha), Nat.lt_floor_add_one a⟩
      ⟨(Nat.floor_le (zero_le_one.trans ha)).trans hb, hlt⟩ hb).trans (le_max_left _ _)
  · let n := ⌊b⌋₊
    have han : a ≤ (n : ℝ) := (Nat.lt_floor_add_one a).le.trans
      (by exact_mod_cast Nat.le_floor (by push_cast; exact le_of_not_gt hlt))
    have hn1 : 1 ≤ n := Nat.le_floor (by simpa using ha.trans hb)
    have hbn := randGain_zero_antitone_Ico hP hz hn1 ⟨le_rfl, lt_add_one _⟩
      ⟨Nat.floor_le ((zero_le_one.trans ha).trans hb), Nat.lt_floor_add_one b⟩
      (Nat.floor_le ((zero_le_one.trans ha).trans hb))
    refine hbn.trans ((le_of_eq_of_le ?_ (le_ciSup hbdd n)).trans (le_max_right _ _))
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hn1, han⟩)]

private lemma supRandGain_succ_eq_iSup_rat {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (m : ℕ) {z a : ℝ} (hz : 0 ≤ z) (ha : 1 ≤ a) :
    supRandGain P₀ P₁ (m + 1) z a =
      ⨆ q : ℚ, if a ≤ (q : ℝ) then randGain P₀ P₁ (m + 1) z q else 0 := by
  let g : ℚ → ℝ := fun q ↦ if a ≤ (q : ℝ) then randGain P₀ P₁ (m + 1) z q else 0
  have hbdd : BddAbove (Set.range g) := ⟨1, fun _ ⟨q, hq⟩ ↦ hq ▸ by
    dsimp only [g]; split_ifs with h
    · exact randGain_le_one hz (ha.trans h) (m + 1)
    · exact zero_le_one⟩
  have hrhs_nonneg : 0 ≤ ⨆ q : ℚ, g q := by
    obtain ⟨q, hq1, _⟩ := exists_rat_btwn (lt_add_one a)
    refine (randGain_nonneg hP hz (zero_le_one.trans (ha.trans hq1.le)) (m + 1)).trans ?_
    calc randGain P₀ P₁ (m + 1) z q = g q := (ite_eq_left_of_eq_true _ _ (eq_true hq1.le)).symm
      _ ≤ ⨆ q' : ℚ, g q' := le_ciSup hbdd q
  refine le_antisymm (supRandGain_le P₀ P₁ (m + 1) z a hrhs_nonneg fun b hb ↦ ?_)
    (ciSup_le fun q ↦ by
      split_ifs with h
      · exact randGain_le_supRandGain P₀ P₁ hz ha (Set.mem_Ici.mpr h) (m + 1)
      · exact supRandGain_nonneg hP hz ha (m + 1))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont_b : ContinuousOn (fun b' ↦ randGain P₀ P₁ (m + 1) z b') (Set.Ici 1) :=
    (continuousOn_randGain_prod_succ hP m).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hb' ↦ ⟨hz, hb'⟩
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousOn_iff.mp hcont_b b (ha.trans hb) ε hε
  obtain ⟨q, hbq, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right b hδ)
  have hcl := hclose q (ha.trans (hb.trans hbq.le))
    (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hbq)]; linarith)
  rw [Real.dist_eq, abs_lt] at hcl
  have hq_eq : randGain P₀ P₁ (m + 1) z q = g q :=
    (ite_eq_left_of_eq_true _ _ (eq_true (hb.trans hbq.le))).symm
  linarith [hq_eq ▸ le_ciSup hbdd q]

private lemma measurable_max0_fst : Measurable fun p : ℝ × ℝ ↦ max 0 p.1 :=
  (continuous_const.max continuous_fst).measurable

private lemma measurable_max0_snd : Measurable fun p : ℝ × ℝ ↦ max 0 p.2 :=
  (continuous_const.max continuous_snd).measurable

private lemma measurable_max1_snd : Measurable fun p : ℝ × ℝ ↦ max 1 p.2 :=
  (continuous_const.max continuous_snd).measurable

private lemma measurable_randGain_z_clamp {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (m : ℕ) (b : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ randGain P₀ P₁ m (max 0 p.1) b :=
  ((continuousOn_randGain_z hP m b).comp_continuous
    (continuous_const.max continuous_fst) fun p ↦ le_max_left 0 p.1).measurable

private lemma measurable_randGain_zero_clamp {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) :
    Measurable (fun p : ℝ × ℝ ↦ randGain P₀ P₁ 0 (max 0 p.1) (max 1 p.2)) := by
  have h_eq : (fun p : ℝ × ℝ ↦ randGain P₀ P₁ 0 (max 0 p.1) (max 1 p.2)) =
      fun p ↦ randGain P₀ P₁ 0 (max 0 p.1) ⌊max 1 p.2⌋₊ * (⌊max 1 p.2⌋₊ : ℝ) / max 1 p.2 :=
    funext fun p ↦ randGain_zero_eq_mul_floor_div hP (le_max_left 0 p.1) (le_max_left 1 p.2)
  rw [h_eq]
  refine measurable_piecewise_nat (fun p : ℝ × ℝ ↦ ⌊max 1 p.2⌋₊)
    (Nat.floor_mono.measurable.comp measurable_max1_snd) id measurable_id
    (fun n (p : ℝ × ℝ) ↦ randGain P₀ P₁ 0 (max 0 p.1) n * (n : ℝ) / max 1 p.2) fun n ↦ ?_
  exact (((measurable_randGain_z_clamp hP 0 n).mul measurable_const).div measurable_max1_snd)

private lemma measurable_randGain_succ_clamp {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (m : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ randGain P₀ P₁ (m + 1) (max 0 p.1) (max 1 p.2)) :=
  ((continuousOn_randGain_prod_succ hP m).comp_continuous
    ((continuous_const.max continuous_fst).prodMk (continuous_const.max continuous_snd))
    fun p ↦ ⟨le_max_left 0 p.1, le_max_left 1 p.2⟩).measurable

private lemma measurable_supRandGain_clamp {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (m : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ supRandGain P₀ P₁ m (max 0 p.1) (max 1 p.2)) := by
  cases m with
  | zero =>
    have h_eq : (fun p : ℝ × ℝ ↦ supRandGain P₀ P₁ 0 (max 0 p.1) (max 1 p.2)) =
        fun p ↦ max (randGain P₀ P₁ 0 (max 0 p.1) (max 1 p.2))
          (⨆ n : ℕ, if 1 ≤ n ∧ max 1 p.2 ≤ (n : ℝ)
            then randGain P₀ P₁ 0 (max 0 p.1) n else 0) :=
      funext fun p ↦ supRandGain_zero_eq_max_iSup_nat hP (le_max_left 0 p.1) (le_max_left 1 p.2)
    rw [h_eq]
    refine (measurable_randGain_zero_clamp hP).max (measurable_ciSup_of_bddAbove _ (fun n ↦ ?_)
      fun p ↦ ⟨1, fun _ ⟨k, hk⟩ ↦ hk ▸ by
        dsimp only; split_ifs with h
        · exact randGain_le_one (le_max_left 0 p.1) (by exact_mod_cast h.1) 0
        · exact zero_le_one⟩)
    have hset : MeasurableSet {p : ℝ × ℝ | 1 ≤ n ∧ max 1 p.2 ≤ (n : ℝ)} :=
      (by by_cases h1 : 1 ≤ n <;> simp [h1] : MeasurableSet {p : ℝ × ℝ | 1 ≤ n}).inter
        (measurableSet_le measurable_max1_snd measurable_const)
    exact Measurable.ite hset (measurable_randGain_z_clamp hP 0 n) measurable_const
  | succ m' =>
    have h_eq : (fun p : ℝ × ℝ ↦ supRandGain P₀ P₁ (m' + 1) (max 0 p.1) (max 1 p.2)) =
        fun p ↦ ⨆ q : ℚ, if max 1 p.2 ≤ (q : ℝ)
          then randGain P₀ P₁ (m' + 1) (max 0 p.1) q else 0 :=
      funext fun p ↦ supRandGain_succ_eq_iSup_rat hP m' (le_max_left 0 p.1) (le_max_left 1 p.2)
    rw [h_eq]
    refine measurable_ciSup_of_bddAbove _ (fun q ↦ ?_) fun p ↦ ⟨1, fun _ ⟨r, hr⟩ ↦ hr ▸ by
      dsimp only; split_ifs with h
      · exact randGain_le_one (le_max_left 0 p.1) ((le_max_left 1 p.2).trans h) (m' + 1)
      · exact zero_le_one⟩
    exact Measurable.ite (measurableSet_le measurable_max1_snd measurable_const)
      (measurable_randGain_z_clamp hP (m' + 1) q) measurable_const

/-- Canonical Borel-measurable maximizer `b^* ∈ [a, ∞)` of `randGain P₀ P₁ m z` on
`[0, ∞) × [1, ∞)` (returning `max 1 a` outside the domain). -/
noncomputable def optBudgetGain (P₀ P₁ : Measure X) (m : ℕ) (z a : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if 0 ≤ z ∧ 1 ≤ a then
    match m with
    | 0 =>
      if randGain P₀ P₁ 0 z a = supRandGain P₀ P₁ 0 z a then a
      else if h : ∃ n : ℕ, a ≤ (n : ℝ) ∧ randGain P₀ P₁ 0 z n = supRandGain P₀ P₁ 0 z a
        then (Nat.find h : ℝ)
      else a
    | m' + 1 =>
      max a (sInf {b ∈ Set.Ici a | randGain P₀ P₁ (m' + 1) z b =
        supRandGain P₀ P₁ (m' + 1) z a})
  else max 1 a

/-- Definitional unfolding of `optBudgetGain`. -/
theorem optBudgetGain_def (P₀ P₁ : Measure X) (m : ℕ) (z a : ℝ) :
    optBudgetGain P₀ P₁ m z a =
      let _ := Classical.propDecidable
      if 0 ≤ z ∧ 1 ≤ a then
        match m with
        | 0 =>
          if randGain P₀ P₁ 0 z a = supRandGain P₀ P₁ 0 z a then a
          else if h : ∃ n : ℕ, a ≤ (n : ℝ) ∧ randGain P₀ P₁ 0 z n = supRandGain P₀ P₁ 0 z a
            then (Nat.find h : ℝ)
          else a
        | m' + 1 =>
          max a (sInf {b ∈ Set.Ici a | randGain P₀ P₁ (m' + 1) z b =
            supRandGain P₀ P₁ (m' + 1) z a})
      else max 1 a := by rfl

/-- Unconditional lower bound `max 1 a ≤ optBudgetGain P₀ P₁ m z a`. -/
theorem max_one_le_optBudgetGain (P₀ P₁ : Measure X) (m : ℕ) (z a : ℝ) :
    max 1 a ≤ optBudgetGain P₀ P₁ m z a := by
  let _ := Classical.propDecidable
  rw [optBudgetGain_def]; dsimp only
  by_cases h : 0 ≤ z ∧ 1 ≤ a
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), max_eq_right h.2]
    cases m with
    | zero =>
      dsimp only
      by_cases heq : randGain P₀ P₁ 0 z a = supRandGain P₀ P₁ 0 z a
      · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)]
        by_cases hex : ∃ n : ℕ, a ≤ (n : ℝ) ∧ randGain P₀ P₁ 0 z n = supRandGain P₀ P₁ 0 z a
        · rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (Nat.find_spec hex).1
        · rw [dite_eq_right_of_eq_false (eq_false hex)]
    | succ m' => exact le_max_left _ _
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- Unconditional membership `optBudgetGain P₀ P₁ m z a ∈ Set.Ici a`. -/
theorem optBudgetGain_mem_Ici (P₀ P₁ : Measure X) (m : ℕ) (z a : ℝ) :
    optBudgetGain P₀ P₁ m z a ∈ Set.Ici a :=
  (le_max_right 1 a).trans (max_one_le_optBudgetGain P₀ P₁ m z a)

private lemma optBudgetGain_zero_exists_nat {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z a : ℝ} (hz : 0 ≤ z) (ha : 1 ≤ a)
    (hne : randGain P₀ P₁ 0 z a ≠ supRandGain P₀ P₁ 0 z a) :
    ∃ n : ℕ, a ≤ (n : ℝ) ∧ randGain P₀ P₁ 0 z n = supRandGain P₀ P₁ 0 z a := by
  obtain ⟨bStar, hbStar, hEq⟩ := exists_randGain_eq_supRandGain hP 0 hz ha
  have hlt : randGain P₀ P₁ 0 z a < randGain P₀ P₁ 0 z bStar :=
    hEq.symm ▸ lt_of_le_of_ne (randGain_le_supRandGain P₀ P₁ hz ha (Set.mem_Ici.mpr le_rfl) 0) hne
  have hfloor : (⌊a⌋₊ + 1 : ℝ) ≤ bStar := by
    by_contra hlt'
    have hle := randGain_zero_antitone_Ico hP hz (Nat.le_floor (by simpa using ha))
      ⟨Nat.floor_le (zero_le_one.trans ha), Nat.lt_floor_add_one a⟩
      ⟨(Nat.floor_le (zero_le_one.trans ha)).trans hbStar, lt_of_not_ge hlt'⟩ hbStar
    linarith
  let n := ⌊bStar⌋₊
  have han : a ≤ (n : ℝ) := (Nat.lt_floor_add_one a).le.trans
    (by exact_mod_cast Nat.le_floor (by push_cast; exact hfloor))
  have hn1 : 1 ≤ n := Nat.le_floor (by push_cast; exact ha.trans hbStar)
  have hle_n := randGain_zero_antitone_Ico hP hz hn1 ⟨le_rfl, lt_add_one _⟩
    ⟨Nat.floor_le ((zero_le_one.trans ha).trans hbStar), Nat.lt_floor_add_one bStar⟩
    (Nat.floor_le ((zero_le_one.trans ha).trans hbStar))
  exact ⟨n, han, le_antisymm (randGain_le_supRandGain P₀ P₁ hz ha (Set.mem_Ici.mpr han) 0)
    (hEq ▸ hle_n)⟩

private lemma argmax_set_closed_succ {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (m' : ℕ) {z a : ℝ} (hz : 0 ≤ z) (ha : 1 ≤ a) :
    IsClosed {b ∈ Set.Ici a |
      randGain P₀ P₁ (m' + 1) z b = supRandGain P₀ P₁ (m' + 1) z a} := by
  have hcont : Continuous (fun b : ℝ ↦ randGain P₀ P₁ (m' + 1) z (max a b)) :=
    (continuousOn_randGain_prod_succ hP m').comp_continuous
      (continuous_const.prodMk (continuous_const.max continuous_id))
      fun b ↦ ⟨hz, ha.trans (le_max_left a b)⟩
  have h_eq : {b ∈ Set.Ici a | randGain P₀ P₁ (m' + 1) z b = supRandGain P₀ P₁ (m' + 1) z a} =
      Set.Ici a ∩ (fun b : ℝ ↦ randGain P₀ P₁ (m' + 1) z (max a b)) ⁻¹'
        {supRandGain P₀ P₁ (m' + 1) z a} := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨hb, h⟩ ↦ ⟨hb, by rw [max_eq_right hb]; exact h⟩,
      fun ⟨hb, h⟩ ↦ ⟨hb, by rw [max_eq_right hb] at h; exact h⟩⟩
  rw [h_eq]; exact isClosed_Ici.inter (isClosed_singleton.preimage hcont)

/-- Attainment of `supRandGain` by `optBudgetGain` for all `0 ≤ z` and `1 ≤ a`. -/
theorem randGain_optBudgetGain {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (m : ℕ) {z a : ℝ} (hz : 0 ≤ z) (ha : 1 ≤ a) :
    randGain P₀ P₁ m z (optBudgetGain P₀ P₁ m z a) = supRandGain P₀ P₁ m z a := by
  let _ := Classical.propDecidable
  rw [optBudgetGain_def]; dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hz, ha⟩)]
  cases m with
  | zero =>
    dsimp only
    by_cases heq : randGain P₀ P₁ 0 z a = supRandGain P₀ P₁ 0 z a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]; exact heq
    · have hex := optBudgetGain_zero_exists_nat hP hz ha heq
      rw [ite_eq_right_of_eq_false _ _ (eq_false heq), dite_eq_left_of_eq_true (eq_true hex)]
      exact (Nat.find_spec hex).2
  | succ m' =>
    dsimp only
    obtain ⟨bStar, hbStar, hEq⟩ := exists_randGain_eq_supRandGain hP (m' + 1) hz ha
    let A := {b ∈ Set.Ici a | randGain P₀ P₁ (m' + 1) z b = supRandGain P₀ P₁ (m' + 1) z a}
    have hmem : sInf A ∈ A := (argmax_set_closed_succ hP m' hz ha).csInf_mem
      ⟨bStar, hbStar, hEq⟩ ⟨a, fun _ hb ↦ hb.1⟩
    rw [max_eq_right hmem.1]; exact hmem.2

/-- When `m = 0` and `optBudgetGain P₀ P₁ 0 z a ≠ a` (or `a = (k : ℝ)`), `optBudgetGain` is a
positive natural number. -/
theorem optBudgetGain_zero_eq_nat {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z a : ℝ} (hz : 0 ≤ z) (ha : 1 ≤ a)
    (h_int : optBudgetGain P₀ P₁ 0 z a ≠ a ∨ ∃ k : ℕ, a = (k : ℝ)) :
    ∃ n : ℕ, 1 ≤ n ∧ optBudgetGain P₀ P₁ 0 z a = (n : ℝ) := by
  let _ := Classical.propDecidable
  rw [optBudgetGain_def] at h_int ⊢; dsimp only at h_int ⊢
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hz, ha⟩)] at h_int ⊢
  by_cases heq : randGain P₀ P₁ 0 z a = supRandGain P₀ P₁ 0 z a
  · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)] at h_int ⊢
    rcases h_int with hne | ⟨k, rfl⟩
    · exact absurd rfl hne
    · exact ⟨k, by exact_mod_cast ha, rfl⟩
  · have hex := optBudgetGain_zero_exists_nat hP hz ha heq
    rw [ite_eq_right_of_eq_false _ _ (eq_false heq), dite_eq_left_of_eq_true (eq_true hex)]
    exact ⟨Nat.find hex, by exact_mod_cast ha.trans (Nat.find_spec hex).1, rfl⟩

private lemma sInf_argmax_le_iff_succ {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (m' : ℕ) {z a t : ℝ} (hz : 0 ≤ z) (ha : 1 ≤ a) :
    sInf {b ∈ Set.Ici a | randGain P₀ P₁ (m' + 1) z b = supRandGain P₀ P₁ (m' + 1) z a} ≤ t ↔
      a ≤ t ∧ (randGain P₀ P₁ (m' + 1) z a = supRandGain P₀ P₁ (m' + 1) z a ∨
        ∀ n : ℕ, ∃ q : ℚ, a ≤ (q : ℝ) ∧ (q : ℝ) ≤ t ∧
          supRandGain P₀ P₁ (m' + 1) z a - 1 / ((n : ℝ) + 1) ≤ randGain P₀ P₁ (m' + 1) z q) := by
  let S := supRandGain P₀ P₁ (m' + 1) z a
  let f := randGain P₀ P₁ (m' + 1) z
  let A := {b ∈ Set.Ici a | f b = S}
  obtain ⟨b0, hb0, hEq0⟩ := exists_randGain_eq_supRandGain hP (m' + 1) hz ha
  have hbdd : BddBelow A := ⟨a, fun _ hb ↦ hb.1⟩
  have hmem : sInf A ∈ A := (argmax_set_closed_succ hP m' hz ha).csInf_mem ⟨b0, hb0, hEq0⟩ hbdd
  have hcont : ContinuousOn f (Set.Ici 1) :=
    (continuousOn_randGain_prod_succ hP m').comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hb' ↦ ⟨hz, hb'⟩
  constructor
  · intro hle; refine ⟨hmem.1.trans hle, ?_⟩
    rcases eq_or_lt_of_le hmem.1 with heq | hlt
    · left; have h2 := hmem.2; rwa [← heq] at h2
    · right; intro n
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousOn_iff.mp hcont (sInf A) (ha.trans hmem.1)
        (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨q, hxq, hq_lt⟩ :=
        exists_rat_btwn (max_lt hlt (by linarith : sInf A - δ / 2 < sInf A))
      have hqa : a ≤ (q : ℝ) := (le_max_left _ _).trans hxq.le
      have hcl := hclose q (ha.trans hqa) (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq_lt), neg_sub]
        linarith [le_max_right a (sInf A - δ / 2)])
      rw [Real.dist_eq, abs_lt, hmem.2] at hcl
      exact ⟨q, hqa, hq_lt.le.trans hle, by linarith⟩
  · rintro ⟨hat, haS | happrox⟩
    · exact (csInf_le hbdd ⟨le_rfl, haS⟩).trans hat
    · choose q hqa hqt hq_bd using happrox
      obtain ⟨bLim, hbLim, φ, hφ_mono, hφ_lim⟩ :=
        isCompact_Icc.tendsto_subseq (fun n ↦ ⟨hqa n, hqt n⟩ : ∀ n, (q n : ℝ) ∈ Set.Icc a t)
      have hφ_tend : Tendsto (fun k ↦ f (q (φ k))) atTop (𝓝 (f bLim)) :=
        (hcont.continuousWithinAt (ha.trans hbLim.1)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
            (Eventually.of_forall fun k ↦ ha.trans (hqa (φ k))))
      have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      have hlower : Tendsto (fun k : ℕ ↦ S - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 S) := by
        simpa using tendsto_const_nhds.sub hdiv
      have hf_ge : S ≤ f bLim := le_of_tendsto_of_tendsto' hlower hφ_tend fun k ↦ hq_bd (φ k)
      have hf_le : f bLim ≤ S := le_of_tendsto_of_tendsto' hφ_tend tendsto_const_nhds
        fun k ↦ randGain_le_supRandGain P₀ P₁ hz ha (Set.mem_Ici.mpr (hqa (φ k))) (m' + 1)
      exact (csInf_le hbdd ⟨hbLim.1, le_antisymm hf_le hf_ge⟩).trans hbLim.2

private lemma measurable_natFind_real {α : Type*} [MeasurableSpace α] (P : ℕ → α → Prop)
    [dec : ∀ a, DecidablePred (P · a)] [∀ a, Decidable (∃ n, P n a)]
    (hP : ∀ n, MeasurableSet {a | P n a}) {g : α → ℝ} (hg : Measurable g) :
    Measurable fun a ↦ if h : ∃ n, P n a then (@Nat.find (P · a) (dec a) h : ℝ) else g a :=
  fun U hU ↦ by
  classical
  let Enone : Set α := (⋃ n : ℕ, {a | P n a})ᶜ
  let Efind : ℕ → Set α := fun n ↦ {a | P n a} ∩ ⋂ k : ℕ, {a | k < n → ¬P k a}
  have hEfind : ∀ n, MeasurableSet (Efind n) := fun n ↦ (hP n).inter
    (MeasurableSet.iInter fun k ↦
      if hk : k < n then by simp only [hk, true_imp_iff]; exact (hP k).compl else by simp [hk])
  have hpre :
      (fun a ↦ if h : ∃ n, P n a then (@Nat.find (P · a) (dec a) h : ℝ) else g a) ⁻¹' U =
        (Enone ∩ g ⁻¹' U) ∪ ⋃ n : ℕ, Efind n ∩ if (n : ℝ) ∈ U then Set.univ else ∅ := by
    ext a; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
      Enone, Efind, Set.mem_compl_iff, not_exists, Set.mem_iInter]
    by_cases h : ∃ n, P n a
    · rw [dite_eq_left_of_eq_true (eq_true h)]; constructor
      · intro haU; right
        refine ⟨@Nat.find (P · a) (dec a) h, ⟨@Nat.find_spec (P · a) (dec a) h,
          fun k hk ↦ @Nat.find_min (P · a) (dec a) h _ hk⟩, ?_⟩; simp [haU]
      · rintro (⟨hnone, _⟩ | ⟨n, ⟨hn, hmin⟩, hnu⟩)
        · obtain ⟨n, hn⟩ := h; exact absurd hn (hnone n)
        · rw [(@Nat.find_eq_iff n (P · a) (dec a) h).mpr ⟨hn, hmin⟩]
          split_ifs at hnu <;> simp_all
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      exact ⟨fun haU ↦ Or.inl ⟨fun n hn ↦ h ⟨n, hn⟩, haU⟩,
        fun hor ↦ hor.elim (fun h' ↦ h'.2) fun ⟨_, ⟨hn, _⟩, _⟩ ↦ absurd ⟨_, hn⟩ h⟩
  rw [hpre]; exact ((MeasurableSet.iUnion hP).compl.inter (hg hU)).union
    (MeasurableSet.iUnion fun n ↦ (hEfind n).inter (by split_ifs <;> simp))

/-- Joint Borel measurability of `(z, a) ↦ optBudgetGain P₀ P₁ m z a` on `ℝ × ℝ`. -/
theorem measurable_optBudgetGain {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (m : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ optBudgetGain P₀ P₁ m p.1 p.2) := by
  let _ := Classical.propDecidable
  have hdom : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 1 ≤ p.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  have h_eq : (fun p : ℝ × ℝ ↦ optBudgetGain P₀ P₁ m p.1 p.2) =
      fun p ↦ if 0 ≤ p.1 ∧ 1 ≤ p.2 then optBudgetGain P₀ P₁ m (max 0 p.1) (max 1 p.2)
      else max 1 p.2 := by
    funext p
    by_cases hp : 0 ≤ p.1 ∧ 1 ≤ p.2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), max_eq_right hp.1, max_eq_right hp.2]
    · rw [optBudgetGain_def]; dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false hp), ite_eq_right_of_eq_false _ _ (eq_false hp)]
  rw [h_eq]; refine Measurable.ite hdom ?_ measurable_max1_snd
  cases m with
  | zero =>
    let s : ℝ × ℝ → ℝ := fun p ↦ supRandGain P₀ P₁ 0 (max 0 p.1) (max 1 p.2)
    let P : ℕ → ℝ × ℝ → Prop := fun n p ↦
      max 1 p.2 ≤ (n : ℝ) ∧ randGain P₀ P₁ 0 (max 0 p.1) n = s p
    have hs : Measurable s := measurable_supRandGain_clamp hP 0
    have hP_meas : ∀ n : ℕ, MeasurableSet {p : ℝ × ℝ | P n p} := fun n ↦
      (measurableSet_le measurable_max1_snd measurable_const).inter
        (measurableSet_eq_fun (measurable_randGain_z_clamp hP 0 n) hs)
    have h_zero : (fun p : ℝ × ℝ ↦ optBudgetGain P₀ P₁ 0 (max 0 p.1) (max 1 p.2)) =
        fun p ↦ if randGain P₀ P₁ 0 (max 0 p.1) (max 1 p.2) = s p then max 1 p.2
          else if h : ∃ n, P n p then (Nat.find h : ℝ) else max 1 p.2 := by
      funext p; rw [optBudgetGain_def]; dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨le_max_left 0 p.1, le_max_left 1 p.2⟩)]
    rw [h_zero]
    exact Measurable.ite (measurableSet_eq_fun (measurable_randGain_zero_clamp hP) hs)
      measurable_max1_snd (measurable_natFind_real P hP_meas measurable_max1_snd)
  | succ m' =>
    let g : ℝ × ℝ → ℝ := fun p ↦ sInf {b ∈ Set.Ici (max 1 p.2) |
      randGain P₀ P₁ (m' + 1) (max 0 p.1) b =
        supRandGain P₀ P₁ (m' + 1) (max 0 p.1) (max 1 p.2)}
    have h_succ : (fun p : ℝ × ℝ ↦ optBudgetGain P₀ P₁ (m' + 1) (max 0 p.1) (max 1 p.2)) =
        fun p ↦ max (max 1 p.2) (g p) := by
      funext p; rw [optBudgetGain_def]; dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨le_max_left 0 p.1, le_max_left 1 p.2⟩)]
    rw [h_succ]
    have hg : Measurable g := measurable_of_Iic fun t ↦ by
      have h_pre : g ⁻¹' Set.Iic t = {p : ℝ × ℝ | max 1 p.2 ≤ t} ∩
          ({p : ℝ × ℝ | randGain P₀ P₁ (m' + 1) (max 0 p.1) (max 1 p.2) =
            supRandGain P₀ P₁ (m' + 1) (max 0 p.1) (max 1 p.2)} ∪
            ⋂ n : ℕ, ⋃ q : ℚ, {p : ℝ × ℝ | max 1 p.2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ t ∧
              supRandGain P₀ P₁ (m' + 1) (max 0 p.1) (max 1 p.2) - 1 / ((n : ℝ) + 1) ≤
                randGain P₀ P₁ (m' + 1) (max 0 p.1) q}) := by
        ext p; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_union,
          Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
        exact sInf_argmax_le_iff_succ hP m' (le_max_left 0 p.1) (le_max_left 1 p.2)
      have hq : ∀ (n : ℕ) (q : ℚ), MeasurableSet {p : ℝ × ℝ | max 1 p.2 ≤ (q : ℝ) ∧
          (q : ℝ) ≤ t ∧ supRandGain P₀ P₁ (m' + 1) (max 0 p.1) (max 1 p.2) - 1 / ((n : ℝ) + 1) ≤
            randGain P₀ P₁ (m' + 1) (max 0 p.1) q} := fun n q ↦
        (measurableSet_le measurable_max1_snd (measurable_const (a := (q : ℝ)))).inter
          ((by by_cases hqt : (q : ℝ) ≤ t <;> simp [hqt] :
              MeasurableSet {p : ℝ × ℝ | (q : ℝ) ≤ t}).inter
            (measurableSet_le ((measurable_supRandGain_clamp hP (m' + 1)).sub
                (measurable_const (a := 1 / ((n : ℝ) + 1))))
              (measurable_randGain_z_clamp hP (m' + 1) q)))
      rw [h_pre]
      exact (measurableSet_le measurable_max1_snd measurable_const).inter
        ((measurableSet_eq_fun (measurable_randGain_succ_clamp hP m')
            (measurable_supRandGain_clamp hP (m' + 1))).union
          (MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun q ↦ hq n q))
    exact measurable_max1_snd.max hg

private lemma measurable_contCondition_clamp {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (m : ℕ) :
    MeasurableSet {p : ℝ × ℝ | contCondition P₀ P₁ (max 0 p.1) (max 1 p.2) (m + 1)} := by
  have hlhs : Measurable (fun p : ℝ × ℝ ↦ ∫ x₀, finiteRandStoppingCost P₀ P₁
      (max 0 p.1 * stepLR P₀ P₁ x₀) (max 1 p.2 - 1) (m + 1) ∂P₀) :=
    ((continuousOn_integral_finiteRandStoppingCost_prod_succ hP m).comp_continuous
      ((continuous_const.max continuous_fst).prodMk (continuous_const.max continuous_snd))
      fun p ↦ ⟨le_max_left 0 p.1, le_max_left 1 p.2⟩).measurable
  have hrhs : Measurable (fun p : ℝ × ℝ ↦
      kwCap (max 0 p.1) - max 1 p.2 * supRandGain P₀ P₁ m (max 0 p.1) (max 1 p.2)) :=
    (measurable_kwCap.comp measurable_max0_fst).sub
      (measurable_max1_snd.mul (measurable_supRandGain_clamp hP m))
  simpa only [contCondition_succ] using measurableSet_le hlhs hrhs

end MeasurableBudgetSelector

/-! ### 4. Repaired Theorem 4.4 Policy `limitedRandPolicy` and Optimality -/

section RepairedTheorem44

variable {X : Type*} [MeasurableSpace X]

/-- Repaired single-step stopping probability `\psi_t^*(z_t, c_t, k_t)` of Theorem 4.4:
stops deterministically (`1`) when `c ≤ 0` or (`k = 0` and `c < 1`), continues deterministically
(`0`) when `k = 0` and `1 ≤ c` or when `k = m + 1`, `1 ≤ c`, and `\eqref{eq:cont_condition}`
holds, and randomizes with probability `1 - c / optBudgetGain P₀ P₁ m z (max 1 c)` otherwise. -/
noncomputable def limitedRandStepProb (P₀ P₁ : Measure X) (z c : ℝ) (k : ℕ) : ℝ :=
  let _ := Classical.propDecidable
  if c ≤ 0 ∨ (k = 0 ∧ c < 1) then 1
  else match k with
    | 0 => 0
    | m + 1 =>
      if 1 ≤ c ∧ contCondition P₀ P₁ z c (m + 1) then 0
      else 1 - c / optBudgetGain P₀ P₁ m z (max 1 c)

/-- Definitional unfolding of `limitedRandStepProb`. -/
theorem limitedRandStepProb_def (P₀ P₁ : Measure X) (z c : ℝ) (k : ℕ) :
    limitedRandStepProb P₀ P₁ z c k =
      let _ := Classical.propDecidable
      if c ≤ 0 ∨ (k = 0 ∧ c < 1) then 1
      else match k with
        | 0 => 0
        | m + 1 =>
          if 1 ≤ c ∧ contCondition P₀ P₁ z c (m + 1) then 0
          else 1 - c / optBudgetGain P₀ P₁ m z (max 1 c) := by rfl

/-- Unconditional probability range `limitedRandStepProb P₀ P₁ z c k ∈ [0, 1]`. -/
theorem limitedRandStepProb_mem_Icc (P₀ P₁ : Measure X) (z c : ℝ) (k : ℕ) :
    limitedRandStepProb P₀ P₁ z c k ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [limitedRandStepProb_def]; dsimp only
  by_cases h : c ≤ 0 ∨ (k = 0 ∧ c < 1)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    cases k with
    | zero => simp
    | succ m =>
      dsimp only
      by_cases hc : 1 ≤ c ∧ contCondition P₀ P₁ z c (m + 1)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        push Not at h
        have hcb : c ≤ optBudgetGain P₀ P₁ m z (max 1 c) :=
          (le_max_right 1 c).trans ((le_max_right 1 (max 1 c)).trans
            (max_one_le_optBudgetGain P₀ P₁ m z (max 1 c)))
        have hbpos : 0 < optBudgetGain P₀ P₁ m z (max 1 c) := h.1.trans_le hcb
        exact ⟨sub_nonneg.mpr ((div_le_one hbpos).mpr hcb),
          sub_le_self 1 (div_nonneg h.1.le hbpos.le)⟩

/-- Repaired Markov state transition `(z_{t+1}, c_{t+1}, k_{t+1})` for Theorem 4.4. -/
noncomputable def limitedRandStepState (P₀ P₁ : Measure X) (z c : ℝ) (k : ℕ) (x₀ : X) :
    ℝ × ℝ × ℕ :=
  let _ := Classical.propDecidable
  let z' := z * stepLR P₀ P₁ x₀
  if c ≤ 0 ∨ (k = 0 ∧ c < 1) then (z', 0, k)
  else match k with
    | 0 => (z', c - 1, 0)
    | m + 1 =>
      if 1 ≤ c ∧ contCondition P₀ P₁ z c (m + 1) then (z', c - 1, m + 1)
      else (z', optBudgetGain P₀ P₁ m z (max 1 c) - 1, m)

/-- Definitional unfolding of `limitedRandStepState`. -/
theorem limitedRandStepState_def (P₀ P₁ : Measure X) (z c : ℝ) (k : ℕ) (x₀ : X) :
    limitedRandStepState P₀ P₁ z c k x₀ =
      let _ := Classical.propDecidable
      let z' := z * stepLR P₀ P₁ x₀
      if c ≤ 0 ∨ (k = 0 ∧ c < 1) then (z', 0, k)
      else match k with
        | 0 => (z', c - 1, 0)
        | m + 1 =>
          if 1 ≤ c ∧ contCondition P₀ P₁ z c (m + 1) then (z', c - 1, m + 1)
          else (z', optBudgetGain P₀ P₁ m z (max 1 c) - 1, m) := by rfl

@[simp, grind =]
theorem limitedRandStepState_fst (P₀ P₁ : Measure X) (z c : ℝ) (k : ℕ) (x₀ : X) :
    (limitedRandStepState P₀ P₁ z c k x₀).1 = z * stepLR P₀ P₁ x₀ := by
  classical
  rw [limitedRandStepState_def]; dsimp only
  by_cases h : c ≤ 0 ∨ (k = 0 ∧ c < 1)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    cases k with | zero => rfl | succ m => dsimp only; split_ifs <;> rfl

/-- Nonnegativity of the updated likelihood-ratio state `z_{t+1}` whenever `0 ≤ z`. -/
theorem limitedRandStepState_nonneg_z (P₀ P₁ : Measure X) {z : ℝ} (hz : 0 ≤ z)
    (c : ℝ) (k : ℕ) (x₀ : X) :
    0 ≤ (limitedRandStepState P₀ P₁ z c k x₀).1 := by
  rw [limitedRandStepState_fst]; exact mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)

/-- Unconditional nonnegativity of the updated budget state `c_{t+1}`. -/
theorem limitedRandStepState_nonneg_c (P₀ P₁ : Measure X) (z c : ℝ) (k : ℕ) (x₀ : X) :
    0 ≤ (limitedRandStepState P₀ P₁ z c k x₀).2.1 := by
  classical
  rw [limitedRandStepState_def]; dsimp only
  by_cases h : c ≤ 0 ∨ (k = 0 ∧ c < 1)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    cases k with
    | zero => push Not at h; exact sub_nonneg.mpr (h.2 rfl)
    | succ m =>
      dsimp only
      by_cases hc : 1 ≤ c ∧ contCondition P₀ P₁ z c (m + 1)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact sub_nonneg.mpr hc.1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        exact sub_nonneg.mpr ((le_max_left 1 (max 1 c)).trans
          (max_one_le_optBudgetGain P₀ P₁ m z (max 1 c)))

/-- Prefix-indexed Markov state `(z_t, c_t, k_t)` of the repaired Theorem 4.4 policy. -/
noncomputable def limitedRandState (P₀ P₁ : Measure X) (z₀ c₀ : ℝ) (k₀ : ℕ) :
    (t : ℕ) → (Fin t → X) → ℝ × ℝ × ℕ
  | 0, _ => (z₀, c₀, k₀)
  | t + 1, u =>
    let s := limitedRandState P₀ P₁ z₀ c₀ k₀ t (Fin.init u)
    limitedRandStepState P₀ P₁ s.1 s.2.1 s.2.2 (u (Fin.last t))

@[simp, grind =]
theorem limitedRandState_zero (P₀ P₁ : Measure X) (z₀ c₀ : ℝ) (k₀ : ℕ) (u : Fin 0 → X) :
    limitedRandState P₀ P₁ z₀ c₀ k₀ 0 u = (z₀, c₀, k₀) := by rfl

@[simp, grind =]
theorem limitedRandState_succ (P₀ P₁ : Measure X) (z₀ c₀ : ℝ) (k₀ : ℕ) (t : ℕ)
    (u : Fin (t + 1) → X) :
    limitedRandState P₀ P₁ z₀ c₀ k₀ (t + 1) u =
      let s := limitedRandState P₀ P₁ z₀ c₀ k₀ t (Fin.init u)
      limitedRandStepState P₀ P₁ s.1 s.2.1 s.2.2 (u (Fin.last t)) := by rfl

/-- Shift invariance of `limitedRandState` under prepending `x₀` to `u`. -/
theorem limitedRandState_cons (P₀ P₁ : Measure X) (z₀ c₀ : ℝ) (k₀ : ℕ) (t : ℕ) (x₀ : X)
    (u : Fin t → X) :
    limitedRandState P₀ P₁ z₀ c₀ k₀ (t + 1) (Fin.cons x₀ u) =
      let s₁ := limitedRandStepState P₀ P₁ z₀ c₀ k₀ x₀
      limitedRandState P₀ P₁ s₁.1 s₁.2.1 s₁.2.2 t u := by
  induction t with
  | zero =>
    have hinit : Fin.init (Fin.cons (α := fun _ ↦ X) x₀ u) = u := funext fun i ↦ Fin.elim0 i
    rw [limitedRandState_succ, hinit]; rfl
  | succ t ih =>
    have hinit : Fin.init (Fin.cons (α := fun _ ↦ X) x₀ u) =
        Fin.cons (α := fun _ ↦ X) x₀ (Fin.init u) := by
      funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
    have hlast : Fin.cons (α := fun _ ↦ X) x₀ u (Fin.last (t + 1)) = u (Fin.last t) := rfl
    rw [limitedRandState_succ, hinit, hlast, ih, limitedRandState_succ]

/-- Nonnegativity of `z_t` along `limitedRandState` when `0 ≤ z₀`. -/
theorem limitedRandState_nonneg_z (P₀ P₁ : Measure X) {z₀ : ℝ} (hz₀ : 0 ≤ z₀)
    (c₀ : ℝ) (k₀ t : ℕ) (u : Fin t → X) :
    0 ≤ (limitedRandState P₀ P₁ z₀ c₀ k₀ t u).1 := by
  induction t with
  | zero => simpa using hz₀
  | succ t ih => exact limitedRandStepState_nonneg_z P₀ P₁ (ih (Fin.init u)) _ _ _

/-- Nonnegativity of `c_t` along `limitedRandState` when `0 ≤ c₀`. -/
theorem limitedRandState_nonneg_c (P₀ P₁ : Measure X) (z₀ : ℝ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (k₀ t : ℕ) (u : Fin t → X) :
    0 ≤ (limitedRandState P₀ P₁ z₀ c₀ k₀ t u).2.1 := by
  cases t with
  | zero => simpa using hc₀
  | succ t => exact limitedRandStepState_nonneg_c P₀ P₁ _ _ _ _

private lemma measurable_stopBranch_clamp (k : ℕ) :
    MeasurableSet {p : ℝ × ℝ | max 0 p.2 ≤ 0 ∨ (k = 0 ∧ max 0 p.2 < 1)} := by
  have h1 : MeasurableSet {p : ℝ × ℝ | max 0 p.2 ≤ 0} :=
    measurableSet_le measurable_max0_snd measurable_const
  have h2 : MeasurableSet {p : ℝ × ℝ | k = 0 ∧ max 0 p.2 < 1} := by
    by_cases hk : k = 0
    · simpa only [hk, true_and] using measurableSet_lt measurable_max0_snd measurable_const
    · simp [hk]
  exact h1.union h2

private lemma measurable_cond_clamp {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (m : ℕ) :
    MeasurableSet {p : ℝ × ℝ |
      1 ≤ max 0 p.2 ∧ contCondition P₀ P₁ (max 0 p.1) (max 0 p.2) (m + 1)} := by
  have h_eq : {p : ℝ × ℝ |
        1 ≤ max 0 p.2 ∧ contCondition P₀ P₁ (max 0 p.1) (max 0 p.2) (m + 1)} =
      {p : ℝ × ℝ | 1 ≤ p.2} ∩
        {p : ℝ × ℝ | contCondition P₀ P₁ (max 0 p.1) (max 1 p.2) (m + 1)} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hp1, h2⟩ ↦ ?_⟩
    · have hp1 : 1 ≤ p.2 := (le_max_iff.mp h1).resolve_left (by norm_num)
      rw [max_eq_right (zero_le_one.trans hp1)] at h2
      exact ⟨hp1, by rw [max_eq_right hp1]; exact h2⟩
    · rw [max_eq_right hp1] at h2
      exact ⟨hp1.trans (le_max_right 0 p.2), by rw [max_eq_right (zero_le_one.trans hp1)]; exact h2⟩
  rw [h_eq]
  exact (measurableSet_le measurable_const measurable_snd).inter
    (measurable_contCondition_clamp hP m)

private lemma measurable_limitedRandStepProb_clamp {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (k : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ limitedRandStepProb P₀ P₁ (max 0 p.1) (max 0 p.2) k) := by
  classical
  cases k with
  | zero => exact Measurable.ite (measurable_stopBranch_clamp 0) measurable_const measurable_const
  | succ m =>
    have hopt : Measurable (fun p : ℝ × ℝ ↦
        1 - max 0 p.2 / optBudgetGain P₀ P₁ m (max 0 p.1) (max 1 (max 0 p.2))) :=
      measurable_const.sub (measurable_max0_snd.div ((measurable_optBudgetGain hP m).comp
        (measurable_max0_fst.prodMk (measurable_max1_snd.comp (measurable_fst.prodMk
          measurable_max0_snd)))))
    exact Measurable.ite (measurable_stopBranch_clamp (m + 1)) measurable_const
      (Measurable.ite (measurable_cond_clamp hP m) measurable_const hopt)

private lemma measurable_limitedRandStepState_clamp {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (k : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × X ↦
      limitedRandStepState P₀ P₁ (max 0 q.1.1) (max 0 q.1.2) k q.2) := by
  classical
  have hz' : Measurable (fun q : (ℝ × ℝ) × X ↦ max 0 q.1.1 * stepLR P₀ P₁ q.2) :=
    (measurable_max0_fst.comp measurable_fst).mul ((measurable_stepLR P₀ P₁).comp measurable_snd)
  have hc0 : Measurable (fun q : (ℝ × ℝ) × X ↦ max 0 q.1.2) :=
    measurable_max0_snd.comp measurable_fst
  have h0 : MeasurableSet {q : (ℝ × ℝ) × X | max 0 q.1.2 ≤ 0 ∨ (k = 0 ∧ max 0 q.1.2 < 1)} :=
    measurable_fst (measurable_stopBranch_clamp k)
  cases k with
  | zero =>
    exact Measurable.ite h0 (hz'.prodMk (measurable_const.prodMk measurable_const))
      (hz'.prodMk ((hc0.sub measurable_const).prodMk measurable_const))
  | succ m =>
    have hopt : Measurable (fun q : (ℝ × ℝ) × X ↦
        optBudgetGain P₀ P₁ m (max 0 q.1.1) (max 1 (max 0 q.1.2)) - 1) :=
      ((measurable_optBudgetGain hP m).comp ((measurable_max0_fst.comp measurable_fst).prodMk
        ((measurable_max1_snd.comp (measurable_fst.prodMk measurable_max0_snd)).comp
          measurable_fst))).sub measurable_const
    exact Measurable.ite h0 (hz'.prodMk (measurable_const.prodMk measurable_const))
      (Measurable.ite (measurable_fst (measurable_cond_clamp hP m))
        (hz'.prodMk ((hc0.sub measurable_const).prodMk measurable_const))
        (hz'.prodMk (hopt.prodMk measurable_const)))

private lemma measurable_limitedRandState {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z₀ c₀ : ℝ} (hz₀ : 0 ≤ z₀) (hc₀ : 0 ≤ c₀)
    (k₀ t : ℕ) : Measurable (limitedRandState P₀ P₁ z₀ c₀ k₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hfin : Measurable (fun u : Fin (t + 1) → X ↦ (Fin.init u : Fin t → X)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc
    have hstep_clamp : Measurable (fun p : (ℝ × ℝ × ℕ) × X ↦
        limitedRandStepState P₀ P₁ (max 0 p.1.1) (max 0 p.1.2.1) p.1.2.2 p.2) :=
      measurable_piecewise_nat (fun p : (ℝ × ℝ × ℕ) × X ↦ p.1.2.2)
        (measurable_snd.comp (measurable_snd.comp measurable_fst))
        (fun p : (ℝ × ℝ × ℕ) × X ↦ ((p.1.1, p.1.2.1), p.2))
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_fst)) |>.prodMk measurable_snd)
        (fun k (q : (ℝ × ℝ) × X) ↦
          limitedRandStepState P₀ P₁ (max 0 q.1.1) (max 0 q.1.2) k q.2)
        (measurable_limitedRandStepState_clamp hP)
    have h_eq : limitedRandState P₀ P₁ z₀ c₀ k₀ (t + 1) = fun u ↦ limitedRandStepState P₀ P₁
        (max 0 (limitedRandState P₀ P₁ z₀ c₀ k₀ t (Fin.init u)).1)
        (max 0 (limitedRandState P₀ P₁ z₀ c₀ k₀ t (Fin.init u)).2.1)
        (limitedRandState P₀ P₁ z₀ c₀ k₀ t (Fin.init u)).2.2 (u (Fin.last t)) := funext fun u ↦ by
      rw [limitedRandState_succ,
        max_eq_right (limitedRandState_nonneg_z P₀ P₁ hz₀ c₀ k₀ t (Fin.init u)),
        max_eq_right (limitedRandState_nonneg_c P₀ P₁ z₀ hc₀ k₀ t (Fin.init u))]
    rw [h_eq]; exact hstep_clamp.comp ((ih.comp hfin).prodMk (measurable_pi_apply (Fin.last t)))

/-- Repaired optimal limited-randomness `StoppingPolicy X` of Theorem 4.4 (`\psi_{k, t}^*`). -/
noncomputable def limitedRandPolicy (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (z₀ c₀ : ℝ) (k₀ : ℕ)
    (hz₀ : 0 ≤ z₀) (hc₀ : 0 ≤ c₀) : StoppingPolicy X where
  prob t u :=
    let s := limitedRandState P₀ P₁ z₀ c₀ k₀ t u
    limitedRandStepProb P₀ P₁ s.1 s.2.1 s.2.2
  measurable_prob t := by
    have hstep_clamp : Measurable (fun s : ℝ × ℝ × ℕ ↦
        limitedRandStepProb P₀ P₁ (max 0 s.1) (max 0 s.2.1) s.2.2) :=
      measurable_piecewise_nat (fun s : ℝ × ℝ × ℕ ↦ s.2.2)
        (measurable_snd.comp measurable_snd) (fun s : ℝ × ℝ × ℕ ↦ (s.1, s.2.1))
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
        (fun k (p : ℝ × ℝ) ↦ limitedRandStepProb P₀ P₁ (max 0 p.1) (max 0 p.2) k)
        (measurable_limitedRandStepProb_clamp hP)
    have h_eq : (fun u : Fin t → X ↦
        let s := limitedRandState P₀ P₁ z₀ c₀ k₀ t u
        limitedRandStepProb P₀ P₁ s.1 s.2.1 s.2.2) = fun u ↦ limitedRandStepProb P₀ P₁
          (max 0 (limitedRandState P₀ P₁ z₀ c₀ k₀ t u).1)
          (max 0 (limitedRandState P₀ P₁ z₀ c₀ k₀ t u).2.1)
          (limitedRandState P₀ P₁ z₀ c₀ k₀ t u).2.2 := funext fun u ↦ by
      dsimp only
      rw [max_eq_right (limitedRandState_nonneg_z P₀ P₁ hz₀ c₀ k₀ t u),
        max_eq_right (limitedRandState_nonneg_c P₀ P₁ z₀ hc₀ k₀ t u)]
    rw [h_eq]; exact hstep_clamp.comp (measurable_limitedRandState hP hz₀ hc₀ k₀ t)
  prob_mem_Icc t u := limitedRandStepProb_mem_Icc _ _ _ _ _

@[simp, grind =]
theorem limitedRandPolicy_prob (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (z₀ c₀ : ℝ) (k₀ : ℕ)
    (hz₀ : 0 ≤ z₀) (hc₀ : 0 ≤ c₀) (t : ℕ) (u : Fin t → X) :
    (limitedRandPolicy P₀ P₁ hP z₀ c₀ k₀ hz₀ hc₀).prob t u =
      let s := limitedRandState P₀ P₁ z₀ c₀ k₀ t u
      limitedRandStepProb P₀ P₁ s.1 s.2.1 s.2.2 := by rfl

@[grind =]
theorem limitedRandPolicy_prob_zero (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (z₀ c₀ : ℝ) (k₀ : ℕ)
    (hz₀ : 0 ≤ z₀) (hc₀ : 0 ≤ c₀) (u : Fin 0 → X) :
    (limitedRandPolicy P₀ P₁ hP z₀ c₀ k₀ hz₀ hc₀).prob 0 u =
      limitedRandStepProb P₀ P₁ z₀ c₀ k₀ := by rfl

/-- Markov shift identity: shifting `limitedRandPolicy` by observation `x₀` yields
`limitedRandPolicy` at the updated state `(z₁, c₁, k₁) = limitedRandStepState P₀ P₁ z₀ c₀ k₀ x₀`.
-/
theorem shiftStoppingPolicy_limitedRandPolicy (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (z₀ c₀ : ℝ) (k₀ : ℕ)
    (hz₀ : 0 ≤ z₀) (hc₀ : 0 ≤ c₀) (x₀ : X) :
    shiftStoppingPolicy (limitedRandPolicy P₀ P₁ hP z₀ c₀ k₀ hz₀ hc₀) x₀ =
      limitedRandPolicy P₀ P₁ hP
        (limitedRandStepState P₀ P₁ z₀ c₀ k₀ x₀).1
        (limitedRandStepState P₀ P₁ z₀ c₀ k₀ x₀).2.1
        (limitedRandStepState P₀ P₁ z₀ c₀ k₀ x₀).2.2
        (limitedRandStepState_nonneg_z P₀ P₁ hz₀ c₀ k₀ x₀)
        (limitedRandStepState_nonneg_c P₀ P₁ z₀ c₀ k₀ x₀) := by
  ext t u
  rw [shiftStoppingPolicy_prob, limitedRandPolicy_prob, limitedRandPolicy_prob,
    limitedRandState_cons]

/-- Strict inequality `c < optBudgetGain P₀ P₁ m z (max 1 c)` when `0 < c` and
`¬(1 ≤ c ∧ contCondition P₀ P₁ z c (m + 1))`, ensuring the step probability lies strictly in
`(0, 1)`. -/
theorem lt_optBudgetGain_of_not_contCondition {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z) (hc0 : 0 < c) {m : ℕ}
    (hnc : ¬(1 ≤ c ∧ contCondition P₀ P₁ z c (m + 1))) :
    c < optBudgetGain P₀ P₁ m z (max 1 c) := by
  by_cases hc1 : c < 1
  · exact hc1.trans_le ((le_max_left 1 c).trans ((le_max_right 1 (max 1 c)).trans
      (max_one_le_optBudgetGain P₀ P₁ m z (max 1 c))))
  · have hcge : 1 ≤ c := le_of_not_gt hc1
    have hcont_false : ¬contCondition P₀ P₁ z c (m + 1) := fun h ↦ hnc ⟨hcge, h⟩
    rw [contCondition_succ] at hcont_false
    have hlt_int := lt_of_not_ge hcont_false
    have hint_mono :
        ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (c - 1) (m + 1) ∂P₀ ≤
        ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (c - 1) m ∂P₀ :=
      integral_mono (integrable_finiteRandStoppingCost_stepLR hP hz (c - 1) (m + 1))
        (integrable_finiteRandStoppingCost_stepLR hP hz (c - 1) m)
        fun x₀ ↦ antitone_finiteRandStoppingCost_k P₀ P₁
          (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) (c - 1) (Nat.le_succ m)
    have hlt_gain : randGain P₀ P₁ m z c < supRandGain P₀ P₁ m z c := by
      rw [randGain_apply, div_lt_iff₀ hc0]; linarith
    have hcb := (le_max_right 1 c).trans ((le_max_right 1 (max 1 c)).trans
      (max_one_le_optBudgetGain P₀ P₁ m z (max 1 c)))
    have hne : optBudgetGain P₀ P₁ m z (max 1 c) ≠ c := fun h ↦ by
      have hopt := randGain_optBudgetGain hP m hz (le_max_left 1 c)
      rw [h, max_eq_right hcge] at hopt; linarith
    exact lt_of_le_of_ne hcb hne.symm

private lemma hasFiniteRandomizations_of_prob_zero_eq_one {ψ : StoppingPolicy X}
    (h1 : ψ.prob 0 Fin.elim0 = 1) : HasFiniteRandomizations ψ 0 := by
  rw [hasFiniteRandomizations_iff]; intro x N
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro (t | t) _ ⟨hsurv, hmem⟩
  · rw [seqPrefix_zero_eq, h1] at hmem; exact lt_irrefl 1 hmem.2
  · rw [survivalProb_succ_eq_mul_shift, seqPrefix_zero_eq, h1, sub_self, zero_mul] at hsurv
    exact lt_irrefl 0 hsurv

private lemma hasFiniteRandomizations_of_shift {ψ : StoppingPolicy X} {k : ℕ}
    (h0 : ψ.prob 0 Fin.elim0 = 0 → ∀ x₀, HasFiniteRandomizations (shiftStoppingPolicy ψ x₀) k)
    (hk : ψ.prob 0 Fin.elim0 ≠ 0 → ∃ m, k = m + 1 ∧
      ∀ x₀, HasFiniteRandomizations (shiftStoppingPolicy ψ x₀) m) :
    HasFiniteRandomizations ψ k := by
  let Φ := shiftStoppingPolicy ψ
  have hΦ : ∀ t, Measurable (fun u : Fin (t + 1) → X ↦ (Φ (u 0)).prob t (Fin.tail u)) :=
    fun t ↦ by
      have h_eq : (fun u : Fin (t + 1) → X ↦ (Φ (u 0)).prob t (Fin.tail u)) = ψ.prob (t + 1) :=
        funext fun u ↦ by rw [shiftStoppingPolicy_prob, Fin.cons_self_tail]
      rw [h_eq]; exact ψ.measurable_prob (t + 1)
  have hcons : ∀ p₀ (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1), ψ.prob 0 Fin.elim0 = p₀ →
      ψ = consStoppingPolicy p₀ hp₀ Φ hΦ := fun p₀ hp₀ hp ↦ by
    ext t u; cases t with
    | zero => rw [Subsingleton.elim u Fin.elim0, hp, consStoppingPolicy_prob_zero]
    | succ t => rw [consStoppingPolicy_prob_succ, shiftStoppingPolicy_prob, Fin.cons_self_tail]
  by_cases hz : ψ.prob 0 Fin.elim0 = 0
  · have h0' : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    rw [hcons 0 h0' hz]; exact hasFiniteRandomizations_consStoppingPolicy_zero h0' Φ hΦ (h0 hz)
  · obtain ⟨m, rfl, hm⟩ := hk hz
    rw [hcons _ (ψ.prob_mem_Icc 0 Fin.elim0) rfl]
    exact hasFiniteRandomizations_consStoppingPolicy _ Φ hΦ hm

private lemma condExpectedSampleSize_of_prob_zero_eq_one {ψ : StoppingPolicy X}
    (h1 : ψ.prob 0 Fin.elim0 = 1) (x : ℕ → X) : condExpectedSampleSize ψ x = 0 := by
  rw [condExpectedSampleSize_eq_mul_add_shift, seqPrefix_zero_eq, h1, sub_self,
    ENNReal.ofReal_zero, zero_mul]

private lemma floor_eq_floor_sub_one_add_one {c : ℝ} (hc : 1 ≤ c) :
    ⌊c⌋₊ = ⌊c - 1⌋₊ + 1 :=
  (Nat.floor_eq_iff (zero_le_one.trans hc)).mpr
    ⟨by push_cast; linarith [Nat.floor_le (sub_nonneg.mpr hc)],
      by push_cast; linarith [Nat.lt_floor_add_one (c - 1)]⟩

private lemma floor_sub_one_lt {c : ℝ} (hc : 1 ≤ c) : ⌊c - 1⌋₊ < ⌊c⌋₊ := by
  rw [floor_eq_floor_sub_one_add_one hc]; omega

private lemma shiftStoppingPolicy_limitedRandPolicy_eq {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z)
    (hc : 0 ≤ c) (k : ℕ) {z₁ c₁ : ℝ} {k₁ : ℕ} (hz₁ : 0 ≤ z₁) (hc₁ : 0 ≤ c₁) (x₀ : X)
    (hs : limitedRandStepState P₀ P₁ z c k x₀ = (z₁, c₁, k₁)) :
    shiftStoppingPolicy (limitedRandPolicy P₀ P₁ hP z c k hz hc) x₀ =
      limitedRandPolicy P₀ P₁ hP z₁ c₁ k₁ hz₁ hc₁ := by
  rw [shiftStoppingPolicy_limitedRandPolicy]
  congr 1; exacts [congrArg Prod.fst hs, congrArg (fun p ↦ p.2.1) hs,
    congrArg (fun p ↦ p.2.2) hs]

private lemma limitedRandPolicy_spec {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (k : ℕ) :
    ∀ (n : ℕ) (z c : ℝ) (hz : 0 ≤ z) (hc : 0 ≤ c), ⌊c⌋₊ = n →
      let ψ := limitedRandPolicy P₀ P₁ hP z c k hz hc
      HasFiniteRandomizations ψ k ∧
      (∀ x, condExpectedSampleSize ψ x ≤ ENNReal.ofReal c) ∧
      ((1 ≤ k ∨ ∃ N : ℕ, c = (N : ℝ)) → ∀ x, condExpectedSampleSize ψ x = ENNReal.ofReal c) ∧
      stoppingCost P₀ P₁ z ψ = finiteRandStoppingCost P₀ P₁ z c k := by
  classical
  induction k with
  | zero =>
    intro n; induction n using Nat.strongRecOn with
    | ind n ihn =>
      intro z c hz hc hfl; dsimp only
      let ψ := limitedRandPolicy P₀ P₁ hP z c 0 hz hc
      by_cases hc1 : c < 1
      · have hprob1 : ψ.prob 0 Fin.elim0 = 1 := by
          rw [limitedRandPolicy_prob_zero, limitedRandStepProb_def]; dsimp only
          rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr ⟨rfl, hc1⟩))]
        have hfl0 : ⌊c⌋₊ = 0 := (Nat.floor_eq_iff hc).mpr ⟨by simpa using hc, by simpa using hc1⟩
        refine ⟨hasFiniteRandomizations_of_prob_zero_eq_one hprob1, fun x ↦ by
            rw [condExpectedSampleSize_of_prob_zero_eq_one hprob1 x]; exact zero_le,
          fun hcond x ↦ ?_, ?_⟩
        · rcases hcond with hk1 | ⟨N, rfl⟩
          · omega
          · have hN0 : N = 0 :=
              by_contra fun hN ↦ absurd (by exact_mod_cast Nat.pos_of_ne_zero hN : (1 : ℝ) ≤ N)
                (not_le.mpr hc1)
            subst hN0; rw [condExpectedSampleSize_of_prob_zero_eq_one hprob1 x]; simp
        · rw [stoppingCost_eq_one_step P₀ P₁ hz ψ, hprob1, one_mul, sub_self, zero_mul, add_zero,
            finiteRandStoppingCost_zero hP hz hc, hfl0,
            stoppingCost_eq_kwCap_of_mem_feasibleStoppingPolicies_zero P₀ P₁ z
              (fixedSampleStoppingPolicy_mem_feasibleStoppingPolicies (by simp))]
      · have hc_ge1 : 1 ≤ c := le_of_not_gt hc1
        have hnot : ¬(c ≤ 0 ∨ (0 = 0 ∧ c < 1)) := by push Not; exact ⟨by linarith, fun _ ↦ hc_ge1⟩
        have hprob0 : ψ.prob 0 Fin.elim0 = 0 := by
          rw [limitedRandPolicy_prob_zero, limitedRandStepProb_def]; dsimp only
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
        have hc1_nonneg : 0 ≤ c - 1 := sub_nonneg.mpr hc_ge1
        have hshift_eq : ∀ x₀, shiftStoppingPolicy ψ x₀ =
            limitedRandPolicy P₀ P₁ hP (z * stepLR P₀ P₁ x₀) (c - 1) 0
              (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) hc1_nonneg := fun x₀ ↦
          shiftStoppingPolicy_limitedRandPolicy_eq hP hz hc 0 _ hc1_nonneg x₀
            (by rw [limitedRandStepState_def]; dsimp only
                rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)])
        have hih := fun x₀ ↦ ihn ⌊c - 1⌋₊ (hfl ▸ floor_sub_one_lt hc_ge1)
          (z * stepLR P₀ P₁ x₀) (c - 1) (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) hc1_nonneg rfl
        have hass_le : ∀ x, condExpectedSampleSize ψ x ≤ ENNReal.ofReal c := fun x ↦ by
          rw [condExpectedSampleSize_eq_mul_add_shift, seqPrefix_zero_eq, hprob0, sub_zero,
            ENNReal.ofReal_one, one_mul, hshift_eq (x 0)]
          refine (add_le_add_right ((hih (x 0)).2.1 (tailSeq x)) 1).trans_eq ?_
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hc1_nonneg]; congr 1; ring
        have hass_eq : (1 ≤ 0 ∨ ∃ N : ℕ, c = (N : ℝ)) →
            ∀ x, condExpectedSampleSize ψ x = ENNReal.ofReal c := by
          rintro (hk1 | ⟨N, rfl⟩) x
          · omega
          · have hN1 : 1 ≤ N := by exact_mod_cast hc_ge1
            rw [condExpectedSampleSize_eq_mul_add_shift, seqPrefix_zero_eq, hprob0, sub_zero,
              ENNReal.ofReal_one, one_mul, hshift_eq (x 0),
              (hih (x 0)).2.2.1 (Or.inr ⟨N - 1, by rw [Nat.cast_sub hN1, Nat.cast_one]⟩)
                (tailSeq x), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hc1_nonneg]
            congr 1; ring
        have hcost : stoppingCost P₀ P₁ z ψ = finiteRandStoppingCost P₀ P₁ z c 0 := by
          have hint : ∫ x₀, stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (shiftStoppingPolicy ψ x₀)
              ∂P₀ = ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (c - 1) 0 ∂P₀ :=
            integral_congr_ae (Eventually.of_forall fun x₀ ↦ by
              dsimp only; rw [hshift_eq x₀]; exact (hih x₀).2.2.2)
          rw [stoppingCost_eq_one_step P₀ P₁ hz ψ, hprob0, zero_mul, sub_zero, one_mul, zero_add,
            hint, finiteRandStoppingCost_zero hP hz hc, floor_eq_floor_sub_one_add_one hc_ge1,
            stoppingCost_eq_one_step P₀ P₁ hz (fixedSampleStoppingPolicy X (⌊c - 1⌋₊ + 1)),
            show (fixedSampleStoppingPolicy X (⌊c - 1⌋₊ + 1)).prob 0 Fin.elim0 = 0 by
              simp [fixedSampleStoppingPolicy_prob], zero_mul, sub_zero, one_mul, zero_add]
          refine integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
          have hfs : shiftStoppingPolicy (fixedSampleStoppingPolicy X (⌊c - 1⌋₊ + 1)) x₀ =
              fixedSampleStoppingPolicy X ⌊c - 1⌋₊ := by
            ext t u; simp [shiftStoppingPolicy_prob, fixedSampleStoppingPolicy_prob]
          dsimp only; rw [hfs, ← finiteRandStoppingCost_zero hP
            (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) hc1_nonneg]
        exact ⟨hasFiniteRandomizations_of_shift
            (fun _ x₀ ↦ by rw [hshift_eq x₀]; exact (hih x₀).1) (fun h ↦ absurd hprob0 h),
          hass_le, hass_eq, hcost⟩
  | succ m ihk =>
    intro n; induction n using Nat.strongRecOn with
    | ind n ihn =>
      intro z c hz hc hfl; dsimp only
      let ψ := limitedRandPolicy P₀ P₁ hP z c (m + 1) hz hc
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · have hprob1 : ψ.prob 0 Fin.elim0 = 1 := by
          rw [limitedRandPolicy_prob_zero, limitedRandStepProb_def]; dsimp only
          rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl le_rfl))]
        exact ⟨hasFiniteRandomizations_mono (Nat.zero_le _)
            (hasFiniteRandomizations_of_prob_zero_eq_one hprob1),
          fun x ↦ by rw [condExpectedSampleSize_of_prob_zero_eq_one hprob1 x]; exact zero_le,
          fun _ x ↦ by rw [condExpectedSampleSize_of_prob_zero_eq_one hprob1 x]; simp,
          by rw [stoppingCost_eq_one_step P₀ P₁ hz ψ, hprob1, one_mul, sub_self, zero_mul,
              add_zero, finiteRandStoppingCost_zero_right]⟩
      · have hnot0 : ¬(c ≤ 0 ∨ (m + 1 = 0 ∧ c < 1)) := by
          push Not; exact ⟨hc_pos, fun h ↦ absurd h (Nat.succ_ne_zero m)⟩
        by_cases hcont : 1 ≤ c ∧ contCondition P₀ P₁ z c (m + 1)
        · have hprob0 : ψ.prob 0 Fin.elim0 = 0 := by
            rw [limitedRandPolicy_prob_zero, limitedRandStepProb_def]; dsimp only
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot0),
              ite_eq_left_of_eq_true _ _ (eq_true hcont)]
          have hc1_nonneg : 0 ≤ c - 1 := sub_nonneg.mpr hcont.1
          have hshift_eq : ∀ x₀, shiftStoppingPolicy ψ x₀ =
              limitedRandPolicy P₀ P₁ hP (z * stepLR P₀ P₁ x₀) (c - 1) (m + 1)
                (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) hc1_nonneg := fun x₀ ↦
            shiftStoppingPolicy_limitedRandPolicy_eq hP hz hc (m + 1) _ hc1_nonneg x₀
              (by rw [limitedRandStepState_def]; dsimp only
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot0),
                    ite_eq_left_of_eq_true _ _ (eq_true hcont)])
          have hih := fun x₀ ↦ ihn ⌊c - 1⌋₊ (hfl ▸ floor_sub_one_lt hcont.1)
            (z * stepLR P₀ P₁ x₀) (c - 1) (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) hc1_nonneg rfl
          have hess : ∀ x, condExpectedSampleSize ψ x = ENNReal.ofReal c := fun x ↦ by
            rw [condExpectedSampleSize_eq_mul_add_shift, seqPrefix_zero_eq, hprob0, sub_zero,
              ENNReal.ofReal_one, one_mul, hshift_eq (x 0),
              (hih (x 0)).2.2.1 (Or.inl (Nat.succ_le_succ (Nat.zero_le m))) (tailSeq x),
              ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hc1_nonneg]
            congr 1; ring
          have hcost : stoppingCost P₀ P₁ z ψ = finiteRandStoppingCost P₀ P₁ z c (m + 1) := by
            have hint : ∫ x₀, stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (shiftStoppingPolicy ψ x₀)
                ∂P₀ = ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (c - 1)
                  (m + 1) ∂P₀ := integral_congr_ae (Eventually.of_forall fun x₀ ↦ by
                dsimp only; rw [hshift_eq x₀]; exact (hih x₀).2.2.2)
            rw [stoppingCost_eq_one_step P₀ P₁ hz ψ, hprob0, zero_mul, sub_zero, one_mul,
              zero_add, hint,
              ← finiteRandStoppingCost_succ_eq_integral_of_contCondition hP hz hcont.1 hcont.2]
          exact ⟨hasFiniteRandomizations_of_shift
              (fun _ x₀ ↦ by rw [hshift_eq x₀]; exact (hih x₀).1) (fun h ↦ absurd hprob0 h),
            fun x ↦ (hess x).le, fun _ ↦ hess, hcost⟩
        · let bStar := optBudgetGain P₀ P₁ m z (max 1 c)
          have hb_gt : c < bStar := lt_optBudgetGain_of_not_contCondition hP hz hc_pos hcont
          have hb_ge1 : 1 ≤ bStar :=
            (le_max_left 1 (max 1 c)).trans (max_one_le_optBudgetGain P₀ P₁ m z (max 1 c))
          have hb_pos : 0 < bStar := zero_lt_one.trans_le hb_ge1
          have hb1_nonneg : 0 ≤ bStar - 1 := sub_nonneg.mpr hb_ge1
          have hprob : ψ.prob 0 Fin.elim0 = 1 - c / bStar := by
            rw [limitedRandPolicy_prob_zero, limitedRandStepProb_def]; dsimp only
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot0),
              ite_eq_right_of_eq_false _ _ (eq_false hcont)]
          have hshift_eq : ∀ x₀, shiftStoppingPolicy ψ x₀ =
              limitedRandPolicy P₀ P₁ hP (z * stepLR P₀ P₁ x₀) (bStar - 1) m
                (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) hb1_nonneg := fun x₀ ↦
            shiftStoppingPolicy_limitedRandPolicy_eq hP hz hc (m + 1) _ hb1_nonneg x₀
              (by rw [limitedRandStepState_def]; dsimp only
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot0),
                    ite_eq_right_of_eq_false _ _ (eq_false hcont)])
          have hih := fun x₀ ↦ ihk ⌊bStar - 1⌋₊ (z * stepLR P₀ P₁ x₀) (bStar - 1)
            (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) hb1_nonneg rfl
          have hkm : 1 ≤ m ∨ ∃ N : ℕ, bStar - 1 = (N : ℝ) := by
            cases m with
            | zero =>
              right
              have h_int : bStar ≠ max 1 c ∨ ∃ k : ℕ, max 1 c = (k : ℝ) := by
                by_cases hc1 : c < 1
                · right; exact ⟨1, by rw [max_eq_left hc1.le, Nat.cast_one]⟩
                · left; rw [max_eq_right (le_of_not_gt hc1)]; exact hb_gt.ne'
              obtain ⟨N, hN1, hNb⟩ := optBudgetGain_zero_eq_nat hP hz (le_max_left 1 c) h_int
              exact ⟨N - 1, by rw [Nat.cast_sub hN1, Nat.cast_one]; exact congrArg (· - 1) hNb⟩
            | succ m' => exact Or.inl (Nat.succ_le_succ (Nat.zero_le m'))
          have hess : ∀ x, condExpectedSampleSize ψ x = ENNReal.ofReal c := fun x ↦ by
            rw [condExpectedSampleSize_eq_mul_add_shift, seqPrefix_zero_eq, hprob,
              show 1 - (1 - c / bStar) = c / bStar by ring, hshift_eq (x 0),
              (hih (x 0)).2.2.1 hkm (tailSeq x), ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_add zero_le_one hb1_nonneg,
              ← ENNReal.ofReal_mul (div_nonneg hc_pos.le hb_pos.le)]
            congr 1; field_simp [hb_pos.ne']; ring
          have hcost : stoppingCost P₀ P₁ z ψ = finiteRandStoppingCost P₀ P₁ z c (m + 1) := by
            have hint : ∫ x₀, stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (shiftStoppingPolicy ψ x₀)
                ∂P₀ = ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (bStar - 1) m
                  ∂P₀ := integral_congr_ae (Eventually.of_forall fun x₀ ↦ by
                dsimp only; rw [hshift_eq x₀]; exact (hih x₀).2.2.2)
            rw [stoppingCost_eq_one_step P₀ P₁ hz ψ, hprob,
              show 1 - (1 - c / bStar) = c / bStar by ring, hint]
            have hgain : randGain P₀ P₁ m z bStar = supRandGain P₀ P₁ m z (max 1 c) :=
              randGain_optBudgetGain hP m hz (le_max_left 1 c)
            have hstep_cost : (1 - c / bStar) * kwCap z + (c / bStar) *
                  ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (bStar - 1) m ∂P₀ =
                kwCap z - c * supRandGain P₀ P₁ m z (max 1 c) := by
              rw [← hgain, randGain_apply]; field_simp [hb_pos.ne']; ring
            rw [hstep_cost]
            by_cases hc1 : c < 1
            · rw [max_eq_left hc1.le, finiteRandStoppingCost_succ_lt_one hP hz hc hc1 m]
            · have hcge : 1 ≤ c := le_of_not_gt hc1
              rw [max_eq_right hcge, finiteRandStoppingCost_succ_eq_sub_of_not_contCondition
                hP hz hcge fun h ↦ hcont ⟨hcge, h⟩]
          exact ⟨hasFiniteRandomizations_of_shift
              (fun _ x₀ ↦ hasFiniteRandomizations_mono (Nat.le_succ m)
                (by rw [hshift_eq x₀]; exact (hih x₀).1))
              (fun _ ↦ ⟨m, rfl, fun x₀ ↦ by rw [hshift_eq x₀]; exact (hih x₀).1⟩),
            fun x ↦ (hess x).le, fun _ ↦ hess, hcost⟩

/-- `limitedRandPolicy P₀ P₁ hP z c k hz hc` uses at most `k` randomizations. -/
theorem hasFiniteRandomizations_limitedRandPolicy {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) (k : ℕ) :
    HasFiniteRandomizations (limitedRandPolicy P₀ P₁ hP z c k hz hc) k :=
  (limitedRandPolicy_spec hP k ⌊c⌋₊ z c hz hc rfl).1

/-- Conditional expected sample size of `limitedRandPolicy P₀ P₁ hP z c k hz hc` is bounded by `c`
along every observation sequence `x`. -/
theorem condExpectedSampleSize_limitedRandPolicy_le {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) (k : ℕ)
    (x : ℕ → X) :
    condExpectedSampleSize (limitedRandPolicy P₀ P₁ hP z c k hz hc) x ≤ ENNReal.ofReal c :=
  (limitedRandPolicy_spec hP k ⌊c⌋₊ z c hz hc rfl).2.1 x

/-- For `1 ≤ k`, `limitedRandPolicy P₀ P₁ hP z c k hz hc` equalizes the sample-size budget
along every trajectory `x`. -/
theorem condExpectedSampleSize_limitedRandPolicy_eq_of_pos {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z)
    (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k) (x : ℕ → X) :
    condExpectedSampleSize (limitedRandPolicy P₀ P₁ hP z c k hz hc) x = ENNReal.ofReal c :=
  (limitedRandPolicy_spec hP k ⌊c⌋₊ z c hz hc rfl).2.2.1 (Or.inl hk) x

/-- Repaired Theorem 4.4 (feasibility): `limitedRandPolicy P₀ P₁ hP z c k hz hc` belongs to
`\mathcal{I}_{c, k}^\infty`. -/
theorem limitedRandPolicy_mem_finiteRandStoppingPolicies {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z)
    (hc : 0 ≤ c) (k : ℕ) :
    limitedRandPolicy P₀ P₁ hP z c k hz hc ∈ finiteRandStoppingPolicies X c k :=
  mem_finiteRandStoppingPolicies_iff.mpr
    ⟨mem_feasibleStoppingPolicies_iff.mpr
        (condExpectedSampleSize_limitedRandPolicy_le hP hz hc k),
      hasFiniteRandomizations_limitedRandPolicy hP hz hc k⟩

/-- Repaired Theorem 4.4 (cost attainment): `limitedRandPolicy P₀ P₁ hP z c k hz hc` attains
`\rho_k(z, c)`. -/
theorem stoppingCost_limitedRandPolicy {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) (k : ℕ) :
    stoppingCost P₀ P₁ z (limitedRandPolicy P₀ P₁ hP z c k hz hc) =
      finiteRandStoppingCost P₀ P₁ z c k :=
  (limitedRandPolicy_spec hP k ⌊c⌋₊ z c hz hc rfl).2.2.2

/-- **Repaired Theorem 4.4**: under `P₁ ≪ P₀`, `0 ≤ z`, and `0 ≤ c`,
`limitedRandPolicy P₀ P₁ hP z c k hz hc` minimizes `stoppingCost P₀ P₁ z` over
`finiteRandStoppingPolicies X c k`. -/
theorem isMinOn_stoppingCost_limitedRandPolicy {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) (k : ℕ) :
    IsMinOn (stoppingCost P₀ P₁ z) (finiteRandStoppingPolicies X c k)
      (limitedRandPolicy P₀ P₁ hP z c k hz hc) := fun _ hψ ↦ by
  rw [stoppingCost_limitedRandPolicy hP hz hc k]
  exact finiteRandStoppingCost_le_stoppingCost P₀ P₁ hz hψ

end RepairedTheorem44

end Papers.arxiv_2605_31465
