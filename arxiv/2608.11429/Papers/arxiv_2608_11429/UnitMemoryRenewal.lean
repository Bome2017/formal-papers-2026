module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van Sy Mai, Richard J. La, Abdella Battou,
   Abderrahim Amlou, Cory Nunn, "On the Swapping Capacity of a Quantum Repeater",
   arXiv:2608.11429 (v1), https://arxiv.org/abs/2608.11429v1. Original paper licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode); copyright (c) 2026 the author(s).
   Source notice: "Any mention of commercial products in this paper is for information only; it
   does not imply any recommendation or endorsement by NIST. U.S. Government work not protected
   by U.S. copyright." Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors or NIST is implied.
   See README.md.
-/

public import PaperLib.Probability.Distributions.ExponentialTruncation
public import PaperLib.Probability.Renewal.Reward.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Unit-Memory Queues and Renewal-Reward Swapping Capacity

Formalization of Section IV-B ("Unit-Memory Queues", Theorem 1, eq. `eq_Rate_UnitCapacity`, and
limiting regimes) of Van Sy Mai, Richard J. La, Abdella Battou, Abderrahim Amlou, and Cory Nunn,
*"On the Swapping Capacity of a Quantum Repeater"* (arXiv:2608.11429v1), under standard Lean
axioms.

## Main declarations

* `unitSwapResetDelay`, `unitMatchProbConditional`, `unitMatchProb`, `unitBranchMeanDelay`,
  `unitExpectedCycleDuration`, `unitMemoryRate`, `theorem1_unitMemoryRate_eq`.
* `unitCycleMeasure`, `firstArr0Set`, `firstArr1Set`, `matchEvent`, `unitIdleTime`,
  `unitWaitTime`, `unitSwapResetTime`, `unitCycleDurationNNReal`, `unitCycleReward`.
* `measureReal_firstArr0`, `measureReal_firstArr1`, `measureReal_matchEvent`,
  `integral_unitCycleReward`, `integral_unitIdleTime`, `integral_unitWaitTime`,
  `integral_unitSwapResetTime`, `integral_unitCycleDurationNNReal`.
* `unitRenewalProcessMeasure`, `theorem1_unitMemoryRate_ae`, `theorem1_unitMemoryRate_expected`.
* `unitMemoryRateLargeMHT`, `tendsto_unitMemoryRate_largeMHT`,
  `tendsto_unitMemoryRate_largeMHT_zeroDelay`, `tendsto_unitMemoryRate_largeMHT_zeroDelay_symm`,
  `integral_max_expMeasure_prod`, and `exists_unitMemoryRenewal_witness` (Section VI-A).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_11429

/-! ### Core unit-memory parameters and closed-form expressions -/

section CoreFormulas

/-- Combined swapping and reset delay `T_p = T_swp + max T₀ T₁` after a match. -/
def unitSwapResetDelay (T_swp T₀ T₁ : ℝ) : ℝ := T_swp + max T₀ T₁

/-- Conditional match probability `α = 1 - exp(-lam_other * W)` within holding time `W`. -/
def unitMatchProbConditional (lam_other W : ℝ) : ℝ := 1 - Real.exp (-lam_other * W)

/-- Unconditional probability `p_match = (lam₀ * α₀ + lam₁ * α₁) / (lam₀ + lam₁)` of a match. -/
def unitMatchProb (lam₀ lam₁ W₀ W₁ : ℝ) : ℝ :=
  (lam₀ * unitMatchProbConditional lam₁ W₀ + lam₁ * unitMatchProbConditional lam₀ W₁) /
    (lam₀ + lam₁)

/-- Conditional waiting-plus-reset mean delay `H = α * (T_p + lam_other⁻¹) + (1 - α) * T_self`. -/
def unitBranchMeanDelay (lam_other W T_self T_p : ℝ) : ℝ :=
  unitMatchProbConditional lam_other W * (T_p + lam_other⁻¹) +
    (1 - unitMatchProbConditional lam_other W) * T_self

/-- Expected renewal-cycle duration `(1 + lam₀ * H₀ + lam₁ * H₁) / (lam₀ + lam₁)`. -/
def unitExpectedCycleDuration (lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ) : ℝ :=
  let T_p := unitSwapResetDelay T_swp T₀ T₁
  (1 + lam₀ * unitBranchMeanDelay lam₁ W₀ T₀ T_p +
      lam₁ * unitBranchMeanDelay lam₀ W₁ T₁ T_p) / (lam₀ + lam₁)

/-- Closed-form end-to-end entanglement swapping throughput `R_um` for unit-memory queues. -/
def unitMemoryRate (q lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ) : ℝ :=
  let T_p := unitSwapResetDelay T_swp T₀ T₁
  let α₀ := unitMatchProbConditional lam₁ W₀
  let α₁ := unitMatchProbConditional lam₀ W₁
  q * (α₀ * lam₀ + α₁ * lam₁) /
    (1 + (α₀ * lam₀ * (T_p + lam₁⁻¹) + (1 - α₀) * lam₀ * T₀) +
      (α₁ * lam₁ * (T_p + lam₀⁻¹) + (1 - α₁) * lam₁ * T₁))

/-- Definitional equation for `unitSwapResetDelay`. -/
theorem unitSwapResetDelay_def (T_swp T₀ T₁ : ℝ) :
    unitSwapResetDelay T_swp T₀ T₁ = T_swp + max T₀ T₁ := rfl

/-- Definitional equation for `unitMatchProbConditional`. -/
theorem unitMatchProbConditional_def (lam_other W : ℝ) :
    unitMatchProbConditional lam_other W = 1 - Real.exp (-lam_other * W) := rfl

/-- Definitional equation for `unitMatchProb`. -/
theorem unitMatchProb_def (lam₀ lam₁ W₀ W₁ : ℝ) :
    unitMatchProb lam₀ lam₁ W₀ W₁ =
      (lam₀ * unitMatchProbConditional lam₁ W₀ + lam₁ * unitMatchProbConditional lam₀ W₁) /
        (lam₀ + lam₁) := rfl

/-- Definitional equation for `unitExpectedCycleDuration`. -/
theorem unitExpectedCycleDuration_def (lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ) :
    unitExpectedCycleDuration lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp =
      (1 + lam₀ * unitBranchMeanDelay lam₁ W₀ T₀ (unitSwapResetDelay T_swp T₀ T₁) +
          lam₁ * unitBranchMeanDelay lam₀ W₁ T₁ (unitSwapResetDelay T_swp T₀ T₁)) /
        (lam₀ + lam₁) := rfl

/-- Definitional equation for `unitMemoryRate`. -/
theorem unitMemoryRate_def (q lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ) :
    unitMemoryRate q lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp =
      q * (unitMatchProbConditional lam₁ W₀ * lam₀ + unitMatchProbConditional lam₀ W₁ * lam₁) /
        (1 + (unitMatchProbConditional lam₁ W₀ * lam₀ * (unitSwapResetDelay T_swp T₀ T₁ + lam₁⁻¹) +
              (1 - unitMatchProbConditional lam₁ W₀) * lam₀ * T₀) +
          (unitMatchProbConditional lam₀ W₁ * lam₁ * (unitSwapResetDelay T_swp T₀ T₁ + lam₀⁻¹) +
            (1 - unitMatchProbConditional lam₀ W₁) * lam₁ * T₁)) := rfl

/-- Nonnegativity of `unitSwapResetDelay` for nonnegative `T_swp` and `T₀`. -/
theorem unitSwapResetDelay_nonneg {T_swp T₀ T₁ : ℝ} (hT_swp : 0 ≤ T_swp) (hT₀ : 0 ≤ T₀) :
    0 ≤ unitSwapResetDelay T_swp T₀ T₁ := add_nonneg hT_swp (le_max_of_le_left hT₀)

/-- Nonnegativity of `unitMatchProbConditional` for `0 < lam_other` and `0 ≤ W`. -/
theorem unitMatchProbConditional_nonneg {lam_other W : ℝ}
    (hlam : 0 < lam_other) (hW : 0 ≤ W) : 0 ≤ unitMatchProbConditional lam_other W := by
  rw [unitMatchProbConditional_def, sub_nonneg, Real.exp_le_one_iff]; nlinarith

/-- Strict positivity of `unitMatchProbConditional` for `0 < lam_other` and `0 < W`. -/
theorem unitMatchProbConditional_pos {lam_other W : ℝ}
    (hlam : 0 < lam_other) (hW : 0 < W) : 0 < unitMatchProbConditional lam_other W := by
  rw [unitMatchProbConditional_def, sub_pos, Real.exp_lt_one_iff]; nlinarith

/-- Strict upper bound `unitMatchProbConditional lam_other W < 1`. -/
theorem unitMatchProbConditional_lt_one (lam_other W : ℝ) :
    unitMatchProbConditional lam_other W < 1 := by
  rw [unitMatchProbConditional_def]; linarith [Real.exp_pos (-lam_other * W)]

/-- Strict positivity of `unitMatchProb` for positive rates and holding times. -/
theorem unitMatchProb_pos {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) :
    0 < unitMatchProb lam₀ lam₁ W₀ W₁ := by
  have := unitMatchProbConditional_pos hlam₁ hW₀
  have := unitMatchProbConditional_pos hlam₀ hW₁
  rw [unitMatchProb_def]; positivity

/-- Strict positivity of `unitExpectedCycleDuration`. -/
theorem unitExpectedCycleDuration_pos {lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) :
    0 < unitExpectedCycleDuration lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp := by
  rw [unitExpectedCycleDuration_def]; dsimp only [unitBranchMeanDelay]
  have := unitSwapResetDelay_nonneg (T₁ := T₁) hT_swp hT₀
  have := unitMatchProbConditional_nonneg hlam₁ hW₀
  have := unitMatchProbConditional_nonneg hlam₀ hW₁
  have := sub_nonneg.mpr (unitMatchProbConditional_lt_one lam₁ W₀).le
  have := sub_nonneg.mpr (unitMatchProbConditional_lt_one lam₀ W₁).le
  exact div_pos (by positivity) (add_pos hlam₀ hlam₁)

/-- Algebraic renewal-reward ratio identity: `(q * p_match) / E[T_cycle] = unitMemoryRate`. -/
theorem theorem1_unitMemoryRate_eq {q lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    (q * unitMatchProb lam₀ lam₁ W₀ W₁) /
        unitExpectedCycleDuration lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp =
      unitMemoryRate q lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp := by
  rw [unitMatchProb_def, unitExpectedCycleDuration_def, unitMemoryRate_def]
  dsimp only [unitBranchMeanDelay]
  rw [← mul_div_assoc, div_div_div_cancel_right₀ (add_pos hlam₀ hlam₁).ne']
  refine congrArg₂ ((· / ·) : ℝ → ℝ → ℝ) ?_ ?_ <;> ring

/-- Strict positivity of `unitMemoryRate`. -/
theorem unitMemoryRate_pos {q lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ}
    (hq : 0 < q) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) :
    0 < unitMemoryRate q lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp := by
  rw [← theorem1_unitMemoryRate_eq hlam₀ hlam₁]
  exact div_pos (mul_pos hq (unitMatchProb_pos hlam₀ hlam₁ hW₀ hW₁))
    (unitExpectedCycleDuration_pos hlam₀ hlam₁ hW₀.le hW₁.le hT₀ hT₁ hT_swp)

end CoreFormulas

/-! ### Single-cycle probability space, events, and random variables -/

section SingleCycleSpace

/-- Single-cycle probability measure on `(ℝ × ℝ) × Bool` for independent exponential link
arrivals `X₀ ~ Exp(lam₀)`, `X₁ ~ Exp(lam₁)` and an independent `Bernoulli(q)` swap indicator. -/
def unitCycleMeasure (lam₀ lam₁ : ℝ) (q : unitInterval) : Measure ((ℝ × ℝ) × Bool) :=
  ((expMeasure lam₀).prod (expMeasure lam₁)).prod (bernoulliMeasure true false q)

/-- For positive arrival rates, `unitCycleMeasure lam₀ lam₁ q` is a probability measure. -/
theorem isProbabilityMeasure_unitCycleMeasure {lam₀ lam₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (q : unitInterval) :
    IsProbabilityMeasure (unitCycleMeasure lam₀ lam₁ q) := by
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  dsimp only [unitCycleMeasure]; infer_instance

/-- Event `G₀` that link `0` generates the first entanglement in a cycle. -/
def firstArr0Set : Set (ℝ × ℝ) := {x : ℝ × ℝ | x.1 < x.2}

/-- Event `G₁` that link `1` generates the first entanglement in a cycle. -/
def firstArr1Set : Set (ℝ × ℝ) := {x : ℝ × ℝ | x.2 < x.1}

/-- Event `S` that the second entanglement arrives within the maximum holding time of the first. -/
def matchEvent (W₀ W₁ : ℝ) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | (x.1 < x.2 ∧ x.2 - x.1 ≤ W₀) ∨ (x.2 < x.1 ∧ x.1 - x.2 ≤ W₁)}

/-- Measurability of `firstArr0Set`. -/
theorem measurableSet_firstArr0Set : MeasurableSet firstArr0Set :=
  measurableSet_lt measurable_fst measurable_snd

/-- Measurability of `firstArr1Set`. -/
theorem measurableSet_firstArr1Set : MeasurableSet firstArr1Set :=
  measurableSet_lt measurable_snd measurable_fst

/-- Measurability of `matchEvent W₀ W₁`. -/
theorem measurableSet_matchEvent (W₀ W₁ : ℝ) : MeasurableSet (matchEvent W₀ W₁) :=
  (measurableSet_firstArr0Set.inter
    (measurableSet_le (measurable_snd.sub measurable_fst) measurable_const)).union
  (measurableSet_firstArr1Set.inter
    (measurableSet_le (measurable_fst.sub measurable_snd) measurable_const))

/-- Idle period duration `min x₀ x₁` until the first entanglement arrives. -/
def unitIdleTime (x : ℝ × ℝ) : ℝ := min x.1 x.2

/-- Waiting period duration after the first arrival until matching or holding-time expiration. -/
def unitWaitTime (W₀ W₁ : ℝ) (x : ℝ × ℝ) : ℝ :=
  if x.1 < x.2 then min (x.2 - x.1) W₀ else min (x.1 - x.2) W₁

/-- Swapping or reset delay duration at the end of a renewal cycle. -/
def unitSwapResetTime (W₀ W₁ T₀ T₁ T_swp : ℝ) (x : ℝ × ℝ) : ℝ :=
  let T_p := unitSwapResetDelay T_swp T₀ T₁
  if x.1 < x.2 then (if x.2 - x.1 ≤ W₀ then T_p else T₀)
  else (if x.1 - x.2 ≤ W₁ then T_p else T₁)

/-- Real-valued total duration of a renewal cycle (idle plus waiting plus swapping/reset). -/
def unitCycleDurationReal (W₀ W₁ T₀ T₁ T_swp : ℝ) (x : ℝ × ℝ) : ℝ :=
  unitIdleTime x + unitWaitTime W₀ W₁ x + unitSwapResetTime W₀ W₁ T₀ T₁ T_swp x

/-- Nonnegative (`ℝ≥0`-valued) total cycle duration on the single-cycle sample space. -/
def unitCycleDurationNNReal (W₀ W₁ T₀ T₁ T_swp : ℝ) (ω : (ℝ × ℝ) × Bool) : ℝ≥0 :=
  Real.toNNReal (unitCycleDurationReal W₀ W₁ T₀ T₁ T_swp ω.1)

/-- Cycle reward equal to `1` on a matched cycle with successful swapping, and `0` otherwise. -/
def unitCycleReward (W₀ W₁ : ℝ) (ω : (ℝ × ℝ) × Bool) : ℝ :=
  if ((ω.1.1 < ω.1.2 ∧ ω.1.2 - ω.1.1 ≤ W₀) ∨
      (ω.1.2 < ω.1.1 ∧ ω.1.1 - ω.1.2 ≤ W₁)) ∧ ω.2 = true then 1 else 0

/-- Measurability of `unitIdleTime`. -/
@[fun_prop]
theorem measurable_unitIdleTime : Measurable unitIdleTime := measurable_fst.min measurable_snd

/-- Measurability of `unitWaitTime W₀ W₁`. -/
@[fun_prop]
theorem measurable_unitWaitTime (W₀ W₁ : ℝ) : Measurable (unitWaitTime W₀ W₁) :=
  Measurable.ite measurableSet_firstArr0Set
    ((measurable_snd.sub measurable_fst).min measurable_const)
    ((measurable_fst.sub measurable_snd).min measurable_const)

/-- Measurability of `unitSwapResetTime W₀ W₁ T₀ T₁ T_swp`. -/
@[fun_prop]
theorem measurable_unitSwapResetTime (W₀ W₁ T₀ T₁ T_swp : ℝ) :
    Measurable (unitSwapResetTime W₀ W₁ T₀ T₁ T_swp) :=
  Measurable.ite measurableSet_firstArr0Set
    (Measurable.ite (measurableSet_le (measurable_snd.sub measurable_fst) measurable_const)
      measurable_const measurable_const)
    (Measurable.ite (measurableSet_le (measurable_fst.sub measurable_snd) measurable_const)
      measurable_const measurable_const)

/-- Measurability of `unitCycleDurationReal W₀ W₁ T₀ T₁ T_swp`. -/
@[fun_prop]
theorem measurable_unitCycleDurationReal (W₀ W₁ T₀ T₁ T_swp : ℝ) :
    Measurable (unitCycleDurationReal W₀ W₁ T₀ T₁ T_swp) :=
  (measurable_unitIdleTime.add (measurable_unitWaitTime W₀ W₁)).add
    (measurable_unitSwapResetTime W₀ W₁ T₀ T₁ T_swp)

/-- Measurability of `unitCycleDurationNNReal W₀ W₁ T₀ T₁ T_swp`. -/
@[fun_prop]
theorem measurable_unitCycleDurationNNReal (W₀ W₁ T₀ T₁ T_swp : ℝ) :
    Measurable (unitCycleDurationNNReal W₀ W₁ T₀ T₁ T_swp) :=
  ((measurable_unitCycleDurationReal W₀ W₁ T₀ T₁ T_swp).comp measurable_fst).real_toNNReal

/-- Measurability of `unitCycleReward W₀ W₁`. -/
@[fun_prop]
theorem measurable_unitCycleReward (W₀ W₁ : ℝ) : Measurable (unitCycleReward W₀ W₁) :=
  Measurable.ite (((measurableSet_matchEvent W₀ W₁).preimage measurable_fst).inter
    ((measurableSet_singleton true).preimage measurable_snd)) measurable_const measurable_const

/-- `unitCycleReward` factors as the match-event indicator times the swap-success indicator. -/
theorem unitCycleReward_eq_mul (W₀ W₁ : ℝ) (ω : (ℝ × ℝ) × Bool) :
    unitCycleReward W₀ W₁ ω =
      (matchEvent W₀ W₁).indicator (fun _ ↦ (1 : ℝ)) ω.1 * (if ω.2 then 1 else 0) := by
  dsimp only [unitCycleReward]; by_cases h1 : ω.1 ∈ matchEvent W₀ W₁
  · have h1' : (ω.1.1 < ω.1.2 ∧ ω.1.2 - ω.1.1 ≤ W₀) ∨ (ω.1.2 < ω.1.1 ∧ ω.1.1 - ω.1.2 ≤ W₁) := h1
    rw [Set.indicator_of_mem h1, one_mul]; cases ω.2
    · simp
    · simp only [ite_true, and_true, ite_eq_left_iff]; exact fun h ↦ absurd h1' h
  · have h1' : ¬ ((ω.1.1 < ω.1.2 ∧ ω.1.2 - ω.1.1 ≤ W₀) ∨
        (ω.1.2 < ω.1.1 ∧ ω.1.1 - ω.1.2 ≤ W₁)) := h1
    rw [Set.indicator_of_notMem h1, zero_mul]
    simp only [ite_eq_right_iff]; exact fun h ↦ absurd h.1 h1'

private lemma ae_pos_and_ne_expMeasure_prod {lam₀ lam₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    ∀ᵐ x : ℝ × ℝ ∂((expMeasure lam₀).prod (expMeasure lam₁)), 0 < x.1 ∧ 0 < x.2 ∧ x.1 ≠ x.2 := by
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  have h1 := Measure.quasiMeasurePreserving_fst (μ := expMeasure lam₀) (ν := expMeasure lam₁) |>.ae
    (TauCeti.Probability.ae_pos_expMeasure lam₀)
  have h2 := Measure.quasiMeasurePreserving_snd (μ := expMeasure lam₀) (ν := expMeasure lam₁) |>.ae
    (TauCeti.Probability.ae_pos_expMeasure lam₁)
  have hne : ∀ᵐ x : ℝ × ℝ ∂((expMeasure lam₀).prod (expMeasure lam₁)), x.1 ≠ x.2 := by
    rw [ae_iff, show {x : ℝ × ℝ | ¬ x.1 ≠ x.2} = {x : ℝ × ℝ | x.1 = x.2} by ext; simp,
      Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have hz : ∀ a : ℝ, (expMeasure lam₁) (Prod.mk a ⁻¹' {x : ℝ × ℝ | x.1 = x.2}) = 0 := fun a ↦ by
      rw [show Prod.mk a ⁻¹' {x : ℝ × ℝ | x.1 = x.2} = {a} by ext b; simp [eq_comm]]
      exact measure_singleton a
    simp only [hz, lintegral_zero]
  filter_upwards [h1, h2, hne] with x hx₁ hx₂ hxne using ⟨hx₁, hx₂, hxne⟩

end SingleCycleSpace

/-! ### Exact stochastic derivations of cycle probabilities and expectations -/

section StochasticDerivations

/-- Probability that link `0` arrives before link `1` equals `lam₀ / (lam₀ + lam₁)`. -/
theorem measureReal_firstArr0 {lam₀ lam₁ : ℝ} (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    ((expMeasure lam₀).prod (expMeasure lam₁)).real firstArr0Set = lam₀ / (lam₀ + lam₁) :=
  measureReal_fst_lt_snd_expMeasure hlam₀ hlam₁

/-- Probability that link `1` arrives before link `0` equals `lam₁ / (lam₀ + lam₁)`. -/
theorem measureReal_firstArr1 {lam₀ lam₁ : ℝ} (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    ((expMeasure lam₀).prod (expMeasure lam₁)).real firstArr1Set = lam₁ / (lam₀ + lam₁) := by
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  rw [show firstArr1Set = Prod.swap ⁻¹' firstArr0Set from rfl, measureReal_def,
    ← Measure.map_apply measurable_swap measurableSet_firstArr0Set, Measure.prod_swap,
    ← measureReal_def, measureReal_firstArr0 hlam₁ hlam₀, add_comm]

/-- Joint probability that link `0` arrives first and link `1` arrives within holding time `W₀`. -/
theorem measureReal_firstArr0_inter_matchEvent {lam₀ lam₁ W₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀) :
    ((expMeasure lam₀).prod (expMeasure lam₁)).real {x : ℝ × ℝ | x.1 < x.2 ∧ x.2 - x.1 ≤ W₀} =
      (lam₀ / (lam₀ + lam₁)) * unitMatchProbConditional lam₁ W₀ := by
  rw [measureReal_fst_lt_snd_and_sub_le_expMeasure hlam₀ hlam₁ hW₀, unitMatchProbConditional_def,
    neg_mul]

/-- Joint probability that link `1` arrives first and link `0` arrives within holding time `W₁`. -/
theorem measureReal_firstArr1_inter_matchEvent {lam₀ lam₁ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₁ : 0 ≤ W₁) :
    ((expMeasure lam₀).prod (expMeasure lam₁)).real {x : ℝ × ℝ | x.2 < x.1 ∧ x.1 - x.2 ≤ W₁} =
      (lam₁ / (lam₀ + lam₁)) * unitMatchProbConditional lam₀ W₁ := by
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  have hm : MeasurableSet {x : ℝ × ℝ | x.1 < x.2 ∧ x.2 - x.1 ≤ W₁} :=
    measurableSet_firstArr0Set.inter
      (measurableSet_le (measurable_snd.sub measurable_fst) measurable_const)
  rw [show {x : ℝ × ℝ | x.2 < x.1 ∧ x.1 - x.2 ≤ W₁} =
      Prod.swap ⁻¹' {x : ℝ × ℝ | x.1 < x.2 ∧ x.2 - x.1 ≤ W₁} from rfl,
    measureReal_def, ← Measure.map_apply measurable_swap hm, Measure.prod_swap,
    ← measureReal_def, measureReal_firstArr0_inter_matchEvent hlam₁ hlam₀ hW₁, add_comm]

/-- Unconditional probability of a match within a renewal cycle equals `unitMatchProb`. -/
theorem measureReal_matchEvent {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁) :
    ((expMeasure lam₀).prod (expMeasure lam₁)).real (matchEvent W₀ W₁) =
      unitMatchProb lam₀ lam₁ W₀ W₁ := by
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  let A₀ : Set (ℝ × ℝ) := {x : ℝ × ℝ | x.1 < x.2 ∧ x.2 - x.1 ≤ W₀}
  let A₁ : Set (ℝ × ℝ) := {x : ℝ × ℝ | x.2 < x.1 ∧ x.1 - x.2 ≤ W₁}
  have hd : Disjoint A₀ A₁ := Set.disjoint_left.mpr fun _ h0 h1 ↦ lt_asymm h0.1 h1.1
  have hm₁ : MeasurableSet A₁ := measurableSet_firstArr1Set.inter
    (measurableSet_le (measurable_fst.sub measurable_snd) measurable_const)
  change ((expMeasure lam₀).prod (expMeasure lam₁)).real (A₀ ∪ A₁) = _
  rw [measureReal_union hd hm₁, measureReal_firstArr0_inter_matchEvent hlam₀ hlam₁ hW₀,
    measureReal_firstArr1_inter_matchEvent hlam₀ hlam₁ hW₁, unitMatchProb_def]; ring

/-- `unitCycleReward` is integrable under `unitCycleMeasure`. -/
theorem integrable_unitCycleReward {lam₀ lam₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (q : unitInterval) (W₀ W₁ : ℝ) :
    Integrable (unitCycleReward W₀ W₁) (unitCycleMeasure lam₀ lam₁ q) := by
  have := isProbabilityMeasure_unitCycleMeasure hlam₀ hlam₁ q
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_unitCycleReward W₀ W₁).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  dsimp only [unitCycleReward]; split_ifs <;> norm_num

/-- Expected cycle reward equals `q * unitMatchProb lam₀ lam₁ W₀ W₁`. -/
theorem integral_unitCycleReward {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁) (q : unitInterval) :
    ∫ ω, unitCycleReward W₀ W₁ ω ∂(unitCycleMeasure lam₀ lam₁ q) =
      (q : ℝ) * unitMatchProb lam₀ lam₁ W₀ W₁ := by
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  dsimp only [unitCycleMeasure]; simp_rw [unitCycleReward_eq_mul]
  rw [integral_prod_mul (f := (matchEvent W₀ W₁).indicator fun _ ↦ (1 : ℝ))
      (g := fun b : Bool ↦ if b then (1 : ℝ) else 0),
    integral_indicator (measurableSet_matchEvent W₀ W₁), setIntegral_const, smul_eq_mul, mul_one,
    measureReal_matchEvent hlam₀ hlam₁ hW₀ hW₁,
    integral_bernoulliMeasure true false q (fun b : Bool ↦ if b then (1 : ℝ) else 0)]
  simp [mul_comm]

/-- `unitIdleTime` is integrable under `(expMeasure lam₀).prod (expMeasure lam₁)`. -/
theorem integrable_unitIdleTime {lam₀ lam₁ : ℝ} (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    Integrable unitIdleTime ((expMeasure lam₀).prod (expMeasure lam₁)) := by
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  have hid : Integrable (fun x : ℝ ↦ x) (expMeasure (lam₀ + lam₁)) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure (add_pos hlam₀ hlam₁) 1
  rw [← TauCeti.Probability.map_min_expMeasure hlam₀ hlam₁] at hid
  exact (integrable_map_measure hid.aestronglyMeasurable
    measurable_unitIdleTime.aemeasurable).mp hid

/-- Expected idle period duration equals `1 / (lam₀ + lam₁)`. -/
theorem integral_unitIdleTime {lam₀ lam₁ : ℝ} (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    ∫ x, unitIdleTime x ∂((expMeasure lam₀).prod (expMeasure lam₁)) = 1 / (lam₀ + lam₁) := by
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  have hmap : ∫ x, unitIdleTime x ∂((expMeasure lam₀).prod (expMeasure lam₁)) =
      ∫ y, y ∂(((expMeasure lam₀).prod (expMeasure lam₁)).map unitIdleTime) :=
    (integral_map measurable_unitIdleTime.aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [hmap, show unitIdleTime = fun z : ℝ × ℝ ↦ min z.1 z.2 from rfl,
    TauCeti.Probability.map_min_expMeasure hlam₀ hlam₁,
    TauCeti.Probability.integral_id_expMeasure (add_pos hlam₀ hlam₁), one_div]

private lemma integrable_and_integral_split_lt_gt {lam₀ lam₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) {f g₀ g₁ : ℝ × ℝ → ℝ}
    (h0 : ∀ x : ℝ × ℝ, x.1 < x.2 → f x = g₀ x) (h1 : ∀ x : ℝ × ℝ, x.2 < x.1 → f x = g₁ x.swap)
    (hg₀ : Integrable (fun x : ℝ × ℝ ↦ if x.1 < x.2 then g₀ x else 0)
      ((expMeasure lam₀).prod (expMeasure lam₁)))
    (hg₁ : Integrable (fun x : ℝ × ℝ ↦ if x.1 < x.2 then g₁ x else 0)
      ((expMeasure lam₁).prod (expMeasure lam₀))) :
    Integrable f ((expMeasure lam₀).prod (expMeasure lam₁)) ∧
      ∫ x, f x ∂((expMeasure lam₀).prod (expMeasure lam₁)) =
        (∫ x, (if x.1 < x.2 then g₀ x else 0) ∂((expMeasure lam₀).prod (expMeasure lam₁))) +
        (∫ x, (if x.1 < x.2 then g₁ x else 0) ∂((expMeasure lam₁).prod (expMeasure lam₀))) := by
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  let q₀ : ℝ × ℝ → ℝ := fun x ↦ if x.1 < x.2 then g₀ x else 0
  let q₁ : ℝ × ℝ → ℝ := fun x ↦ if x.2 < x.1 then g₁ x.swap else 0
  have hae : f =ᵐ[(expMeasure lam₀).prod (expMeasure lam₁)] fun x ↦ q₀ x + q₁ x := by
    filter_upwards [ae_pos_and_ne_expMeasure_prod hlam₀ hlam₁] with x ⟨_, _, hne⟩
    dsimp only [q₀, q₁]; rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [h0 x hlt]; simp [hlt, lt_asymm hlt]
    · rw [h1 x hgt]; simp [hgt, lt_asymm hgt]
  have hq₁ : Integrable q₁ ((expMeasure lam₀).prod (expMeasure lam₁)) := by
    rw [← Measure.prod_swap] at hg₁
    exact (integrable_map_measure hg₁.aestronglyMeasurable measurable_swap.aemeasurable).mp hg₁
  refine ⟨(hg₀.add hq₁).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add hg₀ hq₁]; congr 1
  exact integral_prod_swap (μ := expMeasure lam₁) (ν := expMeasure lam₀)
    (fun x : ℝ × ℝ ↦ if x.1 < x.2 then g₁ x else 0)

private lemma integrable_and_integral_wait_fst {lam₀ lam₁ W₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀) :
    let f : ℝ × ℝ → ℝ := fun x ↦ if x.1 < x.2 then min (x.2 - x.1) W₀ else 0
    Integrable f ((expMeasure lam₀).prod (expMeasure lam₁)) ∧
      ∫ x, f x ∂((expMeasure lam₀).prod (expMeasure lam₁)) =
        (lam₀ / (lam₀ + lam₁)) * (unitMatchProbConditional lam₁ W₀ / lam₁) := by
  intro f
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  have hint : Integrable f ((expMeasure lam₀).prod (expMeasure lam₁)) := by
    have hm : Measurable f := Measurable.ite measurableSet_firstArr0Set
      ((measurable_snd.sub measurable_fst).min measurable_const) measurable_const
    refine (integrable_const W₀).mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp only [f]; split_ifs
    · rw [Real.norm_of_nonneg (le_min (by linarith) hW₀)]; exact min_le_right _ _
    · simp [hW₀]
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  have hinner : (fun a : ℝ ↦ ∫ b : ℝ, f (a, b) ∂(expMeasure lam₁)) =ᵐ[expMeasure lam₀]
      fun a : ℝ ↦ Real.exp (-lam₁ * a) * (unitMatchProbConditional lam₁ W₀ / lam₁) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam₀] with a ha
    have hind : (fun b : ℝ ↦ f (a, b)) = (Set.Ioi a).indicator (fun b : ℝ ↦ min (b - a) W₀) := by
      funext b; dsimp only [f]; by_cases hab : a < b
      · rw [Set.indicator_of_mem hab, ite_eq_left_iff.mpr fun h ↦ absurd hab h]
      · rw [Set.indicator_of_notMem hab, ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    set c : ℝ≥0∞ := (expMeasure lam₁) (Set.Ioi a)
    have hc : c = ENNReal.ofReal (Real.exp (-(lam₁ * a))) := by
      rw [show c = (expMeasure lam₁) (Set.Ioi a) from rfl,
        TauCeti.Probability.measure_Ioi_expMeasure hlam₁ a,
        ite_eq_left_iff.mpr fun h ↦ absurd ha.le h]
    have hc0 : c ≠ 0 := by rw [hc, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
    have hrest : (expMeasure lam₁).restrict (Set.Ioi a) = c • (expMeasure lam₁)[|Set.Ioi a] := by
      rw [ProbabilityTheory.cond, smul_smul,
        ENNReal.mul_inv_cancel hc0 (hc ▸ ENNReal.ofReal_ne_top), one_smul]
    have hmap : ∫ b : ℝ, min (b - a) W₀ ∂((expMeasure lam₁)[|Set.Ioi a]) =
        ∫ z : ℝ, min z W₀ ∂(((expMeasure lam₁)[|Set.Ioi a]).map (fun b : ℝ ↦ b - a)) :=
      (integral_map (measurable_id.sub measurable_const).aemeasurable
        (measurable_id.min measurable_const).aestronglyMeasurable).symm
    rw [hind, integral_indicator measurableSet_Ioi, hrest, integral_smul_measure, smul_eq_mul, hc,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), hmap,
      TauCeti.Probability.map_sub_cond_expMeasure hlam₁ ha.le,
      integral_min_expMeasure_const hlam₁ hW₀, unitMatchProbConditional_def]
    simp only [neg_mul]
  rw [integral_congr_ae hinner, integral_mul_const]
  have hmgf := TauCeti.Probability.mgf_id_expMeasure hlam₀ (by linarith : -lam₁ < lam₀)
  change ∫ a : ℝ, Real.exp (-lam₁ * a) ∂(expMeasure lam₀) = lam₀ / (lam₀ - -lam₁) at hmgf
  rw [show ∫ a : ℝ, Real.exp (-lam₁ * a) ∂(expMeasure lam₀) = lam₀ / (lam₀ + lam₁) by
    simpa only [sub_neg_eq_add] using hmgf]

/-- `unitWaitTime W₀ W₁` is integrable under `(expMeasure lam₀).prod (expMeasure lam₁)`. -/
theorem integrable_unitWaitTime {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁) :
    Integrable (unitWaitTime W₀ W₁) ((expMeasure lam₀).prod (expMeasure lam₁)) :=
  (integrable_and_integral_split_lt_gt hlam₀ hlam₁
    (fun _ h ↦ by simp [unitWaitTime, h]) (fun _ h ↦ by simp [unitWaitTime, lt_asymm h])
    (integrable_and_integral_wait_fst hlam₀ hlam₁ hW₀).1
    (integrable_and_integral_wait_fst hlam₁ hlam₀ hW₁).1).1

/-- Expected waiting period duration equals
`(lam₀ / (lam₀ + lam₁)) * (α₀ / lam₁) + (lam₁ / (lam₀ + lam₁)) * (α₁ / lam₀)`. -/
theorem integral_unitWaitTime {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁) :
    ∫ x, unitWaitTime W₀ W₁ x ∂((expMeasure lam₀).prod (expMeasure lam₁)) =
      (lam₀ / (lam₀ + lam₁)) * (unitMatchProbConditional lam₁ W₀ / lam₁) +
        (lam₁ / (lam₀ + lam₁)) * (unitMatchProbConditional lam₀ W₁ / lam₀) := by
  obtain ⟨hi₀, hI₀⟩ := integrable_and_integral_wait_fst hlam₀ hlam₁ hW₀
  obtain ⟨hi₁, hI₁⟩ := integrable_and_integral_wait_fst hlam₁ hlam₀ hW₁
  rw [(integrable_and_integral_split_lt_gt hlam₀ hlam₁
    (fun _ h ↦ by simp [unitWaitTime, h]) (fun _ h ↦ by simp [unitWaitTime, lt_asymm h])
    hi₀ hi₁).2, hI₀, hI₁, add_comm lam₁ lam₀]

private lemma integrable_and_integral_swapReset_fst {lam₀ lam₁ W₀ T₀ T_p : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀) :
    let f : ℝ × ℝ → ℝ := fun x ↦ if x.1 < x.2 then (if x.2 - x.1 ≤ W₀ then T_p else T₀) else 0
    Integrable f ((expMeasure lam₀).prod (expMeasure lam₁)) ∧
      ∫ x, f x ∂((expMeasure lam₀).prod (expMeasure lam₁)) =
        (lam₀ / (lam₀ + lam₁)) * (unitMatchProbConditional lam₁ W₀ * T_p +
          (1 - unitMatchProbConditional lam₁ W₀) * T₀) := by
  intro f
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  let μ := (expMeasure lam₀).prod (expMeasure lam₁)
  let A : Set (ℝ × ℝ) := {x : ℝ × ℝ | x.1 < x.2 ∧ x.2 - x.1 ≤ W₀}
  let B : Set (ℝ × ℝ) := {x : ℝ × ℝ | x.1 < x.2 ∧ ¬ x.2 - x.1 ≤ W₀}
  have hmA : MeasurableSet A := measurableSet_firstArr0Set.inter
    (measurableSet_le (measurable_snd.sub measurable_fst) measurable_const)
  have hmB : MeasurableSet B := measurableSet_firstArr0Set.inter
    (measurableSet_le (measurable_snd.sub measurable_fst) measurable_const).compl
  have hfun : f = fun x ↦ A.indicator (fun _ ↦ T_p) x + B.indicator (fun _ ↦ T₀) x := by
    funext x; dsimp only [f]; by_cases h1 : x.1 < x.2
    · by_cases h2 : x.2 - x.1 ≤ W₀
      · rw [Set.indicator_of_mem (⟨h1, h2⟩ : x ∈ A),
          Set.indicator_of_notMem (fun h : x ∈ B ↦ h.2 h2), add_zero]; simp [h1, h2]
      · rw [Set.indicator_of_notMem (fun h : x ∈ A ↦ h2 h.2),
          Set.indicator_of_mem (⟨h1, h2⟩ : x ∈ B), zero_add]; simp [h1, h2]
    · rw [Set.indicator_of_notMem (fun h : x ∈ A ↦ h1 h.1),
        Set.indicator_of_notMem (fun h : x ∈ B ↦ h1 h.1), add_zero]; simp [h1]
  have hiA : Integrable (A.indicator fun _ ↦ T_p) μ := (integrable_const T_p).indicator hmA
  have hiB : Integrable (B.indicator fun _ ↦ T₀) μ := (integrable_const T₀).indicator hmB
  refine ⟨hfun ▸ hiA.add hiB, ?_⟩
  have hB : μ.real B = (lam₀ / (lam₀ + lam₁)) * (1 - unitMatchProbConditional lam₁ W₀) := by
    have hu : A ∪ B = firstArr0Set := by
      ext x; simp only [Set.mem_union, A, B, firstArr0Set, Set.mem_ofPred_eq]; tauto
    have hd : Disjoint A B := Set.disjoint_left.mpr fun _ h0 h1 ↦ h1.2 h0.2
    have hsum : μ.real A + μ.real B = μ.real firstArr0Set := by rw [← measureReal_union hd hmB, hu]
    have h0 : μ.real firstArr0Set = _ := measureReal_firstArr0 hlam₀ hlam₁
    have hA : μ.real A = _ := measureReal_firstArr0_inter_matchEvent hlam₀ hlam₁ hW₀
    linarith
  change ∫ x, f x ∂μ = _
  rw [hfun, integral_add hiA hiB, integral_indicator hmA, integral_indicator hmB,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    show μ.real A = _ from measureReal_firstArr0_inter_matchEvent hlam₀ hlam₁ hW₀, hB]; ring

/-- `unitSwapResetTime` is integrable under `(expMeasure lam₀).prod (expMeasure lam₁)`. -/
theorem integrable_unitSwapResetTime {lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁) :
    Integrable (unitSwapResetTime W₀ W₁ T₀ T₁ T_swp)
      ((expMeasure lam₀).prod (expMeasure lam₁)) :=
  (integrable_and_integral_split_lt_gt hlam₀ hlam₁
    (fun _ h ↦ by simp [unitSwapResetTime, h]) (fun _ h ↦ by simp [unitSwapResetTime, lt_asymm h])
    (integrable_and_integral_swapReset_fst (T₀ := T₀) (T_p := unitSwapResetDelay T_swp T₀ T₁)
      hlam₀ hlam₁ hW₀).1
    (integrable_and_integral_swapReset_fst (T₀ := T₁) (T_p := unitSwapResetDelay T_swp T₀ T₁)
      hlam₁ hlam₀ hW₁).1).1

/-- Expected swapping/reset period duration equals
`(lam₀ / Λ) * (α₀ * T_p + (1 - α₀) * T₀) + (lam₁ / Λ) * (α₁ * T_p + (1 - α₁) * T₁)`. -/
theorem integral_unitSwapResetTime {lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁) :
    let T_p := unitSwapResetDelay T_swp T₀ T₁
    ∫ x, unitSwapResetTime W₀ W₁ T₀ T₁ T_swp x ∂((expMeasure lam₀).prod (expMeasure lam₁)) =
      (lam₀ / (lam₀ + lam₁)) * (unitMatchProbConditional lam₁ W₀ * T_p +
          (1 - unitMatchProbConditional lam₁ W₀) * T₀) +
      (lam₁ / (lam₀ + lam₁)) * (unitMatchProbConditional lam₀ W₁ * T_p +
          (1 - unitMatchProbConditional lam₀ W₁) * T₁) := by
  intro T_p
  obtain ⟨hi₀, hI₀⟩ := integrable_and_integral_swapReset_fst (T₀ := T₀) (T_p := T_p)
    hlam₀ hlam₁ hW₀
  obtain ⟨hi₁, hI₁⟩ := integrable_and_integral_swapReset_fst (T₀ := T₁) (T_p := T_p)
    hlam₁ hlam₀ hW₁
  rw [(integrable_and_integral_split_lt_gt hlam₀ hlam₁
    (fun _ h ↦ by simp [unitSwapResetTime, h, T_p])
    (fun _ h ↦ by simp [unitSwapResetTime, lt_asymm h, T_p]) hi₀ hi₁).2,
    hI₀, hI₁, add_comm lam₁ lam₀]

/-- Expected real-valued cycle duration equals `unitExpectedCycleDuration`. -/
theorem integral_unitCycleDurationReal {lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁) :
    ∫ x, unitCycleDurationReal W₀ W₁ T₀ T₁ T_swp x
        ∂((expMeasure lam₀).prod (expMeasure lam₁)) =
      unitExpectedCycleDuration lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp := by
  have h1 := integrable_unitIdleTime hlam₀ hlam₁
  have h2 := integrable_unitWaitTime hlam₀ hlam₁ hW₀ hW₁
  have h12 : Integrable (fun x ↦ unitIdleTime x + unitWaitTime W₀ W₁ x)
      ((expMeasure lam₀).prod (expMeasure lam₁)) := h1.add h2
  have h3 := integrable_unitSwapResetTime (T₀ := T₀) (T₁ := T₁) (T_swp := T_swp)
    hlam₀ hlam₁ hW₀ hW₁
  change ∫ x, (unitIdleTime x + unitWaitTime W₀ W₁ x) +
      unitSwapResetTime W₀ W₁ T₀ T₁ T_swp x ∂_ = _
  rw [integral_add h12 h3, integral_add h1 h2, integral_unitIdleTime hlam₀ hlam₁,
    integral_unitWaitTime hlam₀ hlam₁ hW₀ hW₁, integral_unitSwapResetTime hlam₀ hlam₁ hW₀ hW₁,
    unitExpectedCycleDuration_def]
  dsimp only [unitBranchMeanDelay]
  have := hlam₀.ne'; have := hlam₁.ne'; have := (add_pos hlam₀ hlam₁).ne'
  field_simp; ring

private lemma ae_unitCycleDurationNNReal_coe {lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) (q : unitInterval) :
    ∀ᵐ ω ∂(unitCycleMeasure lam₀ lam₁ q),
      0 < unitCycleDurationReal W₀ W₁ T₀ T₁ T_swp ω.1 ∧
        (unitCycleDurationNNReal W₀ W₁ T₀ T₁ T_swp ω : ℝ) =
          unitCycleDurationReal W₀ W₁ T₀ T₁ T_swp ω.1 := by
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_pos_and_ne_expMeasure_prod hlam₀ hlam₁)] with ω ⟨hx₁, hx₂, _⟩
  have hpos : 0 < unitCycleDurationReal W₀ W₁ T₀ T₁ T_swp ω.1 := by
    have h1 : 0 < unitIdleTime ω.1 := lt_min hx₁ hx₂
    have h2 : 0 ≤ unitWaitTime W₀ W₁ ω.1 := by
      dsimp only [unitWaitTime]; split_ifs <;> exact le_min (by linarith) (by assumption)
    have h3 : 0 ≤ unitSwapResetTime W₀ W₁ T₀ T₁ T_swp ω.1 := by
      have := unitSwapResetDelay_nonneg (T₁ := T₁) hT_swp hT₀
      dsimp only [unitSwapResetTime]; split_ifs <;> assumption
    dsimp only [unitCycleDurationReal]; linarith
  exact ⟨hpos, Real.coe_toNNReal _ hpos.le⟩

/-- `(unitCycleDurationNNReal ... : ℝ)` is integrable under `unitCycleMeasure`. -/
theorem integrable_unitCycleDurationNNReal {lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) (q : unitInterval) :
    Integrable (fun ω ↦ (unitCycleDurationNNReal W₀ W₁ T₀ T₁ T_swp ω : ℝ))
      (unitCycleMeasure lam₀ lam₁ q) := by
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  exact (measurePreserving_fst.integrable_comp_of_integrable
    (((integrable_unitIdleTime hlam₀ hlam₁).add (integrable_unitWaitTime hlam₀ hlam₁ hW₀ hW₁)).add
      (integrable_unitSwapResetTime hlam₀ hlam₁ hW₀ hW₁))).congr
    ((ae_unitCycleDurationNNReal_coe hlam₀ hlam₁ hW₀ hW₁ hT₀ hT₁ hT_swp q).mono fun _ h ↦ h.2.symm)

/-- Expected nonnegative cycle duration under `unitCycleMeasure` equals
`unitExpectedCycleDuration`. -/
theorem integral_unitCycleDurationNNReal {lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) (q : unitInterval) :
    ∫ ω, (unitCycleDurationNNReal W₀ W₁ T₀ T₁ T_swp ω : ℝ) ∂(unitCycleMeasure lam₀ lam₁ q) =
      unitExpectedCycleDuration lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp := by
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  rw [integral_congr_ae
      ((ae_unitCycleDurationNNReal_coe hlam₀ hlam₁ hW₀ hW₁ hT₀ hT₁ hT_swp q).mono fun _ h ↦ h.2),
    ← integral_map measurable_fst.aemeasurable
      (measurable_unitCycleDurationReal W₀ W₁ T₀ T₁ T_swp).aestronglyMeasurable,
    unitCycleMeasure, Measure.map_fst_prod, measure_univ, one_smul]
  exact integral_unitCycleDurationReal hlam₀ hlam₁ hW₀ hW₁

/-- The cycle duration vanishes with probability zero under `unitCycleMeasure`. -/
theorem measure_unitCycleDurationNNReal_eq_zero {lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) (q : unitInterval) :
    unitCycleMeasure lam₀ lam₁ q {ω | unitCycleDurationNNReal W₀ W₁ T₀ T₁ T_swp ω = 0} = 0 := by
  rw [show {ω | unitCycleDurationNNReal W₀ W₁ T₀ T₁ T_swp ω = 0} =
      {ω | ¬ unitCycleDurationNNReal W₀ W₁ T₀ T₁ T_swp ω ≠ 0} by ext; simp, ← ae_iff]
  filter_upwards [ae_unitCycleDurationNNReal_coe hlam₀ hlam₁ hW₀ hW₁ hT₀ hT₁ hT_swp q]
    with ω ⟨hpos, hcoe⟩ h0
  rw [h0, NNReal.coe_zero] at hcoe; linarith

end StochasticDerivations

/-! ### Renewal-reward process and asymptotic swapping rate -/

section RenewalRewardTheorem

/-- Infinite i.i.d. product probability measure of unit-memory renewal cycles. -/
def unitRenewalProcessMeasure (lam₀ lam₁ : ℝ) (q : unitInterval) :
    Measure (ℕ → (ℝ × ℝ) × Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ unitCycleMeasure lam₀ lam₁ q

/-- For positive arrival rates, `unitRenewalProcessMeasure lam₀ lam₁ q` is a probability measure. -/
theorem isProbabilityMeasure_unitRenewalProcessMeasure {lam₀ lam₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (q : unitInterval) :
    IsProbabilityMeasure (unitRenewalProcessMeasure lam₀ lam₁ q) := by
  have := isProbabilityMeasure_unitCycleMeasure hlam₀ hlam₁ q
  dsimp only [unitRenewalProcessMeasure]; infer_instance

/-- Sequence of cycle durations along the i.i.d. unit-memory renewal process. -/
def unitCycleDurationSeq (W₀ W₁ T₀ T₁ T_swp : ℝ) (n : ℕ)
    (ω : ℕ → (ℝ × ℝ) × Bool) : ℝ≥0 :=
  unitCycleDurationNNReal W₀ W₁ T₀ T₁ T_swp (ω n)

/-- Sequence of cycle rewards along the i.i.d. unit-memory renewal process. -/
def unitCycleRewardSeq (W₀ W₁ : ℝ) (n : ℕ) (ω : ℕ → (ℝ × ℝ) × Bool) : ℝ :=
  unitCycleReward W₀ W₁ (ω n)

private lemma unitRenewal_cycle_props {lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) (q : unitInterval) :
    let P := unitRenewalProcessMeasure lam₀ lam₁ q
    let T := unitCycleDurationSeq W₀ W₁ T₀ T₁ T_swp
    let R := unitCycleRewardSeq W₀ W₁
    iIndepFun (fun k ω ↦ (T k ω, R k ω)) P ∧
      (∀ n, IdentDistrib (T n) (T 0) P P) ∧ (∀ n, IdentDistrib (R n) (R 0) P P) ∧
      P {ω | T 0 ω = 0} < 1 ∧ Integrable (fun ω ↦ (T 0 ω : ℝ)) P ∧ Integrable (R 0) P ∧
      ∫ ω, (T 0 ω : ℝ) ∂P = unitExpectedCycleDuration lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp ∧
      ∫ ω, R 0 ω ∂P = (q : ℝ) * unitMatchProb lam₀ lam₁ W₀ W₁ := by
  have := isProbabilityMeasure_unitCycleMeasure hlam₀ hlam₁ q
  have hmT0 := measurable_unitCycleDurationNNReal W₀ W₁ T₀ T₁ T_swp
  have hmR0 := measurable_unitCycleReward W₀ W₁
  have hmp : ∀ n : ℕ, MeasurePreserving (Function.eval n)
      (unitRenewalProcessMeasure lam₀ lam₁ q) (unitCycleMeasure lam₀ lam₁ q) :=
    fun n ↦ measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ unitCycleMeasure lam₀ lam₁ q) n
  have hidEval : ∀ n : ℕ, IdentDistrib (Function.eval n : (ℕ → (ℝ × ℝ) × Bool) → _)
      (Function.eval 0) (unitRenewalProcessMeasure lam₀ lam₁ q)
      (unitRenewalProcessMeasure lam₀ lam₁ q) :=
    fun n ↦ ⟨(measurable_pi_apply n).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [(hmp n).map_eq, (hmp 0).map_eq]⟩
  refine ⟨iIndepFun_infinitePi fun _ ↦ hmT0.prodMk hmR0,
    fun n ↦ (hidEval n).comp hmT0, fun n ↦ (hidEval n).comp hmR0, ?_,
    (hmp 0).integrable_comp_of_integrable
      (integrable_unitCycleDurationNNReal hlam₀ hlam₁ hW₀ hW₁ hT₀ hT₁ hT_swp q),
    (hmp 0).integrable_comp_of_integrable (integrable_unitCycleReward hlam₀ hlam₁ q W₀ W₁), ?_, ?_⟩
  · have hms : MeasurableSet {c | unitCycleDurationNNReal W₀ W₁ T₀ T₁ T_swp c = 0} :=
      hmT0 (measurableSet_singleton 0)
    change unitRenewalProcessMeasure lam₀ lam₁ q
      (Function.eval 0 ⁻¹' {c | unitCycleDurationNNReal W₀ W₁ T₀ T₁ T_swp c = 0}) < 1
    rw [(hmp 0).measure_preimage hms.nullMeasurableSet,
      measure_unitCycleDurationNNReal_eq_zero hlam₀ hlam₁ hW₀ hW₁ hT₀ hT₁ hT_swp q]
    exact zero_lt_one
  · have h1 := integral_map (μ := unitRenewalProcessMeasure lam₀ lam₁ q)
      (hmp 0).measurable.aemeasurable (measurable_coe_nnreal_real.comp hmT0).aestronglyMeasurable
    rw [(hmp 0).map_eq] at h1
    exact h1.symm.trans (integral_unitCycleDurationNNReal hlam₀ hlam₁ hW₀ hW₁ hT₀ hT₁ hT_swp q)
  · have h1 := integral_map (μ := unitRenewalProcessMeasure lam₀ lam₁ q)
      (hmp 0).measurable.aemeasurable hmR0.aestronglyMeasurable
    rw [(hmp 0).map_eq] at h1
    exact h1.symm.trans (integral_unitCycleReward hlam₀ hlam₁ hW₀ hW₁ q)

/-- **Almost-Sure Renewal-Reward Theorem for Unit-Memory Queues.**
Along the i.i.d. renewal-reward process, the long-run completed reward rate converges almost
surely to `unitMemoryRate q lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp`. -/
theorem theorem1_unitMemoryRate_ae {lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) (q : unitInterval) :
    ∀ᵐ ω ∂(unitRenewalProcessMeasure lam₀ lam₁ q),
      Tendsto (fun t : ℝ≥0 ↦
          TauCeti.Probability.completedRenewalReward
            (unitCycleDurationSeq W₀ W₁ T₀ T₁ T_swp) (unitCycleRewardSeq W₀ W₁) t ω / (t : ℝ))
        atTop (𝓝 (unitMemoryRate (q : ℝ) lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp)) := by
  have := isProbabilityMeasure_unitRenewalProcessMeasure hlam₀ hlam₁ q
  obtain ⟨hindep, hidT, hidR, hzero, hintT, hintR, hET, hER⟩ :=
    unitRenewal_cycle_props hlam₀ hlam₁ hW₀ hW₁ hT₀ hT₁ hT_swp q
  have hae := TauCeti.Probability.ae_tendsto_completedRenewalReward_div
    (T := unitCycleDurationSeq W₀ W₁ T₀ T₁ T_swp) (R := unitCycleRewardSeq W₀ W₁)
    (fun _ _ hij ↦ (hindep.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst).indepFun hij)
    hidT hzero hintT
    (fun _ _ hij ↦ (hindep.comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd).indepFun hij)
    hidR hintR
  rwa [hET, hER, theorem1_unitMemoryRate_eq hlam₀ hlam₁] at hae

/-- **Expected Renewal-Reward Theorem for Unit-Memory Queues.**
Along the i.i.d. renewal-reward process, the expected reward rate converges to
`unitMemoryRate q lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp`. -/
theorem theorem1_unitMemoryRate_expected {lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) (q : unitInterval) :
    Tendsto (fun t : ℝ≥0 ↦
        (∫ ω, TauCeti.Probability.completedRenewalReward
            (unitCycleDurationSeq W₀ W₁ T₀ T₁ T_swp) (unitCycleRewardSeq W₀ W₁) t ω
            ∂(unitRenewalProcessMeasure lam₀ lam₁ q)) / (t : ℝ))
      atTop (𝓝 (unitMemoryRate (q : ℝ) lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp)) := by
  obtain ⟨hindep, hidT, hidR, hzero, hintT, hintR, hET, hER⟩ :=
    unitRenewal_cycle_props hlam₀ hlam₁ hW₀ hW₁ hT₀ hT₁ hT_swp q
  have hexp := TauCeti.Probability.tendsto_integral_completedRenewalReward_div
    (T := unitCycleDurationSeq W₀ W₁ T₀ T₁ T_swp) (R := unitCycleRewardSeq W₀ W₁)
    (fun n ↦ (measurable_unitCycleDurationNNReal W₀ W₁ T₀ T₁ T_swp).comp (measurable_pi_apply n))
    (fun n ↦ (measurable_unitCycleReward W₀ W₁).comp (measurable_pi_apply n))
    hindep hidT hidR hzero hintT hintR
    (fun k ω ↦ by dsimp only [unitCycleRewardSeq, unitCycleReward]; split_ifs <;> norm_num)
  rwa [hET, hER, theorem1_unitMemoryRate_eq hlam₀ hlam₁] at hexp

end RenewalRewardTheorem

/-! ### Limiting regimes and classical exponential maximum expectation -/

section LimitingRegimes

/-- Large maximum-holding-time limiting throughput formula
`q * (lam₀ + lam₁) / (1 + lam₁ / lam₀ + lam₀ / lam₁ + T_p * (lam₀ + lam₁))`. -/
def unitMemoryRateLargeMHT (q lam₀ lam₁ T_p : ℝ) : ℝ :=
  q * (lam₀ + lam₁) / (1 + lam₁ / lam₀ + lam₀ / lam₁ + T_p * (lam₀ + lam₁))

/-- As `W → ∞` for `0 < lam`, `unitMatchProbConditional lam W → 1`. -/
theorem tendsto_unitMatchProbConditional_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun W : ℝ ↦ unitMatchProbConditional lam W) atTop (𝓝 1) := by
  have hexp : Tendsto (fun W : ℝ ↦ Real.exp (-lam * W)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
  simpa only [unitMatchProbConditional_def, sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hexp

/-- Large maximum-holding-time limit: as `W₀, W₁ → ∞`, `unitMemoryRate` converges to
`q * (lam₀ + lam₁) / (1 + lam₁ / lam₀ + lam₀ / lam₁ + T_p * (lam₀ + lam₁))`. -/
theorem tendsto_unitMemoryRate_largeMHT {q lam₀ lam₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hT₀ : 0 ≤ T₀) (hT_swp : 0 ≤ T_swp) :
    let T_p := unitSwapResetDelay T_swp T₀ T₁
    Tendsto (fun p : ℝ × ℝ ↦ unitMemoryRate q lam₀ lam₁ p.1 p.2 T₀ T₁ T_swp)
      (atTop ×ˢ atTop)
      (𝓝 (q * (lam₀ + lam₁) / (1 + lam₁ / lam₀ + lam₀ / lam₁ + T_p * (lam₀ + lam₁)))) := by
  intro T_p
  have hα₀ : Tendsto (fun p : ℝ × ℝ ↦ unitMatchProbConditional lam₁ p.1)
      (atTop ×ˢ atTop) (𝓝 1) := (tendsto_unitMatchProbConditional_atTop hlam₁).comp tendsto_fst
  have hα₁ : Tendsto (fun p : ℝ × ℝ ↦ unitMatchProbConditional lam₀ p.2)
      (atTop ×ˢ atTop) (𝓝 1) := (tendsto_unitMatchProbConditional_atTop hlam₀).comp tendsto_snd
  have hnum := ((hα₀.mul_const lam₀).add (hα₁.mul_const lam₁)).const_mul q
  have hden := ((tendsto_const_nhds (x := (1 : ℝ))).add
    (((hα₀.mul_const lam₀).mul_const (T_p + lam₁⁻¹)).add
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub hα₀).mul_const lam₀).mul_const T₀))).add
    (((hα₁.mul_const lam₁).mul_const (T_p + lam₀⁻¹)).add
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub hα₁).mul_const lam₁).mul_const T₁))
  rw [show q * (1 * lam₀ + 1 * lam₁) = q * (lam₀ + lam₁) by ring] at hnum
  rw [show 1 + (1 * lam₀ * (T_p + lam₁⁻¹) + (1 - 1) * lam₀ * T₀) +
      (1 * lam₁ * (T_p + lam₀⁻¹) + (1 - 1) * lam₁ * T₁) =
      1 + lam₁ / lam₀ + lam₀ / lam₁ + T_p * (lam₀ + lam₁) by simp only [div_eq_mul_inv]; ring]
    at hden
  have hTp : 0 ≤ T_p := unitSwapResetDelay_nonneg (T₁ := T₁) hT_swp hT₀
  refine (hnum.div hden (by positivity)).congr fun p ↦ ?_
  dsimp only [Pi.div_apply, T_p]; exact (unitMemoryRate_def ..).symm

/-- Negligible-delay specialization (`T_p = 0`) of `unitMemoryRateLargeMHT`. -/
theorem unitMemoryRateLargeMHT_zeroDelay (q lam₀ lam₁ : ℝ) :
    unitMemoryRateLargeMHT q lam₀ lam₁ 0 =
      q * (lam₀ + lam₁) / (1 + lam₀ / lam₁ + lam₁ / lam₀) := by
  dsimp only [unitMemoryRateLargeMHT]; ring

/-- Large maximum-holding-time limit with negligible delays (`T₀ = T₁ = T_swp = 0`). -/
theorem tendsto_unitMemoryRate_largeMHT_zeroDelay {q lam₀ lam₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    Tendsto (fun p : ℝ × ℝ ↦ unitMemoryRate q lam₀ lam₁ p.1 p.2 0 0 0)
      (atTop ×ˢ atTop) (𝓝 (q * (lam₀ + lam₁) / (1 + lam₀ / lam₁ + lam₁ / lam₀))) := by
  have h := tendsto_unitMemoryRate_largeMHT (q := q) (T₁ := 0) hlam₀ hlam₁ le_rfl le_rfl
  have hTp : unitSwapResetDelay 0 0 0 = 0 := by simp [unitSwapResetDelay_def]
  rw [← unitMemoryRateLargeMHT_zeroDelay q lam₀ lam₁]
  dsimp only [unitMemoryRateLargeMHT]; simpa only [hTp] using h

/-- Symmetric-link negligible-delay specialization (`lam₀ = lam₁ = lam`, `T_p = 0`) equals
`(2 / 3) * lam * q`. -/
theorem unitMemoryRateLargeMHT_zeroDelay_symm {q lam : ℝ} (hlam : 0 < lam) :
    unitMemoryRateLargeMHT q lam lam 0 = (2 / 3) * lam * q := by
  rw [unitMemoryRateLargeMHT_zeroDelay, div_self hlam.ne']; ring

/-- Large maximum-holding-time limit for symmetric links and negligible delays equals
`(2 / 3) * lam * q`. -/
theorem tendsto_unitMemoryRate_largeMHT_zeroDelay_symm {q lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun p : ℝ × ℝ ↦ unitMemoryRate q lam lam p.1 p.2 0 0 0)
      (atTop ×ˢ atTop) (𝓝 ((2 / 3) * lam * q)) := by
  rw [← unitMemoryRateLargeMHT_zeroDelay_symm hlam, unitMemoryRateLargeMHT_zeroDelay]
  exact tendsto_unitMemoryRate_largeMHT_zeroDelay hlam hlam

/-- Classical expectation of the maximum of two independent `Exp(lam)` random variables:
`∫ x, max x.1 x.2 ∂((expMeasure lam).prod (expMeasure lam)) = 3 / (2 * lam)`. -/
theorem integral_max_expMeasure_prod {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : ℝ × ℝ, max x.1 x.2 ∂((expMeasure lam).prod (expMeasure lam)) = 3 / (2 * lam) := by
  have := isProbabilityMeasure_expMeasure hlam
  let μ := (expMeasure lam).prod (expMeasure lam)
  have hmax : (fun x : ℝ × ℝ ↦ max x.1 x.2) = fun x : ℝ × ℝ ↦ (x.1 + x.2) - unitIdleTime x := by
    funext x; dsimp only [unitIdleTime]; linarith [min_add_max x.1 x.2]
  have hid : Integrable (fun x : ℝ ↦ x) (expMeasure lam) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure hlam 1
  have hf1 : Integrable (fun x : ℝ × ℝ ↦ x.1) μ :=
    measurePreserving_fst.integrable_comp_of_integrable hid
  have hf2 : Integrable (fun x : ℝ × ℝ ↦ x.2) μ :=
    measurePreserving_snd.integrable_comp_of_integrable hid
  have hf12 : Integrable (fun x : ℝ × ℝ ↦ x.1 + x.2) μ := hf1.add hf2
  have hI1 : ∫ x : ℝ × ℝ, x.1 ∂μ = lam⁻¹ := by
    have hmap : ∫ x : ℝ × ℝ, x.1 ∂μ = ∫ a : ℝ, a ∂(μ.map Prod.fst) :=
      (integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable).symm
    rw [hmap, Measure.map_fst_prod, measure_univ, one_smul,
      TauCeti.Probability.integral_id_expMeasure hlam]
  have hI2 : ∫ x : ℝ × ℝ, x.2 ∂μ = lam⁻¹ := by
    have hmap : ∫ x : ℝ × ℝ, x.2 ∂μ = ∫ b : ℝ, b ∂(μ.map Prod.snd) :=
      (integral_map measurable_snd.aemeasurable measurable_id.aestronglyMeasurable).symm
    rw [hmap, Measure.map_snd_prod, measure_univ, one_smul,
      TauCeti.Probability.integral_id_expMeasure hlam]
  change ∫ x : ℝ × ℝ, max x.1 x.2 ∂μ = 3 / (2 * lam)
  rw [hmax, integral_sub hf12 (integrable_unitIdleTime hlam hlam), integral_add hf1 hf2,
    hI1, hI2, integral_unitIdleTime hlam hlam]
  have := hlam.ne'; field_simp; ring

end LimitingRegimes

/-! ### Non-vacuity witness -/

section Witnesses

/-- Non-vacuity witness using the asymmetric reference-link parameters (`lam₀ = 763 / 10`,
`lam₁ = 2445 / 10`, `q = 1 / 2`, positive holding times, and nonnegative delays): all hypotheses
of the unit-memory renewal-reward model hold jointly with strictly positive matching probability,
expected cycle duration, and throughput, and both renewal-reward limits hold. -/
theorem exists_unitMemoryRenewal_witness :
    ∃ (lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ) (q : unitInterval),
      lam₀ = 763 / 10 ∧ lam₁ = 2445 / 10 ∧ (q : ℝ) = 1 / 2 ∧
      0 < lam₀ ∧ 0 < lam₁ ∧ 0 < W₀ ∧ 0 < W₁ ∧ 0 ≤ T₀ ∧ 0 ≤ T₁ ∧ 0 ≤ T_swp ∧
      IsProbabilityMeasure (unitCycleMeasure lam₀ lam₁ q) ∧
      IsProbabilityMeasure (unitRenewalProcessMeasure lam₀ lam₁ q) ∧
      0 < unitMatchProb lam₀ lam₁ W₀ W₁ ∧
      0 < unitExpectedCycleDuration lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp ∧
      0 < unitMemoryRate (q : ℝ) lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp ∧
      (∀ᵐ ω ∂(unitRenewalProcessMeasure lam₀ lam₁ q),
        Tendsto (fun t : ℝ≥0 ↦
            TauCeti.Probability.completedRenewalReward
              (unitCycleDurationSeq W₀ W₁ T₀ T₁ T_swp) (unitCycleRewardSeq W₀ W₁) t ω / (t : ℝ))
          atTop (𝓝 (unitMemoryRate (q : ℝ) lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp))) ∧
      Tendsto (fun t : ℝ≥0 ↦
          (∫ ω, TauCeti.Probability.completedRenewalReward
              (unitCycleDurationSeq W₀ W₁ T₀ T₁ T_swp) (unitCycleRewardSeq W₀ W₁) t ω
              ∂(unitRenewalProcessMeasure lam₀ lam₁ q)) / (t : ℝ))
        atTop (𝓝 (unitMemoryRate (q : ℝ) lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp)) := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hlam₀ : (0 : ℝ) < 763 / 10 := by norm_num
  have hlam₁ : (0 : ℝ) < 2445 / 10 := by norm_num
  have hW₀ : (0 : ℝ) < 1 / 100 := by norm_num
  have hW₁ : (0 : ℝ) < 1 / 100 := by norm_num
  have hT₀ : (0 : ℝ) ≤ 17 / 100000 := by norm_num
  have hT₁ : (0 : ℝ) ≤ 1 / 10000 := by norm_num
  have hT_swp : (0 : ℝ) ≤ 34 / 100000 := by norm_num
  exact ⟨763 / 10, 2445 / 10, 1 / 100, 1 / 100, 17 / 100000, 1 / 10000, 34 / 100000, q,
    rfl, rfl, rfl, hlam₀, hlam₁, hW₀, hW₁, hT₀, hT₁, hT_swp,
    isProbabilityMeasure_unitCycleMeasure hlam₀ hlam₁ q,
    isProbabilityMeasure_unitRenewalProcessMeasure hlam₀ hlam₁ q,
    unitMatchProb_pos hlam₀ hlam₁ hW₀ hW₁,
    unitExpectedCycleDuration_pos hlam₀ hlam₁ hW₀.le hW₁.le hT₀ hT₁ hT_swp,
    unitMemoryRate_pos (by dsimp only [q]; norm_num) hlam₀ hlam₁ hW₀ hW₁ hT₀ hT₁ hT_swp,
    theorem1_unitMemoryRate_ae hlam₀ hlam₁ hW₀.le hW₁.le hT₀ hT₁ hT_swp q,
    theorem1_unitMemoryRate_expected hlam₀ hlam₁ hW₀.le hW₁.le hT₀ hT₁ hT_swp q⟩

end Witnesses

end Papers.arxiv_2608_11429
