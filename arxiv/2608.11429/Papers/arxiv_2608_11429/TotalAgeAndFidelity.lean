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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_11429.QuantumNoiseFidelity
public import Papers.arxiv_2608_11429.UnitMemoryRenewal

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Total Dephasing Age, Conditional Waiting-Time Law, and E2E Fidelity Threshold

Formalization of Sections V-A ("Total Age of Qubits and Waiting Time") and V-B ("E2E Fidelity
Requirement and Maximum Holding Times") of Van Sy Mai, Richard J. La, Abdella Battou,
Abderrahim Amlou, and Cory Nunn, *"On the Swapping Capacity of a Quantum Repeater"*
(arXiv:2608.11429v1, `Final.tex`, lines 848–955), proved under
standard Lean axioms on canonical `Matrix` and `MeasureTheory` carriers.

Main results: `totalDephasingAge`, `w02_markovian_eq_exp_neg_totalDephasingAge`,
`re_trace_e2eState_markovian_eq_totalDephasingAge`, `totalDephasingAge_heralded`, `totalAgeBase`,
`totalDephasingAge_firstArr0`, `totalDephasingAge_firstArr1`, `totalAgeMax`,
`totalAge_le_totalAgeMax`, `totalAgeMax_le_iff`, `condBranchProb0`, `condBranchProb1`,
`cond_matchEvent_eq_convexComb`, `map_sub_cond_firstArr0_inter_matchEvent`,
`map_sub_cond_firstArr1_inter_matchEvent`, `randomAgeRV`, `randomAgeMixturePDF`,
`map_randomAgeRV_cond_matchEvent`, `integral_randomAgeMixturePDF_eq_one`, `ageEntropyHelper`,
`expectedTotalAge_eq_entropy_form`, `expectedTotalAge_pdf_eq_entropy_form`, `markovianE2EFidelity`,
`maxE2EFidelity`, `ageThreshold`, `markovianE2EFidelity_ge_iff_le_ageThreshold`,
`lt_maxE2EFidelity_iff_lt_ageThreshold`, `markovianE2EFidelity_ge_of_mht_bounds`, and
`exists_totalAgeAndFidelity_witness`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_11429

/-! ### Total weighted dephasing age and waiting-time decomposition -/

section TotalDephasingAge

/-- Total weighted dephasing age `γ₀ * a₀R + γ₂ * a₂L + γ₁ * (a₁L + a₁R)` of the four qubits
involved in a three-node swap under Markovian dephasing. -/
def totalDephasingAge (γ₀ γ₁ γ₂ a₀R a₁L a₁R a₂L : ℝ) : ℝ :=
  γ₀ * a₀R + γ₂ * a₂L + γ₁ * (a₁L + a₁R)

/-- Under Markovian dephasing, `w02` equals `w01B * w12B * Real.exp (-totalDephasingAge ...)`. -/
theorem w02_markovian_eq_exp_neg_totalDephasingAge
    (γ₀ γ₁ γ₂ w01B w12B a₀R a₁L a₁R a₂L : ℝ) :
    w02 (markovianDecay γ₀) (markovianDecay γ₁) (markovianDecay γ₂)
        w01B w12B a₀R a₁L a₁R a₂L =
      w01B * w12B * Real.exp (-totalDephasingAge γ₀ γ₁ γ₂ a₀R a₁L a₁R a₂L) :=
  w02_markovian γ₀ γ₁ γ₂ w01B w12B a₀R a₁L a₁R a₂L

/-- Trace E2E fidelity under Markovian decoherence expressed via `totalDephasingAge`. -/
theorem re_trace_e2eState_markovian_eq_totalDephasingAge
    (μ₀ μ₁ μ₂ γ₀ γ₁ γ₂ v01B v12B w01B w12B β₁ a₀R a₁L a₁R a₂L : ℝ) :
    ((bellStatePsiPlus *
      e2eState (markovianDecay μ₀) (markovianDecay μ₁) (markovianDecay μ₂)
        (markovianDecay γ₀) (markovianDecay γ₁) (markovianDecay γ₂)
        v01B v12B w01B w12B β₁ a₀R a₁L a₁R a₂L).trace).re =
      e2eFidelityFormula
        (v02 (markovianDecay μ₀) (markovianDecay μ₁) (markovianDecay μ₂)
          v01B v12B β₁ a₀R a₁L a₁R a₂L)
        (w01B * w12B * Real.exp (-totalDephasingAge γ₀ γ₁ γ₂ a₀R a₁L a₁R a₂L)) := by
  rw [re_trace_e2eState_markovian, v02_markovian, totalDephasingAge]

/-- Heralding-delay expansion with `a₀R = a₁L + T_swp + ℓ₀₁` and `a₂L = a₁R + T_swp + ℓ₁₂`. -/
theorem totalDephasingAge_heralded (γ₀ γ₁ γ₂ ℓ₀₁ ℓ₁₂ T_swp a₁L a₁R : ℝ) :
    totalDephasingAge γ₀ γ₁ γ₂ (a₁L + T_swp + ℓ₀₁) a₁L a₁R (a₁R + T_swp + ℓ₁₂) =
      γ₀ * (ℓ₀₁ + T_swp) + γ₂ * (ℓ₁₂ + T_swp) + (γ₀ + γ₁) * a₁L + (γ₁ + γ₂) * a₁R := by
  dsimp only [totalDephasingAge]; ring

/-- Fixed base component `A₀` of the total weighted dephasing age from latencies and durations. -/
def totalAgeBase (γ₀ γ₁ γ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ : ℝ) : ℝ :=
  γ₀ * ℓ₀₁ + γ₂ * ℓ₁₂ + (γ₀ + γ₂) * T_swp + (γ₀ + γ₁) * τ₀₁ + (γ₁ + γ₂) * τ₁₂

/-- Definitional expansion of `totalAgeBase`. -/
theorem totalAgeBase_def (γ₀ γ₁ γ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ : ℝ) :
    totalAgeBase γ₀ γ₁ γ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ =
      γ₀ * ℓ₀₁ + γ₂ * ℓ₁₂ + (γ₀ + γ₂) * T_swp + (γ₀ + γ₁) * τ₀₁ + (γ₁ + γ₂) * τ₁₂ := rfl

/-- When link `0` arrives first (`a₁L = τ₀₁ + δ₁`, `a₁R = τ₁₂`), `A = A₀ + (γ₀ + γ₁) * δ₁`. -/
theorem totalDephasingAge_firstArr0 (γ₀ γ₁ γ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁ : ℝ) :
    totalDephasingAge γ₀ γ₁ γ₂ ((τ₀₁ + δ₁) + T_swp + ℓ₀₁) (τ₀₁ + δ₁) τ₁₂
        (τ₁₂ + T_swp + ℓ₁₂) =
      totalAgeBase γ₀ γ₁ γ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ + (γ₀ + γ₁) * δ₁ := by
  rw [totalDephasingAge_heralded]; dsimp only [totalAgeBase]; ring

/-- When link `1` arrives first (`a₁L = τ₀₁`, `a₁R = τ₁₂ + δ₁`), `A = A₀ + (γ₁ + γ₂) * δ₁`. -/
theorem totalDephasingAge_firstArr1 (γ₀ γ₁ γ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁ : ℝ) :
    totalDephasingAge γ₀ γ₁ γ₂ (τ₀₁ + T_swp + ℓ₀₁) τ₀₁ (τ₁₂ + δ₁)
        ((τ₁₂ + δ₁) + T_swp + ℓ₁₂) =
      totalAgeBase γ₀ γ₁ γ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ + (γ₁ + γ₂) * δ₁ := by
  rw [totalDephasingAge_heralded]; dsimp only [totalAgeBase]; ring

/-- Worst-case total weighted dephasing age `A₀ + max (γ₀₁ * W₀) (γ₁₂ * W₁)`. -/
def totalAgeMax (A₀ γ₀₁ γ₁₂ W₀ W₁ : ℝ) : ℝ :=
  A₀ + max (γ₀₁ * W₀) (γ₁₂ * W₁)

/-- Definitional expansion of `totalAgeMax`. -/
theorem totalAgeMax_def (A₀ γ₀₁ γ₁₂ W₀ W₁ : ℝ) :
    totalAgeMax A₀ γ₀₁ γ₁₂ W₀ W₁ = A₀ + max (γ₀₁ * W₀) (γ₁₂ * W₁) := rfl

/-- Distribution-free upper bound `A₀ + Z ≤ totalAgeMax A₀ γ₀₁ γ₁₂ W₀ W₁` under MHT cutoffs. -/
theorem totalAge_le_totalAgeMax {A₀ γ₀₁ γ₁₂ W₀ W₁ Z : ℝ}
    (hγ₀₁ : 0 ≤ γ₀₁) (hγ₁₂ : 0 ≤ γ₁₂)
    (hZ : (∃ δ₁, δ₁ ≤ W₀ ∧ Z = γ₀₁ * δ₁) ∨ (∃ δ₁, δ₁ ≤ W₁ ∧ Z = γ₁₂ * δ₁)) :
    A₀ + Z ≤ totalAgeMax A₀ γ₀₁ γ₁₂ W₀ W₁ := by
  rcases hZ with ⟨δ₁, hδ, rfl⟩ | ⟨δ₁, hδ, rfl⟩
  · exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hδ hγ₀₁).trans (le_max_left _ _))
  · exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hδ hγ₁₂).trans (le_max_right _ _))

/-- For `0 < γ₀₁, γ₁₂`, `totalAgeMax ≤ A_thr` iff `W₀ ≤ (A_thr - A₀) / γ₀₁` and
`W₁ ≤ (A_thr - A₀) / γ₁₂`. -/
theorem totalAgeMax_le_iff {A₀ γ₀₁ γ₁₂ W₀ W₁ A_thr : ℝ}
    (hγ₀₁ : 0 < γ₀₁) (hγ₁₂ : 0 < γ₁₂) :
    totalAgeMax A₀ γ₀₁ γ₁₂ W₀ W₁ ≤ A_thr ↔
      W₀ ≤ (A_thr - A₀) / γ₀₁ ∧ W₁ ≤ (A_thr - A₀) / γ₁₂ := by
  dsimp only [totalAgeMax]
  rw [← le_sub_iff_add_le', max_le_iff, le_div_iff₀' hγ₀₁, le_div_iff₀' hγ₁₂]

end TotalDephasingAge

/-! ### Conditional branch probabilities and truncated-exponential waiting-time law -/

section ConditionalWaitingLaw

/-- Conditional probability `p_{0|S} = (lam₀ * α₀) / (lam₀ * α₀ + lam₁ * α₁)` that link `0`
arrived first given a match. -/
def condBranchProb0 (lam₀ lam₁ W₀ W₁ : ℝ) : ℝ :=
  (lam₀ * unitMatchProbConditional lam₁ W₀) /
    (lam₀ * unitMatchProbConditional lam₁ W₀ + lam₁ * unitMatchProbConditional lam₀ W₁)

/-- Conditional probability `p_{1|S} = (lam₁ * α₁) / (lam₀ * α₀ + lam₁ * α₁)` that link `1`
arrived first given a match. -/
def condBranchProb1 (lam₀ lam₁ W₀ W₁ : ℝ) : ℝ :=
  (lam₁ * unitMatchProbConditional lam₀ W₁) /
    (lam₀ * unitMatchProbConditional lam₁ W₀ + lam₁ * unitMatchProbConditional lam₀ W₁)

/-- Strict positivity of `condBranchProb0`. -/
theorem condBranchProb0_pos {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) :
    0 < condBranchProb0 lam₀ lam₁ W₀ W₁ := by
  have := unitMatchProbConditional_pos hlam₁ hW₀; have := unitMatchProbConditional_pos hlam₀ hW₁
  dsimp only [condBranchProb0]; positivity

/-- Strict positivity of `condBranchProb1`. -/
theorem condBranchProb1_pos {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) :
    0 < condBranchProb1 lam₀ lam₁ W₀ W₁ := by
  have := unitMatchProbConditional_pos hlam₁ hW₀; have := unitMatchProbConditional_pos hlam₀ hW₁
  dsimp only [condBranchProb1]; positivity

/-- The conditional branch probabilities sum to `1`. -/
theorem condBranchProb0_add_condBranchProb1 {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) :
    condBranchProb0 lam₀ lam₁ W₀ W₁ + condBranchProb1 lam₀ lam₁ W₀ W₁ = 1 := by
  have := unitMatchProbConditional_pos hlam₁ hW₀; have := unitMatchProbConditional_pos hlam₀ hW₁
  dsimp only [condBranchProb0, condBranchProb1]; rw [← add_div]; exact div_self (by positivity)

/-- Explicit description of `firstArr0Set ∩ matchEvent W₀ W₁`. -/
theorem firstArr0Set_inter_matchEvent_eq (W₀ W₁ : ℝ) :
    firstArr0Set ∩ matchEvent W₀ W₁ = {x : ℝ × ℝ | x.1 < x.2 ∧ x.2 - x.1 ≤ W₀} :=
  Set.ext fun _ ↦
    ⟨fun ⟨h1, h2⟩ ↦ h2.elim id fun h ↦ absurd h.1 (lt_asymm h1), fun h ↦ ⟨h.1, Or.inl h⟩⟩

/-- Explicit description of `firstArr1Set ∩ matchEvent W₀ W₁`. -/
theorem firstArr1Set_inter_matchEvent_eq (W₀ W₁ : ℝ) :
    firstArr1Set ∩ matchEvent W₀ W₁ = {x : ℝ × ℝ | x.2 < x.1 ∧ x.1 - x.2 ≤ W₁} :=
  Set.ext fun _ ↦
    ⟨fun ⟨h1, h2⟩ ↦ h2.elim (fun h ↦ absurd h.1 (lt_asymm h1)) id, fun h ↦ ⟨h.1, Or.inr h⟩⟩

/-- On the two-clock exponential space, `P(G₀ ∩ S) / P(S) = condBranchProb0 lam₀ lam₁ W₀ W₁`. -/
theorem measureReal_firstArr0_inter_matchEvent_div_matchEvent {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) :
    ((expMeasure lam₀).prod (expMeasure lam₁)).real (firstArr0Set ∩ matchEvent W₀ W₁) /
        ((expMeasure lam₀).prod (expMeasure lam₁)).real (matchEvent W₀ W₁) =
      condBranchProb0 lam₀ lam₁ W₀ W₁ := by
  rw [firstArr0Set_inter_matchEvent_eq, measureReal_firstArr0_inter_matchEvent hlam₀ hlam₁ hW₀.le,
    measureReal_matchEvent hlam₀ hlam₁ hW₀.le hW₁.le, unitMatchProb_def]
  dsimp only [condBranchProb0]
  rw [div_mul_eq_mul_div, div_div_div_cancel_right₀ (add_pos hlam₀ hlam₁).ne']

/-- On the two-clock exponential space, `P(G₁ ∩ S) / P(S) = condBranchProb1 lam₀ lam₁ W₀ W₁`. -/
theorem measureReal_firstArr1_inter_matchEvent_div_matchEvent {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) :
    ((expMeasure lam₀).prod (expMeasure lam₁)).real (firstArr1Set ∩ matchEvent W₀ W₁) /
        ((expMeasure lam₀).prod (expMeasure lam₁)).real (matchEvent W₀ W₁) =
      condBranchProb1 lam₀ lam₁ W₀ W₁ := by
  rw [firstArr1Set_inter_matchEvent_eq, measureReal_firstArr1_inter_matchEvent hlam₀ hlam₁ hW₁.le,
    measureReal_matchEvent hlam₀ hlam₁ hW₀.le hW₁.le, unitMatchProb_def]
  dsimp only [condBranchProb1]
  rw [div_mul_eq_mul_div, div_div_div_cancel_right₀ (add_pos hlam₀ hlam₁).ne']

/-- Conditional probability `(P[|matchEvent W₀ W₁]).real firstArr0Set` equals `condBranchProb0`. -/
theorem cond_matchEvent_real_firstArr0Set {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) :
    (((expMeasure lam₀).prod (expMeasure lam₁))[|matchEvent W₀ W₁]).real firstArr0Set =
      condBranchProb0 lam₀ lam₁ W₀ W₁ := by
  rw [measureReal_def, cond_apply (measurableSet_matchEvent W₀ W₁), Set.inter_comm,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, ← div_eq_inv_mul]
  exact measureReal_firstArr0_inter_matchEvent_div_matchEvent hlam₀ hlam₁ hW₀ hW₁

/-- Conditional probability `(P[|matchEvent W₀ W₁]).real firstArr1Set` equals `condBranchProb1`. -/
theorem cond_matchEvent_real_firstArr1Set {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) :
    (((expMeasure lam₀).prod (expMeasure lam₁))[|matchEvent W₀ W₁]).real firstArr1Set =
      condBranchProb1 lam₀ lam₁ W₀ W₁ := by
  rw [measureReal_def, cond_apply (measurableSet_matchEvent W₀ W₁), Set.inter_comm,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, ← div_eq_inv_mul]
  exact measureReal_firstArr1_inter_matchEvent_div_matchEvent hlam₀ hlam₁ hW₀ hW₁

private lemma expProd_measure_eq_ofReal_real {lam₀ lam₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (s : Set (ℝ × ℝ)) :
    ((expMeasure lam₀).prod (expMeasure lam₁)) s =
      ENNReal.ofReal (((expMeasure lam₀).prod (expMeasure lam₁)).real s) := by
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The two-clock exponential measure conditioned on `matchEvent W₀ W₁` is a probability measure. -/
theorem isProbabilityMeasure_cond_matchEvent {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) :
    IsProbabilityMeasure (((expMeasure lam₀).prod (expMeasure lam₁))[|matchEvent W₀ W₁]) := by
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  refine cond_isProbabilityMeasure_of_finite ?_ (measure_ne_top _ _)
  rw [expProd_measure_eq_ofReal_real hlam₀ hlam₁,
    measureReal_matchEvent hlam₀ hlam₁ hW₀.le hW₁.le, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact unitMatchProb_pos hlam₀ hlam₁ hW₀ hW₁

/-- Exact mixture decomposition of the two-clock measure conditioned on `matchEvent W₀ W₁` into
its two first-arrival branches weighted by `condBranchProb0` and `condBranchProb1`. -/
theorem cond_matchEvent_eq_convexComb {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) :
    ((expMeasure lam₀).prod (expMeasure lam₁))[|matchEvent W₀ W₁] =
      ENNReal.ofReal (condBranchProb0 lam₀ lam₁ W₀ W₁) •
          ((expMeasure lam₀).prod (expMeasure lam₁))[|firstArr0Set ∩ matchEvent W₀ W₁] +
      ENNReal.ofReal (condBranchProb1 lam₀ lam₁ W₀ W₁) •
          ((expMeasure lam₀).prod (expMeasure lam₁))[|firstArr1Set ∩ matchEvent W₀ W₁] := by
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  let P := (expMeasure lam₀).prod (expMeasure lam₁); let S := matchEvent W₀ W₁
  let A₀ := firstArr0Set ∩ S; let A₁ := firstArr1Set ∩ S
  have hmS : MeasurableSet S := measurableSet_matchEvent W₀ W₁
  have hmA₀ : MeasurableSet A₀ := measurableSet_firstArr0Set.inter hmS
  have hmA₁ : MeasurableSet A₁ := measurableSet_firstArr1Set.inter hmS
  have hS_pos : 0 < P.real S := by
    rw [measureReal_matchEvent hlam₀ hlam₁ hW₀.le hW₁.le]
    exact unitMatchProb_pos hlam₀ hlam₁ hW₀ hW₁
  have hA₀_ne : P A₀ ≠ 0 := by
    dsimp only [P, A₀, S]; rw [expProd_measure_eq_ofReal_real hlam₀ hlam₁,
      firstArr0Set_inter_matchEvent_eq, measureReal_firstArr0_inter_matchEvent hlam₀ hlam₁ hW₀.le,
      ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have := unitMatchProbConditional_pos hlam₁ hW₀; positivity
  have hA₁_ne : P A₁ ≠ 0 := by
    dsimp only [P, A₁, S]; rw [expProd_measure_eq_ofReal_real hlam₀ hlam₁,
      firstArr1Set_inter_matchEvent_eq, measureReal_firstArr1_inter_matchEvent hlam₀ hlam₁ hW₁.le,
      ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have := unitMatchProbConditional_pos hlam₀ hW₁; positivity
  have hdiv : ∀ A, ENNReal.ofReal (P.real A / P.real S) = (P S)⁻¹ * P A := fun A ↦ by
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hS_pos.le),
      ENNReal.ofReal_inv_of_pos hS_pos, ← expProd_measure_eq_ofReal_real hlam₀ hlam₁ S,
      ← expProd_measure_eq_ofReal_real hlam₀ hlam₁ A]
  have hc₀ := (congrArg ENNReal.ofReal
    (measureReal_firstArr0_inter_matchEvent_div_matchEvent hlam₀ hlam₁ hW₀ hW₁)).symm.trans
    (hdiv A₀)
  have hc₁ := (congrArg ENNReal.ofReal
    (measureReal_firstArr1_inter_matchEvent_div_matchEvent hlam₀ hlam₁ hW₀ hW₁)).symm.trans
    (hdiv A₁)
  ext E hE
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    cond_apply hmS, cond_apply hmA₀, cond_apply hmA₁, hc₀, hc₁]
  have hm₀ : (P S)⁻¹ * P A₀ * ((P A₀)⁻¹ * P (A₀ ∩ E)) = (P S)⁻¹ * P (A₀ ∩ E) := by
    rw [mul_assoc, ← mul_assoc (P A₀), ENNReal.mul_inv_cancel hA₀_ne (measure_ne_top P A₀), one_mul]
  have hm₁ : (P S)⁻¹ * P A₁ * ((P A₁)⁻¹ * P (A₁ ∩ E)) = (P S)⁻¹ * P (A₁ ∩ E) := by
    rw [mul_assoc, ← mul_assoc (P A₁), ENNReal.mul_inv_cancel hA₁_ne (measure_ne_top P A₁), one_mul]
  have hU : S ∩ E = (A₀ ∩ E) ∪ (A₁ ∩ E) := Set.ext fun _ ↦
    ⟨fun ⟨hS, hE⟩ ↦ hS.elim (fun h ↦ Or.inl ⟨⟨h.1, Or.inl h⟩, hE⟩)
      (fun h ↦ Or.inr ⟨⟨h.1, Or.inr h⟩, hE⟩),
     fun h ↦ h.elim (fun ⟨⟨_, hS⟩, hE⟩ ↦ ⟨hS, hE⟩) (fun ⟨⟨_, hS⟩, hE⟩ ↦ ⟨hS, hE⟩)⟩
  have hdisj : Disjoint (A₀ ∩ E) (A₁ ∩ E) := Set.disjoint_left.mpr fun x h0 h1 ↦
    lt_asymm (show x.1 < x.2 from h0.1.1) (show x.2 < x.1 from h1.1.1)
  rw [hm₀, hm₁, ← mul_add, ← measure_union hdisj (hmA₁.inter hE), ← hU]

/-- Conditional on link `0` arriving first and a match occurring within `W₀`, the waiting time
`x ↦ x.2 - x.1` has exact law `truncExpMeasure lam₁ W₀`. -/
theorem map_sub_cond_firstArr0_inter_matchEvent {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) :
    (((expMeasure lam₀).prod (expMeasure lam₁))[|firstArr0Set ∩ matchEvent W₀ W₁]).map
        (fun x : ℝ × ℝ ↦ x.2 - x.1) =
      truncExpMeasure lam₁ W₀ := by
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  let P := (expMeasure lam₀).prod (expMeasure lam₁); let A₀ := firstArr0Set ∩ matchEvent W₀ W₁
  have hmA₀ : MeasurableSet A₀ := measurableSet_firstArr0Set.inter (measurableSet_matchEvent W₀ W₁)
  have hmSub : Measurable (fun x : ℝ × ℝ ↦ x.2 - x.1) := measurable_snd.sub measurable_fst
  have hPA₀ : P A₀ = ENNReal.ofReal (lam₀ / (lam₀ + lam₁)) * (expMeasure lam₁) (Set.Ioo 0 W₀) := by
    dsimp only [P, A₀]
    rw [expProd_measure_eq_ofReal_real hlam₀ hlam₁, firstArr0Set_inter_matchEvent_eq,
      measureReal_firstArr0_inter_matchEvent hlam₀ hlam₁ hW₀.le, unitMatchProbConditional_def,
      neg_mul, ENNReal.ofReal_mul (by positivity), expMeasure_Ioo_zero hlam₁ hW₀.le]
  have hc₀_ne : ENNReal.ofReal (lam₀ / (lam₀ + lam₁)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hmgf : ∫⁻ a, ENNReal.ofReal (Real.exp (-(lam₁ * a))) ∂(expMeasure lam₀) =
      ENNReal.ofReal (lam₀ / (lam₀ + lam₁)) := by
    have hlt : -lam₁ < lam₀ := by linarith
    have hint : Integrable (fun a : ℝ ↦ Real.exp (-(lam₁ * a))) (expMeasure lam₀) := by
      simpa only [neg_mul] using (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hlam₀).2 hlt
    have hI : ∫ a : ℝ, Real.exp (-(lam₁ * a)) ∂(expMeasure lam₀) = lam₀ / (lam₀ + lam₁) := by
      have h := TauCeti.Probability.mgf_id_expMeasure hlam₀ hlt
      change ∫ a : ℝ, Real.exp (-lam₁ * a) ∂(expMeasure lam₀) = lam₀ / (lam₀ - -lam₁) at h
      simpa only [neg_mul, sub_neg_eq_add] using h
    rw [← hI]; exact (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).symm
  ext B hB
  rw [Measure.map_apply hmSub hB, cond_apply hmA₀, truncExpMeasure_apply]
  have hPE : P (A₀ ∩ (fun x : ℝ × ℝ ↦ x.2 - x.1) ⁻¹' B) =
      ENNReal.ofReal (lam₀ / (lam₀ + lam₁)) * (expMeasure lam₁) (Set.Ioo 0 W₀ ∩ B) := by
    rw [Measure.prod_apply (hmA₀.inter (hmSub hB))]
    have hae : (fun a : ℝ ↦
          (expMeasure lam₁) (Prod.mk a ⁻¹' (A₀ ∩ (fun x : ℝ × ℝ ↦ x.2 - x.1) ⁻¹' B))) =ᵐ[
          expMeasure lam₀]
        fun a : ℝ ↦ ENNReal.ofReal (Real.exp (-(lam₁ * a))) *
          (expMeasure lam₁) (Set.Ioo 0 W₀ ∩ B) := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam₀] with a ha
      have hslice : Prod.mk a ⁻¹' (A₀ ∩ (fun x : ℝ × ℝ ↦ x.2 - x.1) ⁻¹' B) =
          Set.Ioi a ∩ (fun b : ℝ ↦ b - a) ⁻¹' (Set.Ioc 0 W₀ ∩ B) := by
        ext b; simp only [A₀, firstArr0Set_inter_matchEvent_eq, Set.mem_preimage,
          Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Ioc]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, ⟨sub_pos.mpr h1, h2⟩, h3⟩,
          fun ⟨h1, ⟨_, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
      have hIoi : (expMeasure lam₁) (Set.Ioi a) = ENNReal.ofReal (Real.exp (-(lam₁ * a))) := by
        rw [TauCeti.Probability.measure_Ioi_expMeasure hlam₁ a,
          ite_eq_left_iff.mpr fun h ↦ absurd ha.le h]
      have hIoi_ne : (expMeasure lam₁) (Set.Ioi a) ≠ 0 := by
        rw [hIoi, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
      have hIoc_eq :
          (expMeasure lam₁) (Set.Ioc 0 W₀ ∩ B) = (expMeasure lam₁) (Set.Ioo 0 W₀ ∩ B) := by
        have hdiff : Set.Ioo (0 : ℝ) W₀ ∩ B = (Set.Ioc 0 W₀ ∩ B) \ {W₀} := Set.ext fun _ ↦
          ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨⟨h1, h2.le⟩, h3⟩, h2.ne⟩,
           fun ⟨⟨⟨h1, h2⟩, h3⟩, hne⟩ ↦ ⟨⟨h1, lt_of_le_of_ne h2 hne⟩, h3⟩⟩
        rw [hdiff, measure_sdiff_null (measure_singleton W₀)]
      have hsub : Measurable (fun b : ℝ ↦ b - a) := measurable_id.sub measurable_const
      rw [hslice, ← one_mul ((expMeasure lam₁) _),
        ← ENNReal.mul_inv_cancel hIoi_ne (measure_ne_top _ _), mul_assoc,
        ← cond_apply measurableSet_Ioi, hIoi, ← Measure.map_apply hsub (measurableSet_Ioc.inter hB),
        TauCeti.Probability.map_sub_cond_expMeasure hlam₁ ha.le, hIoc_eq]
    rw [lintegral_congr_ae hae, lintegral_mul_const _ (by fun_prop), hmgf]
  rw [hPA₀, hPE, ENNReal.mul_inv (Or.inl hc₀_ne) (Or.inl ENNReal.ofReal_ne_top), mul_assoc,
    ← mul_assoc ((expMeasure lam₁) (Set.Ioo 0 W₀))⁻¹,
    mul_comm ((expMeasure lam₁) (Set.Ioo 0 W₀))⁻¹, ← mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel hc₀_ne ENNReal.ofReal_ne_top, one_mul]

/-- Conditional on link `1` arriving first and a match occurring within `W₁`, the waiting time
`x ↦ x.1 - x.2` has exact law `truncExpMeasure lam₀ W₁`. -/
theorem map_sub_cond_firstArr1_inter_matchEvent {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₁ : 0 < W₁) :
    (((expMeasure lam₀).prod (expMeasure lam₁))[|firstArr1Set ∩ matchEvent W₀ W₁]).map
        (fun x : ℝ × ℝ ↦ x.1 - x.2) =
      truncExpMeasure lam₀ W₁ := by
  have := isProbabilityMeasure_expMeasure hlam₀; have := isProbabilityMeasure_expMeasure hlam₁
  have hpre : firstArr1Set ∩ matchEvent W₀ W₁ =
      Prod.swap ⁻¹' (firstArr0Set ∩ matchEvent W₁ W₀) := by
    rw [firstArr1Set_inter_matchEvent_eq, firstArr0Set_inter_matchEvent_eq]; rfl
  have hswap : (((expMeasure lam₀).prod (expMeasure lam₁))[|firstArr1Set ∩ matchEvent W₀ W₁]).map
      Prod.swap =
      ((expMeasure lam₁).prod (expMeasure lam₀))[|firstArr0Set ∩ matchEvent W₁ W₀] := by
    have hm0 := measurableSet_firstArr0Set.inter (measurableSet_matchEvent W₁ W₀)
    have hm1 := measurableSet_firstArr1Set.inter (measurableSet_matchEvent W₀ W₁)
    ext s hs
    rw [Measure.map_apply measurable_swap hs, cond_apply hm1, cond_apply hm0, hpre,
      ← Set.preimage_inter, ← Measure.map_apply measurable_swap hm0,
      ← Measure.map_apply measurable_swap (hm0.inter hs), Measure.prod_swap]
  have hmSub : Measurable (fun y : ℝ × ℝ ↦ y.2 - y.1) := measurable_snd.sub measurable_fst
  rw [show (fun x : ℝ × ℝ ↦ x.1 - x.2) = (fun y : ℝ × ℝ ↦ y.2 - y.1) ∘ Prod.swap from rfl,
    ← Measure.map_map hmSub measurable_swap, hswap]
  exact map_sub_cond_firstArr0_inter_matchEvent hlam₁ hlam₀ hW₁

end ConditionalWaitingLaw

/-! ### Random age mixture PDF, entropy helper, and expected total age -/

section MixtureDensityAndExpectedAge

/-- Random waiting-time component `Z` of the total weighted dephasing age on the two-clock space:
`γ₀₁ * (x.2 - x.1)` if `x.1 < x.2`, else `γ₁₂ * (x.1 - x.2)`. -/
def randomAgeRV (γ₀₁ γ₁₂ : ℝ) (x : ℝ × ℝ) : ℝ :=
  if x.1 < x.2 then γ₀₁ * (x.2 - x.1) else γ₁₂ * (x.1 - x.2)

/-- Measurability of `randomAgeRV γ₀₁ γ₁₂`. -/
@[fun_prop]
theorem measurable_randomAgeRV (γ₀₁ γ₁₂ : ℝ) : Measurable (randomAgeRV γ₀₁ γ₁₂) :=
  Measurable.ite measurableSet_firstArr0Set
    (measurable_const.mul (measurable_snd.sub measurable_fst))
    (measurable_const.mul (measurable_fst.sub measurable_snd))

/-- Nonnegativity of `randomAgeRV` on `matchEvent W₀ W₁`. -/
theorem randomAgeRV_nonneg_of_mem_matchEvent {γ₀₁ γ₁₂ W₀ W₁ : ℝ} {x : ℝ × ℝ}
    (hγ₀₁ : 0 ≤ γ₀₁) (hγ₁₂ : 0 ≤ γ₁₂) (hx : x ∈ matchEvent W₀ W₁) :
    0 ≤ randomAgeRV γ₀₁ γ₁₂ x := by
  dsimp only [randomAgeRV]; rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]; exact mul_nonneg hγ₀₁ (sub_nonneg.mpr h1.le)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_asymm h1)]
    exact mul_nonneg hγ₁₂ (sub_nonneg.mpr h1.le)

/-- On `matchEvent W₀ W₁`, `A₀ + randomAgeRV γ₀₁ γ₁₂ x ≤ totalAgeMax A₀ γ₀₁ γ₁₂ W₀ W₁`. -/
theorem randomAgeRV_le_totalAgeMax_of_mem_matchEvent {A₀ γ₀₁ γ₁₂ W₀ W₁ : ℝ} {x : ℝ × ℝ}
    (hγ₀₁ : 0 ≤ γ₀₁) (hγ₁₂ : 0 ≤ γ₁₂) (hx : x ∈ matchEvent W₀ W₁) :
    A₀ + randomAgeRV γ₀₁ γ₁₂ x ≤ totalAgeMax A₀ γ₀₁ γ₁₂ W₀ W₁ := by
  refine totalAge_le_totalAgeMax hγ₀₁ hγ₁₂ ?_; rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨x.2 - x.1, h2, by dsimp only [randomAgeRV]; rw [ite_eq_left_iff.mpr (by tauto)]⟩
  · exact Or.inr ⟨x.1 - x.2, h2, by
      dsimp only [randomAgeRV]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_asymm h1)]⟩

/-- Mixture probability density `g_Z` of the random dephasing-age component `Z` conditional on a
successful match. -/
def randomAgeMixturePDF (lam₀ lam₁ W₀ W₁ γ₀₁ γ₁₂ z : ℝ) : ℝ :=
  (condBranchProb0 lam₀ lam₁ W₀ W₁ / γ₀₁) * truncExpPDFReal lam₁ W₀ (z / γ₀₁) +
    (condBranchProb1 lam₀ lam₁ W₀ W₁ / γ₁₂) * truncExpPDFReal lam₀ W₁ (z / γ₁₂)

/-- Pointwise nonnegativity of `randomAgeMixturePDF`. -/
theorem randomAgeMixturePDF_nonneg {lam₀ lam₁ W₀ W₁ γ₀₁ γ₁₂ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁)
    (hγ₀₁ : 0 < γ₀₁) (hγ₁₂ : 0 < γ₁₂) (z : ℝ) :
    0 ≤ randomAgeMixturePDF lam₀ lam₁ W₀ W₁ γ₀₁ γ₁₂ z := by
  have := condBranchProb0_pos hlam₀ hlam₁ hW₀ hW₁; have := condBranchProb1_pos hlam₀ hlam₁ hW₀ hW₁
  have := truncExpPDFReal_nonneg hlam₁ (W := W₀) (z / γ₀₁)
  have := truncExpPDFReal_nonneg hlam₀ (W := W₁) (z / γ₁₂)
  dsimp only [randomAgeMixturePDF]; positivity

/-- Measurability of `randomAgeMixturePDF`. -/
@[fun_prop]
theorem measurable_randomAgeMixturePDF (lam₀ lam₁ W₀ W₁ γ₀₁ γ₁₂ : ℝ) :
    Measurable (randomAgeMixturePDF lam₀ lam₁ W₀ W₁ γ₀₁ γ₁₂) :=
  (measurable_const.mul ((measurable_truncExpPDFReal lam₁ W₀).comp (measurable_id.div_const γ₀₁)))
    |>.add (measurable_const.mul
      ((measurable_truncExpPDFReal lam₀ W₁).comp (measurable_id.div_const γ₁₂)))

private lemma map_mul_left_truncExpMeasure {r W γ : ℝ} (hr : 0 < r) (hW : 0 < W) (hγ : 0 < γ) :
    (truncExpMeasure r W).map (γ * ·) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (γ⁻¹ * truncExpPDFReal r W (z / γ))) := by
  rw [truncExpMeasure_eq_withDensity hr hW]; ext s hs
  rw [Measure.map_apply (measurable_const_mul γ) hs,
    withDensity_apply (truncExpPDF r W) ((measurable_const_mul γ) hs),
    withDensity_apply _ hs, ← lintegral_indicator ((measurable_const_mul γ) hs)]
  have hcomp : ((γ * ·) ⁻¹' s).indicator (truncExpPDF r W) =
      fun u ↦ s.indicator (fun z ↦ truncExpPDF r W (z / γ)) (γ * u) := by
    funext u; by_cases hu : γ * u ∈ s
    · rw [Set.indicator_of_mem (show u ∈ (γ * ·) ⁻¹' s from hu), Set.indicator_of_mem hu,
        mul_div_cancel_left₀ u hγ.ne']
    · rw [Set.indicator_of_notMem (show u ∉ (γ * ·) ⁻¹' s from hu), Set.indicator_of_notMem hu]
  have hm : Measurable (s.indicator (fun z ↦ truncExpPDF r W (z / γ))) :=
    ((measurable_truncExpPDF r W).comp (measurable_id.div_const γ)).indicator hs
  rw [hcomp, ← lintegral_map hm (measurable_const_mul γ), Real.map_volume_mul_left hγ.ne',
    lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.mpr hγ), lintegral_indicator hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hs fun z _ ↦ ?_
  rw [truncExpPDF_def, ← ENNReal.ofReal_mul (inv_nonneg.mpr hγ.le)]

private lemma map_cond_congr_on {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {A : Set α} (hA : MeasurableSet A) {f g : α → β}
    (hf : Measurable f) (hg : Measurable g) (h : ∀ x ∈ A, f x = g x) :
    (P[|A]).map f = (P[|A]).map g := by
  ext s hs; rw [Measure.map_apply hf hs, Measure.map_apply hg hs, cond_apply hA, cond_apply hA]
  congr 2; ext x
  exact ⟨fun ⟨hx, hfx⟩ ↦ ⟨hx, show g x ∈ s from h x hx ▸ hfx⟩,
    fun ⟨hx, hgx⟩ ↦ ⟨hx, show f x ∈ s from (h x hx).symm ▸ hgx⟩⟩

private lemma map_randomAgeRV_cond_firstArr0 {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (γ₀₁ γ₁₂ : ℝ) :
    (((expMeasure lam₀).prod (expMeasure lam₁))[|firstArr0Set ∩ matchEvent W₀ W₁]).map
        (randomAgeRV γ₀₁ γ₁₂) =
      (truncExpMeasure lam₁ W₀).map (γ₀₁ * ·) := by
  have hmA₀ := measurableSet_firstArr0Set.inter (measurableSet_matchEvent W₀ W₁)
  have hmSub : Measurable (fun x : ℝ × ℝ ↦ x.2 - x.1) := measurable_snd.sub measurable_fst
  rw [map_cond_congr_on hmA₀ (measurable_randomAgeRV γ₀₁ γ₁₂)
      ((measurable_const_mul γ₀₁).comp hmSub) (fun x hx ↦ by
        dsimp only [randomAgeRV, Function.comp_apply]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (show x.1 < x.2 from hx.1) h]),
    ← Measure.map_map (measurable_const_mul γ₀₁) hmSub,
    map_sub_cond_firstArr0_inter_matchEvent hlam₀ hlam₁ hW₀]

private lemma map_randomAgeRV_cond_firstArr1 {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₁ : 0 < W₁) (γ₀₁ γ₁₂ : ℝ) :
    (((expMeasure lam₀).prod (expMeasure lam₁))[|firstArr1Set ∩ matchEvent W₀ W₁]).map
        (randomAgeRV γ₀₁ γ₁₂) =
      (truncExpMeasure lam₀ W₁).map (γ₁₂ * ·) := by
  have hmA₁ := measurableSet_firstArr1Set.inter (measurableSet_matchEvent W₀ W₁)
  have hmSub : Measurable (fun x : ℝ × ℝ ↦ x.1 - x.2) := measurable_fst.sub measurable_snd
  rw [map_cond_congr_on hmA₁ (measurable_randomAgeRV γ₀₁ γ₁₂)
      ((measurable_const_mul γ₁₂).comp hmSub) (fun x hx ↦ by
        dsimp only [randomAgeRV, Function.comp_apply]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_asymm (show x.2 < x.1 from hx.1))]),
    ← Measure.map_map (measurable_const_mul γ₁₂) hmSub,
    map_sub_cond_firstArr1_inter_matchEvent hlam₀ hlam₁ hW₁]

/-- Exact pushforward law: conditional on `matchEvent W₀ W₁`, `randomAgeRV γ₀₁ γ₁₂` has Lebesgue
density `randomAgeMixturePDF`. -/
theorem map_randomAgeRV_cond_matchEvent {lam₀ lam₁ W₀ W₁ γ₀₁ γ₁₂ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁)
    (hγ₀₁ : 0 < γ₀₁) (hγ₁₂ : 0 < γ₁₂) :
    (((expMeasure lam₀).prod (expMeasure lam₁))[|matchEvent W₀ W₁]).map (randomAgeRV γ₀₁ γ₁₂) =
      volume.withDensity
        (fun z ↦ ENNReal.ofReal (randomAgeMixturePDF lam₀ lam₁ W₀ W₁ γ₀₁ γ₁₂ z)) := by
  have hmZ := measurable_randomAgeRV γ₀₁ γ₁₂
  have hp₀ := (condBranchProb0_pos hlam₀ hlam₁ hW₀ hW₁).le
  have hp₁ := (condBranchProb1_pos hlam₀ hlam₁ hW₀ hW₁).le
  have hm₀ : Measurable (fun z : ℝ ↦ ENNReal.ofReal (γ₀₁⁻¹ * truncExpPDFReal lam₁ W₀ (z / γ₀₁))) :=
    by fun_prop
  have hm₁ : Measurable (fun z : ℝ ↦ ENNReal.ofReal (γ₁₂⁻¹ * truncExpPDFReal lam₀ W₁ (z / γ₁₂))) :=
    by fun_prop
  have hsm : ∀ (c : ℝ≥0∞) (μ : Measure (ℝ × ℝ)),
      (c • μ).map (randomAgeRV γ₀₁ γ₁₂) = c • μ.map (randomAgeRV γ₀₁ γ₁₂) := fun c μ ↦ by
    ext s hs; simp [Measure.map_apply hmZ hs]
  rw [cond_matchEvent_eq_convexComb hlam₀ hlam₁ hW₀ hW₁, Measure.map_add _ _ hmZ, hsm, hsm,
    map_randomAgeRV_cond_firstArr0 hlam₀ hlam₁ hW₀ γ₀₁ γ₁₂,
    map_randomAgeRV_cond_firstArr1 hlam₀ hlam₁ hW₁ γ₀₁ γ₁₂,
    map_mul_left_truncExpMeasure hlam₁ hW₀ hγ₀₁, map_mul_left_truncExpMeasure hlam₀ hW₁ hγ₁₂,
    ← withDensity_smul _ hm₀, ← withDensity_smul _ hm₁, ← withDensity_add_left (hm₀.const_smul _)]
  congr 1; funext z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, randomAgeMixturePDF]
  have hnn₀ := mul_nonneg (inv_nonneg.mpr hγ₀₁.le)
    (truncExpPDFReal_nonneg hlam₁ (W := W₀) (z / γ₀₁))
  have hnn₁ := mul_nonneg (inv_nonneg.mpr hγ₁₂.le)
    (truncExpPDFReal_nonneg hlam₀ (W := W₁) (z / γ₁₂))
  rw [← ENNReal.ofReal_mul hp₀, ← ENNReal.ofReal_mul hp₁,
    ← ENNReal.ofReal_add (mul_nonneg hp₀ hnn₀) (mul_nonneg hp₁ hnn₁)]
  congr 1; ring

/-- Normalization: `randomAgeMixturePDF` integrates to `1` over `ℝ`. -/
theorem integral_randomAgeMixturePDF_eq_one {lam₀ lam₁ W₀ W₁ γ₀₁ γ₁₂ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁)
    (hγ₀₁ : 0 < γ₀₁) (hγ₁₂ : 0 < γ₁₂) :
    ∫ z, randomAgeMixturePDF lam₀ lam₁ W₀ W₁ γ₀₁ γ₁₂ z = 1 := by
  have := isProbabilityMeasure_cond_matchEvent hlam₀ hlam₁ hW₀ hW₁
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (randomAgeMixturePDF_nonneg hlam₀ hlam₁ hW₀ hW₁ hγ₀₁ hγ₁₂))
      (measurable_randomAgeMixturePDF lam₀ lam₁ W₀ W₁ γ₀₁ γ₁₂).aestronglyMeasurable]
  have h1 : (volume.withDensity
      (fun z ↦ ENNReal.ofReal (randomAgeMixturePDF lam₀ lam₁ W₀ W₁ γ₀₁ γ₁₂ z))) Set.univ = 1 := by
    rw [← map_randomAgeRV_cond_matchEvent hlam₀ hlam₁ hW₀ hW₁ hγ₀₁ hγ₁₂,
      Measure.map_apply (measurable_randomAgeRV γ₀₁ γ₁₂) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [h1, ENNReal.toReal_one]

/-- Conditional expectation of `randomAgeRV` equals the density-weighted integral against
`randomAgeMixturePDF`. -/
theorem integral_randomAgeRV_cond_matchEvent_eq_integral_pdf {lam₀ lam₁ W₀ W₁ γ₀₁ γ₁₂ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁)
    (hγ₀₁ : 0 < γ₀₁) (hγ₁₂ : 0 < γ₁₂) :
    ∫ x, randomAgeRV γ₀₁ γ₁₂ x ∂(((expMeasure lam₀).prod (expMeasure lam₁))[|matchEvent W₀ W₁]) =
      ∫ z, z * randomAgeMixturePDF lam₀ lam₁ W₀ W₁ γ₀₁ γ₁₂ z := by
  have hmap : ∫ x, randomAgeRV γ₀₁ γ₁₂ x
        ∂(((expMeasure lam₀).prod (expMeasure lam₁))[|matchEvent W₀ W₁]) =
      ∫ z : ℝ, z ∂((((expMeasure lam₀).prod (expMeasure lam₁))[|matchEvent W₀ W₁]).map
        (randomAgeRV γ₀₁ γ₁₂)) :=
    (integral_map (measurable_randomAgeRV γ₀₁ γ₁₂).aemeasurable
      measurable_id.aestronglyMeasurable).symm
  rw [hmap, map_randomAgeRV_cond_matchEvent hlam₀ hlam₁ hW₀ hW₁ hγ₀₁ hγ₁₂,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_randomAgeMixturePDF lam₀ lam₁ W₀ W₁ γ₀₁ γ₁₂).aemeasurable
      (ae_of_all _ (randomAgeMixturePDF_nonneg hlam₀ hlam₁ hW₀ hW₁ hγ₀₁ hγ₁₂))]
  simp only [smul_eq_mul, mul_comm]

private lemma branch_integrable_and_integral {μ : Measure (ℝ × ℝ)} {r W γ γ₀₁ γ₁₂ : ℝ}
    (hr : 0 < r) (hW : 0 < W)
    (hmap : μ.map (randomAgeRV γ₀₁ γ₁₂) = (truncExpMeasure r W).map (γ * ·)) :
    Integrable (randomAgeRV γ₀₁ γ₁₂) μ ∧
      ∫ x, randomAgeRV γ₀₁ γ₁₂ x ∂μ = γ * (∫ u, u ∂(truncExpMeasure r W)) := by
  have hmZ := measurable_randomAgeRV γ₀₁ γ₁₂
  have h1 : Integrable (fun z : ℝ ↦ z) ((truncExpMeasure r W).map (γ * ·)) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_const_mul γ).aemeasurable).mpr ((integrable_id_truncExpMeasure hr hW).const_mul γ)
  refine ⟨(integrable_map_measure measurable_id.aestronglyMeasurable hmZ.aemeasurable).mp
      (hmap ▸ h1), ?_⟩
  have hL : ∫ x, randomAgeRV γ₀₁ γ₁₂ x ∂μ = ∫ z : ℝ, z ∂(μ.map (randomAgeRV γ₀₁ γ₁₂)) :=
    (integral_map hmZ.aemeasurable measurable_id.aestronglyMeasurable).symm
  have hR : ∫ z : ℝ, z ∂((truncExpMeasure r W).map (γ * ·)) =
      ∫ u, γ * u ∂(truncExpMeasure r W) :=
    integral_map (measurable_const_mul γ).aemeasurable measurable_id.aestronglyMeasurable
  rw [hL, hmap, hR, integral_const_mul]

/-- Conditional expectation of `randomAgeRV` equals the `condBranchProb`-weighted combination of
the two scaled truncated-exponential expectations. -/
theorem integral_randomAgeRV_cond_matchEvent_eq_mixture_branches {lam₀ lam₁ W₀ W₁ γ₀₁ γ₁₂ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) :
    ∫ x, randomAgeRV γ₀₁ γ₁₂ x ∂(((expMeasure lam₀).prod (expMeasure lam₁))[|matchEvent W₀ W₁]) =
      condBranchProb0 lam₀ lam₁ W₀ W₁ * γ₀₁ * (∫ u, u ∂(truncExpMeasure lam₁ W₀)) +
        condBranchProb1 lam₀ lam₁ W₀ W₁ * γ₁₂ * (∫ u, u ∂(truncExpMeasure lam₀ W₁)) := by
  obtain ⟨hi₀, hI₀⟩ := branch_integrable_and_integral hlam₁ hW₀
    (map_randomAgeRV_cond_firstArr0 hlam₀ hlam₁ hW₀ γ₀₁ γ₁₂)
  obtain ⟨hi₁, hI₁⟩ := branch_integrable_and_integral hlam₀ hW₁
    (map_randomAgeRV_cond_firstArr1 hlam₀ hlam₁ hW₁ γ₀₁ γ₁₂)
  rw [cond_matchEvent_eq_convexComb hlam₀ hlam₁ hW₀ hW₁,
    integral_add_measure (hi₀.smul_measure ENNReal.ofReal_ne_top)
      (hi₁.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (condBranchProb0_pos hlam₀ hlam₁ hW₀ hW₁).le,
    ENNReal.toReal_ofReal (condBranchProb1_pos hlam₀ hlam₁ hW₀ hW₁).le,
    hI₀, hI₁, mul_assoc, mul_assoc]

/-- Entropy-like helper function `h(α) = α + (1 - α) * Real.log (1 - α)` for the mean age. -/
def ageEntropyHelper (α : ℝ) : ℝ :=
  α + (1 - α) * Real.log (1 - α)

/-- `ageEntropyHelper` vanishes at `0`. -/
@[simp]
theorem ageEntropyHelper_zero : ageEntropyHelper 0 = 0 := by simp [ageEntropyHelper]

/-- `ageEntropyHelper α` is nonnegative for all `α < 1`. -/
theorem ageEntropyHelper_nonneg {α : ℝ} (hα : α < 1) : 0 ≤ ageEntropyHelper α := by
  have h1 : 0 < 1 - α := sub_pos.mpr hα
  have hlog : -Real.log (1 - α) ≤ (1 - α)⁻¹ - 1 := by
    simpa [Real.log_inv] using Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  have hmul := mul_le_mul_of_nonneg_left hlog h1.le
  rw [mul_sub, mul_inv_cancel₀ h1.ne', mul_one] at hmul; dsimp only [ageEntropyHelper]; linarith

/-- `ageEntropyHelper α` is strictly positive for `0 < α < 1`. -/
theorem ageEntropyHelper_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < ageEntropyHelper α := by
  have h1 : 0 < 1 - α := sub_pos.mpr hα1
  have hne : (1 - α)⁻¹ ≠ 1 := fun h ↦ by
    have : 1 - α = 1 := by simpa using congrArg Inv.inv h
    linarith
  have hlog : -Real.log (1 - α) < (1 - α)⁻¹ - 1 := by
    simpa [Real.log_inv] using Real.log_lt_sub_one_of_pos (inv_pos.mpr h1) hne
  have hmul := mul_lt_mul_of_pos_left hlog h1
  rw [mul_sub, mul_inv_cancel₀ h1.ne', mul_one] at hmul; dsimp only [ageEntropyHelper]; linarith

/-- Exact expected total dephasing age conditional on a match on the two-clock space. -/
theorem expectedTotalAge_eq_entropy_form {lam₀ lam₁ W₀ W₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (A₀ γ₀₁ γ₁₂ : ℝ) :
    let α₀ := unitMatchProbConditional lam₁ W₀
    let α₁ := unitMatchProbConditional lam₀ W₁
    A₀ + ∫ x, randomAgeRV γ₀₁ γ₁₂ x
        ∂(((expMeasure lam₀).prod (expMeasure lam₁))[|matchEvent W₀ W₁]) =
      A₀ + (γ₀₁ * lam₀ ^ 2 * ageEntropyHelper α₀ + γ₁₂ * lam₁ ^ 2 * ageEntropyHelper α₁) /
        (lam₁ * lam₀ ^ 2 * α₀ + lam₀ * lam₁ ^ 2 * α₁) := by
  intro α₀ α₁
  rw [integral_randomAgeRV_cond_matchEvent_eq_mixture_branches hlam₀ hlam₁ hW₀ hW₁]
  dsimp only [condBranchProb0, condBranchProb1]
  have hm₀ : α₀ * (∫ u, u ∂(truncExpMeasure lam₁ W₀)) = ageEntropyHelper α₀ / lam₁ := by
    simpa only [α₀, unitMatchProbConditional_def, neg_mul, ageEntropyHelper] using
      one_sub_exp_mul_integral_id_truncExpMeasure hlam₁ hW₀
  have hm₁ : α₁ * (∫ u, u ∂(truncExpMeasure lam₀ W₁)) = ageEntropyHelper α₁ / lam₀ := by
    simpa only [α₁, unitMatchProbConditional_def, neg_mul, ageEntropyHelper] using
      one_sub_exp_mul_integral_id_truncExpMeasure hlam₀ hW₁
  have := unitMatchProbConditional_pos hlam₁ hW₀; have := unitMatchProbConditional_pos hlam₀ hW₁
  have hden₁ : lam₀ * α₀ + lam₁ * α₁ ≠ 0 := by positivity
  have hden₂ : lam₁ * lam₀ ^ 2 * α₀ + lam₀ * lam₁ ^ 2 * α₁ ≠ 0 := by positivity
  have h1 : lam₀ * α₀ / (lam₀ * α₀ + lam₁ * α₁) * γ₀₁ * (∫ u, u ∂(truncExpMeasure lam₁ W₀)) +
        lam₁ * α₁ / (lam₀ * α₀ + lam₁ * α₁) * γ₁₂ * (∫ u, u ∂(truncExpMeasure lam₀ W₁)) =
      (lam₀ * γ₀₁ * (α₀ * (∫ u, u ∂(truncExpMeasure lam₁ W₀))) +
        lam₁ * γ₁₂ * (α₁ * (∫ u, u ∂(truncExpMeasure lam₀ W₁)))) /
        (lam₀ * α₀ + lam₁ * α₁) := by ring
  rw [h1, hm₀, hm₁]; congr 1
  have := hlam₀.ne'; have := hlam₁.ne'; field_simp [hden₁, hden₂]

/-- Exact expected total dephasing age in integral form against `randomAgeMixturePDF`. -/
theorem expectedTotalAge_pdf_eq_entropy_form {lam₀ lam₁ W₀ W₁ γ₀₁ γ₁₂ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁)
    (hγ₀₁ : 0 < γ₀₁) (hγ₁₂ : 0 < γ₁₂) (A₀ : ℝ) :
    let α₀ := unitMatchProbConditional lam₁ W₀
    let α₁ := unitMatchProbConditional lam₀ W₁
    A₀ + ∫ z, z * randomAgeMixturePDF lam₀ lam₁ W₀ W₁ γ₀₁ γ₁₂ z =
      A₀ + (γ₀₁ * lam₀ ^ 2 * ageEntropyHelper α₀ + γ₁₂ * lam₁ ^ 2 * ageEntropyHelper α₁) /
        (lam₁ * lam₀ ^ 2 * α₀ + lam₀ * lam₁ ^ 2 * α₁) := by
  rw [← integral_randomAgeRV_cond_matchEvent_eq_integral_pdf hlam₀ hlam₁ hW₀ hW₁ hγ₀₁ hγ₁₂]
  exact expectedTotalAge_eq_entropy_form hlam₀ hlam₁ hW₀ hW₁ A₀ γ₀₁ γ₁₂

end MixtureDensityAndExpectedAge

/-! ### Maximum E2E fidelity and repaired age threshold equivalence -/

section FidelityThresholdAndBounds

/-- End-to-end Bell fidelity as a function of total weighted dephasing age `A` under Markovian
memory dephasing: `e2eFidelityFormula v₀₂ (w01B * w12B * Real.exp (-A))`. -/
def markovianE2EFidelity (v₀₂ w01B w12B A : ℝ) : ℝ :=
  e2eFidelityFormula v₀₂ (w01B * w12B * Real.exp (-A))

/-- Expanded formula for `markovianE2EFidelity`. -/
theorem markovianE2EFidelity_eq (v₀₂ w01B w12B A : ℝ) :
    markovianE2EFidelity v₀₂ w01B w12B A =
      (1 + v₀₂ * (1 + 2 * w01B * w12B * Real.exp (-A))) / 4 := by
  change (1 + v₀₂ * (1 + 2 * (w01B * w12B * Real.exp (-A)))) / 4 = _; ring

/-- Trace fidelity of `e2eState` under Markovian dephasing equals `markovianE2EFidelity`. -/
theorem re_trace_e2eState_eq_markovianE2EFidelity
    (v₀ v₁ v₂ : ℝ → ℝ) (γ₀ γ₁ γ₂ v01B v12B w01B w12B β₁ a₀R a₁L a₁R a₂L : ℝ) :
    ((bellStatePsiPlus *
      e2eState v₀ v₁ v₂ (markovianDecay γ₀) (markovianDecay γ₁) (markovianDecay γ₂)
        v01B v12B w01B w12B β₁ a₀R a₁L a₁R a₂L).trace).re =
      markovianE2EFidelity (v02 v₀ v₁ v₂ v01B v12B β₁ a₀R a₁L a₁R a₂L) w01B w12B
        (totalDephasingAge γ₀ γ₁ γ₂ a₀R a₁L a₁R a₂L) := by
  rw [re_trace_e2eState, w02_markovian_eq_exp_neg_totalDephasingAge, markovianE2EFidelity]

/-- `markovianE2EFidelity` is strictly antitone in `A` for positive `v₀₂, w01B, w12B`. -/
theorem markovianE2EFidelity_strictAnti {v₀₂ w01B w12B : ℝ}
    (hv : 0 < v₀₂) (hw01 : 0 < w01B) (hw12 : 0 < w12B) :
    StrictAnti (markovianE2EFidelity v₀₂ w01B w12B) := by
  intro A₁ A₂ hA; rw [markovianE2EFidelity_eq, markovianE2EFidelity_eq]
  have hexp := Real.exp_lt_exp.mpr (neg_lt_neg hA)
  have hc : 0 < 2 * v₀₂ * w01B * w12B := by positivity
  nlinarith

/-- Maximum achievable E2E fidelity without purification, attained at `A = A₀`. -/
def maxE2EFidelity (v₀₂ w01B w12B A₀ : ℝ) : ℝ :=
  markovianE2EFidelity v₀₂ w01B w12B A₀

/-- Closed-form expression for `maxE2EFidelity`. -/
theorem maxE2EFidelity_eq (v₀₂ w01B w12B A₀ : ℝ) :
    maxE2EFidelity v₀₂ w01B w12B A₀ =
      (1 + v₀₂ * (1 + 2 * w01B * w12B * Real.exp (-A₀))) / 4 :=
  markovianE2EFidelity_eq v₀₂ w01B w12B A₀

/-- For any total age `A ≥ A₀`, `markovianE2EFidelity ... A ≤ maxE2EFidelity ... A₀`. -/
theorem markovianE2EFidelity_le_maxE2EFidelity {v₀₂ w01B w12B A₀ A : ℝ}
    (hv : 0 ≤ v₀₂) (hw01 : 0 ≤ w01B) (hw12 : 0 ≤ w12B) (hA : A₀ ≤ A) :
    markovianE2EFidelity v₀₂ w01B w12B A ≤ maxE2EFidelity v₀₂ w01B w12B A₀ := by
  rw [maxE2EFidelity_eq, markovianE2EFidelity_eq]
  have hexp := Real.exp_le_exp.mpr (neg_le_neg hA)
  have hc : 0 ≤ 2 * v₀₂ * w01B * w12B := by positivity
  nlinarith

/-- Maximum total weighted dephasing age threshold `A_thr` corresponding to target fidelity `F_req`,
with end-to-end depolarizing parameter `v₀₂`. -/
def ageThreshold (v₀₂ w01B w12B F_req : ℝ) : ℝ :=
  Real.log ((2 * v₀₂ * w01B * w12B) / (4 * F_req - 1 - v₀₂))

/-- Exact evaluation: `markovianE2EFidelity v₀₂ w01B w12B (ageThreshold ...) = F_req`. -/
theorem markovianE2EFidelity_ageThreshold {v₀₂ w01B w12B F_req : ℝ}
    (hv : 0 < v₀₂) (hw01 : 0 < w01B) (hw12 : 0 < w12B) (hF : (1 + v₀₂) / 4 < F_req) :
    markovianE2EFidelity v₀₂ w01B w12B (ageThreshold v₀₂ w01B w12B F_req) = F_req := by
  have hD : 0 < 4 * F_req - 1 - v₀₂ := by linarith
  have hN : 0 < 2 * v₀₂ * w01B * w12B := by positivity
  rw [markovianE2EFidelity_eq, ageThreshold, Real.exp_neg, Real.exp_log (div_pos hN hD), inv_div]
  have hN0 : 2 * v₀₂ * w01B * w12B ≠ 0 := hN.ne'; field_simp [hN0]; ring

/-- Sharp equivalence: `markovianE2EFidelity ... A ≥ F_req ↔ A ≤ ageThreshold ...`. -/
theorem markovianE2EFidelity_ge_iff_le_ageThreshold {v₀₂ w01B w12B F_req A : ℝ}
    (hv : 0 < v₀₂) (hw01 : 0 < w01B) (hw12 : 0 < w12B) (hF : (1 + v₀₂) / 4 < F_req) :
    markovianE2EFidelity v₀₂ w01B w12B A ≥ F_req ↔ A ≤ ageThreshold v₀₂ w01B w12B F_req := by
  have hEq := markovianE2EFidelity_ageThreshold hv hw01 hw12 hF
  simpa only [ge_iff_le, hEq] using (markovianE2EFidelity_strictAnti hv hw01 hw12).le_iff_ge
    (a := ageThreshold v₀₂ w01B w12B F_req) (b := A)

/-- Strict feasibility equivalence: `F_req < maxE2EFidelity ... A₀ ↔ A₀ < ageThreshold ...`. -/
theorem lt_maxE2EFidelity_iff_lt_ageThreshold {v₀₂ w01B w12B F_req A₀ : ℝ}
    (hv : 0 < v₀₂) (hw01 : 0 < w01B) (hw12 : 0 < w12B) (hF : (1 + v₀₂) / 4 < F_req) :
    F_req < maxE2EFidelity v₀₂ w01B w12B A₀ ↔ A₀ < ageThreshold v₀₂ w01B w12B F_req := by
  have hEq := markovianE2EFidelity_ageThreshold hv hw01 hw12 hF
  simpa only [maxE2EFidelity, hEq] using (markovianE2EFidelity_strictAnti hv hw01 hw12).lt_iff_gt
    (a := ageThreshold v₀₂ w01B w12B F_req) (b := A₀)

/-- Decoupled MHT bounds guarantee E2E fidelity at least `F_req` for every matched pair. -/
theorem markovianE2EFidelity_ge_of_mht_bounds {v₀₂ w01B w12B F_req A₀ γ₀₁ γ₁₂ W₀ W₁ : ℝ}
    {x : ℝ × ℝ} (hv : 0 < v₀₂) (hw01 : 0 < w01B) (hw12 : 0 < w12B)
    (hF : (1 + v₀₂) / 4 < F_req) (hγ₀₁ : 0 < γ₀₁) (hγ₁₂ : 0 < γ₁₂)
    (hW₀ : W₀ ≤ (ageThreshold v₀₂ w01B w12B F_req - A₀) / γ₀₁)
    (hW₁ : W₁ ≤ (ageThreshold v₀₂ w01B w12B F_req - A₀) / γ₁₂)
    (hx : x ∈ matchEvent W₀ W₁) :
    F_req ≤ markovianE2EFidelity v₀₂ w01B w12B (A₀ + randomAgeRV γ₀₁ γ₁₂ x) :=
  (markovianE2EFidelity_ge_iff_le_ageThreshold hv hw01 hw12 hF).mpr
    ((randomAgeRV_le_totalAgeMax_of_mem_matchEvent hγ₀₁.le hγ₁₂.le hx).trans
      ((totalAgeMax_le_iff hγ₀₁ hγ₁₂).mpr ⟨hW₀, hW₁⟩))

end FidelityThresholdAndBounds

/-! ### Non-vacuity witness -/

section Witnesses

/-- Concrete physical non-vacuity witness using the asymmetric three-node reference parameters
(`γ₀ = 5`, `γ₁ = γ₂ = 10`, `lam₀ = 763 / 10`, `lam₁ = 2445 / 10`, `w01B = exp (-32 / 500)`,
`w12B = exp (-18 / 500)`, `v₀₂ = 97 / 100 * (98 / 100)`, `F_req = 22 / 25`). -/
theorem exists_totalAgeAndFidelity_witness :
    let A₀ : ℝ := totalAgeBase 5 10 10 (17 / 100000) (1 / 10000) (34 / 100000)
      (17 / 100000) (1 / 10000)
    let w01B : ℝ := Real.exp (-32 / 500); let w12B : ℝ := Real.exp (-18 / 500)
    let v₀₂ : ℝ := (97 / 100) * (98 / 100); let F_req : ℝ := 22 / 25
    let A_thr : ℝ := ageThreshold v₀₂ w01B w12B F_req
    let W₀ : ℝ := (A_thr - A₀) / 15; let W₁ : ℝ := (A_thr - A₀) / 20
    (1 + v₀₂) / 4 < F_req ∧ F_req < maxE2EFidelity v₀₂ w01B w12B A₀ ∧
      A₀ < A_thr ∧ 0 < W₀ ∧ 0 < W₁ ∧ totalAgeMax A₀ 15 20 W₀ W₁ = A_thr ∧
      condBranchProb0 (763 / 10) (2445 / 10) W₀ W₁ +
        condBranchProb1 (763 / 10) (2445 / 10) W₀ W₁ = 1 ∧
      ∫ z, randomAgeMixturePDF (763 / 10) (2445 / 10) W₀ W₁ 15 20 z = 1 ∧
      A₀ < A₀ + ∫ x, randomAgeRV 15 20 x
        ∂(((expMeasure (763 / 10)).prod (expMeasure (2445 / 10)))[|matchEvent W₀ W₁]) ∧
      ∀ x ∈ matchEvent W₀ W₁,
        F_req ≤ markovianE2EFidelity v₀₂ w01B w12B (A₀ + randomAgeRV 15 20 x) ∧
          markovianE2EFidelity v₀₂ w01B w12B (A₀ + randomAgeRV 15 20 x) ≤
            maxE2EFidelity v₀₂ w01B w12B A₀ := by
  intro A₀ w01B w12B v₀₂ F_req A_thr W₀ W₁
  have hA₀ : A₀ = 23 / 2000 := by dsimp only [A₀, totalAgeBase]; norm_num
  have hv : 0 < v₀₂ := by dsimp only [v₀₂]; norm_num
  have hw01 : 0 < w01B := Real.exp_pos _; have hw12 : 0 < w12B := Real.exp_pos _
  have hlam₀ : (0 : ℝ) < 763 / 10 := by norm_num
  have hlam₁ : (0 : ℝ) < 2445 / 10 := by norm_num
  have hF_lo : (1 + v₀₂) / 4 < F_req := by dsimp only [v₀₂, F_req]; norm_num
  have hF_hi : F_req < maxE2EFidelity v₀₂ w01B w12B A₀ := by
    rw [maxE2EFidelity_eq, hA₀]
    have hprod : 2 * w01B * w12B * Real.exp (-(23 / 2000 : ℝ)) = 2 * Real.exp (-223 / 2000) := by
      dsimp only [w01B, w12B]; rw [mul_assoc 2, mul_assoc 2, ← Real.exp_add, ← Real.exp_add]
      congr 2; norm_num
    rw [hprod]; dsimp only [v₀₂, F_req]; nlinarith [Real.add_one_le_exp (-223 / 2000 : ℝ)]
  have hA_lt : A₀ < A_thr := (lt_maxE2EFidelity_iff_lt_ageThreshold hv hw01 hw12 hF_lo).mp hF_hi
  have hW₀ : 0 < W₀ := div_pos (sub_pos.mpr hA_lt) (by norm_num)
  have hW₁ : 0 < W₁ := div_pos (sub_pos.mpr hA_lt) (by norm_num)
  have hmax : totalAgeMax A₀ 15 20 W₀ W₁ = A_thr := by
    dsimp only [totalAgeMax, W₀, W₁]
    rw [mul_div_cancel₀ _ (by norm_num), mul_div_cancel₀ _ (by norm_num), max_self]; ring
  have hE_gt : A₀ < A₀ + ∫ x, randomAgeRV 15 20 x
      ∂(((expMeasure (763 / 10)).prod (expMeasure (2445 / 10)))[|matchEvent W₀ W₁]) := by
    rw [expectedTotalAge_eq_entropy_form hlam₀ hlam₁ hW₀ hW₁ A₀ 15 20]
    have hα₀ := unitMatchProbConditional_pos hlam₁ hW₀
    have hα₁ := unitMatchProbConditional_pos hlam₀ hW₁
    have hh₀ := ageEntropyHelper_pos hα₀ (unitMatchProbConditional_lt_one _ W₀)
    have hh₁ := ageEntropyHelper_pos hα₁ (unitMatchProbConditional_lt_one _ W₁)
    linarith [show (0 : ℝ) <
      (15 * (763 / 10 : ℝ) ^ 2 * ageEntropyHelper (unitMatchProbConditional (2445 / 10) W₀) +
        20 * (2445 / 10) ^ 2 * ageEntropyHelper (unitMatchProbConditional (763 / 10) W₁)) /
      ((2445 / 10) * (763 / 10) ^ 2 * unitMatchProbConditional (2445 / 10) W₀ +
        (763 / 10) * (2445 / 10) ^ 2 * unitMatchProbConditional (763 / 10) W₁) by positivity]
  refine ⟨hF_lo, hF_hi, hA_lt, hW₀, hW₁, hmax,
    condBranchProb0_add_condBranchProb1 hlam₀ hlam₁ hW₀ hW₁,
    integral_randomAgeMixturePDF_eq_one hlam₀ hlam₁ hW₀ hW₁ (by norm_num) (by norm_num), hE_gt,
    fun x hx ↦ ⟨markovianE2EFidelity_ge_of_mht_bounds hv hw01 hw12 hF_lo (by norm_num) (by norm_num)
        le_rfl le_rfl hx,
      markovianE2EFidelity_le_maxE2EFidelity hv.le hw01.le hw12.le
        (le_add_of_nonneg_right (randomAgeRV_nonneg_of_mem_matchEvent (by norm_num)
          (by norm_num) hx))⟩⟩

end Witnesses

end Papers.arxiv_2608_11429
