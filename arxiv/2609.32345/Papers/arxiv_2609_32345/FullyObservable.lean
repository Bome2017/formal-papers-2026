module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Uri Yechiali,
   "Equilibrium Joining Strategies for Queues in Two-Phase Random Environment",
   arXiv:2609.32345 (v1), https://arxiv.org/abs/2609.32345v1. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2609_32345.DeviationMatrix
public import Papers.arxiv_2609_32345.QueueDynamics

/-!
# Fully Observable Two-Phase Queue: Conditional Sojourn Times and Balking Thresholds

Closed-form conditional expected sojourn times, service-completion phase transition probabilities,
queue-length and phase-order monotonicity, phase-dependent equilibrium balking thresholds, and
rapid-oscillation and slow-transition perturbation limits for an `M/M/1`-type queue operating in a
two-phase continuous-time Markov environment.

## Main declarations

* **Initial expected service time**: `twoPhaseSojournDenom`, `twoPhaseSojournDenom_pos`,
  `twoPhaseInitSojourn`, `twoPhaseInitSojourn_pos`, `one_div_max_le_twoPhaseInitSojourn`,
  `twoPhaseInitSojourn_le_one_div_min`, `twoPhaseInitSojourn_eq_firstStep`,
  `eq_twoPhaseInitSojourn_of_firstStep`.
* **Service-completion phase probabilities and matrix**: `twoPhaseCompletionDiag`,
  `twoPhaseCompletionMatrix`, `twoPhaseCompletionMatrix_otherPhase`,
  `twoPhaseCompletionDiag_eq_firstStep`, `eq_twoPhaseCompletionDiag_of_firstStep`,
  `hasSum_twoPhaseCompletionDiag`, `tsum_twoPhaseCompletionDiag`,
  `twoPhaseCompletionMatrix_mulVec_one`, `twoPhaseCompletionMatrix_mem_rowStochastic`,
  `twoPhaseCompletionMatrix_pos`, `isIrreducible_twoPhaseCompletionMatrix`.
* **Conditional expected sojourn times and monotonicity**: `twoPhaseSojournVec`,
  `twoPhaseSojourn`, `twoPhaseSojourn_succ_eq`, `twoPhaseSojournVec_eq_sum_pow`,
  `twoPhaseSojournVec_eq_sum_pow_mulVec`, `twoPhaseCompletionStationary`,
  `twoStateStationary_twoPhaseCompletionMatrix`, `sum_twoPhaseCompletionStationary`,
  `twoPhaseCompletionStationary_vecMul`,
  `isUnit_one_sub_twoPhaseCompletionMatrix_add_vecMulVec`,
  `eq_twoPhaseCompletionStationary_of_vecMul`, `twoPhaseSojournVec_eq_kemenyDeviation`,
  `div_max_le_twoPhaseSojourn`, `twoPhaseSojourn_le_div_min`, `twoPhaseSojourn_lt_succ`,
  `strictMono_twoPhaseSojourn`, `tendsto_twoPhaseSojourn_atTop`.
* **Fully observable joining utility and balking thresholds**: `foUtility`,
  `strictAnti_foUtility`, `foUtility_nonneg_iff`, `foThreshold`,
  `nonempty_twoPhaseSojourn_gt`, `isLeast_foThreshold`, `foThreshold_spec`,
  `twoPhaseSojourn_le_of_lt_foThreshold`, `foUtility_nonneg_iff_lt_foThreshold`,
  `foUtility_neg_iff_foThreshold_le`, `foThresholdStrategy`,
  `foThresholdStrategy_isBestResponse`.
* **Phase-difference identities and perturbation limits**:
  `twoPhaseInitSojourn_zero_sub_one`, `twoPhaseCompletionEigenval`,
  `twoPhaseCompletionEigenval_eq`, `twoPhaseCompletionMatrix_mulVec_sub`,
  `twoPhaseSojourn_zero_sub_one`, `twoPhaseSojourn_one_le_zero`, `foThreshold_zero_le_one`,
  `one_div_avgRate_ratioEnvMarginal`, `sum_range_pow_mulVec_one_div_smul_one`,
  `tendsto_twoPhaseInitSojourn_rapid`, `tendsto_twoPhaseSojourn_rapid`,
  `tendsto_twoPhaseInitSojourn_slow`, `tendsto_twoPhaseCompletionMatrix_slow`,
  `tendsto_twoPhaseSojourn_slow`.

## Source correspondence

Corresponds to Konstantin Avrachenkov and Uri Yechiali, *"Equilibrium Joining Strategies for Queues
in Two-Phase Random Environment"*, `arXiv:2609.32345v1` (`StrategicEnvConfarxiv.tex`):
* Section 2 (`FO case: fully observable system`, lines 113–269):
  - First-step service-time system `\label{eq:sys4si}` and closed form `\label{eq:si}`:
    `twoPhaseSojournDenom`, `twoPhaseInitSojourn`, `twoPhaseInitSojourn_eq_firstStep`,
    `eq_twoPhaseInitSojourn_of_firstStep`.
  - Service-completion phase probabilities `\label{eq:qii}`, transition series, and matrix $Q$:
    `twoPhaseCompletionDiag`, `twoPhaseCompletionMatrix`, `twoPhaseCompletionMatrix_otherPhase`,
    `twoPhaseCompletionDiag_eq_firstStep`, `eq_twoPhaseCompletionDiag_of_firstStep`,
    `hasSum_twoPhaseCompletionDiag`, `tsum_twoPhaseCompletionDiag`,
    `twoPhaseCompletionMatrix_mem_rowStochastic`, `isIrreducible_twoPhaseCompletionMatrix`.
  - Recurrence `\label{eq:Qrecur}`, closed forms `\label{prop:Qclosed}`, and monotonicity
    `\label{lem:monotone1}`: `twoPhaseSojournVec`, `twoPhaseSojourn`,
    `twoPhaseSojourn_succ_eq`, `twoPhaseSojournVec_eq_sum_pow`, `twoPhaseCompletionStationary`,
    `twoPhaseSojournVec_eq_kemenyDeviation`, `twoPhaseSojourn_lt_succ`,
    `strictMono_twoPhaseSojourn`.
  - Joining condition `\label{eq:ind_strategy}` and balking thresholds $\bar{n}_i$: `foUtility`,
    `foThreshold`, `isLeast_foThreshold`, `foUtility_nonneg_iff_lt_foThreshold`,
    `foUtility_neg_iff_foThreshold_le`, `foThresholdStrategy`,
    `foThresholdStrategy_isBestResponse`.
* Section 3 (`\label{prop:QO-monotonicity}` proof, lines 334–364),
  `\label{eq:sojourn-phase-order}`: `twoPhaseInitSojourn_zero_sub_one`,
  `twoPhaseCompletionEigenval`, `twoPhaseCompletionMatrix_mulVec_sub`,
  `twoPhaseSojourn_zero_sub_one`, `twoPhaseSojourn_one_le_zero`.
* Section 3.1 (`\label{eq:snrapid}`, lines 468–478) and Section 3.2 (`\label{eq:snslow}`,
  lines 511–521): `tendsto_twoPhaseInitSojourn_rapid`, `tendsto_twoPhaseSojourn_rapid`,
  `tendsto_twoPhaseInitSojourn_slow`, `tendsto_twoPhaseCompletionMatrix_slow`,
  `tendsto_twoPhaseSojourn_slow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_32345

open Filter Finset ProbabilityTheory
open Matrix (rowStochastic)
open scoped Matrix Topology

private lemma fin_two_eq (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-! ### 1. Initial expected service time `s_i(0)` -/

section InitSojourn

/-- Common denominator `μ₀ μ₁ + μ₀ η₁ + μ₁ η₀` of the two-phase service-time formulas. -/
def twoPhaseSojournDenom (mu eta : Fin 2 → ℝ) : ℝ := mu 0 * mu 1 + mu 0 * eta 1 + mu 1 * eta 0
/-- Definitional unfolding of `twoPhaseSojournDenom`. -/
theorem twoPhaseSojournDenom_def (mu eta : Fin 2 → ℝ) :
    twoPhaseSojournDenom mu eta = mu 0 * mu 1 + mu 0 * eta 1 + mu 1 * eta 0 := rfl
private lemma twoPhaseSojournDenom_eq_mul_sub (mu eta : Fin 2 → ℝ) :
    twoPhaseSojournDenom mu eta = (mu 0 + eta 0) * (mu 1 + eta 1) - eta 0 * eta 1 := by
  rw [twoPhaseSojournDenom_def]; ring
/-- Strict positivity of `twoPhaseSojournDenom mu eta` for `0 < mu i` and `0 ≤ eta i`. -/
theorem twoPhaseSojournDenom_pos {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) : 0 < twoPhaseSojournDenom mu eta := by
  rw [twoPhaseSojournDenom_def]
  linarith [mul_pos (hmu 0) (hmu 1), mul_nonneg (hmu 0).le (heta 1), mul_nonneg (hmu 1).le (heta 0)]

/-- Expected service time `(μ_{otherPhase i} + η₀ + η₁) / twoPhaseSojournDenom μ η` of a customer
entering service when the two-phase environment is in phase `i`. -/
noncomputable def twoPhaseInitSojourn (mu eta : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (mu (otherPhase i) + eta 0 + eta 1) / twoPhaseSojournDenom mu eta
/-- Definitional unfolding of `twoPhaseInitSojourn`. -/
theorem twoPhaseInitSojourn_def (mu eta : Fin 2 → ℝ) :
    twoPhaseInitSojourn mu eta =
      fun i ↦ (mu (otherPhase i) + eta 0 + eta 1) / twoPhaseSojournDenom mu eta := rfl
@[simp, grind =] theorem twoPhaseInitSojourn_apply (mu eta : Fin 2 → ℝ) (i : Fin 2) :
    twoPhaseInitSojourn mu eta i =
      (mu (otherPhase i) + eta 0 + eta 1) / twoPhaseSojournDenom mu eta := rfl
/-- Strict positivity of `twoPhaseInitSojourn mu eta i` for `0 < mu j` and `0 ≤ eta j`. -/
theorem twoPhaseInitSojourn_pos {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (i : Fin 2) : 0 < twoPhaseInitSojourn mu eta i :=
  div_pos (by linarith [hmu (otherPhase i), heta 0, heta 1]) (twoPhaseSojournDenom_pos hmu heta)
/-- Uniform lower bound `1 / max (mu 0) (mu 1) ≤ twoPhaseInitSojourn mu eta i` independent of
`eta`. -/
theorem one_div_max_le_twoPhaseInitSojourn {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (i : Fin 2) :
    1 / max (mu 0) (mu 1) ≤ twoPhaseInitSojourn mu eta i := by
  have hM0 : mu 0 ≤ max (mu 0) (mu 1) := le_max_left _ _
  have hM1 : mu 1 ≤ max (mu 0) (mu 1) := le_max_right _ _
  rw [twoPhaseInitSojourn_apply,
    div_le_div_iff₀ ((hmu 0).trans_le hM0) (twoPhaseSojournDenom_pos hmu heta), one_mul,
    twoPhaseSojournDenom_def]
  rcases fin_two_eq i with rfl | rfl <;> simp only [otherPhase_zero, otherPhase_one] <;>
    nlinarith [hmu 0, hmu 1, heta 0, heta 1]
/-- Uniform upper bound `twoPhaseInitSojourn mu eta i ≤ 1 / min (mu 0) (mu 1)` independent of
`eta`. -/
theorem twoPhaseInitSojourn_le_one_div_min {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (i : Fin 2) :
    twoPhaseInitSojourn mu eta i ≤ 1 / min (mu 0) (mu 1) := by
  have hm0 : min (mu 0) (mu 1) ≤ mu 0 := min_le_left _ _
  have hm1 : min (mu 0) (mu 1) ≤ mu 1 := min_le_right _ _
  rw [twoPhaseInitSojourn_apply,
    div_le_div_iff₀ (twoPhaseSojournDenom_pos hmu heta) (lt_min (hmu 0) (hmu 1)), one_mul,
    twoPhaseSojournDenom_def]
  rcases fin_two_eq i with rfl | rfl <;> simp only [otherPhase_zero, otherPhase_one] <;>
    nlinarith [hmu 0, hmu 1, heta 0, heta 1]
/-- First-step memoryless equation satisfied by `twoPhaseInitSojourn mu eta`. -/
theorem twoPhaseInitSojourn_eq_firstStep {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (i : Fin 2) :
    twoPhaseInitSojourn mu eta i =
      1 / (mu i + eta i) +
        (eta i / (mu i + eta i)) * twoPhaseInitSojourn mu eta (otherPhase i) := by
  have hsum : mu i + eta i ≠ 0 := (by linarith [hmu i, heta i] : 0 < mu i + eta i).ne'
  have hden : twoPhaseSojournDenom mu eta ≠ 0 := (twoPhaseSojournDenom_pos hmu heta).ne'
  rcases fin_two_eq i with rfl | rfl <;>
    simp only [twoPhaseInitSojourn_apply, otherPhase_zero, otherPhase_one] <;>
    field_simp [hsum, hden] <;> rw [twoPhaseSojournDenom_def] <;> ring
/-- Uniqueness of the solution to the first-step memoryless service-time linear system. -/
theorem eq_twoPhaseInitSojourn_of_firstStep {mu eta s0 : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i)
    (hs0 : ∀ i, s0 i = 1 / (mu i + eta i) + (eta i / (mu i + eta i)) * s0 (otherPhase i)) :
    s0 = twoPhaseInitSojourn mu eta := by
  let d : Fin 2 → ℝ := fun i ↦ s0 i - twoPhaseInitSojourn mu eta i
  have hlin (i : Fin 2) : (mu i + eta i) * d i = eta i * d (otherPhase i) := by
    have hpos : 0 < mu i + eta i := by linarith [hmu i, heta i]
    have hdiff : d i = (eta i / (mu i + eta i)) * d (otherPhase i) := by
      dsimp only [d]; rw [hs0 i, twoPhaseInitSojourn_eq_firstStep hmu heta i]; ring
    rw [hdiff]; field_simp [hpos.ne']
  have h0 := hlin 0; rw [otherPhase_zero] at h0
  have h1 := hlin 1; rw [otherPhase_one] at h1
  have hden_d0 : twoPhaseSojournDenom mu eta * d 0 = 0 := by
    rw [twoPhaseSojournDenom_eq_mul_sub]; linear_combination (mu 1 + eta 1) * h0 + eta 0 * h1
  have hd0 : d 0 = 0 :=
    (mul_eq_zero.mp hden_d0).resolve_left (twoPhaseSojournDenom_pos hmu heta).ne'
  have hd1 : d 1 = 0 := by
    rw [hd0, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by linarith [hmu 1, heta 1] : mu 1 + eta 1 ≠ 0)
  ext i; rcases fin_two_eq i with rfl | rfl <;> exact sub_eq_zero.mp ‹_›

end InitSojourn

/-! ### 2. Service-completion phase transition probabilities `q_{ij}` and matrix `Q` -/

section CompletionMatrix

/-- Diagonal service-completion phase probability
`q_{i, i} = μ_i (μ_{otherPhase i} + η_{otherPhase i}) / twoPhaseSojournDenom μ η` that a service
started in phase `i` completes in the same phase `i`. -/
noncomputable def twoPhaseCompletionDiag (mu eta : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  mu i * (mu (otherPhase i) + eta (otherPhase i)) / twoPhaseSojournDenom mu eta
/-- Definitional unfolding of `twoPhaseCompletionDiag`. -/
theorem twoPhaseCompletionDiag_def (mu eta : Fin 2 → ℝ) :
    twoPhaseCompletionDiag mu eta =
      fun i ↦ mu i * (mu (otherPhase i) + eta (otherPhase i)) / twoPhaseSojournDenom mu eta := rfl
@[simp, grind =] theorem twoPhaseCompletionDiag_apply (mu eta : Fin 2 → ℝ) (i : Fin 2) :
    twoPhaseCompletionDiag mu eta i =
      mu i * (mu (otherPhase i) + eta (otherPhase i)) / twoPhaseSojournDenom mu eta := rfl
/-- Strict positivity of `twoPhaseCompletionDiag mu eta i` for `0 < mu j` and `0 ≤ eta j`. -/
theorem twoPhaseCompletionDiag_pos {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (i : Fin 2) : 0 < twoPhaseCompletionDiag mu eta i :=
  div_pos (mul_pos (hmu i) (by linarith [hmu (otherPhase i), heta (otherPhase i)]))
    (twoPhaseSojournDenom_pos hmu heta)
/-- Upper bound `twoPhaseCompletionDiag mu eta i ≤ 1` for `0 < mu j` and `0 ≤ eta j`. -/
theorem twoPhaseCompletionDiag_le_one {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (i : Fin 2) : twoPhaseCompletionDiag mu eta i ≤ 1 := by
  rw [twoPhaseCompletionDiag_apply, div_le_one (twoPhaseSojournDenom_pos hmu heta),
    twoPhaseSojournDenom_def]
  rcases fin_two_eq i with rfl | rfl <;> simp only [otherPhase_zero, otherPhase_one] <;>
    linarith [mul_nonneg (hmu 1).le (heta 0), mul_nonneg (hmu 0).le (heta 1)]
/-- Strict upper bound `twoPhaseCompletionDiag mu eta i < 1` for `0 < mu j` and `0 < eta j`. -/
theorem twoPhaseCompletionDiag_lt_one {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) (i : Fin 2) : twoPhaseCompletionDiag mu eta i < 1 := by
  rw [twoPhaseCompletionDiag_apply,
    div_lt_one (twoPhaseSojournDenom_pos hmu fun j ↦ (heta j).le), twoPhaseSojournDenom_def]
  rcases fin_two_eq i with rfl | rfl <;> simp only [otherPhase_zero, otherPhase_one] <;>
    linarith [mul_pos (hmu 1) (heta 0), mul_pos (hmu 0) (heta 1)]

/-- `2 × 2` service-completion phase transition matrix `Q` with diagonal entries
`twoPhaseCompletionDiag mu eta i` and off-diagonal entries `1 - twoPhaseCompletionDiag mu eta i`. -/
noncomputable def twoPhaseCompletionMatrix (mu eta : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if j = i then twoPhaseCompletionDiag mu eta i else 1 - twoPhaseCompletionDiag mu eta i
/-- Definitional unfolding of `twoPhaseCompletionMatrix`. -/
theorem twoPhaseCompletionMatrix_def (mu eta : Fin 2 → ℝ) :
    twoPhaseCompletionMatrix mu eta = Matrix.of fun i j ↦
      if j = i then twoPhaseCompletionDiag mu eta i else 1 - twoPhaseCompletionDiag mu eta i := rfl
@[simp, grind =] theorem twoPhaseCompletionMatrix_apply (mu eta : Fin 2 → ℝ) (i j : Fin 2) :
    twoPhaseCompletionMatrix mu eta i j =
      if j = i then twoPhaseCompletionDiag mu eta i else 1 - twoPhaseCompletionDiag mu eta i := rfl
/-- Closed-form rational expression for `twoPhaseCompletionMatrix mu eta i (otherPhase i)`. -/
theorem twoPhaseCompletionMatrix_otherPhase {mu eta : Fin 2 → ℝ}
    (hdenom : twoPhaseSojournDenom mu eta ≠ 0) (i : Fin 2) :
    twoPhaseCompletionMatrix mu eta i (otherPhase i) =
      mu (otherPhase i) * eta i / twoPhaseSojournDenom mu eta := by
  rw [twoPhaseCompletionMatrix_apply, ite_eq_right (otherPhase_ne_self i),
    twoPhaseCompletionDiag_apply]
  rcases fin_two_eq i with rfl | rfl <;> simp only [otherPhase_zero, otherPhase_one] <;>
    field_simp [hdenom] <;> rw [twoPhaseSojournDenom_def] <;> ring
/-- First-step memoryless equation satisfied by `twoPhaseCompletionDiag mu eta`. -/
theorem twoPhaseCompletionDiag_eq_firstStep {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (i : Fin 2) :
    twoPhaseCompletionDiag mu eta i =
      mu i / (mu i + eta i) +
        (eta i / (mu i + eta i)) * (1 - twoPhaseCompletionDiag mu eta (otherPhase i)) := by
  have hsum : mu i + eta i ≠ 0 := (by linarith [hmu i, heta i] : 0 < mu i + eta i).ne'
  have hden : twoPhaseSojournDenom mu eta ≠ 0 := (twoPhaseSojournDenom_pos hmu heta).ne'
  rcases fin_two_eq i with rfl | rfl <;>
    simp only [twoPhaseCompletionDiag_apply, otherPhase_zero, otherPhase_one] <;>
    field_simp [hsum, hden] <;> rw [twoPhaseSojournDenom_def] <;> ring
/-- Uniqueness of the solution to the first-step linear system for `twoPhaseCompletionDiag`. -/
theorem eq_twoPhaseCompletionDiag_of_firstStep {mu eta q : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i)
    (hq : ∀ i, q i = mu i / (mu i + eta i) + (eta i / (mu i + eta i)) * (1 - q (otherPhase i))) :
    q = twoPhaseCompletionDiag mu eta := by
  let d : Fin 2 → ℝ := fun i ↦ q i - twoPhaseCompletionDiag mu eta i
  have hlin (i : Fin 2) : (mu i + eta i) * d i = -eta i * d (otherPhase i) := by
    have hpos : 0 < mu i + eta i := by linarith [hmu i, heta i]
    have hdiff : d i = -(eta i / (mu i + eta i)) * d (otherPhase i) := by
      dsimp only [d]; rw [hq i, twoPhaseCompletionDiag_eq_firstStep hmu heta i]; ring
    rw [hdiff]; field_simp [hpos.ne']
  have h0 := hlin 0; rw [otherPhase_zero] at h0
  have h1 := hlin 1; rw [otherPhase_one] at h1
  have hden_d0 : twoPhaseSojournDenom mu eta * d 0 = 0 := by
    rw [twoPhaseSojournDenom_eq_mul_sub]; linear_combination (mu 1 + eta 1) * h0 - eta 0 * h1
  have hd0 : d 0 = 0 :=
    (mul_eq_zero.mp hden_d0).resolve_left (twoPhaseSojournDenom_pos hmu heta).ne'
  have hd1 : d 1 = 0 := by
    rw [hd0, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by linarith [hmu 1, heta 1] : mu 1 + eta 1 ≠ 0)
  ext i; rcases fin_two_eq i with rfl | rfl <;> exact sub_eq_zero.mp ‹_›
/-- Back-and-forth phase-transition geometric series for `twoPhaseCompletionDiag mu eta i`. -/
theorem hasSum_twoPhaseCompletionDiag {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (i : Fin 2) :
    HasSum (fun k : ℕ ↦
        (eta 0 * eta 1 / ((mu 0 + eta 0) * (mu 1 + eta 1))) ^ k * (mu i / (mu i + eta i)))
      (twoPhaseCompletionDiag mu eta i) := by
  have hs0 : 0 < mu 0 + eta 0 := by linarith [hmu 0, heta 0]
  have hs1 : 0 < mu 1 + eta 1 := by linarith [hmu 1, heta 1]
  have hprod : 0 < (mu 0 + eta 0) * (mu 1 + eta 1) := mul_pos hs0 hs1
  have hden : 0 < twoPhaseSojournDenom mu eta := twoPhaseSojournDenom_pos hmu heta
  let r : ℝ := eta 0 * eta 1 / ((mu 0 + eta 0) * (mu 1 + eta 1))
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg (heta 0) (heta 1)) hprod.le
  have hr1 : r < 1 := (div_lt_one hprod).mpr (by linarith [twoPhaseSojournDenom_eq_mul_sub mu eta])
  have hval : (1 - r)⁻¹ * (mu i / (mu i + eta i)) = twoPhaseCompletionDiag mu eta i := by
    have h1r : 1 - r = twoPhaseSojournDenom mu eta / ((mu 0 + eta 0) * (mu 1 + eta 1)) := by
      dsimp only [r]; rw [one_sub_div hprod.ne', twoPhaseSojournDenom_eq_mul_sub]
    rw [h1r, inv_div, twoPhaseCompletionDiag_apply]
    rcases fin_two_eq i with rfl | rfl <;> simp only [otherPhase_zero, otherPhase_one] <;>
      field_simp [hs0.ne', hs1.ne', hden.ne']
  rw [← hval]; exact (hasSum_geometric_of_lt_one hr0 hr1).mul_right (mu i / (mu i + eta i))
/-- Infinite series evaluation `∑' k, ... = twoPhaseCompletionDiag mu eta i`. -/
theorem tsum_twoPhaseCompletionDiag {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (i : Fin 2) :
    (∑' k : ℕ, (eta 0 * eta 1 / ((mu 0 + eta 0) * (mu 1 + eta 1))) ^ k * (mu i / (mu i + eta i))) =
      twoPhaseCompletionDiag mu eta i :=
  (hasSum_twoPhaseCompletionDiag hmu heta i).tsum_eq
/-- Every row of `twoPhaseCompletionMatrix mu eta` sums to `1`. -/
theorem twoPhaseCompletionMatrix_mulVec_one (mu eta : Fin 2 → ℝ) :
    twoPhaseCompletionMatrix mu eta *ᵥ 1 = 1 := by
  ext i; rcases fin_two_eq i with rfl | rfl <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Pointwise nonnegativity of `twoPhaseCompletionMatrix mu eta` for `0 < mu k` and `0 ≤ eta k`. -/
theorem twoPhaseCompletionMatrix_nonneg {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (i j : Fin 2) : 0 ≤ twoPhaseCompletionMatrix mu eta i j := by
  rw [twoPhaseCompletionMatrix_apply]; split_ifs
  · exact (twoPhaseCompletionDiag_pos hmu heta i).le
  · exact sub_nonneg.mpr (twoPhaseCompletionDiag_le_one hmu heta i)
/-- `twoPhaseCompletionMatrix mu eta` is row-stochastic for `0 < mu i` and `0 ≤ eta i`. -/
theorem twoPhaseCompletionMatrix_mem_rowStochastic {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) : twoPhaseCompletionMatrix mu eta ∈ rowStochastic ℝ (Fin 2) :=
  ⟨twoPhaseCompletionMatrix_nonneg hmu heta, twoPhaseCompletionMatrix_mulVec_one mu eta⟩
/-- Entrywise positivity of `twoPhaseCompletionMatrix mu eta` for `0 < mu k` and `0 < eta k`. -/
theorem twoPhaseCompletionMatrix_pos {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) (i j : Fin 2) : 0 < twoPhaseCompletionMatrix mu eta i j := by
  rw [twoPhaseCompletionMatrix_apply]; split_ifs
  · exact twoPhaseCompletionDiag_pos hmu (fun k ↦ (heta k).le) i
  · exact sub_pos.mpr (twoPhaseCompletionDiag_lt_one hmu heta i)
/-- Irreducibility of `twoPhaseCompletionMatrix mu eta` for `0 < mu i` and `0 < eta i`. -/
theorem isIrreducible_twoPhaseCompletionMatrix {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) : (twoPhaseCompletionMatrix mu eta).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos
    (twoPhaseCompletionMatrix_nonneg hmu fun k ↦ (heta k).le)]
  exact fun i j ↦ ⟨1, one_pos, by rw [pow_one]; exact twoPhaseCompletionMatrix_pos hmu heta i j⟩

end CompletionMatrix

/-! ### 3. Conditional expected sojourn times, Kemeny-Snell closed forms, and monotonicity -/

section SojournTimes

/-- Vector `s(n) : Fin 2 → ℝ` of conditional expected sojourn times upon observing `n` customers
in the system, defined recursively by `s(0) = twoPhaseInitSojourn mu eta` and
`s(n + 1) = s(0) + Q *ᵥ s(n)`. -/
noncomputable def twoPhaseSojournVec (mu eta : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => twoPhaseInitSojourn mu eta
  | n + 1 =>
    twoPhaseInitSojourn mu eta + twoPhaseCompletionMatrix mu eta *ᵥ twoPhaseSojournVec mu eta n
@[simp, grind =] theorem twoPhaseSojournVec_zero (mu eta : Fin 2 → ℝ) :
    twoPhaseSojournVec mu eta 0 = twoPhaseInitSojourn mu eta := rfl
@[simp, grind =] theorem twoPhaseSojournVec_succ (mu eta : Fin 2 → ℝ) (n : ℕ) :
    twoPhaseSojournVec mu eta (n + 1) =
      twoPhaseInitSojourn mu eta +
        twoPhaseCompletionMatrix mu eta *ᵥ twoPhaseSojournVec mu eta n := rfl

/-- Conditional expected sojourn time `s_i(n)` of an arriving customer who joins upon observing
environment phase `i` and queue length `n`. -/
noncomputable def twoPhaseSojourn (mu eta : Fin 2 → ℝ) (i : Fin 2) (n : ℕ) : ℝ :=
  twoPhaseSojournVec mu eta n i
/-- Definitional unfolding of `twoPhaseSojourn`. -/
theorem twoPhaseSojourn_def (mu eta : Fin 2 → ℝ) (i : Fin 2) (n : ℕ) :
    twoPhaseSojourn mu eta i n = twoPhaseSojournVec mu eta n i := rfl
@[simp, grind =] theorem twoPhaseSojourn_zero (mu eta : Fin 2 → ℝ) (i : Fin 2) :
    twoPhaseSojourn mu eta i 0 = twoPhaseInitSojourn mu eta i := rfl
@[simp, grind =] theorem twoPhaseSojourn_succ (mu eta : Fin 2 → ℝ) (i : Fin 2) (n : ℕ) :
    twoPhaseSojourn mu eta i (n + 1) =
      twoPhaseInitSojourn mu eta i +
        (twoPhaseCompletionMatrix mu eta *ᵥ twoPhaseSojournVec mu eta n) i := rfl

/-- Scalar recurrence expressing `twoPhaseSojourn mu eta i (n + 1)` in terms of the initial service
time in phase `i` and the convex combination of level-`n` conditional sojourn times across both
completion phases. -/
theorem twoPhaseSojourn_succ_eq (mu eta : Fin 2 → ℝ) (i : Fin 2) (n : ℕ) :
    twoPhaseSojourn mu eta i (n + 1) =
      twoPhaseInitSojourn mu eta i +
        twoPhaseCompletionDiag mu eta i * twoPhaseSojourn mu eta i n +
        (1 - twoPhaseCompletionDiag mu eta i) * twoPhaseSojourn mu eta (otherPhase i) n := by
  rw [twoPhaseSojourn_succ]
  rcases fin_two_eq i with rfl | rfl <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoPhaseCompletionMatrix_apply,
      ↓reduceIte, one_ne_zero, zero_ne_one, otherPhase_zero, otherPhase_one,
      twoPhaseSojourn_def] <;> ring

/-- Finite-horizon matrix power-sum formula `s(n) = (∑_{k=0}^n Q^k) *ᵥ s(0)` for
`twoPhaseSojournVec`. -/
theorem twoPhaseSojournVec_eq_sum_pow (mu eta : Fin 2 → ℝ) (n : ℕ) :
    twoPhaseSojournVec mu eta n =
      (∑ k ∈ range (n + 1), twoPhaseCompletionMatrix mu eta ^ k) *ᵥ twoPhaseInitSojourn mu eta := by
  induction n with
  | zero => simp [Matrix.one_mulVec]
  | succ n ih =>
    have hstep : (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        twoPhaseCompletionMatrix mu eta *
          ∑ k ∈ range (n + 1), twoPhaseCompletionMatrix mu eta ^ k =
        ∑ k ∈ range (n + 2), twoPhaseCompletionMatrix mu eta ^ k := by
      rw [Finset.mul_sum, Finset.sum_range_succ' _ (n + 1), pow_zero, add_comm]
      simp_rw [← pow_succ']
    rw [twoPhaseSojournVec_succ, ih, Matrix.mulVec_mulVec, ← hstep, Matrix.add_mulVec,
      Matrix.one_mulVec]
/-- Vector-sum variant `s(n) = ∑_{k=0}^n (Q^k *ᵥ s(0))` of the finite-horizon power-sum formula for
`twoPhaseSojournVec`. -/
theorem twoPhaseSojournVec_eq_sum_pow_mulVec (mu eta : Fin 2 → ℝ) (n : ℕ) :
    twoPhaseSojournVec mu eta n =
      ∑ k ∈ range (n + 1), (twoPhaseCompletionMatrix mu eta ^ k) *ᵥ twoPhaseInitSojourn mu eta := by
  rw [twoPhaseSojournVec_eq_sum_pow]; ext i
  simp [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_comm]
/-- First-difference identity `s(n + 1) - s(n) = Q^(n + 1) *ᵥ s(0)` for `twoPhaseSojournVec`. -/
theorem twoPhaseSojournVec_succ_sub (mu eta : Fin 2 → ℝ) (n : ℕ) :
    twoPhaseSojournVec mu eta (n + 1) - twoPhaseSojournVec mu eta n =
      (twoPhaseCompletionMatrix mu eta ^ (n + 1)) *ᵥ twoPhaseInitSojourn mu eta := by
  rw [twoPhaseSojournVec_eq_sum_pow mu eta (n + 1), twoPhaseSojournVec_eq_sum_pow mu eta n,
    Finset.sum_range_succ _ (n + 1), Matrix.add_mulVec, add_sub_cancel_left]

/-- Invariant probability distribution
`![μ₀ η₁ / (μ₀ η₁ + μ₁ η₀), μ₁ η₀ / (μ₀ η₁ + μ₁ η₀)]` of the service-completion phase transition
matrix `twoPhaseCompletionMatrix mu eta`. -/
noncomputable def twoPhaseCompletionStationary (mu eta : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![mu 0 * eta 1 / (mu 0 * eta 1 + mu 1 * eta 0),
    mu 1 * eta 0 / (mu 0 * eta 1 + mu 1 * eta 0)]
/-- Definitional unfolding of `twoPhaseCompletionStationary`. -/
theorem twoPhaseCompletionStationary_def (mu eta : Fin 2 → ℝ) :
    twoPhaseCompletionStationary mu eta =
      ![mu 0 * eta 1 / (mu 0 * eta 1 + mu 1 * eta 0),
        mu 1 * eta 0 / (mu 0 * eta 1 + mu 1 * eta 0)] := rfl
@[simp, grind =] theorem twoPhaseCompletionStationary_zero (mu eta : Fin 2 → ℝ) :
    twoPhaseCompletionStationary mu eta 0 = mu 0 * eta 1 / (mu 0 * eta 1 + mu 1 * eta 0) := rfl
@[simp, grind =] theorem twoPhaseCompletionStationary_one (mu eta : Fin 2 → ℝ) :
    twoPhaseCompletionStationary mu eta 1 = mu 1 * eta 0 / (mu 0 * eta 1 + mu 1 * eta 0) := rfl
/-- Strict positivity of `twoPhaseCompletionStationary mu eta` when both service and switching
rates are strictly positive. -/
theorem twoPhaseCompletionStationary_pos {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) (i : Fin 2) : 0 < twoPhaseCompletionStationary mu eta i := by
  have hden := add_pos (mul_pos (hmu 0) (heta 1)) (mul_pos (hmu 1) (heta 0))
  rcases fin_two_eq i with rfl | rfl
  · exact div_pos (mul_pos (hmu 0) (heta 1)) hden
  · exact div_pos (mul_pos (hmu 1) (heta 0)) hden
/-- Normalization `∑ i, twoPhaseCompletionStationary mu eta i = 1` when
`mu 0 * eta 1 + mu 1 * eta 0 ≠ 0`. -/
theorem sum_twoPhaseCompletionStationary {mu eta : Fin 2 → ℝ}
    (hdenom : mu 0 * eta 1 + mu 1 * eta 0 ≠ 0) :
    ∑ i : Fin 2, twoPhaseCompletionStationary mu eta i = 1 := by
  rw [Fin.sum_univ_two, twoPhaseCompletionStationary_zero, twoPhaseCompletionStationary_one,
    ← add_div, div_self hdenom]

/-- Identification of `twoStateStationary` applied to the off-diagonal entries of
`twoPhaseCompletionMatrix mu eta` with `twoPhaseCompletionStationary mu eta`. -/
theorem twoStateStationary_twoPhaseCompletionMatrix {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) :
    twoStateStationary (twoPhaseCompletionMatrix mu eta 0 1)
      (twoPhaseCompletionMatrix mu eta 1 0) = twoPhaseCompletionStationary mu eta := by
  have hden : twoPhaseSojournDenom mu eta ≠ 0 :=
    (twoPhaseSojournDenom_pos hmu fun k ↦ (heta k).le).ne'
  have h01 : twoPhaseCompletionMatrix mu eta 0 1 =
      mu 1 * eta 0 / twoPhaseSojournDenom mu eta := by
    simpa only [otherPhase_zero] using twoPhaseCompletionMatrix_otherPhase hden 0
  have h10 : twoPhaseCompletionMatrix mu eta 1 0 =
      mu 0 * eta 1 / twoPhaseSojournDenom mu eta := by
    simpa only [otherPhase_one] using twoPhaseCompletionMatrix_otherPhase hden 1
  ext i; rcases fin_two_eq i with rfl | rfl
  · rw [twoStateStationary_zero, twoPhaseCompletionStationary_zero, h01, h10, ← add_div,
      div_div_div_cancel_right₀ hden, add_comm (mu 1 * eta 0)]
  · rw [twoStateStationary_one, twoPhaseCompletionStationary_one, h01, h10, ← add_div,
      div_div_div_cancel_right₀ hden, add_comm (mu 1 * eta 0)]

private lemma completionMatrix_offDiag_sum_ne_zero {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) :
    twoPhaseCompletionMatrix mu eta 0 1 + twoPhaseCompletionMatrix mu eta 1 0 ≠ 0 :=
  (add_pos (twoPhaseCompletionMatrix_pos hmu heta 0 1)
    (twoPhaseCompletionMatrix_pos hmu heta 1 0)).ne'

/-- Left invariance `π ᵥ* Q = π` of `twoPhaseCompletionStationary mu eta` under
`twoPhaseCompletionMatrix mu eta`. -/
theorem twoPhaseCompletionStationary_vecMul {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) :
    twoPhaseCompletionStationary mu eta ᵥ* twoPhaseCompletionMatrix mu eta =
      twoPhaseCompletionStationary mu eta := by
  rw [← twoStateStationary_twoPhaseCompletionMatrix hmu heta]
  exact twoStateStationary_vecMul_eq (twoPhaseCompletionMatrix_mulVec_one mu eta)
    (completionMatrix_offDiag_sum_ne_zero hmu heta)

/-- Nonsingularity of `1 - Q + vecMulVec 1 π` for `Q = twoPhaseCompletionMatrix mu eta` and
`π = twoPhaseCompletionStationary mu eta` under positive service and switching rates. -/
theorem isUnit_one_sub_twoPhaseCompletionMatrix_add_vecMulVec {mu eta : Fin 2 → ℝ}
    (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 < eta i) :
    IsUnit (1 - twoPhaseCompletionMatrix mu eta +
      Matrix.vecMulVec 1 (twoPhaseCompletionStationary mu eta)) := by
  rw [← twoStateStationary_twoPhaseCompletionMatrix hmu heta]
  exact isUnit_one_sub_add_vecMulVec_fin_two (twoPhaseCompletionMatrix_mulVec_one mu eta)
    (completionMatrix_offDiag_sum_ne_zero hmu heta)

/-- Uniqueness of `twoPhaseCompletionStationary mu eta` among normalized left `1`-eigenvectors of
`twoPhaseCompletionMatrix mu eta` when service and switching rates are strictly positive. -/
theorem eq_twoPhaseCompletionStationary_of_vecMul {mu eta π : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) (hπQ : π ᵥ* twoPhaseCompletionMatrix mu eta = π)
    (hπ_sum : ∑ i, π i = 1) : π = twoPhaseCompletionStationary mu eta := by
  let π₀ := twoPhaseCompletionStationary mu eta
  let A := 1 - twoPhaseCompletionMatrix mu eta + Matrix.vecMulVec 1 π₀
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp
    (isUnit_one_sub_twoPhaseCompletionMatrix_add_vecMulVec hmu heta)
  have hfix {ν : Fin 2 → ℝ} (hνQ : ν ᵥ* twoPhaseCompletionMatrix mu eta = ν)
      (hν_sum : ∑ i, ν i = 1) : ν ᵥ* A = π₀ := by
    dsimp only [A]
    rw [Matrix.vecMul_add, Matrix.vecMul_sub, Matrix.vecMul_one, hνQ, sub_self, zero_add,
      vecMul_vecMulVec_one, hν_sum, one_smul]
  have heq := congr_arg (· ᵥ* A⁻¹) ((hfix hπQ hπ_sum).trans
    (hfix (twoPhaseCompletionStationary_vecMul hmu heta)
      (sum_twoPhaseCompletionStationary
        (add_pos (mul_pos (hmu 0) (heta 1)) (mul_pos (hmu 1) (heta 0))).ne')).symm)
  rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A hdet,
    Matrix.vecMul_one, Matrix.vecMul_one] at heq

/-- Kemeny-Snell deviation-matrix closed form
`s(n) = ((n + 1) • 1 π + H * (1 - Q ^ (n + 1))) *ᵥ s(0)` for `twoPhaseSojournVec mu eta n`. -/
theorem twoPhaseSojournVec_eq_kemenyDeviation {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) (n : ℕ) :
    twoPhaseSojournVec mu eta n =
      ((n + 1 : ℝ) • Matrix.vecMulVec 1 (twoPhaseCompletionStationary mu eta) +
        kemenyDeviation (twoPhaseCompletionMatrix mu eta)
          (twoPhaseCompletionStationary mu eta) *
          (1 - twoPhaseCompletionMatrix mu eta ^ (n + 1))) *ᵥ
        twoPhaseInitSojourn mu eta := by
  rw [twoPhaseSojournVec_eq_sum_pow, ← twoStateStationary_twoPhaseCompletionMatrix hmu heta,
    sum_range_pow_eq_kemenyDeviation_fin_two (twoPhaseCompletionMatrix_mulVec_one mu eta)
      (completionMatrix_offDiag_sum_ne_zero hmu heta) n]
/-- Uniform linear lower bound `(n + 1) / max (mu 0) (mu 1) ≤ twoPhaseSojourn mu eta i n`
independent of `eta`. -/
theorem div_max_le_twoPhaseSojourn {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (i : Fin 2) (n : ℕ) :
    (n + 1 : ℝ) / max (mu 0) (mu 1) ≤ twoPhaseSojourn mu eta i n := by
  induction n generalizing i with
  | zero => simpa only [Nat.cast_zero, zero_add, twoPhaseSojourn_zero] using
      one_div_max_le_twoPhaseInitSojourn hmu heta i
  | succ n ih =>
    rw [twoPhaseSojourn_succ_eq]; push_cast
    linarith [one_div_max_le_twoPhaseInitSojourn hmu heta i,
      mul_le_mul_of_nonneg_left (ih i) (twoPhaseCompletionDiag_pos hmu heta i).le,
      mul_le_mul_of_nonneg_left (ih (otherPhase i))
        (sub_nonneg.mpr (twoPhaseCompletionDiag_le_one hmu heta i)),
      show 1 / max (mu 0) (mu 1) +
        (twoPhaseCompletionDiag mu eta i * ((n + 1 : ℝ) / max (mu 0) (mu 1)) +
          (1 - twoPhaseCompletionDiag mu eta i) * ((n + 1 : ℝ) / max (mu 0) (mu 1))) =
        ((n : ℝ) + 1 + 1) / max (mu 0) (mu 1) by ring]
/-- Uniform linear upper bound `twoPhaseSojourn mu eta i n ≤ (n + 1) / min (mu 0) (mu 1)`
independent of `eta`. -/
theorem twoPhaseSojourn_le_div_min {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (i : Fin 2) (n : ℕ) :
    twoPhaseSojourn mu eta i n ≤ (n + 1 : ℝ) / min (mu 0) (mu 1) := by
  induction n generalizing i with
  | zero => simpa only [Nat.cast_zero, zero_add, twoPhaseSojourn_zero] using
      twoPhaseInitSojourn_le_one_div_min hmu heta i
  | succ n ih =>
    rw [twoPhaseSojourn_succ_eq]; push_cast
    linarith [twoPhaseInitSojourn_le_one_div_min hmu heta i,
      mul_le_mul_of_nonneg_left (ih i) (twoPhaseCompletionDiag_pos hmu heta i).le,
      mul_le_mul_of_nonneg_left (ih (otherPhase i))
        (sub_nonneg.mpr (twoPhaseCompletionDiag_le_one hmu heta i)),
      show 1 / min (mu 0) (mu 1) +
        (twoPhaseCompletionDiag mu eta i * ((n + 1 : ℝ) / min (mu 0) (mu 1)) +
          (1 - twoPhaseCompletionDiag mu eta i) * ((n + 1 : ℝ) / min (mu 0) (mu 1))) =
        ((n : ℝ) + 1 + 1) / min (mu 0) (mu 1) by ring]
/-- Strict positivity of `twoPhaseSojourn mu eta i n` for `0 < mu j` and `0 ≤ eta j`. -/
theorem twoPhaseSojourn_pos {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 ≤ eta i)
    (i : Fin 2) (n : ℕ) : 0 < twoPhaseSojourn mu eta i n :=
  (div_pos (by positivity) ((hmu 0).trans_le (le_max_left _ _))).trans_le
    (div_max_le_twoPhaseSojourn hmu heta i n)

/-- Strict queue-length monotonicity `s_i(n) < s_i(n + 1)` of the conditional expected sojourn
times under positive service rates and nonnegative switching rates. -/
theorem twoPhaseSojourn_lt_succ {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (i : Fin 2) (n : ℕ) :
    twoPhaseSojourn mu eta i n < twoPhaseSojourn mu eta i (n + 1) := by
  have hdiff : twoPhaseSojourn mu eta i (n + 1) - twoPhaseSojourn mu eta i n =
      ((twoPhaseCompletionMatrix mu eta ^ (n + 1)) *ᵥ twoPhaseInitSojourn mu eta) i := by
    simpa only [twoPhaseSojourn_def, Pi.sub_apply] using
      congr_fun (twoPhaseSojournVec_succ_sub mu eta n) i
  have hP_sto : twoPhaseCompletionMatrix mu eta ^ (n + 1) ∈ rowStochastic ℝ (Fin 2) :=
    pow_mem (twoPhaseCompletionMatrix_mem_rowStochastic hmu heta) (n + 1)
  let m := min (twoPhaseInitSojourn mu eta 0) (twoPhaseInitSojourn mu eta 1)
  have hm_pos : 0 < m :=
    lt_min (twoPhaseInitSojourn_pos hmu heta 0) (twoPhaseInitSojourn_pos hmu heta 1)
  have hm_le (j : Fin 2) : m ≤ twoPhaseInitSojourn mu eta j := by
    rcases fin_two_eq j with rfl | rfl; exacts [min_le_left _ _, min_le_right _ _]
  have hmul_ge : m ≤
      ((twoPhaseCompletionMatrix mu eta ^ (n + 1)) *ᵥ twoPhaseInitSojourn mu eta) i := by
    calc m = (∑ j : Fin 2, (twoPhaseCompletionMatrix mu eta ^ (n + 1)) i j) * m := by
          rw [Matrix.sum_row_of_mem_rowStochastic hP_sto i, one_mul]
      _ = ∑ j : Fin 2, (twoPhaseCompletionMatrix mu eta ^ (n + 1)) i j * m := Finset.sum_mul ..
      _ ≤ ∑ j : Fin 2,
          (twoPhaseCompletionMatrix mu eta ^ (n + 1)) i j * twoPhaseInitSojourn mu eta j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hm_le j) (hP_sto.1 i j)
      _ = ((twoPhaseCompletionMatrix mu eta ^ (n + 1)) *ᵥ twoPhaseInitSojourn mu eta) i := rfl
  linarith
/-- Strict monotonicity of `n ↦ twoPhaseSojourn mu eta i n` on `ℕ` for each phase `i`. -/
theorem strictMono_twoPhaseSojourn {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (i : Fin 2) : StrictMono (twoPhaseSojourn mu eta i) :=
  strictMono_nat_of_lt_succ (twoPhaseSojourn_lt_succ hmu heta i)
/-- Divergence `twoPhaseSojourn mu eta i n → ∞` as `n → ∞` under positive service rates and
nonnegative switching rates. -/
theorem tendsto_twoPhaseSojourn_atTop {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (i : Fin 2) :
    Tendsto (twoPhaseSojourn mu eta i) atTop atTop :=
  tendsto_atTop_mono (div_max_le_twoPhaseSojourn hmu heta i)
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
      ((hmu 0).trans_le (le_max_left _ _)))

end SojournTimes

/-! ### 4. Fully observable individual joining utility and balking thresholds -/

section FoThreshold

/-- Expected joining utility `R - c_w s_i(n)` of an arriving customer in the fully observable queue
who observes environment phase `i` and queue length `n`. -/
noncomputable def foUtility (R cw : ℝ) (mu eta : Fin 2 → ℝ) (i : Fin 2) (n : ℕ) : ℝ :=
  R - cw * twoPhaseSojourn mu eta i n
/-- Definitional unfolding of `foUtility`. -/
theorem foUtility_def (R cw : ℝ) (mu eta : Fin 2 → ℝ) :
    foUtility R cw mu eta = fun i n ↦ R - cw * twoPhaseSojourn mu eta i n := rfl
@[simp, grind =] theorem foUtility_apply (R cw : ℝ) (mu eta : Fin 2 → ℝ) (i : Fin 2) (n : ℕ) :
    foUtility R cw mu eta i n = R - cw * twoPhaseSojourn mu eta i n := rfl
/-- Strict antotonicity of `n ↦ foUtility R cw mu eta i n` for `0 < cw`, `0 < mu j`, `0 ≤ eta j`. -/
theorem strictAnti_foUtility (R : ℝ) {cw : ℝ} {mu eta : Fin 2 → ℝ} (hcw : 0 < cw)
    (hmu : ∀ j, 0 < mu j) (heta : ∀ j, 0 ≤ eta j) (i : Fin 2) :
    StrictAnti (foUtility R cw mu eta i) := fun _ _ hmn ↦ by
  rw [foUtility_apply, foUtility_apply]
  linarith [mul_lt_mul_of_pos_left (strictMono_twoPhaseSojourn hmu heta i hmn) hcw]
/-- Nonnegativity criterion `0 ≤ foUtility R cw mu eta i n ↔ cw * twoPhaseSojourn mu eta i n ≤ R`.
-/
theorem foUtility_nonneg_iff {R cw : ℝ} {mu eta : Fin 2 → ℝ} {i : Fin 2} {n : ℕ} :
    0 ≤ foUtility R cw mu eta i n ↔ cw * twoPhaseSojourn mu eta i n ≤ R := sub_nonneg
/-- Phase-dependent balking threshold `n̄_i = inf {n ∈ ℕ | R / c_w < s_i(n)}` in phase `i`. -/
noncomputable def foThreshold (R cw : ℝ) (mu eta : Fin 2 → ℝ) (i : Fin 2) : ℕ :=
  sInf {n : ℕ | R / cw < twoPhaseSojourn mu eta i n}
/-- Definitional unfolding of `foThreshold`. -/
theorem foThreshold_def (R cw : ℝ) (mu eta : Fin 2 → ℝ) (i : Fin 2) :
    foThreshold R cw mu eta i = sInf {n : ℕ | R / cw < twoPhaseSojourn mu eta i n} := rfl
/-- Nonemptiness of `{n : ℕ | R / cw < twoPhaseSojourn mu eta i n}` for all `R, cw : ℝ`. -/
theorem nonempty_twoPhaseSojourn_gt (R cw : ℝ) {mu eta : Fin 2 → ℝ} (hmu : ∀ j, 0 < mu j)
    (heta : ∀ j, 0 ≤ eta j) (i : Fin 2) :
    {n : ℕ | R / cw < twoPhaseSojourn mu eta i n}.Nonempty :=
  ((tendsto_twoPhaseSojourn_atTop hmu heta i).eventually_gt_atTop (R / cw)).exists
/-- `foThreshold R cw mu eta i` is the least element where `R / cw < twoPhaseSojourn mu eta i n`. -/
theorem isLeast_foThreshold (R cw : ℝ) {mu eta : Fin 2 → ℝ} (hmu : ∀ j, 0 < mu j)
    (heta : ∀ j, 0 ≤ eta j) (i : Fin 2) :
    IsLeast {n : ℕ | R / cw < twoPhaseSojourn mu eta i n} (foThreshold R cw mu eta i) :=
  isLeast_csInf (nonempty_twoPhaseSojourn_gt R cw hmu heta i)
/-- At `foThreshold R cw mu eta i`, `twoPhaseSojourn` strictly exceeds `R / cw`. -/
theorem foThreshold_spec (R cw : ℝ) {mu eta : Fin 2 → ℝ} (hmu : ∀ j, 0 < mu j)
    (heta : ∀ j, 0 ≤ eta j) (i : Fin 2) :
    R / cw < twoPhaseSojourn mu eta i (foThreshold R cw mu eta i) :=
  (isLeast_foThreshold R cw hmu heta i).1
/-- Below `foThreshold R cw mu eta i`, `twoPhaseSojourn mu eta i n ≤ R / cw`. -/
theorem twoPhaseSojourn_le_of_lt_foThreshold {R cw : ℝ} {mu eta : Fin 2 → ℝ}
    (hmu : ∀ j, 0 < mu j) (heta : ∀ j, 0 ≤ eta j) {i : Fin 2} {n : ℕ}
    (hn : n < foThreshold R cw mu eta i) :
    twoPhaseSojourn mu eta i n ≤ R / cw :=
  not_lt.mp fun hgt ↦ hn.not_ge ((isLeast_foThreshold R cw hmu heta i).2 hgt)
/-- Exact threshold characterization `0 ≤ foUtility R cw mu eta i n ↔ n < foThreshold` for `0 < cw`.
-/
theorem foUtility_nonneg_iff_lt_foThreshold {R cw : ℝ} {mu eta : Fin 2 → ℝ}
    (hmu : ∀ j, 0 < mu j) (heta : ∀ j, 0 ≤ eta j) (hcw : 0 < cw) (i : Fin 2) (n : ℕ) :
    0 ≤ foUtility R cw mu eta i n ↔ n < foThreshold R cw mu eta i := by
  rw [foUtility_nonneg_iff, ← le_div_iff₀' hcw]
  refine ⟨fun hle ↦ not_le.mp fun hge ↦ ?_, twoPhaseSojourn_le_of_lt_foThreshold hmu heta⟩
  exact (foThreshold_spec R cw hmu heta i).not_ge
    (((strictMono_twoPhaseSojourn hmu heta i).monotone hge).trans hle)
/-- Exact balking characterization `foUtility R cw mu eta i n < 0 ↔ foThreshold ≤ n` for `0 < cw`.
-/
theorem foUtility_neg_iff_foThreshold_le {R cw : ℝ} {mu eta : Fin 2 → ℝ}
    (hmu : ∀ j, 0 < mu j) (heta : ∀ j, 0 ≤ eta j) (hcw : 0 < cw) (i : Fin 2) (n : ℕ) :
    foUtility R cw mu eta i n < 0 ↔ foThreshold R cw mu eta i ≤ n := by
  rw [← not_le, foUtility_nonneg_iff_lt_foThreshold hmu heta hcw, not_lt]

/-- Phase-dependent threshold joining strategy `n ↦ if n < foThreshold R cw mu eta i then 1 else 0`
in the fully observable queue. -/
noncomputable def foThresholdStrategy (R cw : ℝ) (mu eta : Fin 2 → ℝ) (i : Fin 2) (n : ℕ) : ℝ :=
  if n < foThreshold R cw mu eta i then 1 else 0
/-- Definitional unfolding of `foThresholdStrategy`. -/
theorem foThresholdStrategy_def (R cw : ℝ) (mu eta : Fin 2 → ℝ) :
    foThresholdStrategy R cw mu eta =
      fun i n ↦ if n < foThreshold R cw mu eta i then 1 else 0 := rfl
@[simp, grind =] theorem foThresholdStrategy_of_lt {R cw : ℝ} {mu eta : Fin 2 → ℝ}
    {i : Fin 2} {n : ℕ} (hn : n < foThreshold R cw mu eta i) :
    foThresholdStrategy R cw mu eta i n = 1 := ite_eq_left hn
@[simp, grind =] theorem foThresholdStrategy_of_ge {R cw : ℝ} {mu eta : Fin 2 → ℝ}
    {i : Fin 2} {n : ℕ} (hn : foThreshold R cw mu eta i ≤ n) :
    foThresholdStrategy R cw mu eta i n = 0 := ite_eq_right (not_lt.mpr hn)
/-- Best-response optimality of `foThresholdStrategy R cw mu eta`: at every observed phase `i`
and queue length `n`, `foThresholdStrategy R cw mu eta i n` maximizes `b ↦ b * foUtility` over
`b ∈ [0, 1]`. -/
theorem foThresholdStrategy_isBestResponse {R cw : ℝ} {mu eta : Fin 2 → ℝ}
    (hmu : ∀ j, 0 < mu j) (heta : ∀ j, 0 ≤ eta j) (hcw : 0 < cw) (i : Fin 2) (n : ℕ)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (foThresholdStrategy R cw mu eta i n - b) * foUtility R cw mu eta i n := by
  by_cases hn : n < foThreshold R cw mu eta i
  · rw [foThresholdStrategy_of_lt hn]
    exact mul_nonneg (sub_nonneg.mpr hb.2)
      ((foUtility_nonneg_iff_lt_foThreshold hmu heta hcw i n).mpr hn)
  · have hge : foThreshold R cw mu eta i ≤ n := not_lt.mp hn
    rw [foThresholdStrategy_of_ge hge]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hb.1])
      ((foUtility_neg_iff_foThreshold_le hmu heta hcw i n).mpr hge).le

end FoThreshold

/-! ### 5. Phase-difference identities and perturbation limits -/

section PhaseDifferences

/-- Phase difference `s₀(0) - s₁(0) = (μ₁ - μ₀) / twoPhaseSojournDenom μ η` at queue length `0`. -/
theorem twoPhaseInitSojourn_zero_sub_one (mu eta : Fin 2 → ℝ) :
    twoPhaseInitSojourn mu eta 0 - twoPhaseInitSojourn mu eta 1 =
      (mu 1 - mu 0) / twoPhaseSojournDenom mu eta := by
  rw [twoPhaseInitSojourn_apply, twoPhaseInitSojourn_apply, otherPhase_zero, otherPhase_one,
    ← sub_div]; ring_nf
/-- Nonnegativity of `twoPhaseInitSojourn mu eta 0 - twoPhaseInitSojourn mu eta 1` when
`mu 0 ≤ mu 1`. -/
theorem twoPhaseInitSojourn_zero_sub_one_nonneg {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (hle : mu 0 ≤ mu 1) :
    0 ≤ twoPhaseInitSojourn mu eta 0 - twoPhaseInitSojourn mu eta 1 := by
  rw [twoPhaseInitSojourn_zero_sub_one]
  exact div_nonneg (sub_nonneg.mpr hle) (twoPhaseSojournDenom_pos hmu heta).le
/-- Ordering `twoPhaseInitSojourn mu eta 1 ≤ twoPhaseInitSojourn mu eta 0` when `mu 0 ≤ mu 1`. -/
theorem twoPhaseInitSojourn_one_le_zero {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (hle : mu 0 ≤ mu 1) :
    twoPhaseInitSojourn mu eta 1 ≤ twoPhaseInitSojourn mu eta 0 :=
  sub_nonneg.mp (twoPhaseInitSojourn_zero_sub_one_nonneg hmu heta hle)
/-- Non-unit eigenvalue `δ = q₀₀ + q₁₁ - 1` of `twoPhaseCompletionMatrix mu eta`. -/
noncomputable def twoPhaseCompletionEigenval (mu eta : Fin 2 → ℝ) : ℝ :=
  twoPhaseCompletionDiag mu eta 0 + twoPhaseCompletionDiag mu eta 1 - 1
/-- Definitional unfolding of `twoPhaseCompletionEigenval`. -/
theorem twoPhaseCompletionEigenval_def (mu eta : Fin 2 → ℝ) :
    twoPhaseCompletionEigenval mu eta =
      twoPhaseCompletionDiag mu eta 0 + twoPhaseCompletionDiag mu eta 1 - 1 := rfl
/-- Closed form `twoPhaseCompletionEigenval mu eta = μ₀ μ₁ / twoPhaseSojournDenom μ η`. -/
theorem twoPhaseCompletionEigenval_eq {mu eta : Fin 2 → ℝ}
    (hdenom : twoPhaseSojournDenom mu eta ≠ 0) :
    twoPhaseCompletionEigenval mu eta = mu 0 * mu 1 / twoPhaseSojournDenom mu eta := by
  rw [twoPhaseCompletionEigenval_def, twoPhaseCompletionDiag_apply, twoPhaseCompletionDiag_apply,
    otherPhase_zero, otherPhase_one]
  field_simp [hdenom]; rw [twoPhaseSojournDenom_def]; ring
/-- Strict contraction bound `twoPhaseCompletionEigenval mu eta ∈ Set.Ioo 0 1` for `0 < mu, eta`. -/
theorem twoPhaseCompletionEigenval_mem_Ioo {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) : twoPhaseCompletionEigenval mu eta ∈ Set.Ioo 0 1 := by
  have hden := twoPhaseSojournDenom_pos hmu fun k ↦ (heta k).le
  rw [twoPhaseCompletionEigenval_eq hden.ne']
  refine ⟨div_pos (mul_pos (hmu 0) (hmu 1)) hden, (div_lt_one hden).mpr ?_⟩
  rw [twoPhaseSojournDenom_def]; linarith [mul_pos (hmu 0) (heta 1), mul_pos (hmu 1) (heta 0)]
/-- Bound `twoPhaseCompletionEigenval mu eta ∈ Set.Ioc 0 1` for `0 < mu i` and `0 ≤ eta i`. -/
theorem twoPhaseCompletionEigenval_mem_Ioc {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) : twoPhaseCompletionEigenval mu eta ∈ Set.Ioc 0 1 := by
  have hden := twoPhaseSojournDenom_pos hmu heta
  rw [twoPhaseCompletionEigenval_eq hden.ne']
  refine ⟨div_pos (mul_pos (hmu 0) (hmu 1)) hden, (div_le_one hden).mpr ?_⟩
  rw [twoPhaseSojournDenom_def]
  linarith [mul_nonneg (hmu 0).le (heta 1), mul_nonneg (hmu 1).le (heta 0)]
/-- Phase-difference contraction `(Q *ᵥ x) 0 - (Q *ᵥ x) 1 = δ * (x 0 - x 1)`. -/
theorem twoPhaseCompletionMatrix_mulVec_sub (mu eta x : Fin 2 → ℝ) :
    (twoPhaseCompletionMatrix mu eta *ᵥ x) 0 - (twoPhaseCompletionMatrix mu eta *ᵥ x) 1 =
      twoPhaseCompletionEigenval mu eta * (x 0 - x 1) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoPhaseCompletionMatrix_apply,
    ↓reduceIte, one_ne_zero, zero_ne_one, twoPhaseCompletionEigenval_def]; ring
/-- Iterated phase-difference contraction
`((Q ^ k) *ᵥ x) 0 - ((Q ^ k) *ᵥ x) 1 = δ ^ k * (x 0 - x 1)`. -/
theorem twoPhaseCompletionMatrix_pow_mulVec_sub (mu eta x : Fin 2 → ℝ) (k : ℕ) :
    ((twoPhaseCompletionMatrix mu eta ^ k) *ᵥ x) 0 -
        ((twoPhaseCompletionMatrix mu eta ^ k) *ᵥ x) 1 =
      twoPhaseCompletionEigenval mu eta ^ k * (x 0 - x 1) := by
  induction k with
  | zero => simp [Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, twoPhaseCompletionMatrix_mulVec_sub, ih, pow_succ']; ring
/-- Phase-difference identity `s₀(n) - s₁(n) = (s₀(0) - s₁(0)) * ∑_{k=0}^n δ ^ k`. -/
theorem twoPhaseSojourn_zero_sub_one (mu eta : Fin 2 → ℝ) (n : ℕ) :
    twoPhaseSojourn mu eta 0 n - twoPhaseSojourn mu eta 1 n =
      (twoPhaseInitSojourn mu eta 0 - twoPhaseInitSojourn mu eta 1) *
        ∑ k ∈ range (n + 1), twoPhaseCompletionEigenval mu eta ^ k := by
  rw [twoPhaseSojourn_def, twoPhaseSojourn_def, twoPhaseSojournVec_eq_sum_pow_mulVec,
    Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦
    twoPhaseCompletionMatrix_pow_mulVec_sub mu eta (twoPhaseInitSojourn mu eta) k
/-- Phase ordering `twoPhaseSojourn mu eta 1 n ≤ twoPhaseSojourn mu eta 0 n` when `mu 0 ≤ mu 1`. -/
theorem twoPhaseSojourn_one_le_zero {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (hle : mu 0 ≤ mu 1) (n : ℕ) :
    twoPhaseSojourn mu eta 1 n ≤ twoPhaseSojourn mu eta 0 n := by
  refine sub_nonneg.mp ?_; rw [twoPhaseSojourn_zero_sub_one]
  exact mul_nonneg (twoPhaseInitSojourn_zero_sub_one_nonneg hmu heta hle)
    (Finset.sum_nonneg fun k _ ↦ pow_nonneg (twoPhaseCompletionEigenval_mem_Ioc hmu heta).1.le k)
/-- Balking-threshold ordering `foThreshold 0 ≤ foThreshold 1` when `mu 0 ≤ mu 1`. -/
theorem foThreshold_zero_le_one (R cw : ℝ) {mu eta : Fin 2 → ℝ} (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 ≤ eta i) (hle : mu 0 ≤ mu 1) :
    foThreshold R cw mu eta 0 ≤ foThreshold R cw mu eta 1 :=
  (isLeast_foThreshold R cw hmu heta 0).2 <|
    (foThreshold_spec R cw hmu heta 1).trans_le
      (twoPhaseSojourn_one_le_zero hmu heta hle (foThreshold R cw mu eta 1))

end PhaseDifferences

section PerturbationLimits

/-- Reciprocal averaged-rate identity
`(1 + C) / (mu 0 + C * mu 1) = 1 / avgRate (ratioEnvMarginal C) mu` whenever `1 + C ≠ 0`. -/
theorem one_div_avgRate_ratioEnvMarginal {C : ℝ} (hC : 1 + C ≠ 0) (mu : Fin 2 → ℝ) :
    (1 + C) / (mu 0 + C * mu 1) = 1 / avgRate (ratioEnvMarginal C) mu := by
  rw [avgRate_ratioEnvMarginal hC mu, one_div_div]

/-- Action of `∑_{k=0}^n Q^k` on `(1 / muBar) • 1` yields `(n + 1) / muBar` when `Q *ᵥ 1 = 1`. -/
theorem sum_range_pow_mulVec_one_div_smul_one {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q *ᵥ 1 = 1) (muBar : ℝ) (n : ℕ) (i : Fin 2) :
    ((∑ k ∈ range (n + 1), Q ^ k) *ᵥ ((1 / muBar) • (1 : Fin 2 → ℝ))) i =
      (n + 1 : ℝ) / muBar := by
  have hpow : ∀ k : ℕ, (Q ^ k) *ᵥ (1 : Fin 2 → ℝ) = 1 := fun k ↦ by
    induction k with
    | zero => simp [Matrix.one_mulVec]
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hQ1]
  have hsum : (∑ k ∈ range (n + 1), Q ^ k) *ᵥ (1 : Fin 2 → ℝ) = fun _ ↦ (n + 1 : ℝ) := by
    ext j
    have hj : ((∑ k ∈ range (n + 1), Q ^ k) *ᵥ (1 : Fin 2 → ℝ)) j =
        ∑ k ∈ range (n + 1), ((Q ^ k) *ᵥ (1 : Fin 2 → ℝ)) j := by
      simp [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_add_distrib]
    rw [hj]; simp [hpow]
  rw [Matrix.mulVec_smul, hsum, Pi.smul_apply, smul_eq_mul, mul_comm, mul_one_div]

variable {α : Type*} {l : Filter α} {mu : Fin 2 → ℝ} {etaFam : α → Fin 2 → ℝ} {C : ℝ}

/-- **Rapid-oscillation limit of initial expected service time**: as `etaFam x 1 → ∞` with
`etaFam x 0 / etaFam x 1 → C > 0`, `twoPhaseInitSojourn mu (etaFam x) i` converges to
`1 / avgRate (ratioEnvMarginal C) mu` independently of `i`. -/
theorem tendsto_twoPhaseInitSojourn_rapid (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (heta_top : Tendsto (fun x ↦ etaFam x 1) l atTop)
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) (i : Fin 2) :
    Tendsto (fun x ↦ twoPhaseInitSojourn mu (etaFam x) i) l
      (𝓝 (1 / avgRate (ratioEnvMarginal C) mu)) := by
  have h1C : 1 + C ≠ 0 := (by linarith : 0 < 1 + C).ne'
  have hden_lim_ne : mu 0 + C * mu 1 ≠ 0 := (add_pos (hmu 0) (mul_pos hC (hmu 1))).ne'
  rw [← one_div_avgRate_ratioEnvMarginal h1C mu]
  have hnum : Tendsto
      (fun x ↦ mu (otherPhase i) / etaFam x 1 + etaFam x 0 / etaFam x 1 + 1) l (𝓝 (1 + C)) := by
    rw [show 1 + C = 0 + C + 1 by ring]
    exact ((tendsto_const_nhds.div_atTop heta_top).add heta_ratio).add tendsto_const_nhds
  have hden : Tendsto
      (fun x ↦ mu 0 * mu 1 / etaFam x 1 + mu 0 + mu 1 * (etaFam x 0 / etaFam x 1)) l
      (𝓝 (mu 0 + C * mu 1)) := by
    rw [show mu 0 + C * mu 1 = 0 + mu 0 + mu 1 * C by ring]
    exact ((tendsto_const_nhds.div_atTop heta_top).add tendsto_const_nhds).add
      (tendsto_const_nhds.mul heta_ratio)
  refine (hnum.div hden hden_lim_ne).congr'
    ((heta_top.eventually_gt_atTop 0).mono fun x hx ↦ ?_)
  change (_ + _ + 1) / (_ + _ + _) = twoPhaseInitSojourn mu (etaFam x) i
  rw [twoPhaseInitSojourn_apply, twoPhaseSojournDenom_def]; field_simp [hx.ne']

/-- **Rapid-oscillation limit of conditional expected sojourn time**: as `etaFam x 1 → ∞` with
`etaFam x 0 / etaFam x 1 → C > 0`, `twoPhaseSojourn mu (etaFam x) i n` converges to
`(n + 1) / avgRate (ratioEnvMarginal C) mu` independently of `i`. -/
theorem tendsto_twoPhaseSojourn_rapid (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (heta_top : Tendsto (fun x ↦ etaFam x 1) l atTop)
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) (i : Fin 2) (n : ℕ) :
    Tendsto (fun x ↦ twoPhaseSojourn mu (etaFam x) i n) l
      (𝓝 ((n + 1 : ℝ) / avgRate (ratioEnvMarginal C) mu)) := by
  let muBar := avgRate (ratioEnvMarginal C) mu
  let cVec : Fin 2 → ℝ := (1 / muBar) • (1 : Fin 2 → ℝ)
  let r : α → Fin 2 → ℝ := fun x ↦ twoPhaseInitSojourn mu (etaFam x) - cVec
  have hr_lim (j : Fin 2) : Tendsto (fun x ↦ |r x j|) l (𝓝 0) := by
    have hsub : Tendsto (fun x ↦ r x j) l (𝓝 0) := by
      simpa only [muBar, r, cVec, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        sub_self] using (tendsto_twoPhaseInitSojourn_rapid hmu hC heta_top heta_ratio j).sub
          (tendsto_const_nhds (x := 1 / muBar))
    simpa only [abs_zero] using hsub.abs
  have hev_eta : ∀ᶠ x in l, ∀ j, 0 ≤ etaFam x j :=
    ((heta_top.eventually_gt_atTop 0).and (heta_ratio.eventually (lt_mem_nhds hC))).mono
      fun x ⟨hx1, hxr⟩ j ↦ by
        rcases fin_two_eq j with rfl | rfl
        · rw [← div_mul_cancel₀ (etaFam x 0) hx1.ne']; exact (mul_pos hxr hx1).le
        · exact hx1.le
  have herr : Tendsto (fun x ↦
      (((∑ k ∈ range (n + 1), twoPhaseCompletionMatrix mu (etaFam x) ^ k) *ᵥ r x) i)) l (𝓝 0) := by
    refine squeeze_zero_norm' (hev_eta.mono fun x hx ↦ ?_)
      (by simpa only [add_zero, mul_zero] using
        (tendsto_const_nhds (x := (n + 1 : ℝ))).mul ((hr_lim 0).add (hr_lim 1)))
    rw [Real.norm_eq_abs, show ((∑ k ∈ range (n + 1),
        twoPhaseCompletionMatrix mu (etaFam x) ^ k) *ᵥ r x) i =
      ∑ k ∈ range (n + 1), ((twoPhaseCompletionMatrix mu (etaFam x) ^ k) *ᵥ r x) i by
        simp [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_comm]]
    have hterm (k : ℕ) : |((twoPhaseCompletionMatrix mu (etaFam x) ^ k) *ᵥ r x) i| ≤
        |r x 0| + |r x 1| := by
      have hsto := pow_mem (twoPhaseCompletionMatrix_mem_rowStochastic hmu hx) k
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hsto.1 i 0), abs_of_nonneg (hsto.1 i 1)]
      exact add_le_add
        ((mul_le_mul_of_nonneg_right (Matrix.le_one_of_mem_rowStochastic hsto)
          (abs_nonneg _)).trans_eq (one_mul _))
        ((mul_le_mul_of_nonneg_right (Matrix.le_one_of_mem_rowStochastic hsto)
          (abs_nonneg _)).trans_eq (one_mul _))
    exact (abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (by simp [mul_add]))
  have hsum_lim := (tendsto_const_nhds (x := (n + 1 : ℝ) / muBar)).add herr
  rw [add_zero] at hsum_lim
  refine hsum_lim.congr fun x ↦ ?_
  rw [twoPhaseSojourn_def, twoPhaseSojournVec_eq_sum_pow,
    show twoPhaseInitSojourn mu (etaFam x) = cVec + r x from (add_sub_cancel cVec _).symm,
    Matrix.mulVec_add, Pi.add_apply,
    sum_range_pow_mulVec_one_div_smul_one (twoPhaseCompletionMatrix_mulVec_one mu (etaFam x))
      muBar n i]

private lemma tendsto_twoPhaseSojournDenom_slow
    (heta_zero : ∀ j, Tendsto (fun x ↦ etaFam x j) l (𝓝 0)) :
    Tendsto (fun x ↦ twoPhaseSojournDenom mu (etaFam x)) l (𝓝 (mu 0 * mu 1)) := by
  simp_rw [twoPhaseSojournDenom_def]
  simpa only [mul_zero, add_zero] using
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (heta_zero 1))).add
      (tendsto_const_nhds.mul (heta_zero 0))

/-- **Slow-transition limit of initial expected service time**: when both switching rates tend to
`0`, `twoPhaseInitSojourn mu (etaFam x) i` converges to `1 / mu i`. -/
theorem tendsto_twoPhaseInitSojourn_slow (hmu : ∀ i, 0 < mu i)
    (heta_zero : ∀ j, Tendsto (fun x ↦ etaFam x j) l (𝓝 0)) (i : Fin 2) :
    Tendsto (fun x ↦ twoPhaseInitSojourn mu (etaFam x) i) l (𝓝 (1 / mu i)) := by
  have hval : mu (otherPhase i) / (mu 0 * mu 1) = 1 / mu i := by
    rcases fin_two_eq i with rfl | rfl <;>
      simp only [otherPhase_zero, otherPhase_one] <;> field_simp [(hmu 0).ne', (hmu 1).ne']
  rw [← hval]
  have hnum : Tendsto (fun x ↦ mu (otherPhase i) + etaFam x 0 + etaFam x 1) l
      (𝓝 (mu (otherPhase i))) := by
    simpa only [add_zero] using (tendsto_const_nhds.add (heta_zero 0)).add (heta_zero 1)
  exact hnum.div (tendsto_twoPhaseSojournDenom_slow heta_zero) (mul_pos (hmu 0) (hmu 1)).ne'

/-- **Slow-transition limit of the service-completion matrix**: when both switching rates tend to
`0`, `twoPhaseCompletionMatrix mu (etaFam x)` converges to the `2 × 2` identity matrix `1`. -/
theorem tendsto_twoPhaseCompletionMatrix_slow (hmu : ∀ i, 0 < mu i)
    (heta_zero : ∀ j, Tendsto (fun x ↦ etaFam x j) l (𝓝 0)) :
    Tendsto (fun x ↦ twoPhaseCompletionMatrix mu (etaFam x)) l (𝓝 1) := by
  have hdiag (i : Fin 2) :
      Tendsto (fun x ↦ twoPhaseCompletionDiag mu (etaFam x) i) l (𝓝 1) := by
    have hval : mu i * mu (otherPhase i) / (mu 0 * mu 1) = 1 := by
      rcases fin_two_eq i with rfl | rfl <;>
        simp only [otherPhase_zero, otherPhase_one] <;> field_simp [(hmu 0).ne', (hmu 1).ne']
    rw [← hval]
    have hnum : Tendsto (fun x ↦ mu i * (mu (otherPhase i) + etaFam x (otherPhase i))) l
        (𝓝 (mu i * mu (otherPhase i))) := by
      simpa only [add_zero] using
        tendsto_const_nhds.mul (tendsto_const_nhds.add (heta_zero (otherPhase i)))
    exact hnum.div (tendsto_twoPhaseSojournDenom_slow heta_zero) (mul_pos (hmu 0) (hmu 1)).ne'
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp_rw [twoPhaseCompletionMatrix_apply, Matrix.one_apply]
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte]; exact hdiag i
  · simp only [hji, Ne.symm hji, ↓reduceIte]
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hdiag i)

/-- **Slow-transition limit of conditional expected sojourn time**: when both switching rates tend
to `0`, `twoPhaseSojourn mu (etaFam x) i n` converges to `(n + 1) / mu i`. -/
theorem tendsto_twoPhaseSojourn_slow (hmu : ∀ i, 0 < mu i)
    (heta_zero : ∀ j, Tendsto (fun x ↦ etaFam x j) l (𝓝 0)) (i : Fin 2) (n : ℕ) :
    Tendsto (fun x ↦ twoPhaseSojourn mu (etaFam x) i n) l (𝓝 ((n + 1 : ℝ) / mu i)) := by
  have hs0 : Tendsto (fun x ↦ twoPhaseInitSojourn mu (etaFam x)) l (𝓝 fun j ↦ 1 / mu j) :=
    tendsto_pi_nhds.mpr (tendsto_twoPhaseInitSojourn_slow hmu heta_zero)
  have hQ := tendsto_twoPhaseCompletionMatrix_slow hmu heta_zero
  have hcont : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ) ↦
      ((∑ k ∈ range (n + 1), p.1 ^ k) *ᵥ p.2) i) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply]; fun_prop
  have hlim := (hcont.tendsto (1, fun j ↦ 1 / mu j)).comp (hQ.prodMk_nhds hs0)
  have hval : ((∑ k ∈ range (n + 1), (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ k) *ᵥ
      (fun j : Fin 2 ↦ 1 / mu j)) i = (n + 1 : ℝ) / mu i := by
    rcases fin_two_eq i with rfl | rfl <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sum_apply, div_eq_mul_inv]
  rw [hval] at hlim
  exact hlim.congr fun x ↦ by rw [twoPhaseSojourn_def, twoPhaseSojournVec_eq_sum_pow]; rfl

private lemma tendsto_eta_zero_of_tendsto_div (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_zero : Tendsto (fun x ↦ etaFam x 1) l (𝓝 0))
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) (j : Fin 2) :
    Tendsto (fun x ↦ etaFam x j) l (𝓝 0) := by
  rcases fin_two_eq j with rfl | rfl
  · exact Tendsto.congr' (heta_pos.mono fun x hx ↦ div_mul_cancel₀ _ (hx 1).ne')
      (by simpa only [mul_zero] using heta_ratio.mul heta_zero)
  · exact heta_zero

/-- Ratio-parameterized slow-transition limit of `twoPhaseInitSojourn mu (etaFam x) i`. -/
theorem tendsto_twoPhaseInitSojourn_slow_of_tendsto_div (hmu : ∀ i, 0 < mu i)
    (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_zero : Tendsto (fun x ↦ etaFam x 1) l (𝓝 0))
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) (i : Fin 2) :
    Tendsto (fun x ↦ twoPhaseInitSojourn mu (etaFam x) i) l (𝓝 (1 / mu i)) :=
  tendsto_twoPhaseInitSojourn_slow hmu
    (tendsto_eta_zero_of_tendsto_div heta_pos heta_zero heta_ratio) i
/-- Ratio-parameterized slow-transition limit of `twoPhaseCompletionMatrix mu (etaFam x)`. -/
theorem tendsto_twoPhaseCompletionMatrix_slow_of_tendsto_div (hmu : ∀ i, 0 < mu i)
    (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_zero : Tendsto (fun x ↦ etaFam x 1) l (𝓝 0))
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) :
    Tendsto (fun x ↦ twoPhaseCompletionMatrix mu (etaFam x)) l (𝓝 1) :=
  tendsto_twoPhaseCompletionMatrix_slow hmu
    (tendsto_eta_zero_of_tendsto_div heta_pos heta_zero heta_ratio)
/-- Ratio-parameterized slow-transition limit of `twoPhaseSojourn mu (etaFam x) i n`. -/
theorem tendsto_twoPhaseSojourn_slow_of_tendsto_div (hmu : ∀ i, 0 < mu i)
    (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_zero : Tendsto (fun x ↦ etaFam x 1) l (𝓝 0))
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) (i : Fin 2) (n : ℕ) :
    Tendsto (fun x ↦ twoPhaseSojourn mu (etaFam x) i n) l (𝓝 ((n + 1 : ℝ) / mu i)) :=
  tendsto_twoPhaseSojourn_slow hmu
    (tendsto_eta_zero_of_tendsto_div heta_pos heta_zero heta_ratio) i n

end PerturbationLimits

end Papers.arxiv_2609_32345
