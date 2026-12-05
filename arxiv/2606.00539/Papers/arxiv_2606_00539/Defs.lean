module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boao Kong, Weichen Jia, Engao Zhang,
   Guohong Li, Yonghan Dong, Yao Wang, Yaoyuan Wang, Yunke Peng, Kun Yuan, "GNMR: Runtime
   Stability Control for Low-Precision Large Language Model Training", arXiv:2606.00539 (v1),
   https://arxiv.org/abs/2606.00539v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Core Definitions for GNMR Runtime Stability Control

This module defines the runtime risk scores, budgeted recovery controller primitives,
one-step smoothness perturbation-envelope surrogates, and peak activation-memory expressions
introduced in Kong et al., *GNMR: Runtime Stability Control for Low-Precision Large Language
Model Training* (`arXiv:2606.00539v1`).

## Main declarations

- `Papers.arxiv_2606_00539.historicalMean`, `Papers.arxiv_2606_00539.gnmr`,
  `Papers.arxiv_2606_00539.deltaGnmr`: long-horizon GNMR and short-window $\Delta$-GNMR
  risk scores (Section 3.1–3.2).
- `Papers.arxiv_2606_00539.onlineMeanStep`, `Papers.arxiv_2606_00539.onlineMeanTrace`,
  `Papers.arxiv_2606_00539.onlineGnmrStep`,
  `Papers.arxiv_2606_00539.onlineDeltaGnmrStep`, `Papers.arxiv_2606_00539.onlineQueuePush`,
  `Papers.arxiv_2606_00539.onlineQueueTrace`,
  `Papers.arxiv_2606_00539.combinedRisk`, `Papers.arxiv_2606_00539.candidatePool`,
  `Papers.arxiv_2606_00539.topBudgetRank`, `Papers.arxiv_2606_00539.topBudgetSet`,
  `Papers.arxiv_2606_00539.lockUpdate`: online algorithm steps, window queue push and trace, and
  budgeted top-`maxO` recovery selection (Algorithms 1–2, Section 3.3).
- `Papers.arxiv_2606_00539.recoveryGap`, `Papers.arxiv_2606_00539.surrogateIdealTerm`,
  `Papers.arxiv_2606_00539.surrogatePathPenalty`,
  `Papers.arxiv_2606_00539.surrogateUpperBound`,
  `Papers.arxiv_2606_00539.surrogateAlwaysLow`,
  `Papers.arxiv_2606_00539.surrogateGain`,
  `Papers.arxiv_2606_00539.parameterizedEnvelope`: perturbation-envelope upper-bound
  surrogates and recovery gaps (Section 4, Appendix C.1–C.2).
- `Papers.arxiv_2606_00539.extraActivationMemory`,
  `Papers.arxiv_2606_00539.bitwidthActivationCost`: peak activation-memory overhead
  under the active recovery budget (Section 3.4, Appendix D).

## Source correspondence

- `main.tex` (`arXiv:2606.00539v1`): Sections 2–4
  (`sec:preliminaries`, `sec:gnmr_controller`, `sec:gnmr`, `sec:delta_gnmr`,
  `sec:budgeted_recovery`, `sec:controller_budget_calibration`, `section: theoretical`,
  `alg:get_gnmr`, `alg:budgeted_recovery`, `eq:generic-memory-bound`), Appendix C
  (`appendix: assumptions_and_proofs`, `eq:gap-definition`, `eq:penalty-parameterization`,
  `eq:smoothness-envelope-bound`, `eq:u0-definition`), and Appendix D (`app:memory`,
  `eq:mem-delta`, `eq:mem-upper`).

## Formalization Notes

None in the definitions themselves.
-/

public section

namespace Papers.arxiv_2606_00539

open Finset

section RiskScores

/-- Running historical average of a 1-indexed sequence of gradient norms
`n : ℕ → ℝ` over steps `1, ..., k`: `(∑ τ ∈ Finset.Icc 1 k, n τ) / k`.
Returns `0` when `k = 0`. -/
noncomputable def historicalMean (n : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ τ ∈ Finset.Icc 1 k, n τ) / (k : ℝ)

/-- Unfolding identity for `historicalMean`. -/
lemma historicalMean_def (n : ℕ → ℝ) (k : ℕ) :
    historicalMean n k = (∑ τ ∈ Finset.Icc 1 k, n τ) / (k : ℝ) := by
  rfl

/-- At `k = 0`, `historicalMean` evaluates to `0`. -/
@[simp]
lemma historicalMean_zero (n : ℕ → ℝ) : historicalMean n 0 = 0 := by
  simp [historicalMean]

/-- At `k = 1`, `historicalMean` equals `n 1`. -/
@[simp]
lemma historicalMean_one (n : ℕ → ℝ) : historicalMean n 1 = n 1 := by
  simp [historicalMean]

/-- Long-horizon Gradient Norm-to-Mean Ratio (GNMR) at step `t` for a 1-indexed sequence of
gradient norms `n : ℕ → ℝ`: defined to be `1` at `t ≤ 1`, and
`n t / historicalMean n (t - 1)` for `t ≥ 2`. -/
noncomputable def gnmr (n : ℕ → ℝ) (t : ℕ) : ℝ :=
  if t ≤ 1 then 1 else n t / historicalMean n (t - 1)

/-- Unfolding identity for `gnmr`. -/
lemma gnmr_def (n : ℕ → ℝ) (t : ℕ) :
    gnmr n t = if t ≤ 1 then 1 else n t / historicalMean n (t - 1) := by
  rfl

/-- At step `t = 1`, `gnmr n 1 = 1`. -/
@[simp]
lemma gnmr_one (n : ℕ → ℝ) : gnmr n 1 = 1 := by
  simp [gnmr]

/-- For `t ≥ 2`, `gnmr n t` equals `n t / historicalMean n (t - 1)`. -/
lemma gnmr_of_two_le (n : ℕ → ℝ) {t : ℕ} (ht : 2 ≤ t) :
    gnmr n t = n t / historicalMean n (t - 1) := by
  rw [gnmr]
  split_ifs with h
  · omega
  · rfl

/-- Short-window $\Delta$-GNMR score at step `t` with window length `δ`, comparing `gnmr n t`
to the average of the previous `δ` values `gnmr n (t - τ)` for `τ = 1, ..., δ`. -/
noncomputable def deltaGnmr (n : ℕ → ℝ) (δ t : ℕ) : ℝ :=
  gnmr n t / ((∑ τ ∈ Finset.Icc 1 δ, gnmr n (t - τ)) / (δ : ℝ))

/-- Unfolding identity for `deltaGnmr`. -/
lemma deltaGnmr_def (n : ℕ → ℝ) (δ t : ℕ) :
    deltaGnmr n δ t = gnmr n t / ((∑ τ ∈ Finset.Icc 1 δ, gnmr n (t - τ)) / (δ : ℝ)) := by
  rfl

/-- Online incremental running-mean update rule:
`A_t = A_{t-1} + (n_t - A_{t-1}) / t`. -/
noncomputable def onlineMeanStep (prevMean currentNorm : ℝ) (t : ℕ) : ℝ :=
  prevMean + (currentNorm - prevMean) / (t : ℝ)

/-- Unfolding identity for `onlineMeanStep`. -/
lemma onlineMeanStep_def (prevMean currentNorm : ℝ) (t : ℕ) :
    onlineMeanStep prevMean currentNorm t = prevMean + (currentNorm - prevMean) / (t : ℝ) := by
  rfl

/-- Online regularized GNMR score with denominator stabilizer `ε`: returns `1` if `t = 1` or
`prevMean = 0`, and `currentNorm / (prevMean + ε)` otherwise. -/
noncomputable def onlineGnmrStep (currentNorm prevMean ε : ℝ) (t : ℕ) : ℝ :=
  if t = 1 ∨ prevMean = 0 then 1 else currentNorm / (prevMean + ε)

/-- Unfolding identity for `onlineGnmrStep`. -/
lemma onlineGnmrStep_def (currentNorm prevMean ε : ℝ) (t : ℕ) :
    onlineGnmrStep currentNorm prevMean ε t =
      if t = 1 ∨ prevMean = 0 then 1 else currentNorm / (prevMean + ε) := by
  rfl

/-- Online regularized $\Delta$-GNMR score for a recent GNMR queue `q`, window length `δ`, current
GNMR score `g`, and denominator stabilizer `ε`: returns `g / (q.sum / δ + ε)` when `q.length = δ`
and `1` otherwise. -/
noncomputable def onlineDeltaGnmrStep (g ε : ℝ) (δ : ℕ) (q : List ℝ) : ℝ :=
  if q.length = δ then g / (q.sum / (δ : ℝ) + ε) else 1

/-- Unfolding identity for `onlineDeltaGnmrStep`. -/
lemma onlineDeltaGnmrStep_def (g ε : ℝ) (δ : ℕ) (q : List ℝ) :
    onlineDeltaGnmrStep g ε δ q =
      if q.length = δ then g / (q.sum / (δ : ℝ) + ε) else 1 := by
  rfl

/-- Multi-step online running-mean trace generated by iterating `onlineMeanStep` from `0` along a
1-indexed sequence of gradient norms `n : ℕ → ℝ`. -/
noncomputable def onlineMeanTrace (n : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => onlineMeanStep (onlineMeanTrace n t) (n (t + 1)) (t + 1)

/-- At step `0`, `onlineMeanTrace` starts at `0`. -/
@[simp]
lemma onlineMeanTrace_zero (n : ℕ → ℝ) : onlineMeanTrace n 0 = 0 := by
  rfl

/-- Successor recurrence for `onlineMeanTrace`. -/
@[simp]
lemma onlineMeanTrace_succ (n : ℕ → ℝ) (t : ℕ) :
    onlineMeanTrace n (t + 1) =
      onlineMeanStep (onlineMeanTrace n t) (n (t + 1)) (t + 1) := by
  rfl

/-- Push `x` onto the recent GNMR queue `q` and retain at most the `δ` most recent values. -/
def onlineQueuePush (δ : ℕ) (q : List ℝ) (x : ℝ) : List ℝ :=
  (x :: q).take δ

/-- Unfolding identity for `onlineQueuePush`. -/
lemma onlineQueuePush_def (δ : ℕ) (q : List ℝ) (x : ℝ) :
    onlineQueuePush δ q x = (x :: q).take δ := by
  rfl

/-- Length of `onlineQueuePush δ q x` equals `min (q.length + 1) δ`. -/
@[simp]
lemma length_onlineQueuePush (δ : ℕ) (q : List ℝ) (x : ℝ) :
    (onlineQueuePush δ q x).length = min (q.length + 1) δ := by
  rw [onlineQueuePush, List.length_take, List.length_cons, Nat.min_comm]

/-- Multi-step bounded queue trace storing up to `δ` most recent `gnmr n` values after `k`
completed steps (`1, ..., k`), generated by iterating `onlineQueuePush δ` from the empty queue. -/
noncomputable def onlineQueueTrace (n : ℕ → ℝ) (δ : ℕ) : ℕ → List ℝ
  | 0 => []
  | k + 1 => onlineQueuePush δ (onlineQueueTrace n δ k) (gnmr n (k + 1))

/-- Before step `1` (`k = 0`), `onlineQueueTrace` is empty. -/
@[simp]
lemma onlineQueueTrace_zero (n : ℕ → ℝ) (δ : ℕ) : onlineQueueTrace n δ 0 = [] := by
  rfl

/-- Successor recurrence for `onlineQueueTrace`. -/
@[simp]
lemma onlineQueueTrace_succ (n : ℕ → ℝ) (δ k : ℕ) :
    onlineQueueTrace n δ (k + 1) =
      onlineQueuePush δ (onlineQueueTrace n δ k) (gnmr n (k + 1)) := by
  rfl

/-- Combined unit risk score `R_{b,t} = max (gnmrVal / α) (deltaVal / β)`. -/
noncomputable def combinedRisk (gnmrVal deltaVal α β : ℝ) : ℝ :=
  max (gnmrVal / α) (deltaVal / β)

/-- Unfolding identity for `combinedRisk`. -/
lemma combinedRisk_def (gnmrVal deltaVal α β : ℝ) :
    combinedRisk gnmrVal deltaVal α β = max (gnmrVal / α) (deltaVal / β) := by
  rfl

end RiskScores

section BudgetedSelection

/-- Candidate recovery pool `{b ∈ B | R b > 1 ∨ lock b > 0}` combining threshold-exceeding units
with currently locked units. -/
noncomputable def candidatePool {ι : Type*} (B : Finset ι) (R : ι → ℝ) (lock : ι → ℕ) :
    Finset ι := by
  classical
  exact B.filter fun b ↦ 1 < R b ∨ 0 < lock b

/-- Membership characterization for `candidatePool`. -/
@[simp]
lemma mem_candidatePool {ι : Type*} {B : Finset ι} {R : ι → ℝ} {lock : ι → ℕ} {b : ι} :
    b ∈ candidatePool B R lock ↔ b ∈ B ∧ (1 < R b ∨ 0 < lock b) := by
  classical
  simp [candidatePool]

/-- 0-indexed rank of `b` within a finite set `C` ordered by decreasing `score : ι → ℝ`
with ties broken by smaller index in the linear order on `ι`. -/
noncomputable def topBudgetRank {ι : Type*} [LinearOrder ι] (C : Finset ι)
    (score : ι → ℝ) (b : ι) : ℕ := by
  classical
  exact (C.filter fun a ↦ score b < score a ∨ (score a = score b ∧ a < b)).card

/-- Unfolding identity for `topBudgetRank`. -/
lemma topBudgetRank_def {ι : Type*} [LinearOrder ι] (C : Finset ι)
    (score : ι → ℝ) (b : ι) :
    topBudgetRank C score b =
      (by classical exact
        (C.filter fun a ↦ score b < score a ∨ (score a = score b ∧ a < b)).card) := by
  rfl

/-- Deterministic top-`k` subset selector on a finite set `C` scored by `score : ι → ℝ`,
retaining elements of `C` whose rank `topBudgetRank C score b` is strictly less than `k`. -/
noncomputable def topBudgetSet {ι : Type*} [LinearOrder ι] (C : Finset ι) (k : ℕ)
    (score : ι → ℝ) : Finset ι :=
  C.filter fun b ↦ topBudgetRank C score b < k

/-- Unfolding identity for `topBudgetSet`. -/
lemma topBudgetSet_def {ι : Type*} [LinearOrder ι] (C : Finset ι) (k : ℕ) (score : ι → ℝ) :
    topBudgetSet C k score = C.filter fun b ↦ topBudgetRank C score b < k := by
  rfl

/-- Membership characterization for `topBudgetSet`. -/
@[simp]
lemma mem_topBudgetSet {ι : Type*} [LinearOrder ι] {C : Finset ι} {k : ℕ}
    {score : ι → ℝ} {b : ι} :
    b ∈ topBudgetSet C k score ↔ b ∈ C ∧ topBudgetRank C score b < k := by
  simp [topBudgetSet]

/-- Lock-counter update rule for a recoverable unit: resets to `Tlock` if the unit is active and
`R > 1`, decrements `lock` by `1` (clamped at `0`) if active with `R ≤ 1`, and resets to `0` when
assigned to the low-cost path. -/
noncomputable def lockUpdate (inActive : Bool) (R : ℝ) (lock Tlock : ℕ) : ℕ := by
  classical
  exact if inActive then (if 1 < R then Tlock else lock - 1) else 0

/-- Lock update when a unit is not in the active recovery set. -/
@[simp]
lemma lockUpdate_false (R : ℝ) (lock Tlock : ℕ) :
    lockUpdate false R lock Tlock = 0 := by
  simp [lockUpdate]

/-- Lock update when a unit is active and exceeds the risk threshold `R > 1`. -/
lemma lockUpdate_true_of_one_lt {R : ℝ} (hR : 1 < R) (lock Tlock : ℕ) :
    lockUpdate true R lock Tlock = Tlock := by
  simp [lockUpdate, hR]

/-- Lock update when a unit is active via lock retention (`R ≤ 1`). -/
lemma lockUpdate_true_of_le_one {R : ℝ} (hR : R ≤ 1) (lock Tlock : ℕ) :
    lockUpdate true R lock Tlock = lock - 1 := by
  simp [lockUpdate, not_lt.mpr hR]

end BudgetedSelection

section PerturbationEnvelope

/-- Recovery gap `ΔE^b(ρ) = eLow b ρ - eRec b ρ` between low-cost and recovery perturbation
envelopes for a recoverable unit `b` at risk level `ρ`. -/
def recoveryGap {ι α : Type*} (eLow eRec : ι → α → ℝ) (b : ι) (ρ : α) : ℝ :=
  eLow b ρ - eRec b ρ

/-- Unfolding identity for `recoveryGap`. -/
lemma recoveryGap_def {ι α : Type*} (eLow eRec : ι → α → ℝ) (b : ι) (ρ : α) :
    recoveryGap eLow eRec b ρ = eLow b ρ - eRec b ρ := by
  rfl

/-- Shared ideal stochastic-gradient term
`loss θ - η * (1 - L * η / 2) * ‖grad θ‖ ^ 2 + (L * η ^ 2 / 2) * σ ^ 2` appearing in the one-step
smoothness upper bound. -/
noncomputable def surrogateIdealTerm {Θ : Type*} [SeminormedAddCommGroup Θ]
    (loss : Θ → ℝ) (grad : Θ → Θ) (L η σ : ℝ) (θ : Θ) : ℝ :=
  loss θ - η * (1 - L * η / 2) * ‖grad θ‖ ^ 2 + (L * η ^ 2 / 2) * σ ^ 2

/-- Unfolding identity for `surrogateIdealTerm`. -/
lemma surrogateIdealTerm_def {Θ : Type*} [SeminormedAddCommGroup Θ]
    (loss : Θ → ℝ) (grad : Θ → Θ) (L η σ : ℝ) (θ : Θ) :
    surrogateIdealTerm loss grad L η σ θ =
      loss θ - η * (1 - L * η / 2) * ‖grad θ‖ ^ 2 + (L * η ^ 2 / 2) * σ ^ 2 := by
  rfl

/-- Path-dependent operator-wise perturbation-envelope penalty summed over recoverable units `B`:
`∑ b ∈ B, ((A : Set ι).indicator (fun b' ↦ eRec b' (ρ b')) b +
(A : Set ι)ᶜ.indicator (fun b' ↦ eLow b' (ρ b')) b)`. -/
noncomputable def surrogatePathPenalty {ι α : Type*} (B A : Finset ι)
    (eLow eRec : ι → α → ℝ) (ρ : ι → α) : ℝ :=
  ∑ b ∈ B, ((A : Set ι).indicator (fun b' ↦ eRec b' (ρ b')) b +
    (A : Set ι)ᶜ.indicator (fun b' ↦ eLow b' (ρ b')) b)

/-- Unfolding identity for `surrogatePathPenalty`. -/
lemma surrogatePathPenalty_def {ι α : Type*} (B A : Finset ι)
    (eLow eRec : ι → α → ℝ) (ρ : ι → α) :
    surrogatePathPenalty B A eLow eRec ρ =
      ∑ b ∈ B, ((A : Set ι).indicator (fun b' ↦ eRec b' (ρ b')) b +
        (A : Set ι)ᶜ.indicator (fun b' ↦ eLow b' (ρ b')) b) := by
  rfl

/-- Surrogate one-step smoothness upper bound `u0 + surrogatePathPenalty B A eLow eRec ρ` for an
active recovery set `A`. -/
noncomputable def surrogateUpperBound {ι α : Type*} (u0 : ℝ) (B A : Finset ι)
    (eLow eRec : ι → α → ℝ) (ρ : ι → α) : ℝ :=
  u0 + surrogatePathPenalty B A eLow eRec ρ

/-- Unfolding identity for `surrogateUpperBound`. -/
lemma surrogateUpperBound_def {ι α : Type*} (u0 : ℝ) (B A : Finset ι)
    (eLow eRec : ι → α → ℝ) (ρ : ι → α) :
    surrogateUpperBound u0 B A eLow eRec ρ =
      u0 + surrogatePathPenalty B A eLow eRec ρ := by
  rfl

/-- Always-low-cost surrogate one-step upper bound `surrogateUpperBound u0 B ∅ eLow eRec ρ` with
empty active recovery set. -/
noncomputable def surrogateAlwaysLow {ι α : Type*} (u0 : ℝ) (B : Finset ι)
    (eLow eRec : ι → α → ℝ) (ρ : ι → α) : ℝ :=
  surrogateUpperBound u0 B ∅ eLow eRec ρ

/-- Unfolding identity for `surrogateAlwaysLow`. -/
lemma surrogateAlwaysLow_def {ι α : Type*} (u0 : ℝ) (B : Finset ι)
    (eLow eRec : ι → α → ℝ) (ρ : ι → α) :
    surrogateAlwaysLow u0 B eLow eRec ρ = u0 + ∑ b ∈ B, eLow b (ρ b) := by
  simp [surrogateAlwaysLow, surrogateUpperBound, surrogatePathPenalty]

/-- Bound-level gain `surrogateAlwaysLow u0 B eLow eRec ρ - surrogateUpperBound u0 B A eLow eRec ρ`
of active recovery set `A` relative to always-low-cost execution. -/
noncomputable def surrogateGain {ι α : Type*} (u0 : ℝ) (B A : Finset ι)
    (eLow eRec : ι → α → ℝ) (ρ : ι → α) : ℝ :=
  surrogateAlwaysLow u0 B eLow eRec ρ - surrogateUpperBound u0 B A eLow eRec ρ

/-- Unfolding identity for `surrogateGain`. -/
lemma surrogateGain_def {ι α : Type*} (u0 : ℝ) (B A : Finset ι)
    (eLow eRec : ι → α → ℝ) (ρ : ι → α) :
    surrogateGain u0 B A eLow eRec ρ =
      surrogateAlwaysLow u0 B eLow eRec ρ - surrogateUpperBound u0 B A eLow eRec ρ := by
  rfl

/-- Bias-plus-second-moment perturbation envelope parameterization
`η * G * μVal + (L * η ^ 2 / 2) * Γ * vVal`. -/
noncomputable def parameterizedEnvelope (η G L Γ μVal vVal : ℝ) : ℝ :=
  η * G * μVal + (L * η ^ 2 / 2) * Γ * vVal

/-- Unfolding identity for `parameterizedEnvelope`. -/
lemma parameterizedEnvelope_def (η G L Γ μVal vVal : ℝ) :
    parameterizedEnvelope η G L Γ μVal vVal =
      η * G * μVal + (L * η ^ 2 / 2) * Γ * vVal := by
  rfl

end PerturbationEnvelope

section MemoryModeling

/-- Additional saved-activation cost `∑ b ∈ A, cost b` summed over the active recovery set `A`. -/
def extraActivationMemory {ι : Type*} (A : Finset ι) (cost : ι → ℝ) : ℝ :=
  ∑ b ∈ A, cost b

/-- Unfolding identity for `extraActivationMemory`. -/
lemma extraActivationMemory_def {ι : Type*} (A : Finset ι) (cost : ι → ℝ) :
    extraActivationMemory A cost = ∑ b ∈ A, cost b := by
  rfl

/-- Per-operator additional saved-activation memory in bytes when promoting from `pLow` to `pHigh`
bits per element over `actElems` activation elements: `((pHigh - pLow) / 8) * actElems`. -/
noncomputable def bitwidthActivationCost (pLow pHigh actElems : ℝ) : ℝ :=
  ((pHigh - pLow) / 8) * actElems

/-- Unfolding identity for `bitwidthActivationCost`. -/
lemma bitwidthActivationCost_def (pLow pHigh actElems : ℝ) :
    bitwidthActivationCost pLow pHigh actElems = ((pHigh - pLow) / 8) * actElems := by
  rfl

end MemoryModeling

end Papers.arxiv_2606_00539
