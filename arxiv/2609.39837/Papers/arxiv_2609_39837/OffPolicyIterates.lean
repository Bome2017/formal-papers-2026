module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipei Chen, Wenye Li, Yule Sun, Ke Wei,
   "Fast Regularized Policy Mirror Descent with One-Step TD Updates", arXiv:2609.39837 (v1),
   https://arxiv.org/abs/2609.39837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39837.OffPolicyMarkov

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Off-Policy Stochastic TD–PMD Iterates, Centered Errors, and Critic Boundedness

Definition of Algorithm 2, centered stochastic errors,
trajectory-prefix measurability, integrability, and uniform critic boundedness for Chen, Li,
Sun, and Wei
(`arXiv:2609.39837v1`).

## Main declarations

- Algorithm & iterates: `stochTDInc`, `stochAvgTD`, `stochIterate`, `stochCritic`, `stochPolicy`,
  `stochCritic_succ`, `isPMDStep_stochPolicy`, `isPolicyInteriorDom_stochPolicy`.
- Centered errors: `stochError`, `stochAvgError`, `stochAvgError_eq_sub`,
  `stochCritic_succ_eq_centered`.
- Measurability & integrability: `stochIterate_factors_prefix`, `stochCritic_factors_prefix`,
  `stochPolicy_factors_prefix`, `stochPolicy_succ_factors_prefix`, `stronglyMeasurable_stochCritic`,
  `stronglyMeasurable_stochPolicy_succ_apply`, `integrable_stochCritic`, `integrable_stochTDInc`,
  `integrable_stochAvgTD`, `integrable_stochError`, `integrable_stochAvgError`,
  `stochAvgError_factors_prefix`.
- Bounded critic: `abs_sum_pmf_mul_le`, `abs_regQBellmanOp_le_of_abs_le`, `stochCritic_abs_le`,
  `abs_regQBellmanOp_stochCritic_le`.

## Source correspondence

Corresponds to `off-policy-TD-PMD.tex` and `appendix.tex` §B.1.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_39837

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Stochastic TD--PMD Iterates, Centered Errors, Interiority, and Measurability -/

section StochasticIterates

variable {S A : Type*} [Fintype A] [Nonempty A]

section
variable (r : S → A → ℝ) (h : (A → ℝ) → EReal) (τ γ : ℝ) (B : ℕ → ℕ)

/-- Coordinatewise expected TD increment $\delta_t^k(s, a)$. -/
def stochTDInc (Q : S × A → ℝ) (πNext : S → PMF A) (k t : ℕ) (ω : BehaviorPath A S)
    (sa : S × A) : ℝ := by
  classical
  let s_t := sampleState B k t ω; let a_t := sampleAction B k t ω; let s' := sampleNextState B k t ω
  exact if s_t = sa.1 ∧ a_t = sa.2 then r s_t a_t + γ * ∑ a' : A,
    (πNext s' a').toReal * Q (s', a') - τ * γ * regPolicyVal h πNext s' - Q (s_t, a_t) else 0

lemma stochTDInc_def (Q : S × A → ℝ) (πNext : S → PMF A) (k t : ℕ) (ω : BehaviorPath A S)
    (sa : S × A) : stochTDInc r h τ γ B Q πNext k t ω sa = by
      classical
      exact if sampleState B k t ω = sa.1 ∧ sampleAction B k t ω = sa.2 then
        r (sampleState B k t ω) (sampleAction B k t ω) + γ * ∑ a' : A,
          (πNext (sampleNextState B k t ω) a').toReal * Q (sampleNextState B k t ω, a') -
          τ * γ * regPolicyVal h πNext (sampleNextState B k t ω) -
          Q (sampleState B k t ω, sampleAction B k t ω)
      else 0 := by unfold stochTDInc; rfl

/-- Batch-averaged expected TD increment
$\bar{\delta}_k(s, a) := \sum_{t=0}^{B_k - 1} c_t^k \delta_t^k(s, a)$. -/
def stochAvgTD (c : ℕ → ℕ → ℝ) (Q : S × A → ℝ) (πNext : S → PMF A) (k : ℕ) (ω : BehaviorPath A S)
    (sa : S × A) : ℝ := ∑ t ∈ Finset.range (B k), c k t * stochTDInc r h τ γ B Q πNext k t ω sa

lemma stochAvgTD_def (c : ℕ → ℕ → ℝ) (Q : S × A → ℝ) (πNext : S → PMF A) (k : ℕ)
    (ω : BehaviorPath A S) : stochAvgTD r h τ γ B c Q πNext k ω = fun sa ↦
      ∑ t ∈ Finset.range (B k), c k t * stochTDInc r h τ γ B Q πNext k t ω sa := by
  unfold stochAvgTD; rfl

@[simp, grind =] lemma stochAvgTD_apply (c : ℕ → ℕ → ℝ) (Q : S × A → ℝ) (πNext : S → PMF A)
    (k : ℕ) (ω : BehaviorPath A S) (sa : S × A) : stochAvgTD r h τ γ B c Q πNext k ω sa =
      ∑ t ∈ Finset.range (B k), c k t * stochTDInc r h τ γ B Q πNext k t ω sa := by
  unfold stochAvgTD; rfl
end

/-- Coupled state `(Q_τ^k, π_k)` produced by Algorithm `alg:Expected-Regularized-TD-PMD`. -/
def stochIterate (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal)
    (hh : IsSimplexMirror h) (τ γ : ℝ) (hτ : 0 ≤ τ) (π₀ : S → PMF A) (η : ℝ) (hη : 0 < η)
    (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ) (k : ℕ) (ω : BehaviorPath A S) :
    (S × A → ℝ) × (S → PMF A) :=
  match k with
  | 0 => (0, π₀)
  | k + 1 =>
    let prev := stochIterate P r h hh τ γ hτ π₀ η hη B c α k ω
    let π_next := pmdNextPolicy hh prev.1 hτ hη prev.2
    (fun sa ↦ prev.1 sa + α * stochAvgTD r h τ γ B c prev.1 π_next k ω sa, π_next)

/-- Stochastic critic iterate $Q_\tau^k$. -/
def stochCritic (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal)
    (hh : IsSimplexMirror h) (τ γ : ℝ) (hτ : 0 ≤ τ) (π₀ : S → PMF A) (η : ℝ) (hη : 0 < η)
    (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ) (k : ℕ) (ω : BehaviorPath A S) : S × A → ℝ :=
  (stochIterate P r h hh τ γ hτ π₀ η hη B c α k ω).1

/-- Target policy iterate $\pi_k$. -/
def stochPolicy (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal)
    (hh : IsSimplexMirror h) (τ γ : ℝ) (hτ : 0 ≤ τ) (π₀ : S → PMF A) (η : ℝ) (hη : 0 < η)
    (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ) (k : ℕ) (ω : BehaviorPath A S) : S → PMF A :=
  (stochIterate P r h hh τ γ hτ π₀ η hη B c α k ω).2

section StochIterDefs
variable (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal) (hh : IsSimplexMirror h)
  (τ γ : ℝ) (hτ : 0 ≤ τ) (π₀ : S → PMF A) (η : ℝ) (hη : 0 < η) (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
  (α : ℝ)

lemma stochCritic_def (k : ℕ) (ω : BehaviorPath A S) :
    stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω =
      (stochIterate P r h hh τ γ hτ π₀ η hη B c α k ω).1 := by unfold stochCritic; rfl

lemma stochPolicy_def (k : ℕ) (ω : BehaviorPath A S) :
    stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω =
      (stochIterate P r h hh τ γ hτ π₀ η hη B c α k ω).2 := by unfold stochPolicy; rfl

@[simp, grind =] lemma stochCritic_zero (ω : BehaviorPath A S) :
    stochCritic P r h hh τ γ hτ π₀ η hη B c α 0 ω = 0 := by unfold stochCritic stochIterate; rfl

@[simp, grind =] lemma stochPolicy_zero (ω : BehaviorPath A S) :
    stochPolicy P r h hh τ γ hτ π₀ η hη B c α 0 ω = π₀ := by unfold stochPolicy stochIterate; rfl

@[simp, grind =] lemma stochPolicy_succ (k : ℕ) (ω : BehaviorPath A S) :
    stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω = pmdNextPolicy hh
      (stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω) hτ hη
      (stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω) := by
  rw [stochPolicy_def, stochIterate, ← stochCritic_def, ← stochPolicy_def]

lemma stochCritic_succ (k : ℕ) (ω : BehaviorPath A S) (sa : S × A) :
    stochCritic P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω sa =
      stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω sa + α * stochAvgTD r h τ γ B c
        (stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω)
        (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω) k ω sa := by
  rw [stochCritic_def, stochIterate, ← stochCritic_def, ← stochPolicy_def, ← stochPolicy_succ]

/-- Every policy transition $\pi_k \to \pi_{k+1}$ satisfies the PMD optimality condition. -/
theorem isPMDStep_stochPolicy (k : ℕ) (ω : BehaviorPath A S) (s : S) :
    IsPMDStep h (stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω) τ η
      (stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω)
      (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω) s := by
  rw [stochPolicy_succ]; exact isPMDStep_pmdNextPolicy hh _ hτ hη _ s
end StochIterDefs

/-- Interior-domain preservation along the stochastic PMD
trajectory. -/
theorem isPolicyInteriorDom_stochPolicy {P : S → A → PMF S} {r : S → A → ℝ}
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ γ : ℝ} (hτ : 0 ≤ τ) {π₀ : S → PMF A}
    (hπ₀ : IsPolicyInteriorDom h π₀) {η : ℝ} (hη : 0 < η) (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ)
    (k : ℕ) (ω : BehaviorPath A S) :
    IsPolicyInteriorDom h (stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω) := by
  induction k with
  | zero => simpa only [stochPolicy_zero] using hπ₀
  | succ k ih =>
    exact IsPMDStep.isPolicyInteriorDom hh hτ hη ih
      (isPMDStep_stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω)

section CenteredErrors
variable [Fintype S] [DecidableEq S] [Nonempty S]

section
variable (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
  (r : S → A → ℝ) (h : (A → ℝ) → EReal) (τ γ : ℝ) (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ)
  (π₀ : S → PMF A) {η : ℝ} (hη : 0 < η) (hh : IsSimplexMirror h) (hτ : 0 ≤ τ)

/-- Centered one-sample TD error $\omega_t^k(s, a) := \delta_t^k(s, a) -
\sigma^{\pi_b}(s, a)[\mathcal{F}_\tau^{\pi_{k+1}} Q_\tau^k - Q_\tau^k](s, a)$. -/
def stochError (k t : ℕ) (ω : BehaviorPath A S) (sa : S × A) : ℝ :=
  let Q_k := stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω
  let π_next := stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω
  stochTDInc r h τ γ B Q_k π_next k t ω sa -
    behaviorStatSA P π_b hErg sa * (regQBellmanOp P r h τ γ π_next Q_k sa - Q_k sa)

lemma stochError_def (k t : ℕ) (ω : BehaviorPath A S) (sa : S × A) :
    stochError P π_b hErg r h τ γ B c α π₀ hη hh hτ k t ω sa =
      let Q_k := stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω
      let π_next := stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω
      stochTDInc r h τ γ B Q_k π_next k t ω sa - behaviorStatSA P π_b hErg sa *
        (regQBellmanOp P r h τ γ π_next Q_k sa - Q_k sa) := by unfold stochError; rfl

/-- Batch-averaged centered stochastic error $\bar{\omega}_k(s, a) := \sum_{t=0}^{B_k - 1}
c_t^k \omega_t^k(s, a)$. -/
def stochAvgError (k : ℕ) (ω : BehaviorPath A S) (sa : S × A) : ℝ :=
  ∑ t ∈ Finset.range (B k), c k t * stochError P π_b hErg r h τ γ B c α π₀ hη hh hτ k t ω sa

lemma stochAvgError_def (k : ℕ) (ω : BehaviorPath A S) :
    stochAvgError P π_b hErg r h τ γ B c α π₀ hη hh hτ k ω = fun sa ↦ ∑ t ∈ Finset.range (B k),
      c k t * stochError P π_b hErg r h τ γ B c α π₀ hη hh hτ k t ω sa := by
  unfold stochAvgError; rfl

@[simp, grind =] lemma stochAvgError_apply (k : ℕ) (ω : BehaviorPath A S) (sa : S × A) :
    stochAvgError P π_b hErg r h τ γ B c α π₀ hη hh hτ k ω sa = ∑ t ∈ Finset.range (B k),
      c k t * stochError P π_b hErg r h τ γ B c α π₀ hη hh hτ k t ω sa := by
  unfold stochAvgError; rfl
end

section
variable (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
  (r : S → A → ℝ) (h : (A → ℝ) → EReal) (τ γ : ℝ) {B : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {α : ℝ}
  (hB : IsOffPolicyBatchParams B c α) (π₀ : S → PMF A) {η : ℝ} (hη : 0 < η)
  (hh : IsSimplexMirror h) (hτ : 0 ≤ τ)
include hB

/-- Centered decomposition of `stochAvgError` in terms of `stochAvgTD`. -/
theorem stochAvgError_eq_sub (k : ℕ) (ω : BehaviorPath A S) (sa : S × A) :
    stochAvgError P π_b hErg r h τ γ B c α π₀ hη hh hτ k ω sa =
      stochAvgTD r h τ γ B c (stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω)
          (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω) k ω sa -
        behaviorStatSA P π_b hErg sa *
          (regQBellmanOp P r h τ γ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω)
            (stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω) sa -
            stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω sa) := by
  rw [stochAvgError_apply]; simp_rw [stochError_def, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hB.sum_weights k, one_mul, stochAvgTD_apply]

/-- Centered stochastic critic recursion:
$Q_\tau^{k+1} = Q_\tau^k + \alpha \Sigma_b (\mathcal{F}_\tau^{\pi_{k+1}} Q_\tau^k - Q_\tau^k) +
\alpha \bar{\omega}_k$. -/
theorem stochCritic_succ_eq_centered (k : ℕ) (ω : BehaviorPath A S) (sa : S × A) :
    stochCritic P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω sa =
      stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω sa + α * behaviorStatSA P π_b hErg sa *
        (regQBellmanOp P r h τ γ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω)
          (stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω) sa -
          stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω sa) +
        α * stochAvgError P π_b hErg r h τ γ B c α π₀ hη hh hτ k ω sa := by
  rw [stochCritic_succ, stochAvgError_eq_sub P π_b hErg r h τ γ hB π₀ hη hh hτ k ω sa]; ring
end
end CenteredErrors

section IterateMeasurability

private def stochTDIncPrefix (r : S → A → ℝ) (h : (A → ℝ) → EReal) (τ γ : ℝ) (B : ℕ → ℕ)
    (k t m n : ℕ) (hm : m ≤ n) (ht : batchOffset B k + t + 1 ≤ n)
    (FQ : (Fin (m + 1) → BehaviorStep A S) → S × A → ℝ)
    (Fπ : (Fin (m + 1) → BehaviorStep A S) → S → PMF A)
    (w : Fin (n + 1) → BehaviorStep A S) (sa : S × A) : ℝ := by
  classical
  let w' := prefixLift hm w; let s_t := (w ⟨batchOffset B k + t, by omega⟩).state
  let a_t := (w ⟨batchOffset B k + t + 1, by omega⟩).prevAction.getD (Classical.arbitrary A)
  let s' := (w ⟨batchOffset B k + t + 1, by omega⟩).state
  exact if s_t = sa.1 ∧ a_t = sa.2 then r s_t a_t + γ * ∑ a' : A,
    (Fπ w' s' a').toReal * FQ w' (s', a') - τ * γ * regPolicyVal h (Fπ w') s' -
    FQ w' (s_t, a_t) else 0

private lemma stochTDIncPrefix_eq (r : S → A → ℝ) (h : (A → ℝ) → EReal) (τ γ : ℝ) (B : ℕ → ℕ)
    (k t m n : ℕ) (hm : m ≤ n) (ht : batchOffset B k + t + 1 ≤ n)
    {Q : BehaviorPath A S → S × A → ℝ} {πNext : BehaviorPath A S → S → PMF A}
    {FQ : (Fin (m + 1) → BehaviorStep A S) → S × A → ℝ}
    {Fπ : (Fin (m + 1) → BehaviorStep A S) → S → PMF A}
    (hQ : ∀ ω, Q ω = FQ (pathPrefix m ω)) (hπ : ∀ ω, πNext ω = Fπ (pathPrefix m ω))
    (ω : BehaviorPath A S) : stochTDInc r h τ γ B (Q ω) (πNext ω) k t ω =
      stochTDIncPrefix r h τ γ B k t m n hm ht FQ Fπ (pathPrefix n ω) := by
  ext sa; rw [stochTDInc_def, stochTDIncPrefix, hQ ω, hπ ω]
  split_ifs with h1 h2
  · simp [sampleState_apply, sampleAction_apply, sampleNextState_apply, pathPrefix_apply]
  · exfalso; simp_all [sampleState_apply, sampleAction_apply, pathPrefix_apply]
  · exfalso; simp_all [sampleState_apply, sampleAction_apply, pathPrefix_apply]
  · rfl

section
variable (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal) (hh : IsSimplexMirror h)
  (τ γ : ℝ) (hτ : 0 ≤ τ) (π₀ : S → PMF A) (η : ℝ) (hη : 0 < η) (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
  (α : ℝ)

/-- `stochIterate k` depends only on the finite trajectory prefix up to time `batchOffset B k`. -/
theorem stochIterate_factors_prefix (k : ℕ) :
    ∃ F : (Fin (batchOffset B k + 1) → BehaviorStep A S) → (S × A → ℝ) × (S → PMF A),
      ∀ ω, stochIterate P r h hh τ γ hτ π₀ η hη B c α k ω =
        F (pathPrefix (batchOffset B k) ω) := by
  induction k with
  | zero => exact ⟨fun _ ↦ (0, π₀), fun _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨F, hF⟩ := ih
    have hle := batchOffset_mono B (Nat.le_succ k)
    have hht {t : ℕ} (ht : t < B k) : batchOffset B k + t + 1 ≤ batchOffset B (k + 1) := by
      rw [batchOffset_succ]; omega
    refine ⟨fun w ↦ let prev := F (prefixLift hle w)
      let π' := pmdNextPolicy hh prev.1 hτ hη prev.2
      (fun sa ↦ prev.1 sa + α * ∑ t ∈ Finset.range (B k), if ht : t < B k then c k t *
        stochTDIncPrefix r h τ γ B k t (batchOffset B k) (batchOffset B (k + 1)) hle
          (hht ht) (fun u ↦ (F u).1)
          (fun u ↦ pmdNextPolicy hh (F u).1 hτ hη (F u).2) w sa else 0, π'), fun ω ↦ ?_⟩
    have hprev : F (prefixLift hle (pathPrefix (batchOffset B (k + 1)) ω)) =
        stochIterate P r h hh τ γ hτ π₀ η hη B c α k ω := by
      rw [prefixLift_pathPrefix, hF ω]
    apply Prod.ext
    · ext sa; change stochCritic P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω sa = _
      rw [stochCritic_succ, stochAvgTD_apply]
      have hsum : ∑ t ∈ Finset.range (B k), c k t * stochTDInc r h τ γ B
          (stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω)
          (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω) k t ω sa =
          ∑ t ∈ Finset.range (B k), if ht : t < B k then c k t * stochTDIncPrefix r h τ γ B k t
            (batchOffset B k) (batchOffset B (k + 1)) hle (hht ht) (fun u ↦ (F u).1)
            (fun u ↦ pmdNextPolicy hh (F u).1 hτ hη (F u).2)
            (pathPrefix (batchOffset B (k + 1)) ω) sa else 0 := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_; have ht' := Finset.mem_range.mp ht
        rw [dite_eq_left ht', stochTDIncPrefix_eq r h τ γ B k t _ _ hle (hht ht')
          (Q := stochCritic P r h hh τ γ hτ π₀ η hη B c α k)
          (πNext := stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1))
          (FQ := fun u ↦ (F u).1) (Fπ := fun u ↦ pmdNextPolicy hh (F u).1 hτ hη (F u).2)
          (fun u ↦ by rw [stochCritic_def, hF u])
          (fun u ↦ by rw [stochPolicy_succ, stochCritic_def, stochPolicy_def, hF u]) ω]
      rw [hsum, stochCritic_def, ← hprev]
    · change stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω = _
      rw [stochPolicy_succ, stochCritic_def, stochPolicy_def, ← hprev]

theorem stochCritic_factors_prefix (k : ℕ) :
    ∃ F : (Fin (batchOffset B k + 1) → BehaviorStep A S) → S × A → ℝ,
      ∀ ω, stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω = F (pathPrefix (batchOffset B k) ω) :=
  let ⟨F, hF⟩ := stochIterate_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k
  ⟨fun w ↦ (F w).1, fun ω ↦ by rw [stochCritic_def, hF ω]⟩

theorem stochPolicy_factors_prefix (k : ℕ) :
    ∃ F : (Fin (batchOffset B k + 1) → BehaviorStep A S) → S → PMF A,
      ∀ ω, stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω = F (pathPrefix (batchOffset B k) ω) :=
  let ⟨F, hF⟩ := stochIterate_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k
  ⟨fun w ↦ (F w).2, fun ω ↦ by rw [stochPolicy_def, hF ω]⟩

theorem stochPolicy_succ_factors_prefix (k : ℕ) :
    ∃ F : (Fin (batchOffset B k + 1) → BehaviorStep A S) → S → PMF A, ∀ ω,
      stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω = F (pathPrefix (batchOffset B k) ω) :=
  let ⟨F, hF⟩ := stochIterate_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k
  ⟨fun w ↦ pmdNextPolicy hh (F w).1 hτ hη (F w).2, fun ω ↦ by
    rw [stochPolicy_succ, stochCritic_def, stochPolicy_def, hF ω]⟩
end

section
variable [Finite S] (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal)
  (hh : IsSimplexMirror h) (τ γ : ℝ) (hτ : 0 ≤ τ) (π₀ : S → PMF A) (η : ℝ) (hη : 0 < η)
  (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ)

theorem stronglyMeasurable_stochCritic (k : ℕ) (sa : S × A) :
    StronglyMeasurable[histFiltration A S B k]
      (fun ω ↦ stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω sa) :=
  let ⟨F, hF⟩ := stochCritic_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k
  stronglyMeasurable_histFiltration_of_factors_prefix B k
    ⟨fun w ↦ F w sa, fun ω ↦ congr_fun (hF ω) sa⟩

theorem stronglyMeasurable_stochPolicy_succ_apply (k : ℕ) (s : S) (a : A) :
    StronglyMeasurable[histFiltration A S B k]
      (fun ω ↦ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω s a).toReal) :=
  let ⟨F, hF⟩ := stochPolicy_succ_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k
  stronglyMeasurable_histFiltration_of_factors_prefix B k
    ⟨fun w ↦ (F w s a).toReal, fun ω ↦ by rw [hF ω]⟩
end

section
variable [Finite S] (μ : Measure (BehaviorPath A S)) [IsFiniteMeasure μ] (P : S → A → PMF S)
  (r : S → A → ℝ) (h : (A → ℝ) → EReal) (hh : IsSimplexMirror h) (τ γ : ℝ) (hτ : 0 ≤ τ)
  (π₀ : S → PMF A) (η : ℝ) (hη : 0 < η) (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ)

theorem integrable_stochCritic (k : ℕ) (sa : S × A) :
    Integrable (fun ω ↦ stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω sa) μ :=
  let ⟨F, hF⟩ := stochCritic_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k
  integrable_of_factors_prefix μ (batchOffset B k) ⟨fun w ↦ F w sa, fun ω ↦ congr_fun (hF ω) sa⟩

theorem integrable_stochTDInc (k t : ℕ) (sa : S × A) :
    Integrable (fun ω ↦ stochTDInc r h τ γ B (stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω)
      (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω) k t ω sa) μ :=
  let ⟨FQ, hFQ⟩ := stochCritic_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k
  let ⟨Fπ, hFπ⟩ := stochPolicy_succ_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k
  let n := max (batchOffset B k) (batchOffset B k + t + 1)
  integrable_of_factors_prefix μ n ⟨fun w ↦ stochTDIncPrefix r h τ γ B k t (batchOffset B k) n
    (le_max_left _ _) (le_max_right _ _) FQ Fπ w sa, fun ω ↦ congr_fun
    (stochTDIncPrefix_eq r h τ γ B k t _ n (le_max_left _ _) (le_max_right _ _) hFQ hFπ ω) sa⟩

theorem integrable_stochAvgTD (k : ℕ) (sa : S × A) :
    Integrable (fun ω ↦ stochAvgTD r h τ γ B c (stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω)
      (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω) k ω sa) μ := by
  simp_rw [stochAvgTD_apply]; exact integrable_finsetSum _ fun t _ ↦
    (integrable_stochTDInc μ P r h hh τ γ hτ π₀ η hη B c α k t sa).const_mul (c k t)
end

section
variable [Fintype S] [DecidableEq S] [Nonempty S] (μ : Measure (BehaviorPath A S))
  [IsFiniteMeasure μ] (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
  (r : S → A → ℝ) (h : (A → ℝ) → EReal) (τ γ : ℝ) (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ)
  (π₀ : S → PMF A) {η : ℝ} (hη : 0 < η) (hh : IsSimplexMirror h) (hτ : 0 ≤ τ)

theorem integrable_stochError (k t : ℕ) (sa : S × A) :
    Integrable (fun ω ↦ stochError P π_b hErg r h τ γ B c α π₀ hη hh hτ k t ω sa) μ := by
  simp_rw [stochError_def]
  obtain ⟨FQ, hFQ⟩ := stochCritic_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k
  obtain ⟨Fπ, hFπ⟩ := stochPolicy_succ_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k
  exact (integrable_stochTDInc μ P r h hh τ γ hτ π₀ η hη B c α k t sa).sub
    (integrable_of_factors_prefix μ (batchOffset B k) ⟨fun w ↦ behaviorStatSA P π_b hErg sa *
      (regQBellmanOp P r h τ γ (Fπ w) (FQ w) sa - FQ w sa),
      fun ω ↦ by dsimp only; rw [hFQ ω, hFπ ω]⟩)

theorem integrable_stochAvgError (k : ℕ) (sa : S × A) :
    Integrable (fun ω ↦ stochAvgError P π_b hErg r h τ γ B c α π₀ hη hh hτ k ω sa) μ := by
  simp_rw [stochAvgError_apply]; exact integrable_finsetSum _ fun t _ ↦
    (integrable_stochError μ P π_b hErg r h τ γ B c α π₀ hη hh hτ k t sa).const_mul (c k t)
end

theorem stochAvgError_factors_prefix [Fintype S] [DecidableEq S] [Nonempty S]
    (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b) (r : S → A → ℝ)
    (h : (A → ℝ) → EReal) (τ γ : ℝ) (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ) (π₀ : S → PMF A)
    {η : ℝ} (hη : 0 < η) (hh : IsSimplexMirror h) (hτ : 0 ≤ τ) (k : ℕ) :
    ∃ F : (Fin (batchOffset B (k + 1) + 1) → BehaviorStep A S) → S × A → ℝ, ∀ ω,
      stochAvgError P π_b hErg r h τ γ B c α π₀ hη hh hτ k ω =
        F (pathPrefix (batchOffset B (k + 1)) ω) := by
  have hle := batchOffset_mono B (Nat.le_succ k)
  obtain ⟨FQ, hFQ⟩ := stochCritic_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k
  obtain ⟨Fπ, hFπ⟩ := stochPolicy_succ_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k
  refine ⟨fun w sa ↦ ∑ t ∈ Finset.range (B k), c k t * ((if ht : t < B k then
    stochTDIncPrefix r h τ γ B k t (batchOffset B k) (batchOffset B (k + 1)) hle
      (by rw [batchOffset_succ]; omega) FQ Fπ w sa else 0) - behaviorStatSA P π_b hErg sa *
      (regQBellmanOp P r h τ γ (Fπ (prefixLift hle w)) (FQ (prefixLift hle w)) sa -
        FQ (prefixLift hle w) sa)), fun ω ↦ ?_⟩
  ext sa; rw [stochAvgError_apply]; refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' := Finset.mem_range.mp ht
  rw [stochError_def, dite_eq_left ht']; dsimp only
  rw [stochTDIncPrefix_eq r h τ γ B k t _ _ hle (by rw [batchOffset_succ]; omega) hFQ hFπ ω,
    prefixLift_pathPrefix hle ω, ← hFQ ω, ← hFπ ω]

end IterateMeasurability
end StochasticIterates

/-! ### 2. Bounded Stochastic Critic Iterates (`lem:bounded-stochastic-critic-iterates`) -/

section BoundedCritic

variable {S A : Type*} [Fintype A] [Nonempty A]

lemma abs_sum_pmf_mul_le {ι : Type*} [Fintype ι] (p : PMF ι) (f : ι → ℝ) {C : ℝ}
    (hf : ∀ i, |f i| ≤ C) : |∑ i, (p i).toReal * f i| ≤ C := by
  calc |∑ i, (p i).toReal * f i| ≤ ∑ i, |(p i).toReal * f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (p i).toReal * C := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hf i) ENNReal.toReal_nonneg
    _ = C := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Uniform bound on $\mathcal{F}_\tau^\pi Q$ whenever $\|Q\|_\infty \le
\frac{1 + \tau\gamma H_h}{1 - \gamma}$. -/
theorem abs_regQBellmanOp_le_of_abs_le [Fintype S] {P : S → A → PMF S} {r : S → A → ℝ}
    {h : (A → ℝ) → EReal} (hr : IsNormalizedReward r) (hh : IsSimplexMirror h) {τ γ : ℝ}
    (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) {Q : S × A → ℝ}
    (hQ : ∀ sa : S × A, |Q sa| ≤ (1 + τ * γ * simplexMirrorBound h) / (1 - γ)) (sa : S × A) :
    |regQBellmanOp P r h τ γ π Q sa| ≤ (1 + τ * γ * simplexMirrorBound h) / (1 - γ) := by
  let M : ℝ := (1 + τ * γ * simplexMirrorBound h) / (1 - γ)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁; have hH := hh.mirrorBound_nonneg
  have hcont (s' : S) : |(∑ a' : A, (π s' a').toReal * Q (s', a')) - τ * regPolicyVal h π s'| ≤
      M + τ * simplexMirrorBound h := by
    have hq := abs_sum_pmf_mul_le (π s') (fun a' ↦ Q (s', a')) fun a' ↦ hQ (s', a')
    have hval : |regPolicyVal h π s'| ≤ simplexMirrorBound h := by
      rw [regPolicyVal_apply]; exact hh.abs_toReal_le_mirrorBound (π s').isProbDist_toProbDist
    exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg hτ]; gcongr)
  have hbd := abs_le.mp (abs_sum_pmf_mul_le (P sa.1 sa.2) (fun s' ↦
    (∑ a' : A, (π s' a').toReal * Q (s', a')) - τ * regPolicyVal h π s') hcont)
  have hup : 1 + γ * (M + τ * simplexMirrorBound h) = M := by dsimp only [M]; field_simp; ring
  rw [regQBellmanOp_apply, bellmanActionVal_def]
  exact abs_le.mpr ⟨by linarith [hr.nonneg sa.1 sa.2, mul_le_mul_of_nonneg_left hbd.1 hγ₀],
    by linarith [hr.le_one sa.1 sa.2, mul_le_mul_of_nonneg_left hbd.2 hγ₀]⟩

/-- **Bounded stochastic critic iterates**:
pathwise for every $\omega$, $k \ge 0$, and $(s, a) \in \mathcal{S} \times \mathcal{A}$,
$|Q_\tau^k(s, a)| \le \frac{1 + \tau\gamma H_h}{1 - \gamma}$. -/
theorem stochCritic_abs_le {P : S → A → PMF S} {r : S → A → ℝ} {h : (A → ℝ) → EReal}
    (hr : IsNormalizedReward r) (hh : IsSimplexMirror h) {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π₀ : S → PMF A) {η : ℝ} (hη : 0 < η) {B : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {α : ℝ}
    (hB : IsOffPolicyBatchParams B c α) (k : ℕ) (ω : BehaviorPath A S) (sa : S × A) :
    |stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω sa| ≤
      (1 + τ * γ * simplexMirrorBound h) / (1 - γ) := by
  classical
  let M : ℝ := (1 + τ * γ * simplexMirrorBound h) / (1 - γ)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁; have hH := hh.mirrorBound_nonneg
  have hM₀ : 0 ≤ M := by dsimp only [M]; positivity
  have hM_eq : 1 + γ * M + τ * γ * simplexMirrorBound h = M := by dsimp only [M]; field_simp; ring
  induction k generalizing sa with
  | zero => rw [stochCritic_zero, Pi.zero_apply, abs_zero]; exact hM₀
  | succ k ih =>
    let Q_k := stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω
    let π' := stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω
    let ind : ℕ → ℝ := fun t ↦
      if sampleState B k t ω = sa.1 ∧ sampleAction B k t ω = sa.2 then 1 else 0
    let Y : ℕ → ℝ := fun t ↦ r (sampleState B k t ω) (sampleAction B k t ω) + γ * ∑ a' : A,
      (π' (sampleNextState B k t ω) a').toReal * Q_k (sampleNextState B k t ω, a') -
      τ * γ * regPolicyVal h π' (sampleNextState B k t ω)
    have hY (t : ℕ) : |Y t| ≤ M := by
      have hq := abs_le.mp (abs_sum_pmf_mul_le (π' (sampleNextState B k t ω))
        (fun a' ↦ Q_k (sampleNextState B k t ω, a')) fun a' ↦ ih (sampleNextState B k t ω, a'))
      have hreg := abs_le.mp (show |regPolicyVal h π' (sampleNextState B k t ω)| ≤
          simplexMirrorBound h by
        rw [regPolicyVal_apply]; exact hh.abs_toReal_le_mirrorBound (π' _).isProbDist_toProbDist)
      have hr_bd := (isNormalizedReward_iff.mp hr) (sampleState B k t ω) (sampleAction B k t ω)
      refine abs_le.mpr ⟨?_, ?_⟩ <;> dsimp only [Y] <;>
        nlinarith [mul_le_mul_of_nonneg_left hq.1 hγ₀, mul_le_mul_of_nonneg_left hq.2 hγ₀,
          mul_le_mul_of_nonneg_left hreg.1 (mul_nonneg hτ hγ₀),
          mul_le_mul_of_nonneg_left hreg.2 (mul_nonneg hτ hγ₀), hr_bd.1, hr_bd.2, hM_eq]
    let σ_hat : ℝ := ∑ t ∈ Finset.range (B k), c k t * ind t
    have hind (t : ℕ) : 0 ≤ ind t ∧ ind t ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
    have hσ₀ : 0 ≤ σ_hat := Finset.sum_nonneg fun t ht ↦
      mul_nonneg (hB.weight_nonneg (Finset.mem_range.mp ht)) (hind t).1
    have hσ₁ : σ_hat ≤ 1 := (Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
      (hind t).2 (hB.weight_nonneg (Finset.mem_range.mp ht))).trans_eq (by simp [hB.sum_weights k])
    have hrew : stochCritic P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω sa =
        (1 - α * σ_hat) * Q_k sa + α * ∑ t ∈ Finset.range (B k), c k t * ind t * Y t := by
      rw [stochCritic_succ, stochAvgTD_apply]
      have hterm (t : ℕ) : c k t * stochTDInc r h τ γ B Q_k π' k t ω sa =
          c k t * ind t * Y t - c k t * ind t * Q_k sa := by
        rw [stochTDInc_def]; dsimp only [ind, Y]; split_ifs with hm
        · rw [show (sampleState B k t ω, sampleAction B k t ω) = sa from Prod.ext hm.1 hm.2]; ring
        · ring
      rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    have hcoef₀ : 0 ≤ 1 - α * σ_hat :=
      sub_nonneg.mpr ((mul_le_mul hB.alpha_le_one hσ₁ hσ₀ zero_le_one).trans_eq (one_mul 1))
    have hQ_bd := abs_le.mp (ih sa)
    have hsum_abs : |∑ t ∈ Finset.range (B k), c k t * ind t * Y t| ≤ σ_hat * M :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun t ht ↦ by
        have hw := mul_nonneg (hB.weight_nonneg (Finset.mem_range.mp ht)) (hind t).1
        rw [abs_mul, abs_of_nonneg hw]; exact mul_le_mul_of_nonneg_left (hY t) hw).trans_eq
        (Finset.sum_mul _ _ _).symm
    have hsum := abs_le.mp hsum_abs
    rw [hrew]; refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [mul_le_mul_of_nonneg_left hQ_bd.1 hcoef₀,
      mul_le_mul_of_nonneg_left hQ_bd.2 hcoef₀, mul_le_mul_of_nonneg_left hsum.1 hB.alpha_pos.le,
      mul_le_mul_of_nonneg_left hsum.2 hB.alpha_pos.le]

theorem abs_regQBellmanOp_stochCritic_le [Fintype S] {P : S → A → PMF S} {r : S → A → ℝ}
    {h : (A → ℝ) → EReal} (hr : IsNormalizedReward r) (hh : IsSimplexMirror h) {τ γ : ℝ}
    (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : S → PMF A) {η : ℝ} (hη : 0 < η)
    {B : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {α : ℝ} (hB : IsOffPolicyBatchParams B c α) (k : ℕ)
    (ω : BehaviorPath A S) (sa : S × A) :
    |regQBellmanOp P r h τ γ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω)
        (stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω) sa| ≤
      (1 + τ * γ * simplexMirrorBound h) / (1 - γ) :=
  abs_regQBellmanOp_le_of_abs_le hr hh hτ hγ₀ hγ₁ _
    (stochCritic_abs_le hr hh hτ hγ₀ hγ₁ π₀ hη hB k ω) sa
end BoundedCritic

end Papers.arxiv_2609_39837

end
end
