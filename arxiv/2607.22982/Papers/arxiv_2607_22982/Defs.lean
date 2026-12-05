module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Sajad Khodadadian, "Finite-Time
   Analysis of the Natural Policy Gradient in Finite-Horizon Markov Decision Processes",
   arXiv:2607.22982 (v1), https://arxiv.org/abs/2607.22982v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.Control.TeamControl.FiniteHorizonMDP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Horizon Nonstationary MDPs, Policies, and Backward Dynamic Programming

Core definitions, stagewise unit-reward bounds, policy congruence on active horizons, and backward
dynamic-programming optimality for finite-horizon nonstationary Markov decision processes
(`arXiv:2607.22982v1`).

## Main declarations

- `Papers.arxiv_2607_22982.NonstationaryMDP`, `NonstationaryPolicy`, `HasUnitRewards`,
  `FullSupportPolicy`, `uniformPolicy`: horizon-dependent finite-horizon MDP `(S, A, H, P, R)` on
  `PMF S`, nonstationary randomized policy `ℕ → S → PMF A`, full action support, uniform policy,
  and embedding of stationary `ProbabilityTheory.FiniteHorizonMDP`.
- `Papers.arxiv_2607_22982.NonstationaryMDP.value`, `valueLaw`, `qValue`, `advantage`,
  `value_mem_Icc`, `value_congr`, `qValue_congr`: backward value evaluation, action values,
  `[0, H - h + 1]` bounds, and policy congruence across active stages `1 ≤ j ≤ H`.
- `Papers.arxiv_2607_22982.NonstationaryMDP.optValue`, `IsOptimalPolicy`, `greedyOptimalPolicy`,
  `exists_isOptimalPolicy`: backward dynamic-programming optimal value and optimal policy existence.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.22982v1`):
- Section `sec:prelim` (lines 234–276): MDP setup, `V`, `Q`, `A`, `[0, H - h + 1]` bounds, and
  optimal nonstationary policy $\pi^\star$.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open ProbabilityTheory

namespace ProbabilityTheory

/-- A time-homogeneous finite-horizon Markov decision process. -/
@[ext]
structure FiniteHorizonMDP (S A : Type*) where
  /-- Horizon length. -/
  horizon : ℕ
  /-- Transition kernel. -/
  transition : S → A → PMF S
  /-- Stage reward function. -/
  reward : S → A → ℝ

namespace FiniteHorizonMDP

section RandPolicyValue

variable {S A : Type*} [Fintype S] [Fintype A] (M : FiniteHorizonMDP S A)

/-- Remaining-steps policy value recursion for a stationary finite-horizon MDP. -/
def randPolicyValueRem (π : ℕ → S → PMF A) : ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, s =>
      ∑ a : A, (π (M.horizon - k) s a).toReal * (M.reward s a +
        ∑ s' : S, (M.transition s a s').toReal * randPolicyValueRem π k s')

@[simp]
lemma randPolicyValueRem_zero (π : ℕ → S → PMF A) (s : S) :
    M.randPolicyValueRem π 0 s = 0 := by rfl

@[simp]
lemma randPolicyValueRem_succ (π : ℕ → S → PMF A) (k : ℕ) (s : S) :
    M.randPolicyValueRem π (k + 1) s =
      ∑ a : A, (π (M.horizon - k) s a).toReal * (M.reward s a +
        ∑ s' : S, (M.transition s a s').toReal * M.randPolicyValueRem π k s') := by rfl

/-- Horizon-`h` value function for a stationary finite-horizon MDP. -/
def randPolicyValue (π : ℕ → S → PMF A) (h : ℕ) (s : S) : ℝ :=
  M.randPolicyValueRem π (M.horizon + 1 - h) s

lemma randPolicyValue_def (π : ℕ → S → PMF A) (h : ℕ) (s : S) :
    M.randPolicyValue π h s = M.randPolicyValueRem π (M.horizon + 1 - h) s := by rfl

end RandPolicyValue

end FiniteHorizonMDP

end ProbabilityTheory

namespace Papers.arxiv_2607_22982

/-! ### Finite-Horizon Nonstationary MDP and Policies -/

/-- A horizon-dependent finite-horizon Markov decision process with state and action types `S`, `A`,
horizon length `horizon : ℕ`, transition kernels `transition h s a : PMF S`, and stage rewards
`reward h s a : ℝ`. -/
@[ext]
structure NonstationaryMDP (S A : Type*) where
  /-- Horizon length $H$. -/
  horizon : ℕ
  /-- Transition kernel $P^h(\cdot \mid s, a) \in \Delta(\mathcal{S})$ at stage $h$. -/
  transition : ℕ → S → A → PMF S
  /-- Reward function $R^h(s, a) \in \mathbb{R}$ at stage $h$. -/
  reward : ℕ → S → A → ℝ

/-- Embed a time-homogeneous `ProbabilityTheory.FiniteHorizonMDP S A` as a horizon-dependent
`NonstationaryMDP S A`. -/
def NonstationaryMDP.ofStationary {S A : Type*} (M : FiniteHorizonMDP S A) :
    NonstationaryMDP S A where
  horizon := M.horizon
  transition := fun _ ↦ M.transition
  reward := fun _ ↦ M.reward

@[simp]
lemma NonstationaryMDP.ofStationary_horizon {S A : Type*} (M : FiniteHorizonMDP S A) :
    (NonstationaryMDP.ofStationary M).horizon = M.horizon := by rfl

@[simp]
lemma NonstationaryMDP.ofStationary_transition {S A : Type*} (M : FiniteHorizonMDP S A)
    (h : ℕ) : (NonstationaryMDP.ofStationary M).transition h = M.transition := by rfl

@[simp]
lemma NonstationaryMDP.ofStationary_reward {S A : Type*} (M : FiniteHorizonMDP S A) (h : ℕ) :
    (NonstationaryMDP.ofStationary M).reward h = M.reward := by rfl

/-- Stagewise rewards lie in the unit interval $[0, 1]$ across all horizons $h \in [H]$. -/
def HasUnitRewards {S A : Type*} (M : NonstationaryMDP S A) : Prop :=
  ∀ h, 1 ≤ h → h ≤ M.horizon → ∀ s a, M.reward h s a ∈ Set.Icc 0 1

lemma hasUnitRewards_def {S A : Type*} (M : NonstationaryMDP S A) :
    HasUnitRewards M = (∀ h, 1 ≤ h → h ≤ M.horizon → ∀ s a, M.reward h s a ∈ Set.Icc 0 1) := by
  rfl

@[simp, grind =]
lemma hasUnitRewards_iff {S A : Type*} {M : NonstationaryMDP S A} :
    HasUnitRewards M ↔ ∀ h, 1 ≤ h → h ≤ M.horizon → ∀ s a, M.reward h s a ∈ Set.Icc 0 1 := by
  rfl

/-- A nonstationary Markov randomized policy `π : ℕ → S → PMF A`. -/
abbrev NonstationaryPolicy (S A : Type*) : Type _ := ℕ → S → PMF A

/-- Full-support condition on actions for a policy across stages $h \in [H]$. -/
def FullSupportPolicy {S A : Type*} (H : ℕ) (π : NonstationaryPolicy S A) : Prop :=
  ∀ h, 1 ≤ h → h ≤ H → ∀ s a, 0 < (π h s a).toReal

lemma fullSupportPolicy_def {S A : Type*} (H : ℕ) (π : NonstationaryPolicy S A) :
    FullSupportPolicy H π = (∀ h, 1 ≤ h → h ≤ H → ∀ s a, 0 < (π h s a).toReal) := by
  rfl

@[simp, grind =]
lemma fullSupportPolicy_iff {S A : Type*} {H : ℕ} {π : NonstationaryPolicy S A} :
    FullSupportPolicy H π ↔ ∀ h, 1 ≤ h → h ≤ H → ∀ s a, 0 < (π h s a).toReal := by
  rfl

/-- Positivity helper: a full-support policy assigns nonzero `ℝ≥0∞` mass to every action. -/
lemma FullSupportPolicy.ne_zero {S A : Type*} {H : ℕ} {π : NonstationaryPolicy S A}
    (hπ : FullSupportPolicy H π) {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ H) (s : S) (a : A) :
    π h s a ≠ 0 := by
  have hpos := hπ h hh1 hhH s a
  intro h0
  rw [h0, ENNReal.toReal_zero] at hpos
  exact lt_irrefl _ hpos

/-- Positivity helper: a full-support policy has every action in its support. -/
lemma FullSupportPolicy.mem_support {S A : Type*} {H : ℕ} {π : NonstationaryPolicy S A}
    (hπ : FullSupportPolicy H π) {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ H) (s : S) (a : A) :
    a ∈ (π h s).support :=
  (PMF.mem_support_iff (π h s) a).2 (hπ.ne_zero hh1 hhH s a)

/-- `FullSupportPolicy` depends only on the stages $1 \le h \le H$. -/
lemma FullSupportPolicy.congr {S A : Type*} {H : ℕ} {π₁ π₂ : NonstationaryPolicy S A}
    (hπ₁ : FullSupportPolicy H π₁) (heq : ∀ h, 1 ≤ h → h ≤ H → ∀ s, π₁ h s = π₂ h s) :
    FullSupportPolicy H π₂ := by
  intro h hh1 hhH s a
  rw [← heq h hh1 hhH s]
  exact hπ₁ h hh1 hhH s a

/-- Uniform initial policy $\pi_0^h(\cdot \mid s) = \mathrm{Unif}(\mathcal{A})$ using
`PMF.uniformFintype A`. -/
def uniformPolicy (S A : Type*) [Fintype A] [Nonempty A] : NonstationaryPolicy S A :=
  fun _ _ ↦ PMF.uniformFintype A

lemma uniformPolicy_def (S A : Type*) [Fintype A] [Nonempty A] (h : ℕ) (s : S) :
    uniformPolicy S A h s = PMF.uniformFintype A := by
  rfl

@[simp, grind =]
lemma uniformPolicy_apply {S A : Type*} [Fintype A] [Nonempty A] (h : ℕ) (s : S) (a : A) :
    uniformPolicy S A h s a = (Fintype.card A : ℝ≥0∞)⁻¹ := by
  rw [uniformPolicy_def, PMF.uniformFintype_apply]

@[grind =]
lemma toReal_uniformPolicy_apply {S A : Type*} [Fintype A] [Nonempty A]
    (h : ℕ) (s : S) (a : A) :
    (uniformPolicy S A h s a).toReal = (Fintype.card A : ℝ)⁻¹ := by
  rw [uniformPolicy_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The uniform policy has full action support. -/
theorem fullSupportPolicy_uniformPolicy (S A : Type*) [Fintype A] [Nonempty A] (H : ℕ) :
    FullSupportPolicy H (uniformPolicy S A) := by
  intro _ _ _ s a
  rw [toReal_uniformPolicy_apply]
  exact inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

namespace NonstationaryMDP

/-! ### Backward Value Evaluation and Bounds -/

section ValueDefs

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A)

/-- Remaining-steps policy value recursion `valueRem π k s` when `k` horizons remain before
`M.horizon + 1`. -/
def valueRem (π : NonstationaryPolicy S A) : ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, s =>
      let h := M.horizon - k
      ∑ a : A, (π h s a).toReal * (M.reward h s a +
        ∑ s' : S, (M.transition h s a s').toReal * valueRem π k s')

@[simp, grind =]
lemma valueRem_zero (π : NonstationaryPolicy S A) (s : S) : M.valueRem π 0 s = 0 := by rfl

@[simp, grind =]
lemma valueRem_succ (π : NonstationaryPolicy S A) (k : ℕ) (s : S) :
    M.valueRem π (k + 1) s = ∑ a : A, (π (M.horizon - k) s a).toReal *
      (M.reward (M.horizon - k) s a +
        ∑ s' : S, (M.transition (M.horizon - k) s a s').toReal * M.valueRem π k s') := by
  rfl

/-- Policy congruence for `valueRem`: if two policies agree across active stages $1 \le j \le H$,
then `valueRem` agrees for every remaining-steps count $k \le H$. -/
lemma valueRem_congr {π₁ π₂ : NonstationaryPolicy S A}
    (heq : ∀ j, 1 ≤ j → j ≤ M.horizon → ∀ s, π₁ j s = π₂ j s) {k : ℕ} (hk : k ≤ M.horizon)
    (s : S) :
    M.valueRem π₁ k s = M.valueRem π₂ k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
      have hk0 : k ≤ M.horizon := Nat.le_of_succ_le hk
      have hj1 : 1 ≤ M.horizon - k := by omega
      have hjH : M.horizon - k ≤ M.horizon := Nat.sub_le _ _
      simp only [valueRem_succ, heq (M.horizon - k) hj1 hjH s]
      refine Finset.sum_congr rfl fun a _ ↦ congrArg _ (congrArg _ ?_)
      exact Finset.sum_congr rfl fun s' _ ↦ congrArg _ (ih hk0 s')

/-- Horizon-`h` value function $V^{\pi, h}(s)$ starting from state `s` at horizon `h`, with
$V^{\pi, H+1}(s) = 0$. -/
def value (π : NonstationaryPolicy S A) (h : ℕ) (s : S) : ℝ :=
  M.valueRem π (M.horizon + 1 - h) s

lemma value_def (π : NonstationaryPolicy S A) (h : ℕ) (s : S) :
    M.value π h s = M.valueRem π (M.horizon + 1 - h) s := by rfl

@[simp, grind =]
lemma value_of_gt (π : NonstationaryPolicy S A) {h : ℕ} (hh : M.horizon < h) (s : S) :
    M.value π h s = 0 := by
  have h0 : M.horizon + 1 - h = 0 := by omega
  rw [value_def, h0, valueRem_zero]

@[grind =]
lemma value_terminal (π : NonstationaryPolicy S A) (s : S) :
    M.value π (M.horizon + 1) s = 0 :=
  M.value_of_gt π (Nat.lt_succ_self M.horizon) s

/-- Policy congruence for `value`: for $1 \le h$, `M.value π h s` depends only on `π j` for
$1 \le j \le H$. -/
lemma value_congr {π₁ π₂ : NonstationaryPolicy S A}
    (heq : ∀ j, 1 ≤ j → j ≤ M.horizon → ∀ s, π₁ j s = π₂ j s) {h : ℕ} (hh1 : 1 ≤ h) (s : S) :
    M.value π₁ h s = M.value π₂ h s :=
  M.valueRem_congr heq (by omega) s

/-- Horizon-`h` action-value function
$Q^{\pi, h}(s, a) = R^h(s, a) + \sum_{s' \in \mathcal{S}} P^h(s' \mid s, a) V^{\pi, h+1}(s')$. -/
def qValue (π : NonstationaryPolicy S A) (h : ℕ) (s : S) (a : A) : ℝ :=
  M.reward h s a + ∑ s' : S, (M.transition h s a s').toReal * M.value π (h + 1) s'

lemma qValue_def (π : NonstationaryPolicy S A) (h : ℕ) (s : S) (a : A) :
    M.qValue π h s a =
      M.reward h s a + ∑ s' : S, (M.transition h s a s').toReal * M.value π (h + 1) s' := by
  rfl

/-- Policy congruence for `qValue`: `M.qValue π h s a` depends only on `π j` for
$1 \le j \le H$. -/
lemma qValue_congr {π₁ π₂ : NonstationaryPolicy S A}
    (heq : ∀ j, 1 ≤ j → j ≤ M.horizon → ∀ s, π₁ j s = π₂ j s) (h : ℕ) (s : S) (a : A) :
    M.qValue π₁ h s a = M.qValue π₂ h s a := by
  simp only [qValue_def]
  refine congrArg _ (Finset.sum_congr rfl fun s' _ ↦ ?_)
  rw [M.value_congr heq (by omega) s']

/-- Bellman evaluation equation expressing $V^{\pi, h}(s)$ as $\sum_a \pi^h(a \mid s)
Q^{\pi, h}(s, a)$ for $h \le H$. -/
lemma value_eq_sum_qValue (π : NonstationaryPolicy S A) {h : ℕ} (hh : h ≤ M.horizon) (s : S) :
    M.value π h s = ∑ a : A, (π h s a).toReal * M.qValue π h s a := by
  have hk : M.horizon + 1 - h = (M.horizon - h) + 1 := by omega
  have hr : M.horizon - (M.horizon - h) = h := by omega
  have hk1 : M.horizon + 1 - (h + 1) = M.horizon - h := by omega
  simp only [value_def, qValue_def, hk, valueRem_succ, hr, hk1]

/-- Horizon-`h` advantage function $A^{\pi, h}(s, a) = Q^{\pi, h}(s, a) - V^{\pi, h}(s)$. -/
def advantage (π : NonstationaryPolicy S A) (h : ℕ) (s : S) (a : A) : ℝ :=
  M.qValue π h s a - M.value π h s

lemma advantage_def (π : NonstationaryPolicy S A) (h : ℕ) (s : S) (a : A) :
    M.advantage π h s a = M.qValue π h s a - M.value π h s := by rfl

/-- Policy congruence for `advantage` at horizons $1 \le h$. -/
lemma advantage_congr {π₁ π₂ : NonstationaryPolicy S A}
    (heq : ∀ j, 1 ≤ j → j ≤ M.horizon → ∀ s, π₁ j s = π₂ j s) {h : ℕ} (hh1 : 1 ≤ h)
    (s : S) (a : A) :
    M.advantage π₁ h s a = M.advantage π₂ h s a := by
  rw [advantage_def, advantage_def, M.qValue_congr heq h s a, M.value_congr heq hh1 s]

/-- For every policy `π` and stage $h \le H$, $\sum_a \pi^h(a \mid s) A^{\pi, h}(s, a) = 0$. -/
@[simp]
lemma sum_policy_mul_advantage (π : NonstationaryPolicy S A) {h : ℕ} (hh : h ≤ M.horizon)
    (s : S) :
    ∑ a : A, (π h s a).toReal * M.advantage π h s a = 0 := by
  simp_rw [advantage_def, mul_sub, Finset.sum_sub_distrib, ← value_eq_sum_qValue M π hh s,
    ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, sub_self]

/-- Expected value under policy `π` at horizon `h` with initial state distribution `ρ`,
$V^{\pi, h}(\rho) = \sum_{s \in \mathcal{S}} \rho(s) V^{\pi, h}(s)$. -/
def valueLaw (π : NonstationaryPolicy S A) (h : ℕ) (ρ : PMF S) : ℝ :=
  ∑ s : S, (ρ s).toReal * M.value π h s

lemma valueLaw_def (π : NonstationaryPolicy S A) (h : ℕ) (ρ : PMF S) :
    M.valueLaw π h ρ = ∑ s : S, (ρ s).toReal * M.value π h s := by rfl

@[simp, grind =]
lemma valueLaw_pure (π : NonstationaryPolicy S A) (h : ℕ) (s : S) :
    M.valueLaw π h (PMF.pure s) = M.value π h s := by
  classical
  rw [valueLaw_def]
  simp [PMF.pure_apply, apply_ite ENNReal.toReal]

@[simp]
lemma valueLaw_of_gt (π : NonstationaryPolicy S A) {h : ℕ} (hh : M.horizon < h) (ρ : PMF S) :
    M.valueLaw π h ρ = 0 := by
  simp [valueLaw_def, M.value_of_gt π hh]

/-- Policy congruence for `valueLaw` at horizons $1 \le h$. -/
lemma valueLaw_congr {π₁ π₂ : NonstationaryPolicy S A}
    (heq : ∀ j, 1 ≤ j → j ≤ M.horizon → ∀ s, π₁ j s = π₂ j s) {h : ℕ} (hh1 : 1 ≤ h) (ρ : PMF S) :
    M.valueLaw π₁ h ρ = M.valueLaw π₂ h ρ := by
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [M.value_congr heq hh1 s]

/-- Under unit-interval rewards $R^h(s, a) \in [0, 1]$, every policy satisfies
$0 \le V^{\pi, h}(s) \le H - h + 1$ for $1 \le h \le H + 1$. -/
theorem value_mem_Icc (hR : HasUnitRewards M) (π : NonstationaryPolicy S A) :
    ∀ {h : ℕ}, 1 ≤ h → h ≤ M.horizon + 1 → ∀ s : S,
      0 ≤ M.value π h s ∧ M.value π h s ≤ (M.horizon + 1 - h : ℕ) := by
  have hrem : ∀ k : ℕ, k ≤ M.horizon → ∀ s : S,
      0 ≤ M.valueRem π k s ∧ M.valueRem π k s ≤ k := by
    intro k
    induction k with
    | zero =>
        intro _ s
        simp
    | succ k ih =>
        intro hk s
        have hk0 : k ≤ M.horizon := Nat.le_of_succ_le hk
        have hidx1 : 1 ≤ M.horizon - k := by omega
        have hidxH : M.horizon - k ≤ M.horizon := Nat.sub_le _ _
        have hterm_nn : ∀ a : A, 0 ≤ M.reward (M.horizon - k) s a +
            ∑ s' : S, (M.transition (M.horizon - k) s a s').toReal * M.valueRem π k s' :=
          fun a ↦ add_nonneg (hR _ hidx1 hidxH s a).1
            (Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg (ih hk0 s').1)
        have hterm_le : ∀ a : A, M.reward (M.horizon - k) s a +
            ∑ s' : S, (M.transition (M.horizon - k) s a s').toReal * M.valueRem π k s' ≤
            (k : ℝ) + 1 := fun a ↦ by
          have hr1 := (hR _ hidx1 hidxH s a).2
          have hs' := PMF.sum_toReal_mul_le (M.transition (M.horizon - k) s a) Finset.univ
            (Nat.cast_nonneg k) fun s' _ ↦ (ih hk0 s').2
          linarith
        rw [valueRem_succ]
        refine ⟨Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hterm_nn a), ?_⟩
        simpa [Nat.cast_add, Nat.cast_one] using
          PMF.sum_toReal_mul_le (π (M.horizon - k) s) Finset.univ
            (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) fun a _ ↦ hterm_le a
  intro h hh1 hhH s
  exact hrem (M.horizon + 1 - h) (by omega) s

/-- Convenient real-cast form of the upper bound $V^{\pi, h}(s) \le H - h + 1$ for
$1 \le h \le H$. -/
theorem value_le_horizon_sub_add_one (hR : HasUnitRewards M) (π : NonstationaryPolicy S A)
    {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon) (s : S) :
    M.value π h s ≤ (M.horizon : ℝ) - (h : ℝ) + 1 := by
  have hv := (M.value_mem_Icc hR π hh1 (by omega) s).2
  have hcast : ((M.horizon + 1 - h : ℕ) : ℝ) = (M.horizon : ℝ) - (h : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  linarith

/-- Nonnegativity of `value` under unit rewards for $1 \le h \le H + 1$. -/
theorem value_nonneg (hR : HasUnitRewards M) (π : NonstationaryPolicy S A)
    {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon + 1) (s : S) :
    0 ≤ M.value π h s :=
  (M.value_mem_Icc hR π hh1 hhH s).1

/-- For stationary MDPs, `value` matches `FiniteHorizonMDP.randPolicyValue`. -/
lemma value_ofStationary_eq (M0 : FiniteHorizonMDP S A) (π : NonstationaryPolicy S A)
    (h : ℕ) (s : S) :
    (ofStationary M0).value π h s = M0.randPolicyValue π h s := by
  rw [value_def, FiniteHorizonMDP.randPolicyValue_def, ofStationary_horizon]
  induction M0.horizon + 1 - h generalizing s with
  | zero => simp
  | succ k ih =>
      simp only [valueRem_succ, FiniteHorizonMDP.randPolicyValueRem_succ,
        ofStationary_horizon, ofStationary_reward, ofStationary_transition]
      refine Finset.sum_congr rfl fun a _ ↦ congrArg _ (congrArg _ ?_)
      refine Finset.sum_congr rfl fun s' _ ↦ by rw [ih s']

end ValueDefs

/-! ### Backward Dynamic Programming and Optimal Nonstationary Policy Existence -/

section OptimalityCore

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A)

/-- Optimal policy predicate: $\pi^\star$ maximizes $V^{\pi, h}(s)$ over all policies $\pi$,
every horizon $h \in [H]$, and every state $s \in \mathcal{S}$. -/
def IsOptimalPolicy (πStar : NonstationaryPolicy S A) : Prop :=
  ∀ (π : NonstationaryPolicy S A) (h : ℕ), 1 ≤ h → h ≤ M.horizon → ∀ s : S,
    M.value π h s ≤ M.value πStar h s

lemma isOptimalPolicy_def (πStar : NonstationaryPolicy S A) :
    M.IsOptimalPolicy πStar =
      (∀ (π : NonstationaryPolicy S A) (h : ℕ), 1 ≤ h → h ≤ M.horizon → ∀ s : S,
        M.value π h s ≤ M.value πStar h s) := by rfl

@[simp, grind =]
lemma isOptimalPolicy_iff {πStar : NonstationaryPolicy S A} :
    M.IsOptimalPolicy πStar ↔
      ∀ (π : NonstationaryPolicy S A) (h : ℕ), 1 ≤ h → h ≤ M.horizon → ∀ s : S,
        M.value π h s ≤ M.value πStar h s := by rfl

/-- Expectation under an optimal policy dominates that under any policy for any state
distribution `ρ`. -/
lemma IsOptimalPolicy.valueLaw_le {πStar : NonstationaryPolicy S A}
    (hStar : M.IsOptimalPolicy πStar) (π : NonstationaryPolicy S A) {h : ℕ}
    (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon) (ρ : PMF S) :
    M.valueLaw π h ρ ≤ M.valueLaw πStar h ρ := by
  refine Finset.sum_le_sum fun s _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (hStar π h hh1 hhH s) ENNReal.toReal_nonneg

end OptimalityCore

section OptimalityDP

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (M : NonstationaryMDP S A)

/-- Optimal remaining-steps value function `optValueRem k s` computed by backward induction. -/
def optValueRem : ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, s =>
      Finset.univ.sup' Finset.univ_nonempty fun a : A ↦
        M.reward (M.horizon - k) s a +
          ∑ s' : S, (M.transition (M.horizon - k) s a s').toReal * optValueRem k s'

@[simp, grind =]
lemma optValueRem_zero (s : S) : M.optValueRem 0 s = 0 := by rfl

@[simp, grind =]
lemma optValueRem_succ (k : ℕ) (s : S) :
    M.optValueRem (k + 1) s =
      Finset.univ.sup' Finset.univ_nonempty fun a : A ↦
        M.reward (M.horizon - k) s a +
          ∑ s' : S, (M.transition (M.horizon - k) s a s').toReal * M.optValueRem k s' := by rfl

/-- Optimal value function $V^{\star, h}(s)$ at horizon `h`. -/
def optValue (h : ℕ) (s : S) : ℝ :=
  M.optValueRem (M.horizon + 1 - h) s

lemma optValue_def (h : ℕ) (s : S) :
    M.optValue h s = M.optValueRem (M.horizon + 1 - h) s := by rfl

@[simp, grind =]
lemma optValue_terminal (s : S) : M.optValue (M.horizon + 1) s = 0 := by
  rw [optValue_def, Nat.sub_self, optValueRem_zero]

/-- Every randomized policy value is bounded above by `optValueRem`. -/
lemma valueRem_le_optValueRem (π : NonstationaryPolicy S A) (k : ℕ) (s : S) :
    M.valueRem π k s ≤ M.optValueRem k s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      rw [valueRem_succ, optValueRem_succ]
      set g : A → ℝ := fun a ↦ M.reward (M.horizon - k) s a +
        ∑ s' : S, (M.transition (M.horizon - k) s a s').toReal * M.optValueRem k s'
      calc
        ∑ a : A, (π (M.horizon - k) s a).toReal * (M.reward (M.horizon - k) s a +
            ∑ s' : S, (M.transition (M.horizon - k) s a s').toReal * M.valueRem π k s')
          ≤ ∑ a : A, (π (M.horizon - k) s a).toReal * g a := by
            refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            dsimp only [g]
            gcongr with s'
            exact ih s'
        _ ≤ ∑ a : A, (π (M.horizon - k) s a).toReal *
              Finset.univ.sup' Finset.univ_nonempty g := by
            refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            exact Finset.le_sup' g (Finset.mem_univ a)
        _ = Finset.univ.sup' Finset.univ_nonempty g := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Backward-induction deterministic optimal policy picking a Bellman-maximizing action at
each horizon $h$ and state $s$. -/
def greedyOptimalAction (h : ℕ) (s : S) : A :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : A ↦
    M.reward h s a +
      ∑ s' : S, (M.transition h s a s').toReal * M.optValue (h + 1) s')).choose

/-- Bellman-maximizing property of `greedyOptimalAction`. -/
lemma greedyOptimalAction_spec (h : ℕ) (s : S) :
    M.reward h s (M.greedyOptimalAction h s) +
      ∑ s' : S, (M.transition h s (M.greedyOptimalAction h s) s').toReal *
        M.optValue (h + 1) s' =
      Finset.univ.sup' Finset.univ_nonempty (fun a : A ↦
        M.reward h s a +
          ∑ s' : S, (M.transition h s a s').toReal * M.optValue (h + 1) s') := by
  exact ((Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : A ↦
    M.reward h s a +
      ∑ s' : S, (M.transition h s a s').toReal * M.optValue (h + 1) s')).choose_spec.2).symm

/-- Backward-induction pure policy attaining `optValue` at every horizon $h \le H$. -/
def greedyOptimalPolicy : NonstationaryPolicy S A :=
  fun h s ↦ PMF.pure (M.greedyOptimalAction h s)

/-- `greedyOptimalPolicy` achieves `optValueRem` for every remaining-steps count
`k ≤ M.horizon + 1`. -/
lemma valueRem_greedyOptimalPolicy {k : ℕ} (hk : k ≤ M.horizon + 1) (s : S) :
    M.valueRem M.greedyOptimalPolicy k s = M.optValueRem k s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      have hk' : k ≤ M.horizon + 1 := Nat.le_of_succ_le hk
      have hidx : M.horizon + 1 - ((M.horizon - k) + 1) = k := by omega
      rw [valueRem_succ, optValueRem_succ]
      rw [Finset.sum_eq_single (M.greedyOptimalAction (M.horizon - k) s)
        (fun a _ ha ↦ by simp [greedyOptimalPolicy, PMF.pure_apply, ha])
        (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
      simp only [greedyOptimalPolicy, PMF.pure_apply, ite_true, ENNReal.toReal_one, one_mul]
      have hsum : ∑ s' : S, (M.transition (M.horizon - k) s
          (M.greedyOptimalAction (M.horizon - k) s) s').toReal *
          M.valueRem M.greedyOptimalPolicy k s' =
          ∑ s' : S, (M.transition (M.horizon - k) s
            (M.greedyOptimalAction (M.horizon - k) s) s').toReal *
            M.optValue (M.horizon - k + 1) s' := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [ih hk' s', optValue_def, hidx]
      rw [hsum, M.greedyOptimalAction_spec (M.horizon - k) s]
      refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun a ↦ ?_)
      refine congrArg _ (Finset.sum_congr rfl fun s' _ ↦ ?_)
      rw [optValue_def, hidx]

/-- `greedyOptimalPolicy` is an optimal nonstationary policy. -/
theorem isOptimalPolicy_greedyOptimalPolicy : M.IsOptimalPolicy M.greedyOptimalPolicy := by
  intro π h hh1 hhH s
  rw [value_def, value_def, M.valueRem_greedyOptimalPolicy (by omega) s]
  exact M.valueRem_le_optValueRem π _ s

/-- Any optimal policy attains `optValue` at every horizon $1 \le h \le H$ and state $s$. -/
lemma IsOptimalPolicy.value_eq_optValue {πStar : NonstationaryPolicy S A}
    (hStar : M.IsOptimalPolicy πStar) {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon) (s : S) :
    M.value πStar h s = M.optValue h s := by
  apply le_antisymm
  · rw [value_def, optValue_def]
    exact M.valueRem_le_optValueRem πStar _ s
  · have hle := hStar M.greedyOptimalPolicy h hh1 hhH s
    rwa [value_def, M.valueRem_greedyOptimalPolicy (by omega) s, ← optValue_def] at hle

/-- Backward dynamic programming shows that an optimal nonstationary policy always exists. -/
theorem exists_isOptimalPolicy : ∃ πStar : NonstationaryPolicy S A, M.IsOptimalPolicy πStar :=
  ⟨M.greedyOptimalPolicy, M.isOptimalPolicy_greedyOptimalPolicy⟩

end OptimalityDP

end NonstationaryMDP

end Papers.arxiv_2607_22982

end
