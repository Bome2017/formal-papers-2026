module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yishay Polatov, Oron Sabag, "Regret-Optimal
   Control for Finite-State Systems", arXiv:2604.23760, https://arxiv.org/abs/2604.23760.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23760.InfiniteHorizon
public import Papers.arxiv_2604_23760.FiniteHorizon

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Unmodified Causal Policies under Action-Dependent Transitions

This module formalizes a concrete two-state, two-action, two-disturbance finite-state system
(`latchMatchingSystem : DistDrivenSystem Bool Bool Bool`) witnessing why the dynamic-programming
value $G_0(s_0)$ (`prefixValueZero` / `finitePrefixZero`) in Theorems 1 and 2 of Polatov and
Sabag (`arXiv:2604.23760`) characterizes optimal regret over delayed-benchmark-tracking causal
policies (`TrackingPolicy` / `FiniteTrackingPolicy`), whereas over unmodified causal policies
(`causalPolicies` / `finiteCausalPolicies`) it can be strictly smaller than
$\mathrm{Reg}_k^\star(s_0)$ and $\mathrm{Reg}_{T,k}^\star(s_0)$ when transitions depend on
actions.

## Main declarations

* `Papers.arxiv_2604_23760.latchMatchingSystem`: two-state latching transition
  $f(s, a, w) = s \wedge a$ with disturbance-matching stage reward
  $r(s, a, w) = \mathbf{1}_{s = w}$.
* `Papers.arxiv_2604_23760.latchMatchingSystem_prefixValueZero_lt_optimalRegret`: strict
  infinite-horizon separation
  $G_0(\mathrm{true}) \le 171 / 100 < 2439 / 1000 \le \mathrm{Reg}_1^\star(\mathrm{true})$
  for $\gamma = 9 / 10$ and $k = 1$.
* `Papers.arxiv_2604_23760.latchMatchingSystem_horizon_bound`,
  `Papers.arxiv_2604_23760.latchMatchingSystem_finitePrefixZero_lt_finiteOptimalRegret`: strict
  finite-horizon separation
  $G_0(\mathrm{true}) \le 2 < 3 \le \mathrm{Reg}_{7,1}^\star(\mathrm{true})$ for $T = 7$ and
  $k = 1$.

## Source correspondence

* Section III (Theorem 1, (17)):
  `latchMatchingSystem_prefixValueZero_lt_optimalRegret`.
* Section III (Theorem 2, (23)):
  `latchMatchingSystem_finitePrefixZero_lt_finiteOptimalRegret`.
-/

public section

namespace Papers.arxiv_2604_23760

/-! ### 1. Two-state latching disturbance-matching system -/

/-- Two-state (`Bool`), two-action (`Bool`), two-disturbance (`Bool`) dynamical system where
playing `false` latches the state permanently at `false` ($f(s, a, w) = s \wedge a$) and matching
the current disturbance yields reward `1` ($r(s, a, w) = \mathbf{1}_{s = w}$). -/
def latchMatchingSystem : DistDrivenSystem Bool Bool Bool where
  step s a _ := s && a
  reward s _ w := if s == w then 1 else 0

@[simp] theorem latchMatchingSystem_step (s a w : Bool) :
    latchMatchingSystem.step s a w = (s && a) := by
  rfl

@[simp] theorem latchMatchingSystem_reward (s a w : Bool) :
    latchMatchingSystem.reward s a w = if s == w then 1 else 0 := by
  rfl

/-- State transitions of `latchMatchingSystem` depend genuinely on the control action. -/
theorem latchMatchingSystem_step_action_dependent :
    latchMatchingSystem.step true false false ≠ latchMatchingSystem.step true true false := by
  decide

private lemma latch_rawStateTraj_zero (aSeq w : ℕ → Bool) :
    latchMatchingSystem.rawStateTraj true aSeq w 0 = true :=
  DistDrivenSystem.rawStateTraj_zero _ _ _ _

private lemma latch_rawStateTraj_one (aSeq w : ℕ → Bool) :
    latchMatchingSystem.rawStateTraj true aSeq w 1 = aSeq 0 := by
  rw [DistDrivenSystem.rawStateTraj_succ, latch_rawStateTraj_zero, latchMatchingSystem_step,
    Bool.true_and]

private lemma latch_rawStateTraj_two (aSeq w : ℕ → Bool) :
    latchMatchingSystem.rawStateTraj true aSeq w 2 = (aSeq 0 && aSeq 1) := by
  rw [DistDrivenSystem.rawStateTraj_succ, latch_rawStateTraj_one, latchMatchingSystem_step]

private lemma latch_rawStateTraj_three (aSeq w : ℕ → Bool) :
    latchMatchingSystem.rawStateTraj true aSeq w 3 = ((aSeq 0 && aSeq 1) && aSeq 2) := by
  rw [DistDrivenSystem.rawStateTraj_succ, latch_rawStateTraj_two, latchMatchingSystem_step]

private lemma latch_rawStateTraj_four (aSeq w : ℕ → Bool) :
    latchMatchingSystem.rawStateTraj true aSeq w 4 =
      (((aSeq 0 && aSeq 1) && aSeq 2) && aSeq 3) := by
  rw [DistDrivenSystem.rawStateTraj_succ, latch_rawStateTraj_three, latchMatchingSystem_step]

private lemma latch_rawStateTraj_anti (aSeq w : ℕ → Bool) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (h₁ : latchMatchingSystem.rawStateTraj true aSeq w t₁ = false) :
    latchMatchingSystem.rawStateTraj true aSeq w t₂ = false := by
  induction h with
  | refl => exact h₁
  | @step m _ ih => simp [DistDrivenSystem.rawStateTraj_succ, ih]

private lemma latch_reward_le_one (s a w : Bool) :
    latchMatchingSystem.reward s a w ≤ 1 := by
  cases s <;> cases w <;> norm_num

private lemma latch_reward_nonneg (s a w : Bool) :
    0 ≤ latchMatchingSystem.reward s a w := by
  cases s <;> cases w <;> norm_num

private lemma latch_reward_sub_le_one (s₁ a₁ s₂ a₂ w : Bool) :
    latchMatchingSystem.reward s₁ a₁ w - latchMatchingSystem.reward s₂ a₂ w ≤ 1 := by
  linarith [latch_reward_le_one s₁ a₁ w, latch_reward_nonneg s₂ a₂ w]

/-! ### 2. Two-step delayed-benchmark-copying tracking policy -/

/-- Delayed-benchmark-tracking policy (`k = 1`) that stays at `true` for `t = 0, 1` and copies
benchmark action $a_{t-2}^{\mathrm{L}}$ for all $t \ge 2$. -/
def latchDelayedTracker : TrackingPolicy 1 Bool Bool Bool where
  actPrefix _ _ _ := true
  actTrack n _ _ uAL :=
    if hn : n = 0 then true else uAL ⟨n - 1, by omega⟩

private lemma latchDelayedTracker_actionSeq_zero (w aL : ℕ → Bool) :
    latchDelayedTracker.actionSeq true w aL 0 = true := by
  rw [TrackingPolicy.actionSeq_lt _ _ _ _ (Nat.zero_lt_one)]; rfl

private lemma latchDelayedTracker_actionSeq_one (w aL : ℕ → Bool) :
    latchDelayedTracker.actionSeq true w aL 1 = true := by
  change latchDelayedTracker.actionSeq true w aL (1 + 0) = true
  rw [TrackingPolicy.actionSeq_add]; rfl

private lemma latchDelayedTracker_actionSeq_add_two (w aL : ℕ → Bool) (m : ℕ) :
    latchDelayedTracker.actionSeq true w aL (m + 2) = aL m := by
  have heq : m + 2 = 1 + (m + 1) := by omega
  rw [heq, TrackingPolicy.actionSeq_add]
  dsimp only [latchDelayedTracker]
  simp

private lemma latchDelayedTracker_stateTraj_eq (w aL : ℕ → Bool) (m : ℕ) :
    latchMatchingSystem.rawStateTraj true (latchDelayedTracker.actionSeq true w aL) w (m + 3) =
      latchMatchingSystem.rawStateTraj true aL w (m + 1) := by
  induction m with
  | zero =>
    rw [latch_rawStateTraj_three, latch_rawStateTraj_one,
      latchDelayedTracker_actionSeq_zero, latchDelayedTracker_actionSeq_one,
      latchDelayedTracker_actionSeq_add_two, Bool.true_and, Bool.true_and]
  | succ m ih =>
    have hsucc : m + 1 + 3 = (m + 3) + 1 := by omega
    rw [hsucc, DistDrivenSystem.rawStateTraj_succ, ih,
      show m + 3 = (m + 1) + 2 by omega, latchDelayedTracker_actionSeq_add_two]
    symm
    rw [DistDrivenSystem.rawStateTraj_succ, latchMatchingSystem_step, latchMatchingSystem_step]

private lemma latchDelayedTracker_state_eq_of_true (w aL : ℕ → Bool) {t : ℕ}
    (ht : latchMatchingSystem.rawStateTraj true aL w t = true) :
    latchMatchingSystem.rawStateTraj true (latchDelayedTracker.actionSeq true w aL) w t = true := by
  rcases t with _ | _ | _ | m
  · exact latch_rawStateTraj_zero _ _
  · rw [latch_rawStateTraj_one, latchDelayedTracker_actionSeq_zero]
  · rw [latch_rawStateTraj_two, latchDelayedTracker_actionSeq_zero,
      latchDelayedTracker_actionSeq_one, Bool.true_and]
  · rw [latchDelayedTracker_stateTraj_eq]
    by_contra hne
    have hfalse : latchMatchingSystem.rawStateTraj true aL w (m + 1) = false := by
      cases h : latchMatchingSystem.rawStateTraj true aL w (m + 1) <;> simp_all
    have hfalse3 := latch_rawStateTraj_anti aL w (by omega : m + 1 ≤ m + 3) hfalse
    rw [ht] at hfalse3
    cases hfalse3

private lemma latchDelayedTracker_stageReward_eq_of_true (w aL : ℕ → Bool) {t : ℕ}
    (ht : latchMatchingSystem.rawStateTraj true aL w t = true) :
    latchMatchingSystem.rawStageReward true aL w t -
      latchMatchingSystem.rawStageReward true (latchDelayedTracker.actionSeq true w aL) w t =
        0 := by
  rw [DistDrivenSystem.rawStageReward_def, DistDrivenSystem.rawStageReward_def, ht,
    latchDelayedTracker_state_eq_of_true w aL ht]
  simp

private lemma latchDelayedTracker_stageReward_eq_of_prev_false (w aL : ℕ → Bool) (m : ℕ)
    (hm : latchMatchingSystem.rawStateTraj true aL w (m + 1) = false) :
    latchMatchingSystem.rawStageReward true aL w (m + 3) -
      latchMatchingSystem.rawStageReward true (latchDelayedTracker.actionSeq true w aL) w
        (m + 3) = 0 := by
  rw [DistDrivenSystem.rawStageReward_def, DistDrivenSystem.rawStageReward_def,
    latchDelayedTracker_stateTraj_eq, hm,
    latch_rawStateTraj_anti aL w (by omega : m + 1 ≤ m + 3) hm]
  simp

private lemma latchDelayedTracker_stage_diff_le_two (w aL : ℕ → Bool) :
    ∃ t₁ t₂ : ℕ, 1 ≤ t₁ ∧ t₁ < t₂ ∧
      ∀ n : ℕ, n ≠ t₁ → n ≠ t₂ →
        latchMatchingSystem.rawStageReward true aL w n -
          latchMatchingSystem.rawStageReward true (latchDelayedTracker.actionSeq true w aL) w n =
            0 := by
  by_cases hall : ∀ n : ℕ, latchMatchingSystem.rawStateTraj true aL w n = true
  · refine ⟨1, 2, le_refl 1, by omega, fun n _ _ ↦ ?_⟩
    exact latchDelayedTracker_stageReward_eq_of_true w aL (hall n)
  · push Not at hall
    let m := Nat.find hall
    have hm_spec : latchMatchingSystem.rawStateTraj true aL w m ≠ true := Nat.find_spec hall
    have hm_false : latchMatchingSystem.rawStateTraj true aL w m = false := by
      cases h : latchMatchingSystem.rawStateTraj true aL w m with
      | false => rfl
      | true => exact False.elim (hm_spec h)
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm1
      · exfalso
        have h0 : latchMatchingSystem.rawStateTraj true aL w 0 = true :=
          latch_rawStateTraj_zero _ _
        rw [hm0, h0] at hm_false
        cases hm_false
      · exact hm1
    refine ⟨m, m + 1, hm_pos, by omega, fun n hn1 hn2 ↦ ?_⟩
    by_cases hlt : n < m
    · have htrue : latchMatchingSystem.rawStateTraj true aL w n = true := by
        by_contra hne
        exact Nat.find_min hall hlt hne
      exact latchDelayedTracker_stageReward_eq_of_true w aL htrue
    · have hge : m + 2 ≤ n := by omega
      obtain ⟨j, rfl⟩ : ∃ j, n = (m - 1 + j) + 3 := ⟨n - (m + 2), by omega⟩
      have hprev : latchMatchingSystem.rawStateTraj true aL w (m - 1 + j + 1) = false :=
        latch_rawStateTraj_anti aL w (by omega : m ≤ m - 1 + j + 1) hm_false
      exact latchDelayedTracker_stageReward_eq_of_prev_false w aL (m - 1 + j) hprev

/-! ### 3. Infinite-horizon strict separation (`γ = 9 / 10`, `k = 1`) -/

/-- Bounds $0 \le 9 / 10 < 1$ for the discount factor $\gamma = 9 / 10$. -/
lemma latchMatchingSystem_gamma_bounds :
    (0 : ℝ) ≤ 9 / 10 ∧ (9 / 10 : ℝ) < 1 := by
  constructor <;> norm_num

/-- Upper bound $G_0(\mathrm{true}) \le 171 / 100$ on `latchMatchingSystem` for $\gamma = 9 / 10$
and $k = 1$. -/
theorem latchMatchingSystem_prefixValueZero_le :
    latchMatchingSystem.prefixValueZero 1 (9 / 10)
        latchMatchingSystem_gamma_bounds.1 latchMatchingSystem_gamma_bounds.2 true ≤ 171 / 100 := by
  have hγ₀ : (0 : ℝ) ≤ 9 / 10 := latchMatchingSystem_gamma_bounds.1
  have hγ₁ : (9 / 10 : ℝ) < 1 := latchMatchingSystem_gamma_bounds.2
  have hγabs : |(9 / 10 : ℝ)| < 1 := by rw [abs_of_nonneg hγ₀]; exact hγ₁
  rw [← latchMatchingSystem.optimalTrackingRegret_eq_prefixValueZero 1 hγ₀ hγ₁ true,
    DistDrivenSystem.optimalTrackingRegret_def]
  refine (csInf_le (latchMatchingSystem.bddBelow_range_trackingWorstLookaheadRegret
    hγabs 1 true) ⟨latchDelayedTracker, rfl⟩).trans ?_
  dsimp only
  rw [latchMatchingSystem.trackingWorstLookaheadRegret_eq_hindsight hγabs true]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨w, aL⟩, rfl⟩
  dsimp only
  let aC := latchDelayedTracker.actionSeq true w aL
  have hsumL := latchMatchingSystem.summable_discounted_rawStageReward hγabs true aL w
  have hsumC := latchMatchingSystem.summable_discounted_rawStageReward hγabs true aC w
  obtain ⟨t₁, t₂, ht₁, ht₁₂, hzero⟩ := latchDelayedTracker_stage_diff_le_two w aL
  rw [DistDrivenSystem.rawDiscountedReturn_def, DistDrivenSystem.rawDiscountedReturn_def,
    ← hsumL.tsum_sub hsumC, ← (hsumL.sub hsumC).sum_add_tsum_nat_add (t₂ + 1)]
  have htail :
      (∑' n : ℕ, ((9 / 10 : ℝ) ^ (n + (t₂ + 1)) *
          latchMatchingSystem.rawStageReward true aL w (n + (t₂ + 1)) -
        (9 / 10 : ℝ) ^ (n + (t₂ + 1)) *
          latchMatchingSystem.rawStageReward true aC w (n + (t₂ + 1)))) = 0 := by
    have hterm : ∀ n : ℕ,
        (9 / 10 : ℝ) ^ (n + (t₂ + 1)) *
          latchMatchingSystem.rawStageReward true aL w (n + (t₂ + 1)) -
        (9 / 10 : ℝ) ^ (n + (t₂ + 1)) *
          latchMatchingSystem.rawStageReward true aC w (n + (t₂ + 1)) = 0 := by
      intro n
      rw [← mul_sub, hzero (n + (t₂ + 1)) (by omega) (by omega), mul_zero]
    simp [hterm]
  let f : ℕ → ℝ := fun i ↦
    (9 / 10 : ℝ) ^ i * latchMatchingSystem.rawStageReward true aL w i -
      (9 / 10 : ℝ) ^ i * latchMatchingSystem.rawStageReward true aC w i
  let g : ℕ → ℝ := fun i ↦
    if i = t₁ ∨ i = t₂ then (9 / 10 : ℝ) ^ i else 0
  have hfg : ∀ i ∈ Finset.range (t₂ + 1), f i ≤ g i := by
    intro i _
    by_cases hi : i = t₁ ∨ i = t₂
    · simp only [f, g, hi, ↓reduceIte, ← mul_sub]
      rw [DistDrivenSystem.rawStageReward_def, DistDrivenSystem.rawStageReward_def]
      exact mul_le_of_le_one_right (pow_nonneg hγ₀ i) (latch_reward_sub_le_one _ _ _ _ _)
    · push Not at hi
      have hz := hzero i hi.1 hi.2
      simp only [f, g, hi.1, hi.2, or_self, ↓reduceIte, ← mul_sub]
      rw [hz, mul_zero]
  have hsum_g : (∑ i ∈ Finset.range (t₂ + 1), g i) =
      (9 / 10 : ℝ) ^ t₁ + (9 / 10 : ℝ) ^ t₂ := by
    have h1 : t₁ ∈ Finset.range (t₂ + 1) := Finset.mem_range.mpr (by omega)
    have h2 : t₂ ∈ Finset.range (t₂ + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h1]
    have h2' : t₂ ∈ (Finset.range (t₂ + 1)).erase t₁ :=
      Finset.mem_erase.mpr ⟨by omega, h2⟩
    rw [← Finset.add_sum_erase _ _ h2']
    have hrest :
        (∑ i ∈ ((Finset.range (t₂ + 1)).erase t₁).erase t₂, g i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi2 := (Finset.mem_erase.mp hi).1
      have hi1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [g, hi1, hi2]
    simp [g, hrest]
  have hp1 : (9 / 10 : ℝ) ^ t₁ ≤ (9 / 10 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one hγ₀ (by norm_num) ht₁
  have hp2 : (9 / 10 : ℝ) ^ t₂ ≤ (9 / 10 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one hγ₀ (by norm_num) (by omega : 2 ≤ t₂)
  have hhead : (∑ i ∈ Finset.range (t₂ + 1), f i) ≤ 171 / 100 := by
    have hle := Finset.sum_le_sum hfg
    rw [hsum_g] at hle
    linarith [show (9 / 10 : ℝ) ^ 1 + (9 / 10 : ℝ) ^ 2 = 171 / 100 by norm_num]
  change (∑ i ∈ Finset.range (t₂ + 1), f i) +
    (∑' n : ℕ, ((9 / 10 : ℝ) ^ (n + (t₂ + 1)) *
        latchMatchingSystem.rawStageReward true aL w (n + (t₂ + 1)) -
      (9 / 10 : ℝ) ^ (n + (t₂ + 1)) *
        latchMatchingSystem.rawStageReward true aC w (n + (t₂ + 1)))) ≤ 171 / 100
  rw [htail, add_zero]
  exact hhead

private lemma latch_discountedReturn_all_true :
    latchMatchingSystem.rawDiscountedReturn (9 / 10) true
      (fun _ ↦ true) (fun _ ↦ true) = 10 := by
  have hγ₀ : (0 : ℝ) ≤ 9 / 10 := by norm_num
  have hγ₁ : (9 / 10 : ℝ) < 1 := by norm_num
  have htraj : ∀ t : ℕ,
      latchMatchingSystem.rawStateTraj true (fun _ ↦ true) (fun _ ↦ true) t = true := by
    intro t; induction t with
    | zero => exact latch_rawStateTraj_zero _ _
    | succ t ih => simp [DistDrivenSystem.rawStateTraj_succ, ih]
  have hrew : ∀ t : ℕ,
      latchMatchingSystem.rawStageReward true (fun _ ↦ true) (fun _ ↦ true) t = 1 := by
    intro t; simp [DistDrivenSystem.rawStageReward_def, htraj t]
  rw [DistDrivenSystem.rawDiscountedReturn_def]
  simp_rw [hrew, mul_one]
  rw [tsum_geometric_of_lt_one hγ₀ hγ₁]
  norm_num

private lemma latch_discountedReturn_drop_seq :
    latchMatchingSystem.rawDiscountedReturn (9 / 10) true
      (fun _ ↦ false) (fun t ↦ t == 0) = 10 := by
  have hγ₀ : (0 : ℝ) ≤ 9 / 10 := by norm_num
  have hγ₁ : (9 / 10 : ℝ) < 1 := by norm_num
  have htraj : ∀ t : ℕ,
      latchMatchingSystem.rawStateTraj true (fun _ ↦ false) (fun t ↦ t == 0) t = (t == 0) := by
    intro t; cases t with
    | zero => exact latch_rawStateTraj_zero _ _
    | succ t => simp [DistDrivenSystem.rawStateTraj_succ]
  have hrew : ∀ t : ℕ,
      latchMatchingSystem.rawStageReward true (fun _ ↦ false) (fun t ↦ t == 0) t = 1 := by
    intro t; rw [DistDrivenSystem.rawStageReward_def, htraj t]; cases t <;> simp
  rw [DistDrivenSystem.rawDiscountedReturn_def]
  simp_rw [hrew, mul_one]
  rw [tsum_geometric_of_lt_one hγ₀ hγ₁]
  norm_num

private lemma latch_discountedReturn_flip_seq :
    latchMatchingSystem.rawDiscountedReturn (9 / 10) true
      (fun _ ↦ true) (fun t ↦ t != 1) = 91 / 10 := by
  have hγ₀ : (0 : ℝ) ≤ 9 / 10 := by norm_num
  have hγ₁ : (9 / 10 : ℝ) < 1 := by norm_num
  have hγabs : |(9 / 10 : ℝ)| < 1 := by rw [abs_of_nonneg hγ₀]; exact hγ₁
  have hsum := latchMatchingSystem.summable_discounted_rawStageReward
    hγabs true (fun _ ↦ true) (fun t ↦ t != 1)
  have htr : ∀ n : ℕ, latchMatchingSystem.rawStateTraj true
      (fun _ ↦ true) (fun t ↦ t != 1) n = true := by
    intro n; induction n with
    | zero => exact latch_rawStateTraj_zero _ _
    | succ n ih => rw [DistDrivenSystem.rawStateTraj_succ, ih]; rfl
  rw [DistDrivenSystem.rawDiscountedReturn_def, ← hsum.sum_add_tsum_nat_add 2]
  have hhead :
      (∑ i ∈ Finset.range 2, (9 / 10 : ℝ) ^ i *
        latchMatchingSystem.rawStageReward true (fun _ ↦ true) (fun t ↦ t != 1) i) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one,
      DistDrivenSystem.rawStageReward_def, DistDrivenSystem.rawStageReward_def,
      htr 0, htr 1]
    norm_num
  have htail :
      (∑' n : ℕ, (9 / 10 : ℝ) ^ (n + 2) *
        latchMatchingSystem.rawStageReward true (fun _ ↦ true) (fun t ↦ t != 1) (n + 2)) =
      81 / 10 := by
    have hterm : ∀ n : ℕ,
        (9 / 10 : ℝ) ^ (n + 2) *
          latchMatchingSystem.rawStageReward true (fun _ ↦ true) (fun t ↦ t != 1) (n + 2) =
        (9 / 10 : ℝ) ^ 2 * (9 / 10 : ℝ) ^ n := by
      intro n
      rw [DistDrivenSystem.rawStageReward_def, htr (n + 2)]
      have hne : ((n + 2) != 1) = true := by simp
      simp [hne, pow_add, mul_comm]
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hγ₀ hγ₁]
    norm_num
  linarith

/-- Lower bound $\mathrm{Reg}_1^\star(\mathrm{true}) \ge 2439 / 1000$ over unmodified causal
policies `causalPolicies` on `latchMatchingSystem` for $\gamma = 9 / 10$. -/
theorem latchMatchingSystem_optimalRegret_ge :
    (2439 / 1000 : ℝ) ≤ latchMatchingSystem.optimalRegret (9 / 10) 1 true := by
  have hγ₀ : (0 : ℝ) ≤ 9 / 10 := by norm_num
  have hγ₁ : (9 / 10 : ℝ) < 1 := by norm_num
  have hγabs : |(9 / 10 : ℝ)| < 1 := by rw [abs_of_nonneg hγ₀]; exact hγ₁
  rw [DistDrivenSystem.optimalRegret_def]
  refine le_csInf ((causalPolicies_nonempty (S := Bool) (A := Bool) (W := Bool)).image _) ?_
  rintro _ ⟨πC, hπC, rfl⟩
  dsimp only
  rw [mem_causalPolicies, isLookaheadPolicy_def] at hπC
  rw [latchMatchingSystem.worstLookaheadRegret_eq_hindsight hγabs 1 true πC]
  let wTrue : ℕ → Bool := fun _ ↦ true
  let aC := fun t : ℕ ↦ πC.act t true wTrue
  by_cases ha0 : aC 0 = true
  · let wDrop : ℕ → Bool := fun t ↦ t == 0
    let aCDrop := fun t : ℕ ↦ πC.act t true wDrop
    have ha0' : aCDrop 0 = true := by
      have hc := hπC 0 true wDrop wTrue fun i hi ↦ by omega
      simpa [aCDrop, aC, ha0] using hc
    by_cases ha1 : aCDrop 1 = true
    · by_cases ha2 : aCDrop 2 = true
      · have hs1 : latchMatchingSystem.rawStateTraj true aCDrop wDrop 1 = true := by
          rw [latch_rawStateTraj_one, ha0']
        have hs2 : latchMatchingSystem.rawStateTraj true aCDrop wDrop 2 = true := by
          rw [latch_rawStateTraj_two, ha0', ha1]; rfl
        have hs3 : latchMatchingSystem.rawStateTraj true aCDrop wDrop 3 = true := by
          rw [latch_rawStateTraj_three, ha0', ha1, ha2]; rfl
        have hr1 : latchMatchingSystem.rawStageReward true aCDrop wDrop 1 = 0 := by
          rw [DistDrivenSystem.rawStageReward_def, hs1]; rfl
        have hr2 : latchMatchingSystem.rawStageReward true aCDrop wDrop 2 = 0 := by
          rw [DistDrivenSystem.rawStageReward_def, hs2]; rfl
        have hr3 : latchMatchingSystem.rawStageReward true aCDrop wDrop 3 = 0 := by
          rw [DistDrivenSystem.rawStageReward_def, hs3]; rfl
        have hsumC := latchMatchingSystem.summable_discounted_rawStageReward hγabs true aCDrop wDrop
        have hC_le : latchMatchingSystem.discountedReturn (9 / 10) true πC wDrop ≤ 7561 / 1000 := by
          rw [DistDrivenSystem.discountedReturn_eq_rawDiscountedReturn,
            DistDrivenSystem.rawDiscountedReturn_def, ← hsumC.sum_add_tsum_nat_add 4]
          have htail :
              (∑' n : ℕ, (9 / 10 : ℝ) ^ (n + 4) *
                latchMatchingSystem.rawStageReward true aCDrop wDrop (n + 4)) ≤
              ∑' n : ℕ, (9 / 10 : ℝ) ^ (n + 4) * 1 := by
            refine ((summable_nat_add_iff 4).mpr hsumC).tsum_le_tsum (fun n ↦ ?_) ?_
            · rw [DistDrivenSystem.rawStageReward_def]
              exact mul_le_mul_of_nonneg_left (latch_reward_le_one _ _ _) (pow_nonneg hγ₀ _)
            · simpa using (summable_nat_add_iff 4).mpr (summable_geometric_of_lt_one hγ₀ hγ₁)
          have hgeom : (∑' n : ℕ, (9 / 10 : ℝ) ^ (n + 4) * 1) = 6561 / 1000 := by
            simp_rw [mul_one, pow_add]
            rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁]
            norm_num
          have hhead :
              (∑ i ∈ Finset.range 4, (9 / 10 : ℝ) ^ i *
                latchMatchingSystem.rawStageReward true aCDrop wDrop i) ≤ 1 := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_one, hr1, hr2, hr3]
            have hr0 : latchMatchingSystem.rawStageReward true aCDrop wDrop 0 ≤ 1 := by
              rw [DistDrivenSystem.rawStageReward_def]; exact latch_reward_le_one _ _ _
            linarith
          linarith
        have hdiff :
            (2439 / 1000 : ℝ) ≤
              latchMatchingSystem.rawDiscountedReturn (9 / 10) true (fun _ ↦ false) wDrop -
                latchMatchingSystem.discountedReturn (9 / 10) true πC wDrop := by
          rw [latch_discountedReturn_drop_seq]; linarith
        exact hdiff.trans
          (le_csSup (latchMatchingSystem.bddAbove_range_hindsight hγabs true πC)
            ⟨(wDrop, fun _ ↦ false), rfl⟩)
      · let wFlip : ℕ → Bool := fun t ↦ t != 1
        let aCFlip := fun t : ℕ ↦ πC.act t true wFlip
        have ha0F : aCFlip 0 = true := by
          have hc := hπC 0 true wFlip wDrop fun i hi ↦ by omega
          simpa [aCFlip, aCDrop, ha0'] using hc
        have ha1F : aCFlip 1 = true := by
          have hc := hπC 1 true wFlip wDrop fun i hi ↦ by
            have hi0 : i = 0 := by omega
            subst hi0; rfl
          simpa [aCFlip, aCDrop, ha1] using hc
        have ha2F : aCFlip 2 = false := by
          have hc := hπC 2 true wFlip wDrop fun i hi ↦ by
            have hlt : i < 2 := hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hi1 | rfl
            · have hi0 : i = 0 := by omega
              subst hi0; rfl
            · rfl
          simpa [aCFlip, aCDrop, ha2] using hc
        have hs3 : latchMatchingSystem.rawStateTraj true aCFlip wFlip 3 = false := by
          rw [latch_rawStateTraj_three, ha0F, ha1F, ha2F]; rfl
        have hsumC := latchMatchingSystem.summable_discounted_rawStageReward hγabs true aCFlip wFlip
        have hC_le : latchMatchingSystem.discountedReturn (9 / 10) true πC wFlip ≤ 271 / 100 := by
          rw [DistDrivenSystem.discountedReturn_eq_rawDiscountedReturn,
            DistDrivenSystem.rawDiscountedReturn_def, ← hsumC.sum_add_tsum_nat_add 3]
          have htail :
              (∑' n : ℕ, (9 / 10 : ℝ) ^ (n + 3) *
                latchMatchingSystem.rawStageReward true aCFlip wFlip (n + 3)) = 0 := by
            have hzero : ∀ n : ℕ,
                (9 / 10 : ℝ) ^ (n + 3) *
                  latchMatchingSystem.rawStageReward true aCFlip wFlip (n + 3) = 0 := by
              intro n
              have hst := latch_rawStateTraj_anti aCFlip wFlip (by omega : 3 ≤ n + 3) hs3
              rw [DistDrivenSystem.rawStageReward_def, hst]
              simp [wFlip]
            simp [hzero]
          have hhead :
              (∑ i ∈ Finset.range 3, (9 / 10 : ℝ) ^ i *
                latchMatchingSystem.rawStageReward true aCFlip wFlip i) ≤ 271 / 100 := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
            have hr0 : latchMatchingSystem.rawStageReward true aCFlip wFlip 0 ≤ 1 := by
              rw [DistDrivenSystem.rawStageReward_def]; exact latch_reward_le_one _ _ _
            have hr1 : latchMatchingSystem.rawStageReward true aCFlip wFlip 1 ≤ 1 := by
              rw [DistDrivenSystem.rawStageReward_def]; exact latch_reward_le_one _ _ _
            have hr2 : latchMatchingSystem.rawStageReward true aCFlip wFlip 2 ≤ 1 := by
              rw [DistDrivenSystem.rawStageReward_def]; exact latch_reward_le_one _ _ _
            linarith
          linarith
        have hdiff :
            (2439 / 1000 : ℝ) ≤
              latchMatchingSystem.rawDiscountedReturn (9 / 10) true (fun _ ↦ true) wFlip -
                latchMatchingSystem.discountedReturn (9 / 10) true πC wFlip := by
          rw [latch_discountedReturn_flip_seq]; linarith
        exact hdiff.trans
          (le_csSup (latchMatchingSystem.bddAbove_range_hindsight hγabs true πC)
            ⟨(wFlip, fun _ ↦ true), rfl⟩)
    · let wFlip : ℕ → Bool := fun t ↦ t != 1
      let aCFlip := fun t : ℕ ↦ πC.act t true wFlip
      have ha0F : aCFlip 0 = true := by
        have hc := hπC 0 true wFlip wDrop fun i hi ↦ by omega
        simpa [aCFlip, aCDrop, ha0'] using hc
      have ha1F : aCFlip 1 = false := by
        have hc := hπC 1 true wFlip wDrop fun i hi ↦ by
          have hi0 : i = 0 := by omega
          subst hi0; rfl
        simpa [aCFlip, aCDrop, ha1] using hc
      have hs2 : latchMatchingSystem.rawStateTraj true aCFlip wFlip 2 = false := by
        rw [latch_rawStateTraj_two, ha0F, ha1F]; rfl
      have hsumC := latchMatchingSystem.summable_discounted_rawStageReward hγabs true aCFlip wFlip
      have hC_le : latchMatchingSystem.discountedReturn (9 / 10) true πC wFlip ≤ 19 / 10 := by
        rw [DistDrivenSystem.discountedReturn_eq_rawDiscountedReturn,
          DistDrivenSystem.rawDiscountedReturn_def, ← hsumC.sum_add_tsum_nat_add 2]
        have htail :
            (∑' n : ℕ, (9 / 10 : ℝ) ^ (n + 2) *
              latchMatchingSystem.rawStageReward true aCFlip wFlip (n + 2)) = 0 := by
          have hzero : ∀ n : ℕ,
              (9 / 10 : ℝ) ^ (n + 2) *
                latchMatchingSystem.rawStageReward true aCFlip wFlip (n + 2) = 0 := by
            intro n
            have hst := latch_rawStateTraj_anti aCFlip wFlip (by omega : 2 ≤ n + 2) hs2
            rw [DistDrivenSystem.rawStageReward_def, hst]
            simp [wFlip]
          simp [hzero]
        have hhead :
            (∑ i ∈ Finset.range 2, (9 / 10 : ℝ) ^ i *
              latchMatchingSystem.rawStageReward true aCFlip wFlip i) ≤ 19 / 10 := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          have hr0 : latchMatchingSystem.rawStageReward true aCFlip wFlip 0 ≤ 1 := by
            rw [DistDrivenSystem.rawStageReward_def]; exact latch_reward_le_one _ _ _
          have hr1 : latchMatchingSystem.rawStageReward true aCFlip wFlip 1 ≤ 1 := by
            rw [DistDrivenSystem.rawStageReward_def]; exact latch_reward_le_one _ _ _
          linarith
        linarith
      have hdiff :
          (2439 / 1000 : ℝ) ≤
            latchMatchingSystem.rawDiscountedReturn (9 / 10) true (fun _ ↦ true) wFlip -
              latchMatchingSystem.discountedReturn (9 / 10) true πC wFlip := by
        rw [latch_discountedReturn_flip_seq]; linarith
      exact hdiff.trans
        (le_csSup (latchMatchingSystem.bddAbove_range_hindsight hγabs true πC)
          ⟨(wFlip, fun _ ↦ true), rfl⟩)
  · have ha0F : aC 0 = false := by
      cases h0 : aC 0 <;> simp_all
    have hs1 : latchMatchingSystem.rawStateTraj true aC wTrue 1 = false := by
      rw [latch_rawStateTraj_one, ha0F]
    have hsumC := latchMatchingSystem.summable_discounted_rawStageReward hγabs true aC wTrue
    have hC_le : latchMatchingSystem.discountedReturn (9 / 10) true πC wTrue ≤ 1 := by
      rw [DistDrivenSystem.discountedReturn_eq_rawDiscountedReturn,
        DistDrivenSystem.rawDiscountedReturn_def, ← hsumC.sum_add_tsum_nat_add 1]
      have htail :
          (∑' n : ℕ, (9 / 10 : ℝ) ^ (n + 1) *
            latchMatchingSystem.rawStageReward true aC wTrue (n + 1)) = 0 := by
        have hzero : ∀ n : ℕ,
            (9 / 10 : ℝ) ^ (n + 1) *
              latchMatchingSystem.rawStageReward true aC wTrue (n + 1) = 0 := by
          intro n
          have hst := latch_rawStateTraj_anti aC wTrue (by omega : 1 ≤ n + 1) hs1
          rw [DistDrivenSystem.rawStageReward_def, hst]
          simp [wTrue]
        simp [hzero]
      have hhead :
          (∑ i ∈ Finset.range 1, (9 / 10 : ℝ) ^ i *
            latchMatchingSystem.rawStageReward true aC wTrue i) ≤ 1 := by
        rw [Finset.sum_range_one, pow_zero, one_mul, DistDrivenSystem.rawStageReward_def]
        exact latch_reward_le_one _ _ _
      linarith
    have hdiff :
        (2439 / 1000 : ℝ) ≤
          latchMatchingSystem.rawDiscountedReturn (9 / 10) true (fun _ ↦ true) wTrue -
            latchMatchingSystem.discountedReturn (9 / 10) true πC wTrue := by
      rw [latch_discountedReturn_all_true]; linarith
    exact hdiff.trans
      (le_csSup (latchMatchingSystem.bddAbove_range_hindsight hγabs true πC)
        ⟨(wTrue, fun _ ↦ true), rfl⟩)

/-- Strict separation $G_0(\mathrm{true}) < \mathrm{Reg}_1^\star(\mathrm{true})$ between the
prefix DP value and unmodified infinite-horizon causal regret on `latchMatchingSystem`. -/
theorem latchMatchingSystem_prefixValueZero_lt_optimalRegret :
    latchMatchingSystem.prefixValueZero 1 (9 / 10)
        latchMatchingSystem_gamma_bounds.1 latchMatchingSystem_gamma_bounds.2 true <
      latchMatchingSystem.optimalRegret (9 / 10) 1 true := by
  linarith [latchMatchingSystem_prefixValueZero_le, latchMatchingSystem_optimalRegret_ge]

/-! ### 4. Finite-horizon strict separation (`T = 7`, `k = 1`) -/

/-- Finite-horizon restriction of `latchDelayedTracker` to horizon `T = 7` and lookahead
`k = 1`. -/
def latchFiniteDelayedTracker : FiniteTrackingPolicy 7 1 Bool Bool Bool where
  actPrefix _ _ _ _ := true
  actTrack t _ _ _ uAL :=
    if ht : t.val = 1 then true else uAL ⟨t.val - 2, by omega⟩

private def extendBoolFin7 (u : Fin 7 → Bool) : ℕ → Bool :=
  fun n ↦ if hn : n < 7 then u ⟨n, hn⟩ else true

@[simp] private lemma extendBoolFin7_val (u : Fin 7 → Bool) (t : Fin 7) :
    extendBoolFin7 u t.val = u t := by
  simp [extendBoolFin7, t.isLt]

private lemma extendBoolFin7_lt (u : Fin 7 → Bool) {n : ℕ} (hn : n < 7) :
    extendBoolFin7 u n = u ⟨n, hn⟩ := by
  simp [extendBoolFin7, hn]

private lemma extendBoolFin7_ge (u : Fin 7 → Bool) {n : ℕ} (hn : ¬ n < 7) :
    extendBoolFin7 u n = true := by
  simp [extendBoolFin7, hn]

private lemma latchFiniteDelayedTracker_actionSeq_eq (w aL : Fin 7 → Bool) (t : Fin 7) :
    latchFiniteDelayedTracker.actionSeq true w aL t =
      latchDelayedTracker.actionSeq true (extendBoolFin7 w) (extendBoolFin7 aL) t.val := by
  rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | tv, htv⟩
  · have hlt : (⟨0, htv⟩ : Fin 7).val < 1 := Nat.zero_lt_one
    rw [FiniteTrackingPolicy.actionSeq_lt _ _ _ _ hlt, latchDelayedTracker_actionSeq_zero]; rfl
  · have hge : 1 ≤ (⟨1, htv⟩ : Fin 7).val := le_refl 1
    rw [FiniteTrackingPolicy.actionSeq_ge _ _ _ _ hge, latchDelayedTracker_actionSeq_one]; rfl
  · have hge : 1 ≤ (⟨2, htv⟩ : Fin 7).val := Nat.le_succ 1
    rw [FiniteTrackingPolicy.actionSeq_ge _ _ _ _ hge, latchDelayedTracker_actionSeq_add_two]
    simp [latchFiniteDelayedTracker, extendBoolFin7_lt]
  · have hge : 1 ≤ (⟨3, htv⟩ : Fin 7).val := by norm_num
    rw [FiniteTrackingPolicy.actionSeq_ge _ _ _ _ hge, latchDelayedTracker_actionSeq_add_two]
    simp [latchFiniteDelayedTracker, extendBoolFin7_lt]
  · have hge : 1 ≤ (⟨4, htv⟩ : Fin 7).val := by norm_num
    rw [FiniteTrackingPolicy.actionSeq_ge _ _ _ _ hge, latchDelayedTracker_actionSeq_add_two]
    simp [latchFiniteDelayedTracker, extendBoolFin7_lt]
  · have hge : 1 ≤ (⟨5, htv⟩ : Fin 7).val := by norm_num
    rw [FiniteTrackingPolicy.actionSeq_ge _ _ _ _ hge, latchDelayedTracker_actionSeq_add_two]
    simp [latchFiniteDelayedTracker, extendBoolFin7_lt]
  · have hge : 1 ≤ (⟨6, htv⟩ : Fin 7).val := by norm_num
    rw [FiniteTrackingPolicy.actionSeq_ge _ _ _ _ hge, latchDelayedTracker_actionSeq_add_two]
    simp [latchFiniteDelayedTracker, extendBoolFin7_lt]
  · omega

private lemma latch_rawFiniteReturn_eq_sum7 (aSeq w : Fin 7 → Bool) :
    latchMatchingSystem.rawFiniteReturn true aSeq w =
      ∑ t : Fin 7, latchMatchingSystem.reward
        (latchMatchingSystem.rawStateTraj true (extendBoolFin7 aSeq) (extendBoolFin7 w) t.val)
        (extendBoolFin7 aSeq t.val) (extendBoolFin7 w t.val) := by
  rw [DistDrivenSystem.rawFiniteReturn_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have ha : aSeq = fun i : Fin 7 ↦ extendBoolFin7 aSeq i.val := by
    funext i; exact (extendBoolFin7_val aSeq i).symm
  have hw : w = fun i : Fin 7 ↦ extendBoolFin7 w i.val := by
    funext i; exact (extendBoolFin7_val w i).symm
  conv_lhs => rw [ha, hw]
  rw [DistDrivenSystem.rawFiniteStateTraj_eq_rawStateTraj]
  simp

private lemma sum_fin7_eq (f : Fin 7 → ℝ) :
    ∑ t : Fin 7, f t = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 :=
  Fin.sum_univ_seven f

private lemma latch_rawFiniteReturn_eq_sum7_nat (aSeq w : Fin 7 → Bool) :
    latchMatchingSystem.rawFiniteReturn true aSeq w =
      latchMatchingSystem.reward
        (latchMatchingSystem.rawStateTraj true (extendBoolFin7 aSeq) (extendBoolFin7 w) 0)
        (extendBoolFin7 aSeq 0) (extendBoolFin7 w 0) +
      latchMatchingSystem.reward
        (latchMatchingSystem.rawStateTraj true (extendBoolFin7 aSeq) (extendBoolFin7 w) 1)
        (extendBoolFin7 aSeq 1) (extendBoolFin7 w 1) +
      latchMatchingSystem.reward
        (latchMatchingSystem.rawStateTraj true (extendBoolFin7 aSeq) (extendBoolFin7 w) 2)
        (extendBoolFin7 aSeq 2) (extendBoolFin7 w 2) +
      latchMatchingSystem.reward
        (latchMatchingSystem.rawStateTraj true (extendBoolFin7 aSeq) (extendBoolFin7 w) 3)
        (extendBoolFin7 aSeq 3) (extendBoolFin7 w 3) +
      latchMatchingSystem.reward
        (latchMatchingSystem.rawStateTraj true (extendBoolFin7 aSeq) (extendBoolFin7 w) 4)
        (extendBoolFin7 aSeq 4) (extendBoolFin7 w 4) +
      latchMatchingSystem.reward
        (latchMatchingSystem.rawStateTraj true (extendBoolFin7 aSeq) (extendBoolFin7 w) 5)
        (extendBoolFin7 aSeq 5) (extendBoolFin7 w 5) +
      latchMatchingSystem.reward
        (latchMatchingSystem.rawStateTraj true (extendBoolFin7 aSeq) (extendBoolFin7 w) 6)
        (extendBoolFin7 aSeq 6) (extendBoolFin7 w 6) := by
  rw [latch_rawFiniteReturn_eq_sum7, Fin.sum_univ_seven]
  rfl

private lemma latch_reward_false_true (a : Bool) :
    latchMatchingSystem.reward false a true = 0 :=
  rfl

/-- Horizon admissibility `1 ≤ 7` for `T = 7` and `k = 1`. -/
theorem latchMatchingSystem_horizon_bound : 1 ≤ 7 := by omega

/-- Upper bound $G_0(\mathrm{true}) \le 2$ on `latchMatchingSystem` for horizon `T = 7` and
`k = 1`. -/
theorem latchMatchingSystem_finitePrefixZero_le :
    latchMatchingSystem.finitePrefixZero 7 1 latchMatchingSystem_horizon_bound true ≤ 2 := by
  rw [← latchMatchingSystem.finiteOptimalTrackingRegret_eq_finitePrefixZero 7 1 (by omega) true,
    DistDrivenSystem.finiteOptimalTrackingRegret_def]
  refine (csInf_le (latchMatchingSystem.bddBelow_range_finiteTrackingWorstLookaheadRegret
    7 1 true) ⟨latchFiniteDelayedTracker, rfl⟩).trans ?_
  dsimp only
  rw [latchMatchingSystem.finiteTrackingWorstLookaheadRegret_eq_hindsight true]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨w, aL⟩, rfl⟩
  dsimp only
  let wExt := extendBoolFin7 w
  let aLExt := extendBoolFin7 aL
  let aCExt := latchDelayedTracker.actionSeq true wExt aLExt
  have htraj : ∀ n : ℕ, n ≤ 6 →
      latchMatchingSystem.rawStateTraj true
        (extendBoolFin7 (latchFiniteDelayedTracker.actionSeq true w aL)) wExt n =
      latchMatchingSystem.rawStateTraj true aCExt wExt n := by
    intro n hn
    induction n with
    | zero => rw [latch_rawStateTraj_zero, latch_rawStateTraj_zero]
    | succ n ih =>
      rw [DistDrivenSystem.rawStateTraj_succ, DistDrivenSystem.rawStateTraj_succ,
        ih (by omega), extendBoolFin7_lt _ (by omega),
        latchFiniteDelayedTracker_actionSeq_eq]
  rw [latch_rawFiniteReturn_eq_sum7 aL w, latch_rawFiniteReturn_eq_sum7 _ w,
    ← Finset.sum_sub_distrib]
  obtain ⟨t₁, t₂, ht₁, ht₁₂, hzero⟩ := latchDelayedTracker_stage_diff_le_two wExt aLExt
  let f : Fin 7 → ℝ := fun t ↦
    latchMatchingSystem.reward (latchMatchingSystem.rawStateTraj true aLExt wExt t.val)
      (aLExt t.val) (wExt t.val) -
    latchMatchingSystem.reward (latchMatchingSystem.rawStateTraj true aCExt wExt t.val)
      (aCExt t.val) (wExt t.val)
  let g : Fin 7 → ℝ :=
    fun t ↦ (if t.val = t₁ then (1 : ℝ) else 0) + (if t.val = t₂ then (1 : ℝ) else 0)
  have hsum_eq :
      (∑ x : Fin 7,
        (latchMatchingSystem.reward (latchMatchingSystem.rawStateTraj true aLExt wExt x.val)
            (aLExt x.val) (wExt x.val) -
          latchMatchingSystem.reward
            (latchMatchingSystem.rawStateTraj true
              (extendBoolFin7 (latchFiniteDelayedTracker.actionSeq true w aL)) wExt x.val)
            (extendBoolFin7 (latchFiniteDelayedTracker.actionSeq true w aL) x.val)
            (wExt x.val))) =
      ∑ t : Fin 7, f t := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only [f, aLExt, wExt]
    simp only [extendBoolFin7_val, latchFiniteDelayedTracker_actionSeq_eq]
    congr 2
    exact htraj t.val (by omega)
  rw [hsum_eq]
  have hfg : ∀ t ∈ (Finset.univ : Finset (Fin 7)), f t ≤ g t := by
    intro t _
    by_cases ht : t.val = t₁ ∨ t.val = t₂
    · have h1le : (1 : ℝ) ≤ g t := by
        rcases ht with h1 | h2
        · simp only [g, h1, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [g, h2, ↓reduceIte]; split_ifs <;> norm_num
      exact (latch_reward_sub_le_one _ _ _ _ _).trans h1le
    · push Not at ht
      have hz := hzero t.val ht.1 ht.2
      rw [DistDrivenSystem.rawStageReward_def, DistDrivenSystem.rawStageReward_def] at hz
      simp only [f, g, ht.1, ht.2, ↓reduceIte, add_zero]
      exact le_of_eq hz
  have hind_le : ∀ m : ℕ, (∑ t : Fin 7, if t.val = m then (1 : ℝ) else 0) ≤ 1 := by
    intro m
    by_cases hm : m < 7
    · have hsum : (∑ t : Fin 7, if t = ⟨m, hm⟩ then (1 : ℝ) else 0) = 1 := by simp
      convert le_of_eq hsum using 2 with t _
      simp [Fin.ext_iff]
    · have hsum : (∑ t : Fin 7, if t.val = m then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by simp [show t.val ≠ m by omega]
      linarith
  have hsum_g : (∑ t : Fin 7, g t) ≤ 2 := by
    simp only [g, Finset.sum_add_distrib]
    linarith [hind_le t₁, hind_le t₂]
  exact (Finset.sum_le_sum hfg).trans hsum_g

private lemma latch_finiteReturn_all_true :
    latchMatchingSystem.rawFiniteReturn (T := 7) true
      (fun _ ↦ true) (fun _ ↦ true) = 7 := by
  rw [latch_rawFiniteReturn_eq_sum7, sum_fin7_eq]
  have htr : ∀ n : ℕ, latchMatchingSystem.rawStateTraj true
      (extendBoolFin7 fun _ : Fin 7 ↦ true) (extendBoolFin7 fun _ : Fin 7 ↦ true) n = true := by
    intro n; induction n with
    | zero => exact latch_rawStateTraj_zero _ _
    | succ n ih =>
      rw [DistDrivenSystem.rawStateTraj_succ, ih, latchMatchingSystem_step, Bool.true_and]
      simp [extendBoolFin7]
  simp only [htr, extendBoolFin7_val, latchMatchingSystem_reward, beq_self_eq_true, ↓reduceIte]
  norm_num

private lemma latch_finiteReturn_drop_seq :
    latchMatchingSystem.rawFiniteReturn (T := 7) true
      (fun _ ↦ false) (fun t ↦ t.val == 0) = 7 := by
  rw [latch_rawFiniteReturn_eq_sum7_nat]
  have htr : ∀ n : ℕ, n < 7 → latchMatchingSystem.rawStateTraj true
      (extendBoolFin7 fun _ : Fin 7 ↦ false)
      (extendBoolFin7 fun t : Fin 7 ↦ t.val == 0) n = (n == 0) := by
    intro n hn; cases n with
    | zero => exact latch_rawStateTraj_zero _ _
    | succ n =>
      rw [DistDrivenSystem.rawStateTraj_succ, latchMatchingSystem_step,
        extendBoolFin7_lt _ (by omega : n < 7), Bool.and_false]
      rfl
  have he0 : extendBoolFin7 (fun t : Fin 7 ↦ t.val == 0) 0 = true := by
    rw [extendBoolFin7_lt _ (by omega)]; rfl
  have he1 : extendBoolFin7 (fun t : Fin 7 ↦ t.val == 0) 1 = false := by
    rw [extendBoolFin7_lt _ (by omega)]; rfl
  have he2 : extendBoolFin7 (fun t : Fin 7 ↦ t.val == 0) 2 = false := by
    rw [extendBoolFin7_lt _ (by omega)]; rfl
  have he3 : extendBoolFin7 (fun t : Fin 7 ↦ t.val == 0) 3 = false := by
    rw [extendBoolFin7_lt _ (by omega)]; rfl
  have he4 : extendBoolFin7 (fun t : Fin 7 ↦ t.val == 0) 4 = false := by
    rw [extendBoolFin7_lt _ (by omega)]; rfl
  have he5 : extendBoolFin7 (fun t : Fin 7 ↦ t.val == 0) 5 = false := by
    rw [extendBoolFin7_lt _ (by omega)]; rfl
  have he6 : extendBoolFin7 (fun t : Fin 7 ↦ t.val == 0) 6 = false := by
    rw [extendBoolFin7_lt _ (by omega)]; rfl
  rw [htr 0 (by omega), htr 1 (by omega), htr 2 (by omega), htr 3 (by omega),
    htr 4 (by omega), htr 5 (by omega), htr 6 (by omega),
    he0, he1, he2, he3, he4, he5, he6]
  norm_num

private lemma latch_finiteReturn_flip_seq :
    latchMatchingSystem.rawFiniteReturn (T := 7) true
      (fun _ ↦ true) (fun t ↦ t.val != 1) = 6 := by
  rw [latch_rawFiniteReturn_eq_sum7_nat]
  have htr : ∀ n : ℕ, latchMatchingSystem.rawStateTraj true
      (extendBoolFin7 fun _ : Fin 7 ↦ true)
      (extendBoolFin7 fun t : Fin 7 ↦ t.val != 1) n = true := by
    intro n; induction n with
    | zero => exact latch_rawStateTraj_zero _ _
    | succ n ih =>
      rw [DistDrivenSystem.rawStateTraj_succ, ih, latchMatchingSystem_step, Bool.true_and]
      simp [extendBoolFin7]
  have he0 : extendBoolFin7 (fun t : Fin 7 ↦ t.val != 1) 0 = true := by
    rw [extendBoolFin7_lt _ (by omega)]; rfl
  have he1 : extendBoolFin7 (fun t : Fin 7 ↦ t.val != 1) 1 = false := by
    rw [extendBoolFin7_lt _ (by omega)]; rfl
  have he2 : extendBoolFin7 (fun t : Fin 7 ↦ t.val != 1) 2 = true := by
    rw [extendBoolFin7_lt _ (by omega)]; rfl
  have he3 : extendBoolFin7 (fun t : Fin 7 ↦ t.val != 1) 3 = true := by
    rw [extendBoolFin7_lt _ (by omega)]; rfl
  have he4 : extendBoolFin7 (fun t : Fin 7 ↦ t.val != 1) 4 = true := by
    rw [extendBoolFin7_lt _ (by omega)]; rfl
  have he5 : extendBoolFin7 (fun t : Fin 7 ↦ t.val != 1) 5 = true := by
    rw [extendBoolFin7_lt _ (by omega)]; rfl
  have he6 : extendBoolFin7 (fun t : Fin 7 ↦ t.val != 1) 6 = true := by
    rw [extendBoolFin7_lt _ (by omega)]; rfl
  rw [htr 0, htr 1, htr 2, htr 3, htr 4, htr 5, htr 6,
    he0, he1, he2, he3, he4, he5, he6]
  norm_num

/-- Lower bound $\mathrm{Reg}_{7,1}^\star(\mathrm{true}) \ge 3$ over unmodified finite-horizon
causal policies `finiteCausalPolicies 7` on `latchMatchingSystem`. -/
theorem latchMatchingSystem_finiteOptimalRegret_ge :
    (3 : ℝ) ≤ latchMatchingSystem.finiteOptimalRegret 7 1 true := by
  rw [DistDrivenSystem.finiteOptimalRegret_def]
  refine le_csInf
    ((finiteCausalPolicies_nonempty (S := Bool) (A := Bool) (W := Bool) 7).image _) ?_
  rintro _ ⟨πC, hπC, rfl⟩
  dsimp only
  rw [mem_finiteCausalPolicies, isFiniteLookaheadPolicy_def] at hπC
  rw [latchMatchingSystem.finiteWorstLookaheadRegret_eq_hindsight 1 true πC]
  let wTrue : Fin 7 → Bool := fun _ ↦ true
  let aC := fun t : Fin 7 ↦ πC.act t true wTrue
  by_cases ha0 : aC 0 = true
  · let wDrop : Fin 7 → Bool := fun t ↦ t.val == 0
    let aCDrop := fun t : Fin 7 ↦ πC.act t true wDrop
    have ha0' : aCDrop 0 = true := by
      have hc := hπC 0 true wDrop wTrue fun i hi ↦ by simp at hi
      simpa [aCDrop, aC, ha0] using hc
    by_cases ha1 : aCDrop 1 = true
    · by_cases ha2 : aCDrop 2 = true
      · let aExt := extendBoolFin7 aCDrop
        let wExt := extendBoolFin7 wDrop
        have haExt0 : aExt 0 = true := by
          rw [show aExt 0 = extendBoolFin7 aCDrop 0 from rfl, extendBoolFin7_lt _ (by omega)]
          exact ha0'
        have haExt1 : aExt 1 = true := by
          rw [show aExt 1 = extendBoolFin7 aCDrop 1 from rfl, extendBoolFin7_lt _ (by omega)]
          exact ha1
        have haExt2 : aExt 2 = true := by
          rw [show aExt 2 = extendBoolFin7 aCDrop 2 from rfl, extendBoolFin7_lt _ (by omega)]
          exact ha2
        have hs1 : latchMatchingSystem.rawStateTraj true aExt wExt 1 = true := by
          rw [latch_rawStateTraj_one, haExt0]
        have hs2 : latchMatchingSystem.rawStateTraj true aExt wExt 2 = true := by
          rw [latch_rawStateTraj_two, haExt0, haExt1]; rfl
        have hs3 : latchMatchingSystem.rawStateTraj true aExt wExt 3 = true := by
          rw [latch_rawStateTraj_three, haExt0, haExt1, haExt2]; rfl
        have hr1 : latchMatchingSystem.reward
            (latchMatchingSystem.rawStateTraj true aExt wExt 1) (aExt 1) (wExt 1) = 0 := by
          rw [hs1]; rfl
        have hr2 : latchMatchingSystem.reward
            (latchMatchingSystem.rawStateTraj true aExt wExt 2) (aExt 2) (wExt 2) = 0 := by
          rw [hs2]; rfl
        have hr3 : latchMatchingSystem.reward
            (latchMatchingSystem.rawStateTraj true aExt wExt 3) (aExt 3) (wExt 3) = 0 := by
          rw [hs3]; rfl
        have hC_le : latchMatchingSystem.finiteReturn true πC wDrop ≤ 4 := by
          rw [DistDrivenSystem.finiteReturn_def, latch_rawFiniteReturn_eq_sum7_nat, hr1, hr2, hr3]
          linarith [latch_reward_le_one
            (latchMatchingSystem.rawStateTraj true aExt wExt 0) (aExt 0) (wExt 0),
            latch_reward_le_one
            (latchMatchingSystem.rawStateTraj true aExt wExt 4) (aExt 4) (wExt 4),
            latch_reward_le_one
            (latchMatchingSystem.rawStateTraj true aExt wExt 5) (aExt 5) (wExt 5),
            latch_reward_le_one
            (latchMatchingSystem.rawStateTraj true aExt wExt 6) (aExt 6) (wExt 6)]
        have hdiff :
            (3 : ℝ) ≤
              latchMatchingSystem.rawFiniteReturn true (fun _ ↦ false) wDrop -
                latchMatchingSystem.finiteReturn true πC wDrop := by
          rw [latch_finiteReturn_drop_seq]; linarith
        exact hdiff.trans
          (le_csSup (latchMatchingSystem.bddAbove_range_finiteHindsight true πC)
            ⟨(wDrop, fun _ ↦ false), rfl⟩)
      · let wFlip : Fin 7 → Bool := fun t ↦ t.val != 1
        let aCFlip := fun t : Fin 7 ↦ πC.act t true wFlip
        have ha0F : aCFlip 0 = true := by
          have hc := hπC 0 true wFlip wDrop fun i hi ↦ by simp at hi
          simpa [aCFlip, aCDrop, ha0'] using hc
        have ha1F : aCFlip 1 = true := by
          have hc := hπC 1 true wFlip wDrop fun i _ ↦ by
            have hi0 : i = 0 := Fin.ext (by omega)
            subst hi0; rfl
          simpa [aCFlip, aCDrop, ha1] using hc
        have ha2F : aCFlip 2 = false := by
          have hc := hπC 2 true wFlip wDrop fun i hi ↦ by
            rcases i with ⟨_ | _ | iv, _⟩
            · rfl
            · rfl
            · change iv + 2 < 2 at hi; omega
          simpa [aCFlip, aCDrop, ha2] using hc
        let aExt := extendBoolFin7 aCFlip
        let wExt := extendBoolFin7 wFlip
        have hs3 : latchMatchingSystem.rawStateTraj true aExt wExt 3 = false := by
          rw [latch_rawStateTraj_three,
            show aExt 0 = extendBoolFin7 aCFlip 0 from rfl, extendBoolFin7_lt _ (by omega),
            show aExt 1 = extendBoolFin7 aCFlip 1 from rfl, extendBoolFin7_lt _ (by omega),
            show aExt 2 = extendBoolFin7 aCFlip 2 from rfl, extendBoolFin7_lt _ (by omega)]
          simp [ha0F, ha1F, ha2F]
        have hs4 : latchMatchingSystem.rawStateTraj true aExt wExt 4 = false :=
          latch_rawStateTraj_anti aExt wExt (by omega : 3 ≤ 4) hs3
        have hs5 : latchMatchingSystem.rawStateTraj true aExt wExt 5 = false :=
          latch_rawStateTraj_anti aExt wExt (by omega : 3 ≤ 5) hs3
        have hs6 : latchMatchingSystem.rawStateTraj true aExt wExt 6 = false :=
          latch_rawStateTraj_anti aExt wExt (by omega : 3 ≤ 6) hs3
        have hw3 : wExt 3 = true := by
          rw [show wExt 3 = extendBoolFin7 wFlip 3 from rfl, extendBoolFin7_lt _ (by omega)]; rfl
        have hw4 : wExt 4 = true := by
          rw [show wExt 4 = extendBoolFin7 wFlip 4 from rfl, extendBoolFin7_lt _ (by omega)]; rfl
        have hw5 : wExt 5 = true := by
          rw [show wExt 5 = extendBoolFin7 wFlip 5 from rfl, extendBoolFin7_lt _ (by omega)]; rfl
        have hw6 : wExt 6 = true := by
          rw [show wExt 6 = extendBoolFin7 wFlip 6 from rfl, extendBoolFin7_lt _ (by omega)]; rfl
        have hC_le : latchMatchingSystem.finiteReturn true πC wFlip ≤ 3 := by
          rw [DistDrivenSystem.finiteReturn_def, latch_rawFiniteReturn_eq_sum7_nat]
          change latchMatchingSystem.reward
              (latchMatchingSystem.rawStateTraj true aExt wExt 0) (aExt 0) (wExt 0) +
            latchMatchingSystem.reward
              (latchMatchingSystem.rawStateTraj true aExt wExt 1) (aExt 1) (wExt 1) +
            latchMatchingSystem.reward
              (latchMatchingSystem.rawStateTraj true aExt wExt 2) (aExt 2) (wExt 2) +
            latchMatchingSystem.reward
              (latchMatchingSystem.rawStateTraj true aExt wExt 3) (aExt 3) (wExt 3) +
            latchMatchingSystem.reward
              (latchMatchingSystem.rawStateTraj true aExt wExt 4) (aExt 4) (wExt 4) +
            latchMatchingSystem.reward
              (latchMatchingSystem.rawStateTraj true aExt wExt 5) (aExt 5) (wExt 5) +
            latchMatchingSystem.reward
              (latchMatchingSystem.rawStateTraj true aExt wExt 6) (aExt 6) (wExt 6) ≤ 3
          rw [hs3, hs4, hs5, hs6, hw3, hw4, hw5, hw6,
            latch_reward_false_true, latch_reward_false_true,
            latch_reward_false_true, latch_reward_false_true]
          linarith [latch_reward_le_one
            (latchMatchingSystem.rawStateTraj true aExt wExt 0) (aExt 0) (wExt 0),
            latch_reward_le_one
            (latchMatchingSystem.rawStateTraj true aExt wExt 1) (aExt 1) (wExt 1),
            latch_reward_le_one
            (latchMatchingSystem.rawStateTraj true aExt wExt 2) (aExt 2) (wExt 2)]
        have hdiff :
            (3 : ℝ) ≤
              latchMatchingSystem.rawFiniteReturn true (fun _ ↦ true) wFlip -
                latchMatchingSystem.finiteReturn true πC wFlip := by
          rw [latch_finiteReturn_flip_seq]; linarith
        exact hdiff.trans
          (le_csSup (latchMatchingSystem.bddAbove_range_finiteHindsight true πC)
            ⟨(wFlip, fun _ ↦ true), rfl⟩)
    · let wFlip : Fin 7 → Bool := fun t ↦ t.val != 1
      let aCFlip := fun t : Fin 7 ↦ πC.act t true wFlip
      have ha0F : aCFlip 0 = true := by
        have hc := hπC 0 true wFlip wDrop fun i hi ↦ by simp at hi
        simpa [aCFlip, aCDrop, ha0'] using hc
      have ha1F : aCFlip 1 = false := by
        have hc := hπC 1 true wFlip wDrop fun i _ ↦ by
          have hi0 : i = 0 := Fin.ext (by omega)
          subst hi0; rfl
        simpa [aCFlip, aCDrop, ha1] using hc
      let aExt := extendBoolFin7 aCFlip
      let wExt := extendBoolFin7 wFlip
      have hs2 : latchMatchingSystem.rawStateTraj true aExt wExt 2 = false := by
        rw [latch_rawStateTraj_two,
          show aExt 0 = extendBoolFin7 aCFlip 0 from rfl, extendBoolFin7_lt _ (by omega),
          show aExt 1 = extendBoolFin7 aCFlip 1 from rfl, extendBoolFin7_lt _ (by omega)]
        simp [ha0F, ha1F]
      have hs3 : latchMatchingSystem.rawStateTraj true aExt wExt 3 = false :=
        latch_rawStateTraj_anti aExt wExt (by omega : 2 ≤ 3) hs2
      have hs4 : latchMatchingSystem.rawStateTraj true aExt wExt 4 = false :=
        latch_rawStateTraj_anti aExt wExt (by omega : 2 ≤ 4) hs2
      have hs5 : latchMatchingSystem.rawStateTraj true aExt wExt 5 = false :=
        latch_rawStateTraj_anti aExt wExt (by omega : 2 ≤ 5) hs2
      have hs6 : latchMatchingSystem.rawStateTraj true aExt wExt 6 = false :=
        latch_rawStateTraj_anti aExt wExt (by omega : 2 ≤ 6) hs2
      have hw2 : wExt 2 = true := by
        rw [show wExt 2 = extendBoolFin7 wFlip 2 from rfl, extendBoolFin7_lt _ (by omega)]; rfl
      have hw3 : wExt 3 = true := by
        rw [show wExt 3 = extendBoolFin7 wFlip 3 from rfl, extendBoolFin7_lt _ (by omega)]; rfl
      have hw4 : wExt 4 = true := by
        rw [show wExt 4 = extendBoolFin7 wFlip 4 from rfl, extendBoolFin7_lt _ (by omega)]; rfl
      have hw5 : wExt 5 = true := by
        rw [show wExt 5 = extendBoolFin7 wFlip 5 from rfl, extendBoolFin7_lt _ (by omega)]; rfl
      have hw6 : wExt 6 = true := by
        rw [show wExt 6 = extendBoolFin7 wFlip 6 from rfl, extendBoolFin7_lt _ (by omega)]; rfl
      have hC_le : latchMatchingSystem.finiteReturn true πC wFlip ≤ 2 := by
        rw [DistDrivenSystem.finiteReturn_def, latch_rawFiniteReturn_eq_sum7_nat]
        change latchMatchingSystem.reward
            (latchMatchingSystem.rawStateTraj true aExt wExt 0) (aExt 0) (wExt 0) +
          latchMatchingSystem.reward
            (latchMatchingSystem.rawStateTraj true aExt wExt 1) (aExt 1) (wExt 1) +
          latchMatchingSystem.reward
            (latchMatchingSystem.rawStateTraj true aExt wExt 2) (aExt 2) (wExt 2) +
          latchMatchingSystem.reward
            (latchMatchingSystem.rawStateTraj true aExt wExt 3) (aExt 3) (wExt 3) +
          latchMatchingSystem.reward
            (latchMatchingSystem.rawStateTraj true aExt wExt 4) (aExt 4) (wExt 4) +
          latchMatchingSystem.reward
            (latchMatchingSystem.rawStateTraj true aExt wExt 5) (aExt 5) (wExt 5) +
          latchMatchingSystem.reward
            (latchMatchingSystem.rawStateTraj true aExt wExt 6) (aExt 6) (wExt 6) ≤ 2
        rw [hs2, hs3, hs4, hs5, hs6, hw2, hw3, hw4, hw5, hw6,
          latch_reward_false_true, latch_reward_false_true,
          latch_reward_false_true, latch_reward_false_true,
          latch_reward_false_true]
        linarith [latch_reward_le_one
          (latchMatchingSystem.rawStateTraj true aExt wExt 0) (aExt 0) (wExt 0),
          latch_reward_le_one
          (latchMatchingSystem.rawStateTraj true aExt wExt 1) (aExt 1) (wExt 1)]
      have hdiff :
          (3 : ℝ) ≤
            latchMatchingSystem.rawFiniteReturn true (fun _ ↦ true) wFlip -
              latchMatchingSystem.finiteReturn true πC wFlip := by
        rw [latch_finiteReturn_flip_seq]; linarith
      exact hdiff.trans
        (le_csSup (latchMatchingSystem.bddAbove_range_finiteHindsight true πC)
          ⟨(wFlip, fun _ ↦ true), rfl⟩)
  · have ha0F : aC 0 = false := by
      cases h0 : aC 0 <;> simp_all
    let aExt := extendBoolFin7 aC
    let wExt := extendBoolFin7 wTrue
    have hs1 : latchMatchingSystem.rawStateTraj true aExt wExt 1 = false := by
      rw [latch_rawStateTraj_one,
        show aExt 0 = extendBoolFin7 aC 0 from rfl, extendBoolFin7_lt _ (by omega)]
      exact ha0F
    have hs2 : latchMatchingSystem.rawStateTraj true aExt wExt 2 = false :=
      latch_rawStateTraj_anti aExt wExt (by omega : 1 ≤ 2) hs1
    have hs3 : latchMatchingSystem.rawStateTraj true aExt wExt 3 = false :=
      latch_rawStateTraj_anti aExt wExt (by omega : 1 ≤ 3) hs1
    have hs4 : latchMatchingSystem.rawStateTraj true aExt wExt 4 = false :=
      latch_rawStateTraj_anti aExt wExt (by omega : 1 ≤ 4) hs1
    have hs5 : latchMatchingSystem.rawStateTraj true aExt wExt 5 = false :=
      latch_rawStateTraj_anti aExt wExt (by omega : 1 ≤ 5) hs1
    have hs6 : latchMatchingSystem.rawStateTraj true aExt wExt 6 = false :=
      latch_rawStateTraj_anti aExt wExt (by omega : 1 ≤ 6) hs1
    have hw_all : ∀ n : ℕ, wExt n = true := by
      intro n; dsimp only [wExt, extendBoolFin7, wTrue]; split_ifs <;> rfl
    have hC_le : latchMatchingSystem.finiteReturn true πC wTrue ≤ 1 := by
      rw [DistDrivenSystem.finiteReturn_def, latch_rawFiniteReturn_eq_sum7_nat]
      change latchMatchingSystem.reward
          (latchMatchingSystem.rawStateTraj true aExt wExt 0) (aExt 0) (wExt 0) +
        latchMatchingSystem.reward
          (latchMatchingSystem.rawStateTraj true aExt wExt 1) (aExt 1) (wExt 1) +
        latchMatchingSystem.reward
          (latchMatchingSystem.rawStateTraj true aExt wExt 2) (aExt 2) (wExt 2) +
        latchMatchingSystem.reward
          (latchMatchingSystem.rawStateTraj true aExt wExt 3) (aExt 3) (wExt 3) +
        latchMatchingSystem.reward
          (latchMatchingSystem.rawStateTraj true aExt wExt 4) (aExt 4) (wExt 4) +
        latchMatchingSystem.reward
          (latchMatchingSystem.rawStateTraj true aExt wExt 5) (aExt 5) (wExt 5) +
        latchMatchingSystem.reward
          (latchMatchingSystem.rawStateTraj true aExt wExt 6) (aExt 6) (wExt 6) ≤ 1
      rw [hs1, hs2, hs3, hs4, hs5, hs6,
        hw_all 1, hw_all 2, hw_all 3, hw_all 4, hw_all 5, hw_all 6,
        latch_reward_false_true, latch_reward_false_true,
        latch_reward_false_true, latch_reward_false_true,
        latch_reward_false_true, latch_reward_false_true]
      linarith [latch_reward_le_one
        (latchMatchingSystem.rawStateTraj true aExt wExt 0) (aExt 0) (wExt 0)]
    have hdiff :
        (3 : ℝ) ≤
          latchMatchingSystem.rawFiniteReturn true (fun _ ↦ true) wTrue -
            latchMatchingSystem.finiteReturn true πC wTrue := by
      rw [latch_finiteReturn_all_true]; linarith
    exact hdiff.trans
      (le_csSup (latchMatchingSystem.bddAbove_range_finiteHindsight true πC)
        ⟨(wTrue, fun _ ↦ true), rfl⟩)

/-- Strict quantitative separation
$G_0(\mathrm{true}) + 1 \le \mathrm{Reg}_{7,1}^\star(\mathrm{true})$ between the finite-horizon
prefix DP value and unmodified causal regret on `latchMatchingSystem`. -/
theorem latchMatchingSystem_finitePrefixZero_lt_finiteOptimalRegret :
    latchMatchingSystem.finitePrefixZero 7 1 latchMatchingSystem_horizon_bound true + 1 ≤
      latchMatchingSystem.finiteOptimalRegret 7 1 true := by
  linarith [latchMatchingSystem_finitePrefixZero_le, latchMatchingSystem_finiteOptimalRegret_ge]

end Papers.arxiv_2604_23760
