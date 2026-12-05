module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_40077.GrowthLaws
public import Papers.arxiv_2609_40077.MatchingTrace

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Behavioral Nonanticipating Online Matching Policies and DP Values

This module formalizes behavioral nonanticipating policies `OnlinePolicy`, deterministic-to-
behavioral embeddings `DetOnlinePolicy.toOnlinePolicy`, Greedy policy `greedyPolicy`, backward
dynamic-programming continuation values `policyContValue` and `optContValue`, expected matching
cardinality `expectedMatchingCard`, exact trace-expectation equivalence
`expect_matchCard_eq_expectedMatchingCard`, and the canonical optimal oracle policy `oraclePolicy`
from Section 2 of Gałązka and Wdowicka, *Robust and Learned Online Matching in Growing Trees*
(`arXiv:2609.40077v1`).

## Main declarations

* `Papers.arxiv_2609_40077.OnlinePolicy`,
  `Papers.arxiv_2609_40077.DetOnlinePolicy.toOnlinePolicy`,
  `Papers.arxiv_2609_40077.greedyPolicy`, `Papers.arxiv_2609_40077.oraclePolicy`:
  behavioral online matching policies and canonical optimal oracle policy.
* `Papers.arxiv_2609_40077.policyContValue`, `Papers.arxiv_2609_40077.expectedMatchingCard`,
  `Papers.arxiv_2609_40077.expect_matchCard_eq_expectedMatchingCard`,
  `Papers.arxiv_2609_40077.optContValue`, `Papers.arxiv_2609_40077.optInitValue`:
  DP continuation values and equivalence with deterministic trace expectations.
* `Papers.arxiv_2609_40077.policyContValue_le_optContValue`,
  `Papers.arxiv_2609_40077.expectedMatchingCard_le_optInitValue`,
  `Papers.arxiv_2609_40077.expectedMatchingCard_oraclePolicy`,
  `Papers.arxiv_2609_40077.optContValue_nonneg`,
  `Papers.arxiv_2609_40077.optContValue_mono_unmatched`,
  `Papers.arxiv_2609_40077.optContValue_le_sub`:
  DP optimality, monotonicity in unmatched vertices, and horizon bounds.

## Source correspondence

* `\label{sec:model}` (Section 2): `OnlinePolicy`, `greedyPolicy`, `expectedMatchingCard`,
  `optContValue`, `optInitValue`, `oraclePolicy`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Behavioral policies and dynamic-programming continuation values -/

/-- A nonanticipating (behavioral) online matching policy on growing trees. -/
structure OnlinePolicy where
  /-- Probability of accepting the initial seed edge `{0, 1}` at time `2`. -/
  seedProb : ℝ
  /-- The seed acceptance probability is nonnegative. -/
  seedProb_nonneg : 0 ≤ seedProb
  /-- The seed acceptance probability is at most `1`. -/
  seedProb_le_one : seedProb ≤ 1
  /-- Conditional probability of accepting a feasible arrival attached to parent `v : Fin t` at
  state `(h, U)`. -/
  acceptProb : ∀ (t : ℕ), TreeHistory t → Finset (Fin t) → Fin t → ℝ
  /-- Conditional acceptance probabilities are nonnegative. -/
  acceptProb_nonneg : ∀ t h U v, 0 ≤ acceptProb t h U v
  /-- Conditional acceptance probabilities are at most `1`. -/
  acceptProb_le_one : ∀ t h U v, acceptProb t h U v ≤ 1

/-- Convert a deterministic online policy into a `{0, 1}`-valued `OnlinePolicy`. -/
def DetOnlinePolicy.toOnlinePolicy (π : DetOnlinePolicy) : OnlinePolicy where
  seedProb := if π.seedDec then 1 else 0
  seedProb_nonneg := by split_ifs <;> norm_num
  seedProb_le_one := by split_ifs <;> norm_num
  acceptProb t h U v := if π.acceptDec t h U v then 1 else 0
  acceptProb_nonneg _ _ _ _ := by split_ifs <;> norm_num
  acceptProb_le_one _ _ _ _ := by split_ifs <;> norm_num

@[simp]
theorem DetOnlinePolicy.toOnlinePolicy_seedProb (π : DetOnlinePolicy) :
    π.toOnlinePolicy.seedProb = if π.seedDec then 1 else 0 := by
  unfold DetOnlinePolicy.toOnlinePolicy; rfl

@[simp]
theorem DetOnlinePolicy.toOnlinePolicy_acceptProb (π : DetOnlinePolicy)
    (t : ℕ) (h : TreeHistory t) (U : Finset (Fin t)) (v : Fin t) :
    π.toOnlinePolicy.acceptProb t h U v = if π.acceptDec t h U v then 1 else 0 := by
  unfold DetOnlinePolicy.toOnlinePolicy; rfl

/-- The Greedy online matching policy, accepting every feasible edge with probability `1`. -/
def greedyPolicy : OnlinePolicy where
  seedProb := 1
  seedProb_nonneg := zero_le_one
  seedProb_le_one := le_rfl
  acceptProb _ _ _ _ := 1
  acceptProb_nonneg _ _ _ _ := zero_le_one
  acceptProb_le_one _ _ _ _ := le_rfl

@[simp]
theorem greedyPolicy_seedProb : greedyPolicy.seedProb = 1 := by
  unfold greedyPolicy; rfl

@[simp]
theorem greedyPolicy_acceptProb (t : ℕ) (h : TreeHistory t) (U : Finset (Fin t)) (v : Fin t) :
    greedyPolicy.acceptProb t h U v = 1 := by
  unfold greedyPolicy; rfl

/-- Expected number of additional matched edges obtained by `π : OnlinePolicy` from state
`(h : TreeHistory t, U : Finset (Fin t))` at time `t` through horizon `n` under `P : GrowthLaw`. -/
noncomputable def policyContValue (P : GrowthLaw) (π : OnlinePolicy) (n : ℕ) :
    ∀ (t : ℕ), TreeHistory t → Finset (Fin t) → ℝ
  | t, h, U =>
    if t < n then
      ∑ v : Fin t, P.parentProb t h v *
        (if v ∈ U then
          π.acceptProb t h U v *
              (1 + policyContValue P π n (t + 1) (extendHistory h v) (acceptUnmatched U v)) +
            (1 - π.acceptProb t h U v) *
              policyContValue P π n (t + 1) (extendHistory h v) (rejectUnmatched U)
        else
          policyContValue P π n (t + 1) (extendHistory h v) (rejectUnmatched U))
    else 0
termination_by t => n - t

@[simp] theorem policyContValue_of_le (P : GrowthLaw) (π : OnlinePolicy) {n t : ℕ} (hnt : n ≤ t)
    (h : TreeHistory t) (U : Finset (Fin t)) : policyContValue P π n t h U = 0 := by
  rw [policyContValue, ite_eq_right_iff.mpr (fun hlt ↦ (not_lt_of_ge hnt hlt).elim)]

/-- The continuation value of any policy at the terminal time `n` is `0`. -/
theorem policyContValue_self (P : GrowthLaw) (π : OnlinePolicy) (n : ℕ)
    (h : TreeHistory n) (U : Finset (Fin n)) :
    policyContValue P π n n h U = 0 := policyContValue_of_le P π le_rfl h U

theorem policyContValue_of_lt (P : GrowthLaw) (π : OnlinePolicy) {n t : ℕ} (htn : t < n)
    (h : TreeHistory t) (U : Finset (Fin t)) :
    policyContValue P π n t h U =
      ∑ v : Fin t, P.parentProb t h v *
        (if v ∈ U then
          π.acceptProb t h U v *
              (1 + policyContValue P π n (t + 1) (extendHistory h v) (acceptUnmatched U v)) +
            (1 - π.acceptProb t h U v) *
              policyContValue P π n (t + 1) (extendHistory h v) (rejectUnmatched U)
        else
          policyContValue P π n (t + 1) (extendHistory h v) (rejectUnmatched U)) := by
  conv_lhs => rw [policyContValue]
  exact ite_eq_left_iff.mpr (fun hnot ↦ (hnot htn).elim)

theorem policyContValue_nonneg (P : GrowthLaw) (π : OnlinePolicy) (n : ℕ)
    {t : ℕ} (ht2 : 2 ≤ t) (h : TreeHistory t) (U : Finset (Fin t)) :
    0 ≤ policyContValue P π n t h U := by
  by_cases htn : t < n
  · rw [policyContValue_of_lt P π htn]
    refine Finset.sum_nonneg (fun v _ ↦ mul_nonneg (P.parentProb_nonneg ht2 h v) ?_)
    have ht2' : 2 ≤ t + 1 := Nat.le_succ_of_le ht2
    have hacc := policyContValue_nonneg P π n ht2' (extendHistory h v) (acceptUnmatched U v)
    have hrej := policyContValue_nonneg P π n ht2' (extendHistory h v) (rejectUnmatched U)
    split_ifs
    · exact add_nonneg
        (mul_nonneg (π.acceptProb_nonneg t h U v) (by linarith))
        (mul_nonneg (sub_nonneg.mpr (π.acceptProb_le_one t h U v)) hrej)
    · exact hrej
  · rw [policyContValue_of_le P π (le_of_not_gt htn)]
termination_by n - t

/-- Expected total number of matched edges `\mathbb{E}_P |M_n^\pi|` produced by `π : OnlinePolicy`
at horizon `n` under `P : GrowthLaw` (defined as `0` for degenerate `n < 2`). -/
noncomputable def expectedMatchingCard (P : GrowthLaw) (π : OnlinePolicy) (n : ℕ) : ℝ :=
  if 2 ≤ n then
    π.seedProb * (1 + policyContValue P π n 2 initHistory ∅) +
      (1 - π.seedProb) * policyContValue P π n 2 initHistory Finset.univ
  else 0

theorem expectedMatchingCard_def (P : GrowthLaw) (π : OnlinePolicy) {n : ℕ} (hn : 2 ≤ n) :
    expectedMatchingCard P π n =
      π.seedProb * (1 + policyContValue P π n 2 initHistory ∅) +
        (1 - π.seedProb) * policyContValue P π n 2 initHistory Finset.univ := by
  unfold expectedMatchingCard
  exact ite_eq_left_iff.mpr (fun hnot ↦ (hnot hn).elim)

@[simp]
theorem expectedMatchingCard_of_lt (P : GrowthLaw) (π : OnlinePolicy) {n : ℕ} (hn : n < 2) :
    expectedMatchingCard P π n = 0 := by
  unfold expectedMatchingCard
  exact ite_eq_right_iff.mpr (fun hle ↦ (not_le_of_gt hn hle).elim)

private lemma expect_matchCard_add_policyContValue (P : GrowthLaw) (π : DetOnlinePolicy) (n : ℕ) :
    ∀ {t : ℕ}, 2 ≤ t → t ≤ n →
      P.expect (fun h : TreeHistory t ↦
        (matchCard π h : ℝ) + policyContValue P π.toOnlinePolicy n t h (unmatchedVerts π h)) =
      P.expect (fun h : TreeHistory n ↦ (matchCard π h : ℝ))
  | t, ht2, htn => by
    rcases eq_or_lt_of_le htn with rfl | hlt
    · simp
    · have ih := expect_matchCard_add_policyContValue P π n
        (Nat.le_succ_of_le ht2) (Nat.succ_le_of_lt hlt)
      rw [← ih, expect_succ ht2]
      refine congrArg P.expect (funext fun h ↦ ?_)
      have hsplit :
          ∑ p : Fin t, P.parentProb t h p *
            ((matchCard π (extendHistory h p) : ℝ) +
              policyContValue P π.toOnlinePolicy n (t + 1) (extendHistory h p)
                (unmatchedVerts π (extendHistory h p))) =
          (matchCard π h : ℝ) +
            policyContValue P π.toOnlinePolicy n t h (unmatchedVerts π h) := by
        rw [policyContValue_of_lt P π.toOnlinePolicy hlt]
        have hsum :
            ∑ p : Fin t, P.parentProb t h p * (matchCard π h : ℝ) = (matchCard π h : ℝ) := by
          rw [← Finset.sum_mul, P.sum_parentProb ht2 h, one_mul]
        rw [← hsum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun p _ ↦ ?_)
        rw [matchCard_extendHistory π ht2 h p, unmatchedVerts_extendHistory π ht2 h p]
        by_cases hpU : p ∈ unmatchedVerts π h
        · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hpU).elim)]
          by_cases hdec : π.acceptDec t h (unmatchedVerts π h) p = true
          · simp [hpU, hdec]; ring
          · simp [hpU, hdec]; ring
        · simp [hpU]; ring
      exact hsplit.symm
termination_by t _ _ => n - t

/-- Exact bridge between the forward path-expectation of `matchCard` for a deterministic policy and
its backward DP value `expectedMatchingCard`. -/
theorem expect_matchCard_eq_expectedMatchingCard (P : GrowthLaw) (π : DetOnlinePolicy)
    (n : ℕ) :
    P.expect (fun h : TreeHistory n ↦ (matchCard π h : ℝ)) =
      expectedMatchingCard P π.toOnlinePolicy n := by
  by_cases hn : 2 ≤ n
  · have htwo := expect_matchCard_add_policyContValue P π n le_rfl hn
    rw [expect_two] at htwo
    rw [← htwo, expectedMatchingCard_def P π.toOnlinePolicy hn, matchCard_init, unmatchedVerts_init,
      DetOnlinePolicy.toOnlinePolicy_seedProb]
    by_cases hseed : π.seedDec = true <;> simp [hseed]
  · have hnlt : n < 2 := lt_of_not_ge hn
    rw [expectedMatchingCard_of_lt P π.toOnlinePolicy hnlt]
    have hzero : ∀ h : TreeHistory n, matchCard π h = 0 := by
      intro h
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hnlt) with rfl | rfl <;>
        simp
    simp [hzero]

/-- True-model optimal expected continuation value from `(h : TreeHistory t, U : Finset (Fin t))`
at time `t` through horizon `n` under `P : GrowthLaw`. -/
noncomputable def optContValue (P : GrowthLaw) (n : ℕ) :
    ∀ (t : ℕ), TreeHistory t → Finset (Fin t) → ℝ
  | t, h, U =>
    if t < n then
      ∑ v : Fin t, P.parentProb t h v *
        (if v ∈ U then
          max (1 + optContValue P n (t + 1) (extendHistory h v) (acceptUnmatched U v))
            (optContValue P n (t + 1) (extendHistory h v) (rejectUnmatched U))
        else
          optContValue P n (t + 1) (extendHistory h v) (rejectUnmatched U))
    else 0
termination_by t => n - t

@[simp] theorem optContValue_of_le (P : GrowthLaw) {n t : ℕ} (hnt : n ≤ t)
    (h : TreeHistory t) (U : Finset (Fin t)) : optContValue P n t h U = 0 := by
  rw [optContValue, ite_eq_right_iff.mpr (fun hlt ↦ (not_lt_of_ge hnt hlt).elim)]

/-- The optimal continuation value at the terminal time `n` is `0`. -/
theorem optContValue_self (P : GrowthLaw) (n : ℕ)
    (h : TreeHistory n) (U : Finset (Fin n)) :
    optContValue P n n h U = 0 := optContValue_of_le P le_rfl h U

theorem optContValue_of_lt (P : GrowthLaw) {n t : ℕ} (htn : t < n)
    (h : TreeHistory t) (U : Finset (Fin t)) :
    optContValue P n t h U =
      ∑ v : Fin t, P.parentProb t h v *
        (if v ∈ U then
          max (1 + optContValue P n (t + 1) (extendHistory h v) (acceptUnmatched U v))
            (optContValue P n (t + 1) (extendHistory h v) (rejectUnmatched U))
        else
          optContValue P n (t + 1) (extendHistory h v) (rejectUnmatched U)) := by
  conv_lhs => rw [optContValue]
  exact ite_eq_left_iff.mpr (fun hnot ↦ (hnot htn).elim)

/-- Dynamic-programming optimal expected matching size at time `2` under `P : GrowthLaw`
(defined as `0` for degenerate `n < 2`). -/
noncomputable def optInitValue (P : GrowthLaw) (n : ℕ) : ℝ :=
  if 2 ≤ n then
    max (1 + optContValue P n 2 initHistory ∅) (optContValue P n 2 initHistory Finset.univ)
  else 0

theorem optInitValue_def (P : GrowthLaw) {n : ℕ} (hn : 2 ≤ n) :
    optInitValue P n =
      max (1 + optContValue P n 2 initHistory ∅)
        (optContValue P n 2 initHistory Finset.univ) := by
  unfold optInitValue
  exact ite_eq_left_iff.mpr (fun hnot ↦ (hnot hn).elim)

@[simp]
theorem optInitValue_of_lt (P : GrowthLaw) {n : ℕ} (hn : n < 2) : optInitValue P n = 0 := by
  unfold optInitValue
  exact ite_eq_right_iff.mpr (fun hle ↦ (not_le_of_gt hn hle).elim)

private lemma convex_le_max {a x y X Y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hx : x ≤ X) (hy : y ≤ Y) : a * x + (1 - a) * y ≤ max X Y := by
  have hX : x ≤ max X Y := le_trans hx (le_max_left X Y)
  have hY : y ≤ max X Y := le_trans hy (le_max_right X Y)
  nlinarith

private lemma ite_convex_eq_max (X Y : ℝ) :
    (if Y ≤ X then (1 : ℝ) else 0) * X + (1 - if Y ≤ X then (1 : ℝ) else 0) * Y = max X Y := by
  by_cases h : Y ≤ X <;> simp [h, le_of_not_ge]

/-- For every nonanticipating policy `π`, the continuation value from any state at `t ≥ 2` is
bounded above by the true-model optimal continuation value. -/
theorem policyContValue_le_optContValue (P : GrowthLaw) (π : OnlinePolicy) (n : ℕ)
    {t : ℕ} (ht2 : 2 ≤ t) (h : TreeHistory t) (U : Finset (Fin t)) :
    policyContValue P π n t h U ≤ optContValue P n t h U := by
  by_cases htn : t < n
  · rw [policyContValue_of_lt P π htn, optContValue_of_lt P htn]
    refine Finset.sum_le_sum (fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (P.parentProb_nonneg ht2 h v))
    have ht2' : 2 ≤ t + 1 := Nat.le_succ_of_le ht2
    have hrej := policyContValue_le_optContValue P π n ht2' (extendHistory h v) (rejectUnmatched U)
    split_ifs with hv
    · have hacc := policyContValue_le_optContValue P π n ht2'
        (extendHistory h v) (acceptUnmatched U v)
      exact convex_le_max (π.acceptProb_nonneg t h U v) (π.acceptProb_le_one t h U v)
        (by linarith) hrej
    · exact hrej
  · simp [le_of_not_gt htn]
termination_by n - t

/-- For every nonanticipating policy `π`, the expected matching cardinality is bounded above by the
dynamic-programming initial value `optInitValue P n`. -/
theorem expectedMatchingCard_le_optInitValue (P : GrowthLaw) (π : OnlinePolicy) (n : ℕ) :
    expectedMatchingCard P π n ≤ optInitValue P n := by
  by_cases hn : 2 ≤ n
  · rw [expectedMatchingCard_def P π hn, optInitValue_def P hn]
    have h1 := policyContValue_le_optContValue P π n le_rfl initHistory ∅
    have h2 := policyContValue_le_optContValue P π n le_rfl initHistory Finset.univ
    exact convex_le_max π.seedProb_nonneg π.seedProb_le_one (by linarith) h2
  · have hnlt : n < 2 := lt_of_not_ge hn
    rw [expectedMatchingCard_of_lt P π hnlt, optInitValue_of_lt P hnlt]

/-- Canonical deterministic online oracle policy for a known true growth law `P` and horizon `n`. -/
noncomputable def oraclePolicy (P : GrowthLaw) (n : ℕ) : OnlinePolicy where
  seedProb :=
    if optContValue P n 2 initHistory Finset.univ ≤ 1 + optContValue P n 2 initHistory ∅ then 1
    else 0
  seedProb_nonneg := by split_ifs <;> norm_num
  seedProb_le_one := by split_ifs <;> norm_num
  acceptProb t h U v :=
    if optContValue P n (t + 1) (extendHistory h v) (rejectUnmatched U) ≤
        1 + optContValue P n (t + 1) (extendHistory h v) (acceptUnmatched U v) then 1
    else 0
  acceptProb_nonneg _ _ _ _ := by split_ifs <;> norm_num
  acceptProb_le_one _ _ _ _ := by split_ifs <;> norm_num

/-- The canonical oracle policy achieves `optContValue P n t h U` at every state. -/
@[simp]
theorem policyContValue_oraclePolicy (P : GrowthLaw) (n t : ℕ)
    (h : TreeHistory t) (U : Finset (Fin t)) :
    policyContValue P (oraclePolicy P n) n t h U = optContValue P n t h U := by
  by_cases htn : t < n
  · rw [policyContValue_of_lt P (oraclePolicy P n) htn, optContValue_of_lt P htn]
    refine Finset.sum_congr rfl (fun v _ ↦ congrArg (P.parentProb t h v * ·) ?_)
    have hrej := policyContValue_oraclePolicy P n (t + 1) (extendHistory h v) (rejectUnmatched U)
    split_ifs with hv
    · have hacc := policyContValue_oraclePolicy P n (t + 1)
        (extendHistory h v) (acceptUnmatched U v)
      change (if optContValue P n (t + 1) (extendHistory h v) (rejectUnmatched U) ≤
            1 + optContValue P n (t + 1) (extendHistory h v) (acceptUnmatched U v) then (1 : ℝ)
          else 0) * (1 + policyContValue P (oraclePolicy P n) n (t + 1)
            (extendHistory h v) (acceptUnmatched U v)) +
        (1 - if optContValue P n (t + 1) (extendHistory h v) (rejectUnmatched U) ≤
            1 + optContValue P n (t + 1) (extendHistory h v) (acceptUnmatched U v) then (1 : ℝ)
          else 0) * policyContValue P (oraclePolicy P n) n (t + 1)
            (extendHistory h v) (rejectUnmatched U) = _
      rw [hacc, hrej]; exact ite_convex_eq_max _ _
    · exact hrej
  · simp [le_of_not_gt htn]
termination_by n - t

/-- The canonical oracle policy achieves `optInitValue P n`. -/
@[simp]
theorem expectedMatchingCard_oraclePolicy (P : GrowthLaw) (n : ℕ) :
    expectedMatchingCard P (oraclePolicy P n) n = optInitValue P n := by
  by_cases hn : 2 ≤ n
  · rw [expectedMatchingCard_def P _ hn, optInitValue_def P hn, policyContValue_oraclePolicy,
      policyContValue_oraclePolicy]
    change (if optContValue P n 2 initHistory Finset.univ ≤
          1 + optContValue P n 2 initHistory ∅ then (1 : ℝ) else 0) *
        (1 + optContValue P n 2 initHistory ∅) +
      (1 - if optContValue P n 2 initHistory Finset.univ ≤
          1 + optContValue P n 2 initHistory ∅ then (1 : ℝ) else 0) *
        optContValue P n 2 initHistory Finset.univ = _
    exact ite_convex_eq_max _ _
  · have hnlt : n < 2 := lt_of_not_ge hn
    rw [expectedMatchingCard_of_lt P _ hnlt, optInitValue_of_lt P hnlt]

/-- The true-model optimal continuation value is nonnegative for `t ≥ 2`. -/
theorem optContValue_nonneg (P : GrowthLaw) (n : ℕ) {t : ℕ} (ht2 : 2 ≤ t)
    (h : TreeHistory t) (U : Finset (Fin t)) : 0 ≤ optContValue P n t h U := by
  by_cases htn : t < n
  · rw [optContValue_of_lt P htn]
    refine Finset.sum_nonneg (fun v _ ↦ mul_nonneg (P.parentProb_nonneg ht2 h v) ?_)
    have hrej := optContValue_nonneg P n (Nat.le_succ_of_le ht2)
      (extendHistory h v) (rejectUnmatched U)
    split_ifs
    · exact le_trans hrej (le_max_right _ _)
    · exact hrej
  · simp [le_of_not_gt htn]
termination_by n - t

/-- Additional unmatched vertices cannot decrease the optimal continuation value `optContValue`. -/
theorem optContValue_mono_unmatched (P : GrowthLaw) (n : ℕ) {t : ℕ} (ht2 : 2 ≤ t)
    (h : TreeHistory t) {U₁ U₂ : Finset (Fin t)} (hU : U₁ ⊆ U₂) :
    optContValue P n t h U₁ ≤ optContValue P n t h U₂ := by
  by_cases htn : t < n
  · rw [optContValue_of_lt P htn, optContValue_of_lt P htn]
    refine Finset.sum_le_sum (fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (P.parentProb_nonneg ht2 h v))
    have ht2' : 2 ≤ t + 1 := Nat.le_succ_of_le ht2
    have hrej := optContValue_mono_unmatched P n ht2'
      (extendHistory h v) (rejectUnmatched_mono hU)
    by_cases hv1 : v ∈ U₁
    · have hv2 : v ∈ U₂ := hU hv1
      rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hv1).elim),
        ite_eq_left_iff.mpr (fun hnot ↦ (hnot hv2).elim)]
      have hacc := optContValue_mono_unmatched P n ht2'
        (extendHistory h v) (acceptUnmatched_mono hU v)
      exact max_le_max (by linarith) hrej
    · rw [ite_eq_right_iff.mpr (fun hmem ↦ (hv1 hmem).elim)]
      by_cases hv2 : v ∈ U₂
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hv2).elim)]
        exact le_trans hrej (le_max_right _ _)
      · rw [ite_eq_right_iff.mpr (fun hmem ↦ (hv2 hmem).elim)]; exact hrej
  · simp [le_of_not_gt htn]
termination_by n - t

/-- The optimal continuation value from time `t ≥ 2` to horizon `n` is at most `n - t`. -/
theorem optContValue_le_sub (P : GrowthLaw) (n : ℕ) {t : ℕ} (ht2 : 2 ≤ t)
    (h : TreeHistory t) (U : Finset (Fin t)) :
    optContValue P n t h U ≤ ((n - t : ℕ) : ℝ) := by
  by_cases htn : t < n
  · rw [optContValue_of_lt P htn]
    have hstep : ∀ v : Fin t,
        (if v ∈ U then
          max (1 + optContValue P n (t + 1) (extendHistory h v) (acceptUnmatched U v))
            (optContValue P n (t + 1) (extendHistory h v) (rejectUnmatched U))
        else optContValue P n (t + 1) (extendHistory h v) (rejectUnmatched U)) ≤
        ((n - t : ℕ) : ℝ) := by
      intro v
      have ht2' : 2 ≤ t + 1 := Nat.le_succ_of_le ht2
      have hrej := optContValue_le_sub P n ht2' (extendHistory h v) (rejectUnmatched U)
      have hacc := optContValue_le_sub P n ht2' (extendHistory h v) (acceptUnmatched U v)
      have hsub : (1 : ℝ) + ((n - (t + 1) : ℕ) : ℝ) = ((n - t : ℕ) : ℝ) := by
        have : n - t = (n - (t + 1)) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]; ring
      split_ifs <;> [exact max_le (by linarith) (by linarith); linarith]
    calc
      ∑ v : Fin t, P.parentProb t h v *
          (if v ∈ U then
            max (1 + optContValue P n (t + 1) (extendHistory h v) (acceptUnmatched U v))
              (optContValue P n (t + 1) (extendHistory h v) (rejectUnmatched U))
          else optContValue P n (t + 1) (extendHistory h v) (rejectUnmatched U))
        ≤ ∑ v : Fin t, P.parentProb t h v * ((n - t : ℕ) : ℝ) :=
          Finset.sum_le_sum (fun v _ ↦
            mul_le_mul_of_nonneg_left (hstep v) (P.parentProb_nonneg ht2 h v))
      _ = ((n - t : ℕ) : ℝ) := by rw [← Finset.sum_mul, P.sum_parentProb ht2, one_mul]
  · simp [le_of_not_gt htn]
termination_by n - t

end Papers.arxiv_2609_40077

end
