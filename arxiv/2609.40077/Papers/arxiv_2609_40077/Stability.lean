module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_40077.Bellman

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Stability of Online Matching in Growing Trees Under Misspecified Growth Laws

This module formalizes Section 3 of Gałązka and Wdowicka, *Robust and Learned Online Matching in
Growing Trees* (`arXiv:2609.40077v1`), proved under standard Lean axioms.

We prove that the degree-threshold policy induced by any deterministic affine attachment forecast
is stable under an arbitrary exogenous true growth law, with regret bounded by twice the
cumulative expected conditional total-variation distance between the true law and the forecast:

1. **Unit-span continuation scores**: `contIncrement`, `contBase`, and `contScore` decompose the
   one-step post-arrival Bellman continuation score into a parent-independent base term plus a
   degree-dependent increment bounded in `[0, 1]`, implying that `contScore` has span at most `1`
   across candidate parents.
2. **Conditional suffix total-variation error and one-step Bellman drift**: `suffixTVError` defines
   the conditional expected future total-variation error from any time-`k` history, satisfying the
   tower identity `expect_suffixTVError` and bounding the two-sided gap between true-law optimal
   continuation `optContValue`, the forecast Bellman potential `bellmanValue`, and the threshold
   policy continuation `policyContValue P (thresholdPolicy Q)`.
3. **Two-sided model-error and regret bounds**: `optOn_le_bellmanInitValue_add_cumTVError`,
   `bellmanInitValue_sub_cumTVError_le_expectedMatchingCard_thresholdPolicy`,
   `onlineRegret_nonneg`, and `onlineRegret_le_two_mul_cumTVError` establish the global model-error
   bound `0 ≤ onlineRegret n P Q ≤ 2 * cumTVError n P Q.toGrowthLaw`.

## Main declarations

* `Papers.arxiv_2609_40077.contIncrement`, `Papers.arxiv_2609_40077.contBase`,
  `Papers.arxiv_2609_40077.contScore`: post-arrival Bellman increment `h_t(d)`,
  parent-independent base `C`, and continuation score `G_t(v)`.
* `Papers.arxiv_2609_40077.contIncrement_nonneg`,
  `Papers.arxiv_2609_40077.contIncrement_le_one`, `Papers.arxiv_2609_40077.contScore_eq`,
  `Papers.arxiv_2609_40077.contScore_sub_le_one`,
  `Papers.arxiv_2609_40077.abs_contScore_sub_le_one`: unit-span continuation decomposition and
  bounds.
* `Papers.arxiv_2609_40077.suffixTVError`, `Papers.arxiv_2609_40077.expect_suffixTVError`,
  `Papers.arxiv_2609_40077.suffixTVError_two_eq_cumTVError`: conditional suffix total-variation
  error and its unconditional expectation.
* `Papers.arxiv_2609_40077.abs_sum_parentProb_contScore_sub_bellmanValue_le`: one-step Bellman
  drift bound under finite total-variation distance.
* `Papers.arxiv_2609_40077.optContValue_le_bellmanValue_add_suffixTVError`,
  `Papers.arxiv_2609_40077.bellmanValue_sub_suffixTVError_le_policyContValue_thresholdPolicy`,
  and `optContValue_sub_policyContValue_thresholdPolicy_le_two_mul_suffixTVError`: two-sided
  conditional suffix continuation bounds.
* `Papers.arxiv_2609_40077.optOn_le_bellmanInitValue_add_cumTVError`,
  `bellmanInitValue_sub_cumTVError_le_expectedMatchingCard_thresholdPolicy`,
  `Papers.arxiv_2609_40077.onlineRegret_nonneg`, and
  `Papers.arxiv_2609_40077.onlineRegret_le_two_mul_cumTVError`: two-sided global model-error
  and online regret bounds.

## Source correspondence

* `\label{sec:stability}` (Section 3): unit-span continuation decomposition, conditional suffix
  error, and two-sided model-error regret bounds.
* `\label{lem:span}` (Lemma 3.1): `contIncrement_nonneg`, `contIncrement_le_one`,
  `contBase_le_contScore`, `contScore_le_contBase_add_one`, `contScore_sub_le_one`,
  `abs_contScore_sub_le_one`.
* `\label{eq:G}`: `contIncrement`, `contBase`, `contScore`, `contScore_eq`.
* `\label{thm:robust}` (Theorem 3.2): `onlineRegret_nonneg`,
  `onlineRegret_le_two_mul_cumTVError`, `onlineRegret_le_two_mul_sub_of_tvDist_le`.
* `\label{eq:robust}`: `onlineRegret_nonneg`, `onlineRegret_le_two_mul_cumTVError`.
* `\label{eq:two-sided}`: `optOn_le_bellmanInitValue_add_cumTVError`,
  `bellmanInitValue_sub_cumTVError_le_expectedMatchingCard_thresholdPolicy`.
* `\label{eq:increment}`: `abs_sum_parentProb_contScore_sub_bellmanValue_le`.
* `\label{cor:suffix}` (Corollary 3.3): `suffixTVError`,
  `optContValue_le_bellmanValue_add_suffixTVError`,
  `bellmanValue_sub_suffixTVError_le_policyContValue_thresholdPolicy`,
  `optContValue_sub_policyContValue_thresholdPolicy_le_two_mul_suffixTVError`,
  `optContValue_sub_policyContValue_thresholdPolicy_le_of_tvDist_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Unit-span continuation decomposition -/

/-- The degree-dependent post-arrival Bellman increment
`h_t(d) = \max\{b_{t+1}(d+1), 1 - b_{t+1}(1)\} - b_{t+1}(d)` under an affine forecast `Q`. -/
noncomputable def contIncrement {n : ℕ} (Q : AffineForecast n) (t d : ℕ) : ℝ :=
  max (bellmanB Q (t + 1) (d + 1)) (1 - bellmanB Q (t + 1) 1) - bellmanB Q (t + 1) d

/-- Definitional expansion of `contIncrement`. -/
theorem contIncrement_def {n : ℕ} (Q : AffineForecast n) (t d : ℕ) :
    contIncrement Q t d =
      max (bellmanB Q (t + 1) (d + 1)) (1 - bellmanB Q (t + 1) 1) -
        bellmanB Q (t + 1) d := by
  unfold contIncrement; rfl

/-- For every legal degree `1 ≤ d < t` at step `2 ≤ t < n`, the post-arrival Bellman increment
`contIncrement Q t d` is nonnegative. -/
theorem contIncrement_nonneg {n : ℕ} (Q : AffineForecast n) {t d : ℕ}
    (ht2 : 2 ≤ t) (htn : t < n) (hd1 : 1 ≤ d) (hdt : d < t) :
    0 ≤ contIncrement Q t d := by
  rw [contIncrement_def]
  have hmono : bellmanB Q (t + 1) d ≤ bellmanB Q (t + 1) (d + 1) :=
    bellmanB_mono Q (Nat.le_succ_of_le ht2) (Nat.succ_le_of_lt htn)
      hd1 (Nat.le_succ d) (Nat.succ_lt_succ hdt)
  have hle : bellmanB Q (t + 1) d ≤
      max (bellmanB Q (t + 1) (d + 1)) (1 - bellmanB Q (t + 1) 1) :=
    le_trans hmono (le_max_left _ _)
  linarith

/-- For every legal degree `1 ≤ d < t` at step `2 ≤ t < n`, the post-arrival Bellman increment
`contIncrement Q t d` is at most `1`. -/
theorem contIncrement_le_one {n : ℕ} (Q : AffineForecast n) {t d : ℕ}
    (ht2 : 2 ≤ t) (htn : t < n) (hd1 : 1 ≤ d) (hdt : d < t) :
    contIncrement Q t d ≤ 1 := by
  rw [contIncrement_def]
  have ht2' : 2 ≤ t + 1 := Nat.le_succ_of_le ht2
  have htn' : t + 1 ≤ n := Nat.succ_le_of_lt htn
  have hbd0 := bellmanB_nonneg Q ht2' htn' hd1 (Nat.lt_succ_of_lt hdt)
  have hbd1 := bellmanB_le_one Q ht2' htn' (by omega) (Nat.succ_lt_succ hdt)
  have hb1 := bellmanB_nonneg Q ht2' htn' le_rfl (by omega)
  have hmax : max (bellmanB Q (t + 1) (d + 1)) (1 - bellmanB Q (t + 1) 1) ≤ 1 :=
    max_le hbd1 (by linarith)
  linarith

/-- The parent-independent base term
`C = c_{t+1} + b_{t+1}(1) + ∑_{u ∈ U} b_{t+1}(d_t(u))` in the post-arrival Bellman continuation
score. -/
noncomputable def contBase {n : ℕ} (Q : AffineForecast n) (t : ℕ) (h : TreeHistory t)
    (U : Finset (Fin t)) : ℝ :=
  bellmanC Q (t + 1) + bellmanB Q (t + 1) 1 + ∑ u ∈ U, bellmanB Q (t + 1) (deg h u)

/-- Definitional expansion of `contBase`. -/
theorem contBase_def {n : ℕ} (Q : AffineForecast n) (t : ℕ) (h : TreeHistory t)
    (U : Finset (Fin t)) :
    contBase Q t h U =
      bellmanC Q (t + 1) + bellmanB Q (t + 1) 1 +
        ∑ u ∈ U, bellmanB Q (t + 1) (deg h u) := by
  unfold contBase; rfl

/-- The post-arrival Bellman continuation score `G_t(v)`: the maximum of immediate reward plus next
Bellman potential `bellmanValue Q (t + 1)` after parent `v : Fin t` is revealed at state `(h, U)`.
-/
noncomputable def contScore {n : ℕ} (Q : AffineForecast n) (t : ℕ) (h : TreeHistory t)
    (U : Finset (Fin t)) (v : Fin t) : ℝ :=
  if v ∈ U then
    max (1 + bellmanValue Q (t + 1) (extendHistory h v) (acceptUnmatched U v))
      (bellmanValue Q (t + 1) (extendHistory h v) (rejectUnmatched U))
  else
    bellmanValue Q (t + 1) (extendHistory h v) (rejectUnmatched U)

/-- Definitional expansion of `contScore`. -/
theorem contScore_def {n : ℕ} (Q : AffineForecast n) (t : ℕ) (h : TreeHistory t)
    (U : Finset (Fin t)) (v : Fin t) :
    contScore Q t h U v =
      if v ∈ U then
        max (1 + bellmanValue Q (t + 1) (extendHistory h v) (acceptUnmatched U v))
          (bellmanValue Q (t + 1) (extendHistory h v) (rejectUnmatched U))
      else
        bellmanValue Q (t + 1) (extendHistory h v) (rejectUnmatched U) := by
  unfold contScore; rfl

/-- Decomposition of the post-arrival Bellman continuation score `contScore Q t h U v` into the
parent-independent base `contBase Q t h U` plus the indicator of `v ∈ U` times
`contIncrement Q t (deg h v)`. -/
theorem contScore_eq {n : ℕ} (Q : AffineForecast n) {t : ℕ} (ht2 : 2 ≤ t)
    (h : TreeHistory t) (U : Finset (Fin t)) (v : Fin t) :
    contScore Q t h U v =
      contBase Q t h U + if v ∈ U then contIncrement Q t (deg h v) else 0 := by
  rw [contScore_def, contBase_def, contIncrement_def]
  by_cases hv : v ∈ U
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hv).elim),
      ite_eq_left_iff.mpr (fun hnot ↦ (hnot hv).elim),
      one_add_bellmanValue_extendHistory_accept_of_mem Q ht2 h U hv,
      bellmanValue_extendHistory_reject_of_mem Q ht2 h U hv]
    rcases le_total (1 - bellmanB Q (t + 1) 1) (bellmanB Q (t + 1) (deg h v + 1)) with hle | hle
    · rw [max_eq_right (by linarith), max_eq_left hle]; ring
    · rw [max_eq_left (by linarith), max_eq_right hle]; ring
  · rw [ite_eq_right_iff.mpr (fun hmem ↦ (hv hmem).elim),
      ite_eq_right_iff.mpr (fun hmem ↦ (hv hmem).elim),
      bellmanValue_extendHistory_reject_of_notMem Q ht2 h U hv, add_zero]

/-- For every candidate parent `v : Fin t` at step `2 ≤ t < n`, the continuation score
`contScore Q t h U v` is at least `contBase Q t h U`. -/
theorem contBase_le_contScore {n : ℕ} (Q : AffineForecast n) {t : ℕ}
    (ht2 : 2 ≤ t) (htn : t < n) (h : TreeHistory t) (U : Finset (Fin t)) (v : Fin t) :
    contBase Q t h U ≤ contScore Q t h U v := by
  rw [contScore_eq Q ht2 h U v]
  split_ifs
  · have hinc := contIncrement_nonneg Q ht2 htn (deg_pos ht2 h v) (deg_lt ht2 h v)
    linarith
  · linarith

/-- For every candidate parent `v : Fin t` at step `2 ≤ t < n`, the continuation score
`contScore Q t h U v` is at most `contBase Q t h U + 1`. -/
theorem contScore_le_contBase_add_one {n : ℕ} (Q : AffineForecast n) {t : ℕ}
    (ht2 : 2 ≤ t) (htn : t < n) (h : TreeHistory t) (U : Finset (Fin t)) (v : Fin t) :
    contScore Q t h U v ≤ contBase Q t h U + 1 := by
  rw [contScore_eq Q ht2 h U v]
  split_ifs
  · have hinc := contIncrement_le_one Q ht2 htn (deg_pos ht2 h v) (deg_lt ht2 h v)
    linarith
  · linarith

/-- Unit-span property: for any two candidate parents `u, v : Fin t` at step `2 ≤ t < n`,
the difference `contScore Q t h U u - contScore Q t h U v` is at most `1`. -/
theorem contScore_sub_le_one {n : ℕ} (Q : AffineForecast n) {t : ℕ}
    (ht2 : 2 ≤ t) (htn : t < n) (h : TreeHistory t) (U : Finset (Fin t)) (u v : Fin t) :
    contScore Q t h U u - contScore Q t h U v ≤ 1 := by
  have hu := contScore_le_contBase_add_one Q ht2 htn h U u
  have hv := contBase_le_contScore Q ht2 htn h U v
  linarith

/-- Unit-span property in absolute value: for any two candidate parents `u, v : Fin t` at step
`2 ≤ t < n`, `|contScore Q t h U u - contScore Q t h U v| ≤ 1`. -/
theorem abs_contScore_sub_le_one {n : ℕ} (Q : AffineForecast n) {t : ℕ}
    (ht2 : 2 ≤ t) (htn : t < n) (h : TreeHistory t) (U : Finset (Fin t)) (u v : Fin t) :
    |contScore Q t h U u - contScore Q t h U v| ≤ 1 := by
  rw [abs_le]
  have h1 := contScore_sub_le_one Q ht2 htn h U u v
  have h2 := contScore_sub_le_one Q ht2 htn h U v u
  constructor <;> linarith

/-! ### 2. Conditional suffix total-variation error and one-step Bellman drift -/

/-- Conditional expected cumulative total-variation error
`\mathbb{E}_P[\sum_{s=t}^{n-1} e_s(\mathcal{H}_s) \mid \mathcal{H}_t = h]` from a time-`t` history
`h : TreeHistory t` through horizon `n`. -/
noncomputable def suffixTVError (P Q : GrowthLaw) (n : ℕ) :
    ∀ (t : ℕ), TreeHistory t → ℝ
  | t, h =>
    if t < n then
      ProbabilityTheory.finTvDist (P.parentProb t h) (Q.parentProb t h) +
        ∑ v : Fin t, P.parentProb t h v * suffixTVError P Q n (t + 1) (extendHistory h v)
    else 0
termination_by t => n - t

/-- Definitional expansion of `suffixTVError`. -/
theorem suffixTVError_def (P Q : GrowthLaw) (n t : ℕ) (h : TreeHistory t) :
    suffixTVError P Q n t h =
      if t < n then
        ProbabilityTheory.finTvDist (P.parentProb t h) (Q.parentProb t h) +
          ∑ v : Fin t, P.parentProb t h v * suffixTVError P Q n (t + 1) (extendHistory h v)
      else 0 := by
  rw [suffixTVError]

/-- Beyond the horizon (`n ≤ t`), the conditional suffix total-variation error vanishes. -/
@[simp]
theorem suffixTVError_of_le (P Q : GrowthLaw) {n t : ℕ} (hnt : n ≤ t) (h : TreeHistory t) :
    suffixTVError P Q n t h = 0 := by
  rw [suffixTVError_def, ite_eq_right_iff.mpr (fun hlt ↦ (not_lt_of_ge hnt hlt).elim)]

/-- At the terminal horizon `n`, the conditional suffix total-variation error vanishes. -/
theorem suffixTVError_self_horizon (P Q : GrowthLaw) (n : ℕ) (h : TreeHistory n) :
    suffixTVError P Q n n h = 0 :=
  suffixTVError_of_le P Q le_rfl h

/-- One-step recursive unfolding of `suffixTVError` for `t < n`. -/
theorem suffixTVError_of_lt (P Q : GrowthLaw) {n t : ℕ} (htn : t < n) (h : TreeHistory t) :
    suffixTVError P Q n t h =
      ProbabilityTheory.finTvDist (P.parentProb t h) (Q.parentProb t h) +
        ∑ v : Fin t, P.parentProb t h v * suffixTVError P Q n (t + 1) (extendHistory h v) := by
  rw [suffixTVError_def]
  exact ite_eq_left_iff.mpr (fun hnot ↦ (hnot htn).elim)

/-- The conditional suffix total-variation error is nonnegative from any history at `t ≥ 2`. -/
theorem suffixTVError_nonneg (P Q : GrowthLaw) (n : ℕ) {t : ℕ} (ht2 : 2 ≤ t)
    (h : TreeHistory t) : 0 ≤ suffixTVError P Q n t h := by
  by_cases htn : t < n
  · rw [suffixTVError_of_lt P Q htn]
    refine add_nonneg (ProbabilityTheory.finTvDist_nonneg _ _) (Finset.sum_nonneg (fun v _ ↦ ?_))
    exact mul_nonneg (P.parentProb_nonneg ht2 h v)
      (suffixTVError_nonneg P Q n (Nat.le_succ_of_le ht2) (extendHistory h v))
  · simp [le_of_not_gt htn]
termination_by n - t

/-- Tower identity for `suffixTVError`: the unconditional expectation under `P` of
`suffixTVError P Q n k` at time `2 ≤ k ≤ n` equals the sum of expected step total-variation errors
over `t ∈ Finset.Ico k n`. -/
theorem expect_suffixTVError {P Q : GrowthLaw} {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    P.expect (suffixTVError P Q n k) =
      ∑ t ∈ Finset.Ico k n,
        P.expect (fun h : TreeHistory t ↦
          ProbabilityTheory.finTvDist (P.parentProb t h) (Q.parentProb t h)) := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · have h0 : suffixTVError P Q k k = fun _ ↦ 0 := funext (suffixTVError_of_le P Q le_rfl)
    rw [h0, expect_zero, Finset.Ico_self, Finset.sum_empty]
  · have hfun : suffixTVError P Q n k =
        fun h : TreeHistory k ↦
          ProbabilityTheory.finTvDist (P.parentProb k h) (Q.parentProb k h) +
            ∑ v : Fin k, P.parentProb k h v *
              suffixTVError P Q n (k + 1) (extendHistory h v) :=
      funext (suffixTVError_of_lt P Q hlt)
    have hIco : Finset.Ico k n = insert k (Finset.Ico (k + 1) n) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotMem : k ∉ Finset.Ico (k + 1) n := by simp
    rw [hfun, expect_add, ← expect_succ hk2 P (suffixTVError P Q n (k + 1)),
      expect_suffixTVError (Nat.le_succ_of_le hk2) (Nat.succ_le_of_lt hlt),
      hIco, Finset.sum_insert hnotMem]
termination_by n - k

/-- At the initial time `k = 2`, the suffix total-variation error from `initHistory` coincides with
the global cumulative expected total-variation error `cumTVError n P Q`. -/
theorem suffixTVError_two_eq_cumTVError (P Q : GrowthLaw) (n : ℕ) :
    suffixTVError P Q n 2 initHistory = cumTVError n P Q := by
  by_cases hn : 2 ≤ n
  · rw [← expect_two P (suffixTVError P Q n 2), expect_suffixTVError le_rfl hn, cumTVError_def]
  · have hle : n ≤ 2 := le_of_not_ge hn
    rw [suffixTVError_of_le P Q hle, cumTVError_def, Finset.Ico_eq_empty (by omega),
      Finset.sum_empty]

/-- One-step Bellman expectation difference bound: under any true law `P` and affine forecast `Q`,
the difference between the conditional expectation of `contScore Q t h U` under `P` and the
forecast Bellman potential `bellmanValue Q t h U` is at most the step finite total-variation
distance `ProbabilityTheory.finTvDist (P.parentProb t h) (Q.toGrowthLaw.parentProb t h)`. -/
theorem abs_sum_parentProb_contScore_sub_bellmanValue_le {n : ℕ} (P : GrowthLaw)
    (Q : AffineForecast n) {t : ℕ} (ht2 : 2 ≤ t) (htn : t < n)
    (h : TreeHistory t) (U : Finset (Fin t)) :
    |∑ v : Fin t, P.parentProb t h v * contScore Q t h U v - bellmanValue Q t h U| ≤
      ProbabilityTheory.finTvDist (P.parentProb t h) (Q.toGrowthLaw.parentProb t h) := by
  have hQ : bellmanValue Q t h U =
      ∑ v : Fin t, Q.toGrowthLaw.parentProb t h v * contScore Q t h U v := by
    rw [← sum_kernel_max_bellmanValue Q ht2 htn h U]
    refine Finset.sum_congr rfl (fun v _ ↦ ?_)
    rw [Q.toGrowthLaw_parentProb ht2 htn h v, contScore_def]
  rw [hQ]
  exact abs_sum_mul_sub_le_finTvDist (P.sum_parentProb ht2 h)
    (Q.toGrowthLaw.sum_parentProb ht2 h)
    (contBase_le_contScore Q ht2 htn h U)
    (contScore_le_contBase_add_one Q ht2 htn h U)

/-- Conditional upper bound on the true-model optimal continuation value: from any state `(h, U)`
at time `2 ≤ k ≤ n`, `optContValue P n k h U` exceeds the forecast Bellman potential
`bellmanValue Q k h U` by at most `suffixTVError P Q.toGrowthLaw n k h`. -/
theorem optContValue_le_bellmanValue_add_suffixTVError {n : ℕ} (P : GrowthLaw)
    (Q : AffineForecast n) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (h : TreeHistory k) (U : Finset (Fin k)) :
    optContValue P n k h U ≤
      bellmanValue Q k h U + suffixTVError P Q.toGrowthLaw n k h := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · simp
  · rw [optContValue_of_lt P hlt, suffixTVError_of_lt P Q.toGrowthLaw hlt]
    have hk2' : 2 ≤ k + 1 := Nat.le_succ_of_le hk2
    have hkn' : k + 1 ≤ n := Nat.succ_le_of_lt hlt
    have hsum :
        ∑ v : Fin k, P.parentProb k h v *
          (if v ∈ U then
            max (1 + optContValue P n (k + 1) (extendHistory h v) (acceptUnmatched U v))
              (optContValue P n (k + 1) (extendHistory h v) (rejectUnmatched U))
          else
            optContValue P n (k + 1) (extendHistory h v) (rejectUnmatched U)) ≤
        (∑ v : Fin k, P.parentProb k h v * contScore Q k h U v) +
          ∑ v : Fin k, P.parentProb k h v *
            suffixTVError P Q.toGrowthLaw n (k + 1) (extendHistory h v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun v _ ↦ ?_)
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (P.parentProb_nonneg hk2 h v)
      have hrej := optContValue_le_bellmanValue_add_suffixTVError P Q hk2' hkn'
        (extendHistory h v) (rejectUnmatched U)
      rw [contScore_def]
      split_ifs with hv
      · have hacc := optContValue_le_bellmanValue_add_suffixTVError P Q hk2' hkn'
          (extendHistory h v) (acceptUnmatched U v)
        refine max_le (le_trans ?_ (add_le_add_left (le_max_left _ _) _))
          (le_trans hrej (add_le_add_left (le_max_right _ _) _))
        linarith
      · exact hrej
    have hdrift := (abs_le.mp
      (abs_sum_parentProb_contScore_sub_bellmanValue_le P Q hk2 hlt h U)).2
    linarith
termination_by n - k

/-- Conditional lower bound on the continuation value of `thresholdPolicy Q`: from any state
`(h, U)` at time `2 ≤ k ≤ n`, `policyContValue P (thresholdPolicy Q) n k h U` is at least
`bellmanValue Q k h U - suffixTVError P Q.toGrowthLaw n k h`. -/
theorem bellmanValue_sub_suffixTVError_le_policyContValue_thresholdPolicy {n : ℕ} (P : GrowthLaw)
    (Q : AffineForecast n) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (h : TreeHistory k) (U : Finset (Fin k)) :
    bellmanValue Q k h U - suffixTVError P Q.toGrowthLaw n k h ≤
      policyContValue P (thresholdPolicy Q) n k h U := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · simp
  · rw [policyContValue_of_lt P (thresholdPolicy Q) hlt, suffixTVError_of_lt P Q.toGrowthLaw hlt]
    have hk2' : 2 ≤ k + 1 := Nat.le_succ_of_le hk2
    have hkn' : k + 1 ≤ n := Nat.succ_le_of_lt hlt
    have hsum :
        (∑ v : Fin k, P.parentProb k h v * contScore Q k h U v) -
          ∑ v : Fin k, P.parentProb k h v *
            suffixTVError P Q.toGrowthLaw n (k + 1) (extendHistory h v) ≤
        ∑ v : Fin k, P.parentProb k h v *
          (if v ∈ U then
            (thresholdPolicy Q).acceptProb k h U v *
                (1 + policyContValue P (thresholdPolicy Q) n (k + 1)
                  (extendHistory h v) (acceptUnmatched U v)) +
              (1 - (thresholdPolicy Q).acceptProb k h U v) *
                policyContValue P (thresholdPolicy Q) n (k + 1)
                  (extendHistory h v) (rejectUnmatched U)
          else
            policyContValue P (thresholdPolicy Q) n (k + 1)
              (extendHistory h v) (rejectUnmatched U)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum (fun v _ ↦ ?_)
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (P.parentProb_nonneg hk2 h v)
      have hrej := bellmanValue_sub_suffixTVError_le_policyContValue_thresholdPolicy P Q hk2' hkn'
        (extendHistory h v) (rejectUnmatched U)
      rw [contScore_def]
      split_ifs with hv
      · have hacc := bellmanValue_sub_suffixTVError_le_policyContValue_thresholdPolicy P Q hk2' hkn'
          (extendHistory h v) (acceptUnmatched U v)
        have hmax := thresholdPolicy_action_eq_max Q hk2 h U hv
        have ha0 := (thresholdPolicy Q).acceptProb_nonneg k h U v
        have ha1 := (thresholdPolicy Q).acceptProb_le_one k h U v
        have h1 := mul_le_mul_of_nonneg_left (by linarith :
          1 + bellmanValue Q (k + 1) (extendHistory h v) (acceptUnmatched U v) -
            suffixTVError P Q.toGrowthLaw n (k + 1) (extendHistory h v) ≤
          1 + policyContValue P (thresholdPolicy Q) n (k + 1)
            (extendHistory h v) (acceptUnmatched U v)) ha0
        have h2 := mul_le_mul_of_nonneg_left hrej
          (by linarith : 0 ≤ 1 - (thresholdPolicy Q).acceptProb k h U v)
        linarith
      · exact hrej
    have hdrift := (abs_le.mp
      (abs_sum_parentProb_contScore_sub_bellmanValue_le P Q hk2 hlt h U)).1
    linarith
termination_by n - k

/-- Conditional suffix regret bound: from any state `(h, U)` at time `2 ≤ k ≤ n`, the continuation
loss of `thresholdPolicy Q` relative to the optimal continuation `optContValue P n k h U` under `P`
is at most `2 * suffixTVError P Q.toGrowthLaw n k h`. -/
theorem optContValue_sub_policyContValue_thresholdPolicy_le_two_mul_suffixTVError {n : ℕ}
    (P : GrowthLaw) (Q : AffineForecast n) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (h : TreeHistory k) (U : Finset (Fin k)) :
    optContValue P n k h U - policyContValue P (thresholdPolicy Q) n k h U ≤
      2 * suffixTVError P Q.toGrowthLaw n k h := by
  have h1 := optContValue_le_bellmanValue_add_suffixTVError P Q hk2 hkn h U
  have h2 := bellmanValue_sub_suffixTVError_le_policyContValue_thresholdPolicy P Q hk2 hkn h U
  linarith

/-- If the step total-variation distance between `P` and `Q` is bounded pathwise by `ε` at every
step `k ≤ t < n`, then `suffixTVError P Q n k h ≤ (n - k) * ε`. -/
theorem suffixTVError_le_sub_mul_of_tvDist_le {P Q : GrowthLaw} {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) {ε : ℝ}
    (hε : ∀ t, k ≤ t → t < n → ∀ h' : TreeHistory t,
      ProbabilityTheory.finTvDist (P.parentProb t h') (Q.parentProb t h') ≤ ε)
    (h : TreeHistory k) :
    suffixTVError P Q n k h ≤ ((n - k : ℕ) : ℝ) * ε := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · simp
  · rw [suffixTVError_of_lt P Q hlt]
    have hstep : ProbabilityTheory.finTvDist (P.parentProb k h) (Q.parentProb k h) ≤ ε :=
      hε k le_rfl hlt h
    have hrec : ∀ v : Fin k,
        suffixTVError P Q n (k + 1) (extendHistory h v) ≤ ((n - (k + 1) : ℕ) : ℝ) * ε := by
      intro v
      exact suffixTVError_le_sub_mul_of_tvDist_le (Nat.le_succ_of_le hk2)
        (Nat.succ_le_of_lt hlt) (fun t hkt htn ↦ hε t (le_trans (Nat.le_succ k) hkt) htn)
        (extendHistory h v)
    have hsum : ∑ v : Fin k, P.parentProb k h v *
        suffixTVError P Q n (k + 1) (extendHistory h v) ≤ ((n - (k + 1) : ℕ) : ℝ) * ε := by
      calc
        ∑ v : Fin k, P.parentProb k h v *
            suffixTVError P Q n (k + 1) (extendHistory h v)
          ≤ ∑ v : Fin k, P.parentProb k h v * (((n - (k + 1) : ℕ) : ℝ) * ε) :=
            Finset.sum_le_sum (fun v _ ↦
              mul_le_mul_of_nonneg_left (hrec v) (P.parentProb_nonneg hk2 h v))
        _ = ((n - (k + 1) : ℕ) : ℝ) * ε := by
            rw [← Finset.sum_mul, P.sum_parentProb hk2 h, one_mul]
    have hsub : ((n - k : ℕ) : ℝ) = ((n - (k + 1) : ℕ) : ℝ) + 1 := by
      have : n - k = (n - (k + 1)) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
    rw [hsub]; linarith
termination_by n - k

/-- Uniform pathwise conditional suffix regret bound: if the step total-variation error is at most
`ε` at all steps `k ≤ t < n`, then the continuation loss of `thresholdPolicy Q` from `(h, U)` at
time `k` is at most `2 * (n - k) * ε`. -/
theorem optContValue_sub_policyContValue_thresholdPolicy_le_of_tvDist_le {n : ℕ}
    (P : GrowthLaw) (Q : AffineForecast n) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) {ε : ℝ}
    (hε : ∀ t, k ≤ t → t < n → ∀ h' : TreeHistory t,
      ProbabilityTheory.finTvDist (P.parentProb t h') (Q.toGrowthLaw.parentProb t h') ≤ ε)
    (h : TreeHistory k) (U : Finset (Fin k)) :
    optContValue P n k h U - policyContValue P (thresholdPolicy Q) n k h U ≤
      2 * ((n - k : ℕ) : ℝ) * ε := by
  have h1 := optContValue_sub_policyContValue_thresholdPolicy_le_two_mul_suffixTVError
    P Q hk2 hkn h U
  have h2 := suffixTVError_le_sub_mul_of_tvDist_le hk2 hkn hε h
  linarith

/-! ### 3. Global model-error and online regret bounds -/

/-- Upper model-error bound on the online oracle benchmark: for `2 ≤ n`, every true law `P`, and
every affine forecast `Q`, `optOn P n ≤ bellmanInitValue Q + cumTVError n P Q.toGrowthLaw`. -/
theorem optOn_le_bellmanInitValue_add_cumTVError {n : ℕ} (hn : 2 ≤ n)
    (P : GrowthLaw) (Q : AffineForecast n) :
    optOn P n ≤ bellmanInitValue Q + cumTVError n P Q.toGrowthLaw := by
  rw [optOn_eq_optInitValue hn, optInitValue_def _ hn, bellmanInitValue_def,
    ← suffixTVError_two_eq_cumTVError]
  have h0 := optContValue_le_bellmanValue_add_suffixTVError P Q le_rfl hn initHistory ∅
  have h1 := optContValue_le_bellmanValue_add_suffixTVError P Q le_rfl hn initHistory Finset.univ
  rw [bellmanValue_two_empty] at h0
  rw [bellmanValue_two_univ] at h1
  refine max_le ?_ ?_
  · have hle : (1 : ℝ) ≤ max 1 (2 * bellmanB Q 2 1) := le_max_left _ _
    linarith
  · have hle : 2 * bellmanB Q 2 1 ≤ max 1 (2 * bellmanB Q 2 1) := le_max_right _ _
    linarith

/-- Lower model-error bound on the expected matching size of `thresholdPolicy Q`: for `2 ≤ n`,
every true law `P`, and every affine forecast `Q`,
`bellmanInitValue Q - cumTVError n P Q.toGrowthLaw ≤ expectedMatchingCard P (thresholdPolicy Q) n`.
-/
theorem bellmanInitValue_sub_cumTVError_le_expectedMatchingCard_thresholdPolicy {n : ℕ}
    (hn : 2 ≤ n) (P : GrowthLaw) (Q : AffineForecast n) :
    bellmanInitValue Q - cumTVError n P Q.toGrowthLaw ≤
      expectedMatchingCard P (thresholdPolicy Q) n := by
  rw [expectedMatchingCard_def _ _ hn, bellmanInitValue_def, ← suffixTVError_two_eq_cumTVError,
    thresholdPolicy_seedProb]
  have h0 := bellmanValue_sub_suffixTVError_le_policyContValue_thresholdPolicy
    P Q le_rfl hn initHistory ∅
  have h1 := bellmanValue_sub_suffixTVError_le_policyContValue_thresholdPolicy
    P Q le_rfl hn initHistory Finset.univ
  rw [bellmanValue_two_empty] at h0
  rw [bellmanValue_two_univ] at h1
  by_cases hcond : 2 * bellmanB Q 2 1 ≤ 1
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hcond).elim), max_eq_left hcond]; linarith
  · rw [ite_eq_right_iff.mpr (fun hmem ↦ (hcond hmem).elim), max_eq_right (le_of_not_ge hcond)]
    linarith

/-- The expected online regret `onlineRegret n P Q` of `thresholdPolicy Q` relative to the online
oracle benchmark `optOn P n` is always nonnegative. -/
theorem onlineRegret_nonneg (n : ℕ) (P : GrowthLaw) (Q : AffineForecast n) :
    0 ≤ onlineRegret n P Q := by
  rw [onlineRegret_def]
  exact sub_nonneg.mpr (expectedMatchingCard_le_optOn P (thresholdPolicy Q) n)

/-- Global model-error regret bound: for `2 ≤ n`, every exogenous true law `P`, and every affine
forecast `Q`, the online regret of `thresholdPolicy Q` is at most
`2 * cumTVError n P Q.toGrowthLaw`. -/
theorem onlineRegret_le_two_mul_cumTVError {n : ℕ} (hn : 2 ≤ n)
    (P : GrowthLaw) (Q : AffineForecast n) :
    onlineRegret n P Q ≤ 2 * cumTVError n P Q.toGrowthLaw := by
  rw [onlineRegret_def]
  have h1 := optOn_le_bellmanInitValue_add_cumTVError hn P Q
  have h2 := bellmanInitValue_sub_cumTVError_le_expectedMatchingCard_thresholdPolicy hn P Q
  linarith

/-- Uniform step-error regret bound: if the conditional total-variation distance between `P` and
`Q.toGrowthLaw` is at most `ε` at every step `2 ≤ t < n`, then
`onlineRegret n P Q ≤ 2 * (n - 2) * ε`. -/
theorem onlineRegret_le_two_mul_sub_of_tvDist_le {n : ℕ} (hn : 2 ≤ n)
    (P : GrowthLaw) (Q : AffineForecast n) {ε : ℝ}
    (hε : ∀ t, 2 ≤ t → t < n → ∀ h : TreeHistory t,
      ProbabilityTheory.finTvDist (P.parentProb t h) (Q.toGrowthLaw.parentProb t h) ≤ ε) :
    onlineRegret n P Q ≤ 2 * ((n - 2 : ℕ) : ℝ) * ε := by
  have h1 := onlineRegret_le_two_mul_cumTVError hn P Q
  rw [← suffixTVError_two_eq_cumTVError] at h1
  have h2 := suffixTVError_le_sub_mul_of_tvDist_le le_rfl hn hε initHistory
  linarith

end Papers.arxiv_2609_40077

end
