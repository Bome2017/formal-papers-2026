module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Pfaffelhuber, "Optimal strategies in
   the all-heads coin game", arXiv:2604.22991, https://arxiv.org/abs/2604.22991. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22991.Game
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The All-Heads Coin Game: Above the Fair Coin (`p > 1/2`)

This module formalizes Section 3 of Peter Pfaffelhuber's *Optimal strategies in the all-heads coin
game*, analyzing the biased regime $p \in (1/2, 1)$ where heads is more likely than tails.

## Main declarations

- `Papers.arxiv_2604_22991.optWinProb_lt_succ_above`,
  `Papers.arxiv_2604_22991.optWinProb_strictMono_above`: strict monotonicity of
  `n ↦ optWinProb n p` for `n ≥ 1` and `1 / 2 < p < 1`.
- `Papers.arxiv_2604_22991.optWinProb_lt_ratio_above`,
  `Papers.arxiv_2604_22991.optWinProb_pred_lt_ratio_above`: upper bound
  `optWinProb (n - 1) p < p ^ n / (p ^ n + (1 - p) ^ n)` for `n ≥ 2`.
- `Papers.arxiv_2604_22991.optWinProb_eq_strategyOne_above`,
  `Papers.arxiv_2604_22991.optWinProb_eq_policyOne_above`,
  `Papers.arxiv_2604_22991.above_half_joint`: optimality of strategy **One** (`Policy.one`) and
  the joint inductive characterization for `1 / 2 < p < 1`.
- `Papers.arxiv_2604_22991.optWinProb_linear_rec_above`: collapse of the Bellman equation to a
  non-autonomous linear recurrence for `n ≥ 1`.
- `Papers.arxiv_2604_22991.linearRecurrence_iter`,
  `Papers.arxiv_2604_22991.multipliable_one_sub_of_summable`,
  `Papers.arxiv_2604_22991.tendsto_linear_recurrence`,
  `Papers.arxiv_2604_22991.linear_recurrence_geometric_rate`: general iteration, limit formula via
  Tannery's theorem, and geometric-rate tail estimates for non-autonomous linear recurrences.
- `Papers.arxiv_2604_22991.aboveLimit`, `Papers.arxiv_2604_22991.tendsto_optWinProb_above`,
  `Papers.arxiv_2604_22991.le_aboveLimit_above`,
  `Papers.arxiv_2604_22991.aboveLimit_lt_one_above`,
  `Papers.arxiv_2604_22991.aboveLimit_geometric_rate`: explicit infinite-series/product formula
  for $W(p) = \lim_{n \to \infty} w_{n, p}$, bounds $p \le W(p) < 1$, and geometric convergence.

## Source correspondence

- `manuscript.tex` (`arXiv:2604.22991`):
  - Section 3: `\label{thm:above}`, and Section 3.1:
    `\label{thm:above-limit}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_22991

public section

open Finset Filter Asymptotics
open scoped Topology

/-! ### Monotonicity, ratio bound, and optimality of strategy One (`1/2 < p < 1`) -/

private lemma ratio_strictMono_above {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1) (n : ℕ) :
    p ^ n / (p ^ n + (1 - p) ^ n) < p ^ (n + 1) / (p ^ (n + 1) + (1 - p) ^ (n + 1)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < 1 - p := by linarith
  have h2p : 0 < 2 * p - 1 := by linarith
  have hd1 : 0 < p ^ n + (1 - p) ^ n := by positivity
  have hd2 : 0 < p ^ (n + 1) + (1 - p) ^ (n + 1) := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  have hdiff :
      p ^ (n + 1) * (p ^ n + (1 - p) ^ n) - p ^ n * (p ^ (n + 1) + (1 - p) ^ (n + 1)) =
        p ^ n * (1 - p) ^ n * (2 * p - 1) := by
    ring
  have hpos : 0 < p ^ n * (1 - p) ^ n * (2 * p - 1) := by positivity
  linarith

private lemma optWinProb_two (p : ℝ) :
    optWinProb 2 p = p ^ 2 + (1 - p ^ 2 - (1 - p) ^ 2) * p := by
  rw [optWinProb_succ 1 p]
  have hIcc : Finset.Icc 1 1 = {1} := Finset.Icc_self 1
  rw [hIcc, Finset.sum_singleton]
  have hsup :
      Finset.sup' (insert (1 : ℕ) (Finset.Icc 1 1)) (Finset.insert_nonempty _ _)
        (fun m => optWinProb m p) = p := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun r hr => ?_
      rcases Finset.mem_insert.mp hr with heq | hr'
      · rw [heq, optWinProb_one]
      · have h1 := (Finset.mem_Icc.mp hr').1
        have h2 := (Finset.mem_Icc.mp hr').2
        rw [show r = 1 by omega, optWinProb_one]
    · exact Finset.le_sup'_of_le (fun m => optWinProb m p)
        (Finset.mem_insert_self 1 _) (optWinProb_one p).symm.le
  rw [hsup]
  have hc : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
  rw [hc]
  ring

private lemma optWinProb_succ_of_mono {p : ℝ} (m : ℕ) (hm : 1 ≤ m)
    (hmono : ∀ a b, 1 ≤ a → a ≤ b → b ≤ m → optWinProb a p ≤ optWinProb b p) :
    optWinProb (m + 1) p =
      p ^ (m + 1) + (1 - p ^ (m + 1) - (1 - p) ^ (m + 1)) * optWinProb m p := by
  rw [optWinProb_succ m p]
  have hsum :
      (∑ j ∈ Finset.Icc 1 m,
        (Nat.choose (m + 1) j : ℝ) * p ^ (m + 1 - j) * (1 - p) ^ j *
          ((insert j (Finset.Icc j m)).sup' (Finset.insert_nonempty _ _)
            (fun r => optWinProb r p))) =
      (∑ j ∈ Finset.Icc 1 m,
        (Nat.choose (m + 1) j : ℝ) * p ^ (m + 1 - j) * (1 - p) ^ j) * optWinProb m p := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm := Finset.mem_Icc.mp hj
    have hsup :
        (insert j (Finset.Icc j m)).sup' (Finset.insert_nonempty _ _)
          (fun r => optWinProb r p) = optWinProb m p := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun r hr => ?_
        rcases Finset.mem_insert.mp hr with heq | hr'
        · rw [heq]
          exact hmono j m hjm.1 hjm.2 le_rfl
        · have hrm := Finset.mem_Icc.mp hr'
          exact hmono r m (by omega) hrm.2 le_rfl
      · exact Finset.le_sup'_of_le _
          (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨hjm.2, le_rfl⟩)) le_rfl
    rw [hsup]
  rw [hsum]
  have hbin := sum_Icc_choose_prob (m + 1) (by omega) p
  rw [Nat.add_sub_cancel] at hbin
  rw [hbin]

private lemma monotoneOn_Icc_of_succ_lt {f : ℕ → ℝ} {m : ℕ}
    (hstep : ∀ k, 1 ≤ k → k < m → f k < f (k + 1)) :
    ∀ a b, 1 ≤ a → a ≤ b → b ≤ m → f a ≤ f b := by
  intro a b ha hab hbm
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
      have h1 : f a ≤ f (a + d) := ih (by omega) (by omega)
      have h2 : f (a + d) < f (a + d + 1) := hstep (a + d) (by omega) (by omega)
      exact h1.trans h2.le

private lemma one_sub_pow_sub_pow_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m : ℕ} (hm : 2 ≤ m) : 0 < 1 - p ^ m - (1 - p) ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hp_lt : p ^ k < 1 := pow_lt_one₀ hp0.le hp1 (by omega)
  have hq_lt : (1 - p) ^ k < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hp_succ : p ^ (k + 1) < p := by
    rw [pow_succ]
    simpa using mul_lt_mul_of_pos_right hp_lt hp0
  have hq_succ : (1 - p) ^ (k + 1) < 1 - p := by
    rw [pow_succ]
    simpa using mul_lt_mul_of_pos_right hq_lt hq0
  linarith

private lemma above_half_ind {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1)
    (n : ℕ) (hn : 2 ≤ n) :
    optWinProb (n - 1) p < optWinProb n p ∧
      optWinProb (n - 1) p < p ^ n / (p ^ n + (1 - p) ^ n) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < 1 - p := by linarith
  have h2p : 0 < 2 * p - 1 := by linarith
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rcases eq_or_lt_of_le hn with rfl | hn3
      · rw [show (2 : ℕ) - 1 = 1 by rfl, optWinProb_one, optWinProb_two]
        have hgap : p ^ 2 + (1 - p ^ 2 - (1 - p) ^ 2) * p - p = p * (1 - p) * (2 * p - 1) := by
          ring
        have hpos : 0 < p * (1 - p) * (2 * p - 1) := by positivity
        refine ⟨by linarith, ?_⟩
        have hd : 0 < p ^ 2 + (1 - p) ^ 2 := by positivity
        rw [lt_div_iff₀ hd]
        have hgap2 : p ^ 2 - p * (p ^ 2 + (1 - p) ^ 2) = p * (1 - p) * (2 * p - 1) := by ring
        linarith
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hm2 : 2 ≤ m := by omega
        rw [Nat.add_sub_cancel]
        have hstep_m : ∀ k, 1 ≤ k → k < m → optWinProb k p < optWinProb (k + 1) p := by
          intro k hk1 hkm
          simpa only [Nat.add_sub_cancel] using (ih (k + 1) (by omega) (by omega)).1
        have hmono_m : ∀ a b, 1 ≤ a → a ≤ b → b ≤ m → optWinProb a p ≤ optWinProb b p :=
          monotoneOn_Icc_of_succ_lt hstep_m
        have hm1_rec :
            optWinProb (m + 1) p =
              p ^ (m + 1) + (1 - p ^ (m + 1) - (1 - p) ^ (m + 1)) * optWinProb m p :=
          optWinProb_succ_of_mono m (by omega) hmono_m
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hmono_m' :
            ∀ a b, 1 ≤ a → a ≤ b → b ≤ m' → optWinProb a p ≤ optWinProb b p :=
          fun a b ha hab hbm' => hmono_m a b ha hab (by omega)
        have hm_rec :
            optWinProb (m' + 1) p =
              p ^ (m' + 1) + (1 - p ^ (m' + 1) - (1 - p) ^ (m' + 1)) * optWinProb m' p :=
          optWinProb_succ_of_mono m' (by omega) hmono_m'
        have hih_m :
            optWinProb m' p < p ^ (m' + 1) / (p ^ (m' + 1) + (1 - p) ^ (m' + 1)) := by
          simpa only [Nat.add_sub_cancel] using (ih (m' + 1) (by omega) hm2).2
        have hcoeff_pos : 0 < 1 - p ^ (m' + 1) - (1 - p) ^ (m' + 1) :=
          one_sub_pow_sub_pow_pos hp0 hp_lt hm2
        have hd_m : p ^ (m' + 1) + (1 - p) ^ (m' + 1) ≠ 0 := by positivity
        have hlt_prev :
            optWinProb (m' + 1) p < p ^ (m' + 1) / (p ^ (m' + 1) + (1 - p) ^ (m' + 1)) := by
          rw [hm_rec]
          have hmul := mul_lt_mul_of_pos_left hih_m hcoeff_pos
          have hid :
              p ^ (m' + 1) +
                (1 - p ^ (m' + 1) - (1 - p) ^ (m' + 1)) *
                  (p ^ (m' + 1) / (p ^ (m' + 1) + (1 - p) ^ (m' + 1))) =
              p ^ (m' + 1) / (p ^ (m' + 1) + (1 - p) ^ (m' + 1)) := by
            field
          linarith
        have hratio :
            optWinProb (m' + 1) p <
              p ^ (m' + 1 + 1) / (p ^ (m' + 1 + 1) + (1 - p) ^ (m' + 1 + 1)) :=
          hlt_prev.trans (ratio_strictMono_above hp_half hp_lt (m' + 1))
        refine ⟨?_, hratio⟩
        have hd_succ : 0 < p ^ (m' + 1 + 1) + (1 - p) ^ (m' + 1 + 1) := by positivity
        have hmul_lt := (lt_div_iff₀ hd_succ).mp hratio
        rw [hm1_rec]
        linarith

/-- For `1 / 2 < p < 1` and every `n ≥ 1`, `optWinProb n p < optWinProb (n + 1) p`. -/
theorem optWinProb_lt_succ_above {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1)
    (n : ℕ) (hn : 1 ≤ n) :
    optWinProb n p < optWinProb (n + 1) p := by
  have h := (above_half_ind hp_half hp_lt (n + 1) (by omega)).1
  rwa [Nat.add_sub_cancel] at h

/-- For `1 / 2 < p < 1`, `n ↦ optWinProb n p` is strictly increasing on `n ≥ 1`. -/
theorem optWinProb_strictMono_above {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    optWinProb m p < optWinProb n p := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  induction d with
  | zero => omega
  | succ d ih =>
      cases d with
      | zero =>
          simpa only [add_zero] using optWinProb_lt_succ_above hp_half hp_lt m hm
      | succ d' =>
          rw [← add_assoc]
          exact (ih (by omega)).trans
            (optWinProb_lt_succ_above hp_half hp_lt (m + (d' + 1)) (by omega))

/-- For `1 / 2 < p < 1` and every `n ≥ 1`,
`optWinProb n p < p ^ (n + 1) / (p ^ (n + 1) + (1 - p) ^ (n + 1))`. -/
theorem optWinProb_lt_ratio_above {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1)
    (n : ℕ) (hn : 1 ≤ n) :
    optWinProb n p < p ^ (n + 1) / (p ^ (n + 1) + (1 - p) ^ (n + 1)) := by
  have h := (above_half_ind hp_half hp_lt (n + 1) (by omega)).2
  rwa [Nat.add_sub_cancel] at h

/-- For `1 / 2 < p < 1` and every `n ≥ 2`,
`optWinProb (n - 1) p < p ^ n / (p ^ n + (1 - p) ^ n)`. -/
theorem optWinProb_pred_lt_ratio_above {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1)
    (n : ℕ) (hn : 2 ≤ n) :
    optWinProb (n - 1) p < p ^ n / (p ^ n + (1 - p) ^ n) :=
  (above_half_ind hp_half hp_lt n hn).2

/-- For `1 / 2 < p < 1` and every `n`, the optimal winning probability equals
`strategyOneWinProb`. -/
theorem optWinProb_eq_strategyOne_above {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1)
    (n : ℕ) :
    optWinProb n p = strategyOneWinProb n p := by
  induction n with
  | zero => simp
  | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have hmono : ∀ a b, 1 ≤ a → a ≤ b → b ≤ m → optWinProb a p ≤ optWinProb b p := by
          intro a b ha hab hbm
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact (optWinProb_strictMono_above hp_half hp_lt ha hlt).le
        rw [optWinProb_succ_of_mono m hm hmono, strategyOneWinProb_succ, ih]

/-- For `1 / 2 < p < 1` and every `n`, strategy **One** (`Policy.one`) is optimal. -/
theorem optWinProb_eq_policyOne_above {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1) (n : ℕ) :
    optWinProb n p = policyWinProb Policy.one n p := by
  rw [optWinProb_eq_strategyOne_above hp_half hp_lt n, policyWinProb_one]

/-- Combined characterization for `1 / 2 < p < 1` and `n ≥ 2`: strict increase, ratio upper bound,
and optimality of strategy **One**. -/
theorem above_half_joint {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1) (n : ℕ) (hn : 2 ≤ n) :
    optWinProb (n - 1) p < optWinProb n p ∧
      optWinProb (n - 1) p < p ^ n / (p ^ n + (1 - p) ^ n) ∧
      optWinProb n p = strategyOneWinProb n p := by
  refine ⟨?_, optWinProb_pred_lt_ratio_above hp_half hp_lt n hn,
    optWinProb_eq_strategyOne_above hp_half hp_lt n⟩
  have h := optWinProb_lt_succ_above hp_half hp_lt (n - 1) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at h

/-! ### Linear recurrence above `1/2` -/

/-- For `1 / 2 < p < 1` and every `n ≥ 1`, `optWinProb` satisfies the linear recurrence
`optWinProb n p = p ^ n + (1 - p ^ n - (1 - p) ^ n) * optWinProb (n - 1) p`. -/
theorem optWinProb_linear_rec_above {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1)
    (n : ℕ) (hn : 1 ≤ n) :
    optWinProb n p = p ^ n + (1 - p ^ n - (1 - p) ^ n) * optWinProb (n - 1) p := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, optWinProb_eq_strategyOne_above hp_half hp_lt (m + 1),
    optWinProb_eq_strategyOne_above hp_half hp_lt m, strategyOneWinProb_succ]

/-! ### General non-autonomous linear recurrences and geometric-rate tail estimates -/

/-- Closed-form iteration of a non-autonomous linear recurrence `x n = A n + (1 - B n) * x (n - 1)`
from `n₀ - 1` up to `n`. -/
theorem linearRecurrence_iter {x A B : ℕ → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hrec : ∀ n, n₀ ≤ n → x n = A n + (1 - B n) * x (n - 1)) (n : ℕ) (hn : n₀ - 1 ≤ n) :
    x n = x (n₀ - 1) * (∏ m ∈ Finset.Icc n₀ n, (1 - B m)) +
      ∑ k ∈ Finset.Icc n₀ n, A k * (∏ m ∈ Finset.Icc (k + 1) n, (1 - B m)) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = n₀ - 1 + d := ⟨n - (n₀ - 1), by omega⟩
  induction d with
  | zero =>
      simp only [add_zero]
      rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, Finset.sum_empty]
      ring
  | succ d ih =>
      set m₀ := n₀ - 1 + d
      have hm₀_ge : n₀ - 1 ≤ m₀ := by omega
      have hsucc_ge : n₀ ≤ m₀ + 1 := by omega
      have ih' := ih hm₀_ge
      rw [← add_assoc, hrec (m₀ + 1) hsucc_ge, Nat.add_sub_cancel, ih']
      rw [Finset.prod_Icc_succ_top hsucc_ge, Finset.sum_Icc_succ_top hsucc_ge]
      have hempty : Finset.Icc (m₀ + 1 + 1) (m₀ + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.prod_empty, mul_one]
      have hsum_congr :
          (∑ k ∈ Finset.Icc n₀ m₀, A k * (∏ m ∈ Finset.Icc (k + 1) (m₀ + 1), (1 - B m))) =
          (∑ k ∈ Finset.Icc n₀ m₀, A k * (∏ m ∈ Finset.Icc (k + 1) m₀, (1 - B m))) *
            (1 - B (m₀ + 1)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm := Finset.mem_Icc.mp hk
        rw [Finset.prod_Icc_succ_top (by omega : k + 1 ≤ m₀ + 1)]
        ring
      rw [hsum_congr]
      ring

/-- If `0 ≤ B m < 1` for all `m` and `Summable B`, then `m ↦ 1 - B m` is multipliable with
`0 < ∏' m, (1 - B m) ≤ 1`. -/
theorem multipliable_one_sub_of_summable {B : ℕ → ℝ} (hB0 : ∀ m, 0 ≤ B m) (hB1 : ∀ m, B m < 1)
    (hsum : Summable B) :
    Multipliable (fun m => 1 - B m) ∧ 0 < (∏' m, (1 - B m)) ∧ (∏' m, (1 - B m)) ≤ 1 := by
  have hlog : Summable (fun m => Real.log (1 - B m)) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hsum.neg
  have hpos : ∀ m, 0 < 1 - B m := fun m => sub_pos.mpr (hB1 m)
  have hmult : Multipliable (fun m => 1 - B m) := Real.multipliable_of_summable_log hpos hlog
  have hexp : Real.exp (∑' m, Real.log (1 - B m)) = ∏' m, (1 - B m) :=
    Real.rexp_tsum_eq_tprod hpos hlog
  refine ⟨hmult, ?_, ?_⟩
  · rw [← hexp]
    exact Real.exp_pos _
  · rw [← hexp, Real.exp_le_one_iff]
    have hle : (∑' m, Real.log (1 - B m)) ≤ ∑' _ : ℕ, (0 : ℝ) :=
      hlog.tsum_le_tsum
        (fun m => Real.log_nonpos (hpos m).le (sub_le_self 1 (hB0 m))) summable_zero
    simpa only [tsum_zero] using hle

private lemma prod_Icc_succ_eq_prod_range (f : ℕ → ℝ) (a N : ℕ) :
    (∏ m ∈ Finset.Icc (a + 1) (a + N), f m) = ∏ j ∈ Finset.range N, f (a + 1 + j) := by
  induction N with
  | zero =>
      simp only [add_zero, Finset.range_zero, Finset.prod_empty]
      rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
  | succ N ih =>
      rw [← add_assoc, Finset.prod_Icc_succ_top (by omega : a + 1 ≤ a + N + 1),
        Finset.prod_range_succ, ih, show a + N + 1 = a + 1 + N by omega]

private lemma sum_Icc_succ_eq_sum_range (f : ℕ → ℝ) (a N : ℕ) :
    (∑ k ∈ Finset.Icc (a + 1) (a + N), f k) = ∑ j ∈ Finset.range N, f (a + 1 + j) := by
  induction N with
  | zero =>
      simp only [add_zero, Finset.range_zero, Finset.sum_empty]
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  | succ N ih =>
      rw [← add_assoc, Finset.sum_Icc_succ_top (by omega : a + 1 ≤ a + N + 1),
        Finset.sum_range_succ, ih, show a + N + 1 = a + 1 + N by omega]

/-- Limit formula for a non-autonomous linear recurrence `x n = A n + (1 - B n) * x (n - 1)` with
`0 ≤ B m < 1` for `m ≥ n₀`, `Summable (fun m => B (n₀ + m))`, and
`Summable (fun k => |A (n₀ + k)|)`. -/
theorem tendsto_linear_recurrence {x A B : ℕ → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hrec : ∀ n, n₀ ≤ n → x n = A n + (1 - B n) * x (n - 1))
    (hB0 : ∀ m, n₀ ≤ m → 0 ≤ B m) (hB1 : ∀ m, n₀ ≤ m → B m < 1)
    (hBsum : Summable (fun m : ℕ => B (n₀ + m)))
    (hAsum : Summable (fun k : ℕ => |A (n₀ + k)|)) :
    Summable (fun k : ℕ => A (n₀ + k) * ∏' m : ℕ, (1 - B (n₀ + k + 1 + m))) ∧
      Filter.Tendsto x Filter.atTop
        (nhds (x (n₀ - 1) * (∏' m : ℕ, (1 - B (n₀ + m))) +
          ∑' k : ℕ, A (n₀ + k) * ∏' m : ℕ, (1 - B (n₀ + k + 1 + m)))) := by
  have hprod0 :
      Multipliable (fun m : ℕ => 1 - B (n₀ + m)) ∧
        0 < (∏' m : ℕ, (1 - B (n₀ + m))) ∧ (∏' m : ℕ, (1 - B (n₀ + m))) ≤ 1 :=
    multipliable_one_sub_of_summable (fun m => hB0 _ (by omega)) (fun m => hB1 _ (by omega)) hBsum
  have hprod_k :
      ∀ k : ℕ,
        Multipliable (fun m : ℕ => 1 - B (n₀ + k + 1 + m)) ∧
          0 < (∏' m : ℕ, (1 - B (n₀ + k + 1 + m))) ∧
          (∏' m : ℕ, (1 - B (n₀ + k + 1 + m))) ≤ 1 := by
    intro k
    have hBsum_k : Summable (fun m : ℕ => B (n₀ + k + 1 + m)) := by
      have hshift :
          (fun m : ℕ => B (n₀ + k + 1 + m)) = fun m : ℕ => B (n₀ + (m + (k + 1))) := by
        ext m
        ring_nf
      rw [hshift]
      exact (summable_nat_add_iff (k + 1)).2 hBsum
    exact multipliable_one_sub_of_summable
      (fun m => hB0 _ (by omega)) (fun m => hB1 _ (by omega)) hBsum_k
  have hsum_series :
      Summable (fun k : ℕ => A (n₀ + k) * ∏' m : ℕ, (1 - B (n₀ + k + 1 + m))) := by
    refine Summable.of_norm_bounded hAsum fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hprod_k k).2.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hprod_k k).2.2
  refine ⟨hsum_series, ?_⟩
  rw [← tendsto_add_atTop_iff_nat (n₀ - 1)]
  set a := n₀ - 1
  have ha1 : a + 1 = n₀ := by omega
  let f : ℕ → ℕ → ℝ := fun N k =>
    if k < N then
      A (n₀ + k) * ∏ j ∈ Finset.range (N - 1 - k), (1 - B (n₀ + k + 1 + j))
    else 0
  have hiter_eq :
      ∀ N : ℕ,
        x (a + N) =
          x a * (∏ j ∈ Finset.range N, (1 - B (n₀ + j))) + ∑' k : ℕ, f N k := by
    intro N
    rw [linearRecurrence_iter hn₀ hrec (a + N) (by omega)]
    have hP :
        (∏ m ∈ Finset.Icc n₀ (a + N), (1 - B m)) =
          ∏ j ∈ Finset.range N, (1 - B (n₀ + j)) := by
      conv_lhs => rw [← ha1]
      rw [prod_Icc_succ_eq_prod_range]
      simp_rw [ha1]
    have hS :
        (∑ k ∈ Finset.Icc n₀ (a + N), A k * (∏ m ∈ Finset.Icc (k + 1) (a + N), (1 - B m))) =
          ∑' k : ℕ, f N k := by
      have hts :
          (∑' k : ℕ, f N k) =
            ∑ k ∈ Finset.range N,
              A (n₀ + k) * ∏ j ∈ Finset.range (N - 1 - k), (1 - B (n₀ + k + 1 + j)) := by
        rw [tsum_eq_sum (s := Finset.range N)]
        · refine Finset.sum_congr rfl fun k hk => ?_
          simp only [f, Finset.mem_range.mp hk, ↓reduceIte]
        · intro k hk
          simp only [f, Finset.mem_range.not.mp hk, ↓reduceIte]
      rw [hts]
      conv_lhs => rw [← ha1]
      rw [sum_Icc_succ_eq_sum_range]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN := Finset.mem_range.mp hk
      rw [ha1]
      congr 1
      have haN : a + N = (n₀ + k) + (N - 1 - k) := by omega
      rw [haN, prod_Icc_succ_eq_prod_range]
    rw [hP, hS]
  have hfun :
      (fun N : ℕ => x (N + a)) =
        fun N : ℕ => x a * (∏ j ∈ Finset.range N, (1 - B (n₀ + j))) + ∑' k : ℕ, f N k := by
    ext N
    rw [Nat.add_comm N a, hiter_eq N]
  rw [hfun]
  have htend_prod :
      Tendsto (fun N : ℕ => x a * ∏ j ∈ Finset.range N, (1 - B (n₀ + j)))
        atTop (𝓝 (x a * ∏' m : ℕ, (1 - B (n₀ + m)))) :=
    tendsto_const_nhds.mul hprod0.1.tendsto_prod_tprod_nat
  have htend_sum :
      Tendsto (fun N : ℕ => ∑' k : ℕ, f N k) atTop
        (𝓝 (∑' k : ℕ, A (n₀ + k) * ∏' m : ℕ, (1 - B (n₀ + k + 1 + m)))) := by
    refine tendsto_tsum_of_dominated_convergence hAsum (fun k => ?_) ?_
    · rw [← tendsto_add_atTop_iff_nat (k + 1)]
      have hshift :
          (fun M : ℕ => f (M + (k + 1)) k) =
            fun M : ℕ => A (n₀ + k) * ∏ j ∈ Finset.range M, (1 - B (n₀ + k + 1 + j)) := by
        ext M
        simp only [f, show k < M + (k + 1) by omega, ↓reduceIte,
          show M + (k + 1) - 1 - k = M by omega]
      rw [hshift]
      exact tendsto_const_nhds.mul (hprod_k k).1.tendsto_prod_tprod_nat
    · refine Eventually.of_forall fun N k => ?_
      dsimp only [f]
      split_ifs with hkN
      · rw [Real.norm_eq_abs, abs_mul]
        have hprod_nonneg :
            0 ≤ ∏ j ∈ Finset.range (N - 1 - k), (1 - B (n₀ + k + 1 + j)) :=
          Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hB1 _ (by omega)).le
        have hprod_le_one :
            (∏ j ∈ Finset.range (N - 1 - k), (1 - B (n₀ + k + 1 + j))) ≤ 1 :=
          Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hB1 _ (by omega)).le)
            (fun j _ => sub_le_self 1 (hB0 _ (by omega)))
        rw [abs_of_nonneg hprod_nonneg]
        exact mul_le_of_le_one_right (abs_nonneg _) hprod_le_one
      · rw [norm_zero]
        exact abs_nonneg _
  exact htend_prod.add htend_sum

private lemma one_sub_prod_le_sum {u : ℕ → ℝ} {s : Finset ℕ}
    (hu0 : ∀ i ∈ s, 0 ≤ u i) (hu1 : ∀ i ∈ s, u i ≤ 1) :
    0 ≤ 1 - ∏ i ∈ s, (1 - u i) ∧ 1 - ∏ i ∈ s, (1 - u i) ≤ ∑ i ∈ s, u i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha0 := hu0 a (Finset.mem_insert_self a s)
      have ha1 := hu1 a (Finset.mem_insert_self a s)
      obtain ⟨ih0, ih1⟩ := ih
        (fun i hi => hu0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hu1 i (Finset.mem_insert_of_mem hi))
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      set P := ∏ i ∈ s, (1 - u i)
      have hid : 1 - (1 - u a) * P = u a + (1 - u a) * (1 - P) := by ring
      rw [hid]
      exact ⟨by nlinarith, by nlinarith⟩

private lemma linear_recurrence_prod_rate {B : ℕ → ℝ} {n₀ K : ℕ} {C r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hB0 : ∀ k, 0 ≤ B (n₀ + k))
    (hB1 : ∀ k, B (n₀ + k) ≤ C * r ^ k) (hK : ∀ k ≥ K, C * r ^ k < 1) :
    (fun N => (∏ m ∈ Finset.range N, (1 - B (n₀ + m))) - ∏' m, (1 - B (n₀ + m)))
      =O[Filter.atTop] (fun N => r ^ N) := by
  have hb0 : ∀ j, 0 ≤ B (n₀ + K + j) := fun j => by
    simpa only [add_assoc] using hB0 (K + j)
  have hb1 : ∀ j, B (n₀ + K + j) < 1 := fun j =>
    lt_of_le_of_lt (by simpa only [add_assoc] using hB1 (K + j)) (hK (K + j) (by omega))
  have hbsum : Summable (fun j => B (n₀ + K + j)) := by
    refine Summable.of_nonneg_of_le hb0 (fun j => ?_)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (C * r ^ K))
    calc
      B (n₀ + K + j) ≤ C * r ^ (K + j) := by simpa only [add_assoc] using hB1 (K + j)
      _ = C * r ^ K * r ^ j := by ring
  have hmult_tail : Multipliable (fun j => 1 - B (n₀ + K + j)) :=
    (multipliable_one_sub_of_summable hb0 hb1 hbsum).1
  have htprod_split :
      (∏' m, (1 - B (n₀ + m))) =
        (∏ m ∈ Finset.range K, (1 - B (n₀ + m))) * ∏' j, (1 - B (n₀ + K + j)) := by
    have hmult_shift : Multipliable (fun j : ℕ => 1 - B (n₀ + (j + K))) :=
      hmult_tail.congr fun j => by rw [add_assoc, add_comm K j]
    have hsplit :=
      hmult_shift.prod_mul_tprod_nat_mul' (f := fun m : ℕ => 1 - B (n₀ + m)) (k := K)
    have hb_eq :
        (∏' j : ℕ, (1 - B (n₀ + (j + K)))) = ∏' j : ℕ, (1 - B (n₀ + K + j)) :=
      tprod_congr fun j => by rw [add_assoc, add_comm j K]
    rw [← hsplit, hb_eq]
  refine IsBigO.of_bound
      (|∏ m ∈ Finset.range K, (1 - B (n₀ + m))| * (C / (1 - r))) ?_
  rw [eventually_atTop]
  refine ⟨K, fun N hNK => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = K + M := ⟨N - K, by omega⟩
  have hrange_split := Finset.prod_range_add (fun m => 1 - B (n₀ + m)) K M
  have hrange_congr :
      (∏ x ∈ Finset.range M, (1 - B (n₀ + (K + x)))) =
        ∏ j ∈ Finset.range M, (1 - B (n₀ + K + j)) :=
    Finset.prod_congr rfl fun j _ => by rw [add_assoc]
  rw [hrange_congr] at hrange_split
  set P_M := ∏ j ∈ Finset.range M, (1 - B (n₀ + K + j))
  have hdiff_tail :
      0 ≤ P_M - ∏' j, (1 - B (n₀ + K + j)) ∧
        P_M - ∏' j, (1 - B (n₀ + K + j)) ≤ (C / (1 - r)) * r ^ (K + M) := by
    have htail_le :
        ∀ᶠ L in atTop,
          0 ≤ P_M - ∏ j ∈ Finset.range L, (1 - B (n₀ + K + j)) ∧
            P_M - ∏ j ∈ Finset.range L, (1 - B (n₀ + K + j)) ≤ (C / (1 - r)) * r ^ (K + M) := by
      rw [eventually_atTop]
      refine ⟨M, fun L hML => ?_⟩
      have hsplitL : Finset.range L = Finset.range M ∪ Finset.Ico M L := by
        ext j
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range M) (Finset.Ico M L) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_range] at hj1
        rw [Finset.mem_Ico] at hj2
        omega
      have hPL :
          (∏ j ∈ Finset.range L, (1 - B (n₀ + K + j))) =
            P_M * ∏ j ∈ Finset.Ico M L, (1 - B (n₀ + K + j)) := by
        rw [hsplitL, Finset.prod_union hdisj]
      set Q := ∏ j ∈ Finset.Ico M L, (1 - B (n₀ + K + j))
      have hPM0 : 0 ≤ P_M := Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hb1 j).le
      have hPM1 : P_M ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hb1 j).le)
          (fun j _ => sub_le_self 1 (hb0 j))
      have hQ : 0 ≤ 1 - Q ∧ 1 - Q ≤ ∑ j ∈ Finset.Ico M L, B (n₀ + K + j) :=
        one_sub_prod_le_sum (fun j _ => hb0 j) (fun j _ => (hb1 j).le)
      have hid : P_M - P_M * Q = P_M * (1 - Q) := by ring
      rw [hPL, hid]
      refine ⟨mul_nonneg hPM0 hQ.1, ?_⟩
      calc
        P_M * (1 - Q) ≤ 1 * (1 - Q) := mul_le_mul_of_nonneg_right hPM1 hQ.1
        _ = 1 - Q := one_mul _
        _ ≤ ∑ j ∈ Finset.Ico M L, B (n₀ + K + j) := hQ.2
        _ ≤ ∑ j ∈ Finset.Ico M L, C * r ^ (K + j) :=
            Finset.sum_le_sum fun j _ => by simpa only [add_assoc] using hB1 (K + j)
        _ = ∑ i ∈ Finset.range (L - M), C * r ^ (K + (M + i)) := by
            rw [Finset.sum_Ico_eq_sum_range]
        _ = (C * r ^ (K + M)) * ∑ i ∈ Finset.range (L - M), r ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
        _ ≤ (C * r ^ (K + M)) * (1 - r)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ ((hB0 (K + M)).trans (hB1 (K + M)))
            have hle := (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum
              (Finset.range (L - M)) (fun i _ => pow_nonneg hr0 i)
            rwa [tsum_geometric_of_lt_one hr0 hr1] at hle
        _ = (C / (1 - r)) * r ^ (K + M) := by ring
    have htend_diff :
        Tendsto (fun L : ℕ => P_M - ∏ j ∈ Finset.range L, (1 - B (n₀ + K + j)))
          atTop (𝓝 (P_M - ∏' j, (1 - B (n₀ + K + j)))) :=
      tendsto_const_nhds.sub hmult_tail.tendsto_prod_tprod_nat
    exact ⟨ge_of_tendsto htend_diff (htail_le.mono fun _ h => h.1),
      le_of_tendsto htend_diff (htail_le.mono fun _ h => h.2)⟩
  rw [hrange_split, htprod_split, ← mul_sub, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hdiff_tail.1, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)]
  calc
    |∏ m ∈ Finset.range K, (1 - B (n₀ + m))| * (P_M - ∏' j, (1 - B (n₀ + K + j)))
      ≤ |∏ m ∈ Finset.range K, (1 - B (n₀ + m))| * ((C / (1 - r)) * r ^ (K + M)) :=
        mul_le_mul_of_nonneg_left hdiff_tail.2 (abs_nonneg _)
    _ = |∏ m ∈ Finset.range K, (1 - B (n₀ + m))| * (C / (1 - r)) * r ^ (K + M) := by ring

private lemma linear_recurrence_series_rate {A B : ℕ → ℝ} {n₀ K : ℕ} {C r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hA : ∀ k, |A (n₀ + k)| ≤ C * r ^ k)
    (hB0 : ∀ k, 0 ≤ B (n₀ + k)) (hB1 : ∀ k, B (n₀ + k) ≤ C * r ^ k)
    (hK : ∀ k ≥ K, C * r ^ k < 1) :
    (fun N => (∑ k ∈ Finset.range N, A (n₀ + k) * ∏' m, (1 - B (n₀ + k + 1 + m))) -
      ∑' k, A (n₀ + k) * ∏' m, (1 - B (n₀ + k + 1 + m)))
      =O[Filter.atTop] (fun N => r ^ N) := by
  let g : ℕ → ℝ := fun k => A (n₀ + k) * ∏' m : ℕ, (1 - B (n₀ + k + 1 + m))
  have hg_bound : ∀ k ≥ K, ‖g k‖ ≤ C * r ^ k := by
    intro k hk
    have hb_k0 : ∀ m, 0 ≤ B (n₀ + k + 1 + m) := fun m => by
      simpa only [add_assoc] using hB0 (k + 1 + m)
    have hb_k1 : ∀ m, B (n₀ + k + 1 + m) < 1 := fun m =>
      lt_of_le_of_lt (by simpa only [add_assoc] using hB1 (k + 1 + m))
        (hK (k + 1 + m) (by omega))
    have hb_ksum : Summable (fun m => B (n₀ + k + 1 + m)) := by
      refine Summable.of_nonneg_of_le hb_k0 (fun m => ?_)
        ((summable_geometric_of_lt_one hr0 hr1).mul_left (C * r ^ (k + 1)))
      calc
        B (n₀ + k + 1 + m) ≤ C * r ^ (k + 1 + m) := by
            simpa only [add_assoc] using hB1 (k + 1 + m)
        _ = C * r ^ (k + 1) * r ^ m := by ring
    have hprod_k := multipliable_one_sub_of_summable hb_k0 hb_k1 hb_ksum
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hprod_k.2.1]
    calc
      |A (n₀ + k)| * (∏' m : ℕ, (1 - B (n₀ + k + 1 + m)))
        ≤ (C * r ^ k) * 1 :=
          mul_le_mul (hA k) hprod_k.2.2 hprod_k.2.1.le ((abs_nonneg _).trans (hA k))
      _ = C * r ^ k := mul_one _
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_geometric_of_lt_one hr0 hr1).mul_left C) ?_
    rw [eventually_atTop]
    exact ⟨K, hg_bound⟩
  refine IsBigO.of_bound (C / (1 - r)) ?_
  rw [eventually_atTop]
  refine ⟨K, fun N hNK => ?_⟩
  have hsplit : (∑ k ∈ Finset.range N, g k) - ∑' k, g k = - ∑' k, g (k + N) := by
    linarith [hg_sum.sum_add_tsum_nat_add N]
  rw [hsplit, norm_neg]
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)]
  have hhas : HasSum (fun k : ℕ => (C * r ^ N) * r ^ k) ((C * r ^ N) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left (C * r ^ N)
  have hbound :
      ‖∑' k, g (k + N)‖ ≤ (C * r ^ N) * (1 - r)⁻¹ := by
    refine tsum_of_norm_bounded hhas fun k => ?_
    calc
      ‖g (k + N)‖ ≤ C * r ^ (k + N) := hg_bound (k + N) (by omega)
      _ = (C * r ^ N) * r ^ k := by ring
  rw [Real.norm_eq_abs] at hbound
  calc
    |∑' k, g (k + N)| ≤ (C * r ^ N) * (1 - r)⁻¹ := hbound
    _ = (C / (1 - r)) * r ^ N := by ring

/-- Geometric-rate tail estimates for the infinite product and series associated to a
non-autonomous linear recurrence when `|A (n₀ + k)| ≤ C * r ^ k` and `0 ≤ B (n₀ + k) ≤ C * r ^ k`
with `0 ≤ r < 1`. -/
theorem linear_recurrence_geometric_rate {A B : ℕ → ℝ} {n₀ : ℕ} {C r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hA : ∀ k, |A (n₀ + k)| ≤ C * r ^ k)
    (hB0 : ∀ k, 0 ≤ B (n₀ + k)) (hB1 : ∀ k, B (n₀ + k) ≤ C * r ^ k) :
    (fun N => (∏ m ∈ Finset.range N, (1 - B (n₀ + m))) - ∏' m, (1 - B (n₀ + m)))
      =O[Filter.atTop] (fun N => r ^ N) ∧
    (fun N => (∑ k ∈ Finset.range N, A (n₀ + k) * ∏' m, (1 - B (n₀ + k + 1 + m))) -
      ∑' k, A (n₀ + k) * ∏' m, (1 - B (n₀ + k + 1 + m)))
      =O[Filter.atTop] (fun N => r ^ N) := by
  have htend_geom : Tendsto (fun k : ℕ => C * r ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k ≥ K, C * r ^ k < 1 := by
    have hev := htend_geom.eventually (Iio_mem_nhds one_pos)
    simpa only [eventually_atTop, Set.mem_Iio] using hev
  exact ⟨linear_recurrence_prod_rate hr0 hr1 hB0 hB1 hK,
    linear_recurrence_series_rate hr0 hr1 hA hB0 hB1 hK⟩

/-! ### Limit `W(p)` and explicit series representation (`1/2 < p < 1`) -/

/-- The limiting winning probability $W(p) = \lim_{n \to \infty} w_{n, p}$ for $p \in (1/2, 1)$,
defined via its explicit infinite-series and infinite-product representation. -/
@[expose] noncomputable def aboveLimit (p : ℝ) : ℝ :=
  ∑' k : ℕ, p ^ (k + 1) * ∏' j : ℕ, (1 - p ^ (k + 2 + j) - (1 - p) ^ (k + 2 + j))

/-- Definitional unfolding of `aboveLimit`. -/
theorem aboveLimit_def (p : ℝ) :
    aboveLimit p =
      ∑' k : ℕ, p ^ (k + 1) * ∏' j : ℕ, (1 - p ^ (k + 2 + j) - (1 - p) ^ (k + 2 + j)) :=
  rfl

/-- Finite iterated formula for `optWinProb n p` when `1 / 2 < p < 1` and `1 ≤ n`. -/
theorem optWinProb_iter_above {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1)
    (n : ℕ) (hn : 1 ≤ n) :
    optWinProb n p =
      ∑ k ∈ Finset.Icc 1 n, p ^ k * ∏ j ∈ Finset.Icc (k + 1) n, (1 - p ^ j - (1 - p) ^ j) := by
  have hrec :
      ∀ m, 1 ≤ m →
        optWinProb m p = p ^ m + (1 - (p ^ m + (1 - p) ^ m)) * optWinProb (m - 1) p := by
    intro m hm
    rw [optWinProb_linear_rec_above hp_half hp_lt m hm]
    ring
  rw [linearRecurrence_iter (le_rfl : 1 ≤ 1) hrec n (by omega)]
  have hfirst : (∏ m ∈ Finset.Icc 1 n, (1 - (p ^ m + (1 - p) ^ m))) = 0 := by
    rw [← Finset.mul_prod_erase (Finset.Icc 1 n) _ (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)]
    ring
  rw [hfirst, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

/-- For `0 < p < 1` and every `k : ℕ`, the tail product
`∏' j, (1 - p ^ (k + 2 + j) - (1 - p) ^ (k + 2 + j))` converges. -/
theorem multipliable_one_sub_pow_above {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    Multipliable (fun j : ℕ => 1 - p ^ (k + 2 + j) - (1 - p) ^ (k + 2 + j)) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  let B : ℕ → ℝ := fun j => p ^ (k + 2 + j) + (1 - p) ^ (k + 2 + j)
  have hB0 : ∀ j, 0 ≤ B j := fun j => by positivity
  have hB1 : ∀ j, B j < 1 := by
    intro j
    have hpos := one_sub_pow_sub_pow_pos hp0 hp1 (by omega : 2 ≤ k + 2 + j)
    dsimp only [B]
    linarith
  have hBsum : Summable B := by
    have hp_sum : Summable (fun j : ℕ => p ^ (k + 2 + j)) := by
      have h := (summable_geometric_of_lt_one hp0.le hp1).mul_left (p ^ (k + 2))
      refine h.congr fun j => ?_
      ring
    have hq_sum : Summable (fun j : ℕ => (1 - p) ^ (k + 2 + j)) := by
      have h := (summable_geometric_of_lt_one hq0.le hq1).mul_left ((1 - p) ^ (k + 2))
      refine h.congr fun j => ?_
      ring
    exact hp_sum.add hq_sum
  have hmult := (multipliable_one_sub_of_summable hB0 hB1 hBsum).1
  refine hmult.congr fun j => ?_
  dsimp only [B]
  ring

private lemma prod_one_sub_pow_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    0 < (∏' j : ℕ, (1 - p ^ (k + 2 + j) - (1 - p) ^ (k + 2 + j))) ∧
      (∏' j : ℕ, (1 - p ^ (k + 2 + j) - (1 - p) ^ (k + 2 + j))) ≤ 1 := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  let B : ℕ → ℝ := fun j => p ^ (k + 2 + j) + (1 - p) ^ (k + 2 + j)
  have hB0 : ∀ j, 0 ≤ B j := fun j => by positivity
  have hB1 : ∀ j, B j < 1 := fun j => by
    have hpos := one_sub_pow_sub_pow_pos hp0 hp1 (by omega : 2 ≤ k + 2 + j)
    dsimp only [B]
    linarith
  have hBsum : Summable B := by
    have hp_sum : Summable (fun j : ℕ => p ^ (k + 2 + j)) :=
      ((summable_geometric_of_lt_one hp0.le hp1).mul_left (p ^ (k + 2))).congr
        fun j => by ring
    have hq_sum : Summable (fun j : ℕ => (1 - p) ^ (k + 2 + j)) :=
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left ((1 - p) ^ (k + 2))).congr
        fun j => by ring
    exact hp_sum.add hq_sum
  have h := multipliable_one_sub_of_summable hB0 hB1 hBsum
  have heq :
      (∏' j : ℕ, (1 - p ^ (k + 2 + j) - (1 - p) ^ (k + 2 + j))) = ∏' j : ℕ, (1 - B j) :=
    tprod_congr fun j => by dsimp only [B]; ring
  rw [heq]
  exact h.2

/-- For `0 < p < 1`, the infinite series defining `aboveLimit p` is summable. -/
theorem summable_aboveLimit_series {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Summable (fun k : ℕ =>
      p ^ (k + 1) * ∏' j : ℕ, (1 - p ^ (k + 2 + j) - (1 - p) ^ (k + 2 + j))) := by
  have hp_sum : Summable (fun k : ℕ => p ^ (k + 1)) :=
    ((summable_geometric_of_lt_one hp0.le hp1).mul_left p).congr fun k => by ring
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hp_sum
  · exact mul_nonneg (pow_nonneg hp0.le _) (prod_one_sub_pow_bounds hp0 hp1 k).1.le
  · exact mul_le_of_le_one_right (pow_nonneg hp0.le _) (prod_one_sub_pow_bounds hp0 hp1 k).2

/-- For `1 / 2 < p < 1`, `optWinProb n p` converges to `aboveLimit p` as `n → ∞`. -/
theorem tendsto_optWinProb_above {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1) :
    Filter.Tendsto (fun n => optWinProb n p) Filter.atTop (nhds (aboveLimit p)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  let A : ℕ → ℝ := fun n => p ^ n
  let B : ℕ → ℝ := fun n => p ^ n + (1 - p) ^ n
  have hrec : ∀ n, 2 ≤ n → optWinProb n p = A n + (1 - B n) * optWinProb (n - 1) p := by
    intro n hn
    rw [optWinProb_linear_rec_above hp_half hp_lt n (by omega)]
    dsimp only [A, B]
    ring
  have hB0 : ∀ m, 2 ≤ m → 0 ≤ B m := fun m _ => by positivity
  have hB1 : ∀ m, 2 ≤ m → B m < 1 := by
    intro m hm
    have hpos := one_sub_pow_sub_pow_pos hp0 hp_lt hm
    dsimp only [B]
    linarith
  have hBsum : Summable (fun m : ℕ => B (2 + m)) := by
    have hp_sum : Summable (fun m : ℕ => p ^ (2 + m)) :=
      ((summable_geometric_of_lt_one hp0.le hp_lt).mul_left (p ^ 2)).congr fun m => by ring
    have hq_sum : Summable (fun m : ℕ => (1 - p) ^ (2 + m)) :=
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left ((1 - p) ^ 2)).congr fun m => by ring
    exact hp_sum.add hq_sum
  have hAsum : Summable (fun k : ℕ => |A (2 + k)|) := by
    have hp_sum : Summable (fun k : ℕ => p ^ (2 + k)) :=
      ((summable_geometric_of_lt_one hp0.le hp_lt).mul_left (p ^ 2)).congr fun k => by ring
    refine hp_sum.congr fun k => ?_
    dsimp only [A]
    rw [abs_of_pos (pow_pos hp0 _)]
  have htend := (tendsto_linear_recurrence (by omega : 1 ≤ 2) hrec hB0 hB1 hBsum hAsum).2
  let term : ℕ → ℝ := fun k =>
    p ^ (k + 1) * ∏' j : ℕ, (1 - p ^ (k + 2 + j) - (1 - p) ^ (k + 2 + j))
  have hterm_sum : Summable term := summable_aboveLimit_series hp0 hp_lt
  have hlim_eq :
      optWinProb (2 - 1) p * (∏' m : ℕ, (1 - B (2 + m))) +
        ∑' k : ℕ, A (2 + k) * ∏' m : ℕ, (1 - B (2 + k + 1 + m)) =
      aboveLimit p := by
    have h0 : optWinProb (2 - 1) p * (∏' m : ℕ, (1 - B (2 + m))) = term 0 := by
      rw [show (2 : ℕ) - 1 = 1 by rfl, optWinProb_one]
      dsimp only [term, B]
      rw [zero_add, pow_one]
      congr 1
      refine tprod_congr fun j => ?_
      ring
    have htail :
        (∑' k : ℕ, A (2 + k) * ∏' m : ℕ, (1 - B (2 + k + 1 + m))) = ∑' k : ℕ, term (k + 1) := by
      refine tsum_congr fun k => ?_
      dsimp only [term, A, B]
      rw [show 2 + k = k + 1 + 1 by omega]
      congr 1
      refine tprod_congr fun j => ?_
      rw [show k + 1 + 1 + 1 + j = k + 1 + 2 + j by omega]
      ring
    rw [h0, htail, ← hterm_sum.tsum_eq_zero_add, aboveLimit_def]
  rwa [hlim_eq] at htend

/-- For `1 / 2 < p < 1`, `p ≤ aboveLimit p`. -/
theorem le_aboveLimit_above {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1) :
    p ≤ aboveLimit p := by
  have hev : ∀ᶠ n : ℕ in atTop, p ≤ optWinProb n p := by
    rw [eventually_atTop]
    refine ⟨1, fun n hn => ?_⟩
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rw [optWinProb_one]
    · calc
        p = optWinProb 1 p := (optWinProb_one p).symm
        _ ≤ optWinProb n p := (optWinProb_strictMono_above hp_half hp_lt le_rfl hlt).le
  exact ge_of_tendsto (tendsto_optWinProb_above hp_half hp_lt) hev

/-- For `1 / 2 < p < 1`, `aboveLimit p < 1`. -/
theorem aboveLimit_lt_one_above {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1) :
    aboveLimit p < 1 := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  let u : ℕ → ℝ := fun n => 1 - optWinProb n p
  let A : ℕ → ℝ := fun n => (1 - p) ^ n
  let B : ℕ → ℝ := fun n => p ^ n + (1 - p) ^ n
  have hrec : ∀ n, 2 ≤ n → u n = A n + (1 - B n) * u (n - 1) := by
    intro n hn
    dsimp only [u, A, B]
    rw [optWinProb_linear_rec_above hp_half hp_lt n (by omega)]
    ring
  have hB0 : ∀ m, 2 ≤ m → 0 ≤ B m := fun m _ => by positivity
  have hB1 : ∀ m, 2 ≤ m → B m < 1 := by
    intro m hm
    have hpos := one_sub_pow_sub_pow_pos hp0 hp_lt hm
    dsimp only [B]
    linarith
  have hBsum : Summable (fun m : ℕ => B (2 + m)) := by
    have hp_sum : Summable (fun m : ℕ => p ^ (2 + m)) :=
      ((summable_geometric_of_lt_one hp0.le hp_lt).mul_left (p ^ 2)).congr fun m => by ring
    have hq_sum : Summable (fun m : ℕ => (1 - p) ^ (2 + m)) :=
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left ((1 - p) ^ 2)).congr fun m => by ring
    exact hp_sum.add hq_sum
  have hAsum : Summable (fun k : ℕ => |A (2 + k)|) := by
    have hq_sum : Summable (fun k : ℕ => (1 - p) ^ (2 + k)) :=
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left ((1 - p) ^ 2)).congr fun k => by ring
    refine hq_sum.congr fun k => ?_
    dsimp only [A]
    rw [abs_of_pos (pow_pos hq0 _)]
  have htend_u := (tendsto_linear_recurrence (by omega : 1 ≤ 2) hrec hB0 hB1 hBsum hAsum).2
  have htend_u' : Tendsto u atTop (nhds (1 - aboveLimit p)) :=
    tendsto_const_nhds.sub (tendsto_optWinProb_above hp_half hp_lt)
  have heq_lim := tendsto_nhds_unique htend_u' htend_u
  let term : ℕ → ℝ := fun k =>
    (1 - p) ^ (k + 1) * ∏' j : ℕ, (1 - p ^ (k + 2 + j) - (1 - p) ^ (k + 2 + j))
  have hterm_nonneg : ∀ k, 0 ≤ term k := fun k =>
    mul_nonneg (pow_nonneg hq0.le _) (prod_one_sub_pow_bounds hp0 hp_lt k).1.le
  have hterm_sum : Summable term := by
    have hq_sum : Summable (fun k : ℕ => (1 - p) ^ (k + 1)) :=
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left (1 - p)).congr fun k => by ring
    refine Summable.of_nonneg_of_le hterm_nonneg (fun k => ?_) hq_sum
    exact mul_le_of_le_one_right (pow_nonneg hq0.le _) (prod_one_sub_pow_bounds hp0 hp_lt k).2
  have hU_eq : 1 - aboveLimit p = ∑' k : ℕ, term k := by
    rw [heq_lim]
    have h0 : u (2 - 1) * (∏' m : ℕ, (1 - B (2 + m))) = term 0 := by
      rw [show (2 : ℕ) - 1 = 1 by rfl]
      dsimp only [u, term, B]
      rw [optWinProb_one, zero_add, pow_one]
      congr 1
      refine tprod_congr fun j => ?_
      ring
    have htail :
        (∑' k : ℕ, A (2 + k) * ∏' m : ℕ, (1 - B (2 + k + 1 + m))) = ∑' k : ℕ, term (k + 1) := by
      refine tsum_congr fun k => ?_
      dsimp only [term, A, B]
      rw [show 2 + k = k + 1 + 1 by omega]
      congr 1
      refine tprod_congr fun j => ?_
      rw [show k + 1 + 1 + 1 + j = k + 1 + 2 + j by omega]
      ring
    rw [h0, htail, ← hterm_sum.tsum_eq_zero_add]
  have hterm0_pos : 0 < term 0 :=
    mul_pos (pow_pos hq0 1) (prod_one_sub_pow_bounds hp0 hp_lt 0).1
  have hterm0_le : term 0 ≤ ∑' k : ℕ, term k := by
    simpa only [Finset.sum_singleton] using
      hterm_sum.sum_le_tsum {0} (fun k _ => hterm_nonneg k)
  linarith

/-- For `1 / 2 < p < 1`, the partial sums of the series defining `aboveLimit p` converge at
geometric rate `O(p ^ N)`. -/
theorem aboveLimit_geometric_rate {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1) :
    (fun N : ℕ =>
      (∑ k ∈ Finset.range N,
        p ^ (k + 1) * ∏' j : ℕ, (1 - p ^ (k + 2 + j) - (1 - p) ^ (k + 2 + j))) -
      aboveLimit p) =O[Filter.atTop] (fun N : ℕ => p ^ N) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < 1 - p := by linarith
  have hqp : 1 - p ≤ p := by linarith
  let A : ℕ → ℝ := fun k => p ^ (k + 1)
  let B : ℕ → ℝ := fun j => p ^ (j + 1) + (1 - p) ^ (j + 1)
  have hA : ∀ k, |A (0 + k)| ≤ 2 * p ^ k := by
    intro k
    dsimp only [A]
    rw [zero_add, abs_of_pos (pow_pos hp0 _), pow_succ']
    have hp2 : p ≤ 2 := by linarith
    exact mul_le_mul_of_nonneg_right hp2 (pow_nonneg hp0.le k)
  have hB0 : ∀ j, 0 ≤ B (0 + j) := fun j => by positivity
  have hB1 : ∀ j, B (0 + j) ≤ 2 * p ^ j := by
    intro j
    dsimp only [B]
    rw [zero_add]
    have h1 : (1 - p) ^ (j + 1) ≤ p ^ (j + 1) := pow_le_pow_left₀ hq0.le hqp (j + 1)
    have h2 : p ^ (j + 1) ≤ p ^ j := by
      rw [pow_succ']
      exact mul_le_of_le_one_left (pow_nonneg hp0.le j) hp_lt.le
    linarith
  have hrate := (linear_recurrence_geometric_rate (n₀ := 0) (C := 2) hp0.le hp_lt hA hB0 hB1).2
  refine hrate.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun N => ?_
  have hterm :
      ∀ k : ℕ,
        A (0 + k) * (∏' m : ℕ, (1 - B (0 + k + 1 + m))) =
          p ^ (k + 1) * ∏' j : ℕ, (1 - p ^ (k + 2 + j) - (1 - p) ^ (k + 2 + j)) := by
    intro k
    dsimp only [A, B]
    rw [zero_add]
    congr 1
    refine tprod_congr fun j => ?_
    rw [show k + 1 + j + 1 = k + 2 + j by omega]
    ring
  simp_rw [hterm, aboveLimit_def]

end

end Papers.arxiv_2604_22991
