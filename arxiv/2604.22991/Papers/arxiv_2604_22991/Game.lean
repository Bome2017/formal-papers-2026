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

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The All-Heads Coin Game: Policies, Bellman Equation, and Fair Coin (`p = 1/2`)

This module defines the Markov decision process for the all-heads coin-flipping game with $n$
coins and heads probability $p$, the Bellman recursion for the optimal winning probability
`optWinProb`, the canonical strategies `Policy.one` and `Policy.all`, and proves the fair-coin
results ($p = 1/2$).

## Main declarations

- `Papers.arxiv_2604_22991.Policy`: deterministic Markov policy specifying the number
  `action n k` of heads set aside when `k` of `n` coins land heads (`1 ≤ k ≤ n`).
- `Papers.arxiv_2604_22991.Policy.one`, `Papers.arxiv_2604_22991.Policy.all`,
  `Papers.arxiv_2604_22991.Policy.refuseAt`: strategy **One** (set aside `1` head if `k < n`,
  all `n` if `k = n`), strategy **All** (set aside all `k` heads), and a concrete policy refusing
  an immediate win at state `m₀ ≥ 2`.
- `Papers.arxiv_2604_22991.policyWinProb`: winning probability $v_n^\pi$ under policy $\pi$.
- `Papers.arxiv_2604_22991.optWinProb`: optimal winning probability $w_{n, p}$ defined by the
  Bellman recursion.
- `Papers.arxiv_2604_22991.strategyOneWinProb`, `Papers.arxiv_2604_22991.strategyAllWinProb`:
  linear recursions $a_{n, p}$ and $b_{n, p}$ for strategies **One** and **All**, together with
  identifications `policyWinProb_one` and `policyWinProb_all`.
- `Papers.arxiv_2604_22991.policyWinProb_le_optWinProb`,
  `Papers.arxiv_2604_22991.exists_optimal_policy`: Bellman optimality verification.
- `Papers.arxiv_2604_22991.optWinProb_half`, `Papers.arxiv_2604_22991.policyWinProb_half`,
  `Papers.arxiv_2604_22991.strategyOneWinProb_half`,
  `Papers.arxiv_2604_22991.strategyAllWinProb_half`: fair-coin ($p = 1/2$) optimality for
  all immediate-win-accepting policies.
- `Papers.arxiv_2604_22991.policyWinProb_half_lt_of_refuse`: strict suboptimality at $p = 1/2$
  when refusing the immediate win at $k = n$.

## Source correspondence

- `manuscript.tex` (`arXiv:2604.22991`):
  - Section 1: Markov policies.
  - Section 2: `\label{thm:half}`,
    `\label{rem:refuse}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_22991

public section

open Finset

/-- A deterministic Markov policy for the all-heads coin game: in state `n` (coins remaining),
when `k` coins land heads (`1 ≤ k ≤ n`), the player sets aside `action n k` heads, satisfying
`1 ≤ action n k ≤ k`. -/
@[ext]
structure Policy where
  /-- Number of heads set aside in state `n` when `k` coins land heads. -/
  action : ℕ → ℕ → ℕ
  /-- At least one head must be set aside whenever `1 ≤ k ≤ n`. -/
  one_le_action : ∀ {n k : ℕ}, 1 ≤ k → k ≤ n → 1 ≤ action n k
  /-- At most `k` heads may be set aside whenever `1 ≤ k ≤ n`. -/
  action_le : ∀ {n k : ℕ}, 1 ≤ k → k ≤ n → action n k ≤ k

namespace Policy

/-- Strategy **One**: set aside `1` head when `1 ≤ k ≤ n - 1`, and set aside all `n` heads when
`k = n`. -/
def one : Policy where
  action n k := if k = n then n else 1
  one_le_action hk1 _ := by
    split_ifs with h
    · exact h ▸ hk1
    · exact le_rfl
  action_le hk1 _ := by
    split_ifs with h
    · exact h ▸ le_rfl
    · exact hk1

@[simp]
theorem one_action_self (n : ℕ) : one.action n n = n := by
  simp [one]

theorem one_action_of_ne {n k : ℕ} (hk : k ≠ n) : one.action n k = 1 := by
  simp [one, hk]

/-- Strategy **All**: set aside every head that appears (`action n k = k`). -/
def all : Policy where
  action _ k := k
  one_le_action hk1 _ := hk1
  action_le _ _ := le_rfl

@[simp]
theorem all_action (n k : ℕ) : all.action n k = k := by
  simp [all]

/-- Concrete witness policy that refuses the immediate win at state `m₀ ≥ 2` by setting aside only
`1` head when all `m₀` coins land heads, while playing greedily in all other states. -/
def refuseAt (m₀ : ℕ) (_hm₀ : 2 ≤ m₀) : Policy where
  action n k := if n = m₀ ∧ k = m₀ then 1 else k
  one_le_action hk1 _ := by
    split_ifs
    · exact le_rfl
    · exact hk1
  action_le _ _ := by
    split_ifs with h
    · omega
    · exact le_rfl

theorem refuseAt_action_self (m₀ : ℕ) (hm₀ : 2 ≤ m₀) :
    (refuseAt m₀ hm₀).action m₀ m₀ = 1 := by
  simp [refuseAt]

/-- A policy accepts the immediate win if whenever all `n` remaining coins land heads (`n ≥ 1`),
it sets aside all `n` heads. -/
def AcceptsImmediateWin (π : Policy) : Prop :=
  ∀ n : ℕ, 1 ≤ n → π.action n n = n

theorem acceptsImmediateWin_one : one.AcceptsImmediateWin :=
  fun n _ => one_action_self n

theorem acceptsImmediateWin_all : all.AcceptsImmediateWin :=
  fun n _ => all_action n n

theorem not_acceptsImmediateWin_refuseAt (m₀ : ℕ) (hm₀ : 2 ≤ m₀) :
    ¬ (refuseAt m₀ hm₀).AcceptsImmediateWin := by
  intro h
  have h1 := h m₀ (by omega)
  rw [refuseAt_action_self m₀ hm₀] at h1
  omega

end Policy

/-- Winning probability $v_n^\pi$ starting from `n` coins under policy `π` when each coin lands
heads independently with probability `p`. -/
def policyWinProb (π : Policy) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, p =>
      ∑ k ∈ (Finset.Icc 1 (n + 1)).attach,
        (Nat.choose (n + 1) k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n + 1 - k.1) *
          policyWinProb π (n + 1 - π.action (n + 1) k.1) p
termination_by n => n
decreasing_by
  have hk1 := (Finset.mem_Icc.mp k.2).1
  have hkn := (Finset.mem_Icc.mp k.2).2
  have hact := π.one_le_action hk1 hkn
  omega

@[simp]
theorem policyWinProb_zero (π : Policy) (p : ℝ) : policyWinProb π 0 p = 1 := by
  simp [policyWinProb]

theorem policyWinProb_succ (π : Policy) (n : ℕ) (p : ℝ) :
    policyWinProb π (n + 1) p =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        (Nat.choose (n + 1) k : ℝ) * p ^ k * (1 - p) ^ (n + 1 - k) *
          policyWinProb π (n + 1 - π.action (n + 1) k) p := by
  rw [policyWinProb]
  exact Finset.sum_attach (Finset.Icc 1 (n + 1)) (fun k =>
    (Nat.choose (n + 1) k : ℝ) * p ^ k * (1 - p) ^ (n + 1 - k) *
      policyWinProb π (n + 1 - π.action (n + 1) k) p)

theorem policyWinProb_succ_of_accepts (π : Policy) (hπ : π.AcceptsImmediateWin)
    (n : ℕ) (p : ℝ) :
    policyWinProb π (n + 1) p =
      p ^ (n + 1) +
        ∑ k ∈ Finset.Icc 1 n,
          (Nat.choose (n + 1) k : ℝ) * p ^ k * (1 - p) ^ (n + 1 - k) *
            policyWinProb π (n + 1 - π.action (n + 1) k) p := by
  rw [policyWinProb_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), add_comm]
  congr 1
  rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
    hπ (n + 1) (by omega), Nat.sub_self, policyWinProb_zero, mul_one]

/-- Optimal winning probability $w_{n, p}$ starting from `n` coins with heads probability `p`,
defined by the stochastic shortest-path Bellman recursion with $w_{0, p} = 1$. -/
def optWinProb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, p =>
      p ^ (n + 1) +
        ∑ j ∈ (Finset.Icc 1 n).attach,
          (Nat.choose (n + 1) j.1 : ℝ) * p ^ (n + 1 - j.1) * (1 - p) ^ j.1 *
            ((Finset.Icc j.1 n).attach.sup'
              (Finset.attach_nonempty_iff.mpr
                (Finset.nonempty_Icc.mpr (Finset.mem_Icc.mp j.2).2))
              (fun m => optWinProb m.1 p))
termination_by n => n
decreasing_by
  have hm := (Finset.mem_Icc.mp m.2).2
  omega

@[simp]
theorem optWinProb_zero (p : ℝ) : optWinProb 0 p = 1 := by
  simp [optWinProb]

theorem optWinProb_succ (n : ℕ) (p : ℝ) :
    optWinProb (n + 1) p =
      p ^ (n + 1) +
        ∑ j ∈ Finset.Icc 1 n,
          (Nat.choose (n + 1) j : ℝ) * p ^ (n + 1 - j) * (1 - p) ^ j *
            ((insert j (Finset.Icc j n)).sup' (Finset.insert_nonempty _ _)
              (fun m => optWinProb m p)) := by
  rw [optWinProb]
  congr 1
  rw [← Finset.sum_attach (Finset.Icc 1 n) (fun j =>
    (Nat.choose (n + 1) j : ℝ) * p ^ (n + 1 - j) * (1 - p) ^ j *
      ((insert j (Finset.Icc j n)).sup' (Finset.insert_nonempty _ _)
        (fun m => optWinProb m p)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.1 ≤ n := (Finset.mem_Icc.mp j.2).2
  congr 1
  have hins : insert j.1 (Finset.Icc j.1 n) = Finset.Icc j.1 n :=
    Finset.insert_eq_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, hj⟩)
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun m _ => ?_
    exact Finset.le_sup' (fun r => optWinProb r p) (Finset.mem_insert_of_mem m.2)
  · refine Finset.sup'_le _ _ fun m hm => ?_
    have hm' : m ∈ Finset.Icc j.1 n := hins ▸ hm
    exact Finset.le_sup' (fun r : { x // x ∈ Finset.Icc j.1 n } => optWinProb r.1 p)
      (Finset.mem_attach _ ⟨m, hm'⟩)

@[simp]
theorem optWinProb_one (p : ℝ) : optWinProb 1 p = p := by
  rw [optWinProb_succ]
  simp

/-- Winning probability recursion $a_{n, p}$ under strategy **One**:
$a_{0, p} = 1$ and $a_{n+1, p} = p^{n+1} + (1 - p^{n+1} - (1 - p)^{n+1}) a_{n, p}$. -/
def strategyOneWinProb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, p =>
      p ^ (n + 1) + (1 - p ^ (n + 1) - (1 - p) ^ (n + 1)) * strategyOneWinProb n p

@[simp]
theorem strategyOneWinProb_zero (p : ℝ) : strategyOneWinProb 0 p = 1 := by
  simp [strategyOneWinProb]

@[simp]
theorem strategyOneWinProb_succ (n : ℕ) (p : ℝ) :
    strategyOneWinProb (n + 1) p =
      p ^ (n + 1) + (1 - p ^ (n + 1) - (1 - p) ^ (n + 1)) * strategyOneWinProb n p := by
  simp [strategyOneWinProb]

theorem strategyOneWinProb_one (p : ℝ) : strategyOneWinProb 1 p = p := by
  simp [strategyOneWinProb]

/-- Winning probability recursion $b_{n, p}$ under strategy **All**:
$b_{0, p} = 1$ and
$b_{n+1, p} = p^{n+1} + \sum_{j=1}^n \binom{n+1}{j} p^{n+1-j} (1 - p)^j b_{j, p}$. -/
def strategyAllWinProb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, p =>
      p ^ (n + 1) +
        ∑ j ∈ (Finset.Icc 1 n).attach,
          (Nat.choose (n + 1) j.1 : ℝ) * p ^ (n + 1 - j.1) * (1 - p) ^ j.1 *
            strategyAllWinProb j.1 p
termination_by n => n
decreasing_by
  have hj := (Finset.mem_Icc.mp j.2).2
  omega

@[simp]
theorem strategyAllWinProb_zero (p : ℝ) : strategyAllWinProb 0 p = 1 := by
  simp [strategyAllWinProb]

theorem strategyAllWinProb_succ (n : ℕ) (p : ℝ) :
    strategyAllWinProb (n + 1) p =
      p ^ (n + 1) +
        ∑ j ∈ Finset.Icc 1 n,
          (Nat.choose (n + 1) j : ℝ) * p ^ (n + 1 - j) * (1 - p) ^ j *
            strategyAllWinProb j p := by
  rw [strategyAllWinProb]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 n) (fun j =>
    (Nat.choose (n + 1) j : ℝ) * p ^ (n + 1 - j) * (1 - p) ^ j * strategyAllWinProb j p)

@[simp]
theorem strategyAllWinProb_one (p : ℝ) : strategyAllWinProb 1 p = p := by
  rw [strategyAllWinProb_succ]
  simp

private lemma sum_Icc_choose_prob_symm (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 m,
      (Nat.choose (m + 1) j : ℝ) * p ^ (m + 1 - j) * (1 - p) ^ j * f j) =
    ∑ k ∈ Finset.Icc 1 m,
      (Nat.choose (m + 1) k : ℝ) * p ^ k * (1 - p) ^ (m + 1 - k) * f (m + 1 - k) := by
  refine Finset.sum_bij (fun j _ => m + 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    have hjm := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1' := Finset.mem_Icc.mp hj₁
    have h2' := Finset.mem_Icc.mp hj₂
    omega
  · intro k hk
    have hkm := Finset.mem_Icc.mp hk
    refine ⟨m + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    have hjm := Finset.mem_Icc.mp hj
    have hsub : m + 1 - (m + 1 - j) = j := by omega
    rw [hsub, Nat.choose_symm (by omega)]

/-- Standard binomial identity: for `n ≥ 1`,
$\sum_{k=1}^{n-1} \binom{n}{k} x^k y^{n-k} = (x + y)^n - x^n - y^n$. -/
theorem sum_Icc_choose_mul_pow (n : ℕ) (hn : 1 ≤ n) (x y : ℝ) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (Nat.choose n k : ℝ) * x ^ k * y ^ (n - k) =
      (x + y) ^ n - x ^ n - y ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hbin := add_pow x y (m + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hbin
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
    Nat.choose_zero_right, Nat.sub_zero] at hbin
  have hIco : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hIcc : ∑ k ∈ Finset.Icc 1 m, (Nat.choose (m + 1) k : ℝ) * x ^ k * y ^ (m + 1 - k) =
      ∑ k ∈ Finset.range m, x ^ (k + 1) * y ^ (m + 1 - (k + 1)) *
        (Nat.choose (m + 1) (k + 1) : ℝ) := by
    rw [hIco, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_comm 1 k]
    ring
  rw [hIcc]
  linarith

/-- Symmetric binomial identity with `x = 1 - p` and `y = p`:
$\sum_{j=1}^{n-1} \binom{n}{j} p^{n-j} (1 - p)^j = 1 - p^n - (1 - p)^n$. -/
theorem sum_Icc_choose_prob (n : ℕ) (hn : 1 ≤ n) (p : ℝ) :
    ∑ j ∈ Finset.Icc 1 (n - 1), (Nat.choose n j : ℝ) * p ^ (n - j) * (1 - p) ^ j =
      1 - p ^ n - (1 - p) ^ n := by
  have h := sum_Icc_choose_mul_pow n hn (1 - p) p
  have hp : (1 - p) + p = 1 := by ring
  rw [hp, one_pow] at h
  calc
    ∑ j ∈ Finset.Icc 1 (n - 1), (Nat.choose n j : ℝ) * p ^ (n - j) * (1 - p) ^ j
      = ∑ j ∈ Finset.Icc 1 (n - 1),
          (Nat.choose n j : ℝ) * (1 - p) ^ j * p ^ (n - j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = 1 - (1 - p) ^ n - p ^ n := h
    _ = 1 - p ^ n - (1 - p) ^ n := by ring

/-- Strategy **One** achieves winning probability $a_{n, p}$ for every `n` and `p`. -/
theorem policyWinProb_one (n : ℕ) (p : ℝ) :
    policyWinProb Policy.one n p = strategyOneWinProb n p := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [policyWinProb_succ_of_accepts Policy.one Policy.acceptsImmediateWin_one n p]
      rw [strategyOneWinProb_succ]
      have hsum :
          (∑ k ∈ Finset.Icc 1 n,
            (Nat.choose (n + 1) k : ℝ) * p ^ k * (1 - p) ^ (n + 1 - k) *
              policyWinProb Policy.one (n + 1 - Policy.one.action (n + 1) k) p) =
          (∑ k ∈ Finset.Icc 1 n,
            (Nat.choose (n + 1) k : ℝ) * p ^ k * (1 - p) ^ (n + 1 - k)) *
              policyWinProb Policy.one n p := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm := Finset.mem_Icc.mp hk
        rw [Policy.one_action_of_ne (by omega), Nat.add_sub_cancel]
      rw [hsum, ih]
      have hbin := sum_Icc_choose_mul_pow (n + 1) (by omega) p (1 - p)
      have hp : p + (1 - p) = 1 := by ring
      rw [hp, one_pow, Nat.add_sub_cancel] at hbin
      rw [hbin]

/-- Strategy **All** achieves winning probability $b_{n, p}$ for every `n` and `p`. -/
theorem policyWinProb_all (n : ℕ) (p : ℝ) :
    policyWinProb Policy.all n p = strategyAllWinProb n p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp
      | succ m =>
          rw [policyWinProb_succ_of_accepts Policy.all Policy.acceptsImmediateWin_all m p]
          rw [strategyAllWinProb_succ]
          congr 1
          rw [sum_Icc_choose_prob_symm]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm := Finset.mem_Icc.mp hk
          rw [Policy.all_action, ih (m + 1 - k) (by omega)]

/-- For `p ∈ [0, 1]`, the optimal winning probability satisfies `0 ≤ optWinProb n p ≤ 1`. -/
theorem optWinProb_nonneg_and_le_one (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ optWinProb n p ∧ optWinProb n p ≤ 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp
      | succ m =>
          rw [optWinProb_succ]
          have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
          have hnonneg :
              0 ≤ ∑ j ∈ Finset.Icc 1 m,
                (Nat.choose (m + 1) j : ℝ) * p ^ (m + 1 - j) * (1 - p) ^ j *
                  ((insert j (Finset.Icc j m)).sup' (Finset.insert_nonempty _ _)
                    (fun k => optWinProb k p)) := by
            refine Finset.sum_nonneg fun j hj => ?_
            have hjm := Finset.mem_Icc.mp hj
            refine mul_nonneg (by positivity) ?_
            exact Finset.le_sup'_of_le _ (Finset.mem_insert_self j _)
              (ih j (by omega)).1
          have hle_sum :
              (∑ j ∈ Finset.Icc 1 m,
                (Nat.choose (m + 1) j : ℝ) * p ^ (m + 1 - j) * (1 - p) ^ j *
                  ((insert j (Finset.Icc j m)).sup' (Finset.insert_nonempty _ _)
                    (fun k => optWinProb k p))) ≤
              ∑ j ∈ Finset.Icc 1 m,
                (Nat.choose (m + 1) j : ℝ) * p ^ (m + 1 - j) * (1 - p) ^ j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjm := Finset.mem_Icc.mp hj
            refine mul_le_of_le_one_right (by positivity) ?_
            refine Finset.sup'_le _ _ fun k hk => ?_
            rcases Finset.mem_insert.mp hk with heq | hk'
            · rw [heq]
              exact (ih j (by omega)).2
            · exact (ih k (by have := (Finset.mem_Icc.mp hk').2; omega)).2
          have hbin := sum_Icc_choose_prob (m + 1) (by omega) p
          rw [Nat.add_sub_cancel] at hbin
          refine ⟨by positivity, ?_⟩
          have hqpow : 0 ≤ (1 - p) ^ (m + 1) := pow_nonneg hq0 _
          linarith

/-- Bellman optimality upper bound: for `p ∈ [0, 1]`, no Markov policy can exceed `optWinProb`. -/
theorem policyWinProb_le_optWinProb (π : Policy) (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    policyWinProb π n p ≤ optWinProb n p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp
      | succ m =>
          rw [policyWinProb_succ, optWinProb_succ]
          have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), add_comm]
          have htop_le :
              (Nat.choose (m + 1) (m + 1) : ℝ) * p ^ (m + 1) * (1 - p) ^ (m + 1 - (m + 1)) *
                policyWinProb π (m + 1 - π.action (m + 1) (m + 1)) p ≤ p ^ (m + 1) := by
            rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
            refine mul_le_of_le_one_right (by positivity) ?_
            have hact := π.one_le_action (by omega : 1 ≤ m + 1) le_rfl
            exact (ih _ (by omega)).trans (optWinProb_nonneg_and_le_one _ hp0 hp1).2
          have hbody_le :
              (∑ k ∈ Finset.Icc 1 m,
                (Nat.choose (m + 1) k : ℝ) * p ^ k * (1 - p) ^ (m + 1 - k) *
                  policyWinProb π (m + 1 - π.action (m + 1) k) p) ≤
              ∑ j ∈ Finset.Icc 1 m,
                (Nat.choose (m + 1) j : ℝ) * p ^ (m + 1 - j) * (1 - p) ^ j *
                  ((insert j (Finset.Icc j m)).sup' (Finset.insert_nonempty _ _)
                    (fun r => optWinProb r p)) := by
            rw [sum_Icc_choose_prob_symm]
            refine Finset.sum_le_sum fun k hk => ?_
            have hkm := Finset.mem_Icc.mp hk
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hact1 := π.one_le_action hkm.1 (by omega : k ≤ m + 1)
            have hact2 := π.action_le hkm.1 (by omega : k ≤ m + 1)
            set r := m + 1 - π.action (m + 1) k
            have hr_mem : r ∈ insert (m + 1 - k) (Finset.Icc (m + 1 - k) m) :=
              Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            exact (ih r (by omega)).trans (Finset.le_sup' (fun s => optWinProb s p) hr_mem)
          linarith

/-- Bellman attainment: for every `p : ℝ`, there exists a Markov policy `π` whose winning
probability equals `optWinProb n p` for every state `n`. -/
theorem exists_optimal_policy (p : ℝ) :
    ∃ π : Policy, ∀ n : ℕ, policyWinProb π n p = optWinProb n p := by
  classical
  have hchoice : ∀ (n j : ℕ),
      ∃ m ∈ insert j (Finset.Icc j n),
        optWinProb m p =
          (insert j (Finset.Icc j n)).sup' (Finset.insert_nonempty _ _)
            (fun r => optWinProb r p) := by
    intro n j
    obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_sup' (Finset.insert_nonempty j (Finset.Icc j n))
      (fun r => optWinProb r p)
    exact ⟨m, hm, heq.symm⟩
  choose optKeep hoptMem hoptEq using hchoice
  let π : Policy := {
    action := fun n k =>
      if k = n then n else n - optKeep (n - 1) (n - k)
    one_le_action := by
      intro n k hk1 hkn
      split_ifs with h
      · exact h ▸ hk1
      · rcases n with _ | m
        · omega
        · rw [Nat.add_sub_cancel]
          have hmem := hoptMem m (m + 1 - k)
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · rw [heq]
            omega
          · have := Finset.mem_Icc.mp hmem'
            omega
    action_le := by
      intro n k hk1 hkn
      split_ifs with h
      · exact h ▸ le_rfl
      · rcases n with _ | m
        · omega
        · rw [Nat.add_sub_cancel]
          have hmem := hoptMem m (m + 1 - k)
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · rw [heq]
            omega
          · have := Finset.mem_Icc.mp hmem'
            omega
  }
  refine ⟨π, ?_⟩
  have hacc : π.AcceptsImmediateWin := by
    intro n _
    simp [π]
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp
      | succ m =>
          rw [policyWinProb_succ_of_accepts π hacc m p, optWinProb_succ]
          congr 1
          rw [sum_Icc_choose_prob_symm]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm := Finset.mem_Icc.mp hk
          have hne : k ≠ m + 1 := by omega
          have hact : π.action (m + 1) k = m + 1 - optKeep m (m + 1 - k) := by
            simp [π, hne]
          have hmem := hoptMem m (m + 1 - k)
          have hsub_eq :
              m + 1 - (m + 1 - optKeep m (m + 1 - k)) = optKeep m (m + 1 - k) := by
            rcases Finset.mem_insert.mp hmem with heq | hmem'
            · rw [heq]
              omega
            · have := Finset.mem_Icc.mp hmem'
              omega
          have hlt : optKeep m (m + 1 - k) < m + 1 := by
            rcases Finset.mem_insert.mp hmem with heq | hmem'
            · rw [heq]
              omega
            · have := Finset.mem_Icc.mp hmem'
              omega
          rw [hact, hsub_eq, ih _ hlt, hoptEq m (m + 1 - k)]

/-! ### Section 2: The fair coin (`p = 1 / 2`) -/

/-- Fair-coin binomial identity: for `n ≥ 1`,
$\sum_{j=1}^{n-1} \binom{n}{j} (1/2)^n = 1 - 2 \cdot (1/2)^n$. -/
theorem sum_choose_half_pow (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 (n - 1), (Nat.choose n j : ℝ) * (1 / 2 : ℝ) ^ n =
      1 - 2 * (1 / 2 : ℝ) ^ n := by
  have h := sum_Icc_choose_prob n hn (1 / 2)
  have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [h12] at h
  calc
    ∑ j ∈ Finset.Icc 1 (n - 1), (Nat.choose n j : ℝ) * (1 / 2 : ℝ) ^ n
      = ∑ j ∈ Finset.Icc 1 (n - 1),
          (Nat.choose n j : ℝ) * (1 / 2 : ℝ) ^ (n - j) * (1 / 2 : ℝ) ^ j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm := Finset.mem_Icc.mp hj
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    _ = 1 - (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ n := h
    _ = 1 - 2 * (1 / 2 : ℝ) ^ n := by ring

/-- At `p = 1/2`, the optimal winning probability is `optWinProb n (1 / 2) = 1 / 2` for every
`n ≥ 1`. -/
theorem optWinProb_half (n : ℕ) (hn : 1 ≤ n) : optWinProb n (1 / 2) = 1 / 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [optWinProb_succ]
      have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [h12]
      have hsum :
          (∑ j ∈ Finset.Icc 1 m,
            (Nat.choose (m + 1) j : ℝ) * (1 / 2 : ℝ) ^ (m + 1 - j) * (1 / 2 : ℝ) ^ j *
              ((insert j (Finset.Icc j m)).sup' (Finset.insert_nonempty _ _)
                (fun r => optWinProb r (1 / 2)))) =
          (∑ j ∈ Finset.Icc 1 m, (Nat.choose (m + 1) j : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) *
            (1 / 2 : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm := Finset.mem_Icc.mp hj
        have hsup :
            (insert j (Finset.Icc j m)).sup' (Finset.insert_nonempty _ _)
              (fun r => optWinProb r (1 / 2)) = 1 / 2 := by
          refine le_antisymm ?_ ?_
          · refine Finset.sup'_le _ _ fun r hr => ?_
            rcases Finset.mem_insert.mp hr with heq | hr'
            · rw [heq]
              exact (ih j (by omega) hjm.1).le
            · have hrm := Finset.mem_Icc.mp hr'
              exact (ih r (by omega) (by omega)).le
          · exact Finset.le_sup'_of_le _ (Finset.mem_insert_self j _)
              (ih j (by omega) hjm.1).symm.le
        rw [hsup, mul_assoc ((Nat.choose (m + 1) j : ℝ)), ← pow_add,
          Nat.sub_add_cancel (by omega)]
      rw [hsum]
      have hbin := sum_choose_half_pow (m + 1) (by omega)
      rw [Nat.add_sub_cancel] at hbin
      rw [hbin]
      ring

/-- At `p = 1/2`, every policy `π` that accepts the immediate win when all `n` coins land heads
achieves winning probability `1 / 2` for every `n ≥ 1`. -/
theorem policyWinProb_half (π : Policy) (hπ : π.AcceptsImmediateWin) (n : ℕ) (hn : 1 ≤ n) :
    policyWinProb π n (1 / 2) = 1 / 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [policyWinProb_succ_of_accepts π hπ m (1 / 2)]
      have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [h12]
      have hsum :
          (∑ k ∈ Finset.Icc 1 m,
            (Nat.choose (m + 1) k : ℝ) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (m + 1 - k) *
              policyWinProb π (m + 1 - π.action (m + 1) k) (1 / 2)) =
          (∑ k ∈ Finset.Icc 1 m, (Nat.choose (m + 1) k : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) *
            (1 / 2 : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm := Finset.mem_Icc.mp hk
        have hact1 := π.one_le_action hkm.1 (by omega : k ≤ m + 1)
        have hact2 := π.action_le hkm.1 (by omega : k ≤ m + 1)
        rw [ih _ (by omega) (by omega), mul_assoc ((Nat.choose (m + 1) k : ℝ)), ← pow_add,
          Nat.add_sub_cancel' (by omega : k ≤ m + 1)]
      rw [hsum]
      have hbin := sum_choose_half_pow (m + 1) (by omega)
      rw [Nat.add_sub_cancel] at hbin
      rw [hbin]
      ring

/-- At `p = 1/2`, strategy **One** achieves winning probability `1 / 2` for every `n ≥ 1`. -/
theorem strategyOneWinProb_half (n : ℕ) (hn : 1 ≤ n) :
    strategyOneWinProb n (1 / 2) = 1 / 2 := by
  rw [← policyWinProb_one]
  exact policyWinProb_half Policy.one Policy.acceptsImmediateWin_one n hn

/-- At `p = 1/2`, strategy **All** achieves winning probability `1 / 2` for every `n ≥ 1`. -/
theorem strategyAllWinProb_half (n : ℕ) (hn : 1 ≤ n) :
    strategyAllWinProb n (1 / 2) = 1 / 2 := by
  rw [← policyWinProb_all]
  exact policyWinProb_half Policy.all Policy.acceptsImmediateWin_all n hn

/-- At `p = 1/2`, every Markov policy has winning probability at most `1 / 2` for all `n ≥ 1`. -/
theorem policyWinProb_half_le (π : Policy) (n : ℕ) (hn : 1 ≤ n) :
    policyWinProb π n (1 / 2) ≤ 1 / 2 := by
  calc
    policyWinProb π n (1 / 2) ≤ optWinProb n (1 / 2) :=
      policyWinProb_le_optWinProb π n (by norm_num) (by norm_num)
    _ = 1 / 2 := optWinProb_half n hn

/-- Any policy that refuses the immediate win at state `n` (`π.action n n < n`) achieves
strictly less than `1 / 2` at `p = 1 / 2`. -/
theorem policyWinProb_half_lt_of_refuse (π : Policy) (n : ℕ) (hn : 1 ≤ n)
    (href : π.action n n < n) :
    policyWinProb π n (1 / 2) < 1 / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [policyWinProb_succ]
  have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [h12, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
  have htop_le :
      (Nat.choose (m + 1) (m + 1) : ℝ) * (1 / 2 : ℝ) ^ (m + 1) *
        (1 / 2 : ℝ) ^ (m + 1 - (m + 1)) *
        policyWinProb π (m + 1 - π.action (m + 1) (m + 1)) (1 / 2) ≤
      (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) := by
    rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact policyWinProb_half_le π _ (by omega)
  have hbody_le :
      (∑ k ∈ Finset.Icc 1 m,
        (Nat.choose (m + 1) k : ℝ) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (m + 1 - k) *
          policyWinProb π (m + 1 - π.action (m + 1) k) (1 / 2)) ≤
      (∑ k ∈ Finset.Icc 1 m, (Nat.choose (m + 1) k : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) *
        (1 / 2 : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkm := Finset.mem_Icc.mp hk
    have hact1 := π.one_le_action hkm.1 (by omega : k ≤ m + 1)
    have hact2 := π.action_le hkm.1 (by omega : k ≤ m + 1)
    rw [mul_assoc ((Nat.choose (m + 1) k : ℝ)), ← pow_add,
      Nat.add_sub_cancel' (by omega : k ≤ m + 1)]
    exact mul_le_mul_of_nonneg_left (policyWinProb_half_le π _ (by omega)) (by positivity)
  have hbin := sum_choose_half_pow (m + 1) (by omega)
  rw [Nat.add_sub_cancel] at hbin
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
  linarith

end

end Papers.arxiv_2604_22991
