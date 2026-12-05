module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Smith, "The Sandpile Group of a Cone
   Over a Bi-Coconut Tree", arXiv:2602.18621, https://arxiv.org/abs/2602.18621. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Generalized Fibonacci Recurrences, Generating Functions, and Parameter Symmetry

This module formalizes, under standard Lean axioms, the arithmetic sequences, recurrence
identities, ordinary generating functions, analytic power-series evaluations, and parameter
symmetry underlying Dorian Smith's determination of the spanning-tree number and sandpile group of
the cone over a bi-coconut tree (`arXiv:2602.18621v1`).

## Main declarations

* `Papers.arxiv_2602_18621.bSeq`: the integer-indexed Fibonacci-type sequence $b_n^{(s_1)}$
  satisfying $b_n = b_{n-1} + b_{n-2}$ with $b_{-2} = 2^{s_1}$ and
  $b_{-1} = 2^{s_1 - 1}(s_1 + 2)$.
* `Papers.arxiv_2602_18621.bSeq_even_step`, `Papers.arxiv_2602_18621.bSeq_odd_step`,
  `Papers.arxiv_2602_18621.bSeq_linear_comb_step`: simultaneous recurrence steps in $s_1$ for
  $b_{2p-4}^{(s_1)}$ and $b_{2p-3}^{(s_1)}$.
* `Papers.arxiv_2602_18621.tCount`: the spanning-tree count formula
  $t(p, s_1, s_2) = 2^{s_2 - 1}(2 b_{2p-3}^{(s_1)} + s_2 b_{2p-4}^{(s_1)})$.
* `Papers.arxiv_2602_18621.aParam`, `Papers.arxiv_2602_18621.even_intFib_iff`, and
  `Papers.arxiv_2602_18621.even_aParam_iff`: the normalized invariant factor parameter
  $a(p, s_1, s_2) = t(p, s_1, s_2) / 2^{s_1 + s_2 - 2}$ and parity characterizations of $F_n$ and
  $a(p, s_1, s_2)$.
* `Papers.arxiv_2602_18621.xVal` and `Papers.arxiv_2602_18621.xVal_eq_aParam_div_two`: the
  upper-left block-elimination entry $x(p)$ and the identity $x(p) = a(p) / 2$.
* `Papers.arxiv_2602_18621.bGenSeries` and `Papers.arxiv_2602_18621.tGenSeries`: formal
  ordinary generating series of $b_n^{(s_1)}$ and $t(p, s_1, s_2)$ over $\mathbb{Q}$, together with
  rational closed forms `bGenSeries_eq` and `tGenSeries_eq`, analytic real power-series convergence
  `hasSum_tCount_pow` and `tsum_tCount_pow` on $|x| < (3 - \sqrt{5}) / 2$, and symmetry
  `tGenSeries_symm`, `tCount_symm`, and `aParam_symm`.
* `Papers.arxiv_2602_18621.tGenSeries_ne_stated_prefactor_one_one` and
  `Papers.arxiv_2602_18621.tsum_tCount_pow_ne_stated_prefactor_one_one_quarter`: concrete
  counterexamples certifying the prefactor $2^{s_1 + s_2 - 2}$ vs $2^{s_1 + s_2 - 1}$.

## Source correspondence

* `\label{b_n}`, `\label{b_-1}`: `bSeq`, `bSeq_rec`, `bSeq_add_two`,
  `bSeq_neg_two`, `bSeq_neg_one_of_one_le`, `bSeq_neg_one_rat`.
* `\label{b-F-relation}`: `bSeq_zero_left`, `bSeq_one_left`, `bSeq_zero_left_nat`,
  `bSeq_one_left_nat`.
* `\label{t-definition}`: `tCount`, `tCount_int_of_one_le`, `tCount_rat`, `tCount_step_s₁`.
* `\label{formula-for-a}` and `\label{formula-for-a-repeated}`: `aParam`, `two_pow_dvd_tCount`,
  `two_pow_mul_aParam`, `aParam_rat_eq_tCount_div`, `aParam_rat_eq_bSeq`, `aParam_one_one`.
* `\label{b_n neven}`, `\label{spanning-simultateneous-induction}`:
  `bSeq_even_step`, `bSeq_odd_step`, `bSeq_linear_comb_step`.
* `\label{closed_form}`: `bGenSeries_mul_denom`, `bGenSeries_eq`.
* `\label{generating-function-theorem}` and `\label{symmetry}`: `tGenSeries_mul_denom`,
  `tGenSeries_eq`, `hasSum_tCount_pow`, `tsum_tCount_pow`, `tGenSeries_symm`, `tCount_symm`,
  `aParam_symm`.
* `\label{formula-for-x}` and `\label{a-is-2x}`: `xVal`, `xVal_eq_block_expr`,
  `xVal_eq_aParam_div_two`, `two_mul_xVal_eq_aParam`, `xVal_eq_aParam_div_two_of_two_le`.

## Formalization Notes

* In `\label{generating-function-theorem}` (`main.tex` lines 241 and 883 of `arXiv:2602.18621v1`),
  the displayed prefactor of the ordinary generating function of $t(p, s_1, s_2)$ is written as
  $2^{s_1 + s_2 - 1}$, whereas the derivation in `\label{symmetry}` (`main.tex` line 920) obtains
  the true prefactor $2^{s_1 + s_2 - 2}$. We prove the exact identity with $2^{s_1 + s_2 - 2}$ in
  `tGenSeries_eq`, `hasSum_tCount_pow`, and `tsum_tCount_pow`, and provide explicit counterexamples
  at $s_1 = s_2 = 1$ (and $x = 1/4$) in `tGenSeries_ne_stated_prefactor_one_one` and
  `tsum_tCount_pow_ne_stated_prefactor_one_one_quarter`.
-/

public section

namespace Papers.arxiv_2602_18621

/-! ### Generalized Fibonacci sequence `bSeq` -/

/-- The generalized Fibonacci sequence $b_n^{(s_1)}$ indexed by $s_1 \in \mathbb{N}$ and
$n \in \mathbb{Z}$, satisfying $b_n^{(s_1)} = b_{n-1}^{(s_1)} + b_{n-2}^{(s_1)}$ with initial
values $b_{-2}^{(s_1)} = 2^{s_1}$ and $b_{-1}^{(s_1)} = 2^{s_1 - 1}(s_1 + 2)$. -/
def bSeq (s₁ : ℕ) (n : ℤ) : ℤ :=
  (2 : ℤ) ^ s₁ * Int.fib (n + 1) + ((2 : ℤ) ^ s₁ * ((s₁ : ℤ) + 2) / 2) * Int.fib (n + 2)

/-- Explicit unfolding formula for `bSeq` in terms of `Int.fib`. -/
theorem bSeq_def (s₁ : ℕ) (n : ℤ) :
    bSeq s₁ n =
      (2 : ℤ) ^ s₁ * Int.fib (n + 1) +
        ((2 : ℤ) ^ s₁ * ((s₁ : ℤ) + 2) / 2) * Int.fib (n + 2) := by rfl

private theorem half_two_pow_mul_add_two_of_one_le {s₁ : ℕ} (hs₁ : 1 ≤ s₁) :
    (2 : ℤ) ^ s₁ * ((s₁ : ℤ) + 2) / 2 = (2 : ℤ) ^ (s₁ - 1) * ((s₁ : ℤ) + 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : s₁ ≠ 0)
  have h : (2 : ℤ) ^ (k + 1) * (((k + 1 : ℕ) : ℤ) + 2) =
      2 * ((2 : ℤ) ^ k * (((k + 1 : ℕ) : ℤ) + 2)) := by rw [pow_succ]; ring
  rw [h, Nat.add_sub_cancel, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- Closed form of $b_n^{(s_1)}$ factoring out $2^{s_1 - 1}$ when $1 \le s_1$. -/
theorem bSeq_of_one_le {s₁ : ℕ} (hs₁ : 1 ≤ s₁) (n : ℤ) :
    bSeq s₁ n =
      (2 : ℤ) ^ (s₁ - 1) * (2 * Int.fib (n + 1) + ((s₁ : ℤ) + 2) * Int.fib (n + 2)) := by
  rw [bSeq_def, half_two_pow_mul_add_two_of_one_le hs₁]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : s₁ ≠ 0)
  rw [Nat.add_sub_cancel, pow_succ]; ring

/-- Initial condition $b_{-2}^{(s_1)} = 2^{s_1}$. -/
@[simp, grind =]
theorem bSeq_neg_two (s₁ : ℕ) : bSeq s₁ (-2) = (2 : ℤ) ^ s₁ := by simp [bSeq]

/-- Initial value $b_{-1}^{(0)} = 1$. -/
@[simp high, grind =]
theorem bSeq_neg_one_zero : bSeq 0 (-1) = 1 := by simp [bSeq]

/-- Initial condition $b_{-1}^{(s_1)} = 2^{s_1 - 1}(s_1 + 2)$ for $1 \le s_1$. -/
theorem bSeq_neg_one_of_one_le {s₁ : ℕ} (hs₁ : 1 ≤ s₁) :
    bSeq s₁ (-1) = (2 : ℤ) ^ (s₁ - 1) * ((s₁ : ℤ) + 2) := by
  simp [bSeq_of_one_le hs₁]

/-- Rational initial-value formula $b_{-1}^{(s_1)} = 2^{s_1 - 1}(s_1 + 2)$ valid for all
$s_1 \in \mathbb{N}$ (including $s_1 = 0$). -/
theorem bSeq_neg_one_rat (s₁ : ℕ) :
    (bSeq s₁ (-1) : ℚ) = (2 : ℚ) ^ ((s₁ : ℤ) - 1) * ((s₁ : ℚ) + 2) := by
  rcases eq_or_ne s₁ 0 with rfl | hs₁
  · norm_num [bSeq_neg_one_zero]
  · rw [bSeq_neg_one_of_one_le (Nat.one_le_iff_ne_zero.mpr hs₁)]
    push_cast
    rw [← zpow_natCast (2 : ℚ) (s₁ - 1), (by omega : ((s₁ - 1 : ℕ) : ℤ) = (s₁ : ℤ) - 1)]

/-- Forward two-term Fibonacci recurrence $b_{n+2}^{(s_1)} = b_{n+1}^{(s_1)} + b_n^{(s_1)}$. -/
theorem bSeq_add_two (s₁ : ℕ) (n : ℤ) :
    bSeq s₁ (n + 2) = bSeq s₁ (n + 1) + bSeq s₁ n := by
  simp only [bSeq]
  have h1 : Int.fib (n + 2 + 1) = Int.fib (n + 1) + Int.fib (n + 2) := by
    simpa [add_assoc] using Int.fib_add_two (n + 1)
  have h2 : Int.fib (n + 2 + 2) = Int.fib (n + 2) + Int.fib (n + 2 + 1) := by
    simpa [add_assoc] using Int.fib_add_two (n + 2)
  rw [(by ring : n + 1 + 1 = n + 2), (by ring : n + 1 + 2 = n + 2 + 1), h2, h1]; ring

/-- Two-term recurrence $b_n^{(s_1)} = b_{n-1}^{(s_1)} + b_{n-2}^{(s_1)}$ for all
$n \in \mathbb{Z}$. -/
theorem bSeq_rec (s₁ : ℕ) (n : ℤ) :
    bSeq s₁ n = bSeq s₁ (n - 1) + bSeq s₁ (n - 2) := by
  simpa [(by omega : n - 2 + 2 = n), (by omega : n - 2 + 1 = n - 1)] using bSeq_add_two s₁ (n - 2)

/-- Step-two linear recurrence $b_{n+4}^{(s_1)} = 3 b_{n+2}^{(s_1)} - b_n^{(s_1)}$. -/
theorem bSeq_add_four (s₁ : ℕ) (n : ℤ) :
    bSeq s₁ (n + 4) = 3 * bSeq s₁ (n + 2) - bSeq s₁ n := by
  have h1 := bSeq_add_two s₁ n
  have h2 : bSeq s₁ (n + 3) = bSeq s₁ (n + 2) + bSeq s₁ (n + 1) := by
    simpa [(by omega : n + 1 + 2 = n + 3), (by omega : n + 1 + 1 = n + 2)] using
      bSeq_add_two s₁ (n + 1)
  have h3 : bSeq s₁ (n + 4) = bSeq s₁ (n + 3) + bSeq s₁ (n + 2) := by
    simpa [(by omega : n + 2 + 2 = n + 4), (by omega : n + 2 + 1 = n + 3)] using
      bSeq_add_two s₁ (n + 2)
  linarith

/-- Specialization $b_n^{(0)} = F_{n+3}$ for all $n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem bSeq_zero_left (n : ℤ) : bSeq 0 n = Int.fib (n + 3) := by
  have h : Int.fib (n + 3) = Int.fib (n + 1) + Int.fib (n + 2) := by
    simpa [add_assoc] using Int.fib_add_two (n + 1)
  simp [bSeq, h]

/-- Specialization $b_n^{(1)} = F_{n+5}$ for all $n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem bSeq_one_left (n : ℤ) : bSeq 1 n = Int.fib (n + 5) := by
  have h3 : Int.fib (n + 3) = Int.fib (n + 1) + Int.fib (n + 2) := by
    simpa [add_assoc] using Int.fib_add_two (n + 1)
  have h4 : Int.fib (n + 4) = Int.fib (n + 2) + Int.fib (n + 3) := by
    simpa [add_assoc] using Int.fib_add_two (n + 2)
  have h5 : Int.fib (n + 5) = Int.fib (n + 3) + Int.fib (n + 4) := by
    simpa [add_assoc] using Int.fib_add_two (n + 3)
  rw [bSeq_of_one_le le_rfl]; norm_num; linarith

/-- Natural-number Fibonacci specialization $b_n^{(0)} = F_{n+3}$ for $n \ge -2$. -/
theorem bSeq_zero_left_nat {n : ℤ} (hn : -2 ≤ n) :
    bSeq 0 n = (Nat.fib (n + 3).toNat : ℤ) := by
  rw [bSeq_zero_left, Int.fib_of_nonneg (by omega)]

/-- Natural-number Fibonacci specialization $b_n^{(1)} = F_{n+5}$ for $n \ge -2$. -/
theorem bSeq_one_left_nat {n : ℤ} (hn : -2 ≤ n) :
    bSeq 1 n = (Nat.fib (n + 5).toNat : ℤ) := by
  rw [bSeq_one_left, Int.fib_of_nonneg (by omega)]

/-- Strict positivity $b_n^{(s_1)} > 0$ for all $s_1 \in \mathbb{N}$ and integers $n \ge -2$. -/
theorem bSeq_pos (s₁ : ℕ) {n : ℤ} (hn : -2 ≤ n) : 0 < bSeq s₁ n := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = (k : ℤ) - 2 := ⟨(n + 2).toNat, by omega⟩
  subst hk; clear hn
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 =>
      rw [(by omega : ((1 : ℕ) : ℤ) - 2 = -1)]
      rcases eq_or_ne s₁ 0 with rfl | hs₁
      · simp
      · rw [bSeq_neg_one_of_one_le (Nat.one_le_iff_ne_zero.mpr hs₁)]; positivity
    | m + 2 =>
      rw [(by push_cast; ring : (((m + 2 : ℕ) : ℤ) - 2) = (((m : ℕ) : ℤ) - 2) + 2),
        bSeq_add_two, (by push_cast; ring : (((m : ℕ) : ℤ) - 2) + 1 = ((m + 1 : ℕ) : ℤ) - 2)]
      exact add_pos (ih (m + 1) (by omega)) (ih m (by omega))

/-- Divisibility $2^{s_1 - 1} \mid b_n^{(s_1)}$ for all $1 \le s_1$ and $n \in \mathbb{Z}$. -/
theorem two_pow_sub_one_dvd_bSeq {s₁ : ℕ} (hs₁ : 1 ≤ s₁) (n : ℤ) :
    (2 : ℤ) ^ (s₁ - 1) ∣ bSeq s₁ n := by
  rw [bSeq_of_one_le hs₁]; exact dvd_mul_right _ _

/-- General parameter-shift identity
$b_n^{(s_1)} = 2 b_n^{(s_1 - 1)} + 2^{s_1 - 1} F_{n + 2}$ for $1 \le s_1$ and all
$n \in \mathbb{Z}$. -/
theorem bSeq_step_s₁ {s₁ : ℕ} (hs₁ : 1 ≤ s₁) (n : ℤ) :
    bSeq s₁ n = 2 * bSeq (s₁ - 1) n + (2 : ℤ) ^ (s₁ - 1) * Int.fib (n + 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : s₁ ≠ 0)
  rw [Nat.add_sub_cancel]
  rcases k with _ | k
  · simp only [zero_add, bSeq_one_left, bSeq_zero_left, pow_zero, one_mul]
    have h3 : Int.fib (n + 3) = Int.fib (n + 1) + Int.fib (n + 2) := by
      simpa [add_assoc] using Int.fib_add_two (n + 1)
    have h4 : Int.fib (n + 4) = Int.fib (n + 2) + Int.fib (n + 3) := by
      simpa [add_assoc] using Int.fib_add_two (n + 2)
    have h5 : Int.fib (n + 5) = Int.fib (n + 3) + Int.fib (n + 4) := by
      simpa [add_assoc] using Int.fib_add_two (n + 3)
    linarith
  · rw [bSeq_of_one_le (by omega : 1 ≤ k + 1 + 1), bSeq_of_one_le (by omega : 1 ≤ k + 1)]
    simp only [Nat.add_sub_cancel]; push_cast; rw [pow_succ (2 : ℤ) k]; ring

/-- Even-index parameter-shift identity
$b_{2p-4}^{(s_1)} = 2 b_{2p-4}^{(s_1 - 1)} + 2^{s_1 - 1} F_{2p-2}$ for $1 \le p$ and
$1 \le s_1$. -/
theorem bSeq_even_step {p s₁ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) :
    bSeq s₁ (2 * (p : ℤ) - 4) =
      2 * bSeq (s₁ - 1) (2 * (p : ℤ) - 4) + (2 : ℤ) ^ (s₁ - 1) * Int.fib (2 * (p : ℤ) - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : p ≠ 0)
  have h := bSeq_step_s₁ hs₁ (2 * ((k + 1 : ℕ) : ℤ) - 4)
  rwa [(by ring : 2 * ((k + 1 : ℕ) : ℤ) - 4 + 2 = 2 * ((k + 1 : ℕ) : ℤ) - 2)] at h

/-- Odd-index parameter-shift identity
$b_{2p-3}^{(s_1)} = 2 b_{2p-3}^{(s_1 - 1)} + 2^{s_1 - 1}(F_{2p} - F_{2p-2})$ for $1 \le p$ and
$1 \le s_1$. -/
theorem bSeq_odd_step {p s₁ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) :
    bSeq s₁ (2 * (p : ℤ) - 3) =
      2 * bSeq (s₁ - 1) (2 * (p : ℤ) - 3) +
        (2 : ℤ) ^ (s₁ - 1) * (Int.fib (2 * (p : ℤ)) - Int.fib (2 * (p : ℤ) - 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : p ≠ 0)
  have h := bSeq_step_s₁ hs₁ (2 * ((k + 1 : ℕ) : ℤ) - 3)
  have hfib := Int.fib_add_two (2 * ((k + 1 : ℕ) : ℤ) - 2)
  rw [(by ring : 2 * ((k + 1 : ℕ) : ℤ) - 2 + 2 = 2 * ((k + 1 : ℕ) : ℤ)),
    (by ring : 2 * ((k + 1 : ℕ) : ℤ) - 2 + 1 = 2 * ((k + 1 : ℕ) : ℤ) - 1)] at hfib
  rw [(by ring : 2 * ((k + 1 : ℕ) : ℤ) - 3 + 2 = 2 * ((k + 1 : ℕ) : ℤ) - 1)] at h
  rw [h, hfib]; ring

/-- Combined linear recurrence step in $s_1$ for $2 b_{2p-3}^{(s_1)} + s_2 b_{2p-4}^{(s_1)}$. -/
theorem bSeq_linear_comb_step {p s₁ : ℕ} (s₂ : ℕ) (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) :
    2 * bSeq s₁ (2 * (p : ℤ) - 3) + (s₂ : ℤ) * bSeq s₁ (2 * (p : ℤ) - 4) =
      2 * (2 * bSeq (s₁ - 1) (2 * (p : ℤ) - 3) + (s₂ : ℤ) * bSeq (s₁ - 1) (2 * (p : ℤ) - 4)) +
        (2 : ℤ) ^ (s₁ - 1) *
          (2 * Int.fib (2 * (p : ℤ)) + ((s₂ : ℤ) - 2) * Int.fib (2 * (p : ℤ) - 2)) := by
  rw [bSeq_odd_step hp hs₁, bSeq_even_step hp hs₁]; ring

/-! ### Spanning-tree count formula `tCount` and invariant-factor parameter `aParam` -/

/-- The arithmetic spanning-tree count quantity
$t(p, s_1, s_2) = 2^{s_2 - 1}(2 b_{2p-3}^{(s_1)} + s_2 b_{2p-4}^{(s_1)})$ for parameters
$p, s_1, s_2 \in \mathbb{N}$. -/
def tCount (p s₁ s₂ : ℕ) : ℕ :=
  (((2 : ℤ) ^ s₂ * (2 * bSeq s₁ (2 * (p : ℤ) - 3) + (s₂ : ℤ) * bSeq s₁ (2 * (p : ℤ) - 4))) /
    2).toNat

/-- Explicit unfolding formula for `tCount`. -/
theorem tCount_def (p s₁ s₂ : ℕ) :
    tCount p s₁ s₂ =
      (((2 : ℤ) ^ s₂ * (2 * bSeq s₁ (2 * (p : ℤ) - 3) + (s₂ : ℤ) * bSeq s₁ (2 * (p : ℤ) - 4))) /
        2).toNat := by rfl

private theorem two_dvd_tCount_num (p s₁ s₂ : ℕ) :
    (2 : ℤ) ∣
      (2 : ℤ) ^ s₂ * (2 * bSeq s₁ (2 * (p : ℤ) - 3) + (s₂ : ℤ) * bSeq s₁ (2 * (p : ℤ) - 4)) := by
  rcases s₂ with _ | s₂
  · simp
  · rw [pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _

private theorem tCount_quot_pos {p : ℕ} (hp : 1 ≤ p) (s₁ s₂ : ℕ) :
    0 < ((2 : ℤ) ^ s₂ *
      (2 * bSeq s₁ (2 * (p : ℤ) - 3) + (s₂ : ℤ) * bSeq s₁ (2 * (p : ℤ) - 4))) / 2 := by
  have hb3 : 0 < bSeq s₁ (2 * (p : ℤ) - 3) := bSeq_pos s₁ (by omega)
  have hb4 : 0 < bSeq s₁ (2 * (p : ℤ) - 4) := bSeq_pos s₁ (by omega)
  have hnonneg : 0 ≤ (s₂ : ℤ) * bSeq s₁ (2 * (p : ℤ) - 4) := by positivity
  have hpow : 1 ≤ (2 : ℤ) ^ s₂ := one_le_pow₀ (by norm_num)
  have hnum : 2 ≤ (2 : ℤ) ^ s₂ *
      (2 * bSeq s₁ (2 * (p : ℤ) - 3) + (s₂ : ℤ) * bSeq s₁ (2 * (p : ℤ) - 4)) := by nlinarith
  omega

/-- Integer cast formula for `tCount` without truncation when $1 \le p$. -/
theorem tCount_int_eq_div {p : ℕ} (hp : 1 ≤ p) (s₁ s₂ : ℕ) :
    (tCount p s₁ s₂ : ℤ) =
      ((2 : ℤ) ^ s₂ *
        (2 * bSeq s₁ (2 * (p : ℤ) - 3) + (s₂ : ℤ) * bSeq s₁ (2 * (p : ℤ) - 4))) / 2 := by
  rw [tCount_def, Int.toNat_of_nonneg (le_of_lt (tCount_quot_pos hp s₁ s₂))]

/-- Strict positivity $t(p, s_1, s_2) > 0$ for $1 \le p$ and all $s_1, s_2 \in \mathbb{N}$. -/
theorem tCount_pos {p : ℕ} (hp : 1 ≤ p) (s₁ s₂ : ℕ) : 0 < tCount p s₁ s₂ := by
  have h := tCount_quot_pos hp s₁ s₂
  rw [← tCount_int_eq_div hp s₁ s₂] at h
  exact_mod_cast h

/-- Boundary specialization $t(p, s_1, 0) = b_{2p-3}^{(s_1)}$ for $1 \le p$. -/
theorem tCount_zero_right {p : ℕ} (hp : 1 ≤ p) (s₁ : ℕ) :
    (tCount p s₁ 0 : ℤ) = bSeq s₁ (2 * (p : ℤ) - 3) := by
  rw [tCount_int_eq_div hp s₁ 0]; simp

/-- Integer formula $t(p, s_1, s_2) = 2^{s_2 - 1}(2 b_{2p-3}^{(s_1)} + s_2 b_{2p-4}^{(s_1)})$ for
$1 \le p$ and $1 \le s_2$. -/
theorem tCount_int_of_one_le {p s₂ : ℕ} (hp : 1 ≤ p) (s₁ : ℕ) (hs₂ : 1 ≤ s₂) :
    (tCount p s₁ s₂ : ℤ) =
      (2 : ℤ) ^ (s₂ - 1) *
        (2 * bSeq s₁ (2 * (p : ℤ) - 3) + (s₂ : ℤ) * bSeq s₁ (2 * (p : ℤ) - 4)) := by
  rw [tCount_int_eq_div hp s₁ s₂]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : s₂ ≠ 0)
  rw [Nat.add_sub_cancel, pow_succ', mul_assoc, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- Rational formula $t(p, s_1, s_2) = 2^{s_2 - 1}(2 b_{2p-3}^{(s_1)} + s_2 b_{2p-4}^{(s_1)})$
valid for $1 \le p$ and all $s_1, s_2 \in \mathbb{N}$ (including $s_2 = 0$). -/
theorem tCount_rat {p : ℕ} (hp : 1 ≤ p) (s₁ s₂ : ℕ) :
    (tCount p s₁ s₂ : ℚ) =
      (2 : ℚ) ^ ((s₂ : ℤ) - 1) *
        (2 * (bSeq s₁ (2 * (p : ℤ) - 3) : ℚ) + (s₂ : ℚ) * (bSeq s₁ (2 * (p : ℤ) - 4) : ℚ)) := by
  have hcast : (tCount p s₁ s₂ : ℚ) = ((tCount p s₁ s₂ : ℤ) : ℚ) := by norm_cast
  rw [hcast, tCount_int_eq_div hp s₁ s₂]
  obtain ⟨q, hq⟩ := two_dvd_tCount_num p s₁ s₂
  rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hq' : (2 * q : ℚ) =
      (2 : ℚ) ^ s₂ *
        (2 * (bSeq s₁ (2 * (p : ℤ) - 3) : ℚ) + (s₂ : ℚ) * (bSeq s₁ (2 * (p : ℤ) - 4) : ℚ)) := by
    exact_mod_cast hq.symm
  rw [(by linarith : (q : ℚ) =
      ((2 : ℚ) ^ s₂ * (2 * (bSeq s₁ (2 * (p : ℤ) - 3) : ℚ) +
        (s₂ : ℚ) * (bSeq s₁ (2 * (p : ℤ) - 4) : ℚ))) / 2),
    zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
  ring

/-- Base specialization $t(p, 1, s_2) = 2^{s_2 - 1}(2 F_{2p+2} + s_2 F_{2p+1})$ for $1 \le p$ and
$1 \le s_2$. -/
theorem tCount_one_left {p s₂ : ℕ} (hp : 1 ≤ p) (hs₂ : 1 ≤ s₂) :
    (tCount p 1 s₂ : ℤ) =
      (2 : ℤ) ^ (s₂ - 1) *
        (2 * (Nat.fib (2 * p + 2) : ℤ) + (s₂ : ℤ) * (Nat.fib (2 * p + 1) : ℤ)) := by
  rw [tCount_int_of_one_le hp 1 hs₂, bSeq_one_left, bSeq_one_left,
    (by push_cast; ring : 2 * (p : ℤ) - 3 + 5 = ((2 * p + 2 : ℕ) : ℤ)),
    (by push_cast; ring : 2 * (p : ℤ) - 4 + 5 = ((2 * p + 1 : ℕ) : ℤ)),
    Int.fib_natCast, Int.fib_natCast]

/-- Inductive recurrence step in $s_1$ for $t(p, s_1, s_2)$ when $1 \le p$, $1 \le s_1$, and
$1 \le s_2$. -/
theorem tCount_step_s₁ {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    (tCount p s₁ s₂ : ℤ) =
      2 * (tCount p (s₁ - 1) s₂ : ℤ) +
        (2 : ℤ) ^ (s₁ + s₂ - 2) *
          (2 * (Nat.fib (2 * p) : ℤ) + ((s₂ : ℤ) - 2) * (Nat.fib (2 * p - 2) : ℤ)) := by
  rw [tCount_int_of_one_le hp s₁ hs₂, tCount_int_of_one_le hp (s₁ - 1) hs₂,
    bSeq_linear_comb_step s₂ hp hs₁]
  have hf1 : Int.fib (2 * (p : ℤ)) = (Nat.fib (2 * p) : ℤ) := by
    rw [(by push_cast; ring : 2 * (p : ℤ) = ((2 * p : ℕ) : ℤ)), Int.fib_natCast]
  have hf2 : Int.fib (2 * (p : ℤ) - 2) = (Nat.fib (2 * p - 2) : ℤ) := by
    rw [(by omega : 2 * (p : ℤ) - 2 = ((2 * p - 2 : ℕ) : ℤ)), Int.fib_natCast]
  have hpow : (2 : ℤ) ^ (s₂ - 1) * (2 : ℤ) ^ (s₁ - 1) = (2 : ℤ) ^ (s₁ + s₂ - 2) := by
    rw [← pow_add]; congr 1; omega
  rw [hf1, hf2]
  linear_combination
    (2 * (Nat.fib (2 * p) : ℤ) + ((s₂ : ℤ) - 2) * (Nat.fib (2 * p - 2) : ℤ)) * hpow

/-- Integer linear recurrence
$t(n + 3, s_1, s_2) = 3 t(n + 2, s_1, s_2) - t(n + 1, s_1, s_2)$ in the path-length parameter. -/
theorem tCount_rec_int (n s₁ s₂ : ℕ) :
    (tCount (n + 3) s₁ s₂ : ℤ) = 3 * (tCount (n + 2) s₁ s₂ : ℤ) - (tCount (n + 1) s₁ s₂ : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [tCount_rat (by omega), tCount_rat (by omega), tCount_rat (by omega)]
  have hb_odd : (bSeq s₁ (2 * ((n + 3 : ℕ) : ℤ) - 3) : ℚ) =
      3 * (bSeq s₁ (2 * ((n + 2 : ℕ) : ℤ) - 3) : ℚ) -
        (bSeq s₁ (2 * ((n + 1 : ℕ) : ℤ) - 3) : ℚ) := by
    have h := bSeq_add_four s₁ (2 * (n : ℤ) - 1)
    rw [(by push_cast; ring : 2 * (n : ℤ) - 1 + 4 = 2 * ((n + 3 : ℕ) : ℤ) - 3),
      (by push_cast; ring : 2 * (n : ℤ) - 1 + 2 = 2 * ((n + 2 : ℕ) : ℤ) - 3),
      (by push_cast; ring : 2 * (n : ℤ) - 1 = 2 * ((n + 1 : ℕ) : ℤ) - 3)] at h
    exact_mod_cast h
  have hb_even : (bSeq s₁ (2 * ((n + 3 : ℕ) : ℤ) - 4) : ℚ) =
      3 * (bSeq s₁ (2 * ((n + 2 : ℕ) : ℤ) - 4) : ℚ) -
        (bSeq s₁ (2 * ((n + 1 : ℕ) : ℤ) - 4) : ℚ) := by
    have h := bSeq_add_four s₁ (2 * (n : ℤ) - 2)
    rw [(by push_cast; ring : 2 * (n : ℤ) - 2 + 4 = 2 * ((n + 3 : ℕ) : ℤ) - 4),
      (by push_cast; ring : 2 * (n : ℤ) - 2 + 2 = 2 * ((n + 2 : ℕ) : ℤ) - 4),
      (by push_cast; ring : 2 * (n : ℤ) - 2 = 2 * ((n + 1 : ℕ) : ℤ) - 4)] at h
    exact_mod_cast h
  rw [hb_odd, hb_even]; ring

/-- Subtraction-free natural-number recurrence
$t(n + 3, s_1, s_2) + t(n + 1, s_1, s_2) = 3 t(n + 2, s_1, s_2)$. -/
theorem tCount_add_three_add_one (n s₁ s₂ : ℕ) :
    tCount (n + 3) s₁ s₂ + tCount (n + 1) s₁ s₂ = 3 * tCount (n + 2) s₁ s₂ := by
  have h := tCount_rec_int n s₁ s₂; omega

/-- Natural-number recurrence
$t(n + 3, s_1, s_2) = 3 t(n + 2, s_1, s_2) - t(n + 1, s_1, s_2)$. -/
theorem tCount_add_three (n s₁ s₂ : ℕ) :
    tCount (n + 3) s₁ s₂ = 3 * tCount (n + 2) s₁ s₂ - tCount (n + 1) s₁ s₂ := by
  have h := tCount_add_three_add_one n s₁ s₂; omega

/-- The normalized sandpile invariant-factor parameter
$a(p, s_1, s_2) = t(p, s_1, s_2) / 2^{s_1 + s_2 - 2}$. -/
def aParam (p s₁ s₂ : ℕ) : ℕ :=
  tCount p s₁ s₂ / 2 ^ (s₁ + s₂ - 2)

/-- Explicit unfolding formula for `aParam`. -/
theorem aParam_def (p s₁ s₂ : ℕ) :
    aParam p s₁ s₂ = tCount p s₁ s₂ / 2 ^ (s₁ + s₂ - 2) := by rfl

/-- Exact divisibility $2^{s_1 + s_2 - 2} \mid t(p, s_1, s_2)$ for $1 \le p$, $1 \le s_1$, and
$1 \le s_2$. -/
theorem two_pow_dvd_tCount {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    2 ^ (s₁ + s₂ - 2) ∣ tCount p s₁ s₂ := by
  rw [← Int.ofNat_dvd]; push_cast; rw [tCount_int_of_one_le hp s₁ hs₂]
  obtain ⟨u, hu⟩ := two_pow_sub_one_dvd_bSeq hs₁ (2 * (p : ℤ) - 3)
  obtain ⟨v, hv⟩ := two_pow_sub_one_dvd_bSeq hs₁ (2 * (p : ℤ) - 4)
  have hpow : (2 : ℤ) ^ (s₁ + s₂ - 2) = (2 : ℤ) ^ (s₂ - 1) * (2 : ℤ) ^ (s₁ - 1) := by
    rw [← pow_add]; congr 1; omega
  refine ⟨2 * u + (s₂ : ℤ) * v, ?_⟩
  rw [hu, hv, hpow]; ring

/-- Exact factorization $2^{s_1 + s_2 - 2} a(p, s_1, s_2) = t(p, s_1, s_2)$ for $1 \le p$,
$1 \le s_1$, and $1 \le s_2$. -/
theorem two_pow_mul_aParam {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    2 ^ (s₁ + s₂ - 2) * aParam p s₁ s₂ = tCount p s₁ s₂ :=
  Nat.mul_div_cancel' (two_pow_dvd_tCount hp hs₁ hs₂)

/-- Strict positivity $a(p, s_1, s_2) > 0$ for $1 \le p$, $1 \le s_1$, and $1 \le s_2$. -/
theorem aParam_pos {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    0 < aParam p s₁ s₂ := by
  have ht : 0 < tCount p s₁ s₂ := tCount_pos hp s₁ s₂
  rw [← two_pow_mul_aParam hp hs₁ hs₂] at ht
  exact Nat.pos_of_mul_pos_left ht

/-- Rational quotient identity $a(p, s_1, s_2) = t(p, s_1, s_2) / 2^{s_1 + s_2 - 2}$ for $1 \le p$,
$1 \le s_1$, and $1 \le s_2$. -/
theorem aParam_rat_eq_tCount_div {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    (aParam p s₁ s₂ : ℚ) = (tCount p s₁ s₂ : ℚ) / (2 : ℚ) ^ (s₁ + s₂ - 2) := by
  have hmul : (2 : ℚ) ^ (s₁ + s₂ - 2) * (aParam p s₁ s₂ : ℚ) = (tCount p s₁ s₂ : ℚ) := by
    exact_mod_cast two_pow_mul_aParam hp hs₁ hs₂
  rw [eq_div_iff (by positivity), mul_comm]
  exact hmul

/-- Rational formula $a(p, s_1, s_2) = 2^{1 - s_1}(2 b_{2p-3}^{(s_1)} + s_2 b_{2p-4}^{(s_1)})$ for
$1 \le p$, $1 \le s_1$, and $1 \le s_2$. -/
theorem aParam_rat_eq_bSeq {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    (aParam p s₁ s₂ : ℚ) =
      (2 : ℚ) ^ (1 - (s₁ : ℤ)) *
        (2 * (bSeq s₁ (2 * (p : ℤ) - 3) : ℚ) + (s₂ : ℚ) * (bSeq s₁ (2 * (p : ℤ) - 4) : ℚ)) := by
  rw [aParam_rat_eq_tCount_div hp hs₁ hs₂, tCount_rat hp s₁ s₂,
    ← zpow_natCast (2 : ℚ) (s₁ + s₂ - 2), (by omega : ((s₁ + s₂ - 2 : ℕ) : ℤ) = (s₁ : ℤ) + s₂ - 2),
    div_eq_iff (zpow_ne_zero _ (by norm_num))]
  have hpow : (2 : ℚ) ^ ((s₂ : ℤ) - 1) =
      (2 : ℚ) ^ (1 - (s₁ : ℤ)) * (2 : ℚ) ^ ((s₁ : ℤ) + s₂ - 2) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  linear_combination
    (2 * (bSeq s₁ (2 * (p : ℤ) - 3) : ℚ) + (s₂ : ℚ) * (bSeq s₁ (2 * (p : ℤ) - 4) : ℚ)) * hpow

/-- Path-graph specialization $a(p, 1, 1) = F_{2p + 4}$ for $1 \le p$. -/
theorem aParam_one_one {p : ℕ} (hp : 1 ≤ p) : aParam p 1 1 = Nat.fib (2 * p + 4) := by
  apply Nat.cast_injective (R := ℤ)
  have ht := tCount_one_left hp le_rfl
  have ha : aParam p 1 1 = tCount p 1 1 := by simp [aParam]
  rw [ha, ht]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_one]
  have hf3 : Nat.fib (2 * p + 3) = Nat.fib (2 * p + 1) + Nat.fib (2 * p + 2) := Nat.fib_add_two
  have hf4 : Nat.fib (2 * p + 4) = Nat.fib (2 * p + 2) + Nat.fib (2 * p + 3) := Nat.fib_add_two
  push_cast [hf4, hf3]; ring

/-! ### Block-elimination entry `xVal` and relation to `aParam` -/

/-- The upper-left block-triangular entry
$x(p, s_1, s_2) = (2 s_1 + 2 s_2 + \frac{1}{2} s_1 s_2 + 8) F_{2p-2} -
(s_1 + s_2 + 8) F_{2p-4} + 2 F_{2p-6}$ arising in the relation-matrix reduction. -/
def xVal (p s₁ s₂ : ℕ) : ℚ :=
  (2 * (s₁ : ℚ) + 2 * s₂ + (s₁ : ℚ) * s₂ / 2 + 8) * (Int.fib (2 * (p : ℤ) - 2) : ℚ) -
    ((s₁ : ℚ) + s₂ + 8) * (Int.fib (2 * (p : ℤ) - 4) : ℚ) +
    2 * (Int.fib (2 * (p : ℤ) - 6) : ℚ)

/-- Explicit unfolding formula for `xVal`. -/
theorem xVal_def (p s₁ s₂ : ℕ) :
    xVal p s₁ s₂ =
      (2 * (s₁ : ℚ) + 2 * s₂ + (s₁ : ℚ) * s₂ / 2 + 8) * (Int.fib (2 * (p : ℤ) - 2) : ℚ) -
        ((s₁ : ℚ) + s₂ + 8) * (Int.fib (2 * (p : ℤ) - 4) : ℚ) +
        2 * (Int.fib (2 * (p : ℤ) - 6) : ℚ) := by rfl

/-- Algebraic equivalence between `xVal` and the relation-matrix elimination expression
$2(d f + e) - s_2 d - s_1(g f + h - \frac{1}{2} s_2 g)$, where
$d = (s_1 + 2) F_{2p-2} - F_{2p-4}$, $e = F_{2p-6} - (s_1 + 2) F_{2p-4}$, $f = s_2 + 2$,
$g = F_{2p-2}$, and $h = -F_{2p-4}$. -/
theorem xVal_eq_block_expr (p s₁ s₂ : ℕ) :
    let d : ℚ :=
      ((s₁ : ℚ) + 2) * (Int.fib (2 * (p : ℤ) - 2) : ℚ) - (Int.fib (2 * (p : ℤ) - 4) : ℚ)
    let e : ℚ :=
      (Int.fib (2 * (p : ℤ) - 6) : ℚ) - ((s₁ : ℚ) + 2) * (Int.fib (2 * (p : ℤ) - 4) : ℚ)
    let f : ℚ := (s₂ : ℚ) + 2
    let g : ℚ := (Int.fib (2 * (p : ℤ) - 2) : ℚ)
    let h : ℚ := -(Int.fib (2 * (p : ℤ) - 4) : ℚ)
    xVal p s₁ s₂ =
      2 * (d * f + e) - (s₂ : ℚ) * d - (s₁ : ℚ) * (g * f + h - (s₂ : ℚ) * g / 2) := by
  dsimp only; rw [xVal_def]; ring

private theorem intFib_step_rat (m : ℤ) :
    (Int.fib m : ℚ) = (Int.fib (m - 2) : ℚ) + (Int.fib (m - 1) : ℚ) := by
  have h := Int.fib_add_two (m - 2)
  rw [(by ring : m - 2 + 2 = m), (by ring : m - 2 + 1 = m - 1)] at h
  exact_mod_cast h

/-- Key identity $x(p, s_1, s_2) = a(p, s_1, s_2) / 2$ for $1 \le p$, $1 \le s_1$, and
$1 \le s_2$. -/
theorem xVal_eq_aParam_div_two {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    xVal p s₁ s₂ = (aParam p s₁ s₂ : ℚ) / 2 := by
  rw [aParam_rat_eq_bSeq hp hs₁ hs₂, bSeq_of_one_le hs₁, bSeq_of_one_le hs₁]
  push_cast
  have hexp : (2 : ℚ) ^ (1 - (s₁ : ℤ)) * (2 : ℚ) ^ (s₁ - 1) = 1 := by
    rw [← zpow_natCast (2 : ℚ) (s₁ - 1), (by omega : ((s₁ - 1 : ℕ) : ℤ) = (s₁ : ℤ) - 1),
      ← zpow_add₀ (by norm_num)]
    norm_num
  rw [(by ring : 2 * (p : ℤ) - 3 + 1 = 2 * (p : ℤ) - 2),
    (by ring : 2 * (p : ℤ) - 3 + 2 = 2 * (p : ℤ) - 1),
    (by ring : 2 * (p : ℤ) - 4 + 1 = 2 * (p : ℤ) - 3),
    (by ring : 2 * (p : ℤ) - 4 + 2 = 2 * (p : ℤ) - 2)]
  have hcancel :
      (2 : ℚ) ^ (1 - (s₁ : ℤ)) *
        (2 * ((2 : ℚ) ^ (s₁ - 1) *
            (2 * (Int.fib (2 * (p : ℤ) - 2) : ℚ) +
              ((s₁ : ℚ) + 2) * (Int.fib (2 * (p : ℤ) - 1) : ℚ))) +
          (s₂ : ℚ) * ((2 : ℚ) ^ (s₁ - 1) *
            (2 * (Int.fib (2 * (p : ℤ) - 3) : ℚ) +
              ((s₁ : ℚ) + 2) * (Int.fib (2 * (p : ℤ) - 2) : ℚ)))) =
        2 * (2 * (Int.fib (2 * (p : ℤ) - 2) : ℚ) +
            ((s₁ : ℚ) + 2) * (Int.fib (2 * (p : ℤ) - 1) : ℚ)) +
          (s₂ : ℚ) * (2 * (Int.fib (2 * (p : ℤ) - 3) : ℚ) +
            ((s₁ : ℚ) + 2) * (Int.fib (2 * (p : ℤ) - 2) : ℚ)) := by
    linear_combination
      (2 * (2 * (Int.fib (2 * (p : ℤ) - 2) : ℚ) +
          ((s₁ : ℚ) + 2) * (Int.fib (2 * (p : ℤ) - 1) : ℚ)) +
        (s₂ : ℚ) * (2 * (Int.fib (2 * (p : ℤ) - 3) : ℚ) +
          ((s₁ : ℚ) + 2) * (Int.fib (2 * (p : ℤ) - 2) : ℚ))) * hexp
  have hf1 := intFib_step_rat (2 * (p : ℤ) - 1)
  have hf2 := intFib_step_rat (2 * (p : ℤ) - 2)
  have hf3 := intFib_step_rat (2 * (p : ℤ) - 3)
  have hf4 := intFib_step_rat (2 * (p : ℤ) - 4)
  rw [(by ring : 2 * (p : ℤ) - 1 - 2 = 2 * (p : ℤ) - 3),
    (by ring : 2 * (p : ℤ) - 1 - 1 = 2 * (p : ℤ) - 2)] at hf1
  rw [(by ring : 2 * (p : ℤ) - 2 - 2 = 2 * (p : ℤ) - 4),
    (by ring : 2 * (p : ℤ) - 2 - 1 = 2 * (p : ℤ) - 3)] at hf2
  rw [(by ring : 2 * (p : ℤ) - 3 - 2 = 2 * (p : ℤ) - 5),
    (by ring : 2 * (p : ℤ) - 3 - 1 = 2 * (p : ℤ) - 4)] at hf3
  rw [(by ring : 2 * (p : ℤ) - 4 - 2 = 2 * (p : ℤ) - 6),
    (by ring : 2 * (p : ℤ) - 4 - 1 = 2 * (p : ℤ) - 5)] at hf4
  rw [hcancel, xVal_def, hf1, hf2, hf3, hf4]; ring

/-- Equivalent doubled form $2 x(p, s_1, s_2) = a(p, s_1, s_2)$ for $1 \le p$, $1 \le s_1$, and
$1 \le s_2$. -/
theorem two_mul_xVal_eq_aParam {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    2 * xVal p s₁ s₂ = (aParam p s₁ s₂ : ℚ) := by
  rw [xVal_eq_aParam_div_two hp hs₁ hs₂]; ring

/-- Specialization of $x(p, s_1, s_2) = a(p, s_1, s_2) / 2$ under the hypothesis $2 \le p$. -/
theorem xVal_eq_aParam_div_two_of_two_le {p s₁ s₂ : ℕ} (hp : 2 ≤ p) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    xVal p s₁ s₂ = (aParam p s₁ s₂ : ℚ) / 2 :=
  xVal_eq_aParam_div_two (Nat.one_le_of_lt hp) hs₁ hs₂

/-- Integer Fibonacci combination formula for $a(p, s_1, s_2)$ when $1 \le p$, $1 \le s_1$, and
$1 \le s_2$. -/
theorem aParam_int_eq_fib_comb {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    (aParam p s₁ s₂ : ℤ) =
      (4 * (s₁ : ℤ) + 4 * s₂ + (s₁ : ℤ) * s₂ + 16) * Int.fib (2 * (p : ℤ) - 2) -
        2 * ((s₁ : ℤ) + s₂ + 8) * Int.fib (2 * (p : ℤ) - 4) +
        4 * Int.fib (2 * (p : ℤ) - 6) := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [← two_mul_xVal_eq_aParam hp hs₁ hs₂, xVal_def]; ring

/-- An integer-indexed Fibonacci number $F_n$ is even if and only if $3 \mid n$. -/
theorem even_intFib_iff (n : ℤ) : Even (Int.fib n) ↔ (3 : ℤ) ∣ n := by
  have hstep : ∀ m : ℤ, Even (Int.fib (m + 3)) ↔ Even (Int.fib m) := by
    intro m
    have h1 := Int.fib_add_two m
    have h2 : Int.fib (m + 3) = Int.fib (m + 1) + Int.fib (m + 2) := by
      simpa [add_assoc] using Int.fib_add_two (m + 1)
    rw [(by linarith : Int.fib (m + 3) = Int.fib m + 2 * Int.fib (m + 1)), Int.even_add]; simp
  have hmod : Even (Int.fib n) ↔ Even (Int.fib (n % 3)) := by
    conv_lhs => rw [(Int.emod_add_mul_ediv n 3).symm]
    generalize n / 3 = q
    obtain ⟨k, rfl | rfl⟩ := q.eq_nat_or_neg
    · induction k with
      | zero => simp
      | succ k ih =>
        rw [(by push_cast; ring : n % 3 + 3 * ((k + 1 : ℕ) : ℤ) = (n % 3 + 3 * (k : ℤ)) + 3),
          hstep, ih]
    · induction k with
      | zero => simp
      | succ k ih =>
        rw [← ih,
          (by push_cast; ring : n % 3 + 3 * (-(k : ℤ)) = (n % 3 + 3 * (-((k + 1 : ℕ) : ℤ))) + 3),
          hstep]
  rw [hmod]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hrem | hrem | hrem <;>
    simp [Int.dvd_iff_emod_eq_zero, hrem]

/-- Parity characterization of $a(p, s_1, s_2)$: for $1 \le p$, $1 \le s_1$, and $1 \le s_2$,
$a(p, s_1, s_2)$ is even if and only if $s_1$ is even, $s_2$ is even, or $p \equiv 1 \pmod 3$. -/
theorem even_aParam_iff {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    Even (aParam p s₁ s₂) ↔ Even s₁ ∨ Even s₂ ∨ p % 3 = 1 := by
  rw [← Int.even_natCast, aParam_int_eq_fib_comb hp hs₁ hs₂]
  have hdecomp :
      (4 * (s₁ : ℤ) + 4 * s₂ + (s₁ : ℤ) * s₂ + 16) * Int.fib (2 * (p : ℤ) - 2) -
        2 * ((s₁ : ℤ) + s₂ + 8) * Int.fib (2 * (p : ℤ) - 4) +
        4 * Int.fib (2 * (p : ℤ) - 6) =
      (s₁ : ℤ) * s₂ * Int.fib (2 * (p : ℤ) - 2) +
        2 * ((2 * (s₁ : ℤ) + 2 * s₂ + 8) * Int.fib (2 * (p : ℤ) - 2) -
          ((s₁ : ℤ) + s₂ + 8) * Int.fib (2 * (p : ℤ) - 4) +
          2 * Int.fib (2 * (p : ℤ) - 6)) := by ring
  rw [hdecomp, Int.even_add]
  simp only [even_two_mul, iff_true, Int.even_mul, Int.even_natCast, even_intFib_iff,
    (by omega : ((3 : ℤ) ∣ 2 * (p : ℤ) - 2) ↔ p % 3 = 1), or_assoc]

/-! ### Ordinary generating functions in `PowerSeries ℚ` and parameter symmetry -/

/-- Formal ordinary generating series
$B(X) = \sum_{k=0}^{\infty} b_{k-2}^{(s_1)} X^k \in \mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def bGenSeries (s₁ : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ (bSeq s₁ ((k : ℤ) - 2) : ℚ)

/-- Explicit unfolding formula for `bGenSeries`. -/
theorem bGenSeries_def (s₁ : ℕ) :
    bGenSeries s₁ = PowerSeries.mk fun k ↦ (bSeq s₁ ((k : ℤ) - 2) : ℚ) := by rfl

/-- Coefficient $k$ of `bGenSeries s₁` equals $b_{k-2}^{(s_1)}$. -/
@[simp, grind =]
theorem coeff_bGenSeries (s₁ k : ℕ) :
    PowerSeries.coeff k (bGenSeries s₁) = (bSeq s₁ ((k : ℤ) - 2) : ℚ) := by
  exact PowerSeries.coeff_mk k _

/-- Constant coefficient of `bGenSeries s₁` equals $2^{s_1}$. -/
@[simp, grind =]
theorem constantCoeff_bGenSeries (s₁ : ℕ) :
    PowerSeries.constantCoeff (bGenSeries s₁) = (2 : ℚ) ^ s₁ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_bGenSeries]; simp

private theorem isUnit_one_sub_X_sub_X_sq :
    IsUnit (1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℚ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp

/-- Polynomial-cleared functional equation
$B(X)(1 - X - X^2) = 2^{s_1 - 1}(2 + s_1 X)$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem bGenSeries_mul_denom (s₁ : ℕ) :
    bGenSeries s₁ * (1 - PowerSeries.X - PowerSeries.X ^ 2) =
      PowerSeries.C ((2 : ℚ) ^ ((s₁ : ℤ) - 1)) *
        (2 + PowerSeries.C (s₁ : ℚ) * PowerSeries.X) := by
  ext n
  have hmul :
      bGenSeries s₁ * (1 - PowerSeries.X - PowerSeries.X ^ 2) =
        bGenSeries s₁ - bGenSeries s₁ * PowerSeries.X - bGenSeries s₁ * PowerSeries.X ^ 2 := by
    ring
  have hrhs_coeff :
      PowerSeries.coeff n
        (PowerSeries.C ((2 : ℚ) ^ ((s₁ : ℤ) - 1)) *
          (2 + PowerSeries.C (s₁ : ℚ) * PowerSeries.X)) =
        (2 : ℚ) ^ ((s₁ : ℤ) - 1) *
          (PowerSeries.coeff n (PowerSeries.C 2) +
            (s₁ : ℚ) * PowerSeries.coeff n PowerSeries.X) := by
    rw [PowerSeries.coeff_C_mul, ← map_ofNat PowerSeries.C 2, map_add, PowerSeries.coeff_C_mul]
  rw [hmul, map_sub, map_sub, hrhs_coeff]
  match n with
  | 0 =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_bGenSeries,
      PowerSeries.coeff_mul_X_pow', Nat.not_le_of_gt (by decide : 0 < 2),
      ite_false, sub_zero, map_mul, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, mul_zero, add_zero]
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]; ring
  | 1 =>
    have hX2 : PowerSeries.coeff 1 (bGenSeries s₁ * PowerSeries.X ^ 2) = 0 := by
      rw [PowerSeries.coeff_mul_X_pow']; simp
    rw [PowerSeries.coeff_succ_mul_X, hX2, sub_zero, coeff_bGenSeries, coeff_bGenSeries,
      PowerSeries.coeff_C_of_ne_zero one_ne_zero, zero_add, PowerSeries.coeff_one_X, mul_one,
      (by omega : ((1 : ℕ) : ℤ) - 2 = -1), (by omega : ((0 : ℕ) : ℤ) - 2 = -2),
      bSeq_neg_one_rat, bSeq_neg_two]
    push_cast; rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]; ring
  | k + 2 =>
    have hXk2 : PowerSeries.coeff (k + 2) (PowerSeries.X : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_X, ite_eq_right_iff]; omega
    rw [PowerSeries.coeff_succ_mul_X (k + 1) (bGenSeries s₁),
      PowerSeries.coeff_mul_X_pow (bGenSeries s₁) 2 k, coeff_bGenSeries, coeff_bGenSeries,
      coeff_bGenSeries, PowerSeries.coeff_C_of_ne_zero (by omega), hXk2]
    have hrec : (bSeq s₁ (((k + 2 : ℕ) : ℤ) - 2) : ℚ) =
        (bSeq s₁ (((k + 1 : ℕ) : ℤ) - 2) : ℚ) + (bSeq s₁ ((k : ℤ) - 2) : ℚ) := by
      have h := bSeq_add_two s₁ ((k : ℤ) - 2)
      rw [(by push_cast; ring : (k : ℤ) - 2 + 2 = ((k + 2 : ℕ) : ℤ) - 2),
        (by push_cast; ring : (k : ℤ) - 2 + 1 = ((k + 1 : ℕ) : ℤ) - 2)] at h
      exact_mod_cast h
    rw [hrec]; ring

/-- Rational closed form $B(X) = 2^{s_1 - 1}(2 + s_1 X)(1 - X - X^2)^{-1}$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem bGenSeries_eq (s₁ : ℕ) :
    bGenSeries s₁ =
      PowerSeries.C ((2 : ℚ) ^ ((s₁ : ℤ) - 1)) *
        (2 + PowerSeries.C (s₁ : ℚ) * PowerSeries.X) *
        Ring.inverse (1 - PowerSeries.X - PowerSeries.X ^ 2) :=
  (Ring.eq_mul_inverse_iff_mul_eq _ _ _ isUnit_one_sub_X_sub_X_sq).mpr (bGenSeries_mul_denom s₁)

/-- Formal ordinary generating series
$T(X) = \sum_{k=0}^{\infty} t(k + 1, s_1, s_2) X^k \in \mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def tGenSeries (s₁ s₂ : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ (tCount (k + 1) s₁ s₂ : ℚ)

/-- Explicit unfolding formula for `tGenSeries`. -/
theorem tGenSeries_def (s₁ s₂ : ℕ) :
    tGenSeries s₁ s₂ = PowerSeries.mk fun k ↦ (tCount (k + 1) s₁ s₂ : ℚ) := by rfl

/-- Coefficient $k$ of `tGenSeries s₁ s₂` equals $t(k + 1, s_1, s_2)$. -/
@[simp, grind =]
theorem coeff_tGenSeries (s₁ s₂ k : ℕ) :
    PowerSeries.coeff k (tGenSeries s₁ s₂) = (tCount (k + 1) s₁ s₂ : ℚ) := by
  exact PowerSeries.coeff_mk k _

/-- Constant coefficient of `tGenSeries s₁ s₂` equals $t(1, s_1, s_2)$. -/
@[simp, grind =]
theorem constantCoeff_tGenSeries (s₁ s₂ : ℕ) :
    PowerSeries.constantCoeff (tGenSeries s₁ s₂) = (tCount 1 s₁ s₂ : ℚ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_tGenSeries]

private theorem isUnit_one_sub_three_mul_X_add_X_sq :
    IsUnit (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℚ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp

private theorem tCount_one_rat_formula (s₁ s₂ : ℕ) :
    (tCount 1 s₁ s₂ : ℚ) =
      (2 : ℚ) ^ ((s₁ : ℤ) + s₂ - 2) * (4 + 2 * ((s₁ : ℚ) + s₂)) := by
  rw [tCount_rat le_rfl s₁ s₂, (by omega : 2 * ((1 : ℕ) : ℤ) - 3 = -1),
    (by omega : 2 * ((1 : ℕ) : ℤ) - 4 = -2), bSeq_neg_one_rat, bSeq_neg_two]
  push_cast
  have hpow : (2 : ℚ) ^ ((s₂ : ℤ) - 1) * (2 : ℚ) ^ ((s₁ : ℤ) - 1) =
      (2 : ℚ) ^ ((s₁ : ℤ) + s₂ - 2) := by rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  have hpow0 : (2 : ℚ) ^ s₁ = (2 : ℚ) ^ ((s₁ : ℤ) - 1) * 2 := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]; ring
  rw [hpow0]; linear_combination (4 + 2 * ((s₁ : ℚ) + s₂)) * hpow

private theorem tCount_two_sub_three_mul_one_rat_formula (s₁ s₂ : ℕ) :
    (tCount 2 s₁ s₂ : ℚ) - 3 * (tCount 1 s₁ s₂ : ℚ) =
      (2 : ℚ) ^ ((s₁ : ℤ) + s₂ - 2) * ((s₁ : ℚ) * s₂ - 2 * ((s₁ : ℚ) + s₂)) := by
  rw [tCount_one_rat_formula, tCount_rat (by omega) s₁ s₂,
    (by omega : 2 * ((2 : ℕ) : ℤ) - 3 = 1), (by omega : 2 * ((2 : ℕ) : ℤ) - 4 = 0)]
  have hb0 : (bSeq s₁ 0 : ℚ) = (2 : ℚ) ^ ((s₁ : ℤ) - 1) * ((s₁ : ℚ) + 4) := by
    have hq : (bSeq s₁ 0 : ℚ) = (bSeq s₁ (-1) : ℚ) + (bSeq s₁ (-2) : ℚ) := by
      exact_mod_cast (by simpa using bSeq_add_two s₁ (-2) : bSeq s₁ 0 = bSeq s₁ (-1) + bSeq s₁ (-2))
    rw [hq, bSeq_neg_one_rat, bSeq_neg_two]; push_cast
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]; ring
  have hb1 : (bSeq s₁ 1 : ℚ) = (2 : ℚ) ^ ((s₁ : ℤ) - 1) * (2 * (s₁ : ℚ) + 6) := by
    have hq : (bSeq s₁ 1 : ℚ) = (bSeq s₁ 0 : ℚ) + (bSeq s₁ (-1) : ℚ) := by
      exact_mod_cast (by simpa using bSeq_add_two s₁ (-1) : bSeq s₁ 1 = bSeq s₁ 0 + bSeq s₁ (-1))
    rw [hq, hb0, bSeq_neg_one_rat]; ring
  rw [hb1, hb0]
  have hpow : (2 : ℚ) ^ ((s₂ : ℤ) - 1) * (2 : ℚ) ^ ((s₁ : ℤ) - 1) =
      (2 : ℚ) ^ ((s₁ : ℤ) + s₂ - 2) := by rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  linear_combination (12 + 4 * (s₁ : ℚ) + 4 * (s₂ : ℚ) + (s₁ : ℚ) * s₂) * hpow

/-- Polynomial-cleared ordinary generating-function identity
$T(X)(1 - 3 X + X^2) = 2^{s_1 + s_2 - 2}(4 + 2(s_1 + s_2)(1 - X) + s_1 s_2 X)$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem tGenSeries_mul_denom (s₁ s₂ : ℕ) :
    tGenSeries s₁ s₂ * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) =
      PowerSeries.C ((2 : ℚ) ^ ((s₁ : ℤ) + s₂ - 2)) *
        (4 + 2 * PowerSeries.C ((s₁ : ℚ) + s₂) * (1 - PowerSeries.X) +
          PowerSeries.C ((s₁ : ℚ) * s₂) * PowerSeries.X) := by
  ext n
  have hmul :
      tGenSeries s₁ s₂ * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) =
        tGenSeries s₁ s₂ - (tGenSeries s₁ s₂ * PowerSeries.X) * 3 +
          tGenSeries s₁ s₂ * PowerSeries.X ^ 2 := by ring
  have hrhs_coeff :
      PowerSeries.coeff n
        (PowerSeries.C ((2 : ℚ) ^ ((s₁ : ℤ) + s₂ - 2)) *
          (4 + 2 * PowerSeries.C ((s₁ : ℚ) + s₂) * (1 - PowerSeries.X) +
            PowerSeries.C ((s₁ : ℚ) * s₂) * PowerSeries.X)) =
        (2 : ℚ) ^ ((s₁ : ℤ) + s₂ - 2) *
          (PowerSeries.coeff n (PowerSeries.C 4) +
            2 * (((s₁ : ℚ) + s₂) *
              (PowerSeries.coeff n (PowerSeries.C 1) - PowerSeries.coeff n PowerSeries.X)) +
            ((s₁ : ℚ) * s₂) * PowerSeries.coeff n PowerSeries.X) := by
    rw [PowerSeries.coeff_C_mul, ← map_ofNat PowerSeries.C 4, ← map_one PowerSeries.C,
      mul_assoc 2, map_add, map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_C_mul,
      map_sub, PowerSeries.coeff_C_mul]
  rw [hmul, map_add, map_sub, PowerSeries.coeff_mul_ofNat, hrhs_coeff]
  match n with
  | 0 =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_tGenSeries,
      PowerSeries.coeff_mul_X_pow', Nat.not_le_of_gt (by decide : 0 < 2), ite_false, add_zero,
      map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, zero_mul, sub_zero,
      mul_zero, mul_one]
    exact tCount_one_rat_formula s₁ s₂
  | 1 =>
    have hX2 : PowerSeries.coeff 1 (tGenSeries s₁ s₂ * PowerSeries.X ^ 2) = 0 := by
      rw [PowerSeries.coeff_mul_X_pow']; simp
    rw [PowerSeries.coeff_succ_mul_X, hX2, add_zero, coeff_tGenSeries, coeff_tGenSeries,
      PowerSeries.coeff_C_of_ne_zero one_ne_zero, PowerSeries.coeff_C_of_ne_zero one_ne_zero,
      PowerSeries.coeff_one_X, mul_comm _ 3, tCount_two_sub_three_mul_one_rat_formula s₁ s₂]
    ring
  | k + 2 =>
    have hXk2 : PowerSeries.coeff (k + 2) (PowerSeries.X : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_X, ite_eq_right_iff]; omega
    rw [PowerSeries.coeff_succ_mul_X (k + 1) (tGenSeries s₁ s₂),
      PowerSeries.coeff_mul_X_pow (tGenSeries s₁ s₂) 2 k, coeff_tGenSeries, coeff_tGenSeries,
      coeff_tGenSeries, PowerSeries.coeff_C_of_ne_zero (by omega),
      PowerSeries.coeff_C_of_ne_zero (by omega), hXk2]
    have hrec : (tCount (k + 3) s₁ s₂ : ℚ) =
        3 * (tCount (k + 2) s₁ s₂ : ℚ) - (tCount (k + 1) s₁ s₂ : ℚ) := by
      exact_mod_cast tCount_rec_int k s₁ s₂
    rw [hrec]; ring

/-- Rational closed form of the ordinary generating series of $t(p, s_1, s_2)$ in
$\mathbb{Q}\llbracket X \rrbracket$, with prefactor $2^{s_1 + s_2 - 2}$. -/
theorem tGenSeries_eq (s₁ s₂ : ℕ) :
    tGenSeries s₁ s₂ =
      PowerSeries.C ((2 : ℚ) ^ ((s₁ : ℤ) + s₂ - 2)) *
        (4 + 2 * PowerSeries.C ((s₁ : ℚ) + s₂) * (1 - PowerSeries.X) +
          PowerSeries.C ((s₁ : ℚ) * s₂) * PowerSeries.X) *
        Ring.inverse (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) :=
  (Ring.eq_mul_inverse_iff_mul_eq _ _ _ isUnit_one_sub_three_mul_X_add_X_sq).mpr
    (tGenSeries_mul_denom s₁ s₂)

/-- Symmetry of the ordinary generating series `tGenSeries` in $(s_1, s_2)$. -/
theorem tGenSeries_symm (s₁ s₂ : ℕ) : tGenSeries s₁ s₂ = tGenSeries s₂ s₁ := by
  rw [tGenSeries_eq s₁ s₂, tGenSeries_eq s₂ s₁,
    (by ring : (s₁ : ℤ) + s₂ - 2 = (s₂ : ℤ) + s₁ - 2), add_comm (s₁ : ℚ) s₂, mul_comm (s₁ : ℚ) s₂]

/-- Symmetry $t(p, s_1, s_2) = t(p, s_2, s_1)$ for all $p, s_1, s_2 \in \mathbb{N}$. -/
theorem tCount_symm (p s₁ s₂ : ℕ) : tCount p s₁ s₂ = tCount p s₂ s₁ := by
  rcases p with _ | k
  · rw [tCount_def, tCount_def]; congr 1
    apply Int.cast_injective (α := ℚ)
    obtain ⟨u, hu⟩ := two_dvd_tCount_num 0 s₁ s₂
    obtain ⟨v, hv⟩ := two_dvd_tCount_num 0 s₂ s₁
    rw [hu, hv, Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
    have hm3 : ∀ s : ℕ, (bSeq s (-3) : ℚ) = (2 : ℚ) ^ ((s : ℤ) - 1) * (s : ℚ) := fun s ↦ by
      have hq : (bSeq s (-1) : ℚ) = (bSeq s (-2) : ℚ) + (bSeq s (-3) : ℚ) := by
        exact_mod_cast
          (by simpa using bSeq_add_two s (-3) : bSeq s (-1) = bSeq s (-2) + bSeq s (-3))
      rw [(by linarith : (bSeq s (-3) : ℚ) = (bSeq s (-1) : ℚ) - (bSeq s (-2) : ℚ)),
        bSeq_neg_one_rat, bSeq_neg_two]
      push_cast; rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]; ring
    have hm4 : ∀ s : ℕ, (bSeq s (-4) : ℚ) = (2 : ℚ) ^ ((s : ℤ) - 1) * (2 - (s : ℚ)) := fun s ↦ by
      have hq : (bSeq s (-2) : ℚ) = (bSeq s (-3) : ℚ) + (bSeq s (-4) : ℚ) := by
        exact_mod_cast
          (by simpa using bSeq_add_two s (-4) : bSeq s (-2) = bSeq s (-3) + bSeq s (-4))
      rw [(by linarith : (bSeq s (-4) : ℚ) = (bSeq s (-2) : ℚ) - (bSeq s (-3) : ℚ)),
        hm3 s, bSeq_neg_two]
      push_cast; rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]; ring
    have hside : ∀ a b : ℕ, (2 : ℚ) ^ b * (2 * (bSeq a (-3) : ℚ) + (b : ℚ) * (bSeq a (-4) : ℚ)) =
        (2 : ℚ) ^ ((a : ℤ) + b - 1) * (2 * (a : ℚ) + 2 * b - (a : ℚ) * b) := fun a b ↦ by
      rw [hm3 a, hm4 a]
      have hp : (2 : ℚ) ^ b * (2 : ℚ) ^ ((a : ℤ) - 1) = (2 : ℚ) ^ ((a : ℤ) + b - 1) := by
        rw [← zpow_natCast (2 : ℚ) b, ← zpow_add₀ (by norm_num)]; congr 1; ring
      linear_combination (2 * (a : ℚ) + 2 * (b : ℚ) - (a : ℚ) * b) * hp
    have hu' : 2 * (u : ℚ) = (2 : ℚ) ^ ((s₁ : ℤ) + s₂ - 1) *
        (2 * (s₁ : ℚ) + 2 * s₂ - (s₁ : ℚ) * s₂) := by
      rw [← hside s₁ s₂]; simpa using congrArg (fun z : ℤ ↦ (z : ℚ)) hu.symm
    have hv' : 2 * (v : ℚ) = (2 : ℚ) ^ ((s₁ : ℤ) + s₂ - 1) *
        (2 * (s₁ : ℚ) + 2 * s₂ - (s₁ : ℚ) * s₂) := by
      have hs := hside s₂ s₁
      rw [(by ring : (s₂ : ℤ) + s₁ - 1 = (s₁ : ℤ) + s₂ - 1),
        (by ring : 2 * (s₂ : ℚ) + 2 * s₁ - (s₂ : ℚ) * s₁ =
          2 * (s₁ : ℚ) + 2 * s₂ - (s₁ : ℚ) * s₂)] at hs
      rw [← hs]; simpa using congrArg (fun z : ℤ ↦ (z : ℚ)) hv.symm
    linarith
  · have hcoeff := congrArg (PowerSeries.coeff k) (tGenSeries_symm s₁ s₂)
    simp only [coeff_tGenSeries] at hcoeff
    exact_mod_cast hcoeff

/-- Symmetry $a(p, s_1, s_2) = a(p, s_2, s_1)$ for all $p, s_1, s_2 \in \mathbb{N}$. -/
theorem aParam_symm (p s₁ s₂ : ℕ) : aParam p s₁ s₂ = aParam p s₂ s₁ := by
  rw [aParam_def, aParam_def, tCount_symm p s₁ s₂, add_comm s₁ s₂]

/-! ### Analytic real power-series convergence on $|x| < (3 - \sqrt{5}) / 2$ -/

/-- Strict positivity $1 - 3 x + x^2 > 0$ inside the open disk $|x| < (3 - \sqrt{5}) / 2$. -/
theorem one_sub_three_mul_add_sq_pos {x : ℝ} (hx : |x| < (3 - Real.sqrt 5) / 2) :
    0 < 1 - 3 * x + x ^ 2 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hfact : 1 - 3 * x + x ^ 2 =
      ((3 - Real.sqrt 5) / 2 - x) * ((3 + Real.sqrt 5) / 2 - x) := by linear_combination hsq / 4
  have hx_lt : x < (3 - Real.sqrt 5) / 2 := (abs_lt.mp hx).2
  rw [hfact]; exact mul_pos (sub_pos.mpr hx_lt) (by linarith)

/-- Non-vanishing $1 - 3 x + x^2 \ne 0$ for $|x| < (3 - \sqrt{5}) / 2$. -/
theorem one_sub_three_mul_add_sq_ne_zero {x : ℝ} (hx : |x| < (3 - Real.sqrt 5) / 2) :
    1 - 3 * x + x ^ 2 ≠ 0 :=
  ne_of_gt (one_sub_three_mul_add_sq_pos hx)

private theorem bSeq_le_golden_pow (s₁ m : ℕ) :
    (bSeq s₁ ((m : ℤ) - 2) : ℝ) ≤
      ((bSeq s₁ (-2) : ℝ) + (bSeq s₁ (-1) : ℝ)) * ((1 + Real.sqrt 5) / 2) ^ m := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let B : ℝ := (bSeq s₁ (-2) : ℝ) + (bSeq s₁ (-1) : ℝ)
  change (bSeq s₁ ((m : ℤ) - 2) : ℝ) ≤ B * φ ^ m
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hφ_ge_one : 1 ≤ φ := by
    change 1 ≤ (1 + Real.sqrt 5) / 2
    have hgt1 : 1 < Real.sqrt 5 := by nlinarith
    linarith
  have hφ_sq : φ ^ 2 = φ + 1 := by
    change ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1
    linear_combination hsq / 4
  have hb0_pos : 0 < (bSeq s₁ (-2) : ℝ) := by
    exact_mod_cast bSeq_pos s₁ (by omega : -2 ≤ (-2 : ℤ))
  have hb1_pos : 0 < (bSeq s₁ (-1) : ℝ) := by
    exact_mod_cast bSeq_pos s₁ (by omega : -2 ≤ (-1 : ℤ))
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp only [CharP.cast_eq_zero, zero_sub, pow_zero, mul_one, B]; linarith
    | 1 =>
      rw [(by omega : ((1 : ℕ) : ℤ) - 2 = -1), pow_one]
      have hle : B * 1 ≤ B * φ := mul_le_mul_of_nonneg_left hφ_ge_one (by linarith)
      linarith
    | k + 2 =>
      have hrec : (bSeq s₁ (((k + 2 : ℕ) : ℤ) - 2) : ℝ) =
          (bSeq s₁ (((k + 1 : ℕ) : ℤ) - 2) : ℝ) + (bSeq s₁ ((k : ℤ) - 2) : ℝ) := by
        have h := bSeq_add_two s₁ ((k : ℤ) - 2)
        rw [(by push_cast; ring : (k : ℤ) - 2 + 2 = ((k + 2 : ℕ) : ℤ) - 2),
          (by push_cast; ring : (k : ℤ) - 2 + 1 = ((k + 1 : ℕ) : ℤ) - 2)] at h
        exact_mod_cast h
      calc
        (bSeq s₁ (((k + 2 : ℕ) : ℤ) - 2) : ℝ)
          ≤ B * φ ^ (k + 1) + B * φ ^ k :=
            hrec ▸ add_le_add (ih (k + 1) (by omega)) (ih k (by omega))
        _ = B * φ ^ k * (φ + 1) := by ring
        _ = B * φ ^ (k + 2) := by rw [← hφ_sq]; ring

/-- Summability of the power series $\sum_{n=0}^{\infty} t(n + 1, s_1, s_2) x^n$ on the open disk
$|x| < (3 - \sqrt{5}) / 2$. -/
theorem summable_tCount_pow (s₁ s₂ : ℕ) {x : ℝ} (hx : |x| < (3 - Real.sqrt 5) / 2) :
    Summable (fun n : ℕ ↦ (tCount (n + 1) s₁ s₂ : ℝ) * x ^ n) := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let r₂ : ℝ := (3 + Real.sqrt 5) / 2
  let B : ℝ := (bSeq s₁ (-2) : ℝ) + (bSeq s₁ (-1) : ℝ)
  let C : ℝ := (2 : ℝ) ^ s₂ * (2 * B * φ + (s₂ : ℝ) * B)
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hr₂_pos : 0 < r₂ := by change 0 < (3 + Real.sqrt 5) / 2; linarith
  have hφ_sq : φ ^ 2 = r₂ := by
    change ((1 + Real.sqrt 5) / 2) ^ 2 = (3 + Real.sqrt 5) / 2; linear_combination hsq / 4
  have hprod : ((3 - Real.sqrt 5) / 2) * r₂ = 1 := by
    change ((3 - Real.sqrt 5) / 2) * ((3 + Real.sqrt 5) / 2) = 1; linear_combination -hsq / 4
  have hratio_lt_one : r₂ * |x| < 1 := by
    have hmul : |x| * r₂ < ((3 - Real.sqrt 5) / 2) * r₂ := mul_lt_mul_of_pos_right hx hr₂_pos
    linarith
  have hgeom : Summable (fun n : ℕ ↦ C * (r₂ * |x|) ^ n) :=
    (summable_geometric_of_lt_one (mul_nonneg hr₂_pos.le (abs_nonneg x)) hratio_lt_one).mul_left C
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (tCount (n + 1) s₁ s₂))]
  have ht_le : (tCount (n + 1) s₁ s₂ : ℝ) ≤ C * r₂ ^ n := by
    have ht_int := tCount_int_eq_div (by omega : 1 ≤ n + 1) s₁ s₂
    have h2 : 2 * (tCount (n + 1) s₁ s₂ : ℤ) ≤
        (2 : ℤ) ^ s₂ *
          (2 * bSeq s₁ (2 * ((n + 1 : ℕ) : ℤ) - 3) +
            (s₂ : ℤ) * bSeq s₁ (2 * ((n + 1 : ℕ) : ℤ) - 4)) := by rw [ht_int]; omega
    have h2r : 2 * (tCount (n + 1) s₁ s₂ : ℝ) ≤
        (2 : ℝ) ^ s₂ *
          (2 * (bSeq s₁ (2 * ((n + 1 : ℕ) : ℤ) - 3) : ℝ) +
            (s₂ : ℝ) * (bSeq s₁ (2 * ((n + 1 : ℕ) : ℤ) - 4) : ℝ)) := by exact_mod_cast h2
    have hnn : 0 ≤ (tCount (n + 1) s₁ s₂ : ℝ) := Nat.cast_nonneg _
    have ht_real : (tCount (n + 1) s₁ s₂ : ℝ) ≤
        (2 : ℝ) ^ s₂ *
          (2 * (bSeq s₁ (2 * ((n + 1 : ℕ) : ℤ) - 3) : ℝ) +
            (s₂ : ℝ) * (bSeq s₁ (2 * ((n + 1 : ℕ) : ℤ) - 4) : ℝ)) := by linarith
    have hb_odd : (bSeq s₁ (2 * ((n + 1 : ℕ) : ℤ) - 3) : ℝ) ≤ B * φ * r₂ ^ n := by
      rw [(by push_cast; ring : 2 * ((n + 1 : ℕ) : ℤ) - 3 = ((2 * n + 1 : ℕ) : ℤ) - 2)]
      refine (bSeq_le_golden_pow s₁ (2 * n + 1)).trans_eq ?_
      rw [pow_succ, pow_mul, hφ_sq]; ring
    have hb_even : (bSeq s₁ (2 * ((n + 1 : ℕ) : ℤ) - 4) : ℝ) ≤ B * r₂ ^ n := by
      rw [(by push_cast; ring : 2 * ((n + 1 : ℕ) : ℤ) - 4 = ((2 * n : ℕ) : ℤ) - 2)]
      refine (bSeq_le_golden_pow s₁ (2 * n)).trans_eq ?_
      rw [pow_mul, hφ_sq]
    have hcomb :
        2 * (bSeq s₁ (2 * ((n + 1 : ℕ) : ℤ) - 3) : ℝ) +
            (s₂ : ℝ) * (bSeq s₁ (2 * ((n + 1 : ℕ) : ℤ) - 4) : ℝ) ≤
          (2 * B * φ + (s₂ : ℝ) * B) * r₂ ^ n := by
      have hs₂_nn : (0 : ℝ) ≤ s₂ := Nat.cast_nonneg s₂
      nlinarith
    exact (ht_real.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right ht_le (pow_nonneg (abs_nonneg x) n)).trans_eq
    (by rw [mul_pow, mul_assoc])

private theorem hasSum_of_three_sub_rec {c : ℕ → ℝ} {x : ℝ}
    (hrec : ∀ n, c (n + 2) = 3 * c (n + 1) - c n)
    (hsum : Summable (fun n ↦ c n * x ^ n))
    (hdenom : 1 - 3 * x + x ^ 2 ≠ 0) :
    HasSum (fun n ↦ c n * x ^ n) ((c 0 + (c 1 - 3 * c 0) * x) / (1 - 3 * x + x ^ 2)) := by
  obtain ⟨S, h0⟩ := hsum
  have h1 : HasSum (fun n ↦ c (n + 1) * x ^ (n + 1)) (S - c 0 * x ^ 0) := by
    simpa only [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr h0
  have h2 : HasSum (fun n ↦ c (n + 2) * x ^ (n + 2)) (S - (c 0 * x ^ 0 + c 1 * x ^ 1)) := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using
      (hasSum_nat_add_iff' 2).mpr h0
  have hcomb :
      HasSum
        (fun n ↦ c (n + 2) * x ^ (n + 2) - 3 * x * (c (n + 1) * x ^ (n + 1)) +
          x ^ 2 * (c n * x ^ n))
        ((S - (c 0 * x ^ 0 + c 1 * x ^ 1)) - 3 * x * (S - c 0 * x ^ 0) + x ^ 2 * S) :=
    (h2.sub (h1.mul_left (3 * x))).add (h0.mul_left (x ^ 2))
  have hzero_fun :
      (fun n ↦ c (n + 2) * x ^ (n + 2) - 3 * x * (c (n + 1) * x ^ (n + 1)) +
        x ^ 2 * (c n * x ^ n)) = fun _ ↦ (0 : ℝ) := by ext n; rw [hrec n]; ring
  rw [hzero_fun] at hcomb
  have hlin : (S - (c 0 * x ^ 0 + c 1 * x ^ 1)) - 3 * x * (S - c 0 * x ^ 0) + x ^ 2 * S = 0 :=
    hcomb.unique hasSum_zero
  have hS_eq : S = (c 0 + (c 1 - 3 * c 0) * x) / (1 - 3 * x + x ^ 2) := by
    rw [eq_div_iff hdenom]; linear_combination hlin
  rwa [← hS_eq]

/-- Analytic power-series evaluation: for $1 \le s_1$, $1 \le s_2$, and
$|x| < (3 - \sqrt{5}) / 2$, the series $\sum_{n=0}^{\infty} t(n + 1, s_1, s_2) x^n$ converges to
$2^{s_1 + s_2 - 2} \frac{4 + 2(s_1 + s_2)(1 - x) + s_1 s_2 x}{1 - 3 x + x^2}$. -/
theorem hasSum_tCount_pow {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) {x : ℝ}
    (hx : |x| < (3 - Real.sqrt 5) / 2) :
    HasSum (fun n : ℕ ↦ (tCount (n + 1) s₁ s₂ : ℝ) * x ^ n)
      ((2 : ℝ) ^ (s₁ + s₂ - 2) *
        (4 + 2 * ((s₁ : ℝ) + s₂) * (1 - x) + (s₁ : ℝ) * s₂ * x) /
        (1 - 3 * x + x ^ 2)) := by
  have hrec : ∀ n : ℕ,
      (tCount (n + 3) s₁ s₂ : ℝ) =
        3 * (tCount (n + 2) s₁ s₂ : ℝ) - (tCount (n + 1) s₁ s₂ : ℝ) := fun n ↦ by
    simpa using congrArg (Int.cast : ℤ → ℝ) (tCount_rec_int n s₁ s₂)
  have hbase :=
    hasSum_of_three_sub_rec (c := fun n ↦ (tCount (n + 1) s₁ s₂ : ℝ))
      hrec (summable_tCount_pow s₁ s₂ hx) (one_sub_three_mul_add_sq_ne_zero hx)
  have hc0 : (tCount 1 s₁ s₂ : ℝ) = (2 : ℝ) ^ (s₁ + s₂ - 2) * (4 + 2 * ((s₁ : ℝ) + s₂)) := by
    have hq := tCount_one_rat_formula s₁ s₂
    rw [← (by omega : ((s₁ + s₂ - 2 : ℕ) : ℤ) = (s₁ : ℤ) + s₂ - 2), zpow_natCast] at hq
    simpa using congrArg (Rat.cast : ℚ → ℝ) hq
  have hc1 : (tCount 2 s₁ s₂ : ℝ) - 3 * (tCount 1 s₁ s₂ : ℝ) =
      (2 : ℝ) ^ (s₁ + s₂ - 2) * ((s₁ : ℝ) * s₂ - 2 * ((s₁ : ℝ) + s₂)) := by
    have hq := tCount_two_sub_three_mul_one_rat_formula s₁ s₂
    rw [← (by omega : ((s₁ + s₂ - 2 : ℕ) : ℤ) = (s₁ : ℤ) + s₂ - 2), zpow_natCast] at hq
    simpa using congrArg (Rat.cast : ℚ → ℝ) hq
  have hval :
      ((tCount (0 + 1) s₁ s₂ : ℝ) +
          ((tCount (1 + 1) s₁ s₂ : ℝ) - 3 * (tCount (0 + 1) s₁ s₂ : ℝ)) * x) /
        (1 - 3 * x + x ^ 2) =
      (2 : ℝ) ^ (s₁ + s₂ - 2) *
        (4 + 2 * ((s₁ : ℝ) + s₂) * (1 - x) + (s₁ : ℝ) * s₂ * x) /
        (1 - 3 * x + x ^ 2) := by
    change ((tCount 1 s₁ s₂ : ℝ) + ((tCount 2 s₁ s₂ : ℝ) - 3 * (tCount 1 s₁ s₂ : ℝ)) * x) /
        (1 - 3 * x + x ^ 2) =
      (2 : ℝ) ^ (s₁ + s₂ - 2) *
        (4 + 2 * ((s₁ : ℝ) + s₂) * (1 - x) + (s₁ : ℝ) * s₂ * x) /
        (1 - 3 * x + x ^ 2)
    rw [hc1, hc0]; ring
  rwa [hval] at hbase

/-- Closed-form `tsum` identity for $\sum_{n=0}^{\infty} t(n + 1, s_1, s_2) x^n$ when $1 \le s_1$,
$1 \le s_2$, and $|x| < (3 - \sqrt{5}) / 2$. -/
theorem tsum_tCount_pow {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) {x : ℝ}
    (hx : |x| < (3 - Real.sqrt 5) / 2) :
    (∑' n : ℕ, (tCount (n + 1) s₁ s₂ : ℝ) * x ^ n) =
      (2 : ℝ) ^ (s₁ + s₂ - 2) *
        (4 + 2 * ((s₁ : ℝ) + s₂) * (1 - x) + (s₁ : ℝ) * s₂ * x) /
        (1 - 3 * x + x ^ 2) :=
  (hasSum_tCount_pow hs₁ hs₂ hx).tsum_eq

/-! ### Counterexamples to the $2^{s_1 + s_2 - 1}$ generating-function prefactor -/

/-- For every $1 \le s_1$ and $1 \le s_2$, the formal generating series `tGenSeries s₁ s₂` differs
from the rational expression written with prefactor $2^{s_1 + s_2 - 1}$. -/
theorem tGenSeries_ne_stated_prefactor {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    tGenSeries s₁ s₂ ≠
      PowerSeries.C ((2 : ℚ) ^ (s₁ + s₂ - 1)) *
        (4 + 2 * PowerSeries.C ((s₁ : ℚ) + s₂) * (1 - PowerSeries.X) +
          PowerSeries.C ((s₁ : ℚ) * s₂) * PowerSeries.X) *
        Ring.inverse (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) := by
  intro h
  have hmul := (Ring.eq_mul_inverse_iff_mul_eq _ _ _ isUnit_one_sub_three_mul_X_add_X_sq).mp h
  rw [tGenSeries_mul_denom s₁ s₂] at hmul
  have hc := congrArg PowerSeries.constantCoeff hmul
  simp only [map_mul, map_add, map_sub, map_one, map_ofNat, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, mul_zero, add_zero, sub_zero, mul_one] at hc
  rw [← (by omega : ((s₁ + s₂ - 2 : ℕ) : ℤ) = (s₁ : ℤ) + s₂ - 2), zpow_natCast,
    (by omega : s₁ + s₂ - 1 = (s₁ + s₂ - 2) + 1), pow_succ] at hc
  have hpos1 : (0 : ℚ) < (2 : ℚ) ^ (s₁ + s₂ - 2) := by positivity
  have hpos2 : (0 : ℚ) < 4 + 2 * ((s₁ : ℚ) + s₂) := by positivity
  nlinarith

/-- Concrete counterexample at $s_1 = 1$, $s_2 = 1$ in $\mathbb{Q}\llbracket X \rrbracket$:
`tGenSeries 1 1` has constant coefficient $8$, whereas the $2^{1 + 1 - 1}$ prefactor gives $16$. -/
theorem tGenSeries_ne_stated_prefactor_one_one :
    tGenSeries 1 1 ≠
      PowerSeries.C ((2 : ℚ) ^ (1 + 1 - 1)) *
        (4 + 2 * PowerSeries.C ((1 : ℚ) + 1) * (1 - PowerSeries.X) +
          PowerSeries.C ((1 : ℚ) * 1) * PowerSeries.X) *
        Ring.inverse (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) :=
  tGenSeries_ne_stated_prefactor le_rfl le_rfl

/-- Concrete analytic counterexample at $s_1 = 1$, $s_2 = 1$, and $x = 1 / 4$: the point $x = 1 / 4$
lies strictly inside the disk $|x| < (3 - \sqrt{5}) / 2$, the real power series is summable with
exact sum $116 / 5$, and this differs from the value $232 / 5$ produced by the $2^{1 + 1 - 1}$
prefactor. -/
theorem tsum_tCount_pow_ne_stated_prefactor_one_one_quarter :
    |(1 / 4 : ℝ)| < (3 - Real.sqrt 5) / 2 ∧
      Summable (fun n : ℕ ↦ (tCount (n + 1) 1 1 : ℝ) * (1 / 4 : ℝ) ^ n) ∧
      (∑' n : ℕ, (tCount (n + 1) 1 1 : ℝ) * (1 / 4 : ℝ) ^ n) = 116 / 5 ∧
      (∑' n : ℕ, (tCount (n + 1) 1 1 : ℝ) * (1 / 4 : ℝ) ^ n) ≠
        (2 : ℝ) ^ (1 + 1 - 1) *
          (4 + 2 * ((1 : ℝ) + 1) * (1 - (1 / 4 : ℝ)) + (1 : ℝ) * 1 * (1 / 4 : ℝ)) /
          (1 - 3 * (1 / 4 : ℝ) + (1 / 4 : ℝ) ^ 2) := by
  have hx : |(1 / 4 : ℝ)| < (3 - Real.sqrt 5) / 2 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    have hlt : Real.sqrt 5 < 5 / 2 := by nlinarith
    linarith
  have hval : (∑' n : ℕ, (tCount (n + 1) 1 1 : ℝ) * (1 / 4 : ℝ) ^ n) = 116 / 5 := by
    rw [tsum_tCount_pow le_rfl le_rfl hx]; norm_num
  refine ⟨hx, summable_tCount_pow 1 1 hx, hval, ?_⟩
  rw [hval]; norm_num

end Papers.arxiv_2602_18621
