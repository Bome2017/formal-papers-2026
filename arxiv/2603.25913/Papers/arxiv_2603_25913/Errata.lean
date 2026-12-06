module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Na Chen, Wenchang Chu, "Summation
   Formulae for Binomial Moments", arXiv:2603.25913v1, https://arxiv.org/abs/2603.25913v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2603_25913.ConnectionCoeff
public import Papers.arxiv_2603_25913.PositiveOrdinary
public import Papers.arxiv_2603_25913.AlternatingOrdinary
public import Papers.arxiv_2603_25913.AlternatingHalfInt

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statement Discrepancies and Counterexamples (`arXiv:2603.25913v1`)

This module collects compiling counterexamples on canonical integer and rational objects
witnessing the statement discrepancies and boundary conditions identified in Marta Na Chen and
Wenchang Chu, *Summation Formulae for Binomial Moments* (`arXiv:2603.25913v1`), together with the
repaired identities for intermediate derivation steps.

All results are proved under standard Lean axioms. Note that the Section 4 counterexamples
`lambdaSum_zero_left_ne_zero`, `C_two_mul_counterexample_m_zero`, and
`C_one_add_two_mul_counterexample_sigma_nat` reside in
`Papers.arxiv_2603_25913.AlternatingHalfInt`.

## Main declarations

* `Papers.arxiv_2603_25913.descPochhammer_zero_convention_counterexample`: shows that setting
  $\langle x \rangle_0 = 0$ contradicts the $m = 0$ case of the connection relation.
* `Papers.arxiv_2603_25913.A_zero_mid_expr_eq`,
  `Papers.arxiv_2603_25913.A_zero_mid_expr_ne`,
  `Papers.arxiv_2603_25913.A_zero_mid_expr_repaired`: exact evaluation and parenthesization
  repair of the warm-up expression for $A_0(n)$.
* `Papers.arxiv_2603_25913.A_two_mul_counterexample_m_zero`: witnesses that the even-moment
  formula for $A_{2m}(n)$ fails at $m = 0$ for every $n \in \mathbb{N}$.
* `Papers.arxiv_2603_25913.B_zero_counterexample_n_zero`: witnesses $B_0(0) = 0 \ne \tfrac{1}{2}$.
* `Papers.arxiv_2603_25913.B_one_choose_counterexample_n_zero`: witnesses that the truncated
  natural-number expression $\binom{2 \cdot 0 - 2}{0 - 1} = 1 \ne 0 = B_1(0)$.
* `Papers.arxiv_2603_25913.B_one_step_plus_counterexample`: witnesses that the printed plus sign
  in the intermediate $B_1(n)$ reduction evaluates to $12 \ne 6 = B_1(3)$ at $n = 3$.
* `Papers.arxiv_2603_25913.B_two_mul_counterexample_m_zero`,
  `Papers.arxiv_2603_25913.B_two_mul_cor_counterexample_m_zero`: witness that the even-moment
  formula and vanishing corollary for $B_{2m}(n)$ fail at $m = 0$.
* `Papers.arxiv_2603_25913.C_one_counterexample_n_one`: witnesses that $C_1(1) = 1$ disagrees
  with the zero-denominator right-hand side at $n = 1$.
* `Papers.arxiv_2603_25913.C_two_recurrence_counterexample`,
  `Papers.arxiv_2603_25913.C_two_expanded_counterexample`,
  `Papers.arxiv_2603_25913.C_two_recurrence_repaired`: witness the omitted $k = n$ boundary term
  and sign mismatch in the intermediate reduction of $C_2(n)$ and prove the repaired recurrence.
* `Papers.arxiv_2603_25913.C_two_mul_alt_counterexample_m_zero`: witnesses that the second form
  of the even-moment formula for $C_{2m}(n)$ also fails at $m = 0, n = 1$.

## Source correspondence

* Section 1 (`Binomial_2n,n-k_=TG.tex`, line 494): `descPochhammer_zero_convention_counterexample`.
* Section 2 (`Binomial_2n,n-k_=TG.tex`, line 536): `A_zero_mid_expr_eq`, `A_zero_mid_expr_ne`,
  `A_zero_mid_expr_repaired`.
* Section 2.1, Theorem 2 (`Binomial_2n,n-k_=TG.tex`, lines 567, 574–575):
  `A_two_mul_counterexample_m_zero`.
* Section 3 (`Binomial_2n,n-k_=TG.tex`, lines 640, 644, 646): `B_zero_counterexample_n_zero`,
  `B_one_choose_counterexample_n_zero`, `B_one_step_plus_counterexample`.
* Section 3.1, Theorem 6 (`Binomial_2n,n-k_=TG.tex`, lines 656, 666–669) and Corollary 7
  (`Binomial_2n,n-k_=TG.tex`, lines 673–675): `B_two_mul_counterexample_m_zero`,
  `B_two_mul_cor_counterexample_m_zero`.
* Section 4 (`Binomial_2n,n-k_=TG.tex`, lines 745, 749–753): `C_one_counterexample_n_one`,
  `C_two_recurrence_counterexample`, `C_two_expanded_counterexample`, `C_two_recurrence_repaired`.
* Section 4.1, Theorem 10 (`Binomial_2n,n-k_=TG.tex`, lines 825–826):
  `C_two_mul_alt_counterexample_m_zero`.
-/

public section

namespace Papers.arxiv_2603_25913

noncomputable section

open Finset Polynomial

/-! ### Section 1: Empty falling-factorial convention -/

/-- Replacing the empty falling factorial $\langle \cdot \rangle_0$ by $0$ instead of $1$ makes the
$m = 0$, $x = 1$ instance of the connection identity fail for every $y \in \mathbb{Q}$. -/
theorem descPochhammer_zero_convention_counterexample (y : ℚ) :
    (1 : ℚ) ^ (2 * 0) ≠ (-1 : ℚ) ^ 0 * 0 * 0 * sigma 0 0 y := by
  simp

/-! ### Section 2: `A_0(n)` parenthesization and `A_{2m}(n)` at `m = 0` -/

private theorem sum_Icc_neg_choose_eq_two_pow (n : ℕ) :
    (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ((2 * n).choose (n - k).toNat : ℚ)) =
      (2 : ℚ) ^ (2 * n) := by
  have hbij :
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ((2 * n).choose (n - k).toNat : ℚ) =
        ∑ j ∈ Finset.range (2 * n + 1), ((2 * n).choose j : ℚ) := by
    refine Finset.sum_bij (fun k _ => (n - k).toNat) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨(n : ℤ) - (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  rw [hbij]
  exact_mod_cast Nat.sum_range_choose (2 * n)

/-- Exact evaluation of the unparenthesized middle expression for $A_0(n)$, which equals
$A_0(n) - \tfrac{1}{2}\binom{2n}{n}$ rather than $A_0(n)$. -/
theorem A_zero_mid_expr_eq (n : ℕ) :
    (1 / 2 : ℚ) * (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ((2 * n).choose (n - k).toNat : ℚ)) -
        ((2 * n).choose n : ℚ) =
      (A 0 n : ℚ) - ((2 * n).choose n : ℚ) / 2 := by
  rw [sum_Icc_neg_choose_eq_two_pow]
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_A_zero_add_choose n)
  push_cast at h
  linarith

/-- For every $n \in \mathbb{N}$, the unparenthesized middle expression for $A_0(n)$ differs from
$A_0(n)$ (for example, at $n = 1$ it gives $0$ whereas $A_0(1) = 1$). -/
theorem A_zero_mid_expr_ne (n : ℕ) :
    (1 / 2 : ℚ) * (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ((2 * n).choose (n - k).toNat : ℚ)) -
        ((2 * n).choose n : ℚ) ≠
      (A 0 n : ℚ) := by
  rw [A_zero_mid_expr_eq]
  have hpos : (0 : ℚ) < ((2 * n).choose n : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n)
  linarith

/-- Repaired middle expression for $A_0(n)$ with the factor $\tfrac{1}{2}$ applied to the entire
difference. -/
theorem A_zero_mid_expr_repaired (n : ℕ) :
    (1 / 2 : ℚ) * ((∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ((2 * n).choose (n - k).toNat : ℚ)) -
        ((2 * n).choose n : ℚ)) =
      (A 0 n : ℚ) := by
  rw [sum_Icc_neg_choose_eq_two_pow]
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_A_zero_add_choose n)
  push_cast at h
  linarith

/-- Counterexample for every $n \in \mathbb{N}$ showing that the general $A_{2m}(n)$ formula fails
at $m = 0$ (for example, at $n = 1$, $A_0(1) = 1$ whereas the formula evaluates to $2$). -/
theorem A_two_mul_counterexample_m_zero (n : ℕ) :
    (A (2 * 0) n : ℚ) ≠
      ∑ ℓ ∈ Finset.range (0 + 1),
        (-1 : ℚ) ^ ℓ * (2 : ℚ) ^ (2 * (n : ℤ) - 2 * (ℓ : ℤ) - 1) *
          (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) * sigma 0 ℓ (n : ℚ) := by
  simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
    Nat.cast_zero, sub_zero, descPochhammer_zero, eval_one, mul_one, sigma_zero_right]
  rw [A_zero_eq]
  have hpos : (0 : ℚ) < ((2 * n).choose n : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n)
  linarith

/-! ### Section 3: `B_0(0)`, intermediate `B_1(n)` sign, and `B_{2m}(n)` at `m = 0` -/

/-- Counterexample at $n = 0$ showing that $B_0(n) = \tfrac{1}{2}\binom{2n}{n}$ requires
$0 < n$. -/
theorem B_zero_counterexample_n_zero :
    (B 0 0 : ℚ) ≠ ((2 * 0).choose 0 : ℚ) / 2 := by
  simp

/-- Counterexample at $n = 0$ showing why `B_one_eq_choose` requires $0 < n$ under truncated
natural-number subtraction: $(2 \cdot 0 - 2)$ and $(0 - 1)$ truncate to $0$, giving
$\binom{0}{0} = 1 \ne 0 = B_1(0)$. -/
theorem B_one_choose_counterexample_n_zero :
    B 1 0 ≠ ((2 * 0 - 2).choose (0 - 1) : ℤ) := by
  simp

/-- Counterexample at $n = 3$ showing that the intermediate expression for $B_1(n)$ with a plus
sign before $\binom{2n - 2}{n - k - 2}$ evaluates to $12 \ne 6 = B_1(3)$. -/
theorem B_one_step_plus_counterexample :
    (B 1 3 : ℤ) ≠
      3 * ∑ k ∈ Finset.Icc 1 3, (-1 : ℤ) ^ (k - 1) *
        (((2 * 3 - 2).choose (3 - k) : ℤ) +
          (if k + 2 ≤ 3 then ((2 * 3 - 2).choose (3 - (k + 2)) : ℤ) else 0)) := by
  rw [B_def]
  decide

/-- Counterexample for every $n \in \mathbb{N}$ showing that the even-moment formula for
$B_{2m}(n)$ fails at $m = 0$ (at $n = 0$ the right-hand side is $-1/2 \ne 0$; for $n \ge 1$ the
right-hand side vanishes whereas $B_0(n) = \tfrac{1}{2}\binom{2n}{n} > 0$). -/
theorem B_two_mul_counterexample_m_zero (n : ℕ) :
    (B (2 * 0) n : ℚ) ≠
      (-1 : ℚ) ^ ((n : ℤ) - 1) / 2 *
        ∑ ℓ ∈ Finset.range (0 + 1),
          (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
            (if ℓ ≤ 2 * n then (ℓ.choose (2 * n - ℓ) : ℚ) else 0) * sigma 0 ℓ (n : ℚ) := by
  simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, descPochhammer_zero,
    eval_one, one_mul, Nat.zero_le, ite_true, Nat.sub_zero, sigma_zero_right, pow_zero, mul_one]
  cases n with
  | zero =>
    simp
    norm_num
  | succ m =>
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < 2 * (m + 1)), Nat.cast_zero, mul_zero,
      B_zero_eq (Nat.succ_pos m)]
    have hpos : (0 : ℚ) < ((2 * (m + 1)).choose (m + 1) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : m + 1 ≤ 2 * (m + 1))
    linarith

/-- Counterexample for every $n > 0$ showing that the vanishing corollary $B_{2m}(n) = 0$ for
$n > m$ fails at $m = 0$. -/
theorem B_two_mul_cor_counterexample_m_zero {n : ℕ} (hn : 0 < n) :
    B (2 * 0) n ≠ 0 := by
  rw [mul_zero]
  intro h0
  have h := two_mul_B_zero hn
  rw [h0, mul_zero] at h
  have hpos : (0 : ℤ) < ((2 * n).choose n : ℤ) := by
    exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n)
  omega

/-! ### Section 4: `C_1(1)`, `C_2(n)` intermediate reduction, and `C_{2m}(n)` at `m = 0` -/

/-- Counterexample at $n = 1$ showing why `C_one_eq` requires $n \ne 1$ ($1 < n$ as in
Corollary 13): $C_1(1) = 1$, whereas the denominator $8n - 8$ vanishes at $n = 1$ and the
totalized right-hand side evaluates to $0$. -/
theorem C_one_counterexample_n_one :
    C 1 1 ≠ (2 * (1 : ℚ) - 1) / (8 * (1 : ℚ) - 8) * halfBinom (2 * 1) 1 +
      (-1 : ℚ) ^ 1 * (2 * (1 : ℚ) + 1) / (8 * (1 : ℚ) - 8) := by
  norm_num

/-- Counterexample at $n = 2$ showing that omitting the $k = n$ boundary term in the intermediate
$C_2(n)$ recurrence yields $\frac{19}{4} \ne 3 = C_2(2)$. -/
theorem C_two_recurrence_counterexample :
    C 2 2 ≠
      ((2 : ℚ) - 1 / 2) ^ 2 * C 0 2 -
        (2 * (2 : ℚ) - 1 / 2) * (2 * (2 : ℚ) - 3 / 2) * C 0 1 := by
  have h22 : C 2 2 = 3 := by rw [C_two_eq]; norm_num
  have h02 : C 0 2 = 6 := by
    rw [C_zero_eq,
      show halfBinom (2 * ((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ) = 35 / 3 from halfBinom_four_two]
    norm_num
  rw [h22, h02, C_one_right]
  norm_num

/-- Counterexample at $n = 2$ showing that the expanded intermediate expression for $C_2(n)$
(omitting the $k = n$ term and reversing the sign of $(-1)^n / (4n - 6)$) evaluates to
$-4 \ne 3 = C_2(2)$. -/
theorem C_two_expanded_counterexample :
    C 2 2 ≠
      ((2 : ℚ) - 1 / 2) ^ 2 * (halfBinom 4 2 / 2 + (-1 : ℚ) ^ 2 / (4 * 2 - 2)) -
        (2 * (2 : ℚ) - 1 / 2) * (2 * (2 : ℚ) - 3 / 2) *
          (halfBinom 2 1 / 2 + (-1 : ℚ) ^ 2 / (4 * 2 - 6)) := by
  have h22 : C 2 2 = 3 := by rw [C_two_eq]; norm_num
  have h42 : halfBinom 4 2 = 35 / 3 := halfBinom_four_two
  have h21 : halfBinom 2 1 = 3 := by
    have hb : halfBinom (2 : ℤ) (1 : ℤ) = halfBinom ((2 : ℕ) : ℤ) ((1 : ℕ) : ℤ) := rfl
    rw [hb, halfBinom_natCast_eq (by decide)]
    norm_num [ascPochhammer_succ_eval]
  rw [h22, h42, h21]
  norm_num

/-- Repaired recurrence for $C_2(n)$ ($n > 0$) including the $k = n$ boundary term
$(-1)^{n-1} \left[\begin{smallmatrix} 2n - 2 \\ -1 \end{smallmatrix}\right]$. -/
theorem C_two_recurrence_repaired {n : ℕ} (hn : 0 < n) :
    C 2 n =
      ((n : ℚ) - 1 / 2) ^ 2 * C 0 n -
        (2 * (n : ℚ) - 1 / 2) * (2 * (n : ℚ) - 3 / 2) *
          (C 0 (n - 1) + (-1 : ℚ) ^ (n - 1) * halfBinom (2 * (n - 1 : ℕ)) (-1)) := by
  have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn_notin : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc, not_and, not_le]
    omega
  have htail :
      (∑ k ∈ Finset.Icc 1 n,
          (-1 : ℚ) ^ (k - 1) * halfBinom (2 * (n : ℤ) - 2) ((n : ℤ) - 1 - (k : ℤ))) =
        C 0 (n - 1) + (-1 : ℚ) ^ (n - 1) * halfBinom (2 * (n - 1 : ℕ)) (-1) := by
    rw [hsplit, Finset.sum_insert hn_notin, add_comm, C_def]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      rw [pow_zero, mul_one, show 2 * ((n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 2 by omega,
        show ((n - 1 : ℕ) : ℤ) - (k : ℤ) = (n : ℤ) - 1 - (k : ℤ) by omega]
    · rw [show (n : ℤ) - 1 - (n : ℤ) = -1 by omega,
        show 2 * ((n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 2 by omega]
  have hdecomp : ∀ k ∈ Finset.Icc 1 n,
      (-1 : ℚ) ^ (k - 1) * halfBinom (2 * (n : ℤ)) ((n : ℤ) - (k : ℤ)) * (k : ℚ) ^ 2 =
        ((n : ℚ) - 1 / 2) ^ 2 *
            ((-1 : ℚ) ^ (k - 1) * halfBinom (2 * (n : ℤ)) ((n : ℤ) - (k : ℤ)) * (k : ℚ) ^ 0) -
          (2 * (n : ℚ) - 1 / 2) * (2 * (n : ℚ) - 3 / 2) *
            ((-1 : ℚ) ^ (k - 1) * halfBinom (2 * (n : ℤ) - 2) ((n : ℤ) - 1 - (k : ℤ))) := by
    intro k _
    have hab := descPochhammer_half_mul_halfBinom (n : ℤ) (k : ℤ) 1
    push_cast at hab
    simp only [descPochhammer_one, eval_X] at hab
    have h2 : (descPochhammer ℚ 2).eval (2 * (n : ℚ) - 1 / 2) =
        (2 * (n : ℚ) - 1 / 2) * (2 * (n : ℚ) - 3 / 2) := by
      rw [descPochhammer_succ_eval, descPochhammer_one, eval_X, Nat.cast_one]
      ring
    rw [h2] at hab
    have hk2 : (k : ℚ) ^ 2 = ((n : ℚ) - 1 / 2) ^ 2 -
        (((n : ℚ) - 1 / 2 + (k : ℚ)) * ((n : ℚ) - 1 / 2 - (k : ℚ))) := by ring
    rw [pow_zero, mul_one]
    calc
      (-1 : ℚ) ^ (k - 1) * halfBinom (2 * (n : ℤ)) ((n : ℤ) - (k : ℤ)) * (k : ℚ) ^ 2
        = (-1 : ℚ) ^ (k - 1) * (((n : ℚ) - 1 / 2) ^ 2 *
            halfBinom (2 * (n : ℤ)) ((n : ℤ) - (k : ℤ)) -
              (halfBinom (2 * (n : ℤ)) ((n : ℤ) - (k : ℤ)) *
                ((n : ℚ) - 1 / 2 + (k : ℚ)) * ((n : ℚ) - 1 / 2 - (k : ℚ)))) := by
            rw [hk2]; ring
      _ = ((n : ℚ) - 1 / 2) ^ 2 *
              ((-1 : ℚ) ^ (k - 1) * halfBinom (2 * (n : ℤ)) ((n : ℤ) - (k : ℤ))) -
            (2 * (n : ℚ) - 1 / 2) * (2 * (n : ℚ) - 3 / 2) *
              ((-1 : ℚ) ^ (k - 1) * halfBinom (2 * (n : ℤ) - 2) ((n : ℤ) - 1 - (k : ℤ))) := by
            rw [hab]; ring
  rw [C_def, Finset.sum_congr rfl hdecomp, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← C_def, htail]

/-- Counterexample at $m = 0, n = 1$ showing that the alternative form of `C_two_mul_eq` also
fails at $m = 0$ (left-hand side is $1$, whereas the right-hand side evaluates to $-1/2$). -/
theorem C_two_mul_alt_counterexample_m_zero :
    C (2 * 0) 1 ≠
      ∑ ℓ ∈ Finset.range (0 + 1),
        (-1 : ℚ) ^ 1 * ((ascPochhammer ℚ ℓ).eval (1 / 2) *
            (ascPochhammer ℚ (ℓ + 1)).eval (1 / 2)) /
            (2 * (1 : ℚ) - 2 * (ℓ : ℚ) - 1) *
          halfBinom (2 * 1) ℓ * sigma 0 ℓ ((1 : ℚ) - 1 / 2) := by
  simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, C_one_right,
    ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, one_mul, Nat.cast_zero, sub_zero,
    pow_one, halfBinom_zero_right, mul_one, sigma_zero_right, pow_zero]
  norm_num

end

end Papers.arxiv_2603_25913
