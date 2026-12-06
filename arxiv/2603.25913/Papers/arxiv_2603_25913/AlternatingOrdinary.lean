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

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2603_25913.ConnectionCoeff

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Ordinary Binomial Moments

This module formalizes Section 3 of Marta Na Chen and Wenchang Chu, *Summation Formulae for
Binomial Moments* (`arXiv:2603.25913v1`), under standard Lean axioms.

For nonnegative integers $m, n$, the alternating ordinary binomial moment is defined by
$$B_m(n) := \sum_{k=1}^n (-1)^{k-1} \binom{2n}{n-k} k^m.$$
Combining the algebraic connection relation from `ConnectionCoeff` at $y = n$ with binomial
cancellation and two-step telescoping yields closed-form evaluations for the initial moments
$B_0(n), B_1(n), B_2(n)$, general connection expansions for even moments $B_{2m}(n)$ ($m > 0$) and
odd moments $B_{1+2m}(n)$, the vanishing law $B_{2m}(n) = 0$ for $0 < m < n$, and explicit
polynomial-over-product formulae for $B_1(n), B_3(n), B_5(n), B_7(n), B_9(n)$ valid for all
$n \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2603_25913.B`: alternating ordinary binomial moment $B_m(n) \in \mathbb{Z}$,
  with `B_def`, `B_zero_right`, and `B_one_right`.
* `Papers.arxiv_2603_25913.B_zero_eq`, `Papers.arxiv_2603_25913.two_mul_B_zero`: evaluation
  $B_0(n) = \tfrac{1}{2}\binom{2n}{n}$ for $n > 0$.
* `Papers.arxiv_2603_25913.B_one_eq`, `Papers.arxiv_2603_25913.B_one_eq_choose`: evaluations
  $B_1(n) = \binom{2n}{n} \frac{n}{2(2n - 1)}$ (for all $n$) and $B_1(n) = \binom{2n-2}{n-1}$
  (for $n > 0$).
* `Papers.arxiv_2603_25913.B_two_eq`: evaluation $B_2(n) = 1$ if $n = 1$ and $0$ otherwise.
* `Papers.arxiv_2603_25913.B_two_mul_eq`: even-moment formula for $B_{2m}(n)$ ($m > 0$).
* `Papers.arxiv_2603_25913.B_two_mul_eq_zero_of_lt`: vanishing $B_{2m}(n) = 0$ for $0 < m < n$.
* `Papers.arxiv_2603_25913.B_one_add_two_mul_eq`,
  `Papers.arxiv_2603_25913.B_one_add_two_mul_eq_central`: odd-moment formulas for $B_{1+2m}(n)$
  for all $m, n \in \mathbb{N}$.
* `Papers.arxiv_2603_25913.B_one_formula`, `Papers.arxiv_2603_25913.B_three_formula`,
  `Papers.arxiv_2603_25913.B_five_formula`, `Papers.arxiv_2603_25913.B_seven_formula`,
  `Papers.arxiv_2603_25913.B_nine_formula`: explicit closed forms for $B_1(n)$ through $B_9(n)$
  valid for all $n \in \mathbb{N}$.

## Source correspondence

* Section 3 (`Binomial_2n,n-k_=TG.tex`, line 636): `B`, `B_def`.
* Section 3 warmups (`Binomial_2n,n-k_=TG.tex`, lines 639–649): `two_mul_B_zero`, `B_zero_eq`,
  `B_one_eq_choose`, `B_one_eq`, `B_two_eq_recurrence`, and `B_two_eq`.
* Section 3.1, Theorem 6 (`Binomial_2n,n-k_=TG.tex`, lines 652–669) and Corollary 7
  (`Binomial_2n,n-k_=TG.tex`, lines 673–675): `B_two_mul_eq` and `B_two_mul_eq_zero_of_lt`.
* Section 3.2, Theorem 8 (`Binomial_2n,n-k_=TG.tex`, lines 678–701) and Corollary 9
  (`Binomial_2n,n-k_=TG.tex`, lines 710–716): `B_one_add_two_mul_eq`,
  `B_one_add_two_mul_eq_central`, `B_one_formula`, `B_three_formula`, `B_five_formula`,
  `B_seven_formula`, and `B_nine_formula`.
-/

public section

namespace Papers.arxiv_2603_25913

open Finset Polynomial

/-! ### Definition and boundary values -/

/-- The alternating ordinary binomial moment
$B_m(n) = \sum_{k=1}^n (-1)^{k-1} \binom{2n}{n-k} k^m$. -/
@[expose] def B (m n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) * ((2 * n).choose (n - k) : ℤ) * (k : ℤ) ^ m

/-- Defining formula for `B`. -/
theorem B_def (m n : ℕ) :
    B m n =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) * ((2 * n).choose (n - k) : ℤ) * (k : ℤ) ^ m :=
  rfl

/-- At $n = 0$, the alternating ordinary binomial moment vanishes: $B_m(0) = 0$. -/
@[simp, grind =]
theorem B_zero_right (m : ℕ) : B m 0 = 0 := by
  simp [B_def]

/-- At $n = 1$, the alternating ordinary binomial moment equals $1$: $B_m(1) = 1$. -/
@[simp, grind =]
theorem B_one_right (m : ℕ) : B m 1 = 1 := by
  simp [B_def]

/-- Rational cast of the defining sum for `B m n`. -/
theorem B_cast_rat (m n : ℕ) :
    (B m n : ℚ) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k - 1) * ((2 * n).choose (n - k) : ℚ) * (k : ℚ) ^ m := by
  rw [B_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rfl

/-! ### Auxiliary sign, telescoping, and binomial lemmas -/

private theorem neg_one_pow_sq {R : Type*} [Ring R] (k : ℕ) :
    (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private theorem neg_one_pow_sub {R : Type*} [Ring R] {a b : ℕ} (h : b ≤ a) :
    (-1 : R) ^ (a - b) = (-1 : R) ^ a * (-1 : R) ^ b := by
  have h1 : (-1 : R) ^ (a - b) * (-1 : R) ^ b = (-1 : R) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel h]
  calc
    (-1 : R) ^ (a - b) = (-1 : R) ^ (a - b) * ((-1 : R) ^ b * (-1 : R) ^ b) := by
      rw [neg_one_pow_sq, mul_one]
    _ = ((-1 : R) ^ (a - b) * (-1 : R) ^ b) * (-1 : R) ^ b := by rw [mul_assoc]
    _ = (-1 : R) ^ a * (-1 : R) ^ b := by rw [h1]

private theorem neg_one_pow_add_two_shift {R : Type*} [Ring R] {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (-1 : R) ^ (a + b) = (-1 : R) ^ (a - 1) * (-1 : R) ^ (b - 1) := by
  have h : a + b = (a - 1) + (b - 1) + 2 := by omega
  rw [h, pow_add, pow_add, neg_one_sq, mul_one]

private theorem mul_factorial_pred_eq {m : ℕ} (hm : 0 < m) :
    m.factorial = m * (m - 1).factorial :=
  (Nat.mul_factorial_pred (Nat.ne_of_gt hm)).symm

private theorem mul_two_factorial_sub_two_eq {m : ℕ} (hm : 2 ≤ m) :
    m.factorial = m * (m - 1) * (m - 2).factorial := by
  rw [mul_factorial_pred_eq (by omega), mul_factorial_pred_eq (show 0 < m - 1 by omega),
    show m - 1 - 1 = m - 2 by omega]
  ring

private theorem sum_Icc_one_sub_add_two (g : ℕ → ℤ) :
    ∀ {n : ℕ}, 0 < n →
      ∑ k ∈ Finset.Icc 1 n, (g k - g (k + 2)) = g 1 + g 2 - g (n + 1) - g (n + 2)
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := sum_Icc_one_sub_add_two g (n := n + 1) (by omega)
    have hmem : n + 2 ∉ Finset.Icc 1 (n + 1) := by simp
    have hsplit : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert hmem, ih]
    ring

private theorem nat_choose_two_mul_absorption_step {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n) :
    (2 * n).choose j * (n - j) + n * (2 * n - 2).choose (j - 2) =
      n * (2 * n - 2).choose j := by
  have hj2n : j ≤ 2 * n := by omega
  have hfac_ne : j.factorial * (2 * n - j).factorial ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfac_ne)
  have hc0 := Nat.choose_mul_factorial_mul_factorial hj2n
  have hc1 := Nat.choose_mul_factorial_mul_factorial (show j - 2 ≤ 2 * n - 2 by omega)
  have hc2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * n - 2 by omega)
  rw [show 2 * n - 2 - (j - 2) = 2 * n - j by omega] at hc1
  rw [show 2 * n - 2 - j = 2 * n - j - 2 by omega] at hc2
  have hjfac := mul_two_factorial_sub_two_eq hj2
  have hnjfac := mul_two_factorial_sub_two_eq (show 2 ≤ 2 * n - j by omega)
  have h2nfac := mul_two_factorial_sub_two_eq (show 2 ≤ 2 * n by omega)
  have hpoly :
      2 * n * (2 * n - 1) * (n - j) + n * j * (j - 1) =
        n * (2 * n - j) * (2 * n - j - 1) := by
    zify [show 1 ≤ 2 * n by omega, hj2n, hjn, show 1 ≤ j by omega, show 1 ≤ 2 * n - j by omega]
    ring
  calc
    ((2 * n).choose j * (n - j) + n * (2 * n - 2).choose (j - 2)) *
        (j.factorial * (2 * n - j).factorial)
      = ((2 * n).choose j * j.factorial * (2 * n - j).factorial) * (n - j) +
          n * ((2 * n - 2).choose (j - 2) * (j - 2).factorial * (2 * n - j).factorial) *
            (j * (j - 1)) := by
        conv_lhs => rw [add_mul]
        congr 1
        · ring
        · conv_lhs => rw [hjfac]
          ring
    _ = (2 * n).factorial * (n - j) + n * (2 * n - 2).factorial * (j * (j - 1)) := by
        rw [hc0, hc1]
    _ = (2 * n * (2 * n - 1) * (n - j) + n * j * (j - 1)) * (2 * n - 2).factorial := by
        rw [h2nfac]; ring
    _ = (n * (2 * n - j) * (2 * n - j - 1)) * (2 * n - 2).factorial := by rw [hpoly]
    _ = n * ((2 * n - 2).choose j * j.factorial * (2 * n - j - 2).factorial) *
          ((2 * n - j) * (2 * n - j - 1)) := by rw [hc2]; ring
    _ = n * (2 * n - 2).choose j * (j.factorial * (2 * n - j).factorial) := by
        conv_rhs => rw [hnjfac]
        ring

private theorem nat_two_mul_choose_sub_two_eq {n : ℕ} (hn : 0 < n) :
    (2 * n - 2).choose (n - 1) * (2 * (2 * n - 1)) = (2 * n).choose n * n := by
  have hfac : n.factorial * (n - 1).factorial ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfac)
  have hc1 := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ 2 * n - 2 by omega)
  have hc2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - 2 - (n - 1) = n - 1 by omega] at hc1
  rw [show 2 * n - n = n by omega] at hc2
  have hnfac := mul_factorial_pred_eq hn
  have h2nfac := mul_two_factorial_sub_two_eq (show 2 ≤ 2 * n by omega)
  calc
    (2 * n - 2).choose (n - 1) * (2 * (2 * n - 1)) * (n.factorial * (n - 1).factorial)
      = ((2 * n - 2).choose (n - 1) * (n - 1).factorial * (n - 1).factorial) *
          (2 * n * (2 * n - 1)) := by
        conv_lhs => rw [hnfac]
        ring
    _ = (2 * n).factorial := by rw [hc1, h2nfac]; ring
    _ = ((2 * n).choose n * n.factorial * n.factorial) := by rw [← hc2]
    _ = (2 * n).choose n * n * (n.factorial * (n - 1).factorial) := by
        nth_rw 1 [hnfac]
        ring

private theorem nat_two_mul_choose_absorption_symm {n j ℓ : ℕ} (hj : ℓ ≤ j)
    (hj2n : j + ℓ ≤ 2 * n) :
    (2 * n).choose j * (2 * n - j).descFactorial ℓ * j.descFactorial ℓ =
      (2 * n).descFactorial (2 * ℓ) * (2 * n - 2 * ℓ).choose (j - ℓ) := by
  have hfac1 : j.factorial * (2 * n - j).factorial ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  have hfac2 : (j - ℓ).factorial * (2 * n - j - ℓ).factorial ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfac1)
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfac2)
  have hc1 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * n by omega)
  have hc2 := Nat.choose_mul_factorial_mul_factorial (show j - ℓ ≤ 2 * n - 2 * ℓ by omega)
  rw [show 2 * n - 2 * ℓ - (j - ℓ) = 2 * n - j - ℓ by omega] at hc2
  have hd1 := Nat.factorial_mul_descFactorial hj
  have hd2 := Nat.factorial_mul_descFactorial (show ℓ ≤ 2 * n - j by omega)
  have hd3 := Nat.factorial_mul_descFactorial (show 2 * ℓ ≤ 2 * n by omega)
  calc
    (2 * n).choose j * (2 * n - j).descFactorial ℓ * j.descFactorial ℓ *
        (j.factorial * (2 * n - j).factorial) *
        ((j - ℓ).factorial * (2 * n - j - ℓ).factorial)
      = ((2 * n).choose j * j.factorial * (2 * n - j).factorial) *
          ((j - ℓ).factorial * j.descFactorial ℓ) *
          ((2 * n - j - ℓ).factorial * (2 * n - j).descFactorial ℓ) := by ring
    _ = (2 * n).factorial * j.factorial * (2 * n - j).factorial := by rw [hc1, hd1, hd2]
    _ = ((2 * n - 2 * ℓ).factorial * (2 * n).descFactorial (2 * ℓ)) *
          (j.factorial * (2 * n - j).factorial) := by rw [hd3]; ring
    _ = (((2 * n - 2 * ℓ).choose (j - ℓ) * (j - ℓ).factorial * (2 * n - j - ℓ).factorial) *
          (2 * n).descFactorial (2 * ℓ)) * (j.factorial * (2 * n - j).factorial) := by rw [hc2]
    _ = (2 * n).descFactorial (2 * ℓ) * (2 * n - 2 * ℓ).choose (j - ℓ) *
          (j.factorial * (2 * n - j).factorial) *
          ((j - ℓ).factorial * (2 * n - j - ℓ).factorial) := by ring

private theorem nat_descFactorial_two_mul_choose_central {n ℓ : ℕ} (hℓn : ℓ < n) :
    2 * (2 * n - 2 * ℓ - 1) * (2 * n).descFactorial (2 * ℓ) *
        (2 * n - 2 * ℓ - 2).choose (n - ℓ - 1) =
      (2 * n).choose n * n.descFactorial ℓ * n.descFactorial (ℓ + 1) := by
  have hfac : (n - ℓ).factorial * (n - ℓ - 1).factorial ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfac)
  have hc1 := Nat.choose_mul_factorial_mul_factorial (show n - ℓ - 1 ≤ 2 * n - 2 * ℓ - 2 by omega)
  have hc2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - 2 * ℓ - 2 - (n - ℓ - 1) = n - ℓ - 1 by omega] at hc1
  rw [show 2 * n - n = n by omega] at hc2
  have hd1 := Nat.factorial_mul_descFactorial (show 2 * ℓ ≤ 2 * n by omega)
  have hd2 := Nat.factorial_mul_descFactorial (show ℓ ≤ n by omega)
  have hd3 := Nat.factorial_mul_descFactorial (show ℓ + 1 ≤ n by omega)
  have hnl := mul_factorial_pred_eq (show 0 < n - ℓ by omega)
  have h2nl : (2 * n - 2 * ℓ).factorial =
      2 * (n - ℓ) * (2 * n - 2 * ℓ - 1) * (2 * n - 2 * ℓ - 2).factorial := by
    rw [mul_two_factorial_sub_two_eq (show 2 ≤ 2 * n - 2 * ℓ by omega),
      show 2 * n - 2 * ℓ = 2 * (n - ℓ) by omega]
  calc
    2 * (2 * n - 2 * ℓ - 1) * (2 * n).descFactorial (2 * ℓ) *
        (2 * n - 2 * ℓ - 2).choose (n - ℓ - 1) * ((n - ℓ).factorial * (n - ℓ - 1).factorial)
      = ((2 * n - 2 * ℓ - 2).choose (n - ℓ - 1) * (n - ℓ - 1).factorial *
          (n - ℓ - 1).factorial) *
          (2 * (n - ℓ) * (2 * n - 2 * ℓ - 1)) * (2 * n).descFactorial (2 * ℓ) := by
        conv_lhs => rw [hnl]
        ring
    _ = (2 * n - 2 * ℓ).factorial * (2 * n).descFactorial (2 * ℓ) := by
        rw [hc1, h2nl]; ring
    _ = (2 * n).factorial := hd1
    _ = (2 * n).choose n * n.factorial * n.factorial := hc2.symm
    _ = (2 * n).choose n * ((n - ℓ).factorial * n.descFactorial ℓ) *
          ((n - (ℓ + 1)).factorial * n.descFactorial (ℓ + 1)) := by
        rw [hd2, hd3]
    _ = (2 * n).choose n * n.descFactorial ℓ * n.descFactorial (ℓ + 1) *
          ((n - ℓ).factorial * (n - ℓ - 1).factorial) := by
        rw [show n - (ℓ + 1) = n - ℓ - 1 by omega]; ring

private theorem two_mul_sub_odd_ne_zero (n k : ℕ) :
    2 * (n : ℚ) - (2 * (k : ℚ) + 1) ≠ 0 := by
  intro h
  have hz : ((2 * (n : ℤ) - (2 * (k : ℤ) + 1) : ℤ) : ℚ) = 0 := by
    push_cast
    exact h
  have hi : 2 * (n : ℤ) - (2 * (k : ℤ) + 1) = 0 := Int.cast_eq_zero.mp hz
  omega

private theorem rat_two_mul_sub_ne_zero (n : ℕ) {c : ℤ} (hc : c % 2 ≠ 0) :
    2 * (n : ℚ) - (c : ℚ) ≠ 0 := by
  intro h
  have hz : ((2 * (n : ℤ) - c : ℤ) : ℚ) = 0 := by
    push_cast
    exact h
  have hi : 2 * (n : ℤ) - c = 0 := Int.cast_eq_zero.mp hz
  omega

/-! ### Initial warmups: `B 0 n`, `B 1 n`, and `B 2 n` -/

/-- Integer doubling identity $2 B_0(n) = \binom{2n}{n}$ for $n > 0$. -/
theorem two_mul_B_zero {n : ℕ} (hn : 0 < n) :
    2 * B 0 n = ((2 * n).choose n : ℤ) := by
  have hzero : (0 : ℤ) = ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℤ) ^ j * ((2 * n).choose j : ℤ) := by
    have hp : ((-1 : ℤ) + (1 : ℤ)) ^ (2 * n) = 0 := by
      rw [neg_add_cancel, zero_pow (by omega)]
    rw [← hp, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, mul_comm]
  rw [← Nat.Ico_zero_eq_range,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le n) (by omega : n ≤ 2 * n + 1),
    ← Finset.sum_Ico_consecutive _ (by omega : n ≤ n + 1) (by omega : n + 1 ≤ 2 * n + 1)] at hzero
  have hleft : ∑ j ∈ Finset.Ico 0 n, (-1 : ℤ) ^ j * ((2 * n).choose j : ℤ) =
      (-1 : ℤ) ^ (n - 1) * B 0 n := by
    rw [B_def, Finset.mul_sum]
    refine (Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Ico]
      omega
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [pow_zero, mul_one, show n - k = (n - 1) - (k - 1) by omega,
        neg_one_pow_sub (by omega : k - 1 ≤ n - 1), mul_assoc]
  have hmid : ∑ j ∈ Finset.Ico n (n + 1), (-1 : ℤ) ^ j * ((2 * n).choose j : ℤ) =
      -((-1 : ℤ) ^ (n - 1) * ((2 * n).choose n : ℤ)) := by
    have hpow : (-1 : ℤ) ^ n = -((-1 : ℤ) ^ (n - 1)) := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, pow_succ]
      ring
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton, hpow]
    ring
  have hright : ∑ j ∈ Finset.Ico (n + 1) (2 * n + 1), (-1 : ℤ) ^ j * ((2 * n).choose j : ℤ) =
      (-1 : ℤ) ^ (n - 1) * B 0 n := by
    rw [B_def, Finset.mul_sum]
    refine (Finset.sum_bij (fun k _ => n + k) ?_ ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Ico]
      omega
    · intro a _ b _ hab
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine ⟨j - n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [pow_zero, mul_one, neg_one_pow_add_two_shift hn hk.1,
        ← Nat.choose_symm (show n + k ≤ 2 * n by omega),
        show 2 * n - (n + k) = n - k by omega, mul_assoc]
  rw [hleft, hmid, hright] at hzero
  have hfac : (-1 : ℤ) ^ (n - 1) * (2 * B 0 n - ((2 * n).choose n : ℤ)) = 0 := by
    linear_combination -hzero
  have hunit : (-1 : ℤ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  linarith [mul_eq_zero.mp hfac |>.resolve_left hunit]

/-- Closed form $B_0(n) = \frac{1}{2} \binom{2n}{n}$ for $n > 0$. -/
theorem B_zero_eq {n : ℕ} (hn : 0 < n) :
    (B 0 n : ℚ) = ((2 * n).choose n : ℚ) / 2 := by
  have h : (2 : ℚ) * (B 0 n : ℚ) = ((2 * n).choose n : ℚ) := by
    exact_mod_cast two_mul_B_zero hn
  linarith

/-- Binomial evaluation $B_1(n) = \binom{2n - 2}{n - 1}$ for $n > 0$. -/
theorem B_one_eq_choose {n : ℕ} (hn : 0 < n) :
    B 1 n = ((2 * n - 2).choose (n - 1) : ℤ) := by
  let g : ℕ → ℤ := fun k =>
    (-1 : ℤ) ^ (k - 1) * if k ≤ n then ((2 * n - 2).choose (n - k) : ℤ) else 0
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      (-1 : ℤ) ^ (k - 1) * ((2 * n).choose (n - k) : ℤ) * (k : ℤ) ^ 1 =
        (n : ℤ) * (g k - g (k + 2)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hpow : (-1 : ℤ) ^ (k + 2 - 1) = (-1 : ℤ) ^ (k - 1) := by
      rw [show k + 2 - 1 = (k - 1) + 2 by omega, pow_add]
      norm_num
    have hgn : g k - g (k + 2) =
        (-1 : ℤ) ^ (k - 1) *
          (((2 * n - 2).choose (n - k) : ℤ) -
            if k + 2 ≤ n then ((2 * n - 2).choose (n - (k + 2)) : ℤ) else 0) := by
      dsimp only [g]
      rw [ite_eq_left hk.2, hpow]
      ring
    rw [pow_one, hgn]
    suffices hcore :
        ((2 * n).choose (n - k) : ℤ) * (k : ℤ) =
          (n : ℤ) * (((2 * n - 2).choose (n - k) : ℤ) -
            if k + 2 ≤ n then ((2 * n - 2).choose (n - (k + 2)) : ℤ) else 0) by
      calc
        (-1 : ℤ) ^ (k - 1) * ((2 * n).choose (n - k) : ℤ) * (k : ℤ)
          = (-1 : ℤ) ^ (k - 1) * (((2 * n).choose (n - k) : ℤ) * (k : ℤ)) := by ring
        _ = (-1 : ℤ) ^ (k - 1) * ((n : ℤ) * _) := by rw [hcore]
        _ = (n : ℤ) * ((-1 : ℤ) ^ (k - 1) * _) := by ring
    by_cases hkn : k = n
    · rw [hkn]
      have hfalse : ¬ n + 2 ≤ n := by omega
      rw [ite_eq_right hfalse]
      simp
    · by_cases hkn1 : k = n - 1
      · rw [hkn1]
        have hfalse : ¬ n - 1 + 2 ≤ n := by omega
        rw [ite_eq_right hfalse, show n - (n - 1) = 1 by omega, Nat.choose_one_right,
          Nat.choose_one_right]
        zify [show 1 ≤ n by omega, show 2 ≤ 2 * n by omega]
        ring
      · have hle : k + 2 ≤ n := by omega
        rw [ite_eq_left hle]
        have hnat := nat_choose_two_mul_absorption_step
          (show 2 ≤ n - k by omega) (show n - k ≤ n by omega)
        rw [show n - (n - k) = k by omega, show n - k - 2 = n - (k + 2) by omega] at hnat
        have hz := congrArg (Nat.cast : ℕ → ℤ) hnat
        push_cast at hz
        linarith
  rw [B_def, Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_Icc_one_sub_add_two g hn]
  have hg1 : g 1 = ((2 * n - 2).choose (n - 1) : ℤ) := by
    dsimp only [g]
    rw [ite_eq_left (by omega : 1 ≤ n)]
    simp
  have hg_n1 : g (n + 1) = 0 := by simp [g]
  have hg_n2 : g (n + 2) = 0 := by simp [g]
  rw [hg1, hg_n1, hg_n2, sub_zero, sub_zero]
  by_cases hn1 : n = 1
  · subst hn1
    have hg2 : g 2 = 0 := by simp [g]
    simp [hg2]
  · have hn2 : 2 ≤ n := by omega
    have hg2 : g 2 = -((2 * n - 2).choose (n - 2) : ℤ) := by
      dsimp only [g]
      rw [ite_eq_left hn2]
      simp
    rw [hg2]
    have hnat : n * (2 * n - 2).choose (n - 1) =
        n * (2 * n - 2).choose (n - 2) + (2 * n - 2).choose (n - 1) := by
      have hfac : (n - 1).factorial * n.factorial ≠ 0 :=
        mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfac)
      have hc1 := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ 2 * n - 2 by omega)
      have hc2 := Nat.choose_mul_factorial_mul_factorial (show n - 2 ≤ 2 * n - 2 by omega)
      rw [show 2 * n - 2 - (n - 1) = n - 1 by omega] at hc1
      rw [show 2 * n - 2 - (n - 2) = n by omega] at hc2
      have hnfac := mul_factorial_pred_eq hn
      have hn1fac := mul_factorial_pred_eq (show 0 < n - 1 by omega)
      rw [show n - 1 - 1 = n - 2 by omega] at hn1fac
      calc
        n * (2 * n - 2).choose (n - 1) * ((n - 1).factorial * n.factorial)
          = n * ((2 * n - 2).choose (n - 1) * (n - 1).factorial * (n - 1).factorial) * n := by
            conv_lhs => rw [hnfac]
            ring
        _ = (2 * n - 2).factorial * (n * n) := by rw [hc1]; ring
        _ = (2 * n - 2).factorial * (n * (n - 1) + n) := by
            congr 1; zify [hn]; ring
        _ = n * ((2 * n - 2).choose (n - 2) * (n - 2).factorial * n.factorial) * (n - 1) +
              ((2 * n - 2).choose (n - 1) * (n - 1).factorial * (n - 1).factorial) * n := by
            rw [hc2, hc1]; ring
        _ = (n * (2 * n - 2).choose (n - 2) + (2 * n - 2).choose (n - 1)) *
              ((n - 1).factorial * n.factorial) := by
            rw [add_mul]
            congr 1
            · conv_rhs => rw [hn1fac]
              ring
            · conv_rhs => rw [hnfac]
              ring
    have hz := congrArg (Nat.cast : ℕ → ℤ) hnat
    push_cast at hz
    linarith

/-- Closed form $B_1(n) = \binom{2n}{n} \frac{n}{2(2n - 1)}$ valid for all $n \in \mathbb{N}$. -/
theorem B_one_eq (n : ℕ) :
    (B 1 n : ℚ) = ((2 * n).choose n : ℚ) * (n : ℚ) / (2 * (2 * (n : ℚ) - 1)) := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hden : 2 * (2 * (n : ℚ) - 1) ≠ 0 := by
      have h0 := two_mul_sub_odd_ne_zero n 0
      simp only [Nat.cast_zero, mul_zero, zero_add] at h0
      exact mul_ne_zero (by norm_num) h0
    rw [B_one_eq_choose hpos, eq_div_iff hden]
    have hz := congrArg (Nat.cast : ℕ → ℚ) (nat_two_mul_choose_sub_two_eq hpos)
    push_cast [show 1 ≤ 2 * n by omega] at hz
    exact hz

/-- Two-term recurrence $B_2(n) = n^2 B_0(n) - 2n(2n - 1) B_0(n - 1)$ for $n > 0$. -/
theorem B_two_eq_recurrence {n : ℕ} (hn : 0 < n) :
    B 2 n = (n : ℤ) ^ 2 * B 0 n - 2 * (n : ℤ) * (2 * (n : ℤ) - 1) * B 0 (n - 1) := by
  have hk_id : ∀ k ∈ Finset.Icc 1 n,
      (-1 : ℤ) ^ (k - 1) * ((2 * n).choose (n - k) : ℤ) * (k : ℤ) ^ 2 =
        (n : ℤ) ^ 2 * ((-1 : ℤ) ^ (k - 1) * ((2 * n).choose (n - k) : ℤ) * (k : ℤ) ^ 0) -
          (2 * (n : ℤ) * (2 * (n : ℤ) - 1)) *
            (if k ≤ n - 1 then
              (-1 : ℤ) ^ (k - 1) * ((2 * (n - 1)).choose (n - 1 - k) : ℤ) * (k : ℤ) ^ 0
            else 0) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    by_cases hkn : k = n
    · rw [hkn]
      have hfalse : ¬ n ≤ n - 1 := by omega
      rw [ite_eq_right hfalse, pow_zero, mul_one, mul_zero, sub_zero]
      ring
    · have hle : k ≤ n - 1 := by omega
      rw [ite_eq_left hle, pow_zero, mul_one]
      have hnat : (2 * n).choose (n - k) * ((n - k) * (n + k)) =
          2 * n * (2 * n - 1) * (2 * (n - 1)).choose (n - 1 - k) := by
        have hfac : (n - k - 1).factorial * (n + k - 1).factorial ≠ 0 :=
          mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
        apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfac)
        have hc1 := Nat.choose_mul_factorial_mul_factorial (show n - k ≤ 2 * n by omega)
        have hc2 := Nat.choose_mul_factorial_mul_factorial
          (show n - 1 - k ≤ 2 * (n - 1) by omega)
        rw [show 2 * n - (n - k) = n + k by omega] at hc1
        rw [show 2 * (n - 1) - (n - 1 - k) = n + k - 1 by omega,
          show n - 1 - k = n - k - 1 by omega] at hc2
        have hnk1 := mul_factorial_pred_eq (show 0 < n - k by omega)
        have hnk2 := mul_factorial_pred_eq (show 0 < n + k by omega)
        have h2nfac := mul_two_factorial_sub_two_eq (show 2 ≤ 2 * n by omega)
        rw [show 2 * n - 2 = 2 * (n - 1) by omega] at h2nfac
        calc
          (2 * n).choose (n - k) * ((n - k) * (n + k)) *
              ((n - k - 1).factorial * (n + k - 1).factorial)
            = (2 * n).choose (n - k) * ((n - k) * (n - k - 1).factorial) *
                ((n + k) * (n + k - 1).factorial) := by ring
          _ = (2 * n).factorial := by rw [← hnk1, ← hnk2, hc1]
          _ = 2 * n * (2 * n - 1) * (2 * (n - 1)).factorial := h2nfac
          _ = 2 * n * (2 * n - 1) *
                ((2 * (n - 1)).choose (n - k - 1) * (n - k - 1).factorial *
                  (n + k - 1).factorial) := by rw [hc2]
          _ = 2 * n * (2 * n - 1) * (2 * (n - 1)).choose (n - 1 - k) *
                ((n - k - 1).factorial * (n + k - 1).factorial) := by
            rw [show n - k - 1 = n - 1 - k by omega]; ring
      have hz := congrArg (Nat.cast : ℕ → ℤ) hnat
      push_cast [hk.2, hn, show 1 ≤ 2 * n by omega] at hz
      have hsq : ((2 * n).choose (n - k) : ℤ) * ((n : ℤ) ^ 2 - (k : ℤ) ^ 2) =
          2 * (n : ℤ) * (2 * (n : ℤ) - 1) * ((2 * (n - 1)).choose (n - 1 - k) : ℤ) := by
        linear_combination hz
      calc
        (-1 : ℤ) ^ (k - 1) * ((2 * n).choose (n - k) : ℤ) * (k : ℤ) ^ 2
          = (n : ℤ) ^ 2 * ((-1 : ℤ) ^ (k - 1) * ((2 * n).choose (n - k) : ℤ)) -
              (-1 : ℤ) ^ (k - 1) *
                (((2 * n).choose (n - k) : ℤ) * ((n : ℤ) ^ 2 - (k : ℤ) ^ 2)) := by ring
        _ = _ := by rw [hsq]; ring
  rw [B_def, Finset.sum_congr rfl hk_id, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← B_def]
  congr 1
  have hsum :
      ∑ k ∈ Finset.Icc 1 n,
          (if k ≤ n - 1 then
            (-1 : ℤ) ^ (k - 1) * ((2 * (n - 1)).choose (n - 1 - k) : ℤ) * (k : ℤ) ^ 0
          else 0) =
        B 0 (n - 1) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 n).filter (· ≤ n - 1) = Finset.Icc 1 (n - 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, B_def]
  rw [hsum]

/-- Closed form $B_2(n) = \chi(n = 1)$ for all $n \in \mathbb{N}$. -/
theorem B_two_eq (n : ℕ) : B 2 n = if n = 1 then 1 else 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · by_cases hn1 : n = 1
    · subst hn1
      simp
    · rw [ite_eq_right hn1]
      have hrec := B_two_eq_recurrence (by omega : 0 < n)
      have hb0 := two_mul_B_zero (by omega : 0 < n)
      have hb1 := two_mul_B_zero (by omega : 0 < n - 1)
      have hnat : n ^ 2 * (2 * n).choose n =
          2 * n * (2 * n - 1) * (2 * (n - 1)).choose (n - 1) := by
        have h := congrArg (n * ·) (nat_two_mul_choose_sub_two_eq (by omega : 0 < n))
        rw [show 2 * n - 2 = 2 * (n - 1) by omega] at h
        linarith
      have hz := congrArg (Nat.cast : ℕ → ℤ) hnat
      push_cast [show 1 ≤ n by omega, show 1 ≤ 2 * n by omega] at hz
      have h2 : 2 * B 2 n = 0 := by
        calc
          2 * B 2 n
            = (n : ℤ) ^ 2 * (2 * B 0 n) -
                2 * (n : ℤ) * (2 * (n : ℤ) - 1) * (2 * B 0 (n - 1)) := by
              rw [hrec]; ring
          _ = (n : ℤ) ^ 2 * ((2 * n).choose n : ℤ) -
                2 * (n : ℤ) * (2 * (n : ℤ) - 1) * ((2 * (n - 1)).choose (n - 1) : ℤ) := by
              rw [hb0, hb1]
          _ = 0 := by linarith
      linarith

/-! ### Even-power binomial moments (`B_{2m}(n)`) -/

private theorem two_mul_B_two_mul_eq_sum_range {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (-1 : ℚ) ^ (n - 1) * (2 * (B (2 * m) n : ℚ)) =
      ∑ j ∈ Finset.range (2 * n + 1),
        (-1 : ℚ) ^ j * ((2 * n).choose j : ℚ) * ((n : ℚ) - (j : ℚ)) ^ (2 * m) := by
  rw [← Nat.Ico_zero_eq_range,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le n) (by omega : n ≤ 2 * n + 1),
    ← Finset.sum_Ico_consecutive _ (by omega : n ≤ n + 1) (by omega : n + 1 ≤ 2 * n + 1)]
  have hleft :
      ∑ j ∈ Finset.Ico 0 n,
          (-1 : ℚ) ^ j * ((2 * n).choose j : ℚ) * ((n : ℚ) - (j : ℚ)) ^ (2 * m) =
        (-1 : ℚ) ^ (n - 1) * (B (2 * m) n : ℚ) := by
    rw [B_cast_rat, Finset.mul_sum]
    refine (Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Ico]
      omega
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hsub : (n : ℚ) - ((n - k : ℕ) : ℚ) = (k : ℚ) := by
        rw [Nat.cast_sub hk.2]
        ring
      rw [hsub, show n - k = (n - 1) - (k - 1) by omega,
        neg_one_pow_sub (by omega : k - 1 ≤ n - 1), mul_assoc]
      ring
  have hmid :
      ∑ j ∈ Finset.Ico n (n + 1),
          (-1 : ℚ) ^ j * ((2 * n).choose j : ℚ) * ((n : ℚ) - (j : ℚ)) ^ (2 * m) = 0 := by
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton, sub_self, zero_pow (by omega), mul_zero]
  have hright :
      ∑ j ∈ Finset.Ico (n + 1) (2 * n + 1),
          (-1 : ℚ) ^ j * ((2 * n).choose j : ℚ) * ((n : ℚ) - (j : ℚ)) ^ (2 * m) =
        (-1 : ℚ) ^ (n - 1) * (B (2 * m) n : ℚ) := by
    rw [B_cast_rat, Finset.mul_sum]
    refine (Finset.sum_bij (fun k _ => n + k) ?_ ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Ico]
      omega
    · intro a _ b _ hab
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine ⟨j - n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hpow : ((n : ℚ) - ((n + k : ℕ) : ℚ)) ^ (2 * m) = (k : ℚ) ^ (2 * m) := by
        rw [Nat.cast_add, show (n : ℚ) - ((n : ℚ) + (k : ℚ)) = -(k : ℚ) by ring,
          pow_mul, neg_sq, ← pow_mul]
      rw [hpow, neg_one_pow_add_two_shift hn hk.1,
        ← Nat.choose_symm (show n + k ≤ 2 * n by omega),
        show 2 * n - (n + k) = n - k by omega]
      ring
  rw [hleft, hmid, hright, zero_add]
  ring

private theorem sum_range_neg_one_choose_mul_descPochhammer (n ℓ : ℕ) :
    ∑ j ∈ Finset.range (2 * n + 1),
        (-1 : ℚ) ^ j * ((2 * n).choose j : ℚ) *
          (descPochhammer ℚ ℓ).eval ((2 * n : ℚ) - (j : ℚ)) *
          (descPochhammer ℚ ℓ).eval (j : ℚ) =
      (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
        if ℓ ≤ 2 * n then (ℓ.choose (2 * n - ℓ) : ℚ) else 0 := by
  by_cases hℓn : n < ℓ
  · have hrhs : (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) = 0 := by
      rw [show (2 : ℚ) * (n : ℚ) = ((2 * n : ℕ) : ℚ) by push_cast; rfl,
        descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),
        Nat.cast_zero]
    rw [hrhs, mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj2n : j ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases lt_or_ge j ℓ with hjl | hjl
    · rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr hjl,
        Nat.cast_zero, mul_zero]
    · have h2nj : 2 * n - j < ℓ := by omega
      rw [show (2 * n : ℚ) - (j : ℚ) = ((2 * n - j : ℕ) : ℚ) by
          rw [Nat.cast_sub hj2n]; push_cast; rfl,
        descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr h2nj,
        Nat.cast_zero, mul_zero, zero_mul]
  · have hℓn' : ℓ ≤ n := Nat.le_of_not_lt hℓn
    have hℓ2n : ℓ ≤ 2 * n := by omega
    rw [ite_eq_left hℓ2n]
    have hfilter :
        ∑ j ∈ Finset.range (2 * n + 1),
            (-1 : ℚ) ^ j * ((2 * n).choose j : ℚ) *
              (descPochhammer ℚ ℓ).eval ((2 * n : ℚ) - (j : ℚ)) *
              (descPochhammer ℚ ℓ).eval (j : ℚ) =
          ∑ j ∈ Finset.Icc ℓ (2 * n - ℓ),
            (-1 : ℚ) ^ j * ((2 * n).choose j : ℚ) *
              (descPochhammer ℚ ℓ).eval ((2 * n : ℚ) - (j : ℚ)) *
              (descPochhammer ℚ ℓ).eval (j : ℚ) := by
      have hsub : Finset.Icc ℓ (2 * n - ℓ) ⊆ Finset.range (2 * n + 1) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_range]
        omega
      rw [← Finset.sum_subset hsub]
      intro j hj hjn
      have hj2n : j ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Finset.mem_Icc] at hjn
      rcases lt_or_ge j ℓ with hjl | hjl
      · rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr hjl,
          Nat.cast_zero, mul_zero]
      · have h2nj : 2 * n - j < ℓ := by omega
        rw [show (2 * n : ℚ) - (j : ℚ) = ((2 * n - j : ℕ) : ℚ) by
            rw [Nat.cast_sub hj2n]; push_cast; rfl,
          descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr h2nj,
          Nat.cast_zero, mul_zero, zero_mul]
    rw [hfilter]
    have hreindex :
        ∑ j ∈ Finset.Icc ℓ (2 * n - ℓ),
            (-1 : ℚ) ^ j * ((2 * n).choose j : ℚ) *
              (descPochhammer ℚ ℓ).eval ((2 * n : ℚ) - (j : ℚ)) *
              (descPochhammer ℚ ℓ).eval (j : ℚ) =
          (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
            ∑ r ∈ Finset.range (2 * (n - ℓ) + 1),
              (-1 : ℚ) ^ r * ((2 * (n - ℓ)).choose r : ℚ) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_bij (fun r _ => ℓ + r) ?_ ?_ ?_ ?_).symm
      · intro r hr
        rw [Finset.mem_range] at hr
        rw [Finset.mem_Icc]
        omega
      · intro a _ b _ hab
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        refine ⟨j - ℓ, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr
        rw [Finset.mem_range] at hr
        have hnat := nat_two_mul_choose_absorption_symm (show ℓ ≤ ℓ + r by omega)
          (show (ℓ + r) + ℓ ≤ 2 * n by omega)
        rw [show ℓ + r - ℓ = r by omega, show 2 * n - 2 * ℓ = 2 * (n - ℓ) by omega] at hnat
        have hq := congrArg (Nat.cast : ℕ → ℚ) hnat
        push_cast at hq
        rw [show (2 * n : ℚ) - ((ℓ + r : ℕ) : ℚ) = ((2 * n - (ℓ + r) : ℕ) : ℚ) by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl,
          show 2 * (n : ℚ) = ((2 * n : ℕ) : ℚ) by push_cast; rfl,
          descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial,
          descPochhammer_eval_eq_descFactorial]
        calc
          (-1 : ℚ) ^ ℓ * (((2 * n).descFactorial (2 * ℓ) : ℕ) : ℚ) *
              ((-1 : ℚ) ^ r * ((2 * (n - ℓ)).choose r : ℚ))
            = (-1 : ℚ) ^ (ℓ + r) *
                (((2 * n).descFactorial (2 * ℓ) : ℚ) * ((2 * (n - ℓ)).choose r : ℚ)) := by
              rw [pow_add]; ring
          _ = (-1 : ℚ) ^ (ℓ + r) *
                (((2 * n).choose (ℓ + r) : ℚ) *
                  ((2 * n - (ℓ + r)).descFactorial ℓ : ℚ) * ((ℓ + r).descFactorial ℓ : ℚ)) := by
              rw [← hq]
          _ = (-1 : ℚ) ^ (ℓ + r) * ((2 * n).choose (ℓ + r) : ℚ) *
                ((2 * n - (ℓ + r)).descFactorial ℓ : ℚ) * ((ℓ + r).descFactorial ℓ : ℚ) := by
              ring
    rw [hreindex]
    have halt :
        ∑ r ∈ Finset.range (2 * (n - ℓ) + 1), (-1 : ℚ) ^ r * ((2 * (n - ℓ)).choose r : ℚ) =
          (ℓ.choose (2 * n - ℓ) : ℚ) := by
      have hbin : ((-1 : ℚ) + (1 : ℚ)) ^ (2 * (n - ℓ)) =
          ∑ r ∈ Finset.range (2 * (n - ℓ) + 1), (-1 : ℚ) ^ r * ((2 * (n - ℓ)).choose r : ℚ) := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [one_pow, mul_one, mul_comm]
      rw [← hbin, neg_add_cancel]
      by_cases hln : ℓ = n
      · rw [hln, show 2 * n - n = n by omega, Nat.choose_self, Nat.cast_one]
        simp
      · rw [zero_pow (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    rw [halt]

/-- Even-power moment expansion for $m > 0$ and all $n \in \mathbb{N}$:
$$B_{2m}(n) = \frac{(-1)^{n-1}}{2} \sum_{\ell=0}^m \langle 2n \rangle_{2\ell}
\binom{\ell}{2n - \ell} \sigma_{m,\ell}(n),$$
where $\binom{\ell}{2n - \ell}$ vanishes for $\ell > 2n$. -/
theorem B_two_mul_eq {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (B (2 * m) n : ℚ) =
      (-1 : ℚ) ^ ((n : ℤ) - 1) / 2 *
        ∑ ℓ ∈ Finset.range (m + 1),
          (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
            (if ℓ ≤ 2 * n then (ℓ.choose (2 * n - ℓ) : ℚ) else 0) *
            sigma m ℓ (n : ℚ) := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [B_zero_right, Int.cast_zero]
    symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ℓ _ => ?_)
    rcases eq_or_ne ℓ 0 with rfl | hℓ0
    · rw [sigma_zero_right, Nat.cast_zero, zero_pow (by omega), mul_zero]
    · have hfalse : ¬ ℓ ≤ 2 * 0 := by omega
      rw [ite_eq_right hfalse, mul_zero, zero_mul]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hmain :
        (-1 : ℚ) ^ (n - 1) * (2 * (B (2 * m) n : ℚ)) =
          ∑ ℓ ∈ Finset.range (m + 1),
            (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
              (if ℓ ≤ 2 * n then (ℓ.choose (2 * n - ℓ) : ℚ) else 0) *
              sigma m ℓ (n : ℚ) := by
      rw [two_mul_B_two_mul_eq_sum_range hm hpos]
      calc
        ∑ j ∈ Finset.range (2 * n + 1),
            (-1 : ℚ) ^ j * ((2 * n).choose j : ℚ) * ((n : ℚ) - (j : ℚ)) ^ (2 * m)
          = ∑ j ∈ Finset.range (2 * n + 1),
              ∑ ℓ ∈ Finset.range (m + 1),
                (-1 : ℚ) ^ ℓ * sigma m ℓ (n : ℚ) *
                  ((-1 : ℚ) ^ j * ((2 * n).choose j : ℚ) *
                    (descPochhammer ℚ ℓ).eval ((2 * n : ℚ) - (j : ℚ)) *
                    (descPochhammer ℚ ℓ).eval (j : ℚ)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [eq_sum_descPochhammer_sigma_nat m n ((n : ℚ) - (j : ℚ)), Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [show (n : ℚ) + ((n : ℚ) - (j : ℚ)) = (2 * n : ℚ) - (j : ℚ) by ring,
              show (n : ℚ) - ((n : ℚ) - (j : ℚ)) = (j : ℚ) by ring]
            ring
        _ = ∑ ℓ ∈ Finset.range (m + 1),
              (-1 : ℚ) ^ ℓ * sigma m ℓ (n : ℚ) *
                ∑ j ∈ Finset.range (2 * n + 1),
                  (-1 : ℚ) ^ j * ((2 * n).choose j : ℚ) *
                    (descPochhammer ℚ ℓ).eval ((2 * n : ℚ) - (j : ℚ)) *
                    (descPochhammer ℚ ℓ).eval (j : ℚ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ℓ _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ ℓ ∈ Finset.range (m + 1),
              (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
                (if ℓ ≤ 2 * n then (ℓ.choose (2 * n - ℓ) : ℚ) else 0) *
                sigma m ℓ (n : ℚ) := by
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [sum_range_neg_one_choose_mul_descPochhammer]
            calc
              (-1 : ℚ) ^ ℓ * sigma m ℓ (n : ℚ) *
                  ((-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
                    (if ℓ ≤ 2 * n then (ℓ.choose (2 * n - ℓ) : ℚ) else 0))
                = ((-1 : ℚ) ^ ℓ * (-1 : ℚ) ^ ℓ) *
                    ((descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
                      (if ℓ ≤ 2 * n then (ℓ.choose (2 * n - ℓ) : ℚ) else 0) *
                      sigma m ℓ (n : ℚ)) := by ring
              _ = _ := by rw [neg_one_pow_sq, one_mul]
    have hpow : (-1 : ℚ) ^ ((n : ℤ) - 1) = (-1 : ℚ) ^ (n - 1) := by
      have hn1 : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
      rw [hn1, zpow_natCast]
    rw [hpow, ← hmain]
    calc
      (B (2 * m) n : ℚ) = ((-1 : ℚ) ^ (n - 1) * (-1 : ℚ) ^ (n - 1)) * (B (2 * m) n : ℚ) := by
        rw [neg_one_pow_sq, one_mul]
      _ = (-1 : ℚ) ^ (n - 1) / 2 * ((-1 : ℚ) ^ (n - 1) * (2 * (B (2 * m) n : ℚ))) := by ring

/-- Vanishing of alternating even-power binomial moments $B_{2m}(n) = 0$ whenever
$0 < m < n$. -/
theorem B_two_mul_eq_zero_of_lt {m n : ℕ} (hm : 0 < m) (hn : m < n) : B (2 * m) n = 0 := by
  have hq : (B (2 * m) n : ℚ) = 0 := by
    rw [B_two_mul_eq hm n]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ℓ hℓ => ?_)
    have hℓm : ℓ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    have hif : (if ℓ ≤ 2 * n then (ℓ.choose (2 * n - ℓ) : ℚ) else 0) = 0 := by
      split_ifs with h
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      · rfl
    rw [hif, mul_zero, zero_mul]
  exact Int.cast_eq_zero.mp hq

/-! ### Odd-power binomial moments (`B_{1+2m}(n)`) -/

/-- Odd-power moment expansion for all $m, n \in \mathbb{N}$:
$$B_{1+2m}(n) = \sum_{\ell=0}^m (-1)^\ell \langle 2n \rangle_{2\ell}
\binom{2n - 2\ell - 2}{n - \ell - 1} \sigma_{m,\ell}(n),$$
where terms with $\ell \ge n$ vanish. -/
theorem B_one_add_two_mul_eq (m n : ℕ) :
    (B (1 + 2 * m) n : ℚ) =
      ∑ ℓ ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
          (if ℓ < n then ((2 * n - 2 * ℓ - 2).choose (n - ℓ - 1) : ℚ) else 0) *
          sigma m ℓ (n : ℚ) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [B_zero_right]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hinner : ∀ ℓ,
        ∑ k ∈ Finset.Icc 1 n,
            (-1 : ℚ) ^ (k - 1) * ((2 * n).choose (n - k) : ℚ) * (k : ℚ) *
              ((descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
                (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ))) =
          (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
            if ℓ < n then ((2 * n - 2 * ℓ - 2).choose (n - ℓ - 1) : ℚ) else 0 := by
      intro ℓ
      by_cases hℓn : ℓ < n
      · rw [ite_eq_left hℓn]
        have hsub : Finset.Icc 1 (n - ℓ) ⊆ Finset.Icc 1 n :=
          Finset.Icc_subset_Icc_right (by omega)
        have hred :
            ∑ k ∈ Finset.Icc 1 n,
                (-1 : ℚ) ^ (k - 1) * ((2 * n).choose (n - k) : ℚ) * (k : ℚ) *
                  ((descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
                    (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ))) =
              ∑ k ∈ Finset.Icc 1 (n - ℓ),
                (-1 : ℚ) ^ (k - 1) * ((2 * n).choose (n - k) : ℚ) * (k : ℚ) *
                  ((descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
                    (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ))) := by
          rw [← Finset.sum_subset hsub]
          intro k hk hkn
          rw [Finset.mem_Icc] at hk hkn
          have hnk : n - k < ℓ := by omega
          rw [show (n : ℚ) - (k : ℚ) = ((n - k : ℕ) : ℚ) by
              rw [Nat.cast_sub hk.2],
            descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr hnk,
            Nat.cast_zero, mul_zero, mul_zero]
        rw [hred]
        have hterm : ∀ k ∈ Finset.Icc 1 (n - ℓ),
            (-1 : ℚ) ^ (k - 1) * ((2 * n).choose (n - k) : ℚ) * (k : ℚ) *
                ((descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
                  (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ))) =
              (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
                ((-1 : ℚ) ^ (k - 1) *
                  ((2 * (n - ℓ)).choose (n - ℓ - k) : ℚ) * (k : ℚ) ^ 1) := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          have hch := choose_two_mul_mul_descPochhammer_eq (R := ℚ) (show k + ℓ ≤ n by omega)
          rw [show 2 * n - 2 * ℓ = 2 * (n - ℓ) by omega] at hch
          calc
            (-1 : ℚ) ^ (k - 1) * ((2 * n).choose (n - k) : ℚ) * (k : ℚ) *
                ((descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
                  (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ)))
              = (-1 : ℚ) ^ (k - 1) * (k : ℚ) *
                  (((2 * n).choose (n - k) : ℚ) *
                    (descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
                    (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ))) := by ring
            _ = (-1 : ℚ) ^ (k - 1) * (k : ℚ) *
                  ((descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
                    ((2 * (n - ℓ)).choose (n - ℓ - k) : ℚ)) := by rw [hch]
            _ = (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
                  ((-1 : ℚ) ^ (k - 1) *
                    ((2 * (n - ℓ)).choose (n - ℓ - k) : ℚ) * (k : ℚ) ^ 1) := by
              rw [pow_one]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← B_cast_rat,
          B_one_eq_choose (show 0 < n - ℓ by omega),
          show 2 * (n - ℓ) - 2 = 2 * n - 2 * ℓ - 2 by omega]
        norm_cast
      · rw [ite_eq_right hℓn, mul_zero]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        have hnk : n - k < ℓ := by omega
        rw [show (n : ℚ) - (k : ℚ) = ((n - k : ℕ) : ℚ) by
            rw [Nat.cast_sub hk.2],
          descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr hnk,
          Nat.cast_zero, mul_zero, mul_zero]
    calc
      (B (1 + 2 * m) n : ℚ)
        = ∑ k ∈ Finset.Icc 1 n,
            ∑ ℓ ∈ Finset.range (m + 1),
              (-1 : ℚ) ^ ℓ * sigma m ℓ (n : ℚ) *
                ((-1 : ℚ) ^ (k - 1) * ((2 * n).choose (n - k) : ℚ) * (k : ℚ) *
                  ((descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
                    (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ)))) := by
          rw [B_cast_rat]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_add, pow_one, eq_sum_descPochhammer_sigma_nat m n (k : ℚ), ← mul_assoc,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          ring
      _ = ∑ ℓ ∈ Finset.range (m + 1),
            (-1 : ℚ) ^ ℓ * sigma m ℓ (n : ℚ) *
              ∑ k ∈ Finset.Icc 1 n,
                (-1 : ℚ) ^ (k - 1) * ((2 * n).choose (n - k) : ℚ) * (k : ℚ) *
                  ((descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
                    (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ => (Finset.mul_sum _ _ _).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [hinner ℓ]
          ring

private theorem descPochhammer_two_mul_choose_eq (n ℓ : ℕ) :
    (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
        (if ℓ < n then ((2 * n - 2 * ℓ - 2).choose (n - ℓ - 1) : ℚ) else 0) =
      ((2 * n).choose n : ℚ) *
        ((descPochhammer ℚ ℓ).eval (n : ℚ) * (descPochhammer ℚ (ℓ + 1)).eval (n : ℚ)) /
        (2 * (2 * (n : ℚ) - (2 * (ℓ : ℚ) + 1))) := by
  have hden : 2 * (2 * (n : ℚ) - (2 * (ℓ : ℚ) + 1)) ≠ 0 :=
    mul_ne_zero (by norm_num) (two_mul_sub_odd_ne_zero n ℓ)
  rw [eq_div_iff hden]
  by_cases hℓn : ℓ < n
  · rw [ite_eq_left hℓn]
    have hnat := nat_descFactorial_two_mul_choose_central hℓn
    have hq := congrArg (Nat.cast : ℕ → ℚ) hnat
    push_cast [show 2 * ℓ ≤ 2 * n by omega, show 1 ≤ 2 * n - 2 * ℓ by omega] at hq
    have hdp1 : (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) =
        (((2 * n).descFactorial (2 * ℓ) : ℕ) : ℚ) := by
      rw [show 2 * (n : ℚ) = ((2 * n : ℕ) : ℚ) by push_cast; rfl,
        descPochhammer_eval_eq_descFactorial]
    have hdp2 : (descPochhammer ℚ ℓ).eval (n : ℚ) = ((n.descFactorial ℓ : ℕ) : ℚ) :=
      descPochhammer_eval_eq_descFactorial ℚ n ℓ
    have hdp3 : (descPochhammer ℚ (ℓ + 1)).eval (n : ℚ) =
        ((n.descFactorial (ℓ + 1) : ℕ) : ℚ) :=
      descPochhammer_eval_eq_descFactorial ℚ n (ℓ + 1)
    rw [hdp1, hdp2, hdp3]
    linear_combination hq
  · rw [ite_eq_right hℓn, mul_zero, zero_mul]
    symm
    have hlt : n < ℓ + 1 := by omega
    have hdp : (descPochhammer ℚ (ℓ + 1)).eval (n : ℚ) =
        ((n.descFactorial (ℓ + 1) : ℕ) : ℚ) :=
      descPochhammer_eval_eq_descFactorial ℚ n (ℓ + 1)
    rw [hdp, Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, mul_zero, mul_zero]

/-- Central-binomial reformulation of $B_{1+2m}(n)$ valid for all $m, n \in \mathbb{N}$:
$$B_{1+2m}(n) = \binom{2n}{n} \sum_{\ell=0}^m (-1)^\ell
\frac{\langle n \rangle_\ell \langle n \rangle_{\ell+1}}{2(2n - 2\ell - 1)} \sigma_{m,\ell}(n).$$ -/
theorem B_one_add_two_mul_eq_central (m n : ℕ) :
    (B (1 + 2 * m) n : ℚ) =
      ((2 * n).choose n : ℚ) *
        ∑ ℓ ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ ℓ *
            ((descPochhammer ℚ ℓ).eval (n : ℚ) *
              (descPochhammer ℚ (ℓ + 1)).eval (n : ℚ)) /
            (2 * (2 * (n : ℚ) - (2 * (ℓ : ℚ) + 1))) *
            sigma m ℓ (n : ℚ) := by
  rw [B_one_add_two_mul_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h := descPochhammer_two_mul_choose_eq n ℓ
  calc
    (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
        (if ℓ < n then ((2 * n - 2 * ℓ - 2).choose (n - ℓ - 1) : ℚ) else 0) * sigma m ℓ (n : ℚ)
      = (-1 : ℚ) ^ ℓ * sigma m ℓ (n : ℚ) *
          ((descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
            if ℓ < n then ((2 * n - 2 * ℓ - 2).choose (n - ℓ - 1) : ℚ) else 0) := by ring
    _ = (-1 : ℚ) ^ ℓ * sigma m ℓ (n : ℚ) *
          (((2 * n).choose n : ℚ) *
            ((descPochhammer ℚ ℓ).eval (n : ℚ) * (descPochhammer ℚ (ℓ + 1)).eval (n : ℚ)) /
            (2 * (2 * (n : ℚ) - (2 * (ℓ : ℚ) + 1)))) := by rw [h]
    _ = _ := by ring

/-! ### Explicit small-index odd moments (`B_1`, `B_3`, `B_5`, `B_7`, `B_9`) -/

private theorem sigma_two_one {R : Type*} [CommRing R] (y : R) :
    sigma 2 1 y = y ^ 2 + (y - 1) ^ 2 := by
  have h := sigma_recurrence 1 0 y
  rw [sigma_zero_right, sigma_self, Nat.cast_one, mul_one, mul_one] at h
  exact h

private theorem sigma_three_two {R : Type*} [CommRing R] (y : R) :
    sigma 3 2 y = y ^ 2 + (y - 1) ^ 2 + (y - 2) ^ 2 := by
  have h := sigma_recurrence 2 1 y
  rw [sigma_two_one, sigma_self, mul_one] at h
  push_cast at h
  rw [h]

private theorem sigma_three_one {R : Type*} [CommRing R] (y : R) :
    sigma 3 1 y = y ^ 4 + (y - 1) ^ 2 * (y ^ 2 + (y - 1) ^ 2) := by
  have h := sigma_recurrence 2 0 y
  rw [sigma_zero_right, sigma_two_one, Nat.cast_one] at h
  simpa using h

private theorem sigma_four_three {R : Type*} [CommRing R] (y : R) :
    sigma 4 3 y = y ^ 2 + (y - 1) ^ 2 + (y - 2) ^ 2 + (y - 3) ^ 2 := by
  have h := sigma_recurrence 3 2 y
  rw [sigma_three_two, sigma_self, mul_one] at h
  push_cast at h
  rw [h]

private theorem sigma_four_two {R : Type*} [CommRing R] (y : R) :
    sigma 4 2 y =
      y ^ 4 + (y - 1) ^ 2 * (y ^ 2 + (y - 1) ^ 2) +
        (y - 2) ^ 2 * (y ^ 2 + (y - 1) ^ 2 + (y - 2) ^ 2) := by
  have h := sigma_recurrence 3 1 y
  rw [sigma_three_one, sigma_three_two, Nat.cast_two] at h
  exact h

private theorem sigma_four_one {R : Type*} [CommRing R] (y : R) :
    sigma 4 1 y =
      y ^ 6 + (y - 1) ^ 2 * (y ^ 4 + (y - 1) ^ 2 * (y ^ 2 + (y - 1) ^ 2)) := by
  have h := sigma_recurrence 3 0 y
  rw [sigma_zero_right, sigma_three_one, Nat.cast_one] at h
  simpa using h

private theorem descPochhammer_eval_two (x : ℚ) :
    (descPochhammer ℚ 2).eval x = x * (x - 1) := by
  rw [descPochhammer_succ_eval, descPochhammer_one, Polynomial.eval_X]
  ring

private theorem descPochhammer_eval_three (x : ℚ) :
    (descPochhammer ℚ 3).eval x = x * (x - 1) * (x - 2) := by
  rw [descPochhammer_succ_eval, descPochhammer_eval_two]
  push_cast; ring

private theorem descPochhammer_eval_four (x : ℚ) :
    (descPochhammer ℚ 4).eval x = x * (x - 1) * (x - 2) * (x - 3) := by
  rw [descPochhammer_succ_eval, descPochhammer_eval_three]
  push_cast; ring

private theorem descPochhammer_eval_five (x : ℚ) :
    (descPochhammer ℚ 5).eval x = x * (x - 1) * (x - 2) * (x - 3) * (x - 4) := by
  rw [descPochhammer_succ_eval, descPochhammer_eval_four]
  push_cast; ring

private theorem d_sub_one_ne (n : ℕ) : 2 * (n : ℚ) - 1 ≠ 0 := by
  simpa using rat_two_mul_sub_ne_zero n (c := 1) (by omega)

private theorem d_sub_three_ne (n : ℕ) : 2 * (n : ℚ) - 3 ≠ 0 := by
  simpa using rat_two_mul_sub_ne_zero n (c := 3) (by omega)

private theorem d_sub_five_ne (n : ℕ) : 2 * (n : ℚ) - 5 ≠ 0 := by
  simpa using rat_two_mul_sub_ne_zero n (c := 5) (by omega)

private theorem d_sub_seven_ne (n : ℕ) : 2 * (n : ℚ) - 7 ≠ 0 := by
  simpa using rat_two_mul_sub_ne_zero n (c := 7) (by omega)

private theorem d_sub_nine_ne (n : ℕ) : 2 * (n : ℚ) - 9 ≠ 0 := by
  simpa using rat_two_mul_sub_ne_zero n (c := 9) (by omega)

private theorem rat_odd_poly_three (x d1 d3 : ℚ)
    (hd1 : d1 = 2 * x - 1) (hd3 : d3 = 2 * x - 3) (h1 : d1 ≠ 0) (h3 : d3 ≠ 0) :
    x / (2 * d1) * x ^ 2 + -(x * (x * (x - 1))) / (2 * d3) =
      -(x ^ 2) / (2 * d1 * d3) := by
  field_simp; rw [hd1, hd3]; ring

private theorem rat_odd_poly_five (x d1 d3 d5 : ℚ)
    (hd1 : d1 = 2 * x - 1) (hd3 : d3 = 2 * x - 3) (hd5 : d5 = 2 * x - 5)
    (h1 : d1 ≠ 0) (h3 : d3 ≠ 0) (h5 : d5 ≠ 0) :
    x / (2 * d1) * x ^ 4 + -(x * (x * (x - 1))) / (2 * d3) * (x ^ 2 + (x - 1) ^ 2) +
        x * (x - 1) * (x * (x - 1) * (x - 2)) / (2 * d5) =
      x ^ 2 * (4 * x - 1) / (2 * d1 * d3 * d5) := by
  field_simp; rw [hd1, hd3, hd5]; ring

private theorem rat_odd_poly_seven (x d1 d3 d5 d7 : ℚ)
    (hd1 : d1 = 2 * x - 1) (hd3 : d3 = 2 * x - 3) (hd5 : d5 = 2 * x - 5)
    (hd7 : d7 = 2 * x - 7) (h1 : d1 ≠ 0) (h3 : d3 ≠ 0) (h5 : d5 ≠ 0) (h7 : d7 ≠ 0) :
    x / (2 * d1) * x ^ 6 +
        -(x * (x * (x - 1))) / (2 * d3) * (x ^ 4 + (x - 1) ^ 2 * (x ^ 2 + (x - 1) ^ 2)) +
        x * (x - 1) * (x * (x - 1) * (x - 2)) / (2 * d5) *
          (x ^ 2 + (x - 1) ^ 2 + (x - 2) ^ 2) +
        -(x * (x - 1) * (x - 2) * (x * (x - 1) * (x - 2) * (x - 3))) / (2 * d7) =
      -(x ^ 2) * (34 * x ^ 2 - 24 * x + 5) / (2 * d1 * d3 * d5 * d7) := by
  field_simp; rw [hd1, hd3, hd5, hd7]; ring

private theorem rat_odd_poly_nine (x d1 d3 d5 d7 d9 : ℚ)
    (hd1 : d1 = 2 * x - 1) (hd3 : d3 = 2 * x - 3) (hd5 : d5 = 2 * x - 5)
    (hd7 : d7 = 2 * x - 7) (hd9 : d9 = 2 * x - 9)
    (h1 : d1 ≠ 0) (h3 : d3 ≠ 0) (h5 : d5 ≠ 0) (h7 : d7 ≠ 0) (h9 : d9 ≠ 0) :
    x / (2 * d1) * x ^ 8 +
        -(x * (x * (x - 1))) / (2 * d3) *
          (x ^ 6 + (x - 1) ^ 2 * (x ^ 4 + (x - 1) ^ 2 * (x ^ 2 + (x - 1) ^ 2))) +
        x * (x - 1) * (x * (x - 1) * (x - 2)) / (2 * d5) *
          (x ^ 4 + (x - 1) ^ 2 * (x ^ 2 + (x - 1) ^ 2) +
            (x - 2) ^ 2 * (x ^ 2 + (x - 1) ^ 2 + (x - 2) ^ 2)) +
        -(x * (x - 1) * (x - 2) * (x * (x - 1) * (x - 2) * (x - 3))) / (2 * d7) *
          (x ^ 2 + (x - 1) ^ 2 + (x - 2) ^ 2 + (x - 3) ^ 2) +
        x * (x - 1) * (x - 2) * (x - 3) *
          (x * (x - 1) * (x - 2) * (x - 3) * (x - 4)) / (2 * d9) =
      x ^ 2 * (496 * x ^ 3 - 672 * x ^ 2 + 344 * x - 63) / (2 * d1 * d3 * d5 * d7 * d9) := by
  field_simp; rw [hd1, hd3, hd5, hd7, hd9]; ring

/-- Explicit closed form for $B_1(n)$ valid for all $n \in \mathbb{N}$:
$$B_1(n) = \binom{2n}{n} \frac{n}{2(2n - 1)}.$$ -/
theorem B_one_formula (n : ℕ) :
    (B 1 n : ℚ) = ((2 * n).choose n : ℚ) * (n : ℚ) / (2 * (2 * (n : ℚ) - 1)) :=
  B_one_eq n

/-- Explicit closed form for $B_3(n)$ valid for all $n \in \mathbb{N}$:
$$B_3(n) = \binom{2n}{n} \frac{-n^2}{2(2n - 1)(2n - 3)}.$$ -/
theorem B_three_formula (n : ℕ) :
    (B 3 n : ℚ) =
      ((2 * n).choose n : ℚ) * (-(n : ℚ) ^ 2) /
        (2 * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3)) := by
  have h := B_one_add_two_mul_eq_central 1 n
  rw [show 1 + 2 * 1 = 3 by rfl] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceAdd,
    pow_zero, pow_one, descPochhammer_zero, descPochhammer_one, Polynomial.eval_one,
    Polynomial.eval_X, sigma_zero_right, sigma_self, descPochhammer_eval_two] at h
  push_cast at h
  norm_num at h
  rw [h, rat_odd_poly_three (n : ℚ) _ _ rfl rfl (d_sub_one_ne n) (d_sub_three_ne n)]
  ring

/-- Explicit closed form for $B_5(n)$ valid for all $n \in \mathbb{N}$:
$$B_5(n) = \binom{2n}{n} \frac{n^2 (4n - 1)}{2(2n - 1)(2n - 3)(2n - 5)}.$$ -/
theorem B_five_formula (n : ℕ) :
    (B 5 n : ℚ) =
      ((2 * n).choose n : ℚ) * ((n : ℚ) ^ 2 * (4 * (n : ℚ) - 1)) /
        (2 * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5)) := by
  have h := B_one_add_two_mul_eq_central 2 n
  rw [show 1 + 2 * 2 = 5 by rfl] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceAdd,
    pow_zero, pow_one, descPochhammer_zero, descPochhammer_one, Polynomial.eval_one,
    Polynomial.eval_X, sigma_zero_right, sigma_two_one, sigma_self, descPochhammer_eval_two,
    descPochhammer_eval_three] at h
  push_cast at h
  norm_num at h
  rw [h, rat_odd_poly_five (n : ℚ) _ _ _ rfl rfl rfl
    (d_sub_one_ne n) (d_sub_three_ne n) (d_sub_five_ne n)]
  ring

/-- Explicit closed form for $B_7(n)$ valid for all $n \in \mathbb{N}$:
$$B_7(n) = \binom{2n}{n} \frac{-n^2 (34n^2 - 24n + 5)}{2(2n - 1)(2n - 3)(2n - 5)(2n - 7)}.$$ -/
theorem B_seven_formula (n : ℕ) :
    (B 7 n : ℚ) =
      ((2 * n).choose n : ℚ) * (-(n : ℚ) ^ 2 * (34 * (n : ℚ) ^ 2 - 24 * (n : ℚ) + 5)) /
        (2 * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) *
          (2 * (n : ℚ) - 7)) := by
  have h := B_one_add_two_mul_eq_central 3 n
  rw [show 1 + 2 * 3 = 7 by rfl] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceAdd,
    pow_zero, pow_one, descPochhammer_zero, descPochhammer_one, Polynomial.eval_one,
    Polynomial.eval_X, sigma_zero_right, sigma_three_one, sigma_three_two, sigma_self,
    descPochhammer_eval_two, descPochhammer_eval_three, descPochhammer_eval_four] at h
  push_cast at h
  norm_num at h
  rw [h, rat_odd_poly_seven (n : ℚ) _ _ _ _ rfl rfl rfl rfl
    (d_sub_one_ne n) (d_sub_three_ne n) (d_sub_five_ne n) (d_sub_seven_ne n)]
  ring

/-- Explicit closed form for $B_9(n)$ valid for all $n \in \mathbb{N}$:
$$B_9(n) = \binom{2n}{n}
\frac{n^2 (496n^3 - 672n^2 + 344n - 63)}{2(2n - 1)(2n - 3)(2n - 5)(2n - 7)(2n - 9)}.$$ -/
theorem B_nine_formula (n : ℕ) :
    (B 9 n : ℚ) =
      ((2 * n).choose n : ℚ) *
          ((n : ℚ) ^ 2 * (496 * (n : ℚ) ^ 3 - 672 * (n : ℚ) ^ 2 + 344 * (n : ℚ) - 63)) /
        (2 * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) *
          (2 * (n : ℚ) - 7) * (2 * (n : ℚ) - 9)) := by
  have h := B_one_add_two_mul_eq_central 4 n
  rw [show 1 + 2 * 4 = 9 by rfl] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceAdd,
    pow_zero, pow_one, descPochhammer_zero, descPochhammer_one, Polynomial.eval_one,
    Polynomial.eval_X, sigma_zero_right, sigma_four_one, sigma_four_two, sigma_four_three,
    sigma_self, descPochhammer_eval_two, descPochhammer_eval_three, descPochhammer_eval_four,
    descPochhammer_eval_five] at h
  push_cast at h
  norm_num at h
  rw [h, rat_odd_poly_nine (n : ℚ) _ _ _ _ _ rfl rfl rfl rfl rfl
    (d_sub_one_ne n) (d_sub_three_ne n) (d_sub_five_ne n) (d_sub_seven_ne n) (d_sub_nine_ne n)]
  ring

end Papers.arxiv_2603_25913
