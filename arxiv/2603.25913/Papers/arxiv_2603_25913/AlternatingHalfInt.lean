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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Half-Integer Binomial Moments

This module formalizes Section 4 of Marta Na Chen and Wenchang Chu, *Summation Formulae for
Binomial Moments* (`arXiv:2603.25913v1`), under standard Lean axioms.

For nonnegative integers $m, n \in \mathbb{N}$, the alternating half-integer binomial moment is
$$C_m(n) := \sum_{k=1}^n (-1)^{k-1} \begin{bmatrix} 2n \\ n - k \end{bmatrix} k^m,$$
where $\left[\begin{smallmatrix} 2n \\ n - k \end{smallmatrix}\right]$ denotes the half-integer
binomial coefficient `halfBinom (2 * n) (n - k)`. After establishing the warmup evaluations for
$C_0(n)$, $C_1(n)$ ($n > 1$), and $C_2(n)$, we prove the vanishing identity
$\Lambda(m, n) = 0$ for all $m > 0$ and $n \in \mathbb{N}$ via telescoping formal geometric power
series, and deduce the general closed-form expansions for even moments $C_{2m}(n)$ ($m > 0$) and
odd moments $C_{1+2m}(n)$ ($n > m + 1$), together with the ten explicit evaluations for
$m \in \{1, \dots, 10\}$.

## Main declarations

* `Papers.arxiv_2603_25913.C`: alternating half-integer moment $C_m(n)$, with `C_def` and
  `C_zero_right`.
* `Papers.arxiv_2603_25913.C_zero_eq`, `Papers.arxiv_2603_25913.C_one_eq`,
  `Papers.arxiv_2603_25913.C_two_eq`: initial evaluations for $m = 0, 1, 2$.
* `Papers.arxiv_2603_25913.lambdaSum`, `Papers.arxiv_2603_25913.lambdaSum_eq_zero`,
  `Papers.arxiv_2603_25913.C_two_mul_prelim`: preliminary expansion of $C_{2m}(n)$ and
  vanishing of $\Lambda(m, n)$ for $m > 0$.
* `Papers.arxiv_2603_25913.C_two_mul_eq`, `Papers.arxiv_2603_25913.C_two_mul_eq_alt`:
  both closed-form expressions for $C_{2m}(n)$ when $m > 0$.
* `Papers.arxiv_2603_25913.C_two_formula`, `Papers.arxiv_2603_25913.C_four_formula`,
  `Papers.arxiv_2603_25913.C_six_formula`, `Papers.arxiv_2603_25913.C_eight_formula`,
  `Papers.arxiv_2603_25913.C_ten_formula`: explicit even moments for $2m \in \{2, 4, 6, 8, 10\}$.
* `Papers.arxiv_2603_25913.C_one_add_two_mul_eq`,
  `Papers.arxiv_2603_25913.C_one_add_two_mul_eq_alt`: both closed-form expressions for
  $C_{1+2m}(n)$ when $m + 1 < n$.
* `Papers.arxiv_2603_25913.C_one_formula`, `Papers.arxiv_2603_25913.C_three_formula`,
  `Papers.arxiv_2603_25913.C_five_formula`, `Papers.arxiv_2603_25913.C_seven_formula`,
  `Papers.arxiv_2603_25913.C_nine_formula`: explicit odd moments for
  $1 + 2m \in \{1, 3, 5, 7, 9\}$.

## Source correspondence

* Section 4 (`Binomial_2n,n-k_=TG.tex`, lines 720–754): `C`, `C_zero_eq`, `C_one_eq`, `C_two_eq`.
* Section 4.1 (`Binomial_2n,n-k_=TG.tex`, lines 773–820): `C_two_mul_prelim`, `lambdaSum`, and
  `lambdaSum_eq_zero`.
* Section 4.1, Theorem 10 (`Binomial_2n,n-k_=TG.tex`, lines 822–826): `C_two_mul_eq` and
  `C_two_mul_eq_alt`.
* Section 4.1, Corollary 11 (`Binomial_2n,n-k_=TG.tex`, lines 836–847): `C_two_formula`,
  `C_four_formula`, `C_six_formula`, `C_eight_formula`, `C_ten_formula`.
* Section 4.2, Theorem 12 (`Binomial_2n,n-k_=TG.tex`, lines 880–889): `C_one_add_two_mul_eq` and
  `C_one_add_two_mul_eq_alt`.
* Section 4.2, Corollary 13 (`Binomial_2n,n-k_=TG.tex`, lines 895–912): `C_one_formula`,
  `C_three_formula`, `C_five_formula`, `C_seven_formula`, `C_nine_formula`.
-/

public section

namespace Papers.arxiv_2603_25913

noncomputable section

open Finset Polynomial

/-! ### Alternating half-integer moment `C` and basic properties -/

/-- The alternating half-integer binomial moment
$$C_m(n) := \sum_{k=1}^n (-1)^{k-1} \begin{bmatrix} 2n \\ n - k \end{bmatrix} k^m.$$ -/
@[expose] def C (m n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k - 1) * halfBinom (2 * n) (n - k) * (k : ℚ) ^ m

/-- Defining formula for `C`. -/
theorem C_def (m n : ℕ) :
    C m n =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k - 1) * halfBinom (2 * n) (n - k) * (k : ℚ) ^ m :=
  rfl

/-- At $n = 0$, the alternating half-integer moment $C_m(0)$ vanishes. -/
@[simp, grind =]
theorem C_zero_right (m : ℕ) : C m 0 = 0 := by
  simp [C]

/-- At $n = 1$, the alternating half-integer moment $C_m(1)$ equals $1$. -/
@[simp, grind =]
theorem C_one_right (m : ℕ) : C m 1 = 1 := by
  simp [C]

/-! ### Nonvanishing denominators and telescoping summation helpers -/

private theorem two_mul_sub_two_mul_sub_one_ne_zero (n ℓ : ℕ) :
    2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1 ≠ 0 := by
  intro h
  have hq : ((2 * (n : ℤ) - 2 * (ℓ : ℤ) - 1 : ℤ) : ℚ) = 0 := by push_cast; linarith
  have hz : 2 * (n : ℤ) - 2 * (ℓ : ℤ) - 1 = 0 := Int.cast_eq_zero.mp hq
  omega

private theorem two_mul_sub_nat_odd_ne_zero (n k : ℕ) (hk : k % 2 = 1) :
    2 * (n : ℚ) - (k : ℚ) ≠ 0 := by
  intro h
  have hq : ((2 * (n : ℤ) - (k : ℤ) : ℤ) : ℚ) = 0 := by push_cast; linarith
  have hz : 2 * (n : ℤ) - (k : ℤ) = 0 := Int.cast_eq_zero.mp hq
  omega

private theorem two_mul_sub_nat_odd_eq_zero_false (n k : ℕ) (hk : k % 2 = 1) :
    2 * (n : ℚ) - (k : ℚ) = 0 → False :=
  two_mul_sub_nat_odd_ne_zero n k hk

private theorem sub_nat_ne_zero_of_lt {n k : ℕ} (h : k < n) : (n : ℚ) - (k : ℚ) ≠ 0 := by
  have hq : (k : ℚ) < (n : ℚ) := by exact_mod_cast h
  linarith

private theorem sub_nat_eq_zero_false_of_lt {n k : ℕ} (h : k < n) :
    (n : ℚ) - (k : ℚ) = 0 → False :=
  sub_nat_ne_zero_of_lt h

private theorem sub_sub_one_ne_zero_of_lt {n ℓ : ℕ} (h : ℓ + 1 < n) :
    (n : ℚ) - (ℓ : ℚ) - 1 ≠ 0 := by
  have hq : ((ℓ : ℚ) + 1) < (n : ℚ) := by exact_mod_cast h
  linarith

private theorem halfAsc_sub_two_step (z : ℤ) :
    halfAsc z = ((z : ℚ) - 1 / 2) * ((z : ℚ) - 3 / 2) * halfAsc (z - 2) := by
  have h1 := halfAsc_add_one (z - 1)
  have h2 := halfAsc_add_one (z - 2)
  rw [show z - 1 + 1 = z by omega] at h1
  rw [show z - 2 + 1 = z - 1 by omega] at h2
  rw [h1, h2]
  push_cast
  ring

private theorem halfBinom_two_mul_neg_one (n : ℕ) :
    halfBinom (2 * (n : ℤ)) (-1) = -1 / (4 * (n : ℚ) + 1) := by
  have hsub := halfBinom_sub_neg (2 * (n : ℤ) + 1) 1
  rw [show 2 * (n : ℤ) + 1 - 1 = 2 * (n : ℤ) by ring, zpow_one] at hsub
  have h2n1 : halfBinom (2 * (n : ℤ) + 1) 1 = 4 * (n : ℚ) + 1 := by
    rw [halfBinom_def, show 2 * (n : ℤ) + 1 - 1 = 2 * (n : ℤ) by ring, halfAsc_add_one,
      halfAsc_one]
    have hne : halfAsc (2 * (n : ℤ)) ≠ 0 := halfAsc_ne_zero _
    push_cast
    field_simp
    ring
  rw [hsub, h2n1]
  ring

private theorem sum_Icc_alternating_add_shift (f : ℤ → ℚ) (a : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k - 1) * (f (a - (k : ℤ)) + f (a - (k : ℤ) - 1))) =
      f (a - 1) - (-1 : ℚ) ^ n * f (a - (n : ℤ) - 1) := by
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by ext x; simp
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, add_comm 1]
  let g : ℕ → ℚ := fun j => (-1 : ℚ) ^ j * f (a - ((j + 1 : ℕ) : ℤ))
  have hterm : ∀ j ∈ Finset.range n,
      (-1 : ℚ) ^ j * (f (a - ((j + 1 : ℕ) : ℤ)) + f (a - ((j + 1 : ℕ) : ℤ) - 1)) =
        g j - g (j + 1) := by
    intro j _
    simp only [g, pow_succ, Nat.cast_add, Nat.cast_one]
    rw [show a - ((j : ℤ) + 1) - 1 = a - ((j : ℤ) + 1 + 1) by ring]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' g n]
  simp only [g, pow_zero, one_mul, Nat.cast_zero, zero_add, Nat.cast_one, Nat.cast_add]
  rw [show a - ((n : ℤ) + 1) = a - (n : ℤ) - 1 by ring]

private theorem sum_Icc_alternating_sub_shift2 (f : ℤ → ℚ) (a : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k - 1) * (f (a - (k : ℤ)) - f (a - (k : ℤ) - 2))) =
      f (a - 1) - f (a - 2) - (-1 : ℚ) ^ n * f (a - (n : ℤ) - 1) +
        (-1 : ℚ) ^ n * f (a - (n : ℤ) - 2) := by
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by ext x; simp
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, add_comm 1]
  let g : ℕ → ℚ := fun j => (-1 : ℚ) ^ j * f (a - ((j + 1 : ℕ) : ℤ))
  have hterm : ∀ j ∈ Finset.range n,
      (-1 : ℚ) ^ j * (f (a - ((j + 1 : ℕ) : ℤ)) - f (a - ((j + 1 : ℕ) : ℤ) - 2)) =
        (g j - g (j + 1)) + (g (j + 1) - g (j + 2)) := by
    intro j _
    simp only [g, pow_add, pow_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [show a - ((j : ℤ) + 1) - 2 = a - ((j : ℤ) + 2 + 1) by ring]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_range_sub' g n,
    Finset.sum_range_sub' (fun j => g (j + 1)) n]
  simp only [g, pow_zero, one_mul, Nat.cast_zero, zero_add, Nat.cast_one, Nat.cast_add,
    pow_add, pow_one, neg_one_mul]
  rw [show a - ((n : ℤ) + 1) = a - (n : ℤ) - 1 by ring,
    show a - ((n : ℤ) + 1 + 1) = a - (n : ℤ) - 2 by ring,
    show a - ((1 : ℤ) + 1) = a - 2 by ring]
  ring

private theorem sum_Icc_alternating_halfBinom (n ℓ : ℕ) :
    (∑ k ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ (k - 1) *
          halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ) - (k : ℤ))) =
      1 / 2 * (halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ)) -
        (-1 : ℚ) ^ n * (4 * (n : ℚ) - 2 * (ℓ : ℚ) + 1) / (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) *
          halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) (-(ℓ : ℤ) - 1)) := by
  have hden : 2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1 ≠ 0 := two_mul_sub_two_mul_sub_one_ne_zero n ℓ
  let a : ℤ := (n : ℤ) - (ℓ : ℤ)
  let m : ℤ := 2 * (n : ℤ) - 2 * (ℓ : ℤ)
  have hm_cast : (m : ℚ) = 2 * (n : ℚ) - 2 * (ℓ : ℚ) := by simp only [m]; push_cast; ring
  have ha_cast : (a : ℚ) = (n : ℚ) - (ℓ : ℚ) := by simp only [a]; push_cast; ring
  have hm1ne : (m : ℚ) - 1 ≠ 0 := by rw [hm_cast]; exact hden
  have hpas : ∀ k ∈ Finset.Icc 1 n,
      (-1 : ℚ) ^ (k - 1) * halfBinom m (a - (k : ℤ)) =
        ((m : ℚ) - 1 / 2) / ((m : ℚ) - 1) *
          ((-1 : ℚ) ^ (k - 1) * (halfBinom (m - 1) (a - (k : ℤ)) +
            halfBinom (m - 1) (a - (k : ℤ) - 1))) := by
    intro k _
    have hp := halfBinom_pascal m (a - (k : ℤ))
    have hhb : halfBinom m (a - (k : ℤ)) =
        ((m : ℚ) - 1 / 2) / ((m : ℚ) - 1) *
          (halfBinom (m - 1) (a - (k : ℤ)) + halfBinom (m - 1) (a - (k : ℤ) - 1)) := by
      rw [div_mul_eq_mul_div, eq_div_iff hm1ne]
      linarith
    rw [hhb]; ring
  rw [Finset.sum_congr rfl hpas, ← Finset.mul_sum,
    sum_Icc_alternating_add_shift (fun z => halfBinom (m - 1) z) a n]
  have hab1 := halfBinom_absorption_left m a
  have hab2 := halfBinom_absorption_right m (-(ℓ : ℤ) - 1)
  rw [show a - (n : ℤ) - 1 = -(ℓ : ℤ) - 1 by simp only [a]; omega]
  have hL : ((m : ℚ) - 1 / 2) * halfBinom (m - 1) (a - 1) =
      ((a : ℚ) - 1 / 2) * halfBinom m a := hab1.symm
  have hR : ((m : ℚ) - 1 / 2) * halfBinom (m - 1) (-(ℓ : ℤ) - 1) =
      (4 * (n : ℚ) - 2 * (ℓ : ℚ) + 1) / 2 * halfBinom m (-(ℓ : ℤ) - 1) := by
    rw [← hab2, hm_cast]; push_cast; ring
  calc
    ((m : ℚ) - 1 / 2) / ((m : ℚ) - 1) *
        (halfBinom (m - 1) (a - 1) - (-1 : ℚ) ^ n * halfBinom (m - 1) (-(ℓ : ℤ) - 1))
      = (((m : ℚ) - 1 / 2) * halfBinom (m - 1) (a - 1) -
          (-1 : ℚ) ^ n * (((m : ℚ) - 1 / 2) * halfBinom (m - 1) (-(ℓ : ℤ) - 1))) /
          ((m : ℚ) - 1) := by ring
    _ = (((a : ℚ) - 1 / 2) * halfBinom m a -
          (-1 : ℚ) ^ n * ((4 * (n : ℚ) - 2 * (ℓ : ℚ) + 1) / 2 *
            halfBinom m (-(ℓ : ℤ) - 1))) / ((m : ℚ) - 1) := by rw [hL, hR]
    _ = 1 / 2 * (halfBinom m a -
          (-1 : ℚ) ^ n * (4 * (n : ℚ) - 2 * (ℓ : ℚ) + 1) / (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) *
            halfBinom m (-(ℓ : ℤ) - 1)) := by
        rw [hm_cast, ha_cast]
        have h1 : ((n : ℚ) - (ℓ : ℚ) - 1 / 2) / (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) = 1 / 2 := by
          rw [div_eq_iff hden]; ring
        calc
          (((n : ℚ) - (ℓ : ℚ) - 1 / 2) * halfBinom m a -
              (-1 : ℚ) ^ n * ((4 * (n : ℚ) - 2 * (ℓ : ℚ) + 1) / 2 * halfBinom m (-(ℓ : ℤ) - 1))) /
              (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1)
            = ((n : ℚ) - (ℓ : ℚ) - 1 / 2) / (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) * halfBinom m a -
                1 / 2 * ((-1 : ℚ) ^ n * (4 * (n : ℚ) - 2 * (ℓ : ℚ) + 1) /
                  (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) * halfBinom m (-(ℓ : ℤ) - 1)) := by ring
          _ = 1 / 2 * (halfBinom m a -
                (-1 : ℚ) ^ n * (4 * (n : ℚ) - 2 * (ℓ : ℚ) + 1) / (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) *
                  halfBinom m (-(ℓ : ℤ) - 1)) := by rw [h1]; ring

private theorem sum_Icc_alternating_mul_halfBinom {n ℓ : ℕ} (hn : ℓ + 1 < n) :
    (∑ k ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ (k - 1) *
          halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ) - (k : ℤ)) * (k : ℚ)) =
      1 / 8 * (((2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) / ((n : ℚ) - (ℓ : ℚ) - 1)) *
          halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ)) +
        (-1 : ℚ) ^ n * ((1 + 2 * (n : ℚ)) * (1 + 2 * (ℓ : ℚ)) / ((n : ℚ) - (ℓ : ℚ) - 1)) *
          halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) (-(ℓ : ℤ))) := by
  have hden1 : (n : ℚ) - (ℓ : ℚ) - 1 ≠ 0 := sub_sub_one_ne_zero_of_lt hn
  let a : ℤ := (n : ℤ) - (ℓ : ℤ)
  let m : ℤ := 2 * (n : ℤ) - 2 * (ℓ : ℤ)
  have hm_cast : (m : ℚ) = 2 * (n : ℚ) - 2 * (ℓ : ℚ) := by simp only [m]; push_cast; ring
  have ha_cast : (a : ℚ) = (n : ℚ) - (ℓ : ℚ) := by simp only [a]; push_cast; ring
  have hm2 : (m : ℚ) - 2 = 2 * ((n : ℚ) - (ℓ : ℚ) - 1) := by rw [hm_cast]; ring
  have hm2ne : (m : ℚ) - 2 ≠ 0 := by rw [hm2]; exact mul_ne_zero (by norm_num) hden1
  have hstep : ∀ k ∈ Finset.Icc 1 n,
      (-1 : ℚ) ^ (k - 1) * halfBinom m (a - (k : ℤ)) * (k : ℚ) =
        ((m : ℚ) - 1 / 2) * ((m : ℚ) - 3 / 2) / (2 * ((m : ℚ) - 2)) *
          ((-1 : ℚ) ^ (k - 1) * (halfBinom (m - 2) (a - (k : ℤ)) -
            halfBinom (m - 2) (a - (k : ℤ) - 2))) := by
    intro k _
    have hk_eq : (k : ℚ) = ((a : ℚ) + (k : ℚ) - 1 / 2) / 2 - ((a : ℚ) - (k : ℚ) - 1 / 2) / 2 :=
      by ring
    have hr := halfBinom_absorption_right m (a - (k : ℤ))
    have hl := halfBinom_absorption_left m (a - (k : ℤ))
    rw [show (m : ℚ) - ((a - (k : ℤ) : ℤ) : ℚ) - 1 / 2 = (a : ℚ) + (k : ℚ) - 1 / 2 by
      push_cast; rw [hm_cast, ha_cast]; ring] at hr
    rw [show ((a - (k : ℤ) : ℤ) : ℚ) - 1 / 2 = (a : ℚ) - (k : ℚ) - 1 / 2 by
      push_cast; ring] at hl
    have hp1 := halfBinom_pascal (m - 1) (a - (k : ℤ))
    have hp2 := halfBinom_pascal (m - 1) (a - (k : ℤ) - 1)
    have hm11 : ((m - 1 : ℤ) : ℚ) - 1 = (m : ℚ) - 2 := by push_cast; ring
    have hm1h : ((m - 1 : ℤ) : ℚ) - 1 / 2 = (m : ℚ) - 3 / 2 := by push_cast; ring
    have hm12 : m - 1 - 1 = m - 2 := by omega
    rw [hm11, hm1h, hm12] at hp1 hp2
    rw [show a - (k : ℤ) - 1 - 1 = a - (k : ℤ) - 2 by ring] at hp2
    have h1 : halfBinom m (a - (k : ℤ)) * (k : ℚ) =
        ((m : ℚ) - 1 / 2) / 2 *
          (halfBinom (m - 1) (a - (k : ℤ)) - halfBinom (m - 1) (a - (k : ℤ) - 1)) := by
      calc
        halfBinom m (a - (k : ℤ)) * (k : ℚ)
          = (((a : ℚ) + (k : ℚ) - 1 / 2) * halfBinom m (a - (k : ℤ)) -
              ((a : ℚ) - (k : ℚ) - 1 / 2) * halfBinom m (a - (k : ℤ))) / 2 := by
            rw [hk_eq]; ring
        _ = ((m : ℚ) - 1 / 2) / 2 *
              (halfBinom (m - 1) (a - (k : ℤ)) - halfBinom (m - 1) (a - (k : ℤ) - 1)) := by
            rw [hr, hl]; ring
    have h3 : halfBinom (m - 1) (a - (k : ℤ)) - halfBinom (m - 1) (a - (k : ℤ) - 1) =
        ((m : ℚ) - 3 / 2) / ((m : ℚ) - 2) *
          (halfBinom (m - 2) (a - (k : ℤ)) - halfBinom (m - 2) (a - (k : ℤ) - 2)) := by
      rw [div_mul_eq_mul_div, eq_div_iff hm2ne]
      linear_combination hp1 - hp2
    rw [mul_assoc, h1, h3]
    field_simp [hm2ne]
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum,
    sum_Icc_alternating_sub_shift2 (fun z => halfBinom (m - 2) z) a n]
  rw [show a - (n : ℤ) - 1 = -(ℓ : ℤ) - 1 by simp only [a]; omega,
    show a - (n : ℤ) - 2 = -(ℓ : ℤ) - 2 by simp only [a]; omega]
  have hfirst : ((m : ℚ) - 1 / 2) * ((m : ℚ) - 3 / 2) *
      (halfBinom (m - 2) (a - 1) - halfBinom (m - 2) (a - 2)) =
      ((a : ℚ) - 1 / 2) * halfBinom m a := by
    have ha_asc : halfAsc a = ((a : ℚ) - 1 / 2) * halfAsc (a - 1) := by
      have h := halfAsc_add_one (a - 1)
      rw [show a - 1 + 1 = a by omega] at h
      rw [h]; push_cast; ring
    have ha1_asc : halfAsc (a - 1) = ((a : ℚ) - 3 / 2) * halfAsc (a - 2) := by
      have h := halfAsc_add_one (a - 2)
      rw [show a - 2 + 1 = a - 1 by omega] at h
      rw [h]; push_cast; ring
    rw [halfBinom_def, halfBinom_def, halfBinom_def,
      show m - a = a by simp only [m, a]; omega,
      show m - 2 - (a - 1) = a - 1 by simp only [m, a]; omega,
      show m - 2 - (a - 2) = a by simp only [m, a]; omega,
      halfAsc_sub_two_step m, ha_asc, ha1_asc]
    have hne0 : halfAsc (m - 2) ≠ 0 := halfAsc_ne_zero _
    have hne1 : halfAsc (a - 2) ≠ 0 := halfAsc_ne_zero _
    have hne2 : (a : ℚ) - 1 / 2 = 0 → False := intCast_sub_half_ne_zero a
    have hne3 : (a : ℚ) - 3 / 2 = 0 → False := fun h0 =>
      intCast_sub_half_ne_zero (a - 1) (by push_cast; linarith)
    have hm1 : (m : ℚ) - 1 / 2 = 0 → False := intCast_sub_half_ne_zero m
    have hm3 : (m : ℚ) - 3 / 2 = 0 → False := fun h0 =>
      intCast_sub_half_ne_zero (m - 1) (by push_cast; linarith)
    field_simp (disch := {
      repeat (first | apply mul_ne_zero | apply pow_ne_zero)
      all_goals (first | assumption | (norm_num; done) |
        exact (ne_eq _ _).mpr (Not.intro (fun h0 => by {
          first | exact hne2 (by linarith only [h0]) | exact hne3 (by linarith only [h0]) |
            exact hm1 (by linarith only [h0]) | exact hm3 (by linarith only [h0]) }))) })
    ring
  have hsecond : ((m : ℚ) - 1 / 2) * ((m : ℚ) - 3 / 2) *
      (halfBinom (m - 2) (-(ℓ : ℤ) - 2) - halfBinom (m - 2) (-(ℓ : ℤ) - 1)) =
      ((1 + 2 * (n : ℚ)) * (1 + 2 * (ℓ : ℚ)) / 2) * halfBinom m (-(ℓ : ℤ)) := by
    have hml : halfAsc (m + (ℓ : ℤ)) =
        ((m : ℚ) + (ℓ : ℚ) - 1 / 2) * halfAsc (m + (ℓ : ℤ) - 1) := by
      have h := halfAsc_add_one (m + (ℓ : ℤ) - 1)
      rw [show m + (ℓ : ℤ) - 1 + 1 = m + (ℓ : ℤ) by omega] at h
      rw [h]; push_cast; ring
    have hl1 : halfAsc (-(ℓ : ℤ) - 1) = (-(ℓ : ℚ) - 3 / 2) * halfAsc (-(ℓ : ℤ) - 2) := by
      have h := halfAsc_add_one (-(ℓ : ℤ) - 2)
      rw [show -(ℓ : ℤ) - 2 + 1 = -(ℓ : ℤ) - 1 by omega] at h
      rw [h]; push_cast; ring
    have hl_asc := halfAsc_sub_two_step (-(ℓ : ℤ))
    push_cast at hl_asc
    rw [halfBinom_def, halfBinom_def, halfBinom_def,
      show m - -(ℓ : ℤ) = m + (ℓ : ℤ) by omega,
      show m - 2 - (-(ℓ : ℤ) - 1) = m + (ℓ : ℤ) - 1 by omega,
      show m - 2 - (-(ℓ : ℤ) - 2) = m + (ℓ : ℤ) by omega,
      halfAsc_sub_two_step m, hl_asc, hl1, hml, hm_cast]
    have hne0 : halfAsc (m - 2) ≠ 0 := halfAsc_ne_zero _
    have hne1 : halfAsc (-(ℓ : ℤ) - 2) ≠ 0 := halfAsc_ne_zero _
    have hne2 : halfAsc (m + (ℓ : ℤ) - 1) ≠ 0 := halfAsc_ne_zero _
    have hne3 : -(ℓ : ℚ) - 1 / 2 = 0 → False := by
      have h := intCast_sub_half_ne_zero (-(ℓ : ℤ)); push_cast at h; exact h
    have hne4 : -(ℓ : ℚ) - 3 / 2 = 0 → False := fun h0 =>
      intCast_sub_half_ne_zero (-(ℓ : ℤ) - 1) (by push_cast; linarith)
    have hne5 : 2 * (n : ℚ) - 2 * (ℓ : ℚ) + (ℓ : ℚ) - 1 / 2 = 0 → False := fun h0 =>
      intCast_sub_half_ne_zero (m + (ℓ : ℤ)) (by rw [Int.cast_add, hm_cast]; push_cast; linarith)
    have hm1 : 2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1 / 2 = 0 → False := fun h0 =>
      intCast_sub_half_ne_zero m (by rw [hm_cast]; exact h0)
    have hm3 : 2 * (n : ℚ) - 2 * (ℓ : ℚ) - 3 / 2 = 0 → False := fun h0 =>
      intCast_sub_half_ne_zero (m - 1) (by push_cast; rw [hm_cast]; linarith)
    field_simp (disch := {
      repeat (first | apply mul_ne_zero | apply pow_ne_zero)
      all_goals (first | assumption | (norm_num; done) |
        exact (ne_eq _ _).mpr (Not.intro (fun h0 => by {
          first | exact hne3 (by linarith only [h0]) | exact hne4 (by linarith only [h0]) |
            exact hne5 (by linarith only [h0]) | exact hm1 (by linarith only [h0]) |
            exact hm3 (by linarith only [h0]) }))) })
    ring
  calc
    ((m : ℚ) - 1 / 2) * ((m : ℚ) - 3 / 2) / (2 * ((m : ℚ) - 2)) *
        (halfBinom (m - 2) (a - 1) - halfBinom (m - 2) (a - 2) -
          (-1 : ℚ) ^ n * halfBinom (m - 2) (-(ℓ : ℤ) - 1) +
          (-1 : ℚ) ^ n * halfBinom (m - 2) (-(ℓ : ℤ) - 2))
      = (((m : ℚ) - 1 / 2) * ((m : ℚ) - 3 / 2) *
            (halfBinom (m - 2) (a - 1) - halfBinom (m - 2) (a - 2)) +
          (-1 : ℚ) ^ n * (((m : ℚ) - 1 / 2) * ((m : ℚ) - 3 / 2) *
            (halfBinom (m - 2) (-(ℓ : ℤ) - 2) - halfBinom (m - 2) (-(ℓ : ℤ) - 1)))) /
          (2 * ((m : ℚ) - 2)) := by ring
    _ = (((a : ℚ) - 1 / 2) * halfBinom m a +
          (-1 : ℚ) ^ n * (((1 + 2 * (n : ℚ)) * (1 + 2 * (ℓ : ℚ)) / 2) *
            halfBinom m (-(ℓ : ℤ)))) / (2 * ((m : ℚ) - 2)) := by
        rw [hfirst, hsecond]
    _ = 1 / 8 * (((2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) / ((n : ℚ) - (ℓ : ℚ) - 1)) *
            halfBinom m a +
          (-1 : ℚ) ^ n * ((1 + 2 * (n : ℚ)) * (1 + 2 * (ℓ : ℚ)) / ((n : ℚ) - (ℓ : ℚ) - 1)) *
            halfBinom m (-(ℓ : ℤ))) := by
        rw [hm2, ha_cast]
        field_simp (disch := first | norm_num | (intro h0; exact hden1 (by linarith)))
        ring

/-! ### Warmup evaluations: `C_zero_eq`, `C_one_eq`, and `C_two_eq` -/

/-- Closed form for the zeroth alternating half-integer moment:
$$C_0(n) = \frac{1}{2} \begin{bmatrix} 2n \\ n \end{bmatrix} + \frac{(-1)^n}{4n - 2}.$$ -/
theorem C_zero_eq (n : ℕ) :
    C 0 n = halfBinom (2 * n) n / 2 + (-1 : ℚ) ^ n / (4 * (n : ℚ) - 2) := by
  rw [C_def]
  simp only [pow_zero, mul_one]
  have hsum := sum_Icc_alternating_halfBinom n 0
  simp only [Nat.cast_zero, mul_zero, sub_zero, neg_zero, zero_sub] at hsum
  have hd : 2 * (n : ℚ) - 1 = 0 → False := two_mul_sub_nat_odd_eq_zero_false n 1 (by decide)
  have h4n1 : 4 * (n : ℚ) + 1 = 0 → False := by positivity
  rw [hsum, halfBinom_two_mul_neg_one]
  field_simp (disch := {
    repeat (first | apply mul_ne_zero | apply pow_ne_zero)
    all_goals (first | (norm_num; done) |
      exact (ne_eq _ _).mpr (Not.intro (fun h0 => by {
        first | exact hd (by linarith) | exact h4n1 (by linarith) }))) })
  ring

/-- Closed form for the first alternating half-integer moment when $1 < n$:
$$C_1(n) = \frac{2n - 1}{8n - 8} \begin{bmatrix} 2n \\ n \end{bmatrix}
+ (-1)^n \frac{2n + 1}{8n - 8}.$$ -/
theorem C_one_eq {n : ℕ} (hn : 1 < n) :
    C 1 n = (2 * (n : ℚ) - 1) / (8 * (n : ℚ) - 8) * halfBinom (2 * n) n +
      (-1 : ℚ) ^ n * (2 * (n : ℚ) + 1) / (8 * (n : ℚ) - 8) := by
  rw [C_def]
  simp only [pow_one]
  have hsum := sum_Icc_alternating_mul_halfBinom (n := n) (ℓ := 0) (by omega)
  simp only [Nat.cast_zero, mul_zero, sub_zero, neg_zero, halfBinom_zero_right, mul_one,
    add_zero] at hsum
  have hd : (n : ℚ) - 1 ≠ 0 := by simpa using sub_nat_ne_zero_of_lt hn
  rw [hsum]
  field_simp (disch := first | norm_num | (intro h0; exact hd (by linarith)))
  ring

/-- Closed form for the second alternating half-integer moment for all $n \in \mathbb{N}$:
$$C_2(n) = (-1)^n \frac{n(n + 1)}{2(2n - 3)}.$$ -/
theorem C_two_eq (n : ℕ) :
    C 2 n = (-1 : ℚ) ^ n * ((n : ℚ) * ((n : ℚ) + 1)) / (2 * (2 * (n : ℚ) - 3)) := by
  rw [C_def]
  have hdecomp : ∀ k ∈ Finset.Icc 1 n,
      (-1 : ℚ) ^ (k - 1) * halfBinom (2 * (n : ℤ)) ((n : ℤ) - (k : ℤ)) * (k : ℚ) ^ 2 =
        ((n : ℚ) - 1 / 2) ^ 2 *
            ((-1 : ℚ) ^ (k - 1) * halfBinom (2 * (n : ℤ)) ((n : ℤ) - (k : ℤ))) -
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
  rw [Finset.sum_congr rfl hdecomp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hs0 := sum_Icc_alternating_halfBinom n 0
  have hs1 := sum_Icc_alternating_halfBinom n 1
  simp only [Nat.cast_zero, mul_zero, sub_zero, neg_zero, zero_sub] at hs0
  simp only [Nat.cast_one, mul_one] at hs1
  rw [hs0, hs1]
  have hd2 : 2 * (n : ℚ) - 1 / 2 = 0 → False := by
    have h := intCast_sub_half_ne_zero (2 * (n : ℤ)); push_cast at h; exact h
  have hd3 : 2 * (n : ℚ) - 3 / 2 = 0 → False := fun h0 =>
    intCast_sub_half_ne_zero (2 * (n : ℤ) - 1) (by push_cast; linarith only [h0])
  have hneg2 : halfBinom (2 * (n : ℤ) - 2) (-2) =
      3 / (4 * (2 * (n : ℚ) - 1 / 2) * (2 * (n : ℚ) - 3 / 2)) := by
    have hsub := halfBinom_sub_neg (2 * (n : ℤ)) 2
    rw [show (-1 : ℚ) ^ (2 : ℤ) = 1 by norm_num, one_mul] at hsub
    have h2n2 : halfBinom (2 * (n : ℤ)) 2 =
        (2 * (n : ℚ) - 1 / 2) * (2 * (n : ℚ) - 3 / 2) / (3 / 4) := by
      rw [halfBinom_def]
      have ha2v : halfAsc (2 : ℤ) = 3 / 4 := by
        change (ascPochhammer ℚ 2).eval (1 / 2) = 3 / 4
        simp [ascPochhammer_succ_eval]; norm_num
      have hne : halfAsc (2 * (n : ℤ) - 2) ≠ 0 := halfAsc_ne_zero _
      rw [halfAsc_sub_two_step (2 * (n : ℤ)), ha2v]
      push_cast
      field_simp
    rw [hsub, h2n2]
    field_simp (disch := {
      repeat (first | apply mul_ne_zero | apply pow_ne_zero)
      all_goals (first | (norm_num; done) |
        exact (ne_eq _ _).mpr (Not.intro (fun h0 => by {
          first | exact hd2 (by linarith only [h0]) | exact hd3 (by linarith only [h0]) }))) })
  have hmid : (2 * (n : ℚ) - 1 / 2) * (2 * (n : ℚ) - 3 / 2) *
      halfBinom (2 * (n : ℤ) - 2) ((n : ℤ) - 1) =
      ((n : ℚ) - 1 / 2) ^ 2 * halfBinom (2 * (n : ℤ)) (n : ℤ) := by
    have hn1 := halfAsc_add_one ((n : ℤ) - 1)
    rw [show (n : ℤ) - 1 + 1 = (n : ℤ) by omega] at hn1
    push_cast at hn1
    rw [halfBinom_def, halfBinom_def,
      show 2 * (n : ℤ) - 2 - ((n : ℤ) - 1) = (n : ℤ) - 1 by omega,
      show 2 * (n : ℤ) - (n : ℤ) = (n : ℤ) by omega,
      halfAsc_sub_two_step (2 * (n : ℤ)), hn1]
    have hne1 : halfAsc (2 * (n : ℤ) - 2) ≠ 0 := halfAsc_ne_zero _
    have hne2 : halfAsc ((n : ℤ) - 1) ≠ 0 := halfAsc_ne_zero _
    have hne3 : (n : ℚ) - 1 / 2 = 0 → False := intCast_sub_half_ne_zero n
    push_cast
    field_simp (disch := {
      repeat (first | apply mul_ne_zero | apply pow_ne_zero)
      all_goals (first | assumption | (norm_num; done) |
        exact (ne_eq _ _).mpr (Not.intro (fun h0 => by {
          first | exact hne3 (by linarith only [h0]) | exact hd2 (by linarith only [h0]) |
            exact hd3 (by linarith only [h0]) }))) })
    ring
  rw [halfBinom_two_mul_neg_one, show (-1 : ℤ) - 1 = -2 by norm_num, hneg2]
  have hd0 : 2 * (n : ℚ) - 1 = 0 → False := two_mul_sub_nat_odd_eq_zero_false n 1 (by decide)
  have hd1 : 2 * (n : ℚ) - 3 = 0 → False := two_mul_sub_nat_odd_eq_zero_false n 3 (by decide)
  have h4n1 : 4 * (n : ℚ) + 1 = 0 → False := by positivity
  have hlhs : ((n : ℚ) - 1 / 2) ^ 2 * (1 / 2 * (halfBinom (2 * (n : ℤ)) (n : ℤ) -
      (-1 : ℚ) ^ n * (4 * (n : ℚ) + 1) / (2 * (n : ℚ) - 1) * (-1 / (4 * (n : ℚ) + 1)))) -
    (2 * (n : ℚ) - 1 / 2) * (2 * (n : ℚ) - 3 / 2) *
      (1 / 2 * (halfBinom (2 * (n : ℤ) - 2) ((n : ℤ) - 1) -
        (-1 : ℚ) ^ n * (4 * (n : ℚ) - 2 + 1) / (2 * (n : ℚ) - 2 - 1) *
          (3 / (4 * (2 * (n : ℚ) - 1 / 2) * (2 * (n : ℚ) - 3 / 2))))) =
    1 / 2 * (((n : ℚ) - 1 / 2) ^ 2 * halfBinom (2 * (n : ℤ)) (n : ℤ) -
        (2 * (n : ℚ) - 1 / 2) * (2 * (n : ℚ) - 3 / 2) *
          halfBinom (2 * (n : ℤ) - 2) ((n : ℤ) - 1)) +
      (-1 : ℚ) ^ n * (1 / 2 * ((n : ℚ) - 1 / 2) ^ 2 / (2 * (n : ℚ) - 1) +
        3 / 8 * (4 * (n : ℚ) - 1) / (2 * (n : ℚ) - 3)) := by
    field_simp (disch := {
      repeat (first | apply mul_ne_zero | apply pow_ne_zero)
      all_goals (first | (norm_num; done) |
        exact (ne_eq _ _).mpr (Not.intro (fun h0 => by {
          first | exact hd0 (by linarith) | exact hd1 (by linarith) |
            exact hd2 (by linarith) | exact hd3 (by linarith) |
            exact h4n1 (by linarith) }))) })
    ring
  rw [hlhs, hmid, sub_self, mul_zero, zero_add]
  field_simp (disch := {
    repeat (first | apply mul_ne_zero | apply pow_ne_zero)
    all_goals (first | (norm_num; done) |
      exact (ne_eq _ _).mpr (Not.intro (fun h0 => by {
        first | exact hd0 (by linarith) | exact hd1 (by linarith) }))) })
  ring

/-! ### Even moments: preliminary formula and vanishing of `lambdaSum` -/

/-- Preliminary expansion of the even alternating half-integer moment $C_{2m}(n)$, valid for all
$m, n \in \mathbb{N}$. -/
theorem C_two_mul_prelim (m n : ℕ) :
    C (2 * m) n =
      1 / 2 * ∑ ℓ ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
          (halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ)) -
            (-1 : ℚ) ^ n * (4 * (n : ℚ) - 2 * (ℓ : ℚ) + 1) /
              (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) *
              halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) (-(ℓ : ℤ) - 1)) *
          sigma m ℓ ((n : ℚ) - 1 / 2) := by
  rw [C_def]
  have hexp : ∀ k ∈ Finset.Icc 1 n,
      (-1 : ℚ) ^ (k - 1) * halfBinom (2 * (n : ℤ)) ((n : ℤ) - (k : ℤ)) * (k : ℚ) ^ (2 * m) =
        ∑ ℓ ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
            ((-1 : ℚ) ^ (k - 1) *
              halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ) - (k : ℤ))) *
            sigma m ℓ ((n : ℚ) - 1 / 2) := by
    intro k _
    rw [eq_sum_descPochhammer_sigma_half m n (k : ℚ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hab := descPochhammer_half_mul_halfBinom (n : ℤ) (k : ℤ) ℓ
    push_cast at hab
    calc
      (-1 : ℚ) ^ (k - 1) * halfBinom (2 * (n : ℤ)) ((n : ℤ) - (k : ℤ)) *
          ((-1 : ℚ) ^ ℓ * (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2 + (k : ℚ)) *
            (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2 - (k : ℚ)) *
            sigma m ℓ ((n : ℚ) - 1 / 2))
        = (-1 : ℚ) ^ ℓ * (-1 : ℚ) ^ (k - 1) *
            (halfBinom (2 * (n : ℤ)) ((n : ℤ) - (k : ℤ)) *
              (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2 + (k : ℚ)) *
              (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2 - (k : ℚ))) *
            sigma m ℓ ((n : ℚ) - 1 / 2) := by ring
      _ = (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
            ((-1 : ℚ) ^ (k - 1) *
              halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ) - (k : ℤ))) *
            sigma m ℓ ((n : ℚ) - 1 / 2) := by rw [hab]; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hpull : (∑ k ∈ Finset.Icc 1 n,
      (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
        ((-1 : ℚ) ^ (k - 1) *
          halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ) - (k : ℤ))) *
        sigma m ℓ ((n : ℚ) - 1 / 2)) =
      (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
        (∑ k ∈ Finset.Icc 1 n,
          (-1 : ℚ) ^ (k - 1) *
            halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ) - (k : ℤ))) *
        sigma m ℓ ((n : ℚ) - 1 / 2) := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hpull, sum_Icc_alternating_halfBinom n ℓ]
  ring

/-- The auxiliary sum $\Lambda(m, n)$ appearing in the evaluation of $C_{2m}(n)$:
$$\Lambda(m, n) := \sum_{\ell=0}^m (-1)^\ell \langle 2n - \tfrac{1}{2} \rangle_{2\ell}
\begin{bmatrix} 2n - 2\ell \\ n - \ell \end{bmatrix} \sigma_{m,\ell}\!\left(n - \tfrac{1}{2}\right).
$$ -/
@[expose] def lambdaSum (m n : ℕ) : ℚ :=
  ∑ ℓ ∈ Finset.range (m + 1),
    (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
      halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ)) *
      sigma m ℓ ((n : ℚ) - 1 / 2)

/-- Defining formula for `lambdaSum`. -/
theorem lambdaSum_def (m n : ℕ) :
    lambdaSum m n =
      ∑ ℓ ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
          halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ)) *
          sigma m ℓ ((n : ℚ) - 1 / 2) :=
  rfl

private theorem descPochhammer_half_mul_halfBinom_central (n ℓ : ℕ) :
    (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
        halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ)) =
      halfAsc (2 * (n : ℤ)) / halfAsc ((n : ℤ) - (ℓ : ℤ)) ^ 2 := by
  have hcast : 2 * (n : ℚ) - 1 / 2 = ((2 * (n : ℤ) : ℤ) : ℚ) - 1 / 2 := by push_cast; ring
  rw [hcast, descPochhammer_half_eq_div_halfAsc, halfBinom_def]
  have hsub : 2 * (n : ℤ) - 2 * (ℓ : ℤ) - ((n : ℤ) - (ℓ : ℤ)) = (n : ℤ) - (ℓ : ℤ) := by omega
  have h2ℓ : 2 * (n : ℤ) - ((2 * ℓ : ℕ) : ℤ) = 2 * (n : ℤ) - 2 * (ℓ : ℤ) := by
    push_cast; ring
  rw [hsub, h2ℓ]
  have hne1 : halfAsc (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ≠ 0 := halfAsc_ne_zero _
  have hne2 : halfAsc ((n : ℤ) - (ℓ : ℤ)) ≠ 0 := halfAsc_ne_zero _
  field_simp

private def lamSeries (n ℓ : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (halfAsc (2 * (n : ℤ)) / halfAsc ((n : ℤ) - (ℓ : ℤ)) ^ 2) *
    PowerSeries.X ^ ℓ *
    ∏ j ∈ Finset.range ℓ, geomSeries (((n : ℚ) - (j : ℚ) - 1 / 2) ^ 2)

private theorem lamSeries_add_succ (n ℓ : ℕ) :
    lamSeries n ℓ + lamSeries n (ℓ + 1) =
      PowerSeries.C (halfAsc (2 * (n : ℤ)) / halfAsc ((n : ℤ) - (ℓ : ℤ)) ^ 2) *
        PowerSeries.X ^ ℓ *
        ∏ j ∈ Finset.range (ℓ + 1), geomSeries (((n : ℚ) - (j : ℚ) - 1 / 2) ^ 2) := by
  set P : PowerSeries ℚ :=
    ∏ j ∈ Finset.range (ℓ + 1), geomSeries (((n : ℚ) - (j : ℚ) - 1 / 2) ^ 2)
  have hP : ∏ j ∈ Finset.range ℓ, geomSeries (((n : ℚ) - (j : ℚ) - 1 / 2) ^ 2) =
      P * (1 - PowerSeries.C (((n : ℚ) - (ℓ : ℚ) - 1 / 2) ^ 2) * PowerSeries.X) := by
    simp only [P, Finset.prod_range_succ, mul_assoc, geomSeries_mul_one_sub_C_mul_X, mul_one]
  have hstep : halfAsc (2 * (n : ℤ)) / halfAsc ((n : ℤ) - ((ℓ + 1 : ℕ) : ℤ)) ^ 2 =
      (halfAsc (2 * (n : ℤ)) / halfAsc ((n : ℤ) - (ℓ : ℤ)) ^ 2) *
        ((n : ℚ) - (ℓ : ℚ) - 1 / 2) ^ 2 := by
    have hs := halfAsc_sub_one ((n : ℤ) - (ℓ : ℤ))
    have hidx : (n : ℤ) - (ℓ : ℤ) - 1 = (n : ℤ) - ((ℓ + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have hne : halfAsc ((n : ℤ) - (ℓ : ℤ)) ≠ 0 := halfAsc_ne_zero _
    have hq : (((n : ℤ) - (ℓ : ℤ) : ℤ) : ℚ) - 1 / 2 = (n : ℚ) - (ℓ : ℚ) - 1 / 2 := by
      push_cast; ring
    have hqne : (n : ℚ) - (ℓ : ℚ) - 1 / 2 ≠ 0 := by
      rw [← hq]; exact intCast_sub_half_ne_zero _
    rw [← hidx, hs, hq]
    field_simp (disch := first | assumption | norm_num | (intro h0; exact hqne (by linarith)))
  have h0 : lamSeries n ℓ =
      PowerSeries.C (halfAsc (2 * (n : ℤ)) / halfAsc ((n : ℤ) - (ℓ : ℤ)) ^ 2) *
        PowerSeries.X ^ ℓ * P *
        (1 - PowerSeries.C (((n : ℚ) - (ℓ : ℚ) - 1 / 2) ^ 2) * PowerSeries.X) := by
    simp only [lamSeries, hP]; ring
  have h1 : lamSeries n (ℓ + 1) =
      PowerSeries.C (halfAsc (2 * (n : ℤ)) / halfAsc ((n : ℤ) - (ℓ : ℤ)) ^ 2) *
        PowerSeries.C (((n : ℚ) - (ℓ : ℚ) - 1 / 2) ^ 2) *
        PowerSeries.X ^ (ℓ + 1) * P := by
    simp only [lamSeries, hstep, map_mul]
    change _ * P = _
    ring
  rw [h0, h1]
  change _ = PowerSeries.C (halfAsc (2 * (n : ℤ)) / halfAsc ((n : ℤ) - (ℓ : ℤ)) ^ 2) *
    PowerSeries.X ^ ℓ * P
  ring

/-- Vanishing of the auxiliary sum $\Lambda(m, n)$ for every $m > 0$ and $n \in \mathbb{N}$. -/
theorem lambdaSum_eq_zero {m : ℕ} (hm : 0 < m) (n : ℕ) : lambdaSum m n = 0 := by
  rw [lambdaSum_def]
  have hterm : ∀ ℓ ∈ Finset.range (m + 1),
      (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
          halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ)) *
          sigma m ℓ ((n : ℚ) - 1 / 2) =
        PowerSeries.coeff m
          ((-1 : PowerSeries ℚ) ^ ℓ * lamSeries n ℓ -
            (-1 : PowerSeries ℚ) ^ (ℓ + 1) * lamSeries n (ℓ + 1)) := by
    intro ℓ _
    rw [mul_assoc ((-1 : ℚ) ^ ℓ), descPochhammer_half_mul_halfBinom_central,
      sigma_eq_coeff_X_pow_mul]
    have hprod :
        ∏ j ∈ Finset.range (ℓ + 1), geomSeries ((((n : ℚ) - 1 / 2) - (j : ℚ)) ^ 2) =
          ∏ j ∈ Finset.range (ℓ + 1), geomSeries (((n : ℚ) - (j : ℚ) - 1 / 2) ^ 2) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [show (n : ℚ) - 1 / 2 - (j : ℚ) = (n : ℚ) - (j : ℚ) - 1 / 2 by ring]
    rw [hprod]
    have hser : (-1 : PowerSeries ℚ) ^ ℓ * lamSeries n ℓ -
          (-1 : PowerSeries ℚ) ^ (ℓ + 1) * lamSeries n (ℓ + 1) =
        PowerSeries.C ((-1 : ℚ) ^ ℓ *
          (halfAsc (2 * (n : ℤ)) / halfAsc ((n : ℤ) - (ℓ : ℤ)) ^ 2)) *
          (PowerSeries.X ^ ℓ *
            ∏ j ∈ Finset.range (ℓ + 1), geomSeries (((n : ℚ) - (j : ℚ) - 1 / 2) ^ 2)) := by
      have hsub : (-1 : PowerSeries ℚ) ^ ℓ * lamSeries n ℓ -
          (-1 : PowerSeries ℚ) ^ (ℓ + 1) * lamSeries n (ℓ + 1) =
          (-1 : PowerSeries ℚ) ^ ℓ * (lamSeries n ℓ + lamSeries n (ℓ + 1)) := by
        rw [pow_succ]; ring
      rw [hsub, lamSeries_add_succ, map_mul]
      have hc : PowerSeries.C ((-1 : ℚ) ^ ℓ) = (-1 : PowerSeries ℚ) ^ ℓ := by
        rw [map_pow, map_neg, map_one]
      rw [hc]
      ring
    rw [hser, PowerSeries.coeff_C_mul]
  rw [Finset.sum_congr rfl hterm, ← map_sum,
    Finset.sum_range_sub' (fun ℓ => (-1 : PowerSeries ℚ) ^ ℓ * lamSeries n ℓ) (m + 1)]
  simp only [pow_zero, one_mul, map_sub]
  have h0 : PowerSeries.coeff m (lamSeries n 0) = 0 := by
    simp only [lamSeries, pow_zero, mul_one, Finset.range_zero, Finset.prod_empty,
      PowerSeries.coeff_C, ite_eq_right (by omega : m ≠ 0)]
  have h1 : PowerSeries.coeff m ((-1 : PowerSeries ℚ) ^ (m + 1) * lamSeries n (m + 1)) = 0 := by
    have hcomm : (-1 : PowerSeries ℚ) ^ (m + 1) * lamSeries n (m + 1) =
        PowerSeries.X ^ (m + 1) *
          ((-1 : PowerSeries ℚ) ^ (m + 1) *
            PowerSeries.C (halfAsc (2 * (n : ℤ)) / halfAsc ((n : ℤ) - ((m + 1 : ℕ) : ℤ)) ^ 2) *
            ∏ j ∈ Finset.range (m + 1), geomSeries (((n : ℚ) - (j : ℚ) - 1 / 2) ^ 2)) := by
      simp only [lamSeries]; ring
    rw [hcomm, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [h0, h1, sub_self]

/-- At $m = 0$, $\Lambda(0, n) = \left[\begin{smallmatrix} 2n \\ n \end{smallmatrix}\right]$. -/
theorem lambdaSum_zero_left (n : ℕ) : lambdaSum 0 n = halfBinom (2 * n) n := by
  simp [lambdaSum]

/-- Nonvanishing of $\Lambda(0, n)$ for every $n \in \mathbb{N}$, explaining why $0 < m$ is
required in `lambdaSum_eq_zero`. -/
theorem lambdaSum_zero_left_ne_zero (n : ℕ) : lambdaSum 0 n ≠ 0 := by
  rw [lambdaSum_zero_left]
  exact halfBinom_ne_zero _ _

/-! ### Even moments theorem and corollaries -/

/-- Closed-form expression for even alternating half-integer moments when $0 < m$:
$$C_{2m}(n) = \sum_{\ell=0}^m (-1)^n \frac{4n - 2\ell + 1}{4n - 4\ell - 2}
\frac{\langle 2n - \tfrac{1}{2} \rangle_{2\ell}}{\left[\begin{smallmatrix} 2n - \ell + 1 \\
\ell + 1 \end{smallmatrix}\right]} \sigma_{m,\ell}\!\left(n - \tfrac{1}{2}\right).$$ -/
theorem C_two_mul_eq {m : ℕ} (hm : 0 < m) (n : ℕ) :
    C (2 * m) n =
      ∑ ℓ ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ n * (4 * (n : ℚ) - 2 * (ℓ : ℚ) + 1) / (4 * (n : ℚ) - 4 * (ℓ : ℚ) - 2) *
          ((descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) /
            halfBinom (2 * (n : ℤ) - (ℓ : ℤ) + 1) ((ℓ : ℤ) + 1)) *
          sigma m ℓ ((n : ℚ) - 1 / 2) := by
  have hpre := C_two_mul_prelim m n
  have hlam := congrArg (1 / 2 * ·) (lambdaSum_eq_zero hm n)
  rw [mul_zero] at hlam
  rw [hpre, ← sub_zero (1 / 2 * _), ← hlam, lambdaSum_def, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hsub := halfBinom_sub_neg (2 * (n : ℤ) - (ℓ : ℤ) + 1) ((ℓ : ℤ) + 1)
  rw [show 2 * (n : ℤ) - (ℓ : ℤ) + 1 - ((ℓ : ℤ) + 1) = 2 * (n : ℤ) - 2 * (ℓ : ℤ) by ring,
    show -((ℓ : ℤ) + 1) = -(ℓ : ℤ) - 1 by ring, zpow_add₀ (by norm_num), zpow_one,
    zpow_natCast] at hsub
  have hden1 : 2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1 ≠ 0 := two_mul_sub_two_mul_sub_one_ne_zero n ℓ
  have hden2 : 2 * ((n : ℚ) - (ℓ : ℚ)) - 1 ≠ 0 := fun h0 => hden1 (by linarith only [h0])
  have hhb : halfBinom (2 * (n : ℤ) - (ℓ : ℤ) + 1) ((ℓ : ℤ) + 1) ≠ 0 := halfBinom_ne_zero _ _
  rw [hsub, show 4 * (n : ℚ) - 4 * (ℓ : ℚ) - 2 = 2 * (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) by ring]
  have hsign2 : (-1 : ℚ) ^ (ℓ * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
  field_simp [hden1, hden2, hhb]
  ring_nf
  rw [hsign2]
  ring

/-- Alternative closed-form expression for even alternating half-integer moments when $0 < m$:
$$C_{2m}(n) = \sum_{\ell=0}^m (-1)^n \frac{(\tfrac{1}{2})_\ell (\tfrac{1}{2})_{\ell+1}}
{2n - 2\ell - 1} \begin{bmatrix} 2n \\ \ell \end{bmatrix}
\sigma_{m,\ell}\!\left(n - \tfrac{1}{2}\right).$$ -/
theorem C_two_mul_eq_alt {m : ℕ} (hm : 0 < m) (n : ℕ) :
    C (2 * m) n =
      ∑ ℓ ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ n * ((ascPochhammer ℚ ℓ).eval (1 / 2) *
            (ascPochhammer ℚ (ℓ + 1)).eval (1 / 2)) /
            (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) *
          halfBinom (2 * n) ℓ * sigma m ℓ ((n : ℚ) - 1 / 2) := by
  rw [C_two_mul_eq hm n]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hcast : 2 * (n : ℚ) - 1 / 2 = ((2 * (n : ℤ) : ℤ) : ℚ) - 1 / 2 := by push_cast; ring
  rw [hcast, descPochhammer_half_eq_div_halfAsc, halfBinom_def, halfBinom_def]
  have h2ℓ : 2 * (n : ℤ) - ((2 * ℓ : ℕ) : ℤ) = 2 * (n : ℤ) - 2 * (ℓ : ℤ) := by
    push_cast; ring
  have hsub1 : 2 * (n : ℤ) - (ℓ : ℤ) + 1 - ((ℓ : ℤ) + 1) = 2 * (n : ℤ) - 2 * (ℓ : ℤ) := by omega
  have hstep : halfAsc (2 * (n : ℤ) - (ℓ : ℤ) + 1) =
      ((2 * (n : ℚ) - (ℓ : ℚ)) + 1 / 2) * halfAsc (2 * (n : ℤ) - (ℓ : ℤ)) := by
    rw [halfAsc_add_one]
    push_cast; ring
  rw [h2ℓ, hsub1, hstep, ← halfAsc_natCast ℓ, ← halfAsc_natCast (ℓ + 1),
    show ((ℓ + 1 : ℕ) : ℤ) = (ℓ : ℤ) + 1 by push_cast; ring,
    show 4 * (n : ℚ) - 4 * (ℓ : ℚ) - 2 = 2 * (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) by ring,
    show 4 * (n : ℚ) - 2 * (ℓ : ℚ) + 1 = 2 * (2 * (n : ℚ) - (ℓ : ℚ) + 1 / 2) by ring]
  have hne1 : halfAsc (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ≠ 0 := halfAsc_ne_zero _
  have hne2 : halfAsc (2 * (n : ℤ) - (ℓ : ℤ)) ≠ 0 := halfAsc_ne_zero _
  have hne3 : halfAsc (ℓ : ℤ) ≠ 0 := halfAsc_ne_zero _
  have hne4 : halfAsc ((ℓ : ℤ) + 1) ≠ 0 := halfAsc_ne_zero _
  have hne5 : 2 * (n : ℚ) - (ℓ : ℚ) + 1 / 2 ≠ 0 := by
    have h := intCast_add_half_ne_zero (2 * (n : ℤ) - (ℓ : ℤ))
    push_cast at h; exact h
  have hne5' : 4 * (n : ℚ) - 2 * (ℓ : ℚ) + 1 ≠ 0 := fun h0 => hne5 (by linarith only [h0])
  have hne5'' : 1 + (n : ℚ) * 4 - (ℓ : ℚ) * 2 ≠ 0 := fun h0 => hne5 (by linarith only [h0])
  have hden1 : 2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1 ≠ 0 := two_mul_sub_two_mul_sub_one_ne_zero n ℓ
  have hden2 : 2 * ((n : ℚ) - (ℓ : ℚ)) - 1 ≠ 0 := fun h0 => hden1 (by linarith only [h0])
  field_simp [hne1, hne2, hne3, hne4, hne5, hne5', hden1, hden2]
  linear_combination
    (halfAsc (2 * (n : ℤ)) * sigma m ℓ ((2 * (n : ℚ) - 1) / 2)) * mul_inv_cancel₀ hne5''

private theorem C_two_mul_eq_rat {m : ℕ} (hm : 0 < m) (n : ℕ) :
    C (2 * m) n = (-1 : ℚ) ^ n *
      ∑ ℓ ∈ Finset.range (m + 1),
        (ascPochhammer ℚ (ℓ + 1)).eval (1 / 2) *
          (descPochhammer ℚ ℓ).eval (2 * (n : ℚ) - 1 / 2) /
          (2 * (n : ℚ) - ((2 * ℓ + 1 : ℕ) : ℚ)) * sigma m ℓ ((n : ℚ) - 1 / 2) := by
  rw [C_two_mul_eq_alt hm n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hcast : 2 * (n : ℚ) - 1 / 2 = ((2 * (n : ℤ) : ℤ) : ℚ) - 1 / 2 := by push_cast; ring
  rw [hcast, descPochhammer_half_eq_div_halfAsc, halfBinom_def, ← halfAsc_natCast ℓ,
    show (2 * (n : ℚ) - ((2 * ℓ + 1 : ℕ) : ℚ)) = 2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1 by
      push_cast; ring]
  have hne1 : halfAsc (ℓ : ℤ) ≠ 0 := halfAsc_ne_zero _
  have hne2 : halfAsc (2 * (n : ℤ) - (ℓ : ℤ)) ≠ 0 := halfAsc_ne_zero _
  have hden : 2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1 ≠ 0 := two_mul_sub_two_mul_sub_one_ne_zero n ℓ
  field_simp (disch := first | assumption | norm_num | (intro h0; exact hden (by linarith)))

private theorem sigma_two_one (y : ℚ) : sigma 2 1 y = y ^ 2 + (y - 1) ^ 2 := by
  rw [sigma_recurrence 1 0 y, sigma_zero_right, sigma_self]; ring

private theorem sigma_three_one (y : ℚ) :
    sigma 3 1 y = y ^ 4 + (y - 1) ^ 2 * (y ^ 2 + (y - 1) ^ 2) := by
  rw [sigma_recurrence 2 0 y, sigma_zero_right, sigma_two_one]; push_cast; ring

private theorem sigma_three_two (y : ℚ) :
    sigma 3 2 y = y ^ 2 + (y - 1) ^ 2 + (y - 2) ^ 2 := by
  rw [sigma_recurrence 2 1 y, sigma_two_one, sigma_self]; push_cast; ring

private theorem sigma_four_one (y : ℚ) :
    sigma 4 1 y = y ^ 6 + (y - 1) ^ 2 * sigma 3 1 y := by
  rw [sigma_recurrence 3 0 y, sigma_zero_right]; push_cast; ring

private theorem sigma_four_two (y : ℚ) :
    sigma 4 2 y = sigma 3 1 y + (y - 2) ^ 2 * sigma 3 2 y := by
  rw [sigma_recurrence 3 1 y]; push_cast; ring

private theorem sigma_four_three (y : ℚ) :
    sigma 4 3 y = sigma 3 2 y + (y - 3) ^ 2 := by
  rw [sigma_recurrence 3 2 y, sigma_self]; push_cast; ring

private theorem sigma_five_one (y : ℚ) :
    sigma 5 1 y = y ^ 8 + (y - 1) ^ 2 * sigma 4 1 y := by
  rw [sigma_recurrence 4 0 y, sigma_zero_right]; push_cast; ring

private theorem sigma_five_two (y : ℚ) :
    sigma 5 2 y = sigma 4 1 y + (y - 2) ^ 2 * sigma 4 2 y := by
  rw [sigma_recurrence 4 1 y]; push_cast; ring

private theorem sigma_five_three (y : ℚ) :
    sigma 5 3 y = sigma 4 2 y + (y - 3) ^ 2 * sigma 4 3 y := by
  rw [sigma_recurrence 4 2 y]; push_cast; ring

private theorem sigma_five_four (y : ℚ) :
    sigma 5 4 y = sigma 4 3 y + (y - 4) ^ 2 := by
  rw [sigma_recurrence 4 3 y, sigma_self]; push_cast; ring

/-- Explicit closed form for $C_2(n)$ for all $n \in \mathbb{N}$. -/
theorem C_two_formula (n : ℕ) :
    C 2 n = (-1 : ℚ) ^ n * ((n : ℚ) * ((n : ℚ) + 1)) / (2 * (2 * (n : ℚ) - 3)) :=
  C_two_eq n

/-- Explicit closed form for $C_4(n)$ for all $n \in \mathbb{N}$. -/
theorem C_four_formula (n : ℕ) :
    C 4 n = (-1 : ℚ) ^ n * ((n : ℚ) * ((n : ℚ) + 1) *
        (2 * (n : ℚ) ^ 3 - (n : ℚ) ^ 2 - 5 * (n : ℚ) + 1)) /
      (2 * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5)) := by
  have h := C_two_mul_eq_rat (m := 2) (by decide) n
  rw [show 2 * 2 = 4 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceMul, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    ascPochhammer_succ_eval, ascPochhammer_zero, descPochhammer_succ_eval, descPochhammer_zero,
    eval_one, sigma_zero_right, sigma_two_one, sigma_self]
  have h1 := two_mul_sub_nat_odd_ne_zero n 1 (by decide)
  have h3 := two_mul_sub_nat_odd_ne_zero n 3 (by decide)
  have h5 := two_mul_sub_nat_odd_ne_zero n 5 (by decide)
  push_cast at h1 h3 h5
  field_simp [h1, h3, h5]
  ring

/-- Explicit closed form for $C_6(n)$ for all $n \in \mathbb{N}$. -/
theorem C_six_formula (n : ℕ) :
    C 6 n = (-1 : ℚ) ^ n * ((n : ℚ) * ((n : ℚ) + 1) *
        (4 * (n : ℚ) ^ 6 - 8 * (n : ℚ) ^ 5 - 25 * (n : ℚ) ^ 4 + 30 * (n : ℚ) ^ 3 +
          40 * (n : ℚ) ^ 2 - 31 * (n : ℚ) + 5)) /
      (2 * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 7)) := by
  have h := C_two_mul_eq_rat (m := 3) (by decide) n
  rw [show 2 * 3 = 6 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceMul, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    ascPochhammer_succ_eval, ascPochhammer_zero, descPochhammer_succ_eval, descPochhammer_zero,
    eval_one, sigma_zero_right, sigma_three_one, sigma_three_two, sigma_self]
  have h1 := two_mul_sub_nat_odd_ne_zero n 1 (by decide)
  have h3 := two_mul_sub_nat_odd_ne_zero n 3 (by decide)
  have h5 := two_mul_sub_nat_odd_ne_zero n 5 (by decide)
  have h7 := two_mul_sub_nat_odd_ne_zero n 7 (by decide)
  push_cast at h1 h3 h5 h7
  field_simp [h1, h3, h5, h7]
  ring

/-- Explicit closed form for $C_8(n)$ for all $n \in \mathbb{N}$. -/
theorem C_eight_formula (n : ℕ) :
    C 8 n = (-1 : ℚ) ^ n * ((n : ℚ) * ((n : ℚ) + 1) *
        (8 * (n : ℚ) ^ 9 - 36 * (n : ℚ) ^ 8 - 62 * (n : ℚ) ^ 7 + 301 * (n : ℚ) ^ 6 +
          231 * (n : ℚ) ^ 5 - 847 * (n : ℚ) ^ 4 - 175 * (n : ℚ) ^ 3 + 855 * (n : ℚ) ^ 2 -
          443 * (n : ℚ) + 63)) /
      (2 * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 7) *
        (2 * (n : ℚ) - 9)) := by
  have h := C_two_mul_eq_rat (m := 4) (by decide) n
  rw [show 2 * 4 = 8 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceMul, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    ascPochhammer_succ_eval, ascPochhammer_zero, descPochhammer_succ_eval, descPochhammer_zero,
    eval_one, sigma_zero_right, sigma_four_one, sigma_four_two, sigma_four_three,
    sigma_three_one, sigma_three_two, sigma_self]
  have h1 := two_mul_sub_nat_odd_ne_zero n 1 (by decide)
  have h3 := two_mul_sub_nat_odd_ne_zero n 3 (by decide)
  have h5 := two_mul_sub_nat_odd_ne_zero n 5 (by decide)
  have h7 := two_mul_sub_nat_odd_ne_zero n 7 (by decide)
  have h9 := two_mul_sub_nat_odd_ne_zero n 9 (by decide)
  push_cast at h1 h3 h5 h7 h9
  field_simp [h1, h3, h5, h7, h9]
  ring

/-- Explicit closed form for $C_{10}(n)$ for all $n \in \mathbb{N}$. -/
theorem C_ten_formula (n : ℕ) :
    C 10 n = (-1 : ℚ) ^ n * ((n : ℚ) * ((n : ℚ) + 1) *
        (16 * (n : ℚ) ^ 12 - 128 * (n : ℚ) ^ 11 - 8 * (n : ℚ) ^ 10 + 1680 * (n : ℚ) ^ 9 -
          735 * (n : ℚ) ^ 8 - 9348 * (n : ℚ) ^ 7 + 4368 * (n : ℚ) ^ 6 +
          23466 * (n : ℚ) ^ 5 - 17070 * (n : ℚ) ^ 4 - 19460 * (n : ℚ) ^ 3 +
          28666 * (n : ℚ) ^ 2 - 12077 * (n : ℚ) + 1575)) /
      (2 * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 7) *
        (2 * (n : ℚ) - 9) * (2 * (n : ℚ) - 11)) := by
  have h := C_two_mul_eq_rat (m := 5) (by decide) n
  rw [show 2 * 5 = 10 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceMul, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    ascPochhammer_succ_eval, ascPochhammer_zero, descPochhammer_succ_eval, descPochhammer_zero,
    eval_one, sigma_zero_right, sigma_five_one, sigma_five_two, sigma_five_three,
    sigma_five_four, sigma_four_one, sigma_four_two, sigma_four_three, sigma_three_one,
    sigma_three_two, sigma_self]
  have h1 := two_mul_sub_nat_odd_ne_zero n 1 (by decide)
  have h3 := two_mul_sub_nat_odd_ne_zero n 3 (by decide)
  have h5 := two_mul_sub_nat_odd_ne_zero n 5 (by decide)
  have h7 := two_mul_sub_nat_odd_ne_zero n 7 (by decide)
  have h9 := two_mul_sub_nat_odd_ne_zero n 9 (by decide)
  have h11 := two_mul_sub_nat_odd_ne_zero n 11 (by decide)
  push_cast at h1 h3 h5 h7 h9 h11
  field_simp [h1, h3, h5, h7, h9, h11]
  ring

/-! ### Odd moments theorem and corollaries -/

/-- Closed-form expression for odd alternating half-integer moments when $m + 1 < n$:
$$C_{1+2m}(n) = \frac{1}{8} \sum_{\ell=0}^m (-1)^\ell \langle 2n - \tfrac{1}{2} \rangle_{2\ell}
\left\{ \frac{2n - 2\ell - 1}{n - \ell - 1}
\begin{bmatrix} 2n - 2\ell \\ n - \ell \end{bmatrix}
+ (-1)^n \frac{(1 + 2n)(1 + 2\ell)}{n - \ell - 1}
\begin{bmatrix} 2n - 2\ell \\ -\ell \end{bmatrix} \right\}
\sigma_{m,\ell}\!\left(n - \tfrac{1}{2}\right).$$ -/
theorem C_one_add_two_mul_eq {m n : ℕ} (hn : m + 1 < n) :
    C (1 + 2 * m) n =
      1 / 8 * ∑ ℓ ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
          (((2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) / ((n : ℚ) - (ℓ : ℚ) - 1)) *
              halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ)) +
            (-1 : ℚ) ^ n * ((1 + 2 * (n : ℚ)) * (1 + 2 * (ℓ : ℚ)) /
              ((n : ℚ) - (ℓ : ℚ) - 1)) *
              halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) (-(ℓ : ℤ))) *
          sigma m ℓ ((n : ℚ) - 1 / 2) := by
  rw [C_def]
  have hexp : ∀ k ∈ Finset.Icc 1 n,
      (-1 : ℚ) ^ (k - 1) * halfBinom (2 * (n : ℤ)) ((n : ℤ) - (k : ℤ)) *
          (k : ℚ) ^ (1 + 2 * m) =
        ∑ ℓ ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
            ((-1 : ℚ) ^ (k - 1) *
              halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ) - (k : ℤ)) * (k : ℚ)) *
            sigma m ℓ ((n : ℚ) - 1 / 2) := by
    intro k _
    rw [pow_add, pow_one, eq_sum_descPochhammer_sigma_half m n (k : ℚ), Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hab := descPochhammer_half_mul_halfBinom (n : ℤ) (k : ℤ) ℓ
    push_cast at hab
    calc
      (-1 : ℚ) ^ (k - 1) * halfBinom (2 * (n : ℤ)) ((n : ℤ) - (k : ℤ)) * ((k : ℚ) *
          ((-1 : ℚ) ^ ℓ * (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2 + (k : ℚ)) *
            (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2 - (k : ℚ)) *
            sigma m ℓ ((n : ℚ) - 1 / 2)))
        = (-1 : ℚ) ^ ℓ * (-1 : ℚ) ^ (k - 1) * (k : ℚ) *
            (halfBinom (2 * (n : ℤ)) ((n : ℤ) - (k : ℤ)) *
              (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2 + (k : ℚ)) *
              (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2 - (k : ℚ))) *
            sigma m ℓ ((n : ℚ) - 1 / 2) := by ring
      _ = (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
            ((-1 : ℚ) ^ (k - 1) *
              halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ) - (k : ℤ)) *
              (k : ℚ)) *
            sigma m ℓ ((n : ℚ) - 1 / 2) := by rw [hab]; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hℓn : ℓ + 1 < n := by
    have hmem : ℓ < m + 1 := Finset.mem_range.mp hℓ
    omega
  have hpull : (∑ k ∈ Finset.Icc 1 n,
      (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
        ((-1 : ℚ) ^ (k - 1) *
          halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ) - (k : ℤ)) * (k : ℚ)) *
        sigma m ℓ ((n : ℚ) - 1 / 2)) =
      (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
        (∑ k ∈ Finset.Icc 1 n,
          (-1 : ℚ) ^ (k - 1) *
            halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ) - (k : ℤ)) * (k : ℚ)) *
        sigma m ℓ ((n : ℚ) - 1 / 2) := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hpull, sum_Icc_alternating_mul_halfBinom hℓn]
  ring

/-- Alternative closed-form expression for odd alternating half-integer moments when $m + 1 < n$,
replacing $\left[\begin{smallmatrix} 2n - 2\ell \\ -\ell \end{smallmatrix}\right]$ by
$(-1)^\ell \left[\begin{smallmatrix} 2n - \ell \\ \ell \end{smallmatrix}\right]^{-1}$. -/
theorem C_one_add_two_mul_eq_alt {m n : ℕ} (hn : m + 1 < n) :
    C (1 + 2 * m) n =
      1 / 8 * ∑ ℓ ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
          (((2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) / ((n : ℚ) - (ℓ : ℚ) - 1)) *
              halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ)) +
            (-1 : ℚ) ^ n * ((1 + 2 * (n : ℚ)) * (1 + 2 * (ℓ : ℚ)) /
              ((n : ℚ) - (ℓ : ℚ) - 1)) *
              ((-1 : ℚ) ^ ℓ * (halfBinom (2 * (n : ℤ) - (ℓ : ℤ)) (ℓ : ℤ))⁻¹)) *
          sigma m ℓ ((n : ℚ) - 1 / 2) := by
  rw [C_one_add_two_mul_eq hn]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [halfBinom_neg_lower (n : ℤ) (ℓ : ℤ), zpow_natCast]

private theorem C_one_add_two_mul_eq_rat {m n : ℕ} (hn : m + 1 < n) :
    C (1 + 2 * m) n =
      (-1 : ℚ) ^ n * (1 / 8 * ∑ ℓ ∈ Finset.range (m + 1),
        (1 + 2 * (n : ℚ)) * (1 + 2 * (ℓ : ℚ)) / ((n : ℚ) - (ℓ : ℚ) - 1) *
          (ascPochhammer ℚ ℓ).eval (1 / 2) *
          (descPochhammer ℚ ℓ).eval (2 * (n : ℚ) - 1 / 2) *
          sigma m ℓ ((n : ℚ) - 1 / 2)) +
      halfBinom (2 * n) n * (1 / 8 * ∑ ℓ ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ ℓ * (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) / ((n : ℚ) - (ℓ : ℚ) - 1) *
          (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2) ^ 2 *
          sigma m ℓ ((n : ℚ) - 1 / 2)) := by
  rw [C_one_add_two_mul_eq_alt hn]
  have hsplit : ∀ ℓ ∈ Finset.range (m + 1),
      (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
          (((2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) / ((n : ℚ) - (ℓ : ℚ) - 1)) *
              halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ)) +
            (-1 : ℚ) ^ n * ((1 + 2 * (n : ℚ)) * (1 + 2 * (ℓ : ℚ)) /
              ((n : ℚ) - (ℓ : ℚ) - 1)) *
              ((-1 : ℚ) ^ ℓ * (halfBinom (2 * (n : ℤ) - (ℓ : ℤ)) (ℓ : ℤ))⁻¹)) *
          sigma m ℓ ((n : ℚ) - 1 / 2) =
        (-1 : ℚ) ^ n * ((1 + 2 * (n : ℚ)) * (1 + 2 * (ℓ : ℚ)) / ((n : ℚ) - (ℓ : ℚ) - 1) *
          (ascPochhammer ℚ ℓ).eval (1 / 2) *
          (descPochhammer ℚ ℓ).eval (2 * (n : ℚ) - 1 / 2) *
          sigma m ℓ ((n : ℚ) - 1 / 2)) +
        halfBinom (2 * n) n * ((-1 : ℚ) ^ ℓ * (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) /
          ((n : ℚ) - (ℓ : ℚ) - 1) *
          (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2) ^ 2 *
          sigma m ℓ ((n : ℚ) - 1 / 2)) := by
    intro ℓ _
    have h1 : (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
        halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ)) =
        halfBinom (2 * n) n * (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2) ^ 2 := by
      have hcast : (n : ℚ) - 1 / 2 = ((n : ℤ) : ℚ) - 1 / 2 := rfl
      rw [descPochhammer_half_mul_halfBinom_central, halfBinom_def,
        show 2 * (n : ℤ) - (n : ℤ) = (n : ℤ) by omega, hcast, descPochhammer_half_eq_div_halfAsc]
      have hne1 : halfAsc (n : ℤ) ≠ 0 := halfAsc_ne_zero _
      have hne2 : halfAsc ((n : ℤ) - (ℓ : ℤ)) ≠ 0 := halfAsc_ne_zero _
      field_simp
    have h2 : (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
        (halfBinom (2 * (n : ℤ) - (ℓ : ℤ)) (ℓ : ℤ))⁻¹ =
        (ascPochhammer ℚ ℓ).eval (1 / 2) *
          (descPochhammer ℚ ℓ).eval (2 * (n : ℚ) - 1 / 2) := by
      have hcast : 2 * (n : ℚ) - 1 / 2 = ((2 * (n : ℤ) : ℤ) : ℚ) - 1 / 2 := by push_cast; ring
      rw [hcast, descPochhammer_half_eq_div_halfAsc, descPochhammer_half_eq_div_halfAsc,
        halfBinom_def, ← halfAsc_natCast ℓ]
      have h2ℓ : 2 * (n : ℤ) - ((2 * ℓ : ℕ) : ℤ) = 2 * (n : ℤ) - 2 * (ℓ : ℤ) := by
        push_cast; ring
      have hsub : 2 * (n : ℤ) - (ℓ : ℤ) - (ℓ : ℤ) = 2 * (n : ℤ) - 2 * (ℓ : ℤ) := by omega
      rw [h2ℓ, hsub]
      have hne1 : halfAsc (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ≠ 0 := halfAsc_ne_zero _
      have hne2 : halfAsc (2 * (n : ℤ) - (ℓ : ℤ)) ≠ 0 := halfAsc_ne_zero _
      have hne3 : halfAsc (ℓ : ℤ) ≠ 0 := halfAsc_ne_zero _
      field_simp
    have hsign : (-1 : ℚ) ^ ℓ * (-1 : ℚ) ^ ℓ = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc
      (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
          (((2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) / ((n : ℚ) - (ℓ : ℚ) - 1)) *
              halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ)) +
            (-1 : ℚ) ^ n * ((1 + 2 * (n : ℚ)) * (1 + 2 * (ℓ : ℚ)) /
              ((n : ℚ) - (ℓ : ℚ) - 1)) *
              ((-1 : ℚ) ^ ℓ * (halfBinom (2 * (n : ℤ) - (ℓ : ℤ)) (ℓ : ℤ))⁻¹)) *
          sigma m ℓ ((n : ℚ) - 1 / 2)
        = (-1 : ℚ) ^ n * (((-1 : ℚ) ^ ℓ * (-1 : ℚ) ^ ℓ) *
            ((1 + 2 * (n : ℚ)) * (1 + 2 * (ℓ : ℚ)) / ((n : ℚ) - (ℓ : ℚ) - 1)) *
            ((descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
              (halfBinom (2 * (n : ℤ) - (ℓ : ℤ)) (ℓ : ℤ))⁻¹) *
            sigma m ℓ ((n : ℚ) - 1 / 2)) +
          (-1 : ℚ) ^ ℓ * ((2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) / ((n : ℚ) - (ℓ : ℚ) - 1)) *
            ((descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
              halfBinom (2 * (n : ℤ) - 2 * (ℓ : ℤ)) ((n : ℤ) - (ℓ : ℤ))) *
            sigma m ℓ ((n : ℚ) - 1 / 2) := by ring
      _ = _ := by rw [hsign, one_mul, h1, h2]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Explicit closed form for $C_1(n)$ when $1 < n$. -/
theorem C_one_formula {n : ℕ} (hn : 1 < n) :
    C 1 n = (-1 : ℚ) ^ n * (2 * (n : ℚ) + 1) / (8 * ((n : ℚ) - 1)) +
      halfBinom (2 * n) n * ((2 * (n : ℚ) - 1) / (8 * ((n : ℚ) - 1))) := by
  rw [C_one_eq hn]
  have h1 := sub_nat_ne_zero_of_lt hn
  push_cast at h1
  field_simp (disch := first | norm_num | (intro h0; exact h1 (by linarith)))
  ring

/-- Explicit closed form for $C_3(n)$ when $2 < n$. -/
theorem C_three_formula {n : ℕ} (hn : 2 < n) :
    C 3 n = (-1 : ℚ) ^ n * ((2 * (n : ℚ) + 1) * (4 * (n : ℚ) ^ 3 - 6 * (n : ℚ) + 1)) /
        (32 * ((n : ℚ) - 1) * ((n : ℚ) - 2)) -
      halfBinom (2 * n) n *
        ((2 * (n : ℚ) - 1) ^ 2 / (32 * ((n : ℚ) - 1) * ((n : ℚ) - 2))) := by
  have h := C_one_add_two_mul_eq_rat (m := 1) (n := n) hn
  rw [show 1 + 2 * 1 = 3 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, ascPochhammer_succ_eval, ascPochhammer_zero,
    descPochhammer_succ_eval, descPochhammer_zero, eval_one, sigma_zero_right, sigma_self]
  have h1 := sub_nat_eq_zero_false_of_lt (show 1 < n by omega)
  have h2 := sub_nat_eq_zero_false_of_lt (show 2 < n by omega)
  push_cast at h1 h2
  field_simp (disch := {
    repeat (first | apply mul_ne_zero | apply pow_ne_zero)
    all_goals (first | (norm_num; done) |
      exact (ne_eq _ _).mpr (Not.intro (fun h0 => by {
        first | exact h1 (by linarith) | exact h2 (by linarith) }))) })
  ring

/-- Explicit closed form for $C_5(n)$ when $3 < n$. -/
theorem C_five_formula {n : ℕ} (hn : 3 < n) :
    C 5 n = (-1 : ℚ) ^ n * ((2 * (n : ℚ) + 1) *
          (8 * (n : ℚ) ^ 6 - 8 * (n : ℚ) ^ 5 - 40 * (n : ℚ) ^ 4 + 20 * (n : ℚ) ^ 3 +
            40 * (n : ℚ) ^ 2 - 22 * (n : ℚ) + 3)) /
        (64 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3)) +
      halfBinom (2 * n) n * ((2 * (n : ℚ) - 1) ^ 2 * (4 * (n : ℚ) - 3) /
        (64 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3))) := by
  have h := C_one_add_two_mul_eq_rat (m := 2) (n := n) hn
  rw [show 1 + 2 * 2 = 5 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, ascPochhammer_succ_eval, ascPochhammer_zero,
    descPochhammer_succ_eval, descPochhammer_zero, eval_one, sigma_zero_right, sigma_two_one,
    sigma_self]
  have h1 := sub_nat_eq_zero_false_of_lt (show 1 < n by omega)
  have h2 := sub_nat_eq_zero_false_of_lt (show 2 < n by omega)
  have h3 := sub_nat_eq_zero_false_of_lt (show 3 < n by omega)
  push_cast at h1 h2 h3
  field_simp (disch := {
    repeat (first | apply mul_ne_zero | apply pow_ne_zero)
    all_goals (first | (norm_num; done) |
      exact (ne_eq _ _).mpr (Not.intro (fun h0 => by {
        first | exact h1 (by linarith) | exact h2 (by linarith) | exact h3 (by linarith) }))) })
  ring

/-- Explicit closed form for $C_7(n)$ when $4 < n$. -/
theorem C_seven_formula {n : ℕ} (hn : 4 < n) :
    C 7 n = (-1 : ℚ) ^ n * ((2 * (n : ℚ) + 1) *
          (32 * (n : ℚ) ^ 9 - 96 * (n : ℚ) ^ 8 - 272 * (n : ℚ) ^ 7 + 616 * (n : ℚ) ^ 6 +
            840 * (n : ℚ) ^ 5 - 1288 * (n : ℚ) ^ 4 - 532 * (n : ℚ) ^ 3 +
            1068 * (n : ℚ) ^ 2 - 422 * (n : ℚ) + 51)) /
        (256 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4)) -
      halfBinom (2 * n) n * ((2 * (n : ℚ) - 1) ^ 2 * (68 * (n : ℚ) ^ 2 - 116 * (n : ℚ) + 51) /
        (256 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4))) := by
  have h := C_one_add_two_mul_eq_rat (m := 3) (n := n) hn
  rw [show 1 + 2 * 3 = 7 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, ascPochhammer_succ_eval, ascPochhammer_zero,
    descPochhammer_succ_eval, descPochhammer_zero, eval_one, sigma_zero_right, sigma_three_one,
    sigma_three_two, sigma_self]
  have h1 := sub_nat_eq_zero_false_of_lt (show 1 < n by omega)
  have h2 := sub_nat_eq_zero_false_of_lt (show 2 < n by omega)
  have h3 := sub_nat_eq_zero_false_of_lt (show 3 < n by omega)
  have h4 := sub_nat_eq_zero_false_of_lt (show 4 < n by omega)
  push_cast at h1 h2 h3 h4
  field_simp (disch := {
    repeat (first | apply mul_ne_zero | apply pow_ne_zero)
    all_goals (first | (norm_num; done) |
      exact (ne_eq _ _).mpr (Not.intro (fun h0 => by {
        first | exact h1 (by linarith) | exact h2 (by linarith) |
          exact h3 (by linarith) | exact h4 (by linarith) }))) })
  ring

/-- Explicit closed form for $C_9(n)$ when $5 < n$. -/
theorem C_nine_formula {n : ℕ} (hn : 5 < n) :
    C 9 n = (-1 : ℚ) ^ n * ((2 * (n : ℚ) + 1) *
          (32 * (n : ℚ) ^ 12 - 192 * (n : ℚ) ^ 11 - 224 * (n : ℚ) ^ 10 + 2208 * (n : ℚ) ^ 9 +
            864 * (n : ℚ) ^ 8 - 9744 * (n : ℚ) ^ 7 - 840 * (n : ℚ) ^ 6 +
            18792 * (n : ℚ) ^ 5 - 7224 * (n : ℚ) ^ 4 - 12532 * (n : ℚ) ^ 3 +
            12576 * (n : ℚ) ^ 2 - 4178 * (n : ℚ) + 465)) /
        (256 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) *
          ((n : ℚ) - 5)) +
      halfBinom (2 * n) n * ((2 * (n : ℚ) - 1) ^ 2 *
          (496 * (n : ℚ) ^ 3 - 1416 * (n : ℚ) ^ 2 + 1388 * (n : ℚ) - 465) /
        (256 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) *
          ((n : ℚ) - 5))) := by
  have h1 := sub_nat_eq_zero_false_of_lt (show 1 < n by omega)
  have h2 := sub_nat_eq_zero_false_of_lt (show 2 < n by omega)
  have h3 := sub_nat_eq_zero_false_of_lt (show 3 < n by omega)
  have h4 := sub_nat_eq_zero_false_of_lt (show 4 < n by omega)
  have h5 := sub_nat_eq_zero_false_of_lt (show 5 < n by omega)
  push_cast at h1 h2 h3 h4 h5
  have hA : (1 / 8 * ∑ ℓ ∈ Finset.range (4 + 1),
        (1 + 2 * (n : ℚ)) * (1 + 2 * (ℓ : ℚ)) / ((n : ℚ) - (ℓ : ℚ) - 1) *
          (ascPochhammer ℚ ℓ).eval (1 / 2) *
          (descPochhammer ℚ ℓ).eval (2 * (n : ℚ) - 1 / 2) *
          sigma 4 ℓ ((n : ℚ) - 1 / 2)) =
      ((2 * (n : ℚ) + 1) *
          (32 * (n : ℚ) ^ 12 - 192 * (n : ℚ) ^ 11 - 224 * (n : ℚ) ^ 10 + 2208 * (n : ℚ) ^ 9 +
            864 * (n : ℚ) ^ 8 - 9744 * (n : ℚ) ^ 7 - 840 * (n : ℚ) ^ 6 +
            18792 * (n : ℚ) ^ 5 - 7224 * (n : ℚ) ^ 4 - 12532 * (n : ℚ) ^ 3 +
            12576 * (n : ℚ) ^ 2 - 4178 * (n : ℚ) + 465)) /
        (256 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) *
          ((n : ℚ) - 5)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, ascPochhammer_succ_eval, ascPochhammer_zero,
      descPochhammer_succ_eval, descPochhammer_zero, eval_one]
    rw [sigma_zero_right, sigma_four_one, sigma_four_two, sigma_four_three, sigma_three_one,
      sigma_three_two, sigma_self]
    field_simp (disch := {
      repeat (first | apply mul_ne_zero | apply pow_ne_zero)
      all_goals (first | (norm_num; done) |
        exact (ne_eq _ _).mpr (Not.intro (fun h0 => by {
          first
          | exact h1 (by linarith only [h0])
          | exact h2 (by linarith only [h0])
          | exact h3 (by linarith only [h0])
          | exact h4 (by linarith only [h0])
          | exact h5 (by linarith only [h0]) }))) })
    ring
  have hB : (1 / 8 * ∑ ℓ ∈ Finset.range (4 + 1),
        (-1 : ℚ) ^ ℓ * (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) / ((n : ℚ) - (ℓ : ℚ) - 1) *
          (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2) ^ 2 *
          sigma 4 ℓ ((n : ℚ) - 1 / 2)) =
      (2 * (n : ℚ) - 1) ^ 2 *
          (496 * (n : ℚ) ^ 3 - 1416 * (n : ℚ) ^ 2 + 1388 * (n : ℚ) - 465) /
        (256 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) *
          ((n : ℚ) - 5)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, descPochhammer_succ_eval, descPochhammer_zero,
      eval_one, pow_zero, pow_one]
    rw [sigma_zero_right, sigma_four_one, sigma_four_two, sigma_four_three, sigma_three_one,
      sigma_three_two, sigma_self,
      show (-1 : ℚ) ^ 2 = 1 by norm_num,
      show (-1 : ℚ) ^ 3 = -1 by norm_num,
      show (-1 : ℚ) ^ 4 = 1 by norm_num]
    field_simp (disch := {
      repeat (first | apply mul_ne_zero | apply pow_ne_zero)
      all_goals (first | (norm_num; done) |
        exact (ne_eq _ _).mpr (Not.intro (fun h0 => by {
          first
          | exact h1 (by linarith only [h0])
          | exact h2 (by linarith only [h0])
          | exact h3 (by linarith only [h0])
          | exact h4 (by linarith only [h0])
          | exact h5 (by linarith only [h0]) }))) })
    ring
  have h := C_one_add_two_mul_eq_rat (m := 4) (n := n) hn
  rw [show 1 + 2 * 4 = 9 from rfl] at h
  rw [h, hA, hB]
  ring

/-! ### Source discrepancy witnesses and concrete benchmark evaluations -/

/-- Counterexample showing that `C_two_mul_eq` fails at $m = 0, n = 1$ (left-hand side is $1$,
whereas the right-hand side evaluates to $-1/2$). -/
theorem C_two_mul_counterexample_m_zero :
    C (2 * 0) 1 ≠
      ∑ ℓ ∈ Finset.range (0 + 1),
        (-1 : ℚ) ^ 1 * (4 * (1 : ℚ) - 2 * (ℓ : ℚ) + 1) / (4 * (1 : ℚ) - 4 * (ℓ : ℚ) - 2) *
          ((descPochhammer ℚ (2 * ℓ)).eval (2 * (1 : ℚ) - 1 / 2) /
            halfBinom (2 * (1 : ℤ) - (ℓ : ℤ) + 1) ((ℓ : ℤ) + 1)) *
          sigma 0 ℓ ((1 : ℚ) - 1 / 2) := by
  have h31 : halfBinom (3 : ℤ) (1 : ℤ) = 5 := by
    have hb : halfBinom (3 : ℤ) (1 : ℤ) = halfBinom ((3 : ℕ) : ℤ) ((1 : ℕ) : ℤ) := rfl
    rw [hb, halfBinom_natCast_eq (by decide)]
    norm_num [ascPochhammer_succ_eval]
  simp only [mul_zero, C_one_right, zero_add, Finset.range_one, Finset.sum_singleton,
    pow_one, Nat.cast_zero, sub_zero, descPochhammer_zero, eval_one, sigma_zero_right, pow_zero]
  norm_num [h31]

/-- Counterexample at $m = 1, n = 3$ showing that the odd-moment formula with $\sigma_{m,\ell}(n)$
instead of $\sigma_{m,\ell}(n - \tfrac{1}{2})$ does not equal $C_3(3)$. -/
theorem C_one_add_two_mul_counterexample_sigma_nat :
    C (1 + 2 * 1) 3 ≠
      1 / 8 * ∑ ℓ ∈ Finset.range (1 + 1),
        (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (3 : ℚ) - 1 / 2) *
          (((2 * (3 : ℚ) - 2 * (ℓ : ℚ) - 1) / ((3 : ℚ) - (ℓ : ℚ) - 1)) *
              halfBinom (2 * (3 : ℤ) - 2 * (ℓ : ℤ)) ((3 : ℤ) - (ℓ : ℤ)) +
            (-1 : ℚ) ^ 3 * ((1 + 2 * (3 : ℚ)) * (1 + 2 * (ℓ : ℚ)) /
              ((3 : ℚ) - (ℓ : ℚ) - 1)) *
              halfBinom (2 * (3 : ℤ) - 2 * (ℓ : ℤ)) (-(ℓ : ℤ))) *
          sigma 1 ℓ (3 : ℚ) := by
  have h63 : halfBinom (6 : ℤ) (3 : ℤ) = 231 / 5 := by
    have hb : halfBinom (6 : ℤ) (3 : ℤ) = halfBinom ((6 : ℕ) : ℤ) ((3 : ℕ) : ℤ) := rfl
    rw [hb, halfBinom_natCast_eq (by decide)]
    norm_num [ascPochhammer_succ_eval]
  have h3 : C 3 3 = -28 := by
    have h := C_three_formula (n := 3) (by decide)
    norm_num [h63] at h
    exact h
  have h42 : halfBinom (4 : ℤ) (2 : ℤ) = 35 / 3 := halfBinom_four_two
  have h41 : halfBinom (4 : ℤ) (-1 : ℤ) = -1 / 9 := by
    have hs := halfBinom_neg_lower 3 1
    norm_num at hs
    have h51 : halfBinom (5 : ℤ) (1 : ℤ) = halfBinom ((5 : ℕ) : ℤ) ((1 : ℕ) : ℤ) := rfl
    rw [h51, halfBinom_natCast_eq (by decide)] at hs
    norm_num [ascPochhammer_succ_eval] at hs
    linarith
  rw [h3]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, descPochhammer_zero, descPochhammer_succ_eval,
    eval_one, sigma_zero_right, sigma_self]
  norm_num [h63, h42, h41]

/-- Benchmark evaluation $C_2(3) = -2$. -/
theorem C_two_three : C 2 3 = -2 := by
  rw [C_two_eq]
  norm_num

/-- Benchmark evaluation $C_4(2) = -9$. -/
theorem C_four_two : C 4 2 = -9 := by
  rw [C_four_formula]
  norm_num

end

end Papers.arxiv_2603_25913
