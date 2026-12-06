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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positive Half-Integer Binomial Moments

This module formalizes Section 5 of Marta Na Chen and Wenchang Chu, *Summation Formulae for
Binomial Moments* (`arXiv:2603.25913v1`), under standard Lean axioms.

For nonnegative integers $m, n \in \mathbb{N}$, the positive half-integer binomial moment is
defined by
$$D_m(n) := \sum_{k=1}^n \begin{bmatrix} 2n \\ n - k \end{bmatrix} k^m,$$
where $\left[\begin{smallmatrix} 2n \\ n - k \end{smallmatrix}\right]$ denotes the half-integer
binomial coefficient `halfBinom (2 * n) (n - k)`. Combining the algebraic connection relation at
$y = n - \tfrac{1}{2}$ from `Papers.arxiv_2603_25913.ConnectionCoeff` with one-step telescoping
and negative-lower-index inversion yields the warm-up formula for $D_1(n)$, the general odd-power
summation formula for $D_{1+2m}(n)$ valid for all $m, n \in \mathbb{N}$, and the five explicit
closed forms for $D_1(n), D_3(n), D_5(n), D_7(n), D_9(n)$ valid for all $n \in \mathbb{N}$. Note
that one-step telescoping avoids dividing by $n - \ell - 1$ or $4n - 4$, so the derivation works
uniformly without excluding $n = 1$ or $n = \ell + 1$.

## Main declarations

* `Papers.arxiv_2603_25913.D`: the positive half-integer binomial moment $D_m(n) \in \mathbb{Q}$,
  with `D_def`, `D_zero_right`, and `D_one_right`.
* `Papers.arxiv_2603_25913.D_one_eq`: closed-form warm-up evaluation of $D_1(n)$ for all
  $n \in \mathbb{N}$.
* `Papers.arxiv_2603_25913.sum_Icc_mul_halfBinom`: exact one-step telescoping evaluation of the
  shifted inner sum $\sum_{k=1}^n k \left[\begin{smallmatrix} 2n - 2\ell \\ n - \ell - k
  \end{smallmatrix}\right]$ for all $n, \ell \in \mathbb{N}$.
* `Papers.arxiv_2603_25913.D_one_add_two_mul_eq_neg_lower`,
  `Papers.arxiv_2603_25913.D_one_add_two_mul_eq`: general odd-power formulas for $D_{1+2m}(n)$
  valid for all $m, n \in \mathbb{N}$.
* `Papers.arxiv_2603_25913.D_one_formula`, `Papers.arxiv_2603_25913.D_three_formula`,
  `Papers.arxiv_2603_25913.D_five_formula`, `Papers.arxiv_2603_25913.D_seven_formula`,
  `Papers.arxiv_2603_25913.D_nine_formula`: explicit formulas for $D_1(n), D_3(n), D_5(n),
  D_7(n), D_9(n)$ valid for all $n \in \mathbb{N}$.

## Source correspondence

* Section 5 (`Binomial_2n,n-k_=TG.tex`, line 916): `D`, `D_def`, `D_zero_right`, `D_one_right`.
* Section 5 (`Binomial_2n,n-k_=TG.tex`, lines 919–932): `D_one_eq`.
* Section 5 (`Binomial_2n,n-k_=TG.tex`, lines 945–959): `sum_Icc_mul_halfBinom`.
* Section 5 (`Binomial_2n,n-k_=TG.tex`, lines 936–943, 958–959): `D_one_add_two_mul_eq_neg_lower`.
* Section 5, Theorem 14 (`Binomial_2n,n-k_=TG.tex`, lines 962–968): `D_one_add_two_mul_eq`.
* Section 5, Corollary 15 (`Binomial_2n,n-k_=TG.tex`, lines 978–989): `D_one_formula`,
  `D_three_formula`, `D_five_formula`, `D_seven_formula`, `D_nine_formula`.
-/

public section

namespace Papers.arxiv_2603_25913

noncomputable section

open Finset Polynomial

/-! ### Positive half-integer moment `D` and boundary values -/

/-- The positive half-integer binomial moment
$$D_m(n) := \sum_{k=1}^n \begin{bmatrix} 2n \\ n - k \end{bmatrix} k^m.$$ -/
@[expose] def D (m n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, halfBinom (2 * n) (n - k) * (k : ℚ) ^ m

/-- Defining formula for `D`. -/
theorem D_def (m n : ℕ) :
    D m n = ∑ k ∈ Finset.Icc 1 n, halfBinom (2 * n) (n - k) * (k : ℚ) ^ m :=
  rfl

/-- At $n = 0$, the positive half-integer moment $D_m(0)$ vanishes. -/
@[simp, grind =]
theorem D_zero_right (m : ℕ) : D m 0 = 0 := by
  simp [D]

/-- At $n = 1$, the positive half-integer moment $D_m(1)$ equals $1$. -/
@[simp, grind =]
theorem D_one_right (m : ℕ) : D m 1 = 1 := by
  simp [D]

/-! ### One-step telescoping helper and inner sum identity -/

private theorem sum_Icc_sub_shift (f : ℤ → ℚ) (a : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (f (a - (k : ℤ)) - f (a - (k : ℤ) - 1))) =
      f (a - 1) - f (a - (n : ℤ) - 1) := by
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, add_comm 1]
  let g : ℕ → ℚ := fun j => f (a - ((j + 1 : ℕ) : ℤ))
  have hterm : ∀ j ∈ Finset.range n,
      f (a - ((j + 1 : ℕ) : ℤ)) - f (a - ((j + 1 : ℕ) : ℤ) - 1) = g j - g (j + 1) := by
    intro j _
    simp only [g, Nat.cast_add, Nat.cast_one]
    rw [show a - ((j : ℤ) + 1) - 1 = a - ((j : ℤ) + 1 + 1) by ring]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' g n]
  simp only [g, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one]
  rw [show a - ((n : ℤ) + 1) = a - (n : ℤ) - 1 by ring]

/-- Evaluation of the shifted linear half-integer binomial sum by one-step telescoping, valid for
all $n, \ell \in \mathbb{N}$:
$$\sum_{k=1}^n k \begin{bmatrix} 2n - 2\ell \\ n - \ell - k \end{bmatrix} =
\frac{n - \ell - \tfrac{1}{2}}{2} \begin{bmatrix} 2n - 2\ell \\ n - \ell \end{bmatrix} +
\frac{\ell + \tfrac{1}{2}}{2} \begin{bmatrix} 2n - 2\ell \\ -\ell \end{bmatrix}.$$ -/
theorem sum_Icc_mul_halfBinom (n ℓ : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℚ) * halfBinom (2 * n - 2 * ℓ) (n - ℓ - k)) =
      ((n : ℚ) - (ℓ : ℚ) - 1 / 2) / 2 * halfBinom (2 * n - 2 * ℓ) (n - ℓ) +
        ((ℓ : ℚ) + 1 / 2) / 2 * halfBinom (2 * n - 2 * ℓ) (-ℓ) := by
  let a : ℤ := (n : ℤ) - (ℓ : ℤ)
  let m : ℤ := 2 * (n : ℤ) - 2 * (ℓ : ℤ)
  have ha : (a : ℚ) = (n : ℚ) - (ℓ : ℚ) := by simp only [a]; push_cast; ring
  have hm : (m : ℚ) = 2 * (n : ℚ) - 2 * (ℓ : ℚ) := by simp only [m]; push_cast; ring
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      (k : ℚ) * halfBinom m (a - (k : ℤ)) =
        ((m : ℚ) - 1 / 2) / 2 *
          (halfBinom (m - 1) (a - (k : ℤ)) - halfBinom (m - 1) (a - (k : ℤ) - 1)) := by
    intro k _
    have hr := halfBinom_absorption_right m (a - (k : ℤ))
    have hl := halfBinom_absorption_left m (a - (k : ℤ))
    calc
      (k : ℚ) * halfBinom m (a - (k : ℤ))
        = ((((m : ℚ) - ((a - (k : ℤ) : ℤ) : ℚ) - 1 / 2) -
            (((a - (k : ℤ) : ℤ) : ℚ) - 1 / 2)) * halfBinom m (a - (k : ℤ))) / 2 := by
          push_cast; rw [hm, ha]; ring
      _ = (((m : ℚ) - 1 / 2) * halfBinom (m - 1) (a - (k : ℤ)) -
            ((m : ℚ) - 1 / 2) * halfBinom (m - 1) (a - (k : ℤ) - 1)) / 2 := by
          rw [sub_mul, hr, hl]
      _ = ((m : ℚ) - 1 / 2) / 2 *
            (halfBinom (m - 1) (a - (k : ℤ)) - halfBinom (m - 1) (a - (k : ℤ) - 1)) := by ring
  change (∑ k ∈ Finset.Icc 1 n, (k : ℚ) * halfBinom m (a - (k : ℤ))) =
    ((n : ℚ) - (ℓ : ℚ) - 1 / 2) / 2 * halfBinom m a +
      ((ℓ : ℚ) + 1 / 2) / 2 * halfBinom m (-(ℓ : ℤ))
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_Icc_sub_shift (fun z => halfBinom (m - 1) z) a n]
  have hsym : halfBinom (m - 1) (a - 1) = halfBinom (m - 1) a := by
    rw [← halfBinom_symm (m - 1) (a - 1)]
    congr 1
    simp only [m, a]
    omega
  have habR : ((m : ℚ) - 1 / 2) * halfBinom (m - 1) a =
      ((a : ℚ) - 1 / 2) * halfBinom m a := by
    have h := (halfBinom_absorption_right m a).symm
    rwa [show (m : ℚ) - (a : ℚ) - 1 / 2 = (a : ℚ) - 1 / 2 by rw [hm, ha]; ring] at h
  have habL : ((m : ℚ) - 1 / 2) * halfBinom (m - 1) (-(ℓ : ℤ) - 1) =
      (-(ℓ : ℚ) - 1 / 2) * halfBinom m (-(ℓ : ℤ)) := by
    have h := (halfBinom_absorption_left m (-(ℓ : ℤ))).symm
    push_cast at h
    exact h
  rw [show a - (n : ℤ) - 1 = -(ℓ : ℤ) - 1 by simp only [a]; omega, hsym, ← ha]
  calc
    ((m : ℚ) - 1 / 2) / 2 *
        (halfBinom (m - 1) a - halfBinom (m - 1) (-(ℓ : ℤ) - 1))
      = (((m : ℚ) - 1 / 2) * halfBinom (m - 1) a -
          ((m : ℚ) - 1 / 2) * halfBinom (m - 1) (-(ℓ : ℤ) - 1)) / 2 := by ring
    _ = (((a : ℚ) - 1 / 2) * halfBinom m a -
          (-(ℓ : ℚ) - 1 / 2) * halfBinom m (-(ℓ : ℤ))) / 2 := by rw [habR, habL]
    _ = ((a : ℚ) - 1 / 2) / 2 * halfBinom m a +
          ((ℓ : ℚ) + 1 / 2) / 2 * halfBinom m (-(ℓ : ℤ)) := by ring

/-! ### Warm-up evaluation for $m = 1$ -/

/-- Closed-form evaluation for the first positive half-integer moment, valid for all
$n \in \mathbb{N}$:
$$D_1(n) = \frac{1}{4} + \begin{bmatrix} 2n \\ n \end{bmatrix} \frac{2n - 1}{4}.$$ -/
theorem D_one_eq (n : ℕ) :
    D 1 n = 1 / 4 + halfBinom (2 * n) n * ((2 * (n : ℚ) - 1) / 4) := by
  rw [D_def]
  have hsum := sum_Icc_mul_halfBinom n 0
  simp only [Nat.cast_zero, mul_zero, sub_zero, neg_zero, halfBinom_zero_right, mul_one] at hsum
  have hrewrite :
      (∑ k ∈ Finset.Icc 1 n, halfBinom (2 * n) (n - k) * (k : ℚ) ^ 1) =
        ∑ k ∈ Finset.Icc 1 n, (k : ℚ) * halfBinom (2 * n) (n - k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_one, mul_comm]
  rw [hrewrite, hsum]
  ring

/-! ### General odd-power moments -/

/-- Preliminary odd-power summation formula for $D_{1+2m}(n)$ valid for all $m, n \in \mathbb{N}$:
$$D_{1+2m}(n) = \sum_{\ell=0}^m (-1)^\ell \langle 2n - \tfrac{1}{2} \rangle_{2\ell}
\left\{ \frac{n - \ell - \tfrac{1}{2}}{2} \begin{bmatrix} 2n - 2\ell \\ n - \ell \end{bmatrix} +
\frac{\ell + \tfrac{1}{2}}{2} \begin{bmatrix} 2n - 2\ell \\ -\ell \end{bmatrix} \right\}
\sigma_{m,\ell}\!\left(n - \tfrac{1}{2}\right).$$ -/
theorem D_one_add_two_mul_eq_neg_lower (m n : ℕ) :
    D (1 + 2 * m) n =
      ∑ ℓ ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
          (((n : ℚ) - (ℓ : ℚ) - 1 / 2) / 2 * halfBinom (2 * n - 2 * ℓ) (n - ℓ) +
            ((ℓ : ℚ) + 1 / 2) / 2 * halfBinom (2 * n - 2 * ℓ) (-ℓ)) *
          sigma m ℓ ((n : ℚ) - 1 / 2) := by
  rw [D_def]
  have hexp : ∀ k ∈ Finset.Icc 1 n,
      halfBinom (2 * (n : ℤ)) ((n : ℤ) - (k : ℤ)) * (k : ℚ) ^ (1 + 2 * m) =
        ∑ ℓ ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
            ((k : ℚ) * halfBinom (2 * n - 2 * ℓ) (n - ℓ - k)) *
            sigma m ℓ ((n : ℚ) - 1 / 2) := by
    intro k _
    rw [pow_add, pow_one, eq_sum_descPochhammer_sigma_half m n (k : ℚ), Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hab := descPochhammer_half_mul_halfBinom (n : ℤ) (k : ℤ) ℓ
    push_cast at hab
    calc
      halfBinom (2 * (n : ℤ)) ((n : ℤ) - (k : ℤ)) * ((k : ℚ) *
          ((-1 : ℚ) ^ ℓ * (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2 + (k : ℚ)) *
            (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2 - (k : ℚ)) *
            sigma m ℓ ((n : ℚ) - 1 / 2)))
        = (-1 : ℚ) ^ ℓ * (k : ℚ) *
            (halfBinom (2 * (n : ℤ)) ((n : ℤ) - (k : ℤ)) *
              (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2 + (k : ℚ)) *
              (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2 - (k : ℚ))) *
            sigma m ℓ ((n : ℚ) - 1 / 2) := by ring
      _ = (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
            ((k : ℚ) * halfBinom (2 * n - 2 * ℓ) (n - ℓ - k)) *
            sigma m ℓ ((n : ℚ) - 1 / 2) := by rw [hab]; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hpull :
      (∑ k ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
          ((k : ℚ) * halfBinom (2 * n - 2 * ℓ) (n - ℓ - k)) *
          sigma m ℓ ((n : ℚ) - 1 / 2)) =
        (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
          (∑ k ∈ Finset.Icc 1 n, (k : ℚ) * halfBinom (2 * n - 2 * ℓ) (n - ℓ - k)) *
          sigma m ℓ ((n : ℚ) - 1 / 2) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hpull, sum_Icc_mul_halfBinom n ℓ]

/-- General odd-power summation formula for $D_{1+2m}(n)$, valid for all $m, n \in \mathbb{N}$:
$$D_{1+2m}(n) = \sum_{\ell=0}^m \langle 2n - \tfrac{1}{2} \rangle_{2\ell}
\left\{ \frac{2n - 2\ell - 1}{4(-1)^\ell} \begin{bmatrix} 2n - 2\ell \\ n - \ell \end{bmatrix} +
\frac{1 + 2\ell}{4} \begin{bmatrix} 2n - \ell \\ \ell \end{bmatrix}^{-1} \right\}
\sigma_{m,\ell}\!\left(n - \tfrac{1}{2}\right).$$ -/
theorem D_one_add_two_mul_eq (m n : ℕ) :
    D (1 + 2 * m) n =
      ∑ ℓ ∈ Finset.range (m + 1),
        (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
          ((2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) / (4 * (-1 : ℚ) ^ ℓ) *
              halfBinom (2 * n - 2 * ℓ) (n - ℓ) +
            (1 + 2 * (ℓ : ℚ)) / 4 * (halfBinom (2 * n - ℓ) ℓ)⁻¹) *
          sigma m ℓ ((n : ℚ) - 1 / 2) := by
  rw [D_one_add_two_mul_eq_neg_lower m n]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hneg := halfBinom_neg_lower (n : ℤ) (ℓ : ℤ)
  rw [zpow_natCast] at hneg
  rw [hneg]
  have hne : (-1 : ℚ) ^ ℓ ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsq : (-1 : ℚ) ^ ℓ * (-1 : ℚ) ^ ℓ = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hcoeff :
      (-1 : ℚ) ^ ℓ * (((n : ℚ) - (ℓ : ℚ) - 1 / 2) / 2) =
        (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) / (4 * (-1 : ℚ) ^ ℓ) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hne)]
    linear_combination (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) * hsq
  calc
    (-1 : ℚ) ^ ℓ * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
          (((n : ℚ) - (ℓ : ℚ) - 1 / 2) / 2 * halfBinom (2 * n - 2 * ℓ) (n - ℓ) +
            ((ℓ : ℚ) + 1 / 2) / 2 * ((-1 : ℚ) ^ ℓ * (halfBinom (2 * n - ℓ) ℓ)⁻¹)) *
          sigma m ℓ ((n : ℚ) - 1 / 2)
      = (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
          ((-1 : ℚ) ^ ℓ * (((n : ℚ) - (ℓ : ℚ) - 1 / 2) / 2) *
              halfBinom (2 * n - 2 * ℓ) (n - ℓ) +
            ((-1 : ℚ) ^ ℓ * (-1 : ℚ) ^ ℓ) * (((ℓ : ℚ) + 1 / 2) / 2) *
              (halfBinom (2 * n - ℓ) ℓ)⁻¹) *
          sigma m ℓ ((n : ℚ) - 1 / 2) := by ring
    _ = (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
          ((2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) / (4 * (-1 : ℚ) ^ ℓ) *
              halfBinom (2 * n - 2 * ℓ) (n - ℓ) +
            (1 + 2 * (ℓ : ℚ)) / 4 * (halfBinom (2 * n - ℓ) ℓ)⁻¹) *
          sigma m ℓ ((n : ℚ) - 1 / 2) := by
        rw [hcoeff, hsq]
        ring

/-! ### Polynomial reduction and small `sigma` evaluations -/

private theorem descPochhammer_two_mul_half_mul_halfBinom_central (n ℓ : ℕ) :
    (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
        halfBinom (2 * n - 2 * ℓ) (n - ℓ) =
      halfBinom (2 * n) n * (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2) ^ 2 := by
  have h := (descPochhammer_half_mul_halfBinom (n : ℤ) 0 ℓ).symm
  push_cast at h
  simp only [sub_zero, add_zero] at h
  rw [h]
  ring

private theorem descPochhammer_two_mul_half_mul_inv_halfBinom (n ℓ : ℕ) :
    (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
        (halfBinom (2 * n - ℓ) ℓ)⁻¹ =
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

private theorem D_one_add_two_mul_eq_poly (m n : ℕ) :
    D (1 + 2 * m) n =
      halfBinom (2 * n) n *
        (∑ ℓ ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ ℓ * (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) / 4 *
            (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2) ^ 2 *
            sigma m ℓ ((n : ℚ) - 1 / 2)) +
      ∑ ℓ ∈ Finset.range (m + 1),
        (ascPochhammer ℚ (ℓ + 1)).eval (1 / 2) / 2 *
          (descPochhammer ℚ ℓ).eval (2 * (n : ℚ) - 1 / 2) *
          sigma m ℓ ((n : ℚ) - 1 / 2) := by
  rw [D_one_add_two_mul_eq m n, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h1 := descPochhammer_two_mul_half_mul_halfBinom_central n ℓ
  have h2 := descPochhammer_two_mul_half_mul_inv_halfBinom n ℓ
  have hasc : (ascPochhammer ℚ (ℓ + 1)).eval (1 / 2) =
      (1 / 2 + (ℓ : ℚ)) * (ascPochhammer ℚ ℓ).eval (1 / 2) := by
    rw [ascPochhammer_succ_eval]
    ring
  have hne : (-1 : ℚ) ^ ℓ ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsq : (-1 : ℚ) ^ ℓ * (-1 : ℚ) ^ ℓ = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hc1 : (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) / (4 * (-1 : ℚ) ^ ℓ) =
      (-1 : ℚ) ^ ℓ * (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) / 4 := by
    rw [div_eq_div_iff (mul_ne_zero (by norm_num) hne) (by norm_num)]
    linear_combination -((2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) * 4 * hsq)
  have hsplit :
      (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
          ((2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) / (4 * (-1 : ℚ) ^ ℓ) *
              halfBinom (2 * n - 2 * ℓ) (n - ℓ) +
            (1 + 2 * (ℓ : ℚ)) / 4 * (halfBinom (2 * n - ℓ) ℓ)⁻¹) *
          sigma m ℓ ((n : ℚ) - 1 / 2) =
        (2 * (n : ℚ) - 2 * (ℓ : ℚ) - 1) / (4 * (-1 : ℚ) ^ ℓ) *
            ((descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
              halfBinom (2 * n - 2 * ℓ) (n - ℓ)) *
            sigma m ℓ ((n : ℚ) - 1 / 2) +
          (1 + 2 * (ℓ : ℚ)) / 4 *
            ((descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
              (halfBinom (2 * n - ℓ) ℓ)⁻¹) *
            sigma m ℓ ((n : ℚ) - 1 / 2) := by ring
  rw [hsplit, h1, h2, hc1, hasc]
  ring

private theorem sigma_two_one {R : Type*} [CommRing R] (y : R) :
    sigma 2 1 y = y ^ 2 + (y - 1) ^ 2 := by
  rw [sigma_recurrence 1 0 y, sigma_zero_right, sigma_self]
  push_cast; ring

private theorem sigma_three_one {R : Type*} [CommRing R] (y : R) :
    sigma 3 1 y = y ^ 4 + (y - 1) ^ 2 * sigma 2 1 y := by
  rw [sigma_recurrence 2 0 y, sigma_zero_right]
  push_cast; ring

private theorem sigma_three_two {R : Type*} [CommRing R] (y : R) :
    sigma 3 2 y = sigma 2 1 y + (y - 2) ^ 2 := by
  rw [sigma_recurrence 2 1 y, sigma_self]
  push_cast; ring

private theorem sigma_four_one {R : Type*} [CommRing R] (y : R) :
    sigma 4 1 y = y ^ 6 + (y - 1) ^ 2 * sigma 3 1 y := by
  rw [sigma_recurrence 3 0 y, sigma_zero_right]
  push_cast; ring

private theorem sigma_four_two {R : Type*} [CommRing R] (y : R) :
    sigma 4 2 y = sigma 3 1 y + (y - 2) ^ 2 * sigma 3 2 y := by
  rw [sigma_recurrence 3 1 y]
  push_cast; ring

private theorem sigma_four_three {R : Type*} [CommRing R] (y : R) :
    sigma 4 3 y = sigma 3 2 y + (y - 3) ^ 2 := by
  rw [sigma_recurrence 3 2 y, sigma_self]
  push_cast; ring

/-! ### Explicit odd-power summation formulae -/

/-- Explicit closed form for $D_1(n)$ valid for all $n \in \mathbb{N}$:
$$D_1(n) = \begin{bmatrix} 2n \\ n \end{bmatrix} \frac{2n - 1}{4} + \frac{1}{4}.$$ -/
theorem D_one_formula (n : ℕ) :
    D 1 n = halfBinom (2 * n) n * ((2 * (n : ℚ) - 1) / 4) + 1 / 4 := by
  rw [D_one_eq]
  ring

/-- Explicit closed form for $D_3(n)$ valid for all $n \in \mathbb{N}$:
$$D_3(n) = \begin{bmatrix} 2n \\ n \end{bmatrix} \frac{(2n - 1)^2}{8} +
\frac{1}{8} \left( 2n^2 + 4n - 1 \right).$$ -/
theorem D_three_formula (n : ℕ) :
    D 3 n =
      halfBinom (2 * n) n * ((2 * (n : ℚ) - 1) ^ 2 / 8) +
        1 / 8 * (2 * (n : ℚ) ^ 2 + 4 * (n : ℚ) - 1) := by
  have h := D_one_add_two_mul_eq_poly 1 n
  rw [show 1 + 2 * 1 = 3 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, ascPochhammer_succ_eval, ascPochhammer_zero,
    descPochhammer_succ_eval, descPochhammer_zero, eval_one, sigma_zero_right, sigma_self]
  norm_num
  ring

/-- Explicit closed form for $D_5(n)$ valid for all $n \in \mathbb{N}$:
$$D_5(n) = \begin{bmatrix} 2n \\ n \end{bmatrix} \frac{(2n - 1)^2}{4}(n - 1) +
\frac{1}{4} \left( n^4 + 4n^3 + 3n^2 - 5n + 1 \right).$$ -/
theorem D_five_formula (n : ℕ) :
    D 5 n =
      halfBinom (2 * n) n * ((2 * (n : ℚ) - 1) ^ 2 / 4 * ((n : ℚ) - 1)) +
        1 / 4 * ((n : ℚ) ^ 4 + 4 * (n : ℚ) ^ 3 + 3 * (n : ℚ) ^ 2 - 5 * (n : ℚ) + 1) := by
  have h := D_one_add_two_mul_eq_poly 2 n
  rw [show 1 + 2 * 2 = 5 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, ascPochhammer_succ_eval, ascPochhammer_zero,
    descPochhammer_succ_eval, descPochhammer_zero, eval_one, sigma_zero_right, sigma_two_one,
    sigma_self]
  norm_num
  ring

/-- Explicit closed form for $D_7(n)$ valid for all $n \in \mathbb{N}$:
$$D_7(n) = \begin{bmatrix} 2n \\ n \end{bmatrix}
\frac{(2n - 1)^2}{16} \left( 12n^2 - 28n + 17 \right) +
\frac{1}{16} \left( 4n^6 + 24n^5 + 42n^4 - 28n^3 - 108n^2 + 96n - 17 \right).$$ -/
theorem D_seven_formula (n : ℕ) :
    D 7 n =
      halfBinom (2 * n) n *
          ((2 * (n : ℚ) - 1) ^ 2 / 16 * (12 * (n : ℚ) ^ 2 - 28 * (n : ℚ) + 17)) +
        1 / 16 * (4 * (n : ℚ) ^ 6 + 24 * (n : ℚ) ^ 5 + 42 * (n : ℚ) ^ 4 -
          28 * (n : ℚ) ^ 3 - 108 * (n : ℚ) ^ 2 + 96 * (n : ℚ) - 17) := by
  have h := D_one_add_two_mul_eq_poly 3 n
  rw [show 1 + 2 * 3 = 7 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, ascPochhammer_succ_eval, ascPochhammer_zero,
    descPochhammer_succ_eval, descPochhammer_zero, eval_one, sigma_zero_right, sigma_three_one,
    sigma_three_two, sigma_two_one, sigma_self]
  norm_num
  ring

/-- Explicit closed form for $D_9(n)$ valid for all $n \in \mathbb{N}$:
$$D_9(n) = \begin{bmatrix} 2n \\ n \end{bmatrix}
\frac{(2n - 1)^2}{4} \left( 12n^3 - 48n^2 + 66n - 31 \right) +
\frac{1}{4} \left( n^8 + 8n^7 + 22n^6 + 2n^5 - 98n^4 - 52n^3 + 283n^2 - 190n + 31 \right).$$ -/
theorem D_nine_formula (n : ℕ) :
    D 9 n =
      halfBinom (2 * n) n *
          ((2 * (n : ℚ) - 1) ^ 2 / 4 *
            (12 * (n : ℚ) ^ 3 - 48 * (n : ℚ) ^ 2 + 66 * (n : ℚ) - 31)) +
        1 / 4 * ((n : ℚ) ^ 8 + 8 * (n : ℚ) ^ 7 + 22 * (n : ℚ) ^ 6 + 2 * (n : ℚ) ^ 5 -
          98 * (n : ℚ) ^ 4 - 52 * (n : ℚ) ^ 3 + 283 * (n : ℚ) ^ 2 - 190 * (n : ℚ) + 31) := by
  have h := D_one_add_two_mul_eq_poly 4 n
  rw [show 1 + 2 * 4 = 9 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, ascPochhammer_succ_eval, ascPochhammer_zero,
    descPochhammer_succ_eval, descPochhammer_zero, eval_one, sigma_zero_right, sigma_four_one,
    sigma_four_two, sigma_four_three, sigma_three_one, sigma_three_two, sigma_two_one, sigma_self]
  norm_num
  ring

/-! ### Concrete benchmark evaluations -/

/-- Benchmark evaluation $D_1(2) = 9$. -/
theorem D_one_two : D 1 2 = 9 := by
  rw [D_one_formula, show halfBinom (2 * ((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ) = 35 / 3 from
    halfBinom_four_two]
  norm_num

/-- Benchmark evaluation $D_3(2) = 15$. -/
theorem D_three_two : D 3 2 = 15 := by
  rw [D_three_formula, show halfBinom (2 * ((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ) = 35 / 3 from
    halfBinom_four_two]
  norm_num

/-- Benchmark evaluation $D_5(2) = 39$. -/
theorem D_five_two : D 5 2 = 39 := by
  rw [D_five_formula, show halfBinom (2 * ((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ) = 35 / 3 from
    halfBinom_four_two]
  norm_num

/-- Benchmark evaluation $D_7(2) = 135$. -/
theorem D_seven_two : D 7 2 = 135 := by
  rw [D_seven_formula, show halfBinom (2 * ((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ) = 35 / 3 from
    halfBinom_four_two]
  norm_num

/-- Benchmark evaluation $D_9(2) = 519$. -/
theorem D_nine_two : D 9 2 = 519 := by
  rw [D_nine_formula, show halfBinom (2 * ((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ) = 35 / 3 from
    halfBinom_four_two]
  norm_num

end

end Papers.arxiv_2603_25913
