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
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2603_25913.ConnectionCoeff

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positive Ordinary Binomial Moments

This module formalizes Section 2 of Marta Na Chen and Wenchang Chu, *Summation Formulae for
Binomial Moments* (`arXiv:2603.25913v1`), under standard Lean axioms.

For natural numbers $m, n \in \mathbb{N}$, the positive ordinary binomial moment is defined by
$$A_m(n) := \sum_{k=1}^n \binom{2n}{n - k} k^m.$$
We establish the warm-up evaluations for $A_0(n)$, $A_1(n)$, and $A_2(n)$, prove the general
even-power and odd-power summation formulae in terms of the symmetric connection coefficients
$\sigma_{m,\ell}(n)$ from `Papers.arxiv_2603_25913.ConnectionCoeff`, and derive the explicit
closed-form polynomials for $A_1(n), A_2(n), \dots, A_{10}(n)$ valid for all $n \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2603_25913.A`: the positive ordinary binomial moment $A_m(n)$.
* `Papers.arxiv_2603_25913.A_zero_eq`, `Papers.arxiv_2603_25913.two_mul_A_zero_add_choose`,
  `Papers.arxiv_2603_25913.A_one_eq`, `Papers.arxiv_2603_25913.two_mul_A_one`,
  `Papers.arxiv_2603_25913.A_two_eq`: closed-form evaluations for $m = 0, 1, 2$.
* `Papers.arxiv_2603_25913.A_two_mul_eq`: general even-power formula for $A_{2m}(n)$ ($m > 0$).
* `Papers.arxiv_2603_25913.A_two_formula`, `Papers.arxiv_2603_25913.A_four_formula`,
  `Papers.arxiv_2603_25913.A_six_formula`, `Papers.arxiv_2603_25913.A_eight_formula`,
  `Papers.arxiv_2603_25913.A_ten_formula`: explicit formulas for $A_2, A_4, A_6, A_8, A_{10}$.
* `Papers.arxiv_2603_25913.A_one_add_two_mul_eq`: general odd-power formula for $A_{1+2m}(n)$.
* `Papers.arxiv_2603_25913.A_one_formula`, `Papers.arxiv_2603_25913.A_three_formula`,
  `Papers.arxiv_2603_25913.A_five_formula`, `Papers.arxiv_2603_25913.A_seven_formula`,
  `Papers.arxiv_2603_25913.A_nine_formula`: explicit formulas for $A_1, A_3, A_5, A_7, A_9$.

## Source correspondence

* Section 2 (`Binomial_2n,n-k_=TG.tex`, line 532): `A`, `A_def`, `A_zero_right`, `A_cast_rat`.
* Section 2 (`Binomial_2n,n-k_=TG.tex`, lines 534–550): `A_zero_eq`, `two_mul_A_zero_add_choose`,
  `A_one_eq`, `two_mul_A_one`, `A_two_eq`.
* Section 2.1, Theorem 2 (`Binomial_2n,n-k_=TG.tex`, lines 574–575): `A_two_mul_eq`.
* Section 2.1, Corollary 3 (`Binomial_2n,n-k_=TG.tex`, lines 586–592): `A_two_formula`,
  `A_four_formula`, `A_six_formula`, `A_eight_formula`, `A_ten_formula`.
* Section 2.2, Theorem 4 (`Binomial_2n,n-k_=TG.tex`, lines 613–615): `A_one_add_two_mul_eq`.
* Section 2.2, Corollary 5 (`Binomial_2n,n-k_=TG.tex`, lines 626–632): `A_one_formula`,
  `A_three_formula`, `A_five_formula`, `A_seven_formula`, `A_nine_formula`.
-/

public section

namespace Papers.arxiv_2603_25913

noncomputable section

open Finset Polynomial

/-! ### Definition and basic identities -/

/-- The positive ordinary binomial moment
$$A_m(n) := \sum_{k=1}^n \binom{2n}{n - k} k^m.$$ -/
@[expose] def A (m n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, (2 * n).choose (n - k) * k ^ m

/-- Defining formula for `A`. -/
theorem A_def (m n : ℕ) :
    A m n = ∑ k ∈ Finset.Icc 1 n, (2 * n).choose (n - k) * k ^ m :=
  rfl

/-- At $n = 0$, the sum over $1 \le k \le 0$ is empty, so $A_m(0) = 0$. -/
@[simp, grind =]
theorem A_zero_right (m : ℕ) : A m 0 = 0 := by
  simp [A_def]

/-- Rational-cast expression for `A m n`. -/
theorem A_cast_rat (m n : ℕ) :
    (A m n : ℚ) = ∑ k ∈ Finset.Icc 1 n, ((2 * n).choose (n - k) : ℚ) * (k : ℚ) ^ m := by
  simp [A_def]

/-! ### Warm-up evaluations for $m = 0, 1, 2$ -/

/-- Complementary-binomial identity $2 A_0(n) + \binom{2n}{n} = 2^{2n}$ for all
$n \in \mathbb{N}$. -/
theorem two_mul_A_zero_add_choose (n : ℕ) :
    2 * A 0 n + (2 * n).choose n = 2 ^ (2 * n) := by
  have hlow : ∑ j ∈ Finset.range n, (2 * n).choose j = A 0 n := by
    rw [A_def]
    refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_range] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [show n - (n - j) = j by omega, pow_zero, mul_one]
  have hhigh : ∑ j ∈ Finset.Icc (n + 1) (2 * n), (2 * n).choose j = A 0 n := by
    rw [A_def]
    refine Finset.sum_bij (fun j _ => j - n) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨n + k, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [show n - (j - n) = 2 * n - j by omega, Nat.choose_symm (by omega), pow_zero, mul_one]
  have hdisj : Disjoint (Finset.range (n + 1)) (Finset.Icc (n + 1) (2 * n)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_range] at hj1
    rw [Finset.mem_Icc] at hj2
    omega
  have hunion : Finset.range (2 * n + 1) =
      Finset.range (n + 1) ∪ Finset.Icc (n + 1) (2 * n) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have htot := Nat.sum_range_choose (2 * n)
  rw [hunion, Finset.sum_union hdisj, Finset.sum_range_succ, hlow, hhigh] at htot
  linarith

/-- Closed-form evaluation $A_0(n) = 2^{2n - 1} - \tfrac{1}{2} \binom{2n}{n}$ for all
$n \in \mathbb{N}$. -/
theorem A_zero_eq (n : ℕ) :
    (A 0 n : ℚ) = (2 : ℚ) ^ (2 * (n : ℤ) - 1) - ((2 * n).choose n : ℚ) / 2 := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_A_zero_add_choose n)
  push_cast at h
  have hzpow : (2 : ℚ) ^ (2 * (n : ℤ) - 1) * 2 = (2 : ℚ) ^ (2 * n) := by
    rw [← zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0),
      show 2 * (n : ℤ) - 1 + 1 = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  linarith

/-- Natural-number form $2 A_1(n) = n \binom{2n}{n}$ for all $n \in \mathbb{N}$. -/
theorem two_mul_A_one (n : ℕ) : 2 * A 1 n = n * (2 * n).choose n := by
  cases n with
  | zero => simp
  | succ m =>
    set n := m + 1
    let T : ℕ → ℤ := fun j => if j = 0 then 0 else ((2 * n - 1).choose (j - 1) : ℤ)
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        (2 * k : ℤ) * ((2 * n).choose (n - k) : ℤ) =
          (2 * n : ℤ) * (T (n - k + 1) - T (n - k)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have h1 : (n + k) * (2 * n).choose (n - k) = 2 * n * (2 * n - 1).choose (n - k) := by
        have hsymm : (2 * n).choose (n - k) = (2 * n).choose (n + k) := by
          rw [← Nat.choose_symm (by omega : n + k ≤ 2 * n), show 2 * n - (n + k) = n - k by omega]
        have hsucc := Nat.add_one_mul_choose_eq (2 * n - 1) (n + k - 1)
        rw [show 2 * n - 1 + 1 = 2 * n by omega, show n + k - 1 + 1 = n + k by omega] at hsucc
        rw [hsymm, mul_comm (n + k), ← hsucc,
          Nat.choose_symm_of_eq_add (show 2 * n - 1 = (n + k - 1) + (n - k) by omega)]
      have h2 : ((n - k : ℕ) : ℤ) * ((2 * n).choose (n - k) : ℤ) = (2 * n : ℤ) * T (n - k) := by
        by_cases hkn : k = n
        · subst hkn
          simp [T]
        · have hpos : 0 < n - k := by omega
          have hT : T (n - k) = ((2 * n - 1).choose (n - k - 1) : ℤ) := by
            simp [T, hpos.ne']
          rw [hT]
          have hsucc := Nat.add_one_mul_choose_eq (2 * n - 1) (n - k - 1)
          rw [show 2 * n - 1 + 1 = 2 * n by omega, show n - k - 1 + 1 = n - k by omega] at hsucc
          have hnat :
              (n - k) * (2 * n).choose (n - k) = 2 * n * (2 * n - 1).choose (n - k - 1) := by
            rw [mul_comm, ← hsucc]
          exact_mod_cast hnat
      have hT1 : T (n - k + 1) = ((2 * n - 1).choose (n - k) : ℤ) := by
        simp [T]
      have h1z :
          ((n + k : ℕ) : ℤ) * ((2 * n).choose (n - k) : ℤ) = (2 * n : ℤ) * T (n - k + 1) := by
        rw [hT1]
        exact_mod_cast h1
      have h2k : (2 * k : ℤ) = ((n + k : ℕ) : ℤ) - ((n - k : ℕ) : ℤ) := by
        omega
      rw [h2k, sub_mul, h1z, h2, mul_sub]
    have hsum : (2 * A 1 n : ℤ) = (2 * n : ℤ) * ((2 * n - 1).choose (n - 1) : ℤ) := by
      have hcast : (2 * A 1 n : ℤ) =
          ∑ k ∈ Finset.Icc 1 n, (2 * k : ℤ) * ((2 * n).choose (n - k) : ℤ) := by
        simp only [A_def, pow_one, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hcast, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hbij : ∑ k ∈ Finset.Icc 1 n, (T (n - k + 1) - T (n - k)) =
          ∑ j ∈ Finset.range n, (T (j + 1) - T j) := by
        refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_range]
          omega
        · intro k₁ hk₁ k₂ hk₂ h
          rw [Finset.mem_Icc] at hk₁ hk₂
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          exact ⟨n - j, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro _ _
          rfl
      rw [hbij, Finset.sum_range_sub T n]
      have hTn : T n = ((2 * n - 1).choose (n - 1) : ℤ) := by
        have hn0 : n ≠ 0 := by omega
        simp [T, hn0]
      have hT0 : T 0 = 0 := by simp [T]
      rw [hTn, hT0, sub_zero]
    have hchoose : n * (2 * n).choose n = 2 * n * (2 * n - 1).choose (n - 1) := by
      have hmul := Nat.choose_mul_right (m := 2) (by omega : n ≠ 0)
      rw [hmul]
      ring
    have hchoosez :
        ((n * (2 * n).choose n : ℕ) : ℤ) = (2 * n : ℤ) * ((2 * n - 1).choose (n - 1) : ℤ) := by
      exact_mod_cast hchoose
    exact Int.ofNat.inj (hsum.trans hchoosez.symm)

/-- Closed-form evaluation $A_1(n) = \tfrac{n}{2} \binom{2n}{n}$ for all $n \in \mathbb{N}$. -/
theorem A_one_eq (n : ℕ) :
    (A 1 n : ℚ) = (n : ℚ) / 2 * ((2 * n).choose n : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_A_one n)
  push_cast at h
  linarith

/-- Closed-form evaluation $A_2(n) = 2^{2n - 2} n$ for all $n \in \mathbb{N}$. -/
theorem A_two_eq (n : ℕ) :
    (A 2 n : ℚ) = (2 : ℚ) ^ (2 * (n : ℤ) - 2) * (n : ℚ) := by
  cases n with
  | zero => simp
  | succ m =>
    set n := m + 1
    have hsq : ∀ k : ℕ, (k : ℚ) ^ 2 = (n : ℚ) ^ 2 - ((n : ℚ) + (k : ℚ)) * ((n : ℚ) - (k : ℚ)) :=
      fun _ => by ring
    have hsplit : (A 2 n : ℚ) =
        (n : ℚ) ^ 2 * (A 0 n : ℚ) -
          ∑ k ∈ Finset.Icc 1 n,
            ((2 * n).choose (n - k) : ℚ) * ((n : ℚ) + (k : ℚ)) * ((n : ℚ) - (k : ℚ)) := by
      rw [A_cast_rat, A_cast_rat, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsq k]
      ring
    have hsub_icc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn_notin : n ∉ Finset.Icc 1 (n - 1) := by
      simp only [Finset.mem_Icc, not_and, not_le]
      omega
    have hsub_sum :
        ∑ k ∈ Finset.Icc 1 n,
            ((2 * n).choose (n - k) : ℚ) * ((n : ℚ) + (k : ℚ)) * ((n : ℚ) - (k : ℚ)) =
          2 * (n : ℚ) * (2 * (n : ℚ) - 1) * (A 0 (n - 1) : ℚ) := by
      rw [hsub_icc, Finset.sum_insert hn_notin, sub_self, mul_zero, zero_add, A_cast_rat,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have hpoch := choose_two_mul_mul_descPochhammer_eq (R := ℚ) (n := n) (k := k) (ℓ := 1)
        (by omega)
      simp only [descPochhammer_one, Polynomial.eval_X, mul_one] at hpoch
      have h2 : (descPochhammer ℚ 2).eval (2 * (n : ℚ)) = 2 * (n : ℚ) * (2 * (n : ℚ) - 1) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_eval, descPochhammer_one,
          Polynomial.eval_X]
        norm_num
      rw [h2, show 2 * n - 2 * 1 = 2 * (n - 1) by omega] at hpoch
      rw [hpoch, pow_zero, mul_one]
    have hcent := choose_two_mul_mul_descPochhammer_eq (R := ℚ) (n := n) (k := 0) (ℓ := 1)
      (by omega)
    simp only [descPochhammer_one, Polynomial.eval_X, Nat.cast_zero, add_zero, sub_zero,
      mul_one, Nat.sub_zero] at hcent
    have h2 : (descPochhammer ℚ 2).eval (2 * (n : ℚ)) = 2 * (n : ℚ) * (2 * (n : ℚ) - 1) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_eval, descPochhammer_one,
        Polynomial.eval_X]
      norm_num
    rw [h2, show 2 * n - 2 * 1 = 2 * (n - 1) by omega] at hcent
    have hz1 : (2 : ℚ) ^ (2 * (n : ℤ) - 1) = 2 * (2 : ℚ) ^ (2 * (n : ℤ) - 2) := by
      rw [mul_comm (2 : ℚ), ← zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0)]
      ring_nf
    have hz2 : (2 : ℚ) ^ (2 * ((n - 1 : ℕ) : ℤ) - 1) =
        (1 / 2 : ℚ) * (2 : ℚ) ^ (2 * (n : ℤ) - 2) := by
      have hexp : 2 * ((n - 1 : ℕ) : ℤ) - 1 = (2 * (n : ℤ) - 2) + (-1 : ℤ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        ring
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), mul_comm]
      norm_num
    rw [hsplit, hsub_sum, A_zero_eq n, A_zero_eq (n - 1), hz1, hz2]
    linear_combination -((1 / 2 : ℚ) * hcent)

/-! ### General even-power moments -/

/-- Auxiliary reduction for the inner sum of even-power moments, including the half-weighted
central term at $k = 0$:
$$\sum_{k=1}^n \binom{2n}{n - k} \langle n + k \rangle_\ell \langle n - k \rangle_\ell +
\tfrac{1}{2} \binom{2n}{n} \langle n \rangle_\ell^2 =
2^{2n - 2\ell - 1} \langle 2n \rangle_{2\ell}.$$ -/
private theorem sum_choose_mul_descPochhammer_add_central (n ℓ : ℕ) :
    (∑ k ∈ Finset.Icc 1 n,
        ((2 * n).choose (n - k) : ℚ) * (descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
          (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ))) +
      (1 / 2 : ℚ) * ((2 * n).choose n : ℚ) * (descPochhammer ℚ ℓ).eval (n : ℚ) *
        (descPochhammer ℚ ℓ).eval (n : ℚ) =
      (2 : ℚ) ^ (2 * (n : ℤ) - 2 * (ℓ : ℤ) - 1) *
        (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) := by
  by_cases hℓn : ℓ ≤ n
  · have htail : ∀ k ∈ Finset.Icc 1 n,
        ((2 * n).choose (n - k) : ℚ) * (descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
            (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ)) =
          if k ≤ n - ℓ then
            (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
              ((2 * (n - ℓ)).choose ((n - ℓ) - k) : ℚ)
          else 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      split_ifs with hkle
      · have hpoch := choose_two_mul_mul_descPochhammer_eq (R := ℚ) (n := n) (k := k) (ℓ := ℓ)
          (by omega)
        rw [show 2 * n - 2 * ℓ = 2 * (n - ℓ) by omega,
          show n - ℓ - k = (n - ℓ) - k by rfl] at hpoch
        exact hpoch
      · have hcast : (n : ℚ) - (k : ℚ) = ((n - k : ℕ) : ℚ) := (Nat.cast_sub hk.2).symm
        rw [hcast, descPochhammer_eval_eq_descFactorial,
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero]
    have hsum_restrict :
        ∑ k ∈ Finset.Icc 1 n,
            ((2 * n).choose (n - k) : ℚ) * (descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
              (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ)) =
          (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) * (A 0 (n - ℓ) : ℚ) := by
      rw [Finset.sum_congr rfl htail]
      have hsub : Finset.Icc 1 (n - ℓ) ⊆ Finset.Icc 1 n := by
        intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        omega
      rw [← Finset.sum_filter, show (Finset.Icc 1 n).filter (fun k => k ≤ n - ℓ) =
          Finset.Icc 1 (n - ℓ) by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega, A_cast_rat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_zero, mul_one]
    have hcent := choose_two_mul_mul_descPochhammer_eq (R := ℚ) (n := n) (k := 0) (ℓ := ℓ)
      (by omega)
    simp only [Nat.cast_zero, add_zero, sub_zero, Nat.sub_zero] at hcent
    rw [show 2 * n - 2 * ℓ = 2 * (n - ℓ) by omega] at hcent
    have hA0 := congrArg (Nat.cast (R := ℚ)) (two_mul_A_zero_add_choose (n - ℓ))
    push_cast at hA0
    have hzpow : (2 : ℚ) ^ (2 * (n : ℤ) - 2 * (ℓ : ℤ) - 1) =
        (2 : ℚ) ^ (2 * (n - ℓ)) / 2 := by
      have hexp : 2 * (n : ℤ) - 2 * (ℓ : ℤ) - 1 = ((2 * (n - ℓ) : ℕ) : ℤ) + (-1 : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_two, Nat.cast_sub hℓn]
        ring
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, div_eq_mul_inv]
      norm_num
    rw [hsum_restrict, hzpow]
    linear_combination (1 / 2 : ℚ) * hcent +
      (1 / 2 : ℚ) * (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) * hA0
  · have hnlt : n < ℓ := Nat.lt_of_not_ge hℓn
    have hzero1 : ∀ k ∈ Finset.Icc 1 n,
        ((2 * n).choose (n - k) : ℚ) * (descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
          (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ)) = 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hcast : (n : ℚ) - (k : ℚ) = ((n - k : ℕ) : ℚ) := (Nat.cast_sub hk.2).symm
      rw [hcast, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero]
    have hzero0 : (descPochhammer ℚ ℓ).eval (n : ℚ) = 0 := by
      rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr hnlt,
        Nat.cast_zero]
    have hzero2 : (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) = 0 := by
      have hcast : 2 * (n : ℚ) = ((2 * n : ℕ) : ℚ) := by push_cast; rfl
      rw [hcast, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero]
    rw [Finset.sum_eq_zero hzero1, hzero0, hzero2]
    ring

/-- General even-power moment formula for $0 < m$ and $n \in \mathbb{N}$:
$$A_{2m}(n) = \sum_{\ell=0}^m (-1)^\ell 2^{2n - 2\ell - 1} \langle 2n \rangle_{2\ell}
\sigma_{m,\ell}(n).$$ -/
theorem A_two_mul_eq {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (A (2 * m) n : ℚ) =
      ∑ ℓ ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ ℓ * (2 : ℚ) ^ (2 * (n : ℤ) - 2 * (ℓ : ℤ) - 1) *
          (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) * sigma m ℓ (n : ℚ) := by
  have hzero_pow : (0 : ℚ) ^ (2 * m) = 0 := zero_pow (by omega)
  have h0 : (0 : ℚ) =
      ∑ ℓ ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ ℓ * sigma m ℓ (n : ℚ) *
          ((descPochhammer ℚ ℓ).eval (n : ℚ) * (descPochhammer ℚ ℓ).eval (n : ℚ)) := by
    have h := eq_sum_descPochhammer_sigma_nat (R := ℚ) m n 0
    rw [hzero_pow, add_zero, sub_zero] at h
    rw [h]
    refine Finset.sum_congr rfl fun ℓ _ => by ring
  have hmain : (A (2 * m) n : ℚ) =
      ∑ ℓ ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ ℓ * sigma m ℓ (n : ℚ) *
          (∑ k ∈ Finset.Icc 1 n,
            ((2 * n).choose (n - k) : ℚ) * (descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
              (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ))) := by
    rw [A_cast_rat]
    have hexp : ∀ k ∈ Finset.Icc 1 n,
        ((2 * n).choose (n - k) : ℚ) * (k : ℚ) ^ (2 * m) =
          ∑ ℓ ∈ Finset.range (m + 1),
            (-1 : ℚ) ^ ℓ * sigma m ℓ (n : ℚ) *
              (((2 * n).choose (n - k) : ℚ) * (descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
                (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ))) := by
      intro k _
      rw [eq_sum_descPochhammer_sigma_nat (R := ℚ) m n (k : ℚ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => by rw [Finset.mul_sum]
  have hadd : (A (2 * m) n : ℚ) =
      (A (2 * m) n : ℚ) + (1 / 2 : ℚ) * ((2 * n).choose n : ℚ) * (0 : ℚ) := by
    ring
  rw [hadd]
  nth_rw 1 [h0]
  rw [hmain, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hred := sum_choose_mul_descPochhammer_add_central n ℓ
  calc
    (-1 : ℚ) ^ ℓ * sigma m ℓ (n : ℚ) *
          (∑ k ∈ Finset.Icc 1 n,
            ((2 * n).choose (n - k) : ℚ) * (descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
              (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ))) +
        (1 / 2 : ℚ) * ((2 * n).choose n : ℚ) *
          ((-1 : ℚ) ^ ℓ * sigma m ℓ (n : ℚ) *
            ((descPochhammer ℚ ℓ).eval (n : ℚ) * (descPochhammer ℚ ℓ).eval (n : ℚ)))
      = (-1 : ℚ) ^ ℓ * sigma m ℓ (n : ℚ) *
          ((∑ k ∈ Finset.Icc 1 n,
            ((2 * n).choose (n - k) : ℚ) * (descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
              (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ))) +
            (1 / 2 : ℚ) * ((2 * n).choose n : ℚ) * (descPochhammer ℚ ℓ).eval (n : ℚ) *
              (descPochhammer ℚ ℓ).eval (n : ℚ)) := by ring
    _ = (-1 : ℚ) ^ ℓ * sigma m ℓ (n : ℚ) *
          ((2 : ℚ) ^ (2 * (n : ℤ) - 2 * (ℓ : ℤ) - 1) *
            (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ))) := by rw [hred]
    _ = (-1 : ℚ) ^ ℓ * (2 : ℚ) ^ (2 * (n : ℤ) - 2 * (ℓ : ℤ) - 1) *
          (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) * sigma m ℓ (n : ℚ) := by ring

/-! ### Explicit `sigma` evaluations for small $m$ -/

private theorem sigma_two_one {R : Type*} [CommRing R] (y : R) :
    sigma 2 1 y = y ^ 2 + (y - 1) ^ 2 := by
  rw [sigma_recurrence 1 0 y, sigma_zero_right, sigma_self]
  push_cast; ring

private theorem sigma_three_one {R : Type*} [CommRing R] (y : R) :
    sigma 3 1 y = y ^ 4 + (y - 1) ^ 2 * (y ^ 2 + (y - 1) ^ 2) := by
  rw [sigma_recurrence 2 0 y, sigma_zero_right, sigma_two_one]
  push_cast; ring

private theorem sigma_three_two {R : Type*} [CommRing R] (y : R) :
    sigma 3 2 y = y ^ 2 + (y - 1) ^ 2 + (y - 2) ^ 2 := by
  rw [sigma_recurrence 2 1 y, sigma_two_one, sigma_self]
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

private theorem sigma_five_one {R : Type*} [CommRing R] (y : R) :
    sigma 5 1 y = y ^ 8 + (y - 1) ^ 2 * sigma 4 1 y := by
  rw [sigma_recurrence 4 0 y, sigma_zero_right]
  push_cast; ring

private theorem sigma_five_two {R : Type*} [CommRing R] (y : R) :
    sigma 5 2 y = sigma 4 1 y + (y - 2) ^ 2 * sigma 4 2 y := by
  rw [sigma_recurrence 4 1 y]
  push_cast; ring

private theorem sigma_five_three {R : Type*} [CommRing R] (y : R) :
    sigma 5 3 y = sigma 4 2 y + (y - 3) ^ 2 * sigma 4 3 y := by
  rw [sigma_recurrence 4 2 y]
  push_cast; ring

private theorem sigma_five_four {R : Type*} [CommRing R] (y : R) :
    sigma 5 4 y = sigma 4 3 y + (y - 4) ^ 2 := by
  rw [sigma_recurrence 4 3 y, sigma_self]
  push_cast; ring

private theorem zpow_two_sub_factor (n : ℕ) (m : ℤ) (ℓ : ℕ) :
    (2 : ℚ) ^ (2 * (n : ℤ) - 2 * (ℓ : ℤ) - 1) =
      (2 : ℚ) ^ (2 * (n : ℤ) - (m + 1)) * (2 : ℚ) ^ (m - 2 * (ℓ : ℤ)) := by
  rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  congr 1
  ring

/-! ### Explicit even-power summation formulae -/

/-- Explicit closed formula $A_2(n) = 2^{2n - 2} n$ for all $n \in \mathbb{N}$. -/
theorem A_two_formula (n : ℕ) :
    (A 2 n : ℚ) = (2 : ℚ) ^ (2 * (n : ℤ) - 2) * (n : ℚ) :=
  A_two_eq n

/-- Explicit closed formula $A_4(n) = 2^{2n - 3} n (3n - 1)$ for all $n \in \mathbb{N}$. -/
theorem A_four_formula (n : ℕ) :
    (A 4 n : ℚ) = (2 : ℚ) ^ (2 * (n : ℤ) - 3) * (n : ℚ) * (3 * (n : ℚ) - 1) := by
  have h := A_two_mul_eq (by decide : 0 < 2) n
  rw [show 2 * 2 = 4 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [zpow_two_sub_factor n 2 0, zpow_two_sub_factor n 2 1, zpow_two_sub_factor n 2 2]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one,
    descPochhammer_zero, Polynomial.eval_one, descPochhammer_eval_eq_prod_range,
    Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  simp only [sigma_zero_right, sigma_two_one, sigma_self]
  norm_num
  ring

/-- Explicit closed formula $A_6(n) = 2^{2n - 4} n (15n^2 - 15n + 4)$ for all $n \in \mathbb{N}$. -/
theorem A_six_formula (n : ℕ) :
    (A 6 n : ℚ) =
      (2 : ℚ) ^ (2 * (n : ℤ) - 4) * (n : ℚ) * (15 * (n : ℚ) ^ 2 - 15 * (n : ℚ) + 4) := by
  have h := A_two_mul_eq (by decide : 0 < 3) n
  rw [show 2 * 3 = 6 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [zpow_two_sub_factor n 3 0, zpow_two_sub_factor n 3 1, zpow_two_sub_factor n 3 2,
    zpow_two_sub_factor n 3 3]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one,
    descPochhammer_zero, Polynomial.eval_one, descPochhammer_eval_eq_prod_range,
    Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  simp only [sigma_zero_right, sigma_three_one, sigma_three_two, sigma_self]
  norm_num
  ring

/-- Explicit closed formula $A_8(n) = 2^{2n - 5} n (105n^3 - 210n^2 + 147n - 34)$ for all
$n \in \mathbb{N}$. -/
theorem A_eight_formula (n : ℕ) :
    (A 8 n : ℚ) =
      (2 : ℚ) ^ (2 * (n : ℤ) - 5) * (n : ℚ) *
        (105 * (n : ℚ) ^ 3 - 210 * (n : ℚ) ^ 2 + 147 * (n : ℚ) - 34) := by
  have h := A_two_mul_eq (by decide : 0 < 4) n
  rw [show 2 * 4 = 8 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [zpow_two_sub_factor n 4 0, zpow_two_sub_factor n 4 1, zpow_two_sub_factor n 4 2,
    zpow_two_sub_factor n 4 3, zpow_two_sub_factor n 4 4]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one,
    descPochhammer_zero, Polynomial.eval_one, descPochhammer_eval_eq_prod_range,
    Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  simp only [sigma_zero_right, sigma_four_one, sigma_four_two, sigma_four_three, sigma_three_two,
    sigma_three_one, sigma_self]
  norm_num
  ring

/-- Explicit closed formula $A_{10}(n) = 2^{2n - 6} n (945n^4 - 3150n^3 + 4095n^2 - 2370n + 496)$
for all $n \in \mathbb{N}$. -/
theorem A_ten_formula (n : ℕ) :
    (A 10 n : ℚ) =
      (2 : ℚ) ^ (2 * (n : ℤ) - 6) * (n : ℚ) *
        (945 * (n : ℚ) ^ 4 - 3150 * (n : ℚ) ^ 3 + 4095 * (n : ℚ) ^ 2 -
          2370 * (n : ℚ) + 496) := by
  have h := A_two_mul_eq (by decide : 0 < 5) n
  rw [show 2 * 5 = 10 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [zpow_two_sub_factor n 5 0, zpow_two_sub_factor n 5 1, zpow_two_sub_factor n 5 2,
    zpow_two_sub_factor n 5 3, zpow_two_sub_factor n 5 4, zpow_two_sub_factor n 5 5]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one,
    descPochhammer_zero, Polynomial.eval_one, descPochhammer_eval_eq_prod_range,
    Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  simp only [sigma_zero_right, sigma_five_one, sigma_five_two, sigma_five_three, sigma_five_four,
    sigma_four_one, sigma_four_two, sigma_four_three, sigma_three_one, sigma_three_two,
    sigma_self]
  norm_num
  ring

/-! ### General odd-power moments -/

/-- Auxiliary reduction for the inner sum of odd-power moments:
$$\sum_{k=1}^n k \binom{2n}{n - k} \langle n + k \rangle_\ell \langle n - k \rangle_\ell =
\frac{1}{2} \binom{2n}{n} \langle n \rangle_\ell \langle n \rangle_{\ell + 1}.$$ -/
private theorem sum_mul_choose_mul_descPochhammer (n ℓ : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        (k : ℚ) * ((2 * n).choose (n - k) : ℚ) *
          (descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
          (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ)) =
      ((2 * n).choose n : ℚ) / 2 * (descPochhammer ℚ ℓ).eval (n : ℚ) *
        (descPochhammer ℚ (ℓ + 1)).eval (n : ℚ) := by
  by_cases hℓn : ℓ ≤ n
  · have htail : ∀ k ∈ Finset.Icc 1 n,
        (k : ℚ) * ((2 * n).choose (n - k) : ℚ) *
            (descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
            (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ)) =
          if k ≤ n - ℓ then
            (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
              (((2 * (n - ℓ)).choose ((n - ℓ) - k) : ℚ) * (k : ℚ) ^ 1)
          else 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      split_ifs with hkle
      · have hpoch := choose_two_mul_mul_descPochhammer_eq (R := ℚ) (n := n) (k := k) (ℓ := ℓ)
          (by omega)
        rw [show 2 * n - 2 * ℓ = 2 * (n - ℓ) by omega] at hpoch
        calc
          (k : ℚ) * ((2 * n).choose (n - k) : ℚ) *
              (descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
              (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ))
            = (((2 * n).choose (n - k) : ℚ) *
                (descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
                (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ))) * (k : ℚ) := by ring
          _ = (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
                ((2 * (n - ℓ)).choose (n - ℓ - k) : ℚ) * (k : ℚ) := by rw [hpoch]
          _ = (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
                (((2 * (n - ℓ)).choose ((n - ℓ) - k) : ℚ) * (k : ℚ) ^ 1) := by
              rw [pow_one]; ring
      · have hcast : (n : ℚ) - (k : ℚ) = ((n - k : ℕ) : ℚ) := (Nat.cast_sub hk.2).symm
        rw [hcast, descPochhammer_eval_eq_descFactorial,
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero]
    rw [Finset.sum_congr rfl htail, ← Finset.sum_filter,
      show (Finset.Icc 1 n).filter (fun k => k ≤ n - ℓ) = Finset.Icc 1 (n - ℓ) by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega,
      ← Finset.mul_sum, ← A_cast_rat 1 (n - ℓ), A_one_eq (n - ℓ)]
    have hcent := choose_two_mul_mul_descPochhammer_eq (R := ℚ) (n := n) (k := 0) (ℓ := ℓ)
      (by omega)
    simp only [Nat.cast_zero, add_zero, sub_zero, Nat.sub_zero] at hcent
    rw [show 2 * n - 2 * ℓ = 2 * (n - ℓ) by omega] at hcent
    rw [descPochhammer_succ_eval, Nat.cast_sub hℓn]
    calc
      (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
          (((n : ℚ) - (ℓ : ℚ)) / 2 * ((2 * (n - ℓ)).choose (n - ℓ) : ℚ))
        = ((n : ℚ) - (ℓ : ℚ)) / 2 *
            ((descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ)) *
              ((2 * (n - ℓ)).choose (n - ℓ) : ℚ)) := by ring
      _ = ((n : ℚ) - (ℓ : ℚ)) / 2 *
            (((2 * n).choose n : ℚ) * (descPochhammer ℚ ℓ).eval (n : ℚ) *
              (descPochhammer ℚ ℓ).eval (n : ℚ)) := by rw [← hcent]
      _ = ((2 * n).choose n : ℚ) / 2 * (descPochhammer ℚ ℓ).eval (n : ℚ) *
            ((descPochhammer ℚ ℓ).eval (n : ℚ) * ((n : ℚ) - (ℓ : ℚ))) := by ring
  · have hnlt : n < ℓ := Nat.lt_of_not_ge hℓn
    have hzero1 : ∀ k ∈ Finset.Icc 1 n,
        (k : ℚ) * ((2 * n).choose (n - k) : ℚ) *
          (descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
          (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ)) = 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hcast : (n : ℚ) - (k : ℚ) = ((n - k : ℕ) : ℚ) := (Nat.cast_sub hk.2).symm
      rw [hcast, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero]
    have hzero2 : (descPochhammer ℚ (ℓ + 1)).eval (n : ℚ) = 0 := by
      rw [descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero]
    rw [Finset.sum_eq_zero hzero1, hzero2, mul_zero]

/-- General odd-power moment formula for all $m, n \in \mathbb{N}$:
$$A_{1 + 2m}(n) = \frac{1}{2} \binom{2n}{n} \sum_{\ell=0}^m (-1)^\ell \langle n \rangle_\ell
\langle n \rangle_{\ell + 1} \sigma_{m,\ell}(n).$$ -/
theorem A_one_add_two_mul_eq (m n : ℕ) :
    (A (1 + 2 * m) n : ℚ) =
      ((2 * n).choose n : ℚ) / 2 *
        ∑ ℓ ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ ℓ * (descPochhammer ℚ ℓ).eval (n : ℚ) *
            (descPochhammer ℚ (ℓ + 1)).eval (n : ℚ) * sigma m ℓ (n : ℚ) := by
  rw [A_cast_rat]
  have hexp : ∀ k ∈ Finset.Icc 1 n,
      ((2 * n).choose (n - k) : ℚ) * (k : ℚ) ^ (1 + 2 * m) =
        ∑ ℓ ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ ℓ * sigma m ℓ (n : ℚ) *
            ((k : ℚ) * ((2 * n).choose (n - k) : ℚ) *
              (descPochhammer ℚ ℓ).eval ((n : ℚ) + (k : ℚ)) *
              (descPochhammer ℚ ℓ).eval ((n : ℚ) - (k : ℚ))) := by
    intro k _
    rw [pow_add, pow_one, eq_sum_descPochhammer_sigma_nat (R := ℚ) m n (k : ℚ), Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [← Finset.mul_sum, sum_mul_choose_mul_descPochhammer n ℓ]
  ring

/-! ### Explicit odd-power summation formulae -/

/-- Explicit closed formula $A_1(n) = \tfrac{n}{2} \binom{2n}{n}$ for all $n \in \mathbb{N}$. -/
theorem A_one_formula (n : ℕ) :
    (A 1 n : ℚ) = (n : ℚ) / 2 * ((2 * n).choose n : ℚ) :=
  A_one_eq n

/-- Explicit closed formula $A_3(n) = \tfrac{n^2}{2} \binom{2n}{n}$ for all $n \in \mathbb{N}$. -/
theorem A_three_formula (n : ℕ) :
    (A 3 n : ℚ) = (n : ℚ) ^ 2 / 2 * ((2 * n).choose n : ℚ) := by
  have h := A_one_add_two_mul_eq 1 n
  rw [show 1 + 2 * 1 = 3 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [Nat.cast_zero, Nat.cast_one, descPochhammer_zero, Polynomial.eval_one,
    descPochhammer_eval_eq_prod_range, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty, one_mul]
  simp only [sigma_zero_right, sigma_self]
  ring

/-- Explicit closed formula $A_5(n) = \tfrac{n^2}{2} \binom{2n}{n} (2n - 1)$ for all
$n \in \mathbb{N}$. -/
theorem A_five_formula (n : ℕ) :
    (A 5 n : ℚ) = (n : ℚ) ^ 2 / 2 * ((2 * n).choose n : ℚ) * (2 * (n : ℚ) - 1) := by
  have h := A_one_add_two_mul_eq 2 n
  rw [show 1 + 2 * 2 = 5 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, descPochhammer_zero, Polynomial.eval_one,
    descPochhammer_eval_eq_prod_range, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty, one_mul]
  simp only [sigma_zero_right, sigma_two_one, sigma_self]
  ring

/-- Explicit closed formula $A_7(n) = \tfrac{n^2}{2} \binom{2n}{n} (6n^2 - 8n + 3)$ for all
$n \in \mathbb{N}$. -/
theorem A_seven_formula (n : ℕ) :
    (A 7 n : ℚ) =
      (n : ℚ) ^ 2 / 2 * ((2 * n).choose n : ℚ) *
        (6 * (n : ℚ) ^ 2 - 8 * (n : ℚ) + 3) := by
  have h := A_one_add_two_mul_eq 3 n
  rw [show 1 + 2 * 3 = 7 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, descPochhammer_zero, Polynomial.eval_one,
    descPochhammer_eval_eq_prod_range, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty, one_mul]
  simp only [sigma_zero_right, sigma_three_one, sigma_three_two, sigma_self]
  ring

/-- Explicit closed formula $A_9(n) = \tfrac{n^2}{2} \binom{2n}{n} (24n^3 - 60n^2 + 54n - 17)$ for
all $n \in \mathbb{N}$. -/
theorem A_nine_formula (n : ℕ) :
    (A 9 n : ℚ) =
      (n : ℚ) ^ 2 / 2 * ((2 * n).choose n : ℚ) *
        (24 * (n : ℚ) ^ 3 - 60 * (n : ℚ) ^ 2 + 54 * (n : ℚ) - 17) := by
  have h := A_one_add_two_mul_eq 4 n
  rw [show 1 + 2 * 4 = 9 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, descPochhammer_zero, Polynomial.eval_one,
    descPochhammer_eval_eq_prod_range, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty, one_mul]
  simp only [sigma_zero_right, sigma_four_one, sigma_four_two, sigma_four_three, sigma_three_two,
    sigma_three_one, sigma_self]
  ring

end

end Papers.arxiv_2603_25913
