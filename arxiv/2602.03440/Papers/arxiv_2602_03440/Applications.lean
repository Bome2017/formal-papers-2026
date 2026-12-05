module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Levent Kargın, Merve Mutluer, "A New
   Expression for the Bernoulli Numbers and its Applications", arXiv:2602.03440,
   https://arxiv.org/abs/2602.03440. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Harmonic.Defs
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import Papers.arxiv_2602_03440.Preliminaries

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
import Mathlib.Tactic
import Papers.arxiv_2602_03440.MainTheorem

/-!
# Applications of the Bernoulli–Stirling–Harmonic Identity

This module formalizes the polynomial, binomial–harmonic, and Euler-polynomial recurrence
applications of Kargın and Mutluer's Bernoulli–Stirling–Harmonic identity (`KM-arxiv.tex`,
Section 2, lines 234–392):

1. **Polynomial identity and linear Bernoulli recurrences**: the general commutative
   $\mathbb{Q}$-algebra and complex polynomial identity expressing
   $\sum_{j=1}^n (\binom{n}{j} - 1) \frac{B_j}{j} x^{n - j}$ in terms of `Hw n x` and $H_n x^n$,
   Agoh's binomial–harmonic identity, the closed evaluation of `Hw n (m : R)` for natural numbers
   $m \in \mathbb{N}$, Agoh's linear recurrence for Bernoulli numbers, and its alternating and
   dyadic corollaries.
2. **Euler polynomial bridge and alternating binomial recurrence**: the formal power-series relation
   expressing $(-1)^n 2^n {}_H w_n^{(-1/2)}$ in terms of $E_k(1)$, endpoint formulas for
   `Polynomial.euler`, and the recurrence $\sum_{j=1}^n (\binom{n}{j} + 1)\frac{B_j}{j}(1 - 2^j)
   = 1$.

## Main declarations

- `Papers.arxiv_2602_03440.sum_choose_sub_one_mul_bernoulli_div_mul_X_pow_eq`,
  `Papers.arxiv_2602_03440.sum_choose_sub_one_mul_bernoulli_div_eq_Hw`,
  `Papers.arxiv_2602_03440.sum_choose_sub_one_mul_bernoulli_div_eq_Hw_complex`
- `Papers.arxiv_2602_03440.sum_choose_mul_harmonic_mul_sub_one_pow`,
  `Papers.arxiv_2602_03440.Hw_natCast_eq`, `Papers.arxiv_2602_03440.corollary1`,
  `Papers.arxiv_2602_03440.sum_neg_one_pow_choose_sub_one_bernoulli_mul_pow`,
  `Papers.arxiv_2602_03440.sum_neg_one_pow_choose_sub_one_bernoulli_div`,
  `Papers.arxiv_2602_03440.Hw_neg_one_eq`,
  `Papers.arxiv_2602_03440.sum_choose_sub_one_bernoulli_div_one_sub_two_neg_pow`
- `Papers.arxiv_2602_03440.euler_eval_zero_eq`,
  `Papers.arxiv_2602_03440.euler_eval_one_eq_neg_eval_zero`,
  `Papers.arxiv_2602_03440.euler_eval_one_eq`,
  `Papers.arxiv_2602_03440.not_euler_eval_one_eq_neg_eval_zero_zero`,
  `Papers.arxiv_2602_03440.Hw_neg_half_eq_sum_euler`,
  `Papers.arxiv_2602_03440.sum_neg_one_pow_choose_sub_one_bernoulli_div_mul_two_pow`,
  `Papers.arxiv_2602_03440.sum_choose_bernoulli_mul_two_pow_sub_one_eq`,
  `Papers.arxiv_2602_03440.corollary2`

## Source correspondence

- `KM-arxiv.tex`, Eq. `\eqref{9}` (L241–252):
  `sum_choose_sub_one_mul_bernoulli_div_mul_X_pow_eq`,
  `sum_choose_sub_one_mul_bernoulli_div_eq_Hw`,
  `sum_choose_sub_one_mul_bernoulli_div_eq_Hw_complex`.
- Eq. `\eqref{11}` (L292–293), L303–304, and Corollary `\ref{cor1}` / Eq. `\eqref{12}` (L259–307):
  `sum_choose_mul_harmonic_mul_sub_one_pow`, `Hw_natCast_eq`, `corollary1`.
- L311–325: `sum_neg_one_pow_choose_sub_one_bernoulli_mul_pow`,
  `sum_neg_one_pow_choose_sub_one_bernoulli_div`, `Hw_neg_one_eq`,
  `sum_choose_sub_one_bernoulli_div_one_sub_two_neg_pow`.
- Corollary `\eqref{16}` and Eq. `\eqref{15}` (L330–392):
  `euler_eval_zero_eq`, `euler_eval_one_eq_neg_eval_zero`, `euler_eval_one_eq`,
  `not_euler_eval_one_eq_neg_eval_zero_zero`, `Hw_neg_half_eq_sum_euler`,
  `sum_neg_one_pow_choose_sub_one_bernoulli_div_mul_two_pow`,
  `sum_choose_bernoulli_mul_two_pow_sub_one_eq`, `corollary2`.

## Formalization Notes

- In `KM-arxiv.tex` (`arXiv:2602.03440`), Eq. `\eqref{15}` (L377) writes
  $E_k(1) = -E_k(0) = 2(2^{k+1}-1)\frac{B_{k+1}}{k+1}$ without restricting $k \ge 1$, even though
  the index $k$ ranges from $0$ to $n - 1$ immediately above (L373) and $k = 0$ is also invoked at
  L638–640. At $k = 0$, $E_0(X) = 1$, so $E_0(1) = 1 \neq -1 = -E_0(0)$
  (`not_euler_eval_one_eq_neg_eval_zero_zero`); the first equality $E_k(1) = -E_k(0)$ holds for
  all $k \ge 1$ (`euler_eval_one_eq_neg_eval_zero`), while $-E_k(0) =
  2(2^{k+1}-1)\frac{B_{k+1}}{k+1}$ holds for all $k \ge 0$ (`euler_eval_zero_eq`). The subsequent
  identity at L382–384 remains true for all $n \ge 1$ because its right-hand side $2n - H_n$
  accounts for the $+2n$ contribution from $E_0(1) = 1$.
-/

@[expose] public section

namespace Papers.arxiv_2602_03440

open Finset Polynomial
open scoped PowerSeries

/-! ### Shared Private Helpers -/

private lemma sum_range_shift_Icc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range n, f (k + 1) = ∑ k ∈ Finset.Icc 1 n, f k := by
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
      by have := Finset.mem_Icc.mp hk; omega⟩)
    (fun _ _ ↦ rfl)

private lemma sum_Icc_shift_succ {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc (a + 1) (b + 1), f k = ∑ r ∈ Finset.Icc a b, f (r + 1) := by
  symm
  refine Finset.sum_bij (fun r _ ↦ r + 1)
    (fun r hr ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
      exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun _ _ ↦ rfl)

private lemma Icc_zero_eq_range (m : ℕ) : Finset.Icc 0 m = Finset.range (m + 1) := by
  ext k
  simp [Finset.mem_Icc, Finset.mem_range]

private lemma neg_one_pow_mul_sub {R : Type*} [Ring R] {j n : ℕ} (h : j ≤ n) :
    (-1 : R) ^ n * (-1 : R) ^ (n - j) = (-1 : R) ^ j := by
  rw [← pow_add, show n + (n - j) = 2 * (n - j) + j by omega, pow_add, pow_mul]
  norm_num

private lemma neg_one_pow_mul_self {R : Type*} [Ring R] (n : ℕ) :
    (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma harmonic_one_eq : harmonic 1 = 1 := by
  simp [harmonic_succ]

private lemma aeval_Hw_X {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    Polynomial.aeval x (Hw n (X : ℚ[X])) = Hw n x := by
  rw [← AlgHom.coe_toRingHom, Hw_map]
  simp

/-! ### 1. Polynomial Identity and Binomial–Harmonic Applications -/

section PolynomialAndCorollary1

private lemma Hw_X_eq_sum_bernoulliHarmonicSum (n : ℕ) :
    Hw n (X : ℚ[X]) =
      ∑ j ∈ Finset.Icc 1 n, C (bernoulliHarmonicSum n j) * (X : ℚ[X]) ^ j := by
  rw [Hw_def]
  simp_rw [Polynomial.aeval_X_left_apply, Polynomial.algebraMap_eq, ← C_eq_natCast,
    descPochhammer_eq_sum_C_signedStirlingFirst]
  have hterm :
      (∑ k ∈ Finset.Icc 1 n, C (Nat.stirlingSecond n k : ℚ) *
          (∑ j ∈ Finset.range (k + 1), C (Nat.signedStirlingFirst k j : ℚ) * X ^ j) *
          C (harmonic k)) =
        ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (n + 1),
          C ((Nat.stirlingSecond n k : ℚ) * (Nat.signedStirlingFirst k j : ℚ) *
            harmonic k) * X ^ j := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [Finset.mul_sum, Finset.sum_mul]
    have hsub :
        (∑ j ∈ Finset.range (k + 1),
          C (Nat.stirlingSecond n k : ℚ) * (C (Nat.signedStirlingFirst k j : ℚ) * X ^ j) *
            C (harmonic k)) =
          ∑ j ∈ Finset.range (n + 1),
            C (Nat.stirlingSecond n k : ℚ) * (C (Nat.signedStirlingFirst k j : ℚ) * X ^ j) *
              C (harmonic k) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn)) fun j hj hjk ↦ ?_
      rw [Finset.mem_range] at hj hjk
      simp [Nat.signedStirlingFirst_eq_zero_of_lt (by omega : k < j)]
    rw [hsub]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul]; ring
  rw [hterm, Finset.sum_comm, Finset.sum_range_succ']
  have hzero :
      (∑ k ∈ Finset.Icc 1 n,
        C ((Nat.stirlingSecond n k : ℚ) * (Nat.signedStirlingFirst k 0 : ℚ) * harmonic k) *
          X ^ 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
    simp [Nat.signedStirlingFirst_succ_zero]
  rw [hzero, add_zero, sum_range_shift_Icc n (fun j ↦ ∑ k ∈ Finset.Icc 1 n,
    C ((Nat.stirlingSecond n k : ℚ) * (Nat.signedStirlingFirst k j : ℚ) * harmonic k) * X ^ j)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
  rw [← Finset.sum_mul, ← map_sum, bernoulliHarmonicSum_def]
  congr 2
  have hsub :
      (∑ k ∈ Finset.Icc j n, (-1 : ℚ) ^ (k - j) * (Nat.stirlingSecond n k : ℚ) *
          (Nat.stirlingFirst k j : ℚ) * harmonic k) =
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k - j) * (Nat.stirlingSecond n k : ℚ) *
          (Nat.stirlingFirst k j : ℚ) * harmonic k := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left hj1) fun k hk hkj ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hk hkj
    simp [Nat.stirlingFirst_eq_zero_of_lt (by omega : k < j)]
  rw [hsub]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.signedStirlingFirst_def]; push_cast; ring

/-- Polynomial identity in $\mathbb{Q}[X]$ corresponding to the Bernoulli–Stirling–Harmonic
expansion: for every $n \ge 1$,
$\sum_{j=1}^n \left(\binom{n}{j} - 1\right) \frac{B_j}{j} X^{n-j} = {}_H w_n^{(X)} - H_n X^n$. -/
theorem sum_choose_sub_one_mul_bernoulli_div_mul_X_pow_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n,
      C (((n.choose j : ℚ) - 1) * (_root_.bernoulli j / (j : ℚ))) * (X : ℚ[X]) ^ (n - j) =
      Hw n (X : ℚ[X]) - C (harmonic n) * (X : ℚ[X]) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.choose_self, Nat.cast_one, sub_self,
    zero_mul, map_zero, zero_mul, add_zero, Hw_X_eq_sum_bernoulliHarmonicSum,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), bernoulliHarmonicSum_diag, add_sub_cancel_right]
  refine Finset.sum_bij (fun j _ ↦ m + 1 - j)
    (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
    (fun a ha b hb _ ↦ by
      have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
    (fun r hr ↦ ⟨m + 1 - r, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega),
      by have := Finset.mem_Icc.mp hr; omega⟩)
    (fun j hj ↦ ?_)
  obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
  rw [bernoulliHarmonicSum_eq (by omega : m + 1 - j < m + 1),
    Nat.sub_sub_self (by omega : j ≤ m + 1), Nat.choose_symm (by omega : j ≤ m + 1),
    show ((m + 1 : ℕ) : ℚ) - ((m + 1 - j : ℕ) : ℚ) = (j : ℚ) by
      rw [Nat.cast_sub (by omega : j ≤ m + 1)]; ring]
  congr 2; ring

/-- General commutative $\mathbb{Q}$-algebra form of the polynomial identity: for every $n \ge 1$
and $x \in R$,
$\sum_{j=1}^n \left(\binom{n}{j} - 1\right) \frac{B_j}{j} x^{n - j} = {}_H w_n^{(x)} - H_n x^n$. -/
theorem sum_choose_sub_one_mul_bernoulli_div_eq_Hw {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 1 ≤ n) (x : R) :
    ∑ j ∈ Finset.Icc 1 n,
      ((n.choose j : R) - 1) * algebraMap ℚ R (_root_.bernoulli j / (j : ℚ)) * x ^ (n - j) =
      Hw n x - algebraMap ℚ R (harmonic n) * x ^ n := by
  have h := congrArg (Polynomial.aeval x) (sum_choose_sub_one_mul_bernoulli_div_mul_X_pow_eq hn)
  simpa only [map_sum, map_sub, map_mul, map_pow, aeval_C, aeval_X, map_natCast, map_one,
    aeval_Hw_X] using h

/-- Complex specialization of the polynomial identity: for every $n \ge 1$ and $z \in \mathbb{C}$,
$\sum_{j=1}^n \left(\binom{n}{j} - 1\right) \frac{B_j}{j} z^{n - j} = {}_H w_n^{(z)} - H_n z^n$. -/
theorem sum_choose_sub_one_mul_bernoulli_div_eq_Hw_complex {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ∑ j ∈ Finset.Icc 1 n,
      ((n.choose j : ℂ) - 1) * ((_root_.bernoulli j / (j : ℚ) : ℚ) : ℂ) * z ^ (n - j) =
      Hw n z - (harmonic n : ℂ) * z ^ n := by
  simpa using sum_choose_sub_one_mul_bernoulli_div_eq_Hw (R := ℂ) hn z

/-- Agoh's binomial–harmonic identity over any commutative $\mathbb{Q}$-algebra $R$: for every
$m \in \mathbb{N}$ and $z \in R$,
$\sum_{k=1}^m \binom{m}{k} H_k (z - 1)^k = H_m z^m - \sum_{k=0}^{m-1} \frac{z^k}{m - k}$. -/
theorem sum_choose_mul_harmonic_mul_sub_one_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (z : R) :
    ∑ k ∈ Finset.Icc 1 m, (m.choose k : R) * algebraMap ℚ R (harmonic k) * (z - 1) ^ k =
      algebraMap ℚ R (harmonic m) * z ^ m -
        ∑ k ∈ Finset.range m, z ^ k * algebraMap ℚ R (1 / ((m : ℚ) - (k : ℚ))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let f : ℕ → R := fun k ↦ (m.choose k : R) * algebraMap ℚ R (harmonic k) * (z - 1) ^ k
    let u : ℕ → R := fun k ↦ z ^ k * algebraMap ℚ R (1 / (((m + 1 : ℕ) : ℚ) - (k : ℚ)))
    have hsplit :
        (∑ k ∈ Finset.Icc 1 (m + 1),
          ((m + 1).choose k : R) * algebraMap ℚ R (harmonic k) * (z - 1) ^ k) =
          (∑ k ∈ Finset.Icc 1 m, f k) +
            ∑ j ∈ Finset.range (m + 1),
              (m.choose j : R) * algebraMap ℚ R (harmonic (j + 1)) * (z - 1) ^ (j + 1) := by
      have h1 :
          (∑ k ∈ Finset.Icc 1 (m + 1),
            ((m + 1).choose k : R) * algebraMap ℚ R (harmonic k) * (z - 1) ^ k) =
            (∑ k ∈ Finset.Icc 1 (m + 1), f k) +
              ∑ k ∈ Finset.Icc 1 (m + 1),
                (m.choose (k - 1) : R) * algebraMap ℚ R (harmonic k) * (z - 1) ^ k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
        rw [Nat.add_sub_cancel, Nat.choose_succ_succ m j]; dsimp only [f]; push_cast; ring
      rw [h1, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      simp only [f, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero, zero_mul,
        add_zero, sum_Icc_shift_succ 0 m, Icc_zero_eq_range, Nat.add_sub_cancel]
    have hsecond :
        (∑ j ∈ Finset.range (m + 1),
          (m.choose j : R) * algebraMap ℚ R (harmonic (j + 1)) * (z - 1) ^ (j + 1)) =
          (z - 1) * (∑ k ∈ Finset.Icc 1 m, f k) +
            algebraMap ℚ R (1 / ((m : ℚ) + 1)) * (z ^ (m + 1) - 1) := by
      have hstep :
          (∑ j ∈ Finset.range (m + 1),
            (m.choose j : R) * algebraMap ℚ R (harmonic (j + 1)) * (z - 1) ^ (j + 1)) =
            (z - 1) * (∑ j ∈ Finset.range (m + 1), f j) +
              ∑ j ∈ Finset.range (m + 1),
                (m.choose j : R) * algebraMap ℚ R (1 / ((j : ℚ) + 1)) * (z - 1) ^ (j + 1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [f]
        rw [harmonic_succ, one_div, map_add, Nat.cast_add_one, pow_succ]; ring
      have hdrop : (∑ j ∈ Finset.range (m + 1), f j) = ∑ k ∈ Finset.Icc 1 m, f k := by
        rw [Finset.sum_range_succ']
        simp only [f, harmonic_zero, map_zero, mul_zero, zero_mul, add_zero]
        exact sum_range_shift_Icc m f
      have hbin :
          (∑ j ∈ Finset.range (m + 1),
            (m.choose j : R) * algebraMap ℚ R (1 / ((j : ℚ) + 1)) * (z - 1) ^ (j + 1)) =
            algebraMap ℚ R (1 / ((m : ℚ) + 1)) * (z ^ (m + 1) - 1) := by
        have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
        have hch_sum :
            (∑ j ∈ Finset.range (m + 1),
              (m.choose j : R) * algebraMap ℚ R (1 / ((j : ℚ) + 1)) * (z - 1) ^ (j + 1)) =
              algebraMap ℚ R (1 / ((m : ℚ) + 1)) *
                ∑ j ∈ Finset.range (m + 1), ((m + 1).choose (j + 1) : R) * (z - 1) ^ (j + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
          have hchQ : (m.choose j : ℚ) * (1 / ((j : ℚ) + 1)) =
              (1 / ((m : ℚ) + 1)) * ((m + 1).choose (j + 1) : ℚ) := by
            have hc : ((m + 1).choose (j + 1) : ℚ) * ((j : ℚ) + 1) =
                ((m : ℚ) + 1) * (m.choose j : ℚ) := by
              exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
            field_simp [hm1, hj1]; linarith
          have hchR := congrArg (algebraMap ℚ R) hchQ
          simp only [map_mul, map_natCast] at hchR
          rw [← mul_assoc, hchR, mul_assoc]
        have hadd := add_pow (z - 1) (1 : R) (m + 1)
        rw [sub_add_cancel, Finset.sum_range_succ'] at hadd
        simp only [one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, pow_zero] at hadd
        simp_rw [mul_comm ((z - 1) ^ (_ + 1))] at hadd
        rw [hch_sum]; congr 1; linear_combination -hadd
      rw [hstep, hdrop, hbin]
    have hreidx :
        z * (∑ k ∈ Finset.range m, z ^ k * algebraMap ℚ R (1 / ((m : ℚ) - (k : ℚ)))) =
          ∑ k ∈ Finset.Icc 1 m, u k := by
      rw [Finset.mul_sum, ← sum_range_shift_Icc m u]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [u]; rw [Nat.cast_add_one, Nat.cast_add_one, pow_succ']; ring_nf
    have hsum_succ :
        (∑ k ∈ Finset.range (m + 1), u k) =
          algebraMap ℚ R (1 / ((m : ℚ) + 1)) + ∑ k ∈ Finset.Icc 1 m, u k := by
      rw [Finset.sum_range_succ', sum_range_shift_Icc m u]
      simp only [u, pow_zero, Nat.cast_zero, sub_zero, one_mul, Nat.cast_add_one]
      rw [add_comm]
    rw [hsplit, hsecond]
    have hcomb :
        (∑ k ∈ Finset.Icc 1 m, f k) + ((z - 1) * (∑ k ∈ Finset.Icc 1 m, f k) +
            algebraMap ℚ R (1 / ((m : ℚ) + 1)) * (z ^ (m + 1) - 1)) =
          z * (∑ k ∈ Finset.Icc 1 m, f k) +
            algebraMap ℚ R (1 / ((m : ℚ) + 1)) * (z ^ (m + 1) - 1) := by ring
    dsimp only [f] at hcomb ih ⊢
    dsimp only [u] at hreidx hsum_succ
    rw [hcomb, ih, mul_sub, hreidx, harmonic_succ, map_add, hsum_succ]
    push_cast; simp only [one_div]; rw [pow_succ']; ring

private lemma Hw_natCast_rat (n m : ℕ) :
    Hw n (m : ℚ) =
      harmonic m * (m : ℚ) ^ n -
        ∑ j ∈ Finset.Icc 1 m, ((m - j : ℕ) : ℚ) ^ n / (j : ℚ) := by
  have hps := sum_choose_mul_harmonic_mul_sub_one_pow (R := PowerSeries ℚ) m (PowerSeries.exp ℚ)
  have hcoeff := congrArg ((n.factorial : ℚ) * PowerSeries.coeff n ·) hps
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  let cQ : ℚ → PowerSeries ℚ := algebraMap ℚ (PowerSeries ℚ)
  have hlhs :
      (n.factorial : ℚ) * PowerSeries.coeff n (∑ k ∈ Finset.Icc 1 m,
          (m.choose k : PowerSeries ℚ) * cQ (harmonic k) * (PowerSeries.exp ℚ - 1) ^ k) =
        Hw n (m : ℚ) := by
    rw [map_sum, Finset.mul_sum]
    have hterm :
        (∑ k ∈ Finset.Icc 1 m, (n.factorial : ℚ) * PowerSeries.coeff n
            ((m.choose k : PowerSeries ℚ) * cQ (harmonic k) * (PowerSeries.exp ℚ - 1) ^ k)) =
          ∑ k ∈ Finset.Icc 1 m,
            (Nat.stirlingSecond n k : ℚ) * (m.choose k : ℚ) * (k.factorial : ℚ) * harmonic k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
        show (m.choose k : PowerSeries ℚ) * cQ (harmonic k) =
          PowerSeries.C ((m.choose k : ℚ) * harmonic k) by
          simp only [cQ, ← PowerSeries.C_eq_algebraMap, ← map_natCast PowerSeries.C, ← map_mul],
        mul_smul_comm, PowerSeries.coeff_smul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_stirlingSecondPow, Algebra.algebraMap_self, RingHom.id_apply,
        smul_eq_mul]
      field_simp [hn0]
    rw [hterm, Hw_natCast]
    rcases le_or_gt m n with hmn | hnm
    · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hmn) fun k hk hkm ↦ ?_
      simp only [Finset.mem_Icc, not_and, not_le] at hk hkm
      simp [Nat.choose_eq_zero_of_lt (by omega : m < k)]
    · refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (le_of_lt hnm))
        fun k hk hkn ↦ ?_).symm
      simp only [Finset.mem_Icc, not_and, not_le] at hk hkn
      simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k)]
  have hexp_pow : ∀ k : ℕ,
      (PowerSeries.exp ℚ) ^ k = PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hexp1 : PowerSeries.exp ℚ = PowerSeries.rescale (1 : ℚ) (PowerSeries.exp ℚ) := by
        simp [PowerSeries.rescale_one]
      rw [pow_succ, ih]; conv_lhs => rhs; rw [hexp1]
      rw [PowerSeries.exp_mul_exp_eq_exp_add, Nat.cast_succ]
  have hrhs :
      (n.factorial : ℚ) * PowerSeries.coeff n (cQ (harmonic m) * (PowerSeries.exp ℚ) ^ m -
          ∑ k ∈ Finset.range m, (PowerSeries.exp ℚ) ^ k * cQ (1 / ((m : ℚ) - (k : ℚ)))) =
        harmonic m * (m : ℚ) ^ n -
          ∑ j ∈ Finset.Icc 1 m, ((m - j : ℕ) : ℚ) ^ n / (j : ℚ) := by
    rw [map_sub, map_sum, mul_sub, Finset.mul_sum]
    have hleft :
        (n.factorial : ℚ) * PowerSeries.coeff n (cQ (harmonic m) * (PowerSeries.exp ℚ) ^ m) =
          harmonic m * (m : ℚ) ^ n := by
      rw [hexp_pow m, show cQ (harmonic m) = PowerSeries.C (harmonic m) from rfl,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
        Algebra.algebraMap_self, RingHom.id_apply]
      field_simp [hn0]
    have hright :
        (∑ k ∈ Finset.range m, (n.factorial : ℚ) * PowerSeries.coeff n
            ((PowerSeries.exp ℚ) ^ k * cQ (1 / ((m : ℚ) - (k : ℚ))))) =
          ∑ j ∈ Finset.Icc 1 m, ((m - j : ℕ) : ℚ) ^ n / (j : ℚ) := by
      have hterm :
          (∑ k ∈ Finset.range m, (n.factorial : ℚ) * PowerSeries.coeff n
              ((PowerSeries.exp ℚ) ^ k * cQ (1 / ((m : ℚ) - (k : ℚ))))) =
            ∑ k ∈ Finset.range m, (k : ℚ) ^ n / ((m : ℚ) - (k : ℚ)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hexp_pow k, show cQ (1 / ((m : ℚ) - (k : ℚ))) =
            PowerSeries.C (1 / ((m : ℚ) - (k : ℚ))) from rfl,
          mul_comm _ (PowerSeries.C _), PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
          PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
        field_simp [hn0]
      rw [hterm]
      refine Finset.sum_bij (fun k _ ↦ m - k)
        (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega))
        (fun a ha b hb _ ↦ by rw [Finset.mem_range] at ha hb; omega)
        (fun j hj ↦ ⟨m - j, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
          by have := Finset.mem_Icc.mp hj; omega⟩)
        (fun k hk ↦ ?_)
      have hkm : k < m := Finset.mem_range.mp hk
      rw [Nat.sub_sub_self (le_of_lt hkm)]
      congr 1; rw [Nat.cast_sub (le_of_lt hkm)]
    rw [hleft, hright]
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

/-- Closed evaluation of `Hw n (m : R)` over any commutative $\mathbb{Q}$-algebra $R$ for all
$n, m \in \mathbb{N}$:
${}_H w_n^{(m)} = H_m m^n - \sum_{j=1}^m \frac{(m - j)^n}{j}$. -/
theorem Hw_natCast_eq {R : Type*} [CommRing R] [Algebra ℚ R] (n m : ℕ) :
    Hw n (m : R) =
      algebraMap ℚ R (harmonic m) * (m : R) ^ n -
        ∑ j ∈ Finset.Icc 1 m, ((m - j : ℕ) : R) ^ n * algebraMap ℚ R (1 / (j : ℚ)) := by
  have h := congrArg (algebraMap ℚ R) (Hw_natCast_rat n m)
  rw [Hw_algebraMap, map_natCast] at h
  rw [h, map_sub, map_mul, map_pow, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_eq_mul_one_div, map_mul, map_pow, map_natCast]

/-- Agoh's linear recurrence for Bernoulli numbers: for any integers $n \ge 1$ and $m \ge 1$,
$\sum_{j=1}^n \left(\binom{n}{j} - 1\right) \frac{B_j}{j} m^{n - j} =
m^n (H_m - H_n) - \sum_{j=1}^m \frac{(m - j)^n}{j}$. -/
theorem corollary1 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 n,
      ((n.choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) * (m : ℚ) ^ (n - j) =
      (m : ℚ) ^ n * (harmonic m - harmonic n) -
        ∑ j ∈ Finset.Icc 1 m, ((m - j : ℕ) : ℚ) ^ n / (j : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h9 := sum_choose_sub_one_mul_bernoulli_div_eq_Hw (R := ℚ) hn ((k + 1 : ℕ) : ℚ)
  rw [Hw_natCast_eq n (k + 1)] at h9
  simp only [Algebra.algebraMap_self, RingHom.id_apply, mul_one_div, mul_div_assoc] at h9 ⊢
  linarith

/-- Alternating linear Bernoulli recurrence: for any integers $n \ge 1$ and $m \ge 1$,
$\sum_{j=1}^n (-1)^j \left(\binom{n}{j} - 1\right) \frac{B_j}{j} m^{n - j} =
m^n \left(H_m - H_n + \frac{n - 1}{m}\right) - \sum_{j=1}^m \frac{(m - j)^n}{j}$. -/
theorem sum_neg_one_pow_choose_sub_one_bernoulli_mul_pow {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 n,
      (-1 : ℚ) ^ j * ((n.choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) * (m : ℚ) ^ (n - j) =
      (m : ℚ) ^ n * (harmonic m - harmonic n + ((n : ℚ) - 1) / (m : ℚ)) -
        ∑ j ∈ Finset.Icc 1 m, ((m - j : ℕ) : ℚ) ^ n / (j : ℚ) := by
  have h1 := corollary1 hn hm
  have hdiff :
      (∑ j ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ j * ((n.choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) *
          (m : ℚ) ^ (n - j)) -
        ∑ j ∈ Finset.Icc 1 n,
          ((n.choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) * (m : ℚ) ^ (n - j) =
        (m : ℚ) ^ n * (((n : ℚ) - 1) / (m : ℚ)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
    · simp only [pow_one, Nat.choose_one_right, Nat.cast_one, _root_.bernoulli_one, div_one]
      have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      have hpow : (m : ℚ) ^ n = (m : ℚ) ^ (n - 1) * (m : ℚ) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [hpow]; field_simp [hm0]; ring
    · intro j hj hne
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rcases Nat.even_or_odd j with hev | hod
      · rw [hev.neg_one_pow]; ring
      · rw [_root_.bernoulli_eq_zero_of_odd hod (by omega : 1 < j)]; ring
    · exact fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) h
  linarith

/-- Alternating binomial–Bernoulli harmonic identity at $m = 1$: for every $n \ge 1$,
$\sum_{j=1}^n (-1)^j \left(\binom{n}{j} - 1\right) \frac{B_j}{j} = n - H_n$. -/
theorem sum_neg_one_pow_choose_sub_one_bernoulli_div {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n,
      (-1 : ℚ) ^ j * ((n.choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) =
      (n : ℚ) - harmonic n := by
  have h := sum_neg_one_pow_choose_sub_one_bernoulli_mul_pow hn (m := 1) le_rfl
  simp only [Nat.cast_one, one_pow, one_mul, mul_one, harmonic_one_eq, div_one, Finset.Icc_self,
    Finset.sum_singleton, Nat.sub_self, Nat.cast_zero, zero_pow (Nat.ne_of_gt hn), sub_zero] at h
  linarith

/-- Closed evaluation of `Hw` at $-1$ over any commutative $\mathbb{Q}$-algebra $R$:
${}_H w_n^{(-1)} = (-1)^n n$ for all $n \in \mathbb{N}$. -/
theorem Hw_neg_one_eq {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    Hw n (-1 : R) = (-1 : R) ^ n * (n : R) := by
  have hrat : Hw n (-1 : ℚ) = (-1 : ℚ) ^ n * (n : ℚ) := by
    cases n with
    | zero => simp
    | succ n =>
      have h9 := sum_choose_sub_one_mul_bernoulli_div_eq_Hw (R := ℚ) (by omega : 1 ≤ n + 1) (-1 : ℚ)
      have halt := sum_neg_one_pow_choose_sub_one_bernoulli_div (by omega : 1 ≤ n + 1)
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at h9
      have hmul :
          (-1 : ℚ) ^ (n + 1) * (Hw (n + 1) (-1 : ℚ) - harmonic (n + 1) * (-1 : ℚ) ^ (n + 1)) =
            ((n + 1 : ℕ) : ℚ) - harmonic (n + 1) := by
        rw [← h9, Finset.mul_sum, ← halt]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjle : j ≤ n + 1 := (Finset.mem_Icc.mp hj).2
        calc (-1 : ℚ) ^ (n + 1) *
              ((((n + 1).choose j : ℚ) - 1) * (_root_.bernoulli j / (j : ℚ)) *
                (-1 : ℚ) ^ (n + 1 - j))
            = (((n + 1).choose j : ℚ) - 1) * (_root_.bernoulli j / (j : ℚ)) *
                ((-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 1 - j)) := by ring
          _ = (-1 : ℚ) ^ j * (((n + 1).choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) := by
            rw [neg_one_pow_mul_sub hjle]; ring
      have heq : (-1 : ℚ) ^ (n + 1) * Hw (n + 1) (-1 : ℚ) = ((n + 1 : ℕ) : ℚ) := by
        have hsub :
            (-1 : ℚ) ^ (n + 1) * (Hw (n + 1) (-1 : ℚ) - harmonic (n + 1) * (-1 : ℚ) ^ (n + 1)) =
              (-1 : ℚ) ^ (n + 1) * Hw (n + 1) (-1 : ℚ) -
                harmonic (n + 1) * ((-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 1)) := by ring
        rw [hsub, neg_one_pow_mul_self, mul_one] at hmul
        linarith
      have hmul2 := congrArg ((-1 : ℚ) ^ (n + 1) * ·) heq
      rwa [← mul_assoc, neg_one_pow_mul_self, one_mul] at hmul2
  have h := congrArg (algebraMap ℚ R) hrat
  rw [Hw_algebraMap, map_neg, map_one] at h
  simpa using h

/-- Dyadic binomial–Bernoulli harmonic identity obtained from the $m = 1$ and $m = 2$ cases:
for every $n \ge 1$,
$\sum_{j=1}^n \left(\binom{n}{j} - 1\right) \frac{B_j}{j} (1 - 2^{-j}) =
\frac{1 - 2^{n - 1}}{2^n}$. -/
theorem sum_choose_sub_one_bernoulli_div_one_sub_two_neg_pow {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n,
      ((n.choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) * (1 - (2 : ℚ) ^ (-(j : ℤ))) =
      (1 - (2 : ℚ) ^ (n - 1)) / (2 : ℚ) ^ n := by
  have hm1 := corollary1 hn (m := 1) le_rfl
  have hm2 := corollary1 hn (m := 2) (by decide)
  simp only [Nat.cast_one, one_pow, one_mul, mul_one, harmonic_one_eq, Finset.Icc_self,
    Finset.sum_singleton, Nat.sub_self, Nat.cast_zero, zero_pow (Nat.ne_of_gt hn)] at hm1
  have hh2 : harmonic 2 = (3 / 2 : ℚ) := by simp [harmonic_succ]; norm_num
  have hsum2 : (∑ j ∈ Finset.Icc (1 : ℕ) 2, ((2 - j : ℕ) : ℚ) ^ n / (j : ℚ)) = 1 := by
    rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp [zero_pow (Nat.ne_of_gt hn)]
  rw [hh2, hsum2] at hm2
  have h2n : (2 : ℚ) ^ n ≠ 0 := by positivity
  have hm2_div :
      (∑ j ∈ Finset.Icc 1 n,
        ((n.choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) * (2 : ℚ) ^ (-(j : ℤ))) =
        (3 / 2 : ℚ) - harmonic n - ((2 : ℚ) ^ n)⁻¹ := by
    have hdiv := congrArg (· / (2 : ℚ) ^ n) hm2
    rw [Finset.sum_div] at hdiv
    have hleft :
        (∑ j ∈ Finset.Icc 1 n,
          ((n.choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) * ((2 : ℕ) : ℚ) ^ (n - j) /
            (2 : ℚ) ^ n) =
          ∑ j ∈ Finset.Icc 1 n,
            ((n.choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) * (2 : ℚ) ^ (-(j : ℤ)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := (Finset.mem_Icc.mp hj).2
      have h2j : (2 : ℚ) ^ j ≠ 0 := by positivity
      have hn_eq : (2 : ℚ) ^ n = (2 : ℚ) ^ (n - j) * (2 : ℚ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjle]
      rw [mul_div_assoc]
      congr 1
      rw [zpow_neg, zpow_natCast, hn_eq]
      norm_num; field_simp [h2j]
    rw [hleft] at hdiv
    rw [hdiv]
    field_simp [h2n]; ring
  have hsub :
      (∑ j ∈ Finset.Icc 1 n,
        ((n.choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) * (1 - (2 : ℚ) ^ (-(j : ℤ)))) =
        (∑ j ∈ Finset.Icc 1 n, ((n.choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ)) -
          ∑ j ∈ Finset.Icc 1 n,
            ((n.choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) * (2 : ℚ) ^ (-(j : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsub, hm1, hm2_div]
  have hn_eq : (2 : ℚ) ^ n = 2 * (2 : ℚ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  field_simp [h2n]; rw [hn_eq]; ring

end PolynomialAndCorollary1

/-! ### 2. Euler Polynomial Bridge and Alternating Binomial Recurrence -/

section EulerAndCorollary2

/-- Endpoint formula at $0$ for Euler polynomials:
$-E_k(0) = \frac{2(2^{k+1} - 1)}{k + 1} B_{k+1}$ for all $k \in \mathbb{N}$. -/
theorem euler_eval_zero_eq (k : ℕ) :
    -(Polynomial.euler k).eval 0 =
      2 * ((2 : ℚ) ^ (k + 1) - 1) * _root_.bernoulli (k + 1) / ((k : ℚ) + 1) := by
  have h := Polynomial.aeval_euler_zero (R := ℚ) k
  simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, RingHom.id_apply] at h
  rw [h]; ring

/-- Endpoint reflection at $1$ for Euler polynomials of positive degree:
$E_k(1) = -E_k(0)$ for all $k \ge 1$. -/
theorem euler_eval_one_eq_neg_eval_zero {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.euler k).eval 1 = -(Polynomial.euler k).eval 0 := by
  have h1 := Polynomial.aeval_euler_one (R := ℚ) hk
  have h0 := Polynomial.aeval_euler_zero (R := ℚ) k
  simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, RingHom.id_apply] at h1 h0
  rw [h1, h0]; ring

/-- Endpoint formula at $1$ for Euler polynomials of positive degree:
$E_k(1) = \frac{2(2^{k+1} - 1)}{k + 1} B_{k+1}$ for all $k \ge 1$. -/
theorem euler_eval_one_eq {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.euler k).eval 1 =
      2 * ((2 : ℚ) ^ (k + 1) - 1) * _root_.bernoulli (k + 1) / ((k : ℚ) + 1) := by
  rw [euler_eval_one_eq_neg_eval_zero hk, euler_eval_zero_eq]

/-- Counterexample at $k = 0$ for the endpoint reflection $E_k(1) = -E_k(0)$: since $E_0(X) = 1$,
$E_0(1) = 1 \neq -1 = -E_0(0)$. -/
theorem not_euler_eval_one_eq_neg_eval_zero_zero :
    (Polynomial.euler 0).eval 1 ≠ -(Polynomial.euler 0).eval 0 := by
  simp [Polynomial.euler_zero]
  norm_num

private noncomputable def negHalfBinomialHarmonicSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ Ring.choose (-1 / 2 : ℚ) k * harmonic k

private lemma one_add_X_mul_derivative_negHalfBinomialHarmonicSeries :
    PowerSeries.X *
      ((1 + PowerSeries.X) * d⁄dX negHalfBinomialHarmonicSeries +
        PowerSeries.C (1 / 2 : ℚ) * negHalfBinomialHarmonicSeries) =
      PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ) - 1 := by
  have hbin := PowerSeries.derivative_binomialSeries (-1 / 2 : ℚ)
  have hbin_coeff : ∀ k : ℕ,
      ((k : ℚ) + 1) * Ring.choose (-1 / 2 : ℚ) (k + 1) =
        -(k + 1 / 2 : ℚ) * Ring.choose (-1 / 2 : ℚ) k := by
    intro k
    have hc := congrArg (PowerSeries.coeff k) hbin
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul,
      PowerSeries.binomialSeries_coeff, PowerSeries.binomialSeries_coeff, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one] at hc
    cases k with
    | zero =>
      simp only [PowerSeries.coeff_zero_X_mul, add_zero, Nat.cast_zero, zero_add, mul_one] at hc ⊢
      linarith
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one] at hc
      push_cast at hc ⊢; linarith
  ext n
  cases n with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, map_add, map_sub, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero k), sub_zero, PowerSeries.binomialSeries_coeff,
      smul_eq_mul, mul_one, add_mul, one_mul, map_add, PowerSeries.coeff_C_mul]
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, add_zero, PowerSeries.coeff_derivative]
      simp [negHalfBinomialHarmonicSeries, harmonic_succ]
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        PowerSeries.coeff_derivative]
      simp only [negHalfBinomialHarmonicSeries, PowerSeries.coeff_mk]
      rw [harmonic_succ (k + 1)]
      have hc := hbin_coeff (k + 1)
      rw [show k + 1 + 1 = k + 2 from rfl] at hc ⊢
      push_cast at hc ⊢
      have hk2 : ((k : ℚ) + 1 + 1) ≠ 0 := by positivity
      have hzero : ((k : ℚ) + 1 + 1) * Ring.choose (-1 / 2 : ℚ) (k + 2) +
          ((k : ℚ) + 1 + 1 / 2) * Ring.choose (-1 / 2 : ℚ) (k + 1) = 0 := by linarith
      have hinv : ((k : ℚ) + 1 + 1) * ((k : ℚ) + 1 + 1)⁻¹ = 1 := mul_inv_cancel₀ hk2
      linear_combination harmonic (k + 1) * hzero + Ring.choose (-1 / 2 : ℚ) (k + 2) * hinv

private lemma coeff_subst_exp_sub_one_negHalf (n : ℕ) :
    PowerSeries.coeff n (negHalfBinomialHarmonicSeries.subst (PowerSeries.exp ℚ - 1)) =
      Hw n (-1 / 2 : ℚ) / (n.factorial : ℚ) := by
  rw [PowerSeries.coeff_subst' PowerSeries.HasSubst.exp_sub_one,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · rw [Hw_eq_sum_range, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoeff : PowerSeries.coeff k negHalfBinomialHarmonicSeries =
        (descPochhammer ℚ k).eval (-1 / 2 : ℚ) / (k.factorial : ℚ) * harmonic k := by
      rw [negHalfBinomialHarmonicSeries, PowerSeries.coeff_mk,
        ← PowerSeries.factorial_mul_coeff_binomialSeries (-1 / 2 : ℚ) k,
        PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
      have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk0]
    rw [smul_eq_mul, hcoeff, PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
      PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, Algebra.algebraMap_self,
      RingHom.id_apply, smul_eq_mul, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id, RingHom.id_apply]
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk0]
  · intro k hk
    rw [Function.mem_support, smul_eq_mul,
      PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
      PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, Algebra.algebraMap_self,
      RingHom.id_apply, smul_eq_mul] at hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hnk
    simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k)] at hk

private lemma derivative_rescale_rat (a : ℚ) (f : PowerSeries ℚ) :
    d⁄dX (PowerSeries.rescale a f) = PowerSeries.C a * PowerSeries.rescale a (d⁄dX f) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, pow_succ']
  ring

/-- Expression of $(-1)^n 2^n {}_H w_n^{(-1/2)}$ in terms of Euler polynomials evaluated at $1$:
for every $n \in \mathbb{N}$,
$(-1)^n 2^n {}_H w_n^{(-1/2)} = \sum_{k=0}^{n-1} \binom{n}{k+1} E_k(1)$. -/
theorem Hw_neg_half_eq_sum_euler (n : ℕ) :
    (-1 : ℚ) ^ n * (2 : ℚ) ^ n * Hw n (-1 / 2 : ℚ) =
      ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℚ) * (Polynomial.euler k).eval 1 := by
  let P : PowerSeries ℚ := PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) * negHalfBinomialHarmonicSeries
  have hP_ode :
      PowerSeries.X * (1 + PowerSeries.X) * d⁄dX P =
        1 - PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) := by
    have hmul_prod : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) *
        PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ) = 1 := by
      rw [← PowerSeries.binomialSeries_add]; norm_num
    have hdP :
        (1 + PowerSeries.X) * d⁄dX P = PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) *
          ((1 + PowerSeries.X) * d⁄dX negHalfBinomialHarmonicSeries +
            PowerSeries.C (1 / 2 : ℚ) * negHalfBinomialHarmonicSeries) := by
      dsimp only [P]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
        mul_left_comm (1 + PowerSeries.X) negHalfBinomialHarmonicSeries _,
        PowerSeries.derivative_binomialSeries (1 / 2 : ℚ)]
      ring
    calc PowerSeries.X * (1 + PowerSeries.X) * d⁄dX P
        = PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) * (PowerSeries.X *
            ((1 + PowerSeries.X) * d⁄dX negHalfBinomialHarmonicSeries +
              PowerSeries.C (1 / 2 : ℚ) * negHalfBinomialHarmonicSeries)) := by
          rw [mul_assoc, hdP]; ring
      _ = 1 - PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) := by
          rw [one_add_X_mul_derivative_negHalfBinomialHarmonicSeries, mul_sub, mul_one, hmul_prod]
  let U : PowerSeries ℚ := PowerSeries.exp ℚ - 1
  have hU : PowerSeries.HasSubst U := PowerSeries.HasSubst.exp_sub_one
  let Q : PowerSeries ℚ := P.subst U
  have hQ_eq : Q = PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) *
      negHalfBinomialHarmonicSeries.subst U := by
    dsimp only [Q, P]; rw [PowerSeries.subst_mul hU, PowerSeries.subst_binomialSeries_exp_sub_one]
  have hQ_ode : U * d⁄dX Q = 1 - PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) := by
    have hsub := congrArg (PowerSeries.substAlgHom hU) hP_ode
    simp only [map_mul, map_add, map_sub, map_one, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] at hsub
    rw [PowerSeries.subst_binomialSeries_exp_sub_one] at hsub
    have hdQ : d⁄dX Q = (d⁄dX P).subst U * PowerSeries.exp ℚ := by
      dsimp only [Q, U]
      rw [PowerSeries.derivative_subst hU, map_sub, PowerSeries.derivative_exp,
        Derivation.map_one_eq_zero, sub_zero]
    rw [show (1 : PowerSeries ℚ) + U = PowerSeries.exp ℚ by simp [U]] at hsub
    calc U * d⁄dX Q = U * PowerSeries.exp ℚ * (d⁄dX P).subst U := by rw [hdQ]; ring
      _ = 1 - PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) := hsub
  let R : PowerSeries ℚ := PowerSeries.evalNegHom (PowerSeries.exp ℚ)
  let S : PowerSeries ℚ := PowerSeries.rescale (-2 : ℚ) Q
  have hU_res : PowerSeries.rescale (-2 : ℚ) U = R ^ 2 - 1 := by
    have hexp : PowerSeries.rescale (-2 : ℚ) (PowerSeries.exp ℚ) = R ^ 2 := by
      rw [show (-2 : ℚ) = (-1 : ℚ) + (-1 : ℚ) by norm_num,
        ← PowerSeries.exp_mul_exp_eq_exp_add, sq]; rfl
    rw [map_sub, map_one, hexp]
  have hhalf_res :
      PowerSeries.rescale (-2 : ℚ) (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ)) = R := by
    rw [PowerSeries.rescale_rescale]; norm_num; rfl
  have hS_ode : (R ^ 2 - 1) * d⁄dX S = 2 * (R - 1) := by
    have hres := congrArg (PowerSeries.rescale (-2 : ℚ)) hQ_ode
    rw [map_mul, hU_res, map_sub, map_one, hhalf_res] at hres
    rw [derivative_rescale_rat (-2 : ℚ) Q]
    calc (R ^ 2 - 1) * (PowerSeries.C (-2 : ℚ) * PowerSeries.rescale (-2 : ℚ) (d⁄dX Q))
        = PowerSeries.C (-2 : ℚ) * ((R ^ 2 - 1) * PowerSeries.rescale (-2 : ℚ) (d⁄dX Q)) := by ring
      _ = PowerSeries.C (-2 : ℚ) * (1 - R) := by rw [hres]
      _ = 2 * (R - 1) := by rw [map_neg, map_ofNat]; ring
  have hR1 : R - 1 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (PowerSeries.coeff 1) h0
    simp [R, PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at h1
  have hS_ode2 : (R + 1) * d⁄dX S = 2 := mul_left_cancel₀ hR1 (by
    calc (R - 1) * ((R + 1) * d⁄dX S) = (R ^ 2 - 1) * d⁄dX S := by ring
      _ = (R - 1) * 2 := by rw [hS_ode]; ring)
  have hR_exp : PowerSeries.exp ℚ * R = 1 := PowerSeries.exp_mul_exp_neg_eq_one
  have hexp1 : PowerSeries.exp ℚ + 1 ≠ 0 := fun h0 ↦ by
    have h0' := congrArg PowerSeries.constantCoeff h0; simp at h0'
  have hdS_euler : d⁄dX S = PowerSeries.eulerPoly (1 : ℚ) := mul_left_cancel₀ hexp1 (by
    have hmul := congrArg (PowerSeries.exp ℚ * ·) hS_ode2
    have h1 : PowerSeries.exp ℚ * ((R + 1) * d⁄dX S) = (PowerSeries.exp ℚ + 1) * d⁄dX S := by
      calc PowerSeries.exp ℚ * ((R + 1) * d⁄dX S)
          = (PowerSeries.exp ℚ * R + PowerSeries.exp ℚ) * d⁄dX S := by ring
        _ = (PowerSeries.exp ℚ + 1) * d⁄dX S := by rw [hR_exp]; ring
    have heu := PowerSeries.exp_add_one_mul_eulerPoly (1 : ℚ)
    rw [PowerSeries.rescale_one, RingHom.id_apply] at heu
    rw [h1] at hmul; rw [hmul, heu]; ring)
  have hS_const : PowerSeries.coeff 0 S = 0 := by
    have h0 : PowerSeries.coeff 0 (negHalfBinomialHarmonicSeries.subst U) = 0 := by
      rw [coeff_subst_exp_sub_one_negHalf, Hw_zero, zero_div]
    dsimp only [S]
    rw [hQ_eq, map_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hhalf_res,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, h0, mul_zero]
  have hS_coeff : ∀ k : ℕ, PowerSeries.coeff (k + 1) S =
      (Polynomial.euler k).eval 1 / ((k + 1).factorial : ℚ) := fun k ↦ by
    have hc := congrArg (PowerSeries.coeff k) hdS_euler
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_eulerPoly, smul_eq_mul,
      Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at hc
    have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have hmul := congrArg (· / ((k : ℚ) + 1)) hc
    field_simp [hk1] at hmul ⊢; linarith
  have hHw_series : PowerSeries.rescale (-2 : ℚ) (negHalfBinomialHarmonicSeries.subst U) =
      PowerSeries.exp ℚ * S := by
    have hS_exp : S = R * PowerSeries.rescale (-2 : ℚ) (negHalfBinomialHarmonicSeries.subst U) := by
      dsimp only [S]; rw [hQ_eq, map_mul, hhalf_res]
    rw [← one_mul (PowerSeries.rescale (-2 : ℚ) _), ← hR_exp, mul_assoc, ← hS_exp]
  have hc_n := congrArg (· * (n.factorial : ℚ)) (congrArg (PowerSeries.coeff n) hHw_series)
  rw [PowerSeries.coeff_rescale, coeff_subst_exp_sub_one_negHalf, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc_n
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hleft_n : (-2 : ℚ) ^ n * (Hw n (-1 / 2 : ℚ) / (n.factorial : ℚ)) * (n.factorial : ℚ) =
      (-1 : ℚ) ^ n * (2 : ℚ) ^ n * Hw n (-1 / 2 : ℚ) := by
    rw [show (-2 : ℚ) ^ n = (-1 : ℚ) ^ n * (2 : ℚ) ^ n by rw [← mul_pow]; norm_num]
    field_simp [hn0]
  rw [hleft_n, Finset.sum_mul, Finset.sum_range_succ, Nat.sub_self, hS_const, mul_zero, zero_mul,
    add_zero] at hc_n
  rw [hc_n]
  refine Finset.sum_bij (fun i _ ↦ n - i - 1)
    (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
    (fun a ha b hb _ ↦ by rw [Finset.mem_range] at ha hb; omega)
    (fun k hk ↦ ⟨n - (k + 1), Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega),
      by rw [Finset.mem_range] at hk; omega⟩)
    (fun i hi ↦ ?_)
  have hin : i < n := Finset.mem_range.mp hi
  have hsub : n - i = (n - i - 1) + 1 := by omega
  conv_lhs => rw [hsub]
  rw [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, hS_coeff]
  have hfac := Nat.choose_mul_factorial_mul_factorial (show n - i - 1 + 1 ≤ n by omega)
  rw [show n - (n - i - 1 + 1) = i by omega] at hfac
  have hfacQ : (n.choose (n - i - 1 + 1) : ℚ) *
      ((n - i - 1 + 1).factorial : ℚ) * (i.factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast hfac
  have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hk0 : ((n - i - 1 + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hfacQ]; field_simp [hi0, hk0]

/-- Intermediate identity at $x = -1/2$: for every $n \ge 1$,
$\sum_{j=1}^n (-1)^j \left(\binom{n}{j} - 1\right) \frac{B_j}{j} 2^j =
(-1)^n 2^n {}_H w_n^{(-1/2)} - H_n$. -/
theorem sum_neg_one_pow_choose_sub_one_bernoulli_div_mul_two_pow {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n,
      (-1 : ℚ) ^ j * ((n.choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) * (2 : ℚ) ^ j =
      (-1 : ℚ) ^ n * (2 : ℚ) ^ n * Hw n (-1 / 2 : ℚ) - harmonic n := by
  have h9 := sum_choose_sub_one_mul_bernoulli_div_eq_Hw (R := ℚ) hn (-1 / 2 : ℚ)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h9
  have hmul := congrArg ((-1 : ℚ) ^ n * (2 : ℚ) ^ n * ·) h9
  rw [Finset.mul_sum, mul_sub] at hmul
  have hlhs :
      (∑ j ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ n * (2 : ℚ) ^ n *
          (((n.choose j : ℚ) - 1) * (_root_.bernoulli j / (j : ℚ)) * (-1 / 2 : ℚ) ^ (n - j))) =
        ∑ j ∈ Finset.Icc 1 n,
          (-1 : ℚ) ^ j * ((n.choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) * (2 : ℚ) ^ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hpow2 : (2 : ℚ) ^ n * (2⁻¹ : ℚ) ^ (n - j) = (2 : ℚ) ^ j := by
      rw [show (2 : ℚ) ^ n = (2 : ℚ) ^ j * (2 : ℚ) ^ (n - j) by
        rw [← pow_add, Nat.add_sub_cancel' hjle], mul_assoc, ← mul_pow]
      norm_num
    rw [show (-1 / 2 : ℚ) ^ (n - j) = (-1 : ℚ) ^ (n - j) * (2⁻¹ : ℚ) ^ (n - j) by
      rw [← mul_pow]; norm_num]
    calc (-1 : ℚ) ^ n * (2 : ℚ) ^ n *
          (((n.choose j : ℚ) - 1) * (_root_.bernoulli j / (j : ℚ)) *
            ((-1 : ℚ) ^ (n - j) * (2⁻¹ : ℚ) ^ (n - j)))
        = (((n.choose j : ℚ) - 1) * (_root_.bernoulli j / (j : ℚ))) *
            ((-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - j)) * ((2 : ℚ) ^ n * (2⁻¹ : ℚ) ^ (n - j)) := by ring
      _ = (-1 : ℚ) ^ j * ((n.choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) * (2 : ℚ) ^ j := by
        rw [neg_one_pow_mul_sub hjle, hpow2]; ring
  have hrhs2 :
      (-1 : ℚ) ^ n * (2 : ℚ) ^ n * (harmonic n * (-1 / 2 : ℚ) ^ n) = harmonic n := by
    have hpow : ((-1 : ℚ) ^ n * (2 : ℚ) ^ n) * (-1 / 2 : ℚ) ^ n = 1 := by
      rw [← mul_pow, ← mul_pow]; norm_num
    linear_combination harmonic n * hpow
  rwa [hlhs, hrhs2] at hmul

/-- Intermediate dyadic identity before clearing the $m = 1$ sum: for every $n \ge 1$,
$\sum_{j=1}^n \binom{n}{j} \frac{B_j}{j} (2^{j-1} - 1) +
\sum_{j=1}^n \frac{B_j}{j} 2^{j-1} = \frac{1}{2} H_n - 1$. -/
theorem sum_choose_bernoulli_mul_two_pow_sub_one_eq {n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Icc 1 n,
      (n.choose j : ℚ) * _root_.bernoulli j / (j : ℚ) * ((2 : ℚ) ^ (j - 1) - 1)) +
      ∑ j ∈ Finset.Icc 1 n, _root_.bernoulli j / (j : ℚ) * (2 : ℚ) ^ (j - 1) =
      (1 / 2 : ℚ) * harmonic n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := sum_neg_one_pow_choose_sub_one_bernoulli_div_mul_two_pow (by omega : 1 ≤ m + 1)
  have h2 := Hw_neg_half_eq_sum_euler (m + 1)
  have h_euler_sum :
      (∑ k ∈ Finset.range (m + 1),
        ((m + 1).choose (k + 1) : ℚ) * (Polynomial.euler k).eval 1) =
        2 * ((m : ℚ) + 1) +
          2 * ∑ j ∈ Finset.Icc 1 (m + 1),
            ((m + 1).choose j : ℚ) * _root_.bernoulli j / (j : ℚ) * ((2 : ℚ) ^ j - 1) := by
    rw [Finset.sum_range_succ', Nat.choose_one_right, Polynomial.euler_zero, Polynomial.eval_one,
      mul_one, Finset.mul_sum]
    have hbij :
        (∑ k ∈ Finset.range m,
          ((m + 1).choose (k + 1 + 1) : ℚ) * (Polynomial.euler (k + 1)).eval 1) =
          ∑ j ∈ Finset.Icc 2 (m + 1),
            2 * (((m + 1).choose j : ℚ) * _root_.bernoulli j / (j : ℚ) * ((2 : ℚ) ^ j - 1)) := by
      rw [sum_Icc_shift_succ 1 m
        (fun j ↦ 2 * (((m + 1).choose j : ℚ) * _root_.bernoulli j / (j : ℚ) * ((2 : ℚ) ^ j - 1))),
        ← sum_range_shift_Icc m (fun k ↦ 2 * (((m + 1).choose (k + 1) : ℚ) *
          _root_.bernoulli (k + 1) / ((k + 1 : ℕ) : ℚ) * ((2 : ℚ) ^ (k + 1) - 1)))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [euler_eval_one_eq (by omega : 1 ≤ k + 1)]
      push_cast; ring
    have hins : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hins, Finset.sum_insert (by simp : 1 ∉ Finset.Icc 2 (m + 1)), hbij]
    simp only [Nat.choose_one_right, _root_.bernoulli_one, Nat.cast_one, div_one, pow_one]
    push_cast; ring
  have hflip :
      (∑ j ∈ Finset.Icc 1 (m + 1),
        (-1 : ℚ) ^ j * (((m + 1).choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) *
          (2 : ℚ) ^ j) -
        (∑ j ∈ Finset.Icc 1 (m + 1),
          (((m + 1).choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) * (2 : ℚ) ^ j) =
        2 * (((m + 1 : ℕ) : ℚ) - 1) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
    · simp only [pow_one, Nat.choose_one_right, _root_.bernoulli_one, Nat.cast_one, div_one]
      push_cast; ring
    · intro j hj hne
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rcases Nat.even_or_odd j with hev | hod
      · rw [hev.neg_one_pow]; ring
      · rw [_root_.bernoulli_eq_zero_of_odd hod (by omega : 1 < j)]; ring
    · exact fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h
  have htwo : ∀ {j : ℕ}, 1 ≤ j → (2 : ℚ) ^ j = 2 * (2 : ℚ) ^ (j - 1) := fun {j} hj ↦ by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
  have halg :
      (∑ j ∈ Finset.Icc 1 (m + 1),
        (((m + 1).choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) * (2 : ℚ) ^ j) -
        2 * ∑ j ∈ Finset.Icc 1 (m + 1),
          ((m + 1).choose j : ℚ) * _root_.bernoulli j / (j : ℚ) * ((2 : ℚ) ^ j - 1) =
        -2 * ((∑ j ∈ Finset.Icc 1 (m + 1),
          ((m + 1).choose j : ℚ) * _root_.bernoulli j / (j : ℚ) * ((2 : ℚ) ^ (j - 1) - 1)) +
          ∑ j ∈ Finset.Icc 1 (m + 1), _root_.bernoulli j / (j : ℚ) * (2 : ℚ) ^ (j - 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [htwo (Finset.mem_Icc.mp hj).1]; ring
  push_cast at h_euler_sum hflip
  linarith

/-- Alternating binomial–Bernoulli recurrence: for every positive integer $n \ge 1$,
$\sum_{j=1}^n \left(\binom{n}{j} + 1\right) \frac{B_j}{j} (1 - 2^j) = 1$. -/
theorem corollary2 {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n,
      ((n.choose j : ℚ) + 1) * _root_.bernoulli j / (j : ℚ) * (1 - (2 : ℚ) ^ j) = 1 := by
  have hm1 := corollary1 hn (m := 1) le_rfl
  simp only [Nat.cast_one, one_pow, one_mul, mul_one, harmonic_one_eq, Finset.Icc_self,
    Finset.sum_singleton, Nat.sub_self, Nat.cast_zero, zero_pow (Nat.ne_of_gt hn)] at hm1
  have h2 := sum_choose_bernoulli_mul_two_pow_sub_one_eq hn
  have hlhs :
      ∑ j ∈ Finset.Icc 1 n,
        ((n.choose j : ℚ) + 1) * _root_.bernoulli j / (j : ℚ) * (1 - (2 : ℚ) ^ j) =
        (-2 : ℚ) *
          ((∑ j ∈ Finset.Icc 1 n,
            (n.choose j : ℚ) * _root_.bernoulli j / (j : ℚ) * ((2 : ℚ) ^ (j - 1) - 1)) +
            ∑ j ∈ Finset.Icc 1 n, _root_.bernoulli j / (j : ℚ) * (2 : ℚ) ^ (j - 1)) -
          ∑ j ∈ Finset.Icc 1 n, ((n.choose j : ℚ) - 1) * _root_.bernoulli j / (j : ℚ) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [show (2 : ℚ) ^ j = 2 * (2 : ℚ) ^ (j - 1) by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']]; ring
  rw [hlhs, h2, hm1]; ring

end EulerAndCorollary2

end Papers.arxiv_2602_03440
