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

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.Harmonic.Defs
public import PaperLib.NumberTheory.BernoulliPolynomial.PolyBernoulli
public import Papers.arxiv_2602_03440.Preliminaries

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import PaperLib.NumberTheory.BernoulliPolynomial.NegativeOrder
import Mathlib.Tactic
import Papers.arxiv_2602_03440.Applications

/-!
# Cumulative Bernoulli Sum and Di-Bernoulli Identity

This module formalizes the cumulative Bernoulli sum and di-Bernoulli applications of Kargın and
Mutluer's Bernoulli–Stirling–Harmonic identity (`KM-arxiv.tex`, Section 2, lines 394–509):

- The formal polynomial derivative identity in $\mathbb{Q}[X]$ for $\sum_{j=0}^n B_j X^{n-j}$
  in terms of $B_n(X)$, ${}_H w_n^{(X)}$, and $X \frac{d}{dX} {}_H w_n^{(X)}$
  (`sum_bernoulli_mul_X_pow_eq`), together with its explicit evaluation over any commutative
  $\mathbb{Q}$-algebra (`derivative_Hw_X_aeval`, `sum_bernoulli_mul_pow_eq`).
- Specialization at $x = -1$ (`sum_bernoulli_eq_sum_stirlingSecond_factorial_harmonic_sq`),
  expressing $\sum_{j=0}^n B_j$ via $\sum_{k=1}^n (-1)^{n-k} \genfrac{\{}{\}}{0pt}{}{n}{k}
  k!\, H_k^2$.
- Evaluation of $\sum_{k=1}^n (-1)^{n-k} \genfrac{\{}{\}}{0pt}{}{n}{k} k!\, H_k^2$ in terms of
  di-Bernoulli numbers and polynomials (`sum_signed_stirlingSecond_mul_factorial_mul_harmonic_sq`)
  via formal power series substitution in `PowerSeries.polylogSeries` and
  `PowerSeries.intPolyBernoulliSeries`.
- The resulting closed form for $\sum_{j=0}^n B_j$ ($n \ge 2$) in terms of
  `Polynomial.polyBernoulli 2 n` and `Bernoulli.polyBernoulli 2 n`
  (`sum_bernoulli_eq_polyBernoulli`), with a sharpness witness at $n = 1$
  (`not_sum_bernoulli_eq_polyBernoulli_at_one`).

## Main declarations

- `Papers.arxiv_2602_03440.sum_choose_sub_one_bernoulli_mul_pow_eq`,
  `Papers.arxiv_2602_03440.not_sum_choose_sub_one_bernoulli_truncated_at_two_one`,
  `Papers.arxiv_2602_03440.sum_bernoulli_mul_X_pow_eq`,
  `Papers.arxiv_2602_03440.derivative_Hw_X_aeval`,
  `Papers.arxiv_2602_03440.sum_bernoulli_mul_pow_eq`,
  `Papers.arxiv_2602_03440.sum_bernoulli_eq_sum_stirlingSecond_factorial_harmonic_sq`,
  `Papers.arxiv_2602_03440.sum_signed_stirlingSecond_mul_factorial_mul_harmonic_sq`,
  `Papers.arxiv_2602_03440.sum_bernoulli_eq_polyBernoulli`,
  `Papers.arxiv_2602_03440.not_sum_bernoulli_eq_polyBernoulli_at_one`

## Source correspondence

- `KM-arxiv.tex`, Section 2 (lines 394–509):
  - Eq. `\eqref{MC2}` (L440–442): `sum_choose_sub_one_bernoulli_mul_pow_eq` (repaired full range
    $0 \le j \le n$), `not_sum_choose_sub_one_bernoulli_truncated_at_two_one`.
  - L459–466: `sum_bernoulli_mul_X_pow_eq`, `derivative_Hw_X_aeval`, `sum_bernoulli_mul_pow_eq`.
  - Eq. `\eqref{14}` (L471): `sum_bernoulli_eq_sum_stirlingSecond_factorial_harmonic_sq`.
  - L500: `sum_signed_stirlingSecond_mul_factorial_mul_harmonic_sq`.
  - Corollary (L411–418): `sum_bernoulli_eq_polyBernoulli`, with sharpness witness
    `not_sum_bernoulli_eq_polyBernoulli_at_one` at $n = 1$.

## Formalization Notes

- In `KM-arxiv.tex` (`arXiv:2602.03440`), Eq. `\eqref{MC2}` (L440–442) prints
  $\sum_{j=1}^{n-1} (\binom{n}{j} - 1) B_j x^{n-j-1} = \frac{1}{x} B_n(x) -
  \frac{1}{x} \sum_{j=1}^{n-1} B_j x^{n-j}$, omitting the $j = 0$ and $j = n$ terms in the second
  sum. At $n = 2, x = 1$ this gives $-1/2 \ne 2/3$
  (`not_sum_choose_sub_one_bernoulli_truncated_at_two_one`). Including $j = 0$ and $j = n$ restores
  the identity (`sum_choose_sub_one_bernoulli_mul_pow_eq`), which matches the subsequent display
  at L459.
-/

@[expose] public section

namespace Papers.arxiv_2602_03440

open Finset Polynomial
open scoped PowerSeries

/-! ### Private Helpers -/

private lemma sum_range_shift_Icc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range n, f (k + 1) = ∑ k ∈ Finset.Icc 1 n, f k := by
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
      by have := Finset.mem_Icc.mp hk; omega⟩)
    (fun _ _ ↦ rfl)

private lemma neg_one_pow_mul_sub {R : Type*} [Ring R] {j n : ℕ} (h : j ≤ n) :
    (-1 : R) ^ n * (-1 : R) ^ (n - j) = (-1 : R) ^ j := by
  rw [← pow_add, show n + (n - j) = 2 * (n - j) + j by omega, pow_add, pow_mul]
  norm_num

private lemma neg_one_pow_mul_self {R : Type*} [Ring R] (n : ℕ) :
    (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma harmonic_eq_sum_Icc (n : ℕ) :
    harmonic n = ∑ k ∈ Finset.Icc 1 n, ((k : ℚ))⁻¹ := by
  rw [← sum_range_shift_Icc]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, ih, Finset.sum_range_succ, Nat.cast_add_one]

private lemma aeval_Hw_X {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    Polynomial.aeval x (Hw n (X : ℚ[X])) = Hw n x := by
  rw [← AlgHom.coe_toRingHom, Hw_map]
  simp

/-! ### Cumulative Bernoulli Sum and Di-Bernoulli Identity -/

section CumulativeBernoulliSum

/-- Bernoulli-polynomial decomposition for every $n \ge 1$ and every nonzero $x$ in a field $K$
of characteristic $0$:
$\sum_{j=1}^{n-1} \left(\binom{n}{j} - 1\right) B_j x^{n - j - 1} =
\frac{1}{x} B_n(x) - \frac{1}{x} \sum_{j=0}^n B_j x^{n - j}$. -/
theorem sum_choose_sub_one_bernoulli_mul_pow_eq {K : Type*} [Field K] [Algebra ℚ K]
    {n : ℕ} (hn : 1 ≤ n) {x : K} (hx : x ≠ 0) :
    ∑ j ∈ Finset.Icc 1 (n - 1),
      ((n.choose j : K) - 1) * algebraMap ℚ K (_root_.bernoulli j) * x ^ (n - j - 1) =
      x⁻¹ * Polynomial.aeval x (Polynomial.bernoulli n) -
        x⁻¹ * ∑ j ∈ Finset.range (n + 1), algebraMap ℚ K (_root_.bernoulli j) * x ^ (n - j) := by
  have hber :
      Polynomial.aeval x (Polynomial.bernoulli n) =
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : K) * algebraMap ℚ K (_root_.bernoulli j) * x ^ (n - j) := by
    rw [Polynomial.bernoulli_def, map_sum]
    refine Finset.sum_bij (fun i _ ↦ n - i)
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
      (fun a ha b hb _ ↦ by rw [Finset.mem_range] at ha hb; omega)
      (fun j hj ↦ ⟨n - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
        by rw [Finset.mem_range] at hj; omega⟩)
      (fun i hi ↦ ?_)
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.sub_sub_self hin, Nat.choose_symm hin, aeval_monomial, map_mul, map_natCast]
    ring
  have hdiff :
      Polynomial.aeval x (Polynomial.bernoulli n) -
        ∑ j ∈ Finset.range (n + 1), algebraMap ℚ K (_root_.bernoulli j) * x ^ (n - j) =
        ∑ j ∈ Finset.Icc 1 (n - 1),
          ((n.choose j : K) - 1) * algebraMap ℚ K (_root_.bernoulli j) * x ^ (n - j) := by
    rw [hber, ← Finset.sum_sub_distrib]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
      sub_self, add_zero, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul,
      sub_self, add_zero, ← sum_range_shift_Icc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [← mul_sub, hdiff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n - 1 := (Finset.mem_Icc.mp hj).2
  have hpow : x ^ (n - j) = x * x ^ (n - j - 1) := by
    conv_lhs => rw [show n - j = (n - j - 1) + 1 by omega, pow_succ']
  rw [hpow]
  field_simp [hx]

/-- Counterexample showing that truncating the second sum in the Bernoulli-polynomial
decomposition to $1 \le j \le n - 1$ fails at $n = 2$, $x = 1$: the left-hand side is
$-\frac{1}{2}$, whereas the truncated right-hand side is $\frac{2}{3}$. -/
theorem not_sum_choose_sub_one_bernoulli_truncated_at_two_one :
    ∑ j ∈ Finset.Icc 1 (2 - 1),
      (((2 : ℕ).choose j : ℚ) - 1) * _root_.bernoulli j * (1 : ℚ) ^ (2 - j - 1) ≠
      (1 : ℚ)⁻¹ * (Polynomial.bernoulli 2).eval 1 -
        (1 : ℚ)⁻¹ * ∑ j ∈ Finset.Icc 1 (2 - 1), _root_.bernoulli j * (1 : ℚ) ^ (2 - j) := by
  have hb2 : (Polynomial.bernoulli 2).eval 1 = 1 / 6 := by
    rw [Polynomial.bernoulli_eval_one, ← bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1),
      _root_.bernoulli_two]
    norm_num
  rw [show (2 - 1 : ℕ) = 1 from rfl, Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton,
    hb2, _root_.bernoulli_one]
  norm_num

/-- Polynomial derivative identity in $\mathbb{Q}[X]$: for every $n \ge 1$,
$\sum_{j=0}^n B_j X^{n-j} = B_n(X) - n \cdot {}_H w_n^{(X)} + X \frac{d}{dX} {}_H w_n^{(X)}$. -/
theorem sum_bernoulli_mul_X_pow_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), C (_root_.bernoulli j) * (X : ℚ[X]) ^ (n - j) =
      Polynomial.bernoulli n - (n : ℚ[X]) * Hw n (X : ℚ[X]) +
        X * (Hw n (X : ℚ[X])).derivative := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h9 := sum_choose_sub_one_mul_bernoulli_div_mul_X_pow_eq (by omega : 1 ≤ m + 1)
  have hderiv :
      ((m + 1 : ℕ) : ℚ[X]) * (Hw (m + 1) (X : ℚ[X]) - C (harmonic (m + 1)) * X ^ (m + 1)) -
        X * (Hw (m + 1) (X : ℚ[X]) - C (harmonic (m + 1)) * X ^ (m + 1)).derivative =
        ((m + 1 : ℕ) : ℚ[X]) * Hw (m + 1) (X : ℚ[X]) -
          X * (Hw (m + 1) (X : ℚ[X])).derivative := by
    have hpow : X * (X : ℚ[X]) ^ m = (X : ℚ[X]) ^ (m + 1) := by rw [pow_succ']
    rw [derivative_sub, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, C_eq_natCast]
    linear_combination -((m + 1 : ℕ) : ℚ[X]) * C (harmonic (m + 1)) * hpow
  have hlhs_op :
      ((m + 1 : ℕ) : ℚ[X]) *
          (∑ j ∈ Finset.Icc 1 (m + 1),
            C ((((m + 1).choose j : ℚ) - 1) * (_root_.bernoulli j / (j : ℚ))) *
              (X : ℚ[X]) ^ (m + 1 - j)) -
        X *
          (∑ j ∈ Finset.Icc 1 (m + 1),
            C ((((m + 1).choose j : ℚ) - 1) * (_root_.bernoulli j / (j : ℚ))) *
              (X : ℚ[X]) ^ (m + 1 - j)).derivative =
        ∑ j ∈ Finset.range (m + 2),
          C ((((m + 1).choose j : ℚ) - 1) * _root_.bernoulli j) * (X : ℚ[X]) ^ (m + 1 - j) := by
    rw [derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    simp only [Nat.choose_self, Nat.cast_one, sub_self, zero_mul, map_zero, mul_zero, add_zero]
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, sub_self, zero_mul, map_zero,
      zero_mul, add_zero, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, sub_self,
      zero_mul, map_zero, zero_mul, add_zero, sum_range_shift_Icc m (fun j ↦
        C ((((m + 1).choose j : ℚ) - 1) * _root_.bernoulli j) * (X : ℚ[X]) ^ (m + 1 - j))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    rw [derivative_C_mul, derivative_X_pow, C_eq_natCast]
    have hpow : X * (((m + 1 - j : ℕ) : ℚ[X]) * X ^ (m + 1 - j - 1)) =
        ((m + 1 - j : ℕ) : ℚ[X]) * X ^ (m + 1 - j) := by
      have hsub : m + 1 - j = (m + 1 - j - 1) + 1 := by omega
      calc X * (((m + 1 - j : ℕ) : ℚ[X]) * X ^ (m + 1 - j - 1))
          = ((m + 1 - j : ℕ) : ℚ[X]) * (X * X ^ (m + 1 - j - 1)) := by ring
        _ = ((m + 1 - j : ℕ) : ℚ[X]) * X ^ (m + 1 - j) := by
          congr 1; conv_rhs => rw [hsub, pow_succ']
    have hcoeff :
        ((m + 1 : ℕ) : ℚ[X]) *
            C ((((m + 1).choose j : ℚ) - 1) * (_root_.bernoulli j / (j : ℚ))) -
          C ((((m + 1).choose j : ℚ) - 1) * (_root_.bernoulli j / (j : ℚ))) *
            ((m + 1 - j : ℕ) : ℚ[X]) =
          C ((((m + 1).choose j : ℚ) - 1) * _root_.bernoulli j) := by
      rw [← C_eq_natCast, ← C_eq_natCast, ← map_mul, ← map_mul, ← map_sub]
      congr 1
      have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hj1)
      rw [Nat.cast_sub (by omega : j ≤ m + 1)]
      push_cast; field_simp [hj0]; ring
    calc ((m + 1 : ℕ) : ℚ[X]) *
          (C ((((m + 1).choose j : ℚ) - 1) * (_root_.bernoulli j / (j : ℚ))) *
            (X : ℚ[X]) ^ (m + 1 - j)) -
          X * (C ((((m + 1).choose j : ℚ) - 1) * (_root_.bernoulli j / (j : ℚ))) *
            (((m + 1 - j : ℕ) : ℚ[X]) * (X : ℚ[X]) ^ (m + 1 - j - 1)))
        = (((m + 1 : ℕ) : ℚ[X]) *
            C ((((m + 1).choose j : ℚ) - 1) * (_root_.bernoulli j / (j : ℚ))) -
            C ((((m + 1).choose j : ℚ) - 1) * (_root_.bernoulli j / (j : ℚ))) *
              ((m + 1 - j : ℕ) : ℚ[X])) * (X : ℚ[X]) ^ (m + 1 - j) := by
          rw [mul_left_comm X (C _), hpow]; ring
      _ = C ((((m + 1).choose j : ℚ) - 1) * _root_.bernoulli j) * (X : ℚ[X]) ^ (m + 1 - j) := by
          rw [hcoeff]
  have hber :
      (∑ j ∈ Finset.range (m + 2),
        C ((((m + 1).choose j : ℚ) - 1) * _root_.bernoulli j) * (X : ℚ[X]) ^ (m + 1 - j)) =
        Polynomial.bernoulli (m + 1) -
          ∑ j ∈ Finset.range (m + 2), C (_root_.bernoulli j) * (X : ℚ[X]) ^ (m + 1 - j) := by
    have hber_rev :
        Polynomial.bernoulli (m + 1) =
          ∑ j ∈ Finset.range (m + 2),
            C (((m + 1).choose j : ℚ) * _root_.bernoulli j) * (X : ℚ[X]) ^ (m + 1 - j) := by
      rw [Polynomial.bernoulli_def]
      refine Finset.sum_bij (fun i _ ↦ m + 1 - i)
        (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
        (fun a ha b hb _ ↦ by rw [Finset.mem_range] at ha hb; omega)
        (fun j hj ↦ ⟨m + 1 - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
          by rw [Finset.mem_range] at hj; omega⟩)
        (fun i hi ↦ ?_)
      have him : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.sub_sub_self him, Nat.choose_symm him, ← C_mul_X_pow_eq_monomial,
        mul_comm (_root_.bernoulli (m + 1 - i))]
    rw [hber_rev, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_mul, ← map_sub]
    congr 2; ring
  have hmain := congrArg (fun p : ℚ[X] ↦ ((m + 1 : ℕ) : ℚ[X]) * p - X * p.derivative) h9
  rw [hlhs_op, hderiv, hber] at hmain
  linear_combination -hmain

private lemma descPochhammer_eq_prod_range (R : Type*) [CommRing R] (k : ℕ) :
    descPochhammer R k = ∏ i ∈ Finset.range k, (X - C (i : R)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [descPochhammer_succ_right, ih, Finset.prod_range_succ, C_eq_natCast]

private lemma derivative_descPochhammer (R : Type*) [CommRing R] (k : ℕ) :
    (descPochhammer R k).derivative =
      ∑ j ∈ Finset.range k, ∏ i ∈ (Finset.range k).erase j, (X - C (i : R)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, derivative_mul, derivative_sub, derivative_X,
      derivative_natCast, sub_zero, mul_one, ih, Finset.sum_mul, Finset.sum_range_succ]
    have htop : ∏ i ∈ (Finset.range (k + 1)).erase k, (X - C (i : R)) = descPochhammer R k := by
      have herase : (Finset.range (k + 1)).erase k = Finset.range k := by
        ext i; simp only [Finset.mem_erase, Finset.mem_range]; omega
      rw [herase, descPochhammer_eq_prod_range]
    have hrest :
        ∑ j ∈ Finset.range k,
          (∏ i ∈ (Finset.range k).erase j, (X - C (i : R))) * (X - (k : R[X])) =
          ∑ j ∈ Finset.range k, ∏ i ∈ (Finset.range (k + 1)).erase j, (X - C (i : R)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hkmem : k ∈ (Finset.range (k + 1)).erase j :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩
      have herase2 : ((Finset.range (k + 1)).erase j).erase k = (Finset.range k).erase j := by
        ext i; simp only [Finset.mem_erase, Finset.mem_range]; omega
      rw [← Finset.mul_prod_erase ((Finset.range (k + 1)).erase j) (fun i ↦ X - C (i : R)) hkmem,
        herase2, mul_comm, C_eq_natCast]
    rw [htop, hrest]

/-- Explicit derivative evaluation for `Hw n (X : ℚ[X])` over any commutative
$\mathbb{Q}$-algebra $R$:
$\mathrm{aeval}_x\bigl(\frac{d}{dX} {}_H w_n^{(X)}\bigr) =
\sum_{k=1}^n \genfrac{\{}{\}}{0pt}{}{n}{k} \left(\sum_{j=0}^{k-1}
\prod_{\substack{0 \le i < k \\ i \ne j}} (x - i)\right) H_k$. -/
theorem derivative_Hw_X_aeval {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    Polynomial.aeval x (Hw n (X : ℚ[X])).derivative =
      ∑ k ∈ Finset.Icc 1 n,
        (Nat.stirlingSecond n k : R) *
          (∑ j ∈ Finset.range k, ∏ i ∈ (Finset.range k).erase j, (x - (i : R))) *
          algebraMap ℚ R (harmonic k) := by
  rw [Hw_def]
  simp_rw [Polynomial.aeval_X_left_apply, Polynomial.algebraMap_eq, ← C_eq_natCast]
  rw [derivative_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [derivative_mul, derivative_natCast, derivative_C, zero_mul, zero_add, mul_zero,
    add_zero, derivative_descPochhammer, map_mul, map_natCast, map_sum, map_prod, map_sub,
    aeval_X, aeval_C]

/-- Pointwise polynomial identity over any commutative $\mathbb{Q}$-algebra $R$: for every
$n \ge 1$ and $x \in R$,
$\sum_{j=0}^n B_j x^{n-j} = x \sum_{k=1}^n \genfrac{\{}{\}}{0pt}{}{n}{k}
\left(\sum_{j=0}^{k-1} \prod_{i \ne j} (x - i)\right) H_k - n H_n x^n -
n \sum_{j=1}^{n-1} \left(\binom{n}{j} - 1\right) \frac{B_j}{j} x^{n-j} + B_n(x)$. -/
theorem sum_bernoulli_mul_pow_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 1 ≤ n) (x : R) :
    ∑ j ∈ Finset.range (n + 1), algebraMap ℚ R (_root_.bernoulli j) * x ^ (n - j) =
      x * ∑ k ∈ Finset.Icc 1 n,
        (Nat.stirlingSecond n k : R) *
          (∑ j ∈ Finset.range k, ∏ i ∈ (Finset.range k).erase j, (x - (i : R))) *
          algebraMap ℚ R (harmonic k) -
        (n : R) * algebraMap ℚ R (harmonic n) * x ^ n -
        (n : R) * ∑ j ∈ Finset.Icc 1 (n - 1),
          ((n.choose j : R) - 1) * algebraMap ℚ R (_root_.bernoulli j / (j : ℚ)) * x ^ (n - j) +
        Polynomial.aeval x (Polynomial.bernoulli n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (Polynomial.aeval x) (sum_bernoulli_mul_X_pow_eq (by omega : 1 ≤ m + 1))
  have h9 := sum_choose_sub_one_mul_bernoulli_div_eq_Hw (R := R) (by omega : 1 ≤ m + 1) x
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.choose_self, Nat.cast_one, sub_self,
    zero_mul, zero_mul, add_zero] at h9
  simp only [map_sum, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, aeval_natCast,
    aeval_Hw_X, derivative_Hw_X_aeval, Nat.add_sub_cancel] at h ⊢
  rw [h]
  linear_combination ((m + 1 : ℕ) : R) * h9

private lemma derivative_descPochhammer_eval_neg_one (k : ℕ) :
    (descPochhammer ℚ k).derivative.eval (-1 : ℚ) =
      (-1 : ℚ) ^ (k - 1) * (k.factorial : ℚ) * harmonic k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_descPochhammer, eval_finsetSum, Nat.add_sub_cancel]
    have hfull : (∏ i ∈ Finset.range (k + 1), ((-1 : ℚ) - (i : ℚ))) =
        (-1 : ℚ) ^ (k + 1) * ((k + 1).factorial : ℚ) := by
      rw [← descPochhammer_eval_eq_prod_range]
      induction (k + 1) with
      | zero => simp
      | succ m ih =>
        rw [descPochhammer_succ_eval, ih, pow_succ, Nat.factorial_succ]
        push_cast; ring
    have hterm : ∀ j ∈ Finset.range (k + 1),
        (∏ i ∈ (Finset.range (k + 1)).erase j, (X - C (i : ℚ))).eval (-1 : ℚ) =
          (-1 : ℚ) ^ k * ((k + 1).factorial : ℚ) / ((j : ℚ) + 1) := fun j hj ↦ by
      rw [eval_prod]
      simp_rw [eval_sub, eval_X, eval_C]
      have hmul := Finset.mul_prod_erase (Finset.range (k + 1)) (fun i ↦ (-1 : ℚ) - (i : ℚ)) hj
      rw [hfull] at hmul
      have hne : ((-1 : ℚ) - (j : ℚ)) ≠ 0 := by
        have hpos : (0 : ℚ) < (j : ℚ) + 1 := by positivity
        linarith
      have hdiv := congrArg (· / ((-1 : ℚ) - (j : ℚ))) hmul
      rw [mul_div_cancel_left₀ _ hne] at hdiv
      rw [hdiv, pow_succ', show (-1 : ℚ) - (j : ℚ) = -((j : ℚ) + 1) by ring]
      field_simp [show (j : ℚ) + 1 ≠ 0 by positivity]
    rw [Finset.sum_congr rfl hterm, harmonic_eq_sum_Icc, ← sum_range_shift_Icc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; rw [div_eq_mul_inv]

/-- Alternating cumulative Bernoulli identity at $x = -1$: for every $n \ge 1$,
$\sum_{j=0}^n B_j = \sum_{k=1}^n (-1)^{n-k} \genfrac{\{}{\}}{0pt}{}{n}{k} k!\, H_k^2 +
B_n(1) + n - n^2 - 1$. -/
theorem sum_bernoulli_eq_sum_stirlingSecond_factorial_harmonic_sq {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), _root_.bernoulli j =
      (∑ k ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ (n - k) * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) *
          harmonic k ^ 2) +
        (Polynomial.bernoulli n).eval 1 + (n : ℚ) - (n : ℚ) ^ 2 - 1 := by
  have heval := congrArg ((-1 : ℚ) ^ n * Polynomial.eval (-1 : ℚ) ·) (sum_bernoulli_mul_X_pow_eq hn)
  have hlhs :
      (-1 : ℚ) ^ n *
        (∑ j ∈ Finset.range (n + 1),
          C (_root_.bernoulli j) * (X : ℚ[X]) ^ (n - j)).eval (-1 : ℚ) =
        (∑ j ∈ Finset.range (n + 1), _root_.bernoulli j) + 1 := by
    rw [eval_finsetSum, Finset.mul_sum]
    have hterm :
        (∑ j ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ n * (C (_root_.bernoulli j) * (X : ℚ[X]) ^ (n - j)).eval (-1 : ℚ)) =
          ∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j * _root_.bernoulli j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      calc (-1 : ℚ) ^ n * (_root_.bernoulli j * (-1 : ℚ) ^ (n - j))
          = _root_.bernoulli j * ((-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - j)) := by ring
        _ = (-1 : ℚ) ^ j * _root_.bernoulli j := by rw [neg_one_pow_mul_sub hjle]; ring
    rw [hterm]
    have hdiff :
        (∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j * _root_.bernoulli j) -
          ∑ j ∈ Finset.range (n + 1), _root_.bernoulli j = 1 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
      · simp [_root_.bernoulli_one]; norm_num
      · intro j _ hne
        cases j with
        | zero => simp
        | succ j =>
          rcases Nat.even_or_odd (j + 1) with hev | hod
          · rw [hev.neg_one_pow]; ring
          · rw [_root_.bernoulli_eq_zero_of_odd hod (by omega : 1 < j + 1)]; ring
      · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) h
    linarith
  have hber_neg :
      (-1 : ℚ) ^ n * (Polynomial.bernoulli n).eval (-1 : ℚ) =
        (Polynomial.bernoulli n).eval 1 + (n : ℚ) := by
    rw [Polynomial.bernoulli_eval_neg n 1, ← mul_assoc, neg_one_pow_mul_self, one_mul,
      one_pow, mul_one]
  have hHw_neg :
      (-1 : ℚ) ^ n * ((n : ℚ[X]) * Hw n (X : ℚ[X])).eval (-1 : ℚ) = (n : ℚ) ^ 2 := by
    have hHw_eval : (Hw n (X : ℚ[X])).eval (-1 : ℚ) = Hw n (-1 : ℚ) := by
      simpa using aeval_Hw_X (R := ℚ) n (-1 : ℚ)
    rw [eval_mul, eval_natCast, hHw_eval, Hw_neg_one_eq]
    calc (-1 : ℚ) ^ n * ((n : ℚ) * ((-1 : ℚ) ^ n * (n : ℚ)))
        = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) * ((n : ℚ) * (n : ℚ)) := by ring
      _ = (n : ℚ) ^ 2 := by rw [neg_one_pow_mul_self]; ring
  have hderiv_eval :
      (-1 : ℚ) ^ n * (X * (Hw n (X : ℚ[X])).derivative).eval (-1 : ℚ) =
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℚ) ^ (n - k) * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) *
            harmonic k ^ 2 := by
    have hdw : (Hw n (X : ℚ[X])).derivative.eval (-1 : ℚ) =
        ∑ k ∈ Finset.Icc 1 n,
          (Nat.stirlingSecond n k : ℚ) * ((-1 : ℚ) ^ (k - 1) * (k.factorial : ℚ) * harmonic k) *
            harmonic k := by
      rw [Hw_def]
      simp_rw [Polynomial.aeval_X_left_apply, Polynomial.algebraMap_eq, ← C_eq_natCast]
      rw [derivative_sum, eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [derivative_mul, derivative_C, zero_mul, mul_zero, add_zero, zero_add, eval_mul,
        eval_C, derivative_descPochhammer_eval_neg_one]
    rw [eval_mul, eval_X, hdw, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hpow : (-1 : ℚ) ^ n * ((-1 : ℚ) * (-1 : ℚ) ^ (k - 1)) = (-1 : ℚ) ^ (n - k) := by
      have h1 : (-1 : ℚ) * (-1 : ℚ) ^ (k - 1) = (-1 : ℚ) ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [h1, ← pow_add, show n + k = (n - k) + 2 * k by omega, pow_add, pow_mul]; norm_num
    calc (-1 : ℚ) ^ n * (-1 * ((Nat.stirlingSecond n k : ℚ) *
          ((-1 : ℚ) ^ (k - 1) * (k.factorial : ℚ) * harmonic k) * harmonic k))
        = ((-1 : ℚ) ^ n * (-1 * (-1 : ℚ) ^ (k - 1))) *
            (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) * harmonic k ^ 2 := by ring
      _ = (-1 : ℚ) ^ (n - k) * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) *
            harmonic k ^ 2 := by rw [hpow]
  rw [hlhs, eval_add, eval_sub, mul_add, mul_sub, hber_neg, hHw_neg, hderiv_eval] at heval
  linarith

private noncomputable def harmonicSqSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ if k = 0 then (0 : ℚ) else harmonic k ^ 2

private lemma one_sub_X_mul_harmonicSqSeries :
    (1 - PowerSeries.X) * harmonicSqSeries =
      PowerSeries.polylogSeries 1 ^ 2 + PowerSeries.polylogSeries 2 := by
  ext n
  rw [sub_mul, one_mul, map_sub, map_add, sq]
  cases n with
  | zero =>
    simp [harmonicSqSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    cases n with
    | zero =>
      simp [harmonicSqSeries, PowerSeries.coeff_mul, Nat.sum_antidiagonal_succ]
    | succ m =>
      have hlhs :
          PowerSeries.coeff (m + 2) harmonicSqSeries -
            PowerSeries.coeff (m + 2) (PowerSeries.X * harmonicSqSeries) =
            harmonic (m + 2) ^ 2 - harmonic (m + 1) ^ 2 := by
        rw [PowerSeries.coeff_succ_X_mul]; simp [harmonicSqSeries]
      have hsq :
          PowerSeries.coeff (m + 2) (PowerSeries.polylogSeries 1 * PowerSeries.polylogSeries 1) =
            2 * harmonic (m + 1) / ((m : ℚ) + 2) := by
        rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ', Finset.sum_range_succ]
        simp only [PowerSeries.coeff_polylogSeries_zero, zero_mul, mul_zero, Nat.sub_self]
        have h1 : (∑ i ∈ Finset.range (m + 1), 1 / ((i : ℚ) + 1)) = harmonic (m + 1) := by
          rw [harmonic_eq_sum_Icc, ← sum_range_shift_Icc]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          push_cast; rw [one_div]
        have h2 : (∑ i ∈ Finset.range (m + 1), 1 / ((m : ℚ) + 1 - (i : ℚ))) = harmonic (m + 1) := by
          rw [← h1]
          refine Finset.sum_bij (fun i _ ↦ m - i)
            (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
            (fun a ha b hb hab ↦ by rw [Finset.mem_range] at ha hb; omega)
            (fun j hj ↦ ⟨m - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
              by rw [Finset.mem_range] at hj; omega⟩)
            (fun i hi ↦ ?_)
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Nat.cast_sub him]; ring_nf
        have hsum_split :
            (∑ i ∈ Finset.range (m + 1),
              PowerSeries.coeff (i + 1) (PowerSeries.polylogSeries 1) *
                PowerSeries.coeff (m + 2 - (i + 1)) (PowerSeries.polylogSeries 1)) =
              (1 / ((m : ℚ) + 2)) *
                ((∑ i ∈ Finset.range (m + 1), 1 / ((i : ℚ) + 1)) +
                  ∑ i ∈ Finset.range (m + 1), 1 / ((m : ℚ) + 1 - (i : ℚ))) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have him : i < m + 1 := Finset.mem_range.mp hi
          rw [show m + 2 - (i + 1) = (m - i) + 1 by omega,
            PowerSeries.coeff_polylogSeries_succ, PowerSeries.coeff_polylogSeries_succ,
            zpow_one, zpow_one, Nat.cast_sub (Nat.lt_succ_iff.mp him)]
          have hi1 : (i : ℚ) + 1 ≠ 0 := by positivity
          have hmi : (m : ℚ) - (i : ℚ) + 1 ≠ 0 := by
            have : (i : ℚ) ≤ (m : ℚ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp him); linarith
          have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
          rw [show (m : ℚ) + 1 - (i : ℚ) = (m : ℚ) - (i : ℚ) + 1 by ring]
          field_simp [hi1, hmi, hm2]; ring
        rw [add_zero, add_zero, hsum_split, h1, h2]; ring
      have hli2 :
          PowerSeries.coeff (m + 2) (PowerSeries.polylogSeries 2) = 1 / ((m : ℚ) + 2) ^ 2 := by
        rw [show m + 2 = (m + 1) + 1 from rfl, PowerSeries.coeff_polylogSeries_succ]
        push_cast; rw [zpow_two, one_div]; ring_nf
      rw [hlhs, hsq, hli2, harmonic_succ]
      push_cast
      have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
      field_simp [hm2]; ring

private lemma one_sub_exp_neg_mul_intPolyBernoulliSeries_one :
    (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) * PowerSeries.intPolyBernoulliSeries 1 =
      PowerSeries.X := by
  have hint1 : PowerSeries.intPolyBernoulliSeries 1 =
      PowerSeries.exp ℚ * _root_.bernoulliPowerSeries ℚ := by
    ext n
    rw [PowerSeries.coeff_intPolyBernoulliSeries, Bernoulli.intPolyBernoulli_one_left,
      PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum :
        (∑ p ∈ Finset.range (n + 1),
          PowerSeries.coeff p (PowerSeries.exp ℚ) *
            PowerSeries.coeff (n - p) (_root_.bernoulliPowerSeries ℚ)) =
          (∑ p ∈ Finset.range (n + 1),
            _root_.bernoulli (n - p) * (n.choose p : ℚ)) / (n.factorial : ℚ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      rw [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply,
        _root_.bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self,
        RingHom.id_apply, Nat.choose_eq_factorial_div_factorial hpn,
        Nat.cast_div_charZero (Nat.factorial_mul_factorial_dvd_factorial hpn)]
      have hp0 : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have hnp0 : ((n - p).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - p))
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      push_cast; field_simp [hp0, hnp0, hn0]
    rw [hsum, ← Polynomial.bernoulli_eval_one, Polynomial.bernoulli_def, Polynomial.eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hexp_u : (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) * PowerSeries.exp ℚ =
      PowerSeries.exp ℚ - 1 := by
    rw [sub_mul, one_mul, mul_comm (PowerSeries.evalNegHom (PowerSeries.exp ℚ)) (PowerSeries.exp ℚ),
      PowerSeries.exp_mul_exp_neg_eq_one]
  calc (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) * PowerSeries.intPolyBernoulliSeries 1
      = ((1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) * PowerSeries.exp ℚ) *
          _root_.bernoulliPowerSeries ℚ := by rw [hint1, mul_assoc]
    _ = _root_.bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1) := by rw [hexp_u, mul_comm]
    _ = PowerSeries.X := _root_.bernoulliPowerSeries_mul_exp_sub_one ℚ

private lemma coeff_one_sub_exp_neg_pow_rat_eq (k n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) ^ k) =
      (-1 : ℚ) ^ (n - k) * (k.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ) /
        (n.factorial : ℚ) := by
  have h1 : 1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ) =
      -PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ - 1) := by
    change 1 - PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) =
      -PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ - 1)
    rw [map_sub, map_one, neg_sub]
  have hneg : (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) ^ k =
      PowerSeries.C ((-1 : ℚ) ^ k * (k.factorial : ℚ)) *
        PowerSeries.rescale (-1 : ℚ) (PowerSeries.stirlingSecondPow ℚ k) := by
    rw [h1, neg_pow, ← map_pow, PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
      PowerSeries.smul_eq_C_mul]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hneg, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_stirlingSecondPow,
    Algebra.algebraMap_self, RingHom.id_apply]
  rcases lt_or_ge n k with hlt | hle
  · simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
  · have hpow : (-1 : ℚ) ^ k * (-1 : ℚ) ^ n = (-1 : ℚ) ^ (n - k) := by
      rw [← pow_add, show k + n = 2 * k + (n - k) by omega, pow_add, pow_mul]; norm_num
    linear_combination
      ((k.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ) / (n.factorial : ℚ)) * hpow

/-- Evaluation of the signed Stirling–harmonic-squared sum in terms of di-Bernoulli numbers and
polynomials: for every $n \in \mathbb{N}$,
$\sum_{k=1}^n (-1)^{n-k} \genfrac{\{}{\}}{0pt}{}{n}{k} k!\, H_k^2 =
\mathbb{B}_n^{(2)}(1) - \mathbb{B}_n^{(2)} + n (n - 1)$. -/
theorem sum_signed_stirlingSecond_mul_factorial_mul_harmonic_sq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℚ) ^ (n - k) * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) * harmonic k ^ 2 =
      (Polynomial.polyBernoulli 2 n).eval 1 - Bernoulli.polyBernoulli 2 n +
        (n : ℚ) * ((n : ℚ) - 1) := by
  let U : PowerSeries ℚ := 1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)
  have hU : PowerSeries.HasSubst U := PowerSeries.hasSubst_one_sub_exp_neg
  have hsub := congrArg (PowerSeries.substAlgHom hU) one_sub_X_mul_harmonicSqSeries
  simp only [map_mul, map_sub, map_one, map_add, map_pow, PowerSeries.substAlgHom_X,
    PowerSeries.coe_substAlgHom] at hsub
  rw [PowerSeries.subst_one_sub_exp_neg_polylogSeries 1,
    PowerSeries.subst_one_sub_exp_neg_polylogSeries 2,
    one_sub_exp_neg_mul_intPolyBernoulliSeries_one] at hsub
  have h1U : (1 : PowerSeries ℚ) - U = PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
    dsimp only [U]; ring
  rw [h1U] at hsub
  have hmul_exp := congrArg (PowerSeries.exp ℚ * ·) hsub
  have hL : PowerSeries.exp ℚ * (PowerSeries.evalNegHom (PowerSeries.exp ℚ) *
      PowerSeries.subst U harmonicSqSeries) = PowerSeries.subst U harmonicSqSeries := by
    rw [← mul_assoc, PowerSeries.exp_mul_exp_neg_eq_one, one_mul]
  have hR : PowerSeries.exp ℚ *
      (PowerSeries.X ^ 2 + U * PowerSeries.intPolyBernoulliSeries 2) =
      PowerSeries.X ^ 2 * PowerSeries.exp ℚ +
        (PowerSeries.exp ℚ - 1) * PowerSeries.intPolyBernoulliSeries 2 := by
    have hexp_u : PowerSeries.exp ℚ * U = PowerSeries.exp ℚ - 1 := by
      dsimp only [U]; rw [mul_sub, mul_one, PowerSeries.exp_mul_exp_neg_eq_one]
    rw [mul_add, ← mul_assoc, hexp_u]; ring
  rw [hL, hR] at hmul_exp
  have hmul_fac := congrArg (· * (n.factorial : ℚ)) (congrArg (PowerSeries.coeff n) hmul_exp)
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hlhs :
      PowerSeries.coeff n (PowerSeries.subst U harmonicSqSeries) * (n.factorial : ℚ) =
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℚ) ^ (n - k) * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) *
            harmonic k ^ 2 := by
    rw [PowerSeries.coeff_subst' hU,
      finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)),
      Finset.sum_mul, Finset.sum_range_succ']
    · simp only [harmonicSqSeries, PowerSeries.coeff_mk, ↓reduceIte, smul_eq_mul, zero_mul,
        add_zero]
      rw [sum_range_shift_Icc n (fun k ↦
        (if k = 0 then (0 : ℚ) else harmonic k ^ 2) * PowerSeries.coeff n (U ^ k) *
          (n.factorial : ℚ))]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [ite_eq_right (Nat.ne_of_gt hk1), coeff_one_sub_exp_neg_pow_rat_eq]
      field_simp [hn0]
    · intro k hk
      rw [Function.mem_support, smul_eq_mul, coeff_one_sub_exp_neg_pow_rat_eq] at hk
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hnk
      simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k)] at hk
  have hrhs1 :
      PowerSeries.coeff n (PowerSeries.X ^ 2 * PowerSeries.exp ℚ) * (n.factorial : ℚ) =
        (n : ℚ) * ((n : ℚ) - 1) := by
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero =>
        rw [mul_comm (PowerSeries.X ^ 2), PowerSeries.coeff_mul_X_pow']
        simp
      | succ m =>
        rw [mul_comm (PowerSeries.X ^ 2), PowerSeries.coeff_mul_X_pow',
          ite_eq_left (by omega : 2 ≤ m + 1 + 1), show m + 1 + 1 - 2 = m by omega,
          PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply,
          Nat.factorial_succ (m + 1), Nat.factorial_succ m]
        push_cast
        have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp [hm0]; ring
  have hrhs2 :
      PowerSeries.coeff n ((PowerSeries.exp ℚ - 1) * PowerSeries.intPolyBernoulliSeries 2) *
        (n.factorial : ℚ) =
        (Polynomial.polyBernoulli 2 n).eval 1 - Bernoulli.polyBernoulli 2 n := by
    rw [sub_mul, one_mul, map_sub, sub_mul, PowerSeries.coeff_intPolyBernoulliSeries,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Bernoulli.intPolyBernoulli_natCast,
      div_mul_cancel₀ _ hn0]
    congr 1
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Polynomial.polyBernoulli_def, Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_bij (fun p _ ↦ n - p)
      (fun p hp ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hp; omega))
      (fun a ha b hb _ ↦ by rw [Finset.mem_range] at ha hb; omega)
      (fun j hj ↦ ⟨n - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
        by rw [Finset.mem_range] at hj; omega⟩)
      (fun p hp ↦ ?_)
    have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply,
      PowerSeries.coeff_intPolyBernoulliSeries, Bernoulli.intPolyBernoulli_natCast,
      Nat.sub_sub_self hpn, Polynomial.eval_monomial, one_pow, mul_one,
      Nat.choose_symm hpn, Nat.choose_eq_factorial_div_factorial hpn,
      Nat.cast_div_charZero (Nat.factorial_mul_factorial_dvd_factorial hpn)]
    have hp0 : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hnp0 : ((n - p).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - p))
    push_cast; field_simp [hp0, hnp0]
  rw [map_add, add_mul, hrhs1, hrhs2, hlhs] at hmul_fac
  linarith

/-- Cumulative Bernoulli sum formula in terms of di-Bernoulli numbers and polynomials: for every
integer $n \ge 2$,
$\sum_{j=0}^n B_j = \mathbb{B}_n^{(2)}(1) + B_n - \mathbb{B}_n^{(2)} - 1$. -/
theorem sum_bernoulli_eq_polyBernoulli {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), _root_.bernoulli j =
      (Polynomial.polyBernoulli 2 n).eval 1 + _root_.bernoulli n -
        Bernoulli.polyBernoulli 2 n - 1 := by
  have h14 := sum_bernoulli_eq_sum_stirlingSecond_factorial_harmonic_sq (by omega : 1 ≤ n)
  have h500 := sum_signed_stirlingSecond_mul_factorial_mul_harmonic_sq n
  have hbn : (Polynomial.bernoulli n).eval 1 = _root_.bernoulli n := by
    rw [Polynomial.bernoulli_eval_one, ← bernoulli_eq_bernoulli'_of_ne_one (by omega : n ≠ 1)]
  rw [h14, h500, hbn]; ring

/-- Sharpness witness for the $n \ge 2$ condition in the cumulative Bernoulli sum formula: at
$n = 1$, $\sum_{j=0}^1 B_j = \frac{1}{2} \ne -\frac{1}{2} =
\mathbb{B}_1^{(2)}(1) + B_1 - \mathbb{B}_1^{(2)} - 1$. -/
theorem not_sum_bernoulli_eq_polyBernoulli_at_one :
    ∑ j ∈ Finset.range 2, _root_.bernoulli j ≠
      (Polynomial.polyBernoulli 2 1).eval 1 + _root_.bernoulli 1 -
        Bernoulli.polyBernoulli 2 1 - 1 := by
  have h1 : (Polynomial.polyBernoulli 2 1).eval 1 = 5 / 4 := by
    rw [Polynomial.polyBernoulli_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_self, Bernoulli.polyBernoulli_def,
      Finset.sum_range_succ, Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self]
    norm_num
  have h2 : Bernoulli.polyBernoulli 2 1 = 1 / 4 := by
    rw [Bernoulli.polyBernoulli_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self]; norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_one, _root_.bernoulli_zero, _root_.bernoulli_one,
    h1, h2]
  norm_num

end CumulativeBernoulliSum

end Papers.arxiv_2602_03440
