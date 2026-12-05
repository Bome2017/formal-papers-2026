module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, "Study on
   Morgan-Voyce type polynomials with Euler-Seidel algorithm", arXiv:2607.13489,
   https://arxiv.org/abs/2607.13489v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_13489/README.md.
-/

public import Papers.arxiv_2607_13489.EulerSeidelAndMorganVoyce

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Morgan–Voyce Type Polynomials $K_n(x)$, $J_n(x)$, and $L_n(x)$ and Generating Functions

This module formalizes the definitions, explicit binomial sums, low-degree evaluations, and formal
exponential generating functions of the Morgan–Voyce type polynomials $K_n(x)$, $J_n(x)$, and
$L_n(x)$ from Section 3, Part B (lines 330–515) of Taekyun Kim and Dae San Kim, *Study on
Morgan-Voyce type polynomials with Euler-Seidel algorithm* (`arXiv:2607.13489v1`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2607_13489.polyK`, `Papers.arxiv_2607_13489.polyJ`,
  `Papers.arxiv_2607_13489.polyL`: the Morgan–Voyce type polynomials $K_n(X)$, $J_n(X)$, and
  $L_n(X)$ over a commutative $\mathbb{Q}$-algebra $R$, together with their explicit binomial sum
  formulas, pointwise evaluation forms, low-degree specializations ($n = 1, 2, 3, 4$), and
  ring-homomorphism compatibility.
- `Papers.arxiv_2607_13489.egf_polyL`, `Papers.arxiv_2607_13489.egf_polyJ`,
  `Papers.arxiv_2607_13489.egf_polyK`: formal exponential generating functions for $L_n(x)$,
  $J_n(x)$, and $K_n(x)$.

## Source correspondence

Source file: `TK_Kim.tex`, Section 3 (lines 330–515):

- Eqs. (22)–(23) (lines 330–338): `polyK`, `polyK_def`, `polyK_zero`, `eval_polyK`,
  `eval_polyK_div`, `map_polyK`, `polyJ`, `polyJ_def`, `polyJ_zero`, `polyJ_succ`, `polyJ_eq_sub`,
  `map_polyJ`, `polyJ_eq_sum`, `eval_polyJ`, `eval_polyJ_div`.
- Eqs. (24)–(25) (lines 339–348): `egf_polyK`.
- Low-degree formulas (lines 373–378, 435–440, 495–499): `polyK_one`–`polyK_four`,
  `polyJ_one`–`polyJ_four`, `polyL_one`–`polyL_four`.
- Eqs. (29)–(30) (lines 403–412): `egf_polyJ`.
- Eqs. (33)–(35) (lines 451–464): `polyL`, `polyL_def`, `polyL_zero`, `polyL_succ`, `polyL_eq_sub`,
  `map_polyL`, `polyL_eq_sum`, `polyL_eq_sum_Icc`, `eval_polyL`, `eval_polyL_div`,
  `eval_polyL_Icc`, `egf_polyL`.

## Formalization Notes

None in the declarations of this module (see `BellConvolutions.lean`, `BellEulerSeidel.lean`, and
`README.md#formalization-notes` for Theorem 3.7 and the Euler–Seidel generating-exponent display
typos).
-/

public section

open Finset Polynomial
open scoped PowerSeries

namespace Papers.arxiv_2607_13489

/-! ### Private algebraic and power-series helpers -/

private lemma rat_inv_factorial_mul_natCast {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.factorial : R) = 1 := by
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hn, map_one]

private lemma nat_cast_choose_succ_sub {R : Type*} [CommRing R] (a b : ℕ) :
    ((a + 1).choose (b + 1) : R) - (a.choose b : R) = (a.choose (b + 1) : R) := by
  have h := congrArg (Nat.cast (R := R)) (Nat.choose_succ_succ a b)
  simp only [Nat.succ_eq_add_one, Nat.cast_add] at h
  linear_combination h

private lemma rat_mul_C_X_pow (a b : ℚ) (k : ℕ) :
    Polynomial.C a * (Polynomial.C b * Polynomial.X ^ k) =
      Polynomial.C (a * b) * Polynomial.X ^ k := by
  rw [← mul_assoc, ← map_mul]

private lemma invOneSubPow_two_pow {R : Type*} [CommRing R] (k : ℕ) :
    ((PowerSeries.invOneSubPow R 2 : R⟦X⟧)) ^ k =
      (PowerSeries.invOneSubPow R (2 * k) : R⟦X⟧) := by
  induction k with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ k ih =>
    rw [pow_succ, ih, show 2 * (k + 1) = 2 * k + 2 by omega, PowerSeries.invOneSubPow_add,
      Units.val_mul]

private lemma one_sub_X_mul_egf_step {R : Type*} [CommRing R] [Algebra ℚ R]
    (a b : ℕ → R) (h0 : b 0 = a 0)
    (hsucc : ∀ n, b (n + 1) = a (n + 1) - ((n + 1 : ℕ) : R) * a n) :
    (1 - PowerSeries.X) * PowerSeries.egf a = PowerSeries.egf b := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_egf, PowerSeries.coeff_egf]
  cases n with
  | zero => simp [h0]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_egf, hsucc n, mul_sub]
    have hfac : algebraMap ℚ R (1 / (n.factorial : ℚ)) =
        algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) * ((n + 1 : ℕ) : R) := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, Nat.factorial_succ]
      congr 1
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      push_cast; field_simp
    rw [hfac]; ring

/-! ### The Morgan–Voyce type polynomials $K_n(X)$, $J_n(X)$, and $L_n(X)$ -/

section MorganVoyceBellPolys

/-- The Morgan–Voyce type polynomial
$K_n(X) = n! \sum_{k=0}^{n} \binom{n + k + 1}{n - k} \frac{X^k}{k!} \in R[X]$
over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def polyK (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) : R[X] :=
  (n.factorial : R[X]) *
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (((n + k + 1).choose (n - k) : R) *
        algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * Polynomial.X ^ k

/-- Definitional unfolding of `polyK`. -/
theorem polyK_def (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    polyK R n =
      (n.factorial : R[X]) *
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (((n + k + 1).choose (n - k) : R) *
            algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * Polynomial.X ^ k := by
  rfl

/-- Base value $K_0(X) = 1$. -/
@[simp, grind =]
theorem polyK_zero (R : Type*) [CommRing R] [Algebra ℚ R] : polyK R 0 = 1 := by
  rw [polyK_def, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.factorial_zero, Nat.cast_one, Nat.add_zero, Nat.sub_zero,
    Nat.choose_zero_right, inv_one, map_one, mul_one, pow_zero]

/-- Pointwise evaluation formula for `polyK` over a commutative $\mathbb{Q}$-algebra $R$. -/
theorem eval_polyK {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    (polyK R n).eval x =
      (n.factorial : R) *
        ∑ k ∈ Finset.range (n + 1),
          ((n + k + 1).choose (n - k) : R) *
            (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * x ^ k) := by
  rw [polyK_def, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_finsetSum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_assoc])

/-- Pointwise evaluation formula for `polyK` with explicit division by $k!$ over a field $K$ of
characteristic zero. -/
theorem eval_polyK_div {K : Type*} [Field K] [Algebra ℚ K] (n : ℕ) (x : K) :
    (polyK K n).eval x =
      (n.factorial : K) *
        ∑ k ∈ Finset.range (n + 1),
          ((n + k + 1).choose (n - k) : K) * (x ^ k / (k.factorial : K)) := by
  rw [eval_polyK]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_inv₀, map_natCast, inv_mul_eq_div])

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras commute with `polyK`. -/
@[simp]
theorem map_polyK {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (n : ℕ) :
    (polyK R n).map f = polyK S n := by
  rw [polyK_def, polyK_def, Polynomial.map_mul, Polynomial.map_natCast, Polynomial.map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul,
      map_natCast, RingHom.map_rat_algebraMap])

/-- The Morgan–Voyce type polynomial $J_n(X) \in R[X]$, defined recursively from $K_n(X)$ by
$J_0(X) = 1$ and $J_{n+1}(X) = K_{n+1}(X) - (n + 1) K_n(X)$. -/
noncomputable def polyJ (R : Type*) [CommRing R] [Algebra ℚ R] : ℕ → R[X]
  | 0 => 1
  | n + 1 => polyK R (n + 1) - ((n + 1 : ℕ) : R[X]) * polyK R n

/-- Pattern-matching characterization of `polyJ`. -/
theorem polyJ_def (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    polyJ R n =
      match n with
      | 0 => 1
      | n + 1 => polyK R (n + 1) - ((n + 1 : ℕ) : R[X]) * polyK R n := by
  cases n <;> rfl

/-- Base value $J_0(X) = 1$. -/
@[simp, grind =]
theorem polyJ_zero (R : Type*) [CommRing R] [Algebra ℚ R] : polyJ R 0 = 1 := by
  rfl

/-- Successor recurrence $J_{n + 1}(X) = K_{n + 1}(X) - (n + 1) K_n(X)$. -/
@[simp, grind =]
theorem polyJ_succ (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    polyJ R (n + 1) = polyK R (n + 1) - ((n + 1 : ℕ) : R[X]) * polyK R n := by
  rfl

/-- Predecessor-indexed difference relation $J_n(X) = K_n(X) - n K_{n - 1}(X)$ for $n \ge 1$. -/
theorem polyJ_eq_sub (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 1 ≤ n) :
    polyJ R n = polyK R n - (n : R[X]) * polyK R (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras commute with `polyJ`. -/
@[simp]
theorem map_polyJ {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (n : ℕ) :
    (polyJ R n).map f = polyJ S n := by
  cases n with
  | zero => rw [polyJ_zero, polyJ_zero, Polynomial.map_one]
  | succ n =>
    rw [polyJ_succ, polyJ_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast,
      map_polyK, map_polyK]

/-- Explicit binomial sum formula
$J_n(X) = n! \sum_{k=0}^{n} \binom{n + k}{n - k} \frac{X^k}{k!}$ for all $n \in \mathbb{N}$. -/
theorem polyJ_eq_sum (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    polyJ R n =
      (n.factorial : R[X]) *
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (((n + k).choose (n - k) : R) *
            algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * Polynomial.X ^ k := by
  cases n with
  | zero =>
    rw [polyJ_zero, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.factorial_zero, Nat.cast_one, Nat.add_zero, Nat.sub_zero,
      Nat.choose_zero_right, inv_one, map_one, mul_one, pow_zero]
  | succ m =>
    rw [polyJ_succ, polyK_def, polyK_def]
    have hm_fac : ((m + 1 : ℕ) : R[X]) * (m.factorial : R[X]) = ((m + 1).factorial : R[X]) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [← mul_assoc, hm_fac, ← mul_sub]
    congr 1
    rw [Finset.sum_range_succ (fun k ↦ Polynomial.C (((m + 1 + k + 1).choose (m + 1 - k) : R) *
        algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * Polynomial.X ^ k) (m + 1),
      Finset.sum_range_succ (fun k ↦ Polynomial.C (((m + 1 + k).choose (m + 1 - k) : R) *
        algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * Polynomial.X ^ k) (m + 1),
      add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hch := nat_cast_choose_succ_sub (R := R) (m + k + 1) (m - k)
      rw [show m + k + 1 + 1 = m + 1 + k + 1 by omega, show m - k + 1 = m + 1 - k by omega] at hch
      nth_rw 2 [show m + k + 1 = m + 1 + k by omega] at hch
      rw [← sub_mul, ← map_sub, ← sub_mul, hch]
    · simp only [Nat.sub_self, Nat.choose_zero_right]

/-- Pointwise evaluation formula for `polyJ` over a commutative $\mathbb{Q}$-algebra $R$. -/
theorem eval_polyJ {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    (polyJ R n).eval x =
      (n.factorial : R) *
        ∑ k ∈ Finset.range (n + 1),
          ((n + k).choose (n - k) : R) *
            (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * x ^ k) := by
  rw [polyJ_eq_sum, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_finsetSum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_assoc])

/-- Pointwise evaluation formula for `polyJ` with explicit division by $k!$ over a field $K$ of
characteristic zero. -/
theorem eval_polyJ_div {K : Type*} [Field K] [Algebra ℚ K] (n : ℕ) (x : K) :
    (polyJ K n).eval x =
      (n.factorial : K) *
        ∑ k ∈ Finset.range (n + 1),
          ((n + k).choose (n - k) : K) * (x ^ k / (k.factorial : K)) := by
  rw [eval_polyJ]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_inv₀, map_natCast, inv_mul_eq_div])

/-- The Morgan–Voyce type polynomial $L_n(X) \in R[X]$, defined recursively from $J_n(X)$ by
$L_0(X) = J_0(X) = 1$ and $L_{n+1}(X) = J_{n+1}(X) - (n + 1) J_n(X)$. -/
noncomputable def polyL (R : Type*) [CommRing R] [Algebra ℚ R] : ℕ → R[X]
  | 0 => polyJ R 0
  | n + 1 => polyJ R (n + 1) - ((n + 1 : ℕ) : R[X]) * polyJ R n

/-- Pattern-matching characterization of `polyL`. -/
theorem polyL_def (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    polyL R n =
      match n with
      | 0 => polyJ R 0
      | n + 1 => polyJ R (n + 1) - ((n + 1 : ℕ) : R[X]) * polyJ R n := by
  cases n <;> rfl

/-- Base value $L_0(X) = 1$. -/
@[simp, grind =]
theorem polyL_zero (R : Type*) [CommRing R] [Algebra ℚ R] : polyL R 0 = 1 := by
  rfl

/-- Successor recurrence $L_{n + 1}(X) = J_{n + 1}(X) - (n + 1) J_n(X)$. -/
@[simp, grind =]
theorem polyL_succ (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    polyL R (n + 1) = polyJ R (n + 1) - ((n + 1 : ℕ) : R[X]) * polyJ R n := by
  rfl

/-- Predecessor-indexed difference relation $L_n(X) = J_n(X) - n J_{n - 1}(X)$ for $n \ge 1$. -/
theorem polyL_eq_sub (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 1 ≤ n) :
    polyL R n = polyJ R n - (n : R[X]) * polyJ R (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras commute with `polyL`. -/
@[simp]
theorem map_polyL {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (n : ℕ) :
    (polyL R n).map f = polyL S n := by
  cases n with
  | zero => rw [polyL_zero, polyL_zero, Polynomial.map_one]
  | succ n =>
    rw [polyL_succ, polyL_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast,
      map_polyJ, map_polyJ]

/-- Explicit binomial sum formula
$L_n(X) = n! \sum_{k=0}^{n} \binom{n + k - 1}{n - k} \frac{X^k}{k!}$ valid for all
$n \in \mathbb{N}$ via generalized integer binomial coefficients (`Ring.choose`), avoiding
natural-number truncation at $n = 0$ where $\binom{-1}{0} = 1$. -/
theorem polyL_eq_sum (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    polyL R n =
      (n.factorial : R[X]) *
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (((Ring.choose ((n : ℤ) + (k : ℤ) - 1) (n - k) : ℤ) : R) *
            algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * Polynomial.X ^ k := by
  cases n with
  | zero =>
    rw [polyL_zero, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, add_zero, zero_sub,
      Nat.sub_zero, Ring.choose_zero_right, Int.cast_one, inv_one, map_one, mul_one, pow_zero]
  | succ m =>
    rw [polyL_succ, polyJ_eq_sum, polyJ_eq_sum]
    have hm_fac : ((m + 1 : ℕ) : R[X]) * (m.factorial : R[X]) = ((m + 1).factorial : R[X]) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [← mul_assoc, hm_fac, ← mul_sub]
    congr 1
    rw [Finset.sum_range_succ (fun k ↦ Polynomial.C (((m + 1 + k).choose (m + 1 - k) : R) *
        algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * Polynomial.X ^ k) (m + 1),
      Finset.sum_range_succ (fun k ↦
        Polynomial.C (((Ring.choose (((m + 1 : ℕ) : ℤ) + (k : ℤ) - 1) (m + 1 - k) : ℤ) : R) *
          algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * Polynomial.X ^ k) (m + 1),
      add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hchoose : ((Ring.choose (((m + 1 : ℕ) : ℤ) + (k : ℤ) - 1) (m + 1 - k) : ℤ) : R) =
          ((m + k).choose (m + 1 - k) : R) := by
        rw [show (((m + 1 : ℕ) : ℤ) + (k : ℤ) - 1) = ((m + k : ℕ) : ℤ) by push_cast; ring,
          Ring.choose_natCast, Int.cast_natCast]
      have hch := nat_cast_choose_succ_sub (R := R) (m + k) (m - k)
      rw [show m + k + 1 = m + 1 + k by omega, show m - k + 1 = m + 1 - k by omega] at hch
      rw [hchoose, ← sub_mul, ← map_sub, ← sub_mul, hch]
    · simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, Ring.choose_zero_right,
        Int.cast_one]

/-- Positive-degree binomial sum formula
$L_n(X) = n! \sum_{k=1}^{n} \binom{n + k - 1}{n - k} \frac{X^k}{k!}$ for $n \ge 1$. -/
theorem polyL_eq_sum_Icc (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 1 ≤ n) :
    polyL R n =
      (n.factorial : R[X]) *
        ∑ k ∈ Finset.Icc 1 n,
          Polynomial.C (((n + k - 1).choose (n - k) : R) *
            algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * Polynomial.X ^ k := by
  rw [polyL_eq_sum, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
  have hzero : Ring.choose ((n : ℤ) + ((0 : ℕ) : ℤ) - 1) (n - 0) = 0 := by
    rw [show ((n : ℤ) + ((0 : ℕ) : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega,
      Ring.choose_natCast, Nat.sub_zero, Nat.choose_eq_zero_of_lt (by omega)]; rfl
  rw [hzero, Int.cast_zero, zero_mul, map_zero, zero_mul, zero_add,
    show Finset.Ico 1 (n + 1) = Finset.Icc 1 n by ext; simp]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [show ((n : ℤ) + (k : ℤ) - 1) = ((n + k - 1 : ℕ) : ℤ) by omega, Ring.choose_natCast,
    Int.cast_natCast]

/-- Pointwise evaluation formula for `polyL` over a commutative $\mathbb{Q}$-algebra $R$. -/
theorem eval_polyL {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    (polyL R n).eval x =
      (n.factorial : R) *
        ∑ k ∈ Finset.range (n + 1),
          ((Ring.choose ((n : ℤ) + (k : ℤ) - 1) (n - k) : ℤ) : R) *
            (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * x ^ k) := by
  rw [polyL_eq_sum, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_finsetSum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_assoc])

/-- Pointwise evaluation formula for `polyL` with explicit division by $k!$ over a field $K$ of
characteristic zero. -/
theorem eval_polyL_div {K : Type*} [Field K] [Algebra ℚ K] (n : ℕ) (x : K) :
    (polyL K n).eval x =
      (n.factorial : K) *
        ∑ k ∈ Finset.range (n + 1),
          ((Ring.choose ((n : ℤ) + (k : ℤ) - 1) (n - k) : ℤ) : K) *
            (x ^ k / (k.factorial : K)) := by
  rw [eval_polyL]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_inv₀, map_natCast, inv_mul_eq_div])

/-- Positive-degree pointwise evaluation formula for `polyL` over `Finset.Icc 1 n`. -/
theorem eval_polyL_Icc {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 1 ≤ n) (x : R) :
    (polyL R n).eval x =
      (n.factorial : R) *
        ∑ k ∈ Finset.Icc 1 n,
          ((n + k - 1).choose (n - k) : R) *
            (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * x ^ k) := by
  rw [polyL_eq_sum_Icc R hn, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_finsetSum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_assoc])

private lemma polyK_one_rat : polyK ℚ 1 = Polynomial.X + 2 := by
  rw [polyK_def, Finset.mul_sum, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.factorial, Nat.choose, Algebra.algebraMap_self_apply,
    ← Polynomial.C_eq_natCast, rat_mul_C_X_pow]
  norm_num; simp only [map_ofNat]; ring

private lemma polyK_two_rat : polyK ℚ 2 = Polynomial.X ^ 2 + 8 * Polynomial.X + 6 := by
  rw [polyK_def, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  simp only [Nat.factorial, Nat.choose, Algebra.algebraMap_self_apply,
    ← Polynomial.C_eq_natCast, rat_mul_C_X_pow]
  norm_num; simp only [map_ofNat]; ring

private lemma polyK_three_rat :
    polyK ℚ 3 = Polynomial.X ^ 3 + 18 * Polynomial.X ^ 2 + 60 * Polynomial.X + 24 := by
  rw [polyK_def, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.factorial, Nat.choose, Algebra.algebraMap_self_apply,
    ← Polynomial.C_eq_natCast, rat_mul_C_X_pow]
  norm_num; simp only [map_ofNat]; ring

private lemma polyK_four_rat :
    polyK ℚ 4 =
      Polynomial.X ^ 4 + 32 * Polynomial.X ^ 3 + 252 * Polynomial.X ^ 2 + 480 * Polynomial.X +
        120 := by
  rw [polyK_def, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.factorial, Nat.choose, Algebra.algebraMap_self_apply,
    ← Polynomial.C_eq_natCast, rat_mul_C_X_pow]
  norm_num; simp only [map_ofNat]; ring

/-- Explicit formula $K_1(X) = X + 2$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem polyK_one (R : Type*) [CommRing R] [Algebra ℚ R] : polyK R 1 = Polynomial.X + 2 := by
  rw [← map_polyK (algebraMap ℚ R) 1, polyK_one_rat]
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_ofNat]

/-- Explicit formula $K_2(X) = X^2 + 8X + 6$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem polyK_two (R : Type*) [CommRing R] [Algebra ℚ R] :
    polyK R 2 = Polynomial.X ^ 2 + 8 * Polynomial.X + 6 := by
  rw [← map_polyK (algebraMap ℚ R) 2, polyK_two_rat]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat]

/-- Explicit formula $K_3(X) = X^3 + 18X^2 + 60X + 24$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem polyK_three (R : Type*) [CommRing R] [Algebra ℚ R] :
    polyK R 3 = Polynomial.X ^ 3 + 18 * Polynomial.X ^ 2 + 60 * Polynomial.X + 24 := by
  rw [← map_polyK (algebraMap ℚ R) 3, polyK_three_rat]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat]

/-- Explicit formula $K_4(X) = X^4 + 32X^3 + 252X^2 + 480X + 120$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem polyK_four (R : Type*) [CommRing R] [Algebra ℚ R] :
    polyK R 4 =
      Polynomial.X ^ 4 + 32 * Polynomial.X ^ 3 + 252 * Polynomial.X ^ 2 + 480 * Polynomial.X +
        120 := by
  rw [← map_polyK (algebraMap ℚ R) 4, polyK_four_rat]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat]

/-- Explicit formula $J_1(X) = X + 1$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem polyJ_one (R : Type*) [CommRing R] [Algebra ℚ R] : polyJ R 1 = Polynomial.X + 1 := by
  rw [polyJ_succ, polyK_one, polyK_zero]; norm_num; ring

/-- Explicit formula $J_2(X) = X^2 + 6X + 2$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem polyJ_two (R : Type*) [CommRing R] [Algebra ℚ R] :
    polyJ R 2 = Polynomial.X ^ 2 + 6 * Polynomial.X + 2 := by
  rw [polyJ_succ, polyK_two, polyK_one]; norm_num; ring

/-- Explicit formula $J_3(X) = X^3 + 15X^2 + 36X + 6$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem polyJ_three (R : Type*) [CommRing R] [Algebra ℚ R] :
    polyJ R 3 = Polynomial.X ^ 3 + 15 * Polynomial.X ^ 2 + 36 * Polynomial.X + 6 := by
  rw [polyJ_succ, polyK_three, polyK_two]; norm_num; ring

/-- Explicit formula $J_4(X) = X^4 + 28X^3 + 180X^2 + 240X + 24$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem polyJ_four (R : Type*) [CommRing R] [Algebra ℚ R] :
    polyJ R 4 =
      Polynomial.X ^ 4 + 28 * Polynomial.X ^ 3 + 180 * Polynomial.X ^ 2 + 240 * Polynomial.X +
        24 := by
  rw [polyJ_succ, polyK_four, polyK_three]; norm_num; ring

/-- Explicit formula $L_1(X) = X$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem polyL_one (R : Type*) [CommRing R] [Algebra ℚ R] : polyL R 1 = Polynomial.X := by
  rw [polyL_succ, polyJ_one, polyJ_zero]; norm_num

/-- Explicit formula $L_2(X) = X^2 + 4X$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem polyL_two (R : Type*) [CommRing R] [Algebra ℚ R] :
    polyL R 2 = Polynomial.X ^ 2 + 4 * Polynomial.X := by
  rw [polyL_succ, polyJ_two, polyJ_one]; norm_num; ring

/-- Explicit formula $L_3(X) = X^3 + 12X^2 + 18X$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem polyL_three (R : Type*) [CommRing R] [Algebra ℚ R] :
    polyL R 3 = Polynomial.X ^ 3 + 12 * Polynomial.X ^ 2 + 18 * Polynomial.X := by
  rw [polyL_succ, polyJ_three, polyJ_two]; norm_num; ring

/-- Explicit formula $L_4(X) = X^4 + 24X^3 + 120X^2 + 96X$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem polyL_four (R : Type*) [CommRing R] [Algebra ℚ R] :
    polyL R 4 =
      Polynomial.X ^ 4 + 24 * Polynomial.X ^ 3 + 120 * Polynomial.X ^ 2 + 96 * Polynomial.X := by
  rw [polyL_succ, polyJ_four, polyJ_three]; norm_num; ring

end MorganVoyceBellPolys

/-! ### Exponential generating functions -/

section EGFs

/-- Exponential generating function
$\exp\!\left(\frac{x X}{(1 - X)^2}\right) = \sum_{n=0}^{\infty} L_n(x) \frac{X^n}{n!}$. -/
theorem egf_polyL {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (PowerSeries.exp R).subst
        (PowerSeries.C x * (PowerSeries.X * (PowerSeries.invOneSubPow R 2 : R⟦X⟧))) =
      PowerSeries.egf (fun n ↦ (polyL R n).eval x) := by
  let u : R⟦X⟧ := PowerSeries.X * (PowerSeries.invOneSubPow R 2 : R⟦X⟧)
  have hcxu0 : PowerSeries.constantCoeff (PowerSeries.C x * u) = 0 := by simp [u]
  ext n
  rw [PowerSeries.coeff_subst_eq_sum_range _ hcxu0 n, PowerSeries.coeff_egf, one_div, eval_polyL]
  rw [← mul_assoc (algebraMap ℚ R _), rat_inv_factorial_mul_natCast, one_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : (PowerSeries.C x * u) ^ k =
      PowerSeries.C (x ^ k) *
        (PowerSeries.X ^ k * (PowerSeries.invOneSubPow R (2 * k) : R⟦X⟧)) := by
    dsimp [u]; rw [mul_pow, mul_pow, ← map_pow, invOneSubPow_two_pow]
  rw [PowerSeries.coeff_exp, one_div, smul_eq_mul, hpow, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', ite_eq_left hkn]
  have hcoeff : PowerSeries.coeff (n - k) (PowerSeries.invOneSubPow R (2 * k) : R⟦X⟧) =
      ((Ring.choose ((n : ℤ) + (k : ℤ) - 1) (n - k) : ℤ) : R) := by
    cases k with
    | zero =>
      rw [Nat.mul_zero, PowerSeries.invOneSubPow_zero, Units.val_one, PowerSeries.coeff_one,
        Nat.sub_zero, Nat.cast_zero, add_zero]
      cases n with
      | zero => simp
      | succ m =>
        rw [ite_eq_right (Nat.succ_ne_zero m),
          show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, Ring.choose_natCast,
          Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero, Int.cast_zero]
    | succ j =>
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
        PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
      have hch_eq : (2 * j + 1 + (n - (j + 1))).choose (2 * j + 1) =
          (n + j).choose (n - (j + 1)) := by
        rw [show 2 * j + 1 + (n - (j + 1)) = n + j by omega,
          ← Nat.choose_symm (by omega : 2 * j + 1 ≤ n + j),
          show n + j - (2 * j + 1) = n - (j + 1) by omega]
      rw [hch_eq, show ((n : ℤ) + ((j + 1 : ℕ) : ℤ) - 1) = ((n + j : ℕ) : ℤ) by push_cast; ring,
        Ring.choose_natCast, Int.cast_natCast]
  rw [hcoeff]; ring

/-- Exponential generating function
$\frac{1}{1 - X} \exp\!\left(\frac{x X}{(1 - X)^2}\right) =
\sum_{n=0}^{\infty} J_n(x) \frac{X^n}{n!}$. -/
theorem egf_polyJ {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (PowerSeries.invOneSubPow R 1 : R⟦X⟧) *
        (PowerSeries.exp R).subst
          (PowerSeries.C x * (PowerSeries.X * (PowerSeries.invOneSubPow R 2 : R⟦X⟧))) =
      PowerSeries.egf (fun n ↦ (polyJ R n).eval x) := by
  have hstep : (1 - PowerSeries.X) * PowerSeries.egf (fun n ↦ (polyJ R n).eval x) =
      PowerSeries.egf (fun n ↦ (polyL R n).eval x) :=
    one_sub_X_mul_egf_step _ _ (by simp) fun n ↦ by
      rw [polyL_succ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_natCast]
  have hinv : (PowerSeries.invOneSubPow R 1 : R⟦X⟧) * (1 - PowerSeries.X) = 1 := by
    have h := (PowerSeries.invOneSubPow R 1).val_inv
    rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  rw [egf_polyL, ← hstep, ← mul_assoc, hinv, one_mul]

/-- Exponential generating function
$\frac{1}{(1 - X)^2} \exp\!\left(\frac{x X}{(1 - X)^2}\right) =
\sum_{n=0}^{\infty} K_n(x) \frac{X^n}{n!}$. -/
theorem egf_polyK {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (PowerSeries.invOneSubPow R 2 : R⟦X⟧) *
        (PowerSeries.exp R).subst
          (PowerSeries.C x * (PowerSeries.X * (PowerSeries.invOneSubPow R 2 : R⟦X⟧))) =
      PowerSeries.egf (fun n ↦ (polyK R n).eval x) := by
  have hstep : (1 - PowerSeries.X) * PowerSeries.egf (fun n ↦ (polyK R n).eval x) =
      PowerSeries.egf (fun n ↦ (polyJ R n).eval x) :=
    one_sub_X_mul_egf_step _ _ (by simp) fun n ↦ by
      rw [polyJ_succ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_natCast]
  have hinv : (PowerSeries.invOneSubPow R 1 : R⟦X⟧) * (1 - PowerSeries.X) = 1 := by
    have h := (PowerSeries.invOneSubPow R 1).val_inv
    rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  have h2 : (PowerSeries.invOneSubPow R 2 : R⟦X⟧) =
      (PowerSeries.invOneSubPow R 1 : R⟦X⟧) * (PowerSeries.invOneSubPow R 1 : R⟦X⟧) := by
    rw [← Units.val_mul, ← PowerSeries.invOneSubPow_add]
  nth_rw 1 [h2]
  rw [mul_assoc, egf_polyJ, ← hstep, ← mul_assoc, hinv, one_mul]

end EGFs

end Papers.arxiv_2607_13489
