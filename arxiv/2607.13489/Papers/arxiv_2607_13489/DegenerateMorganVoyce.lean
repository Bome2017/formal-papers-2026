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

public import Papers.arxiv_2607_13489.BellMorganVoyce

import PaperLib.Combinatorics.Analytic.CompositionalEgf
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Degenerate Morgan–Voyce Polynomials $K_{n,\lambda}(x)$, $J_{n,\lambda}(x)$, $L_{n,\lambda}(x)$

This module formalizes the definitions, explicit binomial falling-Pochhammer expansions, exponential
generating functions, classical $\lambda \to 0$ limits, and interrelations (Theorems 4.1–4.2) of
Section 4 (Further Remark, lines 517–576) of Taekyun Kim and Dae San Kim, *Study on Morgan-Voyce
type polynomials with Euler-Seidel algorithm* (`arXiv:2607.13489v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_13489.degPolyK`, `Papers.arxiv_2607_13489.degPolyJ`,
  `Papers.arxiv_2607_13489.degPolyL`: the degenerate Morgan–Voyce type polynomials
  $K_{n,\lambda}(X)$, $J_{n,\lambda}(X)$, and $L_{n,\lambda}(X)$ in $R[X]$ over a commutative
  $\mathbb{Q}$-algebra $R$, together with their recurrence definitions, binomial falling-Pochhammer
  sum expansions, $\lambda = 0$ specializations to `polyK`, `polyJ`, `polyL`, ring-homomorphism
  naturality, and pointwise evaluation identities.
- `Papers.arxiv_2607_13489.egf_degPolyK`, `Papers.arxiv_2607_13489.egf_degPolyJ`,
  `Papers.arxiv_2607_13489.egf_degPolyL`, `Papers.arxiv_2607_13489.tendsto_degPolyK_zero`,
  `Papers.arxiv_2607_13489.tendsto_degPolyJ_zero`,
  `Papers.arxiv_2607_13489.tendsto_degPolyL_zero`: formal exponential generating functions via
  `PowerSeries.degExp` and real classical limits as $\lambda \to 0$.
- `Papers.arxiv_2607_13489.degPolyK_eq_factorial_mul_sum_degPolyJ`,
  `Papers.arxiv_2607_13489.eval_degPolyK_eq_factorial_mul_sum_degPolyJ`,
  `Papers.arxiv_2607_13489.eval_degPolyK_eq_factorial_mul_sum_div_degPolyJ`,
  `Papers.arxiv_2607_13489.invOneSubPow_one_eq_egf_sum_degUnsignedStirlingFirst_neg`,
  `Papers.arxiv_2607_13489.eval_degPolyJ_eq_sum_choose_degPolyL_degUnsignedStirlingFirst`,
  `Papers.arxiv_2607_13489.degPolyJ_eq_sum_choose_degPolyL_degUnsignedStirlingFirst`:
  interrelations expressing $K_{n,\lambda}$ in terms of $J_{k,\lambda}$ and $J_{n,\lambda}$ in
  terms of $L_{n-m,\lambda}$ and canonical unsigned degenerate Stirling numbers of the first kind
  `Combinatorics.degUnsignedStirlingFirst (-lam) m k`.

## Source correspondence

Source file: `TK_Kim.tex`, Section 4 (lines 517–576):

- Eqs. (39)–(40) (lines 519–528): `degPolyK`, `degPolyK_def`, `degPolyK_zero`,
  `degPolyK_zero_left`, `eval_degPolyK`, `eval_degPolyK_div`, `map_degPolyK`, `egf_degPolyK`,
  `tendsto_degPolyK_zero`.
- Eqs. (41)–(43) (lines 529–540): `degPolyJ`, `degPolyJ_def`, `degPolyJ_zero`, `degPolyJ_succ`,
  `degPolyJ_eq_sub`, `degPolyJ_zero_left`, `map_degPolyJ`, `degPolyJ_eq_sum`, `eval_degPolyJ`,
  `eval_degPolyJ_div`, `egf_degPolyJ`, `tendsto_degPolyJ_zero`.
- Eq. (44) & Theorem 4.1 (lines 541–552): `invOneSubPow_one_mul_egf_degPolyJ`,
  `degPolyK_eq_factorial_mul_sum_degPolyJ`, `eval_degPolyK_eq_factorial_mul_sum_degPolyJ`,
  `eval_degPolyK_eq_factorial_mul_sum_div_degPolyJ`.
- Eqs. (45)–(46) (lines 553–562): `degPolyL`, `degPolyL_def`, `degPolyL_zero`, `degPolyL_succ`,
  `degPolyL_eq_sub`, `degPolyL_zero_left`, `map_degPolyL`, `degPolyL_eq_sum`,
  `degPolyL_eq_sum_Icc`, `eval_degPolyL`, `eval_degPolyL_div`, `eval_degPolyL_Icc`,
  `egf_degPolyL`, `tendsto_degPolyL_zero`.
- Eq. (47) & Theorem 4.2 (lines 563–576):
  `invOneSubPow_one_eq_egf_sum_degUnsignedStirlingFirst_neg`,
  `eval_degPolyJ_eq_sum_choose_degPolyL_degUnsignedStirlingFirst`,
  `degPolyJ_eq_sum_choose_degPolyL_degUnsignedStirlingFirst`.

## Formalization Notes

None.
-/

public section

open Finset Polynomial
open scoped Topology PowerSeries

namespace Papers.arxiv_2607_13489

/-! ### Private algebraic and power-series helpers -/

private lemma rat_inv_factorial_mul_natCast {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.factorial : R) = 1 := by
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hn, map_one]

private lemma natCast_mul_rat_inv_factorial {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (n.factorial : R) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) = 1 := by
  rw [mul_comm, rat_inv_factorial_mul_natCast]

private lemma nat_cast_choose_succ_sub {R : Type*} [CommRing R] (a b : ℕ) :
    ((a + 1).choose (b + 1) : R) - (a.choose b : R) = (a.choose (b + 1) : R) := by
  have h := congrArg (Nat.cast (R := R)) (Nat.choose_succ_succ a b)
  simp only [Nat.succ_eq_add_one, Nat.cast_add] at h
  linear_combination h

private lemma eval_map_C_X {R : Type*} [CommRing R] (p : R[X]) :
    (p.map Polynomial.C).eval Polynomial.X = p := by
  rw [Polynomial.eval_map]; exact Polynomial.eval₂_C_X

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

/-! ### Degenerate polynomials $K_{n,\lambda}$, $J_{n,\lambda}$, and $L_{n,\lambda}$ -/

section DegeneratePolynomials

/-- The degenerate Morgan–Voyce type polynomial
$K_{n,\lambda}(X) = n! \sum_{k=0}^{n} \binom{n + k + 1}{n - k} \frac{(X)_{k,\lambda}}{k!}
\in R[X]$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def degPolyK (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) : R[X] :=
  (n.factorial : R[X]) *
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (((n + k + 1).choose (n - k) : R) *
        algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) *
        degenerateDescPochhammer R lam k

/-- Definitional unfolding of `degPolyK`. -/
theorem degPolyK_def (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    degPolyK R lam n = (n.factorial : R[X]) * ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (((n + k + 1).choose (n - k) : R) *
        algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * degenerateDescPochhammer R lam k := by rfl

/-- Base value $K_{0,\lambda}(X) = 1$. -/
@[simp, grind =]
theorem degPolyK_zero (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degPolyK R lam 0 = 1 := by
  rw [degPolyK_def, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.factorial_zero, Nat.cast_one, Nat.add_zero, Nat.sub_zero,
    Nat.choose_zero_right, inv_one, map_one, mul_one, degenerateDescPochhammer_zero]

/-- At $\lambda = 0$, `degPolyK` specializes to the classical polynomial `polyK`. -/
@[simp]
theorem degPolyK_zero_left (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    degPolyK R 0 n = polyK R n := by
  rw [degPolyK_def, polyK_def]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [degenerateDescPochhammer_zero_left])

/-- Pointwise evaluation formula for `degPolyK` over a commutative $\mathbb{Q}$-algebra $R$. -/
theorem eval_degPolyK {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) (x : R) :
    (degPolyK R lam n).eval x = (n.factorial : R) * ∑ k ∈ Finset.range (n + 1),
      ((n + k + 1).choose (n - k) : R) *
        (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * degenerateDescFactorial lam x k) := by
  rw [degPolyK_def, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_finsetSum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_degenerateDescPochhammer, mul_assoc])

/-- Pointwise evaluation formula for `degPolyK` with explicit division by $k!$ over a field $K$
of characteristic zero. -/
theorem eval_degPolyK_div {K : Type*} [Field K] [Algebra ℚ K] (lam : K) (n : ℕ) (x : K) :
    (degPolyK K lam n).eval x = (n.factorial : K) * ∑ k ∈ Finset.range (n + 1),
      ((n + k + 1).choose (n - k) : K) * (degenerateDescFactorial lam x k / (k.factorial : K)) := by
  rw [eval_degPolyK]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [map_inv₀, map_natCast, inv_mul_eq_div])

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degPolyK`. -/
@[simp]
theorem map_degPolyK {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (n : ℕ) : (degPolyK R lam n).map f = degPolyK S (f lam) n := by
  rw [degPolyK_def, degPolyK_def, Polynomial.map_mul, Polynomial.map_natCast, Polynomial.map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.map_mul, Polynomial.map_C, map_degenerateDescPochhammer, map_mul, map_natCast,
      RingHom.map_rat_algebraMap])

/-- The degenerate Morgan–Voyce type polynomial $J_{n,\lambda}(X) \in R[X]$, defined recursively
from $K_{n,\lambda}(X)$ by $J_{0,\lambda}(X) = 1$ and
$J_{n+1,\lambda}(X) = K_{n+1,\lambda}(X) - (n + 1) K_{n,\lambda}(X)$. -/
noncomputable def degPolyJ (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) : ℕ → R[X]
  | 0 => 1
  | n + 1 => degPolyK R lam (n + 1) - ((n + 1 : ℕ) : R[X]) * degPolyK R lam n

/-- Pattern-matching characterization of `degPolyJ`. -/
theorem degPolyJ_def (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    degPolyJ R lam n = match n with
      | 0 => 1
      | n + 1 => degPolyK R lam (n + 1) - ((n + 1 : ℕ) : R[X]) * degPolyK R lam n := by
  cases n <;> rfl

/-- Base value $J_{0,\lambda}(X) = 1$. -/
@[simp, grind =]
theorem degPolyJ_zero (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degPolyJ R lam 0 = 1 := by rfl

/-- Successor recurrence $J_{n+1,\lambda}(X) = K_{n+1,\lambda}(X) - (n + 1) K_{n,\lambda}(X)$. -/
@[simp, grind =]
theorem degPolyJ_succ (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    degPolyJ R lam (n + 1) =
      degPolyK R lam (n + 1) - ((n + 1 : ℕ) : R[X]) * degPolyK R lam n := by rfl

/-- Predecessor-indexed difference relation
$J_{n,\lambda}(X) = K_{n,\lambda}(X) - n K_{n - 1, \lambda}(X)$ for $n \ge 1$. -/
theorem degPolyJ_eq_sub (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    degPolyJ R lam n = degPolyK R lam n - (n : R[X]) * degPolyK R lam (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- At $\lambda = 0$, `degPolyJ` specializes to the classical polynomial `polyJ`. -/
@[simp]
theorem degPolyJ_zero_left (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    degPolyJ R 0 n = polyJ R n := by
  cases n with
  | zero => rw [degPolyJ_zero, polyJ_zero]
  | succ n => rw [degPolyJ_succ, polyJ_succ, degPolyK_zero_left, degPolyK_zero_left]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degPolyJ`. -/
@[simp]
theorem map_degPolyJ {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (n : ℕ) : (degPolyJ R lam n).map f = degPolyJ S (f lam) n := by
  cases n with
  | zero => rw [degPolyJ_zero, degPolyJ_zero, Polynomial.map_one]
  | succ n =>
    rw [degPolyJ_succ, degPolyJ_succ, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_natCast, map_degPolyK, map_degPolyK]

/-- Explicit binomial falling-Pochhammer sum formula
$J_{n,\lambda}(X) = n! \sum_{k=0}^{n} \binom{n + k}{n - k} \frac{(X)_{k,\lambda}}{k!}$ for all
$n \in \mathbb{N}$. -/
theorem degPolyJ_eq_sum (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    degPolyJ R lam n = (n.factorial : R[X]) * ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (((n + k).choose (n - k) : R) *
        algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * degenerateDescPochhammer R lam k := by
  cases n with
  | zero =>
    rw [degPolyJ_zero, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.factorial_zero, Nat.cast_one, Nat.add_zero, Nat.sub_zero,
      Nat.choose_zero_right, inv_one, map_one, mul_one, degenerateDescPochhammer_zero]
  | succ m =>
    rw [degPolyJ_succ, degPolyK_def, degPolyK_def]
    have hm_fac : ((m + 1 : ℕ) : R[X]) * (m.factorial : R[X]) = ((m + 1).factorial : R[X]) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [← mul_assoc, hm_fac, ← mul_sub]; congr 1
    rw [Finset.sum_range_succ (fun k ↦ Polynomial.C (((m + 1 + k + 1).choose (m + 1 - k) : R) *
          algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * degenerateDescPochhammer R lam k) (m + 1),
      Finset.sum_range_succ (fun k ↦ Polynomial.C (((m + 1 + k).choose (m + 1 - k) : R) *
          algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * degenerateDescPochhammer R lam k) (m + 1),
      add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hch := nat_cast_choose_succ_sub (R := R) (m + k + 1) (m - k)
      rw [show m + k + 1 + 1 = m + 1 + k + 1 by omega, show m - k + 1 = m + 1 - k by omega] at hch
      nth_rw 2 [show m + k + 1 = m + 1 + k by omega] at hch
      rw [← sub_mul, ← map_sub, ← sub_mul, hch]
    · simp only [Nat.sub_self, Nat.choose_zero_right]

/-- Pointwise evaluation formula for `degPolyJ` over a commutative $\mathbb{Q}$-algebra $R$. -/
theorem eval_degPolyJ {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) (x : R) :
    (degPolyJ R lam n).eval x = (n.factorial : R) * ∑ k ∈ Finset.range (n + 1),
      ((n + k).choose (n - k) : R) *
        (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * degenerateDescFactorial lam x k) := by
  rw [degPolyJ_eq_sum, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_finsetSum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_degenerateDescPochhammer, mul_assoc])

/-- Pointwise evaluation formula for `degPolyJ` with explicit division by $k!$ over a field $K$
of characteristic zero. -/
theorem eval_degPolyJ_div {K : Type*} [Field K] [Algebra ℚ K] (lam : K) (n : ℕ) (x : K) :
    (degPolyJ K lam n).eval x = (n.factorial : K) * ∑ k ∈ Finset.range (n + 1),
      ((n + k).choose (n - k) : K) * (degenerateDescFactorial lam x k / (k.factorial : K)) := by
  rw [eval_degPolyJ]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [map_inv₀, map_natCast, inv_mul_eq_div])

/-- The degenerate Morgan–Voyce type polynomial $L_{n,\lambda}(X) \in R[X]$, defined recursively
from $J_{n,\lambda}(X)$ by $L_{0,\lambda}(X) = J_{0,\lambda}(X) = 1$ and
$L_{n+1,\lambda}(X) = J_{n+1,\lambda}(X) - (n + 1) J_{n,\lambda}(X)$. -/
noncomputable def degPolyL (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) : ℕ → R[X]
  | 0 => degPolyJ R lam 0
  | n + 1 => degPolyJ R lam (n + 1) - ((n + 1 : ℕ) : R[X]) * degPolyJ R lam n

/-- Pattern-matching characterization of `degPolyL`. -/
theorem degPolyL_def (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    degPolyL R lam n = match n with
      | 0 => degPolyJ R lam 0
      | n + 1 => degPolyJ R lam (n + 1) - ((n + 1 : ℕ) : R[X]) * degPolyJ R lam n := by
  cases n <;> rfl

/-- Base value $L_{0,\lambda}(X) = 1$. -/
@[simp, grind =]
theorem degPolyL_zero (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degPolyL R lam 0 = 1 := by rfl

/-- Successor recurrence $L_{n+1,\lambda}(X) = J_{n+1,\lambda}(X) - (n + 1) J_{n,\lambda}(X)$. -/
@[simp, grind =]
theorem degPolyL_succ (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    degPolyL R lam (n + 1) =
      degPolyJ R lam (n + 1) - ((n + 1 : ℕ) : R[X]) * degPolyJ R lam n := by rfl

/-- Predecessor-indexed difference relation
$L_{n,\lambda}(X) = J_{n,\lambda}(X) - n J_{n - 1, \lambda}(X)$ for $n \ge 1$. -/
theorem degPolyL_eq_sub (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    degPolyL R lam n = degPolyJ R lam n - (n : R[X]) * degPolyJ R lam (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- At $\lambda = 0$, `degPolyL` specializes to the classical polynomial `polyL`. -/
@[simp]
theorem degPolyL_zero_left (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    degPolyL R 0 n = polyL R n := by
  cases n with
  | zero => rw [degPolyL_zero, polyL_zero]
  | succ n => rw [degPolyL_succ, polyL_succ, degPolyJ_zero_left, degPolyJ_zero_left]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degPolyL`. -/
@[simp]
theorem map_degPolyL {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (n : ℕ) : (degPolyL R lam n).map f = degPolyL S (f lam) n := by
  cases n with
  | zero => rw [degPolyL_zero, degPolyL_zero, Polynomial.map_one]
  | succ n =>
    rw [degPolyL_succ, degPolyL_succ, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_natCast, map_degPolyJ, map_degPolyJ]

/-- Explicit binomial falling-Pochhammer sum formula
$L_{n,\lambda}(X) = n! \sum_{k=0}^{n} \binom{n - 1 + k}{n - k} \frac{(X)_{k,\lambda}}{k!}$ valid
for all $n \in \mathbb{N}$ via generalized integer binomial coefficients (`Ring.choose`),
preserving $\binom{-1}{0} = 1$ at $n = 0$. -/
theorem degPolyL_eq_sum (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    degPolyL R lam n = (n.factorial : R[X]) * ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (((Ring.choose ((n : ℤ) - 1 + (k : ℤ)) (n - k) : ℤ) : R) *
        algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * degenerateDescPochhammer R lam k := by
  cases n with
  | zero =>
    rw [degPolyL_zero, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, add_zero, zero_sub,
      Nat.sub_zero, Ring.choose_zero_right, Int.cast_one, inv_one, map_one, mul_one,
      degenerateDescPochhammer_zero]
  | succ m =>
    rw [degPolyL_succ, degPolyJ_eq_sum, degPolyJ_eq_sum]
    have hm_fac : ((m + 1 : ℕ) : R[X]) * (m.factorial : R[X]) = ((m + 1).factorial : R[X]) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [← mul_assoc, hm_fac, ← mul_sub]; congr 1
    rw [Finset.sum_range_succ (fun k ↦ Polynomial.C (((m + 1 + k).choose (m + 1 - k) : R) *
          algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * degenerateDescPochhammer R lam k) (m + 1),
      Finset.sum_range_succ (fun k ↦
        Polynomial.C (((Ring.choose (((m + 1 : ℕ) : ℤ) - 1 + (k : ℤ)) (m + 1 - k) : ℤ) : R) *
          algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * degenerateDescPochhammer R lam k) (m + 1),
      add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hchoose : ((Ring.choose (((m + 1 : ℕ) : ℤ) - 1 + (k : ℤ)) (m + 1 - k) : ℤ) : R) =
          ((m + k).choose (m + 1 - k) : R) := by
        rw [show (((m + 1 : ℕ) : ℤ) - 1 + (k : ℤ)) = ((m + k : ℕ) : ℤ) by push_cast; ring,
          Ring.choose_natCast, Int.cast_natCast]
      have hch := nat_cast_choose_succ_sub (R := R) (m + k) (m - k)
      rw [show m + k + 1 = m + 1 + k by omega, show m - k + 1 = m + 1 - k by omega] at hch
      rw [hchoose, ← sub_mul, ← map_sub, ← sub_mul, hch]
    · simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, Ring.choose_zero_right,
        Int.cast_one]

/-- Positive-degree binomial sum formula
$L_{n,\lambda}(X) = n! \sum_{k=1}^{n} \binom{n - 1 + k}{n - k} \frac{(X)_{k,\lambda}}{k!}$ for
$n \ge 1$. -/
theorem degPolyL_eq_sum_Icc (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    degPolyL R lam n = (n.factorial : R[X]) * ∑ k ∈ Finset.Icc 1 n,
      Polynomial.C (((n - 1 + k).choose (n - k) : R) *
        algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * degenerateDescPochhammer R lam k := by
  rw [degPolyL_eq_sum, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
  have hzero : Ring.choose ((n : ℤ) - 1 + ((0 : ℕ) : ℤ)) (n - 0) = 0 := by
    rw [show ((n : ℤ) - 1 + ((0 : ℕ) : ℤ)) = ((n - 1 : ℕ) : ℤ) by omega,
      Ring.choose_natCast, Nat.sub_zero, Nat.choose_eq_zero_of_lt (by omega)]; rfl
  rw [hzero, Int.cast_zero, zero_mul, map_zero, zero_mul, zero_add,
    show Finset.Ico 1 (n + 1) = Finset.Icc 1 n by ext; simp]
  refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [show ((n : ℤ) - 1 + (k : ℤ)) = ((n - 1 + k : ℕ) : ℤ) by omega, Ring.choose_natCast,
    Int.cast_natCast]

/-- Pointwise evaluation formula for `degPolyL` over a commutative $\mathbb{Q}$-algebra $R$. -/
theorem eval_degPolyL {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) (x : R) :
    (degPolyL R lam n).eval x = (n.factorial : R) * ∑ k ∈ Finset.range (n + 1),
      ((Ring.choose ((n : ℤ) - 1 + (k : ℤ)) (n - k) : ℤ) : R) *
        (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * degenerateDescFactorial lam x k) := by
  rw [degPolyL_eq_sum, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_finsetSum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_degenerateDescPochhammer, mul_assoc])

/-- Pointwise evaluation formula for `degPolyL` with explicit division by $k!$ over a field $K$
of characteristic zero. -/
theorem eval_degPolyL_div {K : Type*} [Field K] [Algebra ℚ K] (lam : K) (n : ℕ) (x : K) :
    (degPolyL K lam n).eval x = (n.factorial : K) * ∑ k ∈ Finset.range (n + 1),
      ((Ring.choose ((n : ℤ) - 1 + (k : ℤ)) (n - k) : ℤ) : K) *
        (degenerateDescFactorial lam x k / (k.factorial : K)) := by
  rw [eval_degPolyL]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [map_inv₀, map_natCast, inv_mul_eq_div])

/-- Positive-degree pointwise evaluation formula for `degPolyL` over `Finset.Icc 1 n`. -/
theorem eval_degPolyL_Icc {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) {n : ℕ}
    (hn : 1 ≤ n) (x : R) :
    (degPolyL R lam n).eval x = (n.factorial : R) * ∑ k ∈ Finset.Icc 1 n,
      ((n - 1 + k).choose (n - k) : R) *
        (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * degenerateDescFactorial lam x k) := by
  rw [degPolyL_eq_sum_Icc R lam hn, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_finsetSum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_degenerateDescPochhammer, mul_assoc])

end DegeneratePolynomials

/-! ### Degenerate exponential generating functions and $\lambda \to 0$ limits -/

section DegenerateEGFs

/-- Degenerate exponential generating function
$e_\lambda^x\!\left(\frac{X}{(1 - X)^2}\right) =
\sum_{n=0}^{\infty} L_{n,\lambda}(x) \frac{X^n}{n!}$. -/
theorem egf_degPolyL {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    (PowerSeries.degExp lam x).subst (PowerSeries.X * (PowerSeries.invOneSubPow R 2 : R⟦X⟧)) =
      PowerSeries.egf (fun n ↦ (degPolyL R lam n).eval x) := by
  let u : R⟦X⟧ := PowerSeries.X * (PowerSeries.invOneSubPow R 2 : R⟦X⟧)
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  ext n; change PowerSeries.coeff n ((PowerSeries.degExp lam x).subst u) = _
  rw [degExp_eq_egf, PowerSeries.coeff_subst_eq_sum_range _ hu0 n, PowerSeries.coeff_egf,
    one_div, eval_degPolyL, ← mul_assoc (algebraMap ℚ R _), rat_inv_factorial_mul_natCast, one_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : u ^ k = PowerSeries.X ^ k * (PowerSeries.invOneSubPow R (2 * k) : R⟦X⟧) := by
    dsimp [u]; rw [mul_pow, invOneSubPow_two_pow]
  rw [PowerSeries.coeff_egf, one_div, smul_eq_mul, hpow, PowerSeries.coeff_X_pow_mul',
    ite_eq_left hkn]
  have hcoeff : PowerSeries.coeff (n - k) (PowerSeries.invOneSubPow R (2 * k) : R⟦X⟧) =
      ((Ring.choose ((n : ℤ) - 1 + (k : ℤ)) (n - k) : ℤ) : R) := by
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
      rw [hch_eq, show ((n : ℤ) - 1 + ((j + 1 : ℕ) : ℤ)) = ((n + j : ℕ) : ℤ) by push_cast; ring,
        Ring.choose_natCast, Int.cast_natCast]
  rw [hcoeff]; ring

/-- Degenerate exponential generating function
$\frac{1}{1 - X} e_\lambda^x\!\left(\frac{X}{(1 - X)^2}\right) =
\sum_{n=0}^{\infty} J_{n,\lambda}(x) \frac{X^n}{n!}$. -/
theorem egf_degPolyJ {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    (PowerSeries.invOneSubPow R 1 : R⟦X⟧) *
        (PowerSeries.degExp lam x).subst (PowerSeries.X * (PowerSeries.invOneSubPow R 2 : R⟦X⟧)) =
      PowerSeries.egf (fun n ↦ (degPolyJ R lam n).eval x) := by
  have hstep : (1 - PowerSeries.X) * PowerSeries.egf (fun n ↦ (degPolyJ R lam n).eval x) =
      PowerSeries.egf (fun n ↦ (degPolyL R lam n).eval x) :=
    one_sub_X_mul_egf_step _ _ (by simp) fun n ↦ by
      rw [degPolyL_succ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_natCast]
  have hinv : (PowerSeries.invOneSubPow R 1 : R⟦X⟧) * (1 - PowerSeries.X) = 1 := by
    have h := (PowerSeries.invOneSubPow R 1).val_inv
    rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  rw [egf_degPolyL, ← hstep, ← mul_assoc, hinv, one_mul]

/-- Degenerate exponential generating function
$\frac{1}{(1 - X)^2} e_\lambda^x\!\left(\frac{X}{(1 - X)^2}\right) =
\sum_{n=0}^{\infty} K_{n,\lambda}(x) \frac{X^n}{n!}$. -/
theorem egf_degPolyK {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    (PowerSeries.invOneSubPow R 2 : R⟦X⟧) *
        (PowerSeries.degExp lam x).subst (PowerSeries.X * (PowerSeries.invOneSubPow R 2 : R⟦X⟧)) =
      PowerSeries.egf (fun n ↦ (degPolyK R lam n).eval x) := by
  have hstep : (1 - PowerSeries.X) * PowerSeries.egf (fun n ↦ (degPolyK R lam n).eval x) =
      PowerSeries.egf (fun n ↦ (degPolyJ R lam n).eval x) :=
    one_sub_X_mul_egf_step _ _ (by simp) fun n ↦ by
      rw [degPolyJ_succ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_natCast]
  have hinv : (PowerSeries.invOneSubPow R 1 : R⟦X⟧) * (1 - PowerSeries.X) = 1 := by
    have h := (PowerSeries.invOneSubPow R 1).val_inv
    rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  have h2 : (PowerSeries.invOneSubPow R 2 : R⟦X⟧) =
      (PowerSeries.invOneSubPow R 1 : R⟦X⟧) * (PowerSeries.invOneSubPow R 1 : R⟦X⟧) := by
    rw [← Units.val_mul, ← PowerSeries.invOneSubPow_add]
  nth_rw 1 [h2]; rw [mul_assoc, egf_degPolyJ, ← hstep, ← mul_assoc, hinv, one_mul]

/-- Classical $\lambda \to 0$ limit $\lim_{\lambda \to 0} K_{n,\lambda}(x) = K_n(x)$ on
$\mathbb{R}$. -/
theorem tendsto_degPolyK_zero (n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun lam : ℝ ↦ (degPolyK ℝ lam n).eval x) (𝓝 0) (𝓝 ((polyK ℝ n).eval x)) := by
  have hcont : Continuous (fun lam : ℝ ↦ (degPolyK ℝ lam n).eval x) := by
    simp only [eval_degPolyK, degenerateDescFactorial_def]; fun_prop
  simpa only [degPolyK_zero_left] using hcont.tendsto 0

/-- Classical $\lambda \to 0$ limit $\lim_{\lambda \to 0} J_{n,\lambda}(x) = J_n(x)$ on
$\mathbb{R}$. -/
theorem tendsto_degPolyJ_zero (n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun lam : ℝ ↦ (degPolyJ ℝ lam n).eval x) (𝓝 0) (𝓝 ((polyJ ℝ n).eval x)) := by
  have hcont : Continuous (fun lam : ℝ ↦ (degPolyJ ℝ lam n).eval x) := by
    simp only [eval_degPolyJ, degenerateDescFactorial_def]; fun_prop
  simpa only [degPolyJ_zero_left] using hcont.tendsto 0

/-- Classical $\lambda \to 0$ limit $\lim_{\lambda \to 0} L_{n,\lambda}(x) = L_n(x)$ on
$\mathbb{R}$. -/
theorem tendsto_degPolyL_zero (n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun lam : ℝ ↦ (degPolyL ℝ lam n).eval x) (𝓝 0) (𝓝 ((polyL ℝ n).eval x)) := by
  have hcont : Continuous (fun lam : ℝ ↦ (degPolyL ℝ lam n).eval x) := by
    simp only [eval_degPolyL, degenerateDescFactorial_def]; fun_prop
  simpa only [degPolyL_zero_left] using hcont.tendsto 0

end DegenerateEGFs

/-! ### Structural interrelations among $K_{n,\lambda}$, $J_{n,\lambda}$, and $L_{n,\lambda}$ -/

section Interrelations

/-- Generating-function factorization
$\frac{1}{1 - X} \sum_{n=0}^{\infty} J_{n,\lambda}(x) \frac{X^n}{n!} =
\sum_{n=0}^{\infty} K_{n,\lambda}(x) \frac{X^n}{n!}$. -/
theorem invOneSubPow_one_mul_egf_degPolyJ {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    (PowerSeries.invOneSubPow R 1 : R⟦X⟧) *
        PowerSeries.egf (fun n ↦ (degPolyJ R lam n).eval x) =
      PowerSeries.egf (fun n ↦ (degPolyK R lam n).eval x) := by
  have h2 : (PowerSeries.invOneSubPow R 2 : R⟦X⟧) =
      (PowerSeries.invOneSubPow R 1 : R⟦X⟧) * (PowerSeries.invOneSubPow R 1 : R⟦X⟧) := by
    rw [← Units.val_mul, ← PowerSeries.invOneSubPow_add]
  rw [← egf_degPolyJ, ← mul_assoc, ← h2, egf_degPolyK]

/-- Polynomial relation $K_{n,\lambda}(X) = n! \sum_{k=0}^{n} \frac{1}{k!} J_{k,\lambda}(X)$ in
$R[X]$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degPolyK_eq_factorial_mul_sum_degPolyJ (R : Type*) [CommRing R] [Algebra ℚ R]
    (lam : R) (n : ℕ) :
    degPolyK R lam n = (n.factorial : R[X]) * ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * degPolyJ R lam k := by
  induction n with
  | zero =>
    rw [degPolyK_zero, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, inv_one, map_one, degPolyJ_zero]
  | succ n ih =>
    have hcancel : ((n + 1).factorial : R[X]) *
        Polynomial.C (algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹)) = 1 := by
      rw [← Polynomial.C_eq_natCast, ← map_mul, natCast_mul_rat_inv_factorial, map_one]
    rw [Finset.sum_range_succ, mul_add, ← mul_assoc, hcancel, one_mul, Nat.factorial_succ,
      Nat.cast_mul, mul_assoc, ← ih, degPolyJ_succ]; ring

/-- Pointwise relation $K_{n,\lambda}(x) = n! \sum_{k=0}^{n} \frac{1}{k!} J_{k,\lambda}(x)$ on any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem eval_degPolyK_eq_factorial_mul_sum_degPolyJ {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (n : ℕ) (x : R) :
    (degPolyK R lam n).eval x = (n.factorial : R) * ∑ k ∈ Finset.range (n + 1),
      algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * (degPolyJ R lam k).eval x := by
  have h := congrArg (Polynomial.eval x) (degPolyK_eq_factorial_mul_sum_degPolyJ R lam n)
  rw [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_finsetSum] at h
  exact h.trans (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C]))

/-- Pointwise relation $K_{n,\lambda}(x) = n! \sum_{k=0}^{n} \frac{J_{k,\lambda}(x)}{k!}$ over a
field $K$ of characteristic zero. -/
theorem eval_degPolyK_eq_factorial_mul_sum_div_degPolyJ {K : Type*} [Field K] [Algebra ℚ K]
    (lam : K) (n : ℕ) (x : K) :
    (degPolyK K lam n).eval x = (n.factorial : K) *
      ∑ k ∈ Finset.range (n + 1), (degPolyJ K lam k).eval x / (k.factorial : K) := by
  rw [eval_degPolyK_eq_factorial_mul_sum_degPolyJ]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [map_inv₀, map_natCast, inv_mul_eq_div])

/-- Degenerate exponential-logarithmic expansion of $(1 - X)^{-1}$ in terms of degenerate falling
factorials at $1$ and canonical unsigned degenerate Stirling numbers of the first kind at
$-\lambda$:
$\frac{1}{1 - X} = \sum_{m=0}^{\infty}
\left(\sum_{k=0}^{m} (1)_{k,\lambda} {m \brack k}_{-\lambda}\right) \frac{X^m}{m!}$. -/
theorem invOneSubPow_one_eq_egf_sum_degUnsignedStirlingFirst_neg
    {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    (PowerSeries.invOneSubPow R 1 : R⟦X⟧) =
      PowerSeries.egf fun m ↦ ∑ k ∈ Finset.range (m + 1),
        degenerateDescFactorial lam 1 k * Combinatorics.degUnsignedStirlingFirst (-lam) m k := by
  rw [← subst_degExp_one_negDegLogSub lam]
  let w : R⟦X⟧ := PowerSeries.negDegLogSub (-lam)
  have hw0 : PowerSeries.constantCoeff w = 0 := PowerSeries.constantCoeff_negDegLogSub (-lam)
  ext m; change PowerSeries.coeff m ((PowerSeries.degExp lam 1).subst w) = _
  rw [degExp_eq_egf, PowerSeries.coeff_subst_eq_sum_range _ hw0 m, PowerSeries.coeff_egf,
    one_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hst := congrArg (PowerSeries.coeff m) (egf_degUnsignedStirlingFirst (-lam) k)
  rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_egf, one_div] at hst
  change PowerSeries.coeff k (PowerSeries.egf (fun n ↦ degenerateDescFactorial lam 1 n)) •
      PowerSeries.coeff m (w ^ k) = _
  rw [PowerSeries.coeff_egf, one_div, smul_eq_mul,
    show (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * degenerateDescFactorial lam 1 k) *
        PowerSeries.coeff m (w ^ k) =
      degenerateDescFactorial lam 1 k *
        (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * PowerSeries.coeff m (w ^ k)) by ring, hst]
  ring

/-- Pointwise relation expressing $J_{n,\lambda}(x)$ in terms of $L_{n-m,\lambda}(x)$ and unsigned
degenerate Stirling numbers of the first kind:
$J_{n,\lambda}(x) = \sum_{m=0}^{n} \binom{n}{m} L_{n - m, \lambda}(x)
\sum_{k=0}^{m} (1)_{k,\lambda} {m \brack k}_{-\lambda}$. -/
theorem eval_degPolyJ_eq_sum_choose_degPolyL_degUnsignedStirlingFirst
    {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) (x : R) :
    (degPolyJ R lam n).eval x = ∑ m ∈ Finset.range (n + 1),
      (n.choose m : R) * (degPolyL R lam (n - m)).eval x * ∑ k ∈ Finset.range (m + 1),
        degenerateDescFactorial lam 1 k * Combinatorics.degUnsignedStirlingFirst (-lam) m k := by
  have hegf := egf_degPolyJ lam x
  rw [invOneSubPow_one_eq_egf_sum_degUnsignedStirlingFirst_neg lam, egf_degPolyL lam x,
    PowerSeries.egf_mul, PowerSeries.egf_eq_iff, funext_iff] at hegf
  have hn := (hegf n).symm
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hn
  exact hn.trans (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Polynomial relation expressing $J_{n,\lambda}(X)$ in terms of $L_{n-m,\lambda}(X)$ and unsigned
degenerate Stirling numbers of the first kind in $R[X]$:
$J_{n,\lambda}(X) = \sum_{m=0}^{n} \binom{n}{m} L_{n - m, \lambda}(X)
\sum_{k=0}^{m} (1)_{k,\lambda} {m \brack k}_{-\lambda}$. -/
theorem degPolyJ_eq_sum_choose_degPolyL_degUnsignedStirlingFirst
    (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    degPolyJ R lam n = ∑ m ∈ Finset.range (n + 1),
      (n.choose m : R[X]) * degPolyL R lam (n - m) * Polynomial.C (∑ k ∈ Finset.range (m + 1),
        degenerateDescFactorial lam 1 k * Combinatorics.degUnsignedStirlingFirst (-lam) m k) := by
  have h := eval_degPolyJ_eq_sum_choose_degPolyL_degUnsignedStirlingFirst
    (R := R[X]) (Polynomial.C lam) n Polynomial.X
  rw [← map_degPolyJ (Polynomial.C (R := R)) lam n, eval_map_C_X] at h
  refine h.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [← map_degPolyL (Polynomial.C (R := R)) lam (n - m), eval_map_C_X]; congr 1; rw [map_sum]
  exact (Finset.sum_congr rfl fun k _ ↦ by
    rw [map_mul, RingHom.map_degenerateDescFactorial, map_one,
      RingHom.map_degUnsignedStirlingFirst, map_neg]).symm

end Interrelations

end Papers.arxiv_2607_13489
