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

public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Data.Sym.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Connection Coefficients and Half-Integer Binomial Preliminaries

This module formalizes the algebraic connection machinery and half-integer binomial coefficient
calculus from the introductory section (and section preambles) of Marta Na Chen and Wenchang Chu,
*Summation Formulae for Binomial Moments* (`arXiv:2603.25913v1`), under standard Lean axioms.

For a nonnegative integer $m$ and indeterminates $x, y$ over a commutative ring, even powers
$x^{2m}$ expand in the falling-factorial basis
$(-1)^\ell \langle y + x \rangle_\ell \langle y - x \rangle_\ell$ ($0 \le \ell \le m$) with
connection coefficients $\sigma_{m,\ell}(y)$ given by complete homogeneous symmetric polynomials in
$(y - 0)^2, (y - 1)^2, \dots, (y - \ell)^2$. Over a field of characteristic zero, partial-fraction
decomposition of the generating product $\prod_{j=0}^\ell (1 - T (y - j)^2)^{-1}$ yields an
explicit binomial sum for $\sigma_{m,\ell}(y)$ whenever $\langle 2y \rangle_{1 + 2\ell} \ne 0$.
We also construct the integer-indexed extension of the rising half-factorial $(\tfrac{1}{2})_k$ and
the half-integer binomial array $\left[\begin{smallmatrix} n \\ k \end{smallmatrix}\right]$ used
across all four moment families in the paper.

## Main declarations

* `Papers.arxiv_2603_25913.geomSeries`: formal geometric series $\sum_{n \ge 0} a^n T^n$ in
  `PowerSeries R`, with `coeff_geomSeries` and `one_sub_C_mul_X_mul_geomSeries`.
* `Papers.arxiv_2603_25913.sigma`: connection coefficient $\sigma_{m,\ell}(y)$, with generating
  characterizations (`sigma_def`, `sigma_eq_coeff_X_pow_mul`), recurrence (`sigma_recurrence`),
  and symmetric-polynomial realizations (`sigma_eq_sum_sym`, `sigma_eq_hsymm`).
* `Papers.arxiv_2603_25913.pow_two_mul_eq_sum_descPochhammer_sigma`: connection identity
  $x^{2m} = \sum_{\ell=0}^m (-1)^\ell \langle y + x \rangle_\ell \langle y - x \rangle_\ell
  \sigma_{m,\ell}(y)$ over any commutative ring.
* `Papers.arxiv_2603_25913.sigma_eq_sum_choose`: explicit partial-fraction binomial formula for
  $\sigma_{m,\ell}(y)$ over any characteristic-zero field when
  $\langle 2y \rangle_{1 + 2\ell} \ne 0$.
* `Papers.arxiv_2603_25913.eq_sum_descPochhammer_sigma_nat`,
  `Papers.arxiv_2603_25913.sigma_nat_eq_sum_choose`,
  `Papers.arxiv_2603_25913.eq_sum_descPochhammer_sigma_half`,
  `Papers.arxiv_2603_25913.sigma_half_eq_sum_choose`: specializations at $y = n$ and
  $y = n - \tfrac{1}{2}$ for $m < n$.
* `Papers.arxiv_2603_25913.halfAsc`, `Papers.arxiv_2603_25913.halfBinom`: integer-extended
  rising half-factorial $(\tfrac{1}{2})_k$ and half-integer binomial coefficient
  $\left[\begin{smallmatrix} n \\ k \end{smallmatrix}\right]$, together with reflection,
  absorption, Pascal-type recurrence, and falling-factorial reduction identities.

## Source correspondence

* Section 1 (`Binomial_2n,n-k_=TG.tex`, lines 491–498, rising/falling factorials and formal power
  series coefficients): Mathlib's `ascPochhammer`, `descPochhammer`, `PowerSeries.coeff`, and
  `geomSeries`.
* Section 1, Lemma 1 (`Binomial_2n,n-k_=TG.tex`, lines 502–512):
  `sigma`, `sigma_eq_sum_sym`, `sigma_eq_hsymm`, `pow_two_mul_eq_sum_descPochhammer_sigma`,
  and `sigma_eq_sum_choose`.
* Section 1 (`Binomial_2n,n-k_=TG.tex`, lines 525–526, half-integer binomial array $\binq{n}{k}$,
  extended to integer indices as used in Sections 4 and 5): `halfAsc`, `halfBinom`,
  `halfBinom_natCast_eq`, `halfBinom_neg_lower`, `halfBinom_pascal`, `halfBinom_absorption_left`,
  `halfBinom_absorption_right`, and `descPochhammer_half_mul_halfBinom`.
* Section 2, Equations (1)–(2) (`Binomial_2n,n-k_=TG.tex`, lines 552–561):
  `eq_sum_descPochhammer_sigma_nat` and `sigma_nat_eq_sum_choose`.
* Section 4, Equations (3)–(4) (`Binomial_2n,n-k_=TG.tex`, lines 757–768):
  `eq_sum_descPochhammer_sigma_half` and `sigma_half_eq_sum_choose`.
-/

public section

namespace Papers.arxiv_2603_25913

noncomputable section

open Finset Polynomial

/-! ### Formal geometric power series -/

/-- The formal geometric power series $\sum_{n \ge 0} a^n X^n = (1 - a X)^{-1}$ in
`PowerSeries R`. -/
@[expose] def geomSeries {R : Type*} [CommRing R] (a : R) : PowerSeries R :=
  PowerSeries.mk fun n => a ^ n

/-- Defining formula for `geomSeries`. -/
theorem geomSeries_def {R : Type*} [CommRing R] (a : R) :
    geomSeries a = PowerSeries.mk fun n => a ^ n :=
  rfl

/-- The $n$-th coefficient of `geomSeries a` is $a^n$. -/
@[simp, grind =]
theorem coeff_geomSeries {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    PowerSeries.coeff n (geomSeries a) = a ^ n :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `geomSeries a` is $1$. -/
@[simp, grind =]
theorem constantCoeff_geomSeries {R : Type*} [CommRing R] (a : R) :
    PowerSeries.constantCoeff (geomSeries a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_geomSeries, pow_zero]

/-- At $a = 0$, `geomSeries 0` is the unit power series $1$. -/
@[simp]
theorem geomSeries_zero {R : Type*} [CommRing R] : geomSeries (0 : R) = 1 := by
  ext (_ | n) <;> simp

/-- Ring homomorphisms commute with `geomSeries` via `PowerSeries.map`. -/
theorem map_geomSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    PowerSeries.map f (geomSeries a) = geomSeries (f a) := by
  ext n
  simp

/-- Left-inverse relation $(1 - a X) \sum_{n \ge 0} a^n X^n = 1$ in `PowerSeries R`. -/
@[simp]
theorem one_sub_C_mul_X_mul_geomSeries {R : Type*} [CommRing R] (a : R) :
    (1 - PowerSeries.C a * PowerSeries.X) * geomSeries a = 1 := by
  ext (_ | n)
  · simp
  · simp [sub_mul, mul_assoc, pow_succ']

/-- Right-inverse relation $(\sum_{n \ge 0} a^n X^n) (1 - a X) = 1$ in `PowerSeries R`. -/
@[simp]
theorem geomSeries_mul_one_sub_C_mul_X {R : Type*} [CommRing R] (a : R) :
    geomSeries a * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  rw [mul_comm, one_sub_C_mul_X_mul_geomSeries]

/-- Finite product inverse identity $\prod_{i \in s} (1 - a_i X) \cdot \prod_{i \in s}
\mathrm{geomSeries}(a_i) = 1$ in `PowerSeries R`. -/
theorem prod_one_sub_C_mul_X_mul_prod_geomSeries_finset {R ι : Type*} [CommRing R]
    (s : Finset ι) (a : ι → R) :
    (∏ i ∈ s, (1 - PowerSeries.C (a i) * PowerSeries.X)) *
      (∏ i ∈ s, geomSeries (a i)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => one_sub_C_mul_X_mul_geomSeries (a i)

/-- Product-inverse identity for the shifted-square generating series
$\prod_{j=0}^\ell (1 - (y - j)^2 X) \cdot \prod_{j=0}^\ell \mathrm{geomSeries}((y - j)^2) = 1$. -/
theorem prod_one_sub_C_mul_X_mul_prod_geomSeries {R : Type*} [CommRing R] (ℓ : ℕ) (y : R) :
    (∏ j ∈ Finset.range (ℓ + 1), (1 - PowerSeries.C ((y - (j : R)) ^ 2) * PowerSeries.X)) *
      (∏ j ∈ Finset.range (ℓ + 1), geomSeries ((y - (j : R)) ^ 2)) = 1 :=
  prod_one_sub_C_mul_X_mul_prod_geomSeries_finset (Finset.range (ℓ + 1))
    fun j : ℕ => (y - (j : R)) ^ 2

/-! ### Complete homogeneous symmetric connection coefficients `sigma` -/

/-- The connection coefficient $\sigma_{m,\ell}(y)$, defined as the coefficient of $T^{m-\ell}$ in
$\prod_{j=0}^\ell (1 - T (y - j)^2)^{-1}$ when $\ell \le m$ and $0$ when $m < \ell$. -/
@[expose] def sigma {R : Type*} [CommRing R] (m ℓ : ℕ) (y : R) : R :=
  if ℓ ≤ m then
    PowerSeries.coeff (m - ℓ) (∏ j ∈ Finset.range (ℓ + 1), geomSeries ((y - (j : R)) ^ 2))
  else 0

/-- Defining formula for `sigma`. -/
theorem sigma_def {R : Type*} [CommRing R] (m ℓ : ℕ) (y : R) :
    sigma m ℓ y =
      if ℓ ≤ m then
        PowerSeries.coeff (m - ℓ) (∏ j ∈ Finset.range (ℓ + 1), geomSeries ((y - (j : R)) ^ 2))
      else 0 :=
  rfl

/-- Generating-series coefficient expression for `sigma m ℓ y` when $\ell \le m$. -/
theorem sigma_of_le {R : Type*} [CommRing R] {m ℓ : ℕ} (h : ℓ ≤ m) (y : R) :
    sigma m ℓ y =
      PowerSeries.coeff (m - ℓ) (∏ j ∈ Finset.range (ℓ + 1), geomSeries ((y - (j : R)) ^ 2)) :=
  ite_eq_left h

/-- Above the diagonal ($m < \ell$), `sigma m ℓ y` vanishes. -/
@[simp, grind =]
theorem sigma_of_lt {R : Type*} [CommRing R] {m ℓ : ℕ} (h : m < ℓ) (y : R) :
    sigma m ℓ y = 0 :=
  ite_eq_right (Nat.not_le.mpr h)

/-- Uniform generating-series formula $\sigma_{m,\ell}(y) = [X^m] \left(X^\ell \prod_{j=0}^\ell
\mathrm{geomSeries}((y - j)^2)\right)$ valid for all $m, \ell \in \mathbb{N}$. -/
theorem sigma_eq_coeff_X_pow_mul {R : Type*} [CommRing R] (m ℓ : ℕ) (y : R) :
    sigma m ℓ y =
      PowerSeries.coeff m
        (PowerSeries.X ^ ℓ * ∏ j ∈ Finset.range (ℓ + 1), geomSeries ((y - (j : R)) ^ 2)) := by
  rw [PowerSeries.coeff_X_pow_mul', sigma_def]

/-- Diagonal normalization $\sigma_{m,m}(y) = 1$. -/
@[simp, grind =]
theorem sigma_self {R : Type*} [CommRing R] (m : ℕ) (y : R) : sigma m m y = 1 := by
  rw [sigma_of_le le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  exact Finset.prod_eq_one fun _ _ => constantCoeff_geomSeries _

/-- Origin value $\sigma_{0,0}(y) = 1$. -/
theorem sigma_zero_left {R : Type*} [CommRing R] (y : R) : sigma 0 0 y = 1 :=
  sigma_self 0 y

/-- Initial column $\sigma_{m,0}(y) = y^{2m}$. -/
@[simp, grind =]
theorem sigma_zero_right {R : Type*} [CommRing R] (m : ℕ) (y : R) :
    sigma m 0 y = y ^ (2 * m) := by
  rw [sigma_of_le (Nat.zero_le m), Nat.sub_zero, Finset.range_one, Finset.prod_singleton,
    Nat.cast_zero, sub_zero, coeff_geomSeries, ← pow_mul]

/-- Functoriality of `sigma` under ring homomorphisms. -/
theorem map_sigma {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m ℓ : ℕ) (y : R) :
    f (sigma m ℓ y) = sigma m ℓ (f y) := by
  rw [sigma_def, sigma_def]
  split_ifs with h
  · rw [← PowerSeries.coeff_map, map_prod]
    simp [map_geomSeries]
  · exact map_zero f

/-- Casting `sigma` evaluated at an integer to any commutative ring. -/
@[simp, norm_cast]
theorem sigma_intCast {R : Type*} [CommRing R] (m ℓ : ℕ) (z : ℤ) :
    ((sigma m ℓ z : ℤ) : R) = sigma m ℓ (z : R) := by
  have h := map_sigma (Int.castRingHom R) m ℓ z
  simpa only [eq_intCast] using h

/-- Two-term triangular recurrence
$\sigma_{m+1,\ell+1}(y) = \sigma_{m,\ell}(y) + (y - (\ell + 1))^2 \sigma_{m,\ell+1}(y)$
for all $m, \ell \in \mathbb{N}$. -/
theorem sigma_recurrence {R : Type*} [CommRing R] (m ℓ : ℕ) (y : R) :
    sigma (m + 1) (ℓ + 1) y =
      sigma m ℓ y + (y - ((ℓ + 1 : ℕ) : R)) ^ 2 * sigma m (ℓ + 1) y := by
  set P : ℕ → PowerSeries R := fun k =>
    ∏ j ∈ Finset.range (k + 1), geomSeries ((y - (j : R)) ^ 2)
  have hP : P (ℓ + 1) * (1 - PowerSeries.C ((y - ((ℓ + 1 : ℕ) : R)) ^ 2) * PowerSeries.X) =
      P ℓ := by
    simp only [P, Finset.prod_range_succ, mul_assoc, geomSeries_mul_one_sub_C_mul_X, mul_one]
  rw [sigma_eq_coeff_X_pow_mul (m + 1) (ℓ + 1) y, sigma_eq_coeff_X_pow_mul m ℓ y,
    sigma_eq_coeff_X_pow_mul m (ℓ + 1) y]
  change PowerSeries.coeff (m + 1) (PowerSeries.X ^ (ℓ + 1) * P (ℓ + 1)) =
    PowerSeries.coeff m (PowerSeries.X ^ ℓ * P ℓ) +
      (y - ((ℓ + 1 : ℕ) : R)) ^ 2 * PowerSeries.coeff m (PowerSeries.X ^ (ℓ + 1) * P (ℓ + 1))
  have hmul : PowerSeries.X ^ ℓ *
      (P (ℓ + 1) * (1 - PowerSeries.C ((y - ((ℓ + 1 : ℕ) : R)) ^ 2) * PowerSeries.X)) =
      PowerSeries.X ^ ℓ * P (ℓ + 1) -
        PowerSeries.C ((y - ((ℓ + 1 : ℕ) : R)) ^ 2) *
          (PowerSeries.X ^ (ℓ + 1) * P (ℓ + 1)) := by ring
  rw [← hP, hmul, map_sub, PowerSeries.coeff_C_mul, sub_add_cancel, pow_succ', mul_assoc,
    PowerSeries.coeff_succ_X_mul]

private theorem coeff_prod_geomSeries_eq_sum_sym {R : Type*} [CommRing R] :
    ∀ (n d : ℕ) (f : ℕ → R),
      PowerSeries.coeff d (∏ j ∈ Finset.range n, geomSeries (f j)) =
        ∑ s : Sym (Fin n) d, ((s : Multiset (Fin n)).map fun j => f j.1).prod
  | 0, 0, _ => by
    rw [Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_zero_one,
      Fintype.sum_subsingleton _ (Sym.nil : Sym (Fin 0) 0)]
    simp
  | 0, d + 1, _ => by
    rw [Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one, ite_eq_right (by omega)]
    simp
  | n + 1, 0, f => by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod,
      Finset.prod_eq_one fun _ _ => constantCoeff_geomSeries _,
      Fintype.sum_subsingleton _ (Sym.nil : Sym (Fin (n + 1)) 0)]
    simp
  | n + 1, d + 1, f => by
    have hinv : (∏ j ∈ Finset.range (n + 1), geomSeries (f j)) *
        (1 - PowerSeries.C (f n) * PowerSeries.X) = ∏ j ∈ Finset.range n, geomSeries (f j) := by
      rw [Finset.prod_range_succ, mul_assoc, geomSeries_mul_one_sub_C_mul_X, mul_one]
    have hcoeff : PowerSeries.coeff (d + 1) (∏ j ∈ Finset.range (n + 1), geomSeries (f j)) =
        PowerSeries.coeff (d + 1) (∏ j ∈ Finset.range n, geomSeries (f j)) +
          f n * PowerSeries.coeff d (∏ j ∈ Finset.range (n + 1), geomSeries (f j)) := by
      have h1 := congrArg (PowerSeries.coeff (d + 1)) hinv
      simp only [mul_sub, mul_one, map_sub, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_mul_C] at h1
      linear_combination h1
    rw [hcoeff, coeff_prod_geomSeries_eq_sum_sym n (d + 1) f,
      coeff_prod_geomSeries_eq_sum_sym (n + 1) d f]
    let e : Sym (Option (Fin n)) d ⊕ Sym (Fin n) (d + 1) ≃ Sym (Fin (n + 1)) (d + 1) :=
      symOptionSuccEquiv.symm.trans (Sym.equivCongr finSuccEquivLast.symm)
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Finset.mul_sum, add_comm]
    congr 1
    · refine Fintype.sum_equiv (Sym.equivCongr finSuccEquivLast) _ _ fun s => ?_
      dsimp only [e, Equiv.trans_apply, symOptionSuccEquiv, Equiv.coe_fn_symm_mk]
      rw [SymOptionSuccEquiv.decode_inl, Sym.equivCongr_apply, Sym.equivCongr_apply,
        Sym.coe_map, Sym.coe_cons, Sym.coe_map, Multiset.map_cons, finSuccEquivLast_symm_none,
        Multiset.map_map, finSuccEquivLast.symm_comp_self, Multiset.map_id, Multiset.map_cons,
        Multiset.prod_cons, Fin.val_last]
    · refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [e, Equiv.trans_apply, symOptionSuccEquiv, Equiv.coe_fn_symm_mk]
      rw [SymOptionSuccEquiv.decode_inr, Sym.equivCongr_apply, Sym.coe_map, Sym.coe_map,
        Multiset.map_map, Multiset.map_map]
      congr 2
      ext i
      simp [Function.comp_apply, finSuccEquivLast_symm_some, Fin.val_castSucc]

/-- Explicit monomial-sum expansion of $\sigma_{m,\ell}(y)$ over multisets in
`Sym (Fin (ℓ + 1)) (m - ℓ)` when $\ell \le m$. -/
theorem sigma_eq_sum_sym {R : Type*} [CommRing R] {m ℓ : ℕ} (h : ℓ ≤ m) (y : R) :
    sigma m ℓ y =
      ∑ s : Sym (Fin (ℓ + 1)) (m - ℓ),
        (s.1.map fun j : Fin (ℓ + 1) => (y - (j : R)) ^ 2).prod := by
  rw [sigma_of_le h]
  exact coeff_prod_geomSeries_eq_sum_sym (ℓ + 1) (m - ℓ) fun j => (y - (j : R)) ^ 2

/-- Evaluation of the complete homogeneous symmetric polynomial `MvPolynomial.hsymm` at the
shifted squares $(y - 0)^2, \dots, (y - \ell)^2$ recovers `sigma m ℓ y` when $\ell \le m$. -/
theorem sigma_eq_hsymm {R : Type*} [CommRing R] {m ℓ : ℕ} (h : ℓ ≤ m) (y : R) :
    sigma m ℓ y =
      MvPolynomial.aeval (fun j : Fin (ℓ + 1) => (y - (j : R)) ^ 2)
        (MvPolynomial.hsymm (Fin (ℓ + 1)) R (m - ℓ)) := by
  rw [sigma_eq_sum_sym h, MvPolynomial.hsymm, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  induction s.1 using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

/-! ### Falling-factorial and generalized binomial identities -/

/-- Addition law for descending Pochhammer evaluations:
$\langle r \rangle_{a + b} = \langle r \rangle_a \langle r - a \rangle_b$. -/
theorem descPochhammer_add_eval {R : Type*} [CommRing R] (a b : ℕ) (r : R) :
    (descPochhammer R (a + b)).eval r =
      (descPochhammer R a).eval r * (descPochhammer R b).eval (r - a) := by
  rw [← descPochhammer_mul R a b, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_natCast]

/-- Sign-reversal identity for descending Pochhammer polynomials:
$\langle r \rangle_k = (-1)^k \langle k - 1 - r \rangle_k$. -/
theorem descPochhammer_eval_reflect {R : Type*} [CommRing R] (k : ℕ) (r : R) :
    (descPochhammer R k).eval r = (-1 : R) ^ k * (descPochhammer R k).eval ((k : R) - 1 - r) := by
  rw [descPochhammer_eval_eq_ascPochhammer, show r - (k : R) + 1 = -((k : R) - 1 - r) by ring,
    ascPochhammer_eval_neg_eq_descPochhammer]

/-- Clearing the factorial denominator in `Ring.choose` over a characteristic-zero field gives the
descending Pochhammer evaluation. -/
theorem factorial_mul_ringChoose {K : Type*} [Field K] [CharZero K] (x : K) (n : ℕ) :
    (n.factorial : K) * Ring.choose x n = (descPochhammer K n).eval x := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose x n
  rw [nsmul_eq_mul, ← Polynomial.aeval_eq_smeval, Polynomial.aeval_def,
    ← Polynomial.eval_map, descPochhammer_map] at h
  exact h.symm

/-- Explicit ratio expression `Ring.choose x n = (descPochhammer K n).eval x / n!`. -/
theorem ringChoose_eq_descPochhammer_div_factorial {K : Type*} [Field K] [CharZero K]
    (x : K) (n : ℕ) :
    Ring.choose x n = (descPochhammer K n).eval x / (n.factorial : K) := by
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [eq_div_iff hfac, mul_comm, factorial_mul_ringChoose]

/-- Symmetric falling-factorial absorption for central-row ordinary binomial coefficients: when
$k + \ell \le n$, $\binom{2n}{n - k} \langle n + k \rangle_\ell \langle n - k \rangle_\ell =
\langle 2n \rangle_{2\ell} \binom{2n - 2\ell}{n - \ell - k}$. -/
theorem choose_two_mul_mul_descPochhammer_eq {R : Type*} [CommRing R] {n k ℓ : ℕ}
    (hk : k + ℓ ≤ n) :
    ((2 * n).choose (n - k) : R) * (descPochhammer R ℓ).eval ((n : R) + (k : R)) *
        (descPochhammer R ℓ).eval ((n : R) - (k : R)) =
      (descPochhammer R (2 * ℓ)).eval (2 * (n : R)) *
        ((2 * n - 2 * ℓ).choose (n - ℓ - k) : R) := by
  suffices hnat :
      (2 * n).choose (n - k) * (n + k).descFactorial ℓ * (n - k).descFactorial ℓ =
        (2 * n).descFactorial (2 * ℓ) * (2 * n - 2 * ℓ).choose (n - ℓ - k) by
    have hk_le : k ≤ n := by omega
    have h1 : (n : R) + (k : R) = ((n + k : ℕ) : R) := (Nat.cast_add n k).symm
    have h2 : (n : R) - (k : R) = ((n - k : ℕ) : R) := (Nat.cast_sub hk_le).symm
    have h3 : (2 : R) * (n : R) = ((2 * n : ℕ) : R) := by push_cast; rfl
    rw [h1, h2, h3, descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial,
      descPochhammer_eval_eq_descFactorial, ← Nat.cast_mul, ← Nat.cast_mul, hnat, Nat.cast_mul]
  have hfac1 : (n - k).factorial * (n + k).factorial ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  have hfac2 : (n - ℓ - k).factorial * (n - ℓ + k).factorial ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfac1)
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfac2)
  have hc1 := Nat.choose_mul_factorial_mul_factorial (show n - k ≤ 2 * n by omega)
  have hc2 := Nat.choose_mul_factorial_mul_factorial (show n - ℓ - k ≤ 2 * n - 2 * ℓ by omega)
  have hd1 := Nat.factorial_mul_descFactorial (show ℓ ≤ n + k by omega)
  have hd2 := Nat.factorial_mul_descFactorial (show ℓ ≤ n - k by omega)
  have hd3 := Nat.factorial_mul_descFactorial (show 2 * ℓ ≤ 2 * n by omega)
  rw [show 2 * n - (n - k) = n + k by omega] at hc1
  rw [show 2 * n - 2 * ℓ - (n - ℓ - k) = n - ℓ + k by omega] at hc2
  rw [show n + k - ℓ = n - ℓ + k by omega] at hd1
  rw [show n - k - ℓ = n - ℓ - k by omega] at hd2
  calc
    (2 * n).choose (n - k) * (n + k).descFactorial ℓ * (n - k).descFactorial ℓ *
        ((n - k).factorial * (n + k).factorial) *
        ((n - ℓ - k).factorial * (n - ℓ + k).factorial)
      = ((2 * n).choose (n - k) * (n - k).factorial * (n + k).factorial) *
          ((n - ℓ + k).factorial * (n + k).descFactorial ℓ) *
          ((n - ℓ - k).factorial * (n - k).descFactorial ℓ) := by ring
    _ = (2 * n).factorial * (n + k).factorial * (n - k).factorial := by rw [hc1, hd1, hd2]
    _ = ((2 * n - 2 * ℓ).factorial * (2 * n).descFactorial (2 * ℓ)) *
          ((n - k).factorial * (n + k).factorial) := by rw [hd3]; ring
    _ = (((2 * n - 2 * ℓ).choose (n - ℓ - k) * (n - ℓ - k).factorial * (n - ℓ + k).factorial) *
          (2 * n).descFactorial (2 * ℓ)) * ((n - k).factorial * (n + k).factorial) := by rw [hc2]
    _ = (2 * n).descFactorial (2 * ℓ) * (2 * n - 2 * ℓ).choose (n - ℓ - k) *
          ((n - k).factorial * (n + k).factorial) *
          ((n - ℓ - k).factorial * (n - ℓ + k).factorial) := by ring

/-! ### Algebraic connection relation and partial-fraction formula -/

/-- Even-power connection expansion: for any commutative ring $R$, nonnegative integer $m$, and
elements $x, y \in R$,
$$x^{2m} = \sum_{\ell=0}^m (-1)^\ell \langle y + x \rangle_\ell \langle y - x \rangle_\ell
\sigma_{m,\ell}(y).$$ -/
theorem pow_two_mul_eq_sum_descPochhammer_sigma {R : Type*} [CommRing R] (m : ℕ) (x y : R) :
    x ^ (2 * m) =
      ∑ ℓ ∈ Finset.range (m + 1),
        (-1 : R) ^ ℓ * (descPochhammer R ℓ).eval (y + x) *
          (descPochhammer R ℓ).eval (y - x) * sigma m ℓ y := by
  let c : ℕ → R := fun ℓ =>
    (-1 : R) ^ ℓ * (descPochhammer R ℓ).eval (y + x) * (descPochhammer R ℓ).eval (y - x)
  let G : ℕ → PowerSeries R := fun ℓ =>
    PowerSeries.C (c ℓ) * PowerSeries.X ^ ℓ *
      ∏ j ∈ Finset.range ℓ, geomSeries ((y - (j : R)) ^ 2)
  have hc_succ : ∀ ℓ, c (ℓ + 1) = c ℓ * (x ^ 2 - (y - (ℓ : R)) ^ 2) := fun ℓ => by
    simp only [c, pow_succ, descPochhammer_succ_eval]; ring
  have hstep : ∀ ℓ, G ℓ - G (ℓ + 1) =
      (1 - PowerSeries.C (x ^ 2) * PowerSeries.X) *
        (PowerSeries.C (c ℓ) *
          (PowerSeries.X ^ ℓ * ∏ j ∈ Finset.range (ℓ + 1), geomSeries ((y - (j : R)) ^ 2))) := by
    intro ℓ
    set P : PowerSeries R := ∏ j ∈ Finset.range (ℓ + 1), geomSeries ((y - (j : R)) ^ 2)
    have hGℓ : G ℓ =
        PowerSeries.C (c ℓ) * PowerSeries.X ^ ℓ * P *
          (1 - PowerSeries.C ((y - (ℓ : R)) ^ 2) * PowerSeries.X) := by
      simp only [G, P, Finset.prod_range_succ, mul_assoc, geomSeries_mul_one_sub_C_mul_X, mul_one]
    have hGsucc : G (ℓ + 1) =
        PowerSeries.C (c ℓ) *
          (PowerSeries.C (x ^ 2) - PowerSeries.C ((y - (ℓ : R)) ^ 2)) *
          PowerSeries.X ^ (ℓ + 1) * P := by
      simp only [G, P, hc_succ, map_mul, map_sub]
    rw [hGℓ, hGsucc]
    change _ = (1 - PowerSeries.C (x ^ 2) * PowerSeries.X) *
      (PowerSeries.C (c ℓ) * (PowerSeries.X ^ ℓ * P))
    ring
  have htel : G 0 - G (m + 1) =
      (1 - PowerSeries.C (x ^ 2) * PowerSeries.X) *
        ∑ ℓ ∈ Finset.range (m + 1),
          PowerSeries.C (c ℓ) *
            (PowerSeries.X ^ ℓ * ∏ j ∈ Finset.range (ℓ + 1), geomSeries ((y - (j : R)) ^ 2)) := by
    rw [← Finset.sum_range_sub' G (m + 1), Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ => hstep ℓ
  have hmul := congrArg (geomSeries (x ^ 2) * ·) htel
  rw [← mul_assoc, geomSeries_mul_one_sub_C_mul_X, one_mul, mul_sub] at hmul
  have hG0 : G 0 = 1 := by simp [G, c]
  rw [hG0, mul_one] at hmul
  have hcoeff := congrArg (PowerSeries.coeff m) hmul
  have hvanish : PowerSeries.coeff m (geomSeries (x ^ 2) * G (m + 1)) = 0 := by
    have hcomm : geomSeries (x ^ 2) * G (m + 1) =
        PowerSeries.X ^ (m + 1) *
          (geomSeries (x ^ 2) * PowerSeries.C (c (m + 1)) *
            ∏ j ∈ Finset.range (m + 1), geomSeries ((y - (j : R)) ^ 2)) := by
      simp only [G]; ring
    rw [hcomm, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [map_sub, hvanish, sub_zero, coeff_geomSeries, ← pow_mul, map_sum] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [PowerSeries.coeff_C_mul, ← sigma_eq_coeff_X_pow_mul]

/-- Partial-fraction expansion of $\prod_{i \in s} \mathrm{geomSeries}(a_i)$ in `PowerSeries K`
when the nodes $a_i \in K$ are nonzero and pairwise distinct on a nonempty `Finset`. -/
private theorem prod_geomSeries_eq_sum_of_injOn {K ι : Type*} [Field K] [DecidableEq ι]
    {s : Finset ι} (hs : s.Nonempty) {a : ι → K} (ha0 : ∀ i ∈ s, a i ≠ 0)
    (hainj : Set.InjOn a s) :
    ∏ j ∈ s, geomSeries (a j) =
      ∑ i ∈ s,
        PowerSeries.C (a i ^ #(s.erase i) / ∏ j ∈ s.erase i, (a i - a j)) *
          geomSeries (a i) := by
  let v : ι → K := fun i => (a i)⁻¹
  have hvinj : Set.InjOn v s := fun i hi j hj hij => hainj hi hj (inv_injective hij)
  have hdiv : ∀ i ∈ s, ∀ j ∈ s.erase i,
      Lagrange.basisDivisor (v i) (v j) =
        Polynomial.C (a i / (a i - a j)) * (1 - Polynomial.C (a j) * Polynomial.X) := by
    intro i hi j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
    have hai : a i ≠ 0 := ha0 i hi
    have haj : a j ≠ 0 := ha0 j hjs
    have haij : a i - a j ≠ 0 := sub_ne_zero.mpr fun h => hji (hainj hjs hi h.symm)
    have hc1 : (v i - v j)⁻¹ = -(a i / (a i - a j) * a j) := by
      refine inv_eq_of_mul_eq_one_right ?_
      simp only [v, inv_eq_one_div]
      field_simp
      ring
    have hc0 : (v i - v j)⁻¹ * v j = -(a i / (a i - a j)) := by
      rw [hc1]; dsimp only [v]; field_simp
    rw [Lagrange.basisDivisor, mul_sub, ← map_mul, hc0, hc1, map_neg, map_neg, map_mul]
    ring
  let φ : K[X] →ₐ[K] PowerSeries K := Polynomial.aeval PowerSeries.X
  have hφ1 := congrArg φ (Lagrange.sum_basis hvinj hs)
  rw [map_one, map_sum] at hφ1
  have hmul := congrArg (· * ∏ j ∈ s, geomSeries (a j)) hφ1
  rw [one_mul, Finset.sum_mul] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Lagrange.basis, Finset.prod_congr rfl (hdiv i hi), Finset.prod_mul_distrib]
  simp only [φ, map_mul, Polynomial.aeval_C, PowerSeries.algebraMap_eq, map_prod, map_sub, map_one,
    Polynomial.aeval_X]
  rw [← map_prod, Finset.prod_div_distrib, Finset.prod_const,
    ← Finset.mul_prod_erase s (fun j => geomSeries (a j)) hi]
  set cP := PowerSeries.C (a i ^ #(s.erase i) / ∏ x ∈ s.erase i, (a i - a x))
  set A := ∏ x ∈ s.erase i, (1 - PowerSeries.C (a x) * PowerSeries.X)
  set B := ∏ x ∈ s.erase i, geomSeries (a x)
  calc
    (cP * A) * (geomSeries (a i) * B) = cP * (A * B) * geomSeries (a i) := by ring
    _ = cP * geomSeries (a i) := by
      rw [prod_one_sub_C_mul_X_mul_prod_geomSeries_finset, mul_one]

/-- Divided-difference evaluation for `sigma m ℓ y` at distinct nonzero shifted squares. -/
private theorem sigma_eq_sum_div_prod {K : Type*} [Field K] {m ℓ : ℕ} {y : K}
    (ha0 : ∀ i ∈ Finset.range (ℓ + 1), (y - (i : K)) ^ 2 ≠ 0)
    (hainj : Set.InjOn (fun i : ℕ => (y - (i : K)) ^ 2) (Finset.range (ℓ + 1))) :
    sigma m ℓ y =
      ∑ i ∈ Finset.range (ℓ + 1),
        ((y - (i : K)) ^ 2) ^ m /
          ∏ j ∈ (Finset.range (ℓ + 1)).erase i,
            ((y - (i : K)) ^ 2 - (y - (j : K)) ^ 2) := by
  set s := Finset.range (ℓ + 1)
  by_cases h : ℓ ≤ m
  · rw [sigma_of_le h, prod_geomSeries_eq_sum_of_injOn ⟨0, by simp [s]⟩ ha0 hainj, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hcard : #(s.erase i) = ℓ := by
      rw [Finset.card_erase_of_mem hi, Finset.card_range, Nat.add_sub_cancel]
    rw [PowerSeries.coeff_C_mul, coeff_geomSeries, hcard, div_mul_eq_mul_div, ← pow_add,
      Nat.add_sub_of_le h]
  · have hlt : m < ℓ := Nat.lt_of_not_ge h
    rw [sigma_of_lt hlt]
    have hdeg : ((Polynomial.X : K[X]) ^ m).degree < #s := by
      rw [Polynomial.degree_X_pow, Finset.card_range]
      exact Nat.cast_lt.mpr (by omega)
    have hlag := Lagrange.coeff_eq_sum hainj hdeg
    rw [Finset.card_range, Nat.add_sub_cancel, Polynomial.coeff_X_pow,
      ite_eq_right hlt.ne'] at hlag
    simpa using hlag

/-- Product of linear index differences $\prod_{0 \le j \le \ell,\, j \ne i} (j - i) =
(-1)^i i! (\ell - i)!$. -/
private theorem prod_erase_sub_eq_factorial {K : Type*} [CommRing K] {ℓ i : ℕ} (hi : i ≤ ℓ) :
    (∏ j ∈ (Finset.range (ℓ + 1)).erase i, ((j : K) - (i : K))) =
      (-1 : K) ^ i * (i.factorial : K) * ((ℓ - i).factorial : K) := by
  have hdisj : Disjoint (Finset.range i) (Finset.Ico (i + 1) (ℓ + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_Ico] at hx2
    omega
  have herase : (Finset.range (ℓ + 1)).erase i =
      Finset.range i ∪ Finset.Ico (i + 1) (ℓ + 1) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [herase, Finset.prod_union hdisj]
  have hleft : (∏ j ∈ Finset.range i, ((j : K) - (i : K))) = (-1 : K) ^ i * (i.factorial : K) := by
    have hneg : ∀ j ∈ Finset.range i, ((j : K) - (i : K)) = (-1 : K) * ((i : K) - (j : K)) :=
      fun _ _ => by ring
    rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_self]
  have hright : (∏ j ∈ Finset.Ico (i + 1) (ℓ + 1), ((j : K) - (i : K))) =
      ((ℓ - i).factorial : K) := by
    rw [Finset.prod_Ico_eq_prod_range, show ℓ + 1 - (i + 1) = ℓ - i by omega]
    have hcast : ∀ k ∈ Finset.range (ℓ - i),
        (((i + 1 + k : ℕ) : K) - (i : K)) = ((k + 1 : ℕ) : K) := fun k _ => by
      push_cast; ring
    rw [Finset.prod_congr rfl hcast, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  rw [hleft, hright]

/-- Algebraic clearance of the partial-fraction denominator against generalized binomial
coefficients over a characteristic-zero field. -/
private theorem mul_prod_erase_sq_sub_mul_choose {K : Type*} [Field K] [CharZero K]
    {ℓ i : ℕ} (hi : i ≤ ℓ) (y : K) :
    2 * (y - (i : K)) *
        (∏ j ∈ (Finset.range (ℓ + 1)).erase i, ((y - (i : K)) ^ 2 - (y - (j : K)) ^ 2)) *
        Ring.choose (2 * y) i * Ring.choose (2 * (ℓ : K) - 2 * y) (ℓ - i) =
      (-1 : K) ^ ℓ * (descPochhammer K (1 + 2 * ℓ)).eval (2 * y) := by
  have himem : i ∈ Finset.range (ℓ + 1) := Finset.mem_range.mpr (by omega)
  have hfactor : ∀ j ∈ (Finset.range (ℓ + 1)).erase i,
      (y - (i : K)) ^ 2 - (y - (j : K)) ^ 2 =
        ((j : K) - (i : K)) * ((2 * y - (i : K)) - (j : K)) := fun _ _ => by ring
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, prod_erase_sub_eq_factorial hi]
  have hmid : (2 * y - (i : K) - (i : K)) *
      (∏ j ∈ (Finset.range (ℓ + 1)).erase i, ((2 * y - (i : K)) - (j : K))) =
      (descPochhammer K (ℓ + 1)).eval (2 * y - (i : K)) := by
    rw [Finset.mul_prod_erase (Finset.range (ℓ + 1)) (fun j : ℕ => (2 * y - (i : K)) - (j : K))
      himem, descPochhammer_eval_eq_prod_range]
  have h2yi : 2 * (y - (i : K)) = 2 * y - (i : K) - (i : K) := by ring
  have hchoose1 : (i.factorial : K) * Ring.choose (2 * y) i =
      (descPochhammer K i).eval (2 * y) := factorial_mul_ringChoose (2 * y) i
  have hchoose2 : ((ℓ - i).factorial : K) * Ring.choose (2 * (ℓ : K) - 2 * y) (ℓ - i) =
      (descPochhammer K (ℓ - i)).eval (2 * (ℓ : K) - 2 * y) :=
    factorial_mul_ringChoose (2 * (ℓ : K) - 2 * y) (ℓ - i)
  have hrefl :
      (descPochhammer K (ℓ - i)).eval (2 * y - (i : K) - ((ℓ + 1 : ℕ) : K)) =
        (-1 : K) ^ (ℓ - i) * (descPochhammer K (ℓ - i)).eval (2 * (ℓ : K) - 2 * y) := by
    rw [descPochhammer_eval_reflect]
    congr 2
    rw [Nat.cast_sub hi, Nat.cast_add, Nat.cast_one]
    ring
  have hpoch :
      (descPochhammer K (1 + 2 * ℓ)).eval (2 * y) =
        (descPochhammer K i).eval (2 * y) *
          (descPochhammer K (ℓ + 1)).eval (2 * y - (i : K)) *
          (descPochhammer K (ℓ - i)).eval (2 * y - (i : K) - ((ℓ + 1 : ℕ) : K)) := by
    rw [show 1 + 2 * ℓ = i + (ℓ + 1) + (ℓ - i) by omega,
      descPochhammer_add_eval (i + (ℓ + 1)) (ℓ - i) (2 * y),
      descPochhammer_add_eval i (ℓ + 1) (2 * y), Nat.cast_add, sub_add_eq_sub_sub]
  have hsign : (-1 : K) ^ i * (-1 : K) ^ (ℓ - i) = (-1 : K) ^ ℓ := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  calc
    2 * (y - (i : K)) *
        ((-1 : K) ^ i * (i.factorial : K) * ((ℓ - i).factorial : K) *
          ∏ j ∈ (Finset.range (ℓ + 1)).erase i, (2 * y - (i : K) - (j : K))) *
        Ring.choose (2 * y) i * Ring.choose (2 * (ℓ : K) - 2 * y) (ℓ - i)
      = (-1 : K) ^ i * ((i.factorial : K) * Ring.choose (2 * y) i) *
          ((2 * y - (i : K) - (i : K)) *
            ∏ j ∈ (Finset.range (ℓ + 1)).erase i, (2 * y - (i : K) - (j : K))) *
          (((ℓ - i).factorial : K) * Ring.choose (2 * (ℓ : K) - 2 * y) (ℓ - i)) := by
        rw [h2yi]; ring
    _ = (-1 : K) ^ i * (descPochhammer K i).eval (2 * y) *
          (descPochhammer K (ℓ + 1)).eval (2 * y - (i : K)) *
          (descPochhammer K (ℓ - i)).eval (2 * (ℓ : K) - 2 * y) := by
        rw [hchoose1, hmid, hchoose2]
    _ = ((-1 : K) ^ i * (-1 : K) ^ (ℓ - i)) *
          ((descPochhammer K i).eval (2 * y) *
            (descPochhammer K (ℓ + 1)).eval (2 * y - (i : K)) *
            ((-1 : K) ^ (ℓ - i) *
              (descPochhammer K (ℓ - i)).eval (2 * (ℓ : K) - 2 * y))) := by
        have hsq : (-1 : K) ^ (ℓ - i) * (-1 : K) ^ (ℓ - i) = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        linear_combination
          (-1 : K) ^ i * (descPochhammer K i).eval (2 * y) *
            (descPochhammer K (ℓ + 1)).eval (2 * y - (i : K)) *
            (descPochhammer K (ℓ - i)).eval (2 * (ℓ : K) - 2 * y) * hsq.symm
    _ = (-1 : K) ^ ℓ * (descPochhammer K (1 + 2 * ℓ)).eval (2 * y) := by
        rw [hsign, ← hrefl, ← hpoch]

/-- Explicit binomial-sum expression for the connection coefficient $\sigma_{m,\ell}(y)$ over any
characteristic-zero field when $\langle 2y \rangle_{1 + 2\ell} \ne 0$:
$$\sigma_{m,\ell}(y) = \frac{2(-1)^\ell}{\langle 2y \rangle_{1 + 2\ell}}
\sum_{i=0}^\ell \binom{2y}{i} \binom{2\ell - 2y}{\ell - i} (y - i)^{1 + 2m}.$$ -/
theorem sigma_eq_sum_choose {K : Type*} [Field K] [CharZero K] (m ℓ : ℕ) (y : K)
    (hy : (descPochhammer K (1 + 2 * ℓ)).eval (2 * y) ≠ 0) :
    sigma m ℓ y =
      (2 * (-1 : K) ^ ℓ / (descPochhammer K (1 + 2 * ℓ)).eval (2 * y)) *
        ∑ i ∈ Finset.range (ℓ + 1),
          Ring.choose (2 * y) i * Ring.choose (2 * (ℓ : K) - 2 * y) (ℓ - i) *
            (y - (i : K)) ^ (1 + 2 * m) := by
  have hfactor_ne : ∀ r < 1 + 2 * ℓ, 2 * y - (r : K) ≠ 0 := by
    rw [descPochhammer_eval_eq_prod_range, Finset.prod_ne_zero_iff] at hy
    exact fun r hr => hy r (Finset.mem_range.mpr hr)
  have hyi_ne : ∀ i ∈ Finset.range (ℓ + 1), y - (i : K) ≠ 0 := by
    intro i hi
    have hi' : 2 * i < 1 + 2 * ℓ := by rw [Finset.mem_range] at hi; omega
    have h2 := hfactor_ne (2 * i) hi'
    rw [Nat.cast_mul, Nat.cast_two] at h2
    intro h0
    exact h2 (by linear_combination 2 * h0)
  have ha0 : ∀ i ∈ Finset.range (ℓ + 1), (y - (i : K)) ^ 2 ≠ 0 :=
    fun i hi => pow_ne_zero 2 (hyi_ne i hi)
  have hainj : Set.InjOn (fun i : ℕ => (y - (i : K)) ^ 2) (Finset.range (ℓ + 1)) := by
    intro i hi j hj hij
    have hi' : i < ℓ + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj' : j < ℓ + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    have hsum_ne := hfactor_ne (i + j) (by omega)
    rw [Nat.cast_add] at hsum_ne
    have hprod : ((j : K) - (i : K)) * (2 * y - ((i : K) + (j : K))) = 0 := by
      linear_combination hij
    rcases mul_eq_zero.mp hprod with hji | hsum
    · exact Nat.cast_injective (sub_eq_zero.mp hji).symm
    · exact absurd hsum hsum_ne
  rw [sigma_eq_sum_div_prod ha0 hainj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hprod_ne :
      (∏ j ∈ (Finset.range (ℓ + 1)).erase i, ((y - (i : K)) ^ 2 - (y - (j : K)) ^ 2)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
    exact sub_ne_zero.mpr fun heq => hji (hainj hjs hi heq.symm)
  have hrel := mul_prod_erase_sq_sub_mul_choose hi_le y
  have hsign : (-1 : K) ^ ℓ * (-1 : K) ^ ℓ = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [div_mul_eq_mul_div, div_eq_div_iff hprod_ne hy]
  calc
    ((y - (i : K)) ^ 2) ^ m * (descPochhammer K (1 + 2 * ℓ)).eval (2 * y)
      = (y - (i : K)) ^ (2 * m) * ((-1 : K) ^ ℓ * ((-1 : K) ^ ℓ *
          (descPochhammer K (1 + 2 * ℓ)).eval (2 * y))) := by
        rw [← pow_mul, ← mul_assoc ((-1 : K) ^ ℓ), hsign, one_mul]
    _ = (y - (i : K)) ^ (2 * m) * ((-1 : K) ^ ℓ *
          (2 * (y - (i : K)) *
            (∏ j ∈ (Finset.range (ℓ + 1)).erase i, ((y - (i : K)) ^ 2 - (y - (j : K)) ^ 2)) *
            Ring.choose (2 * y) i * Ring.choose (2 * (ℓ : K) - 2 * y) (ℓ - i))) := by
        rw [← hrel]
    _ = 2 * (-1 : K) ^ ℓ *
          (Ring.choose (2 * y) i * Ring.choose (2 * (ℓ : K) - 2 * y) (ℓ - i) *
            (y - (i : K)) ^ (1 + 2 * m)) *
          ∏ j ∈ (Finset.range (ℓ + 1)).erase i, ((y - (i : K)) ^ 2 - (y - (j : K)) ^ 2) := by
        rw [show 1 + 2 * m = 1 + (2 * m) from rfl, pow_add, pow_one]; ring

/-! ### Specializations at $y = n$ and $y = n - \tfrac{1}{2}$ -/

/-- Specialization of the connection identity at $y = n$ (`n : ℕ`):
$$k^{2m} = \sum_{\ell=0}^m (-1)^\ell \langle n + k \rangle_\ell \langle n - k \rangle_\ell
\sigma_{m,\ell}(n).$$ -/
theorem eq_sum_descPochhammer_sigma_nat {R : Type*} [CommRing R] (m n : ℕ) (k : R) :
    k ^ (2 * m) =
      ∑ ℓ ∈ Finset.range (m + 1),
        (-1 : R) ^ ℓ * (descPochhammer R ℓ).eval ((n : R) + k) *
          (descPochhammer R ℓ).eval ((n : R) - k) * sigma m ℓ (n : R) :=
  pow_two_mul_eq_sum_descPochhammer_sigma m k (n : R)

/-- Nonvanishing of $\langle 2n \rangle_{1 + 2\ell}$ over a characteristic-zero field when
$\ell < n$. -/
theorem descPochhammer_eval_two_mul_ne_zero {K : Type*} [Field K] [CharZero K] {n ℓ : ℕ}
    (h : ℓ < n) : (descPochhammer K (1 + 2 * ℓ)).eval (2 * (n : K)) ≠ 0 := by
  have hcast : (2 : K) * (n : K) = ((2 * n : ℕ) : K) := by push_cast; rfl
  rw [hcast, descPochhammer_eval_eq_descFactorial, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero,
    Nat.descFactorial_pos]
  omega

/-- Explicit binomial formula for $\sigma_{m,\ell}(n)$ when $\ell \le m < n$:
$$\sigma_{m,\ell}(n) = \frac{2(-1)^\ell}{\langle 2n \rangle_{1 + 2\ell}}
\sum_{i=0}^\ell \binom{2n}{i} \binom{2\ell - 2n}{\ell - i} (n - i)^{1 + 2m}.$$ -/
theorem sigma_nat_eq_sum_choose {K : Type*} [Field K] [CharZero K] {m ℓ n : ℕ}
    (hℓ : ℓ ≤ m) (hn : m < n) :
    sigma m ℓ (n : K) =
      (2 * (-1 : K) ^ ℓ / (descPochhammer K (1 + 2 * ℓ)).eval (2 * (n : K))) *
        ∑ i ∈ Finset.range (ℓ + 1),
          Ring.choose (2 * (n : K)) i * Ring.choose (2 * (ℓ : K) - 2 * (n : K)) (ℓ - i) *
            ((n : K) - (i : K)) ^ (1 + 2 * m) :=
  sigma_eq_sum_choose m ℓ (n : K) (descPochhammer_eval_two_mul_ne_zero (lt_of_le_of_lt hℓ hn))

/-- Specialization of the connection identity at $y = n - \tfrac{1}{2}$:
$$k^{2m} = \sum_{\ell=0}^m (-1)^\ell \langle n - \tfrac{1}{2} + k \rangle_\ell
\langle n - \tfrac{1}{2} - k \rangle_\ell \sigma_{m,\ell}(n - \tfrac{1}{2}).$$ -/
theorem eq_sum_descPochhammer_sigma_half {K : Type*} [Field K] (m n : ℕ) (k : K) :
    k ^ (2 * m) =
      ∑ ℓ ∈ Finset.range (m + 1),
        (-1 : K) ^ ℓ * (descPochhammer K ℓ).eval ((n : K) - 1 / 2 + k) *
          (descPochhammer K ℓ).eval ((n : K) - 1 / 2 - k) * sigma m ℓ ((n : K) - 1 / 2) :=
  pow_two_mul_eq_sum_descPochhammer_sigma m k ((n : K) - 1 / 2)

/-- Nonvanishing of $\langle 2n - 1 \rangle_{1 + 2\ell}$ over a characteristic-zero field when
$\ell < n$. -/
theorem descPochhammer_eval_two_mul_sub_one_ne_zero {K : Type*} [Field K] [CharZero K] {n ℓ : ℕ}
    (h : ℓ < n) : (descPochhammer K (1 + 2 * ℓ)).eval (2 * (n : K) - 1) ≠ 0 := by
  have h1 : 1 ≤ 2 * n := by omega
  have hcast : (2 : K) * (n : K) - 1 = ((2 * n - 1 : ℕ) : K) := by
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_two, Nat.cast_one]
  rw [hcast, descPochhammer_eval_eq_descFactorial, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero,
    Nat.descFactorial_pos]
  omega

/-- Explicit binomial formula for $\sigma_{m,\ell}(n - \tfrac{1}{2})$ when $\ell \le m < n$:
$$\sigma_{m,\ell}\!\left(n - \tfrac{1}{2}\right) =
\frac{2(-1)^\ell}{\langle 2n - 1 \rangle_{1 + 2\ell}}
\sum_{i=0}^\ell \binom{2n - 1}{i} \binom{2\ell - 2n + 1}{\ell - i}
\left(n - i - \tfrac{1}{2}\right)^{1 + 2m}.$$ -/
theorem sigma_half_eq_sum_choose {K : Type*} [Field K] [CharZero K] {m ℓ n : ℕ}
    (hℓ : ℓ ≤ m) (hn : m < n) :
    sigma m ℓ ((n : K) - 1 / 2) =
      (2 * (-1 : K) ^ ℓ / (descPochhammer K (1 + 2 * ℓ)).eval (2 * (n : K) - 1)) *
        ∑ i ∈ Finset.range (ℓ + 1),
          Ring.choose (2 * (n : K) - 1) i *
            Ring.choose (2 * (ℓ : K) - 2 * (n : K) + 1) (ℓ - i) *
            ((n : K) - (i : K) - 1 / 2) ^ (1 + 2 * m) := by
  have h2y : 2 * ((n : K) - 1 / 2) = 2 * (n : K) - 1 := by ring
  have hy : (descPochhammer K (1 + 2 * ℓ)).eval (2 * ((n : K) - 1 / 2)) ≠ 0 := by
    rw [h2y]
    exact descPochhammer_eval_two_mul_sub_one_ne_zero (lt_of_le_of_lt hℓ hn)
  rw [sigma_eq_sum_choose m ℓ ((n : K) - 1 / 2) hy, h2y,
    show 2 * (ℓ : K) - (2 * (n : K) - 1) = 2 * (ℓ : K) - 2 * (n : K) + 1 by ring]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (n : K) - 1 / 2 - (i : K) = (n : K) - (i : K) - 1 / 2 by ring]

/-! ### Half-integer rising factorials `halfAsc` and binomial coefficients `halfBinom` -/

/-- The integer-indexed rising half-factorial $(\tfrac{1}{2})_k \in \mathbb{Q}$, equal to
$(\mathrm{ascPochhammer}\;\mathbb{Q}\;n).\mathrm{eval}(\tfrac{1}{2})$ for $k = n \ge 0$ and to
$(-1)^n / (\tfrac{1}{2})_n$ for $k = -n < 0$, satisfying $(\tfrac{1}{2})_{k+1} =
(k + \tfrac{1}{2}) (\tfrac{1}{2})_k$ for all $k \in \mathbb{Z}$. -/
@[expose] def halfAsc : ℤ → ℚ
  | Int.ofNat n => (ascPochhammer ℚ n).eval (1 / 2)
  | Int.negSucc n => (-1 : ℚ) ^ (n + 1) / (ascPochhammer ℚ (n + 1)).eval (1 / 2)

/-- On nonnegative integers, `halfAsc n` agrees with `(ascPochhammer ℚ n).eval (1 / 2)`. -/
@[simp, grind =]
theorem halfAsc_natCast (n : ℕ) : halfAsc (n : ℤ) = (ascPochhammer ℚ n).eval (1 / 2) := rfl

/-- Origin value $(\tfrac{1}{2})_0 = 1$. -/
@[simp, grind =]
theorem halfAsc_zero : halfAsc 0 = 1 := by simp [halfAsc]

/-- First value $(\tfrac{1}{2})_1 = \tfrac{1}{2}$. -/
@[simp, grind =]
theorem halfAsc_one : halfAsc 1 = 1 / 2 := by
  change (ascPochhammer ℚ 1).eval (1 / 2) = 1 / 2
  simp

/-- Strict positivity of $(\tfrac{1}{2})_n$ for every $n \in \mathbb{N}$. -/
theorem halfAsc_natCast_pos (n : ℕ) : 0 < halfAsc (n : ℤ) :=
  ascPochhammer_pos n (1 / 2 : ℚ) (by norm_num)

/-- Nonvanishing of `halfAsc k` for every integer $k \in \mathbb{Z}$. -/
theorem halfAsc_ne_zero (k : ℤ) : halfAsc k ≠ 0 := by
  cases k with
  | ofNat n => exact (halfAsc_natCast_pos n).ne'
  | negSucc n =>
    simp only [halfAsc]
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (halfAsc_natCast_pos (n + 1)).ne'

/-- Reflection formula `halfAsc (-k) = (-1)^k / halfAsc k` for all $k \in \mathbb{Z}$. -/
theorem halfAsc_neg (k : ℤ) : halfAsc (-k) = (-1 : ℚ) ^ k / halfAsc k := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ n =>
      change halfAsc (Int.negSucc n) = (-1 : ℚ) ^ ((n + 1 : ℕ) : ℤ) / halfAsc ((n + 1 : ℕ) : ℤ)
      rw [zpow_natCast]
      rfl
  | negSucc n =>
    have hneg : -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) := rfl
    have heq : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
    have hval : halfAsc (Int.negSucc n) =
        (-1 : ℚ) ^ (n + 1) / (ascPochhammer ℚ (n + 1)).eval (1 / 2) := rfl
    have hc : (-1 : ℚ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hinv : ((-1 : ℚ) ^ (n + 1))⁻¹ = (-1 : ℚ) ^ (n + 1) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [hneg, halfAsc_natCast, hval, heq, zpow_neg, zpow_natCast, hinv, div_div_eq_mul_div,
      mul_div_cancel_left₀ _ hc]

/-- Reflection formula at negated natural numbers:
`halfAsc (-(n : ℤ)) = (-1)^n / halfAsc n`. -/
theorem halfAsc_neg_natCast (n : ℕ) : halfAsc (-(n : ℤ)) = (-1 : ℚ) ^ n / halfAsc (n : ℤ) := by
  rw [halfAsc_neg, zpow_natCast]

/-- Euler-type reflection product `halfAsc k * halfAsc (-k) = (-1)^k` for all $k \in \mathbb{Z}$. -/
theorem halfAsc_mul_halfAsc_neg (k : ℤ) : halfAsc k * halfAsc (-k) = (-1 : ℚ) ^ k := by
  rw [halfAsc_neg, mul_div_cancel₀ _ (halfAsc_ne_zero k)]

/-- Natural-index reflection product `halfAsc n * halfAsc (-n) = (-1)^n`. -/
theorem halfAsc_natCast_mul_halfAsc_neg (n : ℕ) :
    halfAsc (n : ℤ) * halfAsc (-(n : ℤ)) = (-1 : ℚ) ^ n := by
  rw [halfAsc_mul_halfAsc_neg, zpow_natCast]

/-- Every shifted integer $k + \tfrac{1}{2}$ is nonzero in $\mathbb{Q}$. -/
theorem intCast_add_half_ne_zero (k : ℤ) : (k : ℚ) + 1 / 2 ≠ 0 := by
  intro h
  have hq : ((2 * k + 1 : ℤ) : ℚ) = 0 := by push_cast; linarith
  have h2 : 2 * k + 1 = 0 := Int.cast_eq_zero.mp hq
  omega

/-- Every shifted integer $k - \tfrac{1}{2}$ is nonzero in $\mathbb{Q}$. -/
theorem intCast_sub_half_ne_zero (k : ℤ) : (k : ℚ) - 1 / 2 ≠ 0 := by
  intro h
  have hq : ((2 * k - 1 : ℤ) : ℚ) = 0 := by push_cast; linarith
  have h2 : 2 * k - 1 = 0 := Int.cast_eq_zero.mp hq
  omega

/-- Step recurrence `halfAsc (k + 1) = (k + 1 / 2) * halfAsc k` for all $k \in \mathbb{Z}$. -/
theorem halfAsc_add_one (k : ℤ) : halfAsc (k + 1) = ((k : ℚ) + 1 / 2) * halfAsc k := by
  cases k with
  | ofNat n =>
    change halfAsc ((n + 1 : ℕ) : ℤ) = ((n : ℚ) + 1 / 2) * halfAsc (n : ℤ)
    rw [halfAsc_natCast, halfAsc_natCast, ascPochhammer_succ_eval]
    ring
  | negSucc n =>
    cases n with
    | zero =>
      change halfAsc 0 = ((-1 : ℚ) + 1 / 2) * ((-1 : ℚ) ^ 1 / (ascPochhammer ℚ 1).eval (1 / 2))
      simp; norm_num
    | succ n =>
      have hsucc : Int.negSucc (n + 1) + 1 = Int.negSucc n := rfl
      rw [hsucc]
      simp only [halfAsc, Int.negSucc_eq, Int.cast_neg, ascPochhammer_succ_eval]
      have h1 : (ascPochhammer ℚ (n + 1)).eval (1 / 2) ≠ 0 := (halfAsc_natCast_pos (n + 1)).ne'
      have h2 : (1 / 2 : ℚ) + ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [pow_succ (-1 : ℚ) (n + 1)]
      field_simp
      push_cast; ring

/-- Backward step recurrence `halfAsc (k - 1) = halfAsc k / (k - 1 / 2)`. -/
theorem halfAsc_sub_one (k : ℤ) : halfAsc (k - 1) = halfAsc k / ((k : ℚ) - 1 / 2) := by
  rw [eq_div_iff (intCast_sub_half_ne_zero k)]
  have h := halfAsc_add_one (k - 1)
  rw [sub_add_cancel, Int.cast_sub, Int.cast_one] at h
  linarith

/-- Iterated step identity `halfAsc m = (descPochhammer ℚ r).eval (m - 1 / 2) * halfAsc (m - r)`
for all $m \in \mathbb{Z}$ and $r \in \mathbb{N}$. -/
theorem halfAsc_eq_descPochhammer_mul_sub (m : ℤ) :
    ∀ r : ℕ, halfAsc m = (descPochhammer ℚ r).eval ((m : ℚ) - 1 / 2) * halfAsc (m - r)
  | 0 => by simp
  | r + 1 => by
    rw [halfAsc_eq_descPochhammer_mul_sub m r]
    have hstep := halfAsc_add_one (m - (r : ℤ) - 1)
    rw [sub_add_cancel] at hstep
    rw [hstep, descPochhammer_succ_eval, show m - ((r + 1 : ℕ) : ℤ) = m - (r : ℤ) - 1 by omega]
    push_cast; ring

/-- Ratio representation of the half-integer falling factorial:
`(descPochhammer ℚ r).eval (m - 1 / 2) = halfAsc m / halfAsc (m - r)`. -/
theorem descPochhammer_half_eq_div_halfAsc (m : ℤ) (r : ℕ) :
    (descPochhammer ℚ r).eval ((m : ℚ) - 1 / 2) = halfAsc m / halfAsc (m - r) := by
  rw [eq_div_iff (halfAsc_ne_zero (m - r)), ← halfAsc_eq_descPochhammer_mul_sub]

/-- Nonvanishing of `(descPochhammer ℚ r).eval (m - 1 / 2)` for every integer $m \in \mathbb{Z}$
and $r \in \mathbb{N}$. -/
theorem descPochhammer_half_ne_zero (m : ℤ) (r : ℕ) :
    (descPochhammer ℚ r).eval ((m : ℚ) - 1 / 2) ≠ 0 := by
  rw [descPochhammer_half_eq_div_halfAsc]
  exact div_ne_zero (halfAsc_ne_zero m) (halfAsc_ne_zero (m - r))

/-- The half-integer binomial array
$$\begin{bmatrix} n \\ k \end{bmatrix} = \frac{(\tfrac{1}{2})_n}{(\tfrac{1}{2})_k
(\tfrac{1}{2})_{n-k}}$$
defined for all integer indices $n, k \in \mathbb{Z}$. -/
@[expose] def halfBinom (n k : ℤ) : ℚ :=
  halfAsc n / (halfAsc k * halfAsc (n - k))

/-- Defining formula for `halfBinom`. -/
theorem halfBinom_def (n k : ℤ) :
    halfBinom n k = halfAsc n / (halfAsc k * halfAsc (n - k)) := rfl

/-- Agreement with the rising-Pochhammer definition on natural numbers $k \le n$. -/
theorem halfBinom_natCast_eq {n k : ℕ} (h : k ≤ n) :
    halfBinom (n : ℤ) (k : ℤ) =
      (ascPochhammer ℚ n).eval (1 / 2) /
        ((ascPochhammer ℚ k).eval (1 / 2) * (ascPochhammer ℚ (n - k)).eval (1 / 2)) := by
  rw [halfBinom_def, ← Int.ofNat_sub h]; rfl

/-- Strictly positive values of `halfBinom n k` for natural numbers $k \le n$. -/
theorem halfBinom_natCast_pos {n k : ℕ} (h : k ≤ n) : 0 < halfBinom (n : ℤ) (k : ℤ) := by
  rw [halfBinom_natCast_eq h]
  exact div_pos (halfAsc_natCast_pos n)
    (mul_pos (halfAsc_natCast_pos k) (halfAsc_natCast_pos (n - k)))

/-- Nonvanishing of `halfBinom n k` for all $n, k \in \mathbb{Z}$. -/
theorem halfBinom_ne_zero (n k : ℤ) : halfBinom n k ≠ 0 :=
  div_ne_zero (halfAsc_ne_zero n) (mul_ne_zero (halfAsc_ne_zero k) (halfAsc_ne_zero (n - k)))

/-- Symmetry $\begin{bmatrix} n \\ n - k \end{bmatrix} = \begin{bmatrix} n \\ k \end{bmatrix}$. -/
theorem halfBinom_symm (n k : ℤ) : halfBinom n (n - k) = halfBinom n k := by
  rw [halfBinom_def, halfBinom_def, sub_sub_cancel, mul_comm]

/-- Right boundary $\begin{bmatrix} n \\ 0 \end{bmatrix} = 1$. -/
@[simp, grind =]
theorem halfBinom_zero_right (n : ℤ) : halfBinom n 0 = 1 := by
  rw [halfBinom_def, halfAsc_zero, one_mul, sub_zero, div_self (halfAsc_ne_zero n)]

/-- Diagonal boundary $\begin{bmatrix} n \\ n \end{bmatrix} = 1$. -/
@[simp, grind =]
theorem halfBinom_self (n : ℤ) : halfBinom n n = 1 := by
  rw [← halfBinom_symm n n, sub_self, halfBinom_zero_right]

/-- Negative lower-index inversion formula
$\begin{bmatrix} m - \ell \\ -\ell \end{bmatrix} = (-1)^\ell
\begin{bmatrix} m \\ \ell \end{bmatrix}^{-1}$ for all $m, \ell \in \mathbb{Z}$. -/
theorem halfBinom_sub_neg (m ℓ : ℤ) :
    halfBinom (m - ℓ) (-ℓ) = (-1 : ℚ) ^ ℓ * (halfBinom m ℓ)⁻¹ := by
  rw [halfBinom_def, halfBinom_def, sub_neg_eq_add, sub_add_cancel, inv_div]
  have hinv : (-1 : ℚ) ^ ℓ * halfAsc ℓ = 1 / halfAsc (-ℓ) := by
    rw [eq_div_iff (halfAsc_ne_zero (-ℓ)), mul_assoc, halfAsc_mul_halfAsc_neg, ← mul_zpow,
      neg_one_mul, neg_neg, one_zpow]
  rw [mul_div_assoc', ← mul_assoc, hinv, one_div_mul_eq_div, div_div]

/-- Negative lower-index inversion specialized to central-type parameters:
$\begin{bmatrix} 2n - 2\ell \\ -\ell \end{bmatrix} = (-1)^\ell
\begin{bmatrix} 2n - \ell \\ \ell \end{bmatrix}^{-1}$. -/
theorem halfBinom_neg_lower (n ℓ : ℤ) :
    halfBinom (2 * n - 2 * ℓ) (-ℓ) = (-1 : ℚ) ^ ℓ * (halfBinom (2 * n - ℓ) ℓ)⁻¹ := by
  rw [show 2 * n - 2 * ℓ = (2 * n - ℓ) - ℓ by ring]
  exact halfBinom_sub_neg (2 * n - ℓ) ℓ

/-- Left absorption identity
$(k - \tfrac{1}{2}) \begin{bmatrix} m \\ k \end{bmatrix} =
(m - \tfrac{1}{2}) \begin{bmatrix} m - 1 \\ k - 1 \end{bmatrix}$. -/
theorem halfBinom_absorption_left (m k : ℤ) :
    ((k : ℚ) - 1 / 2) * halfBinom m k = ((m : ℚ) - 1 / 2) * halfBinom (m - 1) (k - 1) := by
  rw [halfBinom_def, halfBinom_def, show m - 1 - (k - 1) = m - k by omega]
  have hm : halfAsc m = ((m : ℚ) - 1 / 2) * halfAsc (m - 1) := by
    have h := halfAsc_add_one (m - 1)
    rw [sub_add_cancel, Int.cast_sub, Int.cast_one] at h; linarith
  have hk : halfAsc k = ((k : ℚ) - 1 / 2) * halfAsc (k - 1) := by
    have h := halfAsc_add_one (k - 1)
    rw [sub_add_cancel, Int.cast_sub, Int.cast_one] at h; linarith
  have hk1 : halfAsc (k - 1) ≠ 0 := halfAsc_ne_zero (k - 1)
  have hmk : halfAsc (m - k) ≠ 0 := halfAsc_ne_zero (m - k)
  have hkhalf : (k : ℚ) - 1 / 2 ≠ 0 := intCast_sub_half_ne_zero k
  have hk2 : (k : ℚ) * 2 - 1 ≠ 0 := fun h0 => hkhalf (by linarith)
  rw [hm, hk]
  field_simp

/-- Right absorption identity
$(m - k - \tfrac{1}{2}) \begin{bmatrix} m \\ k \end{bmatrix} =
(m - \tfrac{1}{2}) \begin{bmatrix} m - 1 \\ k \end{bmatrix}$. -/
theorem halfBinom_absorption_right (m k : ℤ) :
    ((m : ℚ) - (k : ℚ) - 1 / 2) * halfBinom m k = ((m : ℚ) - 1 / 2) * halfBinom (m - 1) k := by
  have h := halfBinom_absorption_left m (m - k)
  rw [halfBinom_symm m k, show m - k - 1 = m - 1 - k by omega, halfBinom_symm (m - 1) k,
    Int.cast_sub] at h
  exact h

/-- Pascal-type recurrence for half-integer binomial coefficients:
$(m - 1) \begin{bmatrix} m \\ k \end{bmatrix} =
(m - \tfrac{1}{2}) \left(\begin{bmatrix} m - 1 \\ k \end{bmatrix} +
\begin{bmatrix} m - 1 \\ k - 1 \end{bmatrix}\right)$. -/
theorem halfBinom_pascal (m k : ℤ) :
    ((m : ℚ) - 1) * halfBinom m k =
      ((m : ℚ) - 1 / 2) * (halfBinom (m - 1) k + halfBinom (m - 1) (k - 1)) := by
  linear_combination halfBinom_absorption_right m k + halfBinom_absorption_left m k

/-- Symmetric half-integer falling-factorial absorption:
$$\begin{bmatrix} 2n \\ n - k \end{bmatrix} \langle n - \tfrac{1}{2} + k \rangle_\ell
\langle n - \tfrac{1}{2} - k \rangle_\ell =
\langle 2n - \tfrac{1}{2} \rangle_{2\ell}
\begin{bmatrix} 2n - 2\ell \\ n - \ell - k \end{bmatrix}.$$ -/
theorem descPochhammer_half_mul_halfBinom (n k : ℤ) (ℓ : ℕ) :
    halfBinom (2 * n) (n - k) *
        (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2 + (k : ℚ)) *
        (descPochhammer ℚ ℓ).eval ((n : ℚ) - 1 / 2 - (k : ℚ)) =
      (descPochhammer ℚ (2 * ℓ)).eval (2 * (n : ℚ) - 1 / 2) *
        halfBinom (2 * n - 2 * ℓ) (n - ℓ - k) := by
  rw [halfBinom_def, halfBinom_def, show 2 * n - (n - k) = n + k by omega,
    show 2 * n - 2 * (ℓ : ℤ) - (n - (ℓ : ℤ) - k) = n + k - (ℓ : ℤ) by omega]
  have h1 : (n : ℚ) - 1 / 2 + (k : ℚ) = ((n + k : ℤ) : ℚ) - 1 / 2 := by push_cast; ring
  have h2 : (n : ℚ) - 1 / 2 - (k : ℚ) = ((n - k : ℤ) : ℚ) - 1 / 2 := by push_cast; ring
  have h3 : 2 * (n : ℚ) - 1 / 2 = ((2 * n : ℤ) : ℚ) - 1 / 2 := by push_cast; ring
  rw [h1, h2, h3, descPochhammer_half_eq_div_halfAsc, descPochhammer_half_eq_div_halfAsc,
    descPochhammer_half_eq_div_halfAsc, show n - k - (ℓ : ℤ) = n - (ℓ : ℤ) - k by omega,
    Nat.cast_mul, Nat.cast_two]
  have ha1 : halfAsc (n - k) ≠ 0 := halfAsc_ne_zero _
  have ha2 : halfAsc (n + k) ≠ 0 := halfAsc_ne_zero _
  have ha3 : halfAsc (n - (ℓ : ℤ) - k) ≠ 0 := halfAsc_ne_zero _
  have ha4 : halfAsc (n + k - (ℓ : ℤ)) ≠ 0 := halfAsc_ne_zero _
  have ha5 : halfAsc (2 * n - 2 * (ℓ : ℤ)) ≠ 0 := halfAsc_ne_zero _
  field_simp

/-! ### Concrete benchmark evaluations -/

/-- Benchmark value $\sigma_{2,1}(3) = 3^2 + 2^2 = 13$. -/
theorem sigma_two_one_three : sigma 2 1 (3 : ℚ) = 13 := by
  have h1 := sigma_recurrence 1 0 (3 : ℚ)
  rw [sigma_zero_right, sigma_self] at h1
  norm_num at h1
  exact h1

/-- Benchmark central value $\begin{bmatrix} 4 \\ 2 \end{bmatrix} = \frac{35}{3}$. -/
theorem halfBinom_four_two : halfBinom 4 2 = 35 / 3 := by
  have h4 : halfBinom (4 : ℤ) (2 : ℤ) = halfBinom ((4 : ℕ) : ℤ) ((2 : ℕ) : ℤ) := rfl
  rw [h4, halfBinom_natCast_eq (by decide)]
  norm_num [ascPochhammer_succ_eval]

/-- Benchmark negative-index value $\begin{bmatrix} 2 \\ -1 \end{bmatrix} = -\frac{1}{5}$. -/
theorem halfBinom_two_neg_one : halfBinom 2 (-1) = -1 / 5 := by
  have h := halfBinom_neg_lower 2 1
  norm_num at h
  have h31 : halfBinom (3 : ℤ) (1 : ℤ) = halfBinom ((3 : ℕ) : ℤ) ((1 : ℕ) : ℤ) := rfl
  rw [h, h31, halfBinom_natCast_eq (by decide)]
  norm_num [ascPochhammer_succ_eval]

end

end Papers.arxiv_2603_25913
