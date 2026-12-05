module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. A. Garmanova, I. A. Sheipak, "On Sharp
   Estimates of Derivatives of Even Order", arXiv:2606.22646, https://arxiv.org/abs/2606.22646.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Algebra.Polynomial.Derivative

/-!
# Shifted Legendre Polynomials, Antiderivatives, Recurrences, and ODE on `[0, 1]`

Formalizes Section 2 of T. A. Garmanova and I. A. Sheipak, *On Sharp Estimates of Derivatives of
Even Order in Sobolev Spaces* (`arXiv:2606.22646`): the shifted Legendre polynomials `P_n` on
`[0, 1]`, their `m`-th antiderivatives `P_n^{(-m)}(x) = (n!)⁻¹ ((x² - x)^n)^{(n - m)}`,
reflection symmetry about `x = 1/2`, boundary vanishing of order `m` at `0` and `1`, exact degrees,
mixed index-shift recurrences, second-order linear differential equation, and three-term
antiderivative recurrence.

## Main declarations

* `Papers.arxiv_2606_22646.legendreUnit`, `Papers.arxiv_2606_22646.legendreUnit_def`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv`, `Papers.arxiv_2606_22646.legendreUnitDeriv_def`,
  `Papers.arxiv_2606_22646.legendreUnit_eq_rodrigues`,
  `Papers.arxiv_2606_22646.legendreUnit_zero`, `Papers.arxiv_2606_22646.legendreUnit_one`,
  `Papers.arxiv_2606_22646.degree_legendreUnit`,
  `Papers.arxiv_2606_22646.natDegree_legendreUnit`,
  `Papers.arxiv_2606_22646.legendreUnit_ne_zero`,
  `Papers.arxiv_2606_22646.legendreUnit_eval_one`,
  `Papers.arxiv_2606_22646.legendreUnit_eval_zero`.
* `Papers.arxiv_2606_22646.derivative_legendreUnitDeriv`,
  `Papers.arxiv_2606_22646.iterate_derivative_legendreUnitDeriv`,
  `Papers.arxiv_2606_22646.hasDerivAt_eval_legendreUnitDeriv`,
  `Papers.arxiv_2606_22646.iteratedDeriv_eval_legendreUnitDeriv`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_comp_one_sub_X`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_eval_one_sub`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_eval_half_eq_zero_of_odd`,
  `Papers.arxiv_2606_22646.legendreUnit_comp_one_sub_X`,
  `Papers.arxiv_2606_22646.legendreUnit_eval_one_sub`,
  `Papers.arxiv_2606_22646.pow_sub_dvd_legendreUnitDeriv`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_eval_zero_of_lt`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_eval_one_of_lt`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_eq_zero_of_gt`,
  `Papers.arxiv_2606_22646.leadingCoeff_legendreUnitDeriv`,
  `Papers.arxiv_2606_22646.natDegree_legendreUnitDeriv`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_ne_zero`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_zero_right`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_one_right`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_two_right`.
* `Papers.arxiv_2606_22646.legendreUnitDeriv_succ_one`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_succ_add_two`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_succ_k`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_ode_gen`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_ode_gen_eval`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_ode`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_ode_eval`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_mul_two_mul_two_add_one`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_antideriv_rec`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_sub_k`.

## Source correspondence

* `glob_max_1-ENG.tex` (`arXiv:2606.22646`):
  - `\eqref{eq:Leg}` (line 370), `\eqref{eq:LegPrim}` (line 376): `legendreUnit`,
    `legendreUnitDeriv`, `legendreUnit_eq_rodrigues`.
  - Section 2, Lemma 1 (`\eqref{eq:Pder1}`–`\eqref{eq:Pder2}`, lines 389–419):
    `legendreUnitDeriv_succ_one`, `legendreUnitDeriv_succ_add_two`, `legendreUnitDeriv_succ_k`.
  - Section 2, Lemma 2 (`\label{lem:Pdifur}`, `\eqref{eq:Pdifur}`, lines 421–476):
    `legendreUnitDeriv_ode_gen`, `legendreUnitDeriv_ode`.
  - Section 2, Lemma 3 (`\eqref{eq:Prec}`, `\eqref{eq:Pprimk}`, lines 481–525):
    `legendreUnitDeriv_mul_two_mul_two_add_one`, `legendreUnitDeriv_antideriv_rec`,
    `legendreUnitDeriv_sub_k`.
  - Section 3 derivative expressions (lines 559–568, 648–650): `legendreUnitDeriv_zero_right`,
    `legendreUnitDeriv_one_right`, `legendreUnitDeriv_two_right`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Polynomial PaperLib.Polynomial
open scoped Nat

namespace Papers.arxiv_2606_22646

section DefinitionsAndBasic

/-- The `n`-th shifted Legendre polynomial on `[0, 1]`, given by `P_n(2 X - 1) ∈ ℝ[X]`. -/
def legendreUnit (n : ℕ) : ℝ[X] := ((legendre n).map (algebraMap ℚ ℝ)).comp (C 2 * X - 1)

/-- Definitional expansion of `legendreUnit`. -/
theorem legendreUnit_def (n : ℕ) :
    legendreUnit n = ((legendre n).map (algebraMap ℚ ℝ)).comp (C 2 * X - 1) := by rfl

/-- The `r`-th derivative of `(X² - X)ⁿ / n!` in `ℝ[X]`. For `r = n - m` (`m ≤ n`), this is the
`m`-th antiderivative `P_n^{(-m)}` of `legendreUnit n`. -/
def legendreUnitDeriv (n r : ℕ) : ℝ[X] :=
  C ((n ! : ℝ)⁻¹) * derivative^[r] ((X ^ 2 - X : ℝ[X]) ^ n)

/-- Definitional expansion of `legendreUnitDeriv`. -/
theorem legendreUnitDeriv_def (n r : ℕ) :
    legendreUnitDeriv n r = C ((n ! : ℝ)⁻¹) * derivative^[r] ((X ^ 2 - X : ℝ[X]) ^ n) := by rfl

private lemma two_mul_X_sub_one_eq : (C 2 * X - 1 : ℝ[X]) = C 2 * X + C (-1) := by
  rw [map_neg, map_one, sub_eq_add_neg]

private lemma X_sq_sub_one_comp_two_mul_X_sub_one :
    (X ^ 2 - 1 : ℝ[X]).comp (C 2 * X - 1) = C 4 * (X ^ 2 - X) := by
  simp only [sub_comp, pow_comp, X_comp, one_comp, C_ofNat]; ring

private lemma X_sq_sub_X_comp_one_sub_X : (X ^ 2 - X : ℝ[X]).comp (1 - X) = X ^ 2 - X := by
  simp only [sub_comp, pow_comp, X_comp]; ring

private lemma natDegree_two_mul_X_sub_one : (C 2 * X - 1 : ℝ[X]).natDegree = 1 := by
  rw [two_mul_X_sub_one_eq, natDegree_add_C, natDegree_C_mul_X _ (by norm_num)]

private lemma degree_two_mul_X_sub_one : (C 2 * X - 1 : ℝ[X]).degree = 1 := by
  have hne : (C 2 * X - 1 : ℝ[X]) ≠ 0 := fun h0 ↦ by have := congrArg (eval 0) h0; simp at this
  rw [degree_eq_natDegree hne, natDegree_two_mul_X_sub_one]; rfl

private lemma derivative_X_sq_sub_X : derivative (X ^ 2 - X : ℝ[X]) = C 2 * X - 1 := by
  rw [derivative_sub, derivative_X_sq, derivative_X, C_ofNat]

private lemma derivative_two_mul_X_sub_one : derivative (C 2 * X - 1 : ℝ[X]) = C 2 := by
  rw [derivative_sub, derivative_C_mul, derivative_X, derivative_one, mul_one, sub_zero]

private lemma two_mul_X_sub_one_sq : (C 2 * X - 1 : ℝ[X]) ^ 2 = C 4 * (X ^ 2 - X) + 1 := by
  simp only [C_ofNat]; ring

private lemma iteratedDeriv_eval (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t ↦ p.eval t) x = (derivative^[k] p).eval x := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih]; congr 1; ext t; exact p.deriv

/-- Derivative step for `legendreUnitDeriv`: `(P_n^{(r - n)})' = P_n^{(r + 1 - n)}`. -/
@[simp]
theorem derivative_legendreUnitDeriv (n r : ℕ) :
    derivative (legendreUnitDeriv n r) = legendreUnitDeriv n (r + 1) := by
  rw [legendreUnitDeriv_def, legendreUnitDeriv_def, derivative_C_mul, Function.iterate_succ_apply']

/-- Iterated polynomial derivative of `legendreUnitDeriv`. -/
theorem iterate_derivative_legendreUnitDeriv (n r k : ℕ) :
    derivative^[k] (legendreUnitDeriv n r) = legendreUnitDeriv n (r + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, derivative_legendreUnitDeriv, add_assoc]

/-- Pointwise `HasDerivAt` for the evaluation function of `legendreUnitDeriv n r`. -/
theorem hasDerivAt_eval_legendreUnitDeriv (n r : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ (legendreUnitDeriv n r).eval t)
      ((legendreUnitDeriv n (r + 1)).eval x) x := by
  rw [← derivative_legendreUnitDeriv]; exact (legendreUnitDeriv n r).hasDerivAt x

/-- Pointwise `k`-th analytic derivative of `t ↦ (legendreUnitDeriv n r).eval t`. -/
theorem iteratedDeriv_eval_legendreUnitDeriv (n r k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t ↦ (legendreUnitDeriv n r).eval t) x =
      (legendreUnitDeriv n (r + k)).eval x := by
  rw [iteratedDeriv_eval, iterate_derivative_legendreUnitDeriv]

/-- **Rodrigues formula** for shifted `[0, 1]` Legendre polynomials:
`legendreUnit n = legendreUnitDeriv n n`. -/
theorem legendreUnit_eq_rodrigues (n : ℕ) : legendreUnit n = legendreUnitDeriv n n := by
  have hrod := congrArg (Polynomial.map (algebraMap ℚ ℝ)) (legendre_eq_rodrigues n)
  rw [Polynomial.map_mul, Polynomial.map_C, map_inv₀, map_mul, map_pow, map_ofNat,
    map_natCast, ← iterate_derivative_map, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_pow, map_X, Polynomial.map_one] at hrod
  have hlin := ((X ^ 2 - 1 : ℝ[X]) ^ n).iterate_derivative_comp_C_mul_X_add_C 2 (-1) n
  rw [← two_mul_X_sub_one_eq, pow_comp, X_sq_sub_one_comp_two_mul_X_sub_one, mul_pow,
    ← map_pow, iterate_derivative_C_mul] at hlin
  rw [legendreUnit_def, hrod, mul_comp, C_comp, legendreUnitDeriv_def]
  have h2pow : (C ((2 : ℝ) ^ n * (n ! : ℝ))⁻¹ : ℝ[X]) * C ((2 : ℝ) ^ n) = C ((n ! : ℝ)⁻¹) := by
    rw [← C_mul]; congr 1
    field_simp [pow_ne_zero n (two_ne_zero' ℝ), Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  have h4pow : (C ((4 : ℝ) ^ n) : ℝ[X]) = C ((2 : ℝ) ^ n) * C ((2 : ℝ) ^ n) := by
    rw [← C_mul]; congr 1
    rw [show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← mul_pow]; norm_num]
  refine mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero n (two_ne_zero' ℝ))) ?_
  calc C ((2 : ℝ) ^ n) * (C ((2 ^ n * (n ! : ℝ))⁻¹) *
        (derivative^[n] ((X ^ 2 - 1 : ℝ[X]) ^ n)).comp (C 2 * X - 1))
      = C ((2 ^ n * (n ! : ℝ))⁻¹) *
          (C ((2 : ℝ) ^ n) * (derivative^[n] ((X ^ 2 - 1 : ℝ[X]) ^ n)).comp (C 2 * X - 1)) := by
        ring
    _ = C ((2 ^ n * (n ! : ℝ))⁻¹) * (C ((4 : ℝ) ^ n) * derivative^[n] ((X ^ 2 - X) ^ n)) := by
        rw [hlin]
    _ = C ((2 : ℝ) ^ n) * (C ((n ! : ℝ)⁻¹) * derivative^[n] ((X ^ 2 - X) ^ n)) := by
        rw [h4pow]
        calc C ((2 ^ n * (n ! : ℝ))⁻¹) *
              (C ((2 : ℝ) ^ n) * C ((2 : ℝ) ^ n) * derivative^[n] ((X ^ 2 - X) ^ n))
            = (C ((2 ^ n * (n ! : ℝ))⁻¹) * C ((2 : ℝ) ^ n)) *
                C ((2 : ℝ) ^ n) * derivative^[n] ((X ^ 2 - X) ^ n) := by ring
          _ = C ((2 : ℝ) ^ n) * (C ((n ! : ℝ)⁻¹) * derivative^[n] ((X ^ 2 - X) ^ n)) := by
              rw [h2pow]; ring

/-- Degree-`0` shifted Legendre polynomial: `legendreUnit 0 = 1`. -/
@[simp, grind =]
theorem legendreUnit_zero : legendreUnit 0 = 1 := by simp [legendreUnit_def]

/-- Degree-`1` shifted Legendre polynomial: `legendreUnit 1 = C 2 * X - 1`. -/
theorem legendreUnit_one : legendreUnit 1 = C 2 * X - 1 := by simp [legendreUnit_def]

/-- Degree of `legendreUnit n` in `WithBot ℕ` is `n`. -/
@[simp]
theorem degree_legendreUnit (n : ℕ) : (legendreUnit n).degree = n := by
  rw [legendreUnit_def, degree_comp (by rw [degree_two_mul_X_sub_one]; exact zero_lt_one),
    degree_map_legendre, degree_two_mul_X_sub_one, mul_one]

/-- Natural degree of `legendreUnit n` is `n`. -/
@[simp]
theorem natDegree_legendreUnit (n : ℕ) : (legendreUnit n).natDegree = n := by
  rw [legendreUnit_def, natDegree_comp, natDegree_map_legendre, natDegree_two_mul_X_sub_one,
    mul_one]

/-- Every shifted Legendre polynomial `legendreUnit n` is nonzero. -/
@[simp]
theorem legendreUnit_ne_zero (n : ℕ) : legendreUnit n ≠ 0 := fun h0 ↦ by
  have hdeg := degree_legendreUnit n; rw [h0, degree_zero] at hdeg; exact absurd hdeg (by simp)

/-- Endpoint value of `legendreUnit n` at `1`: `(legendreUnit n).eval 1 = 1`. -/
@[simp]
theorem legendreUnit_eval_one (n : ℕ) : (legendreUnit n).eval 1 = 1 := by
  rw [legendreUnit_def, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one,
    show (2 : ℝ) * 1 - 1 = 1 by norm_num, ← eval₂_eq_eval_map, ← aeval_def]; simp

/-- Endpoint value of `legendreUnit n` at `0`: `(legendreUnit n).eval 0 = (-1) ^ n`. -/
@[simp]
theorem legendreUnit_eval_zero (n : ℕ) : (legendreUnit n).eval 0 = (-1 : ℝ) ^ n := by
  rw [legendreUnit_def, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one, mul_zero,
    zero_sub, ← eval₂_eq_eval_map, ← aeval_def]; simp

end DefinitionsAndBasic

section SymmetryBoundaryDegreeAndSmallOrders

private lemma comp_reflection_sign {p : ℝ[X]} {c : ℝ} {r : ℕ} (q : ℝ[X])
    (h : derivative^[r] p = C ((-1 : ℝ) ^ r) * (derivative^[r] p).comp q) :
    (C c * derivative^[r] p).comp q = C ((-1 : ℝ) ^ r) * (C c * derivative^[r] p) := by
  have hsign : C ((-1 : ℝ) ^ r) * C ((-1 : ℝ) ^ r) = 1 := by rw [← C_mul, ← mul_pow]; norm_num
  have hmul := congrArg (C ((-1 : ℝ) ^ r) * C c * ·) h
  rw [mul_assoc (C ((-1 : ℝ) ^ r)) (C c) (C ((-1 : ℝ) ^ r) * _),
    show C c * (C ((-1 : ℝ) ^ r) * (derivative^[r] p).comp q) =
      C ((-1 : ℝ) ^ r) * ((C c * derivative^[r] p).comp q) by
      rw [mul_comp, C_comp, mul_left_comm],
    ← mul_assoc (C ((-1 : ℝ) ^ r)), hsign, one_mul, mul_assoc] at hmul
  exact hmul.symm

/-- Reflection symmetry of `legendreUnitDeriv n r` on `[0, 1]`:
`(legendreUnitDeriv n r).comp (1 - X) = C ((-1) ^ r) * legendreUnitDeriv n r`. -/
theorem legendreUnitDeriv_comp_one_sub_X (n r : ℕ) :
    (legendreUnitDeriv n r).comp (1 - X) = C ((-1 : ℝ) ^ r) * legendreUnitDeriv n r := by
  have h := iterate_derivative_comp_one_sub_X ((X ^ 2 - X : ℝ[X]) ^ n) r
  rw [pow_comp, X_sq_sub_X_comp_one_sub_X, show (-1 : ℝ[X]) ^ r = C ((-1 : ℝ) ^ r) by simp] at h
  rw [legendreUnitDeriv_def]; exact comp_reflection_sign (1 - X) h

/-- Pointwise reflection symmetry of `legendreUnitDeriv n r` about `1 / 2`. -/
theorem legendreUnitDeriv_eval_one_sub (n r : ℕ) (x : ℝ) :
    (legendreUnitDeriv n r).eval (1 - x) = (-1 : ℝ) ^ r * (legendreUnitDeriv n r).eval x := by
  simpa [eval_comp] using congrArg (eval x) (legendreUnitDeriv_comp_one_sub_X n r)

/-- Any odd-order derivative `legendreUnitDeriv n r` vanishes at the midpoint `1 / 2`. -/
theorem legendreUnitDeriv_eval_half_eq_zero_of_odd {r : ℕ} (hr : Odd r) (n : ℕ) :
    (legendreUnitDeriv n r).eval (1 / 2) = 0 := by
  have h := legendreUnitDeriv_eval_one_sub n r (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hr.neg_one_pow, neg_one_mul] at h; linarith

/-- Reflection symmetry of `legendreUnit n` on `[0, 1]`. -/
theorem legendreUnit_comp_one_sub_X (n : ℕ) :
    (legendreUnit n).comp (1 - X) = C ((-1 : ℝ) ^ n) * legendreUnit n := by
  rw [legendreUnit_eq_rodrigues, legendreUnitDeriv_comp_one_sub_X]

/-- Pointwise reflection symmetry of `legendreUnit n` about `1 / 2`. -/
theorem legendreUnit_eval_one_sub (n : ℕ) (x : ℝ) :
    (legendreUnit n).eval (1 - x) = (-1 : ℝ) ^ n * (legendreUnit n).eval x := by
  simpa [eval_comp] using congrArg (eval x) (legendreUnit_comp_one_sub_X n)

/-- Boundary factor divisibility: `(X² - X)^(n - r) ∣ legendreUnitDeriv n r`. -/
theorem pow_sub_dvd_legendreUnitDeriv (n r : ℕ) :
    (X ^ 2 - X : ℝ[X]) ^ (n - r) ∣ legendreUnitDeriv n r :=
  legendreUnitDeriv_def n r ▸
    dvd_mul_of_dvd_right (pow_sub_dvd_iterate_derivative_pow (X ^ 2 - X : ℝ[X]) n r) _

/-- For `r < n`, `(legendreUnitDeriv n r).eval 0 = 0`. -/
theorem legendreUnitDeriv_eval_zero_of_lt {n r : ℕ} (hr : r < n) :
    (legendreUnitDeriv n r).eval 0 = 0 := by
  rcases pow_sub_dvd_legendreUnitDeriv n r with ⟨_, hq⟩
  simpa [Nat.sub_ne_zero_of_lt hr] using congrArg (eval 0) hq

/-- For `r < n`, `(legendreUnitDeriv n r).eval 1 = 0`. -/
theorem legendreUnitDeriv_eval_one_of_lt {n r : ℕ} (hr : r < n) :
    (legendreUnitDeriv n r).eval 1 = 0 := by
  rcases pow_sub_dvd_legendreUnitDeriv n r with ⟨_, hq⟩
  simpa [Nat.sub_ne_zero_of_lt hr] using congrArg (eval 1) hq

private lemma monic_X_sq_sub_X : (X ^ 2 - X : ℝ[X]).Monic := monic_X_pow_sub (by simp)

private lemma natDegree_X_sq_sub_X_pow (n : ℕ) : ((X ^ 2 - X : ℝ[X]) ^ n).natDegree = 2 * n := by
  have h1 : (X ^ 2 - X : ℝ[X]).natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  rw [monic_X_sq_sub_X.natDegree_pow, h1, mul_comm]

private lemma natDegree_iterate_derivative_eq (p : ℝ[X]) (r : ℕ) :
    (derivative^[r] p).natDegree = p.natDegree - r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply', natDegree_derivative, ih, Nat.sub_sub]

private lemma leadingCoeff_iterate_derivative {p : ℝ[X]} :
    ∀ (r : ℕ), r ≤ p.natDegree →
      (derivative^[r] p).leadingCoeff = (p.natDegree.descFactorial r : ℝ) * p.leadingCoeff
  | 0, _ => by simp
  | r + 1, hr => by
    rw [Function.iterate_succ_apply', leadingCoeff_derivative, natDegree_iterate_derivative_eq,
      leadingCoeff_iterate_derivative r (by omega), Nat.descFactorial_succ, Nat.cast_mul]; ring

/-- Vanishing of `legendreUnitDeriv n r` above the polynomial degree (`2 * n < r`). -/
theorem legendreUnitDeriv_eq_zero_of_gt {n r : ℕ} (hr : 2 * n < r) :
    legendreUnitDeriv n r = 0 := by
  rw [legendreUnitDeriv_def, iterate_derivative_eq_zero
    (by rw [natDegree_X_sq_sub_X_pow]; exact hr), mul_zero]

/-- Leading coefficient of `legendreUnitDeriv n r` for `r ≤ 2 * n`. -/
theorem leadingCoeff_legendreUnitDeriv {n r : ℕ} (hr : r ≤ 2 * n) :
    (legendreUnitDeriv n r).leadingCoeff = ((2 * n).descFactorial r : ℝ) / (n ! : ℝ) := by
  rw [legendreUnitDeriv_def, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_iterate_derivative r (by rw [natDegree_X_sq_sub_X_pow]; exact hr),
    natDegree_X_sq_sub_X_pow, (monic_X_sq_sub_X.pow n).leadingCoeff, mul_one, div_eq_inv_mul]

/-- Exact natural degree of `legendreUnitDeriv n r` for all `n, r : ℕ`. -/
theorem natDegree_legendreUnitDeriv (n r : ℕ) :
    (legendreUnitDeriv n r).natDegree = 2 * n - r := by
  rw [legendreUnitDeriv_def,
    natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)),
    natDegree_iterate_derivative_eq, natDegree_X_sq_sub_X_pow]

/-- Nonvanishing of `legendreUnitDeriv n r` for `r ≤ 2 * n`. -/
theorem legendreUnitDeriv_ne_zero {n r : ℕ} (hr : r ≤ 2 * n) :
    legendreUnitDeriv n r ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_legendreUnitDeriv hr]
  exact div_ne_zero (Nat.cast_ne_zero.mpr ((Nat.descFactorial_pos).mpr hr).ne')
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

/-- Zero-order formula: `legendreUnitDeriv n 0 = C ((n!)⁻¹) * (X² - X)ⁿ`. -/
theorem legendreUnitDeriv_zero_right (n : ℕ) :
    legendreUnitDeriv n 0 = C ((n ! : ℝ)⁻¹) * (X ^ 2 - X) ^ n := by simp [legendreUnitDeriv_def]

/-- First-order formula for `1 ≤ n`:
`legendreUnitDeriv n 1 = C (((n - 1)!)⁻¹) * (X² - X)^(n - 1) * (C 2 * X - 1)`. -/
theorem legendreUnitDeriv_one_right {n : ℕ} (hn : 1 ≤ n) :
    legendreUnitDeriv n 1 =
      C (((n - 1)! : ℝ)⁻¹) * (X ^ 2 - X) ^ (n - 1) * (C 2 * X - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [legendreUnitDeriv_def, Function.iterate_one, derivative_pow_succ, derivative_X_sq_sub_X,
    Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : (C ((((m : ℝ) + 1) * (m ! : ℝ))⁻¹) : ℝ[X]) * C ((m : ℝ) + 1) = C ((m ! : ℝ)⁻¹) := by
    rw [← C_mul]; congr 1; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
  linear_combination ((X ^ 2 - X : ℝ[X]) ^ m * (C 2 * X - 1)) * h1

/-- Second-order formula for `2 ≤ n`:
`legendreUnitDeriv n 2 = C (((n - 1)!)⁻¹) * (X² - X)^(n - 2) * (C (4n - 2) * (X² - X) + C (n - 1))`.
-/
theorem legendreUnitDeriv_two_right {n : ℕ} (hn : 2 ≤ n) :
    legendreUnitDeriv n 2 =
      C (((n - 1)! : ℝ)⁻¹) * (X ^ 2 - X) ^ (n - 2) *
        (C (2 * (2 * (n : ℝ) - 1)) * (X ^ 2 - X) + C ((n : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← derivative_legendreUnitDeriv, legendreUnitDeriv_one_right (by omega),
    show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, derivative_mul,
    derivative_C_mul, derivative_pow_succ, derivative_X_sq_sub_X, derivative_two_mul_X_sub_one,
    show (C (((m + 1)! : ℝ)⁻¹) * (C ((m : ℝ) + 1) * (X ^ 2 - X) ^ m * (C 2 * X - 1))) *
        (C 2 * X - 1) + C (((m + 1)! : ℝ)⁻¹) * (X ^ 2 - X) ^ (m + 1) * C 2 =
      C (((m + 1)! : ℝ)⁻¹) * (X ^ 2 - X) ^ m *
        (C ((m : ℝ) + 1) * (C 2 * X - 1) ^ 2 + C 2 * (X ^ 2 - X)) by rw [pow_succ']; ring,
    two_mul_X_sub_one_sq,
    show C (2 * (2 * ((m + 2 : ℕ) : ℝ) - 1)) = C (4 * (m : ℝ) + 6) by congr 1; push_cast; ring,
    show C (((m + 2 : ℕ) : ℝ) - 1) = C ((m : ℝ) + 1) by congr 1; push_cast; ring]
  simp only [C_add, C_mul, C_ofNat, C_1]; ring

end SymmetryBoundaryDegreeAndSmallOrders

section Section2RecurrencesAndODE

private lemma iterate_derivative_mul_two_mul_X_sub_one (p : ℝ[X]) (m : ℕ) :
    derivative^[m + 1] (p * (C 2 * X - 1)) =
      (C 2 * X - 1) * derivative^[m + 1] p + C (2 * ((m : ℝ) + 1)) * derivative^[m] p := by
  induction m with
  | zero =>
    rw [Function.iterate_one, derivative_mul, derivative_two_mul_X_sub_one]
    simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_add, mul_one]; ring
  | succ m ih =>
    rw [Function.iterate_succ_apply' (f := derivative) (m + 1), ih, derivative_add,
      derivative_mul, derivative_two_mul_X_sub_one, derivative_C_mul,
      ← Function.iterate_succ_apply' derivative, ← Function.iterate_succ_apply' derivative,
      show C (2 * (((m + 1 : ℕ) : ℝ) + 1)) = C (2 * ((m : ℝ) + 1)) + C 2 by
        rw [← C_add]; congr 1; push_cast; ring]; ring

/-- First-step index shift for `legendreUnitDeriv`:
`legendreUnitDeriv (n + 1) 1 = (C 2 * X - 1) * legendreUnitDeriv n 0`. -/
theorem legendreUnitDeriv_succ_one (n : ℕ) :
    legendreUnitDeriv (n + 1) 1 = (C 2 * X - 1) * legendreUnitDeriv n 0 := by
  rw [legendreUnitDeriv_one_right (Nat.succ_pos n), legendreUnitDeriv_zero_right, Nat.succ_sub_one]
  ring

/-- Mixed recurrence for shifted Legendre antiderivatives:
`P_{n+1}^{(r - n + 1)} = 2(r + 1) P_n^{(r - n)} + (2X - 1) P_n^{(r - n + 1)}`. -/
theorem legendreUnitDeriv_succ_add_two (n r : ℕ) :
    legendreUnitDeriv (n + 1) (r + 2) =
      C (2 * ((r : ℝ) + 1)) * legendreUnitDeriv n r +
        (C 2 * X - 1) * legendreUnitDeriv n (r + 1) := by
  rw [show r + 2 = 1 + (r + 1) by omega, ← iterate_derivative_legendreUnitDeriv,
    legendreUnitDeriv_succ_one, mul_comm (C 2 * X - 1),
    iterate_derivative_mul_two_mul_X_sub_one, iterate_derivative_legendreUnitDeriv,
    iterate_derivative_legendreUnitDeriv, zero_add, zero_add]; ring

/-- Pointwise evaluation form of the mixed recurrence `legendreUnitDeriv_succ_add_two`. -/
theorem legendreUnitDeriv_succ_k (n k : ℕ) (x : ℝ) :
    (legendreUnitDeriv (n + 1) (k + 2)).eval x =
      2 * ((k : ℝ) + 1) * (legendreUnitDeriv n k).eval x +
        (2 * x - 1) * (legendreUnitDeriv n (k + 1)).eval x := by
  simpa only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one]
    using congrArg (eval x) (legendreUnitDeriv_succ_add_two n k)

private lemma X_sq_sub_X_mul_derivative_two_right (m : ℕ) :
    (X ^ 2 - X : ℝ[X]) * derivative ((X ^ 2 - X : ℝ[X]) ^ m * (C 2 * X - 1)) =
      C (m : ℝ) * (X ^ 2 - X) ^ m * (C 4 * (X ^ 2 - X) + 1) +
        C 2 * (X ^ 2 - X) ^ (m + 1) := by
  rw [derivative_mul, derivative_two_mul_X_sub_one]
  cases m with
  | zero => simp; ring
  | succ k =>
    rw [derivative_pow_succ, derivative_X_sq_sub_X, Nat.cast_succ,
      show (X ^ 2 - X : ℝ[X]) *
          ((C ((k : ℝ) + 1) * (X ^ 2 - X) ^ k * (C 2 * X - 1)) * (C 2 * X - 1) +
            (X ^ 2 - X) ^ (k + 1) * C 2) =
        C ((k : ℝ) + 1) * (X ^ 2 - X) ^ (k + 1) * (C 2 * X - 1) ^ 2 +
          C 2 * (X ^ 2 - X) ^ (k + 1 + 1) by rw [pow_succ', pow_succ']; ring,
      two_mul_X_sub_one_sq]

/-- Second-order linear differential equation for `legendreUnitDeriv n r` at arbitrary `n, r : ℕ`:
`(X - X²) P_n^{(r - n + 2)} + (n - r - 1)(2X - 1) P_n^{(r - n + 1)} +
  (2n - r)(r + 1) P_n^{(r - n)} = 0`. -/
theorem legendreUnitDeriv_ode_gen (n r : ℕ) :
    (X - X ^ 2) * legendreUnitDeriv n (r + 2) +
      C ((n : ℝ) - r - 1) * (C 2 * X - 1) * legendreUnitDeriv n (r + 1) +
      C ((2 * (n : ℝ) - r) * ((r : ℝ) + 1)) * legendreUnitDeriv n r = 0 := by
  induction r with
  | zero =>
    cases n with
    | zero => simp [legendreUnitDeriv_def]
    | succ m =>
      simp only [Nat.cast_zero, sub_zero, zero_add, mul_one]
      rw [legendreUnitDeriv_def, legendreUnitDeriv_def, legendreUnitDeriv_def,
        Function.iterate_zero_apply, Function.iterate_one, Function.iterate_succ_apply',
        Function.iterate_one, derivative_pow_succ, derivative_X_sq_sub_X,
        mul_assoc (C ((m : ℝ) + 1)), derivative_C_mul,
        show (X - X ^ 2 : ℝ[X]) *
            (C (((m + 1 : ℕ)! : ℝ)⁻¹) * (C ((m : ℝ) + 1) *
              derivative ((X ^ 2 - X : ℝ[X]) ^ m * (C 2 * X - 1)))) =
          -(C (((m + 1 : ℕ)! : ℝ)⁻¹) * C ((m : ℝ) + 1) *
            ((X ^ 2 - X : ℝ[X]) * derivative ((X ^ 2 - X : ℝ[X]) ^ m * (C 2 * X - 1)))) by ring,
        X_sq_sub_X_mul_derivative_two_right]
      simp only [Nat.cast_add, Nat.cast_one, C_add, C_sub, C_mul, C_ofNat, C_1]; ring
  | succ r ih =>
    have hder := congrArg derivative ih
    rw [derivative_zero, derivative_add, derivative_add, derivative_mul,
      mul_assoc (C ((n : ℝ) - r - 1)), derivative_C_mul, derivative_mul, derivative_C_mul,
      derivative_legendreUnitDeriv, derivative_legendreUnitDeriv, derivative_legendreUnitDeriv,
      derivative_two_mul_X_sub_one,
      show derivative (X - X ^ 2 : ℝ[X]) = -(C 2 * X - 1) by
        rw [derivative_sub, derivative_X, derivative_X_sq, C_ofNat]; ring] at hder
    simp only [Nat.cast_add, Nat.cast_one, C_add, C_sub, C_mul, C_ofNat, C_1] at hder ⊢
    linear_combination hder

/-- Pointwise evaluation form of `legendreUnitDeriv_ode_gen`. -/
theorem legendreUnitDeriv_ode_gen_eval (n r : ℕ) (x : ℝ) :
    (x - x ^ 2) * (legendreUnitDeriv n (r + 2)).eval x +
      ((n : ℝ) - r - 1) * (2 * x - 1) * (legendreUnitDeriv n (r + 1)).eval x +
      (2 * (n : ℝ) - r) * ((r : ℝ) + 1) * (legendreUnitDeriv n r).eval x = 0 := by
  simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero]
    using congrArg (eval x) (legendreUnitDeriv_ode_gen n r)

/-- Second-order ODE satisfied by the `m`-th antiderivative `P_n^{(-m)}` for `m ≤ n`:
`(X - X²) y'' + (m - 1)(2X - 1) y' + (n + m)(n - m + 1) y = 0`. -/
theorem legendreUnitDeriv_ode {n m : ℕ} (hm : m ≤ n) :
    (X - X ^ 2) * legendreUnitDeriv n (n - m + 2) +
      C ((m : ℝ) - 1) * (C 2 * X - 1) * legendreUnitDeriv n (n - m + 1) +
      C (((n : ℝ) + m) * ((n : ℝ) - m + 1)) * legendreUnitDeriv n (n - m) = 0 := by
  have h := legendreUnitDeriv_ode_gen n (n - m)
  rwa [Nat.cast_sub hm, show (n : ℝ) - ((n : ℝ) - m) - 1 = (m : ℝ) - 1 by ring,
    show (2 * (n : ℝ) - ((n : ℝ) - m)) * (((n : ℝ) - m) + 1) =
      ((n : ℝ) + m) * ((n : ℝ) - m + 1) by ring] at h

/-- Pointwise evaluation form of `legendreUnitDeriv_ode` for `m ≤ n`. -/
theorem legendreUnitDeriv_ode_eval {n m : ℕ} (hm : m ≤ n) (x : ℝ) :
    (x - x ^ 2) * (legendreUnitDeriv n (n - m + 2)).eval x +
      ((m : ℝ) - 1) * (2 * x - 1) * (legendreUnitDeriv n (n - m + 1)).eval x +
      ((n : ℝ) + m) * ((n : ℝ) - m + 1) * (legendreUnitDeriv n (n - m)).eval x = 0 := by
  simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero]
    using congrArg (eval x) (legendreUnitDeriv_ode hm)

/-- Three-term antiderivative difference identity for `1 ≤ n` and arbitrary derivative order `r`:
`2(2n + 1) P_n^{(r - n)} = P_{n+1}^{(r - n + 1)} - P_{n-1}^{(r - n + 1)}`. -/
theorem legendreUnitDeriv_mul_two_mul_two_add_one {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    C (2 * (2 * (n : ℝ) + 1)) * legendreUnitDeriv n r =
      legendreUnitDeriv (n + 1) (r + 2) - legendreUnitDeriv (n - 1) r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have hbase : legendreUnitDeriv (m + 2) 2 =
      C (2 * (2 * (((m + 1 : ℕ) : ℝ)) + 1)) * legendreUnitDeriv (m + 1) 0 +
        legendreUnitDeriv m 0 := by
    rw [legendreUnitDeriv_two_right (by omega), legendreUnitDeriv_zero_right,
      legendreUnitDeriv_zero_right, show m + 2 - 1 = m + 1 by omega,
      show m + 2 - 2 = m by omega,
      show C (2 * (2 * ((m + 2 : ℕ) : ℝ) - 1)) * (X ^ 2 - X) + C (((m + 2 : ℕ) : ℝ) - 1) =
        C (2 * (2 * ((m + 1 : ℕ) : ℝ) + 1)) * (X ^ 2 - X) + C ((m : ℝ) + 1) by
        rw [show C (2 * (2 * ((m + 2 : ℕ) : ℝ) - 1)) = C (2 * (2 * ((m + 1 : ℕ) : ℝ) + 1)) by
              congr 1; push_cast; ring,
          show C (((m + 2 : ℕ) : ℝ) - 1) = C ((m : ℝ) + 1) by congr 1; push_cast; ring],
      mul_add,
      show (C (((m + 1)! : ℝ)⁻¹) : ℝ[X]) = C (((m : ℝ) + 1)⁻¹) * C ((m ! : ℝ)⁻¹) by
        rw [← C_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv],
      show (C (((m : ℝ) + 1)⁻¹) * C ((m ! : ℝ)⁻¹) : ℝ[X]) * (X ^ 2 - X) ^ m * C ((m : ℝ) + 1) =
        C ((m ! : ℝ)⁻¹) * (X ^ 2 - X) ^ m by
        rw [show (C (((m : ℝ) + 1)⁻¹) * C ((m ! : ℝ)⁻¹) : ℝ[X]) * (X ^ 2 - X) ^ m *
              C ((m : ℝ) + 1) =
            (C (((m : ℝ) + 1)⁻¹) * C ((m : ℝ) + 1)) * (C ((m ! : ℝ)⁻¹) * (X ^ 2 - X) ^ m) by ring,
          ← C_mul, inv_mul_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0), C_1, one_mul],
      pow_succ']; ring
  have hiter := congrArg (derivative^[r]) hbase
  rw [iterate_map_add derivative r, iterate_derivative_C_mul,
    iterate_derivative_legendreUnitDeriv, iterate_derivative_legendreUnitDeriv,
    iterate_derivative_legendreUnitDeriv, zero_add, add_comm 2 r] at hiter
  rw [show m + 1 + 1 = m + 2 by omega]; linear_combination -hiter

/-- Antiderivative difference identity for `1 ≤ n` and `m ≤ n`:
`2(2n + 1) P_n^{(-m)} = P_{n+1}^{(-m+1)} - P_{n-1}^{(-m+1)}`. -/
theorem legendreUnitDeriv_antideriv_rec {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) :
    C (2 * (2 * (n : ℝ) + 1)) * legendreUnitDeriv n (n - m) =
      legendreUnitDeriv (n + 1) (n + 2 - m) - legendreUnitDeriv (n - 1) (n - m) := by
  rw [show n + 2 - m = n - m + 2 by omega]
  exact legendreUnitDeriv_mul_two_mul_two_add_one hn (n - m)

/-- Specialization of the antiderivative difference identity to `m = n - k` for `k < n`:
`2(2n + 1) P_n^{(k - n)} = P_{n+1}^{(k - n + 1)} - P_{n-1}^{(k - n + 1)}`. -/
theorem legendreUnitDeriv_sub_k {n k : ℕ} (hk : k < n) :
    C (2 * (2 * (n : ℝ) + 1)) * legendreUnitDeriv n k =
      legendreUnitDeriv (n + 1) (k + 2) - legendreUnitDeriv (n - 1) k :=
  legendreUnitDeriv_mul_two_mul_two_add_one (by omega) k

end Section2RecurrencesAndODE

end Papers.arxiv_2606_22646
