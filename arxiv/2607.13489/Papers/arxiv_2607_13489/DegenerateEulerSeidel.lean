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

public import Papers.arxiv_2607_13489.DegenerateMorganVoyce

/-!
# Low-Degree Values and Degenerate Euler–Seidel Matrix for $L_{n,\lambda}(x)$

This module formalizes the low-degree explicit polynomial and scalar formulas for $K_{n,\lambda}$,
$J_{n,\lambda}$, and $L_{n,\lambda}$ ($n \le 4$), the degenerate Euler–Seidel generating function
and binomial transform for $L_{n,\lambda}(x)$, the displayed matrix entries `(0, 0)` through
`(2, 1)`, and concrete non-vacuity and separation witnesses from Section 4 (lines 577–602) of
Taekyun Kim and Dae San Kim, *Study on Morgan-Voyce type polynomials with Euler-Seidel algorithm*
(`arXiv:2607.13489v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_13489.degPolyK_one`..`Papers.arxiv_2607_13489.degPolyK_four`,
  `Papers.arxiv_2607_13489.degPolyJ_one`..`Papers.arxiv_2607_13489.degPolyJ_four`,
  `Papers.arxiv_2607_13489.degPolyL_one`..`Papers.arxiv_2607_13489.degPolyL_four`,
  `Papers.arxiv_2607_13489.eval_degPolyL_zero`..`Papers.arxiv_2607_13489.eval_degPolyL_four`:
  explicit low-degree polynomial and scalar evaluations of $K_{n,\lambda}$, $J_{n,\lambda}$, and
  $L_{n,\lambda}$.
- `Papers.arxiv_2607_13489.egf_degEulerSeidel_degPolyL_col_zero`,
  `Papers.arxiv_2607_13489.degEulerSeidel_degPolyL_col_zero`,
  `Papers.arxiv_2607_13489.degEulerSeidel_degPolyL_poly_col_zero`,
  `Papers.arxiv_2607_13489.degPolyL_eq_sum_degEulerSeidel_col_zero`: degenerate Euler–Seidel
  zeroth-column generating function, binomial transforms, and inverse recovery for $L_{n,\lambda}$.
- `Papers.arxiv_2607_13489.degEulerSeidel_degPolyL_entries`,
  `Papers.arxiv_2607_13489.degEulerSeidel_eval_degPolyL_entries`: verification of all six
  displayed matrix entries `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`, `(2, 0)`, and `(2, 1)`.
- `Papers.arxiv_2607_13489.exists_degenerateMorganVoyce_witness`: concrete non-vacuity and
  separation witness on $\mathbb{R}$ and $\mathbb{Q}[X]$ at nonzero $\lambda = 2$ and
  $\lambda = 3 / 5$.

## Source correspondence

Source file: `TK_Kim.tex`, Section 4 (lines 577–602):

- Low-degree explicit evaluations (lines 577–583): `degPolyK_one`–`degPolyK_four`,
  `degPolyJ_one`–`degPolyJ_four`, `degPolyL_one`–`degPolyL_four`,
  `eval_degPolyL_zero`–`eval_degPolyL_four`.
- Eqs. (48)–(49) and degenerate Euler–Seidel matrix for $L_{n,\lambda}$ (lines 584–602):
  `egf_degEulerSeidel_degPolyL_col_zero`, `degEulerSeidel_degPolyL_col_zero`,
  `degEulerSeidel_degPolyL_poly_col_zero`, `degPolyL_eq_sum_degEulerSeidel_col_zero`,
  `degEulerSeidel_degPolyL_zero_zero`–`degEulerSeidel_degPolyL_two_one`,
  `degEulerSeidel_degPolyL_entries`, `degEulerSeidel_eval_degPolyL_entries`,
  `exists_degenerateMorganVoyce_witness`.

## Formalization Notes

None.
-/

public section

open Finset Polynomial
open scoped PowerSeries

namespace Papers.arxiv_2607_13489

/-! ### Private polynomial and degenerate Euler–Seidel helpers -/

private lemma natCast_mul_C_factorial_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (a b k q : ℕ) (hq : a * b = q * k.factorial) (P : R[X]) :
    (a : R[X]) * (Polynomial.C ((b : R) * algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * P) =
      (q : R[X]) * P := by
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hrat : (a : ℚ) * (b : ℚ) * (k.factorial : ℚ)⁻¹ = (q : ℚ) := by
    rw [mul_inv_eq_iff_eq_mul₀ hk0]; exact_mod_cast hq
  rw [← mul_assoc, ← Polynomial.C_eq_natCast, ← map_mul,
    ← map_natCast (algebraMap ℚ R) a, ← map_natCast (algebraMap ℚ R) b,
    ← map_mul, ← map_mul, ← mul_assoc, hrat, map_natCast, Polynomial.C_eq_natCast]

private lemma degenerateDescPochhammer_three_eq {R : Type*} [CommRing R] (lam : R) :
    degenerateDescPochhammer R lam 3 =
      Polynomial.X ^ 3 - Polynomial.C (3 * lam) * Polynomial.X ^ 2 +
        Polynomial.C (2 * lam ^ 2) * Polynomial.X := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, degenerateDescPochhammer_succ, degenerateDescPochhammer_two]
  simp only [Nat.cast_ofNat, map_mul, map_pow, Polynomial.C_ofNat]
  ring

private lemma degenerateDescPochhammer_four_eq {R : Type*} [CommRing R] (lam : R) :
    degenerateDescPochhammer R lam 4 =
      Polynomial.X ^ 4 - Polynomial.C (6 * lam) * Polynomial.X ^ 3 +
        Polynomial.C (11 * lam ^ 2) * Polynomial.X ^ 2 -
        Polynomial.C (6 * lam ^ 3) * Polynomial.X := by
  rw [degenerateDescPochhammer_succ lam 3, degenerateDescPochhammer_three_eq]
  simp only [Nat.cast_ofNat, map_mul, map_pow, Polynomial.C_ofNat]
  ring

private lemma map_degEulerSeidel_aux {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (lam : A) (a : ℕ → A) (k n : ℕ) :
    f (degEulerSeidel lam a k n) = degEulerSeidel (f lam) (fun m ↦ f (a m)) k n := by
  induction k generalizing n with
  | zero => rw [degEulerSeidel_zero, degEulerSeidel_zero]
  | succ k ih =>
    rw [degEulerSeidel_succ, degEulerSeidel_succ, map_add, map_mul, map_sub, map_one, map_mul,
      map_sub, map_natCast, map_natCast, ih n, ih (n + 1)]

/-! ### Low-degree evaluations and the degenerate Euler–Seidel matrix for $L_{n,\lambda}$ -/

section LowDegreeAndDegEulerSeidel

/-- Explicit formula $K_{1,\lambda}(X) = X + 2$ in $R[X]$. -/
theorem degPolyK_one (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degPolyK R lam 1 = Polynomial.X + 2 := by
  rw [degPolyK_def, Finset.mul_sum, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    natCast_mul_C_factorial_eq _ _ _ 2 (by decide),
    natCast_mul_C_factorial_eq _ _ _ 1 (by decide),
    degenerateDescPochhammer_zero, degenerateDescPochhammer_one]
  norm_num; ring

/-- Explicit formula $K_{2,\lambda}(X) = X^2 + (8 - \lambda) X + 6$ in $R[X]$. -/
theorem degPolyK_two (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degPolyK R lam 2 =
      Polynomial.X ^ 2 + Polynomial.C (8 - lam) * Polynomial.X + 6 := by
  rw [degPolyK_def, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton,
    natCast_mul_C_factorial_eq _ _ _ 6 (by decide),
    natCast_mul_C_factorial_eq _ _ _ 8 (by decide),
    natCast_mul_C_factorial_eq _ _ _ 1 (by decide),
    degenerateDescPochhammer_zero, degenerateDescPochhammer_one, degenerateDescPochhammer_two]
  simp only [map_sub, Polynomial.C_ofNat]; norm_num; ring

/-- Explicit formula
$K_{3,\lambda}(X) = X^3 + (18 - 3\lambda) X^2 + (2\lambda^2 - 18\lambda + 60) X + 24$ in $R[X]$. -/
theorem degPolyK_three (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degPolyK R lam 3 =
      Polynomial.X ^ 3 + Polynomial.C (18 - 3 * lam) * Polynomial.X ^ 2 +
        Polynomial.C (2 * lam ^ 2 - 18 * lam + 60) * Polynomial.X + 24 := by
  rw [degPolyK_def, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    natCast_mul_C_factorial_eq _ _ _ 24 (by decide),
    natCast_mul_C_factorial_eq _ _ _ 60 (by decide),
    natCast_mul_C_factorial_eq _ _ _ 18 (by decide),
    natCast_mul_C_factorial_eq _ _ _ 1 (by decide),
    degenerateDescPochhammer_zero, degenerateDescPochhammer_one, degenerateDescPochhammer_two,
    degenerateDescPochhammer_three_eq]
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.C_ofNat]; norm_num; ring

/-- Explicit formula $K_{4,\lambda}(X) = X^4 + (32 - 6\lambda) X^3 +
(11\lambda^2 - 96\lambda + 252) X^2 + (-6\lambda^3 + 64\lambda^2 - 252\lambda + 480) X + 120$
in $R[X]$. -/
theorem degPolyK_four (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degPolyK R lam 4 =
      Polynomial.X ^ 4 + Polynomial.C (32 - 6 * lam) * Polynomial.X ^ 3 +
        Polynomial.C (11 * lam ^ 2 - 96 * lam + 252) * Polynomial.X ^ 2 +
        Polynomial.C (-6 * lam ^ 3 + 64 * lam ^ 2 - 252 * lam + 480) * Polynomial.X + 120 := by
  rw [degPolyK_def, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    natCast_mul_C_factorial_eq _ _ _ 120 (by decide),
    natCast_mul_C_factorial_eq _ _ _ 480 (by decide),
    natCast_mul_C_factorial_eq _ _ _ 252 (by decide),
    natCast_mul_C_factorial_eq _ _ _ 32 (by decide),
    natCast_mul_C_factorial_eq _ _ _ 1 (by decide),
    degenerateDescPochhammer_zero, degenerateDescPochhammer_one, degenerateDescPochhammer_two,
    degenerateDescPochhammer_three_eq, degenerateDescPochhammer_four_eq]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, Polynomial.C_ofNat]; norm_num; ring

/-- Explicit formula $J_{1,\lambda}(X) = X + 1$ in $R[X]$. -/
theorem degPolyJ_one (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degPolyJ R lam 1 = Polynomial.X + 1 := by
  rw [degPolyJ_succ, degPolyK_one, degPolyK_zero]; norm_num; ring

/-- Explicit formula $J_{2,\lambda}(X) = X^2 + (6 - \lambda) X + 2$ in $R[X]$. -/
theorem degPolyJ_two (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degPolyJ R lam 2 =
      Polynomial.X ^ 2 + Polynomial.C (6 - lam) * Polynomial.X + 2 := by
  rw [degPolyJ_succ, degPolyK_two, degPolyK_one]
  simp only [map_sub, Polynomial.C_ofNat]; norm_num; ring

/-- Explicit formula
$J_{3,\lambda}(X) = X^3 + (15 - 3\lambda) X^2 + (2\lambda^2 - 15\lambda + 36) X + 6$ in $R[X]$. -/
theorem degPolyJ_three (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degPolyJ R lam 3 =
      Polynomial.X ^ 3 + Polynomial.C (15 - 3 * lam) * Polynomial.X ^ 2 +
        Polynomial.C (2 * lam ^ 2 - 15 * lam + 36) * Polynomial.X + 6 := by
  rw [degPolyJ_succ, degPolyK_three, degPolyK_two]
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.C_ofNat]; norm_num; ring

/-- Explicit formula $J_{4,\lambda}(X) = X^4 + (28 - 6\lambda) X^3 +
(11\lambda^2 - 84\lambda + 180) X^2 + (-6\lambda^3 + 56\lambda^2 - 180\lambda + 240) X + 24$
in $R[X]$. -/
theorem degPolyJ_four (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degPolyJ R lam 4 =
      Polynomial.X ^ 4 + Polynomial.C (28 - 6 * lam) * Polynomial.X ^ 3 +
        Polynomial.C (11 * lam ^ 2 - 84 * lam + 180) * Polynomial.X ^ 2 +
        Polynomial.C (-6 * lam ^ 3 + 56 * lam ^ 2 - 180 * lam + 240) * Polynomial.X + 24 := by
  rw [degPolyJ_succ, degPolyK_four, degPolyK_three]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, Polynomial.C_ofNat]; norm_num; ring

/-- Explicit formula $L_{1,\lambda}(X) = X$ in $R[X]$. -/
theorem degPolyL_one (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degPolyL R lam 1 = Polynomial.X := by
  rw [degPolyL_succ, degPolyJ_one, degPolyJ_zero]; norm_num

/-- Explicit formula $L_{2,\lambda}(X) = X^2 + (4 - \lambda) X$ in $R[X]$. -/
theorem degPolyL_two (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degPolyL R lam 2 = Polynomial.X ^ 2 + Polynomial.C (4 - lam) * Polynomial.X := by
  rw [degPolyL_succ, degPolyJ_two, degPolyJ_one]
  simp only [map_sub, Polynomial.C_ofNat]; norm_num; ring

/-- Explicit formula
$L_{3,\lambda}(X) = X^3 + (12 - 3\lambda) X^2 + (2\lambda^2 - 12\lambda + 18) X$ in $R[X]$. -/
theorem degPolyL_three (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degPolyL R lam 3 =
      Polynomial.X ^ 3 + Polynomial.C (12 - 3 * lam) * Polynomial.X ^ 2 +
        Polynomial.C (2 * lam ^ 2 - 12 * lam + 18) * Polynomial.X := by
  rw [degPolyL_succ, degPolyJ_three, degPolyJ_two]
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.C_ofNat]; norm_num; ring

/-- Explicit formula $L_{4,\lambda}(X) = X^4 + (24 - 6\lambda) X^3 +
(11\lambda^2 - 72\lambda + 120) X^2 + (-6\lambda^3 + 48\lambda^2 - 120\lambda + 96) X$
in $R[X]$. -/
theorem degPolyL_four (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degPolyL R lam 4 =
      Polynomial.X ^ 4 + Polynomial.C (24 - 6 * lam) * Polynomial.X ^ 3 +
        Polynomial.C (11 * lam ^ 2 - 72 * lam + 120) * Polynomial.X ^ 2 +
        Polynomial.C (-6 * lam ^ 3 + 48 * lam ^ 2 - 120 * lam + 96) * Polynomial.X := by
  rw [degPolyL_succ, degPolyJ_four, degPolyJ_three]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, Polynomial.C_ofNat]; norm_num; ring

/-- Pointwise evaluation $L_{0,\lambda}(x) = 1$. -/
theorem eval_degPolyL_zero {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    (degPolyL R lam 0).eval x = 1 := by rw [degPolyL_zero, Polynomial.eval_one]

/-- Pointwise evaluation $L_{1,\lambda}(x) = x$. -/
theorem eval_degPolyL_one {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    (degPolyL R lam 1).eval x = x := by rw [degPolyL_one, Polynomial.eval_X]

/-- Pointwise evaluation $L_{2,\lambda}(x) = x^2 + (4 - \lambda) x$. -/
theorem eval_degPolyL_two {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    (degPolyL R lam 2).eval x = x ^ 2 + (4 - lam) * x := by rw [degPolyL_two]; simp

/-- Pointwise evaluation
$L_{3,\lambda}(x) = x^3 + (12 - 3\lambda) x^2 + (2\lambda^2 - 12\lambda + 18) x$. -/
theorem eval_degPolyL_three {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    (degPolyL R lam 3).eval x =
      x ^ 3 + (12 - 3 * lam) * x ^ 2 + (2 * lam ^ 2 - 12 * lam + 18) * x := by
  rw [degPolyL_three]; simp

/-- Pointwise evaluation $L_{4,\lambda}(x) = x^4 + (24 - 6\lambda) x^3 +
(11\lambda^2 - 72\lambda + 120) x^2 + (-6\lambda^3 + 48\lambda^2 - 120\lambda + 96) x$. -/
theorem eval_degPolyL_four {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    (degPolyL R lam 4).eval x =
      x ^ 4 + (24 - 6 * lam) * x ^ 3 + (11 * lam ^ 2 - 72 * lam + 120) * x ^ 2 +
        (-6 * lam ^ 3 + 48 * lam ^ 2 - 120 * lam + 96) * x := by
  rw [degPolyL_four]; simp

/-- Degenerate Seidel exponential generating function for the zeroth column of the degenerate
Euler–Seidel matrix associated with $L_{n,\lambda}(x)$:
$\sum_{n=0}^{\infty} a_{n, 0}(x \mid \lambda) \frac{X^n}{n!} =
e_\lambda^{1 - \lambda}(X)\, e_\lambda^x\!\left(\frac{X}{(1 - X)^2}\right)$. -/
theorem egf_degEulerSeidel_degPolyL_col_zero {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    PowerSeries.egf (fun n ↦ degEulerSeidel lam (fun k ↦ (degPolyL R lam k).eval x) n 0) =
      PowerSeries.degExp lam (1 - lam) *
        (PowerSeries.degExp lam x).subst (PowerSeries.X * (PowerSeries.invOneSubPow R 2 : R⟦X⟧)) :=
  by rw [egf_degEulerSeidel_col_zero, egf_degPolyL]

/-- Pointwise zeroth-column formula for the degenerate Euler–Seidel matrix associated with
$L_{n,\lambda}(x)$:
$a_{n, 0}(x \mid \lambda) =
\sum_{k=0}^{n} \binom{n}{k} (1 - \lambda)_{n - k, \lambda} L_{k,\lambda}(x)$. -/
theorem degEulerSeidel_degPolyL_col_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x : R) (n : ℕ) :
    degEulerSeidel lam (fun k ↦ (degPolyL R lam k).eval x) n 0 =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateDescFactorial lam (1 - lam) (n - k) *
          (degPolyL R lam k).eval x :=
  degEulerSeidel_col_zero lam (fun k ↦ (degPolyL R lam k).eval x) n

/-- Polynomial zeroth-column formula in $R[X]$ for the degenerate Euler–Seidel matrix associated
with `degPolyL`:
$a_{n, 0}(X \mid \lambda) =
\sum_{k=0}^{n} \binom{n}{k} (1 - \lambda)_{n - k, \lambda} L_{k,\lambda}(X)$. -/
theorem degEulerSeidel_degPolyL_poly_col_zero (R : Type*) [CommRing R] [Algebra ℚ R]
    (lam : R) (n : ℕ) :
    degEulerSeidel (Polynomial.C lam) (degPolyL R lam) n 0 =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R[X]) *
        Polynomial.C (degenerateDescFactorial lam (1 - lam) (n - k)) * degPolyL R lam k := by
  rw [degEulerSeidel_col_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmap := RingHom.map_degenerateDescFactorial (Polynomial.C (R := R)) lam (1 - lam) (n - k)
  rw [map_sub, map_one] at hmap; rw [hmap]

/-- Inverse degenerate Euler–Seidel recovery of $L_{n,\lambda}(x)$ from the zeroth column
$a_{k, 0}(x \mid \lambda)$:
$L_{n,\lambda}(x) = \sum_{k=0}^{n} \binom{n}{k} (\lambda - 1)_{n - k, \lambda}
a_{k, 0}(x \mid \lambda)$. -/
theorem degPolyL_eq_sum_degEulerSeidel_col_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x : R) (n : ℕ) :
    (degPolyL R lam n).eval x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * degenerateDescFactorial lam (lam - 1) (n - k) *
        degEulerSeidel lam (fun m ↦ (degPolyL R lam m).eval x) k 0 :=
  (degEulerSeidel_inversion_iff lam (fun m ↦ (degPolyL R lam m).eval x)
    (fun k ↦ degEulerSeidel lam (fun m ↦ (degPolyL R lam m).eval x) k 0)).mp
    (degEulerSeidel_col_zero lam _) n

private lemma eval_degEulerSeidel_degPolyL {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x : R) (r c : ℕ) :
    (degEulerSeidel (Polynomial.C lam) (degPolyL R lam) r c).eval x =
      degEulerSeidel lam (fun k ↦ (degPolyL R lam k).eval x) r c := by
  have h := map_degEulerSeidel_aux (Polynomial.evalRingHom x) (Polynomial.C lam)
    (degPolyL R lam) r c
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_C] using h

private lemma degEulerSeidel_degPolyL_one_two_aux (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degEulerSeidel (Polynomial.C lam) (degPolyL R lam) 1 2 =
      Polynomial.X ^ 3 + Polynomial.C (13 - 2 * lam) * Polynomial.X ^ 2 +
        Polynomial.C (lam ^ 2 - 9 * lam + 22) * Polynomial.X := by
  rw [degEulerSeidel_succ, degEulerSeidel_zero, degEulerSeidel_zero, degPolyL_two, degPolyL_three]
  simp only [Nat.cast_ofNat, map_add, map_sub, map_mul, map_pow, Polynomial.C_ofNat]; norm_num; ring

/-- Entry `(0, 0)` of the degenerate Euler–Seidel matrix of `degPolyL`:
$a_{0, 0}(X \mid \lambda) = 1$. -/
theorem degEulerSeidel_degPolyL_zero_zero (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degEulerSeidel (Polynomial.C lam) (degPolyL R lam) 0 0 = 1 := by
  rw [degEulerSeidel_zero, degPolyL_zero]

/-- Entry `(0, 1)` of the degenerate Euler–Seidel matrix of `degPolyL`:
$a_{0, 1}(X \mid \lambda) = X$. -/
theorem degEulerSeidel_degPolyL_zero_one (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degEulerSeidel (Polynomial.C lam) (degPolyL R lam) 0 1 = Polynomial.X := by
  rw [degEulerSeidel_zero, degPolyL_one]

/-- Entry `(1, 0)` of the degenerate Euler–Seidel matrix of `degPolyL`:
$a_{1, 0}(X \mid \lambda) = X + (1 - \lambda)$. -/
theorem degEulerSeidel_degPolyL_one_zero (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degEulerSeidel (Polynomial.C lam) (degPolyL R lam) 1 0 =
      Polynomial.X + Polynomial.C (1 - lam) := by
  rw [degEulerSeidel_succ, degEulerSeidel_zero, degEulerSeidel_zero, degPolyL_zero, degPolyL_one]
  simp only [Nat.cast_zero, map_sub, map_one]; norm_num; ring

/-- Entry `(1, 1)` of the degenerate Euler–Seidel matrix of `degPolyL`:
$a_{1, 1}(X \mid \lambda) = X^2 + (5 - \lambda) X$. -/
theorem degEulerSeidel_degPolyL_one_one (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degEulerSeidel (Polynomial.C lam) (degPolyL R lam) 1 1 =
      Polynomial.X ^ 2 + Polynomial.C (5 - lam) * Polynomial.X := by
  rw [degEulerSeidel_succ, degEulerSeidel_zero, degEulerSeidel_zero, degPolyL_one, degPolyL_two]
  simp only [Nat.cast_one, map_sub, Polynomial.C_ofNat]; ring

/-- Entry `(2, 0)` of the degenerate Euler–Seidel matrix of `degPolyL`:
$a_{2, 0}(X \mid \lambda) = X^2 + (6 - 3\lambda) X + (1 - \lambda)_{2,\lambda}$. -/
theorem degEulerSeidel_degPolyL_two_zero (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degEulerSeidel (Polynomial.C lam) (degPolyL R lam) 2 0 =
      Polynomial.X ^ 2 + Polynomial.C (6 - 3 * lam) * Polynomial.X +
        Polynomial.C (degenerateDescFactorial lam (1 - lam) 2) := by
  rw [degEulerSeidel_succ, degEulerSeidel_degPolyL_one_zero, degEulerSeidel_degPolyL_one_one,
    degenerateDescFactorial_two]
  simp only [Nat.cast_zero, map_sub, map_mul, map_one, Polynomial.C_ofNat]; norm_num; ring

/-- Expanded polynomial form of entry `(2, 0)` of the degenerate Euler–Seidel matrix of `degPolyL`:
$a_{2, 0}(X \mid \lambda) = X^2 + (6 - 3\lambda) X + (1 - 3\lambda + 2\lambda^2)$. -/
theorem degEulerSeidel_degPolyL_two_zero_expanded (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degEulerSeidel (Polynomial.C lam) (degPolyL R lam) 2 0 =
      Polynomial.X ^ 2 + Polynomial.C (6 - 3 * lam) * Polynomial.X +
        Polynomial.C (1 - 3 * lam + 2 * lam ^ 2) := by
  rw [degEulerSeidel_degPolyL_two_zero, degenerateDescFactorial_two]; congr 2; ring

/-- Entry `(2, 1)` of the degenerate Euler–Seidel matrix of `degPolyL`:
$a_{2, 1}(X \mid \lambda) = X^3 + (14 - 3\lambda) X^2 + (27 - 15\lambda + 2\lambda^2) X$. -/
theorem degEulerSeidel_degPolyL_two_one (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degEulerSeidel (Polynomial.C lam) (degPolyL R lam) 2 1 =
      Polynomial.X ^ 3 + Polynomial.C (14 - 3 * lam) * Polynomial.X ^ 2 +
        Polynomial.C (27 - 15 * lam + 2 * lam ^ 2) * Polynomial.X := by
  rw [degEulerSeidel_succ, degEulerSeidel_degPolyL_one_one, degEulerSeidel_degPolyL_one_two_aux]
  simp only [Nat.cast_one, map_add, map_sub, map_mul, map_pow, Polynomial.C_ofNat]; norm_num; ring

/-- All six displayed polynomial entries `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`, `(2, 0)`, `(2, 1)`
of the degenerate Euler–Seidel matrix associated with `degPolyL` in $R[X]$. -/
theorem degEulerSeidel_degPolyL_entries (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degEulerSeidel (Polynomial.C lam) (degPolyL R lam) 0 0 = 1 ∧
      degEulerSeidel (Polynomial.C lam) (degPolyL R lam) 0 1 = Polynomial.X ∧
      degEulerSeidel (Polynomial.C lam) (degPolyL R lam) 1 0 =
        Polynomial.X + Polynomial.C (1 - lam) ∧
      degEulerSeidel (Polynomial.C lam) (degPolyL R lam) 1 1 =
        Polynomial.X ^ 2 + Polynomial.C (5 - lam) * Polynomial.X ∧
      degEulerSeidel (Polynomial.C lam) (degPolyL R lam) 2 0 =
        Polynomial.X ^ 2 + Polynomial.C (6 - 3 * lam) * Polynomial.X +
          Polynomial.C (degenerateDescFactorial lam (1 - lam) 2) ∧
      degEulerSeidel (Polynomial.C lam) (degPolyL R lam) 2 1 =
        Polynomial.X ^ 3 + Polynomial.C (14 - 3 * lam) * Polynomial.X ^ 2 +
          Polynomial.C (27 - 15 * lam + 2 * lam ^ 2) * Polynomial.X :=
  ⟨degEulerSeidel_degPolyL_zero_zero R lam, degEulerSeidel_degPolyL_zero_one R lam,
   degEulerSeidel_degPolyL_one_zero R lam, degEulerSeidel_degPolyL_one_one R lam,
   degEulerSeidel_degPolyL_two_zero R lam, degEulerSeidel_degPolyL_two_one R lam⟩

/-- Pointwise evaluation forms of all six displayed entries `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`,
`(2, 0)`, `(2, 1)` of the degenerate Euler–Seidel matrix associated with $L_{n,\lambda}(x)$. -/
theorem degEulerSeidel_eval_degPolyL_entries {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    degEulerSeidel lam (fun k ↦ (degPolyL R lam k).eval x) 0 0 = 1 ∧
      degEulerSeidel lam (fun k ↦ (degPolyL R lam k).eval x) 0 1 = x ∧
      degEulerSeidel lam (fun k ↦ (degPolyL R lam k).eval x) 1 0 = x + (1 - lam) ∧
      degEulerSeidel lam (fun k ↦ (degPolyL R lam k).eval x) 1 1 =
        x ^ 2 + (5 - lam) * x ∧
      degEulerSeidel lam (fun k ↦ (degPolyL R lam k).eval x) 2 0 =
        x ^ 2 + (6 - 3 * lam) * x + degenerateDescFactorial lam (1 - lam) 2 ∧
      degEulerSeidel lam (fun k ↦ (degPolyL R lam k).eval x) 2 1 =
        x ^ 3 + (14 - 3 * lam) * x ^ 2 + (27 - 15 * lam + 2 * lam ^ 2) * x := by
  simp only [← eval_degEulerSeidel_degPolyL, degEulerSeidel_degPolyL_zero_zero,
    degEulerSeidel_degPolyL_zero_one, degEulerSeidel_degPolyL_one_zero,
    degEulerSeidel_degPolyL_one_one, degEulerSeidel_degPolyL_two_zero,
    degEulerSeidel_degPolyL_two_one, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, and_self]

/-- Concrete non-vacuity and separation witness on $\mathbb{R}$ and $\mathbb{Q}[X]$ at nonzero
degeneracy parameters $\lambda = 2$ and $\lambda = 3 / 5$, verifying strict separation from the
classical $\lambda = 0$ polynomials, the unsigned degenerate Stirling convolution for
$J_{n,\lambda}$, and the degenerate Euler–Seidel matrix entries. -/
theorem exists_degenerateMorganVoyce_witness :
    Nontrivial ℝ ∧ Nontrivial ℚ[X] ∧
      (degPolyK ℝ 2 2).eval 1 = 13 ∧ (degPolyK ℝ 2 2).eval 1 ≠ (polyK ℝ 2).eval 1 ∧
      (degPolyJ ℝ 2 2).eval 1 = 7 ∧ (degPolyJ ℝ 2 2).eval 1 ≠ (polyJ ℝ 2).eval 1 ∧
      (degPolyL ℝ 2 2).eval 1 = 3 ∧ (degPolyL ℝ 2 2).eval 1 ≠ (polyL ℝ 2).eval 1 ∧
      degPolyL ℚ (3 / 5) 2 = Polynomial.X ^ 2 + Polynomial.C (17 / 5) * Polynomial.X ∧
      degPolyL ℚ (3 / 5) 2 ≠ polyL ℚ 2 ∧
      (degPolyJ ℝ (3 / 5) 3).eval 2 = ∑ m ∈ Finset.range 4,
        ((3 : ℕ).choose m : ℝ) * (degPolyL ℝ (3 / 5) (3 - m)).eval 2 * ∑ k ∈ Finset.range (m + 1),
          degenerateDescFactorial (3 / 5 : ℝ) 1 k *
            Combinatorics.degUnsignedStirlingFirst (-(3 / 5 : ℝ)) m k ∧
      degEulerSeidel (Polynomial.C (2 : ℚ)) (degPolyL ℚ 2) 2 0 = Polynomial.X ^ 2 + 3 ∧
      degEulerSeidel (Polynomial.C (2 : ℚ)) (degPolyL ℚ 2) 2 1 =
        Polynomial.X ^ 3 + 8 * Polynomial.X ^ 2 + 5 * Polynomial.X ∧
      degEulerSeidel (3 / 5 : ℝ) (fun k ↦ (degPolyL ℝ (3 / 5) k).eval 2) 2 0 = 308 / 25 := by
  refine ⟨inferInstance, inferInstance, by rw [degPolyK_two]; norm_num,
    by rw [degPolyK_two, polyK_two]; norm_num, by rw [degPolyJ_two]; norm_num,
    by rw [degPolyJ_two, polyJ_two]; norm_num, by rw [degPolyL_two]; norm_num,
    by rw [degPolyL_two, polyL_two]; norm_num, by rw [degPolyL_two]; norm_num, ?_,
    eval_degPolyJ_eq_sum_choose_degPolyL_degUnsignedStirlingFirst (3 / 5 : ℝ) 3 2, ?_, ?_, ?_⟩
  · intro heq; have h1 := congrArg (Polynomial.eval (1 : ℚ)) heq
    rw [degPolyL_two, polyL_two] at h1; norm_num at h1
  · rw [degEulerSeidel_degPolyL_two_zero_expanded]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, Polynomial.C_ofNat]; ring
  · rw [degEulerSeidel_degPolyL_two_one]
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.C_ofNat]; ring
  · rw [(degEulerSeidel_eval_degPolyL_entries (3 / 5 : ℝ) 2).2.2.2.2.1,
      degenerateDescFactorial_two]; norm_num

end LowDegreeAndDegEulerSeidel

end Papers.arxiv_2607_13489
