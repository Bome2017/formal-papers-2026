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

public import Papers.arxiv_2607_13489.BellConvolutions

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Euler–Seidel Matrices for $K_n(x)$, $J_n(x)$, and $L_n(x)$

This module formalizes the Euler–Seidel initial-column formulas, generating functions, displayed
matrix entries, exponent-typo counterexamples, and non-vacuity witnesses for $K_n(x)$, $J_n(x)$,
and $L_n(x)$ from Section 3, Part B (lines 369–388, 431–450, and 495–515) of Taekyun Kim and
Dae San Kim, *Study on Morgan-Voyce type polynomials with Euler-Seidel algorithm*
(`arXiv:2607.13489v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_13489.eulerSeidel_polyK_col_zero`,
  `Papers.arxiv_2607_13489.egf_eulerSeidel_polyK_col_zero`,
  `Papers.arxiv_2607_13489.eulerSeidel_polyJ_col_zero`,
  `Papers.arxiv_2607_13489.egf_eulerSeidel_polyJ_col_zero`,
  `Papers.arxiv_2607_13489.eulerSeidel_polyL_col_zero`,
  `Papers.arxiv_2607_13489.egf_eulerSeidel_polyL_col_zero`: Euler–Seidel initial-column
  binomial transforms and generating functions for $K_n$, $J_n$, and $L_n$.
- `Papers.arxiv_2607_13489.egf_eulerSeidel_polyKJ_one_sub_sq_typo_disproof`: counterexample to
  interpreting the misprinted `(1-t^{2` denominator as $1 - t^2$ in the $K_n$ and $J_n$ Seidel EGFs.
- `Papers.arxiv_2607_13489.eulerSeidel_polyK_entries`,
  `Papers.arxiv_2607_13489.eulerSeidel_polyJ_entries`,
  `Papers.arxiv_2607_13489.eulerSeidel_polyL_entries`: verification of all displayed entries
  `(0, 0)` through `(3, 0)` in the three Euler–Seidel matrices.
- `Papers.arxiv_2607_13489.exists_bellMorganVoyce_witness`: concrete non-vacuity and separation
  witness on $\mathbb{R}$ and $\mathbb{Q}[X]$.

## Source correspondence

Source file: `TK_Kim.tex`, Section 3 (lines 369–515):

- $K_n$ Euler–Seidel matrix (lines 369–388): `eulerSeidel_polyK_col_zero`,
  `egf_eulerSeidel_polyK_col_zero`, `eulerSeidel_polyK_entries`.
- $J_n$ Euler–Seidel matrix (lines 431–450): `eulerSeidel_polyJ_col_zero`,
  `egf_eulerSeidel_polyJ_col_zero`, `eulerSeidel_polyJ_entries`,
  `egf_eulerSeidel_polyKJ_one_sub_sq_typo_disproof`.
- $L_n$ Euler–Seidel matrix (lines 495–515): `eulerSeidel_polyL_col_zero`,
  `egf_eulerSeidel_polyL_col_zero`, `eulerSeidel_polyL_entries`,
  `exists_bellMorganVoyce_witness`.

## Formalization Notes

- Section 3, Euler–Seidel generating displays for $K_n$ and $J_n$ (`arXiv:2607.13489v1`, lines 371
  and 433): the exponent denominator is misprinted as `(1 - t^{2` instead of `(1 - t)^2`.
  Replacing $(1 - X)^2$ by $1 - X^2$ disagrees with the Euler–Seidel zeroth-column generating
  series at degree $n = 2$ for $x = 1$ over $\mathbb{R}\llbracket X \rrbracket$
  (`egf_eulerSeidel_polyKJ_one_sub_sq_typo_disproof`).
-/

public section

open Finset Polynomial
open scoped PowerSeries

namespace Papers.arxiv_2607_13489

/-! ### Euler–Seidel matrices, generating functions, and witnesses -/

section EulerSeidelAndWitness

/-- Zeroth-column Euler–Seidel binomial transform for `polyK`:
$a_{n, 0}(X) = \sum_{l=0}^{n} \binom{n}{l} K_l(X)$. -/
theorem eulerSeidel_polyK_col_zero (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    eulerSeidel (polyK R) n 0 =
      ∑ l ∈ Finset.range (n + 1), (n.choose l : R[X]) * polyK R l := by
  rw [eulerSeidel_col_zero]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [nsmul_eq_mul]

/-- Exponential generating function of the zeroth column of the Euler–Seidel matrix associated
with `polyK`:
$\sum_{n=0}^{\infty} a_{n, 0}(x) \frac{X^n}{n!} =
\frac{e^X}{(1 - X)^2} \exp\!\left(\frac{x X}{(1 - X)^2}\right)$. -/
theorem egf_eulerSeidel_polyK_col_zero {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries.egf (fun n ↦ eulerSeidel (fun k ↦ (polyK R k).eval x) n 0) =
      PowerSeries.exp R * ((PowerSeries.invOneSubPow R 2 : R⟦X⟧) *
        (PowerSeries.exp R).subst
          (PowerSeries.C x * (PowerSeries.X * (PowerSeries.invOneSubPow R 2 : R⟦X⟧)))) := by
  rw [egf_eulerSeidel_col_zero, egf_polyK]

/-- Zeroth-column Euler–Seidel binomial transform for `polyJ`:
$a_{n, 0}(X) = \sum_{k=0}^{n} \binom{n}{k} J_k(X)$. -/
theorem eulerSeidel_polyJ_col_zero (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    eulerSeidel (polyJ R) n 0 =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R[X]) * polyJ R k := by
  rw [eulerSeidel_col_zero]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [nsmul_eq_mul]

/-- Exponential generating function of the zeroth column of the Euler–Seidel matrix associated
with `polyJ`:
$\sum_{n=0}^{\infty} a_{n, 0}(x) \frac{X^n}{n!} =
\frac{e^X}{1 - X} \exp\!\left(\frac{x X}{(1 - X)^2}\right)$. -/
theorem egf_eulerSeidel_polyJ_col_zero {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries.egf (fun n ↦ eulerSeidel (fun k ↦ (polyJ R k).eval x) n 0) =
      PowerSeries.exp R * ((PowerSeries.invOneSubPow R 1 : R⟦X⟧) *
        (PowerSeries.exp R).subst
          (PowerSeries.C x * (PowerSeries.X * (PowerSeries.invOneSubPow R 2 : R⟦X⟧)))) := by
  rw [egf_eulerSeidel_col_zero, egf_polyJ]

/-- Zeroth-column Euler–Seidel binomial transform for `polyL`:
$a_{n, 0}(X) = \sum_{k=0}^{n} \binom{n}{k} L_k(X)$. -/
theorem eulerSeidel_polyL_col_zero (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    eulerSeidel (polyL R) n 0 =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R[X]) * polyL R k := by
  rw [eulerSeidel_col_zero]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [nsmul_eq_mul]

/-- Exponential generating function of the zeroth column of the Euler–Seidel matrix associated
with `polyL`:
$\sum_{n=0}^{\infty} a_{n, 0}(x) \frac{X^n}{n!} =
e^X \exp\!\left(\frac{x X}{(1 - X)^2}\right)$. -/
theorem egf_eulerSeidel_polyL_col_zero {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries.egf (fun n ↦ eulerSeidel (fun k ↦ (polyL R k).eval x) n 0) =
      PowerSeries.exp R * (PowerSeries.exp R).subst
        (PowerSeries.C x * (PowerSeries.X * (PowerSeries.invOneSubPow R 2 : R⟦X⟧))) := by
  rw [egf_eulerSeidel_col_zero, egf_polyL]

private lemma coeff_le_two_mul_real (f g : ℝ⟦X⟧) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g ∧
      PowerSeries.coeff 1 (f * g) =
        PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
          PowerSeries.coeff 1 f * PowerSeries.coeff 0 g ∧
      PowerSeries.coeff 2 (f * g) =
        PowerSeries.coeff 0 f * PowerSeries.coeff 2 g +
          PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
          PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  · rw [Finset.range_one, Finset.sum_singleton]
  · rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]

/-- Counterexample on $\mathbb{R}\llbracket X \rrbracket$ at degree $n = 2$ and $x = 1$ showing
that replacing $(1 - X)^2$ by $1 - X^2$ in the exponential argument of the Euler–Seidel zeroth
column generating functions for $K_n$ and $J_n$ fails ($11 \ne 9$ and $7 \ne 5$). -/
theorem egf_eulerSeidel_polyKJ_one_sub_sq_typo_disproof :
    let uTypo : ℝ⟦X⟧ :=
      PowerSeries.X * (PowerSeries.invOneSubPow ℝ 1 : ℝ⟦X⟧).subst (PowerSeries.X ^ 2 : ℝ⟦X⟧)
    PowerSeries.coeff 2
        (PowerSeries.egf (fun n ↦ eulerSeidel (fun k ↦ (polyK ℝ k).eval (1 : ℝ)) n 0)) ≠
      PowerSeries.coeff 2
        (PowerSeries.exp ℝ * (PowerSeries.invOneSubPow ℝ 2 : ℝ⟦X⟧) *
          (PowerSeries.exp ℝ).subst uTypo) ∧
    PowerSeries.coeff 2
        (PowerSeries.egf (fun n ↦ eulerSeidel (fun k ↦ (polyJ ℝ k).eval (1 : ℝ)) n 0)) ≠
      PowerSeries.coeff 2
        (PowerSeries.exp ℝ * (PowerSeries.invOneSubPow ℝ 1 : ℝ⟦X⟧) *
          (PowerSeries.exp ℝ).subst uTypo) := by
  intro uTypo
  have hu0 : PowerSeries.constantCoeff uTypo = 0 := by simp [uTypo]
  have h1X2 : ∀ m : ℕ, PowerSeries.coeff m
      ((PowerSeries.invOneSubPow ℝ 1 : ℝ⟦X⟧).subst (PowerSeries.X ^ 2 : ℝ⟦X⟧)) =
      if 2 ∣ m then 1 else 0 := fun m ↦ by
    rw [PowerSeries.coeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0),
      PowerSeries.invOneSubPow_val_one_eq_invUnitSub_one, PowerSeries.coeff_invUnitsSub]; simp
  have hu_0 : PowerSeries.coeff 0 uTypo = 0 := by dsimp [uTypo]; rw [PowerSeries.coeff_zero_X_mul]
  have hu_1 : PowerSeries.coeff 1 uTypo = 1 := by
    dsimp [uTypo]; rw [PowerSeries.coeff_succ_X_mul, h1X2 0]; simp
  have hu_2 : PowerSeries.coeff 2 uTypo = 0 := by
    dsimp [uTypo]; rw [PowerSeries.coeff_succ_X_mul, h1X2 1]; simp
  have hu_sq2 : PowerSeries.coeff 2 (uTypo ^ 2) = 1 := by
    rw [sq, (coeff_le_two_mul_real uTypo uTypo).2.2, hu_0, hu_1, hu_2]; norm_num
  have hexp_u0 : PowerSeries.coeff 0 ((PowerSeries.exp ℝ).subst uTypo) = 1 := by
    rw [PowerSeries.coeff_subst_eq_sum_range _ hu0 0, Finset.range_one, Finset.sum_singleton,
      pow_zero, PowerSeries.coeff_exp]; simp
  have hexp_u1 : PowerSeries.coeff 1 ((PowerSeries.exp ℝ).subst uTypo) = 1 := by
    rw [PowerSeries.coeff_subst_eq_sum_range _ hu0 1, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, pow_zero, pow_one, PowerSeries.coeff_one, ite_eq_right (by decide),
      hu_1, PowerSeries.coeff_exp]; norm_num
  have hexp_u2 : PowerSeries.coeff 2 ((PowerSeries.exp ℝ).subst uTypo) = (1 / 2 : ℝ) := by
    rw [PowerSeries.coeff_subst_eq_sum_range _ hu0 2, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_one, Finset.sum_singleton, pow_zero, pow_one, PowerSeries.coeff_one,
      ite_eq_right (by decide), hu_2, hu_sq2, PowerSeries.coeff_exp, PowerSeries.coeff_exp,
      PowerSeries.coeff_exp]; norm_num [Nat.factorial]
  have hInv2 : ∀ m : ℕ, PowerSeries.coeff m (PowerSeries.invOneSubPow ℝ 2 : ℝ⟦X⟧) = (m + 1 : ℝ) :=
    fun m ↦ by
      rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
        Nat.choose_one_right]; push_cast; ring
  have hInv1 : ∀ m : ℕ, PowerSeries.coeff m (PowerSeries.invOneSubPow ℝ 1 : ℝ⟦X⟧) = 1 :=
    fun m ↦ by
      rw [PowerSeries.invOneSubPow_val_one_eq_invUnitSub_one, PowerSeries.coeff_invUnitsSub]; simp
  constructor
  · have hL : PowerSeries.coeff 2
        (PowerSeries.egf (fun n ↦ eulerSeidel (fun k ↦ (polyK ℝ k).eval (1 : ℝ)) n 0)) = 11 := by
      rw [PowerSeries.coeff_egf, eulerSeidel_col_zero, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.range_one, Finset.sum_singleton, polyK_zero, polyK_one, polyK_two]
      norm_num [Nat.factorial, Nat.choose]
    have hR : PowerSeries.coeff 2 (PowerSeries.exp ℝ * (PowerSeries.invOneSubPow ℝ 2 : ℝ⟦X⟧) *
        (PowerSeries.exp ℝ).subst uTypo) = 9 := by
      rw [(coeff_le_two_mul_real _ _).2.2, (coeff_le_two_mul_real _ _).1,
        (coeff_le_two_mul_real _ _).2.1, (coeff_le_two_mul_real _ _).2.2, hexp_u0, hexp_u1,
        hexp_u2, hInv2 0, hInv2 1, hInv2 2, PowerSeries.coeff_exp, PowerSeries.coeff_exp,
        PowerSeries.coeff_exp]; norm_num [Nat.factorial]
    rw [hL, hR]; norm_num
  · have hL : PowerSeries.coeff 2
        (PowerSeries.egf (fun n ↦ eulerSeidel (fun k ↦ (polyJ ℝ k).eval (1 : ℝ)) n 0)) = 7 := by
      rw [PowerSeries.coeff_egf, eulerSeidel_col_zero, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.range_one, Finset.sum_singleton, polyJ_zero, polyJ_one, polyJ_two]
      norm_num [Nat.factorial, Nat.choose]
    have hR : PowerSeries.coeff 2 (PowerSeries.exp ℝ * (PowerSeries.invOneSubPow ℝ 1 : ℝ⟦X⟧) *
        (PowerSeries.exp ℝ).subst uTypo) = 5 := by
      rw [(coeff_le_two_mul_real _ _).2.2, (coeff_le_two_mul_real _ _).1,
        (coeff_le_two_mul_real _ _).2.1, (coeff_le_two_mul_real _ _).2.2, hexp_u0, hexp_u1,
        hexp_u2, hInv1 0, hInv1 1, hInv1 2, PowerSeries.coeff_exp, PowerSeries.coeff_exp,
        PowerSeries.coeff_exp]; norm_num [Nat.factorial]
    rw [hL, hR]; norm_num

private lemma eulerSeidel_three_rows {M : Type*} [AddCommMonoid M] (a : ℕ → M) :
    eulerSeidel a 1 0 = a 0 + a 1 ∧ eulerSeidel a 1 1 = a 1 + a 2 ∧
      eulerSeidel a 1 2 = a 2 + a 3 ∧
      eulerSeidel a 2 0 = (a 0 + a 1) + (a 1 + a 2) ∧
      eulerSeidel a 2 1 = (a 1 + a 2) + (a 2 + a 3) ∧
      eulerSeidel a 3 0 = ((a 0 + a 1) + (a 1 + a 2)) + ((a 1 + a 2) + (a 2 + a 3)) := by
  have h0 := eulerSeidel_zero a
  have h10 : eulerSeidel a 1 0 = a 0 + a 1 := by rw [eulerSeidel_succ, h0, h0]
  have h11 : eulerSeidel a 1 1 = a 1 + a 2 := by rw [eulerSeidel_succ, h0, h0]
  have h12 : eulerSeidel a 1 2 = a 2 + a 3 := by rw [eulerSeidel_succ, h0, h0]
  have h20 : eulerSeidel a 2 0 = (a 0 + a 1) + (a 1 + a 2) := by rw [eulerSeidel_succ, h10, h11]
  have h21 : eulerSeidel a 2 1 = (a 1 + a 2) + (a 2 + a 3) := by rw [eulerSeidel_succ, h11, h12]
  exact ⟨h10, h11, h12, h20, h21, by rw [eulerSeidel_succ, h20, h21]⟩

/-- Displayed upper-triangular entries `(0, 0)` through `(3, 0)` of the Euler–Seidel matrix
associated with `polyK`. -/
theorem eulerSeidel_polyK_entries (R : Type*) [CommRing R] [Algebra ℚ R] :
    eulerSeidel (polyK R) 0 0 = 1 ∧
      eulerSeidel (polyK R) 0 1 = Polynomial.X + 2 ∧
      eulerSeidel (polyK R) 0 2 = Polynomial.X ^ 2 + 8 * Polynomial.X + 6 ∧
      eulerSeidel (polyK R) 1 0 = Polynomial.X + 3 ∧
      eulerSeidel (polyK R) 1 1 = Polynomial.X ^ 2 + 9 * Polynomial.X + 8 ∧
      eulerSeidel (polyK R) 1 2 =
        Polynomial.X ^ 3 + 19 * Polynomial.X ^ 2 + 68 * Polynomial.X + 30 ∧
      eulerSeidel (polyK R) 2 0 = Polynomial.X ^ 2 + 10 * Polynomial.X + 11 ∧
      eulerSeidel (polyK R) 2 1 =
        Polynomial.X ^ 3 + 20 * Polynomial.X ^ 2 + 77 * Polynomial.X + 38 ∧
      eulerSeidel (polyK R) 3 0 =
        Polynomial.X ^ 3 + 21 * Polynomial.X ^ 2 + 87 * Polynomial.X + 49 := by
  obtain ⟨h10, h11, h12, h20, h21, h30⟩ := eulerSeidel_three_rows (polyK R)
  rw [eulerSeidel_zero, eulerSeidel_zero, eulerSeidel_zero, h10, h11, h12, h20, h21, h30,
    polyK_zero, polyK_one, polyK_two, polyK_three]
  exact ⟨rfl, rfl, rfl, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Displayed upper-triangular entries `(0, 0)` through `(3, 0)` of the Euler–Seidel matrix
associated with `polyJ`. -/
theorem eulerSeidel_polyJ_entries (R : Type*) [CommRing R] [Algebra ℚ R] :
    eulerSeidel (polyJ R) 0 0 = 1 ∧
      eulerSeidel (polyJ R) 0 1 = Polynomial.X + 1 ∧
      eulerSeidel (polyJ R) 0 2 = Polynomial.X ^ 2 + 6 * Polynomial.X + 2 ∧
      eulerSeidel (polyJ R) 1 0 = Polynomial.X + 2 ∧
      eulerSeidel (polyJ R) 1 1 = Polynomial.X ^ 2 + 7 * Polynomial.X + 3 ∧
      eulerSeidel (polyJ R) 1 2 =
        Polynomial.X ^ 3 + 16 * Polynomial.X ^ 2 + 42 * Polynomial.X + 8 ∧
      eulerSeidel (polyJ R) 2 0 = Polynomial.X ^ 2 + 8 * Polynomial.X + 5 ∧
      eulerSeidel (polyJ R) 2 1 =
        Polynomial.X ^ 3 + 17 * Polynomial.X ^ 2 + 49 * Polynomial.X + 11 ∧
      eulerSeidel (polyJ R) 3 0 =
        Polynomial.X ^ 3 + 18 * Polynomial.X ^ 2 + 57 * Polynomial.X + 16 := by
  obtain ⟨h10, h11, h12, h20, h21, h30⟩ := eulerSeidel_three_rows (polyJ R)
  rw [eulerSeidel_zero, eulerSeidel_zero, eulerSeidel_zero, h10, h11, h12, h20, h21, h30,
    polyJ_zero, polyJ_one, polyJ_two, polyJ_three]
  exact ⟨rfl, rfl, rfl, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Displayed upper-triangular entries `(0, 0)` through `(3, 0)` of the Euler–Seidel matrix
associated with `polyL`. -/
theorem eulerSeidel_polyL_entries (R : Type*) [CommRing R] [Algebra ℚ R] :
    eulerSeidel (polyL R) 0 0 = 1 ∧
      eulerSeidel (polyL R) 0 1 = Polynomial.X ∧
      eulerSeidel (polyL R) 0 2 = Polynomial.X ^ 2 + 4 * Polynomial.X ∧
      eulerSeidel (polyL R) 1 0 = Polynomial.X + 1 ∧
      eulerSeidel (polyL R) 1 1 = Polynomial.X ^ 2 + 5 * Polynomial.X ∧
      eulerSeidel (polyL R) 1 2 =
        Polynomial.X ^ 3 + 13 * Polynomial.X ^ 2 + 22 * Polynomial.X ∧
      eulerSeidel (polyL R) 2 0 = Polynomial.X ^ 2 + 6 * Polynomial.X + 1 ∧
      eulerSeidel (polyL R) 2 1 =
        Polynomial.X ^ 3 + 14 * Polynomial.X ^ 2 + 27 * Polynomial.X ∧
      eulerSeidel (polyL R) 3 0 =
        Polynomial.X ^ 3 + 15 * Polynomial.X ^ 2 + 33 * Polynomial.X + 1 := by
  obtain ⟨h10, h11, h12, h20, h21, h30⟩ := eulerSeidel_three_rows (polyL R)
  rw [eulerSeidel_zero, eulerSeidel_zero, eulerSeidel_zero, h10, h11, h12, h20, h21, h30,
    polyL_zero, polyL_one, polyL_two, polyL_three]
  exact ⟨rfl, rfl, rfl, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Concrete non-vacuity and separation witness on $\mathbb{R}$ and $\mathbb{Q}[X]$ for
`polyK`, `polyJ`, `polyL`, their Euler–Seidel transforms, and the Bell-polynomial identities. -/
theorem exists_bellMorganVoyce_witness :
    Nontrivial ℝ ∧ Nontrivial ℚ[X] ∧
      (polyK ℝ 2).eval 1 = 15 ∧ (polyJ ℝ 2).eval 1 = 9 ∧ (polyL ℝ 2).eval 1 = 5 ∧
      polyK ℚ 2 = Polynomial.X ^ 2 + 8 * Polynomial.X + 6 ∧
      polyJ ℚ 2 = Polynomial.X ^ 2 + 6 * Polynomial.X + 2 ∧
      polyL ℚ 2 = Polynomial.X ^ 2 + 4 * Polynomial.X ∧
      eulerSeidel (polyK ℚ) 2 0 = Polynomial.X ^ 2 + 10 * Polynomial.X + 11 ∧
      eulerSeidel (polyJ ℚ) 2 0 = Polynomial.X ^ 2 + 8 * Polynomial.X + 5 ∧
      eulerSeidel (polyL ℚ) 2 0 = Polynomial.X ^ 2 + 6 * Polynomial.X + 1 ∧
      (polyK ℚ[X] 1).eval Polynomial.X = Polynomial.X + 2 ∧
      (∑ k ∈ Finset.range 3,
          ((2 : ℕ).choose k : ℝ) * (2 : ℝ) ^ k *
            Combinatorics.touchardBellPoly k 1 * Combinatorics.touchardBellPoly (2 - k) (-1)) =
        ∑ k ∈ Finset.range 3,
          (-1 : ℝ) ^ (2 - k) * ((2 : ℕ).stirlingSecond k : ℝ) * (polyL ℝ k).eval 1 := by
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_, polyK_two ℚ, polyJ_two ℚ, polyL_two ℚ,
    (eulerSeidel_polyK_entries ℚ).2.2.2.2.2.2.1,
    (eulerSeidel_polyJ_entries ℚ).2.2.2.2.2.2.1,
    (eulerSeidel_polyL_entries ℚ).2.2.2.2.2.2.1, ?_,
    sum_choose_touchardBellPoly_eq_sum_stirlingSecond_polyL 2 (1 : ℝ)⟩
  · rw [polyK_two]; norm_num
  · rw [polyJ_two]; norm_num
  · rw [polyL_two]; norm_num
  · rw [polyK_one]; simp

end EulerSeidelAndWitness

end Papers.arxiv_2607_13489
