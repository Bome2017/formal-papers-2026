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

/-!
# Factorial Morgan–Voyce Type Polynomials $M_n(x)$ and $N_n(x)$

This module formalizes Section 3 (Part A: the factorial Morgan–Voyce type polynomials $M_n(x)$
and $N_n(x)$) of Taekyun Kim and Dae San Kim, *Study on Morgan-Voyce type polynomials with
Euler-Seidel algorithm* (`arXiv:2607.13489v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_13489.polyMNPair`, `Papers.arxiv_2607_13489.polyM`,
  `Papers.arxiv_2607_13489.polyN`: coupled Morgan–Voyce type polynomial pair $(M_n(X), N_n(X))$
  defined directly by the factorial recurrence $N_n(X) = n X M_{n-1}(X) + n N_{n-1}(X)$ and
  $M_n(X) = n(X + 1) M_{n-1}(X) + n N_{n-1}(X)$ with $M_0(X) = N_0(X) = 1$, together with
  naturality under ring homomorphisms.
- `Papers.arxiv_2607_13489.polyM_eq_factorial_mul_morganVoyceUpper`,
  `Papers.arxiv_2607_13489.polyN_eq_factorial_mul_morganVoyceLower`: factorial bridges
  $M_n(X) = n!\, B_n(X)$ and $N_n(X) = n!\, b_n(X)$ connecting $(M_n, N_n)$ to the classic
  Morgan–Voyce polynomials from Section 2.
- `Papers.arxiv_2607_13489.polyN_eq_polyM_sub`,
  `Papers.arxiv_2607_13489.polyM_succ_eq_three_term`,
  `Papers.arxiv_2607_13489.polyM_eq_sum`: difference relation
  $N_n(X) = M_n(X) - n M_{n-1}(X)$, three-term recurrence
  $M_{n+1}(X) = (n+1)(X+2) M_n(X) - n(n+1) M_{n-1}(X)$, and explicit binomial expansion for
  $M_n(X)$.
- `Papers.arxiv_2607_13489.thm3_1_printed_first_rel_disproof_real`,
  `Papers.arxiv_2607_13489.thm3_1_printed_first_rel_disproof_poly`: disproof of the misprinted
  first relation $N_n(x) = M_n(x) - n N_{n-1}(x)$ in Theorem 3.1.
- `Papers.arxiv_2607_13489.morganVoyceUpper_add`,
  `Papers.arxiv_2607_13489.polyM_add_eq`, `Papers.arxiv_2607_13489.polyN_eq_sum`: addition
  formulas for $B_{n+m}(X)$ and $M_{n+m}(X)$ and the explicit binomial formula for $N_n(X)$.
- `Papers.arxiv_2607_13489.eulerSeidel_polyM_col_zero`,
  `Papers.arxiv_2607_13489.eulerSeidel_polyN_col_zero`,
  `Papers.arxiv_2607_13489.eulerSeidel_polyN_display_typo_disproof`: Euler–Seidel matrices
  associated with $(M_n(X))_{n \ge 0}$ and $(N_n(X))_{n \ge 0}$, verification of their displayed
  entries, and disproof of the cubic display typos for $(1, 1)$ and $(2, 0)$ in the $N_n$ matrix.

## Source correspondence

Source file: `TK_Kim.tex`, Section 3 (lines 201–329):

- Eq. (14) (lines 204–210): `polyMNPair`, `polyM`, `polyN`, `polyM_zero`, `polyN_zero`,
  `polyM_succ`, `polyN_succ`, `polyN_eq_of_pos`, `polyM_eq_of_pos`.
- Low-degree formulas (lines 212–220): `polyM_one` through `polyM_four_factored`, `polyN_one`
  through `polyN_four_factored`, and their `.eval` specializations.
- Eq. (15) (lines 222–225): `polyN_sub_mul_eq`, `eval_polyN_sub_mul_eq`.
- Eqs. (16)–(20) and Theorem 3.1 (lines 226–278): `polyN_eq_polyM_sub`, `eval_polyN_eq_sub`,
  `polyM_succ_eq_three_term`, `eval_polyM_succ_eq_three_term`, `polyM_eq_sum`,
  `eval_polyM_eq_sum`.
- Corollary 3.2 (lines 280–285): `morganVoyceUpper_add`, `polyM_add_eq`, `eval_polyM_add_eq`.
- Eq. (21) and Corollary 3.3 (lines 286–299): `polyN_eq_sum`, `eval_polyN_eq_sum`.
- Euler–Seidel matrices for $M_n(x)$ and $N_n(x)$ (lines 300–329):
  `eulerSeidel_polyM_col_zero`, `eval_eulerSeidel_polyM_col_zero`,
  `eulerSeidel_polyM_0_0`..`eulerSeidel_polyM_3_0`, `eulerSeidel_polyN_col_zero`,
  `eval_eulerSeidel_polyN_col_zero`, `eulerSeidel_polyN_0_0`..`eulerSeidel_polyN_3_0`.

## Formalization Notes

- Section 3, Theorem 3.1 (`arXiv:2607.13489v1`, line 268): the first displayed relation is
  printed as $N_n(x) = M_n(x) - n N_{n-1}(x)$, whereas Eq. (17) (line 233) proves
  $N_n(x) = M_n(x) - n M_{n-1}(x)$. At $n = 2$, $N_2(x) - (M_2(x) - 2 N_1(x)) = -2 \neq 0$ for
  every $x \in \mathbb{R}$. Recorded in `thm3_1_printed_first_rel_disproof_real` and
  `thm3_1_printed_first_rel_disproof_poly`; the valid identity is `polyN_eq_polyM_sub`.
- Section 3, Euler–Seidel matrix for $(N_n(x))_{n \ge 0}$ (`arXiv:2607.13489v1`, lines 323–324):
  entries $(1, 1)$ and $(2, 0)$ are printed as $2x^3 + 7x + 3$ and $2x^3 + 8x + 5$, whereas the
  Euler–Seidel recurrence yields $2x^2 + 7x + 3$ and $2x^2 + 8x + 5$ (the quadratic polynomials
  used by the authors in computing the subsequent entries $(2, 1)$ and $(3, 0)$). Recorded in
  `eulerSeidel_polyN_display_typo_disproof`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2607_13489

/-! ### Coupled recurrence definition of $M_n(X)$ and $N_n(X)$ -/

section PolyMN

/-- Mutual recursive definition of the Morgan–Voyce type polynomial pair
$(M_n(X), N_n(X)) \in R[X] \times R[X]$ over a commutative ring $R$, defined directly from the
coupled factorial recurrence. -/
noncomputable def polyMNPair (R : Type*) [CommRing R] : ℕ → R[X] × R[X]
  | 0 => (1, 1)
  | n + 1 =>
      (((n + 1 : ℕ) : R[X]) * (Polynomial.X + 1) * (polyMNPair R n).1 +
          ((n + 1 : ℕ) : R[X]) * (polyMNPair R n).2,
       ((n + 1 : ℕ) : R[X]) * Polynomial.X * (polyMNPair R n).1 +
          ((n + 1 : ℕ) : R[X]) * (polyMNPair R n).2)

/-- The Morgan–Voyce type polynomial $M_n(X) \in R[X]$. -/
noncomputable def polyM (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  (polyMNPair R n).1

/-- The Morgan–Voyce type polynomial $N_n(X) \in R[X]$. -/
noncomputable def polyN (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  (polyMNPair R n).2

/-- Pattern-matching characterization of `polyMNPair`. -/
theorem polyMNPair_def (R : Type*) [CommRing R] (n : ℕ) :
    polyMNPair R n =
      match n with
      | 0 => (1, 1)
      | n + 1 =>
          (((n + 1 : ℕ) : R[X]) * (Polynomial.X + 1) * (polyMNPair R n).1 +
              ((n + 1 : ℕ) : R[X]) * (polyMNPair R n).2,
           ((n + 1 : ℕ) : R[X]) * Polynomial.X * (polyMNPair R n).1 +
              ((n + 1 : ℕ) : R[X]) * (polyMNPair R n).2) := by
  cases n <;> rfl

/-- Definitional unfolding of `polyM`. -/
theorem polyM_def (R : Type*) [CommRing R] (n : ℕ) : polyM R n = (polyMNPair R n).1 := by rfl

/-- Definitional unfolding of `polyN`. -/
theorem polyN_def (R : Type*) [CommRing R] (n : ℕ) : polyN R n = (polyMNPair R n).2 := by rfl

/-- Base value $M_0(X) = 1$. -/
@[simp, grind =]
theorem polyM_zero (R : Type*) [CommRing R] : polyM R 0 = 1 := by rfl

/-- Base value $N_0(X) = 1$. -/
@[simp, grind =]
theorem polyN_zero (R : Type*) [CommRing R] : polyN R 0 = 1 := by rfl

/-- Successor recurrence $M_{n + 1}(X) = (n + 1)(X + 1) M_n(X) + (n + 1) N_n(X)$. -/
@[simp, grind =]
theorem polyM_succ (R : Type*) [CommRing R] (n : ℕ) :
    polyM R (n + 1) =
      ((n + 1 : ℕ) : R[X]) * (Polynomial.X + 1) * polyM R n +
        ((n + 1 : ℕ) : R[X]) * polyN R n := by rfl

/-- Successor recurrence $N_{n + 1}(X) = (n + 1) X M_n(X) + (n + 1) N_n(X)$. -/
@[simp, grind =]
theorem polyN_succ (R : Type*) [CommRing R] (n : ℕ) :
    polyN R (n + 1) =
      ((n + 1 : ℕ) : R[X]) * Polynomial.X * polyM R n +
        ((n + 1 : ℕ) : R[X]) * polyN R n := by rfl

/-- Predecessor-indexed recurrence $N_n(X) = n X M_{n - 1}(X) + n N_{n - 1}(X)$ for $n \ge 1$. -/
theorem polyN_eq_of_pos (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    polyN R n =
      (n : R[X]) * Polynomial.X * polyM R (n - 1) + (n : R[X]) * polyN R (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Predecessor-indexed recurrence $M_n(X) = n (X + 1) M_{n - 1}(X) + n N_{n - 1}(X)$ for
$n \ge 1$. -/
theorem polyM_eq_of_pos (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    polyM R n =
      (n : R[X]) * (Polynomial.X + 1) * polyM R (n - 1) + (n : R[X]) * polyN R (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Scalar evaluation of the predecessor recurrence for $N_n(x)$ at $n \ge 1$. -/
theorem eval_polyN_eq_of_pos {R : Type*} [CommRing R] (x : R) {n : ℕ} (hn : 1 ≤ n) :
    (polyN R n).eval x =
      (n : R) * x * (polyM R (n - 1)).eval x + (n : R) * (polyN R (n - 1)).eval x := by
  rw [polyN_eq_of_pos R hn]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_X]

/-- Scalar evaluation of the predecessor recurrence for $M_n(x)$ at $n \ge 1$. -/
theorem eval_polyM_eq_of_pos {R : Type*} [CommRing R] (x : R) {n : ℕ} (hn : 1 ≤ n) :
    (polyM R n).eval x =
      (n : R) * (x + 1) * (polyM R (n - 1)).eval x + (n : R) * (polyN R (n - 1)).eval x := by
  rw [polyM_eq_of_pos R hn]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_X,
    Polynomial.eval_one]

private lemma map_polyM_and_polyN {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (polyM R n).map f = polyM S n ∧ (polyN R n).map f = polyN S n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ihM, ihN⟩ := ih
    constructor
    · rw [polyM_succ, polyM_succ]; simp [ihM, ihN]
    · rw [polyN_succ, polyN_succ]; simp [ihM, ihN]

/-- Ring homomorphisms commute with `polyM`. -/
@[simp]
theorem map_polyM {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (polyM R n).map f = polyM S n :=
  (map_polyM_and_polyN f n).1

/-- Ring homomorphisms commute with `polyN`. -/
@[simp]
theorem map_polyN {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (polyN R n).map f = polyN S n :=
  (map_polyM_and_polyN f n).2

end PolyMN

/-! ### Low-degree values, intermediate difference identity, and factorial bridges -/

section LowDegreeAndBridges

/-- Explicit formula $M_1(X) = X + 2$. -/
theorem polyM_one (R : Type*) [CommRing R] : polyM R 1 = Polynomial.X + 2 := by
  rw [polyM_succ R 0, polyM_zero, polyN_zero]
  norm_num; ring

/-- Scalar evaluation $M_1(x) = x + 2$. -/
theorem eval_polyM_one {R : Type*} [CommRing R] (x : R) : (polyM R 1).eval x = x + 2 := by
  rw [polyM_one]; simp

/-- Explicit formula $N_1(X) = X + 1$. -/
theorem polyN_one (R : Type*) [CommRing R] : polyN R 1 = Polynomial.X + 1 := by
  rw [polyN_succ R 0, polyM_zero, polyN_zero]
  norm_num

/-- Scalar evaluation $N_1(x) = x + 1$. -/
theorem eval_polyN_one {R : Type*} [CommRing R] (x : R) : (polyN R 1).eval x = x + 1 := by
  rw [polyN_one]; simp

/-- Explicit expanded formula $M_2(X) = 2 X^2 + 8 X + 6$. -/
theorem polyM_two (R : Type*) [CommRing R] :
    polyM R 2 = 2 * Polynomial.X ^ 2 + 8 * Polynomial.X + 6 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, polyM_succ, polyM_one, polyN_one]
  norm_num; ring

/-- Factored formula $M_2(X) = 2! (X^2 + 4 X + 3)$. -/
theorem polyM_two_factored (R : Type*) [CommRing R] :
    polyM R 2 = ((2 : ℕ).factorial : R[X]) * (Polynomial.X ^ 2 + 4 * Polynomial.X + 3) := by
  rw [polyM_two]; norm_num [Nat.factorial]; ring

/-- Scalar evaluation $M_2(x) = 2 x^2 + 8 x + 6$. -/
theorem eval_polyM_two {R : Type*} [CommRing R] (x : R) :
    (polyM R 2).eval x = 2 * x ^ 2 + 8 * x + 6 := by
  rw [polyM_two]; simp

/-- Factored scalar evaluation $M_2(x) = 2! (x^2 + 4 x + 3)$. -/
theorem eval_polyM_two_factored {R : Type*} [CommRing R] (x : R) :
    (polyM R 2).eval x = ((2 : ℕ).factorial : R) * (x ^ 2 + 4 * x + 3) := by
  rw [polyM_two_factored]; simp

/-- Explicit expanded formula $N_2(X) = 2 X^2 + 6 X + 2$. -/
theorem polyN_two (R : Type*) [CommRing R] :
    polyN R 2 = 2 * Polynomial.X ^ 2 + 6 * Polynomial.X + 2 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, polyN_succ, polyM_one, polyN_one]
  norm_num; ring

/-- Factored formula $N_2(X) = 2! (X^2 + 3 X + 1)$. -/
theorem polyN_two_factored (R : Type*) [CommRing R] :
    polyN R 2 = ((2 : ℕ).factorial : R[X]) * (Polynomial.X ^ 2 + 3 * Polynomial.X + 1) := by
  rw [polyN_two]; norm_num [Nat.factorial]; ring

/-- Scalar evaluation $N_2(x) = 2 x^2 + 6 x + 2$. -/
theorem eval_polyN_two {R : Type*} [CommRing R] (x : R) :
    (polyN R 2).eval x = 2 * x ^ 2 + 6 * x + 2 := by
  rw [polyN_two]; simp

/-- Factored scalar evaluation $N_2(x) = 2! (x^2 + 3 x + 1)$. -/
theorem eval_polyN_two_factored {R : Type*} [CommRing R] (x : R) :
    (polyN R 2).eval x = ((2 : ℕ).factorial : R) * (x ^ 2 + 3 * x + 1) := by
  rw [polyN_two_factored]; simp

/-- Explicit expanded formula $M_3(X) = 6 X^3 + 36 X^2 + 60 X + 24$. -/
theorem polyM_three (R : Type*) [CommRing R] :
    polyM R 3 = 6 * Polynomial.X ^ 3 + 36 * Polynomial.X ^ 2 + 60 * Polynomial.X + 24 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, polyM_succ, polyM_two, polyN_two]
  norm_num; ring

/-- Factored formula $M_3(X) = 3! (X^3 + 6 X^2 + 10 X + 4)$. -/
theorem polyM_three_factored (R : Type*) [CommRing R] :
    polyM R 3 =
      ((3 : ℕ).factorial : R[X]) *
        (Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 + 10 * Polynomial.X + 4) := by
  rw [polyM_three]; norm_num [Nat.factorial]; ring

/-- Scalar evaluation $M_3(x) = 6 x^3 + 36 x^2 + 60 x + 24$. -/
theorem eval_polyM_three {R : Type*} [CommRing R] (x : R) :
    (polyM R 3).eval x = 6 * x ^ 3 + 36 * x ^ 2 + 60 * x + 24 := by
  rw [polyM_three]; simp

/-- Factored scalar evaluation $M_3(x) = 3! (x^3 + 6 x^2 + 10 x + 4)$. -/
theorem eval_polyM_three_factored {R : Type*} [CommRing R] (x : R) :
    (polyM R 3).eval x = ((3 : ℕ).factorial : R) * (x ^ 3 + 6 * x ^ 2 + 10 * x + 4) := by
  rw [polyM_three_factored]; simp

/-- Explicit expanded formula $N_3(X) = 6 X^3 + 30 X^2 + 36 X + 6$. -/
theorem polyN_three (R : Type*) [CommRing R] :
    polyN R 3 = 6 * Polynomial.X ^ 3 + 30 * Polynomial.X ^ 2 + 36 * Polynomial.X + 6 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, polyN_succ, polyM_two, polyN_two]
  norm_num; ring

/-- Factored formula $N_3(X) = 3! (X^3 + 5 X^2 + 6 X + 1)$. -/
theorem polyN_three_factored (R : Type*) [CommRing R] :
    polyN R 3 =
      ((3 : ℕ).factorial : R[X]) *
        (Polynomial.X ^ 3 + 5 * Polynomial.X ^ 2 + 6 * Polynomial.X + 1) := by
  rw [polyN_three]; norm_num [Nat.factorial]; ring

/-- Scalar evaluation $N_3(x) = 6 x^3 + 30 x^2 + 36 x + 6$. -/
theorem eval_polyN_three {R : Type*} [CommRing R] (x : R) :
    (polyN R 3).eval x = 6 * x ^ 3 + 30 * x ^ 2 + 36 * x + 6 := by
  rw [polyN_three]; simp

/-- Factored scalar evaluation $N_3(x) = 3! (x^3 + 5 x^2 + 6 x + 1)$. -/
theorem eval_polyN_three_factored {R : Type*} [CommRing R] (x : R) :
    (polyN R 3).eval x = ((3 : ℕ).factorial : R) * (x ^ 3 + 5 * x ^ 2 + 6 * x + 1) := by
  rw [polyN_three_factored]; simp

/-- Explicit expanded formula $M_4(X) = 24 X^4 + 192 X^3 + 504 X^2 + 480 X + 120$. -/
theorem polyM_four (R : Type*) [CommRing R] :
    polyM R 4 =
      24 * Polynomial.X ^ 4 + 192 * Polynomial.X ^ 3 + 504 * Polynomial.X ^ 2 +
        480 * Polynomial.X + 120 := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, polyM_succ, polyM_three, polyN_three]
  norm_num; ring

/-- Factored formula $M_4(X) = 4! (X^4 + 8 X^3 + 21 X^2 + 20 X + 5)$. -/
theorem polyM_four_factored (R : Type*) [CommRing R] :
    polyM R 4 =
      ((4 : ℕ).factorial : R[X]) *
        (Polynomial.X ^ 4 + 8 * Polynomial.X ^ 3 + 21 * Polynomial.X ^ 2 +
          20 * Polynomial.X + 5) := by
  rw [polyM_four]; norm_num [Nat.factorial]; ring

/-- Scalar evaluation $M_4(x) = 24 x^4 + 192 x^3 + 504 x^2 + 480 x + 120$. -/
theorem eval_polyM_four {R : Type*} [CommRing R] (x : R) :
    (polyM R 4).eval x = 24 * x ^ 4 + 192 * x ^ 3 + 504 * x ^ 2 + 480 * x + 120 := by
  rw [polyM_four]; simp

/-- Factored scalar evaluation $M_4(x) = 4! (x^4 + 8 x^3 + 21 x^2 + 20 x + 5)$. -/
theorem eval_polyM_four_factored {R : Type*} [CommRing R] (x : R) :
    (polyM R 4).eval x =
      ((4 : ℕ).factorial : R) * (x ^ 4 + 8 * x ^ 3 + 21 * x ^ 2 + 20 * x + 5) := by
  rw [polyM_four_factored]; simp

/-- Explicit expanded formula $N_4(X) = 24 X^4 + 168 X^3 + 360 X^2 + 240 X + 24$. -/
theorem polyN_four (R : Type*) [CommRing R] :
    polyN R 4 =
      24 * Polynomial.X ^ 4 + 168 * Polynomial.X ^ 3 + 360 * Polynomial.X ^ 2 +
        240 * Polynomial.X + 24 := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, polyN_succ, polyM_three, polyN_three]
  norm_num; ring

/-- Factored formula $N_4(X) = 4! (X^4 + 7 X^3 + 15 X^2 + 10 X + 1)$. -/
theorem polyN_four_factored (R : Type*) [CommRing R] :
    polyN R 4 =
      ((4 : ℕ).factorial : R[X]) *
        (Polynomial.X ^ 4 + 7 * Polynomial.X ^ 3 + 15 * Polynomial.X ^ 2 +
          10 * Polynomial.X + 1) := by
  rw [polyN_four]; norm_num [Nat.factorial]; ring

/-- Scalar evaluation $N_4(x) = 24 x^4 + 168 x^3 + 360 x^2 + 240 x + 24$. -/
theorem eval_polyN_four {R : Type*} [CommRing R] (x : R) :
    (polyN R 4).eval x = 24 * x ^ 4 + 168 * x ^ 3 + 360 * x ^ 2 + 240 * x + 24 := by
  rw [polyN_four]; simp

/-- Factored scalar evaluation $N_4(x) = 4! (x^4 + 7 x^3 + 15 x^2 + 10 x + 1)$. -/
theorem eval_polyN_four_factored {R : Type*} [CommRing R] (x : R) :
    (polyN R 4).eval x =
      ((4 : ℕ).factorial : R) * (x ^ 4 + 7 * x ^ 3 + 15 * x ^ 2 + 10 * x + 1) := by
  rw [polyN_four_factored]; simp

/-- Difference identity $N_n(X) - n N_{n - 1}(X) = n X M_{n - 1}(X)$ for $n \ge 1$. -/
theorem polyN_sub_mul_eq (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    polyN R n - (n : R[X]) * polyN R (n - 1) = (n : R[X]) * Polynomial.X * polyM R (n - 1) := by
  rw [polyN_eq_of_pos R hn]; ring

/-- Scalar evaluation of $N_n(x) - n N_{n - 1}(x) = n x M_{n - 1}(x)$ for $n \ge 1$. -/
theorem eval_polyN_sub_mul_eq {R : Type*} [CommRing R] (x : R) {n : ℕ} (hn : 1 ≤ n) :
    (polyN R n).eval x - (n : R) * (polyN R (n - 1)).eval x =
      (n : R) * x * (polyM R (n - 1)).eval x := by
  have h := congrArg (Polynomial.eval x) (polyN_sub_mul_eq R hn)
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_X] using h

private lemma polyM_and_polyN_eq_factorial_mul_morganVoyce (R : Type*) [CommRing R] (n : ℕ) :
    polyM R n = (n.factorial : R[X]) * morganVoyceUpper R n ∧
      polyN R n = (n.factorial : R[X]) * morganVoyceLower R n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ihM, ihN⟩ := ih
    constructor
    · rw [polyM_succ, morganVoyceUpper_succ, ihM, ihN, Nat.factorial_succ]
      push_cast; ring
    · rw [polyN_succ, morganVoyceLower_succ, ihM, ihN, Nat.factorial_succ]
      push_cast; ring

/-- Factorial bridge $M_n(X) = n!\, B_n(X)$ connecting `polyM` to `morganVoyceUpper`. -/
theorem polyM_eq_factorial_mul_morganVoyceUpper (R : Type*) [CommRing R] (n : ℕ) :
    polyM R n = (n.factorial : R[X]) * morganVoyceUpper R n :=
  (polyM_and_polyN_eq_factorial_mul_morganVoyce R n).1

/-- Factorial bridge $N_n(X) = n!\, b_n(X)$ connecting `polyN` to `morganVoyceLower`. -/
theorem polyN_eq_factorial_mul_morganVoyceLower (R : Type*) [CommRing R] (n : ℕ) :
    polyN R n = (n.factorial : R[X]) * morganVoyceLower R n :=
  (polyM_and_polyN_eq_factorial_mul_morganVoyce R n).2

/-- Scalar evaluation of the factorial bridge $M_n(x) = n!\, B_n(x)$. -/
theorem eval_polyM_eq_factorial_mul_morganVoyceUpper {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (polyM R n).eval x = (n.factorial : R) * (morganVoyceUpper R n).eval x := by
  rw [polyM_eq_factorial_mul_morganVoyceUpper, Polynomial.eval_mul, Polynomial.eval_natCast]

/-- Scalar evaluation of the factorial bridge $N_n(x) = n!\, b_n(x)$. -/
theorem eval_polyN_eq_factorial_mul_morganVoyceLower {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (polyN R n).eval x = (n.factorial : R) * (morganVoyceLower R n).eval x := by
  rw [polyN_eq_factorial_mul_morganVoyceLower, Polynomial.eval_mul, Polynomial.eval_natCast]

end LowDegreeAndBridges

/-! ### Difference, three-term recurrence, addition formulas, and explicit sums -/

section StructuralIdentities

/-- Difference relation $N_n(X) = M_n(X) - n M_{n - 1}(X)$ for all $n \ge 1$. -/
theorem polyN_eq_polyM_sub (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    polyN R n = polyM R n - (n : R[X]) * polyM R (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [polyN_succ, polyM_succ, Nat.add_sub_cancel]; ring

/-- Scalar evaluation $N_n(x) = M_n(x) - n M_{n - 1}(x)$ for all $n \ge 1$. -/
theorem eval_polyN_eq_sub {R : Type*} [CommRing R] (x : R) {n : ℕ} (hn : 1 ≤ n) :
    (polyN R n).eval x = (polyM R n).eval x - (n : R) * (polyM R (n - 1)).eval x := by
  have h := congrArg (Polynomial.eval x) (polyN_eq_polyM_sub R hn)
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_natCast] using h

/-- Counterexample over $\mathbb{R}$ showing that the misprinted identity
$N_n(x) = M_n(x) - n N_{n - 1}(x)$ fails at $n = 2$ for every $x \in \mathbb{R}$, where the
left-hand side minus the right-hand side equals $-2 \neq 0$. -/
theorem thm3_1_printed_first_rel_disproof_real (x : ℝ) :
    (polyN ℝ 2).eval x ≠ (polyM ℝ 2).eval x - 2 * (polyN ℝ 1).eval x := by
  rw [eval_polyN_two, eval_polyM_two, eval_polyN_one]
  intro h; linarith

/-- Polynomial counterexample over $\mathbb{R}[X]$ showing that
$N_2(X) \neq M_2(X) - 2 N_1(X)$. -/
theorem thm3_1_printed_first_rel_disproof_poly :
    polyN ℝ 2 ≠ polyM ℝ 2 - 2 * polyN ℝ 1 := by
  intro h
  have h0 := congrArg (Polynomial.eval (0 : ℝ)) h
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat] at h0
  exact thm3_1_printed_first_rel_disproof_real 0 h0

/-- Three-term recurrence $M_{n + 1}(X) = (n + 1)(X + 2) M_n(X) - n(n + 1) M_{n - 1}(X)$ for all
$n \ge 1$. -/
theorem polyM_succ_eq_three_term (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    polyM R (n + 1) =
      ((n + 1 : ℕ) : R[X]) * (Polynomial.X + 2) * polyM R n -
        ((n * (n + 1) : ℕ) : R[X]) * polyM R (n - 1) := by
  rw [polyM_succ, polyN_eq_polyM_sub R hn]
  push_cast; ring

/-- Scalar evaluation of the three-term recurrence for $M_{n + 1}(x)$ at $n \ge 1$. -/
theorem eval_polyM_succ_eq_three_term {R : Type*} [CommRing R] (x : R) {n : ℕ} (hn : 1 ≤ n) :
    (polyM R (n + 1)).eval x =
      ((n + 1 : ℕ) : R) * (x + 2) * (polyM R n).eval x -
        ((n * (n + 1) : ℕ) : R) * (polyM R (n - 1)).eval x := by
  have h := congrArg (Polynomial.eval x) (polyM_succ_eq_three_term R hn)
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat] using h

/-- Explicit binomial coefficient formula
$M_n(X) = n! \sum_{k=0}^{n} \binom{n + k + 1}{n - k} X^k$. -/
theorem polyM_eq_sum (R : Type*) [CommRing R] (n : ℕ) :
    polyM R n =
      (n.factorial : R[X]) *
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((n + k + 1).choose (n - k) : R) * Polynomial.X ^ k := by
  rw [polyM_eq_factorial_mul_morganVoyceUpper, morganVoyceUpper_eq_sum]

/-- Scalar evaluation of the explicit binomial formula for $M_n(x)$. -/
theorem eval_polyM_eq_sum {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (polyM R n).eval x =
      (n.factorial : R) *
        ∑ k ∈ Finset.range (n + 1), ((n + k + 1).choose (n - k) : R) * x ^ k := by
  rw [polyM_eq_sum, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_finsetSum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Addition formula $B_{n + m}(X) = B_n(X) B_m(X) - B_{n - 1}(X) B_{m - 1}(X)$ for the classic
Morgan–Voyce polynomials $B_n(X)$ whenever $n, m \ge 1$. -/
theorem morganVoyceUpper_add (R : Type*) [CommRing R] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    morganVoyceUpper R (n + m) =
      morganVoyceUpper R n * morganVoyceUpper R m -
        morganVoyceUpper R (n - 1) * morganVoyceUpper R (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have htwo (j : ℕ) :
      (morganVoyceUpper R (n + (j + 1)) =
        morganVoyceUpper R n * morganVoyceUpper R (j + 1) -
          morganVoyceUpper R (n - 1) * morganVoyceUpper R j) ∧
      (morganVoyceUpper R (n + (j + 2)) =
        morganVoyceUpper R n * morganVoyceUpper R (j + 2) -
          morganVoyceUpper R (n - 1) * morganVoyceUpper R (j + 1)) := by
    have hB1 : morganVoyceUpper R 1 = Polynomial.X + 2 := by
      rw [morganVoyceUpper_succ R 0, morganVoyceUpper_zero, morganVoyceLower_zero]; ring
    have hB2 : morganVoyceUpper R 2 = (Polynomial.X + 2) * morganVoyceUpper R 1 - 1 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, morganVoyceUpper_succ_eq R le_rfl, Nat.sub_self,
        morganVoyceUpper_zero]
    induction j with
    | zero =>
      constructor
      · rw [morganVoyceUpper_succ_eq R hn, hB1, morganVoyceUpper_zero]; ring
      · have hn1 : 1 ≤ n + 1 := by omega
        rw [show n + (0 + 2) = (n + 1) + 1 by omega, morganVoyceUpper_succ_eq R hn1,
          Nat.add_sub_cancel, morganVoyceUpper_succ_eq R hn, hB2, hB1]; ring
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have hnj : 1 ≤ n + (j + 2) := by omega
      have hj1 : 1 ≤ j + 1 := by omega
      have hj2 : 1 ≤ j + 2 := by omega
      have hL : morganVoyceUpper R (n + (j + 3)) =
          (Polynomial.X + 2) * morganVoyceUpper R (n + (j + 2)) -
            morganVoyceUpper R (n + (j + 1)) := by
        simpa [Nat.add_assoc] using morganVoyceUpper_succ_eq R hnj
      have hR3 : morganVoyceUpper R (j + 3) =
          (Polynomial.X + 2) * morganVoyceUpper R (j + 2) - morganVoyceUpper R (j + 1) := by
        simpa using morganVoyceUpper_succ_eq R hj2
      have hR2 : morganVoyceUpper R (j + 2) =
          (Polynomial.X + 2) * morganVoyceUpper R (j + 1) - morganVoyceUpper R j := by
        simpa using morganVoyceUpper_succ_eq R hj1
      rw [hL, ih.2, ih.1, hR3, hR2]; ring
  simpa using (htwo k).1

/-- Addition formula
$M_{n + m}(X) = \binom{n + m}{n} \bigl(M_n(X) M_m(X) - n m M_{n - 1}(X) M_{m - 1}(X)\bigr)$ for
all $n, m \ge 1$. -/
theorem polyM_add_eq (R : Type*) [CommRing R] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    polyM R (n + m) =
      ((n + m).choose n : R[X]) *
        (polyM R n * polyM R m -
          ((n * m : ℕ) : R[X]) * polyM R (n - 1) * polyM R (m - 1)) := by
  have hfac_n : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
  have hfac_m : m * (m - 1).factorial = m.factorial := Nat.mul_factorial_pred (by omega)
  have hchoose : (n + m).choose n * n.factorial * m.factorial = (n + m).factorial := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n m)
  rw [polyM_eq_factorial_mul_morganVoyceUpper R (n + m), morganVoyceUpper_add R hn hm,
    polyM_eq_factorial_mul_morganVoyceUpper R n, polyM_eq_factorial_mul_morganVoyceUpper R m,
    polyM_eq_factorial_mul_morganVoyceUpper R (n - 1),
    polyM_eq_factorial_mul_morganVoyceUpper R (m - 1)]
  have hcast_n : (n : R[X]) * ((n - 1).factorial : R[X]) = (n.factorial : R[X]) := by
    rw [← Nat.cast_mul, hfac_n]
  have hcast_m : (m : R[X]) * ((m - 1).factorial : R[X]) = (m.factorial : R[X]) := by
    rw [← Nat.cast_mul, hfac_m]
  have hcast_ch :
      ((n + m).choose n : R[X]) * (n.factorial : R[X]) * (m.factorial : R[X]) =
        ((n + m).factorial : R[X]) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, hchoose]
  calc
    ((n + m).factorial : R[X]) *
        (morganVoyceUpper R n * morganVoyceUpper R m -
          morganVoyceUpper R (n - 1) * morganVoyceUpper R (m - 1))
      = (((n + m).choose n : R[X]) * (n.factorial : R[X]) * (m.factorial : R[X])) *
          (morganVoyceUpper R n * morganVoyceUpper R m -
            morganVoyceUpper R (n - 1) * morganVoyceUpper R (m - 1)) := by rw [hcast_ch]
    _ = ((n + m).choose n : R[X]) *
          (((n.factorial : R[X]) * morganVoyceUpper R n) *
              ((m.factorial : R[X]) * morganVoyceUpper R m) -
            ((n : R[X]) * ((n - 1).factorial : R[X])) *
              ((m : R[X]) * ((m - 1).factorial : R[X])) *
              (morganVoyceUpper R (n - 1) * morganVoyceUpper R (m - 1))) := by
        rw [hcast_n, hcast_m]; ring
    _ = ((n + m).choose n : R[X]) *
          (((n.factorial : R[X]) * morganVoyceUpper R n) *
              ((m.factorial : R[X]) * morganVoyceUpper R m) -
            ((n * m : ℕ) : R[X]) *
              (((n - 1).factorial : R[X]) * morganVoyceUpper R (n - 1)) *
              (((m - 1).factorial : R[X]) * morganVoyceUpper R (m - 1))) := by
        push_cast; ring

/-- Scalar evaluation of the addition formula for $M_{n + m}(x)$ at $n, m \ge 1$. -/
theorem eval_polyM_add_eq {R : Type*} [CommRing R] (x : R) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (polyM R (n + m)).eval x =
      ((n + m).choose n : R) *
        ((polyM R n).eval x * (polyM R m).eval x -
          ((n * m : ℕ) : R) * (polyM R (n - 1)).eval x * (polyM R (m - 1)).eval x) := by
  have h := congrArg (Polynomial.eval x) (polyM_add_eq R hn hm)
  simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_natCast] using h

/-- Explicit binomial coefficient formula
$N_n(X) = n! \sum_{k=0}^{n} \binom{n + k}{n - k} X^k$. -/
theorem polyN_eq_sum (R : Type*) [CommRing R] (n : ℕ) :
    polyN R n =
      (n.factorial : R[X]) *
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((n + k).choose (n - k) : R) * Polynomial.X ^ k := by
  rw [polyN_eq_factorial_mul_morganVoyceLower, morganVoyceLower_eq_sum]

/-- Scalar evaluation of the explicit binomial formula for $N_n(x)$. -/
theorem eval_polyN_eq_sum {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (polyN R n).eval x =
      (n.factorial : R) *
        ∑ k ∈ Finset.range (n + 1), ((n + k).choose (n - k) : R) * x ^ k := by
  rw [polyN_eq_sum, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_finsetSum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by simp

end StructuralIdentities

/-! ### Euler–Seidel matrices for $M_n(X)$ and $N_n(X)$ -/

section EulerSeidelMN

/-- Initial column of the Euler–Seidel matrix associated with $(M_n(X))_{n \ge 0}$:
$a_{n, 0}(X) = \sum_{k=0}^{n} \binom{n}{k} M_k(X)$. -/
theorem eulerSeidel_polyM_col_zero (R : Type*) [CommRing R] (n : ℕ) :
    eulerSeidel (polyM R) n 0 = ∑ k ∈ Finset.range (n + 1), (n.choose k : R[X]) * polyM R k := by
  rw [eulerSeidel_col_zero]
  exact Finset.sum_congr rfl fun k _ ↦ nsmul_eq_mul _ _

/-- Scalar evaluation of the initial column of the Euler–Seidel matrix for $(M_n(x))_{n \ge 0}$. -/
theorem eval_eulerSeidel_polyM_col_zero {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (eulerSeidel (polyM R) n 0).eval x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (polyM R k).eval x := by
  rw [eulerSeidel_polyM_col_zero, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Entry $(0, 0)$ of the Euler–Seidel matrix for $(M_n(X))_{n \ge 0}$. -/
theorem eulerSeidel_polyM_0_0 (R : Type*) [CommRing R] : eulerSeidel (polyM R) 0 0 = 1 := by
  rw [eulerSeidel_zero, polyM_zero]

/-- Entry $(0, 1)$ of the Euler–Seidel matrix for $(M_n(X))_{n \ge 0}$. -/
theorem eulerSeidel_polyM_0_1 (R : Type*) [CommRing R] :
    eulerSeidel (polyM R) 0 1 = Polynomial.X + 2 := by
  rw [eulerSeidel_zero, polyM_one]

/-- Entry $(0, 2)$ of the Euler–Seidel matrix for $(M_n(X))_{n \ge 0}$. -/
theorem eulerSeidel_polyM_0_2 (R : Type*) [CommRing R] :
    eulerSeidel (polyM R) 0 2 = 2 * Polynomial.X ^ 2 + 8 * Polynomial.X + 6 := by
  rw [eulerSeidel_zero, polyM_two]

/-- Entry $(1, 0)$ of the Euler–Seidel matrix for $(M_n(X))_{n \ge 0}$. -/
theorem eulerSeidel_polyM_1_0 (R : Type*) [CommRing R] :
    eulerSeidel (polyM R) 1 0 = Polynomial.X + 3 := by
  rw [eulerSeidel_succ, eulerSeidel_polyM_0_0, eulerSeidel_polyM_0_1]; ring

/-- Entry $(1, 1)$ of the Euler–Seidel matrix for $(M_n(X))_{n \ge 0}$. -/
theorem eulerSeidel_polyM_1_1 (R : Type*) [CommRing R] :
    eulerSeidel (polyM R) 1 1 = 2 * Polynomial.X ^ 2 + 9 * Polynomial.X + 8 := by
  rw [eulerSeidel_succ, eulerSeidel_polyM_0_1, eulerSeidel_polyM_0_2]; ring

/-- Entry $(1, 2)$ of the Euler–Seidel matrix for $(M_n(X))_{n \ge 0}$. -/
theorem eulerSeidel_polyM_1_2 (R : Type*) [CommRing R] :
    eulerSeidel (polyM R) 1 2 =
      6 * Polynomial.X ^ 3 + 38 * Polynomial.X ^ 2 + 68 * Polynomial.X + 30 := by
  rw [eulerSeidel_succ, eulerSeidel_polyM_0_2, eulerSeidel_zero, polyM_three]; ring

/-- Entry $(2, 0)$ of the Euler–Seidel matrix for $(M_n(X))_{n \ge 0}$. -/
theorem eulerSeidel_polyM_2_0 (R : Type*) [CommRing R] :
    eulerSeidel (polyM R) 2 0 = 2 * Polynomial.X ^ 2 + 10 * Polynomial.X + 11 := by
  rw [eulerSeidel_succ, eulerSeidel_polyM_1_0, eulerSeidel_polyM_1_1]; ring

/-- Entry $(2, 1)$ of the Euler–Seidel matrix for $(M_n(X))_{n \ge 0}$. -/
theorem eulerSeidel_polyM_2_1 (R : Type*) [CommRing R] :
    eulerSeidel (polyM R) 2 1 =
      6 * Polynomial.X ^ 3 + 40 * Polynomial.X ^ 2 + 77 * Polynomial.X + 38 := by
  rw [eulerSeidel_succ, eulerSeidel_polyM_1_1, eulerSeidel_polyM_1_2]; ring

/-- Entry $(3, 0)$ of the Euler–Seidel matrix for $(M_n(X))_{n \ge 0}$. -/
theorem eulerSeidel_polyM_3_0 (R : Type*) [CommRing R] :
    eulerSeidel (polyM R) 3 0 =
      6 * Polynomial.X ^ 3 + 42 * Polynomial.X ^ 2 + 87 * Polynomial.X + 49 := by
  rw [eulerSeidel_succ, eulerSeidel_polyM_2_0, eulerSeidel_polyM_2_1]; ring

/-- Initial column of the Euler–Seidel matrix associated with $(N_n(X))_{n \ge 0}$:
$a_{n, 0}(X) = \sum_{k=0}^{n} \binom{n}{k} N_k(X)$. -/
theorem eulerSeidel_polyN_col_zero (R : Type*) [CommRing R] (n : ℕ) :
    eulerSeidel (polyN R) n 0 = ∑ k ∈ Finset.range (n + 1), (n.choose k : R[X]) * polyN R k := by
  rw [eulerSeidel_col_zero]
  exact Finset.sum_congr rfl fun k _ ↦ nsmul_eq_mul _ _

/-- Scalar evaluation of the initial column of the Euler–Seidel matrix for $(N_n(x))_{n \ge 0}$. -/
theorem eval_eulerSeidel_polyN_col_zero {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (eulerSeidel (polyN R) n 0).eval x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (polyN R k).eval x := by
  rw [eulerSeidel_polyN_col_zero, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Entry $(0, 0)$ of the Euler–Seidel matrix for $(N_n(X))_{n \ge 0}$. -/
theorem eulerSeidel_polyN_0_0 (R : Type*) [CommRing R] : eulerSeidel (polyN R) 0 0 = 1 := by
  rw [eulerSeidel_zero, polyN_zero]

/-- Entry $(0, 1)$ of the Euler–Seidel matrix for $(N_n(X))_{n \ge 0}$. -/
theorem eulerSeidel_polyN_0_1 (R : Type*) [CommRing R] :
    eulerSeidel (polyN R) 0 1 = Polynomial.X + 1 := by
  rw [eulerSeidel_zero, polyN_one]

/-- Entry $(0, 2)$ of the Euler–Seidel matrix for $(N_n(X))_{n \ge 0}$. -/
theorem eulerSeidel_polyN_0_2 (R : Type*) [CommRing R] :
    eulerSeidel (polyN R) 0 2 = 2 * Polynomial.X ^ 2 + 6 * Polynomial.X + 2 := by
  rw [eulerSeidel_zero, polyN_two]

/-- Entry $(1, 0)$ of the Euler–Seidel matrix for $(N_n(X))_{n \ge 0}$. -/
theorem eulerSeidel_polyN_1_0 (R : Type*) [CommRing R] :
    eulerSeidel (polyN R) 1 0 = Polynomial.X + 2 := by
  rw [eulerSeidel_succ, eulerSeidel_polyN_0_0, eulerSeidel_polyN_0_1]; ring

/-- Entry $(1, 1)$ of the Euler–Seidel matrix for $(N_n(X))_{n \ge 0}$. -/
theorem eulerSeidel_polyN_1_1 (R : Type*) [CommRing R] :
    eulerSeidel (polyN R) 1 1 = 2 * Polynomial.X ^ 2 + 7 * Polynomial.X + 3 := by
  rw [eulerSeidel_succ, eulerSeidel_polyN_0_1, eulerSeidel_polyN_0_2]; ring

/-- Entry $(1, 2)$ of the Euler–Seidel matrix for $(N_n(X))_{n \ge 0}$. -/
theorem eulerSeidel_polyN_1_2 (R : Type*) [CommRing R] :
    eulerSeidel (polyN R) 1 2 =
      6 * Polynomial.X ^ 3 + 32 * Polynomial.X ^ 2 + 42 * Polynomial.X + 8 := by
  rw [eulerSeidel_succ, eulerSeidel_polyN_0_2, eulerSeidel_zero, polyN_three]; ring

/-- Entry $(2, 0)$ of the Euler–Seidel matrix for $(N_n(X))_{n \ge 0}$. -/
theorem eulerSeidel_polyN_2_0 (R : Type*) [CommRing R] :
    eulerSeidel (polyN R) 2 0 = 2 * Polynomial.X ^ 2 + 8 * Polynomial.X + 5 := by
  rw [eulerSeidel_succ, eulerSeidel_polyN_1_0, eulerSeidel_polyN_1_1]; ring

/-- Entry $(2, 1)$ of the Euler–Seidel matrix for $(N_n(X))_{n \ge 0}$. -/
theorem eulerSeidel_polyN_2_1 (R : Type*) [CommRing R] :
    eulerSeidel (polyN R) 2 1 =
      6 * Polynomial.X ^ 3 + 34 * Polynomial.X ^ 2 + 49 * Polynomial.X + 11 := by
  rw [eulerSeidel_succ, eulerSeidel_polyN_1_1, eulerSeidel_polyN_1_2]; ring

/-- Entry $(3, 0)$ of the Euler–Seidel matrix for $(N_n(X))_{n \ge 0}$. -/
theorem eulerSeidel_polyN_3_0 (R : Type*) [CommRing R] :
    eulerSeidel (polyN R) 3 0 =
      6 * Polynomial.X ^ 3 + 36 * Polynomial.X ^ 2 + 57 * Polynomial.X + 16 := by
  rw [eulerSeidel_succ, eulerSeidel_polyN_2_0, eulerSeidel_polyN_2_1]; ring

/-- Counterexample in $\mathbb{R}[X]$ and at $x = 2 \in \mathbb{R}$ showing that the $(1, 1)$ and
$(2, 0)$ entries of the Euler–Seidel matrix for $(N_n(x))_{n \ge 0}$ differ from the cubic typos
$2 x^3 + 7 x + 3$ and $2 x^3 + 8 x + 5$ printed in the source matrix display. -/
theorem eulerSeidel_polyN_display_typo_disproof :
    eulerSeidel (polyN ℝ) 1 1 ≠ 2 * Polynomial.X ^ 3 + 7 * Polynomial.X + 3 ∧
      eulerSeidel (polyN ℝ) 2 0 ≠ 2 * Polynomial.X ^ 3 + 8 * Polynomial.X + 5 ∧
      (eulerSeidel (polyN ℝ) 1 1).eval 2 ≠ 2 * (2 : ℝ) ^ 3 + 7 * 2 + 3 ∧
      (eulerSeidel (polyN ℝ) 2 0).eval 2 ≠ 2 * (2 : ℝ) ^ 3 + 8 * 2 + 5 := by
  have h11 : (eulerSeidel (polyN ℝ) 1 1).eval 2 ≠ 2 * (2 : ℝ) ^ 3 + 7 * 2 + 3 := by
    rw [eulerSeidel_polyN_1_1]; simp
  have h20 : (eulerSeidel (polyN ℝ) 2 0).eval 2 ≠ 2 * (2 : ℝ) ^ 3 + 8 * 2 + 5 := by
    rw [eulerSeidel_polyN_2_0]; simp
  refine ⟨fun h ↦ h11 ?_, fun h ↦ h20 ?_, h11, h20⟩
  · simpa using congrArg (Polynomial.eval (2 : ℝ)) h
  · simpa using congrArg (Polynomial.eval (2 : ℝ)) h

/-- Non-vacuity witness on $\mathbb{R}$ and $\mathbb{Q}[X]$ for the Morgan–Voyce type
polynomials $M_n(x)$, $N_n(x)$, and their Euler–Seidel matrices. -/
theorem exists_factorialMorganVoyce_witness :
    Nontrivial ℝ ∧ Nontrivial ℚ[X] ∧
      (polyM ℝ 3).eval 1 = 126 ∧ (polyN ℝ 3).eval 1 = 78 ∧
      polyM ℚ 2 = 2 * Polynomial.X ^ 2 + 8 * Polynomial.X + 6 ∧
      polyN ℚ 2 = 2 * Polynomial.X ^ 2 + 6 * Polynomial.X + 2 ∧
      (eulerSeidel (polyM ℝ) 3 0).eval 1 = 184 ∧
      (eulerSeidel (polyN ℝ) 3 0).eval 1 = 115 := by
  refine ⟨inferInstance, inferInstance, ?_, ?_, polyM_two ℚ, polyN_two ℚ, ?_, ?_⟩
  · rw [eval_polyM_three]; norm_num
  · rw [eval_polyN_three]; norm_num
  · rw [eulerSeidel_polyM_3_0]; simp; norm_num
  · rw [eulerSeidel_polyN_3_0]; simp; norm_num

end EulerSeidelMN

end Papers.arxiv_2607_13489
