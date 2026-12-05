module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Singh Mehta, "A note on the multiple
   zeta functions and their variants at identical arguments", arXiv:2603.27266,
   https://arxiv.org/abs/2603.27266, DOI: https://doi.org/10.1007/s44007-026-00253-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import Mathlib.RingTheory.PowerSeries.Log

import TauCeti.RingTheory.PowerSeries.Log

/-!
# Exponential Bell Polynomials, Generating Series, and Newton Recurrence Solvers

This module develops the recursive definitions, formal exponential generating functions, bridge to
`ordBellPoly`, and closed-form Newton recurrence solvers for exponential partial Bell polynomials
$B_{n,k}(x)$ (`Papers.arxiv_2603_27266.expPartialBellPoly`) and complete Bell polynomials
$Y_n(x)$ (`Papers.arxiv_2603_27266.expCompleteBellPoly`) used in Sections 2 and 3 of
Pawan Singh Mehta, *A note on the multiple zeta functions and their variants at identical arguments*
(`arXiv:2603.27266`).

## Main declarations

- `Papers.arxiv_2603_27266.expPartialBellPoly`, `expPartialBellPoly_def`,
  `expPartialBellPoly_zero_zero`, `expPartialBellPoly_succ_zero`, `expPartialBellPoly_zero_succ`,
  `expPartialBellPoly_succ_succ`, `expPartialBellPoly_eq_zero_of_lt`, `expPartialBellPoly_self`,
  `expPartialBellPoly_one`, `expPartialBellPoly_congr`, `expPartialBellPoly_congr_sub`,
  `map_expPartialBellPoly`, `expPartialBellPoly_one_one`, `expPartialBellPoly_two_one`,
  `expPartialBellPoly_two_two`, `expPartialBellPoly_three_one`, `expPartialBellPoly_three_two`,
  `expPartialBellPoly_three_three`: exponential partial Bell polynomials over arbitrary semirings.
- `Papers.arxiv_2603_27266.expCompleteBellPoly`, `expCompleteBellPoly_def`,
  `expCompleteBellPoly_zero`, `expCompleteBellPoly_one`, `expCompleteBellPoly_succ`,
  `expCompleteBellPoly_congr`, `map_expCompleteBellPoly`, `expCompleteBellPoly_two`,
  `expCompleteBellPoly_three`: exponential complete Bell polynomials and low-degree evaluations.
- `Papers.arxiv_2603_27266.coeff_pow_eq_factorial_div_mul_expPartialBellPoly`,
  `Papers.arxiv_2603_27266.subst_exp_mk_inv_factorial`,
  `Papers.arxiv_2603_27266.coeff_subst_exp_eq_inv_factorial_mul_expCompleteBellPoly`,
  `Papers.arxiv_2603_27266.expPartialBellPoly_eq_factorial_div_mul_ordBellPoly`: exponential
  generating functions and bridge to `ordBellPoly`.
- `Papers.arxiv_2603_27266.eq_inv_factorial_mul_expCompleteBellPoly_of_rec`,
  `Papers.arxiv_2603_27266.eq_signed_inv_factorial_mul_expCompleteBellPoly_of_rec`: closed-form
  Newton recurrence solvers over commutative $\mathbb{Q}$-algebras.

## Source correspondence

Corresponds to `Overleaf_MZF_identical_agrgument.tex`
(Sections 2 and 3, lines 280–332 and 343–416):
- Partial Bell polynomial definition and low-degree examples (lines 282–294):
  `expPartialBellPoly` and API.
- Complete Bell polynomial definition, examples, and EGF `\label{gen-complete-Bell}`
  (lines 311–318, 327–332): `expCompleteBellPoly`, `subst_exp_mk_inv_factorial`,
  `coeff_subst_exp_eq_inv_factorial_mul_expCompleteBellPoly`.
- Recurrence `\label{rec-ai}` and ODE/EGF solver (lines 343–376, 399–410):
  `eq_inv_factorial_mul_expCompleteBellPoly_of_rec`,
  `eq_signed_inv_factorial_mul_expCompleteBellPoly_of_rec`.

## Formalization Notes

None for these Section 2–3 definitions and recurrence identities (noting that proof line 361 in
the source prints `g(x)` instead of `p(x)`).
-/

@[expose] public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2603_27266

/-! ### 1. Core Definitions and Basic Properties -/

section Semiring

variable {R : Type*} [Semiring R]

/-- The exponential partial Bell polynomial $B_{n, k}(x_1, x_2, \dots)$ evaluated on a
$1$-indexed sequence `x : ℕ → R` (with `x 0` unused), defined via Comtet's triangular recurrence:
$B_{0, 0}(x) = 1$, $B_{n+1, 0}(x) = B_{0, k+1}(x) = 0$, and
$B_{n+1, k+1}(x) = \sum_{j=1}^{n+1} \binom{n}{j - 1} x_j B_{n + 1 - j, k}(x)$. -/
def expPartialBellPoly : ℕ → ℕ → (ℕ → R) → R
  | 0, 0, _ => 1
  | _ + 1, 0, _ => 0
  | 0, _ + 1, _ => 0
  | n + 1, k + 1, x =>
    ∑ j ∈ Finset.Icc 1 (n + 1),
      (n.choose (j - 1) : R) * x j * expPartialBellPoly (n + 1 - j) k x

/-- Pattern-matching characterization of `expPartialBellPoly`. -/
theorem expPartialBellPoly_def (n k : ℕ) (x : ℕ → R) :
    expPartialBellPoly n k x =
      match n, k with
      | 0, 0 => 1
      | _ + 1, 0 => 0
      | 0, _ + 1 => 0
      | m + 1, l + 1 =>
        ∑ j ∈ Finset.Icc 1 (m + 1),
          (m.choose (j - 1) : R) * x j * expPartialBellPoly (m + 1 - j) l x := by
  cases n <;> cases k <;> rfl

/-- Boundary vanishing $B_{n + 1, 0}(x) = 0$. -/
@[simp, grind =]
theorem expPartialBellPoly_succ_zero (n : ℕ) (x : ℕ → R) : expPartialBellPoly (n + 1) 0 x = 0 :=
  rfl

/-- Boundary vanishing $B_{0, k + 1}(x) = 0$. -/
@[simp, grind =]
theorem expPartialBellPoly_zero_succ (k : ℕ) (x : ℕ → R) : expPartialBellPoly 0 (k + 1) x = 0 :=
  rfl

/-- Base value $B_{0, 0}(x) = 1$. -/
@[simp, grind =]
theorem expPartialBellPoly_zero_zero (x : ℕ → R) : expPartialBellPoly 0 0 x = 1 :=
  rfl

/-- Comtet's triangular recurrence for `expPartialBellPoly`. -/
theorem expPartialBellPoly_succ_succ (n k : ℕ) (x : ℕ → R) :
    expPartialBellPoly (n + 1) (k + 1) x =
      ∑ j ∈ Finset.Icc 1 (n + 1),
        (n.choose (j - 1) : R) * x j * expPartialBellPoly (n + 1 - j) k x :=
  rfl

/-- Vanishing above the diagonal: $B_{n, k}(x) = 0$ whenever $n < k$. -/
theorem expPartialBellPoly_eq_zero_of_lt {n k : ℕ} (h : n < k) (x : ℕ → R) :
    expPartialBellPoly n k x = 0 := by
  induction k generalizing n with
  | zero => exact absurd h (Nat.not_lt_zero n)
  | succ k ih =>
    cases n with
    | zero => exact expPartialBellPoly_zero_succ k x
    | succ n =>
      rw [expPartialBellPoly_succ_succ]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
        rw [ih (by omega), mul_zero]

/-- Main-diagonal evaluation $B_{n, n}(x) = x_1^n$. -/
@[simp, grind =]
theorem expPartialBellPoly_self (n : ℕ) (x : ℕ → R) : expPartialBellPoly n n x = x 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [expPartialBellPoly_succ_succ, Finset.sum_eq_single 1]
    · simp [ih, pow_succ']
    · intro j hj _
      rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
      rw [expPartialBellPoly_eq_zero_of_lt (by omega), mul_zero]
    · exact fun h1 ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos n⟩) h1

/-- First-column evaluation: $B_{n, 1}(x) = x_n$ for all $n \ge 1$. -/
theorem expPartialBellPoly_one {n : ℕ} (hn : 1 ≤ n) (x : ℕ → R) :
    expPartialBellPoly n 1 x = x n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [expPartialBellPoly_succ_succ, Finset.sum_eq_single (m + 1)]
  · simp
  · intro j hj _
    rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m + 1 - j by omega)
    rw [hr, expPartialBellPoly_succ_zero, mul_zero]
  · exact fun hm ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩) hm

/-- Support congruence: $B_{n, k}(x)$ depends only on $x_1, \dots, x_n$. -/
theorem expPartialBellPoly_congr {n k : ℕ} {x y : ℕ → R}
    (h : ∀ m, 1 ≤ m → m ≤ n → x m = y m) :
    expPartialBellPoly n k x = expPartialBellPoly n k y := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [expPartialBellPoly_succ_succ, expPartialBellPoly_succ_succ]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      rw [h j hj1 hj2, ih fun m hm1 hm2 ↦ h m hm1 (by omega)]

/-- Sharpened support congruence: for $1 \le k$, $B_{n, k}(x)$ depends only on
$x_1, \dots, x_{n - k + 1}$. -/
theorem expPartialBellPoly_congr_sub {n k : ℕ} (hk : 1 ≤ k) {x y : ℕ → R}
    (h : ∀ m, 1 ≤ m → m ≤ n - k + 1 → x m = y m) :
    expPartialBellPoly n k x = expPartialBellPoly n k y := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction k' generalizing n with
  | zero =>
    rcases n with _ | n
    · simp
    · rw [expPartialBellPoly_one (Nat.succ_pos n), expPartialBellPoly_one (Nat.succ_pos n)]
      exact h (n + 1) (Nat.succ_pos n) (by simp)
  | succ k' ih =>
    rcases lt_or_ge n (k' + 2) with hlt | hle
    · rw [expPartialBellPoly_eq_zero_of_lt hlt, expPartialBellPoly_eq_zero_of_lt hlt]
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      rw [expPartialBellPoly_succ_succ, expPartialBellPoly_succ_succ]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      rcases lt_or_ge (n' + 1 - j) (k' + 1) with hlt' | _
      · rw [expPartialBellPoly_eq_zero_of_lt hlt', expPartialBellPoly_eq_zero_of_lt hlt',
          mul_zero, mul_zero]
      · rw [h j hj1 (by omega), ih fun m hm1 hm2 ↦ h m hm1 (by omega)]

/-- Semiring homomorphism compatibility for `expPartialBellPoly`. -/
theorem map_expPartialBellPoly {S : Type*} [Semiring S] (f : R →+* S) (n k : ℕ) (x : ℕ → R) :
    f (expPartialBellPoly n k x) = expPartialBellPoly n k (fun m ↦ f (x m)) := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [expPartialBellPoly_succ_succ, expPartialBellPoly_succ_succ, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_mul, map_natCast, ih]

/-- Concrete evaluation $B_{1, 1}(x) = x_1$. -/
theorem expPartialBellPoly_one_one (x : ℕ → R) : expPartialBellPoly 1 1 x = x 1 :=
  expPartialBellPoly_one le_rfl x

/-- Concrete evaluation $B_{2, 1}(x) = x_2$. -/
theorem expPartialBellPoly_two_one (x : ℕ → R) : expPartialBellPoly 2 1 x = x 2 :=
  expPartialBellPoly_one (by decide) x

/-- Concrete evaluation $B_{2, 2}(x) = x_1^2$. -/
theorem expPartialBellPoly_two_two (x : ℕ → R) : expPartialBellPoly 2 2 x = x 1 ^ 2 :=
  expPartialBellPoly_self 2 x

/-- Concrete evaluation $B_{3, 1}(x) = x_3$. -/
theorem expPartialBellPoly_three_one (x : ℕ → R) : expPartialBellPoly 3 1 x = x 3 :=
  expPartialBellPoly_one (by decide) x

/-- Concrete evaluation $B_{3, 3}(x) = x_1^3$. -/
theorem expPartialBellPoly_three_three (x : ℕ → R) : expPartialBellPoly 3 3 x = x 1 ^ 3 :=
  expPartialBellPoly_self 3 x

/-- The $n$-th exponential complete Bell polynomial
$Y_n(x_1, \dots, x_n) = \sum_{k=0}^{n} B_{n, k}(x_1, \dots, x_n)$ over any semiring $R$. -/
def expCompleteBellPoly (n : ℕ) (x : ℕ → R) : R :=
  ∑ k ∈ Finset.range (n + 1), expPartialBellPoly n k x

/-- Definitional expansion of `expCompleteBellPoly`. -/
theorem expCompleteBellPoly_def (n : ℕ) (x : ℕ → R) :
    expCompleteBellPoly n x = ∑ k ∈ Finset.range (n + 1), expPartialBellPoly n k x :=
  rfl

/-- Base value $Y_0(x) = 1$. -/
@[simp, grind =]
theorem expCompleteBellPoly_zero (x : ℕ → R) : expCompleteBellPoly 0 x = 1 := by
  simp [expCompleteBellPoly_def]

/-- First evaluation $Y_1(x) = x_1$. -/
@[simp, grind =]
theorem expCompleteBellPoly_one (x : ℕ → R) : expCompleteBellPoly 1 x = x 1 := by
  rw [expCompleteBellPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Binomial recurrence $Y_{n + 1}(x) = \sum_{j = 1}^{n + 1} \binom{n}{j - 1} x_j Y_{n + 1 - j}(x)$
over any semiring $R$. -/
theorem expCompleteBellPoly_succ (n : ℕ) (x : ℕ → R) :
    expCompleteBellPoly (n + 1) x =
      ∑ j ∈ Finset.Icc 1 (n + 1),
        (n.choose (j - 1) : R) * x j * expCompleteBellPoly (n + 1 - j) x := by
  rw [expCompleteBellPoly_def, Finset.sum_range_succ', expPartialBellPoly_succ_zero, add_zero]
  simp_rw [expPartialBellPoly_succ_succ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
  rw [← Finset.mul_sum, expCompleteBellPoly_def]
  congr 1
  have hsub : n + 1 - j ≤ n := Nat.sub_le_iff_le_add.mpr (by linarith)
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hsub)) fun k hk hknot ↦ ?_
  rw [Finset.mem_range] at hk hknot
  have hlt : n + 1 - j < k := not_le.mp (mt Nat.lt_succ_of_le hknot)
  exact expPartialBellPoly_eq_zero_of_lt hlt x

/-- Support congruence: $Y_n(x)$ depends only on $x_1, \dots, x_n$. -/
theorem expCompleteBellPoly_congr {n : ℕ} {x y : ℕ → R}
    (h : ∀ m, 1 ≤ m → m ≤ n → x m = y m) :
    expCompleteBellPoly n x = expCompleteBellPoly n y :=
  Finset.sum_congr rfl fun _ _ ↦ expPartialBellPoly_congr h

/-- Semiring homomorphism compatibility for `expCompleteBellPoly`. -/
theorem map_expCompleteBellPoly {S : Type*} [Semiring S] (f : R →+* S) (n : ℕ) (x : ℕ → R) :
    f (expCompleteBellPoly n x) = expCompleteBellPoly n (fun m ↦ f (x m)) := by
  rw [expCompleteBellPoly_def, expCompleteBellPoly_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ map_expPartialBellPoly f n k x

end Semiring

section LowDegreeComm

variable {R : Type*} [CommSemiring R]

/-- Concrete evaluation $B_{3, 2}(x) = 3 x_1 x_2$ over a commutative semiring. -/
theorem expPartialBellPoly_three_two (x : ℕ → R) : expPartialBellPoly 3 2 x = 3 * x 1 * x 2 := by
  rw [expPartialBellPoly_succ_succ, show Finset.Icc 1 3 = {1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  rw [expPartialBellPoly_one (by decide), expPartialBellPoly_one (by decide),
    expPartialBellPoly_zero_succ]
  norm_num
  ring

/-- Concrete evaluation $Y_2(x) = x_1^2 + x_2$ over a commutative semiring. -/
theorem expCompleteBellPoly_two (x : ℕ → R) : expCompleteBellPoly 2 x = x 1 ^ 2 + x 2 := by
  rw [expCompleteBellPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    expPartialBellPoly_succ_zero, zero_add, expPartialBellPoly_two_one, expPartialBellPoly_two_two,
    add_comm]

/-- Concrete evaluation $Y_3(x) = x_1^3 + 3 x_1 x_2 + x_3$ over a commutative semiring. -/
theorem expCompleteBellPoly_three (x : ℕ → R) :
    expCompleteBellPoly 3 x = x 1 ^ 3 + 3 * x 1 * x 2 + x 3 := by
  rw [expCompleteBellPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, expPartialBellPoly_succ_zero, zero_add,
    expPartialBellPoly_three_one, expPartialBellPoly_three_two, expPartialBellPoly_three_three]
  ring

end LowDegreeComm

/-! ### 2. Formal Power Series EGFs, Bridge to `ordBellPoly`, and Recurrences -/

section ExponentialSubst

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private noncomputable def bellExpGen (x : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else algebraMap ℚ R (1 / (m.factorial : ℚ)) * x m

private lemma constantCoeff_bellExpGen (x : ℕ → R) :
    PowerSeries.constantCoeff (bellExpGen x) = 0 := by
  simp [bellExpGen]

private lemma bellExpGen_eq_of_constantCoeff_zero {g : R⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 0) :
    bellExpGen (fun m ↦ (m.factorial : R) * PowerSeries.coeff m g) = g := by
  ext m
  cases m with
  | zero => simpa [bellExpGen] using hg.symm
  | succ m =>
    simp only [bellExpGen, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul]
    rw [one_div_mul_cancel (by positivity : ((m + 1).factorial : ℚ) ≠ 0), map_one, one_mul]

omit [Algebra ℚ R] in
private lemma sum_range_succ_mul_eq_sum_Icc (n : ℕ) (f : ℕ → R) :
    ∑ i ∈ Finset.range (n + 1), f i = ∑ j ∈ Finset.Icc 1 (n + 1), f (j - 1) := by
  symm
  refine Finset.sum_bij (fun j _ ↦ j - 1)
    (fun j hj ↦ Finset.mem_range.mpr (by
      rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩; omega))
    (fun a ha b hb h ↦ by
      rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩
      rcases Finset.mem_Icc.mp hb with ⟨hb1, _⟩
      omega)
    (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos i,
      Nat.succ_le_of_lt (Finset.mem_range.mp hi)⟩, Nat.add_sub_cancel i 1⟩)
    (fun _ _ ↦ rfl)

omit [Algebra ℚ R] in
private lemma derivative_eq_derivative_mul_iff (p g q : R⟦X⟧) :
    d⁄dX p = d⁄dX g * q ↔
      ∀ n : ℕ, ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) p =
        ∑ j ∈ Finset.Icc 1 (n + 1),
          ((j : ℕ) : R) * PowerSeries.coeff j g * PowerSeries.coeff (n + 1 - j) q := by
  have hrhs : ∀ n, PowerSeries.coeff n (d⁄dX g * q) =
      ∑ j ∈ Finset.Icc 1 (n + 1),
        ((j : ℕ) : R) * PowerSeries.coeff j g * PowerSeries.coeff (n + 1 - j) q := fun n ↦ by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ_mul_eq_sum_Icc]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [Nat.add_sub_cancel, PowerSeries.coeff_derivative, Nat.cast_add_one,
      mul_comm _ ((j' : R) + 1), Nat.succ_sub_succ_eq_sub]
  constructor
  · intro h n
    have hn := congrArg (PowerSeries.coeff n) h
    rw [PowerSeries.coeff_derivative, mul_comm _ ((n : R) + 1), ← Nat.cast_add_one] at hn
    exact hn.trans (hrhs n)
  · intro h
    ext n
    rw [PowerSeries.coeff_derivative, mul_comm _ ((n : R) + 1), ← Nat.cast_add_one, hrhs n, h n]

private lemma algebraMap_succ_mul_inv_factorial (n : ℕ) (a : R) :
    ((n + 1 : ℕ) : R) * (algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) * a) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * a := by
  rw [← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 2
  rw [Nat.factorial_succ]
  push_cast
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

private lemma algebraMap_inv_factorial_sub_mul_inv_factorial_sub {n j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) :
    algebraMap ℚ R (1 / ((j - 1).factorial : ℚ)) *
        algebraMap ℚ R (1 / ((n + 1 - j).factorial : ℚ)) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.choose (j - 1) : R) := by
  rw [← map_mul, ← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 1
  have hle : j - 1 ≤ n := by omega
  have hsub : n - (j - 1) = n + 1 - j := by omega
  have hch : (n.choose (j - 1) : ℚ) * ((j - 1).factorial : ℚ) *
      ((n + 1 - j).factorial : ℚ) = (n.factorial : ℚ) := by
    rw [← hsub]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hpos : (n.factorial : ℚ) ≠ 0 ∧ ((j - 1).factorial : ℚ) ≠ 0 ∧
      ((n + 1 - j).factorial : ℚ) ≠ 0 := ⟨by positivity, by positivity, by positivity⟩
  field_simp [hpos.1, hpos.2.1, hpos.2.2]
  linarith

private lemma coeff_partialBellSeries_eq_pow (x : ℕ → R) (k : ℕ) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * expPartialBellPoly n k x) =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) • (bellExpGen x ^ k) := by
  have : HasUniqueDiv R := .of_module_rat R
  let F : ℕ → R⟦X⟧ := fun k ↦
    PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * expPartialBellPoly n k x
  let G : R⟦X⟧ := bellExpGen x
  change F k = algebraMap ℚ R (1 / (k.factorial : ℚ)) • (G ^ k)
  induction k with
  | zero =>
    ext n
    cases n <;> simp [F]
  | succ k ih =>
    have hF_deriv : d⁄dX (F (k + 1)) = d⁄dX G * F k := by
      rw [derivative_eq_derivative_mul_iff]
      intro n
      simp only [F, PowerSeries.coeff_mk, algebraMap_succ_mul_inv_factorial,
        expPartialBellPoly_succ_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj1
      simp only [G, bellExpGen, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, algebraMap_succ_mul_inv_factorial, Nat.add_sub_cancel]
      have hfac := algebraMap_inv_factorial_sub_mul_inv_factorial_sub (R := R) hj1 hj2
      simp only [Nat.add_sub_cancel] at hfac
      calc
        algebraMap ℚ R (1 / (n.factorial : ℚ)) *
            ((n.choose j' : R) * x (j' + 1) * expPartialBellPoly (n + 1 - (j' + 1)) k x)
            = (algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.choose j' : R)) *
                x (j' + 1) * expPartialBellPoly (n + 1 - (j' + 1)) k x := by ring
        _ = (algebraMap ℚ R (1 / (j'.factorial : ℚ)) * x (j' + 1)) *
              (algebraMap ℚ R (1 / ((n + 1 - (j' + 1)).factorial : ℚ)) *
                expPartialBellPoly (n + 1 - (j' + 1)) k x) := by rw [← hfac]; ring
    have hRHS_deriv :
        d⁄dX (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) • (G ^ (k + 1))) =
          d⁄dX G * (algebraMap ℚ R (1 / (k.factorial : ℚ)) • (G ^ k)) := by
      rw [Derivation.map_smul, PowerSeries.derivative_pow, Nat.add_sub_cancel]
      simp_rw [PowerSeries.smul_eq_C_mul]
      have hfac :
          PowerSeries.C (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ))) * ((k + 1 : ℕ) : R⟦X⟧) =
            PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) := by
        rw [← map_natCast (PowerSeries.C (R := R)) (k + 1), ← map_mul]
        congr 1
        rw [← map_natCast (algebraMap ℚ R), ← map_mul]
        congr 1
        rw [Nat.factorial_succ]
        push_cast
        have hk : (k.factorial : ℚ) ≠ 0 := by positivity
        field_simp
      calc
        PowerSeries.C (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ))) *
            (((k + 1 : ℕ) : R⟦X⟧) * G ^ k * d⁄dX G)
            = (PowerSeries.C (algebraMap ℚ R (1 / ((k + 1).factorial : ℚ))) *
                ((k + 1 : ℕ) : R⟦X⟧)) * (d⁄dX G * G ^ k) := by ring
        _ = d⁄dX G * (PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) * G ^ k) := by
          rw [hfac]; ring
    refine PowerSeries.derivative.ext ?_ ?_
    · rw [hF_deriv, ih, ← hRHS_deriv]
    · simp only [F, G, PowerSeries.constantCoeff_mk, expPartialBellPoly_zero_succ, mul_zero,
        PowerSeries.constantCoeff_smul, map_pow, constantCoeff_bellExpGen,
        zero_pow (Nat.succ_ne_zero k), smul_zero]

/-- Power-series coefficient identity for exponential partial Bell polynomials:
for any `g : R⟦X⟧` with zero constant term,
$[X^n](g^k) = \frac{k!}{n!} B_{n, k}(1!\,[X^1]g,\, 2!\,[X^2]g, \dots)$. -/
theorem coeff_pow_eq_factorial_div_mul_expPartialBellPoly {g : R⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 0) (n k : ℕ) :
    PowerSeries.coeff n (g ^ k) =
      algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) *
        expPartialBellPoly n k (fun m ↦ (m.factorial : R) * PowerSeries.coeff m g) := by
  let x : ℕ → R := fun m ↦ (m.factorial : R) * PowerSeries.coeff m g
  have hgx : bellExpGen x = g := bellExpGen_eq_of_constantCoeff_zero hg
  have hser := congrArg (PowerSeries.coeff n) (coeff_partialBellSeries_eq_pow x k)
  rw [hgx, PowerSeries.coeff_mk, PowerSeries.coeff_smul, smul_eq_mul] at hser
  have hk_ne : (k.factorial : ℚ) ≠ 0 := by positivity
  calc
    PowerSeries.coeff n (g ^ k)
        = (k.factorial : R) *
            (algebraMap ℚ R (1 / (k.factorial : ℚ)) * PowerSeries.coeff n (g ^ k)) := by
          rw [← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
            mul_one_div_cancel hk_ne, map_one, one_mul]
    _ = (k.factorial : R) *
          (algebraMap ℚ R (1 / (n.factorial : ℚ)) * expPartialBellPoly n k x) := by rw [hser]
    _ = algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) * expPartialBellPoly n k x := by
          rw [← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul, mul_one_div]

/-- Exponential generating series for `expCompleteBellPoly`:
$\exp\!\left(\sum_{m \ge 1} x_m \frac{X^m}{m!}\right) = \sum_{n \ge 0} Y_n(x) \frac{X^n}{n!}$. -/
theorem subst_exp_mk_inv_factorial (x : ℕ → R) :
    (PowerSeries.exp R).subst
        (PowerSeries.mk fun m ↦ if m = 0 then 0 else algebraMap ℚ R (1 / (m.factorial : ℚ)) * x m) =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * expCompleteBellPoly n x := by
  have : HasUniqueDiv R := .of_module_rat R
  let H : R⟦X⟧ :=
    PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * expCompleteBellPoly n x
  let G : R⟦X⟧ := bellExpGen x
  change (PowerSeries.exp R).subst G = H
  have hH_const : PowerSeries.constantCoeff H = 1 := by simp [H]
  have hG_const : PowerSeries.constantCoeff G = 0 := constantCoeff_bellExpGen x
  have hH_deriv : d⁄dX H = d⁄dX G * H := by
    rw [derivative_eq_derivative_mul_iff]
    intro n
    simp only [H, PowerSeries.coeff_mk, algebraMap_succ_mul_inv_factorial, expCompleteBellPoly_succ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj1
    simp only [G, bellExpGen, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, algebraMap_succ_mul_inv_factorial, Nat.add_sub_cancel]
    have hfac := algebraMap_inv_factorial_sub_mul_inv_factorial_sub (R := R) hj1 hj2
    simp only [Nat.add_sub_cancel] at hfac
    calc
      algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          ((n.choose j' : R) * x (j' + 1) * expCompleteBellPoly (n + 1 - (j' + 1)) x)
          = (algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.choose j' : R)) *
              x (j' + 1) * expCompleteBellPoly (n + 1 - (j' + 1)) x := by ring
      _ = (algebraMap ℚ R (1 / (j'.factorial : ℚ)) * x (j' + 1)) *
            (algebraMap ℚ R (1 / ((n + 1 - (j' + 1)).factorial : ℚ)) *
              expCompleteBellPoly (n + 1 - (j' + 1)) x) := by rw [← hfac]; ring
  have hlog : PowerSeries.logOf H = G := by
    refine PowerSeries.derivative.ext ?_ ?_
    · have hunit : IsUnit H := PowerSeries.isUnit_iff_constantCoeff.mpr (hH_const ▸ isUnit_one)
      refine hunit.mul_right_cancel ?_
      rw [← PowerSeries.logDeriv_def, PowerSeries.logDeriv_mul H hH_const, hH_deriv]
    · rw [PowerSeries.constantCoeff_logOf hH_const, hG_const]
  rw [← hlog, PowerSeries.subst_exp_logOf hH_const]

/-- Coefficient formula for formal exponential composition: if `[X^0] g = 0`, then
$[X^n]\exp(g) = \frac{1}{n!} Y_n(1!\,[X^1]g,\, 2!\,[X^2]g, \dots)$. -/
theorem coeff_subst_exp_eq_inv_factorial_mul_expCompleteBellPoly {g : R⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 0) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp R).subst g) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        expCompleteBellPoly n (fun m ↦ (m.factorial : R) * PowerSeries.coeff m g) := by
  let x : ℕ → R := fun m ↦ (m.factorial : R) * PowerSeries.coeff m g
  have hgx : bellExpGen x = g := bellExpGen_eq_of_constantCoeff_zero hg
  have hsub := congrArg (PowerSeries.coeff n) (subst_exp_mk_inv_factorial x)
  change PowerSeries.coeff n ((PowerSeries.exp R).subst (bellExpGen x)) =
    PowerSeries.coeff n
      (PowerSeries.mk fun m ↦ algebraMap ℚ R (1 / (m.factorial : ℚ)) * expCompleteBellPoly m x)
    at hsub
  simpa [hgx, PowerSeries.coeff_mk] using hsub

/-- Bridge between exponential partial Bell polynomials and ordinary partial Bell polynomials
(`ordBellPoly`): $B_{n, k}(x) = \frac{n!}{k!} \widehat{B}_{n, k}(x_1 / 1!, x_2 / 2!, \dots)$. -/
theorem expPartialBellPoly_eq_factorial_div_mul_ordBellPoly (n k : ℕ) (x : ℕ → R) :
    expPartialBellPoly n k x =
      algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        ordBellPoly n k (fun m ↦ algebraMap ℚ R (1 / (m.factorial : ℚ)) * x m) := by
  let g : R⟦X⟧ :=
    PowerSeries.mk fun m ↦ if m = 0 then 0 else algebraMap ℚ R (1 / (m.factorial : ℚ)) * x m
  have hg0 : PowerSeries.constantCoeff g = 0 := by simp [g]
  have hx : ∀ m, 1 ≤ m → m ≤ n →
      (m.factorial : R) * PowerSeries.coeff m g = x m := fun m hm1 _ ↦ by
    simp only [g, PowerSeries.coeff_mk, show m ≠ 0 by omega, ↓reduceIte, ← mul_assoc,
      ← map_natCast (algebraMap ℚ R), ← map_mul]
    rw [mul_one_div_cancel (by positivity : (m.factorial : ℚ) ≠ 0), map_one, one_mul]
  have hcoeff := coeff_pow_eq_factorial_div_mul_expPartialBellPoly hg0 n k
  rw [expPartialBellPoly_congr hx, PowerSeries.coeff_pow_of_constantCoeff_eq_zero hg0] at hcoeff
  have hord :
      ordBellPoly n k (fun m ↦ PowerSeries.coeff m g) =
        ordBellPoly n k (fun m ↦ algebraMap ℚ R (1 / (m.factorial : ℚ)) * x m) :=
    ordBellPoly_congr fun m hm1 _ ↦ by simp [g, show m ≠ 0 by omega]
  rw [hord] at hcoeff
  have hfac : ((n.factorial : ℚ) / (k.factorial : ℚ)) *
      ((k.factorial : ℚ) / (n.factorial : ℚ)) = 1 := by
    have hn_ne : (n.factorial : ℚ) ≠ 0 := by positivity
    have hk_ne : (k.factorial : ℚ) ≠ 0 := by positivity
    field_simp [hn_ne, hk_ne]
  calc
    expPartialBellPoly n k x
        = algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
            (algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) *
              expPartialBellPoly n k x) := by
          rw [← mul_assoc, ← map_mul, hfac, map_one, one_mul]
    _ = algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
          ordBellPoly n k (fun m ↦ algebraMap ℚ R (1 / (m.factorial : ℚ)) * x m) := by
          rw [← hcoeff]

/-- Newton-type recurrence closed form: if $a_0 = 1$ and
$r\, a_r = \sum_{j = 1}^{r} a_{r - j} b_j$ for all $r \ge 1$, then
$a_r = \frac{1}{r!} Y_r(0!\, b_1, 1!\, b_2, \dots, (r - 1)!\, b_r)$. -/
theorem eq_inv_factorial_mul_expCompleteBellPoly_of_rec {a b : ℕ → R} (ha0 : a 0 = 1)
    (hrec : ∀ r : ℕ, 1 ≤ r → (r : R) * a r = ∑ j ∈ Finset.Icc 1 r, a (r - j) * b j) (r : ℕ) :
    a r = algebraMap ℚ R (1 / (r.factorial : ℚ)) *
      expCompleteBellPoly r (fun m ↦ ((m - 1).factorial : R) * b m) := by
  have : HasUniqueDiv R := .of_module_rat R
  let p : R⟦X⟧ := PowerSeries.mk a
  let g : R⟦X⟧ := PowerSeries.mk fun m ↦
    if m = 0 then 0 else algebraMap ℚ R (1 / (m : ℚ)) * b m
  have hp0 : PowerSeries.constantCoeff p = 1 := by simpa [p] using ha0
  have hg0 : PowerSeries.constantCoeff g = 0 := by simp [g]
  have hderiv : d⁄dX p = d⁄dX g * p := by
    rw [derivative_eq_derivative_mul_iff]
    intro n
    simp only [p, PowerSeries.coeff_mk, hrec (n + 1) (Nat.succ_pos n)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
    simp only [g, PowerSeries.coeff_mk, show j ≠ 0 by omega, ↓reduceIte, ← mul_assoc,
      ← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_one_div_cancel (by positivity : (j : ℚ) ≠ 0), map_one, one_mul, mul_comm (b j)]
  have hp_eq : p = (PowerSeries.exp R).subst g := by
    have hlog : PowerSeries.logOf p = g := by
      refine PowerSeries.derivative.ext ?_ ?_
      · have hunit : IsUnit p := PowerSeries.isUnit_iff_constantCoeff.mpr (hp0 ▸ isUnit_one)
        refine hunit.mul_right_cancel ?_
        rw [← PowerSeries.logDeriv_def, PowerSeries.logDeriv_mul p hp0, hderiv]
      · rw [PowerSeries.constantCoeff_logOf hp0, hg0]
    rw [← hlog, PowerSeries.subst_exp_logOf hp0]
  have hx : ∀ m, 1 ≤ m → m ≤ r →
      (m.factorial : R) * PowerSeries.coeff m g = ((m - 1).factorial : R) * b m := by
    intro m hm1 _
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
    simp only [g, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul]
    congr 2
    rw [Nat.factorial_succ]
    push_cast
    have hm_ne : ((m' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  have hcoeff := congrArg (PowerSeries.coeff r) hp_eq
  rw [coeff_subst_exp_eq_inv_factorial_mul_expCompleteBellPoly hg0 r,
    expCompleteBellPoly_congr hx] at hcoeff
  simpa [p] using hcoeff

/-- Alternating Newton-type recurrence closed form: if $f_0 = 1$ and
$r\, f_r = \sum_{j = 1}^{r} (-1)^{j - 1} f_{r - j} b_j$ for all $r \ge 1$, then
$f_r = \frac{(-1)^r}{r!} Y_r\bigl(-0!\, b_1, -1!\, b_2, \dots, -(r - 1)!\, b_r\bigr)$. -/
theorem eq_signed_inv_factorial_mul_expCompleteBellPoly_of_rec {f b : ℕ → R} (hf0 : f 0 = 1)
    (hrec : ∀ r : ℕ, 1 ≤ r → (r : R) * f r =
      ∑ j ∈ Finset.Icc 1 r, (-1 : R) ^ (j - 1) * f (r - j) * b j) (r : ℕ) :
    f r = (-1 : R) ^ r * (algebraMap ℚ R (1 / (r.factorial : ℚ)) *
      expCompleteBellPoly r (fun m ↦ -(((m - 1).factorial : R) * b m))) := by
  let a : ℕ → R := fun m ↦ (-1 : R) ^ m * f m
  have ha0 : a 0 = 1 := by simp [a, hf0]
  have ha_rec : ∀ m : ℕ, 1 ≤ m → (m : R) * a m =
      ∑ j ∈ Finset.Icc 1 m, a (m - j) * (-b j) := by
    intro m hm1
    dsimp only [a]
    rw [mul_left_comm, hrec m hm1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    have hpow : (-1 : R) ^ m * (-1 : R) ^ (j - 1) = -((-1 : R) ^ (m - j)) := by
      have hm_eq : m = (m - j) + (j - 1) + 1 := by omega
      have hsq : (-1 : R) ^ (j - 1) * (-1 : R) ^ (j - 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (-1 : R) ^ m * (-1 : R) ^ (j - 1)
            = (-1 : R) ^ (m - j) * ((-1 : R) ^ (j - 1) * (-1 : R) ^ (j - 1)) * (-1 : R) := by
              nth_rw 1 [hm_eq]
              rw [pow_add, pow_add, pow_one]; ring
        _ = -((-1 : R) ^ (m - j)) := by rw [hsq]; ring
    calc
      (-1 : R) ^ m * ((-1 : R) ^ (j - 1) * f (m - j) * b j)
          = ((-1 : R) ^ m * (-1 : R) ^ (j - 1)) * f (m - j) * b j := by ring
      _ = (-1 : R) ^ (m - j) * f (m - j) * (-b j) := by rw [hpow]; ring
  have hmain := eq_inv_factorial_mul_expCompleteBellPoly_of_rec ha0 ha_rec r
  have har : (-1 : R) ^ r * a r = f r := by
    dsimp only [a]
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [← har, hmain]
  congr 2
  exact expCompleteBellPoly_congr fun m _ _ ↦ by ring

end ExponentialSubst

end Papers.arxiv_2603_27266
