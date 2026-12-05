module

/- Source paper attribution (adapted work):
   Adapted from: Karl Dilcher, Seon-Hong Kim, Kenneth B. Stolarsky,
   "Properties of two Chebyshev-like polynomial sequences", arXiv:2607.16940v1,
   https://arxiv.org/abs/2607.16940v1. Copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2607_16940.Companion

import PaperLib.Algebra.Polynomial.ReciprocalIrreducibility
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Resultants and Discriminants of `p_n(z)` and `q_n(z)`

Formalization of Section 5 of Karl Dilcher, Seon-Hong Kim, and Kenneth B. Stolarsky,
*"Properties of two Chebyshev-like polynomial sequences"* (`arXiv:2607.16940v1`), evaluating the
resultants `Res(p_n, p_{n+1})`, `Res(p_n, q_{n+1})`, and `Res(p_n, q_n)` as well as the derivative
identities and the discriminant `Disc(p_n)` of the Chebyshev-like reciprocal polynomials `p_n(z)`
and `q_n(z)`.

## Main declarations

* Consecutive resultants of `p_n(z)` (Proposition 5.2, equation (5.8)):
  `Papers.arxiv_2607_16940.resultant_pPoly_succ_int`,
  `Papers.arxiv_2607_16940.resultant_pPoly_succ_deg`,
  `Papers.arxiv_2607_16940.resultant_pPoly_succ`.
* Mixed resultants of `p_n(z)` and `q_n(z)` (Proposition 5.3, equations (5.10), (5.11),
  (5.13)–(5.16)):
  `Papers.arxiv_2607_16940.resultant_pPoly_qPoly_succ_eq_int`,
  `Papers.arxiv_2607_16940.resultant_pPoly_qPoly_succ_int`,
  `Papers.arxiv_2607_16940.resultant_pPoly_qPoly_succ_deg_eq`,
  `Papers.arxiv_2607_16940.resultant_pPoly_qPoly_succ_deg`,
  `Papers.arxiv_2607_16940.resultant_pPoly_qPoly_succ_eq`,
  `Papers.arxiv_2607_16940.resultant_pPoly_qPoly_succ`,
  `Papers.arxiv_2607_16940.resultant_pPoly_qPoly_eq_resultant_mul`,
  `Papers.arxiv_2607_16940.resultant_pPoly_qPoly_eq_mul_pred`,
  `Papers.arxiv_2607_16940.eval_qPoly_eq_eval_pPoly_of_sq_eq_neg_one`,
  `Papers.arxiv_2607_16940.resultant_qPoly_X_sq_add_one_eq_eval_I`,
  `Papers.arxiv_2607_16940.resultant_qPoly_X_sq_add_one_eq_eval_I_pPoly`,
  `Papers.arxiv_2607_16940.eval_I_pPoly_eq_div_sum`,
  `Papers.arxiv_2607_16940.eval_neg_I_pPoly_eq_div_sum`,
  `Papers.arxiv_2607_16940.eval_I_mul_eval_neg_I_pPoly`,
  `Papers.arxiv_2607_16940.two_mul_alternating_sum_succ_int`,
  `Papers.arxiv_2607_16940.alternating_sum_succ_field`,
  `Papers.arxiv_2607_16940.resultant_qPoly_X_sq_add_one_int`,
  `Papers.arxiv_2607_16940.resultant_pPoly_qPoly_zero`,
  `Papers.arxiv_2607_16940.resultant_pPoly_qPoly_int`,
  `Papers.arxiv_2607_16940.resultant_pPoly_qPoly_deg`,
  `Papers.arxiv_2607_16940.resultant_pPoly_qPoly`,
  `Papers.arxiv_2607_16940.resultant_pPoly_qPoly_field`,
  `Papers.arxiv_2607_16940.resultant_pPoly_qPoly_rat`.
* Derivative identities for `p_n(z)` (Lemma 5.5, equation (5.20)):
  `Papers.arxiv_2607_16940.sub_one_mul_derivative_pPoly`,
  `Papers.arxiv_2607_16940.eval_derivative_pPoly_eq`,
  `Papers.arxiv_2607_16940.mul_derivative_pPoly_eq`.
* Resultant with `p_n'(z)`, root-derivative evaluations, and discriminant `Disc(p_n)`
  (Proposition 5.4, equations (5.19), (5.21)–(5.23), (5.23a), (5.24)–(5.26), (5.28)):
  `Papers.arxiv_2607_16940.resultant_pPoly_derivative_int`,
  `Papers.arxiv_2607_16940.resultant_pPoly_derivative`,
  `Papers.arxiv_2607_16940.mul_discr_pPoly_int`, `Papers.arxiv_2607_16940.discr_pPoly_one_int`,
  `Papers.arxiv_2607_16940.discr_pPoly_int`, `Papers.arxiv_2607_16940.discr_pPoly`,
  `Papers.arxiv_2607_16940.discr_pPoly_field`, `Papers.arxiv_2607_16940.discr_pPoly_rat`,
  `Papers.arxiv_2607_16940.eval_derivative_pPoly_of_eval_eq_zero_sum`,
  `Papers.arxiv_2607_16940.sum_Icc_mul_succ_mul_pow`,
  `Papers.arxiv_2607_16940.sub_one_sq_eq_of_eval_pPoly_eq_zero`,
  `Papers.arxiv_2607_16940.one_sub_pow_div_eq_of_eval_pPoly_eq_zero`,
  `Papers.arxiv_2607_16940.sum_Icc_mul_succ_eq_of_eval_pPoly_eq_zero`,
  `Papers.arxiv_2607_16940.inv_one_sub_div_sq_mul_pow_eq`,
  `Papers.arxiv_2607_16940.eval_derivative_pPoly_of_eval_eq_zero`,
  `Papers.arxiv_2607_16940.discr_pPoly_eq_prod_roots_derivative`,
  `Papers.arxiv_2607_16940.discr_pPoly_eq_prod_roots_derivative_complex`,
  `Papers.arxiv_2607_16940.discr_pPoly_eq_prod_roots_div`,
  `Papers.arxiv_2607_16940.discr_pPoly_eq_prod_roots_div_complex`,
  `Papers.arxiv_2607_16940.prod_one_sub_roots_pPoly`,
  `Papers.arxiv_2607_16940.prod_one_sub_roots_pPoly_complex`,
  `Papers.arxiv_2607_16940.prod_one_add_roots_pPoly`,
  `Papers.arxiv_2607_16940.prod_one_add_roots_pPoly_complex`,
  `Papers.arxiv_2607_16940.prod_roots_pPoly`, `Papers.arxiv_2607_16940.prod_roots_pPoly_complex`.

## Source correspondence

* `chebyshev-like8.tex`:
  * Section 5:
    * Basic resultant properties (equations (5.1), (5.3)–(5.5)):
      `Polynomial.resultant_eq_prod_eval`, `Polynomial.resultant_comm`,
      `Polynomial.resultant_mul_right`.
    * Lemma 5.1 (equation (5.7)):
      `Polynomial.resultant_add_mul_of_natDegree_le` and `Polynomial.resultant_add_mul_field`
      (in `PaperLib.Algebra.Polynomial.ReciprocalIrreducibility`).
    * Proposition 5.2 (equation (5.8)), alongside comparison identities
      `Res(U_n, U_{n+1})` and `Res(T_n, T_{n+1})` established as
      `Polynomial.Chebyshev.resultant_U_succ` and `Polynomial.Chebyshev.resultant_T_succ`
      (in `PaperLib.Analysis.OrthogonalPolynomials.ChebyshevAlgebraic`).
    * Proposition 5.3 (equations (5.10), (5.11), (5.13)–(5.16)).
    * Discriminant basics (equations (5.17), (5.18)): `Polynomial.resultant_deriv` and
      `Polynomial.Monic.prod_roots_eval_derivative`.
    * Proposition 5.4 (equation (5.19)) and its proof identities
      (equations (5.21)–(5.23), (5.23a), (5.24)–(5.26), (5.28)).
    * Lemma 5.5 (equation (5.20)).

## Formalization notes

In equation (5.11) at `n = 0` (`Res(p_0, q_0) = 1`) and in equation (5.19) at `n = 1`
(`Disc(p_1) = -32`), the exponents `2n - 2` and `2n - 3` take negative values `-2` and `-1`, so the
unrestricted formulas hold with integer powers (`zpow`) over characteristic-zero fields (`ℚ`, `ℂ`),
whereas over `ℤ` the non-negative exponent forms hold for `1 ≤ n` (equation (5.11)) and `2 ≤ n`
(equation (5.19), or for all `1 ≤ n` after multiplying by `n + 1`).
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2607_16940

open Polynomial

/-! ### Proposition 5.2: Consecutive Resultants `Res(p_n, p_{n+1})` -/
section ConsecutiveResultants

private lemma monic_X_add_one (R : Type*) [CommRing R] : (X + 1 : R[X]).Monic := by
  rw [← C_1]; exact monic_X_add_C 1

private lemma monic_X_sub_one (R : Type*) [CommRing R] : (X - 1 : R[X]).Monic := by
  rw [← C_1]; exact monic_X_sub_C 1

private lemma natDegree_X_add_one_pow (R : Type*) [CommRing R] [Nontrivial R] (m : ℕ) :
    ((X + 1 : R[X]) ^ m).natDegree = m := by
  rw [(monic_X_add_one R).natDegree_pow, ← C_1, natDegree_X_add_C, mul_one]

private lemma natDegree_X_sub_one_pow (R : Type*) [CommRing R] [Nontrivial R] (m : ℕ) :
    ((X - 1 : R[X]) ^ m).natDegree = m := by
  rw [(monic_X_sub_one R).natDegree_pow, ← C_1, natDegree_X_sub_C, mul_one]

/-- Exact integer resultant `(pPoly ℤ n).resultant (pPoly ℤ (n + 1))` for all `n : ℕ`. -/
theorem resultant_pPoly_succ_int (n : ℕ) :
    (pPoly ℤ n).resultant (pPoly ℤ (n + 1)) = (n + 2 : ℤ) ^ (2 * n) * 2 ^ (4 * n * (n + 1)) := by
  set r : ℤ[X] := C ((n + 2 : ℕ) : ℤ) * (X + 1) ^ (2 * n + 2)
  have hr_deg : r.natDegree = 2 * n + 2 := by
    rw [natDegree_C_mul (by positivity : ((n + 2 : ℕ) : ℤ) ≠ 0), natDegree_X_add_one_pow]
  have hf_deg : (pPoly ℤ (n + 1)).natDegree = 2 * n + 2 := by
    rw [natDegree_pPoly]; omega
  have hg_deg : (pPoly ℤ n).natDegree = 2 * n := natDegree_pPoly ℤ n
  have hq_deg : ((X - 1 : ℤ[X]) ^ 2).natDegree = 2 := natDegree_X_sub_one_pow ℤ 2
  have hred := Polynomial.resultant_add_mul_of_natDegree_le (pPoly_succ_rec ℤ n)
    (by omega : r.natDegree ≤ (pPoly ℤ (n + 1)).natDegree) (Or.inr (by omega))
  have hsub : (pPoly ℤ (n + 1)).natDegree - r.natDegree = 0 := by omega
  rw [hsub, pow_zero, one_mul] at hred
  rw [hred, hg_deg, hr_deg, resultant_C_mul_right,
    show (X + 1 : ℤ[X]) = X - C (-1) by simp [sub_eq_add_neg],
    resultant_X_sub_C_pow_right _ (-1) (2 * n) (2 * n + 2) (natDegree_pPoly_le ℤ n),
    eval_neg_one_pPoly]
  have heven : Even (2 * n * (2 * n + 2)) := ⟨n * (2 * n + 2), by ring⟩
  rw [heven.neg_one_pow, one_mul, ← pow_mul, show 2 * n * (2 * n + 2) = 4 * n * (n + 1) by ring]
  push_cast
  rfl

/-- Formal-degree resultant `(pPoly R n).resultant (pPoly R (n + 1)) (2 * n) (2 * (n + 1))` over
any commutative ring `R`. -/
theorem resultant_pPoly_succ_deg (R : Type*) [CommRing R] (n : ℕ) :
    (pPoly R n).resultant (pPoly R (n + 1)) (2 * n) (2 * (n + 1)) =
      (n + 2 : R) ^ (2 * n) * (2 : R) ^ (4 * n * (n + 1)) := by
  rw [← pPoly_map (Int.castRingHom R) n, ← pPoly_map (Int.castRingHom R) (n + 1),
    resultant_map_map]
  have h : (pPoly ℤ n).resultant (pPoly ℤ (n + 1)) (2 * n) (2 * (n + 1)) =
      (pPoly ℤ n).resultant (pPoly ℤ (n + 1)) := by
    rw [natDegree_pPoly ℤ n, natDegree_pPoly ℤ (n + 1)]
  rw [h, resultant_pPoly_succ_int]
  simp

/-- Consecutive resultant `(pPoly R n).resultant (pPoly R (n + 1))` over any characteristic-zero
commutative ring `R`. -/
theorem resultant_pPoly_succ (R : Type*) [CommRing R] [CharZero R] (n : ℕ) :
    (pPoly R n).resultant (pPoly R (n + 1)) =
      (n + 2 : R) ^ (2 * n) * (2 : R) ^ (4 * n * (n + 1)) := by
  rw [natDegree_pPoly R n, natDegree_pPoly R (n + 1)]
  exact resultant_pPoly_succ_deg R n

end ConsecutiveResultants

/-! ### Proposition 5.3: Mixed Resultants Involving `p_n(z)` and `q_n(z)` -/
section MixedResultants

private lemma natDegree_X_sq_add_one (R : Type*) [CommRing R] [Nontrivial R] :
    (X ^ 2 + 1 : R[X]).natDegree = 2 := by
  refine le_antisymm ((natDegree_add_le _ _).trans (max_le (natDegree_X_pow_le 2) (by simp))) ?_
  refine le_natDegree_of_ne_zero ?_
  rw [coeff_add, coeff_X_pow, ite_eq_left rfl, coeff_one,
    ite_eq_right (by decide : (2 : ℕ) ≠ 0), add_zero]
  exact one_ne_zero

/-- Equality of integer resultants `(pPoly ℤ n).resultant (qPoly ℤ (n + 1)) =
(pPoly ℤ n).resultant (pPoly ℤ (n + 1))` for all `n : ℕ`. -/
theorem resultant_pPoly_qPoly_succ_eq_int (n : ℕ) :
    (pPoly ℤ n).resultant (qPoly ℤ (n + 1)) = (pPoly ℤ n).resultant (pPoly ℤ (n + 1)) := by
  have hrel : pPoly ℤ (n + 1) = (X ^ 2 + 1) * pPoly ℤ n + qPoly ℤ (n + 1) := by
    linear_combination -(qPoly_succ_eq_pPoly_sub ℤ n)
  have hf_deg : (pPoly ℤ (n + 1)).natDegree = 2 * (n + 1) := natDegree_pPoly ℤ (n + 1)
  have hr_deg : (qPoly ℤ (n + 1)).natDegree = 2 * (n + 1) := natDegree_qPoly ℤ (n + 1)
  have hg_deg : (pPoly ℤ n).natDegree = 2 * n := natDegree_pPoly ℤ n
  have hq_deg : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := natDegree_X_sq_add_one ℤ
  have hred := Polynomial.resultant_add_mul_of_natDegree_le hrel (by omega) (Or.inr (by omega))
  have hsub : (pPoly ℤ (n + 1)).natDegree - (qPoly ℤ (n + 1)).natDegree = 0 := by omega
  rw [hsub, pow_zero, one_mul] at hred
  exact hred.symm

/-- Exact integer resultant `(pPoly ℤ n).resultant (qPoly ℤ (n + 1))` for all `n : ℕ`. -/
theorem resultant_pPoly_qPoly_succ_int (n : ℕ) :
    (pPoly ℤ n).resultant (qPoly ℤ (n + 1)) = (n + 2 : ℤ) ^ (2 * n) * 2 ^ (4 * n * (n + 1)) := by
  rw [resultant_pPoly_qPoly_succ_eq_int, resultant_pPoly_succ_int]

/-- Equality of formal-degree resultants `(pPoly R n).resultant (qPoly R (n + 1)) (2 * n)
(2 * (n + 1)) = (pPoly R n).resultant (pPoly R (n + 1)) (2 * n) (2 * (n + 1))` over any
commutative ring `R`. -/
theorem resultant_pPoly_qPoly_succ_deg_eq (R : Type*) [CommRing R] (n : ℕ) :
    (pPoly R n).resultant (qPoly R (n + 1)) (2 * n) (2 * (n + 1)) =
      (pPoly R n).resultant (pPoly R (n + 1)) (2 * n) (2 * (n + 1)) := by
  rw [← pPoly_map (Int.castRingHom R) n, ← qPoly_map (Int.castRingHom R) (n + 1),
    ← pPoly_map (Int.castRingHom R) (n + 1), resultant_map_map, resultant_map_map]
  congr 1
  have h := resultant_pPoly_qPoly_succ_eq_int n
  rwa [natDegree_pPoly ℤ n, natDegree_qPoly ℤ (n + 1), natDegree_pPoly ℤ (n + 1)] at h

/-- Formal-degree resultant `(pPoly R n).resultant (qPoly R (n + 1)) (2 * n) (2 * (n + 1))` over
any commutative ring `R`. -/
theorem resultant_pPoly_qPoly_succ_deg (R : Type*) [CommRing R] (n : ℕ) :
    (pPoly R n).resultant (qPoly R (n + 1)) (2 * n) (2 * (n + 1)) =
      (n + 2 : R) ^ (2 * n) * (2 : R) ^ (4 * n * (n + 1)) := by
  rw [resultant_pPoly_qPoly_succ_deg_eq, resultant_pPoly_succ_deg]

/-- Equality `(pPoly R n).resultant (qPoly R (n + 1)) = (pPoly R n).resultant (pPoly R (n + 1))`
over any characteristic-zero commutative ring `R`. -/
theorem resultant_pPoly_qPoly_succ_eq (R : Type*) [CommRing R] [CharZero R] (n : ℕ) :
    (pPoly R n).resultant (qPoly R (n + 1)) = (pPoly R n).resultant (pPoly R (n + 1)) := by
  rw [natDegree_pPoly R n, natDegree_qPoly R (n + 1), natDegree_pPoly R (n + 1)]
  exact resultant_pPoly_qPoly_succ_deg_eq R n

/-- Mixed consecutive resultant `(pPoly R n).resultant (qPoly R (n + 1))` over any
characteristic-zero commutative ring `R`. -/
theorem resultant_pPoly_qPoly_succ (R : Type*) [CommRing R] [CharZero R] (n : ℕ) :
    (pPoly R n).resultant (qPoly R (n + 1)) =
      (n + 2 : R) ^ (2 * n) * (2 : R) ^ (4 * n * (n + 1)) := by
  rw [resultant_pPoly_qPoly_succ_eq, resultant_pPoly_succ]

/-- Euclidean reduction `(pPoly R n).resultant (qPoly R n) =
(qPoly R n).resultant ((X ^ 2 + 1) * pPoly R (n - 1))` for `1 ≤ n` over any characteristic-zero
commutative ring `R`. -/
theorem resultant_pPoly_qPoly_eq_resultant_mul (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (hn : 1 ≤ n) :
    (pPoly R n).resultant (qPoly R n) =
      (qPoly R n).resultant ((X ^ 2 + 1) * pPoly R (n - 1)) := by
  have hp_deg : (pPoly R n).natDegree = 2 * n := natDegree_pPoly R n
  have hq_deg : (qPoly R n).natDegree = 2 * n := natDegree_qPoly R n
  have hcomm : (pPoly R n).resultant (qPoly R n) = (qPoly R n).resultant (pPoly R n) := by
    rw [resultant_comm, hp_deg, hq_deg]
    have heven : Even ((2 * n) * (2 * n)) := ⟨2 * n * n, by ring⟩
    rw [heven.neg_one_pow, one_mul]
  rw [hcomm]
  have hrel : pPoly R n = 1 * qPoly R n + (X ^ 2 + 1) * pPoly R (n - 1) := by
    linear_combination -(qPoly_eq_pPoly_sub R hn)
  have hm : (X ^ 2 + 1 : R[X]).Monic := by
    rw [← C_1]; exact monic_X_pow_add_C 1 (by decide)
  have hr_deg : ((X ^ 2 + 1 : R[X]) * pPoly R (n - 1)).natDegree = 2 * n := by
    rw [hm.natDegree_mul' (pPoly_ne_zero R (n - 1)), natDegree_X_sq_add_one R,
      natDegree_pPoly R (n - 1)]
    omega
  have h1_deg : (1 : R[X]).natDegree = 0 := natDegree_one
  have hred := Polynomial.resultant_add_mul_of_natDegree_le hrel (by omega) (Or.inr (by omega))
  have hsub : (pPoly R n).natDegree - ((X ^ 2 + 1 : R[X]) * pPoly R (n - 1)).natDegree = 0 := by
    omega
  rwa [hsub, pow_zero, one_mul] at hred

/-- Multiplicative factorization `(pPoly R n).resultant (qPoly R n) =
(qPoly R n).resultant (X ^ 2 + 1) * (qPoly R n).resultant (pPoly R (n - 1))` for `1 ≤ n` over any
characteristic-zero commutative ring `R`. -/
theorem resultant_pPoly_qPoly_eq_mul_pred (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (hn : 1 ≤ n) :
    (pPoly R n).resultant (qPoly R n) =
      (qPoly R n).resultant (X ^ 2 + 1) * (qPoly R n).resultant (pPoly R (n - 1)) := by
  rw [resultant_pPoly_qPoly_eq_resultant_mul R hn]
  have hm : (X ^ 2 + 1 : R[X]).Monic := by
    rw [← C_1]; exact monic_X_pow_add_C 1 (by decide)
  have hr_deg : ((X ^ 2 + 1 : R[X]) * pPoly R (n - 1)).natDegree =
      (X ^ 2 + 1 : R[X]).natDegree + (pPoly R (n - 1)).natDegree :=
    hm.natDegree_mul' (pPoly_ne_zero R (n - 1))
  rw [hr_deg]
  exact resultant_mul_right (qPoly R n) (X ^ 2 + 1) (pPoly R (n - 1)) (qPoly R n).natDegree le_rfl

/-- At any element `z` with `z ^ 2 = -1` in a commutative ring `R`, `q_n(z) = p_n(z)` for all
`n : ℕ`. -/
theorem eval_qPoly_eq_eval_pPoly_of_sq_eq_neg_one {R : Type*} [CommRing R] {z : R}
    (hz : z ^ 2 = -1) (n : ℕ) :
    (qPoly R n).eval z = (pPoly R n).eval z := by
  rcases n with _ | m
  · simp
  · rw [qPoly_succ_eq_pPoly_sub, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_one, hz]
    ring

/-- Evaluation of `(qPoly ℂ n).resultant (X ^ 2 + 1)` as `q_n(i) q_n(-i)` for all `n : ℕ`. -/
theorem resultant_qPoly_X_sq_add_one_eq_eval_I (n : ℕ) :
    (qPoly ℂ n).resultant (X ^ 2 + 1) =
      (qPoly ℂ n).eval Complex.I * (qPoly ℂ n).eval (-Complex.I) := by
  have hfac : (X ^ 2 + 1 : ℂ[X]) = (X - C Complex.I) * (X - C (-Complex.I)) := by
    have hI : (C Complex.I : ℂ[X]) * C Complex.I = -1 := by
      rw [← C_mul, Complex.I_mul_I, map_neg, map_one]
    calc (X ^ 2 + 1 : ℂ[X]) = X ^ 2 - (C Complex.I * C Complex.I) := by rw [hI]; ring
      _ = (X - C Complex.I) * (X - C (-Complex.I)) := by rw [map_neg]; ring
  have hq_deg : (qPoly ℂ n).natDegree = 2 * n := natDegree_qPoly ℂ n
  have hd2 : (X ^ 2 + 1 : ℂ[X]).natDegree =
      (X - C Complex.I).natDegree + (X - C (-Complex.I)).natDegree := by
    rw [natDegree_X_sq_add_one, natDegree_X_sub_C, natDegree_X_sub_C]
  rw [hd2, hfac, resultant_mul_right _ _ _ _ le_rfl, hq_deg, natDegree_X_sub_C, natDegree_X_sub_C,
    resultant_X_sub_C_right _ _ _ (natDegree_qPoly_le ℂ n),
    resultant_X_sub_C_right _ _ _ (natDegree_qPoly_le ℂ n)]
  have heven : Even (2 * n) := ⟨n, by ring⟩
  rw [heven.neg_one_pow, one_mul, one_mul]

/-- Evaluation of `(qPoly ℂ n).resultant (X ^ 2 + 1)` as `p_n(i) p_n(-i)` for all `n : ℕ`. -/
theorem resultant_qPoly_X_sq_add_one_eq_eval_I_pPoly (n : ℕ) :
    (qPoly ℂ n).resultant (X ^ 2 + 1) =
      (pPoly ℂ n).eval Complex.I * (pPoly ℂ n).eval (-Complex.I) := by
  rw [resultant_qPoly_X_sq_add_one_eq_eval_I,
    eval_qPoly_eq_eval_pPoly_of_sq_eq_neg_one Complex.I_sq,
    eval_qPoly_eq_eval_pPoly_of_sq_eq_neg_one (by rw [neg_sq, Complex.I_sq])]

private lemma complex_I_ne_one : (Complex.I : ℂ) ≠ 1 := by
  intro h
  have := congrArg Complex.im h
  simp at this

private lemma neg_complex_I_ne_one : (-Complex.I : ℂ) ≠ 1 := by
  intro h
  have := congrArg Complex.im h
  simp at this

/-- Divided sum evaluation of `p_n(i)` in `ℂ` for all `n : ℕ`. -/
theorem eval_I_pPoly_eq_div_sum (n : ℕ) :
    (pPoly ℂ n).eval Complex.I =
      (Complex.I - 1) ^ (2 * n) *
        ∑ k ∈ Finset.range (n + 1),
          ((k + 1 : ℕ) : ℂ) * ((Complex.I + 1) / (Complex.I - 1)) ^ (2 * k) :=
  pPoly_eq_div_sum complex_I_ne_one n

/-- Divided sum evaluation of `p_n(-i)` in `ℂ` for all `n : ℕ`. -/
theorem eval_neg_I_pPoly_eq_div_sum (n : ℕ) :
    (pPoly ℂ n).eval (-Complex.I) =
      (-Complex.I - 1) ^ (2 * n) *
        ∑ k ∈ Finset.range (n + 1),
          ((k + 1 : ℕ) : ℂ) * ((-Complex.I + 1) / (-Complex.I - 1)) ^ (2 * k) :=
  pPoly_eq_div_sum neg_complex_I_ne_one n

/-- Alternating-sum square identity `p_n(i) p_n(-i) = 2^{2n} (∑_{k=0}^n (-1)^k (k + 1))^2` in `ℂ`
for all `n : ℕ`. -/
theorem eval_I_mul_eval_neg_I_pPoly (n : ℕ) :
    (pPoly ℂ n).eval Complex.I * (pPoly ℂ n).eval (-Complex.I) =
      (2 : ℂ) ^ (2 * n) * (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (k + 1 : ℂ)) ^ 2 := by
  have h1 : ((Complex.I + 1) / (Complex.I - 1) : ℂ) ^ 2 = -1 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr complex_I_ne_one))]
    linear_combination 2 * Complex.I_sq
  have h2 : ((-Complex.I + 1) / (-Complex.I - 1) : ℂ) ^ 2 = -1 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr neg_complex_I_ne_one))]
    linear_combination 2 * Complex.I_sq
  have hprod : ((Complex.I - 1) * (-Complex.I - 1) : ℂ) = 2 := by
    linear_combination -Complex.I_sq
  rw [eval_I_pPoly_eq_div_sum, eval_neg_I_pPoly_eq_div_sum]
  have hsum1 :
      (∑ k ∈ Finset.range (n + 1),
          ((k + 1 : ℕ) : ℂ) * ((Complex.I + 1) / (Complex.I - 1)) ^ (2 * k)) =
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (k + 1 : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_mul, h1, Nat.cast_add, Nat.cast_one, mul_comm]
  have hsum2 :
      (∑ k ∈ Finset.range (n + 1),
          ((k + 1 : ℕ) : ℂ) * ((-Complex.I + 1) / (-Complex.I - 1)) ^ (2 * k)) =
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (k + 1 : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_mul, h2, Nat.cast_add, Nat.cast_one, mul_comm]
  rw [hsum1, hsum2, ← hprod, mul_pow]
  ring

/-- Cleared integer formula for the alternating sum `∑_{k=0}^n (-1)^k (k + 1)` for all `n : ℕ`. -/
theorem two_mul_alternating_sum_succ_int (n : ℕ) :
    2 * ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (k + 1 : ℤ) =
      if Even n then (n + 2 : ℤ) else -(n + 1 : ℤ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    by_cases hm : Even m
    · have hnot : ¬ Even (m + 1) := by
        obtain ⟨k, rfl⟩ := hm; rintro ⟨r, hr⟩; omega
      have hodd : Odd (m + 1) := by
        obtain ⟨k, rfl⟩ := hm; exact ⟨k, by ring⟩
      rw [ite_eq_left hm, ite_eq_right hnot, hodd.neg_one_pow]
      push_cast
      ring
    · have hodd : Odd m := Nat.not_even_iff_odd.mp hm
      have hev : Even (m + 1) := by
        obtain ⟨k, rfl⟩ := hodd; exact ⟨k + 1, by ring⟩
      rw [ite_eq_right hm, ite_eq_left hev, hev.neg_one_pow]
      push_cast
      ring

/-- Field evaluation of the alternating sum `∑_{k=0}^n (-1)^k (k + 1)` when `2 ≠ 0` in `K`. -/
theorem alternating_sum_succ_field {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * (k + 1 : K) =
      if Even n then (n + 2 : K) / 2 else -(n + 1 : K) / 2 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hint := congrArg (Int.cast (R := K)) (two_mul_alternating_sum_succ_int n)
  push_cast at hint
  apply mul_left_cancel₀ h2
  rw [hint]
  split_ifs <;> field_simp [h2]

/-- Exact integer evaluation of `(qPoly ℤ n).resultant (X ^ 2 + 1)` for `1 ≤ n`. -/
theorem resultant_qPoly_X_sq_add_one_int {n : ℕ} (hn : 1 ≤ n) :
    (qPoly ℤ n).resultant (X ^ 2 + 1) =
      2 ^ (2 * n - 2) * if Even n then (n + 2 : ℤ) ^ 2 else (n + 1 : ℤ) ^ 2 := by
  apply Int.cast_injective (α := ℂ)
  have hmap : ((qPoly ℤ n).resultant (X ^ 2 + 1) : ℂ) = (qPoly ℂ n).resultant (X ^ 2 + 1) := by
    rw [← eq_intCast (Int.castRingHom ℂ), ← resultant_map_map, qPoly_map, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      natDegree_qPoly ℤ n, natDegree_qPoly ℂ n,
      natDegree_X_sq_add_one ℤ, natDegree_X_sq_add_one ℂ]
  rw [hmap, resultant_qPoly_X_sq_add_one_eq_eval_I_pPoly, eval_I_mul_eval_neg_I_pPoly]
  have hsq :
      4 * (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (k + 1 : ℤ)) ^ 2 =
        if Even n then (n + 2 : ℤ) ^ 2 else (n + 1 : ℤ) ^ 2 := by
    calc 4 * (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (k + 1 : ℤ)) ^ 2
        = (2 * ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (k + 1 : ℤ)) ^ 2 := by ring
      _ = (if Even n then (n + 2 : ℤ) else -(n + 1 : ℤ)) ^ 2 := by
            rw [two_mul_alternating_sum_succ_int]
      _ = if Even n then (n + 2 : ℤ) ^ 2 else (n + 1 : ℤ) ^ 2 := by split_ifs <;> ring
  have hval :
      (2 : ℤ) ^ (2 * n) * (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (k + 1 : ℤ)) ^ 2 =
        2 ^ (2 * n - 2) * if Even n then (n + 2 : ℤ) ^ 2 else (n + 1 : ℤ) ^ 2 := by
    conv_lhs => rw [show 2 * n = (2 * n - 2) + 2 by omega]
    rw [pow_add, show (2 : ℤ) ^ 2 = 4 by norm_num, mul_assoc, hsq]
  exact_mod_cast hval

/-- Base case `n = 0`: `(pPoly R 0).resultant (qPoly R 0) = 1` over any commutative ring `R`. -/
theorem resultant_pPoly_qPoly_zero (R : Type*) [CommRing R] :
    (pPoly R 0).resultant (qPoly R 0) = 1 := by
  simp

/-- Exact integer resultant `(pPoly ℤ n).resultant (qPoly ℤ n)` for `1 ≤ n`. -/
theorem resultant_pPoly_qPoly_int {n : ℕ} (hn : 1 ≤ n) :
    (pPoly ℤ n).resultant (qPoly ℤ n) =
      (n + 1 : ℤ) ^ (2 * n - 2) * 2 ^ (2 * (n - 1) * (2 * n + 1)) *
        if Even n then (n + 2 : ℤ) ^ 2 else (n + 1 : ℤ) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [resultant_pPoly_qPoly_eq_mul_pred ℤ hn, resultant_qPoly_X_sq_add_one_int hn,
    show m + 1 - 1 = m by omega]
  have hcomm : (qPoly ℤ (m + 1)).resultant (pPoly ℤ m) =
      (pPoly ℤ m).resultant (qPoly ℤ (m + 1)) := by
    rw [resultant_comm, natDegree_qPoly, natDegree_pPoly]
    have heven : Even ((2 * (m + 1)) * (2 * m)) := ⟨(m + 1) * (2 * m), by ring⟩
    rw [heven.neg_one_pow, one_mul]
  rw [hcomm, resultant_pPoly_qPoly_succ_int, show 2 * (m + 1) - 2 = 2 * m by omega]
  have hexp : 2 * m + 4 * m * (m + 1) = 2 * m * (2 * (m + 1) + 1) := by ring
  push_cast
  have hbase : ((m : ℤ) + 2) ^ (2 * m) = ((m : ℤ) + 1 + 1) ^ (2 * m) := by congr 1
  rw [hbase]
  calc (2 ^ (2 * m) * if Even (m + 1) then ((m : ℤ) + 1 + 2) ^ 2 else ((m : ℤ) + 1 + 1) ^ 2) *
        (((m : ℤ) + 1 + 1) ^ (2 * m) * 2 ^ (4 * m * (m + 1)))
      = ((m : ℤ) + 1 + 1) ^ (2 * m) * (2 ^ (2 * m) * 2 ^ (4 * m * (m + 1))) *
          if Even (m + 1) then ((m : ℤ) + 1 + 2) ^ 2 else ((m : ℤ) + 1 + 1) ^ 2 := by ring
    _ = ((m : ℤ) + 1 + 1) ^ (2 * m) * 2 ^ (2 * m * (2 * (m + 1) + 1)) *
          if Even (m + 1) then ((m : ℤ) + 1 + 2) ^ 2 else ((m : ℤ) + 1 + 1) ^ 2 := by
            rw [← pow_add, hexp]

/-- Formal-degree resultant `(pPoly R n).resultant (qPoly R n) (2 * n) (2 * n)` for `1 ≤ n` over
any commutative ring `R`. -/
theorem resultant_pPoly_qPoly_deg (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (pPoly R n).resultant (qPoly R n) (2 * n) (2 * n) =
      (n + 1 : R) ^ (2 * n - 2) * (2 : R) ^ (2 * (n - 1) * (2 * n + 1)) *
        if Even n then (n + 2 : R) ^ 2 else (n + 1 : R) ^ 2 := by
  rw [← pPoly_map (Int.castRingHom R) n, ← qPoly_map (Int.castRingHom R) n, resultant_map_map]
  have h : (pPoly ℤ n).resultant (qPoly ℤ n) (2 * n) (2 * n) =
      (pPoly ℤ n).resultant (qPoly ℤ n) := by
    rw [natDegree_pPoly ℤ n, natDegree_qPoly ℤ n]
  rw [h, resultant_pPoly_qPoly_int hn]
  simp [apply_ite (Int.castRingHom R)]

/-- Resultant `(pPoly R n).resultant (qPoly R n)` for `1 ≤ n` over any characteristic-zero
commutative ring `R`. -/
theorem resultant_pPoly_qPoly (R : Type*) [CommRing R] [CharZero R] {n : ℕ} (hn : 1 ≤ n) :
    (pPoly R n).resultant (qPoly R n) =
      (n + 1 : R) ^ (2 * n - 2) * (2 : R) ^ (2 * (n - 1) * (2 * n + 1)) *
        if Even n then (n + 2 : R) ^ 2 else (n + 1 : R) ^ 2 := by
  rw [natDegree_pPoly R n, natDegree_qPoly R n]
  exact resultant_pPoly_qPoly_deg R hn

/-- Unrestricted resultant `(pPoly K n).resultant (qPoly K n)` for all `n : ℕ` (including `n = 0`)
over any characteristic-zero field `K`. -/
theorem resultant_pPoly_qPoly_field (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (pPoly K n).resultant (qPoly K n) =
      (n + 1 : K) ^ (2 * (n : ℤ) - 2) *
        (2 : K) ^ (2 * ((n : ℤ) - 1) * (2 * (n : ℤ) + 1)) *
        if Even n then (n + 2 : K) ^ 2 else (n + 1 : K) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [resultant_pPoly_qPoly_zero, Nat.cast_zero, mul_zero, zero_sub, zero_add, one_zpow,
      one_mul, Even.zero, ↓reduceIte]
    norm_num
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [resultant_pPoly_qPoly K hn,
      show 2 * (n : ℤ) - 2 = ((2 * n - 2 : ℕ) : ℤ) by omega,
      show 2 * ((n : ℤ) - 1) * (2 * (n : ℤ) + 1) = ((2 * (n - 1) * (2 * n + 1) : ℕ) : ℤ) by
        push_cast [Nat.cast_sub hn]; ring,
      zpow_natCast, zpow_natCast]

/-- Unrestricted rational resultant `(pPoly ℚ n).resultant (qPoly ℚ n)` for all `n : ℕ`. -/
theorem resultant_pPoly_qPoly_rat (n : ℕ) :
    (pPoly ℚ n).resultant (qPoly ℚ n) =
      (n + 1 : ℚ) ^ (2 * (n : ℤ) - 2) *
        (2 : ℚ) ^ (2 * ((n : ℤ) - 1) * (2 * (n : ℤ) + 1)) *
        if Even n then (n + 2 : ℚ) ^ 2 else (n + 1 : ℚ) ^ 2 :=
  resultant_pPoly_qPoly_field ℚ n

end MixedResultants

/-! ### Lemma 5.5: Derivative Identities for `p_n(z)` -/
section DerivativeIdentities

private lemma derivative_X_add_one_pow (R : Type*) [CommRing R] (m : ℕ) :
    ((X + 1 : R[X]) ^ m).derivative = C (m : R) * (X + 1) ^ (m - 1) := by
  rcases m with _ | k
  · simp
  · rw [derivative_pow, derivative_add, derivative_X, derivative_one, add_zero, mul_one]

private lemma sub_one_mul_derivative_X_sub_one_pow (R : Type*) [CommRing R] (m : ℕ) :
    (X - 1 : R[X]) * ((X - 1 : R[X]) ^ m).derivative = C (m : R) * (X - 1) ^ m := by
  rcases m with _ | k
  · simp
  · rw [derivative_pow, derivative_sub, derivative_X, derivative_one, sub_zero, mul_one,
      Nat.add_sub_cancel, pow_succ (X - 1 : R[X]) k]
    simp only [C_eq_natCast]
    ring

/-- Cleared polynomial derivative identity for `p_n(z)` over any commutative ring `R` and all
`n : ℕ`:
`(X - 1) p_n'(X) = 2n p_n(X) - 4 ∑_{k=1}^n k(k + 1) (X + 1)^{2k - 1} (X - 1)^{2(n - k)}`. -/
theorem sub_one_mul_derivative_pPoly (R : Type*) [CommRing R] (n : ℕ) :
    (X - 1) * (pPoly R n).derivative =
      Polynomial.C ((2 * n : ℕ) : R) * pPoly R n -
        4 * ∑ k ∈ Finset.Icc 1 n,
          Polynomial.C ((k * (k + 1) : ℕ) : R) * (X + 1) ^ (2 * k - 1) *
            (X - 1) ^ (2 * (n - k)) := by
  rw [pPoly_def, derivative_sum, Finset.mul_sum, Finset.mul_sum]
  have hdiff :
      ∑ k ∈ Finset.range (n + 1),
          (Polynomial.C ((2 * n : ℕ) : R) *
              (Polynomial.C ((k + 1 : ℕ) : R) * (X + 1) ^ (2 * k) * (X - 1) ^ (2 * (n - k))) -
            (X - 1) *
              (Polynomial.C ((k + 1 : ℕ) : R) * (X + 1) ^ (2 * k) *
                (X - 1) ^ (2 * (n - k))).derivative) =
        4 * ∑ k ∈ Finset.Icc 1 n,
          Polynomial.C ((k * (k + 1) : ℕ) : R) * (X + 1) ^ (2 * k - 1) *
            (X - 1) ^ (2 * (n - k)) := by
    rw [Finset.sum_range_succ']
    have h0 :
        Polynomial.C ((2 * n : ℕ) : R) *
            (Polynomial.C ((0 + 1 : ℕ) : R) * (X + 1) ^ (2 * 0) * (X - 1) ^ (2 * (n - 0))) -
          (X - 1) *
            (Polynomial.C ((0 + 1 : ℕ) : R) * (X + 1) ^ (2 * 0) *
              (X - 1) ^ (2 * (n - 0))).derivative = 0 := by
      simp only [zero_add, Nat.cast_one, map_one, one_mul, mul_zero, pow_zero, Nat.sub_zero]
      rw [sub_one_mul_derivative_X_sub_one_pow, Nat.cast_mul, Nat.cast_ofNat]
      simp
    rw [h0, add_zero, Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      fun j hj ↦ ?_
    have hlt : j < n := Finset.mem_range.mp hj
    set k := j + 1
    have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le j)
    have hkn : k ≤ n := Nat.succ_le_of_lt hlt
    change Polynomial.C ((2 * n : ℕ) : R) *
          (Polynomial.C ((k + 1 : ℕ) : R) * (X + 1) ^ (2 * k) * (X - 1) ^ (2 * (n - k))) -
        (X - 1) *
          (Polynomial.C ((k + 1 : ℕ) : R) * (X + 1) ^ (2 * k) *
            (X - 1) ^ (2 * (n - k))).derivative =
      4 * (Polynomial.C ((k * (k + 1) : ℕ) : R) * (X + 1) ^ (2 * k - 1) *
        (X - 1) ^ (2 * (n - k)))
    rw [mul_assoc (Polynomial.C ((k + 1 : ℕ) : R)), derivative_C_mul, derivative_mul,
      derivative_X_add_one_pow]
    have hsplit : (X + 1 : R[X]) ^ (2 * k) = (X + 1) * (X + 1) ^ (2 * k - 1) := by
      conv_lhs => rw [show 2 * k = 1 + (2 * k - 1) by omega, pow_add, pow_one]
    have h2n : (2 * n : ℕ) = 2 * k + 2 * (n - k) := by omega
    calc Polynomial.C ((2 * n : ℕ) : R) *
            (Polynomial.C ((k + 1 : ℕ) : R) * ((X + 1) ^ (2 * k) * (X - 1) ^ (2 * (n - k)))) -
          (X - 1) * (Polynomial.C ((k + 1 : ℕ) : R) *
            (Polynomial.C ((2 * k : ℕ) : R) * (X + 1) ^ (2 * k - 1) * (X - 1) ^ (2 * (n - k)) +
              (X + 1) ^ (2 * k) * ((X - 1 : R[X]) ^ (2 * (n - k))).derivative))
        = Polynomial.C ((2 * n : ℕ) : R) * Polynomial.C ((k + 1 : ℕ) : R) *
            ((X + 1) ^ (2 * k) * (X - 1) ^ (2 * (n - k))) -
          Polynomial.C ((k + 1 : ℕ) : R) * Polynomial.C ((2 * k : ℕ) : R) * (X - 1) *
            (X + 1) ^ (2 * k - 1) * (X - 1) ^ (2 * (n - k)) -
          Polynomial.C ((k + 1 : ℕ) : R) * (X + 1) ^ (2 * k) *
            ((X - 1) * ((X - 1 : R[X]) ^ (2 * (n - k))).derivative) := by ring
      _ = _ := by
          rw [sub_one_mul_derivative_X_sub_one_pow, hsplit, h2n]
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, map_add, map_mul, map_ofNat]
          ring
  rw [Finset.sum_sub_distrib] at hdiff
  linear_combination -hdiff

/-- Divided evaluation formula for `p_n'(z)` over any field `K` for `1 ≤ n` and `z ≠ 1`. -/
theorem eval_derivative_pPoly_eq {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) {z : K} (hz : z ≠ 1) :
    (pPoly K n).derivative.eval z =
      (2 * n : K) / (z - 1) * (pPoly K n).eval z -
        4 * (z - 1) ^ (2 * n - 2) *
          ∑ k ∈ Finset.Icc 1 n, ((k * (k + 1) : ℕ) : K) * ((z + 1) / (z - 1)) ^ (2 * k - 1) := by
  have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hev := congrArg (Polynomial.eval z) (sub_one_mul_derivative_pPoly K n)
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_C, eval_ofNat, eval_finsetSum, eval_pow,
    eval_add] at hev
  apply mul_left_cancel₀ hzsub
  rw [hev]
  set S : K := ∑ k ∈ Finset.Icc 1 n, ((k * (k + 1) : ℕ) : K) * ((z + 1) / (z - 1)) ^ (2 * k - 1)
  have hsum :
      (z - 1) * (4 * (z - 1) ^ (2 * n - 2) * S) =
        4 * ∑ k ∈ Finset.Icc 1 n,
          ((k * (k + 1) : ℕ) : K) * (z + 1) ^ (2 * k - 1) * (z - 1) ^ (2 * (n - k)) := by
    have hpow : (z - 1) * (4 * (z - 1) ^ (2 * n - 2) * S) = 4 * ((z - 1) ^ (2 * n - 1) * S) := by
      rw [show 2 * n - 1 = 1 + (2 * n - 2) by omega, pow_add, pow_one]; ring
    rw [hpow]
    congr 1
    dsimp [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    rw [div_pow]
    field_simp [hzsub]
    rw [show 2 * n - 1 = (2 * k - 1) + 2 * (n - k) by omega, pow_add (z - 1)]
    ring
  rw [mul_sub, hsum]
  congr 1
  rw [Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hzsub]

private lemma mul_derivative_pPoly_eq_int (n : ℕ) :
    X * (X ^ 2 - 1) * (pPoly ℤ n).derivative =
      (Polynomial.C ((2 * n + 4 : ℕ) : ℤ) * X * (X + 1) - 2 * (X ^ 2 - 1)) * pPoly ℤ n -
        Polynomial.C (((n + 1) * (n + 2) : ℕ) : ℤ) * (X + 1) ^ (2 * n + 2) := by
  have hp := sixteen_mul_X_sq_mul_pPoly_eq ℤ n
  have hderiv := congrArg Polynomial.derivative hp
  have hdL : (16 * X ^ 2 * pPoly ℤ n).derivative =
      32 * X * pPoly ℤ n + 16 * X ^ 2 * (pPoly ℤ n).derivative := by
    rw [derivative_mul, derivative_mul, derivative_ofNat, zero_mul, zero_add,
      derivative_X_pow]
    simp only [Nat.cast_ofNat, C_ofNat, Nat.reduceSub, pow_one]
    ring
  have hdR1 : ((X - 1 : ℤ[X]) ^ (2 * n + 4)).derivative =
      C ((2 * n + 4 : ℕ) : ℤ) * (X - 1) ^ (2 * n + 3) := by
    rw [derivative_pow, derivative_sub, derivative_X, derivative_one, sub_zero, mul_one,
      C_eq_natCast]
    rfl
  have hdR2 : ((X + 1 : ℤ[X]) ^ (2 * n + 4)).derivative =
      C ((2 * n + 4 : ℕ) : ℤ) * (X + 1) ^ (2 * n + 3) := by
    rw [derivative_pow, derivative_add, derivative_X, derivative_one, add_zero, mul_one,
      C_eq_natCast]
    rfl
  have hdR3 : (C ((4 * n + 8 : ℕ) : ℤ) * X * (X + 1) ^ (2 * n + 2)).derivative =
      C ((4 * n + 8 : ℕ) : ℤ) * (X + 1) ^ (2 * n + 2) +
        C ((4 * n + 8 : ℕ) : ℤ) * C ((2 * n + 2 : ℕ) : ℤ) * X * (X + 1) ^ (2 * n + 1) := by
    rw [mul_assoc, derivative_C_mul, derivative_mul, derivative_X, one_mul,
      derivative_X_add_one_pow, show 2 * n + 2 - 1 = 2 * n + 1 by omega]
    ring
  rw [hdL, derivative_add, derivative_sub, hdR1, hdR2, hdR3] at hderiv
  have hmul := congrArg (fun q : ℤ[X] ↦ (X ^ 2 - 1) * q) hderiv
  have hsub_pow :
      (X ^ 2 - 1 : ℤ[X]) * (C ((2 * n + 4 : ℕ) : ℤ) * (X - 1) ^ (2 * n + 3)) =
        C ((2 * n + 4 : ℕ) : ℤ) * (X + 1) * (X - 1) ^ (2 * n + 4) := by
    rw [show (X ^ 2 - 1 : ℤ[X]) = (X + 1) * (X - 1) by ring,
      show (X - 1 : ℤ[X]) ^ (2 * n + 4) = (X - 1) * (X - 1) ^ (2 * n + 3) by
        rw [show 2 * n + 4 = 1 + (2 * n + 3) by omega, pow_add, pow_one]]
    ring
  have hp_sub : (X - 1 : ℤ[X]) ^ (2 * n + 4) =
      16 * X ^ 2 * pPoly ℤ n + (X + 1) ^ (2 * n + 4) -
        C ((4 * n + 8 : ℕ) : ℤ) * X * (X + 1) ^ (2 * n + 2) := by
    linear_combination -hp
  set B : ℤ[X] := (X + 1) ^ (2 * n + 1)
  have hB1 : (X + 1 : ℤ[X]) ^ (2 * n + 2) = (X + 1) * B := by
    dsimp [B]; rw [show 2 * n + 2 = 1 + (2 * n + 1) by omega, pow_add, pow_one]
  have hB2 : (X + 1 : ℤ[X]) ^ (2 * n + 3) = (X + 1) ^ 2 * B := by
    dsimp [B]; rw [show 2 * n + 3 = 2 + (2 * n + 1) by omega, pow_add]
  have hB3 : (X + 1 : ℤ[X]) ^ (2 * n + 4) = (X + 1) ^ 3 * B := by
    dsimp [B]; rw [show 2 * n + 4 = 3 + (2 * n + 1) by omega, pow_add]
  simp only [mul_add, mul_sub] at hmul
  rw [hsub_pow, hp_sub, hB3, hB2, hB1] at hmul
  rw [hB1]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, map_add, map_mul,
    map_ofNat, map_one] at hmul ⊢
  have h16 :
      16 * X * (X * (X ^ 2 - 1) * (pPoly ℤ n).derivative) =
        16 * X * (((2 * C (n : ℤ) + 4) * X * (X + 1) - 2 * (X ^ 2 - 1)) * pPoly ℤ n -
          (C (n : ℤ) + 1) * (C (n : ℤ) + 2) * ((X + 1) * B)) := by
    linear_combination hmul
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (16 : ℤ[X]) ≠ 0) X_ne_zero) h16

/-- Closed polynomial identity for `X (X^2 - 1) p_n'(X)` over any commutative ring `R` and all
`n : ℕ`. -/
theorem mul_derivative_pPoly_eq (R : Type*) [CommRing R] (n : ℕ) :
    X * (X ^ 2 - 1) * (pPoly R n).derivative =
      (Polynomial.C ((2 * n + 4 : ℕ) : R) * X * (X + 1) - 2 * (X ^ 2 - 1)) * pPoly R n -
        Polynomial.C (((n + 1) * (n + 2) : ℕ) : R) * (X + 1) ^ (2 * n + 2) := by
  have hmap := congrArg (Polynomial.map (Int.castRingHom R)) (mul_derivative_pPoly_eq_int n)
  simp only [C_eq_natCast, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_ofNat, Polynomial.map_natCast, ← Polynomial.derivative_map, pPoly_map]
    at hmap ⊢
  exact hmap

end DerivativeIdentities

/-! ### Proposition 5.4: Discriminant of `p_n(z)` and Root-Product Identities -/
section DiscriminantAndRoots

private lemma natDegree_derivative_pPoly (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (hn : 1 ≤ n) :
    (pPoly R n).derivative.natDegree = 2 * n - 1 := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · exact (natDegree_derivative_le (pPoly R n)).trans (by rw [natDegree_pPoly R n])
  · rw [coeff_derivative, show 2 * n - 1 + 1 = 2 * n by omega, coeff_two_mul_pPoly,
      ← Nat.cast_add_one, ← Nat.cast_mul]
    exact Nat.cast_ne_zero.mpr (mul_ne_zero
      (Nat.div_pos (by nlinarith) (by decide)).ne' (by omega))

private lemma neg_one_pow_pPoly_deg {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (-1 : R) ^ ((2 * n) * (2 * n - 1) / 2) = (-1 : R) ^ n := by
  have hdiv : (2 * n) * (2 * n - 1) / 2 = (2 * n - 1) * n := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ zero_lt_two, mul_comm]
  have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  rw [hdiv, pow_mul, hodd.neg_one_pow]

/-- Exact integer resultant `(pPoly ℤ n).resultant (pPoly ℤ n).derivative` for all `1 ≤ n`. -/
theorem resultant_pPoly_derivative_int {n : ℕ} (hn : 1 ≤ n) :
    (pPoly ℤ n).resultant (pPoly ℤ n).derivative =
      (n + 1 : ℤ) ^ (2 * n - 2) * (n + 2 : ℤ) ^ (2 * n - 1) * 2 ^ (4 * n ^ 2 + 1) := by
  have hf_deg : (pPoly ℤ n).natDegree = 2 * n := natDegree_pPoly ℤ n
  have hfd_deg : (pPoly ℤ n).derivative.natDegree = 2 * n - 1 := natDegree_derivative_pPoly ℤ hn
  have hd_X : (X : ℤ[X]).natDegree = 1 := natDegree_X
  have hd_Xm1 : (X - 1 : ℤ[X]).natDegree = 1 := by
    rw [← pow_one (X - 1 : ℤ[X])]; exact natDegree_X_sub_one_pow ℤ 1
  have hd_Xp1 : (X + 1 : ℤ[X]).natDegree = 1 := by
    rw [← pow_one (X + 1 : ℤ[X])]; exact natDegree_X_add_one_pow ℤ 1
  have hm_X : (X : ℤ[X]).Monic := monic_X
  have hd_XXm1 : (X * (X - 1) : ℤ[X]).natDegree = 2 := by
    rw [hm_X.natDegree_mul (monic_X_sub_one ℤ), hd_X, hd_Xm1]
  have hd_g₁ : (X * (X - 1) * (X + 1) : ℤ[X]).natDegree = 3 := by
    rw [(hm_X.mul (monic_X_sub_one ℤ)).natDegree_mul (monic_X_add_one ℤ), hd_XXm1, hd_Xp1]
  have hres_g₁ :
      resultant (pPoly ℤ n) (X * (X - 1) * (X + 1)) (2 * n) 3 =
        (pPoly ℤ n).coeff 0 * ((n + 1 : ℤ) * 2 ^ (2 * n)) * 2 ^ (2 * n) := by
    have h1 := resultant_mul_right (pPoly ℤ n) (X * (X - 1)) (X + 1) (2 * n) hf_deg.le
    rw [hd_XXm1, hd_Xp1] at h1
    have h2 := resultant_mul_right (pPoly ℤ n) X (X - 1) (2 * n) hf_deg.le
    rw [hd_X, hd_Xm1] at h2
    have hev : Even (2 * n) := ⟨n, by ring⟩
    have hrX := resultant_X_sub_C_right (pPoly ℤ n) (2 * n) 0 hf_deg.le
    rw [map_zero, sub_zero, hev.neg_one_pow, one_mul, ← coeff_zero_eq_eval_zero] at hrX
    have hrXm1 := resultant_X_sub_C_right (pPoly ℤ n) (2 * n) 1 hf_deg.le
    rw [C_1, hev.neg_one_pow, one_mul, eval_one_pPoly] at hrXm1
    have hrXp1 := resultant_X_sub_C_right (pPoly ℤ n) (2 * n) (-1) hf_deg.le
    rw [map_neg, C_1, sub_neg_eq_add, hev.neg_one_pow, one_mul, eval_neg_one_pPoly] at hrXp1
    rw [h1, h2, hrX, hrXm1, hrXp1]
  have hway2 :
      resultant (pPoly ℤ n) ((X * (X - 1) * (X + 1)) * (pPoly ℤ n).derivative) (2 * n)
          (2 * n + 2) =
        ((pPoly ℤ n).coeff 0 * ((n + 1 : ℤ) * 2 ^ (2 * n)) * 2 ^ (2 * n)) *
          (pPoly ℤ n).resultant (pPoly ℤ n).derivative := by
    have hm := resultant_mul_right (pPoly ℤ n) (X * (X - 1) * (X + 1))
      (pPoly ℤ n).derivative (2 * n) hf_deg.le
    rw [hd_g₁, hfd_deg, show 3 + (2 * n - 1) = 2 * n + 2 by omega, hres_g₁] at hm
    rw [hm]
    congr 1
    rw [hf_deg, hfd_deg]
  set q : ℤ[X] := C ((2 * n + 4 : ℕ) : ℤ) * X * (X + 1) - 2 * (X ^ 2 - 1)
  set g : ℤ[X] := C (-(((n + 1) * (n + 2) : ℕ) : ℤ)) * (X + 1) ^ (2 * n + 2)
  have hL_eq :
      (X * (X - 1) * (X + 1)) * (pPoly ℤ n).derivative = g + pPoly ℤ n * q := by
    have h := mul_derivative_pPoly_eq ℤ n
    rw [show (X * (X - 1) * (X + 1) : ℤ[X]) = X * (X ^ 2 - 1) by ring]
    dsimp [g, q]
    rw [C_neg]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, map_add, map_mul,
      map_ofNat, map_one] at h ⊢
    linear_combination h
  have hq_deg : q.natDegree ≤ 2 := by
    dsimp [q]
    have h1 : (C ((2 * n + 4 : ℕ) : ℤ) * X * (X + 1)).natDegree ≤ 2 := by
      rw [mul_assoc]
      exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans
        (by rw [hd_X, hd_Xp1]))
    have h2 : (2 * (X ^ 2 - 1 : ℤ[X])).natDegree ≤ 2 := by
      rw [← C_ofNat]
      exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
        (max_le (natDegree_X_pow_le 2) (by simp)))
    exact (natDegree_sub_le _ _).trans (max_le h1 h2)
  have hway1 :
      resultant (pPoly ℤ n) ((X * (X - 1) * (X + 1)) * (pPoly ℤ n).derivative) (2 * n)
          (2 * n + 2) =
        ((n + 1 : ℤ) * (n + 2 : ℤ)) ^ (2 * n) * 2 ^ (4 * n ^ 2 + 4 * n) := by
    rw [hL_eq, resultant_add_mul_right (pPoly ℤ n) g q (2 * n) (2 * n + 2) (by omega) hf_deg.le]
    dsimp [g]
    rw [resultant_C_mul_right,
      show (X + 1 : ℤ[X]) = X - C (-1) by simp [sub_eq_add_neg],
      resultant_X_sub_C_pow_right (pPoly ℤ n) (-1) (2 * n) (2 * n + 2) hf_deg.le,
      eval_neg_one_pPoly]
    have hev1 : Even (2 * n) := ⟨n, by ring⟩
    have hev2 : Even ((2 * n) * (2 * n + 2)) := ⟨n * (2 * n + 2), by ring⟩
    rw [hev1.neg_pow, hev2.neg_one_pow, one_mul, ← pow_mul,
      show 2 * n * (2 * n + 2) = 4 * n ^ 2 + 4 * n by ring]
  have hc0 : 2 * (pPoly ℤ n).coeff 0 = (n + 1 : ℤ) * (n + 2 : ℤ) := by
    rw [coeff_zero_pPoly, ← Nat.cast_ofNat, ← Nat.cast_mul,
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd]
    push_cast
    rfl
  have hcomb :
      ((n + 1 : ℤ) ^ 2 * (n + 2 : ℤ) * 2 ^ (4 * n)) *
          (pPoly ℤ n).resultant (pPoly ℤ n).derivative =
        ((n + 1 : ℤ) ^ 2 * (n + 2 : ℤ) * 2 ^ (4 * n)) *
          ((n + 1 : ℤ) ^ (2 * n - 2) * (n + 2 : ℤ) ^ (2 * n - 1) * 2 ^ (4 * n ^ 2 + 1)) := by
    calc ((n + 1 : ℤ) ^ 2 * (n + 2 : ℤ) * 2 ^ (4 * n)) *
            (pPoly ℤ n).resultant (pPoly ℤ n).derivative
        = (2 * (pPoly ℤ n).coeff 0) * (n + 1 : ℤ) * (2 ^ (2 * n) * 2 ^ (2 * n)) *
            (pPoly ℤ n).resultant (pPoly ℤ n).derivative := by
          rw [hc0, ← pow_add, show 2 * n + 2 * n = 4 * n by ring]; ring
      _ = 2 * resultant (pPoly ℤ n) ((X * (X - 1) * (X + 1)) * (pPoly ℤ n).derivative)
            (2 * n) (2 * n + 2) := by
          rw [hway2]; ring
      _ = 2 * (((n + 1 : ℤ) * (n + 2 : ℤ)) ^ (2 * n) * 2 ^ (4 * n ^ 2 + 4 * n)) := by
          rw [hway1]
      _ = ((n + 1 : ℤ) ^ 2 * (n + 2 : ℤ) * 2 ^ (4 * n)) *
            ((n + 1 : ℤ) ^ (2 * n - 2) * (n + 2 : ℤ) ^ (2 * n - 1) * 2 ^ (4 * n ^ 2 + 1)) := by
          rw [mul_pow,
            show ((n + 1 : ℤ) ^ (2 * n)) = (n + 1 : ℤ) ^ 2 * (n + 1 : ℤ) ^ (2 * n - 2) by
              rw [← pow_add, show 2 + (2 * n - 2) = 2 * n by omega],
            show ((n + 2 : ℤ) ^ (2 * n)) = (n + 2 : ℤ) * (n + 2 : ℤ) ^ (2 * n - 1) by
              rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega],
            show (2 : ℤ) * ((n + 1 : ℤ) ^ 2 * (n + 1 : ℤ) ^ (2 * n - 2) *
              ((n + 2 : ℤ) * (n + 2 : ℤ) ^ (2 * n - 1)) * 2 ^ (4 * n ^ 2 + 4 * n)) =
              ((n + 1 : ℤ) ^ 2 * (n + 2 : ℤ)) * ((n + 1 : ℤ) ^ (2 * n - 2) *
                (n + 2 : ℤ) ^ (2 * n - 1)) * (2 * 2 ^ (4 * n ^ 2 + 4 * n)) by ring,
            ← pow_succ',
            show 4 * n ^ 2 + 4 * n + 1 = 4 * n + (4 * n ^ 2 + 1) by omega,
            pow_add]
          ring
  exact mul_left_cancel₀ (by positivity) hcomb

/-- Resultant `(pPoly R n).resultant (pPoly R n).derivative` for `1 ≤ n` over any
characteristic-zero commutative ring `R`. -/
theorem resultant_pPoly_derivative (R : Type*) [CommRing R] [CharZero R] {n : ℕ} (hn : 1 ≤ n) :
    (pPoly R n).resultant (pPoly R n).derivative =
      (n + 1 : R) ^ (2 * n - 2) * (n + 2 : R) ^ (2 * n - 1) * (2 : R) ^ (4 * n ^ 2 + 1) := by
  have hmap := Polynomial.resultant_map_of_natDegree_eq (Int.castRingHom R)
    (f := pPoly ℤ n) (g := (pPoly ℤ n).derivative)
    (by rw [pPoly_map, natDegree_pPoly, natDegree_pPoly])
    (by rw [← Polynomial.derivative_map, pPoly_map, natDegree_derivative_pPoly R hn,
      natDegree_derivative_pPoly ℤ hn])
  rw [← Polynomial.derivative_map, pPoly_map, resultant_pPoly_derivative_int hn] at hmap
  simpa using hmap

/-- Cleared integer discriminant formula `(n + 1) * (pPoly ℤ n).discr` valid for all `1 ≤ n`. -/
theorem mul_discr_pPoly_int {n : ℕ} (hn : 1 ≤ n) :
    (n + 1 : ℤ) * (pPoly ℤ n).discr =
      (-1 : ℤ) ^ n * 2 ^ (4 * n ^ 2 + 2) * (n + 1 : ℤ) ^ (2 * n - 2) *
        (n + 2 : ℤ) ^ (2 * n - 2) := by
  have hd_pos : 0 < (pPoly ℤ n).degree := by
    rw [← natDegree_pos_iff_degree_pos, natDegree_pPoly]
    omega
  have hr := Polynomial.resultant_deriv hd_pos
  have hres_eq : (pPoly ℤ n).resultant (pPoly ℤ n).derivative (pPoly ℤ n).natDegree
      ((pPoly ℤ n).natDegree - 1) =
      (pPoly ℤ n).resultant (pPoly ℤ n).derivative := by
    rw [natDegree_pPoly ℤ n, natDegree_derivative_pPoly ℤ hn]
  rw [hres_eq, resultant_pPoly_derivative_int hn, natDegree_pPoly ℤ n,
    neg_one_pow_pPoly_deg hn] at hr
  have hlc : 2 * (pPoly ℤ n).leadingCoeff = (n + 1 : ℤ) * (n + 2 : ℤ) := by
    rw [leadingCoeff_pPoly, ← Nat.cast_ofNat, ← Nat.cast_mul,
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd]
    push_cast
    rfl
  have hsign : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hcomb :
      (n + 2 : ℤ) * ((n + 1 : ℤ) * (pPoly ℤ n).discr) =
        (n + 2 : ℤ) * ((-1 : ℤ) ^ n * 2 ^ (4 * n ^ 2 + 2) * (n + 1 : ℤ) ^ (2 * n - 2) *
          (n + 2 : ℤ) ^ (2 * n - 2)) := by
    calc (n + 2 : ℤ) * ((n + 1 : ℤ) * (pPoly ℤ n).discr)
        = ((-1 : ℤ) ^ n * (-1 : ℤ) ^ n) * ((2 * (pPoly ℤ n).leadingCoeff) * (pPoly ℤ n).discr) := by
          rw [hsign, hlc]; ring
      _ = (-1 : ℤ) ^ n * (2 * ((-1 : ℤ) ^ n * (pPoly ℤ n).leadingCoeff * (pPoly ℤ n).discr)) := by
          ring
      _ = (-1 : ℤ) ^ n *
            (2 * ((n + 1 : ℤ) ^ (2 * n - 2) * (n + 2 : ℤ) ^ (2 * n - 1) *
              2 ^ (4 * n ^ 2 + 1))) := by
          rw [← hr]
      _ = (n + 2 : ℤ) * ((-1 : ℤ) ^ n * 2 ^ (4 * n ^ 2 + 2) * (n + 1 : ℤ) ^ (2 * n - 2) *
            (n + 2 : ℤ) ^ (2 * n - 2)) := by
          rw [show ((n + 2 : ℤ) ^ (2 * n - 1)) = (n + 2 : ℤ) * (n + 2 : ℤ) ^ (2 * n - 2) by
            rw [← pow_succ', show 2 * n - 2 + 1 = 2 * n - 1 by omega],
            show (2 : ℤ) ^ (4 * n ^ 2 + 2) = 2 * 2 ^ (4 * n ^ 2 + 1) by
              rw [← pow_succ']]
          ring
  exact mul_left_cancel₀ (by positivity) hcomb

/-- Base case `n = 1`: `(pPoly ℤ 1).discr = -32`. -/
theorem discr_pPoly_one_int : (pPoly ℤ 1).discr = -32 := by
  have h := mul_discr_pPoly_int (le_refl 1)
  norm_num at h
  linarith

/-- Exact integer discriminant `(pPoly ℤ n).discr` for all `2 ≤ n`. -/
theorem discr_pPoly_int {n : ℕ} (hn : 2 ≤ n) :
    (pPoly ℤ n).discr =
      (-1 : ℤ) ^ n * 2 ^ (4 * n ^ 2 + 2) * (n + 1 : ℤ) ^ (2 * n - 3) *
        (n + 2 : ℤ) ^ (2 * n - 2) := by
  have h := mul_discr_pPoly_int (by omega : 1 ≤ n)
  rw [show ((n + 1 : ℤ) ^ (2 * n - 2)) = (n + 1 : ℤ) * (n + 1 : ℤ) ^ (2 * n - 3) by
    rw [← pow_succ', show 2 * n - 3 + 1 = 2 * n - 2 by omega]] at h
  exact mul_left_cancel₀ (by positivity : (n + 1 : ℤ) ≠ 0) (by linear_combination h)

/-- Discriminant `(pPoly R n).discr` for `2 ≤ n` over any characteristic-zero commutative ring
`R`. -/
theorem discr_pPoly (R : Type*) [CommRing R] [CharZero R] {n : ℕ} (hn : 2 ≤ n) :
    (pPoly R n).discr =
      (-1 : R) ^ n * (2 : R) ^ (4 * n ^ 2 + 2) * (n + 1 : R) ^ (2 * n - 3) *
        (n + 2 : R) ^ (2 * n - 2) := by
  have hmap := Polynomial.discr_map_of_natDegree_eq (Int.castRingHom R) (f := pPoly ℤ n)
    (by rw [pPoly_map, natDegree_pPoly, natDegree_pPoly])
  rw [pPoly_map, discr_pPoly_int hn] at hmap
  simpa using hmap

/-- Exact discriminant `(pPoly K n).discr` for all `1 ≤ n` (including `n = 1`) over any
characteristic-zero field `K`. -/
theorem discr_pPoly_field (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (pPoly K n).discr =
      (-1 : K) ^ n * (2 : K) ^ (4 * n ^ 2 + 2) * (n + 1 : K) ^ (2 * (n : ℤ) - 3) *
        (n + 2 : K) ^ (2 * n - 2) := by
  have hmap := Polynomial.discr_map_of_natDegree_eq (Int.castRingHom K) (f := pPoly ℤ n)
    (by rw [pPoly_map, natDegree_pPoly, natDegree_pPoly])
  rw [pPoly_map, eq_intCast] at hmap
  have hmul : (n + 1 : K) * (pPoly K n).discr =
      (-1 : K) ^ n * (2 : K) ^ (4 * n ^ 2 + 2) * (n + 1 : K) ^ (2 * n - 2) *
        (n + 2 : K) ^ (2 * n - 2) := by
    rw [hmap]
    exact_mod_cast mul_discr_pPoly_int hn
  have hn1 : (n + 1 : K) ≠ 0 := by exact_mod_cast (by positivity : (n + 1 : ℕ) ≠ 0)
  apply mul_left_cancel₀ hn1
  rw [hmul, show (n + 1 : K) * ((-1 : K) ^ n * (2 : K) ^ (4 * n ^ 2 + 2) *
      (n + 1 : K) ^ (2 * (n : ℤ) - 3) * (n + 2 : K) ^ (2 * n - 2)) =
    (-1 : K) ^ n * (2 : K) ^ (4 * n ^ 2 + 2) * ((n + 1 : K) * (n + 1 : K) ^ (2 * (n : ℤ) - 3)) *
      (n + 2 : K) ^ (2 * n - 2) by ring,
    ← zpow_one_add₀ hn1,
    show (1 : ℤ) + (2 * (n : ℤ) - 3) = ((2 * n - 2 : ℕ) : ℤ) by omega,
    zpow_natCast]

/-- Exact rational discriminant `(pPoly ℚ n).discr` for all `1 ≤ n`. -/
theorem discr_pPoly_rat {n : ℕ} (hn : 1 ≤ n) :
    (pPoly ℚ n).discr =
      (-1 : ℚ) ^ n * (2 : ℚ) ^ (4 * n ^ 2 + 2) * (n + 1 : ℚ) ^ (2 * (n : ℤ) - 3) *
        (n + 2 : ℚ) ^ (2 * n - 2) :=
  discr_pPoly_field ℚ hn

private lemma pPoly_root_ne_zero {K : Type*} [Field K] [CharZero K] {n : ℕ} {α : K}
    (hα : (pPoly K n).eval α = 0) : α ≠ 0 := by
  rintro rfl
  rw [← coeff_zero_eq_eval_zero, coeff_zero_pPoly] at hα
  exact Nat.cast_ne_zero.mpr (Nat.div_pos (by nlinarith) (by decide)).ne' hα

private lemma pPoly_root_ne_one {K : Type*} [Field K] [CharZero K] {n : ℕ} {α : K}
    (hα : (pPoly K n).eval α = 0) : α ≠ 1 := by
  rintro rfl
  rw [eval_one_pPoly] at hα
  have h1 : (n + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : (2 : K) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  exact mul_ne_zero h1 h2 hα

private lemma pPoly_root_ne_neg_one {K : Type*} [Field K] [CharZero K] {n : ℕ} {α : K}
    (hα : (pPoly K n).eval α = 0) : α ≠ -1 := by
  rintro rfl
  rw [eval_neg_one_pPoly] at hα
  exact pow_ne_zero (2 * n) two_ne_zero hα

/-- Sum formula for `p_n'(α)` at any root `α` of `p_n(z)` (`1 ≤ n`) over a characteristic-zero
field `K`. -/
theorem eval_derivative_pPoly_of_eval_eq_zero_sum {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) {α : K} (hα : (pPoly K n).eval α = 0) :
    (pPoly K n).derivative.eval α =
      -4 * (α - 1) ^ (2 * n - 1) / (α + 1) *
        ∑ k ∈ Finset.Icc 1 n, ((k * (k + 1) : ℕ) : K) * ((α + 1) / (α - 1)) ^ (2 * k) := by
  have hα1 := pPoly_root_ne_one hα
  have hαn1 := pPoly_root_ne_neg_one hα
  have hzsub : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have hzadd : α + 1 ≠ 0 := fun h ↦ hαn1 (eq_neg_iff_add_eq_zero.mpr h)
  rw [eval_derivative_pPoly_eq hn hα1, hα, mul_zero, zero_sub]
  have hsum :
      ∑ k ∈ Finset.Icc 1 n, ((k * (k + 1) : ℕ) : K) * ((α + 1) / (α - 1)) ^ (2 * k) =
        ((α + 1) / (α - 1)) *
          ∑ k ∈ Finset.Icc 1 n, ((k * (k + 1) : ℕ) : K) * ((α + 1) / (α - 1)) ^ (2 * k - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
    conv_lhs => rw [show 2 * k = 1 + (2 * k - 1) by omega, pow_add, pow_one]
    ring
  rw [hsum, show (α - 1) ^ (2 * n - 1) = (α - 1) * (α - 1) ^ (2 * n - 2) by
    rw [show 2 * n - 1 = 1 + (2 * n - 2) by omega, pow_add, pow_one]]
  field_simp [hzsub, hzadd]

/-- Closed rational identity for `∑_{k=1}^n k(k + 1) y^{k - 1}` for `y ≠ 1` over any field `K`. -/
theorem sum_Icc_mul_succ_mul_pow {K : Type*} [Field K] {y : K} (hy : y ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((k * (k + 1) : ℕ) : K) * y ^ (k - 1) =
      1 / (1 - y) ^ 2 *
        (2 * ((1 - y ^ (n + 1)) / (1 - y)) - ((n + 1 : K) * (n + 2 : K)) * y ^ n +
          ((n : K) * (n + 1 : K)) * y ^ (n + 1)) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, zero_add, pow_one,
      Nat.cast_zero, pow_zero, mul_one, zero_mul, add_zero]
    field_simp [h1y]
    ring
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp [Finset.mem_Icc]
    rw [hIcc, Finset.sum_insert hnotmem, ih, Nat.add_sub_cancel]
    push_cast
    field_simp [h1y]
    ring

/-- Root power relation `(α - 1)^2 = (α^2 - (4n + 6)α + 1) ((α + 1)/(α - 1))^{2(n + 1)}` at any
root `α` of `p_n(z)` over a characteristic-zero field `K`. -/
theorem sub_one_sq_eq_of_eval_pPoly_eq_zero {K : Type*} [Field K] [CharZero K] {n : ℕ} {α : K}
    (hα : (pPoly K n).eval α = 0) :
    (α - 1) ^ 2 = (α ^ 2 - (4 * n + 6 : K) * α + 1) * ((α + 1) / (α - 1)) ^ (2 * (n + 1)) := by
  have hzsub : α - 1 ≠ 0 := sub_ne_zero.mpr (pPoly_root_ne_one hα)
  have hev := congrArg (Polynomial.eval α) (sixteen_mul_X_sq_mul_pPoly K n)
  simp only [eval_mul, eval_ofNat, eval_pow, eval_X, eval_sub, eval_add, eval_one, eval_C,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hα, mul_zero] at hev
  rw [div_pow, show 2 * (n + 1) = 2 * n + 2 by omega]
  field_simp [hzsub]
  rw [show (α - 1) ^ 2 * (α - 1) ^ (2 * n + 2) = (α - 1) ^ (2 * n + 4) by
    rw [← pow_add, show 2 + (2 * n + 2) = 2 * n + 4 by omega]]
  linear_combination -hev

/-- Geometric-sum specialization `(1 - y^{n+1}) / (1 - y) = (n + 1) y^{n+1}` with
`y = ((α + 1)/(α - 1))^2` at any root `α` of `p_n(z)` over a characteristic-zero field `K`. -/
theorem one_sub_pow_div_eq_of_eval_pPoly_eq_zero {K : Type*} [Field K] [CharZero K] {n : ℕ} {α : K}
    (hα : (pPoly K n).eval α = 0) :
    let y : K := ((α + 1) / (α - 1)) ^ 2
    (1 - y ^ (n + 1)) / (1 - y) = (n + 1 : K) * y ^ (n + 1) := by
  dsimp only
  have hα0 := pPoly_root_ne_zero hα
  have hzsub : α - 1 ≠ 0 := sub_ne_zero.mpr (pPoly_root_ne_one hα)
  have hy1 : 1 - ((α + 1) / (α - 1)) ^ 2 ≠ 0 := by
    rw [div_pow]
    intro h
    have h4α : 4 * α = 0 := by
      have h' : (α - 1) ^ 2 - (α + 1) ^ 2 = 0 := by
        have := congrArg (· * (α - 1) ^ 2) h
        field_simp [hzsub] at this
        linear_combination this
      linear_combination -h'
    exact mul_ne_zero (by norm_num : (4 : K) ≠ 0) hα0 h4α
  have hev := congrArg (Polynomial.eval α) (sixteen_mul_X_sq_mul_pPoly_eq K n)
  simp only [eval_mul, eval_ofNat, eval_pow, eval_X, eval_sub, eval_add, eval_one, eval_C,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hα, mul_zero] at hev
  rw [div_eq_iff hy1, ← pow_mul, div_pow, div_pow]
  field_simp [hzsub]
  have hmul :
      (α - 1) ^ (2 * (n + 1)) * (α - 1) ^ 2 - (α + 1) ^ (2 * (n + 1)) * (α - 1) ^ 2 -
        (n + 1 : K) * (α + 1) ^ (2 * (n + 1)) * ((α - 1) ^ 2 - (α + 1) ^ 2) =
      (α - 1) ^ (2 * n + 4) - (α + 1) ^ (2 * n + 4) +
        (4 * (n : K) + 8) * α * (α + 1) ^ (2 * n + 2) := by
    rw [show 2 * n + 4 = 2 * (n + 1) + 2 by omega, pow_add (α - 1), pow_add (α + 1),
      show 2 * n + 2 = 2 * (n + 1) by omega]
    ring
  linear_combination -hev - hmul

/-- Evaluation `∑_{k=1}^n k(k + 1) y^{k - 1} = -((n + 1)(n + 2) / (1 - y)) y^n` for
`y = ((α + 1)/(α - 1))^2` at any root `α` of `p_n(z)` over a characteristic-zero field `K`. -/
theorem sum_Icc_mul_succ_eq_of_eval_pPoly_eq_zero {K : Type*} [Field K] [CharZero K] {n : ℕ} {α : K}
    (hα : (pPoly K n).eval α = 0) :
    let y : K := ((α + 1) / (α - 1)) ^ 2
    ∑ k ∈ Finset.Icc 1 n, ((k * (k + 1) : ℕ) : K) * y ^ (k - 1) =
      -((n + 1 : K) * (n + 2 : K)) / (1 - y) * y ^ n := by
  dsimp only
  set y : K := ((α + 1) / (α - 1)) ^ 2
  have hα0 := pPoly_root_ne_zero hα
  have hzsub : α - 1 ≠ 0 := sub_ne_zero.mpr (pPoly_root_ne_one hα)
  have hy : y ≠ 1 := by
    intro h
    have h4α : 4 * α = 0 := by
      have h' : ((α + 1) / (α - 1)) ^ 2 = 1 := h
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hzsub)] at h'
      linear_combination h'
    exact mul_ne_zero (by norm_num : (4 : K) ≠ 0) hα0 h4α
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hgeom : (1 - y ^ (n + 1)) / (1 - y) = (n + 1 : K) * y ^ (n + 1) :=
    one_sub_pow_div_eq_of_eval_pPoly_eq_zero hα
  rw [sum_Icc_mul_succ_mul_pow hy n, hgeom, pow_succ y n]
  field_simp [h1y]
  ring

/-- Rational simplification `1 / (1 - ((α + 1)/(α - 1))^2) * ((α + 1)/(α - 1))^{2n + 2} =
(α + 1)^{2n + 2} / (-4 α (α - 1)^{2n})` for `α ≠ 0`, `α ≠ 1` over any field `K` with `2 ≠ 0`. -/
theorem inv_one_sub_div_sq_mul_pow_eq {K : Type*} [Field K] [NeZero (2 : K)] {α : K}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) (n : ℕ) :
    1 / (1 - ((α + 1) / (α - 1)) ^ 2) * ((α + 1) / (α - 1)) ^ (2 * n + 2) =
      (α + 1) ^ (2 * n + 2) / (-4 * α * (α - 1) ^ (2 * n)) := by
  have hzsub : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have h4 : (-4 : K) ≠ 0 := by
    rw [show (-4 : K) = -(2 * 2) by norm_num]
    exact neg_ne_zero.mpr (mul_ne_zero (NeZero.ne 2) (NeZero.ne 2))
  have hden : 1 - ((α + 1) / (α - 1)) ^ 2 = -4 * α / (α - 1) ^ 2 := by
    rw [div_pow]
    field_simp [hzsub]
    ring
  rw [hden, div_pow, show (α - 1) ^ (2 * n + 2) = (α - 1) ^ 2 * (α - 1) ^ (2 * n) by
    rw [show 2 * n + 2 = 2 + 2 * n by omega, pow_add]]
  field_simp [hzsub, hα0, h4]

/-- Closed evaluation `p_n'(α) = -(n + 1)(n + 2) (α + 1)^{2n + 1} / (α (α - 1))` at any root `α`
of `p_n(z)` over a characteristic-zero field `K`. -/
theorem eval_derivative_pPoly_of_eval_eq_zero {K : Type*} [Field K] [CharZero K] {n : ℕ} {α : K}
    (hα : (pPoly K n).eval α = 0) :
    (pPoly K n).derivative.eval α =
      -((n + 1 : K) * (n + 2 : K)) * (α + 1) ^ (2 * n + 1) / (α * (α - 1)) := by
  have hα0 := pPoly_root_ne_zero hα
  have hzsub : α - 1 ≠ 0 := sub_ne_zero.mpr (pPoly_root_ne_one hα)
  have hzadd : α + 1 ≠ 0 := fun h ↦ pPoly_root_ne_neg_one hα (eq_neg_iff_add_eq_zero.mpr h)
  have hev := congrArg (Polynomial.eval α) (mul_derivative_pPoly_eq K n)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C, eval_add, eval_ofNat,
    hα, mul_zero, zero_sub, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hev
  have hprod : α * (α ^ 2 - 1) = α * (α - 1) * (α + 1) := by ring
  rw [hprod, show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_succ (α + 1)] at hev
  have hcancel : α * (α - 1) * (pPoly K n).derivative.eval α =
      -((n + 1 : K) * (n + 2 : K)) * (α + 1) ^ (2 * n + 1) :=
    mul_right_cancel₀ hzadd (by linear_combination hev)
  rw [eq_div_iff (mul_ne_zero hα0 hzsub), mul_comm]
  exact hcancel

private lemma leadingCoeff_pPoly_field (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (pPoly K n).leadingCoeff = ((n + 1 : K) * (n + 2 : K)) / 2 := by
  rw [leadingCoeff_pPoly]
  have h := Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd
  have hcast : (2 : K) * (((n + 1) * (n + 2) / 2 : ℕ) : K) = (n + 1 : K) * (n + 2 : K) := by
    exact_mod_cast h
  rw [eq_div_iff two_ne_zero, mul_comm]
  exact hcast

/-- Representation of `(pPoly K n).discr` in terms of `∏ p_n'(α_i)` for `1 ≤ n` when `pPoly K n`
splits over a characteristic-zero field `K`. -/
theorem discr_pPoly_eq_prod_roots_derivative {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (hs : (pPoly K n).Splits) :
    (pPoly K n).discr =
      (-1 : K) ^ n * (((n + 2 : K) * (n + 1 : K)) / 2) ^ (2 * n - 2) *
        ((pPoly K n).roots.map (pPoly K n).derivative.eval).prod := by
  have hd_pos : 0 < (pPoly K n).degree := by
    rw [← natDegree_pos_iff_degree_pos, natDegree_pPoly]
    omega
  have hr1 := Polynomial.resultant_deriv hd_pos
  have hr2 := Polynomial.resultant_eq_prod_eval (pPoly K n) (pPoly K n).derivative
    ((pPoly K n).natDegree - 1) (natDegree_derivative_le _) hs
  rw [hr2, natDegree_pPoly K n, neg_one_pow_pPoly_deg hn] at hr1
  have hlc_ne : (pPoly K n).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (pPoly_ne_zero K n)
  have hsign : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  apply mul_left_cancel₀ hlc_ne
  calc (pPoly K n).leadingCoeff * (pPoly K n).discr
      = (-1 : K) ^ n * ((-1 : K) ^ n * (pPoly K n).leadingCoeff * (pPoly K n).discr) := by
        rw [← mul_assoc, ← mul_assoc, hsign, one_mul]
    _ = (-1 : K) ^ n * ((pPoly K n).leadingCoeff ^ (2 * n - 1) *
          ((pPoly K n).roots.map (pPoly K n).derivative.eval).prod) := by rw [hr1]
    _ = (pPoly K n).leadingCoeff * ((-1 : K) ^ n * (pPoly K n).leadingCoeff ^ (2 * n - 2) *
          ((pPoly K n).roots.map (pPoly K n).derivative.eval).prod) := by
        rw [show (pPoly K n).leadingCoeff ^ (2 * n - 1) =
          (pPoly K n).leadingCoeff * (pPoly K n).leadingCoeff ^ (2 * n - 2) by
            rw [← pow_succ', show 2 * n - 2 + 1 = 2 * n - 1 by omega]]
        ring
    _ = _ := by rw [leadingCoeff_pPoly_field K n, mul_comm (n + 1 : K) (n + 2 : K)]

/-- Unconditional complex specialization of `discr_pPoly_eq_prod_roots_derivative` for `1 ≤ n`. -/
theorem discr_pPoly_eq_prod_roots_derivative_complex {n : ℕ} (hn : 1 ≤ n) :
    (pPoly ℂ n).discr =
      (-1 : ℂ) ^ n * (((n + 2 : ℂ) * (n + 1 : ℂ)) / 2) ^ (2 * n - 2) *
        ((pPoly ℂ n).roots.map (pPoly ℂ n).derivative.eval).prod :=
  discr_pPoly_eq_prod_roots_derivative hn (IsAlgClosed.splits _)

/-- Root-quotient product representation of `(pPoly K n).discr` for `1 ≤ n` when `pPoly K n` splits
over a characteristic-zero field `K`. -/
theorem discr_pPoly_eq_prod_roots_div {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    (hs : (pPoly K n).Splits) :
    (pPoly K n).discr =
      (-1 : K) ^ n * (((n + 1 : K) * (n + 2 : K)) ^ (4 * n - 2) / (2 : K) ^ (2 * n - 2)) *
        ((pPoly K n).roots.map fun α ↦ (α + 1) ^ (2 * n + 1) / (α * (α - 1))).prod := by
  rw [discr_pPoly_eq_prod_roots_derivative hn hs]
  have hmap :
      (pPoly K n).roots.map (pPoly K n).derivative.eval =
        (pPoly K n).roots.map fun α ↦
          (-((n + 1 : K) * (n + 2 : K))) * ((α + 1) ^ (2 * n + 1) / (α * (α - 1))) := by
    refine Multiset.map_congr rfl fun α hα ↦ ?_
    have hroot : (pPoly K n).eval α = 0 := (mem_roots (pPoly_ne_zero K n)).mp hα
    rw [eval_derivative_pPoly_of_eval_eq_zero hroot, mul_div_assoc]
  have hcard : (pPoly K n).roots.card = 2 * n := by
    rw [← hs.natDegree_eq_card_roots, natDegree_pPoly]
  rw [hmap, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard]
  have hev : Even (2 * n) := ⟨n, by ring⟩
  rw [hev.neg_pow, div_pow, mul_comm (n + 2 : K) (n + 1 : K)]
  field_simp [pow_ne_zero (2 * n - 2) (two_ne_zero (α := K))]
  rw [← pow_add ((n + 1 : K) * (n + 2 : K)), show 2 * n - 2 + 2 * n = 4 * n - 2 by omega]
  ring

/-- Unconditional complex specialization of `discr_pPoly_eq_prod_roots_div` for `1 ≤ n`. -/
theorem discr_pPoly_eq_prod_roots_div_complex {n : ℕ} (hn : 1 ≤ n) :
    (pPoly ℂ n).discr =
      (-1 : ℂ) ^ n * (((n + 1 : ℂ) * (n + 2 : ℂ)) ^ (4 * n - 2) / (2 : ℂ) ^ (2 * n - 2)) *
        ((pPoly ℂ n).roots.map fun α ↦ (α + 1) ^ (2 * n + 1) / (α * (α - 1))).prod :=
  discr_pPoly_eq_prod_roots_div hn (IsAlgClosed.splits _)

/-- Root product `∏ (1 - α_i) = 2^{2n + 1} / (n + 2)` when `pPoly K n` splits over a
characteristic-zero field `K`. -/
theorem prod_one_sub_roots_pPoly {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (hs : (pPoly K n).Splits) :
    ((pPoly K n).roots.map fun α ↦ 1 - α).prod = (2 : K) ^ (2 * n + 1) / (n + 2 : K) := by
  have hev := hs.eval_eq_prod_roots 1
  rw [eval_one_pPoly, leadingCoeff_pPoly_field, div_mul_eq_mul_div,
    eq_div_iff two_ne_zero] at hev
  have hn1 : (n + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2 : (n + 2 : K) ≠ 0 := by exact_mod_cast (by positivity : (n + 2 : ℕ) ≠ 0)
  rw [eq_div_iff hn2, pow_succ (2 : K) (2 * n)]
  apply mul_left_cancel₀ hn1
  linear_combination -hev

/-- Unconditional complex root product `∏ (1 - α_i) = 2^{2n + 1} / (n + 2)` for `pPoly ℂ n`. -/
theorem prod_one_sub_roots_pPoly_complex (n : ℕ) :
    ((pPoly ℂ n).roots.map fun α ↦ 1 - α).prod = (2 : ℂ) ^ (2 * n + 1) / (n + 2 : ℂ) :=
  prod_one_sub_roots_pPoly n (IsAlgClosed.splits _)

/-- Root product `∏ (1 + α_i) = 2^{2n + 1} / ((n + 1)(n + 2))` when `pPoly K n` splits over a
characteristic-zero field `K`. -/
theorem prod_one_add_roots_pPoly {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (hs : (pPoly K n).Splits) :
    ((pPoly K n).roots.map fun α ↦ 1 + α).prod =
      (2 : K) ^ (2 * n + 1) / ((n + 1 : K) * (n + 2 : K)) := by
  have hev := hs.eval_eq_prod_roots (-1)
  have hcard : (pPoly K n).roots.card = 2 * n := by
    rw [← hs.natDegree_eq_card_roots, natDegree_pPoly]
  have hmap : ((pPoly K n).roots.map fun α ↦ -1 - α).prod =
      ((pPoly K n).roots.map fun α ↦ 1 + α).prod := by
    have hcongr : (pPoly K n).roots.map (fun α ↦ -1 - α) =
        (pPoly K n).roots.map (fun α ↦ (-1 : K) * (1 + α)) :=
      Multiset.map_congr rfl fun α _ ↦ by ring
    have heven : Even (2 * n) := ⟨n, by ring⟩
    rw [hcongr, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard,
      heven.neg_one_pow, one_mul]
  rw [eval_neg_one_pPoly, leadingCoeff_pPoly_field, hmap, div_mul_eq_mul_div,
    eq_div_iff two_ne_zero] at hev
  have hn12 : (n + 1 : K) * (n + 2 : K) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
      (by exact_mod_cast (by positivity : (n + 2 : ℕ) ≠ 0))
  rw [eq_div_iff hn12, pow_succ (2 : K) (2 * n)]
  linear_combination -hev

/-- Unconditional complex root product `∏ (1 + α_i) = 2^{2n + 1} / ((n + 1)(n + 2))` for
`pPoly ℂ n`. -/
theorem prod_one_add_roots_pPoly_complex (n : ℕ) :
    ((pPoly ℂ n).roots.map fun α ↦ 1 + α).prod =
      (2 : ℂ) ^ (2 * n + 1) / ((n + 1 : ℂ) * (n + 2 : ℂ)) :=
  prod_one_add_roots_pPoly n (IsAlgClosed.splits _)

/-- Product of all roots `(pPoly K n).roots.prod = 1` when `pPoly K n` splits over a
characteristic-zero field `K`. -/
theorem prod_roots_pPoly {K : Type*} [Field K] [CharZero K] (n : ℕ) (hs : (pPoly K n).Splits) :
    (pPoly K n).roots.prod = 1 := by
  have hev := hs.eval_eq_prod_roots 0
  have hcard : (pPoly K n).roots.card = 2 * n := by
    rw [← hs.natDegree_eq_card_roots, natDegree_pPoly]
  have hmap : ((pPoly K n).roots.map fun α ↦ 0 - α).prod = (pPoly K n).roots.prod := by
    have hcongr : (pPoly K n).roots.map (fun α ↦ 0 - α) =
        (pPoly K n).roots.map (fun α ↦ (-1 : K) * α) :=
      Multiset.map_congr rfl fun α _ ↦ by ring
    have heven : Even (2 * n) := ⟨n, by ring⟩
    rw [hcongr, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard,
      heven.neg_one_pow, one_mul, Multiset.map_id']
  rw [← coeff_zero_eq_eval_zero, coeff_zero_pPoly_eq_coeff_two_mul, ← natDegree_pPoly K n,
    ← leadingCoeff, hmap] at hev
  exact mul_left_cancel₀ (leadingCoeff_ne_zero.mpr (pPoly_ne_zero K n))
    (by linear_combination -hev)

/-- Unconditional complex root product `(pPoly ℂ n).roots.prod = 1` for all `n : ℕ`. -/
theorem prod_roots_pPoly_complex (n : ℕ) : (pPoly ℂ n).roots.prod = 1 :=
  prod_roots_pPoly n (IsAlgClosed.splits _)

end DiscriminantAndRoots

end Papers.arxiv_2607_16940
