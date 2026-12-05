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

public import PaperLib.Algebra.Polynomial.ReciprocalSeries
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevAlgebraic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Generating Functions and Basic Properties of the Chebyshev-like Polynomials `p_n(z)`

Formalization of Sections 1 and 2 of Karl Dilcher, Seon-Hong Kim, and Kenneth B. Stolarsky,
*"Properties of two Chebyshev-like polynomial sequences"* (`arXiv:2607.16940v1`), introducing the
generating series `F(z, t) = (1 - (z + 1)^2 t)^{-1}`, its relation to Chebyshev polynomials of the
second kind `U_n`, and the reciprocal polynomial sequence `p_n(z)` together with its recurrences,
closed rational formula, explicit binomial coefficients, and Turán inequality.

## Main declarations

* Generating series (Section 1): `Papers.arxiv_2607_16940.fGenSeries`,
  `Papers.arxiv_2607_16940.fGenSeries_def`, `Papers.arxiv_2607_16940.coeff_fGenSeries`,
  `Papers.arxiv_2607_16940.fGenSeriesNeg`, `Papers.arxiv_2607_16940.fGenSeriesNeg_def`,
  `Papers.arxiv_2607_16940.coeff_fGenSeriesNeg`,
  `Papers.arxiv_2607_16940.one_sub_mul_fGenSeries`,
  `Papers.arxiv_2607_16940.one_sub_mul_fGenSeriesNeg`,
  `Papers.arxiv_2607_16940.ringInverse_one_sub_add_one_sq_mul_X`,
  `Papers.arxiv_2607_16940.ringInverse_one_sub_neg_add_one_sq_mul_X`,
  `Papers.arxiv_2607_16940.inv_one_sub_add_one_sq_mul_X`,
  `Papers.arxiv_2607_16940.inv_one_sub_add_one_sq_mul_X_eq_map`,
  `Papers.arxiv_2607_16940.inv_one_sub_neg_add_one_sq_mul_X`,
  `Papers.arxiv_2607_16940.inv_one_sub_neg_add_one_sq_mul_X_eq_map`,
  `Papers.arxiv_2607_16940.fGenSeries_mul_fGenSeriesNeg`,
  `Papers.arxiv_2607_16940.inv_mul_inv_eq_series_div`,
  `Papers.arxiv_2607_16940.fGenSeries_mul_fGenSeriesNeg_denom_mul`,
  `Papers.arxiv_2607_16940.fGenSeries_mul_fGenSeriesNeg_eq_chebyshevU`,
  `Papers.arxiv_2607_16940.inv_mul_inv_eq_inv_chebyshev_denom`,
  `Papers.arxiv_2607_16940.inv_mul_inv_eq_mk_chebyshevU`,
  `Papers.arxiv_2607_16940.eval_chebyshevU_eq_sum`,
  `Papers.arxiv_2607_16940.eval_chebyshevU_eq_sub_pow`.
* Definition and basic properties of `p_n(z)` (Section 2): `Papers.arxiv_2607_16940.pPoly`,
  `Papers.arxiv_2607_16940.pPoly_def`, `Papers.arxiv_2607_16940.pPoly_zero`,
  `Papers.arxiv_2607_16940.pPoly_map`, `Papers.arxiv_2607_16940.pPoly_eq_div_sum`,
  `Papers.arxiv_2607_16940.fGenSeries_sq`,
  `Papers.arxiv_2607_16940.fGenSeries_sq_mul_fGenSeriesNeg`,
  `Papers.arxiv_2607_16940.inv_sq_mul_inv_eq_mk_pPoly`,
  `Papers.arxiv_2607_16940.denom_mul_mk_pPoly`,
  `Papers.arxiv_2607_16940.inv_denom_eq_mk_pPoly`,
  `Papers.arxiv_2607_16940.coeff_two_mul_pPoly`, `Papers.arxiv_2607_16940.natDegree_pPoly_le`,
  `Papers.arxiv_2607_16940.natDegree_pPoly`, `Papers.arxiv_2607_16940.leadingCoeff_pPoly`,
  `Papers.arxiv_2607_16940.pPoly_ne_zero`, `Papers.arxiv_2607_16940.isReciprocalAt_pPoly`,
  `Papers.arxiv_2607_16940.reflect_two_mul_pPoly`,
  `Papers.arxiv_2607_16940.isSelfReciprocal_pPoly`,
  `Papers.arxiv_2607_16940.isSelfReciprocal_pPoly_int`,
  `Papers.arxiv_2607_16940.isSelfReciprocal_pPoly_rat`,
  `Papers.arxiv_2607_16940.pow_mul_eval_inv_pPoly`, `Papers.arxiv_2607_16940.eval_one_pPoly`,
  `Papers.arxiv_2607_16940.eval_neg_one_pPoly`, `Papers.arxiv_2607_16940.sum_coeff_pPoly`, and
  Table 1 (`Papers.arxiv_2607_16940.pPoly_one` through `Papers.arxiv_2607_16940.pPoly_five`).
* Recurrences: `Papers.arxiv_2607_16940.pPoly_succ_rec`,
  `Papers.arxiv_2607_16940.pPoly_two_term_rec`,
  `Papers.arxiv_2607_16940.pPoly_three_term_rec`.
* Closed formula and partial fractions: `Papers.arxiv_2607_16940.sixteen_mul_X_sq_mul_pPoly`,
  `Papers.arxiv_2607_16940.sixteen_mul_X_sq_mul_pPoly_eq`,
  `Papers.arxiv_2607_16940.sixteen_mul_X_sq_mul_pPoly_series`,
  `Papers.arxiv_2607_16940.fGenSeries_eval_partial_fraction`,
  `Papers.arxiv_2607_16940.eval_pPoly_eq_div`, `Papers.arxiv_2607_16940.eval_pPoly_eq_div_sub`.
* Coefficient formulas: `Papers.arxiv_2607_16940.four_mul_coeff_two_mul_pPoly`,
  `Papers.arxiv_2607_16940.coeff_two_mul_pPoly_rat`,
  `Papers.arxiv_2607_16940.eight_mul_coeff_two_mul_add_one_pPoly`,
  `Papers.arxiv_2607_16940.two_mul_coeff_two_mul_add_one_pPoly`,
  `Papers.arxiv_2607_16940.coeff_two_mul_add_one_pPoly_rat`,
  `Papers.arxiv_2607_16940.coeff_zero_pPoly`,
  `Papers.arxiv_2607_16940.coeff_zero_pPoly_eq_coeff_two_mul`.
* Quadratic identity and Turán inequality: `Papers.arxiv_2607_16940.pPoly_sq_sub_mul_succ`,
  `Papers.arxiv_2607_16940.pPoly_eval_pos_real`, `Papers.arxiv_2607_16940.pPoly_turan_pos_real`,
  `Papers.arxiv_2607_16940.pPoly_turan_eq_zero_at_neg_one`.

## Source correspondence

* `chebyshev-like8.tex`:
  * Section 1: equations (1.2), (1.3), (1.4), (1.7), Chebyshev `U_n((z^2 + 1)/(z^2 - 1))`
    identities, and Table 1.
  * Section 2: equations (2.1)–(2.6), Proposition 2.1 (equations (2.7)–(2.9) and (2.9a)),
    Proposition 2.2 (equations (2.10), (2.11), (2.15)), Proposition 2.3 (equations (2.12)–(2.14),
    (2.16), (2.17)), Proposition 2.4 (equations (2.18), (2.19)).
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2607_16940

open Polynomial

/-! ### Section 1: Generating Functions and Chebyshev Connections -/
section GeneratingSeries

/-- The formal power series `F(z, t) = (1 - (z + 1)^2 t)⁻¹ = ∑ (z + 1)^{2n} t^n` in
`PowerSeries (R[X])`. -/
noncomputable def fGenSeries (R : Type*) [CommRing R] : PowerSeries (R[X]) :=
  PowerSeries.mk fun n ↦ (X + 1 : R[X]) ^ (2 * n)

/-- Definitional expansion of `Papers.arxiv_2607_16940.fGenSeries`. -/
theorem fGenSeries_def (R : Type*) [CommRing R] :
    fGenSeries R = PowerSeries.mk fun n ↦ (X + 1 : R[X]) ^ (2 * n) := rfl

/-- The `n`-th coefficient of `fGenSeries R` is `(X + 1) ^ (2 * n)`. -/
@[simp, grind =]
theorem coeff_fGenSeries (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (fGenSeries R) = (X + 1 : R[X]) ^ (2 * n) :=
  PowerSeries.coeff_mk n _

/-- The negated-argument formal power series `F(-z, t) = ∑ (z - 1)^{2n} t^n` in
`PowerSeries (R[X])`. -/
noncomputable def fGenSeriesNeg (R : Type*) [CommRing R] : PowerSeries (R[X]) :=
  PowerSeries.mk fun n ↦ (X - 1 : R[X]) ^ (2 * n)

/-- Definitional expansion of `Papers.arxiv_2607_16940.fGenSeriesNeg`. -/
theorem fGenSeriesNeg_def (R : Type*) [CommRing R] :
    fGenSeriesNeg R = PowerSeries.mk fun n ↦ (X - 1 : R[X]) ^ (2 * n) := rfl

/-- The `n`-th coefficient of `fGenSeriesNeg R` is `(X - 1) ^ (2 * n)`. -/
@[simp, grind =]
theorem coeff_fGenSeriesNeg (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (fGenSeriesNeg R) = (X - 1 : R[X]) ^ (2 * n) :=
  PowerSeries.coeff_mk n _

/-- Multiplicative inverse identity `(1 - (X + 1)^2 t) * F(z, t) = 1` in `PowerSeries (R[X])`. -/
theorem one_sub_mul_fGenSeries {R : Type*} [CommRing R] :
    (1 - PowerSeries.C ((X + 1 : R[X]) ^ 2) * PowerSeries.X) * fGenSeries R = 1 := by
  have heq : fGenSeries R = PowerSeries.mk fun n ↦ ((X + 1 : R[X]) ^ 2) ^ n := by
    ext n; simp [pow_mul]
  rw [heq, mul_comm]
  exact TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one ((X + 1 : R[X]) ^ 2)

/-- `Ring.inverse` identity for `F(z, t)` in `PowerSeries (R[X])`. -/
theorem ringInverse_one_sub_add_one_sq_mul_X {R : Type*} [CommRing R] :
    Ring.inverse (1 - PowerSeries.C ((X + 1 : R[X]) ^ 2) * PowerSeries.X) = fGenSeries R :=
  Ring.inverse_unit ⟨_, fGenSeries R, one_sub_mul_fGenSeries,
    by rw [mul_comm]; exact one_sub_mul_fGenSeries⟩

/-- Multiplicative inverse identity `(1 - (-X + 1)^2 t) * F(-z, t) = 1` in
`PowerSeries (R[X])`. -/
theorem one_sub_mul_fGenSeriesNeg {R : Type*} [CommRing R] :
    (1 - PowerSeries.C ((-X + 1 : R[X]) ^ 2) * PowerSeries.X) * fGenSeriesNeg R = 1 := by
  have heq : fGenSeriesNeg R = PowerSeries.mk fun n ↦ ((X - 1 : R[X]) ^ 2) ^ n := by
    ext n; simp [pow_mul]
  rw [show (-X + 1 : R[X]) ^ 2 = (X - 1 : R[X]) ^ 2 by ring, heq, mul_comm]
  exact TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one ((X - 1 : R[X]) ^ 2)

/-- `Ring.inverse` identity for `F(-z, t)` in `PowerSeries (R[X])`. -/
theorem ringInverse_one_sub_neg_add_one_sq_mul_X {R : Type*} [CommRing R] :
    Ring.inverse (1 - PowerSeries.C ((-X + 1 : R[X]) ^ 2) * PowerSeries.X) =
      fGenSeriesNeg R :=
  Ring.inverse_unit ⟨_, fGenSeriesNeg R, one_sub_mul_fGenSeriesNeg,
    by rw [mul_comm]; exact one_sub_mul_fGenSeriesNeg⟩

/-- Field inverse formula `(1 - (z + 1)^2 t)⁻¹ = ∑ (z + 1)^{2n} t^n` in `PowerSeries K`. -/
theorem inv_one_sub_add_one_sq_mul_X {K : Type*} [Field K] (z : K) :
    (1 - PowerSeries.C ((z + 1) ^ 2) * PowerSeries.X)⁻¹ =
      PowerSeries.mk fun n ↦ (z + 1) ^ (2 * n) := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp),
    show (PowerSeries.mk fun n ↦ (z + 1) ^ (2 * n)) = PowerSeries.mk fun n ↦ ((z + 1) ^ 2) ^ n
      by ext n; simp [pow_mul]]
  exact TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one ((z + 1) ^ 2)

/-- Evaluated map compatibility of `fGenSeries` over a field `K`. -/
theorem inv_one_sub_add_one_sq_mul_X_eq_map {K : Type*} [Field K] (z : K) :
    (1 - PowerSeries.C ((z + 1) ^ 2) * PowerSeries.X)⁻¹ =
      (fGenSeries K).map (Polynomial.evalRingHom z) := by
  rw [inv_one_sub_add_one_sq_mul_X z]; ext n; simp

/-- Field inverse formula `(1 - (-z + 1)^2 t)⁻¹ = ∑ (z - 1)^{2n} t^n` in `PowerSeries K`. -/
theorem inv_one_sub_neg_add_one_sq_mul_X {K : Type*} [Field K] (z : K) :
    (1 - PowerSeries.C ((-z + 1) ^ 2) * PowerSeries.X)⁻¹ =
      PowerSeries.mk fun n ↦ (z - 1) ^ (2 * n) := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp), show (-z + 1) ^ 2 = (z - 1) ^ 2 by ring,
    show (PowerSeries.mk fun n ↦ (z - 1) ^ (2 * n)) = PowerSeries.mk fun n ↦ ((z - 1) ^ 2) ^ n
      by ext n; simp [pow_mul]]
  exact TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one ((z - 1) ^ 2)

/-- Evaluated map compatibility of `fGenSeriesNeg` over a field `K`. -/
theorem inv_one_sub_neg_add_one_sq_mul_X_eq_map {K : Type*} [Field K] (z : K) :
    (1 - PowerSeries.C ((-z + 1) ^ 2) * PowerSeries.X)⁻¹ =
      (fGenSeriesNeg K).map (Polynomial.evalRingHom z) := by
  rw [inv_one_sub_neg_add_one_sq_mul_X z]; ext n; simp

/-- Cauchy product expansion of `F(z, t) F(-z, t)` in `PowerSeries (R[X])`. -/
theorem fGenSeries_mul_fGenSeriesNeg (R : Type*) [CommRing R] :
    fGenSeries R * fGenSeriesNeg R =
      PowerSeries.mk fun n ↦
        ∑ k ∈ Finset.range (n + 1), (X + 1 : R[X]) ^ (2 * k) * (X - 1) ^ (2 * (n - k)) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_fGenSeries, coeff_fGenSeriesNeg]

/-- Divided Cauchy product form of `F(z, t) F(-z, t)` in `PowerSeries K` for `z ≠ 1`. -/
theorem inv_mul_inv_eq_series_div {K : Type*} [Field K] {z : K} (hz : z ≠ 1) :
    (1 - PowerSeries.C ((z + 1) ^ 2) * PowerSeries.X)⁻¹ *
        (1 - PowerSeries.C ((-z + 1) ^ 2) * PowerSeries.X)⁻¹ =
      PowerSeries.mk fun n ↦
        (z - 1) ^ (2 * n) * ∑ k ∈ Finset.range (n + 1), ((z + 1) / (z - 1)) ^ (2 * k) := by
  rw [inv_one_sub_add_one_sq_mul_X_eq_map z, inv_one_sub_neg_add_one_sq_mul_X_eq_map z,
    ← map_mul, fGenSeries_mul_fGenSeriesNeg]
  refine PowerSeries.ext fun n ↦ ?_
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, Polynomial.coe_evalRingHom,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [div_pow]; field_simp [sub_ne_zero.mpr hz]
  rw [mul_assoc, ← pow_add, show 2 * (n - k) + 2 * k = 2 * n by omega]

/-- Polynomial-ring denominator identity for `F(z, t) F(-z, t)` in `PowerSeries (R[X])`. -/
theorem fGenSeries_mul_fGenSeriesNeg_denom_mul (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (2 * (X ^ 2 + 1 : R[X])) * PowerSeries.X +
        PowerSeries.C ((X ^ 2 - 1 : R[X]) ^ 2) * PowerSeries.X ^ 2) *
        (fGenSeries R * fGenSeriesNeg R) = 1 := by
  have hfac :
      1 - PowerSeries.C (2 * (X ^ 2 + 1 : R[X])) * PowerSeries.X +
          PowerSeries.C ((X ^ 2 - 1 : R[X]) ^ 2) * PowerSeries.X ^ 2 =
        (1 - PowerSeries.C ((X + 1 : R[X]) ^ 2) * PowerSeries.X) *
          (1 - PowerSeries.C ((-X + 1 : R[X]) ^ 2) * PowerSeries.X) := by
    rw [show (2 * (X ^ 2 + 1 : R[X])) = (X + 1) ^ 2 + (-X + 1) ^ 2 by ring,
      show ((X ^ 2 - 1 : R[X]) ^ 2) = (X + 1) ^ 2 * (-X + 1) ^ 2 by ring, map_add, map_mul]; ring
  rw [hfac]
  calc _ = ((1 - PowerSeries.C ((X + 1 : R[X]) ^ 2) * PowerSeries.X) * fGenSeries R) *
          ((1 - PowerSeries.C ((-X + 1 : R[X]) ^ 2) * PowerSeries.X) * fGenSeriesNeg R) := by ring
    _ = 1 := by rw [one_sub_mul_fGenSeries, one_sub_mul_fGenSeriesNeg, mul_one]

private lemma natDegree_chebyshevU_le (R : Type*) [CommRing R] (n : ℕ) :
    (Polynomial.Chebyshev.U R n).natDegree ≤ n := by
  have h2X : (2 * X : R[X]).natDegree ≤ 1 := by
    rw [mul_comm, ← C_ofNat]; exact (natDegree_mul_C_le _ _).trans natDegree_X_le
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using h2X
  | more k ih0 ih1 =>
    have hrec : Polynomial.Chebyshev.U R (k + 2 : ℕ) =
        2 * X * Polynomial.Chebyshev.U R (k + 1 : ℕ) - Polynomial.Chebyshev.U R (k : ℕ) := by
      have h := Polynomial.Chebyshev.U_add_two R (k : ℤ); norm_cast at h ⊢
    rw [hrec]
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans ((add_le_add h2X ih1).trans (by omega))) (ih0.trans (by omega)))

private noncomputable def homogChebU (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (n + 1),
    Polynomial.C ((Polynomial.Chebyshev.U R n).coeff i) * (X ^ 2 + 1) ^ i * (X ^ 2 - 1) ^ (n - i)

private lemma homogChebU_add_two (R : Type*) [CommRing R] (n : ℕ) :
    homogChebU R (n + 2) =
      2 * (X ^ 2 + 1 : R[X]) * homogChebU R (n + 1) - (X ^ 2 - 1 : R[X]) ^ 2 * homogChebU R n := by
  have hrec : Polynomial.Chebyshev.U R (n + 2 : ℕ) =
      2 * X * Polynomial.Chebyshev.U R (n + 1 : ℕ) - Polynomial.Chebyshev.U R (n : ℕ) := by
    have h := Polynomial.Chebyshev.U_add_two R (n : ℤ); norm_cast at h ⊢
  simp only [homogChebU]
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hrec, coeff_sub, map_sub, sub_mul, sub_mul],
    Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    have hc0 : (2 * X * Polynomial.Chebyshev.U R (n + 1 : ℕ)).coeff 0 = 0 := by
      rw [mul_assoc, coeff_ofNat_mul, coeff_X_mul_zero, mul_zero]
    rw [hc0, map_zero, zero_mul, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hc : (2 * X * Polynomial.Chebyshev.U R (n + 1 : ℕ)).coeff (i + 1) =
        2 * (Polynomial.Chebyshev.U R (n + 1 : ℕ)).coeff i := by
      rw [mul_assoc, coeff_ofNat_mul, coeff_X_mul]
    rw [hc, show n + 2 - (i + 1) = n + 1 - i by omega, map_mul, map_ofNat, pow_succ]; ring
  · rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hc1 : (Polynomial.Chebyshev.U R (n : ℕ)).coeff (n + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_chebyshevU_le R n).trans_lt (by omega))
    have hc2 : (Polynomial.Chebyshev.U R (n : ℕ)).coeff (n + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_chebyshevU_le R n).trans_lt (by omega))
    simp only [hc1, hc2, map_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n + 2 - i = (n - i) + 2 by omega, pow_add]; ring

/-- Polynomial-series connection between `F(z, t) F(-z, t)` and `Polynomial.Chebyshev.U` in
`PowerSeries (R[X])`. -/
theorem fGenSeries_mul_fGenSeriesNeg_eq_chebyshevU (R : Type*) [CommRing R] :
    fGenSeries R * fGenSeriesNeg R =
      PowerSeries.mk fun n ↦
        ∑ i ∈ Finset.range (n + 1),
          Polynomial.C ((Polynomial.Chebyshev.U R n).coeff i) *
            (X ^ 2 + 1) ^ i * (X ^ 2 - 1) ^ (n - i) := by
  set D : PowerSeries (R[X]) :=
    1 - PowerSeries.C (2 * (X ^ 2 + 1 : R[X])) * PowerSeries.X +
      PowerSeries.C ((X ^ 2 - 1 : R[X]) ^ 2) * PowerSeries.X ^ 2
  set H : PowerSeries (R[X]) := PowerSeries.mk (homogChebU R)
  have hD : D * H = 1 := by
    have hdist : D * H = H - PowerSeries.C (2 * (X ^ 2 + 1 : R[X])) * (PowerSeries.X * H) +
        PowerSeries.C ((X ^ 2 - 1 : R[X]) ^ 2) * (PowerSeries.X ^ 2 * H) := by dsimp [D]; ring
    refine PowerSeries.ext fun n ↦ ?_
    rcases n with _ | _ | k
    · rw [hdist, map_add, map_sub]; simp [H, homogChebU, pow_succ, mul_assoc]
    · rw [hdist, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      have hU1 : Polynomial.Chebyshev.U R (1 : ℕ) = C 2 * X := by
        rw [Nat.cast_one, Polynomial.Chebyshev.U_one, C_ofNat]
      have hc0 : (Polynomial.Chebyshev.U R (1 : ℕ)).coeff 0 = 0 := by
        rw [hU1, coeff_C_mul, coeff_X_zero, mul_zero]
      have hc1 : (Polynomial.Chebyshev.U R (1 : ℕ)).coeff 1 = 2 := by
        rw [hU1, coeff_C_mul, coeff_X_one, mul_one]
      have hH0 : homogChebU R 0 = 1 := by simp [homogChebU]
      have hH1 : homogChebU R 1 = 2 * (X ^ 2 + 1 : R[X]) := by
        rw [homogChebU, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1]; simp [C_ofNat]
      have h0 : PowerSeries.coeff 0 H = 1 := by simp [H, hH0]
      have h1 : PowerSeries.coeff (0 + 1) H = 2 * (X ^ 2 + 1 : R[X]) := by simp [H, hH1]
      have hif : ¬ (2 ≤ 0 + 1) := by omega
      rw [h0, h1, ite_eq_right hif, mul_zero, PowerSeries.coeff_one,
        ite_eq_right (by omega : 0 + 1 ≠ 0)]
      ring
    · rw [hdist, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      have hif : 2 ≤ k + 1 + 1 := by omega
      rw [ite_eq_left hif, show k + 1 + 1 - 2 = k by omega]
      simp only [H, PowerSeries.coeff_mk, show k + 1 + 1 = k + 2 by omega, homogChebU_add_two,
        PowerSeries.coeff_one, ite_eq_right (by omega : k + 2 ≠ 0)]
      ring
  have hF := fGenSeries_mul_fGenSeriesNeg_denom_mul R
  change D * (fGenSeries R * fGenSeriesNeg R) = 1 at hF
  calc _ = (D * H) * (fGenSeries R * fGenSeriesNeg R) := by rw [hD, one_mul]
    _ = H * (D * (fGenSeries R * fGenSeriesNeg R)) := by ring
    _ = H := by rw [hF, mul_one]

private lemma sq_sub_one_ne_zero {K : Type*} [Field K] {z : K} (hz1 : z ≠ 1) (hzn1 : z ≠ -1) :
    z ^ 2 - 1 ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp (by linear_combination h : (z - 1) * (z + 1) = 0) with h1 | h2
  · exact hz1 (sub_eq_zero.mp h1)
  · exact hzn1 (eq_neg_iff_add_eq_zero.mpr h2)

/-- Generating function denominator identity in `PowerSeries K` for `z ≠ ±1`. -/
theorem inv_mul_inv_eq_inv_chebyshev_denom {K : Type*} [Field K] {z : K}
    (hz1 : z ≠ 1) (hzn1 : z ≠ -1) :
    (1 - PowerSeries.C ((z + 1) ^ 2) * PowerSeries.X)⁻¹ *
        (1 - PowerSeries.C ((-z + 1) ^ 2) * PowerSeries.X)⁻¹ =
      (1 - PowerSeries.C (2 * ((z ^ 2 + 1) / (z ^ 2 - 1))) *
            (PowerSeries.C (z ^ 2 - 1) * PowerSeries.X) +
          (PowerSeries.C (z ^ 2 - 1) * PowerSeries.X) ^ 2)⁻¹ := by
  have hz2 := sq_sub_one_ne_zero hz1 hzn1
  have hden :
      1 - PowerSeries.C (2 * ((z ^ 2 + 1) / (z ^ 2 - 1))) *
            (PowerSeries.C (z ^ 2 - 1) * PowerSeries.X) +
          (PowerSeries.C (z ^ 2 - 1) * PowerSeries.X) ^ 2 =
        (1 - PowerSeries.C ((z + 1) ^ 2) * PowerSeries.X) *
          (1 - PowerSeries.C ((-z + 1) ^ 2) * PowerSeries.X) := by
    have hc1 : 2 * ((z ^ 2 + 1) / (z ^ 2 - 1)) * (z ^ 2 - 1) = (z + 1) ^ 2 + (-z + 1) ^ 2 := by
      field_simp [hz2]; ring
    rw [← mul_assoc (PowerSeries.C _), ← map_mul, mul_pow, ← map_pow, hc1,
      show (z ^ 2 - 1) ^ 2 = (z + 1) ^ 2 * (-z + 1) ^ 2 by ring, map_add, map_mul]; ring
  rw [hden, PowerSeries.mul_inv_rev, mul_comm]

/-- Chebyshev second-kind expansion of `F(z, t) F(-z, t)` in `PowerSeries K` for `z ≠ ±1`. -/
theorem inv_mul_inv_eq_mk_chebyshevU {K : Type*} [Field K] {z : K}
    (hz1 : z ≠ 1) (hzn1 : z ≠ -1) :
    (1 - PowerSeries.C ((z + 1) ^ 2) * PowerSeries.X)⁻¹ *
        (1 - PowerSeries.C ((-z + 1) ^ 2) * PowerSeries.X)⁻¹ =
      PowerSeries.mk fun n ↦
        (z ^ 2 - 1) ^ n * (Polynomial.Chebyshev.U K n).eval ((z ^ 2 + 1) / (z ^ 2 - 1)) := by
  have hz2 := sq_sub_one_ne_zero hz1 hzn1
  rw [inv_one_sub_add_one_sq_mul_X_eq_map z, inv_one_sub_neg_add_one_sq_mul_X_eq_map z,
    ← map_mul, fGenSeries_mul_fGenSeriesNeg_eq_chebyshevU]
  refine PowerSeries.ext fun n ↦ ?_
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, Polynomial.coe_evalRingHom,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_chebyshevU_le K n)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [div_pow]; field_simp [hz2]; rw [mul_assoc, ← pow_add, show n - i + i = n by omega]

/-- Expression of `U_n((z^2 + 1)/(z^2 - 1))` as a finite sum over `((z + 1)/(z - 1))^{2k}` for
`z ≠ ±1` over any field `K`. -/
theorem eval_chebyshevU_eq_sum {K : Type*} [Field K] {z : K}
    (hz1 : z ≠ 1) (hzn1 : z ≠ -1) (n : ℕ) :
    (Polynomial.Chebyshev.U K n).eval ((z ^ 2 + 1) / (z ^ 2 - 1)) =
      ((z - 1) / (z + 1)) ^ n * ∑ k ∈ Finset.range (n + 1), ((z + 1) / (z - 1)) ^ (2 * k) := by
  have hcoeff := congrArg (PowerSeries.coeff n)
    ((inv_mul_inv_eq_series_div hz1).symm.trans (inv_mul_inv_eq_mk_chebyshevU hz1 hzn1))
  simp only [PowerSeries.coeff_mk] at hcoeff
  have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hzadd : z + 1 ≠ 0 := fun h ↦ hzn1 (eq_neg_iff_add_eq_zero.mpr h)
  have hdiv : (z ^ 2 - 1) ^ n ≠ 0 := pow_ne_zero _ (sq_sub_one_ne_zero hz1 hzn1)
  apply mul_left_cancel₀ hdiv
  rw [← hcoeff, show z ^ 2 - 1 = (z - 1) * (z + 1) by ring, mul_pow, two_mul, pow_add, div_pow]
  field_simp [hzsub, hzadd]

/-- Closed difference-of-powers expression for `U_n((z^2 + 1)/(z^2 - 1))` when `z ≠ 0`, `z ≠ ±1`,
and `4 ≠ 0` in `K`. -/
theorem eval_chebyshevU_eq_sub_pow {K : Type*} [Field K] [NeZero (4 : K)] {z : K}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzn1 : z ≠ -1) (n : ℕ) :
    (Polynomial.Chebyshev.U K n).eval ((z ^ 2 + 1) / (z ^ 2 - 1)) =
      (z ^ 2 - 1) / (4 * z) *
        (((z + 1) / (z - 1)) ^ (n + 1) - ((z - 1) / (z + 1)) ^ (n + 1)) := by
  have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hzadd : z + 1 ≠ 0 := fun h ↦ hzn1 (eq_neg_iff_add_eq_zero.mpr h)
  have h4z : 4 * z ≠ 0 := mul_ne_zero (NeZero.ne (4 : K)) hz0
  have hz2 := sq_sub_one_ne_zero hz1 hzn1
  have hs : ((2 * z / (z ^ 2 - 1)) : K) ^ 2 = ((z ^ 2 + 1) / (z ^ 2 - 1)) ^ 2 - 1 := by
    field_simp [hz2]; ring
  have hs0 : (2 * z / (z ^ 2 - 1) : K) ≠ 0 :=
    div_ne_zero (fun h ↦ h4z (by linear_combination 2 * h)) hz2
  have : NeZero (2 : K) := ⟨fun h2 ↦ NeZero.ne (4 : K) (by linear_combination 2 * h2)⟩
  rw [Polynomial.Chebyshev.eval_U_of_sq_eq hs0 hs n,
    show (z ^ 2 + 1) / (z ^ 2 - 1) + 2 * z / (z ^ 2 - 1) = (z + 1) / (z - 1) by
      field_simp [hzsub, hzadd]; ring,
    show (z ^ 2 + 1) / (z ^ 2 - 1) - 2 * z / (z ^ 2 - 1) = (z - 1) / (z + 1) by
      field_simp [hzsub, hzadd]; ring]
  field_simp [h4z, hz2]; ring

end GeneratingSeries

/-! ### Section 2: The Polynomials `p_n(z)`, Generating Functions, and Basic Properties -/
section DefinitionAndBasic

/-- The Chebyshev-like reciprocal polynomial `p_n(z)` defined by
`p_n(z) = ∑_{k=0}^n (k + 1) (z + 1)^{2k} (z - 1)^{2n - 2k}`. -/
noncomputable def pPoly (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((k + 1 : ℕ) : R) * (X + 1) ^ (2 * k) * (X - 1) ^ (2 * (n - k))

/-- Definitional expansion of `Papers.arxiv_2607_16940.pPoly`. -/
theorem pPoly_def (R : Type*) [CommRing R] (n : ℕ) :
    pPoly R n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((k + 1 : ℕ) : R) * (X + 1) ^ (2 * k) * (X - 1) ^ (2 * (n - k)) := rfl

/-- Base case `n = 0`: `pPoly R 0 = 1`. -/
@[simp, grind =]
theorem pPoly_zero (R : Type*) [CommRing R] : pPoly R 0 = 1 := by simp [pPoly]

/-- `pPoly` commutes with coefficient mapping along any commutative ring homomorphism. -/
theorem pPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (pPoly R n).map f = pPoly S n := by
  simp only [pPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]

/-- Divided evaluation formula `p_n(z) = (z - 1)^{2n} ∑_{k=0}^n (k + 1)((z + 1)/(z - 1))^{2k}`
over a field `K` for `z ≠ 1`. -/
theorem pPoly_eq_div_sum {K : Type*} [Field K] {z : K} (hz : z ≠ 1) (n : ℕ) :
    (pPoly K n).eval z =
      (z - 1) ^ (2 * n) *
        ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : K) * ((z + 1) / (z - 1)) ^ (2 * k) := by
  simp only [pPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [div_pow]; field_simp [sub_ne_zero.mpr hz]
  rw [mul_assoc, ← pow_add, show 2 * (n - k) + 2 * k = 2 * n by omega]

/-- Square of the generating function `F(z, t)`: `F(z, t)^2 = ∑ (n + 1) (z + 1)^{2n} t^n`. -/
theorem fGenSeries_sq (R : Type*) [CommRing R] :
    fGenSeries R ^ 2 =
      PowerSeries.mk fun n ↦ Polynomial.C ((n + 1 : ℕ) : R) * (X + 1 : R[X]) ^ (2 * n) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      PowerSeries.coeff k (fGenSeries R) * PowerSeries.coeff (n - k) (fGenSeries R) =
        (X + 1 : R[X]) ^ (2 * n) := fun k hk ↦ by
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_fGenSeries, coeff_fGenSeries, ← pow_add, show 2 * k + 2 * (n - k) = 2 * n by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Polynomial.C_eq_natCast]

/-- Generating function identity `F(z, t)^2 F(-z, t) = ∑ p_n(z) t^n` in `PowerSeries (R[X])`. -/
theorem fGenSeries_sq_mul_fGenSeriesNeg (R : Type*) [CommRing R] :
    fGenSeries R ^ 2 * fGenSeriesNeg R = PowerSeries.mk (pPoly R) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [fGenSeries_sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk, pPoly]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [PowerSeries.coeff_mk k _, coeff_fGenSeriesNeg, mul_assoc]

/-- Evaluated generating function identity for `p_n(z)` in `PowerSeries K` over any field `K`. -/
theorem inv_sq_mul_inv_eq_mk_pPoly {K : Type*} [Field K] (z : K) :
    (1 - PowerSeries.C ((z + 1) ^ 2) * PowerSeries.X)⁻¹ ^ 2 *
        (1 - PowerSeries.C ((-z + 1) ^ 2) * PowerSeries.X)⁻¹ =
      PowerSeries.mk fun n ↦ (pPoly K n).eval z := by
  rw [inv_one_sub_add_one_sq_mul_X_eq_map z, inv_one_sub_neg_add_one_sq_mul_X_eq_map z,
    ← map_pow, ← map_mul, fGenSeries_sq_mul_fGenSeriesNeg]
  ext n; simp

/-- Rational generating function denominator identity for `∑ p_n(z) t^n` in `PowerSeries (R[X])`. -/
theorem denom_mul_mk_pPoly (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (3 * X ^ 2 + 2 * X + 3 : R[X]) * PowerSeries.X +
        PowerSeries.C ((3 * X ^ 2 - 2 * X + 3 : R[X]) * (X + 1) ^ 2) * PowerSeries.X ^ 2 -
        PowerSeries.C ((X - 1 : R[X]) ^ 2 * (X + 1) ^ 4) * PowerSeries.X ^ 3) *
        PowerSeries.mk (pPoly R) = 1 := by
  have hfac :
      1 - PowerSeries.C (3 * X ^ 2 + 2 * X + 3 : R[X]) * PowerSeries.X +
          PowerSeries.C ((3 * X ^ 2 - 2 * X + 3 : R[X]) * (X + 1) ^ 2) * PowerSeries.X ^ 2 -
          PowerSeries.C ((X - 1 : R[X]) ^ 2 * (X + 1) ^ 4) * PowerSeries.X ^ 3 =
        (1 - PowerSeries.C ((X + 1 : R[X]) ^ 2) * PowerSeries.X) ^ 2 *
          (1 - PowerSeries.C ((-X + 1 : R[X]) ^ 2) * PowerSeries.X) := by
    rw [show (3 * X ^ 2 + 2 * X + 3 : R[X]) = 2 * (X + 1) ^ 2 + (-X + 1) ^ 2 by ring,
      show (3 * X ^ 2 - 2 * X + 3 : R[X]) * (X + 1) ^ 2 =
        (X + 1) ^ 4 + 2 * (X + 1) ^ 2 * (-X + 1) ^ 2 by ring,
      show (X - 1 : R[X]) ^ 2 * (X + 1) ^ 4 = (X + 1) ^ 4 * (-X + 1) ^ 2 by ring]
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  rw [hfac, ← fGenSeries_sq_mul_fGenSeriesNeg]
  calc _ = ((1 - PowerSeries.C ((X + 1 : R[X]) ^ 2) * PowerSeries.X) * fGenSeries R) ^ 2 *
          ((1 - PowerSeries.C ((-X + 1 : R[X]) ^ 2) * PowerSeries.X) * fGenSeriesNeg R) := by ring
    _ = 1 := by rw [one_sub_mul_fGenSeries, one_sub_mul_fGenSeriesNeg, one_pow, mul_one]

/-- Field generating function inverse identity for `∑ p_n(z) t^n` in `PowerSeries K`. -/
theorem inv_denom_eq_mk_pPoly {K : Type*} [Field K] (z : K) :
    (1 - PowerSeries.C (3 * z ^ 2 + 2 * z + 3) * PowerSeries.X +
        PowerSeries.C ((3 * z ^ 2 - 2 * z + 3) * (z + 1) ^ 2) * PowerSeries.X ^ 2 -
        PowerSeries.C ((z - 1) ^ 2 * (z + 1) ^ 4) * PowerSeries.X ^ 3)⁻¹ =
      PowerSeries.mk fun n ↦ (pPoly K n).eval z := by
  have hc : PowerSeries.constantCoeff
      (1 - PowerSeries.C (3 * z ^ 2 + 2 * z + 3) * PowerSeries.X +
        PowerSeries.C ((3 * z ^ 2 - 2 * z + 3) * (z + 1) ^ 2) * PowerSeries.X ^ 2 -
        PowerSeries.C ((z - 1) ^ 2 * (z + 1) ^ 4) * PowerSeries.X ^ 3) ≠ 0 := by
    simp [pow_succ]
  rw [PowerSeries.inv_eq_iff_mul_eq_one hc, mul_comm]
  have hmap := congrArg (PowerSeries.map (Polynomial.evalRingHom z)) (denom_mul_mk_pPoly K)
  have hmk : PowerSeries.map (Polynomial.evalRingHom z) (PowerSeries.mk (pPoly K)) =
      PowerSeries.mk fun n ↦ (pPoly K n).eval z := by ext n; simp
  simpa [map_mul, map_sub, map_add, map_one, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    hmk] using hmap

private lemma monic_X_add_one (R : Type*) [CommRing R] : (X + 1 : R[X]).Monic := by
  rw [← C_1]; exact monic_X_add_C 1

private lemma monic_X_sub_one (R : Type*) [CommRing R] : (X - 1 : R[X]).Monic := by
  rw [← C_1]; exact monic_X_sub_C 1

private lemma natDegree_X_add_one_pow_mul_X_sub_one_pow_le {R : Type*} [CommRing R] (a b : ℕ) :
    ((X + 1 : R[X]) ^ a * (X - 1) ^ b).natDegree ≤ a + b := by
  nontriviality R
  have h1 : (X + 1 : R[X]).natDegree ≤ 1 := by rw [← C_1]; exact (natDegree_X_add_C 1).le
  have h2 : (X - 1 : R[X]).natDegree ≤ 1 := by rw [← C_1]; exact (natDegree_X_sub_C 1).le
  have ha : ((X + 1 : R[X]) ^ a).natDegree ≤ a :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left a h1).trans_eq (mul_one a))
  have hb : ((X - 1 : R[X]) ^ b).natDegree ≤ b :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left b h2).trans_eq (mul_one b))
  exact natDegree_mul_le.trans (add_le_add ha hb)

/-- Coefficient of `z^{2n}` in `p_n(z)` equals the triangular number `(n + 1)(n + 2) / 2`. -/
theorem coeff_two_mul_pPoly (R : Type*) [CommRing R] (n : ℕ) :
    (pPoly R n).coeff (2 * n) = (((n + 1) * (n + 2) / 2 : ℕ) : R) := by
  nontriviality R
  rw [pPoly, finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (Polynomial.C ((k + 1 : ℕ) : R) * (X + 1) ^ (2 * k) * (X - 1) ^ (2 * (n - k))).coeff
          (2 * n) = ((k + 1 : ℕ) : R) := fun k hk ↦ by
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hm : ((X + 1 : R[X]) ^ (2 * k) * (X - 1) ^ (2 * (n - k))).Monic :=
      ((monic_X_add_one R).pow _).mul ((monic_X_sub_one R).pow _)
    have hd : ((X + 1 : R[X]) ^ (2 * k) * (X - 1) ^ (2 * (n - k))).natDegree = 2 * n := by
      rw [((monic_X_add_one R).pow _).natDegree_mul ((monic_X_sub_one R).pow _),
        (monic_X_add_one R).natDegree_pow, (monic_X_sub_one R).natDegree_pow, ← C_1,
        natDegree_X_add_C, natDegree_X_sub_C]; omega
    rw [mul_assoc, coeff_C_mul, ← hd, ← leadingCoeff, hm.leadingCoeff, mul_one]
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum]
  congr 1
  have hsum : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (k + 1) = (m + 1) * (m + 2) / 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hmul : 2 * ((m + 1) * (m + 2) / 2 + (m + 1 + 1)) = (m + 1 + 1) * (m + 1 + 2) := by
        rw [mul_add, Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd]; ring
      omega
  exact hsum n

/-- Upper bound `(pPoly R n).natDegree ≤ 2 * n` over any commutative ring `R`. -/
theorem natDegree_pPoly_le (R : Type*) [CommRing R] (n : ℕ) : (pPoly R n).natDegree ≤ 2 * n := by
  rw [pPoly]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_assoc]
  exact (natDegree_C_mul_le _ _).trans
    ((natDegree_X_add_one_pow_mul_X_sub_one_pow_le _ _).trans (by omega))

/-- Exact degree `(pPoly R n).natDegree = 2 * n` over any characteristic-zero commutative ring. -/
theorem natDegree_pPoly (R : Type*) [CommRing R] [CharZero R] (n : ℕ) :
    (pPoly R n).natDegree = 2 * n := by
  refine le_antisymm (natDegree_pPoly_le R n) (le_natDegree_of_ne_zero ?_)
  rw [coeff_two_mul_pPoly]
  exact Nat.cast_ne_zero.mpr (Nat.div_pos (by nlinarith) (by decide)).ne'

/-- Leading coefficient of `pPoly R n` over any characteristic-zero commutative ring. -/
theorem leadingCoeff_pPoly (R : Type*) [CommRing R] [CharZero R] (n : ℕ) :
    (pPoly R n).leadingCoeff = (((n + 1) * (n + 2) / 2 : ℕ) : R) := by
  rw [leadingCoeff, natDegree_pPoly, coeff_two_mul_pPoly]

/-- Non-vanishing of `pPoly R n` over any characteristic-zero commutative ring. -/
theorem pPoly_ne_zero (R : Type*) [CommRing R] [CharZero R] (n : ℕ) : pPoly R n ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : R[X] ↦ p.coeff (2 * n)) h0
  rw [coeff_two_mul_pPoly, coeff_zero] at hc
  exact Nat.cast_ne_zero.mpr (Nat.div_pos (by nlinarith) (by decide)).ne' hc

/-- Fixed-degree palindromicity `(pPoly R n).IsReciprocalAt (2 * n)` over any commutative ring. -/
theorem isReciprocalAt_pPoly (R : Type*) [CommRing R] (n : ℕ) :
    (pPoly R n).IsReciprocalAt (2 * n) := by
  rw [pPoly]
  refine Polynomial.IsReciprocalAt.sum _ _ fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : ((X + 1 : R[X]) ^ (2 * k)).IsReciprocalAt (2 * k) := by
    simpa [mul_one] using (Polynomial.isReciprocalAt_X_add_one (R := R)).pow (2 * k)
  have h2 : ((X - 1 : R[X]) ^ (2 * (n - k))).IsReciprocalAt (2 * (n - k)) := by
    have hsub : ((X - 1 : R[X]) ^ 2).IsReciprocalAt 2 := by
      rw [show ((X - 1 : R[X]) ^ 2) = (1 - X : R[X]) ^ 2 by ring]
      exact Polynomial.isReciprocalAt_one_sub_X_sq
    rw [pow_mul, mul_comm 2 (n - k)]; exact hsub.pow (n - k)
  have hprod : ((X + 1 : R[X]) ^ (2 * k) * (X - 1) ^ (2 * (n - k))).IsReciprocalAt (2 * n) := by
    simpa [show 2 * k + 2 * (n - k) = 2 * n by omega] using h1.mul h2
  rw [mul_assoc, ← smul_eq_C_mul]; exact hprod.smul _

/-- Reflection identity `(pPoly R n).reflect (2 * n) = pPoly R n` over any commutative ring. -/
theorem reflect_two_mul_pPoly (R : Type*) [CommRing R] (n : ℕ) :
    (pPoly R n).reflect (2 * n) = pPoly R n :=
  (isReciprocalAt_pPoly R n).reflect_eq

/-- Self-reciprocity `(pPoly R n).IsSelfReciprocal` over any characteristic-zero
commutative ring. -/
theorem isSelfReciprocal_pPoly (R : Type*) [CommRing R] [CharZero R] (n : ℕ) :
    (pPoly R n).IsSelfReciprocal :=
  (Polynomial.isReciprocalAt_iff_isSelfReciprocal (natDegree_pPoly R n)).mp
    (isReciprocalAt_pPoly R n)

/-- Self-reciprocity of `pPoly ℤ n`. -/
theorem isSelfReciprocal_pPoly_int (n : ℕ) : (pPoly ℤ n).IsSelfReciprocal :=
  isSelfReciprocal_pPoly ℤ n

/-- Self-reciprocity of `pPoly ℚ n`. -/
theorem isSelfReciprocal_pPoly_rat (n : ℕ) : (pPoly ℚ n).IsSelfReciprocal :=
  isSelfReciprocal_pPoly ℚ n

/-- Reciprocal functional equation `z^{2n} p_n(1/z) = p_n(z)` for `z ≠ 0` over any field `K`. -/
theorem pow_mul_eval_inv_pPoly {K : Type*} [Field K] (n : ℕ) {z : K} (hz : z ≠ 0) :
    z ^ (2 * n) * (pPoly K n).eval z⁻¹ = (pPoly K n).eval z :=
  (isReciprocalAt_pPoly K n).pow_mul_eval_inv hz

/-- Boundary evaluation `p_n(1) = (n + 1) 2^{2n}` over any commutative ring `R`. -/
theorem eval_one_pPoly (R : Type*) [CommRing R] (n : ℕ) :
    (pPoly R n).eval 1 = (n + 1 : R) * (2 : R) ^ (2 * n) := by
  rw [pPoly, eval_finsetSum, Finset.sum_range_succ]
  have hlow : ∑ k ∈ Finset.range n,
      (Polynomial.C ((k + 1 : ℕ) : R) * (X + 1) ^ (2 * k) *
        (X - 1) ^ (2 * (n - k))).eval 1 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have : k < n := Finset.mem_range.mp hk
      simp [show 2 * (n - k) ≠ 0 by omega]
  rw [hlow, zero_add]; simp [one_add_one_eq_two]

/-- Boundary evaluation `p_n(-1) = 2^{2n}` over any commutative ring `R`. -/
theorem eval_neg_one_pPoly (R : Type*) [CommRing R] (n : ℕ) :
    (pPoly R n).eval (-1) = (2 : R) ^ (2 * n) := by
  rw [pPoly, eval_finsetSum, Finset.sum_range_succ']
  have hhigh : ∑ k ∈ Finset.range n,
      (Polynomial.C ((k + 1 + 1 : ℕ) : R) * (X + 1) ^ (2 * (k + 1)) *
        (X - 1) ^ (2 * (n - (k + 1)))).eval (-1) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [show 2 * (k + 1) ≠ 0 by omega]
  rw [hhigh, zero_add]
  simpa using show (-1 - 1 : R) ^ (2 * n) = (2 : R) ^ (2 * n) by
    rw [show (-1 - 1 : R) = -(2 : R) by ring, pow_mul, neg_sq, ← pow_mul]

/-- The sum of the coefficients of `pPoly R n` equals `(n + 1) * 2^{2n}`. -/
theorem sum_coeff_pPoly (R : Type*) [CommRing R] (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1), (pPoly R n).coeff k = (n + 1 : R) * (2 : R) ^ (2 * n) := by
  rw [← eval_one_pPoly, eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_pPoly_le R n))]; simp

end DefinitionAndBasic

/-! ### Proposition 2.1: Linear Recurrences and Table 1 -/
section RecurrencesAndTable1

/-- Non-homogeneous first-order recurrence `p_{n+1}(z) = (z - 1)^2 p_n(z) + (n + 2)(z + 1)^{2n+2}`
valid for all `n : ℕ`. -/
theorem pPoly_succ_rec (R : Type*) [CommRing R] (n : ℕ) :
    pPoly R (n + 1) =
      (X - 1) ^ 2 * pPoly R n + Polynomial.C ((n + 2 : ℕ) : R) * (X + 1) ^ (2 * n + 2) := by
  rw [pPoly, Finset.sum_range_succ, Nat.sub_self, mul_zero, pow_zero, mul_one,
    show 2 * (n + 1) = 2 * n + 2 by omega]
  congr 1
  rw [pPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show 2 * (n + 1 - k) = 2 + 2 * (n - k) by omega, pow_add]; ring

/-- Homogeneous two-term recurrence with polynomial-in-`n` coefficients, valid for all `n ≥ 1`. -/
theorem pPoly_two_term_rec (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.C ((n + 1 : ℕ) : R) * pPoly R (n + 1) =
      (Polynomial.C ((2 * n + 3 : ℕ) : R) * X ^ 2 + 2 * X +
          Polynomial.C ((2 * n + 3 : ℕ) : R)) * pPoly R n -
        Polynomial.C ((n + 2 : ℕ) : R) * (X ^ 2 - 1) ^ 2 * pPoly R (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 1 - 1 = m by omega]
  have h1 := pPoly_succ_rec R (m + 1)
  have h2 := pPoly_succ_rec R m
  rw [show m + 1 + 2 = m + 3 by omega, show 2 * (m + 1) + 2 = 2 + (2 * m + 2) by omega] at h1
  have hcomb :
      Polynomial.C ((m + 2 : ℕ) : R) * pPoly R (m + 2) -
        Polynomial.C ((m + 3 : ℕ) : R) * (X + 1) ^ 2 * pPoly R (m + 1) =
      Polynomial.C ((m + 2 : ℕ) : R) * ((X - 1) ^ 2 * pPoly R (m + 1) +
          Polynomial.C ((m + 3 : ℕ) : R) * (X + 1) ^ (2 + (2 * m + 2))) -
        Polynomial.C ((m + 3 : ℕ) : R) * (X + 1) ^ 2 *
          ((X - 1) ^ 2 * pPoly R m + Polynomial.C ((m + 2 : ℕ) : R) * (X + 1) ^ (2 * m + 2)) := by
    rw [h1, h2]
  rw [pow_add] at hcomb
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, map_add, map_mul,
    map_ofNat, map_one] at hcomb ⊢
  linear_combination hcomb

/-- Homogeneous constant-coefficient three-term recurrence valid for all `n ≥ 2`. -/
theorem pPoly_three_term_rec (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    pPoly R (n + 1) =
      (3 * X ^ 2 + 2 * X + 3) * pPoly R n -
        (3 * X ^ 2 - 2 * X + 3) * (X + 1) ^ 2 * pPoly R (n - 1) +
        (X - 1) ^ 2 * (X + 1) ^ 4 * pPoly R (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
    show k + 2 + 1 = k + 3 by omega]
  set a₁ : R[X] := 3 * X ^ 2 + 2 * X + 3
  set a₂ : R[X] := (3 * X ^ 2 - 2 * X + 3) * (X + 1) ^ 2
  set a₃ : R[X] := (X - 1) ^ 2 * (X + 1) ^ 4
  set F : PowerSeries (R[X]) := PowerSeries.mk (pPoly R)
  have hden := denom_mul_mk_pPoly R
  change (1 - PowerSeries.C a₁ * PowerSeries.X + PowerSeries.C a₂ * PowerSeries.X ^ 2 -
      PowerSeries.C a₃ * PowerSeries.X ^ 3) * F = 1 at hden
  have hcoeff := congrArg (PowerSeries.coeff (k + 3)) hden
  have hdist : (1 - PowerSeries.C a₁ * PowerSeries.X + PowerSeries.C a₂ * PowerSeries.X ^ 2 -
        PowerSeries.C a₃ * PowerSeries.X ^ 3) * F =
      F - PowerSeries.C a₁ * (PowerSeries.X * F) + PowerSeries.C a₂ * (PowerSeries.X ^ 2 * F) -
        PowerSeries.C a₃ * (PowerSeries.X ^ 3 * F) := by ring
  rw [hdist, map_sub, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul'] at hcoeff
  have hsub2 : k + 3 - 2 = k + 1 := by omega
  simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel_right, hsub2, F,
    PowerSeries.coeff_mk, PowerSeries.coeff_one, ite_eq_right (by omega : k + 3 ≠ 0)] at hcoeff
  dsimp [a₁, a₂, a₃] at hcoeff
  linear_combination hcoeff

/-- Table 1 (`n = 1`): `p_1(z) = 3 z^2 + 2 z + 3`. -/
theorem pPoly_one (R : Type*) [CommRing R] : pPoly R 1 = 3 * X ^ 2 + 2 * X + 3 := by
  rw [pPoly_succ_rec R 0, pPoly_zero]; norm_num; simp only [C_ofNat]; ring

/-- Table 1 (`n = 2`): `p_2(z) = 6 z^4 + 8 z^3 + 20 z^2 + 8 z + 6`. -/
theorem pPoly_two (R : Type*) [CommRing R] :
    pPoly R 2 = 6 * X ^ 4 + 8 * X ^ 3 + 20 * X ^ 2 + 8 * X + 6 := by
  rw [pPoly_succ_rec R 1, pPoly_one]; norm_num; simp only [C_ofNat]; ring

/-- Table 1 (`n = 3`): `p_3(z) = 10 z^6 + 20 z^5 + 70 z^4 + 56 z^3 + 70 z^2 + 20 z + 10`. -/
theorem pPoly_three (R : Type*) [CommRing R] :
    pPoly R 3 = 10 * X ^ 6 + 20 * X ^ 5 + 70 * X ^ 4 + 56 * X ^ 3 + 70 * X ^ 2 + 20 * X + 10 := by
  rw [pPoly_succ_rec R 2, pPoly_two]; norm_num; simp only [C_ofNat]; ring

/-- Table 1 (`n = 4`):
`p_4(z) = 15 z^8 + 40 z^7 + 180 z^6 + 216 z^5 + 378 z^4 + 216 z^3 + 180 z^2 + 40 z + 15`. -/
theorem pPoly_four (R : Type*) [CommRing R] :
    pPoly R 4 =
      15 * X ^ 8 + 40 * X ^ 7 + 180 * X ^ 6 + 216 * X ^ 5 + 378 * X ^ 4 + 216 * X ^ 3 +
        180 * X ^ 2 + 40 * X + 15 := by
  rw [pPoly_succ_rec R 3, pPoly_three]; norm_num; simp only [C_ofNat]; ring

/-- Table 1 (`n = 5`):
`p_5(z) = 21 z^{10} + 70 z^9 + 385 z^8 + 616 z^7 + 1386 z^6 + 1188 z^5 + 1386 z^4 + 616 z^3 +
385 z^2 + 70 z + 21`. -/
theorem pPoly_five (R : Type*) [CommRing R] :
    pPoly R 5 =
      21 * X ^ 10 + 70 * X ^ 9 + 385 * X ^ 8 + 616 * X ^ 7 + 1386 * X ^ 6 + 1188 * X ^ 5 +
        1386 * X ^ 4 + 616 * X ^ 3 + 385 * X ^ 2 + 70 * X + 21 := by
  rw [pPoly_succ_rec R 4, pPoly_four]; norm_num; simp only [C_ofNat]; ring

end RecurrencesAndTable1

/-! ### Proposition 2.2: Closed Rational Formula and Partial Fractions -/
section ClosedFormula

/-- Cleared closed-form polynomial identity for `16 z^2 p_n(z)` over any commutative ring `R`. -/
theorem sixteen_mul_X_sq_mul_pPoly (R : Type*) [CommRing R] (n : ℕ) :
    16 * X ^ 2 * pPoly R n =
      (X - 1) ^ (2 * n + 4) -
        (X ^ 2 - Polynomial.C ((4 * n + 6 : ℕ) : R) * X + 1) * (X + 1) ^ (2 * n + 2) := by
  induction n with
  | zero => rw [pPoly_zero]; simp only [mul_zero, zero_add, Nat.cast_ofNat, C_ofNat]; ring
  | succ n ih =>
    rw [pPoly_succ_rec, mul_add,
      show 16 * X ^ 2 * ((X - 1) ^ 2 * pPoly R n) = (X - 1) ^ 2 * (16 * X ^ 2 * pPoly R n) by
        ring, ih,
      show (X - 1 : R[X]) ^ (2 * (n + 1) + 4) = (X - 1) ^ 2 * (X - 1) ^ (2 * n + 4) by
        rw [show 2 * (n + 1) + 4 = 2 + (2 * n + 4) by omega, pow_add],
      show (X + 1 : R[X]) ^ (2 * (n + 1) + 2) = (X + 1) ^ 2 * (X + 1) ^ (2 * n + 2) by
        rw [show 2 * (n + 1) + 2 = 2 + (2 * n + 2) by omega, pow_add]]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, map_add, map_mul,
      map_ofNat, map_one]; ring

/-- Alternative cleared closed-form polynomial identity for `16 z^2 p_n(z)`. -/
theorem sixteen_mul_X_sq_mul_pPoly_eq (R : Type*) [CommRing R] (n : ℕ) :
    16 * X ^ 2 * pPoly R n =
      (X - 1) ^ (2 * n + 4) - (X + 1) ^ (2 * n + 4) +
        Polynomial.C ((4 * n + 8 : ℕ) : R) * X * (X + 1) ^ (2 * n + 2) := by
  rw [sixteen_mul_X_sq_mul_pPoly,
    show (X + 1 : R[X]) ^ (2 * n + 4) = (X + 1) ^ 2 * (X + 1) ^ (2 * n + 2) by
      rw [show 2 * n + 4 = 2 + (2 * n + 2) by omega, pow_add]]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, map_add, map_mul, map_ofNat]; ring

/-- Cleared partial fraction identity for `F(z, t)^2 F(-z, t)` in `PowerSeries (R[X])`. -/
theorem sixteen_mul_X_sq_mul_pPoly_series (R : Type*) [CommRing R] :
    PowerSeries.C (16 * X ^ 2 : R[X]) * (fGenSeries R ^ 2 * fGenSeriesNeg R) =
      PowerSeries.C ((X - 1 : R[X]) ^ 4) * fGenSeriesNeg R -
        PowerSeries.C ((X ^ 2 - 1 : R[X]) ^ 2) * fGenSeries R +
        PowerSeries.C (4 * X * (X + 1 : R[X]) ^ 2) * fGenSeries R ^ 2 := by
  set D₁ : PowerSeries (R[X]) := 1 - PowerSeries.C ((X + 1 : R[X]) ^ 2) * PowerSeries.X
  set D₂ : PowerSeries (R[X]) := 1 - PowerSeries.C ((-X + 1 : R[X]) ^ 2) * PowerSeries.X
  have hid :
      PowerSeries.C (16 * X ^ 2 : R[X]) =
        PowerSeries.C ((X - 1 : R[X]) ^ 4) * D₁ ^ 2 -
          PowerSeries.C ((X ^ 2 - 1 : R[X]) ^ 2) * (D₁ * D₂) +
          PowerSeries.C (4 * X * (X + 1 : R[X]) ^ 2) * D₂ := by
    have hc0 : (16 * X ^ 2 : R[X]) =
        (X - 1) ^ 4 - (X ^ 2 - 1) ^ 2 + 4 * X * (X + 1) ^ 2 := by ring
    have hc1 : (0 : R[X]) =
        -2 * (X - 1) ^ 4 * (X + 1) ^ 2 + (X ^ 2 - 1) ^ 2 * ((X + 1) ^ 2 + (-X + 1) ^ 2) -
          4 * X * (X + 1) ^ 2 * (-X + 1) ^ 2 := by ring
    have hc2 : (0 : R[X]) =
        (X - 1) ^ 4 * (X + 1) ^ 4 - (X ^ 2 - 1) ^ 2 * (X + 1) ^ 2 * (-X + 1) ^ 2 := by ring
    have hsum :
        PowerSeries.C ((X - 1 : R[X]) ^ 4) * D₁ ^ 2 -
            PowerSeries.C ((X ^ 2 - 1 : R[X]) ^ 2) * (D₁ * D₂) +
            PowerSeries.C (4 * X * (X + 1 : R[X]) ^ 2) * D₂ =
          PowerSeries.C ((X - 1 : R[X]) ^ 4 - (X ^ 2 - 1) ^ 2 + 4 * X * (X + 1) ^ 2) +
            PowerSeries.C (-2 * (X - 1 : R[X]) ^ 4 * (X + 1) ^ 2 +
              (X ^ 2 - 1) ^ 2 * ((X + 1) ^ 2 + (-X + 1) ^ 2) -
              4 * X * (X + 1) ^ 2 * (-X + 1) ^ 2) * PowerSeries.X +
            PowerSeries.C ((X - 1 : R[X]) ^ 4 * (X + 1) ^ 4 -
              (X ^ 2 - 1) ^ 2 * (X + 1) ^ 2 * (-X + 1) ^ 2) * PowerSeries.X ^ 2 := by
      dsimp [D₁, D₂]; simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
      ring
    rw [hsum, ← hc0, ← hc1, ← hc2, map_zero, zero_mul, zero_mul, add_zero, add_zero]
  calc
    PowerSeries.C (16 * X ^ 2 : R[X]) * (fGenSeries R ^ 2 * fGenSeriesNeg R)
      = (PowerSeries.C ((X - 1 : R[X]) ^ 4) * D₁ ^ 2 -
            PowerSeries.C ((X ^ 2 - 1 : R[X]) ^ 2) * (D₁ * D₂) +
            PowerSeries.C (4 * X * (X + 1 : R[X]) ^ 2) * D₂) *
          (fGenSeries R ^ 2 * fGenSeriesNeg R) := by rw [hid]
    _ = PowerSeries.C ((X - 1 : R[X]) ^ 4) * ((D₁ * fGenSeries R) ^ 2 * fGenSeriesNeg R) -
          PowerSeries.C ((X ^ 2 - 1 : R[X]) ^ 2) *
            ((D₁ * fGenSeries R) * (D₂ * fGenSeriesNeg R) * fGenSeries R) +
          PowerSeries.C (4 * X * (X + 1 : R[X]) ^ 2) *
            ((D₂ * fGenSeriesNeg R) * fGenSeries R ^ 2) := by ring
    _ = _ := by rw [one_sub_mul_fGenSeries, one_sub_mul_fGenSeriesNeg]; ring

private lemma sixteen_mul_sq_ne_zero {K : Type*} [Field K] [NeZero (2 : K)] {z : K}
    (hz : z ≠ 0) : (16 * z ^ 2 : K) ≠ 0 := by
  rw [show (16 : K) = 2 ^ 4 by norm_num]
  exact mul_ne_zero (pow_ne_zero 4 (NeZero.ne 2)) (pow_ne_zero 2 hz)

/-- Partial fraction expansion of `F(z, t)^2 F(-z, t)` in `PowerSeries K` for `z ≠ 0` when
`2 ≠ 0` in `K`. -/
theorem fGenSeries_eval_partial_fraction {K : Type*} [Field K] [NeZero (2 : K)] {z : K}
    (hz : z ≠ 0) :
    (1 - PowerSeries.C ((z + 1) ^ 2) * PowerSeries.X)⁻¹ ^ 2 *
        (1 - PowerSeries.C ((-z + 1) ^ 2) * PowerSeries.X)⁻¹ =
      PowerSeries.C ((z - 1) ^ 4 / (16 * z ^ 2)) *
          (1 - PowerSeries.C ((-z + 1) ^ 2) * PowerSeries.X)⁻¹ -
        PowerSeries.C ((z ^ 2 - 1) ^ 2 / (16 * z ^ 2)) *
          (1 - PowerSeries.C ((z + 1) ^ 2) * PowerSeries.X)⁻¹ +
        PowerSeries.C ((z + 1) ^ 2 / (4 * z)) *
          (1 - PowerSeries.C ((z + 1) ^ 2) * PowerSeries.X)⁻¹ ^ 2 := by
  have h16z2 := sixteen_mul_sq_ne_zero hz
  have h4 : (4 : K) ≠ 0 := fun h ↦ h16z2 (by rw [show (16 : K) = 4 * 4 by norm_num, h]; ring)
  have hmap := congrArg (PowerSeries.map (Polynomial.evalRingHom z))
    (sixteen_mul_X_sq_mul_pPoly_series K)
  simp only [map_mul, map_sub, map_add, map_pow, PowerSeries.map_C, Polynomial.coe_evalRingHom,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one] at hmap
  rw [← inv_one_sub_add_one_sq_mul_X_eq_map z, ← inv_one_sub_neg_add_one_sq_mul_X_eq_map z]
    at hmap
  have hscale := congrArg (PowerSeries.C (16 * z ^ 2)⁻¹ * ·) hmap
  have hL : PowerSeries.C (16 * z ^ 2)⁻¹ * (PowerSeries.C 16 * PowerSeries.C z ^ 2) = 1 := by
    simp only [← map_pow, ← map_mul, inv_mul_cancel₀ h16z2, map_one]
  rw [← mul_assoc, hL, one_mul] at hscale
  have hR1 : PowerSeries.C (16 * z ^ 2)⁻¹ * (PowerSeries.C z - PowerSeries.C 1) ^ 4 =
      PowerSeries.C ((z - 1) ^ 4 / (16 * z ^ 2)) := by
    simp only [← map_sub, ← map_pow, ← map_mul, div_eq_inv_mul]
  have hR2 : PowerSeries.C (16 * z ^ 2)⁻¹ * (PowerSeries.C z ^ 2 - PowerSeries.C 1) ^ 2 =
      PowerSeries.C ((z ^ 2 - 1) ^ 2 / (16 * z ^ 2)) := by
    simp only [← map_sub, ← map_pow, ← map_mul, div_eq_inv_mul]
  have hR3 : PowerSeries.C (16 * z ^ 2)⁻¹ *
      (PowerSeries.C 4 * PowerSeries.C z * (PowerSeries.C z + PowerSeries.C 1) ^ 2) =
      PowerSeries.C ((z + 1) ^ 2 / (4 * z)) := by
    simp only [← map_add, ← map_pow, ← map_mul]
    congr 1
    rw [show (16 : K) = 4 * 4 by norm_num]; field_simp [h4, hz]
  rw [hscale, mul_add, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, hR1, hR2, hR3]

/-- Closed rational evaluation formula for `p_n(z)` over a field `K` (`2 ≠ 0`, `z ≠ 0`). -/
theorem eval_pPoly_eq_div {K : Type*} [Field K] [NeZero (2 : K)] {z : K} (hz : z ≠ 0) (n : ℕ) :
    (pPoly K n).eval z =
      ((z - 1) ^ (2 * n + 4) - (z ^ 2 - (4 * n + 6 : K) * z + 1) * (z + 1) ^ (2 * n + 2)) /
        (16 * z ^ 2) := by
  have hev := congrArg (Polynomial.eval z) (sixteen_mul_X_sq_mul_pPoly K n)
  simp only [eval_mul, eval_ofNat, eval_pow, eval_X, eval_sub, eval_add, eval_one, eval_C,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hev
  rw [eq_div_iff (sixteen_mul_sq_ne_zero hz), mul_comm]; exact hev

/-- Alternative closed rational evaluation formula for `p_n(z)` over a field `K`
(`2 ≠ 0`, `z ≠ 0`). -/
theorem eval_pPoly_eq_div_sub {K : Type*} [Field K] [NeZero (2 : K)] {z : K} (hz : z ≠ 0)
    (n : ℕ) :
    (pPoly K n).eval z =
      ((z - 1) ^ (2 * n + 4) - (z + 1) ^ (2 * n + 4) +
          4 * (n + 2 : K) * z * (z + 1) ^ (2 * n + 2)) / (16 * z ^ 2) := by
  rw [eval_pPoly_eq_div hz n,
    show (z + 1) ^ (2 * n + 4) = (z + 1) ^ 2 * (z + 1) ^ (2 * n + 2) by
      rw [show 2 * n + 4 = 2 + (2 * n + 2) by omega, pow_add]]
  ring

end ClosedFormula

/-! ### Proposition 2.3: Explicit Binomial Coefficient Formulas -/
section ExplicitCoefficients

private lemma coeff_X_add_one_pow_int (m r : ℕ) :
    ((X + 1 : ℤ[X]) ^ m).coeff r = (m.choose r : ℤ) := by
  rw [add_pow]; simp only [one_pow, mul_one, finsetSum_coeff]
  rw [Finset.sum_eq_single r]
  · by_cases hr : r ≤ m
    · rw [mul_comm, coeff_natCast_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp hr), Nat.cast_zero, mul_zero, coeff_zero,
        Nat.cast_zero]
  · intro i _ hir
    rw [mul_comm, coeff_natCast_mul, coeff_X_pow, ite_eq_right hir.symm, mul_zero]
  · intro hr
    rw [Nat.choose_eq_zero_of_lt (not_le.mp fun h ↦
      hr (Finset.mem_range.mpr (Nat.lt_succ_of_le h))), Nat.cast_zero, mul_zero, coeff_zero]

private lemma coeff_X_sub_one_pow_int (m r : ℕ) :
    ((X - 1 : ℤ[X]) ^ m).coeff r = (-1 : ℤ) ^ (m - r) * (m.choose r : ℤ) := by
  rw [show (X - 1 : ℤ[X]) = X + C (-1) by simp [sub_eq_add_neg], add_pow]
  simp only [finsetSum_coeff]
  rw [Finset.sum_eq_single r]
  · by_cases hr : r ≤ m
    · rw [mul_assoc, ← C_pow, ← C_eq_natCast, ← C_mul, mul_comm (X ^ r),
        coeff_C_mul_X_pow, ite_eq_left rfl, mul_comm]
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp hr), Nat.cast_zero, mul_zero, coeff_zero,
        Nat.cast_zero, mul_zero]
  · intro i _ hir
    rw [mul_assoc, ← C_pow, ← C_eq_natCast, ← C_mul, mul_comm (X ^ i),
      coeff_C_mul_X_pow, ite_eq_right hir.symm]
  · intro hr
    rw [Nat.choose_eq_zero_of_lt (not_le.mp fun h ↦
      hr (Finset.mem_range.mpr (Nat.lt_succ_of_le h))), Nat.cast_zero, mul_zero, coeff_zero]

private lemma sixteen_mul_coeff_pPoly_int (n k : ℕ) :
    16 * (pPoly ℤ n).coeff k =
      ((-1 : ℤ) ^ (2 * n + 4 - (k + 2)) - 1) * ((2 * n + 4).choose (k + 2) : ℤ) +
        (4 * n + 8 : ℤ) * ((2 * n + 2).choose (k + 1) : ℤ) := by
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff (k + 2)) (sixteen_mul_X_sq_mul_pPoly_eq ℤ n)
  rw [mul_assoc, coeff_ofNat_mul, coeff_X_pow_mul, coeff_add, coeff_sub,
    coeff_X_sub_one_pow_int, coeff_X_add_one_pow_int, mul_assoc, coeff_C_mul, coeff_X_mul,
    coeff_X_add_one_pow_int] at hc
  rw [hc, show ((4 * n + 8 : ℕ) : ℤ) = (4 * n + 8 : ℤ) by push_cast; ring]; ring

/-- Cleared integer formula for even-index coefficients of `p_n(z)`:
`4 * a_{2j}^{(n)} = (n + 2) * choose (2n + 2) (2j + 1)` for `j ≤ n`. -/
theorem four_mul_coeff_two_mul_pPoly {n j : ℕ} (hj : j ≤ n) :
    4 * (pPoly ℤ n).coeff (2 * j) = (n + 2 : ℤ) * ((2 * n + 2).choose (2 * j + 1) : ℤ) := by
  have hc := sixteen_mul_coeff_pPoly_int n (2 * j)
  have heven : Even (2 * n + 4 - (2 * j + 2)) := ⟨n + 1 - j, by omega⟩
  rw [heven.neg_one_pow, sub_self, zero_mul, zero_add] at hc
  exact mul_left_cancel₀ (by norm_num) (by linear_combination hc :
    4 * (4 * (pPoly ℤ n).coeff (2 * j)) =
      4 * ((n + 2 : ℤ) * ((2 * n + 2).choose (2 * j + 1) : ℤ)))

/-- Even-index coefficient formula (Proposition 2.3):
`a_{2j}^{(n)} = ((n + 2) / 4) * choose (2n + 2) (2j + 1)` over `ℚ` for `j ≤ n`. -/
theorem coeff_two_mul_pPoly_rat {n j : ℕ} (hj : j ≤ n) :
    (pPoly ℚ n).coeff (2 * j) = ((n + 2 : ℚ) / 4) * ((2 * n + 2).choose (2 * j + 1) : ℚ) := by
  rw [← pPoly_map (Int.castRingHom ℚ) n, coeff_map, eq_intCast]
  have hc : (4 : ℚ) * ((pPoly ℤ n).coeff (2 * j) : ℚ) =
      (n + 2 : ℚ) * ((2 * n + 2).choose (2 * j + 1) : ℚ) := by
    exact_mod_cast four_mul_coeff_two_mul_pPoly hj
  linarith

/-- Intermediate odd-index coefficient identity:
`8 * a_{2j+1}^{(n)} = -choose (2n + 4) (2j + 3) + (2n + 4) * choose (2n + 2) (2j + 2)`. -/
theorem eight_mul_coeff_two_mul_add_one_pPoly {n j : ℕ} (hj : j < n) :
    8 * (pPoly ℤ n).coeff (2 * j + 1) =
      -((2 * n + 4).choose (2 * j + 3) : ℤ) +
        (2 * n + 4 : ℤ) * ((2 * n + 2).choose (2 * j + 2) : ℤ) := by
  have hc := sixteen_mul_coeff_pPoly_int n (2 * j + 1)
  have hodd : Odd (2 * n + 4 - (2 * j + 1 + 2)) := ⟨n - j, by omega⟩
  rw [hodd.neg_one_pow] at hc
  exact mul_left_cancel₀ (by norm_num) (by linear_combination hc :
    2 * (8 * (pPoly ℤ n).coeff (2 * j + 1)) =
      2 * (-((2 * n + 4).choose (2 * j + 3) : ℤ) +
        (2 * n + 4 : ℤ) * ((2 * n + 2).choose (2 * j + 2) : ℤ)))

/-- Cleared integer formula for odd-index coefficients of `p_n(z)`:
`2 * (2j + 3) * a_{2j+1}^{(n)} = (n + 2) * (n - j) * choose (2n + 2) (2j + 1)` for `j < n`. -/
theorem two_mul_coeff_two_mul_add_one_pPoly {n j : ℕ} (hj : j < n) :
    2 * (2 * j + 3 : ℤ) * (pPoly ℤ n).coeff (2 * j + 1) =
      (n + 2 : ℤ) * (n - j : ℤ) * ((2 * n + 2).choose (2 * j + 1) : ℤ) := by
  have hc := eight_mul_coeff_two_mul_add_one_pPoly hj
  have hbin1_nat : (j + 1) * (2 * j + 3) * (2 * n + 4).choose (2 * j + 3) =
      (n + 2) * (2 * n + 3) * (2 * n + 2).choose (2 * j + 1) := by
    have ha := Nat.add_one_mul_choose_eq (2 * n + 3) (2 * j + 2)
    have hb := Nat.add_one_mul_choose_eq (2 * n + 2) (2 * j + 1)
    have h2 : 2 * ((j + 1) * (2 * j + 3) * (2 * n + 4).choose (2 * j + 3)) =
        2 * ((n + 2) * (2 * n + 3) * (2 * n + 2).choose (2 * j + 1)) := by
      calc 2 * ((j + 1) * (2 * j + 3) * (2 * n + 4).choose (2 * j + 3))
          = (2 * j + 2) * ((2 * n + 3 + 1).choose (2 * j + 2 + 1) * (2 * j + 2 + 1)) := by ring
        _ = (2 * n + 4) * ((2 * n + 2 + 1).choose (2 * j + 1 + 1) * (2 * j + 1 + 1)) := by
            rw [← ha]; ring
        _ = 2 * ((n + 2) * (2 * n + 3) * (2 * n + 2).choose (2 * j + 1)) := by rw [← hb]; ring
    omega
  have hbin2_nat : (j + 1) * (2 * n + 4) * (2 * n + 2).choose (2 * j + 2) =
      (n + 2) * (2 * n - 2 * j + 1) * (2 * n + 2).choose (2 * j + 1) := by
    have hc_r := Nat.choose_succ_right_eq (2 * n + 2) (2 * j + 1)
    rw [show 2 * n + 2 - (2 * j + 1) = 2 * n - 2 * j + 1 by omega] at hc_r
    calc (j + 1) * (2 * n + 4) * (2 * n + 2).choose (2 * j + 2)
        = (n + 2) * ((2 * n + 2).choose (2 * j + 1 + 1) * (2 * j + 1 + 1)) := by ring
      _ = (n + 2) * (2 * n - 2 * j + 1) * (2 * n + 2).choose (2 * j + 1) := by rw [hc_r]; ring
  have hbin1 : ((j : ℤ) + 1) * (2 * (j : ℤ) + 3) * ((2 * n + 4).choose (2 * j + 3) : ℤ) =
      ((n : ℤ) + 2) * (2 * (n : ℤ) + 3) * ((2 * n + 2).choose (2 * j + 1) : ℤ) := by
    exact_mod_cast hbin1_nat
  have hbin2 : ((j : ℤ) + 1) * (2 * (n : ℤ) + 4) * ((2 * n + 2).choose (2 * j + 2) : ℤ) =
      ((n : ℤ) + 2) * (2 * (n : ℤ) - 2 * (j : ℤ) + 1) * ((2 * n + 2).choose (2 * j + 1) : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) hbin2_nat
    push_cast [Nat.cast_sub (by omega : 2 * j ≤ 2 * n)] at h
    simpa [add_assoc] using h
  have hmul :
      4 * ((j : ℤ) + 1) * (2 * (2 * (j : ℤ) + 3) * (pPoly ℤ n).coeff (2 * j + 1)) =
        4 * ((j : ℤ) + 1) *
          (((n : ℤ) + 2) * ((n : ℤ) - (j : ℤ)) * ((2 * n + 2).choose (2 * j + 1) : ℤ)) := by
    calc 4 * ((j : ℤ) + 1) * (2 * (2 * (j : ℤ) + 3) * (pPoly ℤ n).coeff (2 * j + 1))
        = ((j : ℤ) + 1) * (2 * (j : ℤ) + 3) * (8 * (pPoly ℤ n).coeff (2 * j + 1)) := by ring
      _ = -(((j : ℤ) + 1) * (2 * (j : ℤ) + 3) * ((2 * n + 4).choose (2 * j + 3) : ℤ)) +
            (2 * (j : ℤ) + 3) *
              (((j : ℤ) + 1) * (2 * (n : ℤ) + 4) * ((2 * n + 2).choose (2 * j + 2) : ℤ)) := by
            rw [hc]; ring
      _ = 4 * ((j : ℤ) + 1) *
            (((n : ℤ) + 2) * ((n : ℤ) - (j : ℤ)) * ((2 * n + 2).choose (2 * j + 1) : ℤ)) := by
            rw [hbin1, hbin2]; ring
  exact mul_left_cancel₀ (by omega : (4 * ((j : ℤ) + 1) : ℤ) ≠ 0) hmul

/-- Odd-index coefficient formula (Proposition 2.3):
`a_{2j+1}^{(n)} = ((n + 2)(n - j) / (2(2j + 3))) * choose (2n + 2) (2j + 1)` over `ℚ` for
`j < n`. -/
theorem coeff_two_mul_add_one_pPoly_rat {n j : ℕ} (hj : j < n) :
    (pPoly ℚ n).coeff (2 * j + 1) =
      (((n + 2 : ℚ) * (n - j : ℚ)) / (2 * (2 * j + 3 : ℚ))) *
        ((2 * n + 2).choose (2 * j + 1) : ℚ) := by
  rw [← pPoly_map (Int.castRingHom ℚ) n, coeff_map, eq_intCast]
  have hc : (2 * (2 * (j : ℚ) + 3)) * ((pPoly ℤ n).coeff (2 * j + 1) : ℚ) =
      (n + 2 : ℚ) * (n - j : ℚ) * ((2 * n + 2).choose (2 * j + 1) : ℚ) := by
    exact_mod_cast two_mul_coeff_two_mul_add_one_pPoly hj
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity : (2 * (2 * (j : ℚ) + 3)) ≠ 0),
    mul_comm _ (2 * (2 * (j : ℚ) + 3))]
  exact hc

/-- Constant coefficient of `pPoly R n`: `(pPoly R n).coeff 0 = (n + 1)(n + 2) / 2`. -/
theorem coeff_zero_pPoly (R : Type*) [CommRing R] (n : ℕ) :
    (pPoly R n).coeff 0 = (((n + 1) * (n + 2) / 2 : ℕ) : R) := by
  have h := congrArg (fun p : R[X] ↦ p.coeff (2 * n)) (reflect_two_mul_pPoly R n)
  rwa [Polynomial.coeff_reflect_self, coeff_two_mul_pPoly] at h

/-- Palindromic endpoint equality `(pPoly R n).coeff 0 = (pPoly R n).coeff (2 * n)`. -/
theorem coeff_zero_pPoly_eq_coeff_two_mul (R : Type*) [CommRing R] (n : ℕ) :
    (pPoly R n).coeff 0 = (pPoly R n).coeff (2 * n) := by
  rw [coeff_zero_pPoly, coeff_two_mul_pPoly]

end ExplicitCoefficients

/-! ### Proposition 2.4: Quadratic Identity and Turán Inequality -/
section QuadraticAndTuran

private lemma sixteen_mul_X_sq_mul_pPoly_comp_neg (R : Type*) [CommRing R] (n : ℕ) :
    16 * X ^ 2 * (pPoly R n).comp (-X) =
      (X + 1) ^ (2 * n + 4) - (X - 1) ^ (2 * n + 4) -
        Polynomial.C ((4 * n + 8 : ℕ) : R) * X * (X - 1) ^ (2 * n + 2) := by
  have hcomp := congrArg (fun p : R[X] ↦ p.comp (-X)) (sixteen_mul_X_sq_mul_pPoly_eq R n)
  simp only [mul_comp, ofNat_comp, pow_comp, X_comp, sub_comp, add_comp, one_comp, C_comp] at hcomp
  rw [show (-X : R[X]) ^ 2 = X ^ 2 by ring,
    show (-X - 1 : R[X]) ^ (2 * n + 4) = (X + 1 : R[X]) ^ (2 * n + 4) by
      rw [show (-X - 1 : R[X]) = -(X + 1) by ring, show 2 * n + 4 = 2 * (n + 2) by omega,
        pow_mul, neg_sq, ← pow_mul],
    show (-X + 1 : R[X]) ^ (2 * n + 4) = (X - 1 : R[X]) ^ (2 * n + 4) by
      rw [show (-X + 1 : R[X]) = -(X - 1) by ring, show 2 * n + 4 = 2 * (n + 2) by omega,
        pow_mul, neg_sq, ← pow_mul],
    show (-X + 1 : R[X]) ^ (2 * n + 2) = (X - 1 : R[X]) ^ (2 * n + 2) by
      rw [show (-X + 1 : R[X]) = -(X - 1) by ring, show 2 * n + 2 = 2 * (n + 1) by omega,
        pow_mul, neg_sq, ← pow_mul]] at hcomp
  simpa [mul_neg, neg_mul, sub_eq_add_neg, add_assoc] using hcomp

private lemma pPoly_sq_sub_mul_succ_int (n : ℕ) :
    pPoly ℤ (n + 1) ^ 2 - pPoly ℤ n * pPoly ℤ (n + 2) =
      (X + 1) ^ (2 * (n + 1)) * (pPoly ℤ (n + 1)).comp (-X) := by
  have h0 := sixteen_mul_X_sq_mul_pPoly_eq ℤ n
  have h1 := sixteen_mul_X_sq_mul_pPoly_eq ℤ (n + 1)
  have h2 := sixteen_mul_X_sq_mul_pPoly_eq ℤ (n + 2)
  have hneg := sixteen_mul_X_sq_mul_pPoly_comp_neg ℤ (n + 1)
  set a : ℤ[X] := (X - 1) ^ (2 * n + 2)
  set b : ℤ[X] := (X + 1) ^ (2 * n + 2)
  set u : ℤ[X] := (X - 1) ^ 2
  set v : ℤ[X] := (X + 1) ^ 2
  have h16 : (16 * X ^ 2 : ℤ[X]) = (v - u) ^ 2 := by dsimp [u, v]; ring
  have h4X : (4 * X : ℤ[X]) = v - u := by dsimp [u, v]; ring
  have hlin (m : ℕ) : Polynomial.C ((4 * m + 8 : ℕ) : ℤ) * X =
      Polynomial.C ((m + 2 : ℕ) : ℤ) * (v - u) := by
    rw [show ((4 * m + 8 : ℕ) : ℤ) = 4 * ((m + 2 : ℕ) : ℤ) by push_cast; ring, map_mul, map_ofNat]
    linear_combination Polynomial.C ((m + 2 : ℕ) : ℤ) * h4X
  rw [show (X - 1 : ℤ[X]) ^ (2 * n + 4) = u * a by
        rw [show 2 * n + 4 = 2 + (2 * n + 2) by omega, pow_add],
      show (X + 1 : ℤ[X]) ^ (2 * n + 4) = v * b by
        rw [show 2 * n + 4 = 2 + (2 * n + 2) by omega, pow_add], hlin n] at h0
  rw [show (X - 1 : ℤ[X]) ^ (2 * (n + 1) + 4) = u ^ 2 * a by
        rw [show 2 * (n + 1) + 4 = 2 * 2 + (2 * n + 2) by omega, pow_add, pow_mul],
      show (X + 1 : ℤ[X]) ^ (2 * (n + 1) + 4) = v ^ 2 * b by
        rw [show 2 * (n + 1) + 4 = 2 * 2 + (2 * n + 2) by omega, pow_add, pow_mul],
      show (X + 1 : ℤ[X]) ^ (2 * (n + 1) + 2) = v * b by
        rw [show 2 * (n + 1) + 2 = 2 + (2 * n + 2) by omega, pow_add], hlin (n + 1)] at h1
  rw [show (X - 1 : ℤ[X]) ^ (2 * (n + 2) + 4) = u ^ 3 * a by
        rw [show 2 * (n + 2) + 4 = 2 * 3 + (2 * n + 2) by omega, pow_add, pow_mul],
      show (X + 1 : ℤ[X]) ^ (2 * (n + 2) + 4) = v ^ 3 * b by
        rw [show 2 * (n + 2) + 4 = 2 * 3 + (2 * n + 2) by omega, pow_add, pow_mul],
      show (X + 1 : ℤ[X]) ^ (2 * (n + 2) + 2) = v ^ 2 * b by
        rw [show 2 * (n + 2) + 2 = 2 * 2 + (2 * n + 2) by omega, pow_add, pow_mul],
      hlin (n + 2)] at h2
  rw [show (X + 1 : ℤ[X]) ^ (2 * (n + 1) + 4) = v ^ 2 * b by
        rw [show 2 * (n + 1) + 4 = 2 * 2 + (2 * n + 2) by omega, pow_add, pow_mul],
      show (X - 1 : ℤ[X]) ^ (2 * (n + 1) + 4) = u ^ 2 * a by
        rw [show 2 * (n + 1) + 4 = 2 * 2 + (2 * n + 2) by omega, pow_add, pow_mul],
      show (X - 1 : ℤ[X]) ^ (2 * (n + 1) + 2) = u * a by
        rw [show 2 * (n + 1) + 2 = 2 + (2 * n + 2) by omega, pow_add], hlin (n + 1)] at hneg
  have hmul :
      (16 * X ^ 2 : ℤ[X]) ^ 2 * (pPoly ℤ (n + 1) ^ 2 - pPoly ℤ n * pPoly ℤ (n + 2)) =
        (16 * X ^ 2 : ℤ[X]) ^ 2 * ((X + 1) ^ (2 * (n + 1)) * (pPoly ℤ (n + 1)).comp (-X)) := by
    calc _ = (16 * X ^ 2 * pPoly ℤ (n + 1)) ^ 2 -
            (16 * X ^ 2 * pPoly ℤ n) * (16 * X ^ 2 * pPoly ℤ (n + 2)) := by ring
      _ = (v - u) ^ 2 * b *
            (v ^ 2 * b - u ^ 2 * a - Polynomial.C ((n + 3 : ℕ) : ℤ) * (v - u) * (u * a)) := by
            rw [h0, h1, h2, show ((n + 4 : ℕ) : ℤ) = ((n + 3 : ℕ) : ℤ) + 1 by push_cast; ring,
              show ((n + 2 : ℕ) : ℤ) = ((n + 3 : ℕ) : ℤ) - 1 by push_cast; ring]
            simp only [map_add, map_sub, map_one]; ring
      _ = (16 * X ^ 2 : ℤ[X]) ^ 2 * ((X + 1) ^ (2 * (n + 1)) * (pPoly ℤ (n + 1)).comp (-X)) := by
            rw [← h16, ← hneg]; change _ = (16 * X ^ 2 : ℤ[X]) ^ 2 * (b * _); ring
  exact mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (by norm_num) (pow_ne_zero 2 X_ne_zero))) hmul

/-- Quadratic identity (Proposition 2.4): for all `n ≥ 1`,
`p_n(z)^2 - p_{n-1}(z) p_{n+1}(z) = (z + 1)^{2n} p_n(-z)`. -/
theorem pPoly_sq_sub_mul_succ (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    pPoly R n ^ 2 - pPoly R (n - 1) * pPoly R (n + 1) =
      (X + 1) ^ (2 * n) * (pPoly R n).comp (-X) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by omega]
  have hint := congrArg (Polynomial.map (Int.castRingHom R)) (pPoly_sq_sub_mul_succ_int m)
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, pPoly_map, Polynomial.map_comp, Polynomial.map_neg]
    at hint
  exact hint

/-- Strict positivity of `p_n(z)` for all `n : ℕ` and all `z : ℝ`. -/
theorem pPoly_eval_pos_real (n : ℕ) (z : ℝ) : 0 < (pPoly ℝ n).eval z := by
  by_cases hz : z = 1
  · subst hz; rw [eval_one_pPoly]; positivity
  · rw [pPoly, eval_finsetSum, Finset.sum_range_succ']
    refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ ↦ ?_) ?_
    · simp only [eval_mul, eval_C, eval_pow, eval_add, eval_sub, eval_X, eval_one]
      rw [pow_mul, pow_mul]; positivity
    · simp only [zero_add, Nat.cast_one, mul_zero, pow_zero, mul_one, Nat.sub_zero, eval_mul,
        eval_C, eval_pow, eval_sub, eval_X, eval_one, one_mul]
      rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hz)) n

/-- Turán's inequality (Proposition 2.4): for all `n ≥ 1` and all real `z ≠ -1`,
`p_n(z)^2 - p_{n-1}(z) p_{n+1}(z) > 0`. -/
theorem pPoly_turan_pos_real {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : z ≠ -1) :
    0 < (pPoly ℝ n).eval z ^ 2 - (pPoly ℝ (n - 1)).eval z * (pPoly ℝ (n + 1)).eval z := by
  have h := congrArg (Polynomial.eval z) (pPoly_sq_sub_mul_succ ℝ hn)
  simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_X, eval_one, eval_comp, eval_neg] at h
  rw [h, pow_mul]
  exact mul_pos (pow_pos (sq_pos_of_ne_zero (fun h0 ↦ hz (eq_neg_iff_add_eq_zero.mpr h0))) n)
    (pPoly_eval_pos_real n (-z))

/-- Vanishing of Turán's difference at `z = -1` for all `n ≥ 1`. -/
theorem pPoly_turan_eq_zero_at_neg_one {n : ℕ} (hn : 1 ≤ n) :
    (pPoly ℝ n).eval (-1) ^ 2 - (pPoly ℝ (n - 1)).eval (-1) * (pPoly ℝ (n + 1)).eval (-1) = 0 := by
  have h := congrArg (Polynomial.eval (-1)) (pPoly_sq_sub_mul_succ ℝ hn)
  simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_X, eval_one] at h
  rw [h, neg_add_cancel, zero_pow (by omega), zero_mul]

end QuadraticAndTuran

end Papers.arxiv_2607_16940
