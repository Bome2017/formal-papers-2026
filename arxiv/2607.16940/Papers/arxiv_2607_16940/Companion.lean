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

public import Papers.arxiv_2607_16940.Basic

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Companion Chebyshev-like Polynomial Sequence `q_n(z)`

Formalization of Section 4 of Karl Dilcher, Seon-Hong Kim, and Kenneth B. Stolarsky,
*"Properties of two Chebyshev-like polynomial sequences"* (`arXiv:2607.16940v1`), introducing the
companion reciprocal polynomial sequence `q_n(z)` obtained by replacing Chebyshev polynomials of
the second kind `U_k` with Chebyshev polynomials of the first kind `T_k`, together with its
rational generating function, linear relations with `p_n(z)`, Table 2 expansions, reciprocity and
boundary evaluations, linear recurrences, and explicit binomial coefficient formulas.

## Main declarations

* Definition and generating functions (Section 4, equations (4.1), (4.2)):
  `Papers.arxiv_2607_16940.qPoly`, `Papers.arxiv_2607_16940.qPoly_def`,
  `Papers.arxiv_2607_16940.qPoly_zero`, `Papers.arxiv_2607_16940.qPoly_map`,
  `Papers.arxiv_2607_16940.qPoly_eq_div_sum`,
  `Papers.arxiv_2607_16940.one_sub_mul_fGenSeries_mul_fGenSeriesNeg_eq_chebyshevT`,
  `Papers.arxiv_2607_16940.one_sub_mul_fGenSeries_sq_mul_fGenSeriesNeg`,
  `Papers.arxiv_2607_16940.one_sub_mul_mk_pPoly`, `Papers.arxiv_2607_16940.denom_mul_mk_qPoly`,
  `Papers.arxiv_2607_16940.mul_inv_sq_mul_inv_eq_mk_qPoly`,
  `Papers.arxiv_2607_16940.mul_inv_denom_eq_mk_qPoly`.
* Linear relations with `p_n(z)` and Table 2 (Proposition 4.1, equations (4.3), (4.3a)):
  `Papers.arxiv_2607_16940.qPoly_succ_eq_pPoly_sub`, `Papers.arxiv_2607_16940.qPoly_eq_pPoly_sub`,
  `Papers.arxiv_2607_16940.qPoly_succ_add_two_mul_X_mul_pPoly`,
  `Papers.arxiv_2607_16940.qPoly_add_two_mul_X_mul_pPoly`, and `Papers.arxiv_2607_16940.qPoly_one`
  through `Papers.arxiv_2607_16940.qPoly_five`.
* Degree, reciprocity, evaluations, and recurrences (Corollary 4.2):
  `Papers.arxiv_2607_16940.natDegree_qPoly_le`, `Papers.arxiv_2607_16940.coeff_two_mul_qPoly`,
  `Papers.arxiv_2607_16940.isReciprocalAt_qPoly`, `Papers.arxiv_2607_16940.reflect_two_mul_qPoly`,
  `Papers.arxiv_2607_16940.coeff_zero_qPoly`,
  `Papers.arxiv_2607_16940.coeff_zero_qPoly_eq_coeff_two_mul`,
  `Papers.arxiv_2607_16940.natDegree_qPoly`, `Papers.arxiv_2607_16940.leadingCoeff_qPoly`,
  `Papers.arxiv_2607_16940.qPoly_ne_zero`, `Papers.arxiv_2607_16940.isSelfReciprocal_qPoly`,
  `Papers.arxiv_2607_16940.isSelfReciprocal_qPoly_int`,
  `Papers.arxiv_2607_16940.isSelfReciprocal_qPoly_rat`,
  `Papers.arxiv_2607_16940.pow_mul_eval_inv_qPoly`, `Papers.arxiv_2607_16940.eval_neg_one_qPoly`,
  `Papers.arxiv_2607_16940.eval_zero_qPoly`, `Papers.arxiv_2607_16940.eval_one_qPoly`,
  `Papers.arxiv_2607_16940.sum_coeff_qPoly`, `Papers.arxiv_2607_16940.qPoly_succ_rec`,
  `Papers.arxiv_2607_16940.qPoly_two_term_rec`, `Papers.arxiv_2607_16940.qPoly_three_term_rec`.
* Explicit binomial coefficient formulas (Proposition 4.3, equations (4.6)–(4.9)):
  `Papers.arxiv_2607_16940.qPoly_eq_sum_coeff`, `Papers.arxiv_2607_16940.coeff_qPoly_succ_eq`,
  `Papers.arxiv_2607_16940.coeff_qPoly_eq`, `Papers.arxiv_2607_16940.coeff_add_two_qPoly_succ`,
  `Papers.arxiv_2607_16940.mul_coeff_two_mul_qPoly`,
  `Papers.arxiv_2607_16940.coeff_two_mul_qPoly_rat`,
  `Papers.arxiv_2607_16940.two_mul_coeff_two_mul_add_one_qPoly`,
  `Papers.arxiv_2607_16940.coeff_two_mul_add_one_qPoly_rat`.

## Source correspondence

* `chebyshev-like8.tex`:
  * Section 4: equation (4.1), Table 2, equation (4.2), Proposition 4.1 (equations (4.3), (4.3a)),
    Corollary 4.2, non-homogeneous and homogeneous recurrences, equation (4.6), Proposition 4.3
    (equations (4.7)–(4.9)).
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2607_16940

open Polynomial

/-! ### Definition and Generating Functions of `q_n(z)` -/
section DefinitionAndGeneratingSeries

/-- The companion Chebyshev-like reciprocal polynomial `q_n(z)` defined via the homogenized
Chebyshev first-kind sum
`q_n(z) = ∑_{k=0}^n (z + 1)^{2(n-k)} ∑_{i=0}^k [x^i] T_k(x) (z^2 + 1)^i (z^2 - 1)^{k-i}`. -/
noncomputable def qPoly (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    (X + 1) ^ (2 * (n - k)) *
      ∑ i ∈ Finset.range (k + 1),
        Polynomial.C ((Polynomial.Chebyshev.T R k).coeff i) *
          (X ^ 2 + 1) ^ i * (X ^ 2 - 1) ^ (k - i)

/-- Definitional expansion of `Papers.arxiv_2607_16940.qPoly`. -/
theorem qPoly_def (R : Type*) [CommRing R] (n : ℕ) :
    qPoly R n =
      ∑ k ∈ Finset.range (n + 1),
        (X + 1) ^ (2 * (n - k)) *
          ∑ i ∈ Finset.range (k + 1),
            Polynomial.C ((Polynomial.Chebyshev.T R k).coeff i) *
              (X ^ 2 + 1) ^ i * (X ^ 2 - 1) ^ (k - i) := rfl

/-- Base case `n = 0`: `qPoly R 0 = 1`. -/
@[simp, grind =]
theorem qPoly_zero (R : Type*) [CommRing R] : qPoly R 0 = 1 := by
  simp [qPoly_def]

/-- `qPoly` commutes with coefficient mapping along any commutative ring homomorphism. -/
theorem qPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (qPoly R n).map f = qPoly S n := by
  simp only [qPoly_def, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Polynomial.coeff_map, Polynomial.Chebyshev.map_T]

private lemma sq_sub_one_ne_zero {K : Type*} [Field K] {z : K} (hz1 : z ≠ 1) (hzn1 : z ≠ -1) :
    z ^ 2 - 1 ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp (by linear_combination h : (z - 1) * (z + 1) = 0) with h1 | h2
  · exact hz1 (sub_eq_zero.mp h1)
  · exact hzn1 (eq_neg_iff_add_eq_zero.mpr h2)

private lemma natDegree_chebyshevT_le (R : Type*) [CommRing R] (n : ℕ) :
    (Polynomial.Chebyshev.T R n).natDegree ≤ n := by
  have h2X : (2 * X : R[X]).natDegree ≤ 1 := by
    rw [mul_comm, ← C_ofNat]; exact (natDegree_mul_C_le _ _).trans natDegree_X_le
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using natDegree_X_le
  | more k ih0 ih1 =>
    have hrec : Polynomial.Chebyshev.T R (k + 2 : ℕ) =
        2 * X * Polynomial.Chebyshev.T R (k + 1 : ℕ) - Polynomial.Chebyshev.T R (k : ℕ) := by
      have h := Polynomial.Chebyshev.T_add_two R (k : ℤ); norm_cast at h ⊢
    rw [hrec]
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans ((add_le_add h2X ih1).trans (by omega))) (ih0.trans (by omega)))

/-- Divided evaluation formula
`q_n(z) = (z + 1)^{2n} ∑_{k=0}^n ((z^2 - 1)/(z + 1)^2)^k T_k((z^2 + 1)/(z^2 - 1))`
over any field `K` for `z ≠ 1` and `z ≠ -1`. -/
theorem qPoly_eq_div_sum {K : Type*} [Field K] {z : K}
    (hz1 : z ≠ 1) (hzn1 : z ≠ -1) (n : ℕ) :
    (qPoly K n).eval z =
      (z + 1) ^ (2 * n) *
        ∑ k ∈ Finset.range (n + 1),
          ((z ^ 2 - 1) / (z + 1) ^ 2) ^ k *
            (Polynomial.Chebyshev.T K k).eval ((z ^ 2 + 1) / (z ^ 2 - 1)) := by
  have hz2 := sq_sub_one_ne_zero hz1 hzn1
  have hzadd : z + 1 ≠ 0 := fun h ↦ hzn1 (eq_neg_iff_add_eq_zero.mpr h)
  rw [qPoly_def, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hdeg : (Polynomial.Chebyshev.T K k).natDegree < k + 1 :=
    Nat.lt_succ_of_le (natDegree_chebyshevT_le K k)
  simp only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one]
  have hinner :
      ∑ i ∈ Finset.range (k + 1),
          (Polynomial.Chebyshev.T K k).coeff i * (z ^ 2 + 1) ^ i * (z ^ 2 - 1) ^ (k - i) =
        (z ^ 2 - 1) ^ k * (Polynomial.Chebyshev.T K k).eval ((z ^ 2 + 1) / (z ^ 2 - 1)) := by
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [div_pow]; field_simp [hz2]
    rw [mul_assoc, ← pow_add, show k - i + i = k by omega]
  rw [hinner, div_pow, ← pow_mul]
  field_simp [hzadd]
  rw [mul_right_comm ((z + 1) ^ (2 * (n - k))), ← pow_add,
    show 2 * (n - k) + 2 * k = 2 * n by omega, mul_comm]

private noncomputable def homogChebT (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (n + 1),
    Polynomial.C ((Polynomial.Chebyshev.T R n).coeff i) * (X ^ 2 + 1) ^ i * (X ^ 2 - 1) ^ (n - i)

private lemma homogChebT_add_two (R : Type*) [CommRing R] (n : ℕ) :
    homogChebT R (n + 2) =
      2 * (X ^ 2 + 1 : R[X]) * homogChebT R (n + 1) - (X ^ 2 - 1 : R[X]) ^ 2 * homogChebT R n := by
  have hrec : Polynomial.Chebyshev.T R (n + 2 : ℕ) =
      2 * X * Polynomial.Chebyshev.T R (n + 1 : ℕ) - Polynomial.Chebyshev.T R (n : ℕ) := by
    have h := Polynomial.Chebyshev.T_add_two R (n : ℤ); norm_cast at h ⊢
  simp only [homogChebT]
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hrec, coeff_sub, map_sub, sub_mul, sub_mul],
    Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    have hc0 : (2 * X * Polynomial.Chebyshev.T R (n + 1 : ℕ)).coeff 0 = 0 := by
      rw [mul_assoc, coeff_ofNat_mul, coeff_X_mul_zero, mul_zero]
    rw [hc0, map_zero, zero_mul, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hc : (2 * X * Polynomial.Chebyshev.T R (n + 1 : ℕ)).coeff (i + 1) =
        2 * (Polynomial.Chebyshev.T R (n + 1 : ℕ)).coeff i := by
      rw [mul_assoc, coeff_ofNat_mul, coeff_X_mul]
    rw [hc, show n + 2 - (i + 1) = n + 1 - i by omega, map_mul, map_ofNat, pow_succ]; ring
  · rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hc1 : (Polynomial.Chebyshev.T R (n : ℕ)).coeff (n + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_chebyshevT_le R n).trans_lt (by omega))
    have hc2 : (Polynomial.Chebyshev.T R (n : ℕ)).coeff (n + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_chebyshevT_le R n).trans_lt (by omega))
    simp only [hc1, hc2, map_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n + 2 - i = (n - i) + 2 by omega, pow_add]; ring

/-- Polynomial-series connection between `(1 - (z^2 + 1) t) F(z, t) F(-z, t)` and homogenized
Chebyshev polynomials of the first kind `Polynomial.Chebyshev.T` in `PowerSeries (R[X])`. -/
theorem one_sub_mul_fGenSeries_mul_fGenSeriesNeg_eq_chebyshevT (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (X ^ 2 + 1 : R[X]) * PowerSeries.X) *
        (fGenSeries R * fGenSeriesNeg R) =
      PowerSeries.mk fun n ↦
        ∑ i ∈ Finset.range (n + 1),
          Polynomial.C ((Polynomial.Chebyshev.T R n).coeff i) *
            (X ^ 2 + 1) ^ i * (X ^ 2 - 1) ^ (n - i) := by
  set D : PowerSeries (R[X]) :=
    1 - PowerSeries.C (2 * (X ^ 2 + 1 : R[X])) * PowerSeries.X +
      PowerSeries.C ((X ^ 2 - 1 : R[X]) ^ 2) * PowerSeries.X ^ 2
  set H : PowerSeries (R[X]) := PowerSeries.mk (homogChebT R)
  have hD : D * H = 1 - PowerSeries.C (X ^ 2 + 1 : R[X]) * PowerSeries.X := by
    have hdist : D * H = H - PowerSeries.C (2 * (X ^ 2 + 1 : R[X])) * (PowerSeries.X * H) +
        PowerSeries.C ((X ^ 2 - 1 : R[X]) ^ 2) * (PowerSeries.X ^ 2 * H) := by dsimp [D]; ring
    refine PowerSeries.ext fun n ↦ ?_
    rcases n with _ | _ | k
    · rw [hdist, map_add, map_sub]; simp [H, homogChebT, pow_succ, mul_assoc]
    · rw [hdist, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      have hT1 : Polynomial.Chebyshev.T R (1 : ℕ) = X := by
        rw [Nat.cast_one, Polynomial.Chebyshev.T_one]
      have hc0 : (Polynomial.Chebyshev.T R (1 : ℕ)).coeff 0 = 0 := by rw [hT1, coeff_X_zero]
      have hc1 : (Polynomial.Chebyshev.T R (1 : ℕ)).coeff 1 = 1 := by rw [hT1, coeff_X_one]
      have hH0 : homogChebT R 0 = 1 := by simp [homogChebT]
      have hH1 : homogChebT R 1 = X ^ 2 + 1 := by
        rw [homogChebT, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1]; simp
      have h0 : PowerSeries.coeff 0 H = 1 := by simp [H, hH0]
      have h1 : PowerSeries.coeff (0 + 1) H = X ^ 2 + 1 := by simp [H, hH1]
      have hif : ¬ (2 ≤ 0 + 1) := by omega
      rw [h0, h1, ite_eq_right hif, mul_zero, map_sub, PowerSeries.coeff_one,
        ite_eq_right (by omega : 0 + 1 ≠ 0), PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X, ite_eq_left rfl, mul_one]
      ring
    · rw [hdist, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      have hif : 2 ≤ k + 1 + 1 := by omega
      rw [ite_eq_left hif, show k + 1 + 1 - 2 = k by omega]
      simp only [H, PowerSeries.coeff_mk, show k + 1 + 1 = k + 2 by omega, homogChebT_add_two,
        map_sub, PowerSeries.coeff_one, ite_eq_right (by omega : k + 2 ≠ 0),
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right (by omega : k + 2 ≠ 1),
        mul_zero]
      ring
  have hF := fGenSeries_mul_fGenSeriesNeg_denom_mul R
  change D * (fGenSeries R * fGenSeriesNeg R) = 1 at hF
  calc _ = (D * H) * (fGenSeries R * fGenSeriesNeg R) := by rw [hD]
    _ = H * (D * (fGenSeries R * fGenSeriesNeg R)) := by ring
    _ = H := by rw [hF, mul_one]

/-- Generating function identity `(1 - (z^2 + 1) t) F(z, t)^2 F(-z, t) = ∑ q_n(z) t^n` in
`PowerSeries (R[X])`. -/
theorem one_sub_mul_fGenSeries_sq_mul_fGenSeriesNeg (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (X ^ 2 + 1 : R[X]) * PowerSeries.X) *
        (fGenSeries R ^ 2 * fGenSeriesNeg R) =
      PowerSeries.mk (qPoly R) := by
  have hmul :
      (1 - PowerSeries.C (X ^ 2 + 1 : R[X]) * PowerSeries.X) *
          (fGenSeries R ^ 2 * fGenSeriesNeg R) =
        ((1 - PowerSeries.C (X ^ 2 + 1 : R[X]) * PowerSeries.X) *
          (fGenSeries R * fGenSeriesNeg R)) * fGenSeries R := by ring
  rw [hmul, one_sub_mul_fGenSeries_mul_fGenSeriesNeg_eq_chebyshevT]
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk, qPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [PowerSeries.coeff_mk, coeff_fGenSeries, mul_comm]

/-- Series relation `(1 - (z^2 + 1) t) ∑ p_n(z) t^n = ∑ q_n(z) t^n` in `PowerSeries (R[X])`. -/
theorem one_sub_mul_mk_pPoly (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (X ^ 2 + 1 : R[X]) * PowerSeries.X) * PowerSeries.mk (pPoly R) =
      PowerSeries.mk (qPoly R) := by
  rw [← fGenSeries_sq_mul_fGenSeriesNeg, one_sub_mul_fGenSeries_sq_mul_fGenSeriesNeg]

/-- Rational generating function denominator identity for `∑ q_n(z) t^n` in
`PowerSeries (R[X])`. -/
theorem denom_mul_mk_qPoly (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (3 * X ^ 2 + 2 * X + 3 : R[X]) * PowerSeries.X +
        PowerSeries.C ((3 * X ^ 2 - 2 * X + 3 : R[X]) * (X + 1) ^ 2) * PowerSeries.X ^ 2 -
        PowerSeries.C ((X - 1 : R[X]) ^ 2 * (X + 1) ^ 4) * PowerSeries.X ^ 3) *
        PowerSeries.mk (qPoly R) =
      1 - PowerSeries.C (X ^ 2 + 1 : R[X]) * PowerSeries.X := by
  rw [← one_sub_mul_mk_pPoly]
  calc _ = (1 - PowerSeries.C (X ^ 2 + 1 : R[X]) * PowerSeries.X) *
          ((1 - PowerSeries.C (3 * X ^ 2 + 2 * X + 3 : R[X]) * PowerSeries.X +
            PowerSeries.C ((3 * X ^ 2 - 2 * X + 3 : R[X]) * (X + 1) ^ 2) * PowerSeries.X ^ 2 -
            PowerSeries.C ((X - 1 : R[X]) ^ 2 * (X + 1) ^ 4) * PowerSeries.X ^ 3) *
            PowerSeries.mk (pPoly R)) := by ring
    _ = 1 - PowerSeries.C (X ^ 2 + 1 : R[X]) * PowerSeries.X := by
          rw [denom_mul_mk_pPoly, mul_one]

/-- Evaluated rational generating function identity for `q_n(z)` in `PowerSeries K` over any
field `K`. -/
theorem mul_inv_sq_mul_inv_eq_mk_qPoly {K : Type*} [Field K] (z : K) :
    (1 - PowerSeries.C (z ^ 2 + 1) * PowerSeries.X) *
        (1 - PowerSeries.C ((z + 1) ^ 2) * PowerSeries.X)⁻¹ ^ 2 *
        (1 - PowerSeries.C ((-z + 1) ^ 2) * PowerSeries.X)⁻¹ =
      PowerSeries.mk fun n ↦ (qPoly K n).eval z := by
  rw [mul_assoc, inv_sq_mul_inv_eq_mk_pPoly]
  have hmap := congrArg (PowerSeries.map (Polynomial.evalRingHom z)) (one_sub_mul_mk_pPoly K)
  have hmkP : PowerSeries.map (Polynomial.evalRingHom z) (PowerSeries.mk (pPoly K)) =
      PowerSeries.mk fun n ↦ (pPoly K n).eval z := by ext n; simp
  have hmkQ : PowerSeries.map (Polynomial.evalRingHom z) (PowerSeries.mk (qPoly K)) =
      PowerSeries.mk fun n ↦ (qPoly K n).eval z := by ext n; simp
  simpa [map_mul, map_sub, map_add, map_one, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    hmkP, hmkQ] using hmap

/-- Cubic-denominator generating function identity for `q_n(z)` in `PowerSeries K` over any
field `K`. -/
theorem mul_inv_denom_eq_mk_qPoly {K : Type*} [Field K] (z : K) :
    (1 - PowerSeries.C (z ^ 2 + 1) * PowerSeries.X) *
        (1 - PowerSeries.C (3 * z ^ 2 + 2 * z + 3) * PowerSeries.X +
          PowerSeries.C ((3 * z ^ 2 - 2 * z + 3) * (z + 1) ^ 2) * PowerSeries.X ^ 2 -
          PowerSeries.C ((z - 1) ^ 2 * (z + 1) ^ 4) * PowerSeries.X ^ 3)⁻¹ =
      PowerSeries.mk fun n ↦ (qPoly K n).eval z := by
  rw [inv_denom_eq_mk_pPoly, ← inv_sq_mul_inv_eq_mk_pPoly, ← mul_assoc,
    mul_inv_sq_mul_inv_eq_mk_qPoly]

end DefinitionAndGeneratingSeries

/-! ### Proposition 4.1: Linear Relations with `p_n(z)` and Table 2 -/
section LinearRelationsAndTable2

/-- Successor linear relation `q_{n+1}(z) = p_{n+1}(z) - (z^2 + 1) p_n(z)` for all `n : ℕ`. -/
theorem qPoly_succ_eq_pPoly_sub (R : Type*) [CommRing R] (n : ℕ) :
    qPoly R (n + 1) = pPoly R (n + 1) - (X ^ 2 + 1) * pPoly R n := by
  have hc := congrArg (PowerSeries.coeff (n + 1)) (one_sub_mul_mk_pPoly R).symm
  have hdist :
      (1 - PowerSeries.C (X ^ 2 + 1 : R[X]) * PowerSeries.X) * PowerSeries.mk (pPoly R) =
        PowerSeries.mk (pPoly R) -
          PowerSeries.C (X ^ 2 + 1 : R[X]) * (PowerSeries.X * PowerSeries.mk (pPoly R)) := by ring
  rw [hdist, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk] at hc
  exact hc

/-- Linear relation `q_n(z) = p_n(z) - (z^2 + 1) p_{n-1}(z)` for all `1 ≤ n`. -/
theorem qPoly_eq_pPoly_sub (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    qPoly R n = pPoly R n - (X ^ 2 + 1) * pPoly R (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact qPoly_succ_eq_pPoly_sub R m

/-- Successor companion identity `q_{n+1}(z) + 2 z p_n(z) = (n + 2) (z + 1)^{2(n+1)}` for all
`n : ℕ`. -/
theorem qPoly_succ_add_two_mul_X_mul_pPoly (R : Type*) [CommRing R] (n : ℕ) :
    qPoly R (n + 1) + 2 * X * pPoly R n =
      Polynomial.C ((n + 2 : ℕ) : R) * (X + 1) ^ (2 * (n + 1)) := by
  rw [qPoly_succ_eq_pPoly_sub, pPoly_succ_rec, show 2 * (n + 1) = 2 * n + 2 by omega]
  ring

/-- Companion identity `q_n(z) + 2 z p_{n-1}(z) = (n + 1) (z + 1)^{2n}` for all `1 ≤ n`. -/
theorem qPoly_add_two_mul_X_mul_pPoly (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    qPoly R n + 2 * X * pPoly R (n - 1) =
      Polynomial.C ((n + 1 : ℕ) : R) * (X + 1) ^ (2 * n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by omega]
  exact qPoly_succ_add_two_mul_X_mul_pPoly R m

/-- Table 2 (`n = 1`): `q_1(z) = 2 z^2 + 2 z + 2`. -/
theorem qPoly_one (R : Type*) [CommRing R] : qPoly R 1 = 2 * X ^ 2 + 2 * X + 2 := by
  rw [qPoly_succ_eq_pPoly_sub R 0, pPoly_one, pPoly_zero]; ring

/-- Table 2 (`n = 2`): `q_2(z) = 3 z^4 + 6 z^3 + 14 z^2 + 6 z + 3`. -/
theorem qPoly_two (R : Type*) [CommRing R] :
    qPoly R 2 = 3 * X ^ 4 + 6 * X ^ 3 + 14 * X ^ 2 + 6 * X + 3 := by
  rw [qPoly_succ_eq_pPoly_sub R 1, pPoly_two, pPoly_one]; ring

/-- Table 2 (`n = 3`): `q_3(z) = 4 z^6 + 12 z^5 + 44 z^4 + 40 z^3 + 44 z^2 + 12 z + 4`. -/
theorem qPoly_three (R : Type*) [CommRing R] :
    qPoly R 3 = 4 * X ^ 6 + 12 * X ^ 5 + 44 * X ^ 4 + 40 * X ^ 3 + 44 * X ^ 2 + 12 * X + 4 := by
  rw [qPoly_succ_eq_pPoly_sub R 2, pPoly_three, pPoly_two]; ring

/-- Table 2 (`n = 4`):
`q_4(z) = 5 z^8 + 20 z^7 + 100 z^6 + 140 z^5 + 238 z^4 + 140 z^3 + 100 z^2 + 20 z + 5`. -/
theorem qPoly_four (R : Type*) [CommRing R] :
    qPoly R 4 =
      5 * X ^ 8 + 20 * X ^ 7 + 100 * X ^ 6 + 140 * X ^ 5 + 238 * X ^ 4 + 140 * X ^ 3 +
        100 * X ^ 2 + 20 * X + 5 := by
  rw [qPoly_succ_eq_pPoly_sub R 3, pPoly_four, pPoly_three]; ring

/-- Table 2 (`n = 5`):
`q_5(z) = 6 z^{10} + 30 z^9 + 190 z^8 + 360 z^7 + 828 z^6 + 756 z^5 + 828 z^4 + 360 z^3 +
190 z^2 + 30 z + 6`. -/
theorem qPoly_five (R : Type*) [CommRing R] :
    qPoly R 5 =
      6 * X ^ 10 + 30 * X ^ 9 + 190 * X ^ 8 + 360 * X ^ 7 + 828 * X ^ 6 + 756 * X ^ 5 +
        828 * X ^ 4 + 360 * X ^ 3 + 190 * X ^ 2 + 30 * X + 6 := by
  rw [qPoly_succ_eq_pPoly_sub R 4, pPoly_five, pPoly_four]; ring

end LinearRelationsAndTable2

/-! ### Corollary 4.2: Degree, Reciprocity, Evaluations, and Recurrences -/
section ReciprocityEvaluationsAndRecurrences

/-- Upper bound `(qPoly R n).natDegree ≤ 2 * n` over any commutative ring `R`. -/
theorem natDegree_qPoly_le (R : Type*) [CommRing R] (n : ℕ) : (qPoly R n).natDegree ≤ 2 * n := by
  rcases n with _ | m
  · rw [qPoly_zero]; simp
  · rw [qPoly_succ_eq_pPoly_sub]
    have hsq : (X ^ 2 + 1 : R[X]).natDegree ≤ 2 :=
      (natDegree_add_le _ _).trans (max_le (natDegree_X_pow_le 2) (by simp))
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_pPoly_le R (m + 1))
      (natDegree_mul_le.trans ((add_le_add hsq (natDegree_pPoly_le R m)).trans (by omega))))

/-- Coefficient of `z^{2n}` in `q_n(z)` equals `n + 1` over any commutative ring `R`. -/
theorem coeff_two_mul_qPoly (R : Type*) [CommRing R] (n : ℕ) :
    (qPoly R n).coeff (2 * n) = (n + 1 : R) := by
  rcases n with _ | m
  · simp
  · rw [qPoly_succ_eq_pPoly_sub, add_mul, one_mul, coeff_sub, coeff_add]
    have hx2 : (X ^ 2 * pPoly R m).coeff (2 * (m + 1)) = (pPoly R m).coeff (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, coeff_X_pow_mul]
    rw [hx2, coeff_two_mul_pPoly, coeff_two_mul_pPoly]
    have hvan : (pPoly R m).coeff (2 * (m + 1)) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_pPoly_le R m).trans_lt (by omega))
    have htri : (m + 1 + 1) * (m + 1 + 2) / 2 = (m + 1) * (m + 2) / 2 + (m + 2) := by
      have hmul : 2 * ((m + 1) * (m + 2) / 2 + (m + 2)) = (m + 1 + 1) * (m + 1 + 2) := by
        rw [mul_add, Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd]; ring
      omega
    rw [hvan, add_zero, htri]
    push_cast
    ring

/-- Fixed-degree palindromicity `(qPoly R n).IsReciprocalAt (2 * n)` over any commutative ring. -/
theorem isReciprocalAt_qPoly (R : Type*) [CommRing R] (n : ℕ) :
    (qPoly R n).IsReciprocalAt (2 * n) := by
  rcases n with _ | m
  · rw [qPoly_zero, mul_zero]; exact Polynomial.isReciprocalAt_one_zero
  · rw [qPoly_succ_eq_pPoly_sub]
    have hmul : ((X ^ 2 + 1 : R[X]) * pPoly R m).IsReciprocalAt (2 * (m + 1)) := by
      simpa [show 2 + 2 * m = 2 * (m + 1) by omega] using
        Polynomial.isReciprocalAt_X_sq_add_one.mul (isReciprocalAt_pPoly R m)
    exact (isReciprocalAt_pPoly R (m + 1)).sub hmul

/-- Reflection identity `(qPoly R n).reflect (2 * n) = qPoly R n` over any commutative ring. -/
theorem reflect_two_mul_qPoly (R : Type*) [CommRing R] (n : ℕ) :
    (qPoly R n).reflect (2 * n) = qPoly R n :=
  (isReciprocalAt_qPoly R n).reflect_eq

/-- Constant coefficient of `qPoly R n`: `(qPoly R n).coeff 0 = n + 1`. -/
theorem coeff_zero_qPoly (R : Type*) [CommRing R] (n : ℕ) :
    (qPoly R n).coeff 0 = (n + 1 : R) :=
  (isReciprocalAt_qPoly R n).coeff_top_eq_coeff_zero.symm.trans (coeff_two_mul_qPoly R n)

/-- Palindromic endpoint equality `(qPoly R n).coeff 0 = (qPoly R n).coeff (2 * n)`. -/
theorem coeff_zero_qPoly_eq_coeff_two_mul (R : Type*) [CommRing R] (n : ℕ) :
    (qPoly R n).coeff 0 = (qPoly R n).coeff (2 * n) := by
  rw [coeff_zero_qPoly, coeff_two_mul_qPoly]

/-- Exact degree `(qPoly R n).natDegree = 2 * n` over any characteristic-zero commutative ring. -/
theorem natDegree_qPoly (R : Type*) [CommRing R] [CharZero R] (n : ℕ) :
    (qPoly R n).natDegree = 2 * n := by
  refine le_antisymm (natDegree_qPoly_le R n) (le_natDegree_of_ne_zero ?_)
  rw [coeff_two_mul_qPoly, ← Nat.cast_add_one]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)

/-- Leading coefficient of `qPoly R n` over any characteristic-zero commutative ring. -/
theorem leadingCoeff_qPoly (R : Type*) [CommRing R] [CharZero R] (n : ℕ) :
    (qPoly R n).leadingCoeff = (n + 1 : R) := by
  rw [leadingCoeff, natDegree_qPoly, coeff_two_mul_qPoly]

/-- Non-vanishing of `qPoly R n` over any characteristic-zero commutative ring. -/
theorem qPoly_ne_zero (R : Type*) [CommRing R] [CharZero R] (n : ℕ) : qPoly R n ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : R[X] ↦ p.coeff (2 * n)) h0
  rw [coeff_two_mul_qPoly, coeff_zero, ← Nat.cast_add_one] at hc
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) hc

/-- Self-reciprocity `(qPoly R n).IsSelfReciprocal` over any characteristic-zero
commutative ring. -/
theorem isSelfReciprocal_qPoly (R : Type*) [CommRing R] [CharZero R] (n : ℕ) :
    (qPoly R n).IsSelfReciprocal :=
  (Polynomial.isReciprocalAt_iff_isSelfReciprocal (natDegree_qPoly R n)).mp
    (isReciprocalAt_qPoly R n)

/-- Self-reciprocity of `qPoly ℤ n`. -/
theorem isSelfReciprocal_qPoly_int (n : ℕ) : (qPoly ℤ n).IsSelfReciprocal :=
  isSelfReciprocal_qPoly ℤ n

/-- Self-reciprocity of `qPoly ℚ n`. -/
theorem isSelfReciprocal_qPoly_rat (n : ℕ) : (qPoly ℚ n).IsSelfReciprocal :=
  isSelfReciprocal_qPoly ℚ n

/-- Reciprocal functional equation `z^{2n} q_n(1/z) = q_n(z)` for `z ≠ 0` over any field `K`. -/
theorem pow_mul_eval_inv_qPoly {K : Type*} [Field K] (n : ℕ) {z : K} (hz : z ≠ 0) :
    z ^ (2 * n) * (qPoly K n).eval z⁻¹ = (qPoly K n).eval z :=
  (isReciprocalAt_qPoly K n).pow_mul_eval_inv hz

/-- Evaluation `q_n(-1) = 2^{2n - 1}` over any commutative ring `R` for `1 ≤ n`. -/
theorem eval_neg_one_qPoly (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (qPoly R n).eval (-1) = (2 : R) ^ (2 * n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [qPoly_succ_eq_pPoly_sub, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_one,
    eval_neg_one_pPoly, eval_neg_one_pPoly, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ (2 : R) (2 * m + 1),
    pow_succ (2 : R) (2 * m)]
  ring

/-- Evaluation `q_n(0) = n + 1` over any commutative ring `R` for all `n : ℕ`. -/
theorem eval_zero_qPoly (R : Type*) [CommRing R] (n : ℕ) :
    (qPoly R n).eval 0 = (n + 1 : R) := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_qPoly]

/-- Evaluation `q_n(1) = (n + 2) * 2^{2n - 1}` over any commutative ring `R` for `1 ≤ n`. -/
theorem eval_one_qPoly (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (qPoly R n).eval 1 = (n + 2 : R) * (2 : R) ^ (2 * n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [qPoly_succ_eq_pPoly_sub, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_one,
    eval_one_pPoly, eval_one_pPoly, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ (2 : R) (2 * m + 1),
    pow_succ (2 : R) (2 * m)]
  push_cast
  ring

/-- The sum of the coefficients of `qPoly R n` equals `(n + 2) * 2^{2n - 1}` for `1 ≤ n`. -/
theorem sum_coeff_qPoly (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (2 * n + 1), (qPoly R n).coeff k =
      (n + 2 : R) * (2 : R) ^ (2 * n - 1) := by
  rw [← eval_one_qPoly R hn, eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_qPoly_le R n))]
  simp

/-- Non-homogeneous first-order recurrence
`q_{n+1}(z) = (z - 1)^2 q_n(z) + (z^2 + (2n + 4) z + 1) (z + 1)^{2n}` valid for all `n : ℕ`. -/
theorem qPoly_succ_rec (R : Type*) [CommRing R] (n : ℕ) :
    qPoly R (n + 1) =
      (X - 1) ^ 2 * qPoly R n +
        (X ^ 2 + Polynomial.C ((2 * n + 4 : ℕ) : R) * X + 1) * (X + 1) ^ (2 * n) := by
  rcases n with _ | m
  · rw [qPoly_one, qPoly_zero]; norm_num; simp only [C_ofNat]; ring
  · rw [qPoly_succ_eq_pPoly_sub R (m + 1), qPoly_succ_eq_pPoly_sub R m,
      pPoly_succ_rec R (m + 1), pPoly_succ_rec R m,
      show 2 * (m + 1) + 2 = 2 + 2 * (m + 1) by omega,
      show 2 * m + 2 = 2 * (m + 1) by omega, pow_add (X + 1 : R[X]) 2 (2 * (m + 1))]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, map_add, map_mul,
      map_ofNat, map_one]
    ring

/-- Homogeneous two-term recurrence with polynomial-in-`n` coefficients, valid for all `1 ≤ n`. -/
theorem qPoly_two_term_rec (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (X ^ 2 + Polynomial.C ((2 * n + 2 : ℕ) : R) * X + 1) * qPoly R (n + 1) =
      (2 * X ^ 4 + Polynomial.C ((4 * n + 6 : ℕ) : R) * X ^ 3 + 8 * X ^ 2 +
          Polynomial.C ((4 * n + 6 : ℕ) : R) * X + 2) * qPoly R n -
        (X ^ 2 + Polynomial.C ((2 * n + 4 : ℕ) : R) * X + 1) * (X ^ 2 - 1) ^ 2 *
          qPoly R (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 1 - 1 = m by omega]
  have h1 := qPoly_succ_rec R (m + 1)
  have h2 := qPoly_succ_rec R m
  rw [show (X + 1 : R[X]) ^ (2 * (m + 1)) = (X + 1) ^ 2 * (X + 1) ^ (2 * m) by
    rw [show 2 * (m + 1) = 2 + 2 * m by omega, pow_add]] at h1
  have hcomb :
      (X ^ 2 + Polynomial.C ((2 * (m + 1) + 2 : ℕ) : R) * X + 1) * qPoly R (m + 2) -
        (X ^ 2 + Polynomial.C ((2 * (m + 1) + 4 : ℕ) : R) * X + 1) * (X + 1) ^ 2 *
          qPoly R (m + 1) =
      (X ^ 2 + Polynomial.C ((2 * (m + 1) + 2 : ℕ) : R) * X + 1) *
          ((X - 1) ^ 2 * qPoly R (m + 1) +
            (X ^ 2 + Polynomial.C ((2 * (m + 1) + 4 : ℕ) : R) * X + 1) *
              ((X + 1) ^ 2 * (X + 1) ^ (2 * m))) -
        (X ^ 2 + Polynomial.C ((2 * (m + 1) + 4 : ℕ) : R) * X + 1) * (X + 1) ^ 2 *
          ((X - 1) ^ 2 * qPoly R m +
            (X ^ 2 + Polynomial.C ((2 * m + 4 : ℕ) : R) * X + 1) * (X + 1) ^ (2 * m)) :=
    congrArg₂ (· - ·) (congrArg (_ * ·) h1) (congrArg (_ * ·) h2)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, map_add, map_mul,
    map_ofNat, map_one] at hcomb ⊢
  linear_combination hcomb

/-- Homogeneous constant-coefficient three-term recurrence valid for all `2 ≤ n`. -/
theorem qPoly_three_term_rec (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    qPoly R (n + 1) =
      (3 * X ^ 2 + 2 * X + 3) * qPoly R n -
        (3 * X ^ 2 - 2 * X + 3) * (X + 1) ^ 2 * qPoly R (n - 1) +
        (X - 1) ^ 2 * (X + 1) ^ 4 * qPoly R (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
    show k + 2 + 1 = k + 3 by omega]
  set a₁ : R[X] := 3 * X ^ 2 + 2 * X + 3
  set a₂ : R[X] := (3 * X ^ 2 - 2 * X + 3) * (X + 1) ^ 2
  set a₃ : R[X] := (X - 1) ^ 2 * (X + 1) ^ 4
  set G : PowerSeries (R[X]) := PowerSeries.mk (qPoly R)
  have hden := denom_mul_mk_qPoly R
  change (1 - PowerSeries.C a₁ * PowerSeries.X + PowerSeries.C a₂ * PowerSeries.X ^ 2 -
      PowerSeries.C a₃ * PowerSeries.X ^ 3) * G =
    1 - PowerSeries.C (X ^ 2 + 1 : R[X]) * PowerSeries.X at hden
  have hcoeff := congrArg (PowerSeries.coeff (k + 3)) hden
  have hdist : (1 - PowerSeries.C a₁ * PowerSeries.X + PowerSeries.C a₂ * PowerSeries.X ^ 2 -
        PowerSeries.C a₃ * PowerSeries.X ^ 3) * G =
      G - PowerSeries.C a₁ * (PowerSeries.X * G) + PowerSeries.C a₂ * (PowerSeries.X ^ 2 * G) -
        PowerSeries.C a₃ * (PowerSeries.X ^ 3 * G) := by ring
  rw [hdist, map_sub, map_add, map_sub, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X] at hcoeff
  have hsub2 : k + 3 - 2 = k + 1 := by omega
  simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel_right, hsub2, G,
    PowerSeries.coeff_mk, PowerSeries.coeff_one, ite_eq_right (by omega : k + 3 ≠ 0),
    ite_eq_right (by omega : k + 3 ≠ 1), mul_zero, sub_zero] at hcoeff
  dsimp [a₁, a₂, a₃] at hcoeff
  linear_combination hcoeff

end ReciprocityEvaluationsAndRecurrences

/-! ### Proposition 4.3: Explicit Binomial Coefficient Formulas -/
section ExplicitCoefficients

/-- Monomial expansion `q_n(z) = ∑_{k=0}^{2n} b_k^{(n)} z^k` over any commutative ring `R`. -/
theorem qPoly_eq_sum_coeff (R : Type*) [CommRing R] (n : ℕ) :
    qPoly R n =
      ∑ k ∈ Finset.range (2 * n + 1), Polynomial.C ((qPoly R n).coeff k) * X ^ k :=
  Polynomial.as_sum_range_C_mul_X_pow' (qPoly R n) (Nat.lt_succ_of_le (natDegree_qPoly_le R n))

/-- Coefficient relation between `q_{n+1}(z)` and `p_{n+1}(z), p_n(z)` for all `n, k : ℕ`. -/
theorem coeff_qPoly_succ_eq (R : Type*) [CommRing R] (n k : ℕ) :
    (qPoly R (n + 1)).coeff k =
      (pPoly R (n + 1)).coeff k - (pPoly R n).coeff k -
        if 2 ≤ k then (pPoly R n).coeff (k - 2) else 0 := by
  rw [qPoly_succ_eq_pPoly_sub, add_mul, one_mul, coeff_sub, coeff_add]
  rcases k with _ | _ | m
  · simp [sub_eq_add_neg, add_comm]
  · simp [coeff_X_pow_mul', sub_eq_add_neg, add_comm]
  · simp only [show 2 ≤ m + 1 + 1 by omega, ↓reduceIte, show m + 1 + 1 - 2 = m by omega,
      show m + 1 + 1 = m + 2 by omega, coeff_X_pow_mul]
    ring

/-- Coefficient relation `b_k^{(n)} = a_k^{(n)} - a_k^{(n-1)} - a_{k-2}^{(n-1)}` for `1 ≤ n`. -/
theorem coeff_qPoly_eq (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (qPoly R n).coeff k =
      (pPoly R n).coeff k - (pPoly R (n - 1)).coeff k -
        if 2 ≤ k then (pPoly R (n - 1)).coeff (k - 2) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact coeff_qPoly_succ_eq R m k

/-- Shifted coefficient relation `(qPoly R (n + 1)).coeff (k + 2)` without conditionals. -/
theorem coeff_add_two_qPoly_succ (R : Type*) [CommRing R] (n k : ℕ) :
    (qPoly R (n + 1)).coeff (k + 2) =
      (pPoly R (n + 1)).coeff (k + 2) - (pPoly R n).coeff (k + 2) - (pPoly R n).coeff k := by
  simpa using coeff_qPoly_succ_eq R n (k + 2)

private lemma eight_mul_X_mul_qPoly (R : Type*) [CommRing R] (n : ℕ) :
    8 * X * qPoly R n =
      (X + 1) ^ (2 * n + 2) - (X - 1) ^ (2 * n + 2) +
        Polynomial.C ((4 * n + 4 : ℕ) : R) * X * (X + 1) ^ (2 * n) := by
  rcases n with _ | m
  · rw [qPoly_zero]
    simp only [mul_zero, zero_add, pow_zero, mul_one, Nat.cast_ofNat, C_ofNat]
    ring
  · have hq := qPoly_succ_add_two_mul_X_mul_pPoly R m
    have hp := sixteen_mul_X_sq_mul_pPoly_eq R m
    have hcomb :
        8 * X * (qPoly R (m + 1) + 2 * X * pPoly R m) - 16 * X ^ 2 * pPoly R m =
          8 * X * (Polynomial.C ((m + 2 : ℕ) : R) * (X + 1) ^ (2 * (m + 1))) -
            ((X - 1) ^ (2 * m + 4) - (X + 1) ^ (2 * m + 4) +
              Polynomial.C ((4 * m + 8 : ℕ) : R) * X * (X + 1) ^ (2 * m + 2)) := by
      rw [hq, hp]
    rw [show 2 * (m + 1) = 2 * m + 2 by omega] at hcomb
    rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega, show 2 * (m + 1) = 2 * m + 2 by omega,
      show 4 * (m + 1) + 4 = 4 * m + 8 by omega]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, map_add, map_mul, map_ofNat]
      at hcomb ⊢
    linear_combination hcomb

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

private lemma eight_mul_coeff_qPoly_int (n k : ℕ) :
    8 * (qPoly ℤ n).coeff k =
      (1 - (-1 : ℤ) ^ (2 * n + 2 - (k + 1))) * ((2 * n + 2).choose (k + 1) : ℤ) +
        (4 * n + 4 : ℤ) * ((2 * n).choose k : ℤ) := by
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff (k + 1)) (eight_mul_X_mul_qPoly ℤ n)
  rw [mul_assoc, coeff_ofNat_mul, coeff_X_mul, coeff_add, coeff_sub,
    coeff_X_add_one_pow_int, coeff_X_sub_one_pow_int, mul_assoc, coeff_C_mul, coeff_X_mul,
    coeff_X_add_one_pow_int] at hc
  rw [hc, show ((4 * n + 4 : ℕ) : ℤ) = (4 * n + 4 : ℤ) by push_cast; ring]; ring

/-- Cleared integer formula for even-index coefficients of `q_n(z)`:
`(4n + 2) * b_{2j}^{(n)} = (2nj + 2n - 2j^2 + 1) * choose (2n + 2) (2j + 1)` for `j ≤ n`. -/
theorem mul_coeff_two_mul_qPoly {n j : ℕ} (hj : j ≤ n) :
    (4 * n + 2 : ℤ) * (qPoly ℤ n).coeff (2 * j) =
      (2 * n * j + 2 * n - 2 * j ^ 2 + 1 : ℤ) * ((2 * n + 2).choose (2 * j + 1) : ℤ) := by
  have hc := eight_mul_coeff_qPoly_int n (2 * j)
  have hodd : Odd (2 * n + 2 - (2 * j + 1)) := ⟨n - j, by omega⟩
  rw [hodd.neg_one_pow] at hc
  have ha := Nat.add_one_mul_choose_eq (2 * n) (2 * j)
  have hb := (Nat.add_one_mul_choose_eq (2 * n + 1) (2 * j + 1)).trans
    (Nat.choose_succ_right_eq (2 * n + 2) (2 * j + 1))
  rw [show 2 * n + 2 - (2 * j + 1) = 2 * n + 1 - 2 * j by omega] at hb
  have hbin_nat :
      (2 * n + 2) * (2 * n + 1) * (2 * n).choose (2 * j) =
        (2 * j + 1) * (2 * n + 1 - 2 * j) * (2 * n + 2).choose (2 * j + 1) := by
    calc (2 * n + 2) * (2 * n + 1) * (2 * n).choose (2 * j)
        = (2 * n + 2) * ((2 * n + 1) * (2 * n).choose (2 * j)) := by ring
      _ = (2 * j + 1) * ((2 * n + 1 + 1) * (2 * n + 1).choose (2 * j + 1)) := by rw [ha]; ring
      _ = (2 * j + 1) * (2 * n + 1 - 2 * j) * (2 * n + 2).choose (2 * j + 1) := by rw [hb]; ring
  have hbin :
      (2 * (n : ℤ) + 2) * (2 * (n : ℤ) + 1) * ((2 * n).choose (2 * j) : ℤ) =
        (2 * (j : ℤ) + 1) * (2 * (n : ℤ) + 1 - 2 * (j : ℤ)) *
          ((2 * n + 2).choose (2 * j + 1) : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) hbin_nat
    push_cast [Nat.cast_sub (by omega : 2 * j ≤ 2 * n + 1)] at h
    simpa [add_assoc] using h
  have hmul :
      4 * ((4 * (n : ℤ) + 2) * (qPoly ℤ n).coeff (2 * j)) =
        4 * ((2 * (n : ℤ) * j + 2 * n - 2 * j ^ 2 + 1) *
          ((2 * n + 2).choose (2 * j + 1) : ℤ)) := by
    calc 4 * ((4 * (n : ℤ) + 2) * (qPoly ℤ n).coeff (2 * j))
        = (2 * (n : ℤ) + 1) * (8 * (qPoly ℤ n).coeff (2 * j)) := by ring
      _ = 2 * (2 * (n : ℤ) + 1) * ((2 * n + 2).choose (2 * j + 1) : ℤ) +
            2 * ((2 * (n : ℤ) + 2) * (2 * (n : ℤ) + 1) * ((2 * n).choose (2 * j) : ℤ)) := by
            rw [hc]; ring
      _ = 4 * ((2 * (n : ℤ) * j + 2 * n - 2 * j ^ 2 + 1) *
            ((2 * n + 2).choose (2 * j + 1) : ℤ)) := by
            rw [hbin]; ring
  exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) hmul

/-- Even-index coefficient formula for `q_n(z)` over `ℚ`:
`b_{2j}^{(n)} = ((2nj + 2n - 2j^2 + 1) / (4n + 2)) * choose (2n + 2) (2j + 1)` for `j ≤ n`. -/
theorem coeff_two_mul_qPoly_rat {n j : ℕ} (hj : j ≤ n) :
    (qPoly ℚ n).coeff (2 * j) =
      ((2 * (n : ℚ) * j + 2 * n - 2 * j ^ 2 + 1) / (4 * n + 2)) *
        ((2 * n + 2).choose (2 * j + 1) : ℚ) := by
  rw [← qPoly_map (Int.castRingHom ℚ) n, coeff_map, eq_intCast]
  have hc : (4 * (n : ℚ) + 2) * ((qPoly ℤ n).coeff (2 * j) : ℚ) =
      (2 * (n : ℚ) * j + 2 * n - 2 * j ^ 2 + 1) * ((2 * n + 2).choose (2 * j + 1) : ℚ) := by
    exact_mod_cast mul_coeff_two_mul_qPoly hj
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity : (4 * (n : ℚ) + 2) ≠ 0),
    mul_comm _ (4 * (n : ℚ) + 2)]
  exact hc

/-- Cleared integer formula for odd-index coefficients of `q_n(z)`:
`2 * b_{2j+1}^{(n)} = (n + 1) * choose (2n) (2j + 1)` for all `n, j : ℕ` (with both sides
vanishing when `n ≤ j`). -/
theorem two_mul_coeff_two_mul_add_one_qPoly (n j : ℕ) :
    2 * (qPoly ℤ n).coeff (2 * j + 1) =
      (n + 1 : ℤ) * ((2 * n).choose (2 * j + 1) : ℤ) := by
  have hc := eight_mul_coeff_qPoly_int n (2 * j + 1)
  have heven : Even (2 * n + 2 - (2 * j + 1 + 1)) := ⟨n - j, by omega⟩
  rw [heven.neg_one_pow, sub_self, zero_mul, zero_add] at hc
  exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination hc :
    4 * (2 * (qPoly ℤ n).coeff (2 * j + 1)) =
      4 * ((n + 1 : ℤ) * ((2 * n).choose (2 * j + 1) : ℤ)))

/-- Odd-index coefficient formula for `q_n(z)` over `ℚ`:
`b_{2j+1}^{(n)} = ((n + 1) / 2) * choose (2n) (2j + 1)` for all `n, j : ℕ` (with both sides
vanishing when `n ≤ j`). -/
theorem coeff_two_mul_add_one_qPoly_rat (n j : ℕ) :
    (qPoly ℚ n).coeff (2 * j + 1) =
      ((n + 1 : ℚ) / 2) * ((2 * n).choose (2 * j + 1) : ℚ) := by
  rw [← qPoly_map (Int.castRingHom ℚ) n, coeff_map, eq_intCast]
  have hc : (2 : ℚ) * ((qPoly ℤ n).coeff (2 * j + 1) : ℚ) =
      (n + 1 : ℚ) * ((2 * n).choose (2 * j + 1) : ℚ) := by
    exact_mod_cast two_mul_coeff_two_mul_add_one_qPoly n j
  linarith

end ExplicitCoefficients

end Papers.arxiv_2607_16940
