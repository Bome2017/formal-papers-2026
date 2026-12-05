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

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevAlgebraic
public import Papers.arxiv_2607_16940.Basic

/-!
# Connections Between `p_n(z)` and Chebyshev Polynomials

Formalization of Section 3 of Karl Dilcher, Seon-Hong Kim, and Kenneth B. Stolarsky,
*"Properties of two Chebyshev-like polynomial sequences"* (`arXiv:2607.16940v1`), establishing
explicit algebraic, square-root, and homogenization identities relating the reciprocal polynomials
`p_n(z)` to Chebyshev polynomials of the first and second kinds `T_n` and `U_n`, together with
specializations at `z = ±√5` in terms of Fibonacci and Lucas numbers.

## Main declarations

* Cauchy-product expansion in terms of `U_k` (Proposition 3.1):
  `Papers.arxiv_2607_16940.pPoly_eq_sum_chebyshevU_homog`,
  `Papers.arxiv_2607_16940.eval_pPoly_eq_sum_chebyshevU_mul`,
  `Papers.arxiv_2607_16940.eval_pPoly_eq_mul_sum_chebyshevU`,
  `Papers.arxiv_2607_16940.eval_pPoly_ne_mul_sum_chebyshevU_at_pm_one`.
* Recurrence and closed relations with `U_{2n+3}` (Proposition 3.2):
  `Papers.arxiv_2607_16940.eight_mul_eval_pPoly_eq`,
  `Papers.arxiv_2607_16940.eight_mul_X_mul_pPoly_eq_evenRecipLift`,
  `Papers.arxiv_2607_16940.two_mul_pPoly_succ_eq_evenRecipLift`,
  `Papers.arxiv_2607_16940.eight_mul_eval_pPoly_of_sq_eq`,
  `Papers.arxiv_2607_16940.eight_mul_sqrt_eval_pPoly_complex`,
  `Papers.arxiv_2607_16940.eight_mul_sqrt_eval_pPoly_real`,
  `Papers.arxiv_2607_16940.four_mul_eval_pPoly_of_sq_eq`,
  `Papers.arxiv_2607_16940.four_mul_eval_pPoly_complex`,
  `Papers.arxiv_2607_16940.four_mul_eval_pPoly_real`,
  `Papers.arxiv_2607_16940.eval_pPoly_succ_of_sq_eq`,
  `Papers.arxiv_2607_16940.eval_pPoly_succ_complex`,
  `Papers.arxiv_2607_16940.eval_pPoly_succ_real`,
  `Papers.arxiv_2607_16940.eval_pPoly_succ_sqrt_sharpness_at_pm_one`.
* Symmetric even/odd decompositions `p_n(z) ± p_n(-z)` (Lemma 3.3):
  `Papers.arxiv_2607_16940.neg_eight_mul_eval_neg_pPoly_eq`,
  `Papers.arxiv_2607_16940.four_mul_X_mul_pPoly_add_comp_neg`,
  `Papers.arxiv_2607_16940.eight_mul_X_mul_pPoly_add_comp_neg`,
  `Papers.arxiv_2607_16940.eval_pPoly_add_eval_neg`,
  `Papers.arxiv_2607_16940.one_add_X_pow_sub_one_sub_X_pow_four`,
  `Papers.arxiv_2607_16940.one_add_pow_sub_one_sub_pow_four`,
  `Papers.arxiv_2607_16940.eight_mul_X_sq_mul_pPoly_sub_comp_neg`,
  `Papers.arxiv_2607_16940.eval_pPoly_sub_eval_neg`.
* Chebyshev representations of `p_n(√(x^2 - 1)/x) ± p_n(-√(x^2 - 1)/x)` (Proposition 3.4):
  `Papers.arxiv_2607_16940.two_mul_pPoly_add_comp_neg_eq_evenRecipLift`,
  `Papers.arxiv_2607_16940.four_mul_X_mul_pPoly_sub_comp_neg_eq_evenRecipLift`,
  `Papers.arxiv_2607_16940.eval_pPoly_add_eval_neg_of_sq_eq`,
  `Papers.arxiv_2607_16940.eval_pPoly_add_eval_neg_sqrt_complex`,
  `Papers.arxiv_2607_16940.eval_pPoly_add_eval_neg_sqrt_real`,
  `Papers.arxiv_2607_16940.eval_pPoly_add_eval_neg_sqrt_real_sharpness`,
  `Papers.arxiv_2607_16940.eval_pPoly_sub_eval_neg_of_sq_eq`,
  `Papers.arxiv_2607_16940.eval_pPoly_sub_eval_neg_sqrt_complex`,
  `Papers.arxiv_2607_16940.eval_pPoly_sub_eval_neg_sqrt_real`,
  `Papers.arxiv_2607_16940.eval_pPoly_sub_eval_neg_sqrt_zero_int_vs_nat`.
* Fibonacci and Lucas evaluations at `±√5` (Corollary 3.5):
  `Papers.arxiv_2607_16940.lucasNumber`, `Papers.arxiv_2607_16940.lucasNumber_def`,
  `Papers.arxiv_2607_16940.lucasNumber_zero`, `Papers.arxiv_2607_16940.lucasNumber_one`,
  `Papers.arxiv_2607_16940.lucasNumber_add_two`,
  `Papers.arxiv_2607_16940.lucasNumber_eq_eval_T_I_div_two`,
  `Papers.arxiv_2607_16940.complex_sqrt_I_div_two_sq_sub_one_div`,
  `Papers.arxiv_2607_16940.eval_pPoly_add_eval_neg_sqrt_five`,
  `Papers.arxiv_2607_16940.eval_pPoly_sub_eval_neg_sqrt_five`.

## Source correspondence

* `chebyshev-like8.tex`:
  * Section 3:
    * Proposition 3.1 (equation (3.1)).
    * Proposition 3.2 (equations (3.2), (3.3), (3.5), (3.6)), together with equation (3.4) via
      `Polynomial.Chebyshev.eval_U_eq_pow_mul_sqrt`,
      `Polynomial.Chebyshev.eval_U_complex_eq_pow_mul_sqrt`, and
      `Polynomial.Chebyshev.eval_U_real_eq_pow_mul_sqrt`.
    * Lemma 3.3 (equations (3.7)–(3.10)).
    * Chebyshev first-kind formulas (equations (3.11), (3.12), (3.15)) via
      `Polynomial.Chebyshev.eval_T_complex_eq_sqrt`, `Polynomial.Chebyshev.eval_T_real_eq_sqrt`,
      `Polynomial.Chebyshev.powerSeries_T_eval_eq_mul_inv`, and
      `Polynomial.Chebyshev.eval_T_eq_pow_mul_sqrt`.
    * Proposition 3.4 (equations (3.13), (3.14)).
    * Corollary 3.5 (equations (3.16)–(3.18)), using
      `Polynomial.Chebyshev.fib_succ_eq_eval_U_I_div_two` and
      `Polynomial.Chebyshev.lucasV_eq_eval_T_I_div_two`.

## Formalization notes

In equation (3.14) at `n = 0`, the index `2n - 1 = -1` refers to the integer-indexed Chebyshev
polynomial `U_{-1}(x) = 0` (`Polynomial.Chebyshev.U _ (2 * (n : ℤ) - 1)`), under which both sides
of equation (3.14) vanish at `n = 0`.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2607_16940

open Polynomial

/-! ### Private Algebraic and Square-Root Helpers -/
section Helpers

private lemma ne_zero_four {K : Type*} [Field K] [NeZero (2 : K)] : (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2 * 2 by norm_num]
  exact mul_ne_zero (NeZero.ne (2 : K)) (NeZero.ne (2 : K))

private lemma ne_zero_eight {K : Type*} [Field K] [NeZero (2 : K)] : (8 : K) ≠ 0 := by
  rw [show (8 : K) = 2 ^ 3 by norm_num]
  exact pow_ne_zero 3 (NeZero.ne (2 : K))

private lemma one_sub_sq_ne_zero {K : Type*} [Field K] {z : K} (hz1 : z ≠ 1) (hzn1 : z ≠ -1) :
    1 - z ^ 2 ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp (by linear_combination h : (1 - z) * (1 + z) = 0) with h1 | h2
  · exact hz1 (sub_eq_zero.mp h1).symm
  · exact hzn1 (eq_neg_iff_add_eq_zero.mpr (by linear_combination h2))

private lemma complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  rw [Complex.sqrt]
  exact Complex.cpow_ofNat_inv_pow z 2

private lemma complex_sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro h0
  have hsq := congrArg (· ^ 2) h0
  rw [complex_sqrt_sq, zero_pow two_ne_zero] at hsq
  exact hz hsq

private lemma ne_zero_sixteen {K : Type*} [Field K] [NeZero (2 : K)] : (16 : K) ≠ 0 := by
  rw [show (16 : K) = 4 * 4 by norm_num]
  exact mul_ne_zero ne_zero_four ne_zero_four

private lemma natDegree_chebyshevU_le_nat (R : Type*) [CommRing R] (n : ℕ) :
    (Polynomial.Chebyshev.U R n).natDegree ≤ n := by
  have h2X : (2 * X : R[X]).natDegree ≤ 1 := by
    rw [mul_comm, ← C_ofNat]
    exact (natDegree_mul_C_le _ _).trans natDegree_X_le
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using h2X
  | more k ih0 ih1 =>
    have hrec : Polynomial.Chebyshev.U R (k + 2 : ℕ) =
        2 * X * Polynomial.Chebyshev.U R (k + 1 : ℕ) - Polynomial.Chebyshev.U R (k : ℕ) := by
      have h := Polynomial.Chebyshev.U_add_two R (k : ℤ)
      norm_cast at h ⊢
    rw [hrec]
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans ((add_le_add h2X ih1).trans (by omega))) (ih0.trans (by omega)))

private lemma natDegree_chebyshevT_le_nat (R : Type*) [CommRing R] (n : ℕ) :
    (Polynomial.Chebyshev.T R n).natDegree ≤ n := by
  have h2X : (2 * X : R[X]).natDegree ≤ 1 := by
    rw [mul_comm, ← C_ofNat]
    exact (natDegree_mul_C_le _ _).trans natDegree_X_le
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using natDegree_X_le
  | more k ih0 ih1 =>
    have hrec : Polynomial.Chebyshev.T R (k + 2 : ℕ) =
        2 * X * Polynomial.Chebyshev.T R (k + 1 : ℕ) - Polynomial.Chebyshev.T R (k : ℕ) := by
      have h := Polynomial.Chebyshev.T_add_two R (k : ℤ)
      norm_cast at h ⊢
    rw [hrec]
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans ((add_le_add h2X ih1).trans (by omega))) (ih0.trans (by omega)))

private lemma eq_zero_of_eval_inv_succ_two {P : ℝ[X]}
    (h : ∀ k : ℕ, P.eval (((k + 2 : ℕ) : ℝ)⁻¹) = 0) : P = 0 := by
  by_contra hP
  let f : ℕ → ℝ := fun k ↦ (((k + 2 : ℕ) : ℝ)⁻¹)
  have hf : Function.Injective f := by
    intro a b hab
    have ha : ((a + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hb : ((b + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have heq : ((a + 2 : ℕ) : ℝ) = ((b + 2 : ℕ) : ℝ) := inv_injective hab
    exact_mod_cast Nat.add_right_cancel (Nat.cast_injective heq)
  let S : Finset ℝ := (Finset.range (P.natDegree + 1)).image f
  have hcard : S.card = P.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_range]
  have hsub : S.val ≤ P.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
    exact (Polynomial.mem_roots hP).mpr (h k)
  have hle : S.card ≤ P.natDegree :=
    (Multiset.card_le_card hsub).trans (Polynomial.card_roots' P)
  omega

private lemma two_mul_X_mul_evenRecipLift_U (R : Type*) [CommRing R] (m : ℕ) :
    2 * X * Polynomial.evenRecipLift m (Polynomial.Chebyshev.U R m) =
      (1 + X) ^ (m + 1) - (1 - X) ^ (m + 1) := by
  have hreal :
      2 * X * Polynomial.evenRecipLift m (Polynomial.Chebyshev.U ℝ m) =
        (1 + X) ^ (m + 1) - (1 - X) ^ (m + 1) := by
    rw [← sub_eq_zero]
    refine eq_zero_of_eval_inv_succ_two fun k ↦ ?_
    set z : ℝ := (((k + 2 : ℕ) : ℝ)⁻¹)
    have hz_pos : 0 < z := by positivity
    have hz_lt : z < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < k + 2))
    have h1z : 0 < 1 - z ^ 2 := by nlinarith
    set s : ℝ := Real.sqrt (1 - z ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1z
    have hs_sq : s ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h1z.le
    have hlift := Polynomial.Chebyshev.pow_mul_eval_inv_U_eq_eval_evenRecipLift (K := ℝ) m
      hs_pos.ne' hs_sq
    have hbinet := Polynomial.Chebyshev.eval_U_eq_pow_mul_sqrt (K := ℝ) (x := 1 / s) (s := z)
      (one_div_ne_zero hs_pos.ne') hz_pos.ne'
      (by rw [one_div, inv_inv, hs_sq]; ring) m
    have hcancel : s ^ m * (1 / s) ^ m = 1 := by
      rw [← mul_pow, mul_one_div_cancel hs_pos.ne', one_pow]
    have hev : (Polynomial.evenRecipLift m (Polynomial.Chebyshev.U ℝ m)).eval z =
        ((1 + z) ^ (m + 1) - (1 - z) ^ (m + 1)) / (2 * z) := by
      rw [← hlift, hbinet, ← mul_assoc, hcancel, one_mul]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_pow, eval_add, eval_one, hev]
    field_simp [hz_pos.ne']
    ring
  have hint :
      2 * X * Polynomial.evenRecipLift m (Polynomial.Chebyshev.U ℤ m) =
        (1 + X) ^ (m + 1) - (1 - X) ^ (m + 1) := by
    refine Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective ?_
    simpa [Polynomial.evenRecipLift_map, Polynomial.Chebyshev.map_U] using hreal
  have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hint
  simpa [Polynomial.evenRecipLift_map, Polynomial.Chebyshev.map_U] using hmap

private lemma two_mul_evenRecipLift_T (R : Type*) [CommRing R] (m : ℕ) :
    2 * Polynomial.evenRecipLift m (Polynomial.Chebyshev.T R m) =
      (1 + X) ^ m + (1 - X) ^ m := by
  have hreal :
      2 * Polynomial.evenRecipLift m (Polynomial.Chebyshev.T ℝ m) =
        (1 + X) ^ m + (1 - X) ^ m := by
    rw [← sub_eq_zero]
    refine eq_zero_of_eval_inv_succ_two fun k ↦ ?_
    set z : ℝ := (((k + 2 : ℕ) : ℝ)⁻¹)
    have hz_pos : 0 < z := by positivity
    have hz_lt : z < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < k + 2))
    have h1z : 0 < 1 - z ^ 2 := by nlinarith
    set s : ℝ := Real.sqrt (1 - z ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1z
    have hs_sq : s ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h1z.le
    have hlift := Polynomial.Chebyshev.pow_mul_eval_inv_T_eq_eval_evenRecipLift (K := ℝ) m
      hs_pos.ne' hs_sq
    have hbinet := Polynomial.Chebyshev.eval_T_eq_pow_mul_sqrt (K := ℝ) (x := 1 / s) (s := z)
      (one_div_ne_zero hs_pos.ne') (by rw [one_div, inv_inv, hs_sq]; ring) m
    have hcancel : s ^ m * (1 / s) ^ m = 1 := by
      rw [← mul_pow, mul_one_div_cancel hs_pos.ne', one_pow]
    have hev : (Polynomial.evenRecipLift m (Polynomial.Chebyshev.T ℝ m)).eval z =
        ((1 + z) ^ m + (1 - z) ^ m) / 2 := by
      rw [← hlift, hbinet, ← mul_assoc, hcancel, one_mul]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_add, eval_pow, eval_one, eval_X, hev]
    ring
  have hint :
      2 * Polynomial.evenRecipLift m (Polynomial.Chebyshev.T ℤ m) =
        (1 + X) ^ m + (1 - X) ^ m := by
    refine Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective ?_
    simpa [Polynomial.evenRecipLift_map, Polynomial.Chebyshev.map_T] using hreal
  have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hint
  simpa [Polynomial.evenRecipLift_map, Polynomial.Chebyshev.map_T] using hmap

private lemma sixteen_mul_X_sq_mul_pPoly_one_add (R : Type*) [CommRing R] (n : ℕ) :
    16 * X ^ 2 * pPoly R n =
      (1 - X) ^ (2 * n + 4) - (1 + X) ^ (2 * n + 4) +
        Polynomial.C ((4 * n + 8 : ℕ) : R) * X * (1 + X) ^ (2 * n + 2) := by
  rw [sixteen_mul_X_sq_mul_pPoly_eq R n,
    show (X - 1 : R[X]) ^ (2 * n + 4) = (1 - X) ^ (2 * n + 4) by
      rw [show (X - 1 : R[X]) = -(1 - X) by ring, show 2 * n + 4 = 2 * (n + 2) by omega,
        pow_mul, neg_sq, ← pow_mul],
    show (X + 1 : R[X]) = 1 + X by rw [add_comm]]

private lemma sixteen_mul_X_sq_mul_pPoly_comp_neg_eq (R : Type*) [CommRing R] (n : ℕ) :
    16 * X ^ 2 * (pPoly R n).comp (-X) =
      (1 + X) ^ (2 * n + 4) - (1 - X) ^ (2 * n + 4) -
        Polynomial.C ((4 * n + 8 : ℕ) : R) * X * (1 - X) ^ (2 * n + 2) := by
  have hcomp := congrArg (fun p : R[X] ↦ p.comp (-X)) (sixteen_mul_X_sq_mul_pPoly_eq R n)
  simp only [mul_comp, ofNat_comp, pow_comp, X_comp, sub_comp, add_comp, one_comp, C_comp] at hcomp
  rw [show (-X : R[X]) ^ 2 = X ^ 2 by ring,
    show (-X - 1 : R[X]) ^ (2 * n + 4) = (1 + X : R[X]) ^ (2 * n + 4) by
      rw [show (-X - 1 : R[X]) = -(1 + X) by ring, show 2 * n + 4 = 2 * (n + 2) by omega,
        pow_mul, neg_sq, ← pow_mul],
    show (-X + 1 : R[X]) = 1 - X by ring] at hcomp
  simpa [mul_neg, neg_mul, sub_eq_add_neg, add_assoc] using hcomp

end Helpers

/-! ### Proposition 3.1: Cauchy-Product Expansion in Terms of `U_k` -/
section Proposition31

/-- Ring-level homogenized Chebyshev `U_k` expansion of `pPoly R n` over any commutative ring `R`,
expressing `p_n(X)` as the Cauchy product of `(X + 1)^{2(n-k)}` with the homogenized polynomials
`∑_{i=0}^k coeff(U_k, i) (X^2 + 1)^i (X^2 - 1)^{k-i}`. -/
theorem pPoly_eq_sum_chebyshevU_homog (R : Type*) [CommRing R] (n : ℕ) :
    pPoly R n =
      ∑ k ∈ Finset.range (n + 1),
        (X + 1) ^ (2 * (n - k)) *
          ∑ i ∈ Finset.range (k + 1),
            Polynomial.C ((Polynomial.Chebyshev.U R k).coeff i) *
              (X ^ 2 + 1) ^ i * (X ^ 2 - 1) ^ (k - i) := by
  have hgen : PowerSeries.mk (pPoly R) = (fGenSeries R * fGenSeriesNeg R) * fGenSeries R := by
    rw [← fGenSeries_sq_mul_fGenSeriesNeg]; ring
  have hcoeff := congrArg (PowerSeries.coeff n) hgen
  rw [PowerSeries.coeff_mk, fGenSeries_mul_fGenSeriesNeg_eq_chebyshevU, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_mk, coeff_fGenSeries, mul_comm]

/-- Unfactored Cauchy-product evaluation formula for `p_n(z)` in terms of
`U_k((z^2 + 1)/(z^2 - 1))` over any field `K` when `z ≠ 1` and `z ≠ -1`. -/
theorem eval_pPoly_eq_sum_chebyshevU_mul {K : Type*} [Field K] {z : K}
    (hz1 : z ≠ 1) (hzn1 : z ≠ -1) (n : ℕ) :
    (pPoly K n).eval z =
      ∑ k ∈ Finset.range (n + 1),
        (z ^ 2 - 1) ^ k *
          (Polynomial.Chebyshev.U K k).eval ((z ^ 2 + 1) / (z ^ 2 - 1)) *
          (z + 1) ^ (2 * (n - k)) := by
  have hgen :
      PowerSeries.mk (fun m ↦ (pPoly K m).eval z) =
        ((1 - PowerSeries.C ((z + 1) ^ 2) * PowerSeries.X)⁻¹ *
            (1 - PowerSeries.C ((-z + 1) ^ 2) * PowerSeries.X)⁻¹) *
          (1 - PowerSeries.C ((z + 1) ^ 2) * PowerSeries.X)⁻¹ := by
    rw [← inv_sq_mul_inv_eq_mk_pPoly z]; ring
  have hcoeff := congrArg (PowerSeries.coeff n) hgen
  rw [PowerSeries.coeff_mk, inv_mul_inv_eq_mk_chebyshevU hz1 hzn1,
    inv_one_sub_add_one_sq_mul_X z, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]

/-- Factored Chebyshev second-kind expansion
`p_n(z) = (z + 1)^{2n} ∑_{k=0}^n ((z^2 - 1)/(z + 1)^2)^k U_k((z^2 + 1)/(z^2 - 1))`
over any field `K` for `z ≠ 1` and `z ≠ -1`. -/
theorem eval_pPoly_eq_mul_sum_chebyshevU {K : Type*} [Field K] {z : K}
    (hz1 : z ≠ 1) (hzn1 : z ≠ -1) (n : ℕ) :
    (pPoly K n).eval z =
      (z + 1) ^ (2 * n) *
        ∑ k ∈ Finset.range (n + 1),
          ((z ^ 2 - 1) / (z + 1) ^ 2) ^ k *
            (Polynomial.Chebyshev.U K k).eval ((z ^ 2 + 1) / (z ^ 2 - 1)) := by
  have hzadd : z + 1 ≠ 0 := fun h ↦ hzn1 (eq_neg_iff_add_eq_zero.mpr h)
  rw [eval_pPoly_eq_sum_chebyshevU_mul hz1 hzn1 n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : (z + 1) ^ (2 * n) * ((z ^ 2 - 1) / (z + 1) ^ 2) ^ k =
      (z ^ 2 - 1) ^ k * (z + 1) ^ (2 * (n - k)) := by
    rw [div_pow, ← pow_mul]
    field_simp [hzadd]
    rw [show 2 * n = 2 * k + 2 * (n - k) by omega, pow_add]
    ring
  calc (z ^ 2 - 1) ^ k * (Polynomial.Chebyshev.U K k).eval ((z ^ 2 + 1) / (z ^ 2 - 1)) *
        (z + 1) ^ (2 * (n - k))
      = ((z ^ 2 - 1) ^ k * (z + 1) ^ (2 * (n - k))) *
          (Polynomial.Chebyshev.U K k).eval ((z ^ 2 + 1) / (z ^ 2 - 1)) := by ring
    _ = (z + 1) ^ (2 * n) * (((z ^ 2 - 1) / (z + 1) ^ 2) ^ k *
          (Polynomial.Chebyshev.U K k).eval ((z ^ 2 + 1) / (z ^ 2 - 1))) := by
        rw [← hpow, mul_assoc]

/-- Sharpness of both hypotheses `z ≠ 1` and `z ≠ -1` in `eval_pPoly_eq_mul_sum_chebyshevU`
for all `n ≥ 1` over any characteristic-zero field `K`: under totalized division by zero, the
right-hand side evaluates to `2^{2n} ≠ (n + 1) 2^{2n} = p_n(1)` at `z = 1` and to
`0 ≠ 2^{2n} = p_n(-1)` at `z = -1`. -/
theorem eval_pPoly_ne_mul_sum_chebyshevU_at_pm_one {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    (pPoly K n).eval 1 ≠
        (1 + 1 : K) ^ (2 * n) *
          ∑ k ∈ Finset.range (n + 1),
            (((1 : K) ^ 2 - 1) / (1 + 1) ^ 2) ^ k *
              (Polynomial.Chebyshev.U K k).eval (((1 : K) ^ 2 + 1) / ((1 : K) ^ 2 - 1)) ∧
      (pPoly K n).eval (-1) ≠
        (-1 + 1 : K) ^ (2 * n) *
          ∑ k ∈ Finset.range (n + 1),
            (((-1 : K) ^ 2 - 1) / (-1 + 1) ^ 2) ^ k *
              (Polynomial.Chebyshev.U K k).eval (((-1 : K) ^ 2 + 1) / ((-1 : K) ^ 2 - 1)) := by
  have hpow2 : (2 : K) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  refine ⟨?_, ?_⟩
  · rw [eval_one_pPoly, one_add_one_eq_two, one_pow, sub_self, zero_div, Finset.sum_range_succ']
    have htail : ∑ k ∈ Finset.range n,
        (0 : K) ^ (k + 1) *
          (Polynomial.Chebyshev.U K ((k + 1 : ℕ) : ℤ)).eval (((1 : K) + 1) / 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp
    rw [htail, zero_add, pow_zero, Nat.cast_zero, Polynomial.Chebyshev.U_zero, eval_one, mul_one,
      mul_one]
    intro heq
    have h1 : (n + 1 : K) = 1 := mul_right_cancel₀ hpow2 (by simpa [one_mul] using heq)
    have hn0 : (n : K) = 0 := by linear_combination h1
    exact (Nat.cast_ne_zero.mpr (by omega)) hn0
  · rw [eval_neg_one_pPoly, neg_add_cancel, zero_pow (by omega), zero_mul]
    exact hpow2

end Proposition31

/-! ### Proposition 3.2: Identities and Recurrence Involving `U_{2n+3}` -/
section Proposition32

/-- Rational evaluation identity
`8 z p_n(z) = 2(n + 2)(z + 1)^{2n+2} - ((1 + z)^{2n+4} - (1 - z)^{2n+4}) / (2z)`
over any field `K` with `2 ≠ 0` and `z ≠ 0`. -/
theorem eight_mul_eval_pPoly_eq {K : Type*} [Field K] [NeZero (2 : K)] {z : K} (hz : z ≠ 0)
    (n : ℕ) :
    8 * z * (pPoly K n).eval z =
      2 * (n + 2 : K) * (z + 1) ^ (2 * n + 2) -
        ((1 + z) ^ (2 * n + 4) - (1 - z) ^ (2 * n + 4)) / (2 * z) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [eval_pPoly_eq_div_sub hz n,
    show (z - 1 : K) ^ (2 * n + 4) = (1 - z) ^ (2 * n + 4) by
      rw [show (z - 1 : K) = -(1 - z) by ring, show 2 * n + 4 = 2 * (n + 2) by omega,
        pow_mul, neg_sq, ← pow_mul],
    show (z + 1 : K) ^ (2 * n + 4) = (1 + z) ^ (2 * n + 4) by rw [add_comm]]
  field_simp [h2, ne_zero_sixteen, hz]
  ring

/-- Division-free polynomial identity over any commutative ring `R`:
`8 X p_n(X) = 2(n + 2)(X + 1)^{2n+2} - evenRecipLift (2n + 3) (U_{2n+3})`. -/
theorem eight_mul_X_mul_pPoly_eq_evenRecipLift (R : Type*) [CommRing R] (n : ℕ) :
    8 * X * pPoly R n =
      2 * Polynomial.C ((n + 2 : ℕ) : R) * (X + 1) ^ (2 * n + 2) -
        Polynomial.evenRecipLift (2 * n + 3) (Polynomial.Chebyshev.U R (2 * n + 3)) := by
  have hint :
      8 * X * pPoly ℤ n =
        2 * Polynomial.C ((n + 2 : ℕ) : ℤ) * (X + 1) ^ (2 * n + 2) -
          Polynomial.evenRecipLift (2 * n + 3) (Polynomial.Chebyshev.U ℤ (2 * n + 3)) := by
    have h16 := sixteen_mul_X_sq_mul_pPoly_eq ℤ n
    have hU := two_mul_X_mul_evenRecipLift_U ℤ (2 * n + 3)
    rw [show 2 * n + 3 + 1 = 2 * n + 4 by omega] at hU
    push_cast at hU
    have hsub : (X - 1 : ℤ[X]) ^ (2 * n + 4) = (1 - X) ^ (2 * n + 4) := by
      rw [show (X - 1 : ℤ[X]) = -(1 - X) by ring, show 2 * n + 4 = 2 * (n + 2) by omega,
        pow_mul, neg_sq, ← pow_mul]
    have hadd : (X + 1 : ℤ[X]) ^ (2 * n + 4) = (1 + X) ^ (2 * n + 4) := by rw [add_comm]
    have hmul :
        (2 * X : ℤ[X]) * (8 * X * pPoly ℤ n) =
          (2 * X : ℤ[X]) * (2 * Polynomial.C ((n + 2 : ℕ) : ℤ) * (X + 1) ^ (2 * n + 2) -
            Polynomial.evenRecipLift (2 * n + 3) (Polynomial.Chebyshev.U ℤ (2 * n + 3))) := by
      calc (2 * X : ℤ[X]) * (8 * X * pPoly ℤ n)
          = 16 * X ^ 2 * pPoly ℤ n := by ring
        _ = Polynomial.C ((4 * n + 8 : ℕ) : ℤ) * X * (X + 1) ^ (2 * n + 2) -
              ((1 + X) ^ (2 * n + 4) - (1 - X) ^ (2 * n + 4)) := by
            rw [h16, hsub, hadd]; ring
        _ = (2 * X : ℤ[X]) * (2 * Polynomial.C ((n + 2 : ℕ) : ℤ) * (X + 1) ^ (2 * n + 2) -
              Polynomial.evenRecipLift (2 * n + 3) (Polynomial.Chebyshev.U ℤ (2 * n + 3))) := by
            rw [← hU, show ((4 * n + 8 : ℕ) : ℤ) = 4 * ((n + 2 : ℕ) : ℤ) by push_cast; ring,
              map_mul, map_ofNat]
            ring
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) X_ne_zero) hmul
  have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hint
  simpa [pPoly_map, Polynomial.evenRecipLift_map, Polynomial.Chebyshev.map_U,
    Polynomial.C_ofNat] using hmap

/-- Division-free polynomial recurrence over any commutative ring `R`:
`2 p_{n+1}(X) = 2(X + 1)^2 p_n(X) + evenRecipLift (2n + 3) (U_{2n+3})`. -/
theorem two_mul_pPoly_succ_eq_evenRecipLift (R : Type*) [CommRing R] (n : ℕ) :
    2 * pPoly R (n + 1) =
      2 * (X + 1) ^ 2 * pPoly R n +
        Polynomial.evenRecipLift (2 * n + 3) (Polynomial.Chebyshev.U R (2 * n + 3)) := by
  have hrec := pPoly_succ_rec R n
  have h8 := eight_mul_X_mul_pPoly_eq_evenRecipLift R n
  linear_combination 2 * hrec - h8

/-- General field identity connecting `p_n(z)` and `U_{2n+3}(x)` whenever `x ≠ 0` and
`z ^ 2 = 1 - x⁻¹ ^ 2`:
`8 z p_n(z) = 2(n + 2)(1 + z)^{2n+2} - U_{2n+3}(x) / x^{2n+3}`. -/
theorem eight_mul_eval_pPoly_of_sq_eq {K : Type*} [Field K] {x z : K}
    (hx0 : x ≠ 0) (hz : z ^ 2 = 1 - x⁻¹ ^ 2) (n : ℕ) :
    8 * z * (pPoly K n).eval z =
      2 * (n + 2 : K) * (1 + z) ^ (2 * n + 2) -
        (Polynomial.Chebyshev.U K (2 * n + 3)).eval x / x ^ (2 * n + 3) := by
  have hpol := congrArg (Polynomial.eval z) (eight_mul_X_mul_pPoly_eq_evenRecipLift K n)
  have hlift := Polynomial.pow_mul_eval_eq_eval_evenRecipLift
    Polynomial.Chebyshev.U_nat_isEven_of_even Polynomial.Chebyshev.U_nat_isOdd_of_odd
    (natDegree_chebyshevU_le_nat K (2 * n + 3)) (s := x⁻¹) (u := x) (z := z)
    (inv_mul_cancel₀ hx0) (by rw [hz]; ring)
  push_cast at hlift
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_C, eval_pow, eval_add, eval_one,
    Nat.cast_add, Nat.cast_ofNat] at hpol
  rw [hpol, ← hlift, inv_pow, inv_mul_eq_div, add_comm z 1]

/-- Complex identity
`8 √(1 - x⁻²) p_n(√(1 - x⁻²)) = 2(n + 2)(1 + √(1 - x⁻²))^{2n+2} - U_{2n+3}(x) / x^{2n+3}`
for all `x ≠ 0` in `ℂ` and all `n : ℕ`. -/
theorem eight_mul_sqrt_eval_pPoly_complex {x : ℂ} (hx0 : x ≠ 0) (n : ℕ) :
    8 * Complex.sqrt (1 - x⁻¹ ^ 2) * (pPoly ℂ n).eval (Complex.sqrt (1 - x⁻¹ ^ 2)) =
      2 * (n + 2 : ℂ) * (1 + Complex.sqrt (1 - x⁻¹ ^ 2)) ^ (2 * n + 2) -
        (Polynomial.Chebyshev.U ℂ (2 * n + 3)).eval x / x ^ (2 * n + 3) :=
  eight_mul_eval_pPoly_of_sq_eq hx0 (complex_sqrt_sq (1 - x⁻¹ ^ 2)) n

/-- Real identity
`8 √(1 - x⁻²) p_n(√(1 - x⁻²)) = 2(n + 2)(1 + √(1 - x⁻²))^{2n+2} - U_{2n+3}(x) / x^{2n+3}`
for all `x : ℝ` with `1 ≤ |x|` and all `n : ℕ`. -/
theorem eight_mul_sqrt_eval_pPoly_real {x : ℝ} (hx : 1 ≤ |x|) (n : ℕ) :
    8 * Real.sqrt (1 - x⁻¹ ^ 2) * (pPoly ℝ n).eval (Real.sqrt (1 - x⁻¹ ^ 2)) =
      2 * (n + 2 : ℝ) * (1 + Real.sqrt (1 - x⁻¹ ^ 2)) ^ (2 * n + 2) -
        (Polynomial.Chebyshev.U ℝ (2 * n + 3)).eval x / x ^ (2 * n + 3) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hx; norm_num at hx
  have hnonneg : 0 ≤ 1 - x⁻¹ ^ 2 := by
    have hinv : |x⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ hx
    have hsq : x⁻¹ ^ 2 ≤ 1 := by rw [← sq_abs x⁻¹]; nlinarith [abs_nonneg x⁻¹]
    linarith
  exact eight_mul_eval_pPoly_of_sq_eq hx0 (Real.sq_sqrt hnonneg) n

/-- General field identity `4 z p_n(z) = (n + 2)(z + 1)^{2n+2} - (1/2) s^{2n+3} U_{2n+3}(1/s)`
over any field `K` with `2 ≠ 0` whenever `s ≠ 0` and `s ^ 2 = 1 - z ^ 2`. -/
theorem four_mul_eval_pPoly_of_sq_eq {K : Type*} [Field K] [NeZero (2 : K)] {z s : K}
    (hs0 : s ≠ 0) (hs : s ^ 2 = 1 - z ^ 2) (n : ℕ) :
    4 * z * (pPoly K n).eval z =
      (n + 2 : K) * (z + 1) ^ (2 * n + 2) -
        1 / 2 * s ^ (2 * n + 3) * (Polynomial.Chebyshev.U K (2 * n + 3)).eval (1 / s) := by
  have hpol := congrArg (Polynomial.eval z) (eight_mul_X_mul_pPoly_eq_evenRecipLift K n)
  have hlift := Polynomial.Chebyshev.pow_mul_eval_inv_U_eq_eval_evenRecipLift (2 * n + 3) hs0 hs
  push_cast at hlift
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_C, eval_pow, eval_add, eval_one,
    Nat.cast_add, Nat.cast_ofNat] at hpol
  rw [← hlift] at hpol
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  apply mul_left_cancel₀ h2
  calc 2 * (4 * z * (pPoly K n).eval z)
      = 8 * z * (pPoly K n).eval z := by ring
    _ = 2 * (n + 2 : K) * (z + 1) ^ (2 * n + 2) -
          s ^ (2 * n + 3) * (Polynomial.Chebyshev.U K (2 * n + 3)).eval (1 / s) := hpol
    _ = 2 * ((n + 2 : K) * (z + 1) ^ (2 * n + 2) -
          1 / 2 * s ^ (2 * n + 3) * (Polynomial.Chebyshev.U K (2 * n + 3)).eval (1 / s)) := by
        field_simp [h2]

/-- Complex identity
`4 z p_n(z) = (n + 2)(z + 1)^{2n+2} - (1/2) (√(1 - z^2))^{2n+3} U_{2n+3}(1 / √(1 - z^2))`
for all `z : ℂ` with `z ≠ 1` and `z ≠ -1`. -/
theorem four_mul_eval_pPoly_complex {z : ℂ} (hz1 : z ≠ 1) (hzn1 : z ≠ -1) (n : ℕ) :
    4 * z * (pPoly ℂ n).eval z =
      (n + 2 : ℂ) * (z + 1) ^ (2 * n + 2) -
        1 / 2 * Complex.sqrt (1 - z ^ 2) ^ (2 * n + 3) *
          (Polynomial.Chebyshev.U ℂ (2 * n + 3)).eval (1 / Complex.sqrt (1 - z ^ 2)) :=
  four_mul_eval_pPoly_of_sq_eq (complex_sqrt_ne_zero (one_sub_sq_ne_zero hz1 hzn1))
    (complex_sqrt_sq (1 - z ^ 2)) n

/-- Real identity
`4 z p_n(z) = (n + 2)(z + 1)^{2n+2} - (1/2) (√(1 - z^2))^{2n+3} U_{2n+3}(1 / √(1 - z^2))`
for all `z : ℝ` with `|z| < 1`. -/
theorem four_mul_eval_pPoly_real {z : ℝ} (hz : |z| < 1) (n : ℕ) :
    4 * z * (pPoly ℝ n).eval z =
      (n + 2 : ℝ) * (z + 1) ^ (2 * n + 2) -
        1 / 2 * Real.sqrt (1 - z ^ 2) ^ (2 * n + 3) *
          (Polynomial.Chebyshev.U ℝ (2 * n + 3)).eval (1 / Real.sqrt (1 - z ^ 2)) := by
  have hpos : 0 < 1 - z ^ 2 := by
    have hsq : z ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg z]
    linarith
  exact four_mul_eval_pPoly_of_sq_eq (Real.sqrt_pos.mpr hpos).ne' (Real.sq_sqrt hpos.le) n

/-- General field recurrence `p_{n+1}(z) = (z + 1)^2 p_n(z) + (1/2) s^{2n+3} U_{2n+3}(1/s)`
over any field `K` with `2 ≠ 0` whenever `s ≠ 0` and `s ^ 2 = 1 - z ^ 2`. -/
theorem eval_pPoly_succ_of_sq_eq {K : Type*} [Field K] [NeZero (2 : K)] {z s : K}
    (hs0 : s ≠ 0) (hs : s ^ 2 = 1 - z ^ 2) (n : ℕ) :
    (pPoly K (n + 1)).eval z =
      (z + 1) ^ 2 * (pPoly K n).eval z +
        1 / 2 * s ^ (2 * n + 3) * (Polynomial.Chebyshev.U K (2 * n + 3)).eval (1 / s) := by
  have hpol := congrArg (Polynomial.eval z) (two_mul_pPoly_succ_eq_evenRecipLift K n)
  have hlift := Polynomial.Chebyshev.pow_mul_eval_inv_U_eq_eval_evenRecipLift (2 * n + 3) hs0 hs
  push_cast at hlift
  simp only [eval_add, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one] at hpol
  rw [← hlift] at hpol
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  apply mul_left_cancel₀ h2
  calc 2 * (pPoly K (n + 1)).eval z
      = 2 * (z + 1) ^ 2 * (pPoly K n).eval z +
          s ^ (2 * n + 3) * (Polynomial.Chebyshev.U K (2 * n + 3)).eval (1 / s) := hpol
    _ = 2 * ((z + 1) ^ 2 * (pPoly K n).eval z +
          1 / 2 * s ^ (2 * n + 3) * (Polynomial.Chebyshev.U K (2 * n + 3)).eval (1 / s)) := by
        field_simp [h2]

/-- Complex recurrence
`p_{n+1}(z) = (z + 1)^2 p_n(z) + (1/2) (√(1 - z^2))^{2n+3} U_{2n+3}(1 / √(1 - z^2))`
valid for all `n : ℕ` and all `z : ℂ` with `z ≠ 1` and `z ≠ -1`. -/
theorem eval_pPoly_succ_complex {z : ℂ} (hz1 : z ≠ 1) (hzn1 : z ≠ -1) (n : ℕ) :
    (pPoly ℂ (n + 1)).eval z =
      (z + 1) ^ 2 * (pPoly ℂ n).eval z +
        1 / 2 * Complex.sqrt (1 - z ^ 2) ^ (2 * n + 3) *
          (Polynomial.Chebyshev.U ℂ (2 * n + 3)).eval (1 / Complex.sqrt (1 - z ^ 2)) :=
  eval_pPoly_succ_of_sq_eq (complex_sqrt_ne_zero (one_sub_sq_ne_zero hz1 hzn1))
    (complex_sqrt_sq (1 - z ^ 2)) n

/-- Real recurrence
`p_{n+1}(z) = (z + 1)^2 p_n(z) + (1/2) (√(1 - z^2))^{2n+3} U_{2n+3}(1 / √(1 - z^2))`
valid for all `n : ℕ` and all `z : ℝ` with `|z| < 1`. -/
theorem eval_pPoly_succ_real {z : ℝ} (hz : |z| < 1) (n : ℕ) :
    (pPoly ℝ (n + 1)).eval z =
      (z + 1) ^ 2 * (pPoly ℝ n).eval z +
        1 / 2 * Real.sqrt (1 - z ^ 2) ^ (2 * n + 3) *
          (Polynomial.Chebyshev.U ℝ (2 * n + 3)).eval (1 / Real.sqrt (1 - z ^ 2)) := by
  have hpos : 0 < 1 - z ^ 2 := by
    have hsq : z ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg z]
    linarith
  exact eval_pPoly_succ_of_sq_eq (Real.sqrt_pos.mpr hpos).ne' (Real.sq_sqrt hpos.le) n

/-- Sharpness of `z ≠ ±1` (and `|z| < 1`) in `eval_pPoly_succ_complex` and `eval_pPoly_succ_real`
for every `n : ℕ`: at both `z = 1` and `z = -1`, `√(1 - z^2) = 0` kills the Chebyshev correction
term, causing the formula to fail for every `n : ℕ`. -/
theorem eval_pPoly_succ_sqrt_sharpness_at_pm_one (n : ℕ) :
    (pPoly ℂ (n + 1)).eval 1 ≠
        (1 + 1 : ℂ) ^ 2 * (pPoly ℂ n).eval 1 +
          1 / 2 * Complex.sqrt (1 - (1 : ℂ) ^ 2) ^ (2 * n + 3) *
            (Polynomial.Chebyshev.U ℂ (2 * n + 3)).eval (1 / Complex.sqrt (1 - (1 : ℂ) ^ 2)) ∧
      (pPoly ℂ (n + 1)).eval (-1) ≠
        (-1 + 1 : ℂ) ^ 2 * (pPoly ℂ n).eval (-1) +
          1 / 2 * Complex.sqrt (1 - (-1 : ℂ) ^ 2) ^ (2 * n + 3) *
            (Polynomial.Chebyshev.U ℂ (2 * n + 3)).eval (1 / Complex.sqrt (1 - (-1 : ℂ) ^ 2)) ∧
      (pPoly ℝ (n + 1)).eval 1 ≠
        (1 + 1 : ℝ) ^ 2 * (pPoly ℝ n).eval 1 +
          1 / 2 * Real.sqrt (1 - (1 : ℝ) ^ 2) ^ (2 * n + 3) *
            (Polynomial.Chebyshev.U ℝ (2 * n + 3)).eval (1 / Real.sqrt (1 - (1 : ℝ) ^ 2)) ∧
      (pPoly ℝ (n + 1)).eval (-1) ≠
        (-1 + 1 : ℝ) ^ 2 * (pPoly ℝ n).eval (-1) +
          1 / 2 * Real.sqrt (1 - (-1 : ℝ) ^ 2) ^ (2 * n + 3) *
            (Polynomial.Chebyshev.U ℝ (2 * n + 3)).eval (1 / Real.sqrt (1 - (-1 : ℝ) ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eval_one_pPoly, eval_one_pPoly, one_pow, sub_self, Complex.sqrt_zero,
      zero_pow (by omega), mul_zero, zero_mul, add_zero]
    intro heq
    have h2 : (2 : ℂ) ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hpow : (1 + 1 : ℂ) ^ 2 * ((n + 1 : ℂ) * (2 : ℂ) ^ (2 * n)) =
        (n + 1 : ℂ) * (2 : ℂ) ^ (2 * (n + 1)) := by
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add]; ring
    rw [hpow, Nat.cast_add, Nat.cast_one] at heq
    have hcancel := mul_right_cancel₀ h2 heq
    exact one_ne_zero (by linear_combination hcancel)
  · rw [eval_neg_one_pPoly, show (1 - (-1 : ℂ) ^ 2) = 0 by norm_num, Complex.sqrt_zero,
      zero_pow (by omega), neg_add_cancel, zero_pow two_ne_zero, zero_mul, mul_zero, zero_mul,
      add_zero]
    exact pow_ne_zero _ two_ne_zero
  · rw [eval_one_pPoly, eval_one_pPoly, one_pow, sub_self, Real.sqrt_zero,
      zero_pow (by omega), mul_zero, zero_mul, add_zero]
    intro heq
    have h2 : (2 : ℝ) ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hpow : (1 + 1 : ℝ) ^ 2 * ((n + 1 : ℝ) * (2 : ℝ) ^ (2 * n)) =
        (n + 1 : ℝ) * (2 : ℝ) ^ (2 * (n + 1)) := by
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add]; ring
    rw [hpow, Nat.cast_add, Nat.cast_one] at heq
    have hcancel := mul_right_cancel₀ h2 heq
    linarith
  · rw [eval_neg_one_pPoly, show (1 - (-1 : ℝ) ^ 2) = 0 by norm_num, Real.sqrt_zero,
      zero_pow (by omega), neg_add_cancel, zero_pow two_ne_zero, zero_mul, mul_zero, zero_mul,
      add_zero]
    positivity

end Proposition32

/-! ### Lemma 3.3: Symmetric Combinations `p_n(z) + p_n(-z)` and `p_n(z) - p_n(-z)` -/
section Lemma33

/-- Negated-argument evaluation identity
`-8 z p_n(-z) = 2(n + 2)(1 - z)^{2n+2} - ((1 + z)^{2n+4} - (1 - z)^{2n+4}) / (2z)`
over any field `K` with `2 ≠ 0` and `z ≠ 0`. -/
theorem neg_eight_mul_eval_neg_pPoly_eq {K : Type*} [Field K] [NeZero (2 : K)] {z : K}
    (hz : z ≠ 0) (n : ℕ) :
    -8 * z * (pPoly K n).eval (-z) =
      2 * (n + 2 : K) * (1 - z) ^ (2 * n + 2) -
        ((1 + z) ^ (2 * n + 4) - (1 - z) ^ (2 * n + 4)) / (2 * z) := by
  have h := eight_mul_eval_pPoly_eq (neg_ne_zero.mpr hz) n
  have h2z : 2 * z ≠ 0 := mul_ne_zero (NeZero.ne (2 : K)) hz
  rw [show 8 * -z * (pPoly K n).eval (-z) = -8 * z * (pPoly K n).eval (-z) by ring,
    show (-z + 1 : K) = 1 - z by ring, show (1 + -z : K) = 1 - z by ring,
    show (1 - -z : K) = 1 + z by ring] at h
  rw [h]
  field_simp [h2z]
  ring

/-- Cleared polynomial identity
`4 X (p_n(X) + p_n(-X)) = (n + 2)((1 + X)^{2n+2} - (1 - X)^{2n+2})`
over any commutative ring `R`. -/
theorem four_mul_X_mul_pPoly_add_comp_neg (R : Type*) [CommRing R] (n : ℕ) :
    4 * X * (pPoly R n + (pPoly R n).comp (-X)) =
      Polynomial.C ((n + 2 : ℕ) : R) * ((1 + X) ^ (2 * n + 2) - (1 - X) ^ (2 * n + 2)) := by
  have hint :
      4 * X * (pPoly ℤ n + (pPoly ℤ n).comp (-X)) =
        Polynomial.C ((n + 2 : ℕ) : ℤ) * ((1 + X) ^ (2 * n + 2) - (1 - X) ^ (2 * n + 2)) := by
    have hpos := sixteen_mul_X_sq_mul_pPoly_one_add ℤ n
    have hneg := sixteen_mul_X_sq_mul_pPoly_comp_neg_eq ℤ n
    have hmul :
        (4 * X : ℤ[X]) * (4 * X * (pPoly ℤ n + (pPoly ℤ n).comp (-X))) =
          (4 * X : ℤ[X]) *
            (Polynomial.C ((n + 2 : ℕ) : ℤ) * ((1 + X) ^ (2 * n + 2) - (1 - X) ^ (2 * n + 2))) := by
      calc (4 * X : ℤ[X]) * (4 * X * (pPoly ℤ n + (pPoly ℤ n).comp (-X)))
          = 16 * X ^ 2 * pPoly ℤ n + 16 * X ^ 2 * (pPoly ℤ n).comp (-X) := by ring
        _ = Polynomial.C ((4 * n + 8 : ℕ) : ℤ) * X *
              ((1 + X) ^ (2 * n + 2) - (1 - X) ^ (2 * n + 2)) := by
            rw [hpos, hneg]; ring
        _ = (4 * X : ℤ[X]) * (Polynomial.C ((n + 2 : ℕ) : ℤ) *
              ((1 + X) ^ (2 * n + 2) - (1 - X) ^ (2 * n + 2))) := by
            rw [show ((4 * n + 8 : ℕ) : ℤ) = 4 * ((n + 2 : ℕ) : ℤ) by push_cast; ring,
              map_mul, map_ofNat]
            ring
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) X_ne_zero) hmul
  have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hint
  simpa [pPoly_map, Polynomial.map_comp, Polynomial.C_ofNat] using hmap

/-- Scaled cleared polynomial identity
`8 X (p_n(X) + p_n(-X)) = 2(n + 2)((1 + X)^{2n+2} - (1 - X)^{2n+2})`
over any commutative ring `R`. -/
theorem eight_mul_X_mul_pPoly_add_comp_neg (R : Type*) [CommRing R] (n : ℕ) :
    8 * X * (pPoly R n + (pPoly R n).comp (-X)) =
      2 * Polynomial.C ((n + 2 : ℕ) : R) * ((1 + X) ^ (2 * n + 2) - (1 - X) ^ (2 * n + 2)) := by
  linear_combination 2 * four_mul_X_mul_pPoly_add_comp_neg R n

/-- Even-part evaluation identity
`p_n(z) + p_n(-z) = (n + 2) * (((1 + z)^{2n+2} - (1 - z)^{2n+2}) / (4z))`
over any field `K` with `2 ≠ 0` and `z ≠ 0`. -/
theorem eval_pPoly_add_eval_neg {K : Type*} [Field K] [NeZero (2 : K)] {z : K} (hz : z ≠ 0)
    (n : ℕ) :
    (pPoly K n).eval z + (pPoly K n).eval (-z) =
      (n + 2 : K) * (((1 + z) ^ (2 * n + 2) - (1 - z) ^ (2 * n + 2)) / (4 * z)) := by
  have h4z : 4 * z ≠ 0 := mul_ne_zero ne_zero_four hz
  have hev := congrArg (Polynomial.eval z) (four_mul_X_mul_pPoly_add_comp_neg K n)
  simp only [eval_mul, eval_ofNat, eval_X, eval_add, eval_comp, eval_neg, eval_C, eval_sub,
    eval_pow, eval_one, Nat.cast_add, Nat.cast_ofNat] at hev
  rw [mul_div_assoc', eq_div_iff h4z, mul_comm]
  exact hev

/-- Polynomial degree-shift identity
`(1 + X)^{2n+4} - (1 - X)^{2n+4} = (1 - X^2)^2 ((1 + X)^{2n} - (1 - X)^{2n}) +
  4 X ((1 + X)^{2n+2} + (1 - X)^{2n+2})`
over any commutative ring `R`. -/
theorem one_add_X_pow_sub_one_sub_X_pow_four (R : Type*) [CommRing R] (n : ℕ) :
    (1 + X : R[X]) ^ (2 * n + 4) - (1 - X) ^ (2 * n + 4) =
      (1 - X ^ 2) ^ 2 * ((1 + X) ^ (2 * n) - (1 - X) ^ (2 * n)) +
        4 * X * ((1 + X) ^ (2 * n + 2) + (1 - X) ^ (2 * n + 2)) := by
  rw [show 2 * n + 4 = 2 * n + 2 + 2 by omega, pow_add (1 + X : R[X]) (2 * n + 2) 2,
    pow_add (1 - X : R[X]) (2 * n + 2) 2, pow_add (1 + X : R[X]) (2 * n) 2,
    pow_add (1 - X : R[X]) (2 * n) 2]
  ring

/-- Element-level degree-shift identity
`(1 + z)^{2n+4} - (1 - z)^{2n+4} = (1 - z^2)^2 ((1 + z)^{2n} - (1 - z)^{2n}) +
  4 z ((1 + z)^{2n+2} + (1 - z)^{2n+2})`
over any commutative ring `R`. -/
theorem one_add_pow_sub_one_sub_pow_four {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (1 + z) ^ (2 * n + 4) - (1 - z) ^ (2 * n + 4) =
      (1 - z ^ 2) ^ 2 * ((1 + z) ^ (2 * n) - (1 - z) ^ (2 * n)) +
        4 * z * ((1 + z) ^ (2 * n + 2) + (1 - z) ^ (2 * n + 2)) := by
  rw [show 2 * n + 4 = 2 * n + 2 + 2 by omega, pow_add (1 + z) (2 * n + 2) 2,
    pow_add (1 - z) (2 * n + 2) 2, pow_add (1 + z) (2 * n) 2, pow_add (1 - z) (2 * n) 2]
  ring

/-- Cleared polynomial identity
`8 X^2 (p_n(X) - p_n(-X)) = 2 n X ((1 + X)^{2n+2} + (1 - X)^{2n+2}) -
  (1 - X^2)^2 ((1 + X)^{2n} - (1 - X)^{2n})`
over any commutative ring `R`. -/
theorem eight_mul_X_sq_mul_pPoly_sub_comp_neg (R : Type*) [CommRing R] (n : ℕ) :
    8 * X ^ 2 * (pPoly R n - (pPoly R n).comp (-X)) =
      2 * Polynomial.C (n : R) * X * ((1 + X) ^ (2 * n + 2) + (1 - X) ^ (2 * n + 2)) -
        (1 - X ^ 2) ^ 2 * ((1 + X) ^ (2 * n) - (1 - X) ^ (2 * n)) := by
  have hint :
      8 * X ^ 2 * (pPoly ℤ n - (pPoly ℤ n).comp (-X)) =
        2 * Polynomial.C (n : ℤ) * X * ((1 + X) ^ (2 * n + 2) + (1 - X) ^ (2 * n + 2)) -
          (1 - X ^ 2) ^ 2 * ((1 + X) ^ (2 * n) - (1 - X) ^ (2 * n)) := by
    have hpos := sixteen_mul_X_sq_mul_pPoly_one_add ℤ n
    have hneg := sixteen_mul_X_sq_mul_pPoly_comp_neg_eq ℤ n
    have hshift := one_add_X_pow_sub_one_sub_X_pow_four ℤ n
    have hmul :
        (2 : ℤ[X]) * (8 * X ^ 2 * (pPoly ℤ n - (pPoly ℤ n).comp (-X))) =
          (2 : ℤ[X]) * (2 * Polynomial.C (n : ℤ) * X *
              ((1 + X) ^ (2 * n + 2) + (1 - X) ^ (2 * n + 2)) -
            (1 - X ^ 2) ^ 2 * ((1 + X) ^ (2 * n) - (1 - X) ^ (2 * n))) := by
      calc (2 : ℤ[X]) * (8 * X ^ 2 * (pPoly ℤ n - (pPoly ℤ n).comp (-X)))
          = 16 * X ^ 2 * pPoly ℤ n - 16 * X ^ 2 * (pPoly ℤ n).comp (-X) := by ring
        _ = Polynomial.C ((4 * n + 8 : ℕ) : ℤ) * X *
              ((1 + X) ^ (2 * n + 2) + (1 - X) ^ (2 * n + 2)) -
              2 * ((1 + X) ^ (2 * n + 4) - (1 - X) ^ (2 * n + 4)) := by
            rw [hpos, hneg]; ring
        _ = (2 : ℤ[X]) * (2 * Polynomial.C (n : ℤ) * X *
              ((1 + X) ^ (2 * n + 2) + (1 - X) ^ (2 * n + 2)) -
            (1 - X ^ 2) ^ 2 * ((1 + X) ^ (2 * n) - (1 - X) ^ (2 * n))) := by
            rw [hshift, show ((4 * n + 8 : ℕ) : ℤ) = 4 * (n : ℤ) + 8 by push_cast; ring,
              map_add, map_mul, map_ofNat, Polynomial.C_ofNat]
            ring
    exact mul_left_cancel₀ (by norm_num) hmul
  have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hint
  simpa [pPoly_map, Polynomial.map_comp] using hmap

/-- Odd-part evaluation identity
`p_n(z) - p_n(-z) = (n / (4z))((1 + z)^{2n+2} + (1 - z)^{2n+2}) -
  ((1 - z^2)^2 / (8 z^2))((1 + z)^{2n} - (1 - z)^{2n})`
over any field `K` with `2 ≠ 0` and `z ≠ 0`. -/
theorem eval_pPoly_sub_eval_neg {K : Type*} [Field K] [NeZero (2 : K)] {z : K} (hz : z ≠ 0)
    (n : ℕ) :
    (pPoly K n).eval z - (pPoly K n).eval (-z) =
      (n : K) / (4 * z) * ((1 + z) ^ (2 * n + 2) + (1 - z) ^ (2 * n + 2)) -
        (1 - z ^ 2) ^ 2 / (8 * z ^ 2) * ((1 + z) ^ (2 * n) - (1 - z) ^ (2 * n)) := by
  have h8z2 : 8 * z ^ 2 ≠ 0 := mul_ne_zero ne_zero_eight (pow_ne_zero 2 hz)
  have hev := congrArg (Polynomial.eval z) (eight_mul_X_sq_mul_pPoly_sub_comp_neg K n)
  simp only [eval_mul, eval_ofNat, eval_pow, eval_X, eval_sub, eval_comp, eval_neg, eval_C,
    eval_add, eval_one] at hev
  apply mul_left_cancel₀ h8z2
  rw [hev]
  field_simp [ne_zero_four, ne_zero_eight, hz]
  ring

end Lemma33

/-! ### Proposition 3.4: Chebyshev Representations of `p_n(√(x^2 - 1)/x) ± p_n(-√(x^2 - 1)/x)` -/
section Proposition34

/-- Division-free polynomial homogenization identity over any commutative ring `R`:
`2 (p_n(X) + p_n(-X)) = (n + 2) * evenRecipLift (2n + 1) (U_{2n+1})`. -/
theorem two_mul_pPoly_add_comp_neg_eq_evenRecipLift (R : Type*) [CommRing R] (n : ℕ) :
    2 * (pPoly R n + (pPoly R n).comp (-X)) =
      Polynomial.C ((n + 2 : ℕ) : R) *
        Polynomial.evenRecipLift (2 * n + 1) (Polynomial.Chebyshev.U R (2 * n + 1)) := by
  have hint :
      2 * (pPoly ℤ n + (pPoly ℤ n).comp (-X)) =
        Polynomial.C ((n + 2 : ℕ) : ℤ) *
          Polynomial.evenRecipLift (2 * n + 1) (Polynomial.Chebyshev.U ℤ (2 * n + 1)) := by
    have h4 := four_mul_X_mul_pPoly_add_comp_neg ℤ n
    have hU := two_mul_X_mul_evenRecipLift_U ℤ (2 * n + 1)
    rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega] at hU
    push_cast at hU
    have hmul :
        (2 * X : ℤ[X]) * (2 * (pPoly ℤ n + (pPoly ℤ n).comp (-X))) =
          (2 * X : ℤ[X]) * (Polynomial.C ((n + 2 : ℕ) : ℤ) *
            Polynomial.evenRecipLift (2 * n + 1) (Polynomial.Chebyshev.U ℤ (2 * n + 1))) := by
      calc (2 * X : ℤ[X]) * (2 * (pPoly ℤ n + (pPoly ℤ n).comp (-X)))
          = 4 * X * (pPoly ℤ n + (pPoly ℤ n).comp (-X)) := by ring
        _ = Polynomial.C ((n + 2 : ℕ) : ℤ) * ((1 + X) ^ (2 * n + 2) - (1 - X) ^ (2 * n + 2)) := h4
        _ = (2 * X : ℤ[X]) * (Polynomial.C ((n + 2 : ℕ) : ℤ) *
              Polynomial.evenRecipLift (2 * n + 1) (Polynomial.Chebyshev.U ℤ (2 * n + 1))) := by
            rw [← hU]; ring
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) X_ne_zero) hmul
  have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hint
  simpa [pPoly_map, Polynomial.map_comp, Polynomial.evenRecipLift_map,
    Polynomial.Chebyshev.map_U, Polynomial.C_ofNat] using hmap

/-- Division-free polynomial homogenization identity for all `n : ℕ` over any commutative ring `R`:
`4 X (p_n(X) - p_n(-X)) = 2 n * evenRecipLift (2n + 2) (T_{2n+2}) -
  (1 - X^2)^2 * evenRecipLift (2n - 1) (U_{2n-1})`,
using the integer-indexed `U R (2 * (n : ℤ) - 1)` so that `n = 0` holds via `U_{-1} = 0`. -/
theorem four_mul_X_mul_pPoly_sub_comp_neg_eq_evenRecipLift (R : Type*) [CommRing R] (n : ℕ) :
    4 * X * (pPoly R n - (pPoly R n).comp (-X)) =
      2 * Polynomial.C (n : R) *
          Polynomial.evenRecipLift (2 * n + 2) (Polynomial.Chebyshev.T R (2 * n + 2)) -
        (1 - X ^ 2) ^ 2 *
          Polynomial.evenRecipLift (2 * n - 1) (Polynomial.Chebyshev.U R (2 * (n : ℤ) - 1)) := by
  rcases n with _ | m
  · simp [pPoly_zero]
  · have hint :
        4 * X * (pPoly ℤ (m + 1) - (pPoly ℤ (m + 1)).comp (-X)) =
          2 * Polynomial.C ((m + 1 : ℕ) : ℤ) *
              Polynomial.evenRecipLift (2 * (m + 1) + 2)
                (Polynomial.Chebyshev.T ℤ (2 * (m + 1) + 2)) -
            (1 - X ^ 2) ^ 2 *
              Polynomial.evenRecipLift (2 * m + 1) (Polynomial.Chebyshev.U ℤ (2 * m + 1)) := by
      have h8 := eight_mul_X_sq_mul_pPoly_sub_comp_neg ℤ (m + 1)
      have hT := two_mul_evenRecipLift_T ℤ (2 * (m + 1) + 2)
      have hU := two_mul_X_mul_evenRecipLift_U ℤ (2 * m + 1)
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at hU
      push_cast at hT hU
      have hmul :
          (2 * X : ℤ[X]) * (4 * X * (pPoly ℤ (m + 1) - (pPoly ℤ (m + 1)).comp (-X))) =
            (2 * X : ℤ[X]) * (2 * Polynomial.C ((m + 1 : ℕ) : ℤ) *
                Polynomial.evenRecipLift (2 * (m + 1) + 2)
                  (Polynomial.Chebyshev.T ℤ (2 * (m + 1) + 2)) -
              (1 - X ^ 2) ^ 2 *
                Polynomial.evenRecipLift (2 * m + 1) (Polynomial.Chebyshev.U ℤ (2 * m + 1))) := by
        calc (2 * X : ℤ[X]) * (4 * X * (pPoly ℤ (m + 1) - (pPoly ℤ (m + 1)).comp (-X)))
            = 8 * X ^ 2 * (pPoly ℤ (m + 1) - (pPoly ℤ (m + 1)).comp (-X)) := by ring
          _ = 2 * Polynomial.C ((m + 1 : ℕ) : ℤ) * X *
                ((1 + X) ^ (2 * (m + 1) + 2) + (1 - X) ^ (2 * (m + 1) + 2)) -
              (1 - X ^ 2) ^ 2 * ((1 + X) ^ (2 * (m + 1)) - (1 - X) ^ (2 * (m + 1))) := h8
          _ = (2 * X : ℤ[X]) * (2 * Polynomial.C ((m + 1 : ℕ) : ℤ) *
                Polynomial.evenRecipLift (2 * (m + 1) + 2)
                  (Polynomial.Chebyshev.T ℤ (2 * (m + 1) + 2)) -
              (1 - X ^ 2) ^ 2 *
                Polynomial.evenRecipLift (2 * m + 1) (Polynomial.Chebyshev.U ℤ (2 * m + 1))) := by
            rw [← hT, ← hU]; ring
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num) X_ne_zero) hmul
    have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hint
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * ((m + 1 : ℕ) : ℤ) - 1 = ((2 * m + 1 : ℕ) : ℤ) by omega]
    simpa [pPoly_map, Polynomial.map_comp, Polynomial.evenRecipLift_map,
      Polynomial.Chebyshev.map_T, Polynomial.Chebyshev.map_U, Polynomial.C_ofNat] using hmap

/-- General field identity `p_n(w / x) + p_n(-(w / x)) = (n + 2) U_{2n+1}(x) / (2 x^{2n+1})`
over any field `K` with `2 ≠ 0` whenever `x ≠ 0` and `w ^ 2 = x ^ 2 - 1`. -/
theorem eval_pPoly_add_eval_neg_of_sq_eq {K : Type*} [Field K] [NeZero (2 : K)] {x w : K}
    (hx0 : x ≠ 0) (hw : w ^ 2 = x ^ 2 - 1) (n : ℕ) :
    (pPoly K n).eval (w / x) + (pPoly K n).eval (-(w / x)) =
      (n + 2 : K) * (Polynomial.Chebyshev.U K (2 * n + 1)).eval x / (2 * x ^ (2 * n + 1)) := by
  have hs : (x⁻¹) ^ 2 = 1 - (w / x) ^ 2 := by
    rw [div_pow, hw]
    field_simp [hx0]
    ring
  have hlift := Polynomial.pow_mul_eval_eq_eval_evenRecipLift
    Polynomial.Chebyshev.U_nat_isEven_of_even Polynomial.Chebyshev.U_nat_isOdd_of_odd
    (natDegree_chebyshevU_le_nat K (2 * n + 1)) (s := x⁻¹) (u := x) (z := w / x)
    (inv_mul_cancel₀ hx0) hs
  push_cast at hlift
  have hpol := congrArg (Polynomial.eval (w / x))
    (two_mul_pPoly_add_comp_neg_eq_evenRecipLift K n)
  simp only [eval_mul, eval_ofNat, eval_add, eval_comp, eval_neg, eval_X, eval_C,
    Nat.cast_add, Nat.cast_ofNat] at hpol
  rw [← hlift, inv_pow] at hpol
  have hden : 2 * x ^ (2 * n + 1) ≠ 0 :=
    mul_ne_zero (NeZero.ne (2 : K)) (pow_ne_zero _ hx0)
  rw [eq_div_iff hden]
  calc ((pPoly K n).eval (w / x) + (pPoly K n).eval (-(w / x))) * (2 * x ^ (2 * n + 1))
      = 2 * ((pPoly K n).eval (w / x) + (pPoly K n).eval (-(w / x))) * x ^ (2 * n + 1) := by ring
    _ = (n + 2 : K) * ((x ^ (2 * n + 1))⁻¹ *
          (Polynomial.Chebyshev.U K (2 * n + 1)).eval x) * x ^ (2 * n + 1) := by rw [hpol]
    _ = (n + 2 : K) * (Polynomial.Chebyshev.U K (2 * n + 1)).eval x *
          ((x ^ (2 * n + 1))⁻¹ * x ^ (2 * n + 1)) := by ring
    _ = (n + 2 : K) * (Polynomial.Chebyshev.U K (2 * n + 1)).eval x := by
        rw [inv_mul_cancel₀ (pow_ne_zero _ hx0), mul_one]

/-- Complex Chebyshev second-kind identity
`p_n(√(x^2 - 1)/x) + p_n(-√(x^2 - 1)/x) = (n + 2) U_{2n+1}(x) / (2 x^{2n+1})`
valid for all `n : ℕ` and all `x ≠ 0` in `ℂ`. -/
theorem eval_pPoly_add_eval_neg_sqrt_complex {x : ℂ} (hx0 : x ≠ 0) (n : ℕ) :
    (pPoly ℂ n).eval (Complex.sqrt (x ^ 2 - 1) / x) +
        (pPoly ℂ n).eval (-(Complex.sqrt (x ^ 2 - 1) / x)) =
      (n + 2 : ℂ) * (Polynomial.Chebyshev.U ℂ (2 * n + 1)).eval x / (2 * x ^ (2 * n + 1)) :=
  eval_pPoly_add_eval_neg_of_sq_eq hx0 (complex_sqrt_sq (x ^ 2 - 1)) n

/-- Real Chebyshev second-kind identity
`p_n(√(x^2 - 1)/x) + p_n(-√(x^2 - 1)/x) = (n + 2) U_{2n+1}(x) / (2 x^{2n+1})`
valid for all `n : ℕ` and all `x : ℝ` with `1 ≤ |x|`. -/
theorem eval_pPoly_add_eval_neg_sqrt_real {x : ℝ} (hx : 1 ≤ |x|) (n : ℕ) :
    (pPoly ℝ n).eval (Real.sqrt (x ^ 2 - 1) / x) +
        (pPoly ℝ n).eval (-(Real.sqrt (x ^ 2 - 1) / x)) =
      (n + 2 : ℝ) * (Polynomial.Chebyshev.U ℝ (2 * n + 1)).eval x / (2 * x ^ (2 * n + 1)) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hx; norm_num at hx
  have hx2 : 0 ≤ x ^ 2 - 1 := by
    have h1 : (1 : ℝ) ≤ |x| ^ 2 := by nlinarith [abs_nonneg x]
    rw [sq_abs] at h1; linarith
  exact eval_pPoly_add_eval_neg_of_sq_eq hx0 (Real.sq_sqrt hx2) n

/-- Sharpness witness for `eval_pPoly_add_eval_neg_sqrt_real`: when `|x| < 1` in `ℝ`
(specifically at `x = 1 / 2` and `n = 1`), `Real.sqrt (x ^ 2 - 1) = 0` yields `6 ≠ -12`. -/
theorem eval_pPoly_add_eval_neg_sqrt_real_sharpness :
    (pPoly ℝ 1).eval (Real.sqrt ((1 / 2 : ℝ) ^ 2 - 1) / (1 / 2)) +
        (pPoly ℝ 1).eval (-(Real.sqrt ((1 / 2 : ℝ) ^ 2 - 1) / (1 / 2))) ≠
      (1 + 2 : ℝ) * (Polynomial.Chebyshev.U ℝ (2 * 1 + 1)).eval (1 / 2) /
        (2 * (1 / 2 : ℝ) ^ (2 * 1 + 1)) := by
  have hU3 : Polynomial.Chebyshev.U ℝ 3 = 8 * X ^ 3 - 4 * X := by
    have h2 := Polynomial.Chebyshev.U_two ℝ
    have h3 := Polynomial.Chebyshev.U_add_two ℝ 1
    norm_num at h3
    rw [h3, h2]; ring
  rw [pPoly_one, Real.sqrt_eq_zero_of_nonpos (by norm_num)]
  norm_num [hU3]

/-- General field identity
`p_n(w / x) - p_n(-(w / x)) = (2 n x T_{2n+2}(x) - U_{2n-1}(x)) / (4 x^{2n+2} w)`
valid for all `n : ℕ` (with integer-indexed `U_{2n-1}`) over any field `K` with `2 ≠ 0` whenever
`x ≠ 0`, `w ≠ 0`, and `w ^ 2 = x ^ 2 - 1`. -/
theorem eval_pPoly_sub_eval_neg_of_sq_eq {K : Type*} [Field K] [NeZero (2 : K)] {x w : K}
    (hx0 : x ≠ 0) (hw0 : w ≠ 0) (hw : w ^ 2 = x ^ 2 - 1) (n : ℕ) :
    (pPoly K n).eval (w / x) - (pPoly K n).eval (-(w / x)) =
      (2 * (n : K) * x * (Polynomial.Chebyshev.T K (2 * n + 2)).eval x -
          (Polynomial.Chebyshev.U K (2 * (n : ℤ) - 1)).eval x) /
        (4 * x ^ (2 * n + 2) * w) := by
  have hs : (x⁻¹) ^ 2 = 1 - (w / x) ^ 2 := by
    rw [div_pow, hw]
    field_simp [hx0]
    ring
  have hT := Polynomial.pow_mul_eval_eq_eval_evenRecipLift
    Polynomial.Chebyshev.T_nat_isEven_of_even Polynomial.Chebyshev.T_nat_isOdd_of_odd
    (natDegree_chebyshevT_le_nat K (2 * n + 2))
    (s := x⁻¹) (u := x) (z := w / x) (inv_mul_cancel₀ hx0) hs
  push_cast at hT
  have hU_term :
      (1 - (w / x) ^ 2) ^ 2 *
          (Polynomial.evenRecipLift (2 * n - 1)
            (Polynomial.Chebyshev.U K (2 * (n : ℤ) - 1))).eval (w / x) =
        (Polynomial.Chebyshev.U K (2 * (n : ℤ) - 1)).eval x / x ^ (2 * n + 3) := by
    rcases n with _ | m
    · simp
    · rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
        show 2 * ((m + 1 : ℕ) : ℤ) - 1 = ((2 * m + 1 : ℕ) : ℤ) by omega]
      have hU := Polynomial.pow_mul_eval_eq_eval_evenRecipLift
        Polynomial.Chebyshev.U_nat_isEven_of_even Polynomial.Chebyshev.U_nat_isOdd_of_odd
        (natDegree_chebyshevU_le_nat K (2 * m + 1)) (s := x⁻¹) (u := x) (z := w / x)
        (inv_mul_cancel₀ hx0) hs
      rw [← hU, ← hs, ← pow_mul, ← mul_assoc, ← pow_add,
        show 2 * 2 + (2 * m + 1) = 2 * (m + 1) + 3 by omega, inv_pow, inv_mul_eq_div]
  have hpol := congrArg (Polynomial.eval (w / x))
    (four_mul_X_mul_pPoly_sub_comp_neg_eq_evenRecipLift K n)
  simp only [eval_mul, eval_ofNat, eval_X, eval_sub, eval_comp, eval_neg, eval_C,
    eval_pow, eval_one] at hpol
  rw [hU_term, ← hT, inv_pow, inv_mul_eq_div] at hpol
  have hden : 4 * x ^ (2 * n + 2) * w ≠ 0 :=
    mul_ne_zero (mul_ne_zero ne_zero_four (pow_ne_zero _ hx0)) hw0
  rw [eq_div_iff hden]
  calc ((pPoly K n).eval (w / x) - (pPoly K n).eval (-(w / x))) * (4 * x ^ (2 * n + 2) * w)
      = 4 * (w / x) * ((pPoly K n).eval (w / x) - (pPoly K n).eval (-(w / x))) *
          x ^ (2 * n + 3) := by
        rw [show 2 * n + 3 = (2 * n + 2) + 1 by omega, pow_succ]
        field_simp [hx0]; ring
    _ = 2 * (n : K) * x * (Polynomial.Chebyshev.T K (2 * n + 2)).eval x -
          (Polynomial.Chebyshev.U K (2 * (n : ℤ) - 1)).eval x := by
        rw [hpol, show 2 * n + 3 = (2 * n + 2) + 1 by omega, pow_succ]
        have hxpow : x ^ (2 * n + 2) ≠ 0 := pow_ne_zero _ hx0
        field_simp [hxpow, hx0]
        ring

/-- Complex Chebyshev identity
`p_n(√(x^2 - 1)/x) - p_n(-√(x^2 - 1)/x) =
  (2 n x T_{2n+2}(x) - U_{2n-1}(x)) / (4 x^{2n+2} √(x^2 - 1))`
valid for all `n : ℕ` (including `n = 0` via integer-indexed `U_{2n-1}`) and all `x : ℂ` with
`x ≠ 0` and `x ^ 2 ≠ 1`. -/
theorem eval_pPoly_sub_eval_neg_sqrt_complex {x : ℂ} (hx0 : x ≠ 0) (hx1 : x ^ 2 ≠ 1) (n : ℕ) :
    (pPoly ℂ n).eval (Complex.sqrt (x ^ 2 - 1) / x) -
        (pPoly ℂ n).eval (-(Complex.sqrt (x ^ 2 - 1) / x)) =
      (2 * (n : ℂ) * x * (Polynomial.Chebyshev.T ℂ (2 * n + 2)).eval x -
          (Polynomial.Chebyshev.U ℂ (2 * (n : ℤ) - 1)).eval x) /
        (4 * x ^ (2 * n + 2) * Complex.sqrt (x ^ 2 - 1)) :=
  eval_pPoly_sub_eval_neg_of_sq_eq hx0 (complex_sqrt_ne_zero (sub_ne_zero.mpr hx1))
    (complex_sqrt_sq (x ^ 2 - 1)) n

/-- Real Chebyshev identity
`p_n(√(x^2 - 1)/x) - p_n(-√(x^2 - 1)/x) =
  (2 n x T_{2n+2}(x) - U_{2n-1}(x)) / (4 x^{2n+2} √(x^2 - 1))`
valid for all `n : ℕ` (including `n = 0` via integer-indexed `U_{2n-1}`) and all `x : ℝ` with
`1 < |x|`. -/
theorem eval_pPoly_sub_eval_neg_sqrt_real {x : ℝ} (hx : 1 < |x|) (n : ℕ) :
    (pPoly ℝ n).eval (Real.sqrt (x ^ 2 - 1) / x) -
        (pPoly ℝ n).eval (-(Real.sqrt (x ^ 2 - 1) / x)) =
      (2 * (n : ℝ) * x * (Polynomial.Chebyshev.T ℝ (2 * n + 2)).eval x -
          (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ) - 1)).eval x) /
        (4 * x ^ (2 * n + 2) * Real.sqrt (x ^ 2 - 1)) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hx; norm_num at hx
  have hx2 : 0 < x ^ 2 - 1 := by
    have h1 : (1 : ℝ) < |x| ^ 2 := by nlinarith [abs_nonneg x]
    rw [sq_abs] at h1; linarith
  exact eval_pPoly_sub_eval_neg_of_sq_eq hx0 (Real.sqrt_pos.mpr hx2).ne'
    (Real.sq_sqrt hx2.le) n

/-- Explicit `n = 0` verification for `eval_pPoly_sub_eval_neg_sqrt_real`: with the integer index
`2 * (0 : ℤ) - 1 = -1`, `U_{-1} = 0` makes the identity hold at `n = 0`, whereas substituting the
natural-truncated index `2 * 0 - 1 = 0` (`U_0 = 1`) fails at `x = 2`. -/
theorem eval_pPoly_sub_eval_neg_sqrt_zero_int_vs_nat :
    (pPoly ℝ 0).eval (Real.sqrt ((2 : ℝ) ^ 2 - 1) / 2) -
        (pPoly ℝ 0).eval (-(Real.sqrt ((2 : ℝ) ^ 2 - 1) / 2)) =
      (2 * (0 : ℝ) * 2 * (Polynomial.Chebyshev.T ℝ (2 * 0 + 2)).eval 2 -
          (Polynomial.Chebyshev.U ℝ (2 * (0 : ℤ) - 1)).eval 2) /
        (4 * (2 : ℝ) ^ (2 * 0 + 2) * Real.sqrt ((2 : ℝ) ^ 2 - 1)) ∧
    (pPoly ℝ 0).eval (Real.sqrt ((2 : ℝ) ^ 2 - 1) / 2) -
        (pPoly ℝ 0).eval (-(Real.sqrt ((2 : ℝ) ^ 2 - 1) / 2)) ≠
      (2 * (0 : ℝ) * 2 * (Polynomial.Chebyshev.T ℝ (2 * 0 + 2)).eval 2 -
          (Polynomial.Chebyshev.U ℝ ((2 * 0 - 1 : ℕ) : ℤ)).eval 2) /
        (4 * (2 : ℝ) ^ (2 * 0 + 2) * Real.sqrt ((2 : ℝ) ^ 2 - 1)) := by
  refine ⟨by simp [pPoly_zero], ?_⟩
  rw [pPoly_zero, show ((2 * 0 - 1 : ℕ) : ℤ) = 0 by rfl, Polynomial.Chebyshev.U_zero]
  simp only [eval_one, sub_self, mul_zero, zero_mul, zero_sub, zero_add]
  have hs3 : Real.sqrt ((2 : ℝ) ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hs3)).symm

end Proposition34

/-! ### Corollary 3.5: Evaluations at `±√5` via Fibonacci and Lucas Numbers -/
section Corollary35

/-- The `n`-th Lucas number `L_n = LinearRecurrence.lucasV 1 (-1) n`, defined by `L_0 = 2`,
`L_1 = 1`, and `L_{n+2} = L_{n+1} + L_n`. -/
def lucasNumber (n : ℕ) : ℤ :=
  LinearRecurrence.lucasV (1 : ℤ) (-1) n

/-- Definitional expansion of `Papers.arxiv_2607_16940.lucasNumber` in terms of
`LinearRecurrence.lucasV`. -/
theorem lucasNumber_def (n : ℕ) :
    lucasNumber n = LinearRecurrence.lucasV (1 : ℤ) (-1) n := rfl

@[simp, grind =]
theorem lucasNumber_zero : lucasNumber 0 = 2 :=
  LinearRecurrence.lucasV_zero 1 (-1)

@[simp, grind =]
theorem lucasNumber_one : lucasNumber 1 = 1 :=
  LinearRecurrence.lucasV_one 1 (-1)

@[simp, grind =]
theorem lucasNumber_add_two (n : ℕ) :
    lucasNumber (n + 2) = lucasNumber (n + 1) + lucasNumber n := by
  rw [lucasNumber_def, lucasNumber_def, lucasNumber_def, LinearRecurrence.lucasV_add_two]
  ring

/-- Chebyshev first-kind evaluation identity for Lucas numbers at `i / 2`:
`L_n = 2 (-i)^n T_n(i / 2)` in `ℂ`. -/
theorem lucasNumber_eq_eval_T_I_div_two (n : ℕ) :
    (lucasNumber n : ℂ) =
      2 * (-Complex.I) ^ n * (Polynomial.Chebyshev.T ℂ n).eval (Complex.I / 2) := by
  have hcast : (lucasNumber n : ℂ) = LinearRecurrence.lucasV (1 : ℂ) (-1) n := by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k ih0 ih1 =>
      rw [lucasNumber_add_two, Int.cast_add, ih0, ih1, LinearRecurrence.lucasV_add_two]; ring
  rw [hcast, ← Polynomial.Chebyshev.lucasV_eq_eval_T_I_div_two n, Int.cast_one]

open ComplexOrder in
/-- Evaluation of `√(x^2 - 1) / x` at `x = i / 2` in `ℂ`, yielding `√5`. -/
theorem complex_sqrt_I_div_two_sq_sub_one_div :
    Complex.sqrt ((Complex.I / 2) ^ 2 - 1) / (Complex.I / 2) = (Real.sqrt 5 : ℂ) := by
  have hval : ((Complex.I / 2 : ℂ) ^ 2 - 1) = -(((5 / 4 : ℝ) : ℂ)) := by
    rw [div_pow, Complex.I_sq]
    push_cast
    ring
  have hnonneg : (0 : ℂ) ≤ ((5 / 4 : ℝ) : ℂ) := by
    exact_mod_cast (by norm_num : (0 : ℝ) ≤ 5 / 4)
  rw [hval, Complex.sqrt_neg_of_nonneg hnonneg, Complex.sqrt_of_nonneg hnonneg, Complex.ofReal_re]
  have hsqrt : Real.sqrt (5 / 4) = Real.sqrt 5 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsqrt, Complex.ofReal_div, Complex.ofReal_ofNat]
  field_simp [Complex.I_ne_zero]

private lemma eval_pPoly_real_to_complex (z : ℝ) (n : ℕ) :
    (((pPoly ℝ n).eval z : ℝ) : ℂ) = (pPoly ℂ n).eval (z : ℂ) := by
  rw [← pPoly_map Complex.ofRealHom n, Polynomial.eval_map]
  simpa using Polynomial.hom_eval₂ (pPoly ℝ n) (RingHom.id ℝ) Complex.ofRealHom z

/-- Fibonacci specialization `p_n(√5) + p_n(-√5) = (n + 2) 4^n F_{2n+2}` over `ℝ` for all
`n : ℕ`. -/
theorem eval_pPoly_add_eval_neg_sqrt_five (n : ℕ) :
    (pPoly ℝ n).eval (Real.sqrt 5) + (pPoly ℝ n).eval (-Real.sqrt 5) =
      (n + 2 : ℝ) * (4 : ℝ) ^ n * (Nat.fib (2 * n + 2) : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  rw [eval_pPoly_real_to_complex, eval_pPoly_real_to_complex, Complex.ofReal_neg,
    ← complex_sqrt_I_div_two_sq_sub_one_div]
  have hx0 : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
  rw [eval_pPoly_add_eval_neg_sqrt_complex hx0 n]
  have hfib := Polynomial.Chebyshev.fib_succ_eq_eval_U_I_div_two (2 * n + 1)
  rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega] at hfib
  push_cast at hfib
  have hpowI : (-Complex.I) ^ (2 * n + 1) * (Complex.I / 2) ^ (2 * n + 1) =
      (2 : ℂ)⁻¹ ^ (2 * n + 1) := by
    rw [← mul_pow, show (-Complex.I) * (Complex.I / 2) = (2 : ℂ)⁻¹ by
      rw [neg_mul, mul_div_assoc', Complex.I_mul_I]; norm_num]
  have hden : 2 * (Complex.I / 2 : ℂ) ^ (2 * n + 1) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero _ hx0)
  rw [div_eq_iff hden, hfib]
  refine (calc ((n : ℂ) + 2) * 4 ^ n *
        ((-Complex.I) ^ (2 * n + 1) *
          (Polynomial.Chebyshev.U ℂ (2 * n + 1)).eval (Complex.I / 2)) *
        (2 * (Complex.I / 2) ^ (2 * n + 1))
      = ((n : ℂ) + 2) * (Polynomial.Chebyshev.U ℂ (2 * n + 1)).eval (Complex.I / 2) *
          (2 * 4 ^ n * ((-Complex.I) ^ (2 * n + 1) * (Complex.I / 2) ^ (2 * n + 1))) := by ring
    _ = ((n : ℂ) + 2) * (Polynomial.Chebyshev.U ℂ (2 * n + 1)).eval (Complex.I / 2) * 1 := by
        rw [hpowI, show (4 : ℂ) ^ n = (2 : ℂ) ^ (2 * n) by
          rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul],
          show (2 : ℂ) * (2 : ℂ) ^ (2 * n) = (2 : ℂ) ^ (2 * n + 1) by rw [pow_succ']]
        rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    _ = ((n : ℂ) + 2) * (Polynomial.Chebyshev.U ℂ (2 * n + 1)).eval (Complex.I / 2) :=
        mul_one _).symm

/-- Lucas and Fibonacci specialization
`p_n(√5) - p_n(-√5) = 4^n (n L_{2n+2} - 2 F_{2n}) / √5`
over `ℝ` for all `n : ℕ`. -/
theorem eval_pPoly_sub_eval_neg_sqrt_five (n : ℕ) :
    (pPoly ℝ n).eval (Real.sqrt 5) - (pPoly ℝ n).eval (-Real.sqrt 5) =
      (4 : ℝ) ^ n *
        ((n : ℝ) * (lucasNumber (2 * n + 2) : ℝ) - 2 * (Nat.fib (2 * n) : ℝ)) /
          Real.sqrt 5 := by
  rcases n with _ | m
  · simp [pPoly_zero]
  · apply Complex.ofReal_injective
    push_cast
    rw [eval_pPoly_real_to_complex, eval_pPoly_real_to_complex, Complex.ofReal_neg]
    have hx0 : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
    have hx1 : (Complex.I / 2 : ℂ) ^ 2 ≠ 1 := by
      rw [div_pow, Complex.I_sq]; norm_num
    have hsqrt_val : Complex.sqrt ((Complex.I / 2) ^ 2 - 1) =
        (Real.sqrt 5 : ℂ) * (Complex.I / 2) := by
      rw [← complex_sqrt_I_div_two_sq_sub_one_div, div_mul_cancel₀ _ hx0]
    have hsub := eval_pPoly_sub_eval_neg_sqrt_complex hx0 hx1 (m + 1)
    rw [complex_sqrt_I_div_two_sq_sub_one_div, hsqrt_val,
      show 2 * ((m + 1 : ℕ) : ℤ) - 1 = ((2 * m + 1 : ℕ) : ℤ) by omega] at hsub
    push_cast at hsub
    rw [hsub]
    have hluc := lucasNumber_eq_eval_T_I_div_two (2 * (m + 1) + 2)
    have hfib := Polynomial.Chebyshev.fib_succ_eq_eval_U_I_div_two (2 * m + 1)
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at hfib
    push_cast at hluc hfib
    have hs5 : (Real.sqrt 5 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hden : 4 * (Complex.I / 2 : ℂ) ^ (2 * (m + 1) + 2) *
        ((Real.sqrt 5 : ℂ) * (Complex.I / 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx0)) (mul_ne_zero hs5 hx0)
    rw [hluc, hfib, div_eq_div_iff hden hs5]
    have hI2 : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    have hpow_even : (-Complex.I) ^ (2 * (m + 1) + 2) * (Complex.I / 2) ^ (2 * (m + 1) + 2) =
        (2 : ℂ)⁻¹ ^ (2 * (m + 1) + 2) := by
      rw [← mul_pow, show (-Complex.I) * (Complex.I / 2) = (2 : ℂ)⁻¹ by
        linear_combination (1 / 2 : ℂ) * hI2]
    have hpow_odd : (-Complex.I) ^ (2 * m + 1) * (Complex.I / 2) ^ (2 * (m + 1) + 3) =
        (2 : ℂ)⁻¹ ^ (2 * (m + 1) + 3) := by
      have h4 : (Complex.I) ^ 4 = 1 := by
        rw [show 4 = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
      calc (-Complex.I) ^ (2 * m + 1) * (Complex.I / 2) ^ (2 * (m + 1) + 3)
          = ((-Complex.I) ^ (2 * m + 1) * Complex.I ^ (2 * m + 1)) * Complex.I ^ 4 *
              (2 : ℂ)⁻¹ ^ (2 * (m + 1) + 3) := by
            rw [div_eq_mul_inv, mul_pow,
              show 2 * (m + 1) + 3 = (2 * m + 1) + 4 by omega, pow_add (Complex.I)]
            ring
        _ = (2 : ℂ)⁻¹ ^ (2 * (m + 1) + 3) := by
            rw [← mul_pow (-Complex.I) Complex.I, hI2, one_pow, h4]; ring
    have h4pow : (4 : ℂ) ^ (m + 1) * 4 = (2 : ℂ) ^ (2 * (m + 1) + 2) := by
      rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    have h2cancel1 : (2 : ℂ) ^ (2 * (m + 1) + 2) * (2 : ℂ)⁻¹ ^ (2 * (m + 1) + 2) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    have h2cancel2 : (2 : ℂ) * (2 : ℂ) ^ (2 * (m + 1) + 2) *
        (2 : ℂ)⁻¹ ^ (2 * (m + 1) + 3) = 1 := by
      rw [show 2 * (m + 1) + 3 = 1 + (2 * (m + 1) + 2) by omega,
        pow_add (2 : ℂ)⁻¹ 1, pow_one]
      calc (2 : ℂ) * (2 : ℂ) ^ (2 * (m + 1) + 2) * ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ (2 * (m + 1) + 2))
          = ((2 : ℂ) * (2 : ℂ)⁻¹) *
              ((2 : ℂ) ^ (2 * (m + 1) + 2) * (2 : ℂ)⁻¹ ^ (2 * (m + 1) + 2)) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ two_ne_zero, h2cancel1, mul_one]
    calc (2 * ((m : ℂ) + 1) * (Complex.I / 2) *
            (Polynomial.Chebyshev.T ℂ (2 * (m + 1) + 2)).eval (Complex.I / 2) -
          (Polynomial.Chebyshev.U ℂ (2 * m + 1)).eval (Complex.I / 2)) * (Real.sqrt 5 : ℂ)
        = ((m : ℂ) + 1) * 2 * (Complex.I / 2) * (Real.sqrt 5 : ℂ) *
            (Polynomial.Chebyshev.T ℂ (2 * (m + 1) + 2)).eval (Complex.I / 2) *
            ((2 : ℂ) ^ (2 * (m + 1) + 2) * (2 : ℂ)⁻¹ ^ (2 * (m + 1) + 2)) -
          (Real.sqrt 5 : ℂ) *
            (Polynomial.Chebyshev.U ℂ (2 * m + 1)).eval (Complex.I / 2) *
            ((2 : ℂ) * (2 : ℂ) ^ (2 * (m + 1) + 2) * (2 : ℂ)⁻¹ ^ (2 * (m + 1) + 3)) := by
          rw [h2cancel1, h2cancel2]; ring
      _ = 4 ^ (m + 1) *
            (((m : ℂ) + 1) *
                (2 * (-Complex.I) ^ (2 * (m + 1) + 2) *
                  (Polynomial.Chebyshev.T ℂ (2 * (m + 1) + 2)).eval (Complex.I / 2)) -
              2 * ((-Complex.I) ^ (2 * m + 1) *
                (Polynomial.Chebyshev.U ℂ (2 * m + 1)).eval (Complex.I / 2))) *
            (4 * (Complex.I / 2) ^ (2 * (m + 1) + 2) *
              ((Real.sqrt 5 : ℂ) * (Complex.I / 2))) := by
          rw [← hpow_even, ← hpow_odd, ← h4pow,
            show (Complex.I / 2 : ℂ) ^ (2 * (m + 1) + 3) =
              (Complex.I / 2) ^ (2 * (m + 1) + 2) * (Complex.I / 2) by
              rw [show 2 * (m + 1) + 3 = (2 * (m + 1) + 2) + 1 by omega, pow_succ]]
          ring

end Corollary35

end Papers.arxiv_2607_16940
