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

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiBrandenInterlacing
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import PaperLib.Analysis.OrthogonalPolynomials.ShiftedJacobi
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2606_22646.LegendreAntiderivatives

import PaperLib.Analysis.Interlacing.Obreschkoff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Algebra.Polynomial.Derivative

/-!
# Jacobi–Rodrigues Bridge, Root Interlacing on `(0, 1)`, and Central `[-1, 1]` Values

Formalizes the orthogonal polynomial, root-location, and central-evaluation machinery needed in
Sections 3–5 of T. A. Garmanova and I. A. Sheipak, *On Sharp Estimates of Derivatives of Even
Order in Sobolev Spaces* (`arXiv:2606.22646`):

1. **Jacobi–Rodrigues bridge and `L^2[0, 1]` orthogonality**: identification of
   `legendreUnitDeriv n r` (`r ≤ n`) with `(r!/n!)(X² - X)^(n - r) P_r^{(n - r, n - r)}(2X - 1)`,
   the `L^2[0, 1]` inner-product norm `∫₀¹ P_n(x)² dx = 1 / (2n + 1)`, and orthogonality of
   `legendreUnit n` to polynomials of degree `< n`.
2. **Exact root parameterization and alternating signs on `(0, 1)`**: characterization of the
   `(0, 1)` roots of `P_n^{(k - n + 1)}` via `unitJacobiZero`, strict sign alternation of
   `P_{n-1}^{(k - n + 1)}`, `P_n^{(k - n + 1)}`, and their derivatives at interlacing zeros,
   sign on subintervals between consecutive roots, and midpoint root criterion
   `P_n^{(k - n + 1)}(1/2) = 0 ↔ Even k`.
3. **Classical `[-1, 1]` Legendre antiderivatives and central double-factorial values**:
   `legendreIccDeriv n r`, affine scaling bridge to `legendreUnitDeriv n r`, reflection parity,
   and exact central evaluation at `x = 0` (`\eqref{eq:P}`).

## Main declarations

* `Papers.arxiv_2606_22646.legendreUnitDeriv_eq_jacobiPoly_comp`,
  `Papers.arxiv_2606_22646.legendreUnit_eq_shiftedJacobiPoly`,
  `Papers.arxiv_2606_22646.integral_legendreUnit_sq`,
  `Papers.arxiv_2606_22646.integral_legendreUnit_mul_of_ne`,
  `Papers.arxiv_2606_22646.integral_legendreUnit_mul_poly_of_degree_lt`.
* `Papers.arxiv_2606_22646.eval_legendreUnitDeriv_eq_prod`,
  `Papers.arxiv_2606_22646.eval_legendreUnitDeriv_eq_zero_iff_on_Ioo`,
  `Papers.arxiv_2606_22646.eval_legendreUnitDeriv_unitJacobiZero`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_eval_sign_of_split`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_pred_eval_unitJacobiZero_succ_sign`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_succ_eval_unitJacobiZero_sign`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_deriv_eval_unitJacobiZero_sign`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_pred_deriv_eval_unitJacobiZero_sign`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_pred_eval_unitJacobiZero_succ_ne_zero`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_succ_eval_unitJacobiZero_ne_zero`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_deriv_eval_unitJacobiZero_ne_zero`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_mul_deriv_pos_at_unitJacobiZero`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_deriv_mul_succ_neg_at_unitJacobiZero`,
  `Papers.arxiv_2606_22646.legendreUnitDeriv_eval_half_eq_zero_iff`.
* `Papers.arxiv_2606_22646.legendreIccDeriv`,
  `Papers.arxiv_2606_22646.legendreIccDeriv_def`,
  `Papers.arxiv_2606_22646.derivative_legendreIccDeriv`,
  `Papers.arxiv_2606_22646.legendreIccDeriv_self`,
  `Papers.arxiv_2606_22646.two_pow_mul_legendreIccDeriv_comp`,
  `Papers.arxiv_2606_22646.legendreIccDeriv_comp_two_mul_X_sub_one`,
  `Papers.arxiv_2606_22646.legendreIccDeriv_eval_two_mul_sub_one`,
  `Papers.arxiv_2606_22646.legendreIccDeriv_comp_neg`,
  `Papers.arxiv_2606_22646.legendreIccDeriv_eval_neg`,
  `Papers.arxiv_2606_22646.legendreIccDeriv_eval_zero_of_odd`,
  `Papers.arxiv_2606_22646.legendreIccDeriv_eval_zero_two_mul`,
  `Papers.arxiv_2606_22646.legendreIccDeriv_sub_two_eval_zero_sq_mul`.

## Source correspondence

* `glob_max_1-ENG.tex` (`arXiv:2606.22646`):
  - Section 3, Lemma 2 (`\label{lem:zeroes}`, lines 616–741):
    `eval_legendreUnitDeriv_eq_zero_iff_on_Ioo`,
    `legendreUnitDeriv_pred_eval_unitJacobiZero_succ_sign`,
    `legendreUnitDeriv_succ_eval_unitJacobiZero_sign`,
    `legendreUnitDeriv_mul_deriv_pos_at_unitJacobiZero`,
    `legendreUnitDeriv_deriv_mul_succ_neg_at_unitJacobiZero`,
    `legendreUnitDeriv_eval_half_eq_zero_iff`.
  - Section 5, central evaluations at `x = 0` (`\eqref{eq:P}`, lines 999–1076):
    `legendreIccDeriv`, `legendreIccDeriv_self`, `legendreIccDeriv_eval_zero_of_odd`,
    `legendreIccDeriv_eval_zero_two_mul`, `legendreIccDeriv_sub_two_eval_zero_sq_mul`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial PaperLib.Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2606_22646

section JacobiBridgeAndOrthogonality

private lemma two_mul_X_sub_one_eq' : (C 2 * X - 1 : ℝ[X]) = C 2 * X + C (-1) := by
  rw [map_neg, map_one, sub_eq_add_neg]

private lemma X_sq_sub_one_comp_two_mul_X_sub_one' :
    (X ^ 2 - 1 : ℝ[X]).comp (C 2 * X - 1) = C 4 * (X ^ 2 - X) := by
  simp only [sub_comp, pow_comp, X_comp, one_comp, C_ofNat]; ring

private lemma X_sq_sub_one_comp_neg_X : (X ^ 2 - 1 : ℝ[X]).comp (-X) = X ^ 2 - 1 := by
  simp only [sub_comp, pow_comp, X_comp, one_comp, neg_sq]

private lemma derivative_two_mul_X_sub_one' : derivative (C 2 * X - 1 : ℝ[X]) = C 2 := by
  rw [derivative_sub, derivative_C_mul, derivative_X, derivative_one, mul_one, sub_zero]

private lemma iteratedDeriv_eval' (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t ↦ p.eval t) x = (derivative^[k] p).eval x := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih]; congr 1; ext t; exact p.deriv

/-- **Jacobi–Rodrigues bridge** for `r ≤ n`:
`legendreUnitDeriv n r = ((r!) / (n!)) (X² - X)^(n - r) P_r^{(n - r, n - r)}(2X - 1)`. -/
theorem legendreUnitDeriv_eq_jacobiPoly_comp {n r : ℕ} (hrn : r ≤ n) :
    legendreUnitDeriv n r =
      C ((r ! : ℝ) / (n ! : ℝ)) * (X ^ 2 - X) ^ (n - r) *
        (jacobiPoly ℝ ((n : ℝ) - r) ((n : ℝ) - r) r).comp (C 2 * X - 1) := by
  refine eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite (zero_lt_one' ℝ)).mono fun x hx ↦ ?_)
  change x ∈ Set.Ioo (0 : ℝ) 1 at hx
  let a : ℝ := ((n - r : ℕ) : ℝ) + 1
  have ha_sub : a - 1 = (n : ℝ) - r := by
    dsimp only [a]; rw [add_sub_cancel_right, Nat.cast_sub hrn]
  have ha_add : a + (r : ℝ) - 1 = (n : ℝ) := by
    rw [show a + (r : ℝ) - 1 = (a - 1) + r by ring, ha_sub]; ring
  have hrod := iteratedDeriv_beta_pow_eq_shiftedJacobiPoly a a r hx.1 hx.2
  have hev_eq : (fun t : ℝ ↦ t ^ (a + (r : ℝ) - 1) * (1 - t) ^ (a + (r : ℝ) - 1)) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (C ((-1 : ℝ) ^ n) * (X ^ 2 - X) ^ n).eval t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t _
    rw [ha_add, Real.rpow_natCast, Real.rpow_natCast, ← mul_pow,
      show t * (1 - t) = (-1 : ℝ) * (t ^ 2 - t) by ring, mul_pow,
      eval_mul, eval_C, eval_pow, eval_sub, eval_pow, eval_X]
  rw [hev_eq.iteratedDeriv_eq r, iteratedDeriv_eval', iterate_derivative_C_mul, eval_mul, eval_C,
    show (derivative^[r] ((X ^ 2 - X : ℝ[X]) ^ n)).eval x =
      (n ! : ℝ) * (legendreUnitDeriv n r).eval x by
      rw [legendreUnitDeriv_def, eval_mul, eval_C,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)],
    shiftedJacobiPoly_def, ha_sub,
    show x ^ ((n : ℝ) - r) * (1 - x) ^ ((n : ℝ) - r) =
      (-1 : ℝ) ^ (n - r) * (x ^ 2 - x) ^ (n - r) by
      rw [← Nat.cast_sub hrn, Real.rpow_natCast, Real.rpow_natCast, ← mul_pow,
        show x * (1 - x) = (-1 : ℝ) * (x ^ 2 - x) by ring, mul_pow]] at hrod
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)) hfac) ?_
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  calc (-1 : ℝ) ^ n * (n ! : ℝ) * (legendreUnitDeriv n r).eval x
      = (-1 : ℝ) ^ r * (r ! : ℝ) * ((-1 : ℝ) ^ (n - r) * (x ^ 2 - x) ^ (n - r)) *
          ((jacobiPoly ℝ ((n : ℝ) - r) ((n : ℝ) - r) r).comp (C 2 * X - 1)).eval x := by
        rw [mul_assoc, hrod]
    _ = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ (n - r)) * (r ! : ℝ) * (x ^ 2 - x) ^ (n - r) *
          ((jacobiPoly ℝ ((n : ℝ) - r) ((n : ℝ) - r) r).comp (C 2 * X - 1)).eval x := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hrn]; field_simp [hfac]

/-- Identification of `legendreUnit n` with the symmetric shifted Jacobi polynomial
`shiftedJacobiPoly ℝ 1 1 n`. -/
theorem legendreUnit_eq_shiftedJacobiPoly (n : ℕ) :
    legendreUnit n = shiftedJacobiPoly ℝ 1 1 n := by
  rw [legendreUnit_eq_rodrigues, legendreUnitDeriv_eq_jacobiPoly_comp le_rfl, Nat.sub_self,
    sub_self, pow_zero, mul_one, div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero), C_1,
    one_mul, shiftedJacobiPoly_def, sub_self]

/-- Exact `L²[0, 1]` squared norm of `legendreUnit n`:
`∫ x in (0 : ℝ)..1, ((legendreUnit n).eval x) ^ 2 = 1 / (2n + 1)`. -/
theorem integral_legendreUnit_sq (n : ℕ) :
    ∫ x in (0 : ℝ)..1, ((legendreUnit n).eval x) ^ 2 = 1 / (2 * (n : ℝ) + 1) := by
  have h := integral_Icc_shiftedJacobiPoly_sq (a := 1) (b := 1) zero_lt_one zero_lt_one n
  simp only [← legendreUnit_eq_shiftedJacobiPoly, sub_self, Real.rpow_zero, one_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one] at h
  rw [h, shiftedJacobiNormSq_def,
    show Ring.choose ((1 : ℝ) + 1 + 2 * (n : ℝ) - 2) n = ((2 * n).choose n : ℝ) by
      rw [show (1 : ℝ) + 1 + 2 * (n : ℝ) - 2 = ((2 * n : ℕ) : ℝ) by push_cast; ring,
        Ring.choose_natCast],
    show Real.Gamma ((n : ℝ) + 1) = (n ! : ℝ) by
      simpa [add_comm] using Real.Gamma_nat_eq_factorial n,
    show Real.Gamma ((1 : ℝ) + 1 + 2 * (n : ℝ)) = ((2 * n + 1 : ℕ)! : ℝ) by
      rw [show (1 : ℝ) + 1 + 2 * (n : ℝ) = ((2 * n + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
      exact Real.Gamma_nat_eq_factorial (2 * n + 1),
    Nat.factorial_succ]
  have hbinom : ((2 * n).choose n : ℝ) * (n ! : ℝ) * (n ! : ℝ) = ((2 * n)! : ℝ) := by
    exact_mod_cast (by
      simpa [two_mul] using Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega))
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero,
    (by positivity : (2 * (n : ℝ) + 1) ≠ 0)]
  linear_combination hbinom

/-- `L²[0, 1]` orthogonality of distinct shifted Legendre polynomials `legendreUnit m` and
`legendreUnit n`. -/
theorem integral_legendreUnit_mul_of_ne {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in (0 : ℝ)..1, (legendreUnit m).eval x * (legendreUnit n).eval x = 0 := by
  simpa only [← legendreUnit_eq_shiftedJacobiPoly, sub_self, Real.rpow_zero, one_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one] using
    integral_Icc_shiftedJacobiPoly_mul_eq_zero (a := 1) (b := 1) zero_lt_one zero_lt_one hmn

/-- `L²[0, 1]` orthogonality of `legendreUnit n` to every polynomial of degree strictly less than
`n`. -/
theorem integral_legendreUnit_mul_poly_of_degree_lt (n : ℕ) {Q : ℝ[X]} (hQ : Q.degree < n) :
    ∫ x in (0 : ℝ)..1, (legendreUnit n).eval x * Q.eval x = 0 := by
  let R : ℝ[X] := Q.comp (C (1 / 2 : ℝ) * (X + 1))
  have hRQ : R.comp (C 2 * X - 1) = Q := by
    have hhalf : (C (1 / 2 : ℝ) : ℝ[X]) * C 2 = 1 := by rw [← C_mul]; norm_num
    have hlin : (C (1 / 2 : ℝ) * (X + 1)).comp (C 2 * X - 1) = X := by
      simp only [mul_comp, C_comp, add_comp, X_comp, one_comp]; linear_combination X * hhalf
    dsimp only [R]; rw [comp_assoc, hlin, comp_X]
  have hRdeg : R.degree < n := by
    have hdeg1 : (C (1 / 2 : ℝ) * (X + 1)).degree = (1 : WithBot ℕ) := by
      rw [show (C (1 / 2 : ℝ) * (X + 1 : ℝ[X])) = C (1 / 2 : ℝ) * X + C (1 / 2 : ℝ) by ring,
        degree_add_C (by rw [degree_C_mul_X (by norm_num)]; exact zero_lt_one),
        degree_C_mul_X (by norm_num)]
    by_cases hQ0 : Q = 0
    · simp [R, hQ0]
    · rwa [show R = Q.comp (C (1 / 2 : ℝ) * (X + 1)) from rfl,
        degree_comp (by rw [hdeg1]; exact zero_lt_one), hdeg1, mul_one]
  have hsub := intervalIntegral.smul_integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (f := fun u : ℝ ↦ (1 - u) ^ (0 : ℝ) * (1 + u) ^ (0 : ℝ) * R.eval u *
      (jacobiPoly ℝ 0 0 n).eval u) 2 1
  rw [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul,
    integral_jacobiWeight_mul_poly_eq_zero (by norm_num) (by norm_num) n hRdeg] at hsub
  have heq : ∫ x in (0 : ℝ)..1, (legendreUnit n).eval x * Q.eval x =
      ∫ x in (0 : ℝ)..1, (1 - (2 * x - 1)) ^ (0 : ℝ) * (1 + (2 * x - 1)) ^ (0 : ℝ) *
        R.eval (2 * x - 1) * (jacobiPoly ℝ 0 0 n).eval (2 * x - 1) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hJx : (legendreUnit n).eval x = (jacobiPoly ℝ 0 0 n).eval (2 * x - 1) := by
      rw [legendreUnit_eq_shiftedJacobiPoly, shiftedJacobiPoly_def, sub_self, eval_comp]; simp
    have hQx : Q.eval x = R.eval (2 * x - 1) := by rw [← hRQ, eval_comp]; simp
    simp only [Real.rpow_zero, one_mul, hJx, hQx, mul_comm]
  rw [heq]; exact (mul_eq_zero.mp hsub).resolve_left two_ne_zero

end JacobiBridgeAndOrthogonality

section RootFactorizationAndAlternatingSigns

/-- Root-factored evaluation formula for `legendreUnitDeriv n r` when `r ≤ n`. -/
theorem eval_legendreUnitDeriv_eq_prod {n r : ℕ} (hrn : r ≤ n) (x : ℝ) :
    (legendreUnitDeriv n r).eval x =
      (r ! : ℝ) / (n ! : ℝ) *
        (jacobiPoly ℝ ((n : ℝ) - r) ((n : ℝ) - r) r).leadingCoeff * 2 ^ r *
        (x ^ 2 - x) ^ (n - r) *
        ∏ j : Fin r, (x - unitJacobiZero ((n : ℝ) - r) ((n : ℝ) - r) r j) := by
  have hα : -1 < (n : ℝ) - r := by linarith [show (r : ℝ) ≤ n from mod_cast hrn]
  let P := jacobiPoly ℝ ((n : ℝ) - r) ((n : ℝ) - r) r
  have hp := isPosLeadRealRooted_jacobiPoly hα hα r
  have hroots : P.roots = (Finset.univ.image (jacobiZero ((n : ℝ) - r) ((n : ℝ) - r) r)).val := by
    refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr fun z ↦ ?_) ?_
    · by_cases hz : z ∈ P.roots
      · obtain ⟨j, rfl⟩ := (mem_roots_jacobiPoly_iff_exists_jacobiZero hα hα).mp hz
        rw [Multiset.count_eq_one_of_mem (nodup_roots_jacobiPoly hα hα r) hz,
          Multiset.count_eq_one_of_mem (Finset.nodup _)
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)]
      · rw [Multiset.count_eq_zero.mpr hz]; exact Nat.zero_le _
    · rw [card_roots_jacobiPoly hα hα r]
      change (Finset.univ.image (jacobiZero ((n : ℝ) - r) ((n : ℝ) - r) r)).card ≤ r
      rw [Finset.card_image_of_injective _ (strictMono_jacobiZero hα hα r).injective,
        Finset.card_univ, Fintype.card_fin]
  have hev : P.eval (2 * x - 1) = P.leadingCoeff * 2 ^ r *
      ∏ j : Fin r, (x - unitJacobiZero ((n : ℝ) - r) ((n : ℝ) - r) r j) := by
    rw [hp.splits.eval_eq_prod_roots, hroots]
    change P.leadingCoeff *
        ∏ z ∈ Finset.univ.image (jacobiZero ((n : ℝ) - r) ((n : ℝ) - r) r), ((2 * x - 1) - z) = _
    rw [Finset.prod_image (fun _ _ _ _ hab ↦ (strictMono_jacobiZero hα hα r).injective hab),
      show (∏ j : Fin r, ((2 * x - 1) - jacobiZero ((n : ℝ) - r) ((n : ℝ) - r) r j)) =
          ∏ j : Fin r, (2 : ℝ) * (x - unitJacobiZero ((n : ℝ) - r) ((n : ℝ) - r) r j) from
        Finset.prod_congr rfl fun j _ ↦ by
          rw [← two_mul_unitJacobiZero_sub_one ((n : ℝ) - r) ((n : ℝ) - r) r j]; ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [legendreUnitDeriv_eq_jacobiPoly_comp hrn, eval_mul, eval_mul, eval_C, eval_pow, eval_sub,
    eval_pow, eval_X, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one, hev]; ring

/-- Exact characterization of the zeros of `legendreUnitDeriv n r` (`r ≤ n`) inside `(0, 1)`:
`P_n^{(r - n)}(x) = 0 ↔ ∃ j : Fin r, unitJacobiZero (n - r) (n - r) r j = x`. -/
theorem eval_legendreUnitDeriv_eq_zero_iff_on_Ioo {n r : ℕ} (hrn : r ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (legendreUnitDeriv n r).eval x = 0 ↔
      ∃ j : Fin r, unitJacobiZero ((n : ℝ) - r) ((n : ℝ) - r) r j = x := by
  have hα : -1 < (n : ℝ) - r := by linarith [show (r : ℝ) ≤ n from mod_cast hrn]
  have hfac : (r ! : ℝ) / (n ! : ℝ) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr r.factorial_ne_zero)
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have hquad : x ^ 2 - x ≠ 0 := by
    rw [show x ^ 2 - x = x * (x - 1) by ring]
    exact mul_ne_zero hx.1.ne' (sub_ne_zero.mpr hx.2.ne)
  have hcomp_ne : (jacobiPoly ℝ ((n : ℝ) - r) ((n : ℝ) - r) r).comp (C 2 * X - 1) ≠ 0 := fun h0 ↦ by
    have hev := congrArg (eval 1) h0
    simp only [eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one, eval_zero] at hev
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num] at hev
    exact (eval_one_jacobiPoly_pos hα ((n : ℝ) - r) r).ne' hev
  rw [legendreUnitDeriv_eq_jacobiPoly_comp hrn, eval_mul, eval_mul, eval_C, eval_pow, eval_sub,
    eval_pow, eval_X, mul_eq_zero, or_iff_right (mul_ne_zero hfac (pow_ne_zero _ hquad)),
    ← IsRoot.def, ← mem_roots hcomp_ne, mem_roots_jacobiPoly_comp_two_mul_X_sub_one_iff hα hα]

/-- Every shifted Jacobi zero `unitJacobiZero (n - r) (n - r) r j` is a zero of
`legendreUnitDeriv n r` when `r ≤ n`. -/
theorem eval_legendreUnitDeriv_unitJacobiZero {n r : ℕ} (hrn : r ≤ n) (j : Fin r) :
    (legendreUnitDeriv n r).eval (unitJacobiZero ((n : ℝ) - r) ((n : ℝ) - r) r j) = 0 := by
  have hα : -1 < (n : ℝ) - r := by linarith [show (r : ℝ) ≤ n from mod_cast hrn]
  exact (eval_legendreUnitDeriv_eq_zero_iff_on_Ioo hrn
    (unitJacobiZero_mem_Ioo hα hα r j)).mpr ⟨j, rfl⟩

/-- Sign of `legendreUnitDeriv n r` on the `m`-th open subinterval between its ordered `(0, 1)`
zeros: if `m` zeros lie strictly below `x ∈ (0, 1)` and `r - m` lie strictly above `x`, then
`0 < (-1)^(n - m) * (legendreUnitDeriv n r).eval x`. -/
theorem legendreUnitDeriv_eval_sign_of_split {n r m : ℕ} (hrn : r ≤ n) (hm : m ≤ r) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : ∀ j : Fin r, j.val < m → unitJacobiZero ((n : ℝ) - r) ((n : ℝ) - r) r j < x)
    (hgt : ∀ j : Fin r, m ≤ j.val → x < unitJacobiZero ((n : ℝ) - r) ((n : ℝ) - r) r j) :
    0 < (-1 : ℝ) ^ (n - m) * (legendreUnitDeriv n r).eval x := by
  have hα : -1 < (n : ℝ) - r := by linarith [show (r : ℝ) ≤ n from mod_cast hrn]
  have hc_pos : 0 < (r ! : ℝ) / (n ! : ℝ) *
      (jacobiPoly ℝ ((n : ℝ) - r) ((n : ℝ) - r) r).leadingCoeff * 2 ^ r :=
    mul_pos (mul_pos (div_pos (Nat.cast_pos.mpr r.factorial_pos)
      (Nat.cast_pos.mpr n.factorial_pos))
      (isPosLeadRealRooted_jacobiPoly hα hα r).leadingCoeff_pos) (pow_pos two_pos r)
  have hxquad : (x ^ 2 - x) ^ (n - r) = (-1 : ℝ) ^ (n - r) * (x * (1 - x)) ^ (n - r) := by
    rw [show x ^ 2 - x = (-1 : ℝ) * (x * (1 - x)) by ring, mul_pow]
  have hxprod : 0 < (x * (1 - x)) ^ (n - r) := pow_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) _
  have hcard : (Finset.univ.filter fun j : Fin r ↦ m ≤ j.val).card = r - m := by
    have hsplit : (Finset.univ.filter fun j : Fin r ↦ m ≤ j.val) ∪
        (Finset.univ.filter fun j : Fin r ↦ j.val < m) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt m j.val
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin r ↦ m ≤ j.val)
        (Finset.univ.filter fun j : Fin r ↦ j.val < m) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by simp only [Finset.mem_filter] at h1 h2; omega
    have hlt_card : (Finset.univ.filter fun j : Fin r ↦ j.val < m).card = m := by
      rw [← Finset.card_image_of_injective _ Fin.val_injective,
        show (Finset.univ.filter fun j : Fin r ↦ j.val < m).image Fin.val = Finset.range m by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          exact ⟨fun ⟨_, hj, hk⟩ ↦ hk ▸ hj, fun hk ↦ ⟨⟨k, lt_of_lt_of_le hk hm⟩, hk, rfl⟩⟩,
        Finset.card_range]
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hsplit, Finset.card_univ, Fintype.card_fin, hlt_card] at htot; omega
  have hpow_sgn : (-1 : ℝ) ^ (n - m) * (-1 : ℝ) ^ (n - r) =
      ∏ j : Fin r, if m ≤ j.val then (-1 : ℝ) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard, ← pow_add,
      show (n - m) + (n - r) = (r - m) + 2 * (n - r) by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]
  rw [eval_legendreUnitDeriv_eq_prod hrn x, hxquad,
    show (-1 : ℝ) ^ (n - m) *
        ((r ! : ℝ) / (n ! : ℝ) *
          (jacobiPoly ℝ ((n : ℝ) - r) ((n : ℝ) - r) r).leadingCoeff * 2 ^ r *
          ((-1 : ℝ) ^ (n - r) * (x * (1 - x)) ^ (n - r)) *
          ∏ j : Fin r, (x - unitJacobiZero ((n : ℝ) - r) ((n : ℝ) - r) r j)) =
      ((r ! : ℝ) / (n ! : ℝ) *
        (jacobiPoly ℝ ((n : ℝ) - r) ((n : ℝ) - r) r).leadingCoeff * 2 ^ r *
        (x * (1 - x)) ^ (n - r)) *
      ∏ j : Fin r, ((if m ≤ j.val then (-1 : ℝ) else 1) *
        (x - unitJacobiZero ((n : ℝ) - r) ((n : ℝ) - r) r j)) by
      rw [Finset.prod_mul_distrib, ← hpow_sgn]; ring]
  refine mul_pos (mul_pos hc_pos hxprod) (Finset.prod_pos fun j _ ↦ ?_)
  split_ifs with hjm
  · linarith [hgt j hjm]
  · linarith [hlt j (Nat.lt_of_not_le hjm)]

private lemma unit_quad_pow_sign_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    0 < (-1 : ℝ) ^ m * (x ^ 2 - x) ^ m := by
  rw [show (-1 : ℝ) ^ m * (x ^ 2 - x) ^ m = (x * (1 - x)) ^ m by rw [← mul_pow]; congr 1; ring]
  exact pow_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) m

private lemma legendreUnitDeriv_eval_sign_of_jacobi_sign {N r s : ℕ} (hrN : r ≤ N) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hs : 0 < (-1 : ℝ) ^ s *
      ((jacobiPoly ℝ ((N : ℝ) - r) ((N : ℝ) - r) r).comp (C 2 * X - 1)).eval x) :
    0 < (-1 : ℝ) ^ (N - r + s) * (legendreUnitDeriv N r).eval x := by
  have hfac : 0 < (r ! : ℝ) / (N ! : ℝ) :=
    div_pos (Nat.cast_pos.mpr r.factorial_pos) (Nat.cast_pos.mpr N.factorial_pos)
  rw [legendreUnitDeriv_eq_jacobiPoly_comp hrN, eval_mul, eval_mul, eval_C, eval_pow, eval_sub,
    eval_pow, eval_X, pow_add,
    show (-1 : ℝ) ^ (N - r) * (-1 : ℝ) ^ s *
        ((r ! : ℝ) / (N ! : ℝ) * (x ^ 2 - x) ^ (N - r) *
          ((jacobiPoly ℝ ((N : ℝ) - r) ((N : ℝ) - r) r).comp (C 2 * X - 1)).eval x) =
      ((r ! : ℝ) / (N ! : ℝ)) * ((-1 : ℝ) ^ (N - r) * (x ^ 2 - x) ^ (N - r)) *
        ((-1 : ℝ) ^ s *
          ((jacobiPoly ℝ ((N : ℝ) - r) ((N : ℝ) - r) r).comp (C 2 * X - 1)).eval x) by ring]
  exact mul_pos (mul_pos hfac (unit_quad_pow_sign_pos hx (N - r))) hs

private lemma legendreUnitDeriv_deriv_eval_sign_at_unitJacobiZero {N m : ℕ} (hmN : m + 1 ≤ N)
    (i : Fin (m + 1)) :
    0 < (-1 : ℝ) ^ (N - 1 - i.val) *
      (legendreUnitDeriv N (m + 2)).eval
        (unitJacobiZero ((N : ℝ) - (m + 1 : ℕ)) ((N : ℝ) - (m + 1 : ℕ)) (m + 1) i) := by
  have hα : -1 < (N : ℝ) - (m + 1 : ℕ) := by linarith [show ((m + 1 : ℕ) : ℝ) ≤ N from mod_cast hmN]
  set x := unitJacobiZero ((N : ℝ) - (m + 1 : ℕ)) ((N : ℝ) - (m + 1 : ℕ)) (m + 1) i
  have hx := unitJacobiZero_mem_Ioo hα hα (m + 1) i
  have hder := congrArg derivative (legendreUnitDeriv_eq_jacobiPoly_comp hmN)
  rw [derivative_legendreUnitDeriv, derivative_mul, derivative_comp,
    derivative_two_mul_X_sub_one'] at hder
  have hev := congrArg (eval x) hder
  have hz : ((jacobiPoly ℝ ((N : ℝ) - (m + 1 : ℕ)) ((N : ℝ) - (m + 1 : ℕ)) (m + 1)).comp
      (C 2 * X - 1)).eval x = 0 := eval_comp_unitJacobiZero hα hα (m + 1) i
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one, eval_comp, hz,
    mul_zero, zero_add, x, two_mul_unitJacobiZero_sub_one] at hev
  have hlen : (jacobiPoly ℝ ((N : ℝ) - (m + 1 : ℕ))
      ((N : ℝ) - (m + 1 : ℕ)) (m + 1)).sortedRootsDesc.length = m + 1 := by
    rw [length_sortedRootsDesc, card_roots_jacobiPoly hα hα (m + 1)]
  have hjsign : 0 < (-1 : ℝ) ^ (m - i.val) *
      (jacobiPoly ℝ ((N : ℝ) - (m + 1 : ℕ)) ((N : ℝ) - (m + 1 : ℕ)) (m + 1)).derivative.eval
        (jacobiZero ((N : ℝ) - (m + 1 : ℕ)) ((N : ℝ) - (m + 1 : ℕ)) (m + 1) i) := by
    rw [jacobiZero_eq_sortedRootsDesc hα hα (m + 1) i]
    simpa only [Nat.add_sub_cancel] using
      eval_derivative_sortedRootsDesc_sign_pos (isPosLeadRealRooted_jacobiPoly hα hα (m + 1))
        (nodup_roots_jacobiPoly hα hα (m + 1)) (k := m - i.val) (by rw [hlen]; omega)
  have hfac : 0 < 2 * (((m + 1)! : ℝ) / (N ! : ℝ)) :=
    mul_pos two_pos
      (div_pos (Nat.cast_pos.mpr (m + 1).factorial_pos) (Nat.cast_pos.mpr N.factorial_pos))
  change 0 < (-1 : ℝ) ^ (N - 1 - i.val) * (legendreUnitDeriv N (m + 2)).eval x
  rw [hev, show (-1 : ℝ) ^ (N - 1 - i.val) = (-1 : ℝ) ^ (N - (m + 1)) * (-1 : ℝ) ^ (m - i.val) by
      rw [← pow_add, show N - (m + 1) + (m - i.val) = N - 1 - i.val by omega],
    show (-1 : ℝ) ^ (N - (m + 1)) * (-1 : ℝ) ^ (m - i.val) *
        (((m + 1)! : ℝ) / (N ! : ℝ) * (x ^ 2 - x) ^ (N - (m + 1)) *
          (2 * (jacobiPoly ℝ ((N : ℝ) - (m + 1 : ℕ)) ((N : ℝ) - (m + 1 : ℕ))
            (m + 1)).derivative.eval
            (jacobiZero ((N : ℝ) - (m + 1 : ℕ)) ((N : ℝ) - (m + 1 : ℕ)) (m + 1) i))) =
      (2 * (((m + 1)! : ℝ) / (N ! : ℝ))) *
        ((-1 : ℝ) ^ (N - (m + 1)) * (x ^ 2 - x) ^ (N - (m + 1))) *
        ((-1 : ℝ) ^ (m - i.val) *
          (jacobiPoly ℝ ((N : ℝ) - (m + 1 : ℕ)) ((N : ℝ) - (m + 1 : ℕ)) (m + 1)).derivative.eval
            (jacobiZero ((N : ℝ) - (m + 1 : ℕ)) ((N : ℝ) - (m + 1 : ℕ)) (m + 1) i)) by ring]
  exact mul_pos (mul_pos hfac (unit_quad_pow_sign_pos hx (N - (m + 1)))) hjsign

/-- Exact alternating sign of `P_{n-1}^{(k-n+1)}` at the zeros of `P_n^{(k-n+1)}` for `k < n`. -/
theorem legendreUnitDeriv_pred_eval_unitJacobiZero_succ_sign {n k : ℕ} (hk : k < n)
    (i : Fin (k + 1)) :
    0 < (-1 : ℝ) ^ (n - 1 - i.val) *
      (legendreUnitDeriv (n - 1) k).eval
        (unitJacobiZero ((n : ℝ) - 1 - k) ((n : ℝ) - 1 - k) (k + 1) i) := by
  have hα : -1 < (n : ℝ) - 1 - k := by linarith [show (k + 1 : ℝ) ≤ n from mod_cast hk]
  have hcast : ((n : ℝ) - 1 - k) = ((n - 1 : ℕ) : ℝ) - k := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h := legendreUnitDeriv_eval_sign_of_jacobi_sign (N := n - 1) (r := k) (s := k - i.val)
    (by omega) (unitJacobiZero_mem_Ioo hα hα (k + 1) i)
    (hcast ▸ unitJacobiZero_comp_eval_sign hα hα k i)
  rwa [show n - 1 - k + (k - i.val) = n - 1 - i.val by omega] at h

/-- Exact alternating sign of `P_n^{(k-n+1)}` at the zeros of `P_{n-1}^{(k-n+1)}` for `k < n`. -/
theorem legendreUnitDeriv_succ_eval_unitJacobiZero_sign {n k : ℕ} (hk : k < n) (j : Fin k) :
    0 < (-1 : ℝ) ^ (n - 1 - j.val) *
      (legendreUnitDeriv n (k + 1)).eval
        (unitJacobiZero ((n : ℝ) - 1 - k) ((n : ℝ) - 1 - k) k j) := by
  have hα : -1 < (n : ℝ) - 1 - k := by linarith [show (k + 1 : ℝ) ≤ n from mod_cast hk]
  have hcast : ((n : ℝ) - 1 - k) = (n : ℝ) - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have h := legendreUnitDeriv_eval_sign_of_jacobi_sign (N := n) (r := k + 1) (s := k - j.val)
    (by omega) (unitJacobiZero_mem_Ioo hα hα k j)
    (hcast ▸ unitJacobiZero_succ_comp_eval_sign hα hα k j)
  rwa [show n - (k + 1) + (k - j.val) = n - 1 - j.val by omega] at h

/-- Exact alternating sign of the derivative `P_n^{(k - n + 2)}` at the zeros of `P_n^{(k - n + 1)}`
for `k < n`. -/
theorem legendreUnitDeriv_deriv_eval_unitJacobiZero_sign {n k : ℕ} (hk : k < n)
    (i : Fin (k + 1)) :
    0 < (-1 : ℝ) ^ (n - 1 - i.val) *
      (legendreUnitDeriv n (k + 2)).eval
        (unitJacobiZero ((n : ℝ) - 1 - k) ((n : ℝ) - 1 - k) (k + 1) i) := by
  have hcast : (n : ℝ) - ((k + 1 : ℕ) : ℝ) = (n : ℝ) - 1 - k := by push_cast; ring
  simpa only [hcast] using
    legendreUnitDeriv_deriv_eval_sign_at_unitJacobiZero (N := n) (m := k) (by omega) i

/-- Exact alternating sign of the derivative `P_{n-1}^{(k - n + 2)}` at the zeros of
`P_{n-1}^{(k - n + 1)}` for `1 ≤ k < n`. -/
theorem legendreUnitDeriv_pred_deriv_eval_unitJacobiZero_sign {n k : ℕ} (hk0 : 1 ≤ k)
    (hk : k < n) (j : Fin k) :
    0 < (-1 : ℝ) ^ (n - 2 - j.val) *
      (legendreUnitDeriv (n - 1) (k + 1)).eval
        (unitJacobiZero ((n : ℝ) - 1 - k) ((n : ℝ) - 1 - k) k j) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk0
  have hcast : ((n - 1 : ℕ) : ℝ) - ((l + 1 : ℕ) : ℝ) = (n : ℝ) - 1 - ((l + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h := legendreUnitDeriv_deriv_eval_sign_at_unitJacobiZero (N := n - 1) (m := l)
    (by omega) j
  rwa [hcast, show (n - 1 : ℕ) - 1 - j.val = n - 2 - j.val by omega] at h

/-- Nonvanishing of `P_{n-1}^{(k-n+1)}` at every zero of `P_n^{(k-n+1)}` for `k < n`. -/
theorem legendreUnitDeriv_pred_eval_unitJacobiZero_succ_ne_zero {n k : ℕ} (hk : k < n)
    (i : Fin (k + 1)) :
    (legendreUnitDeriv (n - 1) k).eval
      (unitJacobiZero ((n : ℝ) - 1 - k) ((n : ℝ) - 1 - k) (k + 1) i) ≠ 0 := fun hz ↦ by
  have h := legendreUnitDeriv_pred_eval_unitJacobiZero_succ_sign hk i
  rw [hz, mul_zero] at h; exact lt_irrefl 0 h

/-- Nonvanishing of `P_n^{(k-n+1)}` at every zero of `P_{n-1}^{(k-n+1)}` for `k < n`. -/
theorem legendreUnitDeriv_succ_eval_unitJacobiZero_ne_zero {n k : ℕ} (hk : k < n) (j : Fin k) :
    (legendreUnitDeriv n (k + 1)).eval
      (unitJacobiZero ((n : ℝ) - 1 - k) ((n : ℝ) - 1 - k) k j) ≠ 0 := fun hz ↦ by
  have h := legendreUnitDeriv_succ_eval_unitJacobiZero_sign hk j
  rw [hz, mul_zero] at h; exact lt_irrefl 0 h

/-- Nonvanishing of `P_n^{(k-n+2)}` at every zero of `P_n^{(k-n+1)}` for `k < n`. -/
theorem legendreUnitDeriv_deriv_eval_unitJacobiZero_ne_zero {n k : ℕ} (hk : k < n)
    (i : Fin (k + 1)) :
    (legendreUnitDeriv n (k + 2)).eval
      (unitJacobiZero ((n : ℝ) - 1 - k) ((n : ℝ) - 1 - k) (k + 1) i) ≠ 0 := fun hz ↦ by
  have h := legendreUnitDeriv_deriv_eval_unitJacobiZero_sign hk i
  rw [hz, mul_zero] at h; exact lt_irrefl 0 h

/-- Strict positivity of `P_{n-1}^{(k-n+1)} * P_n^{(k-n+2)}` at every zero of
`P_n^{(k-n+1)}` for `k < n` (giving `(A_{n,k}²)'' < 0`). -/
theorem legendreUnitDeriv_mul_deriv_pos_at_unitJacobiZero {n k : ℕ} (hk : k < n)
    (i : Fin (k + 1)) :
    0 < (legendreUnitDeriv (n - 1) k).eval
        (unitJacobiZero ((n : ℝ) - 1 - k) ((n : ℝ) - 1 - k) (k + 1) i) *
      (legendreUnitDeriv n (k + 2)).eval
        (unitJacobiZero ((n : ℝ) - 1 - k) ((n : ℝ) - 1 - k) (k + 1) i) := by
  set x := unitJacobiZero ((n : ℝ) - 1 - k) ((n : ℝ) - 1 - k) (k + 1) i
  have hprod := mul_pos (legendreUnitDeriv_pred_eval_unitJacobiZero_succ_sign hk i)
    (legendreUnitDeriv_deriv_eval_unitJacobiZero_sign hk i)
  rw [show ((-1 : ℝ) ^ (n - 1 - i.val) * (legendreUnitDeriv (n - 1) k).eval x) *
      ((-1 : ℝ) ^ (n - 1 - i.val) * (legendreUnitDeriv n (k + 2)).eval x) =
      ((-1 : ℝ) ^ (n - 1 - i.val) * (-1 : ℝ) ^ (n - 1 - i.val)) *
        ((legendreUnitDeriv (n - 1) k).eval x * (legendreUnitDeriv n (k + 2)).eval x) by ring,
    show (-1 : ℝ) ^ (n - 1 - i.val) * (-1 : ℝ) ^ (n - 1 - i.val) = 1 by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num,
    one_mul] at hprod
  exact hprod

/-- Strict negativity of `P_{n-1}^{(k-n+2)} * P_n^{(k-n+1)}` at every zero of
`P_{n-1}^{(k-n+1)}` for `1 ≤ k < n` (giving `(A_{n,k}²)'' > 0`). -/
theorem legendreUnitDeriv_deriv_mul_succ_neg_at_unitJacobiZero {n k : ℕ} (hk0 : 1 ≤ k)
    (hk : k < n) (j : Fin k) :
    (legendreUnitDeriv (n - 1) (k + 1)).eval
        (unitJacobiZero ((n : ℝ) - 1 - k) ((n : ℝ) - 1 - k) k j) *
      (legendreUnitDeriv n (k + 1)).eval
        (unitJacobiZero ((n : ℝ) - 1 - k) ((n : ℝ) - 1 - k) k j) < 0 := by
  set y := unitJacobiZero ((n : ℝ) - 1 - k) ((n : ℝ) - 1 - k) k j
  have hprod := mul_pos (legendreUnitDeriv_pred_deriv_eval_unitJacobiZero_sign hk0 hk j)
    (legendreUnitDeriv_succ_eval_unitJacobiZero_sign hk j)
  rw [show ((-1 : ℝ) ^ (n - 2 - j.val) * (legendreUnitDeriv (n - 1) (k + 1)).eval y) *
      ((-1 : ℝ) ^ (n - 1 - j.val) * (legendreUnitDeriv n (k + 1)).eval y) =
      ((-1 : ℝ) ^ (n - 2 - j.val) * (-1 : ℝ) ^ (n - 1 - j.val)) *
        ((legendreUnitDeriv (n - 1) (k + 1)).eval y * (legendreUnitDeriv n (k + 1)).eval y) by
      ring,
    show (-1 : ℝ) ^ (n - 2 - j.val) * (-1 : ℝ) ^ (n - 1 - j.val) = -1 by
      rw [← pow_add, show n - 2 - j.val + (n - 1 - j.val) = 2 * (n - 2 - j.val) + 1 by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one],
    neg_one_mul] at hprod
  linarith

/-- Midpoint root characterization for `k < n`:
`P_n^{(k - n + 1)}(1 / 2) = 0 ↔ Even k`. -/
theorem legendreUnitDeriv_eval_half_eq_zero_iff {n k : ℕ} (hk : k < n) :
    (legendreUnitDeriv n (k + 1)).eval (1 / 2) = 0 ↔ Even k := by
  refine ⟨fun hz ↦ ?_, fun heven ↦ legendreUnitDeriv_eval_half_eq_zero_of_odd heven.add_one n⟩
  by_contra hnot
  obtain ⟨l, rfl⟩ := Nat.not_even_iff_odd.mp hnot
  have hα : -1 < (n : ℝ) - (2 * l + 1 + 1 : ℕ) := by
    linarith [show ((2 * l + 1 + 1 : ℕ) : ℝ) ≤ n from mod_cast hk]
  have hev0 := congrArg (eval (1 / 2 : ℝ))
    (legendreUnitDeriv_eq_jacobiPoly_comp (n := n) (r := 2 * l + 1 + 1) (by omega))
  rw [hz, eval_mul, eval_mul, eval_C, eval_pow, eval_sub, eval_pow, eval_X, eval_comp,
    eval_sub, eval_mul, eval_C, eval_X, eval_one, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
    show (n : ℝ) - ((2 * l + 1 + 1 : ℕ) : ℝ) = (n : ℝ) - 2 * l - 2 by push_cast; ring,
    show 2 * l + 1 + 1 = 2 * (l + 1) by omega] at hev0
  have hne1 : ((2 * (l + 1))! : ℝ) / (n ! : ℝ) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (2 * (l + 1)).factorial_ne_zero)
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  exact eval_zero_jacobiPoly_symm_even_ne_zero
    (α := (n : ℝ) - 2 * l - 2) (by push_cast at hα ⊢; linarith) (l + 1)
    ((mul_eq_zero.mp hev0.symm).resolve_left (mul_ne_zero hne1 (pow_ne_zero _ (by norm_num))))

end RootFactorizationAndAlternatingSigns

section ClassicalIccCentralEval

/-- The `r`-th derivative of `(X² - 1)ⁿ / (2ⁿ n!)` in `ℝ[X]`. For `r = n - m` (`m ≤ n`), this
is the `m`-th antiderivative of the classical Legendre polynomial on `[-1, 1]`. -/
def legendreIccDeriv (n r : ℕ) : ℝ[X] :=
  C ((2 ^ n * (n ! : ℝ))⁻¹) * derivative^[r] ((X ^ 2 - 1 : ℝ[X]) ^ n)

/-- Definitional expansion of `legendreIccDeriv`. -/
theorem legendreIccDeriv_def (n r : ℕ) :
    legendreIccDeriv n r = C ((2 ^ n * (n ! : ℝ))⁻¹) * derivative^[r] ((X ^ 2 - 1 : ℝ[X]) ^ n) := by
  rfl

/-- Derivative step for `legendreIccDeriv`. -/
@[simp]
theorem derivative_legendreIccDeriv (n r : ℕ) :
    derivative (legendreIccDeriv n r) = legendreIccDeriv n (r + 1) := by
  rw [legendreIccDeriv_def, legendreIccDeriv_def, derivative_C_mul, Function.iterate_succ_apply']

/-- Classical `[-1, 1]` Rodrigues formula: `legendreIccDeriv n n` equals `legendre n` mapped
into `ℝ[X]`. -/
theorem legendreIccDeriv_self (n : ℕ) :
    legendreIccDeriv n n = (legendre n).map (algebraMap ℚ ℝ) := by
  have h := congrArg (Polynomial.map (algebraMap ℚ ℝ)) (legendre_eq_rodrigues n)
  rw [Polynomial.map_mul, Polynomial.map_C, map_inv₀, map_mul, map_pow, map_ofNat,
    map_natCast, ← iterate_derivative_map, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_pow, map_X, Polynomial.map_one] at h
  exact (legendreIccDeriv_def n n).trans h.symm

/-- Scaling bridge between `legendreIccDeriv` on `[-1, 1]` and `legendreUnitDeriv` on `[0, 1]`. -/
theorem two_pow_mul_legendreIccDeriv_comp (n r : ℕ) :
    C ((2 : ℝ) ^ r) * (legendreIccDeriv n r).comp (C 2 * X - 1) =
      C ((2 : ℝ) ^ n) * legendreUnitDeriv n r := by
  have hlin := ((X ^ 2 - 1 : ℝ[X]) ^ n).iterate_derivative_comp_C_mul_X_add_C 2 (-1) r
  rw [← two_mul_X_sub_one_eq', pow_comp, X_sq_sub_one_comp_two_mul_X_sub_one', mul_pow,
    ← map_pow, iterate_derivative_C_mul] at hlin
  have hscale := congrArg (C ((2 ^ n * (n ! : ℝ))⁻¹) * ·) hlin
  have hL : C ((2 ^ n * (n ! : ℝ))⁻¹) *
      (C ((2 : ℝ) ^ r) * (derivative^[r] ((X ^ 2 - 1 : ℝ[X]) ^ n)).comp (C 2 * X - 1)) =
      C ((2 : ℝ) ^ r) * (legendreIccDeriv n r).comp (C 2 * X - 1) := by
    rw [legendreIccDeriv_def, mul_comp, C_comp, mul_left_comm]
  have hR : C ((2 ^ n * (n ! : ℝ))⁻¹) * (C ((4 : ℝ) ^ n) * derivative^[r] ((X ^ 2 - X) ^ n)) =
      C ((2 : ℝ) ^ n) * legendreUnitDeriv n r := by
    rw [legendreUnitDeriv_def, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
    congr 2
    rw [show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← mul_pow]; norm_num]
    field_simp [pow_ne_zero n (two_ne_zero' ℝ), Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  rw [← hL, ← hR, hscale]

/-- Explicit affine bridge `(legendreIccDeriv n r).comp (2 X - 1) = 2^(n - r) legendreUnitDeriv n r`
for `r ≤ n`. -/
theorem legendreIccDeriv_comp_two_mul_X_sub_one {n r : ℕ} (hrn : r ≤ n) :
    (legendreIccDeriv n r).comp (C 2 * X - 1) =
      C ((2 : ℝ) ^ (n - r)) * legendreUnitDeriv n r := by
  refine mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero r (two_ne_zero' ℝ))) ?_
  rw [two_pow_mul_legendreIccDeriv_comp, ← mul_assoc, ← C_mul, ← pow_add, Nat.add_sub_of_le hrn]

/-- Pointwise affine scaling relating `legendreIccDeriv n r` and `legendreUnitDeriv n r` for
`r ≤ n`. -/
theorem legendreIccDeriv_eval_two_mul_sub_one {n r : ℕ} (hrn : r ≤ n) (x : ℝ) :
    (legendreIccDeriv n r).eval (2 * x - 1) =
      (2 : ℝ) ^ (n - r) * (legendreUnitDeriv n r).eval x := by
  simpa [eval_comp] using congrArg (eval x) (legendreIccDeriv_comp_two_mul_X_sub_one hrn)

private lemma comp_reflection_sign' {p : ℝ[X]} {c : ℝ} {r : ℕ} (q : ℝ[X])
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

/-- Reflection parity of `legendreIccDeriv n r` on `[-1, 1]`. -/
theorem legendreIccDeriv_comp_neg (n r : ℕ) :
    (legendreIccDeriv n r).comp (-X) = C ((-1 : ℝ) ^ r) * legendreIccDeriv n r := by
  have hlin := ((X ^ 2 - 1 : ℝ[X]) ^ n).iterate_derivative_comp_C_mul_X (-1 : ℝ) r
  rw [show C (-1 : ℝ) * X = -X by simp, pow_comp, X_sq_sub_one_comp_neg_X] at hlin
  rw [legendreIccDeriv_def]; exact comp_reflection_sign' (-X) hlin

/-- Pointwise reflection parity of `legendreIccDeriv n r`. -/
theorem legendreIccDeriv_eval_neg (n r : ℕ) (x : ℝ) :
    (legendreIccDeriv n r).eval (-x) = (-1 : ℝ) ^ r * (legendreIccDeriv n r).eval x := by
  simpa [eval_comp] using congrArg (eval x) (legendreIccDeriv_comp_neg n r)

/-- Odd-order derivatives of `(X² - 1)ⁿ / (2ⁿ n!)` vanish at `0`. -/
theorem legendreIccDeriv_eval_zero_of_odd {r : ℕ} (hr : Odd r) (n : ℕ) :
    (legendreIccDeriv n r).eval 0 = 0 := by
  have h := legendreIccDeriv_eval_neg n r 0
  rw [neg_zero, hr.neg_one_pow, neg_one_mul] at h; linarith

/-- Central evaluation at `0` for even derivative order `2 * m` (`m ≤ n`):
`(legendreIccDeriv n (2m)).eval 0 = (-1)^(n - m) * C(n, m) * (2m)! / (2ⁿ n!)`. -/
theorem legendreIccDeriv_eval_zero_two_mul {n m : ℕ} (hmn : m ≤ n) :
    (legendreIccDeriv n (2 * m)).eval 0 =
      (-1 : ℝ) ^ (n - m) * (n.choose m : ℝ) * ((2 * m)! : ℝ) / (2 ^ n * (n ! : ℝ)) := by
  have hbin : (X ^ 2 - 1 : ℝ[X]) ^ n =
      ∑ j ∈ range (n + 1), C ((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ)) * X ^ (2 * j) := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, show (-1 : ℝ[X]) ^ (n - j) = C ((-1 : ℝ) ^ (n - j)) by simp, ← C_eq_natCast,
      map_mul]; ring
  rw [legendreIccDeriv_def, hbin, iterate_derivative_sum, eval_mul, eval_C, eval_finsetSum]
  simp_rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul, eval_mul, eval_C,
    eval_pow, eval_X]
  rw [Finset.sum_eq_single m]
  · simp [Nat.descFactorial_self, div_eq_inv_mul, mul_assoc]
  · intro j _ hjm
    rcases lt_or_gt_of_ne hjm with hlt | hgt
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 2 * j < 2 * m)]
    · simp [zero_pow (by omega : 2 * j - 2 * m ≠ 0)]
  · exact fun hm' ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hm'

/-- Double-factorial identity for the weighted squared central value at `0` when `m + 2 ≤ n`:
`((legendreIccDeriv (n - 2) (2m)).eval 0)² * (n - 3/2) =
  ((2m - 1)‼)² * (2n - 3) / (2^(2n - (2m + 2) - 1) * ((n - (m + 1) - 1)!)²)`. -/
theorem legendreIccDeriv_sub_two_eval_zero_sq_mul {n m : ℕ} (hmn : m + 2 ≤ n) :
    ((legendreIccDeriv (n - 2) (2 * m)).eval 0) ^ 2 * ((n : ℝ) - 3 / 2) =
      (((2 * m - 1)‼ : ℝ) ^ 2 * (2 * (n : ℝ) - 3)) /
        (2 ^ (2 * n - (2 * m + 2) - 1) * (((n - (m + 1) - 1)! : ℝ) ^ 2)) := by
  rw [legendreIccDeriv_eval_zero_two_mul (by omega : m ≤ n - 2)]
  have hchoose : ((n - 2).choose m : ℝ) =
      ((n - 2)! : ℝ) / ((m ! : ℝ) * ((n - 2 - m)! : ℝ)) := by
    rw [eq_div_iff (by positivity), ← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ n - 2)
  have hfac_df : ((2 * m)! : ℝ) = (2 : ℝ) ^ m * (m ! : ℝ) * ((2 * m - 1)‼ : ℝ) := by
    cases m with
    | zero => simp
    | succ j =>
      have h1 := Nat.factorial_eq_mul_doubleFactorial (2 * j + 1)
      have h2 := Nat.doubleFactorial_two_mul (j + 1)
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega] at h2 ⊢; rw [h1, h2]; push_cast; ring
  have h2pow : (2 : ℝ) ^ (n - 2) * 2 ^ (n - 2) =
      (2 : ℝ) ^ (2 * m) * 2 ^ (2 * n - (2 * m + 2) - 1) / 2 := by
    rw [← pow_add, ← pow_add,
      show 2 * m + (2 * n - (2 * m + 2) - 1) = (n - 2 + (n - 2)) + 1 by omega, pow_succ]; ring
  rw [hchoose, hfac_df, show (n - 2 - m : ℕ) = n - (m + 1) - 1 by omega]
  have hne1 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hne2 : ((n - (m + 1) - 1)! : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (n - (m + 1) - 1).factorial_ne_zero
  have hne3 : ((n - 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - 2).factorial_ne_zero
  have hne4 : (2 : ℝ) ^ (n - 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hne5 : (2 : ℝ) ^ (2 * n - (2 * m + 2) - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  calc ((-1 : ℝ) ^ (n - (m + 1) - 1) *
          (((n - 2)! : ℝ) / ((m ! : ℝ) * ((n - (m + 1) - 1)! : ℝ))) *
          ((2 : ℝ) ^ m * (m ! : ℝ) * ((2 * m - 1)‼ : ℝ)) /
          (2 ^ (n - 2) * ((n - 2)! : ℝ))) ^ 2 * ((n : ℝ) - 3 / 2)
      = (((-1 : ℝ) ^ (n - (m + 1) - 1)) ^ 2 * ((2 : ℝ) ^ m) ^ 2 * ((2 * m - 1)‼ : ℝ) ^ 2 *
          ((n : ℝ) - 3 / 2)) /
          (((2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ (n - 2)) * ((n - (m + 1) - 1)! : ℝ) ^ 2) := by
        field_simp [hne1, hne2, hne3, hne4]
    _ = (1 * (2 : ℝ) ^ (2 * m) * ((2 * m - 1)‼ : ℝ) ^ 2 * ((2 * (n : ℝ) - 3) / 2)) /
          (((2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (2 * n - (2 * m + 2) - 1) / 2) *
            ((n - (m + 1) - 1)! : ℝ) ^ 2) := by
        rw [show ((-1 : ℝ) ^ (n - (m + 1) - 1)) ^ 2 = 1 by
              rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow],
          show ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (2 * m) by rw [← pow_mul, mul_comm],
          show (n : ℝ) - 3 / 2 = (2 * (n : ℝ) - 3) / 2 by ring, h2pow]
    _ = _ := by field_simp [hne2, hne5]

end ClassicalIccCentralEval

end Papers.arxiv_2606_22646
