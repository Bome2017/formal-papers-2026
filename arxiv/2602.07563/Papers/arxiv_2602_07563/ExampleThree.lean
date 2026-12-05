module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Moment generating
   functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 (v1),
   https://arxiv.org/abs/2602.07563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2602_07563.RationalCumulants

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# The 3 × 3 Perfect Matching Example, Density, Cumulants, and Non-Integer Cancellation

This module formalizes in Lean with standard axioms the complete $3 \times 3$ minimum perfect
matching generating function calculation, probability density function, Laplace transform, exact
first three cumulants, and the $F_{3,3,10/3}$ denominator-degree cancellation example from
Johan Wästlund, *Moment generating functions in combinatorial optimization: Bipartite matching*
(`arXiv:2602.07563v1`).

## Main declarations

* `Papers.arxiv_2602_07563.mgfRat_three_three_three`: explicit rational formula
  $F_{3,3,3}(t) = \frac{6(162 - 90t + 16t^2 - t^3)}{(4 - t)(3 - t)^5}$, together with all eight
  intermediate ghost generating functions $F_{k,3,k}^{(d)}$ for $1 \le k \le 3$.
* `Papers.arxiv_2602_07563.ghostRat_three_three_ten_thirds_zero`,
  `Papers.arxiv_2602_07563.natDegree_denom_ghostRat_three_three_ten_thirds`: explicit rational
  formula for $F_{3,3,10/3}^{(0)}(t)$ demonstrating cancellation of $(4 - t)$ and reduced
  denominator degree $5 < \binom{4}{2}$.
* `Papers.arxiv_2602_07563.density333`, `Papers.arxiv_2602_07563.density333_nonneg`,
  `Papers.arxiv_2602_07563.integral_exp_mul_density333`,
  `Papers.arxiv_2602_07563.integral_density333`: the piecewise-smooth probability density
  $f_{3,3,3}^{(0)}(x)$, its global nonnegativity, its Laplace transform on $\mathrm{Re}(z) < 3$,
  and unit total mass.
* `Papers.arxiv_2602_07563.ratFirstCumulant_three_three_three`,
  `Papers.arxiv_2602_07563.ratSecondCumulant_three_three_three`,
  `Papers.arxiv_2602_07563.ratThirdCumulant_three_three_three`: exact cumulants
  $\kappa_1 = 49/36$, $\kappa_2 = 73/144$, and $\kappa_3 = 8185/23328$.

## Source correspondence

* Section `\ref{S:example}`, equations `\eqref{finally}` and `\eqref{densityExample}`:
  `mgfRat_three_three_three`, `density333`, `density333_nonneg`, `integral_exp_mul_density333`,
  `integral_density333`, `ratFirstCumulant_three_three_three`,
  `ratSecondCumulant_three_three_three`, `ratThirdCumulant_three_three_three`.
* Section `\ref{S:observations}`, remark following Proposition `\ref{P:polynomialDegrees}`:
  `ghostRat_three_three_ten_thirds_zero`, `natDegree_denom_ghostRat_three_three_ten_thirds`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

open scoped Polynomial Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2602_07563

/-! ### 4. The $3 \times 3$ Perfect Matching Example and Non-Integer Cancellation -/

private theorem ratFunc_C_eq_algebraMap_nat (a : ℕ) :
    RatFunc.C (a : ℂ) = (a : RatFunc ℂ) := by
  rw [← RatFunc.algebraMap_C, Polynomial.C_eq_natCast, map_natCast]

private theorem ratFunc_C_div (a b : ℂ) :
    RatFunc.C (a / b) = RatFunc.C a / RatFunc.C b := map_div₀ RatFunc.C a b

private theorem ratFunc_lin_ne_zero (a b : ℕ) (hb : b ≠ 0) :
    (a : RatFunc ℂ) - (b : RatFunc ℂ) * RatFunc.X ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← map_natCast (algebraMap ℂ[X] (RatFunc ℂ)) a,
    ← map_natCast (algebraMap ℂ[X] (RatFunc ℂ)) b, ← map_mul, ← map_sub]
  refine RatFunc.algebraMap_ne_zero fun h ↦ ?_
  have h0 := congrArg (Polynomial.eval 0) h
  have h1 := congrArg (Polynomial.eval 1) h
  simp only [Polynomial.eval_sub, Polynomial.eval_natCast, Polynomial.eval_mul, Polynomial.eval_X,
    mul_zero, sub_zero, Polynomial.eval_zero, mul_one] at h0 h1
  rw [h0, zero_sub, neg_eq_zero] at h1
  exact hb (Nat.cast_eq_zero.mp h1)

private theorem ratFunc_sub_X_ne_zero (a : ℕ) : (a : RatFunc ℂ) - RatFunc.X ≠ 0 := by
  simpa using ratFunc_lin_ne_zero a 1 one_ne_zero

/-- Explicit rational formula $F_{1,3,1}^{(1)}(t) = 1 / (3 - t)$. -/
theorem ghostRat_one_three_one_one :
    ghostRat 1 3 1 1 = 1 / algebraMap ℂ[X] (RatFunc ℂ) (3 - Polynomial.X) := by
  have h3 : (3 : RatFunc ℂ) - RatFunc.X ≠ 0 := ratFunc_sub_X_ne_zero 3
  rw [ghostRat_pos_right le_rfl le_rfl le_rfl, Nat.sub_self, ghostRat_zero,
    ghostRat_of_gt 1 3 1 (by omega : 1 < 2), ghostRat_of_gt 0 3 (1 - 1) (by omega : 0 < 1)]
  have hlin : (1 : RatFunc ℂ) -
      RatFunc.C (((1 : ℕ) : ℂ) / ((3 - ((1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ)) * 1)) * RatFunc.X =
        (3 - RatFunc.X) / 3 := by
    rw [show (((1 : ℕ) : ℂ) / ((3 - ((1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ)) * 1)) = (1 : ℂ) / (3 : ℕ) by
        norm_num,
      ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 3, map_one]; norm_num; ring
  have hc : RatFunc.C (1 / (3 - ((1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ))) = (1 / 3 : RatFunc ℂ) := by
    rw [show (1 / (3 - ((1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ))) = (1 : ℂ) / (3 : ℕ) by norm_num,
      ratFunc_C_div, map_one, ratFunc_C_eq_algebraMap_nat 3]; norm_num
  rw [hlin, hc]; simp only [map_sub, map_ofNat, RatFunc.algebraMap_X]
  field_simp; ring

/-- Explicit rational formula $F_{2,3,2}^{(2)}(t) = 1 / (3 - t)^2$. -/
theorem ghostRat_two_three_two_two :
    ghostRat 2 3 2 2 = 1 / algebraMap ℂ[X] (RatFunc ℂ) ((3 - Polynomial.X) ^ 2) := by
  have h3 : (3 : RatFunc ℂ) - RatFunc.X ≠ 0 := ratFunc_sub_X_ne_zero 3
  rw [ghostRat_pos_right (by omega) (by omega) le_rfl, show (2 - 1 : ℕ) = 1 from rfl,
    show (2 : ℂ) - 1 = 1 by norm_num, ghostRat_one_three_one_one,
    ghostRat_of_gt 2 3 2 (by omega : 2 < 3), ghostRat_of_gt 1 3 1 (by omega : 1 < 2)]
  have hlin : (1 : RatFunc ℂ) -
      RatFunc.C (((2 : ℕ) : ℂ) / ((3 - ((2 : ℕ) : ℂ) + ((2 : ℕ) : ℂ)) * 2)) * RatFunc.X =
        (3 - RatFunc.X) / 3 := by
    rw [show (((2 : ℕ) : ℂ) / ((3 - ((2 : ℕ) : ℂ) + ((2 : ℕ) : ℂ)) * 2)) = (1 : ℂ) / (3 : ℕ) by
        norm_num,
      ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 3, map_one]; norm_num; ring
  have hc : RatFunc.C (1 / (3 - ((2 : ℕ) : ℂ) + ((2 : ℕ) : ℂ))) = (1 / 3 : RatFunc ℂ) := by
    rw [show (1 / (3 - ((2 : ℕ) : ℂ) + ((2 : ℕ) : ℂ))) = (1 : ℂ) / (3 : ℕ) by norm_num,
      ratFunc_C_div, map_one, ratFunc_C_eq_algebraMap_nat 3]; norm_num
  rw [hlin, hc]; simp only [map_pow, map_sub, map_ofNat, RatFunc.algebraMap_X]
  field_simp; ring

/-- Explicit rational formula $F_{3,3,3}^{(3)}(t) = 1 / (3 - t)^3$. -/
theorem ghostRat_three_three_three_three :
    ghostRat 3 3 3 3 = 1 / algebraMap ℂ[X] (RatFunc ℂ) ((3 - Polynomial.X) ^ 3) := by
  have h3 : (3 : RatFunc ℂ) - RatFunc.X ≠ 0 := ratFunc_sub_X_ne_zero 3
  rw [ghostRat_pos_right (by omega) (by omega) le_rfl, show (3 - 1 : ℕ) = 2 from rfl,
    show (3 : ℂ) - 1 = 2 by norm_num, ghostRat_two_three_two_two,
    ghostRat_of_gt 3 3 3 (by omega : 3 < 4), ghostRat_of_gt 2 3 2 (by omega : 2 < 3)]
  have hlin : (1 : RatFunc ℂ) -
      RatFunc.C (((3 : ℕ) : ℂ) / ((3 - ((3 : ℕ) : ℂ) + ((3 : ℕ) : ℂ)) * 3)) * RatFunc.X =
        (3 - RatFunc.X) / 3 := by
    rw [show (((3 : ℕ) : ℂ) / ((3 - ((3 : ℕ) : ℂ) + ((3 : ℕ) : ℂ)) * 3)) = (1 : ℂ) / (3 : ℕ) by
        norm_num,
      ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 3, map_one]; norm_num; ring
  have hc : RatFunc.C (1 / (3 - ((3 : ℕ) : ℂ) + ((3 : ℕ) : ℂ))) = (1 / 3 : RatFunc ℂ) := by
    rw [show (1 / (3 - ((3 : ℕ) : ℂ) + ((3 : ℕ) : ℂ))) = (1 : ℂ) / (3 : ℕ) by norm_num,
      ratFunc_C_div, map_one, ratFunc_C_eq_algebraMap_nat 3]; norm_num
  rw [hlin, hc]; simp only [map_pow, map_sub, map_ofNat, RatFunc.algebraMap_X]
  field_simp; ring

/-- Explicit rational formula $F_{1,3,1}^{(0)}(t) = 3 / (3 - t)$. -/
theorem ghostRat_one_three_one_zero :
    ghostRat 1 3 1 0 = 3 / algebraMap ℂ[X] (RatFunc ℂ) (3 - Polynomial.X) := by
  have h3 : (3 : RatFunc ℂ) - RatFunc.X ≠ 0 := ratFunc_sub_X_ne_zero 3
  rw [ghostRat_zero_right le_rfl, ghostRat_one_three_one_one,
    show (1 - 1 : ℕ) = 0 from rfl, ghostRat_zero, div_self one_ne_zero, map_one]
  simp only [map_sub, map_ofNat, RatFunc.algebraMap_X]
  field_simp; ring

/-- Explicit rational formula $F_{2,3,2}^{(1)}(t) = 6 (5 - t) / ((4 - t)(3 - t)^2)$. -/
theorem ghostRat_two_three_two_one :
    ghostRat 2 3 2 1 =
      algebraMap ℂ[X] (RatFunc ℂ) (6 * (5 - Polynomial.X)) /
        algebraMap ℂ[X] (RatFunc ℂ) ((4 - Polynomial.X) * (3 - Polynomial.X) ^ 2) := by
  have h3 : (3 : RatFunc ℂ) - RatFunc.X ≠ 0 := ratFunc_sub_X_ne_zero 3
  have h4 : (4 : RatFunc ℂ) - RatFunc.X ≠ 0 := ratFunc_sub_X_ne_zero 4
  rw [ghostRat_pos_right (by omega) le_rfl (by omega), show (2 - 1 : ℕ) = 1 from rfl,
    show (1 - 1 : ℕ) = 0 from rfl, show (2 : ℂ) - 1 = 1 by norm_num,
    ghostRat_one_three_one_zero, ghostRat_two_three_two_two, ghostRat_one_three_one_one]
  have hlin : (1 : RatFunc ℂ) -
      RatFunc.C (((1 : ℕ) : ℂ) / ((3 - ((2 : ℕ) : ℂ) + ((1 : ℕ) : ℂ)) * 2)) * RatFunc.X =
        (4 - RatFunc.X) / 4 := by
    rw [show (((1 : ℕ) : ℂ) / ((3 - ((2 : ℕ) : ℂ) + ((1 : ℕ) : ℂ)) * 2)) = (1 : ℂ) / (4 : ℕ) by
        norm_num,
      ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 4, map_one]; norm_num; ring
  have hc1 : RatFunc.C (1 / (3 - ((2 : ℕ) : ℂ) + ((1 : ℕ) : ℂ))) = (1 / 2 : RatFunc ℂ) := by
    rw [show (1 / (3 - ((2 : ℕ) : ℂ) + ((1 : ℕ) : ℂ))) = (1 : ℂ) / (2 : ℕ) by norm_num,
      ratFunc_C_div, map_one, ratFunc_C_eq_algebraMap_nat 2]; norm_num
  have hc2 : RatFunc.C (((1 + 1 : ℕ) : ℂ) / 2) = (1 : RatFunc ℂ) := by
    rw [show (((1 + 1 : ℕ) : ℂ) / 2) = 1 by norm_num, map_one]
  rw [hlin, hc1, hc2]; simp only [map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_X]
  field_simp; ring

/-- Explicit rational formula $F_{2,3,2}^{(0)}(t) = 6 (6 - t) / ((4 - t)(3 - t)^2)$. -/
theorem ghostRat_two_three_two_zero :
    ghostRat 2 3 2 0 =
      algebraMap ℂ[X] (RatFunc ℂ) (6 * (6 - Polynomial.X)) /
        algebraMap ℂ[X] (RatFunc ℂ) ((4 - Polynomial.X) * (3 - Polynomial.X) ^ 2) := by
  have h3 : (3 : RatFunc ℂ) - RatFunc.X ≠ 0 := ratFunc_sub_X_ne_zero 3
  have h4 : (4 : RatFunc ℂ) - RatFunc.X ≠ 0 := ratFunc_sub_X_ne_zero 4
  rw [ghostRat_zero_right (by omega), ghostRat_two_three_two_one, show (2 - 1 : ℕ) = 1 from rfl,
    show (2 : ℂ) - 1 = 1 by norm_num, ghostRat_one_three_one_zero]
  have hc : RatFunc.C (1 / (2 : ℂ)) = (1 / 2 : RatFunc ℂ) := by
    rw [show (1 / (2 : ℂ)) = (1 : ℂ) / (2 : ℕ) by norm_num,
      ratFunc_C_div, map_one, ratFunc_C_eq_algebraMap_nat 2]; norm_num
  rw [hc]; simp only [map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_X]
  field_simp; ring

/-- Explicit rational formula $F_{3,3,3}^{(2)}(t) = 9 (19 - 9t + t^2) / ((4 - t)(3 - t)^4)$. -/
theorem ghostRat_three_three_three_two :
    ghostRat 3 3 3 2 =
      algebraMap ℂ[X] (RatFunc ℂ) (9 * (19 - 9 * Polynomial.X + Polynomial.X ^ 2)) /
        algebraMap ℂ[X] (RatFunc ℂ) ((4 - Polynomial.X) * (3 - Polynomial.X) ^ 4) := by
  have h3 : (3 : RatFunc ℂ) - RatFunc.X ≠ 0 := ratFunc_sub_X_ne_zero 3
  have h4 : (4 : RatFunc ℂ) - RatFunc.X ≠ 0 := ratFunc_sub_X_ne_zero 4
  rw [ghostRat_pos_right (by omega) (by omega) (by omega), show (3 - 1 : ℕ) = 2 from rfl,
    show (2 - 1 : ℕ) = 1 from rfl, show (3 : ℂ) - 1 = 2 by norm_num,
    ghostRat_two_three_two_one, ghostRat_three_three_three_three, ghostRat_two_three_two_two]
  have hlin : (1 : RatFunc ℂ) -
      RatFunc.C (((2 : ℕ) : ℂ) / ((3 - ((3 : ℕ) : ℂ) + ((2 : ℕ) : ℂ)) * 3)) * RatFunc.X =
        (3 - RatFunc.X) / 3 := by
    rw [show (((2 : ℕ) : ℂ) / ((3 - ((3 : ℕ) : ℂ) + ((2 : ℕ) : ℂ)) * 3)) = (1 : ℂ) / (3 : ℕ) by
        norm_num,
      ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 3, map_one]; norm_num; ring
  have hc1 : RatFunc.C (1 / (3 - ((3 : ℕ) : ℂ) + ((2 : ℕ) : ℂ))) = (1 / 2 : RatFunc ℂ) := by
    rw [show (1 / (3 - ((3 : ℕ) : ℂ) + ((2 : ℕ) : ℂ))) = (1 : ℂ) / (2 : ℕ) by norm_num,
      ratFunc_C_div, map_one, ratFunc_C_eq_algebraMap_nat 2]; norm_num
  have hc2 : RatFunc.C (((2 + 1 : ℕ) : ℂ) / 3) = (1 : RatFunc ℂ) := by
    rw [show (((2 + 1 : ℕ) : ℂ) / 3) = 1 by norm_num, map_one]
  rw [hlin, hc1, hc2]
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, RatFunc.algebraMap_X]
  field_simp; ring

/-- Explicit rational formula
$F_{3,3,3}^{(1)}(t) = 18 (99 - 65t + 14t^2 - t^3) / ((4 - t)(3 - t)^5)$. -/
theorem ghostRat_three_three_three_one :
    ghostRat 3 3 3 1 =
      algebraMap ℂ[X] (RatFunc ℂ)
          (18 * (99 - 65 * Polynomial.X + 14 * Polynomial.X ^ 2 - Polynomial.X ^ 3)) /
        algebraMap ℂ[X] (RatFunc ℂ) ((4 - Polynomial.X) * (3 - Polynomial.X) ^ 5) := by
  have h3 : (3 : RatFunc ℂ) - RatFunc.X ≠ 0 := ratFunc_sub_X_ne_zero 3
  have h4 : (4 : RatFunc ℂ) - RatFunc.X ≠ 0 := ratFunc_sub_X_ne_zero 4
  rw [ghostRat_pos_right (by omega) le_rfl (by omega), show (3 - 1 : ℕ) = 2 from rfl,
    show (1 - 1 : ℕ) = 0 from rfl, show (3 : ℂ) - 1 = 2 by norm_num,
    ghostRat_two_three_two_zero, ghostRat_three_three_three_two, ghostRat_two_three_two_one]
  have hlin : (1 : RatFunc ℂ) -
      RatFunc.C (((1 : ℕ) : ℂ) / ((3 - ((3 : ℕ) : ℂ) + ((1 : ℕ) : ℂ)) * 3)) * RatFunc.X =
        (3 - RatFunc.X) / 3 := by
    rw [show (((1 : ℕ) : ℂ) / ((3 - ((3 : ℕ) : ℂ) + ((1 : ℕ) : ℂ)) * 3)) = (1 : ℂ) / (3 : ℕ) by
        norm_num,
      ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 3, map_one]; norm_num; ring
  have hc1 : RatFunc.C (1 / (3 - ((3 : ℕ) : ℂ) + ((1 : ℕ) : ℂ))) = (1 : RatFunc ℂ) := by
    rw [show (1 / (3 - ((3 : ℕ) : ℂ) + ((1 : ℕ) : ℂ))) = 1 by norm_num, map_one]
  have hc2 : RatFunc.C (((1 + 1 : ℕ) : ℂ) / 3) = (2 / 3 : RatFunc ℂ) := by
    rw [show (((1 + 1 : ℕ) : ℂ) / 3) = ((2 : ℕ) : ℂ) / (3 : ℕ) by norm_num,
      ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 2, ratFunc_C_eq_algebraMap_nat 3]; norm_num
  rw [hlin, hc1, hc2]
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, RatFunc.algebraMap_X]
  field_simp; ring

/-- Closed-form rational moment generating function
$F_{3,3,3}^{(0)}(t) = 6 (162 - 90t + 16t^2 - t^3) / ((4 - t)(3 - t)^5)$ for $3 \times 3$ perfect
matching. -/
theorem mgfRat_three_three_three :
    mgfRat 3 3 3 =
      algebraMap ℂ[X] (RatFunc ℂ)
          (6 * (162 - 90 * Polynomial.X + 16 * Polynomial.X ^ 2 - Polynomial.X ^ 3)) /
        algebraMap ℂ[X] (RatFunc ℂ) ((4 - Polynomial.X) * (3 - Polynomial.X) ^ 5) := by
  have h3 : (3 : RatFunc ℂ) - RatFunc.X ≠ 0 := ratFunc_sub_X_ne_zero 3
  have h4 : (4 : RatFunc ℂ) - RatFunc.X ≠ 0 := ratFunc_sub_X_ne_zero 4
  rw [mgfRat_def, show ((3 : ℕ) : ℂ) = 3 by norm_num, ghostRat_zero_right (by omega),
    ghostRat_three_three_three_one, show (3 - 1 : ℕ) = 2 from rfl,
    show (3 : ℂ) - 1 = 2 by norm_num, ghostRat_two_three_two_zero]
  have hc : RatFunc.C (1 / (3 : ℂ)) = (1 / 3 : RatFunc ℂ) := by
    rw [show (1 / (3 : ℂ)) = (1 : ℂ) / (3 : ℕ) by norm_num,
      ratFunc_C_div, map_one, ratFunc_C_eq_algebraMap_nat 3]; norm_num
  rw [hc]; simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, RatFunc.algebraMap_X]
  field_simp; ring

/-- Non-integer cancellation identity
$F_{3,3,10/3}^{(0)}(t) = \frac{280 (350 - 85t + 6t^2)}{(7 - 2t)(14 - 3t)(10 - 3t)^3}$, in which
the factor $(4 - t)$ cancels between numerator and denominator. -/
theorem ghostRat_three_three_ten_thirds_zero :
    ghostRat 3 3 (10 / 3 : ℂ) 0 =
      algebraMap ℂ[X] (RatFunc ℂ) (280 * (350 - 85 * Polynomial.X + 6 * Polynomial.X ^ 2)) /
        algebraMap ℂ[X] (RatFunc ℂ)
          ((7 - 2 * Polynomial.X) * (14 - 3 * Polynomial.X) * (10 - 3 * Polynomial.X) ^ 3) := by
  have h10 : (10 : RatFunc ℂ) - 3 * RatFunc.X ≠ 0 := by
    simpa using ratFunc_lin_ne_zero 10 3 (by omega)
  have h14 : (14 : RatFunc ℂ) - 3 * RatFunc.X ≠ 0 := by
    simpa using ratFunc_lin_ne_zero 14 3 (by omega)
  have h7 : (7 : RatFunc ℂ) - 2 * RatFunc.X ≠ 0 := by
    simpa using ratFunc_lin_ne_zero 7 2 (by omega)
  have h4 : (4 : RatFunc ℂ) - RatFunc.X ≠ 0 := ratFunc_sub_X_ne_zero 4
  have hg11 : ghostRat 1 3 (4 / 3 : ℂ) 1 = 4 / (3 * (4 - RatFunc.X)) := by
    rw [ghostRat_pos_right le_rfl le_rfl le_rfl, Nat.sub_self, ghostRat_zero,
      ghostRat_of_gt 1 3 (4 / 3) (by omega), ghostRat_of_gt 0 3 (4 / 3 - 1) (by omega)]
    have hl : (1 : RatFunc ℂ) -
        RatFunc.C (((1 : ℕ) : ℂ) / ((3 - ((1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ)) * (4 / 3))) *
          RatFunc.X = (4 - RatFunc.X) / 4 := by
      rw [show (((1 : ℕ) : ℂ) / ((3 - ((1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ)) * (4 / 3))) =
          (1 : ℂ) / (4 : ℕ) by norm_num,
        ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 4, map_one]; norm_num; ring
    have hc : RatFunc.C (1 / (3 - ((1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ))) = 1 / 3 := by
      rw [show (1 / (3 - ((1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ))) = (1 : ℂ) / (3 : ℕ) by norm_num,
        ratFunc_C_div, map_one, ratFunc_C_eq_algebraMap_nat 3]; norm_num
    rw [hl, hc]; field_simp; ring
  have hg10 : ghostRat 1 3 (4 / 3 : ℂ) 0 = 4 / (4 - RatFunc.X) := by
    rw [ghostRat_zero_right le_rfl, hg11, show (1 - 1 : ℕ) = 0 from rfl, ghostRat_zero]
    have hc : RatFunc.C (1 / (4 / 3 : ℂ)) = (3 / 4 : RatFunc ℂ) := by
      rw [show (1 / (4 / 3 : ℂ)) = ((3 : ℕ) : ℂ) / (4 : ℕ) by norm_num,
        ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 3, ratFunc_C_eq_algebraMap_nat 4]; norm_num
    rw [hc]; field_simp; ring
  have hg22 : ghostRat 2 3 (7 / 3 : ℂ) 2 =
      28 / (9 * ((7 - 2 * RatFunc.X) * (4 - RatFunc.X))) := by
    rw [ghostRat_pos_right (by omega) (by omega) le_rfl, show (2 - 1 : ℕ) = 1 from rfl,
      show (7 / 3 : ℂ) - 1 = 4 / 3 by norm_num, hg11,
      ghostRat_of_gt 2 3 (7 / 3) (by omega), ghostRat_of_gt 1 3 (4 / 3) (by omega)]
    have hl : (1 : RatFunc ℂ) -
        RatFunc.C (((2 : ℕ) : ℂ) / ((3 - ((2 : ℕ) : ℂ) + ((2 : ℕ) : ℂ)) * (7 / 3))) *
          RatFunc.X = (7 - 2 * RatFunc.X) / 7 := by
      rw [show (((2 : ℕ) : ℂ) / ((3 - ((2 : ℕ) : ℂ) + ((2 : ℕ) : ℂ)) * (7 / 3))) =
          ((2 : ℕ) : ℂ) / (7 : ℕ) by norm_num,
        ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 2, ratFunc_C_eq_algebraMap_nat 7]
      norm_num; ring
    have hc : RatFunc.C (1 / (3 - ((2 : ℕ) : ℂ) + ((2 : ℕ) : ℂ))) = 1 / 3 := by
      rw [show (1 / (3 - ((2 : ℕ) : ℂ) + ((2 : ℕ) : ℂ))) = (1 : ℂ) / (3 : ℕ) by norm_num,
        ratFunc_C_div, map_one, ratFunc_C_eq_algebraMap_nat 3]; norm_num
    rw [hl, hc]; field_simp; ring
  have h7' : (7 : RatFunc ℂ) - RatFunc.X * 2 ≠ 0 := by rwa [mul_comm] at h7
  have hg21 : ghostRat 2 3 (7 / 3 : ℂ) 1 =
      28 * (35 - 6 * RatFunc.X) /
        (3 * ((4 - RatFunc.X) * (7 - 2 * RatFunc.X) * (14 - 3 * RatFunc.X))) := by
    rw [ghostRat_pos_right (by omega) le_rfl (by omega), show (2 - 1 : ℕ) = 1 from rfl,
      show (1 - 1 : ℕ) = 0 from rfl, show (7 / 3 : ℂ) - 1 = 4 / 3 by norm_num,
      hg10, hg22, hg11]
    have hl : (1 : RatFunc ℂ) -
        RatFunc.C (((1 : ℕ) : ℂ) / ((3 - ((2 : ℕ) : ℂ) + ((1 : ℕ) : ℂ)) * (7 / 3))) *
          RatFunc.X = (14 - 3 * RatFunc.X) / 14 := by
      rw [show (((1 : ℕ) : ℂ) / ((3 - ((2 : ℕ) : ℂ) + ((1 : ℕ) : ℂ)) * (7 / 3))) =
          ((3 : ℕ) : ℂ) / (14 : ℕ) by norm_num,
        ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 3, ratFunc_C_eq_algebraMap_nat 14]
      norm_num; ring
    have hc1 : RatFunc.C (1 / (3 - ((2 : ℕ) : ℂ) + ((1 : ℕ) : ℂ))) = 1 / 2 := by
      rw [show (1 / (3 - ((2 : ℕ) : ℂ) + ((1 : ℕ) : ℂ))) = (1 : ℂ) / (2 : ℕ) by norm_num,
        ratFunc_C_div, map_one, ratFunc_C_eq_algebraMap_nat 2]; norm_num
    have hc2 : RatFunc.C (((1 + 1 : ℕ) : ℂ) / (7 / 3)) = 6 / 7 := by
      rw [show (((1 + 1 : ℕ) : ℂ) / (7 / 3)) = ((6 : ℕ) : ℂ) / (7 : ℕ) by norm_num,
        ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 6, ratFunc_C_eq_algebraMap_nat 7]; norm_num
    rw [hl, hc1, hc2]; field_simp [h4, h7, h7', h14]; ring
  have hg20 : ghostRat 2 3 (7 / 3 : ℂ) 0 =
      56 * (7 - RatFunc.X) /
        ((4 - RatFunc.X) * (7 - 2 * RatFunc.X) * (14 - 3 * RatFunc.X)) := by
    rw [ghostRat_zero_right (by omega), hg21, show (2 - 1 : ℕ) = 1 from rfl,
      show (7 / 3 : ℂ) - 1 = 4 / 3 by norm_num, hg10]
    have hc : RatFunc.C (1 / (7 / 3 : ℂ)) = 3 / 7 := by
      rw [show (1 / (7 / 3 : ℂ)) = ((3 : ℕ) : ℂ) / (7 : ℕ) by norm_num,
        ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 3, ratFunc_C_eq_algebraMap_nat 7]; norm_num
    rw [hc]; field_simp [h4, h7, h7', h14]; ring
  have hg33 : ghostRat 3 3 (10 / 3 : ℂ) 3 =
      280 / (27 * ((10 - 3 * RatFunc.X) * (7 - 2 * RatFunc.X) * (4 - RatFunc.X))) := by
    rw [ghostRat_pos_right (by omega) (by omega) le_rfl, show (3 - 1 : ℕ) = 2 from rfl,
      show (10 / 3 : ℂ) - 1 = 7 / 3 by norm_num, hg22,
      ghostRat_of_gt 3 3 (10 / 3) (by omega), ghostRat_of_gt 2 3 (7 / 3) (by omega)]
    have hl : (1 : RatFunc ℂ) -
        RatFunc.C (((3 : ℕ) : ℂ) / ((3 - ((3 : ℕ) : ℂ) + ((3 : ℕ) : ℂ)) * (10 / 3))) *
          RatFunc.X = (10 - 3 * RatFunc.X) / 10 := by
      rw [show (((3 : ℕ) : ℂ) / ((3 - ((3 : ℕ) : ℂ) + ((3 : ℕ) : ℂ)) * (10 / 3))) =
          ((3 : ℕ) : ℂ) / (10 : ℕ) by norm_num,
        ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 3, ratFunc_C_eq_algebraMap_nat 10]
      norm_num; ring
    have hc : RatFunc.C (1 / (3 - ((3 : ℕ) : ℂ) + ((3 : ℕ) : ℂ))) = 1 / 3 := by
      rw [show (1 / (3 - ((3 : ℕ) : ℂ) + ((3 : ℕ) : ℂ))) = (1 : ℂ) / (3 : ℕ) by norm_num,
        ratFunc_C_div, map_one, ratFunc_C_eq_algebraMap_nat 3]; norm_num
    rw [hl, hc]; field_simp [h4, h7, h7', h10]; ring
  have hg32 : ghostRat 3 3 (10 / 3 : ℂ) 2 =
      140 * (1330 - 555 * RatFunc.X + 54 * RatFunc.X ^ 2) /
        (9 * ((4 - RatFunc.X) * (7 - 2 * RatFunc.X) * (14 - 3 * RatFunc.X) *
          (10 - 3 * RatFunc.X) ^ 2)) := by
    rw [ghostRat_pos_right (by omega) (by omega) (by omega), show (3 - 1 : ℕ) = 2 from rfl,
      show (2 - 1 : ℕ) = 1 from rfl, show (10 / 3 : ℂ) - 1 = 7 / 3 by norm_num,
      hg21, hg33, hg22]
    have hl : (1 : RatFunc ℂ) -
        RatFunc.C (((2 : ℕ) : ℂ) / ((3 - ((3 : ℕ) : ℂ) + ((2 : ℕ) : ℂ)) * (10 / 3))) *
          RatFunc.X = (10 - 3 * RatFunc.X) / 10 := by
      rw [show (((2 : ℕ) : ℂ) / ((3 - ((3 : ℕ) : ℂ) + ((2 : ℕ) : ℂ)) * (10 / 3))) =
          ((3 : ℕ) : ℂ) / (10 : ℕ) by norm_num,
        ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 3, ratFunc_C_eq_algebraMap_nat 10]
      norm_num; ring
    have hc1 : RatFunc.C (1 / (3 - ((3 : ℕ) : ℂ) + ((2 : ℕ) : ℂ))) = 1 / 2 := by
      rw [show (1 / (3 - ((3 : ℕ) : ℂ) + ((2 : ℕ) : ℂ))) = (1 : ℂ) / (2 : ℕ) by norm_num,
        ratFunc_C_div, map_one, ratFunc_C_eq_algebraMap_nat 2]; norm_num
    have hc2 : RatFunc.C (((2 + 1 : ℕ) : ℂ) / (10 / 3)) = 9 / 10 := by
      rw [show (((2 + 1 : ℕ) : ℂ) / (10 / 3)) = ((9 : ℕ) : ℂ) / (10 : ℕ) by norm_num,
        ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 9, ratFunc_C_eq_algebraMap_nat 10]; norm_num
    rw [hl, hc1, hc2]; field_simp [h4, h7, h7', h14, h10]; ring
  have hg31 : ghostRat 3 3 (10 / 3 : ℂ) 1 =
      280 * (7700 - 4490 * RatFunc.X + 858 * RatFunc.X ^ 2 - 54 * RatFunc.X ^ 3) /
        (3 * ((4 - RatFunc.X) * (7 - 2 * RatFunc.X) * (14 - 3 * RatFunc.X) *
          (10 - 3 * RatFunc.X) ^ 3)) := by
    rw [ghostRat_pos_right (by omega) le_rfl (by omega), show (3 - 1 : ℕ) = 2 from rfl,
      show (1 - 1 : ℕ) = 0 from rfl, show (10 / 3 : ℂ) - 1 = 7 / 3 by norm_num,
      hg20, hg32, hg21]
    have hl : (1 : RatFunc ℂ) -
        RatFunc.C (((1 : ℕ) : ℂ) / ((3 - ((3 : ℕ) : ℂ) + ((1 : ℕ) : ℂ)) * (10 / 3))) *
          RatFunc.X = (10 - 3 * RatFunc.X) / 10 := by
      rw [show (((1 : ℕ) : ℂ) / ((3 - ((3 : ℕ) : ℂ) + ((1 : ℕ) : ℂ)) * (10 / 3))) =
          ((3 : ℕ) : ℂ) / (10 : ℕ) by norm_num,
        ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 3, ratFunc_C_eq_algebraMap_nat 10]
      norm_num; ring
    have hc1 : RatFunc.C (1 / (3 - ((3 : ℕ) : ℂ) + ((1 : ℕ) : ℂ))) = 1 := by
      rw [show (1 / (3 - ((3 : ℕ) : ℂ) + ((1 : ℕ) : ℂ))) = 1 by norm_num, map_one]
    have hc2 : RatFunc.C (((1 + 1 : ℕ) : ℂ) / (10 / 3)) = 3 / 5 := by
      rw [show (((1 + 1 : ℕ) : ℂ) / (10 / 3)) = ((3 : ℕ) : ℂ) / (5 : ℕ) by norm_num,
        ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 3, ratFunc_C_eq_algebraMap_nat 5]; norm_num
    rw [hl, hc1, hc2]; field_simp [h4, h7, h7', h14, h10]; ring
  rw [ghostRat_zero_right (by omega), hg31, show (3 - 1 : ℕ) = 2 from rfl,
    show (10 / 3 : ℂ) - 1 = 7 / 3 by norm_num, hg20]
  have hc : RatFunc.C (1 / (10 / 3 : ℂ)) = 3 / 10 := by
    rw [show (1 / (10 / 3 : ℂ)) = ((3 : ℕ) : ℂ) / (10 : ℕ) by norm_num,
      ratFunc_C_div, ratFunc_C_eq_algebraMap_nat 3, ratFunc_C_eq_algebraMap_nat 10]; norm_num
  rw [hc]
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, RatFunc.algebraMap_X]
  field_simp [h4, h7, h7', h14, h10]; ring

/-- Because $(4 - t)$ cancels at $k = m = 3$, $n = 10/3$, the reduced denominator of
`ghostRat 3 3 (10 / 3) 0` has degree $5$ rather than $\binom{4}{2} = 6$. -/
theorem natDegree_denom_ghostRat_three_three_ten_thirds :
    (ghostRat 3 3 (10 / 3 : ℂ) 0).denom.natDegree = 5 := by
  set P : ℂ[X] := 280 * (350 - 85 * Polynomial.X + 6 * Polynomial.X ^ 2)
  set Q : ℂ[X] :=
    (7 - 2 * Polynomial.X) * (14 - 3 * Polynomial.X) * (10 - 3 * Polynomial.X) ^ 3
  have hd_lin : ∀ a b : ℂ, b ≠ 0 →
      (Polynomial.C a - Polynomial.C b * Polynomial.X).natDegree = 1 := fun a b hb ↦ by
    rw [show Polynomial.C a - Polynomial.C b * Polynomial.X =
        -(Polynomial.C b * Polynomial.X - Polynomial.C a) by ring,
      Polynomial.natDegree_neg, Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul_X b hb]
  have hd7 : (7 - 2 * Polynomial.X : ℂ[X]).natDegree = 1 := by
    simpa [Polynomial.C_ofNat] using hd_lin 7 2 (by norm_num)
  have hd14 : (14 - 3 * Polynomial.X : ℂ[X]).natDegree = 1 := by
    simpa [Polynomial.C_ofNat] using hd_lin 14 3 (by norm_num)
  have hd10 : (10 - 3 * Polynomial.X : ℂ[X]).natDegree = 1 := by
    simpa [Polynomial.C_ofNat] using hd_lin 10 3 (by norm_num)
  have h7_ne : (7 - 2 * Polynomial.X : ℂ[X]) ≠ 0 := fun h ↦ by simp [h] at hd7
  have h14_ne : (14 - 3 * Polynomial.X : ℂ[X]) ≠ 0 := fun h ↦ by simp [h] at hd14
  have h10_ne : (10 - 3 * Polynomial.X : ℂ[X]) ≠ 0 := fun h ↦ by simp [h] at hd10
  have hQ_deg : Q.natDegree = 5 := by
    dsimp [Q]
    rw [Polynomial.natDegree_mul (mul_ne_zero h7_ne h14_ne) (pow_ne_zero 3 h10_ne),
      Polynomial.natDegree_mul h7_ne h14_ne, Polynomial.natDegree_pow, hd7, hd14, hd10]
  have hQ0 : Q ≠ 0 := mul_ne_zero (mul_ne_zero h7_ne h14_ne) (pow_ne_zero 3 h10_ne)
  set F := ghostRat 3 3 (10 / 3 : ℂ) 0
  have hF : F = algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q :=
    ghostRat_three_three_ten_thirds_zero
  have hdvd : F.denom ∣ Q := hF ▸ RatFunc.denom_div_dvd P Q
  have hle : F.denom.natDegree ≤ 5 := hQ_deg ▸ Polynomial.natDegree_le_of_dvd hdvd hQ0
  have hcop : IsCoprime P Q := by
    refine ⟨Polynomial.C (3643 / 903168000 : ℂ) +
        Polynomial.C (211459 / 21073920000 : ℂ) * Polynomial.X -
        Polynomial.C (213201 / 70246400000 : ℂ) * Polynomial.X ^ 2 +
        Polynomial.C (106131 / 140492800000 : ℂ) * Polynomial.X ^ 3 -
        Polynomial.C (2817 / 70246400000 : ℂ) * Polynomial.X ^ 4,
      Polynomial.C (5573 / 903168000 : ℂ) -
        Polynomial.C (313 / 752640000 : ℂ) * Polynomial.X, ?_⟩
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_univ (α := ℂ)).mono fun z _ ↦ ?_
    simp only [Set.mem_ofPred_eq, P, Q, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    ring
  have hdvd2 : Q ∣ F.denom := by
    have hmul : F.num * Q = P * F.denom := (RatFunc.num_mul_eq_mul_denom_iff hQ0).mpr hF
    exact hcop.symm.dvd_of_dvd_mul_left ⟨F.num, by rw [← hmul, mul_comm]⟩
  have hge : 5 ≤ F.denom.natDegree :=
    hQ_deg ▸ Polynomial.natDegree_le_of_dvd hdvd2 (RatFunc.denom_ne_zero F)
  omega

/-- Explicit probability density function $f_{3,3,3}^{(0)}(x)$ of the $3 \times 3$ minimum
perfect matching cost $C_{3,3,3}$. -/
noncomputable def density333 (x : ℝ) : ℝ :=
  if 0 ≤ x then
    (9 * x ^ 4 / 4 + 12 * x ^ 3 - 15 * x ^ 2 + 36 * x - 36) * Real.exp (-3 * x) +
      36 * Real.exp (-4 * x)
  else 0

/-- Unfolding lemma for `density333`. -/
theorem density333_def (x : ℝ) :
    density333 x =
      if 0 ≤ x then
        (9 * x ^ 4 / 4 + 12 * x ^ 3 - 15 * x ^ 2 + 36 * x - 36) * Real.exp (-3 * x) +
          36 * Real.exp (-4 * x)
      else 0 := by rfl

private theorem nonneg_of_deriv_nonneg_Ici (g g' : ℝ → ℝ) (h0 : g 0 = 0)
    (hd : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t ≥ 0, 0 ≤ g' t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ g x := by
  have hdiff : Differentiable ℝ g := fun t ↦ (hd t).differentiableAt
  have hmono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn
    intro t ht
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    exact hg' t (le_of_lt ht)
  exact h0 ▸ hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

private theorem exp_neg_ge_taylor_five {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 ≤ Real.exp (-x) := by
  have hg0 : ∀ t ≥ 0, 0 ≤ Real.exp (-t) - 1 + t := fun t ht ↦
    nonneg_of_deriv_nonneg_Ici (fun u ↦ Real.exp (-u) - 1 + u) (fun u ↦ 1 - Real.exp (-u))
      (by simp)
      (fun u ↦ by
        have h := (((hasDerivAt_id u).neg.exp).sub_const 1).add (hasDerivAt_id u)
        exact h.congr_deriv (by simp; ring))
      (fun u hu ↦ by linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]) ht
  have hg1 : ∀ t ≥ 0, 0 ≤ 1 - t + t ^ 2 / 2 - Real.exp (-t) := fun t ht ↦
    nonneg_of_deriv_nonneg_Ici (fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u))
      (fun u ↦ Real.exp (-u) - 1 + u) (by norm_num)
      (fun u ↦ by
        have h := (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
          ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_id u).neg.exp)
        exact h.congr_deriv (by simp; ring))
      hg0 ht
  have hg2 : ∀ t ≥ 0, 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) := fun t ht ↦
    nonneg_of_deriv_nonneg_Ici (fun u ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6))
      (fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)) (by norm_num)
      (fun u ↦ by
        have h := ((hasDerivAt_id u).neg.exp).sub
          ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
            ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_pow 3 u).div_const 6))
        exact h.congr_deriv (by simp; ring))
      hg1 ht
  have hg3 : ∀ t ≥ 0, 0 ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - Real.exp (-t) :=
    fun t ht ↦ nonneg_of_deriv_nonneg_Ici
      (fun u ↦ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - Real.exp (-u))
      (fun u ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)) (by norm_num)
      (fun u ↦ by
        have h := (((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
          ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_pow 3 u).div_const 6)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_id u).neg.exp)
        exact h.congr_deriv (by simp; ring))
      hg2 ht
  have hg4 : 0 ≤ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) :=
    nonneg_of_deriv_nonneg_Ici
      (fun u ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120))
      (fun u ↦ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - Real.exp (-u)) (by norm_num)
      (fun u ↦ by
        have h := ((hasDerivAt_id u).neg.exp).sub
          ((((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
            ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_pow 3 u).div_const 6)).add
            ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 5 u).div_const 120))
        exact h.congr_deriv (by simp; ring))
      hg3 hx
  linarith

/-- Nonnegativity of the $3 \times 3$ minimum perfect matching density `density333 x` for all
real `x`. -/
theorem density333_nonneg (x : ℝ) : 0 ≤ density333 x := by
  rw [density333_def]
  split_ifs with hx
  · rcases le_or_gt x 2 with hx2 | hx2
    · rw [show Real.exp (-4 * x) = Real.exp (-3 * x) * Real.exp (-x) by
        rw [← Real.exp_add]; ring_nf]
      rw [show (9 * x ^ 4 / 4 + 12 * x ^ 3 - 15 * x ^ 2 + 36 * x - 36) * Real.exp (-3 * x) +
          36 * (Real.exp (-3 * x) * Real.exp (-x)) =
        Real.exp (-3 * x) *
          ((9 * x ^ 4 / 4 + 12 * x ^ 3 - 15 * x ^ 2 + 36 * x - 36) + 36 * Real.exp (-x)) by ring]
      refine mul_nonneg (Real.exp_pos _).le ?_
      have htaylor := exp_neg_ge_taylor_five hx
      have hpoly :
          (9 * x ^ 4 / 4 + 12 * x ^ 3 - 15 * x ^ 2 + 36 * x - 36) +
              36 * (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) =
            x ^ 2 * (3 + 6 * x + 15 * x ^ 2 / 4 - 3 * x ^ 3 / 10) := by ring
      have hcube : x ^ 3 ≤ 4 * x ^ 2 := by nlinarith
      have hprod : 0 ≤ x ^ 2 * (3 + 6 * x + 15 * x ^ 2 / 4 - 3 * x ^ 3 / 10) :=
        mul_nonneg (sq_nonneg x) (by nlinarith)
      linarith
    · exact add_nonneg
        (mul_nonneg (by nlinarith [sq_nonneg (x - 2), sq_nonneg x]) (Real.exp_pos _).le)
        (mul_nonneg (by norm_num) (Real.exp_pos _).le)
  · exact le_rfl

private theorem integrableOn_pow_mul_cexp_Ioi (b : ℕ) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ b * Complex.exp (-w * x)) (Ioi 0) := by
  have hcont : Continuous (fun x : ℝ ↦ (x : ℂ) ^ b * Complex.exp (-w * x)) := by fun_prop
  refine (integrable_norm_iff hcont.aestronglyMeasurable).mp ?_
  set c : ℝ := w.re / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have htend : Tendsto (fun x : ℝ ↦ x ^ b * Real.exp (-c * x)) atTop (𝓝 0) := by
    have hcomp : (fun x : ℝ ↦ x ^ b * Real.exp (-c * x)) =
        fun x : ℝ ↦ c⁻¹ ^ b * ((c * x) ^ b * Real.exp (-(c * x))) := by
      ext x
      have hpow : c⁻¹ ^ b * (c * x) ^ b = x ^ b := by
        rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      rw [← mul_assoc, hpow, neg_mul]
    rw [hcomp, show (0 : ℝ) = c⁻¹ ^ b * 0 by ring]
    exact tendsto_const_nhds.mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero b).comp
        (Tendsto.const_mul_atTop hc tendsto_id))
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  set R' := max R 1
  have hcont_r : Continuous (fun x : ℝ ↦ x ^ b * Real.exp (-c * x)) := by fun_prop
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ R')) hcont_r.continuousOn
  set M := max (x₀ ^ b * Real.exp (-c * x₀)) 1
  have hM : ∀ x : ℝ, 0 ≤ x → x ^ b * Real.exp (-c * x) ≤ M := fun x hx ↦ by
    rcases le_or_gt x R' with hle | hgt
    · exact (hx₀ ⟨hx, hle⟩).trans (le_max_left _ _)
    · have hdist := hR x ((le_max_left R 1).trans hgt.le)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hx b) (Real.exp_pos _).le)]
        at hdist
      exact hdist.le.trans (le_max_right _ _)
  refine ((integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0).const_mul M).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [mem_Ioi] at hx
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hx.le, Complex.norm_exp,
    show (-w * (x : ℂ)).re = -w.re * x by simp [Complex.mul_re],
    show Real.exp (-w.re * x) = Real.exp (-c * x) * Real.exp (-c * x) by
      rw [← Real.exp_add]; dsimp [c]; ring_nf, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hM x hx.le) (Real.exp_pos _).le

private theorem tendsto_pow_mul_cexp_atTop (b : ℕ) {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ b * Complex.exp (-w * x)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hcomp : (fun x : ℝ ↦ (w.re)⁻¹ ^ b * ((w.re * x) ^ b * Real.exp (-(w.re * x)))) =ᶠ[atTop]
      fun x : ℝ ↦ ‖(x : ℂ) ^ b * Complex.exp (-w * x)‖ := by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
    rw [mem_Ici] at hx
    have hpow : (w.re)⁻¹ ^ b * (w.re * x) ^ b = x ^ b := by
      rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx, Complex.norm_exp,
      ← mul_assoc, hpow]
    congr 2; simp [Complex.mul_re]
  rw [← tendsto_congr' hcomp, show (0 : ℝ) = (w.re)⁻¹ ^ b * 0 by ring]
  exact tendsto_const_nhds.mul
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero b).comp
      (Tendsto.const_mul_atTop hw tendsto_id))

/-- Laplace integral formula $\int_0^\infty x^b e^{-(a - z) x}\,dx = \frac{b!}{(a - z)^{b+1}}$
for $\mathrm{Re}(z) < a$. -/
theorem integral_Ioi_pow_mul_cexp {a : ℝ} {z : ℂ} (hz : z.re < a) (b : ℕ) :
    (∫ x : ℝ in Ioi 0, (x : ℂ) ^ b * Complex.exp (-((a : ℂ) - z) * x)) =
      (b.factorial : ℂ) / ((a : ℂ) - z) ^ (b + 1) := by
  set w : ℂ := (a : ℂ) - z
  have hw_re : 0 < w.re := by simp [w, sub_pos, hz]
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  induction b with
  | zero =>
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Nat.zero_add, pow_one]
      have h := integral_exp_mul_complex_Ioi (a := -w) (by simp [hw_re]) 0
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
      rw [h]; field_simp [hw_ne]
  | succ b ih =>
      let F : ℝ → ℂ := fun x ↦ -((x : ℂ) ^ (b + 1) * Complex.exp (-w * x)) / w
      let f' : ℝ → ℂ := fun x ↦
        (x : ℂ) ^ (b + 1) * Complex.exp (-w * x) -
          (((b + 1 : ℕ) : ℂ) / w) * ((x : ℂ) ^ b * Complex.exp (-w * x))
      have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (f' x) x := fun x _ ↦ by
        have hd1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (b + 1))
            (((b + 1 : ℕ) : ℂ) * (x : ℂ) ^ b) x := by
          simpa using (hasDerivAt_pow (b + 1) (x : ℂ)).comp_ofReal
        have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-w * t))
            (-w * Complex.exp (-w * x)) x := by
          have hc : HasDerivAt (fun u : ℂ ↦ Complex.exp (-w * u))
              (Complex.exp (-w * (x : ℂ)) * (-w)) (x : ℂ) := by
            simpa using ((hasDerivAt_id (x : ℂ)).const_mul (-w)).cexp
          simpa [mul_comm] using hc.comp_ofReal
        exact (((hd1.mul hd2).neg).div_const w).congr_deriv
          (by dsimp [f']; field_simp [hw_ne]; ring)
      have hint1 := integrableOn_pow_mul_cexp_Ioi (b + 1) hw_re
      have hint2 := integrableOn_pow_mul_cexp_Ioi b hw_re
      have htend : Tendsto F atTop (𝓝 0) := by
        dsimp [F]; simpa using ((tendsto_pow_mul_cexp_atTop (b + 1) hw_re).neg).div_const w
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
        (hint1.sub (hint2.const_mul _)) htend
      have hF0 : F 0 = 0 := by simp [F]
      have hsplit : ∫ x in Ioi (0 : ℝ), f' x =
          (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (b + 1) * Complex.exp (-w * x)) -
            (((b + 1 : ℕ) : ℂ) / w) * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ b * Complex.exp (-w * x) := by
        dsimp [f']; rw [integral_sub hint1 (hint2.const_mul _), integral_const_mul]
      rw [hF0, sub_zero, hsplit, ih] at hftc
      have heq : (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (b + 1) * Complex.exp (-w * x)) =
          (((b + 1 : ℕ) : ℂ) / w) * ((b.factorial : ℂ) / w ^ (b + 1)) :=
        sub_eq_zero.mp hftc
      rw [heq, Nat.factorial_succ, Nat.cast_mul, pow_succ w (b + 1)]
      field_simp [hw_ne]

/-- The Laplace transform $\int_{-\infty}^\infty e^{zx} f_{3,3,3}^{(0)}(x)\,dx$ converges to
`evalRatFunc (mgfRat 3 3 3) z` for every $z \in \mathbb{C}$ with $\mathrm{Re}(z) < 3$. -/
theorem integral_exp_mul_density333 {z : ℂ} (hz : z.re < 3) :
    (∫ x : ℝ, Complex.exp (z * x) * (density333 x : ℂ)) =
      evalRatFunc (mgfRat 3 3 3) z := by
  have hz4 : z.re < 4 := by linarith
  let f4 : ℝ → ℂ := fun x ↦ (9 / 4 : ℂ) * ((x : ℂ) ^ 4 * Complex.exp (-(((3 : ℝ) : ℂ) - z) * x))
  let f3 : ℝ → ℂ := fun x ↦ (12 : ℂ) * ((x : ℂ) ^ 3 * Complex.exp (-(((3 : ℝ) : ℂ) - z) * x))
  let f2 : ℝ → ℂ := fun x ↦ (15 : ℂ) * ((x : ℂ) ^ 2 * Complex.exp (-(((3 : ℝ) : ℂ) - z) * x))
  let f1 : ℝ → ℂ := fun x ↦ (36 : ℂ) * ((x : ℂ) ^ 1 * Complex.exp (-(((3 : ℝ) : ℂ) - z) * x))
  let f0 : ℝ → ℂ := fun x ↦ (36 : ℂ) * ((x : ℂ) ^ 0 * Complex.exp (-(((3 : ℝ) : ℂ) - z) * x))
  let g0 : ℝ → ℂ := fun x ↦ (36 : ℂ) * ((x : ℂ) ^ 0 * Complex.exp (-(((4 : ℝ) : ℂ) - z) * x))
  have hind : (fun x : ℝ ↦ Complex.exp (z * x) * (density333 x : ℂ)) =
      (Ici (0 : ℝ)).indicator (fun x : ℝ ↦
        ((((f4 x + f3 x) - f2 x) + f1 x) - f0 x) + g0 x) := by
    ext x; rw [density333_def]
    by_cases hx : 0 ≤ x
    · simp only [hx, ↓reduceIte, mem_Ici, indicator_of_mem, f4, f3, f2, f1, f0, g0,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_exp, Complex.ofReal_neg,
        pow_one, pow_zero]
      have he3 : Complex.exp (z * x) * Complex.exp (-(3 : ℂ) * x) =
          Complex.exp (-((3 : ℂ) - z) * x) := by rw [← Complex.exp_add]; congr 1; ring
      have he4 : Complex.exp (z * x) * Complex.exp (-(4 : ℂ) * x) =
          Complex.exp (-((4 : ℂ) - z) * x) := by rw [← Complex.exp_add]; congr 1; ring
      linear_combination
        ((9 : ℂ) * x ^ 4 / 4 + 12 * x ^ 3 - 15 * x ^ 2 + 36 * x - 36) * he3 + 36 * he4
    · simp [hx, mem_Ici]
  rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hw3 : 0 < (((3 : ℝ) : ℂ) - z).re := by simp [sub_pos, hz]
  have hw4 : 0 < (((4 : ℝ) : ℂ) - z).re := by simp [sub_pos, hz4]
  have hi4 : IntegrableOn f4 (Ioi 0) := (integrableOn_pow_mul_cexp_Ioi 4 hw3).const_mul _
  have hi3 : IntegrableOn f3 (Ioi 0) := (integrableOn_pow_mul_cexp_Ioi 3 hw3).const_mul _
  have hi2 : IntegrableOn f2 (Ioi 0) := (integrableOn_pow_mul_cexp_Ioi 2 hw3).const_mul _
  have hi1 : IntegrableOn f1 (Ioi 0) := (integrableOn_pow_mul_cexp_Ioi 1 hw3).const_mul _
  have hi0 : IntegrableOn f0 (Ioi 0) := (integrableOn_pow_mul_cexp_Ioi 0 hw3).const_mul _
  have hg0_i : IntegrableOn g0 (Ioi 0) := (integrableOn_pow_mul_cexp_Ioi 0 hw4).const_mul _
  rw [MeasureTheory.integral_add (f := fun x ↦ (((f4 x + f3 x) - f2 x) + f1 x) - f0 x)
      ((((hi4.add hi3).sub hi2).add hi1).sub hi0) hg0_i,
    MeasureTheory.integral_sub (f := fun x ↦ ((f4 x + f3 x) - f2 x) + f1 x)
      (((hi4.add hi3).sub hi2).add hi1) hi0,
    MeasureTheory.integral_add (f := fun x ↦ (f4 x + f3 x) - f2 x)
      ((hi4.add hi3).sub hi2) hi1,
    MeasureTheory.integral_sub (f := fun x ↦ f4 x + f3 x) (hi4.add hi3) hi2,
    MeasureTheory.integral_add hi4 hi3]
  simp only [f4, f3, f2, f1, f0, g0, integral_const_mul,
    integral_Ioi_pow_mul_cexp hz, integral_Ioi_pow_mul_cexp hz4]
  have hw3_ne : (3 : ℂ) - z ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hw4_ne : (4 : ℂ) - z ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hQ_eval : (((4 - Polynomial.X) * (3 - Polynomial.X) ^ 5 : ℂ[X]).eval z) ≠ 0 := by
    simp [mul_ne_zero hw4_ne (pow_ne_zero 5 hw3_ne)]
  rw [mgfRat_three_three_three, evalRatFunc_algebraMap_div hQ_eval]
  simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one, Complex.ofReal_ofNat,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  field_simp [hw3_ne, hw4_ne]; ring

/-- The density `density333` integrates to `1` over `ℝ`. -/
theorem integral_density333 : (∫ x : ℝ, density333 x) = 1 := by
  have h0 := integral_exp_mul_density333 (z := 0) (by norm_num : (0 : ℂ).re < 3)
  simp only [zero_mul, Complex.exp_zero, one_mul] at h0
  have hQ0 : (((4 - Polynomial.X) * (3 - Polynomial.X) ^ 5 : ℂ[X]).eval 0) ≠ 0 := by simp
  rw [mgfRat_three_three_three, evalRatFunc_algebraMap_div hQ0, integral_complex_ofReal] at h0
  apply Complex.ofReal_injective
  rw [h0]; simp; norm_num


/-- Exact first cumulant (mean) $\kappa_1 = 49 / 36$ of $3 \times 3$ minimum perfect matching. -/
theorem ratFirstCumulant_three_three_three : ratFirstCumulant 3 3 3 = 49 / 36 := by
  rw [ratFirstCumulant_eq le_rfl le_rfl]
  rw [show (Finset.range 3 ×ˢ Finset.range 3).filter (fun p ↦ p.1 + p.2 < 3) =
      {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)} by decide]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

/-- Exact second cumulant (variance) $\kappa_2 = 73 / 144$ of $3 \times 3$ minimum perfect
matching. -/
theorem ratSecondCumulant_three_three_three : ratSecondCumulant 3 3 3 = 73 / 144 := by
  rw [ratSecondCumulant_eq le_rfl le_rfl]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3), Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton, Finset.sum_Icc_succ_top (by omega : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self]
  norm_num [Finset.sum_singleton, Finset.sum_range_succ]

/-- Exact third cumulant $\kappa_3 = 8185 / 23328$ of $3 \times 3$ minimum perfect matching. -/
theorem ratThirdCumulant_three_three_three : ratThirdCumulant 3 3 3 = 8185 / 23328 := by
  rw [ratThirdCumulant_def]
  set pR : ℝ → ℝ := fun t ↦ 6 * (162 - 90 * t + 16 * t ^ 2 - t ^ 3)
  set qR : ℝ → ℝ := fun t ↦ (4 - t) * (3 - t) ^ 5
  have hcont_p : ContinuousAt pR 0 := by dsimp [pR]; fun_prop
  have hp0 : pR 0 ≠ 0 := by dsimp [pR]; norm_num
  have hlt3_nhds : ∀ᶠ t : ℝ in 𝓝 0, t < 3 :=
    (isOpen_lt continuous_id continuous_const).mem_nhds (by simp : (0 : ℝ) < 3)
  have hnear_log : (fun t : ℝ ↦ Real.log (evalRatFunc (mgfRat 3 3 3) t).re) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ Real.log (pR t / qR t) := by
    filter_upwards [hlt3_nhds] with t (ht : t < 3)
    have hw3_ne : (3 : ℂ) - t ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hw4_ne : (4 : ℂ) - t ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have htC : (((4 - Polynomial.X) * (3 - Polynomial.X) ^ 5 : ℂ[X]).eval (t : ℂ)) ≠ 0 := by
      simp [mul_ne_zero hw4_ne (pow_ne_zero 5 hw3_ne)]
    rw [mgfRat_three_three_three, evalRatFunc_algebraMap_div htC]
    have hcast :
        (((6 * (162 - 90 * Polynomial.X + 16 * Polynomial.X ^ 2 - Polynomial.X ^ 3) : ℂ[X]).eval
            (t : ℂ)) /
          (((4 - Polynomial.X) * (3 - Polynomial.X) ^ 5 : ℂ[X]).eval (t : ℂ))) =
        ((pR t / qR t : ℝ) : ℂ) := by dsimp [pR, qR]; push_cast; simp
    rw [hcast, Complex.ofReal_re]
  rw [hnear_log.iteratedDeriv_eq 3]
  have hd_p : ∀ t : ℝ, HasDerivAt pR (6 * (-90 + 32 * t - 3 * t ^ 2)) t := fun t ↦ by
    dsimp [pR]
    have h := ((((hasDerivAt_const t (162 : ℝ)).sub ((hasDerivAt_id t).const_mul 90)).add
      ((hasDerivAt_pow 2 t).const_mul 16)).sub (hasDerivAt_pow 3 t)).const_mul 6
    exact h.congr_deriv (by simp; ring)
  have hd_q : ∀ t : ℝ, HasDerivAt qR (-((3 - t) ^ 5) - 5 * (4 - t) * (3 - t) ^ 4) t := fun t ↦ by
    dsimp [qR]
    have h1 : HasDerivAt (fun x : ℝ ↦ 4 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 4
    have h2 : HasDerivAt (fun x : ℝ ↦ (3 - x) ^ 5) (5 * (3 - t) ^ 4 * (-1)) t :=
      (((hasDerivAt_id t).const_sub 3).pow 5).congr_deriv (by simp)
    exact (h1.mul h2).congr_deriv (by ring)
  set dp : ℝ → ℝ := fun t ↦ 6 * (-90 + 32 * t - 3 * t ^ 2)
  have hnear_d1 : deriv (fun t : ℝ ↦ Real.log (pR t / qR t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ dp t / pR t + 1 / (4 - t) + 5 / (3 - t) := by
    filter_upwards [hlt3_nhds.and (hcont_p.eventually_ne hp0)] with t ⟨ht3, hpt⟩
    change t < 3 at ht3
    have ht4_ne : (4 : ℝ) - t ≠ 0 := by linarith
    have ht3_ne : (3 : ℝ) - t ≠ 0 := by linarith
    have hqt : qR t ≠ 0 := by dsimp [qR]; positivity
    have hd_div : HasDerivAt (fun x ↦ pR x / qR x) _ t := (hd_p t).div (hd_q t) hqt
    have hd_log : HasDerivAt (fun x ↦ Real.log (pR x / qR x)) _ t :=
      hd_div.log (div_ne_zero hpt hqt)
    rw [hd_log.deriv]
    dsimp [qR, dp]; field_simp [hpt, ht4_ne, ht3_ne]; ring
  rw [iteratedDeriv_succ' (n := 2), hnear_d1.iteratedDeriv_eq 2, iteratedDeriv_succ' (n := 1)]
  have hd_dp : ∀ t : ℝ, HasDerivAt dp (6 * (32 - 6 * t)) t := fun t ↦ by
    dsimp [dp]
    have h := (((hasDerivAt_const t (-90 : ℝ)).add ((hasDerivAt_id t).const_mul 32)).sub
      ((hasDerivAt_pow 2 t).const_mul 3)).const_mul 6
    exact h.congr_deriv (by simp; ring)
  set g1 : ℝ → ℝ := fun t ↦
    (6 * (32 - 6 * t) * pR t - dp t * dp t) / pR t ^ 2 + 1 / (4 - t) ^ 2 + 5 / (3 - t) ^ 2
  have hnear_d2 :
      deriv (fun t : ℝ ↦ dp t / pR t + 1 / (4 - t) + 5 / (3 - t)) =ᶠ[𝓝 0] g1 := by
    filter_upwards [hlt3_nhds.and (hcont_p.eventually_ne hp0)] with t ⟨ht3, hpt⟩
    change t < 3 at ht3
    have ht4_ne : (4 : ℝ) - t ≠ 0 := by linarith
    have ht3_ne : (3 : ℝ) - t ≠ 0 := by linarith
    have hd_t1 : HasDerivAt (fun x ↦ dp x / pR x) _ t := (hd_dp t).div (hd_p t) hpt
    have hd_t2 : HasDerivAt (fun x : ℝ ↦ 1 / (4 - x)) (1 / (4 - t) ^ 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).const_sub 4) ht4_ne).congr_deriv
        (by simp)
    have hd_t3 : HasDerivAt (fun x : ℝ ↦ 5 / (3 - x)) (5 / (3 - t) ^ 2) t :=
      ((hasDerivAt_const t (5 : ℝ)).div ((hasDerivAt_id t).const_sub 3) ht3_ne).congr_deriv
        (by simp)
    exact ((hd_t1.add hd_t2).add hd_t3).deriv
  rw [hnear_d2.iteratedDeriv_eq 1, iteratedDeriv_one]
  set u : ℝ → ℝ := fun t ↦ 6 * (32 - 6 * t) * pR t - dp t * dp t
  set v : ℝ → ℝ := fun t ↦ pR t ^ 2
  have hd_u : HasDerivAt u (-36 * pR 0 + 192 * dp 0 - 2 * dp 0 * 192) 0 := by
    dsimp [u]
    have h1 : HasDerivAt (fun x : ℝ ↦ 6 * (32 - 6 * x)) (-36) 0 :=
      (((hasDerivAt_const (0 : ℝ) (32 : ℝ)).sub
        ((hasDerivAt_id (0 : ℝ)).const_mul 6)).const_mul 6).congr_deriv (by norm_num)
    have h2 : HasDerivAt dp 192 0 := (hd_dp 0).congr_deriv (by norm_num)
    exact ((h1.mul (hd_p 0)).sub (h2.mul h2)).congr_deriv (by dsimp [dp]; norm_num)
  have hd_v : HasDerivAt v (2 * pR 0 * dp 0) 0 := by
    dsimp [v]; exact ((hd_p 0).pow 2).congr_deriv (by dsimp [dp]; norm_num)
  have hv0 : v 0 ≠ 0 := by dsimp [v, pR]; norm_num
  have hd_w1 : HasDerivAt (fun x : ℝ ↦ 1 / (4 - x) ^ 2) (2 / 64) 0 := by
    have hsub : HasDerivAt (fun x : ℝ ↦ (4 - x) ^ 2) (-8) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_sub 4).pow 2).congr_deriv (by norm_num)
    exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hsub (by norm_num)).congr_deriv (by norm_num)
  have hd_w2 : HasDerivAt (fun x : ℝ ↦ 5 / (3 - x) ^ 2) (10 / 27) 0 := by
    have hsub : HasDerivAt (fun x : ℝ ↦ (3 - x) ^ 2) (-6) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_sub 3).pow 2).congr_deriv (by norm_num)
    exact ((hasDerivAt_const (0 : ℝ) (5 : ℝ)).div hsub (by norm_num)).congr_deriv (by norm_num)
  have hd_g1 : HasDerivAt g1
      (((-36 * pR 0 + 192 * dp 0 - 2 * dp 0 * 192) * v 0 - u 0 * (2 * pR 0 * dp 0)) / v 0 ^ 2 +
        2 / 64 + 10 / 27) 0 := ((hd_u.div hd_v hv0).add hd_w1).add hd_w2
  rw [hd_g1.deriv]; dsimp [u, v, pR, dp]; norm_num


end Papers.arxiv_2602_07563
