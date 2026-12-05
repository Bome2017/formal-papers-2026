module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Valtancoli, "On the analytic
   continuation of the Riemann zeta function", arXiv:2605.28610,
   https://arxiv.org/abs/2605.28610. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28610.SeriesIdentity

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Explicit Low-Order Continuation Identities (`p = 1, 2, 3, 4`) and Concluding Identities

This module formalizes Sections 3, 4, 5, and 10 of Paolo Valtancoli, *On the analytic continuation
of the Riemann zeta function* (`arXiv:2605.28610`). Specializing the general Bernoulli subtraction
and repeated integration-by-parts framework from `Defs`, `IntegralContinuation`, and
`SeriesIdentity` to the cases `p = 1`, `p = 2`, and `p = 3, 4`, we establish the explicit
polynomials, integral formulas, single-step integration-by-parts identities, Gamma-zeta series,
deduction of the simple pole with residue `1` at `s = 1`, the classical sum
`\sum_{k=2}^\infty (\zeta(k) - 1) = 1`, the limit `\zeta(k) - 1 \to 0`, special values
`\zeta(0) = -1/2` and `\zeta(-2) = 0`, and series representations of `\zeta'(0)`.

## Main declarations

* Section 3 (`p = 1`): `bernoulliSubPoly_one`, `periodicBernoulliRemainder_one`,
  `stepPowerSum_one_sub_self`, `mul_integral_Ioi_self_div_cpow_add_one`,
  `riemannZeta_eq_sub_fract_integral_of_one_lt_re`, `s_mul_integral_fract_eq_tsum`,
  `riemannZeta_eq_case_one_integral`, `tsum_integral_case_one_ibp`, `summable_case_one_series`,
  `riemannZeta_case_one_series`, `tendsto_sub_one_mul_riemannZeta_from_case_one`,
  `summable_riemannZeta_add_two_sub_one`, `tsum_riemannZeta_add_two_sub_one`,
  `tendsto_riemannZeta_add_two_sub_one_zero`.
* Section 4 (`p = 2`): `faulhaberSum_one`, `bernoulliSubPoly_two`,
  `stepPowerSum_two_sub_periodic`, `riemannZeta_eq_case_two_integral`,
  `riemannZeta_eq_case_two_ibp`, `zetaRationalPoly_two`, `zetaSeriesCoeff_two`,
  `riemannZeta_case_two_series`, `riemannZeta_zero_from_case_two`,
  `deriv_riemannZeta_zero_case_two`.
* Section 5 (`p = 3` and `p = 4`): `faulhaberSum_two`, `bernoulliSubPoly_three`,
  `zetaRationalPoly_three`, `zetaSeriesCoeff_three`, `riemannZeta_case_three_four_series`,
  `riemannZeta_neg_two_from_case_four`, `riemannZeta_zero_from_case_four`,
  `deriv_riemannZeta_zero_case_four`.

## Source correspondence

Corresponds to Sections 3, 4, 5, and 10 (`Riemann.tex`, equations `(3.2)`–`(3.8)`,
`(4.2)`–`(4.8)`, `(5.2)`–`(5.5)`, and `(10.1)` of `arXiv:2605.28610`).

## Formalization Notes

* In `Riemann.tex`, equation `(3.3)` states `\mathrm{Re}\, s > 0` for the split integral containing
  `\int_1^\infty x / x^{s+1} dx`, which converges only on `\mathrm{Re}\, s > 1`. We formalize
  `(3.3)` on its exact convergence half-plane `1 < s.re` and `(3.4)`–`(3.7)` on `0 < s.re`.
* In `Riemann.tex`, equation `(5.5)` (L287) omits the prefactor `1 / 12` multiplying the series in
  the formula for `\zeta'(0)`. Here `deriv_riemannZeta_zero_case_four` proves the corrected
  identity with `-(1 / 12 : ℂ)` before the sum; see `Errata.lean` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_28610

open scoped Nat BigOperators Topology
open MeasureTheory Set Filter Complex intervalIntegral

/-! ### Section 3: Explicit identities for `p = 1` and Section 10 conclusions -/

/-- The order-`1` Bernoulli subtraction polynomial is `f_1(x) = x`. -/
lemma bernoulliSubPoly_one (x : ℝ) : bernoulliSubPoly 1 x = x := by
  rw [bernoulliSubPoly_eq_sum 1 x, Finset.Icc_self 1, Finset.sum_singleton]
  simp [bernoulli_zero]

/-- The order-`1` periodic Bernoulli remainder is the negated fractional part `-\{x\}`. -/
lemma periodicBernoulliRemainder_one (x : ℝ) :
    periodicBernoulliRemainder 1 x = -Int.fract x := by
  have h := bernoulliSubPoly_one (Int.fract x)
  rw [bernoulliSubPoly_def] at h
  rw [periodicBernoulliRemainder_def]
  linarith

/-- Subtracting `x` from the order-`1` step function yields `-\{x\}` for all `x \ge 0`. -/
theorem stepPowerSum_one_sub_self {x : ℝ} (hx : 0 ≤ x) :
    stepPowerSum 1 x - x = -Int.fract x := by
  have h := stepPowerSum_sub_bernoulliSubPoly_eq (p := 1) le_rfl hx
  rwa [bernoulliSubPoly_one, periodicBernoulliRemainder_one] at h

/-- Explicit evaluation of the principal polynomial integral for `p = 1` on `\mathrm{Re}\, s > 1`:
`s \int_1^\infty x / x^{s+1} dx = 1 / (s - 1) + 1`. -/
theorem mul_integral_Ioi_self_div_cpow_add_one {s : ℂ} (hs : 1 < s.re) :
    s * ∫ x in Ioi (1 : ℝ), (x : ℂ) / (x : ℂ) ^ (s + 1) = 1 / (s - 1) + 1 := by
  have h := integral_bernoulliSubPoly_div_cpow (p := 1) le_rfl hs
  simp only [ascPochhammer_one, Polynomial.eval_X, Nat.sub_self, Nat.factorial_zero,
    Nat.cast_one, div_one, bernoulliSubPoly_one, zetaRationalPoly_one] at h
  exact h

/-- Split integral representation of `\zeta(s)` for `p = 1` on its exact convergence half-plane
`\mathrm{Re}\, s > 1`. -/
theorem riemannZeta_eq_sub_fract_integral_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      (s * ∫ x in Ioi (1 : ℝ), (x : ℂ) / (x : ℂ) ^ (s + 1)) -
        s * ∫ x in Ioi (1 : ℝ), ↑(Int.fract x) / (x : ℂ) ^ (s + 1) := by
  have hstep := riemannZeta_eq_integral_stepPowerSum (p := 1) le_rfl hs
  simp only [ascPochhammer_one, Polynomial.eval_X, Nat.sub_self, Nat.factorial_zero,
    Nat.cast_one, div_one] at hstep
  have hint_x : IntegrableOn (fun x : ℝ ↦ (x : ℂ) / (x : ℂ) ^ (s + 1)) (Ioi (1 : ℝ)) := by
    simpa [bernoulliSubPoly_one] using integrableOn_bernoulliSubPoly_div_cpow 1 hs
  have hint_neg_fr : IntegrableOn
      (fun x : ℝ ↦ ↑(-(Int.fract x)) / (x : ℂ) ^ (s + 1)) (Ioi (1 : ℝ)) := by
    have hs0 : -((1 - 1 : ℕ) : ℝ) < s.re := by simpa using lt_trans zero_lt_one hs
    simpa [periodicBernoulliRemainder_one] using
      integrableOn_periodicBernoulliRemainder_div_cpow (p := 1) le_rfl hs0
  have hint_fr : IntegrableOn
      (fun x : ℝ ↦ ↑(Int.fract x) / (x : ℂ) ^ (s + 1)) (Ioi (1 : ℝ)) := by
    simpa [Complex.ofReal_neg, neg_div] using hint_neg_fr.neg
  have hsub_int :
      ∫ x in Ioi (1 : ℝ), (stepPowerSum 1 x : ℂ) / (x : ℂ) ^ (s + 1) =
        (∫ x in Ioi (1 : ℝ), (x : ℂ) / (x : ℂ) ^ (s + 1)) -
          ∫ x in Ioi (1 : ℝ), ↑(Int.fract x) / (x : ℂ) ^ (s + 1) := by
    rw [← MeasureTheory.integral_sub hint_x hint_fr]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 ≤ x := le_of_lt (lt_trans zero_lt_one hx)
    have hpt : stepPowerSum 1 x = x - Int.fract x := by
      linarith [stepPowerSum_one_sub_self hx0]
    rw [hpt, Complex.ofReal_sub, sub_div]
  rw [hstep, hsub_int, mul_sub]

private lemma iteratedBernoulliAntideriv_one_zero (t : ℝ) :
    iteratedBernoulliAntideriv 1 0 t = -t := by
  rw [iteratedBernoulliAntideriv_eq_sum 1 0 t, Finset.Icc_self 1, Finset.sum_singleton]
  simp [bernoulli_zero]

private lemma iteratedBernoulliAntideriv_one_one (t : ℝ) :
    iteratedBernoulliAntideriv 1 1 t = -(t ^ 2 / 2) := by
  rw [iteratedBernoulliAntideriv_eq_sum 1 1 t, Finset.Icc_self 1, Finset.sum_singleton]
  simp [bernoulli_zero, Nat.factorial]
  ring

private lemma integral_bernoulli_one_eq_neg (s : ℂ) (n : ℕ) :
    ∫ t in (0 : ℝ)..1,
      (((bernoulli 1 : ℝ) - bernoulliFun 1 t : ℝ) : ℂ) /
        ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + 1) =
    -∫ x in (0 : ℝ)..1, (x : ℂ) / ((x + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + 1) := by
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have ht : (bernoulli 1 : ℝ) - bernoulliFun 1 t = -t := by
    simpa [iteratedBernoulliAntideriv_zero] using iteratedBernoulliAntideriv_one_zero t
  rw [ht, Complex.ofReal_neg, neg_div]

/-- Conversion of the fractional-part integral on `(1, \infty)` into a series of `[0, 1]`
integrals for all `\mathrm{Re}\, s > 0`. -/
theorem s_mul_integral_fract_eq_tsum {s : ℂ} (hs : 0 < s.re) :
    s * ∫ x in Ioi (1 : ℝ), ↑(Int.fract x) / (x : ℂ) ^ (s + 1) =
      s * ∑' n : ℕ, ∫ x in (0 : ℝ)..1,
        (x : ℂ) / ((x + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + 1) := by
  have hs0 : -((1 - 1 : ℕ) : ℝ) < s.re := by simpa using hs
  have h := integral_periodicBernoulliRemainder_eq_tsum (p := 1) le_rfl hs0
  simp only [Nat.cast_one, one_div, inv_one, one_mul, periodicBernoulliRemainder_one,
    Complex.ofReal_neg, neg_div] at h
  have hneg_lhs :
      ∫ x in Ioi (1 : ℝ), -(↑(Int.fract x) / (x : ℂ) ^ (s + 1)) =
        -∫ x in Ioi (1 : ℝ), ↑(Int.fract x) / (x : ℂ) ^ (s + 1) :=
    MeasureTheory.integral_neg _
  simp_rw [hneg_lhs, integral_bernoulli_one_eq_neg, tsum_neg] at h
  rw [neg_inj.mp h]

/-- Analytic continuation of `\zeta(s)` to `\mathrm{Re}\, s > 0` (`s \neq 1`) via the order-`1`
fractional-part integral series. -/
theorem riemannZeta_eq_case_one_integral {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 / (s - 1) + 1 -
        s * ∑' n : ℕ, ∫ x in (0 : ℝ)..1,
          (x : ℂ) / ((x + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + 1) := by
  have hs0 : -((1 - 1 : ℕ) : ℝ) < s.re := by simpa using hs
  have h := riemannZeta_eq_integral_continuation (p := 1) le_rfl hs0 hs1
  simp only [zetaRationalPoly_one, ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one,
    Nat.cast_one, div_one] at h
  simp_rw [integral_bernoulli_one_eq_neg, tsum_neg] at h
  linear_combination h

private lemma zetaSeriesCoeff_one (k : ℕ) : zetaSeriesCoeff 1 k = -1 := by
  rw [zetaSeriesCoeff_def, Finset.range_one, Finset.sum_singleton]
  simp [bernoulli_zero]

/-- Single integration-by-parts identity for the order-`1` integral series on
`\mathrm{Re}\, s > 0`. -/
theorem tsum_integral_case_one_ibp {s : ℂ} (hs : 0 < s.re) :
    ∑' n : ℕ, ∫ x in (0 : ℝ)..1,
        (x : ℂ) / ((x + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + 1) =
      (1 / 2 : ℂ) * (riemannZeta (s + 1) - 1) +
        (s + 1) * ∑' n : ℕ, ∫ x in (0 : ℝ)..1,
          (x : ℂ) ^ 2 / (2 * ((x + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + 2)) := by
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    exact lt_irrefl 0 hs
  have hs0 : -((1 - 1 : ℕ) : ℝ) < s.re := by simpa using hs
  have h := ibp_finite_tsum_eq (p := 1) le_rfl hs0 1
  rw [Finset.range_one, Finset.sum_singleton, add_zero, zetaSeriesCoeff_one] at h
  have hgam1 : gammaPochhammerRatio s 1 = s / 2 := by
    have hs_m1 : -((1 : ℕ) : ℝ) < s.re := by norm_num; linarith
    rw [gammaPochhammerRatio_eq_ascPochhammer_div hs_m1, ascPochhammer_one, Polynomial.eval_X]
    norm_num [Nat.factorial]
  have hpoch2 : (ascPochhammer ℂ 2).eval s = s * (s + 1) := by
    rw [ascPochhammer_succ_right, ascPochhammer_one]
    simp
  have hlhs : ∀ n : ℕ,
      ∫ t in (0 : ℝ)..1,
        (iteratedBernoulliAntideriv 1 0 t : ℂ) /
          ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + (1 : ℕ)) =
      -∫ x in (0 : ℝ)..1, (x : ℂ) / ((x + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + 1) := by
    intro n
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [iteratedBernoulliAntideriv_one_zero, Complex.ofReal_neg, Nat.cast_one, neg_div]
  have hrhs : ∀ n : ℕ,
      ∫ t in (0 : ℝ)..1,
        (iteratedBernoulliAntideriv 1 1 t : ℂ) /
          ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((1 + 1 : ℕ) : ℂ)) =
      -∫ x in (0 : ℝ)..1,
        (x : ℂ) ^ 2 / (2 * ((x + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + 2)) := by
    intro n
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [iteratedBernoulliAntideriv_one_one]
    have hexp : s + ((1 + 1 : ℕ) : ℂ) = s + 2 := by push_cast; ring
    rw [hexp]
    push_cast
    ring
  simp_rw [hlhs, hrhs, tsum_neg] at h
  simp only [ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one, Nat.cast_one, div_one,
    hgam1, hpoch2, Rat.cast_neg, Rat.cast_one] at h
  apply mul_left_cancel₀ (neg_ne_zero.mpr hs_ne)
  linear_combination h

/-- Summability of the order-`1` Gamma-zeta series for all `\mathrm{Re}\, s > 0`. -/
theorem summable_case_one_series {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ ↦ gammaPochhammerRatio s k * (riemannZeta (s + (k : ℂ)) - 1)) := by
  have hs0 : -((1 - 1 : ℕ) : ℝ) < s.re := by simpa using hs
  have htail := (summable_zetaSeriesTerm (p := 1) le_rfl hs0).neg
  rw [← summable_nat_add_iff 1]
  refine htail.congr fun m ↦ ?_
  simp only [zetaSeriesCoeff_one, Rat.cast_neg, Rat.cast_one, add_comm 1 m]
  ring

/-- Order-`1` series identity for `\zeta(s)` on `\mathrm{Re}\, s > 0` (`s \neq 1`):
`\sum_{k=0}^\infty \frac{\Gamma(s + k)}{\Gamma(k + 2)\Gamma(s)} (\zeta(s + k) - 1) =`
`1 / (s - 1)`. -/
theorem riemannZeta_case_one_series {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ∑' k : ℕ, gammaPochhammerRatio s k * (riemannZeta (s + (k : ℂ)) - 1) = 1 / (s - 1) := by
  have hs0 : -((1 - 1 : ℕ) : ℝ) < s.re := by simpa using hs
  have h := riemannZeta_master_series_identity (p := 1) le_rfl hs0 hs1
  simp only [zetaRationalPoly_one] at h
  have htail_eq :
      ∑' m : ℕ, ((zetaSeriesCoeff 1 (1 + m) : ℚ) : ℂ) * gammaPochhammerRatio s (1 + m) *
          (riemannZeta (s + ((1 + m : ℕ) : ℂ)) - 1) =
        -∑' m : ℕ, gammaPochhammerRatio s (m + 1) *
          (riemannZeta (s + ((m + 1 : ℕ) : ℂ)) - 1) := by
    rw [← tsum_neg]
    refine tsum_congr fun m ↦ ?_
    simp only [zetaSeriesCoeff_one, Rat.cast_neg, Rat.cast_one, add_comm 1 m]
    ring
  rw [htail_eq] at h
  have hgam0 : gammaPochhammerRatio s 0 = 1 := by
    rw [gammaPochhammerRatio_eq_ascPochhammer_div (by simpa using hs)]
    simp
  rw [(summable_case_one_series hs).tsum_eq_zero_add, hgam0, one_mul, Nat.cast_zero, add_zero]
  linear_combination h

private lemma norm_ascPochhammer_le_factorial_of_norm_le_two {w : ℂ} (hw : ‖w‖ ≤ 2) (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval w‖ ≤ ((k + 1)! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, norm_mul]
    have hstep : ‖w + (k : ℂ)‖ ≤ ((k + 2 : ℕ) : ℝ) := by
      calc
        ‖w + (k : ℂ)‖ ≤ ‖w‖ + ‖(k : ℂ)‖ := norm_add_le w (k : ℂ)
        _ = ‖w‖ + (k : ℝ) := by simp
        _ ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hfact : (((k + 1)! : ℝ) * ((k + 2 : ℕ) : ℝ)) = ((k + 2)! : ℝ) := by
      rw [Nat.factorial_succ (k + 1), Nat.cast_mul, mul_comm]
    calc
      ‖(ascPochhammer ℂ k).eval w‖ * ‖w + (k : ℂ)‖
        ≤ ((k + 1)! : ℝ) * ((k + 2 : ℕ) : ℝ) :=
          mul_le_mul ih hstep (norm_nonneg _) (Nat.cast_nonneg _)
      _ = ((k + 2)! : ℝ) := hfact

private lemma continuousAt_case_one_tail_one :
    ContinuousAt
      (fun w : ℂ ↦ ∑' m : ℕ, gammaPochhammerRatio w (m + 1) *
        (riemannZeta (w + ((m + 1 : ℕ) : ℂ)) - 1)) 1 := by
  let U : Set ℂ := Metric.ball (1 : ℂ) (1 / 2)
  let σ : ℝ := 3 / 2
  let Z : ℝ := ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-σ)
  have hZ0 : 0 ≤ Z := tsum_nonneg fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hu : Summable (fun m : ℕ ↦ ((2 : ℝ) ^ m)⁻¹ * Z) := by
    have hgeom : Summable (fun m : ℕ ↦ ((2 : ℝ) ^ m)⁻¹) := by
      simpa [one_div_pow] using summable_geometric_two
    exact hgeom.mul_right Z
  have hre_U : ∀ w ∈ U, (1 / 2 : ℝ) < w.re := by
    intro w hw
    have hdist : ‖w - 1‖ < 1 / 2 := by simpa [U, dist_eq_norm] using Metric.mem_ball.mp hw
    have hre : |w.re - 1| ≤ ‖w - 1‖ := by
      simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (w - 1)
    linarith [(abs_le.mp hre).1]
  have hcont_m : ∀ m : ℕ, ContinuousOn
      (fun w : ℂ ↦ gammaPochhammerRatio w (m + 1) *
        (riemannZeta (w + ((m + 1 : ℕ) : ℂ)) - 1)) U := by
    intro m w hw
    have hw_re := hre_U w hw
    have hgam_cont : ContinuousAt (fun z : ℂ ↦ gammaPochhammerRatio z (m + 1)) w := by
      have hev : (fun z : ℂ ↦ gammaPochhammerRatio z (m + 1)) =ᶠ[𝓝 w]
          fun z : ℂ ↦ (ascPochhammer ℂ (m + 1)).eval z / ((m + 2)! : ℂ) := by
        have hopen : IsOpen {z : ℂ | -((m + 1 : ℕ) : ℝ) < z.re} :=
          isOpen_lt continuous_const Complex.continuous_re
        have hmem : w ∈ {z : ℂ | -((m + 1 : ℕ) : ℝ) < z.re} := by
          change -((m + 1 : ℕ) : ℝ) < w.re
          linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
        filter_upwards [hopen.mem_nhds hmem] with z hz
        exact gammaPochhammerRatio_eq_ascPochhammer_div hz
      exact (((Polynomial.continuous _).div_const _).continuousAt).congr hev.symm
    have hne1 : w + ((m + 1 : ℕ) : ℂ) ≠ 1 := by
      intro h1
      have hre := congr_arg Complex.re h1
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith
    have hzeta_cont : ContinuousAt (fun z : ℂ ↦ riemannZeta (z + ((m + 1 : ℕ) : ℂ)) - 1) w := by
      have hadd : ContinuousAt (fun z : ℂ ↦ z + ((m + 1 : ℕ) : ℂ)) w :=
        continuousAt_id.add continuousAt_const
      exact ((ContinuousAt.comp (g := riemannZeta) (f := fun z : ℂ ↦ z + ((m + 1 : ℕ) : ℂ))
        (differentiableAt_riemannZeta hne1).continuousAt hadd).sub continuousAt_const)
    exact (hgam_cont.mul hzeta_cont).continuousWithinAt
  have hbound : ∀ (m : ℕ) (w : ℂ), w ∈ U →
      ‖gammaPochhammerRatio w (m + 1) * (riemannZeta (w + ((m + 1 : ℕ) : ℂ)) - 1)‖ ≤
        ((2 : ℝ) ^ m)⁻¹ * Z := by
    intro m w hw
    have hw_re := hre_U w hw
    have hw_norm : ‖w‖ ≤ 2 := by
      have hdist : ‖w - 1‖ < 1 / 2 := by simpa [U, dist_eq_norm] using Metric.mem_ball.mp hw
      have htri := norm_sub_norm_le w (1 : ℂ)
      rw [norm_one] at htri
      linarith
    have hgam_le : ‖gammaPochhammerRatio w (m + 1)‖ ≤ 1 := by
      have hm_re : -((m + 1 : ℕ) : ℝ) < w.re := by
        linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
      rw [gammaPochhammerRatio_eq_ascPochhammer_div hm_re, norm_div, Complex.norm_natCast]
      have hpos : (0 : ℝ) < ((m + 2)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      exact (div_le_one hpos).mpr (norm_ascPochhammer_le_factorial_of_norm_le_two hw_norm (m + 1))
    have hzeta_le : ‖riemannZeta (w + ((m + 1 : ℕ) : ℂ)) - 1‖ ≤ ((2 : ℝ) ^ m)⁻¹ * Z := by
      have harg : w + ((m + 1 : ℕ) : ℂ) = (w + 1) + (m : ℂ) := by push_cast; ring
      have hw1_re : σ ≤ (w + 1).re := by
        simp only [σ, Complex.add_re, Complex.one_re]
        linarith
      rw [harg]
      exact norm_riemannZeta_add_nat_sub_one_le (by norm_num : (1 : ℝ) < σ) hw1_re m
    rw [norm_mul]
    calc
      ‖gammaPochhammerRatio w (m + 1)‖ * ‖riemannZeta (w + ((m + 1 : ℕ) : ℂ)) - 1‖
        ≤ 1 * (((2 : ℝ) ^ m)⁻¹ * Z) :=
          mul_le_mul hgam_le hzeta_le (norm_nonneg _) zero_le_one
      _ = ((2 : ℝ) ^ m)⁻¹ * Z := one_mul _
  have hcontU : ContinuousOn
      (fun w : ℂ ↦ ∑' m : ℕ, gammaPochhammerRatio w (m + 1) *
        (riemannZeta (w + ((m + 1 : ℕ) : ℂ)) - 1)) U :=
    continuousOn_tsum hcont_m hu hbound
  exact hcontU.continuousAt (Metric.ball_mem_nhds 1 (by norm_num))

/-- Deduction of the simple pole of `\zeta(s)` at `s = 1` with residue `1` directly from the
order-`1` series identity `riemannZeta_case_one_series` and continuity of its tail at `s = 1`. -/
theorem tendsto_sub_one_mul_riemannZeta_from_case_one :
    Tendsto (fun s : ℂ ↦ (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) := by
  let T : ℂ → ℂ := fun w ↦
    ∑' m : ℕ, gammaPochhammerRatio w (m + 1) * (riemannZeta (w + ((m + 1 : ℕ) : ℂ)) - 1)
  have hlim : Tendsto (fun s : ℂ ↦ 1 + (s - 1) * (1 - T s)) (𝓝[≠] 1) (𝓝 1) := by
    have hcont : ContinuousAt (fun s : ℂ ↦ 1 + (s - 1) * (1 - T s)) 1 :=
      continuousAt_const.add
        ((continuousAt_id.sub continuousAt_const).mul
          (continuousAt_const.sub continuousAt_case_one_tail_one))
    have htend : Tendsto (fun s : ℂ ↦ 1 + (s - 1) * (1 - T s)) (𝓝[≠] 1)
        (𝓝 (1 + ((1 : ℂ) - 1) * (1 - T 1))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hval : 1 + ((1 : ℂ) - 1) * (1 - T 1) = 1 := by ring
    rwa [hval] at htend
  refine hlim.congr' ?_
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1mem : (1 : ℂ) ∈ {s : ℂ | 0 < s.re} := by norm_num
  have hmem : {s : ℂ | 0 < s.re} ∈ 𝓝[≠] (1 : ℂ) := nhdsWithin_le_nhds (hopen.mem_nhds h1mem)
  filter_upwards [hmem, self_mem_nhdsWithin] with s hs hs1
  have hser := riemannZeta_case_one_series hs hs1
  rw [(summable_case_one_series hs).tsum_eq_zero_add] at hser
  have hgam0 : gammaPochhammerRatio s 0 = 1 := by
    rw [gammaPochhammerRatio_eq_ascPochhammer_div (by simpa using hs)]
    simp
  rw [hgam0, one_mul, Nat.cast_zero, add_zero] at hser
  have hs1_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hzeta : riemannZeta s = 1 / (s - 1) + (1 - T s) := by
    change (riemannZeta s - 1) + T s = 1 / (s - 1) at hser
    linear_combination hser
  rw [hzeta, mul_add, mul_one_div_cancel hs1_sub]

private lemma gammaPochhammerRatio_two (k : ℕ) : gammaPochhammerRatio 2 k = 1 := by
  rw [gammaPochhammerRatio_def]
  have hgam2 : Complex.Gamma (2 : ℂ) = 1 := by
    have harg : (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 := by norm_num
    rw [harg, Complex.Gamma_nat_eq_factorial]
    simp
  have hgam_k2 : Complex.Gamma ((k : ℂ) + 2) ≠ 0 := by
    have harg : ((k : ℂ) + 2) = ((k + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [harg, Complex.Gamma_nat_eq_factorial]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hgam2, mul_one, add_comm (2 : ℂ) (k : ℂ), div_self hgam_k2]

/-- Summability of `\sum_{k=0}^\infty (\zeta(k + 2) - 1)`. -/
theorem summable_riemannZeta_add_two_sub_one :
    Summable (fun k : ℕ ↦ riemannZeta ((k + 2 : ℕ) : ℂ) - 1) := by
  have h := summable_case_one_series (s := 2) (by norm_num)
  refine h.congr fun k ↦ ?_
  rw [gammaPochhammerRatio_two, one_mul]
  congr 2
  push_cast
  ring

/-- Classical evaluation `\sum_{k=0}^\infty (\zeta(k + 2) - 1) = 1`, obtained by specializing the
order-`1` series identity at `s = 2`. -/
theorem tsum_riemannZeta_add_two_sub_one :
    ∑' k : ℕ, (riemannZeta ((k + 2 : ℕ) : ℂ) - 1) = 1 := by
  have h := riemannZeta_case_one_series (s := 2) (by norm_num) (by norm_num)
  have hcongr :
      ∑' k : ℕ, gammaPochhammerRatio 2 k * (riemannZeta (2 + (k : ℂ)) - 1) =
        ∑' k : ℕ, (riemannZeta ((k + 2 : ℕ) : ℂ) - 1) := by
    refine tsum_congr fun k ↦ ?_
    rw [gammaPochhammerRatio_two, one_mul]
    congr 2
    push_cast
    ring
  rw [hcongr] at h
  rw [h]
  norm_num

/-- Decay of the zeta tail values `\zeta(k + 2) - 1 \to 0` as `k \to \infty`. -/
theorem tendsto_riemannZeta_add_two_sub_one_zero :
    Tendsto (fun k : ℕ ↦ riemannZeta ((k + 2 : ℕ) : ℂ) - 1) atTop (𝓝 0) :=
  summable_riemannZeta_add_two_sub_one.tendsto_atTop_zero

/-! ### Section 4: Explicit identities for `p = 2` -/

/-- Closed form of the first Faulhaber sum `P_1(n) = \sum_{i=1}^n i = n(n + 1) / 2`. -/
theorem faulhaberSum_one (n : ℕ) :
    faulhaberSum 1 n = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  rw [faulhaberSum_def]
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    push_cast
    ring

/-- The order-`2` Bernoulli subtraction polynomial is `f_2(x) = x(x - 1) / 2`. -/
lemma bernoulliSubPoly_two (x : ℝ) :
    bernoulliSubPoly 2 x = x * (x - 1) / 2 := by
  rw [bernoulliSubPoly_eq_sum 2 x]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  norm_num [bernoulli_zero, bernoulli_one, Nat.choose]
  ring

/-- Periodicity of the subtracted order-`2` step-function sum on `[0, \infty)`. -/
theorem stepPowerSum_two_sub_periodic {x : ℝ} (hx : 0 ≤ x) :
    stepPowerSum 2 (x + 1) - (x + 1) * ((x + 1) - 1) / 2 =
      stepPowerSum 2 x - x * (x - 1) / 2 := by
  rw [← bernoulliSubPoly_two (x + 1), ← bernoulliSubPoly_two x]
  exact stepPowerSum_sub_bernoulliSubPoly_periodic (p := 2) (by omega) hx

/-- The order-`2` rational continuation polynomial is constant: `Q_2(s) = 1 / 2`. -/
lemma zetaRationalPoly_two (s : ℂ) : zetaRationalPoly 2 s = 1 / 2 := by
  rw [zetaRationalPoly_succ (p := 1) le_rfl, zetaRationalPoly_one, bernoulli_one]
  norm_num

/-- Explicit formula for the order-`2` series coefficients: `A_{2, k} = (k - 1) / 2`. -/
lemma zetaSeriesCoeff_two (k : ℕ) : zetaSeriesCoeff 2 k = ((k : ℚ) - 1) / 2 := by
  rw [zetaSeriesCoeff_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, bernoulli_zero, bernoulli_one]
  push_cast
  ring

private lemma iteratedBernoulliAntideriv_two_zero (t : ℝ) :
    iteratedBernoulliAntideriv 2 0 t = t * (1 - t) := by
  rw [iteratedBernoulliAntideriv_eq_sum 2 0 t]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  norm_num [bernoulli_zero, bernoulli_one, Nat.choose]
  ring

private lemma iteratedBernoulliAntideriv_two_one (t : ℝ) :
    iteratedBernoulliAntideriv 2 1 t = (3 * t ^ 2 - 2 * t ^ 3) / 6 := by
  rw [iteratedBernoulliAntideriv_eq_sum 2 1 t]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  norm_num [bernoulli_zero, bernoulli_one, Nat.choose, Nat.factorial]
  ring

/-- Order-`2` integral representation of `\zeta(s)` on `\mathrm{Re}\, s > -1` (`s \neq 1`). -/
theorem riemannZeta_eq_case_two_integral {s : ℂ} (hs : -1 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 / (s - 1) + 1 / 2 +
        s * (s + 1) / 2 * ∑' n : ℕ, ∫ x in (0 : ℝ)..1,
          (x : ℂ) * (1 - (x : ℂ)) / ((x + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + 2) := by
  have hs' : -((2 - 1 : ℕ) : ℝ) < s.re := by simpa using hs
  have h := riemannZeta_eq_integral_continuation (p := 2) (by omega) hs' hs1
  rw [zetaRationalPoly_two] at h
  have hpoch2 : (ascPochhammer ℂ 2).eval s / ((2 ! : ℕ) : ℂ) = s * (s + 1) / 2 := by
    rw [ascPochhammer_succ_right, ascPochhammer_one]
    simp [Nat.factorial]
  rw [hpoch2] at h
  refine h.trans ?_
  congr 2
  refine tsum_congr fun n ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
  have ht : (bernoulli 2 : ℝ) - bernoulliFun 2 t = t * (1 - t) := by
    simpa [iteratedBernoulliAntideriv_zero] using iteratedBernoulliAntideriv_two_zero t
  rw [ht]
  push_cast
  rfl

/-- One-step integration-by-parts identity for the order-`2` continuation on
`\mathrm{Re}\, s > -1` (`s \neq 1`). -/
theorem riemannZeta_eq_case_two_ibp {s : ℂ} (hs : -1 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 / (s - 1) + 1 / 2 + s * (s + 1) / 12 * (riemannZeta (s + 2) - 1) +
        s * (s + 1) * (s + 2) / 12 * ∑' n : ℕ, ∫ x in (0 : ℝ)..1,
          (3 * (x : ℂ) ^ 2 - 2 * (x : ℂ) ^ 3) /
            ((x + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + 3) := by
  have hs' : -((2 - 1 : ℕ) : ℝ) < s.re := by simpa using hs
  have hcont := riemannZeta_eq_integral_continuation (p := 2) (by omega) hs' hs1
  have hibp := ibp_finite_tsum_eq (p := 2) (by omega) hs' 1
  simp only [iteratedBernoulliAntideriv_zero] at hibp
  rw [hibp, zetaRationalPoly_two, Finset.range_one, Finset.sum_singleton, add_zero,
    zetaSeriesCoeff_two] at hcont
  have hgam2 : gammaPochhammerRatio s 2 = s * (s + 1) / 6 := by
    have hs_m2 : -((2 : ℕ) : ℝ) < s.re := by norm_num; linarith
    rw [gammaPochhammerRatio_eq_ascPochhammer_div hs_m2,
      ascPochhammer_succ_right, ascPochhammer_one]
    simp [Nat.factorial]
  have hpoch3 : (ascPochhammer ℂ 3).eval s / ((2 ! : ℕ) : ℂ) = s * (s + 1) * (s + 2) / 2 := by
    rw [ascPochhammer_succ_right, ascPochhammer_succ_right, ascPochhammer_one]
    simp [Nat.factorial]
  have hrem :
      ∑' n : ℕ, ∫ t in (0 : ℝ)..1,
          (iteratedBernoulliAntideriv 2 1 t : ℂ) /
            ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((2 + 1 : ℕ) : ℂ)) =
        (1 / 6 : ℂ) * ∑' n : ℕ, ∫ x in (0 : ℝ)..1,
          (3 * (x : ℂ) ^ 2 - 2 * (x : ℂ) ^ 3) /
            ((x + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + 3) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [iteratedBernoulliAntideriv_two_one]
    have hexp : s + ((2 + 1 : ℕ) : ℂ) = s + 3 := by push_cast; ring
    rw [hexp]
    push_cast
    ring
  rw [hgam2, hpoch3, hrem] at hcont
  rw [hcont]
  push_cast
  ring

/-- Order-`2` series identity for `\zeta(s)` on `\mathrm{Re}\, s > -1` (`s \neq 1`). -/
theorem riemannZeta_case_two_series {s : ℂ} (hs : -1 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 / (s - 1) + 1 / 2 +
        (1 / 2 : ℂ) * ∑' m : ℕ, (((m + 2 : ℕ) : ℂ) - 1) * gammaPochhammerRatio s (m + 2) *
          (riemannZeta (s + ((m + 2 : ℕ) : ℂ)) - 1) := by
  have hs' : -((2 - 1 : ℕ) : ℝ) < s.re := by simpa using hs
  have h := riemannZeta_master_series_identity (p := 2) (by omega) hs' hs1
  rw [zetaRationalPoly_two] at h
  refine h.trans ?_
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [add_comm 2 m, zetaSeriesCoeff_two]
  push_cast
  ring

/-- Special value `\zeta(0) = -1 / 2` deduced from the order-`2` series identity. -/
theorem riemannZeta_zero_from_case_two : riemannZeta 0 = -(1 / 2 : ℂ) := by
  have h := riemannZeta_neg_nat_of_master_series (p := 2) (n := 0) (by omega)
  simp only [Nat.cast_zero, neg_zero, zetaRationalPoly_two] at h
  rw [h]
  norm_num

/-- Order-`2` series representation of `\zeta'(0)`. -/
theorem deriv_riemannZeta_zero_case_two :
    deriv riemannZeta 0 =
      -1 + (1 / 2 : ℂ) * ∑' m : ℕ,
        (((m + 2 : ℕ) : ℂ) - 1) / (((m + 2 : ℕ) : ℂ) * (((m + 2 : ℕ) : ℂ) + 1)) *
          (riemannZeta ((m + 2 : ℕ) : ℂ) - 1) := by
  have h := deriv_riemannZeta_zero_series (p := 2) le_rfl
  have hd : deriv (zetaRationalPoly 2) 0 = 0 := by
    have hfun : zetaRationalPoly 2 = fun _ : ℂ ↦ (1 / 2 : ℂ) := funext zetaRationalPoly_two
    rw [hfun]
    exact deriv_const (0 : ℂ) (1 / 2 : ℂ)
  rw [hd, add_zero] at h
  refine h.trans ?_
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [add_comm 2 m, zetaSeriesCoeff_two]
  push_cast
  ring

/-! ### Section 5: Explicit identities for `p = 3` and `p = 4` -/

/-- Closed form of the second Faulhaber sum
`P_2(n) = \sum_{i=1}^n i^2 = n(n + 1)(2n + 1) / 6`. -/
theorem faulhaberSum_two (n : ℕ) :
    faulhaberSum 2 n = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  rw [faulhaberSum_def]
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    push_cast
    ring

/-- The order-`3` Bernoulli subtraction polynomial is `f_3(x) = (x - 1) x (2x - 1) / 6`. -/
lemma bernoulliSubPoly_three (x : ℝ) :
    bernoulliSubPoly 3 x = (x - 1) * x * (2 * x - 1) / 6 := by
  rw [bernoulliSubPoly_eq_sum 3 x]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, Nat.choose]
  ring

/-- The order-`3` rational continuation polynomial is `Q_3(s) = 1 / 2 + s / 12`. -/
lemma zetaRationalPoly_three (s : ℂ) : zetaRationalPoly 3 s = 1 / 2 + s / 12 := by
  rw [zetaRationalPoly_succ (p := 2) (by omega), zetaRationalPoly_two, bernoulli_two,
    ascPochhammer_one, Polynomial.eval_X]
  norm_num [Nat.factorial]
  ring

private lemma choose_two_rat (k : ℕ) :
    (((k + 1).choose 2 : ℕ) : ℚ) = ((k : ℚ) + 1) * (k : ℚ) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, Nat.cast_add, Nat.cast_one, ih]
    ring

/-- Explicit formula for the order-`3` series coefficients:
`A_{3, k} = -((k - 2)(k - 3)) / 12`. -/
lemma zetaSeriesCoeff_three (k : ℕ) :
    zetaSeriesCoeff 3 k = -(((k : ℚ) - 2) * ((k : ℚ) - 3)) / 12 := by
  rw [zetaSeriesCoeff_succ_p 2 k, zetaSeriesCoeff_two, bernoulli_two, choose_two_rat]
  ring

/-- Combined order-`3` / order-`4` series identity for `\zeta(s)` on `\mathrm{Re}\, s > -3`
(`s \neq 1`). Because `B_3 = 0`, the `p = 3` and `p = 4` identities coincide and automatically
extend from `\mathrm{Re}\, s > -2` to `\mathrm{Re}\, s > -3`. -/
theorem riemannZeta_case_three_four_series {s : ℂ} (hs : -3 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 / (s - 1) + 1 / 2 + s / 12 -
        (1 / 12 : ℂ) * ∑' m : ℕ,
          (((m + 4 : ℕ) : ℂ) - 2) * (((m + 4 : ℕ) : ℂ) - 3) *
            gammaPochhammerRatio s (m + 4) *
            (riemannZeta (s + ((m + 4 : ℕ) : ℂ)) - 1) := by
  have hs' : -((3 : ℕ) : ℝ) < s.re := by simpa using hs
  have h := riemannZeta_master_series_identity_odd_ext (p := 3) le_rfl ⟨1, rfl⟩ hs' hs1
  rw [zetaRationalPoly_three] at h
  have hsum :
      ∑' m : ℕ, ((zetaSeriesCoeff 3 (3 + 1 + m) : ℚ) : ℂ) *
          gammaPochhammerRatio s (3 + 1 + m) *
          (riemannZeta (s + ((3 + 1 + m : ℕ) : ℂ)) - 1) =
        -(1 / 12 : ℂ) * ∑' m : ℕ,
          (((m + 4 : ℕ) : ℂ) - 2) * (((m + 4 : ℕ) : ℂ) - 3) *
            gammaPochhammerRatio s (m + 4) *
            (riemannZeta (s + ((m + 4 : ℕ) : ℂ)) - 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hidx : 3 + 1 + m = m + 4 := by omega
    rw [hidx, zetaSeriesCoeff_three]
    push_cast
    ring
  rw [hsum] at h
  linear_combination h

/-- The trivial zero `\zeta(-2) = 0` deduced from the order-`4` master series identity. -/
theorem riemannZeta_neg_two_from_case_four : riemannZeta (-2) = 0 := by
  have h := riemannZeta_neg_nat_of_master_series (p := 4) (n := 2) (by omega)
  rw [zetaRationalPoly_succ_of_odd (p := 3) le_rfl ⟨1, rfl⟩, zetaRationalPoly_three] at h
  norm_num at h
  exact h

/-- Special value `\zeta(0) = -1 / 2` deduced from the order-`4` master series identity. -/
theorem riemannZeta_zero_from_case_four : riemannZeta 0 = -(1 / 2 : ℂ) := by
  have h := riemannZeta_neg_nat_of_master_series (p := 4) (n := 0) (by omega)
  rw [zetaRationalPoly_succ_of_odd (p := 3) le_rfl ⟨1, rfl⟩, zetaRationalPoly_three] at h
  norm_num at h
  exact h

/-- Corrected order-`4` series representation of `\zeta'(0)`:
`\zeta'(0) = -11/12 - (1/12) \sum_{k=4}^\infty \frac{(k - 2)(k - 3)}{k(k + 1)} (\zeta(k) - 1)`.
Note that the corresponding display in `Riemann.tex` omits the factor `1 / 12` before the series;
see `Errata.lean` and `README.md#formalization-notes`. -/
theorem deriv_riemannZeta_zero_case_four :
    deriv riemannZeta 0 =
      -(11 / 12 : ℂ) - (1 / 12 : ℂ) * ∑' m : ℕ,
        (((m + 4 : ℕ) : ℂ) - 2) * (((m + 4 : ℕ) : ℂ) - 3) /
          (((m + 4 : ℕ) : ℂ) * (((m + 4 : ℕ) : ℂ) + 1)) *
          (riemannZeta ((m + 4 : ℕ) : ℂ) - 1) := by
  have h := deriv_riemannZeta_zero_series (p := 4) (by omega)
  have hd : deriv (zetaRationalPoly 4) 0 = 1 / 12 := by
    have hfun : zetaRationalPoly 4 = fun s : ℂ ↦ (1 / 2 : ℂ) + s / 12 := by
      ext s
      rw [zetaRationalPoly_succ_of_odd (p := 3) le_rfl ⟨1, rfl⟩, zetaRationalPoly_three]
    rw [hfun]
    have hhd : HasDerivAt (fun s : ℂ ↦ (1 / 2 : ℂ) + s / 12) (1 / 12) (0 : ℂ) := by
      have h1 := ((hasDerivAt_id (0 : ℂ)).div_const (12 : ℂ)).const_add (1 / 2 : ℂ)
      simpa using h1
    exact hhd.deriv
  rw [hd] at h
  have hsum :
      ∑' m : ℕ, ((zetaSeriesCoeff 4 (4 + m) : ℚ) : ℂ) /
          (((4 + m : ℕ) : ℂ) * (((4 + m : ℕ) : ℂ) + 1)) *
          (riemannZeta ((4 + m : ℕ) : ℂ) - 1) =
        -(1 / 12 : ℂ) * ∑' m : ℕ,
          (((m + 4 : ℕ) : ℂ) - 2) * (((m + 4 : ℕ) : ℂ) - 3) /
            (((m + 4 : ℕ) : ℂ) * (((m + 4 : ℕ) : ℂ) + 1)) *
            (riemannZeta ((m + 4 : ℕ) : ℂ) - 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [add_comm 4 m, zetaSeriesCoeff_succ_of_odd (p := 3) le_rfl ⟨1, rfl⟩, zetaSeriesCoeff_three]
    push_cast
    ring
  rw [hsum] at h
  linear_combination h

end Papers.arxiv_2605_28610
