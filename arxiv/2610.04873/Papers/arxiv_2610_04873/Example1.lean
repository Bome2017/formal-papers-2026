module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip J. Elias, Qiyu Sun, Nader Motee,
   "From Hamilton-Jacobi-Bellman to Riccati via Carleman: The Scalar Case", arXiv:2610.04873
   (v1), https://arxiv.org/abs/2610.04873. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2610_04873.ClosedForm
public import Papers.arxiv_2610_04873.Stability

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Example 1: Polynomial Drift with Rational Input

This module formalizes Section 5, Example 1 (`\eqref{eqn:example1}`–`\eqref{Dynamical.Ex1}` and
lines 789–817) of Philip J. Elias, Qiyu Sun, and Nader Motee, *From Hamilton--Jacobi--Bellman to
Riccati via Carleman: The Scalar Case* (`arXiv:2610.04873v1`, `2026-10-04`), using only standard
Lean axioms.

The scalar input-affine system is
`ẋ = (x + x^2) + (1 - x/3)⁻¹ u` with state cost `q(x) = x^2` and control weight `r = 1`.
We verify all standing assumptions, establish the geometric power series of `g` on `(-3, 3)`,
compute the closed-form expressions for `l(x)`, `V_x(x)`, `u^*(x)`, and the optimal closed-loop
dynamics on `x < 3`, prove analyticity of the complex extension `ex1VxComplex` on the disc
`|z| < ρ₀ := √(6 - 3√2) ∈ (1.325, 1.327)` via `Complex.slitPlane`, deduce the real Maclaurin
series and Cauchy coefficient estimates on `(-ρ, ρ)` for every `0 < ρ < ρ₀`, and prove that the
branch point `z₀ = (1 - 3/√2) + (1/√2)i` on `|z| = ρ₀` prevents any holomorphic extension across
`|z| = ρ₀`.

## Main declarations

* `Papers.«arxiv-2610.04873».ex1F`, `ex1G`, `ex1Q`, `ex1R`, `ex1Rho`, `ex1VxComplex`,
  `ex1BranchSingularity`: system functions, exact radius `ρ₀ = √(6 - 3√2)`, complex value-gradient
  extension, and branch singularity `z₀`.
* `Papers.«arxiv-2610.04873».ex1_standing_assumptions`, `hasFPowerSeriesOnBall_ex1G`: standing
  assumptions and geometric power series on radius `3`.
* `Papers.«arxiv-2610.04873».carlemanL_ex1_eq`, `hjbValueDeriv_ex1_eq`,
  `hjbOptimalControl_ex1_eq`, `closedLoop_ex1_eq`: closed-form formulas on `x < 3`.
* `Papers.«arxiv-2610.04873».ex1Rho_bounds`, `ex1Radicand_mem_slitPlane`,
  `analyticOnNhd_ex1VxComplex`, `ex1VxComplex_ofReal_eq`, `ex1_hasSum_hjbCoeff`,
  `ex1_cauchy_bound`: disc analyticity, agreement on `(-ρ₀, ρ₀)`, and Cauchy estimates.
* `Papers.«arxiv-2610.04873».norm_ex1BranchSingularity`, `ex1Radicand_at_singularity`,
  `not_analyticOnNhd_extension_ex1VxComplex`, `not_analyticOnNhd_extension_hjbValueDeriv`:
  branch singularity on `|z| = ρ₀` and non-extendability past `ρ₀`.

## Source correspondence

* `root.tex`, Section 5 (`Example 1: Polynomial drift with
  rational input`, lines 789–817, `\eqref{eqn:example1}` and `\eqref{Dynamical.Ex1}`).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_04873

section Example1Defs

/-- Drift function `f(x) = x + x^2` for the polynomial-drift system. -/
def ex1F (x : ℝ) : ℝ := x + x ^ 2

theorem ex1F_def : ex1F = fun x ↦ x + x ^ 2 := (rfl)
@[simp] theorem ex1F_apply (x : ℝ) : ex1F x = x + x ^ 2 := (rfl)
theorem ex1F_zero : ex1F 0 = 0 := by simp

/-- Input gain function `g(x) = (1 - x / 3)⁻¹` for the rational-input system. -/
noncomputable def ex1G (x : ℝ) : ℝ := (1 - x / 3)⁻¹

theorem ex1G_def : ex1G = fun x ↦ (1 - x / 3)⁻¹ := (rfl)
@[simp] theorem ex1G_apply (x : ℝ) : ex1G x = (1 - x / 3)⁻¹ := (rfl)
theorem ex1G_zero : ex1G 0 = 1 := by simp

/-- Quadratic state cost function `q(x) = x^2`. -/
def ex1Q (x : ℝ) : ℝ := x ^ 2

theorem ex1Q_def : ex1Q = fun x ↦ x ^ 2 := (rfl)
@[simp] theorem ex1Q_apply (x : ℝ) : ex1Q x = x ^ 2 := (rfl)
theorem ex1Q_zero : ex1Q 0 = 0 := by simp

/-- Scalar control weight `r = 1`. -/
def ex1R : ℝ := 1

theorem ex1R_def : ex1R = 1 := (rfl)
theorem ex1R_pos : 0 < ex1R := by rw [ex1R_def]; norm_num

/-- Exact analyticity radius `ρ₀ = √(6 - 3√2)`. -/
noncomputable def ex1Rho : ℝ := Real.sqrt (6 - 3 * Real.sqrt 2)

theorem ex1Rho_def : ex1Rho = Real.sqrt (6 - 3 * Real.sqrt 2) := (rfl)

/-- Complex-analytic continuation of the value gradient `V_x` on `|z| < ex1Rho`. -/
noncomputable def ex1VxComplex (z : ℂ) : ℂ :=
  (2 * (3 * z - z ^ 2) / 9) *
    (3 + 2 * z - z ^ 2 + (9 + (3 + 2 * z - z ^ 2) ^ 2) ^ (1 / 2 : ℂ))

theorem ex1VxComplex_def :
    ex1VxComplex = fun z ↦
      (2 * (3 * z - z ^ 2) / 9) *
        (3 + 2 * z - z ^ 2 + (9 + (3 + 2 * z - z ^ 2) ^ 2) ^ (1 / 2 : ℂ)) :=
  (rfl)

@[simp] theorem ex1VxComplex_apply (z : ℂ) :
    ex1VxComplex z =
      (2 * (3 * z - z ^ 2) / 9) *
        (3 + 2 * z - z ^ 2 + (9 + (3 + 2 * z - z ^ 2) ^ 2) ^ (1 / 2 : ℂ)) :=
  (rfl)

theorem ex1VxComplex_zero : ex1VxComplex 0 = 0 := by simp

end Example1Defs

section Example1Standing

theorem ex1G_pos_of_lt {x : ℝ} (hx : x < 3) : 0 < ex1G x := by
  rw [ex1G_apply, inv_pos]; linarith

theorem ex1G_ne_zero_of_lt {x : ℝ} (hx : x < 3) : ex1G x ≠ 0 :=
  (ex1G_pos_of_lt hx).ne'

/-- `ex1G` admits the geometric Maclaurin series `∑ (1/3)^k x^k` on the ball of radius `3`. -/
theorem hasFPowerSeriesOnBall_ex1G :
    HasFPowerSeriesOnBall ex1G (.ofScalars ℝ (fun k ↦ (3 : ℝ)⁻¹ ^ k)) 0 3 := by
  have hconst : (fun k : ℕ ↦ ‖(3 : ℝ)⁻¹ ^ k‖ / ‖(3 : ℝ)⁻¹ ^ (k + 1)‖) = fun _ ↦ (3 : ℝ) := by
    ext k
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ]
    field_simp [pow_ne_zero k (by norm_num : (3 : ℝ)⁻¹ ≠ 0)]
  have hrad : (FormalMultilinearSeries.ofScalars ℝ (fun k ↦ (3 : ℝ)⁻¹ ^ k)).radius = 3 := by
    simpa using FormalMultilinearSeries.ofScalars_radius_eq_of_tendsto ℝ
      (fun k : ℕ ↦ (3 : ℝ)⁻¹ ^ k) (r := (3 : ℝ≥0)) (by norm_num)
      (hconst ▸ tendsto_const_nhds)
  refine ⟨hrad.ge, by norm_num, fun {y} hy ↦ ?_⟩
  have hy_lt : ‖y‖ < 3 := by
    have he : ‖y‖ₑ < ENNReal.ofReal 3 := by simpa [Metric.mem_eball] using hy
    rw [← ofReal_norm] at he; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 he
  have hy3 : ‖y / 3‖ < 1 := by
    rw [norm_div, show ‖(3 : ℝ)‖ = 3 by norm_num, div_lt_one (by norm_num)]; exact hy_lt
  rw [zero_add, ex1G_apply]
  refine (hasSum_geometric_of_norm_lt_one hy3).congr_fun fun k ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm, div_pow,
    div_eq_mul_inv, inv_pow]

theorem analyticAt_ex1F_zero : AnalyticAt ℝ ex1F 0 := by
  rw [ex1F_def]; exact analyticAt_id.add (analyticAt_id.pow 2)

theorem analyticAt_ex1G_zero : AnalyticAt ℝ ex1G 0 := hasFPowerSeriesOnBall_ex1G.analyticAt

theorem analyticAt_ex1Q_zero : AnalyticAt ℝ ex1Q 0 := by
  rw [ex1Q_def]; exact analyticAt_id.pow 2

theorem deriv_ex1F_zero : deriv ex1F 0 = 1 := by
  have hd : HasDerivAt ex1F (1 + 2 * (0 : ℝ) ^ (2 - 1) * 1) 0 := by
    rw [ex1F_def]; exact (hasDerivAt_id 0).add ((hasDerivAt_id 0).pow 2)
  simpa using hd.deriv

theorem deriv_ex1Q_zero : deriv ex1Q 0 = 0 := by
  have hd : HasDerivAt ex1Q (2 * (0 : ℝ) ^ (2 - 1) * 1) 0 := by
    rw [ex1Q_def]; exact (hasDerivAt_id 0).pow 2
  simpa using hd.deriv

theorem taylorCoeff_ex1F_one : taylorCoeff ex1F 1 = 1 := by rw [taylorCoeff_one, deriv_ex1F_zero]
theorem taylorCoeff_ex1G_zero : taylorCoeff ex1G 0 = 1 := by rw [taylorCoeff_zero, ex1G_zero]

theorem taylorCoeff_ex1Q_two : taylorCoeff ex1Q 2 = 1 := by
  have hd : dslope ex1Q 0 = id := by
    ext y; rcases eq_or_ne y 0 with rfl | hy
    · simp [dslope_same, deriv_ex1Q_zero]
    · simp [dslope_of_ne, hy, slope_def_field, sq, mul_div_cancel_right₀ _ hy]
  rw [← taylorCoeff_dslope, hd, taylorCoeff_one, deriv_id]

theorem hamDelta_ex1 : hamDelta ex1F ex1G ex1Q ex1R = 2 := by
  rw [hamDelta_def, taylorCoeff_ex1F_one, taylorCoeff_ex1Q_two, taylorCoeff_ex1G_zero, ex1R_def]
  norm_num

theorem ex1Q_nonneg (x : ℝ) : 0 ≤ ex1Q x := by rw [ex1Q_apply]; exact sq_nonneg x

theorem ex1_detectable {x : ℝ} (_ : ex1F x = 0) (hq : ex1Q x = 0) : x = 0 := by
  rw [ex1Q_apply] at hq; exact sq_eq_zero_iff.1 hq

/-- Verification of all standing controllability, detectability, and analyticity hypotheses. -/
theorem ex1_standing_assumptions :
    0 < ex1R ∧ ex1F 0 = 0 ∧ ex1Q 0 = 0 ∧ deriv ex1Q 0 = 0 ∧
      taylorCoeff ex1F 1 = 1 ∧ taylorCoeff ex1G 0 = 1 ∧ taylorCoeff ex1Q 2 = 1 ∧
      hamDelta ex1F ex1G ex1Q ex1R = 2 ∧ (∀ x, 0 ≤ ex1Q x) ∧
      (∀ x, ex1F x = 0 → ex1Q x = 0 → x = 0) ∧
      AnalyticAt ℝ ex1F 0 ∧ AnalyticAt ℝ ex1G 0 ∧ AnalyticAt ℝ ex1Q 0 :=
  ⟨ex1R_pos, ex1F_zero, ex1Q_zero, deriv_ex1Q_zero, taylorCoeff_ex1F_one, taylorCoeff_ex1G_zero,
    taylorCoeff_ex1Q_two, hamDelta_ex1, ex1Q_nonneg, fun _ ↦ ex1_detectable,
    analyticAt_ex1F_zero, analyticAt_ex1G_zero, analyticAt_ex1Q_zero⟩

end Example1Standing

section Example1ClosedForm

/-- Closed form of the divided-difference lift `l(x)` on `x < 3`. -/
theorem carlemanL_ex1_eq {x : ℝ} (hx : x < 3) :
    carlemanL ex1F ex1G ex1Q ex1R x = (9 + (3 + 2 * x - x ^ 2) ^ 2) / (3 - x) ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [carlemanL_zero ex1R ex1F_zero ex1Q_zero deriv_ex1Q_zero
      analyticAt_ex1F_zero analyticAt_ex1G_zero analyticAt_ex1Q_zero, hamDelta_ex1]; norm_num
  · rw [carlemanL_eq_inv_sq ex1R ex1F_zero ex1Q_zero deriv_ex1Q_zero
      analyticAt_ex1F_zero.differentiableAt analyticAt_ex1G_zero.differentiableAt
      analyticAt_ex1Q_zero.differentiableAt hx0]
    have h3x : 3 - x ≠ 0 := sub_ne_zero.2 hx.ne'
    have h1x : 1 - x / 3 ≠ 0 := by linarith
    have hzpow : x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by norm_num [zpow_neg]
    rw [ex1F_apply, ex1Q_apply, ex1G_apply, ex1R_def, hzpow]
    field_simp [hx0, h3x, h1x]; ring

/-- Closed-form positive-curvature value gradient `V_x(x)` on `x < 3`. -/
theorem hjbValueDeriv_ex1_eq {x : ℝ} (hx : x < 3) :
    hjbValueDeriv ex1F ex1G ex1Q ex1R x =
      (2 * (3 * x - x ^ 2) / 9) *
        (3 + 2 * x - x ^ 2 + Real.sqrt (9 + (3 + 2 * x - x ^ 2) ^ 2)) := by
  have h3x : 0 < 3 - x := sub_pos.2 hx
  have h1x : 1 - x / 3 ≠ 0 := by linarith
  rw [hjbValueDeriv_def, carlemanL_ex1_eq hx, ex1F_apply, ex1G_apply, ex1R_def,
    Real.sqrt_div (by positivity), Real.sqrt_sq h3x.le]
  field_simp [h3x.ne', h1x]; ring

/-- Closed-form optimal control `u^*(x)` on `x < 3`. -/
theorem hjbOptimalControl_ex1_eq {x : ℝ} (hx : x < 3) :
    hjbOptimalControl ex1F ex1G ex1Q ex1R x =
      -(x / 3) * (3 + 2 * x - x ^ 2 + Real.sqrt (9 + (3 + 2 * x - x ^ 2) ^ 2)) := by
  have h3x : 0 < 3 - x := sub_pos.2 hx
  have h1x : 1 - x / 3 ≠ 0 := by linarith
  rw [hjbOptimalControl_def, carlemanL_ex1_eq hx, ex1F_apply, ex1G_apply,
    Real.sqrt_div (by positivity), Real.sqrt_sq h3x.le]
  field_simp [h3x.ne', h1x]; ring

/-- Closed-loop vector field `f(x) + g(x) u^*(x)` on `x < 3`. -/
theorem closedLoop_ex1_eq {x : ℝ} (hx : x < 3) :
    ex1F x + ex1G x * hjbOptimalControl ex1F ex1G ex1Q ex1R x =
      -x * Real.sqrt (9 + (3 + 2 * x - x ^ 2) ^ 2) / (3 - x) := by
  have h3x : 0 < 3 - x := sub_pos.2 hx
  rw [closedLoop_hjbOptimalControl_eq ex1R (ex1G_ne_zero_of_lt hx), carlemanL_ex1_eq hx,
    Real.sqrt_div (by positivity), Real.sqrt_sq h3x.le]
  ring

/-- `hjbValueDeriv ex1F ex1G ex1Q ex1R` solves the HJB equation for all `x < 3`. -/
theorem hjbResidual_ex1_eq_zero {x : ℝ} (hx : x < 3) :
    hjbResidual ex1F ex1G ex1Q ex1R (hjbValueDeriv ex1F ex1G ex1Q ex1R) x = 0 :=
  hjbResidual_hjbValueDeriv_eq_zero ex1R_pos ex1F_zero ex1Q_zero deriv_ex1Q_zero
    analyticAt_ex1F_zero.differentiableAt analyticAt_ex1G_zero.differentiableAt
    analyticAt_ex1Q_zero.differentiableAt (ex1Q_nonneg x) (ex1G_ne_zero_of_lt hx)

end Example1ClosedForm

section Example1Analytic

private lemma six_sub_three_sqrt_two_pos : 0 < 6 - 3 * Real.sqrt 2 := by
  have hsq : (3 * Real.sqrt 2) ^ 2 < 6 ^ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [Real.sqrt_nonneg 2]

theorem ex1Rho_pos : 0 < ex1Rho := by
  rw [ex1Rho_def]; exact Real.sqrt_pos.2 six_sub_three_sqrt_two_pos

theorem ex1Rho_sq : ex1Rho ^ 2 = 6 - 3 * Real.sqrt 2 := by
  rw [ex1Rho_def]; exact Real.sq_sqrt six_sub_three_sqrt_two_pos.le

/-- Numerical bracket `1.325 < √(6 - 3√2) < 1.327`. -/
theorem ex1Rho_bounds : 1.325 < ex1Rho ∧ ex1Rho < 1.327 := by
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1.325 < ex1Rho := by
    have hpow : (3 * Real.sqrt 2) ^ 2 < (6 - (1.325 : ℝ) ^ 2) ^ 2 := by nlinarith [hsq2]
    have hlt : 3 * Real.sqrt 2 < 6 - (1.325 : ℝ) ^ 2 := by nlinarith
    have hlt2 : (1.325 : ℝ) ^ 2 < ex1Rho ^ 2 := by linarith [ex1Rho_sq]
    nlinarith [ex1Rho_pos]
  have h2 : ex1Rho < 1.327 := by
    have hpow : (6 - (1.327 : ℝ) ^ 2) ^ 2 < (3 * Real.sqrt 2) ^ 2 := by nlinarith [hsq2]
    have hlt : 6 - (1.327 : ℝ) ^ 2 < 3 * Real.sqrt 2 := by nlinarith
    have hlt2 : ex1Rho ^ 2 < (1.327 : ℝ) ^ 2 := by linarith [ex1Rho_sq]
    nlinarith [ex1Rho_pos]
  exact ⟨h1, h2⟩

theorem ex1Rho_lt_three : ex1Rho < 3 := by linarith [ex1Rho_bounds.2]

/-- Inside the open complex disc `|z| < ex1Rho`, `9 + (3 + 2z - z^2)^2` stays in the slit plane
`ℂ \ (-∞, 0]`. -/
theorem ex1Radicand_mem_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) ex1Rho) :
    9 + (3 + 2 * z - z ^ 2) ^ 2 ∈ Complex.slitPlane := by
  by_contra hnot
  rw [Complex.slitPlane_eq_union, Set.mem_union, not_or] at hnot
  rcases hnot with ⟨hre, him⟩
  simp only [Set.mem_ofPred_eq, not_lt, not_not] at hre him
  set u : ℂ := 3 + 2 * z - z ^ 2
  have hre' : (9 + u ^ 2).re = 9 + u.re ^ 2 - u.im ^ 2 := by simp [sq]; ring
  have him_prod : 2 * u.re * u.im = 0 := by
    have him' : (9 + u ^ 2).im = 2 * u.re * u.im := by simp [sq]; ring
    linarith
  have hure : u.re = 0 := by
    rcases mul_eq_zero.1 him_prod with h2a | hb
    · exact (mul_eq_zero.1 h2a).resolve_left two_ne_zero
    · exfalso; rw [hre', hb] at hre; nlinarith [sq_nonneg u.re]
  have hb9 : 9 ≤ u.im ^ 2 := by rw [hre', hure] at hre; linarith
  set w : ℂ := z - 1
  have hw_sq : w ^ 2 = 4 - u := by dsimp [w, u]; ring
  have hw2_re : (w ^ 2).re = 4 := by rw [hw_sq]; simp [hure]
  have hw2_im : (w ^ 2).im = -u.im := by rw [hw_sq]; simp
  have hw_norm4 : ‖w‖ ^ 4 = 16 + u.im ^ 2 := by
    have hn : ‖w ^ 2‖ ^ 2 = 16 + u.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hw2_re, hw2_im]; ring
    rwa [norm_pow, ← pow_mul] at hn
  set s : ℝ := ‖w‖ ^ 2
  have hs5 : 5 ≤ s := by
    have hs25 : 25 ≤ s ^ 2 := by
      have : s ^ 2 = ‖w‖ ^ 4 := by dsimp [s]; ring
      linarith [hw_norm4, hb9]
    nlinarith [sq_nonneg ‖w‖]
  have hxy_sum : w.re ^ 2 + w.im ^ 2 = s := by
    dsimp [s]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hxy_diff : w.re ^ 2 - w.im ^ 2 = 4 := by rw [← hw2_re]; simp [sq]
  have hz_sq : ‖z‖ ^ 2 = 1 + s + 2 * w.re := by
    have hzw : z = w + 1 := by dsimp [w]; ring
    rw [hzw, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    linarith [hxy_sum]
  have hneg_2x : -2 * w.re ≤ Real.sqrt (2 * s + 8) := by
    have hsq_eq : (-2 * w.re) ^ 2 = 2 * s + 8 := by linarith
    rw [← hsq_eq, Real.sqrt_sq_eq_abs]; exact le_abs_self _
  have hsqrt_le : Real.sqrt (2 * s + 8) ≤ s - 5 + 3 * Real.sqrt 2 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h6s2 : 2 < 6 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2, hs2]
    have hpoly : (s - 5 + 3 * Real.sqrt 2) ^ 2 - (2 * s + 8) =
        (s - 5) * (s - 7 + 6 * Real.sqrt 2) := by nlinarith [hs2]
    have hdiff_nn : 0 ≤ (s - 5 + 3 * Real.sqrt 2) ^ 2 - (2 * s + 8) := by
      rw [hpoly]; exact mul_nonneg (by linarith) (by linarith)
    exact Real.sqrt_le_iff.2 ⟨by linarith [Real.sqrt_nonneg 2], by linarith⟩
  have hz_lt : ‖z‖ ^ 2 < ex1Rho ^ 2 := by
    have hnorm : ‖z‖ < ex1Rho := by simpa [Metric.mem_ball, dist_zero_right] using hz
    nlinarith [norm_nonneg z, ex1Rho_pos]
  linarith [ex1Rho_sq]

/-- `ex1VxComplex` is holomorphic on the open complex disc `Metric.ball 0 ex1Rho`. -/
theorem analyticOnNhd_ex1VxComplex :
    AnalyticOnNhd ℂ ex1VxComplex (Metric.ball (0 : ℂ) ex1Rho) := by
  have hpre : AnalyticOnNhd ℂ (fun z : ℂ ↦ 2 * (3 * z - z ^ 2) / 9) (Metric.ball 0 ex1Rho) :=
    (analyticOnNhd_const.mul ((analyticOnNhd_const.mul analyticOnNhd_id).sub
      (analyticOnNhd_id.pow 2))).div_const
  have hu : AnalyticOnNhd ℂ (fun z : ℂ ↦ 3 + 2 * z - z ^ 2) (Metric.ball 0 ex1Rho) :=
    (analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)).sub
      (analyticOnNhd_id.pow 2)
  have hrad : AnalyticOnNhd ℂ (fun z : ℂ ↦ 9 + (3 + 2 * z - z ^ 2) ^ 2)
      (Metric.ball 0 ex1Rho) := analyticOnNhd_const.add (hu.pow 2)
  have hsqrt : AnalyticOnNhd ℂ (fun z : ℂ ↦ (9 + (3 + 2 * z - z ^ 2) ^ 2) ^ (1 / 2 : ℂ))
      (Metric.ball 0 ex1Rho) :=
    hrad.cpow analyticOnNhd_const fun z hz ↦ ex1Radicand_mem_slitPlane hz
  rw [ex1VxComplex_def]
  exact hpre.mul (hu.add hsqrt)

/-- On `(-ex1Rho, ex1Rho)`, `ex1VxComplex` restricts to `hjbValueDeriv ex1F ex1G ex1Q ex1R`. -/
theorem ex1VxComplex_ofReal_eq {x : ℝ} (hx : x ∈ Set.Ioo (-ex1Rho) ex1Rho) :
    ex1VxComplex (x : ℂ) = (hjbValueDeriv ex1F ex1G ex1Q ex1R x : ℂ) := by
  rw [hjbValueDeriv_ex1_eq (hx.2.trans ex1Rho_lt_three), ex1VxComplex_apply]
  set t : ℝ := 9 + (3 + 2 * x - x ^ 2) ^ 2
  have hcpow : ((t : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt t : ℂ) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, ← Complex.ofReal_cpow (by dsimp [t]; positivity), Real.sqrt_eq_rpow]
  have ht_cast : (9 + (3 + 2 * (x : ℂ) - (x : ℂ) ^ 2) ^ 2) = (t : ℂ) := by
    dsimp [t]; push_cast; ring
  rw [ht_cast, hcpow]; push_cast; ring

/-- For every `0 < ρ < ex1Rho`, `hjbValueDeriv` admits a convergent Maclaurin power series on
`(-ρ, ρ)`. -/
theorem ex1_hasFPowerSeriesOnBall {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < ex1Rho) :
    ∃ p : FormalMultilinearSeries ℝ ℝ ℝ,
      HasFPowerSeriesOnBall (hjbValueDeriv ex1F ex1G ex1Q ex1R) p 0 (ENNReal.ofReal ρ) := by
  let r₁ : ℝ := (ρ + ex1Rho) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < ex1Rho := by dsimp [r₁]; linarith
  let r₁nn : ℝ≥0 := ⟨r₁, hr₁_pos.le⟩
  have hsub : Metric.closedBall (0 : ℂ) r₁nn ⊆ Metric.ball (0 : ℂ) ex1Rho := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]; exact hz.trans_lt hr₁_lt
  have hpC : HasFPowerSeriesOnBall ex1VxComplex (cauchyPowerSeries ex1VxComplex 0 r₁nn) 0 r₁nn :=
    ((analyticOnNhd_ex1VxComplex.mono hsub).differentiableOn).hasFPowerSeriesOnBall
      (NNReal.coe_pos.1 hr₁_pos)
  have hnorm_ofReal : ‖Complex.ofRealCLM‖ₑ = 1 := by
    have h1 : ‖Complex.ofRealCLM‖ = 1 := ContinuousLinearMap.opNorm_eq_of_bounds zero_le_one
      (fun x ↦ by simp) (fun N _ hN ↦ by simpa using hN 1)
    have hnn : ‖Complex.ofRealCLM‖₊ = 1 := NNReal.eq h1
    rw [eNorm_eq_nnNorm, hnn, ENNReal.coe_one]
  have hpR0 := (hpC.restrictScalars (𝕜 := ℝ)).compContinuousLinearMap
    (u := Complex.ofRealCLM) (x := 0)
  rw [hnorm_ofReal, div_one] at hpR0
  have heq_ball : EqOn (Complex.reCLM ∘ ex1VxComplex ∘ Complex.ofRealCLM)
      (hjbValueDeriv ex1F ex1G ex1Q ex1R) (Metric.eball (0 : ℝ) r₁nn) := by
    intro x hx
    have hx' : |x| < (r₁nn : ℝ) := by simpa [Metric.mem_eball, edist_zero_right] using hx
    have hx_lt : |x| < r₁ := hx'
    have hx_oo : x ∈ Set.Ioo (-ex1Rho) ex1Rho := by
      rcases abs_lt.1 hx_lt with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    dsimp only [Function.comp_apply]
    rw [Complex.ofRealCLM_apply, ex1VxComplex_ofReal_eq hx_oo, Complex.reCLM_apply,
      Complex.ofReal_re]
  have hρ_lt_r₁ : ENNReal.ofReal ρ < (r₁nn : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hr₁_pos).2 (by dsimp [r₁]; linarith)
  exact ⟨_, ((Complex.reCLM.comp_hasFPowerSeriesOnBall hpR0).congr heq_ball).mono
    (ENNReal.ofReal_pos.2 hρ_pos) hρ_lt_r₁.le⟩

/-- Convergent Maclaurin expansion `V_x(x) = ∑ v_k x^k` on `(-ρ, ρ)` for any `0 < ρ < ex1Rho`. -/
theorem ex1_hasSum_hjbCoeff {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < ex1Rho)
    {x : ℝ} (hx : x ∈ Set.Ioo (-ρ) ρ) :
    HasSum (fun k ↦ hjbCoeff ex1F ex1G ex1Q ex1R k * x ^ k)
      (hjbValueDeriv ex1F ex1G ex1Q ex1R x) := by
  obtain ⟨p, hp⟩ := ex1_hasFPowerSeriesOnBall hρ_pos hρ_lt
  have hx_eb : ‖x‖ₑ < ENNReal.ofReal ρ := by
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).2 (abs_lt.2 hx)
  simpa only [hjbCoeff_def] using hasFPowerSeriesOnBall_hasSum_taylorCoeff hp hx_eb

/-- Cauchy coefficient bound `|v_k| ≤ M ρ^{-k}` for every `0 < ρ < ex1Rho`. -/
theorem ex1_cauchy_bound {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < ex1Rho) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, |hjbCoeff ex1F ex1G ex1Q ex1R k| ≤ M * ρ ^ (-(k : ℤ)) := by
  let ρ' : ℝ := (ρ + ex1Rho) / 2
  have hρ'_pos : 0 < ρ' := by dsimp [ρ']; linarith
  obtain ⟨p, hp⟩ := ex1_hasFPowerSeriesOnBall hρ'_pos (by dsimp [ρ']; linarith)
  obtain ⟨M, hM0, hM⟩ := cauchy_bound_of_hasFPowerSeriesOnBall hp hρ_pos
    ((ENNReal.ofReal_lt_ofReal_iff hρ'_pos).2 (by dsimp [ρ']; linarith))
  exact ⟨M, hM0, fun k ↦ by simpa only [hjbCoeff_def] using hM k⟩

end Example1Analytic

section Example1Singularity

/-- Exact branch-point singularity `z₀ = (1 - 3/√2) + (1/√2)i` on `|z| = ex1Rho`. -/
noncomputable def ex1BranchSingularity : ℂ :=
  ((1 - 3 / Real.sqrt 2 : ℝ) : ℂ) + ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I

theorem ex1BranchSingularity_def :
    ex1BranchSingularity =
      ((1 - 3 / Real.sqrt 2 : ℝ) : ℂ) + ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I :=
  (rfl)

private lemma ex1BranchSingularity_re : ex1BranchSingularity.re = 1 - 3 / Real.sqrt 2 := by
  simp [ex1BranchSingularity_def]

private lemma ex1BranchSingularity_im : ex1BranchSingularity.im = 1 / Real.sqrt 2 := by
  simp only [ex1BranchSingularity_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add]

theorem norm_ex1BranchSingularity : ‖ex1BranchSingularity‖ = ex1Rho := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnorm_sq : ‖ex1BranchSingularity‖ ^ 2 = ex1Rho ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ex1BranchSingularity_re, ex1BranchSingularity_im,
      ex1Rho_sq]
    field_simp [hs2.ne']; nlinarith [hsq2]
  nlinarith [norm_nonneg ex1BranchSingularity, ex1Rho_pos]

/-- The radicand `9 + (3 + 2z - z^2)^2` vanishes at `z₀ = ex1BranchSingularity`. -/
theorem ex1Radicand_at_singularity :
    9 + (3 + 2 * ex1BranchSingularity - ex1BranchSingularity ^ 2) ^ 2 = 0 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h43 : (4 - 3 * Complex.I).re = 4 ∧ (4 - 3 * Complex.I).im = -3 := by simp
  have hsq : (ex1BranchSingularity - 1) ^ 2 = 4 - 3 * Complex.I := by
    apply Complex.ext
    · rw [h43.1]
      simp only [sq, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, sub_zero, ex1BranchSingularity_re, ex1BranchSingularity_im]
      field_simp [hs2.ne']; nlinarith [hsq2]
    · rw [h43.2]
      simp only [sq, Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, sub_zero, ex1BranchSingularity_re, ex1BranchSingularity_im]
      field_simp [hs2.ne']; nlinarith [hsq2]
  have hu : 3 + 2 * ex1BranchSingularity - ex1BranchSingularity ^ 2 = 3 * Complex.I := by
    calc 3 + 2 * ex1BranchSingularity - ex1BranchSingularity ^ 2
        = 4 - (ex1BranchSingularity - 1) ^ 2 := by ring
      _ = 3 * Complex.I := by rw [hsq]; ring
  rw [hu]; linear_combination 9 * Complex.I_sq

/-- No holomorphic function `W : ℂ → ℂ` on a strictly larger disc `Metric.ball 0 R` (`ex1Rho < R`)
can extend `ex1VxComplex` from `Metric.ball 0 ex1Rho`. -/
theorem not_analyticOnNhd_extension_ex1VxComplex {R : ℝ} (hR : ex1Rho < R) {W : ℂ → ℂ}
    (hW_an : AnalyticOnNhd ℂ W (Metric.ball 0 R))
    (hW_ext : ∀ z ∈ Metric.ball (0 : ℂ) ex1Rho, W z = ex1VxComplex z) : False := by
  let d : ℂ → ℂ := fun z ↦ 2 * (3 * z - z ^ 2)
  let u : ℂ → ℂ := fun z ↦ 3 + 2 * z - z ^ 2
  let p : ℂ → ℂ := fun z ↦ 9 + u z ^ 2
  let H : ℂ → ℂ := fun z ↦ 9 * W z - d z * u z
  let G : ℂ → ℂ := fun z ↦ H z ^ 2 - d z ^ 2 * p z
  have hd_an : AnalyticOnNhd ℂ d (Metric.ball 0 R) :=
    analyticOnNhd_const.mul ((analyticOnNhd_const.mul analyticOnNhd_id).sub
      (analyticOnNhd_id.pow 2))
  have hu_an : AnalyticOnNhd ℂ u (Metric.ball 0 R) :=
    (analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)).sub
      (analyticOnNhd_id.pow 2)
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball 0 R) :=
    (analyticOnNhd_const.mul hW_an).sub (hd_an.mul hu_an)
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 R) :=
    (hH_an.pow 2).sub ((hd_an.pow 2).mul (analyticOnNhd_const.add (hu_an.pow 2)))
  have hG_ball : ∀ z ∈ Metric.ball (0 : ℂ) ex1Rho, G z = 0 := fun z hz ↦ by
    have hHz : H z = d z * (p z) ^ (1 / 2 : ℂ) := by
      dsimp [H]; rw [hW_ext z hz, ex1VxComplex_apply]
      change 9 * ((d z / 9) * (u z + (p z) ^ (1 / 2 : ℂ))) - d z * u z =
        d z * (p z) ^ (1 / 2 : ℂ)
      ring
    have hcpow : ((p z) ^ (1 / 2 : ℂ)) ^ 2 = p z := by
      by_cases hpz : p z = 0; · simp [hpz]
      · rw [sq, ← Complex.cpow_add _ _ hpz]; norm_num
    dsimp [G]; rw [hHz, mul_pow, hcpow, sub_self]
  have hG_ev0 : G =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (by simp [ex1Rho_pos] : (0 : ℂ) ∈ Metric.ball 0 ex1Rho)] with z hz
    exact hG_ball z hz
  have hG_all : EqOn G 0 (Metric.ball 0 R) :=
    hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) R).isPreconnected
      (by rw [Metric.mem_ball, dist_zero_right, norm_zero]; exact ex1Rho_pos.trans hR) hG_ev0
  set z₀ : ℂ := ex1BranchSingularity
  have hz₀_mem : z₀ ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right, norm_ex1BranchSingularity]; exact hR
  have hpz₀ : p z₀ = 0 := ex1Radicand_at_singularity
  have hHz₀ : H z₀ = 0 := eq_zero_of_pow_eq_zero <| by
    have hGz₀ : G z₀ = 0 := hG_all hz₀_mem
    dsimp [G] at hGz₀; rw [hpz₀, mul_zero, sub_zero] at hGz₀; exact hGz₀
  have hG_ev_z₀ : G =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz₀_mem] with z hz; exact hG_all hz
  have hdG_z₀ : deriv G z₀ = 0 := by rw [hG_ev_z₀.deriv_eq]; simp
  have hp_an : AnalyticOnNhd ℂ p (Metric.ball 0 R) := analyticOnNhd_const.add (hu_an.pow 2)
  have hdG_calc : HasDerivAt G (2 * H z₀ ^ (2 - 1) * deriv H z₀ -
      (2 * d z₀ ^ (2 - 1) * deriv d z₀ * p z₀ + d z₀ ^ 2 * deriv p z₀)) z₀ :=
    ((hH_an z₀ hz₀_mem).differentiableAt.hasDerivAt.fun_pow 2).fun_sub
      (((hd_an z₀ hz₀_mem).differentiableAt.hasDerivAt.fun_pow 2).fun_mul
        (hp_an z₀ hz₀_mem).differentiableAt.hasDerivAt)
  have hdG_eq : deriv G z₀ = -(d z₀ ^ 2 * deriv p z₀) := by
    rw [hdG_calc.deriv, hHz₀, hpz₀]; ring
  have hprod_zero : d z₀ ^ 2 * deriv p z₀ = 0 := by
    rw [hdG_z₀, eq_comm, neg_eq_zero] at hdG_eq; exact hdG_eq
  have hdu : HasDerivAt u (2 - 2 * z₀) z₀ := by
    simpa [u] using ((hasDerivAt_const z₀ (3 : ℂ)).fun_add
      ((hasDerivAt_id z₀).const_mul (2 : ℂ))).fun_sub ((hasDerivAt_id z₀).fun_pow 2)
  have hdp : HasDerivAt p (2 * u z₀ ^ (2 - 1) * (2 - 2 * z₀)) z₀ := by
    simpa [p] using (hasDerivAt_const z₀ (9 : ℂ)).fun_add (hdu.fun_pow 2)
  have hdp_eq : deriv p z₀ = 2 * u z₀ * (2 - 2 * z₀) := by rw [hdp.deriv]; ring
  have hz₀_im : z₀.im ≠ 0 := by
    dsimp [z₀]; rw [ex1BranchSingularity_im]
    exact div_ne_zero one_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne'
  have hz₀_ne0 : z₀ ≠ 0 := fun h ↦ hz₀_im (by rw [h, Complex.zero_im])
  have h3z₀_ne0 : 3 - z₀ ≠ 0 := fun h ↦ hz₀_im <| by
    have him : (3 - z₀).im = 0 := by rw [h, Complex.zero_im]
    simpa [Complex.sub_im] using him
  have hdz₀_ne0 : d z₀ ≠ 0 := by
    have : d z₀ = 2 * z₀ * (3 - z₀) := by dsimp [d]; ring
    rw [this]; exact mul_ne_zero (mul_ne_zero two_ne_zero hz₀_ne0) h3z₀_ne0
  have huz₀_ne0 : u z₀ ≠ 0 := fun h ↦ by
    have hpz := hpz₀; dsimp [p] at hpz; rw [h] at hpz; norm_num at hpz
  have h2z₀_ne0 : 2 - 2 * z₀ ≠ 0 := fun h ↦ hz₀_im <| by
    have him : (2 - 2 * z₀).im = 0 := by rw [h, Complex.zero_im]
    simpa [Complex.sub_im, Complex.mul_im] using him
  rw [hdp_eq] at hprod_zero
  exact (mul_ne_zero (pow_ne_zero 2 hdz₀_ne0)
    (mul_ne_zero (mul_ne_zero two_ne_zero huz₀_ne0) h2z₀_ne0)) hprod_zero

/-- No holomorphic function `W : ℂ → ℂ` on a strictly larger disc `Metric.ball 0 R` (`ex1Rho < R`)
can extend `hjbValueDeriv ex1F ex1G ex1Q ex1R` from `(-ex1Rho, ex1Rho)`. -/
theorem not_analyticOnNhd_extension_hjbValueDeriv {R : ℝ} (hR : ex1Rho < R) {W : ℂ → ℂ}
    (hW_an : AnalyticOnNhd ℂ W (Metric.ball 0 R))
    (hW_ext : ∀ x ∈ Set.Ioo (-ex1Rho) ex1Rho,
      W (x : ℂ) = (hjbValueDeriv ex1F ex1G ex1Q ex1R x : ℂ)) : False := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball 0 ex1Rho := by
    rw [Metric.mem_ball, dist_zero_right, norm_zero]; exact ex1Rho_pos
  have hclos : (0 : ℂ) ∈ closure ({z : ℂ | W z = ex1VxComplex z} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (ε / 2) (ex1Rho / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos ex1Rho_pos)
    have ht_mem : t ∈ Set.Ioo (-ex1Rho) ex1Rho :=
      ⟨by linarith [ex1Rho_pos], (min_le_right _ _).trans_lt (half_lt_self ex1Rho_pos)⟩
    refine ⟨(t : ℂ), ⟨?_, by simp [ht_pos.ne']⟩, ?_⟩
    · rw [Set.mem_ofPred_eq, hW_ext t ht_mem, ex1VxComplex_ofReal_eq ht_mem]
    · rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  exact not_analyticOnNhd_extension_ex1VxComplex hR hW_an <|
    (hW_an.mono (Metric.ball_subset_ball hR.le)).eqOn_of_preconnected_of_mem_closure
      analyticOnNhd_ex1VxComplex (convex_ball (0 : ℂ) ex1Rho).isPreconnected h0_mem hclos

/-- Any real Maclaurin power series for `hjbValueDeriv ex1F ex1G ex1Q ex1R` converges on at most
radius `ex1Rho`. -/
theorem ex1_powerSeries_radius_le {R : ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hp : HasFPowerSeriesOnBall (hjbValueDeriv ex1F ex1G ex1Q ex1R) p 0 (ENNReal.ofReal R)) :
    R ≤ ex1Rho := by
  by_contra hlt; push Not at hlt
  let pℂ : FormalMultilinearSeries ℂ ℂ ℂ := .ofScalars ℂ (fun k ↦ (p.coeff k : ℂ))
  have hpℂ_rad : ENNReal.ofReal R ≤ pℂ.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦
      FormalMultilinearSeries.le_radius_of_summable_norm _
        ((p.summable_norm_mul_pow (hr.trans_le hp.r_le)).congr fun k ↦ ?_)
    have hpk : ‖pℂ k‖ = ‖p k‖ := by
      dsimp [pℂ]
      rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs,
        ← coeff_norm_eq_formalMultilinearSeries_norm]
    rw [hpk]
  have hpℂ_pos : 0 < pℂ.radius :=
    (ENNReal.ofReal_pos.2 (ex1Rho_pos.trans hlt)).trans_le hpℂ_rad
  have hsum_an : AnalyticOnNhd ℂ pℂ.sum (Metric.ball 0 R) := fun z hz ↦ by
    have hz' : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hz_eb : ‖z‖ₑ < ENNReal.ofReal R := by
      rw [← ofReal_norm]; exact (ENNReal.ofReal_lt_ofReal_iff (ex1Rho_pos.trans hlt)).2 hz'
    exact (pℂ.hasFPowerSeriesOnBall hpℂ_pos).analyticOnNhd z
      (by simpa [Metric.mem_eball, edist_zero_right] using hz_eb.trans_le hpℂ_rad)
  have hsum_ext : ∀ x ∈ Set.Ioo (-ex1Rho) ex1Rho,
      pℂ.sum (x : ℂ) = (hjbValueDeriv ex1F ex1G ex1Q ex1R x : ℂ) := fun x hx ↦ by
    have hx_eb : ‖x‖ₑ < ENNReal.ofReal R := by
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact (ENNReal.ofReal_lt_ofReal_iff (ex1Rho_pos.trans hlt)).2 ((abs_lt.2 hx).trans hlt)
    have hsumR := hasFPowerSeriesOnBall_hasSum_taylorCoeff hp hx_eb
    have hcoeff : ∀ k : ℕ, taylorCoeff (hjbValueDeriv ex1F ex1G ex1Q ex1R) k = p.coeff k :=
      fun k ↦ taylorCoeff_eq_of_hasFPowerSeriesAt hp.hasFPowerSeriesAt k
    simp_rw [hcoeff] at hsumR
    have hsumC : HasSum (fun k : ℕ ↦ pℂ k fun _ ↦ (x : ℂ)) (pℂ.sum (x : ℂ)) := pℂ.hasSum <| by
      have hxc : ‖(x : ℂ)‖ₑ < ENNReal.ofReal R := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
        exact (ENNReal.ofReal_lt_ofReal_iff (ex1Rho_pos.trans hlt)).2 ((abs_lt.2 hx).trans hlt)
      simpa [Metric.mem_eball, edist_zero_right] using hxc.trans_le hpℂ_rad
    have hcongr : (fun k : ℕ ↦ pℂ k fun _ ↦ (x : ℂ)) =
        fun k : ℕ ↦ ((p.coeff k * x ^ k : ℝ) : ℂ) := by
      ext k; dsimp [pℂ]
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; push_cast; rfl
    rw [hcongr] at hsumC
    exact hsumC.unique (by simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.hasSum hsumR)
  exact not_analyticOnNhd_extension_hjbValueDeriv hlt hsum_an hsum_ext

end Example1Singularity

end Papers.arxiv_2610_04873
