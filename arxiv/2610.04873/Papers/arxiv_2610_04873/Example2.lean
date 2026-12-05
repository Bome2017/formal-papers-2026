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

public import PaperLib.Analysis.SpecialFunctions.TangentSeries
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2610_04873.CarlemanRecursion
public import Papers.arxiv_2610_04873.ClosedForm
public import Papers.arxiv_2610_04873.Stability

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5, Example 2: Trigonometric Drift and Input

This module formalizes Section 5, Example 2 (lines 819–838 and Figure `\ref{fig:example_2}`) of
Philip J. Elias, Qiyu Sun, and Nader Motee, *From Hamilton--Jacobi--Bellman to Riccati via
Carleman: The Scalar Case* (`arXiv:2610.04873v1`, `2026-10-04`), using only standard Lean axioms.

The scalar input-affine system is `ẋ = tan x + (sec x) u` with state cost `q(x) = (1/2) sin^2 x`
and control weight `r = 1/2`. We verify all standing assumptions (`f_1 = 1`, `g_0 = 1`,
`q_2 = 1/2`, `Δ = 2`, `π_2 = (1 + √2)/2`, detectability and `g ≠ 0` on `(-π/2, π/2)`), derive the
closed-form expressions for `carlemanL`, `hjbValueDeriv`, `hjbOptimalControl`, `hjbValueFun`, and
the optimal closed-loop dynamics on `(-π/2, π/2)`, prove pole cancellation and entire real and
complex analyticity of `V_x(x) = (1 + √2) sin x cos x` together with its infinite-radius Maclaurin
series, and prove from odd/even parity symmetry that `v_{2k} = 0`, `π_{2k+3} = 0`, and every even
finite-section truncation `U_{2k+2}`, `u_{2k+2}` equals the preceding odd one `U_{2k+1}`,
`u_{2k+1}`.

## Main declarations

* `Papers.«arxiv-2610.04873».ex2F`, `ex2G`, `ex2Q`, `ex2R`, `ex2V`, `ex2VxExact`,
  `ex2UStarExact`, `ex2VxComplex`, `ex2VxFPS`: system functions, exact closed-form solutions,
  complex continuation, and entire formal power series.
* `Papers.«arxiv-2610.04873».ex2_standing_assumptions`: verification of all standing
  analyticity, linearization, `Δ = 2`, `π_2 = (1 + √2)/2`, and detectability conditions.
* `Papers.«arxiv-2610.04873».carlemanL_ex2_eq`, `hjbValueDeriv_ex2_eq`,
  `hjbOptimalControl_ex2_eq`, `hjbValueFun_ex2_eq`, `closedLoop_ex2_eq`: closed forms on
  `(-π/2, π/2)`.
* `Papers.«arxiv-2610.04873».ex2_pole_cancellation`, `analyticOnNhd_ex2VxExact`,
  `analyticOnNhd_ex2VxComplex`, `hasFPowerSeriesOnBall_ex2VxExact`,
  `hasSum_hjbCoeff_ex2`: pole cancellation, entire analyticity, and infinite-radius series.
* `Papers.«arxiv-2610.04873».hjbCoeff_ex2_even`, `carlemanPiSol_ex2_odd`,
  `liftedControlVec_ex2_odd`, `liftedUFin_ex2_even_eq_odd`,
  `liftedFeedbackFin_ex2_even_eq_odd`, `tendsto_liftedUFin_ex2`: parity symmetry, vanishing odd
  Carleman coefficients, even/odd truncation equality, and global convergence of `U_N`.

## Source correspondence

* `root.tex`, Section 5, Example 2 (lines 819–838) and
  Figure `\ref{fig:example_2}`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_04873

section Example2Defs

/-- Drift function `f(x) = tan x`. -/
noncomputable def ex2F (x : ℝ) : ℝ := Real.tan x

theorem ex2F_def : ex2F = fun x ↦ Real.tan x := (rfl)
theorem ex2F_apply (x : ℝ) : ex2F x = Real.tan x := (rfl)
@[simp] theorem ex2F_zero : ex2F 0 = 0 := by rw [ex2F_apply, Real.tan_zero]

/-- Input gain function `g(x) = sec x = (cos x)⁻¹`. -/
noncomputable def ex2G (x : ℝ) : ℝ := (Real.cos x)⁻¹

theorem ex2G_def : ex2G = fun x ↦ (Real.cos x)⁻¹ := (rfl)
theorem ex2G_apply (x : ℝ) : ex2G x = (Real.cos x)⁻¹ := (rfl)
@[simp] theorem ex2G_zero : ex2G 0 = 1 := by rw [ex2G_apply, Real.cos_zero, inv_one]

/-- Quadratic-trigonometric state cost `q(x) = (1 / 2) sin^2 x`. -/
noncomputable def ex2Q (x : ℝ) : ℝ := (1 / 2 : ℝ) * Real.sin x ^ 2

theorem ex2Q_def : ex2Q = fun x ↦ (1 / 2 : ℝ) * Real.sin x ^ 2 := (rfl)
theorem ex2Q_apply (x : ℝ) : ex2Q x = (1 / 2 : ℝ) * Real.sin x ^ 2 := (rfl)
@[simp] theorem ex2Q_zero : ex2Q 0 = 0 := by rw [ex2Q_apply, Real.sin_zero]; norm_num

/-- Scalar control weight `r = 1 / 2`. -/
noncomputable def ex2R : ℝ := 1 / 2

theorem ex2R_def : ex2R = 1 / 2 := (rfl)
theorem ex2R_pos : 0 < ex2R := by rw [ex2R_def]; norm_num

/-- Exact closed-form value function `V(x) = ((1 + √2) / 2) sin^2 x`. -/
noncomputable def ex2V (x : ℝ) : ℝ := (1 + Real.sqrt 2) / 2 * Real.sin x ^ 2

theorem ex2V_def : ex2V = fun x ↦ (1 + Real.sqrt 2) / 2 * Real.sin x ^ 2 := (rfl)
theorem ex2V_apply (x : ℝ) : ex2V x = (1 + Real.sqrt 2) / 2 * Real.sin x ^ 2 := (rfl)
@[simp] theorem ex2V_zero : ex2V 0 = 0 := by rw [ex2V_apply, Real.sin_zero]; norm_num

/-- Exact closed-form value gradient `V_x(x) = (1 + √2) sin x cos x`. -/
noncomputable def ex2VxExact (x : ℝ) : ℝ := (1 + Real.sqrt 2) * Real.sin x * Real.cos x

theorem ex2VxExact_def :
    ex2VxExact = fun x ↦ (1 + Real.sqrt 2) * Real.sin x * Real.cos x := (rfl)

theorem ex2VxExact_apply (x : ℝ) :
    ex2VxExact x = (1 + Real.sqrt 2) * Real.sin x * Real.cos x := (rfl)

@[simp] theorem ex2VxExact_zero : ex2VxExact 0 = 0 := by
  rw [ex2VxExact_apply, Real.sin_zero]; norm_num

/-- Exact closed-form optimal feedback `u*(x) = -(1 + √2) sin x`. -/
noncomputable def ex2UStarExact (x : ℝ) : ℝ := -(1 + Real.sqrt 2) * Real.sin x

theorem ex2UStarExact_def : ex2UStarExact = fun x ↦ -(1 + Real.sqrt 2) * Real.sin x := (rfl)
theorem ex2UStarExact_apply (x : ℝ) : ex2UStarExact x = -(1 + Real.sqrt 2) * Real.sin x := (rfl)
@[simp] theorem ex2UStarExact_zero : ex2UStarExact 0 = 0 := by
  rw [ex2UStarExact_apply, Real.sin_zero, mul_zero]

/-- Entire complex continuation of the value gradient `V_x`. -/
noncomputable def ex2VxComplex (z : ℂ) : ℂ :=
  (1 + (Real.sqrt 2 : ℂ)) * Complex.sin z * Complex.cos z

theorem ex2VxComplex_def :
    ex2VxComplex = fun z ↦ (1 + (Real.sqrt 2 : ℂ)) * Complex.sin z * Complex.cos z := (rfl)

theorem ex2VxComplex_apply (z : ℂ) :
    ex2VxComplex z = (1 + (Real.sqrt 2 : ℂ)) * Complex.sin z * Complex.cos z := (rfl)

@[simp] theorem ex2VxComplex_zero : ex2VxComplex 0 = 0 := by
  rw [ex2VxComplex_apply, Complex.sin_zero, mul_zero, zero_mul]

end Example2Defs

section Example2Standing

theorem ex2Q_nonneg (x : ℝ) : 0 ≤ ex2Q x := by rw [ex2Q_apply]; positivity

theorem ex2G_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < ex2G x := by
  rw [ex2G_apply, inv_pos]
  exact Real.cos_pos_of_mem_Ioo hx

theorem ex2G_ne_zero_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ex2G x ≠ 0 :=
  (ex2G_pos_of_mem_Ioo hx).ne'

private lemma sin_eq_zero_of_mem_Ioo {x : ℝ}
    (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hsin : Real.sin x = 0) : x = 0 := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hsin_pos : 0 < Real.sin (-x) :=
      Real.sin_pos_of_pos_of_lt_pi (neg_pos.2 hx_neg) (by linarith [hx.1, Real.pi_pos])
    rw [Real.sin_neg, hsin, neg_zero] at hsin_pos
    exact absurd hsin_pos (lt_irrefl 0)
  · rfl
  · have hsin_pos : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [hx.2, Real.pi_pos])
    linarith

theorem ex2Q_eq_zero_iff_of_mem_Ioo {x : ℝ}
    (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) : ex2Q x = 0 ↔ x = 0 := by
  constructor
  · intro hq
    rw [ex2Q_apply, mul_eq_zero, sq_eq_zero_iff] at hq
    rcases hq with hhalf | hsin
    · norm_num at hhalf
    · exact sin_eq_zero_of_mem_Ioo hx hsin
  · intro h0; subst h0; exact ex2Q_zero

theorem ex2_detectable {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (_ : ex2F x = 0) (hq : ex2Q x = 0) : x = 0 :=
  (ex2Q_eq_zero_iff_of_mem_Ioo hx).1 hq

/-- `ex2F` is real-analytic on `(-π / 2, π / 2)` and in particular at `0`. -/
theorem analyticOnNhd_ex2F_Ioo :
    AnalyticOnNhd ℝ ex2F (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  intro x hx
  have heq : ex2F = fun y ↦ Real.sin y / Real.cos y := by
    ext y; rw [ex2F_apply, Real.tan_eq_sin_div_cos]
  rw [heq]
  exact Real.analyticAt_sin.div Real.analyticAt_cos (Real.cos_pos_of_mem_Ioo hx).ne'

theorem analyticAt_ex2F_zero : AnalyticAt ℝ ex2F 0 := by
  rw [ex2F_def]; exact Real.analyticAt_tan_zero

/-- `ex2G` is real-analytic on `(-π / 2, π / 2)` and in particular at `0`. -/
theorem analyticOnNhd_ex2G_Ioo :
    AnalyticOnNhd ℝ ex2G (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  intro x hx
  rw [ex2G_def]
  exact Real.analyticAt_cos.inv (Real.cos_pos_of_mem_Ioo hx).ne'

theorem analyticAt_ex2G_zero : AnalyticAt ℝ ex2G 0 := by
  rw [ex2G_def]; exact Real.analyticAt_cos.inv (by simp)

/-- `ex2Q` is real-analytic on all of `ℝ` and in particular at `0`. -/
theorem analyticOnNhd_ex2Q_univ : AnalyticOnNhd ℝ ex2Q Set.univ := by
  intro x _
  rw [ex2Q_def]
  exact analyticAt_const.mul (Real.analyticAt_sin.pow 2)

theorem analyticAt_ex2Q_zero : AnalyticAt ℝ ex2Q 0 :=
  analyticOnNhd_ex2Q_univ 0 (Set.mem_univ 0)

theorem deriv_ex2F_zero : deriv ex2F 0 = 1 := by
  rw [← iteratedDeriv_one, ex2F_def, Real.iteratedDeriv_tan_one_zero]

theorem hasDerivAt_ex2Q (x : ℝ) : HasDerivAt ex2Q (Real.sin x * Real.cos x) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.sin y ^ 2)
      ((1 / 2 : ℝ) * (2 * Real.sin x ^ (2 - 1) * Real.cos x)) x :=
    ((Real.hasDerivAt_sin x).pow 2).const_mul (1 / 2 : ℝ)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (ex2Q_apply y).symm)).congr_deriv
    ?_
  ring

theorem deriv_ex2Q_zero : deriv ex2Q 0 = 0 := by
  rw [(hasDerivAt_ex2Q 0).deriv, Real.sin_zero, zero_mul]

theorem taylorCoeff_ex2F_one : taylorCoeff ex2F 1 = 1 := by
  rw [taylorCoeff_one, deriv_ex2F_zero]

theorem taylorCoeff_ex2G_zero : taylorCoeff ex2G 0 = 1 := by
  rw [taylorCoeff_zero, ex2G_zero]

theorem taylorCoeff_ex2G_zero_ne : taylorCoeff ex2G 0 ≠ 0 := by
  rw [taylorCoeff_ex2G_zero]; exact one_ne_zero

theorem taylorCoeff_ex2Q_two : taylorCoeff ex2Q 2 = 1 / 2 := by
  have heq : ex2Q = fun x ↦ (1 / 2 : ℝ) * (Real.sin x * Real.sin x) := by
    ext x; rw [ex2Q_apply]; ring
  have hsin2 : AnalyticAt ℝ (fun x ↦ Real.sin x * Real.sin x) 0 :=
    Real.analyticAt_sin.mul Real.analyticAt_sin
  have hs0 : taylorCoeff Real.sin 0 = 0 := by simp
  have hs1 : taylorCoeff Real.sin 1 = 1 := by simp [Real.deriv_sin]
  rw [heq, taylorCoeff_smul hsin2, taylorCoeff_mul Real.analyticAt_sin Real.analyticAt_sin]
  simp [Finset.sum_range_succ, hs0, hs1]

theorem taylorCoeff_ex2Q_two_pos : 0 < taylorCoeff ex2Q 2 := by
  rw [taylorCoeff_ex2Q_two]; norm_num

theorem hamDelta_ex2 : hamDelta ex2F ex2G ex2Q ex2R = 2 := by
  rw [hamDelta_def, taylorCoeff_ex2F_one, taylorCoeff_ex2Q_two, taylorCoeff_ex2G_zero, ex2R_def]
  norm_num

theorem carlemanPiSol_ex2_zero :
    carlemanPiSol ex2F ex2G ex2Q ex2R 0 = (1 + Real.sqrt 2) / 2 := by
  rw [carlemanPiSol_zero, hamDelta_ex2, ex2R_def, taylorCoeff_ex2G_zero, taylorCoeff_ex2F_one]
  ring

/-- Verification of all standing controllability, detectability, and analyticity conditions for
the trigonometric system `ex2F`, `ex2G`, `ex2Q`, `ex2R`. -/
theorem ex2_standing_assumptions :
    0 < ex2R ∧ ex2F 0 = 0 ∧ ex2Q 0 = 0 ∧ deriv ex2Q 0 = 0 ∧ (∀ x, 0 ≤ ex2Q x) ∧
      AnalyticAt ℝ ex2F 0 ∧ AnalyticAt ℝ ex2G 0 ∧ AnalyticAt ℝ ex2Q 0 ∧
      taylorCoeff ex2F 1 = 1 ∧ taylorCoeff ex2G 0 = 1 ∧ taylorCoeff ex2G 0 ≠ 0 ∧
      taylorCoeff ex2Q 2 = 1 / 2 ∧ 0 < taylorCoeff ex2Q 2 ∧
      hamDelta ex2F ex2G ex2Q ex2R = 2 ∧
      carlemanPiSol ex2F ex2G ex2Q ex2R 0 = (1 + Real.sqrt 2) / 2 ∧
      ∀ x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
        ex2G x ≠ 0 ∧ (ex2F x = 0 → ex2Q x = 0 → x = 0) :=
  ⟨ex2R_pos, ex2F_zero, ex2Q_zero, deriv_ex2Q_zero, ex2Q_nonneg, analyticAt_ex2F_zero,
    analyticAt_ex2G_zero, analyticAt_ex2Q_zero, taylorCoeff_ex2F_one, taylorCoeff_ex2G_zero,
    taylorCoeff_ex2G_zero_ne, taylorCoeff_ex2Q_two, taylorCoeff_ex2Q_two_pos, hamDelta_ex2,
    carlemanPiSol_ex2_zero,
    fun _ hx ↦ ⟨ex2G_ne_zero_of_mem_Ioo hx, ex2_detectable hx⟩⟩

end Example2Standing

section Example2ClosedForm

theorem carlemanL_ex2_zero : carlemanL ex2F ex2G ex2Q ex2R 0 = 2 := by
  rw [carlemanL_zero ex2R ex2F_zero ex2Q_zero deriv_ex2Q_zero analyticAt_ex2F_zero
    analyticAt_ex2G_zero analyticAt_ex2Q_zero, hamDelta_ex2]

theorem sq_mul_carlemanL_ex2 {x : ℝ} (hcos : Real.cos x ≠ 0) :
    x ^ 2 * carlemanL ex2F ex2G ex2Q ex2R x = 2 * Real.tan x ^ 2 := by
  rw [sq_mul_carlemanL ex2R ex2F_zero ex2Q_zero deriv_ex2Q_zero
    analyticAt_ex2F_zero.differentiableAt analyticAt_ex2G_zero.differentiableAt
    analyticAt_ex2Q_zero.differentiableAt x, ex2F_apply, ex2Q_apply, ex2G_apply, ex2R_def,
    Real.tan_eq_sin_div_cos]
  field_simp [hcos]
  ring

/-- Closed form of the divided-difference lift `l(x)` away from `0` wherever `cos x ≠ 0`. -/
theorem carlemanL_ex2_eq_of_ne_zero {x : ℝ} (hcos : Real.cos x ≠ 0) (hx0 : x ≠ 0) :
    carlemanL ex2F ex2G ex2Q ex2R x = 2 * (Real.tan x / x) ^ 2 := by
  have hmul := sq_mul_carlemanL_ex2 hcos
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  calc
    carlemanL ex2F ex2G ex2Q ex2R x = (x ^ 2 * carlemanL ex2F ex2G ex2Q ex2R x) / x ^ 2 := by
      field_simp [hx2]
    _ = (2 * Real.tan x ^ 2) / x ^ 2 := by rw [hmul]
    _ = 2 * (Real.tan x / x) ^ 2 := by ring

/-- Closed form of `carlemanL` on `(-π / 2, π / 2)` (and wherever `cos x ≠ 0`). -/
theorem carlemanL_ex2_eq {x : ℝ} (hcos : Real.cos x ≠ 0) :
    carlemanL ex2F ex2G ex2Q ex2R x = if x = 0 then 2 else 2 * (Real.tan x / x) ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [carlemanL_ex2_zero]
  · simp [hx0, carlemanL_ex2_eq_of_ne_zero hcos hx0]

private lemma tan_div_self_pos_of_mem_Ioo {x : ℝ}
    (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hx0 : x ≠ 0) : 0 < Real.tan x / x := by
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hx
  rcases hx0.lt_or_gt with hneg | hpos
  · have hsin_neg : Real.sin x < 0 := by
      have hpos_sin : 0 < Real.sin (-x) :=
        Real.sin_pos_of_pos_of_lt_pi (neg_pos.2 hneg) (by linarith [hx.1, Real.pi_pos])
      rw [Real.sin_neg] at hpos_sin
      linarith
    have htan_neg : Real.tan x < 0 := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_neg_of_neg_of_pos hsin_neg hcos
    exact div_pos_of_neg_of_neg htan_neg hneg
  · have hsin_pos : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [hx.2, Real.pi_pos])
    have htan_pos : 0 < Real.tan x := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos hsin_pos hcos
    exact div_pos htan_pos hpos

/-- Sign-resolved radical identity `x * √(l(x)) = √2 * tan x` on `(-π / 2, π / 2)`. -/
theorem mul_sqrt_carlemanL_ex2_eq {x : ℝ}
    (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    x * Real.sqrt (carlemanL ex2F ex2G ex2Q ex2R x) = Real.sqrt 2 * Real.tan x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hcos : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo hx).ne'
    have hq_pos : 0 < Real.tan x / x := tan_div_self_pos_of_mem_Ioo hx hx0
    rw [carlemanL_ex2_eq_of_ne_zero hcos hx0, Real.sqrt_mul zero_le_two,
      Real.sqrt_sq hq_pos.le]
    field_simp [hx0]

/-- Closed form `hjbValueDeriv ex2F ex2G ex2Q ex2R x = ex2VxExact x` on `(-π / 2, π / 2)`. -/
theorem hjbValueDeriv_ex2_eq {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    hjbValueDeriv ex2F ex2G ex2Q ex2R x = ex2VxExact x := by
  have hcos : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo hx).ne'
  rw [hjbValueDeriv_def, mul_sqrt_carlemanL_ex2_eq hx, ex2F_apply, ex2G_apply, ex2R_def,
    ex2VxExact_apply, Real.tan_eq_sin_div_cos]
  field_simp [hcos]

/-- Closed form `hjbOptimalControl ex2F ex2G ex2Q ex2R x = ex2UStarExact x` on
`(-π / 2, π / 2)`. -/
theorem hjbOptimalControl_ex2_eq {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    hjbOptimalControl ex2F ex2G ex2Q ex2R x = ex2UStarExact x := by
  have hcos : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo hx).ne'
  rw [hjbOptimalControl_def, mul_sqrt_carlemanL_ex2_eq hx, ex2F_apply, ex2G_apply,
    ex2UStarExact_apply, Real.tan_eq_sin_div_cos]
  field_simp [hcos]

theorem hasDerivAt_ex2V (x : ℝ) : HasDerivAt ex2V (ex2VxExact x) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ (1 + Real.sqrt 2) / 2 * Real.sin y ^ 2)
      ((1 + Real.sqrt 2) / 2 * (2 * Real.sin x ^ (2 - 1) * Real.cos x)) x :=
    ((Real.hasDerivAt_sin x).pow 2).const_mul ((1 + Real.sqrt 2) / 2)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (ex2V_apply y).symm)).congr_deriv
    ?_
  rw [ex2VxExact_apply]
  ring

/-- Closed-form value function `hjbValueFun ex2F ex2G ex2Q ex2R x = ex2V x` on
`(-π / 2, π / 2)`. -/
theorem hjbValueFun_ex2_eq {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    hjbValueFun ex2F ex2G ex2Q ex2R x = ex2V x := by
  have hsub : Set.uIcc 0 x ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro s hs
    rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith [Real.pi_pos], h2.trans_lt hx.2⟩
    · exact ⟨hx.1.trans_le h1, by linarith [Real.pi_pos]⟩
  have hcongr : ∫ s in (0 : ℝ)..x, hjbValueDeriv ex2F ex2G ex2Q ex2R s =
      ∫ s in (0 : ℝ)..x, ex2VxExact s :=
    intervalIntegral.integral_congr fun s hs ↦ hjbValueDeriv_ex2_eq (hsub hs)
  have hcont : Continuous ex2VxExact := by
    have heq : ex2VxExact = fun y ↦ (1 + Real.sqrt 2) * Real.sin y * Real.cos y := ex2VxExact_def
    rw [heq]
    exact (continuous_const.mul Real.continuous_sin).mul Real.continuous_cos
  have hftc : ∫ s in (0 : ℝ)..x, ex2VxExact s = ex2V x - ex2V 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_ex2V s)
      (hcont.intervalIntegrable 0 x)
  rw [hjbValueFun_def, hcongr, hftc, ex2V_zero, sub_zero]

/-- Optimal closed-loop dynamics `f(x) + g(x) u*(x) = -√2 tan x` wherever `cos x ≠ 0`. -/
theorem closedLoop_ex2_eq {x : ℝ} (hcos : Real.cos x ≠ 0) :
    ex2F x + ex2G x * ex2UStarExact x = -Real.sqrt 2 * Real.tan x := by
  rw [ex2F_apply, ex2G_apply, ex2UStarExact_apply, Real.tan_eq_sin_div_cos]
  field_simp [hcos]
  ring

theorem closedLoop_hjbOptimalControl_ex2_eq {x : ℝ}
    (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ex2F x + ex2G x * hjbOptimalControl ex2F ex2G ex2Q ex2R x = -Real.sqrt 2 * Real.tan x := by
  rw [hjbOptimalControl_ex2_eq hx]
  exact closedLoop_ex2_eq (Real.cos_pos_of_mem_Ioo hx).ne'

/-- `ex2VxExact` solves the HJB equation wherever `cos x ≠ 0`, and `hjbValueDeriv` solves it on
`(-π / 2, π / 2)`. -/
theorem hjbResidual_ex2VxExact_eq_zero {x : ℝ} (hcos : Real.cos x ≠ 0) :
    hjbResidual ex2F ex2G ex2Q ex2R ex2VxExact x = 0 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hjbResidual_def, ex2VxExact_apply, ex2F_apply, ex2G_apply, ex2Q_apply, ex2R_def,
    Real.tan_eq_sin_div_cos]
  field_simp [hcos]
  nlinarith [hsq]

theorem hjbResidual_ex2_eq_zero {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    hjbResidual ex2F ex2G ex2Q ex2R (hjbValueDeriv ex2F ex2G ex2Q ex2R) x = 0 :=
  hjbResidual_hjbValueDeriv_eq_zero ex2R_pos ex2F_zero ex2Q_zero deriv_ex2Q_zero
    analyticAt_ex2F_zero.differentiableAt analyticAt_ex2G_zero.differentiableAt
    analyticAt_ex2Q_zero.differentiableAt (ex2Q_nonneg x) (ex2G_ne_zero_of_mem_Ioo hx)

end Example2ClosedForm

section Example2Analytic

/-- Algebraic pole cancellation: `(2 r / g(x)^2) (f(x) + √2 f(x)) = (1 + √2) sin x cos x`
cancels the poles of `tan x` and `sec x` against `cos^2 x`. -/
theorem ex2_pole_cancellation {x : ℝ} (hcos : Real.cos x ≠ 0) :
    2 * ex2R * (ex2F x + Real.sqrt 2 * ex2F x) / ex2G x ^ 2 = ex2VxExact x := by
  rw [ex2R_def, ex2F_apply, ex2G_apply, ex2VxExact_apply, Real.tan_eq_sin_div_cos]
  field_simp [hcos]

/-- `ex2VxExact` is real-analytic everywhere on `ℝ`. -/
theorem analyticOnNhd_ex2VxExact : AnalyticOnNhd ℝ ex2VxExact Set.univ := by
  rw [ex2VxExact_def]
  exact (analyticOnNhd_const.mul Real.analyticOnNhd_sin).mul Real.analyticOnNhd_cos

/-- The complex value gradient `(1 + √2) sin z cos z` is entire (complex-analytic on `ℂ`). -/
theorem analyticOnNhd_ex2VxComplex :
    AnalyticOnNhd ℂ (fun z ↦ (1 + (Real.sqrt 2 : ℂ)) * Complex.sin z * Complex.cos z) Set.univ :=
  (analyticOnNhd_const.mul Complex.analyticOnNhd_sin).mul Complex.analyticOnNhd_cos

theorem analyticOnNhd_ex2VxComplex' : AnalyticOnNhd ℂ ex2VxComplex Set.univ := by
  rw [ex2VxComplex_def]
  exact analyticOnNhd_ex2VxComplex

theorem ex2VxComplex_ofReal (x : ℝ) : ex2VxComplex (x : ℂ) = (ex2VxExact x : ℂ) := by
  rw [ex2VxComplex_apply, ex2VxExact_apply]
  push_cast
  rfl

/-- Local equality between `hjbValueDeriv ex2F ex2G ex2Q ex2R` and the entire analytic function
`ex2VxExact` on `(-π / 2, π / 2)` and in a neighborhood of `0`. -/
theorem hjbValueDeriv_ex2_eqOn_Ioo :
    Set.EqOn (hjbValueDeriv ex2F ex2G ex2Q ex2R) ex2VxExact
      (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
  fun _ hx ↦ hjbValueDeriv_ex2_eq hx

theorem hjbValueDeriv_ex2_eventuallyEq :
    hjbValueDeriv ex2F ex2G ex2Q ex2R =ᶠ[𝓝 0] ex2VxExact := by
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 Real.pi_div_two_pos) Real.pi_div_two_pos]
    with x hx
  exact hjbValueDeriv_ex2_eq hx

/-- Formal multilinear Maclaurin series of `ex2VxExact` at `0`, with coefficients
`(-1)^n (1 + √2) 2^(2n) / (2n + 1)!` at odd degree `2n + 1` and `0` at even degrees. -/
noncomputable def ex2VxFPS : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ fun k ↦
    if Odd k then (-1 : ℝ) ^ (k / 2) * (1 + Real.sqrt 2) * 2 ^ (k - 1) / (k.factorial : ℝ) else 0

theorem ex2VxFPS_def :
    ex2VxFPS = FormalMultilinearSeries.ofScalars ℝ fun k ↦
      if Odd k then (-1 : ℝ) ^ (k / 2) * (1 + Real.sqrt 2) * 2 ^ (k - 1) / (k.factorial : ℝ)
      else 0 := (rfl)

@[simp]
theorem ex2VxFPS_coeff (k : ℕ) :
    ex2VxFPS.coeff k =
      if Odd k then (-1 : ℝ) ^ (k / 2) * (1 + Real.sqrt 2) * 2 ^ (k - 1) / (k.factorial : ℝ)
      else 0 := by
  rw [ex2VxFPS_def, FormalMultilinearSeries.coeff_ofScalars]

/-- `ex2VxFPS` has infinite radius of convergence (`⊤`). -/
theorem ex2VxFPS_radius : ex2VxFPS.radius = ⊤ := by
  refine eq_top_iff.2 (ENNReal.le_of_forall_nnreal_lt fun r _ ↦ ?_)
  refine (FormalMultilinearSeries.le_radius_of_summable_norm _ ?_).trans_eq' rfl
  have hmaj : Summable fun k : ℕ ↦ (1 + Real.sqrt 2) * ((2 * (r : ℝ)) ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (2 * (r : ℝ))).mul_left (1 + Real.sqrt 2)
  refine hmaj.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
  rw [ex2VxFPS_def, FormalMultilinearSeries.ofScalars_norm]
  have hs2 : 0 ≤ 1 + Real.sqrt 2 := by positivity
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
  split_ifs with hk
  · have h2le : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
    have hnorm :
        ‖(-1 : ℝ) ^ (k / 2) * (1 + Real.sqrt 2) * 2 ^ (k - 1) / (k.factorial : ℝ)‖ =
          (1 + Real.sqrt 2) * 2 ^ (k - 1) / (k.factorial : ℝ) := by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg hs2, abs_of_nonneg (by positivity), abs_of_pos hfac]
    rw [hnorm, mul_pow]
    calc
      (1 + Real.sqrt 2) * 2 ^ (k - 1) / (k.factorial : ℝ) * (r : ℝ) ^ k
          = (1 + Real.sqrt 2) * (2 ^ (k - 1) * (r : ℝ) ^ k / (k.factorial : ℝ)) := by ring
      _ ≤ (1 + Real.sqrt 2) * ((2 : ℝ) ^ k * (r : ℝ) ^ k / (k.factorial : ℝ)) := by
          gcongr
  · rw [norm_zero, zero_mul]
    exact mul_nonneg hs2 (div_nonneg (pow_nonneg (by positivity) k) hfac.le)

/-- `ex2VxExact` admits `ex2VxFPS` as a globally convergent Maclaurin power series on `ℝ`
(radius `⊤`). -/
theorem hasFPowerSeriesOnBall_ex2VxExact : HasFPowerSeriesOnBall ex2VxExact ex2VxFPS 0 ⊤ := by
  refine ⟨ex2VxFPS_radius.symm.le, by simp, fun {y} _ ↦ ?_⟩
  rw [zero_add]
  have heven : HasSum (fun m : ℕ ↦ ex2VxFPS (2 * m) fun _ ↦ y) 0 := by
    refine hasSum_zero.congr_fun fun m ↦ ?_
    rw [ex2VxFPS_def, FormalMultilinearSeries.ofScalars_apply_eq,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.2 (even_two_mul m)),
      zero_smul]
  have hodd : HasSum (fun m : ℕ ↦ ex2VxFPS (2 * m + 1) fun _ ↦ y) (ex2VxExact y) := by
    have hsin : HasSum
        (fun m : ℕ ↦ (1 + Real.sqrt 2) / 2 * ((-1) ^ m * (2 * y) ^ (2 * m + 1) /
          ((2 * m + 1).factorial : ℝ)))
        ((1 + Real.sqrt 2) / 2 * Real.sin (2 * y)) :=
      (Real.hasSum_sin (2 * y)).mul_left ((1 + Real.sqrt 2) / 2)
    have hval : (1 + Real.sqrt 2) / 2 * Real.sin (2 * y) = ex2VxExact y := by
      rw [Real.sin_two_mul, ex2VxExact_apply]; ring
    rw [hval] at hsin
    refine hsin.congr_fun fun m ↦ ?_
    rw [ex2VxFPS_def, FormalMultilinearSeries.ofScalars_apply_eq,
      ite_eq_left_iff.mpr fun h ↦ absurd (odd_two_mul_add_one m) h,
      show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 - 1 = 2 * m by omega,
      smul_eq_mul, mul_pow, pow_succ]
    ring
  have htot : HasSum (fun k : ℕ ↦ ex2VxFPS k fun _ ↦ y) (0 + ex2VxExact y) :=
    HasSum.even_add_odd (f := fun k : ℕ ↦ ex2VxFPS k fun _ ↦ y) heven hodd
  rwa [zero_add] at htot

theorem hjbCoeff_ex2_eq_fps (k : ℕ) :
    hjbCoeff ex2F ex2G ex2Q ex2R k = ex2VxFPS.coeff k := by
  rw [hjbCoeff_def, taylorCoeff_congr hjbValueDeriv_ex2_eventuallyEq,
    taylorCoeff_eq_of_hasFPowerSeriesAt hasFPowerSeriesOnBall_ex2VxExact.hasFPowerSeriesAt k]

/-- Global Maclaurin expansion `ex2VxExact x = ∑ v_k x^k` for all `x : ℝ`, and local equality with
`hjbValueDeriv` on `(-π / 2, π / 2)`. -/
theorem hasSum_hjbCoeff_ex2 (x : ℝ) :
    HasSum (fun k : ℕ ↦ hjbCoeff ex2F ex2G ex2Q ex2R k * x ^ k) (ex2VxExact x) := by
  have hs := hasFPowerSeriesOnBall_hasSum_taylorCoeff hasFPowerSeriesOnBall_ex2VxExact
    (by simp : ‖x‖ₑ < ⊤)
  refine hs.congr_fun fun k ↦ ?_
  rw [taylorCoeff_eq_of_hasFPowerSeriesAt hasFPowerSeriesOnBall_ex2VxExact.hasFPowerSeriesAt k,
    hjbCoeff_ex2_eq_fps]

theorem ex2_hasSum_hjbCoeff_Ioo {x : ℝ}
    (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasSum (fun k : ℕ ↦ hjbCoeff ex2F ex2G ex2Q ex2R k * x ^ k)
      (hjbValueDeriv ex2F ex2G ex2Q ex2R x) := by
  rw [hjbValueDeriv_ex2_eq hx]
  exact hasSum_hjbCoeff_ex2 x

/-- Cauchy decay bound `|v_k| ≤ M ρ^{-k}` holds for every positive radius `ρ > 0`. -/
theorem ex2_cauchy_bound {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, |hjbCoeff ex2F ex2G ex2Q ex2R k| ≤ M * ρ ^ (-(k : ℤ)) := by
  obtain ⟨M, hM0, hM⟩ := cauchy_bound_of_hasFPowerSeriesOnBall hasFPowerSeriesOnBall_ex2VxExact
    hρ ENNReal.ofReal_lt_top
  refine ⟨M, hM0, fun k ↦ ?_⟩
  rw [hjbCoeff_def, taylorCoeff_congr hjbValueDeriv_ex2_eventuallyEq]
  exact hM k

end Example2Analytic

section Example2ParityAndTruncation

theorem ex2F_neg (x : ℝ) : ex2F (-x) = -ex2F x := by
  rw [ex2F_apply, ex2F_apply, Real.tan_neg]

theorem ex2G_neg (x : ℝ) : ex2G (-x) = ex2G x := by
  rw [ex2G_apply, ex2G_apply, Real.cos_neg]

theorem ex2Q_neg (x : ℝ) : ex2Q (-x) = ex2Q x := by
  rw [ex2Q_apply, ex2Q_apply, Real.sin_neg, neg_sq]

theorem ex2V_neg (x : ℝ) : ex2V (-x) = ex2V x := by
  rw [ex2V_apply, ex2V_apply, Real.sin_neg, neg_sq]

theorem ex2VxExact_neg (x : ℝ) : ex2VxExact (-x) = -ex2VxExact x := by
  rw [ex2VxExact_apply, ex2VxExact_apply, Real.sin_neg, Real.cos_neg]; ring

theorem ex2UStarExact_neg (x : ℝ) : ex2UStarExact (-x) = -ex2UStarExact x := by
  rw [ex2UStarExact_apply, ex2UStarExact_apply, Real.sin_neg]; ring

theorem hjbValueDeriv_ex2_neg {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    hjbValueDeriv ex2F ex2G ex2Q ex2R (-x) = -hjbValueDeriv ex2F ex2G ex2Q ex2R x := by
  have hxneg : -x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [hjbValueDeriv_ex2_eq hxneg, hjbValueDeriv_ex2_eq hx, ex2VxExact_neg]

/-- By odd parity of `V_x`, all even Maclaurin coefficients `v_{2k}` vanish. -/
theorem hjbCoeff_ex2_even (k : ℕ) : hjbCoeff ex2F ex2G ex2Q ex2R (2 * k) = 0 := by
  have hcongr := taylorCoeff_congr hjbValueDeriv_ex2_eventuallyEq (2 * k)
  have hneg := taylorCoeff_comp_neg ex2VxExact (2 * k)
  have hfun : (fun x ↦ ex2VxExact (-x)) = fun x ↦ (-1 : ℝ) * ex2VxExact x := by
    ext x; rw [ex2VxExact_neg]; ring
  have hsm : taylorCoeff (fun x ↦ ex2VxExact (-x)) (2 * k) = -taylorCoeff ex2VxExact (2 * k) := by
    rw [hfun, taylorCoeff_smul (analyticOnNhd_ex2VxExact 0 (Set.mem_univ 0))]; ring
  have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  rw [hpow, one_mul, hsm] at hneg
  rw [hjbCoeff_def, hcongr]
  linarith

theorem hjbCoeff_ex2_odd (k : ℕ) :
    hjbCoeff ex2F ex2G ex2Q ex2R (2 * k + 1) =
      (-1 : ℝ) ^ k * (1 + Real.sqrt 2) * 2 ^ (2 * k) / ((2 * k + 1).factorial : ℝ) := by
  rw [hjbCoeff_ex2_eq_fps, ex2VxFPS_coeff,
    ite_eq_left_iff.mpr fun h ↦ absurd (odd_two_mul_add_one k) h,
    show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - 1 = 2 * k by omega]

/-- All odd-indexed Toeplitz coefficients `π_{2k+3}` (0-indexed `2k + 1`) vanish:
`π_m(P) = 0` for all odd `m ≥ 3`. -/
theorem carlemanPiSol_ex2_odd (k : ℕ) :
    carlemanPiSol ex2F ex2G ex2Q ex2R (2 * k + 1) = 0 := by
  have hthm := (thm_HJBcoefficient ex2R_pos ex2F_zero ex2Q_zero deriv_ex2Q_zero
    taylorCoeff_ex2Q_two_pos taylorCoeff_ex2G_zero_ne analyticAt_ex2F_zero
    analyticAt_ex2G_zero analyticAt_ex2Q_zero).2.2.2.2.2 (2 * k + 1)
  have heven := hjbCoeff_ex2_even (k + 1)
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega] at heven
  linarith

theorem taylorCoeff_ex2G_odd (k : ℕ) : taylorCoeff ex2G (2 * k + 1) = 0 := by
  have hneg := taylorCoeff_comp_neg ex2G (2 * k + 1)
  have hfun : (fun x ↦ ex2G (-x)) = ex2G := funext ex2G_neg
  have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hfun, hpow] at hneg
  linarith

/-- Odd-indexed entries `(Π g)_{2k+1}` of the lifted feedback vector vanish because `π` is
supported on even 0-indices and `g` is even. -/
theorem liftedControlVec_ex2_odd (k : ℕ) :
    liftedControlVec (carlemanPiSol ex2F ex2G ex2Q ex2R) ex2G (2 * k + 1) = 0 := by
  rw [liftedControlVec_def, matrixTransform_carlemanPi_eq_sum_range]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [carlemanG_def]
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · have hjm : 2 * m ≤ 2 * k + 1 := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    have hdiff : 2 * k + 1 - 2 * m = 2 * (k - m) + 1 := by omega
    rw [hdiff, taylorCoeff_ex2G_odd (k - m), mul_zero]
  · rw [carlemanPiSol_ex2_odd m, zero_mul]

/-- Even finite-section value-gradient truncations equal the preceding odd ones:
`U_{2k+2}(x) = U_{2k+1}(x)`. -/
theorem liftedUFin_ex2_even_eq_odd (k : ℕ) (x : ℝ) :
    liftedUFin (2 * k + 2) (carlemanPiSol ex2F ex2G ex2Q ex2R) x =
      liftedUFin (2 * k + 1) (carlemanPiSol ex2F ex2G ex2Q ex2R) x := by
  rw [liftedUFin_eq_sum, liftedUFin_eq_sum, Finset.sum_range_succ, carlemanPiSol_ex2_odd k]
  simp

theorem liftedUFin_ex2_two_mul_eq {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    liftedUFin (2 * k) (carlemanPiSol ex2F ex2G ex2Q ex2R) x =
      liftedUFin (2 * k - 1) (carlemanPiSol ex2F ex2G ex2Q ex2R) x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [show 2 * (j + 1) = 2 * j + 2 by omega, show 2 * j + 2 - 1 = 2 * j + 1 by omega]
  exact liftedUFin_ex2_even_eq_odd j x

/-- Even finite-section feedback truncations equal the preceding odd ones:
`u_{2k+2}(x) = u_{2k+1}(x)`. -/
theorem liftedFeedbackFin_ex2_even_eq_odd (k : ℕ) (x : ℝ) :
    liftedFeedbackFin (2 * k + 2) (carlemanPiSol ex2F ex2G ex2Q ex2R) ex2G ex2R x =
      liftedFeedbackFin (2 * k + 1) (carlemanPiSol ex2F ex2G ex2Q ex2R) ex2G ex2R x := by
  rw [liftedFeedbackFin_eq_sum, liftedFeedbackFin_eq_sum, Finset.sum_range_succ,
    liftedControlVec_ex2_odd k]
  simp

theorem liftedFeedbackFin_ex2_two_mul_eq {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    liftedFeedbackFin (2 * k) (carlemanPiSol ex2F ex2G ex2Q ex2R) ex2G ex2R x =
      liftedFeedbackFin (2 * k - 1) (carlemanPiSol ex2F ex2G ex2Q ex2R) ex2G ex2R x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [show 2 * (j + 1) = 2 * j + 2 by omega, show 2 * j + 2 - 1 = 2 * j + 1 by omega]
  exact liftedFeedbackFin_ex2_even_eq_odd j x

/-- Global convergence of the finite-section value gradient `U_N(x) → ex2VxExact x` for all
`x : ℝ`, and hence `U_N(x) → hjbValueDeriv ex2F ex2G ex2Q ex2R x` on `(-π / 2, π / 2)`. -/
theorem tendsto_liftedUFin_ex2 (x : ℝ) :
    Tendsto (fun N : ℕ ↦ liftedUFin N (carlemanPiSol ex2F ex2G ex2Q ex2R) x)
      atTop (𝓝 (ex2VxExact x)) := by
  have ht : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, hjbCoeff ex2F ex2G ex2Q ex2R k * x ^ k)
      atTop (𝓝 (ex2VxExact x)) :=
    (hasSum_hjbCoeff_ex2 x).tendsto_sum_nat
  have hshift : Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), hjbCoeff ex2F ex2G ex2Q ex2R k * x ^ k)
      atTop (𝓝 (ex2VxExact x)) :=
    ht.comp (tendsto_add_atTop_nat 1)
  refine hshift.congr fun N ↦ ?_
  rw [Finset.sum_range_succ', hjbCoeff_zero ex2R ex2F_zero, zero_mul, add_zero,
    liftedUFin_carlemanPiSol_eq_taylor ex2R_pos ex2F_zero ex2Q_zero deriv_ex2Q_zero
      taylorCoeff_ex2Q_two_pos taylorCoeff_ex2G_zero_ne analyticAt_ex2F_zero
      analyticAt_ex2G_zero analyticAt_ex2Q_zero]

theorem tendsto_liftedUFin_ex2_Ioo {x : ℝ}
    (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Tendsto (fun N : ℕ ↦ liftedUFin N (carlemanPiSol ex2F ex2G ex2Q ex2R) x)
      atTop (𝓝 (hjbValueDeriv ex2F ex2G ex2Q ex2R x)) := by
  rw [hjbValueDeriv_ex2_eq hx]
  exact tendsto_liftedUFin_ex2 x

end Example2ParityAndTruncation

end Papers.arxiv_2610_04873
