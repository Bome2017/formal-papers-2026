module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Ping Tang, Guan-Ju Peng, "Characterizing
   Client-Independent Stationary Bias for SCAFFOLD and FedAvg in Federated Learning",
   arXiv:2608.26765 (v1), https://arxiv.org/abs/2608.26765v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_26765.Setting

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Log-Cosh Objective, Bounded Noise Laws, and Numerical-Study Coefficients

This module constructs concrete non-degenerate instances of `SmoothObjective` and `BoundedNoiseLaw`
witnessing the joint satisfiability of the assumptions in `arXiv:2608.26765v1`, together with the
closed-form stationary-bias coefficients, normalized residual statistic, asymmetric-skewness check,
and quadratic/deterministic negative controls from Section 7 and Appendix J.

## Main declarations

* `logCoshGrad`, `logCoshFun`, `logCoshObjective`: strongly convex nonquadratic $C^5$ objective
  with $f'(x) = x + \frac{1}{2}\log\cosh(x)$, curvature $a = 1$, third derivative $\tau = 1/2$,
  fourth derivative $\kappa = 0$, and global derivative bounds $\mu = 1/2$, $L = 3/2$,
  $K_3 = 1/2$, $K_4 = 1$, $K_5 = 3$.
* `quadraticObjective`: quadratic negative-control objective $f(x) = \frac{1}{2} x^2$ with
  $a = 1$ and $\tau = 0$.
* `rademacherNoise`, `asymmetricNoise`, `zeroNoise`: symmetric Rademacher noise ($\sigma = 1$),
  mean-zero bounded asymmetric two-point noise ($\sigma = \sqrt{1/2}$ and nonzero third moment
  $\mathbb{E}[\varepsilon^3] = 1/4$), and deterministic zero noise ($\sigma = 0$).
* `B20SCAF_logCosh_rademacher`, `B20SCAF_logCosh_rademacher_two`,
  `B20SCAF_logCosh_rademacher_four`, `B20SCAF_logCosh_rademacher_ne_zero`,
  `B20SCAF_logCosh_asymmetric_ne_zero`, `B20SCAF_quadratic_eq_zero`,
  `B20SCAF_zeroNoise_eq_zero`, `simNormalizedStat`, `simNormalizedStat_sub_B20SCAF_le`:
  closed-form Section 7 stationary-bias predictions and negative controls.

## Source correspondence

* `sections/07_numerical_study.tex`: log-cosh simulation objective,
  predicted client-independent coefficient $B_{20}(H) = -\frac{(H-1)(5H-1)}{24 H}$ and values at
  $H = 2, 4$, and normalized residual statistic $C_{\gamma, N, H}$.
* `appendix/A_scope_and_inputs.tex`: Assumption `\label{ass:noise}` admitting centered bounded
  laws with $\mathbb{E}[\varepsilon^3] \ne 0$.
* `appendix/J_numerical_details.tex`: deterministic ($\sigma = 0$), quadratic ($\tau = 0$), and
  $H = 1$ negative controls.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_26765

attribute [local instance] BoundedNoiseLaw.isProb
section LogCoshObjective

/-- Gradient $f'(x) = x + \frac{1}{2}\log\cosh(x)$ of the nonquadratic strongly convex simulation
objective. -/
def logCoshGrad (x : ℝ) : ℝ :=
  x + (1 / 2 : ℝ) * Real.log (Real.cosh x)

theorem logCoshGrad_def :
    logCoshGrad = fun x : ℝ ↦ x + (1 / 2 : ℝ) * Real.log (Real.cosh x) := by
  rfl

@[simp]
theorem logCoshGrad_apply (x : ℝ) :
    logCoshGrad x = x + (1 / 2 : ℝ) * Real.log (Real.cosh x) := by
  rfl

/-- Nonquadratic strongly convex scalar objective
$f(x) = \int_0^x \bigl(t + \frac{1}{2}\log\cosh(t)\bigr)\,dt$ vanishing at $x^\star = 0$. -/
def logCoshFun (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, logCoshGrad t

theorem logCoshFun_def :
    logCoshFun = fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, logCoshGrad t := by
  rfl

theorem logCoshFun_apply (x : ℝ) :
    logCoshFun x = ∫ t in (0 : ℝ)..x, logCoshGrad t := by
  rfl

@[simp]
theorem logCoshFun_zero : logCoshFun 0 = 0 := by
  simp [logCoshFun]

private lemma abs_sinh_le_cosh (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  have hsq : |Real.sinh x| ^ 2 ≤ Real.cosh x ^ 2 := by
    rw [sq_abs, Real.cosh_sq']
    linarith
  nlinarith [abs_nonneg (Real.sinh x), Real.cosh_pos x]

private lemma contDiff_logCoshGrad (n : WithTop ℕ∞) : ContDiff ℝ n logCoshGrad := by
  have hlog : ContDiff ℝ n (fun x : ℝ ↦ Real.log (Real.cosh x)) :=
    Real.contDiff_cosh.log fun x ↦ (Real.cosh_pos x).ne'
  exact contDiff_id.add (contDiff_const.mul hlog)

private lemma hasDerivAt_logCoshFun (x : ℝ) :
    HasDerivAt logCoshFun (logCoshGrad x) x := by
  have hcont : Continuous logCoshGrad := (contDiff_logCoshGrad 1).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt

/-- Fundamental-theorem-of-calculus identity $f' = \mathrm{logCoshGrad}$ for `logCoshFun`. -/
theorem deriv_logCoshFun_eq : deriv logCoshFun = logCoshGrad := by
  ext x
  exact (hasDerivAt_logCoshFun x).deriv

@[simp]
theorem deriv_logCoshFun (x : ℝ) : deriv logCoshFun x = logCoshGrad x :=
  congr_fun deriv_logCoshFun_eq x

/-- Stationarity $f'(0) = 0$ of `logCoshFun` at the origin. -/
theorem deriv_logCoshFun_zero : deriv logCoshFun 0 = 0 := by
  rw [deriv_logCoshFun, logCoshGrad_apply, Real.cosh_zero, Real.log_one]
  ring

/-- Five-times continuous differentiability $f \in C^5(\mathbb{R})$ of `logCoshFun`. -/
theorem contDiff_logCoshFun : ContDiff ℝ 5 logCoshFun := by
  have hdiff : Differentiable ℝ logCoshFun := fun x ↦ (hasDerivAt_logCoshFun x).differentiableAt
  have hsucc : ContDiff ℝ ((4 : WithTop ℕ∞) + 1) logCoshFun := by
    refine contDiff_succ_iff_deriv.mpr ⟨hdiff, ?_, ?_⟩
    · intro hω
      exact absurd hω (by simp)
    · rw [deriv_logCoshFun_eq]
      exact contDiff_logCoshGrad 4
  exact hsucc

private lemma hasDerivAt_logCoshGrad (x : ℝ) :
    HasDerivAt logCoshGrad (1 + (1 / 2 : ℝ) * (Real.sinh x / Real.cosh x)) x := by
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (Real.cosh y)) (Real.sinh x / Real.cosh x) x :=
    (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
  exact (hasDerivAt_id x).add (hlog.const_mul (1 / 2 : ℝ))

/-- Second derivative $f''(x) = 1 + \frac{1}{2}\frac{\sinh x}{\cosh x}$ of `logCoshFun`. -/
theorem iteratedDeriv_two_logCoshFun (x : ℝ) :
    iteratedDeriv 2 logCoshFun x = 1 + (1 / 2 : ℝ) * (Real.sinh x / Real.cosh x) := by
  rw [congr_fun (iteratedDeriv_succ (n := 1) (f := logCoshFun)) x, iteratedDeriv_one,
    deriv_logCoshFun_eq]
  exact (hasDerivAt_logCoshGrad x).deriv

@[simp]
theorem iteratedDeriv_two_logCoshFun_zero : iteratedDeriv 2 logCoshFun 0 = 1 := by
  rw [iteratedDeriv_two_logCoshFun, Real.sinh_zero, Real.cosh_zero]
  norm_num

/-- Global strong-convexity lower bound $\frac{1}{2} \le f''(x)$ for `logCoshFun`. -/
theorem iteratedDeriv_two_logCoshFun_ge (x : ℝ) :
    (1 / 2 : ℝ) ≤ iteratedDeriv 2 logCoshFun x := by
  rw [iteratedDeriv_two_logCoshFun]
  have hcosh : 0 < Real.cosh x := Real.cosh_pos x
  have hlow : -Real.cosh x ≤ Real.sinh x := (abs_le.mp (abs_sinh_le_cosh x)).1
  have hdiv : (-1 : ℝ) ≤ Real.sinh x / Real.cosh x := by
    rw [le_div_iff₀ hcosh]
    linarith
  linarith

/-- Global smoothness upper bound $f''(x) \le \frac{3}{2}$ for `logCoshFun`. -/
theorem iteratedDeriv_two_logCoshFun_le (x : ℝ) :
    iteratedDeriv 2 logCoshFun x ≤ 3 / 2 := by
  rw [iteratedDeriv_two_logCoshFun]
  have hcosh : 0 < Real.cosh x := Real.cosh_pos x
  have hhigh : Real.sinh x ≤ Real.cosh x := (abs_le.mp (abs_sinh_le_cosh x)).2
  have hdiv : Real.sinh x / Real.cosh x ≤ 1 := (div_le_one hcosh).mpr hhigh
  linarith

private lemma hasDerivAt_second_logCoshFun (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 1 + (1 / 2 : ℝ) * (Real.sinh y / Real.cosh y))
      (1 / (2 * Real.cosh x ^ 2)) x := by
  have hcosh0 : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have htanh : HasDerivAt (fun y : ℝ ↦ Real.sinh y / Real.cosh y)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh0
  have hmul := (htanh.const_mul (1 / 2 : ℝ)).const_add 1
  convert hmul using 1
  have hsq : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    simpa only [sq] using Real.cosh_sq_sub_sinh_sq x
  rw [hsq]
  field_simp [hcosh0]

/-- Third derivative $f'''(x) = \frac{1}{2 \cosh^2(x)}$ of `logCoshFun`. -/
theorem iteratedDeriv_three_logCoshFun (x : ℝ) :
    iteratedDeriv 3 logCoshFun x = 1 / (2 * Real.cosh x ^ 2) := by
  have h2 : iteratedDeriv 2 logCoshFun =
      fun y : ℝ ↦ 1 + (1 / 2 : ℝ) * (Real.sinh y / Real.cosh y) :=
    funext iteratedDeriv_two_logCoshFun
  rw [congr_fun (iteratedDeriv_succ (n := 2) (f := logCoshFun)) x, h2]
  exact (hasDerivAt_second_logCoshFun x).deriv

@[simp]
theorem iteratedDeriv_three_logCoshFun_zero :
    iteratedDeriv 3 logCoshFun 0 = 1 / 2 := by
  rw [iteratedDeriv_three_logCoshFun, Real.cosh_zero]
  norm_num

/-- Uniform third-derivative bound $|f'''(x)| \le \frac{1}{2}$ for `logCoshFun`. -/
theorem abs_iteratedDeriv_three_logCoshFun_le (x : ℝ) :
    |iteratedDeriv 3 logCoshFun x| ≤ 1 / 2 := by
  rw [iteratedDeriv_three_logCoshFun]
  have hc1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hden : 2 ≤ 2 * Real.cosh x ^ 2 := by nlinarith
  have hpos : 0 < 1 / (2 * Real.cosh x ^ 2) := by positivity
  rw [abs_of_pos hpos]
  exact one_div_le_one_div_of_le (by norm_num) hden

private lemma hasDerivAt_third_logCoshFun (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 1 / (2 * Real.cosh y ^ 2))
      (-Real.sinh x / Real.cosh x ^ 3) x := by
  have hcosh0 : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hpow : HasDerivAt (fun y : ℝ ↦ Real.cosh y ^ 2)
      (2 * Real.cosh x ^ (2 - 1) * Real.sinh x) x :=
    (Real.hasDerivAt_cosh x).pow 2
  have hden : HasDerivAt (fun y : ℝ ↦ 2 * Real.cosh y ^ 2)
      (2 * (2 * Real.cosh x ^ (2 - 1) * Real.sinh x)) x :=
    hpow.const_mul 2
  have hdiv := (hasDerivAt_const x (1 : ℝ)).div hden (by positivity)
  convert hdiv using 1
  field_simp [hcosh0]
  ring

/-- Fourth derivative $f''''(x) = -\frac{\sinh x}{\cosh^3(x)}$ of `logCoshFun`. -/
theorem iteratedDeriv_four_logCoshFun (x : ℝ) :
    iteratedDeriv 4 logCoshFun x = -Real.sinh x / Real.cosh x ^ 3 := by
  have h3 : iteratedDeriv 3 logCoshFun = fun y : ℝ ↦ 1 / (2 * Real.cosh y ^ 2) :=
    funext iteratedDeriv_three_logCoshFun
  rw [congr_fun (iteratedDeriv_succ (n := 3) (f := logCoshFun)) x, h3]
  exact (hasDerivAt_third_logCoshFun x).deriv

@[simp]
theorem iteratedDeriv_four_logCoshFun_zero :
    iteratedDeriv 4 logCoshFun 0 = 0 := by
  rw [iteratedDeriv_four_logCoshFun, Real.sinh_zero]
  simp

/-- Uniform fourth-derivative bound $|f''''(x)| \le 1$ for `logCoshFun`. -/
theorem abs_iteratedDeriv_four_logCoshFun_le (x : ℝ) :
    |iteratedDeriv 4 logCoshFun x| ≤ 1 := by
  rw [iteratedDeriv_four_logCoshFun, abs_div, abs_neg]
  have hcosh : 0 < Real.cosh x := Real.cosh_pos x
  have hc1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  rw [abs_of_pos (pow_pos hcosh 3), div_le_one (pow_pos hcosh 3)]
  have hc_sq : 1 ≤ Real.cosh x ^ 2 := by nlinarith
  have hc_cube : Real.cosh x ≤ Real.cosh x ^ 3 := by nlinarith
  exact (abs_sinh_le_cosh x).trans hc_cube

private lemma hasDerivAt_fourth_logCoshFun (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -Real.sinh y / Real.cosh y ^ 3)
      ((3 * Real.sinh x ^ 2 - Real.cosh x ^ 2) / Real.cosh x ^ 4) x := by
  have hcosh0 : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hnum : HasDerivAt (fun y : ℝ ↦ -Real.sinh y) (-Real.cosh x) x :=
    (Real.hasDerivAt_sinh x).neg
  have hden : HasDerivAt (fun y : ℝ ↦ Real.cosh y ^ 3)
      (3 * Real.cosh x ^ (3 - 1) * Real.sinh x) x :=
    (Real.hasDerivAt_cosh x).pow 3
  have hdiv := hnum.div hden (pow_ne_zero 3 hcosh0)
  convert hdiv using 1
  field_simp [hcosh0]
  ring

/-- Fifth derivative $f^{(5)}(x) = \frac{3 \sinh^2(x) - \cosh^2(x)}{\cosh^4(x)}$ of `logCoshFun`. -/
theorem iteratedDeriv_five_logCoshFun (x : ℝ) :
    iteratedDeriv 5 logCoshFun x =
      (3 * Real.sinh x ^ 2 - Real.cosh x ^ 2) / Real.cosh x ^ 4 := by
  have h4 : iteratedDeriv 4 logCoshFun = fun y : ℝ ↦ -Real.sinh y / Real.cosh y ^ 3 :=
    funext iteratedDeriv_four_logCoshFun
  rw [congr_fun (iteratedDeriv_succ (n := 4) (f := logCoshFun)) x, h4]
  exact (hasDerivAt_fourth_logCoshFun x).deriv

/-- Uniform fifth-derivative bound $|f^{(5)}(x)| \le 3$ for `logCoshFun`. -/
theorem abs_iteratedDeriv_five_logCoshFun_le (x : ℝ) :
    |iteratedDeriv 5 logCoshFun x| ≤ 3 := by
  rw [iteratedDeriv_five_logCoshFun, abs_div]
  have hcosh : 0 < Real.cosh x := Real.cosh_pos x
  have hc1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hc2 : 1 ≤ Real.cosh x ^ 2 := by nlinarith
  have hc2_le_c4 : Real.cosh x ^ 2 ≤ Real.cosh x ^ 4 := by nlinarith
  have hsinh_sq : Real.sinh x ^ 2 ≤ Real.cosh x ^ 2 := by
    rw [Real.cosh_sq']
    linarith
  rw [abs_of_pos (pow_pos hcosh 4), div_le_iff₀ (pow_pos hcosh 4)]
  refine abs_le.mpr ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (Real.sinh x)]
  · nlinarith

/-- Concrete nonquadratic strongly convex $C^5$ simulation objective with
$f'(x) = x + \frac{1}{2}\log\cosh(x)$, $\mu = \frac{1}{2}$, $L = \frac{3}{2}$,
$K_3 = \frac{1}{2}$, $K_4 = 1$, and $K_5 = 3$. -/
def logCoshObjective : SmoothObjective where
  f := logCoshFun
  μ := 1 / 2
  L := 3 / 2
  K₃ := 1 / 2
  K₄ := 1
  K₅ := 3
  μ_pos := by norm_num
  μ_le_L := by norm_num
  K₃_nonneg := by norm_num
  K₄_nonneg := by norm_num
  K₅_nonneg := by norm_num
  contDiff := contDiff_logCoshFun
  deriv_zero := deriv_logCoshFun_zero
  second_deriv_ge := iteratedDeriv_two_logCoshFun_ge
  second_deriv_le := iteratedDeriv_two_logCoshFun_le
  third_deriv_abs_le := abs_iteratedDeriv_three_logCoshFun_le
  fourth_deriv_abs_le := abs_iteratedDeriv_four_logCoshFun_le
  fifth_deriv_abs_le := abs_iteratedDeriv_five_logCoshFun_le

@[simp] theorem logCoshObjective_f : logCoshObjective.f = logCoshFun := by rfl
@[simp] theorem logCoshObjective_μ : logCoshObjective.μ = 1 / 2 := by rfl
@[simp] theorem logCoshObjective_L : logCoshObjective.L = 3 / 2 := by rfl
@[simp] theorem logCoshObjective_K₃ : logCoshObjective.K₃ = 1 / 2 := by rfl
@[simp] theorem logCoshObjective_K₄ : logCoshObjective.K₄ = 1 := by rfl
@[simp] theorem logCoshObjective_K₅ : logCoshObjective.K₅ = 3 := by rfl

@[simp]
theorem logCoshObjective_a : logCoshObjective.a = 1 := by
  rw [SmoothObjective.a_def, logCoshObjective_f, iteratedDeriv_two_logCoshFun_zero]

@[simp]
theorem logCoshObjective_τ : logCoshObjective.τ = 1 / 2 := by
  rw [SmoothObjective.τ_def, logCoshObjective_f, iteratedDeriv_three_logCoshFun_zero]

@[simp]
theorem logCoshObjective_κ : logCoshObjective.κ = 0 := by
  rw [SmoothObjective.κ_def, logCoshObjective_f, iteratedDeriv_four_logCoshFun_zero]

end LogCoshObjective

section QuadraticObjective

private lemma deriv_half_sq_eq : deriv (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) = fun x : ℝ ↦ x := by
  ext x
  have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2)
      ((1 / 2 : ℝ) * (2 * x ^ (2 - 1) * 1)) x :=
    ((hasDerivAt_id x).pow 2).const_mul (1 / 2 : ℝ)
  rw [hd.deriv]
  ring

private lemma iteratedDeriv_two_half_sq :
    iteratedDeriv 2 (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) = fun _ : ℝ ↦ 1 := by
  ext x
  rw [congr_fun (iteratedDeriv_succ (n := 1) (f := fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2)) x,
    iteratedDeriv_one, deriv_half_sq_eq]
  exact (hasDerivAt_id x).deriv

private lemma iteratedDeriv_three_half_sq :
    iteratedDeriv 3 (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) = fun _ : ℝ ↦ 0 := by
  ext x
  rw [congr_fun (iteratedDeriv_succ (n := 2) (f := fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2)) x,
    iteratedDeriv_two_half_sq, deriv_const]

private lemma iteratedDeriv_four_half_sq :
    iteratedDeriv 4 (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) = fun _ : ℝ ↦ 0 := by
  ext x
  rw [congr_fun (iteratedDeriv_succ (n := 3) (f := fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2)) x,
    iteratedDeriv_three_half_sq, deriv_const]

private lemma iteratedDeriv_five_half_sq :
    iteratedDeriv 5 (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) = fun _ : ℝ ↦ 0 := by
  ext x
  rw [congr_fun (iteratedDeriv_succ (n := 4) (f := fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2)) x,
    iteratedDeriv_four_half_sq, deriv_const]

/-- Quadratic negative-control objective $f(x) = \frac{1}{2} x^2$ with $\mu = L = a = 1$ and
vanishing higher derivatives $\tau = \kappa = 0$. -/
def quadraticObjective : SmoothObjective where
  f := fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2
  μ := 1
  L := 1
  K₃ := 0
  K₄ := 0
  K₅ := 0
  μ_pos := by norm_num
  μ_le_L := by norm_num
  K₃_nonneg := by norm_num
  K₄_nonneg := by norm_num
  K₅_nonneg := by norm_num
  contDiff := contDiff_const.mul (contDiff_id.pow 2)
  deriv_zero := by rw [deriv_half_sq_eq]
  second_deriv_ge y := by rw [congr_fun iteratedDeriv_two_half_sq y]
  second_deriv_le y := by rw [congr_fun iteratedDeriv_two_half_sq y]
  third_deriv_abs_le y := by rw [congr_fun iteratedDeriv_three_half_sq y, abs_zero]
  fourth_deriv_abs_le y := by rw [congr_fun iteratedDeriv_four_half_sq y, abs_zero]
  fifth_deriv_abs_le y := by rw [congr_fun iteratedDeriv_five_half_sq y, abs_zero]

@[simp] theorem quadraticObjective_f_apply (x : ℝ) :
    quadraticObjective.f x = (1 / 2 : ℝ) * x ^ 2 := by rfl

@[simp] theorem quadraticObjective_μ : quadraticObjective.μ = 1 := by rfl
@[simp] theorem quadraticObjective_L : quadraticObjective.L = 1 := by rfl

@[simp]
theorem quadraticObjective_a : quadraticObjective.a = 1 := by
  rw [SmoothObjective.a_def]
  exact congr_fun iteratedDeriv_two_half_sq 0

@[simp]
theorem quadraticObjective_τ : quadraticObjective.τ = 0 := by
  rw [SmoothObjective.τ_def]
  exact congr_fun iteratedDeriv_three_half_sq 0

@[simp]
theorem quadraticObjective_κ : quadraticObjective.κ = 0 := by
  rw [SmoothObjective.κ_def]
  exact congr_fun iteratedDeriv_four_half_sq 0

end QuadraticObjective

section ConcreteNoiseLaws

private lemma isProbabilityMeasure_twoPoint {c₁ c₂ : ℝ≥0∞} (hc : c₁ + c₂ = 1) (x₁ x₂ : ℝ) :
    IsProbabilityMeasure (c₁ • Measure.dirac x₁ + c₂ • Measure.dirac x₂) := by
  rw [isProbabilityMeasure_iff]
  simp [hc]

private lemma integral_twoPoint {c₁ c₂ : ℝ≥0∞} (hc₁ : c₁ ≠ ∞) (hc₂ : c₂ ≠ ∞)
    (x₁ x₂ : ℝ) (g : ℝ → ℝ) :
    ∫ z : ℝ, g z ∂(c₁ • Measure.dirac x₁ + c₂ • Measure.dirac x₂) =
      c₁.toReal * g x₁ + c₂.toReal * g x₂ := by
  have hi₁ : Integrable g (c₁ • Measure.dirac x₁) :=
    (integrable_dirac (by simp)).smul_measure hc₁
  have hi₂ : Integrable g (c₂ • Measure.dirac x₂) :=
    (integrable_dirac (by simp)).smul_measure hc₂
  rw [integral_add_measure hi₁ hi₂, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]

private lemma ae_abs_le_twoPoint (c₁ c₂ : ℝ≥0∞) {x₁ x₂ B : ℝ}
    (hx₁ : |x₁| ≤ B) (hx₂ : |x₂| ≤ B) :
    ∀ᵐ z ∂(c₁ • Measure.dirac x₁ + c₂ • Measure.dirac x₂), |z| ≤ B := by
  have hm : MeasurableSet {z : ℝ | |z| ≤ B} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  rw [ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_dirac_iff hm).mpr hx₁) c₁,
    Measure.ae_smul_measure ((ae_dirac_iff hm).mpr hx₂) c₂⟩

/-- Symmetric Rademacher noise law $\frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_{1}$ with unit
variance $\sigma^2 = 1$ and unit envelope $B_\varepsilon = 1$. -/
def rademacherNoise : BoundedNoiseLaw where
  law := (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  isProb := isProbabilityMeasure_twoPoint (by simpa [one_div] using ENNReal.add_halves 1) (-1) 1
  σ := 1
  Bε := 1
  σ_nonneg := by norm_num
  Bε_nonneg := by norm_num
  mean_zero := by
    rw [integral_twoPoint (by simp) (by simp) (-1) 1 (fun z : ℝ ↦ z)]
    simp
  second_moment := by
    rw [integral_twoPoint (by simp) (by simp) (-1) 1 (fun z : ℝ ↦ z ^ 2)]
    simp
    norm_num
  ae_bounded := ae_abs_le_twoPoint _ _ (by norm_num) (by norm_num)

@[simp]
theorem rademacherNoise_law :
    rademacherNoise.law =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
  rfl

@[simp] theorem rademacherNoise_σ : rademacherNoise.σ = 1 := by rfl
@[simp] theorem rademacherNoise_Bε : rademacherNoise.Bε = 1 := by rfl

private lemma two_thirds_ne_top : (2 / 3 : ℝ≥0∞) ≠ ∞ :=
  ENNReal.div_ne_top (by simp) (by norm_num)

private lemma one_third_ne_top : (1 / 3 : ℝ≥0∞) ≠ ∞ :=
  ENNReal.div_ne_top (by simp) (by norm_num)

private lemma two_thirds_add_one_third_ennreal :
    (2 / 3 : ℝ≥0∞) + (1 / 3 : ℝ≥0∞) = 1 := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, show (2 : ℝ≥0∞) + 1 = 3 by norm_num]
  exact ENNReal.mul_inv_cancel (by norm_num) (by simp)

private lemma toReal_two_thirds : (2 / 3 : ℝ≥0∞).toReal = 2 / 3 := by
  rw [ENNReal.toReal_div]
  norm_num

private lemma toReal_one_third : (1 / 3 : ℝ≥0∞).toReal = 1 / 3 := by
  rw [ENNReal.toReal_div]
  norm_num

/-- Centered bounded asymmetric two-point noise law
$\frac{2}{3}\delta_{-1/2} + \frac{1}{3}\delta_{1}$ with $\sigma = \sqrt{1/2}$,
$B_\varepsilon = 1$, and nonzero third moment $\mathbb{E}[\varepsilon^3] = \frac{1}{4}$. -/
def asymmetricNoise : BoundedNoiseLaw where
  law := (2 / 3 : ℝ≥0∞) • Measure.dirac (-1 / 2 : ℝ) + (1 / 3 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  isProb := isProbabilityMeasure_twoPoint two_thirds_add_one_third_ennreal (-1 / 2) 1
  σ := Real.sqrt (1 / 2)
  Bε := 1
  σ_nonneg := Real.sqrt_nonneg _
  Bε_nonneg := by norm_num
  mean_zero := by
    rw [integral_twoPoint two_thirds_ne_top one_third_ne_top (-1 / 2) 1 (fun z : ℝ ↦ z),
      toReal_two_thirds, toReal_one_third]
    norm_num
  second_moment := by
    rw [integral_twoPoint two_thirds_ne_top one_third_ne_top (-1 / 2) 1 (fun z : ℝ ↦ z ^ 2),
      toReal_two_thirds, toReal_one_third, Real.sq_sqrt (by norm_num)]
    norm_num
  ae_bounded := ae_abs_le_twoPoint _ _ (by norm_num) (by norm_num)

@[simp]
theorem asymmetricNoise_law :
    asymmetricNoise.law =
      (2 / 3 : ℝ≥0∞) • Measure.dirac (-1 / 2 : ℝ) + (1 / 3 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
  rfl

@[simp] theorem asymmetricNoise_σ : asymmetricNoise.σ = Real.sqrt (1 / 2) := by rfl
@[simp] theorem asymmetricNoise_Bε : asymmetricNoise.Bε = 1 := by rfl

/-- Exact third moment $\mathbb{E}[\varepsilon^3] = \frac{1}{4}$ of `asymmetricNoise`,
witnessing that `BoundedNoiseLaw` admits asymmetric centered bounded distributions. -/
theorem asymmetricNoise_third_moment :
    ∫ z : ℝ, z ^ 3 ∂asymmetricNoise.law = 1 / 4 := by
  rw [asymmetricNoise_law,
    integral_twoPoint two_thirds_ne_top one_third_ne_top (-1 / 2) 1 (fun z : ℝ ↦ z ^ 3),
    toReal_two_thirds, toReal_one_third]
  norm_num

/-- Nonvanishing skewness $\mathbb{E}[\varepsilon^3] \ne 0$ of `asymmetricNoise`. -/
theorem asymmetricNoise_skew_ne_zero :
    ∫ z : ℝ, z ^ 3 ∂asymmetricNoise.law ≠ 0 := by
  rw [asymmetricNoise_third_moment]
  norm_num

/-- Deterministic zero-noise law $\delta_0$ with $\sigma = 0$ and $B_\varepsilon = 0$. -/
def zeroNoise : BoundedNoiseLaw where
  law := Measure.dirac 0
  isProb := inferInstance
  σ := 0
  Bε := 0
  σ_nonneg := le_rfl
  Bε_nonneg := le_rfl
  mean_zero := by simp
  second_moment := by simp
  ae_bounded := by
    have hm : MeasurableSet {z : ℝ | |z| ≤ (0 : ℝ)} :=
      (isClosed_le continuous_abs continuous_const).measurableSet
    exact (ae_dirac_iff hm).mpr (by simp)

@[simp] theorem zeroNoise_law : zeroNoise.law = Measure.dirac 0 := by rfl
@[simp] theorem zeroNoise_σ : zeroNoise.σ = 0 := by rfl
@[simp] theorem zeroNoise_Bε : zeroNoise.Bε = 0 := by rfl

end ConcreteNoiseLaws

section NumericalPredictions

/-- Closed-form client-independent stationary-bias coefficient
$B_{20}^{\mathrm{SCAF}}(H) = -\frac{(H - 1)(5H - 1)}{24 H}$ for `logCoshObjective` under
`rademacherNoise`. -/
theorem B20SCAF_logCosh_rademacher (H : ℕ) :
    B20SCAF logCoshObjective rademacherNoise H =
      -(((H : ℝ) - 1) * (5 * (H : ℝ) - 1)) / (24 * (H : ℝ)) := by
  rw [B20SCAF_def, logCoshObjective_τ, logCoshObjective_a, rademacherNoise_σ, div_mul_div_comm]
  ring

/-- Predicted client-independent coefficient $B_{20}^{\mathrm{SCAF}}(2) = -\frac{3}{16} = -0.1875$
at $H = 2$ for `logCoshObjective` under `rademacherNoise`. -/
theorem B20SCAF_logCosh_rademacher_two :
    B20SCAF logCoshObjective rademacherNoise 2 = -3 / 16 := by
  rw [B20SCAF_logCosh_rademacher]
  norm_num

/-- Predicted client-independent coefficient $B_{20}^{\mathrm{SCAF}}(4) = -\frac{19}{32} = -0.59375$
at $H = 4$ for `logCoshObjective` under `rademacherNoise`. -/
theorem B20SCAF_logCosh_rademacher_four :
    B20SCAF logCoshObjective rademacherNoise 4 = -19 / 32 := by
  rw [B20SCAF_logCosh_rademacher]
  norm_num

/-- Nonvanishing of $B_{20}^{\mathrm{SCAF}}(H)$ for every $H \ge 2$ under `logCoshObjective` and
`rademacherNoise`. -/
theorem B20SCAF_logCosh_rademacher_ne_zero {H : ℕ} (hH : 2 ≤ H) :
    B20SCAF logCoshObjective rademacherNoise H ≠ 0 := by
  rw [B20SCAF_ne_zero_iff logCoshObjective rademacherNoise (by omega),
    logCoshObjective_τ, rademacherNoise_σ]
  have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
  linarith

/-- Nonvanishing of $B_{20}^{\mathrm{SCAF}}(H)$ for every $H \ge 2$ under `logCoshObjective` and
the skewed law `asymmetricNoise`. -/
theorem B20SCAF_logCosh_asymmetric_ne_zero {H : ℕ} (hH : 2 ≤ H) :
    B20SCAF logCoshObjective asymmetricNoise H ≠ 0 := by
  rw [B20SCAF_ne_zero_iff logCoshObjective asymmetricNoise (by omega),
    logCoshObjective_τ, asymmetricNoise_σ, Real.sq_sqrt (by norm_num)]
  have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
  linarith

/-- Quadratic negative control: $B_{20}^{\mathrm{SCAF}}(H) = 0$ for `quadraticObjective` under any
bounded noise law and any local step count $H$. -/
theorem B20SCAF_quadratic_eq_zero (noise : BoundedNoiseLaw) (H : ℕ) :
    B20SCAF quadraticObjective noise H = 0 :=
  (bias_coefficients_eq_zero_of_quadratic_or_deterministic quadraticObjective noise H
    (Or.inl quadraticObjective_τ)).2

/-- Deterministic negative control: $B_{20}^{\mathrm{SCAF}}(H) = 0$ under `zeroNoise` for any
smooth strongly convex objective and any local step count $H$. -/
theorem B20SCAF_zeroNoise_eq_zero (obj : SmoothObjective) (H : ℕ) :
    B20SCAF obj zeroNoise H = 0 :=
  (bias_coefficients_eq_zero_of_quadratic_or_deterministic obj zeroNoise H
    (Or.inr zeroNoise_σ)).2

/-- Boundary negative control at $H = 1$: $B_{20}^{\mathrm{SCAF}}(1) = 0$ for any objective and
bounded noise law. -/
theorem B20SCAF_one_eq_zero (obj : SmoothObjective) (noise : BoundedNoiseLaw) :
    B20SCAF obj noise 1 = 0 := by
  rw [B20SCAF_def]
  norm_num

/-- Leading $\gamma / N$ bias coefficient $-\frac{\tau \sigma^2}{4 a^2} = -\frac{1}{8}$ for
`logCoshObjective` under `rademacherNoise`. -/
theorem leadingBiasCoeff_logCosh_rademacher :
    -(logCoshObjective.τ * rademacherNoise.σ ^ 2) / (4 * logCoshObjective.a ^ 2) =
      -(1 / 8 : ℝ) := by
  rw [logCoshObjective_τ, logCoshObjective_a, rademacherNoise_σ]
  norm_num

/-- Normalized residual statistic
$C_{\gamma, N} = \frac{\hat b + \frac{1}{8}\frac{\gamma}{N}}{\gamma^2}$ removing the leading
$-\frac{1}{8}\frac{\gamma}{N}$ stationary-bias layer of `logCoshObjective` under
`rademacherNoise`. -/
def simNormalizedStat (bHat γ : ℝ) (N : ℕ) : ℝ :=
  (bHat + (1 / 8 : ℝ) * (γ / N)) / γ ^ 2

theorem simNormalizedStat_def :
    simNormalizedStat = fun (bHat γ : ℝ) (N : ℕ) ↦ (bHat + (1 / 8 : ℝ) * (γ / N)) / γ ^ 2 := by
  rfl

@[simp]
theorem simNormalizedStat_apply (bHat γ : ℝ) (N : ℕ) :
    simNormalizedStat bHat γ N = (bHat + (1 / 8 : ℝ) * (γ / N)) / γ ^ 2 := by
  rfl

/-- Normalized residual error bound: whenever a stationary mean $b$ satisfies the two-layer
expansion around $-\frac{1}{8}\frac{\gamma}{N} + B_{20}^{\mathrm{SCAF}}(H)\gamma^2$ up to
$C r_{\gamma, N}$ for $\gamma > 0$ and $N \ge 1$, `simNormalizedStat b γ N` approximates
$B_{20}^{\mathrm{SCAF}}(H)$ within $C\bigl(\frac{1}{N} + \gamma\bigr)$. -/
theorem simNormalizedStat_sub_B20SCAF_le {b γ C : ℝ} {N H : ℕ} (hγ : 0 < γ) (hN : 1 ≤ N)
    (hrem :
      |b - (-(logCoshObjective.τ * rademacherNoise.σ ^ 2) / (4 * logCoshObjective.a ^ 2) *
          (γ / N) + B20SCAF logCoshObjective rademacherNoise H * γ ^ 2)| ≤
        C * remScale γ N) :
    |simNormalizedStat b γ N - B20SCAF logCoshObjective rademacherNoise H| ≤
      C * ((1 : ℝ) / N + γ) := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
  rw [leadingBiasCoeff_logCosh_rademacher] at hrem
  have hid :
      simNormalizedStat b γ N - B20SCAF logCoshObjective rademacherNoise H =
        (b - (-(1 / 8 : ℝ) * (γ / N) + B20SCAF logCoshObjective rademacherNoise H * γ ^ 2)) /
          γ ^ 2 := by
    rw [simNormalizedStat_apply]
    field_simp [hγ0, hN0]
    ring
  have hscale : C * remScale γ N / γ ^ 2 = C * ((1 : ℝ) / N + γ) := by
    rw [remScale_def]
    field_simp [hγ0, hN0]
  rw [hid, abs_div, abs_of_pos hγ2, ← hscale]
  exact div_le_div_of_nonneg_right hrem hγ2.le

end NumericalPredictions

end Papers.arxiv_2608_26765
