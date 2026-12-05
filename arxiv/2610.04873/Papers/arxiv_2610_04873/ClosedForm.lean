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

public import Papers.arxiv_2610_04873.Problem

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Closed-Form HJB Solution and Local Uniqueness

This module constructs the closed-form positive-curvature solution $V_x$ of the scalar HJB
equation via the analytic divided-difference lift $l(x)$, proves its real-analyticity at the
origin, establishes both branches of the quadratic HJB equation, and proves local uniqueness of
the positive-curvature branch among solutions differentiable at the origin (`arXiv:2610.04873v1`,
Section 2).

## Main declarations

* `Papers.«arxiv-2610.04873».carlemanL`: analytic divided-difference lift `l(x)` with `l(0) = Δ`.
* `Papers.«arxiv-2610.04873».hjbValueDeriv`, `Papers.«arxiv-2610.04873».hjbValueDerivNeg`,
  `Papers.«arxiv-2610.04873».hjbOptimalControl`, `Papers.«arxiv-2610.04873».hjbValueFun`,
  `Papers.«arxiv-2610.04873».hjbCoeff`: closed-form value gradient, second branch, optimal control,
  value function, and Maclaurin coefficients.
* `Papers.«arxiv-2610.04873».hjbResidual_eq_zero_iff_branches`,
  `Papers.«arxiv-2610.04873».analyticAt_hjbValueDeriv`,
  `Papers.«arxiv-2610.04873».hasDerivAt_hjbValueDeriv_zero`,
  `Papers.«arxiv-2610.04873».hjbResidual_eventuallyEq_branches_of_differentiableAt`,
  `Papers.«arxiv-2610.04873».exists_unique_hjbResidual_pos_deriv_at_zero`,
  `Papers.«arxiv-2610.04873».mul_hjbValueDeriv_nonneg`,
  `Papers.«arxiv-2610.04873».continuousOn_hjbValueDeriv`.

## Source correspondence

* `root.tex`, Section 2 (`\label{sec:problem}`):
  `\eqref{l.def}`–`\eqref{closedloop.explicit}` and local uniqueness around the origin.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2610_04873

section ClosedForm

/-- Analytic divided-difference lift `l(x) = x^{-2} f(x)^2 + r^{-1} x^{-2} q(x) g(x)^2`,
computed canonically via the second iterated divided difference at `0` so that `l(0) = Δ`. -/
noncomputable def carlemanL (f g q : ℝ → ℝ) (r : ℝ) : ℝ → ℝ :=
  dslope (fun y ↦ dslope (fun z ↦ f z ^ 2 + r⁻¹ * q z * g z ^ 2) 0 y) 0

theorem carlemanL_def (f g q : ℝ → ℝ) (r : ℝ) :
    carlemanL f g q r =
      dslope (fun y ↦ dslope (fun z ↦ f z ^ 2 + r⁻¹ * q z * g z ^ 2) 0 y) 0 :=
  (rfl)

private lemma analyticAt_phi {f g q : ℝ → ℝ} (r : ℝ)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0) :
    AnalyticAt ℝ (fun z ↦ f z ^ 2 + r⁻¹ * q z * g z ^ 2) 0 :=
  (hf.pow 2).add ((analyticAt_const.mul hq).mul (hg.pow 2))

private lemma deriv_phi_zero {f g q : ℝ → ℝ} (r : ℝ)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) (hq : DifferentiableAt ℝ q 0) :
    deriv (fun z ↦ f z ^ 2 + r⁻¹ * q z * g z ^ 2) 0 = 0 := by
  have h1 : HasDerivAt (fun z ↦ f z ^ 2) (2 * f 0 ^ (2 - 1) * deriv f 0) 0 := hf.hasDerivAt.pow 2
  have h2 : HasDerivAt (fun z ↦ r⁻¹ * q z * g z ^ 2)
      ((r⁻¹ * deriv q 0) * g 0 ^ 2 + (r⁻¹ * q 0) * (2 * g 0 ^ (2 - 1) * deriv g 0)) 0 :=
    (hq.hasDerivAt.const_mul r⁻¹).mul (hg.hasDerivAt.pow 2)
  simpa [hf0, hq0, hq1] using (h1.fun_add h2).deriv

/-- `carlemanL f g q r` is real-analytic at `0` whenever `f, g, q` are. -/
theorem analyticAt_carlemanL {f g q : ℝ → ℝ} (r : ℝ)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0) :
    AnalyticAt ℝ (carlemanL f g q r) 0 := by
  rw [carlemanL_def]
  exact ((analyticAt_phi r hf hg hq).dslope 0).dslope 0

/-- At `x = 0`, `carlemanL f g q r 0 = hamDelta f g q r`. -/
theorem carlemanL_zero {f g q : ℝ → ℝ} (r : ℝ)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0) :
    carlemanL f g q r 0 = hamDelta f g q r := by
  let Φ : ℝ → ℝ := fun z ↦ f z ^ 2 + r⁻¹ * q z * g z ^ 2
  have h2 : carlemanL f g q r 0 = taylorCoeff Φ 2 := by
    rw [carlemanL_def]
    change dslope (dslope Φ 0) 0 0 = taylorCoeff Φ 2
    rw [← taylorCoeff_zero (dslope (dslope Φ 0) 0), taylorCoeff_dslope, taylorCoeff_dslope]
  rw [h2]
  have hΦ : Φ = fun z ↦ f z ^ 2 + r⁻¹ * (q z * g z ^ 2) := by ext z; ring
  have hg2 : AnalyticAt ℝ (fun z ↦ g z ^ 2) 0 := hg.pow 2
  have hqg : AnalyticAt ℝ (fun z ↦ q z * g z ^ 2) 0 := hq.mul hg2
  have hf2 : AnalyticAt ℝ (fun z ↦ f z ^ 2) 0 := hf.pow 2
  have hrqg : AnalyticAt ℝ (fun z ↦ r⁻¹ * (q z * g z ^ 2)) 0 := analyticAt_const.mul hqg
  rw [hΦ, taylorCoeff_add hf2 hrqg, taylorCoeff_smul hqg, taylorCoeff_pow hf, sq,
    PowerSeries.coeff_mul]
  simp_rw [← taylorCoeff_def]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ taylorCoeff f i * taylorCoeff f j),
    taylorCoeff_mul hq hg2]
  have hf0' : taylorCoeff f 0 = 0 := by simp [hf0]
  have hq0' : taylorCoeff q 0 = 0 := by simp [hq0]
  have hq1' : taylorCoeff q 1 = 0 := by simp [hq1]
  have hg2_0 : taylorCoeff (fun z ↦ g z ^ 2) 0 = taylorCoeff g 0 ^ 2 := by simp [sq]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    tsub_self, Nat.reduceSub, hf0', hq0', hq1', zero_mul, mul_zero, add_zero, hg2_0]
  rw [hamDelta_def]; ring

/-- Polynomial-free identity `x^2 * l(x) = f(x)^2 + r^{-1} q(x) g(x)^2` for all `x : ℝ`. -/
theorem sq_mul_carlemanL {f g q : ℝ → ℝ} (r : ℝ)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) (hq : DifferentiableAt ℝ q 0)
    (x : ℝ) :
    x ^ 2 * carlemanL f g q r x = f x ^ 2 + r⁻¹ * q x * g x ^ 2 := by
  let Φ : ℝ → ℝ := fun z ↦ f z ^ 2 + r⁻¹ * q z * g z ^ 2
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hf0, hq0]
  have hΦd : deriv Φ 0 = 0 := deriv_phi_zero r hf0 hq0 hq1 hf hg hq
  have h1 : x * dslope Φ 0 x = Φ x := by
    simpa [sub_zero, hΦ0, smul_eq_mul] using sub_smul_dslope Φ 0 x
  have h2 : x * carlemanL f g q r x = dslope Φ 0 x := by
    simpa [carlemanL_def, Φ, sub_zero, dslope_same, hΦd, smul_eq_mul] using
      sub_smul_dslope (dslope Φ 0) 0 x
  calc
    x ^ 2 * carlemanL f g q r x = x * (x * carlemanL f g q r x) := by ring
    _ = x * dslope Φ 0 x := by rw [h2]
    _ = Φ x := h1

/-- Explicit formula `l(x) = x^{-2} f(x)^2 + r^{-1} x^{-2} q(x) g(x)^2` for `x ≠ 0`. -/
theorem carlemanL_eq_inv_sq {f g q : ℝ → ℝ} (r : ℝ)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) (hq : DifferentiableAt ℝ q 0)
    {x : ℝ} (hx : x ≠ 0) :
    carlemanL f g q r x = x ^ (-2 : ℤ) * f x ^ 2 + r⁻¹ * x ^ (-2 : ℤ) * q x * g x ^ 2 := by
  have h := congrArg (fun t ↦ (x ^ 2)⁻¹ * t) (sq_mul_carlemanL r hf0 hq0 hq1 hf hg hq x)
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  rw [← mul_assoc, inv_mul_cancel₀ hx2, one_mul] at h
  rw [h, show x ^ (-2 : ℤ) = (x ^ 2)⁻¹ from zpow_neg_coe_of_pos x Nat.zero_lt_two]
  ring

/-- Nonnegativity of `carlemanL` wherever `0 ≤ q x`. -/
theorem carlemanL_nonneg {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hΔ : 0 ≤ hamDelta f g q r)
    (hf_an : AnalyticAt ℝ f 0) (hg_an : AnalyticAt ℝ g 0) (hq_an : AnalyticAt ℝ q 0)
    {x : ℝ} (hqx : 0 ≤ q x) :
    0 ≤ carlemanL f g q r x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rwa [carlemanL_zero r hf0 hq0 hq1 hf_an hg_an hq_an]
  · rw [carlemanL_eq_inv_sq r hf0 hq0 hq1 hf_an.differentiableAt hg_an.differentiableAt
      hq_an.differentiableAt hx]
    have hx2 : 0 ≤ x ^ (-2 : ℤ) := by positivity
    positivity

/-- Positivity of `carlemanL f g q r x` for `x ≠ 0` under detectability `f x = 0 → q x = 0 → x = 0`
and `g x ≠ 0`. -/
theorem carlemanL_pos_of_ne_zero {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) (hq : DifferentiableAt ℝ q 0)
    {x : ℝ} (hx : x ≠ 0) (hqx : 0 ≤ q x) (hgx : g x ≠ 0)
    (hdet : f x = 0 → q x = 0 → x = 0) :
    0 < carlemanL f g q r x := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hmul : x ^ 2 * carlemanL f g q r x = f x ^ 2 + r⁻¹ * q x * g x ^ 2 :=
    sq_mul_carlemanL r hf0 hq0 hq1 hf hg hq x
  have hsum : 0 < f x ^ 2 + r⁻¹ * q x * g x ^ 2 := by
    by_cases hfx : f x = 0
    · have hqne : q x ≠ 0 := fun hqzx ↦ hx (hdet hfx hqzx)
      have hqpos : 0 < q x := lt_of_le_of_ne hqx hqne.symm
      rw [hfx, sq, mul_zero, zero_add]
      exact mul_pos (mul_pos (inv_pos.2 hr) hqpos) (sq_pos_of_ne_zero hgx)
    · have h1 : 0 < f x ^ 2 := sq_pos_of_ne_zero hfx
      have h2 : 0 ≤ r⁻¹ * q x * g x ^ 2 := by positivity
      linarith
  nlinarith

/-- Continuity of `carlemanL f g q r` within a set `s` whenever `f, g, q` are `ContinuousOn s`
and analytic at `0`. -/
theorem continuousOn_carlemanL {f g q : ℝ → ℝ} (r : ℝ)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf_an : AnalyticAt ℝ f 0) (hg_an : AnalyticAt ℝ g 0) (hq_an : AnalyticAt ℝ q 0)
    {s : Set ℝ} (hf_c : ContinuousOn f s) (hg_c : ContinuousOn g s) (hq_c : ContinuousOn q s) :
    ContinuousOn (carlemanL f g q r) s := by
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · exact (analyticAt_carlemanL r hf_an hg_an hq_an).continuousAt.continuousWithinAt
  · have hΦ : ContinuousWithinAt
        (fun z ↦ z ^ (-2 : ℤ) * f z ^ 2 + r⁻¹ * z ^ (-2 : ℤ) * q z * g z ^ 2) s x :=
      ((continuousAt_id.zpow₀ (-2) (Or.inl hx0)).continuousWithinAt.mul
        ((hf_c x hx).pow 2)).add
        ((((continuousWithinAt_const.mul
          (continuousAt_id.zpow₀ (-2) (Or.inl hx0)).continuousWithinAt).mul
          (hq_c x hx))).mul ((hg_c x hx).pow 2))
    refine hΦ.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hx0)] with z hz
      exact carlemanL_eq_inv_sq r hf0 hq0 hq1 hf_an.differentiableAt hg_an.differentiableAt
        hq_an.differentiableAt hz
    · exact carlemanL_eq_inv_sq r hf0 hq0 hq1 hf_an.differentiableAt hg_an.differentiableAt
        hq_an.differentiableAt hx0

/-- Closed-form positive-curvature HJB derivative
`V_x(x) = 2 r (f(x) + x √(l(x))) / g(x)^2`. -/
noncomputable def hjbValueDeriv (f g q : ℝ → ℝ) (r x : ℝ) : ℝ :=
  2 * r * (f x + x * Real.sqrt (carlemanL f g q r x)) / g x ^ 2

theorem hjbValueDeriv_def (f g q : ℝ → ℝ) (r x : ℝ) :
    hjbValueDeriv f g q r x =
      2 * r * (f x + x * Real.sqrt (carlemanL f g q r x)) / g x ^ 2 :=
  (rfl)

/-- Second branch of the quadratic HJB equation:
`W_-(x) = 2 r (f(x) - x √(l(x))) / g(x)^2`. -/
noncomputable def hjbValueDerivNeg (f g q : ℝ → ℝ) (r x : ℝ) : ℝ :=
  2 * r * (f x - x * Real.sqrt (carlemanL f g q r x)) / g x ^ 2

theorem hjbValueDerivNeg_def (f g q : ℝ → ℝ) (r x : ℝ) :
    hjbValueDerivNeg f g q r x =
      2 * r * (f x - x * Real.sqrt (carlemanL f g q r x)) / g x ^ 2 :=
  (rfl)

/-- Closed-form optimal control `u^*(x) = -(f(x) + x √(l(x))) / g(x)`. -/
noncomputable def hjbOptimalControl (f g q : ℝ → ℝ) (r x : ℝ) : ℝ :=
  -(f x + x * Real.sqrt (carlemanL f g q r x)) / g x

theorem hjbOptimalControl_def (f g q : ℝ → ℝ) (r x : ℝ) :
    hjbOptimalControl f g q r x = -(f x + x * Real.sqrt (carlemanL f g q r x)) / g x :=
  (rfl)

/-- Value function `V(x) = ∫_0^x V_x(s) ds`. -/
noncomputable def hjbValueFun (f g q : ℝ → ℝ) (r x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, hjbValueDeriv f g q r s

theorem hjbValueFun_def (f g q : ℝ → ℝ) (r x : ℝ) :
    hjbValueFun f g q r x = ∫ s in (0 : ℝ)..x, hjbValueDeriv f g q r s :=
  (rfl)

/-- Maclaurin coefficients `v_k` of `hjbValueDeriv f g q r`. -/
noncomputable def hjbCoeff (f g q : ℝ → ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  taylorCoeff (hjbValueDeriv f g q r) k

theorem hjbCoeff_def (f g q : ℝ → ℝ) (r : ℝ) (k : ℕ) :
    hjbCoeff f g q r k = taylorCoeff (hjbValueDeriv f g q r) k :=
  (rfl)

@[simp]
theorem hjbValueFun_zero (f g q : ℝ → ℝ) (r : ℝ) : hjbValueFun f g q r 0 = 0 := by
  simp [hjbValueFun_def]

@[simp]
theorem hjbValueDeriv_at_zero {f g q : ℝ → ℝ} (r : ℝ) (hf0 : f 0 = 0) :
    hjbValueDeriv f g q r 0 = 0 := by
  simp [hjbValueDeriv_def, hf0]

@[simp]
theorem hjbValueDerivNeg_at_zero {f g q : ℝ → ℝ} (r : ℝ) (hf0 : f 0 = 0) :
    hjbValueDerivNeg f g q r 0 = 0 := by
  simp [hjbValueDerivNeg_def, hf0]

@[simp]
theorem hjbCoeff_zero {f g q : ℝ → ℝ} (r : ℝ) (hf0 : f 0 = 0) :
    hjbCoeff f g q r 0 = 0 := by
  simp [hjbCoeff_def, hf0]

theorem hjbFeedbackFromDeriv_hjbValueDeriv {f g q : ℝ → ℝ} {r x : ℝ} (hr : r ≠ 0)
    (hgx : g x ≠ 0) :
    hjbFeedbackFromDeriv g r (hjbValueDeriv f g q r x) x = hjbOptimalControl f g q r x := by
  rw [hjbFeedbackFromDeriv_def, hjbValueDeriv_def, hjbOptimalControl_def]
  field_simp [hr, hgx]

/-- Closed-loop dynamics under `u^*(x)` reduce to `-x √(l(x))` wherever `g(x) ≠ 0`. -/
theorem closedLoop_hjbOptimalControl_eq {f g q : ℝ → ℝ} (r : ℝ) {x : ℝ} (hgx : g x ≠ 0) :
    f x + g x * hjbOptimalControl f g q r x = -x * Real.sqrt (carlemanL f g q r x) := by
  rw [hjbOptimalControl_def]
  field_simp [hgx]
  ring

private lemma sq_carlemanL_root_eq {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) (hq : DifferentiableAt ℝ q 0)
    {x : ℝ} (hqx : 0 ≤ q x) :
    (x * Real.sqrt (carlemanL f g q r x)) ^ 2 = f x ^ 2 + r⁻¹ * q x * g x ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hf0, hq0]
  · have hmul := sq_mul_carlemanL r hf0 hq0 hq1 hf hg hq x
    have hnonneg : 0 ≤ x ^ 2 * carlemanL f g q r x := by rw [hmul]; positivity
    have hL : 0 ≤ carlemanL f g q r x := nonneg_of_mul_nonneg_right hnonneg (sq_pos_of_ne_zero hx)
    rw [mul_pow, Real.sq_sqrt hL, hmul]

private lemma mul_sq_carlemanL_root_eq {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) (hq : DifferentiableAt ℝ q 0)
    {x : ℝ} (hqx : 0 ≤ q x) :
    r * (x * Real.sqrt (carlemanL f g q r x)) ^ 2 = r * f x ^ 2 + q x * g x ^ 2 := by
  rw [sq_carlemanL_root_eq hr hf0 hq0 hq1 hf hg hq hqx]
  field_simp [hr.ne']

/-- The closed-form function `hjbValueDeriv` solves the HJB equation wherever `0 ≤ q x` and
`g x ≠ 0`. -/
theorem hjbResidual_hjbValueDeriv_eq_zero {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) (hq : DifferentiableAt ℝ q 0)
    {x : ℝ} (hqx : 0 ≤ q x) (hgx : g x ≠ 0) :
    hjbResidual f g q r (hjbValueDeriv f g q r) x = 0 := by
  have hsq := mul_sq_carlemanL_root_eq hr hf0 hq0 hq1 hf hg hq hqx
  rw [hjbResidual_def, hjbValueDeriv_def]
  have hr0 : r ≠ 0 := hr.ne'
  field_simp [hr0, hgx]
  nlinarith

/-- The negative branch `hjbValueDerivNeg` also solves the HJB equation wherever `0 ≤ q x` and
`g x ≠ 0`. -/
theorem hjbResidual_hjbValueDerivNeg_eq_zero {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) (hq : DifferentiableAt ℝ q 0)
    {x : ℝ} (hqx : 0 ≤ q x) (hgx : g x ≠ 0) :
    hjbResidual f g q r (hjbValueDerivNeg f g q r) x = 0 := by
  have hsq := mul_sq_carlemanL_root_eq hr hf0 hq0 hq1 hf hg hq hqx
  rw [hjbResidual_def, hjbValueDerivNeg_def]
  have hr0 : r ≠ 0 := hr.ne'
  field_simp [hr0, hgx]
  nlinarith

/-- Any pointwise solution of the HJB equation at `x` with `0 ≤ q x` and `g x ≠ 0` equals either
`hjbValueDeriv` or `hjbValueDerivNeg` at `x`. -/
theorem hjbResidual_eq_zero_iff_branches {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) (hq : DifferentiableAt ℝ q 0)
    {W : ℝ → ℝ} {x : ℝ} (hqx : 0 ≤ q x) (hgx : g x ≠ 0) :
    hjbResidual f g q r W x = 0 ↔
      W x = hjbValueDeriv f g q r x ∨ W x = hjbValueDerivNeg f g q r x := by
  have hsq := mul_sq_carlemanL_root_eq hr hf0 hq0 hq1 hf hg hq hqx
  have hr0 : r ≠ 0 := hr.ne'
  have hfac :
      -(4 * r / g x ^ 2) * hjbResidual f g q r W x =
        (W x - hjbValueDeriv f g q r x) * (W x - hjbValueDerivNeg f g q r x) := by
    rw [hjbResidual_def, hjbValueDeriv_def, hjbValueDerivNeg_def]
    field_simp [hr0, hgx]
    nlinarith
  have hcne : -(4 * r / g x ^ 2) ≠ 0 :=
    neg_ne_zero.2 (div_ne_zero (mul_ne_zero four_ne_zero hr0) (pow_ne_zero 2 hgx))
  constructor
  · intro hW
    have hmul : (W x - hjbValueDeriv f g q r x) * (W x - hjbValueDerivNeg f g q r x) = 0 := by
      rw [← hfac, hW, mul_zero]
    rcases mul_eq_zero.1 hmul with h1 | h2
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (sub_eq_zero.1 h2)
  · rintro (h1 | h2)
    · rw [hjbResidual_def, h1, ← hjbResidual_def]
      exact hjbResidual_hjbValueDeriv_eq_zero hr hf0 hq0 hq1 hf hg hq hqx hgx
    · rw [hjbResidual_def, h2, ← hjbResidual_def]
      exact hjbResidual_hjbValueDerivNeg_eq_zero hr hf0 hq0 hq1 hf hg hq hqx hgx

private lemma analyticAt_sqrt_carlemanL {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0) :
    AnalyticAt ℝ (fun x ↦ Real.sqrt (carlemanL f g q r x)) 0 := by
  have hL0 : 0 < carlemanL f g q r 0 := by
    rw [carlemanL_zero r hf0 hq0 hq1 hf hg hq]
    exact hamDelta_pos hr hq2 hg0
  have hsqrt : AnalyticAt ℝ Real.sqrt (carlemanL f g q r 0) :=
    (((analyticAt_log hL0).mul (analyticAt_const (v := (1 / 2 : ℝ)))).rexp').congr <| by
      filter_upwards [Ioi_mem_nhds hL0] with s hs
      dsimp only [Pi.mul_apply]
      rw [← Real.rpow_def_of_pos hs, ← Real.sqrt_eq_rpow]
  exact hsqrt.comp (analyticAt_carlemanL r hf hg hq)

/-- `hjbValueDeriv f g q r` is real-analytic at `0`. -/
theorem analyticAt_hjbValueDeriv {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0) :
    AnalyticAt ℝ (hjbValueDeriv f g q r) 0 := by
  have hsqrt := analyticAt_sqrt_carlemanL hr hf0 hq0 hq1 hq2 hg0 hf hg hq
  have hg0' : g 0 ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa using hg0)
  have hnum : AnalyticAt ℝ (fun x ↦ 2 * r * (f x + x * Real.sqrt (carlemanL f g q r x))) 0 :=
    analyticAt_const.mul (hf.add (analyticAt_id.mul hsqrt))
  have hdiv : AnalyticAt ℝ
      (fun x ↦ 2 * r * (f x + x * Real.sqrt (carlemanL f g q r x)) / g x ^ 2) 0 :=
    hnum.div (hg.pow 2) hg0'
  simpa only [← hjbValueDeriv_def] using hdiv

/-- `hjbValueDerivNeg f g q r` is real-analytic at `0`. -/
theorem analyticAt_hjbValueDerivNeg {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0) :
    AnalyticAt ℝ (hjbValueDerivNeg f g q r) 0 := by
  have hsqrt := analyticAt_sqrt_carlemanL hr hf0 hq0 hq1 hq2 hg0 hf hg hq
  have hg0' : g 0 ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa using hg0)
  have hnum : AnalyticAt ℝ (fun x ↦ 2 * r * (f x - x * Real.sqrt (carlemanL f g q r x))) 0 :=
    analyticAt_const.mul (hf.sub (analyticAt_id.mul hsqrt))
  have hdiv : AnalyticAt ℝ
      (fun x ↦ 2 * r * (f x - x * Real.sqrt (carlemanL f g q r x)) / g x ^ 2) 0 :=
    hnum.div (hg.pow 2) hg0'
  simpa only [← hjbValueDerivNeg_def] using hdiv

private lemma tendsto_slope_mul_sqrt_carlemanL {f g q : ℝ → ℝ} (r : ℝ)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0) :
    HasDerivAt (fun x ↦ x * Real.sqrt (carlemanL f g q r x)) (Real.sqrt (hamDelta f g q r)) 0 := by
  have hLcont : ContinuousAt (fun x ↦ Real.sqrt (carlemanL f g q r x)) 0 :=
    Real.continuous_sqrt.continuousAt.comp (analyticAt_carlemanL r hf hg hq).continuousAt
  rw [hasDerivAt_iff_tendsto_slope, ← carlemanL_zero r hf0 hq0 hq1 hf hg hq]
  refine (hLcont.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ∈ ({0} : Set ℝ)ᶜ)
  simp [slope_def_field, mem_compl_singleton_iff.1 hx]

/-- Derivative of `hjbValueDeriv f g q r` at `0` equals the positive Riccati root
`2 r g_0^{-2} (f_1 + √Δ) > 0`. -/
theorem hasDerivAt_hjbValueDeriv_zero {f g q : ℝ → ℝ} (r : ℝ)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0) (hg0 : g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0) :
    HasDerivAt (hjbValueDeriv f g q r) (riccatiRootPos f g q r) 0 := by
  have hxL := tendsto_slope_mul_sqrt_carlemanL r hf0 hq0 hq1 hf hg hq
  have hnum : HasDerivAt (fun x ↦ 2 * r * (f x + x * Real.sqrt (carlemanL f g q r x)))
      (2 * r * (deriv f 0 + Real.sqrt (hamDelta f g q r))) 0 :=
    (hf.differentiableAt.hasDerivAt.add hxL).const_mul (2 * r)
  have hden : HasDerivAt (fun x ↦ g x ^ 2) (2 * g 0 ^ (2 - 1) * deriv g 0) 0 :=
    hg.differentiableAt.hasDerivAt.pow 2
  have hdiv := hnum.div hden (pow_ne_zero 2 hg0)
  have hnum0 : 2 * r * (f 0 + 0 * Real.sqrt (carlemanL f g q r 0)) = 0 := by
    simp [hf0]
  rw [hnum0, zero_mul, sub_zero, show (g 0 ^ 2) ^ 2 = g 0 ^ 2 * g 0 ^ 2 by ring,
    mul_div_mul_right _ _ (pow_ne_zero 2 hg0)] at hdiv
  have hdiv' : HasDerivAt (hjbValueDeriv f g q r)
      (2 * r * (deriv f 0 + Real.sqrt (hamDelta f g q r)) / g 0 ^ 2) 0 :=
    hdiv.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (hjbValueDeriv_def f g q r x).symm)
  refine hdiv'.congr_deriv ?_
  rw [riccatiRootPos_def, taylorCoeff_zero, taylorCoeff_one]
  field_simp [hg0]

/-- Derivative of `hjbValueDerivNeg f g q r` at `0` equals the negative Riccati root
`2 r g_0^{-2} (f_1 - √Δ) < 0`. -/
theorem hasDerivAt_hjbValueDerivNeg_zero {f g q : ℝ → ℝ} (r : ℝ)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0) (hg0 : g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0) :
    HasDerivAt (hjbValueDerivNeg f g q r) (riccatiRootNeg f g q r) 0 := by
  have hxL := tendsto_slope_mul_sqrt_carlemanL r hf0 hq0 hq1 hf hg hq
  have hnum : HasDerivAt (fun x ↦ 2 * r * (f x - x * Real.sqrt (carlemanL f g q r x)))
      (2 * r * (deriv f 0 - Real.sqrt (hamDelta f g q r))) 0 :=
    (hf.differentiableAt.hasDerivAt.sub hxL).const_mul (2 * r)
  have hden : HasDerivAt (fun x ↦ g x ^ 2) (2 * g 0 ^ (2 - 1) * deriv g 0) 0 :=
    hg.differentiableAt.hasDerivAt.pow 2
  have hdiv := hnum.div hden (pow_ne_zero 2 hg0)
  have hnum0 : 2 * r * (f 0 - 0 * Real.sqrt (carlemanL f g q r 0)) = 0 := by
    simp [hf0]
  rw [hnum0, zero_mul, sub_zero, show (g 0 ^ 2) ^ 2 = g 0 ^ 2 * g 0 ^ 2 by ring,
    mul_div_mul_right _ _ (pow_ne_zero 2 hg0)] at hdiv
  have hdiv' : HasDerivAt (hjbValueDerivNeg f g q r)
      (2 * r * (deriv f 0 - Real.sqrt (hamDelta f g q r)) / g 0 ^ 2) 0 :=
    hdiv.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (hjbValueDerivNeg_def f g q r x).symm)
  refine hdiv'.congr_deriv ?_
  rw [riccatiRootNeg_def, taylorCoeff_zero, taylorCoeff_one]
  field_simp [hg0]

theorem deriv_hjbValueDeriv_zero {f g q : ℝ → ℝ} (r : ℝ)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0) (hg0 : g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0) :
    deriv (hjbValueDeriv f g q r) 0 = riccatiRootPos f g q r :=
  (hasDerivAt_hjbValueDeriv_zero r hf0 hq0 hq1 hg0 hf hg hq).deriv

private lemma eventuallyEq_nhds_of_eventuallyEq_nhdsNE {u v : ℝ → ℝ}
    (h0 : u 0 = v 0) (hne : u =ᶠ[𝓝[≠] 0] v) : u =ᶠ[𝓝 0] v := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hne)
  rw [EventuallyEq, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  rcases eq_or_ne y 0 with rfl | hy0
  · exact h0
  · exact h hy hy0

/-- **Local branch classification and uniqueness**: any solution `W` of the HJB equation near `0`
that is differentiable at `0` coincides near `0` with either `hjbValueDeriv` or
`hjbValueDerivNeg`. -/
theorem hjbResidual_eventuallyEq_branches_of_differentiableAt {f g q W : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0)
    (hq_nonneg : ∀ᶠ x in 𝓝 0, 0 ≤ q x)
    (hW_diff : DifferentiableAt ℝ W 0)
    (hW_hjb : ∀ᶠ x in 𝓝 0, hjbResidual f g q r W x = 0) :
    W =ᶠ[𝓝 0] hjbValueDeriv f g q r ∨ W =ᶠ[𝓝 0] hjbValueDerivNeg f g q r := by
  have hg0' : g 0 ≠ 0 := by simpa using hg0
  have hsigns := riccatiRootPos_pos_and_riccatiRootNeg_neg (f := f) (g := g) (q := q) hr hq2 hg0
  have hpos_v : 0 < riccatiRootPos f g q r := hsigns.1
  have hneg_v : riccatiRootNeg f g q r < 0 := hsigns.2
  have hW0 : W 0 = 0 := by
    have h0 := hW_hjb.self_of_nhds
    rw [hjbResidual_def, hf0, hq0] at h0
    have h4 : 0 < (4 * r)⁻¹ := inv_pos.2 (by linarith)
    have hsq : (W 0 * g 0) ^ 2 = 0 := by nlinarith [sq_nonneg (W 0 * g 0)]
    exact (mul_eq_zero.1 (eq_zero_of_pow_eq_zero hsq)).resolve_right hg0'
  have hg_ne : ∀ᶠ x in 𝓝 0, g x ≠ 0 := hg.continuousAt.eventually_ne hg0'
  have hbranches : ∀ᶠ x in 𝓝 0,
      W x = hjbValueDeriv f g q r x ∨ W x = hjbValueDerivNeg f g q r x := by
    filter_upwards [hW_hjb, hq_nonneg, hg_ne] with x hx hqx hgx
    exact (hjbResidual_eq_zero_iff_branches hr hf0 hq0 hq1 hf.differentiableAt hg.differentiableAt
      hq.differentiableAt hqx hgx).1 hx
  have hW_slope : Tendsto (slope W 0) (𝓝[≠] 0) (𝓝 (deriv W 0)) :=
    hasDerivAt_iff_tendsto_slope.1 hW_diff.hasDerivAt
  have hVpos_slope : Tendsto (slope (hjbValueDeriv f g q r) 0) (𝓝[≠] 0)
      (𝓝 (riccatiRootPos f g q r)) :=
    hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_hjbValueDeriv_zero r hf0 hq0 hq1 hg0' hf hg hq)
  have hVneg_slope : Tendsto (slope (hjbValueDerivNeg f g q r) 0) (𝓝[≠] 0)
      (𝓝 (riccatiRootNeg f g q r)) :=
    hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_hjbValueDerivNeg_zero r hf0 hq0 hq1 hg0' hf hg hq)
  have hsep : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
      slope (hjbValueDerivNeg f g q r) 0 x < 0 ∧ 0 < slope (hjbValueDeriv f g q r) 0 x :=
    (hVneg_slope.eventually (Iio_mem_nhds hneg_v)).and
      (hVpos_slope.eventually (Ioi_mem_nhds hpos_v))
  have hderiv_cases : deriv W 0 = riccatiRootPos f g q r ∨ deriv W 0 = riccatiRootNeg f g q r := by
    by_contra hnone
    push Not at hnone
    let ε := min |deriv W 0 - riccatiRootPos f g q r| |deriv W 0 - riccatiRootNeg f g q r| / 2
    have hε : 0 < ε := by
      dsimp [ε]
      exact half_pos (lt_min (abs_pos.2 (sub_ne_zero.2 hnone.1))
        (abs_pos.2 (sub_ne_zero.2 hnone.2)))
    have hcloseW := hW_slope.eventually (Metric.ball_mem_nhds (deriv W 0) hε)
    have hcloseP := hVpos_slope.eventually (Metric.ball_mem_nhds (riccatiRootPos f g q r) hε)
    have hcloseN := hVneg_slope.eventually (Metric.ball_mem_nhds (riccatiRootNeg f g q r) hε)
    have hne0 : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0 := self_mem_nhdsWithin
    obtain ⟨x, _, hbx, hW_close, hP_close, hN_close⟩ :=
      (hne0.and ((hbranches.filter_mono nhdsWithin_le_nhds).and
        (hcloseW.and (hcloseP.and hcloseN)))).exists
    have hdistP : dist (deriv W 0) (riccatiRootPos f g q r) < 2 * ε := by
      have hsW : slope W 0 x = W x / x := by simp [slope_def_field, hW0]
      rcases hbx with hxP | hxN
      · have hsP : slope (hjbValueDeriv f g q r) 0 x = W x / x := by
          simp [slope_def_field, hf0, hxP]
        have h1 : dist (deriv W 0) (W x / x) < ε := by
          simpa [Real.dist_eq, abs_sub_comm, hsW] using hW_close
        have h2 : dist (W x / x) (riccatiRootPos f g q r) < ε := by
          simpa [Real.dist_eq, hsP] using hP_close
        linarith [dist_triangle (deriv W 0) (W x / x) (riccatiRootPos f g q r)]
      · exfalso
        have hsN : slope (hjbValueDerivNeg f g q r) 0 x = W x / x := by
          simp [slope_def_field, hf0, hxN]
        have h1 : dist (deriv W 0) (W x / x) < ε := by
          simpa [Real.dist_eq, abs_sub_comm, hsW] using hW_close
        have h2 : dist (W x / x) (riccatiRootNeg f g q r) < ε := by
          simpa [Real.dist_eq, hsN] using hN_close
        have h3 := dist_triangle (deriv W 0) (W x / x) (riccatiRootNeg f g q r)
        have h4 : 2 * ε ≤ dist (deriv W 0) (riccatiRootNeg f g q r) := by
          rw [Real.dist_eq]
          dsimp [ε]
          linarith [min_le_right |deriv W 0 - riccatiRootPos f g q r|
            |deriv W 0 - riccatiRootNeg f g q r|]
        linarith
    have h4 : 2 * ε ≤ dist (deriv W 0) (riccatiRootPos f g q r) := by
      rw [Real.dist_eq]
      dsimp [ε]
      linarith [min_le_left |deriv W 0 - riccatiRootPos f g q r|
        |deriv W 0 - riccatiRootNeg f g q r|]
    linarith
  have hne0 : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0 := self_mem_nhdsWithin
  rcases hderiv_cases with hpos | hneg
  · left
    have hWpos : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < slope W 0 x :=
      hW_slope.eventually (Ioi_mem_nhds (hpos ▸ hpos_v))
    refine eventuallyEq_nhds_of_eventuallyEq_nhdsNE (by simp [hW0, hf0]) ?_
    filter_upwards [hbranches.filter_mono nhdsWithin_le_nhds, hsep, hWpos, hne0]
      with x hx hsepx _ _
    rcases hx with hxP | hxN
    · exact hxP
    · exfalso
      have hsW : slope W 0 x = slope (hjbValueDerivNeg f g q r) 0 x := by
        simp [slope_def_field, hW0, hf0, hxN]
      linarith [hsepx.1]
  · right
    have hWneg : ∀ᶠ x in 𝓝[≠] (0 : ℝ), slope W 0 x < 0 :=
      hW_slope.eventually (Iio_mem_nhds (hneg ▸ hneg_v))
    refine eventuallyEq_nhds_of_eventuallyEq_nhdsNE (by simp [hW0, hf0]) ?_
    filter_upwards [hbranches.filter_mono nhdsWithin_le_nhds, hsep, hWneg, hne0]
      with x hx hsepx _ _
    rcases hx with hxP | hxN
    · exfalso
      have hsW : slope W 0 x = slope (hjbValueDeriv f g q r) 0 x := by
        simp [slope_def_field, hW0, hf0, hxP]
      linarith [hsepx.2]
    · exact hxN

/-- **Uniqueness of the positive-curvature HJB solution**: among solutions `W` of the HJB equation
near `0` that are differentiable at `0`, `hjbValueDeriv` is the unique germ with `W'(0) > 0`. -/
theorem exists_unique_hjbResidual_pos_deriv_at_zero {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0)
    (hq_nonneg : ∀ᶠ x in 𝓝 0, 0 ≤ q x) :
    (DifferentiableAt ℝ (hjbValueDeriv f g q r) 0 ∧
        0 < deriv (hjbValueDeriv f g q r) 0 ∧
        (∀ᶠ x in 𝓝 0, hjbResidual f g q r (hjbValueDeriv f g q r) x = 0)) ∧
      ∀ {W : ℝ → ℝ}, DifferentiableAt ℝ W 0 → 0 < deriv W 0 →
        (∀ᶠ x in 𝓝 0, hjbResidual f g q r W x = 0) →
        W =ᶠ[𝓝 0] hjbValueDeriv f g q r := by
  have hg0' : g 0 ≠ 0 := by simpa using hg0
  have hpos_v : 0 < riccatiRootPos f g q r :=
    (riccatiRootPos_pos_and_riccatiRootNeg_neg hr hq2 hg0).1
  have hd_pos := hasDerivAt_hjbValueDeriv_zero r hf0 hq0 hq1 hg0' hf hg hq
  refine ⟨⟨hd_pos.differentiableAt, by rw [hd_pos.deriv]; exact hpos_v, ?_⟩,
    fun {W} hWd _ hWhjb ↦ ?_⟩
  · have hg_ne : ∀ᶠ x in 𝓝 0, g x ≠ 0 := hg.continuousAt.eventually_ne hg0'
    filter_upwards [hq_nonneg, hg_ne] with x hqx hgx
    exact hjbResidual_hjbValueDeriv_eq_zero hr hf0 hq0 hq1 hf.differentiableAt hg.differentiableAt
      hq.differentiableAt hqx hgx
  · rcases hjbResidual_eventuallyEq_branches_of_differentiableAt hr hf0 hq0 hq1 hq2 hg0
        hf hg hq hq_nonneg hWd hWhjb with hP | hN
    · exact hP
    · exfalso
      have hdeq : deriv W 0 = deriv (hjbValueDerivNeg f g q r) 0 := hN.deriv_eq
      rw [(hasDerivAt_hjbValueDerivNeg_zero r hf0 hq0 hq1 hg0' hf hg hq).deriv] at hdeq
      linarith [(riccatiRootPos_pos_and_riccatiRootNeg_neg (f := f) (g := g) (q := q)
        hr hq2 hg0).2]

/-- Everywhere `0 ≤ q x`, `0 ≤ x * hjbValueDeriv f g q r x`. -/
theorem mul_hjbValueDeriv_nonneg {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) (hq : DifferentiableAt ℝ q 0)
    {x : ℝ} (hqx : 0 ≤ q x) :
    0 ≤ x * hjbValueDeriv f g q r x := by
  have hsq : f x ^ 2 ≤ (x * Real.sqrt (carlemanL f g q r x)) ^ 2 := by
    rw [sq_carlemanL_root_eq hr hf0 hq0 hq1 hf hg hq hqx]
    have hnonneg : 0 ≤ r⁻¹ * q x * g x ^ 2 := by positivity
    linarith
  have habs : |f x| ≤ |x * Real.sqrt (carlemanL f g q r x)| := sq_le_sq.1 hsq
  have hLnonneg : 0 ≤ Real.sqrt (carlemanL f g q r x) := Real.sqrt_nonneg _
  have hmul : 0 ≤ x * f x + x ^ 2 * Real.sqrt (carlemanL f g q r x) := by
    have h1 : |x * f x| ≤ x ^ 2 * Real.sqrt (carlemanL f g q r x) := by
      rw [abs_mul]
      calc |x| * |f x| ≤ |x| * |x * Real.sqrt (carlemanL f g q r x)| :=
          mul_le_mul_of_nonneg_left habs (abs_nonneg x)
        _ = |x| * (|x| * Real.sqrt (carlemanL f g q r x)) := by
          rw [abs_mul, abs_of_nonneg hLnonneg]
        _ = x ^ 2 * Real.sqrt (carlemanL f g q r x) := by rw [← mul_assoc, ← abs_mul, ← sq, abs_sq]
    linarith [neg_abs_le (x * f x)]
  rw [hjbValueDeriv_def]
  have hfrac :
      x * (2 * r * (f x + x * Real.sqrt (carlemanL f g q r x)) / g x ^ 2) =
        2 * r * (x * f x + x ^ 2 * Real.sqrt (carlemanL f g q r x)) / g x ^ 2 := by ring
  rw [hfrac]
  exact div_nonneg (mul_nonneg (by linarith) hmul) (sq_nonneg _)

/-- Continuity of `hjbValueDeriv f g q r` on any set where `f, g, q` are continuous and `g ≠ 0`
(assuming `f, g, q` analytic at `0`). -/
theorem continuousOn_hjbValueDeriv {f g q : ℝ → ℝ} (r : ℝ)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf_an : AnalyticAt ℝ f 0) (hg_an : AnalyticAt ℝ g 0) (hq_an : AnalyticAt ℝ q 0)
    {s : Set ℝ} (hf_c : ContinuousOn f s) (hg_c : ContinuousOn g s) (hq_c : ContinuousOn q s)
    (hg_ne : ∀ y ∈ s, g y ≠ 0) :
    ContinuousOn (hjbValueDeriv f g q r) s := by
  have hL_c := continuousOn_carlemanL r hf0 hq0 hq1 hf_an hg_an hq_an hf_c hg_c hq_c
  have hdef : hjbValueDeriv f g q r =
      fun x ↦ 2 * r * (f x + x * Real.sqrt (carlemanL f g q r x)) / g x ^ 2 :=
    funext (hjbValueDeriv_def f g q r)
  rw [hdef]
  fun_prop (disch := intro y hy; exact pow_ne_zero 2 (hg_ne y hy))

end ClosedForm

end Papers.arxiv_2610_04873
