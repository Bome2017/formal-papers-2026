module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Rayan Chouity, Charbel Hannoun, Jihad Fahs, Ibrahim Abou-Faycal,
  "On Linear Estimators for some Stable Vectors",
  arXiv:2601.09554 (v1), https://arxiv.org/abs/2601.09554.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2601_09554/README.md for full attribution and scope. -/

public import Papers.arxiv_2601_09554.LinearMixDefs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Stable.Support
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Fourier-Domain Conditional Expectation and Leibniz Differentiation for Linear-Mix Stable Models

This module establishes the Fourier-domain analytic machinery for the linear-mix symmetric
`α`-stable (`SαS`) vector model `(X, Y)` from Section III-A and Appendix A of Chouity, Hannoun,
Fahs, and Abou-Faycal, *On Linear Estimators for some Stable Vectors* (`arXiv:2601.09554v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_09554.linearMixFourierG`,
  `Papers.arxiv_2601_09554.linearMixFourierI`,
  `Papers.arxiv_2601_09554.linearMixFourierH`: the Fourier inversion integrand `g(t, s, y)`,
  integral `I(t, y)`, and logarithmic `t`-derivative multiplier `h(t, s)`.
* `Papers.arxiv_2601_09554.hasDerivAt_linearMixFourierG`,
  `Papers.arxiv_2601_09554.integrable_linearMixFourierHG_zero`: pointwise `t`-derivative
  `∂g/∂t = h * g` and `L¹(ℝ)` integrability at `t = 0` for all `0 < α`.
* `Papers.arxiv_2601_09554.hasDerivAt_linearMixFourierI_zero`: rigorous Leibniz
  differentiation under the integral sign `∂I/∂t(0, y) = ∫ s, h(0, s) g(0, s, y)` for all
  `0 < α`.
* `Papers.arxiv_2601_09554.integral_Ioi_exp_neg_rpow_mul_cos`,
  `Papers.arxiv_2601_09554.integral_Ioi_rpow_exp_neg_rpow_mul_sin`,
  `Papers.arxiv_2601_09554.abs_mul_stablePDFReal_le`: half-line Fourier cosine and sine
  integration-by-parts identities and the universal tail bound `|y| * p_Y(y) ≤ π⁻¹` for
  `α ∈ Ioc 0 2`.
* `Papers.arxiv_2601_09554.integral_linearMixFourierHG_zero_eq_Ioi`,
  `Papers.arxiv_2601_09554.integral_linearMixFourierHG_zero_eq`,
  `Papers.arxiv_2601_09554.linearMix_fourier_condExp_eq`,
  `Papers.arxiv_2601_09554.hasDerivAt_linearMixFourierI_zero_eq`: closed-form evaluation of
  `∂I/∂t(0, y)` and the Fourier-domain conditional expectation identity for all `α ∈ Ioc 0 2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Complex Filter
open scoped NNReal ENNReal Real Topology

namespace Papers.arxiv_2601_09554

section FourierIntegrandDefs

/-- The Fourier inversion integrand `g(t, s, y) = ϕ_{X,Y}(t, s) * exp(-i s y)`. -/
def linearMixFourierG (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (t s y : ℝ) : ℂ :=
  linearMixJointCharFun α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s *
    Complex.exp (-(((s * y : ℝ) : ℂ) * Complex.I))

theorem linearMixFourierG_def (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ =
      fun t s y ↦ linearMixJointCharFun α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s *
        Complex.exp (-(((s * y : ℝ) : ℂ) * Complex.I)) := by rfl

@[simp, grind =]
theorem linearMixFourierG_apply (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (t s y : ℝ) :
    linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s y =
      linearMixJointCharFun α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s *
        Complex.exp (-(((s * y : ℝ) : ℂ) * Complex.I)) := by rfl

/-- At `(t, s) = (0, 0)`, the Fourier inversion integrand satisfies `g(0, 0, y) = 1`. -/
theorem linearMixFourierG_zero_zero {α : ℝ} (hα : 0 < α) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (γ₁ γ₂ : ℝ≥0) (y : ℝ) :
    linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 0 y = 1 := by
  simp [linearMixFourierG_apply, linearMixJointCharFun_apply, Real.zero_rpow hα.ne']

/-- The Fourier inversion integral `I(t, y) = ∫ s, ϕ_{X,Y}(t, s) * exp(-i s y)` whose ratio
`(2π p_Y(y))⁻¹ I(t, y)` represents the conditional characteristic function `ϕ_{X|Y}(t, y)`. -/
def linearMixFourierI (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (t y : ℝ) : ℂ :=
  ∫ s : ℝ, linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s y

theorem linearMixFourierI_def (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    linearMixFourierI α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ =
      fun t y ↦ ∫ s : ℝ, linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s y := by rfl

@[simp, grind =]
theorem linearMixFourierI_apply (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (t y : ℝ) :
    linearMixFourierI α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t y =
      ∫ s : ℝ, linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s y := by rfl

/-- The logarithmic `t`-derivative multiplier
`h(t, s) = α (γ₁ |a₂₁|) ^ α k₁ sgn(s - k₁ t) |s - k₁ t| ^ (α - 1) +
           α (γ₂ |a₂₂|) ^ α k₂ sgn(s - k₂ t) |s - k₂ t| ^ (α - 1)`
with `k₁ = -a₁₁ / a₂₁` and `k₂ = -a₁₂ / a₂₂`, satisfying `∂g/∂t(t, s, y) = h(t, s) g(t, s, y)`. -/
def linearMixFourierH (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (t s : ℝ) : ℝ :=
  α * ((γ₁ : ℝ) * |a₂₁|) ^ α * (-a₁₁ / a₂₁) *
      Real.sign (s - (-a₁₁ / a₂₁) * t) * |s - (-a₁₁ / a₂₁) * t| ^ (α - 1) +
    α * ((γ₂ : ℝ) * |a₂₂|) ^ α * (-a₁₂ / a₂₂) *
      Real.sign (s - (-a₁₂ / a₂₂) * t) * |s - (-a₁₂ / a₂₂) * t| ^ (α - 1)

theorem linearMixFourierH_def (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    linearMixFourierH α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ =
      fun t s ↦
        α * ((γ₁ : ℝ) * |a₂₁|) ^ α * (-a₁₁ / a₂₁) *
            Real.sign (s - (-a₁₁ / a₂₁) * t) * |s - (-a₁₁ / a₂₁) * t| ^ (α - 1) +
          α * ((γ₂ : ℝ) * |a₂₂|) ^ α * (-a₁₂ / a₂₂) *
            Real.sign (s - (-a₁₂ / a₂₂) * t) * |s - (-a₁₂ / a₂₂) * t| ^ (α - 1) := by rfl

@[simp, grind =]
theorem linearMixFourierH_apply (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (t s : ℝ) :
    linearMixFourierH α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s =
      α * ((γ₁ : ℝ) * |a₂₁|) ^ α * (-a₁₁ / a₂₁) *
          Real.sign (s - (-a₁₁ / a₂₁) * t) * |s - (-a₁₁ / a₂₁) * t| ^ (α - 1) +
        α * ((γ₂ : ℝ) * |a₂₂|) ^ α * (-a₁₂ / a₂₂) *
          Real.sign (s - (-a₁₂ / a₂₂) * t) * |s - (-a₁₂ / a₂₂) * t| ^ (α - 1) := by rfl

/-- At `t = 0`, `linearMixFourierH` factors as
`α * ((-a₁₁ / a₂₁) * (γ₁ * |a₂₁|) ^ α + (-a₁₂ / a₂₂) * (γ₂ * |a₂₂|) ^ α) *
  sgn(s) * |s| ^ (α - 1)`. -/
theorem linearMixFourierH_zero_left (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (s : ℝ) :
    linearMixFourierH α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s =
      α * (((-a₁₁ / a₂₁) * ((γ₁ : ℝ) * |a₂₁|) ^ α +
        (-a₁₂ / a₂₂) * ((γ₂ : ℝ) * |a₂₂|) ^ α)) * Real.sign s * |s| ^ (α - 1) := by
  simp only [linearMixFourierH_apply, mul_zero, sub_zero]
  ring

end FourierIntegrandDefs

section PointwiseDerivativeAndIntegrability

private theorem hasDerivAt_abs_rpow (α : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ α) (α * Real.sign u * |u| ^ (α - 1)) u := by
  rcases lt_or_gt_of_ne hu with h | h
  · have hsub : 0 < 0 - u := sub_pos.mpr h
    have h1 : HasDerivAt (fun y : ℝ ↦ (0 - y) ^ α) (-α * (0 - u) ^ (α - 1)) u := by
      simpa only [neg_mul, one_mul, id_eq] using
        ((hasDerivAt_id u).const_sub 0).rpow_const (p := α) (Or.inl hsub.ne')
    have heq : α * Real.sign u * |u| ^ (α - 1) = -α * (0 - u) ^ (α - 1) := by
      rw [Real.sign_of_neg h, abs_of_neg h, zero_sub]
      ring
    rw [heq]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y (hy : y < 0)
    rw [abs_of_neg hy, zero_sub]
  · have h1 : HasDerivAt (fun y : ℝ ↦ y ^ α) (α * u ^ (α - 1)) u := by
      simpa only [one_mul, id_eq] using
        (hasDerivAt_id u).rpow_const (p := α) (Or.inl h.ne')
    have heq : α * Real.sign u * |u| ^ (α - 1) = α * u ^ (α - 1) := by
      rw [Real.sign_of_pos h, abs_of_pos h]
      ring
    rw [heq]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y (hy : 0 < y)
    rw [abs_of_pos hy]

private theorem hasDerivAt_abs_sub_mul_rpow (α s k t : ℝ) (h : s ≠ k * t) :
    HasDerivAt (fun t' : ℝ ↦ |s - k * t'| ^ α)
      (-(α * k * Real.sign (s - k * t) * |s - k * t| ^ (α - 1))) t := by
  have hsub : s - k * t ≠ 0 := sub_ne_zero.mpr h
  have hlin : HasDerivAt (fun t' : ℝ ↦ s - k * t') (-k) t := by
    simpa using ((hasDerivAt_id t).const_mul k).const_sub s
  have hcomp := (hasDerivAt_abs_rpow α hsub).scomp t hlin
  simpa only [smul_eq_mul, Function.comp_def,
    show (-k) * (α * Real.sign (s - k * t) * |s - k * t| ^ (α - 1)) =
      -(α * k * Real.sign (s - k * t) * |s - k * t| ^ (α - 1)) by ring] using hcomp

/-- Pointwise `t`-derivative of the Fourier inversion integrand `g(t, s, y)` away from the two
singular rays `s = (-a₁₁ / a₂₁) * t` and `s = (-a₁₂ / a₂₂) * t`:
`∂g/∂t(t, s, y) = h(t, s) * g(t, s, y)`. -/
theorem hasDerivAt_linearMixFourierG (α : ℝ) {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) (γ₁ γ₂ : ℝ≥0) {t s : ℝ}
    (hs₁ : s ≠ (-a₁₁ / a₂₁) * t) (hs₂ : s ≠ (-a₁₂ / a₂₂) * t) (y : ℝ) :
    HasDerivAt (fun t' ↦ linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t' s y)
      ((linearMixFourierH α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s : ℂ) *
        linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s y) t := by
  set k₁ := -a₁₁ / a₂₁
  set k₂ := -a₁₂ / a₂₂
  set w₁ := ((γ₁ : ℝ) * |a₂₁|) ^ α
  set w₂ := ((γ₂ : ℝ) * |a₂₂|) ^ α
  have hfun : (fun t' ↦ linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t' s y) =
      fun t' ↦ Complex.exp (((-(w₁ * |s - k₁ * t'| ^ α + w₂ * |s - k₂ * t'| ^ α) : ℝ) : ℂ)) *
        Complex.exp (-(((s * y : ℝ) : ℂ) * Complex.I)) := by
    ext t'
    rw [linearMixFourierG_apply, linearMixJointCharFun_eq_factored ha₂₁ ha₂₂, Complex.ofReal_neg]
  have hd_real : HasDerivAt
      (fun t' : ℝ ↦ -(w₁ * |s - k₁ * t'| ^ α + w₂ * |s - k₂ * t'| ^ α))
      (linearMixFourierH α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s) t := by
    have h₁ := (hasDerivAt_abs_sub_mul_rpow α s k₁ t hs₁).const_mul w₁
    have h₂ := (hasDerivAt_abs_sub_mul_rpow α s k₂ t hs₂).const_mul w₂
    convert (h₁.add h₂).neg using 1
    rw [linearMixFourierH_apply]
    ring
  have hd_cexp : HasDerivAt
      (fun t' : ℝ ↦ Complex.exp (((-(w₁ * |s - k₁ * t'| ^ α + w₂ * |s - k₂ * t'| ^ α) : ℝ) : ℂ)))
      (Complex.exp (((-(w₁ * |s - k₁ * t| ^ α + w₂ * |s - k₂ * t| ^ α) : ℝ) : ℂ)) *
        (linearMixFourierH α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s : ℂ)) t :=
    hd_real.ofReal_comp.cexp
  rw [hfun]
  convert hd_cexp.mul_const (Complex.exp (-(((s * y : ℝ) : ℂ) * Complex.I))) using 1
  rw [linearMixFourierG_apply, linearMixJointCharFun_eq_factored ha₂₁ ha₂₂, Complex.ofReal_neg]
  ring

private theorem integrable_abs_rpow_sub_one_mul_exp_neg_rpow {α : ℝ} (hα : 0 < α)
    {s : ℝ≥0} (hs : 0 < s) :
    Integrable (fun u : ℝ ↦ |u| ^ (α - 1) * Real.exp (-((s : ℝ) ^ α * |u| ^ α))) := by
  have h0 : Integrable (fun u : ℝ ↦ |u| ^ (α - 1) * Real.exp (-|u| ^ α)) :=
    (integrable_abs_rpow_mul_exp_neg_abs_rpow_iff hα).mpr (by linarith)
  have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  have h1 : Integrable (fun u : ℝ ↦ |(s : ℝ) * u| ^ (α - 1) * Real.exp (-|(s : ℝ) * u| ^ α)) :=
    h0.comp_mul_left' hs_pos.ne'
  have h2 := h1.const_mul ((s : ℝ) ^ (-(α - 1)))
  refine h2.congr (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [abs_mul, abs_of_pos hs_pos, Real.mul_rpow hs_pos.le (abs_nonneg u),
    Real.mul_rpow hs_pos.le (abs_nonneg u), ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero, one_mul]

private theorem integrable_exp_neg_mul_abs_rpow {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    Integrable (fun u : ℝ ↦ Real.exp (-(w * |u| ^ α))) := by
  have h0 : Integrable (fun u : ℝ ↦ Real.exp (-|u| ^ α)) := by
    simpa only [Real.rpow_zero, one_mul] using
      (integrable_abs_rpow_mul_exp_neg_abs_rpow_iff hα (q := 0)).mpr (by norm_num)
  have hc_pos : 0 < w ^ α⁻¹ := Real.rpow_pos_of_pos hw _
  refine (h0.comp_mul_left' hc_pos.ne').congr (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg u),
    ← Real.rpow_mul hw.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]

/-- For `0 < α`, `a₂₁ ≠ 0`, and `0 < γ₁`, the derivative integrand
`s ↦ h(0, s) * g(0, s, y)` at `t = 0` is Lebesgue integrable on `ℝ` for every `y : ℝ`. -/
theorem integrable_linearMixFourierHG_zero {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα : 0 < α)
    (ha₂₁ : a₂₁ ≠ 0) {γ₁ : ℝ≥0} (hγ₁ : 0 < γ₁) (γ₂ : ℝ≥0) (y : ℝ) :
    Integrable (fun s : ℝ ↦ (linearMixFourierH α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s : ℂ) *
      linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s y) := by
  set c := (-a₁₁ / a₂₁) * ((γ₁ : ℝ) * |a₂₁|) ^ α + (-a₁₂ / a₂₂) * ((γ₂ : ℝ) * |a₂₂|) ^ α
  set s_Y := linearMixScale α a₂₁ a₂₂ γ₁ γ₂
  have hs_Y : 0 < s_Y := linearMixScale_pos hα ha₂₁ hγ₁ γ₂
  have hbound : Integrable (fun s : ℝ ↦ |α * c| *
      (|s| ^ (α - 1) * Real.exp (-((s_Y : ℝ) ^ α * |s| ^ α)))) :=
    (integrable_abs_rpow_sub_one_mul_exp_neg_rpow hα hs_Y).const_mul |α * c|
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ (linearMixFourierH α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s : ℂ) *
        linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s y) volume := by
    have hm : Measurable (fun s : ℝ ↦ (linearMixFourierH α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s : ℂ) *
        linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s y) := by
      rw [linearMixFourierH_def, linearMixFourierG_def, linearMixJointCharFun_def]
      fun_prop
    exact hm.aestronglyMeasurable
  refine hbound.mono' hmeas (ae_of_all _ fun s ↦ ?_)
  rw [linearMixFourierH_zero_left, linearMixFourierG_apply,
    linearMixJointCharFun_zero_left hα, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hnorm_cexp : ‖Complex.exp (-(((s * y : ℝ) : ℂ) * Complex.I))‖ = 1 := by
    rw [← neg_mul, ← Complex.ofReal_neg]
    exact Complex.norm_exp_ofReal_mul_I (-(s * y))
  rw [hnorm_cexp, mul_one]
  have hsign : |Real.sign s| ≤ 1 := by
    rcases Real.sign_apply_eq s with h | h | h <;> simp [h]
  have hrpow : 0 ≤ |s| ^ (α - 1) := Real.rpow_nonneg (abs_nonneg s) _
  rw [abs_mul, abs_mul, abs_of_nonneg hrpow]
  calc |α * c| * |Real.sign s| * |s| ^ (α - 1) * Real.exp (-((s_Y : ℝ) ^ α * |s| ^ α))
      ≤ |α * c| * 1 * |s| ^ (α - 1) * Real.exp (-((s_Y : ℝ) ^ α * |s| ^ α)) := by gcongr
    _ = |α * c| * (|s| ^ (α - 1) * Real.exp (-((s_Y : ℝ) ^ α * |s| ^ α))) := by ring

end PointwiseDerivativeAndIntegrability

section LeibnizDerivativeAtZero

private theorem abs_exp_neg_sub_exp_neg_le_aux {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ b - a := by
  have hexp_le : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hab)
  rw [abs_of_nonneg (sub_nonneg.mpr hexp_le)]
  have h1 : 1 - Real.exp (a - b) ≤ b - a := by linarith [Real.add_one_le_exp (a - b)]
  have hexp_a_le : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hexp_a_pos : 0 ≤ Real.exp (-a) := (Real.exp_pos (-a)).le
  calc Real.exp (-a) - Real.exp (-b)
      = Real.exp (-a) * (1 - Real.exp (a - b)) := by
          rw [mul_sub, mul_one, ← Real.exp_add]
          ring_nf
    _ ≤ Real.exp (-a) * (b - a) := mul_le_mul_of_nonneg_left h1 hexp_a_pos
    _ ≤ 1 * (b - a) := mul_le_mul_of_nonneg_right hexp_a_le (sub_nonneg.mpr hab)
    _ = b - a := one_mul _

private theorem abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact abs_exp_neg_sub_exp_neg_le_aux ha hab
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact abs_exp_neg_sub_exp_neg_le_aux hb hba

private theorem abs_sub_rpow_sub_abs_rpow_le {α : ℝ} (hα : 0 < α) (s x : ℝ)
    (hs : |s| ≤ 2 * |x|) :
    |(|s - x| ^ α - |s| ^ α)| ≤ max 1 (α * (3 : ℝ) ^ (α - 1)) * |x| ^ α := by
  rcases le_or_gt α 1 with hα1 | hα1
  · have h1 : |s - x| ^ α ≤ |s| ^ α + |x| ^ α := by
      calc |s - x| ^ α
          ≤ (|s| + |x|) ^ α :=
            Real.rpow_le_rpow (abs_nonneg _) (abs_sub s x) hα.le
        _ ≤ |s| ^ α + |x| ^ α :=
            Real.rpow_add_le_add_rpow (abs_nonneg s) (abs_nonneg x) hα.le hα1
    have h2 : |s| ^ α ≤ |s - x| ^ α + |x| ^ α := by
      have hs_eq : |s| ≤ |s - x| + |x| := by
        calc |s| = |(s - x) + x| := by ring_nf
          _ ≤ |s - x| + |x| := abs_add_le _ _
      calc |s| ^ α
          ≤ (|s - x| + |x|) ^ α := Real.rpow_le_rpow (abs_nonneg _) hs_eq hα.le
        _ ≤ |s - x| ^ α + |x| ^ α :=
            Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg x) hα.le hα1
    have habs : |(|s - x| ^ α - |s| ^ α)| ≤ |x| ^ α :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc |(|s - x| ^ α - |s| ^ α)|
        ≤ 1 * |x| ^ α := by simpa only [one_mul] using habs
      _ ≤ max 1 (α * (3 : ℝ) ^ (α - 1)) * |x| ^ α :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg x) _)
  · have hu_mem : |s| ∈ Icc 0 (3 * |x|) := by
      refine ⟨abs_nonneg s, ?_⟩
      linarith [abs_nonneg x]
    have hv_mem : |s - x| ∈ Icc 0 (3 * |x|) := by
      refine ⟨abs_nonneg _, ?_⟩
      calc |s - x| ≤ |s| + |x| := abs_sub s x
        _ ≤ 2 * |x| + |x| := by gcongr
        _ = 3 * |x| := by ring
    have hd : ∀ u ∈ Icc (0 : ℝ) (3 * |x|),
        HasDerivWithinAt (fun r : ℝ ↦ r ^ α) (α * u ^ (α - 1)) (Icc 0 (3 * |x|)) u := by
      intro u _
      exact (Real.hasDerivAt_rpow_const (Or.inr hα1.le)).hasDerivWithinAt
    have hbound : ∀ u ∈ Icc (0 : ℝ) (3 * |x|),
        ‖α * u ^ (α - 1)‖ ≤ α * (3 * |x|) ^ (α - 1) := by
      intro u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hα,
        abs_of_nonneg (Real.rpow_nonneg hu.1 _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hu.1 hu.2 (sub_nonneg.mpr hα1.le)) hα.le
    have hmvt := (convex_Icc (0 : ℝ) (3 * |x|)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd hbound hu_mem hv_mem
    have hdiff : ‖|s - x| - |s|‖ ≤ |x| := by
      rw [Real.norm_eq_abs]
      calc |(|s - x| - |s|)| ≤ |(s - x) - s| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |-x| := by ring_nf
        _ = |x| := abs_neg x
    have hmul_eq : α * (3 * |x|) ^ (α - 1) * |x| = α * (3 : ℝ) ^ (α - 1) * |x| ^ α := by
      rcases eq_or_ne |x| 0 with hx0 | hx0
      · have hα_ne : α ≠ 0 := hα.ne'
        have hα1_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1.ne'
        simp [hx0, Real.zero_rpow hα_ne, Real.zero_rpow hα1_ne]
      · have hx_pos : 0 < |x| := lt_of_le_of_ne (abs_nonneg x) (Ne.symm hx0)
        rw [Real.mul_rpow (by positivity) (abs_nonneg x)]
        have hp : |x| ^ (α - 1) * |x| = |x| ^ α := by
          conv_rhs => rw [← sub_add_cancel α 1]
          rw [Real.rpow_add hx_pos, Real.rpow_one]
        calc α * ((3 : ℝ) ^ (α - 1) * |x| ^ (α - 1)) * |x|
            = α * (3 : ℝ) ^ (α - 1) * (|x| ^ (α - 1) * |x|) := by ring
          _ = α * (3 : ℝ) ^ (α - 1) * |x| ^ α := by rw [hp]
    calc |(|s - x| ^ α - |s| ^ α)|
        = ‖|s - x| ^ α - |s| ^ α‖ := (Real.norm_eq_abs _).symm
      _ ≤ α * (3 * |x|) ^ (α - 1) * ‖|s - x| - |s|‖ := hmvt
      _ ≤ α * (3 * |x|) ^ (α - 1) * |x| :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = α * (3 : ℝ) ^ (α - 1) * |x| ^ α := hmul_eq
      _ ≤ max 1 (α * (3 : ℝ) ^ (α - 1)) * |x| ^ α :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg x) _)

private theorem norm_setIntegral_exp_neg_sub_le {α w k : ℝ} (hα : 0 < α) (hw : 0 < w)
    {b : ℝ → ℝ → ℂ} (hb : ∀ t s, ‖b t s‖ ≤ 1) {t : ℝ} (ht : t ≠ 0) :
    ‖∫ s in Icc (-(2 * |k * t|)) (2 * |k * t|), b t s *
        (((Real.exp (-(w * |s - k * t| ^ α)) - Real.exp (-(w * |s| ^ α))) / t : ℝ) : ℂ)‖ ≤
      4 * w * max 1 (α * (3 : ℝ) ^ (α - 1)) * |k| ^ (1 + α) * |t| ^ α := by
  set C := max 1 (α * (3 : ℝ) ^ (α - 1))
  set S := Icc (-(2 * |k * t|)) (2 * |k * t|)
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  have hM : ∀ s ∈ S,
      ‖b t s * (((Real.exp (-(w * |s - k * t| ^ α)) -
        Real.exp (-(w * |s| ^ α))) / t : ℝ) : ℂ)‖ ≤
        w * C * |k * t| ^ α / |t| := by
    intro s hs
    have hs_abs : |s| ≤ 2 * |k * t| := abs_le.mpr hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div]
    have hexp : |Real.exp (-(w * |s - k * t| ^ α)) - Real.exp (-(w * |s| ^ α))| ≤
        w * C * |k * t| ^ α := by
      calc |Real.exp (-(w * |s - k * t| ^ α)) - Real.exp (-(w * |s| ^ α))|
          ≤ |w * |s - k * t| ^ α - w * |s| ^ α| :=
            abs_exp_neg_sub_exp_neg_le (by positivity) (by positivity)
        _ = w * |(|s - k * t| ^ α - |s| ^ α)| := by
            rw [← mul_sub, abs_mul, abs_of_pos hw]
        _ ≤ w * (C * |k * t| ^ α) :=
            mul_le_mul_of_nonneg_left (abs_sub_rpow_sub_abs_rpow_le hα s (k * t) hs_abs) hw.le
        _ = w * C * |k * t| ^ α := by ring
    calc ‖b t s‖ * (|Real.exp (-(w * |s - k * t| ^ α)) - Real.exp (-(w * |s| ^ α))| / |t|)
        ≤ 1 * ((w * C * |k * t| ^ α) / |t|) := by gcongr; exact hb t s
      _ = w * C * |k * t| ^ α / |t| := one_mul _
  have hle := norm_setIntegral_le_of_norm_le_const (μ := volume) (measure_Icc_lt_top) hM
  have hvol : volume.real S = 4 * |k * t| := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [abs_nonneg (k * t)])]
    ring
  change _ ≤ _ * volume.real S at hle
  rw [hvol] at hle
  have hrpow_kt : |k * t| ^ α = |k| ^ α * |t| ^ α := by
    rw [abs_mul, Real.mul_rpow (abs_nonneg k) (abs_nonneg t)]
  have hrpow_k : |k| * |k| ^ α = |k| ^ (1 + α) := by
    rcases eq_or_ne |k| 0 with hk0 | hk0
    · have h1α : 1 + α ≠ 0 := by linarith
      simp [hk0, Real.zero_rpow h1α]
    · have hk_pos : 0 < |k| := lt_of_le_of_ne (abs_nonneg k) (Ne.symm hk0)
      conv_lhs => arg 1; rw [← Real.rpow_one |k|]
      rw [← Real.rpow_add hk_pos]
  calc ‖∫ s in S, b t s * (((Real.exp (-(w * |s - k * t| ^ α)) -
          Real.exp (-(w * |s| ^ α))) / t : ℝ) : ℂ)‖
      ≤ (w * C * |k * t| ^ α / |t|) * (4 * |k * t|) := hle
    _ = 4 * w * C * (|k| * |k| ^ α) * (|t| / |t|) * |t| ^ α := by
        rw [hrpow_kt, abs_mul]; ring
    _ = 4 * w * C * |k| ^ (1 + α) * |t| ^ α := by
        rw [hrpow_k, div_self ht_pos.ne', mul_one]

private theorem abs_exp_neg_sub_div_le_of_not_mem_Icc {α w k : ℝ} (hα : 0 < α) (hw : 0 < w)
    {t s : ℝ} (ht : t ≠ 0) (hs : s ∉ Icc (-(2 * |k * t|)) (2 * |k * t|)) :
    |(Real.exp (-(w * |s - k * t| ^ α)) - Real.exp (-(w * |s| ^ α))) / t| ≤
      α * w * |k| * max ((1 / 2 : ℝ) ^ (α - 1)) ((3 / 2 : ℝ) ^ (α - 1)) *
        |s| ^ (α - 1) * Real.exp (-(w * (1 / 2 : ℝ) ^ α * |s| ^ α)) := by
  have hs_gt : 2 * |k * t| < |s| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with h | h
    · have hs_neg : s < 0 := by linarith [abs_nonneg (k * t)]
      rw [abs_of_neg hs_neg]
      linarith
    · have hs_pos : 0 < s := by linarith [abs_nonneg (k * t)]
      rw [abs_of_pos hs_pos]
      exact h
  have hs_pos : 0 < |s| := by linarith [abs_nonneg (k * t)]
  set M := max ((1 / 2 : ℝ) ^ (α - 1)) ((3 / 2 : ℝ) ^ (α - 1))
  let φ : ℝ → ℝ := fun u ↦ Real.exp (-(w * |u| ^ α))
  have hd : ∀ ξ ∈ uIcc s (s - k * t),
      HasDerivWithinAt φ
        (-(w * (α * Real.sign ξ * |ξ| ^ (α - 1))) * Real.exp (-(w * |ξ| ^ α)))
        (uIcc s (s - k * t)) ξ := by
    intro ξ hξ
    have hξ_diff : |ξ - s| ≤ |k * t| := by
      rcases mem_uIcc.mp hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith [neg_le_abs (k * t)]
      · rw [abs_of_nonpos (sub_nonpos.mpr h2)]
        linarith [le_abs_self (k * t)]
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      rw [h0, zero_sub, abs_neg] at hξ_diff
      linarith
    have h1 : HasDerivAt (fun u : ℝ ↦ -(w * |u| ^ α))
        (-(w * (α * Real.sign ξ * |ξ| ^ (α - 1)))) ξ :=
      ((hasDerivAt_abs_rpow α hξ_ne).const_mul w).neg
    convert h1.exp.hasDerivWithinAt using 1
    ring
  have hbound : ∀ ξ ∈ uIcc s (s - k * t),
      ‖-(w * (α * Real.sign ξ * |ξ| ^ (α - 1))) * Real.exp (-(w * |ξ| ^ α))‖ ≤
        α * w * M * |s| ^ (α - 1) * Real.exp (-(w * (1 / 2 : ℝ) ^ α * |s| ^ α)) := by
    intro ξ hξ
    have hξ_diff : |ξ - s| ≤ |k * t| := by
      rcases mem_uIcc.mp hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith [neg_le_abs (k * t)]
      · rw [abs_of_nonpos (sub_nonpos.mpr h2)]
        linarith [le_abs_self (k * t)]
    have hξ_lower : |s| / 2 ≤ |ξ| := by
      have htri : |s| ≤ |ξ| + |ξ - s| := by
        calc |s| = |ξ - (ξ - s)| := by ring_nf
          _ ≤ |ξ| + |ξ - s| := abs_sub _ _
      linarith
    have hξ_upper : |ξ| ≤ 3 * |s| / 2 := by
      have htri : |ξ| ≤ |s| + |ξ - s| := by
        calc |ξ| = |s + (ξ - s)| := by ring_nf
          _ ≤ |s| + |ξ - s| := abs_add_le _ _
      linarith
    have hrpow_le : |ξ| ^ (α - 1) ≤ M * |s| ^ (α - 1) := by
      rcases le_total 1 α with hα1 | hα1
      · have hsub_nonneg : 0 ≤ α - 1 := sub_nonneg.mpr hα1
        calc |ξ| ^ (α - 1)
            ≤ (3 * |s| / 2) ^ (α - 1) := Real.rpow_le_rpow (abs_nonneg _) hξ_upper hsub_nonneg
          _ = ((3 / 2 : ℝ) * |s|) ^ (α - 1) := by ring_nf
          _ = (3 / 2 : ℝ) ^ (α - 1) * |s| ^ (α - 1) :=
              Real.mul_rpow (by norm_num) (abs_nonneg s)
          _ ≤ M * |s| ^ (α - 1) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg s) _)
      · have hsub_nonpos : α - 1 ≤ 0 := sub_nonpos.mpr hα1
        have hs2_pos : 0 < |s| / 2 := by positivity
        calc |ξ| ^ (α - 1)
            ≤ (|s| / 2) ^ (α - 1) :=
              Real.rpow_le_rpow_of_nonpos hs2_pos hξ_lower hsub_nonpos
          _ = ((1 / 2 : ℝ) * |s|) ^ (α - 1) := by ring_nf
          _ = (1 / 2 : ℝ) ^ (α - 1) * |s| ^ (α - 1) :=
              Real.mul_rpow (by norm_num) (abs_nonneg s)
          _ ≤ M * |s| ^ (α - 1) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg s) _)
    have hexp_le : Real.exp (-(w * |ξ| ^ α)) ≤ Real.exp (-(w * (1 / 2 : ℝ) ^ α * |s| ^ α)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_le_neg_iff]
      have hp : (1 / 2 : ℝ) ^ α * |s| ^ α ≤ |ξ| ^ α := by
        calc (1 / 2 : ℝ) ^ α * |s| ^ α
            = ((1 / 2 : ℝ) * |s|) ^ α := (Real.mul_rpow (by norm_num) (abs_nonneg s)).symm
          _ = (|s| / 2) ^ α := by ring_nf
          _ ≤ |ξ| ^ α := Real.rpow_le_rpow (by positivity) hξ_lower hα.le
      nlinarith
    have hsign : |Real.sign ξ| ≤ 1 := by
      rcases Real.sign_apply_eq ξ with h | h | h <;> simp [h]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hw,
      abs_of_pos hα, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _),
      abs_of_pos (Real.exp_pos _)]
    calc w * (α * |Real.sign ξ| * |ξ| ^ (α - 1)) * Real.exp (-(w * |ξ| ^ α))
        ≤ w * (α * 1 * (M * |s| ^ (α - 1))) * Real.exp (-(w * (1 / 2 : ℝ) ^ α * |s| ^ α)) := by
          gcongr
      _ = α * w * M * |s| ^ (α - 1) * Real.exp (-(w * (1 / 2 : ℝ) ^ α * |s| ^ α)) := by ring
  have hmvt := (convex_uIcc s (s - k * t)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hbound left_mem_uIcc right_mem_uIcc
  have hsub_eq : ‖(s - k * t) - s‖ = |k| * |t| := by
    rw [Real.norm_eq_abs, show (s - k * t) - s = -(k * t) by ring, abs_neg, abs_mul]
  rw [hsub_eq] at hmvt
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  rw [abs_div, ← Real.norm_eq_abs (φ (s - k * t) - φ s)]
  calc ‖φ (s - k * t) - φ s‖ / |t|
      ≤ (α * w * M * |s| ^ (α - 1) * Real.exp (-(w * (1 / 2 : ℝ) ^ α * |s| ^ α)) *
          (|k| * |t|)) / |t| :=
        div_le_div_of_nonneg_right hmvt ht_pos.le
    _ = α * w * |k| * M * |s| ^ (α - 1) * Real.exp (-(w * (1 / 2 : ℝ) ^ α * |s| ^ α)) := by
        field_simp [ht_pos.ne']

private theorem tendsto_integral_single_factor {α w k : ℝ} (hα : 0 < α) (hw : 0 < w)
    {b : ℝ → ℝ → ℂ} {b₀ : ℝ → ℂ}
    (hb_bound : ∀ t s, ‖b t s‖ ≤ 1) (hb_meas : ∀ t, Measurable (b t))
    (hb_lim : ∀ s ≠ 0, Tendsto (fun t ↦ b t s) (𝓝[≠] 0) (𝓝 (b₀ s))) :
    Tendsto (fun t : ℝ ↦ ∫ s : ℝ, b t s *
        (((Real.exp (-(w * |s - k * t| ^ α)) - Real.exp (-(w * |s| ^ α))) / t : ℝ) : ℂ))
      (𝓝[≠] 0)
      (𝓝 (∫ s : ℝ, b₀ s *
        ((α * w * k * Real.sign s * |s| ^ (α - 1) * Real.exp (-(w * |s| ^ α)) : ℝ) : ℂ))) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [zero_mul, sub_zero, sub_self, zero_div, Complex.ofReal_zero, mul_zero,
      integral_zero, tendsto_const_nhds]
  let F : ℝ → ℝ → ℂ := fun t s ↦ b t s *
    (((Real.exp (-(w * |s - k * t| ^ α)) - Real.exp (-(w * |s| ^ α))) / t : ℝ) : ℂ)
  let S : ℝ → Set ℝ := fun t ↦ Icc (-(2 * |k * t|)) (2 * |k * t|)
  let L : ℝ → ℂ := fun s ↦ b₀ s *
    ((α * w * k * Real.sign s * |s| ^ (α - 1) * Real.exp (-(w * |s| ^ α)) : ℝ) : ℂ)
  have hF_meas : ∀ t, Measurable (F t) := fun t ↦ by
    refine (hb_meas t).mul (Complex.continuous_ofReal.measurable.comp ?_)
    fun_prop
  have hF_int : ∀ {t : ℝ}, t ≠ 0 → Integrable (F t) := by
    intro t ht
    have hint1 : Integrable (fun s : ℝ ↦ Real.exp (-(w * |s - k * t| ^ α))) :=
      (integrable_exp_neg_mul_abs_rpow hα hw).comp_sub_right (k * t)
    have hint2 : Integrable (fun s : ℝ ↦ Real.exp (-(w * |s| ^ α))) :=
      integrable_exp_neg_mul_abs_rpow hα hw
    refine ((hint1.add hint2).const_mul |t|⁻¹).mono' (hF_meas t).aestronglyMeasurable
      (ae_of_all _ fun s ↦ ?_)
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div]
    calc ‖b t s‖ * (|Real.exp (-(w * |s - k * t| ^ α)) - Real.exp (-(w * |s| ^ α))| / |t|)
        ≤ 1 * ((Real.exp (-(w * |s - k * t| ^ α)) + Real.exp (-(w * |s| ^ α))) / |t|) := by
          gcongr
          · exact hb_bound t s
          · calc |Real.exp (-(w * |s - k * t| ^ α)) - Real.exp (-(w * |s| ^ α))|
                ≤ |Real.exp (-(w * |s - k * t| ^ α))| + |Real.exp (-(w * |s| ^ α))| :=
                  abs_sub _ _
              _ = Real.exp (-(w * |s - k * t| ^ α)) + Real.exp (-(w * |s| ^ α)) := by
                  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      _ = |t|⁻¹ * (Real.exp (-(w * |s - k * t| ^ α)) + Real.exp (-(w * |s| ^ α))) := by ring
  have h_split : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      (∫ s : ℝ, F t s) =
        (∫ s in S t, F t s) + ∫ s : ℝ, (S t)ᶜ.indicator (F t) s := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    exact (integral_add_compl measurableSet_Icc (hF_int ht)).symm.trans
      (congrArg _ (integral_indicator measurableSet_Icc.compl).symm)
  have h_small : Tendsto (fun t : ℝ ↦ ∫ s in S t, F t s) (𝓝[≠] 0) (𝓝 0) := by
    set C₀ := 4 * w * max 1 (α * (3 : ℝ) ^ (α - 1)) * |k| ^ (1 + α)
    have hlim_bound : Tendsto (fun t : ℝ ↦ C₀ * |t| ^ α) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ |t| ^ α) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow hα.ne'] using
          (continuous_abs.rpow_const (fun _ ↦ Or.inr hα.le)).tendsto 0
      simpa using (tendsto_const_nhds.mul h1).mono_left nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim_bound (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    exact norm_setIntegral_exp_neg_sub_le hα hw hb_bound ht
  have h_main : Tendsto (fun t : ℝ ↦ ∫ s : ℝ, (S t)ᶜ.indicator (F t) s) (𝓝[≠] 0)
      (𝓝 (∫ s : ℝ, L s)) := by
    set M := max ((1 / 2 : ℝ) ^ (α - 1)) ((3 / 2 : ℝ) ^ (α - 1))
    set K := α * w * |k| * M
    set c₀ : ℝ≥0 := ((w * (1 / 2 : ℝ) ^ α) ^ α⁻¹).toNNReal
    have hc₀_pos : 0 < c₀ := by
      rw [← NNReal.coe_pos, Real.coe_toNNReal _ (by positivity)]
      exact Real.rpow_pos_of_pos (by positivity) _
    have hc₀_pow : (c₀ : ℝ) ^ α = w * (1 / 2 : ℝ) ^ α := by
      rw [Real.coe_toNNReal _ (by positivity), ← Real.rpow_mul (by positivity),
        inv_mul_cancel₀ hα.ne', Real.rpow_one]
    let bound : ℝ → ℝ := fun s ↦ K * (|s| ^ (α - 1) * Real.exp (-((c₀ : ℝ) ^ α * |s| ^ α)))
    have hbound_int : Integrable bound :=
      (integrable_abs_rpow_sub_one_mul_exp_neg_rpow hα hc₀_pos).const_mul K
    have hmeas : ∀ᶠ t : ℝ in 𝓝[≠] 0, AEStronglyMeasurable ((S t)ᶜ.indicator (F t)) volume :=
      Eventually.of_forall fun t ↦
        ((hF_meas t).indicator measurableSet_Icc.compl).aestronglyMeasurable
    have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᵐ s : ℝ, ‖(S t)ᶜ.indicator (F t) s‖ ≤ bound s := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      refine ae_of_all _ fun s ↦ ?_
      by_cases hs : s ∈ S t
      · have hnot : s ∉ (S t)ᶜ := notMem_compl_iff.mpr hs
        rw [indicator_of_notMem hnot, norm_zero]
        exact mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg s) _) (Real.exp_pos _).le)
      · rw [indicator_of_mem (mem_compl hs)]
        dsimp only [F, bound]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hc₀_pow]
        calc ‖b t s‖ * |(Real.exp (-(w * |s - k * t| ^ α)) - Real.exp (-(w * |s| ^ α))) / t|
            ≤ 1 * (K * |s| ^ (α - 1) * Real.exp (-(w * (1 / 2 : ℝ) ^ α * |s| ^ α))) := by
              gcongr
              · exact hb_bound t s
              · exact abs_exp_neg_sub_div_le_of_not_mem_Icc hα hw ht hs
          _ = K * (|s| ^ (α - 1) * Real.exp (-(w * (1 / 2 : ℝ) ^ α * |s| ^ α))) := by ring
    have hlim : ∀ᵐ s : ℝ, Tendsto (fun t : ℝ ↦ (S t)ᶜ.indicator (F t) s) (𝓝[≠] 0) (𝓝 (L s)) := by
      refine ae_of_all _ fun s ↦ ?_
      rcases eq_or_ne s 0 with rfl | hs
      · have h0 : L 0 = 0 := by simp [L]
        rw [h0]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        have hmem : (0 : ℝ) ∈ S t := by
          refine ⟨?_, ?_⟩ <;> linarith [abs_pos.mpr (mul_ne_zero hk ht)]
        rw [indicator_of_notMem (notMem_compl_iff.mpr hmem)]
      · have h_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, (S t)ᶜ.indicator (F t) s = F t s := by
          have hball : Metric.ball (0 : ℝ) (|s| / (2 * |k|)) ∈ 𝓝 (0 : ℝ) :=
            Metric.ball_mem_nhds 0 (by positivity)
          filter_upwards [nhdsWithin_le_nhds hball] with t ht_ball
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht_ball
          have h2kt : 2 * |k * t| < |s| := by
            rw [lt_div_iff₀ (by positivity)] at ht_ball
            rw [abs_mul]
            have hmul : 2 * (|k| * |t|) = |t| * (2 * |k|) := by ring
            linarith
          have hnot : s ∉ S t := by
            intro hmem
            linarith [abs_le.mpr hmem]
          rw [indicator_of_mem (mem_compl hnot)]
        refine Tendsto.congr' (EventuallyEq.symm h_ev) ?_
        let ψ : ℝ → ℝ := fun t ↦ Real.exp (-(w * |s - k * t| ^ α))
        have hψ : HasDerivAt ψ
            (α * w * k * Real.sign s * |s| ^ (α - 1) * Real.exp (-(w * |s| ^ α))) 0 := by
          have h1 := (hasDerivAt_abs_sub_mul_rpow α s k 0 (by simpa using hs)).const_mul (-w)
          have h1' : HasDerivAt (fun t : ℝ ↦ -(w * |s - k * t| ^ α))
              (w * (α * k * Real.sign s * |s| ^ (α - 1))) 0 := by
            convert h1 using 1
            · ext t; ring
            · simp only [mul_zero, sub_zero]
              ring
          convert h1'.exp using 1
          ring
        have hslope : Tendsto
            (fun t : ℝ ↦ (Real.exp (-(w * |s - k * t| ^ α)) - Real.exp (-(w * |s| ^ α))) / t)
            (𝓝[≠] 0)
            (𝓝 (α * w * k * Real.sign s * |s| ^ (α - 1) * Real.exp (-(w * |s| ^ α)))) := by
          have hslope_eq :
              (fun t : ℝ ↦ (Real.exp (-(w * |s - k * t| ^ α)) - Real.exp (-(w * |s| ^ α))) / t) =
                slope ψ 0 := by
            ext t
            simp only [ψ, slope_def_field, sub_zero, mul_zero]
          rw [hslope_eq]
          exact hasDerivAt_iff_tendsto_slope.mp hψ
        exact (hb_lim s hs).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hslope)
    exact tendsto_integral_filter_of_dominated_convergence bound hmeas hbound hbound_int hlim
  have hsum : Tendsto (fun t : ℝ ↦ (∫ s in S t, F t s) + ∫ s : ℝ, (S t)ᶜ.indicator (F t) s)
      (𝓝[≠] 0) (𝓝 (0 + ∫ s : ℝ, L s)) := h_small.add h_main
  rw [zero_add] at hsum
  exact hsum.congr' (EventuallyEq.symm h_split)

/-- **Leibniz differentiation under the integral sign at `t = 0` for all `0 < α`.**
For any `0 < α`, non-degenerate `a₂₁ ≠ 0`, `a₂₂ ≠ 0`, positive scales `0 < γ₁`, `0 < γ₂`, and
observation `y : ℝ`, the Fourier inversion integral `t ↦ linearMixFourierI ... t y` is
differentiable at `t = 0` with derivative `∫ s, h(0, s) * g(0, s, y)`. -/
theorem hasDerivAt_linearMixFourierI_zero {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα : 0 < α)
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ linearMixFourierI α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t y)
      (∫ s : ℝ, (linearMixFourierH α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s : ℂ) *
        linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s y) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  set k₁ := -a₁₁ / a₂₁
  set k₂ := -a₁₂ / a₂₂
  set w₁ := ((γ₁ : ℝ) * |a₂₁|) ^ α
  set w₂ := ((γ₂ : ℝ) * |a₂₂|) ^ α
  have hw₁ : 0 < w₁ := Real.rpow_pos_of_pos (mul_pos (NNReal.coe_pos.mpr hγ₁) (abs_pos.mpr ha₂₁)) α
  have hw₂ : 0 < w₂ := Real.rpow_pos_of_pos (mul_pos (NNReal.coe_pos.mpr hγ₂) (abs_pos.mpr ha₂₂)) α
  have hg_int :
      ∀ t : ℝ, Integrable (fun s : ℝ ↦ linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s y) := by
    intro t
    have hm : Measurable (fun s : ℝ ↦ linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s y) := by
      rw [linearMixFourierG_def, linearMixJointCharFun_def]
      fun_prop
    refine ((integrable_exp_neg_mul_abs_rpow hα hw₁).comp_sub_right (k₁ * t)).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
    rw [linearMixFourierG_apply, linearMixJointCharFun_eq_factored ha₂₁ ha₂₂, norm_mul]
    have hnorm_cexp : ‖Complex.exp (-(((s * y : ℝ) : ℂ) * Complex.I))‖ = 1 := by
      rw [← neg_mul, ← Complex.ofReal_neg]
      exact Complex.norm_exp_ofReal_mul_I (-(s * y))
    rw [hnorm_cexp, mul_one, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    exact Real.exp_le_exp.mpr (by linarith [show 0 ≤ w₂ * |s - k₂ * t| ^ α by positivity])
  let b₁ : ℝ → ℝ → ℂ := fun t s ↦
    Complex.exp (-((w₂ * |s - k₂ * t| ^ α : ℝ) : ℂ)) *
      Complex.exp (-(((s * y : ℝ) : ℂ) * Complex.I))
  let b₁₀ : ℝ → ℂ := fun s ↦
    Complex.exp (-((w₂ * |s| ^ α : ℝ) : ℂ)) *
      Complex.exp (-(((s * y : ℝ) : ℂ) * Complex.I))
  let b₂ : ℝ → ℝ → ℂ := fun _ s ↦
    Complex.exp (-((w₁ * |s| ^ α : ℝ) : ℂ)) *
      Complex.exp (-(((s * y : ℝ) : ℂ) * Complex.I))
  have hb₁_lim : ∀ s ≠ 0, Tendsto (fun t ↦ b₁ t s) (𝓝[≠] 0) (𝓝 (b₁₀ s)) := by
    intro s _
    have hc : Continuous (fun t : ℝ ↦ b₁ t s) := by
      dsimp only [b₁]
      fun_prop
    have h0 : b₁ 0 s = b₁₀ s := by simp [b₁, b₁₀]
    rw [← h0]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend₁ := tendsto_integral_single_factor (k := k₁) hα hw₁
    (fun t s ↦ by
      dsimp only [b₁]
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      have hnorm_cexp : ‖Complex.exp (-(((s * y : ℝ) : ℂ) * Complex.I))‖ = 1 := by
        rw [← neg_mul, ← Complex.ofReal_neg]
        exact Complex.norm_exp_ofReal_mul_I (-(s * y))
      rw [hnorm_cexp, mul_one]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    (fun t ↦ by fun_prop) hb₁_lim
  have htend₂ :
      Tendsto (fun t : ℝ ↦ ∫ s : ℝ, b₂ t s *
        (((Real.exp (-(w₂ * |s - k₂ * t| ^ α)) - Real.exp (-(w₂ * |s| ^ α))) / t : ℝ) : ℂ))
      (𝓝[≠] 0)
      (𝓝 (∫ s : ℝ, b₂ 0 s *
        ((α * w₂ * k₂ * Real.sign s * |s| ^ (α - 1) * Real.exp (-(w₂ * |s| ^ α)) : ℝ) : ℂ))) :=
    tendsto_integral_single_factor (k := k₂) (b := b₂) hα hw₂
      (fun _ s ↦ by
        dsimp only [b₂]
        rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
        have hnorm_cexp : ‖Complex.exp (-(((s * y : ℝ) : ℂ) * Complex.I))‖ = 1 := by
          rw [← neg_mul, ← Complex.ofReal_neg]
          exact Complex.norm_exp_ofReal_mul_I (-(s * y))
        rw [hnorm_cexp, mul_one]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      (fun _ ↦ by dsimp only [b₂]; fun_prop)
      (fun s _ ↦ tendsto_const_nhds)
  have hlim_int₁ : Integrable (fun s : ℝ ↦ b₁₀ s *
      ((α * w₁ * k₁ * Real.sign s * |s| ^ (α - 1) * Real.exp (-(w₁ * |s| ^ α)) : ℝ) : ℂ)) := by
    have hm : Measurable (fun s : ℝ ↦ b₁₀ s *
        ((α * w₁ * k₁ * Real.sign s * |s| ^ (α - 1) * Real.exp (-(w₁ * |s| ^ α)) : ℝ) : ℂ)) := by
      dsimp only [b₁₀]
      fun_prop
    set c₁ : ℝ≥0 := (w₁ ^ α⁻¹).toNNReal
    have hc₁_pos : 0 < c₁ := by
      dsimp only [c₁]
      rw [← NNReal.coe_pos, Real.coe_toNNReal (w₁ ^ α⁻¹) (by positivity)]
      exact Real.rpow_pos_of_pos hw₁ _
    have hc₁_pow : (c₁ : ℝ) ^ α = w₁ := by
      dsimp only [c₁]
      rw [Real.coe_toNNReal (w₁ ^ α⁻¹) (by positivity), ← Real.rpow_mul hw₁.le,
        inv_mul_cancel₀ hα.ne', Real.rpow_one]
    refine ((integrable_abs_rpow_sub_one_mul_exp_neg_rpow hα hc₁_pos).const_mul
      |α * w₁ * k₁|).mono' hm.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hc₁_pow]
    have hb10_norm : ‖b₁₀ s‖ ≤ 1 := by
      dsimp only [b₁₀]
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      have hnorm_cexp : ‖Complex.exp (-(((s * y : ℝ) : ℂ) * Complex.I))‖ = 1 := by
        rw [← neg_mul, ← Complex.ofReal_neg]
        exact Complex.norm_exp_ofReal_mul_I (-(s * y))
      rw [hnorm_cexp, mul_one]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hsign : |Real.sign s| ≤ 1 := by
      rcases Real.sign_apply_eq s with h | h | h <;> simp [h]
    have habs_eq : |α * w₁ * k₁ * Real.sign s * |s| ^ (α - 1) * Real.exp (-(w₁ * |s| ^ α))| =
        |α * w₁ * k₁| * |Real.sign s| * (|s| ^ (α - 1) * Real.exp (-(w₁ * |s| ^ α))) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _),
        abs_of_pos (Real.exp_pos _)]
      ring
    rw [habs_eq]
    calc ‖b₁₀ s‖ * (|α * w₁ * k₁| * |Real.sign s| * (|s| ^ (α - 1) * Real.exp (-(w₁ * |s| ^ α))))
        ≤ 1 * (|α * w₁ * k₁| * 1 * (|s| ^ (α - 1) * Real.exp (-(w₁ * |s| ^ α)))) := by gcongr
      _ = |α * w₁ * k₁| * (|s| ^ (α - 1) * Real.exp (-(w₁ * |s| ^ α))) := by ring
  have hlim_int₂ : Integrable (fun s : ℝ ↦ b₂ 0 s *
      ((α * w₂ * k₂ * Real.sign s * |s| ^ (α - 1) * Real.exp (-(w₂ * |s| ^ α)) : ℝ) : ℂ)) := by
    have hm : Measurable (fun s : ℝ ↦ b₂ 0 s *
        ((α * w₂ * k₂ * Real.sign s * |s| ^ (α - 1) * Real.exp (-(w₂ * |s| ^ α)) : ℝ) : ℂ)) := by
      dsimp only [b₂]
      fun_prop
    set c₂ : ℝ≥0 := (w₂ ^ α⁻¹).toNNReal
    have hc₂_pos : 0 < c₂ := by
      dsimp only [c₂]
      rw [← NNReal.coe_pos, Real.coe_toNNReal (w₂ ^ α⁻¹) (by positivity)]
      exact Real.rpow_pos_of_pos hw₂ _
    have hc₂_pow : (c₂ : ℝ) ^ α = w₂ := by
      dsimp only [c₂]
      rw [Real.coe_toNNReal (w₂ ^ α⁻¹) (by positivity), ← Real.rpow_mul hw₂.le,
        inv_mul_cancel₀ hα.ne', Real.rpow_one]
    refine ((integrable_abs_rpow_sub_one_mul_exp_neg_rpow hα hc₂_pos).const_mul
      |α * w₂ * k₂|).mono' hm.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hc₂_pow]
    have hb2_norm : ‖b₂ 0 s‖ ≤ 1 := by
      dsimp only [b₂]
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      have hnorm_cexp : ‖Complex.exp (-(((s * y : ℝ) : ℂ) * Complex.I))‖ = 1 := by
        rw [← neg_mul, ← Complex.ofReal_neg]
        exact Complex.norm_exp_ofReal_mul_I (-(s * y))
      rw [hnorm_cexp, mul_one]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hsign : |Real.sign s| ≤ 1 := by
      rcases Real.sign_apply_eq s with h | h | h <;> simp [h]
    have habs_eq : |α * w₂ * k₂ * Real.sign s * |s| ^ (α - 1) * Real.exp (-(w₂ * |s| ^ α))| =
        |α * w₂ * k₂| * |Real.sign s| * (|s| ^ (α - 1) * Real.exp (-(w₂ * |s| ^ α))) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _),
        abs_of_pos (Real.exp_pos _)]
      ring
    rw [habs_eq]
    calc ‖b₂ 0 s‖ * (|α * w₂ * k₂| * |Real.sign s| * (|s| ^ (α - 1) * Real.exp (-(w₂ * |s| ^ α))))
        ≤ 1 * (|α * w₂ * k₂| * 1 * (|s| ^ (α - 1) * Real.exp (-(w₂ * |s| ^ α)))) := by gcongr
      _ = |α * w₂ * k₂| * (|s| ^ (α - 1) * Real.exp (-(w₂ * |s| ^ α))) := by ring
  have hsum_lim :
      (∫ s : ℝ, b₁₀ s *
          ((α * w₁ * k₁ * Real.sign s * |s| ^ (α - 1) * Real.exp (-(w₁ * |s| ^ α)) : ℝ) : ℂ)) +
        (∫ s : ℝ, b₂ 0 s *
          ((α * w₂ * k₂ * Real.sign s * |s| ^ (α - 1) * Real.exp (-(w₂ * |s| ^ α)) : ℝ) : ℂ)) =
      ∫ s : ℝ, (linearMixFourierH α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s : ℂ) *
        linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s y := by
    rw [← integral_add hlim_int₁ hlim_int₂]
    congr 1 with s
    dsimp only [b₁₀, b₂]
    rw [linearMixFourierH_zero_left, linearMixFourierG_apply,
      linearMixJointCharFun_eq_factored ha₂₁ ha₂₂]
    simp only [mul_zero, sub_zero, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_add,
      Complex.ofReal_mul, neg_add]
    rw [Complex.exp_add]
    ring
  have hslope_eq : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      slope (fun t' : ℝ ↦ linearMixFourierI α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t' y) 0 t =
        (∫ s : ℝ, b₁ t s *
          (((Real.exp (-(w₁ * |s - k₁ * t| ^ α)) - Real.exp (-(w₁ * |s| ^ α))) / t : ℝ) : ℂ)) +
        (∫ s : ℝ, b₂ t s *
          (((Real.exp (-(w₂ * |s - k₂ * t| ^ α)) - Real.exp (-(w₂ * |s| ^ α))) / t : ℝ) : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hint_t1 : Integrable (fun s : ℝ ↦ b₁ t s *
        (((Real.exp (-(w₁ * |s - k₁ * t| ^ α)) - Real.exp (-(w₁ * |s| ^ α))) / t : ℝ) : ℂ)) := by
      have h1 : Integrable (fun s : ℝ ↦ Real.exp (-(w₁ * |s - k₁ * t| ^ α))) :=
        (integrable_exp_neg_mul_abs_rpow hα hw₁).comp_sub_right (k₁ * t)
      have h2 : Integrable (fun s : ℝ ↦ Real.exp (-(w₁ * |s| ^ α))) :=
        integrable_exp_neg_mul_abs_rpow hα hw₁
      refine ((h1.add h2).const_mul |t|⁻¹).mono' (by dsimp only [b₁]; fun_prop)
        (ae_of_all _ fun s ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div]
      have hb1_norm : ‖b₁ t s‖ ≤ 1 := by
        dsimp only [b₁]
        rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
        have hnorm_cexp : ‖Complex.exp (-(((s * y : ℝ) : ℂ) * Complex.I))‖ = 1 := by
          rw [← neg_mul, ← Complex.ofReal_neg]
          exact Complex.norm_exp_ofReal_mul_I (-(s * y))
        rw [hnorm_cexp, mul_one]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      calc ‖b₁ t s‖ * (|Real.exp (-(w₁ * |s - k₁ * t| ^ α)) - Real.exp (-(w₁ * |s| ^ α))| / |t|)
          ≤ 1 * ((Real.exp (-(w₁ * |s - k₁ * t| ^ α)) + Real.exp (-(w₁ * |s| ^ α))) / |t|) := by
            gcongr
            calc |Real.exp (-(w₁ * |s - k₁ * t| ^ α)) - Real.exp (-(w₁ * |s| ^ α))|
                ≤ |Real.exp (-(w₁ * |s - k₁ * t| ^ α))| + |Real.exp (-(w₁ * |s| ^ α))| :=
                  abs_sub _ _
              _ = Real.exp (-(w₁ * |s - k₁ * t| ^ α)) + Real.exp (-(w₁ * |s| ^ α)) := by
                  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        _ = |t|⁻¹ * (Real.exp (-(w₁ * |s - k₁ * t| ^ α)) + Real.exp (-(w₁ * |s| ^ α))) := by ring
    have hint_t2 : Integrable (fun s : ℝ ↦ b₂ t s *
        (((Real.exp (-(w₂ * |s - k₂ * t| ^ α)) - Real.exp (-(w₂ * |s| ^ α))) / t : ℝ) : ℂ)) := by
      have h1 : Integrable (fun s : ℝ ↦ Real.exp (-(w₂ * |s - k₂ * t| ^ α))) :=
        (integrable_exp_neg_mul_abs_rpow hα hw₂).comp_sub_right (k₂ * t)
      have h2 : Integrable (fun s : ℝ ↦ Real.exp (-(w₂ * |s| ^ α))) :=
        integrable_exp_neg_mul_abs_rpow hα hw₂
      refine ((h1.add h2).const_mul |t|⁻¹).mono' (by dsimp only [b₂]; fun_prop)
        (ae_of_all _ fun s ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div]
      have hb2_norm : ‖b₂ t s‖ ≤ 1 := by
        dsimp only [b₂]
        rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
        have hnorm_cexp : ‖Complex.exp (-(((s * y : ℝ) : ℂ) * Complex.I))‖ = 1 := by
          rw [← neg_mul, ← Complex.ofReal_neg]
          exact Complex.norm_exp_ofReal_mul_I (-(s * y))
        rw [hnorm_cexp, mul_one]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      calc ‖b₂ t s‖ * (|Real.exp (-(w₂ * |s - k₂ * t| ^ α)) - Real.exp (-(w₂ * |s| ^ α))| / |t|)
          ≤ 1 * ((Real.exp (-(w₂ * |s - k₂ * t| ^ α)) + Real.exp (-(w₂ * |s| ^ α))) / |t|) := by
            gcongr
            calc |Real.exp (-(w₂ * |s - k₂ * t| ^ α)) - Real.exp (-(w₂ * |s| ^ α))|
                ≤ |Real.exp (-(w₂ * |s - k₂ * t| ^ α))| + |Real.exp (-(w₂ * |s| ^ α))| :=
                  abs_sub _ _
              _ = Real.exp (-(w₂ * |s - k₂ * t| ^ α)) + Real.exp (-(w₂ * |s| ^ α)) := by
                  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        _ = |t|⁻¹ * (Real.exp (-(w₂ * |s - k₂ * t| ^ α)) + Real.exp (-(w₂ * |s| ^ α))) := by ring
    rw [slope, vsub_eq_sub, sub_zero, linearMixFourierI_apply, linearMixFourierI_apply,
      ← integral_sub (hg_int t) (hg_int 0), ← integral_smul, ← integral_add hint_t1 hint_t2]
    congr 1 with s
    dsimp only [b₁, b₂]
    rw [linearMixFourierG_apply, linearMixFourierG_apply,
      linearMixJointCharFun_eq_factored ha₂₁ ha₂₂, linearMixJointCharFun_eq_factored ha₂₁ ha₂₂,
      Complex.real_smul]
    simp only [mul_zero, sub_zero, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_add,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_inv, neg_add]
    rw [Complex.exp_add, Complex.exp_add]
    ring
  rw [← hsum_lim]
  exact (htend₁.add htend₂).congr' (EventuallyEq.symm hslope_eq)

end LeibnizDerivativeAtZero

section HalfLineFourierIdentities

private theorem not_integrable_cos_mul (y : ℝ) :
    ¬ Integrable (fun t : ℝ ↦ Real.cos (t * y)) := by
  intro hcos
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) := by
    rcases eq_or_ne y 0 with rfl | hy
    · simpa using hcos
    · have hshift : Integrable (fun t : ℝ ↦ Real.cos ((t - π / (2 * y)) * y)) :=
        hcos.comp_sub_right (π / (2 * y))
      have hsin : Integrable (fun t : ℝ ↦ Real.sin (t * y)) := by
        refine hshift.congr (ae_of_all _ fun t ↦ ?_)
        dsimp only
        have harg : (t - π / (2 * y)) * y = t * y - π / 2 := by field_simp [hy]
        rw [harg, Real.cos_sub_pi_div_two]
      have hexp : Integrable (fun t : ℝ ↦
          ((Real.cos (t * y) : ℂ) + (Real.sin (t * y) : ℂ) * Complex.I)) :=
        hcos.ofReal.add (hsin.ofReal.mul_const Complex.I)
      refine hexp.norm.congr (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [← Complex.exp_ofReal_mul_I (t * y)]
      exact Complex.norm_exp_ofReal_mul_I (t * y)
  simp only [integrable_const_iff, one_ne_zero, false_or] at h1
  simpa [Real.volume_univ] using measure_lt_top (volume : Measure ℝ) univ

private theorem charFun_stableMeasure_zero_skew_zero_loc {α : ℝ} (hα : α ∈ Ioc 0 2)
    (γ : ℝ≥0) (u : ℝ) :
    charFun (stableMeasure α 0 γ 0) u =
      Complex.exp (-(((γ : ℝ) ^ α * |u| ^ α : ℝ) : ℂ)) := by
  have hψ : stableCharacteristicExponent α 0 (γ * u) = (-(((γ : ℝ) ^ α * |u| ^ α : ℝ) : ℂ)) := by
    apply Complex.ext
    · simp [hα.1.ne', abs_mul, NNReal.abs_eq,
        Real.mul_rpow (NNReal.coe_nonneg _) (abs_nonneg _)]
    · rw [stableCharacteristicExponent_im_eq_mul]
      simp
  rw [charFun_stableMeasure hα (by simp), hψ]
  simp

/-- Half-line Fourier cosine inversion identity for a symmetric `α`-stable density:
`(2 * π)⁻¹ * ∫ u in Ioi 0, exp(-(s ^ α * u ^ α)) * cos(u * y) =
  (1 / 2) * stablePDFReal α 0 s 0 y`. -/
theorem integral_Ioi_exp_neg_rpow_mul_cos {α : ℝ} (hα : α ∈ Ioc 0 2) (s : ℝ≥0) (y : ℝ) :
    (2 * π)⁻¹ * (∫ u in Ioi (0 : ℝ), Real.exp (-((s : ℝ) ^ α * u ^ α)) * Real.cos (u * y)) =
      (1 / 2) * stablePDFReal α 0 s 0 y := by
  have hcos_abs (t : ℝ) : Real.cos (|t| * y) = Real.cos (t * y) := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, neg_mul, Real.cos_neg]
  rcases eq_zero_or_pos s with rfl | hs
  · rw [stablePDFReal_zero_scale, mul_zero]
    have hcomp := integral_comp_abs
      (f := fun u : ℝ ↦ Real.exp (-(((0 : ℝ≥0) : ℝ) ^ α * u ^ α)) * Real.cos (u * y))
    simp only [NNReal.coe_zero, Real.zero_rpow hα.1.ne', zero_mul, neg_zero, Real.exp_zero,
      one_mul, hcos_abs] at hcomp ⊢
    rw [integral_undef (not_integrable_cos_mul y)] at hcomp
    have hzero : ∫ u in Ioi (0 : ℝ), Real.cos (u * y) = 0 := by linarith
    rw [hzero, mul_zero]
  · rw [stablePDFReal_eq hα (by simp) s 0 y]
    have hchar_eq (t : ℝ) :
        cexp (-(t * y * I)) * cexp ((0 * t : ℝ) * I + stableCharacteristicExponent α 0 (s * t)) =
          cexp (-(t * y * I)) * charFun (stableMeasure α 0 s 0) t := by
      rw [charFun_stableMeasure hα (by simp)]
    simp_rw [hchar_eq]
    have hint : Integrable
        (fun t : ℝ ↦ cexp (-(t * y * I)) * charFun (stableMeasure α 0 s 0) t) := by
      refine (integrable_charFun_stableMeasure α 0 hs 0).norm.mono' ?_ (ae_of_all _ fun t ↦ ?_)
      · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
          continuous_charFun.aestronglyMeasurable
      · rw [norm_mul, ← neg_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
          Complex.norm_exp_ofReal_mul_I (-(t * y)), one_mul]
    have hre_int :
        (∫ t : ℝ, cexp (-(t * y * I)) * charFun (stableMeasure α 0 s 0) t).re =
          ∫ t : ℝ, (cexp (-(t * y * I)) * charFun (stableMeasure α 0 s 0) t).re := by
      simpa only [RCLike.re_to_complex] using (integral_re hint).symm
    rw [hre_int]
    have hre_eq (t : ℝ) :
        (cexp (-(t * y * I)) * charFun (stableMeasure α 0 s 0) t).re =
          Real.exp (-((s : ℝ) ^ α * |t| ^ α)) * Real.cos (|t| * y) := by
      rw [charFun_stableMeasure_zero_skew_zero_loc hα, ← Complex.ofReal_neg,
        ← Complex.ofReal_exp, mul_comm, Complex.re_ofReal_mul]
      have hcexp_re : (cexp (-((t * y : ℂ) * I))).re = Real.cos (t * y) := by
        rw [← neg_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      rw [hcexp_re, hcos_abs]
    simp_rw [hre_eq]
    rw [integral_comp_abs (f := fun u : ℝ ↦ Real.exp (-((s : ℝ) ^ α * u ^ α)) * Real.cos (u * y))]
    ring

/-- Half-line integration-by-parts identity for the derivative of the symmetric `α`-stable
characteristic function:
`∫ u in Ioi 0, (-α * s ^ α * u ^ (α - 1) * exp(-(s ^ α * u ^ α))) * sin(u * y) =
 -π * y * stablePDFReal α 0 s 0 y`. -/
theorem integral_Ioi_rpow_exp_neg_rpow_mul_sin {α : ℝ} (hα : α ∈ Ioc 0 2)
    {s : ℝ≥0} (hs : 0 < s) (y : ℝ) :
    (∫ u in Ioi (0 : ℝ),
        (-α * (s : ℝ) ^ α * u ^ (α - 1) * Real.exp (-((s : ℝ) ^ α * u ^ α))) * Real.sin (u * y)) =
      -π * y * stablePDFReal α 0 s 0 y := by
  let F : ℝ → ℝ := fun u ↦ Real.exp (-((s : ℝ) ^ α * u ^ α)) * Real.sin (u * y)
  let f₁ : ℝ → ℝ := fun u ↦
    (-α * (s : ℝ) ^ α * u ^ (α - 1) * Real.exp (-((s : ℝ) ^ α * u ^ α))) * Real.sin (u * y)
  let f₂ : ℝ → ℝ := fun u ↦
    Real.exp (-((s : ℝ) ^ α * u ^ α)) * (y * Real.cos (u * y))
  have hcont_exp : Continuous (fun u : ℝ ↦ Real.exp (-((s : ℝ) ^ α * u ^ α))) :=
    Real.continuous_exp.comp (continuous_const.mul (Real.continuous_rpow_const hα.1.le)).neg
  have hcont_F : Continuous F := hcont_exp.mul (by fun_prop)
  have hcont_f₂ : Continuous f₂ := hcont_exp.mul (by fun_prop)
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt F (f₁ u + f₂ u) u := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hd_rpow : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * u ^ (α - 1)) u := by
      simpa only [one_mul, id_eq] using
        (hasDerivAt_id u).rpow_const (p := α) (Or.inl hu_pos.ne')
    have hd_arg : HasDerivAt (fun x : ℝ ↦ -((s : ℝ) ^ α * x ^ α))
        (-((s : ℝ) ^ α * (α * u ^ (α - 1)))) u :=
      (hd_rpow.const_mul ((s : ℝ) ^ α)).neg
    have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-((s : ℝ) ^ α * x ^ α)))
        (-α * (s : ℝ) ^ α * u ^ (α - 1) * Real.exp (-((s : ℝ) ^ α * u ^ α))) u := by
      have h1 := hd_arg.exp
      convert h1 using 1
      ring
    have hd_lin : HasDerivAt (fun x : ℝ ↦ x * y) y u := by
      simpa using (hasDerivAt_id u).mul_const y
    have hd_sin : HasDerivAt (fun x : ℝ ↦ Real.sin (x * y)) (y * Real.cos (u * y)) u := by
      have h1 := hd_lin.sin
      convert h1 using 1
      ring
    exact hd_exp.mul hd_sin
  have hexp_int : Integrable (fun u : ℝ ↦ Real.exp (-((s : ℝ) ^ α * |u| ^ α))) :=
    integrable_exp_neg_mul_abs_rpow hα.1 (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hs) α)
  have hf₁_int : IntegrableOn f₁ (Ioi (0 : ℝ)) := by
    have hb : Integrable (fun u : ℝ ↦
        |α * (s : ℝ) ^ α| * (|u| ^ (α - 1) * Real.exp (-((s : ℝ) ^ α * |u| ^ α)))) :=
      (integrable_abs_rpow_sub_one_mul_exp_neg_rpow hα.1 hs).const_mul |α * (s : ℝ) ^ α|
    have hm_f₁ : Measurable f₁ := by
      dsimp only [f₁]
      fun_prop
    refine hb.integrableOn.mono' hm_f₁.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    dsimp only [f₁]
    have hneg_abs : |-α * (s : ℝ) ^ α| = |α * (s : ℝ) ^ α| := by rw [neg_mul, abs_neg]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, hneg_abs,
      abs_of_pos (Real.rpow_pos_of_pos hu _), abs_of_pos (Real.exp_pos _), abs_of_pos hu]
    have hsin : |Real.sin (u * y)| ≤ 1 := Real.abs_sin_le_one (u * y)
    calc |α * (s : ℝ) ^ α| * u ^ (α - 1) * Real.exp (-((s : ℝ) ^ α * u ^ α)) * |Real.sin (u * y)|
        ≤ |α * (s : ℝ) ^ α| * u ^ (α - 1) * Real.exp (-((s : ℝ) ^ α * u ^ α)) * 1 := by gcongr
      _ = |α * (s : ℝ) ^ α| * (u ^ (α - 1) * Real.exp (-((s : ℝ) ^ α * u ^ α))) := by ring
  have hf₂_int : IntegrableOn f₂ (Ioi (0 : ℝ)) := by
    refine (hexp_int.const_mul |y|).integrableOn.mono' hcont_f₂.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    dsimp only [f₂]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hu]
    calc Real.exp (-((s : ℝ) ^ α * u ^ α)) * (|y| * |Real.cos (u * y)|)
        ≤ Real.exp (-((s : ℝ) ^ α * u ^ α)) * (|y| * 1) := by
          gcongr; exact Real.abs_cos_le_one (u * y)
      _ = |y| * Real.exp (-((s : ℝ) ^ α * u ^ α)) := by ring
  have hF_int : IntegrableOn F (Ioi (0 : ℝ)) := by
    refine hexp_int.integrableOn.mono' hcont_F.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hu]
    calc Real.exp (-((s : ℝ) ^ α * u ^ α)) * |Real.sin (u * y)|
        ≤ Real.exp (-((s : ℝ) ^ α * u ^ α)) * 1 := by
          gcongr; exact Real.abs_sin_le_one (u * y)
      _ = Real.exp (-((s : ℝ) ^ α * u ^ α)) := mul_one _
  have hf'_int : IntegrableOn (fun u ↦ f₁ u + f₂ u) (Ioi (0 : ℝ)) := hf₁_int.add hf₂_int
  have hF_tendsto : Tendsto F atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hderiv hf'_int hF_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont_F.continuousWithinAt
    hderiv hf'_int hF_tendsto
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero, integral_add hf₁_int hf₂_int] at hftc
  have hf₂_eval : ∫ u in Ioi (0 : ℝ), f₂ u = π * y * stablePDFReal α 0 s 0 y := by
    have hpull : (∫ u in Ioi (0 : ℝ), f₂ u) =
        y * ∫ u in Ioi (0 : ℝ), Real.exp (-((s : ℝ) ^ α * u ^ α)) * Real.cos (u * y) := by
      simp_rw [f₂, ← mul_left_comm y]
      exact integral_const_mul y _
    have hcos_eq := integral_Ioi_exp_neg_rpow_mul_cos hα s y
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    have hcos_val : (∫ u in Ioi (0 : ℝ), Real.exp (-((s : ℝ) ^ α * u ^ α)) * Real.cos (u * y)) =
        π * stablePDFReal α 0 s 0 y := by
      rw [← mul_inv_cancel_left₀ hpi (∫ u in Ioi (0 : ℝ), _), hcos_eq]
      ring
    rw [hpull, hcos_val]
    ring
  linarith

/-- Universal first-order tail bound for symmetric `α`-stable densities (`0 < α ≤ 2`):
`|y| * stablePDFReal α 0 s 0 y ≤ π⁻¹` for all `s > 0` and `y : ℝ`. -/
theorem abs_mul_stablePDFReal_le {α : ℝ} (hα : α ∈ Ioc 0 2) {s : ℝ≥0} (hs : 0 < s) (y : ℝ) :
    |y| * stablePDFReal α 0 s 0 y ≤ π⁻¹ := by
  let g : ℝ → ℝ := fun u ↦ α * (s : ℝ) ^ α * u ^ (α - 1) * Real.exp (-((s : ℝ) ^ α * u ^ α))
  let G : ℝ → ℝ := fun u ↦ -Real.exp (-((s : ℝ) ^ α * u ^ α))
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) := by
    have hb : Integrable (fun u : ℝ ↦
        (α * (s : ℝ) ^ α) * (|u| ^ (α - 1) * Real.exp (-((s : ℝ) ^ α * |u| ^ α)))) :=
      (integrable_abs_rpow_sub_one_mul_exp_neg_rpow hα.1 hs).const_mul (α * (s : ℝ) ^ α)
    refine hb.integrableOn.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    dsimp only [g]
    rw [abs_of_pos hu]
    ring
  have hg_eval : ∫ u in Ioi (0 : ℝ), g u = 1 := by
    have hcont_G : Continuous G :=
      (Real.continuous_exp.comp (continuous_const.mul (Real.continuous_rpow_const hα.1.le)).neg).neg
    have hderiv_G : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt G (g u) u := by
      intro u (hu : 0 < u)
      have hd_rpow : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * u ^ (α - 1)) u := by
        simpa only [one_mul, id_eq] using
          (hasDerivAt_id u).rpow_const (p := α) (Or.inl hu.ne')
      have hd_arg : HasDerivAt (fun x : ℝ ↦ -((s : ℝ) ^ α * x ^ α))
          (-((s : ℝ) ^ α * (α * u ^ (α - 1)))) u :=
        (hd_rpow.const_mul ((s : ℝ) ^ α)).neg
      convert hd_arg.exp.neg using 1
      dsimp only [g]
      ring
    have hG_tendsto : Tendsto G atTop (𝓝 0) := by
      have hs_pow : 0 < (s : ℝ) ^ α := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hs) α
      have h1 : Tendsto (fun u : ℝ ↦ -((s : ℝ) ^ α * u ^ α)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop hα.1).const_mul_atTop hs_pow)
      simpa [G] using (Real.tendsto_exp_atBot.comp h1).neg
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont_G.continuousWithinAt
      hderiv_G hg_int hG_tendsto
    have hG0 : G 0 = -1 := by simp [G, Real.zero_rpow hα.1.ne']
    rw [hG0, sub_neg_eq_add, zero_add] at hftc
    exact hftc
  have hsin := integral_Ioi_rpow_exp_neg_rpow_mul_sin hα hs y
  have hpdf_nonneg : 0 ≤ stablePDFReal α 0 s 0 y := stablePDFReal_nonneg α 0 s 0 y
  have h_lhs : π * (|y| * stablePDFReal α 0 s 0 y) =
      ‖∫ u in Ioi (0 : ℝ), (-g u) * Real.sin (u * y)‖ := by
    have heq : (∫ u in Ioi (0 : ℝ), (-g u) * Real.sin (u * y)) =
        -π * y * stablePDFReal α 0 s 0 y := by
      convert hsin using 1
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      dsimp only [g]
      ring
    rw [heq, Real.norm_eq_abs, show -π * y * stablePDFReal α 0 s 0 y =
        -(π * (y * stablePDFReal α 0 s 0 y)) by ring,
      abs_neg, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hpdf_nonneg]
  have h_norm_int : ‖∫ u in Ioi (0 : ℝ), (-g u) * Real.sin (u * y)‖ ≤
      ∫ u in Ioi (0 : ℝ), ‖(-g u) * Real.sin (u * y)‖ :=
    norm_integral_le_integral_norm _
  have h_mono : (∫ u in Ioi (0 : ℝ), ‖(-g u) * Real.sin (u * y)‖) ≤
      ∫ u in Ioi (0 : ℝ), g u := by
    refine setIntegral_mono_on ?_ hg_int measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    · have hm : Measurable (fun u : ℝ ↦ (-g u) * Real.sin (u * y)) := by
        dsimp only [g]
        fun_prop
      refine hg_int.mono' hm.norm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      have hgv : 0 ≤ g v := by
        dsimp only [g]
        exact mul_nonneg (mul_nonneg (mul_nonneg hα.1.le (by positivity))
          (Real.rpow_nonneg hv.le _)) (Real.exp_pos _).le
      rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hgv]
      calc g v * |Real.sin (v * y)| ≤ g v * 1 := by gcongr; exact Real.abs_sin_le_one (v * y)
        _ = g v := mul_one _
    · have hgu : 0 ≤ g u := by
        dsimp only [g]
        exact mul_nonneg (mul_nonneg (mul_nonneg hα.1.le (by positivity))
          (Real.rpow_nonneg hu.le _)) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hgu]
      calc g u * |Real.sin (u * y)| ≤ g u * 1 := by gcongr; exact Real.abs_sin_le_one (u * y)
        _ = g u := mul_one _
  have hpi_le : π * (|y| * stablePDFReal α 0 s 0 y) ≤ 1 := by
    linarith [h_lhs, h_norm_int, h_mono, hg_eval]
  calc |y| * stablePDFReal α 0 s 0 y
      = π⁻¹ * (π * (|y| * stablePDFReal α 0 s 0 y)) := by
        field_simp [Real.pi_pos.ne']
    _ ≤ π⁻¹ * 1 := mul_le_mul_of_nonneg_left hpi_le (inv_nonneg.mpr Real.pi_pos.le)
    _ = π⁻¹ := mul_one _

/-- Reduction of the whole-line derivative integral `∫ s, h(0, s) g(0, s, y)` to the half-line
sine integral over `Ioi 0` by odd/even symmetry. -/
theorem integral_linearMixFourierHG_zero_eq_Ioi {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα : 0 < α)
    (γ₁ γ₂ : ℝ≥0) (y : ℝ) :
    (∫ s : ℝ, (linearMixFourierH α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s : ℂ) *
        linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s y) =
      2 * Complex.I *
        (((-a₁₁ / a₂₁) * ((γ₁ : ℝ) * |a₂₁|) ^ α +
          (-a₁₂ / a₂₂) * ((γ₂ : ℝ) * |a₂₂|) ^ α : ℝ) : ℂ) *
        ((∫ u in Ioi (0 : ℝ),
          (-α * u ^ (α - 1) *
            Real.exp (-((linearMixScale α a₂₁ a₂₂ γ₁ γ₂ : ℝ) ^ α * u ^ α))) *
            Real.sin (u * y) : ℝ) : ℂ) := by
  set c := (-a₁₁ / a₂₁) * ((γ₁ : ℝ) * |a₂₁|) ^ α + (-a₁₂ / a₂₂) * ((γ₂ : ℝ) * |a₂₂|) ^ α
  set s_Y := linearMixScale α a₂₁ a₂₂ γ₁ γ₂
  let f_odd : ℝ → ℝ := fun s ↦
    α * c * Real.sign s * |s| ^ (α - 1) * Real.exp (-((s_Y : ℝ) ^ α * |s| ^ α)) * Real.cos (s * y)
  let f_even : ℝ → ℝ := fun u ↦
    (-α * u ^ (α - 1) * Real.exp (-((s_Y : ℝ) ^ α * u ^ α))) * Real.sin (u * y)
  have hsign_sin (s : ℝ) : Real.sign s * Real.sin (s * y) = Real.sin (|s| * y) := by
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · rw [Real.sign_of_neg hs, abs_of_neg hs, show -s * y = -(s * y) by ring, Real.sin_neg]
      ring
    · simp
    · rw [Real.sign_of_pos hs, abs_of_pos hs, one_mul]
  have hdecomp (s : ℝ) :
      (linearMixFourierH α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s : ℂ) *
          linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s y =
        (f_odd s : ℂ) + Complex.I * (c : ℂ) * (f_even |s| : ℂ) := by
    rw [linearMixFourierH_zero_left, linearMixFourierG_apply,
      linearMixJointCharFun_zero_left hα]
    have hcexp : Complex.exp (-(((s * y : ℝ) : ℂ) * Complex.I)) =
        (Real.cos (s * y) : ℂ) - (Real.sin (s * y) : ℂ) * Complex.I := by
      have harg : -(((s * y : ℝ) : ℂ) * Complex.I) = ((-(s * y) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [hcexp]
    change ((α * c * Real.sign s * |s| ^ (α - 1) : ℝ) : ℂ) *
        (((Real.exp (-((s_Y : ℝ) ^ α * |s| ^ α)) : ℝ) : ℂ) *
          ((Real.cos (s * y) : ℂ) - (Real.sin (s * y) : ℂ) * Complex.I)) =
      (f_odd s : ℂ) + Complex.I * (c : ℂ) * (f_even |s| : ℂ)
    dsimp only [f_odd, f_even]
    rw [← hsign_sin s]
    push_cast
    ring
  simp_rw [hdecomp]
  rcases eq_zero_or_pos s_Y with hs0 | hs_pos
  · have hsum_zero : |a₂₁| ^ α * (γ₁ : ℝ) ^ α + |a₂₂| ^ α * (γ₂ : ℝ) ^ α = 0 := by
      have hr := linearMixScale_rpow hα a₂₁ a₂₂ γ₁ γ₂
      change (s_Y : ℝ) ^ α = _ at hr
      rw [hs0, NNReal.coe_zero, Real.zero_rpow hα.ne'] at hr
      exact hr.symm
    have h1_nonneg : 0 ≤ |a₂₁| ^ α * (γ₁ : ℝ) ^ α := by positivity
    have h2_nonneg : 0 ≤ |a₂₂| ^ α * (γ₂ : ℝ) ^ α := by positivity
    have h1_zero : ((γ₁ : ℝ) * |a₂₁|) ^ α = 0 := by
      rw [Real.mul_rpow (NNReal.coe_nonneg _) (abs_nonneg _), mul_comm]; linarith
    have h2_zero : ((γ₂ : ℝ) * |a₂₂|) ^ α = 0 := by
      rw [Real.mul_rpow (NNReal.coe_nonneg _) (abs_nonneg _), mul_comm]; linarith
    have hc0 : c = 0 := by dsimp only [c]; rw [h1_zero, h2_zero]; ring
    simp [f_odd, hc0]
  · have hb := integrable_abs_rpow_sub_one_mul_exp_neg_rpow hα hs_pos
    have hf_odd_int : Integrable f_odd := by
      have hm : Measurable f_odd := by dsimp only [f_odd]; fun_prop
      refine (hb.const_mul |α * c|).mono' hm.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
      dsimp only [f_odd]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _), abs_of_pos (Real.exp_pos _)]
      have hsign : |Real.sign s| ≤ 1 := by
        rcases Real.sign_apply_eq s with h | h | h <;> simp [h]
      have hcos : |Real.cos (s * y)| ≤ 1 := Real.abs_cos_le_one (s * y)
      calc |α * c| * |Real.sign s| * |s| ^ (α - 1) *
            Real.exp (-((s_Y : ℝ) ^ α * |s| ^ α)) * |Real.cos (s * y)|
          ≤ |α * c| * 1 * |s| ^ (α - 1) * Real.exp (-((s_Y : ℝ) ^ α * |s| ^ α)) * 1 := by gcongr
        _ = |α * c| * (|s| ^ (α - 1) * Real.exp (-((s_Y : ℝ) ^ α * |s| ^ α))) := by ring
    have hf_even_int : Integrable (fun s : ℝ ↦ f_even |s|) := by
      have hm : Measurable (fun s : ℝ ↦ f_even |s|) := by dsimp only [f_even]; fun_prop
      refine (hb.const_mul |α|).mono' hm.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
      dsimp only [f_even]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _), abs_of_pos (Real.exp_pos _)]
      have hsin : |Real.sin (|s| * y)| ≤ 1 := Real.abs_sin_le_one (|s| * y)
      calc |α| * |s| ^ (α - 1) * Real.exp (-((s_Y : ℝ) ^ α * |s| ^ α)) * |Real.sin (|s| * y)|
          ≤ |α| * |s| ^ (α - 1) * Real.exp (-((s_Y : ℝ) ^ α * |s| ^ α)) * 1 := by gcongr
        _ = |α| * (|s| ^ (α - 1) * Real.exp (-((s_Y : ℝ) ^ α * |s| ^ α))) := by ring
    have hodd_zero : ∫ s : ℝ, (f_odd s : ℂ) = 0 := by
      have hneg_eq : (fun s : ℝ ↦ (f_odd (-s) : ℂ)) = fun s : ℝ ↦ -(f_odd s : ℂ) := by
        ext s; dsimp only [f_odd]; rw [Real.sign_neg, abs_neg, neg_mul, Real.cos_neg]
        push_cast; ring
      have hcomp := (Homeomorph.neg ℝ).measurableEmbedding.integral_map
        (μ := (volume : Measure ℝ)) (fun s : ℝ ↦ (f_odd s : ℂ))
      rw [show (Homeomorph.neg ℝ : ℝ → ℝ) = Neg.neg from rfl,
        Measure.map_neg_eq_self (volume : Measure ℝ)] at hcomp
      change (∫ s : ℝ, (f_odd s : ℂ)) = ∫ s : ℝ, (f_odd (-s) : ℂ) at hcomp
      rw [hneg_eq, integral_neg] at hcomp
      exact CharZero.eq_neg_self_iff.mp hcomp
    have h1_int : Integrable (fun s : ℝ ↦ (f_odd s : ℂ)) := hf_odd_int.ofReal
    have h2_int : Integrable (fun s : ℝ ↦ Complex.I * (c : ℂ) * (f_even |s| : ℂ)) :=
      hf_even_int.ofReal.const_mul (Complex.I * (c : ℂ))
    rw [integral_add h1_int h2_int,
      hodd_zero, zero_add, integral_const_mul, integral_complex_ofReal,
      integral_comp_abs (f := f_even)]
    push_cast
    ring

/-- Closed-form evaluation of `∫ s, h(0, s) g(0, s, y)` in terms of the marginal density
`p_Y(y) = stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y`. -/
theorem integral_linearMixFourierHG_zero_eq {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα : α ∈ Ioc 0 2)
    (ha₂₁ : a₂₁ ≠ 0) {γ₁ : ℝ≥0} (hγ₁ : 0 < γ₁) (γ₂ : ℝ≥0) (y : ℝ) :
    (∫ s : ℝ, (linearMixFourierH α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s : ℂ) *
        linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s y) =
      -(2 * π * Complex.I *
        (((-a₁₁ / a₂₁) * ((γ₁ : ℝ) * |a₂₁|) ^ α +
          (-a₁₂ / a₂₂) * ((γ₂ : ℝ) * |a₂₂|) ^ α : ℝ) : ℂ) /
        (((linearMixScale α a₂₁ a₂₂ γ₁ γ₂ : ℝ) ^ α : ℝ) : ℂ)) *
        (y : ℂ) * (stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y : ℂ) := by
  set s_Y := linearMixScale α a₂₁ a₂₂ γ₁ γ₂
  have hs_Y : 0 < s_Y := linearMixScale_pos hα.1 ha₂₁ hγ₁ γ₂
  have hs_Y_pow : (s_Y : ℝ) ^ α ≠ 0 :=
    (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hs_Y) α).ne'
  rw [integral_linearMixFourierHG_zero_eq_Ioi hα.1]
  have hsin := integral_Ioi_rpow_exp_neg_rpow_mul_sin hα hs_Y y
  have hpull : (∫ u in Ioi (0 : ℝ),
      (-α * (s_Y : ℝ) ^ α * u ^ (α - 1) * Real.exp (-((s_Y : ℝ) ^ α * u ^ α))) *
        Real.sin (u * y)) =
      (s_Y : ℝ) ^ α * ∫ u in Ioi (0 : ℝ),
        (-α * u ^ (α - 1) * Real.exp (-((s_Y : ℝ) ^ α * u ^ α))) * Real.sin (u * y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    ring
  rw [hpull] at hsin
  have hIoi : (∫ u in Ioi (0 : ℝ),
      (-α * u ^ (α - 1) * Real.exp (-((s_Y : ℝ) ^ α * u ^ α))) * Real.sin (u * y)) =
      (-π * y * stablePDFReal α 0 s_Y 0 y) / (s_Y : ℝ) ^ α := by
    rw [eq_div_iff hs_Y_pow, mul_comm, hsin]
  rw [hIoi]
  push_cast
  ring

/-- **Fourier-domain conditional expectation formula for all `0 < α ≤ 2`.**
For `α ∈ Ioc 0 2`, `a₂₁ ≠ 0`, and `0 < γ₁`, the Fourier-domain conditional expectation expression
`(2 * π * i * p_Y(y))⁻¹ * ∫ s, h(0, s) * g(0, s, y)` equals
`linearMixCondExp α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y` for every observation `y : ℝ`. -/
theorem linearMix_fourier_condExp_eq {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα : α ∈ Ioc 0 2)
    (ha₂₁ : a₂₁ ≠ 0) {γ₁ : ℝ≥0} (hγ₁ : 0 < γ₁) (γ₂ : ℝ≥0) (y : ℝ) :
    (2 * π * Complex.I *
        (stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y : ℂ))⁻¹ *
      (∫ s : ℝ, (linearMixFourierH α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s : ℂ) *
        linearMixFourierG α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s y) =
      (linearMixCondExp α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y : ℂ) := by
  have hpdf_pos := stablePDFReal_linearMixY_pos a₂₂ hα ha₂₁ hγ₁ γ₂ y
  have hpdf_ne : (stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpdf_pos.ne'
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hscale_eq : (linearMixScale α a₂₁ a₂₂ γ₁ γ₂ : ℝ) ^ α =
      (|a₂₁| * (γ₁ : ℝ)) ^ α + (|a₂₂| * (γ₂ : ℝ)) ^ α := by
    rw [linearMixScale_rpow hα.1,
      Real.mul_rpow (abs_nonneg _) (NNReal.coe_nonneg _),
      Real.mul_rpow (abs_nonneg _) (NNReal.coe_nonneg _)]
  rw [integral_linearMixFourierHG_zero_eq hα ha₂₁ hγ₁ γ₂ y, hscale_eq,
    linearMixCondExp_apply, linearMixCondExpCoeff_def]
  have hmul₁ : ((γ₁ : ℝ) * |a₂₁|) ^ α = (|a₂₁| * (γ₁ : ℝ)) ^ α := by rw [mul_comm]
  have hmul₂ : ((γ₂ : ℝ) * |a₂₂|) ^ α = (|a₂₂| * (γ₂ : ℝ)) ^ α := by rw [mul_comm]
  rw [hmul₁, hmul₂]
  push_cast
  field_simp [hpdf_ne, hpi_ne, Complex.I_ne_zero]
  ring

/-- Closed-form Leibniz derivative of `t ↦ linearMixFourierI α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t y` at
`t = 0` for all `α ∈ Ioc 0 2`. -/
theorem hasDerivAt_linearMixFourierI_zero_eq {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα : α ∈ Ioc 0 2)
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ linearMixFourierI α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t y)
      (-(2 * π * Complex.I *
        (((-a₁₁ / a₂₁) * ((γ₁ : ℝ) * |a₂₁|) ^ α +
          (-a₁₂ / a₂₂) * ((γ₂ : ℝ) * |a₂₂|) ^ α : ℝ) : ℂ) /
        (((linearMixScale α a₂₁ a₂₂ γ₁ γ₂ : ℝ) ^ α : ℝ) : ℂ)) *
        (y : ℂ) * (stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y : ℂ)) 0 := by
  rw [← integral_linearMixFourierHG_zero_eq hα ha₂₁ hγ₁ γ₂ y]
  exact hasDerivAt_linearMixFourierI_zero hα.1 ha₂₁ ha₂₂ hγ₁ hγ₂ y

end HalfLineFourierIdentities

end Papers.arxiv_2601_09554
