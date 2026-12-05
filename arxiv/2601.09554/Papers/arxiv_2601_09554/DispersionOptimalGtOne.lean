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
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Dispersion-Optimal Linear Estimator for Linear-Mix Stable Models (`α > 1`)

This module formalizes the estimation error distribution, first and second derivatives of the
dispersion objective, and the `α > 1` branch of the dispersion-optimal linear estimator from
Section III-B ("The Dispersion-Optimal Linear Estimator") of Chouity, Hannoun, Fahs, and
Abou-Faycal, *On Linear Estimators for some Stable Vectors* (`arXiv:2601.09554v1`).

Given independent symmetric `α`-stable (`SαS`) random variables `Z₁ ~ S(α, 0, γ₁, 0)` and
`Z₂ ~ S(α, 0, γ₂, 0)` with `0 < α ≤ 2`, the linear-mix model is
`X = a₁₁ Z₁ + a₁₂ Z₂` and `Y = a₂₁ Z₁ + a₂₂ Z₂`. For a linear estimator `a * Y`, the
estimation error `a * Y - X = (a₂₁ * a - a₁₁) Z₁ + (a₂₂ * a - a₁₂) Z₂` follows a symmetric
`α`-stable law with dispersion (scale parameter)
`γ_e(a) = (|a₂₁ * a - a₁₁| ^ α * γ₁ ^ α + |a₂₂ * a - a₁₂| ^ α * γ₂ ^ α) ^ (1 / α)`.

## Main declarations

* `Papers.arxiv_2601_09554.linearMixEstError`: pointwise estimation error `a * Y - X`.
* `Papers.arxiv_2601_09554.linearMixErrorObj`: the `α`-th power dispersion objective
  `|a₂₁ * a - a₁₁| ^ α * γ₁ ^ α + |a₂₂ * a - a₁₂| ^ α * γ₂ ^ α`.
* `Papers.arxiv_2601_09554.linearMixErrorDispersion`: the error dispersion
  `(linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a ^ α⁻¹).toNNReal`.
* `Papers.arxiv_2601_09554.hasLaw_linearMixEstError`: the estimation error has law
  `stableMeasure α 0 (linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a) 0`.
* `Papers.arxiv_2601_09554.hasDerivAt_linearMixErrorObj` and
  `Papers.arxiv_2601_09554.hasDerivAt_deriv_linearMixErrorObj`: first and second derivatives
  of the dispersion objective away from `a₁₁ / a₂₁` and `a₁₂ / a₂₂`.
* `Papers.arxiv_2601_09554.linearMixOptCoeffGtOne`: the dispersion-optimal coefficient for
  `1 < α`.
* `Papers.arxiv_2601_09554.hasDerivAt_linearMixErrorObj_optCoeffGtOne`,
  `Papers.arxiv_2601_09554.isMinOn_linearMixErrorObj_of_one_lt`,
  `Papers.arxiv_2601_09554.isMinOn_linearMixErrorDispersion_of_one_lt`,
  `Papers.arxiv_2601_09554.linearMixErrorObj_gt_of_ne_of_one_lt`, and
  `Papers.arxiv_2601_09554.linearMixErrorDispersion_gt_of_ne_of_one_lt`: stationary-point
  equation, global optimality, and strict uniqueness for `1 < α`.

## Source correspondence

* Equation `\eqref{eq:errscale}` -> `Papers.arxiv_2601_09554.linearMixErrorDispersion`,
  `Papers.arxiv_2601_09554.hasLaw_linearMixEstError`
* Equation `\eqref{eq:minerror}` -> `Papers.arxiv_2601_09554.linearMixErrorObj`
* Equations `\eqref{eq:dispderv}` and `\eqref{eq:dispderv2}` ->
  `Papers.arxiv_2601_09554.hasDerivAt_linearMixErrorObj`,
  `Papers.arxiv_2601_09554.hasDerivAt_deriv_linearMixErrorObj`
* Theorem `\label{thm:optimal_a_unified}` (`α > 1` branch) ->
  `Papers.arxiv_2601_09554.linearMixOptCoeffGtOne`,
  `Papers.arxiv_2601_09554.hasDerivAt_linearMixErrorObj_optCoeffGtOne`,
  `Papers.arxiv_2601_09554.isMinOn_linearMixErrorDispersion_of_one_lt`,
  `Papers.arxiv_2601_09554.linearMixErrorDispersion_gt_of_ne_of_one_lt`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped NNReal Topology

namespace Papers.arxiv_2601_09554

section Definitions

variable {Ω : Type*}

/-- Pointwise estimation error `a * Y ω - X ω` of the linear estimator `a * Y` for the
linear-mix model `X ω = a₁₁ * Z₁ ω + a₁₂ * Z₂ ω`, `Y ω = a₂₁ * Z₁ ω + a₂₂ * Z₂ ω`. -/
def linearMixEstError (a₁₁ a₁₂ a₂₁ a₂₂ a : ℝ) (Z₁ Z₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  a * linearMixY a₂₁ a₂₂ Z₁ Z₂ ω - linearMixX a₁₁ a₁₂ Z₁ Z₂ ω

theorem linearMixEstError_def (a₁₁ a₁₂ a₂₁ a₂₂ a : ℝ) (Z₁ Z₂ : Ω → ℝ) :
    linearMixEstError a₁₁ a₁₂ a₂₁ a₂₂ a Z₁ Z₂ =
      fun ω ↦ a * linearMixY a₂₁ a₂₂ Z₁ Z₂ ω - linearMixX a₁₁ a₁₂ Z₁ Z₂ ω := by
  rfl

@[simp, grind =]
theorem linearMixEstError_apply (a₁₁ a₁₂ a₂₁ a₂₂ a : ℝ) (Z₁ Z₂ : Ω → ℝ) (ω : Ω) :
    linearMixEstError a₁₁ a₁₂ a₂₁ a₂₂ a Z₁ Z₂ ω =
      a * (a₂₁ * Z₁ ω + a₂₂ * Z₂ ω) - (a₁₁ * Z₁ ω + a₁₂ * Z₂ ω) := by
  rw [linearMixEstError, linearMixY_apply, linearMixX_apply]

/-- The estimation error of a linear estimator in the linear-mix model is a linear combination
`(a₂₁ * a - a₁₁) * Z₁ ω + (a₂₂ * a - a₁₂) * Z₂ ω` of the underlying stable components. -/
theorem linearMixEstError_eq_comb (a₁₁ a₁₂ a₂₁ a₂₂ a : ℝ) (Z₁ Z₂ : Ω → ℝ) (ω : Ω) :
    linearMixEstError a₁₁ a₁₂ a₂₁ a₂₂ a Z₁ Z₂ ω =
      (a₂₁ * a - a₁₁) * Z₁ ω + (a₂₂ * a - a₁₂) * Z₂ ω := by
  simp only [linearMixEstError_apply]
  ring

/-- The `α`-th power `γ_e(a) ^ α = |a₂₁ * a - a₁₁| ^ α * γ₁ ^ α + |a₂₂ * a - a₁₂| ^ α * γ₂ ^ α`
of the estimation error dispersion for the linear estimator `a * Y` in the linear-mix model. -/
def linearMixErrorObj (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (a : ℝ) : ℝ :=
  |a₂₁ * a - a₁₁| ^ α * (γ₁ : ℝ) ^ α + |a₂₂ * a - a₁₂| ^ α * (γ₂ : ℝ) ^ α

theorem linearMixErrorObj_def (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ =
      fun a ↦ |a₂₁ * a - a₁₁| ^ α * (γ₁ : ℝ) ^ α + |a₂₂ * a - a₁₂| ^ α * (γ₂ : ℝ) ^ α := by
  rfl

@[simp, grind =]
theorem linearMixErrorObj_apply (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (a : ℝ) :
    linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a =
      |a₂₁ * a - a₁₁| ^ α * (γ₁ : ℝ) ^ α + |a₂₂ * a - a₁₂| ^ α * (γ₂ : ℝ) ^ α := by
  rfl

/-- The `α`-th power dispersion objective is always nonnegative. -/
theorem linearMixErrorObj_nonneg (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (a : ℝ) :
    0 ≤ linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a := by
  simp only [linearMixErrorObj_apply]
  positivity

/-- When `a₂₁ ≠ 0` and `a₂₂ ≠ 0`, the dispersion objective factors through the root locations
`k₁ = a₁₁ / a₂₁` and `k₂ = a₁₂ / a₂₂`. -/
theorem linearMixErrorObj_eq_factored {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0)
    (γ₁ γ₂ : ℝ≥0) (a : ℝ) :
    linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a =
      |a₂₁| ^ α * |a - a₁₁ / a₂₁| ^ α * (γ₁ : ℝ) ^ α +
        |a₂₂| ^ α * |a - a₁₂ / a₂₂| ^ α * (γ₂ : ℝ) ^ α := by
  have h₁ : a₂₁ * a - a₁₁ = a₂₁ * (a - a₁₁ / a₂₁) := by
    rw [mul_sub, mul_div_cancel₀ _ ha₂₁]
  have h₂ : a₂₂ * a - a₁₂ = a₂₂ * (a - a₁₂ / a₂₂) := by
    rw [mul_sub, mul_div_cancel₀ _ ha₂₂]
  simp only [linearMixErrorObj_apply, h₁, h₂, abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

/-- The dispersion (scale parameter)
`γ_e(a) = (|a₂₁ * a - a₁₁| ^ α * γ₁ ^ α + |a₂₂ * a - a₁₂| ^ α * γ₂ ^ α) ^ (1 / α)`
of the estimation error `a * Y - X` in the linear-mix model. -/
def linearMixErrorDispersion (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (a : ℝ) : ℝ≥0 :=
  (linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a ^ α⁻¹).toNNReal

theorem linearMixErrorDispersion_def (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (a : ℝ) :
    linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a =
      (linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a ^ α⁻¹).toNNReal := by
  rfl

@[simp, grind =]
theorem coe_linearMixErrorDispersion (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (a : ℝ) :
    (linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a : ℝ) =
      linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a ^ α⁻¹ := by
  rw [linearMixErrorDispersion_def]
  exact Real.coe_toNNReal _
    (Real.rpow_nonneg (linearMixErrorObj_nonneg α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a) _)

/-- For `0 < α`, raising the error dispersion to the power `α` recovers `linearMixErrorObj`. -/
theorem linearMixErrorDispersion_rpow {α : ℝ} (hα : 0 < α) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (γ₁ γ₂ : ℝ≥0) (a : ℝ) :
    (linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a : ℝ) ^ α =
      linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a := by
  rw [coe_linearMixErrorDispersion,
    ← Real.rpow_mul (linearMixErrorObj_nonneg α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a),
    inv_mul_cancel₀ hα.ne', Real.rpow_one]

/-- For `0 < α`, the error dispersion is monotone equivalent to `linearMixErrorObj`. -/
theorem linearMixErrorDispersion_le_iff {α : ℝ} (hα : 0 < α) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (γ₁ γ₂ : ℝ≥0) (a b : ℝ) :
    linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a ≤
      linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ b ↔
      linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a ≤
        linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ b := by
  rw [← NNReal.coe_le_coe, coe_linearMixErrorDispersion, coe_linearMixErrorDispersion]
  exact Real.rpow_le_rpow_iff
    (linearMixErrorObj_nonneg α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a)
    (linearMixErrorObj_nonneg α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ b)
    (inv_pos.mpr hα)

/-- For `0 < α`, strict inequality on the error dispersion is equivalent to strict inequality on
`linearMixErrorObj`. -/
theorem linearMixErrorDispersion_lt_iff {α : ℝ} (hα : 0 < α) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (γ₁ γ₂ : ℝ≥0) (a b : ℝ) :
    linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a <
      linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ b ↔
      linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a <
        linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ b := by
  rw [← NNReal.coe_lt_coe, coe_linearMixErrorDispersion, coe_linearMixErrorDispersion]
  exact Real.rpow_lt_rpow_iff
    (linearMixErrorObj_nonneg α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a)
    (linearMixErrorObj_nonneg α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ b)
    (inv_pos.mpr hα)

/-- For `0 < α`, a point `a₀` minimizes `linearMixErrorDispersion` on `s` if and only if it
minimizes `linearMixErrorObj` on `s`. -/
theorem isMinOn_linearMixErrorDispersion_iff {α : ℝ} (hα : 0 < α) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (γ₁ γ₂ : ℝ≥0) (s : Set ℝ) (a₀ : ℝ) :
    IsMinOn (linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) s a₀ ↔
      IsMinOn (linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) s a₀ := by
  simp only [IsMinOn, IsMinFilter, eventually_principal,
    linearMixErrorDispersion_le_iff hα]

end Definitions

section ErrorLaw

/-- For independent symmetric `α`-stable random variables `Z₁ ~ S(α, 0, γ₁, 0)` and
`Z₂ ~ S(α, 0, γ₂, 0)` with `0 < α ≤ 2`, the estimation error `a * Y - X` of the linear
estimator `a * Y` follows a symmetric `α`-stable law with scale parameter
`linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a`. -/
theorem hasLaw_linearMixEstError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z₁ Z₂ : Ω → ℝ} {α : ℝ} (hα : α ∈ Ioc 0 2) {γ₁ γ₂ : ℝ≥0}
    (hZ₁ : HasLaw Z₁ (stableMeasure α 0 γ₁ 0) P)
    (hZ₂ : HasLaw Z₂ (stableMeasure α 0 γ₂ 0) P)
    (hind : IndepFun Z₁ Z₂ P) (a₁₁ a₁₂ a₂₁ a₂₂ a : ℝ) :
    HasLaw (linearMixEstError a₁₁ a₁₂ a₂₁ a₂₂ a Z₁ Z₂)
      (stableMeasure α 0 (linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a) 0) P := by
  have hfun : linearMixEstError a₁₁ a₁₂ a₂₁ a₂₂ a Z₁ Z₂ =
      fun ω ↦ (a₂₁ * a - a₁₁) * Z₁ ω + (a₂₂ * a - a₁₂) * Z₂ ω := by
    ext ω
    exact linearMixEstError_eq_comb a₁₁ a₁₂ a₂₁ a₂₂ a Z₁ Z₂ ω
  have hscale : linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a =
      linearMixScale α (a₂₁ * a - a₁₁) (a₂₂ * a - a₁₂) γ₁ γ₂ := by
    rw [linearMixErrorDispersion_def, linearMixErrorObj_apply, linearMixScale_def]
  rw [hfun, hscale]
  exact hasLaw_linearMix_comb hα hZ₁ hZ₂ hind (a₂₁ * a - a₁₁) (a₂₂ * a - a₁₂)

end ErrorLaw

section Derivatives

private theorem hasDerivAt_abs_sub_rpow (α : ℝ) {x b : ℝ} (hxb : x ≠ b) :
    HasDerivAt (fun y : ℝ ↦ |y - b| ^ α)
      (α * Real.sign (x - b) * |x - b| ^ (α - 1)) x := by
  rcases lt_or_gt_of_ne hxb with h | h
  · have hsub : 0 < b - x := sub_pos.mpr h
    have h1 : HasDerivAt (fun y : ℝ ↦ (b - y) ^ α) (-α * (b - x) ^ (α - 1)) x := by
      simpa only [neg_mul, one_mul, id_eq] using
        ((hasDerivAt_id x).const_sub b).rpow_const (p := α) (Or.inl hsub.ne')
    have habs : |x - b| = b - x := by rw [abs_of_neg (sub_neg.mpr h)]; ring
    have heq : α * Real.sign (x - b) * |x - b| ^ (α - 1) = -α * (b - x) ^ (α - 1) := by
      rw [Real.sign_of_neg (sub_neg.mpr h), habs]; ring
    rw [heq]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y (hy : y < b)
    rw [show |y - b| = b - y by rw [abs_of_neg (sub_neg.mpr hy)]; ring]
  · have hsub : 0 < x - b := sub_pos.mpr h
    have h1 : HasDerivAt (fun y : ℝ ↦ (y - b) ^ α) (α * (x - b) ^ (α - 1)) x := by
      simpa only [one_mul, id_eq] using
        ((hasDerivAt_id x).sub_const b).rpow_const (p := α) (Or.inl hsub.ne')
    have heq : α * Real.sign (x - b) * |x - b| ^ (α - 1) = α * (x - b) ^ (α - 1) := by
      rw [Real.sign_of_pos hsub, abs_of_pos hsub]; ring
    rw [heq]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y (hy : b < y)
    rw [abs_of_pos (sub_pos.mpr hy)]

private theorem hasDerivAt_sign_mul_abs_sub_rpow (α : ℝ) {x b : ℝ} (hxb : x ≠ b) :
    HasDerivAt (fun y : ℝ ↦ Real.sign (y - b) * |y - b| ^ (α - 1))
      ((α - 1) * |x - b| ^ (α - 2)) x := by
  have h2 : α - 1 - 1 = α - 2 := by ring
  rcases lt_or_gt_of_ne hxb with h | h
  · have h1 := (hasDerivAt_abs_sub_rpow (α - 1) hxb).neg
    have heq : -((α - 1) * Real.sign (x - b) * |x - b| ^ (α - 1 - 1)) =
        (α - 1) * |x - b| ^ (α - 2) := by
      rw [Real.sign_of_neg (sub_neg.mpr h), h2]; ring
    rw [← heq]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y (hy : y < b)
    rw [Real.sign_of_neg (sub_neg.mpr hy), Pi.neg_apply]; ring
  · have h1 := hasDerivAt_abs_sub_rpow (α - 1) hxb
    have heq : (α - 1) * Real.sign (x - b) * |x - b| ^ (α - 1 - 1) =
        (α - 1) * |x - b| ^ (α - 2) := by
      rw [Real.sign_of_pos (sub_pos.mpr h), h2]; ring
    rw [← heq]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y (hy : b < y)
    rw [Real.sign_of_pos (sub_pos.mpr hy)]; ring

/-- First derivative of the `α`-th power error dispersion objective `linearMixErrorObj` away from
the non-smooth points `a₁₁ / a₂₁` and `a₁₂ / a₂₂`. -/
theorem hasDerivAt_linearMixErrorObj (α : ℝ) {a₁₁ a₁₂ a₂₁ a₂₂ a : ℝ}
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) (ha₁ : a ≠ a₁₁ / a₂₁) (ha₂ : a ≠ a₁₂ / a₂₂)
    (γ₁ γ₂ : ℝ≥0) :
    HasDerivAt (linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂)
      (α * |a₂₁| ^ α * Real.sign (a - a₁₁ / a₂₁) * |a - a₁₁ / a₂₁| ^ (α - 1) * (γ₁ : ℝ) ^ α +
        α * |a₂₂| ^ α * Real.sign (a - a₁₂ / a₂₂) * |a - a₁₂ / a₂₂| ^ (α - 1) *
          (γ₂ : ℝ) ^ α) a := by
  have hfun : linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ =
      fun x ↦ (|a₂₁| ^ α * (γ₁ : ℝ) ^ α) * |x - a₁₁ / a₂₁| ^ α +
        (|a₂₂| ^ α * (γ₂ : ℝ) ^ α) * |x - a₁₂ / a₂₂| ^ α := by
    ext x
    rw [linearMixErrorObj_eq_factored ha₂₁ ha₂₂]
    ring
  rw [hfun]
  convert ((hasDerivAt_abs_sub_rpow α ha₁).const_mul (|a₂₁| ^ α * (γ₁ : ℝ) ^ α)).add
    ((hasDerivAt_abs_sub_rpow α ha₂).const_mul (|a₂₂| ^ α * (γ₂ : ℝ) ^ α)) using 1
  ring

/-- Second derivative of the `α`-th power error dispersion objective `linearMixErrorObj` away from
`a₁₁ / a₂₁` and `a₁₂ / a₂₂`. -/
theorem hasDerivAt_deriv_linearMixErrorObj (α : ℝ) {a₁₁ a₁₂ a₂₁ a₂₂ a : ℝ}
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) (ha₁ : a ≠ a₁₁ / a₂₁) (ha₂ : a ≠ a₁₂ / a₂₂)
    (γ₁ γ₂ : ℝ≥0) :
    HasDerivAt (deriv (linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂))
      (α * (α - 1) * |a₂₁| ^ α * |a - a₁₁ / a₂₁| ^ (α - 2) * (γ₁ : ℝ) ^ α +
        α * (α - 1) * |a₂₂| ^ α * |a - a₁₂ / a₂₂| ^ (α - 2) * (γ₂ : ℝ) ^ α) a := by
  have hd : HasDerivAt
      (fun x ↦ (α * |a₂₁| ^ α * (γ₁ : ℝ) ^ α) *
          (Real.sign (x - a₁₁ / a₂₁) * |x - a₁₁ / a₂₁| ^ (α - 1)) +
        (α * |a₂₂| ^ α * (γ₂ : ℝ) ^ α) *
          (Real.sign (x - a₁₂ / a₂₂) * |x - a₁₂ / a₂₂| ^ (α - 1)))
      (α * (α - 1) * |a₂₁| ^ α * |a - a₁₁ / a₂₁| ^ (α - 2) * (γ₁ : ℝ) ^ α +
        α * (α - 1) * |a₂₂| ^ α * |a - a₁₂ / a₂₂| ^ (α - 2) * (γ₂ : ℝ) ^ α) a := by
    convert ((hasDerivAt_sign_mul_abs_sub_rpow α ha₁).const_mul
        (α * |a₂₁| ^ α * (γ₁ : ℝ) ^ α)).add
      ((hasDerivAt_sign_mul_abs_sub_rpow α ha₂).const_mul
        (α * |a₂₂| ^ α * (γ₂ : ℝ) ^ α)) using 1
    ring
  refine hd.congr_of_eventuallyEq ?_
  have hopen : IsOpen ({x : ℝ | x ≠ a₁₁ / a₂₁} ∩ {x : ℝ | x ≠ a₁₂ / a₂₂}) :=
    isOpen_ne.inter isOpen_ne
  filter_upwards [hopen.mem_nhds ⟨ha₁, ha₂⟩] with x ⟨hx₁, hx₂⟩
  rw [(hasDerivAt_linearMixErrorObj α ha₂₁ ha₂₂ hx₁ hx₂ γ₁ γ₂).deriv]
  ring

end Derivatives

section RegimeGtOne

/-- The dispersion-optimal linear estimator coefficient for `1 < α`:
`((|a₂₁| * γ₁) ^ (α / (α - 1)) * (a₁₁ / a₂₁) + (|a₂₂| * γ₂) ^ (α / (α - 1)) * (a₁₂ / a₂₂)) /
 ((|a₂₁| * γ₁) ^ (α / (α - 1)) + (|a₂₂| * γ₂) ^ (α / (α - 1)))`. -/
def linearMixOptCoeffGtOne (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) : ℝ :=
  ((|a₂₁| * (γ₁ : ℝ)) ^ (α / (α - 1)) * (a₁₁ / a₂₁) +
    (|a₂₂| * (γ₂ : ℝ)) ^ (α / (α - 1)) * (a₁₂ / a₂₂)) /
    ((|a₂₁| * (γ₁ : ℝ)) ^ (α / (α - 1)) + (|a₂₂| * (γ₂ : ℝ)) ^ (α / (α - 1)))

theorem linearMixOptCoeffGtOne_def (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ =
      ((|a₂₁| * (γ₁ : ℝ)) ^ (α / (α - 1)) * (a₁₁ / a₂₁) +
        (|a₂₂| * (γ₂ : ℝ)) ^ (α / (α - 1)) * (a₁₂ / a₂₂)) /
        ((|a₂₁| * (γ₁ : ℝ)) ^ (α / (α - 1)) + (|a₂₂| * (γ₂ : ℝ)) ^ (α / (α - 1))) := by
  rfl

private theorem rpow_young_identities {α u u₀ : ℝ} (hα : 1 < α) (hu : 0 ≤ u) (hu₀ : 0 ≤ u₀) :
    α⁻¹ + (α - 1) / α = 1 ∧
      (u ^ α) ^ α⁻¹ * (u₀ ^ α) ^ ((α - 1) / α) = u * u₀ ^ (α - 1) ∧
      α * (α⁻¹ * u ^ α + (α - 1) / α * u₀ ^ α) = u ^ α + (α - 1) * u₀ ^ α ∧
      u₀ ^ α + α * u₀ ^ (α - 1) * (u - u₀) = α * (u * u₀ ^ (α - 1)) - (α - 1) * u₀ ^ α := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inv_eq_one_div, ← add_div]
    simp [div_self hα0.ne']
  · rw [← Real.rpow_mul hu, mul_inv_cancel₀ hα0.ne', Real.rpow_one,
      ← Real.rpow_mul hu₀, mul_div_cancel₀ _ hα0.ne']
  · calc α * (α⁻¹ * u ^ α + (α - 1) / α * u₀ ^ α)
        = (α * α⁻¹) * u ^ α + (α * ((α - 1) / α)) * u₀ ^ α := by ring
      _ = u ^ α + (α - 1) * u₀ ^ α := by
          rw [mul_inv_cancel₀ hα0.ne', mul_div_cancel₀ _ hα0.ne', one_mul]
  · have hpow : u₀ ^ (α - 1) * u₀ = u₀ ^ α := by
      rcases hu₀.eq_or_lt with rfl | hu₀'
      · simp [Real.zero_rpow hα0.ne']
      · rw [← Real.rpow_add_one hu₀'.ne', sub_add_cancel]
    linear_combination -α * hpow

private theorem rpow_subgradient_le {α u u₀ : ℝ} (hα : 1 < α) (hu : 0 ≤ u) (hu₀ : 0 ≤ u₀) :
    u₀ ^ α + α * u₀ ^ (α - 1) * (u - u₀) ≤ u ^ α := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  obtain ⟨hw, hgm_eq, hrhs, hlhs⟩ := rpow_young_identities hα hu hu₀
  have hgm := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr hα0.le)
    (div_nonneg (sub_nonneg.mpr hα.le) hα0.le)
    (Real.rpow_nonneg hu α) (Real.rpow_nonneg hu₀ α) hw
  rw [hgm_eq] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm hα0.le
  linarith

private theorem rpow_subgradient_lt {α u u₀ : ℝ} (hα : 1 < α) (hu : 0 ≤ u) (hu₀ : 0 ≤ u₀)
    (hne : u ≠ u₀) :
    u₀ ^ α + α * u₀ ^ (α - 1) * (u - u₀) < u ^ α := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  obtain ⟨hw, hgm_eq, hrhs, hlhs⟩ := rpow_young_identities hα hu hu₀
  have hp_ne : u ^ α ≠ u₀ ^ α := by
    intro heq
    have := congrArg (fun x : ℝ ↦ x ^ α⁻¹) heq
    rw [← Real.rpow_mul hu, ← Real.rpow_mul hu₀, mul_inv_cancel₀ hα0.ne',
      Real.rpow_one, Real.rpow_one] at this
    exact hne this
  have hgm := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos (inv_pos.mpr hα0)
    (div_pos (sub_pos.mpr hα) hα0)
    (Real.rpow_nonneg hu α) (Real.rpow_nonneg hu₀ α) hw).mpr hp_ne
  rw [hgm_eq] at hgm
  have hmul := mul_lt_mul_of_pos_left hgm hα0
  linarith

private theorem sign_mul_self_eq_abs (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

private theorem sign_mul_le_abs (x y : ℝ) : Real.sign x * y ≤ |y| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, neg_one_mul]; exact neg_le_abs y
  · simp
  · rw [Real.sign_of_pos hx, one_mul]; exact le_abs_self y

private theorem abs_rpow_subgradient_le {α t t₀ : ℝ} (hα : 1 < α) :
    |t₀| ^ α + α * Real.sign t₀ * |t₀| ^ (α - 1) * (t - t₀) ≤ |t| ^ α := by
  have h1 : Real.sign t₀ * (t - t₀) ≤ |t| - |t₀| := by
    rw [mul_sub, sign_mul_self_eq_abs]
    exact sub_le_sub_right (sign_mul_le_abs t₀ t) _
  have hcoeff : 0 ≤ α * |t₀| ^ (α - 1) := by
    have : 0 ≤ α := (zero_lt_one.trans hα).le
    positivity
  have h2 : α * Real.sign t₀ * |t₀| ^ (α - 1) * (t - t₀) ≤
      α * |t₀| ^ (α - 1) * (|t| - |t₀|) := by
    calc α * Real.sign t₀ * |t₀| ^ (α - 1) * (t - t₀)
        = (α * |t₀| ^ (α - 1)) * (Real.sign t₀ * (t - t₀)) := by ring
      _ ≤ (α * |t₀| ^ (α - 1)) * (|t| - |t₀|) := mul_le_mul_of_nonneg_left h1 hcoeff
  have h3 := rpow_subgradient_le hα (abs_nonneg t) (abs_nonneg t₀)
  linarith

private theorem abs_rpow_subgradient_lt {α t t₀ : ℝ} (hα : 1 < α) (hne : t ≠ t₀) :
    |t₀| ^ α + α * Real.sign t₀ * |t₀| ^ (α - 1) * (t - t₀) < |t| ^ α := by
  by_cases habs : |t| = |t₀|
  · have ht₀ : t₀ ≠ 0 := by
      rintro rfl
      simp only [abs_zero, abs_eq_zero] at habs
      exact hne habs
    have hsign_lt : Real.sign t₀ * t < |t| := by
      have ht : t = -t₀ := (abs_eq_abs.mp habs).resolve_left hne
      rw [habs, ht, mul_neg, sign_mul_self_eq_abs]
      linarith [abs_pos.mpr ht₀]
    have h1 : Real.sign t₀ * (t - t₀) < |t| - |t₀| := by
      rw [mul_sub, sign_mul_self_eq_abs]
      exact sub_lt_sub_right hsign_lt _
    have hcoeff : 0 < α * |t₀| ^ (α - 1) :=
      mul_pos (zero_lt_one.trans hα) (Real.rpow_pos_of_pos (abs_pos.mpr ht₀) _)
    have h2 : α * Real.sign t₀ * |t₀| ^ (α - 1) * (t - t₀) <
        α * |t₀| ^ (α - 1) * (|t| - |t₀|) := by
      calc α * Real.sign t₀ * |t₀| ^ (α - 1) * (t - t₀)
          = (α * |t₀| ^ (α - 1)) * (Real.sign t₀ * (t - t₀)) := by ring
        _ < (α * |t₀| ^ (α - 1)) * (|t| - |t₀|) := mul_lt_mul_of_pos_left h1 hcoeff
    have h3 := rpow_subgradient_le hα (abs_nonneg t) (abs_nonneg t₀)
    linarith
  · have h1 : Real.sign t₀ * (t - t₀) ≤ |t| - |t₀| := by
      rw [mul_sub, sign_mul_self_eq_abs]
      exact sub_le_sub_right (sign_mul_le_abs t₀ t) _
    have hcoeff : 0 ≤ α * |t₀| ^ (α - 1) := by
      have : 0 ≤ α := (zero_lt_one.trans hα).le
      positivity
    have h2 : α * Real.sign t₀ * |t₀| ^ (α - 1) * (t - t₀) ≤
        α * |t₀| ^ (α - 1) * (|t| - |t₀|) := by
      calc α * Real.sign t₀ * |t₀| ^ (α - 1) * (t - t₀)
          = (α * |t₀| ^ (α - 1)) * (Real.sign t₀ * (t - t₀)) := by ring
        _ ≤ (α * |t₀| ^ (α - 1)) * (|t| - |t₀|) := mul_le_mul_of_nonneg_left h1 hcoeff
    have h3 := rpow_subgradient_lt hα (abs_nonneg t) (abs_nonneg t₀) habs
    linarith

private theorem linearMixOptCoeffGtOne_sub_fst_div (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ - a₁₁ / a₂₁ =
      ((|a₂₂| * (γ₂ : ℝ)) ^ (α / (α - 1)) /
        ((|a₂₁| * (γ₁ : ℝ)) ^ (α / (α - 1)) + (|a₂₂| * (γ₂ : ℝ)) ^ (α / (α - 1)))) *
        (a₁₂ / a₂₂ - a₁₁ / a₂₁) := by
  have hden : 0 < (|a₂₁| * (γ₁ : ℝ)) ^ (α / (α - 1)) + (|a₂₂| * (γ₂ : ℝ)) ^ (α / (α - 1)) :=
    add_pos
      (Real.rpow_pos_of_pos (mul_pos (abs_pos.mpr ha₂₁) (NNReal.coe_pos.mpr hγ₁)) _)
      (Real.rpow_pos_of_pos (mul_pos (abs_pos.mpr ha₂₂) (NNReal.coe_pos.mpr hγ₂)) _)
  rw [linearMixOptCoeffGtOne_def]
  field_simp [hden.ne']
  ring

private theorem linearMixOptCoeffGtOne_sub_snd_div (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ - a₁₂ / a₂₂ =
      ((|a₂₁| * (γ₁ : ℝ)) ^ (α / (α - 1)) /
        ((|a₂₁| * (γ₁ : ℝ)) ^ (α / (α - 1)) + (|a₂₂| * (γ₂ : ℝ)) ^ (α / (α - 1)))) *
        -(a₁₂ / a₂₂ - a₁₁ / a₂₁) := by
  have hden : 0 < (|a₂₁| * (γ₁ : ℝ)) ^ (α / (α - 1)) + (|a₂₂| * (γ₂ : ℝ)) ^ (α / (α - 1)) :=
    add_pos
      (Real.rpow_pos_of_pos (mul_pos (abs_pos.mpr ha₂₁) (NNReal.coe_pos.mpr hγ₁)) _)
      (Real.rpow_pos_of_pos (mul_pos (abs_pos.mpr ha₂₂) (NNReal.coe_pos.mpr hγ₂)) _)
  rw [linearMixOptCoeffGtOne_def]
  field_simp [hden.ne']
  ring

private theorem optCoeffGtOne_subgradient_sum_zero {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα : 1 < α)
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    let a₀ := linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂
    α * |a₂₁| ^ α * Real.sign (a₀ - a₁₁ / a₂₁) * |a₀ - a₁₁ / a₂₁| ^ (α - 1) * (γ₁ : ℝ) ^ α +
      α * |a₂₂| ^ α * Real.sign (a₀ - a₁₂ / a₂₂) * |a₀ - a₁₂ / a₂₂| ^ (α - 1) * (γ₂ : ℝ) ^ α =
      0 := by
  dsimp only
  set w₁ := |a₂₁| * (γ₁ : ℝ)
  set w₂ := |a₂₂| * (γ₂ : ℝ)
  set q := α / (α - 1)
  set k₁ := a₁₁ / a₂₁
  set k₂ := a₁₂ / a₂₂
  set a₀ := linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂
  have hw₁ : 0 < w₁ := mul_pos (abs_pos.mpr ha₂₁) (NNReal.coe_pos.mpr hγ₁)
  have hw₂ : 0 < w₂ := mul_pos (abs_pos.mpr ha₂₂) (NNReal.coe_pos.mpr hγ₂)
  have hw₁q : 0 < w₁ ^ q := Real.rpow_pos_of_pos hw₁ q
  have hw₂q : 0 < w₂ ^ q := Real.rpow_pos_of_pos hw₂ q
  have hden : 0 < w₁ ^ q + w₂ ^ q := add_pos hw₁q hw₂q
  have hc₁ : 0 < w₂ ^ q / (w₁ ^ q + w₂ ^ q) := div_pos hw₂q hden
  have hc₂ : 0 < w₁ ^ q / (w₁ ^ q + w₂ ^ q) := div_pos hw₁q hden
  have hsub₁ := linearMixOptCoeffGtOne_sub_fst_div α a₁₁ a₁₂ a₂₁ a₂₂ ha₂₁ ha₂₂ hγ₁ hγ₂
  have hsub₂ := linearMixOptCoeffGtOne_sub_snd_div α a₁₁ a₁₂ a₂₁ a₂₂ ha₂₁ ha₂₂ hγ₁ hγ₂
  have hsign_pos_mul (c x : ℝ) (hc : 0 < c) : Real.sign (c * x) = Real.sign x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hx), Real.sign_of_neg hx]
    · simp
    · rw [Real.sign_of_pos (mul_pos hc hx), Real.sign_of_pos hx]
  have hs₁ : Real.sign (a₀ - k₁) = Real.sign (k₂ - k₁) := by
    rw [hsub₁, hsign_pos_mul _ _ hc₁]
  have hs₂ : Real.sign (a₀ - k₂) = -Real.sign (k₂ - k₁) := by
    rw [hsub₂, hsign_pos_mul _ _ hc₂, Real.sign_neg]
  have hq_mul : q * (α - 1) = α := div_mul_cancel₀ α (sub_ne_zero.mpr hα.ne')
  have hpow₁ : |a₀ - k₁| ^ (α - 1) =
      w₂ ^ α / (w₁ ^ q + w₂ ^ q) ^ (α - 1) * |k₂ - k₁| ^ (α - 1) := by
    rw [hsub₁, abs_mul, abs_of_pos hc₁, Real.mul_rpow hc₁.le (abs_nonneg _),
      Real.div_rpow hw₂q.le hden.le, ← Real.rpow_mul hw₂.le, hq_mul]
  have hpow₂ : |a₀ - k₂| ^ (α - 1) =
      w₁ ^ α / (w₁ ^ q + w₂ ^ q) ^ (α - 1) * |k₂ - k₁| ^ (α - 1) := by
    rw [hsub₂, abs_mul, abs_of_pos hc₂, abs_neg, Real.mul_rpow hc₂.le (abs_nonneg _),
      Real.div_rpow hw₁q.le hden.le, ← Real.rpow_mul hw₁.le, hq_mul]
  have hw₁α : |a₂₁| ^ α * (γ₁ : ℝ) ^ α = w₁ ^ α :=
    (Real.mul_rpow (abs_nonneg _) (NNReal.coe_nonneg _)).symm
  have hw₂α : |a₂₂| ^ α * (γ₂ : ℝ) ^ α = w₂ ^ α :=
    (Real.mul_rpow (abs_nonneg _) (NNReal.coe_nonneg _)).symm
  rw [hs₁, hs₂, hpow₁, hpow₂]
  linear_combination
    (α * (w₂ ^ α / (w₁ ^ q + w₂ ^ q) ^ (α - 1)) *
      Real.sign (k₂ - k₁) * |k₂ - k₁| ^ (α - 1)) * hw₁α -
    (α * (w₁ ^ α / (w₁ ^ q + w₂ ^ q) ^ (α - 1)) *
      Real.sign (k₂ - k₁) * |k₂ - k₁| ^ (α - 1)) * hw₂α

private theorem linearMixErrorObj_optCoeffGtOne_subgradient_eq {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hα : 1 < α) (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (a : ℝ) :
    let a₀ := linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂
    linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a₀ =
      |a₂₁| ^ α * (γ₁ : ℝ) ^ α *
        (|a₀ - a₁₁ / a₂₁| ^ α +
          α * Real.sign (a₀ - a₁₁ / a₂₁) * |a₀ - a₁₁ / a₂₁| ^ (α - 1) *
            (a - a₁₁ / a₂₁ - (a₀ - a₁₁ / a₂₁))) +
      |a₂₂| ^ α * (γ₂ : ℝ) ^ α *
        (|a₀ - a₁₂ / a₂₂| ^ α +
          α * Real.sign (a₀ - a₁₂ / a₂₂) * |a₀ - a₁₂ / a₂₂| ^ (α - 1) *
            (a - a₁₂ / a₂₂ - (a₀ - a₁₂ / a₂₂))) := by
  dsimp only
  let a₀ := linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂
  have h0 := optCoeffGtOne_subgradient_sum_zero (a₁₁ := a₁₁) (a₁₂ := a₁₂)
    hα ha₂₁ ha₂₂ hγ₁ hγ₂
  dsimp only at h0
  rw [linearMixErrorObj_eq_factored ha₂₁ ha₂₂]
  linear_combination -(a - a₀) * h0

/-- When the mixing matrix is full-rank (`a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0`) with `a₂₁ ≠ 0`, `a₂₂ ≠ 0`,
and positive scales `0 < γ₁`, `0 < γ₂`, the optimal coefficient `linearMixOptCoeffGtOne` for
`1 < α` is strictly distinct from both root locations `a₁₁ / a₂₁` and `a₁₂ / a₂₂`, and is a
stationary point (`HasDerivAt ... 0`) of `linearMixErrorObj`. -/
theorem hasDerivAt_linearMixErrorObj_optCoeffGtOne {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα : 1 < α)
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    HasDerivAt (linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) 0
      (linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) := by
  have hk_ne : a₁₂ / a₂₂ - a₁₁ / a₂₁ ≠ 0 := by
    rw [div_sub_div _ _ ha₂₂ ha₂₁]
    exact div_ne_zero (fun h ↦ hdet (by linarith)) (mul_ne_zero ha₂₂ ha₂₁)
  have hden : 0 < (|a₂₁| * (γ₁ : ℝ)) ^ (α / (α - 1)) + (|a₂₂| * (γ₂ : ℝ)) ^ (α / (α - 1)) :=
    add_pos
      (Real.rpow_pos_of_pos (mul_pos (abs_pos.mpr ha₂₁) (NNReal.coe_pos.mpr hγ₁)) _)
      (Real.rpow_pos_of_pos (mul_pos (abs_pos.mpr ha₂₂) (NNReal.coe_pos.mpr hγ₂)) _)
  have hc₁ : 0 < (|a₂₂| * (γ₂ : ℝ)) ^ (α / (α - 1)) /
      ((|a₂₁| * (γ₁ : ℝ)) ^ (α / (α - 1)) + (|a₂₂| * (γ₂ : ℝ)) ^ (α / (α - 1))) :=
    div_pos (Real.rpow_pos_of_pos (mul_pos (abs_pos.mpr ha₂₂) (NNReal.coe_pos.mpr hγ₂)) _) hden
  have hc₂ : 0 < (|a₂₁| * (γ₁ : ℝ)) ^ (α / (α - 1)) /
      ((|a₂₁| * (γ₁ : ℝ)) ^ (α / (α - 1)) + (|a₂₂| * (γ₂ : ℝ)) ^ (α / (α - 1))) :=
    div_pos (Real.rpow_pos_of_pos (mul_pos (abs_pos.mpr ha₂₁) (NNReal.coe_pos.mpr hγ₁)) _) hden
  have ha₁ : linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ ≠ a₁₁ / a₂₁ := by
    rw [← sub_ne_zero, linearMixOptCoeffGtOne_sub_fst_div α a₁₁ a₁₂ a₂₁ a₂₂ ha₂₁ ha₂₂ hγ₁ hγ₂]
    exact mul_ne_zero hc₁.ne' hk_ne
  have ha₂ : linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ ≠ a₁₂ / a₂₂ := by
    rw [← sub_ne_zero, linearMixOptCoeffGtOne_sub_snd_div α a₁₁ a₁₂ a₂₁ a₂₂ ha₂₁ ha₂₂ hγ₁ hγ₂]
    exact mul_ne_zero hc₂.ne' (neg_ne_zero.mpr hk_ne)
  have hd := hasDerivAt_linearMixErrorObj α ha₂₁ ha₂₂ ha₁ ha₂ γ₁ γ₂
  have h0 := optCoeffGtOne_subgradient_sum_zero (a₁₁ := a₁₁) (a₁₂ := a₁₂)
    hα ha₂₁ ha₂₂ hγ₁ hγ₂
  dsimp only at h0
  rwa [h0] at hd

/-- For `1 < α`, `linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂` globally minimizes the
`α`-th power error dispersion objective `linearMixErrorObj` over `ℝ`. -/
theorem isMinOn_linearMixErrorObj_of_one_lt {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα : 1 < α)
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    IsMinOn (linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) univ
      (linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) := by
  intro a _
  let a₀ := linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂
  have h1 := mul_le_mul_of_nonneg_left
    (abs_rpow_subgradient_le (t := a - a₁₁ / a₂₁) (t₀ := a₀ - a₁₁ / a₂₁) hα)
    (by positivity : 0 ≤ |a₂₁| ^ α * (γ₁ : ℝ) ^ α)
  have h2 := mul_le_mul_of_nonneg_left
    (abs_rpow_subgradient_le (t := a - a₁₂ / a₂₂) (t₀ := a₀ - a₁₂ / a₂₂) hα)
    (by positivity : 0 ≤ |a₂₂| ^ α * (γ₂ : ℝ) ^ α)
  change linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a₀ ≤
    linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a
  rw [linearMixErrorObj_optCoeffGtOne_subgradient_eq hα ha₂₁ ha₂₂ hγ₁ hγ₂ a,
    linearMixErrorObj_eq_factored ha₂₁ ha₂₂]
  have hrhs :
      |a₂₁| ^ α * |a - a₁₁ / a₂₁| ^ α * (γ₁ : ℝ) ^ α +
        |a₂₂| ^ α * |a - a₁₂ / a₂₂| ^ α * (γ₂ : ℝ) ^ α =
      |a₂₁| ^ α * (γ₁ : ℝ) ^ α * |a - a₁₁ / a₂₁| ^ α +
        |a₂₂| ^ α * (γ₂ : ℝ) ^ α * |a - a₁₂ / a₂₂| ^ α := by
    ring
  rw [hrhs]
  exact add_le_add h1 h2

/-- For `1 < α`, `linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂` globally minimizes the
estimation error dispersion `linearMixErrorDispersion` over `ℝ`. -/
theorem isMinOn_linearMixErrorDispersion_of_one_lt {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hα : 1 < α)
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    IsMinOn (linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) univ
      (linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) :=
  (isMinOn_linearMixErrorDispersion_iff (zero_lt_one.trans hα) a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ univ _).mpr
    (isMinOn_linearMixErrorObj_of_one_lt hα ha₂₁ ha₂₂ hγ₁ hγ₂)

/-- Strict uniqueness of the dispersion objective minimizer for `1 < α`: any coefficient
`a ≠ linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂` yields a strictly larger objective value. -/
theorem linearMixErrorObj_gt_of_ne_of_one_lt {α a₁₁ a₁₂ a₂₁ a₂₂ a : ℝ} (hα : 1 < α)
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (ha : a ≠ linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) :
    linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂
        (linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) <
      linearMixErrorObj α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a := by
  let a₀ := linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂
  have hw₁ : 0 < |a₂₁| ^ α * (γ₁ : ℝ) ^ α :=
    mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr ha₂₁) _)
      (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hγ₁) _)
  have hw₂ : 0 < |a₂₂| ^ α * (γ₂ : ℝ) ^ α :=
    mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr ha₂₂) _)
      (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hγ₂) _)
  have hne₁ : a - a₁₁ / a₂₁ ≠ a₀ - a₁₁ / a₂₁ := fun h ↦ ha (sub_left_inj.mp h)
  have hne₂ : a - a₁₂ / a₂₂ ≠ a₀ - a₁₂ / a₂₂ := fun h ↦ ha (sub_left_inj.mp h)
  have h1 := mul_lt_mul_of_pos_left
    (abs_rpow_subgradient_lt (t := a - a₁₁ / a₂₁) (t₀ := a₀ - a₁₁ / a₂₁) hα hne₁) hw₁
  have h2 := mul_lt_mul_of_pos_left
    (abs_rpow_subgradient_lt (t := a - a₁₂ / a₂₂) (t₀ := a₀ - a₁₂ / a₂₂) hα hne₂) hw₂
  rw [linearMixErrorObj_optCoeffGtOne_subgradient_eq hα ha₂₁ ha₂₂ hγ₁ hγ₂ a,
    linearMixErrorObj_eq_factored ha₂₁ ha₂₂]
  have hrhs :
      |a₂₁| ^ α * |a - a₁₁ / a₂₁| ^ α * (γ₁ : ℝ) ^ α +
        |a₂₂| ^ α * |a - a₁₂ / a₂₂| ^ α * (γ₂ : ℝ) ^ α =
      |a₂₁| ^ α * (γ₁ : ℝ) ^ α * |a - a₁₁ / a₂₁| ^ α +
        |a₂₂| ^ α * (γ₂ : ℝ) ^ α * |a - a₁₂ / a₂₂| ^ α := by
    ring
  rw [hrhs]
  exact add_lt_add h1 h2

/-- Strict uniqueness of the dispersion-optimal linear estimator for `1 < α`: any coefficient
`a ≠ linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂` yields a strictly larger error dispersion. -/
theorem linearMixErrorDispersion_gt_of_ne_of_one_lt {α a₁₁ a₁₂ a₂₁ a₂₂ a : ℝ} (hα : 1 < α)
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (ha : a ≠ linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) :
    linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂
        (linearMixOptCoeffGtOne α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂) <
      linearMixErrorDispersion α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ a :=
  (linearMixErrorDispersion_lt_iff (zero_lt_one.trans hα) a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ _ _).mpr
    (linearMixErrorObj_gt_of_ne_of_one_lt hα ha₂₁ ha₂₂ hγ₁ hγ₂ ha)

end RegimeGtOne

end Papers.arxiv_2601_09554
