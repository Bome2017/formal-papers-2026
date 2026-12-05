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

public import TauCeti.Probability.Distributions.Stable.Operations
public import TauCeti.Probability.Distributions.Stable.PDF
public import Mathlib.Probability.Kernel.WithDensity
import TauCeti.Probability.Distributions.Stable.Support
import Mathlib.Probability.Independence.Integration

/-!
# Linear-Mix Symmetric Alpha-Stable Model Definitions

This module defines the linear-mix symmetric `α`-stable (`SαS`) vector model from Section II
(`\eqref{eq:linmixgen}`, `\eqref{eq:Cond}`) and Section III-A of Chouity, Hannoun, Fahs, and
Abou-Faycal, *On Linear Estimators for some Stable Vectors* (`arXiv:2601.09554v1`).

Given independent symmetric `α`-stable random variables `Z₁ ~ S(α, 0, γ₁, 0)` and
`Z₂ ~ S(α, 0, γ₂, 0)` with `0 < α ≤ 2`, we define the linear-mix components `X = a₁₁ Z₁ + a₁₂ Z₂`
and `Y = a₂₁ Z₁ + a₂₂ Z₂`, their marginal `SαS` laws and scales, their joint characteristic
function `\phi_{X,Y}(t, s)`, their joint and conditional densities `p_{X,Y}(x, y)` and
`p_{X|Y}(x | y)`, the conditional distribution measure and Markov kernel, and the linear
conditional expectation slope and estimator.

## Main declarations

* `Papers.arxiv_2601_09554.linearMixX`, `Papers.arxiv_2601_09554.linearMixY`:
  linear-mix vector components `X = a₁₁ Z₁ + a₁₂ Z₂` and `Y = a₂₁ Z₁ + a₂₂ Z₂`.
* `Papers.arxiv_2601_09554.linearMixScale`: marginal scale parameter
  `(|c₁| ^ α * γ₁ ^ α + |c₂| ^ α * γ₂ ^ α) ^ (1 / α)`.
* `Papers.arxiv_2601_09554.hasLaw_linearMix_comb`,
  `Papers.arxiv_2601_09554.hasLaw_linearMixX`,
  `Papers.arxiv_2601_09554.hasLaw_linearMixY`,
  `Papers.arxiv_2601_09554.stablePDFReal_linearMixY_pos`: marginal `SαS` laws and positivity
  of the observation density `p_Y(y)`.
* `Papers.arxiv_2601_09554.linearMixJointCharFun`,
  `Papers.arxiv_2601_09554.integral_exp_linearMixXY`,
  `Papers.arxiv_2601_09554.linearMixJointCharFun_eq_factored`,
  `Papers.arxiv_2601_09554.linearMixJointCharFun_zero_left`: joint characteristic function.
* `Papers.arxiv_2601_09554.linearMixJointPDFReal`,
  `Papers.arxiv_2601_09554.linearMixCondPDFReal`,
  `Papers.arxiv_2601_09554.linearMixCondMeasure`,
  `Papers.arxiv_2601_09554.linearMixCondKernel`: joint density, conditional density, and
  conditional probability kernel of `X` given `Y = y`.
* `Papers.arxiv_2601_09554.linearMixCondExpCoeff`,
  `Papers.arxiv_2601_09554.linearMixCondExp`: linear conditional expectation slope and
  estimator.

## Source correspondence

* Equations `\eqref{eq:linmixgen}` and `\eqref{eq:Cond}` ->
  `Papers.arxiv_2601_09554.linearMixX`, `Papers.arxiv_2601_09554.linearMixY`,
  `Papers.arxiv_2601_09554.linearMixScale`, `Papers.arxiv_2601_09554.hasLaw_linearMixX`,
  `Papers.arxiv_2601_09554.hasLaw_linearMixY`
* Equations `\eqref{eq:indZ12}` and `\eqref{eq:jointcharadef}` ->
  `Papers.arxiv_2601_09554.linearMixJointCharFun`,
  `Papers.arxiv_2601_09554.integral_exp_linearMixXY`,
  `Papers.arxiv_2601_09554.linearMixJointCharFun_eq_factored`
* Theorem `\label{th:linearcondexp}` and Equation `\eqref{eq:condexpct}` ->
  `Papers.arxiv_2601_09554.linearMixCondExpCoeff`, `Papers.arxiv_2601_09554.linearMixCondExp`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Complex
open scoped NNReal ENNReal Real

namespace Papers.arxiv_2601_09554

section LinearMixModel

variable {Ω : Type*}

/-- First component `X ω = a₁₁ * Z₁ ω + a₁₂ * Z₂ ω` of the linear-mix stable vector model. -/
def linearMixX (a₁₁ a₁₂ : ℝ) (Z₁ Z₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  a₁₁ * Z₁ ω + a₁₂ * Z₂ ω

theorem linearMixX_def (a₁₁ a₁₂ : ℝ) (Z₁ Z₂ : Ω → ℝ) :
    linearMixX a₁₁ a₁₂ Z₁ Z₂ = fun ω ↦ a₁₁ * Z₁ ω + a₁₂ * Z₂ ω := by rfl

@[simp, grind =]
theorem linearMixX_apply (a₁₁ a₁₂ : ℝ) (Z₁ Z₂ : Ω → ℝ) (ω : Ω) :
    linearMixX a₁₁ a₁₂ Z₁ Z₂ ω = a₁₁ * Z₁ ω + a₁₂ * Z₂ ω := by rfl

@[fun_prop]
theorem measurable_linearMixX [MeasurableSpace Ω] (a₁₁ a₁₂ : ℝ) {Z₁ Z₂ : Ω → ℝ}
    (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) :
    Measurable (linearMixX a₁₁ a₁₂ Z₁ Z₂) := by
  rw [linearMixX_def]
  fun_prop

/-- Second component (observation) `Y ω = a₂₁ * Z₁ ω + a₂₂ * Z₂ ω` of the linear-mix stable
vector model. -/
def linearMixY (a₂₁ a₂₂ : ℝ) (Z₁ Z₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  a₂₁ * Z₁ ω + a₂₂ * Z₂ ω

theorem linearMixY_def (a₂₁ a₂₂ : ℝ) (Z₁ Z₂ : Ω → ℝ) :
    linearMixY a₂₁ a₂₂ Z₁ Z₂ = fun ω ↦ a₂₁ * Z₁ ω + a₂₂ * Z₂ ω := by rfl

@[simp, grind =]
theorem linearMixY_apply (a₂₁ a₂₂ : ℝ) (Z₁ Z₂ : Ω → ℝ) (ω : Ω) :
    linearMixY a₂₁ a₂₂ Z₁ Z₂ ω = a₂₁ * Z₁ ω + a₂₂ * Z₂ ω := by rfl

@[fun_prop]
theorem measurable_linearMixY [MeasurableSpace Ω] (a₂₁ a₂₂ : ℝ) {Z₁ Z₂ : Ω → ℝ}
    (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) :
    Measurable (linearMixY a₂₁ a₂₂ Z₁ Z₂) := by
  rw [linearMixY_def]
  fun_prop

/-- Marginal scale (dispersion) parameter `(|c₁| ^ α * γ₁ ^ α + |c₂| ^ α * γ₂ ^ α) ^ (1 / α)` of a
linear combination `c₁ Z₁ + c₂ Z₂` of independent symmetric `α`-stable random variables with scales
`γ₁` and `γ₂`. -/
def linearMixScale (α c₁ c₂ : ℝ) (γ₁ γ₂ : ℝ≥0) : ℝ≥0 :=
  ((|c₁| ^ α * (γ₁ : ℝ) ^ α + |c₂| ^ α * (γ₂ : ℝ) ^ α) ^ α⁻¹).toNNReal

theorem linearMixScale_def (α c₁ c₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    linearMixScale α c₁ c₂ γ₁ γ₂ =
      ((|c₁| ^ α * (γ₁ : ℝ) ^ α + |c₂| ^ α * (γ₂ : ℝ) ^ α) ^ α⁻¹).toNNReal := by rfl

@[simp, grind =]
theorem coe_linearMixScale (α c₁ c₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    (linearMixScale α c₁ c₂ γ₁ γ₂ : ℝ) =
      (|c₁| ^ α * (γ₁ : ℝ) ^ α + |c₂| ^ α * (γ₂ : ℝ) ^ α) ^ α⁻¹ := by
  rw [linearMixScale, Real.coe_toNNReal]
  positivity

/-- For `0 < α`, raising `linearMixScale α c₁ c₂ γ₁ γ₂` to the power `α` recovers
`|c₁| ^ α * γ₁ ^ α + |c₂| ^ α * γ₂ ^ α`. -/
theorem linearMixScale_rpow {α : ℝ} (hα : 0 < α) (c₁ c₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    (linearMixScale α c₁ c₂ γ₁ γ₂ : ℝ) ^ α =
      |c₁| ^ α * (γ₁ : ℝ) ^ α + |c₂| ^ α * (γ₂ : ℝ) ^ α := by
  have hnonneg : 0 ≤ |c₁| ^ α * (γ₁ : ℝ) ^ α + |c₂| ^ α * (γ₂ : ℝ) ^ α := by positivity
  rw [coe_linearMixScale, ← Real.rpow_mul hnonneg, inv_mul_cancel₀ hα.ne', Real.rpow_one]

/-- When `0 < α`, `c₁ ≠ 0`, and `0 < γ₁`, the marginal scale `linearMixScale α c₁ c₂ γ₁ γ₂` is
strictly positive. -/
theorem linearMixScale_pos {α c₁ c₂ : ℝ} (hα : 0 < α) (hc₁ : c₁ ≠ 0) {γ₁ : ℝ≥0} (hγ₁ : 0 < γ₁)
    (γ₂ : ℝ≥0) :
    0 < linearMixScale α c₁ c₂ γ₁ γ₂ := by
  rw [← NNReal.coe_pos]
  have hpow : 0 < (linearMixScale α c₁ c₂ γ₁ γ₂ : ℝ) ^ α := by
    rw [linearMixScale_rpow hα]
    have h1 : 0 < |c₁| ^ α * (γ₁ : ℝ) ^ α :=
      mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hc₁) α)
        (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hγ₁) α)
    have h2 : 0 ≤ |c₂| ^ α * (γ₂ : ℝ) ^ α := by positivity
    exact add_pos_of_pos_of_nonneg h1 h2
  by_contra hle
  push Not at hle
  have hzero : (linearMixScale α c₁ c₂ γ₁ γ₂ : ℝ) = 0 :=
    le_antisymm hle (NNReal.coe_nonneg _)
  rw [hzero, Real.zero_rpow hα.ne'] at hpow
  exact lt_irrefl 0 hpow

private theorem stableS1Location_zero_skew (α : ℝ) (s : ℝ≥0) :
    stableS1Location α 0 s 0 = 0 := by
  rcases eq_or_ne α 1 with rfl | hα
  · simp [stableS1Location_one]
  · simp [stableS1Location_of_ne_one hα]

/-- Any linear combination `c₁ * Z₁ ω + c₂ * Z₂ ω` of independent symmetric `α`-stable random
variables `Z₁ ~ S(α, 0, γ₁, 0)` and `Z₂ ~ S(α, 0, γ₂, 0)` with `0 < α ≤ 2` follows a symmetric
`α`-stable law with scale `linearMixScale α c₁ c₂ γ₁ γ₂`. -/
theorem hasLaw_linearMix_comb [MeasurableSpace Ω] {P : Measure Ω} {Z₁ Z₂ : Ω → ℝ}
    {α : ℝ} (hα : α ∈ Ioc 0 2) {γ₁ γ₂ : ℝ≥0}
    (hZ₁ : HasLaw Z₁ (stableMeasure α 0 γ₁ 0) P)
    (hZ₂ : HasLaw Z₂ (stableMeasure α 0 γ₂ 0) P)
    (hind : IndepFun Z₁ Z₂ P) (c₁ c₂ : ℝ) :
    HasLaw (fun ω ↦ c₁ * Z₁ ω + c₂ * Z₂ ω)
      (stableMeasure α 0 (linearMixScale α c₁ c₂ γ₁ γ₂) 0) P := by
  have hv : (0 < α ∧ α ≤ 2) ∧ |(0 : ℝ)| ≤ 1 := ⟨⟨hα.1, hα.2⟩, by simp⟩
  have h₁ : HasLaw (fun ω ↦ 0 + c₁ * Z₁ ω) (stableMeasure α 0 (‖c₁‖₊ * γ₁) 0) P := by
    simpa using hasLaw_affine_stableMeasure 0 c₁ (Or.inr hv) hZ₁
  have h₂ : HasLaw (fun ω ↦ 0 + c₂ * Z₂ ω) (stableMeasure α 0 (‖c₂‖₊ * γ₂) 0) P := by
    simpa using hasLaw_affine_stableMeasure 0 c₂ (Or.inr hv) hZ₂
  have hind' : IndepFun (fun ω ↦ 0 + c₁ * Z₁ ω) (fun ω ↦ 0 + c₂ * Z₂ ω) P :=
    hind.comp (φ := fun x ↦ 0 + c₁ * x) (ψ := fun x ↦ 0 + c₂ * x) (by fun_prop) (by fun_prop)
  have hsum : HasLaw ((fun ω ↦ 0 + c₁ * Z₁ ω) + (fun ω ↦ 0 + c₂ * Z₂ ω))
      (stableMeasure α 0 (linearMixScale α c₁ c₂ γ₁ γ₂) 0) P := by
    refine hind'.hasLaw_add_stableMeasure h₁ h₂ hα (by simp) (by simp) (by simp) ?_ (by simp) ?_
    · rw [linearMixScale_rpow hα.1]
      simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs,
        Real.mul_rpow (abs_nonneg _) (NNReal.coe_nonneg _)]
    · simp [stableS1Location_zero_skew]
  simpa only [Pi.add_def, zero_add] using hsum

/-- In the linear-mix model, `X = a₁₁ Z₁ + a₁₂ Z₂` follows a symmetric `α`-stable law with scale
`linearMixScale α a₁₁ a₁₂ γ₁ γ₂`. -/
theorem hasLaw_linearMixX [MeasurableSpace Ω] {P : Measure Ω} {Z₁ Z₂ : Ω → ℝ}
    {α : ℝ} (hα : α ∈ Ioc 0 2) {γ₁ γ₂ : ℝ≥0}
    (hZ₁ : HasLaw Z₁ (stableMeasure α 0 γ₁ 0) P)
    (hZ₂ : HasLaw Z₂ (stableMeasure α 0 γ₂ 0) P)
    (hind : IndepFun Z₁ Z₂ P) (a₁₁ a₁₂ : ℝ) :
    HasLaw (linearMixX a₁₁ a₁₂ Z₁ Z₂)
      (stableMeasure α 0 (linearMixScale α a₁₁ a₁₂ γ₁ γ₂) 0) P :=
  hasLaw_linearMix_comb hα hZ₁ hZ₂ hind a₁₁ a₁₂

/-- In the linear-mix model, `Y = a₂₁ Z₁ + a₂₂ Z₂` follows a symmetric `α`-stable law with scale
`linearMixScale α a₂₁ a₂₂ γ₁ γ₂`. -/
theorem hasLaw_linearMixY [MeasurableSpace Ω] {P : Measure Ω} {Z₁ Z₂ : Ω → ℝ}
    {α : ℝ} (hα : α ∈ Ioc 0 2) {γ₁ γ₂ : ℝ≥0}
    (hZ₁ : HasLaw Z₁ (stableMeasure α 0 γ₁ 0) P)
    (hZ₂ : HasLaw Z₂ (stableMeasure α 0 γ₂ 0) P)
    (hind : IndepFun Z₁ Z₂ P) (a₂₁ a₂₂ : ℝ) :
    HasLaw (linearMixY a₂₁ a₂₂ Z₁ Z₂)
      (stableMeasure α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0) P :=
  hasLaw_linearMix_comb hα hZ₁ hZ₂ hind a₂₁ a₂₂

/-- Under `0 < α ≤ 2`, `a₂₁ ≠ 0`, and `0 < γ₁`, the marginal density
`p_Y(y) = stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y` of the observation `Y` is
strictly positive for every `y : ℝ`. -/
theorem stablePDFReal_linearMixY_pos {α a₂₁ : ℝ} (a₂₂ : ℝ) (hα : α ∈ Ioc 0 2) (ha₂₁ : a₂₁ ≠ 0)
    {γ₁ : ℝ≥0} (hγ₁ : 0 < γ₁) (γ₂ : ℝ≥0) (y : ℝ) :
    0 < stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y :=
  stablePDFReal_pos_of_abs_lt_one hα (by simp) (linearMixScale_pos hα.1 ha₂₁ hγ₁ γ₂) 0 y

end LinearMixModel

section JointCharFun

/-- Joint characteristic function
`ϕ_{X,Y}(t, s) = exp(-(γ₁ ^ α * |a₁₁ * t + a₂₁ * s| ^ α + γ₂ ^ α * |a₁₂ * t + a₂₂ * s| ^ α))`
of the linear-mix vector `(X, Y)`. -/
def linearMixJointCharFun (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (t s : ℝ) : ℂ :=
  Complex.exp (-(((γ₁ : ℝ) ^ α * |a₁₁ * t + a₂₁ * s| ^ α +
    (γ₂ : ℝ) ^ α * |a₁₂ * t + a₂₂ * s| ^ α : ℝ) : ℂ))

theorem linearMixJointCharFun_def (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    linearMixJointCharFun α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ =
      fun t s ↦ Complex.exp (-(((γ₁ : ℝ) ^ α * |a₁₁ * t + a₂₁ * s| ^ α +
        (γ₂ : ℝ) ^ α * |a₁₂ * t + a₂₂ * s| ^ α : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem linearMixJointCharFun_apply (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (t s : ℝ) :
    linearMixJointCharFun α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s =
      Complex.exp (-(((γ₁ : ℝ) ^ α * |a₁₁ * t + a₂₁ * s| ^ α +
        (γ₂ : ℝ) ^ α * |a₁₂ * t + a₂₂ * s| ^ α : ℝ) : ℂ)) := by rfl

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

private theorem integral_exp_mul_of_hasLaw_stableMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {α : ℝ} (hα : α ∈ Ioc 0 2) {γ : ℝ≥0}
    (hZ : HasLaw Z (stableMeasure α 0 γ 0) P) (u : ℝ) :
    ∫ ω, Complex.exp (((u * Z ω : ℝ) : ℂ) * Complex.I) ∂P =
      Complex.exp (-(((γ : ℝ) ^ α * |u| ^ α : ℝ) : ℂ)) := by
  have hcomp := hZ.integral_comp (f := fun x : ℝ ↦ Complex.exp (((u * x : ℝ) : ℂ) * Complex.I))
    (by fun_prop)
  rw [Function.comp_def] at hcomp
  rw [hcomp, ← charFun_stableMeasure_zero_skew_zero_loc hα γ u, charFun_apply_real]
  congr with x
  push_cast
  ring

/-- The joint characteristic function `E[exp(i (t X + s Y))]` of `(X, Y)` in the linear-mix model
equals `linearMixJointCharFun α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s`. -/
theorem integral_exp_linearMixXY {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z₁ Z₂ : Ω → ℝ} {α : ℝ} (hα : α ∈ Ioc 0 2) {γ₁ γ₂ : ℝ≥0}
    (hZ₁ : HasLaw Z₁ (stableMeasure α 0 γ₁ 0) P)
    (hZ₂ : HasLaw Z₂ (stableMeasure α 0 γ₂ 0) P)
    (hind : IndepFun Z₁ Z₂ P) (a₁₁ a₁₂ a₂₁ a₂₂ t s : ℝ) :
    ∫ ω, Complex.exp (((t * linearMixX a₁₁ a₁₂ Z₁ Z₂ ω +
        s * linearMixY a₂₁ a₂₂ Z₁ Z₂ ω : ℝ) : ℂ) * Complex.I) ∂P =
      linearMixJointCharFun α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s := by
  let _ : IsProbabilityMeasure (stableMeasure α 0 γ₁ 0) :=
    isProbabilityMeasure_stableMeasure hα (by simp) γ₁ 0
  let _ : IsProbabilityMeasure P := hZ₁.isProbabilityMeasure
  let f₁ : ℝ → ℂ := fun x ↦ Complex.exp ((((a₁₁ * t + a₂₁ * s) * x : ℝ) : ℂ) * Complex.I)
  let f₂ : ℝ → ℂ := fun x ↦ Complex.exp ((((a₁₂ * t + a₂₂ * s) * x : ℝ) : ℂ) * Complex.I)
  have hsplit (ω : Ω) :
      Complex.exp (((t * linearMixX a₁₁ a₁₂ Z₁ Z₂ ω +
          s * linearMixY a₂₁ a₂₂ Z₁ Z₂ ω : ℝ) : ℂ) * Complex.I) =
        f₁ (Z₁ ω) * f₂ (Z₂ ω) := by
    dsimp only [f₁, f₂]
    rw [← Complex.exp_add]
    congr 1
    simp only [linearMixX_apply, linearMixY_apply]
    push_cast
    ring
  simp_rw [hsplit]
  rw [hind.integral_fun_comp_mul_comp hZ₁.aemeasurable hZ₂.aemeasurable (by fun_prop) (by fun_prop),
    integral_exp_mul_of_hasLaw_stableMeasure hα hZ₁ (a₁₁ * t + a₂₁ * s),
    integral_exp_mul_of_hasLaw_stableMeasure hα hZ₂ (a₁₂ * t + a₂₂ * s),
    ← Complex.exp_add, linearMixJointCharFun_apply]
  congr 1
  push_cast
  ring

/-- When `a₂₁ ≠ 0` and `a₂₂ ≠ 0`, the joint characteristic function factors in terms of the slopes
`k₁ = -a₁₁ / a₂₁` and `k₂ = -a₁₂ / a₂₂` and rescaled dispersions `γ₁ * |a₂₁|` and `γ₂ * |a₂₂|`. -/
theorem linearMixJointCharFun_eq_factored {α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) (γ₁ γ₂ : ℝ≥0) (t s : ℝ) :
    linearMixJointCharFun α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ t s =
      Complex.exp (-((((γ₁ : ℝ) * |a₂₁|) ^ α * |s - (-a₁₁ / a₂₁) * t| ^ α +
        ((γ₂ : ℝ) * |a₂₂|) ^ α * |s - (-a₁₂ / a₂₂) * t| ^ α : ℝ) : ℂ)) := by
  have h₁ : a₁₁ * t + a₂₁ * s = a₂₁ * (s - (-a₁₁ / a₂₁) * t) := by
    field_simp [ha₂₁]; ring
  have h₂ : a₁₂ * t + a₂₂ * s = a₂₂ * (s - (-a₁₂ / a₂₂) * t) := by
    field_simp [ha₂₂]; ring
  rw [linearMixJointCharFun_apply, h₁, h₂]
  congr 2
  simp only [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    Real.mul_rpow (NNReal.coe_nonneg _) (abs_nonneg _), mul_assoc]

/-- At `t = 0`, the joint characteristic function reduces to the marginal characteristic function
`exp(-(γ_Y ^ α * |s| ^ α))` of `Y`. -/
theorem linearMixJointCharFun_zero_left {α : ℝ} (hα : 0 < α) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (γ₁ γ₂ : ℝ≥0) (s : ℝ) :
    linearMixJointCharFun α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ 0 s =
      ((Real.exp (-((linearMixScale α a₂₁ a₂₂ γ₁ γ₂ : ℝ) ^ α * |s| ^ α)) : ℝ) : ℂ) := by
  rw [linearMixJointCharFun_apply, linearMixScale_rpow hα, Complex.ofReal_exp]
  congr 1
  simp only [mul_zero, zero_add, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  push_cast
  ring

end JointCharFun

section DensitiesAndCondExpDefs

/-- Joint probability density `p_{X,Y}(x, y)` of `(X, Y) = A (Z₁, Z₂)` under a full-rank mixing
matrix `A` with determinant `d = a₁₁ * a₂₂ - a₁₂ * a₂₁`. -/
def linearMixJointPDFReal (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (x y : ℝ) : ℝ :=
  let d := a₁₁ * a₂₂ - a₁₂ * a₂₁
  |d|⁻¹ * stablePDFReal α 0 γ₁ 0 ((a₂₂ * x - a₁₂ * y) / d) *
    stablePDFReal α 0 γ₂ 0 ((-a₂₁ * x + a₁₁ * y) / d)

theorem linearMixJointPDFReal_def (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ =
      fun x y ↦ |a₁₁ * a₂₂ - a₁₂ * a₂₁|⁻¹ *
        stablePDFReal α 0 γ₁ 0 ((a₂₂ * x - a₁₂ * y) / (a₁₁ * a₂₂ - a₁₂ * a₂₁)) *
        stablePDFReal α 0 γ₂ 0 ((-a₂₁ * x + a₁₁ * y) / (a₁₁ * a₂₂ - a₁₂ * a₂₁)) := by rfl

@[simp, grind =]
theorem linearMixJointPDFReal_apply (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (x y : ℝ) :
    linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y =
      |a₁₁ * a₂₂ - a₁₂ * a₂₁|⁻¹ *
        stablePDFReal α 0 γ₁ 0 ((a₂₂ * x - a₁₂ * y) / (a₁₁ * a₂₂ - a₁₂ * a₂₁)) *
        stablePDFReal α 0 γ₂ 0 ((-a₂₁ * x + a₁₁ * y) / (a₁₁ * a₂₂ - a₁₂ * a₂₁)) := by rfl

/-- The joint density `linearMixJointPDFReal` is everywhere nonnegative. -/
theorem linearMixJointPDFReal_nonneg (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (x y : ℝ) :
    0 ≤ linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y := by
  rw [linearMixJointPDFReal_apply]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (stablePDFReal_nonneg _ _ _ _ _))
    (stablePDFReal_nonneg _ _ _ _ _)

/-- The joint density `linearMixJointPDFReal` is jointly continuous in `(x, y)`. -/
@[fun_prop]
theorem continuous_linearMixJointPDFReal (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    Continuous (fun p : ℝ × ℝ ↦ linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ p.1 p.2) := by
  simp_rw [linearMixJointPDFReal_apply]
  have h1 : Continuous (fun p : ℝ × ℝ ↦
      stablePDFReal α 0 γ₁ 0 ((a₂₂ * p.1 - a₁₂ * p.2) / (a₁₁ * a₂₂ - a₁₂ * a₂₁))) :=
    (continuous_stablePDFReal α 0 γ₁ 0).comp (by fun_prop)
  have h2 : Continuous (fun p : ℝ × ℝ ↦
      stablePDFReal α 0 γ₂ 0 ((-a₂₁ * p.1 + a₁₁ * p.2) / (a₁₁ * a₂₂ - a₁₂ * a₂₁))) :=
    (continuous_stablePDFReal α 0 γ₂ 0).comp (by fun_prop)
  exact (continuous_const.mul h1).mul h2

/-- Conditional probability density `p_{X|Y}(x | y) = p_{X,Y}(x, y) / p_Y(y)` of `X` given
`Y = y` in the linear-mix model. -/
def linearMixCondPDFReal (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (y x : ℝ) : ℝ :=
  linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y /
    stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y

theorem linearMixCondPDFReal_def (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ =
      fun y x ↦ linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y /
        stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y := by rfl

@[simp, grind =]
theorem linearMixCondPDFReal_apply (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (y x : ℝ) :
    linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y x =
      linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ x y /
        stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 y := by rfl

/-- The conditional density `linearMixCondPDFReal` is everywhere nonnegative. -/
theorem linearMixCondPDFReal_nonneg (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (y x : ℝ) :
    0 ≤ linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y x := by
  rw [linearMixCondPDFReal_apply]
  exact div_nonneg (linearMixJointPDFReal_nonneg _ _ _ _ _ _ _ _ _)
    (stablePDFReal_nonneg _ _ _ _ _)

/-- The conditional density `linearMixCondPDFReal` is jointly measurable in `(y, x)`. -/
@[fun_prop]
theorem measurable_linearMixCondPDFReal_uncurry (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    Measurable (Function.uncurry (linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂)) := by
  change Measurable (fun p : ℝ × ℝ ↦
    linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ p.2 p.1 /
      stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 p.1)
  have h1 : Measurable (fun p : ℝ × ℝ ↦
      linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ p.2 p.1) :=
    (continuous_linearMixJointPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂).measurable.comp
      measurable_swap
  have h2 : Measurable (fun p : ℝ × ℝ ↦
      stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0 p.1) :=
    (measurable_stablePDFReal α 0 (linearMixScale α a₂₁ a₂₂ γ₁ γ₂) 0).comp measurable_fst
  exact h1.div h2

/-- The conditional probability measure `P(X ∈ · | Y = y)` with Lebesgue density
`linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y`. -/
def linearMixCondMeasure (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (y : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y x))

theorem linearMixCondMeasure_def (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (y : ℝ) :
    linearMixCondMeasure α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y x)) := by rfl

/-- The regular conditional probability kernel `y ↦ linearMixCondMeasure ... y` of `X` given
`Y = y` in the linear-mix model. -/
def linearMixCondKernel (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) : Kernel ℝ ℝ :=
  (Kernel.const ℝ (volume : Measure ℝ)).withDensity
    (fun y x ↦ ENNReal.ofReal (linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y x))

theorem linearMixCondKernel_def (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    linearMixCondKernel α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ =
      (Kernel.const ℝ (volume : Measure ℝ)).withDensity
        (fun y x ↦ ENNReal.ofReal (linearMixCondPDFReal α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y x)) := by rfl

@[simp, grind =]
theorem linearMixCondKernel_apply (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (y : ℝ) :
    linearMixCondKernel α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y =
      linearMixCondMeasure α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y := by
  rw [linearMixCondKernel_def, Kernel.withDensity_apply _ (by
    exact ENNReal.measurable_ofReal.comp
      (measurable_linearMixCondPDFReal_uncurry α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂)),
    Kernel.const_apply, linearMixCondMeasure_def]

/-- The linear conditional expectation coefficient
`((|a₂₁| * γ₁) ^ α * (a₁₁ / a₂₁) + (|a₂₂| * γ₂) ^ α * (a₁₂ / a₂₂)) /
 ((|a₂₁| * γ₁) ^ α + (|a₂₂| * γ₂) ^ α)`
of `E[X | Y = y]` in the linear-mix stable model. -/
def linearMixCondExpCoeff (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) : ℝ :=
  ((|a₂₁| * (γ₁ : ℝ)) ^ α * (a₁₁ / a₂₁) + (|a₂₂| * (γ₂ : ℝ)) ^ α * (a₁₂ / a₂₂)) /
    ((|a₂₁| * (γ₁ : ℝ)) ^ α + (|a₂₂| * (γ₂ : ℝ)) ^ α)

theorem linearMixCondExpCoeff_def (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    linearMixCondExpCoeff α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ =
      ((|a₂₁| * (γ₁ : ℝ)) ^ α * (a₁₁ / a₂₁) + (|a₂₂| * (γ₂ : ℝ)) ^ α * (a₁₂ / a₂₂)) /
        ((|a₂₁| * (γ₁ : ℝ)) ^ α + (|a₂₂| * (γ₂ : ℝ)) ^ α) := by rfl

/-- The linear conditional expectation estimator
`E[X | Y = y] = linearMixCondExpCoeff α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ * y`
for the linear-mix stable model. -/
def linearMixCondExp (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (y : ℝ) : ℝ :=
  linearMixCondExpCoeff α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ * y

theorem linearMixCondExp_def (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    linearMixCondExp α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ =
      fun y ↦ linearMixCondExpCoeff α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ * y := by rfl

@[simp, grind =]
theorem linearMixCondExp_apply (α a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (y : ℝ) :
    linearMixCondExp α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ y =
      linearMixCondExpCoeff α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ * y := by rfl

end DensitiesAndCondExpDefs

end Papers.arxiv_2601_09554
