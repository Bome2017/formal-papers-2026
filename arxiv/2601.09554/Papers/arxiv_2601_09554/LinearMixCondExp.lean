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

public import Papers.arxiv_2601_09554.LinearMixCond
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.Probability.Distributions.Stable.Operations
public import TauCeti.Probability.Distributions.Stable.PDF
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Probability.Distributions.Stable.Mean
import TauCeti.Probability.Distributions.Stable.Moments
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.Integration

/-!
# Linear Conditional Expectation for Stable Linear Mixtures

This module completes the formalization of Theorem 1 (`\label{th:linearcondexp}`) and
`\eqref{eq:condexpct}`–`\eqref{eq:condlinmix}` for bivariate symmetric `α`-stable linear
mixtures `X = a₁₁ Z₁ + a₁₂ Z₂` and `Y = a₂₁ Z₁ + a₂₂ Z₂` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_09554.integral_mul_exp_stableMeasure`: first-moment Fourier derivative
  identity for a symmetric `α`-stable measure when `1 < α ≤ 2`.
* `Papers.arxiv_2601_09554.integral_sub_linearMixCondExp_mul_exp_eq_zero`:
  characteristic-function orthogonality of the estimation residual `X - c * Y` for `1 < α ≤ 2`.
* `Papers.arxiv_2601_09554.condExp_linearMix_ae_eq`: genuine Bochner conditional expectation
  `P[X | σ(Y)] =ᵐ[P] linearMixCondExp ... ∘ Y` for `1 < α ≤ 2`.
* `Papers.arxiv_2601_09554.linearMixCondExp_additive_eq`,
  `Papers.arxiv_2601_09554.linearMixCondExp_additive_eq_gammaX`,
  `Papers.arxiv_2601_09554.condExp_linearMix_additive_ae_eq`,
  `Papers.arxiv_2601_09554.integral_condDistrib_linearMix_additive_ae_eq`: additive-noise
  specialization `a₁₁ = 1, a₁₂ = 0` (`\eqref{eq:condlinmix}`) for both Bochner conditional
  expectation (`1 < α ≤ 2`) and regular conditional distributions (`0 < α ≤ 2`).
* `Papers.arxiv_2601_09554.linearMixCondExp_intendedDomain_witness`: non-degenerate witness on
  `ℝ × ℝ` instantiating both the heavy-tailed Cauchy regime `α = 1` (via `condDistrib`, where
  `X ∉ L¹`) and the finite-mean regime `α = 3 / 2` (via both `condDistrib` and Bochner
  conditional expectation).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Filter Complex
open scoped NNReal ENNReal Real Topology ProbabilityTheory

namespace Papers.arxiv_2601_09554

private theorem stableS1Location_zero_skew (α : ℝ) (s : ℝ≥0) :
    stableS1Location α 0 s 0 = 0 := by
  rcases eq_or_ne α 1 with rfl | hα
  · simp [stableS1Location_one]
  · simp [stableS1Location_of_ne_one hα]

private theorem charFun_stableMeasure_zero_skew_zero_loc {α : ℝ} (hα : α ∈ Ioc 0 2)
    (γ : ℝ≥0) (u : ℝ) :
    charFun (stableMeasure α 0 γ 0) u =
      Complex.exp (-(((γ : ℝ) ^ α * |u| ^ α : ℝ) : ℂ)) := by
  have hψ :
      stableCharacteristicExponent α 0 (γ * u) =
        (-(((γ : ℝ) ^ α * |u| ^ α : ℝ) : ℂ)) := by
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

/-- First-moment Fourier derivative identity for a symmetric `α`-stable measure with `1 < α ≤ 2`:
`∫ x, x * exp(i u x) ∂(stableMeasure α 0 s 0) =
  i * α * s ^ α * sgn(u) * |u| ^ (α - 1) * exp(-|s * u| ^ α)`. -/
theorem integral_mul_exp_stableMeasure {α : ℝ} (hα : α ∈ Ioc 1 2) (s : ℝ≥0) (u : ℝ) :
    ∫ x : ℝ, (x : ℂ) * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)
        ∂(stableMeasure α 0 s 0) =
      Complex.I *
        ((α * (s : ℝ) ^ α * Real.sign u * |u| ^ (α - 1) *
          Real.exp (-|(s : ℝ) * u| ^ α) : ℝ) : ℂ) := by
  have hα0 : α ∈ Ioc 0 2 := ⟨zero_lt_one.trans hα.1, hα.2⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
      Real.sign_zero, mul_zero]
    rw [integral_complex_ofReal, integral_id_stableMeasure hα (by simp) s 0,
      stableS1Location_zero_skew, Complex.ofReal_zero]
  · have hint_id : Integrable id (stableMeasure α 0 s 0) :=
      (integrable_id_stableMeasure_iff hα0 (by simp) s 0).mpr (Or.inr hα.1)
    have hmemLp : MemLp id (↑(1 : ℕ)) (stableMeasure α 0 s 0) := by
      simpa using memLp_one_iff_integrable.mpr hint_id
    have hiter := iteratedDeriv_charFun (μ := stableMeasure α 0 s 0) (n := 1) (t := u) hmemLp
    simp only [iteratedDeriv_one, pow_one] at hiter
    have hfrom_deriv :
        ∫ x : ℝ, (x : ℂ) * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)
            ∂(stableMeasure α 0 s 0) =
          -Complex.I * deriv (charFun (stableMeasure α 0 s 0)) u := by
      have hiter' : deriv (charFun (stableMeasure α 0 s 0)) u =
          Complex.I * ∫ x : ℝ, (x : ℂ) *
            Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) ∂(stableMeasure α 0 s 0) := by
        rw [hiter]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        push_cast
        ring
      rw [hiter', ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    rw [hfrom_deriv]
    have hchar_eq : charFun (stableMeasure α 0 s 0) =
        fun t : ℝ ↦ ((Real.exp (-((s : ℝ) ^ α * |t| ^ α)) : ℝ) : ℂ) := by
      ext t
      rw [charFun_stableMeasure_zero_skew_zero_loc hα0, Complex.ofReal_exp]
      push_cast
      rfl
    have hd_real : HasDerivAt (fun t : ℝ ↦ Real.exp (-((s : ℝ) ^ α * |t| ^ α)))
        (-(α * (s : ℝ) ^ α * Real.sign u * |u| ^ (α - 1) *
          Real.exp (-((s : ℝ) ^ α * |u| ^ α)))) u := by
      have harg : HasDerivAt (fun t : ℝ ↦ -((s : ℝ) ^ α * |t| ^ α))
          (-((s : ℝ) ^ α * (α * Real.sign u * |u| ^ (α - 1)))) u :=
        ((hasDerivAt_abs_rpow α hu).const_mul ((s : ℝ) ^ α)).neg
      convert harg.exp using 1
      ring
    have hd_char : HasDerivAt (charFun (stableMeasure α 0 s 0))
        ((-(α * (s : ℝ) ^ α * Real.sign u * |u| ^ (α - 1) *
          Real.exp (-|(s : ℝ) * u| ^ α)) : ℝ) : ℂ) u := by
      rw [hchar_eq]
      convert hd_real.ofReal_comp using 2
      rw [abs_mul, NNReal.abs_eq, Real.mul_rpow (NNReal.coe_nonneg _) (abs_nonneg _)]
    rw [hd_char.deriv, Complex.ofReal_neg]
    ring

private theorem sign_mul_eq (s a : ℝ) : Real.sign (s * a) = Real.sign s * Real.sign a := by
  rcases lt_trichotomy s 0 with hs | rfl | hs <;>
    rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.sign_of_neg hs, Real.sign_of_neg ha, Real.sign_of_pos (mul_pos_of_neg_of_neg hs ha)]
    ring
  · simp
  · rw [Real.sign_of_neg hs, Real.sign_of_pos ha, Real.sign_of_neg (mul_neg_of_neg_of_pos hs ha)]
    ring
  · simp
  · simp
  · simp
  · rw [Real.sign_of_pos hs, Real.sign_of_neg ha, Real.sign_of_neg (mul_neg_of_pos_of_neg hs ha)]
    ring
  · simp
  · rw [Real.sign_of_pos hs, Real.sign_of_pos ha, Real.sign_of_pos (mul_pos hs ha)]
    ring

private theorem sign_mul_abs_rpow_sub_one_eq (α : ℝ) {a : ℝ} (ha : a ≠ 0) (s : ℝ) :
    Real.sign (s * a) * |s * a| ^ (α - 1) =
      (|a| ^ α / a) * Real.sign s * |s| ^ (α - 1) := by
  rw [sign_mul_eq, abs_mul, Real.mul_rpow (abs_nonneg s) (abs_nonneg a)]
  have ha_id : Real.sign a * |a| ^ (α - 1) = |a| ^ α / a := by
    rw [eq_div_iff ha]
    have hsign_a : Real.sign a * a = |a| := by
      rcases lt_or_gt_of_ne ha with h | h
      · rw [Real.sign_of_neg h, abs_of_neg h, neg_one_mul]
      · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
    calc Real.sign a * |a| ^ (α - 1) * a
        = |a| ^ (α - 1) * (Real.sign a * a) := by ring
      _ = |a| ^ (α - 1) * |a| ^ (1 : ℝ) := by rw [hsign_a, Real.rpow_one]
      _ = |a| ^ α := by
        rw [← Real.rpow_add (abs_pos.mpr ha), sub_add_cancel]
  linear_combination (Real.sign s * |s| ^ (α - 1)) * ha_id

private theorem integral_comb_mul_exp_linearMixY {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z₁ Z₂ : Ω → ℝ} {α : ℝ} (hα : α ∈ Ioc 1 2)
    {a₂₁ a₂₂ : ℝ} (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0}
    (hZ₁ : HasLaw Z₁ (stableMeasure α 0 γ₁ 0) P)
    (hZ₂ : HasLaw Z₂ (stableMeasure α 0 γ₂ 0) P)
    (hind : IndepFun Z₁ Z₂ P) (c₁ c₂ s : ℝ) :
    ∫ ω, ((c₁ * Z₁ ω + c₂ * Z₂ ω : ℝ) : ℂ) *
        Complex.exp (((s * linearMixY a₂₁ a₂₂ Z₁ Z₂ ω : ℝ) : ℂ) * Complex.I) ∂P =
      Complex.I *
        (((c₁ * ((|a₂₁| * (γ₁ : ℝ)) ^ α / a₂₁) + c₂ * ((|a₂₂| * (γ₂ : ℝ)) ^ α / a₂₂)) *
          α * Real.sign s * |s| ^ (α - 1) *
          Real.exp (-(((|a₂₁| * (γ₁ : ℝ)) ^ α + (|a₂₂| * (γ₂ : ℝ)) ^ α) * |s| ^ α)) : ℝ) :
          ℂ) := by
  have hα0 : α ∈ Ioc 0 2 := ⟨zero_lt_one.trans hα.1, hα.2⟩
  let _ : IsProbabilityMeasure (stableMeasure α 0 γ₁ 0) :=
    isProbabilityMeasure_stableMeasure hα0 (by simp) γ₁ 0
  let _ : IsProbabilityMeasure P := hZ₁.isProbabilityMeasure
  let φ₁ : ℝ → ℂ := fun x ↦ (x : ℂ) * Complex.exp (((s * a₂₁ * x : ℝ) : ℂ) * Complex.I)
  let ψ₁ : ℝ → ℂ := fun x ↦ Complex.exp (((s * a₂₁ * x : ℝ) : ℂ) * Complex.I)
  let φ₂ : ℝ → ℂ := fun x ↦ (x : ℂ) * Complex.exp (((s * a₂₂ * x : ℝ) : ℂ) * Complex.I)
  let ψ₂ : ℝ → ℂ := fun x ↦ Complex.exp (((s * a₂₂ * x : ℝ) : ℂ) * Complex.I)
  have hsplit (ω : Ω) :
      ((c₁ * Z₁ ω + c₂ * Z₂ ω : ℝ) : ℂ) *
          Complex.exp (((s * linearMixY a₂₁ a₂₂ Z₁ Z₂ ω : ℝ) : ℂ) * Complex.I) =
        (c₁ : ℂ) * (φ₁ (Z₁ ω) * ψ₂ (Z₂ ω)) + (c₂ : ℂ) * (ψ₁ (Z₁ ω) * φ₂ (Z₂ ω)) := by
    have hexp : Complex.exp (((s * linearMixY a₂₁ a₂₂ Z₁ Z₂ ω : ℝ) : ℂ) * Complex.I) =
        ψ₁ (Z₁ ω) * ψ₂ (Z₂ ω) := by
      dsimp only [ψ₁, ψ₂]
      rw [linearMixY_apply, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    dsimp only [φ₁, φ₂, ψ₁, ψ₂]
    push_cast
    ring
  have hint_Z₁ : Integrable (fun ω ↦ |Z₁ ω|) P := by
    simpa only [Real.rpow_one] using
      (hZ₁.integrable_abs_rpow_iff_stableMeasure hα0 (by simp) zero_lt_one).mpr
        (Or.inr (Or.inr hα.1))
  have hint_Z₂ : Integrable (fun ω ↦ |Z₂ ω|) P := by
    simpa only [Real.rpow_one] using
      (hZ₂.integrable_abs_rpow_iff_stableMeasure hα0 (by simp) zero_lt_one).mpr
        (Or.inr (Or.inr hα.1))
  have hcont_φ₁ : Continuous φ₁ := by fun_prop
  have hcont_ψ₁ : Continuous ψ₁ := by fun_prop
  have hcont_φ₂ : Continuous φ₂ := by fun_prop
  have hcont_ψ₂ : Continuous ψ₂ := by fun_prop
  have hint_term₁ : Integrable (fun ω ↦ (c₁ : ℂ) * (φ₁ (Z₁ ω) * ψ₂ (Z₂ ω))) P := by
    refine (hint_Z₁.const_mul |c₁|).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact ((hcont_φ₁.aestronglyMeasurable.comp_aemeasurable hZ₁.aemeasurable).mul
        (hcont_ψ₂.aestronglyMeasurable.comp_aemeasurable hZ₂.aemeasurable)).const_mul (c₁ : ℂ)
    · dsimp only [φ₁, ψ₂]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
        mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
  have hint_term₂ : Integrable (fun ω ↦ (c₂ : ℂ) * (ψ₁ (Z₁ ω) * φ₂ (Z₂ ω))) P := by
    refine (hint_Z₂.const_mul |c₂|).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact ((hcont_ψ₁.aestronglyMeasurable.comp_aemeasurable hZ₁.aemeasurable).mul
        (hcont_φ₂.aestronglyMeasurable.comp_aemeasurable hZ₂.aemeasurable)).const_mul (c₂ : ℂ)
    · dsimp only [ψ₁, φ₂]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
        one_mul, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
  simp_rw [hsplit]
  rw [integral_add hint_term₁ hint_term₂, integral_const_mul, integral_const_mul,
    hind.integral_fun_comp_mul_comp hZ₁.aemeasurable hZ₂.aemeasurable
      hcont_φ₁.aestronglyMeasurable hcont_ψ₂.aestronglyMeasurable,
    hind.integral_fun_comp_mul_comp hZ₁.aemeasurable hZ₂.aemeasurable
      hcont_ψ₁.aestronglyMeasurable hcont_φ₂.aestronglyMeasurable]
  have hI_φ₁ : ∫ ω, φ₁ (Z₁ ω) ∂P =
      Complex.I * ((α * (γ₁ : ℝ) ^ α *
        ((|a₂₁| ^ α / a₂₁) * Real.sign s * |s| ^ (α - 1)) *
        Real.exp (-|(γ₁ : ℝ) * (s * a₂₁)| ^ α) : ℝ) : ℂ) := by
    have hc := hZ₁.integral_comp hcont_φ₁.aestronglyMeasurable
    rw [Function.comp_def] at hc
    rw [hc, integral_mul_exp_stableMeasure hα γ₁ (s * a₂₁),
      mul_assoc (α * (γ₁ : ℝ) ^ α) (Real.sign (s * a₂₁)) (|s * a₂₁| ^ (α - 1)),
      sign_mul_abs_rpow_sub_one_eq α ha₂₁ s]
  have hI_φ₂ : ∫ ω, φ₂ (Z₂ ω) ∂P =
      Complex.I * ((α * (γ₂ : ℝ) ^ α *
        ((|a₂₂| ^ α / a₂₂) * Real.sign s * |s| ^ (α - 1)) *
        Real.exp (-|(γ₂ : ℝ) * (s * a₂₂)| ^ α) : ℝ) : ℂ) := by
    have hc := hZ₂.integral_comp hcont_φ₂.aestronglyMeasurable
    rw [Function.comp_def] at hc
    rw [hc, integral_mul_exp_stableMeasure hα γ₂ (s * a₂₂),
      mul_assoc (α * (γ₂ : ℝ) ^ α) (Real.sign (s * a₂₂)) (|s * a₂₂| ^ (α - 1)),
      sign_mul_abs_rpow_sub_one_eq α ha₂₂ s]
  have hI_ψ₁ : ∫ ω, ψ₁ (Z₁ ω) ∂P =
      ((Real.exp (-|(γ₁ : ℝ) * (s * a₂₁)| ^ α) : ℝ) : ℂ) := by
    rw [integral_exp_mul_of_hasLaw_stableMeasure hα0 hZ₁ (s * a₂₁),
      abs_mul (γ₁ : ℝ), NNReal.abs_eq, Real.mul_rpow (NNReal.coe_nonneg _) (abs_nonneg _),
      Complex.ofReal_exp, Complex.ofReal_neg]
  have hI_ψ₂ : ∫ ω, ψ₂ (Z₂ ω) ∂P =
      ((Real.exp (-|(γ₂ : ℝ) * (s * a₂₂)| ^ α) : ℝ) : ℂ) := by
    rw [integral_exp_mul_of_hasLaw_stableMeasure hα0 hZ₂ (s * a₂₂),
      abs_mul (γ₂ : ℝ), NNReal.abs_eq, Real.mul_rpow (NNReal.coe_nonneg _) (abs_nonneg _),
      Complex.ofReal_exp, Complex.ofReal_neg]
  rw [hI_φ₁, hI_φ₂, hI_ψ₁, hI_ψ₂]
  have hexp_prod :
      Real.exp (-|(γ₁ : ℝ) * (s * a₂₁)| ^ α) * Real.exp (-|(γ₂ : ℝ) * (s * a₂₂)| ^ α) =
        Real.exp (-(((|a₂₁| * (γ₁ : ℝ)) ^ α + (|a₂₂| * (γ₂ : ℝ)) ^ α) * |s| ^ α)) := by
    rw [← Real.exp_add]
    congr 1
    have hr₁ : |(γ₁ : ℝ) * (s * a₂₁)| ^ α = (|a₂₁| * (γ₁ : ℝ)) ^ α * |s| ^ α := by
      rw [show (γ₁ : ℝ) * (s * a₂₁) = (a₂₁ * (γ₁ : ℝ)) * s by ring,
        abs_mul, abs_mul, NNReal.abs_eq,
        Real.mul_rpow (mul_nonneg (abs_nonneg _) (NNReal.coe_nonneg _)) (abs_nonneg _)]
    have hr₂ : |(γ₂ : ℝ) * (s * a₂₂)| ^ α = (|a₂₂| * (γ₂ : ℝ)) ^ α * |s| ^ α := by
      rw [show (γ₂ : ℝ) * (s * a₂₂) = (a₂₂ * (γ₂ : ℝ)) * s by ring,
        abs_mul, abs_mul, NNReal.abs_eq,
        Real.mul_rpow (mul_nonneg (abs_nonneg _) (NNReal.coe_nonneg _)) (abs_nonneg _)]
    rw [hr₁, hr₂]
    ring
  have hw₁ : (γ₁ : ℝ) ^ α * (|a₂₁| ^ α / a₂₁) = (|a₂₁| * (γ₁ : ℝ)) ^ α / a₂₁ := by
    rw [Real.mul_rpow (abs_nonneg _) (NNReal.coe_nonneg _)]
    ring
  have hw₂ : (γ₂ : ℝ) ^ α * (|a₂₂| ^ α / a₂₂) = (|a₂₂| * (γ₂ : ℝ)) ^ α / a₂₂ := by
    rw [Real.mul_rpow (abs_nonneg _) (NNReal.coe_nonneg _)]
    ring
  have hcombine :
      (c₁ : ℂ) * (Complex.I * ((α * (γ₁ : ℝ) ^ α * ((|a₂₁| ^ α / a₂₁) * Real.sign s *
          |s| ^ (α - 1)) * Real.exp (-|(γ₁ : ℝ) * (s * a₂₁)| ^ α) : ℝ) : ℂ) *
        ((Real.exp (-|(γ₂ : ℝ) * (s * a₂₂)| ^ α) : ℝ) : ℂ)) +
      (c₂ : ℂ) * (((Real.exp (-|(γ₁ : ℝ) * (s * a₂₁)| ^ α) : ℝ) : ℂ) *
        (Complex.I * ((α * (γ₂ : ℝ) ^ α * ((|a₂₂| ^ α / a₂₂) * Real.sign s *
          |s| ^ (α - 1)) * Real.exp (-|(γ₂ : ℝ) * (s * a₂₂)| ^ α) : ℝ) : ℂ))) =
      Complex.I * (((c₁ * ((γ₁ : ℝ) ^ α * (|a₂₁| ^ α / a₂₁)) +
          c₂ * ((γ₂ : ℝ) ^ α * (|a₂₂| ^ α / a₂₂))) *
        α * Real.sign s * |s| ^ (α - 1) *
        (Real.exp (-|(γ₁ : ℝ) * (s * a₂₁)| ^ α) *
          Real.exp (-|(γ₂ : ℝ) * (s * a₂₂)| ^ α)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcombine, hw₁, hw₂, hexp_prod]

/-- **Characteristic-function orthogonality of the conditional expectation residual (`1 < α ≤ 2`).**
The estimation residual `X - linearMixCondExpCoeff α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ * Y` is orthogonal to
`exp(i s Y)` for every frequency `s : ℝ`. -/
theorem integral_sub_linearMixCondExp_mul_exp_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z₁ Z₂ : Ω → ℝ} {α : ℝ} (hα : α ∈ Ioc 1 2)
    {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁)
    (hZ₁ : HasLaw Z₁ (stableMeasure α 0 γ₁ 0) P)
    (hZ₂ : HasLaw Z₂ (stableMeasure α 0 γ₂ 0) P)
    (hind : IndepFun Z₁ Z₂ P) (s : ℝ) :
    ∫ ω, ((linearMixX a₁₁ a₁₂ Z₁ Z₂ ω -
        linearMixCondExpCoeff α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ *
          linearMixY a₂₁ a₂₂ Z₁ Z₂ ω : ℝ) : ℂ) *
      Complex.exp (((s * linearMixY a₂₁ a₂₂ Z₁ Z₂ ω : ℝ) : ℂ) * Complex.I) ∂P = 0 := by
  set c := linearMixCondExpCoeff α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂
  have hlin (ω : Ω) :
      linearMixX a₁₁ a₁₂ Z₁ Z₂ ω - c * linearMixY a₂₁ a₂₂ Z₁ Z₂ ω =
        (a₁₁ - c * a₂₁) * Z₁ ω + (a₁₂ - c * a₂₂) * Z₂ ω := by
    simp only [linearMixX_apply, linearMixY_apply]
    ring
  simp_rw [hlin]
  rw [integral_comb_mul_exp_linearMixY hα ha₂₁ ha₂₂ hZ₁ hZ₂ hind (a₁₁ - c * a₂₁) (a₁₂ - c * a₂₂) s]
  have hden_pos : 0 < (|a₂₁| * (γ₁ : ℝ)) ^ α + (|a₂₂| * (γ₂ : ℝ)) ^ α := by
    have h1 : 0 < (|a₂₁| * (γ₁ : ℝ)) ^ α :=
      Real.rpow_pos_of_pos (mul_pos (abs_pos.mpr ha₂₁) (NNReal.coe_pos.mpr hγ₁)) α
    have h2 : 0 ≤ (|a₂₂| * (γ₂ : ℝ)) ^ α := by positivity
    exact add_pos_of_pos_of_nonneg h1 h2
  have hcoeff_zero :
      (a₁₁ - c * a₂₁) * ((|a₂₁| * (γ₁ : ℝ)) ^ α / a₂₁) +
        (a₁₂ - c * a₂₂) * ((|a₂₂| * (γ₂ : ℝ)) ^ α / a₂₂) = 0 := by
    dsimp only [c]
    rw [linearMixCondExpCoeff_def]
    field_simp [ha₂₁, ha₂₂, hden_pos.ne']
    ring
  rw [hcoeff_zero]
  simp

/-- **Bochner conditional expectation for the linear-mix stable model (`1 < α ≤ 2`).**
Under the linear-mix model with `1 < α ≤ 2`, `a₂₁ ≠ 0`, `a₂₂ ≠ 0`, and `0 < γ₁`, the Bochner
conditional expectation `P[X | σ(Y)]` is almost everywhere equal to
`ω ↦ linearMixCondExp α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (Y ω)`. -/
theorem condExp_linearMix_ae_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {Z₁ Z₂ : Ω → ℝ} {α : ℝ} (hα : α ∈ Ioc 1 2)
    {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁)
    (hZ₁ : HasLaw Z₁ (stableMeasure α 0 γ₁ 0) P)
    (hZ₂ : HasLaw Z₂ (stableMeasure α 0 γ₂ 0) P)
    (hind : IndepFun Z₁ Z₂ P)
    (hY : Measurable (linearMixY a₂₁ a₂₂ Z₁ Z₂) := by fun_prop) :
    P[linearMixX a₁₁ a₁₂ Z₁ Z₂ |
        MeasurableSpace.comap (linearMixY a₂₁ a₂₂ Z₁ Z₂) inferInstance] =ᵐ[P]
      fun ω ↦ linearMixCondExp α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (linearMixY a₂₁ a₂₂ Z₁ Z₂ ω) := by
  have hα0 : α ∈ Ioc 0 2 := ⟨zero_lt_one.trans hα.1, hα.2⟩
  let _ : IsProbabilityMeasure (stableMeasure α 0 γ₁ 0) :=
    isProbabilityMeasure_stableMeasure hα0 (by simp) γ₁ 0
  let _ : IsProbabilityMeasure P := hZ₁.isProbabilityMeasure
  set c := linearMixCondExpCoeff α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂
  set X := linearMixX a₁₁ a₁₂ Z₁ Z₂
  set Y := linearMixY a₂₁ a₂₂ Z₁ Z₂
  let f : Ω → ℝ := fun ω ↦ X ω - c * Y ω
  let g_pos : Ω → ℝ := fun ω ↦ max (f ω) 0
  let g_neg : Ω → ℝ := fun ω ↦ max (-f ω) 0
  have hg_pos_nonneg (ω : Ω) : 0 ≤ g_pos ω := le_max_right _ _
  have hg_neg_nonneg (ω : Ω) : 0 ≤ g_neg ω := le_max_right _ _
  have hint_Z₁ : Integrable Z₁ P := by
    have h1 := (hZ₁.integrable_abs_rpow_iff_stableMeasure hα0 (by simp) zero_lt_one).mpr
      (Or.inr (Or.inr hα.1))
    simp only [Real.rpow_one] at h1
    exact (integrable_norm_iff hZ₁.aemeasurable.aestronglyMeasurable).mp h1
  have hint_Z₂ : Integrable Z₂ P := by
    have h1 := (hZ₂.integrable_abs_rpow_iff_stableMeasure hα0 (by simp) zero_lt_one).mpr
      (Or.inr (Or.inr hα.1))
    simp only [Real.rpow_one] at h1
    exact (integrable_norm_iff hZ₂.aemeasurable.aestronglyMeasurable).mp h1
  have hint_X : Integrable X P := by
    rw [show X = fun ω ↦ a₁₁ * Z₁ ω + a₁₂ * Z₂ ω from linearMixX_def a₁₁ a₁₂ Z₁ Z₂]
    exact (hint_Z₁.const_mul a₁₁).add (hint_Z₂.const_mul a₁₂)
  have hint_Y : Integrable Y P := by
    rw [show Y = fun ω ↦ a₂₁ * Z₁ ω + a₂₂ * Z₂ ω from linearMixY_def a₂₁ a₂₂ Z₁ Z₂]
    exact (hint_Z₁.const_mul a₂₁).add (hint_Z₂.const_mul a₂₂)
  have hint_f : Integrable f P :=
    hint_X.sub (hint_Y.const_mul c)
  have hint_g_pos : Integrable g_pos P :=
    hint_f.sup (integrable_zero Ω ℝ P)
  have hint_g_neg : Integrable g_neg P :=
    hint_f.neg.sup (integrable_zero Ω ℝ P)
  have hae_g_pos : AEMeasurable g_pos P := hint_g_pos.aemeasurable
  have hae_g_neg : AEMeasurable g_neg P := hint_g_neg.aemeasurable
  let ν_pos : Measure Ω := P.withDensity (fun ω ↦ ENNReal.ofReal (g_pos ω))
  let ν_neg : Measure Ω := P.withDensity (fun ω ↦ ENNReal.ofReal (g_neg ω))
  let _ : IsFiniteMeasure ν_pos :=
    isFiniteMeasure_withDensity_ofReal hint_g_pos.hasFiniteIntegral
  let _ : IsFiniteMeasure ν_neg :=
    isFiniteMeasure_withDensity_ofReal hint_g_neg.hasFiniteIntegral
  let μ_pos : Measure ℝ := ν_pos.map Y
  let μ_neg : Measure ℝ := ν_neg.map Y
  have hchar_pos (s : ℝ) :
      charFun μ_pos s =
        ∫ ω, (g_pos ω : ℂ) * Complex.exp (((s * Y ω : ℝ) : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hY.aemeasurable (by fun_prop),
      integral_withDensity_eq_integral_toReal_smul₀ hae_g_pos.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hg_pos_nonneg ω), Complex.real_smul, Complex.ofReal_mul]
  have hchar_neg (s : ℝ) :
      charFun μ_neg s =
        ∫ ω, (g_neg ω : ℂ) * Complex.exp (((s * Y ω : ℝ) : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hY.aemeasurable (by fun_prop),
      integral_withDensity_eq_integral_toReal_smul₀ hae_g_neg.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hg_neg_nonneg ω), Complex.real_smul, Complex.ofReal_mul]
  have hμ_eq : μ_pos = μ_neg := by
    apply Measure.ext_of_charFun
    ext s
    rw [← sub_eq_zero, hchar_pos, hchar_neg]
    have hint₁ : Integrable
        (fun ω ↦ (g_pos ω : ℂ) * Complex.exp (((s * Y ω : ℝ) : ℂ) * Complex.I)) P := by
      refine hint_g_pos.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
      · exact (Complex.continuous_ofReal.aestronglyMeasurable.comp_aemeasurable hae_g_pos).mul
          (Measurable.aestronglyMeasurable (by fun_prop))
      · rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_of_nonneg (hg_pos_nonneg ω)]
    have hint₂ : Integrable
        (fun ω ↦ (g_neg ω : ℂ) * Complex.exp (((s * Y ω : ℝ) : ℂ) * Complex.I)) P := by
      refine hint_g_neg.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
      · exact (Complex.continuous_ofReal.aestronglyMeasurable.comp_aemeasurable hae_g_neg).mul
          (Measurable.aestronglyMeasurable (by fun_prop))
      · rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_of_nonneg (hg_neg_nonneg ω)]
    rw [← integral_sub hint₁ hint₂]
    have hdiff_eq (ω : Ω) :
        (g_pos ω : ℂ) * Complex.exp (((s * Y ω : ℝ) : ℂ) * Complex.I) -
          (g_neg ω : ℂ) * Complex.exp (((s * Y ω : ℝ) : ℂ) * Complex.I) =
        (f ω : ℂ) * Complex.exp (((s * Y ω : ℝ) : ℂ) * Complex.I) := by
      have hmax : g_pos ω - g_neg ω = f ω := max_zero_sub_max_neg_zero_eq_self (f ω)
      rw [← sub_mul, ← Complex.ofReal_sub, hmax]
    simp_rw [hdiff_eq]
    exact integral_sub_linearMixCondExp_mul_exp_eq_zero hα ha₂₁ ha₂₂ hγ₁ hZ₁ hZ₂ hind s
  have hcond_fun :
      (fun ω ↦ linearMixCondExp α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (Y ω)) = fun ω ↦ c * Y ω := by
    ext ω
    exact linearMixCondExp_apply α a₁₁ a₁₂ a₂₁ a₂₂ γ₁ γ₂ (Y ω)
  rw [hcond_fun]
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le hint_X
    (fun s _ _ ↦ (hint_Y.const_mul c).integrableOn) (fun s hs _ ↦ ?_) ?_
  · rcases hs with ⟨B, hB, rfl⟩
    have hs_meas : MeasurableSet (Y ⁻¹' B) := hY hB
    have hpos_eq : ∫ ω in Y ⁻¹' B, g_pos ω ∂P = (μ_pos B).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_pos_nonneg)
          hint_g_pos.aestronglyMeasurable.restrict,
        ← withDensity_apply _ hs_meas, ← Measure.map_apply hY hB]
    have hneg_eq : ∫ ω in Y ⁻¹' B, g_neg ω ∂P = (μ_neg B).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_neg_nonneg)
          hint_g_neg.aestronglyMeasurable.restrict,
        ← withDensity_apply _ hs_meas, ← Measure.map_apply hY hB]
    have hf_zero : ∫ ω in Y ⁻¹' B, f ω ∂P = 0 := by
      have hsub_eq : f = fun ω ↦ g_pos ω - g_neg ω := by
        ext ω
        exact (max_zero_sub_max_neg_zero_eq_self (f ω)).symm
      rw [hsub_eq, integral_sub hint_g_pos.integrableOn hint_g_neg.integrableOn,
        hpos_eq, hneg_eq, hμ_eq, sub_self]
    have hf_split : ∫ ω in Y ⁻¹' B, f ω ∂P =
        (∫ ω in Y ⁻¹' B, X ω ∂P) - (∫ ω in Y ⁻¹' B, c * Y ω ∂P) :=
      integral_sub hint_X.integrableOn (hint_Y.const_mul c).integrableOn
    linarith
  · have hm_comap : @Measurable Ω ℝ (MeasurableSpace.comap Y inferInstance) _
        (fun ω ↦ c * Y ω) :=
      (@measurable_const_mul ℝ _ _ _ c).comp (comap_measurable Y)
    exact hm_comap.stronglyMeasurable.aestronglyMeasurable

/-- In the additive-noise special case `a₁₁ = 1, a₁₂ = 0` (`X = Z₁`, `Y = a₂₁ X + a₂₂ Z₂`,
`\eqref{eq:condlinmix}`), the linear conditional expectation simplifies to
`(γ₁ ^ α * |a₂₁| ^ α / (γ₁ ^ α * |a₂₁| ^ α + γ₂ ^ α * |a₂₂| ^ α)) * (y / a₂₁)`. -/
theorem linearMixCondExp_additive_eq (α a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (y : ℝ) :
    linearMixCondExp α 1 0 a₂₁ a₂₂ γ₁ γ₂ y =
      ((γ₁ : ℝ) ^ α * |a₂₁| ^ α /
        ((γ₁ : ℝ) ^ α * |a₂₁| ^ α + (γ₂ : ℝ) ^ α * |a₂₂| ^ α)) * (y / a₂₁) := by
  rw [linearMixCondExp_apply, linearMixCondExpCoeff_def,
    Real.mul_rpow (abs_nonneg _) (NNReal.coe_nonneg _),
    Real.mul_rpow (abs_nonneg _) (NNReal.coe_nonneg _)]
  ring

/-- Additive-noise formula `\eqref{eq:condlinmix}` expressed explicitly in terms of
`γ_X = linearMixScale α 1 0 γ₁ γ₂`:
`E[X | Y = y] =
  ((γ_X ^ α * |a₂₁| ^ α) / (γ_X ^ α * |a₂₁| ^ α + γ₂ ^ α * |a₂₂| ^ α)) * (y / a₂₁)`. -/
theorem linearMixCondExp_additive_eq_gammaX {α : ℝ} (hα : 0 < α)
    (a₂₁ a₂₂ : ℝ) (γ₁ γ₂ : ℝ≥0) (y : ℝ) :
    let γ_X := linearMixScale α 1 0 γ₁ γ₂
    linearMixCondExp α 1 0 a₂₁ a₂₂ γ₁ γ₂ y =
      (((γ_X : ℝ) ^ α * |a₂₁| ^ α) /
        ((γ_X : ℝ) ^ α * |a₂₁| ^ α + (γ₂ : ℝ) ^ α * |a₂₂| ^ α)) * (y / a₂₁) := by
  intro γ_X
  have hγX_pow : (γ_X : ℝ) ^ α = (γ₁ : ℝ) ^ α := by
    dsimp only [γ_X]
    rw [linearMixScale_rpow hα, abs_one, abs_zero, Real.one_rpow, Real.zero_rpow hα.ne',
      one_mul, zero_mul, add_zero]
  rw [linearMixCondExp_additive_eq, hγX_pow]

/-- In the additive-noise special case `a₁₁ = 1, a₁₂ = 0` with `1 < α ≤ 2`, `a₂₁ ≠ 0`, `a₂₂ ≠ 0`,
and `0 < γ₁`, the Bochner conditional expectation `P[Z₁ | σ(a₂₁ Z₁ + a₂₂ Z₂)]` is almost
everywhere equal to `\eqref{eq:condlinmix}`. -/
theorem condExp_linearMix_additive_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z₁ Z₂ : Ω → ℝ} {α : ℝ} (hα : α ∈ Ioc 1 2)
    {a₂₁ a₂₂ : ℝ} (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁)
    (hZ₁ : HasLaw Z₁ (stableMeasure α 0 γ₁ 0) P)
    (hZ₂ : HasLaw Z₂ (stableMeasure α 0 γ₂ 0) P)
    (hind : IndepFun Z₁ Z₂ P)
    (hY : Measurable (linearMixY a₂₁ a₂₂ Z₁ Z₂) := by fun_prop) :
    P[Z₁ | MeasurableSpace.comap (linearMixY a₂₁ a₂₂ Z₁ Z₂) inferInstance] =ᵐ[P]
      fun ω ↦ ((γ₁ : ℝ) ^ α * |a₂₁| ^ α /
        ((γ₁ : ℝ) ^ α * |a₂₁| ^ α + (γ₂ : ℝ) ^ α * |a₂₂| ^ α)) *
        (linearMixY a₂₁ a₂₂ Z₁ Z₂ ω / a₂₁) := by
  have hX_eq : linearMixX 1 0 Z₁ Z₂ = Z₁ := by
    ext ω
    simp [linearMixX_apply]
  have hmain := condExp_linearMix_ae_eq (a₁₁ := 1) (a₁₂ := 0)
    hα ha₂₁ ha₂₂ hγ₁ hZ₁ hZ₂ hind hY
  rw [hX_eq] at hmain
  refine hmain.trans (ae_of_all _ fun ω ↦ ?_)
  exact linearMixCondExp_additive_eq α a₂₁ a₂₂ γ₁ γ₂ (linearMixY a₂₁ a₂₂ Z₁ Z₂ ω)

/-- In the additive-noise special case `a₁₁ = 1, a₁₂ = 0` (`X = Z₁`, `Y = a₂₁ X + a₂₂ Z₂`), for
ALL `α ∈ Ioc 0 2` (including `0 < α ≤ 1`), `id` is integrable under `condDistrib Z₁ Y P y` and
its conditional mean equals `\eqref{eq:condlinmix}` for `P.map Y`-almost every `y`. -/
theorem integral_condDistrib_linearMix_additive_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z₁ Z₂ : Ω → ℝ} {α : ℝ} (hα : α ∈ Ioc 0 2)
    {a₂₁ a₂₂ : ℝ} (ha₂₁ : a₂₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hZ₁ : HasLaw Z₁ (stableMeasure α 0 γ₁ 0) P)
    (hZ₂ : HasLaw Z₂ (stableMeasure α 0 γ₂ 0) P)
    (hind : IndepFun Z₁ Z₂ P) :
    ∀ᵐ y ∂(P.map (linearMixY a₂₁ a₂₂ Z₁ Z₂)),
      Integrable id (condDistrib Z₁ (linearMixY a₂₁ a₂₂ Z₁ Z₂) P y) ∧
      ∫ x : ℝ, x ∂(condDistrib Z₁ (linearMixY a₂₁ a₂₂ Z₁ Z₂) P y) =
        ((γ₁ : ℝ) ^ α * |a₂₁| ^ α /
          ((γ₁ : ℝ) ^ α * |a₂₁| ^ α + (γ₂ : ℝ) ^ α * |a₂₂| ^ α)) * (y / a₂₁) := by
  have hX_eq : linearMixX 1 0 Z₁ Z₂ = Z₁ := by
    ext ω
    simp [linearMixX_apply]
  have hdet : (1 : ℝ) * a₂₂ - 0 * a₂₁ ≠ 0 := by
    rw [one_mul, zero_mul, sub_zero]
    exact ha₂₂
  have hmain := integral_condDistrib_linearMix_ae_eq (a₁₁ := 1) (a₁₂ := 0)
    hα ha₂₁ ha₂₂ hdet hγ₁ hγ₂ hZ₁ hZ₂ hind
  rw [hX_eq] at hmain
  refine hmain.mono fun y ⟨hint, heq⟩ ↦ ⟨hint, ?_⟩
  rw [heq, linearMixCondExp_additive_eq]

/-- Non-degenerate intended-domain witnesses on `Ω = ℝ × ℝ` with mixing matrix
`a₁₁ = 1, a₁₂ = 1, a₂₁ = 1, a₂₂ = -1` covering both:
1. the heavy-tailed Cauchy regime `α = 1`, where `X ∉ L¹(P₁)` so Bochner conditional expectation
   is not globally defined, yet the regular conditional distribution `condDistrib X Y P₁ y` is
   integrable and satisfies `\eqref{eq:condexpct}` for `P₁.map Y`-almost every `y`; and
2. the finite-mean regime `α = 3 / 2`, where both the regular conditional expectation and the
   Bochner conditional expectation `P₂[X | σ(Y)]` equal `linearMixCondExp`. -/
theorem linearMixCondExp_intendedDomain_witness :
    let Z₁ : ℝ × ℝ → ℝ := Prod.fst
    let Z₂ : ℝ × ℝ → ℝ := Prod.snd
    let P₁ : Measure (ℝ × ℝ) := (stableMeasure 1 0 1 0).prod (stableMeasure 1 0 2 0)
    let P₂ : Measure (ℝ × ℝ) := (stableMeasure (3 / 2) 0 1 0).prod (stableMeasure (3 / 2) 0 2 0)
    (IsProbabilityMeasure P₁ ∧
      HasLaw Z₁ (stableMeasure 1 0 1 0) P₁ ∧
      HasLaw Z₂ (stableMeasure 1 0 2 0) P₁ ∧
      IndepFun Z₁ Z₂ P₁ ∧
      ¬ Integrable (linearMixX 1 1 Z₁ Z₂) P₁ ∧
      ∀ᵐ y ∂(P₁.map (linearMixY 1 (-1) Z₁ Z₂)),
        Integrable id
          (condDistrib (linearMixX 1 1 Z₁ Z₂) (linearMixY 1 (-1) Z₁ Z₂) P₁ y) ∧
        ∫ x : ℝ, x ∂(condDistrib (linearMixX 1 1 Z₁ Z₂)
            (linearMixY 1 (-1) Z₁ Z₂) P₁ y) =
          linearMixCondExp 1 1 1 1 (-1) 1 2 y) ∧
    (IsProbabilityMeasure P₂ ∧
      HasLaw Z₁ (stableMeasure (3 / 2) 0 1 0) P₂ ∧
      HasLaw Z₂ (stableMeasure (3 / 2) 0 2 0) P₂ ∧
      IndepFun Z₁ Z₂ P₂ ∧
      HasLaw (linearMixX 1 1 Z₁ Z₂)
        (stableMeasure (3 / 2) 0 (linearMixScale (3 / 2) 1 1 1 2) 0) P₂ ∧
      HasLaw (linearMixY 1 (-1) Z₁ Z₂)
        (stableMeasure (3 / 2) 0 (linearMixScale (3 / 2) 1 (-1) 1 2) 0) P₂ ∧
      (∀ t s : ℝ,
        ∫ ω, Complex.exp (((t * linearMixX 1 1 Z₁ Z₂ ω +
            s * linearMixY 1 (-1) Z₁ Z₂ ω : ℝ) : ℂ) * Complex.I) ∂P₂ =
          linearMixJointCharFun (3 / 2) 1 1 1 (-1) 1 2 t s) ∧
      (∀ y : ℝ,
        (2 * π * Complex.I *
            (stablePDFReal (3 / 2) 0 (linearMixScale (3 / 2) 1 (-1) 1 2) 0 y : ℂ))⁻¹ *
          (∫ s : ℝ, (linearMixFourierH (3 / 2) 1 1 1 (-1) 1 2 0 s : ℂ) *
            linearMixFourierG (3 / 2) 1 1 1 (-1) 1 2 0 s y) =
          (linearMixCondExp (3 / 2) 1 1 1 (-1) 1 2 y : ℂ)) ∧
      (∀ᵐ y ∂(P₂.map (linearMixY 1 (-1) Z₁ Z₂)),
        Integrable id
          (condDistrib (linearMixX 1 1 Z₁ Z₂) (linearMixY 1 (-1) Z₁ Z₂) P₂ y) ∧
        ∫ x : ℝ, x ∂(condDistrib (linearMixX 1 1 Z₁ Z₂)
            (linearMixY 1 (-1) Z₁ Z₂) P₂ y) =
          linearMixCondExp (3 / 2) 1 1 1 (-1) 1 2 y) ∧
      (P₂[linearMixX 1 1 Z₁ Z₂ |
          MeasurableSpace.comap (linearMixY 1 (-1) Z₁ Z₂) inferInstance] =ᵐ[P₂]
        fun ω ↦ linearMixCondExp (3 / 2) 1 1 1 (-1) 1 2 (linearMixY 1 (-1) Z₁ Z₂ ω))) := by
  dsimp only
  have ha₂₁ : (1 : ℝ) ≠ 0 := by norm_num
  have ha₂₂ : (-1 : ℝ) ≠ 0 := by norm_num
  have hdet : (1 : ℝ) * (-1) - 1 * 1 ≠ 0 := by norm_num
  have hγ₁ : (0 : ℝ≥0) < 1 := by norm_num
  have hγ₂ : (0 : ℝ≥0) < 2 := by norm_num
  have hβ : |(0 : ℝ)| ≤ 1 := by norm_num
  have hα₁ : (1 : ℝ) ∈ Ioc 0 2 := ⟨by norm_num, by norm_num⟩
  let _ : IsProbabilityMeasure (stableMeasure 1 0 1 0) :=
    isProbabilityMeasure_stableMeasure hα₁ hβ 1 0
  let _ : IsProbabilityMeasure (stableMeasure 1 0 2 0) :=
    isProbabilityMeasure_stableMeasure hα₁ hβ 2 0
  let P₁ : Measure (ℝ × ℝ) := (stableMeasure 1 0 1 0).prod (stableMeasure 1 0 2 0)
  have hP₁ : IsProbabilityMeasure P₁ := inferInstance
  have hZ₁_1 : HasLaw Prod.fst (stableMeasure 1 0 1 0) P₁ :=
    MeasureTheory.measurePreserving_fst.hasLaw
  have hZ₂_1 : HasLaw Prod.snd (stableMeasure 1 0 2 0) P₁ :=
    MeasureTheory.measurePreserving_snd.hasLaw
  have hind₁ : IndepFun Prod.fst Prod.snd P₁ :=
    (indepFun_iff_hasLaw_prodMk_prod hZ₁_1 hZ₂_1).mpr HasLaw.id
  have hnot_int : ¬ Integrable (linearMixX 1 1 Prod.fst Prod.snd) P₁ := by
    intro hint
    have hX1 := hasLaw_linearMixX hα₁ hZ₁_1 hZ₂_1 hind₁ 1 1
    have hnorm : Integrable (fun ω ↦ |linearMixX 1 1 Prod.fst Prod.snd ω| ^ (1 : ℝ)) P₁ := by
      simpa only [Real.norm_eq_abs, Real.rpow_one] using hint.norm
    have hiff :=
      (hX1.integrable_abs_rpow_iff_stableMeasure hα₁ hβ zero_lt_one).mp hnorm
    rcases hiff with hσ0 | h2 | hlt
    · exact (linearMixScale_pos hα₁.1 (by norm_num) hγ₁ 2).ne' hσ0
    · norm_num at h2
    · exact lt_irrefl (1 : ℝ) hlt
  have hcond₁ :=
    integral_condDistrib_linearMix_ae_eq hα₁ ha₂₁ ha₂₂ hdet hγ₁ hγ₂ hZ₁_1 hZ₂_1 hind₁
  have hα0 : (3 / 2 : ℝ) ∈ Ioc 0 2 := ⟨by norm_num, by norm_num⟩
  have hα1 : (3 / 2 : ℝ) ∈ Ioc 1 2 := ⟨by norm_num, by norm_num⟩
  let _ : IsProbabilityMeasure (stableMeasure (3 / 2) 0 1 0) :=
    isProbabilityMeasure_stableMeasure hα0 hβ 1 0
  let _ : IsProbabilityMeasure (stableMeasure (3 / 2) 0 2 0) :=
    isProbabilityMeasure_stableMeasure hα0 hβ 2 0
  let P₂ : Measure (ℝ × ℝ) :=
    (stableMeasure (3 / 2) 0 1 0).prod (stableMeasure (3 / 2) 0 2 0)
  have hP₂ : IsProbabilityMeasure P₂ := inferInstance
  have hZ₁_2 : HasLaw Prod.fst (stableMeasure (3 / 2) 0 1 0) P₂ :=
    MeasureTheory.measurePreserving_fst.hasLaw
  have hZ₂_2 : HasLaw Prod.snd (stableMeasure (3 / 2) 0 2 0) P₂ :=
    MeasureTheory.measurePreserving_snd.hasLaw
  have hind₂ : IndepFun Prod.fst Prod.snd P₂ :=
    (indepFun_iff_hasLaw_prodMk_prod hZ₁_2 hZ₂_2).mpr HasLaw.id
  exact
    ⟨⟨hP₁, hZ₁_1, hZ₂_1, hind₁, hnot_int, hcond₁⟩,
     ⟨hP₂, hZ₁_2, hZ₂_2, hind₂,
      hasLaw_linearMixX hα0 hZ₁_2 hZ₂_2 hind₂ 1 1,
      hasLaw_linearMixY hα0 hZ₁_2 hZ₂_2 hind₂ 1 (-1),
      fun t s ↦ integral_exp_linearMixXY hα0 hZ₁_2 hZ₂_2 hind₂ 1 1 1 (-1) t s,
      fun y ↦ linearMix_fourier_condExp_eq hα0 ha₂₁ hγ₁ 2 y,
      integral_condDistrib_linearMix_ae_eq hα0 ha₂₁ ha₂₂ hdet hγ₁ hγ₂ hZ₁_2 hZ₂_2 hind₂,
      condExp_linearMix_ae_eq hα1 ha₂₁ ha₂₂ hγ₁ hZ₁_2 hZ₂_2 hind₂⟩⟩

end Papers.arxiv_2601_09554
