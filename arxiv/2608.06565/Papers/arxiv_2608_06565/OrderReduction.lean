module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "Smoothness of the
   survival probability in models with a random environment: the annuity and mixed cases",
   arXiv:2608.06565, https://arxiv.org/abs/2608.06565. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.AffineResolvent.Kummer
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Distributions.Exponential
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Raising the Order of the Scalar Integro-Differential Equation

This module formalizes the reduction of the scalar survival-probability integro-differential
equation with exponential jump distributions to third-order and fourth-order linear ordinary
differential equations under standard Lean axioms.

## Main Definitions

* `negExpMeasure`: Reflected exponential distribution on `(-∞, 0)` with rate `μ > 0`, defined as
  `(expMeasure μ).map Neg.neg`.
* `mixedExpMeasure`: Convex mixture `p₁ • negExpMeasure μ₁ + p₂ • expMeasure μ₂` of downward and
  upward exponential jump distributions.
* `scalarJumpIntegral`: Scaled jump integral operator
  `α * ∫ z, ({z | 0 < u + z}).indicator (fun z ↦ Φ (u + z)) z ∂F`.
* `scalarIDELHS`: Left-hand side of the scalar integro-differential equation
  `½ σ² u² Φ''(u) + (a u + c) Φ'(u) - α Φ(u) + scalarJumpIntegral α Φ F u`.
* `diffOpPlus`, `diffOpMinus`: Constant-coefficient first-order differential annihilators
  `D_+(μ) g(u) = g'(u) + μ g(u)` and `D_-(μ) g(u) = g'(u) - μ g(u)`.
* `nonlifeThirdOrderLHS`, `annuityThirdOrderLHS`, `mixedFourthOrderLHS`: Explicit polynomial-
  coefficient linear differential operators of orders three and four obtained by applying
  `D_+`, `D_-`, and `D_+(μ₁) ∘ D_-(μ₂)` to the scalar integro-differential equation.

## Main Results

* `scalarJumpIntegral_negExpMeasure_eq`, `scalarJumpIntegral_expMeasure_eq`: Explicit change-of-
  variables representations of the downward and upward exponential jump integrals.
* `diffOpPlus_scalarJumpIntegral_negExpMeasure`, `diffOpMinus_scalarJumpIntegral_expMeasure`:
  First-order differential annihilation identities `D_+(I_down Φ)(u) = α μ Φ(u)` and
  `D_-(I_up Φ)(u) = -α μ Φ(u)` for `u > 0`.
* `diffOpPlus_comp_diffOpMinus_eq`: Commutativity `D_+(μ₁) ∘ D_-(μ₂) = D_-(μ₂) ∘ D_+(μ₁)` on
  `C²(0, ∞)`.
* `orderReduction_nonlife`, `orderReduction_annuity`: Bootstrapping of bounded `C²(0, ∞)`
  solutions of the scalar IDE to `C³(0, ∞)` and reduction to explicit third-order linear ODEs in
  the non-life and annuity exponential models.
* `orderReduction_mixed`: Bootstrapping of bounded `C²(0, ∞)` solutions of the scalar IDE to
  `C⁴(0, ∞)` and reduction to an explicit fourth-order linear ODE in the mixed exponential model.
* `mixed_annihilator_witness_one_sub_exp`, `exists_annuity_and_mixed_orderReduction_witness`:
  Concrete non-vacuity witnesses for the mixed differential annihilator and order-reduction
  theorems.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_06565

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-- Reflected exponential jump distribution on `(-∞, 0)` with rate parameter `μ`, obtained as the
pushforward of `expMeasure μ` under negation. For `μ > 0`, its Lebesgue density on `(-∞, 0)` is
`z ↦ μ * exp (μ * z)`. -/
def negExpMeasure (μ : ℝ) : Measure ℝ :=
  (expMeasure μ).map Neg.neg

theorem negExpMeasure_def (μ : ℝ) : negExpMeasure μ = (expMeasure μ).map Neg.neg := by rfl

/-- Convex-mixture two-sided exponential jump distribution with downward weight `p₁` at rate `μ₁`
and upward weight `p₂` at rate `μ₂`. -/
def mixedExpMeasure (p₁ p₂ μ₁ μ₂ : ℝ) : Measure ℝ :=
  ENNReal.ofReal p₁ • negExpMeasure μ₁ + ENNReal.ofReal p₂ • expMeasure μ₂

theorem mixedExpMeasure_def (p₁ p₂ μ₁ μ₂ : ℝ) :
    mixedExpMeasure p₁ p₂ μ₁ μ₂ =
      ENNReal.ofReal p₁ • negExpMeasure μ₁ + ENNReal.ofReal p₂ • expMeasure μ₂ := by rfl

/-- Scaled jump integral term `I(Φ)(u) = α ∫_ℝ Φ(u + z) 1_{u + z > 0} F(dz)` appearing in the
scalar survival-probability integro-differential equation. -/
def scalarJumpIntegral (α : ℝ) (Φ : ℝ → ℝ) (F : Measure ℝ) (u : ℝ) : ℝ :=
  α * ∫ z, ({z : ℝ | 0 < u + z}).indicator (fun z ↦ Φ (u + z)) z ∂F

theorem scalarJumpIntegral_def (α : ℝ) (Φ : ℝ → ℝ) (F : Measure ℝ) :
    scalarJumpIntegral α Φ F =
      fun u ↦ α * ∫ z, ({z : ℝ | 0 < u + z}).indicator (fun z ↦ Φ (u + z)) z ∂F := by rfl

@[simp]
theorem scalarJumpIntegral_apply (α : ℝ) (Φ : ℝ → ℝ) (F : Measure ℝ) (u : ℝ) :
    scalarJumpIntegral α Φ F u =
      α * ∫ z, ({z : ℝ | 0 < u + z}).indicator (fun z ↦ Φ (u + z)) z ∂F := by rfl

/-- Explicit representation `α μ e^{-μ u} ∫_0^u Φ(y) e^{μ y} dy` of the downward exponential jump
integral for `u > 0`. -/
def expDownwardJumpInt (α μ : ℝ) (Φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  α * μ * Real.exp (-μ * u) * ∫ y in (0 : ℝ)..u, Φ y * Real.exp (μ * y)

theorem expDownwardJumpInt_def (α μ : ℝ) (Φ : ℝ → ℝ) :
    expDownwardJumpInt α μ Φ =
      fun u ↦ α * μ * Real.exp (-μ * u) * ∫ y in (0 : ℝ)..u, Φ y * Real.exp (μ * y) := by rfl

@[simp]
theorem expDownwardJumpInt_apply (α μ : ℝ) (Φ : ℝ → ℝ) (u : ℝ) :
    expDownwardJumpInt α μ Φ u =
      α * μ * Real.exp (-μ * u) * ∫ y in (0 : ℝ)..u, Φ y * Real.exp (μ * y) := by rfl

/-- Explicit representation `α μ e^{μ u} ∫_{(u, ∞)} Φ(y) e^{-μ y} dy` of the upward exponential
jump integral. -/
def expUpwardJumpInt (α μ : ℝ) (Φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  α * μ * Real.exp (μ * u) * ∫ y in Ioi u, Φ y * Real.exp (-μ * y)

theorem expUpwardJumpInt_def (α μ : ℝ) (Φ : ℝ → ℝ) :
    expUpwardJumpInt α μ Φ =
      fun u ↦ α * μ * Real.exp (μ * u) * ∫ y in Ioi u, Φ y * Real.exp (-μ * y) := by rfl

@[simp]
theorem expUpwardJumpInt_apply (α μ : ℝ) (Φ : ℝ → ℝ) (u : ℝ) :
    expUpwardJumpInt α μ Φ u =
      α * μ * Real.exp (μ * u) * ∫ y in Ioi u, Φ y * Real.exp (-μ * y) := by rfl

/-- Left-hand side `½ σ² u² Φ''(u) + (a u + c) Φ'(u) - α Φ(u) + I(Φ)(u)` of the scalar
integro-differential equation. -/
def scalarIDELHS (a c σ α : ℝ) (F : Measure ℝ) (Φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  affineDiffOp a c σ Φ u - α * Φ u + scalarJumpIntegral α Φ F u

theorem scalarIDELHS_def (a c σ α : ℝ) (F : Measure ℝ) (Φ : ℝ → ℝ) :
    scalarIDELHS a c σ α F Φ =
      fun u ↦ affineDiffOp a c σ Φ u - α * Φ u + scalarJumpIntegral α Φ F u := by rfl

@[simp]
theorem scalarIDELHS_apply (a c σ α : ℝ) (F : Measure ℝ) (Φ : ℝ → ℝ) (u : ℝ) :
    scalarIDELHS a c σ α F Φ u =
      (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * deriv (deriv Φ) u + (a * u + c) * deriv Φ u -
        α * Φ u + scalarJumpIntegral α Φ F u := by
  rw [scalarIDELHS, affineDiffOp_apply]

/-- First-order differential operator `D_+(μ) g(u) = g'(u) + μ g(u)` that annihilates the downward
exponential kernel `e^{-μ u}`. -/
def diffOpPlus (μ : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  deriv g u + μ * g u

theorem diffOpPlus_def (μ : ℝ) (g : ℝ → ℝ) : diffOpPlus μ g = fun u ↦ deriv g u + μ * g u := by rfl

@[simp]
theorem diffOpPlus_apply (μ : ℝ) (g : ℝ → ℝ) (u : ℝ) :
    diffOpPlus μ g u = deriv g u + μ * g u := by rfl

/-- First-order differential operator `D_-(μ) g(u) = g'(u) - μ g(u)` that annihilates the upward
exponential kernel `e^{μ u}`. -/
def diffOpMinus (μ : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  deriv g u - μ * g u

theorem diffOpMinus_def (μ : ℝ) (g : ℝ → ℝ) :
    diffOpMinus μ g = fun u ↦ deriv g u - μ * g u := by rfl

@[simp]
theorem diffOpMinus_apply (μ : ℝ) (g : ℝ → ℝ) (u : ℝ) :
    diffOpMinus μ g u = deriv g u - μ * g u := by rfl

/-- Explicit third-order linear differential operator obtained in the non-life exponential model
by applying `D_+(μ)` to the scalar IDE:
`½ σ² u² Φ'''(u) + (½ σ² μ u² + (a + σ²) u + c) Φ''(u) + (a - α + μ (a u + c)) Φ'(u)`. -/
def nonlifeThirdOrderLHS (a c σ α μ : ℝ) (Φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * iteratedDeriv 3 Φ u +
    ((1 / 2 : ℝ) * σ ^ 2 * μ * u ^ 2 + (a + σ ^ 2) * u + c) * iteratedDeriv 2 Φ u +
    (a - α + μ * (a * u + c)) * deriv Φ u

theorem nonlifeThirdOrderLHS_def (a c σ α μ : ℝ) (Φ : ℝ → ℝ) :
    nonlifeThirdOrderLHS a c σ α μ Φ = fun u ↦
      (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * iteratedDeriv 3 Φ u +
        ((1 / 2 : ℝ) * σ ^ 2 * μ * u ^ 2 + (a + σ ^ 2) * u + c) * iteratedDeriv 2 Φ u +
        (a - α + μ * (a * u + c)) * deriv Φ u := by rfl

@[simp]
theorem nonlifeThirdOrderLHS_apply (a c σ α μ : ℝ) (Φ : ℝ → ℝ) (u : ℝ) :
    nonlifeThirdOrderLHS a c σ α μ Φ u =
      (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * iteratedDeriv 3 Φ u +
        ((1 / 2 : ℝ) * σ ^ 2 * μ * u ^ 2 + (a + σ ^ 2) * u + c) * iteratedDeriv 2 Φ u +
        (a - α + μ * (a * u + c)) * deriv Φ u := by rfl

/-- Explicit third-order linear differential operator obtained in the annuity exponential model
by applying `D_-(μ)` to the scalar IDE:
`½ σ² u² Φ'''(u) + (-½ σ² μ u² + (a + σ²) u + c) Φ''(u) + (a - α - μ (a u + c)) Φ'(u)`. -/
def annuityThirdOrderLHS (a c σ α μ : ℝ) (Φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * iteratedDeriv 3 Φ u +
    (-(1 / 2 : ℝ) * σ ^ 2 * μ * u ^ 2 + (a + σ ^ 2) * u + c) * iteratedDeriv 2 Φ u +
    (a - α - μ * (a * u + c)) * deriv Φ u

theorem annuityThirdOrderLHS_def (a c σ α μ : ℝ) (Φ : ℝ → ℝ) :
    annuityThirdOrderLHS a c σ α μ Φ = fun u ↦
      (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * iteratedDeriv 3 Φ u +
        (-(1 / 2 : ℝ) * σ ^ 2 * μ * u ^ 2 + (a + σ ^ 2) * u + c) * iteratedDeriv 2 Φ u +
        (a - α - μ * (a * u + c)) * deriv Φ u := by rfl

@[simp]
theorem annuityThirdOrderLHS_apply (a c σ α μ : ℝ) (Φ : ℝ → ℝ) (u : ℝ) :
    annuityThirdOrderLHS a c σ α μ Φ u =
      (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * iteratedDeriv 3 Φ u +
        (-(1 / 2 : ℝ) * σ ^ 2 * μ * u ^ 2 + (a + σ ^ 2) * u + c) * iteratedDeriv 2 Φ u +
        (a - α - μ * (a * u + c)) * deriv Φ u := by rfl

/-- Explicit fourth-order linear differential operator obtained in the mixed exponential model by
applying `D_+(μ₁) ∘ D_-(μ₂)` to the scalar IDE with jump measure
`mixedExpMeasure p₁ p₂ μ₁ μ₂`. -/
def mixedFourthOrderLHS (a c σ α p₁ p₂ μ₁ μ₂ : ℝ) (Φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * iteratedDeriv 4 Φ u +
    ((1 / 2 : ℝ) * σ ^ 2 * (μ₁ - μ₂) * u ^ 2 + (a + 2 * σ ^ 2) * u + c) *
      iteratedDeriv 3 Φ u +
    (-(1 / 2 : ℝ) * σ ^ 2 * μ₁ * μ₂ * u ^ 2 + (μ₁ - μ₂) * ((a + σ ^ 2) * u + c) +
        σ ^ 2 + 2 * a - α) * iteratedDeriv 2 Φ u +
    ((μ₁ - μ₂) * (a - α) - μ₁ * μ₂ * (a * u + c) + α * (p₁ * μ₁ - p₂ * μ₂)) * deriv Φ u +
    α * μ₁ * μ₂ * (1 - p₁ - p₂) * Φ u

theorem mixedFourthOrderLHS_def (a c σ α p₁ p₂ μ₁ μ₂ : ℝ) (Φ : ℝ → ℝ) :
    mixedFourthOrderLHS a c σ α p₁ p₂ μ₁ μ₂ Φ = fun u ↦
      (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * iteratedDeriv 4 Φ u +
        ((1 / 2 : ℝ) * σ ^ 2 * (μ₁ - μ₂) * u ^ 2 + (a + 2 * σ ^ 2) * u + c) *
          iteratedDeriv 3 Φ u +
        (-(1 / 2 : ℝ) * σ ^ 2 * μ₁ * μ₂ * u ^ 2 + (μ₁ - μ₂) * ((a + σ ^ 2) * u + c) +
            σ ^ 2 + 2 * a - α) * iteratedDeriv 2 Φ u +
        ((μ₁ - μ₂) * (a - α) - μ₁ * μ₂ * (a * u + c) + α * (p₁ * μ₁ - p₂ * μ₂)) * deriv Φ u +
        α * μ₁ * μ₂ * (1 - p₁ - p₂) * Φ u := by rfl

@[simp]
theorem mixedFourthOrderLHS_apply (a c σ α p₁ p₂ μ₁ μ₂ : ℝ) (Φ : ℝ → ℝ) (u : ℝ) :
    mixedFourthOrderLHS a c σ α p₁ p₂ μ₁ μ₂ Φ u =
      (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * iteratedDeriv 4 Φ u +
        ((1 / 2 : ℝ) * σ ^ 2 * (μ₁ - μ₂) * u ^ 2 + (a + 2 * σ ^ 2) * u + c) *
          iteratedDeriv 3 Φ u +
        (-(1 / 2 : ℝ) * σ ^ 2 * μ₁ * μ₂ * u ^ 2 + (μ₁ - μ₂) * ((a + σ ^ 2) * u + c) +
            σ ^ 2 + 2 * a - α) * iteratedDeriv 2 Φ u +
        ((μ₁ - μ₂) * (a - α) - μ₁ * μ₂ * (a * u + c) + α * (p₁ * μ₁ - p₂ * μ₂)) * deriv Φ u +
        α * μ₁ * μ₂ * (1 - p₁ - p₂) * Φ u := by rfl

/-! ### Jump Measure Properties and Integral Representations -/

/-- For `μ > 0`, the reflected exponential distribution `negExpMeasure μ` is a probability
measure supported on `(-∞, 0)`. -/
theorem isProbabilityMeasure_negExpMeasure {μ : ℝ} (hμ : 0 < μ) :
    IsProbabilityMeasure (negExpMeasure μ) := by
  rw [negExpMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr
    (isProbabilityMeasure_expMeasure hμ)

/-- The reflected exponential distribution puts zero mass on `[0, ∞)`. -/
theorem negExpMeasure_Ici_zero (μ : ℝ) : negExpMeasure μ (Ici 0) = 0 := by
  rw [negExpMeasure_def, Measure.map_apply measurable_neg measurableSet_Ici]
  have hsub : (Neg.neg ⁻¹' Ici (0 : ℝ)) ⊆ (Ioi (0 : ℝ))ᶜ := fun x hx ↦ by
    simp only [mem_preimage, mem_Ici, mem_compl_iff, mem_Ioi, not_lt] at hx ⊢
    linarith
  exact measure_mono_null hsub (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure μ))

/-- A convex combination `mixedExpMeasure p₁ p₂ μ₁ μ₂` with `p₁ ≥ 0`, `p₂ ≥ 0`, `p₁ + p₂ = 1`, and
`μ₁, μ₂ > 0` is a probability measure. -/
theorem isProbabilityMeasure_mixedExpMeasure {p₁ p₂ μ₁ μ₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ = 1) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    IsProbabilityMeasure (mixedExpMeasure p₁ p₂ μ₁ μ₂) := by
  have _ : IsProbabilityMeasure (negExpMeasure μ₁) := isProbabilityMeasure_negExpMeasure hμ₁
  have _ : IsProbabilityMeasure (expMeasure μ₂) := isProbabilityMeasure_expMeasure hμ₂
  refine ⟨?_⟩
  rw [mixedExpMeasure_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hp₁ hp₂, hp,
    ENNReal.ofReal_one]

/-- The mixed exponential distribution puts zero mass on `{0}`. -/
theorem mixedExpMeasure_singleton_zero (p₁ p₂ μ₁ μ₂ : ℝ) :
    mixedExpMeasure p₁ p₂ μ₁ μ₂ {0} = 0 := by
  have h1 : negExpMeasure μ₁ {0} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr (le_refl (0 : ℝ))) (negExpMeasure_Ici_zero μ₁)
  have h2 : expMeasure μ₂ {0} = 0 := by
    have hsub : ({0} : Set ℝ) ⊆ (Ioi (0 : ℝ))ᶜ := fun x hx ↦ by
      simp only [mem_singleton_iff, mem_compl_iff, mem_Ioi] at hx ⊢
      linarith
    exact measure_mono_null hsub (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure μ₂))
  rw [mixedExpMeasure_def, add_apply, smul_apply, smul_apply, h1, h2, smul_zero, smul_zero,
    add_zero]

private lemma intervalIntegrable_mul_exp {Φ : ℝ → ℝ} {M u : ℝ} (μ : ℝ) (hu : 0 < u)
    (hcont : ContinuousOn Φ (Ioi 0)) (hbdd : ∀ x ∈ Ioi 0, |Φ x| ≤ M) :
    IntervalIntegrable (fun y ↦ Φ y * Real.exp (μ * y)) volume 0 u := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le]
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (Φ u)) (hbdd u hu)
  have hmeas_Φ : AEStronglyMeasurable Φ (volume.restrict (Ioc 0 u)) :=
    (hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  have hmeas_exp : AEStronglyMeasurable (fun y ↦ Real.exp (μ * y)) (volume.restrict (Ioc 0 u)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  let B : ℝ := max 1 (Real.exp (|μ| * u))
  have _ : IsFiniteMeasure (volume.restrict (Ioc 0 u)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  refine Integrable.mono' (integrable_const (M * B)) (hmeas_Φ.mul hmeas_exp) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Filter.Eventually.of_forall fun y hy ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  have hexp_le : Real.exp (μ * y) ≤ B := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (le_max_right 1 _)
    calc
      μ * y ≤ |μ * y| := le_abs_self _
      _ = |μ| * y := by rw [abs_mul, abs_of_pos hy.1]
      _ ≤ |μ| * u := mul_le_mul_of_nonneg_left hy.2 (abs_nonneg μ)
  exact mul_le_mul (hbdd y hy.1) hexp_le (Real.exp_pos _).le hM0

private lemma integrableOn_mul_exp_neg_Ioi {Φ : ℝ → ℝ} {M a μ : ℝ} (ha : 0 ≤ a) (hμ : 0 < μ)
    (hcont : ContinuousOn Φ (Ioi 0)) (hbdd : ∀ x ∈ Ioi 0, |Φ x| ≤ M) :
    IntegrableOn (fun y ↦ Φ y * Real.exp (-μ * y)) (Ioi a) := by
  have hsub : Ioi a ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi ha
  have hmeas_Φ : AEStronglyMeasurable Φ (volume.restrict (Ioi a)) :=
    (hcont.mono hsub).aestronglyMeasurable measurableSet_Ioi
  have hmeas_exp : AEStronglyMeasurable (fun y ↦ Real.exp (-μ * y)) (volume.restrict (Ioi a)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) a).const_mul M)
    (hmeas_Φ.mul hmeas_exp) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Filter.Eventually.of_forall fun y hy ↦ by
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    exact mul_le_mul_of_nonneg_right (hbdd y (hsub hy)) (Real.exp_pos _).le

/-- Change-of-variables representation of the downward exponential jump integral:
for `μ > 0` and `u > 0`,
`scalarJumpIntegral α Φ (negExpMeasure μ) u = α μ e^{-μ u} ∫_0^u Φ(y) e^{μ y} dy`. -/
theorem scalarJumpIntegral_negExpMeasure_eq {Φ : ℝ → ℝ} {α μ u : ℝ} (hμ : 0 < μ) (hu : 0 < u) :
    scalarJumpIntegral α Φ (negExpMeasure μ) u = expDownwardJumpInt α μ Φ u := by
  rw [scalarJumpIntegral_apply, expDownwardJumpInt_apply, negExpMeasure_def]
  let g : ℝ → ℝ := fun z ↦ ({z : ℝ | 0 < u + z}).indicator (fun z ↦ Φ (u + z)) z
  have hmap : ∫ z, g z ∂(expMeasure μ).map Neg.neg = ∫ x, g (-x) ∂expMeasure μ :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding.integral_map g
  change α * ∫ z, g z ∂(expMeasure μ).map Neg.neg = _
  rw [hmap, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hμ]
  have hset : ∫ x in Ioi (0 : ℝ), (μ * Real.exp (-(μ * x))) • g (-x) =
      ∫ x in Ioo (0 : ℝ) u, μ * Real.exp (-(μ * x)) * Φ (u - x) := by
    have hsplit : ∫ x in Ioi (0 : ℝ), (μ * Real.exp (-(μ * x))) • g (-x) =
        ∫ x in Ioi (0 : ℝ),
          (Ioo (0 : ℝ) u).indicator (fun x ↦ μ * Real.exp (-(μ * x)) * Φ (u - x)) x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      change (μ * Real.exp (-(μ * x))) *
          ({z : ℝ | 0 < u + z}).indicator (fun z ↦ Φ (u + z)) (-x) =
        (Ioo (0 : ℝ) u).indicator (fun x ↦ μ * Real.exp (-(μ * x)) * Φ (u - x)) x
      by_cases hxu : x < u
      · have hpos : (-x) ∈ {z : ℝ | 0 < u + z} := by change 0 < u + -x; linarith
        have hx_mem : x ∈ Ioo (0 : ℝ) u := ⟨hx, hxu⟩
        rw [indicator_of_mem hpos, indicator_of_mem hx_mem, sub_eq_add_neg]
      · have hnpos : (-x) ∉ {z : ℝ | 0 < u + z} := by change ¬ (0 < u + -x); linarith
        rw [indicator_of_notMem hnpos, indicator_of_notMem (fun h : x ∈ Ioo 0 u ↦ hxu h.2),
          mul_zero]
    rw [hsplit, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
  rw [hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le]
  have hsub_var : (∫ x in (0 : ℝ)..u, (fun y ↦ μ * Real.exp (-(μ * (u - y))) * Φ y) (u - x)) =
      ∫ y in (0 : ℝ)..u, μ * Real.exp (-(μ * (u - y))) * Φ y := by
    simpa [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left
        (f := fun y ↦ μ * Real.exp (-(μ * (u - y))) * Φ y) (a := 0) (b := u) u)
  have hcongr1 : (∫ x in (0 : ℝ)..u, μ * Real.exp (-(μ * x)) * Φ (u - x)) =
      ∫ x in (0 : ℝ)..u, (fun y ↦ μ * Real.exp (-(μ * (u - y))) * Φ y) (u - x) :=
    intervalIntegral.integral_congr fun x _ ↦ by simp [sub_sub_cancel]
  rw [hcongr1, hsub_var]
  have hfactor : (∫ y in (0 : ℝ)..u, μ * Real.exp (-(μ * (u - y))) * Φ y) =
      (μ * Real.exp (-μ * u)) * ∫ y in (0 : ℝ)..u, Φ y * Real.exp (μ * y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hexp : Real.exp (-(μ * (u - y))) = Real.exp (-μ * u) * Real.exp (μ * y) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [hfactor]; ring

/-- Change-of-variables representation of the upward exponential jump integral:
for `μ > 0` and `u > 0`,
`scalarJumpIntegral α Φ (expMeasure μ) u = α μ e^{μ u} ∫_{(u, ∞)} Φ(y) e^{-μ y} dy`. -/
theorem scalarJumpIntegral_expMeasure_eq {Φ : ℝ → ℝ} {α μ u : ℝ} (hμ : 0 < μ) (hu : 0 < u) :
    scalarJumpIntegral α Φ (expMeasure μ) u = expUpwardJumpInt α μ Φ u := by
  rw [scalarJumpIntegral_apply, expUpwardJumpInt_apply,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hμ]
  have hcongr : ∫ z in Ioi (0 : ℝ),
        (μ * Real.exp (-(μ * z))) • ({z : ℝ | 0 < u + z}).indicator (fun z ↦ Φ (u + z)) z =
      ∫ z in Ioi (0 : ℝ), (μ * Real.exp (μ * u)) * (Φ (u + z) * Real.exp (-μ * (u + z))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have huz : z ∈ {z : ℝ | 0 < u + z} := add_pos hu hz
    rw [smul_eq_mul, indicator_of_mem huz]
    have hexp : Real.exp (-(μ * z)) = Real.exp (μ * u) * Real.exp (-μ * (u + z)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [hcongr, integral_const_mul]
  let h : ℝ → ℝ := fun y ↦ (Ioi u).indicator (fun y ↦ Φ y * Real.exp (-μ * y)) y
  have hlhs1 : (∫ z in Ioi (0 : ℝ), Φ (u + z) * Real.exp (-μ * (u + z))) =
      ∫ z in Ioi (0 : ℝ), h (u + z) :=
    setIntegral_congr_fun measurableSet_Ioi fun z hz ↦
      (indicator_of_mem (lt_add_of_pos_right u hz) (fun y ↦ Φ y * Real.exp (-μ * y))).symm
  have hlhs2 : (∫ z in Ioi (0 : ℝ), h (u + z)) = ∫ z, h (u + z) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
    have hnuz : u + z ∉ Ioi u := by simp only [mem_Ioi, not_lt] at hz ⊢; linarith
    exact indicator_of_notMem hnuz (fun y ↦ Φ y * Real.exp (-μ * y))
  rw [hlhs1, hlhs2, ← integral_indicator measurableSet_Ioi, integral_add_left_eq_self h u]
  ring

private lemma integrable_jumpIndicator_of_isProbabilityMeasure {Φ : ℝ → ℝ} {M u : ℝ}
    (F : Measure ℝ) [IsProbabilityMeasure F] (hu : 0 < u) (hcont : ContinuousOn Φ (Ioi 0))
    (hbdd : ∀ x ∈ Ioi 0, |Φ x| ≤ M) :
    Integrable (fun z ↦ ({z : ℝ | 0 < u + z}).indicator (fun z ↦ Φ (u + z)) z) F := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (Φ u)) (hbdd u hu)
  have hg_cont : ContinuousOn (fun z ↦ Φ (u + z)) {z : ℝ | 0 < u + z} :=
    hcont.comp (continuous_const.add continuous_id).continuousOn (fun _ hz ↦ hz)
  have hmeas_set : MeasurableSet {z : ℝ | 0 < u + z} :=
    (isOpen_lt continuous_const (continuous_const.add continuous_id)).measurableSet
  have hmeas : AEStronglyMeasurable
      (({z : ℝ | 0 < u + z}).indicator (fun z ↦ Φ (u + z))) F :=
    (aestronglyMeasurable_indicator_iff hmeas_set).mpr (hg_cont.aestronglyMeasurable hmeas_set)
  refine Integrable.mono' (integrable_const M) hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hz : z ∈ {z : ℝ | 0 < u + z}
  · rw [indicator_of_mem hz]; exact hbdd (u + z) hz
  · rw [indicator_of_notMem hz, abs_zero]; exact hM0

/-- Decomposition of the jump integral under a convex mixture `mixedExpMeasure p₁ p₂ μ₁ μ₂` into
the weighted sum of downward and upward exponential jump integrals. -/
theorem scalarJumpIntegral_mixedExpMeasure_eq {Φ : ℝ → ℝ} {M α p₁ p₂ μ₁ μ₂ u : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hu : 0 < u)
    (hcont : ContinuousOn Φ (Ioi 0)) (hbdd : ∀ x ∈ Ioi 0, |Φ x| ≤ M) :
    scalarJumpIntegral α Φ (mixedExpMeasure p₁ p₂ μ₁ μ₂) u =
      p₁ * expDownwardJumpInt α μ₁ Φ u + p₂ * expUpwardJumpInt α μ₂ Φ u := by
  rw [← scalarJumpIntegral_negExpMeasure_eq hμ₁ hu, ← scalarJumpIntegral_expMeasure_eq hμ₂ hu,
    scalarJumpIntegral_apply, scalarJumpIntegral_apply, scalarJumpIntegral_apply,
    mixedExpMeasure_def]
  have _ : IsProbabilityMeasure (negExpMeasure μ₁) := isProbabilityMeasure_negExpMeasure hμ₁
  have _ : IsProbabilityMeasure (expMeasure μ₂) := isProbabilityMeasure_expMeasure hμ₂
  have hint₁ := (integrable_jumpIndicator_of_isProbabilityMeasure
    (negExpMeasure μ₁) hu hcont hbdd).smul_measure (c := ENNReal.ofReal p₁) ENNReal.ofReal_ne_top
  have hint₂ := (integrable_jumpIndicator_of_isProbabilityMeasure
    (expMeasure μ₂) hu hcont hbdd).smul_measure (c := ENNReal.ofReal p₂) ENNReal.ofReal_ne_top
  rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hp₁, ENNReal.toReal_ofReal hp₂, smul_eq_mul, smul_eq_mul]
  ring

/-! ### Differential Annihilators, Smoothness Gain, and Operator Commutativity -/

/-- Pointwise derivative of the downward exponential jump integral: for continuous bounded `Φ` on
`(0, ∞)` and `u > 0`, `(d/du) expDownwardJumpInt α μ Φ u = α μ Φ(u) - μ expDownwardJumpInt α μ Φ u`.
-/
theorem hasDerivAt_expDownwardJumpInt {Φ : ℝ → ℝ} {M α μ u : ℝ}
    (hu : 0 < u) (hcont : ContinuousOn Φ (Ioi 0)) (hbdd : ∀ x ∈ Ioi 0, |Φ x| ≤ M) :
    HasDerivAt (expDownwardJumpInt α μ Φ)
      (α * μ * Φ u - μ * expDownwardJumpInt α μ Φ u) u := by
  let f : ℝ → ℝ := fun y ↦ Φ y * Real.exp (μ * y)
  let G : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, f y
  have hf_cont_on : ContinuousOn f (Ioi 0) :=
    hcont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hf_meas : StronglyMeasurableAtFilter f (𝓝 u) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun x hx ↦ hf_cont_on.continuousAt (isOpen_Ioi.mem_nhds hx)) u hu
  have hG_deriv : HasDerivAt G (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_mul_exp μ hu hcont hbdd)
      hf_meas (hf_cont_on.continuousAt (isOpen_Ioi.mem_nhds hu))
  have hexp_deriv : HasDerivAt (fun x ↦ α * μ * Real.exp (-μ * x))
      (α * μ * (Real.exp (-μ * u) * (-μ * 1))) u :=
    (((hasDerivAt_id' u).const_mul (-μ)).exp).const_mul (α * μ)
  have hprod := hexp_deriv.mul hG_deriv
  have hcancel : Real.exp (-μ * u) * Real.exp (μ * u) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hval :
      (α * μ * (Real.exp (-μ * u) * (-μ * 1))) * G u + (α * μ * Real.exp (-μ * u)) * f u =
      α * μ * Φ u - μ * expDownwardJumpInt α μ Φ u := by
    rw [expDownwardJumpInt_apply]
    calc
      (α * μ * (Real.exp (-μ * u) * (-μ * 1))) * G u +
          (α * μ * Real.exp (-μ * u)) * (Φ u * Real.exp (μ * u))
        = α * μ * Φ u * (Real.exp (-μ * u) * Real.exp (μ * u)) -
            μ * (α * μ * Real.exp (-μ * u) * G u) := by ring
      _ = α * μ * Φ u - μ * (α * μ * Real.exp (-μ * u) * G u) := by rw [hcancel, mul_one]
  rw [expDownwardJumpInt_def]
  exact hval ▸ hprod

/-- Applying `D_+(μ) = d/du + μ` to `expDownwardJumpInt α μ Φ` yields `α μ Φ(u)` for `u > 0`. -/
theorem diffOpPlus_expDownwardJumpInt {Φ : ℝ → ℝ} {M α μ u : ℝ}
    (hu : 0 < u) (hcont : ContinuousOn Φ (Ioi 0)) (hbdd : ∀ x ∈ Ioi 0, |Φ x| ≤ M) :
    diffOpPlus μ (expDownwardJumpInt α μ Φ) u = α * μ * Φ u := by
  rw [diffOpPlus_apply, (hasDerivAt_expDownwardJumpInt hu hcont hbdd).deriv]; ring

/-- Applying `D_+(μ) = d/du + μ` directly to `scalarJumpIntegral α Φ (negExpMeasure μ)` yields
`α μ Φ(u)` for `μ > 0` and `u > 0`. -/
theorem diffOpPlus_scalarJumpIntegral_negExpMeasure {Φ : ℝ → ℝ} {M α μ u : ℝ}
    (hμ : 0 < μ) (hu : 0 < u) (hcont : ContinuousOn Φ (Ioi 0))
    (hbdd : ∀ x ∈ Ioi 0, |Φ x| ≤ M) :
    diffOpPlus μ (scalarJumpIntegral α Φ (negExpMeasure μ)) u = α * μ * Φ u := by
  have heq : scalarJumpIntegral α Φ (negExpMeasure μ) =ᶠ[𝓝 u] expDownwardJumpInt α μ Φ :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun _ hx ↦
      scalarJumpIntegral_negExpMeasure_eq hμ hx
  rw [diffOpPlus_apply, heq.deriv_eq, scalarJumpIntegral_negExpMeasure_eq hμ hu,
    ← diffOpPlus_apply, diffOpPlus_expDownwardJumpInt hu hcont hbdd]

/-- Pointwise derivative of the upward exponential jump integral: for continuous bounded `Φ` on
`(0, ∞)` and `μ > 0`, `u > 0`,
`(d/du) expUpwardJumpInt α μ Φ u = μ expUpwardJumpInt α μ Φ u - α μ Φ(u)`. -/
theorem hasDerivAt_expUpwardJumpInt {Φ : ℝ → ℝ} {M α μ u : ℝ}
    (hμ : 0 < μ) (hu : 0 < u) (hcont : ContinuousOn Φ (Ioi 0))
    (hbdd : ∀ x ∈ Ioi 0, |Φ x| ≤ M) :
    HasDerivAt (expUpwardJumpInt α μ Φ)
      (μ * expUpwardJumpInt α μ Φ u - α * μ * Φ u) u := by
  let f : ℝ → ℝ := fun y ↦ Φ y * Real.exp (-μ * y)
  let H : ℝ → ℝ := fun x ↦ ∫ y in Ioi x, f y
  have hf_cont_on : ContinuousOn f (Ioi 0) :=
    hcont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hH_deriv : HasDerivAt H (-f u) u :=
    (integrableOn_mul_exp_neg_Ioi (le_refl 0) hμ hcont hbdd).hasDerivAt_integral_Ioi
      (hf_cont_on.continuousAt (isOpen_Ioi.mem_nhds hu)) hu
  have hexp_deriv : HasDerivAt (fun x ↦ α * μ * Real.exp (μ * x))
      (α * μ * (Real.exp (μ * u) * (μ * 1))) u :=
    (((hasDerivAt_id' u).const_mul μ).exp).const_mul (α * μ)
  have hprod := hexp_deriv.mul hH_deriv
  have hcancel : Real.exp (μ * u) * Real.exp (-μ * u) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hval :
      (α * μ * (Real.exp (μ * u) * (μ * 1))) * H u + (α * μ * Real.exp (μ * u)) * (-f u) =
      μ * expUpwardJumpInt α μ Φ u - α * μ * Φ u := by
    rw [expUpwardJumpInt_apply]
    calc
      (α * μ * (Real.exp (μ * u) * (μ * 1))) * H u +
          (α * μ * Real.exp (μ * u)) * (-(Φ u * Real.exp (-μ * u)))
        = μ * (α * μ * Real.exp (μ * u) * H u) -
            α * μ * Φ u * (Real.exp (μ * u) * Real.exp (-μ * u)) := by ring
      _ = μ * (α * μ * Real.exp (μ * u) * H u) - α * μ * Φ u := by rw [hcancel, mul_one]
  rw [expUpwardJumpInt_def]
  exact hval ▸ hprod

/-- Applying `D_-(μ) = d/du - μ` to `expUpwardJumpInt α μ Φ` yields `-α μ Φ(u)` for `μ > 0` and
`u > 0`. -/
theorem diffOpMinus_expUpwardJumpInt {Φ : ℝ → ℝ} {M α μ u : ℝ}
    (hμ : 0 < μ) (hu : 0 < u) (hcont : ContinuousOn Φ (Ioi 0))
    (hbdd : ∀ x ∈ Ioi 0, |Φ x| ≤ M) :
    diffOpMinus μ (expUpwardJumpInt α μ Φ) u = -(α * μ * Φ u) := by
  rw [diffOpMinus_apply, (hasDerivAt_expUpwardJumpInt hμ hu hcont hbdd).deriv]; ring

/-- Applying `D_-(μ) = d/du - μ` directly to `scalarJumpIntegral α Φ (expMeasure μ)` yields
`-α μ Φ(u)` for `μ > 0` and `u > 0`. -/
theorem diffOpMinus_scalarJumpIntegral_expMeasure {Φ : ℝ → ℝ} {M α μ u : ℝ}
    (hμ : 0 < μ) (hu : 0 < u) (hcont : ContinuousOn Φ (Ioi 0))
    (hbdd : ∀ x ∈ Ioi 0, |Φ x| ≤ M) :
    diffOpMinus μ (scalarJumpIntegral α Φ (expMeasure μ)) u = -(α * μ * Φ u) := by
  have heq : scalarJumpIntegral α Φ (expMeasure μ) =ᶠ[𝓝 u] expUpwardJumpInt α μ Φ :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun _ hx ↦
      scalarJumpIntegral_expMeasure_eq hμ hx
  rw [diffOpMinus_apply, heq.deriv_eq, scalarJumpIntegral_expMeasure_eq hμ hu,
    ← diffOpMinus_apply, diffOpMinus_expUpwardJumpInt hμ hu hcont hbdd]

private lemma contDiffOn_succ_of_hasDerivAt_linear {Φ F : ℝ → ℝ} (c₁ c₂ : ℝ) {n : ℕ}
    (hΦ : ContDiffOn ℝ n Φ (Ioi 0))
    (hd : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt F (c₁ * Φ u + c₂ * F u) u) :
    ContDiffOn ℝ (n + 1 : ℕ) F (Ioi 0) := by
  have hcont : ContinuousOn Φ (Ioi 0) := hΦ.continuousOn
  have hdiff : DifferentiableOn ℝ F (Ioi 0) := fun u hu ↦
    (hd u hu).differentiableAt.differentiableWithinAt
  induction n with
  | zero =>
    rw [Nat.zero_add, Nat.cast_one, contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
    refine ⟨hdiff, (((continuousOn_const (c := c₁)).mul hcont).add
      ((continuousOn_const (c := c₂)).mul hdiff.continuousOn)).congr fun u hu ↦ ?_⟩
    rw [derivWithin_of_isOpen isOpen_Ioi hu, (hd u hu).deriv]; rfl
  | succ k ih =>
    have hle : (k : WithTop ENat) ≤ ((k + 1 : ℕ) : WithTop ENat) :=
      Nat.cast_le.mpr (Nat.le_succ k)
    have hk : ContDiffOn ℝ (k + 1 : ℕ) F (Ioi 0) := ih (hΦ.of_le hle)
    rw [show ((k + 1 + 1 : ℕ) : WithTop ENat) = ((k + 1 : ℕ) : WithTop ENat) + 1 by norm_cast,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨hdiff, by simp, (((contDiffOn_const (c := c₁)).mul hΦ).add
      ((contDiffOn_const (c := c₂)).mul hk)).congr fun u hu ↦ ?_⟩
    rw [(hd u hu).deriv]

/-- Smoothness gain for the downward exponential jump integral: if `Φ` is `C^n` and bounded on
`(0, ∞)`, then `expDownwardJumpInt α μ Φ` is `C^{n+1}` on `(0, ∞)`. -/
theorem contDiffOn_expDownwardJumpInt {Φ : ℝ → ℝ} {M α μ : ℝ} {n : ℕ}
    (hΦ : ContDiffOn ℝ n Φ (Ioi 0)) (hbdd : ∀ x ∈ Ioi 0, |Φ x| ≤ M) :
    ContDiffOn ℝ (n + 1 : ℕ) (expDownwardJumpInt α μ Φ) (Ioi 0) :=
  contDiffOn_succ_of_hasDerivAt_linear (α * μ) (-μ) hΦ fun u hu ↦ by
    simpa [sub_eq_add_neg, neg_mul] using hasDerivAt_expDownwardJumpInt hu hΦ.continuousOn hbdd

/-- Smoothness gain for the upward exponential jump integral: if `Φ` is `C^n` and bounded on
`(0, ∞)` and `μ > 0`, then `expUpwardJumpInt α μ Φ` is `C^{n+1}` on `(0, ∞)`. -/
theorem contDiffOn_expUpwardJumpInt {Φ : ℝ → ℝ} {M α μ : ℝ} {n : ℕ}
    (hμ : 0 < μ) (hΦ : ContDiffOn ℝ n Φ (Ioi 0)) (hbdd : ∀ x ∈ Ioi 0, |Φ x| ≤ M) :
    ContDiffOn ℝ (n + 1 : ℕ) (expUpwardJumpInt α μ Φ) (Ioi 0) :=
  contDiffOn_succ_of_hasDerivAt_linear (-(α * μ)) μ hΦ fun u hu ↦ by
    convert hasDerivAt_expUpwardJumpInt hμ hu hΦ.continuousOn hbdd using 1
    ring

private lemma diff_and_diff_deriv_of_contDiffOn_two {g : ℝ → ℝ} {u : ℝ}
    (hg : ContDiffOn ℝ 2 g (Ioi 0)) (hu : 0 < u) :
    DifferentiableAt ℝ g u ∧ DifferentiableAt ℝ (deriv g) u := by
  have hg_at : ContDiffAt ℝ 2 g u := hg.contDiffAt (isOpen_Ioi.mem_nhds hu)
  have hg1 : ContDiffOn ℝ 1 (deriv g) (Ioi 0) := hg.deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact ⟨hg_at.differentiableAt (by norm_num),
    (hg1.contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt (by norm_num)⟩

/-- Explicit second-order expansion of `(D_+(μ₁) ∘ D_-(μ₂)) g(u)` on `C²(0, ∞)`. -/
theorem diffOpPlus_diffOpMinus_apply {g : ℝ → ℝ} {μ₁ μ₂ u : ℝ}
    (hg : ContDiffOn ℝ 2 g (Ioi 0)) (hu : 0 < u) :
    diffOpPlus μ₁ (diffOpMinus μ₂ g) u =
      iteratedDeriv 2 g u + (μ₁ - μ₂) * deriv g u - μ₁ * μ₂ * g u := by
  obtain ⟨hdiff0, hdiff1⟩ := diff_and_diff_deriv_of_contDiffOn_two hg hu
  rw [diffOpPlus_apply, diffOpMinus_apply, diffOpMinus_def,
    ((hdiff1.hasDerivAt).fun_sub ((hdiff0.hasDerivAt).const_mul μ₂)).deriv,
    iteratedDeriv_succ, iteratedDeriv_one]
  ring

/-- Explicit second-order expansion of `(D_-(μ₂) ∘ D_+(μ₁)) g(u)` on `C²(0, ∞)`. -/
theorem diffOpMinus_diffOpPlus_apply {g : ℝ → ℝ} {μ₁ μ₂ u : ℝ}
    (hg : ContDiffOn ℝ 2 g (Ioi 0)) (hu : 0 < u) :
    diffOpMinus μ₂ (diffOpPlus μ₁ g) u =
      iteratedDeriv 2 g u + (μ₁ - μ₂) * deriv g u - μ₁ * μ₂ * g u := by
  obtain ⟨hdiff0, hdiff1⟩ := diff_and_diff_deriv_of_contDiffOn_two hg hu
  rw [diffOpMinus_apply, diffOpPlus_apply, diffOpPlus_def,
    ((hdiff1.hasDerivAt).fun_add ((hdiff0.hasDerivAt).const_mul μ₁)).deriv,
    iteratedDeriv_succ, iteratedDeriv_one]
  ring

/-- Commutativity of the constant-coefficient differential operators `D_+(μ₁)` and `D_-(μ₂)` on
`C²(0, ∞)`. -/
theorem diffOpPlus_comp_diffOpMinus_eq {g : ℝ → ℝ} {μ₁ μ₂ u : ℝ}
    (hg : ContDiffOn ℝ 2 g (Ioi 0)) (hu : 0 < u) :
    diffOpPlus μ₁ (diffOpMinus μ₂ g) u = diffOpMinus μ₂ (diffOpPlus μ₁ g) u := by
  rw [diffOpPlus_diffOpMinus_apply hg hu, diffOpMinus_diffOpPlus_apply hg hu]

/-- Joint annihilation of the mixed exponential jump integral by `D_+(μ₁) ∘ D_-(μ₂)`: both
integral terms disappear, leaving the purely local first-order combination
`α p₁ μ₁ D_-(μ₂) Φ(u) - α p₂ μ₂ D_+(μ₁) Φ(u)`. -/
theorem diffOpPlus_diffOpMinus_mixedJump_eq {Φ : ℝ → ℝ} {M α p₁ p₂ μ₁ μ₂ u : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hu : 0 < u)
    (hΦ : ContDiffOn ℝ 1 Φ (Ioi 0)) (hbdd : ∀ x ∈ Ioi 0, |Φ x| ≤ M) :
    diffOpPlus μ₁ (diffOpMinus μ₂ (scalarJumpIntegral α Φ (mixedExpMeasure p₁ p₂ μ₁ μ₂))) u =
      α * p₁ * μ₁ * diffOpMinus μ₂ Φ u - α * p₂ * μ₂ * diffOpPlus μ₁ Φ u := by
  have hcont : ContinuousOn Φ (Ioi 0) := hΦ.continuousOn
  let I₁ := expDownwardJumpInt α μ₁ Φ
  let I₂ := expUpwardJumpInt α μ₂ Φ
  have hI₁_c2 : ContDiffOn ℝ 2 I₁ (Ioi 0) := contDiffOn_expDownwardJumpInt (n := 1) hΦ hbdd
  have hI₂_c2 : ContDiffOn ℝ 2 I₂ (Ioi 0) := contDiffOn_expUpwardJumpInt (n := 1) hμ₂ hΦ hbdd
  have heq_dm : diffOpMinus μ₂ (scalarJumpIntegral α Φ (mixedExpMeasure p₁ p₂ μ₁ μ₂)) =ᶠ[𝓝 u]
      fun x ↦ p₁ * diffOpMinus μ₂ I₁ x + p₂ * diffOpMinus μ₂ I₂ x := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
    have hloc : scalarJumpIntegral α Φ (mixedExpMeasure p₁ p₂ μ₁ μ₂) =ᶠ[𝓝 x]
        fun y ↦ p₁ * I₁ y + p₂ * I₂ y :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun _ hy ↦
        scalarJumpIntegral_mixedExpMeasure_eq hp₁ hp₂ hμ₁ hμ₂ hy hcont hbdd
    obtain ⟨hd1, _⟩ := diff_and_diff_deriv_of_contDiffOn_two hI₁_c2 hx
    obtain ⟨hd2, _⟩ := diff_and_diff_deriv_of_contDiffOn_two hI₂_c2 hx
    rw [diffOpMinus_apply, hloc.deriv_eq, hloc.self_of_nhds,
      (((hd1.hasDerivAt).const_mul p₁).fun_add ((hd2.hasDerivAt).const_mul p₂)).deriv,
      diffOpMinus_apply, diffOpMinus_apply]
    ring
  have hdm1_diff : DifferentiableAt ℝ (diffOpMinus μ₂ I₁) u := by
    obtain ⟨hd0, hd1⟩ := diff_and_diff_deriv_of_contDiffOn_two hI₁_c2 hu
    rw [diffOpMinus_def]; exact hd1.fun_sub (hd0.const_mul μ₂)
  have hdm2_diff : DifferentiableAt ℝ (diffOpMinus μ₂ I₂) u := by
    obtain ⟨hd0, hd1⟩ := diff_and_diff_deriv_of_contDiffOn_two hI₂_c2 hu
    rw [diffOpMinus_def]; exact hd1.fun_sub (hd0.const_mul μ₂)
  have hstep1 : diffOpPlus μ₁
      (diffOpMinus μ₂ (scalarJumpIntegral α Φ (mixedExpMeasure p₁ p₂ μ₁ μ₂))) u =
      p₁ * diffOpPlus μ₁ (diffOpMinus μ₂ I₁) u + p₂ * diffOpPlus μ₁ (diffOpMinus μ₂ I₂) u := by
    rw [diffOpPlus_apply, heq_dm.deriv_eq, heq_dm.self_of_nhds,
      (((hdm1_diff.hasDerivAt).const_mul p₁).fun_add ((hdm2_diff.hasDerivAt).const_mul p₂)).deriv,
      diffOpPlus_apply, diffOpPlus_apply]
    ring
  rw [hstep1, diffOpPlus_comp_diffOpMinus_eq hI₁_c2 hu]
  have hΦ_diff : DifferentiableAt ℝ Φ u :=
    (hΦ.contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt (by norm_num)
  have hterm1 : diffOpMinus μ₂ (diffOpPlus μ₁ I₁) u = α * μ₁ * diffOpMinus μ₂ Φ u := by
    have heq_p1 : diffOpPlus μ₁ I₁ =ᶠ[𝓝 u] fun x ↦ α * μ₁ * Φ x :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun _ hx ↦
        diffOpPlus_expDownwardJumpInt hx hcont hbdd
    rw [diffOpMinus_apply, heq_p1.deriv_eq, diffOpPlus_expDownwardJumpInt hu hcont hbdd,
      ((hΦ_diff.hasDerivAt).const_mul (α * μ₁)).deriv, diffOpMinus_apply]
    ring
  have hterm2 : diffOpPlus μ₁ (diffOpMinus μ₂ I₂) u = -(α * μ₂ * diffOpPlus μ₁ Φ u) := by
    have heq_m2 : diffOpMinus μ₂ I₂ =ᶠ[𝓝 u] fun x ↦ -(α * μ₂ * Φ x) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun _ hx ↦
        diffOpMinus_expUpwardJumpInt hμ₂ hx hcont hbdd
    rw [diffOpPlus_apply, heq_m2.deriv_eq, diffOpMinus_expUpwardJumpInt hμ₂ hu hcont hbdd,
      (((hΦ_diff.hasDerivAt).const_mul (α * μ₂)).fun_neg).deriv, diffOpPlus_apply]
    ring
  rw [hterm1, hterm2]; ring

/-! ### Smoothness Bootstrapping and Order-Raising Reductions -/

private lemma bootstrap_contDiffOn_succ_of_scalarIDE {Φ J : ℝ → ℝ} (a c σ α : ℝ) {n : ℕ}
    (hσ : 0 < σ) (hΦ : ContDiffOn ℝ (n + 2 : ℕ) Φ (Ioi 0))
    (hJ : ContDiffOn ℝ (n + 1 : ℕ) J (Ioi 0))
    (hIDE : ∀ u ∈ Ioi (0 : ℝ),
      (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * deriv (deriv Φ) u + (a * u + c) * deriv Φ u -
        α * Φ u + J u = 0) :
    ContDiffOn ℝ (n + 3 : ℕ) Φ (Ioi 0) := by
  have hΦ' : ContDiffOn ℝ (n + 1 : ℕ) (deriv Φ) (Ioi 0) :=
    hΦ.deriv_of_isOpen isOpen_Ioi (by norm_cast)
  have hnum : ContDiffOn ℝ (n + 1 : ℕ)
      (fun u ↦ -((a * u + c) * deriv Φ u - α * Φ u + J u)) (Ioi 0) :=
    (((((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).mul hΦ').sub
      (contDiffOn_const.mul (hΦ.of_le (Nat.cast_le.mpr (Nat.le_succ (n + 1)))))).add hJ).neg
  have hden : ContDiffOn ℝ (n + 1 : ℕ) (fun u ↦ (1 / 2 : ℝ) * σ ^ 2 * u ^ 2) (Ioi 0) :=
    contDiffOn_const.mul (contDiffOn_id.pow 2)
  have hden_ne : ∀ u ∈ Ioi (0 : ℝ), (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 ≠ 0 := fun u hu ↦ by
    have hu_pos : 0 < u := hu; exact ne_of_gt (by positivity)
  have hΦ'' : ContDiffOn ℝ (n + 1 : ℕ) (deriv (deriv Φ)) (Ioi 0) := by
    refine (hnum.div hden hden_ne).congr fun u hu ↦ ?_
    change deriv (deriv Φ) u =
      -((a * u + c) * deriv Φ u - α * Φ u + J u) / ((1 / 2 : ℝ) * σ ^ 2 * u ^ 2)
    rw [eq_div_iff (hden_ne u hu)]
    linarith [hIDE u hu]
  have hΦ'_succ : ContDiffOn ℝ (n + 2 : ℕ) (deriv Φ) (Ioi 0) := by
    rw [show ((n + 2 : ℕ) : WithTop ENat) = ((n + 1 : ℕ) : WithTop ENat) + 1 by norm_cast,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨hΦ'.differentiableOn (by norm_cast), by simp, hΦ''⟩
  rw [show ((n + 3 : ℕ) : WithTop ENat) = ((n + 2 : ℕ) : WithTop ENat) + 1 by norm_cast,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨hΦ.differentiableOn (by norm_cast), by simp, hΦ'_succ⟩

private lemma hasDerivAt_const_mul_sq (C u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ C * x ^ 2) (2 * C * u) u := by
  have h := ((hasDerivAt_id' u).fun_mul (hasDerivAt_id' u)).const_mul C
  have hfn : (fun y : ℝ ↦ C * (y * y)) = fun x : ℝ ↦ C * x ^ 2 := by ext x; ring
  have hval : C * (1 * u + u * 1) = 2 * C * u := by ring
  rw [hfn, hval] at h
  exact h

private lemma deriv_affineDiffPart {Φ : ℝ → ℝ} {a c σ α u : ℝ}
    (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0)) (hu : 0 < u) :
    HasDerivAt (fun x ↦ affineDiffOp a c σ Φ x - α * Φ x)
      ((1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * iteratedDeriv 3 Φ u +
        ((a + σ ^ 2) * u + c) * iteratedDeriv 2 Φ u + (a - α) * deriv Φ u) u := by
  have hΦ1 : ContDiffOn ℝ 2 (deriv Φ) (Ioi 0) := hΦ.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hΦ2 : ContDiffOn ℝ 1 (deriv (deriv Φ)) (Ioi 0) :=
    hΦ1.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hd0 := ((hΦ.contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt (by norm_num)).hasDerivAt
  have hd1 := ((hΦ1.contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt (by norm_num)).hasDerivAt
  have hd2 := ((hΦ2.contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt (by norm_num)).hasDerivAt
  have hsq := hasDerivAt_const_mul_sq ((1 / 2 : ℝ) * σ ^ 2) u
  have hlin := ((hasDerivAt_id' u).const_mul a).fun_add (hasDerivAt_const u c)
  have hmain := ((hsq.fun_mul hd2).fun_add (hlin.fun_mul hd1)).fun_sub (hd0.const_mul α)
  have heq_fn : (fun x ↦ affineDiffOp a c σ Φ x - α * Φ x) =
      fun x ↦ ((1 / 2 : ℝ) * σ ^ 2 * x ^ 2) * deriv (deriv Φ) x +
        (a * x + c) * deriv Φ x - α * Φ x := by ext x; rw [affineDiffOp_apply]
  have hi2 : iteratedDeriv 2 Φ = deriv (deriv Φ) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hi3 : iteratedDeriv 3 Φ u = deriv (deriv (deriv Φ)) u := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hi2]
  rw [heq_fn]
  convert hmain using 1
  rw [hi3, hi2]; ring

private lemma deriv_nonlifeThirdOrderLHS {Φ : ℝ → ℝ} {a c σ α μ u : ℝ}
    (hΦ : ContDiffOn ℝ 4 Φ (Ioi 0)) (hu : 0 < u) :
    HasDerivAt (nonlifeThirdOrderLHS a c σ α μ Φ)
      ((1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * iteratedDeriv 4 Φ u +
        ((1 / 2 : ℝ) * σ ^ 2 * μ * u ^ 2 + (a + 2 * σ ^ 2) * u + c) * iteratedDeriv 3 Φ u +
        (σ ^ 2 * μ * u + a + σ ^ 2 + a - α + μ * (a * u + c)) * iteratedDeriv 2 Φ u +
        μ * a * deriv Φ u) u := by
  have hi2 : iteratedDeriv 2 Φ = deriv (deriv Φ) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hi3 : iteratedDeriv 3 Φ = deriv (iteratedDeriv 2 Φ) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  have hi4 : iteratedDeriv 4 Φ = deriv (iteratedDeriv 3 Φ) := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ]
  have hΦ1 : ContDiffOn ℝ 3 (deriv Φ) (Ioi 0) := hΦ.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hΦ2 : ContDiffOn ℝ 2 (iteratedDeriv 2 Φ) (Ioi 0) := by
    rw [hi2]; exact hΦ1.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hΦ3 : ContDiffOn ℝ 1 (iteratedDeriv 3 Φ) (Ioi 0) := by
    rw [hi3]; exact hΦ2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hd1 : HasDerivAt (deriv Φ) (iteratedDeriv 2 Φ u) u := by
    rw [hi2]
    exact ((hΦ1.contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt (by norm_num)).hasDerivAt
  have hd2 : HasDerivAt (iteratedDeriv 2 Φ) (iteratedDeriv 3 Φ u) u := by
    rw [hi3]
    exact ((hΦ2.contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt (by norm_num)).hasDerivAt
  have hd3 : HasDerivAt (iteratedDeriv 3 Φ) (iteratedDeriv 4 Φ u) u := by
    rw [hi4]
    exact ((hΦ3.contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt (by norm_num)).hasDerivAt
  have hc3 := hasDerivAt_const_mul_sq ((1 / 2 : ℝ) * σ ^ 2) u
  have hc2 := ((hasDerivAt_const_mul_sq ((1 / 2 : ℝ) * σ ^ 2 * μ) u).fun_add
    ((hasDerivAt_id' u).const_mul (a + σ ^ 2))).fun_add (hasDerivAt_const u c)
  have hc1 := (hasDerivAt_const u (a - α)).fun_add
    ((((hasDerivAt_id' u).const_mul a).fun_add (hasDerivAt_const u c)).const_mul μ)
  rw [nonlifeThirdOrderLHS_def]
  convert ((hc3.fun_mul hd3).fun_add (hc2.fun_mul hd2)).fun_add (hc1.fun_mul hd1) using 1
  ring

/-- **Order reduction in the non-life exponential model**:
Let the jump distribution be the reflected exponential distribution `negExpMeasure μ` (`μ > 0`) on
`(-∞, 0)`. Any bounded `C²(0, ∞)` solution `Φ` of the scalar integro-differential equation
`scalarIDELHS a c σ α (negExpMeasure μ) Φ u = 0` (`σ > 0`) automatically belongs to `C³(0, ∞)` and
satisfies the third-order linear ordinary differential equation
`nonlifeThirdOrderLHS a c σ α μ Φ u = 0` for all `u > 0`. -/
theorem orderReduction_nonlife {Φ : ℝ → ℝ} {M a c σ α μ : ℝ}
    (hσ : 0 < σ) (hμ : 0 < μ)
    (hΦ : ContDiffOn ℝ 2 Φ (Ioi 0)) (hbdd : ∀ x ∈ Ioi 0, |Φ x| ≤ M)
    (hIDE : ∀ u ∈ Ioi (0 : ℝ), scalarIDELHS a c σ α (negExpMeasure μ) Φ u = 0) :
    ContDiffOn ℝ 3 Φ (Ioi 0) ∧
      ∀ u ∈ Ioi (0 : ℝ), nonlifeThirdOrderLHS a c σ α μ Φ u = 0 := by
  have hJ_c1 : ContDiffOn ℝ 1 (expDownwardJumpInt α μ Φ) (Ioi 0) :=
    (contDiffOn_expDownwardJumpInt (n := 2) hΦ hbdd).of_le (by norm_num)
  have hΦ3 : ContDiffOn ℝ 3 Φ (Ioi 0) := by
    refine bootstrap_contDiffOn_succ_of_scalarIDE a c σ α (n := 0) hσ hΦ hJ_c1 fun u hu ↦ ?_
    have heq := hIDE u hu
    rw [scalarIDELHS_apply, scalarJumpIntegral_negExpMeasure_eq hμ hu] at heq; exact heq
  refine ⟨hΦ3, fun u hu ↦ ?_⟩
  have hzero : scalarIDELHS a c σ α (negExpMeasure μ) Φ =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun x hx ↦ hIDE x hx
  have hzero_op : diffOpPlus μ (scalarIDELHS a c σ α (negExpMeasure μ) Φ) u = 0 := by
    rw [diffOpPlus_apply, hzero.deriv_eq, hIDE u hu, deriv_const]; ring
  have hsplit : scalarIDELHS a c σ α (negExpMeasure μ) Φ =ᶠ[𝓝 u]
      fun x ↦ (affineDiffOp a c σ Φ x - α * Φ x) + expDownwardJumpInt α μ Φ x := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
    rw [scalarIDELHS_def]; dsimp only; rw [scalarJumpIntegral_negExpMeasure_eq hμ hx]
  have hi2 : iteratedDeriv 2 Φ u = deriv (deriv Φ) u := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hexpand : diffOpPlus μ (scalarIDELHS a c σ α (negExpMeasure μ) Φ) u =
      nonlifeThirdOrderLHS a c σ α μ Φ u := by
    rw [diffOpPlus_apply, hsplit.deriv_eq, hsplit.self_of_nhds,
      ((deriv_affineDiffPart hΦ3 hu).fun_add
        (hasDerivAt_expDownwardJumpInt hu hΦ.continuousOn hbdd)).deriv]
    dsimp only
    rw [affineDiffOp_apply, nonlifeThirdOrderLHS_apply, hi2]
    ring
  rw [← hexpand, hzero_op]

/-- **Order reduction in the annuity exponential model**:
Let the jump distribution be the upward exponential distribution `expMeasure μ` (`μ > 0`) on
`(0, ∞)`. Any bounded `C²(0, ∞)` solution `Φ` of the scalar integro-differential equation
`scalarIDELHS a c σ α (expMeasure μ) Φ u = 0` (`σ > 0`) automatically belongs to `C³(0, ∞)` and
satisfies the third-order linear ordinary differential equation
`annuityThirdOrderLHS a c σ α μ Φ u = 0` for all `u > 0`. -/
theorem orderReduction_annuity {Φ : ℝ → ℝ} {M a c σ α μ : ℝ}
    (hσ : 0 < σ) (hμ : 0 < μ)
    (hΦ : ContDiffOn ℝ 2 Φ (Ioi 0)) (hbdd : ∀ x ∈ Ioi 0, |Φ x| ≤ M)
    (hIDE : ∀ u ∈ Ioi (0 : ℝ), scalarIDELHS a c σ α (expMeasure μ) Φ u = 0) :
    ContDiffOn ℝ 3 Φ (Ioi 0) ∧
      ∀ u ∈ Ioi (0 : ℝ), annuityThirdOrderLHS a c σ α μ Φ u = 0 := by
  have hJ_c1 : ContDiffOn ℝ 1 (expUpwardJumpInt α μ Φ) (Ioi 0) :=
    (contDiffOn_expUpwardJumpInt (n := 2) hμ hΦ hbdd).of_le (by norm_num)
  have hΦ3 : ContDiffOn ℝ 3 Φ (Ioi 0) := by
    refine bootstrap_contDiffOn_succ_of_scalarIDE a c σ α (n := 0) hσ hΦ hJ_c1 fun u hu ↦ ?_
    have heq := hIDE u hu
    rw [scalarIDELHS_apply, scalarJumpIntegral_expMeasure_eq hμ hu] at heq; exact heq
  refine ⟨hΦ3, fun u hu ↦ ?_⟩
  have hzero : scalarIDELHS a c σ α (expMeasure μ) Φ =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun x hx ↦ hIDE x hx
  have hzero_op : diffOpMinus μ (scalarIDELHS a c σ α (expMeasure μ) Φ) u = 0 := by
    rw [diffOpMinus_apply, hzero.deriv_eq, hIDE u hu, deriv_const]; ring
  have hsplit : scalarIDELHS a c σ α (expMeasure μ) Φ =ᶠ[𝓝 u]
      fun x ↦ (affineDiffOp a c σ Φ x - α * Φ x) + expUpwardJumpInt α μ Φ x := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
    rw [scalarIDELHS_def]; dsimp only; rw [scalarJumpIntegral_expMeasure_eq hμ hx]
  have hi2 : iteratedDeriv 2 Φ u = deriv (deriv Φ) u := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hexpand : diffOpMinus μ (scalarIDELHS a c σ α (expMeasure μ) Φ) u =
      annuityThirdOrderLHS a c σ α μ Φ u := by
    rw [diffOpMinus_apply, hsplit.deriv_eq, hsplit.self_of_nhds,
      ((deriv_affineDiffPart hΦ3 hu).fun_add
        (hasDerivAt_expUpwardJumpInt hμ hu hΦ.continuousOn hbdd)).deriv]
    dsimp only
    rw [affineDiffOp_apply, annuityThirdOrderLHS_apply, hi2]
    ring
  rw [← hexpand, hzero_op]

/-- **Order reduction in the mixed exponential model**:
Let the jump distribution be the two-sided exponential mixture `mixedExpMeasure p₁ p₂ μ₁ μ₂`
with `p₁ ≥ 0`, `p₂ ≥ 0`, and `μ₁, μ₂ > 0`. Any bounded `C²(0, ∞)` solution `Φ` of the scalar
integro-differential equation `scalarIDELHS a c σ α (mixedExpMeasure p₁ p₂ μ₁ μ₂) Φ u = 0`
(`σ > 0`) automatically belongs to `C⁴(0, ∞)` and satisfies the fourth-order linear ordinary
differential equation `mixedFourthOrderLHS a c σ α p₁ p₂ μ₁ μ₂ Φ u = 0` for all `u > 0`. When
`p₁ + p₂ = 1`, the zeroth-order coefficient vanishes identically. -/
theorem orderReduction_mixed {Φ : ℝ → ℝ} {M a c σ α p₁ p₂ μ₁ μ₂ : ℝ}
    (hσ : 0 < σ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hΦ : ContDiffOn ℝ 2 Φ (Ioi 0)) (hbdd : ∀ x ∈ Ioi 0, |Φ x| ≤ M)
    (hIDE : ∀ u ∈ Ioi (0 : ℝ),
      scalarIDELHS a c σ α (mixedExpMeasure p₁ p₂ μ₁ μ₂) Φ u = 0) :
    ContDiffOn ℝ 4 Φ (Ioi 0) ∧
      ∀ u ∈ Ioi (0 : ℝ), mixedFourthOrderLHS a c σ α p₁ p₂ μ₁ μ₂ Φ u = 0 := by
  have hcont : ContinuousOn Φ (Ioi 0) := hΦ.continuousOn
  let J : ℝ → ℝ := fun x ↦
    p₁ * expDownwardJumpInt α μ₁ Φ x + p₂ * expUpwardJumpInt α μ₂ Φ x
  have hJ_c3 : ContDiffOn ℝ 3 J (Ioi 0) :=
    (contDiffOn_const.mul (contDiffOn_expDownwardJumpInt (n := 2) hΦ hbdd)).add
      (contDiffOn_const.mul (contDiffOn_expUpwardJumpInt (n := 2) hμ₂ hΦ hbdd))
  have hIDE_J : ∀ u ∈ Ioi (0 : ℝ),
      (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * deriv (deriv Φ) u + (a * u + c) * deriv Φ u -
        α * Φ u + J u = 0 := fun u hu ↦ by
    have heq := hIDE u hu
    rw [scalarIDELHS_apply, scalarJumpIntegral_mixedExpMeasure_eq hp₁ hp₂ hμ₁ hμ₂ hu hcont hbdd]
      at heq
    exact heq
  have hΦ3 : ContDiffOn ℝ 3 Φ (Ioi 0) :=
    bootstrap_contDiffOn_succ_of_scalarIDE a c σ α (n := 0) hσ hΦ
      (hJ_c3.of_le (by norm_num)) hIDE_J
  have hΦ4 : ContDiffOn ℝ 4 Φ (Ioi 0) :=
    bootstrap_contDiffOn_succ_of_scalarIDE a c σ α (n := 1) hσ hΦ3
      (hJ_c3.of_le (by norm_num)) hIDE_J
  refine ⟨hΦ4, fun u hu ↦ ?_⟩
  let S := scalarIDELHS a c σ α (mixedExpMeasure p₁ p₂ μ₁ μ₂) Φ
  have hdmS_zero : diffOpMinus μ₂ S =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
    have hloc : S =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ hIDE y hy
    have hSx : S x = 0 := hIDE x hx
    rw [diffOpMinus_apply, hloc.deriv_eq, hSx, deriv_const]; ring
  have hzero_op : diffOpPlus μ₁ (diffOpMinus μ₂ S) u = 0 := by
    rw [diffOpPlus_apply, hdmS_zero.deriv_eq, hdmS_zero.self_of_nhds, deriv_const]; ring
  let A : ℝ → ℝ := fun x ↦ affineDiffOp a c σ Φ x - α * Φ x
  let JM := scalarJumpIntegral α Φ (mixedExpMeasure p₁ p₂ μ₁ μ₂)
  have hA_plus : ∀ x ∈ Ioi (0 : ℝ),
      diffOpPlus μ₁ A x = nonlifeThirdOrderLHS a c σ α μ₁ Φ x - α * μ₁ * Φ x := fun x hx ↦ by
    have hi2 : iteratedDeriv 2 Φ x = deriv (deriv Φ) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [diffOpPlus_apply, (deriv_affineDiffPart hΦ3 hx).deriv]
    dsimp only [A]
    rw [affineDiffOp_apply, nonlifeThirdOrderLHS_apply, hi2]
    ring
  have hA_c2 : ContDiffOn ℝ 2 A (Ioi 0) := by
    have h1 : ContDiffOn ℝ 3 (deriv Φ) (Ioi 0) := hΦ4.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hΦ2_c2 : ContDiffOn ℝ 2 (deriv (deriv Φ)) (Ioi 0) :=
      h1.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hΦ1_c2 : ContDiffOn ℝ 2 (deriv Φ) (Ioi 0) := hΦ3.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hA_eq : EqOn A (fun x ↦ (1 / 2 : ℝ) * σ ^ 2 * x ^ 2 * deriv (deriv Φ) x +
        (a * x + c) * deriv Φ x - α * Φ x) (Ioi 0) :=
      fun x _ ↦ by dsimp only [A]; rw [affineDiffOp_apply]
    exact ((((contDiffOn_const.mul (contDiffOn_id.pow 2)).mul hΦ2_c2).add
      (((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).mul hΦ1_c2)).sub
      (contDiffOn_const.mul hΦ)).congr hA_eq
  have hJM_eq_J : EqOn JM J (Ioi 0) := fun _ hx ↦
    scalarJumpIntegral_mixedExpMeasure_eq hp₁ hp₂ hμ₁ hμ₂ hx hcont hbdd
  have hdm_split : diffOpMinus μ₂ S =ᶠ[𝓝 u]
      fun x ↦ diffOpMinus μ₂ A x + diffOpMinus μ₂ JM x := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
    obtain ⟨hdA, _⟩ := diff_and_diff_deriv_of_contDiffOn_two hA_c2 hx
    obtain ⟨hdJ, _⟩ := diff_and_diff_deriv_of_contDiffOn_two (hJ_c3.of_le (by norm_num)) hx
    have hJM_loc : JM =ᶠ[𝓝 x] J :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun _ hy ↦ hJM_eq_J hy
    have hdJM : HasDerivAt JM (deriv J x) x := hJM_loc.hasDerivAt_iff.mpr hdJ.hasDerivAt
    have hS_def : S = fun y ↦ A y + JM y := by ext y; simp [S, A, JM, scalarIDELHS_def]
    rw [hS_def, diffOpMinus_apply, ((hdA.hasDerivAt).fun_add hdJM).deriv,
      diffOpMinus_apply, diffOpMinus_apply, hJM_loc.deriv_eq]; ring
  have hdmA_diff : DifferentiableAt ℝ (diffOpMinus μ₂ A) u := by
    obtain ⟨hd0, hd1⟩ := diff_and_diff_deriv_of_contDiffOn_two hA_c2 hu
    rw [diffOpMinus_def]; exact hd1.fun_sub (hd0.const_mul μ₂)
  have hdmJM_diff : DifferentiableAt ℝ (diffOpMinus μ₂ JM) u := by
    have hloc : diffOpMinus μ₂ JM =ᶠ[𝓝 u] diffOpMinus μ₂ J := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
      have hJM_loc : JM =ᶠ[𝓝 x] J :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun _ hy ↦ hJM_eq_J hy
      rw [diffOpMinus_apply, diffOpMinus_apply, hJM_loc.deriv_eq, hJM_eq_J hx]
    obtain ⟨hd0, hd1⟩ := diff_and_diff_deriv_of_contDiffOn_two (hJ_c3.of_le (by norm_num)) hu
    rw [hloc.differentiableAt_iff, diffOpMinus_def]
    exact hd1.fun_sub (hd0.const_mul μ₂)
  have hdp_split : diffOpPlus μ₁ (diffOpMinus μ₂ S) u =
      diffOpPlus μ₁ (diffOpMinus μ₂ A) u + diffOpPlus μ₁ (diffOpMinus μ₂ JM) u := by
    rw [diffOpPlus_apply, hdm_split.deriv_eq, hdm_split.self_of_nhds,
      ((hdmA_diff.hasDerivAt).fun_add hdmJM_diff.hasDerivAt).deriv,
      diffOpPlus_apply, diffOpPlus_apply]; ring
  have hdpA_eval : diffOpPlus μ₁ (diffOpMinus μ₂ A) u =
      diffOpMinus μ₂ (fun x ↦ nonlifeThirdOrderLHS a c σ α μ₁ Φ x - α * μ₁ * Φ x) u := by
    rw [diffOpPlus_comp_diffOpMinus_eq hA_c2 hu]
    have hloc : diffOpPlus μ₁ A =ᶠ[𝓝 u]
        fun x ↦ nonlifeThirdOrderLHS a c σ α μ₁ Φ x - α * μ₁ * Φ x :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun x hx ↦ hA_plus x hx
    rw [diffOpMinus_apply, diffOpMinus_apply, hloc.deriv_eq, hA_plus u hu]
  have hd_Φ : HasDerivAt Φ (deriv Φ u) u :=
    ((hΦ.contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt (by norm_num)).hasDerivAt
  have hexpand : diffOpPlus μ₁ (diffOpMinus μ₂ S) u =
      mixedFourthOrderLHS a c σ α p₁ p₂ μ₁ μ₂ Φ u := by
    rw [hdp_split, hdpA_eval, diffOpMinus_apply,
      ((deriv_nonlifeThirdOrderLHS hΦ4 hu).fun_sub (hd_Φ.const_mul (α * μ₁))).deriv,
      diffOpPlus_diffOpMinus_mixedJump_eq hp₁ hp₂ hμ₁ hμ₂ hu (hΦ.of_le (by norm_num)) hbdd,
      nonlifeThirdOrderLHS_apply, diffOpMinus_apply, diffOpPlus_apply, mixedFourthOrderLHS_apply]
    ring
  rw [← hexpand, hzero_op]

/-- Specialization of `mixedFourthOrderLHS` to normalized probability weights `p₁ + p₂ = 1`: the
zeroth-order `Φ(u)` term cancels identically, leaving a fourth-order ODE in `(Φ', Φ'', Φ''', Φ'''')`
alone. -/
theorem mixedFourthOrderLHS_of_sum_eq_one {a c σ α p₁ p₂ μ₁ μ₂ : ℝ} (hp : p₁ + p₂ = 1)
    (Φ : ℝ → ℝ) (u : ℝ) :
    mixedFourthOrderLHS a c σ α p₁ p₂ μ₁ μ₂ Φ u =
      (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * iteratedDeriv 4 Φ u +
        ((1 / 2 : ℝ) * σ ^ 2 * (μ₁ - μ₂) * u ^ 2 + (a + 2 * σ ^ 2) * u + c) *
          iteratedDeriv 3 Φ u +
        (-(1 / 2 : ℝ) * σ ^ 2 * μ₁ * μ₂ * u ^ 2 + (μ₁ - μ₂) * ((a + σ ^ 2) * u + c) +
            σ ^ 2 + 2 * a - α) * iteratedDeriv 2 Φ u +
        ((μ₁ - μ₂) * (a - α) - μ₁ * μ₂ * (a * u + c) + α * (p₁ * μ₁ - p₂ * μ₂)) * deriv Φ u := by
  rw [mixedFourthOrderLHS_apply, show 1 - p₁ - p₂ = 1 - (p₁ + p₂) by ring, hp]; ring

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete evaluation of the mixed differential annihilator `D_+(2) ∘ D_-(1)` on the strictly
increasing survival-type profile `Φ(u) = 1 - e^{-u}` under the mixed exponential jump distribution
`(1/2) F_down(2) + (1/2) F_up(1)`. Both nonlocal jump integrals are annihilated simultaneously,
leaving the explicit non-zero value `(5/2) e^{-u} - 2`. -/
theorem mixed_annihilator_witness_one_sub_exp {u : ℝ} (hu : 0 < u) :
    let Φ : ℝ → ℝ := fun x ↦ 1 - Real.exp (-x)
    0 < Φ u ∧ Φ u < 1 ∧ 0 < deriv Φ u ∧
      IsProbabilityMeasure (mixedExpMeasure (1 / 2) (1 / 2) 2 1) ∧
      diffOpPlus 2 (diffOpMinus 1
        (scalarJumpIntegral 1 Φ (mixedExpMeasure (1 / 2) (1 / 2) 2 1))) u =
        (5 / 2 : ℝ) * Real.exp (-u) - 2 := by
  intro Φ
  have hexp_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hΦ_deriv : ∀ x : ℝ, HasDerivAt Φ (Real.exp (-x)) x := fun x ↦ by
    have h := (hasDerivAt_const x (1 : ℝ)).fun_sub (((hasDerivAt_id' x).fun_neg).exp)
    have hval : 0 - Real.exp (-x) * -1 = Real.exp (-x) := by ring
    exact hval ▸ h
  have hΦ_smooth : ContDiffOn ℝ 1 Φ (Ioi 0) :=
    (contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)).contDiffOn
  have hΦ_bdd : ∀ x ∈ Ioi (0 : ℝ), |Φ x| ≤ 1 := fun x hx ↦ by
    have hlt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
    have hgt : 0 < Real.exp (-x) := Real.exp_pos (-x)
    rw [abs_le]; constructor <;> dsimp only [Φ] <;> linarith
  refine ⟨by dsimp only [Φ]; linarith, by dsimp only [Φ]; linarith, ?_,
    isProbabilityMeasure_mixedExpMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), ?_⟩
  · rw [(hΦ_deriv u).deriv]; exact hexp_pos
  · rw [diffOpPlus_diffOpMinus_mixedJump_eq (M := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hu hΦ_smooth hΦ_bdd,
      diffOpMinus_apply, diffOpPlus_apply, (hΦ_deriv u).deriv]
    dsimp only [Φ]; ring

private lemma scalarIDELHS_const_one_expMeasure_one {u : ℝ} (hu : 0 < u) :
    scalarIDELHS 1 1 1 1 (expMeasure 1) (fun _ ↦ (1 : ℝ)) u = 0 := by
  rw [scalarIDELHS_apply, scalarJumpIntegral_expMeasure_eq (by norm_num) hu,
    expUpwardJumpInt_apply]
  have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by ext x; exact deriv_const x (1 : ℝ)
  have hd2 : deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) u = 0 := by rw [hd1]; exact deriv_const u (0 : ℝ)
  have hint : ∫ y in Ioi u, (1 : ℝ) * Real.exp (-1 * y) = Real.exp (-u) := by
    have hanti : ∀ y ∈ Ici u, HasDerivAt (fun x ↦ -Real.exp (-x)) (1 * Real.exp (-1 * y)) y :=
      fun y _ ↦ by
        have h := (((hasDerivAt_id' y).fun_neg).exp).fun_neg
        have hval : -(Real.exp (-y) * -1) = 1 * Real.exp (-1 * y) := by rw [neg_one_mul]; ring
        exact hval ▸ h
    have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-x)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hanti (fun y _ ↦ by positivity) htend]; ring
  rw [hd2, hd1, hint]
  have hexp : Real.exp (1 * u) * Real.exp (-u) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  linarith

/-- Concrete non-vacuity witness for `orderReduction_annuity` and `orderReduction_mixed` (`p₁ = 0`,
`p₂ = 1`): for `σ = 1`, `a = 1`, `c = 1`, `α = 1`, `μ = 1`, the survival probability `Φ ≡ 1`
(corresponding to non-negative capital drift and upward-only exponential jumps where ruin cannot
occur) satisfies all hypotheses of both order-reduction theorems jointly on `(0, ∞)`. -/
theorem exists_annuity_and_mixed_orderReduction_witness :
    ∃ (a c σ α μ₁ μ₂ : ℝ) (Φ : ℝ → ℝ),
      0 < σ ∧ 0 < α ∧ 0 < μ₁ ∧ 0 < μ₂ ∧
      IsProbabilityMeasure (expMeasure μ₂) ∧
      IsProbabilityMeasure (mixedExpMeasure 0 1 μ₁ μ₂) ∧
      ContDiffOn ℝ 4 Φ (Ioi 0) ∧
      (∀ u ∈ Ioi (0 : ℝ), Φ u = 1) ∧
      (∀ u ∈ Ioi (0 : ℝ), scalarIDELHS a c σ α (expMeasure μ₂) Φ u = 0) ∧
      (∀ u ∈ Ioi (0 : ℝ), annuityThirdOrderLHS a c σ α μ₂ Φ u = 0) ∧
      (∀ u ∈ Ioi (0 : ℝ), scalarIDELHS a c σ α (mixedExpMeasure 0 1 μ₁ μ₂) Φ u = 0) ∧
      (∀ u ∈ Ioi (0 : ℝ), mixedFourthOrderLHS a c σ α 0 1 μ₁ μ₂ Φ u = 0) := by
  have hIDE_up : ∀ u ∈ Ioi (0 : ℝ),
      scalarIDELHS 1 1 1 1 (expMeasure 1) (fun _ ↦ (1 : ℝ)) u = 0 :=
    fun _ hu ↦ scalarIDELHS_const_one_expMeasure_one hu
  have hIDE_mix : ∀ u ∈ Ioi (0 : ℝ),
      scalarIDELHS 1 1 1 1 (mixedExpMeasure 0 1 2 1) (fun _ ↦ (1 : ℝ)) u = 0 := fun u hu ↦ by
    have h := scalarIDELHS_const_one_expMeasure_one hu
    rw [scalarIDELHS_apply, scalarJumpIntegral_expMeasure_eq (by norm_num) hu] at h
    rw [scalarIDELHS_apply,
      scalarJumpIntegral_mixedExpMeasure_eq (M := 1) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hu continuousOn_const (fun _ _ ↦ by norm_num)]
    linarith
  refine ⟨1, 1, 1, 1, 2, 1, fun _ ↦ 1, by norm_num, by norm_num, by norm_num, by norm_num,
    isProbabilityMeasure_expMeasure (by norm_num),
    isProbabilityMeasure_mixedExpMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    contDiffOn_const, fun _ _ ↦ rfl, hIDE_up,
    (orderReduction_annuity (M := 1) (by norm_num) (by norm_num) contDiffOn_const
      (fun _ _ ↦ by norm_num) hIDE_up).2,
    hIDE_mix,
    (orderReduction_mixed (M := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) contDiffOn_const (fun _ _ ↦ by norm_num) hIDE_mix).2⟩

end Papers.arxiv_2608_06565
