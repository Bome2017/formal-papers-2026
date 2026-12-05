module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Xinze Li, Yize Jiang, Luan
   Yang, Minkai Xu, Junhong Liu, "Lyapunov Guidance: A Unified Framework for Stabilizing
   Generative Flows", arXiv:2607.14272 (v1), https://arxiv.org/abs/2607.14272. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2607_14272.FlowMatching

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional Flow Matching Objective Equivalence and 2D Witness (`arXiv:2607.14272v1`)

Formalization of the Flow Matching (FM) and Conditional Flow Matching (CFM) training objectives,
their exact variance-decomposition identity, coincidence of their minimizers, and a concrete
non-degenerate 2D latent conditional flow witness in Section III-A (*Flow Matching*) of Jingdong
Zhang, Xinze Li, Yize Jiang, Luan Yang, Minkai Xu, and Junhong Liu, *Lyapunov Guidance: A Unified
Framework for Stabilizing Generative Flows* (`arXiv:2607.14272v1`).

## Main declarations

- **Flow Matching (FM) and Conditional Flow Matching (CFM) objectives**:
  - `flowMatchingLoss`, `flowMatchingLoss_def`, `flowMatchingLoss_nonneg`, `condFlowMatchingLoss`,
    `condFlowMatchingLoss_def`, `condFlowMatchingLoss_nonneg`,
    `condFlowMatchingLoss_eq_flowMatchingLoss_add`, `condFlowMatchingLoss_sub_eq`,
    `isMinOn_condFlowMatchingLoss_iff`: exact decomposition of the CFM objective into the
    population FM objective plus a constant independent of the candidate velocity field, and
    coincidence of their minimizers.
- **Concrete non-degenerate 2D witness**:
  - `witnessVelocity`, `flowMap_witnessVelocity`, `witnessPrior2D`,
    `isContinuityEquation_witness2D`, `witnessLatentPrior`, `witnessCondVelocity`,
    `witnessKernel2D`, `witnessCondDensity`, `integral_fderiv_witnessCond_eq_zero`,
    `integral_fderiv_witnessMarginal_eq_zero`, `condFlowMatchingLoss_witness_eq_add`,
    `isMinOn_condFlowMatchingLoss_witness_iff`: explicit 2D flow and latent conditional flow model
    on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `main.tex` (`arXiv:2607.14272v1`), Section III-A (*Flow Matching*,
  lines 238–247).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14272

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Flow Matching and Conditional Flow Matching Objectives -/

section Objectives

/-- Population Flow Matching (FM) objective
`\int_{t_0}^{t_1} \int \|\hat{u}_t(x) - u_t(x)\|^2 p_t(x)\,dx\,dt`. -/
@[expose]
def flowMatchingLoss {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (uHat u : ℝ → E → E) (p : ℝ → E → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, ∫ x, ‖uHat t x - u t x‖ ^ 2 * p t x ∂volume

/-- Definitional unfolding of `flowMatchingLoss`. -/
theorem flowMatchingLoss_def {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (uHat u : ℝ → E → E) (p : ℝ → E → ℝ) (t₀ t₁ : ℝ) :
    flowMatchingLoss uHat u p t₀ t₁ =
      ∫ t in t₀..t₁, ∫ x, ‖uHat t x - u t x‖ ^ 2 * p t x ∂volume :=
  rfl

/-- Conditional Flow Matching (CFM) objective
`\int_{t_0}^{t_1} \int \int \|\hat{u}_t(x) - u_{t \mid z}(x)\|^2 p_t(x \mid z)\,dp(z)\,dx\,dt`. -/
@[expose]
def condFlowMatchingLoss {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [MeasureSpace E] (uHat : ℝ → E → E) (uCond : ℝ → Z → E → E)
    (pCond : ℝ → Z → E → ℝ) (pz : Measure Z) (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, ∫ x, ∫ z, ‖uHat t x - uCond t z x‖ ^ 2 * pCond t z x ∂pz ∂volume

/-- Definitional unfolding of `condFlowMatchingLoss`. -/
theorem condFlowMatchingLoss_def {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [MeasureSpace E] (uHat : ℝ → E → E) (uCond : ℝ → Z → E → E)
    (pCond : ℝ → Z → E → ℝ) (pz : Measure Z) (t₀ t₁ : ℝ) :
    condFlowMatchingLoss uHat uCond pCond pz t₀ t₁ =
      ∫ t in t₀..t₁, ∫ x, ∫ z, ‖uHat t x - uCond t z x‖ ^ 2 * pCond t z x ∂pz ∂volume :=
  rfl

@[simp]
theorem flowMatchingLoss_self {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (u : ℝ → E → E) (p : ℝ → E → ℝ) (t₀ t₁ : ℝ) :
    flowMatchingLoss u u p t₀ t₁ = 0 := by
  simp [flowMatchingLoss]

@[simp]
theorem flowMatchingLoss_same_time {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (uHat u : ℝ → E → E) (p : ℝ → E → ℝ) (t₀ : ℝ) :
    flowMatchingLoss uHat u p t₀ t₀ = 0 := by
  simp [flowMatchingLoss]

@[simp]
theorem condFlowMatchingLoss_same_time {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [MeasureSpace E] (uHat : ℝ → E → E) (uCond : ℝ → Z → E → E)
    (pCond : ℝ → Z → E → ℝ) (pz : Measure Z) (t₀ : ℝ) :
    condFlowMatchingLoss uHat uCond pCond pz t₀ t₀ = 0 := by
  simp [condFlowMatchingLoss]

@[simp]
theorem condFlowMatchingLoss_zero_measure {Z E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [MeasureSpace E] (uHat : ℝ → E → E) (uCond : ℝ → Z → E → E)
    (pCond : ℝ → Z → E → ℝ) (t₀ t₁ : ℝ) :
    condFlowMatchingLoss uHat uCond pCond (0 : Measure Z) t₀ t₁ = 0 := by
  simp [condFlowMatchingLoss]

/-- Nonnegativity of `flowMatchingLoss` when `t₀ ≤ t₁` and `p ≥ 0`. -/
theorem flowMatchingLoss_nonneg {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (uHat u : ℝ → E → E) (p : ℝ → E → ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hp : ∀ t x, 0 ≤ p t x) :
    0 ≤ flowMatchingLoss uHat u p t₀ t₁ := by
  rw [flowMatchingLoss_def]
  exact intervalIntegral.integral_nonneg ht fun t _ ↦
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hp t x)

/-- Nonnegativity of `condFlowMatchingLoss` when `t₀ ≤ t₁` and `pCond ≥ 0`. -/
theorem condFlowMatchingLoss_nonneg {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [MeasureSpace E] (uHat : ℝ → E → E) (uCond : ℝ → Z → E → E) (pCond : ℝ → Z → E → ℝ)
    (pz : Measure Z) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hp : ∀ t z x, 0 ≤ pCond t z x) :
    0 ≤ condFlowMatchingLoss uHat uCond pCond pz t₀ t₁ := by
  rw [condFlowMatchingLoss_def]
  exact intervalIntegral.integral_nonneg ht fun t _ ↦
    integral_nonneg fun x ↦ integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hp t z x)

private lemma integral_condFlowMatching_integrand_eq {Z E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (pz : Measure Z)
    (pCond : ℝ → Z → E → ℝ) (uCond : ℝ → Z → E → E) (uHat : ℝ → E → E) (t : ℝ) (x : E)
    (hp_nonneg : ∀ z, 0 ≤ pCond t z x) (hp_int : Integrable (fun z ↦ pCond t z x) pz)
    (hpu_int : Integrable (fun z ↦ pCond t z x • uCond t z x) pz)
    (hpu2_int : Integrable (fun z ↦ ‖uCond t z x‖ ^ 2 * pCond t z x) pz) :
    (∫ z, ‖uHat t x - uCond t z x‖ ^ 2 * pCond t z x ∂pz) =
      ‖uHat t x - marginalVelocity pz pCond uCond t x‖ ^ 2 * marginalDensity pz pCond t x +
        ((∫ z, ‖(0 : E) - uCond t z x‖ ^ 2 * pCond t z x ∂pz) -
          ‖(0 : E) - marginalVelocity pz pCond uCond t x‖ ^ 2 * marginalDensity pz pCond t x) := by
  have hexpand (v : E) :
      (∫ z, ‖v - uCond t z x‖ ^ 2 * pCond t z x ∂pz) =
        ‖v‖ ^ 2 * marginalDensity pz pCond t x -
          2 * ⟪v, marginalDensity pz pCond t x • marginalVelocity pz pCond uCond t x⟫_ℝ +
          ∫ z, ‖uCond t z x‖ ^ 2 * pCond t z x ∂pz := by
    have hpt (z : Z) :
        ‖v - uCond t z x‖ ^ 2 * pCond t z x =
          ‖v‖ ^ 2 * pCond t z x - 2 * ⟪v, pCond t z x • uCond t z x⟫_ℝ +
            ‖uCond t z x‖ ^ 2 * pCond t z x := by
      rw [norm_sub_sq_real, inner_smul_right]
      ring
    have hi₁ : Integrable (fun z ↦ ‖v‖ ^ 2 * pCond t z x) pz := hp_int.const_mul _
    have hi₂ : Integrable (fun z ↦ 2 * ⟪v, pCond t z x • uCond t z x⟫_ℝ) pz :=
      ((innerSL ℝ v).integrable_comp hpu_int).const_mul 2
    have hinner : ∫ z, ⟪v, pCond t z x • uCond t z x⟫_ℝ ∂pz =
        ⟪v, ∫ z, pCond t z x • uCond t z x ∂pz⟫_ℝ := (innerSL ℝ v).integral_comp_comm hpu_int
    calc ∫ z, ‖v - uCond t z x‖ ^ 2 * pCond t z x ∂pz
        = ∫ z, (‖v‖ ^ 2 * pCond t z x - 2 * ⟪v, pCond t z x • uCond t z x⟫_ℝ) +
            ‖uCond t z x‖ ^ 2 * pCond t z x ∂pz := integral_congr_ae (.of_forall hpt)
      _ = (∫ z, ‖v‖ ^ 2 * pCond t z x - 2 * ⟪v, pCond t z x • uCond t z x⟫_ℝ ∂pz) +
            ∫ z, ‖uCond t z x‖ ^ 2 * pCond t z x ∂pz := integral_add (hi₁.sub hi₂) hpu2_int
      _ = (∫ z, ‖v‖ ^ 2 * pCond t z x ∂pz - ∫ z, 2 * ⟪v, pCond t z x • uCond t z x⟫_ℝ ∂pz) +
            ∫ z, ‖uCond t z x‖ ^ 2 * pCond t z x ∂pz := by rw [integral_sub hi₁ hi₂]
      _ = ‖v‖ ^ 2 * marginalDensity pz pCond t x -
            2 * ⟪v, marginalDensity pz pCond t x • marginalVelocity pz pCond uCond t x⟫_ℝ +
            ∫ z, ‖uCond t z x‖ ^ 2 * pCond t z x ∂pz := by
          rw [integral_const_mul, integral_const_mul, hinner,
            marginalDensity_smul_marginalVelocity pz pCond uCond t x hp_nonneg hp_int,
            marginalDensity_def]
  have hm (v : E) :
      ‖v - marginalVelocity pz pCond uCond t x‖ ^ 2 * marginalDensity pz pCond t x =
        ‖v‖ ^ 2 * marginalDensity pz pCond t x -
          2 * ⟪v, marginalDensity pz pCond t x • marginalVelocity pz pCond uCond t x⟫_ℝ +
          ‖marginalVelocity pz pCond uCond t x‖ ^ 2 * marginalDensity pz pCond t x := by
    rw [norm_sub_sq_real, inner_smul_right]
    ring
  rw [hexpand (uHat t x), hm (uHat t x)]
  simp only [zero_sub, norm_neg]
  ring

/-- **Conditional Flow Matching (CFM) objective equivalence**: the CFM objective equals the
population FM objective for the induced marginal density `marginalDensity pz pCond` and marginal
velocity `marginalVelocity pz pCond uCond`, up to an additive constant independent of `uHat`. -/
theorem condFlowMatchingLoss_eq_flowMatchingLoss_add {Z E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasureSpace E]
    (uHat : ℝ → E → E) (uCond : ℝ → Z → E → E) (pCond : ℝ → Z → E → ℝ)
    (pz : Measure Z) (t₀ t₁ : ℝ) (hp_nonneg : ∀ t z x, 0 ≤ pCond t z x)
    (hp_int : ∀ t ∈ uIoc t₀ t₁, ∀ x, Integrable (fun z ↦ pCond t z x) pz)
    (hpu_int : ∀ t ∈ uIoc t₀ t₁, ∀ x, Integrable (fun z ↦ pCond t z x • uCond t z x) pz)
    (hpu2_int : ∀ t ∈ uIoc t₀ t₁, ∀ x, Integrable (fun z ↦ ‖uCond t z x‖ ^ 2 * pCond t z x) pz)
    (hx_g : ∀ t ∈ uIoc t₀ t₁, Integrable (fun x ↦
      ‖uHat t x - marginalVelocity pz pCond uCond t x‖ ^ 2 * marginalDensity pz pCond t x) volume)
    (hx_f0 : ∀ t ∈ uIoc t₀ t₁, Integrable (fun x ↦
      ∫ z, ‖(0 : E) - uCond t z x‖ ^ 2 * pCond t z x ∂pz) volume)
    (hx_g0 : ∀ t ∈ uIoc t₀ t₁, Integrable (fun x ↦
      ‖(0 : E) - marginalVelocity pz pCond uCond t x‖ ^ 2 * marginalDensity pz pCond t x) volume)
    (ht_g : IntervalIntegrable (fun t ↦ ∫ x,
      ‖uHat t x - marginalVelocity pz pCond uCond t x‖ ^ 2 *
        marginalDensity pz pCond t x ∂volume) volume t₀ t₁)
    (ht_f0 : IntervalIntegrable (fun t ↦ ∫ x,
      ∫ z, ‖(0 : E) - uCond t z x‖ ^ 2 * pCond t z x ∂pz ∂volume) volume t₀ t₁)
    (ht_g0 : IntervalIntegrable (fun t ↦ ∫ x,
      ‖(0 : E) - marginalVelocity pz pCond uCond t x‖ ^ 2 *
        marginalDensity pz pCond t x ∂volume) volume t₀ t₁) :
    condFlowMatchingLoss uHat uCond pCond pz t₀ t₁ =
      flowMatchingLoss uHat (marginalVelocity pz pCond uCond) (marginalDensity pz pCond) t₀ t₁ +
        (condFlowMatchingLoss (fun _ _ ↦ 0) uCond pCond pz t₀ t₁ -
          flowMatchingLoss (fun _ _ ↦ 0) (marginalVelocity pz pCond uCond)
            (marginalDensity pz pCond) t₀ t₁) := by
  have hslice : ∀ᵐ t ∂volume, t ∈ uIoc t₀ t₁ →
      (∫ x, ∫ z, ‖uHat t x - uCond t z x‖ ^ 2 * pCond t z x ∂pz ∂volume) =
        (∫ x, ‖uHat t x - marginalVelocity pz pCond uCond t x‖ ^ 2 *
          marginalDensity pz pCond t x ∂volume) +
          ((∫ x, ∫ z, ‖(0 : E) - uCond t z x‖ ^ 2 * pCond t z x ∂pz ∂volume) -
            (∫ x, ‖(0 : E) - marginalVelocity pz pCond uCond t x‖ ^ 2 *
              marginalDensity pz pCond t x ∂volume)) :=
    ae_of_all _ fun t ht ↦ by
      calc ∫ x, ∫ z, ‖uHat t x - uCond t z x‖ ^ 2 * pCond t z x ∂pz ∂volume
          = ∫ x, ‖uHat t x - marginalVelocity pz pCond uCond t x‖ ^ 2 *
              marginalDensity pz pCond t x +
              ((∫ z, ‖(0 : E) - uCond t z x‖ ^ 2 * pCond t z x ∂pz) -
                ‖(0 : E) - marginalVelocity pz pCond uCond t x‖ ^ 2 *
                  marginalDensity pz pCond t x) ∂volume :=
            integral_congr_ae (.of_forall fun x ↦ integral_condFlowMatching_integrand_eq pz pCond
              uCond uHat t x (hp_nonneg t · x) (hp_int t ht x) (hpu_int t ht x) (hpu2_int t ht x))
        _ = (∫ x, ‖uHat t x - marginalVelocity pz pCond uCond t x‖ ^ 2 *
              marginalDensity pz pCond t x ∂volume) +
              ∫ x, (∫ z, ‖(0 : E) - uCond t z x‖ ^ 2 * pCond t z x ∂pz) -
                ‖(0 : E) - marginalVelocity pz pCond uCond t x‖ ^ 2 *
                  marginalDensity pz pCond t x ∂volume :=
            integral_add (hx_g t ht) ((hx_f0 t ht).sub (hx_g0 t ht))
        _ = _ := by rw [integral_sub (hx_f0 t ht) (hx_g0 t ht)]
  rw [condFlowMatchingLoss_def, flowMatchingLoss_def, condFlowMatchingLoss_def,
    flowMatchingLoss_def, intervalIntegral.integral_congr_ae hslice,
    intervalIntegral.integral_add ht_g (ht_f0.sub ht_g0),
    intervalIntegral.integral_sub ht_f0 ht_g0]

/-- Difference of CFM objectives for two candidate velocity fields equals the difference of their
population FM objectives. -/
theorem condFlowMatchingLoss_sub_eq {Z E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasureSpace E]
    (uHat₁ uHat₂ : ℝ → E → E) (uCond : ℝ → Z → E → E) (pCond : ℝ → Z → E → ℝ)
    (pz : Measure Z) (t₀ t₁ : ℝ) (hp_nonneg : ∀ t z x, 0 ≤ pCond t z x)
    (hp_int : ∀ t ∈ uIoc t₀ t₁, ∀ x, Integrable (fun z ↦ pCond t z x) pz)
    (hpu_int : ∀ t ∈ uIoc t₀ t₁, ∀ x, Integrable (fun z ↦ pCond t z x • uCond t z x) pz)
    (hpu2_int : ∀ t ∈ uIoc t₀ t₁, ∀ x, Integrable (fun z ↦ ‖uCond t z x‖ ^ 2 * pCond t z x) pz)
    (hx_g₁ : ∀ t ∈ uIoc t₀ t₁, Integrable (fun x ↦
      ‖uHat₁ t x - marginalVelocity pz pCond uCond t x‖ ^ 2 * marginalDensity pz pCond t x) volume)
    (hx_g₂ : ∀ t ∈ uIoc t₀ t₁, Integrable (fun x ↦
      ‖uHat₂ t x - marginalVelocity pz pCond uCond t x‖ ^ 2 * marginalDensity pz pCond t x) volume)
    (hx_f0 : ∀ t ∈ uIoc t₀ t₁, Integrable (fun x ↦
      ∫ z, ‖(0 : E) - uCond t z x‖ ^ 2 * pCond t z x ∂pz) volume)
    (hx_g0 : ∀ t ∈ uIoc t₀ t₁, Integrable (fun x ↦
      ‖(0 : E) - marginalVelocity pz pCond uCond t x‖ ^ 2 * marginalDensity pz pCond t x) volume)
    (ht_g₁ : IntervalIntegrable (fun t ↦ ∫ x,
      ‖uHat₁ t x - marginalVelocity pz pCond uCond t x‖ ^ 2 *
        marginalDensity pz pCond t x ∂volume) volume t₀ t₁)
    (ht_g₂ : IntervalIntegrable (fun t ↦ ∫ x,
      ‖uHat₂ t x - marginalVelocity pz pCond uCond t x‖ ^ 2 *
        marginalDensity pz pCond t x ∂volume) volume t₀ t₁)
    (ht_f0 : IntervalIntegrable (fun t ↦ ∫ x,
      ∫ z, ‖(0 : E) - uCond t z x‖ ^ 2 * pCond t z x ∂pz ∂volume) volume t₀ t₁)
    (ht_g0 : IntervalIntegrable (fun t ↦ ∫ x,
      ‖(0 : E) - marginalVelocity pz pCond uCond t x‖ ^ 2 *
        marginalDensity pz pCond t x ∂volume) volume t₀ t₁) :
    condFlowMatchingLoss uHat₁ uCond pCond pz t₀ t₁ -
      condFlowMatchingLoss uHat₂ uCond pCond pz t₀ t₁ =
      flowMatchingLoss uHat₁ (marginalVelocity pz pCond uCond) (marginalDensity pz pCond) t₀ t₁ -
        flowMatchingLoss uHat₂ (marginalVelocity pz pCond uCond)
          (marginalDensity pz pCond) t₀ t₁ := by
  rw [condFlowMatchingLoss_eq_flowMatchingLoss_add uHat₁ uCond pCond pz t₀ t₁
      hp_nonneg hp_int hpu_int hpu2_int hx_g₁ hx_f0 hx_g0 ht_g₁ ht_f0 ht_g0,
    condFlowMatchingLoss_eq_flowMatchingLoss_add uHat₂ uCond pCond pz t₀ t₁
      hp_nonneg hp_int hpu_int hpu2_int hx_g₂ hx_f0 hx_g0 ht_g₂ ht_f0 ht_g0]
  ring

/-- Coincidence of minimizers: on any admissible class `S` of candidate velocity fields, `uHat₀`
minimizes the CFM objective if and only if it minimizes the population FM objective. -/
theorem isMinOn_condFlowMatchingLoss_iff {Z E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasureSpace E]
    (S : Set (ℝ → E → E)) (uHat₀ : ℝ → E → E) (uCond : ℝ → Z → E → E)
    (pCond : ℝ → Z → E → ℝ) (pz : Measure Z) (t₀ t₁ : ℝ)
    (hp_nonneg : ∀ t z x, 0 ≤ pCond t z x)
    (hp_int : ∀ t ∈ uIoc t₀ t₁, ∀ x, Integrable (fun z ↦ pCond t z x) pz)
    (hpu_int : ∀ t ∈ uIoc t₀ t₁, ∀ x, Integrable (fun z ↦ pCond t z x • uCond t z x) pz)
    (hpu2_int : ∀ t ∈ uIoc t₀ t₁, ∀ x, Integrable (fun z ↦ ‖uCond t z x‖ ^ 2 * pCond t z x) pz)
    (hx_g : ∀ uHat ∈ insert uHat₀ S, ∀ t ∈ uIoc t₀ t₁, Integrable (fun x ↦
      ‖uHat t x - marginalVelocity pz pCond uCond t x‖ ^ 2 * marginalDensity pz pCond t x) volume)
    (hx_f0 : ∀ t ∈ uIoc t₀ t₁, Integrable (fun x ↦
      ∫ z, ‖(0 : E) - uCond t z x‖ ^ 2 * pCond t z x ∂pz) volume)
    (hx_g0 : ∀ t ∈ uIoc t₀ t₁, Integrable (fun x ↦
      ‖(0 : E) - marginalVelocity pz pCond uCond t x‖ ^ 2 * marginalDensity pz pCond t x) volume)
    (ht_g : ∀ uHat ∈ insert uHat₀ S, IntervalIntegrable (fun t ↦ ∫ x,
      ‖uHat t x - marginalVelocity pz pCond uCond t x‖ ^ 2 *
        marginalDensity pz pCond t x ∂volume) volume t₀ t₁)
    (ht_f0 : IntervalIntegrable (fun t ↦ ∫ x,
      ∫ z, ‖(0 : E) - uCond t z x‖ ^ 2 * pCond t z x ∂pz ∂volume) volume t₀ t₁)
    (ht_g0 : IntervalIntegrable (fun t ↦ ∫ x,
      ‖(0 : E) - marginalVelocity pz pCond uCond t x‖ ^ 2 *
        marginalDensity pz pCond t x ∂volume) volume t₀ t₁) :
    IsMinOn (fun uHat ↦ condFlowMatchingLoss uHat uCond pCond pz t₀ t₁) S uHat₀ ↔
      IsMinOn (fun uHat ↦
        flowMatchingLoss uHat (marginalVelocity pz pCond uCond) (marginalDensity pz pCond) t₀ t₁)
        S uHat₀ := by
  have heq (uHat : ℝ → E → E) (hu : uHat ∈ insert uHat₀ S) :=
    condFlowMatchingLoss_eq_flowMatchingLoss_add uHat uCond pCond pz t₀ t₁
      hp_nonneg hp_int hpu_int hpu2_int (hx_g uHat hu) hx_f0 hx_g0 (ht_g uHat hu) ht_f0 ht_g0
  constructor
  · intro h uHat hu
    have hle : condFlowMatchingLoss uHat₀ uCond pCond pz t₀ t₁ ≤
        condFlowMatchingLoss uHat uCond pCond pz t₀ t₁ := h hu
    rw [heq uHat₀ (mem_insert uHat₀ S), heq uHat (mem_insert_of_mem uHat₀ hu)] at hle
    exact le_of_add_le_add_right hle
  · intro h uHat hu
    have hle : flowMatchingLoss uHat₀ (marginalVelocity pz pCond uCond)
        (marginalDensity pz pCond) t₀ t₁ ≤
        flowMatchingLoss uHat (marginalVelocity pz pCond uCond)
          (marginalDensity pz pCond) t₀ t₁ := h hu
    have hle' := add_le_add_left hle
      (condFlowMatchingLoss (fun _ _ ↦ 0) uCond pCond pz t₀ t₁ -
        flowMatchingLoss (fun _ _ ↦ 0) (marginalVelocity pz pCond uCond)
          (marginalDensity pz pCond) t₀ t₁)
    change condFlowMatchingLoss uHat₀ uCond pCond pz t₀ t₁ ≤
      condFlowMatchingLoss uHat uCond pCond pz t₀ t₁
    rw [heq uHat₀ (mem_insert uHat₀ S), heq uHat (mem_insert_of_mem uHat₀ hu)]
    exact hle'

end Objectives

/-! ### 2. Concrete Non-Degenerate 2D Witness -/

section Witness2D

/-- Explicit time-dependent radial velocity field `u_t(x) = \cos(t) \, x` on `ℝ²`. -/
@[expose]
def witnessVelocity (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (Real.cos t) • x

/-- Joint continuity of `witnessVelocity`. -/
theorem continuous_witnessVelocity : Continuous (uncurry witnessVelocity) :=
  (Real.continuous_cos.comp continuous_fst).smul continuous_snd

/-- Uniform `1`-Lipschitz continuity of `witnessVelocity` in space. -/
theorem lipschitzWith_witnessVelocity (t : ℝ) : LipschitzWith 1 (witnessVelocity t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, witnessVelocity, witnessVelocity, ← smul_sub, norm_smul,
    Real.norm_eq_abs, NNReal.coe_one, one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one t)

/-- Uniform bound at `0` for `witnessVelocity`. -/
theorem bound_witnessVelocity : ∃ M, ∀ t, ‖witnessVelocity t 0‖ ≤ M :=
  ⟨0, fun t ↦ by simp [witnessVelocity]⟩

/-- Closed-form trajectory `\phi_t(x) = \exp(\sin t) \, x` of `witnessVelocity`. -/
theorem flowMap_witnessVelocity (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    flowMap witnessVelocity continuous_witnessVelocity lipschitzWith_witnessVelocity
      bound_witnessVelocity t x = (Real.exp (Real.sin t)) • x := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (Real.exp (Real.sin s)) • x
  have hγ (s : ℝ) : HasDerivAt γ (witnessVelocity s (γ s)) s :=
    ((Real.hasDerivAt_sin s).exp.smul_const x).congr_deriv (by
      rw [witnessVelocity, mul_comm, smul_smul])
  simpa [γ, flowMap_def] using (ODE.eq_nonautonomousFlow witnessVelocity continuous_witnessVelocity
    lipschitzWith_witnessVelocity bound_witnessVelocity hγ 0 t).symm

/-- Non-degenerate 2D prior probability measure supported on the standard basis vectors of `ℝ²`. -/
@[expose]
def witnessPrior2D : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac !₂[1, 0] + (1 / 2 : ℝ≥0∞) • Measure.dirac !₂[0, 1]

/-- `witnessPrior2D` is a probability measure. -/
theorem isProbabilityMeasure_witnessPrior2D : IsProbabilityMeasure witnessPrior2D := by
  refine ⟨?_⟩
  simp only [witnessPrior2D, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.mem_univ, indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

/-- `witnessPrior2D` has finite first moment. -/
theorem hasFiniteMoment_witnessPrior2D : TauCeti.HasFiniteMoment 1 witnessPrior2D := by
  have : IsProbabilityMeasure witnessPrior2D := isProbabilityMeasure_witnessPrior2D
  let s : Finset (EuclideanSpace ℝ (Fin 2)) := {!₂[1, 0], !₂[0, 1]}
  refine TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : EuclideanSpace ℝ (Fin 2)) (s := s) ?_
  rw [ae_iff]
  simp [witnessPrior2D, add_apply, smul_apply, s]

/-- The pushforward path of `witnessPrior2D` along `witnessVelocity` solves
`TauCeti.IsContinuityEquation` on every interval `(a, b)`. -/
theorem isContinuityEquation_witness2D (a b : ℝ) :
    TauCeti.IsContinuityEquation
      (pushforwardPath witnessPrior2D witnessVelocity continuous_witnessVelocity
        lipschitzWith_witnessVelocity bound_witnessVelocity)
      witnessVelocity a b := by
  have : IsProbabilityMeasure witnessPrior2D := isProbabilityMeasure_witnessPrior2D
  exact isContinuityEquation_pushforwardPath witnessPrior2D hasFiniteMoment_witnessPrior2D
    witnessVelocity continuous_witnessVelocity lipschitzWith_witnessVelocity
    bound_witnessVelocity a b

/-- Symmetric two-point latent prior `p(z) = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1` on `Fin 2`.
-/
@[expose]
def witnessLatentPrior : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- `witnessLatentPrior` is a probability measure. -/
theorem isProbabilityMeasure_witnessLatentPrior : IsProbabilityMeasure witnessLatentPrior := by
  refine ⟨?_⟩
  simp only [witnessLatentPrior, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.mem_univ, indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

/-- Orthogonal 2D conditional velocity field `u_{t \mid z}(x)` indexed by `z : Fin 2`. -/
@[expose]
def witnessCondVelocity (_ : ℝ) (z : Fin 2) (_ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if z = 0 then !₂[1, 0] else !₂[0, 1]

/-- Compactly supported nonnegative Epanechnikov kernel `\max(1 - \|x\|^2, 0)` on `ℝ²`. -/
@[expose]
def witnessKernel2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (1 - ‖x‖ ^ 2) 0

/-- Translating conditional density `p_t(x \mid z) = \max(1 - \|x - t u_{t \mid z}\|^2, 0)` on
`ℝ²`. -/
@[expose]
def witnessCondDensity (t : ℝ) (z : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  witnessKernel2D (x - t • witnessCondVelocity t z x)

/-- Nonnegativity of `witnessCondDensity`. -/
theorem witnessCondDensity_nonneg (t : ℝ) (z : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ witnessCondDensity t z x :=
  le_max_right _ 0

private lemma continuous_witnessKernel2D : Continuous witnessKernel2D :=
  (continuous_const.sub (continuous_norm.pow 2)).max continuous_const

private lemma continuous_witnessCondDensity (z : Fin 2) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ witnessCondDensity p.1 z p.2 := by
  fin_cases z <;>
    exact continuous_witnessKernel2D.comp
      (continuous_snd.sub (continuous_fst.smul continuous_const))

private lemma witnessKernel2D_le_one (x : EuclideanSpace ℝ (Fin 2)) : witnessKernel2D x ≤ 1 :=
  max_le (by linarith [sq_nonneg ‖x‖]) zero_le_one

private lemma norm_witnessCondVelocity (t : ℝ) (z : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessCondVelocity t z x‖ = 1 := by
  rw [witnessCondVelocity]
  fin_cases z <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

private lemma witnessCondDensity_eq_zero_of_norm_gt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (z : Fin 2) {x : EuclideanSpace ℝ (Fin 2)} (hx : 2 < ‖x‖) :
    witnessCondDensity t z x = 0 := by
  rw [witnessCondDensity, witnessKernel2D, max_eq_right_iff, sub_nonpos]
  have hsub : 1 ≤ ‖x - t • witnessCondVelocity t z x‖ := by
    have htri := norm_sub_norm_le x (t • witnessCondVelocity t z x)
    rw [norm_smul, Real.norm_of_nonneg ht.1, norm_witnessCondVelocity, mul_one] at htri
    have ht2 : t ≤ 1 := ht.2
    linarith
  have hnn : 0 ≤ ‖x - t • witnessCondVelocity t z x‖ := norm_nonneg _
  nlinarith

private lemma integral_witnessLatentPrior {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (F : Fin 2 → G) :
    ∫ z, F z ∂witnessLatentPrior = (2⁻¹ : ℝ) • F 0 + (2⁻¹ : ℝ) • F 1 := by
  have : IsProbabilityMeasure witnessLatentPrior := isProbabilityMeasure_witnessLatentPrior
  rw [witnessLatentPrior, integral_add_measure
    (Integrable.of_finite.smul_measure (by norm_num))
    (Integrable.of_finite.smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp

private lemma integrable_of_support_subset_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {S : Set α} (hS : μ S < ∞)
    (hf : AEStronglyMeasurable f μ) (hsupp : Function.support f ⊆ S)
    {C : ℝ} (hbound : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrableOn_iff_integrable_of_support_subset hsupp).mp
    (IntegrableOn.of_bound hS hf.restrict C (ae_of_all _ hbound))

private lemma witnessCond_fderiv_mem_closedBall {φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ}
    (hR : Prod.snd '' tsupport φ ⊆ closedBall 0 R) {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {z : Fin 2} (hne : fderiv ℝ φ (t, x) (1, witnessCondVelocity t z x) *
      witnessCondDensity t z x ≠ 0) :
    x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
  rw [ne_eq, mul_eq_zero, not_or] at hne
  have hmem : (t, x) ∈ tsupport φ := by
    by_contra hnot
    exact hne.1 (by simp [fderiv_of_notMem_tsupport ℝ hnot])
  exact hR ⟨(t, x), hmem, rfl⟩

private lemma norm_witnessCond_integrand_le {φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} {Cφ : ℝ}
    (hCφ : ∀ p, ‖fderiv ℝ φ p‖ ≤ Cφ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : Fin 2) :
    ‖fderiv ℝ φ (t, x) (1, witnessCondVelocity t z x) * witnessCondDensity t z x‖ ≤ Cφ * 2 := by
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  rw [norm_mul]
  refine mul_le_mul (b := Cφ) (d := 2) ?_ ?_ (norm_nonneg (witnessCondDensity t z x)) hCφ0
  · have h1v : ‖((1 : ℝ), witnessCondVelocity t z x)‖ ≤ 1 :=
      norm_prod_le_iff.2 ⟨by simp, by rw [norm_witnessCondVelocity]⟩
    exact (ContinuousLinearMap.le_of_opNorm_le_of_le (fderiv ℝ φ (t, x))
      (hCφ (t, x)) h1v).trans_eq (mul_one Cφ)
  · rw [Real.norm_of_nonneg (witnessCondDensity_nonneg t z x)]
    exact (witnessKernel2D_le_one _).trans one_le_two

/-- Each conditional path `witnessCondDensity · z ·` satisfies the weak continuity equation
identity with `witnessCondVelocity · z ·` on `(0, 1)`. -/
theorem integral_fderiv_witnessCond_eq_zero {φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) (z : Fin 2) :
    ∫ t in Ioo (0 : ℝ) 1,
      ∫ x, fderiv ℝ φ (t, x) (1, witnessCondVelocity t z x) *
        witnessCondDensity t z x ∂volume = 0 := by
  let v : EuclideanSpace ℝ (Fin 2) := witnessCondVelocity 0 z 0
  have hv_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : witnessCondVelocity t z x = v := rfl
  have hp_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      witnessCondDensity t z x = witnessKernel2D (x - t • v) := rfl
  simp_rw [hv_eq, hp_eq]
  have htrans (t : ℝ) :
      (∫ x, fderiv ℝ φ (t, x) (1, v) * witnessKernel2D (x - t • v) ∂volume) =
        ∫ y, fderiv ℝ φ (t, y + t • v) (1, v) * witnessKernel2D y ∂volume := by
    simpa only [← sub_eq_add_neg, sub_add_cancel] using
      integral_add_right_eq_self (μ := volume)
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          fderiv ℝ φ (t, y + t • v) (1, v) * witnessKernel2D y) (-(t • v))
  simp_rw [htrans]
  obtain ⟨Cφ, hCφ⟩ :=
    (hφ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφc.fderiv ℝ)
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  obtain ⟨R, hR⟩ := (hφc.isCompact.image continuous_snd).isBounded.subset_closedBall 0
  let B : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 (R + ‖v‖)
  have hswap_int : Integrable
      (uncurry fun (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) ↦
        fderiv ℝ φ (t, y + t • v) (1, v) * witnessKernel2D y)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
    have hS_fin : ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) (Ioo (0 : ℝ) 1 ×ˢ B) < ∞ := by
      rw [Measure.prod_prod, Measure.restrict_apply_self]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_closedBall_lt_top
    have hcont : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ φ (q.1, q.2 + q.1 • v) (1, v) * witnessKernel2D q.2 :=
      (((hφ.continuous_fderiv one_ne_zero).comp (continuous_fst.prodMk
        (continuous_snd.add (continuous_fst.smul continuous_const)))).clm_apply
        continuous_const).mul (continuous_witnessKernel2D.comp continuous_snd)
    refine integrable_of_support_subset_bound hS_fin hcont.aestronglyMeasurable ?_
      (C := Cφ * (1 + ‖v‖)) fun ⟨t, y⟩ ↦ ?_
    · rintro ⟨t, y⟩ hne
      change fderiv ℝ φ (t, y + t • v) (1, v) * witnessKernel2D y ≠ 0 at hne
      rw [ne_eq, mul_eq_zero, not_or] at hne
      have hmem : (t, y + t • v) ∈ tsupport φ := by
        by_contra hnot
        exact hne.1 (by simp [fderiv_of_notMem_tsupport ℝ hnot])
      refine ⟨(hφs hmem).1, ?_⟩
      simp only [B, mem_closedBall_zero_iff]
      have hyR : ‖y + t • v‖ ≤ R := mem_closedBall_zero_iff.1 (hR ⟨(t, y + t • v), hmem, rfl⟩)
      have ht1 : |t| ≤ 1 := abs_le.2 ⟨by linarith [(hφs hmem).1.1], (hφs hmem).1.2.le⟩
      have htv : ‖t • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg v) ht1
      rw [(add_sub_cancel_right y (t • v)).symm]
      exact (norm_sub_le _ _).trans (add_le_add hyR htv)
    · change ‖fderiv ℝ φ (t, y + t • v) (1, v) * witnessKernel2D y‖ ≤ Cφ * (1 + ‖v‖)
      rw [norm_mul]
      have h1v : ‖((1 : ℝ), v)‖ ≤ 1 + ‖v‖ := by
        rw [norm_prod_le_iff]
        exact ⟨by simp, by linarith [norm_nonneg v]⟩
      have h1 : ‖fderiv ℝ φ (t, y + t • v) (1, v)‖ ≤ Cφ * (1 + ‖v‖) :=
        ContinuousLinearMap.le_of_opNorm_le_of_le (fderiv ℝ φ (t, y + t • v))
          (hCφ (t, y + t • v)) h1v
      have h2 : ‖witnessKernel2D y‖ ≤ 1 := by
        rw [witnessKernel2D, Real.norm_of_nonneg (le_max_right _ 0)]
        exact witnessKernel2D_le_one y
      exact (mul_le_mul h1 h2 (norm_nonneg _)
        (mul_nonneg hCφ0 (by positivity))).trans_eq (mul_one _)
  rw [integral_integral_swap hswap_int]
  refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
  simp only [Pi.zero_apply, integral_mul_const]
  have hline : ∫ t in Ioo (0 : ℝ) 1, fderiv ℝ φ (t, y + t • v) (1, v) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    let ψ : ℝ → ℝ := fun t ↦ φ (t, y + t • v)
    have hψ (t : ℝ) : HasDerivAt ψ (fderiv ℝ φ (t, y + t • v) (1, v)) t :=
      (hφ.differentiable one_ne_zero (t, y + t • v)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (by simpa using ((hasDerivAt_id t).smul_const v).const_add y))
    have hcont : Continuous fun t ↦ fderiv ℝ φ (t, y + t • v) (1, v) :=
      ((hφ.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk
        (continuous_const.add (continuous_id.smul continuous_const)))).clm_apply continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hψ t)
      (hcont.intervalIntegrable 0 1)]
    have h0 : ψ 0 = 0 := by
      change φ (0, y + (0 : ℝ) • v) = 0
      exact image_eq_zero_of_notMem_tsupport fun h ↦ by simpa using (hφs h).1
    have h1 : ψ 1 = 0 := by
      change φ (1, y + (1 : ℝ) • v) = 0
      exact image_eq_zero_of_notMem_tsupport fun h ↦ by simpa using (hφs h).1
    rw [h1, h0, sub_self]
  rw [hline, zero_mul]

private lemma continuous_witnessCond_integrand {φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    Continuous fun q : Fin 2 × (ℝ × EuclideanSpace ℝ (Fin 2)) ↦
      fderiv ℝ φ q.2 (1, witnessCondVelocity q.2.1 q.1 q.2.2) *
        witnessCondDensity q.2.1 q.1 q.2.2 := by
  have hcont_joint (z : Fin 2) :
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ φ p (1, witnessCondVelocity p.1 z p.2) := by
    change Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ φ p (1, witnessCondVelocity 0 z 0)
    exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [continuous_prod_of_discrete_left, Fin.forall_fin_two]
  exact ⟨(hcont_joint 0).mul (continuous_witnessCondDensity 0),
    (hcont_joint 1).mul (continuous_witnessCondDensity 1)⟩

private lemma witnessCond_integrable_xz {φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {R Cφ : ℝ} (hCφ : ∀ p, ‖fderiv ℝ φ p‖ ≤ Cφ)
    (hR : Prod.snd '' tsupport φ ⊆ closedBall 0 R) (t : ℝ) :
    Integrable (uncurry fun (x : EuclideanSpace ℝ (Fin 2)) (z : Fin 2) ↦
      fderiv ℝ φ (t, x) (1, witnessCondVelocity t z x) * witnessCondDensity t z x)
      (volume.prod witnessLatentPrior) := by
  have : IsProbabilityMeasure witnessLatentPrior := isProbabilityMeasure_witnessLatentPrior
  have hcont : Continuous fun q : Fin 2 × EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ φ (t, q.2) (1, witnessCondVelocity t q.1 q.2) *
        witnessCondDensity t q.1 q.2 :=
    (continuous_witnessCond_integrand hφ).comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hS_fin : (witnessLatentPrior.prod volume)
      ((univ : Set (Fin 2)) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) < ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top witnessLatentPrior univ) measure_closedBall_lt_top
  have hzx : Integrable (uncurry fun (z : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) ↦
      fderiv ℝ φ (t, x) (1, witnessCondVelocity t z x) * witnessCondDensity t z x)
      (witnessLatentPrior.prod volume) :=
    integrable_of_support_subset_bound hS_fin hcont.aestronglyMeasurable
      (C := Cφ * 2) (fun ⟨_, _⟩ hne ↦ ⟨trivial, witnessCond_fderiv_mem_closedBall hR hne⟩)
      fun ⟨z, x⟩ ↦ norm_witnessCond_integrand_le hCφ t x z
  exact hzx.swap

private lemma witnessCond_integrable_tz {φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {R Cφ : ℝ} (hCφ : ∀ p, ‖fderiv ℝ φ p‖ ≤ Cφ)
    (hR : Prod.snd '' tsupport φ ⊆ closedBall 0 R) :
    Integrable (uncurry fun (t : ℝ) (z : Fin 2) ↦
      ∫ x, fderiv ℝ φ (t, x) (1, witnessCondVelocity t z x) *
        witnessCondDensity t z x ∂volume)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod witnessLatentPrior) := by
  have : IsProbabilityMeasure witnessLatentPrior := isProbabilityMeasure_witnessLatentPrior
  have haesm : AEStronglyMeasurable
      (uncurry fun (t : ℝ) (z : Fin 2) ↦
        ∫ x, fderiv ℝ φ (t, x) (1, witnessCondVelocity t z x) *
          witnessCondDensity t z x ∂volume)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod witnessLatentPrior) := by
    have hjoint : StronglyMeasurable fun q : (ℝ × Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ φ (q.1.1, q.2) (1, witnessCondVelocity q.1.1 q.1.2 q.2) *
          witnessCondDensity q.1.1 q.1.2 q.2 :=
      ((continuous_witnessCond_integrand hφ).comp
        (continuous_fst.snd.prodMk (continuous_fst.fst.prodMk continuous_snd))).stronglyMeasurable
    exact hjoint.integral_prod_right.aestronglyMeasurable
  refine ⟨haesm, ?_⟩
  let B : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 R
  have hB_fin : volume B < ∞ := measure_closedBall_lt_top
  have hle : ∀ q : ℝ × Fin 2,
      ‖∫ x, fderiv ℝ φ (q.1, x) (1, witnessCondVelocity q.1 q.2 x) *
        witnessCondDensity q.1 q.2 x ∂volume‖ ≤ (Cφ * 2) * (volume B).toReal := by
    rintro ⟨t, z⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      by_contra fun hne ↦ hx (witnessCond_fderiv_mem_closedBall hR hne)]
    exact (norm_setIntegral_le_of_norm_le_const hB_fin (C := Cφ * 2)
      fun x _ ↦ norm_witnessCond_integrand_le hCφ t x z).trans_eq (by simp [Measure.real])
  have : IsFiniteMeasure ((volume.restrict (Ioo (0 : ℝ) 1)).prod witnessLatentPrior) :=
    Measure.prod.instIsFiniteMeasure _ _
  exact (integrable_const ((Cφ * 2) * (volume B).toReal)).mono' haesm (.of_forall hle) |>.2

/-- Applying `integral_fderiv_marginal_eq_zero` to the 2D latent conditional model shows that its
marginal density and marginal velocity satisfy the weak continuity equation identity on `(0, 1)`.
-/
theorem integral_fderiv_witnessMarginal_eq_zero {φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) :
    ∫ t in Ioo (0 : ℝ) 1,
      ∫ x, fderiv ℝ φ (t, x)
        (1, marginalVelocity witnessLatentPrior witnessCondDensity witnessCondVelocity t x) *
        marginalDensity witnessLatentPrior witnessCondDensity t x ∂volume = 0 := by
  have : IsProbabilityMeasure witnessLatentPrior := isProbabilityMeasure_witnessLatentPrior
  obtain ⟨Cφ, hCφ⟩ :=
    (hφ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφc.fderiv ℝ)
  obtain ⟨R, hR⟩ := (hφc.isCompact.image continuous_snd).isBounded.subset_closedBall 0
  exact integral_fderiv_marginal_eq_zero witnessLatentPrior witnessCondDensity witnessCondVelocity
    φ 0 1 witnessCondDensity_nonneg
    (fun _ _ _ ↦ Integrable.of_finite) (fun _ _ _ ↦ Integrable.of_finite)
    (fun t _ ↦ witnessCond_integrable_xz hφ hCφ hR t)
    (witnessCond_integrable_tz hφ hCφ hR)
    (integral_fderiv_witnessCond_eq_zero hφ hφc hφs)

private lemma witness_spatial_integrable_of_bound
    (F : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (hF_meas : Measurable (uncurry F))
    (hF_supp : ∀ t ∈ uIoc (0 : ℝ) 1, ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2, F t x = 0)
    (M : ℝ) (hF_bound : ∀ t ∈ uIoc (0 : ℝ) 1,
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2, ‖F t x‖ ≤ M) :
    (∀ t ∈ uIoc (0 : ℝ) 1, Integrable (F t) volume) ∧
      IntervalIntegrable (fun t ↦ ∫ x, F t x ∂volume) volume 0 1 := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 2
  have hB_fin : volume B < ∞ := measure_closedBall_lt_top
  refine ⟨fun t ht ↦ (integrableOn_iff_integrable_of_support_subset
      (fun x hx ↦ by_contra fun hxB ↦ hx (hF_supp t ht x hxB))).mp
      (IntegrableOn.of_bound hB_fin (hF_meas.comp measurable_prodMk_left).aestronglyMeasurable M
        (ae_restrict_of_forall_mem measurableSet_closedBall fun x hxB ↦ hF_bound t ht x hxB)), ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have haesm : AEStronglyMeasurable (fun t ↦ ∫ x, F t x ∂volume) (volume.restrict (Ioc 0 1)) :=
    hF_meas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  refine ⟨haesm, ?_⟩
  have hle : ∀ t ∈ Ioc (0 : ℝ) 1, ‖∫ x, F t x ∂volume‖ ≤ M * (volume B).toReal := by
    intro t ht
    have ht' : t ∈ uIoc (0 : ℝ) 1 := by rwa [uIoc_of_le zero_le_one]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hF_supp t ht' x hx]
    exact (norm_setIntegral_le_of_norm_le_const hB_fin (C := M)
      fun x hxB ↦ hF_bound t ht' x hxB).trans_eq (by simp [Measure.real])
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  exact (integrable_const (M * (volume B).toReal)).mono' haesm
    (ae_restrict_of_forall_mem measurableSet_Ioc hle) |>.2

private lemma witness_marginal_integrable (uHat : ℝ → EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2)) (huHat : Continuous (uncurry uHat)) :
    (∀ t ∈ uIoc (0 : ℝ) 1, Integrable (fun x ↦ ‖uHat t x -
      marginalVelocity witnessLatentPrior witnessCondDensity witnessCondVelocity t x‖ ^ 2 *
      marginalDensity witnessLatentPrior witnessCondDensity t x) volume) ∧
    (∀ t ∈ uIoc (0 : ℝ) 1, Integrable (fun x ↦ ∫ z, ‖(0 : EuclideanSpace ℝ (Fin 2)) -
      witnessCondVelocity t z x‖ ^ 2 * witnessCondDensity t z x ∂witnessLatentPrior) volume) ∧
    (∀ t ∈ uIoc (0 : ℝ) 1, Integrable (fun x ↦ ‖(0 : EuclideanSpace ℝ (Fin 2)) -
      marginalVelocity witnessLatentPrior witnessCondDensity witnessCondVelocity t x‖ ^ 2 *
      marginalDensity witnessLatentPrior witnessCondDensity t x) volume) ∧
    IntervalIntegrable (fun t ↦ ∫ x, ‖uHat t x -
      marginalVelocity witnessLatentPrior witnessCondDensity witnessCondVelocity t x‖ ^ 2 *
      marginalDensity witnessLatentPrior witnessCondDensity t x ∂volume) volume 0 1 ∧
    IntervalIntegrable (fun t ↦ ∫ x, ∫ z, ‖(0 : EuclideanSpace ℝ (Fin 2)) -
      witnessCondVelocity t z x‖ ^ 2 * witnessCondDensity t z x ∂witnessLatentPrior ∂volume)
      volume 0 1 ∧
    IntervalIntegrable (fun t ↦ ∫ x, ‖(0 : EuclideanSpace ℝ (Fin 2)) -
      marginalVelocity witnessLatentPrior witnessCondDensity witnessCondVelocity t x‖ ^ 2 *
      marginalDensity witnessLatentPrior witnessCondDensity t x ∂volume) volume 0 1 := by
  have : IsProbabilityMeasure witnessLatentPrior := isProbabilityMeasure_witnessLatentPrior
  have hp_meas : Measurable (uncurry (marginalDensity witnessLatentPrior witnessCondDensity)) := by
    refine Continuous.measurable ?_
    have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        marginalDensity witnessLatentPrior witnessCondDensity q.1 q.2) =
        fun q ↦ (2⁻¹ : ℝ) • witnessCondDensity q.1 0 q.2 +
          (2⁻¹ : ℝ) • witnessCondDensity q.1 1 q.2 := by
      funext ⟨t, x⟩; exact integral_witnessLatentPrior (fun z ↦ witnessCondDensity t z x)
    change Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      marginalDensity witnessLatentPrior witnessCondDensity q.1 q.2
    rw [heq]
    exact ((continuous_witnessCondDensity 0).const_smul (2⁻¹ : ℝ)).add
      ((continuous_witnessCondDensity 1).const_smul (2⁻¹ : ℝ))
  have hflux_meas : Measurable (uncurry fun t x ↦
      ∫ z, witnessCondDensity t z x • witnessCondVelocity t z x ∂witnessLatentPrior) := by
    refine Continuous.measurable ?_
    have hcont (z : Fin 2) : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        witnessCondDensity q.1 z q.2 • witnessCondVelocity q.1 z q.2 :=
      (continuous_witnessCondDensity z).smul
        (continuous_const : Continuous fun _ ↦ witnessCondVelocity 0 z 0)
    have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        ∫ z, witnessCondDensity q.1 z q.2 • witnessCondVelocity q.1 z q.2 ∂witnessLatentPrior) =
        fun q ↦ (2⁻¹ : ℝ) • (witnessCondDensity q.1 0 q.2 • witnessCondVelocity q.1 0 q.2) +
          (2⁻¹ : ℝ) • (witnessCondDensity q.1 1 q.2 • witnessCondVelocity q.1 1 q.2) := by
      funext ⟨t, x⟩
      exact integral_witnessLatentPrior
        (fun z ↦ witnessCondDensity t z x • witnessCondVelocity t z x)
    change Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      ∫ z, witnessCondDensity q.1 z q.2 • witnessCondVelocity q.1 z q.2 ∂witnessLatentPrior
    rw [heq]
    exact ((hcont 0).const_smul (2⁻¹ : ℝ)).add ((hcont 1).const_smul (2⁻¹ : ℝ))
  have hu_meas : Measurable (uncurry
      (marginalVelocity witnessLatentPrior witnessCondDensity witnessCondVelocity)) :=
    hp_meas.inv.smul hflux_meas
  have hp_le (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      0 ≤ marginalDensity witnessLatentPrior witnessCondDensity t x ∧
        marginalDensity witnessLatentPrior witnessCondDensity t x ≤ 1 := by
    refine ⟨marginalDensity_nonneg _ _ t x (fun z ↦ witnessCondDensity_nonneg t z x), ?_⟩
    calc marginalDensity witnessLatentPrior witnessCondDensity t x
        = ∫ z, witnessCondDensity t z x ∂witnessLatentPrior := rfl
      _ ≤ ∫ _ : Fin 2, (1 : ℝ) ∂witnessLatentPrior :=
          integral_mono_of_nonneg (Eventually.of_forall fun z ↦ witnessCondDensity_nonneg t z x)
            (integrable_const 1) (Eventually.of_forall fun z ↦ witnessKernel2D_le_one _)
      _ = 1 := by simp
  have hu_le (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      ‖marginalVelocity witnessLatentPrior witnessCondDensity witnessCondVelocity t x‖ ≤ 1 := by
    rw [marginalVelocity_def]
    by_cases h0 : marginalDensity witnessLatentPrior witnessCondDensity t x = 0
    · simp [h0]
    · have hp_pos : 0 < marginalDensity witnessLatentPrior witnessCondDensity t x :=
        lt_of_le_of_ne (hp_le t x).1 (Ne.symm h0)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp_pos.le), inv_mul_le_iff₀ hp_pos, mul_one]
      calc ‖∫ z, witnessCondDensity t z x • witnessCondVelocity t z x ∂witnessLatentPrior‖
          ≤ ∫ z, ‖witnessCondDensity t z x • witnessCondVelocity t z x‖ ∂witnessLatentPrior :=
            norm_integral_le_integral_norm _
        _ = ∫ z, witnessCondDensity t z x ∂witnessLatentPrior :=
            integral_congr_ae (Eventually.of_forall fun z ↦ by
              dsimp only; rw [norm_smul, Real.norm_of_nonneg (witnessCondDensity_nonneg t z x),
                norm_witnessCondVelocity, mul_one])
        _ = marginalDensity witnessLatentPrior witnessCondDensity t x := rfl
  have hp_zero {t : ℝ} (ht : t ∈ uIoc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 2)}
      (hx : x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :
      marginalDensity witnessLatentPrior witnessCondDensity t x = 0 := by
    rw [uIoc_of_le zero_le_one] at ht
    simp only [mem_closedBall_zero_iff, not_le] at hx
    exact integral_eq_zero_of_ae (Eventually.of_forall fun z ↦
      witnessCondDensity_eq_zero_of_norm_gt (Ioc_subset_Icc_self ht) z hx)
  have hf0_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      (∫ z, ‖(0 : EuclideanSpace ℝ (Fin 2)) - witnessCondVelocity t z x‖ ^ 2 *
        witnessCondDensity t z x ∂witnessLatentPrior) =
        marginalDensity witnessLatentPrior witnessCondDensity t x :=
    integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [zero_sub, norm_neg, norm_witnessCondVelocity, one_pow, one_mul])
  obtain ⟨Cu, hCu⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
    |>.image huHat).isBounded.subset_closedBall 0
  have hg_meas : Measurable (uncurry fun t x ↦
      ‖uHat t x - marginalVelocity witnessLatentPrior witnessCondDensity witnessCondVelocity t x‖ ^
        2 * marginalDensity witnessLatentPrior witnessCondDensity t x) :=
    ((huHat.measurable.sub hu_meas).norm.pow_const 2).mul hp_meas
  have hg0_meas : Measurable (uncurry fun t x ↦
      ‖(0 : EuclideanSpace ℝ (Fin 2)) -
        marginalVelocity witnessLatentPrior witnessCondDensity witnessCondVelocity t x‖ ^ 2 *
        marginalDensity witnessLatentPrior witnessCondDensity t x) :=
    ((measurable_const.sub hu_meas).norm.pow_const 2).mul hp_meas
  have rg := witness_spatial_integrable_of_bound _ hg_meas
    (fun t ht x hx ↦ by rw [hp_zero ht hx, mul_zero]) ((Cu + 1) ^ 2)
    (fun t ht x hx ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp_le t x).1)]
      have huHat_le : ‖uHat t x‖ ≤ Cu :=
        mem_closedBall_zero_iff.1 (hCu ⟨(t, x), ⟨Ioc_subset_Icc_self ht, hx⟩, rfl⟩)
      have hdiff : ‖uHat t x - marginalVelocity witnessLatentPrior witnessCondDensity
          witnessCondVelocity t x‖ ≤ Cu + 1 :=
        (norm_sub_le _ _).trans (add_le_add huHat_le (hu_le t x))
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hdiff 2)
        (hp_le t x).2 (hp_le t x).1 (by positivity)).trans_eq (mul_one _))
  have rf0 := witness_spatial_integrable_of_bound
    (marginalDensity witnessLatentPrior witnessCondDensity) hp_meas
    (fun t ht x hx ↦ hp_zero ht hx) 1
    (fun t _ x _ ↦ by rw [Real.norm_of_nonneg (hp_le t x).1]; exact (hp_le t x).2)
  have rg0 := witness_spatial_integrable_of_bound _ hg0_meas
    (fun t ht x hx ↦ by rw [hp_zero ht hx, mul_zero]) 1
    (fun t _ x _ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp_le t x).1), zero_sub, norm_neg]
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hu_le t x) 2)
        (hp_le t x).2 (hp_le t x).1 (by norm_num)).trans_eq (by norm_num))
  exact ⟨rg.1, fun t ht ↦ by simpa only [hf0_eq] using rf0.1 t ht, rg0.1,
    rg.2, by simpa only [hf0_eq] using rf0.2, rg0.2⟩

/-- CFM objective equivalence instantiated on the concrete 2D latent conditional flow model for
any jointly continuous candidate vector field `uHat`. -/
theorem condFlowMatchingLoss_witness_eq_add
    (uHat : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (huHat : Continuous (uncurry uHat)) :
    condFlowMatchingLoss uHat witnessCondVelocity witnessCondDensity witnessLatentPrior 0 1 =
      flowMatchingLoss uHat
        (marginalVelocity witnessLatentPrior witnessCondDensity witnessCondVelocity)
        (marginalDensity witnessLatentPrior witnessCondDensity) 0 1 +
        (condFlowMatchingLoss (fun _ _ ↦ 0) witnessCondVelocity witnessCondDensity
          witnessLatentPrior 0 1 -
          flowMatchingLoss (fun _ _ ↦ 0)
            (marginalVelocity witnessLatentPrior witnessCondDensity witnessCondVelocity)
            (marginalDensity witnessLatentPrior witnessCondDensity) 0 1) := by
  have : IsProbabilityMeasure witnessLatentPrior := isProbabilityMeasure_witnessLatentPrior
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := witness_marginal_integrable uHat huHat
  exact condFlowMatchingLoss_eq_flowMatchingLoss_add uHat witnessCondVelocity witnessCondDensity
    witnessLatentPrior 0 1 witnessCondDensity_nonneg
    (fun _ _ _ ↦ Integrable.of_finite) (fun _ _ _ ↦ Integrable.of_finite)
    (fun _ _ _ ↦ Integrable.of_finite) h1 h2 h3 h4 h5 h6

/-- Minimizers of the CFM objective coincide with minimizers of the population FM objective over
all jointly continuous candidate vector fields on `ℝ × ℝ²`. -/
theorem isMinOn_condFlowMatchingLoss_witness_iff
    (uHat₀ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (huHat₀ : Continuous (uncurry uHat₀)) :
    let S : Set (ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      {uHat | Continuous (uncurry uHat)}
    IsMinOn (fun uHat ↦
      condFlowMatchingLoss uHat witnessCondVelocity witnessCondDensity witnessLatentPrior 0 1)
      S uHat₀ ↔
      IsMinOn (fun uHat ↦
        flowMatchingLoss uHat
          (marginalVelocity witnessLatentPrior witnessCondDensity witnessCondVelocity)
          (marginalDensity witnessLatentPrior witnessCondDensity) 0 1)
        S uHat₀ := by
  intro S
  have : IsProbabilityMeasure witnessLatentPrior := isProbabilityMeasure_witnessLatentPrior
  obtain ⟨_, h2, h3, _, h5, h6⟩ := witness_marginal_integrable uHat₀ huHat₀
  have hS (uHat : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hu : uHat ∈ insert uHat₀ S) : Continuous (uncurry uHat) := by
    rcases hu with rfl | hu
    · exact huHat₀
    · exact hu
  exact isMinOn_condFlowMatchingLoss_iff S uHat₀ witnessCondVelocity witnessCondDensity
    witnessLatentPrior 0 1 witnessCondDensity_nonneg
    (fun _ _ _ ↦ Integrable.of_finite) (fun _ _ _ ↦ Integrable.of_finite)
    (fun _ _ _ ↦ Integrable.of_finite)
    (fun uHat hu ↦ (witness_marginal_integrable uHat (hS uHat hu)).1) h2 h3
    (fun uHat hu ↦ (witness_marginal_integrable uHat (hS uHat hu)).2.2.2.1) h5 h6

end Witness2D

end Papers.arxiv_2607_14272

end
