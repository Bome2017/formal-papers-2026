module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Gogikar, "Adaptive Runge-Kutta
   Step Control Buys Training Loss, Not Generalization: An Honest Compute-Matched Study of
   RK-Adam Optimizers", arXiv:2607.14516 (v1), https://arxiv.org/abs/2607.14516. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.BogackiShampine
public import PaperLib.Optimization.FirstOrder.Adam

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bogacki–Shampine 3(2) Gradient-Flow Stages and Adaptive RK3(2)–Adam Optimizer

Formalization of the gradient-flow stage equations, third-order averaged gradient (Equation (1)),
embedded second-order combination, RMS normalized local error, step-size controller
(`Equation (2)`), FSAL and Cause 3 preconditioning diagnostics, and the
as-designed `AdaptiveEmbeddedRK3Optimizer` rollout from Sections 1, 2, and 5 of Akhilesh Gogikar,
*"Adaptive Runge-Kutta Step Control Buys Training Loss, Not Generalization: An Honest
Compute-Matched Study of RK-Adam Optimizers"* (`arXiv:2607.14516v1`), under standard Lean axioms.

## Main declarations

- **Gradient-flow stages and Bogacki–Shampine 3(2) readouts**:
  `Papers.arxiv_2607_14516.bsStage1`, `Papers.arxiv_2607_14516.bsStage2`,
  `Papers.arxiv_2607_14516.bsStage3`, `Papers.arxiv_2607_14516.rk3AveragedGrad`,
  `Papers.arxiv_2607_14516.rk2EmbeddedGrad`,
  `Papers.arxiv_2607_14516.bogackiShampineTableau_stageOut_neg_grad`,
  `Papers.arxiv_2607_14516.bogackiShampineTableau_embeddedStageOut_neg_grad`,
  `Papers.arxiv_2607_14516.bogackiShampineTableau_errorEstimate_neg_grad`,
  `Papers.arxiv_2607_14516.bogackiShampineTableau_explicitStages_neg_grad_one`,
  `Papers.arxiv_2607_14516.bogackiShampineTableau_explicitStages_neg_grad_two`,
  `Papers.arxiv_2607_14516.bogackiShampineTableau_explicitStages_neg_grad_three`.
- **FSAL validity, stochastic minibatch FSAL perturbation, and Cause 3 discrepancy**:
  `Papers.arxiv_2607_14516.pureRK3_fsal_stage_valid`,
  `Papers.arxiv_2607_14516.minibatch_fsal_reuse_grad3_perturbation`,
  `Papers.arxiv_2607_14516.adamPreconditioned_vs_rawRK3_displacement`,
  `Papers.arxiv_2607_14516.adamPostStep_sub_rawRK3_explicitStage3`.
- **Normalized RMS error and step-size controller**:
  `Papers.arxiv_2607_14516.scaledErrorComponent`,
  `Papers.arxiv_2607_14516.rmsNormalizedError`,
  `Papers.arxiv_2607_14516.rmsNormalizedError_anti_rho`,
  `Papers.arxiv_2607_14516.rmsNormalizedError_pos_of_exists_ne`,
  `Papers.arxiv_2607_14516.growthFactor`,
  `Papers.arxiv_2607_14516.clipStep`,
  `Papers.arxiv_2607_14516.controllerNextStep`.
- **As-designed `AdaptiveEmbeddedRK3Optimizer` and fixed-schedule rollout**:
  `Papers.arxiv_2607_14516.rk3AdamGrad3`,
  `Papers.arxiv_2607_14516.rk3AdamGrad2`,
  `Papers.arxiv_2607_14516.rk3AdamNormalizedError`,
  `Papers.arxiv_2607_14516.rk3AdamStep`,
  `Papers.arxiv_2607_14516.rk3AdamRollout`,
  `Papers.arxiv_2607_14516.fixedScheduleRK3AdamStep`,
  `Papers.arxiv_2607_14516.fixedScheduleRK3AdamRollout`.

## Source correspondence

- `main.tex` (`arXiv:2607.14516v1`):
  - Section 2 (`\label{sec:method}`, Equation (1) and `\label{eq:controller}`):
    `bsStage1`, `bsStage2`, `bsStage3`, `rk3AveragedGrad`, `rk2EmbeddedGrad`,
    `scaledErrorComponent`, `rmsNormalizedError`, `growthFactor`, `clipStep`,
    `controllerNextStep`, `rk3AdamStep`, `rk3AdamRollout`.
  - Section 1 and Section 5: `pureRK3_fsal_stage_valid`,
    `minibatch_fsal_reuse_grad3_perturbation`,
    `adamPreconditioned_vs_rawRK3_displacement`,
    `adamPostStep_sub_rawRK3_explicitStage3`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_14516

open NumericalAnalysis Optimization

/-! ### Gradient-Flow Stages, Averaged Gradient `g₃`, and Embedded Combination `g₂` -/

section StagesAndReadouts

/-- First Bogacki–Shampine gradient stage `k₁ = ∇L(θ)`. -/
def bsStage1 {E : Type*} (grad : E → E) (θ : E) : E :=
  grad θ

/-- Definitional unfolding of `bsStage1`. -/
theorem bsStage1_def {E : Type*} (grad : E → E) (θ : E) :
    bsStage1 grad θ = grad θ := by rfl

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Second Bogacki–Shampine gradient stage `k₂ = ∇L(θ - (1/2) h k₁)`. -/
noncomputable def bsStage2 (grad : E → E) (h : ℝ) (θ k₁ : E) : E :=
  grad (θ - (1 / 2 * h) • k₁)

/-- Definitional unfolding of `bsStage2`. -/
theorem bsStage2_def (grad : E → E) (h : ℝ) (θ k₁ : E) :
    bsStage2 grad h θ k₁ = grad (θ - (1 / 2 * h) • k₁) := by rfl

/-- Third Bogacki–Shampine gradient stage `k₃ = ∇L(θ - (3/4) h k₂)`. -/
noncomputable def bsStage3 (grad : E → E) (h : ℝ) (θ k₂ : E) : E :=
  grad (θ - (3 / 4 * h) • k₂)

/-- Definitional unfolding of `bsStage3`. -/
theorem bsStage3_def (grad : E → E) (h : ℝ) (θ k₂ : E) :
    bsStage3 grad h θ k₂ = grad (θ - (3 / 4 * h) • k₂) := by rfl

/-- Third-order Bogacki–Shampine averaged gradient
`g₃ = (2/9) k₁ + (1/3) k₂ + (4/9) k₃` (Section 2, Equation (1)). -/
noncomputable def rk3AveragedGrad (k₁ k₂ k₃ : E) : E :=
  (2 / 9 : ℝ) • k₁ + (1 / 3 : ℝ) • k₂ + (4 / 9 : ℝ) • k₃

/-- Definitional unfolding of `rk3AveragedGrad`. -/
theorem rk3AveragedGrad_def (k₁ k₂ k₃ : E) :
    rk3AveragedGrad k₁ k₂ k₃ = (2 / 9 : ℝ) • k₁ + (1 / 3 : ℝ) • k₂ + (4 / 9 : ℝ) • k₃ := by rfl

/-- When all three stage gradients coincide (`k₁ = k₂ = k₃ = g`), the third-order averaged
gradient equals `g`. -/
@[simp, grind =]
theorem rk3AveragedGrad_same (g : E) :
    rk3AveragedGrad g g g = g := by
  rw [rk3AveragedGrad_def, ← add_smul, ← add_smul]
  norm_num

/-- Embedded second-order Bogacki–Shampine gradient combination
`g₂ = (7/24) k₁ + (1/4) k₂ + (1/3) k₃ + (1/8) k₄` (Section 2). -/
noncomputable def rk2EmbeddedGrad (k₁ k₂ k₃ k₄ : E) : E :=
  (7 / 24 : ℝ) • k₁ + (1 / 4 : ℝ) • k₂ + (1 / 3 : ℝ) • k₃ + (1 / 8 : ℝ) • k₄

/-- Definitional unfolding of `rk2EmbeddedGrad`. -/
theorem rk2EmbeddedGrad_def (k₁ k₂ k₃ k₄ : E) :
    rk2EmbeddedGrad k₁ k₂ k₃ k₄ =
      (7 / 24 : ℝ) • k₁ + (1 / 4 : ℝ) • k₂ + (1 / 3 : ℝ) • k₃ + (1 / 8 : ℝ) • k₄ := by rfl

/-- When all four stage gradients coincide (`k₁ = k₂ = k₃ = k₄ = g`), the embedded second-order
combination equals `g`. -/
@[simp, grind =]
theorem rk2EmbeddedGrad_same (g : E) :
    rk2EmbeddedGrad g g g g = g := by
  rw [rk2EmbeddedGrad_def, ← add_smul, ← add_smul, ← add_smul]
  norm_num

/-- Explicit expansion of the gradient difference `g₃ - g₂` in terms of the four stages
`k₁, k₂, k₃, k₄`: `(-5/72) k₁ + (1/12) k₂ + (1/9) k₃ - (1/8) k₄`. -/
theorem rk3AveragedGrad_sub_rk2EmbeddedGrad (k₁ k₂ k₃ k₄ : E) :
    rk3AveragedGrad k₁ k₂ k₃ - rk2EmbeddedGrad k₁ k₂ k₃ k₄ =
      (-5 / 72 : ℝ) • k₁ + (1 / 12 : ℝ) • k₂ + (1 / 9 : ℝ) • k₃ - (1 / 8 : ℝ) • k₄ := by
  rw [rk3AveragedGrad_def, rk2EmbeddedGrad_def]
  module

/-- For any 4-stage tuple `Y : Fin 4 → E` under the gradient-flow vector field `f = -grad`,
the primary stage readout `bogackiShampineTableau.stageOut (-grad) h θ Y` equals the raw RK3
step `θ - h • rk3AveragedGrad (grad (Y 0)) (grad (Y 1)) (grad (Y 2))`. -/
theorem bogackiShampineTableau_stageOut_neg_grad (grad : E → E) (h : ℝ) (θ : E)
    (Y : Fin 4 → E) :
    bogackiShampineTableau.stageOut (-grad) h θ Y =
      θ - h • rk3AveragedGrad (grad (Y 0)) (grad (Y 1)) (grad (Y 2)) := by
  rw [bogackiShampineTableau_stageOut_apply, rk3AveragedGrad_def]
  simp only [Pi.neg_apply, smul_neg]
  module

/-- For any 4-stage tuple `Y : Fin 4 → E` under the gradient-flow vector field `f = -grad`,
the embedded stage readout `bogackiShampineTableau.embeddedStageOut (-grad) h θ Y` equals the
raw RK2 step `θ - h • rk2EmbeddedGrad (grad (Y 0)) (grad (Y 1)) (grad (Y 2)) (grad (Y 3))`. -/
theorem bogackiShampineTableau_embeddedStageOut_neg_grad (grad : E → E) (h : ℝ) (θ : E)
    (Y : Fin 4 → E) :
    bogackiShampineTableau.embeddedStageOut (-grad) h θ Y =
      θ - h • rk2EmbeddedGrad (grad (Y 0)) (grad (Y 1)) (grad (Y 2)) (grad (Y 3)) := by
  rw [bogackiShampineTableau_embeddedStageOut_apply, rk2EmbeddedGrad_def]
  simp only [Pi.neg_apply, smul_neg]
  module

/-- Under the gradient-flow vector field `f = -grad`, the embedded local error estimator
`bogackiShampineTableau.errorEstimate (-grad) h θ Y` equals `h • (g₃ - g₂)`. -/
theorem bogackiShampineTableau_errorEstimate_neg_grad (grad : E → E) (h : ℝ) (θ : E)
    (Y : Fin 4 → E) :
    bogackiShampineTableau.errorEstimate (-grad) h θ Y =
      h • (rk3AveragedGrad (grad (Y 0)) (grad (Y 1)) (grad (Y 2)) -
        rk2EmbeddedGrad (grad (Y 0)) (grad (Y 1)) (grad (Y 2)) (grad (Y 3))) := by
  rw [EmbeddedButcherTableau.errorEstimate_apply,
    bogackiShampineTableau_embeddedStageOut_neg_grad,
    bogackiShampineTableau_stageOut_neg_grad]
  module

/-- Explicit stage evaluation `Y 1` of `bogackiShampineTableau.explicitStages (-grad) h θ`
equals `θ - (1/2 * h) • bsStage1 grad θ`. -/
theorem bogackiShampineTableau_explicitStages_neg_grad_one (grad : E → E) (h : ℝ) (θ : E) :
    bogackiShampineTableau.explicitStages (-grad) h θ 1 =
      θ - (1 / 2 * h) • bsStage1 grad θ := by
  rw [bogackiShampineTableau_explicitStages_one, bsStage1_def]
  simp only [Pi.neg_apply, smul_neg]
  module

/-- Explicit stage evaluation `Y 2` of `bogackiShampineTableau.explicitStages (-grad) h θ`
equals `θ - (3/4 * h) • bsStage2 grad h θ (bsStage1 grad θ)`. -/
theorem bogackiShampineTableau_explicitStages_neg_grad_two (grad : E → E) (h : ℝ) (θ : E) :
    bogackiShampineTableau.explicitStages (-grad) h θ 2 =
      θ - (3 / 4 * h) • bsStage2 grad h θ (bsStage1 grad θ) := by
  rw [bogackiShampineTableau_explicitStages_two, bsStage2_def, bsStage1_def]
  simp only [Pi.neg_apply, smul_neg, ← sub_eq_add_neg]

/-- Explicit stage evaluation `Y 3` of `bogackiShampineTableau.explicitStages (-grad) h θ`
equals the raw RK3 update `θ - h • g₃`. -/
theorem bogackiShampineTableau_explicitStages_neg_grad_three (grad : E → E) (h : ℝ) (θ : E) :
    let k₁ := bsStage1 grad θ
    let k₂ := bsStage2 grad h θ k₁
    let k₃ := bsStage3 grad h θ k₂
    bogackiShampineTableau.explicitStages (-grad) h θ 3 =
      θ - h • rk3AveragedGrad k₁ k₂ k₃ := by
  dsimp only
  rw [bogackiShampineTableau_fsal_stage_eq_stageOut,
    bogackiShampineTableau_stageOut_neg_grad,
    ButcherTableau.explicitStages_zero,
    bogackiShampineTableau_explicitStages_neg_grad_one,
    bogackiShampineTableau_explicitStages_neg_grad_two,
    bsStage1_def, bsStage2_def, bsStage3_def]

/-- **Autonomous FSAL stage validity for raw Bogacki–Shampine RK3(2)** (Section 1, Section 2,
Section 5): when the vector field `grad` is autonomous (full-batch regime) and the parameter is
updated by the raw RK3 step `θ_next = θ - h • g₃`, the fourth stage gradient `grad (Y 3)` at
step `t` equals the first stage gradient `bsStage1 grad θ_next` at step `t + 1`. -/
theorem pureRK3_fsal_stage_valid (grad : E → E) (h : ℝ) (θ : E) :
    let k₁ := bsStage1 grad θ
    let k₂ := bsStage2 grad h θ k₁
    let k₃ := bsStage3 grad h θ k₂
    let θ_next := θ - h • rk3AveragedGrad k₁ k₂ k₃
    grad (bogackiShampineTableau.explicitStages (-grad) h θ 3) = bsStage1 grad θ_next := by
  dsimp only
  rw [bogackiShampineTableau_explicitStages_neg_grad_three]
  simp only [bsStage1_def]

/-- **Stochastic minibatch FSAL stage-reuse perturbation** (Section 1, Section 2): when
consecutive steps evaluate different minibatch gradient fields `grad_prev` and `grad_curr` at
`θ_next`, substituting the stale cached stage `grad_prev θ_next` for `bsStage1 grad_curr θ_next`
shifts the third-order averaged gradient `rk3AveragedGrad` by
`(2 / 9) • (grad_prev θ_next - grad_curr θ_next)` (for shared remaining stages `k₂, k₃`), which
vanishes if and only if `grad_prev θ_next = grad_curr θ_next`. -/
theorem minibatch_fsal_reuse_grad3_perturbation (grad_prev grad_curr : E → E) (θ_next k₂ k₃ : E) :
    rk3AveragedGrad (grad_prev θ_next) k₂ k₃ -
        rk3AveragedGrad (bsStage1 grad_curr θ_next) k₂ k₃ =
      (2 / 9 : ℝ) • (grad_prev θ_next - grad_curr θ_next) ∧
    (rk3AveragedGrad (grad_prev θ_next) k₂ k₃ =
        rk3AveragedGrad (bsStage1 grad_curr θ_next) k₂ k₃ ↔
      grad_prev θ_next = grad_curr θ_next) := by
  have hdiff :
      rk3AveragedGrad (grad_prev θ_next) k₂ k₃ -
          rk3AveragedGrad (bsStage1 grad_curr θ_next) k₂ k₃ =
        (2 / 9 : ℝ) • (grad_prev θ_next - grad_curr θ_next) := by
    rw [rk3AveragedGrad_def, rk3AveragedGrad_def, bsStage1_def]
    module
  refine ⟨hdiff, ?_⟩
  rw [← sub_eq_zero, hdiff, smul_eq_zero, sub_eq_zero]
  norm_num

end StagesAndReadouts

/-! ### Diagnostic Cause 3: Raw RK3 Step vs. Applied Adam-Preconditioned Step -/

/-- **Cause 3 discrepancy between the raw RK3 update and the applied Adam-preconditioned update**
(Section 5, "3. Inconsistent estimate"): the embedded pair estimates the error of the raw RK3
step `θ - h • g₃`, while `AdaptiveEmbeddedRK3Optimizer` applies the Adam-preconditioned update
`θ_i - h * m̂_i / (√v̂_i + ε)`. Their per-coordinate displacement difference equals
`h * (g₃ i - m̂_i / (√v̂_i + ε))`. -/
theorem adamPreconditioned_vs_rawRK3_displacement {ι : Type*} (cfg : AdamParams) (h : ℝ)
    (st : AdamState ι) (g₃ : ι → ℝ) (i : ι) :
    let st' := adamStep { cfg with lr := h } st g₃
    (st'.params i - st.params i) - (-h * g₃ i) =
      h * (g₃ i - adamFirstMomentHat cfg st' i /
        (Real.sqrt (adamSecondMomentHat cfg st' i) + cfg.eps)) := by
  dsimp only
  rw [adamStep_params_eq_hat, adamFirstMomentHat_def, adamFirstMomentHat_def,
    adamSecondMomentHat_def, adamSecondMomentHat_def]
  ring

/-! ### Normalized RMS Error Estimate and Step-Size Controller -/

section Controller

variable {ι : Type*}

/-- Componentwise tolerance-scaled local error
`h * (g₃ i - g₂ i) / (atol + ρ * |θ i|)` (Section 2). -/
noncomputable def scaledErrorComponent (h atol ρ : ℝ) (θ g₃ g₂ : ι → ℝ) (i : ι) : ℝ :=
  h * (g₃ i - g₂ i) / (atol + ρ * |θ i|)

/-- Definitional unfolding of `scaledErrorComponent`. -/
theorem scaledErrorComponent_def (h atol ρ : ℝ) (θ g₃ g₂ : ι → ℝ) (i : ι) :
    scaledErrorComponent h atol ρ θ g₃ g₂ i =
      h * (g₃ i - g₂ i) / (atol + ρ * |θ i|) := by rfl

@[simp, grind =]
theorem scaledErrorComponent_zero_step (atol ρ : ℝ) (θ g₃ g₂ : ι → ℝ) (i : ι) :
    scaledErrorComponent 0 atol ρ θ g₃ g₂ i = 0 := by
  simp [scaledErrorComponent_def]

@[simp, grind =]
theorem scaledErrorComponent_self (h atol ρ : ℝ) (θ g : ι → ℝ) (i : ι) :
    scaledErrorComponent h atol ρ θ g g i = 0 := by
  simp [scaledErrorComponent_def]

/-- Monotonicity of `|scaledErrorComponent|` with respect to relative tolerance `ρ`: increasing
`ρ` (`0 ≤ ρ₁ ≤ ρ₂` with `0 < atol`) decreases the magnitude of every coordinate's scaled error. -/
theorem abs_scaledErrorComponent_anti_rho (h atol : ℝ) {ρ₁ ρ₂ : ℝ} (hatol : 0 < atol)
    (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (θ g₃ g₂ : ι → ℝ) (i : ι) :
    |scaledErrorComponent h atol ρ₂ θ g₃ g₂ i| ≤
      |scaledErrorComponent h atol ρ₁ θ g₃ g₂ i| := by
  have hden₁ : 0 < atol + ρ₁ * |θ i| :=
    add_pos_of_pos_of_nonneg hatol (mul_nonneg hρ₁ (abs_nonneg _))
  have hden_le : atol + ρ₁ * |θ i| ≤ atol + ρ₂ * |θ i| :=
    add_le_add_right (mul_le_mul_of_nonneg_right hρ (abs_nonneg _)) atol
  have hden₂ : 0 < atol + ρ₂ * |θ i| := hden₁.trans_le hden_le
  rw [scaledErrorComponent_def, scaledErrorComponent_def, abs_div, abs_div,
    abs_of_pos hden₁, abs_of_pos hden₂]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hden₁ hden_le

/-- Root-mean-square (RMS) normalized error estimate
`err = √((1 / |ι|) ∑_i (h (g₃_i - g₂_i) / (atol + ρ |θ_i|))^2)` (Section 2). -/
noncomputable def rmsNormalizedError [Fintype ι] (h atol ρ : ℝ) (θ g₃ g₂ : ι → ℝ) : ℝ :=
  Real.sqrt ((∑ i : ι, (scaledErrorComponent h atol ρ θ g₃ g₂ i) ^ 2) / (Fintype.card ι : ℝ))

/-- Definitional unfolding of `rmsNormalizedError`. -/
theorem rmsNormalizedError_def [Fintype ι] (h atol ρ : ℝ) (θ g₃ g₂ : ι → ℝ) :
    rmsNormalizedError h atol ρ θ g₃ g₂ =
      Real.sqrt
        ((∑ i : ι, (scaledErrorComponent h atol ρ θ g₃ g₂ i) ^ 2) /
          (Fintype.card ι : ℝ)) := by rfl

/-- Nonnegativity of `rmsNormalizedError`. -/
theorem rmsNormalizedError_nonneg [Fintype ι] (h atol ρ : ℝ) (θ g₃ g₂ : ι → ℝ) :
    0 ≤ rmsNormalizedError h atol ρ θ g₃ g₂ :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem rmsNormalizedError_zero_step [Fintype ι] (atol ρ : ℝ) (θ g₃ g₂ : ι → ℝ) :
    rmsNormalizedError 0 atol ρ θ g₃ g₂ = 0 := by
  simp [rmsNormalizedError_def]

@[simp, grind =]
theorem rmsNormalizedError_self [Fintype ι] (h atol ρ : ℝ) (θ g : ι → ℝ) :
    rmsNormalizedError h atol ρ θ g g = 0 := by
  simp [rmsNormalizedError_def]

/-- Monotonicity of `rmsNormalizedError` in the relative tolerance `ρ`: for `0 < atol` and
`0 ≤ ρ₁ ≤ ρ₂`, a looser tolerance `ρ₂` yields a smaller or equal normalized error estimate
`rmsNormalizedError h atol ρ₂ θ g₃ g₂ ≤ rmsNormalizedError h atol ρ₁ θ g₃ g₂`. -/
theorem rmsNormalizedError_anti_rho [Fintype ι] (h atol : ℝ) {ρ₁ ρ₂ : ℝ} (hatol : 0 < atol)
    (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (θ g₃ g₂ : ι → ℝ) :
    rmsNormalizedError h atol ρ₂ θ g₃ g₂ ≤ rmsNormalizedError h atol ρ₁ θ g₃ g₂ := by
  rw [rmsNormalizedError_def, rmsNormalizedError_def]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← sq_abs (scaledErrorComponent h atol ρ₂ θ g₃ g₂ i),
    ← sq_abs (scaledErrorComponent h atol ρ₁ θ g₃ g₂ i)]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_scaledErrorComponent_anti_rho h atol hatol hρ₁ hρ θ g₃ g₂ i) 2

/-- Strict positivity of `rmsNormalizedError` whenever `h ≠ 0`, `0 < atol`, `0 ≤ ρ`, and
`g₃` differs from `g₂` on at least one coordinate. -/
theorem rmsNormalizedError_pos_of_exists_ne [Fintype ι] {h atol ρ : ℝ} {θ g₃ g₂ : ι → ℝ}
    (hh : h ≠ 0) (hatol : 0 < atol) (hρ : 0 ≤ ρ) (hne : ∃ i : ι, g₃ i ≠ g₂ i) :
    0 < rmsNormalizedError h atol ρ θ g₃ g₂ := by
  rcases hne with ⟨i₀, hi₀⟩
  have : Nonempty ι := ⟨i₀⟩
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hden : 0 < atol + ρ * |θ i₀| :=
    add_pos_of_pos_of_nonneg hatol (mul_nonneg hρ (abs_nonneg _))
  have hcomp_ne : scaledErrorComponent h atol ρ θ g₃ g₂ i₀ ≠ 0 :=
    div_ne_zero (mul_ne_zero hh (sub_ne_zero.mpr hi₀)) hden.ne'
  have hterm_pos : 0 < (scaledErrorComponent h atol ρ θ g₃ g₂ i₀) ^ 2 :=
    sq_pos_of_ne_zero hcomp_ne
  have hsum_pos : 0 < ∑ i : ι, (scaledErrorComponent h atol ρ θ g₃ g₂ i) ^ 2 :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  rw [rmsNormalizedError_def]
  exact Real.sqrt_pos.mpr (div_pos hsum_pos hcard)

/-- Upper bound on `rmsNormalizedError` from a uniform coordinatewise bound
`|scaledErrorComponent h atol ρ θ g₃ g₂ i| ≤ M` (`0 ≤ M`, `[Nonempty ι]`). -/
theorem rmsNormalizedError_le_of_forall_abs_le [Fintype ι] [Nonempty ι]
    {h atol ρ M : ℝ} {θ g₃ g₂ : ι → ℝ} (hM : 0 ≤ M)
    (hbound : ∀ i : ι, |scaledErrorComponent h atol ρ θ g₃ g₂ i| ≤ M) :
    rmsNormalizedError h atol ρ θ g₃ g₂ ≤ M := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [rmsNormalizedError_def]
  refine (Real.sqrt_le_iff.mpr ⟨hM, ?_⟩)
  rw [div_le_iff₀ hcard]
  calc
    ∑ i : ι, (scaledErrorComponent h atol ρ θ g₃ g₂ i) ^ 2
        ≤ ∑ _i : ι, M ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbound i) 2
    _ = M ^ 2 * (Fintype.card ι : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Step-size growth factor `φ(err) = min(max(0.9 * err^(-1/3), 0.5), 2.0)`
(Section 2, Equation (2) `\label{eq:controller}`). -/
noncomputable def growthFactor (err : ℝ) : ℝ :=
  min (max ((9 / 10 : ℝ) * err ^ (-(1 / 3 : ℝ))) (1 / 2 : ℝ)) (2 : ℝ)

/-- Definitional unfolding of `growthFactor`. -/
theorem growthFactor_def (err : ℝ) :
    growthFactor err =
      min (max ((9 / 10 : ℝ) * err ^ (-(1 / 3 : ℝ))) (1 / 2 : ℝ)) (2 : ℝ) := by rfl

/-- The growth factor `growthFactor err` is always bounded below by `1 / 2 = 0.5`. -/
theorem one_half_le_growthFactor (err : ℝ) : (1 / 2 : ℝ) ≤ growthFactor err := by
  rw [growthFactor_def]
  exact le_min (le_max_right _ _) (by norm_num)

/-- The growth factor `growthFactor err` is always bounded above by `2 = 2.0`. -/
theorem growthFactor_le_two (err : ℝ) : growthFactor err ≤ 2 := by
  rw [growthFactor_def]
  exact min_le_right _ _

/-- Interval clamping `clip(x, [0.1 * lr, hmax]) = min (max x (0.1 * lr)) hmax`
(Section 2, Equation (2) `\label{eq:controller}`). -/
noncomputable def clipStep (lr hmax x : ℝ) : ℝ :=
  min (max x ((1 / 10 : ℝ) * lr)) hmax

/-- Definitional unfolding of `clipStep`. -/
theorem clipStep_def (lr hmax x : ℝ) :
    clipStep lr hmax x = min (max x ((1 / 10 : ℝ) * lr)) hmax := by rfl

/-- Upper bound `clipStep lr hmax x ≤ hmax`. -/
theorem clipStep_le_hmax (lr hmax x : ℝ) : clipStep lr hmax x ≤ hmax := by
  rw [clipStep_def]
  exact min_le_right _ _

/-- Lower bound `0.1 * lr ≤ clipStep lr hmax x` whenever `0.1 * lr ≤ hmax`. -/
theorem tenth_lr_le_clipStep {lr hmax : ℝ} (hmax_ge : (1 / 10 : ℝ) * lr ≤ hmax) (x : ℝ) :
    (1 / 10 : ℝ) * lr ≤ clipStep lr hmax x := by
  rw [clipStep_def]
  exact le_min (le_max_right _ _) hmax_ge

/-- When `0.1 * lr ≤ x`, the lower clamp `(1 / 10) * lr` is inactive and
`clipStep lr hmax x = min x hmax`. -/
theorem clipStep_eq_min_of_tenth_lr_le {lr hmax x : ℝ} (hx : (1 / 10 : ℝ) * lr ≤ x) :
    clipStep lr hmax x = min x hmax := by
  rw [clipStep_def, max_eq_left hx]

/-- Single-step controller update `h ← clip(h * φ(err), [0.1 * lr, hmax])`
(Section 2, Equation (2) `\label{eq:controller}`). -/
noncomputable def controllerNextStep (lr hmax h err : ℝ) : ℝ :=
  clipStep lr hmax (h * growthFactor err)

/-- Definitional unfolding of `controllerNextStep`. -/
theorem controllerNextStep_def (lr hmax h err : ℝ) :
    controllerNextStep lr hmax h err = clipStep lr hmax (h * growthFactor err) := by rfl

/-- Upper bound `controllerNextStep lr hmax h err ≤ hmax`. -/
theorem controllerNextStep_le_hmax (lr hmax h err : ℝ) :
    controllerNextStep lr hmax h err ≤ hmax :=
  clipStep_le_hmax lr hmax _

/-- Lower bound `0.1 * lr ≤ controllerNextStep lr hmax h err` whenever `0.1 * lr ≤ hmax`. -/
theorem tenth_lr_le_controllerNextStep {lr hmax : ℝ} (hmax_ge : (1 / 10 : ℝ) * lr ≤ hmax)
    (h err : ℝ) :
    (1 / 10 : ℝ) * lr ≤ controllerNextStep lr hmax h err :=
  tenth_lr_le_clipStep hmax_ge _

/-! ### As-Designed `AdaptiveEmbeddedRK3Optimizer` Step and Rollout -/

/-- The third-order Bogacki–Shampine averaged gradient `g₃` evaluated at state `st` and step size
`h` for a gradient field `grad : (ι → ℝ) → (ι → ℝ)` (Section 2, Equation (1)). -/
noncomputable def rk3AdamGrad3 (grad : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (st : AdamState ι) : ι → ℝ :=
  let k₁ := bsStage1 grad st.params
  let k₂ := bsStage2 grad h st.params k₁
  let k₃ := bsStage3 grad h st.params k₂
  rk3AveragedGrad k₁ k₂ k₃

/-- Definitional unfolding of `rk3AdamGrad3`. -/
theorem rk3AdamGrad3_def (grad : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (st : AdamState ι) :
    rk3AdamGrad3 grad h st =
      let k₁ := bsStage1 grad st.params
      let k₂ := bsStage2 grad h st.params k₁
      let k₃ := bsStage3 grad h st.params k₂
      rk3AveragedGrad k₁ k₂ k₃ := by rfl

/-- **Cause 3 post-step point discrepancy** (Section 5, "3. Inconsistent estimate"):
the post-Adam parameter point `(adamStep { cfg with lr := h } st g₃).params` where `k₄` is
evaluated differs coordinatewise from the raw Bogacki–Shampine fourth stage
`bogackiShampineTableau.explicitStages (-grad) h st.params 3 = st.params - h • g₃` by
`h * (g₃ i - m̂_i / (√v̂_i + ε))`. -/
theorem adamPostStep_sub_rawRK3_explicitStage3 (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (h : ℝ) (st : AdamState ι) (i : ι) :
    let g₃ := rk3AdamGrad3 grad h st
    let st' := adamStep { cfg with lr := h } st g₃
    st'.params i - bogackiShampineTableau.explicitStages (-grad) h st.params 3 i =
      h * (g₃ i - adamFirstMomentHat cfg st' i /
        (Real.sqrt (adamSecondMomentHat cfg st' i) + cfg.eps)) := by
  dsimp only
  rw [bogackiShampineTableau_explicitStages_neg_grad_three, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, ← rk3AdamGrad3_def]
  have hdisp := adamPreconditioned_vs_rawRK3_displacement cfg h st (rk3AdamGrad3 grad h st) i
  dsimp only at hdisp
  linarith

/-- The embedded second-order Bogacki–Shampine gradient combination `g₂` evaluated in
`AdaptiveEmbeddedRK3Optimizer`, where the fourth stage `k₄` is evaluated at the post-Adam
parameter point `(adamStep { cfg with lr := h } st g₃).params` (Section 2 and Section 5). -/
noncomputable def rk3AdamGrad2 (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ)) (h : ℝ)
    (st : AdamState ι) : ι → ℝ :=
  let k₁ := bsStage1 grad st.params
  let k₂ := bsStage2 grad h st.params k₁
  let k₃ := bsStage3 grad h st.params k₂
  let g₃ := rk3AveragedGrad k₁ k₂ k₃
  let st' := adamStep { cfg with lr := h } st g₃
  let k₄ := grad st'.params
  rk2EmbeddedGrad k₁ k₂ k₃ k₄

/-- Definitional unfolding of `rk3AdamGrad2`. -/
theorem rk3AdamGrad2_def (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ)) (h : ℝ)
    (st : AdamState ι) :
    rk3AdamGrad2 cfg grad h st =
      let k₁ := bsStage1 grad st.params
      let k₂ := bsStage2 grad h st.params k₁
      let k₃ := bsStage3 grad h st.params k₂
      let g₃ := rk3AveragedGrad k₁ k₂ k₃
      let st' := adamStep { cfg with lr := h } st g₃
      let k₄ := grad st'.params
      rk2EmbeddedGrad k₁ k₂ k₃ k₄ := by rfl

/-- Normalized RMS error signal `err_t` computed by `AdaptiveEmbeddedRK3Optimizer` at state `st`,
step size `h`, absolute tolerance `atol`, and relative tolerance `ρ` (Section 2). -/
noncomputable def rk3AdamNormalizedError [Fintype ι] (cfg : AdamParams)
    (grad : (ι → ℝ) → (ι → ℝ)) (atol ρ h : ℝ) (st : AdamState ι) : ℝ :=
  rmsNormalizedError h atol ρ st.params (rk3AdamGrad3 grad h st) (rk3AdamGrad2 cfg grad h st)

/-- Definitional unfolding of `rk3AdamNormalizedError`. -/
theorem rk3AdamNormalizedError_def [Fintype ι] (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (atol ρ h : ℝ) (st : AdamState ι) :
    rk3AdamNormalizedError cfg grad atol ρ h st =
      rmsNormalizedError h atol ρ st.params
        (rk3AdamGrad3 grad h st) (rk3AdamGrad2 cfg grad h st) := by rfl

/-- Monotonicity of `rk3AdamNormalizedError` with respect to the relative tolerance `ρ`: for
`0 < atol` and `0 ≤ ρ₁ ≤ ρ₂`, `rk3AdamNormalizedError cfg grad atol ρ₂ h st ≤
rk3AdamNormalizedError cfg grad atol ρ₁ h st`. -/
theorem rk3AdamNormalizedError_anti_rho [Fintype ι] (cfg : AdamParams)
    (grad : (ι → ℝ) → (ι → ℝ)) (atol : ℝ) {ρ₁ ρ₂ : ℝ} (hatol : 0 < atol) (hρ₁ : 0 ≤ ρ₁)
    (hρ : ρ₁ ≤ ρ₂) (h : ℝ) (st : AdamState ι) :
    rk3AdamNormalizedError cfg grad atol ρ₂ h st ≤
      rk3AdamNormalizedError cfg grad atol ρ₁ h st :=
  rmsNormalizedError_anti_rho h atol hatol hρ₁ hρ st.params _ _

/-- Single step of the as-designed `AdaptiveEmbeddedRK3Optimizer` (Section 2): always accepts the
Adam-preconditioned update driven by `g₃ = rk3AdamGrad3 grad h st` at step size `h`, and updates
the next step size via `controllerNextStep cfg.lr hmax h err`. -/
noncomputable def rk3AdamStep [Fintype ι] (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) (state : AdamState ι × ℝ) : AdamState ι × ℝ :=
  let st := state.1
  let h := state.2
  let g₃ := rk3AdamGrad3 grad h st
  let st' := adamStep { cfg with lr := h } st g₃
  let err := rk3AdamNormalizedError cfg grad atol ρ h st
  let h' := controllerNextStep cfg.lr hmax h err
  (st', h')

/-- Definitional unfolding of `rk3AdamStep`. -/
theorem rk3AdamStep_def [Fintype ι] (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) (state : AdamState ι × ℝ) :
    rk3AdamStep cfg grad hmax atol ρ state =
      (adamStep { cfg with lr := state.2 } state.1 (rk3AdamGrad3 grad state.2 state.1),
        controllerNextStep cfg.lr hmax state.2
          (rk3AdamNormalizedError cfg grad atol ρ state.2 state.1)) := by rfl

@[simp, grind =]
theorem rk3AdamStep_fst [Fintype ι] (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) (state : AdamState ι × ℝ) :
    (rk3AdamStep cfg grad hmax atol ρ state).1 =
      adamStep { cfg with lr := state.2 } state.1 (rk3AdamGrad3 grad state.2 state.1) := by rfl

@[simp, grind =]
theorem rk3AdamStep_snd [Fintype ι] (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) (state : AdamState ι × ℝ) :
    (rk3AdamStep cfg grad hmax atol ρ state).2 =
      controllerNextStep cfg.lr hmax state.2
        (rk3AdamNormalizedError cfg grad atol ρ state.2 state.1) := by rfl

/-- `n`-step rollout of the as-designed `AdaptiveEmbeddedRK3Optimizer` along a step-indexed
gradient sequence `grad : ℕ → (ι → ℝ) → (ι → ℝ)` (covering both stochastic minibatch training in
Section 3 and autonomous full-batch training `fun _ ↦ grad_full` in Section 4). -/
noncomputable def rk3AdamRollout [Fintype ι] (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ) :
    ℕ → AdamState ι × ℝ → AdamState ι × ℝ
  | 0, state => state
  | n + 1, state =>
    rk3AdamStep cfg (grad n) hmax atol ρ (rk3AdamRollout cfg grad hmax atol ρ n state)

@[simp, grind =]
theorem rk3AdamRollout_zero [Fintype ι] (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) (state : AdamState ι × ℝ) :
    rk3AdamRollout cfg grad hmax atol ρ 0 state = state := by rfl

@[simp, grind =]
theorem rk3AdamRollout_succ [Fintype ι] (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) (n : ℕ) (state : AdamState ι × ℝ) :
    rk3AdamRollout cfg grad hmax atol ρ (n + 1) state =
      rk3AdamStep cfg (grad n) hmax atol ρ (rk3AdamRollout cfg grad hmax atol ρ n state) := by rfl

/-- Tolerance-independent fixed-schedule RK3–Adam single step advancing `(st, h)` by applying
`adamStep { cfg with lr := h } st (rk3AdamGrad3 grad h st)` and doubling `h` up to `hmax` via
`min (2 * h) hmax` (Section 5, Proposition 1). -/
noncomputable def fixedScheduleRK3AdamStep (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax : ℝ) (state : AdamState ι × ℝ) : AdamState ι × ℝ :=
  (adamStep { cfg with lr := state.2 } state.1 (rk3AdamGrad3 grad state.2 state.1),
    min (2 * state.2) hmax)

/-- Definitional unfolding of `fixedScheduleRK3AdamStep`. -/
theorem fixedScheduleRK3AdamStep_def (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax : ℝ) (state : AdamState ι × ℝ) :
    fixedScheduleRK3AdamStep cfg grad hmax state =
      (adamStep { cfg with lr := state.2 } state.1 (rk3AdamGrad3 grad state.2 state.1),
        min (2 * state.2) hmax) := by rfl

@[simp, grind =]
theorem fixedScheduleRK3AdamStep_fst (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax : ℝ) (state : AdamState ι × ℝ) :
    (fixedScheduleRK3AdamStep cfg grad hmax state).1 =
      adamStep { cfg with lr := state.2 } state.1 (rk3AdamGrad3 grad state.2 state.1) := by rfl

@[simp, grind =]
theorem fixedScheduleRK3AdamStep_snd (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax : ℝ) (state : AdamState ι × ℝ) :
    (fixedScheduleRK3AdamStep cfg grad hmax state).2 = min (2 * state.2) hmax := by rfl

/-- `n`-step rollout of the tolerance-independent doubling-schedule RK3–Adam optimizer along a
step-indexed gradient sequence `grad : ℕ → (ι → ℝ) → (ι → ℝ)`. -/
noncomputable def fixedScheduleRK3AdamRollout (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (hmax : ℝ) :
    ℕ → AdamState ι × ℝ → AdamState ι × ℝ
  | 0, state => state
  | n + 1, state =>
    fixedScheduleRK3AdamStep cfg (grad n) hmax (fixedScheduleRK3AdamRollout cfg grad hmax n state)

@[simp, grind =]
theorem fixedScheduleRK3AdamRollout_zero (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (hmax : ℝ) (state : AdamState ι × ℝ) :
    fixedScheduleRK3AdamRollout cfg grad hmax 0 state = state := by rfl

@[simp, grind =]
theorem fixedScheduleRK3AdamRollout_succ (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (hmax : ℝ) (n : ℕ) (state : AdamState ι × ℝ) :
    fixedScheduleRK3AdamRollout cfg grad hmax (n + 1) state =
      fixedScheduleRK3AdamStep cfg (grad n) hmax
        (fixedScheduleRK3AdamRollout cfg grad hmax n state) := by rfl

end Controller

end Papers.arxiv_2607_14516
