module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stone Yao, Vipin Kumar, Roberto Guglielmi,
   "Physics Informed Neural Networks for Nonlinear Delay Differential Equations", arXiv:2607.00380,
   https://arxiv.org/abs/2607.00380. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.Halanay
public import Papers.arxiv_2607_00380.Segmentation

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Coupled 2D DDE Benchmark, Halanay Exponential Contraction, and Segmented Trial-PINN

This module formalizes **Example 3** (`\label{ex:coupled}`, and
`\label{tab:training_results_5}`) from Yao, Kumar, and Guglielmi (`arXiv:2607.00380`, Section 3):
1. **Coupled 2D DDE (`\eqref{DDE-3}`)**: models `z = (u, v)` on `EuclideanSpace ℝ (Fin 2)` via
   `coupledField α β γ δ η κ t x y`, proving joint continuity, spatial Lipschitzness
   (`max |α| |η|`), `ODE.IsStepLipschitzOn`, and well-posedness of `coupledSol`/`coupledPaperSol`.
2. **Halanay contraction**: cancels sinusoidal forcing in `z₁ - z₂` and applies
   `ODE.halanay_classical_Icc` when `max |β| |δ| < min α η` (`0.6 < 0.8`), proving exponential
   contraction, `z₁ t - z₂ t → 0`, and `0.09 < coupledPaperHalanayRate ≤ 0.2`.
3. **Segmented Trial-PINN & multi-output RMSE**: instantiates `coupledPartition` (`K = 20`, width
   `1 < 1.5 = τ`), proves delay-gradient decoupling, parameter counts (`361`/`722`/`14440`, `372`,
   `1321`/`1342`, `1741`/`1762`), zero loss and `IsMinOn` optimality of `coupledPaperSol`, and
   `ddeMultiRMSE^2 = (RMSE_u^2 + RMSE_v^2) / 2`.

## Main declarations
- **System & well-posedness**: `coupledAlpha`, `coupledBeta`, `coupledGamma`, `coupledDelta`,
  `coupledEta`, `coupledKappa`, `coupledDelay`, `coupledHorizon`, `coupledDelay_pos`,
  `coupledHorizon_pos`, `coupledField`, `coupledPaperField`, `coupledPaperHistory`,
  `continuous_coupledPaperHistory`, `continuousOn_coupledPaperHistory`, `continuous_coupledField`,
  `coupledField_lipschitz_state`, `isStepLipschitzOn_coupledField`, `isStepLipschitz_coupledField`,
  `coupledSol`, `hasDerivAt_coupledField_iff_coords`, `isConstantDelaySolOn_coupledSol`,
  `isGlobalConstantDelaySol_coupledSol`, `existsUnique_coupledSol`,
  `existsUnique_global_coupledSol`, `coupledPaperSol`, `isConstantDelaySolOn_coupledPaperSol`,
  `isGlobalConstantDelaySol_coupledPaperSol`, `existsUnique_coupledPaperSol`.
- **Halanay contraction**: `halanay_contraction_coupledField_Icc`,
  `halanay_contraction_coupledField`, `halanay_norm_contraction_coupledField`,
  `tendsto_sub_zero_coupledField`, `coupled_halanay_condition`, `coupledPaperHalanayRate_pos`,
  `coupledPaperHalanayRate_bounds`, `halanay_contraction_coupledPaperField`,
  `tendsto_sub_coupledPaperSol_zero`, `exists_halanay_contraction_coupledPaperField_witness`.
- **Segmented PINN & metrics**: `coupledPartition`, `coupledPartition_segWidth`,
  `coupledPartition_segWidth_lt_delay`, `coupledPartition_delay_decoupling`, `coupledDualMLP`,
  `contDiff_coupledDualMLP`, `differentiable_coupledDualMLP`, `continuous_coupledDualMLP`,
  `contDiffOn_coupledDualTrialSolution_Ioi`, `coupledSegSubnet_paramCount`,
  `coupledPINN1_paramCount`, `coupledPINN2_paramCount`, `coupledPINN3_paramCount`,
  `exists_coupledPaperArchitectures`, `coupledDDEWeight`, `coupledHistWeight`,
  `coupledBCWeight`, `ddeCollocationLoss_coupledField_eq`, `totalDDEPINNLoss_coupled_eq_zero`,
  `isMinOn_totalDDEPINNLoss_coupled`, `totalDDEPINNLoss_coupled_nonseg_eq_pinnLoss`,
  `exists_isMinOn_totalDDEPINNLoss_coupled_witness`, `ddeMultiRMSE_coupled_sq_eq_mean_sq`,
  `ddeMultiRMSE_coupled_eq_sqrt_norm_sq`, `ddeMAE_le_ddeRMSE_coupled_coords`,
  `exists_ddeMultiRMSE_coupled_witness`.

## Source correspondence
- `\label{ex:coupled}` & `\label{DDE-3}`: `coupledField`, `coupledPaperHistory`,
  `coupledAlpha`–`coupledHorizon`, `isStepLipschitzOn_coupledField`, `coupledSol`,
  `coupledPaperSol`, `halanay_contraction_coupledField`, `coupledPaperHalanayRate_pos`.
- Section 3 (`[0, 20]`, `K = 20`, `N_f = 1000`, `N_h = 1500`, dual subnetworks, loss weights
  `1.5`, `1`, `2`, baselines `PINN-1`–`PINN-3`):
  `coupledPartition`, `coupledPartition_delay_decoupling`, `coupledDualMLP`,
  `coupledSegSubnet_paramCount`, `coupledPINN1_paramCount`, `coupledPINN2_paramCount`,
  `coupledPINN3_paramCount`, `totalDDEPINNLoss_coupled_eq_zero`, `isMinOn_totalDDEPINNLoss_coupled`,
  `ddeMultiRMSE_coupled_sq_eq_mean_sq`.

## Formalization Notes
None.
-/

@[expose] public section

namespace SegmentedTrialPINN

open NeuralNetwork

/-! ### 1. Coupled 2D DDE Vector Field, Paper Parameters, and Well-Posedness -/

section CoupledParameters
/-- First-component damping parameter `α = 0.8` of the coupled 2D DDE system. -/
noncomputable def coupledAlpha : ℝ := 4 / 5
lemma coupledAlpha_def : coupledAlpha = 4 / 5 := rfl
/-- Delayed cross-coupling parameter `β = 0.6` of the coupled 2D DDE system. -/
noncomputable def coupledBeta : ℝ := 3 / 5
lemma coupledBeta_def : coupledBeta = 3 / 5 := rfl
/-- First-component sinusoidal forcing amplitude `γ = 1` of the coupled 2D DDE system. -/
noncomputable def coupledGamma : ℝ := 1
lemma coupledGamma_def : coupledGamma = 1 := rfl
/-- Delayed cross-coupling parameter `δ = 0.5` of the coupled 2D DDE system. -/
noncomputable def coupledDelta : ℝ := 1 / 2
lemma coupledDelta_def : coupledDelta = 1 / 2 := rfl
/-- Second-component damping parameter `η = 0.9` of the coupled 2D DDE system. -/
noncomputable def coupledEta : ℝ := 9 / 10
lemma coupledEta_def : coupledEta = 9 / 10 := rfl
/-- Second-component cosine forcing amplitude `κ = 0.8` of the coupled 2D DDE system. -/
noncomputable def coupledKappa : ℝ := 4 / 5
lemma coupledKappa_def : coupledKappa = 4 / 5 := rfl
/-- Constant delay `τ = 1.5` of the coupled 2D DDE system. -/
noncomputable def coupledDelay : ℝ := 3 / 2
lemma coupledDelay_def : coupledDelay = 3 / 2 := rfl
/-- Terminal horizon `T = 20` of the coupled 2D DDE system. -/
noncomputable def coupledHorizon : ℝ := 20
lemma coupledHorizon_def : coupledHorizon = 20 := rfl
/-- Positivity of the benchmark delay `coupledDelay = 3 / 2 > 0`. -/
theorem coupledDelay_pos : 0 < coupledDelay := by rw [coupledDelay_def]; norm_num
/-- Positivity of the benchmark horizon `coupledHorizon = 20 > 0`. -/
theorem coupledHorizon_pos : 0 < coupledHorizon := by rw [coupledHorizon_def]; norm_num
end CoupledParameters

section CoupledVectorField
/-- Right-hand side vector field of the coupled 2D DDE on `EuclideanSpace ℝ (Fin 2)`: component
`0` (`u'`) is `-α * x 0 + β * y 1 + γ * Real.sin t` and component `1` (`v'`) is
`δ * y 0 - η * x 1 + κ * Real.cos t`. -/
noncomputable def coupledField (α β γ δ η κ : ℝ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-α * x 0 + β * y 1 + γ * Real.sin t, δ * y 0 - η * x 1 + κ * Real.cos t]
lemma coupledField_def (α β γ δ η κ : ℝ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    coupledField α β γ δ η κ t x y =
      !₂[-α * x 0 + β * y 1 + γ * Real.sin t, δ * y 0 - η * x 1 + κ * Real.cos t] := rfl
@[simp, grind =] lemma coupledField_apply_zero (α β γ δ η κ : ℝ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    coupledField α β γ δ η κ t x y 0 = -α * x 0 + β * y 1 + γ * Real.sin t := rfl
@[simp, grind =] lemma coupledField_apply_one (α β γ δ η κ : ℝ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    coupledField α β γ δ η κ t x y 1 = δ * y 0 - η * x 1 + κ * Real.cos t := rfl

/-- Paper-parameter instantiation of `coupledField` with `(0.8, 0.6, 1, 0.5, 0.9, 0.8)`. -/
noncomputable def coupledPaperField (t : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  coupledField coupledAlpha coupledBeta coupledGamma coupledDelta coupledEta coupledKappa t x y
lemma coupledPaperField_def (t : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    coupledPaperField t x y = coupledField coupledAlpha coupledBeta coupledGamma coupledDelta
      coupledEta coupledKappa t x y := rfl
@[simp, grind =] lemma coupledPaperField_apply_zero (t : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    coupledPaperField t x y 0 =
      -coupledAlpha * x 0 + coupledBeta * y 1 + coupledGamma * Real.sin t := rfl
@[simp, grind =] lemma coupledPaperField_apply_one (t : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    coupledPaperField t x y 1 =
      coupledDelta * y 0 - coupledEta * x 1 + coupledKappa * Real.cos t := rfl

/-- Initial history `(sin t, cos t)` on `EuclideanSpace ℝ (Fin 2)` for the coupled 2D DDE. -/
noncomputable def coupledPaperHistory (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sin t, Real.cos t]
lemma coupledPaperHistory_def (t : ℝ) : coupledPaperHistory t = !₂[Real.sin t, Real.cos t] := rfl
@[simp, grind =] lemma coupledPaperHistory_apply_zero (t : ℝ) :
    coupledPaperHistory t 0 = Real.sin t := rfl
@[simp, grind =] lemma coupledPaperHistory_apply_one (t : ℝ) :
    coupledPaperHistory t 1 = Real.cos t := rfl

/-- Global continuity of `coupledPaperHistory` on `ℝ`. -/
theorem continuous_coupledPaperHistory : Continuous coupledPaperHistory := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_); fin_cases i
  · exact Real.continuous_sin
  · exact Real.continuous_cos

/-- Continuity of `coupledPaperHistory` on any subset `s : Set ℝ`. -/
theorem continuousOn_coupledPaperHistory (s : Set ℝ) : ContinuousOn coupledPaperHistory s :=
  continuous_coupledPaperHistory.continuousOn

/-- Joint continuity of `(t, x, y) ↦ coupledField α β γ δ η κ t x y`. -/
theorem continuous_coupledField (α β γ δ η κ : ℝ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      coupledField α β γ δ η κ p.1 p.2.1 p.2.2) := by
  have hx (j : Fin 2) : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) ↦ p.2.1 j) :=
    (PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp continuous_snd)
  have hy (j : Fin 2) : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) ↦ p.2.2 j) :=
    (PiLp.continuous_apply 2 _ j).comp (continuous_snd.comp continuous_snd)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_); fin_cases i
  · exact ((continuous_const.mul (hx 0)).add (continuous_const.mul (hy 1))).add
      (continuous_const.mul (Real.continuous_sin.comp continuous_fst))
  · exact ((continuous_const.mul (hy 0)).sub (continuous_const.mul (hx 1))).add
      (continuous_const.mul (Real.continuous_cos.comp continuous_fst))

/-- Global spatial Lipschitz bound in `x` with constant `max |α| |η|` for `coupledField`. -/
theorem coupledField_lipschitz_state (α β γ δ η κ t : ℝ) (v x y : EuclideanSpace ℝ (Fin 2)) :
    ‖coupledField α β γ δ η κ t x v - coupledField α β γ δ η κ t y v‖ ≤ max |α| |η| * ‖x - y‖ := by
  let L : ℝ := max |α| |η|
  have hL_nn : 0 ≤ L := le_trans (abs_nonneg α) (le_max_left |α| |η|)
  have hα_sq : α ^ 2 ≤ L ^ 2 := by
    rw [← sq_abs α]; exact (sq_le_sq₀ (abs_nonneg α) hL_nn).mpr (le_max_left |α| |η|)
  have hη_sq : η ^ 2 ≤ L ^ 2 := by
    rw [← sq_abs η]; exact (sq_le_sq₀ (abs_nonneg η) hL_nn).mpr (le_max_right |α| |η|)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL_nn (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, coupledField_apply_zero, coupledField_apply_one]
  rw [show (-α * x 0 + β * v 1 + γ * Real.sin t) - (-α * y 0 + β * v 1 + γ * Real.sin t) =
      -α * (x 0 - y 0) by ring,
    show (δ * v 0 - η * x 1 + κ * Real.cos t) - (δ * v 0 - η * y 1 + κ * Real.cos t) =
      -η * (x 1 - y 1) by ring, mul_pow, neg_sq, mul_pow, neg_sq, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hα_sq (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hη_sq (sq_nonneg _))

/-- For all `(α, β, γ, δ, η, κ)` and `S : Set ℝ`, `coupledField` is step-Lipschitz on `S`. -/
theorem isStepLipschitzOn_coupledField (α β γ δ η κ : ℝ) (S : Set ℝ) :
    ODE.IsStepLipschitzOn (coupledField α β γ δ η κ) S :=
  ODE.isStepLipschitzOn_of_lipschitz (continuous_coupledField α β γ δ η κ).continuousOn
    fun t _ v x y ↦ coupledField_lipschitz_state α β γ δ η κ t v x y

/-- Global step-Lipschitz property of `coupledField α β γ δ η κ` on `[0, ∞)`. -/
theorem isStepLipschitz_coupledField (α β γ δ η κ : ℝ) :
    ODE.IsStepLipschitz (coupledField α β γ δ η κ) :=
  isStepLipschitzOn_coupledField α β γ δ η κ (Set.Ici 0)
end CoupledVectorField

section CoupledWellPosedness
/-- Canonical method-of-steps solution of the coupled 2D DDE on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coupledSol (α β γ δ η κ τ : ℝ) (h : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ℝ → EuclideanSpace ℝ (Fin 2) :=
  ODE.constantDelaySol τ (coupledField α β γ δ η κ) h
lemma coupledSol_def (α β γ δ η κ τ : ℝ) (h : ℝ → EuclideanSpace ℝ (Fin 2)) :
    coupledSol α β γ δ η κ τ h = ODE.constantDelaySol τ (coupledField α β γ δ η κ) h := rfl
@[simp, grind =] lemma coupledSol_of_nonpos (α β γ δ η κ τ : ℝ)
    (h : ℝ → EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : t ≤ 0) :
    coupledSol α β γ δ η κ τ h t = h t :=
  ODE.constantDelaySol_of_nonpos τ (coupledField α β γ δ η κ) h ht

/-- Coordinatewise characterization of `HasDerivAt` for solutions of `coupledField`. -/
theorem hasDerivAt_coupledField_iff_coords (α β γ δ η κ τ : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt z (coupledField α β γ δ η κ t (z t) (z (t - τ))) t ↔
      HasDerivAt (fun s ↦ z s 0) (-α * z t 0 + β * z (t - τ) 1 + γ * Real.sin t) t ∧
      HasDerivAt (fun s ↦ z s 1) (δ * z (t - τ) 0 - η * z t 1 + κ * Real.cos t) t := by
  constructor
  · intro hz
    have h0 : HasDerivAt (fun s ↦ z s 0) (coupledField α β γ δ η κ t (z t) (z (t - τ)) 0) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hz
    have h1 : HasDerivAt (fun s ↦ z s 1) (coupledField α β γ δ η κ t (z t) (z (t - τ)) 1) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hz
    rw [coupledField_apply_zero] at h0; rw [coupledField_apply_one] at h1; exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    have hpi : HasDerivAt (fun s i ↦ z s i)
        (fun i ↦ coupledField α β γ δ η κ t (z t) (z (t - τ)) i) t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact h0
      · exact h1
    exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi

/-- **Finite-horizon solvability** of `coupledField` on `[-τ, T]` for continuous `h`. -/
theorem isConstantDelaySolOn_coupledSol (α β γ δ η κ : ℝ) {τ T : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T)
    {h : ℝ → EuclideanSpace ℝ (Fin 2)} (hh : ContinuousOn h (Set.Icc (-τ) 0)) :
    ODE.IsConstantDelaySolOn τ T (coupledField α β γ δ η κ) h (coupledSol α β γ δ η κ τ h) :=
  ODE.isConstantDelaySolOn_constantDelaySol hτ hT hh
    (isStepLipschitzOn_coupledField α β γ δ η κ (Set.Icc 0 T))

/-- **Global solvability** of `coupledField` on `[-τ, ∞)` for `0 < τ` and continuous `h`. -/
theorem isGlobalConstantDelaySol_coupledSol (α β γ δ η κ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {h : ℝ → EuclideanSpace ℝ (Fin 2)} (hh : ContinuousOn h (Set.Icc (-τ) 0)) :
    ODE.IsGlobalConstantDelaySol τ (coupledField α β γ δ η κ) h (coupledSol α β γ δ η κ τ h) :=
  ODE.isGlobalConstantDelaySol_constantDelaySol hτ hh
    (isStepLipschitzOn_coupledField α β γ δ η κ (Set.Ici 0))

/-- **Finite-horizon existence and uniqueness** for `coupledField` on `[-τ, T]`. -/
theorem existsUnique_coupledSol (α β γ δ η κ : ℝ) {τ T : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T)
    {h : ℝ → EuclideanSpace ℝ (Fin 2)} (hh : ContinuousOn h (Set.Icc (-τ) 0)) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 2),
      ODE.IsConstantDelaySolOn τ T (coupledField α β γ δ η κ) h u ∧
      ∀ v, ODE.IsConstantDelaySolOn τ T (coupledField α β γ δ η κ) h v →
        Set.EqOn v u (Set.Icc (-τ) T) :=
  ODE.existsUnique_isConstantDelaySolOn hτ hT hh
    (isStepLipschitzOn_coupledField α β γ δ η κ (Set.Icc 0 T))

/-- **Global existence and uniqueness** for `coupledField` on `[-τ, ∞)`. -/
theorem existsUnique_global_coupledSol (α β γ δ η κ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {h : ℝ → EuclideanSpace ℝ (Fin 2)} (hh : ContinuousOn h (Set.Icc (-τ) 0)) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 2),
      ODE.IsGlobalConstantDelaySol τ (coupledField α β γ δ η κ) h u ∧
      ∀ v, ODE.IsGlobalConstantDelaySol τ (coupledField α β γ δ η κ) h v →
        Set.EqOn v u (Set.Ici (-τ)) :=
  ODE.existsUnique_isGlobalConstantDelaySol hτ hh
    (isStepLipschitzOn_coupledField α β γ δ η κ (Set.Ici 0))

/-- Canonical benchmark solution of the coupled 2D DDE (`τ = 1.5`, `coupledPaperHistory`). -/
noncomputable def coupledPaperSol : ℝ → EuclideanSpace ℝ (Fin 2) :=
  coupledSol coupledAlpha coupledBeta coupledGamma coupledDelta coupledEta coupledKappa
    coupledDelay coupledPaperHistory
lemma coupledPaperSol_def :
    coupledPaperSol = coupledSol coupledAlpha coupledBeta coupledGamma coupledDelta coupledEta
      coupledKappa coupledDelay coupledPaperHistory := rfl

/-- `coupledPaperSol` is a finite-horizon constant-delay solution on `[-1.5, 20]`. -/
theorem isConstantDelaySolOn_coupledPaperSol :
    ODE.IsConstantDelaySolOn coupledDelay coupledHorizon coupledPaperField
      coupledPaperHistory coupledPaperSol :=
  isConstantDelaySolOn_coupledSol coupledAlpha coupledBeta coupledGamma coupledDelta
    coupledEta coupledKappa coupledDelay_pos coupledHorizon_pos.le
    (continuousOn_coupledPaperHistory _)

/-- `coupledPaperSol` is a global constant-delay solution on `[-1.5, ∞)`. -/
theorem isGlobalConstantDelaySol_coupledPaperSol :
    ODE.IsGlobalConstantDelaySol coupledDelay coupledPaperField
      coupledPaperHistory coupledPaperSol :=
  isGlobalConstantDelaySol_coupledSol coupledAlpha coupledBeta coupledGamma coupledDelta
    coupledEta coupledKappa coupledDelay_pos (continuousOn_coupledPaperHistory _)

/-- Finite-horizon uniqueness for the coupled 2D DDE benchmark on `[-1.5, 20]`. -/
theorem existsUnique_coupledPaperSol :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 2),
      ODE.IsConstantDelaySolOn coupledDelay coupledHorizon coupledPaperField
        coupledPaperHistory u ∧
      ∀ v, ODE.IsConstantDelaySolOn coupledDelay coupledHorizon coupledPaperField
          coupledPaperHistory v → Set.EqOn v u (Set.Icc (-coupledDelay) coupledHorizon) :=
  existsUnique_coupledSol coupledAlpha coupledBeta coupledGamma coupledDelta coupledEta
    coupledKappa coupledDelay_pos coupledHorizon_pos.le (continuousOn_coupledPaperHistory _)
end CoupledWellPosedness

/-! ### 2. Halanay Exponential Contraction and Dissipative Stability -/

section HalanayHelpers
private lemma hasDerivWithinAt_Ici_of_Ico {φ φ' : ℝ → ℝ} {T : ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 T)) (hd : ContinuousOn φ' (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt φ (φ' t) t) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt φ (φ' t) (Set.Ici t) t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hT : 0 < T := ht.2
    have htend : Filter.Tendsto φ' (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ' 0)) :=
      (hd 0 ⟨le_rfl, hT.le⟩).mono_left <| nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsGT hT) fun _ hs ↦ ⟨hs.1.le, hs.2.le⟩)
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hdiff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by ext x; simp [lt_iff_le_and_ne]
    rw [hdiff]; rw [Metric.tendsto_nhdsWithin_nhds] at htend ⊢
    intro ε hε; obtain ⟨δ, hδ, hball⟩ := htend ε hε
    refine ⟨min δ T, lt_min hδ hT, fun s hs_pos hs_dist ↦ ?_⟩
    have hs0 : 0 < s := hs_pos
    have hs_lt_min : s < min δ T := by simpa [Real.dist_eq, abs_of_pos hs0] using hs_dist
    have hsT : s ≤ T := (hs_lt_min.trans_le (min_le_right _ _)).le
    obtain ⟨c, hc_mem, hc_slope⟩ := exists_hasDerivAt_eq_slope φ φ' hs0
      (hcont.mono (Set.Icc_subset_Icc_right hsT)) fun c hc ↦ hderiv c ⟨hc.1, hc.2.trans_le hsT⟩
    rw [slope_def_field, ← hc_slope]
    refine hball hc_mem.1 ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
    exact hc_mem.2.trans (hs_lt_min.trans_le (min_le_left _ _))
  · exact (hderiv t ⟨ht_pos, ht.2⟩).hasDerivWithinAt

private lemma eventually_abs_le_of_hasDerivWithinAt {φ : ℝ → ℝ} {φ' t M B : ℝ}
    (hw : HasDerivWithinAt φ φ' (Set.Ici t) t) (hM : |φ t| ≤ M)
    (hact : |φ t| = M → (if 0 < φ t then φ' else if φ t < 0 then -φ' else |φ'|) < B) :
    ∀ᶠ y in nhdsWithin t (Set.Ioi t), |φ y| ≤ M + B * (y - t) := by
  by_cases hltM : |φ t| < M
  · have hcont : ContinuousWithinAt (fun y ↦ |φ y| - (M + B * (y - t))) (Set.Ioi t) t :=
      (continuous_abs.continuousAt.comp_continuousWithinAt
        (hw.continuousWithinAt.mono Set.Ioi_subset_Ici_self)).sub
        (continuousWithinAt_const.add (continuousWithinAt_const.mul
          (continuousWithinAt_id.sub continuousWithinAt_const)))
    filter_upwards [hcont.eventually (gt_mem_nhds (by simp [hltM] :
      |φ t| - (M + B * (t - t)) < 0))] with y hy; linarith
  · have heqM : |φ t| = M := le_antisymm hM (not_lt.mp hltM)
    have hdB := hact heqM
    have hslope : Filter.Tendsto (slope φ t) (nhdsWithin t (Set.Ioi t)) (nhds φ') :=
      (hasDerivWithinAt_iff_tendsto_slope' (fun h : t ∈ Set.Ioi t ↦ lt_irrefl t h)).mp
        (hw.mono Set.Ioi_subset_Ici_self)
    rcases lt_trichotomy (φ t) 0 with hneg | hzero | hpos
    · have hB : -φ' < B := by simpa [not_lt_of_gt hneg, hneg] using hdB
      filter_upwards [(hw.continuousWithinAt.mono Set.Ioi_subset_Ici_self).eventually
        (gt_mem_nhds hneg), hslope.eventually (lt_mem_nhds (by linarith : -B < φ')),
        self_mem_nhdsWithin] with y hy_neg hy_sl (hty : t < y)
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hty)] at hy_sl
      rw [abs_of_neg hy_neg, ← heqM, abs_of_neg hneg]; linarith
    · have hB : |φ'| < B := by simpa [hzero] using hdB
      filter_upwards [(continuous_abs.tendsto φ' |>.comp hslope).eventually (gt_mem_nhds hB),
        self_mem_nhdsWithin] with y hy_sl (hty : t < y)
      dsimp only [Function.comp_def] at hy_sl
      have hpos_sub : 0 < y - t := sub_pos.mpr hty
      rw [slope_def_field, hzero, sub_zero, abs_div, abs_of_pos hpos_sub,
        div_lt_iff₀ hpos_sub] at hy_sl
      rw [← heqM, hzero, abs_zero, zero_add]; exact hy_sl.le
    · have hB : φ' < B := by simpa [hpos] using hdB
      filter_upwards [(hw.continuousWithinAt.mono Set.Ioi_subset_Ici_self).eventually
        (lt_mem_nhds hpos), hslope.eventually (gt_mem_nhds hB),
        self_mem_nhdsWithin] with y hy_pos hy_sl (hty : t < y)
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hty)] at hy_sl
      rw [abs_of_pos hy_pos, ← heqM, abs_of_pos hpos]; linarith

private lemma upperRightDini_max_abs_le {w₀ w₁ : ℝ → ℝ} {w₀' w₁' t C : ℝ}
    (hw₀ : HasDerivWithinAt w₀ w₀' (Set.Ici t) t) (hw₁ : HasDerivWithinAt w₁ w₁' (Set.Ici t) t)
    (hact₀ : |w₀ t| = max |w₀ t| |w₁ t| →
      (if 0 < w₀ t then w₀' else if w₀ t < 0 then -w₀' else |w₀'|) ≤ C)
    (hact₁ : |w₁ t| = max |w₀ t| |w₁ t| →
      (if 0 < w₁ t then w₁' else if w₁ t < 0 then -w₁' else |w₁'|) ≤ C) :
    Real.upperRightDini (fun s ↦ max |w₀ s| |w₁ s|) t ≤ (C : EReal) := by
  have hB : ∀ ε : ℝ, 0 < ε →
      Real.upperRightDini (fun s ↦ max |w₀ s| |w₁ s|) t ≤ ((C + ε : ℝ) : EReal) := fun ε hε ↦ by
    rw [Real.upperRightDini_def]; refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_abs_le_of_hasDerivWithinAt hw₀ (le_max_left _ _)
      fun h ↦ (hact₀ h).trans_lt (lt_add_of_pos_right C hε),
      eventually_abs_le_of_hasDerivWithinAt hw₁ (le_max_right _ _)
      fun h ↦ (hact₁ h).trans_lt (lt_add_of_pos_right C hε),
      self_mem_nhdsWithin] with y hy₀ hy₁ (hty : t < y)
    rw [EReal.coe_le_coe_iff, slope_def_field, div_le_iff₀ (sub_pos.mpr hty)]
    linarith [max_le hy₀ hy₁]
  induction hval : Real.upperRightDini (fun s ↦ max |w₀ s| |w₁ s|) t using EReal.rec with
  | bot => exact bot_le
  | coe r =>
    rw [EReal.coe_le_coe_iff]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h := hB ε hε; rwa [hval, EReal.coe_le_coe_iff] at h
  | top =>
    have h := hB 1 zero_lt_one; rw [hval] at h
    exact absurd h (not_le_of_gt (EReal.coe_lt_top (C + 1)))

private lemma signedDeriv_le_of_eq {c y w w' a M b S : ℝ}
    (hw' : w' = -c * w + y) (hac : a ≤ c) (hwM : |w| = M) (hy : |y| ≤ b * S) :
    (if 0 < w then w' else if w < 0 then -w' else |w'|) ≤ -a * M + b * S := by
  have hy_le : y ≤ b * S := (le_abs_self y).trans hy
  have hny_le : -y ≤ b * S := (neg_le_abs y).trans hy
  have hM_nn : 0 ≤ M := hwM ▸ abs_nonneg w
  split_ifs with hpos hneg
  · have hcw : -c * w = -c * M := by rw [← hwM, abs_of_pos hpos]
    linarith [mul_le_mul_of_nonneg_right (neg_le_neg hac) hM_nn]
  · have hcw : c * w = -c * M := by rw [← hwM, abs_of_neg hneg]; ring
    linarith [mul_le_mul_of_nonneg_right (neg_le_neg hac) hM_nn]
  · have hw0 : w = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    have hM0 : M = 0 := by rw [← hwM, hw0, abs_zero]
    rw [hw', hw0, mul_zero, zero_add, hM0, mul_zero, zero_add]; exact hy
end HalanayHelpers

section HalanayContraction
/-- **Finite-horizon Halanay exponential contraction** for two `coupledField` solutions `z₁, z₂`
sharing parameters `(α, β, γ, δ, η, κ)` and delay `τ ≥ 0` when `max |β| |δ| < min α η`. -/
theorem halanay_contraction_coupledField_Icc {α β γ δ η κ τ T : ℝ}
    (hτ : 0 ≤ τ) (hba : max |β| |δ| < min α η) {h₁ h₂ z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz₁ : ODE.IsConstantDelaySolOn τ T (coupledField α β γ δ η κ) h₁ z₁)
    (hz₂ : ODE.IsConstantDelaySolOn τ T (coupledField α β γ δ η κ) h₂ z₂) :
    ∀ t ∈ Set.Icc 0 T,
      max |z₁ t 0 - z₂ t 0| |z₁ t 1 - z₂ t 1| ≤
        ODE.delayWindowSup (fun s ↦ max |z₁ s 0 - z₂ s 0| |z₁ s 1 - z₂ s 1|) τ 0 *
          Real.exp (-ODE.halanayRate (min α η) (max |β| |δ|) τ 0 * t) := by
  by_cases hT0 : T < 0
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le_of_gt hT0)
  have hT_nonneg : 0 ≤ T := not_lt.mp hT0
  let w₀ : ℝ → ℝ := fun s ↦ z₁ s 0 - z₂ s 0
  let w₁ : ℝ → ℝ := fun s ↦ z₁ s 1 - z₂ s 1
  let v : ℝ → ℝ := fun s ↦ max |w₀ s| |w₁ s|
  have hb : 0 ≤ max |β| |δ| := le_trans (abs_nonneg β) (le_max_left |β| |δ|)
  have hw₀_cont : ContinuousOn w₀ (Set.Icc (-τ) T) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hz₁.continuousOn).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hz₂.continuousOn)
  have hw₁_cont : ContinuousOn w₁ (Set.Icc (-τ) T) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hz₁.continuousOn).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hz₂.continuousOn)
  have hv_cont : ContinuousOn v (Set.Icc (-τ) T) :=
    continuous_max.comp_continuousOn (hw₀_cont.abs.prodMk hw₁_cont.abs)
  have hM : 0 ≤ ODE.delayWindowSup v τ 0 :=
    ODE.delayWindowSup_nonneg fun s _ ↦ le_trans (abs_nonneg _) (le_max_left _ _)
  have hinit : ∀ s ∈ Set.Icc (-τ) 0, v s ≤ ODE.delayWindowSup v τ 0 := fun s hs ↦ by
    have hcont0 : ContinuousOn v (Set.Icc (0 - τ) 0) := by
      simpa only [zero_sub] using hv_cont.mono (Set.Icc_subset_Icc_right hT_nonneg)
    simpa only [zero_add] using ODE.le_delayWindowSup hcont0 hs
  refine ODE.halanay_classical_Icc hb hτ hba hM hv_cont hinit fun t ht ↦ ?_
  have hmaps_id : Set.MapsTo (fun s : ℝ ↦ s) (Set.Icc 0 T) (Set.Icc (-τ) T) := fun s hs ↦
    ⟨(neg_nonpos.mpr hτ).trans hs.1, hs.2⟩
  have hmaps_del : Set.MapsTo (fun s : ℝ ↦ s - τ) (Set.Icc 0 T) (Set.Icc (-τ) T) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hτ, hs.2]⟩
  have hw₀_Ici : HasDerivWithinAt w₀ (-α * w₀ t + β * w₁ (t - τ)) (Set.Ici t) t :=
    hasDerivWithinAt_Ici_of_Ico (hw₀_cont.mono hmaps_id)
      ((continuousOn_const.mul (hw₀_cont.mono hmaps_id)).add (continuousOn_const.mul
        (hw₁_cont.comp (continuous_id.sub continuous_const).continuousOn hmaps_del)))
      (fun s hs ↦ by
        have hd1 := ((hasDerivAt_coupledField_iff_coords α β γ δ η κ τ z₁ s).mp
          (hz₁.hasDerivAt hs)).1
        have hd2 := ((hasDerivAt_coupledField_iff_coords α β γ δ η κ τ z₂ s).mp
          (hz₂.hasDerivAt hs)).1
        convert hd1.sub hd2 using 1; dsimp [w₀, w₁]; ring) ht
  have hw₁_Ici : HasDerivWithinAt w₁ (δ * w₀ (t - τ) - η * w₁ t) (Set.Ici t) t :=
    hasDerivWithinAt_Ici_of_Ico (hw₁_cont.mono hmaps_id)
      ((continuousOn_const.mul (hw₀_cont.comp (continuous_id.sub continuous_const).continuousOn
        hmaps_del)).sub (continuousOn_const.mul (hw₁_cont.mono hmaps_id)))
      (fun s hs ↦ by
        have hd1 := ((hasDerivAt_coupledField_iff_coords α β γ δ η κ τ z₁ s).mp
          (hz₁.hasDerivAt hs)).2
        have hd2 := ((hasDerivAt_coupledField_iff_coords α β γ δ η κ τ z₂ s).mp
          (hz₂.hasDerivAt hs)).2
        convert hd1.sub hd2 using 1; dsimp [w₀, w₁]; ring) ht
  have hv_del_le : v (t - τ) ≤ ODE.delayWindowSup v τ t := by
    simpa [sub_eq_add_neg] using ODE.le_delayWindowSup
      (hv_cont.mono (Set.Icc_subset_Icc (by linarith [ht.1]) ht.2.le))
      (Set.left_mem_Icc.mpr (neg_nonpos.mpr hτ))
  refine upperRightDini_max_abs_le hw₀_Ici hw₁_Ici ?_ ?_
  · intro hact
    have hy : |β * w₁ (t - τ)| ≤ max |β| |δ| * ODE.delayWindowSup v τ t := by
      rw [abs_mul]; exact mul_le_mul (le_max_left |β| |δ|)
        ((le_max_right |w₀ (t - τ)| |w₁ (t - τ)|).trans hv_del_le) (abs_nonneg _) hb
    exact signedDeriv_le_of_eq rfl (min_le_left α η) hact hy
  · intro hact
    have hy : |δ * w₀ (t - τ)| ≤ max |β| |δ| * ODE.delayWindowSup v τ t := by
      rw [abs_mul]; exact mul_le_mul (le_max_right |β| |δ|)
        ((le_max_left |w₀ (t - τ)| |w₁ (t - τ)|).trans hv_del_le) (abs_nonneg _) hb
    exact signedDeriv_le_of_eq (by ring) (min_le_right α η) hact hy

/-- **Global Halanay exponential contraction** for any two global `coupledField` solutions `z₁, z₂`
with `0 ≤ τ` and `max |β| |δ| < min α η`. -/
theorem halanay_contraction_coupledField {α β γ δ η κ τ : ℝ}
    (hτ : 0 ≤ τ) (hba : max |β| |δ| < min α η) {h₁ h₂ z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz₁ : ODE.IsGlobalConstantDelaySol τ (coupledField α β γ δ η κ) h₁ z₁)
    (hz₂ : ODE.IsGlobalConstantDelaySol τ (coupledField α β γ δ η κ) h₂ z₂) :
    ∀ t : ℝ, 0 ≤ t →
      max |z₁ t 0 - z₂ t 0| |z₁ t 1 - z₂ t 1| ≤
        ODE.delayWindowSup (fun s ↦ max |z₁ s 0 - z₂ s 0| |z₁ s 1 - z₂ s 1|) τ 0 *
          Real.exp (-ODE.halanayRate (min α η) (max |β| |δ|) τ 0 * t) :=
  fun t ht ↦ halanay_contraction_coupledField_Icc hτ hba (hz₁.isConstantDelaySolOn t)
    (hz₂.isConstantDelaySolOn t) t (Set.right_mem_Icc.mpr ht)

/-- **Euclidean norm contraction** for perturbed histories of `coupledField`. -/
theorem halanay_norm_contraction_coupledField {α β γ δ η κ τ : ℝ}
    (hτ : 0 ≤ τ) (hba : max |β| |δ| < min α η) {h₁ h₂ z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz₁ : ODE.IsGlobalConstantDelaySol τ (coupledField α β γ δ η κ) h₁ z₁)
    (hz₂ : ODE.IsGlobalConstantDelaySol τ (coupledField α β γ δ η κ) h₂ z₂) :
    ∀ t : ℝ, 0 ≤ t →
      ‖z₁ t - z₂ t‖ ≤ Real.sqrt 2 *
        ODE.delayWindowSup (fun s ↦ max |h₁ s 0 - h₂ s 0| |h₁ s 1 - h₂ s 1|) τ 0 *
        Real.exp (-ODE.halanayRate (min α η) (max |β| |δ|) τ 0 * t) := by
  have hcongr : ODE.delayWindowSup (fun s ↦ max |z₁ s 0 - z₂ s 0| |z₁ s 1 - z₂ s 1|) τ 0 =
      ODE.delayWindowSup (fun s ↦ max |h₁ s 0 - h₂ s 0| |h₁ s 1 - h₂ s 1|) τ 0 :=
    ODE.delayWindowSup_congr fun s hs ↦ by
      have hs' : s ∈ Set.Icc (-τ) 0 := by simpa only [zero_sub] using hs
      rw [hz₁.eqOn hs', hz₂.eqOn hs']
  intro t ht; have hmax := halanay_contraction_coupledField hτ hba hz₁ hz₂ t ht; rw [hcongr] at hmax
  let m : ℝ := max |z₁ t 0 - z₂ t 0| |z₁ t 1 - z₂ t 1|
  have hm_nn : 0 ≤ m := le_trans (abs_nonneg _) (le_max_left _ _)
  have hnorm_le : ‖z₁ t - z₂ t‖ ≤ Real.sqrt 2 * m := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) hm_nn)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num)]
    simp only [PiLp.sub_apply]
    have h0 : (z₁ t 0 - z₂ t 0) ^ 2 ≤ m ^ 2 := by
      rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) hm_nn).mpr (le_max_left _ _)
    have h1 : (z₁ t 1 - z₂ t 1) ^ 2 ≤ m ^ 2 := by
      rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) hm_nn).mpr (le_max_right _ _)
    linarith
  linarith [mul_le_mul_of_nonneg_left hmax (Real.sqrt_nonneg 2)]

/-- **Dissipative asymptotic synchronization**: under `0 ≤ τ` and `max |β| |δ| < min α η`, any two
global solutions of `coupledField` satisfy `z₁ t - z₂ t → 0` as `t → ∞`. -/
theorem tendsto_sub_zero_coupledField {α β γ δ η κ τ : ℝ}
    (hτ : 0 ≤ τ) (hba : max |β| |δ| < min α η) {h₁ h₂ z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz₁ : ODE.IsGlobalConstantDelaySol τ (coupledField α β γ δ η κ) h₁ z₁)
    (hz₂ : ODE.IsGlobalConstantDelaySol τ (coupledField α β γ δ η κ) h₂ z₂) :
    Filter.Tendsto (fun t ↦ z₁ t - z₂ t) Filter.atTop (nhds 0) := by
  let rate : ℝ := ODE.halanayRate (min α η) (max |β| |δ|) τ 0
  let C : ℝ := Real.sqrt 2 *
    ODE.delayWindowSup (fun s ↦ max |h₁ s 0 - h₂ s 0| |h₁ s 1 - h₂ s 1|) τ 0
  have hb : 0 ≤ max |β| |δ| := le_trans (abs_nonneg β) (le_max_left |β| |δ|)
  have hrate_pos : 0 < rate := ODE.halanayRate_pos hb hτ (by simpa only [add_zero] using hba)
  have hexp_tend : Filter.Tendsto (fun t : ℝ ↦ C * Real.exp (-rate * t)) Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun t : ℝ ↦ -rate * t) Filter.atTop Filter.atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hrate_pos)
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  exact halanay_norm_contraction_coupledField hτ hba hz₁ hz₂ t ht

/-- Verification of Halanay dissipation: `max |0.6| |0.5| = 0.6 < 0.8 = min 0.8 0.9`. -/
theorem coupled_halanay_condition :
    max |coupledBeta| |coupledDelta| < min coupledAlpha coupledEta := by
  rw [coupledBeta_def, coupledDelta_def, coupledAlpha_def, coupledEta_def]; norm_num

/-- Strict positivity of the paper Halanay contraction rate `ODE.halanayRate 0.8 0.6 1.5 0 > 0`. -/
theorem coupledPaperHalanayRate_pos :
    0 < ODE.halanayRate (min coupledAlpha coupledEta)
      (max |coupledBeta| |coupledDelta|) coupledDelay 0 := by
  refine ODE.halanayRate_pos (le_trans (abs_nonneg _) (le_max_left _ _)) coupledDelay_pos.le ?_
  simpa only [add_zero] using coupled_halanay_condition

/-- Explicit quantitative enclosure `0.09 < λ ≤ 0.2` for the paper Halanay contraction rate. -/
theorem coupledPaperHalanayRate_bounds :
    (9 / 100 : ℝ) < ODE.halanayRate (min coupledAlpha coupledEta)
      (max |coupledBeta| |coupledDelta|) coupledDelay 0 ∧
    ODE.halanayRate (min coupledAlpha coupledEta)
      (max |coupledBeta| |coupledDelta|) coupledDelay 0 ≤ 1 / 5 := by
  rw [show min coupledAlpha coupledEta = 4 / 5 by rw [coupledAlpha_def, coupledEta_def]; norm_num,
    show max |coupledBeta| |coupledDelta| = 3 / 5 by
      rw [coupledBeta_def, coupledDelta_def]; norm_num, coupledDelay_def]
  have hb0 : (0 : ℝ) ≤ 3 / 5 := by norm_num
  have hr0 : (0 : ℝ) ≤ 3 / 2 := by norm_num
  refine ⟨?_, (ODE.halanayRate_le_sub hb0 hr0 (by norm_num)).trans_eq (by norm_num)⟩
  rw [← (ODE.strictMono_halanayCharFun hb0 hr0 0).lt_iff_lt,
    ODE.halanayCharFun_halanayRate hb0 hr0, ODE.halanayCharFun_def]
  have hexp_le : Real.exp ((9 / 100 : ℝ) * (3 / 2)) ≤ 200 / 173 := by
    rw [show (9 / 100 : ℝ) * (3 / 2) = -(-(27 / 200)) by norm_num, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (-(27 / 200 : ℝ))]
  linarith

/-- Exponential contraction toward `coupledPaperSol` for any global solution `z` of
`coupledPaperField` from an arbitrary continuous perturbed history `h`. -/
theorem halanay_contraction_coupledPaperField {h z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ODE.IsGlobalConstantDelaySol coupledDelay coupledPaperField h z) :
    ∀ t : ℝ, 0 ≤ t →
      max |z t 0 - coupledPaperSol t 0| |z t 1 - coupledPaperSol t 1| ≤
        ODE.delayWindowSup (fun s ↦ max |z s 0 - coupledPaperSol s 0|
          |z s 1 - coupledPaperSol s 1|) coupledDelay 0 *
          Real.exp (-ODE.halanayRate (min coupledAlpha coupledEta)
            (max |coupledBeta| |coupledDelta|) coupledDelay 0 * t) :=
  halanay_contraction_coupledField coupledDelay_pos.le coupled_halanay_condition
    hz isGlobalConstantDelaySol_coupledPaperSol

/-- Asymptotic synchronization `z t - coupledPaperSol t → 0` as `t → ∞`. -/
theorem tendsto_sub_coupledPaperSol_zero {h z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ODE.IsGlobalConstantDelaySol coupledDelay coupledPaperField h z) :
    Filter.Tendsto (fun t ↦ z t - coupledPaperSol t) Filter.atTop (nhds 0) :=
  tendsto_sub_zero_coupledField coupledDelay_pos.le coupled_halanay_condition
    hz isGlobalConstantDelaySol_coupledPaperSol

/-- Non-vacuity witness for Halanay contraction on `coupledPaperField`: perturbing
`coupledPaperHistory` by `!₂[1, 0]` gives initial window supremum `1` and exponential decay. -/
theorem exists_halanay_contraction_coupledPaperField_witness :
    ∃ (h z : ℝ → EuclideanSpace ℝ (Fin 2)),
      ODE.IsGlobalConstantDelaySol coupledDelay coupledPaperField h z ∧
      ODE.delayWindowSup (fun s ↦ max |z s 0 - coupledPaperSol s 0|
        |z s 1 - coupledPaperSol s 1|) coupledDelay 0 = 1 ∧
      (∀ t : ℝ, 0 ≤ t → max |z t 0 - coupledPaperSol t 0| |z t 1 - coupledPaperSol t 1| ≤
        Real.exp (-ODE.halanayRate (min coupledAlpha coupledEta)
          (max |coupledBeta| |coupledDelta|) coupledDelay 0 * t)) ∧
      Filter.Tendsto (fun t ↦ z t - coupledPaperSol t) Filter.atTop (nhds 0) := by
  let h : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ coupledPaperHistory t + !₂[1, 0]
  let z := coupledSol coupledAlpha coupledBeta coupledGamma coupledDelta coupledEta coupledKappa
    coupledDelay h
  have hz_sol : ODE.IsGlobalConstantDelaySol coupledDelay coupledPaperField h z :=
    isGlobalConstantDelaySol_coupledSol coupledAlpha coupledBeta coupledGamma coupledDelta
      coupledEta coupledKappa coupledDelay_pos
      ((continuousOn_coupledPaperHistory _).add continuousOn_const)
  have hsup : ODE.delayWindowSup (fun s ↦ max |z s 0 - coupledPaperSol s 0|
      |z s 1 - coupledPaperSol s 1|) coupledDelay 0 = 1 := by
    rw [ODE.delayWindowSup_congr (w := fun _ ↦ (1 : ℝ)) fun s hs ↦ by
      have hs' : s ∈ Set.Icc (-coupledDelay) 0 := by simpa only [zero_sub] using hs
      rw [hz_sol.eqOn hs', isGlobalConstantDelaySol_coupledPaperSol.eqOn hs']
      dsimp only [h]; simp only [PiLp.add_apply]; norm_num,
      ODE.delayWindowSup_const 1 coupledDelay_pos.le 0]
  refine ⟨h, z, hz_sol, hsup, fun t ht ↦ ?_, tendsto_sub_coupledPaperSol_zero hz_sol⟩
  have hbound := halanay_contraction_coupledPaperField hz_sol t ht; rwa [hsup, one_mul] at hbound
end HalanayContraction

/-! ### 3. Segmented Trial-PINN, Dual-Subnetwork Architectures, Losses, and Multi-Output RMSE -/

section SegmentedPartitionDecoupling
/-- Uniform `K = 20` partition of `[0, 20]` for the coupled 2D DDE benchmark. -/
noncomputable def coupledPartition : TimePartition coupledHorizon 20 :=
  uniformPartition coupledHorizon 20 coupledHorizon_pos (by norm_num)
lemma coupledPartition_def :
    coupledPartition = uniformPartition coupledHorizon 20 coupledHorizon_pos (by norm_num) := rfl
/-- Every segment of `coupledPartition` has exact width `1`. -/
theorem coupledPartition_segWidth (k : Fin 20) : coupledPartition.segWidth k = 1 := by
  rw [coupledPartition_def, segWidth_uniformPartition, coupledHorizon_def]; norm_num
/-- Every segment width (`1`) is strictly smaller than `coupledDelay` (`1.5`). -/
theorem coupledPartition_segWidth_lt_delay (k : Fin 20) :
    coupledPartition.segWidth k < coupledDelay := by
  rw [coupledPartition_segWidth k, coupledDelay_def]; norm_num

/-- **Complete segment-delay gradient decoupling** across all `20` segments of `coupledPartition`:
since every segment `[t_k, t_{k+1}]` has width `1 < 1.5 = coupledDelay`, `stoppedDelayValue` has
zero Fréchet derivative with respect to current segment weights `w` on `[t_k, t_{k+1}]`. -/
theorem coupledPartition_delay_decoupling {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (k : Fin 20) (prevSubmodel : ℝ → EuclideanSpace ℝ (Fin 2))
    (curSubmodel : W → ℝ → EuclideanSpace ℝ (Fin 2))
    {t : ℝ} (ht : t ∈ Set.Icc (coupledPartition.segLeft k) (coupledPartition.segRight k)) (w : W) :
    HasFDerivAt (fun w' ↦ stoppedDelayValue prevSubmodel coupledPaperHistory
        (coupledPartition.segLeft k) coupledDelay t curSubmodel w')
      (0 : W →L[ℝ] EuclideanSpace ℝ (Fin 2)) w ∧
    fderiv ℝ (fun w' ↦ stoppedDelayValue prevSubmodel coupledPaperHistory
        (coupledPartition.segLeft k) coupledDelay t curSubmodel w') w = 0 :=
  segmentDelay_gradient_decoupling prevSubmodel coupledPaperHistory curSubmodel
    (Or.inl ⟨by rw [← TimePartition.segWidth_apply]; exact coupledPartition_segWidth_lt_delay k,
      ht⟩) w
end SegmentedPartitionDecoupling

section DualSubnetworkArchitecture
/-- Dual-subnetwork `tanh`-MLP evaluation on `[a, b]` combining independent scalar networks `Φu`
(for `u`) and `Φv` (for `v`) into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coupledDualMLP (a b : ℝ) (Φu Φv : NeuralNetwork.ANN)
    (hinU : Φu.inDim = 1) (houtU : Φu.outDim = 1)
    (hinV : Φv.inDim = 1) (houtV : Φv.outDim = 1) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[evalNormalizedMLP a b Φu hinU houtU t 0, evalNormalizedMLP a b Φv hinV houtV t 0]
lemma coupledDualMLP_def (a b : ℝ) (Φu Φv : NeuralNetwork.ANN)
    (hinU : Φu.inDim = 1) (houtU : Φu.outDim = 1)
    (hinV : Φv.inDim = 1) (houtV : Φv.outDim = 1) (t : ℝ) :
    coupledDualMLP a b Φu Φv hinU houtU hinV houtV t =
      !₂[evalNormalizedMLP a b Φu hinU houtU t 0, evalNormalizedMLP a b Φv hinV houtV t 0] := rfl
@[simp, grind =] lemma coupledDualMLP_apply_zero (a b : ℝ) (Φu Φv : NeuralNetwork.ANN)
    (hinU : Φu.inDim = 1) (houtU : Φu.outDim = 1) (hinV : Φv.inDim = 1) (houtV : Φv.outDim = 1)
    (t : ℝ) : coupledDualMLP a b Φu Φv hinU houtU hinV houtV t 0 =
      evalNormalizedMLP a b Φu hinU houtU t 0 := rfl
@[simp, grind =] lemma coupledDualMLP_apply_one (a b : ℝ) (Φu Φv : NeuralNetwork.ANN)
    (hinU : Φu.inDim = 1) (houtU : Φu.outDim = 1) (hinV : Φv.inDim = 1) (houtV : Φv.outDim = 1)
    (t : ℝ) : coupledDualMLP a b Φu Φv hinU houtU hinV houtV t 1 =
      evalNormalizedMLP a b Φv hinV houtV t 0 := rfl

/-- Global `ContDiff ℝ k` smoothness (including `C^∞`) of `coupledDualMLP`. -/
theorem contDiff_coupledDualMLP (a b : ℝ) (Φu Φv : NeuralNetwork.ANN) (hinU : Φu.inDim = 1)
    (houtU : Φu.outDim = 1) (hinV : Φv.inDim = 1) (houtV : Φv.outDim = 1) {k : WithTop ℕ∞} :
    ContDiff ℝ k (coupledDualMLP a b Φu Φv hinU houtU hinV houtV) := by
  let p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff (n := k)
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun i ↦ ?_); fin_cases i
  · exact p0.comp (contDiff_evalNormalizedMLP a b Φu hinU houtU)
  · exact p0.comp (contDiff_evalNormalizedMLP a b Φv hinV houtV)

/-- Global differentiability of `coupledDualMLP` on `ℝ`. -/
theorem differentiable_coupledDualMLP (a b : ℝ) (Φu Φv : NeuralNetwork.ANN)
    (hinU : Φu.inDim = 1) (houtU : Φu.outDim = 1) (hinV : Φv.inDim = 1) (houtV : Φv.outDim = 1) :
    Differentiable ℝ (coupledDualMLP a b Φu Φv hinU houtU hinV houtV) :=
  (contDiff_coupledDualMLP a b Φu Φv hinU houtU hinV houtV (k := 1)).differentiable (by simp)

/-- Global continuity of `coupledDualMLP` on `ℝ`. -/
theorem continuous_coupledDualMLP (a b : ℝ) (Φu Φv : NeuralNetwork.ANN)
    (hinU : Φu.inDim = 1) (houtU : Φu.outDim = 1) (hinV : Φv.inDim = 1) (houtV : Φv.outDim = 1) :
    Continuous (coupledDualMLP a b Φu Φv hinU houtU hinV houtV) :=
  (contDiff_coupledDualMLP a b Φu Φv hinU houtU hinV houtV (k := 0)).continuous

/-- Smoothness (`ContDiffOn ℝ k`) on `(0, ∞)` and exact history enforcement on `[-1.5, 0]` for
`trialSolution coupledHorizon coupledPaperHistory (coupledDualMLP ...)`. -/
theorem contDiffOn_coupledDualTrialSolution_Ioi (a b : ℝ) (Φu Φv : NeuralNetwork.ANN)
    (hinU : Φu.inDim = 1) (houtU : Φu.outDim = 1) (hinV : Φv.inDim = 1) (houtV : Φv.outDim = 1)
    {k : WithTop ℕ∞} :
    Set.EqOn (trialSolution coupledHorizon coupledPaperHistory
        (coupledDualMLP a b Φu Φv hinU houtU hinV houtV))
      coupledPaperHistory (Set.Icc (-coupledDelay) 0) ∧
    ContDiffOn ℝ k (trialSolution coupledHorizon coupledPaperHistory
        (coupledDualMLP a b Φu Φv hinU houtU hinV houtV)) (Set.Ioi 0) := by
  refine ⟨trialSolution_eqOn_history coupledHorizon coupledDelay coupledPaperHistory _, ?_⟩
  have hh_cd : ContDiff ℝ k coupledPaperHistory := (PiLp.contDiff_toLp (p := 2)).comp
    (contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact Real.contDiff_sin
      · exact Real.contDiff_cos)
  have hsum : ContDiffOn ℝ k (fun t : ℝ ↦ coupledPaperHistory t +
      (t / coupledHorizon) • coupledDualMLP a b Φu Φv hinU houtU hinV houtV t) (Set.Ioi 0) :=
    hh_cd.contDiffOn.add ((contDiff_id.div_const coupledHorizon).smul
      (contDiff_coupledDualMLP a b Φu Φv hinU houtU hinV houtV)).contDiffOn
  exact hsum.congr fun t ht ↦ by
    rw [trialSolution_apply, trialActivation_eq_div_of_nonneg (Set.mem_Ioi.mp ht).le]

/-- Parameter count of the dual `4 × 10` subnetwork architecture (`361` per coordinate, `722` per
segment, and `14440` total across the `20` segments). -/
theorem coupledSegSubnet_paramCount (Φu Φv : Fin 20 → NeuralNetwork.ANN)
    (hu : ∀ k, IsMLPArchitecture 10 4 1 (Φu k)) (hv : ∀ k, IsMLPArchitecture 10 4 1 (Φv k)) :
    (∀ k, (Φu k).paramCount = 361 ∧ (Φv k).paramCount = 361 ∧
      (Φu k).paramCount + (Φv k).paramCount = 722) ∧
    ∑ k : Fin 20, ((Φu k).paramCount + (Φv k).paramCount) = 14440 := by
  have hk : ∀ k, (Φu k).paramCount = 361 ∧ (Φv k).paramCount = 361 ∧
      (Φu k).paramCount + (Φv k).paramCount = 722 := fun k ↦
    ⟨(hu k).paramCount_baseline_scalar, (hv k).paramCount_baseline_scalar, by
      have := (hu k).paramCount_baseline_scalar; have := (hv k).paramCount_baseline_scalar; omega⟩
  refine ⟨hk, ?_⟩; simp only [fun k ↦ (hk k).2.2, Finset.sum_const, Finset.card_fin, smul_eq_mul]

/-- Parameter counts for `PINN-1` (`4 × 10`): `361` scalar (`722` dual) and `372` coupled. -/
theorem coupledPINN1_paramCount {Φs Φc : NeuralNetwork.ANN}
    (hs : IsMLPArchitecture 10 4 1 Φs) (hc : IsMLPArchitecture 10 4 2 Φc) :
    Φs.paramCount = 361 ∧ Φc.paramCount = 372 :=
  ⟨hs.paramCount_baseline_scalar, hc.paramCount_baseline_two⟩

/-- Parameter counts for `PINN-2` (`4 × 20`): `1321` scalar (`2642` dual) and `1342` coupled. -/
theorem coupledPINN2_paramCount {Φs Φc : NeuralNetwork.ANN}
    (hs : IsMLPArchitecture 20 4 1 Φs) (hc : IsMLPArchitecture 20 4 2 Φc) :
    Φs.paramCount = 1321 ∧ Φc.paramCount = 1342 := by
  rw [hs.paramCount_eq_succ, hc.paramCount_eq_succ]; norm_num

/-- Parameter counts for `PINN-3` (`5 × 20`): `1741` scalar (`3482` dual) and `1762` coupled. -/
theorem coupledPINN3_paramCount {Φs Φc : NeuralNetwork.ANN}
    (hs : IsMLPArchitecture 20 5 1 Φs) (hc : IsMLPArchitecture 20 5 2 Φc) :
    Φs.paramCount = 1741 ∧ Φc.paramCount = 1762 := by
  rw [hs.paramCount_eq_succ, hc.paramCount_eq_succ]; norm_num

/-- Existence and evaluation witness for the coupled 2D DDE dual and baseline MLPs. -/
theorem exists_coupledPaperArchitectures :
    ∃ (ΦsegU ΦsegV : Fin 20 → NeuralNetwork.ANN) (Φ1c Φ2s Φ2c Φ3s Φ3c Φnz : NeuralNetwork.ANN),
      (∀ k, IsMLPArchitecture 10 4 1 (ΦsegU k) ∧ IsMLPArchitecture 10 4 1 (ΦsegV k)) ∧
      ∑ k : Fin 20, ((ΦsegU k).paramCount + (ΦsegV k).paramCount) = 14440 ∧
      IsMLPArchitecture 10 4 2 Φ1c ∧ Φ1c.paramCount = 372 ∧
      IsMLPArchitecture 20 4 1 Φ2s ∧ Φ2s.paramCount = 1321 ∧
      IsMLPArchitecture 20 4 2 Φ2c ∧ Φ2c.paramCount = 1342 ∧
      IsMLPArchitecture 20 5 1 Φ3s ∧ Φ3s.paramCount = 1741 ∧
      IsMLPArchitecture 20 5 2 Φ3c ∧ Φ3c.paramCount = 1762 ∧
      IsMLPArchitecture 10 4 1 Φnz ∧ Φnz.paramCount = 361 ∧
      ∃ hin : Φnz.inDim = 1, ∃ hout : Φnz.outDim = 1,
        coupledDualMLP 0 coupledHorizon Φnz Φnz hin hout hin hout coupledHorizon ≠ 0 := by
  obtain ⟨Φnz, hnz_arch, hnz_cnt, hin, hout, hnz_eval⟩ := exists_nonzero_evalNormalizedMLP
  have hp1 := coupledPINN1_paramCount (isMLPArchitecture_mkZeroMLP _ _ _)
    (isMLPArchitecture_mkZeroMLP 10 4 2)
  have hp2 := coupledPINN2_paramCount (isMLPArchitecture_mkZeroMLP _ _ _)
    (isMLPArchitecture_mkZeroMLP _ _ _)
  have hp3 := coupledPINN3_paramCount (isMLPArchitecture_mkZeroMLP _ _ _)
    (isMLPArchitecture_mkZeroMLP _ _ _)
  refine ⟨fun _ ↦ mkBaselineMLP, fun _ ↦ mkBaselineMLP, mkZeroMLP 10 4 2, mkZeroMLP 20 4 1,
    mkZeroMLP 20 4 2, mkZeroMLP 20 5 1, mkZeroMLP 20 5 2, Φnz,
    fun _ ↦ ⟨isMLPArchitecture_mkBaselineMLP, isMLPArchitecture_mkBaselineMLP⟩,
    (coupledSegSubnet_paramCount _ _ (fun _ ↦ isMLPArchitecture_mkBaselineMLP)
      (fun _ ↦ isMLPArchitecture_mkBaselineMLP)).2, isMLPArchitecture_mkZeroMLP 10 4 2, hp1.2,
    isMLPArchitecture_mkZeroMLP 20 4 1, hp2.1, isMLPArchitecture_mkZeroMLP 20 4 2, hp2.2,
    isMLPArchitecture_mkZeroMLP 20 5 1, hp3.1, isMLPArchitecture_mkZeroMLP 20 5 2, hp3.2,
    hnz_arch, hnz_cnt, hin, hout, fun hzero ↦ ?_⟩
  have h0 : coupledDualMLP 0 coupledHorizon Φnz Φnz hin hout hin hout coupledHorizon 0 = 0 := by
    rw [hzero]; rfl
  rw [coupledDualMLP_apply_zero] at h0; linarith [(hnz_eval coupledHorizon_pos).2]
end DualSubnetworkArchitecture

section CoupledLossAndOptimality
/-- Physics DDE residual weight `wDDE = 1.5` in the coupled-system total loss. -/
noncomputable def coupledDDEWeight : ℝ := 3 / 2
lemma coupledDDEWeight_def : coupledDDEWeight = 3 / 2 := rfl
/-- History loss weight `wHist = 1` in the coupled-system total loss. -/
noncomputable def coupledHistWeight : ℝ := 1
lemma coupledHistWeight_def : coupledHistWeight = 1 := rfl
/-- Interface continuity loss weight `wBC = 2` in the coupled-system total loss. -/
noncomputable def coupledBCWeight : ℝ := 2
lemma coupledBCWeight_def : coupledBCWeight = 2 := rfl

/-- Coordinatewise residual expansion of `ddeCollocationLoss` for `coupledField`: at differentiable
curves `u`, the squared Euclidean residual norm splits into the sum of squared residuals of the
two scalar equations of the coupled 2D DDE system. -/
theorem ddeCollocationLoss_coupledField_eq {ι : Type*} [Fintype ι]
    (α β γ δ η κ τ : ℝ) (h : ℝ → EuclideanSpace ℝ (Fin 2)) (pts : ι → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) (hu : ∀ i, DifferentiableAt ℝ u (pts i)) :
    ddeCollocationLoss (coupledField α β γ δ η κ) τ h pts u =
      (∑ i : ι,
        ((deriv (fun s ↦ u s 0) (pts i) -
            (-α * u (pts i) 0 + β * historySwitch h u τ (pts i) 1 + γ * Real.sin (pts i))) ^ 2 +
          (deriv (fun s ↦ u s 1) (pts i) -
            (δ * historySwitch h u τ (pts i) 0 - η * u (pts i) 1 +
              κ * Real.cos (pts i))) ^ 2)) / (Fintype.card ι : ℝ) := by
  rw [ddeCollocationLoss_def, physicsLoss_euclideanSpace_eq]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  have hd0 : deriv (fun s ↦ u s 0) (pts i) = deriv u (pts i) 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt (pts i)
      (hu i).hasDerivAt).deriv
  have hd1 : deriv (fun s ↦ u s 1) (pts i) = deriv u (pts i) 1 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (pts i)
      (hu i).hasDerivAt).deriv
  simp only [Pi.zero_apply, ddeDerivOperator_apply, PiLp.sub_apply, PiLp.zero_apply,
    coupledField_apply_zero, coupledField_apply_one, hd0, hd1, sub_zero]

/-- Exact zero-loss theorem for `coupledPaperSol` on any `20 × 1000` interior collocation grid in
`(0, 20)` and `1500`-point history sample grid in `[-1.5, 0]` under weights `(1.5, 1, 2)`. -/
theorem totalDDEPINNLoss_coupled_eq_zero (pts : Fin 20 → Fin 1000 → ℝ) (ptsHist : Fin 1500 → ℝ)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo 0 coupledHorizon)
    (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-coupledDelay) 0) :
    totalDDEPINNLoss coupledPartition coupledDDEWeight coupledHistWeight coupledBCWeight
      coupledPaperField coupledDelay coupledPaperHistory pts coupledPaperHistory ptsHist
      (fun _ ↦ coupledPaperSol) = 0 :=
  totalDDEPINNLoss_eq_zero_of_isConstantDelaySolOn coupledPartition coupledDDEWeight
    coupledHistWeight coupledBCWeight coupledDelay_pos.le coupledPaperField coupledPaperHistory
    coupledPaperSol pts coupledPaperHistory ptsHist isConstantDelaySolOn_coupledPaperSol hpts
    hptsH fun _ ↦ rfl

/-- **Global optimality** of `coupledPaperSol` for the coupled segmented Trial-PINN loss. -/
theorem isMinOn_totalDDEPINNLoss_coupled (pts : Fin 20 → Fin 1000 → ℝ) (ptsHist : Fin 1500 → ℝ)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo 0 coupledHorizon)
    (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-coupledDelay) 0) :
    IsMinOn (totalDDEPINNLoss coupledPartition coupledDDEWeight coupledHistWeight coupledBCWeight
      coupledPaperField coupledDelay coupledPaperHistory pts coupledPaperHistory ptsHist)
      Set.univ (fun _ ↦ coupledPaperSol) :=
  isMinOn_totalDDEPINNLoss_of_isConstantDelaySolOn coupledPartition
    (by rw [coupledDDEWeight_def]; norm_num) (by rw [coupledHistWeight_def]; norm_num)
    (by rw [coupledBCWeight_def]; norm_num) coupledDelay_pos.le coupledPaperField
    coupledPaperHistory coupledPaperSol pts coupledPaperHistory ptsHist
    isConstantDelaySolOn_coupledPaperSol hpts hptsH fun _ ↦ rfl

/-- Reduction of the `K = 1` coupled-system baseline loss to `NeuralNetwork.pinnLoss`. -/
theorem totalDDEPINNLoss_coupled_nonseg_eq_pinnLoss (pts : Fin 1 → Fin 20000 → ℝ)
    (ptsHist : Fin 1500 → ℝ) (sub : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2)) :
    totalDDEPINNLoss (trivialPartition coupledHorizon coupledHorizon_pos) coupledDDEWeight
        coupledHistWeight coupledBCWeight coupledPaperField coupledDelay coupledPaperHistory pts
        coupledPaperHistory ptsHist sub =
      pinnLoss coupledDDEWeight coupledHistWeight
        (ddeDerivOperator coupledPaperField coupledDelay coupledPaperHistory) 0 id
        coupledPaperHistory (pts 0) ptsHist
        (assembledPredictor (trivialPartition coupledHorizon coupledHorizon_pos)
          coupledPaperHistory sub) :=
  totalDDEPINNLoss_K_one_eq_pinnLoss _ _ _ _ _ _ _ _ _ _ _

/-- Non-vacuity witness for the coupled 2D DDE loss: `0` vs strictly positive jump loss. -/
theorem exists_isMinOn_totalDDEPINNLoss_coupled_witness :
    ∃ (pts : Fin 20 → Fin 1000 → ℝ) (ptsHist : Fin 1500 → ℝ)
      (subBad : Fin 20 → ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ k j, pts k j ∈ Set.Ioo 0 coupledHorizon) ∧
      (∀ i, ptsHist i ∈ Set.Icc (-coupledDelay) 0) ∧
      totalDDEPINNLoss coupledPartition coupledDDEWeight coupledHistWeight coupledBCWeight
        coupledPaperField coupledDelay coupledPaperHistory pts coupledPaperHistory ptsHist
        (fun _ ↦ coupledPaperSol) = 0 ∧
      IsMinOn (totalDDEPINNLoss coupledPartition coupledDDEWeight coupledHistWeight coupledBCWeight
        coupledPaperField coupledDelay coupledPaperHistory pts coupledPaperHistory ptsHist)
        Set.univ (fun _ ↦ coupledPaperSol) ∧
      0 < totalDDEPINNLoss coupledPartition coupledDDEWeight coupledHistWeight coupledBCWeight
        coupledPaperField coupledDelay coupledPaperHistory pts coupledPaperHistory ptsHist
        subBad := by
  let pts : Fin 20 → Fin 1000 → ℝ := fun k j ↦ (k : ℝ) + ((j : ℝ) + 1 / 2) / 1000
  let ptsHist : Fin 1500 → ℝ := fun i ↦ -coupledDelay * ((i : ℝ) / 1500)
  let subBad : Fin 20 → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun k t ↦ if k = 0 then coupledPaperSol t else coupledPaperSol t + !₂[1, 0]
  have hpts : ∀ k j, pts k j ∈ Set.Ioo 0 coupledHorizon := fun k j ↦ by
    have hk19 : (k : ℝ) ≤ 19 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hj999 : (j : ℝ) ≤ 999 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hk0 := Nat.cast_nonneg (α := ℝ) k.1; have hj0 := Nat.cast_nonneg (α := ℝ) j.1
    rw [coupledHorizon_def]; exact ⟨by dsimp [pts]; linarith, by dsimp [pts]; linarith⟩
  have hptsH : ∀ i, ptsHist i ∈ Set.Icc (-coupledDelay) 0 := fun i ↦ by
    have hi0 : (0 : ℝ) ≤ (i : ℝ) / 1500 := div_nonneg (Nat.cast_nonneg i.1) (by norm_num)
    have hi1 : (i : ℝ) / 1500 ≤ 1 := (div_le_one (by norm_num)).mpr (by exact_mod_cast i.isLt.le)
    exact ⟨by dsimp [ptsHist]; nlinarith [coupledDelay_pos],
      by dsimp [ptsHist]; nlinarith [coupledDelay_pos]⟩
  have hbad_bc : 0 < bcLoss coupledPartition subBad := by
    rw [bcLoss_def]
    let g : Fin (20 - 1) → ℝ := fun k ↦
      ‖subBad ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩
          (coupledPartition.knots ⟨k.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) -
        subBad ⟨k.1, Nat.lt_trans (Nat.lt_succ_self k.1) (Nat.add_lt_of_lt_sub k.isLt)⟩
          (coupledPartition.knots ⟨k.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩)‖ ^ 2
    have hpos0 : 0 < g 0 := by
      have hk1 : (⟨0 + 1, by omega⟩ : Fin 20) ≠ 0 := by decide
      have hk0 : (⟨0, by omega⟩ : Fin 20) = 0 := rfl
      have hd : subBad ⟨0 + 1, by omega⟩ (coupledPartition.knots ⟨0 + 1, by omega⟩) -
          subBad ⟨0, by omega⟩ (coupledPartition.knots ⟨0 + 1, by omega⟩) = !₂[1, 0] := by
        dsimp only [subBad]; rw [ite_eq_right hk1, ite_eq_left hk0, add_sub_cancel_left]
      dsimp only [g]; simp only [Fin.val_zero]
      rw [hd, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    exact hpos0.trans_le (Finset.single_le_sum (f := g) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ 0))
  refine ⟨pts, ptsHist, subBad, hpts, hptsH,
    totalDDEPINNLoss_coupled_eq_zero pts ptsHist hpts hptsH,
    isMinOn_totalDDEPINNLoss_coupled pts ptsHist hpts hptsH, ?_⟩
  rw [totalDDEPINNLoss_def]
  have h1 := mul_nonneg (show (0 : ℝ) ≤ coupledDDEWeight by rw [coupledDDEWeight_def]; norm_num)
    (segmentedDDECollocationLoss_nonneg coupledPaperField coupledDelay coupledPaperHistory pts
      (assembledPredictor coupledPartition coupledPaperHistory subBad))
  have h2 := mul_nonneg (show (0 : ℝ) ≤ coupledHistWeight by rw [coupledHistWeight_def]; norm_num)
    (historyCollocationLoss_nonneg coupledPaperHistory ptsHist
      (assembledPredictor coupledPartition coupledPaperHistory subBad))
  linarith [mul_pos (show (0 : ℝ) < coupledBCWeight by rw [coupledBCWeight_def]; norm_num) hbad_bc]
end CoupledLossAndOptimality

section CoupledMultiOutputMetrics
/-- Coordinatewise mean-square decomposition of `ddeMultiRMSE` on `EuclideanSpace ℝ (Fin 2)`:
`ddeMultiRMSE^2 = (RMSE_u^2 + RMSE_v^2) / 2`. -/
theorem ddeMultiRMSE_coupled_sq_eq_mean_sq {N : ℕ} (pts : Fin N → ℝ)
    (yPred yRef : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ddeMultiRMSE (fun i (j : Fin 2) ↦ yPred (pts i) j)
        (fun i (j : Fin 2) ↦ yRef (pts i) j) ^ 2 =
      (ddeRMSE (fun i ↦ yPred (pts i) 0) (fun i ↦ yRef (pts i) 0) ^ 2 +
        ddeRMSE (fun i ↦ yPred (pts i) 1) (fun i ↦ yRef (pts i) 1) ^ 2) / 2 := by
  rw [ddeMultiRMSE_sq_eq_mean_sq, Fin.sum_univ_two, Fintype.card_fin]; norm_num

/-- Euclidean norm-squared formula for `ddeMultiRMSE` on `EuclideanSpace ℝ (Fin 2)`:
`ddeMultiRMSE = √((∑ i, ‖yPred (pts i) - yRef (pts i)‖ ^ 2) / (N * 2))`. -/
theorem ddeMultiRMSE_coupled_eq_sqrt_norm_sq {N : ℕ} (pts : Fin N → ℝ)
    (yPred yRef : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ddeMultiRMSE (fun i (j : Fin 2) ↦ yPred (pts i) j)
        (fun i (j : Fin 2) ↦ yRef (pts i) j) =
      Real.sqrt ((∑ i : Fin N, ‖yPred (pts i) - yRef (pts i)‖ ^ 2) / ((N : ℝ) * 2)) := by
  rw [ddeMultiRMSE_eq_sqrt_double_sum, Fintype.card_fin, Fintype.card_fin]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply]

/-- Per-coordinate `ddeMAE ≤ ddeRMSE` inequality on any nonempty `Fin N` grid (`[NeZero N]`). -/
theorem ddeMAE_le_ddeRMSE_coupled_coords {N : ℕ} [NeZero N] (pts : Fin N → ℝ)
    (yPred yRef : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ddeMAE (fun i ↦ yPred (pts i) 0) (fun i ↦ yRef (pts i) 0) ≤
      ddeRMSE (fun i ↦ yPred (pts i) 0) (fun i ↦ yRef (pts i) 0) ∧
    ddeMAE (fun i ↦ yPred (pts i) 1) (fun i ↦ yRef (pts i) 1) ≤
      ddeRMSE (fun i ↦ yPred (pts i) 1) (fun i ↦ yRef (pts i) 1) :=
  ⟨ddeMAE_le_ddeRMSE _ _, ddeMAE_le_ddeRMSE _ _⟩

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `RMSE_u = √2`, `RMSE_v = 2`,
`ddeMultiRMSE = √3`, and `ddeMultiRMSE^2 = (RMSE_u^2 + RMSE_v^2) / 2 = 3`. -/
theorem exists_ddeMultiRMSE_coupled_witness :
    ∃ (pts : Fin 2 → ℝ) (yPred yRef : ℝ → EuclideanSpace ℝ (Fin 2)),
      ddeRMSE (fun i ↦ yPred (pts i) 0) (fun i ↦ yRef (pts i) 0) = Real.sqrt 2 ∧
      ddeRMSE (fun i ↦ yPred (pts i) 1) (fun i ↦ yRef (pts i) 1) = 2 ∧
      ddeMultiRMSE (fun i (j : Fin 2) ↦ yPred (pts i) j)
        (fun i (j : Fin 2) ↦ yRef (pts i) j) = Real.sqrt 3 ∧
      ddeMultiRMSE (fun i (j : Fin 2) ↦ yPred (pts i) j)
        (fun i (j : Fin 2) ↦ yRef (pts i) j) ^ 2 = 3 := by
  let pts : Fin 2 → ℝ := fun i ↦ (i : ℝ)
  let yPred : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[t, 2]
  let yRef : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[-t, 0]
  have h0 : ddeRMSE (fun i ↦ yPred (pts i) 0) (fun i ↦ yRef (pts i) 0) = Real.sqrt 2 := by
    rw [ddeRMSE_def, NumericalAnalysis.rootMeanSquareError_def, Fin.sum_univ_two, Fintype.card_fin]
    norm_num [pts, yPred, yRef]
  have h1 : ddeRMSE (fun i ↦ yPred (pts i) 1) (fun i ↦ yRef (pts i) 1) = 2 := by
    rw [ddeRMSE_def, NumericalAnalysis.rootMeanSquareError_def, Fin.sum_univ_two, Fintype.card_fin,
      Nat.cast_ofNat, show ((yPred (pts 0) 1 - yRef (pts 0) 1) ^ 2 +
        (yPred (pts 1) 1 - yRef (pts 1) 1) ^ 2) / (2 : ℝ) = (2 : ℝ) ^ 2 by
        norm_num [pts, yPred, yRef], Real.sqrt_sq (by norm_num)]
  have hsq : ddeMultiRMSE (fun i (j : Fin 2) ↦ yPred (pts i) j)
      (fun i (j : Fin 2) ↦ yRef (pts i) j) ^ 2 = 3 := by
    rw [ddeMultiRMSE_coupled_sq_eq_mean_sq, h0, h1, Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨pts, yPred, yRef, h0, h1, by rw [← Real.sqrt_sq (ddeMultiRMSE_nonneg _ _), hsq], hsq⟩
end CoupledMultiOutputMetrics

end SegmentedTrialPINN
