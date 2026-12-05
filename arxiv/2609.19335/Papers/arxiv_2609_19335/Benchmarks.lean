

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badr Oulgiht, "Deep Learning for Singular
   PDEs: A Weighted Neural Network Approach", arXiv:2609.19335v1,
   https://arxiv.org/abs/2609.19335v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19335.ExactOneDimSolution
public import Papers.arxiv_2609_19335.WeightedResidual

import Mathlib.MeasureTheory.Function.L2Space

/-!
# One-Dimensional Singular and Manufactured Verification Benchmarks for Singular Elliptic PINNs

Formalizes the baseline neural architecture configuration, the one-dimensional weakly singular
elliptic benchmark, and the manufactured-solution verification benchmark of Badr Oulgiht,
*Deep Learning for Singular PDEs: A Weighted Neural Network Approach* (`arXiv:2609.19335v1`,
`main.tex`).

## Main declarations

- **Baseline architecture**: `baselineWidths`, `card_parameterIndex_baselineWidths`,
  `card_parameterIndex_baselineWidths_1d`.
- **1D singular benchmark**: `residual1D`, `singularityWeight1D`, `weightedLoss1D`,
  `standardLoss1D`, `residualMSE1D`, `residual1D_eq_physicsResidual`,
  `deriv_deriv_hardConstrainedNN1D`, `tendsto_residual1D_zero_atBot`,
  `tendsto_residual1D_one_atBot`, `supNormOn_exactSingularSol1D_eq`,
  `singularBenchmark1D_exact_tfae`, `singularBenchmark1D_baseline_half_tfae`.
- **Manufactured verification benchmark**: `manufacturedExactSol`, `manufacturedSource`,
  `manufacturedExactSol_solves_ode`, `isClassicalForcedSingularSol_manufacturedExactSol`,
  `eqOn_Icc_manufacturedExactSol_of_classical`, `manufacturedConstrainedNN1D`,
  `manufacturedResidual1D`, `manufacturedWeightedLoss1D`, `supNormOn_manufacturedExactSol`,
  `setIntegral_sq_manufacturedExactSol`, `manufacturedExactParams`,
  `manufacturedConstrainedNN1D_manufacturedExactParams`, `isMinOn_manufacturedWeightedLoss1D_univ`,
  `manufacturedBenchmark1D_exact_tfae`, `manufacturedBenchmark1D_baseline_half_tfae`.

## Source correspondence

From `main.tex` (`arXiv:2609.19335v1`), lines 1448–2042:

- `\label{sec:numerical_experiments}`, `\label{tab:hyper}`, `\label{eq:numerical_model}`,
  `\label{eq:numerical_constrained_solution}`: `baselineWidths`,
  `card_parameterIndex_baselineWidths`, `card_parameterIndex_baselineWidths_1d`.
- `\label{subsec:1d_singular}`, `\label{eq:example1}`, `\label{eq:bc1}`, `\label{eq:positivity1}`,
  `\label{eq:alpha_range}`, `\label{eq:alpha_example1}`, `\label{eq:hard_1d}`,
  `\label{eq:residual_1d}`, `\label{eq:weighted_loss_1d}`, `\label{eq:standard_loss_1d}`,
  `\label{eq:l2_error_1d}`, `\label{eq:linf_error_1d}`: `residual1D`, `singularityWeight1D`,
  `weightedLoss1D`, `standardLoss1D`, `residualMSE1D`, `residual1D_eq_physicsResidual`,
  `singularityWeight1D_eq_singularityWeight`, `weightedLoss1D_eq_weightedResidualLoss`,
  `standardLoss1D_eq_standardResidualLoss`, `deriv_deriv_hardConstrainedNN1D`,
  `tendsto_singularSource_hardConstrainedNN1D_zero`, `tendsto_residual1D_zero_atBot`,
  `tendsto_singularityWeight1D_zero_atTop`, `one_lt_singularityWeight1D`,
  `standardLoss1D_lt_weightedLoss1D`, `weightedLoss1D_eq_zero_iff_standardLoss1D_eq_zero`,
  `contDiff_weightedLoss1D_parameterEquiv`, `supNormOn_exactSingularSol1D_eq`,
  `singularBenchmark1D_exact_tfae`, `singularBenchmark1D_baseline_half_tfae`.
- `\label{subsec:manufactured}`, `\label{eq:manufactured_solution}`,
  `\label{eq:manufactured_second_derivative}`, `\label{eq:manufactured_problem}`,
  `\label{eq:manufactured_source}`, `\label{eq:manufactured_bc}`,
  `\label{eq:manufactured_hard_constraint}`, `\label{eq:manufactured_positive}`,
  `\label{eq:manufactured_residual}`, `\label{eq:manufactured_l2}`, `\label{eq:manufactured_linf}`:
  `manufacturedExactSol`, `manufacturedSource`, `manufacturedExactSol_solves_ode`,
  `isClassicalForcedSingularSol_manufacturedExactSol`,
  `eqOn_Icc_manufacturedExactSol_of_classical`, `manufacturedConstrainedNN1D`,
  `singularSource_manufacturedConstrainedNN1D_le_one`, `manufacturedResidual1D`,
  `manufacturedWeight1D`, `manufacturedWeightedLoss1D`, `manufacturedStandardLoss1D`,
  `manufacturedResidualMSE1D`, `contDiff_manufacturedWeightedLoss1D_parameterEquiv`,
  `supNormOn_manufacturedExactSol`, `setIntegral_sq_manufacturedExactSol`,
  `manufacturedExactParams`, `manufacturedConstrainedNN1D_manufacturedExactParams`,
  `isMinOn_manufacturedWeightedLoss1D_univ`, `manufacturedBenchmark1D_exact_tfae`,
  `manufacturedBenchmark1D_baseline_half_tfae`.

-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Papers.arxiv_2609_19335

/-! ### 1. Baseline Neural Architecture Configuration -/

section BaselineArchitecture

/-- Hidden-layer width tuple `(24, 24, 24)` of the baseline three-hidden-layer `tanh` MLP. -/
def baselineWidths : Fin 3 → ℕ := fun _ ↦ 24
theorem baselineWidths_def : baselineWidths = fun _ ↦ 24 := by rfl
@[simp, grind =] theorem baselineWidths_apply (i : Fin 3) : baselineWidths i = 24 := by rfl

/-- Trainable parameter count `(24 * d + 24) + 2 * (24 * 24 + 24) + (24 + 1) = 24 * d + 1249` of
`tanhMLPSpec d baselineWidths`. -/
theorem card_parameterIndex_baselineWidths (d : ℕ) :
    Fintype.card (tanhMLPSpec d baselineWidths).ParameterIndex = 24 * d + 1249 := by
  rw [card_parameterIndex_tanhMLPSpec_succ (L := 2), Fin.sum_univ_two]
  simp only [baselineWidths_apply]; omega

/-- Trainable parameter count `1273` of `tanhMLPSpec 1 baselineWidths`. -/
theorem card_parameterIndex_baselineWidths_1d :
    Fintype.card (tanhMLPSpec 1 baselineWidths).ParameterIndex = 1273 := by
  rw [card_parameterIndex_baselineWidths]

end BaselineArchitecture

/-! ### 2. One-Dimensional Weakly Singular Elliptic Benchmark -/

private lemma memLp_Ioo_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_two_iff_integrable_sq
    ((hf.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo).aestronglyMeasurable).mpr
    (((hf.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)

private lemma bddAbove_abs_Ioo_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    BddAbove ((fun x ↦ |f x|) '' Ioo (0 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn hf)).bddAbove.mono
    (image_mono Ioo_subset_Icc_self)

private lemma eqOn_deriv_deriv_of_eqOn_Ioo {u v : ℝ → ℝ} (h : EqOn u v (Ioo (0 : ℝ) 1)) :
    EqOn (deriv (deriv u)) (deriv (deriv v)) (Ioo (0 : ℝ) 1) := by
  have hd₁ : EqOn (deriv u) (deriv v) (Ioo (0 : ℝ) 1) := fun y hy ↦
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy) h).deriv_eq
  exact fun x hx ↦ (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hd₁).deriv_eq

section SingularBenchmark1D

variable {L N_r NTest : ℕ}

/-- One-dimensional residual `-d²û(x; θ)/dx² - û(x; θ)^{-α}` of `hardConstrainedNN1D w θ`. -/
noncomputable def residual1D (α : ℝ) (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters) (x : ℝ) :
    ℝ := -deriv (deriv (hardConstrainedNN1D w θ)) x - singularSource α (hardConstrainedNN1D w θ x)
theorem residual1D_def (α : ℝ) (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters) :
    residual1D α w θ = fun x ↦ -deriv (deriv (hardConstrainedNN1D w θ)) x -
      singularSource α (hardConstrainedNN1D w θ x) := by rfl
@[simp, grind =] theorem residual1D_apply (α : ℝ) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) (x : ℝ) :
    residual1D α w θ x = -deriv (deriv (hardConstrainedNN1D w θ)) x -
      singularSource α (hardConstrainedNN1D w θ x) := by rfl

/-- One-dimensional singularity-aware spatial weight `1 + β / û(x; θ)^α`. -/
noncomputable def singularityWeight1D (α β : ℝ) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) (x : ℝ) : ℝ :=
  pointwiseWeight α β (hardConstrainedNN1D w θ x)
theorem singularityWeight1D_def (α β : ℝ) (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters) :
    singularityWeight1D α β w θ = fun x ↦ pointwiseWeight α β (hardConstrainedNN1D w θ x) := by rfl
@[simp, grind =] theorem singularityWeight1D_apply (α β : ℝ) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) (x : ℝ) :
    singularityWeight1D α β w θ x = 1 + β * singularSource α (hardConstrainedNN1D w θ x) := by
  rw [congrFun (singularityWeight1D_def α β w θ) x, pointwiseWeight_def]

/-- Singularity-aware weighted collocation loss `(1 / N_r) ∑ (1 + β / û(x_i; θ)^α) R(x_i; θ)^2`. -/
noncomputable def weightedLoss1D (α β : ℝ) (w : Fin L → ℕ) (X_r : Fin N_r → ℝ)
    (θ : (tanhMLPSpec 1 w).Parameters) : ℝ :=
  weightedCollocationLoss X_r (singularityWeight1D α β w θ) (residual1D α w θ)
theorem weightedLoss1D_def (α β : ℝ) (w : Fin L → ℕ) (X_r : Fin N_r → ℝ)
    (θ : (tanhMLPSpec 1 w).Parameters) : weightedLoss1D α β w X_r θ =
      weightedCollocationLoss X_r (singularityWeight1D α β w θ) (residual1D α w θ) := by rfl
@[simp, grind =] theorem weightedLoss1D_apply (α β : ℝ) (w : Fin L → ℕ) (X_r : Fin N_r → ℝ)
    (θ : (tanhMLPSpec 1 w).Parameters) : weightedLoss1D α β w X_r θ = (N_r : ℝ)⁻¹ * ∑ i : Fin N_r,
      singularityWeight1D α β w θ (X_r i) * (residual1D α w θ (X_r i)) ^ 2 := by
  rw [weightedLoss1D_def, weightedCollocationLoss_def]

/-- Standard unweighted collocation residual loss `(1 / N_r) ∑ R(x_i; θ)^2`. -/
noncomputable def standardLoss1D (α : ℝ) (w : Fin L → ℕ) (X_r : Fin N_r → ℝ)
    (θ : (tanhMLPSpec 1 w).Parameters) : ℝ := collocationMSE X_r (residual1D α w θ)
theorem standardLoss1D_def (α : ℝ) (w : Fin L → ℕ) (X_r : Fin N_r → ℝ)
    (θ : (tanhMLPSpec 1 w).Parameters) :
    standardLoss1D α w X_r θ = collocationMSE X_r (residual1D α w θ) := by rfl
@[simp, grind =] theorem standardLoss1D_apply (α : ℝ) (w : Fin L → ℕ) (X_r : Fin N_r → ℝ)
    (θ : (tanhMLPSpec 1 w).Parameters) :
    standardLoss1D α w X_r θ = (N_r : ℝ)⁻¹ * ∑ i : Fin N_r, (residual1D α w θ (X_r i)) ^ 2 := by
  rw [standardLoss1D_def, collocationMSE_def]

/-- Test-set mean-squared differential residual `(1 / NTest) ∑ R(XTest_j; θ)^2`. -/
noncomputable def residualMSE1D (α : ℝ) (w : Fin L → ℕ) (XTest : Fin NTest → ℝ)
    (θ : (tanhMLPSpec 1 w).Parameters) : ℝ := residualMSE XTest (residual1D α w θ)
theorem residualMSE1D_def (α : ℝ) (w : Fin L → ℕ) (XTest : Fin NTest → ℝ)
    (θ : (tanhMLPSpec 1 w).Parameters) :
    residualMSE1D α w XTest θ = residualMSE XTest (residual1D α w θ) := by rfl
@[simp, grind =] theorem residualMSE1D_apply (α : ℝ) (w : Fin L → ℕ) (XTest : Fin NTest → ℝ)
    (θ : (tanhMLPSpec 1 w).Parameters) : residualMSE1D α w XTest θ =
      (NTest : ℝ)⁻¹ * ∑ j : Fin NTest, (residual1D α w θ (XTest j)) ^ 2 := by
  rw [residualMSE1D_def, residualMSE_def, collocationMSE_def]

/-- Exact bridge identifying `residual1D` with `physicsResidual` along `euclid1D`. -/
theorem residual1D_eq_physicsResidual (α : ℝ) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) (x : ℝ) :
    residual1D α w θ x = physicsResidual α boundaryFactorEuclid1D w θ (euclid1D x) := by
  rw [residual1D_apply, physicsResidual_eq_sub,
    laplacian_hardConstrainedNN_boundaryFactorEuclid1D, hardConstrainedNN1D_eq_hardConstrainedNN]
/-- Exact bridge identifying `singularityWeight1D` with `singularityWeight` along `euclid1D`. -/
theorem singularityWeight1D_eq_singularityWeight (α β : ℝ) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) (x : ℝ) : singularityWeight1D α β w θ x =
      singularityWeight α β boundaryFactorEuclid1D w θ (euclid1D x) := by
  rw [singularityWeight1D_apply, singularityWeight_apply, hardConstrainedNN1D_eq_hardConstrainedNN]
/-- Exact bridge identifying `weightedLoss1D` with `weightedResidualLoss` on `euclid1D ∘ X_r`. -/
theorem weightedLoss1D_eq_weightedResidualLoss (α β : ℝ) (w : Fin L → ℕ) (X_r : Fin N_r → ℝ)
    (θ : (tanhMLPSpec 1 w).Parameters) : weightedLoss1D α β w X_r θ =
      weightedResidualLoss α β boundaryFactorEuclid1D w (euclid1D ∘ X_r) θ := by
  rw [weightedLoss1D_def, weightedResidualLoss_def, weightedCollocationLoss_def,
    weightedCollocationLoss_def]
  simp_rw [Function.comp_apply, singularityWeight1D_eq_singularityWeight,
    residual1D_eq_physicsResidual]
/-- Exact bridge identifying `standardLoss1D` with `standardResidualLoss` on `euclid1D ∘ X_r`. -/
theorem standardLoss1D_eq_standardResidualLoss (α : ℝ) (w : Fin L → ℕ) (X_r : Fin N_r → ℝ)
    (θ : (tanhMLPSpec 1 w).Parameters) : standardLoss1D α w X_r θ =
      standardResidualLoss α boundaryFactorEuclid1D w (euclid1D ∘ X_r) θ := by
  rw [standardLoss1D_def, standardResidualLoss_def, collocationMSE_def, collocationMSE_def]
  simp_rw [Function.comp_apply, residual1D_eq_physicsResidual]

private lemma deriv_hardConstrainedNN1D (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters)
    (x : ℝ) : deriv (hardConstrainedNN1D w θ) x =
      (1 - 2 * x) * Real.softplus (nnOutput1D w θ x) + boundaryFactor1D x *
        (deriv Real.softplus (nnOutput1D w θ x) * deriv (nnOutput1D w θ) x) := by
  have hu := ((contDiff_nnOutput1D w θ (n := 1)).differentiable one_ne_zero x).hasDerivAt
  have hsp := ((contDiff_softplus (n := 1)).differentiable one_ne_zero
    (nnOutput1D w θ x)).hasDerivAt
  rw [funext (hardConstrainedNN1D_def w θ)]
  exact ((hasDerivAt_boundaryFactor1D x).fun_mul (hsp.comp x hu)).deriv

/-- Explicit Leibniz second-derivative expansion of `hardConstrainedNN1D w θ` through
`η(x) = x(1 - x)`, `Real.softplus`, and `nnOutput1D w θ`. -/
theorem deriv_deriv_hardConstrainedNN1D (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters)
    (x : ℝ) : deriv (deriv (hardConstrainedNN1D w θ)) x =
      -2 * Real.softplus (nnOutput1D w θ x) +
        2 * (1 - 2 * x) * (deriv Real.softplus (nnOutput1D w θ x) * deriv (nnOutput1D w θ) x) +
        boundaryFactor1D x *
          (deriv (deriv Real.softplus) (nnOutput1D w θ x) * (deriv (nnOutput1D w θ) x) ^ 2 +
            deriv Real.softplus (nnOutput1D w θ x) * deriv (deriv (nnOutput1D w θ)) x) := by
  have hu2 : ContDiff ℝ 2 (nnOutput1D w θ) := contDiff_nnOutput1D w θ
  have hu := (hu2.differentiable (by norm_num) x).hasDerivAt
  have hdu := (hu2.deriv'.differentiable one_ne_zero x).hasDerivAt
  have hsp := (((contDiff_softplus (n := 1)).differentiable one_ne_zero _).hasDerivAt).comp x hu
  have hdsp := ((hasDerivAt_deriv_softplus (nnOutput1D w θ x)).congr_deriv
    (deriv_deriv_softplus (nnOutput1D w θ x)).symm).comp x hu
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul 2)).congr_deriv (by ring)
  rw [funext (deriv_hardConstrainedNN1D w θ)]
  exact (((hlin.fun_mul hsp).fun_add ((hasDerivAt_boundaryFactor1D x).fun_mul
    (hdsp.fun_mul hdu))).congr_deriv (by dsimp only [Function.comp_apply]; ring)).deriv

private lemma tendsto_hardConstrainedNN1D_endpoint {x₀ : ℝ} {s : Set ℝ} (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) (hx₀ : hardConstrainedNN1D w θ x₀ = 0)
    (hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[s] x₀) : Tendsto (hardConstrainedNN1D w θ) (𝓝[s] x₀) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨hx₀ ▸ ((contDiff_hardConstrainedNN1D w θ (n := 0)).continuous.continuousAt
      (x := x₀)).tendsto.mono_left nhdsWithin_le_nhds,
     eventually_of_mem hmem fun _ hx ↦ hardConstrainedNN1D_pos w θ hx⟩

/-- Left-endpoint singular source blow-up `û(x; θ)^{-α} → +∞` as `x → 0⁺` when `0 < α`. -/
theorem tendsto_singularSource_hardConstrainedNN1D_zero {α : ℝ} (hα : 0 < α) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) :
    Tendsto (fun x ↦ singularSource α (hardConstrainedNN1D w θ x)) (𝓝[>] 0) atTop :=
  (tendsto_singularSource_nhdsGT_zero hα).comp (tendsto_hardConstrainedNN1D_endpoint w θ
    (hardConstrainedNN1D_zero w θ) (Ioo_mem_nhdsGT zero_lt_one))

/-- Right-endpoint singular source blow-up `û(x; θ)^{-α} → +∞` as `x → 1⁻` when `0 < α`. -/
theorem tendsto_singularSource_hardConstrainedNN1D_one {α : ℝ} (hα : 0 < α) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) :
    Tendsto (fun x ↦ singularSource α (hardConstrainedNN1D w θ x)) (𝓝[<] 1) atTop :=
  (tendsto_singularSource_nhdsGT_zero hα).comp (tendsto_hardConstrainedNN1D_endpoint w θ
    (hardConstrainedNN1D_one w θ) (Ioo_mem_nhdsLT zero_lt_one))

private lemma tendsto_residual1D_atBot_of_source {α x₀ : ℝ} {s : Set ℝ} (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters)
    (hsrc : Tendsto (fun x ↦ singularSource α (hardConstrainedNN1D w θ x)) (𝓝[s] x₀) atTop) :
    Tendsto (residual1D α w θ) (𝓝[s] x₀) atBot := by
  have hlap : Tendsto (fun x ↦ -deriv (deriv (hardConstrainedNN1D w θ)) x) (𝓝[s] x₀)
      (𝓝 (-deriv (deriv (hardConstrainedNN1D w θ)) x₀)) :=
    (((contDiff_hardConstrainedNN1D w θ (n := 2)).deriv'.continuous_deriv
      le_rfl).neg.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_atBot.mpr fun b ↦ ?_
  filter_upwards [hlap.eventually (gt_mem_nhds (lt_add_one _)),
    hsrc.eventually (eventually_ge_atTop (-deriv (deriv (hardConstrainedNN1D w θ)) x₀ + 1 - b))]
    with x hx₁ hx₂
  rw [residual1D_apply]; linarith

/-- Left-endpoint differential residual blow-up `residual1D α w θ x → -∞` as `x → 0⁺` (`0 < α`). -/
theorem tendsto_residual1D_zero_atBot {α : ℝ} (hα : 0 < α) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) : Tendsto (residual1D α w θ) (𝓝[>] 0) atBot :=
  tendsto_residual1D_atBot_of_source w θ (tendsto_singularSource_hardConstrainedNN1D_zero hα w θ)
/-- Right-endpoint differential residual blow-up `residual1D α w θ x → -∞` as `x → 1⁻` (`0 < α`). -/
theorem tendsto_residual1D_one_atBot {α : ℝ} (hα : 0 < α) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) : Tendsto (residual1D α w θ) (𝓝[<] 1) atBot :=
  tendsto_residual1D_atBot_of_source w θ (tendsto_singularSource_hardConstrainedNN1D_one hα w θ)

/-- Left-endpoint weight blow-up `singularityWeight1D α β w θ x → +∞` as `x → 0⁺` (`0 < α, β`). -/
theorem tendsto_singularityWeight1D_zero_atTop {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) : Tendsto (singularityWeight1D α β w θ) (𝓝[>] 0) atTop :=
  (tendsto_pointwiseWeight_nhdsGT_zero hα hβ).comp (tendsto_hardConstrainedNN1D_endpoint w θ
    (hardConstrainedNN1D_zero w θ) (Ioo_mem_nhdsGT zero_lt_one))
/-- Right-endpoint weight blow-up `singularityWeight1D α β w θ x → +∞` as `x → 1⁻` (`0 < α, β`). -/
theorem tendsto_singularityWeight1D_one_atTop {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) : Tendsto (singularityWeight1D α β w θ) (𝓝[<] 1) atTop :=
  (tendsto_pointwiseWeight_nhdsGT_zero hα hβ).comp (tendsto_hardConstrainedNN1D_endpoint w θ
    (hardConstrainedNN1D_one w θ) (Ioo_mem_nhdsLT zero_lt_one))

/-- Strict interior weight lower bound `1 < singularityWeight1D α β w θ x` on `(0, 1)` (`0 < β`). -/
theorem one_lt_singularityWeight1D (α : ℝ) {β : ℝ} (hβ : 0 < β) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    1 < singularityWeight1D α β w θ x :=
  one_lt_pointwiseWeight α hβ (hardConstrainedNN1D_pos w θ hx)

/-- Dominance `standardLoss1D ≤ weightedLoss1D` when `0 ≤ β` and `∀ i, X_r i ∈ (0, 1)`. -/
theorem standardLoss1D_le_weightedLoss1D (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) (w : Fin L → ℕ)
    {X_r : Fin N_r → ℝ} (hX : ∀ i, X_r i ∈ Ioo (0 : ℝ) 1) (θ : (tanhMLPSpec 1 w).Parameters) :
    standardLoss1D α w X_r θ ≤ weightedLoss1D α β w X_r θ := by
  rw [standardLoss1D_eq_standardResidualLoss, weightedLoss1D_eq_weightedResidualLoss]
  exact standardResidualLoss_le_weightedResidualLoss α hβ isBoundaryFactor_boundaryFactorEuclid1D w
    (X_r := euclid1D ∘ X_r) (fun i ↦ ⟨X_r i, hX i, rfl⟩) θ

/-- Strict amplification `standardLoss1D < weightedLoss1D` when `0 < N_r`, `0 < β`,
`∀ i, X_r i ∈ (0, 1)`, and `residual1D` is nonzero at some `X_r i`. -/
theorem standardLoss1D_lt_weightedLoss1D (hN : 0 < N_r) (α : ℝ) {β : ℝ} (hβ : 0 < β)
    (w : Fin L → ℕ) {X_r : Fin N_r → ℝ} (hX : ∀ i, X_r i ∈ Ioo (0 : ℝ) 1)
    {θ : (tanhMLPSpec 1 w).Parameters} (hR : ∃ i, residual1D α w θ (X_r i) ≠ 0) :
    standardLoss1D α w X_r θ < weightedLoss1D α β w X_r θ := by
  rw [standardLoss1D_eq_standardResidualLoss, weightedLoss1D_eq_weightedResidualLoss]
  rcases hR with ⟨i, hi⟩
  exact standardResidualLoss_lt_weightedResidualLoss hN α hβ
    isBoundaryFactor_boundaryFactorEuclid1D w (X_r := euclid1D ∘ X_r) (fun j ↦ ⟨X_r j, hX j, rfl⟩)
    ⟨i, by rwa [Function.comp_apply, ← residual1D_eq_physicsResidual]⟩

/-- For `0 < N_r`, `standardLoss1D = 0` iff `residual1D = 0` on `X_r`. -/
theorem standardLoss1D_eq_zero_iff (hN : 0 < N_r) (α : ℝ) (w : Fin L → ℕ) (X_r : Fin N_r → ℝ)
    (θ : (tanhMLPSpec 1 w).Parameters) :
    standardLoss1D α w X_r θ = 0 ↔ ∀ i, residual1D α w θ (X_r i) = 0 := by
  rw [standardLoss1D_def, collocationMSE_eq_zero_iff hN]
/-- For `0 < N_r`, `0 ≤ β`, and `X_r i ∈ (0, 1)`, `weightedLoss1D = 0` iff `residual1D = 0`. -/
theorem weightedLoss1D_eq_zero_iff (hN : 0 < N_r) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) (w : Fin L → ℕ)
    {X_r : Fin N_r → ℝ} (hX : ∀ i, X_r i ∈ Ioo (0 : ℝ) 1) (θ : (tanhMLPSpec 1 w).Parameters) :
    weightedLoss1D α β w X_r θ = 0 ↔ ∀ i, residual1D α w θ (X_r i) = 0 := by
  rw [weightedLoss1D_eq_weightedResidualLoss,
    weightedResidualLoss_eq_zero_iff_forall_physicsResidual_eq_zero hN α hβ
      isBoundaryFactor_boundaryFactorEuclid1D w (X_r := euclid1D ∘ X_r)
      (fun i ↦ ⟨X_r i, hX i, rfl⟩) θ]
  simp_rw [Function.comp_apply, ← residual1D_eq_physicsResidual]
/-- For `0 < N_r`, `0 ≤ β`, and `X_r i ∈ (0, 1)`, `weightedLoss1D = 0` iff `standardLoss1D = 0`. -/
theorem weightedLoss1D_eq_zero_iff_standardLoss1D_eq_zero (hN : 0 < N_r) (α : ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (w : Fin L → ℕ) {X_r : Fin N_r → ℝ} (hX : ∀ i, X_r i ∈ Ioo (0 : ℝ) 1)
    (θ : (tanhMLPSpec 1 w).Parameters) :
    weightedLoss1D α β w X_r θ = 0 ↔ standardLoss1D α w X_r θ = 0 := by
  rw [weightedLoss1D_eq_zero_iff hN α hβ w hX θ, standardLoss1D_eq_zero_iff hN α w X_r θ]
/-- Global `C^∞` parameter-space smoothness of `standardLoss1D` when `∀ i, X_r i ∈ (0, 1)`. -/
theorem contDiff_standardLoss1D_parameterEquiv (α : ℝ) (w : Fin L → ℕ) {X_r : Fin N_r → ℝ}
    (hX : ∀ i, X_r i ∈ Ioo (0 : ℝ) 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : (tanhMLPSpec 1 w).ParameterIndex → ℝ ↦
      standardLoss1D α w X_r ((tanhMLPSpec 1 w).parameterEquiv v)) := by
  rw [funext fun v ↦ standardLoss1D_eq_standardResidualLoss α w X_r
    ((tanhMLPSpec 1 w).parameterEquiv v)]
  exact contDiff_standardResidualLoss_parameterEquiv α isBoundaryFactor_boundaryFactorEuclid1D
    contDiff_boundaryFactorEuclid1D w (X_r := euclid1D ∘ X_r) fun i ↦ ⟨X_r i, hX i, rfl⟩
/-- Global `C^∞` parameter-space smoothness of `weightedLoss1D` when `∀ i, X_r i ∈ (0, 1)`. -/
theorem contDiff_weightedLoss1D_parameterEquiv (α β : ℝ) (w : Fin L → ℕ) {X_r : Fin N_r → ℝ}
    (hX : ∀ i, X_r i ∈ Ioo (0 : ℝ) 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : (tanhMLPSpec 1 w).ParameterIndex → ℝ ↦
      weightedLoss1D α β w X_r ((tanhMLPSpec 1 w).parameterEquiv v)) := by
  rw [funext fun v ↦ weightedLoss1D_eq_weightedResidualLoss α β w X_r
    ((tanhMLPSpec 1 w).parameterEquiv v)]
  exact contDiff_weightedResidualLoss_parameterEquiv α β isBoundaryFactor_boundaryFactorEuclid1D
    contDiff_boundaryFactorEuclid1D w (X_r := euclid1D ∘ X_r) fun i ↦ ⟨X_r i, hX i, rfl⟩
/-- Existence of a global minimizer of `weightedLoss1D` on any nonempty compact parameter set `K`.
-/
theorem exists_isMinOn_weightedLoss1D (α β : ℝ) (w : Fin L → ℕ) {X_r : Fin N_r → ℝ}
    (hX : ∀ i, X_r i ∈ Ioo (0 : ℝ) 1) {K : Set (tanhMLPSpec 1 w).Parameters}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) :
    ∃ θStar ∈ K, IsMinOn (weightedLoss1D α β w X_r) K θStar := by
  rw [funext (weightedLoss1D_eq_weightedResidualLoss α β w X_r)]
  exact exists_isMinOn_weightedResidualLoss α β isBoundaryFactor_boundaryFactorEuclid1D
    contDiff_boundaryFactorEuclid1D w (X_r := euclid1D ∘ X_r)
    (fun i ↦ ⟨X_r i, hX i, rfl⟩) hK_comp hK_ne

/-- Square-integrability `exactSingularSol1D α ∈ L^2((0, 1))` when `α < 1`. -/
theorem memLp_exactSingularSol1D {α : ℝ} (hα₁ : α < 1) :
    MemLp (exactSingularSol1D α) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_Ioo_of_continuousOn (continuousOn_exactSingularSol1D hα₁)
/-- Square-integrability `hardConstrainedNN1D w θ ∈ L^2((0, 1))` for all network parameters `θ`. -/
theorem memLp_hardConstrainedNN1D (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters) :
    MemLp (hardConstrainedNN1D w θ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_Ioo_of_continuousOn (contDiff_hardConstrainedNN1D w θ (n := 0)).continuous.continuousOn
/-- Uniform boundedness of `|exactSingularSol1D α|` on `(0, 1)` when `α < 1`. -/
theorem bddAbove_abs_exactSingularSol1D {α : ℝ} (hα₁ : α < 1) :
    BddAbove ((fun x ↦ |exactSingularSol1D α x|) '' Ioo (0 : ℝ) 1) :=
  bddAbove_abs_Ioo_of_continuousOn (continuousOn_exactSingularSol1D hα₁)
/-- Uniform boundedness of `|exactSingularSol1D α - hardConstrainedNN1D w θ|` on `(0, 1)`. -/
theorem bddAbove_abs_sub_exactSingularSol1D_hardConstrainedNN1D {α : ℝ} (hα₁ : α < 1)
    (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters) :
    BddAbove ((fun x ↦ |(exactSingularSol1D α - hardConstrainedNN1D w θ) x|) '' Ioo (0 : ℝ) 1) :=
  bddAbove_abs_Ioo_of_continuousOn ((continuousOn_exactSingularSol1D hα₁).sub
    (contDiff_hardConstrainedNN1D w θ (n := 0)).continuous.continuousOn)

/-- Exact uniform supremum norm `supNormOn (Ioo 0 1) (exactSingularSol1D α) = singularAmplitude1D α`
for `0 < α < 1`, attained at `x = 1 / 2`. -/
theorem supNormOn_exactSingularSol1D_eq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    supNormOn (Ioo (0 : ℝ) 1) (exactSingularSol1D α) = singularAmplitude1D α := by
  have hbdd := bddAbove_abs_exactSingularSol1D hα₁
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine le_antisymm ((supNormOn_le_iff ⟨1 / 2, hmid⟩ hbdd).mpr fun x hx ↦ ?_) ?_
  · rw [abs_of_pos (exactSingularSol1D_pos hα₀ hα₁ hx)]
    exact exactSingularSol1D_le_amplitude hα₀ hα₁ x
  · have hle := le_supNormOn hmid hbdd
    rwa [exactSingularSol1D_half_pt hα₀ hα₁, abs_of_pos (singularAmplitude1D_pos hα₀ hα₁)] at hle

/-- Strict positivity `0 < l2NormOn (Ioo 0 1) (exactSingularSol1D α)` for `0 < α < 1`. -/
theorem l2NormOn_exactSingularSol1D_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < l2NormOn (Ioo (0 : ℝ) 1) (exactSingularSol1D α) :=
  l2NormOn_pos_of_continuousOn_pos isOpen_Ioo ⟨1 / 2, by norm_num⟩ (memLp_exactSingularSol1D hα₁)
    ((continuousOn_exactSingularSol1D hα₁).mono Ioo_subset_Icc_self)
    fun _ hx ↦ exactSingularSol1D_pos hα₀ hα₁ hx
/-- Strict positivity `0 < supNormOn (Ioo 0 1) (exactSingularSol1D α)` for `0 < α < 1`. -/
theorem supNormOn_exactSingularSol1D_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < supNormOn (Ioo (0 : ℝ) 1) (exactSingularSol1D α) := by
  rw [supNormOn_exactSingularSol1D_eq hα₀ hα₁]; exact singularAmplitude1D_pos hα₀ hα₁

/-- **End-to-end equivalence for the one-dimensional weakly singular elliptic benchmark.**
For `0 < α < 1`, widths `w`, and parameters `θ`, vanishing relative $L^2$ error, vanishing relative
$L^\infty$ error, agreement with `exactSingularSol1D α` on `[0, 1]`, agreement on `(0, 1)`, and
vanishing of `residual1D α w θ` on `(0, 1)` are mutually equivalent. -/
theorem singularBenchmark1D_exact_tfae {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) :
    List.TFAE
      [relativeL2Error (Ioo (0 : ℝ) 1) (exactSingularSol1D α) (hardConstrainedNN1D w θ) = 0,
       relativeLInfError (Ioo (0 : ℝ) 1) (exactSingularSol1D α) (hardConstrainedNN1D w θ) = 0,
       EqOn (hardConstrainedNN1D w θ) (exactSingularSol1D α) (Icc (0 : ℝ) 1),
       EqOn (hardConstrainedNN1D w θ) (exactSingularSol1D α) (Ioo (0 : ℝ) 1),
       ∀ x ∈ Ioo (0 : ℝ) 1, residual1D α w θ x = 0] := by
  tfae_have 1 ↔ 4 := by
    rw [relativeL2Error_eq_zero_iff_eqOn isOpen_Ioo (memLp_exactSingularSol1D hα₁)
      (memLp_hardConstrainedNN1D w θ)
      ((continuousOn_exactSingularSol1D hα₁).mono Ioo_subset_Icc_self)
      (contDiff_hardConstrainedNN1D w θ (n := 0)).continuous.continuousOn
      (l2NormOn_exactSingularSol1D_pos hα₀ hα₁)]
    exact ⟨EqOn.symm, EqOn.symm⟩
  tfae_have 2 ↔ 4 := by
    rw [relativeLInfError_eq_zero_iff_eqOn ⟨1 / 2, by norm_num⟩
      (bddAbove_abs_sub_exactSingularSol1D_hardConstrainedNN1D hα₁ w θ)
      (supNormOn_exactSingularSol1D_pos hα₀ hα₁)]
    exact ⟨EqOn.symm, EqOn.symm⟩
  tfae_have 3 → 4 := fun h ↦ h.mono Ioo_subset_Icc_self
  tfae_have 4 → 5 := fun h x hx ↦ by
    rw [residual1D_apply, eqOn_deriv_deriv_of_eqOn_Ioo h hx, h hx,
      neg_deriv_deriv_exactSingularSol1D hα₀ hα₁ hx, sub_self]
  tfae_have 5 → 3 := fun h ↦
    eqOn_Icc_exactSingularSol1D_of_classical hα₀ hα₁
      (contDiff_hardConstrainedNN1D w θ (n := 0)).continuous.continuousOn
      (fun _ _ ↦ (contDiff_hardConstrainedNN1D w θ (n := 2)).contDiffAt)
      (fun _ hx ↦ hardConstrainedNN1D_pos w θ hx)
      (hardConstrainedNN1D_zero w θ) (hardConstrainedNN1D_one w θ) fun x hx ↦
        sub_eq_zero.mp (by simpa [residual1D_apply] using h x hx)
  tfae_finish

/-- Baseline specialization (`baselineWidths`, `α = 1 / 2`) of the singular benchmark TFAE. -/
theorem singularBenchmark1D_baseline_half_tfae (θ : (tanhMLPSpec 1 baselineWidths).Parameters) :
    List.TFAE
      [relativeL2Error (Ioo (0 : ℝ) 1) (exactSingularSol1D (1 / 2))
        (hardConstrainedNN1D baselineWidths θ) = 0,
       relativeLInfError (Ioo (0 : ℝ) 1) (exactSingularSol1D (1 / 2))
        (hardConstrainedNN1D baselineWidths θ) = 0,
       EqOn (hardConstrainedNN1D baselineWidths θ) (exactSingularSol1D (1 / 2)) (Icc (0 : ℝ) 1),
       EqOn (hardConstrainedNN1D baselineWidths θ) (exactSingularSol1D (1 / 2)) (Ioo (0 : ℝ) 1),
       ∀ x ∈ Ioo (0 : ℝ) 1, residual1D (1 / 2) baselineWidths θ x = 0] :=
  singularBenchmark1D_exact_tfae (by norm_num) (by norm_num) baselineWidths θ

end SingularBenchmark1D

/-! ### 3. Manufactured-Solution Verification Benchmark and Exact Neural Realizability -/

/-- Closed-form manufactured exact solution `u_ex(x) = 1 + x(1 - x)` on `(0, 1)`. -/
def manufacturedExactSol (x : ℝ) : ℝ := 1 + boundaryFactor1D x
theorem manufacturedExactSol_def (x : ℝ) : manufacturedExactSol x = 1 + boundaryFactor1D x := by rfl
theorem manufacturedExactSol_eq (x : ℝ) : manufacturedExactSol x = 1 + x * (1 - x) := by
  rw [manufacturedExactSol_def, boundaryFactor1D_def]
@[simp, grind =] theorem manufacturedExactSol_zero : manufacturedExactSol 0 = 1 := by
  rw [manufacturedExactSol_def, boundaryFactor1D_zero, add_zero]
@[simp, grind =] theorem manufacturedExactSol_one : manufacturedExactSol 1 = 1 := by
  rw [manufacturedExactSol_def, boundaryFactor1D_one, add_zero]

/-- Uniform lower bound `1 ≤ manufacturedExactSol x` on `[0, 1]`. -/
theorem one_le_manufacturedExactSol {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1 ≤ manufacturedExactSol x :=
  by rw [manufacturedExactSol_def]; linarith [boundaryFactor1D_nonneg_iff.mpr hx]
/-- Sharp global upper bound `manufacturedExactSol x ≤ 5 / 4` for all real `x`. -/
theorem manufacturedExactSol_le (x : ℝ) : manufacturedExactSol x ≤ 5 / 4 := by
  rw [manufacturedExactSol_def]; linarith [boundaryFactor1D_le_quarter x]
/-- Global `C^n` smoothness (including `C^∞`) of `manufacturedExactSol`. -/
theorem contDiff_manufacturedExactSol {n : WithTop ℕ∞} : ContDiff ℝ n manufacturedExactSol :=
  contDiff_const.add contDiff_boundaryFactor1D

private lemma continuous_manufacturedExactSol : Continuous manufacturedExactSol :=
  (contDiff_manufacturedExactSol (n := 0)).continuous
private lemma manufacturedExactSol_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < manufacturedExactSol x := zero_lt_one.trans_le (one_le_manufacturedExactSol hx)

/-- First derivative `u_ex'(x) = 1 - 2x` of `manufacturedExactSol`. -/
theorem hasDerivAt_manufacturedExactSol (x : ℝ) :
    HasDerivAt manufacturedExactSol (1 - 2 * x) x := by
  rw [funext manufacturedExactSol_def]
  exact ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_boundaryFactor1D x)).congr_deriv (zero_add _)
@[simp] theorem deriv_manufacturedExactSol (x : ℝ) : deriv manufacturedExactSol x = 1 - 2 * x :=
  (hasDerivAt_manufacturedExactSol x).deriv
@[simp] theorem deriv_deriv_manufacturedExactSol (x : ℝ) :
    deriv (deriv manufacturedExactSol) x = -2 := by
  rw [funext deriv_manufacturedExactSol, ← funext deriv_boundaryFactor1D]
  exact deriv_deriv_boundaryFactor1D x
/-- Negated second derivative `-u_ex''(x) = 2` for all real `x`. -/
theorem neg_deriv_deriv_manufacturedExactSol (x : ℝ) : -deriv (deriv manufacturedExactSol) x = 2 :=
  by rw [deriv_deriv_manufacturedExactSol]; norm_num
/-- Strict positivity `0 < u_ex(x)^{-α}` of the nonlinear term on `[0, 1]`. -/
theorem singularSource_manufacturedExactSol_pos (α : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < singularSource α (manufacturedExactSol x) :=
  singularSource_pos (manufacturedExactSol_pos hx) α

/-- Uniform boundedness `u_ex(x)^{-α} ≤ 1` on `[0, 1]` for `0 ≤ α`. -/
theorem singularSource_manufacturedExactSol_le_one {α : ℝ} (hα : 0 ≤ α) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : singularSource α (manufacturedExactSol x) ≤ 1 := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [singularSource_zero_exp]
  · exact (singularSource_le_of_ge hα_pos zero_lt_one (one_le_manufacturedExactSol hx)).trans_eq
      (singularSource_one α)

/-- Manufactured forcing term `f(x) = 2 - [1 + x(1 - x)]^{-α}`. -/
noncomputable def manufacturedSource (α x : ℝ) : ℝ := 2 - singularSource α (manufacturedExactSol x)
theorem manufacturedSource_def (α x : ℝ) :
    manufacturedSource α x = 2 - singularSource α (manufacturedExactSol x) := by rfl

/-- Exact satisfaction of `-u_ex''(x) = u_ex(x)^{-α} + f(x)` for every real `x`. -/
theorem manufacturedExactSol_solves_ode (α x : ℝ) : -deriv (deriv manufacturedExactSol) x =
    singularSource α (manufacturedExactSol x) + manufacturedSource α x := by
  rw [neg_deriv_deriv_manufacturedExactSol, manufacturedSource_def]; ring

private lemma isClassicalForcedSingularSol_manufactured_comp_euclid1D_symm {α : ℝ} {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc (0 : ℝ) 1)) (hu_cd : ∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u x)
    (hu_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < u x) (hu0 : u 0 = 1) (hu1 : u 1 = 1)
    (hu_ode : ∀ x ∈ Ioo (0 : ℝ) 1,
      -deriv (deriv u) x = singularSource α (u x) + manufacturedSource α x) :
    IsClassicalForcedSingularSol (euclid1D '' Ioo (0 : ℝ) 1) α
      (manufacturedSource α ∘ euclid1D.symm) (fun _ ↦ 1) (u ∘ euclid1D.symm) := by
  rw [isClassicalForcedSingularSol_iff]
  have hcl : closure (euclid1D '' Ioo (0 : ℝ) 1) = euclid1D '' Icc (0 : ℝ) 1 := by
    have h1 := (euclid1D.toHomeomorph.image_closure (Ioo (0 : ℝ) 1)).symm
    rwa [closure_Ioo zero_ne_one] at h1
  have hfr : frontier (euclid1D '' Ioo (0 : ℝ) 1) = euclid1D '' frontier (Ioo (0 : ℝ) 1) :=
    (euclid1D.toHomeomorph.image_frontier (Ioo (0 : ℝ) 1)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcl]
    exact hu_cont.comp euclid1D.symm.continuous.continuousOn
      (by rintro _ ⟨x, hx, rfl⟩; simpa using hx)
  · rintro _ ⟨x, hx, rfl⟩
    have hcd_x : ContDiffAt ℝ 2 u (euclid1D.symm (euclid1D x)) := by
      rw [LinearIsometryEquiv.symm_apply_apply]; exact hu_cd x hx
    exact hcd_x.comp (euclid1D x) euclid1D.symm.contDiff.contDiffAt
  · rintro _ ⟨x, hx, rfl⟩; simpa using hu_pos x hx
  · rw [hfr, frontier_Ioo_zero_one]
    rintro _ ⟨x, rfl | rfl, rfl⟩
    · simpa using hu0
    · simpa using hu1
  · rintro _ ⟨x, hx, rfl⟩
    rw [laplacian_comp_euclid1D_symm, Function.comp_apply, Function.comp_apply,
      LinearIsometryEquiv.symm_apply_apply, hu_ode x hx]

/-- `manufacturedExactSol ∘ euclid1D.symm` solves `IsClassicalForcedSingularSol` on
`euclid1D '' (0, 1)` with forcing `manufacturedSource α ∘ euclid1D.symm` and unit boundary data. -/
theorem isClassicalForcedSingularSol_manufacturedExactSol (α : ℝ) :
    IsClassicalForcedSingularSol (euclid1D '' Ioo (0 : ℝ) 1) α
      (manufacturedSource α ∘ euclid1D.symm) (fun _ ↦ 1) (manufacturedExactSol ∘ euclid1D.symm) :=
  isClassicalForcedSingularSol_manufactured_comp_euclid1D_symm
    continuous_manufacturedExactSol.continuousOn
    (fun _ _ ↦ (contDiff_manufacturedExactSol (n := 2)).contDiffAt)
    (fun _ hx ↦ manufacturedExactSol_pos (Ioo_subset_Icc_self hx))
    manufacturedExactSol_zero manufacturedExactSol_one fun x _ ↦ manufacturedExactSol_solves_ode α x

/-- **Maximum-principle uniqueness on `[0, 1]` for the manufactured-solution BVP.**
For `0 < α`, any classical positive solution `u ∈ C([0, 1]) ∩ C^2((0, 1))` of
`-u''(x) = u(x)^{-α} + manufacturedSource α x` on `(0, 1)` with `u(0) = u(1) = 1` coincides on
`[0, 1]` with `manufacturedExactSol`. -/
theorem eqOn_Icc_manufacturedExactSol_of_classical {α : ℝ} (hα : 0 < α) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc (0 : ℝ) 1)) (hu_cd : ∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u x)
    (hu_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < u x) (hu0 : u 0 = 1) (hu1 : u 1 = 1)
    (hu_ode : ∀ x ∈ Ioo (0 : ℝ) 1,
      -deriv (deriv u) x = singularSource α (u x) + manufacturedSource α x) :
    EqOn u manufacturedExactSol (Icc (0 : ℝ) 1) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := euclid1D '' Ioo (0 : ℝ) 1
  have hopen : IsOpen Ω := euclid1D.toHomeomorph.isOpenMap _ isOpen_Ioo
  have hbdd : Bornology.IsBounded Ω := euclid1D.lipschitzWith.isBounded_image (isBounded_Ioo 0 1)
  have heq_cl := eqOn_closure_of_isClassicalForcedSingularSol hopen hbdd hα
    (isClassicalForcedSingularSol_manufactured_comp_euclid1D_symm hu_cont hu_cd hu_pos hu0 hu1
      hu_ode)
    (isClassicalForcedSingularSol_manufacturedExactSol α)
  have hcl : closure Ω = euclid1D '' Icc (0 : ℝ) 1 := by
    have h1 := (euclid1D.toHomeomorph.image_closure (Ioo (0 : ℝ) 1)).symm
    rwa [closure_Ioo zero_ne_one] at h1
  intro x hx
  have hmem : euclid1D x ∈ closure Ω := by rw [hcl]; exact ⟨x, hx, rfl⟩
  simpa [Function.comp_apply] using heq_cl hmem

/-- Square-integrability `manufacturedExactSol ∈ L^2((0, 1))`. -/
theorem memLp_manufacturedExactSol :
    MemLp manufacturedExactSol 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_Ioo_of_continuousOn continuous_manufacturedExactSol.continuousOn
/-- Uniform boundedness of `|manufacturedExactSol|` on `(0, 1)`. -/
theorem bddAbove_abs_manufacturedExactSol :
    BddAbove ((fun x ↦ |manufacturedExactSol x|) '' Ioo (0 : ℝ) 1) :=
  bddAbove_abs_Ioo_of_continuousOn continuous_manufacturedExactSol.continuousOn

/-- Exact reference supremum norm `supNormOn (Ioo 0 1) manufacturedExactSol = 5 / 4` (`x = 1 / 2`).
-/
theorem supNormOn_manufacturedExactSol :
    supNormOn (Ioo (0 : ℝ) 1) manufacturedExactSol = 5 / 4 := by
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine le_antisymm ((supNormOn_le_iff ⟨1 / 2, hmid⟩ bddAbove_abs_manufacturedExactSol).mpr
    fun x hx ↦ ?_) ?_
  · rw [abs_of_pos (manufacturedExactSol_pos (Ioo_subset_Icc_self hx))]
    exact manufacturedExactSol_le x
  · have hle := le_supNormOn hmid bddAbove_abs_manufacturedExactSol
    have hhalf : manufacturedExactSol (1 / 2) = 5 / 4 := by rw [manufacturedExactSol_eq]; norm_num
    rwa [hhalf, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)] at hle
/-- Strict positivity `0 < supNormOn (Ioo 0 1) manufacturedExactSol`. -/
theorem supNormOn_manufacturedExactSol_pos : 0 < supNormOn (Ioo (0 : ℝ) 1) manufacturedExactSol :=
  by rw [supNormOn_manufacturedExactSol]; norm_num

/-- Exact squared $L^2((0, 1))$ integral `∫ x in Ioo 0 1, (manufacturedExactSol x)^2 = 41 / 30`. -/
theorem setIntegral_sq_manufacturedExactSol :
    (∫ x in Ioo (0 : ℝ) 1, (manufacturedExactSol x) ^ 2) = 41 / 30 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun x ↦ x + x ^ 2 - x ^ 3 / 3 - x ^ 4 / 2 + x ^ 5 / 5
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((manufacturedExactSol x) ^ 2) x := fun x _ ↦ by
    convert ((((hasDerivAt_id' x).fun_add (hasDerivAt_pow 2 x)).fun_sub
      ((hasDerivAt_pow 3 x).div_const 3)).fun_sub
      ((hasDerivAt_pow 4 x).div_const 2)).fun_add ((hasDerivAt_pow 5 x).div_const 5) using 1
    rw [manufacturedExactSol_eq]; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_manufacturedExactSol.pow 2).intervalIntegrable 0 1)]
  dsimp [F]; norm_num

/-- Strict positivity `0 < l2NormOn (Ioo 0 1) manufacturedExactSol`. -/
theorem l2NormOn_manufacturedExactSol_pos : 0 < l2NormOn (Ioo (0 : ℝ) 1) manufacturedExactSol := by
  rw [l2NormOn_eq_sqrt_setIntegral memLp_manufacturedExactSol, setIntegral_sq_manufacturedExactSol]
  positivity

section ManufacturedNN

variable {L N_r NTest : ℕ}

/-- Nonhomogeneous hard-constrained approximation `1 + x(1 - x) softplus(u_θ(x))`. -/
noncomputable def manufacturedConstrainedNN1D (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) (x : ℝ) : ℝ := 1 + hardConstrainedNN1D w θ x
theorem manufacturedConstrainedNN1D_def (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters)
    (x : ℝ) : manufacturedConstrainedNN1D w θ x = 1 + hardConstrainedNN1D w θ x := by rfl
theorem manufacturedConstrainedNN1D_eq (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters)
    (x : ℝ) : manufacturedConstrainedNN1D w θ x =
      1 + boundaryFactor1D x * Real.softplus (nnOutput1D w θ x) := by
  rw [manufacturedConstrainedNN1D_def, hardConstrainedNN1D_def]
@[simp, grind =] theorem manufacturedConstrainedNN1D_zero (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) : manufacturedConstrainedNN1D w θ 0 = 1 := by
  rw [manufacturedConstrainedNN1D_def, hardConstrainedNN1D_zero, add_zero]
@[simp, grind =] theorem manufacturedConstrainedNN1D_one (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) : manufacturedConstrainedNN1D w θ 1 = 1 := by
  rw [manufacturedConstrainedNN1D_def, hardConstrainedNN1D_one, add_zero]

/-- Lower bound `1 ≤ manufacturedConstrainedNN1D w θ x` on `[0, 1]` for all parameters `θ`. -/
theorem one_le_manufacturedConstrainedNN1D (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1 ≤ manufacturedConstrainedNN1D w θ x := by
  rw [manufacturedConstrainedNN1D_eq]
  have hsp := (Real.softplus_pos (nnOutput1D w θ x)).le
  linarith [mul_nonneg (boundaryFactor1D_nonneg_iff.mpr hx) hsp]
/-- Strict interior lower bound `1 < manufacturedConstrainedNN1D w θ x` on `(0, 1)` for all `θ`. -/
theorem one_lt_manufacturedConstrainedNN1D (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 1 < manufacturedConstrainedNN1D w θ x := by
  rw [manufacturedConstrainedNN1D_def]; linarith [hardConstrainedNN1D_pos w θ hx]
private lemma manufacturedConstrainedNN1D_pos (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < manufacturedConstrainedNN1D w θ x :=
  zero_lt_one.trans_le (one_le_manufacturedConstrainedNN1D w θ hx)
/-- Global `C^n` smoothness (including `C^∞`) of `manufacturedConstrainedNN1D w θ`. -/
theorem contDiff_manufacturedConstrainedNN1D (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) {n : WithTop ℕ∞} :
    ContDiff ℝ n (manufacturedConstrainedNN1D w θ) :=
  contDiff_const.add (contDiff_hardConstrainedNN1D w θ)
/-- Uniform upper bound `singularSource α (manufacturedConstrainedNN1D w θ x) ≤ 1` on `[0, 1]` for
`0 ≤ α`, contrasting with the boundary blow-up of the homogeneous singular problem. -/
theorem singularSource_manufacturedConstrainedNN1D_le_one {α : ℝ} (hα : 0 ≤ α) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    singularSource α (manufacturedConstrainedNN1D w θ x) ≤ 1 := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [singularSource_zero_exp]
  · exact (singularSource_le_of_ge hα_pos zero_lt_one
      (one_le_manufacturedConstrainedNN1D w θ hx)).trans_eq (singularSource_one α)

/-- Differential residual `-d²û(x; θ)/dx² - û(x; θ)^{-α} - f(x)` of the manufactured benchmark. -/
noncomputable def manufacturedResidual1D (α : ℝ) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) (x : ℝ) : ℝ :=
  -deriv (deriv (manufacturedConstrainedNN1D w θ)) x -
    singularSource α (manufacturedConstrainedNN1D w θ x) - manufacturedSource α x
theorem manufacturedResidual1D_def (α : ℝ) (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters) :
    manufacturedResidual1D α w θ = fun x ↦ -deriv (deriv (manufacturedConstrainedNN1D w θ)) x -
      singularSource α (manufacturedConstrainedNN1D w θ x) - manufacturedSource α x := by rfl
@[simp, grind =] theorem manufacturedResidual1D_apply (α : ℝ) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) (x : ℝ) :
    manufacturedResidual1D α w θ x = -deriv (deriv (manufacturedConstrainedNN1D w θ)) x -
      singularSource α (manufacturedConstrainedNN1D w θ x) - manufacturedSource α x := by rfl
/-- Singularity-aware weight `1 + β / û(x; θ)^α` evaluated on `manufacturedConstrainedNN1D w θ`. -/
noncomputable def manufacturedWeight1D (α β : ℝ) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) (x : ℝ) : ℝ :=
  pointwiseWeight α β (manufacturedConstrainedNN1D w θ x)
theorem manufacturedWeight1D_def (α β : ℝ) (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters) :
    manufacturedWeight1D α β w θ =
      fun x ↦ pointwiseWeight α β (manufacturedConstrainedNN1D w θ x) := by rfl
@[simp, grind =] theorem manufacturedWeight1D_apply (α β : ℝ) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) (x : ℝ) : manufacturedWeight1D α β w θ x =
      1 + β * singularSource α (manufacturedConstrainedNN1D w θ x) := by
  rw [congrFun (manufacturedWeight1D_def α β w θ) x, pointwiseWeight_def]
/-- Weighted collocation residual loss for the manufactured benchmark. -/
noncomputable def manufacturedWeightedLoss1D (α β : ℝ) (w : Fin L → ℕ) (X_r : Fin N_r → ℝ)
    (θ : (tanhMLPSpec 1 w).Parameters) : ℝ :=
  weightedCollocationLoss X_r (manufacturedWeight1D α β w θ) (manufacturedResidual1D α w θ)
theorem manufacturedWeightedLoss1D_def (α β : ℝ) (w : Fin L → ℕ) (X_r : Fin N_r → ℝ)
    (θ : (tanhMLPSpec 1 w).Parameters) : manufacturedWeightedLoss1D α β w X_r θ =
      weightedCollocationLoss X_r (manufacturedWeight1D α β w θ) (manufacturedResidual1D α w θ) :=
  by rfl
@[simp, grind =] theorem manufacturedWeightedLoss1D_apply (α β : ℝ) (w : Fin L → ℕ)
    (X_r : Fin N_r → ℝ) (θ : (tanhMLPSpec 1 w).Parameters) :
    manufacturedWeightedLoss1D α β w X_r θ = (N_r : ℝ)⁻¹ * ∑ i : Fin N_r,
      manufacturedWeight1D α β w θ (X_r i) * (manufacturedResidual1D α w θ (X_r i)) ^ 2 := by
  rw [manufacturedWeightedLoss1D_def, weightedCollocationLoss_def]
/-- Standard unweighted collocation residual loss for the manufactured benchmark. -/
noncomputable def manufacturedStandardLoss1D (α : ℝ) (w : Fin L → ℕ) (X_r : Fin N_r → ℝ)
    (θ : (tanhMLPSpec 1 w).Parameters) : ℝ := collocationMSE X_r (manufacturedResidual1D α w θ)
theorem manufacturedStandardLoss1D_def (α : ℝ) (w : Fin L → ℕ) (X_r : Fin N_r → ℝ)
    (θ : (tanhMLPSpec 1 w).Parameters) :
    manufacturedStandardLoss1D α w X_r θ = collocationMSE X_r (manufacturedResidual1D α w θ) := by
  rfl
@[simp, grind =] theorem manufacturedStandardLoss1D_apply (α : ℝ) (w : Fin L → ℕ)
    (X_r : Fin N_r → ℝ) (θ : (tanhMLPSpec 1 w).Parameters) :
    manufacturedStandardLoss1D α w X_r θ =
      (N_r : ℝ)⁻¹ * ∑ i : Fin N_r, (manufacturedResidual1D α w θ (X_r i)) ^ 2 := by
  rw [manufacturedStandardLoss1D_def, collocationMSE_def]
/-- Test-set mean-squared differential residual for the manufactured benchmark. -/
noncomputable def manufacturedResidualMSE1D (α : ℝ) (w : Fin L → ℕ) (XTest : Fin NTest → ℝ)
    (θ : (tanhMLPSpec 1 w).Parameters) : ℝ := residualMSE XTest (manufacturedResidual1D α w θ)
theorem manufacturedResidualMSE1D_def (α : ℝ) (w : Fin L → ℕ) (XTest : Fin NTest → ℝ)
    (θ : (tanhMLPSpec 1 w).Parameters) :
    manufacturedResidualMSE1D α w XTest θ = residualMSE XTest (manufacturedResidual1D α w θ) := by
  rfl
@[simp, grind =] theorem manufacturedResidualMSE1D_apply (α : ℝ) (w : Fin L → ℕ)
    (XTest : Fin NTest → ℝ) (θ : (tanhMLPSpec 1 w).Parameters) :
    manufacturedResidualMSE1D α w XTest θ =
      (NTest : ℝ)⁻¹ * ∑ j : Fin NTest, (manufacturedResidual1D α w θ (XTest j)) ^ 2 := by
  rw [manufacturedResidualMSE1D_def, residualMSE_def, collocationMSE_def]

private lemma contDiff_deriv_snd {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {H : P × ℝ → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : P × ℝ ↦ deriv (fun y : ℝ ↦ H (p.1, y)) p.2) :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp <|
    ContDiff.fderiv (hH.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
      contDiff_snd (by simp)

private lemma contDiff_manufacturedConstrainedNN1D_uncurry (w : Fin L → ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ((tanhMLPSpec 1 w).ParameterIndex → ℝ) × ℝ ↦
      manufacturedConstrainedNN1D w ((tanhMLPSpec 1 w).parameterEquiv p.1) p.2) := by
  have hH : ContDiff ℝ (⊤ : ℕ∞) (fun p : ((tanhMLPSpec 1 w).ParameterIndex → ℝ) × ℝ ↦
      hardConstrainedNN1D w ((tanhMLPSpec 1 w).parameterEquiv p.1) p.2) := by
    rw [funext fun p : ((tanhMLPSpec 1 w).ParameterIndex → ℝ) × ℝ ↦
      hardConstrainedNN1D_eq_hardConstrainedNN w ((tanhMLPSpec 1 w).parameterEquiv p.1) p.2]
    exact (contDiff_hardConstrainedNN_uncurry contDiff_boundaryFactorEuclid1D w).comp
      (contDiff_fst.prodMk (euclid1D.contDiff.comp contDiff_snd))
  rw [funext fun p : ((tanhMLPSpec 1 w).ParameterIndex → ℝ) × ℝ ↦
    manufacturedConstrainedNN1D_def w ((tanhMLPSpec 1 w).parameterEquiv p.1) p.2]
  exact contDiff_const.add hH

private lemma contDiff_singularSource_manufactured_at_point (α : ℝ) (w : Fin L → ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : (tanhMLPSpec 1 w).ParameterIndex → ℝ ↦
      singularSource α (manufacturedConstrainedNN1D w ((tanhMLPSpec 1 w).parameterEquiv v) x)) :=
  contDiff_iff_contDiffAt.mpr fun v ↦
    (contDiffAt_singularSource (manufacturedConstrainedNN1D_pos w _ hx) α).comp v
      ((contDiff_manufacturedConstrainedNN1D_uncurry w).comp
        (contDiff_id.prodMk contDiff_const)).contDiffAt

private lemma contDiff_manufacturedResidual1D_at_point (α : ℝ) (w : Fin L → ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : (tanhMLPSpec 1 w).ParameterIndex → ℝ ↦
      manufacturedResidual1D α w ((tanhMLPSpec 1 w).parameterEquiv v) x) := by
  have hd2 := (contDiff_deriv_snd (contDiff_deriv_snd
    (contDiff_manufacturedConstrainedNN1D_uncurry w))).comp
      (contDiff_id.prodMk (contDiff_const (c := x)))
  rw [funext fun v ↦ manufacturedResidual1D_apply α w ((tanhMLPSpec 1 w).parameterEquiv v) x]
  exact (hd2.neg.sub (contDiff_singularSource_manufactured_at_point α w hx)).sub contDiff_const

/-- Global `C^∞` parameter-space smoothness of `manufacturedStandardLoss1D` on `[0, 1]`. -/
theorem contDiff_manufacturedStandardLoss1D_parameterEquiv (α : ℝ) (w : Fin L → ℕ)
    {X_r : Fin N_r → ℝ} (hX : ∀ i, X_r i ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : (tanhMLPSpec 1 w).ParameterIndex → ℝ ↦
      manufacturedStandardLoss1D α w X_r ((tanhMLPSpec 1 w).parameterEquiv v)) := by
  rw [funext fun v ↦ manufacturedStandardLoss1D_apply α w X_r ((tanhMLPSpec 1 w).parameterEquiv v)]
  exact contDiff_const.mul
    (ContDiff.sum fun i _ ↦ (contDiff_manufacturedResidual1D_at_point α w (hX i)).pow 2)

/-- Global `C^∞` parameter-space smoothness of `manufacturedWeightedLoss1D` on `[0, 1]`. -/
theorem contDiff_manufacturedWeightedLoss1D_parameterEquiv (α β : ℝ) (w : Fin L → ℕ)
    {X_r : Fin N_r → ℝ} (hX : ∀ i, X_r i ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : (tanhMLPSpec 1 w).ParameterIndex → ℝ ↦
      manufacturedWeightedLoss1D α β w X_r ((tanhMLPSpec 1 w).parameterEquiv v)) := by
  rw [funext fun v ↦
    manufacturedWeightedLoss1D_apply α β w X_r ((tanhMLPSpec 1 w).parameterEquiv v)]
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
  have hw_i : ContDiff ℝ (⊤ : ℕ∞) (fun v : (tanhMLPSpec 1 w).ParameterIndex → ℝ ↦
      manufacturedWeight1D α β w ((tanhMLPSpec 1 w).parameterEquiv v) (X_r i)) := by
    rw [funext fun v ↦
      manufacturedWeight1D_apply α β w ((tanhMLPSpec 1 w).parameterEquiv v) (X_r i)]
    exact contDiff_const.add
      (contDiff_const.mul (contDiff_singularSource_manufactured_at_point α w (hX i)))
  exact hw_i.mul ((contDiff_manufacturedResidual1D_at_point α w (hX i)).pow 2)

/-- Square-integrability `manufacturedConstrainedNN1D w θ ∈ L^2((0, 1))` for all `θ`. -/
theorem memLp_manufacturedConstrainedNN1D (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters) :
    MemLp (manufacturedConstrainedNN1D w θ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_Ioo_of_continuousOn
    (contDiff_manufacturedConstrainedNN1D w θ (n := 0)).continuous.continuousOn
/-- Uniform boundedness of `|manufacturedExactSol - manufacturedConstrainedNN1D w θ|` on `(0, 1)`.
-/
theorem bddAbove_abs_sub_manufacturedExactSol_manufacturedConstrainedNN1D (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) :
    BddAbove
      ((fun x ↦ |(manufacturedExactSol - manufacturedConstrainedNN1D w θ) x|) '' Ioo (0 : ℝ) 1) :=
  bddAbove_abs_Ioo_of_continuousOn (continuous_manufacturedExactSol.continuousOn.sub
    (contDiff_manufacturedConstrainedNN1D w θ (n := 0)).continuous.continuousOn)

/-- Network parameter tuple `constNNParams 1 w (softplusInv 1)` realizing `manufacturedExactSol`. -/
noncomputable def manufacturedExactParams (w : Fin L → ℕ) : (tanhMLPSpec 1 w).Parameters :=
  constNNParams 1 w (softplusInv 1)
theorem manufacturedExactParams_def (w : Fin L → ℕ) :
    manufacturedExactParams w = constNNParams 1 w (softplusInv 1) := by rfl

/-- **Exact neural realizability of the manufactured solution.**
For every depth `L` and width tuple `w : Fin L → ℕ` (including `baselineWidths`),
`manufacturedConstrainedNN1D w (manufacturedExactParams w) = manufacturedExactSol` on `ℝ`. -/
theorem manufacturedConstrainedNN1D_manufacturedExactParams (w : Fin L → ℕ) :
    manufacturedConstrainedNN1D w (manufacturedExactParams w) = manufacturedExactSol := by
  ext x
  rw [manufacturedConstrainedNN1D_eq, manufacturedExactParams_def, nnOutput1D_constNNParams,
    softplus_softplusInv zero_lt_one, mul_one, manufacturedExactSol_def]
/-- `manufacturedResidual1D` vanishes identically on `ℝ` at `manufacturedExactParams w`. -/
theorem manufacturedResidual1D_manufacturedExactParams (α : ℝ) (w : Fin L → ℕ) (x : ℝ) :
    manufacturedResidual1D α w (manufacturedExactParams w) x = 0 := by
  rw [manufacturedResidual1D_apply, manufacturedConstrainedNN1D_manufacturedExactParams,
    manufacturedExactSol_solves_ode α x]; ring
/-- Zero standard collocation loss at `manufacturedExactParams w` on any collocation set `X_r`. -/
theorem manufacturedStandardLoss1D_manufacturedExactParams (α : ℝ) (w : Fin L → ℕ)
    (X_r : Fin N_r → ℝ) : manufacturedStandardLoss1D α w X_r (manufacturedExactParams w) = 0 := by
  rw [manufacturedStandardLoss1D_def, show manufacturedResidual1D α w (manufacturedExactParams w) =
    0 from funext (manufacturedResidual1D_manufacturedExactParams α w), collocationMSE_zero_right]
/-- Zero weighted collocation loss at `manufacturedExactParams w` on any collocation set `X_r`. -/
theorem manufacturedWeightedLoss1D_manufacturedExactParams (α β : ℝ) (w : Fin L → ℕ)
    (X_r : Fin N_r → ℝ) :
    manufacturedWeightedLoss1D α β w X_r (manufacturedExactParams w) = 0 := by
  rw [manufacturedWeightedLoss1D_def, show manufacturedResidual1D α w (manufacturedExactParams w) =
    0 from funext (manufacturedResidual1D_manufacturedExactParams α w),
    weightedCollocationLoss_zero_right]
/-- Global optimality of `manufacturedExactParams w` for `manufacturedWeightedLoss1D` across the
entire unconstrained parameter space when `0 ≤ β` and `X_r i ∈ [0, 1]`. -/
theorem isMinOn_manufacturedWeightedLoss1D_univ (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) (w : Fin L → ℕ)
    {X_r : Fin N_r → ℝ} (hX : ∀ i, X_r i ∈ Icc (0 : ℝ) 1) :
    IsMinOn (manufacturedWeightedLoss1D α β w X_r) univ (manufacturedExactParams w) :=
  isMinOn_iff.mpr fun θ _ ↦ by
    rw [manufacturedWeightedLoss1D_manufacturedExactParams, manufacturedWeightedLoss1D_def]
    refine weightedCollocationLoss_nonneg (fun i ↦ ?_) _
    rw [manufacturedWeight1D_apply]
    have hs := singularSource_pos (manufacturedConstrainedNN1D_pos w θ (hX i)) α
    linarith [mul_nonneg hβ hs.le]
/-- Zero test-set residual MSE at `manufacturedExactParams w` on any test set `XTest`. -/
theorem manufacturedResidualMSE1D_manufacturedExactParams (α : ℝ) (w : Fin L → ℕ)
    (XTest : Fin NTest → ℝ) :
    manufacturedResidualMSE1D α w XTest (manufacturedExactParams w) = 0 := by
  rw [manufacturedResidualMSE1D_def, residualMSE_def,
    show manufacturedResidual1D α w (manufacturedExactParams w) = 0 from
      funext (manufacturedResidual1D_manufacturedExactParams α w),
    collocationMSE_zero_right]

/-- Zero relative $L^2((0, 1))$ error at `manufacturedExactParams w`. -/
theorem relativeL2Error_manufacturedExactParams (w : Fin L → ℕ) :
    relativeL2Error (Ioo (0 : ℝ) 1) manufacturedExactSol
      (manufacturedConstrainedNN1D w (manufacturedExactParams w)) = 0 := by
  rw [manufacturedConstrainedNN1D_manufacturedExactParams, relativeL2Error_self]
/-- Zero relative $L^\infty((0, 1))$ error at `manufacturedExactParams w`. -/
theorem relativeLInfError_manufacturedExactParams (w : Fin L → ℕ) :
    relativeLInfError (Ioo (0 : ℝ) 1) manufacturedExactSol
      (manufacturedConstrainedNN1D w (manufacturedExactParams w)) = 0 := by
  rw [manufacturedConstrainedNN1D_manufacturedExactParams, relativeLInfError_self]

/-- **End-to-end equivalence for the manufactured-solution verification benchmark.**
For `0 < α`, widths `w`, and parameters `θ`, vanishing relative $L^2$ error, vanishing relative
$L^\infty$ error, agreement with `manufacturedExactSol` on `[0, 1]`, agreement on `(0, 1)`, and
vanishing of `manufacturedResidual1D α w θ` on `(0, 1)` are mutually equivalent. -/
theorem manufacturedBenchmark1D_exact_tfae {α : ℝ} (hα : 0 < α) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) :
    List.TFAE
      [relativeL2Error (Ioo (0 : ℝ) 1) manufacturedExactSol (manufacturedConstrainedNN1D w θ) = 0,
       relativeLInfError (Ioo (0 : ℝ) 1) manufacturedExactSol
        (manufacturedConstrainedNN1D w θ) = 0,
       EqOn (manufacturedConstrainedNN1D w θ) manufacturedExactSol (Icc (0 : ℝ) 1),
       EqOn (manufacturedConstrainedNN1D w θ) manufacturedExactSol (Ioo (0 : ℝ) 1),
       ∀ x ∈ Ioo (0 : ℝ) 1, manufacturedResidual1D α w θ x = 0] := by
  tfae_have 1 ↔ 4 := by
    rw [relativeL2Error_eq_zero_iff_eqOn isOpen_Ioo memLp_manufacturedExactSol
      (memLp_manufacturedConstrainedNN1D w θ) continuous_manufacturedExactSol.continuousOn
      (contDiff_manufacturedConstrainedNN1D w θ (n := 0)).continuous.continuousOn
      l2NormOn_manufacturedExactSol_pos]
    exact ⟨EqOn.symm, EqOn.symm⟩
  tfae_have 2 ↔ 4 := by
    rw [relativeLInfError_eq_zero_iff_eqOn ⟨1 / 2, by norm_num⟩
      (bddAbove_abs_sub_manufacturedExactSol_manufacturedConstrainedNN1D w θ)
      supNormOn_manufacturedExactSol_pos]
    exact ⟨EqOn.symm, EqOn.symm⟩
  tfae_have 3 → 4 := fun h ↦ h.mono Ioo_subset_Icc_self
  tfae_have 4 → 5 := fun h x hx ↦ by
    rw [manufacturedResidual1D_apply, eqOn_deriv_deriv_of_eqOn_Ioo h hx, h hx,
      manufacturedExactSol_solves_ode α x]
    ring
  tfae_have 5 → 3 := fun h ↦
    eqOn_Icc_manufacturedExactSol_of_classical hα
      (contDiff_manufacturedConstrainedNN1D w θ (n := 0)).continuous.continuousOn
      (fun _ _ ↦ (contDiff_manufacturedConstrainedNN1D w θ (n := 2)).contDiffAt)
      (fun _ hx ↦ manufacturedConstrainedNN1D_pos w θ (Ioo_subset_Icc_self hx))
      (manufacturedConstrainedNN1D_zero w θ) (manufacturedConstrainedNN1D_one w θ) fun x hx ↦ by
        have h0 := h x hx
        rw [manufacturedResidual1D_apply] at h0
        linarith
  tfae_finish

/-- Baseline specialization (`baselineWidths`, `α = 1 / 2`) of the manufactured benchmark TFAE. -/
theorem manufacturedBenchmark1D_baseline_half_tfae
    (θ : (tanhMLPSpec 1 baselineWidths).Parameters) :
    List.TFAE
      [relativeL2Error (Ioo (0 : ℝ) 1) manufacturedExactSol
        (manufacturedConstrainedNN1D baselineWidths θ) = 0,
       relativeLInfError (Ioo (0 : ℝ) 1) manufacturedExactSol
        (manufacturedConstrainedNN1D baselineWidths θ) = 0,
       EqOn (manufacturedConstrainedNN1D baselineWidths θ) manufacturedExactSol (Icc (0 : ℝ) 1),
       EqOn (manufacturedConstrainedNN1D baselineWidths θ) manufacturedExactSol (Ioo (0 : ℝ) 1),
       ∀ x ∈ Ioo (0 : ℝ) 1, manufacturedResidual1D (1 / 2) baselineWidths θ x = 0] :=
  manufacturedBenchmark1D_exact_tfae (by norm_num) baselineWidths θ

end ManufacturedNN

end Papers.arxiv_2609_19335
