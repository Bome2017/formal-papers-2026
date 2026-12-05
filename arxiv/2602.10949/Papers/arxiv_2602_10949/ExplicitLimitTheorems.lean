module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Kogler, Tassilo Schwarz, Samuel
   Kittle, "Optimal Initialization in Depth: Lyapunov Initialization and Limit Theorems for Deep
   Leaky ReLU Networks", arXiv:2602.10949 (v2), https://arxiv.org/abs/2602.10949v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.AdditiveCocycle
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Papers.arxiv_2602_10949.Defs
public import Papers.arxiv_2602_10949.Moments

import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Papers.arxiv_2602_10949.LimitTheoremsCore
import Papers.arxiv_2602_10949.SphericalCLTSupport
import Papers.arxiv_2602_10949.SphericalDoeblin
import Papers.arxiv_2602_10949.SphericalStationary
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Explicit Law of Large Numbers, Central Limit Theorem, and LLN Counterexamples

Explicit limit theorems and counterexamples for deep Leaky ReLU and ReLU neural networks from
Constantin Kogler, Tassilo Schwarz, and Samuel Kittle, *Optimal Initialization in Depth:
Lyapunov Initialization and Limit Theorems for Deep Leaky ReLU Networks* (`arXiv:2602.10949v2`),
formalized under standard Lean axioms.

- **Main declarations**: `ExplicitLeakyReLULLN_gen_of_entryDensity`,
  `ExplicitLeakyReLULLN_gen_of_orthogonalDensity`, `ExplicitLeakyReLULLN_of_entryDensity`,
  `ExplicitLeakyReLULLN_of_orthogonalDensity`, `ExplicitLeakyReLULLN`,
  `witness_ExplicitLeakyReLULLN_entryDensity`, `witness_ExplicitLeakyReLULLN_entryDensity_one`,
  `witness_ExplicitLeakyReLULLN_orthogonalDensity`,
  `witness_ExplicitLeakyReLULLN_orthogonalDensity_one`,
  `ExplicitLeakyReLUCLT_nonneg_variance`, `ExplicitLeakyReLUCLT_gen_of_entryDensity`,
  `ExplicitLeakyReLUCLT_of_entryDensity`, `ExplicitLeakyReLUCLT_of_orthogonalDensity`,
  `not_explicitLeakyReLUCLT_pos_variance_orthogonal_one`,
  `not_explicitLeakyReLUCLT_pos_variance_orthogonal_neg_one`, `relu_gaussian_pos_prob_zero`,
  `relu_gaussian_ae_eventually_zero`, `LLNCounterexample_relu_gaussian`,
  `LLNCounterexample_uniform_pos_gen`, `LLNCounterexample_uniform_pos`,
  `LLNCounterexample_uniform_pos_pointwise_gen`, `LLNCounterexample_uniform_pos_pointwise`,
  `ExplicitLeakyReLULLN_holds_uniform_pos_one_neg_alpha`,
  `not_LLNCounterexample_uniform_pos_neg_alpha`.
- **Source correspondence (`arXiv:2602.10949v2`)**: `\label{ExplicitLeakyReLULLN}`,
  `\label{Lemma:LLNCounterexample}`.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_10949

open MeasureTheory ProbabilityTheory Topology Set Filter
open scoped ENNReal NNReal Matrix Papers.arxiv_2602_10949

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Mat[" d "]" => Matrix (Fin d) (Fin d) ℝ
local notation "GLMat[" d "]" => Matrix.GeneralLinearGroup (Fin d) ℝ
local notation "Orth[" d "]" => Matrix.orthogonalGroup (Fin d) ℝ

/-! ### 1. Explicit Law of Large Numbers -/

/-- Explicit Law of Large Numbers for generalized Leaky ReLU networks under
`EntryDensityAssumptions d μ` (`1 ≤ d`). -/
theorem ExplicitLeakyReLULLN_gen_of_entryDensity {d : ℕ} [NeZero d]
    {μ : Measure Mat[d]} (hμ : EntryDensityAssumptions d μ)
    {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    ∃ lam : ℝ,
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
          atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean d, ∫ ω,
        |(1 / (l : ℝ)) * (Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀.1 ω l‖ -
          Real.log ‖x₀.1‖) - lam| ∂(matrixPathMeasure μ)) atTop (𝓝 0) ∧
      (∀ ν : Measure (RaySpace d), IsProbabilityMeasure ν →
        IsActionStationary (leakyActionMeasure α₁ α₂ h₁ h₂ μ) ν →
        lam = ∫ r, ∫ W, homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r
          ∂(matrixToGLMeasure μ) ∂ν) := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact UniqueStatLeakyReLULLN_mat μ hμ.ae_isUnit_det h₁ h₂
    (hasUniqueActionStationaryProb_leakyActionMeasure_of_entryDensity hμ h₁ h₂)
    (by simpa only [pow_one] using integrable_log_matrixNormMax_pow_of_entryDensity hμ 1)

/-- Explicit Law of Large Numbers for generalized Leaky ReLU networks under
`OrthogonalDensityAssumptions d η μ` (`1 ≤ d`). -/
theorem ExplicitLeakyReLULLN_gen_of_orthogonalDensity {d : ℕ} [NeZero d]
    {η : ℝ} {μ : Measure Mat[d]} (hμ : OrthogonalDensityAssumptions d η μ)
    {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    ∃ lam : ℝ,
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
          atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean d, ∫ ω,
        |(1 / (l : ℝ)) * (Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀.1 ω l‖ -
          Real.log ‖x₀.1‖) - lam| ∂(matrixPathMeasure μ)) atTop (𝓝 0) ∧
      (∀ ν : Measure (RaySpace d), IsProbabilityMeasure ν →
        IsActionStationary (leakyActionMeasure α₁ α₂ h₁ h₂ μ) ν →
        lam = ∫ r, ∫ W, homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r
          ∂(matrixToGLMeasure μ) ∂ν) := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact UniqueStatLeakyReLULLN_mat μ hμ.ae_isUnit_det h₁ h₂
    (hasUniqueActionStationaryProb_leakyActionMeasure_of_orthogonalDensity hμ h₁ h₂)
    (by simpa only [pow_one] using integrable_log_matrixNormMax_pow_of_orthogonalDensity hμ 1)

/-- Explicit Law of Large Numbers for `leakyReLU α` (`α ≠ 0`) under
`EntryDensityAssumptions d μ` (`1 ≤ d`). -/
theorem ExplicitLeakyReLULLN_of_entryDensity {d : ℕ} [NeZero d]
    {μ : Measure Mat[d]} (hμ : EntryDensityAssumptions d μ) {α : ℝ} (hα : α ≠ 0) :
    ∃ lam : ℝ,
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (leakyReLU α) x₀ ω l‖)
          atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean d, ∫ ω,
        |(1 / (l : ℝ)) * (Real.log ‖networkActivation (leakyReLU α) x₀.1 ω l‖ -
          Real.log ‖x₀.1‖) - lam| ∂(matrixPathMeasure μ)) atTop (𝓝 0) ∧
      (∀ ν : Measure (RaySpace d), IsProbabilityMeasure ν →
        IsActionStationary (leakyActionMeasure 1 α one_ne_zero hα μ) ν →
        lam = ∫ r, ∫ W, homCocycle (genLeakyReLUPosHom 1 α one_ne_zero hα W) r
          ∂(matrixToGLMeasure μ) ∂ν) := by
  rw [leakyReLU_eq_genLeakyReLU α]
  exact ExplicitLeakyReLULLN_gen_of_entryDensity hμ one_ne_zero hα

/-- Explicit Law of Large Numbers for `leakyReLU α` (`α ≠ 0`) under
`OrthogonalDensityAssumptions d η μ` (`1 ≤ d`). -/
theorem ExplicitLeakyReLULLN_of_orthogonalDensity {d : ℕ} [NeZero d]
    {η : ℝ} {μ : Measure Mat[d]} (hμ : OrthogonalDensityAssumptions d η μ)
    {α : ℝ} (hα : α ≠ 0) :
    ∃ lam : ℝ,
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (leakyReLU α) x₀ ω l‖)
          atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean d, ∫ ω,
        |(1 / (l : ℝ)) * (Real.log ‖networkActivation (leakyReLU α) x₀.1 ω l‖ -
          Real.log ‖x₀.1‖) - lam| ∂(matrixPathMeasure μ)) atTop (𝓝 0) ∧
      (∀ ν : Measure (RaySpace d), IsProbabilityMeasure ν →
        IsActionStationary (leakyActionMeasure 1 α one_ne_zero hα μ) ν →
        lam = ∫ r, ∫ W, homCocycle (genLeakyReLUPosHom 1 α one_ne_zero hα W) r
          ∂(matrixToGLMeasure μ) ∂ν) := by
  rw [leakyReLU_eq_genLeakyReLU α]
  exact ExplicitLeakyReLULLN_gen_of_orthogonalDensity hμ one_ne_zero hα

/-- Explicit Law of Large Numbers for `leakyReLU α` (`α ≠ 0`) under either
`EntryDensityAssumptions d μ` or `OrthogonalDensityAssumptions d η μ` (`1 ≤ d`). -/
theorem ExplicitLeakyReLULLN {d : ℕ} [NeZero d] {η : ℝ} {μ : Measure Mat[d]}
    (hμ : EntryDensityAssumptions d μ ∨ OrthogonalDensityAssumptions d η μ)
    {α : ℝ} (hα : α ≠ 0) :
    ∃ lam : ℝ,
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (leakyReLU α) x₀ ω l‖)
          atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean d, ∫ ω,
        |(1 / (l : ℝ)) * (Real.log ‖networkActivation (leakyReLU α) x₀.1 ω l‖ -
          Real.log ‖x₀.1‖) - lam| ∂(matrixPathMeasure μ)) atTop (𝓝 0) ∧
      (∀ ν : Measure (RaySpace d), IsProbabilityMeasure ν →
        IsActionStationary (leakyActionMeasure 1 α one_ne_zero hα μ) ν →
        lam = ∫ r, ∫ W, homCocycle (genLeakyReLUPosHom 1 α one_ne_zero hα W) r
          ∂(matrixToGLMeasure μ) ∂ν) :=
  hμ.elim (fun hE ↦ ExplicitLeakyReLULLN_of_entryDensity hE hα)
    (fun hO ↦ ExplicitLeakyReLULLN_of_orthogonalDensity hO hα)

/-- Unconditional non-vacuity witness for `ExplicitLeakyReLULLN_of_entryDensity` at `d = 2`. -/
theorem witness_ExplicitLeakyReLULLN_entryDensity :
    NeZero (2 : ℕ) ∧ EntryDensityAssumptions 2 (iidGaussianMatrixMeasure 2 1) ∧
      ((1 / 2 : ℝ) ≠ 0) :=
  ⟨⟨by omega⟩, witness_entryDensityAssumptions_two, by norm_num⟩

/-- Unconditional non-vacuity witness for `ExplicitLeakyReLULLN_of_entryDensity` at `d = 1`. -/
theorem witness_ExplicitLeakyReLULLN_entryDensity_one :
    NeZero (1 : ℕ) ∧
      EntryDensityAssumptions 1 (uniformMatrixMeasure 1 (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2)) ∧
      ((1 / 2 : ℝ) ≠ 0) :=
  ⟨⟨by omega⟩, witness_entryDensityAssumptions_one_uniform_half, by norm_num⟩

/-- Unconditional non-vacuity witness for `ExplicitLeakyReLULLN_of_orthogonalDensity` (and the
strict-variance orthogonal CLT) at `d = 2`. -/
theorem witness_ExplicitLeakyReLULLN_orthogonalDensity :
    NeZero (2 : ℕ) ∧ OrthogonalDensityAssumptions 2 1 (scaledOrthogonalHaar 2 1) ∧
      ((1 / 2 : ℝ) ≠ 0) ∧ |(1 / 2 : ℝ)| ≠ 1 :=
  ⟨⟨by omega⟩, witness_orthogonalDensityAssumptions_two, by norm_num, by norm_num⟩

/-- Unconditional non-vacuity witness for `ExplicitLeakyReLULLN_of_orthogonalDensity` (and the
strict-variance orthogonal CLT) at `d = 1`. -/
theorem witness_ExplicitLeakyReLULLN_orthogonalDensity_one :
    NeZero (1 : ℕ) ∧ OrthogonalDensityAssumptions 1 1 (scaledOrthogonalHaar 1 1) ∧
      ((1 / 2 : ℝ) ≠ 0) ∧ |(1 / 2 : ℝ)| ≠ 1 :=
  ⟨⟨by omega⟩, witness_orthogonalDensityAssumptions_one, by norm_num, by norm_num⟩

/-! ### 2. Explicit Central Limit Theorem and Orthogonal Boundary Counterexamples -/

/-- Strict-variance Central Limit Theorem (`0 < γ`) for generalized Leaky ReLU networks under
`EntryDensityAssumptions d μ` (`1 ≤ d`). -/
theorem ExplicitLeakyReLUCLT_gen_of_entryDensity {d : ℕ} [NeZero d]
    {μ : Measure Mat[d]} [IsProbabilityMeasure μ] (hμ : EntryDensityAssumptions d μ)
    {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    ∃ lam : ℝ,
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
          atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean d, ∫ ω,
        |(1 / (l : ℝ)) * (Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀.1 ω l‖ -
          Real.log ‖x₀.1‖) - lam| ∂(matrixPathMeasure μ)) atTop (𝓝 0) ∧
      ∃ γ : ℝ≥0, 0 < (γ : ℝ) ∧ ∀ x₀ : Euc[d], x₀ ≠ 0 →
        TendstoInDistribution
          (fun (l : ℕ) (ω : ℕ → Mat[d]) ↦
            (Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖ - (l : ℝ) * lam) /
              Real.sqrt (l : ℝ))
          atTop (id : ℝ → ℝ) (fun _ ↦ matrixPathMeasure μ) (gaussianReal 0 γ) := by
  have _ : IsProbabilityMeasure (matrixToGLMeasure μ) := hμ.isProbabilityMeasure_matrixToGLMeasure
  have hint2 := integrable_log_matrixNormMax_pow_of_entryDensity hμ 2
  obtain ⟨ν, hν_prob, hν_stat, -, -, γ, ⟨ψ, -, hγ_eq⟩, hclt⟩ :=
    GeneralCLT_mat μ hμ.ae_isUnit_det h₁ h₂
      (exists_doeblinMinorized_leakyActionMeasure_of_entryDensity hμ h₁ h₂) hint2
  have _ : IsProbabilityMeasure ν := hν_prob
  let lam0 := ∫ r, ∫ W, homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r
    ∂(matrixToGLMeasure μ) ∂ν
  have hγ_pos : 0 < (γ : ℝ) := by
    rw [hγ_eq]
    exact GeneralCLT_variance_pos_of_exists_ne (matrixToGLMeasure μ) h₁ h₂ hint2 ψ lam0
      (exists_ne_support_of_entryDensity hμ h₁ h₂ ψ lam0)
  obtain ⟨lam, hlln_ae, hlln_L1, hlam_eq⟩ := ExplicitLeakyReLULLN_gen_of_entryDensity hμ h₁ h₂
  rw [← hlam_eq ν hν_prob hν_stat] at hclt
  exact ⟨lam, hlln_ae, hlln_L1, γ, hγ_pos, hclt⟩

/-- Strict-variance Central Limit Theorem (`0 < γ`) for `leakyReLU α` (`α ≠ 0`, `1 ≤ d`) under
`EntryDensityAssumptions d μ`. -/
theorem ExplicitLeakyReLUCLT_of_entryDensity {d : ℕ} [NeZero d]
    {μ : Measure Mat[d]} [IsProbabilityMeasure μ] (hμ : EntryDensityAssumptions d μ)
    {α : ℝ} (hα : α ≠ 0) :
    ∃ lam : ℝ,
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (leakyReLU α) x₀ ω l‖)
          atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean d, ∫ ω,
        |(1 / (l : ℝ)) * (Real.log ‖networkActivation (leakyReLU α) x₀.1 ω l‖ -
          Real.log ‖x₀.1‖) - lam| ∂(matrixPathMeasure μ)) atTop (𝓝 0) ∧
      ∃ γ : ℝ≥0, 0 < (γ : ℝ) ∧ ∀ x₀ : Euc[d], x₀ ≠ 0 →
        TendstoInDistribution
          (fun (l : ℕ) (ω : ℕ → Mat[d]) ↦
            (Real.log ‖networkActivation (leakyReLU α) x₀ ω l‖ - (l : ℝ) * lam) /
              Real.sqrt (l : ℝ))
          atTop (id : ℝ → ℝ) (fun _ ↦ matrixPathMeasure μ) (gaussianReal 0 γ) := by
  rw [leakyReLU_eq_genLeakyReLU α]
  exact ExplicitLeakyReLUCLT_gen_of_entryDensity hμ one_ne_zero hα

/-- Strict-variance Central Limit Theorem (`0 < γ`) for `leakyReLU α` (`α ≠ 0`, `|α| ≠ 1`,
`1 ≤ d`) under `OrthogonalDensityAssumptions d η μ`. -/
theorem ExplicitLeakyReLUCLT_of_orthogonalDensity {d : ℕ} [NeZero d] {η : ℝ}
    {μ : Measure Mat[d]} [IsProbabilityMeasure μ] (hμ : OrthogonalDensityAssumptions d η μ)
    {α : ℝ} (hα : α ≠ 0) (habs : |α| ≠ 1) :
    ∃ lam : ℝ,
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (leakyReLU α) x₀ ω l‖)
          atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean d, ∫ ω,
        |(1 / (l : ℝ)) * (Real.log ‖networkActivation (leakyReLU α) x₀.1 ω l‖ -
          Real.log ‖x₀.1‖) - lam| ∂(matrixPathMeasure μ)) atTop (𝓝 0) ∧
      ∃ γ : ℝ≥0, 0 < (γ : ℝ) ∧ ∀ x₀ : Euc[d], x₀ ≠ 0 →
        TendstoInDistribution
          (fun (l : ℕ) (ω : ℕ → Mat[d]) ↦
            (Real.log ‖networkActivation (leakyReLU α) x₀ ω l‖ - (l : ℝ) * lam) /
              Real.sqrt (l : ℝ))
          atTop (id : ℝ → ℝ) (fun _ ↦ matrixPathMeasure μ) (gaussianReal 0 γ) := by
  have _ : IsProbabilityMeasure (matrixToGLMeasure μ) := hμ.isProbabilityMeasure_matrixToGLMeasure
  have hint2 := integrable_log_matrixNormMax_pow_of_orthogonalDensity hμ 2
  obtain ⟨ν, hν_prob, hν_stat, -, -, γ, ⟨ψ, -, hγ_eq⟩, hclt⟩ :=
    GeneralCLT_mat μ hμ.ae_isUnit_det one_ne_zero hα
      (exists_doeblinMinorized_leakyActionMeasure_of_orthogonalDensity hμ one_ne_zero hα) hint2
  have _ : IsProbabilityMeasure ν := hν_prob
  let lam0 := ∫ r, ∫ W, homCocycle (genLeakyReLUPosHom 1 α one_ne_zero hα W) r
    ∂(matrixToGLMeasure μ) ∂ν
  have hγ_pos : 0 < (γ : ℝ) := by
    rw [hγ_eq]
    exact GeneralCLT_variance_pos_of_exists_ne (matrixToGLMeasure μ) one_ne_zero hα hint2 ψ lam0
      (exists_ne_support_of_orthogonalDensity hμ hα habs hν_stat ψ lam0)
  obtain ⟨lam, hlln_ae, hlln_L1, hlam_eq⟩ := ExplicitLeakyReLULLN_of_orthogonalDensity hμ hα
  rw [← hlam_eq ν hν_prob hν_stat] at hclt
  exact ⟨lam, hlln_ae, hlln_L1, γ, hγ_pos, fun x₀ hx₀ ↦ by
    simpa only [leakyReLU_eq_genLeakyReLU α] using hclt x₀ hx₀⟩

/-- General Central Limit Theorem with `0 ≤ γ` for `leakyReLU α` (`α ≠ 0`, `1 ≤ d`) under either
`EntryDensityAssumptions d μ` or `OrthogonalDensityAssumptions d η μ`, paired with the LLN
Lyapunov exponent `lam`. -/
theorem ExplicitLeakyReLUCLT_nonneg_variance {d : ℕ} [NeZero d] {η : ℝ}
    {μ : Measure Mat[d]} [IsProbabilityMeasure μ]
    (hμ : EntryDensityAssumptions d μ ∨ OrthogonalDensityAssumptions d η μ)
    {α : ℝ} (hα : α ≠ 0) :
    ∃ lam : ℝ,
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (leakyReLU α) x₀ ω l‖)
          atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean d, ∫ ω,
        |(1 / (l : ℝ)) * (Real.log ‖networkActivation (leakyReLU α) x₀.1 ω l‖ -
          Real.log ‖x₀.1‖) - lam| ∂(matrixPathMeasure μ)) atTop (𝓝 0) ∧
      ∃ γ : ℝ≥0, ∀ x₀ : Euc[d], x₀ ≠ 0 →
        TendstoInDistribution
          (fun (l : ℕ) (ω : ℕ → Mat[d]) ↦
            (Real.log ‖networkActivation (leakyReLU α) x₀ ω l‖ - (l : ℝ) * lam) /
              Real.sqrt (l : ℝ))
          atTop (id : ℝ → ℝ) (fun _ ↦ matrixPathMeasure μ) (gaussianReal 0 γ) := by
  rcases hμ with hE | hO
  · obtain ⟨lam, hlln_ae, hlln_L1, γ, -, hclt⟩ := ExplicitLeakyReLUCLT_of_entryDensity hE hα
    exact ⟨lam, hlln_ae, hlln_L1, γ, hclt⟩
  · obtain ⟨ν, hν_prob, hν_stat, -, -, γ, -, hclt⟩ :=
      GeneralCLT_mat μ hO.ae_isUnit_det one_ne_zero hα
        (exists_doeblinMinorized_leakyActionMeasure_of_orthogonalDensity hO one_ne_zero hα)
        (integrable_log_matrixNormMax_pow_of_orthogonalDensity hO 2)
    obtain ⟨lam, hlln_ae, hlln_L1, hlam_eq⟩ := ExplicitLeakyReLULLN_of_orthogonalDensity hO hα
    rw [← hlam_eq ν hν_prob hν_stat] at hclt
    exact ⟨lam, hlln_ae, hlln_L1, γ, fun x₀ hx₀ ↦ by
      simpa only [leakyReLU_eq_genLeakyReLU α] using hclt x₀ hx₀⟩

private lemma continuous_matAct_uncurry {d : ℕ} :
    Continuous (fun p : Mat[d] × Euc[d] ↦ matAct p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  change Continuous (fun p : Mat[d] × Euc[d] ↦ (matAct p.1 p.2).ofLp i)
  have heq : (fun p : Mat[d] × Euc[d] ↦ (matAct p.1 p.2).ofLp i) =
      fun p ↦ ∑ j : Fin d, p.1 i j * p.2.ofLp j := by
    ext p; simp [matAct_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact Finset.induction_on (Finset.univ : Finset (Fin d)) (by simpa using continuous_const)
    fun j s hjs ih ↦ by
      simp_rw [Finset.sum_insert hjs]
      exact (((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
        ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))).add ih
private lemma continuous_networkActivation_uncurry {d : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∀ l : ℕ, Continuous (fun p : Euc[d] × (ℕ → Mat[d]) ↦ networkActivation φ p.1 p.2 l)
  | 0 => continuous_fst
  | l + 1 => (continuous_applyActivation hφ).comp <| continuous_matAct_uncurry.comp <|
      ((continuous_apply l).comp continuous_snd).prodMk
        (continuous_networkActivation_uncurry hφ l)
private lemma measurable_networkActivation_of_continuous {d : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (x₀ : Euc[d]) (l : ℕ) : Measurable (fun ω : ℕ → Mat[d] ↦ networkActivation φ x₀ ω l) :=
  ((continuous_networkActivation_uncurry hφ l).comp
    (continuous_const.prodMk continuous_id)).measurable
private lemma ae_scaledOrthogonalHaar_eq_smul {d : ℕ} {η : ℝ} :
    ∀ᵐ W : Mat[d] ∂(scaledOrthogonalHaar d η), ∃ Q : Orth[d], W = η • (Q : Mat[d]) := by
  rw [ae_iff]
  have hset : MeasurableSet {W : Mat[d] | ∃ Q : Orth[d], W = η • (Q : Mat[d])} := by
    have heq : {W : Mat[d] | ∃ Q : Orth[d], W = η • (Q : Mat[d])} =
        range (fun Q : Orth[d] ↦ η • (Q : Mat[d])) := by ext W; simp [eq_comm]
    rw [heq]
    exact (isCompact_range (continuous_subtype_val.const_smul η)).isClosed.measurableSet
  have hm : Measurable (fun Q : Orth[d] ↦ η • (Q : Mat[d])) :=
    (continuous_subtype_val.const_smul η).measurable
  change (scaledOrthogonalHaar d η) {W : Mat[d] | ∃ Q : Orth[d], W = η • (Q : Mat[d])}ᶜ = 0
  rw [scaledOrthogonalHaar_def, Measure.map_apply hm hset.compl]
  have hemp : ((fun Q : Orth[d] ↦ η • (Q : Mat[d])) ⁻¹'
      {W : Mat[d] | ∃ Q : Orth[d], W = η • (Q : Mat[d])}ᶜ) = ∅ := by
    ext Q; simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false,
      not_not]; exact ⟨Q, rfl⟩
  rw [hemp, measure_empty]
private lemma norm_applyActivation_leakyReLU_neg_one {d : ℕ} (v : Euc[d]) :
    ‖applyActivation (leakyReLU (-1)) v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, applyActivation_ofLp, leakyReLU_apply, neg_one_mul]
  rw [show max (v.ofLp i) (-v.ofLp i) = |v.ofLp i| from rfl, abs_abs]
private lemma ae_norm_scaledOrthogonalHaar_neg_one {d : ℕ} {η : ℝ} (hη : 0 < η) (x₀ : Euc[d]) :
    ∀ᵐ ω ∂(matrixPathMeasure (scaledOrthogonalHaar d η)), ∀ l : ℕ,
      ‖networkActivation (leakyReLU (-1)) x₀ ω l‖ = η ^ l * ‖x₀‖ := by
  have hall : ∀ k : ℕ, ∀ᵐ ω : ℕ → Mat[d] ∂(matrixPathMeasure (scaledOrthogonalHaar d η)),
      ∃ Q : Orth[d], ω k = η • (Q : Mat[d]) := fun k ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ scaledOrthogonalHaar d η)
      k).quasiMeasurePreserving.ae ae_scaledOrthogonalHaar_eq_smul
  filter_upwards [ae_all_iff.mpr hall] with ω hω l
  induction l with
  | zero => simp
  | succ l ih =>
    obtain ⟨Q, hQ⟩ := hω l
    rw [networkActivation_succ, norm_applyActivation_leakyReLU_neg_one, hQ]
    have hact : matAct (η • (Q : Mat[d])) (networkActivation (leakyReLU (-1)) x₀ ω l) =
        η • orthToLinearIsometryEquiv Q (networkActivation (leakyReLU (-1)) x₀ ω l) := by
      ext i; simp [orthToLinearIsometryEquiv_apply, matAct_apply]
    rw [hact, norm_smul, Real.norm_of_nonneg hη.le, LinearIsometryEquiv.norm_map, ih]; ring
private lemma not_explicit_clt_pos_variance_of_ae_norm_eq {d : ℕ} [NeZero d] {μ : Measure Mat[d]}
    [IsProbabilityMeasure μ] {φ : ℝ → ℝ} (hφ : Continuous φ) {η : ℝ} (hη : 0 < η)
    (hae_all : ∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ), ∀ l : ℕ,
      ‖networkActivation φ x₀ ω l‖ = η ^ l * ‖x₀‖) :
    ¬ ∃ lam : ℝ,
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
        Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * Real.log ‖networkActivation φ x₀ ω l‖)
          atTop (𝓝 lam)) ∧
      ∃ γ : ℝ≥0, 0 < (γ : ℝ) ∧ ∀ x₀ : Euc[d], x₀ ≠ 0 →
        TendstoInDistribution
          (fun (l : ℕ) (ω : ℕ → Mat[d]) ↦
            (Real.log ‖networkActivation φ x₀ ω l‖ - (l : ℝ) * lam) / Real.sqrt (l : ℝ))
          atTop (id : ℝ → ℝ) (fun _ ↦ matrixPathMeasure μ) (gaussianReal 0 γ) := by
  rintro ⟨lam, hlln, γ, hγ_pos, hclt⟩
  let x₀ : Euc[d] := WithLp.toLp 2 fun _ ↦ 1
  have hx₀ : x₀ ≠ 0 := fun h ↦
    one_ne_zero (congrArg (fun v : Euc[d] ↦ v.ofLp ⟨0, NeZero.pos d⟩) h)
  have hlln_log : ∀ᵐ ω ∂(matrixPathMeasure μ),
      Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * Real.log ‖networkActivation φ x₀ ω l‖)
        atTop (𝓝 (Real.log η)) := (hae_all x₀ hx₀).mono fun ω hω ↦ by
    have h0 : Tendsto (fun l : ℕ ↦ Real.log η + (1 / (l : ℝ)) * Real.log ‖x₀‖) atTop
        (𝓝 (Real.log η + 0)) := tendsto_const_nhds.add (by
      simpa only [one_div, zero_mul, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log ‖x₀‖))
    rw [add_zero] at h0
    refine h0.congr' (eventually_gt_atTop 0 |>.mono fun l hl ↦ ?_)
    have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
    dsimp only; rw [hω l, Real.log_mul (pow_pos hη l).ne' (norm_pos_iff.mpr hx₀).ne', Real.log_pow]
    field_simp [hl0]
  have hlam : lam = Real.log η := by
    obtain ⟨ω, h1, h2⟩ := ((hlln x₀ hx₀).and hlln_log).exists; exact tendsto_nhds_unique h1 h2
  rw [hlam] at hclt
  let P := matrixPathMeasure μ
  let X : ℕ → (ℕ → Mat[d]) → ℝ := fun l ω ↦
    (Real.log ‖networkActivation φ x₀ ω l‖ - (l : ℝ) * Real.log η) / Real.sqrt (l : ℝ)
  have hX_ae : ∀ᵐ ω ∂P, Tendsto (fun l : ℕ ↦ X l ω) atTop (𝓝 0) :=
    (hae_all x₀ hx₀).mono fun ω hω ↦ by
      have hconst : Tendsto (fun l : ℕ ↦ Real.log ‖x₀‖ / Real.sqrt (l : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
          (tendsto_inv_atTop_zero.comp
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (Real.log ‖x₀‖)
      refine hconst.congr' (eventually_gt_atTop 0 |>.mono fun l _ ↦ ?_)
      dsimp only [X]
      rw [hω l, Real.log_mul (pow_pos hη l).ne' (norm_pos_iff.mpr hx₀).ne', Real.log_pow]; ring
  have hX_meas (l : ℕ) : Measurable (X l) :=
    (((measurable_networkActivation_of_continuous hφ x₀ l).norm.log).sub
      measurable_const).div_const _
  have hX_dirac : TendstoInDistribution X atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 0) := by
    have htd := (tendstoInMeasure_of_tendsto_ae (fun l ↦ (hX_meas l).aestronglyMeasurable)
      hX_ae).tendstoInDistribution (fun l ↦ (hX_meas l).aemeasurable)
    have hid_map : P.map (fun _ : ℕ → Mat[d] ↦ (0 : ℝ)) = Measure.dirac 0 := by
      rw [Measure.map_const, measure_univ, one_smul]
    have _ : IsProbabilityMeasure (P.map (fun _ : ℕ → Mat[d] ↦ (0 : ℝ))) :=
      ⟨by rw [hid_map]; exact measure_univ⟩
    have h_eq : (⟨gaussianReal (0 : ℝ) 0, inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨P.map (fun _ : ℕ → Mat[d] ↦ (0 : ℝ)), inferInstance⟩ := Subtype.ext <| by
      change gaussianReal (0 : ℝ) 0 = P.map (fun _ : ℕ → Mat[d] ↦ (0 : ℝ))
      rw [gaussianReal_zero_var, hid_map]
    have htd' := htd.tendsto; rw [← h_eq] at htd'
    exact ⟨fun l ↦ (hX_meas l).aemeasurable, aemeasurable_id,
      by simpa only [Measure.map_id] using htd'⟩
  have ht0 := hX_dirac.tendsto_charFun 1; have ht1 := (hclt x₀ hx₀).tendsto_charFun 1
  rw [Measure.map_id] at ht0 ht1; have hcf := tendsto_nhds_unique ht0 ht1
  simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_zero,
    Complex.ofReal_one, one_pow, zero_sub, zero_div, mul_one,
    Complex.exp_eq_exp_iff_exists_int] at hcf
  obtain ⟨k, hk⟩ := hcf
  have him : (0 : ℝ) = (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.neg_im, Complex.div_ofReal_im, Complex.add_im, Complex.mul_im] using
      congrArg Complex.im hk
  have hk0 : k = 0 := by
    by_contra hkne
    exact mul_ne_zero (Int.cast_ne_zero.mpr hkne) (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      him.symm
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
  have hγ0 : (γ : ℝ) = 0 := by
    simpa [Complex.neg_re, Complex.div_ofReal_re] using congrArg Complex.re hk
  linarith

/-- Sharpness counterexample for `ExplicitLeakyReLUCLT` at `α = 1`: under
`μ = scaledOrthogonalHaar d η` (`η > 0`), `‖X_l‖ = η^l ‖x₀‖` almost surely, so `γ = 0` and no
`0 < γ` satisfies the CLT conclusion. -/
theorem not_explicitLeakyReLUCLT_pos_variance_orthogonal_one {d : ℕ} [NeZero d] {η : ℝ}
    (hη : 0 < η) :
    let μ : Measure Mat[d] := scaledOrthogonalHaar d η
    OrthogonalDensityAssumptions d η μ ∧
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ), ∀ l : ℕ,
        ‖networkActivation (leakyReLU 1) x₀ ω l‖ = η ^ l * ‖x₀‖) ∧
      ¬ ∃ lam : ℝ,
        (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
          Tendsto (fun l : ℕ ↦
            (1 / (l : ℝ)) * Real.log ‖networkActivation (leakyReLU 1) x₀ ω l‖)
            atTop (𝓝 lam)) ∧
        ∃ γ : ℝ≥0, 0 < (γ : ℝ) ∧ ∀ x₀ : Euc[d], x₀ ≠ 0 →
          TendstoInDistribution
            (fun (l : ℕ) (ω : ℕ → Mat[d]) ↦
              (Real.log ‖networkActivation (leakyReLU 1) x₀ ω l‖ - (l : ℝ) * lam) /
                Real.sqrt (l : ℝ))
            atTop (id : ℝ → ℝ) (fun _ ↦ matrixPathMeasure μ) (gaussianReal 0 γ) := by
  intro μ
  obtain ⟨hOrth, -, -, hae_norm, -⟩ :=
    not_generalCLT_pos_variance_orthogonal_linear (d := d) hη
  have hcont : Continuous (leakyReLU 1) := by
    rw [leakyReLU_eq_genLeakyReLU]; exact continuous_genLeakyReLU 1 1
  exact ⟨hOrth, hae_norm, not_explicit_clt_pos_variance_of_ae_norm_eq hcont hη hae_norm⟩

/-- Sharpness counterexample for `ExplicitLeakyReLUCLT` at `α = -1`: under
`μ = scaledOrthogonalHaar d η` (`η > 0`), `|leakyReLU (-1) t| = |t|` preserves Euclidean norms,
so `‖X_l‖ = η^l ‖x₀‖` almost surely, `γ = 0`, and no `0 < γ` satisfies the CLT conclusion. -/
theorem not_explicitLeakyReLUCLT_pos_variance_orthogonal_neg_one {d : ℕ} [NeZero d] {η : ℝ}
    (hη : 0 < η) :
    let μ : Measure Mat[d] := scaledOrthogonalHaar d η
    OrthogonalDensityAssumptions d η μ ∧
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ), ∀ l : ℕ,
        ‖networkActivation (leakyReLU (-1)) x₀ ω l‖ = η ^ l * ‖x₀‖) ∧
      ¬ ∃ lam : ℝ,
        (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
          Tendsto (fun l : ℕ ↦
            (1 / (l : ℝ)) * Real.log ‖networkActivation (leakyReLU (-1)) x₀ ω l‖)
            atTop (𝓝 lam)) ∧
        ∃ γ : ℝ≥0, 0 < (γ : ℝ) ∧ ∀ x₀ : Euc[d], x₀ ≠ 0 →
          TendstoInDistribution
            (fun (l : ℕ) (ω : ℕ → Mat[d]) ↦
              (Real.log ‖networkActivation (leakyReLU (-1)) x₀ ω l‖ - (l : ℝ) * lam) /
                Real.sqrt (l : ℝ))
            atTop (id : ℝ → ℝ) (fun _ ↦ matrixPathMeasure μ) (gaussianReal 0 γ) := by
  intro μ
  have hcont : Continuous (leakyReLU (-1)) := by
    rw [leakyReLU_eq_genLeakyReLU]; exact continuous_genLeakyReLU 1 (-1)
  have hae_norm : ∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ), ∀ l : ℕ,
      ‖networkActivation (leakyReLU (-1)) x₀ ω l‖ = η ^ l * ‖x₀‖ :=
    fun x₀ _ ↦ ae_norm_scaledOrthogonalHaar_neg_one hη x₀
  exact ⟨scaledOrthogonalHaar_orthogonalDensityAssumptions d hη, hae_norm,
    not_explicit_clt_pos_variance_of_ae_norm_eq hcont hη hae_norm⟩

/-! ### 3. Counterexamples to the Law of Large Numbers -/

private def headTailEquiv (α : Type*) [MeasurableSpace α] : (ℕ → α) ≃ᵐ α × (ℕ → α) where
  toFun ω := (ω 0, fun k ↦ ω (k + 1))
  invFun p n := Nat.casesOn n p.1 p.2
  left_inv ω := by ext n; cases n <;> rfl
  right_inv p := by rcases p with ⟨a, ω⟩; rfl
  measurable_toFun := (measurable_pi_apply 0).prodMk
    (Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1))
  measurable_invFun := Measurable.of_eval fun n ↦ by
    cases n with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd
private lemma headTailEquiv_apply {α : Type*} [MeasurableSpace α] (ω : ℕ → α) :
    headTailEquiv α ω = (ω 0, fun k ↦ ω (k + 1)) := rfl
private lemma measurePreserving_headTail {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (headTailEquiv α) (Measure.infinitePi fun _ : ℕ ↦ μ)
      (μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)) := by
  have hsymm : (μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)).map (headTailEquiv α).symm =
      Measure.infinitePi fun _ : ℕ ↦ μ := by
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ μ) fun s t ht ↦ ?_
    rw [Measure.map_apply (headTailEquiv α).symm.measurable (MeasurableSet.pi s.countable_toSet
      fun i _ ↦ ht i)]
    let s' : Finset ℕ := (s.erase 0).image (· - 1)
    have hpre : (headTailEquiv α).symm ⁻¹' Set.pi s t =
        (if 0 ∈ s then t 0 else Set.univ) ×ˢ Set.pi s' (fun k ↦ t (k + 1)) := by
      ext ⟨a, ω⟩
      simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, s', Finset.mem_image,
        Finset.mem_erase]
      refine ⟨fun h ↦ ⟨by split_ifs with h0; exacts [h 0 h0, trivial],
        fun k ⟨m, ⟨hm0, hms⟩, hmk⟩ ↦ ?_⟩, fun ⟨ha, hω⟩ n hn ↦ ?_⟩
      · have hm_eq : k + 1 = m := by omega
        rw [← hm_eq] at hms; exact h (k + 1) hms
      · cases n with
        | zero => simp only [hn, ↓reduceIte] at ha; exact ha
        | succ k => exact hω k ⟨k + 1, ⟨Nat.succ_ne_zero k, hn⟩, Nat.add_sub_cancel k 1⟩
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ μ) (fun k _ ↦ ht (k + 1))]
    have hprod_s' : ∏ k ∈ s', μ (t (k + 1)) = ∏ m ∈ s.erase 0, μ (t m) := by
      dsimp only [s']; rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun m hm ↦ ?_
        have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1; rw [show m - 1 + 1 = m by omega]
      · intro x hx y hy hxy
        have hx0 := (Finset.mem_erase.mp hx).1; have hy0 := (Finset.mem_erase.mp hy).1
        dsimp only at hxy; omega
    rw [hprod_s']; by_cases h0 : 0 ∈ s
    · simp only [h0, ↓reduceIte]; exact Finset.mul_prod_erase s (fun i ↦ μ (t i)) h0
    · simp only [h0, ↓reduceIte, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]
  refine ⟨(headTailEquiv α).measurable, ?_⟩
  nth_rw 1 [← hsymm]
  rw [Measure.map_map (headTailEquiv α).measurable (headTailEquiv α).symm.measurable]; simp
private lemma networkActivation_shift {d : ℕ} (φ : ℝ → ℝ) (x₀ : Euc[d]) (ω : ℕ → Mat[d]) :
    ∀ n : ℕ, networkActivation φ x₀ ω (n + 1) =
      networkActivation φ (applyActivation φ (matAct (ω 0) x₀)) (fun k ↦ ω (k + 1)) n
  | 0 => rfl
  | n + 1 => by rw [networkActivation_succ, networkActivation_shift φ x₀ ω n,
    networkActivation_succ]
private lemma networkActivation_relu_zero_of_zero {d : ℕ} {x₀ : Euc[d]} {ω : ℕ → Mat[d]}
    {L : ℕ} (hL : networkActivation relu x₀ ω L = 0) :
    ∀ l : ℕ, L ≤ l → networkActivation relu x₀ ω l = 0 := by
  intro l hl; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  induction k with
  | zero => simpa using hL
  | succ k ih =>
    rw [← Nat.add_assoc, networkActivation_succ, ih (Nat.le_add_right L k)]
    ext i; simp [matAct_apply]
private lemma gaussianReal_pos_of_open_subset {v : ℝ≥0} (hv : v ≠ 0) {s u : Set ℝ}
    (hs : MeasurableSet s) (hu_open : IsOpen u) (hu_ne : u.Nonempty) (hsu : u ⊆ s) :
    0 < gaussianReal 0 v s := by
  rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ hs]
  refine lt_of_lt_of_le ?_ (lintegral_mono_set hsu)
  rw [lintegral_pos_iff_support (measurable_gaussianPDF 0 v)]
  have hsub : u ⊆ Function.support (gaussianPDF 0 v) := fun x _ ↦ by
    rw [Function.mem_support, gaussianPDF_def]
    exact (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos 0 v x hv)).ne'
  rw [Measure.restrict_apply' hu_open.measurableSet, inter_eq_right.mpr hsub]
  exact hu_open.measure_pos volume hu_ne
private lemma relu_oneStep_zero_prob_lower_bound {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ∃ p₀ : ℝ≥0∞, 0 < p₀ ∧ p₀ ≤ 1 ∧
      ∀ x : Euc[d], p₀ ≤ iidGaussianMatrixMeasure d σ
        {W : Mat[d] | applyActivation relu (matAct W x) = 0} := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h0 ↦ by have : σ ^ 2 = 0 := congrArg NNReal.toReal h0; nlinarith
  let c : ℝ≥0∞ := min (gaussianReal 0 v (Iic 0)) (gaussianReal 0 v (Ici 0))
  have hc_pos : 0 < c := lt_min
    (gaussianReal_pos_of_open_subset hv measurableSet_Iic isOpen_Iio ⟨-1, by norm_num⟩
      Iio_subset_Iic_self)
    (gaussianReal_pos_of_open_subset hv measurableSet_Ici isOpen_Ioi ⟨1, by norm_num⟩
      Ioi_subset_Ici_self)
  refine ⟨c ^ (d * d), ENNReal.pow_pos hc_pos _,
    pow_le_one₀ zero_le ((min_le_left _ _).trans prob_le_one), fun x ↦ ?_⟩
  let s : Fin d × Fin d → Set ℝ := fun ij ↦ if 0 ≤ x.ofLp ij.2 then Iic 0 else Ici 0
  have hset_meas : MeasurableSet {W : Mat[d] | applyActivation relu (matAct W x) = 0} :=
    (isClosed_singleton.preimage ((continuous_applyActivation
      (continuous_id.max continuous_const)).comp
        (continuous_matAct_uncurry.comp (continuous_id.prodMk continuous_const)))).measurableSet
  have hmat_meas : Measurable (fun f : Fin d × Fin d → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) :=
    Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)
  rw [iidGaussianMatrixMeasure_def, gaussianMatrixMeasure_def,
    Measure.map_apply hmat_meas hset_meas]
  have hsub : Set.univ.pi s ⊆
      (fun f : Fin d × Fin d → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) ⁻¹'
        {W : Mat[d] | applyActivation relu (matAct W x) = 0} := by
    intro f hf; ext i
    simp only [applyActivation_ofLp, relu_apply, PiLp.zero_apply, max_eq_right_iff]
    change ∑ j : Fin d, f (i, j) * x.ofLp j ≤ 0
    refine Finset.sum_nonpos fun j _ ↦ ?_
    have hfj : f (i, j) ∈ s (i, j) := hf (i, j) trivial
    dsimp only [s] at hfj; split_ifs at hfj with hx
    · exact mul_nonpos_of_nonpos_of_nonneg hfj hx
    · exact mul_nonpos_of_nonneg_of_nonpos hfj (le_of_not_ge hx)
  calc c ^ (d * d) = ∏ _ : Fin d × Fin d, c := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    _ ≤ ∏ ij : Fin d × Fin d, gaussianReal 0 v (s ij) := Finset.prod_le_prod fun ij _ ↦ by
          dsimp only [s, c]; split_ifs <;> [exact min_le_left _ _; exact min_le_right _ _]
    _ = (Measure.pi fun _ : Fin d × Fin d ↦ gaussianReal 0 v) (Set.univ.pi s) := by
          rw [Measure.pi_pi]
    _ ≤ _ := measure_mono hsub

/-- Part (1a) of `Lemma:LLNCounterexample`: for ReLU with i.i.d. `𝒩(0, σ²)` weights (`σ > 0`),
for every `x₀ : Euc[d]` and every depth `l ≥ 1`, `X_l = 0` with strictly positive probability. -/
theorem relu_gaussian_pos_prob_zero {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x₀ : Euc[d]) {l : ℕ} (hl : 1 ≤ l) :
    0 < matrixPathMeasure (iidGaussianMatrixMeasure d σ)
      {ω : ℕ → Mat[d] | networkActivation relu x₀ ω l = 0} := by
  obtain ⟨p₀, hp₀_pos, -, hbound⟩ := relu_oneStep_zero_prob_lower_bound (d := d) hσ
  have hsub : {ω : ℕ → Mat[d] | networkActivation relu x₀ ω 1 = 0} ⊆
      {ω : ℕ → Mat[d] | networkActivation relu x₀ ω l = 0} :=
    fun ω h1 ↦ networkActivation_relu_zero_of_zero h1 l hl
  have hset1 : MeasurableSet {W : Mat[d] | applyActivation relu (matAct W x₀) = 0} :=
    (isClosed_singleton.preimage ((continuous_applyActivation
      (continuous_id.max continuous_const)).comp
        (continuous_matAct_uncurry.comp (continuous_id.prodMk continuous_const)))).measurableSet
  have hstep1 : matrixPathMeasure (iidGaussianMatrixMeasure d σ)
      {ω : ℕ → Mat[d] | networkActivation relu x₀ ω 1 = 0} =
      iidGaussianMatrixMeasure d σ {W : Mat[d] | applyActivation relu (matAct W x₀) = 0} :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ iidGaussianMatrixMeasure d σ)
      0).measure_preimage hset1.nullMeasurableSet
  exact hp₀_pos.trans_le ((hbound x₀).trans (hstep1 ▸ measure_mono hsub))

/-- Part (1b) of `Lemma:LLNCounterexample`: for ReLU with i.i.d. `𝒩(0, σ²)` weights (`σ > 0`),
for every `x₀ : Euc[d]`, the network activation `X_l` is eventually identically `0` almost
surely. -/
theorem relu_gaussian_ae_eventually_zero {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (x₀ : Euc[d]) :
    ∀ᵐ ω ∂(matrixPathMeasure (iidGaussianMatrixMeasure d σ)),
      ∃ L : ℕ, ∀ l : ℕ, L ≤ l → networkActivation relu x₀ ω l = 0 := by
  let μ := iidGaussianMatrixMeasure d σ; let P := matrixPathMeasure μ
  obtain ⟨p₀, hp₀_pos, -, hbound⟩ := relu_oneStep_zero_prob_lower_bound (d := d) hσ
  have hcont_relu : Continuous relu := continuous_id.max continuous_const
  have hdecay : ∀ n : ℕ, ∀ x : Euc[d],
      P {ω : ℕ → Mat[d] | networkActivation relu x ω n ≠ 0} ≤ (1 - p₀) ^ n := by
    intro n; induction n with
    | zero => intro x; rw [pow_zero]; exact prob_le_one
    | succ n ih =>
      intro x
      let S : Set (Mat[d] × (ℕ → Mat[d])) :=
        {p | networkActivation relu (applyActivation relu (matAct p.1 x)) p.2 n ≠ 0}
      have hS_meas : MeasurableSet S :=
        (isOpen_ne_fun ((continuous_networkActivation_uncurry hcont_relu n).comp
          (((continuous_applyActivation hcont_relu).comp
            (continuous_matAct_uncurry.comp (continuous_fst.prodMk continuous_const))).prodMk
            continuous_snd)) continuous_const).measurableSet
      have hpre : {ω : ℕ → Mat[d] | networkActivation relu x ω (n + 1) ≠ 0} =
          headTailEquiv Mat[d] ⁻¹' S := by
        ext ω; simp only [mem_ofPred_eq, mem_preimage, S, headTailEquiv_apply,
          networkActivation_shift]
      have hP_eq : P {ω : ℕ → Mat[d] | networkActivation relu x ω (n + 1) ≠ 0} =
          ∫⁻ W, P {ω' : ℕ → Mat[d] |
            networkActivation relu (applyActivation relu (matAct W x)) ω' n ≠ 0} ∂μ := by
        rw [hpre]
        change (Measure.infinitePi fun _ : ℕ ↦ μ) (headTailEquiv Mat[d] ⁻¹' S) = _
        rw [(measurePreserving_headTail μ).measure_preimage hS_meas.nullMeasurableSet,
          Measure.prod_apply hS_meas]; rfl
      rw [hP_eq]
      let A : Set Mat[d] := {W | applyActivation relu (matAct W x) ≠ 0}
      have hA_meas : MeasurableSet A :=
        (isOpen_ne_fun ((continuous_applyActivation hcont_relu).comp
          (continuous_matAct_uncurry.comp (continuous_id.prodMk continuous_const)))
          continuous_const).measurableSet
      have hpt : ∀ W : Mat[d],
          P {ω' : ℕ → Mat[d] |
            networkActivation relu (applyActivation relu (matAct W x)) ω' n ≠ 0} ≤
          A.indicator (fun _ ↦ (1 - p₀) ^ n) W := by
        intro W; by_cases hW : applyActivation relu (matAct W x) = 0
        · rw [indicator_of_notMem (by simp only [A, mem_ofPred_eq, not_not]; exact hW)]
          have hemp : {ω' : ℕ → Mat[d] |
              networkActivation relu (applyActivation relu (matAct W x)) ω' n ≠ 0} = ∅ := by
            ext ω'; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not, hW]
            exact networkActivation_relu_zero_of_zero rfl n (Nat.zero_le n)
          rw [hemp, measure_empty]
        · rw [indicator_of_mem hW]; exact ih (applyActivation relu (matAct W x))
      have hμA : μ A ≤ 1 - p₀ := by
        have hcompl : Aᶜ = {W : Mat[d] | applyActivation relu (matAct W x) = 0} := by
          ext W; simp [A]
        rw [← compl_compl A, measure_compl hA_meas.compl (measure_ne_top μ _), measure_univ, hcompl]
        exact tsub_le_tsub_left (hbound x) 1
      calc ∫⁻ W, P {ω' : ℕ → Mat[d] |
              networkActivation relu (applyActivation relu (matAct W x)) ω' n ≠ 0} ∂μ
          ≤ ∫⁻ W, A.indicator (fun _ ↦ (1 - p₀) ^ n) W ∂μ := lintegral_mono hpt
        _ = (1 - p₀) ^ n * μ A := by rw [lintegral_indicator_const hA_meas]
        _ ≤ (1 - p₀) ^ n * (1 - p₀) := mul_le_mul_right hμA _
        _ = (1 - p₀) ^ (n + 1) := by rw [pow_succ]
  have hlt1 : 1 - p₀ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp₀_pos.ne'
  have hzero : P (⋂ n : ℕ, {ω : ℕ → Mat[d] | networkActivation relu x₀ ω n ≠ 0}) = 0 :=
    le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1) fun n ↦
      (measure_mono (iInter_subset _ n)).trans (hdecay n x₀)) zero_le
  have hae_hit : ∀ᵐ ω ∂P, ∃ L : ℕ, networkActivation relu x₀ ω L = 0 := by
    rw [ae_iff]
    have heq : {ω : ℕ → Mat[d] | ¬ ∃ L : ℕ, networkActivation relu x₀ ω L = 0} =
        ⋂ n : ℕ, {ω : ℕ → Mat[d] | networkActivation relu x₀ ω n ≠ 0} := by ext ω; simp
    rw [heq]; exact hzero
  filter_upwards [hae_hit] with ω ⟨L, hL⟩
  exact ⟨L, networkActivation_relu_zero_of_zero hL⟩

/-- Part (1) of `Lemma:LLNCounterexample` (`main.tex:324`, `LLNandCLTProof.tex:694-700`): for ReLU
activation with i.i.d. `𝒩(0, σ²)` weights (`1 ≤ d`, `0 < σ`), `X_l = 0` occurs with positive
probability at every depth `l ≥ 1`, happens eventually almost surely, and no finite `lam : ℝ`
satisfies the non-degenerate LLN conclusion. -/
theorem LLNCounterexample_relu_gaussian {d : ℕ} [NeZero d] {σ : ℝ} (hσ : 0 < σ) :
    (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ l : ℕ, 1 ≤ l →
      0 < matrixPathMeasure (iidGaussianMatrixMeasure d σ)
        {ω : ℕ → Mat[d] | networkActivation relu x₀ ω l = 0}) ∧
    (∀ x₀ : Euc[d], ∀ᵐ ω ∂(matrixPathMeasure (iidGaussianMatrixMeasure d σ)),
      ∃ L : ℕ, ∀ l : ℕ, L ≤ l → networkActivation relu x₀ ω l = 0) ∧
    ¬ ∃ lam : ℝ, ∀ x₀ : Euc[d], x₀ ≠ 0 →
      ∀ᵐ ω ∂(matrixPathMeasure (iidGaussianMatrixMeasure d σ)),
        (∀ l : ℕ, networkActivation relu x₀ ω l ≠ 0) ∧
        Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * Real.log ‖networkActivation relu x₀ ω l‖)
          atTop (𝓝 lam) := by
  refine ⟨fun x₀ _ _ hl ↦ relu_gaussian_pos_prob_zero hσ x₀ hl,
    fun x₀ ↦ relu_gaussian_ae_eventually_zero hσ x₀, ?_⟩
  rintro ⟨lam, hlln⟩
  let x₀ : Euc[d] := WithLp.toLp 2 fun _ ↦ 1
  have hx₀ : x₀ ≠ 0 := fun h ↦
    one_ne_zero (congrArg (fun v : Euc[d] ↦ v.ofLp ⟨0, NeZero.pos d⟩) h)
  obtain ⟨ω, ⟨hnev, -⟩, ⟨L, hL⟩⟩ :=
    ((hlln x₀ hx₀).and (relu_gaussian_ae_eventually_zero hσ x₀)).exists
  exact hnev L (hL L le_rfl)

/-! #### Part (2): `Unif[0, a]` Positive-Entry Matrices -/

private lemma uniformPos_hasEntryDensities (d : ℕ) {a : ℝ} (ha : 0 < a) :
    HasEntryDensities d (uniformMatrixMeasure d (fun _ _ ↦ 0) (fun _ _ ↦ a))
      (fun _ _ ↦ (Icc (0 : ℝ) a).indicator (fun _ ↦ a⁻¹)) := by
  refine ⟨fun _ _ ↦ ⟨measurable_const.indicator measurableSet_Icc,
    fun u ↦ indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr ha.le) u, ?_⟩, ?_⟩
  · rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le ha.le, sub_zero, smul_eq_mul, mul_inv_cancel₀ ha.ne']
  · rw [uniformMatrixMeasure_def]; congr 2; ext ⟨i, j⟩ : 1; ext A hA
    rw [neg_zero, cond_apply measurableSet_Icc, withDensity_apply _ hA, ← lintegral_indicator hA]
    have hvol : volume (Icc (0 : ℝ) a) = ENNReal.ofReal a := by simp [Real.volume_Icc]
    have hind : ∀ u : ℝ,
        A.indicator (fun x ↦ ENNReal.ofReal ((Icc (0 : ℝ) a).indicator (fun _ ↦ a⁻¹) x)) u =
        (Icc (0 : ℝ) a ∩ A).indicator (fun _ ↦ ENNReal.ofReal a⁻¹) u := fun u ↦ by
      by_cases huA : u ∈ A <;> by_cases hus : u ∈ Icc (0 : ℝ) a <;> simp [huA, hus]
    rw [lintegral_congr hind, lintegral_indicator (measurableSet_Icc.inter hA),
      setLIntegral_const, ENNReal.ofReal_inv_of_pos ha, hvol]
private def prodToMatEquiv (d : ℕ) : (Fin d × Fin d → ℝ) ≃ᵐ Mat[d] where
  toFun f := Matrix.of fun i j ↦ f (i, j)
  invFun W p := W p.1 p.2
  left_inv _ := rfl; right_inv _ := rfl
  measurable_toFun := Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)
  measurable_invFun := Measurable.of_eval fun p ↦ Matrix.measurable_apply (i := p.1) (j := p.2)
private lemma volume_preserving_prodToMatEquiv (d : ℕ) :
    MeasurePreserving (prodToMatEquiv d)
      (Measure.pi fun _ : Fin d × Fin d ↦ (volume : Measure ℝ)) (volume : Measure Mat[d]) := by
  let e : (Fin d × Fin d) ≃ (Σ _ : Fin d, Fin d) := (Equiv.sigmaEquivProd (Fin d) (Fin d)).symm
  have h1 := measurePreserving_piCongrLeft (fun _ : (Σ _ : Fin d, Fin d) ↦ (volume : Measure ℝ)) e
  have h2 := TauCeti.measurePreserving_piCurry (fun _ _ : Fin d ↦ (volume : Measure ℝ))
  have h3 := Matrix.volume_preserving_ofMeasurableEquiv (Fin d) (Fin d) ℝ
  simp only [volume_pi] at h3
  refine ((h3.comp h2).comp h1).congr (prodToMatEquiv d).measurable
    (Eventually.of_forall fun f ↦ ?_)
  ext i j
  simp only [Function.comp_apply, prodToMatEquiv, MeasurableEquiv.coe_mk, Matrix.of_apply,
    Matrix.ofMeasurableEquiv_apply, MeasurableEquiv.coe_piCurry, Sigma.curry, e]
  exact (MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : (Σ _ : Fin d, Fin d) ↦ ℝ) e f ⟨i, j⟩).symm
private lemma uniformPos_ae_isUnit_det (d : ℕ) {a : ℝ} (ha : 0 < a) :
    uniformMatrixMeasure d (fun _ _ ↦ 0) (fun _ _ ↦ a) {W : Mat[d] | IsUnit W.det}ᶜ = 0 := by
  have hp := uniformPos_hasEntryDensities d ha
  refine (hp.eq_volume_withDensity ▸ withDensity_absolutelyContinuous _ _) ?_
  have hc : ({W : Mat[d] | IsUnit W.det}ᶜ : Set Mat[d]) = {W | W.det = 0} := by
    ext W; simp [isUnit_iff_ne_zero]
  rw [hc, ← (volume_preserving_prodToMatEquiv d).measure_preimage_equiv]
  let P : MvPolynomial (Fin d × Fin d) ℝ := (Matrix.mvPolynomialX (Fin d) (Fin d) ℝ).det
  have hpre : (prodToMatEquiv d ⁻¹' {W : Mat[d] | W.det = 0}) =
      {f : Fin d × Fin d → ℝ | MvPolynomial.eval f P = 0} := by
    ext f; change (Matrix.of fun i j ↦ f (i, j)).det = 0 ↔ MvPolynomial.eval f P = 0
    have hev : (MvPolynomial.eval f).mapMatrix (Matrix.mvPolynomialX (Fin d) (Fin d) ℝ) =
        Matrix.of fun i j ↦ f (i, j) := by ext i j; simp [Matrix.mvPolynomialX]
    rw [← hev, RingHom.map_det]
  rw [hpre]
  exact MvPolynomial.measure_pi_setOfPred_eval_eq_zero (fun _ ↦ (volume : Measure ℝ)) P
    (Matrix.det_mvPolynomialX_ne_zero (Fin d) ℝ)
private lemma uniformPos_integrable_log_matrixNormMax (d : ℕ) [NeZero d] {a : ℝ} (ha : 0 < a) :
    Integrable (fun W : GLMat[d] ↦ Real.log (matrixNormMax W))
      (matrixToGLMeasure (uniformMatrixMeasure d (fun _ _ ↦ 0) (fun _ _ ↦ a))) := by
  have hp := uniformPos_hasEntryDensities d ha
  have hbdd : ∀ i j : Fin d, ∃ M ≥ 0, ∀ u : ℝ,
      |(Icc (0 : ℝ) a).indicator (fun _ ↦ a⁻¹) u| ≤ M := fun _ _ ↦
    ⟨a⁻¹, inv_nonneg.mpr ha.le, fun u ↦ by
      by_cases hu : u ∈ Icc (0 : ℝ) a <;> simp [hu, abs_of_pos (inv_pos.mpr ha), ha.le]⟩
  have hsec : ∀ i j : Fin d,
      Integrable (fun u : ℝ ↦ u ^ 2 * (Icc (0 : ℝ) a).indicator (fun _ ↦ a⁻¹) u) volume :=
        fun _ _ ↦ by
    have heq : (fun u : ℝ ↦ u ^ 2 * (Icc (0 : ℝ) a).indicator (fun _ ↦ a⁻¹) u) =
        (Icc (0 : ℝ) a).indicator (fun u : ℝ ↦ u ^ 2 * a⁻¹) := by
      ext u; by_cases hu : u ∈ Icc (0 : ℝ) a <;> simp [hu]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact Continuous.integrableOn_Icc (by fun_prop)
  simpa only [pow_one] using integrable_log_matrixNormMax_pow hp hbdd hsec 1
private lemma uniformPos_standardLLN (d : ℕ) [NeZero d] {a : ℝ} (ha : 0 < a) :
    let μ := uniformMatrixMeasure d (fun _ _ ↦ 0) (fun _ _ ↦ a)
    ∃ lam_mat : ℝ,
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
        Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * Real.log ‖linearMatrixWalk x₀ ω l‖)
          atTop (𝓝 lam_mat)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean d, ∫ ω,
        |(1 / (l : ℝ)) * (Real.log ‖linearMatrixWalk x₀.1 ω l‖ - Real.log ‖x₀.1‖) - lam_mat|
        ∂(matrixPathMeasure μ)) atTop (𝓝 0) := by
  intro μ; have hp := uniformPos_hasEntryDensities d ha
  have _ : IsProbabilityMeasure μ := hp.isProbabilityMeasure
  have hAC : μ ≪ (volume : Measure Mat[d]) := by
    dsimp only [μ]; rw [hp.eq_volume_withDensity]; exact withDensity_absolutelyContinuous _ _
  exact StandardLLNUniqueStat_mat μ (uniformPos_ae_isUnit_det d ha) hAC
    (uniformPos_integrable_log_matrixNormMax d ha)
private lemma uniformPos_ae_pos_entries (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ W : Mat[d] ∂(uniformMatrixMeasure d (fun _ _ ↦ 0) (fun _ _ ↦ a)),
      ∀ i j : Fin d, 0 < W i j := by
  have h0 : cond (volume : Measure ℝ) (Icc (0 : ℝ) a) (Ioi 0)ᶜ = 0 := by
    rw [cond_apply measurableSet_Icc]
    have hsub : Icc (0 : ℝ) a ∩ (Ioi 0)ᶜ ⊆ {0} := fun u ⟨hu1, hu2⟩ ↦
      le_antisymm (not_lt.mp hu2) hu1.1
    rw [measure_mono_null hsub Real.volume_singleton, mul_zero]
  have hpi : ∀ᵐ f : Fin d × Fin d → ℝ ∂(Measure.pi fun _ : Fin d × Fin d ↦
      cond (volume : Measure ℝ) (Icc (0 : ℝ) a)), ∀ ij, 0 < f ij := by
    have _ : IsProbabilityMeasure (cond (volume : Measure ℝ) (Icc (0 : ℝ) a)) :=
      ⟨by rw [cond_apply measurableSet_Icc, inter_univ, ENNReal.inv_mul_cancel
            (by simp [Real.volume_Icc, ha]) (by simp [Real.volume_Icc])]⟩
    exact ae_all_iff.mpr fun ij ↦
      (measurePreserving_eval (fun _ : Fin d × Fin d ↦
        cond (volume : Measure ℝ) (Icc (0 : ℝ) a)) ij).quasiMeasurePreserving.ae (ae_iff.mpr h0)
  have hm : Measurable (fun f : Fin d × Fin d → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) :=
    (prodToMatEquiv d).measurable
  rw [uniformMatrixMeasure_def, ae_map_iff hm.aemeasurable]
  · simp only [neg_zero, Matrix.of_apply]
    exact hpi.mono fun _ hf i j ↦ hf (i, j)
  · have heq : {W : Mat[d] | ∀ i j : Fin d, 0 < W i j} =
        ⋂ ij : Fin d × Fin d, {W : Mat[d] | 0 < W ij.1 ij.2} := by ext W; simp
    rw [heq]
    exact MeasurableSet.iInter fun ij ↦
      measurableSet_lt measurable_const (Matrix.measurable_apply (i := ij.1) (j := ij.2))
private lemma uniformPos_ae_path_pos_entries (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂(matrixPathMeasure (uniformMatrixMeasure d (fun _ _ ↦ 0) (fun _ _ ↦ a))),
      ∀ k : ℕ, ∀ i j : Fin d, 0 < ω k i j := by
  have _ : IsProbabilityMeasure (uniformMatrixMeasure d (fun _ _ ↦ 0) (fun _ _ ↦ a)) :=
    (uniformPos_hasEntryDensities d ha).isProbabilityMeasure
  exact ae_all_iff.mpr fun k ↦
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ uniformMatrixMeasure d (fun _ _ ↦ 0) (fun _ _ ↦ a)) k).quasiMeasurePreserving.ae
      (uniformPos_ae_pos_entries d ha)
private lemma genLeakyReLU_of_pos {α₁ α₂ x : ℝ} (hx : 0 < x) :
    genLeakyReLU α₁ α₂ x = max α₁ α₂ * x := by
  rw [genLeakyReLU_apply, max_mul_of_nonneg α₁ α₂ hx.le]
private lemma genLeakyReLU_of_neg {α₁ α₂ x : ℝ} (hx : x < 0) :
    genLeakyReLU α₁ α₂ x = min α₁ α₂ * x := by
  rw [genLeakyReLU_apply]; rcases le_total α₁ α₂ with h | h
  · rw [min_eq_left h, max_eq_left (mul_le_mul_of_nonpos_right h hx.le)]
  · rw [min_eq_right h, max_eq_right (mul_le_mul_of_nonpos_right h hx.le)]
private lemma linearMatrixWalk_zero {d : ℕ} (x₀ : Euc[d]) (ω : ℕ → Mat[d]) :
    linearMatrixWalk x₀ ω 0 = x₀ := by
  rw [← networkActivation_id_eq_linearMatrixWalk, networkActivation_zero]
private lemma linearMatrixWalk_succ {d : ℕ} (x₀ : Euc[d]) (ω : ℕ → Mat[d]) (l : ℕ) :
    linearMatrixWalk x₀ ω (l + 1) = matAct (ω l) (linearMatrixWalk x₀ ω l) := by
  rw [← networkActivation_id_eq_linearMatrixWalk, networkActivation_succ,
    networkActivation_id_eq_linearMatrixWalk]
  ext i; exact applyActivation_ofLp id _ i
private lemma networkActivation_pos_cone {d : ℕ} [NeZero d] {α₁ α₂ : ℝ} (h₁ : 0 < α₁)
    (h₂ : 0 < α₂) {x₀ : Euc[d]} (hx₀ : ∀ i : Fin d, 0 < x₀.ofLp i)
    {ω : ℕ → Mat[d]} (hω : ∀ k : ℕ, ∀ i j : Fin d, 0 < ω k i j) :
    ∀ l : ℕ, (∀ i : Fin d, 0 < (networkActivation (genLeakyReLU α₁ α₂) x₀ ω l).ofLp i) ∧
      networkActivation (genLeakyReLU α₁ α₂) x₀ ω l =
        (max α₁ α₂) ^ l • linearMatrixWalk x₀ ω l
  | 0 => ⟨hx₀, by rw [networkActivation_zero, linearMatrixWalk_zero, pow_zero, one_smul]⟩
  | l + 1 => by
    obtain ⟨hpos, heq⟩ := networkActivation_pos_cone h₁ h₂ hx₀ hω l
    have hmat_pos : ∀ i : Fin d,
        0 < (matAct (ω l) (networkActivation (genLeakyReLU α₁ α₂) x₀ ω l)).ofLp i := fun i ↦
      Finset.sum_pos (fun j _ ↦ mul_pos (hω l i j) (hpos j)) Finset.univ_nonempty
    have hact_eq : networkActivation (genLeakyReLU α₁ α₂) x₀ ω (l + 1) =
        max α₁ α₂ • matAct (ω l) (networkActivation (genLeakyReLU α₁ α₂) x₀ ω l) := by
      ext i; rw [networkActivation_succ, applyActivation_ofLp,
        genLeakyReLU_of_pos (hmat_pos i)]; rfl
    refine ⟨fun i ↦ by rw [hact_eq]; exact mul_pos (lt_max_of_lt_left h₁) (hmat_pos i), ?_⟩
    rw [hact_eq, heq, matAct_smul, smul_smul, ← pow_succ', linearMatrixWalk_succ]
private lemma networkActivation_neg_cone {d : ℕ} [NeZero d] {α₁ α₂ : ℝ} (h₁ : 0 < α₁)
    (h₂ : 0 < α₂) {x₀ : Euc[d]} (hx₀ : ∀ i : Fin d, x₀.ofLp i < 0)
    {ω : ℕ → Mat[d]} (hω : ∀ k : ℕ, ∀ i j : Fin d, 0 < ω k i j) :
    ∀ l : ℕ, (∀ i : Fin d, (networkActivation (genLeakyReLU α₁ α₂) x₀ ω l).ofLp i < 0) ∧
      networkActivation (genLeakyReLU α₁ α₂) x₀ ω l =
        (min α₁ α₂) ^ l • linearMatrixWalk x₀ ω l
  | 0 => ⟨hx₀, by rw [networkActivation_zero, linearMatrixWalk_zero, pow_zero, one_smul]⟩
  | l + 1 => by
    obtain ⟨hneg, heq⟩ := networkActivation_neg_cone h₁ h₂ hx₀ hω l
    have hmat_neg : ∀ i : Fin d,
        (matAct (ω l) (networkActivation (genLeakyReLU α₁ α₂) x₀ ω l)).ofLp i < 0 := fun i ↦
      Finset.sum_neg (fun j _ ↦ mul_neg_of_pos_of_neg (hω l i j) (hneg j)) Finset.univ_nonempty
    have hact_eq : networkActivation (genLeakyReLU α₁ α₂) x₀ ω (l + 1) =
        min α₁ α₂ • matAct (ω l) (networkActivation (genLeakyReLU α₁ α₂) x₀ ω l) := by
      ext i; rw [networkActivation_succ, applyActivation_ofLp,
        genLeakyReLU_of_neg (hmat_neg i)]; rfl
    refine ⟨fun i ↦ by rw [hact_eq]; exact mul_neg_of_pos_of_neg (lt_min h₁ h₂) (hmat_neg i), ?_⟩
    rw [hact_eq, heq, matAct_smul, smul_smul, ← pow_succ', linearMatrixWalk_succ]
private lemma tendsto_scaled_walk {d : ℕ} {c lam : ℝ} (hc : 0 < c) {x₀ : Euc[d]}
    {ω : ℕ → Mat[d]} {f : ℕ → Euc[d]}
    (hf : ∀ l : ℕ, f l = c ^ l • linearMatrixWalk x₀ ω l)
    (hlin_ne : ∀ l : ℕ, linearMatrixWalk x₀ ω l ≠ 0)
    (htend : Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * Real.log ‖linearMatrixWalk x₀ ω l‖)
      atTop (𝓝 lam)) :
    Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * Real.log ‖f l‖) atTop (𝓝 (Real.log c + lam)) := by
  refine (tendsto_const_nhds.add htend).congr' (eventually_gt_atTop 0 |>.mono fun l hl ↦ ?_)
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  dsimp only; rw [hf l, norm_smul, Real.norm_of_nonneg (pow_nonneg hc.le l),
    Real.log_mul (pow_pos hc l).ne' (norm_pos_iff.mpr (hlin_ne l)).ne', Real.log_pow]
  field_simp [hl0]

private lemma uniformPos_ae_cone_limits {d : ℕ} [NeZero d] {a : ℝ} (ha : 0 < a)
    {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) {lam_mat : ℝ}
    (hstd : ∀ x₀ : Euc[d], x₀ ≠ 0 →
      ∀ᵐ ω ∂(matrixPathMeasure (uniformMatrixMeasure d (fun _ _ ↦ 0) (fun _ _ ↦ a))),
        Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * Real.log ‖linearMatrixWalk x₀ ω l‖)
          atTop (𝓝 lam_mat)) :
    (∀ x₀ : Euc[d], (∀ i : Fin d, 0 < x₀.ofLp i) →
      ∀ᵐ ω ∂(matrixPathMeasure (uniformMatrixMeasure d (fun _ _ ↦ 0) (fun _ _ ↦ a))),
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
          atTop (𝓝 (Real.log (max α₁ α₂) + lam_mat))) ∧
    (∀ x₀ : Euc[d], (∀ i : Fin d, x₀.ofLp i < 0) →
      ∀ᵐ ω ∂(matrixPathMeasure (uniformMatrixMeasure d (fun _ _ ↦ 0) (fun _ _ ↦ a))),
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
          atTop (𝓝 (Real.log (min α₁ α₂) + lam_mat))) := by
  constructor
  · intro x₀ hx₀
    have hx₀_ne : x₀ ≠ 0 := fun h ↦
      (hx₀ ⟨0, NeZero.pos d⟩).ne' (congrArg (fun v : Euc[d] ↦ v.ofLp ⟨0, NeZero.pos d⟩) h)
    filter_upwards [uniformPos_ae_path_pos_entries d ha, hstd x₀ hx₀_ne] with ω hω htend
    have hcone := networkActivation_pos_cone h₁ h₂ hx₀ hω
    refine tendsto_scaled_walk (lt_max_of_lt_left h₁) (fun l ↦ (hcone l).2) (fun l h0 ↦ ?_) htend
    have hpos0 := (hcone l).1 ⟨0, NeZero.pos d⟩
    rw [(hcone l).2, h0, smul_zero] at hpos0; exact lt_irrefl 0 hpos0
  · intro x₀ hx₀
    have hx₀_ne : x₀ ≠ 0 := fun h ↦
      (hx₀ ⟨0, NeZero.pos d⟩).ne (congrArg (fun v : Euc[d] ↦ v.ofLp ⟨0, NeZero.pos d⟩) h)
    filter_upwards [uniformPos_ae_path_pos_entries d ha, hstd x₀ hx₀_ne] with ω hω htend
    have hcone := networkActivation_neg_cone h₁ h₂ hx₀ hω
    refine tendsto_scaled_walk (lt_min h₁ h₂) (fun l ↦ (hcone l).2) (fun l h0 ↦ ?_) htend
    have hneg0 := (hcone l).1 ⟨0, NeZero.pos d⟩
    rw [(hcone l).2, h0, smul_zero] at hneg0; exact lt_irrefl 0 hneg0

/-- Part (2) of `Lemma:LLNCounterexample` for generalized Leaky ReLU (`0 < α₁, α₂`, `α₁ ≠ α₂`)
and `Unif[0, a]` entries (`0 < a`, `1 ≤ d`): there exist nonzero initial vectors `x₁, x₂` with
distinct almost sure limits `Real.log α₁ + λ_mat` and `Real.log α₂ + λ_mat`, so no single
Lyapunov exponent `lam : ℝ` works for all `x₀ ≠ 0`. -/
theorem LLNCounterexample_uniform_pos_gen {d : ℕ} [NeZero d] {a : ℝ} (ha : 0 < a)
    {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hne : α₁ ≠ α₂) :
    let μ := uniformMatrixMeasure d (fun _ _ ↦ 0) (fun _ _ ↦ a)
    (∃ lam_mat : ℝ,
      (∃ x₁ : Euc[d], x₁ ≠ 0 ∧ ∀ᵐ ω ∂(matrixPathMeasure μ),
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₁ ω l‖)
          atTop (𝓝 (Real.log α₁ + lam_mat))) ∧
      (∃ x₂ : Euc[d], x₂ ≠ 0 ∧ ∀ᵐ ω ∂(matrixPathMeasure μ),
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₂ ω l‖)
          atTop (𝓝 (Real.log α₂ + lam_mat))) ∧
      Real.log α₁ + lam_mat ≠ Real.log α₂ + lam_mat) ∧
    ¬ ∃ lam : ℝ, ∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
      Tendsto (fun l : ℕ ↦
        (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
        atTop (𝓝 lam) := by
  intro μ; have _ : IsProbabilityMeasure μ :=
    (uniformPos_hasEntryDensities d ha).isProbabilityMeasure
  obtain ⟨lam_mat, hstd, -⟩ := uniformPos_standardLLN d ha
  obtain ⟨hpos_lim, hneg_lim⟩ := uniformPos_ae_cone_limits ha h₁ h₂ hstd
  let vPos : Euc[d] := WithLp.toLp 2 fun _ ↦ 1; let vNeg : Euc[d] := WithLp.toLp 2 fun _ ↦ -1
  have hvPos_ne : vPos ≠ 0 := fun h ↦
    one_ne_zero (congrArg (fun v : Euc[d] ↦ v.ofLp ⟨0, NeZero.pos d⟩) h)
  have hvNeg_ne : vNeg ≠ 0 := fun h ↦
    (by norm_num : (-1 : ℝ) ≠ 0) (congrArg (fun v : Euc[d] ↦ v.ofLp ⟨0, NeZero.pos d⟩) h)
  have hlog_ne : Real.log α₁ + lam_mat ≠ Real.log α₂ + lam_mat := fun h ↦
    hne (Real.log_injOn_pos h₁ h₂ (add_right_cancel h))
  let Q (L : ℝ) : Prop := ∃ x : Euc[d], x ≠ 0 ∧ ∀ᵐ ω ∂(matrixPathMeasure μ),
    Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x ω l‖)
      atTop (𝓝 L)
  have hpair : Q (Real.log α₁ + lam_mat) ∧ Q (Real.log α₂ + lam_mat) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨⟨vNeg, hvNeg_ne,
        by simpa only [min_eq_left hlt.le] using hneg_lim vNeg fun _ ↦ by norm_num⟩,
        ⟨vPos, hvPos_ne,
          by simpa only [max_eq_right hlt.le] using hpos_lim vPos fun _ ↦ zero_lt_one⟩⟩
    · exact ⟨⟨vPos, hvPos_ne,
        by simpa only [max_eq_left hgt.le] using hpos_lim vPos fun _ ↦ zero_lt_one⟩,
        ⟨vNeg, hvNeg_ne,
          by simpa only [min_eq_right hgt.le] using hneg_lim vNeg fun _ ↦ by norm_num⟩⟩
  refine ⟨⟨lam_mat, hpair.1, hpair.2, hlog_ne⟩, fun ⟨lam, hlln⟩ ↦ ?_⟩
  obtain ⟨x₁, hx₁, hlim₁⟩ := hpair.1; obtain ⟨x₂, hx₂, hlim₂⟩ := hpair.2
  obtain ⟨_, h1, h2⟩ := ((hlln x₁ hx₁).and hlim₁).exists
  obtain ⟨_, h3, h4⟩ := ((hlln x₂ hx₂).and hlim₂).exists
  exact hlog_ne ((tendsto_nhds_unique h1 h2).symm.trans (tendsto_nhds_unique h3 h4))

/-- Part (2) of `Lemma:LLNCounterexample` for `leakyReLU α` (`0 < α`, `α ≠ 1`) and `Unif[0, a]`
entries (`0 < a`, `1 ≤ d`). -/
theorem LLNCounterexample_uniform_pos {d : ℕ} [NeZero d] {a : ℝ} (ha : 0 < a)
    {α : ℝ} (hα_pos : 0 < α) (hα_ne : α ≠ 1) :
    let μ := uniformMatrixMeasure d (fun _ _ ↦ 0) (fun _ _ ↦ a)
    ¬ ∃ lam : ℝ, ∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
      Tendsto (fun l : ℕ ↦
        (1 / (l : ℝ)) * Real.log ‖networkActivation (leakyReLU α) x₀ ω l‖)
        atTop (𝓝 lam) := by
  rw [leakyReLU_eq_genLeakyReLU α]
  exact (LLNCounterexample_uniform_pos_gen (d := d) ha zero_lt_one hα_pos hα_ne.symm).2

private lemma measurableSet_matBox {d : ℕ} (lo hi : Fin d → Fin d → ℝ) :
    MeasurableSet {W : Mat[d] | ∀ i j, W i j ∈ Ioo (lo i j) (hi i j)} := by
  have heq : {W : Mat[d] | ∀ i j, W i j ∈ Ioo (lo i j) (hi i j)} =
      ⋂ ij : Fin d × Fin d, {W : Mat[d] | W ij.1 ij.2 ∈ Ioo (lo ij.1 ij.2) (hi ij.1 ij.2)} := by
    ext W; simp
  rw [heq]; exact MeasurableSet.iInter fun ij ↦
    measurableSet_Ioo.preimage (Matrix.measurable_apply (i := ij.1) (j := ij.2))
private lemma uniformPos_box_pos {d : ℕ} {a : ℝ} (_ : 0 < a) (lo hi : Fin d → Fin d → ℝ)
    (hlo : ∀ i j, 0 ≤ lo i j) (hhi : ∀ i j, hi i j ≤ a) (hlt : ∀ i j, lo i j < hi i j) :
    0 < uniformMatrixMeasure d (fun _ _ ↦ 0) (fun _ _ ↦ a)
      {W : Mat[d] | ∀ i j, W i j ∈ Ioo (lo i j) (hi i j)} := by
  have hm : Measurable (fun f : Fin d × Fin d → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) :=
    (prodToMatEquiv d).measurable
  rw [uniformMatrixMeasure_def, Measure.map_apply hm (measurableSet_matBox lo hi)]
  have hpre : (fun f : Fin d × Fin d → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) ⁻¹'
      {W : Mat[d] | ∀ i j, W i j ∈ Ioo (lo i j) (hi i j)} =
      Set.univ.pi (fun ij : Fin d × Fin d ↦ Ioo (lo ij.1 ij.2) (hi ij.1 ij.2)) := by ext f; simp
  rw [hpre, Measure.pi_pi]
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun ij _ ↦ ?_)
  rw [neg_zero, cond_apply measurableSet_Icc]
  have hsub : Ioo (lo ij.1 ij.2) (hi ij.1 ij.2) ⊆ Icc (0 : ℝ) a := fun u hu ↦
    ⟨(hlo ij.1 ij.2).trans hu.1.le, hu.2.le.trans (hhi ij.1 ij.2)⟩
  rw [inter_eq_right.mpr hsub, Real.volume_Icc, sub_zero, Real.volume_Ioo]
  exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hlt ij.1 ij.2))).ne').ne'
private lemma tendsto_shift_inv_mul_log {g : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun m : ℕ ↦ (1 / (m : ℝ)) * g (m + 1)) atTop (𝓝 L)) :
    Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * g l) atTop (𝓝 L) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (1 + (m : ℝ)⁻¹)) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div
        (tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
        (by norm_num)
    rw [add_zero, div_one] at h1
    refine h1.congr' (eventually_gt_atTop 0 |>.mono fun m hm ↦ ?_)
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    push_cast; field_simp [hm0, hm1]
  have hmul := hratio.mul h; rw [one_mul] at hmul
  refine hmul.congr' (eventually_gt_atTop 0 |>.mono fun m hm ↦ ?_)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'; field_simp [hm0]
private lemma pos_measure_of_oneStep_box_ae_limit {d : ℕ} {μ : Measure Mat[d]}
    [IsProbabilityMeasure μ] {φ : ℝ → ℝ} (hφ : Continuous φ) (x₀ : Euc[d]) (L : ℝ)
    (B : Set Mat[d]) (hB_meas : MeasurableSet B) (hB_pos : 0 < μ B)
    (hB_ae : ∀ W ∈ B, ∀ᵐ ω' ∂(matrixPathMeasure μ),
      Tendsto (fun m : ℕ ↦
        (1 / (m : ℝ)) * Real.log ‖networkActivation φ (applyActivation φ (matAct W x₀)) ω' m‖)
        atTop (𝓝 L)) :
    0 < matrixPathMeasure μ {ω : ℕ → Mat[d] |
      Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * Real.log ‖networkActivation φ x₀ ω l‖)
        atTop (𝓝 L)} := by
  let P := matrixPathMeasure μ
  let S : Set (Mat[d] × (ℕ → Mat[d])) := {p | Tendsto (fun m : ℕ ↦
    (1 / (m : ℝ)) * Real.log ‖networkActivation φ (applyActivation φ (matAct p.1 x₀)) p.2 m‖)
    atTop (𝓝 L)}
  have hS_meas : MeasurableSet S := measurableSet_tendsto_fun (fun m ↦
    measurable_const.mul ((continuous_networkActivation_uncurry hφ m).comp
      (((continuous_applyActivation hφ).comp
        (continuous_matAct_uncurry.comp (continuous_fst.prodMk continuous_const))).prodMk
        continuous_snd)).measurable.norm.log) measurable_const
  have hsub : headTailEquiv Mat[d] ⁻¹' S ⊆ {ω : ℕ → Mat[d] |
      Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * Real.log ‖networkActivation φ x₀ ω l‖)
        atTop (𝓝 L)} := fun ω hω ↦
    tendsto_shift_inv_mul_log (by
      simpa only [mem_preimage, mem_ofPred_eq, S, headTailEquiv_apply, networkActivation_shift]
        using hω)
  have hS_eq : P (headTailEquiv Mat[d] ⁻¹' S) = ∫⁻ W, P {ω' : ℕ → Mat[d] | (W, ω') ∈ S} ∂μ := by
    change (Measure.infinitePi fun _ : ℕ ↦ μ) (headTailEquiv Mat[d] ⁻¹' S) = _
    rw [(measurePreserving_headTail μ).measure_preimage hS_meas.nullMeasurableSet,
      Measure.prod_apply hS_meas]; rfl
  have hge : μ B ≤ P (headTailEquiv Mat[d] ⁻¹' S) := by
    rw [hS_eq]
    calc μ B = ∫⁻ W, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) W ∂μ := by
            rw [lintegral_indicator_const hB_meas, one_mul]
      _ ≤ ∫⁻ W, P {ω' : ℕ → Mat[d] | (W, ω') ∈ S} ∂μ := lintegral_mono fun W ↦ by
            by_cases hW : W ∈ B
            · rw [indicator_of_mem hW]
              have hae1 : P {ω' : ℕ → Mat[d] | ¬ (W, ω') ∈ S} = 0 := ae_iff.mp (hB_ae W hW)
              have hm' : MeasurableSet {ω' : ℕ → Mat[d] | (W, ω') ∈ S} :=
                hS_meas.preimage (measurable_const.prodMk measurable_id)
              rw [← compl_compl {ω' : ℕ → Mat[d] | (W, ω') ∈ S},
                measure_compl hm'.compl (measure_ne_top P _), measure_univ]
              change 1 ≤ 1 - P {ω' | ¬ (W, ω') ∈ S}; rw [hae1, tsub_zero]
            · rw [indicator_of_notMem hW]; exact zero_le
  exact hB_pos.trans_le (hge.trans (measure_mono hsub))

/-- Stronger pointwise failure in Part (2) of `Lemma:LLNCounterexample`
(`LLNandCLTProof.tex:722-724`) for `2 ≤ d`, `0 < a`, `0 < α₁, α₂`, `α₁ ≠ α₂`: for
`x₀ = (-1, 1, ..., 1)`, both distinct limit events `Real.log α₁ + λ_mat` and
`Real.log α₂ + λ_mat` have strictly positive probability, so pointwise almost sure convergence
fails even for a single fixed `x₀`. -/
theorem LLNCounterexample_uniform_pos_pointwise_gen {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hne : α₁ ≠ α₂) :
    let μ := uniformMatrixMeasure d (fun _ _ ↦ 0) (fun _ _ ↦ a)
    let x₀ : Euc[d] := WithLp.toLp 2 fun j : Fin d ↦ if j.1 = 0 then (-1 : ℝ) else 1
    x₀ ≠ 0 ∧ ∃ lam_mat : ℝ,
      Real.log α₁ + lam_mat ≠ Real.log α₂ + lam_mat ∧
      0 < matrixPathMeasure μ {ω : ℕ → Mat[d] |
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
          atTop (𝓝 (Real.log α₁ + lam_mat))} ∧
      0 < matrixPathMeasure μ {ω : ℕ → Mat[d] |
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
          atTop (𝓝 (Real.log α₂ + lam_mat))} ∧
      ¬ ∃ lam : ℝ, ∀ᵐ ω ∂(matrixPathMeasure μ),
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
          atTop (𝓝 lam) := by
  intro μ x₀
  have _ : NeZero d := ⟨by omega⟩
  have _ : IsProbabilityMeasure μ := (uniformPos_hasEntryDensities d ha).isProbabilityMeasure
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : Euc[d] ↦ v.ofLp ⟨0, by omega⟩) h; simp [x₀] at h0
  obtain ⟨lam_mat, hstd, -⟩ := uniformPos_standardLLN d ha
  obtain ⟨hpos_lim, hneg_lim⟩ := uniformPos_ae_cone_limits ha h₁ h₂ hstd
  let P := matrixPathMeasure μ
  have hcont_act : Continuous (genLeakyReLU α₁ α₂) := continuous_genLeakyReLU α₁ α₂
  have hP_max_pos : 0 < P {ω : ℕ → Mat[d] | Tendsto (fun l : ℕ ↦
      (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
      atTop (𝓝 (Real.log (max α₁ α₂) + lam_mat))} := by
    let lo : Fin d → Fin d → ℝ := fun _ j ↦ if j.1 = 0 then 0 else a / 2
    let hi : Fin d → Fin d → ℝ := fun _ j ↦ if j.1 = 0 then a / 2 else a
    refine pos_measure_of_oneStep_box_ae_limit hcont_act x₀ _ _ (measurableSet_matBox lo hi)
      (uniformPos_box_pos ha lo hi (fun _ j ↦ by dsimp [lo]; split_ifs <;> linarith)
        (fun _ j ↦ by dsimp [hi]; split_ifs <;> linarith)
        (fun _ j ↦ by dsimp [lo, hi]; split_ifs <;> linarith)) fun W hW ↦ hpos_lim _ fun i ↦ ?_
    have hmat : 0 < (matAct W x₀).ofLp i := by
      change 0 < ∑ j : Fin d, W i j * x₀.ofLp j
      let j₀ : Fin d := ⟨0, by omega⟩; let j₁ : Fin d := ⟨1, by omega⟩
      have h01 : j₁ ≠ j₀ := by simp [j₀, j₁, Fin.ext_iff]
      have hW0 : W i j₀ < a / 2 := by simpa [hi, j₀] using (hW i j₀).2
      have hW1 : a / 2 < W i j₁ := by
        simpa only [lo, j₁, Nat.one_ne_zero, ↓reduceIte] using (hW i j₁).1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01, Finset.mem_univ j₁⟩)]
      have hx0 : x₀.ofLp j₀ = -1 := by simp [x₀, j₀]
      have hx1 : x₀.ofLp j₁ = 1 := by simp [x₀, j₁]
      rw [hx0, hx1]
      have hsum_nn : 0 ≤ ∑ j ∈ (Finset.univ.erase j₀).erase j₁, W i j * x₀.ofLp j :=
        Finset.sum_nonneg fun j hj ↦ by
          have hj_ne : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hj0' : j.1 ≠ 0 := fun h ↦ hj_ne (Fin.ext h)
          have hWj : a / 2 < W i j := by simpa [lo, hj_ne] using (hW i j).1
          simp only [x₀, hj0', ↓reduceIte, mul_one]; linarith
      linarith
    rw [applyActivation_ofLp, genLeakyReLU_of_pos hmat]
    exact mul_pos (lt_max_of_lt_left h₁) hmat
  have hP_min_pos : 0 < P {ω : ℕ → Mat[d] | Tendsto (fun l : ℕ ↦
      (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
      atTop (𝓝 (Real.log (min α₁ α₂) + lam_mat))} := by
    let lo : Fin d → Fin d → ℝ := fun _ j ↦ if j.1 = 0 then a / 2 else 0
    let hi : Fin d → Fin d → ℝ := fun _ j ↦ if j.1 = 0 then a else a / (2 * (d : ℝ))
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have h2d_gt : (1 : ℝ) < 2 * (d : ℝ) := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    refine pos_measure_of_oneStep_box_ae_limit hcont_act x₀ _ _ (measurableSet_matBox lo hi)
      (uniformPos_box_pos ha lo hi (fun _ j ↦ by dsimp [lo]; split_ifs <;> linarith)
        (fun _ j ↦ by dsimp [hi]; split_ifs; exacts [le_rfl, div_le_self ha.le h2d_gt.le])
        (fun _ j ↦ by dsimp [lo, hi]; split_ifs; exacts [by linarith, div_pos ha (by positivity)]))
      fun W hW ↦ hneg_lim _ fun i ↦ ?_
    have hmat : (matAct W x₀).ofLp i < 0 := by
      change ∑ j : Fin d, W i j * x₀.ofLp j < 0
      let j₀ : Fin d := ⟨0, by omega⟩
      have hW0 : a / 2 < W i j₀ := by simpa [lo, j₀] using (hW i j₀).1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hx0 : x₀.ofLp j₀ = -1 := by simp [x₀, j₀]
      rw [hx0, mul_neg_one]
      have hsum_lt : ∑ j ∈ Finset.univ.erase j₀, W i j * x₀.ofLp j < a / 2 := by
        calc ∑ j ∈ Finset.univ.erase j₀, W i j * x₀.ofLp j
            ≤ ∑ _ ∈ Finset.univ.erase j₀, a / (2 * (d : ℝ)) :=
              Finset.sum_le_sum fun j hj ↦ by
                have hj_ne : j ≠ 0 := (Finset.mem_erase.mp hj).1
                have hj0 : j.1 ≠ 0 := fun h ↦ hj_ne (Fin.ext h)
                have hWj : W i j < a / (2 * (d : ℝ)) := by simpa [hi, hj_ne] using (hW i j).2
                simp only [x₀, hj0, ↓reduceIte, mul_one]; exact hWj.le
          _ = ((d - 1 : ℕ) : ℝ) * (a / (2 * (d : ℝ))) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ < (d : ℝ) * (a / (2 * (d : ℝ))) :=
              mul_lt_mul_of_pos_right (by exact_mod_cast Nat.sub_lt (by omega) zero_lt_one)
                (div_pos ha (by positivity))
          _ = a / 2 := by field_simp [hd_pos.ne']
      linarith
    rw [applyActivation_ofLp, genLeakyReLU_of_neg hmat]
    exact mul_neg_of_pos_of_neg (lt_min h₁ h₂) hmat
  have hlog_ne : Real.log α₁ + lam_mat ≠ Real.log α₂ + lam_mat := fun h ↦
    hne (Real.log_injOn_pos h₁ h₂ (add_right_cancel h))
  have hP12 :
      0 < P {ω : ℕ → Mat[d] | Tendsto (fun l : ℕ ↦
        (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
        atTop (𝓝 (Real.log α₁ + lam_mat))} ∧
      0 < P {ω : ℕ → Mat[d] | Tendsto (fun l : ℕ ↦
        (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
        atTop (𝓝 (Real.log α₂ + lam_mat))} := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨by simpa only [min_eq_left hlt.le] using hP_min_pos,
        by simpa only [max_eq_right hlt.le] using hP_max_pos⟩
    · exact ⟨by simpa only [max_eq_left hgt.le] using hP_max_pos,
        by simpa only [min_eq_right hgt.le] using hP_min_pos⟩
  refine ⟨hx₀_ne, lam_mat, hlog_ne, hP12.1, hP12.2, ?_⟩
  rintro ⟨lam, hae⟩
  by_cases hEq : lam = Real.log α₁ + lam_mat
  · have hsub : {ω : ℕ → Mat[d] | Tendsto (fun l : ℕ ↦
        (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
        atTop (𝓝 (Real.log α₂ + lam_mat))} ⊆
        {ω : ℕ → Mat[d] | ¬ Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
          atTop (𝓝 lam)} := fun ω h2 h1 ↦
      hlog_ne (hEq.symm.trans (tendsto_nhds_unique h1 h2))
    exact hP12.2.ne' (measure_mono_null hsub (ae_iff.mp hae))
  · have hsub : {ω : ℕ → Mat[d] | Tendsto (fun l : ℕ ↦
        (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
        atTop (𝓝 (Real.log α₁ + lam_mat))} ⊆
        {ω : ℕ → Mat[d] | ¬ Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
          atTop (𝓝 lam)} := fun ω h2 h1 ↦ hEq (tendsto_nhds_unique h1 h2)
    exact hP12.1.ne' (measure_mono_null hsub (ae_iff.mp hae))

/-- Pointwise failure corollary of `LLNCounterexample_uniform_pos_pointwise_gen` for `leakyReLU α`
(`2 ≤ d`, `0 < a`, `0 < α`, `α ≠ 1`). -/
theorem LLNCounterexample_uniform_pos_pointwise {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {α : ℝ} (hα_pos : 0 < α) (hα_ne : α ≠ 1) :
    let μ := uniformMatrixMeasure d (fun _ _ ↦ 0) (fun _ _ ↦ a)
    ∃ x₀ : Euc[d], x₀ ≠ 0 ∧ ¬ ∃ lam : ℝ, ∀ᵐ ω ∂(matrixPathMeasure μ),
      Tendsto (fun l : ℕ ↦
        (1 / (l : ℝ)) * Real.log ‖networkActivation (leakyReLU α) x₀ ω l‖)
        atTop (𝓝 lam) := by
  intro μ; rw [leakyReLU_eq_genLeakyReLU α]
  obtain ⟨hx₀, -, -, -, -, hno⟩ :=
    LLNCounterexample_uniform_pos_pointwise_gen hd ha zero_lt_one hα_pos hα_ne.symm
  exact ⟨_, hx₀, hno⟩

/-! #### Sharpness Counterexample for `Unif[0, a]` when `α < 0`
  (`main.tex:324`, `LLNandCLTProof.tex:698`) -/

private lemma euc1_norm_eq (v : Euc[1]) : ‖v‖ = |v.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
private lemma linearMatrixWalk1_succ (x₀ : Euc[1]) (ω : ℕ → Mat[1]) (m : ℕ) :
    (linearMatrixWalk x₀ ω (m + 1)).ofLp 0 = ω m 0 0 * (linearMatrixWalk x₀ ω m).ofLp 0 := by
  rw [linearMatrixWalk_succ]; simp [matAct_apply, Matrix.mulVec, dotProduct]
private lemma networkActivation_one_neg_alpha {α : ℝ} (hα : α < 0)
    {x₀ : Euc[1]} (hx₀ : x₀ ≠ 0) {ω : ℕ → Mat[1]} (hω : ∀ k : ℕ, 0 < ω k 0 0) :
    ∀ l : ℕ, 1 ≤ l →
      0 < (networkActivation (leakyReLU α) x₀ ω l).ofLp 0 ∧
      ‖networkActivation (leakyReLU α) x₀ ω l‖ =
        (if 0 < x₀.ofLp 0 then (1 : ℝ) else |α|) * ‖linearMatrixWalk x₀ ω l‖ := by
  have hx₀0 : x₀.ofLp 0 ≠ 0 := fun h0 ↦ hx₀ (by ext i; fin_cases i; exact h0)
  have hnet_succ (m : ℕ) : (networkActivation (leakyReLU α) x₀ ω (m + 1)).ofLp 0 =
      max (ω m 0 0 * (networkActivation (leakyReLU α) x₀ ω m).ofLp 0)
        (α * (ω m 0 0 * (networkActivation (leakyReLU α) x₀ ω m).ofLp 0)) := by
    simp [networkActivation_succ, applyActivation_ofLp, leakyReLU_apply, matAct_apply,
      Matrix.mulVec, dotProduct]
  have h1 : 0 < (networkActivation (leakyReLU α) x₀ ω 1).ofLp 0 ∧
      (networkActivation (leakyReLU α) x₀ ω 1).ofLp 0 =
        (if 0 < x₀.ofLp 0 then (1 : ℝ) else -α) * |(linearMatrixWalk x₀ ω 1).ofLp 0| := by
    rw [hnet_succ 0, networkActivation_zero, linearMatrixWalk1_succ, linearMatrixWalk_zero]
    rcases lt_or_gt_of_ne hx₀0 with hneg | hpos
    · have hp : ω 0 0 0 * x₀.ofLp 0 < 0 := mul_neg_of_pos_of_neg (hω 0) hneg
      rw [max_eq_right (hp.trans (mul_pos_of_neg_of_neg hα hp)).le,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hneg.le)), abs_of_neg hp]
      exact ⟨mul_pos_of_neg_of_neg hα hp, by ring⟩
    · have hp : 0 < ω 0 0 0 * x₀.ofLp 0 := mul_pos (hω 0) hpos
      rw [max_eq_left ((mul_neg_of_neg_of_pos hα hp).trans hp).le,
        ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), abs_of_pos hp, one_mul]
      exact ⟨hp, rfl⟩
  have hstep : ∀ l : ℕ, 1 ≤ l →
      0 < (networkActivation (leakyReLU α) x₀ ω l).ofLp 0 ∧
      (networkActivation (leakyReLU α) x₀ ω l).ofLp 0 =
        (if 0 < x₀.ofLp 0 then (1 : ℝ) else -α) * |(linearMatrixWalk x₀ ω l).ofLp 0| := by
    intro l hl; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      obtain ⟨hpos, heq⟩ := ih (Nat.le_add_left 1 k)
      have hp : 0 < ω (k + 1) 0 0 * (networkActivation (leakyReLU α) x₀ ω (k + 1)).ofLp 0 :=
        mul_pos (hω (k + 1)) hpos
      rw [hnet_succ (k + 1), max_eq_left ((mul_neg_of_neg_of_pos hα hp).trans hp).le]
      exact ⟨hp, by
        rw [heq, linearMatrixWalk1_succ x₀ ω (k + 1), abs_mul, abs_of_pos (hω (k + 1))]; ring⟩
  intro l hl; obtain ⟨hpos, heq⟩ := hstep l hl
  exact ⟨hpos, by rw [euc1_norm_eq, euc1_norm_eq, abs_of_pos hpos, heq, abs_of_neg hα]⟩

/-- For `d = 1`, `0 < a`, and `α < 0`, the full LLN conclusion of `ExplicitLeakyReLULLN` (both
almost sure convergence to a common `lam : ℝ` and uniform `L¹` convergence) actually **holds** for
`uniformMatrixMeasure 1 (fun _ _ ↦ 0) (fun _ _ ↦ a)` and `leakyReLU α`, showing that Part (2) of
`Lemma:LLNCounterexample` (`main.tex:324`, `LLNandCLTProof.tex:698`) requires `0 < α`
(not merely `α ≠ 0`). -/
theorem ExplicitLeakyReLULLN_holds_uniform_pos_one_neg_alpha {a : ℝ} (ha : 0 < a)
    {α : ℝ} (hα : α < 0) :
    let μ := uniformMatrixMeasure 1 (fun _ _ ↦ 0) (fun _ _ ↦ a)
    ∃ lam : ℝ,
      (∀ x₀ : Euc[1], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (leakyReLU α) x₀ ω l‖)
          atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean 1, ∫ ω,
        |(1 / (l : ℝ)) *
          (Real.log ‖networkActivation (leakyReLU α) x₀.1 ω l‖ - Real.log ‖x₀.1‖) - lam|
        ∂(matrixPathMeasure μ)) atTop (𝓝 0) := by
  intro μ; have _ : IsProbabilityMeasure μ :=
    (uniformPos_hasEntryDensities 1 ha).isProbabilityMeasure
  obtain ⟨lam, hstd_ae, hstd_L1⟩ := uniformPos_standardLLN 1 ha; let P := matrixPathMeasure μ
  have hae_pos : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < ω k 0 0 :=
    (uniformPos_ae_path_pos_entries 1 ha).mono fun _ h k ↦ h k 0 0
  have hprod_eq : ∀ (x₀ : Euc[1]) (ω : ℕ → Mat[1]), (∀ k : ℕ, 0 < ω k 0 0) → ∀ m : ℕ,
      ‖linearMatrixWalk x₀ ω m‖ = (∏ k ∈ Finset.range m, ω k 0 0) * ‖x₀‖ := fun x₀ ω hω m ↦ by
    induction m with
    | zero => rw [linearMatrixWalk_zero, Finset.prod_range_zero, one_mul]
    | succ m ih =>
      rw [euc1_norm_eq, linearMatrixWalk1_succ, abs_mul, abs_of_pos (hω m), ← euc1_norm_eq, ih,
        Finset.prod_range_succ]; ring
  have hlin_pos : ∀ (x₀ : Euc[1]), x₀ ≠ 0 → ∀ (ω : ℕ → Mat[1]), (∀ k : ℕ, 0 < ω k 0 0) →
      ∀ l : ℕ, 0 < ‖linearMatrixWalk x₀ ω l‖ := fun x₀ hx₀ ω hω l ↦ by
    rw [hprod_eq x₀ ω hω l]; exact mul_pos (Finset.prod_pos fun k _ ↦ hω k) (norm_pos_iff.mpr hx₀)
  refine ⟨lam, fun x₀ hx₀ ↦ ?_, ?_⟩
  · filter_upwards [hae_pos, hstd_ae x₀ hx₀] with ω hω htend
    let c : ℝ := if 0 < x₀.ofLp 0 then (1 : ℝ) else |α|
    have hc : 0 < c := by dsimp only [c]; split_ifs <;> [exact zero_lt_one; exact abs_pos.mpr hα.ne]
    have hinv_c : Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * Real.log c) atTop (𝓝 0) := by
      simpa only [one_div, zero_mul, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log c)
    have hshift := hinv_c.add htend; rw [zero_add] at hshift
    refine hshift.congr' (eventually_ge_atTop 1 |>.mono fun l hl ↦ ?_)
    dsimp only; rw [(networkActivation_one_neg_alpha hα hx₀ hω l hl).2,
      Real.log_mul hc.ne' (hlin_pos x₀ hx₀ ω hω l).ne']; ring
  · let C : ℝ := |Real.log (|α|)|
    have hinv_C : Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * C) atTop (𝓝 0) := by
      simpa only [one_div, zero_mul, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C
    have hzero := hinv_C.add hstd_L1; rw [add_zero] at hzero
    refine squeeze_zero' (Eventually.of_forall fun _ ↦
      Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_ hzero
    have hstep_int : Integrable (fun W : Mat[1] ↦ |Real.log (|W 0 0|)|) μ := by
      dsimp only [μ]
      have hm_step : Measurable (fun W : Mat[1] ↦ |Real.log (|W 0 0|)|) :=
        continuous_abs.measurable.comp (Real.measurable_log.comp
          (continuous_abs.measurable.comp (Matrix.measurable_apply (i := 0) (j := 0))))
      rw [← matrixToGLMeasure_map_val (uniformPos_ae_isUnit_det 1 ha), integrable_map_measure
        hm_step.aestronglyMeasurable Units.continuous_val.measurable.aemeasurable]
      refine (uniformPos_integrable_log_matrixNormMax 1 ha).mono'
        (hm_step.comp Units.continuous_val.measurable).aestronglyMeasurable
        (Eventually.of_forall fun W ↦ ?_)
      change ‖|Real.log (|(W : Mat[1]) 0 0|)|‖ ≤ Real.log (matrixNormMax W)
      rw [Real.norm_eq_abs, abs_abs]
      let e0 : Euc[1] := WithLp.toLp 2 fun _ ↦ 1
      have he0_ne : e0 ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun v : Euc[1] ↦ v.ofLp 0) h)
      have hnorm_e0 : ‖e0‖ = 1 := by rw [euc1_norm_eq]; simp [e0]
      have hact_norm : ‖matAct (W : Mat[1]) e0‖ = |(W : Mat[1]) 0 0| := by
        rw [euc1_norm_eq]; simp [e0, matAct_apply, Matrix.mulVec, dotProduct]
      simpa only [hact_norm, hnorm_e0, div_one] using abs_log_norm_matAct_div_le W he0_ne
    filter_upwards [eventually_ge_atTop 1] with l hl
    have hlog_diff : ∀ (x₀ : NonzeroEuclidean 1), ∀ᵐ ω ∂P,
        Real.log ‖linearMatrixWalk x₀.1 ω l‖ - Real.log ‖x₀.1‖ =
          ∑ k ∈ Finset.range l, Real.log (ω k 0 0) := fun x₀ ↦
      hae_pos.mono fun ω hω ↦ by
        rw [hprod_eq x₀.1 ω hω l, Real.log_mul (Finset.prod_pos fun k _ ↦ hω k).ne'
          (norm_pos_iff.mpr x₀.2).ne', add_sub_cancel_right, Real.log_prod fun k _ ↦ (hω k).ne']
    have hstd_bdd : BddAbove (range fun x₀ : NonzeroEuclidean 1 ↦ ∫ ω,
        |(1 / (l : ℝ)) * (Real.log ‖linearMatrixWalk x₀.1 ω l‖ - Real.log ‖x₀.1‖) - lam| ∂P) :=
      ⟨∫ ω, |(1 / (l : ℝ)) * (∑ k ∈ Finset.range l, Real.log (ω k 0 0)) - lam| ∂P, by
        rintro _ ⟨x₀, rfl⟩
        exact le_of_eq (integral_congr_ae ((hlog_diff x₀).mono fun ω h ↦ by dsimp only; rw [h]))⟩
    have _ : Nonempty (NonzeroEuclidean 1) :=
      ⟨⟨WithLp.toLp 2 fun _ ↦ 1, fun h ↦ one_ne_zero (congrArg (fun v : Euc[1] ↦ v.ofLp 0) h)⟩⟩
    refine ciSup_le fun x₀ ↦ ?_
    let c : ℝ := if 0 < x₀.1.ofLp 0 then (1 : ℝ) else |α|
    have hc : 0 < c := by dsimp only [c]; split_ifs <;> [exact zero_lt_one; exact abs_pos.mpr hα.ne]
    have hlogc_le : |Real.log c| ≤ C := by dsimp only [c, C]; split_ifs; exacts [by simp, le_rfl]
    have hcont_l : Continuous (leakyReLU α) := by
      rw [leakyReLU_eq_genLeakyReLU]; exact continuous_genLeakyReLU 1 α
    let fNet : (ℕ → Mat[1]) → ℝ := fun ω ↦
      |(1 / (l : ℝ)) * (Real.log ‖networkActivation (leakyReLU α) x₀.1 ω l‖ - Real.log ‖x₀.1‖) -
        lam|
    let fLin : (ℕ → Mat[1]) → ℝ := fun ω ↦
      |(1 / (l : ℝ)) * (Real.log ‖linearMatrixWalk x₀.1 ω l‖ - Real.log ‖x₀.1‖) - lam|
    have hm_net : Measurable fNet := ((measurable_const.mul
      (((measurable_networkActivation_of_continuous hcont_l x₀.1 l).norm.log).sub
        measurable_const)).sub measurable_const).norm
    have hlin_int : Integrable fLin P := by
      have hsum_int : Integrable (fun ω : ℕ → Mat[1] ↦
          ∑ k ∈ Finset.range l, |Real.log (|ω k 0 0|)|) P :=
        Finset.induction_on (Finset.range l) (by simp) fun k s hks ih ↦ by
          simp_rw [Finset.sum_insert hks]
          exact ((measurePreserving_eval_infinitePi (fun _ ↦ μ) k).integrable_comp_of_integrable
            hstep_int).add ih
      have hm_lin : Measurable fLin := by
        dsimp only [fLin]; simp_rw [← networkActivation_id_eq_linearMatrixWalk]
        exact ((measurable_const.mul
          (((measurable_networkActivation_of_continuous continuous_id x₀.1 l).norm.log).sub
            measurable_const)).sub measurable_const).norm
      refine ((hsum_int.const_mul (1 / (l : ℝ))).add (integrable_const |lam|)).mono'
        hm_lin.aestronglyMeasurable ?_
      filter_upwards [hae_pos, hlog_diff x₀] with ω hω hld
      dsimp only [fLin]; rw [hld, Real.norm_of_nonneg (abs_nonneg _)]
      refine (abs_sub _ lam).trans (add_le_add_left ?_ |lam|)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (l : ℝ))]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun k _ ↦ by rw [abs_of_pos (hω k)])) (by positivity)
    have hae_bound : ∀ᵐ ω ∂P, fNet ω ≤ (1 / (l : ℝ)) * C + fLin ω := by
      filter_upwards [hae_pos] with ω hω
      dsimp only [fNet, fLin]
      rw [(networkActivation_one_neg_alpha hα x₀.2 hω l hl).2,
        Real.log_mul hc.ne' (hlin_pos x₀.1 x₀.2 ω hω l).ne',
        show (1 / (l : ℝ)) * (Real.log c + Real.log ‖linearMatrixWalk x₀.1 ω l‖ -
          Real.log ‖x₀.1‖) - lam = (1 / (l : ℝ)) * Real.log c + ((1 / (l : ℝ)) *
          (Real.log ‖linearMatrixWalk x₀.1 ω l‖ - Real.log ‖x₀.1‖) - lam) by ring]
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (l : ℝ))]
      exact mul_le_mul_of_nonneg_left hlogc_le (by positivity)
    have hnet_int : Integrable fNet P :=
      ((integrable_const ((1 / (l : ℝ)) * C)).add hlin_int).mono' hm_net.aestronglyMeasurable
        (hae_bound.mono fun ω h ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact h)
    calc ∫ ω, fNet ω ∂P
        ≤ ∫ ω, ((1 / (l : ℝ)) * C + fLin ω) ∂P :=
          integral_mono_ae hnet_int ((integrable_const _).add hlin_int) hae_bound
      _ = (1 / (l : ℝ)) * C + ∫ ω, fLin ω ∂P := by
          rw [integral_add (integrable_const _) hlin_int, integral_const, probReal_univ, one_smul]
      _ ≤ (1 / (l : ℝ)) * C + ⨆ y : NonzeroEuclidean 1, ∫ ω,
            |(1 / (l : ℝ)) * (Real.log ‖linearMatrixWalk y.1 ω l‖ - Real.log ‖y.1‖) - lam| ∂P :=
          add_le_add_right (le_ciSup hstd_bdd x₀) _

/-- Concrete sharpness counterexample at `d = 1`, `a = 1`, `α = -2` showing that the
LLN conclusion of `ExplicitLeakyReLULLN` holds for `Unif[0, 1]` entries when `α < 0`. -/
theorem not_LLNCounterexample_uniform_pos_neg_alpha :
    let μ := uniformMatrixMeasure 1 (fun _ _ ↦ 0) (fun _ _ ↦ 1)
    (0 : ℝ) < 1 ∧ (-2 : ℝ) ≠ 0 ∧
      ∃ lam : ℝ,
        (∀ x₀ : Euc[1], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
          Tendsto (fun l : ℕ ↦
            (1 / (l : ℝ)) * Real.log ‖networkActivation (leakyReLU (-2)) x₀ ω l‖)
            atTop (𝓝 lam)) ∧
        Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean 1, ∫ ω,
          |(1 / (l : ℝ)) *
            (Real.log ‖networkActivation (leakyReLU (-2)) x₀.1 ω l‖ - Real.log ‖x₀.1‖) - lam|
          ∂(matrixPathMeasure μ)) atTop (𝓝 0) :=
  ⟨zero_lt_one, by norm_num,
    ExplicitLeakyReLULLN_holds_uniform_pos_one_neg_alpha zero_lt_one (by norm_num : (-2 : ℝ) < 0)⟩

end Papers.arxiv_2602_10949
end
