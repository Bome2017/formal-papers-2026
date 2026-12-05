module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Kasumba, Ronald Katende,
   "Physics-Informed Residuals for Adaptive Mesh Refinement in Finite-Difference PDE Solvers",
   arXiv:2606.02475, https://arxiv.org/abs/2606.02475. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PINN-Guided Adaptive Mesh Refinement Framework and Fourier-MLP Ansatz

This module formalizes the PINN-guided adaptive mesh refinement (PINN-AMR) framework of
Kasumba and Katende (`arXiv:2606.02475`):

1. **General time-dependent PDE setting**: bounded spatial domains `Ω ⊂ ℝ^d` (`1 ≤ d ≤ 3`) over
   `(0, T]` and the solution predicate `IsGeneralPdeSolution`.
2. **Composite PINN training loss and hyperparameters**: `pinnResidualLoss`, `pinnBoundaryLoss`,
   `pinnInitialLoss`, and `pinnAmrLoss` bridged to `NeuralNetwork`, together with the paper
   hyperparameters (`λ_r = 1`, `λ_b = 10`, `λ_i = 10`, 3000 steps, 1500/512/512 samples, seed
   2026, 5 refinement rounds, 32 Fourier features, 4 hidden layers of width 72).
3. **Fourier-feature + 4-hidden-layer width-72 `tanh` MLP ansatz**: `fourierFeatureMap`,
   `fourierNetworkRealize`, `fourierSpaceTimeRealize`, `IsPaperPinnArch`, and exact parameter
   counts for Burgers (`20665`), nonlinear Schrödinger (`20810`), and Navier–Stokes (`21028`).
4. **Pointwise residual and cellwise marking indicator**: `pointwiseResidual`,
   `residualMagnitude`, `cellIndicatorSq`, and `cellIndicator` with nonnegativity, exact-zero
   equivalence, `inf'`/`sup'` bounds, and `2^(-d)` subdivision volume scaling.
5. **Joint non-vacuity witness**: `exists_paperPinn_joint_witness` on `Ω = (0, 1) ⊂ ℝ¹` for
   `∂_t u = 0` separating an exact `IsPaperPinnArch 2 1` network from a bias-shifted network.

## Main declarations

- **Problem setting**: `IsPdeDomain`, `isPdeDomain_def`, `isPdeDomain_iff`,
  `IsGeneralPdeSolution`, `isGeneralPdeSolution_def`, `isGeneralPdeSolution_iff`.
- **PINN composite loss**: `pinnResidualLoss`, `pinnBoundaryLoss`, `pinnInitialLoss`,
  `pinnAmrLoss`, `pinnResidualLoss_eq_physicsLoss`, `pinnBoundaryLoss_eq_boundaryLoss`,
  `pinnInitialLoss_eq_dataLoss`, `pinnAmrLoss_eq_pinnDataLoss`, `pinnAmrLoss_nonneg`,
  `pinnAmrLoss_eq_zero_iff`, `pinnAmrLoss_eq_zero_of_isGeneralPdeSolution`,
  `isMinOn_pinnAmrLoss_of_isGeneralPdeSolution`, `paperLambdaR`, `paperLambdaB`, `paperLambdaI`,
  `pinnAmrLoss_paperWeights_nonneg`, `pinnAmrLoss_paperWeights_eq_zero_iff`.
- **Fourier-MLP ansatz**: `fourierFeatureMap`, `contDiff_fourierFeatureMap`,
  `fourierNetworkRealize`, `contDiff_fourierNetworkRealize`, `fourierSpaceTimeRealize`,
  `contDiff_fourierSpaceTimeRealize`, `IsPaperPinnArch`, `isPaperPinnArch_inDim`,
  `isPaperPinnArch_outDim`, `isPaperPinnArch_length`, `isPaperPinnArch_hiddenLength`,
  `isPaperPinnArch_hiddenDim`, `isPaperPinnArch_hasPosDims`, `paramCount_of_isPaperPinnArch`,
  `exists_isPaperPinnArch`, `paramCount_burgers_eq_20665`, `paramCount_nls_eq_20810`,
  `paramCount_ns_eq_21028`.
- **Cellwise indicator**: `pointwiseResidual`, `pointwiseResidual_eq_physicsResidual`,
  `residualMagnitude`, `cellIndicatorSq`, `cellIndicator`, `cellIndicatorSq_nonneg`,
  `cellIndicator_nonneg`, `cellIndicator_sq`, `cellIndicatorSq_eq_zero_of_residual_zero`,
  `cellIndicatorSq_eq_zero_iff`, `cellIndicatorSq_lower_le`, `cellIndicatorSq_le_upper`,
  `cellIndicatorSq_scale_volume`.
- **Witness**: `exists_paperPinn_joint_witness`.

## Source correspondence

From `arxiv_final_copy.tex`:

- §2.1 (`\eqref{eq:general_pde_amr}`–`\eqref{eq:general_ic_amr}`): `IsPdeDomain`,
  `IsGeneralPdeSolution`.
- §2.2 (`\eqref{eq:pinnamr_loss}`–`\eqref{eq:pinnamr_initial_loss}`): `pinnResidualLoss`,
  `pinnBoundaryLoss`, `pinnInitialLoss`, `pinnAmrLoss`.
- §2.2 (`\eqref{eq:pinnamr_pointwise_residual}`–`\eqref{eq:pinnamr_cell_indicator}`):
  `pointwiseResidual`, `residualMagnitude`, `cellIndicatorSq`, `cellIndicator`.
- §2.6 and Tables 2–4: `paperLambdaR`, `paperLambdaB`, `paperLambdaI`, `paperTrainingSteps`,
  `paperCollocationCount`, `paperBoundaryCount`, `paperInitialCount`, `paperMaxRefinementLevel`,
  `paperSeed`, `paperFourierFreqs`, `paperHiddenLayers`, `paperHiddenWidth`, `fourierFeatureMap`,
  `fourierNetworkRealize`, `fourierSpaceTimeRealize`, `IsPaperPinnArch`,
  `paramCount_burgers_eq_20665`, `paramCount_nls_eq_20810`, `paramCount_ns_eq_21028`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02475

/-! ### General PDE Setting -/

section ProblemSetting

/-- Admissible space-time PDE domain conditions: spatial dimension `1 ≤ d ≤ 3`, bounded spatial
domain `Ω ⊂ ℝ^d`, and positive final time `0 < T`. -/
def IsPdeDomain (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) : Prop :=
  1 ≤ d ∧ d ≤ 3 ∧ Bornology.IsBounded Ω ∧ 0 < T

/-- Definitional characterization of `IsPdeDomain`. -/
lemma isPdeDomain_def (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    IsPdeDomain d Ω T ↔ 1 ≤ d ∧ d ≤ 3 ∧ Bornology.IsBounded Ω ∧ 0 < T := Iff.rfl

/-- Characterization of `IsPdeDomain`. -/
@[simp, grind =]
lemma isPdeDomain_iff (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    IsPdeDomain d Ω T ↔ 1 ≤ d ∧ d ≤ 3 ∧ Bornology.IsBounded Ω ∧ 0 < T := Iff.rfl

/-- Classical pointwise PDE solution predicate requiring `Nop u = f` on `Ω × (0, T]`,
`Bop u = g` on `frontier Ω × (0, T]`, and `u (·, 0) = u₀` on `Ω`. -/
def IsGeneralPdeSolution {d q b : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (Bop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) : Prop :=
  (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, Nop u (x, t) = f (x, t)) ∧
    (∀ x ∈ frontier Ω, ∀ t ∈ Set.Ioc 0 T, Bop u (x, t) = g (x, t)) ∧
    (∀ x ∈ Ω, u (x, 0) = u₀ x)

/-- Definitional characterization of `IsGeneralPdeSolution`. -/
lemma isGeneralPdeSolution_def {d q b : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (Bop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    IsGeneralPdeSolution Ω T Nop Bop f g u₀ u ↔
      (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, Nop u (x, t) = f (x, t)) ∧
      (∀ x ∈ frontier Ω, ∀ t ∈ Set.Ioc 0 T, Bop u (x, t) = g (x, t)) ∧
      (∀ x ∈ Ω, u (x, 0) = u₀ x) := Iff.rfl

/-- Characterization of `IsGeneralPdeSolution`. -/
@[simp, grind =]
lemma isGeneralPdeSolution_iff {d q b : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (Bop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    IsGeneralPdeSolution Ω T Nop Bop f g u₀ u ↔
      (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, Nop u (x, t) = f (x, t)) ∧
      (∀ x ∈ frontier Ω, ∀ t ∈ Set.Ioc 0 T, Bop u (x, t) = g (x, t)) ∧
      (∀ x ∈ Ω, u (x, 0) = u₀ x) := Iff.rfl

end ProblemSetting

/-! ### PINN Composite Loss and Paper Hyperparameters -/

section PinnLosses

section LossDefinitions

variable {d q b : ℕ}
variable {ι_r ι_b ι_i : Type*} [Fintype ι_r] [Fintype ι_b] [Fintype ι_i]

/-- Mean-squared interior PDE residual loss `(∑ j, ‖Nop u (pts_r j) - f (pts_r j)‖ ^ 2) / N_r`.
On an empty sample type (`IsEmpty ι_r`), real division totalizes this loss to `0`. -/
noncomputable def pinnResidualLoss
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (pts_r : ι_r → EuclideanSpace ℝ (Fin d) × ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) : ℝ :=
  (∑ j : ι_r, ‖Nop u (pts_r j) - f (pts_r j)‖ ^ 2) / (Fintype.card ι_r : ℝ)

/-- Definitional expansion of `pinnResidualLoss`. -/
lemma pinnResidualLoss_def
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (pts_r : ι_r → EuclideanSpace ℝ (Fin d) × ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    pinnResidualLoss Nop f pts_r u =
      (∑ j : ι_r, ‖Nop u (pts_r j) - f (pts_r j)‖ ^ 2) / (Fintype.card ι_r : ℝ) := rfl

/-- Mean-squared boundary mismatch loss `(∑ j, ‖Bop u (pts_b j) - g (pts_b j)‖ ^ 2) / N_b`.
On an empty boundary sample type (`IsEmpty ι_b`), real division totalizes this loss to `0`. -/
noncomputable def pinnBoundaryLoss
    (Bop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d) × ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) : ℝ :=
  (∑ j : ι_b, ‖Bop u (pts_b j) - g (pts_b j)‖ ^ 2) / (Fintype.card ι_b : ℝ)

/-- Definitional expansion of `pinnBoundaryLoss`. -/
lemma pinnBoundaryLoss_def
    (Bop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d) × ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    pinnBoundaryLoss Bop g pts_b u =
      (∑ j : ι_b, ‖Bop u (pts_b j) - g (pts_b j)‖ ^ 2) / (Fintype.card ι_b : ℝ) := rfl

/-- Mean-squared initial-condition mismatch loss
`(∑ j, ‖u (pts_i j, 0) - u₀ (pts_i j)‖ ^ 2) / N_i`.
On an empty initial sample type (`IsEmpty ι_i`), real division totalizes this loss to `0`. -/
noncomputable def pinnInitialLoss (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (pts_i : ι_i → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) : ℝ :=
  (∑ j : ι_i, ‖u (pts_i j, 0) - u₀ (pts_i j)‖ ^ 2) / (Fintype.card ι_i : ℝ)

/-- Definitional expansion of `pinnInitialLoss`. -/
lemma pinnInitialLoss_def (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (pts_i : ι_i → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    pinnInitialLoss u₀ pts_i u =
      (∑ j : ι_i, ‖u (pts_i j, 0) - u₀ (pts_i j)‖ ^ 2) / (Fintype.card ι_i : ℝ) := rfl

/-- Composite weighted PINN training loss combining interior PDE residual, boundary condition,
and initial-condition terms. -/
noncomputable def pinnAmrLoss (lam_r lam_b lam_i : ℝ)
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (Bop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (pts_r : ι_r → EuclideanSpace ℝ (Fin d) × ℝ)
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d) × ℝ) (pts_i : ι_i → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) : ℝ :=
  lam_r * pinnResidualLoss Nop f pts_r u +
    lam_b * pinnBoundaryLoss Bop g pts_b u + lam_i * pinnInitialLoss u₀ pts_i u

/-- Definitional expansion of `pinnAmrLoss`. -/
lemma pinnAmrLoss_def (lam_r lam_b lam_i : ℝ)
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (Bop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (pts_r : ι_r → EuclideanSpace ℝ (Fin d) × ℝ)
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d) × ℝ) (pts_i : ι_i → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    pinnAmrLoss lam_r lam_b lam_i Nop f Bop g u₀ pts_r pts_b pts_i u =
      lam_r * pinnResidualLoss Nop f pts_r u +
        lam_b * pinnBoundaryLoss Bop g pts_b u + lam_i * pinnInitialLoss u₀ pts_i u := rfl

/-- Bridge identifying `pinnResidualLoss` with `NeuralNetwork.physicsLoss`. -/
theorem pinnResidualLoss_eq_physicsLoss
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (pts_r : ι_r → EuclideanSpace ℝ (Fin d) × ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    pinnResidualLoss Nop f pts_r u = NeuralNetwork.physicsLoss Nop f pts_r u := by
  rw [pinnResidualLoss_def, NeuralNetwork.physicsLoss_def]
  simp only [NeuralNetwork.physicsResidual_apply]

/-- Bridge identifying `pinnBoundaryLoss` with `NeuralNetwork.boundaryLoss`. -/
theorem pinnBoundaryLoss_eq_boundaryLoss
    (Bop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d) × ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    pinnBoundaryLoss Bop g pts_b u = NeuralNetwork.boundaryLoss Bop g pts_b u := by
  rw [pinnBoundaryLoss_def, NeuralNetwork.boundaryLoss_def]

/-- Bridge identifying `pinnInitialLoss` with `NeuralNetwork.dataLoss` evaluated at `t = 0`. -/
theorem pinnInitialLoss_eq_dataLoss (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (pts_i : ι_i → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    pinnInitialLoss u₀ pts_i u =
      NeuralNetwork.dataLoss (fun j ↦ (pts_i j, (0 : ℝ))) (fun j ↦ u₀ (pts_i j)) u := by
  rw [pinnInitialLoss_def, NeuralNetwork.dataLoss_def]

/-- Bridge identifying `pinnAmrLoss` with `NeuralNetwork.pinnDataLoss`. -/
theorem pinnAmrLoss_eq_pinnDataLoss (lam_r lam_b lam_i : ℝ)
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (Bop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (pts_r : ι_r → EuclideanSpace ℝ (Fin d) × ℝ)
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d) × ℝ) (pts_i : ι_i → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    pinnAmrLoss lam_r lam_b lam_i Nop f Bop g u₀ pts_r pts_b pts_i u =
      NeuralNetwork.pinnDataLoss lam_r lam_b lam_i Nop f Bop g pts_r pts_b
        (fun j ↦ (pts_i j, (0 : ℝ))) (fun j ↦ u₀ (pts_i j)) u := by
  rw [pinnAmrLoss_def, NeuralNetwork.pinnDataLoss_def, NeuralNetwork.pinnLoss_def,
    pinnResidualLoss_eq_physicsLoss, pinnBoundaryLoss_eq_boundaryLoss, pinnInitialLoss_eq_dataLoss]

/-- Nonnegativity of `pinnResidualLoss`. -/
theorem pinnResidualLoss_nonneg
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (pts_r : ι_r → EuclideanSpace ℝ (Fin d) × ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    0 ≤ pinnResidualLoss Nop f pts_r u := by
  rw [pinnResidualLoss_eq_physicsLoss]; exact NeuralNetwork.physicsLoss_nonneg Nop f pts_r u

/-- Nonnegativity of `pinnBoundaryLoss`. -/
theorem pinnBoundaryLoss_nonneg
    (Bop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d) × ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    0 ≤ pinnBoundaryLoss Bop g pts_b u := by
  rw [pinnBoundaryLoss_eq_boundaryLoss]; exact NeuralNetwork.boundaryLoss_nonneg Bop g pts_b u

/-- Nonnegativity of `pinnInitialLoss`. -/
theorem pinnInitialLoss_nonneg (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (pts_i : ι_i → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    0 ≤ pinnInitialLoss u₀ pts_i u := by
  rw [pinnInitialLoss_eq_dataLoss]; exact NeuralNetwork.dataLoss_nonneg _ _ u

/-- Nonnegativity of `pinnAmrLoss` under nonnegative component weights. -/
theorem pinnAmrLoss_nonneg {lam_r lam_b lam_i : ℝ}
    (hr : 0 ≤ lam_r) (hb : 0 ≤ lam_b) (hi : 0 ≤ lam_i)
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (Bop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (pts_r : ι_r → EuclideanSpace ℝ (Fin d) × ℝ)
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d) × ℝ) (pts_i : ι_i → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    0 ≤ pinnAmrLoss lam_r lam_b lam_i Nop f Bop g u₀ pts_r pts_b pts_i u := by
  rw [pinnAmrLoss_eq_pinnDataLoss]
  exact NeuralNetwork.pinnDataLoss_nonneg hr hb hi Nop f Bop g pts_r pts_b _ _ u

/-- Totalized-division behavior: `pinnResidualLoss` vanishes on an empty sample type. -/
theorem pinnResidualLoss_eq_zero_of_isEmpty [IsEmpty ι_r]
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (pts_r : ι_r → EuclideanSpace ℝ (Fin d) × ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    pinnResidualLoss Nop f pts_r u = 0 := by
  rw [pinnResidualLoss_eq_physicsLoss]
  exact NeuralNetwork.physicsLoss_eq_zero_of_isEmpty Nop f pts_r u

/-- Totalized-division behavior: `pinnBoundaryLoss` vanishes on an empty boundary sample type. -/
theorem pinnBoundaryLoss_eq_zero_of_isEmpty [IsEmpty ι_b]
    (Bop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d) × ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    pinnBoundaryLoss Bop g pts_b u = 0 := by
  rw [pinnBoundaryLoss_eq_boundaryLoss]
  exact NeuralNetwork.boundaryLoss_eq_zero_of_isEmpty Bop g pts_b u

/-- Totalized-division behavior: `pinnInitialLoss` vanishes on an empty initial sample type. -/
theorem pinnInitialLoss_eq_zero_of_isEmpty [IsEmpty ι_i]
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (pts_i : ι_i → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    pinnInitialLoss u₀ pts_i u = 0 := by
  rw [pinnInitialLoss_eq_dataLoss]; exact NeuralNetwork.dataLoss_eq_zero_of_isEmpty _ _ u

/-- Totalized-division behavior: `pinnAmrLoss` vanishes when all three sample types are empty. -/
theorem pinnAmrLoss_eq_zero_of_isEmpty [IsEmpty ι_r] [IsEmpty ι_b] [IsEmpty ι_i]
    (lam_r lam_b lam_i : ℝ)
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (Bop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (pts_r : ι_r → EuclideanSpace ℝ (Fin d) × ℝ)
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d) × ℝ) (pts_i : ι_i → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    pinnAmrLoss lam_r lam_b lam_i Nop f Bop g u₀ pts_r pts_b pts_i u = 0 := by
  rw [pinnAmrLoss_def, pinnResidualLoss_eq_zero_of_isEmpty, pinnBoundaryLoss_eq_zero_of_isEmpty,
    pinnInitialLoss_eq_zero_of_isEmpty]
  ring

/-- On nonempty finite sample types with strictly positive weights, `pinnAmrLoss` vanishes if
and only if `u` satisfies the PDE, boundary, and initial equations at every sampled point. -/
theorem pinnAmrLoss_eq_zero_iff [Nonempty ι_r] [Nonempty ι_b] [Nonempty ι_i]
    {lam_r lam_b lam_i : ℝ} (hr : 0 < lam_r) (hb : 0 < lam_b) (hi : 0 < lam_i)
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (Bop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (pts_r : ι_r → EuclideanSpace ℝ (Fin d) × ℝ)
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d) × ℝ) (pts_i : ι_i → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    pinnAmrLoss lam_r lam_b lam_i Nop f Bop g u₀ pts_r pts_b pts_i u = 0 ↔
      (∀ j, Nop u (pts_r j) = f (pts_r j)) ∧
      (∀ j, Bop u (pts_b j) = g (pts_b j)) ∧ (∀ j, u (pts_i j, 0) = u₀ (pts_i j)) := by
  rw [pinnAmrLoss_eq_pinnDataLoss]
  exact NeuralNetwork.pinnDataLoss_eq_zero_iff hr hb hi Nop f Bop g pts_r pts_b _ _ u

/-- Any classical PDE solution evaluated on interior, boundary, and initial sample grids has zero
composite PINN loss. -/
theorem pinnAmrLoss_eq_zero_of_isGeneralPdeSolution
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} (lam_r lam_b lam_i : ℝ)
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (Bop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (pts_r : ι_r → EuclideanSpace ℝ (Fin d) × ℝ)
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d) × ℝ) (pts_i : ι_i → EuclideanSpace ℝ (Fin d))
    (hpts_r : ∀ j, (pts_r j).1 ∈ Ω ∧ (pts_r j).2 ∈ Set.Ioc 0 T)
    (hpts_b : ∀ j, (pts_b j).1 ∈ frontier Ω ∧ (pts_b j).2 ∈ Set.Ioc 0 T)
    (hpts_i : ∀ j, pts_i j ∈ Ω)
    {u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)}
    (hu : IsGeneralPdeSolution Ω T Nop Bop f g u₀ u) :
    pinnAmrLoss lam_r lam_b lam_i Nop f Bop g u₀ pts_r pts_b pts_i u = 0 := by
  rcases hu with ⟨hpde, hbc, hic⟩
  rw [pinnAmrLoss_eq_pinnDataLoss, NeuralNetwork.pinnDataLoss_def, NeuralNetwork.pinnLoss_def,
    NeuralNetwork.physicsLoss_eq_zero_of_exact Nop f pts_r
      (fun j ↦ hpde _ (hpts_r j).1 _ (hpts_r j).2),
    NeuralNetwork.boundaryLoss_eq_zero_of_exact Bop g pts_b
      (fun j ↦ hbc _ (hpts_b j).1 _ (hpts_b j).2),
    NeuralNetwork.dataLoss_eq_zero_of_exact _ _ (fun j ↦ hic _ (hpts_i j))]
  ring

/-- Global optimality (`IsMinOn ... Set.univ`) of any classical PDE solution for `pinnAmrLoss`
with nonnegative weights and valid interior, boundary, and initial sample grids. -/
theorem isMinOn_pinnAmrLoss_of_isGeneralPdeSolution
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} {lam_r lam_b lam_i : ℝ}
    (hr : 0 ≤ lam_r) (hb : 0 ≤ lam_b) (hi : 0 ≤ lam_i)
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (Bop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (pts_r : ι_r → EuclideanSpace ℝ (Fin d) × ℝ)
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d) × ℝ) (pts_i : ι_i → EuclideanSpace ℝ (Fin d))
    (hpts_r : ∀ j, (pts_r j).1 ∈ Ω ∧ (pts_r j).2 ∈ Set.Ioc 0 T)
    (hpts_b : ∀ j, (pts_b j).1 ∈ frontier Ω ∧ (pts_b j).2 ∈ Set.Ioc 0 T)
    (hpts_i : ∀ j, pts_i j ∈ Ω)
    {u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)}
    (hu : IsGeneralPdeSolution Ω T Nop Bop f g u₀ u) :
    IsMinOn (pinnAmrLoss lam_r lam_b lam_i Nop f Bop g u₀ pts_r pts_b pts_i) Set.univ u := by
  intro v _
  change pinnAmrLoss lam_r lam_b lam_i Nop f Bop g u₀ pts_r pts_b pts_i u ≤
    pinnAmrLoss lam_r lam_b lam_i Nop f Bop g u₀ pts_r pts_b pts_i v
  rw [pinnAmrLoss_eq_zero_of_isGeneralPdeSolution lam_r lam_b lam_i Nop f Bop g u₀
    pts_r pts_b pts_i hpts_r hpts_b hpts_i hu]
  exact pinnAmrLoss_nonneg hr hb hi Nop f Bop g u₀ pts_r pts_b pts_i v

end LossDefinitions

section Hyperparameters

/-- Residual loss weight `λ_r = 1` used in the reported experiments. -/
def paperLambdaR : ℝ := 1
/-- Definitional value of `paperLambdaR`. -/
lemma paperLambdaR_def : paperLambdaR = 1 := rfl
/-- Boundary loss weight `λ_b = 10` used in the reported experiments. -/
def paperLambdaB : ℝ := 10
/-- Definitional value of `paperLambdaB`. -/
lemma paperLambdaB_def : paperLambdaB = 10 := rfl
/-- Initial-condition loss weight `λ_i = 10` used in the reported experiments. -/
def paperLambdaI : ℝ := 10
/-- Definitional value of `paperLambdaI`. -/
lemma paperLambdaI_def : paperLambdaI = 10 := rfl
/-- Number of PINN Adam training steps `3000` used in the reported experiments. -/
def paperTrainingSteps : ℕ := 3000
/-- Definitional value of `paperTrainingSteps`. -/
lemma paperTrainingSteps_def : paperTrainingSteps = 3000 := rfl
/-- Number of interior collocation samples `1500` per training step. -/
def paperCollocationCount : ℕ := 1500
/-- Definitional value of `paperCollocationCount`. -/
lemma paperCollocationCount_def : paperCollocationCount = 1500 := rfl
/-- Number of boundary samples `512`. -/
def paperBoundaryCount : ℕ := 512
/-- Definitional value of `paperBoundaryCount`. -/
lemma paperBoundaryCount_def : paperBoundaryCount = 512 := rfl
/-- Number of initial-condition samples `512`. -/
def paperInitialCount : ℕ := 512
/-- Definitional value of `paperInitialCount`. -/
lemma paperInitialCount_def : paperInitialCount = 512 := rfl
/-- Maximum adaptive refinement round budget `L_max = 5`. -/
def paperMaxRefinementLevel : ℕ := 5
/-- Definitional value of `paperMaxRefinementLevel`. -/
lemma paperMaxRefinementLevel_def : paperMaxRefinementLevel = 5 := rfl
/-- Random seed `2026` used in the reported experiments. -/
def paperSeed : ℕ := 2026
/-- Definitional value of `paperSeed`. -/
lemma paperSeed_def : paperSeed = 2026 := rfl
/-- Number of random Fourier feature frequencies `m = 32`. -/
def paperFourierFreqs : ℕ := 32
/-- Definitional value of `paperFourierFreqs`. -/
lemma paperFourierFreqs_def : paperFourierFreqs = 32 := rfl
/-- Number of hidden layers `4` in the PINN MLP architecture. -/
def paperHiddenLayers : ℕ := 4
/-- Definitional value of `paperHiddenLayers`. -/
lemma paperHiddenLayers_def : paperHiddenLayers = 4 := rfl
/-- Hidden layer width `72` in the PINN MLP architecture. -/
def paperHiddenWidth : ℕ := 72
/-- Definitional value of `paperHiddenWidth`. -/
lemma paperHiddenWidth_def : paperHiddenWidth = 72 := rfl

/-- Nonnegativity of `pinnAmrLoss` with the reported experimental weights `(1, 10, 10)`. -/
theorem pinnAmrLoss_paperWeights_nonneg {d q b : ℕ}
    {ι_r ι_b ι_i : Type*} [Fintype ι_r] [Fintype ι_b] [Fintype ι_i]
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (Bop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (pts_r : ι_r → EuclideanSpace ℝ (Fin d) × ℝ)
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d) × ℝ) (pts_i : ι_i → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    0 ≤ pinnAmrLoss paperLambdaR paperLambdaB paperLambdaI Nop f Bop g u₀
      pts_r pts_b pts_i u :=
  pinnAmrLoss_nonneg (by norm_num [paperLambdaR]) (by norm_num [paperLambdaB])
    (by norm_num [paperLambdaI]) Nop f Bop g u₀ pts_r pts_b pts_i u

/-- Zero-loss characterization of `pinnAmrLoss` with the reported positive weights `(1, 10, 10)`
on nonempty sample grids. -/
theorem pinnAmrLoss_paperWeights_eq_zero_iff {d q b : ℕ}
    {ι_r ι_b ι_i : Type*} [Fintype ι_r] [Fintype ι_b] [Fintype ι_i]
    [Nonempty ι_r] [Nonempty ι_b] [Nonempty ι_i]
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (Bop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin b))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (pts_r : ι_r → EuclideanSpace ℝ (Fin d) × ℝ)
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d) × ℝ) (pts_i : ι_i → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    pinnAmrLoss paperLambdaR paperLambdaB paperLambdaI Nop f Bop g u₀ pts_r pts_b pts_i u = 0 ↔
      (∀ j, Nop u (pts_r j) = f (pts_r j)) ∧
      (∀ j, Bop u (pts_b j) = g (pts_b j)) ∧ (∀ j, u (pts_i j, 0) = u₀ (pts_i j)) :=
  pinnAmrLoss_eq_zero_iff (by norm_num [paperLambdaR]) (by norm_num [paperLambdaB])
    (by norm_num [paperLambdaI]) Nop f Bop g u₀ pts_r pts_b pts_i u

end Hyperparameters

end PinnLosses

/-! ### Fourier-Feature and 4-Hidden-Layer Width-72 `tanh` MLP Ansatz -/

section FourierNetwork

/-- Fourier feature map concatenating the raw coordinates `x : Fin d_in → ℝ` with
`sin (B *ᵥ x)` and `cos (B *ᵥ x)` for a frequency matrix `B : Matrix (Fin m) (Fin d_in) ℝ`. -/
noncomputable def fourierFeatureMap {m d_in : ℕ} (B : Matrix (Fin m) (Fin d_in) ℝ)
    (x : Fin d_in → ℝ) : Fin (d_in + 2 * m) → ℝ :=
  fun i ↦
    if h₁ : (i : ℕ) < d_in then x ⟨i, h₁⟩
    else if h₂ : (i : ℕ) < d_in + m then Real.sin ((B.mulVec x) ⟨i - d_in, by omega⟩)
    else Real.cos ((B.mulVec x) ⟨i - (d_in + m), by omega⟩)

/-- Definitional expansion of `fourierFeatureMap`. -/
lemma fourierFeatureMap_def {m d_in : ℕ} (B : Matrix (Fin m) (Fin d_in) ℝ)
    (x : Fin d_in → ℝ) (i : Fin (d_in + 2 * m)) :
    fourierFeatureMap B x i =
      if h₁ : (i : ℕ) < d_in then x ⟨i, h₁⟩
      else if h₂ : (i : ℕ) < d_in + m then Real.sin ((B.mulVec x) ⟨i - d_in, by omega⟩)
      else Real.cos ((B.mulVec x) ⟨i - (d_in + m), by omega⟩) := rfl

/-- Raw-coordinate block evaluation of `fourierFeatureMap`. -/
@[simp, grind =]
lemma fourierFeatureMap_apply_coord {m d_in : ℕ} (B : Matrix (Fin m) (Fin d_in) ℝ)
    (x : Fin d_in → ℝ) (j : Fin d_in) :
    fourierFeatureMap B x ⟨j, by omega⟩ = x j := by
  rw [fourierFeatureMap_def]; simp

/-- Sine-feature block evaluation of `fourierFeatureMap`. -/
@[simp, grind =]
lemma fourierFeatureMap_apply_sin {m d_in : ℕ} (B : Matrix (Fin m) (Fin d_in) ℝ)
    (x : Fin d_in → ℝ) (k : Fin m) :
    fourierFeatureMap B x ⟨d_in + k, by omega⟩ = Real.sin ((B.mulVec x) k) := by
  rw [fourierFeatureMap_def]
  have h₁ : ¬ (d_in + (k : ℕ) < d_in) := by omega
  have h₂ : d_in + (k : ℕ) < d_in + m := by omega
  simp [h₁, h₂]

/-- Cosine-feature block evaluation of `fourierFeatureMap`. -/
@[simp, grind =]
lemma fourierFeatureMap_apply_cos {m d_in : ℕ} (B : Matrix (Fin m) (Fin d_in) ℝ)
    (x : Fin d_in → ℝ) (k : Fin m) :
    fourierFeatureMap B x ⟨d_in + m + k, by omega⟩ = Real.cos ((B.mulVec x) k) := by
  rw [fourierFeatureMap_def]
  have h₁ : ¬ (d_in + m + (k : ℕ) < d_in) := by omega
  have h₂ : ¬ (d_in + m + (k : ℕ) < d_in + m) := by omega
  simp [h₁, h₂]

private lemma contDiff_mulVec_coord {m d_in : ℕ} (B : Matrix (Fin m) (Fin d_in) ℝ)
    {k : WithTop ℕ∞} (r : Fin m) :
    ContDiff ℝ k (fun x : Fin d_in → ℝ ↦ (B.mulVec x) r) := by
  change ContDiff ℝ k (fun x : Fin d_in → ℝ ↦ ∑ j : Fin d_in, B r j * x j)
  exact ContDiff.sum fun j _ ↦
    contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d_in ↦ ℝ) j)

/-- Smoothness (`ContDiff ℝ k` for every `k : WithTop ℕ∞`) of the Fourier feature embedding. -/
theorem contDiff_fourierFeatureMap {m d_in : ℕ} (B : Matrix (Fin m) (Fin d_in) ℝ)
    {k : WithTop ℕ∞} : ContDiff ℝ k (fourierFeatureMap B) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  by_cases h₁ : (i : ℕ) < d_in
  · have hfn : (fun x : Fin d_in → ℝ ↦ fourierFeatureMap B x i) = fun x ↦ x ⟨i, h₁⟩ := by
      ext x; rw [fourierFeatureMap_def]; split_ifs; rfl
    rw [hfn]; exact contDiff_apply ℝ (fun _ : Fin d_in ↦ ℝ) ⟨i, h₁⟩
  · by_cases h₂ : (i : ℕ) < d_in + m
    · have hfn : (fun x : Fin d_in → ℝ ↦ fourierFeatureMap B x i) =
          fun x ↦ Real.sin ((B.mulVec x) ⟨i - d_in, by omega⟩) := by
        ext x; rw [fourierFeatureMap_def]; split_ifs; rfl
      rw [hfn]; exact Real.contDiff_sin.comp (contDiff_mulVec_coord B _)
    · have hfn : (fun x : Fin d_in → ℝ ↦ fourierFeatureMap B x i) =
          fun x ↦ Real.cos ((B.mulVec x) ⟨i - (d_in + m), by omega⟩) := by
        ext x; rw [fourierFeatureMap_def]; split_ifs; rfl
      rw [hfn]; exact Real.contDiff_cos.comp (contDiff_mulVec_coord B _)

/-- Realization of a `Real.tanh`-activated MLP composed with a Fourier feature embedding on
coordinate space `Fin d_in → ℝ`. -/
noncomputable def fourierNetworkRealize {m d_in q : ℕ} (B : Matrix (Fin m) (Fin d_in) ℝ)
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d_in + 2 * m) (hout : Φ.outDim = q)
    (x : Fin d_in → ℝ) : Fin q → ℝ :=
  Φ.realizeAt Real.tanh hin hout (fourierFeatureMap B x)

/-- Definitional expansion of `fourierNetworkRealize`. -/
lemma fourierNetworkRealize_def {m d_in q : ℕ} (B : Matrix (Fin m) (Fin d_in) ℝ)
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d_in + 2 * m) (hout : Φ.outDim = q)
    (x : Fin d_in → ℝ) :
    fourierNetworkRealize B Φ hin hout x =
      Φ.realizeAt Real.tanh hin hout (fourierFeatureMap B x) := rfl

/-- Evaluation of `fourierNetworkRealize` at a coordinate `i : Fin q`. -/
@[simp, grind =]
lemma fourierNetworkRealize_apply {m d_in q : ℕ} (B : Matrix (Fin m) (Fin d_in) ℝ)
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d_in + 2 * m) (hout : Φ.outDim = q)
    (x : Fin d_in → ℝ) (i : Fin q) :
    fourierNetworkRealize B Φ hin hout x i =
      Φ.realizeAt Real.tanh hin hout (fourierFeatureMap B x) i := rfl

/-- Smoothness (`C^∞`) of `fourierNetworkRealize`. -/
theorem contDiff_fourierNetworkRealize {m d_in q : ℕ} (B : Matrix (Fin m) (Fin d_in) ℝ)
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d_in + 2 * m) (hout : Φ.outDim = q) :
    ContDiff ℝ ⊤ (fourierNetworkRealize B Φ hin hout) :=
  (Φ.contDiff_realizeAt NeuralNetwork.contDiff_tanh hin hout).comp
    (contDiff_fourierFeatureMap B)

/-- Space-time realization of a Fourier-feature `tanh` MLP mapping
`EuclideanSpace ℝ (Fin d) × ℝ` to `EuclideanSpace ℝ (Fin q)` by appending time `t` via
`Fin.snoc`. -/
noncomputable def fourierSpaceTimeRealize {m d q : ℕ}
    (B : Matrix (Fin m) (Fin (d + 1)) ℝ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = d + 1 + 2 * m) (hout : Φ.outDim = q)
    (xt : EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (fourierNetworkRealize B Φ hin hout (Fin.snoc xt.1.ofLp xt.2))

/-- Definitional expansion of `fourierSpaceTimeRealize`. -/
lemma fourierSpaceTimeRealize_def {m d q : ℕ}
    (B : Matrix (Fin m) (Fin (d + 1)) ℝ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = d + 1 + 2 * m) (hout : Φ.outDim = q)
    (xt : EuclideanSpace ℝ (Fin d) × ℝ) :
    fourierSpaceTimeRealize B Φ hin hout xt =
      WithLp.toLp 2 (fourierNetworkRealize B Φ hin hout (Fin.snoc xt.1.ofLp xt.2)) := rfl

/-- Coordinate evaluation of `fourierSpaceTimeRealize`. -/
@[simp, grind =]
lemma fourierSpaceTimeRealize_apply {m d q : ℕ}
    (B : Matrix (Fin m) (Fin (d + 1)) ℝ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = d + 1 + 2 * m) (hout : Φ.outDim = q)
    (xt : EuclideanSpace ℝ (Fin d) × ℝ) (i : Fin q) :
    fourierSpaceTimeRealize B Φ hin hout xt i =
      fourierNetworkRealize B Φ hin hout (Fin.snoc xt.1.ofLp xt.2) i := rfl

private lemma contDiff_snoc_spaceTime {d : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun xt : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (Fin.snoc (α := fun _ ↦ ℝ) xt.1.ofLp xt.2 : Fin (d + 1) → ℝ)) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  induction i using Fin.lastCases with
  | last =>
    have hfn : (fun xt : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (Fin.snoc (α := fun _ ↦ ℝ) xt.1.ofLp xt.2) (Fin.last d)) = Prod.snd := by ext xt; simp
    rw [hfn]; exact contDiff_snd
  | cast j =>
    have hfn : (fun xt : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (Fin.snoc (α := fun _ ↦ ℝ) xt.1.ofLp xt.2) j.castSucc) = fun xt ↦ xt.1.ofLp j := by
      ext xt; simp
    rw [hfn]
    exact (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).comp
      ((PiLp.contDiff_ofLp (p := 2)).comp contDiff_fst)

/-- Smoothness (`C^∞`) of `fourierSpaceTimeRealize`. -/
theorem contDiff_fourierSpaceTimeRealize {m d q : ℕ}
    (B : Matrix (Fin m) (Fin (d + 1)) ℝ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = d + 1 + 2 * m) (hout : Φ.outDim = q) :
    ContDiff ℝ ⊤ (fourierSpaceTimeRealize B Φ hin hout) :=
  (PiLp.contDiff_toLp (p := 2)).comp
    ((contDiff_fourierNetworkRealize B Φ hin hout).comp contDiff_snoc_spaceTime)

/-- Architecture specification for the paper's 4-hidden-layer, width-72 MLP fed by `d_in`
raw coordinates and `32` Fourier frequency pairs (`d_in + 64` inputs, `q` outputs). -/
def IsPaperPinnArch (d_in q : ℕ) (Φ : NeuralNetwork.ANN) : Prop :=
  Φ.dims = [d_in + 64, 72, 72, 72, 72, q]

/-- Definitional characterization of `IsPaperPinnArch`. -/
lemma isPaperPinnArch_def (d_in q : ℕ) (Φ : NeuralNetwork.ANN) :
    IsPaperPinnArch d_in q Φ ↔ Φ.dims = [d_in + 64, 72, 72, 72, 72, q] := Iff.rfl

/-- Characterization of `IsPaperPinnArch`. -/
@[simp, grind =]
lemma isPaperPinnArch_iff (d_in q : ℕ) (Φ : NeuralNetwork.ANN) :
    IsPaperPinnArch d_in q Φ ↔ Φ.dims = [d_in + 64, 72, 72, 72, 72, q] := Iff.rfl

/-- Constructive inhabited 5-layer witness for `IsPaperPinnArch d_in q` with all-ones weights and
biases. -/
def paperPinnWitness (d_in q : ℕ) : NeuralNetwork.ANN where
  inDim := d_in + 64
  outDim := q
  chain :=
    NeuralNetwork.ANNChain.cons (k := 72) ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 1⟩ <|
    NeuralNetwork.ANNChain.cons (k := 72) ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 1⟩ <|
    NeuralNetwork.ANNChain.cons (k := 72) ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 1⟩ <|
    NeuralNetwork.ANNChain.cons (k := 72) ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 1⟩ <|
    NeuralNetwork.ANNChain.single ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 1⟩

/-- `paperPinnWitness d_in q` satisfies `IsPaperPinnArch d_in q`. -/
theorem paperPinnWitness_isPaperPinnArch (d_in q : ℕ) :
    IsPaperPinnArch d_in q (paperPinnWitness d_in q) := by
  rw [isPaperPinnArch_def]; rfl

/-- Every hidden/input layer `k < 4` of `paperPinnWitness d_in q` has nonzero weight matrix and
nonzero bias vector. -/
theorem paperPinnWitness_hidden_nonzero (d_in q : ℕ) {k : ℕ} (hk : k < 4) :
    ((paperPinnWitness d_in q).layerAt k).weight ≠ 0 ∧
      ((paperPinnWitness d_in q).layerAt k).bias ≠ 0 := by
  have hpos : ∀ j ≤ 4, 0 < (paperPinnWitness d_in q).dimAt j := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
      rfl | rfl | rfl | rfl | rfl <;> simp [paperPinnWitness]
  have hk0123 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk0123 with rfl | rfl | rfl | rfl <;>
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hw := congrFun (congrFun h ⟨0, hpos _ (by omega)⟩) ⟨0, hpos _ (by omega)⟩
      simp [paperPinnWitness] at hw
    · have hb := congrFun h ⟨0, hpos _ (by omega)⟩
      simp [paperPinnWitness] at hb

/-- When `0 < q`, the output layer of `paperPinnWitness d_in q` also has nonzero weight matrix and
nonzero bias vector. -/
theorem paperPinnWitness_output_nonzero (d_in : ℕ) {q : ℕ} (hq : 0 < q) :
    ((paperPinnWitness d_in q).layerAt 4).weight ≠ 0 ∧
      ((paperPinnWitness d_in q).layerAt 4).bias ≠ 0 := by
  have h4 : 0 < (paperPinnWitness d_in q).dimAt 4 := by simp [paperPinnWitness]
  have h5 : 0 < (paperPinnWitness d_in q).dimAt (4 + 1) := by simpa [paperPinnWitness] using hq
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hw := congrFun (congrFun h ⟨0, h5⟩) ⟨0, h4⟩; simp [paperPinnWitness] at hw
  · have hb := congrFun h ⟨0, h5⟩; simp [paperPinnWitness] at hb

/-- Existence of an inhabited network realizing `IsPaperPinnArch d_in q`. -/
theorem exists_isPaperPinnArch (d_in q : ℕ) :
    ∃ Φ : NeuralNetwork.ANN, IsPaperPinnArch d_in q Φ :=
  ⟨paperPinnWitness d_in q, paperPinnWitness_isPaperPinnArch d_in q⟩

/-- Existence of a network realizing `IsPaperPinnArch d_in q` with strictly nonzero weight matrices
and bias vectors on all 5 affine layers when `0 < q`. -/
theorem exists_isPaperPinnArch_nonzero (d_in : ℕ) {q : ℕ} (hq : 0 < q) :
    ∃ Φ : NeuralNetwork.ANN, IsPaperPinnArch d_in q Φ ∧
      ∀ k < 5, (Φ.layerAt k).weight ≠ 0 ∧ (Φ.layerAt k).bias ≠ 0 := by
  refine ⟨paperPinnWitness d_in q, paperPinnWitness_isPaperPinnArch d_in q, fun k hk ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk4 | rfl
  · exact paperPinnWitness_hidden_nonzero d_in q hk4
  · exact paperPinnWitness_output_nonzero d_in hq

/-- Input dimension of a network satisfying `IsPaperPinnArch d_in q`. -/
theorem isPaperPinnArch_inDim {d_in q : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsPaperPinnArch d_in q Φ) : Φ.inDim = d_in + 64 := by
  have hdims : Φ.dims = (paperPinnWitness d_in q).dims := (isPaperPinnArch_def _ _ _).mp h
  simpa [paperPinnWitness] using NeuralNetwork.ANN.inDim_eq_of_dims_eq hdims

/-- Output dimension of a network satisfying `IsPaperPinnArch d_in q`. -/
theorem isPaperPinnArch_outDim {d_in q : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsPaperPinnArch d_in q Φ) : Φ.outDim = q := by
  have hdims : Φ.dims = (paperPinnWitness d_in q).dims := (isPaperPinnArch_def _ _ _).mp h
  simpa [paperPinnWitness] using NeuralNetwork.ANN.outDim_eq_of_dims_eq hdims

/-- Total layer depth `5` of a network satisfying `IsPaperPinnArch d_in q`. -/
theorem isPaperPinnArch_length {d_in q : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsPaperPinnArch d_in q Φ) : Φ.length = 5 := by
  have hdims : Φ.dims = (paperPinnWitness d_in q).dims := (isPaperPinnArch_def _ _ _).mp h
  simpa [paperPinnWitness] using NeuralNetwork.ANN.length_eq_of_dims_eq hdims

/-- Hidden-layer count `4` of a network satisfying `IsPaperPinnArch d_in q`. -/
theorem isPaperPinnArch_hiddenLength {d_in q : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsPaperPinnArch d_in q Φ) : Φ.hiddenLength = 4 := by
  rw [NeuralNetwork.ANN.hiddenLength_def, isPaperPinnArch_length h]

/-- Hidden-layer width tuple `[72, 72, 72, 72]` of a network satisfying
`IsPaperPinnArch d_in q`. -/
theorem isPaperPinnArch_hiddenDim {d_in q : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsPaperPinnArch d_in q Φ) : Φ.hiddenDim = [72, 72, 72, 72] := by
  rw [NeuralNetwork.ANN.hiddenDim_def, (isPaperPinnArch_def _ _ _).mp h]; rfl

/-- Strict positivity of all layer dimensions under `IsPaperPinnArch d_in q` whenever `0 < q`. -/
theorem isPaperPinnArch_hasPosDims {d_in q : ℕ} (hq : 0 < q) {Φ : NeuralNetwork.ANN}
    (h : IsPaperPinnArch d_in q Φ) : Φ.HasPosDims := by
  rw [NeuralNetwork.ANN.hasPosDims_def, (isPaperPinnArch_def _ _ _).mp h]
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Exact parameter-count formula for any network satisfying `IsPaperPinnArch d_in q`. -/
theorem paramCount_of_isPaperPinnArch {d_in q : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsPaperPinnArch d_in q Φ) :
    Φ.paramCount = 72 * (64 + d_in + 1) + 3 * (72 * 73) + q * 73 := by
  have hdims : Φ.dims = (paperPinnWitness d_in q).dims := (isPaperPinnArch_def _ _ _).mp h
  rw [NeuralNetwork.ANN.paramCount_eq_of_dims_eq hdims,
    NeuralNetwork.ANN.paramCount_eq_sum_dimAt]
  have hlen : (paperPinnWitness d_in q).length = 5 := rfl
  rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [NeuralNetwork.ANN.dimAt_def]
  change (72 * ((d_in + 64) + 1) + 72 * (72 + 1) + 72 * (72 + 1) + 72 * (72 + 1) +
    q * (72 + 1)) = 72 * (64 + d_in + 1) + 3 * (72 * 73) + q * 73
  ring

/-- Parameter count `20665` for the 1D Burgers network (`d_in = 2`, `q = 1`). -/
theorem paramCount_burgers_eq_20665 {Φ : NeuralNetwork.ANN}
    (h : IsPaperPinnArch 2 1 Φ) : Φ.paramCount = 20665 := by
  rw [paramCount_of_isPaperPinnArch h]

/-- Parameter count `20810` for the 2D nonlinear Schrödinger network (`d_in = 3`, `q = 2`). -/
theorem paramCount_nls_eq_20810 {Φ : NeuralNetwork.ANN}
    (h : IsPaperPinnArch 3 2 Φ) : Φ.paramCount = 20810 := by
  rw [paramCount_of_isPaperPinnArch h]

/-- Parameter count `21028` for the 3D incompressible Navier–Stokes network
(`d_in = 4`, `q = 4`). -/
theorem paramCount_ns_eq_21028 {Φ : NeuralNetwork.ANN}
    (h : IsPaperPinnArch 4 4 Φ) : Φ.paramCount = 21028 := by
  rw [paramCount_of_isPaperPinnArch h]

end FourierNetwork

/-! ### Pointwise Residual and Cellwise Indicator -/

section ResidualIndicator

section PointwiseResidual

variable {d q : ℕ}

/-- Pointwise PINN residual `r(x, t) = Nop u (x, t) - f (x, t)`. -/
def pointwiseResidual
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (xt : EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin q) := Nop u xt - f xt

/-- Definitional expansion of `pointwiseResidual`. -/
lemma pointwiseResidual_def
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (xt : EuclideanSpace ℝ (Fin d) × ℝ) :
    pointwiseResidual Nop f u xt = Nop u xt - f xt := rfl

/-- Evaluation of `pointwiseResidual`. -/
@[simp, grind =]
lemma pointwiseResidual_apply
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (xt : EuclideanSpace ℝ (Fin d) × ℝ) :
    pointwiseResidual Nop f u xt = Nop u xt - f xt := rfl

/-- Bridge identifying `pointwiseResidual` with `NeuralNetwork.physicsResidual`. -/
theorem pointwiseResidual_eq_physicsResidual
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (xt : EuclideanSpace ℝ (Fin d) × ℝ) :
    pointwiseResidual Nop f u xt = NeuralNetwork.physicsResidual Nop f u xt := by
  rw [pointwiseResidual_def, NeuralNetwork.physicsResidual_def]

/-- Euclidean magnitude `‖r(x, t)‖₂` of the pointwise PINN residual. -/
noncomputable def residualMagnitude
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (xt : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ := ‖pointwiseResidual Nop f u xt‖

/-- Definitional expansion of `residualMagnitude`. -/
lemma residualMagnitude_def
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (xt : EuclideanSpace ℝ (Fin d) × ℝ) :
    residualMagnitude Nop f u xt = ‖pointwiseResidual Nop f u xt‖ := rfl

/-- Evaluation of `residualMagnitude`. -/
@[simp, grind =]
lemma residualMagnitude_apply
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (xt : EuclideanSpace ℝ (Fin d) × ℝ) :
    residualMagnitude Nop f u xt = ‖pointwiseResidual Nop f u xt‖ := rfl

/-- Nonnegativity of `residualMagnitude`. -/
theorem residualMagnitude_nonneg
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (xt : EuclideanSpace ℝ (Fin d) × ℝ) :
    0 ≤ residualMagnitude Nop f u xt := norm_nonneg _

/-- Pointwise vanishing of `residualMagnitude` is equivalent to `Nop u xt = f xt`. -/
theorem residualMagnitude_eq_zero_iff
    (Nop : (EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) →
      EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (xt : EuclideanSpace ℝ (Fin d) × ℝ) :
    residualMagnitude Nop f u xt = 0 ↔ Nop u xt = f xt := by
  rw [residualMagnitude_def, pointwiseResidual_def, norm_eq_zero, sub_eq_zero]

end PointwiseResidual

section CellIndicator

variable {d q : ℕ} {ι : Type*} [Fintype ι]

/-- Squared cellwise PINN residual indicator `η_K^2 = |K| ∑_{m} ω_m ‖r(pts m)‖₂^2`. -/
noncomputable def cellIndicatorSq
    (K : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (pts : ι → EuclideanSpace ℝ (Fin d) × ℝ) (ω : ι → ℝ)
    (r : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) : ℝ :=
  MeasureTheory.volume.real (K : Set (EuclideanSpace ℝ (Fin d))) *
    ∑ m : ι, ω m * ‖r (pts m)‖ ^ 2

/-- Definitional expansion of `cellIndicatorSq`. -/
lemma cellIndicatorSq_def
    (K : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (pts : ι → EuclideanSpace ℝ (Fin d) × ℝ) (ω : ι → ℝ)
    (r : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    cellIndicatorSq K pts ω r =
      MeasureTheory.volume.real (K : Set (EuclideanSpace ℝ (Fin d))) *
        ∑ m : ι, ω m * ‖r (pts m)‖ ^ 2 := rfl

/-- Cellwise PINN residual indicator `η_K = √(η_K^2)`. -/
noncomputable def cellIndicator
    (K : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (pts : ι → EuclideanSpace ℝ (Fin d) × ℝ) (ω : ι → ℝ)
    (r : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) : ℝ :=
  Real.sqrt (cellIndicatorSq K pts ω r)

/-- Definitional expansion of `cellIndicator`. -/
lemma cellIndicator_def
    (K : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (pts : ι → EuclideanSpace ℝ (Fin d) × ℝ) (ω : ι → ℝ)
    (r : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    cellIndicator K pts ω r = Real.sqrt (cellIndicatorSq K pts ω r) := rfl

/-- Nonnegativity of `cellIndicatorSq` whenever quadrature weights are nonnegative. -/
theorem cellIndicatorSq_nonneg (K : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (pts : ι → EuclideanSpace ℝ (Fin d) × ℝ) {ω : ι → ℝ} (hω : ∀ m, 0 ≤ ω m)
    (r : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    0 ≤ cellIndicatorSq K pts ω r :=
  mul_nonneg MeasureTheory.measureReal_nonneg
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hω m) (sq_nonneg _))

/-- Nonnegativity of `cellIndicator`. -/
theorem cellIndicator_nonneg (K : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (pts : ι → EuclideanSpace ℝ (Fin d) × ℝ) (ω : ι → ℝ)
    (r : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    0 ≤ cellIndicator K pts ω r := Real.sqrt_nonneg _

/-- Squaring `cellIndicator` recovers `cellIndicatorSq` when quadrature weights are
nonnegative. -/
theorem cellIndicator_sq (K : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (pts : ι → EuclideanSpace ℝ (Fin d) × ℝ) {ω : ι → ℝ} (hω : ∀ m, 0 ≤ ω m)
    (r : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    cellIndicator K pts ω r ^ 2 = cellIndicatorSq K pts ω r :=
  Real.sq_sqrt (cellIndicatorSq_nonneg K pts hω r)

/-- Vanishing of the residual at all probe points forces `cellIndicatorSq` to vanish. -/
theorem cellIndicatorSq_eq_zero_of_residual_zero
    (K : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (pts : ι → EuclideanSpace ℝ (Fin d) × ℝ) (ω : ι → ℝ)
    {r : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)}
    (hr : ∀ m, r (pts m) = 0) : cellIndicatorSq K pts ω r = 0 := by
  rw [cellIndicatorSq_def]
  have hzero : ∀ m, ω m * ‖r (pts m)‖ ^ 2 = 0 := fun m ↦ by simp [hr m]
  simp [hzero]

/-- A nonempty bounded open cell in `EuclideanSpace ℝ (Fin d)` has strictly positive finite real
Lebesgue measure `volume.real K > 0`. -/
theorem volume_real_opens_pos {K : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hKne : (K : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d)))) :
    0 < MeasureTheory.volume.real (K : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [MeasureTheory.measureReal_def]
  exact ENNReal.toReal_pos (K.isOpen.measure_pos MeasureTheory.volume hKne).ne'
    hKbdd.measure_lt_top.ne

/-- Exact-zero characterization of `cellIndicatorSq` on a nonempty bounded open cell with
strictly positive weights. -/
theorem cellIndicatorSq_eq_zero_iff
    {K : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hKne : (K : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hKbdd : Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin d))))
    (pts : ι → EuclideanSpace ℝ (Fin d) × ℝ) {ω : ι → ℝ} (hω : ∀ m, 0 < ω m)
    (r : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    cellIndicatorSq K pts ω r = 0 ↔ ∀ m, r (pts m) = 0 := by
  have hvol : MeasureTheory.volume.real (K : Set (EuclideanSpace ℝ (Fin d))) ≠ 0 :=
    (volume_real_opens_pos hKne hKbdd).ne'
  rw [cellIndicatorSq_def, mul_eq_zero, or_iff_right hvol,
    Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ mul_nonneg (hω m).le (sq_nonneg _)]
  constructor
  · intro h m
    have hm := h m (Finset.mem_univ m)
    rw [mul_eq_zero, or_iff_right (hω m).ne', sq_eq_zero_iff, norm_eq_zero] at hm
    exact hm
  · intro h m _; simp [h m]

/-- Lower bound on `cellIndicatorSq` in terms of the minimum squared residual over the cell's
probe points when weights are nonnegative and sum to `1`. -/
theorem cellIndicatorSq_lower_le [Nonempty ι]
    (K : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (pts : ι → EuclideanSpace ℝ (Fin d) × ℝ) {ω : ι → ℝ}
    (hω_nonneg : ∀ m, 0 ≤ ω m) (hω_sum : ∑ m : ι, ω m = 1)
    (r : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    MeasureTheory.volume.real (K : Set (EuclideanSpace ℝ (Fin d))) *
        Finset.univ.inf' Finset.univ_nonempty (fun m ↦ ‖r (pts m)‖ ^ 2) ≤
      cellIndicatorSq K pts ω r := by
  rw [cellIndicatorSq_def]
  refine mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg
  calc
    Finset.univ.inf' Finset.univ_nonempty (fun m ↦ ‖r (pts m)‖ ^ 2)
        = (∑ m : ι, ω m) *
          Finset.univ.inf' Finset.univ_nonempty (fun m ↦ ‖r (pts m)‖ ^ 2) := by rw [hω_sum, one_mul]
    _ = ∑ m : ι, ω m * Finset.univ.inf' Finset.univ_nonempty (fun m ↦ ‖r (pts m)‖ ^ 2) := by
          rw [Finset.sum_mul]
    _ ≤ ∑ m : ι, ω m * ‖r (pts m)‖ ^ 2 := by
          refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (hω_nonneg m)
          exact Finset.inf'_le (fun k ↦ ‖r (pts k)‖ ^ 2) (Finset.mem_univ m)

/-- Upper bound on `cellIndicatorSq` in terms of the maximum squared residual over the cell's
probe points when weights are nonnegative and sum to `1`. -/
theorem cellIndicatorSq_le_upper [Nonempty ι]
    (K : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (pts : ι → EuclideanSpace ℝ (Fin d) × ℝ) {ω : ι → ℝ}
    (hω_nonneg : ∀ m, 0 ≤ ω m) (hω_sum : ∑ m : ι, ω m = 1)
    (r : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q)) :
    cellIndicatorSq K pts ω r ≤
      MeasureTheory.volume.real (K : Set (EuclideanSpace ℝ (Fin d))) *
        Finset.univ.sup' Finset.univ_nonempty (fun m ↦ ‖r (pts m)‖ ^ 2) := by
  rw [cellIndicatorSq_def]
  refine mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg
  calc
    ∑ m : ι, ω m * ‖r (pts m)‖ ^ 2
        ≤ ∑ m : ι, ω m * Finset.univ.sup' Finset.univ_nonempty (fun m ↦ ‖r (pts m)‖ ^ 2) := by
          refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (hω_nonneg m)
          exact Finset.le_sup' (fun k ↦ ‖r (pts k)‖ ^ 2) (Finset.mem_univ m)
    _ = (∑ m : ι, ω m) *
          Finset.univ.sup' Finset.univ_nonempty (fun m ↦ ‖r (pts m)‖ ^ 2) := by rw [Finset.sum_mul]
    _ = Finset.univ.sup' Finset.univ_nonempty (fun m ↦ ‖r (pts m)‖ ^ 2) := by rw [hω_sum, one_mul]

/-- Volume scaling of `cellIndicatorSq`: when a child cell `K'` has volume `|K| / 2^d` (as in
bisection, quadtree, or octree refinement), `cellIndicatorSq` scales by `2^(-d)` for matched
weighted residuals. -/
theorem cellIndicatorSq_scale_volume
    (K K' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (pts : ι → EuclideanSpace ℝ (Fin d) × ℝ) (ω : ι → ℝ)
    (r : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin q))
    (hvol : MeasureTheory.volume.real (K' : Set (EuclideanSpace ℝ (Fin d))) =
      MeasureTheory.volume.real (K : Set (EuclideanSpace ℝ (Fin d))) / (2 : ℝ) ^ d) :
    cellIndicatorSq K' pts ω r = cellIndicatorSq K pts ω r / (2 : ℝ) ^ d := by
  rw [cellIndicatorSq_def, cellIndicatorSq_def, hvol, div_mul_eq_mul_div]

end CellIndicator

end ResidualIndicator

/-! ### Joint Non-Vacuity Witness -/

section NonVacuityWitness

private def witnessDomainSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | ∀ i : Fin 1, 0 < x i ∧ x i < 1}

private lemma isOpen_witnessDomainSet : IsOpen witnessDomainSet := by
  have hset : witnessDomainSet = {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1} := by
    ext x; simp [witnessDomainSet, Fin.forall_fin_one]
  rw [hset]
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
    (continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 _)
  exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)

private def witnessCell : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨witnessDomainSet, isOpen_witnessDomainSet⟩

private lemma witnessDomainSet_nonempty : witnessDomainSet.Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)), fun _ ↦ by norm_num⟩

private lemma witnessDomainSet_isBounded : Bornology.IsBounded witnessDomainSet := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ ?_⟩
  have hx0 := hx 0
  rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_of_pos hx0.1]
  exact hx0.2.le

private lemma witnessBoundaryPt_mem_frontier :
    WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ frontier witnessDomainSet := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ))
  have hx₀_not : x₀ ∉ witnessDomainSet := fun h ↦ by have h0 := h 0; simp [x₀] at h0
  have hx₀_clos : x₀ ∈ closure witnessDomainSet := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ δ), fun _ ↦ ⟨hδ_pos, hδ_lt⟩, ?_⟩
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    have hsub : (x₀ - WithLp.toLp 2 (fun _ : Fin 1 ↦ δ)) 0 = -δ := by simp [x₀]
    rw [hsub, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos, sq, Real.sqrt_mul_self hδ_pos.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  exact ⟨hx₀_clos, fun h ↦ hx₀_not (interior_subset h)⟩

private def witnessFreqMatrix : Matrix (Fin 32) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1

private def witnessInputLayer : NeuralNetwork.AffineLayer 66 72 where
  weight := Matrix.of fun i j ↦ if (i : ℕ) < 2 ∧ (j : ℕ) = 1 then 1 else 0
  bias := fun _ ↦ 0

private def witnessHiddenLayer (b0 : ℝ) : NeuralNetwork.AffineLayer 72 72 where
  weight := Matrix.of fun i j ↦ if (i : ℕ) < 2 ∧ (i : ℕ) = (j : ℕ) then 1 else 0
  bias := fun i ↦ if (i : ℕ) = 0 then b0 else 0

private def witnessOutputLayer : NeuralNetwork.AffineLayer 72 1 where
  weight := Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 1 else if (j : ℕ) = 1 then -1 else 0
  bias := fun _ ↦ 0

private def witnessPhi (b0 : ℝ) : NeuralNetwork.ANN where
  inDim := 66
  outDim := 1
  chain :=
    NeuralNetwork.ANNChain.cons witnessInputLayer <|
    NeuralNetwork.ANNChain.cons (witnessHiddenLayer 0) <|
    NeuralNetwork.ANNChain.cons (witnessHiddenLayer 0) <|
    NeuralNetwork.ANNChain.cons (witnessHiddenLayer b0) <|
    NeuralNetwork.ANNChain.single witnessOutputLayer

private lemma witnessPhi_inDim (b0 : ℝ) : (witnessPhi b0).inDim = 1 + 1 + 2 * 32 := rfl
private lemma witnessPhi_outDim (b0 : ℝ) : (witnessPhi b0).outDim = 1 := rfl
private lemma witnessPhi_isPaperPinnArch (b0 : ℝ) : IsPaperPinnArch 2 1 (witnessPhi b0) := by
  rw [isPaperPinnArch_def]; rfl

private lemma witnessInputLayer_eval (v : Fin 66 → ℝ) (i : Fin 72) :
    witnessInputLayer.eval v i = if (i : ℕ) < 2 then v 1 else 0 := by
  rw [NeuralNetwork.AffineLayer.eval_apply]
  change (∑ j : Fin 66,
    (if (i : ℕ) < 2 ∧ (j : ℕ) = 1 then (1 : ℝ) else 0) * v j) + 0 = _
  rw [add_zero]
  by_cases hi : (i : ℕ) < 2
  · simp only [hi, true_and, ite_true]
    rw [Finset.sum_eq_single (1 : Fin 66)]
    · simp
    · intro j _ hj; have hj1 : (j : ℕ) ≠ 1 := fun h ↦ hj (Fin.ext h); simp [hj1]
    · intro hmem; exact absurd (Finset.mem_univ (1 : Fin 66)) hmem
  · simp [hi]

private lemma witnessHiddenLayer_eval (b0 : ℝ) (v : Fin 72 → ℝ) (i : Fin 72) :
    (witnessHiddenLayer b0).eval v i =
      if (i : ℕ) < 2 then v i + (if (i : ℕ) = 0 then b0 else 0) else 0 := by
  rw [NeuralNetwork.AffineLayer.eval_apply]
  change (∑ j : Fin 72,
    (if (i : ℕ) < 2 ∧ (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) * v j) +
      (if (i : ℕ) = 0 then b0 else 0) = _
  by_cases hi : (i : ℕ) < 2
  · simp only [hi, true_and, ite_true]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; have hij : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hij]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  · have hi0 : (i : ℕ) ≠ 0 := by omega
    simp [hi, hi0]

private lemma witnessOutputLayer_eval (v : Fin 72 → ℝ) :
    witnessOutputLayer.eval v 0 = v 0 - v 1 := by
  rw [NeuralNetwork.AffineLayer.eval_apply]
  change (∑ j : Fin 72,
    (if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) = 1 then -1 else 0) * v j) + 0 = _
  rw [add_zero, Finset.sum_eq_add (0 : Fin 72) (1 : Fin 72) (by decide)]
  · simp; ring
  · intro j _ ⟨hj0, hj1⟩
    have h0 : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    have h1 : (j : ℕ) ≠ 1 := fun h ↦ hj1 (Fin.ext h)
    simp [h0, h1]
  · intro h0; exact absurd (Finset.mem_univ (0 : Fin 72)) h0
  · intro h1; exact absurd (Finset.mem_univ (1 : Fin 72)) h1

private noncomputable def witnessChainFn (t : ℝ) : ℝ :=
  Real.tanh (Real.tanh (Real.tanh t))

private lemma witnessPhi_realize_eval (b0 : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    fourierSpaceTimeRealize witnessFreqMatrix (witnessPhi b0)
      (witnessPhi_inDim b0) (witnessPhi_outDim b0) (x, t) 0 =
      Real.tanh (witnessChainFn t + b0) - Real.tanh (witnessChainFn t) := by
  have h1 : fourierFeatureMap witnessFreqMatrix (Fin.snoc x.ofLp t) (1 : Fin 66) = t := by
    have hidx : (1 : Fin 66) = ⟨((1 : Fin 2) : ℕ), by omega⟩ := rfl
    rw [hidx, fourierFeatureMap_apply_coord]
    have hlast : (1 : Fin 2) = Fin.last 1 := rfl
    rw [hlast, Fin.snoc_last]
  rw [fourierSpaceTimeRealize_apply, fourierNetworkRealize_apply, NeuralNetwork.ANN.realizeAt_apply]
  change ((witnessPhi b0).chain.realize Real.tanh
    (NeuralNetwork.castVec (witnessPhi_inDim b0)
      (fourierFeatureMap witnessFreqMatrix (Fin.snoc x.ofLp t)))) (0 : Fin 1) = _
  have hcast : NeuralNetwork.castVec (witnessPhi_inDim b0)
      (fourierFeatureMap witnessFreqMatrix (Fin.snoc x.ofLp t)) =
      fourierFeatureMap witnessFreqMatrix (Fin.snoc x.ofLp t) := rfl
  rw [hcast]
  simp only [witnessPhi, NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    witnessOutputLayer_eval, NeuralNetwork.multidimAct_apply, witnessHiddenLayer_eval,
    witnessInputLayer_eval, h1]
  simp [witnessChainFn]

private lemma hasDerivAt_tanh (z : ℝ) : HasDerivAt Real.tanh (1 / (Real.cosh z) ^ 2) z := by
  have hfn : Real.tanh = fun y : ℝ ↦ Real.sinh y / Real.cosh y :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfn]
  have hdiv := (Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) (Real.cosh_pos z).ne'
  have hnum : Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z = 1 := by
    have := Real.cosh_sq_sub_sinh_sq z; nlinarith
  rw [hnum] at hdiv; exact hdiv

private lemma hasDerivAt_witnessChainFn (t : ℝ) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt witnessChainFn d t := by
  have h1 := hasDerivAt_tanh t
  have h2 := (hasDerivAt_tanh (Real.tanh t)).comp t h1
  have h3 := (hasDerivAt_tanh (Real.tanh (Real.tanh t))).comp t h2
  change HasDerivAt witnessChainFn _ t at h3
  refine ⟨_, ?_, h3⟩; positivity

private lemma real_tanh_pos_of_pos {z : ℝ} (hz : 0 < z) : 0 < Real.tanh z := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hz) (Real.cosh_pos z)

private lemma witnessTimeDeriv (Nop : (EuclideanSpace ℝ (Fin 1) × ℝ → EuclideanSpace ℝ (Fin 1)) →
    EuclideanSpace ℝ (Fin 1) × ℝ → EuclideanSpace ℝ (Fin 1))
    (hNop : Nop = fun u xt ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ deriv (fun s ↦ u (xt.1, s) 0) xt.2) :
    (∀ x t, Nop (fourierSpaceTimeRealize witnessFreqMatrix (witnessPhi 0)
      (witnessPhi_inDim 0) (witnessPhi_outDim 0)) (x, t) = 0) ∧
      (∀ x, Nop (fourierSpaceTimeRealize witnessFreqMatrix (witnessPhi 1)
        (witnessPhi_inDim 1) (witnessPhi_outDim 1)) (x, 1) ≠ 0) := by
  subst hNop
  refine ⟨fun x t ↦ ?_, fun x hzero ↦ ?_⟩
  · ext i
    have hfun : (fun s ↦ fourierSpaceTimeRealize witnessFreqMatrix (witnessPhi 0)
        (witnessPhi_inDim 0) (witnessPhi_outDim 0) (x, s) 0) = fun _ ↦ 0 := by
      ext s; rw [witnessPhi_realize_eval]; simp
    rw [PiLp.zero_apply]; change deriv _ t = 0; rw [hfun]; simp
  · obtain ⟨d, hd_pos, hd⟩ := hasDerivAt_witnessChainFn 1
    have hg1 : HasDerivAt (fun s ↦ Real.tanh (witnessChainFn s + 1))
        ((1 / Real.cosh (witnessChainFn 1 + 1) ^ 2) * d) 1 :=
      HasDerivAt.comp (h := fun s ↦ witnessChainFn s + 1) 1
        (hasDerivAt_tanh (witnessChainFn 1 + 1)) (hd.add_const 1)
    have hg2 : HasDerivAt (fun s ↦ Real.tanh (witnessChainFn s))
        ((1 / Real.cosh (witnessChainFn 1) ^ 2) * d) 1 :=
      HasDerivAt.comp (h := witnessChainFn) 1 (hasDerivAt_tanh (witnessChainFn 1)) hd
    have hg := hg1.sub hg2
    have hfun : (fun s ↦ fourierSpaceTimeRealize witnessFreqMatrix (witnessPhi 1)
        (witnessPhi_inDim 1) (witnessPhi_outDim 1) (x, s) 0) =
        fun s ↦ Real.tanh (witnessChainFn s + 1) - Real.tanh (witnessChainFn s) := by
      ext s; exact witnessPhi_realize_eval 1 x s
    have hderiv_val : deriv (fun s ↦ fourierSpaceTimeRealize witnessFreqMatrix (witnessPhi 1)
        (witnessPhi_inDim 1) (witnessPhi_outDim 1) (x, s) 0) 1 =
        (1 / Real.cosh (witnessChainFn 1 + 1) ^ 2) * d -
          (1 / Real.cosh (witnessChainFn 1) ^ 2) * d := by
      rw [hfun]; exact hg.deriv
    have h0_val := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero
    simp only [PiLp.zero_apply] at h0_val
    change deriv _ 1 = 0 at h0_val
    rw [hderiv_val] at h0_val
    have hpos_chain : 0 < witnessChainFn 1 :=
      real_tanh_pos_of_pos (real_tanh_pos_of_pos (real_tanh_pos_of_pos (by norm_num)))
    have hcosh_lt : Real.cosh (witnessChainFn 1) < Real.cosh (witnessChainFn 1 + 1) :=
      Real.cosh_strictMonoOn (Set.mem_Ici.mpr hpos_chain.le)
        (Set.mem_Ici.mpr (by linarith)) (by linarith)
    have hsq_lt : Real.cosh (witnessChainFn 1) ^ 2 < Real.cosh (witnessChainFn 1 + 1) ^ 2 :=
      pow_lt_pow_left₀ hcosh_lt (Real.cosh_pos _).le (by norm_num)
    have hinv_lt : 1 / Real.cosh (witnessChainFn 1 + 1) ^ 2 <
        1 / Real.cosh (witnessChainFn 1) ^ 2 :=
      one_div_lt_one_div_of_lt (sq_pos_of_pos (Real.cosh_pos _)) hsq_lt
    nlinarith

/-- Joint non-vacuity witness on `Ω = (0, 1) ⊂ ℝ¹`, `T = 1`, for `∂_t u = 0` with `1 ≤ d ≤ 3`,
constructing actual `IsPaperPinnArch 2 1` smooth Fourier-MLP realizations where the exact-zero
network has zero composite loss, global optimality, and zero cell indicator, whereas a single
hidden-bias shift yields strictly positive loss and strictly positive cell indicator. -/
theorem exists_paperPinn_joint_witness :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (K : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))
      (Nop : (EuclideanSpace ℝ (Fin 1) × ℝ → EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1) × ℝ → EuclideanSpace ℝ (Fin 1))
      (Bop : (EuclideanSpace ℝ (Fin 1) × ℝ → EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1) × ℝ → EuclideanSpace ℝ (Fin 1))
      (pts_r : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ)
      (pts_b : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ)
      (pts_i : Fin 1 → EuclideanSpace ℝ (Fin 1))
      (ω : Fin 1 → ℝ) (B : Matrix (Fin 32) (Fin 2) ℝ)
      (Φ_exact Φ_bad : NeuralNetwork.ANN)
      (hin_exact : Φ_exact.inDim = 1 + 1 + 2 * 32) (hout_exact : Φ_exact.outDim = 1)
      (hin_bad : Φ_bad.inDim = 1 + 1 + 2 * 32) (hout_bad : Φ_bad.outDim = 1),
      IsPdeDomain 1 Ω 1 ∧
      (K : Set (EuclideanSpace ℝ (Fin 1))).Nonempty ∧
      Bornology.IsBounded (K : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (∀ m, 0 < ω m) ∧ (∑ m : Fin 1, ω m = 1) ∧
      IsPaperPinnArch 2 1 Φ_exact ∧ IsPaperPinnArch 2 1 Φ_bad ∧
      ContDiff ℝ ⊤ (fourierSpaceTimeRealize B Φ_exact hin_exact hout_exact) ∧
      ContDiff ℝ ⊤ (fourierSpaceTimeRealize B Φ_bad hin_bad hout_bad) ∧
      IsGeneralPdeSolution Ω 1 Nop Bop 0 0 0
        (fourierSpaceTimeRealize B Φ_exact hin_exact hout_exact) ∧
      pinnAmrLoss paperLambdaR paperLambdaB paperLambdaI Nop 0 Bop 0 0 pts_r pts_b pts_i
        (fourierSpaceTimeRealize B Φ_exact hin_exact hout_exact) = 0 ∧
      IsMinOn (pinnAmrLoss paperLambdaR paperLambdaB paperLambdaI Nop 0 Bop 0 0 pts_r pts_b pts_i)
        Set.univ (fourierSpaceTimeRealize B Φ_exact hin_exact hout_exact) ∧
      cellIndicator K pts_r ω
        (pointwiseResidual Nop 0 (fourierSpaceTimeRealize B Φ_exact hin_exact hout_exact)) = 0 ∧
      0 < pinnAmrLoss paperLambdaR paperLambdaB paperLambdaI Nop 0 Bop 0 0 pts_r pts_b pts_i
        (fourierSpaceTimeRealize B Φ_bad hin_bad hout_bad) ∧
      0 < cellIndicator K pts_r ω
        (pointwiseResidual Nop 0 (fourierSpaceTimeRealize B Φ_bad hin_bad hout_bad)) := by
  let Nop : (EuclideanSpace ℝ (Fin 1) × ℝ → EuclideanSpace ℝ (Fin 1)) →
      EuclideanSpace ℝ (Fin 1) × ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun u xt ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ deriv (fun s ↦ u (xt.1, s) 0) xt.2
  let pts_r : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ :=
    fun _ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)), (1 : ℝ))
  let pts_b : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ :=
    fun _ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)), (1 : ℝ))
  let pts_i : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
  let ω : Fin 1 → ℝ := fun _ ↦ 1
  let u_ex := fourierSpaceTimeRealize witnessFreqMatrix (witnessPhi 0)
    (witnessPhi_inDim 0) (witnessPhi_outDim 0)
  let u_bad := fourierSpaceTimeRealize witnessFreqMatrix (witnessPhi 1)
    (witnessPhi_inDim 1) (witnessPhi_outDim 1)
  refine ⟨witnessDomainSet, witnessCell, Nop, id, pts_r, pts_b, pts_i, ω,
    witnessFreqMatrix, witnessPhi 0, witnessPhi 1,
    witnessPhi_inDim 0, witnessPhi_outDim 0, witnessPhi_inDim 1, witnessPhi_outDim 1, ?_⟩
  have hdom : IsPdeDomain 1 witnessDomainSet 1 :=
    ⟨le_rfl, by norm_num, witnessDomainSet_isBounded, by norm_num⟩
  have hKne : (witnessCell : Set (EuclideanSpace ℝ (Fin 1))).Nonempty := witnessDomainSet_nonempty
  have hKbdd : Bornology.IsBounded (witnessCell : Set (EuclideanSpace ℝ (Fin 1))) :=
    witnessDomainSet_isBounded
  have hvol : 0 < MeasureTheory.volume.real (witnessCell : Set (EuclideanSpace ℝ (Fin 1))) :=
    volume_real_opens_pos hKne hKbdd
  obtain ⟨ht_exact, ht_bad⟩ := witnessTimeDeriv Nop rfl
  have hexact_zero : ∀ xt, u_ex xt = 0 := by
    intro xt; ext i; fin_cases i
    change fourierSpaceTimeRealize witnessFreqMatrix (witnessPhi 0)
      (witnessPhi_inDim 0) (witnessPhi_outDim 0) (xt.1, xt.2) 0 = 0
    rw [witnessPhi_realize_eval]; simp
  have hsol : IsGeneralPdeSolution witnessDomainSet 1 Nop id 0 0 0 u_ex :=
    ⟨fun x _ t _ ↦ ht_exact x t, fun x _ t _ ↦ hexact_zero (x, t), fun x _ ↦ hexact_zero (x, 0)⟩
  have hpts_r_mem : ∀ j, (pts_r j).1 ∈ witnessDomainSet ∧ (pts_r j).2 ∈ Set.Ioc 0 1 :=
    fun _ ↦ ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, by norm_num, le_rfl⟩
  have hpts_b_mem :
      ∀ j, (pts_b j).1 ∈ frontier witnessDomainSet ∧ (pts_b j).2 ∈ Set.Ioc 0 1 :=
    fun _ ↦ ⟨witnessBoundaryPt_mem_frontier, by norm_num, le_rfl⟩
  have hpts_i_mem : ∀ j, pts_i j ∈ witnessDomainSet := fun _ _ ↦ by norm_num
  have hloss_exact : pinnAmrLoss paperLambdaR paperLambdaB paperLambdaI Nop 0 id 0 0
      pts_r pts_b pts_i u_ex = 0 :=
    pinnAmrLoss_eq_zero_of_isGeneralPdeSolution _ _ _ _ _ _ _ _ _ _ _
      hpts_r_mem hpts_b_mem hpts_i_mem hsol
  have hmin_exact : IsMinOn (pinnAmrLoss paperLambdaR paperLambdaB paperLambdaI Nop 0 id 0 0
      pts_r pts_b pts_i) Set.univ u_ex :=
    isMinOn_pinnAmrLoss_of_isGeneralPdeSolution (by norm_num [paperLambdaR])
      (by norm_num [paperLambdaB]) (by norm_num [paperLambdaI]) _ _ _ _ _ _ _ _
      hpts_r_mem hpts_b_mem hpts_i_mem hsol
  have hind_exact : cellIndicator witnessCell pts_r ω (pointwiseResidual Nop 0 u_ex) = 0 := by
    rw [cellIndicator_def, cellIndicatorSq_eq_zero_of_residual_zero]
    · simp
    · intro j; rw [pointwiseResidual_apply, ht_exact]; simp
  have hbad_res : Nop u_bad (pts_r 0) ≠ 0 := ht_bad (pts_r 0).1
  have hbad_norm_pos : 0 < ‖pointwiseResidual Nop 0 u_bad (pts_r 0)‖ := by
    rw [pointwiseResidual_apply, Pi.zero_apply, sub_zero]; exact norm_pos_iff.mpr hbad_res
  have hind_sq_pos : 0 < cellIndicatorSq witnessCell pts_r ω (pointwiseResidual Nop 0 u_bad) := by
    rw [cellIndicatorSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hω0 : ω 0 = 1 := rfl
    rw [hω0, one_mul]; exact mul_pos hvol (sq_pos_of_pos hbad_norm_pos)
  have hind_pos : 0 < cellIndicator witnessCell pts_r ω (pointwiseResidual Nop 0 u_bad) := by
    rw [cellIndicator_def]; exact Real.sqrt_pos.mpr hind_sq_pos
  have hres_loss_pos : 0 < pinnResidualLoss Nop 0 pts_r u_bad := by
    rw [pinnResidualLoss_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Fintype.card_fin]
    have hnorm := hbad_norm_pos
    rw [pointwiseResidual_apply, Pi.zero_apply, sub_zero] at hnorm
    simp only [Nat.cast_one, div_one, Pi.zero_apply, sub_zero]
    exact sq_pos_of_pos hnorm
  have hloss_bad : 0 < pinnAmrLoss paperLambdaR paperLambdaB paperLambdaI Nop 0 id 0 0
      pts_r pts_b pts_i u_bad := by
    rw [pinnAmrLoss_def]
    have h1 : 0 < paperLambdaR * pinnResidualLoss Nop 0 pts_r u_bad :=
      mul_pos (by norm_num [paperLambdaR]) hres_loss_pos
    have h2 : 0 ≤ paperLambdaB * pinnBoundaryLoss id 0 pts_b u_bad :=
      mul_nonneg (by norm_num [paperLambdaB]) (pinnBoundaryLoss_nonneg _ _ _ _)
    have h3 : 0 ≤ paperLambdaI * pinnInitialLoss 0 pts_i u_bad :=
      mul_nonneg (by norm_num [paperLambdaI]) (pinnInitialLoss_nonneg _ _ _)
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h1 h2) h3
  exact ⟨hdom, hKne, hKbdd, fun _ ↦ by norm_num [ω], by simp [ω],
    witnessPhi_isPaperPinnArch 0, witnessPhi_isPaperPinnArch 1,
    contDiff_fourierSpaceTimeRealize _ _ _ _, contDiff_fourierSpaceTimeRealize _ _ _ _,
    hsol, hloss_exact, hmin_exact, hind_exact, hloss_bad, hind_pos⟩

end NonVacuityWitness

end Papers.arxiv_2606_02475
