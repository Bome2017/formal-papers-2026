module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mimoun Hamdi, Mohamed Karim Hamdani, Kamel
   Abboudi, "A Novel Hyperchaotic System Derived from Asymmetric Bidirectional Coupling of Two
   Lorenz Oscillators: Synchronization Analysis and Cryptographic Applications",
   arXiv:2609.23276, https://arxiv.org/abs/2609.23276. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23276/README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
# Coupled 6D Lorenz System: Vector Field, Dissipativity, Equilibria, and Jacobians

Formalization under standard Lean axioms of the coupled six-dimensional Lorenz system and the
dynamical analysis in Section 2 (Sections 2.1 and 2.2) of Hamdi, Hamdani, and Abboudi
(`arXiv:2609.23276`).

## Main declarations

- **Vector field and special cases**: `lorenzField`, `coupledLorenzField`, `classicalSigma`,
  `classicalRho`, `classicalBeta`, `contDiff_coupledLorenzField`,
  `differentiable_coupledLorenzField`, `firstOsc`, `secondOsc`, `swapState`, `syncManifold`,
  `coupledLorenzField_decoupled`, `coupledLorenzField_swapState`,
  `coupledLorenzField_swapState_symm`, `coupledLorenzField_eq_of_mem_syncManifold`,
  `coupledLorenzField_mem_syncManifold_of_mem`.
- **Dissipativity, counterexample, and repaired global trapping**: `coupledLorenzJacobian`,
  `hasFDerivAt_coupledLorenzField`, `coordJacobianMatrix_coupledLorenzField`,
  `divergence_coupledLorenzField`, `divergence_coupledLorenzField_classical_lt_zero_iff`,
  `exists_unbounded_solution_of_neg_divergence_classical`, `lorenzLyapunov`,
  `coupledTrappingLyapunov`, `isCompact_coupledTrappingSublevel`,
  `existsUnique_globalForward_coupledLorenz_of_nonneg`.
- **Equilibria, non-synchronous counterexamples, synchronous uniqueness, and local stability**:
  `eqE0`, `eqEpm`, `eqEplus`, `eqEminus`, `coupledLorenzField_eqE0`,
  `coupledLorenzField_eqEpm_of_sq_eq`, `coupledLorenzField_eqEplus`, `coupledLorenzField_eqEminus`,
  `exists_nonsync_equilibrium_asymmetric`, `exists_nonsync_equilibrium_symmetric`,
  `eq_synchronous_equilibrium_iff`, `jacobianE0`, `jacobianEpm`,
  `hasFDerivAt_coupledLorenzField_eqE0`, `coordJacobianMatrix_coupledLorenzField_eqE0`,
  `hasFDerivAt_coupledLorenzField_eqEpm`, `coordJacobianMatrix_coupledLorenzField_eqEpm`,
  `abs_sqrt_72_lt`, `abs_sqrt_72_sub_approx`,
  `exists_ball_localExpDecay_eqE0_of_isHurwitzStable`,
  `exists_ball_localExpDecay_eqEpm_of_isHurwitzStable`, `isHurwitzStable_jacobianE0_witness`,
  `isHurwitzStable_jacobianEpm_witness`.

## Source correspondence

- Source manuscript: `Revised_manuscript_Unmarked_R2.tex`:
  - System definition (`eq:mainsyst`, lines 250–268): `lorenzField`, `coupledLorenzField`,
    `classicalSigma`, `classicalRho`, `classicalBeta`, `coupledLorenzField_decoupled`,
    `coupledLorenzField_swapState_symm`, `syncManifold`.
  - Section 2.1 (Dissipativity analysis, lines 275–294): `divergence_coupledLorenzField`,
    `divergence_coupledLorenzField_classical_lt_zero_iff`,
    `exists_unbounded_solution_of_neg_divergence_classical`,
    `existsUnique_globalForward_coupledLorenz_of_nonneg`.
  - Section 2.2 (Equilibrium points and local stability, lines 296–365): `eqE0`, `eqEpm`,
    `eqEplus`, `eqEminus`, `exists_nonsync_equilibrium_asymmetric`,
    `exists_nonsync_equilibrium_symmetric`, `eq_synchronous_equilibrium_iff`, `jacobianE0`,
    `jacobianEpm`, `abs_sqrt_72_sub_approx`,
    `exists_ball_localExpDecay_eqE0_of_isHurwitzStable`,
    `exists_ball_localExpDecay_eqEpm_of_isHurwitzStable`.

## Formalization Notes

- **Section 2.1 (negative divergence vs. bounded trapping)**: Negative phase-space divergence
  (`α₁ + α₂ > -82 / 9` at classical parameters) alone does not confine all trajectories to a
  bounded set (`exists_unbounded_solution_of_neg_divergence_classical` exhibits an unbounded
  exponentially growing solution at `α₁ = α₂ = -4`). Under nonnegative coupling `0 ≤ α₁, α₂` and
  positive Lorenz parameters `0 < σ, ρ, β`, a weighted quadratic Lyapunov function establishes
  compact trapping and global forward existence
  (`existsUnique_globalForward_coupledLorenz_of_nonneg`).
- **Section 2.2 (exclusivity of synchronous equilibria)**: The system can possess non-synchronous
  equilibria distinct from `E₀` and `E_±` both for asymmetric coupling
  (`exists_nonsync_equilibrium_asymmetric` at `α₁ = 0, α₂ = 1`) and for symmetric coupling
  (`exists_nonsync_equilibrium_symmetric` at `α₁ = α₂ = 1`). Restricting to the synchronous
  manifold restores the exact classification `{E₀, E_+, E_-}` (`eq_synchronous_equilibrium_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2609_23276

open Filter Matrix Metric PaperLib Set Topology
open scoped ContDiff

/-! ### 1. Coupled 6D Lorenz Vector Field and Special Cases -/

/-- Classical 3D Lorenz vector field with parameters `(σ, ρ, β)`. -/
def lorenzField (σ ρ β : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![σ * (x 1 - x 0), x 0 * (ρ - x 2) - x 1, x 0 * x 1 - β * x 2]

/-- Definitional unfolding of `lorenzField`. -/
theorem lorenzField_def (σ ρ β : ℝ) (x : Fin 3 → ℝ) :
    lorenzField σ ρ β x =
      ![σ * (x 1 - x 0), x 0 * (ρ - x 2) - x 1, x 0 * x 1 - β * x 2] := rfl

@[simp, grind =] theorem lorenzField_zero (σ ρ β : ℝ) (x : Fin 3 → ℝ) :
    lorenzField σ ρ β x 0 = σ * (x 1 - x 0) := rfl

@[simp, grind =] theorem lorenzField_one (σ ρ β : ℝ) (x : Fin 3 → ℝ) :
    lorenzField σ ρ β x 1 = x 0 * (ρ - x 2) - x 1 := rfl

@[simp, grind =] theorem lorenzField_two (σ ρ β : ℝ) (x : Fin 3 → ℝ) :
    lorenzField σ ρ β x 2 = x 0 * x 1 - β * x 2 := rfl

/-- Asymmetric bidirectionally coupled 6D Lorenz vector field with Lorenz parameters `(σ, ρ, β)`
and diffusive coupling strengths `(α₁, α₂)` on states `(x₁, y₁, z₁, x₂, y₂, z₂)`. -/
def coupledLorenzField (σ ρ β α₁ α₂ : ℝ) (X : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![σ * (X 1 - X 0) + α₁ * (X 3 - X 0),
    X 0 * (ρ - X 2) - X 1 + α₁ * (X 4 - X 1),
    X 0 * X 1 - β * X 2 + α₁ * (X 5 - X 2),
    σ * (X 4 - X 3) + α₂ * (X 0 - X 3),
    X 3 * (ρ - X 5) - X 4 + α₂ * (X 1 - X 4),
    X 3 * X 4 - β * X 5 + α₂ * (X 2 - X 5)]

/-- Definitional unfolding of `coupledLorenzField`. -/
theorem coupledLorenzField_def (σ ρ β α₁ α₂ : ℝ) (X : Fin 6 → ℝ) :
    coupledLorenzField σ ρ β α₁ α₂ X =
      ![σ * (X 1 - X 0) + α₁ * (X 3 - X 0),
        X 0 * (ρ - X 2) - X 1 + α₁ * (X 4 - X 1),
        X 0 * X 1 - β * X 2 + α₁ * (X 5 - X 2),
        σ * (X 4 - X 3) + α₂ * (X 0 - X 3),
        X 3 * (ρ - X 5) - X 4 + α₂ * (X 1 - X 4),
        X 3 * X 4 - β * X 5 + α₂ * (X 2 - X 5)] := rfl

@[simp, grind =] theorem coupledLorenzField_zero (σ ρ β α₁ α₂ : ℝ) (X : Fin 6 → ℝ) :
    coupledLorenzField σ ρ β α₁ α₂ X 0 = σ * (X 1 - X 0) + α₁ * (X 3 - X 0) := rfl

@[simp, grind =] theorem coupledLorenzField_one (σ ρ β α₁ α₂ : ℝ) (X : Fin 6 → ℝ) :
    coupledLorenzField σ ρ β α₁ α₂ X 1 = X 0 * (ρ - X 2) - X 1 + α₁ * (X 4 - X 1) := rfl

@[simp, grind =] theorem coupledLorenzField_two (σ ρ β α₁ α₂ : ℝ) (X : Fin 6 → ℝ) :
    coupledLorenzField σ ρ β α₁ α₂ X 2 = X 0 * X 1 - β * X 2 + α₁ * (X 5 - X 2) := rfl

@[simp, grind =] theorem coupledLorenzField_three (σ ρ β α₁ α₂ : ℝ) (X : Fin 6 → ℝ) :
    coupledLorenzField σ ρ β α₁ α₂ X 3 = σ * (X 4 - X 3) + α₂ * (X 0 - X 3) := rfl

@[simp, grind =] theorem coupledLorenzField_four (σ ρ β α₁ α₂ : ℝ) (X : Fin 6 → ℝ) :
    coupledLorenzField σ ρ β α₁ α₂ X 4 = X 3 * (ρ - X 5) - X 4 + α₂ * (X 1 - X 4) := rfl

@[simp, grind =] theorem coupledLorenzField_five (σ ρ β α₁ α₂ : ℝ) (X : Fin 6 → ℝ) :
    coupledLorenzField σ ρ β α₁ α₂ X 5 = X 3 * X 4 - β * X 5 + α₂ * (X 2 - X 5) := rfl

/-- Classical Lorenz Prandtl number `σ = 10`. -/
def classicalSigma : ℝ := 10

/-- Definitional unfolding of `classicalSigma`. -/
theorem classicalSigma_def : classicalSigma = 10 := rfl

/-- Classical Lorenz Rayleigh parameter `ρ = 28`. -/
def classicalRho : ℝ := 28

/-- Definitional unfolding of `classicalRho`. -/
theorem classicalRho_def : classicalRho = 28 := rfl

/-- Classical Lorenz geometric parameter `β = 8 / 3`. -/
noncomputable def classicalBeta : ℝ := 8 / 3

/-- Definitional unfolding of `classicalBeta`. -/
theorem classicalBeta_def : classicalBeta = 8 / 3 := rfl

/-- `coupledLorenzField` is smooth (`ContDiff ℝ ⊤`) in the state vector `X : Fin 6 → ℝ`. -/
theorem contDiff_coupledLorenzField (σ ρ β α₁ α₂ : ℝ) :
    ContDiff ℝ ⊤ (coupledLorenzField σ ρ β α₁ α₂) := by
  rw [contDiff_pi]
  intro i
  have hproj : ∀ k : Fin 6, ContDiff ℝ (⊤ : WithTop ℕ∞) (fun X : Fin 6 → ℝ ↦ X k) := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) k).contDiff
  fin_cases i
  · exact (contDiff_const.mul ((hproj 1).sub (hproj 0))).add
      (contDiff_const.mul ((hproj 3).sub (hproj 0)))
  · exact (((hproj 0).mul (contDiff_const.sub (hproj 2))).sub (hproj 1)).add
      (contDiff_const.mul ((hproj 4).sub (hproj 1)))
  · exact (((hproj 0).mul (hproj 1)).sub (contDiff_const.mul (hproj 2))).add
      (contDiff_const.mul ((hproj 5).sub (hproj 2)))
  · exact (contDiff_const.mul ((hproj 4).sub (hproj 3))).add
      (contDiff_const.mul ((hproj 0).sub (hproj 3)))
  · exact (((hproj 3).mul (contDiff_const.sub (hproj 5))).sub (hproj 4)).add
      (contDiff_const.mul ((hproj 1).sub (hproj 4)))
  · exact (((hproj 3).mul (hproj 4)).sub (contDiff_const.mul (hproj 5))).add
      (contDiff_const.mul ((hproj 2).sub (hproj 5)))

/-- `coupledLorenzField` is everywhere differentiable on `Fin 6 → ℝ`. -/
theorem differentiable_coupledLorenzField (σ ρ β α₁ α₂ : ℝ) :
    Differentiable ℝ (coupledLorenzField σ ρ β α₁ α₂) :=
  (contDiff_coupledLorenzField σ ρ β α₁ α₂).differentiable (by simp)

/-- Projection onto the first 3D Lorenz oscillator `(x₁, y₁, z₁)`. -/
def firstOsc (X : Fin 6 → ℝ) : Fin 3 → ℝ := ![X 0, X 1, X 2]

/-- Definitional unfolding of `firstOsc`. -/
theorem firstOsc_def (X : Fin 6 → ℝ) : firstOsc X = ![X 0, X 1, X 2] := rfl

@[simp, grind =] theorem firstOsc_zero (X : Fin 6 → ℝ) : firstOsc X 0 = X 0 := rfl
@[simp, grind =] theorem firstOsc_one (X : Fin 6 → ℝ) : firstOsc X 1 = X 1 := rfl
@[simp, grind =] theorem firstOsc_two (X : Fin 6 → ℝ) : firstOsc X 2 = X 2 := rfl

/-- Projection onto the second 3D Lorenz oscillator `(x₂, y₂, z₂)`. -/
def secondOsc (X : Fin 6 → ℝ) : Fin 3 → ℝ := ![X 3, X 4, X 5]

/-- Definitional unfolding of `secondOsc`. -/
theorem secondOsc_def (X : Fin 6 → ℝ) : secondOsc X = ![X 3, X 4, X 5] := rfl

@[simp, grind =] theorem secondOsc_zero (X : Fin 6 → ℝ) : secondOsc X 0 = X 3 := rfl
@[simp, grind =] theorem secondOsc_one (X : Fin 6 → ℝ) : secondOsc X 1 = X 4 := rfl
@[simp, grind =] theorem secondOsc_two (X : Fin 6 → ℝ) : secondOsc X 2 = X 5 := rfl

/-- State-swap involution exchanging the first and second Lorenz oscillators. -/
def swapState (X : Fin 6 → ℝ) : Fin 6 → ℝ := ![X 3, X 4, X 5, X 0, X 1, X 2]

/-- Definitional unfolding of `swapState`. -/
theorem swapState_def (X : Fin 6 → ℝ) : swapState X = ![X 3, X 4, X 5, X 0, X 1, X 2] := rfl

@[simp, grind =] theorem swapState_zero (X : Fin 6 → ℝ) : swapState X 0 = X 3 := rfl
@[simp, grind =] theorem swapState_one (X : Fin 6 → ℝ) : swapState X 1 = X 4 := rfl
@[simp, grind =] theorem swapState_two (X : Fin 6 → ℝ) : swapState X 2 = X 5 := rfl
@[simp, grind =] theorem swapState_three (X : Fin 6 → ℝ) : swapState X 3 = X 0 := rfl
@[simp, grind =] theorem swapState_four (X : Fin 6 → ℝ) : swapState X 4 = X 1 := rfl
@[simp, grind =] theorem swapState_five (X : Fin 6 → ℝ) : swapState X 5 = X 2 := rfl

/-- When `α₁ = 0` and `α₂ = 0`, the coupled system decomposes into two independent 3D Lorenz
oscillators. -/
theorem coupledLorenzField_decoupled (σ ρ β : ℝ) (X : Fin 6 → ℝ) :
    firstOsc (coupledLorenzField σ ρ β 0 0 X) = lorenzField σ ρ β (firstOsc X) ∧
      secondOsc (coupledLorenzField σ ρ β 0 0 X) = lorenzField σ ρ β (secondOsc X) := by
  constructor <;> ext i <;> fin_cases i <;> simp

/-- Exchanging the two subsystems swaps the coupling coefficients `(α₁, α₂)`. -/
theorem coupledLorenzField_swapState (σ ρ β α₁ α₂ : ℝ) (X : Fin 6 → ℝ) :
    coupledLorenzField σ ρ β α₁ α₂ (swapState X) =
      swapState (coupledLorenzField σ ρ β α₂ α₁ X) := by
  ext i; fin_cases i <;> simp

/-- Under symmetric coupling `α₁ = α₂`, `coupledLorenzField` commutes with `swapState`. -/
theorem coupledLorenzField_swapState_symm (σ ρ β α : ℝ) (X : Fin 6 → ℝ) :
    coupledLorenzField σ ρ β α α (swapState X) =
      swapState (coupledLorenzField σ ρ β α α X) :=
  coupledLorenzField_swapState σ ρ β α α X

/-- The complete-synchronization diagonal manifold `{X | x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂}`. -/
def syncManifold : Set (Fin 6 → ℝ) :=
  {X : Fin 6 → ℝ | X 0 = X 3 ∧ X 1 = X 4 ∧ X 2 = X 5}

/-- Definitional unfolding of `syncManifold`. -/
theorem syncManifold_def :
    syncManifold = {X : Fin 6 → ℝ | X 0 = X 3 ∧ X 1 = X 4 ∧ X 2 = X 5} := rfl

/-- Membership characterization for `syncManifold`. -/
@[simp, grind =] theorem mem_syncManifold_iff {X : Fin 6 → ℝ} :
    X ∈ syncManifold ↔ X 0 = X 3 ∧ X 1 = X 4 ∧ X 2 = X 5 := Iff.rfl

/-- On `syncManifold`, `coupledLorenzField` is independent of the coupling parameters `(α₁, α₂)`. -/
theorem coupledLorenzField_eq_of_mem_syncManifold {σ ρ β α₁ α₂ α₁' α₂' : ℝ}
    {X : Fin 6 → ℝ} (hX : X ∈ syncManifold) :
    coupledLorenzField σ ρ β α₁ α₂ X = coupledLorenzField σ ρ β α₁' α₂' X := by
  obtain ⟨h0, h1, h2⟩ := hX
  ext i; fin_cases i <;> simp [h0, h1, h2]

/-- On `syncManifold`, `coupledLorenzField` is tangent to `syncManifold`. -/
theorem coupledLorenzField_mem_syncManifold_of_mem (σ ρ β α₁ α₂ : ℝ)
    {X : Fin 6 → ℝ} (hX : X ∈ syncManifold) :
    coupledLorenzField σ ρ β α₁ α₂ X ∈ syncManifold := by
  obtain ⟨h0, h1, h2⟩ := hX
  simp [mem_syncManifold_iff, h0, h1, h2]

/-! ### 2. Dissipativity, Divergence Counterexample, and Global Trapping -/

/-- Exact `6 × 6` Jacobian matrix of `coupledLorenzField σ ρ β α₁ α₂` at `X : Fin 6 → ℝ`. -/
def coupledLorenzJacobian (σ ρ β α₁ α₂ : ℝ) (X : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -σ - α₁
    | 0, 1 => σ
    | 0, 3 => α₁
    | 1, 0 => ρ - X 2
    | 1, 1 => -1 - α₁
    | 1, 2 => -X 0
    | 1, 4 => α₁
    | 2, 0 => X 1
    | 2, 1 => X 0
    | 2, 2 => -β - α₁
    | 2, 5 => α₁
    | 3, 0 => α₂
    | 3, 3 => -σ - α₂
    | 3, 4 => σ
    | 4, 1 => α₂
    | 4, 3 => ρ - X 5
    | 4, 4 => -1 - α₂
    | 4, 5 => -X 3
    | 5, 2 => α₂
    | 5, 3 => X 4
    | 5, 4 => X 3
    | 5, 5 => -β - α₂
    | _, _ => 0

/-- Definitional unfolding of `coupledLorenzJacobian`. -/
theorem coupledLorenzJacobian_def (σ ρ β α₁ α₂ : ℝ) (X : Fin 6 → ℝ) :
    coupledLorenzJacobian σ ρ β α₁ α₂ X =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => -σ - α₁
        | 0, 1 => σ
        | 0, 3 => α₁
        | 1, 0 => ρ - X 2
        | 1, 1 => -1 - α₁
        | 1, 2 => -X 0
        | 1, 4 => α₁
        | 2, 0 => X 1
        | 2, 1 => X 0
        | 2, 2 => -β - α₁
        | 2, 5 => α₁
        | 3, 0 => α₂
        | 3, 3 => -σ - α₂
        | 3, 4 => σ
        | 4, 1 => α₂
        | 4, 3 => ρ - X 5
        | 4, 4 => -1 - α₂
        | 4, 5 => -X 3
        | 5, 2 => α₂
        | 5, 3 => X 4
        | 5, 4 => X 3
        | 5, 5 => -β - α₂
        | _, _ => 0 := rfl

/-- Exact Fréchet derivative of `coupledLorenzField σ ρ β α₁ α₂` at every `X : Fin 6 → ℝ`. -/
theorem hasFDerivAt_coupledLorenzField (σ ρ β α₁ α₂ : ℝ) (X : Fin 6 → ℝ) :
    HasFDerivAt (coupledLorenzField σ ρ β α₁ α₂)
      (LinearMap.toContinuousLinearMap (coupledLorenzJacobian σ ρ β α₁ α₂ X).mulVecLin) X := by
  let p : Fin 6 → (Fin 6 → ℝ) →L[ℝ] ℝ := fun k ↦
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) k
  have hp : ∀ k : Fin 6, HasFDerivAt (fun y : Fin 6 → ℝ ↦ y k) (p k) X :=
    fun k ↦ hasFDerivAt_apply (𝕜 := ℝ) k X
  have hpi : HasFDerivAt (coupledLorenzField σ ρ β α₁ α₂)
      (ContinuousLinearMap.pi fun i : Fin 6 ↦
        match i.1 with
        | 0 => σ • (p 1 - p 0) + α₁ • (p 3 - p 0)
        | 1 => (X 0 • (-p 2) + (ρ - X 2) • p 0) - p 1 + α₁ • (p 4 - p 1)
        | 2 => (X 0 • p 1 + X 1 • p 0) - β • p 2 + α₁ • (p 5 - p 2)
        | 3 => σ • (p 4 - p 3) + α₂ • (p 0 - p 3)
        | 4 => (X 3 • (-p 5) + (ρ - X 5) • p 3) - p 4 + α₂ • (p 1 - p 4)
        | _ => (X 3 • p 4 + X 4 • p 3) - β • p 5 + α₂ • (p 2 - p 5)) X := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact (((hp 1).sub (hp 0)).const_mul σ).add (((hp 3).sub (hp 0)).const_mul α₁)
    · have hsub : HasFDerivAt (fun y : Fin 6 → ℝ ↦ ρ - y 2) (-p 2) X := by
        simpa using (hasFDerivAt_const (𝕜 := ℝ) ρ X).fun_sub (hp 2)
      exact (((hp 0).mul hsub).sub (hp 1)).add (((hp 4).sub (hp 1)).const_mul α₁)
    · exact (((hp 0).mul (hp 1)).sub ((hp 2).const_mul β)).add
        (((hp 5).sub (hp 2)).const_mul α₁)
    · exact (((hp 4).sub (hp 3)).const_mul σ).add (((hp 0).sub (hp 3)).const_mul α₂)
    · have hsub : HasFDerivAt (fun y : Fin 6 → ℝ ↦ ρ - y 5) (-p 5) X := by
        simpa using (hasFDerivAt_const (𝕜 := ℝ) ρ X).fun_sub (hp 5)
      exact (((hp 3).mul hsub).sub (hp 4)).add (((hp 1).sub (hp 4)).const_mul α₂)
    · exact (((hp 3).mul (hp 4)).sub ((hp 5).const_mul β)).add
        (((hp 2).sub (hp 5)).const_mul α₂)
  convert hpi using 1
  ext h i
  fin_cases i <;>
    simp [LinearMap.toContinuousLinearMap, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      coupledLorenzJacobian, p] <;>
    ring

/-- The coordinate Jacobian matrix `Dynamics.coordJacobianMatrix` of `coupledLorenzField` equals
`coupledLorenzJacobian`. -/
theorem coordJacobianMatrix_coupledLorenzField (σ ρ β α₁ α₂ : ℝ) (X : Fin 6 → ℝ) :
    Dynamics.coordJacobianMatrix (coupledLorenzField σ ρ β α₁ α₂) X =
      coupledLorenzJacobian σ ρ β α₁ α₂ X := by
  ext i j
  rw [Dynamics.coordJacobianMatrix_def, Matrix.of_apply, Dynamics.partialDeriv_def]
  have hcomp : HasFDerivAt (fun y ↦ coupledLorenzField σ ρ β α₁ α₂ y i)
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) i).comp
        (LinearMap.toContinuousLinearMap (coupledLorenzJacobian σ ρ β α₁ α₂ X).mulVecLin)) X :=
    (hasFDerivAt_apply (𝕜 := ℝ) i (coupledLorenzField σ ρ β α₁ α₂ X)).comp X
      (hasFDerivAt_coupledLorenzField σ ρ β α₁ α₂ X)
  simp only [hcomp.fderiv]
  simp

/-- Divergence of the coupled 6D Lorenz vector field at any state `X`. -/
theorem divergence_coupledLorenzField (σ ρ β α₁ α₂ : ℝ) (X : Fin 6 → ℝ) :
    Dynamics.divergence (coupledLorenzField σ ρ β α₁ α₂) X =
      -2 * σ - 2 - 2 * β - 3 * α₁ - 3 * α₂ := by
  rw [Dynamics.divergence_def]
  have hcoord : ∀ i : Fin 6,
      Dynamics.partialDeriv i (fun y ↦ coupledLorenzField σ ρ β α₁ α₂ y i) X =
        coupledLorenzJacobian σ ρ β α₁ α₂ X i i := fun i ↦ by
    have hmat := congrFun (congrFun (coordJacobianMatrix_coupledLorenzField σ ρ β α₁ α₂ X) i) i
    rwa [Dynamics.coordJacobianMatrix_def, Matrix.of_apply] at hmat
  simp_rw [hcoord, Fin.sum_univ_six]
  change (-σ - α₁) + (-1 - α₁) + (-β - α₁) + (-σ - α₂) + (-1 - α₂) + (-β - α₂) =
    -2 * σ - 2 - 2 * β - 3 * α₁ - 3 * α₂
  ring

/-- At the classical Lorenz parameters `σ = 10` and `β = 8 / 3`, negative divergence is equivalent
to `α₁ + α₂ > -82 / 9`. -/
theorem divergence_coupledLorenzField_classical_lt_zero_iff (ρ α₁ α₂ : ℝ) (X : Fin 6 → ℝ) :
    Dynamics.divergence (coupledLorenzField classicalSigma ρ classicalBeta α₁ α₂) X < 0 ↔
      -82 / 9 < α₁ + α₂ := by
  rw [divergence_coupledLorenzField, classicalSigma_def, classicalBeta_def]
  constructor <;> intro h <;> linarith

private lemma hasDerivAt_pi6 {f : ℝ → Fin 6 → ℝ} {f' : Fin 6 → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t) : HasDerivAt f f' t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt (fun s i ↦ f s i)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i)) t :=
    hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt
  convert hpi using 1
  apply ContinuousLinearMap.ext_ring
  ext i
  simp

/-- **Dissipativity counterexample (negative divergence does not force bounded confinement)**: at
classical Lorenz parameters `(10, 28, 8 / 3)` and negative couplings `α₁ = α₂ = -4`, we have
`α₁ + α₂ = -8 > -82 / 9` and strictly negative divergence `-10 / 3 < 0`, yet the trajectory
`γ(t) = (0, 0, exp((16/3) t), 0, 0, -exp((16/3) t))` is a global solution with `‖γ t‖ → ∞`. -/
theorem exists_unbounded_solution_of_neg_divergence_classical :
    let F := coupledLorenzField classicalSigma classicalRho classicalBeta (-4) (-4)
    (-82 / 9 : ℝ) < (-4 : ℝ) + (-4 : ℝ) ∧
      (∀ X : Fin 6 → ℝ, Dynamics.divergence F X = -10 / 3 ∧ Dynamics.divergence F X < 0) ∧
      ∃ γ : ℝ → Fin 6 → ℝ,
        (∀ t : ℝ, HasDerivAt γ (F (γ t)) t) ∧
        Tendsto (fun t ↦ ‖γ t‖) atTop atTop ∧
        ¬ ∃ B : ℝ, ∀ t ≥ (0 : ℝ), ‖γ t‖ ≤ B := by
  intro F
  refine ⟨by norm_num, fun X ↦ ?_, ?_⟩
  · have hdiv : Dynamics.divergence F X = -10 / 3 := by
      dsimp only [F]
      rw [divergence_coupledLorenzField, classicalSigma_def, classicalBeta_def]
      norm_num
    exact ⟨hdiv, by linarith⟩
  · let γ : ℝ → Fin 6 → ℝ :=
      fun t ↦ ![0, 0, Real.exp ((16 / 3 : ℝ) * t), 0, 0, -Real.exp ((16 / 3 : ℝ) * t)]
    refine ⟨γ, fun t ↦ ?_, ?_, ?_⟩
    · refine hasDerivAt_pi6 fun i ↦ ?_
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp ((16 / 3 : ℝ) * s))
          ((16 / 3 : ℝ) * Real.exp ((16 / 3 : ℝ) * t)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ (16 / 3 : ℝ) * s) (16 / 3 : ℝ) t := by
          simpa using (hasDerivAt_id t).const_mul (16 / 3 : ℝ)
        simpa [mul_comm] using hlin.exp
      fin_cases i
      · simpa [γ, F] using hasDerivAt_const t (0 : ℝ)
      · simpa [γ, F] using hasDerivAt_const t (0 : ℝ)
      · refine hexp.congr_deriv ?_
        dsimp only [F, γ]
        simp [classicalBeta_def]
        ring
      · simpa [γ, F] using hasDerivAt_const t (0 : ℝ)
      · simpa [γ, F] using hasDerivAt_const t (0 : ℝ)
      · refine hexp.neg.congr_deriv ?_
        dsimp only [F, γ]
        simp [classicalBeta_def]
        ring
    · have hexp_top : Tendsto (fun t : ℝ ↦ Real.exp ((16 / 3 : ℝ) * t)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
      refine tendsto_atTop_mono (fun t ↦ ?_) hexp_top
      have h2 : ‖γ t 2‖ ≤ ‖γ t‖ := norm_le_pi_norm (γ t) 2
      simpa [γ, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h2
    · rintro ⟨B, hB⟩
      have hexp_top : Tendsto (fun t : ℝ ↦ Real.exp ((16 / 3 : ℝ) * t)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
      obtain ⟨a, ha⟩ := eventually_atTop.mp (tendsto_atTop.mp hexp_top (max B 0 + 1))
      let t : ℝ := max a 0
      have hpos : 0 ≤ t := le_max_right a 0
      have ht_exp : max B 0 + 1 ≤ Real.exp ((16 / 3 : ℝ) * t) := ha t (le_max_left a 0)
      have h2 : Real.exp ((16 / 3 : ℝ) * t) ≤ ‖γ t‖ := by
        simpa [γ, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using norm_le_pi_norm (γ t) 2
      linarith [hB t hpos, le_max_left B 0]

/-- Classical Lorenz quadratic Lyapunov function `((x^2 + y^2 + (z - σ - ρ)^2) / 2)`. -/
noncomputable def lorenzLyapunov (σ ρ : ℝ) (x y z : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2 + (z - σ - ρ) ^ 2) / 2

/-- Definitional unfolding of `lorenzLyapunov`. -/
theorem lorenzLyapunov_def (σ ρ : ℝ) (x y z : ℝ) :
    lorenzLyapunov σ ρ x y z = (x ^ 2 + y ^ 2 + (z - σ - ρ) ^ 2) / 2 := rfl

/-- Nonnegativity of `lorenzLyapunov`. -/
theorem lorenzLyapunov_nonneg (σ ρ x y z : ℝ) : 0 ≤ lorenzLyapunov σ ρ x y z := by
  rw [lorenzLyapunov_def]
  positivity

/-- Weighted Lyapunov function for the coupled 6D Lorenz system under nonnegative couplings. -/
noncomputable def coupledTrappingLyapunov (σ ρ β α₁ α₂ : ℝ) (X : Fin 6 → ℝ) : ℝ :=
  (α₂ + min σ (min 1 (β / 2))) * lorenzLyapunov σ ρ (X 0) (X 1) (X 2) +
    (α₁ + min σ (min 1 (β / 2))) * lorenzLyapunov σ ρ (X 3) (X 4) (X 5)

/-- Definitional unfolding of `coupledTrappingLyapunov`. -/
theorem coupledTrappingLyapunov_def (σ ρ β α₁ α₂ : ℝ) (X : Fin 6 → ℝ) :
    coupledTrappingLyapunov σ ρ β α₁ α₂ X =
      (α₂ + min σ (min 1 (β / 2))) * lorenzLyapunov σ ρ (X 0) (X 1) (X 2) +
        (α₁ + min σ (min 1 (β / 2))) * lorenzLyapunov σ ρ (X 3) (X 4) (X 5) := rfl

private lemma continuous_coupledTrappingLyapunov (σ ρ β α₁ α₂ : ℝ) :
    Continuous (coupledTrappingLyapunov σ ρ β α₁ α₂) := by
  unfold coupledTrappingLyapunov lorenzLyapunov
  fun_prop

private lemma lorenz_lyapunov_single_bound {σ ρ β : ℝ} (hβ : 0 < β)
    (c₀ : ℝ) (hc0_σ : c₀ ≤ σ) (hc0_1 : c₀ ≤ 1) (hc0_β : c₀ ≤ β / 2)
    (x y z : ℝ) :
    x * (σ * (y - x)) + y * (x * (ρ - z) - y) + (z - σ - ρ) * (x * y - β * z) ≤
      -2 * c₀ * lorenzLyapunov σ ρ x y z + (β / 2) * (σ + ρ) ^ 2 := by
  have hid :
      x * (σ * (y - x)) + y * (x * (ρ - z) - y) + (z - σ - ρ) * (x * y - β * z) =
        -σ * x ^ 2 - y ^ 2 - (β / 2) * (z - σ - ρ) ^ 2 - (β / 2) * z ^ 2 +
          (β / 2) * (σ + ρ) ^ 2 := by
    ring
  rw [hid, lorenzLyapunov_def]
  have hx : c₀ * x ^ 2 ≤ σ * x ^ 2 := mul_le_mul_of_nonneg_right hc0_σ (sq_nonneg x)
  have hy : c₀ * y ^ 2 ≤ y ^ 2 := by nlinarith [sq_nonneg y]
  have hz : c₀ * (z - σ - ρ) ^ 2 ≤ (β / 2) * (z - σ - ρ) ^ 2 :=
    mul_le_mul_of_nonneg_right hc0_β (sq_nonneg _)
  have hz2 : 0 ≤ (β / 2) * z ^ 2 := by positivity
  linarith

private lemma coupledTrappingLyapunov_dot_le {σ ρ β α₁ α₂ : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (X : Fin 6 → ℝ) :
    let c₀ := min σ (min 1 (β / 2))
    let F := coupledLorenzField σ ρ β α₁ α₂ X
    (α₂ + c₀) * (X 0 * F 0 + X 1 * F 1 + (X 2 - σ - ρ) * F 2) +
      (α₁ + c₀) * (X 3 * F 3 + X 4 * F 4 + (X 5 - σ - ρ) * F 5) ≤
      -c₀ * coupledTrappingLyapunov σ ρ β α₁ α₂ X +
        (α₁ + α₂ + 2 * c₀) * (β / 2) * (σ + ρ) ^ 2 := by
  intro c₀ F
  have hc0_pos : 0 < c₀ := lt_min hσ (lt_min one_pos (half_pos hβ))
  have hc0_σ : c₀ ≤ σ := min_le_left _ _
  have hc0_1 : c₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hc0_β : c₀ ≤ β / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let V₁ := lorenzLyapunov σ ρ (X 0) (X 1) (X 2)
  let V₂ := lorenzLyapunov σ ρ (X 3) (X 4) (X 5)
  have hV₁ : 0 ≤ V₁ := lorenzLyapunov_nonneg _ _ _ _ _
  have hV₂ : 0 ≤ V₂ := lorenzLyapunov_nonneg _ _ _ _ _
  let D := ((X 3 - X 0) ^ 2 + (X 4 - X 1) ^ 2 + (X 5 - X 2) ^ 2) / 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hdot1 :
      X 0 * F 0 + X 1 * F 1 + (X 2 - σ - ρ) * F 2 =
        (X 0 * (σ * (X 1 - X 0)) + X 1 * (X 0 * (ρ - X 2) - X 1) +
          (X 2 - σ - ρ) * (X 0 * X 1 - β * X 2)) +
          α₁ * (V₂ - V₁ - D) := by
    dsimp only [F, V₁, V₂, D, lorenzLyapunov]
    simp only [coupledLorenzField_zero, coupledLorenzField_one, coupledLorenzField_two]
    ring
  have hdot2 :
      X 3 * F 3 + X 4 * F 4 + (X 5 - σ - ρ) * F 5 =
        (X 3 * (σ * (X 4 - X 3)) + X 4 * (X 3 * (ρ - X 5) - X 4) +
          (X 5 - σ - ρ) * (X 3 * X 4 - β * X 5)) +
          α₂ * (V₁ - V₂ - D) := by
    dsimp only [F, V₁, V₂, D, lorenzLyapunov]
    simp only [coupledLorenzField_three, coupledLorenzField_four, coupledLorenzField_five]
    ring
  have hb1 := lorenz_lyapunov_single_bound (ρ := ρ) hβ c₀ hc0_σ hc0_1 hc0_β (X 0) (X 1) (X 2)
  have hb2 := lorenz_lyapunov_single_bound (ρ := ρ) hβ c₀ hc0_σ hc0_1 hc0_β (X 3) (X 4) (X 5)
  have hw1 : 0 ≤ α₂ + c₀ := add_nonneg hα₂ hc0_pos.le
  have hw2 : 0 ≤ α₁ + c₀ := add_nonneg hα₁ hc0_pos.le
  have hle1 : (α₂ + c₀) * (X 0 * F 0 + X 1 * F 1 + (X 2 - σ - ρ) * F 2) ≤
      (α₂ + c₀) * (-2 * c₀ * V₁ + (β / 2) * (σ + ρ) ^ 2 + α₁ * (V₂ - V₁ - D)) := by
    rw [hdot1]
    exact mul_le_mul_of_nonneg_left (by linarith) hw1
  have hle2 : (α₁ + c₀) * (X 3 * F 3 + X 4 * F 4 + (X 5 - σ - ρ) * F 5) ≤
      (α₁ + c₀) * (-2 * c₀ * V₂ + (β / 2) * (σ + ρ) ^ 2 + α₂ * (V₁ - V₂ - D)) := by
    rw [hdot2]
    exact mul_le_mul_of_nonneg_left (by linarith) hw2
  have hcomb :
      (α₂ + c₀) * (-2 * c₀ * V₁ + (β / 2) * (σ + ρ) ^ 2 + α₁ * (V₂ - V₁ - D)) +
        (α₁ + c₀) * (-2 * c₀ * V₂ + (β / 2) * (σ + ρ) ^ 2 + α₂ * (V₁ - V₂ - D)) =
      -c₀ * ((α₂ + c₀) * V₁ + (α₁ + c₀) * V₂) +
        (α₁ + α₂ + 2 * c₀) * (β / 2) * (σ + ρ) ^ 2 -
        c₀ * (α₁ + c₀) * V₁ - c₀ * (α₂ + c₀) * V₂ -
        ((α₂ + c₀) * α₁ + (α₁ + c₀) * α₂) * D := by
    ring
  have hrem1 : 0 ≤ c₀ * (α₁ + c₀) * V₁ := by positivity
  have hrem2 : 0 ≤ c₀ * (α₂ + c₀) * V₂ := by positivity
  have hremD : 0 ≤ ((α₂ + c₀) * α₁ + (α₁ + c₀) * α₂) * D := by
    have hcoeff : 0 ≤ (α₂ + c₀) * α₁ + (α₁ + c₀) * α₂ := by positivity
    exact mul_nonneg hcoeff hD
  rw [coupledTrappingLyapunov_def]
  change (α₂ + c₀) * (X 0 * F 0 + X 1 * F 1 + (X 2 - σ - ρ) * F 2) +
    (α₁ + c₀) * (X 3 * F 3 + X 4 * F 4 + (X 5 - σ - ρ) * F 5) ≤
      -c₀ * ((α₂ + c₀) * V₁ + (α₁ + c₀) * V₂) +
        (α₁ + α₂ + 2 * c₀) * (β / 2) * (σ + ρ) ^ 2
  linarith

private lemma hasDerivWithinAt_coupledTrappingLyapunov {σ ρ β α₁ α₂ : ℝ}
    {γ : ℝ → Fin 6 → ℝ} {s : ℝ}
    (hγ : HasDerivWithinAt γ (coupledLorenzField σ ρ β α₁ α₂ (γ s)) (Ici s) s) :
    let c₀ := min σ (min 1 (β / 2))
    let F := coupledLorenzField σ ρ β α₁ α₂ (γ s)
    HasDerivWithinAt (fun t ↦ coupledTrappingLyapunov σ ρ β α₁ α₂ (γ t))
      ((α₂ + c₀) * (γ s 0 * F 0 + γ s 1 * F 1 + (γ s 2 - σ - ρ) * F 2) +
        (α₁ + c₀) * (γ s 3 * F 3 + γ s 4 * F 4 + (γ s 5 - σ - ρ) * F 5))
      (Ici s) s := by
  intro c₀ F
  have hc : ∀ k : Fin 6, HasDerivWithinAt (fun t ↦ γ t k) (F k) (Ici s) s := fun k ↦
    (hasFDerivAt_apply (𝕜 := ℝ) k (γ s)).comp_hasDerivWithinAt s hγ
  have hV1 : HasDerivWithinAt (fun t ↦ lorenzLyapunov σ ρ (γ t 0) (γ t 1) (γ t 2))
      (γ s 0 * F 0 + γ s 1 * F 1 + (γ s 2 - σ - ρ) * F 2) (Ici s) s := by
    have h0 := ((hc 0).pow 2)
    have h1 := ((hc 1).pow 2)
    have h2 := ((((hc 2).sub_const σ).sub_const ρ).pow 2)
    refine ((h0.add h1 |>.add h2).div_const 2).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hV2 : HasDerivWithinAt (fun t ↦ lorenzLyapunov σ ρ (γ t 3) (γ t 4) (γ t 5))
      (γ s 3 * F 3 + γ s 4 * F 4 + (γ s 5 - σ - ρ) * F 5) (Ici s) s := by
    have h3 := ((hc 3).pow 2)
    have h4 := ((hc 4).pow 2)
    have h5 := ((((hc 5).sub_const σ).sub_const ρ).pow 2)
    refine ((h3.add h4 |>.add h5).div_const 2).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  change HasDerivWithinAt
    (fun t ↦ (α₂ + c₀) * lorenzLyapunov σ ρ (γ t 0) (γ t 1) (γ t 2) +
      (α₁ + c₀) * lorenzLyapunov σ ρ (γ t 3) (γ t 4) (γ t 5))
    ((α₂ + c₀) * (γ s 0 * F 0 + γ s 1 * F 1 + (γ s 2 - σ - ρ) * F 2) +
      (α₁ + c₀) * (γ s 3 * F 3 + γ s 4 * F 4 + (γ s 5 - σ - ρ) * F 5))
    (Ici s) s
  exact (hV1.const_mul (α₂ + c₀)).fun_add (hV2.const_mul (α₁ + c₀))

/-- Sublevel sets `{X | coupledTrappingLyapunov σ ρ β α₁ α₂ X ≤ M}` are compact whenever
`0 < σ`, `0 < β`, `0 ≤ α₁`, and `0 ≤ α₂`. -/
theorem isCompact_coupledTrappingSublevel {σ ρ β α₁ α₂ : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (M : ℝ) :
    IsCompact {X : Fin 6 → ℝ | coupledTrappingLyapunov σ ρ β α₁ α₂ X ≤ M} := by
  let K : Set (Fin 6 → ℝ) := {X : Fin 6 → ℝ | coupledTrappingLyapunov σ ρ β α₁ α₂ X ≤ M}
  have hclosed : IsClosed K :=
    isClosed_le (continuous_coupledTrappingLyapunov σ ρ β α₁ α₂) continuous_const
  let c₀ := min σ (min 1 (β / 2))
  have hc0 : 0 < c₀ := lt_min hσ (lt_min one_pos (half_pos hβ))
  let R : ℝ := max 1 (2 * max M 0 / c₀) + |σ + ρ|
  have hR_nonneg : 0 ≤ R := by dsimp [R]; positivity
  have hsub : K ⊆ closedBall (0 : Fin 6 → ℝ) R := by
    intro X hX
    have hW : (α₂ + c₀) * lorenzLyapunov σ ρ (X 0) (X 1) (X 2) +
        (α₁ + c₀) * lorenzLyapunov σ ρ (X 3) (X 4) (X 5) ≤ M := hX
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR_nonneg]
    have hV1_le : c₀ * lorenzLyapunov σ ρ (X 0) (X 1) (X 2) ≤ M := by
      have h1 : c₀ * lorenzLyapunov σ ρ (X 0) (X 1) (X 2) ≤
          (α₂ + c₀) * lorenzLyapunov σ ρ (X 0) (X 1) (X 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (lorenzLyapunov_nonneg _ _ _ _ _)
      have h2 : 0 ≤ (α₁ + c₀) * lorenzLyapunov σ ρ (X 3) (X 4) (X 5) :=
        mul_nonneg (by linarith) (lorenzLyapunov_nonneg _ _ _ _ _)
      linarith
    have hV2_le : c₀ * lorenzLyapunov σ ρ (X 3) (X 4) (X 5) ≤ M := by
      have h1 : c₀ * lorenzLyapunov σ ρ (X 3) (X 4) (X 5) ≤
          (α₁ + c₀) * lorenzLyapunov σ ρ (X 3) (X 4) (X 5) :=
        mul_le_mul_of_nonneg_right (by linarith) (lorenzLyapunov_nonneg _ _ _ _ _)
      have h2 : 0 ≤ (α₂ + c₀) * lorenzLyapunov σ ρ (X 0) (X 1) (X 2) :=
        mul_nonneg (by linarith) (lorenzLyapunov_nonneg _ _ _ _ _)
      linarith
    have hsum1 : X 0 ^ 2 + X 1 ^ 2 + (X 2 - σ - ρ) ^ 2 ≤ 2 * max M 0 / c₀ := by
      have hV1' : lorenzLyapunov σ ρ (X 0) (X 1) (X 2) ≤ max M 0 / c₀ :=
        (le_div_iff₀ hc0).mpr (by rw [mul_comm]; exact hV1_le.trans (le_max_left M 0))
      rw [lorenzLyapunov_def] at hV1'
      have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hV1'
      linarith [show (max M 0 / c₀) * 2 = 2 * max M 0 / c₀ by ring]
    have hsum2 : X 3 ^ 2 + X 4 ^ 2 + (X 5 - σ - ρ) ^ 2 ≤ 2 * max M 0 / c₀ := by
      have hV2' : lorenzLyapunov σ ρ (X 3) (X 4) (X 5) ≤ max M 0 / c₀ :=
        (le_div_iff₀ hc0).mpr (by rw [mul_comm]; exact hV2_le.trans (le_max_left M 0))
      rw [lorenzLyapunov_def] at hV2'
      have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hV2'
      linarith [show (max M 0 / c₀) * 2 = 2 * max M 0 / c₀ by ring]
    have habs_of_sq : ∀ u : ℝ, u ^ 2 ≤ 2 * max M 0 / c₀ → |u| ≤ max 1 (2 * max M 0 / c₀) := by
      intro u hu
      have h1 : |u| ≤ max 1 (u ^ 2) := by
        by_cases h : |u| ≤ 1
        · exact h.trans (le_max_left _ _)
        · have hgt : 1 < |u| := lt_of_not_ge h
          have : |u| ≤ u ^ 2 := by nlinarith [sq_abs u]
          exact this.trans (le_max_right _ _)
      exact h1.trans (max_le_max_left 1 hu)
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i <;> dsimp only
    · exact (habs_of_sq (X 0) (by nlinarith [sq_nonneg (X 1), sq_nonneg (X 2 - σ - ρ)])).trans
        (le_add_of_nonneg_right (abs_nonneg _))
    · exact (habs_of_sq (X 1) (by nlinarith [sq_nonneg (X 0), sq_nonneg (X 2 - σ - ρ)])).trans
        (le_add_of_nonneg_right (abs_nonneg _))
    · have h2 := habs_of_sq (X 2 - σ - ρ) (by nlinarith [sq_nonneg (X 0), sq_nonneg (X 1)])
      have htri : |X 2| ≤ |X 2 - σ - ρ| + |σ + ρ| := by
        simpa [sub_eq_add_neg, add_assoc] using abs_add_le (X 2 - σ - ρ) (σ + ρ)
      change |X 2| ≤ R
      linarith
    · exact (habs_of_sq (X 3) (by nlinarith [sq_nonneg (X 4), sq_nonneg (X 5 - σ - ρ)])).trans
        (le_add_of_nonneg_right (abs_nonneg _))
    · exact (habs_of_sq (X 4) (by nlinarith [sq_nonneg (X 3), sq_nonneg (X 5 - σ - ρ)])).trans
        (le_add_of_nonneg_right (abs_nonneg _))
    · have h5 := habs_of_sq (X 5 - σ - ρ) (by nlinarith [sq_nonneg (X 3), sq_nonneg (X 4)])
      have htri : |X 5| ≤ |X 5 - σ - ρ| + |σ + ρ| := by
        simpa [sub_eq_add_neg, add_assoc] using abs_add_le (X 5 - σ - ρ) (σ + ρ)
      change |X 5| ≤ R
      linarith
  exact isCompact_of_isClosed_isBounded hclosed ((isBounded_closedBall).subset hsub)

/-- **Repaired global trapping and global forward existence**: whenever `0 < σ`, `0 < ρ`, `0 < β`,
`0 ≤ α₁`, and `0 ≤ α₂`, every initial state `X₀ : Fin 6 → ℝ` admits a unique global forward
solution `γ : ℝ → Fin 6 → ℝ` on `[0, ∞)` confined to the compact Lyapunov sublevel set
`{X | coupledTrappingLyapunov σ ρ β α₁ α₂ X ≤ max (W X₀) (C / κ)}` where `W` is
`coupledTrappingLyapunov σ ρ β α₁ α₂`. -/
theorem existsUnique_globalForward_coupledLorenz_of_nonneg {σ ρ β α₁ α₂ : ℝ}
    (hσ : 0 < σ) (_hρ : 0 < ρ) (hβ : 0 < β) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (X₀ : Fin 6 → ℝ) :
    let κ := min σ (min 1 (β / 2))
    let C := (α₁ + α₂ + 2 * κ) * (β / 2) * (σ + ρ) ^ 2
    let W := coupledTrappingLyapunov σ ρ β α₁ α₂
    let K : Set (Fin 6 → ℝ) := {X | W X ≤ max (W X₀) (C / κ)}
    IsCompact K ∧
      ∃ γ : ℝ → Fin 6 → ℝ,
        γ 0 = X₀ ∧
        (∀ t ∈ Ici (0 : ℝ), γ t ∈ K ∧
          HasDerivAt γ (coupledLorenzField σ ρ β α₁ α₂ (γ t)) t) ∧
        ∀ δ : ℝ → Fin 6 → ℝ, δ 0 = X₀ →
          (∀ t ∈ Ici (0 : ℝ),
            HasDerivWithinAt δ (coupledLorenzField σ ρ β α₁ α₂ (δ t)) (Ici 0) t) →
          EqOn δ γ (Ici 0) := by
  intro κ C W K
  have hκ : 0 < κ := lt_min hσ (lt_min one_pos (half_pos hβ))
  have hK : IsCompact K := isCompact_coupledTrappingSublevel hσ hβ hα₁ hα₂ (max (W X₀) (C / κ))
  have hv : ContDiffOn ℝ 1 (coupledLorenzField σ ρ β α₁ α₂) Set.univ :=
    ((contDiff_coupledLorenzField σ ρ β α₁ α₂).of_le le_top).contDiffOn
  have htrap : ∀ (T : ℝ) (γ : ℝ → Fin 6 → ℝ), 0 < T → γ 0 = X₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ Set.univ ∧
        HasDerivWithinAt γ (coupledLorenzField σ ρ β α₁ α₂ (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ t ht
    have hcont_γ : ContinuousOn γ (Ico 0 T) := fun s hs ↦
      (hγ s hs).2.continuousWithinAt.mono Ico_subset_Ici_self
    have hV_cont : ContinuousOn (fun s ↦ W (γ s)) (Ico 0 T) :=
      (continuous_coupledTrappingLyapunov σ ρ β α₁ α₂).comp_continuousOn hcont_γ
    have hVd : ∀ s ∈ Ico 0 T,
        HasDerivWithinAt (fun r ↦ W (γ r))
          ((α₂ + κ) * (γ s 0 * coupledLorenzField σ ρ β α₁ α₂ (γ s) 0 +
              γ s 1 * coupledLorenzField σ ρ β α₁ α₂ (γ s) 1 +
              (γ s 2 - σ - ρ) * coupledLorenzField σ ρ β α₁ α₂ (γ s) 2) +
            (α₁ + κ) * (γ s 3 * coupledLorenzField σ ρ β α₁ α₂ (γ s) 3 +
              γ s 4 * coupledLorenzField σ ρ β α₁ α₂ (γ s) 4 +
              (γ s 5 - σ - ρ) * coupledLorenzField σ ρ β α₁ α₂ (γ s) 5))
          (Ici s) s := fun s hs ↦
      hasDerivWithinAt_coupledTrappingLyapunov
        ((hγ s hs).2.mono (Ici_subset_Ici.mpr hs.1))
    have hVle : ∀ s ∈ Ico 0 T,
        (α₂ + κ) * (γ s 0 * coupledLorenzField σ ρ β α₁ α₂ (γ s) 0 +
            γ s 1 * coupledLorenzField σ ρ β α₁ α₂ (γ s) 1 +
            (γ s 2 - σ - ρ) * coupledLorenzField σ ρ β α₁ α₂ (γ s) 2) +
          (α₁ + κ) * (γ s 3 * coupledLorenzField σ ρ β α₁ α₂ (γ s) 3 +
            γ s 4 * coupledLorenzField σ ρ β α₁ α₂ (γ s) 4 +
            (γ s 5 - σ - ρ) * coupledLorenzField σ ρ β α₁ α₂ (γ s) 5) ≤
          -κ * W (γ s) + C := fun s _ ↦
      coupledTrappingLyapunov_dot_le hσ hβ hα₁ hα₂ (γ s)
    have hbound := ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico_zero hκ hV_cont hVd hVle ht
    rw [hγ0] at hbound
    have he_nonneg : 0 ≤ Real.exp (-κ * t) := (Real.exp_pos _).le
    have he_le_one : Real.exp (-κ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    change W (γ t) ≤ max (W X₀) (C / κ)
    nlinarith [le_max_left (W X₀) (C / κ), le_max_right (W X₀) (C / κ)]
  obtain ⟨γ, hγ0, hγ_sol, hγ_uniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ hv (mem_univ X₀) hK
      (subset_univ K) htrap
  refine ⟨hK, γ, hγ0, fun t ht ↦ ⟨(hγ_sol t ht).2.1, (hγ_sol t ht).2.2⟩, fun δ hδ0 hδ ↦ ?_⟩
  exact hγ_uniq δ hδ0 fun t ht ↦ ⟨mem_univ _, hδ t ht⟩

/-! ### 3. Equilibria, Non-Synchronous Counterexamples, Classification, and Jacobians -/

/-- Trivial equilibrium `E₀ = (0, 0, 0, 0, 0, 0)`. -/
def eqE0 : Fin 6 → ℝ := 0

/-- Definitional unfolding of `eqE0`. -/
theorem eqE0_def : eqE0 = 0 := rfl

/-- Parametric synchronous equilibrium template `(s, s, ρ - 1, s, s, ρ - 1)`. -/
def eqEpm (ρ s : ℝ) : Fin 6 → ℝ := ![s, s, ρ - 1, s, s, ρ - 1]

/-- Definitional unfolding of `eqEpm`. -/
theorem eqEpm_def (ρ s : ℝ) : eqEpm ρ s = ![s, s, ρ - 1, s, s, ρ - 1] := rfl

@[simp, grind =] theorem eqEpm_zero (ρ s : ℝ) : eqEpm ρ s 0 = s := rfl
@[simp, grind =] theorem eqEpm_one (ρ s : ℝ) : eqEpm ρ s 1 = s := rfl
@[simp, grind =] theorem eqEpm_two (ρ s : ℝ) : eqEpm ρ s 2 = ρ - 1 := rfl
@[simp, grind =] theorem eqEpm_three (ρ s : ℝ) : eqEpm ρ s 3 = s := rfl
@[simp, grind =] theorem eqEpm_four (ρ s : ℝ) : eqEpm ρ s 4 = s := rfl
@[simp, grind =] theorem eqEpm_five (ρ s : ℝ) : eqEpm ρ s 5 = ρ - 1 := rfl

/-- Non-trivial synchronous equilibrium `E₊` with `s = √(β (ρ - 1))`. -/
noncomputable def eqEplus (ρ β : ℝ) : Fin 6 → ℝ :=
  eqEpm ρ (Real.sqrt (β * (ρ - 1)))

/-- Non-trivial synchronous equilibrium `E₋` with `-s = -√(β (ρ - 1))`. -/
noncomputable def eqEminus (ρ β : ℝ) : Fin 6 → ℝ :=
  eqEpm ρ (-Real.sqrt (β * (ρ - 1)))

/-- Definitional unfolding of `eqEplus`. -/
theorem eqEplus_def (ρ β : ℝ) :
    eqEplus ρ β = eqEpm ρ (Real.sqrt (β * (ρ - 1))) := rfl

/-- Definitional unfolding of `eqEminus`. -/
theorem eqEminus_def (ρ β : ℝ) :
    eqEminus ρ β = eqEpm ρ (-Real.sqrt (β * (ρ - 1))) := rfl

/-- `E₀ = 0` is always an equilibrium of `coupledLorenzField`. -/
theorem coupledLorenzField_eqE0 (σ ρ β α₁ α₂ : ℝ) :
    coupledLorenzField σ ρ β α₁ α₂ eqE0 = 0 := by
  ext i; fin_cases i <;> simp [eqE0]

/-- `eqEpm ρ s` is an equilibrium of `coupledLorenzField σ ρ β α₁ α₂` whenever
`s ^ 2 = β * (ρ - 1)`. -/
theorem coupledLorenzField_eqEpm_of_sq_eq {σ ρ β α₁ α₂ s : ℝ}
    (hs : s ^ 2 = β * (ρ - 1)) :
    coupledLorenzField σ ρ β α₁ α₂ (eqEpm ρ s) = 0 := by
  ext i
  fin_cases i <;> simp <;> nlinarith [hs]

/-- `E₊` is an equilibrium when `0 ≤ β * (ρ - 1)`. -/
theorem coupledLorenzField_eqEplus {σ ρ β α₁ α₂ : ℝ} (h : 0 ≤ β * (ρ - 1)) :
    coupledLorenzField σ ρ β α₁ α₂ (eqEplus ρ β) = 0 :=
  coupledLorenzField_eqEpm_of_sq_eq (Real.sq_sqrt h)

/-- `E₋` is an equilibrium when `0 ≤ β * (ρ - 1)`. -/
theorem coupledLorenzField_eqEminus {σ ρ β α₁ α₂ : ℝ} (h : 0 ≤ β * (ρ - 1)) :
    coupledLorenzField σ ρ β α₁ α₂ (eqEminus ρ β) = 0 :=
  coupledLorenzField_eqEpm_of_sq_eq (by rw [neg_sq, Real.sq_sqrt h])

/-- **Equilibrium counterexample (asymmetric coupling)**: at classical Lorenz parameters with
`α₁ = 0` and `α₂ = 1`, the system admits a non-synchronous equilibrium
`X* = (0, 0, 0, √86, (11/10)√86, 129/5)` distinct from `E₀` and `E_±`. -/
theorem exists_nonsync_equilibrium_asymmetric :
    ∃ X : Fin 6 → ℝ,
      coupledLorenzField classicalSigma classicalRho classicalBeta 0 1 X = 0 ∧
      X 0 ≠ X 3 ∧ X ∉ syncManifold ∧
      X ≠ eqE0 ∧ ∀ s : ℝ, X ≠ eqEpm classicalRho s := by
  let u : ℝ := Real.sqrt 86
  let X : Fin 6 → ℝ := ![0, 0, 0, u, (11 / 10 : ℝ) * u, 129 / 5]
  have hu2 : u ^ 2 = 86 := Real.sq_sqrt (by norm_num)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by norm_num)
  have hF : coupledLorenzField classicalSigma classicalRho classicalBeta 0 1 X = 0 := by
    ext i
    fin_cases i <;>
      simp [X, classicalSigma_def, classicalRho_def, classicalBeta_def] <;>
      nlinarith [hu2]
  have h03 : X 0 ≠ X 3 := by
    change (0 : ℝ) ≠ u
    exact hu_pos.ne
  refine ⟨X, hF, h03, fun h ↦ h03 h.1, fun h ↦ h03 ?_, fun s h ↦ h03 ?_⟩
  · have h3 := congrFun h 3
    have h0 := congrFun h 0
    simp [eqE0] at h0 h3
    linarith
  · have h3 := congrFun h 3
    have h0 := congrFun h 0
    simp at h0 h3
    linarith

/-- **Equilibrium counterexample (symmetric coupling)**: at classical Lorenz parameters with
`α₁ = α₂ = 1`, the system admits an anti-symmetric non-synchronous equilibrium
`X* = (x, (6/5)x, 122/5, -x, -(6/5)x, 122/5)` with `x = √(488/9)` distinct from `E₀` and `E_±`. -/
theorem exists_nonsync_equilibrium_symmetric :
    ∃ X : Fin 6 → ℝ,
      coupledLorenzField classicalSigma classicalRho classicalBeta 1 1 X = 0 ∧
      X 0 ≠ X 3 ∧ X ∉ syncManifold ∧
      X ≠ eqE0 ∧ ∀ s : ℝ, X ≠ eqEpm classicalRho s := by
  let x : ℝ := Real.sqrt (488 / 9)
  let X : Fin 6 → ℝ := ![x, (6 / 5 : ℝ) * x, 122 / 5, -x, -(6 / 5 : ℝ) * x, 122 / 5]
  have hx2 : x ^ 2 = 488 / 9 := Real.sq_sqrt (by norm_num)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (by norm_num)
  have hF : coupledLorenzField classicalSigma classicalRho classicalBeta 1 1 X = 0 := by
    ext i
    fin_cases i <;>
      simp [X, classicalSigma_def, classicalRho_def, classicalBeta_def] <;>
      nlinarith [hx2]
  have h03 : X 0 ≠ X 3 := by
    change x ≠ -x
    linarith
  refine ⟨X, hF, h03, fun h ↦ h03 h.1, fun h ↦ h03 ?_, fun s h ↦ h03 ?_⟩
  · have h0 := congrFun h 0
    have h3 := congrFun h 3
    simp [eqE0] at h0 h3
    linarith
  · have h0 := congrFun h 0
    have h3 := congrFun h 3
    simp at h0 h3
    linarith

/-- **Repaired synchronous equilibrium classification**: for `σ ≠ 0`, `0 < β`, and `1 ≤ ρ`, a
state `X ∈ syncManifold` is an equilibrium of `coupledLorenzField σ ρ β α₁ α₂` if and only if
`X = eqE0`, `X = eqEplus ρ β`, or `X = eqEminus ρ β`. -/
theorem eq_synchronous_equilibrium_iff {σ ρ β α₁ α₂ : ℝ}
    (hσ : σ ≠ 0) (hβ : 0 < β) (hρ : 1 ≤ ρ)
    {X : Fin 6 → ℝ} (hsync : X ∈ syncManifold) :
    coupledLorenzField σ ρ β α₁ α₂ X = 0 ↔
      X = eqE0 ∨ X = eqEplus ρ β ∨ X = eqEminus ρ β := by
  have hbr : 0 ≤ β * (ρ - 1) := mul_nonneg hβ.le (sub_nonneg.mpr hρ)
  constructor
  · intro hF
    obtain ⟨h03, h14, h25⟩ := hsync
    have hf0 : σ * (X 1 - X 0) = 0 := by
      have := congrFun hF 0
      simpa [h03] using this
    have hf1 : X 0 * (ρ - X 2) - X 1 = 0 := by
      have := congrFun hF 1
      simpa [h14] using this
    have hf2 : X 0 * X 1 - β * X 2 = 0 := by
      have := congrFun hF 2
      simpa [h25] using this
    have h01 : X 0 = X 1 := by
      have := (mul_eq_zero.mp hf0).resolve_left hσ
      linarith
    have hprod : X 0 * (ρ - 1 - X 2) = 0 := by
      rw [← h01] at hf1
      linarith
    rcases mul_eq_zero.mp hprod with hx0 | hz2
    · left
      have hx1 : X 1 = 0 := by linarith
      have hx2 : X 2 = 0 := by
        have : β * X 2 = 0 := by nlinarith
        exact (mul_eq_zero.mp this).resolve_left hβ.ne'
      ext i; fin_cases i <;> simp [eqE0, hx0, hx1, hx2, ← h03, ← h14, ← h25]
    · right
      have hx2 : X 2 = ρ - 1 := by linarith
      have hsq : X 0 ^ 2 = Real.sqrt (β * (ρ - 1)) ^ 2 := by
        rw [← h01, hx2] at hf2
        rw [Real.sq_sqrt hbr, sq]
        linarith
      have hfac : (X 0 - Real.sqrt (β * (ρ - 1))) * (X 0 + Real.sqrt (β * (ρ - 1))) = 0 := by
        linarith
      rcases mul_eq_zero.mp hfac with hm | hp
      · left
        have hs : X 0 = Real.sqrt (β * (ρ - 1)) := sub_eq_zero.mp hm
        ext i; fin_cases i <;>
          simp [eqEplus, hs, ← h01, hx2, ← h03, ← h14, ← h25]
      · right
        have hs : X 0 = -Real.sqrt (β * (ρ - 1)) := eq_neg_of_add_eq_zero_left hp
        ext i; fin_cases i <;>
          simp [eqEminus, hs, ← h01, hx2, ← h03, ← h14, ← h25]
  · rintro (rfl | rfl | rfl)
    · exact coupledLorenzField_eqE0 σ ρ β α₁ α₂
    · exact coupledLorenzField_eqEplus hbr
    · exact coupledLorenzField_eqEminus hbr

/-- Jacobian matrix `J_coupled(E₀)` of `coupledLorenzField` at the origin `E₀`. -/
def jacobianE0 (σ ρ β α₁ α₂ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -σ - α₁
    | 0, 1 => σ
    | 0, 3 => α₁
    | 1, 0 => ρ
    | 1, 1 => -1 - α₁
    | 1, 4 => α₁
    | 2, 2 => -β - α₁
    | 2, 5 => α₁
    | 3, 0 => α₂
    | 3, 3 => -σ - α₂
    | 3, 4 => σ
    | 4, 1 => α₂
    | 4, 3 => ρ
    | 4, 4 => -1 - α₂
    | 5, 2 => α₂
    | 5, 5 => -β - α₂
    | _, _ => 0

/-- Definitional unfolding of `jacobianE0`. -/
theorem jacobianE0_def (σ ρ β α₁ α₂ : ℝ) :
    jacobianE0 σ ρ β α₁ α₂ =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => -σ - α₁
        | 0, 1 => σ
        | 0, 3 => α₁
        | 1, 0 => ρ
        | 1, 1 => -1 - α₁
        | 1, 4 => α₁
        | 2, 2 => -β - α₁
        | 2, 5 => α₁
        | 3, 0 => α₂
        | 3, 3 => -σ - α₂
        | 3, 4 => σ
        | 4, 1 => α₂
        | 4, 3 => ρ
        | 4, 4 => -1 - α₂
        | 5, 2 => α₂
        | 5, 5 => -β - α₂
        | _, _ => 0 := rfl

/-- Jacobian matrix `J_coupled(E_±)` of `coupledLorenzField` at `eqEpm ρ s`. -/
def jacobianEpm (σ β α₁ α₂ s : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -σ - α₁
    | 0, 1 => σ
    | 0, 3 => α₁
    | 1, 0 => 1
    | 1, 1 => -1 - α₁
    | 1, 2 => -s
    | 1, 4 => α₁
    | 2, 0 => s
    | 2, 1 => s
    | 2, 2 => -β - α₁
    | 2, 5 => α₁
    | 3, 0 => α₂
    | 3, 3 => -σ - α₂
    | 3, 4 => σ
    | 4, 1 => α₂
    | 4, 3 => 1
    | 4, 4 => -1 - α₂
    | 4, 5 => -s
    | 5, 2 => α₂
    | 5, 3 => s
    | 5, 4 => s
    | 5, 5 => -β - α₂
    | _, _ => 0

/-- Definitional unfolding of `jacobianEpm`. -/
theorem jacobianEpm_def (σ β α₁ α₂ s : ℝ) :
    jacobianEpm σ β α₁ α₂ s =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => -σ - α₁
        | 0, 1 => σ
        | 0, 3 => α₁
        | 1, 0 => 1
        | 1, 1 => -1 - α₁
        | 1, 2 => -s
        | 1, 4 => α₁
        | 2, 0 => s
        | 2, 1 => s
        | 2, 2 => -β - α₁
        | 2, 5 => α₁
        | 3, 0 => α₂
        | 3, 3 => -σ - α₂
        | 3, 4 => σ
        | 4, 1 => α₂
        | 4, 3 => 1
        | 4, 4 => -1 - α₂
        | 4, 5 => -s
        | 5, 2 => α₂
        | 5, 3 => s
        | 5, 4 => s
        | 5, 5 => -β - α₂
        | _, _ => 0 := rfl

private lemma coupledLorenzJacobian_eqE0 (σ ρ β α₁ α₂ : ℝ) :
    coupledLorenzJacobian σ ρ β α₁ α₂ eqE0 = jacobianE0 σ ρ β α₁ α₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coupledLorenzJacobian, jacobianE0, eqE0]

private lemma coupledLorenzJacobian_eqEpm (σ ρ β α₁ α₂ s : ℝ) :
    coupledLorenzJacobian σ ρ β α₁ α₂ (eqEpm ρ s) = jacobianEpm σ β α₁ α₂ s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coupledLorenzJacobian, jacobianEpm]

/-- Exact Fréchet derivative of `coupledLorenzField` at `E₀`. -/
theorem hasFDerivAt_coupledLorenzField_eqE0 (σ ρ β α₁ α₂ : ℝ) :
    HasFDerivAt (coupledLorenzField σ ρ β α₁ α₂)
      (LinearMap.toContinuousLinearMap (jacobianE0 σ ρ β α₁ α₂).mulVecLin) eqE0 := by
  rw [← coupledLorenzJacobian_eqE0]
  exact hasFDerivAt_coupledLorenzField σ ρ β α₁ α₂ eqE0

/-- The coordinate Jacobian matrix at `E₀` equals `jacobianE0`. -/
theorem coordJacobianMatrix_coupledLorenzField_eqE0 (σ ρ β α₁ α₂ : ℝ) :
    Dynamics.coordJacobianMatrix (coupledLorenzField σ ρ β α₁ α₂) eqE0 =
      jacobianE0 σ ρ β α₁ α₂ := by
  rw [coordJacobianMatrix_coupledLorenzField, coupledLorenzJacobian_eqE0]

/-- Exact Fréchet derivative of `coupledLorenzField` at `eqEpm ρ s`. -/
theorem hasFDerivAt_coupledLorenzField_eqEpm (σ ρ β α₁ α₂ s : ℝ) :
    HasFDerivAt (coupledLorenzField σ ρ β α₁ α₂)
      (LinearMap.toContinuousLinearMap (jacobianEpm σ β α₁ α₂ s).mulVecLin) (eqEpm ρ s) := by
  rw [← coupledLorenzJacobian_eqEpm σ ρ β α₁ α₂ s]
  exact hasFDerivAt_coupledLorenzField σ ρ β α₁ α₂ (eqEpm ρ s)

/-- The coordinate Jacobian matrix at `eqEpm ρ s` equals `jacobianEpm`. -/
theorem coordJacobianMatrix_coupledLorenzField_eqEpm (σ ρ β α₁ α₂ s : ℝ) :
    Dynamics.coordJacobianMatrix (coupledLorenzField σ ρ β α₁ α₂) (eqEpm ρ s) =
      jacobianEpm σ β α₁ α₂ s := by
  rw [coordJacobianMatrix_coupledLorenzField, coupledLorenzJacobian_eqEpm]

/-- Numerical accuracy of `√72 ≈ 8.4853` to within `10⁻⁴`. -/
theorem abs_sqrt_72_lt : |Real.sqrt 72 - 8.4853| < 1e-4 := by
  have hlo : (8.4852 : ℝ) < Real.sqrt 72 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 72 < (8.4854 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Numerical accuracy of the classical equilibrium coordinate
`√((8/3)(28 - 1)) = √72 ≈ 8.4853`. -/
theorem abs_sqrt_72_sub_approx :
    |Real.sqrt (classicalBeta * (classicalRho - 1)) - 8.4853| < 1e-4 := by
  have heq : classicalBeta * (classicalRho - 1) = 72 := by
    rw [classicalBeta_def, classicalRho_def]; norm_num
  rw [heq]
  exact abs_sqrt_72_lt

/-- **Local exponential stability at `E₀`**: whenever `jacobianE0 σ ρ β α₁ α₂` is Hurwitz stable,
solutions of the coupled 6D Lorenz ODE starting sufficiently close to `E₀` stay in any prescribed
`r`-ball and decay exponentially to `E₀`. -/
theorem exists_ball_localExpDecay_eqE0_of_isHurwitzStable {σ ρ β α₁ α₂ r : ℝ}
    (hr : 0 < r) (hJ : (jacobianE0 σ ρ β α₁ α₂).IsHurwitzStable) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ γ : ℝ → Fin 6 → ℝ, ContinuousOn γ (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt γ (coupledLorenzField σ ρ β α₁ α₂ (γ t)) (Ici 0) t) →
        ‖γ 0 - eqE0‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖γ t - eqE0‖ < r ∧
          ‖γ t - eqE0‖ ≤ K * Real.exp (-α * t) * ‖γ 0 - eqE0‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    (coupledLorenzField_eqE0 σ ρ β α₁ α₂)
    (hasFDerivAt_coupledLorenzField_eqE0 σ ρ β α₁ α₂) hJ

/-- **Local exponential stability at `E_±`**: whenever `s ^ 2 = β * (ρ - 1)` and
`jacobianEpm σ β α₁ α₂ s` is Hurwitz stable, solutions starting sufficiently close to `eqEpm ρ s`
stay in any prescribed `r`-ball and decay exponentially to `eqEpm ρ s`. -/
theorem exists_ball_localExpDecay_eqEpm_of_isHurwitzStable {σ ρ β α₁ α₂ s r : ℝ}
    (hr : 0 < r) (hs : s ^ 2 = β * (ρ - 1))
    (hJ : (jacobianEpm σ β α₁ α₂ s).IsHurwitzStable) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ γ : ℝ → Fin 6 → ℝ, ContinuousOn γ (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt γ (coupledLorenzField σ ρ β α₁ α₂ (γ t)) (Ici 0) t) →
        ‖γ 0 - eqEpm ρ s‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖γ t - eqEpm ρ s‖ < r ∧
          ‖γ t - eqEpm ρ s‖ ≤ K * Real.exp (-α * t) * ‖γ 0 - eqEpm ρ s‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    (coupledLorenzField_eqEpm_of_sq_eq hs)
    (hasFDerivAt_coupledLorenzField_eqEpm σ ρ β α₁ α₂ s) hJ

/-- **Non-vacuity witness for `jacobianE0` stability**: at `σ = 2, ρ = 1/4, β = 1, α₁ = α₂ = 1/2`,
`jacobianE0` satisfies the weighted row Gershgorin Hurwitz criterion with weights
`![2, 1, 1, 2, 1, 1]` and is therefore Hurwitz stable. -/
theorem isHurwitzStable_jacobianE0_witness :
    (jacobianE0 2 (1 / 4) 1 (1 / 2) (1 / 2)).IsHurwitzStable := by
  refine Matrix.isHurwitzStable_of_weighted_add_offDiagRowSum_neg
    (d := ![2, 1, 1, 2, 1, 1]) (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ ?_)
  fin_cases i <;>
    simp [jacobianE0, Fin.sum_univ_six, Finset.sum_erase_eq_sub] <;>
    norm_num

/-- **Non-vacuity witness for `jacobianEpm` stability**: at `σ = 1, ρ = 5, β = 1, α₁ = α₂ = 0,
s = 2`, `jacobianEpm` is block-diagonal with characteristic polynomial
`((X + 2) * (X^2 + X + 4))^2` and is therefore Hurwitz stable. -/
theorem isHurwitzStable_jacobianEpm_witness :
    (jacobianEpm 1 1 0 0 2).IsHurwitzStable := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -1
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => -1
    | 1, 2 => -2
    | 2, 0 => 2
    | 2, 1 => 2
    | 2, 2 => -1
    | _, _ => 0
  let e : Fin 6 ≃ Fin 3 ⊕ Fin 3 :=
    { toFun := fun i ↦ if h : i.1 < 3 then Sum.inl ⟨i.1, h⟩ else
        Sum.inr ⟨i.1 - 3, by omega⟩
      invFun := fun x ↦ match x with
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr i => ⟨i.1 + 3, by omega⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl }
  have hre : (jacobianEpm 1 1 0 0 2).reindex e e = Matrix.fromBlocks A 0 0 A := by
    ext x y
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks,
        Matrix.of_apply, Equiv.coe_fn_symm_mk, e, jacobianEpm, A, Matrix.zero_apply] <;>
      norm_num
  have hchar : (jacobianEpm 1 1 0 0 2).charpoly = A.charpoly * A.charpoly := by
    rw [← Matrix.charpoly_reindex e (jacobianEpm 1 1 0 0 2), hre,
      Matrix.charpoly_fromBlocks_zero₁₂]
  have hA : A.charpoly = (Polynomial.X + Polynomial.C 2) *
      (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C 4) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [A, Polynomial.C_neg, map_ofNat, map_one]
    ring
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [hchar, map_mul, mul_self_eq_zero, hA, map_mul, mul_eq_zero] at hz
  rcases hz with hlin | hquad
  · simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hlin
    have hre_z : z.re = -2 := by
      have := congrArg Complex.re (eq_neg_of_add_eq_zero_left hlin)
      simpa using this
    linarith
  · simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap] at hquad
    rw [sq] at hquad
    have him' : z.im * (2 * z.re + 1) = 0 := by
      have him := congrArg Complex.im hquad
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.zero_im,
        add_zero] at him
      linarith
    have hre' : z.re * z.re - z.im * z.im + z.re + 4 = 0 := by
      have hre0 := congrArg Complex.re hquad
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.zero_re] at hre0
      linarith
    rcases mul_eq_zero.mp him' with hz_im | hz_re
    · rw [hz_im] at hre'
      nlinarith
    · linarith

end Papers.arxiv_2609_23276
