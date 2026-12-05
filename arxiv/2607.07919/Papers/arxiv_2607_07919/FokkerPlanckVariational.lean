module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Wang, Chun Liu, Wenrui Hao, "Learning
   the Energy Landscapes of Dynamical Systems via Energetic Variational Optimal Transport under
   Data Quantity--Quality Trade-offs", arXiv:2607.07919, https://arxiv.org/abs/2607.07919.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07919.EnergeticVariational
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fokker--Planck Variational Structure, Energy Dissipation, and Multi-Trajectory Identifiability

This module formalizes Section 2.3 (lines 229--272) and the continuous data-quantity vs.
data-quality identifiability principle of Sections 3.1--3.2 (lines 314--410) of
`arXiv:2607.07919` (`v1`).

## Main declarations

* `Papers.arxiv_2607_07919.IsClassicalFokkerPlanckSolution` and
  `Papers.arxiv_2607_07919.fluctuationDissipationDrift`: Fokker--Planck partial differential
  equation `\label{eq:10}` and fluctuation--dissipation drift `a(x) = -(1 / 2) σ²(x) ∇ψ(x)`.
* `Papers.arxiv_2607_07919.fpFreeEnergy`, `Papers.arxiv_2607_07919.fpActionPotential`,
  `Papers.arxiv_2607_07919.fpDissipation`, `Papers.arxiv_2607_07919.fpConservativeForce`,
  `Papers.arxiv_2607_07919.fpDissipativeForce`,
  `Papers.arxiv_2607_07919.fpTransportVelocity`,
  `Papers.arxiv_2607_07919.fpConservativeForce_add_fpDissipativeForce_eq_zero_iff`, and
  `Papers.arxiv_2607_07919.isClassicalContinuitySolution_iff_fokkerPlanck`: variational
  free-energy/dissipation functionals, force-balance velocity law `\label{eq:5}`, and equivalence
  between the continuity equation and the Fokker--Planck equation.
* `Papers.arxiv_2607_07919.hasDerivAt_fpFreeEnergy_eq_neg_dissipation` and
  `Papers.arxiv_2607_07919.fpFreeEnergy_sub_add_dissipation_eq_zero`: differential and
  time-integrated thermodynamic energy-dissipation laws on `euclideanBox a b`
  under vanishing normal boundary flux.
* `Papers.arxiv_2607_07919.fpContinuousTrajectoryLoss`,
  `Papers.arxiv_2607_07919.fpContinuousTrajectoryLoss_nonneg`,
  `Papers.arxiv_2607_07919.fpContinuousTrajectoryLoss_eq_zero_of_fokkerPlanck`, and
  `Papers.arxiv_2607_07919.eq_add_const_of_forall_fpContinuousTrajectoryLoss_eq_zero`:
  continuous trajectory `L²` loss and multi-trajectory potential identifiability up to an
  additive constant on any open connected domain covered by positive-density trajectories.
* `Papers.arxiv_2607_07919.neumannCosineDensity` and
  `Papers.arxiv_2607_07919.nonvacuity_neumannCosineIdentifiability`: explicit 1D Neumann
  cosine relaxation witness on `[0, 1]`.

## Source correspondence

* Fokker--Planck PDE `\label{eq:10}` and fluctuation--dissipation drift (`arXiv:2607.07919`,
  `ws-m3as.tex`, Section 2.3, lines 230--235): `IsClassicalFokkerPlanckSolution`,
  `fluctuationDissipationDrift`.
* Variational free energy, action potential, dissipation, force balance, and velocity law
  `\label{eq:5}` (`arXiv:2607.07919`, `ws-m3as.tex`, Section 2.3, lines 236--254):
  `fpFreeEnergy`, `fpActionPotential`, `fpDissipation`, `fpConservativeForce`,
  `fpDissipativeForce`, `fpTransportVelocity`,
  `fpConservativeForce_add_fpDissipativeForce_eq_zero_iff`, `density_smul_fpTransportVelocity`,
  `isClassicalContinuitySolution_iff_fokkerPlanck`.
* Energy-dissipation law `\label{eq:6}` (`arXiv:2607.07919`, `ws-m3as.tex`, Section 2.3,
  lines 255--263): `hasDerivAt_fpFreeEnergy_eq_neg_dissipation`,
  `fpFreeEnergy_sub_add_dissipation_eq_zero`.
* Continuous trajectory `L²` loss and multi-trajectory identifiability (`arXiv:2607.07919`,
  `ws-m3as.tex`, Section 2.3 lines 268--272 and Sections 3.1--3.2 lines 314--410):
  `fpContinuousTrajectoryLoss`, `fpContinuousTrajectoryLoss_nonneg`,
  `fpContinuousTrajectoryLoss_eq_zero_of_fokkerPlanck`,
  `gradient_eq_of_forall_fpContinuousTrajectoryLoss_eq_zero`,
  `eq_add_const_of_forall_fpContinuousTrajectoryLoss_eq_zero`.
* 1D Neumann cosine relaxation non-vacuity witness: `neumannCosineDensity`,
  `neumannCosineDensity_pos`, `gradient_neumannCosineDensity`, `neumannCosine_no_flux`,
  `isClassicalFokkerPlanckSolution_neumannCosineDensity`,
  `fpContinuousTrajectoryLoss_neumannCosineDensity_eq_zero`,
  `nonvacuity_neumannCosineIdentifiability`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07919

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Interval Matrix

/-! ### 1. Fokker--Planck Equation and Fluctuation--Dissipation Drift -/

section FokkerPlanckEquation

variable {d : ℕ}

/-- Classical pointwise solution of the Fokker--Planck equation
`∂_t ρ + ∇ · (a(x) ρ) = (1 / 2) ∇ · (σ²(x) ∇ρ)` on `Ω × I`. -/
def IsClassicalFokkerPlanckSolution
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    deriv (fun s ↦ ρ x s) t + euclideanDiv (fun y ↦ ρ y t • a y) x =
      (1 / 2) * euclideanDiv (fun y ↦ σ y ^ 2 • gradient (fun z ↦ ρ z t) y) x

/-- Definitional expansion of `IsClassicalFokkerPlanckSolution`. -/
theorem isClassicalFokkerPlanckSolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsClassicalFokkerPlanckSolution Ω I a σ ρ =
      (∀ x ∈ Ω, ∀ t ∈ I,
        deriv (fun s ↦ ρ x s) t + euclideanDiv (fun y ↦ ρ y t • a y) x =
          (1 / 2) * euclideanDiv (fun y ↦ σ y ^ 2 • gradient (fun z ↦ ρ z t) y) x) := by rfl

@[simp, grind =]
theorem isClassicalFokkerPlanckSolution_iff
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {I : Set ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsClassicalFokkerPlanckSolution Ω I a σ ρ ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        deriv (fun s ↦ ρ x s) t + euclideanDiv (fun y ↦ ρ y t • a y) x =
          (1 / 2) * euclideanDiv (fun y ↦ σ y ^ 2 • gradient (fun z ↦ ρ z t) y) x := Iff.rfl

/-- Fluctuation--dissipation drift `a(x) = -((1 / 2) * σ(x)²) • ∇ψ(x)` induced by noise intensity
`σ` and potential landscape `ψ`. -/
noncomputable def fluctuationDissipationDrift
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -((1 / 2) * σ x ^ 2) • gradient ψ x

/-- Definitional expansion of `fluctuationDissipationDrift`. -/
theorem fluctuationDissipationDrift_def
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fluctuationDissipationDrift σ ψ x = -((1 / 2) * σ x ^ 2) • gradient ψ x := by rfl

@[simp, grind =]
theorem fluctuationDissipationDrift_zero_noise
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fluctuationDissipationDrift 0 ψ x = 0 := by simp [fluctuationDissipationDrift_def]

@[simp, grind =]
theorem fluctuationDissipationDrift_zero_potential
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fluctuationDissipationDrift σ 0 x = 0 := by
  have hgrad : gradient (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := gradient_fun_const' 0
  simp [fluctuationDissipationDrift_def, hgrad]

end FokkerPlanckEquation

/-! ### 2. Variational Free Energy, Dissipation, Force Balance, and Velocity Law -/

section FokkerPlanckVariationalModel

variable {d : ℕ}

/-- Fokker--Planck free energy `ℱ(ρ, ψ) = ∫_Ω (ρ(y) ln ρ(y) + ψ(y) ρ(y)) dy`. -/
noncomputable def fpFreeEnergy
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ y in Ω, (ρ y * Real.log (ρ y) + ψ y * ρ y)

/-- Definitional expansion of `fpFreeEnergy`. -/
theorem fpFreeEnergy_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fpFreeEnergy Ω ψ ρ = ∫ y in Ω, (ρ y * Real.log (ρ y) + ψ y * ρ y) := by rfl

@[simp, grind =]
theorem fpFreeEnergy_zero_density
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fpFreeEnergy Ω ψ 0 = 0 := by simp [fpFreeEnergy_def]

/-- Action potential `ϕ(x, t) = -ln ρ(x, t) - ψ(x)` associated with the Fokker--Planck
variational formulation. -/
noncomputable def fpActionPotential
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  -Real.log (ρ x t) - ψ x

/-- Definitional expansion of `fpActionPotential`. -/
theorem fpActionPotential_def
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fpActionPotential ρ ψ x t = -Real.log (ρ x t) - ψ x := by rfl

/-- Spatial gradient of `fpActionPotential`: `∇_y ϕ(y, t) = -∇_y ln ρ(y, t) - ∇ψ(y)` at points
where `y ↦ ln ρ(y, t)` and `ψ` are differentiable. -/
theorem gradient_fpActionPotential
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hlog_diff : DifferentiableAt ℝ (fun y ↦ Real.log (ρ y t)) x)
    (hψ_diff : DifferentiableAt ℝ ψ x) :
    gradient (fun y ↦ fpActionPotential ρ ψ y t) x =
      -gradient (fun y ↦ Real.log (ρ y t)) x - gradient ψ x := by
  ext j
  have hf : fderiv ℝ (fun y ↦ -Real.log (ρ y t) - ψ y) x =
      -fderiv ℝ (fun y ↦ Real.log (ρ y t)) x - fderiv ℝ ψ x :=
    fderiv_sub hlog_diff.neg hψ_diff |>.trans (by rw [fderiv_neg])
  simp [fpActionPotential_def, gradient, hf]

/-- Instantaneous Fokker--Planck energy dissipation
`𝒟(u, ρ) = (1 / 2) * ∫_Ω (ρ(y) / (σ(y)² / 2)) ‖u(y)‖² dy`. -/
noncomputable def fpDissipation
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2) * ∫ y in Ω, (ρ y / (σ y ^ 2 / 2)) * ‖u y‖ ^ 2

/-- Definitional expansion of `fpDissipation`. -/
theorem fpDissipation_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fpDissipation Ω σ u ρ = (1 / 2) * ∫ y in Ω, (ρ y / (σ y ^ 2 / 2)) * ‖u y‖ ^ 2 := by rfl

@[simp, grind =]
theorem fpDissipation_zero_velocity
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fpDissipation Ω σ 0 ρ = 0 := by simp [fpDissipation_def]

@[simp, grind =]
theorem fpDissipation_zero_density
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    fpDissipation Ω σ u 0 = 0 := by simp [fpDissipation_def]

/-- Nonnegativity of `fpDissipation` whenever `0 ≤ ρ` on measurable `Ω`. -/
theorem fpDissipation_nonneg
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ∀ y ∈ Ω, 0 ≤ ρ y) :
    0 ≤ fpDissipation Ω σ u ρ := by
  rw [fpDissipation_def]
  exact mul_nonneg (by positivity)
    (setIntegral_nonneg hΩ fun y hy ↦
      mul_nonneg (div_nonneg (hρ y hy) (by positivity)) (sq_nonneg _))

/-- Conservative force `force_conservative = ∇ρ + ρ ∇ψ` from the Fokker--Planck free-energy
variation. -/
noncomputable def fpConservativeForce
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun y ↦ ρ y t) x + ρ x t • gradient ψ x

/-- Definitional expansion of `fpConservativeForce`. -/
theorem fpConservativeForce_def
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fpConservativeForce ρ ψ x t = gradient (fun y ↦ ρ y t) x + ρ x t • gradient ψ x := by rfl

/-- Dissipative force `force_dissipative = (ρ / (σ² / 2)) • u` from the Fokker--Planck
dissipation variation. -/
noncomputable def fpDissipativeForce
    (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (ρ x t / (σ x ^ 2 / 2)) • u x t

/-- Definitional expansion of `fpDissipativeForce`. -/
theorem fpDissipativeForce_def
    (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fpDissipativeForce σ u ρ x t = (ρ x t / (σ x ^ 2 / 2)) • u x t := by rfl

@[simp, grind =]
theorem fpDissipativeForce_zero_velocity
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fpDissipativeForce σ 0 ρ x t = 0 := by simp [fpDissipativeForce_def]

@[simp, grind =]
theorem fpDissipativeForce_zero_density
    (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fpDissipativeForce σ u 0 x t = 0 := by simp [fpDissipativeForce_def]

/-- Fokker--Planck transport velocity
`u(x, t) = -(σ(x)² / 2) • ∇ ln ρ(x, t) - (σ(x)² / 2) • ∇ψ(x)`. -/
noncomputable def fpTransportVelocity
    (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  -(σ x ^ 2 / 2) • gradient (fun y ↦ Real.log (ρ y t)) x - (σ x ^ 2 / 2) • gradient ψ x

/-- Definitional expansion of `fpTransportVelocity`. -/
theorem fpTransportVelocity_def
    (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fpTransportVelocity σ ρ ψ x t =
      -(σ x ^ 2 / 2) • gradient (fun y ↦ Real.log (ρ y t)) x -
        (σ x ^ 2 / 2) • gradient ψ x := by rfl

@[simp, grind =]
theorem fpTransportVelocity_zero_noise
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fpTransportVelocity 0 ρ ψ x t = 0 := by simp [fpTransportVelocity_def]

/-- Logarithmic gradient identity `∇_y ln ρ(y, t) = (1 / ρ(x, t)) • ∇_y ρ(y, t)` at points where
`ρ(x, t) ≠ 0` and `y ↦ ρ(y, t)` is differentiable. -/
theorem gradient_log_density
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hρ_ne : ρ x t ≠ 0) (hρ_diff : DifferentiableAt ℝ (fun y ↦ ρ y t) x) :
    gradient (fun y ↦ Real.log (ρ y t)) x = (1 / ρ x t) • gradient (fun y ↦ ρ y t) x := by
  have hcomp : HasFDerivAt (Real.log ∘ fun y ↦ ρ y t)
      ((ρ x t)⁻¹ • fderiv ℝ (fun y ↦ ρ y t) x) x :=
    (Real.hasDerivAt_log hρ_ne).comp_hasFDerivAt x hρ_diff.hasFDerivAt
  have hfd : fderiv ℝ (fun y ↦ Real.log (ρ y t)) x = (ρ x t)⁻¹ • fderiv ℝ (fun y ↦ ρ y t) x :=
    hcomp.fderiv
  ext j
  simp [gradient, hfd, one_div]

/-- **Force-balance velocity law**: whenever `0 < ρ(x, t)`, `y ↦ ρ(y, t)` is
differentiable at `x`, and `σ(x) ≠ 0`, `force_conservative + force_dissipative = 0` holds if and
only if `u(x, t) = fpTransportVelocity σ ρ ψ x t`. -/
theorem fpConservativeForce_add_fpDissipativeForce_eq_zero_iff
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hρ_pos : 0 < ρ x t) (hρ_diff : DifferentiableAt ℝ (fun y ↦ ρ y t) x) (hσ : σ x ≠ 0) :
    fpConservativeForce ρ ψ x t + fpDissipativeForce σ u ρ x t = 0 ↔
      u x t = fpTransportVelocity σ ρ ψ x t := by
  have hρ_ne : ρ x t ≠ 0 := hρ_pos.ne'
  have hσ2_ne : σ x ^ 2 / 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hσ) two_ne_zero
  rw [fpConservativeForce_def, fpDissipativeForce_def, fpTransportVelocity_def,
    gradient_log_density hρ_ne hρ_diff, add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    have h1 : u x t = -(((σ x ^ 2 / 2) / ρ x t) • (-((ρ x t / (σ x ^ 2 / 2)) • u x t))) := by
      ext j; simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hρ_ne, hσ2_ne]
    rw [h1, ← h]
    ext j; simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hρ_ne, hσ2_ne]; ring
  · intro h
    rw [h]
    ext j; simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hρ_ne, hσ2_ne]; ring

/-- Probability flux decomposition under `fpTransportVelocity`:
`ρ(x, t) • u(x, t) = ρ(x, t) • a(x) - ((1 / 2) * σ(x)²) • ∇ρ(x, t)`. -/
theorem density_smul_fpTransportVelocity
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hρ_pos : 0 < ρ x t) (hρ_diff : DifferentiableAt ℝ (fun y ↦ ρ y t) x) :
    ρ x t • fpTransportVelocity σ ρ ψ x t =
      ρ x t • fluctuationDissipationDrift σ ψ x -
        ((1 / 2) * σ x ^ 2) • gradient (fun y ↦ ρ y t) x := by
  have hρ_ne : ρ x t ≠ 0 := hρ_pos.ne'
  rw [fpTransportVelocity_def, fluctuationDissipationDrift_def, gradient_log_density hρ_ne hρ_diff]
  ext j; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hρ_ne]; ring

private lemma differentiable_gradient_of_contDiff2
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (gradient f) := by
  have hfd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.differentiable
    one_ne_zero).comp hfd

/-- **Equivalence of the continuity equation and the Fokker--Planck PDE** on
open `Ω` under `fpTransportVelocity`. -/
theorem isClassicalContinuitySolution_iff_fokkerPlanck
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {I : Set ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_pos : ∀ x ∈ Ω, ∀ t ∈ I, 0 < ρ x t)
    (hρ_c2 : ∀ t ∈ I, ContDiff ℝ 2 (fun y ↦ ρ y t))
    (hσ_c1 : ContDiff ℝ 1 σ)
    (hψ_c2 : ContDiff ℝ 2 ψ) :
    IsClassicalContinuitySolution Ω I ρ (fpTransportVelocity σ ρ ψ) ↔
      IsClassicalFokkerPlanckSolution Ω I (fluctuationDissipationDrift σ ψ) σ ρ := by
  rw [isClassicalContinuitySolution_iff, isClassicalFokkerPlanckSolution_iff]
  refine forall₂_congr fun x hx ↦ forall₂_congr fun t ht ↦ ?_
  have hev : (fun y ↦ ρ y t • fpTransportVelocity σ ρ ψ y t) =ᶠ[𝓝 x]
      fun y ↦ ρ y t • fluctuationDissipationDrift σ ψ y -
        ((1 / 2) * σ y ^ 2) • gradient (fun z ↦ ρ z t) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact density_smul_fpTransportVelocity (hρ_pos y hy t ht)
      ((hρ_c2 t ht).differentiable two_ne_zero y)
  have h1 : DifferentiableAt ℝ (fun y ↦ ρ y t) x := (hρ_c2 t ht).differentiable two_ne_zero x
  have h2 : DifferentiableAt ℝ (fun y ↦ -((1 / 2) * σ y ^ 2)) x :=
    (((hσ_c1.differentiable one_ne_zero x).pow 2).const_mul (1 / 2)).neg
  have h3 : DifferentiableAt ℝ (fun y ↦ (1 / 2) * σ y ^ 2) x :=
    ((hσ_c1.differentiable one_ne_zero x).pow 2).const_mul (1 / 2)
  have hA : DifferentiableAt ℝ (fun y ↦ ρ y t • fluctuationDissipationDrift σ ψ y) x :=
    h1.smul (h2.smul (differentiable_gradient_of_contDiff2 hψ_c2 x))
  have hB : DifferentiableAt ℝ (fun y ↦ ((1 / 2) * σ y ^ 2) • gradient (fun z ↦ ρ z t) y) x :=
    h3.smul (differentiable_gradient_of_contDiff2 (hρ_c2 t ht) x)
  rw [euclideanDiv_def, hev.fderiv_eq, ← euclideanDiv_def, euclideanDiv_fun_sub hA hB,
    show (fun y ↦ ((1 / 2) * σ y ^ 2) • gradient (fun z ↦ ρ z t) y) =
      fun y ↦ (1 / 2 : ℝ) • (σ y ^ 2 • gradient (fun z ↦ ρ z t) y) from
        funext fun y ↦ mul_smul (1 / 2 : ℝ) (σ y ^ 2) _,
    euclideanDiv_fun_const_smul]
  constructor
  · intro h; linarith
  · intro h; linarith

end FokkerPlanckVariationalModel

/-! ### 3. Thermodynamic Energy-Dissipation Law -/

section EnergyDissipationLaw

variable {d : ℕ}

private lemma continuous_gradient_of_contDiff2
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (gradient f) :=
  (differentiable_gradient_of_contDiff2 hf).continuous

private lemma continuous_euclideanDiv_of_contDiff1
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hV : ContDiff ℝ 1 V) :
    Continuous (euclideanDiv V) := by
  have hfun : euclideanDiv V =
      fun x ↦ ∑ j : Fin d, (fderiv ℝ V x (EuclideanSpace.single j 1)) j :=
    funext (euclideanDiv_eq_sum_fderiv V)
  rw [hfun]
  have hcoord (j : Fin d) :
      Continuous (fun x ↦ (fderiv ℝ V x (EuclideanSpace.single j 1)) j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      ((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  fun_prop

private lemma continuous_gradient_space_of_contDiff1
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ gradient (fun z ↦ ρ z p.2) p.1) := by
  let inl := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ gradient (fun z ↦ ρ z p.2) p.1) =
      fun p ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        ((fderiv ℝ (Function.uncurry ρ) p).comp inl) := by
    ext p j; simp [gradient, (hasFDerivAt_space_slice_of_contDiff hρ p).fderiv, inl]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
    (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) × ℝ) ℝ).flip inl).continuous.comp
      (hρ.continuous_fderiv one_ne_zero))

private lemma continuousOn_log_gradient_of_pos
    {a b : Fin d → ℝ} {t₁ t₂ r : ℝ} (ht₁₂ : t₁ ≤ t₂) (hr : 0 < r)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hρ_c1 : ContDiff ℝ 1 (Function.uncurry ρ))
    (hρ_c2_space : ∀ t ∈ Set.Ioo (t₁ - r) (t₂ + r), ContDiff ℝ 2 (fun y ↦ ρ y t))
    (hρ_pos : ∀ y ∈ euclideanBox a b, ∀ t ∈ Set.Ioo (t₁ - r) (t₂ + r), 0 < ρ y t) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      gradient (fun z ↦ Real.log (ρ z p.2)) p.1) (euclideanBox a b ×ˢ Set.uIcc t₁ t₂) := by
  have hinv : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ 1 / ρ p.1 p.2)
      (euclideanBox a b ×ˢ Set.uIcc t₁ t₂) := by
    refine continuousOn_const.div hρ_c1.continuous.continuousOn fun p hp ↦ ?_
    rw [Set.uIcc_of_le ht₁₂] at hp
    exact (hρ_pos p.1 hp.1 p.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩).ne'
  refine (hinv.smul (continuous_gradient_space_of_contDiff1 hρ_c1).continuousOn).congr ?_
  intro p hp
  rw [Set.uIcc_of_le ht₁₂] at hp
  have hp_oo : p.2 ∈ Set.Ioo (t₁ - r) (t₂ + r) := ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  exact gradient_log_density (hρ_pos p.1 hp.1 p.2 hp_oo).ne'
    ((hρ_c2_space p.2 hp_oo).differentiable two_ne_zero p.1)

private lemma continuousOn_box_integral_uIcc
    {a b : Fin d → ℝ} {t₁ t₂ : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (euclideanBox a b ×ˢ Set.uIcc t₁ t₂)) :
    ContinuousOn (fun t ↦ ∫ y in euclideanBox a b, g y t) (Set.uIcc t₁ t₂) := by
  let K := euclideanBox a b
  have hK_comp := isCompact_euclideanBox a b
  have hK_meas := measurableSet_euclideanBox a b
  obtain ⟨B, hB⟩ := (hK_comp.prod isCompact_uIcc).bddAbove_image hg.norm
  exact continuousOn_of_dominated (bound := fun _ ↦ max B 0)
    (fun t ht ↦ (hg.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hy ↦ ⟨hy, ht⟩).aestronglyMeasurable hK_meas)
    (fun t ht ↦ ae_restrict_of_forall_mem hK_meas fun y hy ↦
      (hB ⟨(y, t), ⟨hy, ht⟩, rfl⟩).trans (le_max_left B 0))
    (integrableOn_const hK_comp.measure_lt_top.ne)
    (ae_restrict_of_forall_mem hK_meas fun y hy ↦
      hg.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨hy, ht⟩)

private lemma contDiff1_fpFlux_alt
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (hρ_c2 : ContDiff ℝ 2 (fun z ↦ ρ z t))
    (hσ_c1 : ContDiff ℝ 1 σ) (hψ_c2 : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 1 (fun z ↦ ρ z t • fluctuationDissipationDrift σ ψ z -
      ((1 / 2) * σ z ^ 2) • gradient (fun w ↦ ρ w t) z) := by
  have hgrad_ψ : ContDiff ℝ 1 (gradient ψ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hψ_c2.fderiv_right (m := 1) le_rfl)
  have hgrad_ρ : ContDiff ℝ 1 (gradient (fun w ↦ ρ w t)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hρ_c2.fderiv_right (m := 1) le_rfl)
  have hσ2 : ContDiff ℝ 1 (fun z ↦ (1 / 2) * σ z ^ 2) := contDiff_const.mul (hσ_c1.pow 2)
  exact ((hρ_c2.of_le (by norm_num)).smul (hσ2.neg.smul hgrad_ψ)).sub (hσ2.smul hgrad_ρ)

private lemma fpFlux_eventuallyEq_alt
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hρ_pos : 0 < ρ y t) (hρ_c2 : ContDiff ℝ 2 (fun z ↦ ρ z t)) :
    (fun z ↦ ρ z t • fpTransportVelocity σ ρ ψ z t) =ᶠ[𝓝 y]
      fun z ↦ ρ z t • fluctuationDissipationDrift σ ψ z -
        ((1 / 2) * σ z ^ 2) • gradient (fun w ↦ ρ w t) z := by
  have hopen : IsOpen {z | 0 < ρ z t} := isOpen_lt continuous_const hρ_c2.continuous
  filter_upwards [hopen.mem_nhds hρ_pos] with z hz
  exact density_smul_fpTransportVelocity hz (hρ_c2.differentiable two_ne_zero z)

private lemma differentiableAt_fpFlux
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hρ_pos : 0 < ρ y t) (hρ_c2 : ContDiff ℝ 2 (fun z ↦ ρ z t))
    (hσ_c1 : ContDiff ℝ 1 σ) (hψ_c2 : ContDiff ℝ 2 ψ) :
    DifferentiableAt ℝ (fun z ↦ ρ z t • fpTransportVelocity σ ρ ψ z t) y :=
  (fpFlux_eventuallyEq_alt hρ_pos hρ_c2).differentiableAt_iff.mpr
    ((contDiff1_fpFlux_alt hρ_c2 hσ_c1 hψ_c2).differentiable one_ne_zero y)

private lemma continuousOn_euclideanDiv_fpFlux
    {a b : Fin d → ℝ} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (hρ_pos : ∀ y ∈ euclideanBox a b, 0 < ρ y t)
    (hρ_c2 : ContDiff ℝ 2 (fun z ↦ ρ z t))
    (hσ_c1 : ContDiff ℝ 1 σ) (hψ_c2 : ContDiff ℝ 2 ψ) :
    ContinuousOn (euclideanDiv (fun z ↦ ρ z t • fpTransportVelocity σ ρ ψ z t))
      (euclideanBox a b) := by
  refine (continuous_euclideanDiv_of_contDiff1
    (contDiff1_fpFlux_alt hρ_c2 hσ_c1 hψ_c2)).continuousOn.congr fun y hy ↦ ?_
  rw [euclideanDiv_def, (fpFlux_eventuallyEq_alt (hρ_pos y hy) hρ_c2).fderiv_eq, ← euclideanDiv_def]

private lemma fpFlux_div_eq_fokkerPlanck_sub
    {a b : Fin d → ℝ} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hy : y ∈ euclideanBox a b)
    (hρ_pos : ∀ z ∈ euclideanBox a b, 0 < ρ z t)
    (hρ_c2 : ContDiff ℝ 2 (fun z ↦ ρ z t))
    (hσ_c1 : ContDiff ℝ 1 σ) (hψ_c2 : ContDiff ℝ 2 ψ) :
    euclideanDiv (fun z ↦ ρ z t • fpTransportVelocity σ ρ ψ z t) y =
      euclideanDiv (fun z ↦ ρ z t • fluctuationDissipationDrift σ ψ z) y -
        (1 / 2) * euclideanDiv (fun z ↦ σ z ^ 2 • gradient (fun w ↦ ρ w t) z) y := by
  have h1 : DifferentiableAt ℝ (fun z ↦ ρ z t) y := hρ_c2.differentiable two_ne_zero y
  have h2 : DifferentiableAt ℝ (fun z ↦ -((1 / 2) * σ z ^ 2)) y :=
    (((hσ_c1.differentiable one_ne_zero y).pow 2).const_mul (1 / 2)).neg
  have h3 : DifferentiableAt ℝ (fun z ↦ (1 / 2) * σ z ^ 2) y :=
    ((hσ_c1.differentiable one_ne_zero y).pow 2).const_mul (1 / 2)
  have hA : DifferentiableAt ℝ (fun z ↦ ρ z t • fluctuationDissipationDrift σ ψ z) y :=
    h1.smul (h2.smul (differentiable_gradient_of_contDiff2 hψ_c2 y))
  have hB : DifferentiableAt ℝ (fun z ↦ ((1 / 2) * σ z ^ 2) • gradient (fun w ↦ ρ w t) z) y :=
    h3.smul (differentiable_gradient_of_contDiff2 hρ_c2 y)
  rw [euclideanDiv_def, (fpFlux_eventuallyEq_alt (hρ_pos y hy) hρ_c2).fderiv_eq, ← euclideanDiv_def]
  rw [euclideanDiv_fun_sub hA hB,
    show (fun z ↦ ((1 / 2) * σ z ^ 2) • gradient (fun w ↦ ρ w t) z) =
      fun z ↦ (1 / 2 : ℝ) • (σ z ^ 2 • gradient (fun w ↦ ρ w t) z) from
        funext fun z ↦ mul_smul (1 / 2 : ℝ) (σ z ^ 2) _,
    euclideanDiv_fun_const_smul]

private lemma hasDerivAt_time_slice_of_contDiff1
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hρ : ContDiff ℝ 1 (Function.uncurry ρ))
    (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s ↦ ρ y s) (fderiv ℝ (Function.uncurry ρ) (y, t) (0, 1)) t :=
  (hρ.differentiable one_ne_zero (y, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))

private lemma continuous_time_deriv_of_contDiff1
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun s ↦ ρ p.2 s) p.1) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun s ↦ ρ p.2 s) p.1) =
      fun p ↦ fderiv ℝ (Function.uncurry ρ) (p.2, p.1) (0, 1) :=
    funext fun p ↦ (hasDerivAt_time_slice_of_contDiff1 hρ p.2 p.1).deriv
  rw [heq]
  exact ((hρ.continuous_fderiv one_ne_zero).comp
    (continuous_snd.prodMk continuous_fst)).clm_apply continuous_const

/-- **Instantaneous thermodynamic energy-dissipation law** on `euclideanBox a b`:
along any classical Fokker--Planck solution with `0 < ρ`, `σ ≠ 0`, and zero normal boundary flux,
`d/dt ℱ(ρ(·, t), ψ) = -∫_Ω (ρ(y, t) / (σ(y)² / 2)) ‖u(y, t)‖² dy`. -/
theorem hasDerivAt_fpFreeEnergy_eq_neg_dissipation
    {a b : Fin d → ℝ} (hab : a ≤ b) {t₀ r : ℝ} (hr : 0 < r)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ_c1 : ContDiff ℝ 1 σ) (hσ_ne : ∀ y ∈ euclideanBox a b, σ y ≠ 0)
    (hψ_c2 : ContDiff ℝ 2 ψ) (hρ_c1 : ContDiff ℝ 1 (Function.uncurry ρ))
    (hρ_c2_space : ∀ t ∈ Metric.ball t₀ r, ContDiff ℝ 2 (fun y ↦ ρ y t))
    (hρ_pos : ∀ y ∈ euclideanBox a b, ∀ t ∈ Metric.ball t₀ r, 0 < ρ y t)
    (hfp : IsClassicalFokkerPlanckSolution (euclideanBox a b) {t₀}
      (fluctuationDissipationDrift σ ψ) σ ρ)
    (hbdy : ∀ j : Fin d, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) → (ρ y t₀ • fpTransportVelocity σ ρ ψ y t₀) j = 0) :
    HasDerivAt (fun t ↦ fpFreeEnergy (euclideanBox a b) ψ (fun y ↦ ρ y t))
      (-∫ y in euclideanBox a b,
        (ρ y t₀ / (σ y ^ 2 / 2)) * ‖fpTransportVelocity σ ρ ψ y t₀‖ ^ 2) t₀ := by
  let K := euclideanBox a b
  have hK_comp := isCompact_euclideanBox a b
  have hK_meas := measurableSet_euclideanBox a b
  let δ := r / 2
  have hδ_pos : 0 < δ := half_pos hr
  have hcb_sub : Metric.closedBall t₀ δ ⊆ Metric.ball t₀ r :=
    Metric.closedBall_subset_ball (half_lt_self hr)
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t y ↦ ρ y t * Real.log (ρ y t) + ψ y * ρ y t
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t y ↦ (Real.log (ρ y t) + ψ y + 1) * deriv (fun s ↦ ρ y s) t
  have hF_deriv : ∀ y ∈ K, ∀ t ∈ Metric.ball t₀ δ,
      HasDerivAt (fun s ↦ F s y) (F' t y) t := fun y hy t ht ↦ by
    have hne : ρ y t ≠ 0 := (hρ_pos y hy t (hcb_sub (Metric.ball_subset_closedBall ht))).ne'
    have hdρ : HasDerivAt (fun s ↦ ρ y s) (deriv (fun s ↦ ρ y s) t) t := by
      have h0 := hasDerivAt_time_slice_of_contDiff1 hρ_c1 y t; rw [← h0.deriv] at h0; exact h0
    have hlog_d : HasDerivAt (fun s ↦ Real.log (ρ y s)) ((ρ y t)⁻¹ * deriv (fun s ↦ ρ y s) t) t :=
      (Real.hasDerivAt_log hne).comp t hdρ
    refine ((hdρ.fun_mul hlog_d).add (hdρ.const_mul (ψ y))).congr_deriv ?_
    dsimp only [F']; field_simp [hne]; ring
  have hρ_cb : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ρ p.2 p.1)
      (Metric.closedBall t₀ δ ×ˢ K) :=
    (hρ_c1.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousOn
  have hF'_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ F' p.1 p.2)
      (Metric.closedBall t₀ δ ×ˢ K) :=
    (((Real.continuousOn_log.comp hρ_cb
      fun p hp ↦ (hρ_pos p.2 hp.2 p.1 (hcb_sub hp.1)).ne').add
      (hψ_c2.continuous.comp_continuousOn continuousOn_snd)).add continuousOn_const).mul
      (continuous_time_deriv_of_contDiff1 hρ_c1).continuousOn
  obtain ⟨B, hB⟩ := ((isCompact_closedBall t₀ δ).prod hK_comp).bddAbove_image hF'_cont.norm
  have hb_nhds : Metric.ball t₀ δ ∈ 𝓝 t₀ :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)
  have hF_cont_slice : ∀ t ∈ Metric.closedBall t₀ δ, ContinuousOn (F t) K := fun t ht ↦ by
    have hρ_t : ContinuousOn (fun y ↦ ρ y t) K :=
      (hρ_c1.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    exact (hρ_t.mul (Real.continuousOn_log.comp hρ_t
      fun y hy ↦ (hρ_pos y hy t (hcb_sub ht)).ne')).add (hψ_c2.continuous.continuousOn.mul hρ_t)
  have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (μ := volume.restrict K) (bound := fun _ ↦ max B 0) hb_nhds
    (by filter_upwards [hb_nhds] with t ht
        exact (hF_cont_slice t (Metric.ball_subset_closedBall ht)).aestronglyMeasurable hK_meas)
    ((hF_cont_slice t₀ (Metric.mem_closedBall_self hδ_pos.le)).integrableOn_compact hK_comp)
    ((hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hy ↦ ⟨Metric.mem_closedBall_self hδ_pos.le, hy⟩).aestronglyMeasurable hK_meas)
    (ae_restrict_of_forall_mem hK_meas fun y hy t ht ↦
      (hB ⟨(t, y), ⟨Metric.ball_subset_closedBall ht, hy⟩, rfl⟩).trans (le_max_left B 0))
    (integrableOn_const hK_comp.measure_lt_top.ne)
    (ae_restrict_of_forall_mem hK_meas fun y hy t ht ↦ hF_deriv y hy t ht)).2
  have ht0_ball : t₀ ∈ Metric.ball t₀ r := Metric.mem_ball_self hr
  have hρ_c2_t0 := hρ_c2_space t₀ ht0_ball
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.log (ρ y t₀) + ψ y + 1
  let V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ ρ y t₀ • fpTransportVelocity σ ρ ψ y t₀
  have hlog_d : ∀ y ∈ K, DifferentiableAt ℝ (fun z ↦ Real.log (ρ z t₀)) y := fun y hy ↦
    (hρ_c2_t0.differentiable two_ne_zero y).log (hρ_pos y hy t₀ ht0_ball).ne'
  have hφ_diff : ∀ y ∈ K, DifferentiableAt ℝ φ y := fun y hy ↦
    ((hlog_d y hy).add (hψ_c2.differentiable two_ne_zero y)).add (differentiableAt_const 1)
  have hgrad_φ : ∀ y ∈ K, gradient φ y =
      (1 / ρ y t₀) • gradient (fun z ↦ ρ z t₀) y + gradient ψ y := fun y hy ↦ by
    have hne : ρ y t₀ ≠ 0 := (hρ_pos y hy t₀ ht0_ball).ne'
    have hf : fderiv ℝ φ y = fderiv ℝ (fun z ↦ Real.log (ρ z t₀)) y + fderiv ℝ ψ y := by
      have h1 := fderiv_add ((hlog_d y hy).add (hψ_c2.differentiable two_ne_zero y))
        (differentiableAt_const (1 : ℝ))
      rw [fderiv_const_apply, add_zero] at h1
      exact h1.trans (fderiv_add (hlog_d y hy) (hψ_c2.differentiable two_ne_zero y))
    ext j
    have hgl_j := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j)
      (gradient_log_density hne (hρ_c2_t0.differentiable two_ne_zero y))
    simp only [gradient, hf, map_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hgl_j ⊢
    rw [← hgl_j]
  have hgrad_φ_cont : ContinuousOn (gradient φ) K :=
    (((continuousOn_const.div hρ_c2_t0.continuous.continuousOn
      fun y hy ↦ (hρ_pos y hy t₀ ht0_ball).ne').smul
        (continuous_gradient_of_contDiff2 hρ_c2_t0).continuousOn).add
      (continuous_gradient_of_contDiff2 hψ_c2).continuousOn).congr fun y hy ↦ hgrad_φ y hy
  have hibp := integral_euclideanBox_mul_euclideanDiv_eq_neg_integral_inner_grad_of_differentiableAt
    hab hφ_diff hgrad_φ_cont
    (fun y hy ↦ differentiableAt_fpFlux (hρ_pos y hy t₀ ht0_ball) hρ_c2_t0 hσ_c1 hψ_c2)
    (continuousOn_euclideanDiv_fpFlux (fun y hy ↦ hρ_pos y hy t₀ ht0_ball) hρ_c2_t0 hσ_c1 hψ_c2)
    (fun j y hy hface ↦ by rw [hbdy j y hy hface, mul_zero])
  have hF'_eq : EqOn (F' t₀) (fun y ↦ -(φ y * euclideanDiv V y)) K := fun y hy ↦ by
    have hfp_y := hfp y hy t₀ (Set.mem_singleton t₀)
    have hdiv_eq := fpFlux_div_eq_fokkerPlanck_sub hy (fun z hz ↦ hρ_pos z hz t₀ ht0_ball)
      hρ_c2_t0 hσ_c1 hψ_c2
    have hdt_y : deriv (fun s ↦ ρ y s) t₀ = -euclideanDiv V y := by dsimp only [V]; linarith
    dsimp only [F', φ]; rw [hdt_y]; ring
  have hinner_eq : EqOn (fun y ↦ inner ℝ (gradient φ y) (V y))
      (fun y ↦ -(ρ y t₀ / (σ y ^ 2 / 2)) * ‖fpTransportVelocity σ ρ ψ y t₀‖ ^ 2) K := by
    intro y hy
    have hρ_ne : ρ y t₀ ≠ 0 := (hρ_pos y hy t₀ ht0_ball).ne'
    have hσ2_ne : σ y ^ 2 / 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 (hσ_ne y hy)) two_ne_zero
    have hu_rel : gradient φ y = -(1 / (σ y ^ 2 / 2)) • fpTransportVelocity σ ρ ψ y t₀ := by
      rw [hgrad_φ y hy, fpTransportVelocity_def, gradient_log_density hρ_ne
        (hρ_c2_t0.differentiable two_ne_zero y)]
      ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hσ2_ne, hρ_ne, hσ_ne y hy]; ring
    dsimp only [V]
    rw [hu_rel, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hσ2_ne]
  have hint_eq : ∫ y in K, F' t₀ y =
      -∫ y in K, (ρ y t₀ / (σ y ^ 2 / 2)) * ‖fpTransportVelocity σ ρ ψ y t₀‖ ^ 2 := by
    dsimp only [K]
    rw [setIntegral_congr_fun hK_meas hF'_eq, integral_neg, hibp,
      setIntegral_congr_fun hK_meas hinner_eq]
    simp only [neg_mul, integral_neg, neg_neg]
  dsimp only [K] at hdom
  change HasDerivAt (fun t ↦ ∫ y in euclideanBox a b, F t y) _ t₀ at hdom
  rwa [hint_eq] at hdom

/-- **Time-integrated thermodynamic energy-dissipation law** on
`[t₁, t₂] × euclideanBox a b`:
`ℱ(ρ(·, t₂), ψ) - ℱ(ρ(·, t₁), ψ) + ∫_{t₁}^{t₂} ∫_Ω (ρ / (σ² / 2)) ‖u‖² dy dt = 0`. -/
theorem fpFreeEnergy_sub_add_dissipation_eq_zero
    {a b : Fin d → ℝ} (hab : a ≤ b) {t₁ t₂ r : ℝ} (ht₁₂ : t₁ ≤ t₂) (hr : 0 < r)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ_c1 : ContDiff ℝ 1 σ) (hσ_ne : ∀ y ∈ euclideanBox a b, σ y ≠ 0)
    (hψ_c2 : ContDiff ℝ 2 ψ) (hρ_c1 : ContDiff ℝ 1 (Function.uncurry ρ))
    (hρ_c2_space : ∀ t ∈ Set.Ioo (t₁ - r) (t₂ + r), ContDiff ℝ 2 (fun y ↦ ρ y t))
    (hρ_pos : ∀ y ∈ euclideanBox a b, ∀ t ∈ Set.Ioo (t₁ - r) (t₂ + r), 0 < ρ y t)
    (hfp : IsClassicalFokkerPlanckSolution (euclideanBox a b) (Set.Icc t₁ t₂)
      (fluctuationDissipationDrift σ ψ) σ ρ)
    (hbdy : ∀ t ∈ Set.Icc t₁ t₂, ∀ j : Fin d, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) → (ρ y t • fpTransportVelocity σ ρ ψ y t) j = 0) :
    fpFreeEnergy (euclideanBox a b) ψ (fun y ↦ ρ y t₂) -
      fpFreeEnergy (euclideanBox a b) ψ (fun y ↦ ρ y t₁) +
      ∫ t in t₁..t₂, ∫ y in euclideanBox a b,
        (ρ y t / (σ y ^ 2 / 2)) * ‖fpTransportVelocity σ ρ ψ y t‖ ^ 2 = 0 := by
  let K := euclideanBox a b
  have hsub_open : ∀ t ∈ Set.Icc t₁ t₂, Metric.ball t r ⊆ Set.Ioo (t₁ - r) (t₂ + r) := by
    intro t ht s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hderiv : ∀ t ∈ Set.uIcc t₁ t₂,
      HasDerivAt (fun s ↦ fpFreeEnergy K ψ (fun y ↦ ρ y s))
        (-∫ y in K, (ρ y t / (σ y ^ 2 / 2)) * ‖fpTransportVelocity σ ρ ψ y t‖ ^ 2) t := by
    intro t ht; rw [Set.uIcc_of_le ht₁₂] at ht
    exact hasDerivAt_fpFreeEnergy_eq_neg_dissipation hab hr hσ_c1 hσ_ne hψ_c2 hρ_c1
      (fun s hs ↦ hρ_c2_space s (hsub_open t ht hs))
      (fun y hy s hs ↦ hρ_pos y hy s (hsub_open t ht hs))
      (fun y hy s hs ↦ by rw [Set.mem_singleton_iff.mp hs]; exact hfp y hy t ht) (hbdy t ht)
  let g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
    fun y t ↦ (ρ y t / (σ y ^ 2 / 2)) * ‖fpTransportVelocity σ ρ ψ y t‖ ^ 2
  have hg_cont : ContinuousOn (Function.uncurry g) (K ×ˢ Set.uIcc t₁ t₂) := by
    have hσ_p : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ σ p.1)
        (K ×ˢ Set.uIcc t₁ t₂) := hσ_c1.continuous.comp_continuousOn continuousOn_fst
    have hsc := (hσ_p.pow 2).div_const 2
    have hu_cont := (hsc.neg.smul (continuousOn_log_gradient_of_pos ht₁₂ hr hρ_c1 hρ_c2_space
      hρ_pos)).sub (hsc.smul ((continuous_gradient_of_contDiff2 hψ_c2).comp_continuousOn
        continuousOn_fst))
    exact (hρ_c1.continuous.continuousOn.div hsc fun p hp ↦
      div_ne_zero (pow_ne_zero 2 (hσ_ne p.1 hp.1)) two_ne_zero).mul (hu_cont.norm.pow 2)
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuousOn_box_integral_uIcc hg_cont).neg.intervalIntegrable
  rw [intervalIntegral.integral_neg] at hint_eq; linarith

end EnergyDissipationLaw

/-! ### 4. Continuous Trajectory Loss and Multi-Trajectory Identifiability -/

section ContinuousTrajectoryLossAndIdentifiability

variable {d : ℕ}

/-- Continuous trajectory `L²` loss functional (`ws-m3as.tex`, lines 269--272):
`ℒ(ρ, ψ) = (ℱ(ρ(·, t₂), ψ) - ℱ(ρ(·, t₁), ψ) + (σ² / 2) ∫_{t₁}^{t₂} ∫_Ω ρ ‖∇ ln ρ + ∇ψ‖² dy dt)²`.
-/
noncomputable def fpContinuousTrajectoryLoss
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ t₁ t₂ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (fpFreeEnergy Ω ψ (fun y ↦ ρ y t₂) - fpFreeEnergy Ω ψ (fun y ↦ ρ y t₁) +
    (σ ^ 2 / 2) * ∫ t in t₁..t₂, ∫ y in Ω,
      ρ y t * ‖gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ y‖ ^ 2) ^ 2

/-- Definitional expansion of `fpContinuousTrajectoryLoss`. -/
theorem fpContinuousTrajectoryLoss_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ t₁ t₂ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fpContinuousTrajectoryLoss Ω σ t₁ t₂ ρ ψ =
      (fpFreeEnergy Ω ψ (fun y ↦ ρ y t₂) - fpFreeEnergy Ω ψ (fun y ↦ ρ y t₁) +
        (σ ^ 2 / 2) * ∫ t in t₁..t₂, ∫ y in Ω,
          ρ y t * ‖gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ y‖ ^ 2) ^ 2 := by rfl

/-- Nonnegativity of `fpContinuousTrajectoryLoss`. -/
theorem fpContinuousTrajectoryLoss_nonneg
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ t₁ t₂ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ fpContinuousTrajectoryLoss Ω σ t₁ t₂ ρ ψ := sq_nonneg _

private lemma dissipation_const_noise_eq
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {σ t₁ t₂ : ℝ} (hσ : σ ≠ 0)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ t in t₁..t₂, ∫ y in Ω,
      (ρ y t / (σ ^ 2 / 2)) * ‖fpTransportVelocity (fun _ ↦ σ) ρ ψ y t‖ ^ 2 =
      (σ ^ 2 / 2) * ∫ t in t₁..t₂, ∫ y in Ω,
        ρ y t * ‖gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ y‖ ^ 2 := by
  have hσ2_ne : σ ^ 2 / 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hσ) two_ne_zero
  have hpt : ∀ t : ℝ, ∀ y : EuclideanSpace ℝ (Fin d),
      (ρ y t / (σ ^ 2 / 2)) * ‖fpTransportVelocity (fun _ ↦ σ) ρ ψ y t‖ ^ 2 =
        (σ ^ 2 / 2) * (ρ y t * ‖gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ y‖ ^ 2) := by
    intro t y
    have hv : fpTransportVelocity (fun _ ↦ σ) ρ ψ y t =
        -(σ ^ 2 / 2) • (gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ y) := by
      rw [fpTransportVelocity_def]
      ext j; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
    rw [hv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hσ2_ne]
  simp_rw [hpt, integral_const_mul, intervalIntegral.integral_const_mul]

/-- **Vanishing of the continuous trajectory loss at the true potential**: any classical
Fokker--Planck trajectory `ρ` with constant noise `σ ≠ 0`, true potential `ψ_true`, and zero
normal boundary flux achieves `fpContinuousTrajectoryLoss (euclideanBox a b) σ t₁ t₂ ρ ψ_true = 0`.
-/
theorem fpContinuousTrajectoryLoss_eq_zero_of_fokkerPlanck
    {a b : Fin d → ℝ} (hab : a ≤ b) {σ t₁ t₂ r : ℝ} (hσ : σ ≠ 0) (ht₁₂ : t₁ ≤ t₂) (hr : 0 < r)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ψ_true : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_c2 : ContDiff ℝ 2 ψ_true)
    (hρ_c1 : ContDiff ℝ 1 (Function.uncurry ρ))
    (hρ_c2_space : ∀ t ∈ Set.Ioo (t₁ - r) (t₂ + r), ContDiff ℝ 2 (fun y ↦ ρ y t))
    (hρ_pos : ∀ y ∈ euclideanBox a b, ∀ t ∈ Set.Ioo (t₁ - r) (t₂ + r), 0 < ρ y t)
    (hfp : IsClassicalFokkerPlanckSolution (euclideanBox a b) (Set.Icc t₁ t₂)
      (fluctuationDissipationDrift (fun _ ↦ σ) ψ_true) (fun _ ↦ σ) ρ)
    (hbdy : ∀ t ∈ Set.Icc t₁ t₂, ∀ j : Fin d, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) → (ρ y t • fpTransportVelocity (fun _ ↦ σ) ρ ψ_true y t) j = 0) :
    fpContinuousTrajectoryLoss (euclideanBox a b) σ t₁ t₂ ρ ψ_true = 0 := by
  have heq := fpFreeEnergy_sub_add_dissipation_eq_zero hab ht₁₂ hr contDiff_const
    (fun _ _ ↦ hσ) hψ_c2 hρ_c1 hρ_c2_space hρ_pos hfp hbdy
  rw [dissipation_const_noise_eq (euclideanBox a b) hσ ρ ψ_true] at heq
  rw [fpContinuousTrajectoryLoss_def, heq, sq, mul_zero]

private lemma potential_pairing_integral_eq
    {a b : Fin d → ℝ} (hab : a ≤ b) {σ t₁ t₂ r : ℝ} (ht₁₂ : t₁ ≤ t₂) (hr : 0 < r)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ψ ψ_true : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_c1 : ContDiff ℝ 1 ψ) (hψ_true_c2 : ContDiff ℝ 2 ψ_true)
    (hρ_c1 : ContDiff ℝ 1 (Function.uncurry ρ))
    (hρ_c2_space : ∀ t ∈ Set.Ioo (t₁ - r) (t₂ + r), ContDiff ℝ 2 (fun y ↦ ρ y t))
    (hρ_pos : ∀ y ∈ euclideanBox a b, ∀ t ∈ Set.Ioo (t₁ - r) (t₂ + r), 0 < ρ y t)
    (hfp : IsClassicalFokkerPlanckSolution (euclideanBox a b) (Set.Icc t₁ t₂)
      (fluctuationDissipationDrift (fun _ ↦ σ) ψ_true) (fun _ ↦ σ) ρ)
    (hbdy : ∀ t ∈ Set.Icc t₁ t₂, ∀ j : Fin d, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) → (ρ y t • fpTransportVelocity (fun _ ↦ σ) ρ ψ_true y t) j = 0) :
    (∫ y in euclideanBox a b, (ψ y - ψ_true y) * ρ y t₂) -
      (∫ y in euclideanBox a b, (ψ y - ψ_true y) * ρ y t₁) =
      -(σ ^ 2 / 2) * ∫ t in t₁..t₂, ∫ y in euclideanBox a b,
        ρ y t * inner ℝ (gradient ψ y - gradient ψ_true y)
          (gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ_true y) := by
  let K := euclideanBox a b
  have hK_comp := isCompact_euclideanBox a b
  have hK_meas := measurableSet_euclideanBox a b
  let δ := r / 2
  have hδ_pos : 0 < δ := half_pos hr
  let η : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ψ y - ψ_true y
  have hη_c1 : ContDiff ℝ 1 η := hψ_c1.sub (hψ_true_c2.of_le (by norm_num))
  have hderiv : ∀ t ∈ Set.uIcc t₁ t₂,
      HasDerivAt (fun s ↦ ∫ y in K, η y * ρ y s)
        (-(σ ^ 2 / 2) * ∫ y in K,
          ρ y t * inner ℝ (gradient ψ y - gradient ψ_true y)
            (gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ_true y)) t := by
    intro t ht
    rw [Set.uIcc_of_le ht₁₂] at ht
    have ht_oo : t ∈ Set.Ioo (t₁ - r) (t₂ + r) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hb_nhds : Metric.ball t δ ∈ 𝓝 t :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)
    have hF'_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        η p.2 * deriv (fun s ↦ ρ p.2 s) p.1) (Metric.closedBall t δ ×ˢ K) :=
      (hη_c1.continuous.comp_continuousOn continuousOn_snd).mul
        (continuous_time_deriv_of_contDiff1 hρ_c1).continuousOn
    obtain ⟨B, hB⟩ := ((isCompact_closedBall t δ).prod hK_comp).bddAbove_image hF'_cont.norm
    have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s y ↦ η y * ρ y s) (F' := fun s y ↦ η y * deriv (fun τ ↦ ρ y τ) s)
      (μ := volume.restrict K) (bound := fun _ ↦ max B 0) hb_nhds
      (Filter.Eventually.of_forall fun s ↦
        (hη_c1.continuous.mul (hρ_c1.continuous.comp
          (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      ((hη_c1.continuous.mul (hρ_c1.continuous.comp
        (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_compact hK_comp)
      ((hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hy ↦ ⟨Metric.mem_closedBall_self hδ_pos.le, hy⟩).aestronglyMeasurable hK_meas)
      (ae_restrict_of_forall_mem hK_meas fun y hy s hs ↦
        (hB ⟨(s, y), ⟨Metric.ball_subset_closedBall hs, hy⟩, rfl⟩).trans (le_max_left B 0))
      (integrableOn_const hK_comp.measure_lt_top.ne)
      (ae_restrict_of_forall_mem hK_meas fun y _ s _ ↦ by
        have h0 := hasDerivAt_time_slice_of_contDiff1 hρ_c1 y s
        rw [← h0.deriv] at h0; exact h0.const_mul (η y))).2
    have hρ_c2_t := hρ_c2_space t ht_oo
    let V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ ρ y t • fpTransportVelocity (fun _ ↦ σ) ρ ψ_true y t
    have hibp :=
      integral_euclideanBox_mul_euclideanDiv_eq_neg_integral_inner_grad_of_differentiableAt hab
        (fun y _ ↦ hη_c1.differentiable one_ne_zero y)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
          (hη_c1.continuous_fderiv one_ne_zero)).continuousOn
        (fun y hy ↦ differentiableAt_fpFlux (hρ_pos y hy t ht_oo) hρ_c2_t
          contDiff_const hψ_true_c2)
        (continuousOn_euclideanDiv_fpFlux (fun y hy ↦ hρ_pos y hy t ht_oo) hρ_c2_t
          contDiff_const hψ_true_c2)
        (fun j y hy hface ↦ by rw [hbdy t ht j y hy hface, mul_zero])
    have hgrad_η : ∀ y : EuclideanSpace ℝ (Fin d),
        gradient η y = gradient ψ y - gradient ψ_true y := fun y ↦ by
      have hfd : fderiv ℝ η y = fderiv ℝ ψ y - fderiv ℝ ψ_true y :=
        fderiv_sub (hψ_c1.differentiable one_ne_zero y) (hψ_true_c2.differentiable two_ne_zero y)
      ext j; simp only [gradient, hfd, map_sub, PiLp.sub_apply]
    have hintegrand_eq : EqOn (fun y ↦ η y * deriv (fun s ↦ ρ y s) t)
        (fun y ↦ -(η y * euclideanDiv V y)) K := fun y hy ↦ by
      have hfp_y := hfp y hy t ht
      have hdiv_V : euclideanDiv V y =
          euclideanDiv (fun z ↦ ρ z t • fluctuationDissipationDrift (fun _ ↦ σ) ψ_true z) y -
            (1 / 2) * euclideanDiv (fun z ↦ (fun _ ↦ σ) z ^ 2 • gradient (fun w ↦ ρ w t) z) y :=
        fpFlux_div_eq_fokkerPlanck_sub hy (fun z hz ↦ hρ_pos z hz t ht_oo)
          hρ_c2_t contDiff_const hψ_true_c2
      have hdt_y : deriv (fun s ↦ ρ y s) t = -euclideanDiv V y := by linarith
      dsimp only; rw [hdt_y]; ring
    have hinner_eq : EqOn (fun y ↦ inner ℝ (gradient η y) (V y))
        (fun y ↦ -(σ ^ 2 / 2) * (ρ y t * inner ℝ (gradient ψ y - gradient ψ_true y)
          (gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ_true y))) K := fun y hy ↦ by
      have hv : fpTransportVelocity (fun _ ↦ σ) ρ ψ_true y t =
          -(σ ^ 2 / 2) • (gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ_true y) := by
        rw [fpTransportVelocity_def]; ext j
        simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
      dsimp only [V]
      rw [hgrad_η y, hv, real_inner_smul_right, real_inner_smul_right]; ring
    rw [setIntegral_congr_fun hK_meas hintegrand_eq, integral_neg, hibp, neg_neg,
      setIntegral_congr_fun hK_meas hinner_eq, integral_const_mul] at hdom
    exact hdom
  let q : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y t ↦
    ρ y t * inner ℝ (gradient ψ y - gradient ψ_true y)
      (gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ_true y)
  have hq_cont : ContinuousOn (Function.uncurry q) (K ×ˢ Set.uIcc t₁ t₂) := by
    have hgrad_diff_p : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        gradient ψ p.1 - gradient ψ_true p.1) :=
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hψ_c1.continuous_fderiv one_ne_zero)).sub
        (continuous_gradient_of_contDiff2 hψ_true_c2)).comp continuous_fst
    exact hρ_c1.continuous.continuousOn.mul (hgrad_diff_p.continuousOn.inner
      ((continuousOn_log_gradient_of_pos ht₁₂ hr hρ_c1 hρ_c2_space hρ_pos).add
        ((continuous_gradient_of_contDiff2 hψ_true_c2).comp_continuousOn continuousOn_fst)))
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_box_integral_uIcc hq_cont).const_mul (-(σ ^ 2 / 2))).intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hint_eq
  exact hint_eq.symm

/-- **Exact residual pairing identity**: for any Fokker--Planck trajectory `ρ` with true potential
`ψ_true` and any `C¹` candidate potential `ψ`, the signed energy-dissipation residual equals
`(σ² / 2) ∫_{t₁}^{t₂} ∫_Ω ρ ⟨∇ ln ρ + ∇ψ, ∇ψ - ∇ψ_true⟩ dy dt`. -/
theorem fpContinuousTrajectoryLoss_residual_eq_pairing
    {a b : Fin d → ℝ} (hab : a ≤ b) {σ t₁ t₂ r : ℝ} (hσ : σ ≠ 0) (ht₁₂ : t₁ ≤ t₂) (hr : 0 < r)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ψ ψ_true : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_c1 : ContDiff ℝ 1 ψ) (hψ_true_c2 : ContDiff ℝ 2 ψ_true)
    (hρ_c1 : ContDiff ℝ 1 (Function.uncurry ρ))
    (hρ_c2_space : ∀ t ∈ Set.Ioo (t₁ - r) (t₂ + r), ContDiff ℝ 2 (fun y ↦ ρ y t))
    (hρ_pos : ∀ y ∈ euclideanBox a b, ∀ t ∈ Set.Ioo (t₁ - r) (t₂ + r), 0 < ρ y t)
    (hfp : IsClassicalFokkerPlanckSolution (euclideanBox a b) (Set.Icc t₁ t₂)
      (fluctuationDissipationDrift (fun _ ↦ σ) ψ_true) (fun _ ↦ σ) ρ)
    (hbdy : ∀ t ∈ Set.Icc t₁ t₂, ∀ j : Fin d, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) → (ρ y t • fpTransportVelocity (fun _ ↦ σ) ρ ψ_true y t) j = 0) :
    fpFreeEnergy (euclideanBox a b) ψ (fun y ↦ ρ y t₂) -
      fpFreeEnergy (euclideanBox a b) ψ (fun y ↦ ρ y t₁) +
      (σ ^ 2 / 2) * ∫ t in t₁..t₂, ∫ y in euclideanBox a b,
        ρ y t * ‖gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ y‖ ^ 2 =
      (σ ^ 2 / 2) * ∫ t in t₁..t₂, ∫ y in euclideanBox a b,
        ρ y t * inner ℝ (gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ y)
          (gradient ψ y - gradient ψ_true y) := by
  let K := euclideanBox a b
  have hK_comp := isCompact_euclideanBox a b
  have hK_meas := measurableSet_euclideanBox a b
  have htrue := fpFreeEnergy_sub_add_dissipation_eq_zero hab ht₁₂ hr contDiff_const
    (fun _ _ ↦ hσ) hψ_true_c2 hρ_c1 hρ_c2_space hρ_pos hfp hbdy
  rw [dissipation_const_noise_eq (euclideanBox a b) hσ ρ ψ_true] at htrue
  have hpair := potential_pairing_integral_eq hab ht₁₂ hr hψ_c1 hψ_true_c2
    hρ_c1 hρ_c2_space hρ_pos hfp hbdy
  have hfe_sub : ∀ t ∈ Set.Icc t₁ t₂,
      fpFreeEnergy K ψ (fun y ↦ ρ y t) - fpFreeEnergy K ψ_true (fun y ↦ ρ y t) =
        ∫ y in K, (ψ y - ψ_true y) * ρ y t := by
    intro t ht
    have ht_oo : t ∈ Set.Ioo (t₁ - r) (t₂ + r) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hρ_t : ContinuousOn (fun y ↦ ρ y t) K := (hρ_c2_space t ht_oo).continuous.continuousOn
    have hlog_t : ContinuousOn (fun y ↦ Real.log (ρ y t)) K :=
      Real.continuousOn_log.comp hρ_t fun y hy ↦ (hρ_pos y hy t ht_oo).ne'
    have hint1 : Integrable (fun y ↦ ρ y t * Real.log (ρ y t) + ψ y * ρ y t) (volume.restrict K) :=
      ((hρ_t.mul hlog_t).add (hψ_c1.continuous.continuousOn.mul hρ_t)).integrableOn_compact hK_comp
    have hint2 :
        Integrable (fun y ↦ ρ y t * Real.log (ρ y t) + ψ_true y * ρ y t) (volume.restrict K) :=
      ((hρ_t.mul hlog_t).add (hψ_true_c2.continuous.continuousOn.mul hρ_t)).integrableOn_compact
        hK_comp
    rw [fpFreeEnergy_def, fpFreeEnergy_def, ← integral_sub hint1 hint2]
    exact setIntegral_congr_fun hK_meas fun y _ ↦ by ring
  have hfe2 := hfe_sub t₂ ⟨ht₁₂, le_rfl⟩
  have hfe1 := hfe_sub t₁ ⟨le_rfl, ht₁₂⟩
  have hcont_space : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ),
      ContinuousOn (Function.uncurry g) (K ×ˢ Set.uIcc t₁ t₂) →
      ∀ t ∈ Set.uIcc t₁ t₂, IntegrableOn (fun y ↦ g y t) K volume := fun g hg t ht ↦
    (hg.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hy ↦ ⟨hy, ht⟩).integrableOn_compact hK_comp
  have hρ_p : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ρ p.1 p.2)
      (K ×ˢ Set.uIcc t₁ t₂) := hρ_c1.continuous.continuousOn
  have hlog_p := continuousOn_log_gradient_of_pos ht₁₂ hr hρ_c1 hρ_c2_space hρ_pos
  have hgrad_ψ : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hψ_c1.continuous_fderiv one_ne_zero)
  have hgrad_ψt : Continuous (gradient ψ_true) := continuous_gradient_of_contDiff2 hψ_true_c2
  let g1 : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y t ↦
    ρ y t * ‖gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ_true y‖ ^ 2
  let g2 : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y t ↦
    ρ y t * inner ℝ (gradient ψ y - gradient ψ_true y)
      (gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ_true y)
  let gp : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y t ↦
    ρ y t * inner ℝ (gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ y)
      (gradient ψ y - gradient ψ_true y)
  have hg1 : ContinuousOn (Function.uncurry g1) (K ×ˢ Set.uIcc t₁ t₂) :=
    hρ_p.mul ((hlog_p.add (hgrad_ψt.comp_continuousOn continuousOn_fst)).norm.pow 2)
  have hg2 : ContinuousOn (Function.uncurry g2) (K ×ˢ Set.uIcc t₁ t₂) :=
    hρ_p.mul (((hgrad_ψ.sub hgrad_ψt).comp_continuousOn continuousOn_fst).inner
      (hlog_p.add (hgrad_ψt.comp_continuousOn continuousOn_fst)))
  have hgp : ContinuousOn (Function.uncurry gp) (K ×ˢ Set.uIcc t₁ t₂) :=
    hρ_p.mul ((hlog_p.add (hgrad_ψ.comp_continuousOn continuousOn_fst)).inner
      ((hgrad_ψ.sub hgrad_ψt).comp_continuousOn continuousOn_fst))
  have hsplit_t : ∀ t ∈ Set.uIcc t₁ t₂,
      (∫ y in K, ρ y t * ‖gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ y‖ ^ 2) =
        (∫ y in K, g1 y t) + (∫ y in K, g2 y t) + (∫ y in K, gp y t) := by
    intro t ht
    have hnorm : EqOn (fun y ↦ ρ y t * ‖gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ y‖ ^ 2)
        (fun y ↦ (g1 y t + g2 y t) + gp y t) K := fun y _ ↦ by
      set u := gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ_true y
      set v := gradient ψ y - gradient ψ_true y
      have hsum : gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ y = u + v := by
        dsimp only [u, v]; abel
      have hgp_eq : inner ℝ (u + v) v = inner ℝ u v + ‖v‖ ^ 2 := by
        rw [inner_add_left, real_inner_self_eq_norm_sq]
      dsimp only [g1, g2, gp]
      rw [hsum, norm_add_sq_real, hgp_eq, real_inner_comm v u]; ring
    rw [setIntegral_congr_fun hK_meas hnorm,
      integral_add (f := fun y ↦ g1 y t + g2 y t) (g := fun y ↦ gp y t)
        ((hcont_space g1 hg1 t ht).add (hcont_space g2 hg2 t ht)) (hcont_space gp hgp t ht),
      integral_add (f := fun y ↦ g1 y t) (g := fun y ↦ g2 y t)
        (hcont_space g1 hg1 t ht) (hcont_space g2 hg2 t ht)]
  have hsplit_int :
      (∫ t in t₁..t₂, ∫ y in K,
        ρ y t * ‖gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ y‖ ^ 2) =
        (∫ t in t₁..t₂, ∫ y in K, g1 y t) + (∫ t in t₁..t₂, ∫ y in K, g2 y t) +
          (∫ t in t₁..t₂, ∫ y in K, gp y t) := by
    rw [intervalIntegral.integral_congr hsplit_t,
      intervalIntegral.integral_add
        (f := fun t ↦ (∫ y in K, g1 y t) + ∫ y in K, g2 y t) (g := fun t ↦ ∫ y in K, gp y t)
        ((continuousOn_box_integral_uIcc hg1).add
          (continuousOn_box_integral_uIcc hg2)).intervalIntegrable
        (continuousOn_box_integral_uIcc hgp).intervalIntegrable,
      intervalIntegral.integral_add
        (f := fun t ↦ ∫ y in K, g1 y t) (g := fun t ↦ ∫ y in K, g2 y t)
        (continuousOn_box_integral_uIcc hg1).intervalIntegrable
        (continuousOn_box_integral_uIcc hg2).intervalIntegrable]
  rw [hsplit_int]
  dsimp only [g1, g2, gp, K] at hfe1 hfe2 ⊢
  linarith [hfe2, hfe1, htrue, hpair]

/-- **Stationary / Waddington Fisher-information excess loss identity** (Sections 3.1--3.2,
`ws-m3as.tex` lines 323--324, 361, 377, 402): when `ρ` satisfies stationary equilibrium balance
`∇ ln ρ + ∇ψ_true = 0` on `[t₁, t₂] × euclideanBox a b`, the signed trajectory residual equals
`(σ² / 2) ∫_{t₁}^{t₂} ∫_Ω ρ ‖∇ψ - ∇ψ_true‖² dy dt`. -/
theorem fpContinuousTrajectoryLoss_residual_eq_fisher_of_stationary
    {a b : Fin d → ℝ} (hab : a ≤ b) {σ t₁ t₂ r : ℝ} (hσ : σ ≠ 0) (ht₁₂ : t₁ ≤ t₂) (hr : 0 < r)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ψ ψ_true : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_c1 : ContDiff ℝ 1 ψ) (hψ_true_c2 : ContDiff ℝ 2 ψ_true)
    (hρ_c1 : ContDiff ℝ 1 (Function.uncurry ρ))
    (hρ_c2_space : ∀ t ∈ Set.Ioo (t₁ - r) (t₂ + r), ContDiff ℝ 2 (fun y ↦ ρ y t))
    (hρ_pos : ∀ y ∈ euclideanBox a b, ∀ t ∈ Set.Ioo (t₁ - r) (t₂ + r), 0 < ρ y t)
    (hfp : IsClassicalFokkerPlanckSolution (euclideanBox a b) (Set.Icc t₁ t₂)
      (fluctuationDissipationDrift (fun _ ↦ σ) ψ_true) (fun _ ↦ σ) ρ)
    (hbdy : ∀ t ∈ Set.Icc t₁ t₂, ∀ j : Fin d, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) → (ρ y t • fpTransportVelocity (fun _ ↦ σ) ρ ψ_true y t) j = 0)
    (hstat : ∀ t ∈ Set.Icc t₁ t₂, ∀ y ∈ euclideanBox a b,
      gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ_true y = 0) :
    fpFreeEnergy (euclideanBox a b) ψ (fun y ↦ ρ y t₂) -
      fpFreeEnergy (euclideanBox a b) ψ (fun y ↦ ρ y t₁) +
      (σ ^ 2 / 2) * ∫ t in t₁..t₂, ∫ y in euclideanBox a b,
        ρ y t * ‖gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ y‖ ^ 2 =
      (σ ^ 2 / 2) * ∫ t in t₁..t₂, ∫ y in euclideanBox a b,
        ρ y t * ‖gradient ψ y - gradient ψ_true y‖ ^ 2 := by
  rw [fpContinuousTrajectoryLoss_residual_eq_pairing hab hσ ht₁₂ hr hψ_c1 hψ_true_c2
    hρ_c1 hρ_c2_space hρ_pos hfp hbdy]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le ht₁₂] at ht
  refine setIntegral_congr_fun (measurableSet_euclideanBox a b) fun y hy ↦ ?_
  have hdiff : gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ y =
      gradient ψ y - gradient ψ_true y := by
    calc gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ y
        = (gradient (fun z ↦ Real.log (ρ z t)) y + gradient ψ_true y) +
            (gradient ψ y - gradient ψ_true y) := by abel
      _ = gradient ψ y - gradient ψ_true y := by rw [hstat t ht y hy, zero_add]
  rw [hdiff, real_inner_self_eq_norm_sq]

private lemma eq_zero_of_open_subset_integral_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S W : Set E} (hS_meas : MeasurableSet S) (hW_open : IsOpen W) (hW_sub : W ⊆ S)
    {f : E → ℝ} (hf_int : IntegrableOn f S volume)
    (hf_cont : ∀ y ∈ W, ContinuousAt f y) (hf_nonneg : ∀ y ∈ S, 0 ≤ f y)
    (hint : ∫ y in S, f y = 0) : EqOn f 0 W := by
  intro y hy
  by_contra hne
  have hpos : 0 < f y := lt_of_le_of_ne (hf_nonneg y (hW_sub hy)) (Ne.symm hne)
  obtain ⟨δ₁, hδ₁, hball_W⟩ := Metric.isOpen_iff.mp hW_open y hy
  obtain ⟨δ₂, hδ₂, hball_gt⟩ := Metric.continuousAt_iff.mp (hf_cont y hy) (f y / 2) (half_pos hpos)
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hB_sub : Metric.ball y δ ⊆ S :=
    (Metric.ball_subset_ball (min_le_left δ₁ δ₂)).trans (hball_W.trans hW_sub)
  have hB_low : ∀ z ∈ Metric.ball y δ, f y / 2 ≤ f z := fun z hz ↦ by
    have hdist := hball_gt (Metric.ball_subset_ball (min_le_right δ₁ δ₂) hz)
    rw [Real.dist_eq, abs_lt] at hdist; linarith [hdist.1]
  have hint_B_ge : (f y / 2) * volume.real (Metric.ball y δ) ≤ ∫ z in Metric.ball y δ, f z := by
    calc (f y / 2) * volume.real (Metric.ball y δ) = ∫ _ in Metric.ball y δ, (f y / 2) := by
          simp [mul_comm]
      _ ≤ ∫ z in Metric.ball y δ, f z :=
        setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
          (hf_int.mono_set hB_sub) measurableSet_ball hB_low
  have hint_B_le : ∫ z in Metric.ball y δ, f z ≤ ∫ z in S, f z :=
    setIntegral_mono_set hf_int (ae_restrict_of_forall_mem hS_meas hf_nonneg)
      (Eventually.of_forall fun z hz ↦ hB_sub hz)
  have hvol_pos : 0 < volume.real (Metric.ball y δ) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume y hδ).ne' measure_ball_lt_top.ne
  have hprod_pos : 0 < (f y / 2) * volume.real (Metric.ball y δ) := mul_pos (half_pos hpos) hvol_pos
  linarith

private lemma eq_zero_of_continuousOn_box_integral_eq_zero
    {a b : Fin d → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_open : IsOpen U) (hU_sub : U ⊆ euclideanBox a b)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_cont : ContinuousOn h (euclideanBox a b))
    (hh_nonneg : ∀ y ∈ euclideanBox a b, 0 ≤ h y) (hint : ∫ y in euclideanBox a b, h y = 0)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ U) : h y = 0 :=
  eq_zero_of_open_subset_integral_eq_zero (measurableSet_euclideanBox a b) hU_open hU_sub
    (hh_cont.integrableOn_compact (isCompact_euclideanBox a b))
    (fun _ hz ↦ hh_cont.continuousAt (mem_of_superset (hU_open.mem_nhds hz) hU_sub))
    hh_nonneg hint hy

private lemma eqOn_Icc_zero_of_continuousOn_of_intervalIntegral_eq_zero
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) {G : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Set.Icc t₁ t₂))
    (hG_nonneg : ∀ s ∈ Set.Icc t₁ t₂, 0 ≤ G s)
    (hint : ∫ s in t₁..t₂, G s = 0) : EqOn G 0 (Set.Icc t₁ t₂) := by
  have hint_Ioc : ∫ s in Set.Ioc t₁ t₂, G s = 0 := by
    rwa [intervalIntegral.integral_of_le ht₁₂.le] at hint
  have hIoo_zero : EqOn G 0 (Set.Ioo t₁ t₂) :=
    eq_zero_of_open_subset_integral_eq_zero measurableSet_Ioc isOpen_Ioo Set.Ioo_subset_Ioc_self
      ((hG_cont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
      (fun s hs ↦ hG_cont.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds hs)
        Set.Ioo_subset_Icc_self))
      (fun τ hτ ↦ hG_nonneg τ (Set.Ioc_subset_Icc_self hτ)) hint_Ioc
  intro t ht
  by_contra hne
  have hpos : 0 < G t := lt_of_le_of_ne (hG_nonneg t ht) (Ne.symm hne)
  obtain ⟨δ, hδ, hwithin⟩ :=
    Metric.continuousWithinAt_iff.mp (hG_cont t ht) (G t / 2) (half_pos hpos)
  let mid := (t₁ + t₂) / 2
  let τ := if t < mid then min (t + δ / 2) mid else max (t - δ / 2) mid
  have hτ_oo : τ ∈ Set.Ioo t₁ t₂ := by
    dsimp only [τ, mid]
    split_ifs with hlt
    · exact ⟨by linarith [ht.1, lt_min (by linarith : t < t + δ / 2) hlt],
        lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    · exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
        max_lt (by linarith [ht.2] : t - δ / 2 < t₂) (by linarith : (t₁ + t₂) / 2 < t₂)⟩
  have hτ_dist : dist τ t < δ := by
    rw [Real.dist_eq, abs_lt]
    dsimp only [τ, mid]
    split_ifs with hlt
    · exact ⟨by linarith [le_min (by linarith : t ≤ t + δ / 2) hlt.le],
        by linarith [min_le_left (t + δ / 2) ((t₁ + t₂) / 2)]⟩
    · exact ⟨by linarith [le_max_left (t - δ / 2) ((t₁ + t₂) / 2)],
        by linarith [max_le (by linarith : t - δ / 2 ≤ t) (by linarith : (t₁ + t₂) / 2 ≤ t)]⟩
  have hd := hwithin (Set.Ioo_subset_Icc_self hτ_oo) hτ_dist
  rw [Real.dist_eq, abs_lt] at hd
  have hGτ_zero : G τ = 0 := hIoo_zero hτ_oo
  linarith

/-- **Gradient identifiability from multi-trajectory loss**: if a family of stationary
Fokker--Planck trajectories `ρ^(m)` (`m : ι`) covers an open subset `U ⊆ euclideanBox a b` in the
sense that every `y ∈ U` has positive density `0 < ρ^(m)(y, t)` for some trajectory `m` and time
`t ∈ [t₁, t₂]` (`t₁ < t₂`), then any `C¹` potential `ψ` achieving zero continuous trajectory loss
on every trajectory satisfies `∇ψ(y) = ∇ψ_true(y)` for all `y ∈ U`. -/
theorem gradient_eq_of_forall_fpContinuousTrajectoryLoss_eq_zero
    {ι : Type*} {a b : Fin d → ℝ} (hab : a ≤ b) {σ t₁ t₂ r : ℝ} (hσ : σ ≠ 0) (ht₁₂ : t₁ < t₂)
    (hr : 0 < r)
    {ρ : ι → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ψ ψ_true : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_c1 : ContDiff ℝ 1 ψ) (hψ_true_c2 : ContDiff ℝ 2 ψ_true)
    (hρ_c1 : ∀ m, ContDiff ℝ 1 (Function.uncurry (ρ m)))
    (hρ_c2_space : ∀ m, ∀ t ∈ Set.Ioo (t₁ - r) (t₂ + r), ContDiff ℝ 2 (fun y ↦ ρ m y t))
    (hρ_pos : ∀ m, ∀ y ∈ euclideanBox a b, ∀ t ∈ Set.Ioo (t₁ - r) (t₂ + r), 0 < ρ m y t)
    (hfp : ∀ m, IsClassicalFokkerPlanckSolution (euclideanBox a b) (Set.Icc t₁ t₂)
      (fluctuationDissipationDrift (fun _ ↦ σ) ψ_true) (fun _ ↦ σ) (ρ m))
    (hbdy : ∀ m, ∀ t ∈ Set.Icc t₁ t₂, ∀ j : Fin d, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) →
        (ρ m y t • fpTransportVelocity (fun _ ↦ σ) (ρ m) ψ_true y t) j = 0)
    (hstat : ∀ m, ∀ t ∈ Set.Icc t₁ t₂, ∀ y ∈ euclideanBox a b,
      gradient (fun z ↦ Real.log (ρ m z t)) y + gradient ψ_true y = 0)
    (hloss : ∀ m, fpContinuousTrajectoryLoss (euclideanBox a b) σ t₁ t₂ (ρ m) ψ = 0)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_sub : U ⊆ euclideanBox a b)
    (hcover : ∀ y ∈ U, ∃ m, ∃ t ∈ Set.Icc t₁ t₂, 0 < ρ m y t) :
    ∀ y ∈ U, gradient ψ y = gradient ψ_true y := by
  let K := euclideanBox a b
  have hK_meas := measurableSet_euclideanBox a b
  have hσ2_pos : 0 < σ ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hσ) two_pos
  have hgrad_ψ : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hψ_c1.continuous_fderiv one_ne_zero)
  have hgrad_ψt : Continuous (gradient ψ_true) := continuous_gradient_of_contDiff2 hψ_true_c2
  intro y hyU
  obtain ⟨m, t, ht, hρ_yt⟩ := hcover y hyU
  have hres := fpContinuousTrajectoryLoss_residual_eq_fisher_of_stationary hab hσ ht₁₂.le hr
    hψ_c1 hψ_true_c2 (hρ_c1 m) (hρ_c2_space m) (hρ_pos m) (hfp m) (hbdy m) (hstat m)
  have hloss_m := hloss m
  rw [fpContinuousTrajectoryLoss_def, sq_eq_zero_iff] at hloss_m
  rw [hloss_m] at hres
  have hint_t_zero : ∫ s in t₁..t₂, ∫ z in K,
      ρ m z s * ‖gradient ψ z - gradient ψ_true z‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hres.symm).resolve_left hσ2_pos.ne'
  let g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun z s ↦
    ρ m z s * ‖gradient ψ z - gradient ψ_true z‖ ^ 2
  have hg_cont : ContinuousOn (Function.uncurry g) (K ×ˢ Set.uIcc t₁ t₂) :=
    (hρ_c1 m).continuous.continuousOn.mul
      (((hgrad_ψ.sub hgrad_ψt).comp_continuousOn continuousOn_fst).norm.pow 2)
  have hG_cont : ContinuousOn (fun s ↦ ∫ z in K, g z s) (Set.Icc t₁ t₂) := by
    have hc := continuousOn_box_integral_uIcc hg_cont
    rwa [Set.uIcc_of_le ht₁₂.le] at hc
  have hG_nonneg : ∀ s ∈ Set.Icc t₁ t₂, 0 ≤ ∫ z in K, g z s := fun s hs ↦
    setIntegral_nonneg hK_meas fun z hz ↦
      mul_nonneg (hρ_pos m z hz s ⟨by linarith [hs.1], by linarith [hs.2]⟩).le (sq_nonneg _)
  have hGt_zero : ∫ z in K, g z t = 0 :=
    eqOn_Icc_zero_of_continuousOn_of_intervalIntegral_eq_zero ht₁₂ hG_cont hG_nonneg
      hint_t_zero ht
  have hgt_cont : ContinuousOn (fun z ↦ g z t) K :=
    hg_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hz ↦ ⟨hz, by rwa [Set.uIcc_of_le ht₁₂.le]⟩
  have hgt_nonneg : ∀ z ∈ K, 0 ≤ g z t := fun z hz ↦
    mul_nonneg (hρ_pos m z hz t ⟨by linarith [ht.1], by linarith [ht.2]⟩).le (sq_nonneg _)
  have hgy_zero : g y t = 0 :=
    eq_zero_of_continuousOn_box_integral_eq_zero hU_open hU_sub hgt_cont hgt_nonneg hGt_zero hyU
  have hnorm_zero : ‖gradient ψ y - gradient ψ_true y‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hgy_zero).resolve_left hρ_yt.ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero))

/-- **Multi-trajectory energy-landscape identifiability** (Sections 3.1--3.2, lines 314--410):
when a collection of stationary Fokker--Planck trajectories `{ρ^(m)}_{m ∈ ι}` jointly covers an
open connected subset `U ⊆ euclideanBox a b` with strictly positive density (`0 < ρ^(m)(y, t)`),
any `C¹` potential `ψ` minimizing the continuous trajectory `L²` loss to zero on all trajectories
recovers the ground-truth potential `ψ_true` on `U` up to a single additive constant `c ∈ ℝ`. -/
theorem eq_add_const_of_forall_fpContinuousTrajectoryLoss_eq_zero
    {ι : Type*} {a b : Fin d → ℝ} (hab : a ≤ b) {σ t₁ t₂ r : ℝ} (hσ : σ ≠ 0) (ht₁₂ : t₁ < t₂)
    (hr : 0 < r)
    {ρ : ι → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ψ ψ_true : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_c1 : ContDiff ℝ 1 ψ) (hψ_true_c2 : ContDiff ℝ 2 ψ_true)
    (hρ_c1 : ∀ m, ContDiff ℝ 1 (Function.uncurry (ρ m)))
    (hρ_c2_space : ∀ m, ∀ t ∈ Set.Ioo (t₁ - r) (t₂ + r), ContDiff ℝ 2 (fun y ↦ ρ m y t))
    (hρ_pos : ∀ m, ∀ y ∈ euclideanBox a b, ∀ t ∈ Set.Ioo (t₁ - r) (t₂ + r), 0 < ρ m y t)
    (hfp : ∀ m, IsClassicalFokkerPlanckSolution (euclideanBox a b) (Set.Icc t₁ t₂)
      (fluctuationDissipationDrift (fun _ ↦ σ) ψ_true) (fun _ ↦ σ) (ρ m))
    (hbdy : ∀ m, ∀ t ∈ Set.Icc t₁ t₂, ∀ j : Fin d, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) →
        (ρ m y t • fpTransportVelocity (fun _ ↦ σ) (ρ m) ψ_true y t) j = 0)
    (hstat : ∀ m, ∀ t ∈ Set.Icc t₁ t₂, ∀ y ∈ euclideanBox a b,
      gradient (fun z ↦ Real.log (ρ m z t)) y + gradient ψ_true y = 0)
    (hloss : ∀ m, fpContinuousTrajectoryLoss (euclideanBox a b) σ t₁ t₂ (ρ m) ψ = 0)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hU_sub : U ⊆ euclideanBox a b)
    (hcover : ∀ y ∈ U, ∃ m, ∃ t ∈ Set.Icc t₁ t₂, 0 < ρ m y t) :
    ∃ c : ℝ, ∀ y ∈ U, ψ y = ψ_true y + c := by
  have hgrad := gradient_eq_of_forall_fpContinuousTrajectoryLoss_eq_zero hab hσ ht₁₂ hr
    hψ_c1 hψ_true_c2 hρ_c1 hρ_c2_space hρ_pos hfp hbdy hstat hloss hU_open hU_sub hcover
  let η : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ψ y - ψ_true y
  have hη_diff : Differentiable ℝ η :=
    (hψ_c1.differentiable one_ne_zero).sub (hψ_true_c2.differentiable two_ne_zero)
  have hfderiv_zero : ∀ y ∈ U, fderiv ℝ η y = 0 := fun y hy ↦ by
    have hfd : fderiv ℝ η y = fderiv ℝ ψ y - fderiv ℝ ψ_true y :=
      fderiv_sub (hψ_c1.differentiable one_ne_zero y) (hψ_true_c2.differentiable two_ne_zero y)
    rw [hfd, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.injective (hgrad y hy),
      sub_self]
  obtain ⟨y₀, hy₀⟩ := hU_conn.1
  let c : ℝ := η y₀
  let u : Set (EuclideanSpace ℝ (Fin d)) := {y ∈ U | η y = c}
  let v : Set (EuclideanSpace ℝ (Fin d)) := {y ∈ U | η y ≠ c}
  have hu_open : IsOpen u := by
    refine Metric.isOpen_iff.mpr fun y hy ↦ ?_
    obtain ⟨δ, hδ, hball_U⟩ := Metric.isOpen_iff.mp hU_open y hy.1
    refine ⟨δ, hδ, fun z hz ↦ ⟨hball_U hz, ?_⟩⟩
    have hle := (convex_ball y δ).norm_image_sub_le_of_norm_fderivWithin_le
      hη_diff.differentiableOn (C := 0) (fun w hw ↦ by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, hfderiv_zero w (hball_U hw), norm_zero])
      (Metric.mem_ball_self hδ) hz
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
    exact hle.trans hy.2
  have hv_open : IsOpen v :=
    hU_open.inter (isClosed_singleton.isOpen_compl.preimage hη_diff.continuous)
  have hsub_uv : U ⊆ u ∪ v := fun y hy ↦ by
    by_cases h : η y = c
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, h⟩
  have hUv_empty : ¬ (U ∩ v).Nonempty := fun hUv ↦ by
    obtain ⟨z, _, hzu, hzv⟩ := hU_conn.2 u v hu_open hv_open hsub_uv ⟨y₀, hy₀, hy₀, rfl⟩ hUv
    exact hzv.2 hzu.2
  refine ⟨c, fun y hy ↦ ?_⟩
  have hy_eq : η y = c := by by_contra hne; exact hUv_empty ⟨y, hy, hy, hne⟩
  dsimp only [η] at hy_eq; linarith

end ContinuousTrajectoryLossAndIdentifiability

/-! ### 5. Non-Vacuity Witness: 1D Neumann Cosine Relaxation -/

section NeumannCosineWitness

/-- Explicit 1D Neumann cosine relaxation solution
`ρ_cos(σ, x, t) = 1 + (1 / 2) exp(-(σ² / 2) π² t) cos(π x₀)` on `[0, 1]` with `ψ = 0`. -/
noncomputable def neumannCosineDensity
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : ℝ :=
  1 + (1 / 2) * Real.exp (-(σ ^ 2 / 2) * Real.pi ^ 2 * t) * Real.cos (Real.pi * x 0)

/-- Definitional expansion of `neumannCosineDensity`. -/
theorem neumannCosineDensity_def (σ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    neumannCosineDensity σ x t =
      1 + (1 / 2) * Real.exp (-(σ ^ 2 / 2) * Real.pi ^ 2 * t) * Real.cos (Real.pi * x 0) := by rfl

/-- Strict positivity `0 < neumannCosineDensity σ x t` whenever `0 < σ` and
`-(1 / (σ² π²)) < t` (in particular, for all `t ≥ 0`). -/
theorem neumannCosineDensity_pos
    {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin 1)) {t : ℝ}
    (ht : -(1 / (σ ^ 2 * Real.pi ^ 2)) < t) :
    0 < neumannCosineDensity σ x t := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hexp_arg : -(σ ^ 2 / 2) * Real.pi ^ 2 * t < 1 / 2 := by
    have h1 := mul_lt_mul_of_pos_left ht (show 0 < (σ ^ 2 / 2) * Real.pi ^ 2 by positivity)
    have h2 : (σ ^ 2 / 2) * Real.pi ^ 2 * (-(1 / (σ ^ 2 * Real.pi ^ 2))) = -(1 / 2) := by
      field_simp [hσ2.ne', hpi2.ne']
    linarith
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hexp_lt := (Real.exp_lt_exp.mpr hexp_arg).trans_le hexp_half
  have hexp_pos := Real.exp_pos (-(σ ^ 2 / 2) * Real.pi ^ 2 * t)
  have hcos_ge := Real.neg_one_le_cos (Real.pi * x 0)
  rw [neumannCosineDensity_def]; nlinarith

private lemma contDiff_uncurry_neumannCosineDensity (σ : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (neumannCosineDensity σ)) :=
  contDiff_const.add ((contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))).mul
    (Real.contDiff_cos.comp (contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst))))

private lemma hasGradientAt_pi_coord0 (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.pi * z 0)
      (Real.pi • EuclideanSpace.single 0 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 1)) x := by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := x)).congr_fderiv ?_
    ext w; simp [EuclideanSpace.inner_single_left]
  simpa using h0.const_mul Real.pi

/-- Exact spatial gradient of `neumannCosineDensity`:
`∇_x ρ_cos(σ, x, t) = (-(1 / 2) π exp(-(σ² / 2) π² t) sin(π x₀)) • e₀`. -/
theorem gradient_neumannCosineDensity (σ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    gradient (fun z ↦ neumannCosineDensity σ z t) x =
      (-(1 / 2) * Real.pi * Real.exp (-(σ ^ 2 / 2) * Real.pi ^ 2 * t) *
        Real.sin (Real.pi * x 0)) • EuclideanSpace.single 0 1 := by
  have hcos : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (Real.pi * z 0))
      ((-Real.sin (Real.pi * x 0)) • (Real.pi • EuclideanSpace.single 0 1)) x := by
    have harg := (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_pi_coord0 x))
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((Real.hasDerivAt_cos (Real.pi * x 0)).comp_hasFDerivAt x harg).congr_fderiv ?_
    ext w; simp [smul_smul, mul_comm]
  let c := (1 / 2) * Real.exp (-(σ ^ 2 / 2) * Real.pi ^ 2 * t)
  have htot : HasGradientAt (fun z ↦ neumannCosineDensity σ z t)
      (c • ((-Real.sin (Real.pi * x 0)) • (Real.pi • EuclideanSpace.single 0 1))) x := by
    rw [hasGradientAt_iff_hasFDerivAt] at hcos ⊢
    simpa [neumannCosineDensity_def, c] using (hcos.const_mul c).const_add (1 : ℝ)
  rw [htot.gradient, smul_smul, smul_smul]; congr 1; dsimp only [c]; ring

/-- Vanishing normal boundary flux of `neumannCosineDensity` on the unit interval `[0, 1]`
under `ψ = 0`. -/
theorem neumannCosine_no_flux {σ : ℝ} (hσ : 0 < σ) {t : ℝ}
    (ht : -(1 / (σ ^ 2 * Real.pi ^ 2)) < t) (j : Fin 1) (x : EuclideanSpace ℝ (Fin 1))
    (hface : x j = (fun _ : Fin 1 ↦ (0 : ℝ)) j ∨ x j = (fun _ : Fin 1 ↦ (1 : ℝ)) j) :
    (neumannCosineDensity σ x t •
      fpTransportVelocity (fun _ ↦ σ) (neumannCosineDensity σ) 0 x t) j = 0 := by
  have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
  have hsin : Real.sin (Real.pi * x 0) = 0 := by
    rcases hface with hx | hx <;> simp [hx]
  have hgrad_ρ : gradient (fun z ↦ neumannCosineDensity σ z t) x = 0 := by
    rw [gradient_neumannCosineDensity, hsin]; simp
  have hρ_diff : DifferentiableAt ℝ (fun z ↦ neumannCosineDensity σ z t) x :=
    (((contDiff_uncurry_neumannCosineDensity σ).comp
      (contDiff_id.prodMk contDiff_const)).of_le le_top).differentiable one_ne_zero x
  have hgrad_log : gradient (fun y ↦ Real.log (neumannCosineDensity σ y t)) x = 0 := by
    rw [gradient_log_density (neumannCosineDensity_pos hσ x ht).ne' hρ_diff, hgrad_ρ, smul_zero]
  have hgrad_0 : gradient (0 : EuclideanSpace ℝ (Fin 1) → ℝ) = 0 := gradient_fun_const' 0
  simp [fpTransportVelocity_def, hgrad_log, hgrad_0]

/-- `neumannCosineDensity σ` solves the classical Fokker--Planck PDE on `Set.univ × Set.univ`
with zero potential `ψ = 0` and constant noise `σ`. -/
theorem isClassicalFokkerPlanckSolution_neumannCosineDensity (σ : ℝ) :
    IsClassicalFokkerPlanckSolution (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) Set.univ
      (fluctuationDissipationDrift (fun _ ↦ σ) 0) (fun _ ↦ σ) (neumannCosineDensity σ) := by
  intro x _ t _
  have hdrift : (fun y ↦ neumannCosineDensity σ y t • fluctuationDissipationDrift (fun _ ↦ σ) 0 y) =
      0 := by ext y; simp
  rw [hdrift, euclideanDiv_zero, add_zero]
  let k := -(1 / 2) * Real.pi * Real.exp (-(σ ^ 2 / 2) * Real.pi ^ 2 * t)
  have hsin_grad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦
      σ ^ 2 * k * Real.sin (Real.pi * z 0))
      ((σ ^ 2 * k * Real.pi * Real.cos (Real.pi * x 0)) • EuclideanSpace.single 0 1) x := by
    have harg := (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_pi_coord0 x))
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((Real.hasDerivAt_sin (Real.pi * x 0)).comp_hasFDerivAt x harg).const_mul
      (σ ^ 2 * k)).congr_fderiv ?_
    ext w
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      smul_eq_mul]; ring
  have hdiv_eq : euclideanDiv (fun y : EuclideanSpace ℝ (Fin 1) ↦
      σ ^ 2 • gradient (fun z ↦ neumannCosineDensity σ z t) y) x =
      σ ^ 2 * k * Real.pi * Real.cos (Real.pi * x 0) := by
    have hvec : (fun y : EuclideanSpace ℝ (Fin 1) ↦
        σ ^ 2 • gradient (fun z ↦ neumannCosineDensity σ z t) y) =
        fun y ↦ (σ ^ 2 * k * Real.sin (Real.pi * y 0)) • EuclideanSpace.single 0 1 := by
      ext y j; simp only [gradient_neumannCosineDensity, PiLp.smul_apply, smul_eq_mul]
      dsimp only [k]; ring
    rw [hvec, euclideanDiv_smul hsin_grad.differentiableAt (differentiableAt_const _),
      euclideanDiv_const, mul_zero, zero_add, hsin_grad.gradient,
      real_inner_smul_left, EuclideanSpace.inner_single_left]; simp
  have htime_d : HasDerivAt (fun s ↦ neumannCosineDensity σ x s)
      (-(σ ^ 2 / 2) * Real.pi ^ 2 * ((1 / 2) * Real.exp (-(σ ^ 2 / 2) * Real.pi ^ 2 * t) *
        Real.cos (Real.pi * x 0))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(σ ^ 2 / 2) * Real.pi ^ 2 * s)
        (-(σ ^ 2 / 2) * Real.pi ^ 2) t :=
      ((hasDerivAt_id t).const_mul (-(σ ^ 2 / 2) * Real.pi ^ 2)).congr_deriv (by ring)
    have hmul := (((Real.hasDerivAt_exp (-(σ ^ 2 / 2) * Real.pi ^ 2 * t)).comp t hlin).const_mul
      (1 / 2)).mul_const (Real.cos (Real.pi * x 0))
    refine (hmul.const_add 1).congr_deriv ?_; ring
  rw [htime_d.deriv, hdiv_eq]; dsimp only [k]; ring

/-- Vanishing continuous trajectory loss on `[0, 1]` over `t ∈ [0, 1]` for `neumannCosineDensity`.
-/
theorem fpContinuousTrajectoryLoss_neumannCosineDensity_eq_zero {σ : ℝ} (hσ : 0 < σ) :
    fpContinuousTrajectoryLoss
      (euclideanBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)))
      σ 0 1 (neumannCosineDensity σ) 0 = 0 :=
  fpContinuousTrajectoryLoss_eq_zero_of_fokkerPlanck (fun _ ↦ zero_le_one) hσ.ne' zero_le_one
    (show 0 < 1 / (σ ^ 2 * Real.pi ^ 2) by positivity) contDiff_const
    ((contDiff_uncurry_neumannCosineDensity σ).of_le le_top)
    (fun t _ ↦ ((contDiff_uncurry_neumannCosineDensity σ).comp
      (contDiff_id.prodMk contDiff_const)).of_le le_top)
    (fun y _ t ht ↦ neumannCosineDensity_pos hσ y (by linarith [ht.1]))
    (fun x _ t _ ↦ isClassicalFokkerPlanckSolution_neumannCosineDensity σ x trivial t trivial)
    (fun t ht j x _ hface ↦ neumannCosine_no_flux hσ
      (by linarith [ht.1, show 0 < 1 / (σ ^ 2 * Real.pi ^ 2) by positivity]) j x hface)

/-- **Joint non-vacuity witness for multi-trajectory identifiability**: on `[0, 1]` with `σ > 0`,
any `C¹` potential `ψ` whose continuous trajectory loss vanishes on the stationary equilibrium
limit `ρ_ss(x, t) = 1` of `neumannCosineDensity σ` over `[0, 1]` is constant on `(0, 1)`. -/
theorem nonvacuity_neumannCosineIdentifiability
    {σ : ℝ} (hσ : 0 < σ) {ψ : EuclideanSpace ℝ (Fin 1) → ℝ} (hψ_c1 : ContDiff ℝ 1 ψ)
    (hloss : fpContinuousTrajectoryLoss
      (euclideanBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)))
      σ 0 1 (fun _ _ ↦ 1) ψ = 0) :
    ∃ c : ℝ,
      ∀ y ∈ interior (euclideanBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))),
        ψ y = c := by
  have hint_conn : IsConnected
      (interior (euclideanBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)))) := by
    rw [interior_euclideanBox]
    refine Convex.isConnected (fun x hx y hy u v hu hv huv j ↦
      convex_Ioo 0 1 (hx j) (hy j) hu hv huv)
      ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1 / 2), fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨c, hc⟩ := eq_add_const_of_forall_fpContinuousTrajectoryLoss_eq_zero
    (ι := Unit) (ψ_true := fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) (fun _ ↦ zero_le_one)
    hσ.ne' zero_lt_one zero_lt_one hψ_c1 contDiff_const
    (fun _ ↦ contDiff_const) (fun _ _ _ ↦ contDiff_const) (fun _ _ _ _ _ ↦ zero_lt_one)
    (fun _ _ _ _ _ ↦ by simp [fluctuationDissipationDrift_def])
    (fun _ _ _ _ _ _ ↦ by simp [fpTransportVelocity_def])
    (fun _ _ _ _ _ ↦ by simp) (fun _ ↦ hloss) isOpen_interior hint_conn interior_subset
    (fun _ _ ↦ ⟨(), 0, ⟨le_rfl, zero_le_one⟩, zero_lt_one⟩)
  exact ⟨c, fun y hy ↦ by linarith [hc y hy]⟩

end NeumannCosineWitness
end Papers.arxiv_2607_07919
