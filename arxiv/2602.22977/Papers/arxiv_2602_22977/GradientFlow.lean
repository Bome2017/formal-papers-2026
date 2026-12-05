module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanchun Wang, Ronojoy Adhikari, Michael E.
   Cates, "Coupling between Phase Separation and Geometry on a Closed Elastic Curve: Free Energy
   Minimization and Dynamics", arXiv:2602.22977 (v2), https://arxiv.org/abs/2602.22977, DOI:
   https://doi.org/10.1063/5.0331589. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22977.FirstVariation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coupled Willmore-Cahn-Hilliard Gradient Flow, Dissipation, and Invariants

This module formalizes the coupled fourth-order Willmore-Cahn-Hilliard gradient-flow PDE system on
a closed planar elastic curve (`GradientFlowTrajectory`), monotonic free-energy dissipation
(`HasDerivAt` and `AntitoneOn`), and exact continuous conservation of topological turning number,
total concentration mass, dimensionless coverage, and geometric loop closure from H. Wang,
R. Adhikari, and M. E. Cates, *Coupling between Phase Separation and Geometry on a Closed Elastic
Curve: Free Energy Minimization and Dynamics* (`arXiv:2602.22977v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.22977».energyDissipationDensity_eq`,
  `Papers.«arxiv-2602.22977».integral_energyDissipationRate_eq`,
  `Papers.«arxiv-2602.22977».integral_energyDissipationRate_nonpos`: pointwise and periodic
  integral free-energy dissipation rate identities and nonpositivity for $M \ge 0, h \ge 0$.
* `Papers.«arxiv-2602.22977».turningRate_eq_deriv`,
  `Papers.«arxiv-2602.22977».integral_turningRate_eq_zero`,
  `Papers.«arxiv-2602.22977».massRate_eq_deriv`,
  `Papers.«arxiv-2602.22977».integral_massRate_eq_zero`,
  `Papers.«arxiv-2602.22977».closureIntegrandRate_eq`,
  `Papers.«arxiv-2602.22977».integral_closureIntegrandRate_eq`,
  `Papers.«arxiv-2602.22977».closureVector_eq_zero_of_hasDerivAt_rot90`: pointwise divergence
  identities and rotational invariance of loop closure.
* `Papers.«arxiv-2602.22977».GradientFlowTrajectory`: smooth closed-loop solution to the coupled
  overdamped Willmore-Cahn-Hilliard PDE system (`eq:evolution_gkc`, `eq:vt_vn`), with
  `hasDerivAt_ndTotalEnergy`, `antitoneOn_ndTotalEnergy`, `hasDerivAt_totalTurning`,
  `totalTurning_const`, `hasDerivAt_totalConcentration`, `totalConcentration_const`,
  `dimensionlessCoverage_const`, `hasDerivAt_closureVector`, and `isClosedLoop_of_init`.

## Source correspondence

* Section II.E (`sec: nondim`, lines 409–441; `eq:evolution_gkc`, `eq:vt_vn`): coupled
  Willmore-Cahn-Hilliard gradient-flow PDE system and global constraints.
* Section V.C (line 750): monotonic free-energy dissipation.
* Appendix D.2 (`secapp: numerical`, lines 1385–1420; `eq:dXdt_raw`): exact continuous invariants
  of turning number, total concentration mass, and geometric loop closure.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_22977

open Real MeasureTheory intervalIntegral Filter Topology Set Function
open scoped RealInnerProductSpace

/-! ### Section 1: Pointwise and Integral Free-Energy Dissipation Identities -/

/-- Pointwise divergence decomposition of the total free-energy rate density along the overdamped
Willmore-Cahn-Hilliard gradient flow:
$(F_t v_t + F_n v_n)h + \mu(M\partial_s^2\mu)h = -(v_t^2 + v_n^2 + M(\partial_s\mu)^2)h +
\partial_\sigma(M\mu\partial_s\mu)$. -/
theorem energyDissipationDensity_eq (α β ε κ₀ M : ℝ) (h₀ : ℝ → ℝ) {h μ : ℝ → ℝ}
    (κ c : ℝ → ℝ) {σ : ℝ} (hh : h σ ≠ 0) (hμ : DifferentiableAt ℝ μ σ)
    (hdμ : DifferentiableAt ℝ (arcDeriv h μ) σ) :
    (totalForceT α β ε κ₀ h₀ h κ c σ * overdampedVelT α β ε κ₀ h₀ h κ c σ +
        totalForceN α β ε κ₀ h₀ h κ c σ * overdampedVelN α β ε κ₀ h₀ h κ c σ) * h σ +
      μ σ * (M * arcDeriv2 h μ σ) * h σ =
    -(((overdampedVelT α β ε κ₀ h₀ h κ c σ) ^ 2 +
        (overdampedVelN α β ε κ₀ h₀ h κ c σ) ^ 2 + M * (arcDeriv h μ σ) ^ 2) * h σ) +
      deriv (fun s ↦ M * μ s * arcDeriv h μ s) σ := by
  have hprod : HasDerivAt (fun s ↦ (M * μ s) * arcDeriv h μ s)
      ((M * deriv μ σ) * arcDeriv h μ σ + (M * μ σ) * deriv (arcDeriv h μ) σ) σ :=
    (hμ.hasDerivAt.const_mul M).mul hdμ.hasDerivAt
  have hd1 : deriv μ σ = h σ * arcDeriv h μ σ := (mul_arcDeriv_eq_deriv h μ hh).symm
  have hd2 : deriv (arcDeriv h μ) σ = h σ * arcDeriv2 h μ σ :=
    (mul_arcDeriv2_eq_deriv h μ hh).symm
  have hvt := overdampedVelT_eq_neg_totalForceT α β ε κ₀ h₀ h κ c σ
  have hvn := overdampedVelN_eq_neg_totalForceN α β ε κ₀ h₀ h κ c σ
  rw [hprod.deriv, hd1, hd2, hvt, hvn]; ring

/-- Exact integral energy dissipation identity for the coupled Willmore-Cahn-Hilliard gradient
flow on a closed loop:
$\int_0^{2\pi} [(F_t v_t + F_n v_n)h + \mu(M\partial_s^2\mu)h]\,d\sigma =
-\int_0^{2\pi} (v_t^2 + v_n^2 + M(\partial_s\mu)^2)h\,d\sigma$. -/
theorem integral_energyDissipationRate_eq (α β ε κ₀ M : ℝ) (h₀ : ℝ → ℝ) {h κ c μ : ℝ → ℝ}
    (hh : ∀ σ ∈ uIcc (0 : ℝ) (2 * π), h σ ≠ 0)
    (hμ : ∀ σ ∈ uIcc (0 : ℝ) (2 * π), DifferentiableAt ℝ μ σ)
    (hdμ : ∀ σ ∈ uIcc (0 : ℝ) (2 * π), DifferentiableAt ℝ (arcDeriv h μ) σ)
    (hint_lhs : IntervalIntegrable
      (fun σ ↦ (totalForceT α β ε κ₀ h₀ h κ c σ * overdampedVelT α β ε κ₀ h₀ h κ c σ +
          totalForceN α β ε κ₀ h₀ h κ c σ * overdampedVelN α β ε κ₀ h₀ h κ c σ) * h σ +
        μ σ * (M * arcDeriv2 h μ σ) * h σ)
      volume 0 (2 * π))
    (hint_rhs : IntervalIntegrable
      (fun σ ↦ ((overdampedVelT α β ε κ₀ h₀ h κ c σ) ^ 2 +
          (overdampedVelN α β ε κ₀ h₀ h κ c σ) ^ 2 + M * (arcDeriv h μ σ) ^ 2) * h σ)
      volume 0 (2 * π))
    (hper : M * μ (2 * π) * arcDeriv h μ (2 * π) = M * μ 0 * arcDeriv h μ 0) :
    (∫ σ in (0 : ℝ)..(2 * π),
        ((totalForceT α β ε κ₀ h₀ h κ c σ * overdampedVelT α β ε κ₀ h₀ h κ c σ +
            totalForceN α β ε κ₀ h₀ h κ c σ * overdampedVelN α β ε κ₀ h₀ h κ c σ) * h σ +
          μ σ * (M * arcDeriv2 h μ σ) * h σ)) =
      -∫ σ in (0 : ℝ)..(2 * π),
        ((overdampedVelT α β ε κ₀ h₀ h κ c σ) ^ 2 +
          (overdampedVelN α β ε κ₀ h₀ h κ c σ) ^ 2 + M * (arcDeriv h μ σ) ^ 2) * h σ := by
  have hsum : (∫ σ in (0 : ℝ)..(2 * π),
        ((totalForceT α β ε κ₀ h₀ h κ c σ * overdampedVelT α β ε κ₀ h₀ h κ c σ +
            totalForceN α β ε κ₀ h₀ h κ c σ * overdampedVelN α β ε κ₀ h₀ h κ c σ) * h σ +
          μ σ * (M * arcDeriv2 h μ σ) * h σ)) +
      (∫ σ in (0 : ℝ)..(2 * π),
        ((overdampedVelT α β ε κ₀ h₀ h κ c σ) ^ 2 +
          (overdampedVelN α β ε κ₀ h₀ h κ c σ) ^ 2 + M * (arcDeriv h μ σ) ^ 2) * h σ) = 0 := by
    rw [← intervalIntegral.integral_add hint_lhs hint_rhs]
    exact integral_eq_zero_of_eq_deriv_of_two_pi_eq (F := fun s ↦ M * μ s * arcDeriv h μ s)
      (fun σ hσ ↦ ((hμ σ hσ).const_mul M).mul (hdμ σ hσ))
      (fun σ hσ ↦ by
        linarith [energyDissipationDensity_eq α β ε κ₀ M h₀ κ c (hh σ hσ) (hμ σ hσ) (hdμ σ hσ)])
      (hint_lhs.add hint_rhs) hper
  linarith

/-- Monotonic free-energy dissipation along the coupled gradient flow: for $M \ge 0$ and
$h(\sigma) \ge 0$ on $[0, 2\pi]$, the total energy dissipation rate is nonpositive. -/
theorem integral_energyDissipationRate_nonpos (α β ε κ₀ : ℝ) {M : ℝ} (h₀ : ℝ → ℝ)
    {h κ c μ : ℝ → ℝ}
    (hM : 0 ≤ M) (hh_nonneg : ∀ σ ∈ Icc (0 : ℝ) (2 * π), 0 ≤ h σ)
    (hh : ∀ σ ∈ uIcc (0 : ℝ) (2 * π), h σ ≠ 0)
    (hμ : ∀ σ ∈ uIcc (0 : ℝ) (2 * π), DifferentiableAt ℝ μ σ)
    (hdμ : ∀ σ ∈ uIcc (0 : ℝ) (2 * π), DifferentiableAt ℝ (arcDeriv h μ) σ)
    (hint_lhs : IntervalIntegrable
      (fun σ ↦ (totalForceT α β ε κ₀ h₀ h κ c σ * overdampedVelT α β ε κ₀ h₀ h κ c σ +
          totalForceN α β ε κ₀ h₀ h κ c σ * overdampedVelN α β ε κ₀ h₀ h κ c σ) * h σ +
        μ σ * (M * arcDeriv2 h μ σ) * h σ)
      volume 0 (2 * π))
    (hint_rhs : IntervalIntegrable
      (fun σ ↦ ((overdampedVelT α β ε κ₀ h₀ h κ c σ) ^ 2 +
          (overdampedVelN α β ε κ₀ h₀ h κ c σ) ^ 2 + M * (arcDeriv h μ σ) ^ 2) * h σ)
      volume 0 (2 * π))
    (hper : M * μ (2 * π) * arcDeriv h μ (2 * π) = M * μ 0 * arcDeriv h μ 0) :
    (∫ σ in (0 : ℝ)..(2 * π),
        ((totalForceT α β ε κ₀ h₀ h κ c σ * overdampedVelT α β ε κ₀ h₀ h κ c σ +
            totalForceN α β ε κ₀ h₀ h κ c σ * overdampedVelN α β ε κ₀ h₀ h κ c σ) * h σ +
          μ σ * (M * arcDeriv2 h μ σ) * h σ)) ≤ 0 := by
  rw [integral_energyDissipationRate_eq α β ε κ₀ M h₀ hh hμ hdμ hint_lhs hint_rhs hper,
    neg_nonpos]
  refine intervalIntegral.integral_nonneg (by positivity) fun σ hσ ↦ ?_
  have h1 : 0 ≤ (overdampedVelT α β ε κ₀ h₀ h κ c σ) ^ 2 +
      (overdampedVelN α β ε κ₀ h₀ h κ c σ) ^ 2 + M * (arcDeriv h μ σ) ^ 2 := by positivity
  exact mul_nonneg h1 (hh_nonneg σ hσ)

/-! ### Section 2: Divergence Identities for Turning Number, Mass, and Loop Closure -/

/-- Pointwise divergence identity for the turning-number integrand evolution rate:
$(\partial_t \kappa)h + \kappa(\partial_t h) = \partial_\sigma(\partial_s v_n + \kappa v_t)$. -/
theorem turningRate_eq_deriv {h κ v_t v_n : ℝ → ℝ} {σ : ℝ} (hh : h σ ≠ 0)
    (hdvn : DifferentiableAt ℝ (arcDeriv h v_n) σ) (hκ : DifferentiableAt ℝ κ σ)
    (hvt : DifferentiableAt ℝ v_t σ) :
    curvatureEvolutionRate h κ v_t v_n σ * h σ + κ σ * stretchEvolutionRate h κ v_t v_n σ =
      deriv (angleEvolutionRate h κ v_t v_n) σ := by
  rw [(hasDerivAt_angleEvolutionRate hdvn hκ hvt).deriv,
    curvatureEvolutionRate_mul_stretch hh, stretchEvolutionRate_eq_deriv_sub hh]
  ring

/-- Exact integral conservation rate of the total turning integral on a closed periodic loop:
$\int_0^{2\pi} ((\partial_t \kappa)h + \kappa\partial_t h)\,d\sigma = 0$. -/
theorem integral_turningRate_eq_zero {h κ v_t v_n : ℝ → ℝ}
    (hh : ∀ σ ∈ uIcc (0 : ℝ) (2 * π), h σ ≠ 0)
    (hdvn : ∀ σ ∈ uIcc (0 : ℝ) (2 * π), DifferentiableAt ℝ (arcDeriv h v_n) σ)
    (hκ : ∀ σ ∈ uIcc (0 : ℝ) (2 * π), DifferentiableAt ℝ κ σ)
    (hvt : ∀ σ ∈ uIcc (0 : ℝ) (2 * π), DifferentiableAt ℝ v_t σ)
    (hint : IntervalIntegrable
      (fun σ ↦ curvatureEvolutionRate h κ v_t v_n σ * h σ +
        κ σ * stretchEvolutionRate h κ v_t v_n σ)
      volume 0 (2 * π))
    (hper : angleEvolutionRate h κ v_t v_n (2 * π) = angleEvolutionRate h κ v_t v_n 0) :
    (∫ σ in (0 : ℝ)..(2 * π),
        (curvatureEvolutionRate h κ v_t v_n σ * h σ +
          κ σ * stretchEvolutionRate h κ v_t v_n σ)) = 0 :=
  integral_eq_zero_of_eq_deriv_of_two_pi_eq
    (fun σ hσ ↦ differentiableAt_angleEvolutionRate (hdvn σ hσ) (hκ σ hσ) (hvt σ hσ))
    (fun σ hσ ↦ turningRate_eq_deriv (hh σ hσ) (hdvn σ hσ) (hκ σ hσ) (hvt σ hσ))
    hint hper

/-- Pointwise divergence identity for the total concentration mass integrand evolution rate:
$(\partial_t c)h + c(\partial_t h) = \partial_\sigma(M\partial_s \mu)$. -/
theorem massRate_eq_deriv (M : ℝ) {h κ c v_t v_n μ : ℝ → ℝ} {σ : ℝ} (hh : h σ ≠ 0) :
    concentrationEvolutionRate M h κ c v_t v_n μ σ * h σ +
        c σ * stretchEvolutionRate h κ v_t v_n σ =
      deriv (fun s ↦ M * arcDeriv h μ s) σ := by
  rw [concentrationEvolutionRate_mul_stretch_add, deriv_const_mul_field,
    ← mul_arcDeriv2_eq_deriv h μ hh]
  ring

/-- Exact integral conservation rate of total concentration mass on a closed periodic loop:
$\int_0^{2\pi} ((\partial_t c)h + c\partial_t h)\,d\sigma = 0$. -/
theorem integral_massRate_eq_zero (M : ℝ) {h κ c v_t v_n μ : ℝ → ℝ}
    (hh : ∀ σ ∈ uIcc (0 : ℝ) (2 * π), h σ ≠ 0)
    (hdμ : ∀ σ ∈ uIcc (0 : ℝ) (2 * π), DifferentiableAt ℝ (arcDeriv h μ) σ)
    (hint : IntervalIntegrable
      (fun σ ↦ concentrationEvolutionRate M h κ c v_t v_n μ σ * h σ +
        c σ * stretchEvolutionRate h κ v_t v_n σ)
      volume 0 (2 * π))
    (hper : M * arcDeriv h μ (2 * π) = M * arcDeriv h μ 0) :
    (∫ σ in (0 : ℝ)..(2 * π),
        (concentrationEvolutionRate M h κ c v_t v_n μ σ * h σ +
          c σ * stretchEvolutionRate h κ v_t v_n σ)) = 0 :=
  integral_eq_zero_of_eq_deriv_of_two_pi_eq
    (fun σ hσ ↦ (hdμ σ hσ).const_mul M)
    (fun σ hσ ↦ massRate_eq_deriv M (hh σ hσ))
    hint hper

/-- Pointwise vector divergence identity for the time derivative of the closure integrand
$h\mathbf{T}$ under tangent-angle rate $\omega + \partial_s v_n + \kappa v_t$ and stretch rate
$h(\partial_s v_t - \kappa v_n)$:
$(\omega + \partial_s v_n + \kappa v_t)h\mathbf{N} + h(\partial_s v_t - \kappa v_n)\mathbf{T} =
\omega h\mathbf{N} + \partial_\sigma(v_t\mathbf{T} + v_n\mathbf{N})$. -/
theorem closureIntegrandRate_eq (ω : ℝ) {h κ θ v_t v_n : ℝ → ℝ} {σ : ℝ} (hh : h σ ≠ 0)
    (hκ : κ σ = arcDeriv h θ σ) (hθ : DifferentiableAt ℝ θ σ)
    (hvt : DifferentiableAt ℝ v_t σ) (hvn : DifferentiableAt ℝ v_n σ) :
    ((ω + angleEvolutionRate h κ v_t v_n σ) * h σ) • unitNormalVec (θ σ) +
        stretchEvolutionRate h κ v_t v_n σ • unitTangentVec (θ σ) =
      (ω * h σ) • unitNormalVec (θ σ) +
        deriv (fun s ↦ curveVelocity (θ s) (v_t s) (v_n s)) σ := by
  rw [deriv_curveVelocity_eq hh hκ hθ hvt hvn, add_mul, add_smul,
    mul_comm (angleEvolutionRate h κ v_t v_n σ) (h σ)]
  abel

/-- Integral identity for the rate of change of the closure vector on a periodic loop:
$\int_0^{2\pi} [(\omega + \partial_s v_n + \kappa v_t)h\mathbf{N} +
h(\partial_s v_t - \kappa v_n)\mathbf{T}]\,d\sigma =
\omega\,\mathrm{rot}_{90}(\mathbf{X}_{\mathrm{closure}})$. -/
theorem integral_closureIntegrandRate_eq (ω : ℝ) {h κ θ v_t v_n : ℝ → ℝ}
    (hh_cont : Continuous h) (hθ_cont : Continuous θ)
    (hh : ∀ σ ∈ uIcc (0 : ℝ) (2 * π), h σ ≠ 0)
    (hκ : ∀ σ ∈ uIcc (0 : ℝ) (2 * π), κ σ = arcDeriv h θ σ)
    (hθ : ∀ σ ∈ uIcc (0 : ℝ) (2 * π), DifferentiableAt ℝ θ σ)
    (hvt : ∀ σ ∈ uIcc (0 : ℝ) (2 * π), DifferentiableAt ℝ v_t σ)
    (hvn : ∀ σ ∈ uIcc (0 : ℝ) (2 * π), DifferentiableAt ℝ v_n σ)
    (hint_deriv : IntervalIntegrable (deriv (fun s ↦ curveVelocity (θ s) (v_t s) (v_n s)))
      volume 0 (2 * π))
    (hper : curveVelocity (θ (2 * π)) (v_t (2 * π)) (v_n (2 * π)) =
      curveVelocity (θ 0) (v_t 0) (v_n 0)) :
    (∫ σ in (0 : ℝ)..(2 * π),
        (((ω + angleEvolutionRate h κ v_t v_n σ) * h σ) • unitNormalVec (θ σ) +
          stretchEvolutionRate h κ v_t v_n σ • unitTangentVec (θ σ))) =
      ω • rot90 (closureVector h θ) := by
  have hcongr : EqOn
      (fun σ ↦ ((ω + angleEvolutionRate h κ v_t v_n σ) * h σ) • unitNormalVec (θ σ) +
        stretchEvolutionRate h κ v_t v_n σ • unitTangentVec (θ σ))
      (fun σ ↦ (ω * h σ) • unitNormalVec (θ σ) +
        deriv (fun s ↦ curveVelocity (θ s) (v_t s) (v_n s)) σ)
      (uIcc (0 : ℝ) (2 * π)) := fun σ hσ ↦
    closureIntegrandRate_eq ω (hh σ hσ) (hκ σ hσ) (hθ σ hσ) (hvt σ hσ) (hvn σ hσ)
  have hint_rot : IntervalIntegrable (fun σ ↦ (ω * h σ) • unitNormalVec (θ σ))
      volume 0 (2 * π) :=
    ((continuous_const.mul hh_cont).smul (continuous_unitNormalVec.comp hθ_cont)).intervalIntegrable
      _ _
  have hderiv_zero : (∫ σ in (0 : ℝ)..(2 * π),
      deriv (fun s ↦ curveVelocity (θ s) (v_t s) (v_n s)) σ) = 0 := by
    have hhas : ∀ σ ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun s ↦ curveVelocity (θ s) (v_t s) (v_n s))
          (deriv (fun s ↦ curveVelocity (θ s) (v_t s) (v_n s)) σ) σ := fun σ hσ ↦
      (hasDerivAt_curveVelocity (hh σ hσ) (hκ σ hσ) (hθ σ hσ) (hvt σ hσ)
        (hvn σ hσ)).differentiableAt.hasDerivAt
    rw [integral_eq_sub_of_hasDerivAt hhas hint_deriv, hper, sub_self]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hint_rot hint_deriv,
    hderiv_zero, add_zero]
  have hsmul : (fun σ ↦ (ω * h σ) • unitNormalVec (θ σ)) =
      fun σ ↦ ω • (h σ • unitNormalVec (θ σ)) := by
    ext σ i; rw [smul_smul]
  rw [hsmul, intervalIntegral.integral_smul,
    integral_smul_unitNormalVec_eq_rot90_closureVector hh_cont hθ_cont]

/-- When a time-dependent planar vector $\mathbf{X}(t)$ evolves by pure orthogonal rotation
$\mathbf{X}'(t) = \omega(t)\,\mathrm{rot}_{90}(\mathbf{X}(t))$, its squared Euclidean norm has zero
time derivative at every $t$. -/
theorem hasDerivAt_norm_sq_eq_zero_of_hasDerivAt_rot90
    {X : ℝ → EuclideanSpace ℝ (Fin 2)} {ω : ℝ → ℝ}
    (hX : ∀ t, HasDerivAt X (ω t • rot90 (X t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ ‖X s‖ ^ 2) 0 t := by
  have hfn : (fun s ↦ ‖X s‖ ^ 2) = fun s ↦ ⟪X s, X s⟫ := by
    ext s; exact (real_inner_self_eq_norm_sq (X s)).symm
  rw [hfn]
  have hinner := (hX t).inner ℝ (hX t)
  have hzero : ⟪X t, ω t • rot90 (X t)⟫ + ⟪ω t • rot90 (X t), X t⟫ = 0 := by
    simp [inner_smul_left, inner_smul_right]
  exact hzero ▸ hinner

/-- When $\mathbf{X}'(t) = \omega(t)\,\mathrm{rot}_{90}(\mathbf{X}(t))$ for all $t \in \mathbb{R}$,
the squared norm $\|\mathbf{X}(t)\|^2$ is constant in time. -/
theorem norm_sq_eq_of_hasDerivAt_rot90
    {X : ℝ → EuclideanSpace ℝ (Fin 2)} {ω : ℝ → ℝ}
    (hX : ∀ t, HasDerivAt X (ω t • rot90 (X t)) t) (t : ℝ) :
    ‖X t‖ ^ 2 = ‖X 0‖ ^ 2 :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_norm_sq_eq_zero_of_hasDerivAt_rot90 hX s).differentiableAt)
    (fun s ↦ (hasDerivAt_norm_sq_eq_zero_of_hasDerivAt_rot90 hX s).deriv) t 0

/-- Exact invariance of loop closure under rigid rotation: if the closure vector $\mathbf{X}(t)$
satisfies $\mathbf{X}'(t) = \omega(t)\,\mathrm{rot}_{90}(\mathbf{X}(t))$ and $\mathbf{X}(0) = 0$,
then $\mathbf{X}(t) = 0$ for all $t \in \mathbb{R}$. -/
theorem closureVector_eq_zero_of_hasDerivAt_rot90
    {X : ℝ → EuclideanSpace ℝ (Fin 2)} {ω : ℝ → ℝ}
    (hX : ∀ t, HasDerivAt X (ω t • rot90 (X t)) t) (h0 : X 0 = 0) (t : ℝ) :
    X t = 0 := by
  have hsq := norm_sq_eq_of_hasDerivAt_rot90 hX t
  simpa [h0] using hsq

/-! ### Section 3: Coupled Willmore-Cahn-Hilliard Gradient-Flow PDE Trajectories -/

/-- A smooth closed-loop solution $(t, \sigma) \mapsto (\mathbf{x}(t, \sigma), c(t, \sigma))$ of
the coupled nondimensional Willmore-Cahn-Hilliard gradient-flow PDE system (`eq:evolution_gkc`,
`eq:vt_vn`) on an open time domain $U \subseteq \mathbb{R}$. -/
@[ext]
structure GradientFlowTrajectory (U : Set ℝ) (α β ε κ₀ M : ℝ) (h₀ : ℝ → ℝ) where
  /-- Underlying $C^2$ evolving planar curve carrying $(h, \theta, \kappa, v_t, v_n)$. -/
  curve : EvolvingPlanarCurve U
  /-- Concentration field $(t, \sigma) \mapsto c(t, \sigma)$. -/
  conc : ℝ → ℝ → ℝ
  /-- Joint $C^2$ regularity of $c$ on $U \times \mathbb{R}$. -/
  contDiffOn_conc : ContDiffOn ℝ 2 (uncurry conc) (U ×ˢ univ)
  /-- Joint $C^1$ regularity of curvature $\kappa$ on $U \times \mathbb{R}$. -/
  contDiffOn_curvature : ContDiffOn ℝ 1 (uncurry curve.curvature) (U ×ˢ univ)
  /-- $C^1$ regularity of reference stretch $h_0$. -/
  contDiff_h₀ : ContDiff ℝ 1 h₀
  /-- Spatial $C^2$ regularity of $\kappa(t, \cdot)$ for each $t \in U$. -/
  contDiff_curvature_space : ∀ t ∈ U, ContDiff ℝ 2 (curve.curvature t)
  /-- Spatial $C^3$ regularity of $c(t, \cdot)$ for each $t \in U$. -/
  contDiff_conc_space : ∀ t ∈ U, ContDiff ℝ 3 (conc t)
  /-- Spatial $C^2$ regularity of the chemical potential $\mu(t, \cdot)$ for each $t \in U$. -/
  contDiff_chemPotential_space : ∀ t ∈ U,
    ContDiff ℝ 2 (chemPotential α ε κ₀ (curve.stretch t) (curve.curvature t) (conc t))
  /-- Strictly positive stretch $h(t, \sigma) > 0$ on $U \times \mathbb{R}$. -/
  stretch_pos : ∀ t ∈ U, ∀ σ, 0 < curve.stretch t σ
  /-- $2\pi$-periodicity of $h_0$. -/
  periodic_h₀ : h₀.Periodic (2 * π)
  /-- $2\pi$-periodicity of $h(t, \cdot)$. -/
  periodic_stretch : ∀ t ∈ U, (curve.stretch t).Periodic (2 * π)
  /-- $2\pi$-periodicity of $\kappa(t, \cdot)$. -/
  periodic_curvature : ∀ t ∈ U, (curve.curvature t).Periodic (2 * π)
  /-- $2\pi$-periodicity of $c(t, \cdot)$. -/
  periodic_conc : ∀ t ∈ U, (conc t).Periodic (2 * π)
  /-- $2\pi$-periodicity of $v_t(t, \cdot)$. -/
  periodic_velT : ∀ t ∈ U, (curve.velT t).Periodic (2 * π)
  /-- $2\pi$-periodicity of $v_n(t, \cdot)$. -/
  periodic_velN : ∀ t ∈ U, (curve.velN t).Periodic (2 * π)
  /-- Overdamped tangential velocity law $v_t = -F_t$ (`eq:vt_vn`). -/
  velT_eq : ∀ t ∈ U, ∀ σ, curve.velT t σ =
    overdampedVelT α β ε κ₀ h₀ (curve.stretch t) (curve.curvature t) (conc t) σ
  /-- Overdamped normal velocity law $v_n = -F_n$ (`eq:vt_vn`). -/
  velN_eq : ∀ t ∈ U, ∀ σ, curve.velN t σ =
    overdampedVelN α β ε κ₀ h₀ (curve.stretch t) (curve.curvature t) (conc t) σ
  /-- Advection-diffusion Cahn-Hilliard evolution $\partial_t c = -c(\partial_s v_t - \kappa v_n) +
  M \partial_s^2 \mu$ (`eq:evolution_gkc`). -/
  deriv_conc_eq : ∀ t ∈ U, ∀ σ, deriv (fun t' ↦ conc t' σ) t =
    concentrationEvolutionRate M (curve.stretch t) (curve.curvature t) (conc t)
      (curve.velT t) (curve.velN t)
      (chemPotential α ε κ₀ (curve.stretch t) (curve.curvature t) (conc t)) σ

namespace GradientFlowTrajectory

/-- Exact time derivative of the total nondimensional free energy $\mathcal{E}(t)$ along a
`GradientFlowTrajectory`:
$\frac{d}{dt}\mathcal{E}(t) = -\int_0^{2\pi} (v_t^2 + v_n^2 + M(\partial_s\mu)^2)h\,d\sigma$. -/
theorem hasDerivAt_ndTotalEnergy {U : Set ℝ} {α β ε κ₀ M : ℝ} {h₀ : ℝ → ℝ}
    (G : GradientFlowTrajectory U α β ε κ₀ M h₀) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    HasDerivAt
      (fun t ↦ ndTotalEnergy α β ε κ₀ h₀ (G.curve.stretch t) (G.curve.curvature t) (G.conc t))
      (-∫ σ in (0 : ℝ)..(2 * π),
        ((G.curve.velT t₀ σ) ^ 2 + (G.curve.velN t₀ σ) ^ 2 +
          M * (arcDeriv (G.curve.stretch t₀)
            (chemPotential α ε κ₀ (G.curve.stretch t₀) (G.curve.curvature t₀)
              (G.conc t₀)) σ) ^ 2) *
          G.curve.stretch t₀ σ) t₀ := by
  let h := G.curve.stretch t₀
  let κ := G.curve.curvature t₀
  let c := G.conc t₀
  let μ := chemPotential α ε κ₀ h κ c
  have hh_ne : ∀ σ, h σ ≠ 0 := G.curve.stretch_ne_zero t₀ ht₀
  have hh_s : ContDiff ℝ 1 h := (G.curve.contDiff_stretch_space ht₀).of_le (by norm_num)
  have hμ_s : ContDiff ℝ 2 μ := G.contDiff_chemPotential_space t₀ ht₀
  have hdμ_s : ContDiff ℝ 1 (arcDeriv h μ) := contDiff_arcDeriv (k := 1) hh_s hh_ne hμ_s
  have hper_μ : μ.Periodic (2 * π) :=
    periodic_chemPotential α ε κ₀ (G.periodic_stretch t₀ ht₀) (G.periodic_curvature t₀ ht₀)
      (G.periodic_conc t₀ ht₀)
  have hper_dμ : (arcDeriv h μ).Periodic (2 * π) :=
    periodic_arcDeriv (G.periodic_stretch t₀ ht₀) hper_μ
  have hper_ddμ : (fun σ ↦ M * arcDeriv2 h μ σ).Periodic (2 * π) := fun σ ↦
    congrArg (M * ·) (periodic_arcDeriv2 (G.periodic_stretch t₀ ht₀) hper_μ σ)
  have hd := Papers.arxiv_2602_22977.hasDerivAt_ndTotalEnergy G.curve α β ε κ₀ ht₀
    G.contDiff_h₀ G.contDiffOn_conc (G.contDiff_curvature_space t₀ ht₀)
    (G.contDiff_conc_space t₀ ht₀) G.periodic_h₀ (G.periodic_stretch t₀ ht₀)
    (G.periodic_curvature t₀ ht₀) (G.periodic_conc t₀ ht₀) (G.periodic_velT t₀ ht₀)
    (G.periodic_velN t₀ ht₀) hper_ddμ (fun σ ↦ by
      rw [G.deriv_conc_eq t₀ ht₀ σ, concentrationEvolutionRate_eq_advection_add_diff])
  have hvt_eq : G.curve.velT t₀ = overdampedVelT α β ε κ₀ h₀ h κ c := funext (G.velT_eq t₀ ht₀)
  have hvn_eq : G.curve.velN t₀ = overdampedVelN α β ε κ₀ h₀ h κ c := funext (G.velN_eq t₀ ht₀)
  have hvt_c : Continuous (overdampedVelT α β ε κ₀ h₀ h κ c) :=
    hvt_eq ▸ (G.curve.contDiff_velT_space ht₀).continuous
  have hvn_c : Continuous (overdampedVelN α β ε κ₀ h₀ h κ c) :=
    hvn_eq ▸ (G.curve.contDiff_velN_space ht₀).continuous
  have hft_c : Continuous (totalForceT α β ε κ₀ h₀ h κ c) := by
    have : totalForceT α β ε κ₀ h₀ h κ c = fun σ ↦ -overdampedVelT α β ε κ₀ h₀ h κ c σ := by
      ext σ; rw [overdampedVelT_eq_neg_totalForceT, neg_neg]
    rw [this]; exact hvt_c.neg
  have hfn_c : Continuous (totalForceN α β ε κ₀ h₀ h κ c) := by
    have : totalForceN α β ε κ₀ h₀ h κ c = fun σ ↦ -overdampedVelN α β ε κ₀ h₀ h κ c σ := by
      ext σ; rw [overdampedVelN_eq_neg_totalForceN, neg_neg]
    rw [this]; exact hvn_c.neg
  have hh_c : Continuous h := hh_s.continuous
  have hμ_c : Continuous μ := hμ_s.continuous
  have hdμ_c : Continuous (arcDeriv h μ) := hdμ_s.continuous
  have hddμ_c : Continuous (arcDeriv2 h μ) := continuous_arcDeriv2 hh_s hh_ne hμ_s
  have hf_int : IntervalIntegrable (fun σ ↦
      (totalForceT α β ε κ₀ h₀ h κ c σ * overdampedVelT α β ε κ₀ h₀ h κ c σ +
        totalForceN α β ε κ₀ h₀ h κ c σ * overdampedVelN α β ε κ₀ h₀ h κ c σ) * h σ)
      volume 0 (2 * π) :=
    (((hft_c.mul hvt_c).add (hfn_c.mul hvn_c)).mul hh_c).intervalIntegrable _ _
  have hμ_int : IntervalIntegrable (fun σ ↦ μ σ * (M * arcDeriv2 h μ σ) * h σ) volume 0 (2 * π) :=
    ((hμ_c.mul (continuous_const.mul hddμ_c)).mul hh_c).intervalIntegrable _ _
  have hrhs_int : IntervalIntegrable (fun σ ↦
      ((overdampedVelT α β ε κ₀ h₀ h κ c σ) ^ 2 + (overdampedVelN α β ε κ₀ h₀ h κ c σ) ^ 2 +
        M * (arcDeriv h μ σ) ^ 2) * h σ) volume 0 (2 * π) :=
    ((((hvt_c.pow 2).add (hvn_c.pow 2)).add
      (continuous_const.mul (hdμ_c.pow 2))).mul hh_c).intervalIntegrable _ _
  have hper_bdy : M * μ (2 * π) * arcDeriv h μ (2 * π) = M * μ 0 * arcDeriv h μ 0 := by
    have h1 : μ (2 * π) = μ 0 := by rw [← zero_add (2 * π), hper_μ 0]
    have h2 : arcDeriv h μ (2 * π) = arcDeriv h μ 0 := by rw [← zero_add (2 * π), hper_dμ 0]
    rw [h1, h2]
  have hcomb := integral_energyDissipationRate_eq α β ε κ₀ M h₀ (fun σ _ ↦ hh_ne σ)
    (fun σ _ ↦ hμ_s.differentiable (by simp) σ) (fun σ _ ↦ hdμ_s.differentiable (by simp) σ)
    (hf_int.add hμ_int) hrhs_int hper_bdy
  convert hd using 1
  rw [show (∫ σ in (0 : ℝ)..(2 * π),
        (totalForceT α β ε κ₀ h₀ h κ c σ * G.curve.velT t₀ σ +
          totalForceN α β ε κ₀ h₀ h κ c σ * G.curve.velN t₀ σ) * h σ) +
      (∫ σ in (0 : ℝ)..(2 * π), μ σ * (M * arcDeriv2 h μ σ) * h σ) =
      ∫ σ in (0 : ℝ)..(2 * π),
        ((totalForceT α β ε κ₀ h₀ h κ c σ * overdampedVelT α β ε κ₀ h₀ h κ c σ +
          totalForceN α β ε κ₀ h₀ h κ c σ * overdampedVelN α β ε κ₀ h₀ h κ c σ) * h σ +
        μ σ * (M * arcDeriv2 h μ σ) * h σ) by
    rw [hvt_eq, hvn_eq, ← intervalIntegral.integral_add hf_int hμ_int]]
  rw [hcomb, hvt_eq, hvn_eq]

/-- Monotonic free-energy dissipation along a `GradientFlowTrajectory`: on any convex open time
domain $U$ with mobility $M \ge 0$, the total nondimensional free energy is nonincreasing in time.
-/
theorem antitoneOn_ndTotalEnergy {U : Set ℝ} {α β ε κ₀ M : ℝ} {h₀ : ℝ → ℝ}
    (G : GradientFlowTrajectory U α β ε κ₀ M h₀) (hU : Convex ℝ U) (hM : 0 ≤ M) :
    AntitoneOn
      (fun t ↦ ndTotalEnergy α β ε κ₀ h₀ (G.curve.stretch t) (G.curve.curvature t) (G.conc t))
      U := by
  refine antitoneOn_of_deriv_nonpos hU
    (fun t ht ↦ (G.hasDerivAt_ndTotalEnergy ht).continuousAt.continuousWithinAt)
    (fun t ht ↦
      (G.hasDerivAt_ndTotalEnergy (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  have htU : t ∈ U := interior_subset ht
  rw [(G.hasDerivAt_ndTotalEnergy htU).deriv, neg_nonpos]
  refine intervalIntegral.integral_nonneg (by positivity) fun σ _ ↦ ?_
  have h1 : 0 ≤ (G.curve.velT t σ) ^ 2 + (G.curve.velN t σ) ^ 2 +
      M * (arcDeriv (G.curve.stretch t)
        (chemPotential α ε κ₀ (G.curve.stretch t) (G.curve.curvature t) (G.conc t))
        σ) ^ 2 := by
    positivity
  exact mul_nonneg h1 (le_of_lt (G.stretch_pos t htU σ))

/-- Exact zero time derivative of the total turning integral along a `GradientFlowTrajectory`. -/
theorem hasDerivAt_totalTurning {U : Set ℝ} {α β ε κ₀ M : ℝ} {h₀ : ℝ → ℝ}
    (G : GradientFlowTrajectory U α β ε κ₀ M h₀) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    HasDerivAt (fun t ↦ totalTurning (G.curve.stretch t) (G.curve.curvature t)) 0 t₀ := by
  have hF : ContDiffOn ℝ 1 (uncurry fun t σ ↦ G.curve.curvature t σ * G.curve.stretch t σ)
      (U ×ˢ univ) := G.contDiffOn_curvature.mul (G.curve.contDiffOn_stretch.of_le (by norm_num))
  have hd :=
    hasDerivAt_intervalIntegral_of_contDiffOn_one G.curve.isOpen_domain ht₀ hF 0 (2 * π)
  have hh_ne := G.curve.stretch_ne_zero t₀ ht₀
  have hh_s : ContDiff ℝ 1 (G.curve.stretch t₀) :=
    (G.curve.contDiff_stretch_space ht₀).of_le (by norm_num)
  have hκ_s : ContDiff ℝ 1 (G.curve.curvature t₀) :=
    (G.contDiff_curvature_space t₀ ht₀).of_le (by norm_num)
  have hvt_s : ContDiff ℝ 1 (G.curve.velT t₀) := G.curve.contDiff_velT_space ht₀
  have hvn_s : ContDiff ℝ 2 (G.curve.velN t₀) := G.curve.contDiff_velN_space ht₀
  have hdvn_s : ContDiff ℝ 1 (arcDeriv (G.curve.stretch t₀) (G.curve.velN t₀)) :=
    contDiff_arcDeriv (k := 1) hh_s hh_ne hvn_s
  have hpt : ∀ σ, deriv (fun t ↦ G.curve.curvature t σ * G.curve.stretch t σ) t₀ =
      curvatureEvolutionRate (G.curve.stretch t₀) (G.curve.curvature t₀)
        (G.curve.velT t₀) (G.curve.velN t₀) σ * G.curve.stretch t₀ σ +
      G.curve.curvature t₀ σ * stretchEvolutionRate (G.curve.stretch t₀) (G.curve.curvature t₀)
        (G.curve.velT t₀) (G.curve.velN t₀) σ := fun σ ↦ by
    have hκ_t : DifferentiableAt ℝ (fun t ↦ G.curve.curvature t σ) t₀ :=
      G.curve.diffAt_curvature_time ht₀ σ
    have hh_t : DifferentiableAt ℝ (fun t ↦ G.curve.stretch t σ) t₀ :=
      G.curve.diffAt_stretch_time ht₀ σ
    have hprod : HasDerivAt (fun t ↦ G.curve.curvature t σ * G.curve.stretch t σ)
        (deriv (fun t ↦ G.curve.curvature t σ) t₀ * G.curve.stretch t₀ σ +
          G.curve.curvature t₀ σ * deriv (fun t ↦ G.curve.stretch t σ) t₀) t₀ :=
      hκ_t.hasDerivAt.mul hh_t.hasDerivAt
    rw [hprod.deriv, G.curve.deriv_curvature_eq ht₀ σ, G.curve.deriv_stretch_eq ht₀ σ]
  have hint : IntervalIntegrable (fun σ ↦
      curvatureEvolutionRate (G.curve.stretch t₀) (G.curve.curvature t₀)
        (G.curve.velT t₀) (G.curve.velN t₀) σ * G.curve.stretch t₀ σ +
      G.curve.curvature t₀ σ * stretchEvolutionRate (G.curve.stretch t₀) (G.curve.curvature t₀)
        (G.curve.velT t₀) (G.curve.velN t₀) σ) volume 0 (2 * π) := by
    have hcon : Continuous (fun σ ↦ deriv (angleEvolutionRate (G.curve.stretch t₀)
        (G.curve.curvature t₀) (G.curve.velT t₀) (G.curve.velN t₀)) σ) :=
      (contDiff_angleEvolutionRate hdvn_s hκ_s hvt_s).continuous_deriv (by simp)
    refine hcon.intervalIntegrable _ _ |>.congr fun σ _ ↦ ?_
    exact (turningRate_eq_deriv (hh_ne σ) (hdvn_s.differentiable (by simp) σ)
      (hκ_s.differentiable (by simp) σ) (hvt_s.differentiable (by simp) σ)).symm
  have hper : angleEvolutionRate (G.curve.stretch t₀) (G.curve.curvature t₀)
        (G.curve.velT t₀) (G.curve.velN t₀) (2 * π) =
      angleEvolutionRate (G.curve.stretch t₀) (G.curve.curvature t₀)
        (G.curve.velT t₀) (G.curve.velN t₀) 0 := by
    rw [← zero_add (2 * π)]
    exact angleEvolutionRate_periodic (G.periodic_stretch t₀ ht₀)
      (G.periodic_curvature t₀ ht₀) (G.periodic_velT t₀ ht₀) (G.periodic_velN t₀ ht₀) 0
  have hzero : (∫ σ in (0 : ℝ)..(2 * π),
      deriv (fun t ↦ G.curve.curvature t σ * G.curve.stretch t σ) t₀) = 0 := by
    rw [funext hpt]
    exact integral_turningRate_eq_zero (fun σ _ ↦ hh_ne σ)
      (fun σ _ ↦ hdvn_s.differentiable (by simp) σ) (fun σ _ ↦ hκ_s.differentiable (by simp) σ)
      (fun σ _ ↦ hvt_s.differentiable (by simp) σ) hint hper
  exact hasDerivAt_totalTurning_of_integrand (by rwa [hzero] at hd)

/-- Exact conservation of the total turning integral across a convex time domain $U$. -/
theorem totalTurning_const {U : Set ℝ} {α β ε κ₀ M : ℝ} {h₀ : ℝ → ℝ}
    (G : GradientFlowTrajectory U α β ε κ₀ M h₀) (hU : Convex ℝ U)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U) :
    totalTurning (G.curve.stretch t₂) (G.curve.curvature t₂) =
      totalTurning (G.curve.stretch t₁) (G.curve.curvature t₁) :=
  G.curve.isOpen_domain.is_const_of_deriv_eq_zero hU.isPreconnected
    (fun _ ht ↦ (G.hasDerivAt_totalTurning ht).differentiableAt.differentiableWithinAt)
    (fun _ ht ↦ (G.hasDerivAt_totalTurning ht).deriv) ht₂ ht₁

/-- Exact zero time derivative of total concentration mass along a `GradientFlowTrajectory`. -/
theorem hasDerivAt_totalConcentration {U : Set ℝ} {α β ε κ₀ M : ℝ} {h₀ : ℝ → ℝ}
    (G : GradientFlowTrajectory U α β ε κ₀ M h₀) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    HasDerivAt (fun t ↦ totalConcentration (G.curve.stretch t) (G.conc t)) 0 t₀ := by
  have hF : ContDiffOn ℝ 1 (uncurry fun t σ ↦ G.conc t σ * G.curve.stretch t σ) (U ×ˢ univ) :=
    (G.contDiffOn_conc.of_le (by norm_num)).mul (G.curve.contDiffOn_stretch.of_le (by norm_num))
  have hd :=
    hasDerivAt_intervalIntegral_of_contDiffOn_one G.curve.isOpen_domain ht₀ hF 0 (2 * π)
  let h := G.curve.stretch t₀
  let κ := G.curve.curvature t₀
  let c := G.conc t₀
  let μ := chemPotential α ε κ₀ h κ c
  have hh_ne := G.curve.stretch_ne_zero t₀ ht₀
  have hh_s : ContDiff ℝ 1 h := (G.curve.contDiff_stretch_space ht₀).of_le (by norm_num)
  have hdμ_s : ContDiff ℝ 1 (arcDeriv h μ) :=
    contDiff_arcDeriv (k := 1) hh_s hh_ne (G.contDiff_chemPotential_space t₀ ht₀)
  have hpt : ∀ σ, deriv (fun t ↦ G.conc t σ * G.curve.stretch t σ) t₀ =
      concentrationEvolutionRate M h κ c (G.curve.velT t₀) (G.curve.velN t₀) μ σ * h σ +
        c σ * stretchEvolutionRate h κ (G.curve.velT t₀) (G.curve.velN t₀) σ := fun σ ↦ by
    have hc_t : DifferentiableAt ℝ (fun t ↦ G.conc t σ) t₀ := by
      let hmem : U ×ˢ (univ : Set ℝ) ∈ 𝓝 (t₀, σ) :=
        prod_mem_nhds (G.curve.isOpen_domain.mem_nhds ht₀) univ_mem
      exact ((G.contDiffOn_conc.contDiffAt hmem).comp t₀
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have hh_t : DifferentiableAt ℝ (fun t ↦ G.curve.stretch t σ) t₀ :=
      G.curve.diffAt_stretch_time ht₀ σ
    have hprod : HasDerivAt (fun t ↦ G.conc t σ * G.curve.stretch t σ)
        (deriv (fun t ↦ G.conc t σ) t₀ * G.curve.stretch t₀ σ +
          G.conc t₀ σ * deriv (fun t ↦ G.curve.stretch t σ) t₀) t₀ :=
      hc_t.hasDerivAt.mul hh_t.hasDerivAt
    rw [hprod.deriv, G.deriv_conc_eq t₀ ht₀ σ, G.curve.deriv_stretch_eq ht₀ σ]
  have hint : IntervalIntegrable (fun σ ↦
      concentrationEvolutionRate M h κ c (G.curve.velT t₀) (G.curve.velN t₀) μ σ * h σ +
        c σ * stretchEvolutionRate h κ (G.curve.velT t₀) (G.curve.velN t₀) σ)
      volume 0 (2 * π) := by
    have hcon : Continuous (deriv fun s ↦ M * arcDeriv h μ s) :=
      (contDiff_const.mul hdμ_s).continuous_deriv (by simp)
    exact hcon.intervalIntegrable _ _ |>.congr fun σ _ ↦ (massRate_eq_deriv M (hh_ne σ)).symm
  have hper_μ : μ.Periodic (2 * π) :=
    periodic_chemPotential α ε κ₀ (G.periodic_stretch t₀ ht₀) (G.periodic_curvature t₀ ht₀)
      (G.periodic_conc t₀ ht₀)
  have hper : M * arcDeriv h μ (2 * π) = M * arcDeriv h μ 0 := by
    rw [← zero_add (2 * π), periodic_arcDeriv (G.periodic_stretch t₀ ht₀) hper_μ 0]
  have hzero : (∫ σ in (0 : ℝ)..(2 * π),
      deriv (fun t ↦ G.conc t σ * G.curve.stretch t σ) t₀) = 0 := by
    rw [funext hpt]
    exact integral_massRate_eq_zero M (fun σ _ ↦ hh_ne σ)
      (fun σ _ ↦ hdμ_s.differentiable (by simp) σ) hint hper
  exact hasDerivAt_totalConcentration_of_integrand (by rwa [hzero] at hd)

/-- Exact conservation of total concentration mass across a convex time domain $U$. -/
theorem totalConcentration_const {U : Set ℝ} {α β ε κ₀ M : ℝ} {h₀ : ℝ → ℝ}
    (G : GradientFlowTrajectory U α β ε κ₀ M h₀) (hU : Convex ℝ U)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U) :
    totalConcentration (G.curve.stretch t₂) (G.conc t₂) =
      totalConcentration (G.curve.stretch t₁) (G.conc t₁) :=
  G.curve.isOpen_domain.is_const_of_deriv_eq_zero hU.isPreconnected
    (fun _ ht ↦ (G.hasDerivAt_totalConcentration ht).differentiableAt.differentiableWithinAt)
    (fun _ ht ↦ (G.hasDerivAt_totalConcentration ht).deriv) ht₂ ht₁

/-- Exact conservation of dimensionless global coverage $C$ across a convex time domain $U$. -/
theorem dimensionlessCoverage_const {U : Set ℝ} {α β ε κ₀ M : ℝ} {h₀ : ℝ → ℝ}
    (G : GradientFlowTrajectory U α β ε κ₀ M h₀) (hU : Convex ℝ U)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U) :
    dimensionlessCoverage h₀ (G.curve.stretch t₂) (G.conc t₂) =
      dimensionlessCoverage h₀ (G.curve.stretch t₁) (G.conc t₁) :=
  dimensionlessCoverage_eq_of_totalConcentration_eq (G.totalConcentration_const hU ht₁ ht₂)

/-- Exact zero time derivative of the geometric closure vector along a `GradientFlowTrajectory`
with integer turning number $m$. -/
theorem hasDerivAt_closureVector {U : Set ℝ} {α β ε κ₀ M : ℝ} {h₀ : ℝ → ℝ}
    (G : GradientFlowTrajectory U α β ε κ₀ M h₀) {t₀ : ℝ} (ht₀ : t₀ ∈ U) {m : ℤ}
    (hm : HasTurningNumber (G.curve.stretch t₀) (G.curve.curvature t₀) m) :
    HasDerivAt (fun t ↦ closureVector (G.curve.stretch t) (G.curve.angle t)) 0 t₀ := by
  have hF : ContDiffOn ℝ 1
      (uncurry fun t σ ↦ G.curve.stretch t σ • unitTangentVec (G.curve.angle t σ))
      (U ×ˢ univ) :=
    (G.curve.contDiffOn_stretch.of_le (by norm_num)).smul
      (contDiff_unitTangentVec.comp_contDiffOn (G.curve.contDiffOn_angle.of_le (by norm_num)))
  have hd :=
    hasDerivAt_intervalIntegral_of_contDiffOn_one G.curve.isOpen_domain ht₀ hF 0 (2 * π)
  have hh_ne := G.curve.stretch_ne_zero t₀ ht₀
  have hh_s : ContDiff ℝ 1 (G.curve.stretch t₀) :=
    (G.curve.contDiff_stretch_space ht₀).of_le (by norm_num)
  have hθ_s : ContDiff ℝ 1 (G.curve.angle t₀) :=
    (G.curve.contDiff_angle_space ht₀).of_le (by norm_num)
  have hvt_s : ContDiff ℝ 1 (G.curve.velT t₀) := G.curve.contDiff_velT_space ht₀
  have hvn_s : ContDiff ℝ 1 (G.curve.velN t₀) :=
    (G.curve.contDiff_velN_space ht₀).of_le (by norm_num)
  have hθ_diff : G.curve.angle t₀ (2 * π) = G.curve.angle t₀ 0 + 2 * π * (m : ℝ) := by
    let θ_rec := reconstructAngle (G.curve.angle t₀ 0) (G.curve.stretch t₀)
      (G.curve.curvature t₀)
    have hdiff : ∀ σ, HasDerivAt (fun s ↦ G.curve.angle t₀ s - θ_rec s) 0 σ := fun σ ↦ by
      have h1 : HasDerivAt (G.curve.angle t₀)
          (G.curve.curvature t₀ σ * G.curve.stretch t₀ σ) σ := by
        have hdθ := (hθ_s.differentiable (by simp) σ).hasDerivAt
        have heq : deriv (G.curve.angle t₀) σ =
            G.curve.curvature t₀ σ * G.curve.stretch t₀ σ := by
          rw [G.curve.curvature_eq t₀ ht₀ σ, mul_comm, mul_arcDeriv_eq_deriv _ _ (hh_ne σ)]
        exact heq ▸ hdθ
      have h2 : HasDerivAt θ_rec (G.curve.curvature t₀ σ * G.curve.stretch t₀ σ) σ :=
        hasDerivAt_reconstructAngle _ hh_s.continuous (G.curve.continuous_curvature_space ht₀) σ
      have h12 := h1.sub h2
      rwa [sub_self] at h12
    have hconst : G.curve.angle t₀ (2 * π) - θ_rec (2 * π) = G.curve.angle t₀ 0 - θ_rec 0 :=
      is_const_of_deriv_eq_zero (fun σ ↦ (hdiff σ).differentiableAt)
        (fun σ ↦ (hdiff σ).deriv) (2 * π) 0
    have hrec0 : θ_rec 0 = G.curve.angle t₀ 0 := reconstructAngle_zero _ _ _
    have hrec2pi : θ_rec (2 * π) = G.curve.angle t₀ 0 + 2 * π * (m : ℝ) :=
      (reconstructAngle_two_pi_eq_iff_hasTurningNumber (G.curve.angle t₀ 0)
        (G.curve.stretch t₀) (G.curve.curvature t₀) m).mpr hm
    rw [hrec0, sub_self, sub_eq_zero, hrec2pi] at hconst
    exact hconst
  have hper_vel : curveVelocity (G.curve.angle t₀ (2 * π)) (G.curve.velT t₀ (2 * π))
        (G.curve.velN t₀ (2 * π)) =
      curveVelocity (G.curve.angle t₀ 0) (G.curve.velT t₀ 0) (G.curve.velN t₀ 0) :=
    curveVelocity_periodic hθ_diff (G.periodic_velT t₀ ht₀) (G.periodic_velN t₀ ht₀)
  have hpt : ∀ σ,
      deriv (fun t ↦ G.curve.stretch t σ • unitTangentVec (G.curve.angle t σ)) t₀ =
      ((0 + angleEvolutionRate (G.curve.stretch t₀) (G.curve.curvature t₀)
          (G.curve.velT t₀) (G.curve.velN t₀) σ) * G.curve.stretch t₀ σ) •
        unitNormalVec (G.curve.angle t₀ σ) +
      stretchEvolutionRate (G.curve.stretch t₀) (G.curve.curvature t₀)
        (G.curve.velT t₀) (G.curve.velN t₀) σ • unitTangentVec (G.curve.angle t₀ σ) :=
    fun σ ↦ by
      rw [G.curve.deriv_stretch_smul_unitTangentVec ht₀ σ, zero_add,
        mul_comm (G.curve.stretch t₀ σ), add_comm]
  have hvel_s : ContDiff ℝ 1 (fun s ↦ curveVelocity (G.curve.angle t₀ s) (G.curve.velT t₀ s)
      (G.curve.velN t₀ s)) :=
    contDiff_curveVelocity hθ_s hvt_s hvn_s
  have hzero : (∫ σ in (0 : ℝ)..(2 * π),
      deriv (fun t ↦ G.curve.stretch t σ • unitTangentVec (G.curve.angle t σ)) t₀) = 0 := by
    rw [funext hpt]
    exact (integral_closureIntegrandRate_eq 0 hh_s.continuous hθ_s.continuous
      (fun σ _ ↦ hh_ne σ) (fun σ _ ↦ G.curve.curvature_eq t₀ ht₀ σ)
      (fun σ _ ↦ hθ_s.differentiable (by simp) σ) (fun σ _ ↦ hvt_s.differentiable (by simp) σ)
      (fun σ _ ↦ hvn_s.differentiable (by simp) σ)
      ((hvel_s.continuous_deriv (by simp)).intervalIntegrable _ _) hper_vel).trans
      (zero_smul ℝ _)
  exact hasDerivAt_closureVector_of_integrand (hzero ▸ hd)

/-- Exact invariance of geometric loop closure along a `GradientFlowTrajectory` on a convex time
domain $U$: if the initial loop at $t_{\mathrm{init}} \in U$ has integer turning number $m$ and
is closed (`IsClosedLoop`), then it remains closed for all $t \in U$. -/
theorem isClosedLoop_of_init {U : Set ℝ} {α β ε κ₀ M : ℝ} {h₀ : ℝ → ℝ}
    (G : GradientFlowTrajectory U α β ε κ₀ M h₀) (hU : Convex ℝ U)
    {t_init t : ℝ} (ht_init : t_init ∈ U) (ht : t ∈ U) {m : ℤ}
    (hm : HasTurningNumber (G.curve.stretch t_init) (G.curve.curvature t_init) m)
    (hclosed : IsClosedLoop (G.curve.stretch t_init) (G.curve.angle t_init)) :
    IsClosedLoop (G.curve.stretch t) (G.curve.angle t) := by
  have hm_all : ∀ s ∈ U, HasTurningNumber (G.curve.stretch s) (G.curve.curvature s) m :=
    fun s hs ↦ by
      rw [hasTurningNumber_iff, G.totalTurning_const hU ht_init hs]
      exact (hasTurningNumber_iff _ _ _).mp hm
  have hconst : closureVector (G.curve.stretch t) (G.curve.angle t) =
      closureVector (G.curve.stretch t_init) (G.curve.angle t_init) :=
    G.curve.isOpen_domain.is_const_of_deriv_eq_zero hU.isPreconnected
      (fun _ hs ↦
        (G.hasDerivAt_closureVector hs (hm_all _ hs)).differentiableAt.differentiableWithinAt)
      (fun _ hs ↦ (G.hasDerivAt_closureVector hs (hm_all _ hs)).deriv) ht ht_init
  rw [isClosedLoop_iff, hconst, closureVector_eq_zero_of_isClosedLoop hclosed]

end GradientFlowTrajectory

end Papers.arxiv_2602_22977
