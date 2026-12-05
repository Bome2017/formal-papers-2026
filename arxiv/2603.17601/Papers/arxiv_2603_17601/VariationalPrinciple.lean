module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Carles Falcó, Ruth E.
   Baker, "An Optimal Control Approach to Nonlinear Wave Speed Selection in Reaction-Diffusion
   Equations", arXiv:2603.17601 (v1), https://arxiv.org/abs/2603.17601v1, DOI:
   https://doi.org/10.1137/26m186345x. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2603_17601.OptimalControl

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# One-Species Variational Principle for Nonlinear Reaction–Diffusion Wave Speeds

This module formalizes Section 3 of `arXiv:2603.17601v1`
(`main.tex`) under standard Lean axioms, specializing the
multispecies optimal control framework of `OptimalControl.lean` to scalar single-species
reaction–diffusion equations `∂_t ρ = ∂_x (D(ρ) ∂_x ρ) + f(ρ)` and recovering the classical
Benguria–Depassier variational principle for travelling-wave speed selection.

## Main declarations

- `IsScalarRDSolution`, `isScalarRDSolution_iff_multispecies`, `IsScalarTravellingWaveODE`,
  `isScalarTravellingWaveODE_iff_multispecies`, `IsScalarTravellingWaveODE.isScalarRDSolution`,
  `isScalarRDSolution_travellingWave_iff`, `IsScalarPhasePlaneODE`,
  `isScalarPhasePlaneODE_iff_multispecies`, `isScalarTravellingWaveODE_comp_iff`: one-species PDE,
  moving-frame travelling-wave ODE, phase-plane ODE on `(0, 1)`, and their exact equivalences with
  the `m = 0` (`EuclideanSpace ℝ (Fin 0)`) multispecies equations.
- `scalarVariationalFunctional`, `scalarVariationalFunctional_eq_multispecies`,
  `scalarVariationalFunctional_eq_zero`, `scalarVariationalFunctional_eq_zero_of_continuousOn`,
  `scalarOptimalSlope`, `sq_div_sub_quad_integrand`, `quad_integrand_le_sq_div`,
  `quad_integrand_eq_sq_div_iff`, `scalarSpeedBoundQuotient`,
  `scalarSpeedBoundQuotient_le_half_sq_speed`: scalar variational functional `ℐ_c[v] = 0`,
  quadratic completion-of-square bound and pointwise maximizer `v*`, and the Benguria–Depassier
  family of lower bounds on `1 / 2 * c ^ 2`.
- `powerRatioTest`, `powerRatioTestNegDeriv`, `hasDerivAt_powerRatioTest`,
  `integrableOn_sq_powerRatioTest_div`, `integral_sq_powerRatioTest_div`,
  `betaVariationalFunctional`, `betaVariationalFunctional_zero`,
  `betaVariationalFunctional_eq_scalarSpeedBoundQuotient`,
  `betaVariationalFunctional_le_half_sq_speed`, `bddAbove_betaVariationalFunctional`,
  `sSup_betaVariationalFunctional_le_half_sq_speed`, `integrableOn_mul_rpow_of_le_mul_one_sub`,
  `bddAbove_betaVariationalFunctional_of_flux_bound`,
  `sSup_betaVariationalFunctional_le_half_sq_speed_of_flux_bound`: power-ratio test family
  `φ_β(u) = ((1 - u) / u) ^ β` for `β ∈ [0, 2)`, Euler Beta evaluation of its normalization
  integral, and supremum speed lower bounds `sup_{β ∈ [0, 2)} F(β) ≤ 1 / 2 * c ^ 2`.
- `attainingTestFunction`, `attainingTestNegDeriv`, `hasDerivAt_attainingTestFunction`,
  `strictAntiOn_attainingTestFunction`, `scalarOptimalSlope_attainingTestFunction`,
  `scalarSpeedBoundQuotient_attainingTestFunction_eq_half_sq_speed`,
  `isScalarPhasePlaneODE_iff_flux_ode`, `linearMarginalSpeed`, `leadingEdgeDecayRate`,
  `exists_leadingEdge_root_iff`, `div_leadingEdgeDecayRate_lt_two_iff`,
  `exp_neg_mul_integral_leadingEdge_eq`, `backEdgeDecayRate`, `backEdgeDecayRate_pos`,
  `backEdgeDecayRate_sq_add`, `div_backEdgeDecayRate_pos`, `exp_neg_mul_integral_backEdge_eq`,
  `not_intervalIntegrable_backEdge_at_one`, `pushedScalarWave_benchmark`: attaining test function
  `φ̂`, phase-plane flux ODE in `p(u) = D(u) v(u)`, leading-edge and back-edge linear asymptotic
  rates, and a joint pushed scalar wave benchmark attaining `1 / 2 * c ^ 2` strictly above
  `1 / 2 * c_L ^ 2`.

## Source correspondence

- `\label{1-vp}` (lines 368–372, reduction of the multispecies equations to one motile species):
  `IsScalarRDSolution`, `isScalarRDSolution_iff_multispecies`, `IsScalarTravellingWaveODE`,
  `isScalarTravellingWaveODE_iff_multispecies`, `IsScalarPhasePlaneODE`,
  `isScalarPhasePlaneODE_iff_multispecies`, `isScalarTravellingWaveODE_comp_iff`.
- `\label{eq:func_1}`,
  `\label{eq: speed bound one species}` (lines 373–395, scalar variational functional, quadratic
  upper bound, pointwise optimizer, and wave-speed quotient bound):
  `scalarVariationalFunctional`, `scalarVariationalFunctional_eq_zero`, `scalarOptimalSlope`,
  `sq_div_sub_quad_integrand`, `quad_integrand_le_sq_div`, `quad_integrand_eq_sq_div_iff`,
  `scalarSpeedBoundQuotient`, `scalarSpeedBoundQuotient_le_half_sq_speed`.
- `\label{eq: bound one species F}` (lines 398–406, power-ratio test family and Beta functional):
  `powerRatioTest`, `powerRatioTestNegDeriv`, `integral_sq_powerRatioTest_div`,
  `betaVariationalFunctional`, `betaVariationalFunctional_eq_scalarSpeedBoundQuotient`,
  `sSup_betaVariationalFunctional_le_half_sq_speed`,
  `sSup_betaVariationalFunctional_le_half_sq_speed_of_flux_bound`.
- `\label{eq: equal 1}`, and endpoint asymptotics
  (lines 408–447): `attainingTestFunction`, `attainingTestNegDeriv`,
  `scalarOptimalSlope_attainingTestFunction`,
  `scalarSpeedBoundQuotient_attainingTestFunction_eq_half_sq_speed`,
  `isScalarPhasePlaneODE_iff_flux_ode`, `linearMarginalSpeed`, `leadingEdgeDecayRate`,
  `div_leadingEdgeDecayRate_lt_two_iff`, `exp_neg_mul_integral_leadingEdge_eq`,
  `backEdgeDecayRate`, `div_backEdgeDecayRate_pos`, `exp_neg_mul_integral_backEdge_eq`,
  `not_intervalIntegrable_backEdge_at_one`, `pushedScalarWave_benchmark`.

## Formalization Notes

- **README.md#formalization-notes Item 2 (`\label{eq:hat_varphi}` back-edge anchor, line 441 of
  `arXiv:2603.17601v1`)**: Substituting the back-edge linear ansatz `p(u) = r (1 - u)` into
  `\label{eq:hat_varphi}`, line 441 of `main.tex` sets the anchor to
  `ū = 1` to obtain `(1 - u) ^ (c / r)`. Because `(r (1 - q))⁻¹` has a non-integrable simple pole
  at `q = 1`, the integral on `u..1` diverges for every `r ≠ 0` and `u < 1`
  (`not_intervalIntegrable_backEdge_at_one`), whereas any anchor `ū < 1` (including `ū ∈ (0, 1)`
  from line 419 or `ū = 0`) yields `((1 - u) / (1 - ū)) ^ (c / r)`
  (`exp_neg_mul_integral_backEdge_eq`, recovering `(1 - u) ^ (c / r)` at `ū = 0`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2603_17601

/-! ### 1. One-species spatial-temporal PDE, travelling-wave ODE, and phase-plane reduction -/

section OneSpeciesEquations

/-- Classical solution predicate on `x ∈ ℝ, t ≥ 0` for the scalar single-species nonlinear
reaction–diffusion PDE `∂_t ρ = ∂_x (D(ρ) ∂_x ρ) + f(ρ)`, including explicit differentiability
guards on every spatial and temporal derivative. -/
def IsScalarRDSolution (D f : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, 0 ≤ t →
    DifferentiableAt ℝ (fun s ↦ ρ x s) t ∧
    DifferentiableAt ℝ (fun y ↦ ρ y t) x ∧
    DifferentiableAt ℝ (fun y ↦ D (ρ y t) * deriv (fun y' ↦ ρ y' t) y) x ∧
    deriv (fun s ↦ ρ x s) t =
      deriv (fun y ↦ D (ρ y t) * deriv (fun y' ↦ ρ y' t) y) x + f (ρ x t)

/-- Definitional unfolding of `IsScalarRDSolution`. -/
theorem isScalarRDSolution_def (D f : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    IsScalarRDSolution D f ρ =
      ∀ x t : ℝ, 0 ≤ t →
        DifferentiableAt ℝ (fun s ↦ ρ x s) t ∧
        DifferentiableAt ℝ (fun y ↦ ρ y t) x ∧
        DifferentiableAt ℝ (fun y ↦ D (ρ y t) * deriv (fun y' ↦ ρ y' t) y) x ∧
        deriv (fun s ↦ ρ x s) t =
          deriv (fun y ↦ D (ρ y t) * deriv (fun y' ↦ ρ y' t) y) x + f (ρ x t) :=
  rfl

@[simp, grind =]
theorem isScalarRDSolution_iff {D f : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ} :
    IsScalarRDSolution D f ρ ↔
      ∀ x t : ℝ, 0 ≤ t →
        DifferentiableAt ℝ (fun s ↦ ρ x s) t ∧
        DifferentiableAt ℝ (fun y ↦ ρ y t) x ∧
        DifferentiableAt ℝ (fun y ↦ D (ρ y t) * deriv (fun y' ↦ ρ y' t) y) x ∧
        deriv (fun s ↦ ρ x s) t =
          deriv (fun y ↦ D (ρ y t) * deriv (fun y' ↦ ρ y' t) y) x + f (ρ x t) :=
  Iff.rfl

/-- Exact equivalence between `IsScalarRDSolution` and `IsMultispeciesRDSolution` specialized to
zero secondary species `E = EuclideanSpace ℝ (Fin 0)`. -/
theorem isScalarRDSolution_iff_multispecies {D f : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ} :
    IsScalarRDSolution D f ρ ↔
      IsMultispeciesRDSolution (E := EuclideanSpace ℝ (Fin 0))
        (fun q _ ↦ D q) (fun q _ ↦ f q) 0 ρ 0 := by
  rw [isScalarRDSolution_iff, isMultispeciesRDSolution_iff]
  refine forall_congr' fun x ↦ forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  simp [differentiableAt_const (0 : EuclideanSpace ℝ (Fin 0)),
    deriv_const t (0 : EuclideanSpace ℝ (Fin 0))]

/-- Scalar travelling-wave ODE system in the moving-frame coordinate `z = x - c * t` with slope
variable `v = -du/dz`: `u' = -v` and `(D(u) v)' = -c * v + f(u)`. -/
def IsScalarTravellingWaveODE (c : ℝ) (D f u v : ℝ → ℝ) : Prop :=
  ∀ z : ℝ,
    HasDerivAt u (-v z) z ∧
    HasDerivAt (fun ξ ↦ D (u ξ) * v ξ) (-c * v z + f (u z)) z

/-- Definitional unfolding of `IsScalarTravellingWaveODE`. -/
theorem isScalarTravellingWaveODE_def (c : ℝ) (D f u v : ℝ → ℝ) :
    IsScalarTravellingWaveODE c D f u v =
      ∀ z : ℝ,
        HasDerivAt u (-v z) z ∧
        HasDerivAt (fun ξ ↦ D (u ξ) * v ξ) (-c * v z + f (u z)) z :=
  rfl

@[simp, grind =]
theorem isScalarTravellingWaveODE_iff {c : ℝ} {D f u v : ℝ → ℝ} :
    IsScalarTravellingWaveODE c D f u v ↔
      ∀ z : ℝ,
        HasDerivAt u (-v z) z ∧
        HasDerivAt (fun ξ ↦ D (u ξ) * v ξ) (-c * v z + f (u z)) z :=
  Iff.rfl

/-- Exact equivalence between `IsScalarTravellingWaveODE` and `IsMultispeciesTravellingWaveODE`
specialized to zero secondary species `E = EuclideanSpace ℝ (Fin 0)`. -/
theorem isScalarTravellingWaveODE_iff_multispecies {c : ℝ} {D f u v : ℝ → ℝ} :
    IsScalarTravellingWaveODE c D f u v ↔
      IsMultispeciesTravellingWaveODE (E := EuclideanSpace ℝ (Fin 0)) c
        (fun q _ ↦ D q) (fun q _ ↦ f q) 0 u v 0 := by
  rw [isScalarTravellingWaveODE_iff, isMultispeciesTravellingWaveODE_iff]
  refine forall_congr' fun z ↦ ?_
  have hd : DifferentiableAt ℝ (0 : ℝ → EuclideanSpace ℝ (Fin 0)) z := differentiableAt_const 0
  have hv : deriv (0 : ℝ → EuclideanSpace ℝ (Fin 0)) z = 0 :=
    deriv_const z (0 : EuclideanSpace ℝ (Fin 0))
  simp [hd, hv]

/-- Every solution `(u, v)` of `IsScalarTravellingWaveODE` at speed `c : ℝ` generates a classical
travelling-wave solution `ρ(x, t) = u(x - c * t)` of `IsScalarRDSolution`. -/
theorem IsScalarTravellingWaveODE.isScalarRDSolution
    {c : ℝ} {D f u v : ℝ → ℝ} (htw : IsScalarTravellingWaveODE c D f u v) :
    IsScalarRDSolution D f (fun x t ↦ u (x - c * t)) := by
  rw [isScalarRDSolution_iff_multispecies]
  exact (isScalarTravellingWaveODE_iff_multispecies.mp htw).isMultispeciesRDSolution

/-- For nonzero wave speed `c ≠ 0`, the travelling-wave ansatz `ρ(x, t) = u(x - c * t)` solves
`IsScalarRDSolution` if and only if `(u, -deriv u)` solves `IsScalarTravellingWaveODE`. -/
theorem isScalarRDSolution_travellingWave_iff
    {c : ℝ} {D f u : ℝ → ℝ} (hc : c ≠ 0) :
    IsScalarRDSolution D f (fun x t ↦ u (x - c * t)) ↔
      IsScalarTravellingWaveODE c D f u (fun z ↦ -deriv u z) := by
  rw [isScalarRDSolution_iff_multispecies, isScalarTravellingWaveODE_iff_multispecies]
  exact isMultispeciesRDSolution_travellingWave_iff (u₂ := 0) hc

/-- Scalar phase-plane ODE on `u ∈ (0, 1)` obtained by rewriting the travelling-wave equation in
terms of the density coordinate `u = u(z)` via `d/dz = -v(u) d/du`:
`v(u) * (D(u) * v(u))' = c * v(u) - f(u)`. -/
def IsScalarPhasePlaneODE (c : ℝ) (D f v : ℝ → ℝ) : Prop :=
  ∀ u ∈ Ioo (0 : ℝ) 1,
    DifferentiableAt ℝ (fun r ↦ D r * v r) u ∧
    v u * deriv (fun r ↦ D r * v r) u = c * v u - f u

/-- Definitional unfolding of `IsScalarPhasePlaneODE`. -/
theorem isScalarPhasePlaneODE_def (c : ℝ) (D f v : ℝ → ℝ) :
    IsScalarPhasePlaneODE c D f v =
      ∀ u ∈ Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (fun r ↦ D r * v r) u ∧
        v u * deriv (fun r ↦ D r * v r) u = c * v u - f u :=
  rfl

@[simp, grind =]
theorem isScalarPhasePlaneODE_iff {c : ℝ} {D f v : ℝ → ℝ} :
    IsScalarPhasePlaneODE c D f v ↔
      ∀ u ∈ Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (fun r ↦ D r * v r) u ∧
        v u * deriv (fun r ↦ D r * v r) u = c * v u - f u :=
  Iff.rfl

/-- Exact equivalence between `IsScalarPhasePlaneODE` and `IsMultispeciesPhasePlaneODE` specialized
to zero secondary species `E = EuclideanSpace ℝ (Fin 0)`. -/
theorem isScalarPhasePlaneODE_iff_multispecies {c : ℝ} {D f v : ℝ → ℝ} :
    IsScalarPhasePlaneODE c D f v ↔
      IsMultispeciesPhasePlaneODE (E := EuclideanSpace ℝ (Fin 0)) c
        (fun q _ ↦ D q) (fun q _ ↦ f q) 0 v 0 := by
  rw [isScalarPhasePlaneODE_iff, isMultispeciesPhasePlaneODE_iff]
  refine forall_congr' fun u ↦ imp_congr_right fun _ ↦ ?_
  have hd : DifferentiableAt ℝ (0 : ℝ → EuclideanSpace ℝ (Fin 0)) u := differentiableAt_const 0
  have hv : deriv (0 : ℝ → EuclideanSpace ℝ (Fin 0)) u = 0 :=
    deriv_const u (0 : EuclideanSpace ℝ (Fin 0))
  simp [hd, hv]

/-- Along a front `u₁ : ℝ → ℝ` with range `(0, 1)` satisfying `u₁'(z) = -v(u₁(z))` and `v > 0` on
`(0, 1)`, the scalar travelling-wave ODE for `(u₁, v ∘ u₁)` is equivalent to
`IsScalarPhasePlaneODE` for `v` on `(0, 1)`. -/
theorem isScalarTravellingWaveODE_comp_iff
    {c : ℝ} {D f u₁ v : ℝ → ℝ}
    (hu₁_deriv : ∀ z : ℝ, HasDerivAt u₁ (-v (u₁ z)) z)
    (hu₁_range : Set.range u₁ = Ioo (0 : ℝ) 1)
    (hv_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < v u) :
    IsScalarTravellingWaveODE c D f u₁ (fun z ↦ v (u₁ z)) ↔
      IsScalarPhasePlaneODE c D f v := by
  rw [isScalarTravellingWaveODE_iff_multispecies, isScalarPhasePlaneODE_iff_multispecies]
  exact isMultispeciesTravellingWaveODE_comp_iff (u₂ := 0) hu₁_deriv hu₁_range hv_pos

end OneSpeciesEquations

/-! ### 2. Scalar variational functional and Benguria–Depassier speed lower bound -/

section ScalarVariationalBound

/-- The one-species phase-plane variational functional
`ℐ_c[v] = ∫ u in (0, 1), (-1/2 * ϕ u * D(u)² * v(u)² + c * v u * D u * φ u - D u * f u * φ u)`. -/
noncomputable def scalarVariationalFunctional (c : ℝ) (D f φ ϕ v : ℝ → ℝ) : ℝ :=
  ∫ u in Ioo (0 : ℝ) 1,
    (-1 / 2 * ϕ u * (D u) ^ 2 * (v u) ^ 2 + c * v u * D u * φ u - D u * f u * φ u)

/-- Definitional unfolding of `scalarVariationalFunctional`. -/
theorem scalarVariationalFunctional_def (c : ℝ) (D f φ ϕ v : ℝ → ℝ) :
    scalarVariationalFunctional c D f φ ϕ v =
      ∫ u in Ioo (0 : ℝ) 1,
        (-1 / 2 * ϕ u * (D u) ^ 2 * (v u) ^ 2 + c * v u * D u * φ u - D u * f u * φ u) :=
  rfl

@[simp, grind =]
theorem scalarVariationalFunctional_apply (c : ℝ) (D f φ ϕ v : ℝ → ℝ) :
    scalarVariationalFunctional c D f φ ϕ v =
      ∫ u in Ioo (0 : ℝ) 1,
        (-1 / 2 * ϕ u * (D u) ^ 2 * (v u) ^ 2 + c * v u * D u * φ u - D u * f u * φ u) :=
  rfl

/-- `scalarVariationalFunctional` coincides with `multispeciesVariationalFunctional` on
`EuclideanSpace ℝ (Fin 0)` for lifted scalar diffusivity and reaction terms. -/
theorem scalarVariationalFunctional_eq_multispecies (c : ℝ) (D f φ ϕ v : ℝ → ℝ) :
    scalarVariationalFunctional c D f φ ϕ v =
      multispeciesVariationalFunctional (E := EuclideanSpace ℝ (Fin 0)) c
        (fun q _ ↦ D q) (fun q _ ↦ f q) φ ϕ v 0 := by
  rw [scalarVariationalFunctional_apply, multispeciesVariationalFunctional_euclidean_fin_zero]

/-- Integration-by-parts vanishing identity `ℐ_c[v] = 0` for any solution `v` of
`IsScalarPhasePlaneODE` when `φ' = -ϕ` on `(0, 1)` and `1/2 * φ(u) * D(u)² * v(u)²` tends to `0`
as `u → 0⁺` and `u → 1⁻`. -/
theorem scalarVariationalFunctional_eq_zero
    {c : ℝ} {D f φ ϕ v : ℝ → ℝ}
    (hode : IsScalarPhasePlaneODE c D f v)
    (hφ : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (-ϕ u) u)
    (hint : IntegrableOn (fun u ↦
      -1 / 2 * ϕ u * (D u) ^ 2 * (v u) ^ 2 + c * v u * D u * φ u - D u * f u * φ u)
      (Ioo (0 : ℝ) 1))
    (h0 : Tendsto (fun u ↦ 1 / 2 * φ u * (D u) ^ 2 * (v u) ^ 2) (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto (fun u ↦ 1 / 2 * φ u * (D u) ^ 2 * (v u) ^ 2) (𝓝[<] 1) (𝓝 0)) :
    scalarVariationalFunctional c D f φ ϕ v = 0 := by
  rw [scalarVariationalFunctional_eq_multispecies]
  exact multispeciesVariationalFunctional_eq_zero
    (isScalarPhasePlaneODE_iff_multispecies.mp hode) hφ hint h0 h1

/-- Continuous-boundary specialization of `scalarVariationalFunctional_eq_zero`: if `φ` and
`u ↦ D u * v u` are continuous on `[0, 1]` with `D 0 * v 0 = 0` and `φ 1 = 0`, then
`ℐ_c[v] = 0`. -/
theorem scalarVariationalFunctional_eq_zero_of_continuousOn
    {c : ℝ} {D f φ ϕ v : ℝ → ℝ}
    (hode : IsScalarPhasePlaneODE c D f v)
    (hφ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (-ϕ u) u)
    (hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1))
    (hφ_one : φ 1 = 0)
    (hflux_cont : ContinuousOn (fun u ↦ D u * v u) (Icc (0 : ℝ) 1))
    (hflux_zero : D 0 * v 0 = 0)
    (hint : IntegrableOn (fun u ↦
      -1 / 2 * ϕ u * (D u) ^ 2 * (v u) ^ 2 + c * v u * D u * φ u - D u * f u * φ u)
      (Ioo (0 : ℝ) 1)) :
    scalarVariationalFunctional c D f φ ϕ v = 0 := by
  rw [scalarVariationalFunctional_eq_multispecies]
  exact multispeciesVariationalFunctional_eq_zero_of_continuousOn
    (isScalarPhasePlaneODE_iff_multispecies.mp hode)
    hφ_deriv hφ_cont hφ_one hflux_cont hflux_zero hint

/-- Pointwise maximizing slope `v*(u) = c * φ(u) / (D(u) * ϕ(u))` of the quadratic part of the
scalar variational integrand. -/
noncomputable def scalarOptimalSlope (c : ℝ) (D φ ϕ : ℝ → ℝ) (u : ℝ) : ℝ :=
  c * φ u / (D u * ϕ u)

/-- Definitional unfolding of `scalarOptimalSlope`. -/
theorem scalarOptimalSlope_def (c : ℝ) (D φ ϕ : ℝ → ℝ) (u : ℝ) :
    scalarOptimalSlope c D φ ϕ u = c * φ u / (D u * ϕ u) :=
  rfl

@[simp, grind =]
theorem scalarOptimalSlope_apply (c : ℝ) (D φ ϕ : ℝ → ℝ) (u : ℝ) :
    scalarOptimalSlope c D φ ϕ u = c * φ u / (D u * ϕ u) :=
  rfl

/-- Exact completion-of-square identity expressing the gap between `c² * φ² / (2 * ϕ)` and the
quadratic slope expression `-1/2 * ϕ * d² * v² + c * v * d * φ` as `(d * ϕ * v - c * φ)² / (2 * ϕ)`
whenever `ϕ ≠ 0`. -/
theorem sq_div_sub_quad_integrand {c d φ ϕ v : ℝ} (hϕ : ϕ ≠ 0) :
    c ^ 2 * φ ^ 2 / (2 * ϕ) - (-1 / 2 * ϕ * d ^ 2 * v ^ 2 + c * v * d * φ) =
      (d * ϕ * v - c * φ) ^ 2 / (2 * ϕ) := by
  field_simp [hϕ]
  ring

/-- Pointwise quadratic upper bound `-1/2 * ϕ * d² * v² + c * v * d * φ ≤ c² * φ² / (2 * ϕ)` valid
whenever `0 < ϕ`. -/
theorem quad_integrand_le_sq_div {c d φ ϕ v : ℝ} (hϕ : 0 < ϕ) :
    -1 / 2 * ϕ * d ^ 2 * v ^ 2 + c * v * d * φ ≤ c ^ 2 * φ ^ 2 / (2 * ϕ) := by
  have hgap := sq_div_sub_quad_integrand (c := c) (d := d) (φ := φ) (v := v) hϕ.ne'
  have hnonneg : 0 ≤ (d * ϕ * v - c * φ) ^ 2 / (2 * ϕ) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- For `d ≠ 0` and `ϕ ≠ 0`, equality holds in `quad_integrand_le_sq_div` if and only if
`v = c * φ / (d * ϕ)` (which equals `scalarOptimalSlope` when evaluated along `(D, φ, ϕ)`). -/
theorem quad_integrand_eq_sq_div_iff {c d φ ϕ v : ℝ} (hd : d ≠ 0) (hϕ : ϕ ≠ 0) :
    -1 / 2 * ϕ * d ^ 2 * v ^ 2 + c * v * d * φ = c ^ 2 * φ ^ 2 / (2 * ϕ) ↔
      v = c * φ / (d * ϕ) := by
  have hgap := sq_div_sub_quad_integrand (c := c) (d := d) (φ := φ) (v := v) hϕ
  have h2ϕ : 2 * ϕ ≠ 0 := mul_ne_zero two_ne_zero hϕ
  have hdϕ : d * ϕ ≠ 0 := mul_ne_zero hd hϕ
  constructor
  · intro heq
    have hsq_div : (d * ϕ * v - c * φ) ^ 2 / (2 * ϕ) = 0 := by linarith
    have hsq : (d * ϕ * v - c * φ) ^ 2 = 0 := (div_eq_zero_iff.mp hsq_div).resolve_right h2ϕ
    rw [eq_div_iff hdϕ]
    linarith [sq_eq_zero_iff.mp hsq]
  · intro hv
    have hlin : d * ϕ * v - c * φ = 0 := by linarith [(eq_div_iff hdϕ).mp hv]
    rw [hlin] at hgap
    norm_num at hgap
    linarith

/-- The Benguria–Depassier test-function Rayleigh quotient
`(∫ u in (0, 1), D u * f u * φ u) / (∫ u in (0, 1), φ(u)² / ϕ u)`. -/
noncomputable def scalarSpeedBoundQuotient (D f φ ϕ : ℝ → ℝ) : ℝ :=
  (∫ u in Ioo (0 : ℝ) 1, D u * f u * φ u) / (∫ u in Ioo (0 : ℝ) 1, (φ u) ^ 2 / ϕ u)

/-- Definitional unfolding of `scalarSpeedBoundQuotient`. -/
theorem scalarSpeedBoundQuotient_def (D f φ ϕ : ℝ → ℝ) :
    scalarSpeedBoundQuotient D f φ ϕ =
      (∫ u in Ioo (0 : ℝ) 1, D u * f u * φ u) / (∫ u in Ioo (0 : ℝ) 1, (φ u) ^ 2 / ϕ u) :=
  rfl

@[simp, grind =]
theorem scalarSpeedBoundQuotient_apply (D f φ ϕ : ℝ → ℝ) :
    scalarSpeedBoundQuotient D f φ ϕ =
      (∫ u in Ioo (0 : ℝ) 1, D u * f u * φ u) / (∫ u in Ioo (0 : ℝ) 1, (φ u) ^ 2 / ϕ u) :=
  rfl

/-- If `φ' = -ϕ` with `ϕ > 0` on `(0, 1)` and `(φ u)² / ϕ u` is integrable on `(0, 1)`, then its
integral over `(0, 1)` is strictly positive. -/
private lemma integral_sq_div_pos_of_hasDerivAt_neg
    {φ ϕ : ℝ → ℝ}
    (hφ : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (-ϕ u) u)
    (hϕ_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < ϕ u)
    (hint_den : IntegrableOn (fun u ↦ (φ u) ^ 2 / ϕ u) (Ioo (0 : ℝ) 1)) :
    0 < ∫ u in Ioo (0 : ℝ) 1, (φ u) ^ 2 / ϕ u := by
  have hanti : StrictAntiOn φ (Ioo (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
      (fun u hu ↦ (hφ u hu).continuousAt.continuousWithinAt) fun u hu ↦ ?_
    rw [interior_Ioo] at hu
    rw [(hφ u hu).deriv]
    linarith [hϕ_pos u hu]
  have hnonneg : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ (φ u) ^ 2 / ϕ u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact div_nonneg (sq_nonneg _) (hϕ_pos u hu).le
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint_den]
  have hsub : Ioo (0 : ℝ) 1 \ {u ∈ Ioo (0 : ℝ) 1 | φ u = 0} ⊆
      Function.support (fun u ↦ (φ u) ^ 2 / ϕ u) ∩ Ioo (0 : ℝ) 1 := by
    rintro u ⟨hu, hu_ne⟩
    exact ⟨(div_pos (sq_pos_of_ne_zero fun h0 ↦ hu_ne ⟨hu, h0⟩) (hϕ_pos u hu)).ne', hu⟩
  have hsubsing : ({u ∈ Ioo (0 : ℝ) 1 | φ u = 0} : Set ℝ).Subsingleton :=
    fun _ ⟨hx, hφx⟩ _ ⟨hy, hφy⟩ ↦ hanti.injOn hx hy (hφx.trans hφy.symm)
  have hmeas_Ioo : (0 : ENNReal) < volume (Ioo (0 : ℝ) 1) := by simp
  calc (0 : ENNReal)
      < volume (Ioo (0 : ℝ) 1 \ {u ∈ Ioo (0 : ℝ) 1 | φ u = 0}) := by
        rwa [measure_sdiff_null (hsubsing.measure_zero volume)]
    _ ≤ volume (Function.support (fun u ↦ (φ u) ^ 2 / ϕ u) ∩ Ioo (0 : ℝ) 1) :=
        measure_mono hsub

/-- Benguria–Depassier lower bound on the squared wave speed: for any solution `v` of
`IsScalarPhasePlaneODE c D f v` and any test function `φ` on `(0, 1)` with `φ' = -ϕ`, `ϕ > 0`,
integrable numerator `D * f * φ` and denominator `φ² / ϕ`, and vanishing boundary flux products
`1/2 * φ(u) * D(u)² * v(u)²` at `0⁺` and `1⁻`, one has
`scalarSpeedBoundQuotient D f φ ϕ ≤ 1 / 2 * c ^ 2`. -/
theorem scalarSpeedBoundQuotient_le_half_sq_speed
    {c : ℝ} {D f φ ϕ v : ℝ → ℝ}
    (hode : IsScalarPhasePlaneODE c D f v)
    (hφ : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (-ϕ u) u)
    (hϕ_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < ϕ u)
    (hint_num : IntegrableOn (fun u ↦ D u * f u * φ u) (Ioo (0 : ℝ) 1))
    (hint_den : IntegrableOn (fun u ↦ (φ u) ^ 2 / ϕ u) (Ioo (0 : ℝ) 1))
    (h0 : Tendsto (fun u ↦ 1 / 2 * φ u * (D u) ^ 2 * (v u) ^ 2) (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto (fun u ↦ 1 / 2 * φ u * (D u) ^ 2 * (v u) ^ 2) (𝓝[<] 1) (𝓝 0)) :
    scalarSpeedBoundQuotient D f φ ϕ ≤ 1 / 2 * c ^ 2 := by
  classical
  let Ψ : ℝ → ℝ := fun u ↦
    if u ∈ Ioo (0 : ℝ) 1 then 1 / 2 * φ u * (D u) ^ 2 * (v u) ^ 2 else 0
  let Ψ' : ℝ → ℝ := fun u ↦
    -1 / 2 * ϕ u * (D u) ^ 2 * (v u) ^ 2 + c * v u * D u * φ u - D u * f u * φ u
  let U : ℝ → ℝ := fun u ↦ 1 / 2 * c ^ 2 * ((φ u) ^ 2 / ϕ u) - D u * f u * φ u
  have hΨ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt Ψ (Ψ' u) u := by
    intro u hu
    obtain ⟨hflux_diff, hflux_ode⟩ := hode u hu
    have hsq : HasDerivAt (fun r ↦ (D r * v r) * (D r * v r))
        (2 * (D u * v u) * deriv (fun r ↦ D r * v r) u) u := by
      refine ((hflux_diff.hasDerivAt.mul hflux_diff.hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ring
    have hprod : HasDerivAt (fun r ↦ 1 / 2 * φ r * (D r) ^ 2 * (v r) ^ 2)
        (1 / 2 * (-ϕ u * ((D u * v u) * (D u * v u)) +
          φ u * (2 * (D u * v u) * deriv (fun r ↦ D r * v r) u))) u :=
      (((hφ u hu).mul hsq).const_mul (1 / 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by simp only [Pi.mul_apply]; ring)
    have hcongr : Ψ =ᶠ[𝓝 u] fun r ↦ 1 / 2 * φ r * (D r) ^ 2 * (v r) ^ 2 := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with r hr
      exact ite_eq_left hr
    refine (hprod.congr_of_eventuallyEq hcongr).congr_deriv ?_
    dsimp [Ψ']
    calc 1 / 2 * (-ϕ u * ((D u * v u) * (D u * v u)) +
          φ u * (2 * (D u * v u) * deriv (fun r ↦ D r * v r) u))
        = -1 / 2 * ϕ u * (D u) ^ 2 * (v u) ^ 2 +
            φ u * D u * (v u * deriv (fun r ↦ D r * v r) u) := by ring
      _ = -1 / 2 * ϕ u * (D u) ^ 2 * (v u) ^ 2 +
            c * v u * D u * φ u - D u * f u * φ u := by rw [hflux_ode]; ring
  have hΨ_cont : ContinuousOn Ψ (Icc (0 : ℝ) 1) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      have h0' := Metric.tendsto_nhdsWithin_nhds.mp h0
      intro ε hε
      obtain ⟨δ, hδ, hδ_le⟩ := h0' ε hε
      refine ⟨min δ 1, lt_min hδ one_pos, fun {r} hr hr_dist ↦ ?_⟩
      have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
      rw [hΨ0]
      rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · rwa [hΨ0, dist_self]
      · have hr1 : r < 1 := by
          have hd1 : dist r 0 < 1 := lt_of_lt_of_le hr_dist (min_le_right _ _)
          rw [Real.dist_eq, sub_zero, abs_of_pos hr0] at hd1
          exact hd1
        rw [show Ψ r = 1 / 2 * φ r * (D r) ^ 2 * (v r) ^ 2 from ite_eq_left ⟨hr0, hr1⟩]
        exact hδ_le hr0 (lt_of_lt_of_le hr_dist (min_le_left _ _))
    · rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
        have h1' := Metric.tendsto_nhdsWithin_nhds.mp h1
        intro ε hε
        obtain ⟨δ, hδ, hδ_le⟩ := h1' ε hε
        refine ⟨min δ 1, lt_min hδ one_pos, fun {r} hr hr_dist ↦ ?_⟩
        have hΨ1 : Ψ 1 = 0 := by simp [Ψ]
        rw [hΨ1]
        rcases eq_or_lt_of_le hr.2 with rfl | hr1
        · rwa [hΨ1, dist_self]
        · have hr0 : 0 < r := by
            have hd1 : dist r 1 < 1 := lt_of_lt_of_le hr_dist (min_le_right _ _)
            rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hr1)] at hd1
            linarith
          rw [show Ψ r = 1 / 2 * φ r * (D r) ^ 2 * (v r) ^ 2 from ite_eq_left ⟨hr0, hr1⟩]
          exact hδ_le hr1 (lt_of_lt_of_le hr_dist (min_le_left _ _))
      · exact (hΨ_deriv u ⟨hu0, hu1⟩).continuousAt.continuousWithinAt
  have hU_int_Icc : IntegrableOn U (Icc (0 : ℝ) 1) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    exact (hint_den.const_mul (1 / 2 * c ^ 2)).sub hint_num
  have hle_pt : ∀ u ∈ Ioo (0 : ℝ) 1, Ψ' u ≤ U u := fun u hu ↦ by
    dsimp [Ψ', U]
    have hq := quad_integrand_le_sq_div (c := c) (d := D u) (φ := φ u) (v := v u) (hϕ_pos u hu)
    have hrew : c ^ 2 * (φ u) ^ 2 / (2 * ϕ u) = 1 / 2 * c ^ 2 * ((φ u) ^ 2 / ϕ u) := by ring
    linarith
  have hsub_le : Ψ 1 - Ψ 0 ≤ ∫ u in (0 : ℝ)..1, U u :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one hΨ_cont
      (fun u hu ↦ (hΨ_deriv u hu).hasDerivWithinAt) hU_int_Icc hle_pt
  have hΨ_ends : Ψ 1 - Ψ 0 = 0 := by simp [Ψ]
  rw [hΨ_ends, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    at hsub_le
  have hsplit : ∫ u in Ioo (0 : ℝ) 1, U u =
      1 / 2 * c ^ 2 * (∫ u in Ioo (0 : ℝ) 1, (φ u) ^ 2 / ϕ u) -
        ∫ u in Ioo (0 : ℝ) 1, D u * f u * φ u := by
    dsimp [U]
    rw [integral_sub (hint_den.const_mul (1 / 2 * c ^ 2)) hint_num, integral_const_mul]
  rw [scalarSpeedBoundQuotient_apply,
    div_le_iff₀ (integral_sq_div_pos_of_hasDerivAt_neg hφ hϕ_pos hint_den)]
  linarith

end ScalarVariationalBound

/-! ### 3. Power-ratio test family `φ_β(u) = ((1 - u) / u) ^ β` and Beta functional `F(β)` -/

section PowerRatioFamily

private lemma rpow_eq_sub_one_mul {x : ℝ} (hx : x ≠ 0) (a : ℝ) :
    x ^ a = x ^ (a - 1) * x := by
  calc x ^ a = x ^ ((a - 1) + 1) := by congr 1; ring
    _ = x ^ (a - 1) * x := Real.rpow_add_one hx (a - 1)

/-- One-parameter Benguria–Depassier power-ratio test function `φ_β(u) = ((1 - u) / u) ^ β`. -/
noncomputable def powerRatioTest (β u : ℝ) : ℝ :=
  ((1 - u) / u) ^ β

/-- Definitional unfolding of `powerRatioTest`. -/
theorem powerRatioTest_def (β u : ℝ) : powerRatioTest β u = ((1 - u) / u) ^ β := rfl

@[simp, grind =]
theorem powerRatioTest_apply (β u : ℝ) : powerRatioTest β u = ((1 - u) / u) ^ β := rfl

/-- On `(0, 1)`, `powerRatioTest β u` factors into `u ^ (-β) * (1 - u) ^ β`. -/
theorem powerRatioTest_eq_mul_rpow (β : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    powerRatioTest β u = u ^ (-β) * (1 - u) ^ β := by
  rw [powerRatioTest_apply, Real.div_rpow (sub_pos.mpr hu.2).le hu.1.le β, div_eq_mul_inv,
    ← Real.rpow_neg hu.1.le β, mul_comm]

/-- On `(0, 1)`, `powerRatioTest β u` is strictly positive for every `β : ℝ`. -/
theorem powerRatioTest_pos (β : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < powerRatioTest β u :=
  Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hu.2) hu.1) β

/-- Negative derivative `ϕ_β(u) = -φ_β'(u) = β * u ^ (-β - 1) * (1 - u) ^ (β - 1)` of
`powerRatioTest β` on `(0, 1)`. -/
noncomputable def powerRatioTestNegDeriv (β u : ℝ) : ℝ :=
  β * u ^ (-β - 1) * (1 - u) ^ (β - 1)

/-- Definitional unfolding of `powerRatioTestNegDeriv`. -/
theorem powerRatioTestNegDeriv_def (β u : ℝ) :
    powerRatioTestNegDeriv β u = β * u ^ (-β - 1) * (1 - u) ^ (β - 1) :=
  rfl

@[simp, grind =]
theorem powerRatioTestNegDeriv_apply (β u : ℝ) :
    powerRatioTestNegDeriv β u = β * u ^ (-β - 1) * (1 - u) ^ (β - 1) :=
  rfl

/-- For `0 < β` and `u ∈ (0, 1)`, `powerRatioTestNegDeriv β u` is strictly positive. -/
theorem powerRatioTestNegDeriv_pos {β u : ℝ} (hβ : 0 < β) (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < powerRatioTestNegDeriv β u :=
  mul_pos (mul_pos hβ (Real.rpow_pos_of_pos hu.1 _))
    (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)

/-- At every `u ∈ (0, 1)` and for every `β : ℝ`, `powerRatioTest β` has derivative
`-powerRatioTestNegDeriv β u`. -/
theorem hasDerivAt_powerRatioTest (β : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (powerRatioTest β) (-powerRatioTestNegDeriv β u) u := by
  have hprod := TauCeti.hasDerivAt_rpow_mul_one_sub_rpow (-β) β (t := u)
    (Or.inl hu.1.ne') (Or.inl hu.2.ne)
  have hcongr : powerRatioTest β =ᶠ[𝓝 u] fun t : ℝ ↦ t ^ (-β) * (1 - t) ^ β := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    exact powerRatioTest_eq_mul_rpow β ht
  refine (hprod.congr_of_eventuallyEq hcongr).congr_deriv ?_
  rw [powerRatioTestNegDeriv_apply, rpow_eq_sub_one_mul hu.1.ne' (-β),
    rpow_eq_sub_one_mul (sub_pos.mpr hu.2).ne' β]
  ring

/-- Pointwise identity `(φ_β u)² / ϕ_β u = β⁻¹ * (u ^ ((2 - β) - 1) * (1 - u) ^ ((2 + β) - 1))`
on `u ∈ (0, 1)` when `β ≠ 0`. -/
private lemma sq_powerRatioTest_div_eq {β u : ℝ} (hβ : β ≠ 0) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (powerRatioTest β u) ^ 2 / powerRatioTestNegDeriv β u =
      β⁻¹ * (u ^ ((2 - β) - 1) * (1 - u) ^ ((2 + β) - 1)) := by
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  rw [powerRatioTest_eq_mul_rpow β hu, powerRatioTestNegDeriv_apply, mul_pow,
    ← Real.rpow_natCast (u ^ (-β)) 2, ← Real.rpow_natCast ((1 - u) ^ β) 2,
    ← Real.rpow_mul hu0.le, ← Real.rpow_mul hu1.le]
  have hu_ne : u ^ (-β - 1) ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
  have h1u_ne : (1 - u) ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hu1 _).ne'
  have hu_split : u ^ (-β * (2 : ℕ)) = u ^ ((2 - β) - 1) * u ^ (-β - 1) := by
    rw [← Real.rpow_add hu0]; congr 1; push_cast; ring
  have h1u_split : (1 - u) ^ (β * (2 : ℕ)) = (1 - u) ^ ((2 + β) - 1) * (1 - u) ^ (β - 1) := by
    rw [← Real.rpow_add hu1]; congr 1; push_cast; ring
  rw [hu_split, h1u_split]
  field_simp [hβ, hu_ne, h1u_ne]

/-- For `β ∈ (0, 2)`, the denominator integrand `(powerRatioTest β u)² / powerRatioTestNegDeriv β u`
is integrable on `(0, 1)`. -/
theorem integrableOn_sq_powerRatioTest_div {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 2) :
    IntegrableOn (fun u ↦ (powerRatioTest β u) ^ 2 / powerRatioTestNegDeriv β u)
      (Ioo (0 : ℝ) 1) := by
  have hbeta_int : IntegrableOn
      (fun u : ℝ ↦ β⁻¹ * (u ^ ((2 - β) - 1) * (1 - u) ^ ((2 + β) - 1))) (Ioo (0 : ℝ) 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨by linarith [hβ.2], by linarith [hβ.1]⟩).const_mul β⁻¹
  exact hbeta_int.congr_fun (fun u hu ↦ (sq_powerRatioTest_div_eq hβ.1.ne' hu).symm)
    measurableSet_Ioo

/-- Exact Euler Beta evaluation
`∫ u in (0, 1), (powerRatioTest β u)² / powerRatioTestNegDeriv β u = B(2 - β, 2 + β) / β`
for `β ∈ (0, 2)`. -/
theorem integral_sq_powerRatioTest_div {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 2) :
    ∫ u in Ioo (0 : ℝ) 1, (powerRatioTest β u) ^ 2 / powerRatioTestNegDeriv β u =
      ProbabilityTheory.beta (2 - β) (2 + β) / β := by
  have hcongr : ∫ u in Ioo (0 : ℝ) 1, (powerRatioTest β u) ^ 2 / powerRatioTestNegDeriv β u =
      ∫ u in Ioo (0 : ℝ) 1, β⁻¹ * (u ^ ((2 - β) - 1) * (1 - u) ^ ((2 + β) - 1)) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ sq_powerRatioTest_div_eq hβ.1.ne' hu
  rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith [hβ.2]) (by linarith [hβ.1]),
    inv_mul_eq_div]

/-- The one-parameter Benguria–Depassier Beta variational functional
`F(β) = β * (∫ u in (0, 1), D u * f u * u ^ (-β) * (1 - u) ^ β) / B(2 - β, 2 + β)`. -/
noncomputable def betaVariationalFunctional (D f : ℝ → ℝ) (β : ℝ) : ℝ :=
  β * (∫ u in Ioo (0 : ℝ) 1, D u * f u * u ^ (-β) * (1 - u) ^ β) /
    ProbabilityTheory.beta (2 - β) (2 + β)

/-- Definitional unfolding of `betaVariationalFunctional`. -/
theorem betaVariationalFunctional_def (D f : ℝ → ℝ) (β : ℝ) :
    betaVariationalFunctional D f β =
      β * (∫ u in Ioo (0 : ℝ) 1, D u * f u * u ^ (-β) * (1 - u) ^ β) /
        ProbabilityTheory.beta (2 - β) (2 + β) :=
  rfl

@[simp, grind =]
theorem betaVariationalFunctional_apply (D f : ℝ → ℝ) (β : ℝ) :
    betaVariationalFunctional D f β =
      β * (∫ u in Ioo (0 : ℝ) 1, D u * f u * u ^ (-β) * (1 - u) ^ β) /
        ProbabilityTheory.beta (2 - β) (2 + β) :=
  rfl

/-- At `β = 0`, `betaVariationalFunctional D f 0 = 0`. -/
theorem betaVariationalFunctional_zero (D f : ℝ → ℝ) :
    betaVariationalFunctional D f 0 = 0 := by
  simp

/-- For `β ∈ (0, 2)`, `betaVariationalFunctional D f β` coincides with
`scalarSpeedBoundQuotient D f (powerRatioTest β) (powerRatioTestNegDeriv β)`. -/
theorem betaVariationalFunctional_eq_scalarSpeedBoundQuotient
    (D f : ℝ → ℝ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 2) :
    betaVariationalFunctional D f β =
      scalarSpeedBoundQuotient D f (powerRatioTest β) (powerRatioTestNegDeriv β) := by
  rw [betaVariationalFunctional_apply, scalarSpeedBoundQuotient_apply,
    integral_sq_powerRatioTest_div hβ]
  have hnum : (∫ u in Ioo (0 : ℝ) 1, D u * f u * u ^ (-β) * (1 - u) ^ β) =
      ∫ u in Ioo (0 : ℝ) 1, D u * f u * powerRatioTest β u :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      rw [powerRatioTest_eq_mul_rpow β hu]; ring
  rw [← hnum, div_div_eq_mul_div, mul_comm]

/-- For every `β ∈ [0, 2)` and any phase-plane travelling wave `v` satisfying the numerator
integrability and endpoint vanishing conditions at `β`, `betaVariationalFunctional D f β` is bounded
above by `1 / 2 * c ^ 2`. -/
theorem betaVariationalFunctional_le_half_sq_speed
    {c : ℝ} {D f v : ℝ → ℝ} {β : ℝ}
    (hode : IsScalarPhasePlaneODE c D f v)
    (hβ : β ∈ Ico (0 : ℝ) 2)
    (hint : IntegrableOn (fun u ↦ D u * f u * u ^ (-β) * (1 - u) ^ β) (Ioo (0 : ℝ) 1))
    (h0 : Tendsto (fun u ↦ 1 / 2 * powerRatioTest β u * (D u) ^ 2 * (v u) ^ 2) (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto (fun u ↦ 1 / 2 * powerRatioTest β u * (D u) ^ 2 * (v u) ^ 2) (𝓝[<] 1) (𝓝 0)) :
    betaVariationalFunctional D f β ≤ 1 / 2 * c ^ 2 := by
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · rw [betaVariationalFunctional_zero]; positivity
  · have hβ_Ioo : β ∈ Ioo (0 : ℝ) 2 := ⟨hβ_pos, hβ.2⟩
    rw [betaVariationalFunctional_eq_scalarSpeedBoundQuotient D f hβ_Ioo]
    have hint_num : IntegrableOn (fun u ↦ D u * f u * powerRatioTest β u) (Ioo (0 : ℝ) 1) :=
      hint.congr_fun (fun u hu ↦ by rw [powerRatioTest_eq_mul_rpow β hu]; ring) measurableSet_Ioo
    exact scalarSpeedBoundQuotient_le_half_sq_speed hode
      (fun u hu ↦ hasDerivAt_powerRatioTest β hu)
      (fun u hu ↦ powerRatioTestNegDeriv_pos hβ_pos hu)
      hint_num (integrableOn_sq_powerRatioTest_div hβ_Ioo) h0 h1

/-- Under numerator integrability and vanishing boundary limits for all `β ∈ (0, 2)`, the image
`betaVariationalFunctional D f '' [0, 2)` is bounded above (guarding `sSup`). -/
theorem bddAbove_betaVariationalFunctional
    {c : ℝ} {D f v : ℝ → ℝ}
    (hode : IsScalarPhasePlaneODE c D f v)
    (hint : ∀ β ∈ Ioo (0 : ℝ) 2,
      IntegrableOn (fun u ↦ D u * f u * u ^ (-β) * (1 - u) ^ β) (Ioo (0 : ℝ) 1))
    (h0 : ∀ β ∈ Ioo (0 : ℝ) 2,
      Tendsto (fun u ↦ 1 / 2 * powerRatioTest β u * (D u) ^ 2 * (v u) ^ 2) (𝓝[>] 0) (𝓝 0))
    (h1 : ∀ β ∈ Ioo (0 : ℝ) 2,
      Tendsto (fun u ↦ 1 / 2 * powerRatioTest β u * (D u) ^ 2 * (v u) ^ 2) (𝓝[<] 1) (𝓝 0)) :
    BddAbove (betaVariationalFunctional D f '' Ico (0 : ℝ) 2) := by
  refine ⟨1 / 2 * c ^ 2, ?_⟩
  rintro _ ⟨β, hβ, rfl⟩
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · rw [betaVariationalFunctional_zero]; positivity
  · exact betaVariationalFunctional_le_half_sq_speed hode hβ
      (hint β ⟨hβ_pos, hβ.2⟩) (h0 β ⟨hβ_pos, hβ.2⟩) (h1 β ⟨hβ_pos, hβ.2⟩)

/-- Supremum wave-speed lower bound `sup_{β ∈ [0, 2)} F(β) ≤ 1 / 2 * c ^ 2` for any scalar
phase-plane wave satisfying numerator integrability and endpoint vanishing on `(0, 2)`. -/
theorem sSup_betaVariationalFunctional_le_half_sq_speed
    {c : ℝ} {D f v : ℝ → ℝ}
    (hode : IsScalarPhasePlaneODE c D f v)
    (hint : ∀ β ∈ Ioo (0 : ℝ) 2,
      IntegrableOn (fun u ↦ D u * f u * u ^ (-β) * (1 - u) ^ β) (Ioo (0 : ℝ) 1))
    (h0 : ∀ β ∈ Ioo (0 : ℝ) 2,
      Tendsto (fun u ↦ 1 / 2 * powerRatioTest β u * (D u) ^ 2 * (v u) ^ 2) (𝓝[>] 0) (𝓝 0))
    (h1 : ∀ β ∈ Ioo (0 : ℝ) 2,
      Tendsto (fun u ↦ 1 / 2 * powerRatioTest β u * (D u) ^ 2 * (v u) ^ 2) (𝓝[<] 1) (𝓝 0)) :
    sSup (betaVariationalFunctional D f '' Ico (0 : ℝ) 2) ≤ 1 / 2 * c ^ 2 := by
  refine csSup_le ((nonempty_Ico.mpr zero_lt_two).image _) ?_
  rintro _ ⟨β, hβ, rfl⟩
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · rw [betaVariationalFunctional_zero]; positivity
  · exact betaVariationalFunctional_le_half_sq_speed hode hβ
      (hint β ⟨hβ_pos, hβ.2⟩) (h0 β ⟨hβ_pos, hβ.2⟩) (h1 β ⟨hβ_pos, hβ.2⟩)

/-- Any measurable function `g` on `(0, 1)` satisfying `|g u| ≤ M * (u * (1 - u))` has integrable
weighted product `g u * u ^ (-β) * (1 - u) ^ β` on `(0, 1)` for all `β ∈ (-2, 2)`. -/
theorem integrableOn_mul_rpow_of_le_mul_one_sub
    {g : ℝ → ℝ} {M β : ℝ}
    (hmeas : AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) 1)))
    (hbound : ∀ u ∈ Ioo (0 : ℝ) 1, |g u| ≤ M * (u * (1 - u)))
    (hβ : β ∈ Ioo (-2 : ℝ) 2) :
    IntegrableOn (fun u ↦ g u * u ^ (-β) * (1 - u) ^ β) (Ioo (0 : ℝ) 1) := by
  have hdom : IntegrableOn
      (fun u : ℝ ↦ M * (u ^ ((2 - β) - 1) * (1 - u) ^ ((2 + β) - 1))) (Ioo (0 : ℝ) 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨by linarith [hβ.2], by linarith [hβ.1]⟩).const_mul M
  have hrpow_meas : Measurable (fun u : ℝ ↦ u ^ (-β) * (1 - u) ^ β) := by fun_prop
  have hprod_meas : AEStronglyMeasurable (fun u ↦ g u * u ^ (-β) * (1 - u) ^ β)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have heq : (fun u ↦ g u * u ^ (-β) * (1 - u) ^ β) =
        fun u ↦ g u * (u ^ (-β) * (1 - u) ^ β) := by ext u; ring
    rw [heq]
    exact hmeas.mul hrpow_meas.aestronglyMeasurable
  refine hdom.mono' hprod_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hrpow_pos : 0 ≤ u ^ (-β) * (1 - u) ^ β :=
    mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg hu1.le _)
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg hrpow_pos]
  have hu_exp : u * u ^ (-β) = u ^ ((2 - β) - 1) := by
    rw [rpow_eq_sub_one_mul hu0.ne' ((2 - β) - 1), mul_comm]
    congr 2; ring
  have h1u_exp : (1 - u) * (1 - u) ^ β = (1 - u) ^ ((2 + β) - 1) := by
    rw [rpow_eq_sub_one_mul hu1.ne' ((2 + β) - 1), mul_comm]
    congr 2; ring
  calc |g u| * (u ^ (-β) * (1 - u) ^ β)
      ≤ M * (u * (1 - u)) * (u ^ (-β) * (1 - u) ^ β) :=
        mul_le_mul_of_nonneg_right (hbound u hu) hrpow_pos
    _ = M * ((u * u ^ (-β)) * ((1 - u) * (1 - u) ^ β)) := by ring
    _ = M * (u ^ ((2 - β) - 1) * (1 - u) ^ ((2 + β) - 1)) := by rw [hu_exp, h1u_exp]

/-- Under a linear endpoint bound `|D u * v u| ≤ M_p * (u * (1 - u))` on `(0, 1)`, the boundary
product `1/2 * powerRatioTest β u * D(u)² * v(u)²` tends to `0` at both `0⁺` and `1⁻` for every
`β ∈ (0, 2)`. -/
private lemma tendsto_powerRatioTest_flux_sq_zero_of_flux_bound
    {D v : ℝ → ℝ} {M_p β : ℝ}
    (hp_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * v u| ≤ M_p * (u * (1 - u)))
    (hβ : β ∈ Ioo (0 : ℝ) 2) :
    Tendsto (fun u ↦ 1 / 2 * powerRatioTest β u * (D u) ^ 2 * (v u) ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun u ↦ 1 / 2 * powerRatioTest β u * (D u) ^ 2 * (v u) ^ 2) (𝓝[<] 1) (𝓝 0) := by
  have hdom_ineq : ∀ u ∈ Ioo (0 : ℝ) 1,
      0 ≤ 1 / 2 * powerRatioTest β u * (D u) ^ 2 * (v u) ^ 2 ∧
        1 / 2 * powerRatioTest β u * (D u) ^ 2 * (v u) ^ 2 ≤
          1 / 2 * M_p ^ 2 * (|u| ^ (2 - β) * |1 - u| ^ (2 + β)) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have hφ_pos : 0 < powerRatioTest β u := powerRatioTest_pos β hu
    refine ⟨by positivity, ?_⟩
    have hsq : (D u) ^ 2 * (v u) ^ 2 ≤ (M_p * (u * (1 - u))) ^ 2 := by
      calc (D u) ^ 2 * (v u) ^ 2 = |D u * v u| ^ 2 := by rw [sq_abs]; ring
        _ ≤ (M_p * (u * (1 - u))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hp_bound u hu) 2
    have hu_rpow : u ^ (-β) * u ^ (2 : ℕ) = |u| ^ (2 - β) := by
      rw [abs_of_pos hu0, ← Real.rpow_natCast u 2, ← Real.rpow_add hu0]
      congr 1; push_cast; ring
    have h1u_rpow : (1 - u) ^ β * (1 - u) ^ (2 : ℕ) = |1 - u| ^ (2 + β) := by
      rw [abs_of_pos hu1, ← Real.rpow_natCast (1 - u) 2, ← Real.rpow_add hu1]
      congr 1; push_cast; ring
    calc 1 / 2 * powerRatioTest β u * (D u) ^ 2 * (v u) ^ 2
        = 1 / 2 * powerRatioTest β u * ((D u) ^ 2 * (v u) ^ 2) := by ring
      _ ≤ 1 / 2 * powerRatioTest β u * (M_p * (u * (1 - u))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 1 / 2 * M_p ^ 2 * ((u ^ (-β) * u ^ (2 : ℕ)) * ((1 - u) ^ β * (1 - u) ^ (2 : ℕ))) := by
          rw [powerRatioTest_eq_mul_rpow β hu]; ring
      _ = 1 / 2 * M_p ^ 2 * (|u| ^ (2 - β) * |1 - u| ^ (2 + β)) := by rw [hu_rpow, h1u_rpow]
  have hcont_upper : Continuous (fun u : ℝ ↦
      1 / 2 * M_p ^ 2 * (|u| ^ (2 - β) * |1 - u| ^ (2 + β))) :=
    continuous_const.mul
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith [hβ.2])).mul
        ((continuous_const.sub continuous_id).abs.rpow_const fun _ ↦ Or.inr (by linarith [hβ.1])))
  constructor
  · have htend0 : Tendsto (fun u : ℝ ↦
        1 / 2 * M_p ^ 2 * (|u| ^ (2 - β) * |1 - u| ^ (2 + β))) (𝓝[>] 0) (𝓝 0) := by
      have hc0 := hcont_upper.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
      rwa [abs_zero, Real.zero_rpow (by linarith [hβ.2]), zero_mul, mul_zero] at hc0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
      (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun u hu ↦ (hdom_ineq u hu).1)
      (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun u hu ↦ (hdom_ineq u hu).2)
  · have htend1 : Tendsto (fun u : ℝ ↦
        1 / 2 * M_p ^ 2 * (|u| ^ (2 - β) * |1 - u| ^ (2 + β))) (𝓝[<] 1) (𝓝 0) := by
      have hc1 := hcont_upper.continuousWithinAt (s := Iio 1) (x := 1) |>.tendsto
      rwa [sub_self, abs_zero, Real.zero_rpow (by linarith [hβ.1]), mul_zero, mul_zero] at hc1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend1
      (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun u hu ↦ (hdom_ineq u hu).1)
      (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun u hu ↦ (hdom_ineq u hu).2)

/-- Boundedness above of `betaVariationalFunctional D f` on `[0, 2)` under endpoint linear bounds
`|D u * f u| ≤ M_f * (u * (1 - u))` and `|D u * v u| ≤ M_p * (u * (1 - u))` on `(0, 1)`. -/
theorem bddAbove_betaVariationalFunctional_of_flux_bound
    {c M_f M_p : ℝ} {D f v : ℝ → ℝ}
    (hode : IsScalarPhasePlaneODE c D f v)
    (hmeas : AEStronglyMeasurable (fun u ↦ D u * f u) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * f u| ≤ M_f * (u * (1 - u)))
    (hp_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * v u| ≤ M_p * (u * (1 - u))) :
    BddAbove (betaVariationalFunctional D f '' Ico (0 : ℝ) 2) :=
  bddAbove_betaVariationalFunctional hode
    (fun _ hβ ↦ integrableOn_mul_rpow_of_le_mul_one_sub hmeas hf_bound ⟨by linarith [hβ.1], hβ.2⟩)
    (fun _ hβ ↦ (tendsto_powerRatioTest_flux_sq_zero_of_flux_bound hp_bound hβ).1)
    (fun _ hβ ↦ (tendsto_powerRatioTest_flux_sq_zero_of_flux_bound hp_bound hβ).2)

/-- Supremum wave-speed lower bound `sup_{β ∈ [0, 2)} F(β) ≤ 1 / 2 * c ^ 2` under endpoint linear
bounds `|D u * f u| ≤ M_f * (u * (1 - u))` and `|D u * v u| ≤ M_p * (u * (1 - u))` on `(0, 1)`. -/
theorem sSup_betaVariationalFunctional_le_half_sq_speed_of_flux_bound
    {c M_f M_p : ℝ} {D f v : ℝ → ℝ}
    (hode : IsScalarPhasePlaneODE c D f v)
    (hmeas : AEStronglyMeasurable (fun u ↦ D u * f u) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * f u| ≤ M_f * (u * (1 - u)))
    (hp_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * v u| ≤ M_p * (u * (1 - u))) :
    sSup (betaVariationalFunctional D f '' Ico (0 : ℝ) 2) ≤ 1 / 2 * c ^ 2 :=
  sSup_betaVariationalFunctional_le_half_sq_speed hode
    (fun _ hβ ↦ integrableOn_mul_rpow_of_le_mul_one_sub hmeas hf_bound ⟨by linarith [hβ.1], hβ.2⟩)
    (fun _ hβ ↦ (tendsto_powerRatioTest_flux_sq_zero_of_flux_bound hp_bound hβ).1)
    (fun _ hβ ↦ (tendsto_powerRatioTest_flux_sq_zero_of_flux_bound hp_bound hβ).2)

end PowerRatioFamily

/-! ### 4. Attaining test function `φ̂`, flux ODE, endpoint asymptotics, and pushed benchmark -/

section AttainmentAndAsymptotics

/-- The attaining Benguria–Depassier test function
`φ̂(u) = exp (-c * ∫ q in u_bar..u, (D q * v q)⁻¹)`. -/
noncomputable def attainingTestFunction (c : ℝ) (D v : ℝ → ℝ) (u_bar u : ℝ) : ℝ :=
  Real.exp (-c * ∫ q in u_bar..u, (D q * v q)⁻¹)

/-- Definitional unfolding of `attainingTestFunction`. -/
theorem attainingTestFunction_def (c : ℝ) (D v : ℝ → ℝ) (u_bar u : ℝ) :
    attainingTestFunction c D v u_bar u = Real.exp (-c * ∫ q in u_bar..u, (D q * v q)⁻¹) :=
  rfl

@[simp, grind =]
theorem attainingTestFunction_apply (c : ℝ) (D v : ℝ → ℝ) (u_bar u : ℝ) :
    attainingTestFunction c D v u_bar u = Real.exp (-c * ∫ q in u_bar..u, (D q * v q)⁻¹) :=
  rfl

/-- Negative derivative `ϕ̂(u) = -φ̂'(u) = c * φ̂(u) / (D(u) * v(u))` of `attainingTestFunction`. -/
noncomputable def attainingTestNegDeriv (c : ℝ) (D v : ℝ → ℝ) (u_bar u : ℝ) : ℝ :=
  c * attainingTestFunction c D v u_bar u / (D u * v u)

/-- Definitional unfolding of `attainingTestNegDeriv`. -/
theorem attainingTestNegDeriv_def (c : ℝ) (D v : ℝ → ℝ) (u_bar u : ℝ) :
    attainingTestNegDeriv c D v u_bar u = c * attainingTestFunction c D v u_bar u / (D u * v u) :=
  rfl

@[simp, grind =]
theorem attainingTestNegDeriv_apply (c : ℝ) (D v : ℝ → ℝ) (u_bar u : ℝ) :
    attainingTestNegDeriv c D v u_bar u = c * attainingTestFunction c D v u_bar u / (D u * v u) :=
  rfl

/-- `attainingTestFunction` is strictly positive everywhere. -/
theorem attainingTestFunction_pos (c : ℝ) (D v : ℝ → ℝ) (u_bar u : ℝ) :
    0 < attainingTestFunction c D v u_bar u :=
  Real.exp_pos _

/-- When `u ↦ D u * v u` is continuous and nonvanishing on `(0, 1)` and `u_bar, u ∈ (0, 1)`,
`attainingTestFunction c D v u_bar` has derivative `-attainingTestNegDeriv c D v u_bar u` at `u`. -/
theorem hasDerivAt_attainingTestFunction
    {c : ℝ} {D v : ℝ → ℝ} {u_bar u : ℝ}
    (hflux_cont : ContinuousOn (fun q ↦ D q * v q) (Ioo (0 : ℝ) 1))
    (hflux_ne : ∀ q ∈ Ioo (0 : ℝ) 1, D q * v q ≠ 0)
    (hu_bar : u_bar ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (attainingTestFunction c D v u_bar)
      (-attainingTestNegDeriv c D v u_bar u) u := by
  have hinv_cont : ContinuousOn (fun q ↦ (D q * v q)⁻¹) (Ioo (0 : ℝ) 1) :=
    hflux_cont.inv₀ hflux_ne
  have hint_iv : IntervalIntegrable (fun q ↦ (D q * v q)⁻¹) volume u_bar u :=
    (hinv_cont.mono ((convex_Ioo 0 1).ordConnected.uIcc_subset hu_bar hu)).intervalIntegrable
  have hcont_at : ContinuousAt (fun q ↦ (D q * v q)⁻¹) u :=
    hinv_cont.continuousAt (Ioo_mem_nhds hu.1 hu.2)
  have hmeas_at : StronglyMeasurableAtFilter (fun q ↦ (D q * v q)⁻¹) (𝓝 u) volume :=
    ⟨Ioo 0 1, Ioo_mem_nhds hu.1 hu.2, hinv_cont.aestronglyMeasurable measurableSet_Ioo⟩
  have hint_deriv : HasDerivAt (fun w ↦ ∫ q in u_bar..w, (D q * v q)⁻¹) (D u * v u)⁻¹ u :=
    intervalIntegral.integral_hasDerivAt_right hint_iv hmeas_at hcont_at
  refine (((hint_deriv.const_mul (-c)).exp).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [attainingTestNegDeriv_apply, attainingTestFunction_apply]
  ring

/-- For `c > 0` and positive continuous flux `D * v > 0` on `(0, 1)` with `u_bar ∈ (0, 1)`,
`attainingTestFunction c D v u_bar` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_attainingTestFunction
    {c : ℝ} {D v : ℝ → ℝ} {u_bar : ℝ}
    (hc : 0 < c)
    (hflux_cont : ContinuousOn (fun q ↦ D q * v q) (Ioo (0 : ℝ) 1))
    (hflux_pos : ∀ q ∈ Ioo (0 : ℝ) 1, 0 < D q * v q)
    (hu_bar : u_bar ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (attainingTestFunction c D v u_bar) (Ioo (0 : ℝ) 1) := by
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (attainingTestFunction c D v u_bar)
      (-attainingTestNegDeriv c D v u_bar u) u := fun u hu ↦
    hasDerivAt_attainingTestFunction hflux_cont (fun q hq ↦ (hflux_pos q hq).ne') hu_bar hu
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt) fun u hu ↦ ?_
  rw [interior_Ioo] at hu
  rw [(hderiv u hu).deriv, neg_lt_zero, attainingTestNegDeriv_apply]
  exact div_pos (mul_pos hc (attainingTestFunction_pos c D v u_bar u)) (hflux_pos u hu)

/-- When `c ≠ 0`, `D u ≠ 0`, and `v u ≠ 0`, the pointwise optimal slope `scalarOptimalSlope`
associated with `(attainingTestFunction, attainingTestNegDeriv)` recovers `v u` identically. -/
theorem scalarOptimalSlope_attainingTestFunction
    {c : ℝ} {D v : ℝ → ℝ} {u_bar u : ℝ}
    (hc : c ≠ 0) (hD : D u ≠ 0) (hv : v u ≠ 0) :
    scalarOptimalSlope c D
      (attainingTestFunction c D v u_bar)
      (attainingTestNegDeriv c D v u_bar) u = v u := by
  rw [scalarOptimalSlope_apply, attainingTestNegDeriv_apply]
  have hφ_ne : attainingTestFunction c D v u_bar u ≠ 0 :=
    (attainingTestFunction_pos c D v u_bar u).ne'
  field_simp [hc, hD, hv, hφ_ne]

/-- Exact attainment of the Benguria–Depassier bound: if `v` solves `IsScalarPhasePlaneODE c D f v`
at speed `c > 0` with `D > 0` and `v > 0` on `(0, 1)`, `u_bar ∈ (0, 1)`, and the numerator/
denominator integrals and endpoint boundary limits converge for `attainingTestFunction`, then
`scalarSpeedBoundQuotient D f φ̂ ϕ̂ = 1 / 2 * c ^ 2`. -/
theorem scalarSpeedBoundQuotient_attainingTestFunction_eq_half_sq_speed
    {c : ℝ} {D f v : ℝ → ℝ} {u_bar : ℝ}
    (hode : IsScalarPhasePlaneODE c D f v)
    (hc : 0 < c)
    (hD_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < D u)
    (hv_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < v u)
    (hu_bar : u_bar ∈ Ioo (0 : ℝ) 1)
    (hint_num : IntegrableOn
      (fun u ↦ D u * f u * attainingTestFunction c D v u_bar u) (Ioo (0 : ℝ) 1))
    (hint_den : IntegrableOn
      (fun u ↦ (attainingTestFunction c D v u_bar u) ^ 2 /
        attainingTestNegDeriv c D v u_bar u) (Ioo (0 : ℝ) 1))
    (h0 : Tendsto
      (fun u ↦ 1 / 2 * attainingTestFunction c D v u_bar u * (D u) ^ 2 * (v u) ^ 2)
      (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto
      (fun u ↦ 1 / 2 * attainingTestFunction c D v u_bar u * (D u) ^ 2 * (v u) ^ 2)
      (𝓝[<] 1) (𝓝 0)) :
    scalarSpeedBoundQuotient D f
      (attainingTestFunction c D v u_bar)
      (attainingTestNegDeriv c D v u_bar) = 1 / 2 * c ^ 2 := by
  let φ_hat := attainingTestFunction c D v u_bar
  let ϕ_hat := attainingTestNegDeriv c D v u_bar
  have hflux_cont : ContinuousOn (fun q ↦ D q * v q) (Ioo (0 : ℝ) 1) := fun q hq ↦
    (hode q hq).1.continuousAt.continuousWithinAt
  have hflux_pos : ∀ q ∈ Ioo (0 : ℝ) 1, 0 < D q * v q := fun q hq ↦
    mul_pos (hD_pos q hq) (hv_pos q hq)
  have hφ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt φ_hat (-ϕ_hat u) u := fun u hu ↦
    hasDerivAt_attainingTestFunction hflux_cont (fun q hq ↦ (hflux_pos q hq).ne') hu_bar hu
  have hϕ_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < ϕ_hat u := fun u hu ↦
    div_pos (mul_pos hc (attainingTestFunction_pos c D v u_bar u)) (hflux_pos u hu)
  have hquad_eq : ∀ u ∈ Ioo (0 : ℝ) 1,
      -1 / 2 * ϕ_hat u * (D u) ^ 2 * (v u) ^ 2 + c * v u * D u * φ_hat u =
        1 / 2 * c ^ 2 * ((φ_hat u) ^ 2 / ϕ_hat u) := by
    intro u hu
    have hopt := scalarOptimalSlope_attainingTestFunction (u_bar := u_bar)
      hc.ne' (hD_pos u hu).ne' (hv_pos u hu).ne'
    rw [scalarOptimalSlope_apply] at hopt
    have heq := (quad_integrand_eq_sq_div_iff (hD_pos u hu).ne' (hϕ_pos u hu).ne').mpr hopt.symm
    calc -1 / 2 * ϕ_hat u * (D u) ^ 2 * (v u) ^ 2 + c * v u * D u * φ_hat u
        = c ^ 2 * (φ_hat u) ^ 2 / (2 * ϕ_hat u) := heq
      _ = 1 / 2 * c ^ 2 * ((φ_hat u) ^ 2 / ϕ_hat u) := by ring
  have hdom_int : IntegrableOn
      (fun u ↦ 1 / 2 * c ^ 2 * ((φ_hat u) ^ 2 / ϕ_hat u) - D u * f u * φ_hat u) (Ioo (0 : ℝ) 1) :=
    (hint_den.const_mul (1 / 2 * c ^ 2)).sub hint_num
  have hint_func : IntegrableOn (fun u ↦
      -1 / 2 * ϕ_hat u * (D u) ^ 2 * (v u) ^ 2 + c * v u * D u * φ_hat u -
        D u * f u * φ_hat u) (Ioo (0 : ℝ) 1) :=
    hdom_int.congr_fun (fun u hu ↦ by dsimp only; rw [hquad_eq u hu]) measurableSet_Ioo
  have hzero := scalarVariationalFunctional_eq_zero hode hφ_deriv hint_func h0 h1
  rw [scalarVariationalFunctional_apply] at hzero
  have hcongr_int : (∫ u in Ioo (0 : ℝ) 1,
      (-1 / 2 * ϕ_hat u * (D u) ^ 2 * (v u) ^ 2 + c * v u * D u * φ_hat u -
        D u * f u * φ_hat u)) =
      1 / 2 * c ^ 2 * (∫ u in Ioo (0 : ℝ) 1, (φ_hat u) ^ 2 / ϕ_hat u) -
        ∫ u in Ioo (0 : ℝ) 1, D u * f u * φ_hat u := by
    calc _ = ∫ u in Ioo (0 : ℝ) 1,
          (1 / 2 * c ^ 2 * ((φ_hat u) ^ 2 / ϕ_hat u) - D u * f u * φ_hat u) :=
          setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [hquad_eq u hu]
      _ = _ := by
          rw [integral_sub (hint_den.const_mul (1 / 2 * c ^ 2)) hint_num, integral_const_mul]
  rw [hcongr_int] at hzero
  rw [scalarSpeedBoundQuotient_apply,
    div_eq_iff (integral_sq_div_pos_of_hasDerivAt_neg hφ_deriv hϕ_pos hint_den).ne']
  linarith

/-- When `D(u) ≠ 0` on `(0, 1)`, `IsScalarPhasePlaneODE c D f v` is equivalent to the scalar flux
equation `p(u) * p'(u) - c * p(u) + D(u) * f(u) = 0` in `p(u) = D(u) * v(u)`. -/
theorem isScalarPhasePlaneODE_iff_flux_ode
    {c : ℝ} {D f v : ℝ → ℝ} (hD : ∀ u ∈ Ioo (0 : ℝ) 1, D u ≠ 0) :
    IsScalarPhasePlaneODE c D f v ↔
      ∀ u ∈ Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (fun r ↦ D r * v r) u ∧
        (D u * v u) * deriv (fun r ↦ D r * v r) u - c * (D u * v u) + D u * f u = 0 := by
  rw [isScalarPhasePlaneODE_iff]
  refine forall_congr' fun u ↦ imp_congr_right fun hu ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun heq ↦ by linear_combination D u * heq, fun hflux ↦ ?_⟩
  have hmul : D u * (v u * deriv (fun r ↦ D r * v r) u - (c * v u - f u)) = 0 := by
    linear_combination hflux
  linarith [(mul_eq_zero.mp hmul).resolve_left (hD u hu)]

/-- Linear marginal stability speed `c_L = 2 * √(D₀ * f'₀)` from linearization at `u = 0`. -/
noncomputable def linearMarginalSpeed (D₀ f'₀ : ℝ) : ℝ :=
  2 * Real.sqrt (D₀ * f'₀)

/-- Definitional unfolding of `linearMarginalSpeed`. -/
theorem linearMarginalSpeed_def (D₀ f'₀ : ℝ) :
    linearMarginalSpeed D₀ f'₀ = 2 * Real.sqrt (D₀ * f'₀) :=
  rfl

@[simp, grind =]
theorem linearMarginalSpeed_apply (D₀ f'₀ : ℝ) :
    linearMarginalSpeed D₀ f'₀ = 2 * Real.sqrt (D₀ * f'₀) :=
  rfl

/-- Larger leading-edge characteristic root `α = (c + √(c² - 4 * D₀ * f'₀)) / 2` of the auxiliary
equation `m² - c * m + D₀ * f'₀ = 0` around `u = 0`. -/
noncomputable def leadingEdgeDecayRate (c D₀ f'₀ : ℝ) : ℝ :=
  (c + Real.sqrt (c ^ 2 - 4 * D₀ * f'₀)) / 2

/-- Definitional unfolding of `leadingEdgeDecayRate`. -/
theorem leadingEdgeDecayRate_def (c D₀ f'₀ : ℝ) :
    leadingEdgeDecayRate c D₀ f'₀ = (c + Real.sqrt (c ^ 2 - 4 * D₀ * f'₀)) / 2 :=
  rfl

@[simp, grind =]
theorem leadingEdgeDecayRate_apply (c D₀ f'₀ : ℝ) :
    leadingEdgeDecayRate c D₀ f'₀ = (c + Real.sqrt (c ^ 2 - 4 * D₀ * f'₀)) / 2 :=
  rfl

/-- For `c > 0`, `leadingEdgeDecayRate c D₀ f'₀` is strictly positive. -/
theorem leadingEdgeDecayRate_pos {c D₀ f'₀ : ℝ} (hc : 0 < c) :
    0 < leadingEdgeDecayRate c D₀ f'₀ := by
  rw [leadingEdgeDecayRate_apply]
  linarith [Real.sqrt_nonneg (c ^ 2 - 4 * D₀ * f'₀)]

/-- When `D₀ * f'₀ ≥ 0` and `linearMarginalSpeed D₀ f'₀ ≤ c`, `leadingEdgeDecayRate` solves
`α² - c * α + D₀ * f'₀ = 0` and is the larger real root. -/
theorem leadingEdgeDecayRate_sq_sub
    {c D₀ f'₀ : ℝ} (hDf : 0 ≤ D₀ * f'₀) (hcL : linearMarginalSpeed D₀ f'₀ ≤ c) :
    (leadingEdgeDecayRate c D₀ f'₀) ^ 2 - c * leadingEdgeDecayRate c D₀ f'₀ + D₀ * f'₀ = 0 ∧
      ∀ m : ℝ, m ^ 2 - c * m + D₀ * f'₀ = 0 → m ≤ leadingEdgeDecayRate c D₀ f'₀ := by
  have hcL_sq : 4 * (D₀ * f'₀) ≤ c ^ 2 := by
    have hsq : (linearMarginalSpeed D₀ f'₀) ^ 2 ≤ c ^ 2 :=
      pow_le_pow_left₀ (by rw [linearMarginalSpeed_apply]; positivity) hcL 2
    rw [linearMarginalSpeed_apply, mul_pow, Real.sq_sqrt hDf] at hsq
    linarith
  have hdisc : 0 ≤ c ^ 2 - 4 * D₀ * f'₀ := by linarith
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [leadingEdgeDecayRate_apply]
    nlinarith [Real.sq_sqrt hdisc]
  · rw [leadingEdgeDecayRate_apply]
    have hm_sq : (2 * m - c) ^ 2 = c ^ 2 - 4 * D₀ * f'₀ := by linear_combination 4 * hm
    have hle : 2 * m - c ≤ Real.sqrt (c ^ 2 - 4 * D₀ * f'₀) := by
      rw [← hm_sq, Real.sqrt_sq_eq_abs]; exact le_abs_self _
    linarith

/-- For `c ≥ 0` and `D₀ * f'₀ ≥ 0`, the leading-edge auxiliary equation
`m² - c * m + D₀ * f'₀ = 0` admits a real root if and only if `linearMarginalSpeed D₀ f'₀ ≤ c`. -/
theorem exists_leadingEdge_root_iff
    {c D₀ f'₀ : ℝ} (hc : 0 ≤ c) (hDf : 0 ≤ D₀ * f'₀) :
    (∃ m : ℝ, m ^ 2 - c * m + D₀ * f'₀ = 0) ↔ linearMarginalSpeed D₀ f'₀ ≤ c := by
  refine ⟨?_, fun hcL ↦ ⟨leadingEdgeDecayRate c D₀ f'₀, (leadingEdgeDecayRate_sq_sub hDf hcL).1⟩⟩
  rintro ⟨m, hm⟩
  have hdisc : 4 * (D₀ * f'₀) ≤ c ^ 2 := by linarith [sq_nonneg (2 * m - c)]
  have hcL_sq : (linearMarginalSpeed D₀ f'₀) ^ 2 = 4 * (D₀ * f'₀) := by
    rw [linearMarginalSpeed_apply, mul_pow, Real.sq_sqrt hDf]; ring
  nlinarith [Real.sqrt_nonneg (D₀ * f'₀)]

/-- In the real-root regime `c > 0`, `D₀ * f'₀ ≥ 0`, and `linearMarginalSpeed D₀ f'₀ ≤ c`, the
leading-edge integrability condition `c / leadingEdgeDecayRate c D₀ f'₀ < 2` holds if and only if
the wave is strictly faster than the linear marginal speed (`linearMarginalSpeed D₀ f'₀ < c`). -/
theorem div_leadingEdgeDecayRate_lt_two_iff
    {c D₀ f'₀ : ℝ} (hc : 0 < c) (hDf : 0 ≤ D₀ * f'₀)
    (hcL : linearMarginalSpeed D₀ f'₀ ≤ c) :
    c / leadingEdgeDecayRate c D₀ f'₀ < 2 ↔ linearMarginalSpeed D₀ f'₀ < c := by
  rw [div_lt_iff₀ (leadingEdgeDecayRate_pos hc), leadingEdgeDecayRate_apply]
  have hmul : 2 * ((c + Real.sqrt (c ^ 2 - 4 * D₀ * f'₀)) / 2) =
      c + Real.sqrt (c ^ 2 - 4 * D₀ * f'₀) := by ring
  rw [hmul]
  have hcL_sq : (linearMarginalSpeed D₀ f'₀) ^ 2 = 4 * D₀ * f'₀ := by
    rw [linearMarginalSpeed_apply, mul_pow, Real.sq_sqrt hDf]; ring
  constructor
  · intro hlt
    have hdisc_pos : 0 < c ^ 2 - 4 * D₀ * f'₀ := Real.sqrt_pos.mp (by linarith)
    have hlt_sq : (linearMarginalSpeed D₀ f'₀) ^ 2 < c ^ 2 := by linarith
    exact lt_of_le_of_ne hcL fun heq ↦ by rw [heq] at hlt_sq; exact lt_irrefl _ hlt_sq
  · intro hlt
    have hcL_nonneg : 0 ≤ linearMarginalSpeed D₀ f'₀ := by
      rw [linearMarginalSpeed_apply]; positivity
    have hlt_sq : (linearMarginalSpeed D₀ f'₀) ^ 2 < c ^ 2 :=
      pow_lt_pow_left₀ hlt hcL_nonneg two_ne_zero
    linarith [Real.sqrt_pos.mpr (by linarith : 0 < c ^ 2 - 4 * D₀ * f'₀)]

/-- Integrating the linearized leading-edge flux ansatz `p(q) = α * q` (`α ≠ 0`) on `(0, ∞)` gives
`exp (-c * ∫ q in u_bar..u, (α * q)⁻¹) = (u / u_bar) ^ (-c / α)` (specializing at `u_bar = 1` to
`u ^ (-c / α)`). -/
theorem exp_neg_mul_integral_leadingEdge_eq
    {c α u_bar u : ℝ} (hα : α ≠ 0) (hu_bar : 0 < u_bar) (hu : 0 < u) :
    Real.exp (-c * ∫ q in u_bar..u, (α * q)⁻¹) = (u / u_bar) ^ (-c / α) := by
  have hint : ∫ q in u_bar..u, (α * q)⁻¹ = α⁻¹ * Real.log (u / u_bar) := by
    have hrew : (fun q : ℝ ↦ (α * q)⁻¹) = fun q : ℝ ↦ α⁻¹ * q⁻¹ := by
      ext q; rw [mul_inv_rev, mul_comm]
    rw [hrew, intervalIntegral.integral_const_mul, integral_inv_of_pos hu_bar hu]
  rw [hint, Real.rpow_def_of_pos (div_pos hu hu_bar)]
  congr 1
  field_simp [hα]

/-- Positive back-edge characteristic root `r = (-c + √(c² - 4 * D₁ * f'₁)) / 2` of the auxiliary
equation `r² + c * r + D₁ * f'₁ = 0` around the stable equilibrium `u = 1`. -/
noncomputable def backEdgeDecayRate (c D₁ f'₁ : ℝ) : ℝ :=
  (-c + Real.sqrt (c ^ 2 - 4 * D₁ * f'₁)) / 2

/-- Definitional unfolding of `backEdgeDecayRate`. -/
theorem backEdgeDecayRate_def (c D₁ f'₁ : ℝ) :
    backEdgeDecayRate c D₁ f'₁ = (-c + Real.sqrt (c ^ 2 - 4 * D₁ * f'₁)) / 2 :=
  rfl

@[simp, grind =]
theorem backEdgeDecayRate_apply (c D₁ f'₁ : ℝ) :
    backEdgeDecayRate c D₁ f'₁ = (-c + Real.sqrt (c ^ 2 - 4 * D₁ * f'₁)) / 2 :=
  rfl

/-- Whenever `D₁ * f'₁ < 0` (e.g. `D(1) > 0` and `f'(1) < 0` at the stable state `u = 1`),
`backEdgeDecayRate c D₁ f'₁` is strictly positive for every wave speed `c : ℝ`. -/
theorem backEdgeDecayRate_pos {c D₁ f'₁ : ℝ} (hDf₁ : D₁ * f'₁ < 0) :
    0 < backEdgeDecayRate c D₁ f'₁ := by
  rw [backEdgeDecayRate_apply]
  have hsqrt_lt : |c| < Real.sqrt (c ^ 2 - 4 * D₁ * f'₁) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith)
  linarith [le_abs_self c]

/-- Whenever `0 ≤ c ^ 2 - 4 * D₁ * f'₁`, `backEdgeDecayRate c D₁ f'₁` solves the auxiliary
quadratic `r² + c * r + D₁ * f'₁ = 0`. -/
theorem backEdgeDecayRate_sq_add {c D₁ f'₁ : ℝ} (hdisc : 0 ≤ c ^ 2 - 4 * D₁ * f'₁) :
    (backEdgeDecayRate c D₁ f'₁) ^ 2 + c * backEdgeDecayRate c D₁ f'₁ + D₁ * f'₁ = 0 := by
  rw [backEdgeDecayRate_apply]
  nlinarith [Real.sq_sqrt hdisc]

/-- For any positive wave speed `c > 0` and stable back-edge product `D₁ * f'₁ < 0`, the back-edge
exponent `c / backEdgeDecayRate c D₁ f'₁` is strictly positive (imposing no speed restriction). -/
theorem div_backEdgeDecayRate_pos {c D₁ f'₁ : ℝ} (hc : 0 < c) (hDf₁ : D₁ * f'₁ < 0) :
    0 < c / backEdgeDecayRate c D₁ f'₁ :=
  div_pos hc (backEdgeDecayRate_pos hDf₁)

/-- Integrating the linearized back-edge flux ansatz `p(q) = r * (1 - q)` (`r ≠ 0`) for any
`u_bar, u < 1` (in particular on `[0, 1)`) gives
`exp (-c * ∫ q in u_bar..u, (r * (1 - q))⁻¹) = ((1 - u) / (1 - u_bar)) ^ (c / r)`. -/
theorem exp_neg_mul_integral_backEdge_eq
    {c r u_bar u : ℝ} (hr : r ≠ 0) (hu_bar : u_bar < 1) (hu : u < 1) :
    Real.exp (-c * ∫ q in u_bar..u, (r * (1 - q))⁻¹) =
      ((1 - u) / (1 - u_bar)) ^ (c / r) := by
  have h1u_bar : 0 < 1 - u_bar := sub_pos.mpr hu_bar
  have h1u : 0 < 1 - u := sub_pos.mpr hu
  have hint : ∫ q in u_bar..u, (r * (1 - q))⁻¹ = -r⁻¹ * Real.log ((1 - u) / (1 - u_bar)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ (r * s)⁻¹) 1
      (a := u_bar) (b := u)
    have hrew : (fun s : ℝ ↦ (r * s)⁻¹) = fun s : ℝ ↦ r⁻¹ * s⁻¹ := by
      ext s; rw [mul_inv_rev, mul_comm]
    rw [hcomp, intervalIntegral.integral_symm, hrew, intervalIntegral.integral_const_mul,
      integral_inv_of_pos h1u_bar h1u]
    ring
  rw [hint, Real.rpow_def_of_pos (div_pos h1u h1u_bar)]
  congr 1
  field_simp [hr]

/-- For `r ≠ 0` and `u < 1`, the linearized back-edge integrand `(r * (1 - q))⁻¹` is not interval
integrable on `u..1` due to the simple pole at `q = 1`. -/
theorem not_intervalIntegrable_backEdge_at_one
    {r u : ℝ} (hr : r ≠ 0) (hu : u < 1) :
    ¬ IntervalIntegrable (fun q ↦ (r * (1 - q))⁻¹) volume u 1 := by
  intro hint
  have hscaled : IntervalIntegrable (fun q ↦ (q - 1)⁻¹) volume u 1 := by
    refine (hint.const_mul (-r)).congr fun q _ ↦ ?_
    by_cases hq : q = 1
    · simp [hq]
    · field_simp [hr, sub_ne_zero.mpr (Ne.symm hq), sub_ne_zero.mpr hq]
      ring
  rcases intervalIntegrable_sub_inv_iff.mp hscaled with heq | hnot_mem
  · exact hu.ne heq
  · exact hnot_mem right_mem_uIcc

/-- Joint non-vacuity benchmark on the nonlinear pushed wave with `D(u) = 1`,
`f(u) = u * (1 - u) * (1 / 2 + 2 * u)`, `c = 3 / 2`, logistic front `u₁(z) = (1 + exp z)⁻¹`, and
phase-plane slope `v(u) = u * (1 - u)`:
1. `ρ(x, t) = u₁(x - 3/2 * t)` solves `IsScalarRDSolution`;
2. `(u₁, v ∘ u₁)` solves `IsScalarTravellingWaveODE` and `v` solves `IsScalarPhasePlaneODE`;
3. `sSup (betaVariationalFunctional D f '' [0, 2)) = 1 / 2 * (3 / 2)² = 9 / 8`;
4. `scalarSpeedBoundQuotient` at `attainingTestFunction (3 / 2) D v (1 / 2)` attains `9 / 8`;
5. `linearMarginalSpeed 1 (deriv f 0) = √2 < 3 / 2` (strict pushed-wave selection). -/
theorem pushedScalarWave_benchmark :
    let D : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun u ↦ u * (1 - u) * (1 / 2 + 2 * u)
    let c : ℝ := 3 / 2
    let u₁ : ℝ → ℝ := fun z ↦ (1 + Real.exp z)⁻¹
    let v : ℝ → ℝ := fun u ↦ u * (1 - u)
    IsScalarRDSolution D f (fun x t ↦ u₁ (x - c * t)) ∧
      IsScalarTravellingWaveODE c D f u₁ (fun z ↦ v (u₁ z)) ∧
      IsScalarPhasePlaneODE c D f v ∧
      sSup (betaVariationalFunctional D f '' Ico (0 : ℝ) 2) = 1 / 2 * c ^ 2 ∧
      scalarSpeedBoundQuotient D f
        (attainingTestFunction c D v (1 / 2))
        (attainingTestNegDeriv c D v (1 / 2)) = 1 / 2 * c ^ 2 ∧
      linearMarginalSpeed (D 0) (deriv f 0) < c := by
  dsimp only
  let D : ℝ → ℝ := fun _ ↦ 1
  let f : ℝ → ℝ := fun u ↦ u * (1 - u) * (1 / 2 + 2 * u)
  let c : ℝ := 3 / 2
  let u₁ : ℝ → ℝ := fun z ↦ (1 + Real.exp z)⁻¹
  let v : ℝ → ℝ := fun u ↦ u * (1 - u)
  have hu₁_deriv : ∀ z : ℝ, HasDerivAt u₁ (-v (u₁ z)) z := fun z ↦ by
    have hpos : 0 < 1 + Real.exp z := add_pos one_pos (Real.exp_pos z)
    refine ((((Real.hasDerivAt_exp z).const_add 1).inv hpos.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp [u₁, v]; field_simp [hpos.ne']; ring
  have hu₁_cont : Continuous u₁ :=
    (continuous_const.add Real.continuous_exp).inv₀ fun z ↦ (add_pos one_pos (Real.exp_pos z)).ne'
  have hu₁_anti : StrictAnti u₁ := by
    refine strictAnti_of_deriv_neg fun z ↦ ?_
    rw [(hu₁_deriv z).deriv]; dsimp [u₁, v]
    have hpos : 0 < 1 + Real.exp z := add_pos one_pos (Real.exp_pos z)
    have hexp : 0 < Real.exp z := Real.exp_pos z
    have h1 : 1 - (1 + Real.exp z)⁻¹ = Real.exp z / (1 + Real.exp z) := by
      field_simp [hpos.ne']; ring
    rw [h1]; linarith [mul_pos (inv_pos.mpr hpos) (div_pos hexp hpos)]
  have hu₁_bot : Tendsto u₁ atBot (𝓝 1) := by
    simpa [u₁] using (Real.tendsto_exp_atBot.const_add 1).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have hu₁_top : Tendsto u₁ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 Real.tendsto_exp_atTop)
  have hu₁_range : Set.range u₁ = Ioo (0 : ℝ) 1 :=
    range_eq_Ioo_of_strictAnti_tendsto hu₁_cont hu₁_anti hu₁_bot hu₁_top
  have hv_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < v u := fun u hu ↦ mul_pos hu.1 (sub_pos.mpr hu.2)
  have hpp : IsScalarPhasePlaneODE c D f v := by
    rw [isScalarPhasePlaneODE_iff]
    intro u _
    have hd : HasDerivAt (fun r : ℝ ↦ D r * v r) (1 - 2 * u) u := by
      refine (((hasDerivAt_id u).mul ((hasDerivAt_id u).const_sub 1)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by dsimp [D, v]; ring)).congr_deriv ?_
      simp only [id_eq]; ring
    exact ⟨hd.differentiableAt, by rw [hd.deriv]; dsimp [c, f, v]; ring⟩
  have htw : IsScalarTravellingWaveODE c D f u₁ (fun z ↦ v (u₁ z)) :=
    (isScalarTravellingWaveODE_comp_iff hu₁_deriv hu₁_range hv_pos).mpr hpp
  have hf_meas : AEStronglyMeasurable (fun u ↦ D u * f u) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Continuous.aestronglyMeasurable ?_
    dsimp [D, f]; fun_prop
  have hf_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * f u| ≤ (5 / 2 : ℝ) * (u * (1 - u)) := fun u hu ↦ by
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    dsimp [D, f]; rw [one_mul, abs_of_pos (by positivity)]
    calc u * (1 - u) * (1 / 2 + 2 * u)
        ≤ u * (1 - u) * (5 / 2) := mul_le_mul_of_nonneg_left (by linarith [hu.2]) (by positivity)
      _ = (5 / 2 : ℝ) * (u * (1 - u)) := by ring
  have hp_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * v u| ≤ 1 * (u * (1 - u)) := fun u hu ↦ by
    dsimp [D, v]; rw [one_mul, abs_of_pos (mul_pos hu.1 (sub_pos.mpr hu.2))]
  have hsSup_le : sSup (betaVariationalFunctional D f '' Ico (0 : ℝ) 2) ≤ 1 / 2 * c ^ 2 :=
    sSup_betaVariationalFunctional_le_half_sq_speed_of_flux_bound hpp hf_meas hf_bound hp_bound
  have hF_val : betaVariationalFunctional D f (3 / 2) = 1 / 2 * c ^ 2 := by
    rw [betaVariationalFunctional_apply]
    have hint1 : IntegrableOn
        (fun u : ℝ ↦ 1 / 2 * (u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ ((7 / 2 : ℝ) - 1)))
        (Ioo (0 : ℝ) 1) :=
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by norm_num, by norm_num⟩).const_mul _
    have hint2 : IntegrableOn
        (fun u : ℝ ↦ 2 * (u ^ ((3 / 2 : ℝ) - 1) * (1 - u) ^ ((7 / 2 : ℝ) - 1)))
        (Ioo (0 : ℝ) 1) :=
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by norm_num, by norm_num⟩).const_mul _
    have hcongr :
        (∫ u in Ioo (0 : ℝ) 1, D u * f u * u ^ (-(3 / 2 : ℝ)) * (1 - u) ^ (3 / 2 : ℝ)) =
          ∫ u in Ioo (0 : ℝ) 1,
            (1 / 2 * (u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ ((7 / 2 : ℝ) - 1)) +
              2 * (u ^ ((3 / 2 : ℝ) - 1) * (1 - u) ^ ((7 / 2 : ℝ) - 1))) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      dsimp [D, f]
      have hu_a : u * u ^ (-(3 / 2 : ℝ)) = u ^ ((1 / 2 : ℝ) - 1) := by
        rw [rpow_eq_sub_one_mul hu.1.ne' ((1 / 2 : ℝ) - 1), mul_comm]; norm_num
      have hu_b : u * (u * u ^ (-(3 / 2 : ℝ))) = u ^ ((3 / 2 : ℝ) - 1) := by
        rw [hu_a, rpow_eq_sub_one_mul hu.1.ne' ((3 / 2 : ℝ) - 1), mul_comm]; norm_num
      have h1u_a : (1 - u) * (1 - u) ^ (3 / 2 : ℝ) = (1 - u) ^ ((7 / 2 : ℝ) - 1) := by
        rw [rpow_eq_sub_one_mul (sub_pos.mpr hu.2).ne' ((7 / 2 : ℝ) - 1), mul_comm]; norm_num
      calc 1 * (u * (1 - u) * (1 / 2 + 2 * u)) * u ^ (-(3 / 2 : ℝ)) * (1 - u) ^ (3 / 2 : ℝ)
          = 1 / 2 * ((u * u ^ (-(3 / 2 : ℝ))) * ((1 - u) * (1 - u) ^ (3 / 2 : ℝ))) +
              2 * ((u * (u * u ^ (-(3 / 2 : ℝ)))) * ((1 - u) * (1 - u) ^ (3 / 2 : ℝ))) := by ring
        _ = _ := by rw [hu_b, hu_a, h1u_a]
    have hb1 : ∫ u in Ioo (0 : ℝ) 1, u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ ((7 / 2 : ℝ) - 1) =
        ProbabilityTheory.beta (1 / 2) (7 / 2) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      exact TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) (by norm_num)
    have hb2 : ∫ u in Ioo (0 : ℝ) 1, u ^ ((3 / 2 : ℝ) - 1) * (1 - u) ^ ((7 / 2 : ℝ) - 1) =
        1 / 8 * ProbabilityTheory.beta (1 / 2) (7 / 2) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) (by norm_num)]
      have hstep := ProbabilityTheory.beta_add_one_left (a := (1 / 2 : ℝ)) (b := (7 / 2 : ℝ))
        (by norm_num) (by norm_num)
      norm_num at hstep ⊢
      exact hstep
    have hbeta_ne : ProbabilityTheory.beta (1 / 2) (7 / 2) ≠ 0 :=
      (ProbabilityTheory.beta_pos (by norm_num) (by norm_num)).ne'
    rw [hcongr, integral_add hint1 hint2, integral_const_mul, integral_const_mul, hb1, hb2]
    have hsub1 : (2 : ℝ) - 3 / 2 = 1 / 2 := by norm_num
    have hsub2 : (2 : ℝ) + 3 / 2 = 7 / 2 := by norm_num
    rw [hsub1, hsub2]; dsimp [c]; field_simp [hbeta_ne]; ring
  have hsSup_eq : sSup (betaVariationalFunctional D f '' Ico (0 : ℝ) 2) = 1 / 2 * c ^ 2 :=
    le_antisymm hsSup_le (hF_val ▸ le_csSup
      (bddAbove_betaVariationalFunctional_of_flux_bound hpp hf_meas hf_bound hp_bound)
      ⟨3 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
  have hφ_hat_eq : ∀ u ∈ Ioo (0 : ℝ) 1,
      attainingTestFunction c D v (1 / 2) u = powerRatioTest (3 / 2) u := by
    intro u hu
    rw [attainingTestFunction_apply]
    have hsub_Ioo : uIcc (1 / 2 : ℝ) u ⊆ Ioo (0 : ℝ) 1 :=
      (convex_Ioo (0 : ℝ) 1).ordConnected.uIcc_subset ⟨by norm_num, by norm_num⟩ hu
    have hinv_split : ∀ q ∈ uIcc (1 / 2 : ℝ) u,
        (D q * v q)⁻¹ = (1 * q)⁻¹ + (1 * (1 - q))⁻¹ := fun q hq ↦ by
      have hq' := hsub_Ioo hq
      dsimp [D, v]; field_simp [hq'.1.ne', (sub_pos.mpr hq'.2).ne']; ring
    have hint_q : IntervalIntegrable (fun q : ℝ ↦ (1 * q)⁻¹) volume (1 / 2) u :=
      ((continuous_const.mul continuous_id).continuousOn.inv₀ fun q hq ↦
        mul_ne_zero one_ne_zero (hsub_Ioo hq).1.ne').intervalIntegrable
    have hint_1q : IntervalIntegrable (fun q : ℝ ↦ (1 * (1 - q))⁻¹) volume (1 / 2) u :=
      ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.inv₀ fun q hq ↦
        mul_ne_zero one_ne_zero (sub_pos.mpr (hsub_Ioo hq).2).ne').intervalIntegrable
    rw [intervalIntegral.integral_congr hinv_split, intervalIntegral.integral_add hint_q hint_1q,
      mul_add, Real.exp_add,
      exp_neg_mul_integral_leadingEdge_eq one_ne_zero (by norm_num) hu.1,
      exp_neg_mul_integral_backEdge_eq one_ne_zero (by norm_num) hu.2]
    rw [powerRatioTest_eq_mul_rpow (3 / 2) hu]
    dsimp [c]
    have h1 : u / (1 / 2 : ℝ) = 2 * u := by ring
    have h2 : (1 - u) / (1 - 1 / 2 : ℝ) = 2 * (1 - u) := by ring
    have hdiv1 : -(3 / 2 : ℝ) / 1 = -(3 / 2 : ℝ) := by norm_num
    have hdiv2 : (3 / 2 : ℝ) / 1 = 3 / 2 := by norm_num
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    rw [h1, h2, hdiv1, hdiv2, Real.mul_rpow two_pos.le hu0.le, Real.mul_rpow two_pos.le hu1.le]
    have h2cancel : (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (2 : ℝ) ^ (3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add two_pos]; norm_num
    linear_combination (u ^ (-(3 / 2 : ℝ)) * (1 - u) ^ (3 / 2 : ℝ)) * h2cancel
  have hϕ_hat_eq : ∀ u ∈ Ioo (0 : ℝ) 1,
      attainingTestNegDeriv c D v (1 / 2) u = powerRatioTestNegDeriv (3 / 2) u := fun u hu ↦ by
    rw [attainingTestNegDeriv_apply, hφ_hat_eq u hu, powerRatioTest_eq_mul_rpow (3 / 2) hu,
      powerRatioTestNegDeriv_apply, rpow_eq_sub_one_mul hu.1.ne' (-(3 / 2 : ℝ)),
      rpow_eq_sub_one_mul (sub_pos.mpr hu.2).ne' (3 / 2 : ℝ)]
    dsimp [c, D, v]
    field_simp [hu.1.ne', (sub_pos.mpr hu.2).ne']
  have hattain : scalarSpeedBoundQuotient D f
      (attainingTestFunction c D v (1 / 2))
      (attainingTestNegDeriv c D v (1 / 2)) = 1 / 2 * c ^ 2 := by
    have hβ_Ioo : (3 / 2 : ℝ) ∈ Ioo (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have hint_num : IntegrableOn
        (fun u ↦ D u * f u * attainingTestFunction c D v (1 / 2) u) (Ioo (0 : ℝ) 1) :=
      (integrableOn_mul_rpow_of_le_mul_one_sub hf_meas hf_bound
        (β := 3 / 2) ⟨by norm_num, by norm_num⟩).congr_fun
        (fun u hu ↦ by rw [hφ_hat_eq u hu, powerRatioTest_eq_mul_rpow (3 / 2) hu]; ring)
        measurableSet_Ioo
    have hint_den : IntegrableOn
        (fun u ↦ (attainingTestFunction c D v (1 / 2) u) ^ 2 /
          attainingTestNegDeriv c D v (1 / 2) u) (Ioo (0 : ℝ) 1) :=
      (integrableOn_sq_powerRatioTest_div hβ_Ioo).congr_fun
        (fun u hu ↦ by rw [hφ_hat_eq u hu, hϕ_hat_eq u hu]) measurableSet_Ioo
    have htend := tendsto_powerRatioTest_flux_sq_zero_of_flux_bound hp_bound hβ_Ioo
    exact scalarSpeedBoundQuotient_attainingTestFunction_eq_half_sq_speed hpp
      (by norm_num : (0 : ℝ) < c) (fun _ _ ↦ one_pos) hv_pos ⟨by norm_num, by norm_num⟩
      hint_num hint_den
      (htend.1.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one)
        fun u hu ↦ by dsimp only; rw [hφ_hat_eq u hu]))
      (htend.2.congr' (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one)
        fun u hu ↦ by dsimp only; rw [hφ_hat_eq u hu]))
  have hf_deriv0 : deriv f 0 = 1 / 2 := by
    refine HasDerivAt.deriv ?_
    have h1 : HasDerivAt (fun u : ℝ ↦ u * (1 - u)) (1 * (1 - 0) + 0 * (-1)) 0 :=
      (hasDerivAt_id 0).mul ((hasDerivAt_id 0).const_sub 1)
    have h2 : HasDerivAt (fun u : ℝ ↦ 1 / 2 + 2 * u) (2 * 1) 0 :=
      ((hasDerivAt_id 0).const_mul 2).const_add (1 / 2)
    exact (h1.mul h2).congr_deriv (by norm_num)
  have hcL_lt : linearMarginalSpeed (D 0) (deriv f 0) < c := by
    rw [hf_deriv0, linearMarginalSpeed_apply]; dsimp [D, c]
    have hsq : (2 * Real.sqrt (1 * (1 / 2))) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (1 * (1 / 2 : ℝ))]
  exact ⟨htw.isScalarRDSolution, htw, hpp, hsSup_eq, hattain, hcL_lt⟩

end AttainmentAndAsymptotics

end Papers.arxiv_2603_17601
