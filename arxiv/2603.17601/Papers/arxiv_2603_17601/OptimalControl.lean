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

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Optimal Control Formulation of Multispecies Reaction–Diffusion Wave Speed Selection

This module formalizes the optimal control theory for nonlinear travelling-wave speed selection in
multispecies reaction–diffusion systems from `arXiv:2603.17601v1`
(`main.tex`) under standard Lean axioms. A primary
motile population density `ρ₁ : ℝ → ℝ → ℝ` with nonlinear state-dependent diffusivity
`D : ℝ → E → ℝ` and reaction rate `f : ℝ → E → ℝ` interacts with non-diffusing secondary species
`ρ₂ : ℝ → ℝ → E` evolving in a real normed or Hilbert space `E` via `g : ℝ → E → E` (specializing
to `E = EuclideanSpace ℝ (Fin m)` for `(m + 1)`-species systems).

## Main declarations

- `IsMultispeciesRDSolution`, `IsMultispeciesTravellingWaveODE`,
  `IsMultispeciesTravellingWaveODE.isMultispeciesRDSolution`,
  `isMultispeciesRDSolution_travellingWave_iff`: spatial-temporal multispecies reaction–diffusion
  PDE on `x ∈ ℝ, t ≥ 0`, travelling-wave ODE system in `z = x - c * t`, and their forward and
  bidirectional equivalence.
- `IsMultispeciesPhasePlaneODE`, `range_eq_Ioo_of_strictAnti_tendsto`,
  `isMultispeciesTravellingWaveODE_comp_iff`: phase-plane reduction in the primary density
  coordinate `q = u₁(z) ∈ (0, 1)` along strictly decreasing wave fronts.
- `multispeciesVariationalFunctional`, `multispeciesVariationalFunctional_eq_zero_of_flux_ode`,
  `multispeciesVariationalFunctional_eq_zero`,
  `multispeciesVariationalFunctional_eq_zero_of_continuousOn`,
  `zero_le_multispeciesVariationalFunctional_of_max`: integration-by-parts vanishing identity
  `ℐ_c[v; u₂] = 0` and variational maximization lower-bound principle.
- `waveStateDynamics`, `waveRunningPayoff`, `waveHamiltonian`,
  `waveHamiltonian_eq_pontryaginHamiltonian`,
  `multispeciesVariationalFunctional_le_of_pontryagin_fixed_endpoint`: Pontryagin control
  Hamiltonian `ℋ` and fixed-endpoint Mangasarian–Pontryagin global maximization sufficiency without
  costate boundary transversality constraints.
- `hasDerivAt_waveHamiltonian_control`, `deriv_waveHamiltonian_control`,
  `waveHamiltonian_deriv_control_ne_linear_D`,
  `not_forall_deriv_waveHamiltonian_control_eq_linear_D`,
  `waveHamiltonian_deriv_control_eq_zero_iff_cubic`, `concaveOn_waveHamiltonian_control`,
  `waveHamiltonian_le_of_cubic_root`, `existsUnique_pos_cubic_root`: control derivative `∂_v ℋ`,
  disproof of the dropped exponent on `D` in the unnumbered intermediate display, equivalence with
  the cubic optimality equation, concavity on `(0, ∞)`, global optimality of positive cubic roots,
  and existence and uniqueness of the positive root `v* > 0`.
- `hasGradientAt_waveHamiltonian_state`, `neg_gradient_waveHamiltonian_state`,
  `waveHamiltonian_sub_le_of_concaveOn_state`: Hilbert-space costate ODE right-hand side
  `-∇_{u₂} ℋ` via `gradient` and `ContinuousLinearMap.adjoint`, together with the concave state
  supergradient bridge.
- `waveHamiltonian_euclidean_apply`, `inner_euclidean_fin_zero`,
  `waveHamiltonian_euclidean_fin_zero`, `multispeciesVariationalFunctional_euclidean_fin_zero`,
  `cubic_stationarity_euclidean_fin_zero_iff`, `existsUnique_pos_cubic_root_twoSpecies_example`:
  specialization to `EuclideanSpace ℝ (Fin m)` (`n = m + 1` species), reduction at `m = 0` to the
  scalar one-species variational integrand, and a concrete 2-species (`m = 1`) joint benchmark
  witness.

## Source correspondence

- `\label{sec:OC}` (lines 263–292, PDE and travelling-wave coordinates):
  `IsMultispeciesRDSolution`, `IsMultispeciesTravellingWaveODE`,
  `IsMultispeciesTravellingWaveODE.isMultispeciesRDSolution`,
  `isMultispeciesRDSolution_travellingWave_iff`.
- `\label{eq:v thing}`, `\label{eq: odes tw}` (lines 293–301, phase-plane ODEs):
  `IsMultispeciesPhasePlaneODE`, `range_eq_Ioo_of_strictAnti_tendsto`,
  `isMultispeciesTravellingWaveODE_comp_iff`.
- Variational functional identity and maximization bound (lines 303–330):
  `multispeciesVariationalFunctional`, `multispeciesVariationalFunctional_eq_zero_of_flux_ode`,
  `multispeciesVariationalFunctional_eq_zero`,
  `multispeciesVariationalFunctional_eq_zero_of_continuousOn`,
  `zero_le_multispeciesVariationalFunctional_of_max`.
- Pontryagin Hamiltonian, concavity, and costate evolution (lines 332–366):
  `waveHamiltonian`, `waveHamiltonian_eq_pontryaginHamiltonian`,
  `multispeciesVariationalFunctional_le_of_pontryagin_fixed_endpoint`,
  `hasDerivAt_waveHamiltonian_control`, `waveHamiltonian_deriv_control_eq_zero_iff_cubic`,
  `concaveOn_waveHamiltonian_control`, `waveHamiltonian_le_of_cubic_root`,
  `existsUnique_pos_cubic_root`, `neg_gradient_waveHamiltonian_state`,
  `waveHamiltonian_euclidean_fin_zero`.

## Formalization Notes

- **README.md#formalization-notes Item 1 (unnumbered display before `\label{eq:v3}`, line 348 of
  `arXiv:2603.17601v1`)**: Line 348 of `main.tex` writes the first
  term of `∂ℋ / ∂v` as `-ϕ(u₁) D(u) v(u₁)` instead of `-ϕ(u₁) D(u)² v(u₁)` (omitting the square on
  `D(u)`, whereas `\label{eq:v3}` on line 352 immediately restores `-ϕ(u₁) D(u)² v(u₁)³`).
  Disproved whenever `c ≠ 0`, `v ≠ 0`, `ϕ(u₁) ≠ 0`, `D(u₁, u₂) ≠ 0`, and `D(u₁, u₂) ≠ 1` in
  `waveHamiltonian_deriv_control_ne_linear_D` and refuted universally on positive data in
  `not_forall_deriv_waveHamiltonian_control_eq_linear_D`; the sharp repaired derivative is proved in
  `hasDerivAt_waveHamiltonian_control` and `deriv_waveHamiltonian_control`.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2603_17601

/-! ### 1. Spatial-temporal multispecies PDE and travelling-wave reduction -/

section SpatialTemporalPDE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Classical solution predicate on `x ∈ ℝ, t ≥ 0` for the coupled reaction–diffusion system
`∂_t ρ₁ = ∂_x (D(ρ₁, ρ₂) ∂_x ρ₁) + f(ρ₁, ρ₂)` and `∂_t ρ₂ = g(ρ₁, ρ₂)`, including explicit
differentiability guards on every spatial and temporal derivative. -/
def IsMultispeciesRDSolution (D f : ℝ → E → ℝ) (g : ℝ → E → E)
    (ρ₁ : ℝ → ℝ → ℝ) (ρ₂ : ℝ → ℝ → E) : Prop :=
  ∀ x t : ℝ, 0 ≤ t →
    DifferentiableAt ℝ (fun s ↦ ρ₁ x s) t ∧
    DifferentiableAt ℝ (fun y ↦ ρ₁ y t) x ∧
    DifferentiableAt ℝ (fun y ↦ D (ρ₁ y t) (ρ₂ y t) * deriv (fun y' ↦ ρ₁ y' t) y) x ∧
    DifferentiableAt ℝ (fun s ↦ ρ₂ x s) t ∧
    deriv (fun s ↦ ρ₁ x s) t =
      deriv (fun y ↦ D (ρ₁ y t) (ρ₂ y t) * deriv (fun y' ↦ ρ₁ y' t) y) x +
        f (ρ₁ x t) (ρ₂ x t) ∧
    deriv (fun s ↦ ρ₂ x s) t = g (ρ₁ x t) (ρ₂ x t)

/-- Definitional unfolding of `IsMultispeciesRDSolution`. -/
theorem isMultispeciesRDSolution_def (D f : ℝ → E → ℝ) (g : ℝ → E → E)
    (ρ₁ : ℝ → ℝ → ℝ) (ρ₂ : ℝ → ℝ → E) :
    IsMultispeciesRDSolution D f g ρ₁ ρ₂ =
      ∀ x t : ℝ, 0 ≤ t →
        DifferentiableAt ℝ (fun s ↦ ρ₁ x s) t ∧
        DifferentiableAt ℝ (fun y ↦ ρ₁ y t) x ∧
        DifferentiableAt ℝ (fun y ↦ D (ρ₁ y t) (ρ₂ y t) * deriv (fun y' ↦ ρ₁ y' t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ ρ₂ x s) t ∧
        deriv (fun s ↦ ρ₁ x s) t =
          deriv (fun y ↦ D (ρ₁ y t) (ρ₂ y t) * deriv (fun y' ↦ ρ₁ y' t) y) x +
            f (ρ₁ x t) (ρ₂ x t) ∧
        deriv (fun s ↦ ρ₂ x s) t = g (ρ₁ x t) (ρ₂ x t) :=
  rfl

@[simp, grind =]
theorem isMultispeciesRDSolution_iff {D f : ℝ → E → ℝ} {g : ℝ → E → E}
    {ρ₁ : ℝ → ℝ → ℝ} {ρ₂ : ℝ → ℝ → E} :
    IsMultispeciesRDSolution D f g ρ₁ ρ₂ ↔
      ∀ x t : ℝ, 0 ≤ t →
        DifferentiableAt ℝ (fun s ↦ ρ₁ x s) t ∧
        DifferentiableAt ℝ (fun y ↦ ρ₁ y t) x ∧
        DifferentiableAt ℝ (fun y ↦ D (ρ₁ y t) (ρ₂ y t) * deriv (fun y' ↦ ρ₁ y' t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ ρ₂ x s) t ∧
        deriv (fun s ↦ ρ₁ x s) t =
          deriv (fun y ↦ D (ρ₁ y t) (ρ₂ y t) * deriv (fun y' ↦ ρ₁ y' t) y) x +
            f (ρ₁ x t) (ρ₂ x t) ∧
        deriv (fun s ↦ ρ₂ x s) t = g (ρ₁ x t) (ρ₂ x t) :=
  Iff.rfl

/-- Travelling-wave ODE system in the moving-frame coordinate `z = x - c * t` with slope variable
`v = -du₁/dz`: `u₁' = -v`, `(D(u₁, u₂) v)' = -c * v + f(u₁, u₂)`, and `c • u₂' = -g(u₁, u₂)`. -/
def IsMultispeciesTravellingWaveODE (c : ℝ) (D f : ℝ → E → ℝ) (g : ℝ → E → E)
    (u₁ v : ℝ → ℝ) (u₂ : ℝ → E) : Prop :=
  ∀ z : ℝ,
    HasDerivAt u₁ (-v z) z ∧
    HasDerivAt (fun ξ ↦ D (u₁ ξ) (u₂ ξ) * v ξ) (-c * v z + f (u₁ z) (u₂ z)) z ∧
    DifferentiableAt ℝ u₂ z ∧
    c • deriv u₂ z = -g (u₁ z) (u₂ z)

/-- Definitional unfolding of `IsMultispeciesTravellingWaveODE`. -/
theorem isMultispeciesTravellingWaveODE_def (c : ℝ) (D f : ℝ → E → ℝ) (g : ℝ → E → E)
    (u₁ v : ℝ → ℝ) (u₂ : ℝ → E) :
    IsMultispeciesTravellingWaveODE c D f g u₁ v u₂ =
      ∀ z : ℝ,
        HasDerivAt u₁ (-v z) z ∧
        HasDerivAt (fun ξ ↦ D (u₁ ξ) (u₂ ξ) * v ξ) (-c * v z + f (u₁ z) (u₂ z)) z ∧
        DifferentiableAt ℝ u₂ z ∧
        c • deriv u₂ z = -g (u₁ z) (u₂ z) :=
  rfl

@[simp, grind =]
theorem isMultispeciesTravellingWaveODE_iff {c : ℝ} {D f : ℝ → E → ℝ} {g : ℝ → E → E}
    {u₁ v : ℝ → ℝ} {u₂ : ℝ → E} :
    IsMultispeciesTravellingWaveODE c D f g u₁ v u₂ ↔
      ∀ z : ℝ,
        HasDerivAt u₁ (-v z) z ∧
        HasDerivAt (fun ξ ↦ D (u₁ ξ) (u₂ ξ) * v ξ) (-c * v z + f (u₁ z) (u₂ z)) z ∧
        DifferentiableAt ℝ u₂ z ∧
        c • deriv u₂ z = -g (u₁ z) (u₂ z) :=
  Iff.rfl

/-- Every solution `(u₁, v, u₂)` of `IsMultispeciesTravellingWaveODE` at any speed `c : ℝ`
generates a classical travelling-wave solution `ρᵢ(x, t) = uᵢ(x - c * t)` of
`IsMultispeciesRDSolution`. -/
theorem IsMultispeciesTravellingWaveODE.isMultispeciesRDSolution
    {c : ℝ} {D f : ℝ → E → ℝ} {g : ℝ → E → E} {u₁ v : ℝ → ℝ} {u₂ : ℝ → E}
    (htw : IsMultispeciesTravellingWaveODE c D f g u₁ v u₂) :
    IsMultispeciesRDSolution D f g (fun x t ↦ u₁ (x - c * t)) (fun x t ↦ u₂ (x - c * t)) := by
  rintro x t -
  have h_time_arg : HasDerivAt (fun s ↦ x - c * s) (-c) t := by
    refine (((hasDerivAt_id t).const_mul c).const_sub x).congr_deriv ?_
    ring
  have h_space_arg : ∀ y : ℝ, HasDerivAt (fun y' ↦ y' - c * t) 1 y :=
    fun y ↦ (hasDerivAt_id y).sub_const (c * t)
  obtain ⟨hu₁_z, hflux_z, hu₂_diff_z, hu₂_ode_z⟩ := htw (x - c * t)
  have hu₁_t : HasDerivAt (fun s ↦ u₁ (x - c * s)) (c * v (x - c * t)) t := by
    refine ((hu₁_z.comp t h_time_arg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  have hu₁_x_all : ∀ y : ℝ, HasDerivAt (fun y' ↦ u₁ (y' - c * t)) (-v (y - c * t)) y := fun y ↦ by
    refine (((htw (y - c * t)).1.comp y (h_space_arg y)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  have hflux_x : HasDerivAt (fun y ↦ D (u₁ (y - c * t)) (u₂ (y - c * t)) *
      deriv (fun y' ↦ u₁ (y' - c * t)) y)
      (c * v (x - c * t) - f (u₁ (x - c * t)) (u₂ (x - c * t))) x := by
    have hcomp := (hflux_z.comp x (h_space_arg x)).neg
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · dsimp
      rw [(hu₁_x_all y).deriv, mul_neg]
    · ring
  have hu₂_t : HasDerivAt (fun s ↦ u₂ (x - c * s)) (g (u₁ (x - c * t)) (u₂ (x - c * t))) t := by
    have hcomp := (hu₂_diff_z.hasDerivAt.scomp t h_time_arg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    rwa [neg_smul, hu₂_ode_z, neg_neg] at hcomp
  refine ⟨hu₁_t.differentiableAt, (hu₁_x_all x).differentiableAt, hflux_x.differentiableAt,
    hu₂_t.differentiableAt, ?_, hu₂_t.deriv⟩
  rw [hu₁_t.deriv, hflux_x.deriv]
  ring

/-- For nonzero wave speed `c ≠ 0`, the travelling-wave ansatz `ρᵢ(x, t) = uᵢ(x - c * t)` solves
`IsMultispeciesRDSolution` if and only if `(u₁, -deriv u₁, u₂)` solves
`IsMultispeciesTravellingWaveODE`. -/
theorem isMultispeciesRDSolution_travellingWave_iff
    {c : ℝ} {D f : ℝ → E → ℝ} {g : ℝ → E → E} {u₁ : ℝ → ℝ} {u₂ : ℝ → E} (hc : c ≠ 0) :
    IsMultispeciesRDSolution D f g (fun x t ↦ u₁ (x - c * t)) (fun x t ↦ u₂ (x - c * t)) ↔
      IsMultispeciesTravellingWaveODE c D f g u₁ (fun z ↦ -deriv u₁ z) u₂ := by
  refine ⟨fun hpde z ↦ ?_, fun htw ↦ htw.isMultispeciesRDSolution⟩
  obtain ⟨_, hu₁_diff_0, hflux_diff_0, hu₂_diff_0, hpde_1, hpde_2⟩ := hpde z 0 le_rfl
  have hz0 : z - c * 0 = z := by ring
  have hu₁_eq : (fun y ↦ u₁ (y - c * 0)) = u₁ := by ext y; simp
  rw [hu₁_eq] at hu₁_diff_0
  have hflux_0_eq : (fun y ↦ D (u₁ (y - c * 0)) (u₂ (y - c * 0)) *
      deriv (fun y' ↦ u₁ (y' - c * 0)) y) = fun y ↦ -(D (u₁ y) (u₂ y) * (-deriv u₁ y)) := by
    ext y; simp
  rw [hflux_0_eq] at hflux_diff_0 hpde_1
  have h_time_0 : HasDerivAt (fun s ↦ z - c * s) (-c) 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).const_mul c).const_sub z).congr_deriv ?_
    ring
  have hu₁_z0 : HasDerivAt u₁ (deriv u₁ z) (z - c * 0) := by
    rw [hz0]; exact hu₁_diff_0.hasDerivAt
  have hu₁_t0 : HasDerivAt (fun s ↦ u₁ (z - c * s)) (deriv u₁ z * (-c)) 0 :=
    (hu₁_z0.comp 0 h_time_0).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hflux_deriv : HasDerivAt (fun ξ ↦ D (u₁ ξ) (u₂ ξ) * -deriv u₁ ξ)
      (-c * -deriv u₁ z + f (u₁ z) (u₂ z)) z := by
    have hd : DifferentiableAt ℝ (fun ξ ↦ D (u₁ ξ) (u₂ ξ) * -deriv u₁ ξ) z := by
      simpa using hflux_diff_0.neg
    refine hd.hasDerivAt.congr_deriv ?_
    rw [hu₁_t0.deriv, deriv.fun_neg] at hpde_1
    simp only [mul_zero, sub_zero] at hpde_1
    linarith
  have hu₂_diff_z : DifferentiableAt ℝ u₂ z := by
    have h_inv_diff : DifferentiableAt ℝ (fun ξ ↦ (z - ξ) / c) z :=
      ((differentiableAt_const z).sub differentiableAt_id).div_const c
    have hcomp : DifferentiableAt ℝ ((fun s ↦ u₂ (z - c * s)) ∘ fun ξ ↦ (z - ξ) / c) z := by
      refine DifferentiableAt.comp z ?_ h_inv_diff
      simpa using hu₂_diff_0
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_)
    dsimp; congr 1; field_simp [hc]; ring
  have hu₂_z0 : HasDerivAt u₂ (deriv u₂ z) (z - c * 0) := by
    rw [hz0]; exact hu₂_diff_z.hasDerivAt
  have hu₂_t0 : HasDerivAt (fun s ↦ u₂ (z - c * s)) ((-c) • deriv u₂ z) 0 :=
    (hu₂_z0.scomp 0 h_time_0).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine ⟨?_, hflux_deriv, hu₂_diff_z, ?_⟩
  · simpa only [neg_neg] using hu₁_diff_0.hasDerivAt
  · dsimp only at hpde_2
    rw [hu₂_t0.deriv, hz0, neg_smul] at hpde_2
    rw [← hpde_2, neg_neg]

end SpatialTemporalPDE

/-! ### 2. Phase-plane coordinate reduction along strictly decreasing fronts -/

section PhasePlaneReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Phase-plane ODE system on `q ∈ (0, 1)` obtained by rewriting the travelling-wave equations in
terms of the primary species density `q = u₁(z)` via `d/dz = -v(q) d/dq`. -/
def IsMultispeciesPhasePlaneODE (c : ℝ) (D f : ℝ → E → ℝ) (g : ℝ → E → E)
    (v : ℝ → ℝ) (u₂ : ℝ → E) : Prop :=
  ∀ q ∈ Ioo (0 : ℝ) 1,
    DifferentiableAt ℝ (fun r ↦ D r (u₂ r) * v r) q ∧
    v q * deriv (fun r ↦ D r (u₂ r) * v r) q = c * v q - f q (u₂ q) ∧
    DifferentiableAt ℝ u₂ q ∧
    (c * v q) • deriv u₂ q = g q (u₂ q)

/-- Definitional unfolding of `IsMultispeciesPhasePlaneODE`. -/
theorem isMultispeciesPhasePlaneODE_def (c : ℝ) (D f : ℝ → E → ℝ) (g : ℝ → E → E)
    (v : ℝ → ℝ) (u₂ : ℝ → E) :
    IsMultispeciesPhasePlaneODE c D f g v u₂ =
      ∀ q ∈ Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (fun r ↦ D r (u₂ r) * v r) q ∧
        v q * deriv (fun r ↦ D r (u₂ r) * v r) q = c * v q - f q (u₂ q) ∧
        DifferentiableAt ℝ u₂ q ∧
        (c * v q) • deriv u₂ q = g q (u₂ q) :=
  rfl

@[simp, grind =]
theorem isMultispeciesPhasePlaneODE_iff {c : ℝ} {D f : ℝ → E → ℝ} {g : ℝ → E → E}
    {v : ℝ → ℝ} {u₂ : ℝ → E} :
    IsMultispeciesPhasePlaneODE c D f g v u₂ ↔
      ∀ q ∈ Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (fun r ↦ D r (u₂ r) * v r) q ∧
        v q * deriv (fun r ↦ D r (u₂ r) * v r) q = c * v q - f q (u₂ q) ∧
        DifferentiableAt ℝ u₂ q ∧
        (c * v q) • deriv u₂ q = g q (u₂ q) :=
  Iff.rfl

/-- A continuous strictly decreasing wave profile `u₁ : ℝ → ℝ` tending to `1` at `-∞` and to `0`
at `+∞` has exact open-interval range `(0, 1)`. -/
theorem range_eq_Ioo_of_strictAnti_tendsto {u₁ : ℝ → ℝ}
    (hcont : Continuous u₁) (hanti : StrictAnti u₁)
    (hbot : Tendsto u₁ atBot (𝓝 1)) (htop : Tendsto u₁ atTop (𝓝 0)) :
    Set.range u₁ = Ioo (0 : ℝ) 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    have hlt_top : u₁ (z + 1) < u₁ z := hanti (by linarith)
    have hge_zero : 0 ≤ u₁ (z + 1) :=
      le_of_tendsto htop ((eventually_ge_atTop (z + 1)).mono fun w hw ↦ hanti.antitone hw)
    have hgt_bot : u₁ z < u₁ (z - 1) := hanti (by linarith)
    have hle_one : u₁ (z - 1) ≤ 1 :=
      ge_of_tendsto hbot ((eventually_le_atBot (z - 1)).mono fun w hw ↦ hanti.antitone hw)
    exact ⟨lt_of_le_of_lt hge_zero hlt_top, lt_of_lt_of_le hgt_bot hle_one⟩
  · intro q hq
    obtain ⟨a, ha⟩ := (hbot.eventually (Ioi_mem_nhds hq.2)).exists
    obtain ⟨b, hb_lt, hab⟩ :=
      ((htop.eventually (Iio_mem_nhds hq.1)).and (eventually_ge_atTop a)).exists
    obtain ⟨z, _, rfl⟩ := intermediate_value_Icc' hab hcont.continuousOn ⟨hb_lt.le, ha.le⟩
    exact mem_range_self z

/-- Along a front `u₁ : ℝ → ℝ` with range `(0, 1)` satisfying `u₁'(z) = -v(u₁(z))` and `v > 0` on
`(0, 1)`, the travelling-wave ODE system for `(u₁, v ∘ u₁, u₂ ∘ u₁)` is equivalent to the
phase-plane ODE system `IsMultispeciesPhasePlaneODE` for `(v, u₂)` on `(0, 1)`. -/
theorem isMultispeciesTravellingWaveODE_comp_iff
    {c : ℝ} {D f : ℝ → E → ℝ} {g : ℝ → E → E} {u₁ v : ℝ → ℝ} {u₂ : ℝ → E}
    (hu₁_deriv : ∀ z : ℝ, HasDerivAt u₁ (-v (u₁ z)) z)
    (hu₁_range : Set.range u₁ = Ioo (0 : ℝ) 1)
    (hv_pos : ∀ q ∈ Ioo (0 : ℝ) 1, 0 < v q) :
    IsMultispeciesTravellingWaveODE c D f g u₁ (fun z ↦ v (u₁ z)) (fun z ↦ u₂ (u₁ z)) ↔
      IsMultispeciesPhasePlaneODE c D f g v u₂ := by
  refine ⟨fun htw q hq ↦ ?_, fun hpp z ↦ ?_⟩
  · classical
    have hanti : StrictAnti u₁ := strictAnti_of_deriv_neg fun z ↦ by
      have hz_mem : u₁ z ∈ Ioo (0 : ℝ) 1 := hu₁_range ▸ mem_range_self z
      rw [(hu₁_deriv z).deriv]
      linarith [hv_pos (u₁ z) hz_mem]
    let inv := Function.invFun u₁
    have hright : ∀ y ∈ Ioo (0 : ℝ) 1, u₁ (inv y) = y := fun y hy ↦ by
      have hex : ∃ a, u₁ a = y := by rwa [← Set.mem_range, hu₁_range]
      exact Function.invFun_eq hex
    have hcont_inv : ContinuousAt inv q := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hlt₁ : u₁ (inv q + ε / 2) < q :=
        calc u₁ (inv q + ε / 2) < u₁ (inv q) := hanti (by linarith)
          _ = q := hright q hq
      have hlt₂ : q < u₁ (inv q - ε / 2) :=
        calc q = u₁ (inv q) := (hright q hq).symm
          _ < u₁ (inv q - ε / 2) := hanti (by linarith)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem (Ioo_mem_nhds hlt₁ hlt₂) (Ioo_mem_nhds hq.1 hq.2))
      refine ⟨δ, hδ_pos, fun {y} hy_dist ↦ ?_⟩
      obtain ⟨⟨hy_lo, hy_hi⟩, hy_Ioo⟩ := hδ_sub hy_dist
      rw [← hright y hy_Ioo] at hy_lo hy_hi
      have hz₁ : inv y < inv q + ε / 2 := hanti.lt_iff_gt.mp hy_lo
      have hz₂ : inv q - ε / 2 < inv y := hanti.lt_iff_gt.mp hy_hi
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hvq_ne : -v q ≠ 0 := ne_of_lt (neg_lt_zero.mpr (hv_pos q hq))
    have hfg_ev : ∀ᶠ y in 𝓝 q, u₁ (inv y) = y :=
      Filter.mem_of_superset (Ioo_mem_nhds hq.1 hq.2) hright
    have hderiv_at_invq : HasDerivAt u₁ (-v q) (inv q) := by
      simpa only [hright q hq] using hu₁_deriv (inv q)
    have hinv_deriv : HasDerivAt inv (-v q)⁻¹ q :=
      hderiv_at_invq.of_local_left_inverse hcont_inv hvq_ne hfg_ev
    obtain ⟨_, hflux_tw, hu₂_tw, hu₂_ode⟩ := htw (inv q)
    dsimp only at hflux_tw hu₂_ode
    rw [hright q hq] at hflux_tw hu₂_ode
    have hflux_pp : HasDerivAt (fun r ↦ D r (u₂ r) * v r)
        ((-c * v q + f q (u₂ q)) * (-v q)⁻¹) q :=
      (hflux_tw.comp q hinv_deriv).congr_of_eventuallyEq
        (hfg_ev.mono fun y hy ↦ by dsimp; rw [hy])
    have hu₂_pp : HasDerivAt u₂ ((-v q)⁻¹ • deriv (fun z ↦ u₂ (u₁ z)) (inv q)) q :=
      (hu₂_tw.hasDerivAt.scomp q hinv_deriv).congr_of_eventuallyEq
        (hfg_ev.mono fun y hy ↦ by dsimp; rw [hy])
    have hvq_pos_ne : v q ≠ 0 := (hv_pos q hq).ne'
    refine ⟨hflux_pp.differentiableAt, ?_, hu₂_pp.differentiableAt, ?_⟩
    · rw [hflux_pp.deriv]
      field_simp [hvq_pos_ne]
      ring
    · rw [hu₂_pp.deriv, smul_smul]
      have hmul : c * v q * (-v q)⁻¹ = -c := by field_simp [hvq_pos_ne]
      rw [hmul, neg_smul, hu₂_ode, neg_neg]
  · have hqz : u₁ z ∈ Ioo (0 : ℝ) 1 := hu₁_range ▸ mem_range_self z
    obtain ⟨hflux_diff, hflux_eq, hu₂_diff, hu₂_eq⟩ := hpp (u₁ z) hqz
    have hflux_comp : HasDerivAt (fun ξ ↦ D (u₁ ξ) (u₂ (u₁ ξ)) * v (u₁ ξ))
        (-c * v (u₁ z) + f (u₁ z) (u₂ (u₁ z))) z := by
      refine ((hflux_diff.hasDerivAt.comp z (hu₁_deriv z)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      linarith
    have hu₂_comp : HasDerivAt (fun ξ ↦ u₂ (u₁ ξ))
        ((-v (u₁ z)) • deriv u₂ (u₁ z)) z :=
      (hu₂_diff.hasDerivAt.scomp z (hu₁_deriv z)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    refine ⟨hu₁_deriv z, hflux_comp, hu₂_comp.differentiableAt, ?_⟩
    rw [hu₂_comp.deriv, smul_smul, mul_neg, neg_smul, hu₂_eq]

end PhasePlaneReduction

/-! ### 3. Variational functional identity and maximization lower bound -/

section VariationalFunctional

/-- The multispecies phase-plane variational functional
`ℐ_c[v; u₂] = ∫ q in (0, 1), (-1/2 * ϕ q * D(q, u₂ q)² * v(q)² + c * v q * D(q, u₂ q) * φ q -
D(q, u₂ q) * f(q, u₂ q) * φ q)`. -/
noncomputable def multispeciesVariationalFunctional {E : Type*} (c : ℝ)
    (D f : ℝ → E → ℝ) (φ ϕ : ℝ → ℝ) (v : ℝ → ℝ) (u₂ : ℝ → E) : ℝ :=
  ∫ q in Ioo (0 : ℝ) 1,
    (-1 / 2 * ϕ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2 +
      c * v q * D q (u₂ q) * φ q -
      D q (u₂ q) * f q (u₂ q) * φ q)

/-- Definitional unfolding of `multispeciesVariationalFunctional`. -/
theorem multispeciesVariationalFunctional_def {E : Type*} (c : ℝ)
    (D f : ℝ → E → ℝ) (φ ϕ : ℝ → ℝ) (v : ℝ → ℝ) (u₂ : ℝ → E) :
    multispeciesVariationalFunctional c D f φ ϕ v u₂ =
      ∫ q in Ioo (0 : ℝ) 1,
        (-1 / 2 * ϕ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2 +
          c * v q * D q (u₂ q) * φ q -
          D q (u₂ q) * f q (u₂ q) * φ q) :=
  rfl

@[simp, grind =]
theorem multispeciesVariationalFunctional_apply {E : Type*} (c : ℝ)
    (D f : ℝ → E → ℝ) (φ ϕ : ℝ → ℝ) (v : ℝ → ℝ) (u₂ : ℝ → E) :
    multispeciesVariationalFunctional c D f φ ϕ v u₂ =
      ∫ q in Ioo (0 : ℝ) 1,
        (-1 / 2 * ϕ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2 +
          c * v q * D q (u₂ q) * φ q -
          D q (u₂ q) * f q (u₂ q) * φ q) :=
  rfl

/-- Integration-by-parts vanishing identity `ℐ_c[v; u₂] = 0` assuming only the primary scalar
phase-plane flux equation `v(q) (D(q, u₂ q) v(q))' = c v(q) - f(q, u₂ q)` on `(0, 1)`, test
function derivative `φ' = -ϕ` on `(0, 1)`, integrability of the integrand, and vanishing boundary
limits of `1/2 * φ(q) * D(q, u₂ q)² * v(q)²` at `0⁺` and `1⁻`. -/
theorem multispeciesVariationalFunctional_eq_zero_of_flux_ode {E : Type*}
    {c : ℝ} {D f : ℝ → E → ℝ} {φ ϕ v : ℝ → ℝ} {u₂ : ℝ → E}
    (hflux : ∀ q ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun r ↦ D r (u₂ r) * v r) q ∧
      v q * deriv (fun r ↦ D r (u₂ r) * v r) q = c * v q - f q (u₂ q))
    (hφ : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (-ϕ q) q)
    (hint : IntegrableOn (fun q ↦
      -1 / 2 * ϕ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2 +
        c * v q * D q (u₂ q) * φ q -
        D q (u₂ q) * f q (u₂ q) * φ q) (Ioo (0 : ℝ) 1))
    (h0 : Tendsto (fun q ↦ 1 / 2 * φ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2) (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto (fun q ↦ 1 / 2 * φ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2) (𝓝[<] 1) (𝓝 0)) :
    multispeciesVariationalFunctional c D f φ ϕ v u₂ = 0 := by
  rw [multispeciesVariationalFunctional_apply, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hint_iv : IntervalIntegrable (fun q ↦
      -1 / 2 * ϕ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2 +
        c * v q * D q (u₂ q) * φ q -
        D q (u₂ q) * f q (u₂ q) * φ q) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint
  have hderiv : ∀ q ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun r ↦ 1 / 2 * φ r * (D r (u₂ r)) ^ 2 * (v r) ^ 2)
        (-1 / 2 * ϕ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2 +
          c * v q * D q (u₂ q) * φ q -
          D q (u₂ q) * f q (u₂ q) * φ q) q := by
    intro q hq
    obtain ⟨hψ_diff, hψ_ode⟩ := hflux q hq
    have hsq : HasDerivAt (fun r ↦ (D r (u₂ r) * v r) * (D r (u₂ r) * v r))
        (2 * (D q (u₂ q) * v q) * deriv (fun r ↦ D r (u₂ r) * v r) q) q := by
      refine ((hψ_diff.hasDerivAt.mul hψ_diff.hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ring
    have hprod : HasDerivAt (fun r ↦ 1 / 2 * φ r * (D r (u₂ r)) ^ 2 * (v r) ^ 2)
        (1 / 2 * (-ϕ q * ((D q (u₂ q) * v q) * (D q (u₂ q) * v q)) +
          φ q * (2 * (D q (u₂ q) * v q) * deriv (fun r ↦ D r (u₂ r) * v r) q))) q :=
      (((hφ q hq).mul hsq).const_mul (1 / 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by simp only [Pi.mul_apply]; ring)
    refine hprod.congr_deriv ?_
    calc 1 / 2 * (-ϕ q * ((D q (u₂ q) * v q) * (D q (u₂ q) * v q)) +
          φ q * (2 * (D q (u₂ q) * v q) * deriv (fun r ↦ D r (u₂ r) * v r) q))
        = -1 / 2 * ϕ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2 +
            φ q * D q (u₂ q) * (v q * deriv (fun r ↦ D r (u₂ r) * v r) q) := by ring
      _ = -1 / 2 * ϕ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2 +
            c * v q * D q (u₂ q) * φ q -
            D q (u₂ q) * f q (u₂ q) * φ q := by rw [hψ_ode]; ring
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    hint_iv h0 h1

/-- Integration-by-parts vanishing identity `ℐ_c[v; u₂] = 0` for any solution `(v, u₂)` of
`IsMultispeciesPhasePlaneODE` when `φ' = -ϕ` on `(0, 1)` and the boundary product
`1/2 * φ(q) * D(q, u₂ q)² * v(q)²` tends to `0` as `q → 0⁺` and `q → 1⁻`. -/
theorem multispeciesVariationalFunctional_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} {D f : ℝ → E → ℝ} {g : ℝ → E → E} {φ ϕ v : ℝ → ℝ} {u₂ : ℝ → E}
    (hode : IsMultispeciesPhasePlaneODE c D f g v u₂)
    (hφ : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (-ϕ q) q)
    (hint : IntegrableOn (fun q ↦
      -1 / 2 * ϕ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2 +
        c * v q * D q (u₂ q) * φ q -
        D q (u₂ q) * f q (u₂ q) * φ q) (Ioo (0 : ℝ) 1))
    (h0 : Tendsto (fun q ↦ 1 / 2 * φ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2) (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto (fun q ↦ 1 / 2 * φ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2) (𝓝[<] 1) (𝓝 0)) :
    multispeciesVariationalFunctional c D f φ ϕ v u₂ = 0 :=
  multispeciesVariationalFunctional_eq_zero_of_flux_ode
    (fun q hq ↦ ⟨(hode q hq).1, (hode q hq).2.1⟩) hφ hint h0 h1

/-- Continuous-boundary specialization of `multispeciesVariationalFunctional_eq_zero`: if `φ` and
`q ↦ D q (u₂ q) * v q` are continuous on `[0, 1]` with `D 0 (u₂ 0) * v 0 = 0` and `φ 1 = 0`, then
`ℐ_c[v; u₂] = 0`. -/
theorem multispeciesVariationalFunctional_eq_zero_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} {D f : ℝ → E → ℝ} {g : ℝ → E → E} {φ ϕ v : ℝ → ℝ} {u₂ : ℝ → E}
    (hode : IsMultispeciesPhasePlaneODE c D f g v u₂)
    (hφ_deriv : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (-ϕ q) q)
    (hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1))
    (hφ_one : φ 1 = 0)
    (hflux_cont : ContinuousOn (fun q ↦ D q (u₂ q) * v q) (Icc (0 : ℝ) 1))
    (hflux_zero : D 0 (u₂ 0) * v 0 = 0)
    (hint : IntegrableOn (fun q ↦
      -1 / 2 * ϕ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2 +
        c * v q * D q (u₂ q) * φ q -
        D q (u₂ q) * f q (u₂ q) * φ q) (Ioo (0 : ℝ) 1)) :
    multispeciesVariationalFunctional c D f φ ϕ v u₂ = 0 := by
  have hF_cont : ContinuousOn (fun q ↦ 1 / 2 * φ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2)
      (Icc (0 : ℝ) 1) := by
    have h_eq : (fun q ↦ 1 / 2 * φ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2) =
        fun q ↦ (1 / 2 * φ q) * (D q (u₂ q) * v q) ^ 2 := by ext q; ring
    rw [h_eq]
    exact (continuousOn_const.mul hφ_cont).mul (hflux_cont.pow 2)
  have h0 : Tendsto (fun q ↦ 1 / 2 * φ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have htend : Tendsto (fun q ↦ 1 / 2 * φ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2) (𝓝[>] 0)
        (𝓝 (1 / 2 * φ 0 * (D 0 (u₂ 0)) ^ 2 * (v 0) ^ 2)) :=
      (hF_cont 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT zero_lt_one)
    have hval : 1 / 2 * φ 0 * (D 0 (u₂ 0)) ^ 2 * (v 0) ^ 2 = 0 := by
      calc 1 / 2 * φ 0 * (D 0 (u₂ 0)) ^ 2 * (v 0) ^ 2
          = 1 / 2 * φ 0 * (D 0 (u₂ 0) * v 0) ^ 2 := by ring
        _ = 0 := by rw [hflux_zero]; ring
    rwa [hval] at htend
  have h1 : Tendsto (fun q ↦ 1 / 2 * φ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have htend : Tendsto (fun q ↦ 1 / 2 * φ q * (D q (u₂ q)) ^ 2 * (v q) ^ 2) (𝓝[<] 1)
        (𝓝 (1 / 2 * φ 1 * (D 1 (u₂ 1)) ^ 2 * (v 1) ^ 2)) :=
      (hF_cont 1 (right_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLT zero_lt_one)
    have hval : 1 / 2 * φ 1 * (D 1 (u₂ 1)) ^ 2 * (v 1) ^ 2 = 0 := by rw [hφ_one]; ring
    rwa [hval] at htend
  exact multispeciesVariationalFunctional_eq_zero hode hφ_deriv hint h0 h1

/-- Variational maximization lower-bound principle `0 = ℐ_c[v; u₂] ≤ ℐ_c[v*; u₂*]`: if a
travelling-wave pair `(v, u₂)` belongs to an admissible class `S` with `ℐ_c[v; u₂] = 0` and
`(v_star, u₂_star)` maximizes `ℐ_c` over `S`, then `0 ≤ ℐ_c[v_star; u₂_star]`. -/
theorem zero_le_multispeciesVariationalFunctional_of_max {E : Type*}
    {c : ℝ} {D f : ℝ → E → ℝ} {φ ϕ v v_star : ℝ → ℝ} {u₂ u₂_star : ℝ → E}
    {S : Set ((ℝ → ℝ) × (ℝ → E))}
    (hzero : multispeciesVariationalFunctional c D f φ ϕ v u₂ = 0)
    (hmem : (v, u₂) ∈ S)
    (hmax : ∀ p ∈ S, multispeciesVariationalFunctional c D f φ ϕ p.1 p.2 ≤
      multispeciesVariationalFunctional c D f φ ϕ v_star u₂_star) :
    0 ≤ multispeciesVariationalFunctional c D f φ ϕ v_star u₂_star :=
  hzero ▸ hmax (v, u₂) hmem

end VariationalFunctional

/-! ### 4. Pontryagin Hamiltonian, cubic optimality equation, concavity, and costate ODE -/

section WaveControlDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Controlled state vector field `(c * v)⁻¹ • g(u₁, u₂)` for the secondary species ODE
`du₂/du₁ = g(u₁, u₂) / (c * v)`. -/
noncomputable def waveStateDynamics (c : ℝ) (g : ℝ → E → E) (u₁ : ℝ) (u₂ : E) (v : ℝ) : E :=
  (c * v)⁻¹ • g u₁ u₂

/-- Definitional unfolding of `waveStateDynamics`. -/
theorem waveStateDynamics_def (c : ℝ) (g : ℝ → E → E) :
    waveStateDynamics c g = fun u₁ u₂ v ↦ (c * v)⁻¹ • g u₁ u₂ :=
  rfl

@[simp, grind =]
theorem waveStateDynamics_apply (c : ℝ) (g : ℝ → E → E) (u₁ : ℝ) (u₂ : E) (v : ℝ) :
    waveStateDynamics c g u₁ u₂ v = (c * v)⁻¹ • g u₁ u₂ :=
  rfl

/-- Running payoff integrand `-1/2 * ϕ(u₁) * D(u₁, u₂)² * v² + c * v * D(u₁, u₂) * φ(u₁) -
D(u₁, u₂) * f(u₁, u₂) * φ(u₁)` of `multispeciesVariationalFunctional`. -/
noncomputable def waveRunningPayoff {E : Type*} (c : ℝ) (D f : ℝ → E → ℝ) (φ ϕ : ℝ → ℝ)
    (u₁ : ℝ) (u₂ : E) (v : ℝ) : ℝ :=
  -1 / 2 * ϕ u₁ * (D u₁ u₂) ^ 2 * v ^ 2 +
    c * v * D u₁ u₂ * φ u₁ -
    D u₁ u₂ * f u₁ u₂ * φ u₁

/-- Definitional unfolding of `waveRunningPayoff`. -/
theorem waveRunningPayoff_def {E : Type*} (c : ℝ) (D f : ℝ → E → ℝ) (φ ϕ : ℝ → ℝ) :
    waveRunningPayoff c D f φ ϕ = fun u₁ u₂ v ↦
      -1 / 2 * ϕ u₁ * (D u₁ u₂) ^ 2 * v ^ 2 +
        c * v * D u₁ u₂ * φ u₁ -
        D u₁ u₂ * f u₁ u₂ * φ u₁ :=
  rfl

@[simp, grind =]
theorem waveRunningPayoff_apply {E : Type*} (c : ℝ) (D f : ℝ → E → ℝ) (φ ϕ : ℝ → ℝ)
    (u₁ : ℝ) (u₂ : E) (v : ℝ) :
    waveRunningPayoff c D f φ ϕ u₁ u₂ v =
      -1 / 2 * ϕ u₁ * (D u₁ u₂) ^ 2 * v ^ 2 +
        c * v * D u₁ u₂ * φ u₁ -
        D u₁ u₂ * f u₁ u₂ * φ u₁ :=
  rfl

end WaveControlDynamics

section PontryaginHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pontryagin wave-speed Hamiltonian
`ℋ[u₁, v; u₂, ω] = -1/2 * ϕ u₁ * D(u₁, u₂)² * v² + c * v * D(u₁, u₂) * φ u₁ -
D(u₁, u₂) * f(u₁, u₂) * φ u₁ + ⟪ω, g(u₁, u₂)⟫ / (c * v)`. -/
noncomputable def waveHamiltonian (c : ℝ) (D f : ℝ → E → ℝ) (g : ℝ → E → E)
    (φ ϕ : ℝ → ℝ) (u₁ v : ℝ) (u₂ ω : E) : ℝ :=
  -1 / 2 * ϕ u₁ * (D u₁ u₂) ^ 2 * v ^ 2 +
    c * v * D u₁ u₂ * φ u₁ -
    D u₁ u₂ * f u₁ u₂ * φ u₁ +
    inner ℝ ω (g u₁ u₂) / (c * v)

/-- Definitional unfolding of `waveHamiltonian`. -/
theorem waveHamiltonian_def (c : ℝ) (D f : ℝ → E → ℝ) (g : ℝ → E → E) (φ ϕ : ℝ → ℝ) :
    waveHamiltonian c D f g φ ϕ = fun u₁ v u₂ ω ↦
      -1 / 2 * ϕ u₁ * (D u₁ u₂) ^ 2 * v ^ 2 +
        c * v * D u₁ u₂ * φ u₁ -
        D u₁ u₂ * f u₁ u₂ * φ u₁ +
        inner ℝ ω (g u₁ u₂) / (c * v) :=
  rfl

@[simp, grind =]
theorem waveHamiltonian_apply (c : ℝ) (D f : ℝ → E → ℝ) (g : ℝ → E → E)
    (φ ϕ : ℝ → ℝ) (u₁ v : ℝ) (u₂ ω : E) :
    waveHamiltonian c D f g φ ϕ u₁ v u₂ ω =
      -1 / 2 * ϕ u₁ * (D u₁ u₂) ^ 2 * v ^ 2 +
        c * v * D u₁ u₂ * φ u₁ -
        D u₁ u₂ * f u₁ u₂ * φ u₁ +
        inner ℝ ω (g u₁ u₂) / (c * v) :=
  rfl

/-- Exact identification of `waveHamiltonian` with `Dynamics.pontryaginHamiltonian` for state
dynamics `waveStateDynamics c g` and running payoff `waveRunningPayoff c D f φ ϕ`. -/
theorem waveHamiltonian_eq_pontryaginHamiltonian (c : ℝ) (D f : ℝ → E → ℝ) (g : ℝ → E → E)
    (φ ϕ : ℝ → ℝ) (u₁ v : ℝ) (u₂ ω : E) :
    waveHamiltonian c D f g φ ϕ u₁ v u₂ ω =
      Dynamics.pontryaginHamiltonian (waveStateDynamics c g) (waveRunningPayoff c D f φ ϕ)
        u₁ u₂ ω v := by
  rw [Dynamics.pontryaginHamiltonian_apply, waveStateDynamics_apply, waveRunningPayoff_apply,
    waveHamiltonian_apply, real_inner_smul_right]
  ring

/-- Partial derivative of `waveHamiltonian` with respect to the control variable `v` when `c ≠ 0`
and `v ≠ 0`:
`∂_v ℋ = -ϕ(u₁) D(u₁, u₂)² v + c D(u₁, u₂) φ(u₁) - ⟪ω, g(u₁, u₂)⟫ / (c v²)`. -/
theorem hasDerivAt_waveHamiltonian_control
    {c : ℝ} {D f : ℝ → E → ℝ} {g : ℝ → E → E} {φ ϕ : ℝ → ℝ} {u₁ v : ℝ} {u₂ ω : E}
    (hc : c ≠ 0) (hv : v ≠ 0) :
    HasDerivAt (fun w ↦ waveHamiltonian c D f g φ ϕ u₁ w u₂ ω)
      (-ϕ u₁ * (D u₁ u₂) ^ 2 * v + c * D u₁ u₂ * φ u₁ -
        inner ℝ ω (g u₁ u₂) / (c * v ^ 2)) v := by
  have h1 : HasDerivAt (fun w : ℝ ↦ -1 / 2 * ϕ u₁ * (D u₁ u₂) ^ 2 * w ^ 2)
      (-ϕ u₁ * (D u₁ u₂) ^ 2 * v) v := by
    have hmul : HasDerivAt (fun w : ℝ ↦ -1 / 2 * ϕ u₁ * (D u₁ u₂) ^ 2 * w ^ 2)
        ((-1 / 2 * ϕ u₁ * (D u₁ u₂) ^ 2) * (1 * id v + id v * 1)) v :=
      (((hasDerivAt_id v).mul (hasDerivAt_id v)).const_mul
        (-1 / 2 * ϕ u₁ * (D u₁ u₂) ^ 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by simp only [Pi.mul_apply, id]; ring)
    refine hmul.congr_deriv ?_
    dsimp only [id]; ring
  have h2 : HasDerivAt (fun w : ℝ ↦ c * w * D u₁ u₂ * φ u₁) (c * D u₁ u₂ * φ u₁) v := by
    refine (((hasDerivAt_id v).const_mul (c * D u₁ u₂ * φ u₁)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by dsimp; ring)).congr_deriv ?_
    ring
  have h3 : HasDerivAt (fun _ : ℝ ↦ D u₁ u₂ * f u₁ u₂ * φ u₁) 0 v :=
    hasDerivAt_const v _
  have h4 : HasDerivAt (fun w : ℝ ↦ inner ℝ ω (g u₁ u₂) / (c * w))
      (-(inner ℝ ω (g u₁ u₂) / (c * v ^ 2))) v := by
    have hcw : HasDerivAt (fun w : ℝ ↦ c * w) c v := by
      refine ((hasDerivAt_id v).const_mul c).congr_deriv ?_
      ring
    refine (((hcw.inv (mul_ne_zero hc hv)).const_mul
      (inner ℝ ω (g u₁ u₂))).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by dsimp; rw [div_eq_mul_inv])).congr_deriv ?_
    field_simp [hc, hv]
  refine (((h1.add h2).sub h3).add h4).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  ring

/-- `deriv` evaluation of `waveHamiltonian` with respect to the control variable `v` when `c ≠ 0`
and `v ≠ 0`. -/
theorem deriv_waveHamiltonian_control
    {c : ℝ} {D f : ℝ → E → ℝ} {g : ℝ → E → E} {φ ϕ : ℝ → ℝ} {u₁ v : ℝ} {u₂ ω : E}
    (hc : c ≠ 0) (hv : v ≠ 0) :
    deriv (fun w ↦ waveHamiltonian c D f g φ ϕ u₁ w u₂ ω) v =
      -ϕ u₁ * (D u₁ u₂) ^ 2 * v + c * D u₁ u₂ * φ u₁ -
        inner ℝ ω (g u₁ u₂) / (c * v ^ 2) :=
  (hasDerivAt_waveHamiltonian_control hc hv).deriv

/-- **Erratum disproof (dropped exponent on `D` in `∂_v ℋ`)**: whenever `c ≠ 0`, `v ≠ 0`,
`ϕ u₁ ≠ 0`, `D u₁ u₂ ≠ 0`, and `D u₁ u₂ ≠ 1`, the control derivative of `waveHamiltonian` is
strictly unequal to the unnumbered expression `-ϕ u₁ * D u₁ u₂ * v + c * D u₁ u₂ * φ u₁ -
⟪ω, g(u₁, u₂)⟫ / (c * v²)` with linear `D` in the leading term. -/
theorem waveHamiltonian_deriv_control_ne_linear_D
    {c : ℝ} {D f : ℝ → E → ℝ} {g : ℝ → E → E} {φ ϕ : ℝ → ℝ} {u₁ v : ℝ} {u₂ ω : E}
    (hc : c ≠ 0) (hv : v ≠ 0) (hϕ : ϕ u₁ ≠ 0) (hD₀ : D u₁ u₂ ≠ 0) (hD₁ : D u₁ u₂ ≠ 1) :
    deriv (fun w ↦ waveHamiltonian c D f g φ ϕ u₁ w u₂ ω) v ≠
      -ϕ u₁ * D u₁ u₂ * v + c * D u₁ u₂ * φ u₁ -
        inner ℝ ω (g u₁ u₂) / (c * v ^ 2) := by
  rw [deriv_waveHamiltonian_control hc hv]
  intro heq
  have hprod : ϕ u₁ * v * D u₁ u₂ * (D u₁ u₂ - 1) = 0 := by linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hϕ hv) hD₀) (sub_ne_zero.mpr hD₁) hprod

/-- Concrete refutation on positive physical data (`c = 1`, `v = 1`, `ϕ = 1`, `D = 2`) of the
unnumbered linear-`D` control-derivative formula. -/
theorem not_forall_deriv_waveHamiltonian_control_eq_linear_D :
    ¬ ∀ (c : ℝ) (D f : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) (φ ϕ : ℝ → ℝ) (u₁ v u₂ ω : ℝ),
      0 < c → 0 < v → 0 < ϕ u₁ → 0 < D u₁ u₂ →
      deriv (fun w ↦ waveHamiltonian c D f g φ ϕ u₁ w u₂ ω) v =
        -ϕ u₁ * D u₁ u₂ * v + c * D u₁ u₂ * φ u₁ -
          inner ℝ ω (g u₁ u₂) / (c * v ^ 2) := by
  intro hall
  have hbad := hall 1 (fun _ _ ↦ 2) 0 0 (fun q ↦ 1 - q) (fun _ ↦ 1) (1 / 2) 1 0 0
    one_pos one_pos one_pos two_pos
  exact waveHamiltonian_deriv_control_ne_linear_D (E := ℝ) (c := 1)
    (D := fun _ _ ↦ 2) (f := 0) (g := 0) (φ := fun q ↦ 1 - q) (ϕ := fun _ ↦ 1)
    (u₁ := 1 / 2) (v := 1) (u₂ := 0) (ω := 0)
    one_ne_zero one_ne_zero one_ne_zero two_ne_zero (by norm_num) hbad

/-- For `c ≠ 0` and `v ≠ 0`, stationarity `∂_v ℋ = 0` of `waveHamiltonian` holds if and only if
`v` satisfies the cubic equation
`-ϕ(u₁) D(u₁, u₂)² v³ + c D(u₁, u₂) φ(u₁) v² - ⟪ω, g(u₁, u₂)⟫ / c = 0`. -/
theorem waveHamiltonian_deriv_control_eq_zero_iff_cubic
    {c : ℝ} {D f : ℝ → E → ℝ} {g : ℝ → E → E} {φ ϕ : ℝ → ℝ} {u₁ v : ℝ} {u₂ ω : E}
    (hc : c ≠ 0) (hv : v ≠ 0) :
    deriv (fun w ↦ waveHamiltonian c D f g φ ϕ u₁ w u₂ ω) v = 0 ↔
      -ϕ u₁ * (D u₁ u₂) ^ 2 * v ^ 3 + c * D u₁ u₂ * φ u₁ * v ^ 2 -
        inner ℝ ω (g u₁ u₂) / c = 0 := by
  rw [deriv_waveHamiltonian_control hc hv]
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul : (-ϕ u₁ * (D u₁ u₂) ^ 2 * v + c * D u₁ u₂ * φ u₁ -
        inner ℝ ω (g u₁ u₂) / (c * v ^ 2)) * v ^ 2 = 0 := by rw [h, zero_mul]
    calc -ϕ u₁ * (D u₁ u₂) ^ 2 * v ^ 3 + c * D u₁ u₂ * φ u₁ * v ^ 2 -
          inner ℝ ω (g u₁ u₂) / c
        = (-ϕ u₁ * (D u₁ u₂) ^ 2 * v + c * D u₁ u₂ * φ u₁ -
            inner ℝ ω (g u₁ u₂) / (c * v ^ 2)) * v ^ 2 := by field_simp [hc, hv]
      _ = 0 := hmul
  · suffices (-ϕ u₁ * (D u₁ u₂) ^ 2 * v + c * D u₁ u₂ * φ u₁ -
        inner ℝ ω (g u₁ u₂) / (c * v ^ 2)) * v ^ 2 = 0 from
      (mul_eq_zero.mp this).resolve_right hv2
    calc (-ϕ u₁ * (D u₁ u₂) ^ 2 * v + c * D u₁ u₂ * φ u₁ -
          inner ℝ ω (g u₁ u₂) / (c * v ^ 2)) * v ^ 2
        = -ϕ u₁ * (D u₁ u₂) ^ 2 * v ^ 3 + c * D u₁ u₂ * φ u₁ * v ^ 2 -
            inner ℝ ω (g u₁ u₂) / c := by field_simp [hc, hv]
      _ = 0 := h

/-- When `0 < c`, `0 ≤ ϕ u₁`, and `⟪ω, g(u₁, u₂)⟫ ≤ 0`, the Hamiltonian
`w ↦ waveHamiltonian c D f g φ ϕ u₁ w u₂ ω` is concave on `(0, ∞)`. -/
theorem concaveOn_waveHamiltonian_control
    {c : ℝ} {D f : ℝ → E → ℝ} {g : ℝ → E → E} {φ ϕ : ℝ → ℝ} {u₁ : ℝ} {u₂ ω : E}
    (hc : 0 < c) (hϕ : 0 ≤ ϕ u₁) (hinner : inner ℝ ω (g u₁ u₂) ≤ 0) :
    ConcaveOn ℝ (Ioi (0 : ℝ)) (fun w ↦ waveHamiltonian c D f g φ ϕ u₁ w u₂ ω) := by
  have hdiff : ∀ w ∈ Ioi (0 : ℝ),
      DifferentiableAt ℝ (fun w ↦ waveHamiltonian c D f g φ ϕ u₁ w u₂ ω) w :=
    fun w hw ↦ (hasDerivAt_waveHamiltonian_control hc.ne' hw.out.ne').differentiableAt
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
    (fun w hw ↦ (hdiff w hw).continuousAt.continuousWithinAt)
    (by rw [isOpen_Ioi.interior_eq]; exact fun w hw ↦ (hdiff w hw).differentiableWithinAt) ?_
  rw [isOpen_Ioi.interior_eq]
  intro w₁ hw₁ w₂ hw₂ hw₁₂
  rw [deriv_waveHamiltonian_control hc.ne' hw₁.out.ne',
    deriv_waveHamiltonian_control hc.ne' hw₂.out.ne']
  have hc_nonneg : 0 ≤ ϕ u₁ * (D u₁ u₂) ^ 2 := mul_nonneg hϕ (sq_nonneg (D u₁ u₂))
  have hquad : -ϕ u₁ * (D u₁ u₂) ^ 2 * w₂ ≤ -ϕ u₁ * (D u₁ u₂) ^ 2 * w₁ := by nlinarith
  have hfrac : (-inner ℝ ω (g u₁ u₂)) / (c * w₂ ^ 2) ≤
      (-inner ℝ ω (g u₁ u₂)) / (c * w₁ ^ 2) := by
    have hnum : 0 ≤ -inner ℝ ω (g u₁ u₂) := neg_nonneg.mpr hinner
    have hden₁ : 0 < c * w₁ ^ 2 := mul_pos hc (sq_pos_of_pos hw₁.out)
    have hden_le : c * w₁ ^ 2 ≤ c * w₂ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [hw₁.out, hw₂.out]) hc.le
    exact div_le_div_of_nonneg_left hnum hden₁ hden_le
  rw [neg_div, neg_div] at hfrac
  linarith

/-- Under the concavity hypotheses `0 < c`, `0 ≤ ϕ u₁`, and `⟪ω, g(u₁, u₂)⟫ ≤ 0`, any positive
root `v_star > 0` of the cubic optimality equation globally maximizes
`w ↦ waveHamiltonian c D f g φ ϕ u₁ w u₂ ω` over all `w > 0`. -/
theorem waveHamiltonian_le_of_cubic_root
    {c : ℝ} {D f : ℝ → E → ℝ} {g : ℝ → E → E} {φ ϕ : ℝ → ℝ} {u₁ v_star w : ℝ} {u₂ ω : E}
    (hc : 0 < c) (hϕ : 0 ≤ ϕ u₁) (hinner : inner ℝ ω (g u₁ u₂) ≤ 0)
    (hv_star : 0 < v_star)
    (hcubic : -ϕ u₁ * (D u₁ u₂) ^ 2 * v_star ^ 3 + c * D u₁ u₂ * φ u₁ * v_star ^ 2 -
      inner ℝ ω (g u₁ u₂) / c = 0)
    (hw : 0 < w) :
    waveHamiltonian c D f g φ ϕ u₁ w u₂ ω ≤
      waveHamiltonian c D f g φ ϕ u₁ v_star u₂ ω := by
  have hconc := concaveOn_waveHamiltonian_control (D := D) (f := f) (φ := φ) hc hϕ hinner
  have hderiv0 : deriv (fun r ↦ waveHamiltonian c D f g φ ϕ u₁ r u₂ ω) v_star = 0 :=
    (waveHamiltonian_deriv_control_eq_zero_iff_cubic hc.ne' hv_star.ne').mpr hcubic
  have hd : HasDerivAt (fun r ↦ waveHamiltonian c D f g φ ϕ u₁ r u₂ ω) 0 v_star := by
    have hd' := hasDerivAt_waveHamiltonian_control (D := D) (f := f) (g := g)
      (φ := φ) (ϕ := ϕ) (u₁ := u₁) (u₂ := u₂) (ω := ω) hc.ne' hv_star.ne'
    rwa [← deriv_waveHamiltonian_control hc.ne' hv_star.ne', hderiv0] at hd'
  rcases lt_trichotomy w v_star with hlt | rfl | hgt
  · have hsl := hconc.le_slope_of_hasDerivAt hw hv_star hlt hd
    rw [slope_def_field, div_nonneg_iff] at hsl
    rcases hsl with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  · exact le_rfl
  · have hsl := hconc.slope_le_of_hasDerivAt hv_star hw hgt hd
    rw [slope_def_field, div_nonpos_iff] at hsl
    rcases hsl with ⟨_, hden⟩ | ⟨hnum, _⟩ <;> linarith

/-- Existence and uniqueness of a strictly positive root `v_star > 0` of the cubic optimality
equation `-ϕ(u₁) D(u₁, u₂)² v³ + c D(u₁, u₂) φ(u₁) v² - ⟪ω, g(u₁, u₂)⟫ / c = 0` whenever
`0 < c`, `0 < ϕ u₁`, `D u₁ u₂ ≠ 0`, `0 ≤ D u₁ u₂ * φ u₁`, and either `⟪ω, g(u₁, u₂)⟫ < 0` or
`⟪ω, g(u₁, u₂)⟫ = 0 ∧ 0 < D u₁ u₂ * φ u₁`. -/
theorem existsUnique_pos_cubic_root
    {c : ℝ} {D : ℝ → E → ℝ} {g : ℝ → E → E} {φ ϕ : ℝ → ℝ} {u₁ : ℝ} {u₂ ω : E}
    (hc : 0 < c) (hϕ : 0 < ϕ u₁) (hD : D u₁ u₂ ≠ 0) (hDφ : 0 ≤ D u₁ u₂ * φ u₁)
    (hbranch : inner ℝ ω (g u₁ u₂) < 0 ∨ inner ℝ ω (g u₁ u₂) = 0 ∧ 0 < D u₁ u₂ * φ u₁) :
    ∃! v_star : ℝ, 0 < v_star ∧
      -ϕ u₁ * (D u₁ u₂) ^ 2 * v_star ^ 3 + c * D u₁ u₂ * φ u₁ * v_star ^ 2 -
        inner ℝ ω (g u₁ u₂) / c = 0 := by
  let A : ℝ := ϕ u₁ * (D u₁ u₂) ^ 2
  let B : ℝ := c * (D u₁ u₂ * φ u₁)
  let K : ℝ := -inner ℝ ω (g u₁ u₂) / c
  have hA : 0 < A := mul_pos hϕ (sq_pos_of_ne_zero hD)
  have hB : 0 ≤ B := mul_nonneg hc.le hDφ
  have hP_eq : ∀ v : ℝ,
      -ϕ u₁ * (D u₁ u₂) ^ 2 * v ^ 3 + c * D u₁ u₂ * φ u₁ * v ^ 2 -
        inner ℝ ω (g u₁ u₂) / c = -A * v ^ 3 + B * v ^ 2 + K := by
    intro v; dsimp [A, B, K]; ring
  have huniq : 0 ≤ K → ∀ v₁ v₂ : ℝ,
      0 < v₁ → -A * v₁ ^ 3 + B * v₁ ^ 2 + K = 0 →
      0 < v₂ → -A * v₂ ^ 3 + B * v₂ ^ 2 + K = 0 → v₁ = v₂ := by
    intro hK v₁ v₂ hv₁ h₁ hv₂ h₂
    have hid : (v₂ - v₁) * (K * (v₁ + v₂) + A * v₁ ^ 2 * v₂ ^ 2) =
        v₂ ^ 2 * (-A * v₁ ^ 3 + B * v₁ ^ 2 + K) -
          v₁ ^ 2 * (-A * v₂ ^ 3 + B * v₂ ^ 2 + K) := by ring
    rw [h₁, h₂, mul_zero, mul_zero, sub_self] at hid
    have hpos_fac : 0 < K * (v₁ + v₂) + A * v₁ ^ 2 * v₂ ^ 2 := by
      have hterm1 : 0 ≤ K * (v₁ + v₂) := mul_nonneg hK (by linarith)
      have hterm2 : 0 < A * v₁ ^ 2 * v₂ ^ 2 :=
        mul_pos (mul_pos hA (sq_pos_of_pos hv₁)) (sq_pos_of_pos hv₂)
      linarith
    have hsub := (mul_eq_zero.mp hid).resolve_right hpos_fac.ne'
    linarith
  rcases hbranch with hneg | ⟨hzero, hpos_Dφ⟩
  · have hK : 0 < K := div_pos (neg_pos.mpr hneg) hc
    let M : ℝ := (B + K + 1) / A + 1
    have hM_gt_one : 1 < M := by
      have hdiv_pos : 0 < (B + K + 1) / A := div_pos (by linarith) hA
      dsimp [M]; linarith
    have hM_nonneg : 0 ≤ M := by linarith
    have hAM : A * M = B + K + 1 + A := by dsimp [M]; field_simp [hA.ne']
    have hPM_lt : -A * M ^ 3 + B * M ^ 2 + K < 0 := by
      have hM2_gt_one : 1 < M ^ 2 := by nlinarith
      calc -A * M ^ 3 + B * M ^ 2 + K
          = M ^ 2 * (B - A * M) + K := by ring
        _ = M ^ 2 * (-K - 1 - A) + K := by rw [hAM]; ring
        _ = -K * (M ^ 2 - 1) - (1 + A) * M ^ 2 := by ring
        _ < 0 := by nlinarith
    have hP0_gt : 0 < -A * (0 : ℝ) ^ 3 + B * (0 : ℝ) ^ 2 + K := by simp [hK]
    have hcont : Continuous (fun v : ℝ ↦ -A * v ^ 3 + B * v ^ 2 + K) := by fun_prop
    obtain ⟨v_star, hv_mem, hv_eq⟩ := intermediate_value_Icc' hM_nonneg hcont.continuousOn
      ⟨hPM_lt.le, hP0_gt.le⟩
    have hv_ne_zero : v_star ≠ 0 := by rintro rfl; linarith
    have hv_pos : 0 < v_star := lt_of_le_of_ne hv_mem.1 hv_ne_zero.symm
    refine ⟨v_star, ⟨hv_pos, (hP_eq v_star).trans hv_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
    exact huniq hK.le y v_star hy_pos ((hP_eq y).symm.trans hy_eq) hv_pos hv_eq
  · have hK0 : K = 0 := by simp [K, hzero]
    have hB_pos : 0 < B := mul_pos hc hpos_Dφ
    refine ⟨B / A, ⟨div_pos hB_pos hA, ?_⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
    · rw [hP_eq, hK0]; field_simp [hA.ne']; ring
    · refine huniq (by rw [hK0]) y (B / A) hy_pos ((hP_eq y).symm.trans hy_eq)
        (div_pos hB_pos hA) ?_
      rw [hK0]; field_simp [hA.ne']; ring

end PontryaginHamiltonian

section HilbertOptimalityAndCostate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Fixed-endpoint Pontryagin maximization sufficiency for `multispeciesVariationalFunctional`.**
When secondary state boundary values are prescribed at both `u₁ = 0` and `u₁ = 1` (`u₂_star 0 = x₀`,
`u₂_star 1 = x₁`, `u₂ 0 = x₀`, `u₂ 1 = x₁`), no terminal or initial transversality condition is
imposed on the costate `ω`: pointwise control maximization of `waveHamiltonian` over `Ω` and the
concave adjoint supergradient inequality imply `ℐ_c[v; u₂] ≤ ℐ_c[v_star; u₂_star]`. -/
theorem multispeciesVariationalFunctional_le_of_pontryagin_fixed_endpoint
    {c : ℝ} {D f : ℝ → E → ℝ} {g : ℝ → E → E} {φ ϕ : ℝ → ℝ} {Ω : Set ℝ}
    {x₀ x₁ : E} {u₂_star u₂ : ℝ → E} {v_star v : ℝ → ℝ}
    {ω ω' : ℝ → E} {F_ω : Finset ℝ}
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess (waveStateDynamics c g)
      (waveRunningPayoff c D f φ ϕ) Ω 0 1 x₀ u₂_star v_star)
    (hterm_star : u₂_star 1 = x₁)
    (hω_cont : ContinuousOn ω (Icc (0 : ℝ) 1))
    (hω'_int : IntervalIntegrable ω' volume 0 1)
    (hω_deriv : ∀ q ∈ Ioo (0 : ℝ) 1 \ (F_ω : Set ℝ), HasDerivAt ω (ω' q) q)
    (hmax : ∀ q ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ω,
      waveHamiltonian c D f g φ ϕ q w (u₂_star q) (ω q) ≤
        waveHamiltonian c D f g φ ϕ q (v_star q) (u₂_star q) (ω q))
    (hadj : ∀ q ∈ Ioo (0 : ℝ) 1, ∀ (y : E), ∀ w ∈ Ω,
      waveHamiltonian c D f g φ ϕ q w y (ω q) -
        waveHamiltonian c D f g φ ϕ q w (u₂_star q) (ω q) ≤
          -inner ℝ (ω' q) (y - u₂_star q))
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess (waveStateDynamics c g)
      (waveRunningPayoff c D f φ ϕ) Ω 0 1 x₀ u₂ v)
    (hterm : u₂ 1 = x₁) :
    multispeciesVariationalFunctional c D f φ ϕ v u₂ ≤
      multispeciesVariationalFunctional c D f φ ϕ v_star u₂_star := by
  let L_neg : ℝ → E → ℝ → ℝ := fun q y w ↦ -waveRunningPayoff c D f φ ϕ q y w
  have hH_neg : ∀ q y p w,
      Dynamics.pontryaginHamiltonian (waveStateDynamics c g) L_neg q y (-p) w =
        -waveHamiltonian c D f g φ ϕ q w y p := by
    intro q y p w
    rw [Dynamics.pontryaginHamiltonian_apply, inner_neg_left,
      waveHamiltonian_eq_pontryaginHamiltonian, Dynamics.pontryaginHamiltonian_apply]
    dsimp [L_neg]; ring
  have hadm_neg : ∀ {x : ℝ → E} {u : ℝ → ℝ},
      Dynamics.IsPiecewiseAdmissibleProcess (waveStateDynamics c g)
        (waveRunningPayoff c D f φ ϕ) Ω 0 1 x₀ x u →
      Dynamics.IsPiecewiseAdmissibleProcess (waveStateDynamics c g) L_neg Ω 0 1 x₀ x u := by
    intro x u hx
    rw [Dynamics.isPiecewiseAdmissibleProcess_iff] at hx ⊢
    exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1.neg, hx.2.2.2.2.2⟩
  have hbolza := Dynamics.bolzaCost_le_of_pontryagin_fixed_endpoint
    (f := waveStateDynamics c g) (L := L_neg) (Φ := fun _ ↦ 0) (Ω := Ω)
    zero_le_one (hadm_neg hadm_star) hterm_star
    (p := fun q ↦ -ω q) (p' := fun q ↦ -ω' q) (F_p := F_ω)
    hω_cont.neg hω'_int.neg (fun q hq ↦ (hω_deriv q hq).neg)
    (fun q hq w hw ↦ by
      rw [hH_neg, hH_neg]; exact neg_le_neg (hmax q hq w hw))
    (fun q hq y w hw ↦ by
      rw [hH_neg, hH_neg, inner_neg_left, neg_neg]
      linarith [hadj q hq y w hw])
    (hadm_neg hadm) hterm
  simp only [Dynamics.bolzaCost_apply, add_zero, L_neg,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_neg, waveRunningPayoff_apply] at hbolza
  rw [multispeciesVariationalFunctional_apply, multispeciesVariationalFunctional_apply]
  linarith

/-- Hilbert-space gradient of `y ↦ waveHamiltonian c D f g φ ϕ u₁ v y ω` with respect to the
secondary species state `y` at `u₂`. -/
theorem hasGradientAt_waveHamiltonian_state
    {c : ℝ} {D f : ℝ → E → ℝ} {g : ℝ → E → E} {φ ϕ : ℝ → ℝ}
    {u₁ v : ℝ} {u₂ ω : E}
    (hD : DifferentiableAt ℝ (D u₁) u₂)
    (hf : DifferentiableAt ℝ (f u₁) u₂)
    (hg : DifferentiableAt ℝ (g u₁) u₂) :
    HasGradientAt (fun y ↦ waveHamiltonian c D f g φ ϕ u₁ v y ω)
      ((-ϕ u₁ * D u₁ u₂ * v ^ 2 + c * v * φ u₁) • gradient (D u₁) u₂ -
        φ u₁ • gradient (fun y ↦ D u₁ y * f u₁ y) u₂ +
        (c * v)⁻¹ • (fderiv ℝ (g u₁) u₂).adjoint ω) u₂ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hD_fderiv : HasFDerivAt (D u₁) (toDual ℝ E (gradient (D u₁) u₂)) u₂ :=
    hD.hasGradientAt.hasFDerivAt
  have hDf_fderiv : HasFDerivAt (fun y ↦ D u₁ y * f u₁ y)
      (toDual ℝ E (gradient (fun y ↦ D u₁ y * f u₁ y) u₂)) u₂ :=
    (hD.mul hf).hasGradientAt.hasFDerivAt
  have hsq : HasFDerivAt (fun y ↦ (D u₁ y) ^ 2)
      ((2 * D u₁ u₂) • toDual ℝ E (gradient (D u₁) u₂)) u₂ := by
    have hp : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * D u₁ u₂) (D u₁ u₂) := by
      refine (((hasDerivAt_id (D u₁ u₂)).mul (hasDerivAt_id (D u₁ u₂))).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by dsimp; ring)).congr_deriv ?_
      dsimp only [id]; ring
    exact (hp.comp_hasFDerivAt u₂ hD_fderiv).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hterm1 : HasFDerivAt (fun y ↦ -1 / 2 * ϕ u₁ * (D u₁ y) ^ 2 * v ^ 2)
      ((-ϕ u₁ * D u₁ u₂ * v ^ 2) • toDual ℝ E (gradient (D u₁) u₂)) u₂ := by
    refine ((hsq.const_mul (-1 / 2 * ϕ u₁ * v ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp; ring)).congr_fderiv ?_
    ext h; simp only [smul_apply, smul_eq_mul]; ring
  have hterm2 : HasFDerivAt (fun y ↦ c * v * D u₁ y * φ u₁)
      ((c * v * φ u₁) • toDual ℝ E (gradient (D u₁) u₂)) u₂ :=
    (hD_fderiv.const_mul (c * v * φ u₁)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp; ring)
  have hterm3 : HasFDerivAt (fun y ↦ D u₁ y * f u₁ y * φ u₁)
      (φ u₁ • toDual ℝ E (gradient (fun y ↦ D u₁ y * f u₁ y) u₂)) u₂ :=
    (hDf_fderiv.const_mul (φ u₁)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp; ring)
  have hterm4 : HasFDerivAt (fun y ↦ inner ℝ ω (g u₁ y) / (c * v))
      ((c * v)⁻¹ • toDual ℝ E ((fderiv ℝ (g u₁) u₂).adjoint ω)) u₂ := by
    have hinner : HasFDerivAt (fun y ↦ inner ℝ ω (g u₁ y))
        ((innerSL ℝ ω).comp (fderiv ℝ (g u₁) u₂)) u₂ :=
      (innerSL ℝ ω).hasFDerivAt.comp u₂ hg.hasFDerivAt
    refine ((hinner.const_mul (c * v)⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp; rw [div_eq_inv_mul])).congr_fderiv ?_
    ext h; simp [toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  refine (((hterm1.add hterm2).sub hterm3).add hterm4).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_fderiv ?_
  ext h
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

/-- Costate ODE right-hand side `-∇_{u₂} ℋ`:
`-gradient (y ↦ waveHamiltonian c D f g φ ϕ u₁ v y ω) u₂ =
(ϕ u₁ * D u₁ u₂ * v² - c * v * φ u₁) • gradient (D u₁) u₂ +
φ u₁ • gradient (y ↦ D u₁ y * f u₁ y) u₂ - (c * v)⁻¹ • (fderiv ℝ (g u₁) u₂).adjoint ω`. -/
theorem neg_gradient_waveHamiltonian_state
    {c : ℝ} {D f : ℝ → E → ℝ} {g : ℝ → E → E} {φ ϕ : ℝ → ℝ}
    {u₁ v : ℝ} {u₂ ω : E}
    (hD : DifferentiableAt ℝ (D u₁) u₂)
    (hf : DifferentiableAt ℝ (f u₁) u₂)
    (hg : DifferentiableAt ℝ (g u₁) u₂) :
    -gradient (fun y ↦ waveHamiltonian c D f g φ ϕ u₁ v y ω) u₂ =
      (ϕ u₁ * D u₁ u₂ * v ^ 2 - c * v * φ u₁) • gradient (D u₁) u₂ +
        φ u₁ • gradient (fun y ↦ D u₁ y * f u₁ y) u₂ -
        (c * v)⁻¹ • (fderiv ℝ (g u₁) u₂).adjoint ω := by
  rw [(hasGradientAt_waveHamiltonian_state hD hf hg).gradient]
  refine ext_inner_right ℝ fun z ↦ ?_
  simp only [inner_neg_left, inner_add_left, inner_sub_left, real_inner_smul_left]
  ring

/-- When `y ↦ waveHamiltonian c D f g φ ϕ q w y ω` is concave on `E` and differentiable at `u₂`,
setting `ω' = -gradient (y ↦ waveHamiltonian c D f g φ ϕ q w y ω) u₂` satisfies the adjoint
supergradient inequality required by
`multispeciesVariationalFunctional_le_of_pontryagin_fixed_endpoint`. -/
theorem waveHamiltonian_sub_le_of_concaveOn_state
    {c : ℝ} {D f : ℝ → E → ℝ} {g : ℝ → E → E} {φ ϕ : ℝ → ℝ}
    {q w : ℝ} {u₂ y ω ω' : E}
    (hconc : ConcaveOn ℝ univ (fun z ↦ waveHamiltonian c D f g φ ϕ q w z ω))
    (hdiff : DifferentiableAt ℝ (fun z ↦ waveHamiltonian c D f g φ ϕ q w z ω) u₂)
    (hcostate : ω' = -gradient (fun z ↦ waveHamiltonian c D f g φ ϕ q w z ω) u₂) :
    waveHamiltonian c D f g φ ϕ q w y ω -
      waveHamiltonian c D f g φ ϕ q w u₂ ω ≤ -inner ℝ ω' (y - u₂) := by
  let H : E → ℝ := fun z ↦ waveHamiltonian c D f g φ ϕ q w z ω
  have hline_deriv : HasDerivAt (fun t : ℝ ↦ H (u₂ + t • (y - u₂)))
      (inner ℝ (gradient H u₂) (y - u₂)) 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ u₂ + t • (y - u₂)) (y - u₂) 0 := by
      refine (((hasDerivAt_id (0 : ℝ)).smul_const (y - u₂)).const_add u₂).congr_deriv ?_
      simp
    have hgrad_fd : HasFDerivAt H (toDual ℝ E (gradient H u₂)) (u₂ + (0 : ℝ) • (y - u₂)) := by
      simpa only [zero_smul, add_zero] using hdiff.hasGradientAt.hasFDerivAt
    refine ((hgrad_fd.comp_hasDerivAt 0 hpath).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp
  have hsl_tendsto : Tendsto (slope (fun t : ℝ ↦ H (u₂ + t • (y - u₂))) 0) (𝓝[>] 0)
      (𝓝 (inner ℝ (gradient H u₂) (y - u₂))) :=
    hline_deriv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  have hsl_ge : ∀ᶠ t : ℝ in 𝓝[>] 0,
      H y - H u₂ ≤ slope (fun s : ℝ ↦ H (u₂ + s • (y - u₂))) 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv_ineq := @hconc.2 u₂ trivial y trivial (1 - t) t
      (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hpt : (1 - t) • u₂ + t • y = u₂ + t • (y - u₂) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hpt] at hconv_ineq
    simp only [smul_eq_mul] at hconv_ineq
    rw [slope_def_field, sub_zero, zero_smul, add_zero, le_div_iff₀ ht.1]
    dsimp [H] at hconv_ineq ⊢
    linarith
  have hle : H y - H u₂ ≤ inner ℝ (gradient H u₂) (y - u₂) :=
    ge_of_tendsto hsl_tendsto hsl_ge
  rw [hcostate, inner_neg_left, neg_neg]
  exact hle

end HilbertOptimalityAndCostate

/-! ### 5. Specialization to `EuclideanSpace ℝ (Fin m)` (`n = m + 1` species) and `m = 0` -/

section EuclideanSpecialization

/-- Explicit coordinate expansion of `waveHamiltonian` on `EuclideanSpace ℝ (Fin m)` for an
`(m + 1)`-species system (`n = m + 1`), expressing `⟪ω, g(u₁, u₂)⟫` as `∑ i, ω i * g u₁ u₂ i`. -/
theorem waveHamiltonian_euclidean_apply {m : ℕ}
    (c : ℝ) (D f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (φ ϕ : ℝ → ℝ) (u₁ v : ℝ) (u₂ ω : EuclideanSpace ℝ (Fin m)) :
    waveHamiltonian c D f g φ ϕ u₁ v u₂ ω =
      -1 / 2 * ϕ u₁ * (D u₁ u₂) ^ 2 * v ^ 2 +
        c * v * D u₁ u₂ * φ u₁ -
        D u₁ u₂ * f u₁ u₂ * φ u₁ +
        (∑ i : Fin m, ω i * g u₁ u₂ i) / (c * v) := by
  rw [waveHamiltonian_apply, PiLp.inner_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- In the one-species case `m = 0` (`n = 1`), the secondary-species space
`EuclideanSpace ℝ (Fin 0)` has vanishing inner product `⟪ω, g(u₁, u₂)⟫ = 0`. -/
@[local simp]
theorem inner_euclidean_fin_zero (ω x : EuclideanSpace ℝ (Fin 0)) :
    inner ℝ ω x = 0 := by
  simp [PiLp.inner_apply]

/-- At `m = 0` (`n = 1` motile species, zero secondary species), `waveHamiltonian` reduces
identically to the scalar one-species variational integrand
`-1/2 * ϕ u₁ * D(u₁, u₂)² * v² + c * v * D(u₁, u₂) * φ u₁ - D(u₁, u₂) * f(u₁, u₂) * φ u₁`. -/
theorem waveHamiltonian_euclidean_fin_zero
    (c : ℝ) (D f : ℝ → EuclideanSpace ℝ (Fin 0) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0))
    (φ ϕ : ℝ → ℝ) (u₁ v : ℝ) (u₂ ω : EuclideanSpace ℝ (Fin 0)) :
    waveHamiltonian c D f g φ ϕ u₁ v u₂ ω =
      -1 / 2 * ϕ u₁ * (D u₁ u₂) ^ 2 * v ^ 2 +
        c * v * D u₁ u₂ * φ u₁ -
        D u₁ u₂ * f u₁ u₂ * φ u₁ := by
  rw [waveHamiltonian_apply, inner_euclidean_fin_zero, zero_div, add_zero]

/-- At `m = 0`, `multispeciesVariationalFunctional` for lifted scalar functions `D₁, f₁ : ℝ → ℝ`
equals the classical one-species Benguria–Depassier variational functional on `(0, 1)`. -/
theorem multispeciesVariationalFunctional_euclidean_fin_zero
    (c : ℝ) (D₁ f₁ φ ϕ v : ℝ → ℝ) (u₂ : ℝ → EuclideanSpace ℝ (Fin 0)) :
    multispeciesVariationalFunctional c (fun q _ ↦ D₁ q) (fun q _ ↦ f₁ q) φ ϕ v u₂ =
      ∫ q in Ioo (0 : ℝ) 1,
        (-1 / 2 * ϕ q * (D₁ q) ^ 2 * (v q) ^ 2 +
          c * v q * D₁ q * φ q -
          D₁ q * f₁ q * φ q) :=
  rfl

/-- At `m = 0` with `c ≠ 0`, `v ≠ 0`, `ϕ u₁ ≠ 0`, and `D u₁ u₂ ≠ 0`, stationarity
`∂_v ℋ = 0` of `waveHamiltonian` reduces to the explicit one-species optimizer
`v = c * φ u₁ / (D u₁ u₂ * ϕ u₁)`. -/
theorem cubic_stationarity_euclidean_fin_zero_iff
    {c : ℝ} {D f : ℝ → EuclideanSpace ℝ (Fin 0) → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)}
    {φ ϕ : ℝ → ℝ} {u₁ v : ℝ} {u₂ ω : EuclideanSpace ℝ (Fin 0)}
    (hc : c ≠ 0) (hv : v ≠ 0) (hϕ : ϕ u₁ ≠ 0) (hD : D u₁ u₂ ≠ 0) :
    deriv (fun w ↦ waveHamiltonian c D f g φ ϕ u₁ w u₂ ω) v = 0 ↔
      v = c * φ u₁ / (D u₁ u₂ * ϕ u₁) := by
  rw [waveHamiltonian_deriv_control_eq_zero_iff_cubic hc hv, inner_euclidean_fin_zero,
    zero_div, sub_zero]
  have hfac : -ϕ u₁ * (D u₁ u₂) ^ 2 * v ^ 3 + c * D u₁ u₂ * φ u₁ * v ^ 2 =
      -((D u₁ u₂) ^ 2 * ϕ u₁ * v ^ 2) * (v - c * φ u₁ / (D u₁ u₂ * ϕ u₁)) := by
    field_simp [hϕ, hD]
    ring
  rw [hfac, mul_eq_zero, sub_eq_zero]
  have hne : -((D u₁ u₂) ^ 2 * ϕ u₁ * v ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hD) hϕ) (pow_ne_zero 2 hv))
  exact ⟨fun h ↦ h.resolve_left hne, Or.inr⟩

/-- Concrete 2-species (`m = 1`, `n = 2`) benchmark on `EuclideanSpace ℝ (Fin 1)` witnessing joint
concavity and unique positive cubic-root selection with nonlinear coupling
(`D(u₁, u₂) = 1 + u₁`, `g(u₁, u₂) = -u₂`, `φ(u₁) = 1 - u₁`, `ϕ(u₁) = 1`, `c = 1`). -/
theorem existsUnique_pos_cubic_root_twoSpecies_example :
    ConcaveOn ℝ (Ioi (0 : ℝ))
      (fun w ↦ waveHamiltonian 1
        (fun q (_ : EuclideanSpace ℝ (Fin 1)) ↦ 1 + q)
        (fun q (y : EuclideanSpace ℝ (Fin 1)) ↦ q * (1 - q) * y 0)
        (fun _ (y : EuclideanSpace ℝ (Fin 1)) ↦ -y)
        (fun q ↦ 1 - q) (fun _ ↦ 1) (1 / 2) w
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) ∧
      ∃! v_star : ℝ, 0 < v_star ∧
        -(1 : ℝ) * ((1 + (1 / 2 : ℝ)) ^ 2) * v_star ^ 3 +
          1 * (1 + (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) * v_star ^ 2 -
          inner ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
            (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) / 1 = 0 := by
  have hinner : inner ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = -1 := by
    simp
  refine ⟨concaveOn_waveHamiltonian_control one_pos zero_le_one (by linarith), ?_⟩
  exact existsUnique_pos_cubic_root (E := EuclideanSpace ℝ (Fin 1)) (c := 1)
    (D := fun q _ ↦ 1 + q) (g := fun _ y ↦ -y) (φ := fun q ↦ 1 - q) (ϕ := fun _ ↦ 1)
    (u₁ := 1 / 2) (u₂ := EuclideanSpace.single 0 1) (ω := EuclideanSpace.single 0 1)
    one_pos one_pos (by norm_num) (by norm_num) (.inl (by linarith))

end EuclideanSpecialization

end Papers.arxiv_2603_17601
