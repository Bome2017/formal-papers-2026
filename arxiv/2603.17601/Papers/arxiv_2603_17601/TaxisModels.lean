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

public import Papers.arxiv_2603_17601.VariationalPrinciple

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Deriv

/-!
# Travelling-Wave Speed Bounds for Reaction–Diffusion Models with Taxis Terms

This module formalizes Subsection 4.3 ("Extension to models with taxis terms", lines 838–882) of
`arXiv:2603.17601v1` (`main.tex`) under standard Lean axioms. A
motile population `ρ₁(x, t)` undergoing nonlinear diffusion `D(ρ₁, ρ₂)` and directed taxis
(chemotaxis, haptotaxis, or electrotaxis) with tactic sensitivity `χ(ρ₁, ρ₂)` along gradients of an
external signal or substrate `ρ₂(x, t)` satisfies
`∂_t ρ₁ = ∂_x (D(ρ₁, ρ₂) ∂_x ρ₁ - χ(ρ₁, ρ₂) ∂_x ρ₂) + f(ρ₁, ρ₂)` and `∂_t ρ₂ = g(ρ₁, ρ₂)`.

## Main declarations

- `IsTaxisRDSolution`, `IsTaxisRDSolution.isMultispeciesRDSolution_zero`,
  `isTaxisRDSolution_zero_iff`, `IsTaxisTravellingWaveODE`, `isTaxisTravellingWaveODE_zero_iff`,
  `IsTaxisTravellingWaveODE.deriv_u₂_eq`, `IsTaxisTravellingWaveODE.isTaxisRDSolution`,
  `isTaxisRDSolution_travellingWave_iff`: spatial-temporal taxis reaction–diffusion PDE on
  `x ∈ ℝ, t ≥ 0`, moving-frame travelling-wave ODE system in `z = x - c * t`, reduction at `χ = 0`
  to the multispecies reaction–diffusion equations, and bidirectional travelling-wave equivalence.
- `not_antitone_tendsto_zero_atBot_one_atTop`, `not_exists_taxis_decreasing_front_zero_to_one`,
  `taxisEffectiveDiffusivity`, `IsTaxisPhasePlaneODE`, `isTaxisPhasePlaneODE_zero_iff`,
  `isTaxisTravellingWaveODE_comp_iff`, `IsTaxisPhasePlaneODE.isScalarPhasePlaneODE`: refutation of
  the swapped asymptotic boundary display `u₁(-∞) = 0, u₁(+∞) = 1` for monotonically decreasing
  fronts, phase-plane coordinate reduction along strictly decreasing fronts connecting
  `u₁(-∞) = 1` to `u₁(+∞) = 0`, and reduction to `IsScalarPhasePlaneODE` with effective
  diffusivity `D(u₁, u₂(u₁)) - χ(u₁, u₂(u₁)) u₂'(u₁)`.
- `taxisSpeedBoundQuotient`, `taxisSpeedBoundQuotient_eq_scalarSpeedBoundQuotient`,
  `taxisSpeedBoundQuotient_le_half_sq_speed`, `taxisOptimalSlope`,
  `taxisOptimalSlope_attainingTestFunction`,
  `taxisSpeedBoundQuotient_attainingTestFunction_eq_half_sq_speed`, `taxis_ode_constraint_iff`,
  `taxis_ode_constraint_solved_iff`, `taxis_ode_constraint_powerRatioTest_eq`,
  `taxis_ode_constraint_powerRatioTest_iff`, `taxis_travellingWave_benchmark`: variational lower
  bound on `1 / 2 * c ^ 2`, pointwise optimal slope and exact attainment, phase-plane secondary-cue
  ODE constraint and its explicit algebraic resolution for `du₂ / du₁` (including specialization to
  the power-ratio test family), and a non-degenerate chemotactic (`χ > 0`) travelling-wave
  benchmark.

## Source correspondence

- `\label{eq: reaction diffusion two species a_chem}`, and moving-frame ODEs (lines 842–869):
  `IsTaxisRDSolution`, `isTaxisRDSolution_zero_iff`, `IsTaxisTravellingWaveODE`,
  `isTaxisTravellingWaveODE_zero_iff`, `IsTaxisTravellingWaveODE.deriv_u₂_eq`,
  `IsTaxisTravellingWaveODE.isTaxisRDSolution`, `isTaxisRDSolution_travellingWave_iff`.
- Boundary conditions and phase-plane reduction (lines 850–870):
  `not_antitone_tendsto_zero_atBot_one_atTop`, `not_exists_taxis_decreasing_front_zero_to_one`,
  `taxisEffectiveDiffusivity`, `IsTaxisPhasePlaneODE`, `isTaxisTravellingWaveODE_comp_iff`,
  `IsTaxisPhasePlaneODE.isScalarPhasePlaneODE`.
- Variational inequality and `\label{eq: ode constraint_chem}` (lines 871–880):
  `taxisSpeedBoundQuotient`, `taxisSpeedBoundQuotient_le_half_sq_speed`, `taxisOptimalSlope`,
  `taxisSpeedBoundQuotient_attainingTestFunction_eq_half_sq_speed`, `taxis_ode_constraint_iff`,
  `taxis_ode_constraint_solved_iff`, `taxis_ode_constraint_powerRatioTest_iff`,
  `taxis_travellingWave_benchmark`.

## Formalization Notes

- **README.md#formalization-notes Item 10 (boundary displays on lines 851–854 and 859–862 of
  `arXiv:2603.17601v1`)**:
  `main.tex` writes `ρ₁(x, t) → 0` as `x → -∞`, `ρ₁(x, t) → 1` as
  `x → +∞` and `u₁(z) → 0` as `z → -∞`, `u₁(z) → 1` as `z → +∞`, whereas lines 857 and 865–866
  specify a monotonically decreasing profile `u₁` with `du₁ / dz = -v` (`v ≥ 0`). These conditions
  are mutually inconsistent, as proved in `not_antitone_tendsto_zero_atBot_one_atTop` and
  `not_exists_taxis_decreasing_front_zero_to_one`; consistent with Section 2 (lines 278–281) and
  Subsections 4.1–4.2, a decreasing front satisfies `u₁(-∞) = 1` and `u₁(+∞) = 0`, under which the
  phase-plane reduction and variational bound hold (`isTaxisTravellingWaveODE_comp_iff`,
  `taxisSpeedBoundQuotient_le_half_sq_speed`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2603_17601

/-! ### 1. Spatial-temporal taxis PDE and moving-frame travelling-wave ODE -/

section TaxisEquations

/-- Classical solution predicate on `x ∈ ℝ, t ≥ 0` for the two-species reaction–diffusion-taxis
system `∂_t ρ₁ = ∂_x (D(ρ₁, ρ₂) ∂_x ρ₁ - χ(ρ₁, ρ₂) ∂_x ρ₂) + f(ρ₁, ρ₂)` and
`∂_t ρ₂ = g(ρ₁, ρ₂)`, with explicit differentiability guards on every spatial and temporal
derivative. -/
def IsTaxisRDSolution (D χ f g : ℝ → ℝ → ℝ) (ρ₁ ρ₂ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, 0 ≤ t →
    DifferentiableAt ℝ (fun s ↦ ρ₁ x s) t ∧
    DifferentiableAt ℝ (fun y ↦ ρ₁ y t) x ∧
    DifferentiableAt ℝ (fun y ↦ ρ₂ y t) x ∧
    DifferentiableAt ℝ (fun y ↦
      D (ρ₁ y t) (ρ₂ y t) * deriv (fun y' ↦ ρ₁ y' t) y -
        χ (ρ₁ y t) (ρ₂ y t) * deriv (fun y' ↦ ρ₂ y' t) y) x ∧
    DifferentiableAt ℝ (fun s ↦ ρ₂ x s) t ∧
    deriv (fun s ↦ ρ₁ x s) t =
      deriv (fun y ↦
        D (ρ₁ y t) (ρ₂ y t) * deriv (fun y' ↦ ρ₁ y' t) y -
          χ (ρ₁ y t) (ρ₂ y t) * deriv (fun y' ↦ ρ₂ y' t) y) x +
        f (ρ₁ x t) (ρ₂ x t) ∧
    deriv (fun s ↦ ρ₂ x s) t = g (ρ₁ x t) (ρ₂ x t)

/-- Definitional unfolding of `IsTaxisRDSolution`. -/
theorem isTaxisRDSolution_def (D χ f g : ℝ → ℝ → ℝ) (ρ₁ ρ₂ : ℝ → ℝ → ℝ) :
    IsTaxisRDSolution D χ f g ρ₁ ρ₂ =
      ∀ x t : ℝ, 0 ≤ t →
        DifferentiableAt ℝ (fun s ↦ ρ₁ x s) t ∧
        DifferentiableAt ℝ (fun y ↦ ρ₁ y t) x ∧
        DifferentiableAt ℝ (fun y ↦ ρ₂ y t) x ∧
        DifferentiableAt ℝ (fun y ↦
          D (ρ₁ y t) (ρ₂ y t) * deriv (fun y' ↦ ρ₁ y' t) y -
            χ (ρ₁ y t) (ρ₂ y t) * deriv (fun y' ↦ ρ₂ y' t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ ρ₂ x s) t ∧
        deriv (fun s ↦ ρ₁ x s) t =
          deriv (fun y ↦
            D (ρ₁ y t) (ρ₂ y t) * deriv (fun y' ↦ ρ₁ y' t) y -
              χ (ρ₁ y t) (ρ₂ y t) * deriv (fun y' ↦ ρ₂ y' t) y) x +
            f (ρ₁ x t) (ρ₂ x t) ∧
        deriv (fun s ↦ ρ₂ x s) t = g (ρ₁ x t) (ρ₂ x t) :=
  rfl

@[simp, grind =]
theorem isTaxisRDSolution_iff {D χ f g : ℝ → ℝ → ℝ} {ρ₁ ρ₂ : ℝ → ℝ → ℝ} :
    IsTaxisRDSolution D χ f g ρ₁ ρ₂ ↔
      ∀ x t : ℝ, 0 ≤ t →
        DifferentiableAt ℝ (fun s ↦ ρ₁ x s) t ∧
        DifferentiableAt ℝ (fun y ↦ ρ₁ y t) x ∧
        DifferentiableAt ℝ (fun y ↦ ρ₂ y t) x ∧
        DifferentiableAt ℝ (fun y ↦
          D (ρ₁ y t) (ρ₂ y t) * deriv (fun y' ↦ ρ₁ y' t) y -
            χ (ρ₁ y t) (ρ₂ y t) * deriv (fun y' ↦ ρ₂ y' t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ ρ₂ x s) t ∧
        deriv (fun s ↦ ρ₁ x s) t =
          deriv (fun y ↦
            D (ρ₁ y t) (ρ₂ y t) * deriv (fun y' ↦ ρ₁ y' t) y -
              χ (ρ₁ y t) (ρ₂ y t) * deriv (fun y' ↦ ρ₂ y' t) y) x +
            f (ρ₁ x t) (ρ₂ x t) ∧
        deriv (fun s ↦ ρ₂ x s) t = g (ρ₁ x t) (ρ₂ x t) :=
  Iff.rfl

/-- At zero tactic sensitivity `χ = 0`, every solution of `IsTaxisRDSolution` solves
`IsMultispeciesRDSolution` with scalar secondary state `E = ℝ`. -/
theorem IsTaxisRDSolution.isMultispeciesRDSolution_zero
    {D f g : ℝ → ℝ → ℝ} {ρ₁ ρ₂ : ℝ → ℝ → ℝ}
    (h : IsTaxisRDSolution D 0 f g ρ₁ ρ₂) :
    IsMultispeciesRDSolution D f g ρ₁ ρ₂ := by
  intro x t ht
  obtain ⟨hρ₁_t, hρ₁_x, _, hflux, hρ₂_t, hpde₁, hpde₂⟩ := h x t ht
  simp only [Pi.zero_apply, zero_mul, sub_zero] at hflux hpde₁
  exact ⟨hρ₁_t, hρ₁_x, hflux, hρ₂_t, hpde₁, hpde₂⟩

/-- Exact equivalence at `χ = 0` between `IsTaxisRDSolution` and `IsMultispeciesRDSolution`
together with spatial differentiability of `ρ₂`. -/
theorem isTaxisRDSolution_zero_iff {D f g : ℝ → ℝ → ℝ} {ρ₁ ρ₂ : ℝ → ℝ → ℝ} :
    IsTaxisRDSolution D 0 f g ρ₁ ρ₂ ↔
      IsMultispeciesRDSolution D f g ρ₁ ρ₂ ∧
        ∀ x t : ℝ, 0 ≤ t → DifferentiableAt ℝ (fun y ↦ ρ₂ y t) x := by
  refine ⟨fun h ↦ ⟨h.isMultispeciesRDSolution_zero, fun x t ht ↦ (h x t ht).2.2.1⟩, ?_⟩
  rintro ⟨hms, hρ₂_x⟩ x t ht
  obtain ⟨hρ₁_t, hρ₁_x, hflux, hρ₂_t, hpde₁, hpde₂⟩ := hms x t ht
  refine ⟨hρ₁_t, hρ₁_x, hρ₂_x x t ht, ?_, hρ₂_t, ?_, hpde₂⟩
  · simpa only [Pi.zero_apply, zero_mul, sub_zero] using hflux
  · simpa only [Pi.zero_apply, zero_mul, sub_zero] using hpde₁

/-- Moving-frame travelling-wave ODE system in `z = x - c * t` with primary slope variable
`v = -du₁ / dz`: `u₁' = -v`, `(D(u₁, u₂) v + χ(u₁, u₂) u₂')' = f(u₁, u₂) - c * v`, and
`c * u₂' = -g(u₁, u₂)`. -/
def IsTaxisTravellingWaveODE (c : ℝ) (D χ f g : ℝ → ℝ → ℝ) (u₁ v u₂ : ℝ → ℝ) : Prop :=
  ∀ z : ℝ,
    HasDerivAt u₁ (-v z) z ∧
    DifferentiableAt ℝ u₂ z ∧
    HasDerivAt (fun ξ ↦ D (u₁ ξ) (u₂ ξ) * v ξ + χ (u₁ ξ) (u₂ ξ) * deriv u₂ ξ)
      (f (u₁ z) (u₂ z) - c * v z) z ∧
    c * deriv u₂ z = -g (u₁ z) (u₂ z)

/-- Definitional unfolding of `IsTaxisTravellingWaveODE`. -/
theorem isTaxisTravellingWaveODE_def (c : ℝ) (D χ f g : ℝ → ℝ → ℝ) (u₁ v u₂ : ℝ → ℝ) :
    IsTaxisTravellingWaveODE c D χ f g u₁ v u₂ =
      ∀ z : ℝ,
        HasDerivAt u₁ (-v z) z ∧
        DifferentiableAt ℝ u₂ z ∧
        HasDerivAt (fun ξ ↦ D (u₁ ξ) (u₂ ξ) * v ξ + χ (u₁ ξ) (u₂ ξ) * deriv u₂ ξ)
          (f (u₁ z) (u₂ z) - c * v z) z ∧
        c * deriv u₂ z = -g (u₁ z) (u₂ z) :=
  rfl

@[simp, grind =]
theorem isTaxisTravellingWaveODE_iff {c : ℝ} {D χ f g : ℝ → ℝ → ℝ} {u₁ v u₂ : ℝ → ℝ} :
    IsTaxisTravellingWaveODE c D χ f g u₁ v u₂ ↔
      ∀ z : ℝ,
        HasDerivAt u₁ (-v z) z ∧
        DifferentiableAt ℝ u₂ z ∧
        HasDerivAt (fun ξ ↦ D (u₁ ξ) (u₂ ξ) * v ξ + χ (u₁ ξ) (u₂ ξ) * deriv u₂ ξ)
          (f (u₁ z) (u₂ z) - c * v z) z ∧
        c * deriv u₂ z = -g (u₁ z) (u₂ z) :=
  Iff.rfl

/-- At `χ = 0`, `IsTaxisTravellingWaveODE` is equivalent to `IsMultispeciesTravellingWaveODE` with
scalar secondary state `E = ℝ`. -/
theorem isTaxisTravellingWaveODE_zero_iff
    {c : ℝ} {D f g : ℝ → ℝ → ℝ} {u₁ v u₂ : ℝ → ℝ} :
    IsTaxisTravellingWaveODE c D 0 f g u₁ v u₂ ↔
      IsMultispeciesTravellingWaveODE c D f g u₁ v u₂ := by
  rw [isTaxisTravellingWaveODE_iff, isMultispeciesTravellingWaveODE_iff]
  refine forall_congr' fun z ↦ ?_
  simp only [Pi.zero_apply, zero_mul, add_zero, smul_eq_mul]
  have hrew : f (u₁ z) (u₂ z) - c * v z = -c * v z + f (u₁ z) (u₂ z) := by ring
  rw [hrew]
  tauto

/-- For nonzero wave speed `c ≠ 0`, any solution of `IsTaxisTravellingWaveODE` satisfies the
divided moving-frame secondary-cue equation `deriv u₂ z = -(1 / c) * g (u₁ z) (u₂ z)`. -/
theorem IsTaxisTravellingWaveODE.deriv_u₂_eq
    {c : ℝ} {D χ f g : ℝ → ℝ → ℝ} {u₁ v u₂ : ℝ → ℝ}
    (htw : IsTaxisTravellingWaveODE c D χ f g u₁ v u₂) (hc : c ≠ 0) (z : ℝ) :
    deriv u₂ z = -(1 / c) * g (u₁ z) (u₂ z) := by
  have hode := (htw z).2.2.2
  field_simp [hc]
  linarith

/-- Every solution `(u₁, v, u₂)` of `IsTaxisTravellingWaveODE` at speed `c : ℝ` generates a
classical travelling-wave solution `ρᵢ(x, t) = uᵢ(x - c * t)` of `IsTaxisRDSolution`. -/
theorem IsTaxisTravellingWaveODE.isTaxisRDSolution
    {c : ℝ} {D χ f g : ℝ → ℝ → ℝ} {u₁ v u₂ : ℝ → ℝ}
    (htw : IsTaxisTravellingWaveODE c D χ f g u₁ v u₂) :
    IsTaxisRDSolution D χ f g (fun x t ↦ u₁ (x - c * t)) (fun x t ↦ u₂ (x - c * t)) := by
  rintro x t -
  have h_time_arg : HasDerivAt (fun s ↦ x - c * s) (-c) t := by
    refine (((hasDerivAt_id t).const_mul c).const_sub x).congr_deriv ?_
    ring
  have h_space_arg : ∀ y : ℝ, HasDerivAt (fun y' ↦ y' - c * t) 1 y :=
    fun y ↦ (hasDerivAt_id y).sub_const (c * t)
  obtain ⟨hu₁_z, hu₂_diff_z, hflux_z, hu₂_ode_z⟩ := htw (x - c * t)
  have hu₁_t : HasDerivAt (fun s ↦ u₁ (x - c * s)) (c * v (x - c * t)) t := by
    refine ((hu₁_z.comp t h_time_arg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  have hu₁_x_all : ∀ y : ℝ, HasDerivAt (fun y' ↦ u₁ (y' - c * t)) (-v (y - c * t)) y := fun y ↦ by
    refine (((htw (y - c * t)).1.comp y (h_space_arg y)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  have hu₂_x_all : ∀ y : ℝ, HasDerivAt (fun y' ↦ u₂ (y' - c * t)) (deriv u₂ (y - c * t)) y :=
    fun y ↦ by
      refine (((htw (y - c * t)).2.1.hasDerivAt.comp y (h_space_arg y)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ring
  have hflux_x : HasDerivAt (fun y ↦
      D (u₁ (y - c * t)) (u₂ (y - c * t)) * deriv (fun y' ↦ u₁ (y' - c * t)) y -
        χ (u₁ (y - c * t)) (u₂ (y - c * t)) * deriv (fun y' ↦ u₂ (y' - c * t)) y)
      (c * v (x - c * t) - f (u₁ (x - c * t)) (u₂ (x - c * t))) x := by
    have hcomp := (hflux_z.comp x (h_space_arg x)).neg
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · dsimp
      rw [(hu₁_x_all y).deriv, (hu₂_x_all y).deriv]
      ring
    · ring
  have hu₂_t : HasDerivAt (fun s ↦ u₂ (x - c * s)) (g (u₁ (x - c * t)) (u₂ (x - c * t))) t := by
    refine ((hu₂_diff_z.hasDerivAt.comp t h_time_arg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    linarith
  refine ⟨hu₁_t.differentiableAt, (hu₁_x_all x).differentiableAt,
    (hu₂_x_all x).differentiableAt, hflux_x.differentiableAt, hu₂_t.differentiableAt, ?_,
    hu₂_t.deriv⟩
  rw [hu₁_t.deriv, hflux_x.deriv]
  ring

/-- The travelling-wave ansatz `ρᵢ(x, t) = uᵢ(x - c * t)` solves `IsTaxisRDSolution` if and only
if `(u₁, -deriv u₁, u₂)` solves `IsTaxisTravellingWaveODE`. -/
theorem isTaxisRDSolution_travellingWave_iff
    {c : ℝ} {D χ f g : ℝ → ℝ → ℝ} {u₁ u₂ : ℝ → ℝ} :
    IsTaxisRDSolution D χ f g (fun x t ↦ u₁ (x - c * t)) (fun x t ↦ u₂ (x - c * t)) ↔
      IsTaxisTravellingWaveODE c D χ f g u₁ (fun z ↦ -deriv u₁ z) u₂ := by
  refine ⟨fun hpde z ↦ ?_, fun htw ↦ htw.isTaxisRDSolution⟩
  obtain ⟨_, hu₁_diff_0, hu₂_diff_0, hflux_diff_0, _, hpde_1, hpde_2⟩ := hpde z 0 le_rfl
  have hz0 : z - c * 0 = z := by ring
  have hu₁_eq : (fun y ↦ u₁ (y - c * 0)) = u₁ := by ext y; simp
  have hu₂_eq : (fun y ↦ u₂ (y - c * 0)) = u₂ := by ext y; simp
  rw [hu₁_eq] at hu₁_diff_0
  rw [hu₂_eq] at hu₂_diff_0
  have hflux_0_eq : (fun y ↦
      D (u₁ (y - c * 0)) (u₂ (y - c * 0)) * deriv (fun y' ↦ u₁ (y' - c * 0)) y -
        χ (u₁ (y - c * 0)) (u₂ (y - c * 0)) * deriv (fun y' ↦ u₂ (y' - c * 0)) y) =
      fun y ↦ -(D (u₁ y) (u₂ y) * (-deriv u₁ y) + χ (u₁ y) (u₂ y) * deriv u₂ y) := by
    ext y; simp; ring
  rw [hflux_0_eq] at hflux_diff_0 hpde_1
  have h_time_0 : HasDerivAt (fun s ↦ z - c * s) (-c) 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).const_mul c).const_sub z).congr_deriv ?_
    ring
  have hu₁_z0 : HasDerivAt u₁ (deriv u₁ z) (z - c * 0) := by
    rw [hz0]; exact hu₁_diff_0.hasDerivAt
  have hu₁_t0 : HasDerivAt (fun s ↦ u₁ (z - c * s)) (deriv u₁ z * (-c)) 0 :=
    (hu₁_z0.comp 0 h_time_0).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hu₂_z0 : HasDerivAt u₂ (deriv u₂ z) (z - c * 0) := by
    rw [hz0]; exact hu₂_diff_0.hasDerivAt
  have hu₂_t0 : HasDerivAt (fun s ↦ u₂ (z - c * s)) (deriv u₂ z * (-c)) 0 :=
    (hu₂_z0.comp 0 h_time_0).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hflux_deriv : HasDerivAt
      (fun ξ ↦ D (u₁ ξ) (u₂ ξ) * -deriv u₁ ξ + χ (u₁ ξ) (u₂ ξ) * deriv u₂ ξ)
      (f (u₁ z) (u₂ z) - c * -deriv u₁ z) z := by
    have hd : DifferentiableAt ℝ
        (fun ξ ↦ D (u₁ ξ) (u₂ ξ) * -deriv u₁ ξ + χ (u₁ ξ) (u₂ ξ) * deriv u₂ ξ) z :=
      hflux_diff_0.neg.congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ by dsimp; ring)
    refine hd.hasDerivAt.congr_deriv ?_
    rw [hu₁_t0.deriv, deriv.fun_neg] at hpde_1
    simp only [mul_zero, sub_zero] at hpde_1
    linarith
  refine ⟨?_, hu₂_diff_0, hflux_deriv, ?_⟩
  · simpa only [neg_neg] using hu₁_diff_0.hasDerivAt
  · dsimp only at hpde_2
    rw [hu₂_t0.deriv, hz0] at hpde_2
    linarith

end TaxisEquations

/-! ### 2. Swapped boundary-condition refutation and phase-plane reduction -/

section PhasePlaneTaxis

/-- No monotonically decreasing profile `u₁ : ℝ → ℝ` can tend to `0` at `-∞` and to `1` at
`+∞`. -/
theorem not_antitone_tendsto_zero_atBot_one_atTop {u₁ : ℝ → ℝ} :
    ¬ (Antitone u₁ ∧ Tendsto u₁ atBot (𝓝 (0 : ℝ)) ∧ Tendsto u₁ atTop (𝓝 (1 : ℝ))) := by
  rintro ⟨hanti, hbot, htop⟩
  have hle0 : u₁ 0 ≤ 0 :=
    ge_of_tendsto hbot ((eventually_le_atBot (0 : ℝ)).mono fun z hz ↦ hanti hz)
  have hge1 : 1 ≤ u₁ 0 :=
    le_of_tendsto htop ((eventually_ge_atTop (0 : ℝ)).mono fun z hz ↦ hanti hz)
  linarith

/-- No differentiable front `u₁ : ℝ → ℝ` satisfying `u₁' = -v` with nonnegative slope `0 ≤ v` can
connect `u₁(-∞) = 0` to `u₁(+∞) = 1`; decreasing fronts instead connect `u₁(-∞) = 1` to
`u₁(+∞) = 0`. -/
theorem not_exists_taxis_decreasing_front_zero_to_one :
    ¬ ∃ u₁ v : ℝ → ℝ,
      (∀ z : ℝ, HasDerivAt u₁ (-v z) z ∧ 0 ≤ v z) ∧
      Tendsto u₁ atBot (𝓝 (0 : ℝ)) ∧
      Tendsto u₁ atTop (𝓝 (1 : ℝ)) := by
  rintro ⟨u₁, v, hderiv, hbot, htop⟩
  have hanti : Antitone u₁ :=
    antitone_of_deriv_nonpos (fun z ↦ (hderiv z).1.differentiableAt) fun z ↦ by
      rw [(hderiv z).1.deriv]
      linarith [(hderiv z).2]
  exact not_antitone_tendsto_zero_atBot_one_atTop ⟨hanti, hbot, htop⟩

/-- Effective phase-plane diffusivity `D(u₁, u₂(u₁)) - χ(u₁, u₂(u₁)) * u₂'(u₁)` governing a
motile population undergoing nonlinear diffusion `D` and taxis `χ` along a phase-plane cue profile
`u₂(u₁)`. -/
noncomputable def taxisEffectiveDiffusivity
    (D χ : ℝ → ℝ → ℝ) (u₂ : ℝ → ℝ) (u₁ : ℝ) : ℝ :=
  D u₁ (u₂ u₁) - χ u₁ (u₂ u₁) * deriv u₂ u₁

/-- Definitional unfolding of `taxisEffectiveDiffusivity`. -/
theorem taxisEffectiveDiffusivity_def
    (D χ : ℝ → ℝ → ℝ) (u₂ : ℝ → ℝ) (u₁ : ℝ) :
    taxisEffectiveDiffusivity D χ u₂ u₁ = D u₁ (u₂ u₁) - χ u₁ (u₂ u₁) * deriv u₂ u₁ :=
  rfl

@[simp, grind =]
theorem taxisEffectiveDiffusivity_apply
    (D χ : ℝ → ℝ → ℝ) (u₂ : ℝ → ℝ) (u₁ : ℝ) :
    taxisEffectiveDiffusivity D χ u₂ u₁ = D u₁ (u₂ u₁) - χ u₁ (u₂ u₁) * deriv u₂ u₁ :=
  rfl

/-- At zero tactic sensitivity `χ = 0`, `taxisEffectiveDiffusivity` reduces to `D u₁ (u₂ u₁)`. -/
theorem taxisEffectiveDiffusivity_zero
    (D : ℝ → ℝ → ℝ) (u₂ : ℝ → ℝ) (u₁ : ℝ) :
    taxisEffectiveDiffusivity D 0 u₂ u₁ = D u₁ (u₂ u₁) := by
  simp

/-- Phase-plane ODE system on `u₁ ∈ (0, 1)` for a decreasing taxis travelling wave with positive
slope `v(u₁) > 0` and secondary-cue profile `u₂(u₁)`:
`v(u₁) * (taxisEffectiveDiffusivity D χ u₂ u₁ * v(u₁))' = c * v(u₁) - f(u₁, u₂(u₁))` and
`c * v(u₁) * u₂'(u₁) = g(u₁, u₂(u₁))`. -/
def IsTaxisPhasePlaneODE (c : ℝ) (D χ f g : ℝ → ℝ → ℝ) (v u₂ : ℝ → ℝ) : Prop :=
  ∀ u₁ ∈ Ioo (0 : ℝ) 1,
    0 < v u₁ ∧
    DifferentiableAt ℝ u₂ u₁ ∧
    DifferentiableAt ℝ (fun q ↦ taxisEffectiveDiffusivity D χ u₂ q * v q) u₁ ∧
    v u₁ * deriv (fun q ↦ taxisEffectiveDiffusivity D χ u₂ q * v q) u₁ =
      c * v u₁ - f u₁ (u₂ u₁) ∧
    c * v u₁ * deriv u₂ u₁ = g u₁ (u₂ u₁)

/-- Definitional unfolding of `IsTaxisPhasePlaneODE`. -/
theorem isTaxisPhasePlaneODE_def (c : ℝ) (D χ f g : ℝ → ℝ → ℝ) (v u₂ : ℝ → ℝ) :
    IsTaxisPhasePlaneODE c D χ f g v u₂ =
      ∀ u₁ ∈ Ioo (0 : ℝ) 1,
        0 < v u₁ ∧
        DifferentiableAt ℝ u₂ u₁ ∧
        DifferentiableAt ℝ (fun q ↦ taxisEffectiveDiffusivity D χ u₂ q * v q) u₁ ∧
        v u₁ * deriv (fun q ↦ taxisEffectiveDiffusivity D χ u₂ q * v q) u₁ =
          c * v u₁ - f u₁ (u₂ u₁) ∧
        c * v u₁ * deriv u₂ u₁ = g u₁ (u₂ u₁) :=
  rfl

@[simp, grind =]
theorem isTaxisPhasePlaneODE_iff {c : ℝ} {D χ f g : ℝ → ℝ → ℝ} {v u₂ : ℝ → ℝ} :
    IsTaxisPhasePlaneODE c D χ f g v u₂ ↔
      ∀ u₁ ∈ Ioo (0 : ℝ) 1,
        0 < v u₁ ∧
        DifferentiableAt ℝ u₂ u₁ ∧
        DifferentiableAt ℝ (fun q ↦ taxisEffectiveDiffusivity D χ u₂ q * v q) u₁ ∧
        v u₁ * deriv (fun q ↦ taxisEffectiveDiffusivity D χ u₂ q * v q) u₁ =
          c * v u₁ - f u₁ (u₂ u₁) ∧
        c * v u₁ * deriv u₂ u₁ = g u₁ (u₂ u₁) :=
  Iff.rfl

/-- At `χ = 0`, `IsTaxisPhasePlaneODE` is equivalent to positivity `0 < v` on `(0, 1)` together
with `IsMultispeciesPhasePlaneODE` on scalar secondary state `E = ℝ`. -/
theorem isTaxisPhasePlaneODE_zero_iff
    {c : ℝ} {D f g : ℝ → ℝ → ℝ} {v u₂ : ℝ → ℝ} :
    IsTaxisPhasePlaneODE c D 0 f g v u₂ ↔
      (∀ u₁ ∈ Ioo (0 : ℝ) 1, 0 < v u₁) ∧ IsMultispeciesPhasePlaneODE c D f g v u₂ := by
  rw [isTaxisPhasePlaneODE_iff, isMultispeciesPhasePlaneODE_iff]
  simp only [taxisEffectiveDiffusivity_apply, Pi.zero_apply, zero_mul, sub_zero, smul_eq_mul]
  constructor
  · intro h
    exact ⟨fun q hq ↦ (h q hq).1, fun q hq ↦
      ⟨(h q hq).2.2.1, (h q hq).2.2.2.1, (h q hq).2.1, (h q hq).2.2.2.2⟩⟩
  · rintro ⟨hv, hms⟩ q hq
    obtain ⟨hflux_d, hflux_eq, hu₂_d, hu₂_eq⟩ := hms q hq
    exact ⟨hv q hq, hu₂_d, hflux_d, hflux_eq, hu₂_eq⟩

/-- Along any decreasing front `u₁ : ℝ → ℝ` with `u₁(-∞) = 1`, `u₁(+∞) = 0`, `u₁'(z) = -v(u₁(z))`,
and `0 < v(u₁(z))`, the moving-frame system `IsTaxisTravellingWaveODE` for
`(u₁, v ∘ u₁, u₂ ∘ u₁)` is equivalent to `IsTaxisPhasePlaneODE` for `(v, u₂)` on `(0, 1)`. -/
theorem isTaxisTravellingWaveODE_comp_iff
    {c : ℝ} {D χ f g : ℝ → ℝ → ℝ} {u₁ v u₂ : ℝ → ℝ}
    (hu₁_deriv : ∀ z : ℝ, HasDerivAt u₁ (-v (u₁ z)) z)
    (hv_front : ∀ z : ℝ, 0 < v (u₁ z))
    (hu₁_bot : Tendsto u₁ atBot (𝓝 1))
    (hu₁_top : Tendsto u₁ atTop (𝓝 0)) :
    IsTaxisTravellingWaveODE c D χ f g u₁ (fun z ↦ v (u₁ z)) (fun z ↦ u₂ (u₁ z)) ↔
      IsTaxisPhasePlaneODE c D χ f g v u₂ := by
  have hu₁_cont : Continuous u₁ :=
    continuous_iff_continuousAt.mpr fun z ↦ (hu₁_deriv z).continuousAt
  have hanti : StrictAnti u₁ := strictAnti_of_deriv_neg fun z ↦ by
    rw [(hu₁_deriv z).deriv]
    linarith [hv_front z]
  have hu₁_range : Set.range u₁ = Ioo (0 : ℝ) 1 :=
    range_eq_Ioo_of_strictAnti_tendsto hu₁_cont hanti hu₁_bot hu₁_top
  have hv_pos : ∀ q ∈ Ioo (0 : ℝ) 1, 0 < v q := by
    intro q hq
    obtain ⟨z, rfl⟩ := hu₁_range.symm ▸ hq
    exact hv_front z
  refine ⟨fun htw q hq ↦ ?_, fun hpp z ↦ ?_⟩
  · classical
    let inv := Function.invFun u₁
    have hright : ∀ y ∈ Ioo (0 : ℝ) 1, u₁ (inv y) = y := fun y hy ↦ by
      have hex : ∃ a, u₁ a = y := by rwa [← Set.mem_range, hu₁_range]
      exact Function.invFun_eq hex
    have hinv_deriv_at : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt inv (-v y)⁻¹ y := fun y hy ↦ by
      have hcont_inv : ContinuousAt inv y := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hlt₁ : u₁ (inv y + ε / 2) < y :=
          calc u₁ (inv y + ε / 2) < u₁ (inv y) := hanti (by linarith)
            _ = y := hright y hy
        have hlt₂ : y < u₁ (inv y - ε / 2) :=
          calc y = u₁ (inv y) := (hright y hy).symm
            _ < u₁ (inv y - ε / 2) := hanti (by linarith)
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
          (Filter.inter_mem (Ioo_mem_nhds hlt₁ hlt₂) (Ioo_mem_nhds hy.1 hy.2))
        refine ⟨δ, hδ_pos, fun {w} hw_dist ↦ ?_⟩
        obtain ⟨⟨hw_lo, hw_hi⟩, hw_Ioo⟩ := hδ_sub hw_dist
        rw [← hright w hw_Ioo] at hw_lo hw_hi
        have hz₁ : inv w < inv y + ε / 2 := hanti.lt_iff_gt.mp hw_lo
        have hz₂ : inv y - ε / 2 < inv w := hanti.lt_iff_gt.mp hw_hi
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hvy_ne : -v y ≠ 0 := ne_of_lt (neg_lt_zero.mpr (hv_pos y hy))
      have hfg_ev : ∀ᶠ w in 𝓝 y, u₁ (inv w) = w :=
        Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) hright
      have hderiv_at_invy : HasDerivAt u₁ (-v y) (inv y) := by
        simpa only [hright y hy] using hu₁_deriv (inv y)
      exact hderiv_at_invy.of_local_left_inverse hcont_inv hvy_ne hfg_ev
    have hu₂_diff_on : ∀ y ∈ Ioo (0 : ℝ) 1,
        HasDerivAt u₂ (deriv (fun ζ ↦ u₂ (u₁ ζ)) (inv y) * (-v y)⁻¹) y := fun y hy ↦ by
      have hfg_ev : ∀ᶠ w in 𝓝 y, u₁ (inv w) = w :=
        Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) hright
      exact (((htw (inv y)).2.1.hasDerivAt.comp y (hinv_deriv_at y hy)).congr_of_eventuallyEq
        (hfg_ev.mono fun w hw ↦ by dsimp; rw [hw]))
    have hu₂_comp_deriv : ∀ ξ : ℝ,
        deriv (fun ζ ↦ u₂ (u₁ ζ)) ξ = -deriv u₂ (u₁ ξ) * v (u₁ ξ) := fun ξ ↦ by
      have hξ_mem : u₁ ξ ∈ Ioo (0 : ℝ) 1 := hu₁_range ▸ mem_range_self ξ
      have hcomp :=
        ((hu₂_diff_on (u₁ ξ) hξ_mem).differentiableAt.hasDerivAt.comp ξ (hu₁_deriv ξ)).deriv
      dsimp only [Function.comp_def] at hcomp
      rw [hcomp]
      ring
    obtain ⟨_, _, hflux_tw, hu₂_ode⟩ := htw (inv q)
    dsimp only at hflux_tw hu₂_ode
    rw [hright q hq] at hflux_tw hu₂_ode
    have hfg_ev_q : ∀ᶠ y in 𝓝 q, u₁ (inv y) = y :=
      Filter.mem_of_superset (Ioo_mem_nhds hq.1 hq.2) hright
    have hflux_pp : HasDerivAt (fun r ↦ taxisEffectiveDiffusivity D χ u₂ r * v r)
        ((f q (u₂ q) - c * v q) * (-v q)⁻¹) q := by
      refine (hflux_tw.comp q (hinv_deriv_at q hq)).congr_of_eventuallyEq
        (hfg_ev_q.mono fun y hy ↦ ?_)
      dsimp only [Function.comp_def, taxisEffectiveDiffusivity_apply]
      rw [hu₂_comp_deriv (inv y), hy]
      ring
    have hvq_ne : v q ≠ 0 := (hv_pos q hq).ne'
    refine ⟨hv_pos q hq, (hu₂_diff_on q hq).differentiableAt, hflux_pp.differentiableAt, ?_, ?_⟩
    · rw [hflux_pp.deriv]
      field_simp [hvq_ne]
      ring
    · rw [(hu₂_diff_on q hq).deriv]
      have hmul : c * v q * (deriv (fun ζ ↦ u₂ (u₁ ζ)) (inv q) * (-v q)⁻¹) =
          -(c * deriv (fun ζ ↦ u₂ (u₁ ζ)) (inv q)) := by
        field_simp [hvq_ne]
      rw [hmul, hu₂_ode, neg_neg]
  · have hu₂_comp_all : ∀ ξ : ℝ,
        HasDerivAt (fun ζ ↦ u₂ (u₁ ζ)) (-deriv u₂ (u₁ ξ) * v (u₁ ξ)) ξ := fun ξ ↦ by
      have hξ_mem : u₁ ξ ∈ Ioo (0 : ℝ) 1 := hu₁_range ▸ mem_range_self ξ
      refine (((hpp (u₁ ξ) hξ_mem).2.1.hasDerivAt.comp ξ (hu₁_deriv ξ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ring
    have hz_mem : u₁ z ∈ Ioo (0 : ℝ) 1 := hu₁_range ▸ mem_range_self z
    obtain ⟨_, _, hflux_diff, hflux_ode, hu₂_ode⟩ := hpp (u₁ z) hz_mem
    have hflux_tw : HasDerivAt
        (fun ξ ↦ D (u₁ ξ) (u₂ (u₁ ξ)) * v (u₁ ξ) +
          χ (u₁ ξ) (u₂ (u₁ ξ)) * deriv (fun ζ ↦ u₂ (u₁ ζ)) ξ)
        (f (u₁ z) (u₂ (u₁ z)) - c * v (u₁ z)) z := by
      have hcomp := hflux_diff.hasDerivAt.comp z (hu₁_deriv z)
      refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_)).congr_deriv ?_
      · dsimp only [Function.comp_def, taxisEffectiveDiffusivity_apply]
        rw [(hu₂_comp_all ξ).deriv]
        ring
      · linarith
    refine ⟨hu₁_deriv z, (hu₂_comp_all z).differentiableAt, hflux_tw, ?_⟩
    rw [(hu₂_comp_all z).deriv]
    linarith

/-- Every solution `(v, u₂)` of `IsTaxisPhasePlaneODE` satisfies `IsScalarPhasePlaneODE` with
effective diffusivity `taxisEffectiveDiffusivity D χ u₂` and scalarized reaction
`u₁ ↦ f u₁ (u₂ u₁)`. -/
theorem IsTaxisPhasePlaneODE.isScalarPhasePlaneODE
    {c : ℝ} {D χ f g : ℝ → ℝ → ℝ} {v u₂ : ℝ → ℝ}
    (hpp : IsTaxisPhasePlaneODE c D χ f g v u₂) :
    IsScalarPhasePlaneODE c (taxisEffectiveDiffusivity D χ u₂) (fun u₁ ↦ f u₁ (u₂ u₁)) v :=
  fun u₁ hu₁ ↦ ⟨(hpp u₁ hu₁).2.2.1, (hpp u₁ hu₁).2.2.2.1⟩

end PhasePlaneTaxis

/-! ### 3. Taxis variational wave-speed bound, ODE constraint, and benchmark -/

section TaxisVariationalBound

/-- Test-function Rayleigh quotient
`(∫ u₁ in (0, 1), f(u₁, u₂(u₁)) * φ(u₁) * (D(u₁, u₂(u₁)) - χ(u₁, u₂(u₁)) * u₂'(u₁))) /
(∫ u₁ in (0, 1), φ(u₁)² / ϕ(u₁))` for reaction–diffusion-taxis travelling waves. -/
noncomputable def taxisSpeedBoundQuotient
    (D χ f : ℝ → ℝ → ℝ) (u₂ φ ϕ : ℝ → ℝ) : ℝ :=
  (∫ u₁ in Ioo (0 : ℝ) 1,
    f u₁ (u₂ u₁) * φ u₁ * (D u₁ (u₂ u₁) - χ u₁ (u₂ u₁) * deriv u₂ u₁)) /
    ∫ u₁ in Ioo (0 : ℝ) 1, (φ u₁) ^ 2 / ϕ u₁

/-- Definitional unfolding of `taxisSpeedBoundQuotient`. -/
theorem taxisSpeedBoundQuotient_def
    (D χ f : ℝ → ℝ → ℝ) (u₂ φ ϕ : ℝ → ℝ) :
    taxisSpeedBoundQuotient D χ f u₂ φ ϕ =
      (∫ u₁ in Ioo (0 : ℝ) 1,
        f u₁ (u₂ u₁) * φ u₁ * (D u₁ (u₂ u₁) - χ u₁ (u₂ u₁) * deriv u₂ u₁)) /
        ∫ u₁ in Ioo (0 : ℝ) 1, (φ u₁) ^ 2 / ϕ u₁ :=
  rfl

@[simp, grind =]
theorem taxisSpeedBoundQuotient_apply
    (D χ f : ℝ → ℝ → ℝ) (u₂ φ ϕ : ℝ → ℝ) :
    taxisSpeedBoundQuotient D χ f u₂ φ ϕ =
      (∫ u₁ in Ioo (0 : ℝ) 1,
        f u₁ (u₂ u₁) * φ u₁ * (D u₁ (u₂ u₁) - χ u₁ (u₂ u₁) * deriv u₂ u₁)) /
        ∫ u₁ in Ioo (0 : ℝ) 1, (φ u₁) ^ 2 / ϕ u₁ :=
  rfl

/-- `taxisSpeedBoundQuotient` coincides with `scalarSpeedBoundQuotient` evaluated at
`taxisEffectiveDiffusivity D χ u₂` and `u₁ ↦ f u₁ (u₂ u₁)`. -/
theorem taxisSpeedBoundQuotient_eq_scalarSpeedBoundQuotient
    (D χ f : ℝ → ℝ → ℝ) (u₂ φ ϕ : ℝ → ℝ) :
    taxisSpeedBoundQuotient D χ f u₂ φ ϕ =
      scalarSpeedBoundQuotient
        (taxisEffectiveDiffusivity D χ u₂) (fun u₁ ↦ f u₁ (u₂ u₁)) φ ϕ := by
  rw [taxisSpeedBoundQuotient_apply, scalarSpeedBoundQuotient_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u₁ _ ↦ ?_
  rw [taxisEffectiveDiffusivity_apply]
  ring

/-- Variational lower bound on the squared wave speed for reaction–diffusion-taxis fronts: for any
solution `(v, u₂)` of `IsTaxisPhasePlaneODE` and any test function `φ` on `(0, 1)` with `φ' = -ϕ`,
`ϕ > 0`, integrable numerator and denominator, and vanishing endpoint effective-flux product
`1 / 2 * φ(u₁) * taxisEffectiveDiffusivity(u₁)² * v(u₁)²` at `0⁺` and `1⁻`, one has
`taxisSpeedBoundQuotient D χ f u₂ φ ϕ ≤ 1 / 2 * c ^ 2`. -/
theorem taxisSpeedBoundQuotient_le_half_sq_speed
    {c : ℝ} {D χ f g : ℝ → ℝ → ℝ} {v u₂ φ ϕ : ℝ → ℝ}
    (hode : IsTaxisPhasePlaneODE c D χ f g v u₂)
    (hφ : ∀ u₁ ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (-ϕ u₁) u₁)
    (hϕ_pos : ∀ u₁ ∈ Ioo (0 : ℝ) 1, 0 < ϕ u₁)
    (hint_num : IntegrableOn
      (fun u₁ ↦ f u₁ (u₂ u₁) * φ u₁ * (D u₁ (u₂ u₁) - χ u₁ (u₂ u₁) * deriv u₂ u₁))
      (Ioo (0 : ℝ) 1))
    (hint_den : IntegrableOn (fun u₁ ↦ (φ u₁) ^ 2 / ϕ u₁) (Ioo (0 : ℝ) 1))
    (h0 : Tendsto
      (fun u₁ ↦ 1 / 2 * φ u₁ * (taxisEffectiveDiffusivity D χ u₂ u₁) ^ 2 * (v u₁) ^ 2)
      (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto
      (fun u₁ ↦ 1 / 2 * φ u₁ * (taxisEffectiveDiffusivity D χ u₂ u₁) ^ 2 * (v u₁) ^ 2)
      (𝓝[<] 1) (𝓝 0)) :
    taxisSpeedBoundQuotient D χ f u₂ φ ϕ ≤ 1 / 2 * c ^ 2 := by
  rw [taxisSpeedBoundQuotient_eq_scalarSpeedBoundQuotient]
  have hint_num' : IntegrableOn
      (fun u₁ ↦ taxisEffectiveDiffusivity D χ u₂ u₁ * f u₁ (u₂ u₁) * φ u₁) (Ioo (0 : ℝ) 1) :=
    hint_num.congr_fun
      (fun u₁ _ ↦ by rw [taxisEffectiveDiffusivity_apply]; ring) measurableSet_Ioo
  exact scalarSpeedBoundQuotient_le_half_sq_speed
    hode.isScalarPhasePlaneODE hφ hϕ_pos hint_num' hint_den h0 h1

/-- Pointwise maximizing slope
`v*(u₁) = c * φ(u₁) / (taxisEffectiveDiffusivity D χ u₂ u₁ * ϕ(u₁))` for the taxis variational
integrand. -/
noncomputable def taxisOptimalSlope
    (c : ℝ) (D χ : ℝ → ℝ → ℝ) (u₂ φ ϕ : ℝ → ℝ) (u₁ : ℝ) : ℝ :=
  c * φ u₁ / (taxisEffectiveDiffusivity D χ u₂ u₁ * ϕ u₁)

/-- Definitional unfolding of `taxisOptimalSlope`. -/
theorem taxisOptimalSlope_def
    (c : ℝ) (D χ : ℝ → ℝ → ℝ) (u₂ φ ϕ : ℝ → ℝ) (u₁ : ℝ) :
    taxisOptimalSlope c D χ u₂ φ ϕ u₁ =
      c * φ u₁ / (taxisEffectiveDiffusivity D χ u₂ u₁ * ϕ u₁) :=
  rfl

@[simp, grind =]
theorem taxisOptimalSlope_apply
    (c : ℝ) (D χ : ℝ → ℝ → ℝ) (u₂ φ ϕ : ℝ → ℝ) (u₁ : ℝ) :
    taxisOptimalSlope c D χ u₂ φ ϕ u₁ =
      c * φ u₁ / (taxisEffectiveDiffusivity D χ u₂ u₁ * ϕ u₁) :=
  rfl

/-- `taxisOptimalSlope` coincides with `scalarOptimalSlope` for `taxisEffectiveDiffusivity`. -/
theorem taxisOptimalSlope_eq_scalarOptimalSlope
    (c : ℝ) (D χ : ℝ → ℝ → ℝ) (u₂ φ ϕ : ℝ → ℝ) (u₁ : ℝ) :
    taxisOptimalSlope c D χ u₂ φ ϕ u₁ =
      scalarOptimalSlope c (taxisEffectiveDiffusivity D χ u₂) φ ϕ u₁ :=
  rfl

/-- When `c ≠ 0`, `taxisEffectiveDiffusivity D χ u₂ u₁ ≠ 0`, and `v u₁ ≠ 0`, evaluating
`taxisOptimalSlope` at `(attainingTestFunction, attainingTestNegDeriv)` for
`taxisEffectiveDiffusivity D χ u₂` recovers `v u₁`. -/
theorem taxisOptimalSlope_attainingTestFunction
    {c : ℝ} {D χ : ℝ → ℝ → ℝ} {v u₂ : ℝ → ℝ} {u_bar u₁ : ℝ}
    (hc : c ≠ 0) (hDeff : taxisEffectiveDiffusivity D χ u₂ u₁ ≠ 0) (hv : v u₁ ≠ 0) :
    taxisOptimalSlope c D χ u₂
      (attainingTestFunction c (taxisEffectiveDiffusivity D χ u₂) v u_bar)
      (attainingTestNegDeriv c (taxisEffectiveDiffusivity D χ u₂) v u_bar) u₁ = v u₁ :=
  scalarOptimalSlope_attainingTestFunction hc hDeff hv

/-- Exact attainment of the taxis variational bound: if `(v, u₂)` solves `IsTaxisPhasePlaneODE` at
speed `c > 0` with strictly positive effective diffusivity `taxisEffectiveDiffusivity D χ u₂ > 0`
on `(0, 1)`, `u_bar ∈ (0, 1)`, and integrable/vanishing boundary terms for `attainingTestFunction`,
then `taxisSpeedBoundQuotient` attains `1 / 2 * c ^ 2`. -/
theorem taxisSpeedBoundQuotient_attainingTestFunction_eq_half_sq_speed
    {c : ℝ} {D χ f g : ℝ → ℝ → ℝ} {v u₂ : ℝ → ℝ} {u_bar : ℝ}
    (hode : IsTaxisPhasePlaneODE c D χ f g v u₂)
    (hc : 0 < c)
    (hDeff_pos : ∀ u₁ ∈ Ioo (0 : ℝ) 1, 0 < taxisEffectiveDiffusivity D χ u₂ u₁)
    (hu_bar : u_bar ∈ Ioo (0 : ℝ) 1)
    (hint_num : IntegrableOn
      (fun u₁ ↦ f u₁ (u₂ u₁) *
        attainingTestFunction c (taxisEffectiveDiffusivity D χ u₂) v u_bar u₁ *
        (D u₁ (u₂ u₁) - χ u₁ (u₂ u₁) * deriv u₂ u₁)) (Ioo (0 : ℝ) 1))
    (hint_den : IntegrableOn
      (fun u₁ ↦
        (attainingTestFunction c (taxisEffectiveDiffusivity D χ u₂) v u_bar u₁) ^ 2 /
          attainingTestNegDeriv c (taxisEffectiveDiffusivity D χ u₂) v u_bar u₁)
      (Ioo (0 : ℝ) 1))
    (h0 : Tendsto
      (fun u₁ ↦ 1 / 2 *
        attainingTestFunction c (taxisEffectiveDiffusivity D χ u₂) v u_bar u₁ *
        (taxisEffectiveDiffusivity D χ u₂ u₁) ^ 2 * (v u₁) ^ 2)
      (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto
      (fun u₁ ↦ 1 / 2 *
        attainingTestFunction c (taxisEffectiveDiffusivity D χ u₂) v u_bar u₁ *
        (taxisEffectiveDiffusivity D χ u₂ u₁) ^ 2 * (v u₁) ^ 2)
      (𝓝[<] 1) (𝓝 0)) :
    taxisSpeedBoundQuotient D χ f u₂
      (attainingTestFunction c (taxisEffectiveDiffusivity D χ u₂) v u_bar)
      (attainingTestNegDeriv c (taxisEffectiveDiffusivity D χ u₂) v u_bar) = 1 / 2 * c ^ 2 := by
  rw [taxisSpeedBoundQuotient_eq_scalarSpeedBoundQuotient]
  have hint_num' : IntegrableOn
      (fun u₁ ↦ taxisEffectiveDiffusivity D χ u₂ u₁ * f u₁ (u₂ u₁) *
        attainingTestFunction c (taxisEffectiveDiffusivity D χ u₂) v u_bar u₁) (Ioo (0 : ℝ) 1) :=
    hint_num.congr_fun
      (fun u₁ _ ↦ by rw [taxisEffectiveDiffusivity_apply]; ring) measurableSet_Ioo
  exact scalarSpeedBoundQuotient_attainingTestFunction_eq_half_sq_speed
    hode.isScalarPhasePlaneODE hc hDeff_pos (fun u₁ hu₁ ↦ (hode u₁ hu₁).1)
    hu_bar hint_num' hint_den h0 h1

/-- When `c ≠ 0`, `φ u₁ ≠ 0`, `ϕ u₁ ≠ 0`, and `taxisEffectiveDiffusivity D χ u₂ u₁ ≠ 0`,
substituting `v = taxisOptimalSlope c D χ u₂ φ ϕ` into the secondary-cue phase-plane equation
`c * v u₁ * deriv u₂ u₁ = g u₁ (u₂ u₁)` is equivalent to the implicit derivative constraint
`deriv u₂ u₁ = ϕ u₁ * (D u₁ (u₂ u₁) - χ u₁ (u₂ u₁) * deriv u₂ u₁) * g u₁ (u₂ u₁) / (c² * φ u₁)`. -/
theorem taxis_ode_constraint_iff
    {c : ℝ} {D χ g : ℝ → ℝ → ℝ} {u₂ φ ϕ : ℝ → ℝ} {u₁ : ℝ}
    (hc : c ≠ 0) (hφ : φ u₁ ≠ 0) (hϕ : ϕ u₁ ≠ 0)
    (hDeff : taxisEffectiveDiffusivity D χ u₂ u₁ ≠ 0) :
    c * taxisOptimalSlope c D χ u₂ φ ϕ u₁ * deriv u₂ u₁ = g u₁ (u₂ u₁) ↔
      deriv u₂ u₁ =
        ϕ u₁ * (D u₁ (u₂ u₁) - χ u₁ (u₂ u₁) * deriv u₂ u₁) * g u₁ (u₂ u₁) /
          (c ^ 2 * φ u₁) := by
  rw [taxisOptimalSlope_apply]
  have hc2φ : c ^ 2 * φ u₁ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc) hφ
  have hdϕ : taxisEffectiveDiffusivity D χ u₂ u₁ * ϕ u₁ ≠ 0 := mul_ne_zero hDeff hϕ
  rw [taxisEffectiveDiffusivity_apply] at hDeff hdϕ ⊢
  constructor
  · intro h
    rw [eq_div_iff hc2φ]
    have hclear : c ^ 2 * φ u₁ * deriv u₂ u₁ =
        g u₁ (u₂ u₁) * ((D u₁ (u₂ u₁) - χ u₁ (u₂ u₁) * deriv u₂ u₁) * ϕ u₁) := by
      field_simp [hdϕ] at h
      linarith
    linarith
  · intro h
    have hclear : deriv u₂ u₁ * (c ^ 2 * φ u₁) =
        ϕ u₁ * (D u₁ (u₂ u₁) - χ u₁ (u₂ u₁) * deriv u₂ u₁) * g u₁ (u₂ u₁) :=
      (eq_div_iff hc2φ).mp h
    field_simp [hdϕ]
    linarith

/-- Explicit algebraic resolution of the implicit taxis ODE constraint for `deriv u₂ u₁` whenever
`c ≠ 0`, `φ u₁ ≠ 0`, and `c ^ 2 * φ u₁ + ϕ u₁ * χ u₁ (u₂ u₁) * g u₁ (u₂ u₁) ≠ 0`. -/
theorem taxis_ode_constraint_solved_iff
    {c : ℝ} {D χ g : ℝ → ℝ → ℝ} {u₂ φ ϕ : ℝ → ℝ} {u₁ : ℝ}
    (hc : c ≠ 0) (hφ : φ u₁ ≠ 0)
    (hden : c ^ 2 * φ u₁ + ϕ u₁ * χ u₁ (u₂ u₁) * g u₁ (u₂ u₁) ≠ 0) :
    deriv u₂ u₁ =
        ϕ u₁ * (D u₁ (u₂ u₁) - χ u₁ (u₂ u₁) * deriv u₂ u₁) * g u₁ (u₂ u₁) /
          (c ^ 2 * φ u₁) ↔
      deriv u₂ u₁ =
        ϕ u₁ * D u₁ (u₂ u₁) * g u₁ (u₂ u₁) /
          (c ^ 2 * φ u₁ + ϕ u₁ * χ u₁ (u₂ u₁) * g u₁ (u₂ u₁)) := by
  have hc2φ : c ^ 2 * φ u₁ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc) hφ
  rw [eq_div_iff hc2φ, eq_div_iff hden]
  constructor <;> intro h <;> linarith

/-- On `u₁ ∈ (0, 1)`, the resolved taxis ODE right-hand side specialized to
`φ = powerRatioTest β` and `ϕ = powerRatioTestNegDeriv β` simplifies by cancelling the common
power-weight factor to
`β * D(u₁, u₂) * g(u₁, u₂) / (c² * u₁ * (1 - u₁) + β * χ(u₁, u₂) * g(u₁, u₂))`. -/
theorem taxis_ode_constraint_powerRatioTest_eq
    (c β : ℝ) (D χ g : ℝ → ℝ → ℝ) (u₂ : ℝ → ℝ) {u₁ : ℝ} (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) :
    powerRatioTestNegDeriv β u₁ * D u₁ (u₂ u₁) * g u₁ (u₂ u₁) /
        (c ^ 2 * powerRatioTest β u₁ +
          powerRatioTestNegDeriv β u₁ * χ u₁ (u₂ u₁) * g u₁ (u₂ u₁)) =
      β * D u₁ (u₂ u₁) * g u₁ (u₂ u₁) /
        (c ^ 2 * u₁ * (1 - u₁) + β * χ u₁ (u₂ u₁) * g u₁ (u₂ u₁)) := by
  have hu0 : 0 < u₁ := hu₁.1
  have hu1 : 0 < 1 - u₁ := sub_pos.mpr hu₁.2
  let K : ℝ := u₁ ^ (-β - 1) * (1 - u₁) ^ (β - 1)
  have hK_ne : K ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos hu0 _) (Real.rpow_pos_of_pos hu1 _)).ne'
  have hφ_eq : powerRatioTest β u₁ = K * (u₁ * (1 - u₁)) := by
    rw [powerRatioTest_eq_mul_rpow β hu₁]
    have h1 : u₁ ^ (-β) = u₁ ^ (-β - 1) * u₁ := by
      calc u₁ ^ (-β) = u₁ ^ ((-β - 1) + 1) := by congr 1; ring
        _ = u₁ ^ (-β - 1) * u₁ := Real.rpow_add_one hu0.ne' (-β - 1)
    have h2 : (1 - u₁) ^ β = (1 - u₁) ^ (β - 1) * (1 - u₁) := by
      calc (1 - u₁) ^ β = (1 - u₁) ^ ((β - 1) + 1) := by congr 1; ring
        _ = (1 - u₁) ^ (β - 1) * (1 - u₁) := Real.rpow_add_one hu1.ne' (β - 1)
    rw [h1, h2]
    dsimp [K]
    ring
  have hϕ_eq : powerRatioTestNegDeriv β u₁ = K * β := by
    rw [powerRatioTestNegDeriv_apply]
    dsimp [K]
    ring
  rw [hφ_eq, hϕ_eq]
  calc K * β * D u₁ (u₂ u₁) * g u₁ (u₂ u₁) /
        (c ^ 2 * (K * (u₁ * (1 - u₁))) + K * β * χ u₁ (u₂ u₁) * g u₁ (u₂ u₁))
      = (K * (β * D u₁ (u₂ u₁) * g u₁ (u₂ u₁))) /
          (K * (c ^ 2 * u₁ * (1 - u₁) + β * χ u₁ (u₂ u₁) * g u₁ (u₂ u₁))) := by
        congr 1 <;> ring
    _ = β * D u₁ (u₂ u₁) * g u₁ (u₂ u₁) /
          (c ^ 2 * u₁ * (1 - u₁) + β * χ u₁ (u₂ u₁) * g u₁ (u₂ u₁)) :=
        mul_div_mul_left _ _ hK_ne

/-- Specialization of `taxis_ode_constraint_solved_iff` to the power-ratio test pair
`(powerRatioTest β, powerRatioTestNegDeriv β)` for `u₁ ∈ (0, 1)` when `c ≠ 0` and
`c² * u₁ * (1 - u₁) + β * χ(u₁, u₂) * g(u₁, u₂) ≠ 0`. -/
theorem taxis_ode_constraint_powerRatioTest_iff
    {c β : ℝ} {D χ g : ℝ → ℝ → ℝ} {u₂ : ℝ → ℝ} {u₁ : ℝ}
    (hc : c ≠ 0) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1)
    (hden : c ^ 2 * u₁ * (1 - u₁) + β * χ u₁ (u₂ u₁) * g u₁ (u₂ u₁) ≠ 0) :
    deriv u₂ u₁ =
        powerRatioTestNegDeriv β u₁ *
          (D u₁ (u₂ u₁) - χ u₁ (u₂ u₁) * deriv u₂ u₁) * g u₁ (u₂ u₁) /
          (c ^ 2 * powerRatioTest β u₁) ↔
      deriv u₂ u₁ =
        β * D u₁ (u₂ u₁) * g u₁ (u₂ u₁) /
          (c ^ 2 * u₁ * (1 - u₁) + β * χ u₁ (u₂ u₁) * g u₁ (u₂ u₁)) := by
  have hφ_ne : powerRatioTest β u₁ ≠ 0 := (powerRatioTest_pos β hu₁).ne'
  have hu0 : 0 < u₁ := hu₁.1
  have hu1 : 0 < 1 - u₁ := sub_pos.mpr hu₁.2
  have hK_ne : u₁ ^ (-β - 1) * (1 - u₁) ^ (β - 1) ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos hu0 _) (Real.rpow_pos_of_pos hu1 _)).ne'
  have hden_full : c ^ 2 * powerRatioTest β u₁ +
      powerRatioTestNegDeriv β u₁ * χ u₁ (u₂ u₁) * g u₁ (u₂ u₁) ≠ 0 := by
    rw [powerRatioTest_eq_mul_rpow β hu₁, powerRatioTestNegDeriv_apply]
    have h1 : u₁ ^ (-β) = u₁ ^ (-β - 1) * u₁ := by
      calc u₁ ^ (-β) = u₁ ^ ((-β - 1) + 1) := by congr 1; ring
        _ = u₁ ^ (-β - 1) * u₁ := Real.rpow_add_one hu0.ne' (-β - 1)
    have h2 : (1 - u₁) ^ β = (1 - u₁) ^ (β - 1) * (1 - u₁) := by
      calc (1 - u₁) ^ β = (1 - u₁) ^ ((β - 1) + 1) := by congr 1; ring
        _ = (1 - u₁) ^ (β - 1) * (1 - u₁) := Real.rpow_add_one hu1.ne' (β - 1)
    rw [h1, h2]
    have hfac : c ^ 2 * (u₁ ^ (-β - 1) * u₁ * ((1 - u₁) ^ (β - 1) * (1 - u₁))) +
        β * u₁ ^ (-β - 1) * (1 - u₁) ^ (β - 1) * χ u₁ (u₂ u₁) * g u₁ (u₂ u₁) =
        (u₁ ^ (-β - 1) * (1 - u₁) ^ (β - 1)) *
          (c ^ 2 * u₁ * (1 - u₁) + β * χ u₁ (u₂ u₁) * g u₁ (u₂ u₁)) := by
      ring
    rw [hfac]
    exact mul_ne_zero hK_ne hden
  rw [taxis_ode_constraint_solved_iff hc hφ_ne hden_full,
    taxis_ode_constraint_powerRatioTest_eq c β D χ g u₂ hu₁]

/-- Non-degenerate chemotactic travelling-wave benchmark with strictly positive tactic sensitivity
`χ = 1 / 2 > 0`, diffusivity `D = 1 > 0`, pushed proliferation
`f(u₁, u₂) = u₁ * (1 - u₁) * (1 / 2 + 3 * u₁)`, mass-action substrate consumption
`g(u₁, u₂) = -2 * u₁ * u₂`, wave speed `c = 2`, logistic cell profile `u₁(z) = (1 + exp z)⁻¹`,
strictly increasing attractant profile `z ↦ u₂(u₁(z))` with `u₂(u₁) = 1 - u₁`, slope
`v(u₁) = u₁ * (1 - u₁)`, and power-ratio test exponent `β = 4 / 3`:
1. `0 < χ`, `0 < D`, `0 < c`, and `z ↦ u₂(u₁(z))` is strictly increasing;
2. `(x, t) ↦ (u₁(x - c * t), u₂(u₁(x - c * t)))` solves `IsTaxisRDSolution`;
3. `(u₁, v ∘ u₁, u₂ ∘ u₁)` solves `IsTaxisTravellingWaveODE` and `(v, u₂)` solves
   `IsTaxisPhasePlaneODE`;
4. `u₂` satisfies the implicit taxis ODE constraint on `(0, 1)` at `φ = powerRatioTest (4 / 3)`
   and `ϕ = powerRatioTestNegDeriv (4 / 3)`;
5. `0 < taxisSpeedBoundQuotient D χ f u₂ φ ϕ` and
   `taxisSpeedBoundQuotient D χ f u₂ φ ϕ ≤ 1 / 2 * c ^ 2` (with exact attainment `= 2`). -/
theorem taxis_travellingWave_benchmark :
    let D : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let χ : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    let f : ℝ → ℝ → ℝ := fun q _ ↦ q * (1 - q) * (1 / 2 + 3 * q)
    let g : ℝ → ℝ → ℝ := fun q s ↦ -2 * q * s
    let c : ℝ := 2
    let u₁ : ℝ → ℝ := fun z ↦ (1 + Real.exp z)⁻¹
    let v : ℝ → ℝ := fun q ↦ q * (1 - q)
    let u₂ : ℝ → ℝ := fun q ↦ 1 - q
    let φ : ℝ → ℝ := powerRatioTest (4 / 3)
    let ϕ : ℝ → ℝ := powerRatioTestNegDeriv (4 / 3)
    (∀ q s : ℝ, 0 < χ q s ∧ 0 < D q s) ∧
      0 < c ∧
      StrictMono (fun z ↦ u₂ (u₁ z)) ∧
      IsTaxisRDSolution D χ f g
        (fun x t ↦ u₁ (x - c * t)) (fun x t ↦ u₂ (u₁ (x - c * t))) ∧
      IsTaxisTravellingWaveODE c D χ f g u₁ (fun z ↦ v (u₁ z)) (fun z ↦ u₂ (u₁ z)) ∧
      IsTaxisPhasePlaneODE c D χ f g v u₂ ∧
      (∀ q ∈ Ioo (0 : ℝ) 1,
        deriv u₂ q =
          ϕ q * (D q (u₂ q) - χ q (u₂ q) * deriv u₂ q) * g q (u₂ q) / (c ^ 2 * φ q)) ∧
      0 < taxisSpeedBoundQuotient D χ f u₂ φ ϕ ∧
      taxisSpeedBoundQuotient D χ f u₂ φ ϕ ≤ 1 / 2 * c ^ 2 ∧
      taxisSpeedBoundQuotient D χ f u₂ φ ϕ = 1 / 2 * c ^ 2 := by
  dsimp only
  let D : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let χ : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
  let f : ℝ → ℝ → ℝ := fun q _ ↦ q * (1 - q) * (1 / 2 + 3 * q)
  let g : ℝ → ℝ → ℝ := fun q s ↦ -2 * q * s
  let c : ℝ := 2
  let u₁ : ℝ → ℝ := fun z ↦ (1 + Real.exp z)⁻¹
  let v : ℝ → ℝ := fun q ↦ q * (1 - q)
  let u₂ : ℝ → ℝ := fun q ↦ 1 - q
  let φ : ℝ → ℝ := powerRatioTest (4 / 3)
  let ϕ : ℝ → ℝ := powerRatioTestNegDeriv (4 / 3)
  have hu₁_deriv : ∀ z : ℝ, HasDerivAt u₁ (-v (u₁ z)) z := fun z ↦ by
    have hpos : 0 < 1 + Real.exp z := add_pos one_pos (Real.exp_pos z)
    refine ((((Real.hasDerivAt_exp z).const_add 1).inv hpos.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp [u₁, v]; field_simp [hpos.ne']; ring
  have hv_front : ∀ z : ℝ, 0 < v (u₁ z) := fun z ↦ by
    dsimp [u₁, v]
    have hpos : 0 < 1 + Real.exp z := add_pos one_pos (Real.exp_pos z)
    have h1 : 1 - (1 + Real.exp z)⁻¹ = Real.exp z / (1 + Real.exp z) := by
      field_simp [hpos.ne']; ring
    rw [h1]
    exact mul_pos (inv_pos.mpr hpos) (div_pos (Real.exp_pos z) hpos)
  have hu₁_anti : StrictAnti u₁ := strictAnti_of_deriv_neg fun z ↦ by
    rw [(hu₁_deriv z).deriv]; linarith [hv_front z]
  have hu₂_mono : StrictMono (fun z ↦ u₂ (u₁ z)) := fun z₁ z₂ hz ↦ by
    dsimp [u₂]; linarith [hu₁_anti hz]
  have hu₁_bot : Tendsto u₁ atBot (𝓝 1) := by
    simpa [u₁] using (Real.tendsto_exp_atBot.const_add 1).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have hu₁_top : Tendsto u₁ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 Real.tendsto_exp_atTop)
  have hu₂_deriv_all : ∀ q : ℝ, HasDerivAt u₂ (-1) q := fun q ↦ by
    simpa using (hasDerivAt_id q).const_sub (1 : ℝ)
  have hDeff_eq : ∀ q : ℝ, taxisEffectiveDiffusivity D χ u₂ q = 3 / 2 := fun q ↦ by
    rw [taxisEffectiveDiffusivity_apply, (hu₂_deriv_all q).deriv]
    dsimp [D, χ]; norm_num
  have hpp : IsTaxisPhasePlaneODE c D χ f g v u₂ := by
    rw [isTaxisPhasePlaneODE_iff]
    intro q hq
    have hflux_hd : HasDerivAt (fun r : ℝ ↦ taxisEffectiveDiffusivity D χ u₂ r * v r)
        ((3 / 2 : ℝ) * (1 - 2 * q)) q := by
      have hpoly : HasDerivAt (fun r : ℝ ↦ (3 / 2 : ℝ) * (r * (1 - r)))
          ((3 / 2 : ℝ) * (1 - 2 * q)) q := by
        refine ((((hasDerivAt_id q).mul ((hasDerivAt_id q).const_sub 1)).const_mul
          (3 / 2 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        simp only [id_eq]; ring
      exact hpoly.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
        dsimp only; rw [hDeff_eq r])
    refine ⟨mul_pos hq.1 (sub_pos.mpr hq.2), (hu₂_deriv_all q).differentiableAt,
      hflux_hd.differentiableAt, ?_, ?_⟩
    · rw [hflux_hd.deriv]; dsimp [c, f, v]; ring
    · rw [(hu₂_deriv_all q).deriv]; dsimp [c, g, v, u₂]; ring
  have htw : IsTaxisTravellingWaveODE c D χ f g u₁ (fun z ↦ v (u₁ z)) (fun z ↦ u₂ (u₁ z)) :=
    (isTaxisTravellingWaveODE_comp_iff hu₁_deriv hv_front hu₁_bot hu₁_top).mpr hpp
  have hode_constr : ∀ q ∈ Ioo (0 : ℝ) 1,
      deriv u₂ q =
        ϕ q * (D q (u₂ q) - χ q (u₂ q) * deriv u₂ q) * g q (u₂ q) / (c ^ 2 * φ q) := by
    intro q hq
    have hpos_prod : 0 < q * (1 - q) := mul_pos hq.1 (sub_pos.mpr hq.2)
    have hval : c ^ 2 * q * (1 - q) + (4 / 3 : ℝ) * χ q (u₂ q) * g q (u₂ q) =
        (8 / 3 : ℝ) * (q * (1 - q)) := by
      dsimp only [c, χ, g, u₂]; ring
    have hden : c ^ 2 * q * (1 - q) + (4 / 3 : ℝ) * χ q (u₂ q) * g q (u₂ q) ≠ 0 := by
      rw [hval]
      exact mul_ne_zero (by norm_num) hpos_prod.ne'
    dsimp only [φ, ϕ]
    rw [taxis_ode_constraint_powerRatioTest_iff (by norm_num : c ≠ 0) hq hden,
      (hu₂_deriv_all q).deriv, hval, eq_div_iff (mul_ne_zero (by norm_num) hpos_prod.ne')]
    dsimp only [D, g, u₂]
    ring
  have hφ_hat_eq : ∀ q ∈ Ioo (0 : ℝ) 1,
      attainingTestFunction c (taxisEffectiveDiffusivity D χ u₂) v (1 / 2) q = φ q := by
    intro q hq
    rw [attainingTestFunction_apply]
    have hsub_Ioo : uIcc (1 / 2 : ℝ) q ⊆ Ioo (0 : ℝ) 1 :=
      (convex_Ioo (0 : ℝ) 1).ordConnected.uIcc_subset ⟨by norm_num, by norm_num⟩ hq
    have hinv_split : ∀ r ∈ uIcc (1 / 2 : ℝ) q,
        (taxisEffectiveDiffusivity D χ u₂ r * v r)⁻¹ =
          ((3 / 2 : ℝ) * r)⁻¹ + ((3 / 2 : ℝ) * (1 - r))⁻¹ := fun r hr ↦ by
      have hr' := hsub_Ioo hr
      rw [hDeff_eq r]; dsimp only [v]
      field_simp [hr'.1.ne', (sub_pos.mpr hr'.2).ne']; ring
    have hint_r : IntervalIntegrable (fun r : ℝ ↦ ((3 / 2 : ℝ) * r)⁻¹) volume (1 / 2) q :=
      ((continuous_const.mul continuous_id).continuousOn.inv₀ fun r hr ↦
        mul_ne_zero (by norm_num) (hsub_Ioo hr).1.ne').intervalIntegrable
    have hint_1r : IntervalIntegrable (fun r : ℝ ↦ ((3 / 2 : ℝ) * (1 - r))⁻¹) volume (1 / 2) q :=
      ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.inv₀ fun r hr ↦
        mul_ne_zero (by norm_num) (sub_pos.mpr (hsub_Ioo hr).2).ne').intervalIntegrable
    rw [intervalIntegral.integral_congr hinv_split, intervalIntegral.integral_add hint_r hint_1r,
      mul_add, Real.exp_add,
      exp_neg_mul_integral_leadingEdge_eq (by norm_num) (by norm_num) hq.1,
      exp_neg_mul_integral_backEdge_eq (by norm_num) (by norm_num) hq.2]
    dsimp only [φ, c]
    rw [powerRatioTest_eq_mul_rpow (4 / 3) hq]
    have h1 : q / (1 / 2 : ℝ) = 2 * q := by ring
    have h2 : (1 - q) / (1 - 1 / 2 : ℝ) = 2 * (1 - q) := by ring
    have hdiv1 : -(2 : ℝ) / (3 / 2) = -(4 / 3 : ℝ) := by norm_num
    have hdiv2 : (2 : ℝ) / (3 / 2) = 4 / 3 := by norm_num
    rw [h1, h2, hdiv1, hdiv2,
      Real.mul_rpow two_pos.le hq.1.le, Real.mul_rpow two_pos.le (sub_pos.mpr hq.2).le]
    have h2cancel : (2 : ℝ) ^ (-(4 / 3 : ℝ)) * (2 : ℝ) ^ (4 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add two_pos]; norm_num
    linear_combination (q ^ (-(4 / 3 : ℝ)) * (1 - q) ^ (4 / 3 : ℝ)) * h2cancel
  have hϕ_hat_eq : ∀ q ∈ Ioo (0 : ℝ) 1,
      attainingTestNegDeriv c (taxisEffectiveDiffusivity D χ u₂) v (1 / 2) q = ϕ q := by
    intro q hq
    rw [attainingTestNegDeriv_apply, hφ_hat_eq q hq, hDeff_eq q]
    dsimp only [φ, ϕ, c, v]
    rw [powerRatioTest_eq_mul_rpow (4 / 3) hq, powerRatioTestNegDeriv_apply]
    have h1 : q ^ (-(4 / 3 : ℝ)) = q ^ (-(4 / 3 : ℝ) - 1) * q := by
      calc q ^ (-(4 / 3 : ℝ)) = q ^ ((-(4 / 3 : ℝ) - 1) + 1) := by congr 1; ring
        _ = q ^ (-(4 / 3 : ℝ) - 1) * q := Real.rpow_add_one hq.1.ne' _
    have h2 : (1 - q) ^ (4 / 3 : ℝ) = (1 - q) ^ ((4 / 3 : ℝ) - 1) * (1 - q) := by
      calc (1 - q) ^ (4 / 3 : ℝ) = (1 - q) ^ (((4 / 3 : ℝ) - 1) + 1) := by congr 1; ring
        _ = (1 - q) ^ ((4 / 3 : ℝ) - 1) * (1 - q) := Real.rpow_add_one (sub_pos.mpr hq.2).ne' _
    rw [h1, h2]
    field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne']
    ring
  have hattain : taxisSpeedBoundQuotient D χ f u₂ φ ϕ = 1 / 2 * c ^ 2 := by
    have hβ_Ioo : (4 / 3 : ℝ) ∈ Ioo (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have hf_meas : AEStronglyMeasurable
        (fun q ↦ (3 / 2 : ℝ) * f q (u₂ q)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine Continuous.aestronglyMeasurable ?_
      dsimp [f, u₂]; fun_prop
    have hf_bound : ∀ q ∈ Ioo (0 : ℝ) 1,
        |(3 / 2 : ℝ) * f q (u₂ q)| ≤ (21 / 4 : ℝ) * (q * (1 - q)) := fun q hq ↦ by
      have hq0 : 0 < q := hq.1
      have hq1 : 0 < 1 - q := sub_pos.mpr hq.2
      dsimp [f, u₂]
      rw [abs_of_pos (by positivity)]
      calc 3 / 2 * (q * (1 - q) * (1 / 2 + 3 * q))
          ≤ 3 / 2 * (q * (1 - q) * (7 / 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith [hq.2]) (by positivity)) (by positivity)
        _ = (21 / 4 : ℝ) * (q * (1 - q)) := by ring
    let φ_hat := attainingTestFunction c (taxisEffectiveDiffusivity D χ u₂) v (1 / 2)
    let ϕ_hat := attainingTestNegDeriv c (taxisEffectiveDiffusivity D χ u₂) v (1 / 2)
    have hint_num : IntegrableOn
        (fun q ↦ f q (u₂ q) * φ_hat q * (D q (u₂ q) - χ q (u₂ q) * deriv u₂ q))
        (Ioo (0 : ℝ) 1) :=
      (integrableOn_mul_rpow_of_le_mul_one_sub hf_meas hf_bound
        (β := 4 / 3) ⟨by norm_num, by norm_num⟩).congr_fun
        (fun q hq ↦ by
          have hd := hDeff_eq q
          rw [taxisEffectiveDiffusivity_apply] at hd
          dsimp only [φ_hat, φ]
          rw [hd, hφ_hat_eq q hq]
          dsimp only [φ]
          rw [powerRatioTest_eq_mul_rpow (4 / 3) hq]
          ring)
        measurableSet_Ioo
    have hint_den : IntegrableOn (fun q ↦ (φ_hat q) ^ 2 / ϕ_hat q) (Ioo (0 : ℝ) 1) :=
      (integrableOn_sq_powerRatioTest_div hβ_Ioo).congr_fun
        (fun q hq ↦ by dsimp only [φ_hat, ϕ_hat]; rw [hφ_hat_eq q hq, hϕ_hat_eq q hq])
        measurableSet_Ioo
    have hdom_ineq : ∀ q ∈ Ioo (0 : ℝ) 1,
        0 ≤ 1 / 2 * φ_hat q * (taxisEffectiveDiffusivity D χ u₂ q) ^ 2 * (v q) ^ 2 ∧
          1 / 2 * φ_hat q * (taxisEffectiveDiffusivity D χ u₂ q) ^ 2 * (v q) ^ 2 ≤
            (9 / 8 : ℝ) * (|q| ^ (2 / 3 : ℝ) * |1 - q| ^ (10 / 3 : ℝ)) := by
      intro q hq
      have hq0 : 0 < q := hq.1
      have hq1 : 0 < 1 - q := sub_pos.mpr hq.2
      dsimp only [φ_hat]
      rw [hφ_hat_eq q hq, hDeff_eq q]
      have hφ_pos : 0 < φ q := powerRatioTest_pos (4 / 3) hq
      refine ⟨by positivity, le_of_eq ?_⟩
      dsimp only [φ, v]
      rw [powerRatioTest_eq_mul_rpow (4 / 3) hq]
      have hq_exp : q ^ (-(4 / 3 : ℝ)) * q ^ (2 : ℕ) = |q| ^ (2 / 3 : ℝ) := by
        rw [abs_of_pos hq0, ← Real.rpow_natCast q 2, ← Real.rpow_add hq0]; norm_num
      have h1q_exp : (1 - q) ^ (4 / 3 : ℝ) * (1 - q) ^ (2 : ℕ) = |1 - q| ^ (10 / 3 : ℝ) := by
        rw [abs_of_pos hq1, ← Real.rpow_natCast (1 - q) 2, ← Real.rpow_add hq1]; norm_num
      calc 1 / 2 * (q ^ (-(4 / 3 : ℝ)) * (1 - q) ^ (4 / 3 : ℝ)) * (3 / 2) ^ 2 *
            (q * (1 - q)) ^ 2
          = (9 / 8 : ℝ) * ((q ^ (-(4 / 3 : ℝ)) * q ^ (2 : ℕ)) *
              ((1 - q) ^ (4 / 3 : ℝ) * (1 - q) ^ (2 : ℕ))) := by ring
        _ = (9 / 8 : ℝ) * (|q| ^ (2 / 3 : ℝ) * |1 - q| ^ (10 / 3 : ℝ)) := by
            rw [hq_exp, h1q_exp]
    have hcont_upper : Continuous (fun q : ℝ ↦
        (9 / 8 : ℝ) * (|q| ^ (2 / 3 : ℝ) * |1 - q| ^ (10 / 3 : ℝ))) :=
      continuous_const.mul
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)).mul
          ((continuous_const.sub continuous_id).abs.rpow_const fun _ ↦ Or.inr (by norm_num)))
    have h0 : Tendsto
        (fun q ↦ 1 / 2 * φ_hat q * (taxisEffectiveDiffusivity D χ u₂ q) ^ 2 * (v q) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have htend0 : Tendsto
          (fun q : ℝ ↦ (9 / 8 : ℝ) * (|q| ^ (2 / 3 : ℝ) * |1 - q| ^ (10 / 3 : ℝ)))
          (𝓝[>] 0) (𝓝 0) := by
        have hc0 := hcont_upper.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
        rwa [abs_zero, Real.zero_rpow (by norm_num), zero_mul, mul_zero] at hc0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
        (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun q hq ↦ (hdom_ineq q hq).1)
        (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun q hq ↦ (hdom_ineq q hq).2)
    have h1 : Tendsto
        (fun q ↦ 1 / 2 * φ_hat q * (taxisEffectiveDiffusivity D χ u₂ q) ^ 2 * (v q) ^ 2)
        (𝓝[<] 1) (𝓝 0) := by
      have htend1 : Tendsto
          (fun q : ℝ ↦ (9 / 8 : ℝ) * (|q| ^ (2 / 3 : ℝ) * |1 - q| ^ (10 / 3 : ℝ)))
          (𝓝[<] 1) (𝓝 0) := by
        have hc1 := hcont_upper.continuousWithinAt (s := Iio 1) (x := 1) |>.tendsto
        rwa [sub_self, abs_zero, Real.zero_rpow (by norm_num), mul_zero, mul_zero] at hc1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend1
        (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun q hq ↦ (hdom_ineq q hq).1)
        (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun q hq ↦ (hdom_ineq q hq).2)
    have heq_hat := taxisSpeedBoundQuotient_attainingTestFunction_eq_half_sq_speed
      hpp (by norm_num : (0 : ℝ) < c) (fun q _ ↦ by rw [hDeff_eq q]; norm_num)
      ⟨by norm_num, by norm_num⟩ hint_num hint_den h0 h1
    have hquot_congr : taxisSpeedBoundQuotient D χ f u₂ φ_hat ϕ_hat =
        taxisSpeedBoundQuotient D χ f u₂ φ ϕ := by
      rw [taxisSpeedBoundQuotient_apply, taxisSpeedBoundQuotient_apply]
      congr 1
      · exact setIntegral_congr_fun measurableSet_Ioo fun q hq ↦ by
          dsimp only [φ_hat]; rw [hφ_hat_eq q hq]
      · exact setIntegral_congr_fun measurableSet_Ioo fun q hq ↦ by
          dsimp only [φ_hat, ϕ_hat]; rw [hφ_hat_eq q hq, hϕ_hat_eq q hq]
    rwa [← hquot_congr]
  have hpos_quot : 0 < taxisSpeedBoundQuotient D χ f u₂ φ ϕ := by
    rw [hattain]; dsimp [c]; norm_num
  exact ⟨fun _ _ ↦ ⟨by norm_num, by norm_num⟩, by norm_num, hu₂_mono,
    htw.isTaxisRDSolution, htw, hpp, hode_constr, hpos_quot, hattain.le, hattain⟩

end TaxisVariationalBound

end Papers.arxiv_2603_17601
