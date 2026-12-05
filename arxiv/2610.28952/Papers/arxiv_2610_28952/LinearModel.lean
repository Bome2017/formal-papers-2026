module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustav Jennetten, Bhargav R. Karamched, "On
   the Road Again: How the $N$-Lane TASEP and Local Reservoirs Drive Jamming in Axonal
   Transport", arXiv:2610.28952 (v1), https://arxiv.org/abs/2610.28952v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Linear Multi-Track Drift-Diffusion Model and Large-$N$ Saturation

Formalizes the linear multi-track drift-diffusion model with an off-track stationary reservoir,
its aggregation from $N$ individual tracks to a two-variable reaction-drift-diffusion system, its
quasi-stationary projection onto reaction equilibrium, and its large-$N$ saturation under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2610_28952.linearOnTrackFraction`: equilibrium on-track fraction
  $\frac{N\omega_A}{N\omega_A + \omega_D}$.
- `Papers.arxiv_2610_28952.linearEffectiveVelocity`: effective drift speed
  $v \frac{N\omega_A}{N\omega_A + \omega_D}$.
- `Papers.arxiv_2610_28952.linearEffectiveDiffusivity`: effective diffusivity
  $D \frac{N\omega_A}{N\omega_A + \omega_D}$.
- `Papers.arxiv_2610_28952.linearEffectiveFlux`: effective macroscopic flux
  $J = v_{\mathrm{eff}}\rho - D_{\mathrm{eff}}\partial_x\rho$.
- `Papers.arxiv_2610_28952.IsAdvectionDiffusionAt`: differentiability-guarded scalar
  advection-diffusion PDE predicate, with negative kink benchmark
  `not_isAdvectionDiffusionAt_abs_zero`.
- `Papers.arxiv_2610_28952.IsLinearLaneSystemSolAt` and
  `Papers.arxiv_2610_28952.isLinearMultiTrackSolAt_summedTrackDensity`: exact reduction of the
  $(N + 1)$-equation lane system to the two-variable system for $(\rho_0, \rho_T)$ where
  $\rho_T = \sum_{i=1}^N \rho_i$.
- `Papers.arxiv_2610_28952.linear_quasiStationary_pde` and
  `Papers.arxiv_2610_28952.linear_fastReaction_fluctuation`: quasi-stationary reduction from
  total conservation plus reaction equilibrium, and first-order $O(\delta)$ zero-sum fluctuation
  balancing $\partial_t \rho_0^{(0)}$ under fast switching $\omega_{A,D}/\delta$.
- `Papers.arxiv_2610_28952.isAdvectionDiffusionAt_linearEffective_iff_flux` and
  `Papers.arxiv_2610_28952.tendsto_linearEffectiveFlux_atTop`: continuity-equation form
  $\partial_t \rho = -\partial_x J$ and large-$N$ convergence to the single-track no-detachment
  flux.
- `Papers.arxiv_2610_28952.exists_linearQuasiStationary_nonconstant_witness`: non-constant,
  time-dependent exponential mode witness with nonvanishing temporal and spatial derivatives.

## Source correspondence

- `main_JPCL.tex` (`arXiv:2610.28952v1`), lines 39--67:
  - Eq. (1) (`eq:advection-diffusion`): single-track advection-diffusion equation.
  - Lines 44--53 and Eqs. (2a)--(2b) (`eq:reduced_linear_tracks`): $N$-track drift-diffusion
    system coupled to off-track stationary density $\rho_0$ and reduction to summed track density
    $\rho_T = \sum_{i=1}^N \rho_i$.
  - Eqs. (3)--(5) and lines 55--67: quasi-stationary reaction balance, effective single-equation
    projection, effective flux formula, flux linearity, and large-$N$ single-track saturation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_28952

open Filter Topology

noncomputable section

section Definitions

/-- Equilibrium fraction of motors residing on the $N$ active microtubule tracks in the linear
attachment-detachment model with attachment rate $\omega_A$ and detachment rate $\omega_D$,
namely $\frac{N\omega_A}{N\omega_A + \omega_D}$. -/
def linearOnTrackFraction (N : ℕ) (ωA ωD : ℝ) : ℝ :=
  (N : ℝ) * ωA / ((N : ℝ) * ωA + ωD)

theorem linearOnTrackFraction_def :
    linearOnTrackFraction = fun (N : ℕ) ωA ωD ↦ (N : ℝ) * ωA / ((N : ℝ) * ωA + ωD) := by
  rfl

@[simp, grind =]
theorem linearOnTrackFraction_apply (N : ℕ) (ωA ωD : ℝ) :
    linearOnTrackFraction N ωA ωD = (N : ℝ) * ωA / ((N : ℝ) * ωA + ωD) := by
  rfl

/-- Effective drift velocity $v_{\mathrm{eff}}(N) = v \frac{N\omega_A}{N\omega_A + \omega_D}$
of the projected linear multi-track model. -/
def linearEffectiveVelocity (N : ℕ) (v ωA ωD : ℝ) : ℝ :=
  v * linearOnTrackFraction N ωA ωD

theorem linearEffectiveVelocity_def :
    linearEffectiveVelocity = fun N v ωA ωD ↦ v * linearOnTrackFraction N ωA ωD := by
  rfl

@[simp, grind =]
theorem linearEffectiveVelocity_apply (N : ℕ) (v ωA ωD : ℝ) :
    linearEffectiveVelocity N v ωA ωD = v * linearOnTrackFraction N ωA ωD := by
  rfl

/-- Effective diffusivity $D_{\mathrm{eff}}(N) = D \frac{N\omega_A}{N\omega_A + \omega_D}$
of the projected linear multi-track model. -/
def linearEffectiveDiffusivity (N : ℕ) (D ωA ωD : ℝ) : ℝ :=
  D * linearOnTrackFraction N ωA ωD

theorem linearEffectiveDiffusivity_def :
    linearEffectiveDiffusivity = fun N D ωA ωD ↦ D * linearOnTrackFraction N ωA ωD := by
  rfl

@[simp, grind =]
theorem linearEffectiveDiffusivity_apply (N : ℕ) (D ωA ωD : ℝ) :
    linearEffectiveDiffusivity N D ωA ωD = D * linearOnTrackFraction N ωA ωD := by
  rfl

/-- Effective spatial flux
$J(x, t) = v_{\mathrm{eff}}(N)\rho(x, t) - D_{\mathrm{eff}}(N)\partial_x\rho(x, t)$
for the projected linear multi-track advection-diffusion model. -/
def linearEffectiveFlux (N : ℕ) (v D ωA ωD : ℝ) (ρ : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  linearEffectiveVelocity N v ωA ωD * ρ (x, t) -
    linearEffectiveDiffusivity N D ωA ωD * deriv (fun y ↦ ρ (y, t)) x

theorem linearEffectiveFlux_def (N : ℕ) (v D ωA ωD : ℝ) (ρ : ℝ × ℝ → ℝ) :
    linearEffectiveFlux N v D ωA ωD ρ = fun x t ↦
      linearEffectiveVelocity N v ωA ωD * ρ (x, t) -
        linearEffectiveDiffusivity N D ωA ωD * deriv (fun y ↦ ρ (y, t)) x := by
  rfl

@[simp, grind =]
theorem linearEffectiveFlux_apply (N : ℕ) (v D ωA ωD : ℝ) (ρ : ℝ × ℝ → ℝ) (x t : ℝ) :
    linearEffectiveFlux N v D ωA ωD ρ x t =
      linearEffectiveVelocity N v ωA ωD * ρ (x, t) -
        linearEffectiveDiffusivity N D ωA ωD * deriv (fun y ↦ ρ (y, t)) x := by
  rfl

/-- Summed motor density $\rho_T(x, t) = \sum_{i=1}^N \rho_i(x, t)$ across all $N$ active
microtubule tracks. -/
def summedTrackDensity {N : ℕ} (ρ : Fin N → ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ i : Fin N, ρ i p

theorem summedTrackDensity_def {N : ℕ} (ρ : Fin N → ℝ × ℝ → ℝ) :
    summedTrackDensity ρ = fun p ↦ ∑ i : Fin N, ρ i p := by
  rfl

@[simp, grind =]
theorem summedTrackDensity_apply {N : ℕ} (ρ : Fin N → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    summedTrackDensity ρ p = ∑ i : Fin N, ρ i p := by
  rfl

/-- Differentiability-guarded predicate that a scalar density field $\rho(x, t)$ classically
satisfies the one-dimensional advection-diffusion equation
$\partial_t \rho = -v \partial_x \rho + D \partial_x^2 \rho$ at $(x, t) \in \mathbb{R}^2$. -/
def IsAdvectionDiffusionAt (v D : ℝ) (ρ : ℝ × ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ ρ (x, s)) t ∧
    DifferentiableAt ℝ (fun y ↦ ρ (y, t)) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ ρ (y, t))) x ∧
    deriv (fun s ↦ ρ (x, s)) t =
      -v * deriv (fun y ↦ ρ (y, t)) x + D * iteratedDeriv 2 (fun y ↦ ρ (y, t)) x

theorem isAdvectionDiffusionAt_def (v D : ℝ) (ρ : ℝ × ℝ → ℝ) :
    IsAdvectionDiffusionAt v D ρ = fun x t ↦
      DifferentiableAt ℝ (fun s ↦ ρ (x, s)) t ∧
        DifferentiableAt ℝ (fun y ↦ ρ (y, t)) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ ρ (y, t))) x ∧
        deriv (fun s ↦ ρ (x, s)) t =
          -v * deriv (fun y ↦ ρ (y, t)) x + D * iteratedDeriv 2 (fun y ↦ ρ (y, t)) x := by
  rfl

@[simp, grind =]
theorem isAdvectionDiffusionAt_iff (v D : ℝ) (ρ : ℝ × ℝ → ℝ) (x t : ℝ) :
    IsAdvectionDiffusionAt v D ρ x t ↔
      DifferentiableAt ℝ (fun s ↦ ρ (x, s)) t ∧
        DifferentiableAt ℝ (fun y ↦ ρ (y, t)) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ ρ (y, t))) x ∧
        deriv (fun s ↦ ρ (x, s)) t =
          -v * deriv (fun y ↦ ρ (y, t)) x + D * iteratedDeriv 2 (fun y ↦ ρ (y, t)) x :=
  Iff.rfl

/-- Negative regularity benchmark certifying that `IsAdvectionDiffusionAt` rejects the spatial
kink $\rho(x, t) = |x|$ at $(0, 0)$ rather than accepting totalized zero derivatives. -/
theorem not_isAdvectionDiffusionAt_abs_zero (v D : ℝ) :
    ¬ IsAdvectionDiffusionAt v D (fun p ↦ |p.1|) 0 0 := by
  intro h
  exact not_differentiableAt_abs_zero h.2.1

/-- Differentiability-guarded predicate that an off-track stationary density $\rho_0$ and an
$N$-tuple of track densities $(\rho_i)_{i=1}^N$ satisfy the coupled $(N + 1)$-equation linear
reaction-drift-diffusion system at $(x, t)$. -/
def IsLinearLaneSystemSolAt (N : ℕ) (v D ωA ωD : ℝ)
    (ρ₀ : ℝ × ℝ → ℝ) (ρ : Fin N → ℝ × ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ ρ₀ (x, s)) t ∧
    (∀ i : Fin N, DifferentiableAt ℝ (fun s ↦ ρ i (x, s)) t) ∧
    (∀ i : Fin N, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ ρ i (z, t)) y) ∧
    (∀ i : Fin N, DifferentiableAt ℝ (deriv (fun y ↦ ρ i (y, t))) x) ∧
    deriv (fun s ↦ ρ₀ (x, s)) t =
      -(N : ℝ) * ωA * ρ₀ (x, t) + ωD * ∑ i : Fin N, ρ i (x, t) ∧
    ∀ i : Fin N,
      deriv (fun s ↦ ρ i (x, s)) t =
        -v * deriv (fun y ↦ ρ i (y, t)) x + D * iteratedDeriv 2 (fun y ↦ ρ i (y, t)) x +
          ωA * ρ₀ (x, t) - ωD * ρ i (x, t)

theorem isLinearLaneSystemSolAt_def (N : ℕ) (v D ωA ωD : ℝ)
    (ρ₀ : ℝ × ℝ → ℝ) (ρ : Fin N → ℝ × ℝ → ℝ) :
    IsLinearLaneSystemSolAt N v D ωA ωD ρ₀ ρ = fun x t ↦
      DifferentiableAt ℝ (fun s ↦ ρ₀ (x, s)) t ∧
        (∀ i : Fin N, DifferentiableAt ℝ (fun s ↦ ρ i (x, s)) t) ∧
        (∀ i : Fin N, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ ρ i (z, t)) y) ∧
        (∀ i : Fin N, DifferentiableAt ℝ (deriv (fun y ↦ ρ i (y, t))) x) ∧
        deriv (fun s ↦ ρ₀ (x, s)) t =
          -(N : ℝ) * ωA * ρ₀ (x, t) + ωD * ∑ i : Fin N, ρ i (x, t) ∧
        ∀ i : Fin N,
          deriv (fun s ↦ ρ i (x, s)) t =
            -v * deriv (fun y ↦ ρ i (y, t)) x + D * iteratedDeriv 2 (fun y ↦ ρ i (y, t)) x +
              ωA * ρ₀ (x, t) - ωD * ρ i (x, t) := by
  rfl

@[simp, grind =]
theorem isLinearLaneSystemSolAt_iff (N : ℕ) (v D ωA ωD : ℝ)
    (ρ₀ : ℝ × ℝ → ℝ) (ρ : Fin N → ℝ × ℝ → ℝ) (x t : ℝ) :
    IsLinearLaneSystemSolAt N v D ωA ωD ρ₀ ρ x t ↔
      DifferentiableAt ℝ (fun s ↦ ρ₀ (x, s)) t ∧
        (∀ i : Fin N, DifferentiableAt ℝ (fun s ↦ ρ i (x, s)) t) ∧
        (∀ i : Fin N, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ ρ i (z, t)) y) ∧
        (∀ i : Fin N, DifferentiableAt ℝ (deriv (fun y ↦ ρ i (y, t))) x) ∧
        deriv (fun s ↦ ρ₀ (x, s)) t =
          -(N : ℝ) * ωA * ρ₀ (x, t) + ωD * ∑ i : Fin N, ρ i (x, t) ∧
        ∀ i : Fin N,
          deriv (fun s ↦ ρ i (x, s)) t =
            -v * deriv (fun y ↦ ρ i (y, t)) x + D * iteratedDeriv 2 (fun y ↦ ρ i (y, t)) x +
              ωA * ρ₀ (x, t) - ωD * ρ i (x, t) :=
  Iff.rfl

/-- Differentiability-guarded predicate that $(\rho_0, \rho_T)$ satisfies the reduced
two-variable linear multi-track reaction-drift-diffusion system at $(x, t)$:
$\partial_t \rho_0 = -N\omega_A \rho_0 + \omega_D \rho_T$ and
$\partial_t \rho_T = -v \partial_x \rho_T + D \partial_x^2 \rho_T + N\omega_A \rho_0 -
\omega_D \rho_T$. -/
def IsLinearMultiTrackSolAt (N : ℕ) (v D ωA ωD : ℝ)
    (ρ₀ ρT : ℝ × ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ ρ₀ (x, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ ρT (x, s)) t ∧
    DifferentiableAt ℝ (fun y ↦ ρT (y, t)) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ ρT (y, t))) x ∧
    deriv (fun s ↦ ρ₀ (x, s)) t = -(N : ℝ) * ωA * ρ₀ (x, t) + ωD * ρT (x, t) ∧
    deriv (fun s ↦ ρT (x, s)) t =
      -v * deriv (fun y ↦ ρT (y, t)) x + D * iteratedDeriv 2 (fun y ↦ ρT (y, t)) x +
        (N : ℝ) * ωA * ρ₀ (x, t) - ωD * ρT (x, t)

theorem isLinearMultiTrackSolAt_def (N : ℕ) (v D ωA ωD : ℝ) (ρ₀ ρT : ℝ × ℝ → ℝ) :
    IsLinearMultiTrackSolAt N v D ωA ωD ρ₀ ρT = fun x t ↦
      DifferentiableAt ℝ (fun s ↦ ρ₀ (x, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ ρT (x, s)) t ∧
        DifferentiableAt ℝ (fun y ↦ ρT (y, t)) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ ρT (y, t))) x ∧
        deriv (fun s ↦ ρ₀ (x, s)) t = -(N : ℝ) * ωA * ρ₀ (x, t) + ωD * ρT (x, t) ∧
        deriv (fun s ↦ ρT (x, s)) t =
          -v * deriv (fun y ↦ ρT (y, t)) x + D * iteratedDeriv 2 (fun y ↦ ρT (y, t)) x +
            (N : ℝ) * ωA * ρ₀ (x, t) - ωD * ρT (x, t) := by
  rfl

@[simp, grind =]
theorem isLinearMultiTrackSolAt_iff (N : ℕ) (v D ωA ωD : ℝ)
    (ρ₀ ρT : ℝ × ℝ → ℝ) (x t : ℝ) :
    IsLinearMultiTrackSolAt N v D ωA ωD ρ₀ ρT x t ↔
      DifferentiableAt ℝ (fun s ↦ ρ₀ (x, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ ρT (x, s)) t ∧
        DifferentiableAt ℝ (fun y ↦ ρT (y, t)) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ ρT (y, t))) x ∧
        deriv (fun s ↦ ρ₀ (x, s)) t = -(N : ℝ) * ωA * ρ₀ (x, t) + ωD * ρT (x, t) ∧
        deriv (fun s ↦ ρT (x, s)) t =
          -v * deriv (fun y ↦ ρT (y, t)) x + D * iteratedDeriv 2 (fun y ↦ ρT (y, t)) x +
            (N : ℝ) * ωA * ρ₀ (x, t) - ωD * ρT (x, t) :=
  Iff.rfl

end Definitions

section LaneAggregation

/-- Summing the $N$ individual track densities $\rho_T = \sum_{i=1}^N \rho_i$ reduces any
solution of the $(N + 1)$-equation linear lane system to a solution of the closed two-variable
system for $(\rho_0, \rho_T)$. -/
theorem isLinearMultiTrackSolAt_summedTrackDensity {N : ℕ} {v D ωA ωD : ℝ}
    {ρ₀ : ℝ × ℝ → ℝ} {ρ : Fin N → ℝ × ℝ → ℝ} {x t : ℝ}
    (hlane : IsLinearLaneSystemSolAt N v D ωA ωD ρ₀ ρ x t) :
    IsLinearMultiTrackSolAt N v D ωA ωD ρ₀ (summedTrackDensity ρ) x t := by
  rcases hlane with ⟨ht₀, ht_i, hx_nhds, hx₂_i, h_eq₀, h_eq_i⟩
  have h_sum_t : (fun s ↦ summedTrackDensity ρ (x, s)) =
      ∑ i : Fin N, fun s ↦ ρ i (x, s) := by
    ext s; simp
  have h_sum_x : (fun y ↦ summedTrackDensity ρ (y, t)) =
      ∑ i : Fin N, fun y ↦ ρ i (y, t) := by
    ext y; simp
  have hx_all : ∀ᶠ y in 𝓝 x, ∀ i : Fin N, DifferentiableAt ℝ (fun z ↦ ρ i (z, t)) y :=
    Filter.eventually_all.mpr hx_nhds
  have hd_ev : deriv (fun y ↦ summedTrackDensity ρ (y, t)) =ᶠ[𝓝 x]
      fun y ↦ ∑ i : Fin N, deriv (fun z ↦ ρ i (z, t)) y := by
    filter_upwards [hx_all] with y hy
    rw [h_sum_x]
    exact deriv_sum fun i _ ↦ hy i
  have hd_sum_fn : (fun y ↦ ∑ i : Fin N, deriv (fun z ↦ ρ i (z, t)) y) =
      ∑ i : Fin N, deriv (fun z ↦ ρ i (z, t)) := by
    ext y; simp
  have hx₂_sum_rhs : DifferentiableAt ℝ
      (fun y ↦ ∑ i : Fin N, deriv (fun z ↦ ρ i (z, t)) y) x := by
    rw [hd_sum_fn]
    exact DifferentiableAt.sum fun i _ ↦ hx₂_i i
  have hx₂_sum : DifferentiableAt ℝ (deriv (fun y ↦ summedTrackDensity ρ (y, t))) x :=
    (hx₂_sum_rhs.hasDerivAt.congr_of_eventuallyEq hd_ev).differentiableAt
  have hd₁_at_x : deriv (fun y ↦ summedTrackDensity ρ (y, t)) x =
      ∑ i : Fin N, deriv (fun z ↦ ρ i (z, t)) x :=
    hd_ev.self_of_nhds
  have hd₂_at_x : iteratedDeriv 2 (fun y ↦ summedTrackDensity ρ (y, t)) x =
      ∑ i : Fin N, iteratedDeriv 2 (fun z ↦ ρ i (z, t)) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_ev.deriv_eq, hd_sum_fn,
      deriv_sum fun i _ ↦ hx₂_i i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  refine ⟨ht₀, ?_, ?_, hx₂_sum, ?_, ?_⟩
  · rw [h_sum_t]
    exact DifferentiableAt.sum fun i _ ↦ ht_i i
  · rw [h_sum_x]
    exact DifferentiableAt.sum fun i _ ↦ (hx_nhds i).self_of_nhds
  · simpa [summedTrackDensity_apply] using h_eq₀
  · have hdt : deriv (fun s ↦ summedTrackDensity ρ (x, s)) t =
        ∑ i : Fin N, deriv (fun s ↦ ρ i (x, s)) t := by
      rw [h_sum_t]
      exact deriv_sum fun i _ ↦ ht_i i
    rw [hdt, hd₁_at_x, hd₂_at_x, summedTrackDensity_apply]
    calc
      (∑ i : Fin N, deriv (fun s ↦ ρ i (x, s)) t) =
          ∑ i : Fin N, (-v * deriv (fun y ↦ ρ i (y, t)) x +
            D * iteratedDeriv 2 (fun y ↦ ρ i (y, t)) x +
            ωA * ρ₀ (x, t) - ωD * ρ i (x, t)) :=
        Finset.sum_congr rfl fun i _ ↦ h_eq_i i
      _ = (∑ i : Fin N, -v * deriv (fun y ↦ ρ i (y, t)) x) +
            (∑ i : Fin N, D * iteratedDeriv 2 (fun y ↦ ρ i (y, t)) x) +
            (∑ _i : Fin N, ωA * ρ₀ (x, t)) -
            ∑ i : Fin N, ωD * ρ i (x, t) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = -v * (∑ i : Fin N, deriv (fun y ↦ ρ i (y, t)) x) +
            D * (∑ i : Fin N, iteratedDeriv 2 (fun y ↦ ρ i (y, t)) x) +
            (N : ℝ) * ωA * ρ₀ (x, t) -
            ωD * ∑ i : Fin N, ρ i (x, t) := by
        simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

end LaneAggregation

section ReactionBalanceAndProjection

/-- Equivalence between vanishing net attachment-detachment rate
$-(N\omega_A)\rho_0 + \omega_D\rho_T = 0$ and the quasi-stationary ratio
$\rho_0 = \frac{\omega_D}{N\omega_A}\rho_T$ for $N \ge 1$ and $\omega_A \ne 0$. -/
theorem linear_reaction_balance_iff {N : ℕ} (hN : 1 ≤ N) {ωA : ℝ} (hωA : ωA ≠ 0)
    (ωD ρ₀ ρT : ℝ) :
    -(N : ℝ) * ωA * ρ₀ + ωD * ρT = 0 ↔ ρ₀ = ωD / ((N : ℝ) * ωA) * ρT := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod : (N : ℝ) * ωA ≠ 0 := mul_ne_zero hN_ne hωA
  constructor
  · intro hbal
    have h1 : (N : ℝ) * ωA * ρ₀ = ωD * ρT := by linarith
    calc
      ρ₀ = ((N : ℝ) * ωA * ρ₀) / ((N : ℝ) * ωA) := by field_simp [hprod]
      _ = (ωD * ρT) / ((N : ℝ) * ωA) := by rw [h1]
      _ = ωD / ((N : ℝ) * ωA) * ρT := by ring
  · intro hratio
    rw [hratio]
    field_simp [hprod]
    ring

/-- On the quasi-stationary reaction equilibrium manifold
$\rho_0 = \frac{\omega_D}{N\omega_A}\rho_T$ with total density $\rho = \rho_0 + \rho_T$, the
on-track and off-track densities are partitioned in terms of $\rho$ as
$\rho_T = \frac{N\omega_A}{N\omega_A + \omega_D}\rho$ and
$\rho_0 = \frac{\omega_D}{N\omega_A + \omega_D}\rho$. -/
theorem linear_equilibrium_partition {N : ℕ} (hN : 1 ≤ N) {ωA ωD : ℝ}
    (hωA : 0 < ωA) (hωD : 0 ≤ ωD) {ρ₀ ρT : ℝ}
    (hbal : ρ₀ = ωD / ((N : ℝ) * ωA) * ρT) :
    ρT = linearOnTrackFraction N ωA ωD * (ρ₀ + ρT) ∧
      ρ₀ = ωD / ((N : ℝ) * ωA + ωD) * (ρ₀ + ρT) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hprod : 0 < (N : ℝ) * ωA := mul_pos hN_pos hωA
  have hdenom : 0 < (N : ℝ) * ωA + ωD := by linarith
  have hprod_ne : (N : ℝ) * ωA ≠ 0 := ne_of_gt hprod
  have hdenom_ne : (N : ℝ) * ωA + ωD ≠ 0 := ne_of_gt hdenom
  rw [linearOnTrackFraction_apply, hbal]
  refine ⟨?_, ?_⟩ <;> { field_simp [hprod_ne, hdenom_ne]; ring }

/-- Conservation of total density $\rho = \rho_0 + \rho_T$ in the two-variable linear
multi-track system: attachment and detachment reaction rates cancel identically upon summation. -/
theorem linear_total_conservation {N : ℕ} {v D ωA ωD : ℝ} {ρ₀ ρT : ℝ × ℝ → ℝ} {x t : ℝ}
    (hsol : IsLinearMultiTrackSolAt N v D ωA ωD ρ₀ ρT x t) :
    deriv (fun s ↦ (ρ₀ + ρT) (x, s)) t =
      -v * deriv (fun y ↦ ρT (y, t)) x + D * iteratedDeriv 2 (fun y ↦ ρT (y, t)) x := by
  rcases hsol with ⟨ht₀, htT, _, _, h₀, hT⟩
  have hsum : deriv (fun s ↦ ρ₀ (x, s) + ρT (x, s)) t =
      deriv (fun s ↦ ρ₀ (x, s)) t + deriv (fun s ↦ ρT (x, s)) t :=
    deriv_add ht₀ htT
  change deriv (fun s ↦ ρ₀ (x, s) + ρT (x, s)) t = _
  rw [hsum, h₀, hT]
  ring

/-- Quasi-stationary projection: combining the total-density conservation law
$\partial_t(\rho_0 + \rho_T) = -v\partial_x\rho_T + D\partial_x^2\rho_T$ with local reaction
equilibrium $\rho_0 = \frac{\omega_D}{N\omega_A}\rho_T$ yields the effective single-variable
advection-diffusion equation for $\rho = \rho_0 + \rho_T$. -/
theorem linear_quasiStationary_pde {N : ℕ} (hN : 1 ≤ N) {v D ωA ωD : ℝ}
    (hωA : 0 < ωA) (hωD : 0 ≤ ωD) {ρ₀ ρT : ℝ × ℝ → ℝ} {x t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ (ρ₀ + ρT) (x, s)) t)
    (hxT₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ ρT (z, t)) y)
    (hxT₂ : DifferentiableAt ℝ (deriv (fun y ↦ ρT (y, t))) x)
    (hcons : deriv (fun s ↦ (ρ₀ + ρT) (x, s)) t =
      -v * deriv (fun y ↦ ρT (y, t)) x + D * iteratedDeriv 2 (fun y ↦ ρT (y, t)) x)
    (hbal : ∀ᶠ y in 𝓝 x, ρ₀ (y, t) = ωD / ((N : ℝ) * ωA) * ρT (y, t)) :
    IsAdvectionDiffusionAt (linearEffectiveVelocity N v ωA ωD)
      (linearEffectiveDiffusivity N D ωA ωD) (ρ₀ + ρT) x t := by
  set c : ℝ := linearOnTrackFraction N ωA ωD
  have hc_pos : 0 < c := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    exact div_pos (mul_pos hN_pos hωA) (by linarith [mul_pos hN_pos hωA])
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hrel : (fun y ↦ ρT (y, t)) =ᶠ[𝓝 x] fun y ↦ c * (ρ₀ + ρT) (y, t) := by
    filter_upwards [hbal] with y hy
    exact (linear_equilibrium_partition hN hωA hωD hy).1
  have hinv : (fun y ↦ (ρ₀ + ρT) (y, t)) =ᶠ[𝓝 x] fun y ↦ c⁻¹ * ρT (y, t) := by
    filter_upwards [hrel] with y hy
    rw [hy, inv_mul_cancel_left₀ hc_ne]
  have hx_sum₁ : DifferentiableAt ℝ (fun y ↦ (ρ₀ + ρT) (y, t)) x :=
    (((hxT₁.self_of_nhds).const_mul c⁻¹).hasDerivAt.congr_of_eventuallyEq hinv).differentiableAt
  have hd_inv : deriv (fun y ↦ (ρ₀ + ρT) (y, t)) =ᶠ[𝓝 x]
      fun y ↦ c⁻¹ * deriv (fun z ↦ ρT (z, t)) y := by
    filter_upwards [hinv.eventually_nhds, hxT₁] with y hy hy_diff
    have hy' : (fun z ↦ (ρ₀ + ρT) (z, t)) =ᶠ[𝓝 y] fun z ↦ c⁻¹ * ρT (z, t) := hy
    rw [hy'.deriv_eq, deriv_const_mul c⁻¹ hy_diff]
  have hx_sum₂ : DifferentiableAt ℝ (deriv (fun y ↦ (ρ₀ + ρT) (y, t))) x :=
    ((hxT₂.const_mul c⁻¹).hasDerivAt.congr_of_eventuallyEq hd_inv).differentiableAt
  have hd₁ : deriv (fun y ↦ ρT (y, t)) x = c * deriv (fun y ↦ (ρ₀ + ρT) (y, t)) x := by
    have hd_x : deriv (fun y ↦ (ρ₀ + ρT) (y, t)) x = c⁻¹ * deriv (fun y ↦ ρT (y, t)) x :=
      hd_inv.self_of_nhds
    rw [hd_x, mul_inv_cancel_left₀ hc_ne]
  have hd₂ : iteratedDeriv 2 (fun y ↦ ρT (y, t)) x =
      c * iteratedDeriv 2 (fun y ↦ (ρ₀ + ρT) (y, t)) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      hd_inv.deriv_eq, deriv_const_mul c⁻¹ hxT₂, mul_inv_cancel_left₀ hc_ne]
  refine ⟨ht, hx_sum₁, hx_sum₂, ?_⟩
  rw [hcons, hd₁, hd₂, linearEffectiveVelocity_apply, linearEffectiveDiffusivity_apply]
  ring

/-- Fast-reaction $\delta$-perturbation identity: under rescaled transition rates
$\omega_A / \delta$ and $\omega_D / \delta$ ($\delta \ne 0$), adding the unique zero-sum
first-order fluctuation $(\delta \mu_0, \delta \mu_T)$ with $\mu_T = -\mu_0$ to the leading-order
equilibrium partition $(\rho_{0,0}, \rho_{T,0})$ preserves the total density $\rho$ identically
while balancing a nonzero time derivative $\partial_t \rho_{0,0}$. -/
theorem linear_fastReaction_fluctuation {N : ℕ} (hN : 1 ≤ N) {ωA ωD δ : ℝ}
    (hωA : 0 < ωA) (hωD : 0 ≤ ωD) (hδ : δ ≠ 0) {ρ : ℝ × ℝ → ℝ} {x t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ ρ (x, s)) t) :
    let ρT₀ : ℝ × ℝ → ℝ := fun p ↦ linearOnTrackFraction N ωA ωD * ρ p
    let ρ₀₀ : ℝ × ℝ → ℝ := fun p ↦ ωD / ((N : ℝ) * ωA + ωD) * ρ p
    let μ₀ : ℝ := -deriv (fun s ↦ ρ₀₀ (x, s)) t / ((N : ℝ) * ωA + ωD)
    let μT : ℝ := -μ₀
    DifferentiableAt ℝ (fun s ↦ ρ₀₀ (x, s)) t ∧
      deriv (fun s ↦ ρ₀₀ (x, s)) t =
        ωD / ((N : ℝ) * ωA + ωD) * deriv (fun s ↦ ρ (x, s)) t ∧
      (ρ₀₀ (x, t) + δ * μ₀) + (ρT₀ (x, t) + δ * μT) = ρ (x, t) ∧
      deriv (fun s ↦ ρ₀₀ (x, s)) t =
        -(N : ℝ) * (ωA / δ) * (ρ₀₀ (x, t) + δ * μ₀) +
          (ωD / δ) * (ρT₀ (x, t) + δ * μT) := by
  intro ρT₀ ρ₀₀ μ₀ μT
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hdenom : 0 < (N : ℝ) * ωA + ωD := by linarith [mul_pos hN_pos hωA]
  have hdenom_ne : (N : ℝ) * ωA + ωD ≠ 0 := ne_of_gt hdenom
  refine ⟨ht.const_mul (ωD / ((N : ℝ) * ωA + ωD)),
    deriv_const_mul (ωD / ((N : ℝ) * ωA + ωD)) ht, ?_, ?_⟩
  · dsimp only [ρT₀, ρ₀₀, μT]
    rw [linearOnTrackFraction_apply]
    field_simp [hdenom_ne]
    ring
  · dsimp only [ρT₀, ρ₀₀, μ₀, μT]
    rw [linearOnTrackFraction_apply]
    field_simp [hdenom_ne, hδ]
    ring

/-- Along the quasi-stationary reaction equilibrium manifold, the on-track advective-diffusive
flux $v \rho_T - D \partial_x \rho_T$ equals the effective linear flux of the total density
$\rho = \rho_0 + \rho_T$. -/
theorem linear_quasiStationary_flux {N : ℕ} (hN : 1 ≤ N) {v D ωA ωD : ℝ}
    (hωA : 0 < ωA) (hωD : 0 ≤ ωD) {ρ₀ ρT : ℝ × ℝ → ℝ} {x t : ℝ}
    (hbal : ∀ᶠ y in 𝓝 x, ρ₀ (y, t) = ωD / ((N : ℝ) * ωA) * ρT (y, t))
    (hxT₁ : DifferentiableAt ℝ (fun y ↦ ρT (y, t)) x) :
    v * ρT (x, t) - D * deriv (fun y ↦ ρT (y, t)) x =
      linearEffectiveFlux N v D ωA ωD (ρ₀ + ρT) x t := by
  set c : ℝ := linearOnTrackFraction N ωA ωD
  have hc_pos : 0 < c := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    exact div_pos (mul_pos hN_pos hωA) (by linarith [mul_pos hN_pos hωA])
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hrel : (fun y ↦ ρT (y, t)) =ᶠ[𝓝 x] fun y ↦ c * (ρ₀ + ρT) (y, t) := by
    filter_upwards [hbal] with y hy
    exact (linear_equilibrium_partition hN hωA hωD hy).1
  have hinv : (fun y ↦ (ρ₀ + ρT) (y, t)) =ᶠ[𝓝 x] fun y ↦ c⁻¹ * ρT (y, t) := by
    filter_upwards [hrel] with y hy
    rw [hy, inv_mul_cancel_left₀ hc_ne]
  have hd_inv : deriv (fun y ↦ (ρ₀ + ρT) (y, t)) x = c⁻¹ * deriv (fun y ↦ ρT (y, t)) x := by
    rw [hinv.deriv_eq, deriv_const_mul c⁻¹ hxT₁]
  have hd₁ : deriv (fun y ↦ ρT (y, t)) x = c * deriv (fun y ↦ (ρ₀ + ρT) (y, t)) x := by
    rw [hd_inv, mul_inv_cancel_left₀ hc_ne]
  have hrel_x : ρT (x, t) = c * (ρ₀ + ρT) (x, t) := hrel.self_of_nhds
  rw [hrel_x, hd₁, linearEffectiveFlux_apply, linearEffectiveVelocity_apply,
    linearEffectiveDiffusivity_apply]
  ring

/-- Spatial derivative of the effective macroscopic flux:
$\partial_x J = v_{\mathrm{eff}}(N)\partial_x\rho - D_{\mathrm{eff}}(N)\partial_x^2\rho$. -/
theorem deriv_linearEffectiveFlux (N : ℕ) (v D ωA ωD : ℝ) {ρ : ℝ × ℝ → ℝ} {x t : ℝ}
    (hx₁ : DifferentiableAt ℝ (fun y ↦ ρ (y, t)) x)
    (hx₂ : DifferentiableAt ℝ (deriv (fun y ↦ ρ (y, t))) x) :
    deriv (fun y ↦ linearEffectiveFlux N v D ωA ωD ρ y t) x =
      linearEffectiveVelocity N v ωA ωD * deriv (fun y ↦ ρ (y, t)) x -
        linearEffectiveDiffusivity N D ωA ωD * iteratedDeriv 2 (fun y ↦ ρ (y, t)) x := by
  have hfn : (fun y ↦ linearEffectiveFlux N v D ωA ωD ρ y t) =
      (fun y ↦ linearEffectiveVelocity N v ωA ωD * ρ (y, t)) -
        fun y ↦ linearEffectiveDiffusivity N D ωA ωD * deriv (fun z ↦ ρ (z, t)) y :=
    funext fun y ↦ linearEffectiveFlux_apply N v D ωA ωD ρ y t
  have hsub := ((hx₁.hasDerivAt.const_mul (linearEffectiveVelocity N v ωA ωD)).sub
    (hx₂.hasDerivAt.const_mul (linearEffectiveDiffusivity N D ωA ωD))).deriv
  rw [hfn, hsub, iteratedDeriv_succ, iteratedDeriv_one]

/-- Continuity-equation characterization of the projected linear multi-track PDE: under temporal
and twice-spatial differentiability at $(x, t)$, the effective advection-diffusion equation holds
if and only if $\partial_t \rho(x, t) = -\partial_x J(x, t)$. -/
theorem isAdvectionDiffusionAt_linearEffective_iff_flux (N : ℕ) (v D ωA ωD : ℝ)
    {ρ : ℝ × ℝ → ℝ} {x t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ ρ (x, s)) t)
    (hx₁ : DifferentiableAt ℝ (fun y ↦ ρ (y, t)) x)
    (hx₂ : DifferentiableAt ℝ (deriv (fun y ↦ ρ (y, t))) x) :
    IsAdvectionDiffusionAt (linearEffectiveVelocity N v ωA ωD)
        (linearEffectiveDiffusivity N D ωA ωD) ρ x t ↔
      deriv (fun s ↦ ρ (x, s)) t =
        -deriv (fun y ↦ linearEffectiveFlux N v D ωA ωD ρ y t) x := by
  rw [isAdvectionDiffusionAt_iff, deriv_linearEffectiveFlux N v D ωA ωD hx₁ hx₂]
  constructor
  · rintro ⟨_, _, _, hpde⟩
    linarith
  · intro hflux
    exact ⟨ht, hx₁, hx₂, by linarith⟩

end ReactionBalanceAndProjection

section LargeNSaturationAndWitnesses

/-- Scalar homogeneity of the effective flux $J(c \rho) = c J(\rho)$, reflecting linear scaling
of flux with motor concentration. -/
theorem linearEffectiveFlux_smul (N : ℕ) (v D ωA ωD c : ℝ) (ρ : ℝ × ℝ → ℝ) (x t : ℝ) :
    linearEffectiveFlux N v D ωA ωD (c • ρ) x t =
      c * linearEffectiveFlux N v D ωA ωD ρ x t := by
  simp only [linearEffectiveFlux_apply, Pi.smul_apply, smul_eq_mul, deriv_const_mul_field]
  ring

/-- Superposition of the effective linear flux across two spatially differentiable density
profiles. -/
theorem linearEffectiveFlux_add (N : ℕ) (v D ωA ωD : ℝ) {ρ₁ ρ₂ : ℝ × ℝ → ℝ} {x t : ℝ}
    (hx₁ : DifferentiableAt ℝ (fun y ↦ ρ₁ (y, t)) x)
    (hx₂ : DifferentiableAt ℝ (fun y ↦ ρ₂ (y, t)) x) :
    linearEffectiveFlux N v D ωA ωD (ρ₁ + ρ₂) x t =
      linearEffectiveFlux N v D ωA ωD ρ₁ x t + linearEffectiveFlux N v D ωA ωD ρ₂ x t := by
  simp only [linearEffectiveFlux_apply, Pi.add_apply]
  rw [show (fun y ↦ ρ₁ (y, t) + ρ₂ (y, t)) = (fun y ↦ ρ₁ (y, t)) + (fun y ↦ ρ₂ (y, t)) from rfl,
    deriv_add hx₁ hx₂]
  ring

/-- On a spatially uniform density profile $\rho(x, t) = c$, the effective flux reduces to pure
linear drift $v_{\mathrm{eff}}(N) c$. -/
theorem linearEffectiveFlux_const (N : ℕ) (v D ωA ωD c x t : ℝ) :
    linearEffectiveFlux N v D ωA ωD (fun _ ↦ c) x t =
      linearEffectiveVelocity N v ωA ωD * c := by
  simp [deriv_const]

/-- For a single track ($N = 1$) with zero detachment ($\omega_D = 0$) and $\omega_A \ne 0$, the
effective flux coincides with the unattenuated single-track flux $v\rho - D\partial_x\rho$. -/
theorem linearEffectiveFlux_singleTrack_noDetach (v D : ℝ) {ωA : ℝ} (hωA : ωA ≠ 0)
    (ρ : ℝ × ℝ → ℝ) (x t : ℝ) :
    linearEffectiveFlux 1 v D ωA 0 ρ x t =
      v * ρ (x, t) - D * deriv (fun y ↦ ρ (y, t)) x := by
  simp [hωA]

/-- Positivity of the linear on-track fraction for $N \ge 1$, $\omega_A > 0$, $\omega_D \ge 0$. -/
lemma linearOnTrackFraction_pos {N : ℕ} (hN : 1 ≤ N) {ωA ωD : ℝ}
    (hωA : 0 < ωA) (hωD : 0 ≤ ωD) :
    0 < linearOnTrackFraction N ωA ωD := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  exact div_pos (mul_pos hN_pos hωA) (by linarith [mul_pos hN_pos hωA])

/-- Strict upper bound $\frac{N\omega_A}{N\omega_A + \omega_D} < 1$ whenever $\omega_A \ge 0$
and $\omega_D > 0$. -/
lemma linearOnTrackFraction_lt_one (N : ℕ) {ωA ωD : ℝ} (hωA : 0 ≤ ωA) (hωD : 0 < ωD) :
    linearOnTrackFraction N ωA ωD < 1 := by
  have h1 : 0 ≤ (N : ℝ) * ωA := mul_nonneg (Nat.cast_nonneg N) hωA
  rw [linearOnTrackFraction_apply, div_lt_one (by linarith)]
  linarith

/-- Adding microtubule tracks strictly increases the equilibrium on-track fraction when
$\omega_A > 0$ and $\omega_D > 0$. -/
theorem linearOnTrackFraction_strictMono {ωA ωD : ℝ} (hωA : 0 < ωA) (hωD : 0 < ωD) :
    StrictMono (fun N : ℕ ↦ linearOnTrackFraction N ωA ωD) := by
  intro N₁ N₂ hlt
  dsimp only
  have hN12 : (N₁ : ℝ) < (N₂ : ℝ) := Nat.cast_lt.mpr hlt
  have hd₁ : 0 < (N₁ : ℝ) * ωA + ωD := by linarith [mul_nonneg (Nat.cast_nonneg N₁) hωA.le]
  have hd₂ : 0 < (N₂ : ℝ) * ωA + ωD := by linarith [mul_nonneg (Nat.cast_nonneg N₂) hωA.le]
  have hAD : 0 < ωA * ωD := mul_pos hωA hωD
  rw [linearOnTrackFraction_apply, linearOnTrackFraction_apply, div_lt_div_iff₀ hd₁ hd₂]
  nlinarith

/-- As the track count $N \to \infty$, the equilibrium on-track fraction converges to $1$,
showing that the linear multi-track model saturates without a jamming phase transition. -/
theorem tendsto_linearOnTrackFraction_atTop {ωA : ℝ} (hωA : 0 < ωA) (ωD : ℝ) :
    Tendsto (fun N : ℕ ↦ linearOnTrackFraction N ωA ωD) atTop (𝓝 1) := by
  have h_inv : Tendsto (fun N : ℕ ↦ (ωD / ωA) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_den : Tendsto (fun N : ℕ ↦ (1 : ℝ) + (ωD / ωA) / (N : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add h_inv
  have h_quot : Tendsto (fun N : ℕ ↦ ((1 : ℝ) + (ωD / ωA) / (N : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using h_den.inv₀ one_ne_zero
  refine h_quot.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hωA_ne : ωA ≠ 0 := ne_of_gt hωA
  rw [linearOnTrackFraction_apply]
  field_simp [hN_ne, hωA_ne]

/-- Asymptotic convergence $v_{\mathrm{eff}}(N) \to v$ and $D_{\mathrm{eff}}(N) \to D$ as
$N \to \infty$ in the linear multi-track model. -/
theorem tendsto_linearEffectiveParams_atTop (v D : ℝ) {ωA : ℝ} (hωA : 0 < ωA) (ωD : ℝ) :
    Tendsto (fun N : ℕ ↦ linearEffectiveVelocity N v ωA ωD) atTop (𝓝 v) ∧
      Tendsto (fun N : ℕ ↦ linearEffectiveDiffusivity N D ωA ωD) atTop (𝓝 D) := by
  have hfrac := tendsto_linearOnTrackFraction_atTop hωA ωD
  refine ⟨?_, ?_⟩
  · simpa using tendsto_const_nhds.mul hfrac
  · simpa using tendsto_const_nhds.mul hfrac

/-- Large-$N$ flux saturation: as $N \to \infty$ ($\omega_A > 0$), the effective multi-track flux
converges pointwise to $v\rho - D\partial_x\rho$, identical to the flux of a single track where
particles never detach (`linearEffectiveFlux 1 v D ωA 0 ρ x t`). -/
theorem tendsto_linearEffectiveFlux_atTop (v D : ℝ) {ωA : ℝ} (hωA : 0 < ωA) (ωD : ℝ)
    (ρ : ℝ × ℝ → ℝ) (x t : ℝ) :
    Tendsto (fun N : ℕ ↦ linearEffectiveFlux N v D ωA ωD ρ x t) atTop
        (𝓝 (v * ρ (x, t) - D * deriv (fun y ↦ ρ (y, t)) x)) ∧
      Tendsto (fun N : ℕ ↦ linearEffectiveFlux N v D ωA ωD ρ x t) atTop
        (𝓝 (linearEffectiveFlux 1 v D ωA 0 ρ x t)) := by
  rcases tendsto_linearEffectiveParams_atTop v D hωA ωD with ⟨hv, hD⟩
  have hlim : Tendsto (fun N : ℕ ↦ linearEffectiveFlux N v D ωA ωD ρ x t) atTop
      (𝓝 (v * ρ (x, t) - D * deriv (fun y ↦ ρ (y, t)) x)) := by
    exact (hv.mul tendsto_const_nhds).sub (hD.mul tendsto_const_nhds)
  refine ⟨hlim, ?_⟩
  rwa [linearEffectiveFlux_singleTrack_noDetach v D (ne_of_gt hωA) ρ x t]

/-- Exponential dispersion mode $\rho(x, t) = \exp(x + (D - v) t)$ classically solving the
advection-diffusion PDE $\partial_t \rho = -v \partial_x \rho + D \partial_x^2 \rho$ at every
point $(x, t)$. -/
theorem isAdvectionDiffusionAt_exp_mode (v D x t : ℝ) :
    IsAdvectionDiffusionAt v D (fun p ↦ Real.exp (p.1 + (D - v) * p.2)) x t := by
  have ht_inner : HasDerivAt (fun s ↦ x + (D - v) * s) (D - v) t := by
    simpa using (hasDerivAt_id t).const_mul (D - v) |>.const_add x
  have ht_exp : HasDerivAt (fun s ↦ Real.exp (x + (D - v) * s))
      (Real.exp (x + (D - v) * t) * (D - v)) t :=
    ht_inner.exp
  have hx_exp : ∀ y : ℝ, HasDerivAt (fun z ↦ Real.exp (z + (D - v) * t))
      (Real.exp (y + (D - v) * t)) y := by
    intro y
    have hy : HasDerivAt (fun z ↦ z + (D - v) * t) 1 y := by
      simpa using (hasDerivAt_id y).add_const ((D - v) * t)
    simpa using hy.exp
  have hd₁_fn : deriv (fun z ↦ Real.exp (z + (D - v) * t)) =
      fun y ↦ Real.exp (y + (D - v) * t) :=
    funext fun y ↦ (hx_exp y).deriv
  refine ⟨ht_exp.differentiableAt, (hx_exp x).differentiableAt, ?_, ?_⟩
  · rw [hd₁_fn]
    exact (hx_exp x).differentiableAt
  · rw [ht_exp.deriv, iteratedDeriv_succ, iteratedDeriv_one, hd₁_fn, (hx_exp x).deriv]
    ring

/-- Stationary non-vacuity witness: the uniform state $(\rho_0, \rho_i) = (\omega_D, \omega_A)$
with summed track density $\rho_T = N\omega_A$ satisfies the $(N + 1)$-equation lane system,
the reduced two-variable system, and the effective advection-diffusion equation. -/
theorem exists_linearMultiTrack_stationary_witness {N : ℕ} (hN : 1 ≤ N) (v D : ℝ)
    {ωA ωD : ℝ} (hωA : 0 < ωA) (hωD : 0 ≤ ωD) :
    ∃ (ρ₀ : ℝ × ℝ → ℝ) (ρ : Fin N → ℝ × ℝ → ℝ), ∀ x t : ℝ,
      0 ≤ ρ₀ (x, t) ∧ 0 < summedTrackDensity ρ (x, t) ∧
        IsLinearLaneSystemSolAt N v D ωA ωD ρ₀ ρ x t ∧
        IsLinearMultiTrackSolAt N v D ωA ωD ρ₀ (summedTrackDensity ρ) x t ∧
        IsAdvectionDiffusionAt (linearEffectiveVelocity N v ωA ωD)
          (linearEffectiveDiffusivity N D ωA ωD) (ρ₀ + summedTrackDensity ρ) x t := by
  refine ⟨fun _ ↦ ωD, fun _ _ ↦ ωA, fun x t ↦ ?_⟩
  have hsum_val : ∀ p : ℝ × ℝ,
      summedTrackDensity (fun _ : Fin N ↦ fun _ : ℝ × ℝ ↦ ωA) p = (N : ℝ) * ωA := by
    intro p
    simp
  have hd_zero : deriv (fun _ : ℝ ↦ ωA) = fun _ ↦ 0 :=
    funext fun y ↦ deriv_const y ωA
  have hlane : IsLinearLaneSystemSolAt N v D ωA ωD
      (fun _ ↦ ωD) (fun _ _ ↦ ωA) x t := by
    refine ⟨differentiableAt_const ωD, fun _ ↦ differentiableAt_const ωA,
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ differentiableAt_const ωA,
      fun _ ↦ ?_, ?_, fun _ ↦ ?_⟩
    · rw [hd_zero]; exact differentiableAt_const 0
    · simp only [deriv_const', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    · simp only [deriv_const', iteratedDeriv_const, Nat.succ_ne_zero, ↓reduceIte]
      ring
  have hmulti := isLinearMultiTrackSolAt_summedTrackDensity hlane
  have hcons := linear_total_conservation hmulti
  have hbal : ∀ y : ℝ, ωD = ωD / ((N : ℝ) * ωA) *
      summedTrackDensity (fun _ : Fin N ↦ fun _ : ℝ × ℝ ↦ ωA) (y, t) := by
    intro y
    rw [hsum_val]
    have hprod : (N : ℝ) * ωA ≠ 0 :=
      ne_of_gt (mul_pos (Nat.cast_pos.mpr (by omega)) hωA)
    field_simp [hprod]
  have hpde : IsAdvectionDiffusionAt (linearEffectiveVelocity N v ωA ωD)
      (linearEffectiveDiffusivity N D ωA ωD)
      ((fun _ ↦ ωD) + summedTrackDensity (fun _ : Fin N ↦ fun _ : ℝ × ℝ ↦ ωA)) x t := by
    refine linear_quasiStationary_pde hN hωA hωD
      (hmulti.1.add hmulti.2.1) ?_ hmulti.2.2.2.1 hcons (Filter.Eventually.of_forall hbal)
    exact Filter.Eventually.of_forall fun y ↦ by
      rw [funext fun z ↦ hsum_val (z, t)]
      exact differentiableAt_const ((N : ℝ) * ωA)
  refine ⟨hωD, ?_, hlane, hmulti, hpde⟩
  rw [hsum_val]
  exact mul_pos (Nat.cast_pos.mpr (by omega)) hωA

/-- Non-constant, time-dependent witness for the quasi-stationary reduction: for $N \ge 1$,
$v \ne D$, $\omega_A > 0$, and $\omega_D > 0$, the exponential mode
$\rho(x, t) = \exp(x + (D_{\mathrm{eff}} - v_{\mathrm{eff}}) t)$ partitioned into positive
equilibrium components $(\rho_0, \rho_T)$ satisfies total conservation, reaction balance, and the
effective advection-diffusion PDE everywhere with $\partial_t \rho \ne 0$ and
$\partial_x \rho \ne 0$. -/
theorem exists_linearQuasiStationary_nonconstant_witness {N : ℕ} (hN : 1 ≤ N)
    {v D ωA ωD : ℝ} (hvD : v ≠ D) (hωA : 0 < ωA) (hωD : 0 < ωD) :
    let v_eff := linearEffectiveVelocity N v ωA ωD
    let D_eff := linearEffectiveDiffusivity N D ωA ωD
    let ρ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (p.1 + (D_eff - v_eff) * p.2)
    ∃ ρ₀ ρT : ℝ × ℝ → ℝ,
      ρ₀ + ρT = ρ ∧
      ∀ x t : ℝ,
        0 < ρ₀ (x, t) ∧ 0 < ρT (x, t) ∧
        ρ₀ (x, t) = ωD / ((N : ℝ) * ωA) * ρT (x, t) ∧
        deriv (fun s ↦ (ρ₀ + ρT) (x, s)) t =
          -v * deriv (fun y ↦ ρT (y, t)) x + D * iteratedDeriv 2 (fun y ↦ ρT (y, t)) x ∧
        IsAdvectionDiffusionAt v_eff D_eff ρ x t ∧
        deriv (fun s ↦ ρ (x, s)) t ≠ 0 ∧
        deriv (fun y ↦ ρ (y, t)) x ≠ 0 := by
  intro v_eff D_eff ρ
  set c : ℝ := linearOnTrackFraction N ωA ωD
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := linearOnTrackFraction_pos hN hωA hωD.le
  have hdenom : 0 < (N : ℝ) * ωA + ωD := by linarith [mul_pos hN_pos hωA]
  have hdenom_ne : (N : ℝ) * ωA + ωD ≠ 0 := ne_of_gt hdenom
  have hprod_ne : (N : ℝ) * ωA ≠ 0 := ne_of_gt (mul_pos hN_pos hωA)
  have hpart : ∀ p : ℝ × ℝ, ωD / ((N : ℝ) * ωA + ωD) * ρ p + c * ρ p = ρ p := fun p ↦ by
    dsimp only [c]; rw [linearOnTrackFraction_apply]; field_simp [hdenom_ne]; ring
  refine ⟨fun p ↦ ωD / ((N : ℝ) * ωA + ωD) * ρ p, fun p ↦ c * ρ p, funext hpart, fun x t ↦ ?_⟩
  have hρ_pos : 0 < ρ (x, t) := Real.exp_pos _
  have ht_inner : HasDerivAt (fun s ↦ x + (D_eff - v_eff) * s) (D_eff - v_eff) t := by
    simpa using (hasDerivAt_id t).const_mul (D_eff - v_eff) |>.const_add x
  have ht_exp : HasDerivAt (fun s ↦ ρ (x, s)) (ρ (x, t) * (D_eff - v_eff)) t := ht_inner.exp
  have hx_exp : ∀ y : ℝ, HasDerivAt (fun z ↦ ρ (z, t)) (ρ (y, t)) y := fun y ↦ by
    have hy : HasDerivAt (fun z ↦ z + (D_eff - v_eff) * t) 1 y := by
      simpa using (hasDerivAt_id y).add_const ((D_eff - v_eff) * t)
    simpa [ρ] using hy.exp
  have hd_ρT : ∀ y : ℝ, deriv (fun z ↦ c * ρ (z, t)) y = c * ρ (y, t) := fun y ↦ by
    rw [deriv_const_mul c (hx_exp y).differentiableAt, (hx_exp y).deriv]
  have hd₂_ρT : iteratedDeriv 2 (fun z ↦ c * ρ (z, t)) x = c * ρ (x, t) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd_ρT,
      deriv_const_mul c (hx_exp x).differentiableAt, (hx_exp x).deriv]
  have hdiff_ne : D_eff - v_eff ≠ 0 := by
    have hsub : D_eff - v_eff = (D - v) * c := by
      dsimp only [v_eff, D_eff, c]
      simp only [linearEffectiveVelocity_apply, linearEffectiveDiffusivity_apply]; ring
    rw [hsub]
    exact mul_ne_zero (sub_ne_zero.mpr hvD.symm) (ne_of_gt hc_pos)
  refine ⟨mul_pos (div_pos hωD hdenom) hρ_pos, mul_pos hc_pos hρ_pos, ?_, ?_,
    isAdvectionDiffusionAt_exp_mode v_eff D_eff x t, ?_, ?_⟩
  · dsimp only [c]; rw [linearOnTrackFraction_apply]; field_simp [hdenom_ne, hprod_ne]
  · change deriv (fun s ↦ ωD / ((N : ℝ) * ωA + ωD) * ρ (x, s) + c * ρ (x, s)) t = _
    rw [funext fun s ↦ hpart (x, s), ht_exp.deriv, hd_ρT x, hd₂_ρT]
    dsimp only [v_eff, D_eff, c]
    simp only [linearEffectiveVelocity_apply, linearEffectiveDiffusivity_apply]; ring
  · rw [ht_exp.deriv]; exact mul_ne_zero (ne_of_gt hρ_pos) hdiff_ne
  · rw [(hx_exp x).deriv]; exact ne_of_gt hρ_pos

end LargeNSaturationAndWitnesses

end

end Papers.arxiv_2610_28952
