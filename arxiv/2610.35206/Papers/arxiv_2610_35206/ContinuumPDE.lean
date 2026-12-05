module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Molinari, Brian Block, Stephanie
   Stockar, Simona Sacone, "A PDE-Based Model of Runner Flow in Mass Participation Events",
   arXiv:2610.35206, https://arxiv.org/abs/2610.35206. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Continuum Convection-Diffusion Runner Flow Model

This module formalizes the one-dimensional continuum convection-diffusion model of runner density
and flow from Section 2 of Molinari, Block, Stockar, and Sacone,
*A PDE-Based Model of Runner Flow in Mass Participation Events* (`arXiv:2610.35206`), together with
total mass balance, $L^2$ energy dissipation, uniqueness of classical initial-boundary-value
solutions, exact non-dimensionalization equivalences, and concrete classical witnesses, all proved
under standard Lean axioms.

## Main declarations

* Constitutive flow and PDE predicates: `flowOfDensity`, `IsConservationLawOn`,
  `IsFlowRelationOn`, `IsDivergenceConvectionDiffusionOn`, `IsSimpleConvectionDiffusionOn`,
  `isDivergenceConvectionDiffusionOn_of_conservation_flow`,
  `isSimpleConvectionDiffusionOn_of_locallyConst`, `flowOfDensity_zero_diffusion`,
  `flowOfDensity_lt_convection_of_deriv_pos`.
* Initial and boundary conditions: `IsInitialEmpty`, `HasInletFeedRate`, `HasOutletZeroNeumann`.
* Mass balance and $L^2$ uniqueness: `totalMass`, `hasDerivAt_totalMass_eq_net_flux`,
  `totalMass_sub_initial_eq_flux_integral`, `totalMass_eq_net_flux_integral`, `l2Energy`,
  `hasDerivAt_l2Energy_eq`, `deriv_l2Energy_nonpos`, `l2Energy_eq_zero_of_isInitialEmpty`,
  `eqOn_of_isSimpleConvectionDiffusionOn_const`.
* Non-dimensionalization: `nondimDensity`, `dimDensity`, `nondimDiffusion`, `nondimSpeed`,
  `nondimFeedRate`, `nondimDensity_dimDensity`, `dimDensity_nondimDensity`,
  `isSimpleConvectionDiffusionOn_nondim_iff`, `boundaryConditions_nondim_iff`,
  `tendsto_deriv_nondimDensity_one`, `source_eq9_counterexample`.
* Concrete classical witnesses: `cosineMode`, `constDensity`.

## Source correspondence

* Eq (1): `IsConservationLawOn`.
* Eq (2): `flowOfDensity`, `IsFlowRelationOn`,
  `flowOfDensity_zero_diffusion`, `flowOfDensity_lt_convection_of_deriv_pos`.
* Eq (3): `IsDivergenceConvectionDiffusionOn`,
  `isDivergenceConvectionDiffusionOn_of_conservation_flow`.
* Eq (4): `IsSimpleConvectionDiffusionOn`,
  `isSimpleConvectionDiffusionOn_of_locallyConst`.
* Eq (5)–(7): `IsInitialEmpty`,
  `HasInletFeedRate`, `HasOutletZeroNeumann`.
* Eq (8)–(11):
  `nondimDensity`, `nondimDiffusion`, `nondimSpeed`, `nondimFeedRate`,
  `isSimpleConvectionDiffusionOn_nondim_iff`, `boundaryConditions_nondim_iff`,
  `tendsto_deriv_nondimDensity_one`, `source_eq9_counterexample`.

## Formalization Notes

* In Eq (9), the convective inlet term is printed as
  $\omega(0)\frac{\partial\varrho}{\partial\chi}(0,\tau)$ rather than $\omega(0)\varrho(0,\tau)$,
  even though the subsequent boundary-condition rearrangement uses $\omega(0)\varrho(0,\tau)$.
* The text preceding Eq (8) scales $\rho$ by $\#\,\mathrm{runners}/L$ and $J$ by
  $\#\ \mathrm{runners}/(T \cdot 60)$, whereas with $\delta = D T / L^2$ and $\omega = v T / L$
  under consistent time units across Eqs (1)–(6), dividing $J$ by $N / (T \cdot 60)$ introduces an
  extra factor of $60$ into Eq (9). Under consistent flow scaling $N / T$ (`nondimFeedRate`), the
  dimensionless Robin boundary condition is exact (`hasInletFeedRate_nondim_iff`). Both
  discrepancies are exhibited in `source_eq9_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2610_35206

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### Constitutive flow, conservation law, and convection-diffusion PDEs -/

/-- Constitutive runner flow `J(x, t) = -D(x) ∂ₓρ(x, t) + v(x) ρ(x, t)` induced by density `ρ`,
diffusion coefficient `D`, and mean speed `v`. -/
noncomputable def flowOfDensity (D v : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -D x * deriv (fun y ↦ ρ y t) x + v x * ρ x t

/-- Definitional unfolding of `flowOfDensity`. -/
theorem flowOfDensity_def (D v : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) (x t : ℝ) :
    flowOfDensity D v ρ x t = -D x * deriv (fun y ↦ ρ y t) x + v x * ρ x t := rfl

/-- Evaluation formula for `flowOfDensity` in `simp`-normal form. -/
@[simp, grind =]
theorem flowOfDensity_apply (D v : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) (x t : ℝ) :
    flowOfDensity D v ρ x t = -(D x * deriv (fun y ↦ ρ y t) x) + v x * ρ x t := by
  simp [flowOfDensity]

/-- When diffusion vanishes (`D x = 0`), the constitutive flow reduces to pure convective transport
`v(x) ρ(x, t)`. -/
theorem flowOfDensity_zero_diffusion {D : ℝ → ℝ} (v : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) {x t : ℝ}
    (hD : D x = 0) :
    flowOfDensity D v ρ x t = v x * ρ x t := by
  simp [flowOfDensity_apply, hD]

/-- When diffusion is positive (`0 < D x`) and spatial density is strictly increasing
(`0 < ∂ₓρ(x, t)`), diffusion reduces the constitutive flow below the pure convective flux
`v(x) ρ(x, t)`. -/
theorem flowOfDensity_lt_convection_of_deriv_pos {D : ℝ → ℝ} (v : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ)
    {x t : ℝ} (hD : 0 < D x) (hρ : 0 < deriv (fun y ↦ ρ y t) x) :
    flowOfDensity D v ρ x t < v x * ρ x t := by
  rw [flowOfDensity_apply]
  linarith [mul_pos hD hρ]

/-- One-dimensional mass conservation law `∂ₜρ(x, t) = -∂ₓJ(x, t)` on spatial domain `Ω` and
temporal domain `T₀`. -/
def IsConservationLawOn (Ω T₀ : Set ℝ) (ρ J : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ T₀, deriv (fun s ↦ ρ x s) t = -deriv (fun y ↦ J y t) x

/-- Definitional unfolding of `IsConservationLawOn`. -/
theorem isConservationLawOn_def (Ω T₀ : Set ℝ) (ρ J : ℝ → ℝ → ℝ) :
    IsConservationLawOn Ω T₀ ρ J ↔
      ∀ x ∈ Ω, ∀ t ∈ T₀, deriv (fun s ↦ ρ x s) t = -deriv (fun y ↦ J y t) x :=
  Iff.rfl

/-- Characterization of `IsConservationLawOn`. -/
@[simp, grind =]
theorem isConservationLawOn_iff (Ω T₀ : Set ℝ) (ρ J : ℝ → ℝ → ℝ) :
    IsConservationLawOn Ω T₀ ρ J ↔
      ∀ x ∈ Ω, ∀ t ∈ T₀, deriv (fun s ↦ ρ x s) t = -deriv (fun y ↦ J y t) x :=
  Iff.rfl

/-- Constitutive flow relation `J(x, t) = -D(x) ∂ₓρ(x, t) + v(x) ρ(x, t)` on `Ω × T₀`. -/
def IsFlowRelationOn (Ω T₀ : Set ℝ) (D v : ℝ → ℝ) (ρ J : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ T₀, J x t = flowOfDensity D v ρ x t

/-- Definitional unfolding of `IsFlowRelationOn`. -/
theorem isFlowRelationOn_def (Ω T₀ : Set ℝ) (D v : ℝ → ℝ) (ρ J : ℝ → ℝ → ℝ) :
    IsFlowRelationOn Ω T₀ D v ρ J ↔
      ∀ x ∈ Ω, ∀ t ∈ T₀, J x t = flowOfDensity D v ρ x t :=
  Iff.rfl

/-- Characterization of `IsFlowRelationOn`. -/
@[simp, grind =]
theorem isFlowRelationOn_iff (Ω T₀ : Set ℝ) (D v : ℝ → ℝ) (ρ J : ℝ → ℝ → ℝ) :
    IsFlowRelationOn Ω T₀ D v ρ J ↔
      ∀ x ∈ Ω, ∀ t ∈ T₀, J x t = -(D x * deriv (fun y ↦ ρ y t) x) + v x * ρ x t := by
  simp [IsFlowRelationOn]

/-- Divergence-form convection-diffusion PDE
`∂ₜρ(x, t) = ∂ₓ(D(x) ∂ₓρ(x, t)) - ∂ₓ(v(x) ρ(x, t))` on `Ω × T₀`. -/
def IsDivergenceConvectionDiffusionOn (Ω T₀ : Set ℝ) (D v : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ T₀,
    deriv (fun s ↦ ρ x s) t =
      deriv (fun y ↦ D y * deriv (fun z ↦ ρ z t) y) x - deriv (fun y ↦ v y * ρ y t) x

/-- Definitional unfolding of `IsDivergenceConvectionDiffusionOn`. -/
theorem isDivergenceConvectionDiffusionOn_def (Ω T₀ : Set ℝ) (D v : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    IsDivergenceConvectionDiffusionOn Ω T₀ D v ρ ↔
      ∀ x ∈ Ω, ∀ t ∈ T₀,
        deriv (fun s ↦ ρ x s) t =
          deriv (fun y ↦ D y * deriv (fun z ↦ ρ z t) y) x - deriv (fun y ↦ v y * ρ y t) x :=
  Iff.rfl

/-- Characterization of `IsDivergenceConvectionDiffusionOn`. -/
@[simp, grind =]
theorem isDivergenceConvectionDiffusionOn_iff (Ω T₀ : Set ℝ) (D v : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    IsDivergenceConvectionDiffusionOn Ω T₀ D v ρ ↔
      ∀ x ∈ Ω, ∀ t ∈ T₀,
        deriv (fun s ↦ ρ x s) t =
          deriv (fun y ↦ D y * deriv (fun z ↦ ρ z t) y) x - deriv (fun y ↦ v y * ρ y t) x :=
  Iff.rfl

/-- Non-divergence convection-diffusion PDE
`∂ₜρ(x, t) = D(x) ∂ₓ²ρ(x, t) - v(x) ∂ₓρ(x, t)` on `Ω × T₀` for piecewise-constant parameters. -/
def IsSimpleConvectionDiffusionOn (Ω T₀ : Set ℝ) (D v : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ T₀,
    deriv (fun s ↦ ρ x s) t =
      D x * deriv (fun y ↦ deriv (fun z ↦ ρ z t) y) x - v x * deriv (fun y ↦ ρ y t) x

/-- Definitional unfolding of `IsSimpleConvectionDiffusionOn`. -/
theorem isSimpleConvectionDiffusionOn_def (Ω T₀ : Set ℝ) (D v : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    IsSimpleConvectionDiffusionOn Ω T₀ D v ρ ↔
      ∀ x ∈ Ω, ∀ t ∈ T₀,
        deriv (fun s ↦ ρ x s) t =
          D x * deriv (fun y ↦ deriv (fun z ↦ ρ z t) y) x - v x * deriv (fun y ↦ ρ y t) x :=
  Iff.rfl

/-- Characterization of `IsSimpleConvectionDiffusionOn`. -/
@[simp, grind =]
theorem isSimpleConvectionDiffusionOn_iff (Ω T₀ : Set ℝ) (D v : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    IsSimpleConvectionDiffusionOn Ω T₀ D v ρ ↔
      ∀ x ∈ Ω, ∀ t ∈ T₀,
        deriv (fun s ↦ ρ x s) t =
          D x * deriv (fun y ↦ deriv (fun z ↦ ρ z t) y) x - v x * deriv (fun y ↦ ρ y t) x :=
  Iff.rfl

/-- Substituting the constitutive flow relation into the mass conservation law on an open spatial
domain `Ω` yields the divergence-form convection-diffusion PDE. -/
theorem isDivergenceConvectionDiffusionOn_of_conservation_flow
    {Ω T₀ : Set ℝ} {D v : ℝ → ℝ} {ρ J : ℝ → ℝ → ℝ}
    (hΩ : IsOpen Ω)
    (hcons : IsConservationLawOn Ω T₀ ρ J)
    (hflow : IsFlowRelationOn Ω T₀ D v ρ J)
    (hdiffD : ∀ x ∈ Ω, ∀ t ∈ T₀, DifferentiableAt ℝ (fun y ↦ D y * deriv (fun z ↦ ρ z t) y) x)
    (hdiffv : ∀ x ∈ Ω, ∀ t ∈ T₀, DifferentiableAt ℝ (fun y ↦ v y * ρ y t) x) :
    IsDivergenceConvectionDiffusionOn Ω T₀ D v ρ := by
  intro x hx t ht
  have hmem : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
  have heq : (fun y ↦ J y t) =ᶠ[𝓝 x]
      (fun y ↦ -(D y * deriv (fun z ↦ ρ z t) y) + v y * ρ y t) := by
    filter_upwards [hmem] with y hy
    simpa [flowOfDensity_apply] using hflow y hy t ht
  have hJ : deriv (fun y ↦ J y t) x =
      deriv (fun y ↦ -(D y * deriv (fun z ↦ ρ z t) y) + v y * ρ y t) x := heq.deriv_eq
  have hd1 : DifferentiableAt ℝ (fun y ↦ -(D y * deriv (fun z ↦ ρ z t) y)) x :=
    (hdiffD x hx t ht).neg
  have hd_neg : deriv (fun y ↦ -(D y * deriv (fun z ↦ ρ z t) y)) x =
      -deriv (fun y ↦ D y * deriv (fun z ↦ ρ z t) y) x :=
    (hdiffD x hx t ht).hasDerivAt.neg.deriv
  rw [hcons x hx t ht, hJ, deriv_fun_add hd1 (hdiffv x hx t ht), hd_neg]
  ring

/-- Pointwise equivalence between divergence-form and non-divergence convection-diffusion when
`D` and `v` are locally constant at `x`. -/
theorem isDivergenceConvectionDiffusion_at_iff_isSimple_of_locallyConst
    {x t : ℝ} {D v : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (hD : D =ᶠ[𝓝 x] fun _ ↦ D x)
    (hv : v =ᶠ[𝓝 x] fun _ ↦ v x) :
    (deriv (fun s ↦ ρ x s) t =
        deriv (fun y ↦ D y * deriv (fun z ↦ ρ z t) y) x - deriv (fun y ↦ v y * ρ y t) x) ↔
      (deriv (fun s ↦ ρ x s) t =
        D x * deriv (fun y ↦ deriv (fun z ↦ ρ z t) y) x - v x * deriv (fun y ↦ ρ y t) x) := by
  have hD' : (fun y ↦ D y * deriv (fun z ↦ ρ z t) y) =ᶠ[𝓝 x]
      (fun y ↦ D x * deriv (fun z ↦ ρ z t) y) := by
    filter_upwards [hD] with y hy
    rw [hy]
  have hv' : (fun y ↦ v y * ρ y t) =ᶠ[𝓝 x] (fun y ↦ v x * ρ y t) := by
    filter_upwards [hv] with y hy
    rw [hy]
  rw [hD'.deriv_eq, hv'.deriv_eq, deriv_const_mul_field, deriv_const_mul_field]

/-- When `D` and `v` are locally constant at every point of `Ω`, the divergence-form and
non-divergence convection-diffusion equations are equivalent on `Ω × T₀`. -/
theorem isDivergenceConvectionDiffusionOn_iff_isSimple_of_locallyConst
    {Ω T₀ : Set ℝ} {D v : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (hD : ∀ x ∈ Ω, D =ᶠ[𝓝 x] fun _ ↦ D x)
    (hv : ∀ x ∈ Ω, v =ᶠ[𝓝 x] fun _ ↦ v x) :
    IsDivergenceConvectionDiffusionOn Ω T₀ D v ρ ↔
      IsSimpleConvectionDiffusionOn Ω T₀ D v ρ := by
  constructor
  · intro h x hx t ht
    exact (isDivergenceConvectionDiffusion_at_iff_isSimple_of_locallyConst
      (hD x hx) (hv x hx)).mp (h x hx t ht)
  · intro h x hx t ht
    exact (isDivergenceConvectionDiffusion_at_iff_isSimple_of_locallyConst
      (hD x hx) (hv x hx)).mpr (h x hx t ht)

/-- When `D` and `v` are locally constant on `Ω`, the divergence-form convection-diffusion PDE
implies the simplified piecewise-constant form on `Ω × T₀`. -/
theorem isSimpleConvectionDiffusionOn_of_locallyConst
    {Ω T₀ : Set ℝ} {D v : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (hD : ∀ x ∈ Ω, D =ᶠ[𝓝 x] fun _ ↦ D x)
    (hv : ∀ x ∈ Ω, v =ᶠ[𝓝 x] fun _ ↦ v x)
    (hdiv : IsDivergenceConvectionDiffusionOn Ω T₀ D v ρ) :
    IsSimpleConvectionDiffusionOn Ω T₀ D v ρ :=
  (isDivergenceConvectionDiffusionOn_iff_isSimple_of_locallyConst hD hv).mp hdiv

/-! ### Initial and boundary conditions -/

/-- Empty initial race course condition `ρ(x, 0) = 0` on `[0, L]`. -/
def IsInitialEmpty (L : ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc 0 L, ρ x 0 = 0

/-- Definitional unfolding of `IsInitialEmpty`. -/
theorem isInitialEmpty_def (L : ℝ) (ρ : ℝ → ℝ → ℝ) :
    IsInitialEmpty L ρ ↔ ∀ x ∈ Set.Icc 0 L, ρ x 0 = 0 := Iff.rfl

/-- Characterization of `IsInitialEmpty`. -/
@[simp, grind =]
theorem isInitialEmpty_iff (L : ℝ) (ρ : ℝ → ℝ → ℝ) :
    IsInitialEmpty L ρ ↔ ∀ x ∈ Set.Icc 0 L, ρ x 0 = 0 := Iff.rfl

/-- Inlet feed-rate boundary condition at `x = 0`: `0 ≤ J₀(t)` and
`flowOfDensity D v ρ 0 t = J₀(t)` for all `t ∈ T₀`. -/
def HasInletFeedRate (T₀ : Set ℝ) (D v J₀ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ T₀, 0 ≤ J₀ t ∧ flowOfDensity D v ρ 0 t = J₀ t

/-- Definitional unfolding of `HasInletFeedRate`. -/
theorem hasInletFeedRate_def (T₀ : Set ℝ) (D v J₀ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    HasInletFeedRate T₀ D v J₀ ρ ↔
      ∀ t ∈ T₀, 0 ≤ J₀ t ∧ flowOfDensity D v ρ 0 t = J₀ t := Iff.rfl

/-- Characterization of `HasInletFeedRate` in `simp`-normal form. -/
@[simp, grind =]
theorem hasInletFeedRate_iff (T₀ : Set ℝ) (D v J₀ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    HasInletFeedRate T₀ D v J₀ ρ ↔
      ∀ t ∈ T₀, 0 ≤ J₀ t ∧ -(D 0 * deriv (fun y ↦ ρ y t) 0) + v 0 * ρ 0 t = J₀ t := by
  simp [HasInletFeedRate]

/-- Outlet open-boundary zero-Neumann condition `∂ₓρ(L, t) = 0` for all `t ∈ T₀`. -/
def HasOutletZeroNeumann (T₀ : Set ℝ) (L : ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ T₀, deriv (fun x ↦ ρ x t) L = 0

/-- Definitional unfolding of `HasOutletZeroNeumann`. -/
theorem hasOutletZeroNeumann_def (T₀ : Set ℝ) (L : ℝ) (ρ : ℝ → ℝ → ℝ) :
    HasOutletZeroNeumann T₀ L ρ ↔ ∀ t ∈ T₀, deriv (fun x ↦ ρ x t) L = 0 := Iff.rfl

/-- Characterization of `HasOutletZeroNeumann`. -/
@[simp, grind =]
theorem hasOutletZeroNeumann_iff (T₀ : Set ℝ) (L : ℝ) (ρ : ℝ → ℝ → ℝ) :
    HasOutletZeroNeumann T₀ L ρ ↔ ∀ t ∈ T₀, deriv (fun x ↦ ρ x t) L = 0 := Iff.rfl

/-! ### Private calculus helpers for interval integrals -/

private lemma ae_mem_Ioo_restrict_uIoc {L : ℝ} (hL : 0 ≤ L) :
    ∀ᵐ x ∂volume.restrict (Set.uIoc 0 L), x ∈ Set.Ioo 0 L := by
  rw [Set.uIoc_of_le hL]
  refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun _ hx ↦ hx

private lemma hasDerivAt_intervalIntegral_of_continuousOn_deriv
    {F : ℝ → ℝ → ℝ} {u : Set ℝ} {t₀ a b : ℝ}
    (hu_open : IsOpen u) (ht₀ : t₀ ∈ u)
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (u ×ˢ [[a, b]]))
    (hF₂ : ∀ x ∈ [[a, b]], ∀ t ∈ u, DifferentiableAt ℝ (fun s ↦ F s x) t)
    (hF₃ : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ F s p.2) p.1) (u ×ˢ [[a, b]])) :
    HasDerivAt (fun s ↦ ∫ x in a..b, F s x) (∫ x in a..b, deriv (fun s ↦ F s x) t₀) t₀ := by
  have hF₂' : ∀ x ∈ [[a, b]], DifferentiableOn ℝ (fun s ↦ F s x) u :=
    fun x hx t ht ↦ (hF₂ x hx t ht).differentiableWithinAt
  have hfderiv : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ F y p.2) p.1) (u ×ˢ [[a, b]]) := by
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
    have hLcont : ContinuousOn (fun p : ℝ × ℝ ↦ L (deriv (fun s ↦ F s p.2) p.1))
        (u ×ˢ [[a, b]]) := L.continuous.comp_continuousOn hF₃
    refine hLcont.congr fun p _ ↦ ?_
    ext
    simp [L, fderiv_eq_smul_deriv]
  have hf := (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (hu_open.mem_nhds ht₀) hF₁ hF₂' hfderiv).hasDerivAt
  have hint : IntervalIntegrable (fun x ↦ fderiv ℝ (fun s ↦ F s x) t₀) volume a b := by
    have hcont : ContinuousOn (fun x ↦ fderiv ℝ (fun s ↦ F s x) t₀) [[a, b]] :=
      hfderiv.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht₀, hx⟩
    exact hcont.intervalIntegrable
  have heq : (∫ x in a..b, fderiv ℝ (fun s ↦ F s x) t₀) 1 =
      ∫ x in a..b, deriv (fun s ↦ F s x) t₀ := by
    rw [ContinuousLinearMap.intervalIntegral_apply hint 1]
    exact intervalIntegral.integral_congr fun x _ ↦ fderiv_apply_one_eq_deriv
  rwa [heq] at hf

private lemma continuousOn_intervalIntegral_of_continuousOn
    {F : ℝ → ℝ → ℝ} {a b c d : ℝ} (hcd : c ≤ d)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.2 p.1) (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun t ↦ ∫ x in c..d, F x t) (Set.Icc a b) := by
  have hK : IsCompact ((Set.Icc a b) ×ˢ (Set.Icc c d)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (continuous_norm.comp_continuousOn hF)).bddAbove
  simp_rw [intervalIntegral.integral_of_le hcd]
  refine continuousOn_of_dominated (bound := fun _ ↦ M) ?_ ?_ ?_ ?_
  · intro t ht
    have hcont : ContinuousOn (fun x ↦ F x t) (Set.Icc c d) :=
      hF.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩
    exact (hcont.intervalIntegrable_of_Icc hcd).1.aestronglyMeasurable
  · intro t ht
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun x hx ↦ ?_
    exact hM ⟨(t, x), ⟨ht, Set.Ioc_subset_Icc_self hx⟩, rfl⟩
  · exact integrableOn_const (by simp)
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun x hx ↦ ?_
    exact hF.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦
      ⟨ht, Set.Ioc_subset_Icc_self hx⟩

/-! ### Total mass balance -/

/-- Total mass of runners `∫ x in 0..L, ρ(x, t)` on the course `[0, L]` at time `t`. -/
noncomputable def totalMass (L : ℝ) (ρ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ρ x t

/-- Definitional unfolding of `totalMass`. -/
theorem totalMass_def (L : ℝ) (ρ : ℝ → ℝ → ℝ) (t : ℝ) :
    totalMass L ρ t = ∫ x in (0 : ℝ)..L, ρ x t := rfl

/-- Evaluation formula for `totalMass`. -/
@[simp, grind =]
theorem totalMass_apply (L : ℝ) (ρ : ℝ → ℝ → ℝ) (t : ℝ) :
    totalMass L ρ t = ∫ x in (0 : ℝ)..L, ρ x t := rfl

/-- Time derivative of total mass equals the inlet feed rate minus the outlet convective flux. -/
theorem hasDerivAt_totalMass_eq_net_flux
    {L : ℝ} {T₀ : Set ℝ} {D v J₀ : ℝ → ℝ} {ρ J : ℝ → ℝ → ℝ} {t : ℝ}
    (hL : 0 ≤ L) (hT₀ : IsOpen T₀) (ht : t ∈ T₀)
    (hcons : IsConservationLawOn (Set.Ioo 0 L) T₀ ρ J)
    (hflow : IsFlowRelationOn (Set.Icc 0 L) T₀ D v ρ J)
    (hin : HasInletFeedRate T₀ D v J₀ ρ)
    (hout : HasOutletZeroNeumann T₀ L ρ)
    (hρ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ρ p.2 p.1) (T₀ ×ˢ Set.Icc 0 L))
    (hρ_tdiff : ∀ x ∈ Set.Icc 0 L, ∀ s ∈ T₀, DifferentiableAt ℝ (fun r ↦ ρ x r) s)
    (hρ_tderiv_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ ρ p.2 r) p.1) (T₀ ×ˢ Set.Icc 0 L))
    (hJ_cont : ContinuousOn (fun x ↦ J x t) (Set.Icc 0 L))
    (hJ_xdiff : ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ (fun y ↦ J y t) x) :
    HasDerivAt (totalMass L ρ) (J₀ t - v L * ρ L t) t := by
  have huIcc : [[(0 : ℝ), L]] = Set.Icc 0 L := Set.uIcc_of_le hL
  have hderiv := hasDerivAt_intervalIntegral_of_continuousOn_deriv
    (F := fun s x ↦ ρ x s) hT₀ ht
    (huIcc.symm ▸ hρ_cont)
    (huIcc.symm ▸ hρ_tdiff)
    (huIcc.symm ▸ hρ_tderiv_cont)
  have hcongr : (∫ x in (0 : ℝ)..L, deriv (fun s ↦ ρ x s) t) =
      ∫ x in (0 : ℝ)..L, -deriv (fun y ↦ J y t) x := by
    refine intervalIntegral.integral_congr_ae_restrict ?_
    filter_upwards [ae_mem_Ioo_restrict_uIoc hL] with x hx
    exact hcons x hx t ht
  have hρt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ ρ x s) t) (Set.Icc 0 L) :=
    hρ_tderiv_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩
  have hint_neg : IntervalIntegrable (fun x ↦ -deriv (fun s ↦ ρ x s) t) volume 0 L :=
    hρt_cont.neg.intervalIntegrable_of_Icc hL
  have hint_J : IntervalIntegrable (fun x ↦ deriv (fun y ↦ J y t) x) volume 0 L := by
    refine hint_neg.congr_ae ?_
    filter_upwards [ae_mem_Ioo_restrict_uIoc hL] with x hx
    have hc := hcons x hx t ht
    linarith
  have hftc : (∫ x in (0 : ℝ)..L, deriv (fun y ↦ J y t) x) = J L t - J 0 t :=
    intervalIntegral.integral_deriv_eq_sub_uIoo
      (by simpa [huIcc] using hJ_cont)
      (by simpa [Set.uIoo_of_le hL] using hJ_xdiff)
      hint_J
  have hJ0 : J 0 t = J₀ t := by
    rw [hflow 0 (Set.left_mem_Icc.mpr hL) t ht, (hin t ht).2]
  have hJL : J L t = v L * ρ L t := by
    rw [hflow L (Set.right_mem_Icc.mpr hL) t ht, flowOfDensity_apply, hout t ht]
    ring
  have hval : (∫ x in (0 : ℝ)..L, deriv (fun s ↦ ρ x s) t) = J₀ t - v L * ρ L t := by
    rw [hcongr, intervalIntegral.integral_neg, hftc, hJ0, hJL]
    ring
  rw [hval] at hderiv
  exact hderiv

/-- Explicit `deriv` form of total mass balance. -/
theorem deriv_totalMass_eq_net_flux
    {L : ℝ} {T₀ : Set ℝ} {D v J₀ : ℝ → ℝ} {ρ J : ℝ → ℝ → ℝ} {t : ℝ}
    (hL : 0 ≤ L) (hT₀ : IsOpen T₀) (ht : t ∈ T₀)
    (hcons : IsConservationLawOn (Set.Ioo 0 L) T₀ ρ J)
    (hflow : IsFlowRelationOn (Set.Icc 0 L) T₀ D v ρ J)
    (hin : HasInletFeedRate T₀ D v J₀ ρ)
    (hout : HasOutletZeroNeumann T₀ L ρ)
    (hρ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ρ p.2 p.1) (T₀ ×ˢ Set.Icc 0 L))
    (hρ_tdiff : ∀ x ∈ Set.Icc 0 L, ∀ s ∈ T₀, DifferentiableAt ℝ (fun r ↦ ρ x r) s)
    (hρ_tderiv_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ ρ p.2 r) p.1) (T₀ ×ˢ Set.Icc 0 L))
    (hJ_cont : ContinuousOn (fun x ↦ J x t) (Set.Icc 0 L))
    (hJ_xdiff : ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ (fun y ↦ J y t) x) :
    deriv (totalMass L ρ) t = J₀ t - v L * ρ L t :=
  (hasDerivAt_totalMass_eq_net_flux hL hT₀ ht hcons hflow hin hout hρ_cont hρ_tdiff
    hρ_tderiv_cont hJ_cont hJ_xdiff).deriv

/-- Change in total mass over `[0, T]` equals the time integral of the net boundary flux. -/
theorem totalMass_sub_initial_eq_flux_integral
    {L T : ℝ} {D v J₀ : ℝ → ℝ} {ρ J : ℝ → ℝ → ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hcons : IsConservationLawOn (Set.Ioo 0 L) (Set.Ioo 0 T) ρ J)
    (hflow : IsFlowRelationOn (Set.Icc 0 L) (Set.Ioo 0 T) D v ρ J)
    (hin : HasInletFeedRate (Set.Ioo 0 T) D v J₀ ρ)
    (hout : HasOutletZeroNeumann (Set.Ioo 0 T) L ρ)
    (hρ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ρ p.2 p.1) (Set.Icc 0 T ×ˢ Set.Icc 0 L))
    (hρ_tdiff : ∀ x ∈ Set.Icc 0 L, ∀ s ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun r ↦ ρ x r) s)
    (hρ_tderiv_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ ρ p.2 r) p.1) (Set.Ioo 0 T ×ˢ Set.Icc 0 L))
    (hJ_cont : ∀ t ∈ Set.Ioo 0 T, ContinuousOn (fun x ↦ J x t) (Set.Icc 0 L))
    (hJ_xdiff : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ (fun y ↦ J y t) x)
    (hJ₀_cont : ContinuousOn J₀ (Set.Icc 0 T)) :
    totalMass L ρ T - totalMass L ρ 0 = ∫ t in (0 : ℝ)..T, (J₀ t - v L * ρ L t) := by
  have hmass_cont : ContinuousOn (totalMass L ρ) (Set.Icc 0 T) :=
    continuousOn_intervalIntegral_of_continuousOn hL hρ_cont
  have hρ_cont_open : ContinuousOn (fun p : ℝ × ℝ ↦ ρ p.2 p.1) (Set.Ioo 0 T ×ˢ Set.Icc 0 L) :=
    hρ_cont.mono (Set.prod_mono Set.Ioo_subset_Icc_self Subset.rfl)
  have hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt (totalMass L ρ) (J₀ t - v L * ρ L t) t :=
    fun t ht ↦ hasDerivAt_totalMass_eq_net_flux hL isOpen_Ioo ht hcons hflow hin hout
      hρ_cont_open hρ_tdiff hρ_tderiv_cont (hJ_cont t ht) (hJ_xdiff t ht)
  have hρL_cont : ContinuousOn (fun t ↦ ρ L t) (Set.Icc 0 T) :=
    hρ_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht ↦ ⟨ht, Set.right_mem_Icc.mpr hL⟩
  have hflux_int : IntervalIntegrable (fun t ↦ J₀ t - v L * ρ L t) volume 0 T :=
    (hJ₀_cont.sub (hρL_cont.const_mul (v L))).intervalIntegrable_of_Icc hT
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hmass_cont hderiv hflux_int).symm

/-- Total mass at time `T` for an initially empty course equals the time integral of the net
boundary flux. -/
theorem totalMass_eq_net_flux_integral
    {L T : ℝ} {D v J₀ : ℝ → ℝ} {ρ J : ℝ → ℝ → ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hcons : IsConservationLawOn (Set.Ioo 0 L) (Set.Ioo 0 T) ρ J)
    (hflow : IsFlowRelationOn (Set.Icc 0 L) (Set.Ioo 0 T) D v ρ J)
    (hinit : IsInitialEmpty L ρ)
    (hin : HasInletFeedRate (Set.Ioo 0 T) D v J₀ ρ)
    (hout : HasOutletZeroNeumann (Set.Ioo 0 T) L ρ)
    (hρ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ρ p.2 p.1) (Set.Icc 0 T ×ˢ Set.Icc 0 L))
    (hρ_tdiff : ∀ x ∈ Set.Icc 0 L, ∀ s ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun r ↦ ρ x r) s)
    (hρ_tderiv_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ ρ p.2 r) p.1) (Set.Ioo 0 T ×ˢ Set.Icc 0 L))
    (hJ_cont : ∀ t ∈ Set.Ioo 0 T, ContinuousOn (fun x ↦ J x t) (Set.Icc 0 L))
    (hJ_xdiff : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ (fun y ↦ J y t) x)
    (hJ₀_cont : ContinuousOn J₀ (Set.Icc 0 T)) :
    totalMass L ρ T = ∫ t in (0 : ℝ)..T, (J₀ t - v L * ρ L t) := by
  have h0 : totalMass L ρ 0 = 0 := by
    rw [totalMass_apply]
    have hc : ∫ x in (0 : ℝ)..L, ρ x 0 = ∫ _ in (0 : ℝ)..L, (0 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦ hinit x ((Set.uIcc_of_le hL).symm ▸ hx)
    simpa using hc
  have hsub := totalMass_sub_initial_eq_flux_integral hL hT hcons hflow hin hout hρ_cont
    hρ_tdiff hρ_tderiv_cont hJ_cont hJ_xdiff hJ₀_cont
  linarith

/-! ### $L^2$ energy dissipation and IBVP uniqueness -/

/-- Spatial $L^2$ energy `(1 / 2) * ∫ x in 0..L, ρ(x, t)^2` at time `t`. -/
noncomputable def l2Energy (L : ℝ) (ρ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (ρ x t) ^ 2

/-- Definitional unfolding of `l2Energy`. -/
theorem l2Energy_def (L : ℝ) (ρ : ℝ → ℝ → ℝ) (t : ℝ) :
    l2Energy L ρ t = (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (ρ x t) ^ 2 := rfl

/-- Evaluation formula for `l2Energy` in `simp`-normal form. -/
@[simp, grind =]
theorem l2Energy_apply (L : ℝ) (ρ : ℝ → ℝ → ℝ) (t : ℝ) :
    l2Energy L ρ t = (2⁻¹ : ℝ) * ∫ x in (0 : ℝ)..L, ρ x t ^ 2 := by
  simp [l2Energy]

/-- Exact $L^2$ energy dissipation identity for homogeneous constant-coefficient solutions of the
convection-diffusion initial-boundary-value problem. -/
theorem hasDerivAt_l2Energy_eq
    {L D v : ℝ} {T₀ : Set ℝ} {w : ℝ → ℝ → ℝ} {t : ℝ}
    (hL : 0 ≤ L) (hT₀ : IsOpen T₀) (ht : t ∈ T₀)
    (hpde : IsSimpleConvectionDiffusionOn (Set.Ioo 0 L) T₀ (fun _ ↦ D) (fun _ ↦ v) w)
    (hin : HasInletFeedRate T₀ (fun _ ↦ D) (fun _ ↦ v) (fun _ ↦ 0) w)
    (hout : HasOutletZeroNeumann T₀ L w)
    (hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.2 p.1) (T₀ ×ˢ Set.Icc 0 L))
    (hw_tdiff : ∀ x ∈ Set.Icc 0 L, ∀ s ∈ T₀, DifferentiableAt ℝ (fun r ↦ w x r) s)
    (hw_tderiv_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ w p.2 r) p.1) (T₀ ×ˢ Set.Icc 0 L))
    (hw_xcont : ContinuousOn (fun x ↦ deriv (fun y ↦ w y t) x) (Set.Icc 0 L))
    (hw_xdiff : ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ (fun y ↦ w y t) x)
    (hw_xxdiff :
      ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ w z t) y) x)
    (hw_xxint :
      IntervalIntegrable (fun x ↦ deriv (fun y ↦ deriv (fun z ↦ w z t) y) x) volume 0 L) :
    HasDerivAt (l2Energy L w)
      (-D * (∫ x in (0 : ℝ)..L, (deriv (fun y ↦ w y t) x) ^ 2) -
        (v / 2) * (w 0 t ^ 2 + w L t ^ 2)) t := by
  have huIcc : [[(0 : ℝ), L]] = Set.Icc 0 L := Set.uIcc_of_le hL
  have hsq_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (w p.2 p.1) ^ 2) (T₀ ×ˢ [[(0 : ℝ), L]]) := by
    rw [huIcc]
    exact hw_cont.pow 2
  have hsq_tdiff : ∀ x ∈ [[(0 : ℝ), L]], ∀ s ∈ T₀, DifferentiableAt ℝ (fun r ↦ (w x r) ^ 2) s :=
    fun x hx s hs ↦ (hw_tdiff x (huIcc ▸ hx) s hs).pow 2
  have hsq_deriv : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun r ↦ (w p.2 r) ^ 2) p.1) (T₀ ×ˢ [[(0 : ℝ), L]]) := by
    have hmul : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * w p.2 p.1 * deriv (fun r ↦ w p.2 r) p.1)
        (T₀ ×ˢ Set.Icc 0 L) :=
      ((continuousOn_const.mul hw_cont).mul hw_tderiv_cont)
    rw [huIcc]
    refine hmul.congr fun p hp ↦ ?_
    rw [deriv_fun_pow (hw_tdiff p.2 hp.2 p.1 hp.1) 2]
    norm_num
  have hE_int := (hasDerivAt_intervalIntegral_of_continuousOn_deriv (F := fun s x ↦ (w x s) ^ 2)
    hT₀ ht hsq_cont hsq_tdiff hsq_deriv).const_mul (1 / 2 : ℝ)
  have hhalf_eq : (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, deriv (fun r ↦ (w x r) ^ 2) t =
      ∫ x in (0 : ℝ)..L, w x t * deriv (fun r ↦ w x r) t := by
    have hcongr1 : (∫ x in (0 : ℝ)..L, deriv (fun r ↦ (w x r) ^ 2) t) =
        ∫ x in (0 : ℝ)..L, 2 * (w x t * deriv (fun r ↦ w x r) t) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      have hx' : x ∈ Set.Icc 0 L := huIcc ▸ hx
      rw [deriv_fun_pow (hw_tdiff x hx' t ht) 2]
      norm_num
      ring
    rw [hcongr1, intervalIntegral.integral_const_mul]
    ring
  have hcongr_pde : (∫ x in (0 : ℝ)..L, w x t * deriv (fun r ↦ w x r) t) =
      ∫ x in (0 : ℝ)..L,
        (D * (w x t * deriv (fun y ↦ deriv (fun z ↦ w z t) y) x) -
          v * (w x t * deriv (fun y ↦ w y t) x)) := by
    refine intervalIntegral.integral_congr_ae_restrict ?_
    filter_upwards [ae_mem_Ioo_restrict_uIoc hL] with x hx
    rw [hpde x hx t ht]
    ring
  have hwx_cont_t : ContinuousOn (fun x ↦ w x t) (Set.Icc 0 L) :=
    hw_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩
  have hint_wwx : IntervalIntegrable (fun x ↦ w x t * deriv (fun y ↦ w y t) x) volume 0 L :=
    (hwx_cont_t.mul hw_xcont).intervalIntegrable_of_Icc hL
  have hint_wwxx : IntervalIntegrable
      (fun x ↦ w x t * deriv (fun y ↦ deriv (fun z ↦ w z t) y) x) volume 0 L :=
    hw_xxint.continuousOn_mul (by simpa [huIcc] using hwx_cont_t)
  have hsplit : (∫ x in (0 : ℝ)..L,
        (D * (w x t * deriv (fun y ↦ deriv (fun z ↦ w z t) y) x) -
          v * (w x t * deriv (fun y ↦ w y t) x))) =
      D * (∫ x in (0 : ℝ)..L, w x t * deriv (fun y ↦ deriv (fun z ↦ w z t) y) x) -
        v * (∫ x in (0 : ℝ)..L, w x t * deriv (fun y ↦ w y t) x) := by
    rw [intervalIntegral.integral_sub (hint_wwxx.const_mul D) (hint_wwx.const_mul v),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hibp : (∫ x in (0 : ℝ)..L, w x t * deriv (fun y ↦ deriv (fun z ↦ w z t) y) x) =
      w L t * deriv (fun y ↦ w y t) L - w 0 t * deriv (fun y ↦ w y t) 0 -
        ∫ x in (0 : ℝ)..L, (deriv (fun y ↦ w y t) x) ^ 2 := by
    have hibp0 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (by simpa [huIcc] using hwx_cont_t)
      (by simpa [huIcc] using hw_xcont)
      (fun x hx ↦ (hw_xdiff x (by simpa [min_eq_left hL, max_eq_right hL] using hx)).hasDerivAt)
      (fun x hx ↦ (hw_xxdiff x (by simpa [min_eq_left hL, max_eq_right hL] using hx)).hasDerivAt)
      (hw_xcont.intervalIntegrable_of_Icc hL)
      hw_xxint
    have hsq_eq : (∫ x in (0 : ℝ)..L, deriv (fun y ↦ w y t) x * deriv (fun y ↦ w y t) x) =
        ∫ x in (0 : ℝ)..L, (deriv (fun y ↦ w y t) x) ^ 2 := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring
    simpa [hsq_eq] using hibp0
  have hconv : (∫ x in (0 : ℝ)..L, w x t * deriv (fun y ↦ w y t) x) =
      (1 / 2 : ℝ) * (w L t) ^ 2 - (1 / 2 : ℝ) * (w 0 t) ^ 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL
      ((hwx_cont_t.pow 2).const_mul (1 / 2 : ℝ)) ?_ hint_wwx
    intro x hx
    have hda := ((hw_xdiff x hx).hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)
    convert hda using 1
    ring
  have hin0 : -(D * deriv (fun y ↦ w y t) 0) + v * w 0 t = 0 := by
    simpa [flowOfDensity_apply] using (hin t ht).2
  have houtL : deriv (fun y ↦ w y t) L = 0 := hout t ht
  have hfinal : (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, deriv (fun r ↦ (w x r) ^ 2) t) =
      -D * (∫ x in (0 : ℝ)..L, (deriv (fun y ↦ w y t) x) ^ 2) -
        (v / 2) * (w 0 t ^ 2 + w L t ^ 2) := by
    rw [hhalf_eq, hcongr_pde, hsplit, hibp, hconv, houtL]
    have hDv : D * deriv (fun y ↦ w y t) 0 = v * w 0 t := by linarith
    linear_combination -w 0 t * hDv
  rw [hfinal] at hE_int
  exact hE_int

/-- Derivative equality for the $L^2$ energy dissipation identity. -/
theorem deriv_l2Energy_eq
    {L D v : ℝ} {T₀ : Set ℝ} {w : ℝ → ℝ → ℝ} {t : ℝ}
    (hL : 0 ≤ L) (hT₀ : IsOpen T₀) (ht : t ∈ T₀)
    (hpde : IsSimpleConvectionDiffusionOn (Set.Ioo 0 L) T₀ (fun _ ↦ D) (fun _ ↦ v) w)
    (hin : HasInletFeedRate T₀ (fun _ ↦ D) (fun _ ↦ v) (fun _ ↦ 0) w)
    (hout : HasOutletZeroNeumann T₀ L w)
    (hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.2 p.1) (T₀ ×ˢ Set.Icc 0 L))
    (hw_tdiff : ∀ x ∈ Set.Icc 0 L, ∀ s ∈ T₀, DifferentiableAt ℝ (fun r ↦ w x r) s)
    (hw_tderiv_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ w p.2 r) p.1) (T₀ ×ˢ Set.Icc 0 L))
    (hw_xcont : ContinuousOn (fun x ↦ deriv (fun y ↦ w y t) x) (Set.Icc 0 L))
    (hw_xdiff : ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ (fun y ↦ w y t) x)
    (hw_xxdiff :
      ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ w z t) y) x)
    (hw_xxint :
      IntervalIntegrable (fun x ↦ deriv (fun y ↦ deriv (fun z ↦ w z t) y) x) volume 0 L) :
    deriv (l2Energy L w) t =
      -D * (∫ x in (0 : ℝ)..L, (deriv (fun y ↦ w y t) x) ^ 2) -
        (v / 2) * (w 0 t ^ 2 + w L t ^ 2) :=
  (hasDerivAt_l2Energy_eq hL hT₀ ht hpde hin hout hw_cont hw_tdiff hw_tderiv_cont
    hw_xcont hw_xdiff hw_xxdiff hw_xxint).deriv

/-- Non-positivity of the $L^2$ energy time derivative for `D ≥ 0` and `v ≥ 0`. -/
theorem deriv_l2Energy_nonpos
    {L D v : ℝ} {T₀ : Set ℝ} {w : ℝ → ℝ → ℝ} {t : ℝ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hv : 0 ≤ v) (hT₀ : IsOpen T₀) (ht : t ∈ T₀)
    (hpde : IsSimpleConvectionDiffusionOn (Set.Ioo 0 L) T₀ (fun _ ↦ D) (fun _ ↦ v) w)
    (hin : HasInletFeedRate T₀ (fun _ ↦ D) (fun _ ↦ v) (fun _ ↦ 0) w)
    (hout : HasOutletZeroNeumann T₀ L w)
    (hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.2 p.1) (T₀ ×ˢ Set.Icc 0 L))
    (hw_tdiff : ∀ x ∈ Set.Icc 0 L, ∀ s ∈ T₀, DifferentiableAt ℝ (fun r ↦ w x r) s)
    (hw_tderiv_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ w p.2 r) p.1) (T₀ ×ˢ Set.Icc 0 L))
    (hw_xcont : ContinuousOn (fun x ↦ deriv (fun y ↦ w y t) x) (Set.Icc 0 L))
    (hw_xdiff : ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ (fun y ↦ w y t) x)
    (hw_xxdiff :
      ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ w z t) y) x)
    (hw_xxint :
      IntervalIntegrable (fun x ↦ deriv (fun y ↦ deriv (fun z ↦ w z t) y) x) volume 0 L) :
    deriv (l2Energy L w) t ≤ 0 := by
  rw [deriv_l2Energy_eq hL hT₀ ht hpde hin hout hw_cont hw_tdiff hw_tderiv_cont
    hw_xcont hw_xdiff hw_xxdiff hw_xxint]
  have h1 : 0 ≤ D * (∫ x in (0 : ℝ)..L, (deriv (fun y ↦ w y t) x) ^ 2) :=
    mul_nonneg hD (intervalIntegral.integral_nonneg hL fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ (v / 2) * (w 0 t ^ 2 + w L t ^ 2) :=
    mul_nonneg (div_nonneg hv zero_le_two) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

/-- Vanishing of the $L^2$ energy on `[0, T]` for the homogeneous convection-diffusion IBVP. -/
theorem l2Energy_eq_zero_of_isInitialEmpty
    {L T D v : ℝ} {w : ℝ → ℝ → ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hD : 0 ≤ D) (hv : 0 ≤ v)
    (hpde : IsSimpleConvectionDiffusionOn (Set.Ioo 0 L) (Set.Ioo 0 T) (fun _ ↦ D) (fun _ ↦ v) w)
    (hinit : IsInitialEmpty L w)
    (hin : HasInletFeedRate (Set.Ioo 0 T) (fun _ ↦ D) (fun _ ↦ v) (fun _ ↦ 0) w)
    (hout : HasOutletZeroNeumann (Set.Ioo 0 T) L w)
    (hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.2 p.1) (Set.Icc 0 T ×ˢ Set.Icc 0 L))
    (hw_tdiff : ∀ x ∈ Set.Icc 0 L, ∀ s ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun r ↦ w x r) s)
    (hw_tderiv_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ w p.2 r) p.1) (Set.Ioo 0 T ×ˢ Set.Icc 0 L))
    (hw_xcont : ∀ t ∈ Set.Ioo 0 T, ContinuousOn (fun x ↦ deriv (fun y ↦ w y t) x) (Set.Icc 0 L))
    (hw_xdiff : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ (fun y ↦ w y t) x)
    (hw_xxdiff : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 L,
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ w z t) y) x)
    (hw_xxint : ∀ t ∈ Set.Ioo 0 T,
      IntervalIntegrable (fun x ↦ deriv (fun y ↦ deriv (fun z ↦ w z t) y) x) volume 0 L) :
    ∀ t ∈ Set.Icc 0 T, l2Energy L w t = 0 := by
  have hE_cont : ContinuousOn (l2Energy L w) (Set.Icc 0 T) := by
    have hsq : ContinuousOn (fun p : ℝ × ℝ ↦ (w p.2 p.1) ^ 2) (Set.Icc 0 T ×ˢ Set.Icc 0 L) :=
      hw_cont.pow 2
    exact continuousOn_const.mul (continuousOn_intervalIntegral_of_continuousOn hL hsq)
  have hw_cont_open : ContinuousOn (fun p : ℝ × ℝ ↦ w p.2 p.1) (Set.Ioo 0 T ×ˢ Set.Icc 0 L) :=
    hw_cont.mono (Set.prod_mono Set.Ioo_subset_Icc_self Subset.rfl)
  have hE_anti : AntitoneOn (l2Energy L w) (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hE_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_l2Energy_eq hL isOpen_Ioo ht hpde hin hout hw_cont_open hw_tdiff
        hw_tderiv_cont (hw_xcont t ht) (hw_xdiff t ht) (hw_xxdiff t ht)
        (hw_xxint t ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact deriv_l2Energy_nonpos hL hD hv isOpen_Ioo ht hpde hin hout hw_cont_open hw_tdiff
        hw_tderiv_cont (hw_xcont t ht) (hw_xdiff t ht) (hw_xxdiff t ht) (hw_xxint t ht)
  have hE0 : l2Energy L w 0 = 0 := by
    rw [l2Energy]
    have hI0 : (∫ x in (0 : ℝ)..L, (w x 0) ^ 2) = ∫ _ in (0 : ℝ)..L, (0 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        simp [hinit x ((Set.uIcc_of_le hL).symm ▸ hx)]
    simp [hI0]
  intro t ht
  have hle : l2Energy L w t ≤ l2Energy L w 0 :=
    hE_anti (Set.left_mem_Icc.mpr hT) ht ht.1
  have hge : 0 ≤ l2Energy L w t :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hL fun _ _ ↦ sq_nonneg _)
  linarith

/-- Pointwise vanishing on `[0, L] × [0, T]` for homogeneous classical solutions when `L > 0`. -/
theorem eqOn_zero_of_homogeneous_ibvp
    {L T D v : ℝ} {w : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hT : 0 ≤ T) (hD : 0 ≤ D) (hv : 0 ≤ v)
    (hpde : IsSimpleConvectionDiffusionOn (Set.Ioo 0 L) (Set.Ioo 0 T) (fun _ ↦ D) (fun _ ↦ v) w)
    (hinit : IsInitialEmpty L w)
    (hin : HasInletFeedRate (Set.Ioo 0 T) (fun _ ↦ D) (fun _ ↦ v) (fun _ ↦ 0) w)
    (hout : HasOutletZeroNeumann (Set.Ioo 0 T) L w)
    (hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.2 p.1) (Set.Icc 0 T ×ˢ Set.Icc 0 L))
    (hw_tdiff : ∀ x ∈ Set.Icc 0 L, ∀ s ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun r ↦ w x r) s)
    (hw_tderiv_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ w p.2 r) p.1) (Set.Ioo 0 T ×ˢ Set.Icc 0 L))
    (hw_xcont : ∀ t ∈ Set.Ioo 0 T, ContinuousOn (fun x ↦ deriv (fun y ↦ w y t) x) (Set.Icc 0 L))
    (hw_xdiff : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ (fun y ↦ w y t) x)
    (hw_xxdiff : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 L,
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ w z t) y) x)
    (hw_xxint : ∀ t ∈ Set.Ioo 0 T,
      IntervalIntegrable (fun x ↦ deriv (fun y ↦ deriv (fun z ↦ w z t) y) x) volume 0 L) :
    ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T, w x t = 0 := by
  have hE := l2Energy_eq_zero_of_isInitialEmpty hL.le hT hD hv hpde hinit hin hout hw_cont
    hw_tdiff hw_tderiv_cont hw_xcont hw_xdiff hw_xxdiff hw_xxint
  intro x hx t ht
  have hIt : (∫ y in (0 : ℝ)..L, (w y t) ^ 2) = 0 := by
    have hEt := hE t ht
    rw [l2Energy] at hEt
    linarith
  have hw_cont_t : ContinuousOn (fun y ↦ (w y t) ^ 2) (Set.Icc 0 L) :=
    (hw_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨ht, hy⟩).pow 2
  by_contra hne
  have hpos : (0 : ℝ) < ∫ y in (0 : ℝ)..L, (w y t) ^ 2 := by
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
      continuousOn_const hw_cont_t (fun _ _ ↦ sq_nonneg _) ⟨x, hx, sq_pos_of_ne_zero hne⟩
    simpa using hlt
  linarith

/-- Uniqueness of classical solutions with matching initial and boundary data for constant
`D ≥ 0` and `v ≥ 0` on `[0, L] × [0, T]`. -/
theorem eqOn_of_isSimpleConvectionDiffusionOn_const_of_eq_initial
    {L T D v : ℝ} {J₀ : ℝ → ℝ} {ρ₁ ρ₂ : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hT : 0 ≤ T) (hD : 0 ≤ D) (hv : 0 ≤ v)
    (hpde₁ : IsSimpleConvectionDiffusionOn (Set.Ioo 0 L) (Set.Ioo 0 T) (fun _ ↦ D) (fun _ ↦ v) ρ₁)
    (hpde₂ : IsSimpleConvectionDiffusionOn (Set.Ioo 0 L) (Set.Ioo 0 T) (fun _ ↦ D) (fun _ ↦ v) ρ₂)
    (hinit : ∀ x ∈ Set.Icc 0 L, ρ₁ x 0 = ρ₂ x 0)
    (hin₁ : HasInletFeedRate (Set.Ioo 0 T) (fun _ ↦ D) (fun _ ↦ v) J₀ ρ₁)
    (hin₂ : HasInletFeedRate (Set.Ioo 0 T) (fun _ ↦ D) (fun _ ↦ v) J₀ ρ₂)
    (hout₁ : HasOutletZeroNeumann (Set.Ioo 0 T) L ρ₁)
    (hout₂ : HasOutletZeroNeumann (Set.Ioo 0 T) L ρ₂)
    (hcont₁ : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₁ p.2 p.1) (Set.Icc 0 T ×ˢ Set.Icc 0 L))
    (hcont₂ : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₂ p.2 p.1) (Set.Icc 0 T ×ˢ Set.Icc 0 L))
    (htdiff₁ : ∀ x ∈ Set.Icc 0 L, ∀ s ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun r ↦ ρ₁ x r) s)
    (htdiff₂ : ∀ x ∈ Set.Icc 0 L, ∀ s ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun r ↦ ρ₂ x r) s)
    (htdcont₁ :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ ρ₁ p.2 r) p.1) (Set.Ioo 0 T ×ˢ Set.Icc 0 L))
    (htdcont₂ :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ ρ₂ p.2 r) p.1) (Set.Ioo 0 T ×ˢ Set.Icc 0 L))
    (hxcont₁ : ∀ t ∈ Set.Ioo 0 T, ContinuousOn (fun x ↦ deriv (fun y ↦ ρ₁ y t) x) (Set.Icc 0 L))
    (hxcont₂ : ∀ t ∈ Set.Ioo 0 T, ContinuousOn (fun x ↦ deriv (fun y ↦ ρ₂ y t) x) (Set.Icc 0 L))
    (hxdiff₁ : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 L, DifferentiableAt ℝ (fun y ↦ ρ₁ y t) x)
    (hxdiff₂ : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 L, DifferentiableAt ℝ (fun y ↦ ρ₂ y t) x)
    (hxxdiff₁ : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 L,
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ρ₁ z t) y) x)
    (hxxdiff₂ : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 L,
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ρ₂ z t) y) x)
    (hxxint₁ : ∀ t ∈ Set.Ioo 0 T,
      IntervalIntegrable (fun x ↦ deriv (fun y ↦ deriv (fun z ↦ ρ₁ z t) y) x) volume 0 L)
    (hxxint₂ : ∀ t ∈ Set.Ioo 0 T,
      IntervalIntegrable (fun x ↦ deriv (fun y ↦ deriv (fun z ↦ ρ₂ z t) y) x) volume 0 L) :
    ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T, ρ₁ x t = ρ₂ x t := by
  let w : ℝ → ℝ → ℝ := fun x t ↦ ρ₁ x t - ρ₂ x t
  have hw_xderiv_eq : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 L,
      deriv (fun y ↦ w y t) x = deriv (fun y ↦ ρ₁ y t) x - deriv (fun y ↦ ρ₂ y t) x :=
    fun t ht x hx ↦ deriv_sub (hxdiff₁ t ht x hx) (hxdiff₂ t ht x hx)
  have hw_xx_ev : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 L,
      (fun y ↦ deriv (fun z ↦ w z t) y) =ᶠ[𝓝 x]
        (fun y ↦ deriv (fun z ↦ ρ₁ z t) y - deriv (fun z ↦ ρ₂ z t) y) := by
    intro t ht x hx
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact hw_xderiv_eq t ht y (Set.Ioo_subset_Icc_self hy)
  have hw_pde : IsSimpleConvectionDiffusionOn (Set.Ioo 0 L) (Set.Ioo 0 T)
      (fun _ ↦ D) (fun _ ↦ v) w := by
    intro x hx t ht
    have hdt : deriv (fun s ↦ w x s) t =
        deriv (fun s ↦ ρ₁ x s) t - deriv (fun s ↦ ρ₂ x s) t :=
      deriv_sub (htdiff₁ x (Set.Ioo_subset_Icc_self hx) t ht)
        (htdiff₂ x (Set.Ioo_subset_Icc_self hx) t ht)
    have hdxx : deriv (fun y ↦ deriv (fun z ↦ w z t) y) x =
        deriv (fun y ↦ deriv (fun z ↦ ρ₁ z t) y) x -
          deriv (fun y ↦ deriv (fun z ↦ ρ₂ z t) y) x := by
      rw [(hw_xx_ev t ht x hx).deriv_eq]
      exact deriv_sub (hxxdiff₁ t ht x hx) (hxxdiff₂ t ht x hx)
    rw [hdt, hdxx, hw_xderiv_eq t ht x (Set.Ioo_subset_Icc_self hx),
      hpde₁ x hx t ht, hpde₂ x hx t ht]
    ring
  have hw_init : IsInitialEmpty L w := fun x hx ↦ sub_eq_zero.mpr (hinit x hx)
  have hw_in : HasInletFeedRate (Set.Ioo 0 T) (fun _ ↦ D) (fun _ ↦ v) (fun _ ↦ 0) w := by
    intro t ht
    refine ⟨le_rfl, ?_⟩
    rw [flowOfDensity_apply, hw_xderiv_eq t ht 0 (Set.left_mem_Icc.mpr hL.le)]
    have h1 := (hin₁ t ht).2
    have h2 := (hin₂ t ht).2
    simp only [flowOfDensity_apply] at h1 h2
    change -(D * deriv (fun y ↦ ρ₁ y t) 0) + v * ρ₁ 0 t = J₀ t at h1
    change -(D * deriv (fun y ↦ ρ₂ y t) 0) + v * ρ₂ 0 t = J₀ t at h2
    dsimp [w]
    linarith
  have hw_out : HasOutletZeroNeumann (Set.Ioo 0 T) L w := by
    intro t ht
    rw [hw_xderiv_eq t ht L (Set.right_mem_Icc.mpr hL.le), hout₁ t ht, hout₂ t ht, sub_zero]
  have hw_tderiv_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ w p.2 r) p.1) (Set.Ioo 0 T ×ˢ Set.Icc 0 L) := by
    refine (htdcont₁.sub htdcont₂).congr fun p hp ↦ ?_
    exact deriv_sub (htdiff₁ p.2 hp.2 p.1 hp.1) (htdiff₂ p.2 hp.2 p.1 hp.1)
  have hw_xcont :
      ∀ t ∈ Set.Ioo 0 T, ContinuousOn (fun x ↦ deriv (fun y ↦ w y t) x) (Set.Icc 0 L) :=
    fun t ht ↦ ((hxcont₁ t ht).sub (hxcont₂ t ht)).congr fun x hx ↦ hw_xderiv_eq t ht x hx
  have hw_xxdiff : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 L,
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ w z t) y) x :=
    fun t ht x hx ↦ ((hxxdiff₁ t ht x hx).sub (hxxdiff₂ t ht x hx)).congr_of_eventuallyEq
      (hw_xx_ev t ht x hx)
  have hw_xxint : ∀ t ∈ Set.Ioo 0 T,
      IntervalIntegrable (fun x ↦ deriv (fun y ↦ deriv (fun z ↦ w z t) y) x) volume 0 L := by
    intro t ht
    refine ((hxxint₁ t ht).sub (hxxint₂ t ht)).congr_ae ?_
    filter_upwards [ae_mem_Ioo_restrict_uIoc hL.le] with x hx
    change deriv (fun y ↦ deriv (fun z ↦ ρ₁ z t) y) x -
        deriv (fun y ↦ deriv (fun z ↦ ρ₂ z t) y) x =
      deriv (fun y ↦ deriv (fun z ↦ w z t) y) x
    rw [(hw_xx_ev t ht x hx).deriv_eq, deriv_fun_sub (hxxdiff₁ t ht x hx) (hxxdiff₂ t ht x hx)]
  have hw_zero := eqOn_zero_of_homogeneous_ibvp hL hT hD hv hw_pde hw_init hw_in hw_out
    (hcont₁.sub hcont₂)
    (fun x hx s hs ↦ (htdiff₁ x hx s hs).sub (htdiff₂ x hx s hs))
    hw_tderiv_cont hw_xcont
    (fun t ht x hx ↦ (hxdiff₁ t ht x (Set.Ioo_subset_Icc_self hx)).sub
      (hxdiff₂ t ht x (Set.Ioo_subset_Icc_self hx)))
    hw_xxdiff hw_xxint
  intro x hx t ht
  exact sub_eq_zero.mp (hw_zero x hx t ht)

/-- Uniqueness of classical solutions of the initially empty convection-diffusion IBVP for
constant parameters `D ≥ 0` and `v ≥ 0`. -/
theorem eqOn_of_isSimpleConvectionDiffusionOn_const
    {L T D v : ℝ} {J₀ : ℝ → ℝ} {ρ₁ ρ₂ : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hT : 0 ≤ T) (hD : 0 ≤ D) (hv : 0 ≤ v)
    (hpde₁ : IsSimpleConvectionDiffusionOn (Set.Ioo 0 L) (Set.Ioo 0 T) (fun _ ↦ D) (fun _ ↦ v) ρ₁)
    (hpde₂ : IsSimpleConvectionDiffusionOn (Set.Ioo 0 L) (Set.Ioo 0 T) (fun _ ↦ D) (fun _ ↦ v) ρ₂)
    (hinit₁ : IsInitialEmpty L ρ₁)
    (hinit₂ : IsInitialEmpty L ρ₂)
    (hin₁ : HasInletFeedRate (Set.Ioo 0 T) (fun _ ↦ D) (fun _ ↦ v) J₀ ρ₁)
    (hin₂ : HasInletFeedRate (Set.Ioo 0 T) (fun _ ↦ D) (fun _ ↦ v) J₀ ρ₂)
    (hout₁ : HasOutletZeroNeumann (Set.Ioo 0 T) L ρ₁)
    (hout₂ : HasOutletZeroNeumann (Set.Ioo 0 T) L ρ₂)
    (hcont₁ : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₁ p.2 p.1) (Set.Icc 0 T ×ˢ Set.Icc 0 L))
    (hcont₂ : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₂ p.2 p.1) (Set.Icc 0 T ×ˢ Set.Icc 0 L))
    (htdiff₁ : ∀ x ∈ Set.Icc 0 L, ∀ s ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun r ↦ ρ₁ x r) s)
    (htdiff₂ : ∀ x ∈ Set.Icc 0 L, ∀ s ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun r ↦ ρ₂ x r) s)
    (htdcont₁ :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ ρ₁ p.2 r) p.1) (Set.Ioo 0 T ×ˢ Set.Icc 0 L))
    (htdcont₂ :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ ρ₂ p.2 r) p.1) (Set.Ioo 0 T ×ˢ Set.Icc 0 L))
    (hxcont₁ : ∀ t ∈ Set.Ioo 0 T, ContinuousOn (fun x ↦ deriv (fun y ↦ ρ₁ y t) x) (Set.Icc 0 L))
    (hxcont₂ : ∀ t ∈ Set.Ioo 0 T, ContinuousOn (fun x ↦ deriv (fun y ↦ ρ₂ y t) x) (Set.Icc 0 L))
    (hxdiff₁ : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 L, DifferentiableAt ℝ (fun y ↦ ρ₁ y t) x)
    (hxdiff₂ : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 L, DifferentiableAt ℝ (fun y ↦ ρ₂ y t) x)
    (hxxdiff₁ : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 L,
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ρ₁ z t) y) x)
    (hxxdiff₂ : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 L,
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ρ₂ z t) y) x)
    (hxxint₁ : ∀ t ∈ Set.Ioo 0 T,
      IntervalIntegrable (fun x ↦ deriv (fun y ↦ deriv (fun z ↦ ρ₁ z t) y) x) volume 0 L)
    (hxxint₂ : ∀ t ∈ Set.Ioo 0 T,
      IntervalIntegrable (fun x ↦ deriv (fun y ↦ deriv (fun z ↦ ρ₂ z t) y) x) volume 0 L) :
    ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T, ρ₁ x t = ρ₂ x t :=
  eqOn_of_isSimpleConvectionDiffusionOn_const_of_eq_initial hL hT hD hv hpde₁ hpde₂
    (fun x hx ↦ by rw [hinit₁ x hx, hinit₂ x hx]) hin₁ hin₂ hout₁ hout₂ hcont₁ hcont₂
    htdiff₁ htdiff₂ htdcont₁ htdcont₂ hxcont₁ hxcont₂ hxdiff₁ hxdiff₂
    hxxdiff₁ hxxdiff₂ hxxint₁ hxxint₂

/-! ### Non-dimensionalization -/

/-- Dimensionless density `ϱ(χ, τ) = (L / N) ρ(L χ, T τ)`. -/
noncomputable def nondimDensity (L T N : ℝ) (ρ : ℝ → ℝ → ℝ) (χ τ : ℝ) : ℝ :=
  (L / N) * ρ (L * χ) (T * τ)

/-- Definitional unfolding of `nondimDensity`. -/
theorem nondimDensity_def (L T N : ℝ) (ρ : ℝ → ℝ → ℝ) (χ τ : ℝ) :
    nondimDensity L T N ρ χ τ = (L / N) * ρ (L * χ) (T * τ) := rfl

/-- Evaluation formula for `nondimDensity`. -/
@[simp, grind =]
theorem nondimDensity_apply (L T N : ℝ) (ρ : ℝ → ℝ → ℝ) (χ τ : ℝ) :
    nondimDensity L T N ρ χ τ = (L / N) * ρ (L * χ) (T * τ) := rfl

/-- Dimensional density recovered from dimensionless density `ϱ`:
`ρ(x, t) = (N / L) ϱ(x / L, t / T)`. -/
noncomputable def dimDensity (L T N : ℝ) (ϱ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (N / L) * ϱ (x / L) (t / T)

/-- Definitional unfolding of `dimDensity`. -/
theorem dimDensity_def (L T N : ℝ) (ϱ : ℝ → ℝ → ℝ) (x t : ℝ) :
    dimDensity L T N ϱ x t = (N / L) * ϱ (x / L) (t / T) := rfl

/-- Evaluation formula for `dimDensity`. -/
@[simp, grind =]
theorem dimDensity_apply (L T N : ℝ) (ϱ : ℝ → ℝ → ℝ) (x t : ℝ) :
    dimDensity L T N ϱ x t = (N / L) * ϱ (x / L) (t / T) := rfl

/-- Dimensionless diffusion coefficient `δ(χ) = D(L χ) (T / L^2)`. -/
noncomputable def nondimDiffusion (L T : ℝ) (D : ℝ → ℝ) (χ : ℝ) : ℝ :=
  D (L * χ) * (T / L ^ 2)

/-- Definitional unfolding of `nondimDiffusion`. -/
theorem nondimDiffusion_def (L T : ℝ) (D : ℝ → ℝ) (χ : ℝ) :
    nondimDiffusion L T D χ = D (L * χ) * (T / L ^ 2) := rfl

/-- Evaluation formula for `nondimDiffusion`. -/
@[simp, grind =]
theorem nondimDiffusion_apply (L T : ℝ) (D : ℝ → ℝ) (χ : ℝ) :
    nondimDiffusion L T D χ = D (L * χ) * (T / L ^ 2) := rfl

/-- Dimensionless mean speed `ω(χ) = v(L χ) (T / L)`. -/
noncomputable def nondimSpeed (L T : ℝ) (v : ℝ → ℝ) (χ : ℝ) : ℝ :=
  v (L * χ) * (T / L)

/-- Definitional unfolding of `nondimSpeed`. -/
theorem nondimSpeed_def (L T : ℝ) (v : ℝ → ℝ) (χ : ℝ) :
    nondimSpeed L T v χ = v (L * χ) * (T / L) := rfl

/-- Evaluation formula for `nondimSpeed`. -/
@[simp, grind =]
theorem nondimSpeed_apply (L T : ℝ) (v : ℝ → ℝ) (χ : ℝ) :
    nondimSpeed L T v χ = v (L * χ) * (T / L) := rfl

/-- Dimensionless inlet feed rate `ζ(τ) = (T / N) J₀(T τ)` under consistent time units. -/
noncomputable def nondimFeedRate (T N : ℝ) (J₀ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (T / N) * J₀ (T * τ)

/-- Definitional unfolding of `nondimFeedRate`. -/
theorem nondimFeedRate_def (T N : ℝ) (J₀ : ℝ → ℝ) (τ : ℝ) :
    nondimFeedRate T N J₀ τ = (T / N) * J₀ (T * τ) := rfl

/-- Evaluation formula for `nondimFeedRate`. -/
@[simp, grind =]
theorem nondimFeedRate_apply (T N : ℝ) (J₀ : ℝ → ℝ) (τ : ℝ) :
    nondimFeedRate T N J₀ τ = (T / N) * J₀ (T * τ) := rfl

/-- `nondimDensity` is left inverse to `dimDensity` when `L, T, N ≠ 0`. -/
theorem nondimDensity_dimDensity {L T N : ℝ} (hL : L ≠ 0) (hT : T ≠ 0) (hN : N ≠ 0)
    (ϱ : ℝ → ℝ → ℝ) :
    nondimDensity L T N (dimDensity L T N ϱ) = ϱ := by
  funext χ τ
  simp only [nondimDensity_apply, dimDensity_apply]
  rw [mul_div_cancel_left₀ _ hL, mul_div_cancel_left₀ _ hT]
  field_simp

/-- `dimDensity` is left inverse to `nondimDensity` when `L, T, N ≠ 0`. -/
theorem dimDensity_nondimDensity {L T N : ℝ} (hL : L ≠ 0) (hT : T ≠ 0) (hN : N ≠ 0)
    (ρ : ℝ → ℝ → ℝ) :
    dimDensity L T N (nondimDensity L T N ρ) = ρ := by
  funext x t
  simp only [dimDensity_apply, nondimDensity_apply]
  rw [mul_div_cancel₀ _ hL, mul_div_cancel₀ _ hT]
  field_simp

private lemma deriv_t_nondimDensity (L T N : ℝ) (ρ : ℝ → ℝ → ℝ) (χ τ : ℝ) :
    deriv (fun s ↦ nondimDensity L T N ρ χ s) τ =
      (L * T / N) * deriv (fun s ↦ ρ (L * χ) s) (T * τ) := by
  simp only [nondimDensity_apply, deriv_const_mul_field]
  rw [deriv_comp_mul_left (f := fun s ↦ ρ (L * χ) s), smul_eq_mul]
  ring

private lemma deriv_x_nondimDensity (L T N : ℝ) (ρ : ℝ → ℝ → ℝ) (χ τ : ℝ) :
    deriv (fun y ↦ nondimDensity L T N ρ y τ) χ =
      (L ^ 2 / N) * deriv (fun y ↦ ρ y (T * τ)) (L * χ) := by
  simp only [nondimDensity_apply, deriv_const_mul_field]
  rw [deriv_comp_mul_left (f := fun y ↦ ρ y (T * τ)), smul_eq_mul]
  ring

private lemma deriv_xx_nondimDensity (L T N : ℝ) (ρ : ℝ → ℝ → ℝ) (χ τ : ℝ) :
    deriv (fun y ↦ deriv (fun z ↦ nondimDensity L T N ρ z τ) y) χ =
      (L ^ 3 / N) * deriv (fun y ↦ deriv (fun z ↦ ρ z (T * τ)) y) (L * χ) := by
  have hfun : (fun y ↦ deriv (fun z ↦ nondimDensity L T N ρ z τ) y) =
      fun y ↦ (L ^ 2 / N) * deriv (fun z ↦ ρ z (T * τ)) (L * y) := by
    funext y
    exact deriv_x_nondimDensity L T N ρ y τ
  rw [hfun, deriv_const_mul_field]
  rw [deriv_comp_mul_left (f := fun y ↦ deriv (fun z ↦ ρ z (T * τ)) y), smul_eq_mul]
  ring

/-- Exact equivalence between the dimensional convection-diffusion PDE on `(0, L) × (0, T)` and its
non-dimensionalization on `(0, 1) × (0, 1)`. -/
theorem isSimpleConvectionDiffusionOn_nondim_iff
    {L T N : ℝ} (hL : 0 < L) (hT : 0 < T) (hN : N ≠ 0)
    (D v : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    IsSimpleConvectionDiffusionOn (Set.Ioo 0 L) (Set.Ioo 0 T) D v ρ ↔
      IsSimpleConvectionDiffusionOn (Set.Ioo 0 1) (Set.Ioo 0 1)
        (nondimDiffusion L T D) (nondimSpeed L T v) (nondimDensity L T N ρ) := by
  have hscale : L * T / N ≠ 0 := div_ne_zero (mul_ne_zero hL.ne' hT.ne') hN
  have hpoint : ∀ χ τ : ℝ,
      (deriv (fun s ↦ nondimDensity L T N ρ χ s) τ =
        nondimDiffusion L T D χ *
            deriv (fun y ↦ deriv (fun z ↦ nondimDensity L T N ρ z τ) y) χ -
          nondimSpeed L T v χ * deriv (fun y ↦ nondimDensity L T N ρ y τ) χ) ↔
      (deriv (fun s ↦ ρ (L * χ) s) (T * τ) =
        D (L * χ) * deriv (fun y ↦ deriv (fun z ↦ ρ z (T * τ)) y) (L * χ) -
          v (L * χ) * deriv (fun y ↦ ρ y (T * τ)) (L * χ)) := by
    intro χ τ
    rw [deriv_t_nondimDensity, deriv_xx_nondimDensity, deriv_x_nondimDensity]
    simp only [nondimDiffusion_apply, nondimSpeed_apply]
    have hLne : L ≠ 0 := hL.ne'
    have hrhs : (D (L * χ) * (T / L ^ 2)) *
          ((L ^ 3 / N) * deriv (fun y ↦ deriv (fun z ↦ ρ z (T * τ)) y) (L * χ)) -
        (v (L * χ) * (T / L)) * ((L ^ 2 / N) * deriv (fun y ↦ ρ y (T * τ)) (L * χ)) =
        (L * T / N) * (D (L * χ) * deriv (fun y ↦ deriv (fun z ↦ ρ z (T * τ)) y) (L * χ) -
          v (L * χ) * deriv (fun y ↦ ρ y (T * τ)) (L * χ)) := by
      field_simp
    rw [hrhs]
    exact mul_right_inj' hscale
  constructor
  · intro h χ hχ τ hτ
    have hx : L * χ ∈ Set.Ioo 0 L :=
      ⟨mul_pos hL hχ.1, by simpa using mul_lt_mul_of_pos_left hχ.2 hL⟩
    have ht : T * τ ∈ Set.Ioo 0 T :=
      ⟨mul_pos hT hτ.1, by simpa using mul_lt_mul_of_pos_left hτ.2 hT⟩
    exact (hpoint χ τ).mpr (h (L * χ) hx (T * τ) ht)
  · intro h x hx t ht
    have hχ : x / L ∈ Set.Ioo 0 1 := ⟨div_pos hx.1 hL, (div_lt_one hL).mpr hx.2⟩
    have hτ : t / T ∈ Set.Ioo 0 1 := ⟨div_pos ht.1 hT, (div_lt_one hT).mpr ht.2⟩
    have hp := (hpoint (x / L) (t / T)).mp (h (x / L) hχ (t / T) hτ)
    rwa [mul_div_cancel₀ _ hL.ne', mul_div_cancel₀ _ hT.ne'] at hp

/-- Equivalence of the empty initial condition under non-dimensionalization. -/
theorem isInitialEmpty_nondim_iff
    {L T N : ℝ} (hL : 0 < L) (hN : N ≠ 0) (ρ : ℝ → ℝ → ℝ) :
    IsInitialEmpty L ρ ↔ IsInitialEmpty 1 (nondimDensity L T N ρ) := by
  have hLN : L / N ≠ 0 := div_ne_zero hL.ne' hN
  constructor
  · intro h χ hχ
    rw [nondimDensity_apply, mul_zero,
      h (L * χ) ⟨mul_nonneg hL.le hχ.1, by simpa using mul_le_mul_of_nonneg_left hχ.2 hL.le⟩,
      mul_zero]
  · intro h x hx
    have hχ : x / L ∈ Set.Icc 0 1 := ⟨div_nonneg hx.1 hL.le, (div_le_one hL).mpr hx.2⟩
    have hx0 := h (x / L) hχ
    rw [nondimDensity_apply, mul_zero, mul_div_cancel₀ _ hL.ne', mul_eq_zero] at hx0
    exact hx0.resolve_left hLN

/-- Equivalence of the repaired inlet Robin feed-rate condition under non-dimensionalization. -/
theorem hasInletFeedRate_nondim_iff
    {L T N : ℝ} (hL : 0 < L) (hT : 0 < T) (hN : 0 < N)
    (D v J₀ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    HasInletFeedRate (Set.Ioo 0 T) D v J₀ ρ ↔
      HasInletFeedRate (Set.Ioo 0 1) (nondimDiffusion L T D) (nondimSpeed L T v)
        (nondimFeedRate T N J₀) (nondimDensity L T N ρ) := by
  have hTN_pos : 0 < T / N := div_pos hT hN
  have hflow_scale : ∀ τ : ℝ,
      flowOfDensity (nondimDiffusion L T D) (nondimSpeed L T v) (nondimDensity L T N ρ) 0 τ =
        (T / N) * flowOfDensity D v ρ 0 (T * τ) := by
    intro τ
    rw [flowOfDensity_apply, deriv_x_nondimDensity, nondimDiffusion_apply, nondimSpeed_apply,
      nondimDensity_apply, mul_zero, flowOfDensity_apply]
    have hLne : L ≠ 0 := hL.ne'
    field_simp
  constructor
  · intro h τ hτ
    have ht : T * τ ∈ Set.Ioo 0 T :=
      ⟨mul_pos hT hτ.1, by simpa using mul_lt_mul_of_pos_left hτ.2 hT⟩
    obtain ⟨hnn, heq⟩ := h (T * τ) ht
    refine ⟨mul_nonneg hTN_pos.le hnn, ?_⟩
    rw [hflow_scale, heq, nondimFeedRate_apply]
  · intro h t ht
    have hτ : t / T ∈ Set.Ioo 0 1 := ⟨div_pos ht.1 hT, (div_lt_one hT).mpr ht.2⟩
    obtain ⟨hnn, heq⟩ := h (t / T) hτ
    rw [nondimFeedRate_apply, mul_div_cancel₀ _ hT.ne'] at hnn heq
    rw [hflow_scale, mul_div_cancel₀ _ hT.ne'] at heq
    exact ⟨nonneg_of_mul_nonneg_right hnn hTN_pos, mul_left_cancel₀ hTN_pos.ne' heq⟩

/-- Equivalence of the outlet zero-Neumann condition under non-dimensionalization. -/
theorem hasOutletZeroNeumann_nondim_iff
    {L T N : ℝ} (hL : 0 < L) (hT : 0 < T) (hN : N ≠ 0) (ρ : ℝ → ℝ → ℝ) :
    HasOutletZeroNeumann (Set.Ioo 0 T) L ρ ↔
      HasOutletZeroNeumann (Set.Ioo 0 1) 1 (nondimDensity L T N ρ) := by
  have hL2N : L ^ 2 / N ≠ 0 := div_ne_zero (pow_ne_zero 2 hL.ne') hN
  constructor
  · intro h τ hτ
    have ht : T * τ ∈ Set.Ioo 0 T :=
      ⟨mul_pos hT hτ.1, by simpa using mul_lt_mul_of_pos_left hτ.2 hT⟩
    rw [deriv_x_nondimDensity, mul_one, h (T * τ) ht, mul_zero]
  · intro h t ht
    have hτ : t / T ∈ Set.Ioo 0 1 := ⟨div_pos ht.1 hT, (div_lt_one hT).mpr ht.2⟩
    have h1 := h (t / T) hτ
    rw [deriv_x_nondimDensity, mul_one, mul_div_cancel₀ _ hT.ne', mul_eq_zero] at h1
    exact h1.resolve_left hL2N

/-- Combined equivalence of initial and boundary conditions under non-dimensionalization. -/
theorem boundaryConditions_nondim_iff
    {L T N : ℝ} (hL : 0 < L) (hT : 0 < T) (hN : 0 < N)
    (D v J₀ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    (IsInitialEmpty L ρ ∧
        HasInletFeedRate (Set.Ioo 0 T) D v J₀ ρ ∧
        HasOutletZeroNeumann (Set.Ioo 0 T) L ρ) ↔
      (IsInitialEmpty 1 (nondimDensity L T N ρ) ∧
        HasInletFeedRate (Set.Ioo 0 1) (nondimDiffusion L T D) (nondimSpeed L T v)
          (nondimFeedRate T N J₀) (nondimDensity L T N ρ) ∧
        HasOutletZeroNeumann (Set.Ioo 0 1) 1 (nondimDensity L T N ρ)) := by
  rw [isInitialEmpty_nondim_iff hL hN.ne',
    hasInletFeedRate_nondim_iff hL hT hN,
    hasOutletZeroNeumann_nondim_iff hL hT hN.ne']

/-- When `x ↦ ∂ₓρ(x, T τ)` is continuous at `x = L`, the dimensionless outlet zero-Neumann
condition yields `lim_{χ → 1} ∂_χ ϱ(χ, τ) = 0`. -/
theorem tendsto_deriv_nondimDensity_one
    {L T N : ℝ} (hT : 0 < T) (ρ : ℝ → ℝ → ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    (hout : HasOutletZeroNeumann (Set.Ioo 0 T) L ρ)
    (hcont : ContinuousAt (fun x ↦ deriv (fun y ↦ ρ y (T * τ)) x) L) :
    Tendsto (fun χ ↦ deriv (fun y ↦ nondimDensity L T N ρ y τ) χ) (𝓝 1) (𝓝 0) := by
  have ht : T * τ ∈ Set.Ioo 0 T :=
    ⟨mul_pos hT hτ.1, by simpa using mul_lt_mul_of_pos_left hτ.2 hT⟩
  have hlim : Tendsto (fun χ ↦ (L ^ 2 / N) * deriv (fun y ↦ ρ y (T * τ)) (L * χ))
      (𝓝 1) (𝓝 ((L ^ 2 / N) * deriv (fun y ↦ ρ y (T * τ)) L)) := by
    have hmul : Tendsto (fun χ : ℝ ↦ L * χ) (𝓝 1) (𝓝 L) := by
      simpa using (continuous_const_mul L).continuousAt.tendsto (x := 1)
    exact tendsto_const_nhds.mul (hcont.tendsto.comp hmul)
  have hfun : (fun χ ↦ deriv (fun y ↦ nondimDensity L T N ρ y τ) χ) =
      fun χ ↦ (L ^ 2 / N) * deriv (fun y ↦ ρ y (T * τ)) (L * χ) := by
    funext χ
    exact deriv_x_nondimDensity L T N ρ χ τ
  rw [hfun]
  rw [hout (T * τ) ht, mul_zero] at hlim
  exact hlim

/-! ### Concrete non-vacuity witnesses -/

/-- Separable cosine heat mode `exp(-D (π / L)^2 t) cos(π x / L)`, solving the pure-diffusion
homogeneous convection-diffusion problem on `[0, L]` with `v = 0` and `J₀ = 0`. -/
noncomputable def cosineMode (D L x t : ℝ) : ℝ :=
  Real.exp (-D * (Real.pi / L) ^ 2 * t) * Real.cos (Real.pi * x / L)

/-- Evaluation formula for `cosineMode`. -/
@[simp, grind =]
theorem cosineMode_apply (D L x t : ℝ) :
    cosineMode D L x t = Real.exp (-D * (Real.pi / L) ^ 2 * t) * Real.cos (Real.pi * x / L) := rfl

/-- `cosineMode` is strictly nontrivial at `(0, 0)`. -/
theorem cosineMode_zero_zero (D L : ℝ) : cosineMode D L 0 0 = 1 := by
  simp [cosineMode]

private lemma cosineMode_hasDerivAt_t (D L x t : ℝ) :
    HasDerivAt (fun s ↦ cosineMode D L x s)
      (-D * (Real.pi / L) ^ 2 * cosineMode D L x t) t := by
  have h1 : HasDerivAt (fun s ↦ -D * (Real.pi / L) ^ 2 * s) (-D * (Real.pi / L) ^ 2) t := by
    have h0 := (hasDerivAt_id t).const_mul (-D * (Real.pi / L) ^ 2)
    simpa using h0
  have h2 := ((Real.hasDerivAt_exp _).comp t h1).mul_const (Real.cos (Real.pi * x / L))
  dsimp only [Function.comp_def] at h2
  have hval : Real.exp (-D * (Real.pi / L) ^ 2 * t) * (-D * (Real.pi / L) ^ 2) *
      Real.cos (Real.pi * x / L) = -D * (Real.pi / L) ^ 2 * cosineMode D L x t := by
    unfold cosineMode
    ring
  rw [hval] at h2
  exact h2

private lemma cosineMode_hasDerivAt_x (D L x t : ℝ) :
    HasDerivAt (fun y ↦ cosineMode D L y t)
      (-(Real.pi / L) * Real.exp (-D * (Real.pi / L) ^ 2 * t) *
        Real.sin (Real.pi * x / L)) x := by
  have h1 : HasDerivAt (fun y ↦ Real.pi * y / L) (Real.pi / L) x := by
    have hmul := (hasDerivAt_id x).const_mul Real.pi
    simpa [mul_div_assoc] using hmul.div_const L
  have h2 := ((Real.hasDerivAt_cos _).comp x h1).const_mul (Real.exp (-D * (Real.pi / L) ^ 2 * t))
  dsimp only [Function.comp_def] at h2
  have hval : Real.exp (-D * (Real.pi / L) ^ 2 * t) * (-Real.sin (Real.pi * x / L) *
      (Real.pi / L)) = -(Real.pi / L) * Real.exp (-D * (Real.pi / L) ^ 2 * t) *
      Real.sin (Real.pi * x / L) := by
    ring
  rw [hval] at h2
  exact h2

private lemma cosineMode_deriv_x (D L x t : ℝ) :
    deriv (fun y ↦ cosineMode D L y t) x =
      -(Real.pi / L) * Real.exp (-D * (Real.pi / L) ^ 2 * t) * Real.sin (Real.pi * x / L) :=
  (cosineMode_hasDerivAt_x D L x t).deriv

private lemma cosineMode_hasDerivAt_xx (D L x t : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ cosineMode D L z t) y)
      (-(Real.pi / L) ^ 2 * cosineMode D L x t) x := by
  have hfun : (fun y ↦ deriv (fun z ↦ cosineMode D L z t) y) =
      fun y ↦ -(Real.pi / L) * Real.exp (-D * (Real.pi / L) ^ 2 * t) *
        Real.sin (Real.pi * y / L) := by
    funext y
    exact cosineMode_deriv_x D L y t
  rw [hfun]
  have h1 : HasDerivAt (fun y ↦ Real.pi * y / L) (Real.pi / L) x := by
    simpa [mul_div_assoc] using ((hasDerivAt_id x).const_mul Real.pi).div_const L
  have h2 := ((Real.hasDerivAt_sin _).comp x h1).const_mul
    (-(Real.pi / L) * Real.exp (-D * (Real.pi / L) ^ 2 * t))
  have hval : -(Real.pi / L) * Real.exp (-D * (Real.pi / L) ^ 2 * t) *
      (Real.cos (Real.pi * x / L) * (Real.pi / L)) = -(Real.pi / L) ^ 2 * cosineMode D L x t := by
    unfold cosineMode
    ring
  rw [hval] at h2
  exact h2

/-- `cosineMode D L` satisfies the non-divergence convection-diffusion PDE with `v = 0`. -/
theorem cosineMode_isSimpleConvectionDiffusion (D L : ℝ) :
    IsSimpleConvectionDiffusionOn Set.univ Set.univ (fun _ ↦ D) (fun _ ↦ 0) (cosineMode D L) := by
  intro x _ t _
  rw [(cosineMode_hasDerivAt_t D L x t).deriv, (cosineMode_hasDerivAt_xx D L x t).deriv]
  ring

/-- `cosineMode D L` with its constitutive flow satisfies both the conservation law and the flow
relation everywhere. -/
theorem cosineMode_conservation_and_flow (D L : ℝ) :
    IsConservationLawOn Set.univ Set.univ (cosineMode D L)
        (flowOfDensity (fun _ ↦ D) (fun _ ↦ 0) (cosineMode D L)) ∧
      IsFlowRelationOn Set.univ Set.univ (fun _ ↦ D) (fun _ ↦ 0) (cosineMode D L)
        (flowOfDensity (fun _ ↦ D) (fun _ ↦ 0) (cosineMode D L)) := by
  refine ⟨?_, fun _ _ _ _ ↦ rfl⟩
  intro x _ t _
  have hJ : (fun y ↦ flowOfDensity (fun _ ↦ D) (fun _ ↦ 0) (cosineMode D L) y t) =
      fun y ↦ -D * deriv (fun z ↦ cosineMode D L z t) y := by
    funext y
    simp [flowOfDensity]
  rw [hJ, deriv_const_mul_field, (cosineMode_hasDerivAt_t D L x t).deriv,
    (cosineMode_hasDerivAt_xx D L x t).deriv]
  ring

/-- `cosineMode D L` satisfies the zero-flux inlet condition and zero-Neumann outlet condition
for `L ≠ 0`. -/
theorem cosineMode_boundaryConditions {L : ℝ} (D : ℝ) (hL : L ≠ 0) :
    HasInletFeedRate Set.univ (fun _ ↦ D) (fun _ ↦ 0) (fun _ ↦ 0) (cosineMode D L) ∧
      HasOutletZeroNeumann Set.univ L (cosineMode D L) := by
  refine ⟨fun t _ ↦ ⟨le_rfl, ?_⟩, fun t _ ↦ ?_⟩
  · rw [flowOfDensity_apply, cosineMode_deriv_x]
    simp
  · rw [cosineMode_deriv_x, mul_div_cancel_right₀ _ hL, Real.sin_pi, mul_zero]

/-- `cosineMode D L` has non-positive $L^2$ energy derivative
`deriv (l2Energy L (cosineMode D L)) t ≤ 0` for `0 ≤ D` and `0 < L`. -/
theorem cosineMode_l2Energy_nonpos {D L : ℝ} (hD : 0 ≤ D) (hL : 0 < L) (t : ℝ) :
    deriv (l2Energy L (cosineMode D L)) t ≤ 0 := by
  have hbc := cosineMode_boundaryConditions D hL.ne'
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ cosineMode D L p.2 p.1) (Set.univ ×ˢ Set.Icc 0 L) :=
    Continuous.continuousOn (by unfold cosineMode; fun_prop)
  have htcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun r ↦ cosineMode D L p.2 r) p.1) (Set.univ ×ˢ Set.Icc 0 L) := by
    have hfun : (fun p : ℝ × ℝ ↦ deriv (fun r ↦ cosineMode D L p.2 r) p.1) =
        fun p : ℝ × ℝ ↦ -D * (Real.pi / L) ^ 2 * cosineMode D L p.2 p.1 := by
      funext p
      exact (cosineMode_hasDerivAt_t D L p.2 p.1).deriv
    rw [hfun]
    exact Continuous.continuousOn (by unfold cosineMode; fun_prop)
  have hxcont : ContinuousOn (fun x ↦ deriv (fun y ↦ cosineMode D L y t) x) (Set.Icc 0 L) := by
    have hfun : (fun x ↦ deriv (fun y ↦ cosineMode D L y t) x) =
        fun x ↦ -(Real.pi / L) * Real.exp (-D * (Real.pi / L) ^ 2 * t) *
          Real.sin (Real.pi * x / L) := by
      funext x
      exact cosineMode_deriv_x D L x t
    rw [hfun]
    exact Continuous.continuousOn (by fun_prop)
  have hxxint : IntervalIntegrable
      (fun x ↦ deriv (fun y ↦ deriv (fun z ↦ cosineMode D L z t) y) x) volume 0 L := by
    have hfun : (fun x ↦ deriv (fun y ↦ deriv (fun z ↦ cosineMode D L z t) y) x) =
        fun x ↦ -(Real.pi / L) ^ 2 * cosineMode D L x t := by
      funext x
      exact (cosineMode_hasDerivAt_xx D L x t).deriv
    rw [hfun]
    exact (Continuous.continuousOn (by unfold cosineMode; fun_prop)).intervalIntegrable_of_Icc hL.le
  exact deriv_l2Energy_nonpos hL.le hD le_rfl isOpen_univ (Set.mem_univ t)
    (fun x _ s _ ↦ cosineMode_isSimpleConvectionDiffusion D L x (Set.mem_univ x) s (Set.mem_univ s))
    (fun s _ ↦ hbc.1 s (Set.mem_univ s))
    (fun s _ ↦ hbc.2 s (Set.mem_univ s))
    hcont
    (fun x _ s _ ↦ (cosineMode_hasDerivAt_t D L x s).differentiableAt)
    htcont hxcont
    (fun x _ ↦ (cosineMode_hasDerivAt_x D L x t).differentiableAt)
    (fun x _ ↦ (cosineMode_hasDerivAt_xx D L x t).differentiableAt)
    hxxint

/-- Constant runner density `ρ(x, t) = c`, giving a steady convective flow solution with
positive speed `v > 0` and positive inlet feed rate `J₀(t) = v c`. -/
def constDensity (c : ℝ) (_ _ : ℝ) : ℝ := c

/-- Evaluation formula for `constDensity`. -/
@[simp, grind =]
theorem constDensity_apply (c x t : ℝ) : constDensity c x t = c := rfl

/-- Constant density `c ≥ 0` solves the convection-diffusion PDE, conservation law, flow
relation, inlet feed-rate condition with `J₀(t) = v c`, outlet Neumann condition, and total mass
balance for `D ≥ 0` and `v ≥ 0`. -/
theorem constDensity_models_flow {L D v c : ℝ} (hv : 0 ≤ v) (hc : 0 ≤ c) (t : ℝ) :
    IsSimpleConvectionDiffusionOn Set.univ Set.univ (fun _ ↦ D) (fun _ ↦ v) (constDensity c) ∧
      IsConservationLawOn Set.univ Set.univ (constDensity c) (fun _ _ ↦ v * c) ∧
      IsFlowRelationOn Set.univ Set.univ (fun _ ↦ D) (fun _ ↦ v)
        (constDensity c) (fun _ _ ↦ v * c) ∧
      HasInletFeedRate Set.univ (fun _ ↦ D) (fun _ ↦ v) (fun _ ↦ v * c) (constDensity c) ∧
      HasOutletZeroNeumann Set.univ L (constDensity c) ∧
      HasDerivAt (totalMass L (constDensity c)) (v * c - v * constDensity c L t) t := by
  have hpde : IsSimpleConvectionDiffusionOn Set.univ Set.univ
      (fun _ ↦ D) (fun _ ↦ v) (constDensity c) := by
    intro x _ s _
    simp [constDensity]
  have hcons : IsConservationLawOn Set.univ Set.univ (constDensity c) (fun _ _ ↦ v * c) := by
    intro x _ s _
    simp [constDensity]
  have hflow : IsFlowRelationOn Set.univ Set.univ (fun _ ↦ D) (fun _ ↦ v)
      (constDensity c) (fun _ _ ↦ v * c) := by
    intro x _ s _
    simp [flowOfDensity_apply, constDensity]
  have hin : HasInletFeedRate Set.univ (fun _ ↦ D) (fun _ ↦ v)
      (fun _ ↦ v * c) (constDensity c) := by
    intro s _
    simp [flowOfDensity_apply, constDensity, mul_nonneg hv hc]
  have hout : HasOutletZeroNeumann Set.univ L (constDensity c) := by
    intro s _
    simp [constDensity]
  have hmass : HasDerivAt (totalMass L (constDensity c)) (v * c - v * constDensity c L t) t := by
    have hmass_const : totalMass L (constDensity c) = fun _ ↦ L * c := by
      funext s
      simp [totalMass, constDensity]
    rw [hmass_const, constDensity_apply, sub_self]
    exact hasDerivAt_const t (L * c)
  exact ⟨hpde, hcons, hflow, hin, hout, hmass⟩

private noncomputable def waveProfile (s : ℝ) : ℝ :=
  if s ≤ 0 then (-s) ^ 3 else 0

private lemma waveProfile_hasDerivAt (s : ℝ) :
    HasDerivAt waveProfile (if s ≤ 0 then -3 * s ^ 2 else 0) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : waveProfile =ᶠ[𝓝 s] fun y ↦ (-y) ^ 3 := by
      filter_upwards [isOpen_Iio.mem_nhds hs] with y hy
      simp [waveProfile, hy.le]
    have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) s := (hasDerivAt_id s).neg
    have hd : HasDerivAt (fun y : ℝ ↦ (-y) ^ 3) (-3 * s ^ 2) s := by
      convert hneg.pow 3 using 1; ring
    split_ifs with h
    · exact hd.congr_of_eventuallyEq hev
    · exact absurd hs.le h
  · split_ifs with h
    · rw [show (-3 : ℝ) * 0 ^ 2 = 0 by norm_num, hasDerivAt_iff_tendsto_slope_zero]
      have hnorm : ∀ t : ℝ, ‖t⁻¹ • (waveProfile (0 + t) - waveProfile 0)‖ ≤ t ^ 2 := fun t ↦ by
        rw [zero_add, (show waveProfile 0 = 0 by simp [waveProfile])]
        simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        by_cases ht : t = 0
        · simp [ht]
        · rcases lt_or_gt_of_ne ht with htneg | htpos
          · rw [(show waveProfile t = (-t) ^ 3 by simp [waveProfile, htneg.le]),
              abs_pow, abs_neg, abs_of_neg htneg]
            exact le_of_eq (by have : -t ≠ 0 := neg_ne_zero.mpr ht; field_simp)
          · rw [(show waveProfile t = 0 by simp [waveProfile, htpos.not_ge])]
            simp [sq_nonneg]
      have ht0 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[≠] 0) (𝓝 0) :=
        ((continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by norm_num)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds ht0 (fun t ↦ norm_nonneg _) hnorm)
    · exact absurd le_rfl h
  · have hev : waveProfile =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with y hy
      simp [waveProfile, hy.not_ge]
    split_ifs with h
    · exact absurd h hs.not_ge
    · exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

/-- Counterexample showing both Section 2 non-dimensionalization errata on genuine classical
solutions (`L = 1, T = 1, N = 1`):
1. For the positive steady solution `constDensity 1` (`D ≡ 2, v ≡ 1, J₀ ≡ 1`), the printed
   convective term `ω(0) ∂_χϱ(0, τ)` in Eq (9) vanishes (`0 ≠ 1`), and dividing `J₀` by
   `N / (T * 60)` yields `60 ≠ 1`.
2. For the initially empty `C¹` wave solution `ρ₂(x, t) = if x - t ≤ 0 then (t - x)^3 else 0`
   (`D ≡ 0, v ≡ 1, J₀(t) = t^3`), Eq (9) with `ω(0) ∂_χϱ(0, τ)` yields `-3 τ² = τ³`
   (`-3/4 ≠ 1/8` at `τ = 1/2`), while `N / (T * 60)` scaling yields `60/8 ≠ 1/8`. -/
theorem source_eq9_counterexample :
    let L : ℝ := 1; let T : ℝ := 1; let N : ℝ := 1
    let D₁ : ℝ → ℝ := fun _ ↦ 2; let v₁ : ℝ → ℝ := fun _ ↦ 1; let J₀₁ : ℝ → ℝ := fun _ ↦ 1
    let ρ₁ := constDensity 1
    let ϱ₁ := nondimDensity L T N ρ₁
    let δ₁ := nondimDiffusion L T D₁; let ω₁ := nondimSpeed L T v₁; let ζ₁ := nondimFeedRate T N J₀₁
    let D₂ : ℝ → ℝ := fun _ ↦ 0; let v₂ : ℝ → ℝ := fun _ ↦ 1; let J₀₂ : ℝ → ℝ := fun t ↦ t ^ 3
    let ρ₂ : ℝ → ℝ → ℝ := fun x t ↦ if x - t ≤ 0 then (t - x) ^ 3 else 0
    let ϱ₂ := nondimDensity L T N ρ₂
    let δ₂ := nondimDiffusion L T D₂; let ω₂ := nondimSpeed L T v₂; let ζ₂ := nondimFeedRate T N J₀₂
    (IsSimpleConvectionDiffusionOn (Set.Ioo 0 L) (Set.Ioo 0 T) D₁ v₁ ρ₁ ∧
        HasInletFeedRate (Set.Ioo 0 T) D₁ v₁ J₀₁ ρ₁ ∧
        HasOutletZeroNeumann (Set.Ioo 0 T) L ρ₁ ∧
        (∀ τ ∈ Set.Ioo 0 1,
          -δ₁ 0 * deriv (fun χ ↦ ϱ₁ χ τ) 0 + ω₁ 0 * deriv (fun χ ↦ ϱ₁ χ τ) 0 ≠ ζ₁ τ) ∧
        (∀ τ ∈ Set.Ioo 0 1,
          -δ₁ 0 * deriv (fun χ ↦ ϱ₁ χ τ) 0 + ω₁ 0 * ϱ₁ 0 τ ≠ J₀₁ (T * τ) / (N / (T * 60)))) ∧
      (IsSimpleConvectionDiffusionOn (Set.Ioo 0 L) (Set.Ioo 0 T) D₂ v₂ ρ₂ ∧
        IsInitialEmpty L ρ₂ ∧
        HasInletFeedRate (Set.Ioo 0 T) D₂ v₂ J₀₂ ρ₂ ∧
        HasOutletZeroNeumann (Set.Ioo 0 T) L ρ₂ ∧
        -δ₂ 0 * deriv (fun χ ↦ ϱ₂ χ (1 / 2)) 0 +
            ω₂ 0 * deriv (fun χ ↦ ϱ₂ χ (1 / 2)) 0 ≠ ζ₂ (1 / 2) ∧
        -δ₂ 0 * deriv (fun χ ↦ ϱ₂ χ (1 / 2)) 0 + ω₂ 0 * ϱ₂ 0 (1 / 2) ≠
          J₀₂ (T * (1 / 2)) / (N / (T * 60))) := by
  intro L T N D₁ v₁ J₀₁ ρ₁ ϱ₁ δ₁ ω₁ ζ₁ D₂ v₂ J₀₂ ρ₂ ϱ₂ δ₂ ω₂ ζ₂
  have hc := constDensity_models_flow (L := L) (D := 2) (v := 1) (c := 1)
    (by norm_num) (by norm_num) (1 / 2)
  have h1_const : ∀ τ, (fun χ ↦ ϱ₁ χ τ) = fun _ ↦ 1 := fun τ ↦ by
    funext χ; simp [ϱ₁, nondimDensity_apply, ρ₁, constDensity_apply, L, N]
  have hρ2_eq : ρ₂ = fun x t ↦ waveProfile (x - t) := by
    funext x t; simp only [ρ₂, waveProfile]; split_ifs <;> ring
  have hw_dx : ∀ x t : ℝ,
      deriv (fun y ↦ ρ₂ y t) x = if x - t ≤ 0 then -3 * (x - t) ^ 2 else 0 := fun x t ↦ by
    rw [hρ2_eq]
    have hd := (waveProfile_hasDerivAt (x - t)).comp x ((hasDerivAt_id x).sub_const t)
    simpa [Function.comp_def] using hd.deriv
  have hw_dt : ∀ x t : ℝ,
      deriv (fun s ↦ ρ₂ x s) t = if x - t ≤ 0 then 3 * (x - t) ^ 2 else 0 := fun x t ↦ by
    rw [hρ2_eq]
    have hd := (waveProfile_hasDerivAt (x - t)).comp t ((hasDerivAt_id t).const_sub x)
    have hderiv : deriv (fun s ↦ waveProfile (x - s)) t =
        (if x - t ≤ 0 then -3 * (x - t) ^ 2 else 0) * -1 := by
      simpa [Function.comp_def] using hd.deriv
    rw [hderiv]; split_ifs <;> ring
  have hϱ2_eq : (fun χ ↦ ϱ₂ χ (1 / 2)) = fun χ ↦ ρ₂ χ (1 / 2) := by
    funext χ; simp [ϱ₂, nondimDensity_apply, L, T, N]
  refine ⟨⟨fun x _ t _ ↦ hc.1 x (Set.mem_univ _) t (Set.mem_univ _),
      fun t _ ↦ by simp [D₁, v₁, J₀₁, ρ₁],
      fun t _ ↦ hc.2.2.2.2.1 t (Set.mem_univ _), fun τ _ ↦ ?_, fun τ _ ↦ ?_⟩,
    ⟨fun x _ t _ ↦ ?_, fun x hx ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_⟩⟩
  · rw [h1_const τ, deriv_const']
    norm_num [δ₁, ω₁, ζ₁, nondimDiffusion_apply, nondimSpeed_apply, nondimFeedRate_apply,
      D₁, v₁, J₀₁, L, T, N]
  · rw [h1_const τ, deriv_const']
    norm_num [ϱ₁, nondimDensity_apply, ρ₁, constDensity_apply, ω₁, nondimSpeed_apply,
      v₁, J₀₁, L, T, N]
  · rw [hw_dt x t, hw_dx x t]; simp only [D₂, v₂, zero_mul, one_mul, zero_sub]
    split_ifs <;> ring
  · dsimp only [ρ₂]; split_ifs with h
    · have h0 : x = 0 := le_antisymm (by linarith) hx.1; simp [h0]
    · rfl
  · refine ⟨pow_nonneg ht.1.le 3, ?_⟩
    rw [flowOfDensity_apply]
    simp only [D₂, v₂, J₀₂, zero_mul, neg_zero, zero_add, one_mul, ρ₂, zero_sub]
    dsimp only [T] at ht; simp [(by linarith [ht.1] : -t ≤ 0)]
  · rw [hw_dx L t]; dsimp only [L, T] at ht ⊢; simp [(by linarith [ht.2] : ¬1 - t ≤ 0)]
  · rw [hϱ2_eq, hw_dx 0 (1 / 2)]
    norm_num [δ₂, ω₂, ζ₂, nondimDiffusion_apply, nondimSpeed_apply, nondimFeedRate_apply,
      D₂, v₂, J₀₂, L, T, N]
  · rw [hϱ2_eq, hw_dx 0 (1 / 2)]
    norm_num [ϱ₂, nondimDensity_apply, ρ₂, δ₂, ω₂, nondimDiffusion_apply,
      nondimSpeed_apply, D₂, v₂, J₀₂, L, T, N]

end Papers.arxiv_2610_35206
