module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Vedral, Dmitri Kuzmin, "Cell-vertex
   WENO schemes with shock-capturing quadrature for high-order finite element discretizations of
   hyperbolic problems", arXiv:2601.16911, https://arxiv.org/abs/2601.16911. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hyperbolic Conservation Law Benchmarks and Analytical Properties

Analytical theory in Lean with standard Lean axioms for the hyperbolic initial value problems and
numerical benchmarks in Joshua Vedral and Dmitri Kuzmin, *Cell-vertex WENO schemes with
shock-capturing quadrature for high-order finite element discretizations of hyperbolic problems*
(`arXiv:2601.16911v1`):

1. **Hyperbolic Conservation Law IVPs**: `IsClassicalScalarConservationSol`,
   `IsClassicalSystemConservationSol`, and `IsClassicalLinearAdvectionSol`.
2. **LeVeque Solid Body Rotation**: `sbrDomain`, `sbrCenter`, `sbrVelocity`, `sbrVelocityTwoPi`,
   zero divergence, isometric flow `sbrFlow`, exact solution `sbrExactSol`, smooth compactly
   supported counterexample `sbr_unscaled_not_periodic_at_one`, and sharp periodicity theorems
   `sbrExactSol_unscaled_periodic_two_pi_nat` and `sbrExactSol_twoPi_periodic_nat`.
3. **1D Inviscid Burgers Equation ($t_c = 1/(2\pi)$)**: `burgersFlux`, `burgersInit`,
   `burgersCritTime`, `burgers_benchmark_times`, pre-shock bijectivity, exact classical solution
   `burgersPreShockSol` (`burgersPreShockSol_pde`), and shock formation
   (`burgersCharMap_deriv_critTime`, `not_injOn_burgersCharMap_Ioo_of_gt`).
4. **KPP Nonconvex Benchmark**: `kppFlux`, `kppInit`, unit-norm `kppWaveVelocity`, directional
   wave-speed bound $\lambda_e = 1$ with attainment, and nonconvexity of both flux components.
5. **Compressible Polytropic Euler Benchmarks**: `eulerPressure`, `eulerPressureCons`,
   `eulerFluxMatrix`, `eulerNormalFlux`, thermodynamic positivity for modified Sod,
   Woodward–Colella, and double Mach reflection states, and Mach-$10$ Rankine–Hugoniot jump, Lax
   entropy admissibility, and top-boundary shock locus.

## Main declarations

- `Papers.arxiv_2601_16911.IsClassicalScalarConservationSol`,
  `Papers.arxiv_2601_16911.IsClassicalSystemConservationSol`,
  `Papers.arxiv_2601_16911.IsClassicalLinearAdvectionSol`
- `Papers.arxiv_2601_16911.sbrVelocity`, `Papers.arxiv_2601_16911.sbrVelocityTwoPi`,
  `Papers.arxiv_2601_16911.sbrExactSol`, `Papers.arxiv_2601_16911.sbrCounterexampleInit`,
  `Papers.arxiv_2601_16911.sbr_unscaled_not_periodic_at_one`,
  `Papers.arxiv_2601_16911.sbrExactSol_unscaled_periodic_two_pi_nat`,
  `Papers.arxiv_2601_16911.sbrExactSol_twoPi_periodic_nat`
- `Papers.arxiv_2601_16911.burgersCritTime`, `Papers.arxiv_2601_16911.burgers_benchmark_times`,
  `Papers.arxiv_2601_16911.burgersPreShockSol_pde`,
  `Papers.arxiv_2601_16911.burgersCharMap_deriv_critTime`,
  `Papers.arxiv_2601_16911.not_injOn_burgersCharMap_Ioo_of_gt`
- `Papers.arxiv_2601_16911.kppFlux`, `Papers.arxiv_2601_16911.kppWaveVelocity`,
  `Papers.arxiv_2601_16911.abs_inner_kppWaveVelocity_le_one`,
  `Papers.arxiv_2601_16911.not_convexOn_kppFlux_zero`,
  `Papers.arxiv_2601_16911.not_convexOn_kppFlux_one`
- `Papers.arxiv_2601_16911.eulerPressureCons`, `Papers.arxiv_2601_16911.eulerNormalFlux`,
  `Papers.arxiv_2601_16911.msodInit`, `Papers.arxiv_2601_16911.woodwardColellaPressureInit`,
  `Papers.arxiv_2601_16911.dmr_rankine_hugoniot`,
  `Papers.arxiv_2601_16911.dmr_lax_entropy_admissible`,
  `Papers.arxiv_2601_16911.dmr_top_boundary_shock_iff`

## Source correspondence

- `cell_vertex_weno_arxiv.tex`:
  Section 2 (`\label{eq:pde}`, lines 107–115) and Sections 5.1–5.4
  (`\label{sec:results}`, lines 435–833).

## Formalization Notes

- In `arXiv:2601.16911v1`, Section 5.1 (line 454), $\mathbf{v}(x, y) = (0.5 - y, x - 0.5)^\top$
  has revolution period $2\pi$ rather than $1$ (`sbr_unscaled_not_periodic_at_one`); exact
  periodicity holds at $t \in 2\pi\mathbb{N}$ for $\mathbf{v}$
  (`sbrExactSol_unscaled_periodic_two_pi_nat`) and at $t \in \mathbb{N}$ for $2\pi\mathbf{v}$
  (`sbrExactSol_twoPi_periodic_nat`). See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Topology Matrix
open Set Filter

namespace Papers.arxiv_2601_16911

/-! ### 1. Hyperbolic Conservation Law Initial Value Problems -/

/-- Classical solution of the $d$-dimensional scalar hyperbolic conservation law
$\partial_t u + \nabla \cdot \mathbf{f}(u) = 0$ on $\Omega \times (0, T]$ with initial condition
$u(\cdot, 0) = u_0$ on $\Omega$. -/
def IsClassicalScalarConservationSol {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (flux : ℝ → EuclideanSpace ℝ (Fin d)) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  (∀ x ∈ Ω, u x 0 = u₀ x) ∧
    ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      (∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (flux (u y t)).ofLp i) x) ∧
      deriv (fun s ↦ u x s) t +
        ∑ i : Fin d, fderiv ℝ (fun y ↦ (flux (u y t)).ofLp i) x (EuclideanSpace.single i 1) = 0

/-- Definitional characterization of `IsClassicalScalarConservationSol`. -/
@[grind =]
theorem isClassicalScalarConservationSol_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {flux : ℝ → EuclideanSpace ℝ (Fin d)} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsClassicalScalarConservationSol Ω T flux u₀ u ↔
      (∀ x ∈ Ω, u x 0 = u₀ x) ∧
        ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
          DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          (∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (flux (u y t)).ofLp i) x) ∧
          deriv (fun s ↦ u x s) t +
            ∑ i : Fin d,
              fderiv ℝ (fun y ↦ (flux (u y t)).ofLp i) x (EuclideanSpace.single i 1) = 0 :=
  Iff.rfl

/-- Every spatially and temporally constant state solves `IsClassicalScalarConservationSol`. -/
theorem isClassicalScalarConservationSol_const {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (flux : ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    IsClassicalScalarConservationSol Ω T flux (fun _ ↦ c) (fun _ _ ↦ c) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨differentiableAt_const c,
    fun i ↦ differentiableAt_const ((flux c).ofLp i), by simp⟩⟩

/-- Classical solution of a $d$-dimensional $m$-component hyperbolic system of conservation laws
$\partial_t U + \nabla \cdot \mathbf{F}(U) = 0$ on $\Omega \times (0, T]$ with initial condition
$U(\cdot, 0) = U_0$ on $\Omega$. -/
def IsClassicalSystemConservationSol {d m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (flux : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (U₀ : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ))
    (U : EuclideanSpace ℝ (Fin d) → ℝ → (Fin m → ℝ)) : Prop :=
  (∀ x ∈ Ω, U x 0 = U₀ x) ∧
    ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, ∀ k : Fin m,
      DifferentiableAt ℝ (fun s ↦ U x s k) t ∧
      (∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ flux (U y t) k i) x) ∧
      deriv (fun s ↦ U x s k) t +
        ∑ i : Fin d, fderiv ℝ (fun y ↦ flux (U y t) k i) x (EuclideanSpace.single i 1) = 0

/-- Definitional characterization of `IsClassicalSystemConservationSol`. -/
@[grind =]
theorem isClassicalSystemConservationSol_iff {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {flux : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ}
    {U₀ : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ)}
    {U : EuclideanSpace ℝ (Fin d) → ℝ → (Fin m → ℝ)} :
    IsClassicalSystemConservationSol Ω T flux U₀ U ↔
      (∀ x ∈ Ω, U x 0 = U₀ x) ∧
        ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, ∀ k : Fin m,
          DifferentiableAt ℝ (fun s ↦ U x s k) t ∧
          (∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ flux (U y t) k i) x) ∧
          deriv (fun s ↦ U x s k) t +
            ∑ i : Fin d,
              fderiv ℝ (fun y ↦ flux (U y t) k i) x (EuclideanSpace.single i 1) = 0 :=
  Iff.rfl

/-- Every spatially and temporally constant vector state solves
`IsClassicalSystemConservationSol`. -/
theorem isClassicalSystemConservationSol_const {d m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : ℝ) (flux : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (C : Fin m → ℝ) :
    IsClassicalSystemConservationSol Ω T flux (fun _ ↦ C) (fun _ _ ↦ C) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ k ↦ ⟨differentiableAt_const (C k),
    fun i ↦ differentiableAt_const (flux C k i), by simp⟩⟩

/-- Equivalence between a scalar conservation law and a $1$-component system conservation law. -/
theorem isClassicalSystemConservationSol_fin1_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : ℝ) (flux : ℝ → EuclideanSpace ℝ (Fin d)) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsClassicalSystemConservationSol Ω T (fun U (_ : Fin 1) i ↦ (flux (U 0)).ofLp i)
      (fun x (_ : Fin 1) ↦ u₀ x) (fun x t (_ : Fin 1) ↦ u x t) ↔
      IsClassicalScalarConservationSol Ω T flux u₀ u :=
  ⟨fun ⟨h0, hp⟩ ↦ ⟨fun x hx ↦ congr_fun (h0 x hx) 0, fun x hx t ht ↦ hp x hx t ht 0⟩,
   fun ⟨h0, hp⟩ ↦ ⟨fun x hx ↦ funext fun _ ↦ h0 x hx, fun x hx t ht _ ↦ hp x hx t ht⟩⟩

/-- Classical solution of the variable-coefficient linear advection equation
$\partial_t u + \nabla \cdot (\mathbf{v}(\mathbf{x}) u) = 0$ on $\Omega \times (0, T]$ with initial
datum $u(\cdot, 0) = u_0$ on $\Omega$. -/
def IsClassicalLinearAdvectionSol {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  (∀ x ∈ Ω, u x 0 = u₀ x) ∧
    ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      (∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (v y).ofLp i * u y t) x) ∧
      deriv (fun s ↦ u x s) t +
        ∑ i : Fin d, fderiv ℝ (fun y ↦ (v y).ofLp i * u y t) x (EuclideanSpace.single i 1) = 0

/-- Definitional characterization of `IsClassicalLinearAdvectionSol`. -/
@[grind =]
theorem isClassicalLinearAdvectionSol_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsClassicalLinearAdvectionSol Ω T v u₀ u ↔
      (∀ x ∈ Ω, u x 0 = u₀ x) ∧
        ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
          DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          (∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (v y).ofLp i * u y t) x) ∧
          deriv (fun s ↦ u x s) t +
            ∑ i : Fin d,
              fderiv ℝ (fun y ↦ (v y).ofLp i * u y t) x (EuclideanSpace.single i 1) = 0 :=
  Iff.rfl

/-- For a spatially constant velocity vector `v₀`, `IsClassicalLinearAdvectionSol` coincides with
`IsClassicalScalarConservationSol` for the linear flux `u ↦ u • v₀`. -/
theorem isClassicalLinearAdvectionSol_const_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsClassicalLinearAdvectionSol Ω T (fun _ ↦ v₀) u₀ u ↔
      IsClassicalScalarConservationSol Ω T (fun s ↦ s • v₀) u₀ u := by
  simp only [IsClassicalLinearAdvectionSol, IsClassicalScalarConservationSol, PiLp.smul_apply,
    smul_eq_mul, mul_comm (v₀.ofLp _)]

/-! ### 2. LeVeque Solid Body Rotation and Periodicity Analysis -/

/-- Open unit square spatial domain $\Omega = (0, 1)^2 \subset \mathbb{R}^2$ for the solid body
rotation benchmark. -/
def sbrDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x.ofLp 1 ∈ Set.Ioo (0 : ℝ) 1}

/-- Membership characterization for `sbrDomain`. -/
@[simp, grind =]
theorem mem_sbrDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sbrDomain ↔ x.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x.ofLp 1 ∈ Set.Ioo (0 : ℝ) 1 := Iff.rfl

/-- `sbrDomain` is an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_sbrDomain : IsOpen sbrDomain :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)

/-- Center $(1/2, 1/2)$ of the solid body rotation flow on $(0, 1)^2$. -/
noncomputable def sbrCenter : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]

/-- Coordinate `0` of `sbrCenter`. -/
@[simp, grind =] theorem sbrCenter_zero : sbrCenter.ofLp 0 = 1 / 2 := rfl
/-- Coordinate `1` of `sbrCenter`. -/
@[simp, grind =] theorem sbrCenter_one : sbrCenter.ofLp 1 = 1 / 2 := rfl

/-- `sbrCenter` lies in `sbrDomain`. -/
theorem sbrCenter_mem_sbrDomain : sbrCenter ∈ sbrDomain := by simp [sbrDomain]; norm_num

/-- Unscaled solid body rotation velocity field $\mathbf{v}(x_0, x_1) = (1/2 - x_1, x_0 - 1/2)$. -/
noncomputable def sbrVelocity (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2 - x.ofLp 1, x.ofLp 0 - 1 / 2]

/-- First component of `sbrVelocity`. -/
@[simp, grind =]
theorem sbrVelocity_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (sbrVelocity x).ofLp 0 = 1 / 2 - x.ofLp 1 := rfl

/-- Second component of `sbrVelocity`. -/
@[simp, grind =]
theorem sbrVelocity_one (x : EuclideanSpace ℝ (Fin 2)) :
    (sbrVelocity x).ofLp 1 = x.ofLp 0 - 1 / 2 := rfl

/-- $2\pi$-scaled solid body rotation velocity field
$\mathbf{v}_{2\pi}(x) = 2\pi(1/2 - x_1, x_0 - 1/2)$ completing one revolution per unit time. -/
noncomputable def sbrVelocityTwoPi (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 * Real.pi) • sbrVelocity x

/-- Definitional unfolding of `sbrVelocityTwoPi`. -/
@[simp, grind =]
theorem sbrVelocityTwoPi_apply (x : EuclideanSpace ℝ (Fin 2)) :
    sbrVelocityTwoPi x = (2 * Real.pi) • sbrVelocity x := rfl

/-- Characteristic rotation flow around `sbrCenter` at angular speed `ang` and time `t`. -/
noncomputable def sbrFlow (ang t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![1 / 2 + Real.cos (ang * t) * (x.ofLp 0 - 1 / 2) - Real.sin (ang * t) * (x.ofLp 1 - 1 / 2),
      1 / 2 + Real.sin (ang * t) * (x.ofLp 0 - 1 / 2) + Real.cos (ang * t) * (x.ofLp 1 - 1 / 2)]

/-- First component of `sbrFlow`. -/
@[simp, grind =]
theorem sbrFlow_zero (ang t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (sbrFlow ang t x).ofLp 0 =
      1 / 2 + Real.cos (ang * t) * (x.ofLp 0 - 1 / 2) -
        Real.sin (ang * t) * (x.ofLp 1 - 1 / 2) := rfl

/-- Second component of `sbrFlow`. -/
@[simp, grind =]
theorem sbrFlow_one (ang t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (sbrFlow ang t x).ofLp 1 =
      1 / 2 + Real.sin (ang * t) * (x.ofLp 0 - 1 / 2) +
        Real.cos (ang * t) * (x.ofLp 1 - 1 / 2) := rfl

/-- Exact method-of-characteristics solution `u(x, t) = u₀(sbrFlow ang (-t) x)` for angular speed
`ang` and initial profile `u₀`. -/
noncomputable def sbrExactSol (ang : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  u₀ (sbrFlow ang (-t) x)

/-- Definitional unfolding of `sbrExactSol`. -/
@[simp, grind =]
theorem sbrExactSol_apply (ang : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    sbrExactSol ang u₀ x t = u₀ (sbrFlow ang (-t) x) := rfl

private theorem norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private noncomputable def sbrRotCLM (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2
        ![Real.cos θ * v.ofLp 0 - Real.sin θ * v.ofLp 1,
          Real.sin θ * v.ofLp 0 + Real.cos θ * v.ofLp 1]
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }

private theorem sbrFlow_eq_center_add_rot (ang t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sbrFlow ang t x = sbrCenter + sbrRotCLM (ang * t) (x - sbrCenter) := by
  ext i; fin_cases i <;> simp [sbrFlow, sbrCenter, sbrRotCLM] <;> ring

private theorem hasFDerivAt_sbrVelocity_zero (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (sbrVelocity y).ofLp 0)
      (-(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) - y.ofLp 1) _ x
  rw [← zero_sub (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))]
  exact (hasFDerivAt_const (1 / 2 : ℝ) x).fun_sub
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt

private theorem hasFDerivAt_sbrVelocity_one (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (sbrVelocity y).ofLp 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0 - (1 / 2 : ℝ)) _ x
  rw [← sub_zero (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fun_sub
    (hasFDerivAt_const (1 / 2 : ℝ) x)

/-- The scaled velocity field `ang • sbrVelocity` has identically zero spatial divergence at every
point `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem div_smul_sbrVelocity_eq_zero (ang : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 2,
      fderiv ℝ (fun y ↦ (ang • sbrVelocity y).ofLp i) x (EuclideanSpace.single i 1) = 0 := by
  rw [Fin.sum_univ_two]
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (ang • sbrVelocity y).ofLp 0)
      (ang • -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
    simpa [PiLp.smul_apply, smul_eq_mul] using (hasFDerivAt_sbrVelocity_zero x).const_mul ang
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (ang • sbrVelocity y).ofLp 1)
      (ang • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    simpa [PiLp.smul_apply, smul_eq_mul] using (hasFDerivAt_sbrVelocity_one x).const_mul ang
  rw [h0.fderiv, h1.fderiv]; simp

/-- `sbrVelocity` has identically zero spatial divergence on $\mathbb{R}^2$. -/
theorem div_sbrVelocity_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 2, fderiv ℝ (fun y ↦ (sbrVelocity y).ofLp i) x (EuclideanSpace.single i 1) = 0 := by
  simpa using div_smul_sbrVelocity_eq_zero 1 x

/-- `sbrVelocityTwoPi` has identically zero spatial divergence on $\mathbb{R}^2$. -/
theorem div_sbrVelocityTwoPi_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 2,
      fderiv ℝ (fun y ↦ (sbrVelocityTwoPi y).ofLp i) x (EuclideanSpace.single i 1) = 0 :=
  div_smul_sbrVelocity_eq_zero (2 * Real.pi) x

/-- Identity action of `sbrFlow` at time `0`. -/
@[simp, grind =]
theorem sbrFlow_zero_time (ang : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : sbrFlow ang 0 x = x := by
  ext i; fin_cases i <;> simp [sbrFlow]

/-- Additive one-parameter group property of `sbrFlow`. -/
theorem sbrFlow_add (ang s t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sbrFlow ang (s + t) x = sbrFlow ang s (sbrFlow ang t x) := by
  ext i; fin_cases i <;> simp [sbrFlow, mul_add, Real.cos_add, Real.sin_add] <;> ring

/-- Fixed-point property of `sbrCenter` under `sbrFlow`. -/
@[simp, grind =]
theorem sbrFlow_center (ang t : ℝ) : sbrFlow ang t sbrCenter = sbrCenter := by
  ext i; fin_cases i <;> simp [sbrFlow, sbrCenter]

/-- `sbrFlow` preserves Euclidean distance to `sbrCenter`. -/
@[simp]
theorem norm_sbrFlow_sub_center (ang t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖sbrFlow ang t x - sbrCenter‖ = ‖x - sbrCenter‖ := by
  have hsq : ‖sbrFlow ang t x - sbrCenter‖ ^ 2 = ‖x - sbrCenter‖ ^ 2 := by
    rw [norm_sq_fin2, norm_sq_fin2]
    simp only [PiLp.sub_apply, sbrFlow_zero, sbrFlow_one, sbrCenter_zero, sbrCenter_one]
    calc
      (1 / 2 + Real.cos (ang * t) * (x.ofLp 0 - 1 / 2) -
            Real.sin (ang * t) * (x.ofLp 1 - 1 / 2) - 1 / 2) ^ 2 +
          (1 / 2 + Real.sin (ang * t) * (x.ofLp 0 - 1 / 2) +
            Real.cos (ang * t) * (x.ofLp 1 - 1 / 2) - 1 / 2) ^ 2
        = (Real.cos (ang * t) ^ 2 + Real.sin (ang * t) ^ 2) *
            ((x.ofLp 0 - 1 / 2) ^ 2 + (x.ofLp 1 - 1 / 2) ^ 2) := by ring
      _ = (x.ofLp 0 - 1 / 2) ^ 2 + (x.ofLp 1 - 1 / 2) ^ 2 := by
            rw [Real.cos_sq_add_sin_sq, one_mul]
  nlinarith [norm_nonneg (sbrFlow ang t x - sbrCenter), norm_nonneg (x - sbrCenter)]

private theorem hasDerivAt_sbrFlow_neg (ang : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ sbrFlow ang (-s) x)
      (-sbrRotCLM (-(ang * t)) (ang • sbrVelocity x)) t := by
  have hθ : HasDerivAt (fun s : ℝ ↦ -(ang * s)) (-ang) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ang * s) (ang * 1) t := (hasDerivAt_id t).const_mul ang
    convert h1.fun_neg using 1; ring
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (-(ang * s)))
      (ang * Real.sin (-(ang * t))) t := by convert hθ.cos using 1; ring
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (-(ang * s)))
      (-ang * Real.cos (-(ang * t))) t := by convert hθ.sin using 1; ring
  have h0 : HasDerivAt (fun s : ℝ ↦ (sbrFlow ang (-s) x).ofLp 0)
      ((-sbrRotCLM (-(ang * t)) (ang • sbrVelocity x)).ofLp 0) t := by
    simp only [sbrFlow_zero, mul_neg]
    convert ((hasDerivAt_const t (1 / 2 : ℝ)).fun_add
      (hcos.mul_const (x.ofLp 0 - 1 / 2))).fun_sub (hsin.mul_const (x.ofLp 1 - 1 / 2)) using 1
    simp [sbrRotCLM, sbrVelocity]; ring
  have h1 : HasDerivAt (fun s : ℝ ↦ (sbrFlow ang (-s) x).ofLp 1)
      ((-sbrRotCLM (-(ang * t)) (ang • sbrVelocity x)).ofLp 1) t := by
    simp only [sbrFlow_one, mul_neg]
    convert ((hasDerivAt_const t (1 / 2 : ℝ)).fun_add
      (hsin.mul_const (x.ofLp 0 - 1 / 2))).fun_add (hcos.mul_const (x.ofLp 1 - 1 / 2)) using 1
    simp [sbrRotCLM, sbrVelocity]; ring
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 fun i ↦ by fin_cases i; exacts [h0, h1])

private theorem hasFDerivAt_sbrFlow_space (ang t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (sbrFlow ang (-t)) (sbrRotCLM (-(ang * t))) x := by
  have heq : sbrFlow ang (-t) = fun y ↦ sbrCenter + sbrRotCLM (-(ang * t)) (y - sbrCenter) := by
    ext y i
    simpa [mul_neg] using congr_arg (fun z ↦ z.ofLp i) (sbrFlow_eq_center_add_rot ang (-t) y)
  rw [heq]
  have hsub : HasFDerivAt (fun y ↦ y - sbrCenter) (ContinuousLinearMap.id ℝ _) x := by
    rw [← sub_zero (ContinuousLinearMap.id ℝ _)]
    exact (hasFDerivAt_id x).fun_sub (hasFDerivAt_const sbrCenter x)
  have hrot : HasFDerivAt (fun y ↦ sbrRotCLM (-(ang * t)) (y - sbrCenter))
      (sbrRotCLM (-(ang * t))) x := by
    have h := (sbrRotCLM (-(ang * t))).hasFDerivAt.comp x hsub
    change HasFDerivAt (fun y ↦ sbrRotCLM (-(ang * t)) (y - sbrCenter)) _ x at h
    simpa using h
  have hadd := (hasFDerivAt_const sbrCenter x).fun_add hrot
  simpa only [zero_add] using hadd

/-- For every $C^1$ initial datum `u₀`, `sbrExactSol ang u₀` is a classical solution of the linear
advection initial value problem $\partial_t u + \nabla \cdot (\mathrm{ang} \cdot \mathbf{v} u) = 0$
on `sbrDomain × (0, T]`. -/
theorem sbrExactSol_isClassicalLinearAdvectionSol (ang T : ℝ)
    {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hu₀ : ContDiff ℝ 1 u₀) :
    IsClassicalLinearAdvectionSol sbrDomain T (fun x ↦ ang • sbrVelocity x) u₀
      (sbrExactSol ang u₀) := by
  have hdiff : Differentiable ℝ u₀ := hu₀.differentiable one_ne_zero
  refine ⟨fun x _ ↦ by simp [sbrExactSol], fun x _ t _ ↦ ?_⟩
  let z := sbrFlow ang (-t) x
  let L := fderiv ℝ u₀ z
  have ht_deriv : HasDerivAt (fun s ↦ sbrExactSol ang u₀ x s)
      (L (-sbrRotCLM (-(ang * t)) (ang • sbrVelocity x))) t :=
    (hdiff z).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sbrFlow_neg ang x t)
  have hx_deriv : HasFDerivAt (fun y ↦ sbrExactSol ang u₀ y t)
      (L.comp (sbrRotCLM (-(ang * t)))) x :=
    (hdiff z).hasFDerivAt.comp x (hasFDerivAt_sbrFlow_space ang t x)
  have hv0 : HasFDerivAt (fun y ↦ (ang • sbrVelocity y).ofLp 0)
      (ang • -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
    simpa [PiLp.smul_apply, smul_eq_mul] using (hasFDerivAt_sbrVelocity_zero x).const_mul ang
  have hv1 : HasFDerivAt (fun y ↦ (ang • sbrVelocity y).ofLp 1)
      (ang • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    simpa [PiLp.smul_apply, smul_eq_mul] using (hasFDerivAt_sbrVelocity_one x).const_mul ang
  have hprod0 := hv0.fun_mul hx_deriv
  have hprod1 := hv1.fun_mul hx_deriv
  refine ⟨ht_deriv.differentiableAt, fun i ↦ by
      fin_cases i; exacts [hprod0.differentiableAt, hprod1.differentiableAt], ?_⟩
  rw [ht_deriv.deriv, Fin.sum_univ_two, hprod0.fderiv, hprod1.fderiv]
  have hdecomp : ang • sbrVelocity x =
      (ang • sbrVelocity x).ofLp 0 • EuclideanSpace.single 0 1 +
      (ang • sbrVelocity x).ofLp 1 • EuclideanSpace.single 1 1 := by ext i; fin_cases i <;> simp
  have hrot_lin : L (-sbrRotCLM (-(ang * t)) (ang • sbrVelocity x)) =
      -((ang • sbrVelocity x).ofLp 0 * L (sbrRotCLM (-(ang * t)) (EuclideanSpace.single 0 1)) +
        (ang • sbrVelocity x).ofLp 1 * L (sbrRotCLM (-(ang * t)) (EuclideanSpace.single 1 1))) := by
    conv_lhs => rw [hdecomp]
    simp only [map_add, map_smul, map_neg, smul_eq_mul]
  rw [hrot_lin]
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    EuclideanSpace.coe_proj, PiLp.single_apply, Fin.isValue, one_ne_zero, zero_ne_one, ite_false]
  ring

/-- Every point outside `sbrDomain` lies at distance at least $1/2$ from `sbrCenter`. -/
theorem half_le_norm_sub_sbrCenter_of_notMem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ sbrDomain) : (1 / 2 : ℝ) ≤ ‖x - sbrCenter‖ := by
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖x - sbrCenter‖ ^ 2 := by
    rw [norm_sq_fin2]; simp only [PiLp.sub_apply]
    simp only [mem_sbrDomain_iff, Set.mem_Ioo, not_and_or, not_lt] at hx
    rcases hx with (h0 | h0) | (h1 | h1)
    · have : 1 / 2 ≤ sbrCenter.ofLp 0 - x.ofLp 0 := by simp [sbrCenter]; linarith
      nlinarith [sq_nonneg (x.ofLp 1 - sbrCenter.ofLp 1)]
    · have : 1 / 2 ≤ x.ofLp 0 - sbrCenter.ofLp 0 := by simp [sbrCenter]; linarith
      nlinarith [sq_nonneg (x.ofLp 1 - sbrCenter.ofLp 1)]
    · have : 1 / 2 ≤ sbrCenter.ofLp 1 - x.ofLp 1 := by simp [sbrCenter]; linarith
      nlinarith [sq_nonneg (x.ofLp 0 - sbrCenter.ofLp 0)]
    · have : 1 / 2 ≤ x.ofLp 1 - sbrCenter.ofLp 1 := by simp [sbrCenter]; linarith
      nlinarith [sq_nonneg (x.ofLp 0 - sbrCenter.ofLp 0)]
  nlinarith [norm_nonneg (x - sbrCenter)]

/-- Every open ball around `sbrCenter` of radius $R \le 1/2$ is contained in `sbrDomain`. -/
theorem ball_sbrCenter_subset_sbrDomain {R : ℝ} (hR : R ≤ 1 / 2) :
    Metric.ball sbrCenter R ⊆ sbrDomain := by
  intro x hx; by_contra hnot
  have hle := half_le_norm_sub_sbrCenter_of_notMem hnot
  rw [Metric.mem_ball, dist_eq_norm] at hx; linarith

/-- Whenever `u₀` vanishes outside `Metric.ball sbrCenter R` for `R ≤ 1 / 2`,
`sbrExactSol ang u₀` vanishes identically on `frontier sbrDomain` at every time `t`. -/
theorem sbrExactSol_eq_zero_on_frontier {ang R : ℝ} (hR : R ≤ 1 / 2)
    {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hu₀ : ∀ y ∉ Metric.ball sbrCenter R, u₀ y = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier sbrDomain) (t : ℝ) :
    sbrExactSol ang u₀ x t = 0 := by
  have hx_not : x ∉ sbrDomain := by rw [← isOpen_sbrDomain.interior_eq]; exact hx.2
  apply hu₀
  rw [Metric.mem_ball, dist_eq_norm, norm_sbrFlow_sub_center, not_lt]
  exact hR.trans (half_le_norm_sub_sbrCenter_of_notMem hx_not)

/-- Off-center reference point $(7/10, 1/2) \in (0, 1)^2$ at radius $1/5$ from `sbrCenter`. -/
noncomputable def sbrBumpCenter : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 10, 1 / 2]

/-- Smooth compactly supported initial profile on $\mathbb{R}^2$ supported inside the disk of
radius $1/10$ around $(7/10, 1/2) \in (0, 1)^2$. -/
noncomputable def sbrCounterexampleInit (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.smoothTransition (1 - 100 * ‖x - sbrBumpCenter‖ ^ 2)

/-- `sbrCounterexampleInit` is $C^\infty$ (`ContDiff ℝ (⊤ : ℕ∞)`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_sbrCounterexampleInit : ContDiff ℝ (⊤ : ℕ∞) sbrCounterexampleInit := by
  have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦
      1 - 100 * ((x.ofLp 0 - sbrBumpCenter.ofLp 0) ^ 2 +
        (x.ofLp 1 - sbrBumpCenter.ofLp 1) ^ 2)) := by
    have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    fun_prop
  have heq : sbrCounterexampleInit = fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.smoothTransition (1 - 100 * ((x.ofLp 0 - sbrBumpCenter.ofLp 0) ^ 2 +
        (x.ofLp 1 - sbrBumpCenter.ofLp 1) ^ 2)) := by
    ext x; simp [sbrCounterexampleInit, norm_sq_fin2]
  rw [heq]
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp hpoly

/-- `sbrCounterexampleInit` vanishes outside `Metric.ball sbrCenter (2 / 5)`. -/
theorem sbrCounterexampleInit_eq_zero_of_notMem_ball {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ Metric.ball sbrCenter (2 / 5)) : sbrCounterexampleInit x = 0 := by
  rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
  have hbc : ‖sbrBumpCenter - sbrCenter‖ = 1 / 5 := by
    have hsq : ‖sbrBumpCenter - sbrCenter‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by
      rw [norm_sq_fin2]; simp [sbrBumpCenter, sbrCenter]; norm_num
    nlinarith [norm_nonneg (sbrBumpCenter - sbrCenter)]
  have htri : ‖x - sbrCenter‖ ≤ ‖x - sbrBumpCenter‖ + ‖sbrBumpCenter - sbrCenter‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (x - sbrBumpCenter) (sbrBumpCenter - sbrCenter)
  have hdist : (1 / 5 : ℝ) ≤ ‖x - sbrBumpCenter‖ := by linarith
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- Disproof of unit-time periodicity under the unscaled solid body rotation velocity field:
`sbrCounterexampleInit` is $C^\infty$, vanishes outside `Metric.ball sbrCenter (2 / 5)` (so its
exact solution vanishes on `frontier sbrDomain` for all time), solves the unscaled linear
advection IVP on `sbrDomain × (0, 1]`, and fails to coincide with `sbrCounterexampleInit` at
$t = 1$. -/
theorem sbr_unscaled_not_periodic_at_one :
    ContDiff ℝ (⊤ : ℕ∞) sbrCounterexampleInit ∧
    (∀ x ∉ Metric.ball sbrCenter (2 / 5), sbrCounterexampleInit x = 0) ∧
    (∀ x ∈ frontier sbrDomain, ∀ t : ℝ, sbrExactSol 1 sbrCounterexampleInit x t = 0) ∧
    IsClassicalLinearAdvectionSol sbrDomain 1 sbrVelocity sbrCounterexampleInit
      (sbrExactSol 1 sbrCounterexampleInit) ∧
    ∃ x ∈ sbrDomain, sbrExactSol 1 sbrCounterexampleInit x 1 ≠ sbrCounterexampleInit x := by
  have hpde : IsClassicalLinearAdvectionSol sbrDomain 1 sbrVelocity sbrCounterexampleInit
      (sbrExactSol 1 sbrCounterexampleInit) := by
    have hc1 : ContDiff ℝ 1 sbrCounterexampleInit :=
      contDiff_sbrCounterexampleInit.of_le (by norm_cast)
    simpa using sbrExactSol_isClassicalLinearAdvectionSol 1 1 hc1
  refine ⟨contDiff_sbrCounterexampleInit,
    fun x hx ↦ sbrCounterexampleInit_eq_zero_of_notMem_ball hx,
    fun x hx t ↦ sbrExactSol_eq_zero_on_frontier (by norm_num : (2 / 5 : ℝ) ≤ 1 / 2)
      (fun y hy ↦ sbrCounterexampleInit_eq_zero_of_notMem_ball hy) hx t, hpde, ?_⟩
  refine ⟨sbrBumpCenter, by simp [sbrDomain, sbrBumpCenter]; norm_num, ?_⟩
  have hinit : sbrCounterexampleInit sbrBumpCenter = 1 := by simp [sbrCounterexampleInit]
  have hcos1 : Real.cos 1 < 3 / 4 := by
    have hlt : Real.cos 1 < Real.cos (Real.pi / 4) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_gt_three]⟩
        ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (by linarith [Real.pi_lt_four])
    rw [Real.cos_pi_div_four] at hlt
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hdist_sq : (1 / 50 : ℝ) < ‖sbrFlow 1 (-1) sbrBumpCenter - sbrBumpCenter‖ ^ 2 := by
    rw [norm_sq_fin2]
    simp only [PiLp.sub_apply, sbrFlow_zero, sbrFlow_one, one_mul, Real.cos_neg, Real.sin_neg,
      sbrBumpCenter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have halg :
        (1 / 2 + Real.cos 1 * (7 / 10 - 1 / 2) - -Real.sin 1 * (1 / 2 - 1 / 2) - 7 / 10) ^ 2 +
          (1 / 2 + -Real.sin 1 * (7 / 10 - 1 / 2) + Real.cos 1 * (1 / 2 - 1 / 2) - 1 / 2) ^ 2 =
          (1 / 25 : ℝ) * (Real.cos 1 ^ 2 + Real.sin 1 ^ 2 + 1 - 2 * Real.cos 1) := by ring
    rw [halg, Real.cos_sq_add_sin_sq]; linarith
  have hsol0 : sbrExactSol 1 sbrCounterexampleInit sbrBumpCenter 1 = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [hsol0, hinit]; exact zero_ne_one

private theorem cos_two_pi_mul_nat (n : ℕ) : Real.cos (2 * Real.pi * (n : ℝ)) = 1 := by
  simpa [mul_comm] using Real.cos_nat_mul_two_pi n

private theorem sin_two_pi_mul_nat (n : ℕ) : Real.sin (2 * Real.pi * (n : ℝ)) = 0 := by
  have h := Real.sin_nat_mul_pi (2 * n)
  push_cast at h
  simpa [mul_assoc, mul_comm, mul_left_comm] using h

/-- Sharp repaired periodicity for the unscaled velocity field `sbrVelocity`: the exact solution
returns to `u₀` at every integer multiple of $2\pi$. -/
theorem sbrExactSol_unscaled_periodic_two_pi_nat (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    sbrExactSol 1 u₀ x (2 * Real.pi * (n : ℝ)) = u₀ x := by
  have hflow : sbrFlow 1 (-(2 * Real.pi * (n : ℝ))) x = x := by
    ext i; fin_cases i <;> simp [sbrFlow, cos_two_pi_mul_nat n, sin_two_pi_mul_nat n]
  rw [sbrExactSol_apply, hflow]

/-- Sharp repaired periodicity for the $2\pi$-scaled velocity field `sbrVelocityTwoPi`: the exact
solution returns to `u₀` after every integer time $n \in \mathbb{N}$ (and in particular at
$t = 1$). -/
theorem sbrExactSol_twoPi_periodic_nat (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    sbrExactSol (2 * Real.pi) u₀ x (n : ℝ) = u₀ x := by
  have hflow : sbrFlow (2 * Real.pi) (-(n : ℝ)) x = x := by
    ext i; fin_cases i <;> simp [sbrFlow, cos_two_pi_mul_nat n, sin_two_pi_mul_nat n]
  rw [sbrExactSol_apply, hflow]

/-- Specialization of `sbrExactSol_twoPi_periodic_nat` at $t = 1$. -/
theorem sbrExactSol_twoPi_periodic_one (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sbrExactSol (2 * Real.pi) u₀ x 1 = u₀ x := by
  simpa using sbrExactSol_twoPi_periodic_nat u₀ 1 x

/-! ### 3. One-Dimensional Inviscid Burgers Equation and Shock Formation -/

/-- Quadratic scalar flux $f(u) = u^2 / 2$ of the one-dimensional inviscid Burgers equation. -/
noncomputable def burgersFlux (u : ℝ) : ℝ := u ^ 2 / 2
/-- Definitional unfolding of `burgersFlux`. -/
@[simp, grind =] theorem burgersFlux_apply (u : ℝ) : burgersFlux u = u ^ 2 / 2 := rfl

/-- Derivative of `burgersFlux`. -/
theorem hasDerivAt_burgersFlux (u : ℝ) : HasDerivAt burgersFlux u u := by
  unfold burgersFlux; convert (hasDerivAt_pow 2 u).div_const (2 : ℝ) using 1; ring

/-- Smooth $1$-periodic initial profile $u_0(x) = \sin(2\pi x)$ for the 1D Burgers benchmark. -/
noncomputable def burgersInit (x : ℝ) : ℝ := Real.sin (2 * Real.pi * x)
/-- Definitional unfolding of `burgersInit`. -/
@[simp, grind =] theorem burgersInit_apply (x : ℝ) : burgersInit x = Real.sin (2 * Real.pi * x) :=
  rfl

/-- Spatial $1$-periodicity of `burgersInit`. -/
theorem burgersInit_add_one (x : ℝ) : burgersInit (x + 1) = burgersInit x := by
  simp [burgersInit, mul_add, Real.sin_add_two_pi]

/-- Exact derivative of `burgersInit`. -/
theorem hasDerivAt_burgersInit (x : ℝ) :
    HasDerivAt burgersInit (2 * Real.pi * Real.cos (2 * Real.pi * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi * 1) x :=
    (hasDerivAt_id x).const_mul (2 * Real.pi)
  have h := hlin.sin; change HasDerivAt burgersInit _ x at h; convert h using 1; ring

/-- Critical shock formation time $t_c = 1 / (2\pi)$ for `burgersInit`. -/
noncomputable def burgersCritTime : ℝ := 1 / (2 * Real.pi)
/-- Strict positivity of `burgersCritTime`. -/
theorem burgersCritTime_pos : 0 < burgersCritTime := by unfold burgersCritTime; positivity

/-- Ordering of the pre-shock grid-convergence time $t = 1/10$, critical shock time
$t_c = 1/(2\pi)$, and post-shock benchmark time $t = 1/5$. -/
theorem burgers_benchmark_times :
    (1 / 10 : ℝ) < burgersCritTime ∧ burgersCritTime < (1 / 5 : ℝ) := by
  unfold burgersCritTime
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  exact ⟨(div_lt_div_iff₀ (by norm_num) hpi_pos).mpr (by linarith [Real.pi_lt_four]),
    (div_lt_div_iff₀ hpi_pos (by norm_num)).mpr (by linarith [Real.pi_gt_three])⟩

/-- Forward characteristic map $\Phi_t(\xi) = \xi + t \sin(2\pi\xi)$ of the 1D Burgers equation. -/
noncomputable def burgersCharMap (t ξ : ℝ) : ℝ := ξ + t * burgersInit ξ
/-- Definitional unfolding of `burgersCharMap`. -/
@[simp, grind =]
theorem burgersCharMap_apply (t ξ : ℝ) : burgersCharMap t ξ = ξ + t * burgersInit ξ := rfl

/-- Exact spatial derivative of `burgersCharMap t` at `ξ`. -/
theorem hasDerivAt_burgersCharMap (t ξ : ℝ) :
    HasDerivAt (burgersCharMap t) (1 + 2 * Real.pi * t * Real.cos (2 * Real.pi * ξ)) ξ := by
  have h := (hasDerivAt_id ξ).fun_add ((hasDerivAt_burgersInit ξ).const_mul t)
  change HasDerivAt (burgersCharMap t) _ ξ at h; convert h using 1; ring

/-- Formula for `deriv (burgersCharMap t) ξ`. -/
@[simp]
theorem deriv_burgersCharMap (t ξ : ℝ) :
    deriv (burgersCharMap t) ξ = 1 + 2 * Real.pi * t * Real.cos (2 * Real.pi * ξ) :=
  (hasDerivAt_burgersCharMap t ξ).deriv

/-- Uniform lower bound $1 - 2\pi |t| \le \Phi_t'(\xi)$ on $\mathbb{R}$. -/
theorem burgersCharMap_deriv_lower_abs {t : ℝ} (ξ : ℝ) :
    1 - 2 * Real.pi * |t| ≤ deriv (burgersCharMap t) ξ := by
  rw [deriv_burgersCharMap]
  have hbound : |2 * Real.pi * t * Real.cos (2 * Real.pi * ξ)| ≤ 2 * Real.pi * |t| := by
    rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (mul_one _)
  linarith [neg_abs_le (2 * Real.pi * t * Real.cos (2 * Real.pi * ξ))]

/-- Uniform lower bound $1 - 2\pi t \le \Phi_t'(\xi)$ for $t \ge 0$. -/
theorem one_sub_two_pi_mul_le_deriv_burgersCharMap {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    1 - 2 * Real.pi * t ≤ deriv (burgersCharMap t) ξ := by
  simpa [abs_of_nonneg ht] using burgersCharMap_deriv_lower_abs (t := t) ξ

/-- Strict positivity of `deriv (burgersCharMap t)` whenever $|t| < t_c$. -/
theorem burgersCharMap_deriv_pos_of_abs_lt {t : ℝ} (ht : |t| < burgersCritTime) (ξ : ℝ) :
    0 < deriv (burgersCharMap t) ξ := by
  have hlt : 2 * Real.pi * |t| < 1 := by
    unfold burgersCritTime at ht; rw [lt_div_iff₀ Real.two_pi_pos] at ht; linarith
  linarith [burgersCharMap_deriv_lower_abs (t := t) ξ]

/-- Strict positivity of `deriv (burgersCharMap t)` everywhere on $\mathbb{R}$ for
$t \in [0, t_c)$. -/
theorem burgersCharMap_deriv_pos {t : ℝ} (ht : t ∈ Set.Ico 0 burgersCritTime) (ξ : ℝ) :
    0 < deriv (burgersCharMap t) ξ :=
  burgersCharMap_deriv_pos_of_abs_lt (by rw [abs_of_nonneg ht.1]; exact ht.2) ξ

/-- Strict monotonicity of `burgersCharMap t` whenever $|t| < t_c$. -/
theorem burgersCharMap_strictMono_of_abs_lt {t : ℝ} (ht : |t| < burgersCritTime) :
    StrictMono (burgersCharMap t) :=
  strictMono_of_deriv_pos (burgersCharMap_deriv_pos_of_abs_lt ht)

/-- `burgersCharMap t` is strictly increasing on $\mathbb{R}$ for all $t \in [0, t_c)$. -/
theorem burgersCharMap_strictMono {t : ℝ} (ht : t ∈ Set.Ico 0 burgersCritTime) :
    StrictMono (burgersCharMap t) :=
  burgersCharMap_strictMono_of_abs_lt (by rw [abs_of_nonneg ht.1]; exact ht.2)

/-- `burgersCharMap t` is surjective on $\mathbb{R}$ for every $t \in \mathbb{R}$. -/
theorem burgersCharMap_surjective (t : ℝ) : Function.Surjective (burgersCharMap t) := by
  intro y
  have hcont : Continuous (burgersCharMap t) := by unfold burgersCharMap burgersInit; fun_prop
  have hbdd : ∀ ξ : ℝ, |t * burgersInit ξ| ≤ |t| := fun ξ ↦ by
    rw [abs_mul, burgersInit]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg t)).trans_eq (mul_one _)
  have hlo : burgersCharMap t (y - |t|) ≤ y := by
    have := (abs_le.mp (hbdd (y - |t|))).2; simp only [burgersCharMap]; linarith
  have hhi : y ≤ burgersCharMap t (y + |t|) := by
    have := (abs_le.mp (hbdd (y + |t|))).1; simp only [burgersCharMap]; linarith
  obtain ⟨ξ, _, hξ⟩ := intermediate_value_Icc (by linarith [abs_nonneg t]) hcont.continuousOn
    ⟨hlo, hhi⟩
  exact ⟨ξ, hξ⟩

/-- `burgersCharMap t` is bijective on $\mathbb{R}$ for all $t \in [0, t_c)$. -/
theorem burgersCharMap_bijective {t : ℝ} (ht : t ∈ Set.Ico 0 burgersCritTime) :
    Function.Bijective (burgersCharMap t) :=
  ⟨(burgersCharMap_strictMono ht).injective, burgersCharMap_surjective t⟩

/-- `burgersCharMap t` maps `(0, 1)` bijectively onto `(0, 1)` for all $t \in [0, t_c)$. -/
theorem burgersCharMap_bijOn_Ioo {t : ℝ} (ht : t ∈ Set.Ico 0 burgersCritTime) :
    Set.BijOn (burgersCharMap t) (Set.Ioo 0 1) (Set.Ioo 0 1) := by
  have h0 : burgersCharMap t 0 = 0 := by simp [burgersCharMap, burgersInit]
  have h1 : burgersCharMap t 1 = 1 := by simp [burgersCharMap, burgersInit]
  have hmono := burgersCharMap_strictMono ht
  refine ⟨fun ξ hξ ↦ ⟨h0 ▸ hmono hξ.1, h1 ▸ hmono hξ.2⟩, hmono.injective.injOn, fun y hy ↦ ?_⟩
  obtain ⟨ξ, rfl⟩ := burgersCharMap_surjective t y
  exact ⟨ξ, ⟨hmono.lt_iff_lt.mp (h0.symm ▸ hy.1), hmono.lt_iff_lt.mp (h1.symm ▸ hy.2)⟩, rfl⟩

/-- Order isomorphism induced by `burgersCharMap t` on $\mathbb{R}$ for $|t| < t_c$. -/
noncomputable def burgersCharIso {t : ℝ} (ht : |t| < burgersCritTime) : ℝ ≃o ℝ :=
  (burgersCharMap_strictMono_of_abs_lt ht).orderIsoOfSurjective (burgersCharMap t)
    (burgersCharMap_surjective t)

/-- Characteristic foot-point map $\xi(x, t) = \Phi_t^{-1}(x)$ for $|t| < t_c$ (with identity
fallback outside the pre-shock regime). -/
noncomputable def burgersCharInv (t x : ℝ) : ℝ :=
  if ht : |t| < burgersCritTime then (burgersCharIso ht).symm x else x

/-- Exact pre-shock classical solution $u(x, t) = u_0(\Phi_t^{-1}(x))$ of the 1D inviscid Burgers
equation. -/
noncomputable def burgersPreShockSol (x t : ℝ) : ℝ := burgersInit (burgersCharInv t x)

private theorem burgersCharMap_burgersCharInv {t : ℝ} (ht : |t| < burgersCritTime) (x : ℝ) :
    burgersCharMap t (burgersCharInv t x) = x := by
  unfold burgersCharInv; split_ifs; exact (burgersCharIso ht).apply_symm_apply x

/-- For $t \in [0, t_c)$, `burgersPreShockSol x t` agrees with inverting `burgersCharMap t` via
`Function.surjInv`. -/
theorem burgersPreShockSol_eq_surjInv {t : ℝ} (ht : t ∈ Set.Ico 0 burgersCritTime) (x : ℝ) :
    burgersPreShockSol x t = burgersInit (Function.surjInv (burgersCharMap_surjective t) x) := by
  have habs : |t| < burgersCritTime := by rw [abs_of_nonneg ht.1]; exact ht.2
  unfold burgersPreShockSol; congr 1
  apply (burgersCharMap_strictMono ht).injective
  rw [burgersCharMap_burgersCharInv habs x, Function.surjInv_eq (burgersCharMap_surjective t) x]

/-- Spatial $1$-periodicity of `burgersPreShockSol`. -/
@[simp]
theorem burgersPreShockSol_add_one (x t : ℝ) :
    burgersPreShockSol (x + 1) t = burgersPreShockSol x t := by
  unfold burgersPreShockSol
  by_cases ht : |t| < burgersCritTime
  · have hshift : burgersCharInv t (x + 1) = burgersCharInv t x + 1 := by
      apply (burgersCharMap_strictMono_of_abs_lt ht).injective
      rw [burgersCharMap_burgersCharInv ht (x + 1)]; symm
      calc
        burgersCharMap t (burgersCharInv t x + 1)
          = burgersCharMap t (burgersCharInv t x) + 1 := by
              rw [burgersCharMap_apply, burgersInit_add_one, burgersCharMap_apply]; ring
        _ = x + 1 := by rw [burgersCharMap_burgersCharInv ht x]
    rw [hshift, burgersInit_add_one]
  · have h1 : burgersCharInv t (x + 1) = x + 1 := by unfold burgersCharInv; split_ifs; rfl
    have h2 : burgersCharInv t x = x := by unfold burgersCharInv; split_ifs; rfl
    rw [h1, h2, burgersInit_add_one]

/-- Initial condition recovery `burgersPreShockSol x 0 = burgersInit x`. -/
@[simp]
theorem burgersPreShockSol_zero (x : ℝ) : burgersPreShockSol x 0 = burgersInit x := by
  have h0 : |(0 : ℝ)| < burgersCritTime := by simpa using burgersCritTime_pos
  have hinv : burgersCharInv 0 x = x := by
    simpa [burgersCharMap] using burgersCharMap_burgersCharInv h0 x
  simp [burgersPreShockSol, hinv]

private theorem hasDerivAt_burgersCharInv_space {t : ℝ} (ht : |t| < burgersCritTime) (x : ℝ) :
    HasDerivAt (burgersCharInv t)
      (1 + 2 * Real.pi * t * Real.cos (2 * Real.pi * burgersCharInv t x))⁻¹ x := by
  have hcont : ContinuousAt (burgersCharInv t) x := by
    have heq : burgersCharInv t = (burgersCharIso ht).toHomeomorph.symm := by
      ext y; unfold burgersCharInv; split_ifs; rfl
    rw [heq]; exact (burgersCharIso ht).toHomeomorph.symm.continuous.continuousAt
  have hf := hasDerivAt_burgersCharMap t (burgersCharInv t x)
  have hf_ne : 1 + 2 * Real.pi * t * Real.cos (2 * Real.pi * burgersCharInv t x) ≠ 0 := by
    have := burgersCharMap_deriv_pos_of_abs_lt ht (burgersCharInv t x)
    rw [deriv_burgersCharMap] at this; exact this.ne'
  exact HasDerivAt.of_local_left_inverse hcont hf hf_ne
    (Filter.Eventually.of_forall fun y ↦ burgersCharMap_burgersCharInv ht y)

private theorem hasDerivAt_burgersCharInv_time {t : ℝ} (ht : |t| < burgersCritTime) (x : ℝ) :
    HasDerivAt (fun s ↦ burgersCharInv s x)
      (-burgersInit (burgersCharInv t x) /
        (1 + 2 * Real.pi * t * Real.cos (2 * Real.pi * burgersCharInv t x))) t := by
  let ξ₀ := burgersCharInv t x
  let r := (|t| + burgersCritTime) / 2
  have htr : |t| < r := by dsimp [r]; linarith
  have hrc : r < burgersCritTime := by dsimp [r]; linarith
  have h1r : 0 < 1 - 2 * Real.pi * r := by
    unfold burgersCritTime at hrc; rw [lt_div_iff₀ Real.two_pi_pos] at hrc; linarith
  have hnhds_r : ∀ᶠ s in 𝓝 t, |s| < r :=
    (continuous_abs.tendsto t).eventually (gt_mem_nhds htr)
  have hlip : ∀ s, |s| < r →
      (1 - 2 * Real.pi * r) * |burgersCharInv s x - ξ₀| ≤ |s - t| * |burgersInit ξ₀| := by
    intro s hs
    have hsc : |s| < burgersCritTime := hs.trans hrc
    have hdiff : Differentiable ℝ (burgersCharMap s) :=
      fun η ↦ (hasDerivAt_burgersCharMap s η).differentiableAt
    have hlow : ∀ η : ℝ, 1 - 2 * Real.pi * r ≤ deriv (burgersCharMap s) η := fun η ↦ by
      have := burgersCharMap_deriv_lower_abs (t := s) η; nlinarith [Real.two_pi_pos]
    have habs_mvt : (1 - 2 * Real.pi * r) * |burgersCharInv s x - ξ₀| ≤
        |burgersCharMap s (burgersCharInv s x) - burgersCharMap s ξ₀| := by
      rcases le_total ξ₀ (burgersCharInv s x) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact (mul_sub_le_image_sub_of_le_deriv hdiff hlow hle).trans (le_abs_self _)
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
        exact (mul_sub_le_image_sub_of_le_deriv hdiff hlow hle).trans (le_abs_self _)
    have hid : burgersCharMap s (burgersCharInv s x) - burgersCharMap s ξ₀ =
        -(s - t) * burgersInit ξ₀ := by
      rw [burgersCharMap_burgersCharInv hsc x, ← burgersCharMap_burgersCharInv ht x,
        burgersCharMap_apply, burgersCharMap_apply]; ring
    rw [hid, abs_mul, abs_neg] at habs_mvt; exact habs_mvt
  have hcont_t : ContinuousAt (fun s ↦ burgersCharInv s x) t := by
    rw [Metric.continuousAt_iff]; intro ε hε
    let δ := min (r - |t|) (ε * (1 - 2 * Real.pi * r) / (|burgersInit ξ₀| + 1))
    refine ⟨δ, lt_min (sub_pos.mpr htr) (by positivity), fun {s} hs ↦ ?_⟩
    rw [Real.dist_eq] at hs ⊢
    have hs1 : |s - t| < r - |t| := hs.trans_le (min_le_left _ _)
    have hbound := hlip s (by linarith [abs_sub_abs_le_abs_sub s t])
    have hs2 : |s - t| < ε * (1 - 2 * Real.pi * r) / (|burgersInit ξ₀| + 1) :=
      hs.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at hs2
    have hprod : |s - t| * |burgersInit ξ₀| < ε * (1 - 2 * Real.pi * r) := by
      nlinarith [abs_nonneg (s - t)]
    change |burgersCharInv s x - ξ₀| < ε; nlinarith
  have hd_cont : ContinuousAt (dslope burgersInit ξ₀) ξ₀ :=
    continuousAt_dslope_same.mpr (hasDerivAt_burgersInit ξ₀).differentiableAt
  have hd_same : dslope burgersInit ξ₀ ξ₀ = 2 * Real.pi * Real.cos (2 * Real.pi * ξ₀) := by
    rw [dslope_same, (hasDerivAt_burgersInit ξ₀).deriv]
  have hdenom_lim : ContinuousAt (fun s ↦ 1 + s * dslope burgersInit ξ₀ (burgersCharInv s x)) t :=
    continuousAt_const.add (continuousAt_id.mul (hd_cont.comp hcont_t))
  have hdenom_pos : 0 < 1 + t * dslope burgersInit ξ₀ ξ₀ := by
    rw [hd_same]
    have := burgersCharMap_deriv_pos_of_abs_lt ht ξ₀
    rw [deriv_burgersCharMap] at this; linarith
  have hdenom_ne : ∀ᶠ s in 𝓝 t, 1 + s * dslope burgersInit ξ₀ (burgersCharInv s x) ≠ 0 :=
    (hdenom_lim.eventually (Ioi_mem_nhds hdenom_pos)).mono fun _ (hs : 0 < _) ↦ hs.ne'
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_eq : slope (fun s ↦ burgersCharInv s x) t =ᶠ[𝓝[≠] t]
      fun s ↦ -burgersInit ξ₀ / (1 + s * dslope burgersInit ξ₀ (burgersCharInv s x)) := by
    filter_upwards [nhdsWithin_le_nhds (hnhds_r.and hdenom_ne), self_mem_nhdsWithin] with
      s ⟨hsr, hs_ne⟩ hst
    have hsc : |s| < burgersCritTime := hsr.trans hrc
    have hd : (burgersCharInv s x - ξ₀) * dslope burgersInit ξ₀ (burgersCharInv s x) =
        burgersInit (burgersCharInv s x) - burgersInit ξ₀ := by
      simpa [smul_eq_mul] using sub_smul_dslope burgersInit ξ₀ (burgersCharInv s x)
    have hchar : burgersCharMap s (burgersCharInv s x) = burgersCharMap t ξ₀ := by
      rw [burgersCharMap_burgersCharInv hsc x, burgersCharMap_burgersCharInv ht x]
    rw [burgersCharMap_apply, burgersCharMap_apply] at hchar
    have hrel : (burgersCharInv s x - ξ₀) *
        (1 + s * dslope burgersInit ξ₀ (burgersCharInv s x)) = -(s - t) * burgersInit ξ₀ := by
      calc
        (burgersCharInv s x - ξ₀) * (1 + s * dslope burgersInit ξ₀ (burgersCharInv s x))
          = (burgersCharInv s x - ξ₀) +
              s * ((burgersCharInv s x - ξ₀) * dslope burgersInit ξ₀ (burgersCharInv s x)) := by
                ring
        _ = (burgersCharInv s x - ξ₀) +
              s * (burgersInit (burgersCharInv s x) - burgersInit ξ₀) := by rw [hd]
        _ = -(s - t) * burgersInit ξ₀ := by linarith
    rw [slope_def_field]
    exact (div_eq_div_iff (sub_ne_zero.mpr hst) hs_ne).mpr (by linarith)
  refine Tendsto.congr' hslope_eq.symm ?_
  have hlim : ContinuousAt
      (fun s ↦ -burgersInit ξ₀ / (1 + s * dslope burgersInit ξ₀ (burgersCharInv s x))) t :=
    continuousAt_const.div hdenom_lim hdenom_pos.ne'
  have hval : -burgersInit ξ₀ / (1 + t * dslope burgersInit ξ₀ ξ₀) =
      -burgersInit (burgersCharInv t x) /
        (1 + 2 * Real.pi * t * Real.cos (2 * Real.pi * burgersCharInv t x)) := by
    rw [hd_same]; dsimp [ξ₀]; ring
  rw [← hval]
  exact hlim.tendsto.mono_left nhdsWithin_le_nhds

/-- Temporal `HasDerivAt` of `burgersPreShockSol` at any $t \in (0, t_c)$. -/
theorem hasDerivAt_burgersPreShockSol_time (x : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 burgersCritTime) :
    HasDerivAt (fun s ↦ burgersPreShockSol x s)
      (-(2 * Real.pi * Real.cos (2 * Real.pi * burgersCharInv t x) *
          burgersInit (burgersCharInv t x)) /
        (1 + 2 * Real.pi * t * Real.cos (2 * Real.pi * burgersCharInv t x))) t := by
  have habs : |t| < burgersCritTime := by rw [abs_of_pos ht.1]; exact ht.2
  have h := (hasDerivAt_burgersInit (burgersCharInv t x)).comp t
    (hasDerivAt_burgersCharInv_time habs x)
  change HasDerivAt (fun s ↦ burgersPreShockSol x s) _ t at h
  convert h using 1; ring

/-- Spatial `HasDerivAt` of `y ↦ burgersFlux (burgersPreShockSol y t)` at any $x \in \mathbb{R}$
and $t \in (0, t_c)$. -/
theorem hasDerivAt_burgersFlux_preShockSol (x : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 burgersCritTime) :
    HasDerivAt (fun y ↦ burgersFlux (burgersPreShockSol y t))
      (2 * Real.pi * Real.cos (2 * Real.pi * burgersCharInv t x) *
          burgersInit (burgersCharInv t x) /
        (1 + 2 * Real.pi * t * Real.cos (2 * Real.pi * burgersCharInv t x))) x := by
  have habs : |t| < burgersCritTime := by rw [abs_of_pos ht.1]; exact ht.2
  have hu : HasDerivAt (fun y ↦ burgersPreShockSol y t)
      (2 * Real.pi * Real.cos (2 * Real.pi * burgersCharInv t x) *
        (1 + 2 * Real.pi * t * Real.cos (2 * Real.pi * burgersCharInv t x))⁻¹) x :=
    (hasDerivAt_burgersInit (burgersCharInv t x)).comp x (hasDerivAt_burgersCharInv_space habs x)
  have h := (hasDerivAt_burgersFlux (burgersPreShockSol x t)).comp x hu
  change HasDerivAt (fun y ↦ burgersFlux (burgersPreShockSol y t)) _ x at h
  convert h using 1; simp only [burgersPreShockSol]; ring

/-- For every $x \in \mathbb{R}$ and $t \in (0, t_c)$, `burgersPreShockSol` satisfies the classical
1D inviscid Burgers conservation law $\partial_t u + \partial_x (u^2 / 2) = 0$. -/
theorem burgersPreShockSol_pde (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo 0 burgersCritTime) :
    deriv (fun s ↦ burgersPreShockSol x s) t +
      deriv (fun y ↦ burgersFlux (burgersPreShockSol y t)) x = 0 := by
  rw [(hasDerivAt_burgersPreShockSol_time x ht).deriv,
    (hasDerivAt_burgersFlux_preShockSol x ht).deriv]; ring

/-- `burgersPreShockSol` lifted to `EuclideanSpace ℝ (Fin 1)` satisfies
`IsClassicalScalarConservationSol` on $(0, 1) \times (0, T]$ for every $T < t_c$ (non-vacuously
for $T > 0$, e.g. $T = 1/10$ in `burgers_benchmark_times`). -/
theorem burgersPreShockSol_isClassicalScalarConservationSol {T : ℝ} (hT : T < burgersCritTime) :
    IsClassicalScalarConservationSol
      {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1} T
      (fun u ↦ WithLp.toLp 2 ![burgersFlux u])
      (fun x ↦ burgersInit (x.ofLp 0))
      (fun x t ↦ burgersPreShockSol (x.ofLp 0) t) := by
  refine ⟨fun x _ ↦ burgersPreShockSol_zero (x.ofLp 0), fun x _ t ht ↦ ?_⟩
  have ht_Ioo : t ∈ Set.Ioo 0 burgersCritTime := ⟨ht.1, ht.2.trans_lt hT⟩
  have ht_d := hasDerivAt_burgersPreShockSol_time (x.ofLp 0) ht_Ioo
  have hx_1d := hasDerivAt_burgersFlux_preShockSol (x.ofLp 0) ht_Ioo
  have hx_fd := hx_1d.hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  change HasFDerivAt
    (fun y : EuclideanSpace ℝ (Fin 1) ↦ burgersFlux (burgersPreShockSol (y.ofLp 0) t)) _ x at hx_fd
  refine ⟨ht_d.differentiableAt, fun i ↦ by rw [Fin.eq_zero i]; exact hx_fd.differentiableAt, ?_⟩
  rw [Fin.sum_univ_one]
  change deriv (fun s ↦ burgersPreShockSol (x.ofLp 0) s) t +
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ burgersFlux (burgersPreShockSol (y.ofLp 0) t)) x
      (EuclideanSpace.single 0 1) = 0
  rw [ht_d.deriv, hx_fd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj, PiLp.single_apply, ite_true,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  ring

/-- Exact shock formation at $t_c = 1 / (2\pi)$ and $\xi = 1 / 2$: the spatial derivative of the
characteristic map hits zero. -/
theorem burgersCharMap_deriv_critTime :
    deriv (burgersCharMap burgersCritTime) (1 / 2) = 0 := by
  rw [deriv_burgersCharMap, burgersCritTime]
  have harg : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  rw [harg, Real.cos_pi]; field_simp [Real.pi_ne_zero]; ring

/-- Beyond the critical time $t_c = 1/(2\pi)$, characteristics cross inside $(0, 1)$:
`burgersCharMap t` is not injective on `Set.Ioo 0 1`. -/
theorem not_injOn_burgersCharMap_Ioo_of_gt {t : ℝ} (ht : burgersCritTime < t) :
    ¬ Set.InjOn (burgersCharMap t) (Set.Ioo 0 1) := by
  intro hinj
  have hderiv : HasDerivAt (burgersCharMap t) (1 - 2 * Real.pi * t) (1 / 2) := by
    convert hasDerivAt_burgersCharMap t (1 / 2) using 1
    have harg : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [harg, Real.cos_pi]; ring
  have hneg : 1 - 2 * Real.pi * t < 0 := by
    unfold burgersCritTime at ht; rw [div_lt_iff₀ Real.two_pi_pos] at ht; linarith
  have hlim :
      Tendsto (slope (burgersCharMap t) (1 / 2)) (𝓝[>] (1 / 2)) (𝓝 (1 - 2 * Real.pi * t)) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono _ fun y (hy : (1 / 2 : ℝ) < y) ↦ hy.ne')
  have hev : ∀ᶠ ξ in 𝓝[>] (1 / 2 : ℝ),
      ξ ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ slope (burgersCharMap t) (1 / 2) ξ < 0 :=
    Filter.inter_mem (Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1))
      (hlim.eventually (gt_mem_nhds hneg))
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_slope⟩ := hev.exists
  have hhalf_val : burgersCharMap t (1 / 2) = 1 / 2 := by
    simp only [burgersCharMap, burgersInit]
    have harg : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [harg, Real.sin_pi, mul_zero, add_zero]
  have hξ₁_lt : burgersCharMap t ξ₁ < 1 / 2 := by
    rw [slope_def_field, hhalf_val, div_lt_iff₀ (sub_pos.mpr hξ₁_mem.1), zero_mul] at hξ₁_slope
    linarith
  have h1_val : burgersCharMap t 1 = 1 := by simp [burgersCharMap, burgersInit]
  have hcont : ContinuousOn (burgersCharMap t) (Set.Icc ξ₁ 1) := by
    unfold burgersCharMap burgersInit; fun_prop
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := intermediate_value_Ioo hξ₁_mem.2.le hcont
    ⟨hξ₁_lt, by rw [h1_val]; norm_num⟩
  have heq : ξ₂ = 1 / 2 := hinj ⟨by linarith [hξ₁_mem.1, hξ₂_mem.1], hξ₂_mem.2⟩
    (by norm_num) (hξ₂_eq.trans hhalf_val.symm)
  linarith [hξ₁_mem.1, hξ₂_mem.1]

/-! ### 4. Kurganov–Petrova–Popov (KPP) Nonconvex Rotating Wave Benchmark -/

/-- Two-dimensional nonconvex KPP flux $\mathbf{f}(u) = (\sin u, \cos u)$. -/
noncomputable def kppFlux (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sin u, Real.cos u]
/-- First component of `kppFlux`. -/
@[simp, grind =] theorem kppFlux_zero (u : ℝ) : (kppFlux u).ofLp 0 = Real.sin u := rfl
/-- Second component of `kppFlux`. -/
@[simp, grind =] theorem kppFlux_one (u : ℝ) : (kppFlux u).ofLp 1 = Real.cos u := rfl

/-- Piecewise-constant radial initial datum for the KPP problem:
$u_0(\mathbf{x}) = 7\pi/2$ for $\|\mathbf{x}\| \le 1$ and $\pi/4$ otherwise. -/
noncomputable def kppInit (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ‖x‖ ≤ 1 then 7 * Real.pi / 2 else Real.pi / 4
/-- Definitional unfolding of `kppInit`. -/
@[simp, grind =]
theorem kppInit_apply (x : EuclideanSpace ℝ (Fin 2)) :
    kppInit x = if ‖x‖ ≤ 1 then 7 * Real.pi / 2 else Real.pi / 4 := rfl

/-- Characteristic wave-velocity vector $\mathbf{f}'(u) = (\cos u, -\sin u)$ of `kppFlux`. -/
noncomputable def kppWaveVelocity (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos u, -Real.sin u]
/-- First component of `kppWaveVelocity`. -/
@[simp, grind =] theorem kppWaveVelocity_zero (u : ℝ) : (kppWaveVelocity u).ofLp 0 = Real.cos u :=
  rfl
/-- Second component of `kppWaveVelocity`. -/
@[simp, grind =] theorem kppWaveVelocity_one (u : ℝ) : (kppWaveVelocity u).ofLp 1 = -Real.sin u :=
  rfl

/-- Exact derivative of the first component of `kppFlux`. -/
theorem hasDerivAt_kppFlux_zero (u : ℝ) :
    HasDerivAt (fun s ↦ (kppFlux s).ofLp 0) ((kppWaveVelocity u).ofLp 0) u := Real.hasDerivAt_sin u

/-- Exact derivative of the second component of `kppFlux`. -/
theorem hasDerivAt_kppFlux_one (u : ℝ) :
    HasDerivAt (fun s ↦ (kppFlux s).ofLp 1) ((kppWaveVelocity u).ofLp 1) u := Real.hasDerivAt_cos u

/-- Vector-valued `HasDerivAt` of `kppFlux` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasDerivAt_kppFlux (u : ℝ) : HasDerivAt kppFlux (kppWaveVelocity u) u := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt u
    (hasDerivAt_pi.2 fun i ↦ ?_)
  fin_cases i
  · exact hasDerivAt_kppFlux_zero u
  · exact hasDerivAt_kppFlux_one u

/-- Fréchet derivative evaluation `fderiv ℝ kppFlux u 1 = kppWaveVelocity u`. -/
theorem fderiv_kppFlux_one (u : ℝ) : fderiv ℝ kppFlux u 1 = kppWaveVelocity u := by
  rw [(hasDerivAt_kppFlux u).hasFDerivAt.fderiv]; simp

/-- `kppWaveVelocity u` has unit Euclidean norm for every state $u \in \mathbb{R}$. -/
@[simp]
theorem norm_kppWaveVelocity (u : ℝ) : ‖kppWaveVelocity u‖ = 1 := by
  have hsq : ‖kppWaveVelocity u‖ ^ 2 = 1 := by
    rw [norm_sq_fin2, kppWaveVelocity_zero, kppWaveVelocity_one, neg_sq, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (kppWaveVelocity u)]

/-- Sharp global directional wave-speed bound $|\langle \mathbf{f}'(u), \mathbf{n} \rangle| \le 1$
for every unit normal $\mathbf{n} \in \mathbb{R}^2$ (justifying $\lambda_e = 1$). -/
theorem abs_inner_kppWaveVelocity_le_one (u : ℝ) {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) : |inner ℝ (kppWaveVelocity u) n| ≤ 1 := by
  calc
    |inner ℝ (kppWaveVelocity u) n| ≤ ‖kppWaveVelocity u‖ * ‖n‖ := abs_real_inner_le_norm _ _
    _ = 1 := by rw [norm_kppWaveVelocity, hn, mul_one]

/-- Attainment of the unit maximum wave speed $\lambda_e = 1$ in the characteristic direction
$\mathbf{n} = \mathbf{f}'(u)$. -/
theorem inner_kppWaveVelocity_self (u : ℝ) :
    inner ℝ (kppWaveVelocity u) (kppWaveVelocity u) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_kppWaveVelocity, one_pow]

/-- The first component $u \mapsto \sin u$ of `kppFlux` is not convex on $\mathbb{R}$. -/
theorem not_convexOn_kppFlux_zero : ¬ ConvexOn ℝ Set.univ (fun u ↦ (kppFlux u).ofLp 0) := by
  intro hconv
  have h := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ Real.pi)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [kppFlux_zero, smul_eq_mul, mul_zero, zero_add, Real.sin_zero, Real.sin_pi,
    add_zero] at h
  have harg : (1 / 2 : ℝ) * Real.pi = Real.pi / 2 := by ring
  rw [harg, Real.sin_pi_div_two] at h; linarith

/-- The second component $u \mapsto \cos u$ of `kppFlux` is not convex on $\mathbb{R}$. -/
theorem not_convexOn_kppFlux_one : ¬ ConvexOn ℝ Set.univ (fun u ↦ (kppFlux u).ofLp 1) := by
  intro hconv
  have h := hconv.2 (Set.mem_univ (-(Real.pi / 2))) (Set.mem_univ (Real.pi / 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • -(Real.pi / 2) + (1 / 2 : ℝ) • (Real.pi / 2) = 0 := by
    simp [smul_eq_mul]
  rw [hmid] at h
  simp only [kppFlux_one, Real.cos_zero, Real.cos_neg, Real.cos_pi_div_two, smul_eq_mul,
    mul_zero, add_zero] at h
  linarith

/-! ### 5. Compressible Polytropic Euler Equations and Gas-Dynamics Benchmarks -/

/-- Assemble a $(d + 2)$-component conservative Euler state
$U = (\varrho, \varrho \mathbf{v}, \varrho E)^\top \in \mathbb{R}^{d + 2}$ from density `ρ`,
momentum `m`, and volumetric total energy `ρE`. -/
def mkEulerCons {d : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (ρE : ℝ) : Fin (d + 2) → ℝ :=
  Fin.cases ρ (Fin.lastCases ρE (fun i : Fin d ↦ m.ofLp i))

/-- Extract mass density $\varrho = U_0$ from a $(d + 2)$-component conservative Euler state. -/
def eulerConsDensity {d : ℕ} (U : Fin (d + 2) → ℝ) : ℝ := U 0

/-- Extract momentum vector $\varrho \mathbf{v} \in \mathbb{R}^d$ from a $(d + 2)$-component
conservative Euler state. -/
noncomputable def eulerConsMomentum {d : ℕ} (U : Fin (d + 2) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ U i.castSucc.succ)

/-- Extract volumetric total energy $\varrho E = U_{d + 1}$ from a $(d + 2)$-component conservative
Euler state. -/
def eulerConsTotalEnergy {d : ℕ} (U : Fin (d + 2) → ℝ) : ℝ := U (Fin.last (d + 1))

/-- Density extraction on `mkEulerCons`. -/
@[simp, grind =]
theorem eulerConsDensity_mkEulerCons {d : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (ρE : ℝ) :
    eulerConsDensity (mkEulerCons ρ m ρE) = ρ := rfl

/-- Momentum extraction on `mkEulerCons`. -/
@[simp, grind =]
theorem eulerConsMomentum_mkEulerCons {d : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (ρE : ℝ) :
    eulerConsMomentum (mkEulerCons ρ m ρE) = m := by ext i; simp [eulerConsMomentum, mkEulerCons]

/-- Total-energy extraction on `mkEulerCons`. -/
@[simp, grind =]
theorem eulerConsTotalEnergy_mkEulerCons {d : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (ρE : ℝ) :
    eulerConsTotalEnergy (mkEulerCons ρ m ρE) = ρE := by
  unfold eulerConsTotalEnergy mkEulerCons; rw [← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]

/-- Polytropic ideal-gas pressure $p = (\gamma - 1)\varrho(E - \|\mathbf{v}\|^2 / 2)$. -/
noncomputable def eulerPressure {d : ℕ} (γ ρ : ℝ) (v : EuclideanSpace ℝ (Fin d)) (E : ℝ) : ℝ :=
  (γ - 1) * ρ * (E - ‖v‖ ^ 2 / 2)

/-- Definitional unfolding of `eulerPressure`. -/
@[simp, grind =]
theorem eulerPressure_apply {d : ℕ} (γ ρ : ℝ) (v : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    eulerPressure γ ρ v E = (γ - 1) * ρ * (E - ‖v‖ ^ 2 / 2) := rfl

/-- Polytropic ideal-gas pressure
$p(U) = (\gamma - 1)\bigl(\varrho E - \|\varrho \mathbf{v}\|^2 / (2\varrho)\bigr)$ in conservative
variables $U \in \mathbb{R}^{d + 2}$. -/
noncomputable def eulerPressureCons {d : ℕ} (γ : ℝ) (U : Fin (d + 2) → ℝ) : ℝ :=
  (γ - 1) * (eulerConsTotalEnergy U - ‖eulerConsMomentum U‖ ^ 2 / (2 * eulerConsDensity U))

/-- Agreement of `eulerPressureCons` with `eulerPressure` on states with nonzero density. -/
theorem eulerPressureCons_mkEulerCons {d : ℕ} (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    eulerPressureCons γ (mkEulerCons ρ (ρ • v) (ρ * E)) = eulerPressure γ ρ v E := by
  simp only [eulerPressureCons, eulerConsTotalEnergy_mkEulerCons, eulerConsMomentum_mkEulerCons,
    eulerConsDensity_mkEulerCons, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, eulerPressure]
  field_simp [hρ]

/-- Primitive gas-dynamics state $(\varrho, \mathbf{v}, p)$ in $d$ spatial dimensions. -/
@[ext]
structure EulerPrimState (d : ℕ) where
  /-- Mass density $\varrho$. -/
  ρ : ℝ
  /-- Fluid velocity $\mathbf{v} \in \mathbb{R}^d$. -/
  v : EuclideanSpace ℝ (Fin d)
  /-- Thermodynamic pressure $p$. -/
  p : ℝ

/-- Convert a primitive Euler state $(\varrho, \mathbf{v}, p)$ into conservative form. -/
noncomputable def EulerPrimState.toCons {d : ℕ} (γ : ℝ) (W : EulerPrimState d) :
    Fin (d + 2) → ℝ :=
  mkEulerCons W.ρ (W.ρ • W.v) (W.p / (γ - 1) + W.ρ * ‖W.v‖ ^ 2 / 2)
/-- Squared acoustic sound speed $c^2 = \gamma p / \varrho$ of a primitive Euler state. -/
noncomputable def EulerPrimState.soundSpeedSq {d : ℕ} (γ : ℝ) (W : EulerPrimState d) : ℝ :=
  γ * W.p / W.ρ
/-- Acoustic sound speed $c = \sqrt{\gamma p / \varrho}$ of a primitive Euler state. -/
noncomputable def EulerPrimState.soundSpeed {d : ℕ} (γ : ℝ) (W : EulerPrimState d) : ℝ :=
  Real.sqrt (W.soundSpeedSq γ)
/-- Physical admissibility predicate requiring strictly positive density, pressure, and $c^2$. -/
def EulerPrimState.IsPhysicallyAdmissible {d : ℕ} (γ : ℝ) (W : EulerPrimState d) : Prop :=
  0 < W.ρ ∧ 0 < W.p ∧ 0 < W.soundSpeedSq γ

/-- Exact pressure recovery `eulerPressureCons γ (W.toCons γ) = W.p` when $\varrho \ne 0$ and
$\gamma \ne 1$. -/
@[simp]
theorem EulerPrimState.eulerPressureCons_toCons {d : ℕ} {γ : ℝ} (hγ : γ ≠ 1)
    {W : EulerPrimState d} (hρ : W.ρ ≠ 0) :
    eulerPressureCons γ (W.toCons γ) = W.p := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have h2ρ : 2 * W.ρ ≠ 0 := mul_ne_zero two_ne_zero hρ
  simp only [EulerPrimState.toCons, eulerPressureCons, eulerConsTotalEnergy_mkEulerCons,
    eulerConsMomentum_mkEulerCons, eulerConsDensity_mkEulerCons, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  field_simp [h2ρ, hγ1]; ring

/-- $(d + 2) \times d$ compressible Euler flux matrix $\mathbf{F}(U)$ for heat capacity ratio
`γ`. -/
noncomputable def eulerFluxMatrix {d : ℕ} (γ : ℝ) (U : Fin (d + 2) → ℝ) :
    Matrix (Fin (d + 2)) (Fin d) ℝ := fun k j ↦
  let ρ := eulerConsDensity U
  let m := eulerConsMomentum U
  let ρE := eulerConsTotalEnergy U
  let p := eulerPressureCons γ U
  Fin.cases (m.ofLp j)
    (Fin.lastCases ((ρE + p) * (m.ofLp j / ρ))
      (fun i : Fin d ↦ m.ofLp i * m.ofLp j / ρ + if i = j then p else 0)) k

/-- Directional normal Euler flux $\mathbf{F}(U)\mathbf{n} \in \mathbb{R}^{d + 2}$ across a face
with normal vector `n`. -/
noncomputable def eulerNormalFlux {d : ℕ} (γ : ℝ) (U : Fin (d + 2) → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : Fin (d + 2) → ℝ :=
  (eulerFluxMatrix γ U).mulVec n.ofLp

/-- Closed-form representation of `eulerNormalFlux` on `W.toCons γ` in terms of normal velocity
$\langle \mathbf{v}, \mathbf{n} \rangle$. -/
theorem eulerNormalFlux_toCons {d : ℕ} {γ : ℝ} (hγ : γ ≠ 1) {W : EulerPrimState d}
    (hρ : W.ρ ≠ 0) (n : EuclideanSpace ℝ (Fin d)) :
    eulerNormalFlux γ (W.toCons γ) n =
      mkEulerCons (W.ρ * inner ℝ W.v n)
        ((W.ρ * inner ℝ W.v n) • W.v + W.p • n)
        ((W.p / (γ - 1) + W.ρ * ‖W.v‖ ^ 2 / 2 + W.p) * inner ℝ W.v n) := by
  have hvn : ∑ j : Fin d, W.v.ofLp j * n.ofLp j = inner ℝ W.v n := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hp : eulerPressureCons γ (W.toCons γ) = W.p := W.eulerPressureCons_toCons hγ hρ
  ext k; refine Fin.cases ?_ (fun k' ↦ Fin.lastCases ?_ (fun i ↦ ?_) k') k
  · simp only [eulerNormalFlux, Matrix.mulVec, dotProduct, eulerFluxMatrix,
      EulerPrimState.toCons, eulerConsMomentum_mkEulerCons, Fin.cases_zero, PiLp.smul_apply,
      smul_eq_mul, mkEulerCons]
    calc
      ∑ j : Fin d, W.ρ * W.v.ofLp j * n.ofLp j
        = W.ρ * ∑ j : Fin d, W.v.ofLp j * n.ofLp j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = W.ρ * inner ℝ W.v n := by rw [hvn]
  · change (∑ j : Fin d, eulerFluxMatrix γ (W.toCons γ) (Fin.last d).succ j * n.ofLp j) =
      mkEulerCons (W.ρ * inner ℝ W.v n) ((W.ρ * inner ℝ W.v n) • W.v + W.p • n)
        ((W.p / (γ - 1) + W.ρ * ‖W.v‖ ^ 2 / 2 + W.p) * inner ℝ W.v n) (Fin.last d).succ
    simp only [eulerFluxMatrix, hp, Fin.cases_succ, Fin.lastCases_last, mkEulerCons]
    simp only [EulerPrimState.toCons, eulerConsDensity_mkEulerCons, eulerConsMomentum_mkEulerCons,
      eulerConsTotalEnergy_mkEulerCons, PiLp.smul_apply, smul_eq_mul]
    have hdiv : ∀ j : Fin d, W.ρ * W.v.ofLp j / W.ρ = W.v.ofLp j :=
      fun j ↦ mul_div_cancel_left₀ _ hρ
    simp only [hdiv]
    calc
      ∑ j : Fin d, (W.p / (γ - 1) + W.ρ * ‖W.v‖ ^ 2 / 2 + W.p) * W.v.ofLp j * n.ofLp j
        = (W.p / (γ - 1) + W.ρ * ‖W.v‖ ^ 2 / 2 + W.p) * ∑ j : Fin d, W.v.ofLp j * n.ofLp j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (W.p / (γ - 1) + W.ρ * ‖W.v‖ ^ 2 / 2 + W.p) * inner ℝ W.v n := by rw [hvn]
  · change (∑ j : Fin d, eulerFluxMatrix γ (W.toCons γ) i.castSucc.succ j * n.ofLp j) =
      mkEulerCons (W.ρ * inner ℝ W.v n) ((W.ρ * inner ℝ W.v n) • W.v + W.p • n)
        ((W.p / (γ - 1) + W.ρ * ‖W.v‖ ^ 2 / 2 + W.p) * inner ℝ W.v n) i.castSucc.succ
    simp only [eulerFluxMatrix, hp, Fin.cases_succ, Fin.lastCases_castSucc, mkEulerCons,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [EulerPrimState.toCons, eulerConsDensity_mkEulerCons, eulerConsMomentum_mkEulerCons,
      PiLp.smul_apply, smul_eq_mul]
    have hterm : ∀ j : Fin d,
        (W.ρ * W.v.ofLp i * (W.ρ * W.v.ofLp j) / W.ρ + if i = j then W.p else 0) * n.ofLp j =
        W.ρ * W.v.ofLp i * (W.v.ofLp j * n.ofLp j) + if i = j then W.p * n.ofLp j else 0 := by
      intro j
      have h1 : W.ρ * W.v.ofLp i * (W.ρ * W.v.ofLp j) / W.ρ =
          W.ρ * W.v.ofLp i * W.v.ofLp j := by field_simp [hρ]
      rw [h1]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hvn, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring

/-- Diatomic air heat capacity ratio $\gamma = 7 / 5 = 1.4$ used across all Euler benchmarks. -/
noncomputable def eulerGammaAir : ℝ := 7 / 5
/-- `eulerGammaAir` is strictly greater than $1$. -/
theorem one_lt_eulerGammaAir : 1 < eulerGammaAir := by unfold eulerGammaAir; norm_num

/-- Primitive initial state of the 1D modified Sod shock tube on $(0, 1)$:
$(\varrho_0, v_0, p_0)(x) = (1, 3/4, 1)$ for $x < 1/4$ and $(1/8, 0, 1/10)$ otherwise. -/
noncomputable def msodPrimInit (x : ℝ) : EulerPrimState 1 :=
  if x < 1 / 4 then ⟨1, WithLp.toLp 2 ![3 / 4], 1⟩ else ⟨1 / 8, 0, 1 / 10⟩

/-- Conservative 1D initial state `msodInit` for the modified Sod shock tube. -/
noncomputable def msodInit (x : EuclideanSpace ℝ (Fin 1)) : Fin 3 → ℝ :=
  (msodPrimInit (x.ofLp 0)).toCons eulerGammaAir

/-- Strict physical admissibility of the modified Sod shock tube initial state on $\mathbb{R}$. -/
theorem msodPrimInit_admissible (x : ℝ) :
    (msodPrimInit x).IsPhysicallyAdmissible eulerGammaAir := by
  unfold msodPrimInit EulerPrimState.IsPhysicallyAdmissible EulerPrimState.soundSpeedSq
    eulerGammaAir
  split_ifs <;> norm_num

/-- Initial pressure profile of the 1D Woodward–Colella interacting blast wave problem on $(0, 1)$:
$1000$ on $(-\infty, 1/10)$, $1/100$ on $[1/10, 9/10]$, and $100$ on $(9/10, \infty)$. -/
noncomputable def woodwardColellaPressureInit (x : ℝ) : ℝ :=
  if x < 1 / 10 then 1000 else if x ≤ 9 / 10 then 1 / 100 else 100

/-- Primitive initial state $(\varrho_0, v_0, p_0)(x) = (1, 0, p_0(x))$ of the Woodward–Colella
blast wave problem. -/
noncomputable def woodwardColellaPrimInit (x : ℝ) : EulerPrimState 1 :=
  ⟨1, 0, woodwardColellaPressureInit x⟩

/-- Strict physical admissibility of the Woodward–Colella blast wave initial state. -/
theorem woodwardColellaPrimInit_admissible (x : ℝ) :
    (woodwardColellaPrimInit x).IsPhysicallyAdmissible eulerGammaAir := by
  unfold woodwardColellaPrimInit woodwardColellaPressureInit
    EulerPrimState.IsPhysicallyAdmissible EulerPrimState.soundSpeedSq eulerGammaAir
  split_ifs <;> norm_num

/-- Heat capacity ratio $\gamma = 7 / 5$ for the double Mach reflection benchmark. -/
noncomputable abbrev dmrGamma : ℝ := eulerGammaAir

/-- Post-shock (left) primitive state
$(\varrho_L, \mathbf{v}_L, p_L) = (8, (\frac{33}{4}\cos\frac{\pi}{6},
-\frac{33}{4}\sin\frac{\pi}{6}), \frac{233}{2})$ of Mach-$10$ double Mach reflection. -/
noncomputable def dmrPostShock : EulerPrimState 2 :=
  ⟨8, WithLp.toLp 2 ![33 / 4 * Real.cos (Real.pi / 6), -(33 / 4 * Real.sin (Real.pi / 6))],
    233 / 2⟩

/-- Pre-shock (right) quiescent primitive state
$(\varrho_R, \mathbf{v}_R, p_R) = (7/5, (0, 0), 1)$ of Mach-$10$ double Mach reflection. -/
noncomputable def dmrPreShock : EulerPrimState 2 := ⟨7 / 5, 0, 1⟩

/-- Post-shock 4-component conservative state $U_L \in \mathbb{R}^4$ for double Mach reflection. -/
noncomputable def dmrConsL : Fin 4 → ℝ := dmrPostShock.toCons dmrGamma
/-- Pre-shock 4-component conservative state $U_R \in \mathbb{R}^4$ for double Mach reflection. -/
noncomputable def dmrConsR : Fin 4 → ℝ := dmrPreShock.toCons dmrGamma

/-- Unit shock normal $\mathbf{n} = (\sqrt{3}/2, -1/2)$ ($60^\circ$ shock inclination). -/
noncomputable def dmrNormal : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sqrt 3 / 2, -1 / 2]

/-- Normal propagation speed $s = 10$ of the incident Mach-$10$ shock. -/
noncomputable def dmrShockSpeed : ℝ := 10
/-- Post-shock normal velocity $v_{n, L} = \langle \mathbf{v}_L, \mathbf{n} \rangle$. -/
noncomputable def dmrNormalVelL : ℝ := inner ℝ dmrPostShock.v dmrNormal
/-- Pre-shock normal velocity $v_{n, R} = \langle \mathbf{v}_R, \mathbf{n} \rangle$. -/
noncomputable def dmrNormalVelR : ℝ := inner ℝ dmrPreShock.v dmrNormal

/-- Strict physical admissibility of both `dmrPostShock` and `dmrPreShock`. -/
theorem dmr_states_admissible :
    dmrPostShock.IsPhysicallyAdmissible dmrGamma ∧
      dmrPreShock.IsPhysicallyAdmissible dmrGamma := by
  unfold dmrPostShock dmrPreShock EulerPrimState.IsPhysicallyAdmissible
    EulerPrimState.soundSpeedSq dmrGamma eulerGammaAir
  norm_num

/-- `dmrNormal` has unit Euclidean norm. -/
@[simp]
theorem norm_dmrNormal : ‖dmrNormal‖ = 1 := by
  have hsq : ‖dmrNormal‖ ^ 2 = 1 := by
    rw [norm_sq_fin2]
    simp only [dmrNormal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  nlinarith [norm_nonneg dmrNormal]

/-- Pre-shock acoustic sound speed $c_R = 1$ and incident shock Mach number $s / c_R = 10$. -/
theorem dmr_preShock_soundSpeed_and_mach :
    dmrPreShock.soundSpeed dmrGamma = 1 ∧
      dmrShockSpeed / dmrPreShock.soundSpeed dmrGamma = 10 := by
  have hc : dmrPreShock.soundSpeed dmrGamma = 1 := by
    unfold dmrPreShock EulerPrimState.soundSpeed EulerPrimState.soundSpeedSq dmrGamma
      eulerGammaAir
    norm_num
  exact ⟨hc, by rw [hc, dmrShockSpeed]; norm_num⟩

private theorem dmrPostShock_v_eq : dmrPostShock.v = (33 / 4 : ℝ) • dmrNormal := by
  ext i; fin_cases i
  · simp [dmrPostShock, dmrNormal, Real.cos_pi_div_six]
  · simp [dmrPostShock, dmrNormal, Real.sin_pi_div_six]; ring

private theorem dmrNormalVelL_eq : dmrNormalVelL = 33 / 4 := by
  rw [dmrNormalVelL, dmrPostShock_v_eq, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_dmrNormal]; norm_num

private theorem dmrNormalVelR_eq : dmrNormalVelR = 0 := by simp [dmrNormalVelR, dmrPreShock]

/-- Exact two-dimensional normal Rankine–Hugoniot jump across all four conservative Euler equations
(mass, $x$-momentum, $y$-momentum, and total energy) for the Mach-$10$ double Mach reflection
shock. -/
theorem dmr_rankine_hugoniot :
    eulerNormalFlux dmrGamma dmrConsL dmrNormal -
        eulerNormalFlux dmrGamma dmrConsR dmrNormal =
      dmrShockSpeed • (dmrConsL - dmrConsR) := by
  have hγ : dmrGamma ≠ 1 := one_lt_eulerGammaAir.ne'
  have hρL : dmrPostShock.ρ ≠ 0 := by simp [dmrPostShock]
  have hρR : dmrPreShock.ρ ≠ 0 := by simp [dmrPreShock]
  have hvL_sq : ‖dmrPostShock.v‖ ^ 2 = (33 / 4 : ℝ) ^ 2 := by
    rw [dmrPostShock_v_eq, norm_smul, norm_dmrNormal, Real.norm_eq_abs, mul_one, sq_abs]
  have hvR_sq : ‖dmrPreShock.v‖ ^ 2 = 0 := by simp [dmrPreShock]
  rw [dmrConsL, dmrConsR, eulerNormalFlux_toCons hγ hρL dmrNormal,
    eulerNormalFlux_toCons hγ hρR dmrNormal]
  change mkEulerCons (dmrPostShock.ρ * dmrNormalVelL)
        ((dmrPostShock.ρ * dmrNormalVelL) • dmrPostShock.v + dmrPostShock.p • dmrNormal)
        ((dmrPostShock.p / (dmrGamma - 1) + dmrPostShock.ρ * ‖dmrPostShock.v‖ ^ 2 / 2 +
          dmrPostShock.p) * dmrNormalVelL) -
      mkEulerCons (dmrPreShock.ρ * dmrNormalVelR)
        ((dmrPreShock.ρ * dmrNormalVelR) • dmrPreShock.v + dmrPreShock.p • dmrNormal)
        ((dmrPreShock.p / (dmrGamma - 1) + dmrPreShock.ρ * ‖dmrPreShock.v‖ ^ 2 / 2 +
          dmrPreShock.p) * dmrNormalVelR) =
    dmrShockSpeed • (dmrPostShock.toCons dmrGamma - dmrPreShock.toCons dmrGamma)
  rw [dmrNormalVelL_eq, dmrNormalVelR_eq, EulerPrimState.toCons, EulerPrimState.toCons, hvL_sq,
    hvR_sq]
  ext k; fin_cases k
  · simp [mkEulerCons, dmrPostShock, dmrPreShock, dmrShockSpeed]; norm_num
  · change ((8 * (33 / 4 : ℝ)) • dmrPostShock.v + (233 / 2 : ℝ) • dmrNormal).ofLp 0 -
        (((7 / 5 : ℝ) * 0) • dmrPreShock.v + (1 : ℝ) • dmrNormal).ofLp 0 =
      dmrShockSpeed * ((8 • dmrPostShock.v).ofLp 0 - ((7 / 5 : ℝ) • dmrPreShock.v).ofLp 0)
    rw [dmrPostShock_v_eq]; simp [dmrPreShock, dmrShockSpeed]; ring
  · change ((8 * (33 / 4 : ℝ)) • dmrPostShock.v + (233 / 2 : ℝ) • dmrNormal).ofLp 1 -
        (((7 / 5 : ℝ) * 0) • dmrPreShock.v + (1 : ℝ) • dmrNormal).ofLp 1 =
      dmrShockSpeed * ((8 • dmrPostShock.v).ofLp 1 - ((7 / 5 : ℝ) • dmrPreShock.v).ofLp 1)
    rw [dmrPostShock_v_eq]; simp [dmrPreShock, dmrShockSpeed]; ring
  · have h3 : (⟨3, by decide⟩ : Fin 4) = Fin.last 3 := rfl
    simp only [h3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change eulerConsTotalEnergy (mkEulerCons _ _ _) - eulerConsTotalEnergy (mkEulerCons _ _ _) =
      dmrShockSpeed *
        (eulerConsTotalEnergy (mkEulerCons _ _ _) - eulerConsTotalEnergy (mkEulerCons _ _ _))
    simp only [eulerConsTotalEnergy_mkEulerCons, dmrPostShock, dmrPreShock, dmrGamma,
      eulerGammaAir, dmrShockSpeed]
    norm_num

/-- Lax 3-shock entropy admissibility $v_{n, R} + c_R < s < v_{n, L} + c_L$ for the Mach-$10$
double Mach reflection shock. -/
theorem dmr_lax_entropy_admissible :
    dmrNormalVelR + dmrPreShock.soundSpeed dmrGamma < dmrShockSpeed ∧
      dmrShockSpeed < dmrNormalVelL + dmrPostShock.soundSpeed dmrGamma := by
  rw [dmrNormalVelR_eq, dmrNormalVelL_eq, dmr_preShock_soundSpeed_and_mach.1, dmrShockSpeed]
  refine ⟨by norm_num, ?_⟩
  have hcL : (7 / 4 : ℝ) < dmrPostShock.soundSpeed dmrGamma := by
    unfold dmrPostShock EulerPrimState.soundSpeed EulerPrimState.soundSpeedSq dmrGamma
      eulerGammaAir
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- Exact equivalence between the moving Mach-$10$ shock half-space $\langle (x - 1/6, y),
\mathbf{n} \rangle < s t$ and $x < 1/6 + (y + 20 t) / \sqrt{3}$ at arbitrary $(x, y, t)$. -/
theorem dmr_shock_locus_iff (x y t : ℝ) :
    inner ℝ (WithLp.toLp 2 ![x - 1 / 6, y]) dmrNormal < dmrShockSpeed * t ↔
      x < 1 / 6 + (y + 20 * t) / Real.sqrt 3 := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [dmrNormal, dmrShockSpeed, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
  constructor <;> intro h
  · have h2 : x - 1 / 6 < (y + 20 * t) / Real.sqrt 3 := (lt_div_iff₀ hs3).mpr (by linarith)
    linarith
  · have h2 : (x - 1 / 6) * Real.sqrt 3 < y + 20 * t := (lt_div_iff₀ hs3).mp (by linarith)
    linarith

/-- Top-boundary ($y = 1$) exact shock-location equivalence for double Mach reflection:
$\langle (x - 1/6, 1), \mathbf{n} \rangle < s t \iff x < 1/6 + (1 + 20 t) / \sqrt{3}$. -/
theorem dmr_top_boundary_shock_iff (x t : ℝ) :
    inner ℝ (WithLp.toLp 2 ![x - 1 / 6, (1 : ℝ)]) dmrNormal < dmrShockSpeed * t ↔
      x < 1 / 6 + (1 + 20 * t) / Real.sqrt 3 :=
  dmr_shock_locus_iff x 1 t

end Papers.arxiv_2601_16911
