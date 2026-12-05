module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Hui Huang, and Hicham
   Kouhkouh, "Convergence of Time-Discrete Finite-Particle Consensus-Based Optimization in Hilbert
   Spaces", arXiv:2608.23066 (2026-08-24), https://arxiv.org/abs/2608.23066.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Mixed-Boundary Elliptic Variational Benchmark and Half-Period Sine Galerkin Subspace

Complete formalization of Section 5.3 (Example 3: Elliptic Energy with Mixed Boundary Conditions)
on the physical unit square `(0, 1)²` (`[0, 1]²`) with spatially varying diffusion weight
`1 + x + y`, mixed Dirichlet–Neumann boundary partition `Γ_D ∪ Γ_N = ∂Ω`, manufactured analytical
solution `u_exact(x, y) = sin(π x) sin(π y)`, strong-form elliptic boundary value problem, weak
variational formulation via Green's identity / integration by parts, exact quadratic excess energy
and strict global optimality `u_exact = argmin J`, and the `36`-dimensional half-period 2D Fourier
sine Galerkin active subspace exhibiting zero spatial truncation error and non-diagonal stiffness
coupling.

## Main declarations

* **Domain, mixed boundary partition, and variable-coefficient weight**:
  `Papers.arxiv_2608_23066.unitSquareOpen`, `Papers.arxiv_2608_23066.dirichletBoundary`,
  `Papers.arxiv_2608_23066.neumannBoundary`,
  `Papers.arxiv_2608_23066.dirichletBoundary_union_neumannBoundary_eq_frontier`, and
  `Papers.arxiv_2608_23066.ellipticWeight`.
* **Manufactured exact solution and strong-form elliptic BVP**:
  `Papers.arxiv_2608_23066.manufacturedSol`, `Papers.arxiv_2608_23066.manufacturedSource`,
  `Papers.arxiv_2608_23066.neumannFlux`,
  `Papers.arxiv_2608_23066.manufacturedSol_eq_zero_on_dirichletBoundary`,
  `Papers.arxiv_2608_23066.manufacturedSol_neumannFlux_right`,
  `Papers.arxiv_2608_23066.manufacturedSol_neumannFlux_top`, and
  `Papers.arxiv_2608_23066.manufacturedSol_strong_elliptic_pde`.
* **Elliptic energy functional, weak variational identity, and strict global optimality**:
  `Papers.arxiv_2608_23066.ellipticBilinear`, `Papers.arxiv_2608_23066.ellipticLoad`,
  `Papers.arxiv_2608_23066.ellipticEnergy`,
  `Papers.arxiv_2608_23066.IsAdmissibleEllipticTest`,
  `Papers.arxiv_2608_23066.ellipticBilinear_manufacturedSol_eq_load`,
  `Papers.arxiv_2608_23066.ellipticEnergy_sub_manufacturedSol`,
  `Papers.arxiv_2608_23066.ellipticEnergy_manufacturedSol_le`, and
  `Papers.arxiv_2608_23066.ellipticEnergy_eq_manufacturedSol_iff`.
* **Half-period 2D Fourier sine Galerkin subspace (`M = 36`) and stiffness coupling**:
  `Papers.arxiv_2608_23066.halfPeriodSineBasis`,
  `Papers.arxiv_2608_23066.ellipticGalerkinSubspace`,
  `Papers.arxiv_2608_23066.finrank_ellipticGalerkinSubspace`,
  `Papers.arxiv_2608_23066.manufacturedSol_mem_galerkinSubspace`,
  `Papers.arxiv_2608_23066.ellipticBilinear_mode_one_one_three_one`, and
  `Papers.arxiv_2608_23066.exists_offDiagonal_ellipticBilinear_ne_zero`.

## Source correspondence

Read against `main.tex`:

* Section 5.3, domain, boundary partition, and energy functional (lines 1227–1250):
  `unitSquareOpen`, `unitSquareClosed`, `dirichletBoundary`, `neumannBoundary`,
  `dirichletBoundary_union_neumannBoundary_eq_frontier`, `ellipticWeight`, `ellipticBilinear`,
  `ellipticLoad`, `ellipticEnergy`, `IsAdmissibleEllipticTest`, and
  `ellipticBilinear_manufacturedSol_eq_load`.
* Section 5.3, Benchmark Construction (lines 1251–1283): `manufacturedSol`, `manufacturedSource`,
  `neumannFluxRight`, `neumannFluxTop`, `neumannFlux`,
  `manufacturedSol_eq_zero_on_dirichletBoundary`, `manufacturedSol_neumannFlux_right`,
  `manufacturedSol_neumannFlux_top`, `manufacturedSol_strong_elliptic_pde`,
  `ellipticEnergy_sub_manufacturedSol`, `ellipticEnergy_manufacturedSol_le`, and
  `ellipticEnergy_eq_manufacturedSol_iff`.
* Section 5.3, Numerical Configuration and Basis Selection (lines 1284–1296):
  `halfPeriodSineBasis`, `ellipticGalerkinSubspace`, `linearIndependent_halfPeriodSineBasis`,
  `finrank_ellipticGalerkinSubspace`, `halfPeriodSineBasis_eq_zero_on_dirichletBoundary`,
  `deriv_halfPeriodSineBasis_right_ne_zero`, `deriv_halfPeriodSineBasis_top_ne_zero`,
  `halfPeriodSineBasis_one_one`, `manufacturedSol_mem_galerkinSubspace`,
  `ellipticBilinear_mode_one_one_three_one`, and `exists_offDiagonal_ellipticBilinear_ne_zero`.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2608_23066

noncomputable section

/-! ### Physical domain, mixed boundary partition, and variable-coefficient weight -/

/-- Open physical domain `Ω = (0, 1)²` for the mixed-boundary elliptic benchmark. -/
def unitSquareOpen : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1

/-- Defining formula for `unitSquareOpen`. -/
theorem unitSquareOpen_def : unitSquareOpen = Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 := by rfl

/-- Membership characterization for `unitSquareOpen`. -/
@[simp]
theorem mem_unitSquareOpen {p : ℝ × ℝ} :
    p ∈ unitSquareOpen ↔ p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 := by rfl

/-- Closed physical domain `Ω̄ = [0, 1]²`. -/
def unitSquareClosed : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- Defining formula for `unitSquareClosed`. -/
theorem unitSquareClosed_def : unitSquareClosed = Set.Icc 0 1 ×ˢ Set.Icc 0 1 := by rfl

/-- Membership characterization for `unitSquareClosed`. -/
@[simp]
theorem mem_unitSquareClosed {p : ℝ × ℝ} :
    p ∈ unitSquareClosed ↔ p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Inclusion `Ω ⊆ Ω̄` of the open unit square in the closed unit square. -/
theorem unitSquareOpen_subset_unitSquareClosed : unitSquareOpen ⊆ unitSquareClosed :=
  Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

/-- The topological closure of `unitSquareOpen = (0, 1)²` is `unitSquareClosed = [0, 1]²`. -/
theorem closure_unitSquareOpen : closure unitSquareOpen = unitSquareClosed := by
  rw [unitSquareOpen_def, unitSquareClosed_def, closure_prod_eq, closure_Ioo zero_ne_one]

/-- Dirichlet boundary `Γ_D = {(0, y) : 0 ≤ y ≤ 1} ∪ {(x, 0) : 0 ≤ x ≤ 1}`. -/
def dirichletBoundary : Set (ℝ × ℝ) :=
  {p | p.1 = 0 ∧ p.2 ∈ Set.Icc 0 1} ∪ {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 = 0}

/-- Membership characterization for `dirichletBoundary`. -/
@[simp]
theorem mem_dirichletBoundary {p : ℝ × ℝ} :
    p ∈ dirichletBoundary ↔
      (p.1 = 0 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1) ∨ (p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = 0) := by rfl

/-- Neumann boundary `Γ_N = {(1, y) : 0 ≤ y ≤ 1} ∪ {(x, 1) : 0 ≤ x ≤ 1}`. -/
def neumannBoundary : Set (ℝ × ℝ) :=
  {p | p.1 = 1 ∧ p.2 ∈ Set.Icc 0 1} ∪ {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 = 1}

/-- Membership characterization for `neumannBoundary`. -/
@[simp]
theorem mem_neumannBoundary {p : ℝ × ℝ} :
    p ∈ neumannBoundary ↔
      (p.1 = 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1) ∨ (p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = 1) := by rfl

/-- `Γ_D` is contained in `[0, 1]²`. -/
theorem dirichletBoundary_subset_unitSquareClosed : dirichletBoundary ⊆ unitSquareClosed := by
  rintro ⟨x, y⟩ (⟨rfl, hy⟩ | ⟨hx, rfl⟩)
  · exact ⟨⟨le_rfl, zero_le_one⟩, hy⟩
  · exact ⟨hx, ⟨le_rfl, zero_le_one⟩⟩

/-- `Γ_N` is contained in `[0, 1]²`. -/
theorem neumannBoundary_subset_unitSquareClosed : neumannBoundary ⊆ unitSquareClosed := by
  rintro ⟨x, y⟩ (⟨rfl, hy⟩ | ⟨hx, rfl⟩)
  · exact ⟨⟨zero_le_one, le_rfl⟩, hy⟩
  · exact ⟨hx, ⟨zero_le_one, le_rfl⟩⟩

/-- Exact topological boundary partition `Γ_D ∪ Γ_N = ∂Ω` for `Ω = (0, 1)²` in `ℝ × ℝ`. -/
theorem dirichletBoundary_union_neumannBoundary_eq_frontier :
    dirichletBoundary ∪ neumannBoundary = frontier unitSquareOpen := by
  ext ⟨x, y⟩; rw [unitSquareOpen_def, frontier_prod_eq, closure_Ioo zero_ne_one,
    frontier_Ioo zero_lt_one]
  simp only [Set.mem_union, mem_dirichletBoundary, mem_neumannBoundary, Set.mem_prod,
    Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- The boundaries of `(0, 1)²` and `[0, 1]²` in `ℝ × ℝ` coincide. -/
theorem frontier_unitSquareClosed_eq_frontier_unitSquareOpen :
    frontier unitSquareClosed = frontier unitSquareOpen := by
  ext ⟨x, y⟩; rw [unitSquareClosed_def, unitSquareOpen_def, frontier_prod_eq, frontier_prod_eq,
    IsClosed.closure_eq isClosed_Icc, closure_Ioo zero_ne_one, frontier_Icc zero_le_one,
    frontier_Ioo zero_lt_one]

/-- `Γ_D` and `Γ_N` meet only at the two mixed-condition corners `(0, 1)` and `(1, 0)`. -/
theorem dirichletBoundary_inter_neumannBoundary :
    dirichletBoundary ∩ neumannBoundary = {(0, 1), (1, 0)} := by
  ext ⟨x, y⟩; simp only [Set.mem_inter_iff, mem_dirichletBoundary, mem_neumannBoundary,
    Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨?_, fun h ↦ by rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num⟩
  rintro ⟨(⟨rfl, _, _⟩ | ⟨⟨_, _⟩, rfl⟩), (⟨hx, _⟩ | ⟨_, hy⟩)⟩
  · norm_num at hx
  · exact Or.inl ⟨rfl, hy⟩
  · exact Or.inr ⟨hx, rfl⟩
  · norm_num at hy

/-- `Ω = (0, 1)²` is disjoint from its boundary `Γ_D ∪ Γ_N`. -/
theorem disjoint_unitSquareOpen_boundary :
    Disjoint unitSquareOpen (dirichletBoundary ∪ neumannBoundary) := by
  rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ hB
  rcases hB with ((⟨rfl, _⟩ | ⟨_, rfl⟩) | (⟨rfl, _⟩ | ⟨_, rfl⟩)) <;> linarith

/-- Spatially varying elliptic diffusion weight `a(x, y) = 1 + x + y`. -/
def ellipticWeight (p : ℝ × ℝ) : ℝ := 1 + p.1 + p.2

/-- Defining formula for `ellipticWeight`. -/
theorem ellipticWeight_def (p : ℝ × ℝ) : ellipticWeight p = 1 + p.1 + p.2 := by rfl

/-- Pointwise evaluation of `ellipticWeight`. -/
@[simp]
theorem ellipticWeight_apply (x y : ℝ) : ellipticWeight (x, y) = 1 + x + y := by rfl

/-- Uniform ellipticity lower bound `1 ≤ 1 + x + y` on `[0, 1]²`. -/
theorem one_le_ellipticWeight {p : ℝ × ℝ} (hp : p ∈ unitSquareClosed) : 1 ≤ ellipticWeight p := by
  rcases hp with ⟨⟨hx, _⟩, ⟨hy, _⟩⟩; linarith [ellipticWeight_def p]

/-- Strict positivity `0 < 1 + x + y` on `[0, 1]²`. -/
theorem ellipticWeight_pos {p : ℝ × ℝ} (hp : p ∈ unitSquareClosed) : 0 < ellipticWeight p :=
  lt_of_lt_of_le zero_lt_one (one_le_ellipticWeight hp)

/-- Upper bound `1 + x + y ≤ 3` on `[0, 1]²`. -/
theorem ellipticWeight_le_three {p : ℝ × ℝ} (hp : p ∈ unitSquareClosed) :
    ellipticWeight p ≤ 3 := by
  rcases hp with ⟨⟨_, hx⟩, ⟨_, hy⟩⟩; linarith [ellipticWeight_def p]

/-- Smoothness (`C^n`) of `ellipticWeight` on `ℝ × ℝ`. -/
theorem contDiff_ellipticWeight {n : WithTop ℕ∞} : ContDiff ℝ n ellipticWeight :=
  (contDiff_const.add contDiff_fst).add contDiff_snd

/-! ### Partial derivatives and strong-form manufactured elliptic BVP -/

/-- First-coordinate partial derivative `∂_x v(x, y) = deriv (x' ↦ v(x', y)) x`. -/
def partialX (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun x ↦ v (x, p.2)) p.1

/-- Pointwise evaluation of `partialX`. -/
@[simp]
theorem partialX_apply (v : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialX v (x, y) = deriv (fun x' ↦ v (x', y)) x := by rfl

/-- Second-coordinate partial derivative `∂_y v(x, y) = deriv (y' ↦ v(x, y')) y`. -/
def partialY (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun y ↦ v (p.1, y)) p.2

/-- Pointwise evaluation of `partialY`. -/
@[simp]
theorem partialY_apply (v : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialY v (x, y) = deriv (fun y' ↦ v (x, y')) y := by rfl

private theorem hasDerivAt_slice_left {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) (x y : ℝ) :
    HasDerivAt (fun x' ↦ w (x', y)) (fderiv ℝ w (x, y) (1, 0)) x :=
  ((hw.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

private theorem hasDerivAt_slice_right {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) (x y : ℝ) :
    HasDerivAt (fun y' ↦ w (x, y')) (fderiv ℝ w (x, y) (0, 1)) y :=
  ((hw.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

private theorem continuous_partialX {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    Continuous (partialX w) := by
  rw [show partialX w = fun p ↦
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) (fderiv ℝ w p) from
    funext fun p ↦ (hasDerivAt_slice_left hw p.1 p.2).deriv]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
    (hw.continuous_fderiv one_ne_zero)

private theorem continuous_partialY {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    Continuous (partialY w) := by
  rw [show partialY w = fun p ↦
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) (fderiv ℝ w p) from
    funext fun p ↦ (hasDerivAt_slice_right hw p.1 p.2).deriv]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
    (hw.continuous_fderiv one_ne_zero)

private theorem hasDerivAt_partialX_slice {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) (x y : ℝ) :
    HasDerivAt (fun x' ↦ w (x', y)) (partialX w (x, y)) x := by
  rw [partialX_apply, (hasDerivAt_slice_left hw x y).deriv]; exact hasDerivAt_slice_left hw x y

private theorem hasDerivAt_partialY_slice {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) (x y : ℝ) :
    HasDerivAt (fun y' ↦ w (x, y')) (partialY w (x, y)) y := by
  rw [partialY_apply, (hasDerivAt_slice_right hw x y).deriv]; exact hasDerivAt_slice_right hw x y

/-- Manufactured exact analytical solution `u_exact(x, y) = sin(π x) sin(π y)`. -/
def manufacturedSol (p : ℝ × ℝ) : ℝ := Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2)

/-- Defining formula for `manufacturedSol`. -/
theorem manufacturedSol_def (p : ℝ × ℝ) :
    manufacturedSol p = Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2) := by rfl

/-- Pointwise evaluation of `manufacturedSol`. -/
@[simp]
theorem manufacturedSol_apply (x y : ℝ) :
    manufacturedSol (x, y) = Real.sin (Real.pi * x) * Real.sin (Real.pi * y) := by rfl

/-- `u_exact(x, y) = sin(π x) sin(π y)` is smooth (`C^n`) on `ℝ × ℝ`. -/
theorem contDiff_manufacturedSol {n : WithTop ℕ∞} : ContDiff ℝ n manufacturedSol :=
  (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))

/-- Volume source term `f(x, y) = -∇ · ((1 + x + y) ∇u_exact) + u_exact` for the benchmark BVP. -/
def manufacturedSource (p : ℝ × ℝ) : ℝ :=
  2 * Real.pi ^ 2 * (1 + p.1 + p.2) * Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2) -
    Real.pi * Real.cos (Real.pi * p.1) * Real.sin (Real.pi * p.2) -
    Real.pi * Real.sin (Real.pi * p.1) * Real.cos (Real.pi * p.2) +
    Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2)

/-- Defining formula for `manufacturedSource`. -/
theorem manufacturedSource_def (p : ℝ × ℝ) :
    manufacturedSource p =
      2 * Real.pi ^ 2 * (1 + p.1 + p.2) * Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2) -
        Real.pi * Real.cos (Real.pi * p.1) * Real.sin (Real.pi * p.2) -
        Real.pi * Real.sin (Real.pi * p.1) * Real.cos (Real.pi * p.2) +
        Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2) := by rfl

/-- Smoothness (`C^n`) of `manufacturedSource` on `ℝ × ℝ`. -/
theorem contDiff_manufacturedSource {n : WithTop ℕ∞} : ContDiff ℝ n manufacturedSource := by
  have hs1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.sin (Real.pi * p.1)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
  have hs2 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.sin (Real.pi * p.2)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  have hc1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.cos (Real.pi * p.1)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
  have hc2 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.cos (Real.pi * p.2)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  have hw : ContDiff ℝ n (fun p : ℝ × ℝ ↦ 2 * Real.pi ^ 2 * (1 + p.1 + p.2)) :=
    contDiff_const.mul ((contDiff_const.add contDiff_fst).add contDiff_snd)
  exact (((hw.mul hs1).mul hs2).sub ((contDiff_const.mul hc1).mul hs2)).sub
    ((contDiff_const.mul hs1).mul hc2) |>.add (hs1.mul hs2)

/-- Neumann boundary flux data `g(1, y) = -π (2 + y) sin(π y)` on the right edge `x = 1`. -/
def neumannFluxRight (y : ℝ) : ℝ := -Real.pi * (2 + y) * Real.sin (Real.pi * y)

/-- Defining formula for `neumannFluxRight`. -/
theorem neumannFluxRight_def (y : ℝ) :
    neumannFluxRight y = -Real.pi * (2 + y) * Real.sin (Real.pi * y) := by rfl

/-- Vanishing of `neumannFluxRight` at the upper-right corner `y = 1`. -/
@[simp]
theorem neumannFluxRight_one : neumannFluxRight 1 = 0 := by simp [neumannFluxRight]

/-- Neumann boundary flux data `g(x, 1) = -π (2 + x) sin(π x)` on the top edge `y = 1`. -/
def neumannFluxTop (x : ℝ) : ℝ := -Real.pi * (2 + x) * Real.sin (Real.pi * x)

/-- Defining formula for `neumannFluxTop`. -/
theorem neumannFluxTop_def (x : ℝ) :
    neumannFluxTop x = -Real.pi * (2 + x) * Real.sin (Real.pi * x) := by rfl

/-- Vanishing of `neumannFluxTop` at the upper-right corner `x = 1`. -/
@[simp]
theorem neumannFluxTop_one : neumannFluxTop 1 = 0 := by simp [neumannFluxTop]

/-- Combined Neumann flux function `g(x, y)` on `Γ_N` agreeing on both edges and at `(1, 1)`. -/
def neumannFlux (p : ℝ × ℝ) : ℝ :=
  if p.1 = 1 then neumannFluxRight p.2 else if p.2 = 1 then neumannFluxTop p.1 else 0

/-- `neumannFlux` agrees with `neumannFluxRight` along the line `x = 1`. -/
@[simp]
theorem neumannFlux_right (y : ℝ) : neumannFlux (1, y) = neumannFluxRight y := by
  simp [neumannFlux]

/-- `neumannFlux` agrees with `neumannFluxTop` along `y = 1`, including the corner `(1, 1)`. -/
@[simp]
theorem neumannFlux_top (x : ℝ) : neumannFlux (x, 1) = neumannFluxTop x := by
  by_cases hx : x = 1 <;> simp [neumannFlux, hx]

private theorem hasDerivAt_sin_const_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (c * s)) (c * Real.cos (c * t)) t :=
  ((Real.hasDerivAt_sin (c * t)).comp t ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)

private theorem hasDerivAt_cos_const_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (c * s)) (-c * Real.sin (c * t)) t :=
  ((Real.hasDerivAt_cos (c * t)).comp t ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)

private theorem hasDerivAt_manufacturedSol_left (x y : ℝ) :
    HasDerivAt (fun x' ↦ manufacturedSol (x', y))
      (Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * y)) x :=
  ((hasDerivAt_sin_const_mul Real.pi x).mul_const (Real.sin (Real.pi * y))).congr_deriv (by ring)

private theorem hasDerivAt_manufacturedSol_right (x y : ℝ) :
    HasDerivAt (fun y' ↦ manufacturedSol (x, y'))
      (Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * y)) y :=
  ((hasDerivAt_sin_const_mul Real.pi y).const_mul (Real.sin (Real.pi * x))).congr_deriv (by ring)

/-- First partial derivative `∂_x u_exact(x, y) = π cos(π x) sin(π y)`. -/
theorem partialX_manufacturedSol (p : ℝ × ℝ) :
    partialX manufacturedSol p =
      Real.pi * Real.cos (Real.pi * p.1) * Real.sin (Real.pi * p.2) :=
  (hasDerivAt_manufacturedSol_left p.1 p.2).deriv

/-- Second partial derivative `∂_y u_exact(x, y) = π sin(π x) cos(π y)`. -/
theorem partialY_manufacturedSol (p : ℝ × ℝ) :
    partialY manufacturedSol p =
      Real.pi * Real.sin (Real.pi * p.1) * Real.cos (Real.pi * p.2) :=
  (hasDerivAt_manufacturedSol_right p.1 p.2).deriv

/-- Strong-form homogeneous Dirichlet boundary condition `u_exact = 0` on `Γ_D`. -/
theorem manufacturedSol_eq_zero_on_dirichletBoundary :
    ∀ p ∈ dirichletBoundary, manufacturedSol p = 0 := by
  rintro ⟨x, y⟩ (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> simp [manufacturedSol]

/-- Outward normal flux `(1 + x + y) ∂_x u_exact = g` along the right Neumann edge `x = 1`. -/
theorem manufacturedSol_neumannFlux_right (y : ℝ) :
    (1 + 1 + y) * deriv (fun x ↦ manufacturedSol (x, y)) 1 = neumannFluxRight y := by
  rw [(hasDerivAt_manufacturedSol_left 1 y).deriv]
  simp only [neumannFluxRight, mul_one, Real.cos_pi]; ring

/-- Outward normal flux `(1 + x + y) ∂_y u_exact = g` along the top Neumann edge `y = 1`. -/
theorem manufacturedSol_neumannFlux_top (x : ℝ) :
    (1 + x + 1) * deriv (fun y ↦ manufacturedSol (x, y)) 1 = neumannFluxTop x := by
  rw [(hasDerivAt_manufacturedSol_right x 1).deriv]
  simp only [neumannFluxTop, mul_one, Real.cos_pi]; ring

/-- Outward normal flux identity on `x = 1` expressed via `ellipticWeight` and `neumannFlux`. -/
theorem manufacturedSol_outward_flux_right (y : ℝ) :
    ellipticWeight (1, y) * partialX manufacturedSol (1, y) = neumannFlux (1, y) := by
  simpa [ellipticWeight, partialX] using manufacturedSol_neumannFlux_right y

/-- Outward normal flux identity on `y = 1` expressed via `ellipticWeight` and `neumannFlux`. -/
theorem manufacturedSol_outward_flux_top (x : ℝ) :
    ellipticWeight (x, 1) * partialY manufacturedSol (x, 1) = neumannFlux (x, 1) := by
  simpa [ellipticWeight, partialY] using manufacturedSol_neumannFlux_top x

private theorem hasDerivAt_weighted_partialX_manufacturedSol (x y : ℝ) :
    HasDerivAt (fun x' ↦ (1 + x' + y) * deriv (fun x'' ↦ manufacturedSol (x'', y)) x')
      (Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * y) -
        Real.pi ^ 2 * (1 + x + y) * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)) x := by
  have hfun : (fun x' ↦ (1 + x' + y) * deriv (fun x'' ↦ manufacturedSol (x'', y)) x') =
      fun x' ↦ (1 + x' + y) * (Real.pi * Real.cos (Real.pi * x') * Real.sin (Real.pi * y)) :=
    funext fun x' ↦ by rw [(hasDerivAt_manufacturedSol_left x' y).deriv]
  rw [hfun]
  have hw : HasDerivAt (fun x' ↦ 1 + x' + y) 1 x :=
    (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
      (hasDerivAt_const x y)).congr_deriv (by ring)
  have hcos : HasDerivAt
      (fun x' ↦ Real.pi * Real.cos (Real.pi * x') * Real.sin (Real.pi * y))
      (Real.pi * (-Real.pi * Real.sin (Real.pi * x)) * Real.sin (Real.pi * y)) x :=
    ((hasDerivAt_cos_const_mul Real.pi x).const_mul Real.pi).mul_const (Real.sin (Real.pi * y))
  exact (hw.mul hcos).congr_deriv (by ring)

private theorem hasDerivAt_weighted_partialY_manufacturedSol (x y : ℝ) :
    HasDerivAt (fun y' ↦ (1 + x + y') * deriv (fun y'' ↦ manufacturedSol (x, y'')) y')
      (Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * y) -
        Real.pi ^ 2 * (1 + x + y) * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)) y := by
  have hfun : (fun y' ↦ (1 + x + y') * deriv (fun y'' ↦ manufacturedSol (x, y'')) y') =
      fun y' ↦ (1 + x + y') * (Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * y')) :=
    funext fun y' ↦ by rw [(hasDerivAt_manufacturedSol_right x y').deriv]
  rw [hfun]
  have hw : HasDerivAt (fun y' ↦ 1 + x + y') 1 y :=
    ((hasDerivAt_const y (1 + x)).add (hasDerivAt_id y)).congr_deriv (by ring)
  have hcos : HasDerivAt
      (fun y' ↦ Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * y'))
      ((Real.pi * Real.sin (Real.pi * x)) * (-Real.pi * Real.sin (Real.pi * y))) y :=
    (hasDerivAt_cos_const_mul Real.pi y).const_mul (Real.pi * Real.sin (Real.pi * x))
  exact (hw.mul hcos).congr_deriv (by ring)

/-- Strong-form elliptic PDE `-∇ · ((1 + x + y) ∇u_exact) + u_exact = f` satisfied everywhere on
`ℝ × ℝ` (and in particular in `Ω = (0, 1)²`). -/
theorem manufacturedSol_strong_elliptic_pde (p : ℝ × ℝ) :
    -deriv (fun x ↦ (1 + x + p.2) * deriv (fun x' ↦ manufacturedSol (x', p.2)) x) p.1 -
        deriv (fun y ↦ (1 + p.1 + y) * deriv (fun y' ↦ manufacturedSol (p.1, y')) y) p.2 +
        manufacturedSol p =
      manufacturedSource p := by
  rw [(hasDerivAt_weighted_partialX_manufacturedSol p.1 p.2).deriv,
    (hasDerivAt_weighted_partialY_manufacturedSol p.1 p.2).deriv,
    manufacturedSol_def, manufacturedSource_def]
  ring

/-- Because of the spatially varying coefficient `1 + x + y`, `u_exact` is not an eigenfunction of
the strong elliptic operator `-∇ · ((1 + x + y) ∇u) + u` on `Ω = (0, 1)²`. -/
theorem manufacturedSol_not_eigenfunction_of_variableWeight :
    ¬ ∃ c : ℝ, ∀ p ∈ unitSquareOpen, manufacturedSource p = c * manufacturedSol p := by
  rintro ⟨c, hc⟩
  have hp1 : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquareOpen := by simp; norm_num
  have hp2 : ((1 / 4 : ℝ), (1 / 2 : ℝ)) ∈ unitSquareOpen := by simp; norm_num
  have h1 := hc _ hp1
  have h2 := hc _ hp2
  have hpi2 : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  have hpi4 : Real.pi * (1 / 4 : ℝ) = Real.pi / 4 := by ring
  rw [manufacturedSource_def, manufacturedSol_def] at h1 h2
  simp only [hpi2, hpi4, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi_div_four,
    Real.cos_pi_div_four] at h1 h2
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hc_val : c = 4 * Real.pi ^ 2 + 1 := by linarith
  rw [hc_val] at h2
  have h2' : Real.pi * (Real.pi / 2 + 1) * (Real.sqrt 2 / 2) = 0 := by linarith
  have hpos : 0 < Real.pi * (Real.pi / 2 + 1) * (Real.sqrt 2 / 2) := by positivity [Real.pi_pos]
  linarith

/-! ### Elliptic energy functional, weak variational problem, and exact global optimality -/

/-- Symmetric variable-coefficient elliptic bilinear form
`a(u, w) = ∫_0^1 ∫_0^1 ((1 + x + y) ∇u · ∇w + u w) dy dx`. -/
def ellipticBilinear (u w : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    (ellipticWeight (x, y) *
        (partialX u (x, y) * partialX w (x, y) + partialY u (x, y) * partialY w (x, y)) +
      u (x, y) * w (x, y))

/-- Defining formula for `ellipticBilinear`. -/
theorem ellipticBilinear_def (u w : ℝ × ℝ → ℝ) :
    ellipticBilinear u w =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (ellipticWeight (x, y) *
            (partialX u (x, y) * partialX w (x, y) + partialY u (x, y) * partialY w (x, y)) +
          u (x, y) * w (x, y)) := by rfl

/-- Symmetry `a(u, w) = a(w, u)` of the elliptic bilinear form. -/
theorem ellipticBilinear_comm (u w : ℝ × ℝ → ℝ) :
    ellipticBilinear u w = ellipticBilinear w u := by
  rw [ellipticBilinear_def, ellipticBilinear_def]
  exact intervalIntegral.integral_congr fun x _ ↦
    intervalIntegral.integral_congr fun y _ ↦ by ring

/-- Linear load functional `ℓ(w) = ∫_Ω f w dx dy + ∫_{Γ_N} g w ds` combining the volume source
integral and the right and top Neumann edge integrals. -/
def ellipticLoad (w : ℝ × ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, manufacturedSource (x, y) * w (x, y)) +
    (∫ y in (0 : ℝ)..1, neumannFluxRight y * w (1, y)) +
    (∫ x in (0 : ℝ)..1, neumannFluxTop x * w (x, 1))

/-- Defining formula for `ellipticLoad`. -/
theorem ellipticLoad_def (w : ℝ × ℝ → ℝ) :
    ellipticLoad w =
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, manufacturedSource (x, y) * w (x, y)) +
        (∫ y in (0 : ℝ)..1, neumannFluxRight y * w (1, y)) +
        (∫ x in (0 : ℝ)..1, neumannFluxTop x * w (x, 1)) := by rfl

/-- Equivalence of `ellipticLoad` with boundary integrals written via `neumannFlux` on `Γ_N`. -/
theorem ellipticLoad_eq_neumannFlux (w : ℝ × ℝ → ℝ) :
    ellipticLoad w =
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, manufacturedSource (x, y) * w (x, y)) +
        (∫ y in (0 : ℝ)..1, neumannFlux (1, y) * w (1, y)) +
        (∫ x in (0 : ℝ)..1, neumannFlux (x, 1) * w (x, 1)) := by
  simp [ellipticLoad_def]

/-- Elliptic energy objective functional
`J(v) = (1 / 2) ∫_Ω ((1 + x + y) |∇v|² + v²) dx dy - ∫_Ω f v dx dy - ∫_{Γ_N} g v ds`. -/
def ellipticEnergy (v : ℝ × ℝ → ℝ) : ℝ :=
  (1 / 2) * ellipticBilinear v v - ellipticLoad v

/-- Defining formula for `ellipticEnergy`. -/
theorem ellipticEnergy_def (v : ℝ × ℝ → ℝ) :
    ellipticEnergy v = (1 / 2) * ellipticBilinear v v - ellipticLoad v := by rfl

/-- Squared-gradient expansion of `ellipticEnergy` matching Display L1243 of the paper. -/
theorem ellipticEnergy_eq (v : ℝ × ℝ → ℝ) :
    ellipticEnergy v =
      (1 / 2) * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          ((1 + x + y) * (partialX v (x, y) ^ 2 + partialY v (x, y) ^ 2) + v (x, y) ^ 2)) -
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, manufacturedSource (x, y) * v (x, y)) -
        (∫ y in (0 : ℝ)..1, neumannFluxRight y * v (1, y)) -
        (∫ x in (0 : ℝ)..1, neumannFluxTop x * v (x, 1)) := by
  simp only [ellipticEnergy_def, ellipticBilinear_def, ellipticLoad_def, ellipticWeight_apply, sq]
  ring

private theorem integrableOn_unitSquareOpen_of_continuous {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    IntegrableOn F unitSquareOpen volume :=
  (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    unitSquareOpen_subset_unitSquareClosed

private theorem setIntegral_unitSquareOpen_eq_iterated {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    (∫ p in unitSquareOpen, F p) = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (x, y) := by
  have hInt : IntegrableOn F (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
    simpa [Measure.volume_eq_prod, unitSquareOpen_def] using
      integrableOn_unitSquareOpen_of_continuous hF
  rw [unitSquareOpen_def, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod F hInt]
  simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

private theorem iterated_intervalIntegral_swap {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (x, y)) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F (x, y) := by
  have h1 := setIntegral_unitSquareOpen_eq_iterated hF
  have h2 := setIntegral_unitSquareOpen_eq_iterated (hF.comp continuous_swap)
  have hswap : (∫ z in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, F z.swap ∂volume.prod volume) =
      ∫ z in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, F z ∂volume.prod volume :=
    MeasureTheory.setIntegral_prod_swap (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1) F
  rw [← h1]
  simpa [Measure.volume_eq_prod, unitSquareOpen_def, Prod.swap] using hswap.symm.trans h2

private theorem continuous_param_intervalIntegral {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (a b : ℝ) : Continuous fun x ↦ ∫ y in a..b, F (x, y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y ↦ F (x, y)) hF a b

private theorem iterated_integral_add {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (F (x, y) + G (x, y))) =
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (x, y)) +
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, G (x, y) := by
  have h (x : ℝ) : (∫ y in (0 : ℝ)..1, (F (x, y) + G (x, y))) =
      (∫ y in (0 : ℝ)..1, F (x, y)) + ∫ y in (0 : ℝ)..1, G (x, y) :=
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun y ↦ F (x, y)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun y ↦ G (x, y)).intervalIntegrable 0 1)
  simp_rw [h]
  exact intervalIntegral.integral_add
    ((continuous_param_intervalIntegral hF 0 1).intervalIntegrable 0 1)
    ((continuous_param_intervalIntegral hG 0 1).intervalIntegrable 0 1)

private theorem iterated_integral_sub {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (F (x, y) - G (x, y))) =
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (x, y)) -
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, G (x, y) := by
  have h (x : ℝ) : (∫ y in (0 : ℝ)..1, (F (x, y) - G (x, y))) =
      (∫ y in (0 : ℝ)..1, F (x, y)) - ∫ y in (0 : ℝ)..1, G (x, y) :=
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y ↦ F (x, y)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun y ↦ G (x, y)).intervalIntegrable 0 1)
  simp_rw [h]
  exact intervalIntegral.integral_sub
    ((continuous_param_intervalIntegral hF 0 1).intervalIntegrable 0 1)
    ((continuous_param_intervalIntegral hG 0 1).intervalIntegrable 0 1)

private theorem continuous_bilinearIntegrand {u w : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w) :
    Continuous (fun p : ℝ × ℝ ↦
      ellipticWeight p * (partialX u p * partialX w p + partialY u p * partialY w p) +
        u p * w p) :=
  ((contDiff_ellipticWeight (n := 0)).continuous.mul
    (((continuous_partialX hu).mul (continuous_partialX hw)).add
      ((continuous_partialY hu).mul (continuous_partialY hw)))).add
    (hu.continuous.mul hw.continuous)

/-- Representation of `ellipticBilinear u w` as a genuine 2D Lebesgue set integral over
`Ω = (0, 1)²` for `C¹` functions `u, w`. -/
theorem ellipticBilinear_eq_setIntegral {u w : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w) :
    ellipticBilinear u w =
      ∫ p in unitSquareOpen,
        (ellipticWeight p * (partialX u p * partialX w p + partialY u p * partialY w p) +
          u p * w p) :=
  (setIntegral_unitSquareOpen_eq_iterated (continuous_bilinearIntegrand hu hw)).symm

/-- Representation of the volume term of `ellipticLoad w` as a 2D Lebesgue set integral over
`Ω = (0, 1)²` for continuous `w`. -/
theorem ellipticLoad_eq_setIntegral {w : ℝ × ℝ → ℝ} (hw : Continuous w) :
    ellipticLoad w =
      (∫ p in unitSquareOpen, manufacturedSource p * w p) +
        (∫ y in (0 : ℝ)..1, neumannFluxRight y * w (1, y)) +
        (∫ x in (0 : ℝ)..1, neumannFluxTop x * w (x, 1)) := by
  have hvol := setIntegral_unitSquareOpen_eq_iterated (F := fun p ↦ manufacturedSource p * w p)
    ((contDiff_manufacturedSource (n := 0)).continuous.mul hw)
  rw [ellipticLoad_def, ← hvol]

/-- Admissible smooth test space `{w ∈ C¹(ℝ²) : w = 0 on Γ_D}` for the mixed boundary problem. -/
def IsAdmissibleEllipticTest (w : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 w ∧ ∀ p ∈ dirichletBoundary, w p = 0

/-- Unfolding characterization of `IsAdmissibleEllipticTest`. -/
@[simp]
theorem isAdmissibleEllipticTest_iff {w : ℝ × ℝ → ℝ} :
    IsAdmissibleEllipticTest w ↔ ContDiff ℝ 1 w ∧ ∀ p ∈ dirichletBoundary, w p = 0 := by rfl

/-- The zero function is an admissible elliptic test function. -/
theorem isAdmissibleEllipticTest_zero : IsAdmissibleEllipticTest 0 :=
  ⟨contDiff_const, fun _ _ ↦ rfl⟩

/-- Closure of `IsAdmissibleEllipticTest` under addition. -/
theorem IsAdmissibleEllipticTest.add {u w : ℝ × ℝ → ℝ}
    (hu : IsAdmissibleEllipticTest u) (hw : IsAdmissibleEllipticTest w) :
    IsAdmissibleEllipticTest (u + w) :=
  ⟨hu.1.add hw.1, fun p hp ↦ by simp [hu.2 p hp, hw.2 p hp]⟩

/-- Closure of `IsAdmissibleEllipticTest` under subtraction. -/
theorem IsAdmissibleEllipticTest.sub {u w : ℝ × ℝ → ℝ}
    (hu : IsAdmissibleEllipticTest u) (hw : IsAdmissibleEllipticTest w) :
    IsAdmissibleEllipticTest (u - w) :=
  ⟨hu.1.sub hw.1, fun p hp ↦ by simp [hu.2 p hp, hw.2 p hp]⟩

/-- Closure of `IsAdmissibleEllipticTest` under scalar multiplication. -/
theorem IsAdmissibleEllipticTest.smul (c : ℝ) {w : ℝ × ℝ → ℝ}
    (hw : IsAdmissibleEllipticTest w) :
    IsAdmissibleEllipticTest (c • w) :=
  ⟨contDiff_const.smul hw.1, fun p hp ↦ by simp [hw.2 p hp]⟩

/-- The manufactured analytical solution `u_exact` belongs to the admissible elliptic space. -/
theorem isAdmissibleEllipticTest_manufacturedSol :
    IsAdmissibleEllipticTest manufacturedSol :=
  ⟨contDiff_manufacturedSol, manufacturedSol_eq_zero_on_dirichletBoundary⟩

private theorem ibp_manufacturedSol_x {w : ℝ × ℝ → ℝ} (hw : IsAdmissibleEllipticTest w)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, (1 + x + y) * partialX manufacturedSol (x, y) * partialX w (x, y)) =
      neumannFluxRight y * w (1, y) - ∫ x in (0 : ℝ)..1,
        deriv (fun x' ↦ (1 + x' + y) * deriv (fun x'' ↦ manufacturedSol (x'', y)) x') x *
          w (x, y) := by
  have hw_cont : Continuous w := hw.1.continuous
  let DX : ℝ → ℝ :=
    fun x ↦ deriv (fun x' ↦ (1 + x' + y) * deriv (fun x'' ↦ manufacturedSol (x'', y)) x') x
  have hDX_eq : ∀ x, DX x = Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * y) -
      Real.pi ^ 2 * (1 + x + y) * Real.sin (Real.pi * x) * Real.sin (Real.pi * y) :=
    fun x ↦ (hasDerivAt_weighted_partialX_manufacturedSol x y).deriv
  have hprod_deriv : ∀ x,
      HasDerivAt (fun x' ↦ (1 + x' + y) * partialX manufacturedSol (x', y) * w (x', y))
        (DX x * w (x, y) + (1 + x + y) * partialX manufacturedSol (x, y) * partialX w (x, y)) x :=
    fun x ↦ by
      have h1 : HasDerivAt
          (fun x' ↦ (1 + x' + y) * partialX manufacturedSol (x', y)) (DX x) x := by
        rw [hDX_eq x]; exact hasDerivAt_weighted_partialX_manufacturedSol x y
      exact h1.mul (hasDerivAt_partialX_slice hw.1 x y)
  have hcont_DXw : Continuous (fun x ↦ DX x * w (x, y)) := by simp_rw [hDX_eq]; fun_prop
  have hcont_uxwx :
      Continuous (fun x ↦ (1 + x + y) * partialX manufacturedSol (x, y) * partialX w (x, y)) :=
    (((continuous_const.add continuous_id).add continuous_const).mul
      ((continuous_partialX contDiff_manufacturedSol).comp
        (continuous_id.prodMk continuous_const))).mul
      ((continuous_partialX hw.1).comp (continuous_id.prodMk continuous_const))
  have hftc := intervalIntegral.integral_deriv_eq_sub' (a := (0 : ℝ)) (b := 1)
    (fun x ↦ (1 + x + y) * partialX manufacturedSol (x, y) * w (x, y))
    (funext fun x ↦ (hprod_deriv x).deriv) (fun x _ ↦ (hprod_deriv x).differentiableAt)
    (hcont_DXw.add hcont_uxwx).continuousOn
  rw [intervalIntegral.integral_add (hcont_DXw.intervalIntegrable 0 1)
    (hcont_uxwx.intervalIntegrable 0 1)] at hftc
  dsimp only [DX] at hftc
  rw [hw.2 (0, y) (Or.inl ⟨rfl, hy⟩), mul_zero, sub_zero, partialX_apply,
    manufacturedSol_neumannFlux_right y] at hftc; linarith

private theorem ibp_manufacturedSol_y {w : ℝ × ℝ → ℝ} (hw : IsAdmissibleEllipticTest w)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..1, (1 + x + y) * partialY manufacturedSol (x, y) * partialY w (x, y)) =
      neumannFluxTop x * w (x, 1) - ∫ y in (0 : ℝ)..1,
        deriv (fun y' ↦ (1 + x + y') * deriv (fun y'' ↦ manufacturedSol (x, y'')) y') y *
          w (x, y) := by
  have hw_cont : Continuous w := hw.1.continuous
  let DY : ℝ → ℝ :=
    fun y ↦ deriv (fun y' ↦ (1 + x + y') * deriv (fun y'' ↦ manufacturedSol (x, y'')) y') y
  have hDY_eq : ∀ y, DY y = Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * y) -
      Real.pi ^ 2 * (1 + x + y) * Real.sin (Real.pi * x) * Real.sin (Real.pi * y) :=
    fun y ↦ (hasDerivAt_weighted_partialY_manufacturedSol x y).deriv
  have hprod_deriv : ∀ y,
      HasDerivAt (fun y' ↦ (1 + x + y') * partialY manufacturedSol (x, y') * w (x, y'))
        (DY y * w (x, y) + (1 + x + y) * partialY manufacturedSol (x, y) * partialY w (x, y)) y :=
    fun y ↦ by
      have h1 : HasDerivAt
          (fun y' ↦ (1 + x + y') * partialY manufacturedSol (x, y')) (DY y) y := by
        rw [hDY_eq y]; exact hasDerivAt_weighted_partialY_manufacturedSol x y
      exact h1.mul (hasDerivAt_partialY_slice hw.1 x y)
  have hcont_DYw : Continuous (fun y ↦ DY y * w (x, y)) := by simp_rw [hDY_eq]; fun_prop
  have hcont_uywy :
      Continuous (fun y ↦ (1 + x + y) * partialY manufacturedSol (x, y) * partialY w (x, y)) :=
    ((continuous_const.add continuous_id).mul
      ((continuous_partialY contDiff_manufacturedSol).comp
        (continuous_const.prodMk continuous_id))).mul
      ((continuous_partialY hw.1).comp (continuous_const.prodMk continuous_id))
  have hftc := intervalIntegral.integral_deriv_eq_sub' (a := (0 : ℝ)) (b := 1)
    (fun y ↦ (1 + x + y) * partialY manufacturedSol (x, y) * w (x, y))
    (funext fun y ↦ (hprod_deriv y).deriv) (fun y _ ↦ (hprod_deriv y).differentiableAt)
    (hcont_DYw.add hcont_uywy).continuousOn
  rw [intervalIntegral.integral_add (hcont_DYw.intervalIntegrable 0 1)
    (hcont_uywy.intervalIntegrable 0 1)] at hftc
  dsimp only [DY] at hftc
  rw [hw.2 (x, 0) (Or.inr ⟨hx, rfl⟩), mul_zero, sub_zero, partialY_apply,
    manufacturedSol_neumannFlux_top x] at hftc; linarith

/-- **Weak variational equation** (`main.tex` L1247): for every admissible test function
`w ∈ {v ∈ C¹ : v = 0 on Γ_D}`, 2D integration by parts yields `a(u_exact, w) = ℓ(w)`. -/
theorem ellipticBilinear_manufacturedSol_eq_load {w : ℝ × ℝ → ℝ}
    (hw : IsAdmissibleEllipticTest w) :
    ellipticBilinear manufacturedSol w = ellipticLoad w := by
  have hcont_w : Continuous w := hw.1.continuous
  let FX : ℝ × ℝ → ℝ := fun p ↦ (1 + p.1 + p.2) * partialX manufacturedSol p * partialX w p
  let FY : ℝ × ℝ → ℝ := fun p ↦ (1 + p.1 + p.2) * partialY manufacturedSol p * partialY w p
  let FU : ℝ × ℝ → ℝ := fun p ↦ manufacturedSol p * w p
  let GX : ℝ × ℝ → ℝ := fun p ↦
    deriv (fun x' ↦ (1 + x' + p.2) * deriv (fun x'' ↦ manufacturedSol (x'', p.2)) x') p.1 * w p
  let GY : ℝ × ℝ → ℝ := fun p ↦
    deriv (fun y' ↦ (1 + p.1 + y') * deriv (fun y'' ↦ manufacturedSol (p.1, y'')) y') p.2 * w p
  have hFX_cont : Continuous FX :=
    (((continuous_const.add continuous_fst).add continuous_snd).mul
      (continuous_partialX contDiff_manufacturedSol)).mul (continuous_partialX hw.1)
  have hFY_cont : Continuous FY :=
    (((continuous_const.add continuous_fst).add continuous_snd).mul
      (continuous_partialY contDiff_manufacturedSol)).mul (continuous_partialY hw.1)
  have hFU_cont : Continuous FU := (contDiff_manufacturedSol (n := 0)).continuous.mul hcont_w
  have hGX_cont : Continuous GX := by
    rw [show GX = fun p ↦ (Real.pi * Real.cos (Real.pi * p.1) * Real.sin (Real.pi * p.2) -
        Real.pi ^ 2 * (1 + p.1 + p.2) * Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2)) * w p
      from funext fun p ↦ by
        dsimp only [GX]; rw [(hasDerivAt_weighted_partialX_manufacturedSol p.1 p.2).deriv]]
    fun_prop
  have hGY_cont : Continuous GY := by
    rw [show GY = fun p ↦ (Real.pi * Real.sin (Real.pi * p.1) * Real.cos (Real.pi * p.2) -
        Real.pi ^ 2 * (1 + p.1 + p.2) * Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2)) * w p
      from funext fun p ↦ by
        dsimp only [GY]; rw [(hasDerivAt_weighted_partialY_manufacturedSol p.1 p.2).deriv]]
    fun_prop
  have hsplit : ellipticBilinear manufacturedSol w =
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, FX (x, y)) +
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, FY (x, y)) +
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, FU (x, y)) := by
    rw [ellipticBilinear_def]
    simp_rw [show ∀ x y, ellipticWeight (x, y) *
          (partialX manufacturedSol (x, y) * partialX w (x, y) +
            partialY manufacturedSol (x, y) * partialY w (x, y)) +
        manufacturedSol (x, y) * w (x, y) = (FX (x, y) + FY (x, y)) + FU (x, y) from
      fun _ _ ↦ by simp only [FX, FY, FU, ellipticWeight_apply]; ring]
    rw [iterated_integral_add (F := fun p ↦ FX p + FY p) (hFX_cont.add hFY_cont) hFU_cont,
      iterated_integral_add hFX_cont hFY_cont]
  have hX_eval : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, FX (x, y)) =
      (∫ y in (0 : ℝ)..1, neumannFluxRight y * w (1, y)) -
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, GX (x, y) := by
    rw [iterated_intervalIntegral_swap hFX_cont, iterated_intervalIntegral_swap hGX_cont,
      intervalIntegral.integral_congr fun y hy ↦
        ibp_manufacturedSol_x hw (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hy)]
    have hc1 : Continuous (fun y ↦ neumannFluxRight y * w (1, y)) := by
      simp only [neumannFluxRight_def]; fun_prop
    exact intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1)
      ((continuous_param_intervalIntegral
        (hGX_cont.comp continuous_swap) 0 1).intervalIntegrable 0 1)
  have hY_eval : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, FY (x, y)) =
      (∫ x in (0 : ℝ)..1, neumannFluxTop x * w (x, 1)) -
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, GY (x, y) := by
    rw [intervalIntegral.integral_congr fun x hx ↦
      ibp_manufacturedSol_y hw (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hx)]
    have hc1 : Continuous (fun x ↦ neumannFluxTop x * w (x, 1)) := by
      simp only [neumannFluxTop_def]; fun_prop
    exact intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1)
      ((continuous_param_intervalIntegral hGY_cont 0 1).intervalIntegrable 0 1)
  have hvol : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, manufacturedSource (x, y) * w (x, y)) =
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, FU (x, y)) -
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, GX (x, y)) -
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, GY (x, y)) := by
    have hpde : ∀ x y, manufacturedSource (x, y) * w (x, y) =
        (FU (x, y) - GX (x, y)) - GY (x, y) := fun x y ↦ by
      have h := congrArg (· * w (x, y)) (manufacturedSol_strong_elliptic_pde (x, y))
      simp only [FU, GX, GY]; linarith
    simp_rw [hpde]
    rw [iterated_integral_sub (F := fun p ↦ FU p - GX p) (hFU_cont.sub hGX_cont) hGY_cont,
      iterated_integral_sub hFU_cont hGX_cont]
  rw [hsplit, hX_eval, hY_eval, ellipticLoad_def, hvol]; ring

private theorem partialX_sub {u v : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (p : ℝ × ℝ) : partialX (v - u) p = partialX v p - partialX u p :=
  ((hasDerivAt_partialX_slice hv p.1 p.2).sub (hasDerivAt_partialX_slice hu p.1 p.2)).deriv

private theorem partialY_sub {u v : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (p : ℝ × ℝ) : partialY (v - u) p = partialY v p - partialY u p :=
  ((hasDerivAt_partialY_slice hv p.1 p.2).sub (hasDerivAt_partialY_slice hu p.1 p.2)).deriv

private theorem ellipticBilinear_sub_right {u v w : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) :
    ellipticBilinear u (v - w) = ellipticBilinear u v - ellipticBilinear u w := by
  let F1 := fun p : ℝ × ℝ ↦
    ellipticWeight p * (partialX u p * partialX v p + partialY u p * partialY v p) + u p * v p
  let F2 := fun p : ℝ × ℝ ↦
    ellipticWeight p * (partialX u p * partialX w p + partialY u p * partialY w p) + u p * w p
  rw [ellipticBilinear_def, ellipticBilinear_def, ellipticBilinear_def]
  simp_rw [show ∀ x y, ellipticWeight (x, y) *
        (partialX u (x, y) * partialX (v - w) (x, y) +
          partialY u (x, y) * partialY (v - w) (x, y)) + u (x, y) * (v - w) (x, y) =
      F1 (x, y) - F2 (x, y) from fun x y ↦ by
    rw [partialX_sub hw hv (x, y), partialY_sub hw hv (x, y)]
    simp only [F1, F2, Pi.sub_apply]; ring]
  exact iterated_integral_sub (continuous_bilinearIntegrand hu hv)
    (continuous_bilinearIntegrand hu hw)

private theorem ellipticBilinear_sub_self {u v : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ellipticBilinear (v - u) (v - u) =
      ellipticBilinear v v - 2 * ellipticBilinear u v + ellipticBilinear u u := by
  have hvu : ContDiff ℝ 1 (v - u) := hv.sub hu
  rw [ellipticBilinear_sub_right hvu hv hu,
    ellipticBilinear_comm (v - u) v, ellipticBilinear_sub_right hv hv hu,
    ellipticBilinear_comm (v - u) u, ellipticBilinear_sub_right hu hv hu,
    ellipticBilinear_comm v u]
  ring

private theorem ellipticLoad_sub {u v : ℝ × ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    ellipticLoad (v - u) = ellipticLoad v - ellipticLoad u := by
  have hS : Continuous manufacturedSource := (contDiff_manufacturedSource (n := 0)).continuous
  have hvol : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        manufacturedSource (x, y) * (v - u) (x, y)) =
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, manufacturedSource (x, y) * v (x, y)) -
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, manufacturedSource (x, y) * u (x, y) := by
    simp_rw [show ∀ x y, manufacturedSource (x, y) * (v - u) (x, y) =
        manufacturedSource (x, y) * v (x, y) - manufacturedSource (x, y) * u (x, y) from
      fun _ _ ↦ by simp only [Pi.sub_apply]; ring]
    exact iterated_integral_sub (hS.mul hv) (hS.mul hu)
  have hcR : Continuous neumannFluxRight := by rw [funext neumannFluxRight_def]; fun_prop
  have hcT : Continuous neumannFluxTop := by rw [funext neumannFluxTop_def]; fun_prop
  have hR : (∫ y in (0 : ℝ)..1, neumannFluxRight y * (v - u) (1, y)) =
      (∫ y in (0 : ℝ)..1, neumannFluxRight y * v (1, y)) -
        ∫ y in (0 : ℝ)..1, neumannFluxRight y * u (1, y) := by
    simp_rw [show ∀ y, neumannFluxRight y * (v - u) (1, y) =
        neumannFluxRight y * v (1, y) - neumannFluxRight y * u (1, y) from
      fun _ ↦ by simp only [Pi.sub_apply]; ring]
    exact intervalIntegral.integral_sub
      ((hcR.mul (hv.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1)
      ((hcR.mul (hu.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1)
  have hT : (∫ x in (0 : ℝ)..1, neumannFluxTop x * (v - u) (x, 1)) =
      (∫ x in (0 : ℝ)..1, neumannFluxTop x * v (x, 1)) -
        ∫ x in (0 : ℝ)..1, neumannFluxTop x * u (x, 1) := by
    simp_rw [show ∀ x, neumannFluxTop x * (v - u) (x, 1) =
        neumannFluxTop x * v (x, 1) - neumannFluxTop x * u (x, 1) from
      fun _ ↦ by simp only [Pi.sub_apply]; ring]
    exact intervalIntegral.integral_sub
      ((hcT.mul (hv.comp (continuous_id.prodMk continuous_const))).intervalIntegrable 0 1)
      ((hcT.mul (hu.comp (continuous_id.prodMk continuous_const))).intervalIntegrable 0 1)
  rw [ellipticLoad_def, ellipticLoad_def, ellipticLoad_def, hvol, hR, hT]
  ring

/-- Coercivity lower bound `a(w, w) ≥ ∫_0^1 ∫_0^1 (|∇w|² + w²) dy dx` for `C¹` functions `w`. -/
theorem ellipticBilinear_self_ge_h1NormSq {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (partialX w (x, y) ^ 2 + partialY w (x, y) ^ 2 + w (x, y) ^ 2)) ≤
      ellipticBilinear w w := by
  let F1 := fun p : ℝ × ℝ ↦ partialX w p ^ 2 + partialY w p ^ 2 + w p ^ 2
  let F2 := fun p : ℝ × ℝ ↦
    ellipticWeight p * (partialX w p * partialX w p + partialY w p * partialY w p) + w p * w p
  have hF1 : Continuous F1 :=
    (((continuous_partialX hw).pow 2).add ((continuous_partialY hw).pow 2)).add
      (hw.continuous.pow 2)
  have hF2 : Continuous F2 := continuous_bilinearIntegrand hw hw
  rw [ellipticBilinear_def]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_param_intervalIntegral hF1 0 1).intervalIntegrable 0 1)
    ((continuous_param_intervalIntegral hF2 0 1).intervalIntegrable 0 1)
    fun x hx ↦ intervalIntegral.integral_mono_on zero_le_one
      ((hF1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      ((hF2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      fun y hy ↦ ?_
  have hw_ge : 1 ≤ ellipticWeight (x, y) := one_le_ellipticWeight ⟨hx, hy⟩
  have hgrad_nn : 0 ≤ partialX w (x, y) ^ 2 + partialY w (x, y) ^ 2 := by positivity
  simp only [sq] at hgrad_nn ⊢; nlinarith

/-- Nonnegativity `0 ≤ a(w, w)` of the elliptic bilinear form on `[0, 1]²`. -/
theorem ellipticBilinear_self_nonneg (w : ℝ × ℝ → ℝ) : 0 ≤ ellipticBilinear w w := by
  rw [ellipticBilinear_def]
  refine intervalIntegral.integral_nonneg zero_le_one fun x hx ↦
    intervalIntegral.integral_nonneg zero_le_one fun y hy ↦ ?_
  have hw_nn : 0 ≤ ellipticWeight (x, y) := (ellipticWeight_pos ⟨hx, hy⟩).le
  have hgx : 0 ≤ partialX w (x, y) * partialX w (x, y) := mul_self_nonneg _
  have hgy : 0 ≤ partialY w (x, y) * partialY w (x, y) := mul_self_nonneg _
  have hww : 0 ≤ w (x, y) * w (x, y) := mul_self_nonneg _
  positivity

/-- **Exact quadratic excess energy identity**: for every admissible `v`,
`J(v) - J(u_exact) = (1 / 2) a(v - u_exact, v - u_exact)`. -/
theorem ellipticEnergy_sub_manufacturedSol {v : ℝ × ℝ → ℝ} (hv : IsAdmissibleEllipticTest v) :
    ellipticEnergy v - ellipticEnergy manufacturedSol =
      (1 / 2) * ellipticBilinear (v - manufacturedSol) (v - manufacturedSol) := by
  have hu : IsAdmissibleEllipticTest manufacturedSol := isAdmissibleEllipticTest_manufacturedSol
  have hweak := ellipticBilinear_manufacturedSol_eq_load (hv.sub hu)
  rw [ellipticLoad_sub hu.1.continuous hv.1.continuous,
    ellipticBilinear_sub_right hu.1 hv.1 hu.1] at hweak
  rw [ellipticEnergy_def, ellipticEnergy_def, ellipticBilinear_sub_self hu.1 hv.1]; linarith

/-- **Global optimality** (`main.tex` L1282): `u_exact` globally minimizes `J` over all admissible
test functions `v`. -/
theorem ellipticEnergy_manufacturedSol_le {v : ℝ × ℝ → ℝ} (hv : IsAdmissibleEllipticTest v) :
    ellipticEnergy manufacturedSol ≤ ellipticEnergy v := by
  linarith [ellipticEnergy_sub_manufacturedSol hv,
    ellipticBilinear_self_nonneg (v - manufacturedSol)]

private theorem eq_zero_on_unitSquareClosed_of_iterated_integral_eq_zero
    {F : ℝ × ℝ → ℝ} (hF : Continuous F) (hnn : ∀ p ∈ unitSquareClosed, 0 ≤ F p)
    (hint0 : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (x, y)) = 0) :
    ∀ p ∈ unitSquareClosed, F p = 0 := by
  have hset0 : (∫ p in unitSquareOpen, F p) = 0 := by
    rw [setIntegral_unitSquareOpen_eq_iterated hF, hint0]
  have hae_nn : 0 ≤ᵐ[volume.restrict unitSquareOpen] F :=
    ae_restrict_of_forall_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet
      fun p hp ↦ hnn p (unitSquareOpen_subset_unitSquareClosed hp)
  have hae_zero : F =ᵐ[volume.restrict unitSquareOpen] 0 :=
    (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae hae_nn
      (integrableOn_unitSquareOpen_of_continuous hF)).mp hset0
  have heq_open : Set.EqOn F 0 unitSquareOpen :=
    volume.eqOn_open_of_ae_eq hae_zero (isOpen_Ioo.prod isOpen_Ioo) hF.continuousOn
      continuousOn_const
  have heq_closed : Set.EqOn F 0 unitSquareClosed := by
    rw [← closure_unitSquareOpen]; exact heq_open.closure hF continuous_const
  exact fun p hp ↦ heq_closed hp

/-- **Strict uniqueness on `[0, 1]²`**: an admissible `v` attains the minimum energy
`J(v) = J(u_exact)` if and only if `v = u_exact` everywhere on `[0, 1]²`. -/
theorem ellipticEnergy_eq_manufacturedSol_iff {v : ℝ × ℝ → ℝ} (hv : IsAdmissibleEllipticTest v) :
    ellipticEnergy v = ellipticEnergy manufacturedSol ↔
      ∀ p ∈ unitSquareClosed, v p = manufacturedSol p := by
  have hu : IsAdmissibleEllipticTest manufacturedSol := isAdmissibleEllipticTest_manufacturedSol
  let e := v - manufacturedSol
  have he : ContDiff ℝ 1 e := hv.1.sub hu.1
  constructor
  · intro heq
    have hexcess := ellipticEnergy_sub_manufacturedSol hv
    rw [heq, sub_self] at hexcess
    have hbil0 : ellipticBilinear e e = 0 := by linarith
    let F := fun p : ℝ × ℝ ↦
      ellipticWeight p * (partialX e p * partialX e p + partialY e p * partialY e p) + e p * e p
    have hF_nn : ∀ p ∈ unitSquareClosed, 0 ≤ F p := fun p hp ↦
      add_nonneg (mul_nonneg (ellipticWeight_pos hp).le
        (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))) (mul_self_nonneg _)
    have hF_zero := eq_zero_on_unitSquareClosed_of_iterated_integral_eq_zero
      (continuous_bilinearIntegrand he he) hF_nn hbil0
    intro p hp
    have hFp := hF_zero p hp
    have hwgrad_nn :
        0 ≤ ellipticWeight p * (partialX e p * partialX e p + partialY e p * partialY e p) :=
      mul_nonneg (ellipticWeight_pos hp).le (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    have he0 : e p = 0 := mul_self_eq_zero.mp (by linarith [mul_self_nonneg (e p)])
    exact sub_eq_zero.mp he0
  · intro heq_on
    have he_open : ∀ p ∈ unitSquareOpen, e p = 0 := fun p hp ↦
      sub_eq_zero.mpr (heq_on p (unitSquareOpen_subset_unitSquareClosed hp))
    have hpx_open : Set.EqOn (partialX e) 0 unitSquareOpen := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
      have hev : (fun x' ↦ e (x', y)) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with x' hx' using he_open (x', y) ⟨hx', hy⟩
      simpa [partialX] using hev.deriv_eq
    have hpy_open : Set.EqOn (partialY e) 0 unitSquareOpen := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
      have hev : (fun y' ↦ e (x, y')) =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with y' hy' using he_open (x, y') ⟨hx, hy'⟩
      simpa [partialY] using hev.deriv_eq
    have hpx_closed : Set.EqOn (partialX e) 0 unitSquareClosed := by
      rw [← closure_unitSquareOpen]
      exact hpx_open.closure (continuous_partialX he) continuous_const
    have hpy_closed : Set.EqOn (partialY e) 0 unitSquareClosed := by
      rw [← closure_unitSquareOpen]
      exact hpy_open.closure (continuous_partialY he) continuous_const
    have hbil0 : ellipticBilinear e e = 0 := by
      rw [ellipticBilinear_def]
      have hinner : ∀ x ∈ Set.uIcc (0 : ℝ) 1, (∫ y in (0 : ℝ)..1,
          (ellipticWeight (x, y) *
            (partialX e (x, y) * partialX e (x, y) + partialY e (x, y) * partialY e (x, y)) +
              e (x, y) * e (x, y))) = 0 := fun x hx ↦ by
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
        have hzero : ∀ y ∈ Set.uIcc (0 : ℝ) 1, ellipticWeight (x, y) *
            (partialX e (x, y) * partialX e (x, y) + partialY e (x, y) * partialY e (x, y)) +
              e (x, y) * e (x, y) = 0 := fun y hy ↦ by
          rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hy
          have hpx0 : partialX e (x, y) = 0 := hpx_closed ⟨hx, hy⟩
          have hpy0 : partialY e (x, y) = 0 := hpy_closed ⟨hx, hy⟩
          have he0 : e (x, y) = 0 := sub_eq_zero.mpr (heq_on (x, y) ⟨hx, hy⟩)
          rw [hpx0, hpy0, he0]; ring
        rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
      rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_zero]
    linarith [ellipticEnergy_sub_manufacturedSol hv]

/-! ### Half-period 2D Fourier sine Galerkin basis (`M = 36`) and stiffness coupling -/

/-- Half-period 2D Fourier sine Galerkin basis
`φ_{k, l}(x, y) = sin((k + 1) (π / 2) x) sin((l + 1) (π / 2) y)` for `k, l ∈ Fin 6`
(representing mode indices `1 ≤ k, l ≤ 6`, active dimension `M = 36`). -/
def halfPeriodSineBasis (kl : Fin 6 × Fin 6) (p : ℝ × ℝ) : ℝ :=
  Real.sin ((((kl.1 : ℕ) : ℝ) + 1) * (Real.pi / 2) * p.1) *
    Real.sin ((((kl.2 : ℕ) : ℝ) + 1) * (Real.pi / 2) * p.2)

/-- Pointwise evaluation of `halfPeriodSineBasis`. -/
@[simp]
theorem halfPeriodSineBasis_apply (kl : Fin 6 × Fin 6) (x y : ℝ) :
    halfPeriodSineBasis kl (x, y) =
      Real.sin ((((kl.1 : ℕ) : ℝ) + 1) * (Real.pi / 2) * x) *
        Real.sin ((((kl.2 : ℕ) : ℝ) + 1) * (Real.pi / 2) * y) := by rfl

/-- `36`-dimensional Galerkin active subspace spanned by `halfPeriodSineBasis`. -/
def ellipticGalerkinSubspace : Submodule ℝ (ℝ × ℝ → ℝ) :=
  Submodule.span ℝ (Set.range halfPeriodSineBasis)

/-- Defining formula for `ellipticGalerkinSubspace`. -/
theorem ellipticGalerkinSubspace_def :
    ellipticGalerkinSubspace = Submodule.span ℝ (Set.range halfPeriodSineBasis) := by rfl

/-- Smoothness (`C^n`) of every Galerkin mode `halfPeriodSineBasis kl`. -/
theorem contDiff_halfPeriodSineBasis (kl : Fin 6 × Fin 6) {n : WithTop ℕ∞} :
    ContDiff ℝ n (halfPeriodSineBasis kl) :=
  (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))

/-- Every half-period sine mode vanishes identically on the Dirichlet boundary `Γ_D`. -/
theorem halfPeriodSineBasis_eq_zero_on_dirichletBoundary (kl : Fin 6 × Fin 6) :
    ∀ p ∈ dirichletBoundary, halfPeriodSineBasis kl p = 0 := by
  rintro ⟨x, y⟩ (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> simp [halfPeriodSineBasis]

/-- Every half-period sine mode belongs to `IsAdmissibleEllipticTest`. -/
theorem isAdmissibleEllipticTest_halfPeriodSineBasis (kl : Fin 6 × Fin 6) :
    IsAdmissibleEllipticTest (halfPeriodSineBasis kl) :=
  ⟨contDiff_halfPeriodSineBasis kl, halfPeriodSineBasis_eq_zero_on_dirichletBoundary kl⟩

/-- Every function in `ellipticGalerkinSubspace` satisfies `IsAdmissibleEllipticTest`. -/
theorem isAdmissibleEllipticTest_of_mem_galerkinSubspace {v : ℝ × ℝ → ℝ}
    (hv : v ∈ ellipticGalerkinSubspace) :
    IsAdmissibleEllipticTest v := by
  refine Submodule.span_induction ?_ isAdmissibleEllipticTest_zero
    (fun _ _ _ _ ↦ IsAdmissibleEllipticTest.add)
    (fun c _ _ ↦ IsAdmissibleEllipticTest.smul c) hv
  rintro _ ⟨kl, rfl⟩; exact isAdmissibleEllipticTest_halfPeriodSineBasis kl

/-- Exact representation `φ_{2, 2} = u_exact` (`kl = (1, 1)` in 0-based `Fin 6 × Fin 6`),
guaranteeing strictly zero Galerkin spatial truncation error (`main.tex` L1290). -/
theorem halfPeriodSineBasis_one_one :
    halfPeriodSineBasis (⟨1, by decide⟩, ⟨1, by decide⟩) = manufacturedSol := by
  ext ⟨x, y⟩; simp only [halfPeriodSineBasis_apply, manufacturedSol_apply, Nat.cast_one]
  congr 1 <;> ring_nf

/-- Membership `u_exact ∈ ellipticGalerkinSubspace` (zero spatial approximation error). -/
theorem manufacturedSol_mem_galerkinSubspace :
    manufacturedSol ∈ ellipticGalerkinSubspace := by
  rw [← halfPeriodSineBasis_one_one]
  exact Submodule.subset_span ⟨(⟨1, by decide⟩, ⟨1, by decide⟩), rfl⟩

/-- `u_exact` is the exact global minimizer of `J` over `ellipticGalerkinSubspace`. -/
theorem manufacturedSol_is_galerkin_minimizer :
    manufacturedSol ∈ ellipticGalerkinSubspace ∧
      ∀ v ∈ ellipticGalerkinSubspace, ellipticEnergy manufacturedSol ≤ ellipticEnergy v :=
  ⟨manufacturedSol_mem_galerkinSubspace,
    fun _ hv ↦ ellipticEnergy_manufacturedSol_le
      (isAdmissibleEllipticTest_of_mem_galerkinSubspace hv)⟩

/-- First partial derivative formula for `halfPeriodSineBasis kl`. -/
theorem partialX_halfPeriodSineBasis (kl : Fin 6 × Fin 6) (p : ℝ × ℝ) :
    partialX (halfPeriodSineBasis kl) p =
      ((((kl.1 : ℕ) : ℝ) + 1) * (Real.pi / 2)) *
        Real.cos ((((kl.1 : ℕ) : ℝ) + 1) * (Real.pi / 2) * p.1) *
        Real.sin ((((kl.2 : ℕ) : ℝ) + 1) * (Real.pi / 2) * p.2) := by
  let ωx := (((kl.1 : ℕ) : ℝ) + 1) * (Real.pi / 2)
  let ωy := (((kl.2 : ℕ) : ℝ) + 1) * (Real.pi / 2)
  exact (((hasDerivAt_sin_const_mul ωx p.1).mul_const
    (Real.sin (ωy * p.2))).congr_deriv (by ring)).deriv

/-- Second partial derivative formula for `halfPeriodSineBasis kl`. -/
theorem partialY_halfPeriodSineBasis (kl : Fin 6 × Fin 6) (p : ℝ × ℝ) :
    partialY (halfPeriodSineBasis kl) p =
      ((((kl.2 : ℕ) : ℝ) + 1) * (Real.pi / 2)) *
        Real.sin ((((kl.1 : ℕ) : ℝ) + 1) * (Real.pi / 2) * p.1) *
        Real.cos ((((kl.2 : ℕ) : ℝ) + 1) * (Real.pi / 2) * p.2) := by
  let ωx := (((kl.1 : ℕ) : ℝ) + 1) * (Real.pi / 2)
  let ωy := (((kl.2 : ℕ) : ℝ) + 1) * (Real.pi / 2)
  exact (((hasDerivAt_sin_const_mul ωy p.2).const_mul
    (Real.sin (ωx * p.1))).congr_deriv (by ring)).deriv

/-- Non-vanishing outward normal derivative on the right Neumann edge `x = 1` for `k = 2, l = 2`
across `y ∈ (0, 1)`. -/
theorem deriv_halfPeriodSineBasis_right_ne_zero {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun x ↦ halfPeriodSineBasis (⟨1, by decide⟩, ⟨1, by decide⟩) (x, y)) 1 ≠ 0 := by
  change partialX (halfPeriodSineBasis (⟨1, by decide⟩, ⟨1, by decide⟩)) (1, y) ≠ 0
  rw [halfPeriodSineBasis_one_one, partialX_manufacturedSol]; simp only [mul_one, Real.cos_pi]
  have hsin : 0 < Real.sin (Real.pi * y) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy.1) (by nlinarith [Real.pi_pos, hy.2])
  exact mul_ne_zero (mul_ne_zero Real.pi_ne_zero (by norm_num)) hsin.ne'

/-- Non-vanishing outward normal derivative on the top Neumann edge `y = 1` for `k = 2, l = 2`
across `x ∈ (0, 1)`. -/
theorem deriv_halfPeriodSineBasis_top_ne_zero {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun y ↦ halfPeriodSineBasis (⟨1, by decide⟩, ⟨1, by decide⟩) (x, y)) 1 ≠ 0 := by
  change partialY (halfPeriodSineBasis (⟨1, by decide⟩, ⟨1, by decide⟩)) (x, 1) ≠ 0
  rw [halfPeriodSineBasis_one_one, partialY_manufacturedSol]; simp only [mul_one, Real.cos_pi]
  have hsin : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  exact mul_ne_zero (mul_ne_zero Real.pi_ne_zero hsin.ne') (by norm_num)

/-- Non-vanishing boundary trace on `x = 1` (`y ∈ (0, 1]`) for the odd half-period mode `(0, 0)`
(`k = 1, l = 1`), enabling non-zero boundary values on `Γ_N`. -/
theorem halfPeriodSineBasis_zero_zero_right_ne_zero {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    halfPeriodSineBasis (⟨0, by decide⟩, ⟨0, by decide⟩) (1, y) ≠ 0 := by
  simp only [halfPeriodSineBasis_apply, Nat.cast_zero, zero_add, one_mul, mul_one,
    Real.sin_pi_div_two]
  exact (Real.sin_pos_of_pos_of_lt_pi
    (by nlinarith [Real.pi_pos, hy.1]) (by nlinarith [Real.pi_pos, hy.2])).ne'

/-- Non-vanishing boundary trace on `y = 1` (`x ∈ (0, 1]`) for the odd half-period mode `(0, 0)`
(`k = 1, l = 1`). -/
theorem halfPeriodSineBasis_zero_zero_top_ne_zero {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    halfPeriodSineBasis (⟨0, by decide⟩, ⟨0, by decide⟩) (x, 1) ≠ 0 := by
  simp only [halfPeriodSineBasis_apply, Nat.cast_zero, zero_add, one_mul, mul_one,
    Real.sin_pi_div_two]
  exact (Real.sin_pos_of_pos_of_lt_pi
    (by nlinarith [Real.pi_pos, hx.1]) (by nlinarith [Real.pi_pos, hx.2])).ne'

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hj_int : IntervalIntegrable (f j) volume a b := hf j (Finset.mem_insert_self j s)
    have hs_int : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
      clear hj hj_int ih hf
      induction s using Finset.induction_on with
      | empty => simp [intervalIntegrable_const]
      | insert i t hi ihi =>
        simp_rw [Finset.sum_insert hi]
        exact (hs_int i (Finset.mem_insert_self i t)).add
          (ihi fun k hk ↦ hs_int k (Finset.mem_insert_of_mem hk))
    simp_rw [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add hj_int hsum_int, ih hs_int]

private theorem integral_halfPeriod_1d_orthogonality (k m : Fin 6) :
    (∫ x in (0 : ℝ)..2,
        Real.sin ((((k : ℕ) : ℝ) + 1) * (Real.pi / 2) * x) *
          Real.sin ((((m : ℕ) : ℝ) + 1) * (Real.pi / 2) * x)) =
      if k = m then 1 else 0 := by
  by_cases hkm : k = m
  · subst hkm; simp only [↓reduceIte]
    let ω : ℝ := (((k : ℕ) : ℝ) + 1) * (Real.pi / 2)
    have hω_ne : ω ≠ 0 := (by positivity [Real.pi_pos] : 0 < ω).ne'
    let F : ℝ → ℝ := fun x ↦ x / 2 - Real.sin (2 * ω * x) / (4 * ω)
    have hderiv : ∀ x, HasDerivAt F (Real.sin (ω * x) * Real.sin (ω * x)) x := fun x ↦ by
      refine (((hasDerivAt_id x).div_const 2).sub
        ((hasDerivAt_sin_const_mul (2 * ω) x).div_const (4 * ω))).congr_deriv ?_
      have hcos2 : Real.cos (2 * ω * x) = 1 - 2 * Real.sin (ω * x) ^ 2 := by
        rw [show 2 * ω * x = 2 * (ω * x) by ring, Real.cos_two_mul, Real.cos_sq']; ring
      rw [hcos2]; field_simp [hω_ne]; ring
    change (∫ x in (0 : ℝ)..2, Real.sin (ω * x) * Real.sin (ω * x)) = 1
    rw [intervalIntegral.integral_deriv_eq_sub' F (funext fun x ↦ (hderiv x).deriv)
      (fun x _ ↦ (hderiv x).differentiableAt) (by fun_prop)]
    have hsin2 : Real.sin (2 * ω * 2) = 0 := by
      rw [show 2 * ω * 2 = ((2 * ((k : ℕ) + 1) : ℕ) : ℝ) * Real.pi by
        simp only [ω, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]; ring]
      exact Real.sin_nat_mul_pi (2 * ((k : ℕ) + 1))
    simp [F, hsin2]
  · simp only [hkm, ↓reduceIte]
    let a : ℤ := (k : ℕ) + 1
    let b : ℤ := (m : ℕ) + 1
    have hab_ne : a ≠ b := fun heq ↦ hkm (Fin.ext (by omega))
    have hsub_ne : ((a - b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab_ne
    have hadd_ne : ((a + b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < a + b).ne'
    let ω1 : ℝ := ((a - b : ℤ) : ℝ) * (Real.pi / 2)
    let ω2 : ℝ := ((a + b : ℤ) : ℝ) * (Real.pi / 2)
    have hω1_ne : ω1 ≠ 0 := mul_ne_zero hsub_ne (div_ne_zero Real.pi_ne_zero two_ne_zero)
    have hω2_ne : ω2 ≠ 0 := mul_ne_zero hadd_ne (div_ne_zero Real.pi_ne_zero two_ne_zero)
    let G : ℝ → ℝ := fun x ↦ Real.sin (ω1 * x) / (2 * ω1) - Real.sin (ω2 * x) / (2 * ω2)
    have hderiv : ∀ x, HasDerivAt G
        (Real.sin ((((k : ℕ) : ℝ) + 1) * (Real.pi / 2) * x) *
          Real.sin ((((m : ℕ) : ℝ) + 1) * (Real.pi / 2) * x)) x := fun x ↦ by
      refine (((hasDerivAt_sin_const_mul ω1 x).div_const (2 * ω1)).sub
        ((hasDerivAt_sin_const_mul ω2 x).div_const (2 * ω2))).congr_deriv ?_
      have hω1x : ω1 * x = (((k : ℕ) : ℝ) + 1) * (Real.pi / 2) * x -
          (((m : ℕ) : ℝ) + 1) * (Real.pi / 2) * x := by
        simp only [ω1, a, b, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]; ring
      have hω2x : ω2 * x = (((k : ℕ) : ℝ) + 1) * (Real.pi / 2) * x +
          (((m : ℕ) : ℝ) + 1) * (Real.pi / 2) * x := by
        simp only [ω2, a, b, Int.cast_add, Int.cast_natCast, Int.cast_one]; ring
      have hprod : Real.cos (ω1 * x) - Real.cos (ω2 * x) =
          2 * Real.sin ((((k : ℕ) : ℝ) + 1) * (Real.pi / 2) * x) *
            Real.sin ((((m : ℕ) : ℝ) + 1) * (Real.pi / 2) * x) := by
        rw [hω1x, hω2x, Real.cos_sub, Real.cos_add]; ring
      have hdiv : ω1 * Real.cos (ω1 * x) / (2 * ω1) - ω2 * Real.cos (ω2 * x) / (2 * ω2) =
          (Real.cos (ω1 * x) - Real.cos (ω2 * x)) / 2 := by field_simp [hω1_ne, hω2_ne]
      rw [hdiv, hprod]; ring
    rw [intervalIntegral.integral_deriv_eq_sub' G (funext fun x ↦ (hderiv x).deriv)
      (fun x _ ↦ (hderiv x).differentiableAt) (by fun_prop)]
    have hs1 : Real.sin (ω1 * 2) = 0 := by
      rw [show ω1 * 2 = ((a - b : ℤ) : ℝ) * Real.pi by simp only [ω1]; ring]
      exact Real.sin_int_mul_pi (a - b)
    have hs2 : Real.sin (ω2 * 2) = 0 := by
      rw [show ω2 * 2 = ((a + b : ℤ) : ℝ) * Real.pi by simp only [ω2]; ring]
      exact Real.sin_int_mul_pi (a + b)
    simp [G, hs1, hs2]

/-- Linear independence of the `36` half-period 2D sine modes `halfPeriodSineBasis`. -/
theorem linearIndependent_halfPeriodSineBasis : LinearIndependent ℝ halfPeriodSineBasis := by
  rw [Fintype.linearIndependent_iff]; intro c hc kl₀
  have hzero : ∀ x y, (∑ kl : Fin 6 × Fin 6, c kl * halfPeriodSineBasis kl (x, y)) = 0 :=
    fun x y ↦ by simpa [Finset.sum_apply, Pi.smul_apply] using congrFun hc (x, y)
  let ψ : Fin 6 → ℝ → ℝ := fun k t ↦ Real.sin ((((k : ℕ) : ℝ) + 1) * (Real.pi / 2) * t)
  have horth_pair : ∀ kl : Fin 6 × Fin 6, (∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..2,
      halfPeriodSineBasis kl (x, y) * halfPeriodSineBasis kl₀ (x, y)) =
        if kl = kl₀ then 1 else 0 := by
    intro ⟨k, l⟩; rcases kl₀ with ⟨k₀, l₀⟩
    have hinner : ∀ x, (∫ y in (0 : ℝ)..2,
        halfPeriodSineBasis (k, l) (x, y) * halfPeriodSineBasis (k₀, l₀) (x, y)) =
          (ψ k x * ψ k₀ x) * (if l = l₀ then 1 else 0) := fun x ↦ by
      simp_rw [show ∀ y,
            halfPeriodSineBasis (k, l) (x, y) * halfPeriodSineBasis (k₀, l₀) (x, y) =
          (ψ k x * ψ k₀ x) * (ψ l y * ψ l₀ y) from
        fun _ ↦ by simp only [halfPeriodSineBasis_apply, ψ]; ring,
        intervalIntegral.integral_const_mul]
      dsimp only [ψ]; rw [integral_halfPeriod_1d_orthogonality l l₀]
    simp_rw [hinner, intervalIntegral.integral_mul_const]
    dsimp only [ψ]; rw [integral_halfPeriod_1d_orthogonality k k₀]
    by_cases h1 : k = k₀ <;> by_cases h2 : l = l₀ <;> simp [h1, h2]
  have hsum_int : (∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..2,
      (∑ kl : Fin 6 × Fin 6, c kl * halfPeriodSineBasis kl (x, y)) *
        halfPeriodSineBasis kl₀ (x, y)) = c kl₀ := by
    simp_rw [show ∀ x y, (∑ kl : Fin 6 × Fin 6, c kl * halfPeriodSineBasis kl (x, y)) *
          halfPeriodSineBasis kl₀ (x, y) =
        ∑ kl : Fin 6 × Fin 6,
          c kl * (halfPeriodSineBasis kl (x, y) * halfPeriodSineBasis kl₀ (x, y)) from
      fun _ _ ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hinner_sum : ∀ x, (∫ y in (0 : ℝ)..2, ∑ kl : Fin 6 × Fin 6,
          c kl * (halfPeriodSineBasis kl (x, y) * halfPeriodSineBasis kl₀ (x, y))) =
        ∑ kl : Fin 6 × Fin 6, c kl * (∫ y in (0 : ℝ)..2,
          halfPeriodSineBasis kl (x, y) * halfPeriodSineBasis kl₀ (x, y)) := fun x ↦ by
      rw [intervalIntegral_finset_sum]
      · exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _
      · intro kl _
        have hc' : Continuous fun y ↦
            c kl * (halfPeriodSineBasis kl (x, y) * halfPeriodSineBasis kl₀ (x, y)) := by
          simp only [halfPeriodSineBasis_apply]; fun_prop
        exact hc'.intervalIntegrable 0 2
    simp_rw [hinner_sum]; rw [intervalIntegral_finset_sum]
    · simp_rw [intervalIntegral.integral_const_mul, horth_pair]; simp
    · intro kl _
      have hF : Continuous (fun p : ℝ × ℝ ↦
          halfPeriodSineBasis kl p * halfPeriodSineBasis kl₀ p) :=
        ((contDiff_halfPeriodSineBasis kl (n := 0)).continuous).mul
          ((contDiff_halfPeriodSineBasis kl₀ (n := 0)).continuous)
      exact (continuous_const.mul
        (continuous_param_intervalIntegral hF 0 2)).intervalIntegrable 0 2
  have hzero_int : (∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..2,
      (∑ kl : Fin 6 × Fin 6, c kl * halfPeriodSineBasis kl (x, y)) *
        halfPeriodSineBasis kl₀ (x, y)) = 0 := by
    simp_rw [hzero, zero_mul, intervalIntegral.integral_zero]
  linarith

/-- Exact dimension `finrank ℝ ellipticGalerkinSubspace = 36` of the Galerkin active subspace. -/
theorem finrank_ellipticGalerkinSubspace : Module.finrank ℝ ellipticGalerkinSubspace = 36 := by
  rw [ellipticGalerkinSubspace_def, finrank_span_eq_card linearIndependent_halfPeriodSineBasis]
  decide

private theorem integral_sin_sq_pi : (∫ y in (0 : ℝ)..1, Real.sin (Real.pi * y) ^ 2) = 1 / 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let F : ℝ → ℝ := fun y ↦ y / 2 - Real.sin (2 * Real.pi * y) / (4 * Real.pi)
  have hderiv : ∀ y, HasDerivAt F (Real.sin (Real.pi * y) ^ 2) y := fun y ↦ by
    refine (((hasDerivAt_id y).div_const 2).sub
      ((hasDerivAt_sin_const_mul (2 * Real.pi) y).div_const (4 * Real.pi))).congr_deriv ?_
    have hcos2 : Real.cos (2 * Real.pi * y) = 1 - 2 * Real.sin (Real.pi * y) ^ 2 := by
      rw [show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, Real.cos_two_mul, Real.cos_sq']; ring
    rw [hcos2]; field_simp [hpi]; ring
  rw [intervalIntegral.integral_deriv_eq_sub' F (funext fun y ↦ (hderiv y).deriv)
    (fun y _ ↦ (hderiv y).differentiableAt) (by fun_prop)]
  simp [F, Real.sin_two_pi]

private theorem integral_cos_sq_pi : (∫ y in (0 : ℝ)..1, Real.cos (Real.pi * y) ^ 2) = 1 / 2 := by
  simp_rw [fun y ↦ Real.cos_sq' (Real.pi * y)]
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun y ↦ Real.sin (Real.pi * y) ^ 2).intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_sin_sq_pi]; norm_num

private theorem integral_y_mul_sin_sq_pi :
    (∫ y in (0 : ℝ)..1, y * Real.sin (Real.pi * y) ^ 2) = 1 / 4 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let F : ℝ → ℝ := fun y ↦ y ^ 2 / 4 - y * Real.sin (2 * Real.pi * y) / (4 * Real.pi) -
    Real.cos (2 * Real.pi * y) / (8 * Real.pi ^ 2)
  have hderiv : ∀ y, HasDerivAt F (y * Real.sin (Real.pi * y) ^ 2) y := fun y ↦ by
    have h1 := (((hasDerivAt_id y).pow 2).div_const 4 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) _ y)
    have h2 := (((hasDerivAt_id y).mul (hasDerivAt_sin_const_mul (2 * Real.pi) y)).div_const
      (4 * Real.pi) : HasDerivAt (fun t : ℝ ↦ t * Real.sin (2 * Real.pi * t) / (4 * Real.pi)) _ y)
    have h3 := ((hasDerivAt_cos_const_mul (2 * Real.pi) y).div_const (8 * Real.pi ^ 2) :
      HasDerivAt (fun t : ℝ ↦ Real.cos (2 * Real.pi * t) / (8 * Real.pi ^ 2)) _ y)
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    have hcos2 : Real.cos (2 * Real.pi * y) = 1 - 2 * Real.sin (Real.pi * y) ^ 2 := by
      rw [show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, Real.cos_two_mul, Real.cos_sq']; ring
    simp only [id_eq]; rw [hcos2]; field_simp [hpi]; ring
  rw [intervalIntegral.integral_deriv_eq_sub' F (funext fun y ↦ (hderiv y).deriv)
    (fun y _ ↦ (hderiv y).differentiableAt) (by fun_prop)]
  simp only [F, mul_one, mul_zero, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
  ring

private theorem integral_y_mul_cos_sq_pi :
    (∫ y in (0 : ℝ)..1, y * Real.cos (Real.pi * y) ^ 2) = 1 / 4 := by
  simp_rw [show ∀ y : ℝ, y * Real.cos (Real.pi * y) ^ 2 = y - y * Real.sin (Real.pi * y) ^ 2 from
    fun y ↦ by rw [Real.cos_sq' (Real.pi * y)]; ring]
  have hid : (∫ y in (0 : ℝ)..1, y) = 1 / 2 := by
    let F : ℝ → ℝ := fun y ↦ y ^ 2 / 2
    have hd : ∀ y, HasDerivAt F y y := fun y ↦
      (((hasDerivAt_id y).pow 2).div_const 2).congr_deriv (by simp)
    rw [intervalIntegral.integral_deriv_eq_sub' F (funext fun y ↦ (hd y).deriv)
      (fun y _ ↦ (hd y).differentiableAt) (by fun_prop)]; norm_num [F]
  rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun y ↦ y * Real.sin (Real.pi * y) ^ 2).intervalIntegrable 0 1),
    hid, integral_y_mul_sin_sq_pi]; norm_num

/-- **Explicit off-diagonal stiffness coupling**: because of the spatially varying weight
`1 + x + y`, the Galerkin modes `(1, 1)` (`k = 2, l = 2`, i.e. `sin(π x) sin(π y)`) and
`(3, 1)` (`k = 4, l = 2`, i.e. `sin(2π x) sin(π y)`) satisfy
`a(φ_{2, 2}, φ_{4, 2}) = -14 / 9 ≠ 0`. -/
theorem ellipticBilinear_mode_one_one_three_one :
    ellipticBilinear (halfPeriodSineBasis (⟨1, by decide⟩, ⟨1, by decide⟩))
      (halfPeriodSineBasis (⟨3, by decide⟩, ⟨1, by decide⟩)) = -14 / 9 := by
  let w := halfPeriodSineBasis (⟨3, by decide⟩, ⟨1, by decide⟩)
  rw [halfPeriodSineBasis_one_one]; change ellipticBilinear manufacturedSol w = -14 / 9
  have hw_x : ∀ x y, partialX w (x, y) =
      2 * Real.pi * Real.cos (2 * Real.pi * x) * Real.sin (Real.pi * y) := fun x y ↦ by
    rw [partialX_halfPeriodSineBasis]; simp only [Nat.cast_ofNat, Nat.cast_one]
    congr 1; · congr 1; · ring
               · congr 1; ring
    · congr 1; ring
  have hw_y : ∀ x y, partialY w (x, y) =
      Real.pi * Real.sin (2 * Real.pi * x) * Real.cos (Real.pi * y) := fun x y ↦ by
    rw [partialY_halfPeriodSineBasis]; simp only [Nat.cast_ofNat, Nat.cast_one]
    congr 1; · congr 1; · ring
               · congr 1; ring
    · congr 1; ring
  have hw_val : ∀ x y, w (x, y) = Real.sin (2 * Real.pi * x) * Real.sin (Real.pi * y) :=
    fun x y ↦ by simp only [w, halfPeriodSineBasis_apply, Nat.cast_ofNat, Nat.cast_one]
                 congr 1 <;> congr 1 <;> ring
  let A : ℝ → ℝ := fun x ↦ 2 * Real.pi ^ 2 * Real.cos (Real.pi * x) * Real.cos (2 * Real.pi * x)
  let B : ℝ → ℝ := fun x ↦ Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)
  let C : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)
  have hinner : ∀ x, (∫ y in (0 : ℝ)..1, (ellipticWeight (x, y) *
      (partialX manufacturedSol (x, y) * partialX w (x, y) +
        partialY manufacturedSol (x, y) * partialY w (x, y)) +
      manufacturedSol (x, y) * w (x, y))) =
        (3 / 4 + x / 2) * (A x + B x) + (1 / 2) * C x := fun x ↦ by
    simp_rw [show ∀ y, ellipticWeight (x, y) *
          (partialX manufacturedSol (x, y) * partialX w (x, y) +
            partialY manufacturedSol (x, y) * partialY w (x, y)) +
        manufacturedSol (x, y) * w (x, y) =
      (((1 + x) * A x + C x) * Real.sin (Real.pi * y) ^ 2 +
        (1 + x) * B x * Real.cos (Real.pi * y) ^ 2) +
        (A x * (y * Real.sin (Real.pi * y) ^ 2) + B x * (y * Real.cos (Real.pi * y) ^ 2)) from
      fun y ↦ by
        rw [ellipticWeight_apply, partialX_manufacturedSol, partialY_manufacturedSol,
          hw_x, hw_y, manufacturedSol_apply, hw_val]; simp only [A, B, C]; ring]
    have hs1 : IntervalIntegrable (fun y ↦ ((1 + x) * A x + C x) * Real.sin (Real.pi * y) ^ 2)
        volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hc1 : IntervalIntegrable (fun y ↦ (1 + x) * B x * Real.cos (Real.pi * y) ^ 2)
        volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hs2 : IntervalIntegrable (fun y ↦ A x * (y * Real.sin (Real.pi * y) ^ 2))
        volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hc2 : IntervalIntegrable (fun y ↦ B x * (y * Real.cos (Real.pi * y) ^ 2))
        volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (hs1.add hc1) (hs2.add hc2),
      intervalIntegral.integral_add hs1 hc1, intervalIntegral.integral_add hs2 hc2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin_sq_pi, integral_cos_sq_pi, integral_y_mul_sin_sq_pi, integral_y_mul_cos_sq_pi]
    ring
  rw [ellipticBilinear_def]; simp_rw [hinner]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let H : ℝ → ℝ := fun x ↦
    (9 * Real.pi / 8 + 1 / (4 * Real.pi)) * Real.sin (Real.pi * x) +
      (Real.pi / 8 - 1 / (12 * Real.pi)) * Real.sin (3 * Real.pi * x) +
      (3 * Real.pi / 4) * (x * Real.sin (Real.pi * x)) + (3 / 4) * Real.cos (Real.pi * x) +
      (Real.pi / 12) * (x * Real.sin (3 * Real.pi * x)) + (1 / 36) * Real.cos (3 * Real.pi * x)
  have hH_deriv : ∀ x,
      HasDerivAt H ((3 / 4 + x / 2) * (A x + B x) + (1 / 2) * C x) x := fun x ↦ by
    have hs1 := (hasDerivAt_sin_const_mul Real.pi x).const_mul
      (9 * Real.pi / 8 + 1 / (4 * Real.pi))
    have hs3 := (hasDerivAt_sin_const_mul (3 * Real.pi) x).const_mul
      (Real.pi / 8 - 1 / (12 * Real.pi))
    have hxs1 := ((hasDerivAt_id x).mul (hasDerivAt_sin_const_mul Real.pi x)).const_mul
      (3 * Real.pi / 4)
    have hc1 := (hasDerivAt_cos_const_mul Real.pi x).const_mul (3 / 4)
    have hxs3 := ((hasDerivAt_id x).mul (hasDerivAt_sin_const_mul (3 * Real.pi) x)).const_mul
      (Real.pi / 12)
    have hc3 := (hasDerivAt_cos_const_mul (3 * Real.pi) x).const_mul (1 / 36)
    refine (((((hs1.add hs3).add hxs1).add hc1).add hxs3).add hc3).congr_deriv ?_
    have hcc : 2 * Real.cos (Real.pi * x) * Real.cos (2 * Real.pi * x) =
        Real.cos (Real.pi * x) + Real.cos (3 * Real.pi * x) := by
      calc 2 * Real.cos (Real.pi * x) * Real.cos (2 * Real.pi * x)
          = Real.cos (2 * Real.pi * x - Real.pi * x) +
              Real.cos (2 * Real.pi * x + Real.pi * x) := by rw [Real.cos_sub, Real.cos_add]; ring
        _ = Real.cos (Real.pi * x) + Real.cos (3 * Real.pi * x) := by
              congr 1 <;> congr 1 <;> ring
    have hss : 2 * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x) =
        Real.cos (Real.pi * x) - Real.cos (3 * Real.pi * x) := by
      calc 2 * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)
          = Real.cos (2 * Real.pi * x - Real.pi * x) -
              Real.cos (2 * Real.pi * x + Real.pi * x) := by rw [Real.cos_sub, Real.cos_add]; ring
        _ = Real.cos (Real.pi * x) - Real.cos (3 * Real.pi * x) := by
              congr 1 <;> congr 1 <;> ring
    have hA : A x = Real.pi ^ 2 * (Real.cos (Real.pi * x) + Real.cos (3 * Real.pi * x)) := by
      simp only [A]; linarith [congrArg (Real.pi ^ 2 * ·) hcc]
    have hB : B x =
        (Real.pi ^ 2 / 2) * (Real.cos (Real.pi * x) - Real.cos (3 * Real.pi * x)) := by
      simp only [B]; linarith [congrArg ((Real.pi ^ 2 / 2) * ·) hss]
    have hC : C x = (1 / 2) * (Real.cos (Real.pi * x) - Real.cos (3 * Real.pi * x)) := by
      simp only [C]; linarith [congrArg ((1 / 2 : ℝ) * ·) hss]
    simp only [id_eq]; rw [hA, hB, hC]; field_simp [hpi]; ring
  rw [intervalIntegral.integral_deriv_eq_sub' H (funext fun x ↦ (hH_deriv x).deriv)
    (fun x _ ↦ (hH_deriv x).differentiableAt) (by fun_prop)]
  have hs3_1 : Real.sin (3 * Real.pi) = 0 := Real.sin_nat_mul_pi 3
  have hc3_1 : Real.cos (3 * Real.pi) = -1 := by
    have h := Real.cos_nat_mul_pi 3; norm_num at h; exact h
  dsimp only [H]
  simp only [mul_one, mul_zero, Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero,
    hs3_1, hc3_1]; norm_num

/-- **Non-diagonalizability of the Galerkin stiffness form** (`main.tex` L1282, L1292):
there exist distinct half-period sine modes `kl₁ ≠ kl₂` in `Fin 6 × Fin 6` with nonzero elliptic
bilinear coupling `a(φ_{kl₁}, φ_{kl₂}) ≠ 0`. -/
theorem exists_offDiagonal_ellipticBilinear_ne_zero :
    ∃ kl₁ kl₂ : Fin 6 × Fin 6, kl₁ ≠ kl₂ ∧
      ellipticBilinear (halfPeriodSineBasis kl₁) (halfPeriodSineBasis kl₂) ≠ 0 := by
  refine ⟨(⟨1, by decide⟩, ⟨1, by decide⟩), (⟨3, by decide⟩, ⟨1, by decide⟩), by decide, ?_⟩
  rw [ellipticBilinear_mode_one_one_three_one]; norm_num

end

end Papers.arxiv_2608_23066
