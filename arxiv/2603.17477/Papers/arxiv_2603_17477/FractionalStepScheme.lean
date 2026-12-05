module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "A New Fractional Step
   Structure Preserving Method for The Landau-Lifshitz-Gilbert Equation", arXiv:2603.17477 (v1),
   https://arxiv.org/abs/2603.17477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17477.CayleyAndSpectral
public import Papers.arxiv_2603_17477.EllipticResolvent

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fractional-Step Structure-Preserving Gauss–Seidel Schemes for the LLG Equation

This module formalizes the semi-implicit and fractional-step Gauss–Seidel Crank–Nicolson
time-stepping schemes for the discrete Landau–Lifshitz–Gilbert (LLG) equation without and with
Gilbert damping (`arXiv:2603.17477v1`), together with their unconditional unique solvability, exact
pointwise and weighted discrete-$L^2_h$ norm preservation, and concrete 1D and 3D homogeneous
Neumann and periodic realizations, all proved under standard Lean axioms.

## Main declarations

* `GridMagField`, `gridComp`, `ofGridComp`, `gridLaplacianMag`, `gridHelmholtzMag`:
  vector-valued magnetization fields on finite spatial grids, component projections, componentwise
  discrete Laplacian and Helmholtz resolvent operators, linearity, unique solvability, and
  commutation.
* `discreteMagL2Sq`, `discreteMagL2Norm`, `discreteMagInner`:
  weighted discrete-$L^2_h$ inner product and norm, identification with
  `NumericalAnalysis.DiscreteL2Space`, Cauchy–Schwarz, triangle inequality, and uniform
  discrete-$L^2_h$ contractivity of `gridHelmholtzMag`.
* `IsExplicitLapCNStep`, `IsImplicitLapCNStep`, `IsUndampedStabilizedCNStep`,
  `IsExplicitGStabilizedStep`, `IsImplicitGStabilizedStep`, `IsDampedStabilizedCNStep`:
  comparison explicit/implicit Laplacian and Helmholtz-stabilized Crank–Nicolson schemes with
  exact pointwise and discrete-$L^2_h$ norm conservation.
* `IsUndampedFractionalStep`, `undampedFractionalStep`, `isUndampedFractionalStep_iff`,
  `norm_iterate_undampedFractionalStep`:
  undamped three-step fractional Gauss–Seidel scheme, unconditional unique solvability, mixed-field
  precession equivalence, and multi-step pointwise, unit-sphere, and discrete-$L^2_h$ norm
  conservation.
* `IsDampedFractionalStep`, `dampedFractionalStep`, `dampedFractionalStep_zero_alpha`,
  `isDampedFractionalStep_iff`, `norm_iterate_dampedFractionalStep`:
  damped three-step fractional Gauss–Seidel scheme with Gilbert damping `α`, reduction to the
  undamped scheme at `α = 0`, third-stage precession around `h = w + α (m^n × w)`, unconditional
  unique solvability, and multi-step norm conservation.
* `cellCenter1D`, `witness3DInitMag`, `witness3D_fractionalStep_benchmark`:
  1D/3D homogeneous Neumann and periodic specializations and a non-constant unit-sphere 3D
  benchmark witness on `(Fin 20 × Fin 20) × Fin 20`.

## Source correspondence

* `draft1_simulation_v1.tex` (`arXiv:2603.17477v1`):
  * Section 2 (lines 331–366): stabilized CN scheme and explicit-`g` solver.
  * Section 2 (lines 386–437): undamped 3-step fractional scheme.
  * Section 2 (lines 439–450): explicit/implicit CN schemes.
  * Section 2 (lines 452–553): damped semi-implicit CN and damped 3-step fractional scheme.
  * Section 3 (lines 593–597) and Section 3.1 (`\label{eq-im}`, lines 861–865): mixed-field
    precession norm identity and implicit-`g` comparison scheme.
  * Section 4 (lines 1116–1120, 1188–1311, Tables 4–5, Figs. 1–4): 1D/3D Neumann benchmarks.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_17477

open scoped BigOperators InnerProductSpace Matrix

/-! ### Part 1: Grid Magnetization Fields, Componentwise Elliptic Operators & Discrete Norms -/

section GridMagFields

/-- Magnetization field on a spatial grid `ι`, assigning a 3D Euclidean vector `MagVec` to each
grid cell. -/
abbrev GridMagField (ι : Type*) : Type _ := ι → MagVec

/-- Extracts the `c`-th scalar component (`0, 1, 2 : Fin 3`) of a grid magnetization field. -/
def gridComp {ι : Type*} (m : GridMagField ι) (c : Fin 3) : ι → ℝ := fun i ↦ m i c

/-- Unfolds `gridComp`. -/
theorem gridComp_def {ι : Type*} (m : GridMagField ι) (c : Fin 3) :
    gridComp m c = fun i ↦ m i c := rfl

/-- Pointwise evaluation of `gridComp`. -/
@[simp, grind =] theorem gridComp_apply {ι : Type*} (m : GridMagField ι) (c : Fin 3) (i : ι) :
    gridComp m c i = m i c := rfl

/-- Constructs a grid magnetization field from three scalar grid components. -/
def ofGridComp {ι : Type*} (u₀ u₁ u₂ : ι → ℝ) : GridMagField ι :=
  fun i ↦ magVecOf (u₀ i) (u₁ i) (u₂ i)

/-- Unfolds `ofGridComp`. -/
theorem ofGridComp_def {ι : Type*} (u₀ u₁ u₂ : ι → ℝ) :
    ofGridComp u₀ u₁ u₂ = fun i ↦ magVecOf (u₀ i) (u₁ i) (u₂ i) := rfl

/-- Pointwise evaluation of `ofGridComp`. -/
@[simp, grind =] theorem ofGridComp_apply {ι : Type*} (u₀ u₁ u₂ : ι → ℝ) (i : ι) :
    ofGridComp u₀ u₁ u₂ i = magVecOf (u₀ i) (u₁ i) (u₂ i) := rfl

/-- First scalar component of `ofGridComp u₀ u₁ u₂` equals `u₀`. -/
@[simp, grind =] theorem gridComp_ofGridComp_zero {ι : Type*} (u₀ u₁ u₂ : ι → ℝ) :
    gridComp (ofGridComp u₀ u₁ u₂) 0 = u₀ := rfl

/-- Second scalar component of `ofGridComp u₀ u₁ u₂` equals `u₁`. -/
@[simp, grind =] theorem gridComp_ofGridComp_one {ι : Type*} (u₀ u₁ u₂ : ι → ℝ) :
    gridComp (ofGridComp u₀ u₁ u₂) 1 = u₁ := rfl

/-- Third scalar component of `ofGridComp u₀ u₁ u₂` equals `u₂`. -/
@[simp, grind =] theorem gridComp_ofGridComp_two {ι : Type*} (u₀ u₁ u₂ : ι → ℝ) :
    gridComp (ofGridComp u₀ u₁ u₂) 2 = u₂ := rfl

/-- Reassembling the three components `gridComp m 0`, `gridComp m 1`, `gridComp m 2`
recovers `m`. -/
@[simp, grind =] theorem ofGridComp_gridComp {ι : Type*} (m : GridMagField ι) :
    ofGridComp (gridComp m 0) (gridComp m 1) (gridComp m 2) = m := by
  ext i c; fin_cases c <;> rfl

/-- Componentwise scalar multiplication preserves `gridComp`. -/
@[simp] theorem gridComp_smul {ι : Type*} (r : ℝ) (m : GridMagField ι) (c : Fin 3) :
    gridComp (r • m) c = r • gridComp m c := rfl

/-- Componentwise addition preserves `gridComp`. -/
@[simp] theorem gridComp_add {ι : Type*} (u v : GridMagField ι) (c : Fin 3) :
    gridComp (u + v) c = gridComp u c + gridComp v c := rfl

/-- Componentwise subtraction preserves `gridComp`. -/
@[simp] theorem gridComp_sub {ι : Type*} (u v : GridMagField ι) (c : Fin 3) :
    gridComp (u - v) c = gridComp u c - gridComp v c := rfl

/-- Zero field has zero components. -/
@[simp] theorem gridComp_zero {ι : Type*} (c : Fin 3) :
    gridComp (0 : GridMagField ι) c = 0 := rfl

private lemma gridMagField_ext {ι : Type*} {u v : GridMagField ι}
    (h : ∀ c : Fin 3, gridComp u c = gridComp v c) : u = v := by
  ext i c; exact congrFun (h c) i

/-- Componentwise discrete spatial Laplacian `Δ_h m` acting on a grid magnetization field. -/
def gridLaplacianMag {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ)
    (m : GridMagField ι) : GridMagField ι :=
  ofGridComp (Δh *ᵥ gridComp m 0) (Δh *ᵥ gridComp m 1) (Δh *ᵥ gridComp m 2)

/-- Unfolds `gridLaplacianMag`. -/
theorem gridLaplacianMag_def {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (m : GridMagField ι) :
    gridLaplacianMag Δh m =
      ofGridComp (Δh *ᵥ gridComp m 0) (Δh *ᵥ gridComp m 1) (Δh *ᵥ gridComp m 2) := rfl

/-- Component projection of `gridLaplacianMag Δh m` equals `Δh *ᵥ gridComp m c`. -/
@[simp, grind =] theorem gridComp_gridLaplacianMag {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ)
    (m : GridMagField ι) (c : Fin 3) :
    gridComp (gridLaplacianMag Δh m) c = Δh *ᵥ gridComp m c := by fin_cases c <;> rfl

/-- Pointwise evaluation of `gridLaplacianMag Δh m` at grid node `i`. -/
@[simp, grind =] theorem gridLaplacianMag_apply {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ)
    (m : GridMagField ι) (i : ι) :
    gridLaplacianMag Δh m i =
      magVecOf ((Δh *ᵥ gridComp m 0) i) ((Δh *ᵥ gridComp m 1) i) ((Δh *ᵥ gridComp m 2) i) := rfl

/-- `gridLaplacianMag` vanishes on the zero field. -/
@[simp] theorem gridLaplacianMag_zero {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) :
    gridLaplacianMag Δh 0 = 0 := by apply gridMagField_ext; intro c; simp [Matrix.mulVec_zero]

/-- Additivity of `gridLaplacianMag`. -/
theorem gridLaplacianMag_add {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (u v : GridMagField ι) :
    gridLaplacianMag Δh (u + v) = gridLaplacianMag Δh u + gridLaplacianMag Δh v := by
  apply gridMagField_ext; intro c; simp [Matrix.mulVec_add]

/-- Subtraction preservation of `gridLaplacianMag`. -/
theorem gridLaplacianMag_sub {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (u v : GridMagField ι) :
    gridLaplacianMag Δh (u - v) = gridLaplacianMag Δh u - gridLaplacianMag Δh v := by
  apply gridMagField_ext; intro c; simp [Matrix.mulVec_sub]

/-- Scalar homogeneity of `gridLaplacianMag`. -/
theorem gridLaplacianMag_smul {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (r : ℝ)
    (m : GridMagField ι) : gridLaplacianMag Δh (r • m) = r • gridLaplacianMag Δh m := by
  apply gridMagField_ext; intro c; simp [Matrix.mulVec_smul]

/-- Componentwise discrete Helmholtz resolvent `(I - dt • Δ_h)⁻¹ m` on grid magnetization fields. -/
noncomputable def gridHelmholtzMag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (m : GridMagField ι) : GridMagField ι :=
  ofGridComp (helmholtzSolve Δh dt (gridComp m 0)) (helmholtzSolve Δh dt (gridComp m 1))
    (helmholtzSolve Δh dt (gridComp m 2))

/-- Unfolds `gridHelmholtzMag`. -/
theorem gridHelmholtzMag_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (m : GridMagField ι) :
    gridHelmholtzMag Δh dt m = ofGridComp (helmholtzSolve Δh dt (gridComp m 0))
      (helmholtzSolve Δh dt (gridComp m 1)) (helmholtzSolve Δh dt (gridComp m 2)) := rfl

/-- Component projection of `gridHelmholtzMag Δh dt m` equals `helmholtzSolve Δh dt` applied to
`gridComp m c`. -/
@[simp, grind =] theorem gridComp_gridHelmholtzMag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (m : GridMagField ι) (c : Fin 3) :
    gridComp (gridHelmholtzMag Δh dt m) c = helmholtzSolve Δh dt (gridComp m c) := by
  fin_cases c <;> rfl

/-- Pointwise evaluation of `gridHelmholtzMag Δh dt m` at grid node `i`. -/
@[simp, grind =] theorem gridHelmholtzMag_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (m : GridMagField ι) (i : ι) :
    gridHelmholtzMag Δh dt m i = magVecOf (helmholtzSolve Δh dt (gridComp m 0) i)
      (helmholtzSolve Δh dt (gridComp m 1) i) (helmholtzSolve Δh dt (gridComp m 2) i) := rfl

/-- `gridHelmholtzMag` maps the zero magnetization field to zero. -/
@[simp] theorem gridHelmholtzMag_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) : gridHelmholtzMag Δh dt 0 = 0 := by
  apply gridMagField_ext; intro c; simp

/-- Additivity of `gridHelmholtzMag`. -/
theorem gridHelmholtzMag_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (u v : GridMagField ι) :
    gridHelmholtzMag Δh dt (u + v) = gridHelmholtzMag Δh dt u + gridHelmholtzMag Δh dt v := by
  apply gridMagField_ext; intro c; simp [helmholtzSolve_add]

/-- Subtraction preservation of `gridHelmholtzMag`. -/
theorem gridHelmholtzMag_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (u v : GridMagField ι) :
    gridHelmholtzMag Δh dt (u - v) = gridHelmholtzMag Δh dt u - gridHelmholtzMag Δh dt v := by
  apply gridMagField_ext; intro c; simp [helmholtzSolve_sub]

/-- Scalar homogeneity of `gridHelmholtzMag`. -/
theorem gridHelmholtzMag_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt r : ℝ) (m : GridMagField ι) :
    gridHelmholtzMag Δh dt (r • m) = r • gridHelmholtzMag Δh dt m := by
  apply gridMagField_ext; intro c; simp [helmholtzSolve_smul]

/-- `gridHelmholtzMag Δh dt m` satisfies `(1 - dt • Δh) *ᵥ gridComp g c = gridComp m c` on every
component whenever `IsNegSemidefLaplacian Δh` and `0 ≤ dt`. -/
theorem one_sub_smul_mulVec_gridComp_gridHelmholtzMag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt)
    (m : GridMagField ι) (c : Fin 3) :
    (1 - dt • Δh) *ᵥ gridComp (gridHelmholtzMag Δh dt m) c = gridComp m c := by
  rw [gridComp_gridHelmholtzMag]; exact one_sub_smul_mulVec_helmholtzSolve hL hdt (gridComp m c)

/-- Unique componentwise solvability of the vector Helmholtz equation
`(1 - dt • Δh) *ᵥ gridComp g c = gridComp m c` for `IsNegSemidefLaplacian Δh` and `0 ≤ dt`. -/
theorem one_sub_smul_mulVec_gridComp_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt)
    (g m : GridMagField ι) :
    (∀ c : Fin 3, (1 - dt • Δh) *ᵥ gridComp g c = gridComp m c) ↔
      g = gridHelmholtzMag Δh dt m := by
  refine ⟨fun h ↦ gridMagField_ext fun c ↦ ?_, fun h c ↦ ?_⟩
  · rw [gridComp_gridHelmholtzMag]
    exact (one_sub_smul_mulVec_eq_iff hL hdt (gridComp g c) (gridComp m c)).mp (h c)
  · rw [h]; exact one_sub_smul_mulVec_gridComp_gridHelmholtzMag hL hdt m c

/-- Commutation `Δ_h (I - dt Δ_h)⁻¹ m = (I - dt Δ_h)⁻¹ (Δ_h m)` for grid magnetization fields. -/
theorem gridLaplacianMag_gridHelmholtzMag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt)
    (m : GridMagField ι) :
    gridLaplacianMag Δh (gridHelmholtzMag Δh dt m) =
      gridHelmholtzMag Δh dt (gridLaplacianMag Δh m) := by
  apply gridMagField_ext; intro c
  simp only [gridComp_gridLaplacianMag, gridComp_gridHelmholtzMag]
  exact laplacian_mulVec_helmholtzSolve hL hdt (gridComp m c)

/-- Weighted squared discrete-$L^2_h$ norm `w * ∑ i, ‖m i‖²` of a grid magnetization field. -/
noncomputable def discreteMagL2Sq {ι : Type*} [Fintype ι] (w : ℝ) (m : GridMagField ι) : ℝ :=
  w * ∑ i : ι, ‖m i‖ ^ 2

/-- Unfolds `discreteMagL2Sq`. -/
theorem discreteMagL2Sq_def {ι : Type*} [Fintype ι] (w : ℝ) (m : GridMagField ι) :
    discreteMagL2Sq w m = w * ∑ i : ι, ‖m i‖ ^ 2 := rfl

/-- Weighted discrete-$L^2_h$ norm `√(w * ∑ i, ‖m i‖²)` of a grid magnetization field. -/
noncomputable def discreteMagL2Norm {ι : Type*} [Fintype ι] (w : ℝ) (m : GridMagField ι) : ℝ :=
  Real.sqrt (discreteMagL2Sq w m)

/-- Unfolds `discreteMagL2Norm`. -/
theorem discreteMagL2Norm_def {ι : Type*} [Fintype ι] (w : ℝ) (m : GridMagField ι) :
    discreteMagL2Norm w m = Real.sqrt (discreteMagL2Sq w m) := rfl

/-- Weighted discrete-$L^2_h$ inner product `w * ∑ i, ⟪u i, v i⟫` of two grid magnetization
fields. -/
noncomputable def discreteMagInner {ι : Type*} [Fintype ι] (w : ℝ) (u v : GridMagField ι) : ℝ :=
  w * ∑ i : ι, ⟪u i, v i⟫_ℝ

/-- Unfolds `discreteMagInner`. -/
theorem discreteMagInner_def {ι : Type*} [Fintype ι] (w : ℝ) (u v : GridMagField ι) :
    discreteMagInner w u v = w * ∑ i : ι, ⟪u i, v i⟫_ℝ := rfl

/-- Nonnegativity of `discreteMagL2Sq w m` when `0 ≤ w`. -/
theorem discreteMagL2Sq_nonneg {ι : Type*} [Fintype ι] {w : ℝ} (hw : 0 ≤ w)
    (m : GridMagField ι) : 0 ≤ discreteMagL2Sq w m :=
  mul_nonneg hw (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `discreteMagL2Norm w m` for any `w` and `m`. -/
theorem discreteMagL2Norm_nonneg {ι : Type*} [Fintype ι] (w : ℝ) (m : GridMagField ι) :
    0 ≤ discreteMagL2Norm w m := Real.sqrt_nonneg _

/-- Squared `discreteMagL2Norm` equals `discreteMagL2Sq` when `0 ≤ w`. -/
theorem sq_discreteMagL2Norm {ι : Type*} [Fintype ι] {w : ℝ} (hw : 0 ≤ w) (m : GridMagField ι) :
    discreteMagL2Norm w m ^ 2 = discreteMagL2Sq w m := Real.sq_sqrt (discreteMagL2Sq_nonneg hw m)

/-- Componentwise `dotProduct` decomposition of `discreteMagL2Sq`. -/
theorem discreteMagL2Sq_eq_sum_comp_dotProduct {ι : Type*} [Fintype ι] (w : ℝ)
    (m : GridMagField ι) :
    discreteMagL2Sq w m = w * ∑ c : Fin 3, dotProduct (gridComp m c) (gridComp m c) := by
  rw [discreteMagL2Sq_def]; congr 1
  calc ∑ i : ι, ‖m i‖ ^ 2
      = ∑ i : ι, ∑ c : Fin 3, (m i c) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_sq_magVec, Fin.sum_univ_three]
    _ = ∑ c : Fin 3, ∑ i : ι, (m i c) ^ 2 := Finset.sum_comm
    _ = ∑ c : Fin 3, dotProduct (gridComp m c) (gridComp m c) :=
        Finset.sum_congr rfl fun c _ ↦ by simp only [dotProduct, gridComp_apply, sq]

/-- Identification of `discreteMagL2Sq w m` with the sum of squared norms of its three scalar
components in `NumericalAnalysis.DiscreteL2Space ι w` when `0 < w`. -/
theorem discreteMagL2Sq_eq_sum_comp_norm_sq {ι : Type*} [Fintype ι] (w : ℝ) [Fact (0 < w)]
    (m : GridMagField ι) :
    discreteMagL2Sq w m =
      ∑ c : Fin 3, ‖(⟨gridComp m c⟩ : NumericalAnalysis.DiscreteL2Space ι w)‖ ^ 2 := by
  rw [discreteMagL2Sq_eq_sum_comp_dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [NumericalAnalysis.DiscreteL2Space.norm_sq_eq_sum]
  simp only [NumericalAnalysis.DiscreteL2Space.mk_apply, dotProduct, sq]

/-- Weighted discrete-$L^2_h$ Cauchy–Schwarz inequality for grid magnetization fields. -/
theorem abs_discreteMagInner_le {ι : Type*} [Fintype ι] {w : ℝ} (hw : 0 ≤ w)
    (u v : GridMagField ι) :
    |discreteMagInner w u v| ≤ discreteMagL2Norm w u * discreteMagL2Norm w v := by
  have hsq : |discreteMagInner w u v| ^ 2 ≤
      (discreteMagL2Norm w u * discreteMagL2Norm w v) ^ 2 := by
    rw [mul_pow, sq_discreteMagL2Norm hw u, sq_discreteMagL2Norm hw v]
    have hcs : (∑ i : ι, ‖u i‖ * ‖v i‖) ^ 2 ≤ (∑ i : ι, ‖u i‖ ^ 2) * (∑ i : ι, ‖v i‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)
    have habs : |∑ i : ι, ⟪u i, v i⟫_ℝ| ≤ ∑ i : ι, ‖u i‖ * ‖v i‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm (u i) (v i))
    have hsum_nn : 0 ≤ ∑ i : ι, ‖u i‖ * ‖v i‖ :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have habs_sq := (sq_le_sq₀ (abs_nonneg _) hsum_nn).mpr habs
    have hmul : |discreteMagInner w u v| ^ 2 = w ^ 2 * |∑ i : ι, ⟪u i, v i⟫_ℝ| ^ 2 := by
      rw [discreteMagInner_def, abs_mul, abs_of_nonneg hw, mul_pow]
    rw [hmul, discreteMagL2Sq_def, discreteMagL2Sq_def]
    calc w ^ 2 * |∑ i : ι, ⟪u i, v i⟫_ℝ| ^ 2
        ≤ w ^ 2 * (∑ i : ι, ‖u i‖ * ‖v i‖) ^ 2 := mul_le_mul_of_nonneg_left habs_sq (sq_nonneg w)
      _ ≤ w ^ 2 * ((∑ i : ι, ‖u i‖ ^ 2) * (∑ i : ι, ‖v i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg w)
      _ = (w * ∑ i : ι, ‖u i‖ ^ 2) * (w * ∑ i : ι, ‖v i‖ ^ 2) := by ring
  exact (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (discreteMagL2Norm_nonneg w u) (discreteMagL2Norm_nonneg w v))).mp hsq

/-- Weighted discrete-$L^2_h$ triangle inequality for grid magnetization fields. -/
theorem discreteMagL2Norm_add_le {ι : Type*} [Fintype ι] {w : ℝ} (hw : 0 ≤ w)
    (u v : GridMagField ι) :
    discreteMagL2Norm w (u + v) ≤ discreteMagL2Norm w u + discreteMagL2Norm w v := by
  have hexp : discreteMagL2Sq w (u + v) =
      discreteMagL2Sq w u + 2 * discreteMagInner w u v + discreteMagL2Sq w v := by
    simp only [discreteMagL2Sq_def, discreteMagInner_def, Pi.add_apply]
    have hsum : (∑ i : ι, ‖u i + v i‖ ^ 2) =
        ∑ i : ι, (‖u i‖ ^ 2 + 2 * ⟪u i, v i⟫_ℝ + ‖v i‖ ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [norm_add_sq_real]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hcs : discreteMagInner w u v ≤ discreteMagL2Norm w u * discreteMagL2Norm w v :=
    (le_abs_self _).trans (abs_discreteMagInner_le hw u v)
  have hsq : discreteMagL2Norm w (u + v) ^ 2 ≤
      (discreteMagL2Norm w u + discreteMagL2Norm w v) ^ 2 := by
    rw [sq_discreteMagL2Norm hw, hexp, ← sq_discreteMagL2Norm hw u, ← sq_discreteMagL2Norm hw v]
    nlinarith
  exact (sq_le_sq₀ (discreteMagL2Norm_nonneg w _)
    (add_nonneg (discreteMagL2Norm_nonneg w u) (discreteMagL2Norm_nonneg w v))).mp hsq

/-- Invariance of `discreteMagL2Norm` under pointwise Euclidean norm preservation. -/
theorem discreteMagL2Norm_eq_of_norm_eq {ι : Type*} [Fintype ι] (w : ℝ) {u v : GridMagField ι}
    (hnorm : ∀ i, ‖u i‖ = ‖v i‖) : discreteMagL2Norm w u = discreteMagL2Norm w v := by
  simp only [discreteMagL2Norm_def, discreteMagL2Sq_def]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [hnorm i]

/-- Vector-valued uniform discrete-$L^2_h$ contractivity (`C = 1`) of the componentwise Helmholtz
resolvent `gridHelmholtzMag` for any `IsNegSemidefLaplacian Δh`, `0 ≤ dt`, and `0 ≤ w`. -/
theorem discreteMagL2Norm_gridHelmholtzMag_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ℝ} (hw : 0 ≤ w) {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh)
    {dt : ℝ} (hdt : 0 ≤ dt) (m : GridMagField ι) :
    discreteMagL2Norm w (gridHelmholtzMag Δh dt m) ≤ discreteMagL2Norm w m := by
  rw [discreteMagL2Norm_def, discreteMagL2Norm_def]; refine Real.sqrt_le_sqrt ?_
  rw [discreteMagL2Sq_eq_sum_comp_dotProduct, discreteMagL2Sq_eq_sum_comp_dotProduct]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ?_) hw
  rw [gridComp_gridHelmholtzMag]; exact dotProduct_helmholtzSolve_self_le hL hdt (gridComp m c)

end GridMagFields

/-! ### Part 2: Semi-Implicit & Comparison Crank–Nicolson Schemes -/

section ComparisonSchemes

/-- Explicit-Laplacian Crank–Nicolson comparison step:
`mNext i - mCurr i = -dt • (((mNext i + mCurr i) / 2) × (Δ_h mCurr) i)`. -/
def IsExplicitLapCNStep {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (dt : ℝ)
    (mCurr mNext : GridMagField ι) : Prop :=
  ∀ i, IsCNPrecessionStep (gridLaplacianMag Δh mCurr i) dt (mCurr i) (mNext i)

/-- Unfolds `IsExplicitLapCNStep`. -/
theorem isExplicitLapCNStep_def {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (dt : ℝ)
    (mCurr mNext : GridMagField ι) : IsExplicitLapCNStep Δh dt mCurr mNext ↔
      ∀ i, IsCNPrecessionStep (gridLaplacianMag Δh mCurr i) dt (mCurr i) (mNext i) := Iff.rfl

/-- Closed-form Rodrigues–Cayley solver for `IsExplicitLapCNStep`. -/
noncomputable def explicitLapCNSolve {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (dt : ℝ)
    (mCurr : GridMagField ι) : GridMagField ι := fun i ↦ WithLp.toLp 2
  (cayleyPrecessionMatrix (dt / 2) (gridLaplacianMag Δh mCurr i) *ᵥ WithLp.ofLp (mCurr i))

/-- Unfolds `explicitLapCNSolve`. -/
theorem explicitLapCNSolve_def {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (dt : ℝ)
    (mCurr : GridMagField ι) : explicitLapCNSolve Δh dt mCurr = fun i ↦ WithLp.toLp 2
      (cayleyPrecessionMatrix (dt / 2) (gridLaplacianMag Δh mCurr i) *ᵥ WithLp.ofLp (mCurr i)) :=
  rfl

/-- Equivalence between `IsExplicitLapCNStep` and its explicit Cayley-matrix update. -/
theorem isExplicitLapCNStep_iff_cayley {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (dt : ℝ)
    (mCurr mNext : GridMagField ι) :
    IsExplicitLapCNStep Δh dt mCurr mNext ↔ mNext = explicitLapCNSolve Δh dt mCurr := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i ↦ ?_⟩
  · exact (WithLp.ofLp_injective 2) ((isCNPrecessionStep_iff_cayley
      (gridLaplacianMag Δh mCurr i) dt (mCurr i) (mNext i)).mp (h i))
  · rw [h]; exact (isCNPrecessionStep_iff_cayley
      (gridLaplacianMag Δh mCurr i) dt (mCurr i) (explicitLapCNSolve Δh dt mCurr i)).mpr rfl

/-- Pointwise Euclidean norm conservation for `IsExplicitLapCNStep`. -/
theorem norm_eq_of_isExplicitLapCNStep {ι : Type*} [Fintype ι] {Δh : Matrix ι ι ℝ} {dt : ℝ}
    {mCurr mNext : GridMagField ι} (h : IsExplicitLapCNStep Δh dt mCurr mNext) (i : ι) :
    ‖mNext i‖ = ‖mCurr i‖ := norm_eq_of_isCNPrecessionStep (h i)

/-- Weighted discrete-$L^2_h$ norm conservation for `IsExplicitLapCNStep`. -/
theorem discreteMagL2Norm_eq_of_isExplicitLapCNStep {ι : Type*} [Fintype ι] (w : ℝ)
    {Δh : Matrix ι ι ℝ} {dt : ℝ} {mCurr mNext : GridMagField ι}
    (h : IsExplicitLapCNStep Δh dt mCurr mNext) :
    discreteMagL2Norm w mNext = discreteMagL2Norm w mCurr :=
  discreteMagL2Norm_eq_of_norm_eq w (norm_eq_of_isExplicitLapCNStep h)

/-- Implicit-Laplacian Crank–Nicolson comparison step:
`mNext i - mCurr i = -dt • (((mNext i + mCurr i) / 2) × (Δ_h mNext) i)`. -/
def IsImplicitLapCNStep {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (dt : ℝ)
    (mCurr mNext : GridMagField ι) : Prop :=
  ∀ i, IsCNPrecessionStep (gridLaplacianMag Δh mNext i) dt (mCurr i) (mNext i)

/-- Unfolds `IsImplicitLapCNStep`. -/
theorem isImplicitLapCNStep_def {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (dt : ℝ)
    (mCurr mNext : GridMagField ι) : IsImplicitLapCNStep Δh dt mCurr mNext ↔
      ∀ i, IsCNPrecessionStep (gridLaplacianMag Δh mNext i) dt (mCurr i) (mNext i) := Iff.rfl

/-- Pointwise Euclidean norm conservation for `IsImplicitLapCNStep`. -/
theorem norm_eq_of_isImplicitLapCNStep {ι : Type*} [Fintype ι] {Δh : Matrix ι ι ℝ} {dt : ℝ}
    {mCurr mNext : GridMagField ι} (h : IsImplicitLapCNStep Δh dt mCurr mNext) (i : ι) :
    ‖mNext i‖ = ‖mCurr i‖ := norm_eq_of_isCNPrecessionStep (h i)

/-- Weighted discrete-$L^2_h$ norm conservation for `IsImplicitLapCNStep`. -/
theorem discreteMagL2Norm_eq_of_isImplicitLapCNStep {ι : Type*} [Fintype ι] (w : ℝ)
    {Δh : Matrix ι ι ℝ} {dt : ℝ} {mCurr mNext : GridMagField ι}
    (h : IsImplicitLapCNStep Δh dt mCurr mNext) :
    discreteMagL2Norm w mNext = discreteMagL2Norm w mCurr :=
  discreteMagL2Norm_eq_of_norm_eq w (norm_eq_of_isImplicitLapCNStep h)

/-- Undamped semi-implicit Helmholtz-stabilized Crank–Nicolson step with auxiliary field `gField`:
`mNext i - mCurr i = -dt • (((mNext i + mCurr i) / 2) × (Δ_h gField) i)`. -/
def IsUndampedStabilizedCNStep {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (dt : ℝ)
    (gField mCurr mNext : GridMagField ι) : Prop :=
  ∀ i, IsCNPrecessionStep (gridLaplacianMag Δh gField i) dt (mCurr i) (mNext i)

/-- Unfolds `IsUndampedStabilizedCNStep`. -/
theorem isUndampedStabilizedCNStep_def {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (dt : ℝ)
    (gField mCurr mNext : GridMagField ι) : IsUndampedStabilizedCNStep Δh dt gField mCurr mNext ↔
      ∀ i, IsCNPrecessionStep (gridLaplacianMag Δh gField i) dt (mCurr i) (mNext i) := Iff.rfl

/-- Pointwise Euclidean norm conservation for `IsUndampedStabilizedCNStep`. -/
theorem norm_eq_of_isUndampedStabilizedCNStep {ι : Type*} [Fintype ι] {Δh : Matrix ι ι ℝ}
    {dt : ℝ} {gField mCurr mNext : GridMagField ι}
    (h : IsUndampedStabilizedCNStep Δh dt gField mCurr mNext) (i : ι) :
    ‖mNext i‖ = ‖mCurr i‖ := norm_eq_of_isCNPrecessionStep (h i)

/-- Weighted discrete-$L^2_h$ norm conservation for `IsUndampedStabilizedCNStep`. -/
theorem discreteMagL2Norm_eq_of_isUndampedStabilizedCNStep {ι : Type*} [Fintype ι] (w : ℝ)
    {Δh : Matrix ι ι ℝ} {dt : ℝ} {gField mCurr mNext : GridMagField ι}
    (h : IsUndampedStabilizedCNStep Δh dt gField mCurr mNext) :
    discreteMagL2Norm w mNext = discreteMagL2Norm w mCurr :=
  discreteMagL2Norm_eq_of_norm_eq w (norm_eq_of_isUndampedStabilizedCNStep h)

/-- Explicit-`g` Helmholtz-stabilized Crank–Nicolson step with
`gField = gridHelmholtzMag Δh dt mCurr`. -/
def IsExplicitGStabilizedStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr mNext : GridMagField ι) : Prop :=
  IsUndampedStabilizedCNStep Δh dt (gridHelmholtzMag Δh dt mCurr) mCurr mNext

/-- Unfolds `IsExplicitGStabilizedStep`. -/
theorem isExplicitGStabilizedStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr mNext : GridMagField ι) :
    IsExplicitGStabilizedStep Δh dt mCurr mNext ↔
      IsUndampedStabilizedCNStep Δh dt (gridHelmholtzMag Δh dt mCurr) mCurr mNext := Iff.rfl

/-- Explicit Cramer-rule / Cayley solver for `IsExplicitGStabilizedStep`. -/
noncomputable def explicitGStabilizedStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr : GridMagField ι) : GridMagField ι := fun i ↦
  let g := gridHelmholtzMag Δh dt mCurr
  let a := (dt / 2) * (Δh *ᵥ gridComp g 0) i
  let b := (dt / 2) * (Δh *ᵥ gridComp g 1) i
  let c := (dt / 2) * (Δh *ᵥ gridComp g 2) i
  WithLp.toLp 2 (cramerSolve a b c ((1 - crossSkewMatrix (magVecOf a b c)) *ᵥ
    WithLp.ofLp (mCurr i)))

/-- Unfolds `explicitGStabilizedStep`. -/
theorem explicitGStabilizedStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr : GridMagField ι) :
    explicitGStabilizedStep Δh dt mCurr = fun i ↦
      let g := gridHelmholtzMag Δh dt mCurr
      let a := (dt / 2) * (Δh *ᵥ gridComp g 0) i
      let b := (dt / 2) * (Δh *ᵥ gridComp g 1) i
      let c := (dt / 2) * (Δh *ᵥ gridComp g 2) i
      WithLp.toLp 2 (cramerSolve a b c ((1 - crossSkewMatrix (magVecOf a b c)) *ᵥ
        WithLp.ofLp (mCurr i))) := rfl

private lemma magVecOf_half_dt_mul {a b c dt : ℝ} :
    magVecOf ((dt / 2) * a) ((dt / 2) * b) ((dt / 2) * c) = (dt / 2) • magVecOf a b c := by
  ext j; fin_cases j <;> simp

/-- Unconditional unique solvability `IsExplicitGStabilizedStep Δh dt mCurr mNext ↔ mNext =
explicitGStabilizedStep Δh dt mCurr`. -/
theorem isExplicitGStabilizedStep_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr mNext : GridMagField ι) :
    IsExplicitGStabilizedStep Δh dt mCurr mNext ↔
      mNext = explicitGStabilizedStep Δh dt mCurr := by
  let g := gridHelmholtzMag Δh dt mCurr
  have heq : ∀ i, IsCNPrecessionStep (gridLaplacianMag Δh g i) dt (mCurr i) (mNext i) ↔
      mNext i = explicitGStabilizedStep Δh dt mCurr i := fun i ↦ by
    let a := (dt / 2) * (Δh *ᵥ gridComp g 0) i
    let b := (dt / 2) * (Δh *ᵥ gridComp g 1) i
    let c := (dt / 2) * (Δh *ᵥ gridComp g 2) i
    have hsm : (dt / 2) • gridLaplacianMag Δh g i = magVecOf a b c := by
      ext j; fin_cases j <;> simp [a, b, c]
    rw [isCNPrecessionStep_iff_matrix, hsm, ← step3CoeffMatrix_eq_one_add_crossSkewMatrix,
      step3CoeffMatrix_mulVec_eq_iff]
    exact ⟨fun hm ↦ (WithLp.ofLp_injective 2) hm, fun hm ↦ congrArg WithLp.ofLp hm⟩
  exact ⟨fun h ↦ funext fun i ↦ (heq i).mp (h i), fun h i ↦ (heq i).mpr (congrFun h i)⟩

/-- Unconditional unique existence of the `IsExplicitGStabilizedStep` update. -/
theorem existsUnique_isExplicitGStabilizedStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr : GridMagField ι) :
    ∃! mNext, IsExplicitGStabilizedStep Δh dt mCurr mNext :=
  ⟨explicitGStabilizedStep Δh dt mCurr,
    (isExplicitGStabilizedStep_iff Δh dt mCurr _).mpr rfl,
    fun _ h ↦ (isExplicitGStabilizedStep_iff Δh dt mCurr _).mp h⟩

/-- Pointwise Euclidean norm conservation for `IsExplicitGStabilizedStep`. -/
theorem norm_eq_of_isExplicitGStabilizedStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} {dt : ℝ} {mCurr mNext : GridMagField ι}
    (h : IsExplicitGStabilizedStep Δh dt mCurr mNext) (i : ι) :
    ‖mNext i‖ = ‖mCurr i‖ := norm_eq_of_isUndampedStabilizedCNStep h i

/-- Weighted discrete-$L^2_h$ norm conservation for `IsExplicitGStabilizedStep`. -/
theorem discreteMagL2Norm_eq_of_isExplicitGStabilizedStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℝ) {Δh : Matrix ι ι ℝ} {dt : ℝ} {mCurr mNext : GridMagField ι}
    (h : IsExplicitGStabilizedStep Δh dt mCurr mNext) :
    discreteMagL2Norm w mNext = discreteMagL2Norm w mCurr :=
  discreteMagL2Norm_eq_of_isUndampedStabilizedCNStep w h

/-- Implicit-`g` Helmholtz-stabilized Crank–Nicolson step with
`gField = gridHelmholtzMag Δh dt mNext`. -/
def IsImplicitGStabilizedStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr mNext : GridMagField ι) : Prop :=
  IsUndampedStabilizedCNStep Δh dt (gridHelmholtzMag Δh dt mNext) mCurr mNext

/-- Unfolds `IsImplicitGStabilizedStep`. -/
theorem isImplicitGStabilizedStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr mNext : GridMagField ι) :
    IsImplicitGStabilizedStep Δh dt mCurr mNext ↔
      IsUndampedStabilizedCNStep Δh dt (gridHelmholtzMag Δh dt mNext) mCurr mNext := Iff.rfl

/-- Pointwise Euclidean norm conservation for `IsImplicitGStabilizedStep`. -/
theorem norm_eq_of_isImplicitGStabilizedStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} {dt : ℝ} {mCurr mNext : GridMagField ι}
    (h : IsImplicitGStabilizedStep Δh dt mCurr mNext) (i : ι) :
    ‖mNext i‖ = ‖mCurr i‖ := norm_eq_of_isUndampedStabilizedCNStep h i

/-- Weighted discrete-$L^2_h$ norm conservation for `IsImplicitGStabilizedStep`. -/
theorem discreteMagL2Norm_eq_of_isImplicitGStabilizedStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℝ) {Δh : Matrix ι ι ℝ} {dt : ℝ} {mCurr mNext : GridMagField ι}
    (h : IsImplicitGStabilizedStep Δh dt mCurr mNext) :
    discreteMagL2Norm w mNext = discreteMagL2Norm w mCurr :=
  discreteMagL2Norm_eq_of_isUndampedStabilizedCNStep w h

/-- Damped semi-implicit Helmholtz-stabilized Crank–Nicolson step with Gilbert damping `α`:
`mNext i - mCurr i = -dt • (((mNext i + mCurr i) / 2) × (Δ_h gField) i) -
(α * dt) • (((mNext i + mCurr i) / 2) × (mCurr i × (Δ_h gField) i))`. -/
def IsDampedStabilizedCNStep {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α dt : ℝ)
    (gField mCurr mNext : GridMagField ι) : Prop :=
  ∀ i, mNext i - mCurr i =
    -dt • magCross ((1 / 2 : ℝ) • (mNext i + mCurr i)) (gridLaplacianMag Δh gField i) -
      (α * dt) • magCross ((1 / 2 : ℝ) • (mNext i + mCurr i))
        (magCross (mCurr i) (gridLaplacianMag Δh gField i))

/-- Unfolds `IsDampedStabilizedCNStep`. -/
theorem isDampedStabilizedCNStep_def {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α dt : ℝ)
    (gField mCurr mNext : GridMagField ι) : IsDampedStabilizedCNStep Δh α dt gField mCurr mNext ↔
      ∀ i, mNext i - mCurr i =
        -dt • magCross ((1 / 2 : ℝ) • (mNext i + mCurr i)) (gridLaplacianMag Δh gField i) -
          (α * dt) • magCross ((1 / 2 : ℝ) • (mNext i + mCurr i))
            (magCross (mCurr i) (gridLaplacianMag Δh gField i)) := Iff.rfl

/-- Equivalence between `IsDampedStabilizedCNStep` and pointwise `IsCNPrecessionStep` around the
effective damped precession vector `Δ_h gField i + α • (mCurr i × Δ_h gField i)`. -/
theorem isDampedStabilizedCNStep_iff_isCNPrecessionStep {ι : Type*} [Fintype ι]
    (Δh : Matrix ι ι ℝ) (α dt : ℝ) (gField mCurr mNext : GridMagField ι) :
    IsDampedStabilizedCNStep Δh α dt gField mCurr mNext ↔
      ∀ i, IsCNPrecessionStep
        (gridLaplacianMag Δh gField i + α • magCross (mCurr i) (gridLaplacianMag Δh gField i))
        dt (mCurr i) (mNext i) := by
  refine forall_congr' fun i ↦ ?_; rw [isCNPrecessionStep_def]
  have hrhs :
      -dt • magCross ((1 / 2 : ℝ) • (mNext i + mCurr i))
        (gridLaplacianMag Δh gField i + α • magCross (mCurr i) (gridLaplacianMag Δh gField i)) =
      -dt • magCross ((1 / 2 : ℝ) • (mNext i + mCurr i)) (gridLaplacianMag Δh gField i) -
        (α * dt) • magCross ((1 / 2 : ℝ) • (mNext i + mCurr i))
          (magCross (mCurr i) (gridLaplacianMag Δh gField i)) := by
    rw [magCross_add_right, magCross_smul_right, smul_add, neg_smul, neg_smul, smul_smul,
      mul_comm dt α, sub_eq_add_neg, ← neg_smul]
  rw [hrhs]

/-- At `α = 0`, `IsDampedStabilizedCNStep` reduces to `IsUndampedStabilizedCNStep`. -/
@[simp] theorem isDampedStabilizedCNStep_zero_alpha {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ)
    (dt : ℝ) (gField mCurr mNext : GridMagField ι) :
    IsDampedStabilizedCNStep Δh 0 dt gField mCurr mNext ↔
      IsUndampedStabilizedCNStep Δh dt gField mCurr mNext := by
  rw [isDampedStabilizedCNStep_iff_isCNPrecessionStep, isUndampedStabilizedCNStep_def]; simp

/-- Pointwise Euclidean norm conservation for `IsDampedStabilizedCNStep`. -/
theorem norm_eq_of_isDampedStabilizedCNStep {ι : Type*} [Fintype ι] {Δh : Matrix ι ι ℝ}
    {α dt : ℝ} {gField mCurr mNext : GridMagField ι}
    (h : IsDampedStabilizedCNStep Δh α dt gField mCurr mNext) (i : ι) :
    ‖mNext i‖ = ‖mCurr i‖ :=
  norm_eq_of_isCNPrecessionStep ((isDampedStabilizedCNStep_iff_isCNPrecessionStep _ _ _ _ _ _).mp
    h i)

/-- Weighted discrete-$L^2_h$ norm conservation for `IsDampedStabilizedCNStep`. -/
theorem discreteMagL2Norm_eq_of_isDampedStabilizedCNStep {ι : Type*} [Fintype ι] (w : ℝ)
    {Δh : Matrix ι ι ℝ} {α dt : ℝ} {gField mCurr mNext : GridMagField ι}
    (h : IsDampedStabilizedCNStep Δh α dt gField mCurr mNext) :
    discreteMagL2Norm w mNext = discreteMagL2Norm w mCurr :=
  discreteMagL2Norm_eq_of_norm_eq w (norm_eq_of_isDampedStabilizedCNStep h)

end ComparisonSchemes

/-! ### Part 3: Three-Step Fractional Gauss–Seidel Scheme Without Damping -/

section UndampedFractionalScheme

/-- Shared pointwise right-hand side vector `v + (dt / 2) (g × v)` for the undamped
fractional-step systems. -/
noncomputable def undampedStepRHS (dt g0 g1 g2 : ℝ) (v : MagVec) : Fin 3 → ℝ :=
  ![v 0 + (dt / 2) * (g1 * v 2 - g2 * v 1), v 1 + (dt / 2) * (g2 * v 0 - g0 * v 2),
    v 2 + (dt / 2) * (g0 * v 1 - g1 * v 0)]

/-- Unfolds `undampedStepRHS`. -/
theorem undampedStepRHS_def (dt g0 g1 g2 : ℝ) (v : MagVec) :
    undampedStepRHS dt g0 g1 g2 v = ![v 0 + (dt / 2) * (g1 * v 2 - g2 * v 1),
      v 1 + (dt / 2) * (g2 * v 0 - g0 * v 2), v 2 + (dt / 2) * (g0 * v 1 - g1 * v 0)] := rfl

/-- Stage 1 linear system of the undamped three-step fractional Gauss–Seidel scheme. -/
def IsUndampedStep1Sys {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (dt : ℝ)
    (gCurr mCurr mStep1 : GridMagField ι) : Prop :=
  ∀ i, step1CoeffMatrix ((dt / 2) * (Δh *ᵥ gridComp gCurr 1) i)
      ((dt / 2) * (Δh *ᵥ gridComp gCurr 2) i) *ᵥ WithLp.ofLp (mStep1 i) =
      undampedStepRHS dt ((Δh *ᵥ gridComp gCurr 0) i) ((Δh *ᵥ gridComp gCurr 1) i)
        ((Δh *ᵥ gridComp gCurr 2) i) (mCurr i)

/-- Stage 2 linear system of the undamped three-step fractional Gauss–Seidel scheme, substituting
the updated Helmholtz component `g1Next`. -/
def IsUndampedStep2Sys {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (dt : ℝ)
    (gCurr : GridMagField ι) (g1Next : ι → ℝ) (mCurr mStep2 : GridMagField ι) : Prop :=
  ∀ i, step2CoeffMatrix ((dt / 2) * (Δh *ᵥ g1Next) i) ((dt / 2) * (Δh *ᵥ gridComp gCurr 1) i)
      ((dt / 2) * (Δh *ᵥ gridComp gCurr 2) i) *ᵥ WithLp.ofLp (mStep2 i) =
      undampedStepRHS dt ((Δh *ᵥ g1Next) i) ((Δh *ᵥ gridComp gCurr 1) i)
        ((Δh *ᵥ gridComp gCurr 2) i) (mCurr i)

/-- Stage 3 linear system of the undamped three-step fractional Gauss–Seidel scheme, substituting
both `g1Next` and `g2Next` while keeping the third Helmholtz component at time level `n`. -/
def IsUndampedStep3Sys {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (dt : ℝ)
    (gCurr : GridMagField ι) (g1Next g2Next : ι → ℝ) (mCurr mNext : GridMagField ι) : Prop :=
  ∀ i, step3CoeffMatrix ((dt / 2) * (Δh *ᵥ g1Next) i) ((dt / 2) * (Δh *ᵥ g2Next) i)
      ((dt / 2) * (Δh *ᵥ gridComp gCurr 2) i) *ᵥ WithLp.ofLp (mNext i) =
      undampedStepRHS dt ((Δh *ᵥ g1Next) i) ((Δh *ᵥ g2Next) i)
        ((Δh *ᵥ gridComp gCurr 2) i) (mCurr i)

private lemma undampedStepRHS_eq_one_sub_crossSkewMatrix (dt g0 g1 g2 : ℝ) (v : MagVec) :
    undampedStepRHS dt g0 g1 g2 v =
      (1 - crossSkewMatrix (magVecOf ((dt / 2) * g0) ((dt / 2) * g1) ((dt / 2) * g2))) *ᵥ
        WithLp.ofLp v := by
  ext j; fin_cases j <;>
    simp [undampedStepRHS, crossSkewMatrix_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring

/-- Equivalence between the third undamped fractional-step system and pointwise Crank–Nicolson
precession around the mixed exchange vector `((Δ_h g1Next) i, (Δ_h g2Next) i, (Δ_h gCurr_2) i)`. -/
theorem isUndampedStep3Sys_iff_isCNPrecessionStep {ι : Type*} [Fintype ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (gCurr : GridMagField ι) (g1Next g2Next : ι → ℝ)
    (mCurr mNext : GridMagField ι) :
    IsUndampedStep3Sys Δh dt gCurr g1Next g2Next mCurr mNext ↔
      ∀ i, IsCNPrecessionStep
        (magVecOf ((Δh *ᵥ g1Next) i) ((Δh *ᵥ g2Next) i) ((Δh *ᵥ gridComp gCurr 2) i))
        dt (mCurr i) (mNext i) := by
  refine forall_congr' fun i ↦ ?_
  rw [isCNPrecessionStep_iff_matrix, ← magVecOf_half_dt_mul,
    ← step3CoeffMatrix_eq_one_add_crossSkewMatrix, undampedStepRHS_eq_one_sub_crossSkewMatrix]

/-- Full relational predicate for one step `mCurr ↦ mNext` of the undamped three-step fractional
Gauss–Seidel scheme. -/
def IsUndampedFractionalStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr mNext : GridMagField ι) : Prop :=
  ∃ (gCurr mStep1 : GridMagField ι) (g1Next : ι → ℝ)
    (mStep2 : GridMagField ι) (g2Next : ι → ℝ),
    (∀ c : Fin 3, (1 - dt • Δh) *ᵥ gridComp gCurr c = gridComp mCurr c) ∧
      IsUndampedStep1Sys Δh dt gCurr mCurr mStep1 ∧ (1 - dt • Δh) *ᵥ g1Next = gridComp mStep1 0 ∧
      IsUndampedStep2Sys Δh dt gCurr g1Next mCurr mStep2 ∧
      (1 - dt • Δh) *ᵥ g2Next = gridComp mStep2 1 ∧
      IsUndampedStep3Sys Δh dt gCurr g1Next g2Next mCurr mNext

/-- Unfolds `IsUndampedFractionalStep`. -/
theorem isUndampedFractionalStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr mNext : GridMagField ι) :
    IsUndampedFractionalStep Δh dt mCurr mNext ↔
      ∃ (gCurr mStep1 : GridMagField ι) (g1Next : ι → ℝ)
        (mStep2 : GridMagField ι) (g2Next : ι → ℝ),
        (∀ c : Fin 3, (1 - dt • Δh) *ᵥ gridComp gCurr c = gridComp mCurr c) ∧
          IsUndampedStep1Sys Δh dt gCurr mCurr mStep1 ∧
          (1 - dt • Δh) *ᵥ g1Next = gridComp mStep1 0 ∧
          IsUndampedStep2Sys Δh dt gCurr g1Next mCurr mStep2 ∧
          (1 - dt • Δh) *ᵥ g2Next = gridComp mStep2 1 ∧
          IsUndampedStep3Sys Δh dt gCurr g1Next g2Next mCurr mNext := Iff.rfl

/-- First-stage magnetization field of the undamped fractional-step solver. -/
noncomputable def undampedStage1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr : GridMagField ι) : GridMagField ι :=
  let gCurr := gridHelmholtzMag Δh dt mCurr
  fun i ↦ WithLp.toLp 2 (step1Solve ((dt / 2) * (Δh *ᵥ gridComp gCurr 1) i)
    ((dt / 2) * (Δh *ᵥ gridComp gCurr 2) i)
    (undampedStepRHS dt ((Δh *ᵥ gridComp gCurr 0) i)
      ((Δh *ᵥ gridComp gCurr 1) i) ((Δh *ᵥ gridComp gCurr 2) i) (mCurr i)))

/-- Updated first Helmholtz component `g_1^{n+1}` in the undamped fractional-step solver. -/
noncomputable def undampedG1Next {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr : GridMagField ι) : ι → ℝ :=
  helmholtzSolve Δh dt (gridComp (undampedStage1 Δh dt mCurr) 0)

/-- Second-stage magnetization field of the undamped fractional-step solver. -/
noncomputable def undampedStage2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr : GridMagField ι) : GridMagField ι :=
  let gCurr := gridHelmholtzMag Δh dt mCurr
  let g1Next := undampedG1Next Δh dt mCurr
  fun i ↦ WithLp.toLp 2 (step2Solve ((dt / 2) * (Δh *ᵥ g1Next) i)
    ((dt / 2) * (Δh *ᵥ gridComp gCurr 1) i) ((dt / 2) * (Δh *ᵥ gridComp gCurr 2) i)
    (undampedStepRHS dt ((Δh *ᵥ g1Next) i)
      ((Δh *ᵥ gridComp gCurr 1) i) ((Δh *ᵥ gridComp gCurr 2) i) (mCurr i)))

/-- Updated second Helmholtz component `g_2^{n+1}` in the undamped fractional-step solver. -/
noncomputable def undampedG2Next {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr : GridMagField ι) : ι → ℝ :=
  helmholtzSolve Δh dt (gridComp (undampedStage2 Δh dt mCurr) 1)

/-- Total explicit time-stepping operator of the undamped three-step fractional Gauss–Seidel
scheme, implemented via `helmholtzSolve`, `step1Solve`, `step2Solve`, and `cramerSolve`. -/
noncomputable def undampedFractionalStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr : GridMagField ι) : GridMagField ι :=
  let gCurr := gridHelmholtzMag Δh dt mCurr
  let g1Next := undampedG1Next Δh dt mCurr
  let g2Next := undampedG2Next Δh dt mCurr
  fun i ↦ WithLp.toLp 2 (cramerSolve ((dt / 2) * (Δh *ᵥ g1Next) i)
    ((dt / 2) * (Δh *ᵥ g2Next) i) ((dt / 2) * (Δh *ᵥ gridComp gCurr 2) i)
    (undampedStepRHS dt ((Δh *ᵥ g1Next) i)
      ((Δh *ᵥ g2Next) i) ((Δh *ᵥ gridComp gCurr 2) i) (mCurr i)))

/-- Unconditional unique solvability of the undamped three-step fractional Gauss–Seidel scheme
whenever `IsNegSemidefLaplacian Δh` and `0 ≤ dt`. -/
theorem isUndampedFractionalStep_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt)
    (mCurr mNext : GridMagField ι) :
    IsUndampedFractionalStep Δh dt mCurr mNext ↔ mNext = undampedFractionalStep Δh dt mCurr := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨gCurr', mStep1', g1Next', mStep2', g2Next', hg, h1, hg1, h2, hg2, h3⟩
    obtain rfl : gCurr' = gridHelmholtzMag Δh dt mCurr :=
      (one_sub_smul_mulVec_gridComp_eq_iff hL hdt gCurr' mCurr).mp hg
    obtain rfl : mStep1' = undampedStage1 Δh dt mCurr := funext fun i ↦
      (WithLp.ofLp_injective 2) ((step1CoeffMatrix_mulVec_eq_iff _ _ _ _).mp (h1 i))
    obtain rfl : g1Next' = undampedG1Next Δh dt mCurr :=
      (one_sub_smul_mulVec_eq_iff hL hdt g1Next' _).mp hg1
    obtain rfl : mStep2' = undampedStage2 Δh dt mCurr := funext fun i ↦
      (WithLp.ofLp_injective 2) ((step2CoeffMatrix_mulVec_eq_iff _ _ _ _ _).mp (h2 i))
    obtain rfl : g2Next' = undampedG2Next Δh dt mCurr :=
      (one_sub_smul_mulVec_eq_iff hL hdt g2Next' _).mp hg2
    exact funext fun i ↦ (WithLp.ofLp_injective 2)
      ((step3CoeffMatrix_mulVec_eq_iff _ _ _ _ _).mp (h3 i))
  · subst h
    refine ⟨gridHelmholtzMag Δh dt mCurr, undampedStage1 Δh dt mCurr,
      undampedG1Next Δh dt mCurr, undampedStage2 Δh dt mCurr, undampedG2Next Δh dt mCurr,
      fun c ↦ one_sub_smul_mulVec_gridComp_gridHelmholtzMag hL hdt mCurr c,
      fun i ↦ (step1CoeffMatrix_mulVec_eq_iff _ _ _ _).mpr rfl,
      (one_sub_smul_mulVec_eq_iff hL hdt _ _).mpr rfl,
      fun i ↦ (step2CoeffMatrix_mulVec_eq_iff _ _ _ _ _).mpr rfl,
      (one_sub_smul_mulVec_eq_iff hL hdt _ _).mpr rfl,
      fun i ↦ (step3CoeffMatrix_mulVec_eq_iff _ _ _ _ _).mpr rfl⟩

/-- Unconditional unique existence of the undamped fractional-step solution. -/
theorem existsUnique_isUndampedFractionalStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt)
    (mCurr : GridMagField ι) : ∃! mNext, IsUndampedFractionalStep Δh dt mCurr mNext :=
  ⟨undampedFractionalStep Δh dt mCurr, (isUndampedFractionalStep_iff hL hdt mCurr _).mpr rfl,
    fun _ h ↦ (isUndampedFractionalStep_iff hL hdt mCurr _).mp h⟩

/-- Mixed-field Crank–Nicolson precession identity satisfied by `undampedFractionalStep`: the
third stage satisfies `IsCNPrecessionStep` around `(Δ_h g1Next, Δ_h g2Next, Δ_h g3Curr)`. -/
theorem isCNPrecessionStep_undampedFractionalStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr : GridMagField ι) (i : ι) :
    let g1Next := undampedG1Next Δh dt mCurr
    let g2Next := undampedG2Next Δh dt mCurr
    let g3Curr := gridComp (gridHelmholtzMag Δh dt mCurr) 2
    IsCNPrecessionStep (magVecOf ((Δh *ᵥ g1Next) i) ((Δh *ᵥ g2Next) i) ((Δh *ᵥ g3Curr) i))
      dt (mCurr i) (undampedFractionalStep Δh dt mCurr i) := by
  refine (isUndampedStep3Sys_iff_isCNPrecessionStep Δh dt _ _ _ mCurr
    (undampedFractionalStep Δh dt mCurr)).mp ?_ i
  intro j; exact (step3CoeffMatrix_mulVec_eq_iff _ _ _ _ _).mpr rfl

/-- Exact single-step pointwise Euclidean norm preservation of `undampedFractionalStep`. -/
theorem norm_undampedFractionalStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr : GridMagField ι) (i : ι) :
    ‖undampedFractionalStep Δh dt mCurr i‖ = ‖mCurr i‖ :=
  norm_eq_of_isCNPrecessionStep (isCNPrecessionStep_undampedFractionalStep Δh dt mCurr i)

/-- Exact multi-step pointwise Euclidean norm preservation of `undampedFractionalStep`. -/
theorem norm_iterate_undampedFractionalStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (m₀ : GridMagField ι) (n : ℕ) (i : ι) :
    ‖(undampedFractionalStep Δh dt)^[n] m₀ i‖ = ‖m₀ i‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', norm_undampedFractionalStep, ih]

/-- Exact multi-step weighted discrete-$L^2_h$ norm preservation of `undampedFractionalStep`. -/
theorem discreteMagL2Norm_iterate_undampedFractionalStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℝ) (Δh : Matrix ι ι ℝ) (dt : ℝ) (m₀ : GridMagField ι) (n : ℕ) :
    discreteMagL2Norm w ((undampedFractionalStep Δh dt)^[n] m₀) = discreteMagL2Norm w m₀ :=
  discreteMagL2Norm_eq_of_norm_eq w (norm_iterate_undampedFractionalStep Δh dt m₀ n)

/-- Exact unit-sphere invariance across all time steps of `undampedFractionalStep`. -/
theorem norm_iterate_undampedFractionalStep_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) {m₀ : GridMagField ι} (hm₀ : ∀ i, ‖m₀ i‖ = 1)
    (n : ℕ) (i : ι) : ‖(undampedFractionalStep Δh dt)^[n] m₀ i‖ = 1 := by
  rw [norm_iterate_undampedFractionalStep, hm₀]

end UndampedFractionalScheme

/-! ### Part 4: Three-Step Fractional Gauss–Seidel Scheme With Gilbert Damping -/

section DampedFractionalScheme

/-- Shared pointwise right-hand side vector `(b_1^n, b_2^n, b_3^n)` for the damped
fractional-step systems, matching `(I - (dt / 2) S_{w + α (v × w)}) v`. -/
noncomputable def dampedStepRHS (α dt g0 g1 g2 : ℝ) (v : MagVec) : Fin 3 → ℝ :=
  let m0 := v 0; let m1 := v 1; let m2 := v 2
  ![m0 + (1 / 2 : ℝ) * dt * (g1 * m2 - g2 * m1) +
      (1 / 2 : ℝ) * α * dt * ((m2 * g0 - m0 * g2) * m2 - (m0 * g1 - m1 * g0) * m1),
    m1 + (1 / 2 : ℝ) * dt * (g2 * m0 - g0 * m2) +
      (1 / 2 : ℝ) * α * dt * ((m0 * g1 - m1 * g0) * m0 - (m1 * g2 - m2 * g1) * m2),
    m2 + (1 / 2 : ℝ) * dt * (g0 * m1 - g1 * m0) +
      (1 / 2 : ℝ) * α * dt * ((m1 * g2 - m2 * g1) * m1 - (m2 * g0 - m0 * g2) * m0)]

/-- Unfolds `dampedStepRHS`. -/
theorem dampedStepRHS_def (α dt g0 g1 g2 : ℝ) (v : MagVec) :
    dampedStepRHS α dt g0 g1 g2 v =
      let m0 := v 0; let m1 := v 1; let m2 := v 2
      ![m0 + (1 / 2 : ℝ) * dt * (g1 * m2 - g2 * m1) +
          (1 / 2 : ℝ) * α * dt * ((m2 * g0 - m0 * g2) * m2 - (m0 * g1 - m1 * g0) * m1),
        m1 + (1 / 2 : ℝ) * dt * (g2 * m0 - g0 * m2) +
          (1 / 2 : ℝ) * α * dt * ((m0 * g1 - m1 * g0) * m0 - (m1 * g2 - m2 * g1) * m2),
        m2 + (1 / 2 : ℝ) * dt * (g0 * m1 - g1 * m0) +
          (1 / 2 : ℝ) * α * dt * ((m1 * g2 - m2 * g1) * m1 - (m2 * g0 - m0 * g2) * m0)] := rfl

private lemma dampedStepRHS_zero_alpha (dt g0 g1 g2 : ℝ) (v : MagVec) :
    dampedStepRHS 0 dt g0 g1 g2 v = undampedStepRHS dt g0 g1 g2 v := by
  ext j; fin_cases j <;> (dsimp [dampedStepRHS, undampedStepRHS]; ring)

/-- Damped Stage 1 auxiliary component `h_2^n`. -/
def dampedStep1H2 {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α : ℝ)
    (gCurr mCurr : GridMagField ι) (i : ι) : ℝ :=
  (Δh *ᵥ gridComp gCurr 1) i +
    α * (mCurr i 2 * (Δh *ᵥ gridComp gCurr 0) i - mCurr i 0 * (Δh *ᵥ gridComp gCurr 2) i)

/-- Unfolds `dampedStep1H2`. -/
theorem dampedStep1H2_def {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α : ℝ)
    (gCurr mCurr : GridMagField ι) (i : ι) : dampedStep1H2 Δh α gCurr mCurr i =
      (Δh *ᵥ gridComp gCurr 1) i +
        α * (mCurr i 2 * (Δh *ᵥ gridComp gCurr 0) i - mCurr i 0 * (Δh *ᵥ gridComp gCurr 2) i) :=
  rfl

/-- Damped Stage 1 auxiliary component `h_3^n`. -/
def dampedStep1H3 {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α : ℝ)
    (gCurr mCurr : GridMagField ι) (i : ι) : ℝ :=
  (Δh *ᵥ gridComp gCurr 2) i +
    α * (mCurr i 0 * (Δh *ᵥ gridComp gCurr 1) i - mCurr i 1 * (Δh *ᵥ gridComp gCurr 0) i)

/-- Unfolds `dampedStep1H3`. -/
theorem dampedStep1H3_def {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α : ℝ)
    (gCurr mCurr : GridMagField ι) (i : ι) : dampedStep1H3 Δh α gCurr mCurr i =
      (Δh *ᵥ gridComp gCurr 2) i +
        α * (mCurr i 0 * (Δh *ᵥ gridComp gCurr 1) i - mCurr i 1 * (Δh *ᵥ gridComp gCurr 0) i) :=
  rfl

/-- Damped Stage 1 right-hand side vector `(b_1^n, b_2^n, b_3^n)` at grid node `i`. -/
noncomputable def dampedStep1RHS {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α dt : ℝ)
    (gCurr mCurr : GridMagField ι) (i : ι) : Fin 3 → ℝ :=
  dampedStepRHS α dt ((Δh *ᵥ gridComp gCurr 0) i) ((Δh *ᵥ gridComp gCurr 1) i)
    ((Δh *ᵥ gridComp gCurr 2) i) (mCurr i)

/-- Unfolds `dampedStep1RHS`. -/
theorem dampedStep1RHS_def {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α dt : ℝ)
    (gCurr mCurr : GridMagField ι) (i : ι) :
    dampedStep1RHS Δh α dt gCurr mCurr i = dampedStepRHS α dt ((Δh *ᵥ gridComp gCurr 0) i)
      ((Δh *ᵥ gridComp gCurr 1) i) ((Δh *ᵥ gridComp gCurr 2) i) (mCurr i) := rfl

/-- Stage 1 linear system of the damped three-step fractional Gauss–Seidel scheme. -/
def IsDampedStep1Sys {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α dt : ℝ)
    (gCurr mCurr mStep1 : GridMagField ι) : Prop :=
  ∀ i, step1CoeffMatrix ((dt / 2) * dampedStep1H2 Δh α gCurr mCurr i)
      ((dt / 2) * dampedStep1H3 Δh α gCurr mCurr i) *ᵥ WithLp.ofLp (mStep1 i) =
      dampedStep1RHS Δh α dt gCurr mCurr i

/-- Damped Stage 2 auxiliary component `h_1^{n+1}`. -/
def dampedStep2H1 {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α : ℝ)
    (gCurr : GridMagField ι) (g1Next : ι → ℝ) (mCurr : GridMagField ι) (i : ι) : ℝ :=
  (Δh *ᵥ g1Next) i +
    α * (mCurr i 1 * (Δh *ᵥ gridComp gCurr 2) i - mCurr i 2 * (Δh *ᵥ gridComp gCurr 1) i)

/-- Unfolds `dampedStep2H1`. -/
theorem dampedStep2H1_def {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α : ℝ)
    (gCurr : GridMagField ι) (g1Next : ι → ℝ) (mCurr : GridMagField ι) (i : ι) :
    dampedStep2H1 Δh α gCurr g1Next mCurr i = (Δh *ᵥ g1Next) i +
      α * (mCurr i 1 * (Δh *ᵥ gridComp gCurr 2) i - mCurr i 2 * (Δh *ᵥ gridComp gCurr 1) i) := rfl

/-- Damped Stage 2 auxiliary component `h_2^n`. -/
def dampedStep2H2 {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α : ℝ)
    (gCurr mCurr : GridMagField ι) (i : ι) : ℝ :=
  (Δh *ᵥ gridComp gCurr 1) i +
    α * (mCurr i 2 * (Δh *ᵥ gridComp gCurr 0) i - mCurr i 0 * (Δh *ᵥ gridComp gCurr 2) i)

/-- Unfolds `dampedStep2H2`. -/
theorem dampedStep2H2_def {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α : ℝ)
    (gCurr mCurr : GridMagField ι) (i : ι) : dampedStep2H2 Δh α gCurr mCurr i =
      (Δh *ᵥ gridComp gCurr 1) i +
        α * (mCurr i 2 * (Δh *ᵥ gridComp gCurr 0) i - mCurr i 0 * (Δh *ᵥ gridComp gCurr 2) i) :=
  rfl

/-- Damped Stage 2 auxiliary component `h_3^n`. -/
def dampedStep2H3 {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α : ℝ)
    (gCurr mCurr : GridMagField ι) (i : ι) : ℝ :=
  (Δh *ᵥ gridComp gCurr 2) i +
    α * (mCurr i 0 * (Δh *ᵥ gridComp gCurr 1) i - mCurr i 1 * (Δh *ᵥ gridComp gCurr 0) i)

/-- Unfolds `dampedStep2H3`. -/
theorem dampedStep2H3_def {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α : ℝ)
    (gCurr mCurr : GridMagField ι) (i : ι) : dampedStep2H3 Δh α gCurr mCurr i =
      (Δh *ᵥ gridComp gCurr 2) i +
        α * (mCurr i 0 * (Δh *ᵥ gridComp gCurr 1) i - mCurr i 1 * (Δh *ᵥ gridComp gCurr 0) i) :=
  rfl

/-- Damped Stage 2 right-hand side vector `(b_1^n, b_2^n, b_3^n)` at grid node `i`. -/
noncomputable def dampedStep2RHS {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α dt : ℝ)
    (gCurr : GridMagField ι) (g1Next : ι → ℝ) (mCurr : GridMagField ι) (i : ι) : Fin 3 → ℝ :=
  dampedStepRHS α dt ((Δh *ᵥ g1Next) i) ((Δh *ᵥ gridComp gCurr 1) i)
    ((Δh *ᵥ gridComp gCurr 2) i) (mCurr i)

/-- Unfolds `dampedStep2RHS`. -/
theorem dampedStep2RHS_def {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α dt : ℝ)
    (gCurr : GridMagField ι) (g1Next : ι → ℝ) (mCurr : GridMagField ι) (i : ι) :
    dampedStep2RHS Δh α dt gCurr g1Next mCurr i = dampedStepRHS α dt ((Δh *ᵥ g1Next) i)
      ((Δh *ᵥ gridComp gCurr 1) i) ((Δh *ᵥ gridComp gCurr 2) i) (mCurr i) := rfl

/-- Stage 2 linear system of the damped three-step fractional Gauss–Seidel scheme. -/
def IsDampedStep2Sys {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α dt : ℝ)
    (gCurr : GridMagField ι) (g1Next : ι → ℝ) (mCurr mStep2 : GridMagField ι) : Prop :=
  ∀ i, step2CoeffMatrix ((dt / 2) * dampedStep2H1 Δh α gCurr g1Next mCurr i)
      ((dt / 2) * dampedStep2H2 Δh α gCurr mCurr i)
      ((dt / 2) * dampedStep2H3 Δh α gCurr mCurr i) *ᵥ WithLp.ofLp (mStep2 i) =
      dampedStep2RHS Δh α dt gCurr g1Next mCurr i

/-- Damped Stage 3 auxiliary component `h_1^{n+1}`. -/
def dampedStep3H1 {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α : ℝ)
    (gCurr : GridMagField ι) (g1Next g2Next : ι → ℝ) (mCurr : GridMagField ι) (i : ι) : ℝ :=
  (Δh *ᵥ g1Next) i +
    α * (mCurr i 1 * (Δh *ᵥ gridComp gCurr 2) i - mCurr i 2 * (Δh *ᵥ g2Next) i)

/-- Unfolds `dampedStep3H1`. -/
theorem dampedStep3H1_def {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α : ℝ)
    (gCurr : GridMagField ι) (g1Next g2Next : ι → ℝ) (mCurr : GridMagField ι) (i : ι) :
    dampedStep3H1 Δh α gCurr g1Next g2Next mCurr i = (Δh *ᵥ g1Next) i +
      α * (mCurr i 1 * (Δh *ᵥ gridComp gCurr 2) i - mCurr i 2 * (Δh *ᵥ g2Next) i) := rfl

/-- Damped Stage 3 auxiliary component `h_2^{n+1}`. -/
def dampedStep3H2 {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α : ℝ)
    (gCurr : GridMagField ι) (g1Next g2Next : ι → ℝ) (mCurr : GridMagField ι) (i : ι) : ℝ :=
  (Δh *ᵥ g2Next) i +
    α * (mCurr i 2 * (Δh *ᵥ g1Next) i - mCurr i 0 * (Δh *ᵥ gridComp gCurr 2) i)

/-- Unfolds `dampedStep3H2`. -/
theorem dampedStep3H2_def {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α : ℝ)
    (gCurr : GridMagField ι) (g1Next g2Next : ι → ℝ) (mCurr : GridMagField ι) (i : ι) :
    dampedStep3H2 Δh α gCurr g1Next g2Next mCurr i = (Δh *ᵥ g2Next) i +
      α * (mCurr i 2 * (Δh *ᵥ g1Next) i - mCurr i 0 * (Δh *ᵥ gridComp gCurr 2) i) := rfl

/-- Damped Stage 3 auxiliary component `h_3^n`. -/
def dampedStep3H3 {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α : ℝ)
    (gCurr : GridMagField ι) (g1Next g2Next : ι → ℝ) (mCurr : GridMagField ι) (i : ι) : ℝ :=
  (Δh *ᵥ gridComp gCurr 2) i +
    α * (mCurr i 0 * (Δh *ᵥ g2Next) i - mCurr i 1 * (Δh *ᵥ g1Next) i)

/-- Unfolds `dampedStep3H3`. -/
theorem dampedStep3H3_def {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α : ℝ)
    (gCurr : GridMagField ι) (g1Next g2Next : ι → ℝ) (mCurr : GridMagField ι) (i : ι) :
    dampedStep3H3 Δh α gCurr g1Next g2Next mCurr i = (Δh *ᵥ gridComp gCurr 2) i +
      α * (mCurr i 0 * (Δh *ᵥ g2Next) i - mCurr i 1 * (Δh *ᵥ g1Next) i) := rfl

/-- Damped Stage 3 right-hand side vector `(b_1^n, b_2^n, b_3^n)` at grid node `i`. -/
noncomputable def dampedStep3RHS {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α dt : ℝ)
    (gCurr : GridMagField ι) (g1Next g2Next : ι → ℝ) (mCurr : GridMagField ι) (i : ι) :
    Fin 3 → ℝ :=
  dampedStepRHS α dt ((Δh *ᵥ g1Next) i) ((Δh *ᵥ g2Next) i)
    ((Δh *ᵥ gridComp gCurr 2) i) (mCurr i)

/-- Unfolds `dampedStep3RHS`. -/
theorem dampedStep3RHS_def {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α dt : ℝ)
    (gCurr : GridMagField ι) (g1Next g2Next : ι → ℝ) (mCurr : GridMagField ι) (i : ι) :
    dampedStep3RHS Δh α dt gCurr g1Next g2Next mCurr i = dampedStepRHS α dt ((Δh *ᵥ g1Next) i)
      ((Δh *ᵥ g2Next) i) ((Δh *ᵥ gridComp gCurr 2) i) (mCurr i) := rfl

/-- Stage 3 linear system of the damped three-step fractional Gauss–Seidel scheme. -/
def IsDampedStep3Sys {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α dt : ℝ)
    (gCurr : GridMagField ι) (g1Next g2Next : ι → ℝ) (mCurr mNext : GridMagField ι) : Prop :=
  ∀ i, step3CoeffMatrix ((dt / 2) * dampedStep3H1 Δh α gCurr g1Next g2Next mCurr i)
      ((dt / 2) * dampedStep3H2 Δh α gCurr g1Next g2Next mCurr i)
      ((dt / 2) * dampedStep3H3 Δh α gCurr g1Next g2Next mCurr i) *ᵥ WithLp.ofLp (mNext i) =
      dampedStep3RHS Δh α dt gCurr g1Next g2Next mCurr i

/-- Exact algebraic identification of `(dampedStep3H1, dampedStep3H2, dampedStep3H3)` with the
three Cartesian coordinates of `w_i + α • (mCurr i × w_i)` where
`w_i = ((Δ_h g1Next) i, (Δ_h g2Next) i, (Δ_h gCurr_2) i)`. -/
theorem dampedStep3H_eq_effField {ι : Type*} [Fintype ι] (Δh : Matrix ι ι ℝ) (α : ℝ)
    (gCurr : GridMagField ι) (g1Next g2Next : ι → ℝ) (mCurr : GridMagField ι) (i : ι) :
    let w := magVecOf ((Δh *ᵥ g1Next) i) ((Δh *ᵥ g2Next) i) ((Δh *ᵥ gridComp gCurr 2) i)
    let h := w + α • magCross (mCurr i) w
    (dampedStep3H1 Δh α gCurr g1Next g2Next mCurr i,
      dampedStep3H2 Δh α gCurr g1Next g2Next mCurr i,
      dampedStep3H3 Δh α gCurr g1Next g2Next mCurr i) = (h 0, h 1, h 2) := by
  simp [dampedStep3H1, dampedStep3H2, dampedStep3H3]

/-- Key algebraic identity for Stage 3: the damped right-hand side `dampedStep3RHS` equals
`(1 - crossSkewMatrix ((dt / 2) • h)) *ᵥ WithLp.ofLp (mCurr i)` for
`h = w + α • (mCurr i × w)`. -/
theorem dampedStep3RHS_eq_one_sub_crossSkewMatrix {ι : Type*} [Fintype ι]
    (Δh : Matrix ι ι ℝ) (α dt : ℝ) (gCurr : GridMagField ι) (g1Next g2Next : ι → ℝ)
    (mCurr : GridMagField ι) (i : ι) :
    let w := magVecOf ((Δh *ᵥ g1Next) i) ((Δh *ᵥ g2Next) i) ((Δh *ᵥ gridComp gCurr 2) i)
    let h := w + α • magCross (mCurr i) w
    dampedStep3RHS Δh α dt gCurr g1Next g2Next mCurr i =
      (1 - crossSkewMatrix ((dt / 2) • h)) *ᵥ WithLp.ofLp (mCurr i) := by
  dsimp only; ext j; fin_cases j <;>
    simp [dampedStep3RHS, dampedStepRHS, crossSkewMatrix_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring

/-- Equivalence between `IsDampedStep3Sys` and pointwise Crank–Nicolson precession around
`h_i = w_i + α • (mCurr i × w_i)`. -/
theorem isDampedStep3Sys_iff_isCNPrecessionStep {ι : Type*} [Fintype ι]
    (Δh : Matrix ι ι ℝ) (α dt : ℝ) (gCurr : GridMagField ι) (g1Next g2Next : ι → ℝ)
    (mCurr mNext : GridMagField ι) :
    IsDampedStep3Sys Δh α dt gCurr g1Next g2Next mCurr mNext ↔
      ∀ i,
        let w := magVecOf ((Δh *ᵥ g1Next) i) ((Δh *ᵥ g2Next) i) ((Δh *ᵥ gridComp gCurr 2) i)
        IsCNPrecessionStep (w + α • magCross (mCurr i) w) dt (mCurr i) (mNext i) := by
  refine forall_congr' fun i ↦ ?_; dsimp only
  let w := magVecOf ((Δh *ᵥ g1Next) i) ((Δh *ᵥ g2Next) i) ((Δh *ᵥ gridComp gCurr 2) i)
  let h := w + α • magCross (mCurr i) w
  have hh1 : dampedStep3H1 Δh α gCurr g1Next g2Next mCurr i = h 0 := by simp [dampedStep3H1, h, w]
  have hh2 : dampedStep3H2 Δh α gCurr g1Next g2Next mCurr i = h 1 := by simp [dampedStep3H2, h, w]
  have hh3 : dampedStep3H3 Δh α gCurr g1Next g2Next mCurr i = h 2 := by simp [dampedStep3H3, h, w]
  have hmat : step3CoeffMatrix
      ((dt / 2) * dampedStep3H1 Δh α gCurr g1Next g2Next mCurr i)
      ((dt / 2) * dampedStep3H2 Δh α gCurr g1Next g2Next mCurr i)
      ((dt / 2) * dampedStep3H3 Δh α gCurr g1Next g2Next mCurr i) =
      1 + crossSkewMatrix ((dt / 2) • h) := by
    have hvec : magVecOf (h 0) (h 1) (h 2) = h := by ext j; fin_cases j <;> rfl
    rw [hh1, hh2, hh3, step3CoeffMatrix_eq_one_add_crossSkewMatrix, magVecOf_half_dt_mul, hvec]
  rw [isCNPrecessionStep_iff_matrix, ← hmat,
    ← dampedStep3RHS_eq_one_sub_crossSkewMatrix Δh α dt gCurr g1Next g2Next mCurr i]

/-- Full relational predicate for one step `mCurr ↦ mNext` of the damped three-step fractional
Gauss–Seidel scheme with Gilbert damping parameter `α`. -/
def IsDampedFractionalStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (α dt : ℝ) (mCurr mNext : GridMagField ι) : Prop :=
  ∃ (gCurr mStep1 : GridMagField ι) (g1Next : ι → ℝ)
    (mStep2 : GridMagField ι) (g2Next : ι → ℝ),
    (∀ c : Fin 3, (1 - dt • Δh) *ᵥ gridComp gCurr c = gridComp mCurr c) ∧
      IsDampedStep1Sys Δh α dt gCurr mCurr mStep1 ∧ (1 - dt • Δh) *ᵥ g1Next = gridComp mStep1 0 ∧
      IsDampedStep2Sys Δh α dt gCurr g1Next mCurr mStep2 ∧
      (1 - dt • Δh) *ᵥ g2Next = gridComp mStep2 1 ∧
      IsDampedStep3Sys Δh α dt gCurr g1Next g2Next mCurr mNext

/-- Unfolds `IsDampedFractionalStep`. -/
theorem isDampedFractionalStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (α dt : ℝ) (mCurr mNext : GridMagField ι) :
    IsDampedFractionalStep Δh α dt mCurr mNext ↔
      ∃ (gCurr mStep1 : GridMagField ι) (g1Next : ι → ℝ)
        (mStep2 : GridMagField ι) (g2Next : ι → ℝ),
        (∀ c : Fin 3, (1 - dt • Δh) *ᵥ gridComp gCurr c = gridComp mCurr c) ∧
          IsDampedStep1Sys Δh α dt gCurr mCurr mStep1 ∧
          (1 - dt • Δh) *ᵥ g1Next = gridComp mStep1 0 ∧
          IsDampedStep2Sys Δh α dt gCurr g1Next mCurr mStep2 ∧
          (1 - dt • Δh) *ᵥ g2Next = gridComp mStep2 1 ∧
          IsDampedStep3Sys Δh α dt gCurr g1Next g2Next mCurr mNext := Iff.rfl

/-- First-stage magnetization field of the damped fractional-step solver. -/
noncomputable def dampedStage1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (α dt : ℝ) (mCurr : GridMagField ι) : GridMagField ι :=
  let gCurr := gridHelmholtzMag Δh dt mCurr
  fun i ↦ WithLp.toLp 2 (step1Solve ((dt / 2) * dampedStep1H2 Δh α gCurr mCurr i)
    ((dt / 2) * dampedStep1H3 Δh α gCurr mCurr i) (dampedStep1RHS Δh α dt gCurr mCurr i))

/-- Updated first Helmholtz component `g_1^{n+1}` in the damped fractional-step solver. -/
noncomputable def dampedG1Next {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (α dt : ℝ) (mCurr : GridMagField ι) : ι → ℝ :=
  helmholtzSolve Δh dt (gridComp (dampedStage1 Δh α dt mCurr) 0)

/-- Second-stage magnetization field of the damped fractional-step solver. -/
noncomputable def dampedStage2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (α dt : ℝ) (mCurr : GridMagField ι) : GridMagField ι :=
  let gCurr := gridHelmholtzMag Δh dt mCurr
  let g1Next := dampedG1Next Δh α dt mCurr
  fun i ↦ WithLp.toLp 2 (step2Solve ((dt / 2) * dampedStep2H1 Δh α gCurr g1Next mCurr i)
    ((dt / 2) * dampedStep2H2 Δh α gCurr mCurr i)
    ((dt / 2) * dampedStep2H3 Δh α gCurr mCurr i) (dampedStep2RHS Δh α dt gCurr g1Next mCurr i))

/-- Updated second Helmholtz component `g_2^{n+1}` in the damped fractional-step solver. -/
noncomputable def dampedG2Next {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (α dt : ℝ) (mCurr : GridMagField ι) : ι → ℝ :=
  helmholtzSolve Δh dt (gridComp (dampedStage2 Δh α dt mCurr) 1)

/-- Total explicit time-stepping operator of the damped three-step fractional Gauss–Seidel scheme
with Gilbert damping `α`. -/
noncomputable def dampedFractionalStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (α dt : ℝ) (mCurr : GridMagField ι) : GridMagField ι :=
  let gCurr := gridHelmholtzMag Δh dt mCurr
  let g1Next := dampedG1Next Δh α dt mCurr
  let g2Next := dampedG2Next Δh α dt mCurr
  fun i ↦ WithLp.toLp 2 (cramerSolve ((dt / 2) * dampedStep3H1 Δh α gCurr g1Next g2Next mCurr i)
    ((dt / 2) * dampedStep3H2 Δh α gCurr g1Next g2Next mCurr i)
    ((dt / 2) * dampedStep3H3 Δh α gCurr g1Next g2Next mCurr i)
    (dampedStep3RHS Δh α dt gCurr g1Next g2Next mCurr i))

private lemma dampedG1Next_zero_alpha {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr : GridMagField ι) :
    dampedG1Next Δh 0 dt mCurr = undampedG1Next Δh dt mCurr := by
  simp [dampedG1Next, undampedG1Next, dampedStage1, undampedStage1, dampedStep1H2,
    dampedStep1H3, dampedStep1RHS, dampedStepRHS_zero_alpha]

private lemma dampedG2Next_zero_alpha {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr : GridMagField ι) :
    dampedG2Next Δh 0 dt mCurr = undampedG2Next Δh dt mCurr := by
  simp [dampedG2Next, undampedG2Next, dampedStage2, undampedStage2, dampedG1Next_zero_alpha,
    dampedStep2H1, dampedStep2H2, dampedStep2H3, dampedStep2RHS, dampedStepRHS_zero_alpha]

/-- At zero damping `α = 0`, `dampedFractionalStep` reduces identically to
`undampedFractionalStep`. -/
@[simp] theorem dampedFractionalStep_zero_alpha {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr : GridMagField ι) :
    dampedFractionalStep Δh 0 dt mCurr = undampedFractionalStep Δh dt mCurr := by
  simp [dampedFractionalStep, undampedFractionalStep, dampedG1Next_zero_alpha,
    dampedG2Next_zero_alpha, dampedStep3H1, dampedStep3H2, dampedStep3H3, dampedStep3RHS,
    dampedStepRHS_zero_alpha]

/-- At zero damping `α = 0`, `IsDampedFractionalStep` reduces to `IsUndampedFractionalStep`. -/
theorem isDampedFractionalStep_zero_alpha {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (mCurr mNext : GridMagField ι) :
    IsDampedFractionalStep Δh 0 dt mCurr mNext ↔ IsUndampedFractionalStep Δh dt mCurr mNext := by
  simp only [IsDampedFractionalStep, IsUndampedFractionalStep, IsDampedStep1Sys,
    IsUndampedStep1Sys, IsDampedStep2Sys, IsUndampedStep2Sys, IsDampedStep3Sys,
    IsUndampedStep3Sys, dampedStep1H2, dampedStep1H3, dampedStep2H1, dampedStep2H2,
    dampedStep2H3, dampedStep3H1, dampedStep3H2, dampedStep3H3, dampedStep1RHS,
    dampedStep2RHS, dampedStep3RHS, zero_mul, add_zero, dampedStepRHS_zero_alpha]

/-- Unconditional unique solvability of the damped three-step fractional Gauss–Seidel scheme
for every `IsNegSemidefLaplacian Δh`, every `α : ℝ`, and every `0 ≤ dt`. -/
theorem isDampedFractionalStep_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) (α : ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    (mCurr mNext : GridMagField ι) :
    IsDampedFractionalStep Δh α dt mCurr mNext ↔ mNext = dampedFractionalStep Δh α dt mCurr := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨gCurr', mStep1', g1Next', mStep2', g2Next', hg, h1, hg1, h2, hg2, h3⟩
    obtain rfl : gCurr' = gridHelmholtzMag Δh dt mCurr :=
      (one_sub_smul_mulVec_gridComp_eq_iff hL hdt gCurr' mCurr).mp hg
    obtain rfl : mStep1' = dampedStage1 Δh α dt mCurr := funext fun i ↦
      (WithLp.ofLp_injective 2) ((step1CoeffMatrix_mulVec_eq_iff _ _ _ _).mp (h1 i))
    obtain rfl : g1Next' = dampedG1Next Δh α dt mCurr :=
      (one_sub_smul_mulVec_eq_iff hL hdt g1Next' _).mp hg1
    obtain rfl : mStep2' = dampedStage2 Δh α dt mCurr := funext fun i ↦
      (WithLp.ofLp_injective 2) ((step2CoeffMatrix_mulVec_eq_iff _ _ _ _ _).mp (h2 i))
    obtain rfl : g2Next' = dampedG2Next Δh α dt mCurr :=
      (one_sub_smul_mulVec_eq_iff hL hdt g2Next' _).mp hg2
    exact funext fun i ↦ (WithLp.ofLp_injective 2)
      ((step3CoeffMatrix_mulVec_eq_iff _ _ _ _ _).mp (h3 i))
  · subst h
    refine ⟨gridHelmholtzMag Δh dt mCurr, dampedStage1 Δh α dt mCurr,
      dampedG1Next Δh α dt mCurr, dampedStage2 Δh α dt mCurr, dampedG2Next Δh α dt mCurr,
      fun c ↦ one_sub_smul_mulVec_gridComp_gridHelmholtzMag hL hdt mCurr c,
      fun i ↦ (step1CoeffMatrix_mulVec_eq_iff _ _ _ _).mpr rfl,
      (one_sub_smul_mulVec_eq_iff hL hdt _ _).mpr rfl,
      fun i ↦ (step2CoeffMatrix_mulVec_eq_iff _ _ _ _ _).mpr rfl,
      (one_sub_smul_mulVec_eq_iff hL hdt _ _).mpr rfl,
      fun i ↦ (step3CoeffMatrix_mulVec_eq_iff _ _ _ _ _).mpr rfl⟩

/-- Unconditional unique existence of the damped fractional-step solution. -/
theorem existsUnique_isDampedFractionalStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) (α : ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    (mCurr : GridMagField ι) : ∃! mNext, IsDampedFractionalStep Δh α dt mCurr mNext :=
  ⟨dampedFractionalStep Δh α dt mCurr, (isDampedFractionalStep_iff hL α hdt mCurr _).mpr rfl,
    fun _ h ↦ (isDampedFractionalStep_iff hL α hdt mCurr _).mp h⟩

/-- Effective Crank–Nicolson precession characterization of `dampedFractionalStep` at node `i`. -/
theorem isCNPrecessionStep_dampedFractionalStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (α dt : ℝ) (mCurr : GridMagField ι) (i : ι) :
    let g1Next := dampedG1Next Δh α dt mCurr
    let g2Next := dampedG2Next Δh α dt mCurr
    let g3Curr := gridComp (gridHelmholtzMag Δh dt mCurr) 2
    let w := magVecOf ((Δh *ᵥ g1Next) i) ((Δh *ᵥ g2Next) i) ((Δh *ᵥ g3Curr) i)
    IsCNPrecessionStep (w + α • magCross (mCurr i) w) dt (mCurr i)
      (dampedFractionalStep Δh α dt mCurr i) := by
  refine (isDampedStep3Sys_iff_isCNPrecessionStep Δh α dt _ _ _ mCurr
    (dampedFractionalStep Δh α dt mCurr)).mp ?_ i
  intro j; exact (step3CoeffMatrix_mulVec_eq_iff _ _ _ _ _).mpr rfl

/-- Exact single-step pointwise Euclidean norm preservation of `dampedFractionalStep`. -/
theorem norm_dampedFractionalStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (α dt : ℝ) (mCurr : GridMagField ι) (i : ι) :
    ‖dampedFractionalStep Δh α dt mCurr i‖ = ‖mCurr i‖ :=
  norm_eq_of_isCNPrecessionStep (isCNPrecessionStep_dampedFractionalStep Δh α dt mCurr i)

/-- Exact multi-step pointwise Euclidean norm preservation of `dampedFractionalStep`. -/
theorem norm_iterate_dampedFractionalStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (α dt : ℝ) (m₀ : GridMagField ι) (n : ℕ) (i : ι) :
    ‖(dampedFractionalStep Δh α dt)^[n] m₀ i‖ = ‖m₀ i‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', norm_dampedFractionalStep, ih]

/-- Exact multi-step weighted discrete-$L^2_h$ norm preservation of `dampedFractionalStep`. -/
theorem discreteMagL2Norm_iterate_dampedFractionalStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℝ) (Δh : Matrix ι ι ℝ) (α dt : ℝ) (m₀ : GridMagField ι) (n : ℕ) :
    discreteMagL2Norm w ((dampedFractionalStep Δh α dt)^[n] m₀) = discreteMagL2Norm w m₀ :=
  discreteMagL2Norm_eq_of_norm_eq w (norm_iterate_dampedFractionalStep Δh α dt m₀ n)

/-- Exact unit-sphere invariance across all time steps of `dampedFractionalStep`. -/
theorem norm_iterate_dampedFractionalStep_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (α dt : ℝ) {m₀ : GridMagField ι} (hm₀ : ∀ i, ‖m₀ i‖ = 1)
    (n : ℕ) (i : ι) : ‖(dampedFractionalStep Δh α dt)^[n] m₀ i‖ = 1 := by
  rw [norm_iterate_dampedFractionalStep, hm₀]

end DampedFractionalScheme

/-! ### Part 5: 1D & 3D Homogeneous Neumann / Periodic Specializations & 3D Witness -/

section ConcreteRealizations

/-- Unconditional unique solvability of the undamped scheme on a 1D homogeneous Neumann grid. -/
theorem isUndampedFractionalStep_neumann1D_iff (N : ℕ) (h : ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    (mCurr mNext : GridMagField (Fin N)) :
    IsUndampedFractionalStep (neumannFDLaplacian1D N h) dt mCurr mNext ↔
      mNext = undampedFractionalStep (neumannFDLaplacian1D N h) dt mCurr :=
  isUndampedFractionalStep_iff (isNegSemidefLaplacian_neumannFDLaplacian1D N h) hdt mCurr mNext

/-- Unconditional unique solvability of the damped scheme on a 1D homogeneous Neumann grid. -/
theorem isDampedFractionalStep_neumann1D_iff (N : ℕ) (h α : ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    (mCurr mNext : GridMagField (Fin N)) :
    IsDampedFractionalStep (neumannFDLaplacian1D N h) α dt mCurr mNext ↔
      mNext = dampedFractionalStep (neumannFDLaplacian1D N h) α dt mCurr :=
  isDampedFractionalStep_iff (isNegSemidefLaplacian_neumannFDLaplacian1D N h) α hdt mCurr mNext

/-- Unconditional unique solvability of the undamped scheme on a 3D homogeneous Neumann grid. -/
theorem isUndampedFractionalStep_neumann3D_iff (N₁ N₂ N₃ : ℕ) (h₁ h₂ h₃ : ℝ) {dt : ℝ}
    (hdt : 0 ≤ dt) (mCurr mNext : GridMagField ((Fin N₁ × Fin N₂) × Fin N₃)) :
    IsUndampedFractionalStep (neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) dt mCurr mNext ↔
      mNext = undampedFractionalStep (neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) dt mCurr :=
  isUndampedFractionalStep_iff
    (isNegSemidefLaplacian_neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) hdt mCurr mNext

/-- Unconditional unique solvability of the damped scheme on a 3D homogeneous Neumann grid. -/
theorem isDampedFractionalStep_neumann3D_iff (N₁ N₂ N₃ : ℕ) (h₁ h₂ h₃ α : ℝ) {dt : ℝ}
    (hdt : 0 ≤ dt) (mCurr mNext : GridMagField ((Fin N₁ × Fin N₂) × Fin N₃)) :
    IsDampedFractionalStep (neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) α dt mCurr mNext ↔
      mNext = dampedFractionalStep (neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) α dt mCurr :=
  isDampedFractionalStep_iff
    (isNegSemidefLaplacian_neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) α hdt mCurr mNext

/-- Unconditional unique solvability of the undamped scheme on a 1D periodic grid. -/
theorem isUndampedFractionalStep_periodic1D_iff (N : ℕ) [NeZero N] (h : ℝ) {dt : ℝ}
    (hdt : 0 ≤ dt) (mCurr mNext : GridMagField (ZMod N)) :
    IsUndampedFractionalStep (periodicFDLaplacian1D N h) dt mCurr mNext ↔
      mNext = undampedFractionalStep (periodicFDLaplacian1D N h) dt mCurr :=
  isUndampedFractionalStep_iff (isNegSemidefLaplacian_periodicFDLaplacian1D N h) hdt mCurr mNext

/-- Unconditional unique solvability of the damped scheme on a 1D periodic grid. -/
theorem isDampedFractionalStep_periodic1D_iff (N : ℕ) [NeZero N] (h α : ℝ) {dt : ℝ}
    (hdt : 0 ≤ dt) (mCurr mNext : GridMagField (ZMod N)) :
    IsDampedFractionalStep (periodicFDLaplacian1D N h) α dt mCurr mNext ↔
      mNext = dampedFractionalStep (periodicFDLaplacian1D N h) α dt mCurr :=
  isDampedFractionalStep_iff (isNegSemidefLaplacian_periodicFDLaplacian1D N h) α hdt mCurr mNext

/-- Unconditional unique solvability of the undamped scheme on a 3D periodic grid. -/
theorem isUndampedFractionalStep_periodic3D_iff (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂]
    [NeZero N₃] (h₁ h₂ h₃ : ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    (mCurr mNext : GridMagField ((ZMod N₁ × ZMod N₂) × ZMod N₃)) :
    IsUndampedFractionalStep (periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) dt mCurr mNext ↔
      mNext = undampedFractionalStep (periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) dt mCurr :=
  isUndampedFractionalStep_iff
    (isNegSemidefLaplacian_periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) hdt mCurr mNext

/-- Unconditional unique solvability of the damped scheme on a 3D periodic grid. -/
theorem isDampedFractionalStep_periodic3D_iff (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂]
    [NeZero N₃] (h₁ h₂ h₃ α : ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    (mCurr mNext : GridMagField ((ZMod N₁ × ZMod N₂) × ZMod N₃)) :
    IsDampedFractionalStep (periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) α dt mCurr mNext ↔
      mNext = dampedFractionalStep (periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) α dt mCurr :=
  isDampedFractionalStep_iff
    (isNegSemidefLaplacian_periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) α hdt mCurr mNext

/-- One-dimensional cell-centered coordinate `(i + 1 / 2) * h`. -/
noncomputable def cellCenter1D (h : ℝ) (i : ℕ) : ℝ := ((i : ℝ) + 1 / 2) * h

/-- Unfolds `cellCenter1D`. -/
theorem cellCenter1D_def (h : ℝ) (i : ℕ) : cellCenter1D h i = ((i : ℝ) + 1 / 2) * h := rfl

/-- Non-constant unit-sphere cell-centered initial magnetization on the `20 × 20 × 20` 3D grid
with `h = 1 / 20`, matching the 3D norm-preservation benchmark. -/
noncomputable def witness3DInitMag : GridMagField ((Fin 20 × Fin 20) × Fin 20) := fun p ↦
  let h : ℝ := 1 / 20
  let x := cellCenter1D h p.1.1.1
  let y := cellCenter1D h p.1.2.1
  let z := cellCenter1D h p.2.1
  let θ := (x ^ 2 * (1 - x) ^ 2) * (y ^ 2 * (1 - y) ^ 2) * (z ^ 2 * (1 - z) ^ 2)
  magVecOf (Real.cos θ * Real.sin (1 / 100))
    (Real.sin θ * Real.sin (1 / 100)) (Real.cos (1 / 100))

/-- Unfolds `witness3DInitMag`. -/
theorem witness3DInitMag_def :
    witness3DInitMag = fun p : (Fin 20 × Fin 20) × Fin 20 ↦
      let h : ℝ := 1 / 20
      let x := cellCenter1D h p.1.1.1
      let y := cellCenter1D h p.1.2.1
      let z := cellCenter1D h p.2.1
      let θ := (x ^ 2 * (1 - x) ^ 2) * (y ^ 2 * (1 - y) ^ 2) * (z ^ 2 * (1 - z) ^ 2)
      magVecOf (Real.cos θ * Real.sin (1 / 100))
        (Real.sin θ * Real.sin (1 / 100)) (Real.cos (1 / 100)) := rfl

/-- Every cell of `witness3DInitMag` has exact unit Euclidean length `‖m₀ p‖ = 1`. -/
theorem norm_witness3DInitMag (p : (Fin 20 × Fin 20) × Fin 20) : ‖witness3DInitMag p‖ = 1 := by
  have hsq : ‖witness3DInitMag p‖ ^ 2 = 1 := by
    simp only [witness3DInitMag_def, norm_sq_magVecOf]
    let x := cellCenter1D (1 / 20) p.1.1.1
    let y := cellCenter1D (1 / 20) p.1.2.1
    let z := cellCenter1D (1 / 20) p.2.1
    let θ := (x ^ 2 * (1 - x) ^ 2) * (y ^ 2 * (1 - y) ^ 2) * (z ^ 2 * (1 - z) ^ 2)
    calc (Real.cos θ * Real.sin (1 / 100)) ^ 2 + (Real.sin θ * Real.sin (1 / 100)) ^ 2 +
          Real.cos (1 / 100) ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * Real.sin (1 / 100) ^ 2 +
            Real.cos (1 / 100) ^ 2 := by ring
      _ = Real.sin (1 / 100) ^ 2 + Real.cos (1 / 100) ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
      _ = 1 := Real.sin_sq_add_cos_sq (1 / 100)
  nlinarith [norm_nonneg (witness3DInitMag p)]

/-- Exact unit discrete-$L^2_h$ norm `discreteMagL2Norm (1 / 20 ^ 3) witness3DInitMag = 1`. -/
theorem discreteMagL2Norm_witness3DInitMag :
    discreteMagL2Norm ((1 / 20 : ℝ) ^ 3) witness3DInitMag = 1 := by
  have hsq : discreteMagL2Sq ((1 / 20 : ℝ) ^ 3) witness3DInitMag = 1 := by
    rw [discreteMagL2Sq_def]
    have hsum : (∑ p : (Fin 20 × Fin 20) × Fin 20, ‖witness3DInitMag p‖ ^ 2) = 8000 := by
      calc (∑ p : (Fin 20 × Fin 20) × Fin 20, ‖witness3DInitMag p‖ ^ 2)
          = ∑ _ : (Fin 20 × Fin 20) × Fin 20, (1 : ℝ) :=
            Finset.sum_congr rfl fun p _ ↦ by rw [norm_witness3DInitMag, one_pow]
        _ = (Fintype.card ((Fin 20 × Fin 20) × Fin 20) : ℝ) := by simp
        _ = 8000 := by norm_num
    rw [hsum]; norm_num
  rw [discreteMagL2Norm_def, hsq, Real.sqrt_one]

/-- `witness3DInitMag` is spatially non-constant on `(Fin 20 × Fin 20) × Fin 20`. -/
theorem witness3DInitMag_nontrivial_nonconst :
    ∃ p q : (Fin 20 × Fin 20) × Fin 20, witness3DInitMag p ≠ witness3DInitMag q := by
  let p : (Fin 20 × Fin 20) × Fin 20 := ((0, 0), 0)
  let q : (Fin 20 × Fin 20) × Fin 20 := ((9, 9), 9)
  refine ⟨p, q, fun heq ↦ ?_⟩
  have h0 : witness3DInitMag p 0 = witness3DInitMag q 0 := congrArg (fun v ↦ v 0) heq
  let xp := cellCenter1D (1 / 20) p.1.1.1
  let yp := cellCenter1D (1 / 20) p.1.2.1
  let zp := cellCenter1D (1 / 20) p.2.1
  let θp := (xp ^ 2 * (1 - xp) ^ 2) * (yp ^ 2 * (1 - yp) ^ 2) * (zp ^ 2 * (1 - zp) ^ 2)
  let xq := cellCenter1D (1 / 20) q.1.1.1
  let yq := cellCenter1D (1 / 20) q.1.2.1
  let zq := cellCenter1D (1 / 20) q.2.1
  let θq := (xq ^ 2 * (1 - xq) ^ 2) * (yq ^ 2 * (1 - yq) ^ 2) * (zq ^ 2 * (1 - zq) ^ 2)
  have hθp_nn : 0 ≤ θp := by dsimp [θp, xp, yp, zp, cellCenter1D, p]; norm_num
  have hθq_lt_pi : θq ≤ Real.pi := by
    have h1 : θq ≤ 1 := by dsimp [θq, xq, yq, zq, cellCenter1D, q]; norm_num
    exact h1.trans (by linarith [Real.two_le_pi])
  have hθ_lt : θp < θq := by dsimp [θp, θq, xp, yp, zp, xq, yq, zq, cellCenter1D, p, q]; norm_num
  have hcos_lt : Real.cos θq < Real.cos θp :=
    Real.strictAntiOn_cos ⟨hθp_nn, hθ_lt.le.trans hθq_lt_pi⟩
      ⟨hθp_nn.trans hθ_lt.le, hθq_lt_pi⟩ hθ_lt
  have hsin_pos : 0 < Real.sin (1 / 100) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  have hcomp_lt : witness3DInitMag q 0 < witness3DInitMag p 0 := by
    simpa [witness3DInitMag, θp, θq, xp, yp, zp, xq, yq, zq] using
      mul_lt_mul_of_pos_right hcos_lt hsin_pos
  linarith

/-- Non-degenerate 3D homogeneous Neumann benchmark witness on `(Fin 20 × Fin 20) × Fin 20`
with `h = 1 / 20`, `α = 1 / 100`, `dt = 1 / 400`, verifying non-constant unit-length initial data,
unconditional unique solvability at every step, and exact unit-sphere and discrete-$L^2_h$
norm conservation across all time steps `n : ℕ`. -/
theorem witness3D_fractionalStep_benchmark :
    let h : ℝ := 1 / 20
    let α : ℝ := 1 / 100
    let dt : ℝ := 1 / 400
    let Δh := neumannFDLaplacian3D 20 20 20 h h h
    0 < h ∧ 0 < α ∧ 0 < dt ∧
      (∀ p, ‖witness3DInitMag p‖ = 1) ∧
      (∃ p q, witness3DInitMag p ≠ witness3DInitMag q) ∧
      (∀ n : ℕ, ∃! mNext, IsDampedFractionalStep Δh α dt
        ((dampedFractionalStep Δh α dt)^[n] witness3DInitMag) mNext) ∧
      (∀ (n : ℕ) (p : (Fin 20 × Fin 20) × Fin 20),
        ‖(dampedFractionalStep Δh α dt)^[n] witness3DInitMag p‖ = 1) ∧
      (∀ n : ℕ, discreteMagL2Norm (h ^ 3)
        ((dampedFractionalStep Δh α dt)^[n] witness3DInitMag) =
        discreteMagL2Norm (h ^ 3) witness3DInitMag) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, norm_witness3DInitMag,
    witness3DInitMag_nontrivial_nonconst, ?_, ?_, ?_⟩
  · intro n; exact existsUnique_isDampedFractionalStep
      (isNegSemidefLaplacian_neumannFDLaplacian3D 20 20 20 (1 / 20) (1 / 20) (1 / 20))
      (1 / 100) (by norm_num) _
  · intro n p; exact norm_iterate_dampedFractionalStep_eq_one
      (neumannFDLaplacian3D 20 20 20 (1 / 20) (1 / 20) (1 / 20)) (1 / 100) (1 / 400)
      norm_witness3DInitMag n p
  · intro n; exact discreteMagL2Norm_iterate_dampedFractionalStep ((1 / 20 : ℝ) ^ 3)
      (neumannFDLaplacian3D 20 20 20 (1 / 20) (1 / 20) (1 / 20)) (1 / 100) (1 / 400)
      witness3DInitMag n

end ConcreteRealizations

end Papers.arxiv_2603_17477
