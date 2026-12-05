module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiamian Li, Bing-Zhao Li, "Manifold
   Fractional Harmonic Transform for 3D Point Clouds", arXiv:2605.00042 (v1),
   https://arxiv.org/abs/2605.00042v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.FractionalFourier
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Preliminaries for Point Cloud Manifold Fractional Harmonic Transform

This module formalizes Section 2 (`Optimal-Design-layout.tex:190-367`, `arXiv:2605.00042v1`),
covering point cloud manifold harmonic analysis (continuous and discrete Laplace–Beltrami operators,
projected Voronoi cells, symmetrizable matrix factorization `B⁻¹ * Q`, and generalized
eigendecomposition) as well as the continuous and discrete fractional Fourier transforms.

## Main declarations

- Continuous Laplace–Beltrami (`Papers.arxiv_2605_00042`): `IsContLBOEigenpair`,
  `IsContLBOOrthonormalFamily`, `contLBOHeatIntegral`, `contLBOHeatIntegral_const`,
  `ContLBOHeatLimit`.
- Discrete point cloud LBO & generalized eigensystem (`Papers.arxiv_2605_00042`):
  `pointNeighborhood`, `projectedPointCloud`, `projectedVoronoiCell`, `voronoiMassWeight`,
  `discreteLBOOp`, `stiffnessOffDiag`, `stiffnessMatrix`, `truncatedStiffnessMatrix`,
  `massMatrix`, `massMatrixSqrt`, `massMatrixInvSqrt`, `discreteLBOMatrix`,
  `discreteLBOOp_eq_truncated_mulVec`, `discreteLBOOp_eq_mulVec`,
  `discreteLBOOp_ne_mulVec_of_lt_dist`, `stiffnessMatrix_isSymm`,
  `neg_stiffnessMatrix_posSemidef`, `symNormStiffness`, `pmhbEigenvalues`, `pmhbMatrix`,
  `pmhbEigenvalues_nonneg`, `pmhbMatrix_generalized_eigenproblem`, `pmhbMatrix_orthogonality`,
  `pmhtCoeffs`, `pmhtReconstruct`, `pmhtReconstruct_pmhtCoeffs`.
- Fractional Fourier Transform (`Papers.arxiv_2605_00042`): `frftAngle`, `frftKernel`,
  `frftKernel_period_four`, `frftKernel_four_mul_add_one`, `frftIntegral`,
  `frftIntegral_period_four`, `hermiteGaussian`, `frftSpectralOp`,
  `frftSpectralOp_hermiteGaussian`, `frftSpectralOp_one`, `frftSpectralOp_four_mul_add_one`,
  `frftSpectralOp_period_four`, `frftSpectralKernelTrunc`, `dfrftMatrix`, `dfrftMatrix_zero`,
  `dfrftMatrix_add`, `dfrftMatrix_mem_unitaryGroup`, `dfrftMatrix_period_four`.

## Source correspondence

From `Optimal-Design-layout.tex` (`\label{sec:2}`,
`arXiv:2605.00042v1`):
- Definition (`\label{eq:discrete-lbo,6}`, L197-288) and generalized eigenproblem (L289-301):
  continuous LBO, heat-kernel limit, Voronoi mass weights, `discreteLBOOp`, `stiffnessMatrix`,
  `truncatedStiffnessMatrix`, `massMatrix`, `discreteLBOMatrix`, `pmhbMatrix`, `pmhbEigenvalues`,
  `pmhtCoeffs`, `pmhtReconstruct`.
- Definition (`\label{10}`, L308-330) and Remark (L331-334): `frftAngle`, `frftKernel`,
  `frftIntegral`, `frftKernel_period_four`, `frftKernel_four_mul_add_one`.
- Definition (`\label{11}`, L336-367): `hermiteGaussian`, `frftSpectralOp`,
  `frftSpectralKernelTrunc`, `dfrftMatrix`.

## Formalization Notes

In `Optimal-Design-layout.tex:260-286`, the pointwise operator `\hat{\Delta}^t_P f(p_i)` sums over
`q ∈ P_δ(p_i) = P ∩ B(p_i, δ)`, whereas the matrix entries `q_{ij}` in `L281-285` omit the
`‖p_i - p_j‖ ≤ δ` truncation indicator. Both `truncatedStiffnessMatrix` (exact for all `δ`) and
`stiffnessMatrix` (exact when `δ` covers pairwise distances, with counterexample
`discreteLBOOp_ne_mulVec_of_lt_dist` when `dist(p_0, p_1) > δ`) are formalized under standard Lean
axioms; see `README.md#formalization-notes`.
-/

public section
noncomputable section

open Matrix MeasureTheory Filter Bundle
open scoped Manifold ContDiff Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2605_00042

/-! ### 1. Continuous Laplace–Beltrami Operator and Integral Representation -/

section ContinuousLBO

section Eigenpair

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- An eigenpair `(lam, fn)` of the Riemannian Laplace–Beltrami operator `Δ_M = div ∘ grad`
under the sign convention `Δ_M fn = -lam * fn`. -/
def IsContLBOEigenpair (lam : ℝ) (fn : M → ℝ) : Prop :=
  ∀ x : M, TauCeti.Manifold.laplaceBeltrami I fn x = -lam * fn x

theorem isContLBOEigenpair_def (lam : ℝ) (fn : M → ℝ) :
    IsContLBOEigenpair I lam fn =
      (∀ x : M, TauCeti.Manifold.laplaceBeltrami I fn x = -lam * fn x) :=
  IsContLBOEigenpair.eq_1 I lam fn

@[simp]
theorem isContLBOEigenpair_iff (lam : ℝ) (fn : M → ℝ) :
    IsContLBOEigenpair I lam fn ↔
      ∀ x : M, TauCeti.Manifold.laplaceBeltrami I fn x = -lam * fn x := by
  rw [isContLBOEigenpair_def]

end Eigenpair

/-- Orthonormality of a family of real-valued functions `{H_i}` in `L²(M, μ)`. -/
def IsContLBOOrthonormalFamily {M ι : Type*} [DecidableEq ι] [MeasurableSpace M]
    (μ : Measure M) (H : ι → M → ℝ) : Prop :=
  ∀ i j : ι, ∫ x, H i x * H j x ∂μ = if i = j then 1 else 0

theorem isContLBOOrthonormalFamily_def {M ι : Type*} [DecidableEq ι] [MeasurableSpace M]
    (μ : Measure M) (H : ι → M → ℝ) :
    IsContLBOOrthonormalFamily μ H =
      (∀ i j : ι, ∫ x, H i x * H j x ∂μ = if i = j then 1 else 0) :=
  IsContLBOOrthonormalFamily.eq_1 μ H

@[simp]
theorem isContLBOOrthonormalFamily_iff {M ι : Type*} [DecidableEq ι] [MeasurableSpace M]
    (μ : Measure M) (H : ι → M → ℝ) :
    IsContLBOOrthonormalFamily μ H ↔
      ∀ i j : ι, ∫ x, H i x * H j x ∂μ = if i = j then 1 else 0 := by
  rw [isContLBOOrthonormalFamily_def]

end ContinuousLBO

/-- Heat-kernel integral approximation of the Laplace–Beltrami operator at `p ∈ ℝ³` over a
submanifold `M ⊆ ℝ³` equipped with surface measure `μ`. -/
def contLBOHeatIntegral (M : Set (EuclideanSpace ℝ (Fin 3)))
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  (4 * Real.pi * t ^ 2)⁻¹ *
    (∫ y in M, Real.exp (-(‖p - y‖ ^ 2) / (4 * t)) * f p ∂μ -
      ∫ y in M, Real.exp (-(‖p - y‖ ^ 2) / (4 * t)) * f y ∂μ)

theorem contLBOHeatIntegral_def (M : Set (EuclideanSpace ℝ (Fin 3)))
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    contLBOHeatIntegral M μ f p t =
      (4 * Real.pi * t ^ 2)⁻¹ *
        (∫ y in M, Real.exp (-(‖p - y‖ ^ 2) / (4 * t)) * f p ∂μ -
          ∫ y in M, Real.exp (-(‖p - y‖ ^ 2) / (4 * t)) * f y ∂μ) :=
  contLBOHeatIntegral.eq_1 M μ f p t

/-- On any constant function, the heat-kernel integral difference vanishes identically. -/
@[simp]
theorem contLBOHeatIntegral_const (M : Set (EuclideanSpace ℝ (Fin 3)))
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    contLBOHeatIntegral M μ (fun _ ↦ c) p t = 0 := by
  simp [contLBOHeatIntegral_def]

/-- Convergence of the heat-kernel integral approximation `contLBOHeatIntegral M μ f p t` to `val`
as `t → 0⁺`. -/
def ContLBOHeatLimit (M : Set (EuclideanSpace ℝ (Fin 3)))
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (val : ℝ) : Prop :=
  Tendsto (contLBOHeatIntegral M μ f p) (nhdsWithin 0 (Set.Ioi 0)) (nhds val)

theorem contLBOHeatLimit_def (M : Set (EuclideanSpace ℝ (Fin 3)))
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (val : ℝ) :
    ContLBOHeatLimit M μ f p val =
      Tendsto (contLBOHeatIntegral M μ f p) (nhdsWithin 0 (Set.Ioi 0)) (nhds val) :=
  ContLBOHeatLimit.eq_1 M μ f p val

@[simp]
theorem contLBOHeatLimit_iff (M : Set (EuclideanSpace ℝ (Fin 3)))
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (val : ℝ) :
    ContLBOHeatLimit M μ f p val ↔
      Tendsto (contLBOHeatIntegral M μ f p) (nhdsWithin 0 (Set.Ioi 0)) (nhds val) := by
  rw [contLBOHeatLimit_def]

/-! ### 2. Discrete Point Cloud LBO, Voronoi Mass Weights, and Generalized Eigensystem -/

section DiscreteLBO

/-- The `r`-neighborhood `P_r(i) = {j | dist (P j) (P i) ≤ r}` of point `i` in `P`. -/
def pointNeighborhood {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (r : ℝ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j ↦ dist (P j) (P i) ≤ r

@[simp]
theorem mem_pointNeighborhood_iff {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (r : ℝ) (i j : Fin N) :
    j ∈ pointNeighborhood P r i ↔ dist (P j) (P i) ≤ r := by
  simp [pointNeighborhood]

/-- Orthogonal projection of a 3D point cloud `P` onto an estimated tangent subspace `T`. -/
def projectedPointCloud {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (T : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) [Nonempty T] (j : Fin N) : T :=
  let x₀ : T := Classical.arbitrary T
  ⟨T.direction.starProjection (P j -ᵥ (x₀ : EuclideanSpace ℝ (Fin 3))) +ᵥ
      (x₀ : EuclideanSpace ℝ (Fin 3)),
    AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.starProjection_apply_mem T.direction _) x₀.prop⟩

theorem projectedPointCloud_def {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (T : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) [Nonempty T] (j : Fin N) :
    (projectedPointCloud P T j : EuclideanSpace ℝ (Fin 3)) =
      T.direction.starProjection
        (P j -ᵥ (Classical.arbitrary T : EuclideanSpace ℝ (Fin 3))) +ᵥ
        (Classical.arbitrary T : EuclideanSpace ℝ (Fin 3)) := by
  rw [projectedPointCloud.eq_1]

/-- Projected Euclidean Voronoi cell `Vor_{T}(p_i)` of `P i` on the tangent plane `T` with respect
to the projected `δ`-neighborhood `P_δ(i)`, using `Metric.voronoiCell` from
`PaperLib.Probability.StochasticGeometry.VoronoiTessellation`. -/
def projectedVoronoiCell {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (T : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) [Nonempty T]
    (δ : ℝ) (i : Fin N) : Set T :=
  Metric.voronoiCell (projectedPointCloud P T '' (pointNeighborhood P δ i : Set (Fin N)))
    (projectedPointCloud P T i)

theorem projectedVoronoiCell_def {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (T : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) [Nonempty T]
    (δ : ℝ) (i : Fin N) :
    projectedVoronoiCell P T δ i =
      Metric.voronoiCell (projectedPointCloud P T '' (pointNeighborhood P δ i : Set (Fin N)))
        (projectedPointCloud P T i) :=
  projectedVoronoiCell.eq_1 P T δ i

/-- Two-dimensional area of the projected Voronoi cell `Vor_{\hat{T}_{p_i}}(p_i)` of the
`δ`-neighborhood measured via 2-dimensional Hausdorff measure in `ℝ³`. -/
def voronoiMassWeight {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (hatT : Fin N → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    [∀ i, Nonempty (hatT i)] (δ : ℝ) (i : Fin N) : ℝ :=
  (MeasureTheory.Measure.hausdorffMeasure 2
    (Subtype.val '' projectedVoronoiCell P (hatT i) δ i)).toReal

theorem voronoiMassWeight_nonneg {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (hatT : Fin N → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    [∀ i, Nonempty (hatT i)] (δ : ℝ) (i : Fin N) :
    0 ≤ voronoiMassWeight P hatT δ i := by
  rw [voronoiMassWeight]
  exact ENNReal.toReal_nonneg

/-- Pointwise discrete point cloud Laplace–Beltrami operator `\hat{\Delta}^t_P f` summed over the
`δ`-neighborhood `P_δ(i)`. -/
def discreteLBOOp {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t δ : ℝ) (f : Fin N → ℝ) (i : Fin N) : ℝ :=
  (4 * Real.pi * t ^ 2)⁻¹ *
    ∑ j ∈ pointNeighborhood P δ i,
      Real.exp (-(‖P j - P i‖ ^ 2) / (4 * t)) * (f j - f i) * b j

theorem discreteLBOOp_def {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t δ : ℝ) (f : Fin N → ℝ) (i : Fin N) :
    discreteLBOOp P b t δ f i =
      (4 * Real.pi * t ^ 2)⁻¹ *
        ∑ j ∈ pointNeighborhood P δ i,
          Real.exp (-(‖P j - P i‖ ^ 2) / (4 * t)) * (f j - f i) * b j :=
  discreteLBOOp.eq_1 P b t δ f i

/-- Symmetric off-diagonal stiffness weight `q_{ij}` for `i ≠ j`. -/
def stiffnessOffDiag {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t : ℝ) (i j : Fin N) : ℝ :=
  (b i * b j / (4 * Real.pi * t ^ 2)) * Real.exp (-(‖P i - P j‖ ^ 2) / (4 * t))

theorem stiffnessOffDiag_symm {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t : ℝ) (i j : Fin N) :
    stiffnessOffDiag P b t i j = stiffnessOffDiag P b t j i := by
  simp only [stiffnessOffDiag, mul_comm (b i) (b j), norm_sub_rev (P i) (P j)]

theorem stiffnessOffDiag_nonneg {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i) (t : ℝ) (i j : Fin N) :
    0 ≤ stiffnessOffDiag P b t i j := by
  unfold stiffnessOffDiag
  exact mul_nonneg (div_nonneg (mul_nonneg (hb i) (hb j)) (by positivity))
    (Real.exp_pos _).le

/-- Discrete LBO stiffness matrix `Q` with `q_{ij} = stiffnessOffDiag P b t i j` for `i ≠ j` and
`q_{ii} = - ∑_{j ≠ i} q_{ij}`. -/
def stiffnessMatrix {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -∑ k ∈ Finset.univ.erase i, stiffnessOffDiag P b t i k
    else stiffnessOffDiag P b t i j

@[simp]
theorem stiffnessMatrix_apply_ne {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t : ℝ) {i j : Fin N} (hij : i ≠ j) :
    stiffnessMatrix P b t i j = stiffnessOffDiag P b t i j := by
  simp [stiffnessMatrix, hij]

@[simp]
theorem stiffnessMatrix_apply_diag {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    stiffnessMatrix P b t i i =
      -∑ k ∈ Finset.univ.erase i, stiffnessOffDiag P b t i k := by
  simp [stiffnessMatrix]

/-- Diagonal mass matrix `B = diag(b_1, ..., b_N)`. -/
def massMatrix {N : ℕ} (b : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal b

@[simp]
theorem massMatrix_apply {N : ℕ} (b : Fin N → ℝ) (i j : Fin N) :
    massMatrix b i j = if i = j then b i else 0 := by
  simp [massMatrix, Matrix.diagonal_apply]

/-- Square root of the diagonal mass matrix `B^{1/2} = diag(√b_i)`. -/
def massMatrixSqrt {N : ℕ} (b : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (b i))

@[simp]
theorem massMatrixSqrt_apply {N : ℕ} (b : Fin N → ℝ) (i j : Fin N) :
    massMatrixSqrt b i j = if i = j then Real.sqrt (b i) else 0 := by
  simp [massMatrixSqrt, Matrix.diagonal_apply]

/-- Inverse square root of the diagonal mass matrix `B^{-1/2} = diag(1 / √b_i)`. -/
def massMatrixInvSqrt {N : ℕ} (b : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (b i))⁻¹)

@[simp]
theorem massMatrixInvSqrt_apply {N : ℕ} (b : Fin N → ℝ) (i j : Fin N) :
    massMatrixInvSqrt b i j = if i = j then (Real.sqrt (b i))⁻¹ else 0 := by
  simp [massMatrixInvSqrt, Matrix.diagonal_apply]

theorem massMatrix_isSymm {N : ℕ} (b : Fin N → ℝ) : (massMatrix b).IsSymm := by
  simp [massMatrix]

theorem massMatrixSqrt_isSymm {N : ℕ} (b : Fin N → ℝ) : (massMatrixSqrt b).IsSymm := by
  simp [massMatrixSqrt]

theorem massMatrixInvSqrt_isSymm {N : ℕ} (b : Fin N → ℝ) : (massMatrixInvSqrt b).IsSymm := by
  simp [massMatrixInvSqrt]

theorem massMatrixSqrt_mul_self {N : ℕ} {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i) :
    massMatrixSqrt b * massMatrixSqrt b = massMatrix b := by
  ext i j
  simp only [massMatrixSqrt, massMatrix, Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst h; simp [Real.mul_self_sqrt (hb i)]
  · simp [h]

theorem massMatrixInvSqrt_mul_massMatrixSqrt {N : ℕ} {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) :
    massMatrixInvSqrt b * massMatrixSqrt b = 1 := by
  ext i j
  simp only [massMatrixInvSqrt, massMatrixSqrt, Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst h
    have hs : Real.sqrt (b i) ≠ 0 := (Real.sqrt_pos.mpr (hb i)).ne'
    simp [hs]
  · simp [h]

theorem massMatrixSqrt_mul_massMatrixInvSqrt {N : ℕ} {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) :
    massMatrixSqrt b * massMatrixInvSqrt b = 1 := by
  ext i j
  simp only [massMatrixInvSqrt, massMatrixSqrt, Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst h
    have hs : Real.sqrt (b i) ≠ 0 := (Real.sqrt_pos.mpr (hb i)).ne'
    simp [hs]
  · simp [h]

theorem massMatrixInvSqrt_mul_self {N : ℕ} {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) :
    massMatrixInvSqrt b * massMatrixInvSqrt b = (massMatrix b)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  ext i j
  simp only [massMatrix, massMatrixInvSqrt, Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst h
    have hsq : Real.sqrt (b i) * Real.sqrt (b i) = b i := Real.mul_self_sqrt (hb i).le
    have hne : b i ≠ 0 := (hb i).ne'
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rw [← mul_inv, hsq, mul_inv_cancel₀ hne]
  · simp [h]

theorem massMatrix_posDef {N : ℕ} {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) :
    (massMatrix b).PosDef :=
  Matrix.PosDef.diagonal hb

theorem massMatrixSqrt_posDef {N : ℕ} {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) :
    (massMatrixSqrt b).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ Real.sqrt_pos.mpr (hb i)

theorem massMatrixInvSqrt_posDef {N : ℕ} {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) :
    (massMatrixInvSqrt b).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hb i))

theorem cfc_sqrt_massMatrix_eq {N : ℕ} {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i) :
    CFC.sqrt (massMatrix b) = massMatrixSqrt b := by
  have hB : (0 : Matrix (Fin N) (Fin N) ℝ) ≤ massMatrix b :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.diagonal fun i ↦ hb i)
  have hS : (0 : Matrix (Fin N) (Fin N) ℝ) ≤ massMatrixSqrt b :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (b i))
  exact (CFC.sqrt_eq_iff (massMatrix b) (massMatrixSqrt b) hB hS).mpr (massMatrixSqrt_mul_self hb)

/-- Neighborhood-truncated stiffness matrix `Q^δ` whose off-diagonal entries vanish outside
`dist (P i) (P j) ≤ δ`, matching the `P_δ` sum in `discreteLBOOp` for every `δ : ℝ`. -/
def truncatedStiffnessMatrix {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t δ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      -∑ k ∈ (pointNeighborhood P δ i).erase i, stiffnessOffDiag P b t i k
    else if dist (P j) (P i) ≤ δ then stiffnessOffDiag P b t i j
    else 0

theorem truncatedStiffnessMatrix_isSymm {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t δ : ℝ) : (truncatedStiffnessMatrix P b t δ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; simp [truncatedStiffnessMatrix]
  · simp only [truncatedStiffnessMatrix, Matrix.of_apply, hij, Ne.symm hij, ↓reduceIte,
      dist_comm (P i) (P j), stiffnessOffDiag_symm P b t j i]

theorem truncatedStiffnessMatrix_eq_stiffnessMatrix {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (b : Fin N → ℝ) (t δ : ℝ)
    (hcover : ∀ i j : Fin N, dist (P j) (P i) ≤ δ) :
    truncatedStiffnessMatrix P b t δ = stiffnessMatrix P b t := by
  ext i j
  have hnb : pointNeighborhood P δ i = Finset.univ := by ext k; simp [hcover i k]
  simp only [truncatedStiffnessMatrix, stiffnessMatrix, Matrix.of_apply, hnb]
  split_ifs with hij hdist
  · rfl
  · rfl
  · exact absurd (hcover i j) hdist

/-- Discrete LBO matrix `\hat{L}^t_P = B⁻¹ Q`. -/
def discreteLBOMatrix {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (massMatrix b)⁻¹ * stiffnessMatrix P b t

theorem discreteLBOMatrix_def {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t : ℝ) :
    discreteLBOMatrix P b t = (massMatrix b)⁻¹ * stiffnessMatrix P b t :=
  discreteLBOMatrix.eq_1 P b t

/-- Exact equivalence between the pointwise discrete LBO operator `\hat{\Delta}^t_P f` and matrix
multiplication `(B⁻¹ Q^δ) f` for any truncation radius `δ` and nonzero mass weights `b_i ≠ 0`. -/
theorem discreteLBOOp_eq_truncated_mulVec {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    {b : Fin N → ℝ} (hb : ∀ i, b i ≠ 0) (t δ : ℝ) (f : Fin N → ℝ) :
    discreteLBOOp P b t δ f = ((massMatrix b)⁻¹ * truncatedStiffnessMatrix P b t δ) *ᵥ f := by
  ext i
  have hinv : (massMatrix b)⁻¹ = Matrix.diagonal (fun k ↦ (b k)⁻¹) := by
    refine Matrix.inv_eq_right_inv (A := massMatrix b) ?_
    rw [massMatrix, Matrix.diagonal_mul_diagonal]
    ext j k
    by_cases h : j = k
    · subst h; simp [mul_inv_cancel₀ (hb j)]
    · simp [h]
  simp only [discreteLBOOp, hinv, ← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_diagonal]
  change _ = (b i)⁻¹ * ∑ j : Fin N, truncatedStiffnessMatrix P b t δ i j * f j
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ truncatedStiffnessMatrix P b t δ i j * f j)
    (Finset.mem_univ i)]
  have hdiag : truncatedStiffnessMatrix P b t δ i i =
      -∑ k ∈ (pointNeighborhood P δ i).erase i, stiffnessOffDiag P b t i k := by
    simp [truncatedStiffnessMatrix]
  have hrest : ∑ j ∈ Finset.univ.erase i, truncatedStiffnessMatrix P b t δ i j * f j =
      ∑ j ∈ (pointNeighborhood P δ i).erase i, stiffnessOffDiag P b t i j * f j := by
    have hsub : (pointNeighborhood P δ i).erase i ⊆ Finset.univ.erase i :=
      Finset.erase_subset_erase i (Finset.subset_univ _)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hdist : dist (P j) (P i) ≤ δ :=
        (mem_pointNeighborhood_iff P δ i j).mp (Finset.mem_erase.mp hj).2
      simp [truncatedStiffnessMatrix, hji, hdist]
    · intro j hj hnot
      have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hndist : ¬ dist (P j) (P i) ≤ δ := fun hd ↦
        hnot (Finset.mem_erase.mpr ⟨hji.symm, (mem_pointNeighborhood_iff P δ i j).mpr hd⟩)
      simp [truncatedStiffnessMatrix, hji, hndist]
  rw [hdiag, hrest, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, add_comm,
    ← Finset.sum_add_distrib]
  have hsplit : ∑ x ∈ (pointNeighborhood P δ i).erase i,
      (stiffnessOffDiag P b t i x * f x + -(stiffnessOffDiag P b t i x * f i)) =
      ∑ j ∈ (pointNeighborhood P δ i).erase i, stiffnessOffDiag P b t i j * (f j - f i) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  have hterm : ∑ j ∈ pointNeighborhood P δ i,
      Real.exp (-(‖P j - P i‖ ^ 2) / (4 * t)) * (f j - f i) * b j =
      ∑ j ∈ (pointNeighborhood P δ i).erase i,
        Real.exp (-(‖P j - P i‖ ^ 2) / (4 * t)) * (f j - f i) * b j := by
    by_cases himem : i ∈ pointNeighborhood P δ i
    · rw [← Finset.add_sum_erase (pointNeighborhood P δ i) _ himem]; simp
    · rw [Finset.erase_eq_of_notMem himem]
  rw [hterm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [stiffnessOffDiag, norm_sub_rev (P i) (P j)]
  have hbi : b i ≠ 0 := hb i
  field_simp [hbi]

/-- Exact equivalence between `\hat{\Delta}^t_P f` and `\hat{L}^t_P f = B⁻¹ Q f` when the
`δ`-neighborhood covers all pairwise distances in `P` and `b_i ≠ 0`. -/
theorem discreteLBOOp_eq_mulVec {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    {b : Fin N → ℝ} (hb : ∀ i, b i ≠ 0) (t δ : ℝ)
    (hcover : ∀ i j : Fin N, dist (P j) (P i) ≤ δ) (f : Fin N → ℝ) :
    discreteLBOOp P b t δ f = discreteLBOMatrix P b t *ᵥ f := by
  rw [discreteLBOOp_eq_truncated_mulVec P hb t δ f,
    truncatedStiffnessMatrix_eq_stiffnessMatrix P b t δ hcover, discreteLBOMatrix_def]

/-- Genuine 3D two-point counterexample showing that when `δ < dist (P 1) (P 0)`, the untruncated
matrix `discreteLBOMatrix P b t` differs from the `P_δ`-truncated operator `discreteLBOOp`. -/
theorem discreteLBOOp_ne_mulVec_of_lt_dist :
    let P : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![0, EuclideanSpace.single 0 2]
    let b : Fin 2 → ℝ := ![1, 1]
    let f : Fin 2 → ℝ := ![0, 1]
    (∀ i, 0 < b i) ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≥ 10 * (1 / 20 : ℝ) ∧
      discreteLBOOp P b 1 1 f 0 ≠ (discreteLBOMatrix P b 1 *ᵥ f) 0 := by
  intro P b f
  refine ⟨fun i ↦ by fin_cases i <;> simp [b], zero_lt_one, by norm_num, fun hEq ↦ ?_⟩
  have hdist10 : ¬ dist (P 1) (P 0) ≤ 1 := by
    have hsq : dist (P 1) (P 0) ^ 2 = 4 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      simp [P]
      norm_num
    nlinarith [dist_nonneg (x := P 1) (y := P 0)]
  have hnb : pointNeighborhood P 1 0 = {0} := by
    ext j
    fin_cases j
    · simp [P]
    · simp [mem_pointNeighborhood_iff, hdist10]
  have hL : discreteLBOOp P b 1 1 f 0 = 0 := by
    simp [discreteLBOOp, hnb]
  have hinv : (massMatrix b)⁻¹ = 1 := by
    have hB : massMatrix b = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [massMatrix, b]
    rw [hB]
    exact Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have hR : (discreteLBOMatrix P b 1 *ᵥ f) 0 = stiffnessOffDiag P b 1 0 1 := by
    rw [discreteLBOMatrix_def, hinv, Matrix.one_mul]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, f]
  have hpos : 0 < stiffnessOffDiag P b 1 0 1 := by
    unfold stiffnessOffDiag
    have hb0 : b 0 = 1 := rfl
    have hb1 : b 1 = 1 := rfl
    rw [hb0, hb1]
    positivity
  linarith

theorem stiffnessMatrix_isSymm {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t : ℝ) : (stiffnessMatrix P b t).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [stiffnessMatrix_apply_ne P b t (Ne.symm hij),
      stiffnessMatrix_apply_ne P b t hij, stiffnessOffDiag_symm]

theorem isHermitian_stiffnessMatrix {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t : ℝ) : (stiffnessMatrix P b t).IsHermitian :=
  stiffnessMatrix_isSymm P b t

theorem stiffnessMatrix_rowSum_zero {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    ∑ j : Fin N, stiffnessMatrix P b t i j = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), stiffnessMatrix_apply_diag]
  have hsum : ∑ j ∈ Finset.univ.erase i, stiffnessMatrix P b t i j =
      ∑ j ∈ Finset.univ.erase i, stiffnessOffDiag P b t i j :=
    Finset.sum_congr rfl fun j hj ↦
      stiffnessMatrix_apply_ne P b t (Finset.mem_erase.mp hj).1.symm
  rw [hsum, neg_add_cancel]

/-- Quadratic form identity for `-Q`:
`v ⬝ᵥ ((-Q) *ᵥ v) = (1 / 2) * ∑ i, ∑ j, q_offdiag(i, j) * (v i - v j)^2`. -/
theorem dotProduct_neg_stiffnessMatrix_eq {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t : ℝ) (v : Fin N → ℝ) :
    v ⬝ᵥ ((-stiffnessMatrix P b t) *ᵥ v) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        (if i = j then 0 else stiffnessOffDiag P b t i j) * (v i - v j) ^ 2 := by
  let w : Fin N → Fin N → ℝ := fun i j ↦ if i = j then 0 else stiffnessOffDiag P b t i j
  have hw_symm : ∀ i j, w i j = w j i := fun i j ↦ by
    by_cases h : i = j
    · subst h; simp [w]
    · simp [w, h, Ne.symm h, stiffnessOffDiag_symm]
  have hQ : ∀ i, (-stiffnessMatrix P b t) i i = ∑ j : Fin N, w i j := fun i ↦ by
    simp only [Matrix.neg_apply, stiffnessMatrix_apply_diag, neg_neg, w]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
  have hQne : ∀ i j, i ≠ j → (-stiffnessMatrix P b t) i j = -w i j := fun i j hij ↦ by
    simp [Matrix.neg_apply, hij, w]
  have hrow : ∀ i, ((-stiffnessMatrix P b t) *ᵥ v) i = ∑ j : Fin N, w i j * (v i - v j) := by
    intro i
    change ∑ j : Fin N, (-stiffnessMatrix P b t) i j * v j = ∑ j : Fin N, w i j * (v i - v j)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hQ i]
    have h1 : ∑ j ∈ Finset.univ.erase i, (-stiffnessMatrix P b t) i j * v j =
        ∑ j ∈ Finset.univ.erase i, -(w i j * v j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hQne i j (Finset.mem_erase.mp hj).1.symm, neg_mul]
    have h2 : ∑ j : Fin N, w i j = ∑ j ∈ Finset.univ.erase i, w i j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp [w]
    rw [h1, h2, Finset.sum_mul, ← Finset.sum_add_distrib]
    have h3 : ∑ j : Fin N, w i j * (v i - v j) =
        ∑ j ∈ Finset.univ.erase i, w i j * (v i - v j) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp [w]
    rw [h3]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdot : v ⬝ᵥ ((-stiffnessMatrix P b t) *ᵥ v) =
       ∑ i : Fin N, ∑ j : Fin N, w i j * v i * (v i - v j) := by
    simp only [dotProduct, hrow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hswap : ∑ i : Fin N, ∑ j : Fin N, w i j * v i * (v i - v j) =
      ∑ i : Fin N, ∑ j : Fin N, w i j * (-v j) * (v i - v j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hw_symm i j]; ring
  have hdouble : 2 * (v ⬝ᵥ ((-stiffnessMatrix P b t) *ᵥ v)) =
      ∑ i : Fin N, ∑ j : Fin N, w i j * (v i - v j) ^ 2 := by
    calc 2 * (v ⬝ᵥ ((-stiffnessMatrix P b t) *ᵥ v))
        = (∑ i : Fin N, ∑ j : Fin N, w i j * v i * (v i - v j)) +
            (∑ i : Fin N, ∑ j : Fin N, w i j * (-v j) * (v i - v j)) := by
          rw [two_mul]; conv_lhs => arg 1; rw [hdot]; arg 2
          rw [hdot, hswap]
      _ = ∑ i : Fin N, ∑ j : Fin N, w i j * (v i - v j) ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- For nonnegative mass weights `b`, the negated discrete LBO stiffness matrix `-Q` is positive
semidefinite. -/
theorem neg_stiffnessMatrix_posSemidef {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i) (t : ℝ) :
    (-stiffnessMatrix P b t).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(stiffnessMatrix_isSymm P b t).neg, fun v ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_neg_stiffnessMatrix_eq]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  refine mul_nonneg ?_ (sq_nonneg _)
  split_ifs
  · exact le_rfl
  · exact stiffnessOffDiag_nonneg P hb t i j

/-- Symmetrically normalized stiffness matrix `B^{-1/2} (-Q) B^{-1/2}`. -/
def symNormStiffness {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  massMatrixInvSqrt b * (-stiffnessMatrix P b t) * massMatrixInvSqrt b

theorem isHermitian_symNormStiffness {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t : ℝ) : (symNormStiffness P b t).IsHermitian := by
  rw [symNormStiffness, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [(massMatrixInvSqrt_isSymm b).eq, (stiffnessMatrix_isSymm P b t).neg.eq]

theorem posSemidef_symNormStiffness {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i) (t : ℝ) :
    (symNormStiffness P b t).PosSemidef := by
  have h1 : massMatrixInvSqrt b = (massMatrixInvSqrt b)ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (massMatrixInvSqrt_isSymm b).eq]
  rw [symNormStiffness]
  simpa only [← h1] using
    (neg_stiffnessMatrix_posSemidef P hb t).conjTranspose_mul_mul_same (massMatrixInvSqrt b)

/-- Nonnegative discrete LBO eigenvalues `λ_i` solving `Q H = -B H Λ`. -/
def pmhbEigenvalues {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  (isHermitian_symNormStiffness P b t).eigenvalues

/-- Point cloud manifold harmonic basis matrix `H = B^{-1/2} U`. -/
def pmhbMatrix {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  massMatrixInvSqrt b * (isHermitian_symNormStiffness P b t).eigenvectorUnitary

theorem pmhbEigenvalues_nonneg {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i) (t : ℝ) (i : Fin N) :
    0 ≤ pmhbEigenvalues P b t i :=
  (posSemidef_symNormStiffness P hb t).eigenvalues_nonneg i

/-- The constructed PMHB matrix satisfies the `B`-orthonormality condition `Hᵀ * B * H = I`. -/
theorem pmhbMatrix_orthogonality {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) (t : ℝ) :
    (pmhbMatrix P b t)ᵀ * massMatrix b * pmhbMatrix P b t = 1 := by
  let U : Matrix (Fin N) (Fin N) ℝ :=
    (isHermitian_symNormStiffness P b t).eigenvectorUnitary
  have hU : Uᵀ * U = 1 := by
    have hmem := (isHermitian_symNormStiffness P b t).eigenvectorUnitary.prop
    rw [Matrix.mem_unitaryGroup_iff'] at hmem
    simpa [U, star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmem
  have hInv : massMatrixInvSqrt b * massMatrix b * massMatrixInvSqrt b = 1 := by
    calc massMatrixInvSqrt b * massMatrix b * massMatrixInvSqrt b
        = massMatrixInvSqrt b * (massMatrixSqrt b * massMatrixSqrt b) * massMatrixInvSqrt b := by
            rw [massMatrixSqrt_mul_self (fun i ↦ (hb i).le)]
      _ = (massMatrixInvSqrt b * massMatrixSqrt b) * (massMatrixSqrt b * massMatrixInvSqrt b) := by
            simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by
            rw [massMatrixInvSqrt_mul_massMatrixSqrt hb, massMatrixSqrt_mul_massMatrixInvSqrt hb]
      _ = 1 := Matrix.one_mul 1
  calc (pmhbMatrix P b t)ᵀ * massMatrix b * pmhbMatrix P b t
      = (Uᵀ * (massMatrixInvSqrt b)ᵀ) * massMatrix b * (massMatrixInvSqrt b * U) := by
          simp [pmhbMatrix, U, Matrix.transpose_mul]
    _ = Uᵀ * (massMatrixInvSqrt b * massMatrix b * massMatrixInvSqrt b) * U := by
          rw [(massMatrixInvSqrt_isSymm b).eq]; simp only [Matrix.mul_assoc]
    _ = Uᵀ * U := by rw [hInv, Matrix.mul_one]
    _ = 1 := hU

/-- The constructed PMHB matrix `H` and eigenvalues `λ` solve the generalized eigenvalue problem
`Q * H = - (B * H * diag(λ))`. -/
theorem pmhbMatrix_generalized_eigenproblem {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) (t : ℝ) :
    stiffnessMatrix P b t * pmhbMatrix P b t =
      -(massMatrix b * pmhbMatrix P b t * Matrix.diagonal (pmhbEigenvalues P b t)) := by
  let S := symNormStiffness P b t
  have hS : S.IsHermitian := isHermitian_symNormStiffness P b t
  let U : Matrix (Fin N) (Fin N) ℝ := hS.eigenvectorUnitary
  have hspec : S = U * Matrix.diagonal (pmhbEigenvalues P b t) * star U := by
    simpa [S, U, pmhbEigenvalues, Unitary.conjStarAlgAut_apply] using hS.spectral_theorem
  have hU : star U * U = 1 := by
    have hmem := hS.eigenvectorUnitary.prop
    rw [Matrix.mem_unitaryGroup_iff'] at hmem
    exact hmem
  have hSU : S * U = U * Matrix.diagonal (pmhbEigenvalues P b t) := by
    calc S * U = (U * Matrix.diagonal (pmhbEigenvalues P b t) * star U) * U := by rw [hspec]
      _ = U * Matrix.diagonal (pmhbEigenvalues P b t) * (star U * U) := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (pmhbEigenvalues P b t) := by rw [hU, Matrix.mul_one]
  have hH : pmhbMatrix P b t = massMatrixInvSqrt b * U := by
    rw [pmhbMatrix]
  have hL : massMatrixSqrt b * (S * U) = -(stiffnessMatrix P b t * pmhbMatrix P b t) := by
    calc massMatrixSqrt b * (S * U)
        = (massMatrixSqrt b * massMatrixInvSqrt b) * (-stiffnessMatrix P b t) *
            (massMatrixInvSqrt b * U) := by
          simp only [S, symNormStiffness, Matrix.mul_assoc]
      _ = -(stiffnessMatrix P b t * pmhbMatrix P b t) := by
          rw [massMatrixSqrt_mul_massMatrixInvSqrt hb, Matrix.one_mul, hH, Matrix.neg_mul]
  have hR : massMatrixSqrt b * (U * Matrix.diagonal (pmhbEigenvalues P b t)) =
      massMatrix b * pmhbMatrix P b t * Matrix.diagonal (pmhbEigenvalues P b t) := by
    calc massMatrixSqrt b * (U * Matrix.diagonal (pmhbEigenvalues P b t))
        = massMatrixSqrt b * ((massMatrixSqrt b * massMatrixInvSqrt b) * U) *
            Matrix.diagonal (pmhbEigenvalues P b t) := by
          rw [massMatrixSqrt_mul_massMatrixInvSqrt hb, Matrix.one_mul, Matrix.mul_assoc]
      _ = (massMatrixSqrt b * massMatrixSqrt b) * (massMatrixInvSqrt b * U) *
            Matrix.diagonal (pmhbEigenvalues P b t) := by
          simp only [Matrix.mul_assoc]
      _ = massMatrix b * pmhbMatrix P b t * Matrix.diagonal (pmhbEigenvalues P b t) := by
          rw [massMatrixSqrt_mul_self (fun i ↦ (hb i).le), hH]
  have hEq : -(stiffnessMatrix P b t * pmhbMatrix P b t) =
      massMatrix b * pmhbMatrix P b t * Matrix.diagonal (pmhbEigenvalues P b t) := by
    rw [← hL, hSU, hR]
  exact neg_eq_iff_eq_neg.mp hEq

/-- Forward point cloud manifold harmonic transform (PMHT) spectral coefficients
`\tilde{f} = Hᵀ B f`. -/
def pmhtCoeffs {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (f : Fin N → ℝ) : Fin N → ℝ :=
  (Hᵀ * massMatrix b) *ᵥ f

theorem pmhtCoeffs_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (f : Fin N → ℝ) :
    pmhtCoeffs H b f = (Hᵀ * massMatrix b) *ᵥ f :=
  pmhtCoeffs.eq_1 H b f

/-- Inverse PMHT synthesis `f = H \tilde{f} = ∑_i \tilde{f}_i H_{\cdot, i}`. -/
def pmhtReconstruct {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (fhat : Fin N → ℝ) : Fin N → ℝ :=
  H *ᵥ fhat

theorem pmhtReconstruct_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (fhat : Fin N → ℝ) :
    pmhtReconstruct H fhat = H *ᵥ fhat :=
  pmhtReconstruct.eq_1 H fhat

/-- Exact reconstruction of the PMHT when `Hᵀ B H = I`. -/
theorem pmhtReconstruct_pmhtCoeffs {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hH : Hᵀ * massMatrix b * H = 1) (f : Fin N → ℝ) :
    pmhtReconstruct H (pmhtCoeffs H b f) = f := by
  have h1 : H * (Hᵀ * massMatrix b) = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin N))).mp
      (by simpa [Matrix.mul_assoc] using hH)
  rw [pmhtReconstruct_def, pmhtCoeffs_def, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

end DiscreteLBO

/-! ### 3. Continuous and Discrete Fractional Fourier Transforms -/

section FRFT

/-- Rotation angle `β = p π / 2` of the order-`p` FRFT. -/
def frftAngle (p : ℝ) : ℝ :=
  p * Real.pi / 2

theorem frftAngle_def (p : ℝ) : frftAngle p = p * Real.pi / 2 :=
  frftAngle.eq_1 p

/-- Continuous FRFT integral kernel `K_p(t, u)` for non-integer-`π` rotation angles
`sin(pπ/2) ≠ 0`. -/
def frftKernel (p t u : ℝ) : ℂ :=
  let β := frftAngle p
  let cotβ : ℂ := ((Real.cos β / Real.sin β : ℝ) : ℂ)
  let cscβ : ℂ := ((Real.sin β : ℝ)⁻¹ : ℂ)
  (1 - Complex.I * cotβ) ^ (1 / 2 : ℂ) *
    Complex.exp (Complex.I * Real.pi *
      (((t ^ 2 : ℝ) : ℂ) * cotβ - 2 * (t : ℂ) * (u : ℂ) * cscβ + ((u ^ 2 : ℝ) : ℂ) * cotβ))

theorem frftKernel_def (p t u : ℝ) :
    frftKernel p t u =
      let β := frftAngle p
      let cotβ : ℂ := ((Real.cos β / Real.sin β : ℝ) : ℂ)
      let cscβ : ℂ := ((Real.sin β : ℝ)⁻¹ : ℂ)
      (1 - Complex.I * cotβ) ^ (1 / 2 : ℂ) *
        Complex.exp (Complex.I * Real.pi *
          (((t ^ 2 : ℝ) : ℂ) * cotβ - 2 * (t : ℂ) * (u : ℂ) * cscβ + ((u ^ 2 : ℝ) : ℂ) * cotβ)) :=
  frftKernel.eq_1 p t u

/-- Period-4 invariance of the continuous FRFT kernel `K_{p+4}(t, u) = K_p(t, u)`. -/
theorem frftKernel_period_four (p t u : ℝ) :
    frftKernel (p + 4) t u = frftKernel p t u := by
  have hang : frftAngle (p + 4) = frftAngle p + 2 * Real.pi := by
    rw [frftAngle_def, frftAngle_def]; ring
  simp only [frftKernel_def, hang, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- At orders `p = 4n + 1` (`β = 2nπ + π/2`), the continuous FRFT kernel reduces to the standard
Fourier kernel `exp(-2π i t u)`. -/
theorem frftKernel_four_mul_add_one (n : ℤ) (t u : ℝ) :
    frftKernel (4 * (n : ℝ) + 1) t u =
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (u : ℂ)) := by
  have hang : frftAngle (4 * (n : ℝ) + 1) = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by
    rw [frftAngle_def]; ring
  have hcos : Real.cos (frftAngle (4 * (n : ℝ) + 1)) = 0 := by
    rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two]
  have hsin : Real.sin (frftAngle (4 * (n : ℝ) + 1)) = 1 := by
    rw [hang, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
  simp only [frftKernel_def, hcos, hsin, zero_div, Complex.ofReal_zero, mul_zero, sub_zero,
    Complex.one_cpow, one_mul, inv_one, Complex.ofReal_one, zero_sub, add_zero]
  congr 1
  ring

/-- Continuous integral FRFT `\mathcal{F}_p[x](u)`. -/
def frftIntegral (p : ℝ) (x : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ t : ℝ, x t * frftKernel p t u

theorem frftIntegral_def (p : ℝ) (x : ℝ → ℂ) (u : ℝ) :
    frftIntegral p x u = ∫ t : ℝ, x t * frftKernel p t u :=
  frftIntegral.eq_1 p x u

/-- Period-4 invariance of the continuous integral FRFT. -/
theorem frftIntegral_period_four (p : ℝ) (x : ℝ → ℂ) (u : ℝ) :
    frftIntegral (p + 4) x u = frftIntegral p x u := by
  simp only [frftIntegral_def, frftKernel_period_four]

/-- Hermite–Gaussian eigenfunctions `\psi_n(u)` normalized to the `exp(-2π i u ξ)` Fourier
convention, reusing `TauCeti.twoPiHermiteFunction`. -/
def hermiteGaussian (n : ℕ) (u : ℝ) : ℝ :=
  TauCeti.twoPiHermiteFunction n u

theorem hermiteGaussian_def (n : ℕ) (u : ℝ) :
    hermiteGaussian n u = TauCeti.twoPiHermiteFunction n u :=
  hermiteGaussian.eq_1 n u

@[simp]
theorem hermiteGaussian_zero_eq (u : ℝ) :
    hermiteGaussian 0 u =
      (Real.sqrt (Real.sqrt (2 * Real.pi)) / Real.sqrt (Real.sqrt Real.pi)) *
        Real.exp (-Real.pi * u ^ 2) := by
  rw [hermiteGaussian_def, TauCeti.twoPiHermiteFunction_zero]

/-- Spectral fractional Fourier operator `\mathcal{F}^{(\alpha)}` on `L²(ℝ; ℂ)` defined via
`Gabor.fractionalFourier (α * Real.pi / 2)`. -/
def frftSpectralOp (α : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Gabor.fractionalFourier (frftAngle α)

theorem frftSpectralOp_def (α : ℝ) :
    frftSpectralOp α = Gabor.fractionalFourier (frftAngle α) :=
  frftSpectralOp.eq_1 α

/-- Spectral eigenvalue relation
`\mathcal{F}^{(\alpha)} \psi_\ell = e^{-i\alpha\ell\pi/2} \psi_\ell` on the Hermite–Gaussian basis
in `L²(ℝ; ℂ)`. -/
theorem frftSpectralOp_hermiteGaussian (α : ℝ) (ℓ : ℕ) :
    frftSpectralOp α (TauCeti.twoPiHermiteFunctionLp ℂ ℓ) =
      Complex.exp (-Complex.I * (α : ℂ) * (ℓ : ℂ) * (Real.pi : ℂ) / 2) •
        TauCeti.twoPiHermiteFunctionLp ℂ ℓ := by
  rw [frftSpectralOp_def, frftAngle_def, Gabor.fractionalFourier_twoPiHermiteFunctionLp]
  congr 2
  push_cast
  ring

theorem frftSpectralOp_one :
    frftSpectralOp 1 = MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ := by
  rw [frftSpectralOp_def, frftAngle_def, one_mul, Gabor.fractionalFourier_pi_div_two]

/-- Period-4 invariance of the spectral FRFT operator on `L²(ℝ; ℂ)`. -/
theorem frftSpectralOp_period_four (α : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    frftSpectralOp (α + 4) f = frftSpectralOp α f := by
  apply (TauCeti.twoPiHermiteHilbertBasis ℂ).repr.injective
  ext n
  simp only [frftSpectralOp_def, frftAngle_def, Gabor.repr_fractionalFourier]
  have hexp :
      Complex.exp (-Complex.I * (((α + 4) * Real.pi / 2 : ℝ) : ℂ) * (n : ℂ)) =
        Complex.exp (-Complex.I * ((α * Real.pi / 2 : ℝ) : ℂ) * (n : ℂ)) := by
    have hsum : -Complex.I * (((α + 4) * Real.pi / 2 : ℝ) : ℂ) * (n : ℂ) =
        -Complex.I * ((α * Real.pi / 2 : ℝ) : ℂ) * (n : ℂ) +
          ((-(n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-(n : ℤ)), mul_one]
  rw [hexp]

/-- At orders `p = 4n + 1`, the spectral FRFT operator reduces to the unitary Fourier transform on
`L²(ℝ; ℂ)`. -/
theorem frftSpectralOp_four_mul_add_one (n : ℤ) :
    frftSpectralOp (4 * (n : ℝ) + 1) = MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ := by
  ext1 f
  rw [← frftSpectralOp_one]
  apply (TauCeti.twoPiHermiteHilbertBasis ℂ).repr.injective
  ext k
  simp only [frftSpectralOp_def, frftAngle_def, Gabor.repr_fractionalFourier]
  have hexp :
      Complex.exp (-Complex.I * (((4 * (n : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) * (k : ℂ)) =
        Complex.exp (-Complex.I * ((1 * Real.pi / 2 : ℝ) : ℂ) * (k : ℂ)) := by
    have hsum : -Complex.I * (((4 * (n : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) * (k : ℂ) =
        -Complex.I * ((1 * Real.pi / 2 : ℝ) : ℂ) * (k : ℂ) +
          ((-n * (k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-n * (k : ℤ)), mul_one]
  rw [hexp]

/-- Truncated spectral FRFT kernel `∑_{ℓ < K} ψ_ℓ(u) e^{-iαℓπ/2} ψ_ℓ(u')`. -/
def frftSpectralKernelTrunc (α : ℝ) (K : ℕ) (u u' : ℝ) : ℂ :=
  ∑ ℓ ∈ Finset.range K,
    (hermiteGaussian ℓ u : ℂ) *
      Complex.exp (-Complex.I * (α : ℂ) * (ℓ : ℂ) * (Real.pi : ℂ) / 2) *
      (hermiteGaussian ℓ u' : ℂ)

/-- Discrete FRFT matrix `F^α_{m,n} = ∑_k φ_m^{(k)} e^{-iαπk/2} φ_n^{(k)}` constructed from a real
orthogonal basis matrix `φ` whose columns are discrete Hermite–Gaussian vectors. -/
def dfrftMatrix {N : ℕ} (φ : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  φ.map Complex.ofReal *
    Matrix.diagonal (fun k : Fin N ↦
      Complex.exp (-Complex.I * (α : ℂ) * (Real.pi : ℂ) * ((k : ℕ) : ℂ) / 2)) *
    (φ.map Complex.ofReal)ᵀ

theorem dfrftMatrix_apply {N : ℕ} (φ : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (m n : Fin N) :
    dfrftMatrix φ α m n =
      ∑ k : Fin N, (φ m k : ℂ) *
        Complex.exp (-Complex.I * (α : ℂ) * (Real.pi : ℂ) * ((k : ℕ) : ℂ) / 2) *
        (φ n k : ℂ) := by
  rw [dfrftMatrix]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.map_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj; simp [hbj]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

theorem dfrftMatrix_zero {N : ℕ} {φ : Matrix (Fin N) (Fin N) ℝ}
    (hφ : φ ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    dfrftMatrix φ 0 = 1 := by
  have h1 : (φ.map Complex.ofReal) * (φ.map Complex.ofReal)ᵀ = 1 := by
    rw [Matrix.mem_orthogonalGroup_iff] at hφ
    ext i j
    have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ (M i j : ℂ)) hφ
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, apply_ite Complex.ofReal]
      using hij
  simp only [dfrftMatrix, Complex.ofReal_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero,
    Matrix.diagonal_one, Matrix.mul_one, h1]

theorem dfrftMatrix_add {N : ℕ} {φ : Matrix (Fin N) (Fin N) ℝ}
    (hφ : φ ∈ Matrix.orthogonalGroup (Fin N) ℝ) (α β : ℝ) :
    dfrftMatrix φ α * dfrftMatrix φ β = dfrftMatrix φ (α + β) := by
  have hT : (φ.map Complex.ofReal)ᵀ * (φ.map Complex.ofReal) = 1 := by
    rw [Matrix.mem_orthogonalGroup_iff'] at hφ
    ext i j
    have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ (M i j : ℂ)) hφ
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, apply_ite Complex.ofReal]
      using hij
  simp only [dfrftMatrix, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((φ.map Complex.ofReal)ᵀ) (φ.map Complex.ofReal), hT, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  congr 1; congr 1; congr 1; ext k
  change Complex.exp (-Complex.I * (α : ℂ) * (Real.pi : ℂ) * ((k : ℕ) : ℂ) / 2) *
      Complex.exp (-Complex.I * (β : ℂ) * (Real.pi : ℂ) * ((k : ℕ) : ℂ) / 2) =
    Complex.exp (-Complex.I * ((α + β : ℝ) : ℂ) * (Real.pi : ℂ) * ((k : ℕ) : ℂ) / 2)
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem dfrftMatrix_mem_unitaryGroup {N : ℕ} {φ : Matrix (Fin N) (Fin N) ℝ}
    (hφ : φ ∈ Matrix.orthogonalGroup (Fin N) ℝ) (α : ℝ) :
    dfrftMatrix φ α ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star (dfrftMatrix φ α) = dfrftMatrix φ (-α) := by
    ext i j
    rw [star_eq_conjTranspose, Matrix.conjTranspose_apply, dfrftMatrix_apply, dfrftMatrix_apply]
    simp only [Complex.star_def, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc : (starRingEnd ℂ) (-Complex.I * (α : ℂ) * (Real.pi : ℂ) * ((k : ℕ) : ℂ) / 2) =
        -Complex.I * ((-α : ℝ) : ℂ) * (Real.pi : ℂ) * ((k : ℕ) : ℂ) / 2 := by
      simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_natCast, map_ofNat]
      push_cast; ring
    rw [hc]; ring
  rw [hstar, dfrftMatrix_add hφ α (-α), add_neg_cancel, dfrftMatrix_zero hφ]

theorem dfrftMatrix_period_four {N : ℕ} (φ : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) :
    dfrftMatrix φ (α + 4) = dfrftMatrix φ α := by
  ext m n
  simp only [dfrftMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp :
      Complex.exp (-Complex.I * ((α + 4 : ℝ) : ℂ) * (Real.pi : ℂ) * ((k : ℕ) : ℂ) / 2) =
        Complex.exp (-Complex.I * (α : ℂ) * (Real.pi : ℂ) * ((k : ℕ) : ℂ) / 2) := by
    have hsum : -Complex.I * ((α + 4 : ℝ) : ℂ) * (Real.pi : ℂ) * ((k : ℕ) : ℂ) / 2 =
        -Complex.I * (α : ℂ) * (Real.pi : ℂ) * ((k : ℕ) : ℂ) / 2 +
          (-(k : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

end FRFT

end Papers.arxiv_2605_00042
