module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin-Duk Park, Won-Yong Shin, "Memory Is No
   Longer a Bottleneck: Memory-Efficient Graph Filtering for Scalable Collaborative Filtering",
   arXiv:2606.21540 (v1), https://arxiv.org/abs/2606.21540. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Preliminaries: Graph Signal Processing and Krylov Subspaces

Formalization of Section III of Jin-Duk Park and Won-Yong Shin, *"Memory Is No Longer a
Bottleneck: Memory-Efficient Graph Filtering for Scalable Collaborative Filtering"*
(`arXiv:2606.21540v1`), proved under standard Lean axioms on canonical `Mathlib` and
`PaperLib` carriers:

1. **Graph Laplacians and smoothness quadratic forms**: degree matrix `degreeMatrix`,
   combinatorial Laplacian `graphLaplacian` (`L = D - A`, bridged to `Matrix.outLaplacian`),
   normalized adjacency `normalizedAdjacency` (`D^{-1/2} A D^{-1/2}`) and normalized Laplacian
   `normalizedLaplacian` (`I - D^{-1/2} A D^{-1/2}`), positive semidefiniteness, and
   `graphSmoothness` versus `laplacianQuadForm`.
2. **Graph Fourier transform, graph filters, and graph convolution**: orthogonal eigenvector
   matrix `eigenvectorOrthogonal` ordered by `Matrix.IsHermitian.eigenvaluesInc`, forward and
   inverse GFT (`graphFourierTransform`, `invGraphFourierTransform`), Parseval identity, spectral
   `graphFilter` bridged to `Matrix.IsHermitian.cfc` / `cfc`, shifted-Laplacian polynomial
   response `∑ a_n (1 - λ)^n` on `L = I - P`, and `graphConvolution` with smoothness contraction.
3. **$k$-low-pass graph filters**: passband minimum `lowPassMin`, stopband maximum `highPassMax`,
   attenuation ratio `lpfRatio`, and `IsKLowPass` with pairwise response characterization and
   instantiation on antitone positive responses including the Gaussian filter `e^{-τ λ^2}`.
4. **Krylov subspaces**: `matrixKrylovSubspace` and `euclideanKrylovSubspace` built on
   `Module.End.krylovSubspace`, power-span characterization, polynomial degree-`< K`
   parameterization, and dimension bounds.

## Main declarations

- `degreeMatrix`, `graphLaplacian`, `invSqrtDegreeMatrix`, `normalizedAdjacency`,
  `normalizedLaplacian`, `graphSmoothness`, `laplacianQuadForm`
- `graphLaplacian_eq_outLaplacian`, `posSemidef_graphLaplacian`,
  `normalizedLaplacian_eq_conj_graphLaplacian`, `posSemidef_normalizedLaplacian`,
  `laplacianQuadForm_graphLaplacian_eq_half_graphSmoothness`,
  `sum_lt_mul_sub_sq_eq_laplacianQuadForm`,
  `graphSmoothness_ne_laplacianQuadForm_counterexample`
- `eigenvectorOrthogonal`, `graphFourierTransform`, `invGraphFourierTransform`, `graphFilter`,
  `graphConvolution`, `spectral_decomp_eigenvaluesInc`, `graphFilter_eq_cfc`,
  `graphFilter_aeval`, `sum_Icc_smul_pow_eq_graphFilter_one_sub`,
  `graphConvolution_eq_invGFT_mul_GFT`, `laplacianQuadForm_graphConvolution_le`
- `lowPassMin`, `highPassMax`, `lpfRatio`, `IsKLowPass`, `isKLowPass_iff_forall_le`,
  `isKLowPass_gaussian`
- `matrixKrylovSubspace`, `euclideanKrylovSubspace`, `matrixKrylovSubspace_eq_span`,
  `mem_matrixKrylovSubspace_iff_exists_degreeLT`, `finrank_matrixKrylovSubspace_le`

## Source correspondence

- `arXiv:2606.21540v1`, Section III (`\label{section 2}`):
  - Section III.A, Eq. (1) & Footnote 1: `degreeMatrix`, `graphLaplacian`, `normalizedAdjacency`,
    `normalizedLaplacian`, `graphSmoothness`, `laplacianQuadForm`,
    `laplacianQuadForm_graphLaplacian_eq_half_graphSmoothness`,
    `sum_lt_mul_sub_sq_eq_laplacianQuadForm`.
  - Section III.A, GFT & Definition III.1, Eq. (2): `eigenvectorOrthogonal`,
    `graphFourierTransform`, `invGraphFourierTransform`, `graphFilter`, `graphFilter_eq_cfc`,
    `sum_Icc_smul_pow_eq_graphFilter_one_sub`.
  - Section III.A, Definition III.2 (`\label{def:graph_convolution}`, `\label{graph conv}`),
    Eq. (3): `graphConvolution`, `graphConvolution_eq_invGFT_mul_GFT`.
  - Section III.A, Definition III.3 (`\label{app:LPF}`), Eq. (4): `lowPassMin`, `highPassMax`,
    `lpfRatio`, `IsKLowPass`, `isKLowPass_iff_forall_le`, `isKLowPass_gaussian`.
  - Section III.B, Definition III.4 (`\label{pre:krly}`), Eq. (5): `matrixKrylovSubspace`,
    `matrixKrylovSubspace_eq_span`, `mem_matrixKrylovSubspace_iff_exists_degreeLT`.
-/

public section

open Matrix Polynomial

namespace Papers.arxiv_2606_21540

/-! ### Weighted Graph Laplacians and Smoothness Quadratic Form -/

section SmoothnessForms
variable {V : Type*} [Fintype V]

/-- Ordered-pair smoothness sum $\sum_{i,j} A_{i,j} (x_i - x_j)^2$ of a scalar graph signal
`x : V → ℝ` with respect to an adjacency matrix `A : Matrix V V ℝ`. -/
def graphSmoothness (A : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, A i j * (x i - x j) ^ 2

theorem graphSmoothness_def (A : Matrix V V ℝ) :
    graphSmoothness A = fun x ↦ ∑ i : V, ∑ j : V, A i j * (x i - x j) ^ 2 := by rfl

@[simp, grind =] theorem graphSmoothness_apply (A : Matrix V V ℝ) (x : V → ℝ) :
    graphSmoothness A x = ∑ i : V, ∑ j : V, A i j * (x i - x j) ^ 2 := by rfl

/-- Graph smoothness is nonnegative whenever `A` has nonnegative entries. -/
theorem graphSmoothness_nonneg {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (x : V → ℝ) :
    0 ≤ graphSmoothness A x := by
  rw [graphSmoothness_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (sq_nonneg _)

/-- Quadratic form $x^\top L x$ associated with a matrix `L : Matrix V V ℝ` and signal `x`. -/
def laplacianQuadForm (L : Matrix V V ℝ) (x : V → ℝ) : ℝ := x ⬝ᵥ (L *ᵥ x)

theorem laplacianQuadForm_def (L : Matrix V V ℝ) :
    laplacianQuadForm L = fun x ↦ x ⬝ᵥ (L *ᵥ x) := by rfl

@[simp, grind =] theorem laplacianQuadForm_apply (L : Matrix V V ℝ) (x : V → ℝ) :
    laplacianQuadForm L x = x ⬝ᵥ (L *ᵥ x) := by rfl

private lemma mulVec_one_eq_outWeight (A : Matrix V V ℝ) :
    (A *ᵥ fun _ : V ↦ (1 : ℝ)) = A.outWeight := by
  ext i; simp [mulVec, dotProduct, Matrix.outWeight_def]

end SmoothnessForms

section GraphLaplacian
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Combinatorial degree matrix $\mathrm{diag}(A \mathbf{1})$ of `A : Matrix V V ℝ`. -/
def degreeMatrix (A : Matrix V V ℝ) : Matrix V V ℝ := Matrix.diagonal (A *ᵥ fun _ ↦ 1)

theorem degreeMatrix_def (A : Matrix V V ℝ) :
    degreeMatrix A = Matrix.diagonal (A *ᵥ fun _ ↦ 1) := by rfl

@[simp, grind =] theorem degreeMatrix_apply (A : Matrix V V ℝ) (i j : V) :
    degreeMatrix A i j = if i = j then A.outWeight i else 0 := by
  rw [degreeMatrix_def, mulVec_one_eq_outWeight, diagonal_apply]

/-- Combinatorial graph Laplacian $L = D - A$ of an adjacency matrix `A : Matrix V V ℝ`. -/
def graphLaplacian (A : Matrix V V ℝ) : Matrix V V ℝ := degreeMatrix A - A

theorem graphLaplacian_def (A : Matrix V V ℝ) : graphLaplacian A = degreeMatrix A - A := by rfl

/-- The combinatorial graph Laplacian coincides with `Matrix.outLaplacian`. -/
theorem graphLaplacian_eq_outLaplacian (A : Matrix V V ℝ) :
    graphLaplacian A = A.outLaplacian := by
  rw [graphLaplacian_def, degreeMatrix_def, mulVec_one_eq_outWeight, Matrix.outLaplacian_def]

@[simp, grind =] theorem graphLaplacian_apply (A : Matrix V V ℝ) (i j : V) :
    graphLaplacian A i j = (if i = j then A.outWeight i else 0) - A i j := by
  rw [graphLaplacian_eq_outLaplacian, Matrix.outLaplacian_apply]

/-- `graphLaplacian A` is symmetric if and only if `A` is symmetric. -/
@[simp] theorem isSymm_graphLaplacian_iff (A : Matrix V V ℝ) :
    (graphLaplacian A).IsSymm ↔ A.IsSymm := by
  rw [graphLaplacian_eq_outLaplacian, Matrix.isSymm_outLaplacian_iff]

/-- For a symmetric adjacency matrix `A`, `graphLaplacian A` is Hermitian. -/
theorem isHermitian_graphLaplacian {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (graphLaplacian A).IsHermitian :=
  isHermitian_iff_isSymm.mpr ((isSymm_graphLaplacian_iff A).mpr hA)

/-- For a symmetric nonnegative adjacency matrix `A`, `graphLaplacian A` is positive
semidefinite. -/
theorem posSemidef_graphLaplacian {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hA_nonneg : ∀ i j, 0 ≤ A i j) : (graphLaplacian A).PosSemidef := by
  rw [graphLaplacian_eq_outLaplacian, ← Matrix.symOutLaplacian_eq_of_isSymm hA]
  exact Matrix.posSemidef_symOutLaplacian_of_isWeightBalanced hA_nonneg hA.isWeightBalanced

/-- Inverse square-root degree matrix $D^{-1/2} = \mathrm{diag}((A \mathbf{1})^{-1/2})$. -/
noncomputable def invSqrtDegreeMatrix (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ ((A *ᵥ fun _ ↦ 1) i) ^ (-(1 / 2 : ℝ))

theorem invSqrtDegreeMatrix_def (A : Matrix V V ℝ) :
    invSqrtDegreeMatrix A =
      Matrix.diagonal fun i ↦ ((A *ᵥ fun _ ↦ 1) i) ^ (-(1 / 2 : ℝ)) := by rfl

@[simp, grind =] theorem invSqrtDegreeMatrix_apply (A : Matrix V V ℝ) (i j : V) :
    invSqrtDegreeMatrix A i j = if i = j then (A.outWeight i) ^ (-(1 / 2 : ℝ)) else 0 := by
  rw [invSqrtDegreeMatrix_def, mulVec_one_eq_outWeight, diagonal_apply]

/-- Symmetric normalized adjacency matrix $\tilde{A} = D^{-1/2} A D^{-1/2}$. -/
noncomputable def normalizedAdjacency (A : Matrix V V ℝ) : Matrix V V ℝ :=
  invSqrtDegreeMatrix A * A * invSqrtDegreeMatrix A

theorem normalizedAdjacency_def (A : Matrix V V ℝ) :
    normalizedAdjacency A = invSqrtDegreeMatrix A * A * invSqrtDegreeMatrix A := by rfl

@[simp, grind =] theorem normalizedAdjacency_apply (A : Matrix V V ℝ) (i j : V) :
    normalizedAdjacency A i j =
      (A.outWeight i) ^ (-(1 / 2 : ℝ)) * A i j * (A.outWeight j) ^ (-(1 / 2 : ℝ)) := by
  rw [normalizedAdjacency_def, invSqrtDegreeMatrix_def, mulVec_one_eq_outWeight,
    mul_diagonal, diagonal_mul]

/-- Symmetric normalized graph Laplacian $I - D^{-1/2} A D^{-1/2}$. -/
noncomputable def normalizedLaplacian (A : Matrix V V ℝ) : Matrix V V ℝ :=
  1 - normalizedAdjacency A

theorem normalizedLaplacian_def (A : Matrix V V ℝ) :
    normalizedLaplacian A = 1 - normalizedAdjacency A := by rfl

@[simp, grind =] theorem normalizedLaplacian_apply (A : Matrix V V ℝ) (i j : V) :
    normalizedLaplacian A i j =
      (if i = j then 1 else 0) -
        (A.outWeight i) ^ (-(1 / 2 : ℝ)) * A i j * (A.outWeight j) ^ (-(1 / 2 : ℝ)) := by
  rw [normalizedLaplacian_def, Matrix.sub_apply, Matrix.one_apply, normalizedAdjacency_apply]

/-- Symmetry of `A` implies symmetry of `normalizedAdjacency A`. -/
theorem isSymm_normalizedAdjacency {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (normalizedAdjacency A).IsSymm := by
  ext i j
  rw [transpose_apply, normalizedAdjacency_apply, normalizedAdjacency_apply, hA.apply i j]; ring

/-- Symmetry of `A` implies Hermiticity of `normalizedLaplacian A`. -/
theorem isHermitian_normalizedLaplacian {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (normalizedLaplacian A).IsHermitian :=
  isHermitian_one.sub (isHermitian_iff_isSymm.mpr (isSymm_normalizedAdjacency hA))

private lemma mul_rpow_neg_half_sq {d : ℝ} (hd : 0 < d) :
    d * (d ^ (-(1 / 2 : ℝ))) ^ 2 = 1 := by
  rw [← Real.rpow_natCast (d ^ _), ← Real.rpow_mul hd.le]
  nth_rw 1 [← Real.rpow_one d]
  rw [← Real.rpow_add hd]; norm_num

/-- When every vertex has strictly positive weighted degree, the normalized Laplacian factors as
$D^{-1/2} (D - A) D^{-1/2}$. -/
theorem normalizedLaplacian_eq_conj_graphLaplacian {A : Matrix V V ℝ}
    (hd : ∀ i : V, 0 < (A *ᵥ fun _ ↦ 1) i) :
    normalizedLaplacian A = invSqrtDegreeMatrix A * graphLaplacian A * invSqrtDegreeMatrix A := by
  have hd' : ∀ i : V, 0 < A.outWeight i := by simpa [mulVec_one_eq_outWeight] using hd
  have hD : invSqrtDegreeMatrix A * degreeMatrix A * invSqrtDegreeMatrix A = 1 := by
    rw [invSqrtDegreeMatrix_def, degreeMatrix_def, mulVec_one_eq_outWeight,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    ext i j; simp only [diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; calc _ = A.outWeight i * (A.outWeight i ^ (-(1 / 2 : ℝ))) ^ 2 := by ring
        _ = 1 := mul_rpow_neg_half_sq (hd' i)
    · rfl
  rw [graphLaplacian_def, mul_sub, sub_mul, hD, normalizedLaplacian_def, normalizedAdjacency_def]

/-- For every symmetric nonnegative weight matrix `A` (allowing isolated vertices), the symmetric
normalized Laplacian `1 - D^{-1/2} A D^{-1/2}` is positive semidefinite. -/
theorem posSemidef_normalizedLaplacian {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hA_nonneg : ∀ i j, 0 ≤ A i j) : (normalizedLaplacian A).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_normalizedLaplacian hA) fun x ↦ ?_
  let y : V → ℝ := invSqrtDegreeMatrix A *ᵥ x
  have hy_nonneg : 0 ≤ star y ⬝ᵥ graphLaplacian A *ᵥ y :=
    (posSemidef_graphLaplacian hA hA_nonneg).dotProduct_mulVec_nonneg y
  rw [star_trivial] at hy_nonneg ⊢
  have hy_apply : ∀ i : V, y i = (A.outWeight i) ^ (-(1 / 2 : ℝ)) * x i := fun i ↦ by
    simp [y, invSqrtDegreeMatrix_def, mulVec_one_eq_outWeight, mulVec_diagonal]
  have hAy : x ⬝ᵥ normalizedAdjacency A *ᵥ x = y ⬝ᵥ A *ᵥ y := by
    have hinv_symm : (invSqrtDegreeMatrix A)ᵀ = invSqrtDegreeMatrix A := by
      rw [invSqrtDegreeMatrix_def, diagonal_transpose]
    rw [normalizedAdjacency_def, mul_assoc, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, hinv_symm, ← mulVec_mulVec]
  have hDy_le : y ⬝ᵥ degreeMatrix A *ᵥ y ≤ x ⬝ᵥ x := by
    simp only [dotProduct, degreeMatrix_def, mulVec_one_eq_outWeight, mulVec_diagonal, hy_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases (Matrix.outWeight_nonneg hA_nonneg i).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, mul_zero]; exact mul_self_nonneg (x i)
    · calc A.outWeight i ^ (-(1 / 2 : ℝ)) * x i *
            (A.outWeight i * (A.outWeight i ^ (-(1 / 2 : ℝ)) * x i))
          = (A.outWeight i * (A.outWeight i ^ (-(1 / 2 : ℝ))) ^ 2) * (x i * x i) := by ring
        _ ≤ x i * x i := by rw [mul_rpow_neg_half_sq hpos, one_mul]
  have hexpL : y ⬝ᵥ graphLaplacian A *ᵥ y = y ⬝ᵥ degreeMatrix A *ᵥ y - y ⬝ᵥ A *ᵥ y := by
    rw [graphLaplacian_def, sub_mulVec, dotProduct_sub]
  have hexpN : x ⬝ᵥ normalizedLaplacian A *ᵥ x = x ⬝ᵥ x - x ⬝ᵥ normalizedAdjacency A *ᵥ x := by
    rw [normalizedLaplacian_def, sub_mulVec, one_mulVec, dotProduct_sub]
  linarith

/-- Dirichlet quadratic identity: for any symmetric adjacency matrix `A`,
$x^\top L x = \frac{1}{2} S(x)$. -/
theorem laplacianQuadForm_graphLaplacian_eq_half_graphSmoothness {A : Matrix V V ℝ}
    (hA : A.IsSymm) (x : V → ℝ) :
    laplacianQuadForm (graphLaplacian A) x = (1 / 2 : ℝ) * graphSmoothness A x := by
  rw [laplacianQuadForm_apply, graphLaplacian_eq_outLaplacian,
    Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hA.isWeightBalanced, graphSmoothness_apply]
  ring

/-- Equivalent doubled form: for symmetric `A`, the ordered-pair sum $S(x)$ equals
$2 x^\top L x$. -/
theorem graphSmoothness_eq_two_mul_laplacianQuadForm {A : Matrix V V ℝ}
    (hA : A.IsSymm) (x : V → ℝ) :
    graphSmoothness A x = 2 * laplacianQuadForm (graphLaplacian A) x := by
  linarith [laplacianQuadForm_graphLaplacian_eq_half_graphSmoothness hA x]

end GraphLaplacian

/-- Summing $A_{i,j} (x_i - x_j)^2$ over unordered pairs $i < j$ on a linearly ordered vertex type
recovers $x^\top L x$ without the factor of $2$. -/
theorem sum_lt_mul_sub_sq_eq_laplacianQuadForm {W : Type*} [Fintype W] [LinearOrder W]
    {A : Matrix W W ℝ} (hA : A.IsSymm) (x : W → ℝ) :
    (∑ i : W, ∑ j ∈ Finset.univ.filter (i < ·), A i j * (x i - x j) ^ 2) =
      laplacianQuadForm (graphLaplacian A) x := by
  set U := ∑ i : W, ∑ j ∈ Finset.univ.filter (i < ·), A i j * (x i - x j) ^ 2
  have hlower : (∑ i : W, ∑ j ∈ Finset.univ.filter (· < i), A i j * (x i - x j) ^ 2) = U := by
    simp only [U, Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij; · rw [hA.apply i j]; ring
    · rfl
  have hrow : ∀ i : W, ∑ j : W, A i j * (x i - x j) ^ 2 =
      (∑ j ∈ Finset.univ.filter (· < i), A i j * (x i - x j) ^ 2) +
        (∑ j ∈ Finset.univ.filter (i < ·), A i j * (x i - x j) ^ 2) := fun i ↦ by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp [hlt, lt_asymm hlt]
    · simp
    · simp [hgt, lt_asymm hgt]
  have hsplit : graphSmoothness A x = 2 * U := by
    simp_rw [graphSmoothness_apply, hrow, Finset.sum_add_distrib, hlower]; ring
  linarith [graphSmoothness_eq_two_mul_laplacianQuadForm hA x, hsplit]

/-- Explicit unweighted loopless two-vertex graph showing that the ordered-pair sum
$S(x) = \sum_{i,j} A_{i,j} (x_i - x_j)^2$ differs from $x^\top L x$ by a factor of $2$. -/
theorem graphSmoothness_ne_laplacianQuadForm_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      A.IsSymm ∧ A.IsNonnegWeightMatrix ∧ (∀ i, A i i = 0) ∧
        graphSmoothness A x = 2 ∧ laplacianQuadForm (graphLaplacian A) x = 1 ∧
        graphSmoothness A x ≠ laplacianQuadForm (graphLaplacian A) x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  let x : Fin 2 → ℝ := ![1, 0]
  have hsymm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hnonneg : A.IsNonnegWeightMatrix := by intro i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hloop : ∀ i : Fin 2, A i i = 0 := by intro i; fin_cases i <;> rfl
  have hS : graphSmoothness A x = 2 := by simp [Fin.sum_univ_two, A, x]; norm_num
  have hQ : laplacianQuadForm (graphLaplacian A) x = 1 := by
    rw [laplacianQuadForm_graphLaplacian_eq_half_graphSmoothness hsymm, hS]; norm_num
  exact ⟨A, x, hsymm, hnonneg, hloop, hS, hQ, by linarith⟩

/-! ### Graph Fourier Transform, Graph Filters, and Graph Convolution -/

section SpectralGraphFiltering
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Orthogonal eigenvector matrix $U \in \mathbb{R}^{V \times \mathrm{Fin}\,|V|}$ of a real
Hermitian matrix `L`, ordered so that column `k` corresponds to the ascending eigenvalue
`hL.eigenvaluesInc k`. -/
noncomputable def eigenvectorOrthogonal {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    Matrix V (Fin (Fintype.card V)) ℝ :=
  (hL.eigenvectorUnitary : Matrix V V ℝ).submatrix id
    (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))))

theorem eigenvectorOrthogonal_def {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    eigenvectorOrthogonal hL =
      (hL.eigenvectorUnitary : Matrix V V ℝ).submatrix id
        (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))) := by rfl

private lemma eigenvalues_revPerm_equiv {L : Matrix V V ℝ} (hL : L.IsHermitian)
    (k : Fin (Fintype.card V)) :
    hL.eigenvalues ((Fin.revPerm.trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))) k) =
      hL.eigenvaluesInc k := by
  change hL.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) k.rev)) = hL.eigenvalues₀ k.rev
  rw [Equiv.symm_apply_apply]

/-- Columns of `eigenvectorOrthogonal hL` are orthonormal: $U^\top U = I$. -/
@[simp] theorem eigenvectorOrthogonal_transpose_mul_self {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    (eigenvectorOrthogonal hL)ᵀ * eigenvectorOrthogonal hL = 1 := by
  let e := Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
  have hstar : (hL.eigenvectorUnitary : Matrix V V ℝ)ᵀ *
      (hL.eigenvectorUnitary : Matrix V V ℝ) = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self hL.eigenvectorUnitary
  ext k l
  rw [eigenvectorOrthogonal_def, transpose_submatrix, Matrix.mul_apply]
  simpa [e, Matrix.mul_apply, Matrix.one_apply, e.apply_eq_iff_eq] using
    congrFun₂ hstar (e k) (e l)

/-- Rows of `eigenvectorOrthogonal hL` are orthonormal: $U U^\top = I$. -/
@[simp] theorem eigenvectorOrthogonal_mul_transpose {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    eigenvectorOrthogonal hL * (eigenvectorOrthogonal hL)ᵀ = 1 := by
  let e := Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
  have hstar : (hL.eigenvectorUnitary : Matrix V V ℝ) *
      (hL.eigenvectorUnitary : Matrix V V ℝ)ᵀ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self hL.eigenvectorUnitary
  ext i j
  rw [eigenvectorOrthogonal_def, transpose_submatrix, Matrix.mul_apply]
  have hsum := Equiv.sum_comp e fun v ↦
    (hL.eigenvectorUnitary : Matrix V V ℝ) i v * (hL.eigenvectorUnitary : Matrix V V ℝ) j v
  simpa [e, Matrix.mul_apply] using hsum.trans (congrFun₂ hstar i j)

/-- Each column `k` of `eigenvectorOrthogonal hL` is an eigenvector of `L` with eigenvalue
`hL.eigenvaluesInc k`. -/
theorem mulVec_col_eigenvectorOrthogonal {L : Matrix V V ℝ} (hL : L.IsHermitian)
    (k : Fin (Fintype.card V)) :
    L *ᵥ (fun i ↦ eigenvectorOrthogonal hL i k) =
      hL.eigenvaluesInc k • (fun i ↦ eigenvectorOrthogonal hL i k) := by
  let e := Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
  have hcol : (fun i ↦ eigenvectorOrthogonal hL i k) = ⇑(hL.eigenvectorBasis (e k)) := by
    ext i; simp [eigenvectorOrthogonal_def, e]
  rw [hcol, ← eigenvalues_revPerm_equiv hL k]
  exact hL.mulVec_eigenvectorBasis (e k)

/-- Graph Fourier transform $\hat{x} = U^\top x$ of a graph signal `x : V → ℝ` with respect to the
ordered eigenbasis of `L`. -/
noncomputable def graphFourierTransform {L : Matrix V V ℝ} (hL : L.IsHermitian) (x : V → ℝ) :
    Fin (Fintype.card V) → ℝ := (eigenvectorOrthogonal hL)ᵀ *ᵥ x

theorem graphFourierTransform_def {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    graphFourierTransform hL = fun x ↦ (eigenvectorOrthogonal hL)ᵀ *ᵥ x := by rfl

theorem graphFourierTransform_eq_mulVec {L : Matrix V V ℝ} (hL : L.IsHermitian) (x : V → ℝ) :
    graphFourierTransform hL x = (eigenvectorOrthogonal hL)ᵀ *ᵥ x := by rfl

/-- Inverse graph Fourier transform $U \hat{x}$ mapping spectral coefficients back to the vertex
domain. -/
noncomputable def invGraphFourierTransform {L : Matrix V V ℝ} (hL : L.IsHermitian)
    (xHat : Fin (Fintype.card V) → ℝ) : V → ℝ := eigenvectorOrthogonal hL *ᵥ xHat

theorem invGraphFourierTransform_def {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    invGraphFourierTransform hL = fun xHat ↦ eigenvectorOrthogonal hL *ᵥ xHat := by rfl

theorem invGraphFourierTransform_eq_mulVec {L : Matrix V V ℝ} (hL : L.IsHermitian)
    (xHat : Fin (Fintype.card V) → ℝ) :
    invGraphFourierTransform hL xHat = eigenvectorOrthogonal hL *ᵥ xHat := by rfl

/-- Applying the GFT followed by the inverse GFT recovers the original graph signal. -/
@[simp, grind =] theorem invGraphFourierTransform_graphFourierTransform {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (x : V → ℝ) :
    invGraphFourierTransform hL (graphFourierTransform hL x) = x := by
  rw [invGraphFourierTransform_eq_mulVec, graphFourierTransform_eq_mulVec, mulVec_mulVec,
    eigenvectorOrthogonal_mul_transpose, one_mulVec]

/-- Applying the inverse GFT followed by the GFT recovers the spectral vector. -/
@[simp, grind =] theorem graphFourierTransform_invGraphFourierTransform {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (xHat : Fin (Fintype.card V) → ℝ) :
    graphFourierTransform hL (invGraphFourierTransform hL xHat) = xHat := by
  rw [graphFourierTransform_eq_mulVec, invGraphFourierTransform_eq_mulVec, mulVec_mulVec,
    eigenvectorOrthogonal_transpose_mul_self, one_mulVec]

/-- Orthogonality / Parseval identity: the GFT preserves Euclidean dot products. -/
theorem dotProduct_graphFourierTransform {L : Matrix V V ℝ} (hL : L.IsHermitian)
    (x y : V → ℝ) : graphFourierTransform hL x ⬝ᵥ graphFourierTransform hL y = x ⬝ᵥ y := by
  rw [graphFourierTransform_eq_mulVec, graphFourierTransform_eq_mulVec, dotProduct_mulVec,
    vecMul_transpose, mulVec_mulVec, eigenvectorOrthogonal_mul_transpose, one_mulVec]

/-- Parseval $\ell_2$-norm preservation under the graph Fourier transform. -/
theorem norm_toLp_graphFourierTransform {L : Matrix V V ℝ} (hL : L.IsHermitian) (x : V → ℝ) :
    ‖WithLp.toLp 2 (graphFourierTransform hL x)‖ = ‖WithLp.toLp 2 x‖ := by
  have hsq : ‖WithLp.toLp 2 (graphFourierTransform hL x)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    simpa [dotProduct, pow_two] using dotProduct_graphFourierTransform hL x x
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Spectral graph filter $H(L) = U\,\mathrm{diag}(h(\lambda_1), \dots, h(\lambda_{|V|}))\,U^\top$
associated with a Hermitian Laplacian `L` and frequency response `h : ℝ → ℝ`. -/
noncomputable def graphFilter {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) :
    Matrix V V ℝ :=
  eigenvectorOrthogonal hL * Matrix.diagonal (h ∘ hL.eigenvaluesInc) * (eigenvectorOrthogonal hL)ᵀ

theorem graphFilter_def {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) :
    graphFilter hL h =
      eigenvectorOrthogonal hL * Matrix.diagonal (h ∘ hL.eigenvaluesInc) *
        (eigenvectorOrthogonal hL)ᵀ := by rfl

/-- `graphFilter hL h` coincides identically with `Matrix.IsHermitian.cfc hL h`, demonstrating
independence from any choice of eigenbasis on repeated eigenspaces. -/
theorem graphFilter_eq_isHermitian_cfc {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) :
    graphFilter hL h = hL.cfc h := by
  let e := Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
  have he : ∀ k, hL.eigenvalues (e k) = hL.eigenvaluesInc k := eigenvalues_revPerm_equiv hL
  ext i j
  rw [graphFilter_def, eigenvectorOrthogonal_def, transpose_submatrix, Matrix.mul_apply]
  have hsum := Equiv.sum_comp e fun v ↦
    (hL.eigenvectorUnitary : Matrix V V ℝ) i v * h (hL.eigenvalues v) *
      (hL.eigenvectorUnitary : Matrix V V ℝ) j v
  simp_rw [he] at hsum
  simpa [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, e,
    diagonal_apply, Matrix.mul_apply] using hsum

/-- Canonical functional-calculus bridge: `graphFilter hL h = cfc h L`. -/
theorem graphFilter_eq_cfc {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) :
    graphFilter hL h = cfc h L := by
  rw [graphFilter_eq_isHermitian_cfc, ← hL.cfc_eq]

/-- `graphFilter hL h` depends only on the values of `h` at the ascending eigenvalues of `L`. -/
theorem graphFilter_congr {L : Matrix V V ℝ} (hL : L.IsHermitian) {h₁ h₂ : ℝ → ℝ}
    (hh : ∀ k : Fin (Fintype.card V), h₁ (hL.eigenvaluesInc k) = h₂ (hL.eigenvaluesInc k)) :
    graphFilter hL h₁ = graphFilter hL h₂ := by
  rw [graphFilter_def, graphFilter_def]; congr 2; ext k l
  by_cases hkl : k = l
  · subst hkl; simp [hh k]
  · simp [hkl]

/-- Ordered spectral decomposition $L = U \Lambda U^\top$ with nondecreasing diagonal entries
$\lambda_1 \le \cdots \le \lambda_{|V|}$. -/
theorem spectral_decomp_eigenvaluesInc {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    L = eigenvectorOrthogonal hL * Matrix.diagonal hL.eigenvaluesInc *
      (eigenvectorOrthogonal hL)ᵀ := by
  have hid : graphFilter hL (fun x : ℝ ↦ x) = L := by
    rw [graphFilter_eq_cfc, cfc_id' ℝ L hL.isSelfAdjoint]
  exact hid.symm

/-- Every real-valued frequency response produces a symmetric (Hermitian) graph filter. -/
theorem isHermitian_graphFilter {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) :
    (graphFilter hL h).IsHermitian := by
  rw [isHermitian_iff_isSymm, IsSymm, graphFilter_def, transpose_mul, transpose_mul,
    transpose_transpose, diagonal_transpose, ← Matrix.mul_assoc]

@[simp] theorem graphFilter_zero {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    graphFilter hL (fun _ ↦ 0) = 0 := by
  rw [graphFilter_def, show (fun _ : ℝ ↦ (0 : ℝ)) ∘ hL.eigenvaluesInc = fun _ ↦ 0 from rfl,
    diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]

@[simp] theorem graphFilter_one {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    graphFilter hL (fun _ ↦ 1) = 1 := by
  rw [graphFilter_def, show (fun _ : ℝ ↦ (1 : ℝ)) ∘ hL.eigenvaluesInc = fun _ ↦ 1 from rfl,
    diagonal_one, Matrix.mul_one, eigenvectorOrthogonal_mul_transpose]

/-- Constant frequency response scales the identity matrix. -/
theorem graphFilter_const {L : Matrix V V ℝ} (hL : L.IsHermitian) (c : ℝ) :
    graphFilter hL (fun _ ↦ c) = c • 1 := by
  rw [graphFilter_eq_cfc, cfc_const c L (ha := hL.isSelfAdjoint), Algebra.algebraMap_eq_smul_one]

/-- Identity frequency response recovers `L`. -/
@[simp] theorem graphFilter_id {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    graphFilter hL id = L := (spectral_decomp_eigenvaluesInc hL).symm

@[simp] theorem graphFilter_id' {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    graphFilter hL (fun lam ↦ lam) = L := graphFilter_id hL

/-- Additivity of `graphFilter` in the frequency response. -/
theorem graphFilter_add {L : Matrix V V ℝ} (hL : L.IsHermitian) (h₁ h₂ : ℝ → ℝ) :
    graphFilter hL (fun lam ↦ h₁ lam + h₂ lam) = graphFilter hL h₁ + graphFilter hL h₂ := by
  rw [graphFilter_def, graphFilter_def, graphFilter_def,
    show (fun lam ↦ h₁ lam + h₂ lam) ∘ hL.eigenvaluesInc =
      fun k ↦ (h₁ ∘ hL.eigenvaluesInc) k + (h₂ ∘ hL.eigenvaluesInc) k from rfl,
    ← diagonal_add, Matrix.mul_add, Matrix.add_mul]

/-- Scalar-multiple homogeneity of `graphFilter` in the frequency response. -/
theorem graphFilter_smul {L : Matrix V V ℝ} (hL : L.IsHermitian) (c : ℝ) (h : ℝ → ℝ) :
    graphFilter hL (fun lam ↦ c * h lam) = c • graphFilter hL h := by
  rw [graphFilter_def, graphFilter_def,
    show (fun lam ↦ c * h lam) ∘ hL.eigenvaluesInc = c • (h ∘ hL.eigenvaluesInc) from rfl,
    diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- Multiplicativity of `graphFilter` in the frequency response: spectral multiplication
corresponds to matrix multiplication. -/
theorem graphFilter_mul {L : Matrix V V ℝ} (hL : L.IsHermitian) (h₁ h₂ : ℝ → ℝ) :
    graphFilter hL (fun lam ↦ h₁ lam * h₂ lam) = graphFilter hL h₁ * graphFilter hL h₂ := by
  rw [graphFilter_def, graphFilter_def, graphFilter_def,
    show (fun lam ↦ h₁ lam * h₂ lam) ∘ hL.eigenvaluesInc =
      fun k ↦ (h₁ ∘ hL.eigenvaluesInc) k * (h₂ ∘ hL.eigenvaluesInc) k from rfl,
    ← diagonal_mul_diagonal]
  symm
  calc
    (eigenvectorOrthogonal hL * diagonal (h₁ ∘ hL.eigenvaluesInc) * (eigenvectorOrthogonal hL)ᵀ) *
        (eigenvectorOrthogonal hL * diagonal (h₂ ∘ hL.eigenvaluesInc) *
          (eigenvectorOrthogonal hL)ᵀ)
      = eigenvectorOrthogonal hL * diagonal (h₁ ∘ hL.eigenvaluesInc) *
          ((eigenvectorOrthogonal hL)ᵀ * eigenvectorOrthogonal hL) *
          diagonal (h₂ ∘ hL.eigenvaluesInc) * (eigenvectorOrthogonal hL)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = eigenvectorOrthogonal hL *
          (diagonal (h₁ ∘ hL.eigenvaluesInc) * diagonal (h₂ ∘ hL.eigenvaluesInc)) *
          (eigenvectorOrthogonal hL)ᵀ := by
        rw [eigenvectorOrthogonal_transpose_mul_self, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

/-- Power compatibility of `graphFilter`: $(h(L))^n$ has frequency response
$\lambda \mapsto h(\lambda)^n$. -/
theorem graphFilter_pow {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) (n : ℕ) :
    graphFilter hL (fun lam ↦ h lam ^ n) = graphFilter hL h ^ n := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih => simp_rw [pow_succ, graphFilter_mul, ih]

/-- Polynomial graph filters: evaluating a polynomial `p : ℝ[X]` on `L` coincides with
`graphFilter hL p.eval`. -/
theorem graphFilter_aeval {L : Matrix V V ℝ} (hL : L.IsHermitian) (p : ℝ[X]) :
    graphFilter hL (fun lam ↦ p.eval lam) = aeval L p := by
  rw [graphFilter_eq_cfc]; exact cfc_polynomial p L hL.isSelfAdjoint

/-- For any Hermitian similarity matrix `P` and associated Laplacian `L = 1 - P`, a polynomial
`p(P)` is a graph filter on `L` with frequency response $\lambda \mapsto p(1 - \lambda)$. -/
theorem aeval_eq_graphFilter_one_sub {P : Matrix V V ℝ} (hP : P.IsHermitian) (p : ℝ[X]) :
    aeval P p = graphFilter (isHermitian_one.sub hP) (fun lam ↦ p.eval (1 - lam)) := by
  have hL : (1 - P).IsHermitian := isHermitian_one.sub hP
  have hP_eq : P = graphFilter hL (fun lam ↦ 1 - lam) := by
    have h1 := graphFilter_add hL (fun _ ↦ 1) (fun lam ↦ -lam)
    have hneg : graphFilter hL (fun lam ↦ -lam) = -(1 - P) := by
      simpa using graphFilter_smul hL (-1) id
    simp only [sub_eq_add_neg] at h1 ⊢
    rw [h1, graphFilter_one, hneg]; abel
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp_rw [map_add, eval_add, graphFilter_add, hp, hq]
  | monomial n c =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    simp_rw [eval_monomial, graphFilter_smul, graphFilter_pow, ← hP_eq]

/-- Shifted-Laplacian polynomial filter identity over any finite degree set `s`: on $L = I - P$,
$\sum_{n \in s} a_n P^n$ has frequency response
$\lambda \mapsto \sum_{n \in s} a_n (1 - \lambda)^n$. -/
theorem sum_smul_pow_eq_graphFilter_one_sub {P : Matrix V V ℝ} (hP : P.IsHermitian)
    (a : ℕ → ℝ) (s : Finset ℕ) :
    (∑ n ∈ s, a n • P ^ n) =
      graphFilter (isHermitian_one.sub hP) (fun lam ↦ ∑ n ∈ s, a n * (1 - lam) ^ n) := by
  let p : ℝ[X] := ∑ n ∈ s, monomial n (a n)
  have hp_aeval : aeval P p = ∑ n ∈ s, a n • P ^ n := by
    simp [p, map_sum, aeval_monomial, Algebra.algebraMap_eq_smul_one]
  have hp_eval : (fun lam : ℝ ↦ p.eval (1 - lam)) =
      fun lam ↦ ∑ n ∈ s, a n * (1 - lam) ^ n := by
    ext lam; change (evalRingHom (1 - lam)) p = _; simp [p, map_sum]
  rw [← hp_aeval, aeval_eq_graphFilter_one_sub hP p, hp_eval]

/-- Shifted-Laplacian polynomial graph filter identity on `1, ..., N`: on $L = I - P$,
$\sum_{n=1}^N a_n P^n$ has frequency response
$\lambda \mapsto \sum_{n=1}^N a_n (1 - \lambda)^n$. -/
theorem sum_Icc_smul_pow_eq_graphFilter_one_sub {P : Matrix V V ℝ} (hP : P.IsHermitian)
    (a : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, a n • P ^ n) =
      graphFilter (isHermitian_one.sub hP)
        (fun lam ↦ ∑ n ∈ Finset.Icc 1 N, a n * (1 - lam) ^ n) :=
  sum_smul_pow_eq_graphFilter_one_sub hP a (Finset.Icc 1 N)

/-- Shifted-Laplacian polynomial graph filter identity on `0, ..., N`: on $L = I - P$,
$\sum_{n=0}^N a_n P^n$ has frequency response
$\lambda \mapsto \sum_{n=0}^N a_n (1 - \lambda)^n$. -/
theorem sum_range_smul_pow_eq_graphFilter_one_sub {P : Matrix V V ℝ} (hP : P.IsHermitian)
    (a : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), a n • P ^ n) =
      graphFilter (isHermitian_one.sub hP)
        (fun lam ↦ ∑ n ∈ Finset.range (N + 1), a n * (1 - lam) ^ n) :=
  sum_smul_pow_eq_graphFilter_one_sub hP a (Finset.range (N + 1))

/-- Graph convolution $H(L) x$ of a graph signal `x : V → ℝ` by the graph filter with frequency
response `h : ℝ → ℝ`. -/
noncomputable def graphConvolution {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ)
    (x : V → ℝ) : V → ℝ := graphFilter hL h *ᵥ x

theorem graphConvolution_def {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) :
    graphConvolution hL h = fun x ↦ graphFilter hL h *ᵥ x := by rfl

theorem graphConvolution_eq_mulVec {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ)
    (x : V → ℝ) : graphConvolution hL h x = graphFilter hL h *ᵥ x := by rfl

/-- Three-stage spectral factorization of graph convolution: GFT, pointwise multiplication by the
frequency response $h(\lambda_k)$, and inverse GFT. -/
theorem graphConvolution_eq_invGFT_mul_GFT {L : Matrix V V ℝ} (hL : L.IsHermitian)
    (h : ℝ → ℝ) (x : V → ℝ) :
    graphConvolution hL h x =
      invGraphFourierTransform hL
        (fun k ↦ h (hL.eigenvaluesInc k) * graphFourierTransform hL x k) := by
  rw [graphConvolution_eq_mulVec, graphFilter_def, ← mulVec_mulVec, ← mulVec_mulVec,
    invGraphFourierTransform_eq_mulVec, graphFourierTransform_eq_mulVec]
  congr 1; ext k; simp [mulVec_diagonal]

/-- In the GFT domain, `graphConvolution` multiplies the $k$-th spectral coefficient by
$h(\lambda_k)$. -/
@[simp, grind =] theorem graphFourierTransform_graphConvolution {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (h : ℝ → ℝ) (x : V → ℝ) (k : Fin (Fintype.card V)) :
    graphFourierTransform hL (graphConvolution hL h x) k =
      h (hL.eigenvaluesInc k) * graphFourierTransform hL x k := by
  rw [graphConvolution_eq_invGFT_mul_GFT, graphFourierTransform_invGraphFourierTransform]

/-- Spectral representation of the quadratic form $x^\top L x$ in terms of ascending eigenvalues
and GFT coefficients. -/
theorem laplacianQuadForm_eq_sum_eigenvaluesInc_mul_sq {L : Matrix V V ℝ} (hL : L.IsHermitian)
    (x : V → ℝ) :
    laplacianQuadForm L x =
      ∑ k : Fin (Fintype.card V), hL.eigenvaluesInc k * (graphFourierTransform hL x k) ^ 2 := by
  have hLx : L *ᵥ x = graphConvolution hL id x := by
    rw [graphConvolution_eq_mulVec, graphFilter_id]
  rw [laplacianQuadForm_apply, hLx, ← dotProduct_graphFourierTransform hL]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [graphFourierTransform_graphConvolution, id_eq]; ring

/-- Spectral representation of the quadratic form after graph convolution. -/
theorem laplacianQuadForm_graphConvolution {L : Matrix V V ℝ} (hL : L.IsHermitian)
    (h : ℝ → ℝ) (x : V → ℝ) :
    laplacianQuadForm L (graphConvolution hL h x) =
      ∑ k : Fin (Fintype.card V),
        hL.eigenvaluesInc k * (h (hL.eigenvaluesInc k)) ^ 2 *
          (graphFourierTransform hL x k) ^ 2 := by
  rw [laplacianQuadForm_eq_sum_eigenvaluesInc_mul_sq hL]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [graphFourierTransform_graphConvolution]; ring

/-- Smoothness contraction: for any positive semidefinite Laplacian `L` and any frequency response
bounded in magnitude by `1` on the spectrum, graph convolution reduces or preserves the quadratic
smoothness energy. -/
theorem laplacianQuadForm_graphConvolution_le {L : Matrix V V ℝ} (hL : L.PosSemidef)
    {h : ℝ → ℝ} (hh : ∀ k : Fin (Fintype.card V), |h (hL.isHermitian.eigenvaluesInc k)| ≤ 1)
    (x : V → ℝ) :
    laplacianQuadForm L (graphConvolution hL.isHermitian h x) ≤ laplacianQuadForm L x := by
  rw [laplacianQuadForm_graphConvolution hL.isHermitian,
    laplacianQuadForm_eq_sum_eigenvaluesInc_mul_sq hL.isHermitian]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hlam : 0 ≤ hL.isHermitian.eigenvaluesInc k := hL.eigenvaluesInc_nonneg k
  have hsq : (h (hL.isHermitian.eigenvaluesInc k)) ^ 2 ≤ 1 := by
    obtain ⟨h1, h2⟩ := abs_le.mp (hh k); nlinarith
  have h1 : hL.isHermitian.eigenvaluesInc k * (h (hL.isHermitian.eigenvaluesInc k)) ^ 2 ≤
      hL.isHermitian.eigenvaluesInc k * 1 := mul_le_mul_of_nonneg_left hsq hlam
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_right h1 (sq_nonneg (graphFourierTransform hL.isHermitian x k))

/-- Graph smoothness contraction on a symmetric nonnegative graph: any spectrally contractive
response ($|h(\lambda_k)| \le 1$) reduces or preserves $S(x)$. -/
theorem graphSmoothness_graphConvolution_le {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hA_nonneg : ∀ i j, 0 ≤ A i j) {h : ℝ → ℝ}
    (hh : ∀ k : Fin (Fintype.card V),
      |h ((isHermitian_graphLaplacian hA).eigenvaluesInc k)| ≤ 1)
    (x : V → ℝ) :
    graphSmoothness A (graphConvolution (isHermitian_graphLaplacian hA) h x) ≤
      graphSmoothness A x := by
  have hpsd := posSemidef_graphLaplacian hA hA_nonneg
  have hle := laplacianQuadForm_graphConvolution_le hpsd hh x
  linarith [graphSmoothness_eq_two_mul_laplacianQuadForm hA
      (graphConvolution (isHermitian_graphLaplacian hA) h x),
    graphSmoothness_eq_two_mul_laplacianQuadForm hA x]

end SpectralGraphFiltering

/-! ### $k$-Low-Pass Graph Filters -/

section LowPassFilters
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Passband minimum $\min_{1 \le i \le k} |h(\lambda_i)|$ over the lowest `k` ascending
eigenvalues ($1 \le k \le |V|$). -/
noncomputable def lowPassMin {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkV : k ≤ Fintype.card V) : ℝ :=
  (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ (i : ℕ) < k).inf'
    (by exact ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩⟩)
    (fun i ↦ |h (hL.eigenvaluesInc i)|)

theorem lowPassMin_def {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkV : k ≤ Fintype.card V) :
    lowPassMin hL h k hk1 hkV =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ (i : ℕ) < k).inf'
        (by exact ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩⟩)
        (fun i ↦ |h (hL.eigenvaluesInc i)|) := by rfl

theorem le_lowPassMin_iff {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkV : k ≤ Fintype.card V) {c : ℝ} :
    c ≤ lowPassMin hL h k hk1 hkV ↔
      ∀ i : Fin (Fintype.card V), (i : ℕ) < k → c ≤ |h (hL.eigenvaluesInc i)| := by
  rw [lowPassMin_def, Finset.le_inf'_iff]; simp

/-- The passband minimum magnitude is always nonnegative. -/
theorem lowPassMin_nonneg {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkV : k ≤ Fintype.card V) :
    0 ≤ lowPassMin hL h k hk1 hkV :=
  (le_lowPassMin_iff hL h hk1 hkV).mpr fun _ _ ↦ abs_nonneg _

theorem lowPassMin_pos_iff {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkV : k ≤ Fintype.card V) :
    0 < lowPassMin hL h k hk1 hkV ↔
      ∀ i : Fin (Fintype.card V), (i : ℕ) < k → h (hL.eigenvaluesInc i) ≠ 0 := by
  rw [lowPassMin_def, Finset.lt_inf'_iff]; simp [abs_pos]

/-- Stopband maximum $\max_{k + 1 \le j \le |V|} |h(\lambda_j)|$ over the remaining $|V| - k$
ascending eigenvalues ($k < |V|$). -/
noncomputable def highPassMax {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) (k : ℕ)
    (hklt : k < Fintype.card V) : ℝ :=
  (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ k ≤ (j : ℕ)).sup'
    (by exact ⟨⟨k, hklt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩)
    (fun j ↦ |h (hL.eigenvaluesInc j)|)

theorem highPassMax_def {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) (k : ℕ)
    (hklt : k < Fintype.card V) :
    highPassMax hL h k hklt =
      (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ k ≤ (j : ℕ)).sup'
        (by exact ⟨⟨k, hklt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩)
        (fun j ↦ |h (hL.eigenvaluesInc j)|) := by rfl

theorem highPassMax_le_iff {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) {k : ℕ}
    (hklt : k < Fintype.card V) {c : ℝ} :
    highPassMax hL h k hklt ≤ c ↔
      ∀ j : Fin (Fintype.card V), k ≤ (j : ℕ) → |h (hL.eigenvaluesInc j)| ≤ c := by
  rw [highPassMax_def, Finset.sup'_le_iff]; simp

/-- The stopband maximum magnitude is always nonnegative. -/
theorem highPassMax_nonneg {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) {k : ℕ}
    (hklt : k < Fintype.card V) : 0 ≤ highPassMax hL h k hklt :=
  le_trans (abs_nonneg _) <|
    Finset.le_sup' (f := fun j : Fin (Fintype.card V) ↦ |h (hL.eigenvaluesInc j)|)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨k, hklt⟩, le_rfl⟩)

/-- Stopband-to-passband attenuation ratio
$\eta_k = \frac{\max_{j > k} |h(\lambda_j)|}{\min_{i \le k} |h(\lambda_i)|}$ for
$1 \le k < |V|$. -/
noncomputable def lpfRatio {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hklt : k < Fintype.card V) : ℝ :=
  highPassMax hL h k hklt / lowPassMin hL h k hk1 hklt.le

theorem lpfRatio_def {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hklt : k < Fintype.card V) :
    lpfRatio hL h k hk1 hklt = highPassMax hL h k hklt / lowPassMin hL h k hk1 hklt.le := by rfl

/-- The low-pass attenuation ratio $\eta_k$ is always nonnegative. -/
theorem lpfRatio_nonneg {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hklt : k < Fintype.card V) : 0 ≤ lpfRatio hL h k hk1 hklt := by
  rw [lpfRatio_def]
  exact div_nonneg (highPassMax_nonneg hL h hklt) (lowPassMin_nonneg hL h hk1 hklt.le)

/-- Predicate expressing that `graphFilter hL h` is $k$-low-pass ($1 \le k < |V|$): the passband
minimum is strictly positive (excluding division by zero) and $\eta_k \in [0, 1]$. -/
def IsKLowPass {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hklt : k < Fintype.card V) : Prop :=
  0 < lowPassMin hL h k hk1 hklt.le ∧ lpfRatio hL h k hk1 hklt ∈ Set.Icc 0 1

theorem isKLowPass_def {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hklt : k < Fintype.card V) :
    IsKLowPass hL h k hk1 hklt ↔
      0 < lowPassMin hL h k hk1 hklt.le ∧ lpfRatio hL h k hk1 hklt ∈ Set.Icc 0 1 := by rfl

@[simp, grind =] theorem isKLowPass_iff {L : Matrix V V ℝ} {hL : L.IsHermitian} {h : ℝ → ℝ}
    {k : ℕ} {hk1 : 1 ≤ k} {hklt : k < Fintype.card V} :
    IsKLowPass hL h k hk1 hklt ↔
      0 < lowPassMin hL h k hk1 hklt.le ∧ lpfRatio hL h k hk1 hklt ∈ Set.Icc 0 1 := by rfl

/-- Pairwise spectral characterization: `IsKLowPass` holds if and only if `h` is nonzero on the
lowest `k` eigenvalues and every stopband magnitude is bounded by every passband magnitude. -/
theorem isKLowPass_iff_forall_le {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hklt : k < Fintype.card V) :
    IsKLowPass hL h k hk1 hklt ↔
      (∀ i : Fin (Fintype.card V), (i : ℕ) < k → h (hL.eigenvaluesInc i) ≠ 0) ∧
        ∀ i j : Fin (Fintype.card V), (i : ℕ) < k → k ≤ (j : ℕ) →
          |h (hL.eigenvaluesInc j)| ≤ |h (hL.eigenvaluesInc i)| := by
  rw [isKLowPass_iff]
  refine ⟨fun ⟨hpos, _, hle1⟩ ↦
      ⟨(lowPassMin_pos_iff hL h hk1 hklt.le).mp hpos, fun i j hi hj ↦ ?_⟩,
    fun ⟨hne, hpair⟩ ↦ ?_⟩
  · rw [lpfRatio_def] at hle1
    have hmax_le : highPassMax hL h k hklt ≤ lowPassMin hL h k hk1 hklt.le :=
      (div_le_one hpos).mp hle1
    exact ((highPassMax_le_iff hL h hklt).mp hmax_le j hj).trans
      ((le_lowPassMin_iff hL h hk1 hklt.le).mp le_rfl i hi)
  · have hpos : 0 < lowPassMin hL h k hk1 hklt.le :=
      (lowPassMin_pos_iff hL h hk1 hklt.le).mpr hne
    have hmax_le : highPassMax hL h k hklt ≤ lowPassMin hL h k hk1 hklt.le :=
      (highPassMax_le_iff hL h hklt).mpr fun j hj ↦
        (le_lowPassMin_iff hL h hk1 hklt.le).mpr fun i hi ↦ hpair i j hi hj
    refine ⟨hpos, lpfRatio_nonneg hL h hk1 hklt, ?_⟩
    rw [lpfRatio_def]; exact (div_le_one hpos).mpr hmax_le

/-- Any positive nonincreasing frequency response on $[0, \infty)$ defines a $k$-low-pass filter
on any positive semidefinite Laplacian for every cutoff $1 \le k < |V|$. -/
theorem isKLowPass_of_antitoneOn_Ici {L : Matrix V V ℝ} (hL : L.PosSemidef) {h : ℝ → ℝ}
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 < h x) (hanti : AntitoneOn h (Set.Ici 0)) {k : ℕ}
    (hk1 : 1 ≤ k) (hklt : k < Fintype.card V) :
    IsKLowPass hL.isHermitian h k hk1 hklt := by
  rw [isKLowPass_iff_forall_le]
  refine ⟨fun i _ ↦ (hpos _ (hL.eigenvaluesInc_nonneg i)).ne', fun i j hi hj ↦ ?_⟩
  have hli : 0 ≤ hL.isHermitian.eigenvaluesInc i := hL.eigenvaluesInc_nonneg i
  have hlj : 0 ≤ hL.isHermitian.eigenvaluesInc j := hL.eigenvaluesInc_nonneg j
  have hij_le : hL.isHermitian.eigenvaluesInc i ≤ hL.isHermitian.eigenvaluesInc j :=
    hL.isHermitian.eigenvaluesInc_mono (Fin.le_def.mpr (lt_of_lt_of_le hi hj).le)
  rw [abs_of_pos (hpos _ hlj), abs_of_pos (hpos _ hli)]
  exact hanti hli hlj hij_le

/-- The Gaussian frequency response $h(\lambda) = e^{-\tau \lambda^2}$ with damping $\tau \ge 0$
is $k$-low-pass for every $1 \le k < |V|$ on any positive semidefinite Laplacian. -/
theorem isKLowPass_gaussian {L : Matrix V V ℝ} (hL : L.PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ)
    {k : ℕ} (hk1 : 1 ≤ k) (hklt : k < Fintype.card V) :
    IsKLowPass hL.isHermitian (fun lam ↦ Real.exp (-τ * lam ^ 2)) k hk1 hklt := by
  refine isKLowPass_of_antitoneOn_Ici hL (fun _ _ ↦ Real.exp_pos _) (fun a ha b _ hab ↦ ?_)
    hk1 hklt
  have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (Set.mem_Ici.mp ha) hab 2
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hsq hτ])

end LowPassFilters

/-! ### Matrix and Euclidean Krylov Subspaces -/

section KrylovSubspaces
variable {d : Type*} [Fintype d]

/-- Order-`K` matrix Krylov subspace $\mathcal{K}_K(M, r) \subseteq \mathbb{R}^d$, defined via
`Module.End.krylovSubspace` on `M.mulVecLin`. -/
def matrixKrylovSubspace (M : Matrix d d ℝ) (r : d → ℝ) (K : ℕ) : Submodule ℝ (d → ℝ) :=
  Module.End.krylovSubspace M.mulVecLin r K

theorem matrixKrylovSubspace_def (M : Matrix d d ℝ) (r : d → ℝ) (K : ℕ) :
    matrixKrylovSubspace M r K = Module.End.krylovSubspace M.mulVecLin r K := by rfl

@[simp, grind =] theorem matrixKrylovSubspace_zero (M : Matrix d d ℝ) (r : d → ℝ) :
    matrixKrylovSubspace M r 0 = ⊥ := by
  rw [matrixKrylovSubspace_def, Module.End.krylovSubspace_zero]

@[simp, grind =] theorem matrixKrylovSubspace_one (M : Matrix d d ℝ) (r : d → ℝ) :
    matrixKrylovSubspace M r 1 = ℝ ∙ r := by
  rw [matrixKrylovSubspace_def, Module.End.krylovSubspace_one]

@[simp, grind =] theorem matrixKrylovSubspace_zero_right (M : Matrix d d ℝ) (K : ℕ) :
    matrixKrylovSubspace M 0 K = ⊥ := by
  rw [matrixKrylovSubspace_def, Module.End.krylovSubspace_zero_right]

/-- For $1 \le K$, the initial signal `r` belongs to `matrixKrylovSubspace M r K`. -/
theorem mem_matrixKrylovSubspace_self {M : Matrix d d ℝ} {r : d → ℝ} {K : ℕ} (hK : 1 ≤ K) :
    r ∈ matrixKrylovSubspace M r K := by
  rw [matrixKrylovSubspace_def]
  exact Module.End.mem_krylovSubspace_self hK

/-- Monotonicity of `matrixKrylovSubspace` in the Krylov order `K`. -/
theorem matrixKrylovSubspace_mono (M : Matrix d d ℝ) (r : d → ℝ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    matrixKrylovSubspace M r K₁ ≤ matrixKrylovSubspace M r K₂ := by
  rw [matrixKrylovSubspace_def, matrixKrylovSubspace_def]
  exact Module.End.krylovSubspace_mono M.mulVecLin r hK

/-- The dimension of `matrixKrylovSubspace M r K` never exceeds $\min(K, |d|)$. -/
theorem finrank_matrixKrylovSubspace_le (M : Matrix d d ℝ) (r : d → ℝ) (K : ℕ) :
    Module.finrank ℝ (matrixKrylovSubspace M r K) ≤ min K (Fintype.card d) := by
  classical
  refine le_min ?_ (by simpa [Module.finrank_pi] using (matrixKrylovSubspace M r K).finrank_le)
  let s : Finset (d → ℝ) := (Finset.range K).image fun j : ℕ ↦ (M.mulVecLin ^ j) r
  have himg : ((fun j : ℕ ↦ (M.mulVecLin ^ j) r) '' Set.Iio K) = (s : Set (d → ℝ)) := by
    ext x; simp [s]
  rw [matrixKrylovSubspace_def, Module.End.krylovSubspace_def, himg]
  exact (finrank_span_finset_le_card (R := ℝ) s).trans (Finset.card_image_le.trans (by simp))

section DecidableKrylov
variable [DecidableEq d]

/-- Order-`K` Krylov subspace in `EuclideanSpace ℝ d`, defined via `M.toEuclideanLin`. -/
noncomputable def euclideanKrylovSubspace (M : Matrix d d ℝ) (r : EuclideanSpace ℝ d) (K : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ d) :=
  Module.End.krylovSubspace M.toEuclideanLin r K

theorem euclideanKrylovSubspace_def (M : Matrix d d ℝ) (r : EuclideanSpace ℝ d) (K : ℕ) :
    euclideanKrylovSubspace M r K = Module.End.krylovSubspace M.toEuclideanLin r K := by rfl

private lemma mulVecLin_pow_apply (M : Matrix d d ℝ) (r : d → ℝ) (j : ℕ) :
    (M.mulVecLin ^ j) r = (M ^ j) *ᵥ r := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, mulVecLin_apply, mulVec_mulVec]

private lemma aeval_mulVecLin_apply (M : Matrix d d ℝ) (p : ℝ[X]) (r : d → ℝ) :
    (aeval M.mulVecLin p) r = (aeval M p) *ᵥ r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_mulVec]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    simp [mulVecLin_pow_apply, smul_mulVec]

/-- Span characterization of the order-`K` matrix Krylov subspace:
$\mathcal{K}_K(M, r) = \mathrm{span}_{\mathbb{R}} \{M^j r \mid j < K\}$. -/
theorem matrixKrylovSubspace_eq_span (M : Matrix d d ℝ) (r : d → ℝ) (K : ℕ) :
    matrixKrylovSubspace M r K =
      Submodule.span ℝ ((fun j : ℕ ↦ (M ^ j) *ᵥ r) '' Set.Iio K) := by
  rw [matrixKrylovSubspace_def, Module.End.krylovSubspace_def]
  congr 1; ext x; simp [mulVecLin_pow_apply]

/-- Every matrix-power iterate $M^j r$ with $j < K$ belongs to `matrixKrylovSubspace M r K`. -/
theorem pow_mulVec_mem_matrixKrylovSubspace (M : Matrix d d ℝ) (r : d → ℝ) {j K : ℕ}
    (hj : j < K) : (M ^ j) *ᵥ r ∈ matrixKrylovSubspace M r K := by
  rw [matrixKrylovSubspace_def, ← mulVecLin_pow_apply]
  exact Module.End.pow_apply_mem_krylovSubspace M.mulVecLin r hj

/-- Polynomial parameterization of `matrixKrylovSubspace`: a vector lies in $\mathcal{K}_K(M, r)$
if and only if it equals $p(M) r$ for some polynomial $p$ of degree strictly less than $K$. -/
theorem mem_matrixKrylovSubspace_iff_exists_degreeLT {M : Matrix d d ℝ} {r x : d → ℝ} {K : ℕ} :
    x ∈ matrixKrylovSubspace M r K ↔
      ∃ p ∈ Polynomial.degreeLT ℝ K, (aeval M p) *ᵥ r = x := by
  rw [matrixKrylovSubspace_def, Module.End.mem_krylovSubspace_iff_exists_degreeLT]
  simp_rw [aeval_mulVecLin_apply]

/-- Polynomial parameterization of `euclideanKrylovSubspace` via `Matrix.toEuclideanLin`. -/
theorem mem_euclideanKrylovSubspace_iff_exists_degreeLT {M : Matrix d d ℝ}
    {r x : EuclideanSpace ℝ d} {K : ℕ} :
    x ∈ euclideanKrylovSubspace M r K ↔
      ∃ p ∈ Polynomial.degreeLT ℝ K, (aeval M p).toEuclideanLin r = x := by
  rw [euclideanKrylovSubspace_def, Module.End.mem_krylovSubspace_iff_exists_degreeLT]
  simp_rw [Matrix.aeval_toEuclideanLin_eq]

end DecidableKrylov
end KrylovSubspaces

end Papers.arxiv_2606_21540
