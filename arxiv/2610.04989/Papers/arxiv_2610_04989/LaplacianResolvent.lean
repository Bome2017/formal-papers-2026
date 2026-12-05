module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Richardson, "When Is a Graph a
   Covariance? Bayesian Residual Propagation under Covariance Uncertainty", arXiv:2610.04989,
   https://arxiv.org/abs/2610.04989. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import PaperLib.NumericalAnalysis.FiniteElement.DiscreteMaxPrinciple

/-!
# Graph Laplacian Precision and Resolvent Covariance Kernels

This module formalizes the weighted combinatorial graph Laplacian, regularized Laplacian precision
and resolvent covariance matrices, and correlation-normalized Laplacian kernel from Robert
Richardson, *"When Is a Graph a Covariance? Bayesian Residual Propagation under Covariance
Uncertainty"* (`arXiv:2610.04989v1`):

1. **Weighted undirected graph combinatorial Laplacian (`weightedGraphLaplacian`)**: $L = D - W$ on
   `Matrix V V ℝ`, agreement with `SimpleGraph.lapMatrix ℝ` on unweighted adjacency matrices,
   symmetry, Z-matrix off-diagonal nonpositivity, row-sum annihilation $L \mathbf{1} = 0$, the
   quadratic form identity $x^\top L x = \frac{1}{2} \sum_{i, j} W_{ij} (x_i - x_j)^2$, and
   positive semidefiniteness.
2. **Laplacian precision $A = I + \lambda L$ and resolvent covariance
   $R_\lambda = (I + \lambda L)^{-1}$ (`graphLaplacianResolvent`)**: Z-matrix, positive definite,
   Stieltjes, nonsingular M-matrix, unit row-dominance-margin
   ($|A_{ii}| - \sum_{j \ne i} |A_{ij}| = 1$), and strict row diagonal dominance properties of
   $I + \lambda L$ for $\lambda > 0$, together with symmetry, positive definiteness, entrywise
   nonnegativity, and strict diagonal positivity of $(I + \lambda L)^{-1}$ (and `lapMatrix`
   specializations).
3. **Correlation-normalized Laplacian covariance kernel (`corrLaplacianKernel`)**:
   $K^G(\lambda) = D_\lambda^{-1/2} R_\lambda D_\lambda^{-1/2}$ with symmetry, positive
   definiteness, entrywise nonnegativity, and unit diagonal $K^G(\lambda)_{vv} = 1$ for
   $\lambda > 0$ (and `lapMatrix` specializations).

## Main declarations

* `Papers.«arxiv-2610.04989».isEntrywiseNonneg_adjMatrix`: entrywise nonnegativity of
  `G.adjMatrix ℝ`.
* `Papers.«arxiv-2610.04989».weightedGraphLaplacian` (`_def`, `_apply`, `_apply_self`,
  `_apply_self_eq_sum_erase`, `_apply_of_ne`, `_adjMatrix`, `isSymm_weightedGraphLaplacian`,
  `isZMatrix_weightedGraphLaplacian`, `isZMatrix_lapMatrix`, `weightedGraphLaplacian_mulVec_one`,
  `dotProduct_mulVec_weightedGraphLaplacian`, `posSemidef_weightedGraphLaplacian`).
* `Papers.«arxiv-2610.04989».graphLaplacianResolvent` (`_def`, `_zero`,
  `isSymm_graphLaplacianResolvent`, `isZMatrix_one_add_smul_weightedGraphLaplacian`,
  `posDef_one_add_smul_weightedGraphLaplacian`, `isStieltjes_one_add_smul_weightedGraphLaplacian`,
  `isNonsingularMMatrix_one_add_smul_weightedGraphLaplacian`,
  `rowDomMargin_one_add_smul_weightedGraphLaplacian`,
  `isStrictlyRowDiagDominant_one_add_smul_weightedGraphLaplacian`,
  `isSymm_graphLaplacianResolvent_weightedGraphLaplacian`,
  `posDef_graphLaplacianResolvent_weightedGraphLaplacian`,
  `isEntrywiseNonneg_graphLaplacianResolvent_weightedGraphLaplacian`,
  `graphLaplacianResolvent_weightedGraphLaplacian_diag_pos`, and `lapMatrix` specializations).
* `Papers.«arxiv-2610.04989».corrLaplacianKernel` (`_def`, `_apply`, `_apply_self_of_pos`,
  `isSymm_corrLaplacianKernel`, `isSymm_corrLaplacianKernel_weightedGraphLaplacian`,
  `posDef_corrLaplacianKernel_weightedGraphLaplacian`,
  `isEntrywiseNonneg_corrLaplacianKernel_weightedGraphLaplacian`,
  `corrLaplacianKernel_weightedGraphLaplacian_apply_self`, and `lapMatrix` specializations).

## Source correspondence

* Section 3 (`\label{sec:gmrf}`, Proposition `\label{prop:rigid}`, lines 206–284) and Supplement
  Section S1.2 (lines 983–1023) of `arXiv:2610.04989v1`: `isEntrywiseNonneg_adjMatrix`,
  `weightedGraphLaplacian`, `graphLaplacianResolvent`, and their matrix positivity, M-matrix,
  Stieltjes, and diagonal-dominance properties (including `SimpleGraph.lapMatrix` specializations).
* Section 4.2 (lines 372–377) of `arXiv:2610.04989v1`: `corrLaplacianKernel` and its symmetry,
  positive definiteness, entrywise nonnegativity, and unit-diagonal properties.
-/

@[expose] public section

namespace Papers.arxiv_2610_04989

open Matrix SimpleGraph
open scoped Matrix

/-! ### 1. Weighted undirected graph combinatorial Laplacian -/

section WeightedGraphLaplacian

variable {V : Type*}

/-- The real adjacency matrix of a simple graph is entrywise nonnegative. -/
theorem isEntrywiseNonneg_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff]; intro i j; rw [SimpleGraph.adjMatrix_apply]
  split_ifs <;> norm_num

variable [Fintype V] [DecidableEq V]

/-- Combinatorial Laplacian `L = D - W` of a weighted graph on finite vertex set `V` with
edge-weight matrix `W : Matrix V V ℝ`, where `D = Matrix.diagonal (fun i ↦ ∑ j, W i j)`. -/
noncomputable def weightedGraphLaplacian (W : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun i ↦ ∑ j, W i j) - W

/-- Definitional expansion of `weightedGraphLaplacian`. -/
theorem weightedGraphLaplacian_def (W : Matrix V V ℝ) :
    weightedGraphLaplacian W = Matrix.diagonal (fun i ↦ ∑ j, W i j) - W := rfl

/-- Entrywise evaluation of `weightedGraphLaplacian`. -/
@[simp, grind =]
theorem weightedGraphLaplacian_apply (W : Matrix V V ℝ) (i j : V) :
    weightedGraphLaplacian W i j = (if i = j then ∑ k, W i k else 0) - W i j := by
  simp [weightedGraphLaplacian_def, Matrix.diagonal_apply]

/-- Diagonal entry of `weightedGraphLaplacian W` at vertex `i`. -/
theorem weightedGraphLaplacian_apply_self (W : Matrix V V ℝ) (i : V) :
    weightedGraphLaplacian W i i = (∑ j, W i j) - W i i := by simp

/-- Diagonal entry of `weightedGraphLaplacian W` expressed as the off-diagonal row weight sum
`∑ j ∈ Finset.univ.erase i, W i j` (cancelling any self-loop weight `W i i`). -/
theorem weightedGraphLaplacian_apply_self_eq_sum_erase (W : Matrix V V ℝ) (i : V) :
    weightedGraphLaplacian W i i = ∑ j ∈ Finset.univ.erase i, W i j := by
  rw [weightedGraphLaplacian_apply_self]
  linarith [Finset.add_sum_erase Finset.univ (fun j ↦ W i j) (Finset.mem_univ i)]

/-- Off-diagonal entry `weightedGraphLaplacian W i j = -W i j` for distinct vertices `i ≠ j`. -/
theorem weightedGraphLaplacian_apply_of_ne (W : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    weightedGraphLaplacian W i j = -W i j := by simp [hij]

/-- For an unweighted simple graph `G`, `weightedGraphLaplacian (G.adjMatrix ℝ)` coincides with
`G.lapMatrix ℝ`. -/
@[simp]
theorem weightedGraphLaplacian_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedGraphLaplacian (G.adjMatrix ℝ) = G.lapMatrix ℝ := by
  ext i j
  simp [weightedGraphLaplacian_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.degree_eq_sum_if_adj]

/-- If `W` is symmetric, then `weightedGraphLaplacian W` is symmetric. -/
theorem isSymm_weightedGraphLaplacian {W : Matrix V V ℝ} (hW_symm : W.IsSymm) :
    (weightedGraphLaplacian W).IsSymm :=
  (Matrix.isSymm_diagonal _).sub hW_symm

/-- If `W` is entrywise nonnegative, then `weightedGraphLaplacian W` is a Z-matrix (every
off-diagonal entry is nonpositive). -/
theorem isZMatrix_weightedGraphLaplacian {W : Matrix V V ℝ} (hW_nonneg : W.IsEntrywiseNonneg) :
    (weightedGraphLaplacian W).IsZMatrix := by
  rw [isZMatrix_iff]; intro i j hij
  rw [weightedGraphLaplacian_apply_of_ne W hij, neg_nonpos]
  exact hW_nonneg.apply i j

/-- The real combinatorial Laplacian of any simple graph is a Z-matrix. -/
theorem isZMatrix_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).IsZMatrix := by
  rw [← weightedGraphLaplacian_adjMatrix G]
  exact isZMatrix_weightedGraphLaplacian (isEntrywiseNonneg_adjMatrix G)

/-- Every row of `weightedGraphLaplacian W` sums to zero (`weightedGraphLaplacian W *ᵥ 1 = 0`). -/
@[simp]
theorem weightedGraphLaplacian_mulVec_one (W : Matrix V V ℝ) :
    weightedGraphLaplacian W *ᵥ 1 = 0 := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- **Weighted Laplacian quadratic form identity**: for any symmetric weight matrix `W` and vector
`x : V → ℝ`, `x ⬝ᵥ weightedGraphLaplacian W *ᵥ x = (1 / 2) * ∑ i, ∑ j, W i j * (x i - x j) ^ 2`. -/
theorem dotProduct_mulVec_weightedGraphLaplacian {W : Matrix V V ℝ} (hW_symm : W.IsSymm)
    (x : V → ℝ) :
    x ⬝ᵥ weightedGraphLaplacian W *ᵥ x =
      (1 / 2) * ∑ i : V, ∑ j : V, W i j * (x i - x j) ^ 2 := by
  have hlhs : x ⬝ᵥ weightedGraphLaplacian W *ᵥ x =
      (∑ i : V, ∑ j : V, W i j * x i ^ 2) - ∑ i : V, ∑ j : V, W i j * (x i * x j) := by
    rw [weightedGraphLaplacian_def, sub_mulVec, dotProduct_sub]
    congr 1
    · simp only [dotProduct, mulVec_diagonal, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hswap : (∑ i : V, ∑ j : V, W i j * x j ^ 2) = ∑ i : V, ∑ j : V, W i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hW_symm.apply j i]
  have hrhs : (∑ i : V, ∑ j : V, W i j * (x i - x j) ^ 2) =
      2 * ((∑ i : V, ∑ j : V, W i j * x i ^ 2) - ∑ i : V, ∑ j : V, W i j * (x i * x j)) := by
    have hexp : ∀ i j : V, W i j * (x i - x j) ^ 2 =
        (W i j * x i ^ 2 + W i j * x j ^ 2) - 2 * (W i j * (x i * x j)) := fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
    ring
  rw [hlhs, hrhs]; ring

/-- For a symmetric, entrywise nonnegative weight matrix `W`, `weightedGraphLaplacian W` is
positive semidefinite. -/
theorem posSemidef_weightedGraphLaplacian {W : Matrix V V ℝ} (hW_symm : W.IsSymm)
    (hW_nonneg : W.IsEntrywiseNonneg) :
    (weightedGraphLaplacian W).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_weightedGraphLaplacian hW_symm)) fun x ↦ ?_
  rw [star_trivial, dotProduct_mulVec_weightedGraphLaplacian hW_symm x]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hW_nonneg.apply i j) (sq_nonneg _))

end WeightedGraphLaplacian

/-! ### 2. Laplacian precision `I + λ L` and resolvent covariance `(I + λ L)⁻¹` -/

section GraphLaplacianResolvent

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Resolvent covariance kernel `R_λ = (I + λ L)⁻¹` associated with a Laplacian matrix `L` and
smoothing parameter `lam : ℝ`. -/
noncomputable def graphLaplacianResolvent (L : Matrix V V ℝ) (lam : ℝ) : Matrix V V ℝ :=
  (1 + lam • L)⁻¹

/-- Definitional expansion of `graphLaplacianResolvent`. -/
theorem graphLaplacianResolvent_def (L : Matrix V V ℝ) (lam : ℝ) :
    graphLaplacianResolvent L lam = (1 + lam • L)⁻¹ := rfl

/-- At `lam = 0`, `graphLaplacianResolvent L 0` reduces to the identity matrix. -/
@[simp]
theorem graphLaplacianResolvent_zero (L : Matrix V V ℝ) :
    graphLaplacianResolvent L 0 = 1 := by simp [graphLaplacianResolvent_def]

/-- If `L` is symmetric, then `graphLaplacianResolvent L lam` is symmetric for every `lam : ℝ`. -/
theorem isSymm_graphLaplacianResolvent {L : Matrix V V ℝ} (hL : L.IsSymm) (lam : ℝ) :
    (graphLaplacianResolvent L lam).IsSymm := by
  have hA : (1 + lam • L).IsSymm := isSymm_one.add (hL.smul lam)
  rw [graphLaplacianResolvent_def, IsSymm, transpose_nonsing_inv, hA.eq]

/-- For an entrywise nonnegative weight matrix `W` and `0 < lam`, the shifted Laplacian precision
matrix `1 + lam • weightedGraphLaplacian W` is a Z-matrix. -/
theorem isZMatrix_one_add_smul_weightedGraphLaplacian {W : Matrix V V ℝ} {lam : ℝ}
    (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam) :
    (1 + lam • weightedGraphLaplacian W).IsZMatrix := by
  have h1 : (1 : Matrix V V ℝ).IsZMatrix := by
    simpa [diagonal_one] using isZMatrix_diagonal (fun _ : V ↦ (1 : ℝ))
  exact h1.add ((isZMatrix_weightedGraphLaplacian hW_nonneg).smul_of_nonneg hlam.le)

/-- For symmetric, entrywise nonnegative weights `W` and `0 < lam`, the precision matrix
`1 + lam • weightedGraphLaplacian W` is positive definite. -/
theorem posDef_one_add_smul_weightedGraphLaplacian {W : Matrix V V ℝ} {lam : ℝ}
    (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam) :
    (1 + lam • weightedGraphLaplacian W).PosDef :=
  PosDef.one.add_posSemidef ((posSemidef_weightedGraphLaplacian hW_symm hW_nonneg).smul hlam.le)

/-- For symmetric, entrywise nonnegative weights `W` and `0 < lam`, the precision matrix
`1 + lam • weightedGraphLaplacian W` is a Stieltjes matrix. -/
theorem isStieltjes_one_add_smul_weightedGraphLaplacian {W : Matrix V V ℝ} {lam : ℝ}
    (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam) :
    (1 + lam • weightedGraphLaplacian W).IsStieltjes :=
  isStieltjes_iff_posDef.mpr
    ⟨isZMatrix_one_add_smul_weightedGraphLaplacian hW_nonneg hlam,
      posDef_one_add_smul_weightedGraphLaplacian hW_symm hW_nonneg hlam⟩

/-- For symmetric, entrywise nonnegative weights `W` and `0 < lam`, the precision matrix
`1 + lam • weightedGraphLaplacian W` is a nonsingular M-matrix. -/
theorem isNonsingularMMatrix_one_add_smul_weightedGraphLaplacian {W : Matrix V V ℝ} {lam : ℝ}
    (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam) :
    (1 + lam • weightedGraphLaplacian W).IsNonsingularMMatrix :=
  (isStieltjes_one_add_smul_weightedGraphLaplacian hW_symm hW_nonneg hlam).isNonsingularMMatrix

/-- Every row diagonal-dominance margin `‖A_{ii}‖ - ∑_{j ≠ i} ‖A_{ij}‖` of
`A = 1 + lam • weightedGraphLaplacian W` equals `1` whenever `W` is entrywise nonnegative and
`0 < lam`. -/
theorem rowDomMargin_one_add_smul_weightedGraphLaplacian {W : Matrix V V ℝ} {lam : ℝ}
    (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam) (i : V) :
    (1 + lam • weightedGraphLaplacian W).rowDomMargin i = 1 := by
  rw [rowDomMargin_def, offDiagRowSum_def]
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, W i j :=
    Finset.sum_nonneg fun j _ ↦ hW_nonneg.apply i j
  have hdiag_val : (1 + lam • weightedGraphLaplacian W) i i =
      1 + lam * ∑ j ∈ Finset.univ.erase i, W i j := by
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
      weightedGraphLaplacian_apply_self_eq_sum_erase]
  have hdiag_norm : ‖(1 + lam • weightedGraphLaplacian W) i i‖ =
      1 + lam * ∑ j ∈ Finset.univ.erase i, W i j := by
    rw [hdiag_val, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hoff : ∑ j ∈ Finset.univ.erase i, ‖(1 + lam • weightedGraphLaplacian W) i j‖ =
      lam * ∑ j ∈ Finset.univ.erase i, W i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hval : (1 + lam • weightedGraphLaplacian W) i j = -(lam * W i j) := by simp [hij]
    rw [hval, norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlam.le (hW_nonneg.apply i j))]
  rw [hdiag_norm, hoff]; ring

/-- For entrywise nonnegative weights `W` and `0 < lam`, `1 + lam • weightedGraphLaplacian W` is
strictly row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_one_add_smul_weightedGraphLaplacian {W : Matrix V V ℝ} {lam : ℝ}
    (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam) :
    (1 + lam • weightedGraphLaplacian W).IsStrictlyRowDiagDominant :=
  isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mpr fun i ↦ by
    rw [rowDomMargin_one_add_smul_weightedGraphLaplacian hW_nonneg hlam i]; exact zero_lt_one

/-- For symmetric weights `W`, the resolvent covariance
`graphLaplacianResolvent (weightedGraphLaplacian W) lam` is symmetric. -/
theorem isSymm_graphLaplacianResolvent_weightedGraphLaplacian {W : Matrix V V ℝ}
    (hW_symm : W.IsSymm) (lam : ℝ) :
    (graphLaplacianResolvent (weightedGraphLaplacian W) lam).IsSymm :=
  isSymm_graphLaplacianResolvent (isSymm_weightedGraphLaplacian hW_symm) lam

/-- For symmetric, entrywise nonnegative weights `W` and `0 < lam`, the resolvent covariance
`graphLaplacianResolvent (weightedGraphLaplacian W) lam` is positive definite. -/
theorem posDef_graphLaplacianResolvent_weightedGraphLaplacian {W : Matrix V V ℝ} {lam : ℝ}
    (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam) :
    (graphLaplacianResolvent (weightedGraphLaplacian W) lam).PosDef :=
  (posDef_one_add_smul_weightedGraphLaplacian hW_symm hW_nonneg hlam).inv

/-- For symmetric, entrywise nonnegative weights `W` and `0 < lam`, the resolvent covariance
`graphLaplacianResolvent (weightedGraphLaplacian W) lam` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_graphLaplacianResolvent_weightedGraphLaplacian {W : Matrix V V ℝ}
    {lam : ℝ} (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam) :
    (graphLaplacianResolvent (weightedGraphLaplacian W) lam).IsEntrywiseNonneg :=
  isEntrywiseNonneg_iff.mpr fun i j ↦
    (isStieltjes_one_add_smul_weightedGraphLaplacian hW_symm hW_nonneg hlam).inv_apply_nonneg i j

/-- Every diagonal entry of `graphLaplacianResolvent (weightedGraphLaplacian W) lam` is strictly
positive for symmetric, entrywise nonnegative `W` and `0 < lam`. -/
theorem graphLaplacianResolvent_weightedGraphLaplacian_diag_pos {W : Matrix V V ℝ} {lam : ℝ}
    (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam) (i : V) :
    0 < graphLaplacianResolvent (weightedGraphLaplacian W) lam i i :=
  (isStieltjes_one_add_smul_weightedGraphLaplacian hW_symm hW_nonneg hlam).inv_diag_pos i

/-- Unweighted specialization: `1 + lam • G.lapMatrix ℝ` is a Z-matrix for `0 < lam`. -/
theorem isZMatrix_one_add_smul_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ}
    (hlam : 0 < lam) :
    (1 + lam • G.lapMatrix ℝ).IsZMatrix := by
  rw [← weightedGraphLaplacian_adjMatrix G]
  exact isZMatrix_one_add_smul_weightedGraphLaplacian (isEntrywiseNonneg_adjMatrix G) hlam

/-- Unweighted specialization: `1 + lam • G.lapMatrix ℝ` is positive definite for `0 < lam`. -/
theorem posDef_one_add_smul_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ}
    (hlam : 0 < lam) :
    (1 + lam • G.lapMatrix ℝ).PosDef := by
  rw [← weightedGraphLaplacian_adjMatrix G]
  exact posDef_one_add_smul_weightedGraphLaplacian G.isSymm_adjMatrix
    (isEntrywiseNonneg_adjMatrix G) hlam

/-- Unweighted specialization: `1 + lam • G.lapMatrix ℝ` is a Stieltjes matrix for `0 < lam`. -/
theorem isStieltjes_one_add_smul_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ}
    (hlam : 0 < lam) :
    (1 + lam • G.lapMatrix ℝ).IsStieltjes := by
  rw [← weightedGraphLaplacian_adjMatrix G]
  exact isStieltjes_one_add_smul_weightedGraphLaplacian G.isSymm_adjMatrix
    (isEntrywiseNonneg_adjMatrix G) hlam

/-- Unweighted specialization: `1 + lam • G.lapMatrix ℝ` is a nonsingular M-matrix for `0 < lam`. -/
theorem isNonsingularMMatrix_one_add_smul_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℝ} (hlam : 0 < lam) :
    (1 + lam • G.lapMatrix ℝ).IsNonsingularMMatrix := by
  rw [← weightedGraphLaplacian_adjMatrix G]
  exact isNonsingularMMatrix_one_add_smul_weightedGraphLaplacian G.isSymm_adjMatrix
    (isEntrywiseNonneg_adjMatrix G) hlam

/-- Unweighted specialization: row dominance margin of `1 + lam • G.lapMatrix ℝ` is `1`. -/
theorem rowDomMargin_one_add_smul_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ}
    (hlam : 0 < lam) (i : V) :
    (1 + lam • G.lapMatrix ℝ).rowDomMargin i = 1 := by
  rw [← weightedGraphLaplacian_adjMatrix G]
  exact rowDomMargin_one_add_smul_weightedGraphLaplacian (isEntrywiseNonneg_adjMatrix G) hlam i

/-- Unweighted specialization: `1 + lam • G.lapMatrix ℝ` is strictly row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_one_add_smul_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℝ} (hlam : 0 < lam) :
    (1 + lam • G.lapMatrix ℝ).IsStrictlyRowDiagDominant := by
  rw [← weightedGraphLaplacian_adjMatrix G]
  exact isStrictlyRowDiagDominant_one_add_smul_weightedGraphLaplacian
    (isEntrywiseNonneg_adjMatrix G) hlam

/-- Unweighted specialization: `graphLaplacianResolvent (G.lapMatrix ℝ) lam` is symmetric. -/
theorem isSymm_graphLaplacianResolvent_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) :
    (graphLaplacianResolvent (G.lapMatrix ℝ) lam).IsSymm :=
  isSymm_graphLaplacianResolvent (G.isSymm_lapMatrix ℝ) lam

/-- Unweighted specialization: `graphLaplacianResolvent (G.lapMatrix ℝ) lam` is positive definite
for `0 < lam`. -/
theorem posDef_graphLaplacianResolvent_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℝ} (hlam : 0 < lam) :
    (graphLaplacianResolvent (G.lapMatrix ℝ) lam).PosDef := by
  rw [← weightedGraphLaplacian_adjMatrix G]
  exact posDef_graphLaplacianResolvent_weightedGraphLaplacian G.isSymm_adjMatrix
    (isEntrywiseNonneg_adjMatrix G) hlam

/-- Unweighted specialization: `graphLaplacianResolvent (G.lapMatrix ℝ) lam` is nonnegative. -/
theorem isEntrywiseNonneg_graphLaplacianResolvent_lapMatrix (G : SimpleGraph V)
    [DecidableRel G.Adj] {lam : ℝ} (hlam : 0 < lam) :
    (graphLaplacianResolvent (G.lapMatrix ℝ) lam).IsEntrywiseNonneg := by
  rw [← weightedGraphLaplacian_adjMatrix G]
  exact isEntrywiseNonneg_graphLaplacianResolvent_weightedGraphLaplacian G.isSymm_adjMatrix
    (isEntrywiseNonneg_adjMatrix G) hlam

/-- Unweighted specialization: diagonal entries of `graphLaplacianResolvent (G.lapMatrix ℝ) lam`
are strictly positive for `0 < lam`. -/
theorem graphLaplacianResolvent_lapMatrix_diag_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℝ} (hlam : 0 < lam) (i : V) :
    0 < graphLaplacianResolvent (G.lapMatrix ℝ) lam i i := by
  rw [← weightedGraphLaplacian_adjMatrix G]
  exact graphLaplacianResolvent_weightedGraphLaplacian_diag_pos G.isSymm_adjMatrix
    (isEntrywiseNonneg_adjMatrix G) hlam i

end GraphLaplacianResolvent

/-! ### 3. Correlation-normalized Laplacian kernel `K^G(λ)` -/

section CorrLaplacianKernel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Correlation-normalized Laplacian covariance kernel
`K^G(λ) = D_λ^{-1/2} R_λ D_λ^{-1/2}`, where `R_λ = graphLaplacianResolvent L lam` and `D_λ` is the
diagonal matrix of diagonal entries of `R_λ`. -/
noncomputable def corrLaplacianKernel (L : Matrix V V ℝ) (lam : ℝ) : Matrix V V ℝ :=
  let R := graphLaplacianResolvent L lam
  Matrix.diagonal (fun v ↦ (Real.sqrt (R v v))⁻¹) * R *
    Matrix.diagonal (fun v ↦ (Real.sqrt (R v v))⁻¹)

/-- Definitional expansion of `corrLaplacianKernel`. -/
theorem corrLaplacianKernel_def (L : Matrix V V ℝ) (lam : ℝ) :
    corrLaplacianKernel L lam =
      Matrix.diagonal (fun v ↦ (Real.sqrt (graphLaplacianResolvent L lam v v))⁻¹) *
        graphLaplacianResolvent L lam *
        Matrix.diagonal (fun v ↦ (Real.sqrt (graphLaplacianResolvent L lam v v))⁻¹) := rfl

/-- Entrywise evaluation of `corrLaplacianKernel`. -/
@[grind =]
theorem corrLaplacianKernel_apply (L : Matrix V V ℝ) (lam : ℝ) (u v : V) :
    corrLaplacianKernel L lam u v =
      (Real.sqrt (graphLaplacianResolvent L lam u u))⁻¹ *
        graphLaplacianResolvent L lam u v *
        (Real.sqrt (graphLaplacianResolvent L lam v v))⁻¹ := by
  simp [corrLaplacianKernel_def]

/-- Whenever `0 < graphLaplacianResolvent L lam v v`, the `(v, v)` diagonal entry of
`corrLaplacianKernel L lam` equals `1`. -/
theorem corrLaplacianKernel_apply_self_of_pos {L : Matrix V V ℝ} {lam : ℝ} {v : V}
    (hpos : 0 < graphLaplacianResolvent L lam v v) :
    corrLaplacianKernel L lam v v = 1 := by
  let s := Real.sqrt (graphLaplacianResolvent L lam v v)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : graphLaplacianResolvent L lam v v = s * s := (Real.mul_self_sqrt hpos.le).symm
  calc
    corrLaplacianKernel L lam v v = s⁻¹ * graphLaplacianResolvent L lam v v * s⁻¹ :=
      corrLaplacianKernel_apply L lam v v
    _ = s⁻¹ * (s * s) * s⁻¹ := by rw [hsq]
    _ = (s⁻¹ * s) * (s * s⁻¹) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hs_ne, mul_inv_cancel₀ hs_ne, mul_one]

/-- If `L` is symmetric, then `corrLaplacianKernel L lam` is symmetric. -/
theorem isSymm_corrLaplacianKernel {L : Matrix V V ℝ} (hL : L.IsSymm) (lam : ℝ) :
    (corrLaplacianKernel L lam).IsSymm := by
  have hR : (graphLaplacianResolvent L lam).IsSymm := isSymm_graphLaplacianResolvent hL lam
  rw [corrLaplacianKernel_def, IsSymm, transpose_mul, transpose_mul, diagonal_transpose, hR.eq,
    Matrix.mul_assoc]

/-- For symmetric weights `W`, `corrLaplacianKernel (weightedGraphLaplacian W) lam` is symmetric. -/
theorem isSymm_corrLaplacianKernel_weightedGraphLaplacian {W : Matrix V V ℝ} (hW_symm : W.IsSymm)
    (lam : ℝ) :
    (corrLaplacianKernel (weightedGraphLaplacian W) lam).IsSymm :=
  isSymm_corrLaplacianKernel (isSymm_weightedGraphLaplacian hW_symm) lam

/-- For symmetric, entrywise nonnegative weights `W` and `0 < lam`,
`corrLaplacianKernel (weightedGraphLaplacian W) lam` is positive definite. -/
theorem posDef_corrLaplacianKernel_weightedGraphLaplacian {W : Matrix V V ℝ} {lam : ℝ}
    (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam) :
    (corrLaplacianKernel (weightedGraphLaplacian W) lam).PosDef := by
  let R := graphLaplacianResolvent (weightedGraphLaplacian W) lam
  let D : Matrix V V ℝ := Matrix.diagonal fun v ↦ (Real.sqrt (R v v))⁻¹
  have hR_pd : R.PosDef := posDef_graphLaplacianResolvent_weightedGraphLaplacian hW_symm hW_nonneg
    hlam
  have hD_pd : D.PosDef := PosDef.diagonal fun v ↦ inv_pos.mpr (Real.sqrt_pos.mpr
    (graphLaplacianResolvent_weightedGraphLaplacian_diag_pos hW_symm hW_nonneg hlam v))
  have hD_herm : Dᴴ = D := by rw [conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  have hcong : (Dᴴ * R * D).PosDef := hR_pd.conjTranspose_mul_mul_same hD_pd.mulVec_injective
  rwa [hD_herm] at hcong

/-- For symmetric, entrywise nonnegative weights `W` and `0 < lam`,
`corrLaplacianKernel (weightedGraphLaplacian W) lam` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_corrLaplacianKernel_weightedGraphLaplacian {W : Matrix V V ℝ} {lam : ℝ}
    (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam) :
    (corrLaplacianKernel (weightedGraphLaplacian W) lam).IsEntrywiseNonneg := by
  let R := graphLaplacianResolvent (weightedGraphLaplacian W) lam
  have hR_nn : R.IsEntrywiseNonneg :=
    isEntrywiseNonneg_graphLaplacianResolvent_weightedGraphLaplacian hW_symm hW_nonneg hlam
  have hD_nn : (Matrix.diagonal fun v ↦ (Real.sqrt (R v v))⁻¹).IsEntrywiseNonneg :=
    IsEntrywiseNonneg.diagonal fun v ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  exact (hD_nn.mul hR_nn).mul hD_nn

/-- Unit diagonal of `corrLaplacianKernel (weightedGraphLaplacian W) lam` for symmetric, entrywise
nonnegative weights `W` and `0 < lam`. -/
@[grind =]
theorem corrLaplacianKernel_weightedGraphLaplacian_apply_self {W : Matrix V V ℝ} {lam : ℝ}
    (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam) (v : V) :
    corrLaplacianKernel (weightedGraphLaplacian W) lam v v = 1 :=
  corrLaplacianKernel_apply_self_of_pos
    (graphLaplacianResolvent_weightedGraphLaplacian_diag_pos hW_symm hW_nonneg hlam v)

/-- Unweighted specialization: `corrLaplacianKernel (G.lapMatrix ℝ) lam` is symmetric. -/
theorem isSymm_corrLaplacianKernel_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    (corrLaplacianKernel (G.lapMatrix ℝ) lam).IsSymm :=
  isSymm_corrLaplacianKernel (G.isSymm_lapMatrix ℝ) lam

/-- Unweighted specialization: `corrLaplacianKernel (G.lapMatrix ℝ) lam` is positive definite. -/
theorem posDef_corrLaplacianKernel_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ}
    (hlam : 0 < lam) :
    (corrLaplacianKernel (G.lapMatrix ℝ) lam).PosDef := by
  rw [← weightedGraphLaplacian_adjMatrix G]
  exact posDef_corrLaplacianKernel_weightedGraphLaplacian G.isSymm_adjMatrix
    (isEntrywiseNonneg_adjMatrix G) hlam

/-- Unweighted specialization: `corrLaplacianKernel (G.lapMatrix ℝ) lam` is nonnegative. -/
theorem isEntrywiseNonneg_corrLaplacianKernel_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℝ} (hlam : 0 < lam) :
    (corrLaplacianKernel (G.lapMatrix ℝ) lam).IsEntrywiseNonneg := by
  rw [← weightedGraphLaplacian_adjMatrix G]
  exact isEntrywiseNonneg_corrLaplacianKernel_weightedGraphLaplacian G.isSymm_adjMatrix
    (isEntrywiseNonneg_adjMatrix G) hlam

/-- Unweighted specialization: unit diagonal `corrLaplacianKernel (G.lapMatrix ℝ) lam v v = 1`. -/
@[simp, grind =]
theorem corrLaplacianKernel_lapMatrix_apply_self (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℝ} (hlam : 0 < lam) (v : V) :
    corrLaplacianKernel (G.lapMatrix ℝ) lam v v = 1 := by
  rw [← weightedGraphLaplacian_adjMatrix G]
  exact corrLaplacianKernel_weightedGraphLaplacian_apply_self G.isSymm_adjMatrix
    (isEntrywiseNonneg_adjMatrix G) hlam v

end CorrLaplacianKernel

end Papers.arxiv_2610_04989
