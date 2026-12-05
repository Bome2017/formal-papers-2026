module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Palitta, Catherine E. Powell,
   Valeria Simoncini, "A class of low-rank short recurrences for nonsymmetric linear matrix
   equations", arXiv:2605.01276, https://arxiv.org/abs/2605.01276. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2605_01276.FactoredSolvers

/-!
# Randomized Residual Sketching, RSTT Embeddings, and Preconditioning

Randomized subspace-embedding residual truncation with RSTT sketching matrices, one-sided,
two-sided, and fixed-sketch Frobenius bounds, and one-term and two-term preconditioning
operators for `arXiv:2605.01276v2` (Subsection 4.2 and Section 5, `main_rev.tex` lines 596–813),
re-exporting `Papers.arxiv_2605_01276.FactoredSolvers` and proved under standard Lean axioms.

## Main declarations

* `sketchedLeftFactor`, `sketchedRightFactor`, `sketchedResidualCore`, `sketchedResidual_eq`,
  `frobenius_norm_sketchedResidual_eq_core`, `frobenius_subspaceEmbedding_bounds`,
  `IsSquaredObliviousSubspaceEmbedding`, `prob_frobenius_subspaceEmbedding_ge`,
  `twoSided_sketching_residual_bound`, `prob_twoSided_sketching_residual_ge`,
  `oneSided_sketching_residual_bound`, `prob_oneSided_sketching_residual_ge`, `rowSampleMatrix`,
  `rsttSketchMatrix`, `rowSampleMatrix_mul_transpose_of_injective`,
  `rsttSketchMatrix_mul_transpose`, `norm_sq_rsttSketchMatrix_mulVec_le`,
  `rsttSketchMatrix_sum_norm_sq`, `isClosed_setOf_isSubspaceEmbedding`,
  `measurableSet_setOf_isSubspaceEmbedding`, `prob_twoSided_sketching_fixed_sketches`,
  `exists_squaredObliviousSubspaceEmbedding_witness`.
* `oneTermPrecond`, `oneTermPrecondInv`, `multiterm_eq_iff_leftOneTermPrecond`,
  `twoTermPrecond`, `precondSSGCRDirUpdate`.

## Source correspondence

* `main_rev.tex`, Subsection 4.2
  `\label{Randomized residual matrix}`, and the Remark on fixed sketches (lines 596–748):
  `sketchedLeftFactor`, `sketchedRightFactor`, `sketchedResidualCore`, `sketchedResidual_eq`,
  `sketchedResidual_mul_sketch_eq`, `frobenius_norm_sketchedResidual_eq_core`,
  `frobenius_subspaceEmbedding_bounds`, `IsSquaredObliviousSubspaceEmbedding`,
  `prob_frobenius_subspaceEmbedding_ge`, `prob_normFrobenius_obliviousSubspaceEmbedding_ge`,
  `twoSidedSketchGamma`, `twoSided_sketching_residual_bound`,
  `prob_twoSided_sketching_residual_ge`, `oneSidedSketchGamma`, `oneSided_sketching_residual_bound`,
  `prob_oneSided_sketching_residual_ge`, `rowSampleMatrix`, `rsttSketchMatrix`,
  `rowSampleMatrix_mul_transpose_of_injective`, `rsttSketchMatrix_mul_transpose`,
  `norm_sq_rsttSketchMatrix_mulVec_le`, `rsttSketchMatrix_sum_norm_sq`,
  `isClosed_setOf_isSubspaceEmbedding`, `measurableSet_setOf_isSubspaceEmbedding`,
  `prob_twoSided_sketching_fixed_sketches`, `exists_squaredObliviousSubspaceEmbedding_witness`.
* `main_rev.tex`, Section 5 `\label{sec:preconditioning}`
  (lines 771–813): `oneTermPrecond`, `oneTermPrecondInv`, `oneTermPrecond_comp_inv`,
  `oneTermPrecondInv_comp`, `multiterm_eq_iff_leftOneTermPrecond`, `twoTermPrecond`,
  `twoTermPrecond_eq_iff_sylvesterMap`, `precondSSGCRDirUpdate`, `precondSSGCRDirUpdate_zero_beta`,
  `precondSSGCR_orthog_iff_projectedBeta`.

## Source notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_01276

open Matrix MeasureTheory
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Randomized residual truncation and Frobenius subspace-embedding bounds -/

/-- Sketched left factor `K_l = [C, A_⋆ • X_l] * R_A⁻¹` from skinny QR of `S_A * [C, A_⋆ • X_l]`. -/
def sketchedLeftFactor {ι m q r_l : Type*} [Fintype m] [Fintype q] [Fintype ι] [Fintype r_l]
    [DecidableEq q] [DecidableEq ι] [DecidableEq r_l]
    (A : ι → Matrix m m ℝ) (C : Matrix m q ℝ) (X_l : Matrix m r_l ℝ)
    (R_A : Matrix (q ⊕ (ι × r_l)) (q ⊕ (ι × r_l)) ℝ) : Matrix m (q ⊕ (ι × r_l)) ℝ :=
  residualLeftFactor A C X_l * R_A⁻¹

theorem sketchedLeftFactor_def {ι m q r_l : Type*} [Fintype m] [Fintype q] [Fintype ι]
    [Fintype r_l] [DecidableEq q] [DecidableEq ι] [DecidableEq r_l]
    (A : ι → Matrix m m ℝ) (C : Matrix m q ℝ) (X_l : Matrix m r_l ℝ)
    (R_A : Matrix (q ⊕ (ι × r_l)) (q ⊕ (ι × r_l)) ℝ) :
    sketchedLeftFactor A C X_l R_A = residualLeftFactor A C X_l * R_A⁻¹ := by rfl

/-- Sketched right factor `K_r = [D, B_⋆ᵀ • X_r] * R_B⁻¹` from skinny QR of
`S_B * [D, B_⋆ᵀ • X_r]`. -/
def sketchedRightFactor {ι n q r_r : Type*} [Fintype n] [Fintype q] [Fintype ι] [Fintype r_r]
    [DecidableEq q] [DecidableEq ι] [DecidableEq r_r]
    (B : ι → Matrix n n ℝ) (D : Matrix n q ℝ) (X_r : Matrix n r_r ℝ)
    (R_B : Matrix (q ⊕ (ι × r_r)) (q ⊕ (ι × r_r)) ℝ) : Matrix n (q ⊕ (ι × r_r)) ℝ :=
  residualRightFactor B D X_r * R_B⁻¹

theorem sketchedRightFactor_def {ι n q r_r : Type*} [Fintype n] [Fintype q] [Fintype ι]
    [Fintype r_r] [DecidableEq q] [DecidableEq ι] [DecidableEq r_r]
    (B : ι → Matrix n n ℝ) (D : Matrix n q ℝ) (X_r : Matrix n r_r ℝ)
    (R_B : Matrix (q ⊕ (ι × r_r)) (q ⊕ (ι × r_r)) ℝ) :
    sketchedRightFactor B D X_r R_B = residualRightFactor B D X_r * R_B⁻¹ := by rfl

/-- Sketched core matrix `ρ = R_A * blkdiag(I_q, -I_p ⊗ τ) * R_Bᵀ`. -/
def sketchedResidualCore {q ι r_l r_r : Type*}
    [Fintype q] [Fintype ι] [Fintype r_l] [Fintype r_r] [DecidableEq q] [DecidableEq ι]
    (τ : Matrix r_l r_r ℝ)
    (R_A : Matrix (q ⊕ (ι × r_l)) (q ⊕ (ι × r_l)) ℝ)
    (R_B : Matrix (q ⊕ (ι × r_r)) (q ⊕ (ι × r_r)) ℝ) :
    Matrix (q ⊕ (ι × r_l)) (q ⊕ (ι × r_r)) ℝ :=
  R_A * residualCoreMatrix q ι τ * R_Bᵀ

theorem sketchedResidualCore_def {q ι r_l r_r : Type*}
    [Fintype q] [Fintype ι] [Fintype r_l] [Fintype r_r] [DecidableEq q] [DecidableEq ι]
    (τ : Matrix r_l r_r ℝ)
    (R_A : Matrix (q ⊕ (ι × r_l)) (q ⊕ (ι × r_l)) ℝ)
    (R_B : Matrix (q ⊕ (ι × r_r)) (q ⊕ (ι × r_r)) ℝ) :
    sketchedResidualCore τ R_A R_B = R_A * residualCoreMatrix q ι τ * R_Bᵀ := by rfl

/-- When `R_A` and `R_B` are invertible, `K_l * ρ * K_rᵀ` equals the exact residual matrix
`matrixResidual A B C D (X_l * τ * X_rᵀ)`. -/
theorem sketchedResidual_eq {ι m n q r_l r_r : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q] [Fintype r_l] [Fintype r_r]
    [DecidableEq q] [DecidableEq ι] [DecidableEq r_l] [DecidableEq r_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (C : Matrix m q ℝ) (D : Matrix n q ℝ)
    (X_l : Matrix m r_l ℝ) (τ : Matrix r_l r_r ℝ) (X_r : Matrix n r_r ℝ)
    {R_A : Matrix (q ⊕ (ι × r_l)) (q ⊕ (ι × r_l)) ℝ}
    {R_B : Matrix (q ⊕ (ι × r_r)) (q ⊕ (ι × r_r)) ℝ}
    (hRA : IsUnit R_A) (hRB : IsUnit R_B) :
    sketchedLeftFactor A C X_l R_A * sketchedResidualCore τ R_A R_B *
        (sketchedRightFactor B D X_r R_B)ᵀ =
      matrixResidual A B C D (X_l * τ * X_rᵀ) := by
  calc sketchedLeftFactor A C X_l R_A * sketchedResidualCore τ R_A R_B *
          (sketchedRightFactor B D X_r R_B)ᵀ
      = residualLeftFactor A C X_l * (R_A⁻¹ * R_A) * residualCoreMatrix q ι τ *
          (R_B⁻¹ * R_B)ᵀ * (residualRightFactor B D X_r)ᵀ := by
        simp only [sketchedLeftFactor, sketchedResidualCore, sketchedRightFactor,
          transpose_mul, Matrix.mul_assoc]
    _ = matrixResidual A B C D (X_l * τ * X_rᵀ) := by
        rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hRA),
          nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hRB), transpose_one, Matrix.mul_one,
          Matrix.mul_one, ← matrixResidual_factored_eq]

/-- Under skinny QR factorizations `S_A * [C, A_⋆ • X_l] = Q_A * R_A` and
`S_B * [D, B_⋆ᵀ • X_r] = Q_B * R_B` with invertible `R_A`, `R_B`, the two-sided sketched residual
equals `Q_A * ρ * Q_Bᵀ`. -/
theorem sketchedResidual_mul_sketch_eq {ι m n q r_l r_r s_A s_B : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q] [Fintype r_l] [Fintype r_r]
    [DecidableEq q] [DecidableEq ι] [DecidableEq r_l] [DecidableEq r_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (C : Matrix m q ℝ) (D : Matrix n q ℝ)
    (X_l : Matrix m r_l ℝ) (τ : Matrix r_l r_r ℝ) (X_r : Matrix n r_r ℝ)
    (S_A : Matrix s_A m ℝ) (S_B : Matrix s_B n ℝ)
    (Q_A : Matrix s_A (q ⊕ (ι × r_l)) ℝ) (R_A : Matrix (q ⊕ (ι × r_l)) (q ⊕ (ι × r_l)) ℝ)
    (Q_B : Matrix s_B (q ⊕ (ι × r_r)) ℝ) (R_B : Matrix (q ⊕ (ι × r_r)) (q ⊕ (ι × r_r)) ℝ)
    (hRA : IsUnit R_A) (hRB : IsUnit R_B)
    (hQRA : S_A * residualLeftFactor A C X_l = Q_A * R_A)
    (hQRB : S_B * residualRightFactor B D X_r = Q_B * R_B) :
    S_A * matrixResidual A B C D (X_l * τ * X_rᵀ) * S_Bᵀ =
      Q_A * sketchedResidualCore τ R_A R_B * Q_Bᵀ := by
  have hKA : S_A * sketchedLeftFactor A C X_l R_A = Q_A := by
    rw [sketchedLeftFactor, ← Matrix.mul_assoc, hQRA, Matrix.mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hRA), Matrix.mul_one]
  have hKB : S_B * sketchedRightFactor B D X_r R_B = Q_B := by
    rw [sketchedRightFactor, ← Matrix.mul_assoc, hQRB, Matrix.mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hRB), Matrix.mul_one]
  rw [← sketchedResidual_eq A B C D X_l τ X_r hRA hRB]
  calc S_A * (sketchedLeftFactor A C X_l R_A * sketchedResidualCore τ R_A R_B *
          (sketchedRightFactor B D X_r R_B)ᵀ) * S_Bᵀ
      = (S_A * sketchedLeftFactor A C X_l R_A) * sketchedResidualCore τ R_A R_B *
          (S_B * sketchedRightFactor B D X_r R_B)ᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = Q_A * sketchedResidualCore τ R_A R_B * Q_Bᵀ := by rw [hKA, hKB]

/-- When `Q_A` and `Q_B` have orthonormal columns, `‖S_A * R_{k+1} * S_Bᵀ‖_F = ‖ρ‖_F`. -/
theorem frobenius_norm_sketchedResidual_eq_core {ι m n q r_l r_r s_A s_B : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q] [Fintype r_l] [Fintype r_r]
    [Fintype s_A] [Fintype s_B] [DecidableEq q] [DecidableEq ι] [DecidableEq r_l] [DecidableEq r_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (C : Matrix m q ℝ) (D : Matrix n q ℝ)
    (X_l : Matrix m r_l ℝ) (τ : Matrix r_l r_r ℝ) (X_r : Matrix n r_r ℝ)
    (S_A : Matrix s_A m ℝ) (S_B : Matrix s_B n ℝ)
    {Q_A : Matrix s_A (q ⊕ (ι × r_l)) ℝ} {R_A : Matrix (q ⊕ (ι × r_l)) (q ⊕ (ι × r_l)) ℝ}
    {Q_B : Matrix s_B (q ⊕ (ι × r_r)) ℝ} {R_B : Matrix (q ⊕ (ι × r_r)) (q ⊕ (ι × r_r)) ℝ}
    (hRA : IsUnit R_A) (hRB : IsUnit R_B) (hQA : Q_Aᵀ * Q_A = 1) (hQB : Q_Bᵀ * Q_B = 1)
    (hQRA : S_A * residualLeftFactor A C X_l = Q_A * R_A)
    (hQRB : S_B * residualRightFactor B D X_r = Q_B * R_B) :
    ‖S_A * matrixResidual A B C D (X_l * τ * X_rᵀ) * S_Bᵀ‖ = ‖sketchedResidualCore τ R_A R_B‖ := by
  rw [sketchedResidual_mul_sketch_eq A B C D X_l τ X_r S_A S_B Q_A R_A Q_B R_B hRA hRB hQRA hQRB,
    frobenius_norm_mul_orthonormalCols hQA hQB]

private lemma frobenius_norm_sq_eq_sum_cols {m d : Type*} [Fintype m] [Fintype d]
    (R : Matrix m d ℝ) : ‖R‖ ^ 2 = ∑ j : d, ‖WithLp.toLp 2 (fun i : m ↦ R i j)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_dotProduct_vec, dotProduct,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [vec, Real.norm_eq_abs, sq]

private lemma col_mul_eq_toEuclideanLin {s m d : Type*} [Fintype m] [DecidableEq m]
    (S : Matrix s m ℝ) (R : Matrix m d ℝ) (j : d) :
    WithLp.toLp 2 (fun i : s ↦ (S * R) i j) =
      S.toEuclideanLin (WithLp.toLp 2 (fun k : m ↦ R k j)) := by
  apply WithLp.ofLp_injective 2; ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply]

private lemma col_mem_range_toEuclideanLin {m d : Type*} [Fintype d] [DecidableEq d]
    (R : Matrix m d ℝ) (j : d) :
    WithLp.toLp 2 (fun i : m ↦ R i j) ∈ LinearMap.range R.toEuclideanLin :=
  ⟨WithLp.toLp 2 (Pi.single j (1 : ℝ)), WithLp.ofLp_injective 2 <| by
    ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]⟩

/-- Deterministic Frobenius subspace-embedding transfer: if `S.IsSubspaceEmbedding V ε` and
`LinearMap.range R.toEuclideanLin ≤ V`, then
`(1 - ε) * ‖R‖_F^2 ≤ ‖S * R‖_F^2 ≤ (1 + ε) * ‖R‖_F^2`. -/
theorem frobenius_subspaceEmbedding_bounds {s m d : Type*} [Fintype s] [Fintype m] [Fintype d]
    [DecidableEq m] [DecidableEq d]
    {S : Matrix s m ℝ} {V : Submodule ℝ (EuclideanSpace ℝ m)} {ε : ℝ}
    (hS : S.IsSubspaceEmbedding V ε) {R : Matrix m d ℝ}
    (hR : LinearMap.range R.toEuclideanLin ≤ V) :
    (1 - ε) * ‖R‖ ^ 2 ≤ ‖S * R‖ ^ 2 ∧ ‖S * R‖ ^ 2 ≤ (1 + ε) * ‖R‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_cols R, frobenius_norm_sq_eq_sum_cols (S * R)]
  simp_rw [col_mul_eq_toEuclideanLin, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ ↦ hS.le_norm_sq (hR (col_mem_range_toEuclideanLin R j)),
    Finset.sum_le_sum fun j _ ↦ hS.norm_sq_le (hR (col_mem_range_toEuclideanLin R j))⟩

/-- Deterministic Frobenius transfer for `Matrix.IsNormSubspaceEmbedding`:
`(1 - ε)^2 * ‖R‖_F^2 ≤ ‖S * R‖_F^2 ≤ (1 + ε)^2 * ‖R‖_F^2`. -/
theorem frobenius_normSubspaceEmbedding_bounds {s m d : Type*} [Fintype s] [Fintype m] [Fintype d]
    [DecidableEq m] [DecidableEq d]
    {S : Matrix s m ℝ} {V : Submodule ℝ (EuclideanSpace ℝ m)} {ε : ℝ}
    (hS : S.IsNormSubspaceEmbedding V ε) {R : Matrix m d ℝ}
    (hR : LinearMap.range R.toEuclideanLin ≤ V) :
    (1 - ε) ^ 2 * ‖R‖ ^ 2 ≤ ‖S * R‖ ^ 2 ∧ ‖S * R‖ ^ 2 ≤ (1 + ε) ^ 2 * ‖R‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_cols R, frobenius_norm_sq_eq_sum_cols (S * R)]
  simp_rw [col_mul_eq_toEuclideanLin, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ ↦ hS.le_norm_sq (hR (col_mem_range_toEuclideanLin R j)),
    Finset.sum_le_sum fun j _ ↦ hS.norm_sq_le (hR (col_mem_range_toEuclideanLin R j))⟩

/-- Squared-norm `(ε, δ, m)`-oblivious subspace embedding law on `Matrix (Fin s) (Fin n) ℝ`,
requiring `S.IsSubspaceEmbedding V ε` with `μ`-probability at least `1 - δ` for every
`m`-dimensional subspace `V ⊆ ℝ^n`. -/
def IsSquaredObliviousSubspaceEmbedding {s n : ℕ}
    (μ : Measure (Matrix (Fin s) (Fin n) ℝ)) (m : ℕ) (ε δ : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ 0 ≤ ε ∧ ε < 1 ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
    ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ V = m →
      1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin n) ℝ | S.IsSubspaceEmbedding V ε}

/-- Definitional characterization of `IsSquaredObliviousSubspaceEmbedding`. -/
theorem isSquaredObliviousSubspaceEmbedding_def {s n : ℕ}
    (μ : Measure (Matrix (Fin s) (Fin n) ℝ)) (m : ℕ) (ε δ : ℝ) :
    IsSquaredObliviousSubspaceEmbedding μ m ε δ ↔
      IsProbabilityMeasure μ ∧ 0 ≤ ε ∧ ε < 1 ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
        ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ V = m →
          1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin n) ℝ | S.IsSubspaceEmbedding V ε} := by rfl

/-- Simplification characterization of `IsSquaredObliviousSubspaceEmbedding`. -/
@[simp]
theorem isSquaredObliviousSubspaceEmbedding_iff {s n : ℕ}
    {μ : Measure (Matrix (Fin s) (Fin n) ℝ)} {m : ℕ} {ε δ : ℝ} :
    IsSquaredObliviousSubspaceEmbedding μ m ε δ ↔
      IsProbabilityMeasure μ ∧ 0 ≤ ε ∧ ε < 1 ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
        ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ V = m →
          1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin n) ℝ | S.IsSubspaceEmbedding V ε} := by rfl

/-- Every squared-norm oblivious subspace embedding law is a norm oblivious subspace embedding law
(`Matrix.IsObliviousSubspaceEmbedding`) with the same parameters `(m, ε, δ)`. -/
theorem IsSquaredObliviousSubspaceEmbedding.to_isObliviousSubspaceEmbedding {s n m : ℕ}
    {μ : Measure (Matrix (Fin s) (Fin n) ℝ)} {ε δ : ℝ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ m ε δ) :
    Matrix.IsObliviousSubspaceEmbedding μ m ε δ := by
  rcases hμ with ⟨hprob, hε0, hε1, hδ0, hδ1, hsub⟩
  exact ⟨hprob, hε0, hε1, hδ0, hδ1, fun W hW ↦
    (hsub W hW).trans (measureReal_mono fun _ hS ↦ hS.to_isNormSubspaceEmbedding)⟩

/-- Any `Matrix.IsObliviousSubspaceEmbedding μ m ε δ` with `ε < 1 / 3` induces
`IsSquaredObliviousSubspaceEmbedding μ m (3 * ε) δ`. -/
theorem isSquaredObliviousSubspaceEmbedding_of_isObliviousSubspaceEmbedding {s n m : ℕ}
    {μ : Measure (Matrix (Fin s) (Fin n) ℝ)} {ε δ : ℝ}
    (hμ : Matrix.IsObliviousSubspaceEmbedding μ m ε δ) (hε : ε < 1 / 3) :
    IsSquaredObliviousSubspaceEmbedding μ m (3 * ε) δ := by
  have _ := hμ.isProbabilityMeasure
  exact ⟨hμ.isProbabilityMeasure, by linarith [hμ.eps_nonneg], by linarith,
    hμ.delta_nonneg, hμ.delta_le_one, fun W hW ↦
      (hμ.prob_subspace_ge hW).trans (measureReal_mono fun _ hS ↦
        hS.to_isSubspaceEmbedding_of_lt hε)⟩

private lemma exists_superset_subspace_finrank_eq {n m_dim : ℕ}
    (W' : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hle : Module.finrank ℝ W' ≤ m_dim) (hm : m_dim ≤ n) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)), W' ≤ W ∧ Module.finrank ℝ W = m_dim := by
  have hsum := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n) ▸
    Submodule.finrank_add_finrank_orthogonal W'
  have hdiff : m_dim - Module.finrank ℝ W' ≤ Module.finrank ℝ W'ᗮ := by omega
  let b := Module.finBasis ℝ W'ᗮ
  let v : Fin (m_dim - Module.finrank ℝ W') → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ (b (Fin.castLE hdiff j) : _)
  have hv_lin : LinearIndependent ℝ v :=
    (b.linearIndependent.comp (Fin.castLE hdiff) (Fin.castLE_injective hdiff)).map'
      W'ᗮ.subtype W'ᗮ.ker_subtype
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range v)
  have hdisj : W' ⊓ K = ⊥ := eq_bot_iff.mpr fun x ⟨hxW', hxK⟩ ↦ W'.orthogonal_disjoint.le_bot
    ⟨hxW', Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ (b _).2) hxK⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W' K
  rw [show Module.finrank ℝ K = m_dim - Module.finrank ℝ W' by
    rw [finrank_span_eq_card hv_lin, Fintype.card_fin], hdisj, finrank_bot, add_zero] at hsup
  exact ⟨W' ⊔ K, le_sup_left, by omega⟩

/-- Probabilistic Frobenius subspace-embedding transfer: under
`IsSquaredObliviousSubspaceEmbedding μ_S m_dim ε δ` (`m_dim ≤ n_dim`), any `R` with
`finrank(range R) ≤ m_dim` satisfies `(1 - ε) * ‖R‖_F^2 ≤ ‖S * R‖_F^2 ≤ (1 + ε) * ‖R‖_F^2` with
probability at least `1 - δ`. -/
theorem prob_frobenius_subspaceEmbedding_ge {s n_dim m_dim : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d] {μ_S : Measure (Matrix (Fin s) (Fin n_dim) ℝ)} {ε δ : ℝ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ_S m_dim ε δ) (hm : m_dim ≤ n_dim)
    (R : Matrix (Fin n_dim) d ℝ)
    (hR : Module.finrank ℝ (LinearMap.range R.toEuclideanLin) ≤ m_dim) :
    1 - δ ≤ μ_S.real {S : Matrix (Fin s) (Fin n_dim) ℝ |
      (1 - ε) * ‖R‖ ^ 2 ≤ ‖S * R‖ ^ 2 ∧ ‖S * R‖ ^ 2 ≤ (1 + ε) * ‖R‖ ^ 2} := by
  rcases hμ with ⟨_, _, _, _, _, hsub⟩
  obtain ⟨W, hW_le, hW_dim⟩ := exists_superset_subspace_finrank_eq _ hR hm
  exact (hsub W hW_dim).trans (measureReal_mono fun _ hS ↦
    frobenius_subspaceEmbedding_bounds hS hW_le)

/-- Companion probabilistic Frobenius transfer directly on canonical
`Matrix.IsObliviousSubspaceEmbedding μ_S m_dim ε δ` for all `ε ∈ [0, 1)`. -/
theorem prob_normFrobenius_obliviousSubspaceEmbedding_ge {s n_dim m_dim : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d] {μ_S : Measure (Matrix (Fin s) (Fin n_dim) ℝ)} {ε δ : ℝ}
    (hμ : Matrix.IsObliviousSubspaceEmbedding μ_S m_dim ε δ) (hm : m_dim ≤ n_dim)
    (R : Matrix (Fin n_dim) d ℝ)
    (hR : Module.finrank ℝ (LinearMap.range R.toEuclideanLin) ≤ m_dim) :
    1 - δ ≤ μ_S.real {S : Matrix (Fin s) (Fin n_dim) ℝ |
      (1 - ε) ^ 2 * ‖R‖ ^ 2 ≤ ‖S * R‖ ^ 2 ∧ ‖S * R‖ ^ 2 ≤ (1 + ε) ^ 2 * ‖R‖ ^ 2} := by
  have _ := hμ.isProbabilityMeasure
  obtain ⟨W, hW_le, hW_dim⟩ := exists_superset_subspace_finrank_eq _ hR hm
  exact (hμ.prob_subspace_ge hW_dim).trans (measureReal_mono fun _ hS ↦
    frobenius_normSubspaceEmbedding_bounds hS hW_le)

/-- Two-sided sketching distortion constant `γ = (1 - ε_A)^(-1/2) * (1 - ε_B)^(-1/2)`. -/
def twoSidedSketchGamma (ε_A ε_B : ℝ) : ℝ :=
  (1 - ε_A) ^ (-(1 / 2 : ℝ)) * (1 - ε_B) ^ (-(1 / 2 : ℝ))

/-- One-sided sketching distortion constant `γ = (1 - ε_A)^(-1/2)`. -/
def oneSidedSketchGamma (ε_A : ℝ) : ℝ :=
  (1 - ε_A) ^ (-(1 / 2 : ℝ))

/-- When `ε_A < 1` and `ε_B < 1`, `twoSidedSketchGamma ε_A ε_B` equals
`1 / (√(1 - ε_A) * √(1 - ε_B))` and satisfies `1 / γ^2 = (1 - ε_A) * (1 - ε_B)`. -/
theorem twoSidedSketchGamma_eq_inv_sqrt {ε_A ε_B : ℝ} (hA : ε_A < 1) (hB : ε_B < 1) :
    twoSidedSketchGamma ε_A ε_B = 1 / (Real.sqrt (1 - ε_A) * Real.sqrt (1 - ε_B)) ∧
      1 / (twoSidedSketchGamma ε_A ε_B) ^ 2 = (1 - ε_A) * (1 - ε_B) := by
  have h1A : 0 < 1 - ε_A := sub_pos.mpr hA
  have h1B : 0 < 1 - ε_B := sub_pos.mpr hB
  have hEq : twoSidedSketchGamma ε_A ε_B = 1 / (Real.sqrt (1 - ε_A) * Real.sqrt (1 - ε_B)) := by
    rw [twoSidedSketchGamma, Real.rpow_neg h1A.le, Real.rpow_neg h1B.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← mul_inv, one_div]
  refine ⟨hEq, ?_⟩
  rw [hEq, div_pow, one_pow, one_div_one_div, mul_pow, Real.sq_sqrt h1A.le, Real.sq_sqrt h1B.le]

private lemma frobenius_norm_transpose {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖Mᵀ‖ = ‖M‖ := by
  simp only [frobenius_norm_def, Matrix.transpose_apply]; rw [Finset.sum_comm]

private lemma range_mul_toEuclideanLin_le {m d k : Type*} [Fintype d] [Fintype k]
    [DecidableEq d] [DecidableEq k] (K : Matrix m d ℝ) (M : Matrix d k ℝ) :
    LinearMap.range (K * M).toEuclideanLin ≤ LinearMap.range K.toEuclideanLin := by
  change LinearMap.range (Matrix.toLpLin 2 2 (K * M)) ≤ LinearMap.range (Matrix.toLpLin 2 2 K)
  rw [Matrix.toLpLin_mul 2 2 2 K M]
  exact LinearMap.range_comp_le_range _ _

/-- Deterministic two-sided sketching residual bound: if `S_A.IsSubspaceEmbedding V_A ε_A` on
`range(K_l) ≤ V_A` and `S_B.IsSubspaceEmbedding V_B ε_B` on `range(K_r) ≤ V_B`, then both squared
inequalities and `‖K_l * ρ * K_rᵀ‖_F ≤ γ * ‖S_A * (K_l * ρ * K_rᵀ) * S_Bᵀ‖_F` hold. -/
theorem twoSided_sketching_residual_bound {s_A s_B m n d_l d_r : Type*}
    [Fintype s_A] [Fintype s_B] [Fintype m] [Fintype n] [Fintype d_l] [Fintype d_r]
    [DecidableEq m] [DecidableEq n] [DecidableEq d_l] [DecidableEq d_r]
    {S_A : Matrix s_A m ℝ} {V_A : Submodule ℝ (EuclideanSpace ℝ m)} {ε_A : ℝ}
    {S_B : Matrix s_B n ℝ} {V_B : Submodule ℝ (EuclideanSpace ℝ n)} {ε_B : ℝ}
    (hSA : S_A.IsSubspaceEmbedding V_A ε_A) (hSB : S_B.IsSubspaceEmbedding V_B ε_B)
    {K_l : Matrix m d_l ℝ} (hKl : LinearMap.range K_l.toEuclideanLin ≤ V_A)
    (ρ : Matrix d_l d_r ℝ)
    {K_r : Matrix n d_r ℝ} (hKr : LinearMap.range K_r.toEuclideanLin ≤ V_B) :
    (1 - ε_A) * ‖K_l * ρ * K_rᵀ * S_Bᵀ‖ ^ 2 ≤ ‖S_A * (K_l * ρ * K_rᵀ) * S_Bᵀ‖ ^ 2 ∧
      (1 - ε_A) * (1 - ε_B) * ‖K_l * ρ * K_rᵀ‖ ^ 2 ≤ ‖S_A * (K_l * ρ * K_rᵀ) * S_Bᵀ‖ ^ 2 ∧
      ‖K_l * ρ * K_rᵀ‖ ≤
        twoSidedSketchGamma ε_A ε_B * ‖S_A * (K_l * ρ * K_rᵀ) * S_Bᵀ‖ := by
  classical
  have h1 : (1 - ε_A) * ‖K_l * ρ * K_rᵀ * S_Bᵀ‖ ^ 2 ≤ ‖S_A * (K_l * ρ * K_rᵀ) * S_Bᵀ‖ ^ 2 := by
    simpa only [Matrix.mul_assoc] using (frobenius_subspaceEmbedding_bounds hSA
      ((range_mul_toEuclideanLin_le K_l (ρ * K_rᵀ * S_Bᵀ)).trans hKl)).1
  have h2_right : (1 - ε_B) * ‖K_l * ρ * K_rᵀ‖ ^ 2 ≤ ‖K_l * ρ * K_rᵀ * S_Bᵀ‖ ^ 2 := by
    have hB := (frobenius_subspaceEmbedding_bounds hSB
      ((range_mul_toEuclideanLin_le K_r (ρᵀ * K_lᵀ)).trans hKr)).1
    have htr1 : ‖K_r * (ρᵀ * K_lᵀ)‖ = ‖K_l * ρ * K_rᵀ‖ := by
      rw [← frobenius_norm_transpose (K_l * ρ * K_rᵀ)]
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    have htr2 : ‖S_B * (K_r * (ρᵀ * K_lᵀ))‖ = ‖K_l * ρ * K_rᵀ * S_Bᵀ‖ := by
      rw [← frobenius_norm_transpose (K_l * ρ * K_rᵀ * S_Bᵀ)]
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rwa [htr1, htr2] at hB
  have h2 : (1 - ε_A) * (1 - ε_B) * ‖K_l * ρ * K_rᵀ‖ ^ 2 ≤
      ‖S_A * (K_l * ρ * K_rᵀ) * S_Bᵀ‖ ^ 2 :=
    (mul_assoc (1 - ε_A) (1 - ε_B) _ ▸
      mul_le_mul_of_nonneg_left h2_right hSA.one_sub_pos.le).trans h1
  obtain ⟨hγ_eq, hγ_inv⟩ := twoSidedSketchGamma_eq_inv_sqrt hSA.lt_one hSB.lt_one
  have hγ_pos : 0 < twoSidedSketchGamma ε_A ε_B := hγ_eq ▸ one_div_pos.mpr
    (mul_pos (Real.sqrt_pos.mpr hSA.one_sub_pos) (Real.sqrt_pos.mpr hSB.one_sub_pos))
  refine ⟨h1, h2, ?_⟩
  rw [← hγ_inv] at h2
  have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg (twoSidedSketchGamma ε_A ε_B))
  rw [← mul_assoc, mul_one_div_cancel (pow_ne_zero 2 hγ_pos.ne'), one_mul, ← mul_pow] at hmul
  nlinarith [norm_nonneg (K_l * ρ * K_rᵀ),
    mul_nonneg hγ_pos.le (norm_nonneg (S_A * (K_l * ρ * K_rᵀ) * S_Bᵀ))]

/-- Probabilistic two-sided sketching residual bound on an independent product law `μ_A.prod μ_B`:
`‖K_l * ρ * K_rᵀ‖_F ≤ γ * ‖S_A * (K_l * ρ * K_rᵀ) * S_Bᵀ‖_F` holds with probability at least
`(1 - δ_A) * (1 - δ_B)`. -/
theorem prob_twoSided_sketching_residual_ge {s_A n_A m_A s_B n_B m_B : ℕ}
    {d_l d_r : Type*} [Fintype d_l] [Fintype d_r] [DecidableEq d_l] [DecidableEq d_r]
    {μ_A : Measure (Matrix (Fin s_A) (Fin n_A) ℝ)} {ε_A δ_A : ℝ}
    {μ_B : Measure (Matrix (Fin s_B) (Fin n_B) ℝ)} {ε_B δ_B : ℝ}
    (hμA : IsSquaredObliviousSubspaceEmbedding μ_A m_A ε_A δ_A) (hmA : m_A ≤ n_A)
    (hμB : IsSquaredObliviousSubspaceEmbedding μ_B m_B ε_B δ_B) (hmB : m_B ≤ n_B)
    {K_l : Matrix (Fin n_A) d_l ℝ}
    (hKl : Module.finrank ℝ (LinearMap.range K_l.toEuclideanLin) ≤ m_A)
    (ρ : Matrix d_l d_r ℝ)
    {K_r : Matrix (Fin n_B) d_r ℝ}
    (hKr : Module.finrank ℝ (LinearMap.range K_r.toEuclideanLin) ≤ m_B) :
    (1 - δ_A) * (1 - δ_B) ≤
      (μ_A.prod μ_B).real {p : Matrix (Fin s_A) (Fin n_A) ℝ × Matrix (Fin s_B) (Fin n_B) ℝ |
        ‖K_l * ρ * K_rᵀ‖ ≤
          twoSidedSketchGamma ε_A ε_B * ‖p.1 * (K_l * ρ * K_rᵀ) * p.2ᵀ‖} := by
  rcases hμA with ⟨_, _, _, _, hδA1, hsubA⟩; rcases hμB with ⟨_, _, _, _, _, hsubB⟩
  obtain ⟨W_A, hWA_le, hWA_dim⟩ := exists_superset_subspace_finrank_eq _ hKl hmA
  obtain ⟨W_B, hWB_le, hWB_dim⟩ := exists_superset_subspace_finrank_eq _ hKr hmB
  have hprod : (1 - δ_A) * (1 - δ_B) ≤ (μ_A.prod μ_B).real
      ({S_A | S_A.IsSubspaceEmbedding W_A ε_A} ×ˢ {S_B | S_B.IsSubspaceEmbedding W_B ε_B}) := by
    rw [measureReal_prod_prod]
    exact mul_le_mul (hsubA W_A hWA_dim) (hsubB W_B hWB_dim) (by linarith) measureReal_nonneg
  exact hprod.trans (measureReal_mono fun ⟨_, _⟩ ⟨hSA, hSB⟩ ↦
    (twoSided_sketching_residual_bound hSA hSB hWA_le ρ hWB_le).2.2)

/-- Deterministic one-sided left sketching residual bound:
`(1 - ε_A) * ‖K_l * ρ‖_F^2 ≤ ‖S_A * (K_l * ρ)‖_F^2` and
`‖K_l * ρ‖_F ≤ (1 - ε_A)^(-1/2) * ‖S_A * (K_l * ρ)‖_F`. -/
theorem oneSided_sketching_residual_bound {s_A m n d_l : Type*}
    [Fintype s_A] [Fintype m] [Fintype n] [Fintype d_l] [DecidableEq m] [DecidableEq d_l]
    {S_A : Matrix s_A m ℝ} {V_A : Submodule ℝ (EuclideanSpace ℝ m)} {ε_A : ℝ}
    (hSA : S_A.IsSubspaceEmbedding V_A ε_A)
    {K_l : Matrix m d_l ℝ} (hKl : LinearMap.range K_l.toEuclideanLin ≤ V_A)
    (ρ : Matrix d_l n ℝ) :
    (1 - ε_A) * ‖K_l * ρ‖ ^ 2 ≤ ‖S_A * (K_l * ρ)‖ ^ 2 ∧
      ‖K_l * ρ‖ ≤ oneSidedSketchGamma ε_A * ‖S_A * (K_l * ρ)‖ := by
  classical
  have h1 := (frobenius_subspaceEmbedding_bounds hSA
    ((range_mul_toEuclideanLin_le K_l ρ).trans hKl)).1
  have h1A : 0 < 1 - ε_A := hSA.one_sub_pos
  have hγ_eq : oneSidedSketchGamma ε_A = 1 / Real.sqrt (1 - ε_A) := by
    rw [oneSidedSketchGamma, Real.rpow_neg h1A.le, ← Real.sqrt_eq_rpow, one_div]
  have hγ_pos : 0 < oneSidedSketchGamma ε_A := hγ_eq ▸ one_div_pos.mpr (Real.sqrt_pos.mpr h1A)
  have hγ_sq : (oneSidedSketchGamma ε_A) ^ 2 * (1 - ε_A) = 1 := by
    rw [hγ_eq, div_pow, one_pow, Real.sq_sqrt h1A.le, one_div_mul_cancel h1A.ne']
  refine ⟨h1, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg (oneSidedSketchGamma ε_A))
  rw [← mul_assoc, hγ_sq, one_mul, ← mul_pow] at hmul
  nlinarith [norm_nonneg (K_l * ρ), mul_nonneg hγ_pos.le (norm_nonneg (S_A * (K_l * ρ)))]

/-- Probabilistic one-sided left sketching residual bound holding with probability at least
`1 - δ_A`. -/
theorem prob_oneSided_sketching_residual_ge {s_A n_A m_A : ℕ} {n d_l : Type*}
    [Fintype n] [Fintype d_l] [DecidableEq d_l]
    {μ_A : Measure (Matrix (Fin s_A) (Fin n_A) ℝ)} {ε_A δ_A : ℝ}
    (hμA : IsSquaredObliviousSubspaceEmbedding μ_A m_A ε_A δ_A) (hmA : m_A ≤ n_A)
    {K_l : Matrix (Fin n_A) d_l ℝ}
    (hKl : Module.finrank ℝ (LinearMap.range K_l.toEuclideanLin) ≤ m_A) (ρ : Matrix d_l n ℝ) :
    1 - δ_A ≤ μ_A.real {S_A : Matrix (Fin s_A) (Fin n_A) ℝ |
      (1 - ε_A) * ‖K_l * ρ‖ ^ 2 ≤ ‖S_A * (K_l * ρ)‖ ^ 2 ∧
        ‖K_l * ρ‖ ≤ oneSidedSketchGamma ε_A * ‖S_A * (K_l * ρ)‖} := by
  rcases hμA with ⟨_, _, _, _, _, hsubA⟩
  obtain ⟨W_A, hWA_le, hWA_dim⟩ := exists_superset_subspace_finrank_eq _ hKl hmA
  exact (hsubA W_A hWA_dim).trans (measureReal_mono fun _ hSA ↦
    oneSided_sketching_residual_bound hSA hWA_le ρ)

/-- Row-sampling matrix `P ∈ ℝ^{s × n}` whose `i`-th row is `e_{f i}ᵀ`. -/
def rowSampleMatrix {s n : ℕ} (f : Fin s → Fin n) : Matrix (Fin s) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j = f i then 1 else 0

@[simp] theorem rowSampleMatrix_apply {s n : ℕ} (f : Fin s → Fin n) (i : Fin s) (j : Fin n) :
    rowSampleMatrix f i j = if j = f i then 1 else 0 := by rfl

/-- RSTT sketching matrix `S = c * P * C * D` using `rowSampleMatrix f`, `Matrix.dctTwoMatrix n`,
and `Matrix.diagonal σ`. -/
def rsttSketchMatrix {s n : ℕ} (c : ℝ) (f : Fin s → Fin n) (σ : Fin n → ℝ) :
    Matrix (Fin s) (Fin n) ℝ :=
  c • (rowSampleMatrix f * Matrix.dctTwoMatrix n * Matrix.diagonal σ)

theorem rsttSketchMatrix_def {s n : ℕ} (c : ℝ) (f : Fin s → Fin n) (σ : Fin n → ℝ) :
    rsttSketchMatrix c f σ =
      c • (rowSampleMatrix f * Matrix.dctTwoMatrix n * Matrix.diagonal σ) := by rfl

/-- For injective row sampling `f`, `rowSampleMatrix f` has orthonormal rows: `P * Pᵀ = I_s`. -/
theorem rowSampleMatrix_mul_transpose_of_injective {s n : ℕ} {f : Fin s → Fin n}
    (hf : Function.Injective f) : rowSampleMatrix f * (rowSampleMatrix f)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rowSampleMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (f i) (fun _ _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [hf.eq_iff]

/-- For injective `f` and diagonal sign entries `σ i ^ 2 = 1`, `S * Sᵀ = c^2 • I_s`. -/
theorem rsttSketchMatrix_mul_transpose {s n : ℕ} (c : ℝ) {f : Fin s → Fin n} {σ : Fin n → ℝ}
    (hf : Function.Injective f) (hσ : ∀ i, σ i ^ 2 = 1) :
    rsttSketchMatrix c f σ * (rsttSketchMatrix c f σ)ᵀ = (c ^ 2) • 1 := by
  have hD : Matrix.diagonal σ * (Matrix.diagonal σ)ᵀ = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases h : i = j
    · subst h; simpa [sq] using hσ i
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  calc rsttSketchMatrix c f σ * (rsttSketchMatrix c f σ)ᵀ
      = (c ^ 2) • (rowSampleMatrix f * Matrix.dctTwoMatrix n *
          (Matrix.diagonal σ * (Matrix.diagonal σ)ᵀ) *
          (Matrix.dctTwoMatrix n)ᵀ * (rowSampleMatrix f)ᵀ) := by
        simp only [rsttSketchMatrix, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, sq, transpose_mul, Matrix.mul_assoc]
    _ = (c ^ 2) • 1 := by
        rw [hD, Matrix.mul_one, Matrix.mul_assoc (rowSampleMatrix f),
          Matrix.dctTwoMatrix_mul_transpose, Matrix.mul_one,
          rowSampleMatrix_mul_transpose_of_injective hf]

private lemma norm_sq_rsttSketchMatrix_eq {s n : ℕ} (c : ℝ) (f : Fin s → Fin n) (σ : Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖(rsttSketchMatrix c f σ).toEuclideanLin v‖ ^ 2 = c ^ 2 * ∑ i : Fin s,
      ((Matrix.dctTwoMatrix n *ᵥ (Matrix.diagonal σ *ᵥ v.ofLp)) (f i)) ^ 2 := by
  set w := Matrix.dctTwoMatrix n *ᵥ (Matrix.diagonal σ *ᵥ v.ofLp)
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : ((rsttSketchMatrix c f σ).toEuclideanLin v).ofLp i = c * w (f i) := by
    simp only [rsttSketchMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec, w]
    congr 1; simp only [Matrix.mulVec, dotProduct, rowSampleMatrix_apply]
    rw [Finset.sum_eq_single (f i)]
    · simp
    · intro _ _ hk; simp [hk]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hi, Real.norm_eq_abs, sq_abs, mul_pow]

private lemma sum_sq_dctTwo_diag_mulVec {n : ℕ} {σ : Fin n → ℝ} (hσ : ∀ i, σ i ^ 2 = 1)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, ((Matrix.dctTwoMatrix n *ᵥ (Matrix.diagonal σ *ᵥ v.ofLp)) j) ^ 2 = ‖v‖ ^ 2 := by
  set u := Matrix.diagonal σ *ᵥ v.ofLp
  rw [show ∑ j : Fin n, ((Matrix.dctTwoMatrix n *ᵥ u) j) ^ 2 =
      (Matrix.dctTwoMatrix n *ᵥ u) ⬝ᵥ (Matrix.dctTwoMatrix n *ᵥ u) by simp [dotProduct, sq],
    Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    Matrix.dctTwoMatrix_transpose_mul_self, Matrix.vecMul_one, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [u]; rw [Matrix.mulVec_diagonal σ v.ofLp j, Real.norm_eq_abs, sq_abs]
  nlinarith [hσ j]

/-- For injective `f` and `σ i ^ 2 = 1`, `‖S v‖^2 ≤ c^2 * ‖v‖^2` for every `v ∈ ℝ^n`. -/
theorem norm_sq_rsttSketchMatrix_mulVec_le {s n : ℕ} (c : ℝ) {f : Fin s → Fin n}
    {σ : Fin n → ℝ} (hf : Function.Injective f) (hσ : ∀ i, σ i ^ 2 = 1)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖(rsttSketchMatrix c f σ).toEuclideanLin v‖ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_rsttSketchMatrix_eq, ← sum_sq_dctTwo_diag_mulVec hσ v]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
  let g : Fin n → ℝ := fun j ↦ ((Matrix.dctTwoMatrix n *ᵥ (Matrix.diagonal σ *ᵥ v.ofLp)) j) ^ 2
  exact (Finset.sum_image fun _ _ _ _ h ↦ hf h).symm.trans_le
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)

/-- Exact second-moment sum of the RSTT sketch over all `n^s * 2^n` uniform i.i.d. row samples
`f : Fin s → Fin n` and Rademacher signs `σ : Fin n → Bool`. -/
theorem rsttSketchMatrix_sum_norm_sq {s n : ℕ} (hn : 0 < n) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑ f : Fin s → Fin n, ∑ σ : Fin n → Bool,
        ‖(rsttSketchMatrix c f (fun i ↦ if σ i then (1 : ℝ) else -1)).toEuclideanLin v‖ ^ 2 =
      ((n : ℝ) ^ s * (2 : ℝ) ^ n) * (c ^ 2 * ((s : ℝ) / n)) * ‖v‖ ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_comm]
  have hinner : ∀ σ : Fin n → Bool, ∑ f : Fin s → Fin n,
      ‖(rsttSketchMatrix c f (fun i ↦ if σ i then (1 : ℝ) else -1)).toEuclideanLin v‖ ^ 2 =
      (n : ℝ) ^ s * (c ^ 2 * ((s : ℝ) / n)) * ‖v‖ ^ 2 := fun σ ↦ by
    set σ' : Fin n → ℝ := fun i ↦ if σ i then (1 : ℝ) else -1
    have hσ' : ∀ i, σ' i ^ 2 = 1 := fun i ↦ by cases σ i <;> norm_num [σ']
    simp_rw [norm_sq_rsttSketchMatrix_eq c _ σ' v, ← Finset.mul_sum]; rw [Finset.sum_comm]
    set w := Matrix.dctTwoMatrix n *ᵥ (Matrix.diagonal σ' *ᵥ v.ofLp)
    have hcoord : ∀ a : Fin s, ∑ f : Fin s → Fin n, (w (f a)) ^ 2 =
        (n : ℝ) ^ (s - 1) * ‖v‖ ^ 2 := fun a ↦ by
      rw [← sum_sq_dctTwo_diag_mulVec hσ' v]
      have hcard : Fintype.card {j : Fin s // j ≠ a} = s - 1 := by simp [Fintype.card_subtype_compl]
      calc ∑ f : Fin s → Fin n, (w (f a)) ^ 2
          = ∑ p : Fin n × ({j : Fin s // j ≠ a} → Fin n), (w p.1) ^ 2 :=
            Fintype.sum_equiv (Equiv.piSplitAt a (fun _ : Fin s ↦ Fin n)) _ _ fun _ ↦ rfl
        _ = ∑ r : Fin n, ∑ _ : {j : Fin s // j ≠ a} → Fin n, (w r) ^ 2 := Fintype.sum_prod_type _
        _ = (n : ℝ) ^ (s - 1) * ∑ r : Fin n, (w r) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              hcard, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
    simp_rw [hcoord]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases s with _ | s'
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]; field_simp
  simp_rw [hinner]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring

/-- For any subspace `V ⊆ ℝ^n` and distortion `ε`, `{S | S.IsSubspaceEmbedding V ε}` is closed. -/
theorem isClosed_setOf_isSubspaceEmbedding {s n : Type*} [Fintype s] [Fintype n] [DecidableEq n]
    (V : Submodule ℝ (EuclideanSpace ℝ n)) (ε : ℝ) :
    IsClosed {S : Matrix s n ℝ | S.IsSubspaceEmbedding V ε} := by
  by_cases hε : 0 ≤ ε ∧ ε < 1
  · rw [show {S : Matrix s n ℝ | S.IsSubspaceEmbedding V ε} =
        ⋂ y ∈ (V : Set (EuclideanSpace ℝ n)),
          ({S : Matrix s n ℝ | (1 - ε) * ‖y‖ ^ 2 ≤ ‖S.toEuclideanLin y‖ ^ 2} ∩
            {S : Matrix s n ℝ | ‖S.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2}) from by
      ext S; simp [Matrix.isSubspaceEmbedding_iff, hε.1, hε.2]]
    refine isClosed_biInter fun y _ ↦ ?_
    let L : Matrix s n ℝ →ₗ[ℝ] EuclideanSpace ℝ s :=
      ⟨⟨fun S ↦ S.toEuclideanLin y, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
    have hcont : Continuous fun S : Matrix s n ℝ ↦ ‖S.toEuclideanLin y‖ ^ 2 :=
      ((LinearMap.continuous_of_finiteDimensional L).norm).pow 2
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  · rw [show {S : Matrix s n ℝ | S.IsSubspaceEmbedding V ε} = ∅ from by
      ext S; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hS ↦ hε ⟨hS.nonneg, hS.lt_one⟩]
    exact isClosed_empty

/-- For any subspace `V ⊆ ℝ^n` and `ε`, `{S | S.IsSubspaceEmbedding V ε}` is Borel measurable. -/
theorem measurableSet_setOf_isSubspaceEmbedding {s n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    MeasurableSet {S : Matrix (Fin s) (Fin n) ℝ | S.IsSubspaceEmbedding V ε} :=
  (isClosed_setOf_isSubspaceEmbedding V ε).measurableSet

/-- Fixed-sketches two-sided probabilistic residual bound for any sequence of low-rank iterates
`(X_l, τ, X_r)` with factor column counts `maxrank`: fixing `(S_A, S_B) ~ μ_A.prod μ_B` preserves
each individual residual `R k` with probability at least `(1 - δ_A) * (1 - δ_B)`, and preserves
all `k < K` simultaneously with probability at least `1 - K * (1 - (1 - δ_A) * (1 - δ_B))`. -/
theorem prob_twoSided_sketching_fixed_sketches {s_A n_A s_B n_B p q maxrank : ℕ}
    {μ_A : Measure (Matrix (Fin s_A) (Fin n_A) ℝ)} {ε_A δ_A : ℝ}
    {μ_B : Measure (Matrix (Fin s_B) (Fin n_B) ℝ)} {ε_B δ_B : ℝ}
    (hμA : IsSquaredObliviousSubspaceEmbedding μ_A (p * maxrank + q) ε_A δ_A)
    (hmA : p * maxrank + q ≤ n_A)
    (hμB : IsSquaredObliviousSubspaceEmbedding μ_B (p * maxrank + q) ε_B δ_B)
    (hmB : p * maxrank + q ≤ n_B)
    (A : Fin p → Matrix (Fin n_A) (Fin n_A) ℝ) (B : Fin p → Matrix (Fin n_B) (Fin n_B) ℝ)
    (C : Matrix (Fin n_A) (Fin q) ℝ) (D : Matrix (Fin n_B) (Fin q) ℝ)
    (X_l : ℕ → Matrix (Fin n_A) (Fin maxrank) ℝ) (τ : ℕ → Matrix (Fin maxrank) (Fin maxrank) ℝ)
    (X_r : ℕ → Matrix (Fin n_B) (Fin maxrank) ℝ) :
    let R := fun k ↦ matrixResidual A B C D (X_l k * τ k * (X_r k)ᵀ)
    (∀ k : ℕ, (1 - δ_A) * (1 - δ_B) ≤
      (μ_A.prod μ_B).real {pair : Matrix (Fin s_A) (Fin n_A) ℝ × Matrix (Fin s_B) (Fin n_B) ℝ |
        (1 - ε_A) * (1 - ε_B) * ‖R k‖ ^ 2 ≤ ‖pair.1 * R k * pair.2ᵀ‖ ^ 2 ∧
        ‖R k‖ ≤ twoSidedSketchGamma ε_A ε_B * ‖pair.1 * R k * pair.2ᵀ‖}) ∧
    (∀ K : ℕ, 1 - (K : ℝ) * (1 - (1 - δ_A) * (1 - δ_B)) ≤
      (μ_A.prod μ_B).real {pair : Matrix (Fin s_A) (Fin n_A) ℝ × Matrix (Fin s_B) (Fin n_B) ℝ |
        ∀ k : Fin K, ‖R k‖ ≤ twoSidedSketchGamma ε_A ε_B * ‖pair.1 * R k * pair.2ᵀ‖}) := by
  intro R; rcases hμA with ⟨_, _, _, _, hδA1, hsubA⟩; rcases hμB with ⟨_, _, _, _, _, hsubB⟩
  have hrank : ∀ {m_dim : ℕ} (M : Matrix (Fin m_dim) (Fin q ⊕ (Fin p × Fin maxrank)) ℝ),
      Module.finrank ℝ (LinearMap.range M.toEuclideanLin) ≤ p * maxrank + q := fun M ↦
    (LinearMap.finrank_range_le _).trans <| by
      rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin, add_comm]
  have hstep : ∀ k : ℕ, ∃ E : Set (Matrix (Fin s_A) (Fin n_A) ℝ × Matrix (Fin s_B) (Fin n_B) ℝ),
      MeasurableSet E ∧ (1 - δ_A) * (1 - δ_B) ≤ (μ_A.prod μ_B).real E ∧
      ∀ pair ∈ E, (1 - ε_A) * (1 - ε_B) * ‖R k‖ ^ 2 ≤ ‖pair.1 * R k * pair.2ᵀ‖ ^ 2 ∧
        ‖R k‖ ≤ twoSidedSketchGamma ε_A ε_B * ‖pair.1 * R k * pair.2ᵀ‖ := fun k ↦ by
    obtain ⟨W_A, hWA_le, hWA_dim⟩ := exists_superset_subspace_finrank_eq _ (hrank _) hmA
    obtain ⟨W_B, hWB_le, hWB_dim⟩ := exists_superset_subspace_finrank_eq _ (hrank _) hmB
    refine ⟨{S_A | S_A.IsSubspaceEmbedding W_A ε_A} ×ˢ {S_B | S_B.IsSubspaceEmbedding W_B ε_B},
      (measurableSet_setOf_isSubspaceEmbedding W_A ε_A).prod
        (measurableSet_setOf_isSubspaceEmbedding W_B ε_B), ?_, fun ⟨_, _⟩ ⟨hSA, hSB⟩ ↦ ?_⟩
    · rw [measureReal_prod_prod]
      exact mul_le_mul (hsubA W_A hWA_dim) (hsubB W_B hWB_dim) (by linarith) measureReal_nonneg
    · rw [show R k = residualLeftFactor A C (X_l k) *
        residualCoreMatrix (Fin q) (Fin p) (τ k) * (residualRightFactor B D (X_r k))ᵀ from
        matrixResidual_factored_eq A B C D (X_l k) (τ k) (X_r k)]
      exact (twoSided_sketching_residual_bound hSA hSB hWA_le _ hWB_le).2
  choose E hE_meas hE_prob hE_bound using hstep
  refine ⟨fun k ↦ (hE_prob k).trans (measureReal_mono fun p hp ↦ hE_bound k p hp), fun K ↦ ?_⟩
  let G := ⋂ k : Fin K, E k
  have hcompl : (μ_A.prod μ_B).real Gᶜ ≤ (K : ℝ) * (1 - (1 - δ_A) * (1 - δ_B)) := by
    rw [show Gᶜ = ⋃ k : Fin K, (E k)ᶜ from Set.compl_iInter _]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ k : Fin K, (μ_A.prod μ_B).real (E k)ᶜ
        ≤ ∑ _k : Fin K, (1 - (1 - δ_A) * (1 - δ_B)) := Finset.sum_le_sum fun k _ ↦ by
          rw [probReal_compl_eq_one_sub (hE_meas k)]; linarith [hE_prob k]
      _ = (K : ℝ) * (1 - (1 - δ_A) * (1 - δ_B)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 := probReal_compl_eq_one_sub (μ := μ_A.prod μ_B) (s := G)
    (MeasurableSet.iInter fun k ↦ hE_meas k)
  have hG : 1 - (K : ℝ) * (1 - (1 - δ_A) * (1 - δ_B)) ≤ (μ_A.prod μ_B).real G := by linarith
  exact hG.trans (measureReal_mono fun pair hp k ↦ (hE_bound k pair (Set.mem_iInter.mp hp k)).2)

private noncomputable def wS0 : Matrix (Fin 2) (Fin 3) ℝ :=
  Real.sqrt (3 / 2) • Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
    if i.1 + 1 = j.1 then 1 else 0

private noncomputable def wS1 : Matrix (Fin 2) (Fin 3) ℝ :=
  Real.sqrt (3 / 2) • Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then 1 else 0

private noncomputable def wS2 : Matrix (Fin 2) (Fin 3) ℝ :=
  Real.sqrt (3 / 2) • Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
    if i.1 = j.1 then 1 else 0

private noncomputable def wSLaw : Measure (Matrix (Fin 2) (Fin 3) ℝ) :=
  (3 : ENNReal)⁻¹ • (Measure.dirac wS0 + Measure.dirac wS1 + Measure.dirac wS2)

private lemma wSLaw_isProb : IsProbabilityMeasure wSLaw := by
  refine ⟨?_⟩
  simp only [wSLaw, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [show (1 : ENNReal) + 1 + 1 = 3 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma wS0_norm_sq (y : EuclideanSpace ℝ (Fin 3)) :
    ‖wS0.toEuclideanLin y‖ ^ 2 = (3 / 2) * (y 1 ^ 2 + y 2 ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ i : Fin 2, ‖(Matrix.toLpLin 2 2 wS0 y) i‖ ^ 2 = _
  simp only [Fin.sum_univ_two, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, wS0, Matrix.smul_apply, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  norm_num
  simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private lemma wS1_norm_sq (y : EuclideanSpace ℝ (Fin 3)) :
    ‖wS1.toEuclideanLin y‖ ^ 2 = (3 / 2) * (y 0 ^ 2 + y 2 ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ i : Fin 2, ‖(Matrix.toLpLin 2 2 wS1 y) i‖ ^ 2 = _
  simp only [Fin.sum_univ_two, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, wS1, Matrix.smul_apply, Matrix.of_apply,
    Fin.isValue, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  norm_num
  simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private lemma wS2_norm_sq (y : EuclideanSpace ℝ (Fin 3)) :
    ‖wS2.toEuclideanLin y‖ ^ 2 = (3 / 2) * (y 0 ^ 2 + y 1 ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ i : Fin 2, ‖(Matrix.toLpLin 2 2 wS2 y) i‖ ^ 2 = _
  simp only [Fin.sum_univ_two, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, wS2, Matrix.smul_apply, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  norm_num
  simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private lemma coord_sq_le_two_thirds_of_orth {a b c u v w : ℝ}
    (ha : 1 / 3 ≤ a ^ 2) (hsum : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (horth : u * a + v * b + w * c = 0) :
    u ^ 2 ≤ (2 / 3) * (u ^ 2 + v ^ 2 + w ^ 2) := by
  have hcs : (v * b + w * c) ^ 2 ≤ (v ^ 2 + w ^ 2) * (b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (v * c - w * b)]
  have heq : (u * a) ^ 2 = (v * b + w * c) ^ 2 := by
    rw [show u * a = -(v * b + w * c) by linarith, neg_sq]
  have hbc : b ^ 2 + c ^ 2 = 1 - a ^ 2 := by linarith
  have hbd : u ^ 2 * a ^ 2 ≤ (v ^ 2 + w ^ 2) * (1 - a ^ 2) := by
    calc u ^ 2 * a ^ 2 = (u * a) ^ 2 := by ring
      _ = (v * b + w * c) ^ 2 := heq
      _ ≤ (v ^ 2 + w ^ 2) * (b ^ 2 + c ^ 2) := hcs
      _ = (v ^ 2 + w ^ 2) * (1 - a ^ 2) := by rw [hbc]
  have h1 : (u ^ 2 + v ^ 2 + w ^ 2) * a ^ 2 ≤ v ^ 2 + w ^ 2 := by linarith
  have h2 : u ^ 2 ≤ (u ^ 2 + v ^ 2 + w ^ 2) * (1 - a ^ 2) := by linarith
  have ha2 : 1 - a ^ 2 ≤ 2 / 3 := by linarith
  calc u ^ 2 ≤ (u ^ 2 + v ^ 2 + w ^ 2) * (1 - a ^ 2) := h2
    _ ≤ (u ^ 2 + v ^ 2 + w ^ 2) * (2 / 3) := mul_le_mul_of_nonneg_left ha2 (by positivity)
    _ = (2 / 3) * (u ^ 2 + v ^ 2 + w ^ 2) := mul_comm _ _

private lemma wSLaw_isSquaredOSE_two :
    IsSquaredObliviousSubspaceEmbedding wSLaw 2 (1 / 2) (2 / 3) := by
  have : IsProbabilityMeasure wSLaw := wSLaw_isProb
  refine ⟨wSLaw_isProb, by norm_num, by norm_num, by norm_num, by norm_num, fun V hV ↦ ?_⟩
  have hsum := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3) ▸
    Submodule.finrank_add_finrank_orthogonal V
  have horth : Module.finrank ℝ Vᗮ = 1 := by omega
  have hnt : Nontrivial Vᗮ := Module.nontrivial_of_finrank_pos (horth ▸ Nat.zero_lt_one)
  obtain ⟨w, hw_ne⟩ := exists_ne (0 : Vᗮ)
  have hw0 : (w : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h ↦ hw_ne (Subtype.ext h)
  let ν : EuclideanSpace ℝ (Fin 3) :=
    ‖(w : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (w : EuclideanSpace ℝ (Fin 3))
  have hν_norm : ‖ν‖ ^ 2 = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0), one_pow]
  have hν_sq : ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq ν
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h
    linarith
  have hν_orth : ∀ y ∈ V, y 0 * ν 0 + y 1 * ν 1 + y 2 * ν 2 = 0 := fun y hy ↦ by
    have hw_orth : ⟪(y : EuclideanSpace ℝ (Fin 3)), (w : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal V _).mp w.2 y hy
    have h0 : ⟪(y : EuclideanSpace ℝ (Fin 3)), ν⟫_ℝ = 0 := by
      rw [inner_smul_right, hw_orth, mul_zero]
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      mul_comm] using h0
  let E : Set (Matrix (Fin 2) (Fin 3) ℝ) := {S | S.IsSubspaceEmbedding V (1 / 2)}
  have hmeas : MeasurableSet E := measurableSet_setOf_isSubspaceEmbedding (s := 2) V (1 / 2 : ℝ)
  have hdirac_ge : ∀ S ∈ E, S = wS0 ∨ S = wS1 ∨ S = wS2 → 1 - (2 / 3 : ℝ) ≤ wSLaw.real E := by
    intro S hS hEq
    have hterm : (3 : ENNReal)⁻¹ * 1 ≤
        (3 : ENNReal)⁻¹ * (Measure.dirac wS0 E + Measure.dirac wS1 E + Measure.dirac wS2 E) := by
      refine mul_le_mul_right ?_ _
      simp only [Measure.dirac_apply' _ hmeas]
      rcases hEq with rfl | rfl | rfl
      · simp only [Set.indicator_of_mem hS]; exact le_self_add.trans le_self_add
      · simp only [Set.indicator_of_mem hS]; exact le_add_self.trans le_self_add
      · simp only [Set.indicator_of_mem hS]; exact le_add_self
    have hE : (3 : ENNReal)⁻¹ ≤ wSLaw E := by
      simpa [wSLaw, smul_apply, add_apply, smul_eq_mul, mul_add] using hterm
    have hreal := ENNReal.toReal_mono (measure_ne_top wSLaw E) hE
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hreal
    rw [show (1 - 2 / 3 : ℝ) = 3⁻¹ by norm_num]
    exact hreal
  have hcase : 1 / 3 ≤ ν.ofLp 0 ^ 2 ∨ 1 / 3 ≤ ν.ofLp 1 ^ 2 ∨ 1 / 3 ≤ ν.ofLp 2 ^ 2 := by
    by_contra h
    push Not at h
    linarith [hν_sq, h.1, h.2.1, h.2.2]
  rcases hcase with h0 | h1 | h2
  · refine hdirac_ge wS0 ?_ (Or.inl rfl)
    refine ⟨by norm_num, by norm_num, fun y hy ↦ ?_⟩
    have hy_sq : ‖y‖ ^ 2 = y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + y.ofLp 2 ^ 2 := by
      simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq y
    have hy0 := coord_sq_le_two_thirds_of_orth h0 hν_sq (hν_orth y hy)
    rw [wS0_norm_sq]; constructor <;> linarith [hy_sq, hy0, sq_nonneg (y.ofLp 0)]
  · refine hdirac_ge wS1 ?_ (Or.inr (Or.inl rfl))
    refine ⟨by norm_num, by norm_num, fun y hy ↦ ?_⟩
    have hy_sq : ‖y‖ ^ 2 = y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + y.ofLp 2 ^ 2 := by
      simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq y
    have hν' : ν.ofLp 1 ^ 2 + ν.ofLp 0 ^ 2 + ν.ofLp 2 ^ 2 = 1 := by linarith [hν_sq]
    have horth' : y.ofLp 1 * ν.ofLp 1 + y.ofLp 0 * ν.ofLp 0 + y.ofLp 2 * ν.ofLp 2 = 0 := by
      linarith [hν_orth y hy]
    have hy1 := coord_sq_le_two_thirds_of_orth h1 hν' horth'
    rw [wS1_norm_sq]; constructor <;> linarith [hy_sq, hy1, sq_nonneg (y.ofLp 1)]
  · refine hdirac_ge wS2 ?_ (Or.inr (Or.inr rfl))
    refine ⟨by norm_num, by norm_num, fun y hy ↦ ?_⟩
    have hy_sq : ‖y‖ ^ 2 = y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + y.ofLp 2 ^ 2 := by
      simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq y
    have hν' : ν.ofLp 2 ^ 2 + ν.ofLp 0 ^ 2 + ν.ofLp 1 ^ 2 = 1 := by linarith [hν_sq]
    have horth' : y.ofLp 2 * ν.ofLp 2 + y.ofLp 0 * ν.ofLp 0 + y.ofLp 1 * ν.ofLp 1 = 0 := by
      linarith [hν_orth y hy]
    have hy2 := coord_sq_le_two_thirds_of_orth h2 hν' horth'
    rw [wS2_norm_sq]; constructor <;> linarith [hy_sq, hy2, sq_nonneg (y.ofLp 2)]

/-- Unconditional non-degenerate joint witness for `IsSquaredObliviousSubspaceEmbedding` with
`s = 2 < n = 3`, `m = 2`, `ε = 1 / 2`, `δ = 2 / 3`, jointly inhabiting the probabilistic Frobenius
subspace-embedding transfer, two-sided/one-sided residual bounds, and fixed-sketch bounds with
nonzero residual `R ≠ 0` and strictly positive success probability. -/
theorem exists_squaredObliviousSubspaceEmbedding_witness :
    ∃ (s n m p q maxrank : ℕ) (μ : Measure (Matrix (Fin s) (Fin n) ℝ)) (ε δ : ℝ)
      (A B : Fin p → Matrix (Fin n) (Fin n) ℝ) (C D : Matrix (Fin n) (Fin q) ℝ)
      (X_l : ℕ → Matrix (Fin n) (Fin maxrank) ℝ) (τ : ℕ → Matrix (Fin maxrank) (Fin maxrank) ℝ)
      (X_r : ℕ → Matrix (Fin n) (Fin maxrank) ℝ),
      s < n ∧ 0 < m ∧ p * maxrank + q ≤ n ∧ 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      0 < (1 - δ) * (1 - δ) ∧ 0 < 1 - (1 : ℝ) * (1 - (1 - δ) * (1 - δ)) ∧
      IsSquaredObliviousSubspaceEmbedding μ m ε δ ∧
      IsSquaredObliviousSubspaceEmbedding μ (p * maxrank + q) ε δ ∧
      (∀ k : ℕ, matrixResidual A B C D (X_l k * τ k * (X_r k)ᵀ) ≠ 0) ∧
      (1 - δ) * (1 - δ) ≤
        (μ.prod μ).real {pair : Matrix (Fin s) (Fin n) ℝ × Matrix (Fin s) (Fin n) ℝ |
          ‖matrixResidual A B C D 0‖ ≤
            twoSidedSketchGamma ε ε * ‖pair.1 * matrixResidual A B C D 0 * pair.2ᵀ‖} ∧
      1 - (1 : ℝ) * (1 - (1 - δ) * (1 - δ)) ≤
        (μ.prod μ).real {pair : Matrix (Fin s) (Fin n) ℝ × Matrix (Fin s) (Fin n) ℝ |
          ∀ k : Fin 1,
            ‖matrixResidual A B C D (X_l k * τ k * (X_r k)ᵀ)‖ ≤
              twoSidedSketchGamma ε ε *
                ‖pair.1 * matrixResidual A B C D (X_l k * τ k * (X_r k)ᵀ) * pair.2ᵀ‖} := by
  let A : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
  let B : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
  let C : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
  let D : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
  let X_l : ℕ → Matrix (Fin 3) (Fin 1) ℝ := fun _ ↦ 0
  let τ : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let X_r : ℕ → Matrix (Fin 3) (Fin 1) ℝ := fun _ ↦ 0
  have hR_ne : ∀ k : ℕ, matrixResidual A B C D (X_l k * τ k * (X_r k)ᵀ) ≠ 0 := fun k h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [X_l, τ, X_r, matrixResidual_zero_right, C, D, Matrix.mul_apply,
      Matrix.cons_val_zero] at h00
  have hKl : Module.finrank ℝ (LinearMap.range C.toEuclideanLin) ≤ 2 := by
    refine (LinearMap.finrank_range_le _).trans ?_
    rw [finrank_euclideanSpace_fin]; norm_num
  have hKr : Module.finrank ℝ (LinearMap.range D.toEuclideanLin) ≤ 2 := by
    refine (LinearMap.finrank_range_le _).trans ?_
    rw [finrank_euclideanSpace_fin]; norm_num
  have htwo := prob_twoSided_sketching_residual_ge wSLaw_isSquaredOSE_two (by omega)
    wSLaw_isSquaredOSE_two (by omega) hKl (1 : Matrix (Fin 1) (Fin 1) ℝ) hKr
  have htwo' : (1 - (2 / 3 : ℝ)) * (1 - 2 / 3) ≤
      (wSLaw.prod wSLaw).real
        {pair : Matrix (Fin 2) (Fin 3) ℝ × Matrix (Fin 2) (Fin 3) ℝ |
          ‖matrixResidual A B C D 0‖ ≤
            twoSidedSketchGamma (1 / 2) (1 / 2) *
              ‖pair.1 * matrixResidual A B C D 0 * pair.2ᵀ‖} := by
    simpa [matrixResidual_zero_right] using htwo
  have hfix := (prob_twoSided_sketching_fixed_sketches wSLaw_isSquaredOSE_two (by omega)
    wSLaw_isSquaredOSE_two (by omega) A B C D X_l τ X_r).2 1
  have hfix' : 1 - (1 : ℝ) * (1 - (1 - (2 / 3 : ℝ)) * (1 - 2 / 3)) ≤
      (wSLaw.prod wSLaw).real
        {pair : Matrix (Fin 2) (Fin 3) ℝ × Matrix (Fin 2) (Fin 3) ℝ |
          ∀ k : Fin 1,
            ‖matrixResidual A B C D (X_l k * τ k * (X_r k)ᵀ)‖ ≤
              twoSidedSketchGamma (1 / 2) (1 / 2) *
                ‖pair.1 * matrixResidual A B C D (X_l k * τ k * (X_r k)ᵀ) * pair.2ᵀ‖} := by
    simpa using hfix
  exact ⟨2, 3, 2, 1, 1, 1, wSLaw, 1 / 2, 2 / 3, A, B, C, D, X_l, τ, X_r,
    by omega, by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, wSLaw_isSquaredOSE_two, wSLaw_isSquaredOSE_two,
    hR_ne, htwo', hfix'⟩

/-! ### 2. One-term and two-term preconditioning operators -/

section PreconditioningOperators

variable {m n : Type*} [Fintype m] [Fintype n]

/-- One-term preconditioner `R ↦ A_i * R * B_i` associated with a leading coefficient pair
`(A_i, B_i)`. -/
def oneTermPrecond (A_i : Matrix m m ℝ) (B_i : Matrix n n ℝ) :
    Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ where
  toFun R := A_i * R * B_i
  map_add' R S := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c R := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Definitional expansion of `oneTermPrecond`. -/
theorem oneTermPrecond_def (A_i : Matrix m m ℝ) (B_i : Matrix n n ℝ) :
    (oneTermPrecond A_i B_i : Matrix m n ℝ → Matrix m n ℝ) = fun R ↦ A_i * R * B_i := by rfl

/-- Evaluation rule for `oneTermPrecond`. -/
@[simp]
theorem oneTermPrecond_apply (A_i : Matrix m m ℝ) (B_i : Matrix n n ℝ) (R : Matrix m n ℝ) :
    oneTermPrecond A_i B_i R = A_i * R * B_i := by rfl

/-- Inverse action `R ↦ A_i⁻¹ * R * B_i⁻¹` of the one-term preconditioner `(A_i, B_i)`. -/
def oneTermPrecondInv [DecidableEq m] [DecidableEq n]
    (A_i : Matrix m m ℝ) (B_i : Matrix n n ℝ) : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ :=
  oneTermPrecond A_i⁻¹ B_i⁻¹

/-- Definitional expansion of `oneTermPrecondInv`. -/
theorem oneTermPrecondInv_def [DecidableEq m] [DecidableEq n]
    (A_i : Matrix m m ℝ) (B_i : Matrix n n ℝ) :
    oneTermPrecondInv A_i B_i = oneTermPrecond A_i⁻¹ B_i⁻¹ := by rfl

/-- Evaluation rule for `oneTermPrecondInv`. -/
@[simp]
theorem oneTermPrecondInv_apply [DecidableEq m] [DecidableEq n]
    (A_i : Matrix m m ℝ) (B_i : Matrix n n ℝ) (R : Matrix m n ℝ) :
    oneTermPrecondInv A_i B_i R = A_i⁻¹ * R * B_i⁻¹ := by rfl

/-- Low-rank preservation under `oneTermPrecondInv`: `A_i⁻¹ * (V_l * ν * V_rᵀ) * B_i⁻¹ =
(A_i⁻¹ * V_l) * ν * ((B_i⁻¹)ᵀ * V_r)ᵀ`. -/
theorem oneTermPrecondInv_lowRank [DecidableEq m] [DecidableEq n] {q_l q_r : Type*}
    [Fintype q_l] [Fintype q_r] (A_i : Matrix m m ℝ) (B_i : Matrix n n ℝ)
    (V_l : Matrix m q_l ℝ) (ν : Matrix q_l q_r ℝ) (V_r : Matrix n q_r ℝ) :
    oneTermPrecondInv A_i B_i (V_l * ν * V_rᵀ) = (A_i⁻¹ * V_l) * ν * ((B_i⁻¹)ᵀ * V_r)ᵀ := by
  simp only [oneTermPrecondInv_apply, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Right-inverse identity `oneTermPrecond A_i B_i ∘ₗ oneTermPrecondInv A_i B_i = id` when `A_i`
and `B_i` are invertible. -/
theorem oneTermPrecond_comp_inv [DecidableEq m] [DecidableEq n]
    {A_i : Matrix m m ℝ} {B_i : Matrix n n ℝ} (hA : IsUnit A_i) (hB : IsUnit B_i) :
    (oneTermPrecond A_i B_i).comp (oneTermPrecondInv A_i B_i) = LinearMap.id := by
  ext R : 1
  simp only [LinearMap.comp_apply, LinearMap.id_apply, oneTermPrecond_apply,
    oneTermPrecondInv_apply, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A_i A_i⁻¹, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA),
    Matrix.one_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hB), Matrix.mul_one]

/-- Left-inverse identity `oneTermPrecondInv A_i B_i ∘ₗ oneTermPrecond A_i B_i = id` when `A_i`
and `B_i` are invertible. -/
theorem oneTermPrecondInv_comp [DecidableEq m] [DecidableEq n]
    {A_i : Matrix m m ℝ} {B_i : Matrix n n ℝ} (hA : IsUnit A_i) (hB : IsUnit B_i) :
    (oneTermPrecondInv A_i B_i).comp (oneTermPrecond A_i B_i) = LinearMap.id := by
  ext R : 1
  simp only [LinearMap.comp_apply, LinearMap.id_apply, oneTermPrecond_apply,
    oneTermPrecondInv_apply, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A_i⁻¹ A_i, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hA),
    Matrix.one_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hB), Matrix.mul_one]

/-- Equivalence of `∑ j, A j * X * B j = C * Dᵀ` with the left one-term preconditioned equation
`∑ j, (A_i⁻¹ * A j) * X * B j = (A_i⁻¹ * C) * Dᵀ` when `IsUnit A_i`. -/
theorem multiterm_eq_iff_leftOneTermPrecond [DecidableEq m] {ι q : Type*} [Fintype ι] [Fintype q]
    {A_i : Matrix m m ℝ} (hA : IsUnit A_i) (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X : Matrix m n ℝ) :
    multitermSylvesterMap A B X = C * Dᵀ ↔
      multitermSylvesterMap (fun j ↦ A_i⁻¹ * A j) B X = (A_i⁻¹ * C) * Dᵀ := by
  have hdA : IsUnit A_i.det := (isUnit_iff_isUnit_det _).mp hA
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [multitermSylvesterMap_apply, Matrix.mul_sum, Matrix.mul_assoc] using
      congrArg (A_i⁻¹ * ·) h
  · simpa only [multitermSylvesterMap_apply, Matrix.mul_sum, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hdA, Matrix.one_mul] using congrArg (A_i * ·) h

/-- Two-term Sylvester preconditioner `R ↦ A_i * R * B_i + A_j * R * B_j`. -/
def twoTermPrecond (A_i : Matrix m m ℝ) (B_i : Matrix n n ℝ)
    (A_j : Matrix m m ℝ) (B_j : Matrix n n ℝ) : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ :=
  oneTermPrecond A_i B_i + oneTermPrecond A_j B_j

/-- Evaluation rule for `twoTermPrecond`. -/
@[simp]
theorem twoTermPrecond_apply (A_i : Matrix m m ℝ) (B_i : Matrix n n ℝ)
    (A_j : Matrix m m ℝ) (B_j : Matrix n n ℝ) (R : Matrix m n ℝ) :
    twoTermPrecond A_i B_i A_j B_j R = A_i * R * B_i + A_j * R * B_j := by rfl

/-- Inverting `twoTermPrecond A_i B_i A_j B_j R = S` when `IsUnit A_j` and `IsUnit B_i` is
equivalent to solving `sylvesterMap (A_j⁻¹ * A_i) (-(B_j * B_i⁻¹)) R = A_j⁻¹ * S * B_i⁻¹`. -/
theorem twoTermPrecond_eq_iff_sylvesterMap [DecidableEq m] [DecidableEq n]
    {A_i : Matrix m m ℝ} {B_i : Matrix n n ℝ} {A_j : Matrix m m ℝ} {B_j : Matrix n n ℝ}
    (hAj : IsUnit A_j) (hBi : IsUnit B_i) (R S : Matrix m n ℝ) :
    twoTermPrecond A_i B_i A_j B_j R = S ↔
      sylvesterMap (A_j⁻¹ * A_i) (-(B_j * B_i⁻¹)) R = A_j⁻¹ * S * B_i⁻¹ := by
  have hdAj : IsUnit A_j.det := (isUnit_iff_isUnit_det _).mp hAj
  have hdBi : IsUnit B_i.det := (isUnit_iff_isUnit_det _).mp hBi
  have hmap : oneTermPrecondInv A_j B_i (twoTermPrecond A_i B_i A_j B_j R) =
      sylvesterMap (A_j⁻¹ * A_i) (-(B_j * B_i⁻¹)) R := by
    simp only [oneTermPrecondInv_apply, twoTermPrecond_apply, sylvesterMap_apply, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_assoc]
    rw [mul_nonsing_inv _ hdBi, Matrix.mul_one, ← Matrix.mul_assoc A_j⁻¹ A_j,
      nonsing_inv_mul _ hdAj, Matrix.one_mul]
  constructor
  · intro h; rw [← hmap, h, oneTermPrecondInv_apply]
  · intro h
    have h1 := congrArg (oneTermPrecond A_j B_i) (hmap.trans h)
    have hL := LinearMap.congr_fun (oneTermPrecond_comp_inv hAj hBi)
      (twoTermPrecond A_i B_i A_j B_j R)
    have hR := LinearMap.congr_fun (oneTermPrecond_comp_inv hAj hBi) S
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, oneTermPrecondInv_apply] using
      hL.symm.trans (h1.trans hR)

end PreconditioningOperators

/-- Preconditioned `SS-GCR(1)` search direction update `P_{k+1} = P_inv(R_{k+1}) + P_l * β_k * P_rᵀ`
from preconditioned residual `Z_{k+1} = P_inv(R_{k+1})`. -/
def precondSSGCRDirUpdate {m n q_l q_r : Type*} [Fintype q_l] [Fintype q_r]
    (P_inv : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) (R_next : Matrix m n ℝ)
    (P_l : Matrix m q_l ℝ) (β_k : Matrix q_l q_r ℝ) (P_r : Matrix n q_r ℝ) : Matrix m n ℝ :=
  P_inv R_next + P_l * β_k * P_rᵀ

/-- Definitional expansion of `precondSSGCRDirUpdate`. -/
theorem precondSSGCRDirUpdate_def {m n q_l q_r : Type*} [Fintype q_l] [Fintype q_r]
    (P_inv : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) (R_next : Matrix m n ℝ)
    (P_l : Matrix m q_l ℝ) (β_k : Matrix q_l q_r ℝ) (P_r : Matrix n q_r ℝ) :
    precondSSGCRDirUpdate P_inv R_next P_l β_k P_r = P_inv R_next + P_l * β_k * P_rᵀ := by rfl

/-- Setting `β_k = 0` reduces `precondSSGCRDirUpdate` to the preconditioned `SS-MR` direction
`P_{k+1} = Z_{k+1} = P_inv(R_{k+1})`. -/
@[simp]
theorem precondSSGCRDirUpdate_zero_beta {m n q_l q_r : Type*} [Fintype q_l] [Fintype q_r]
    (P_inv : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) (R_next : Matrix m n ℝ)
    (P_l : Matrix m q_l ℝ) (P_r : Matrix n q_r ℝ) :
    precondSSGCRDirUpdate P_inv R_next P_l 0 P_r = P_inv R_next := by
  simp [precondSSGCRDirUpdate]

/-- `L* L`-orthogonality condition `P_lᵀ * L*(L(P_{k+1})) * P_r = 0` for the preconditioned
`SS-GCR(1)` direction `P_{k+1} = Z_{k+1} + P_l * β_k * P_rᵀ` is equivalent to solving
`projectedNormalOp A B P_l P_r β_k = projectedBetaRHS A B (P_inv R_next) P_l P_r`. -/
theorem precondSSGCR_orthog_iff_projectedBeta {ι m n q_l q_r : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q_l] [Fintype q_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (P_inv : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) (R_next : Matrix m n ℝ)
    (P_l : Matrix m q_l ℝ) (β_k : Matrix q_l q_r ℝ) (P_r : Matrix n q_r ℝ) :
    P_lᵀ * multitermAdjoint A B
        (multitermSylvesterMap A B (precondSSGCRDirUpdate P_inv R_next P_l β_k P_r)) * P_r = 0 ↔
      projectedNormalOp A B P_l P_r β_k = projectedBetaRHS A B (P_inv R_next) P_l P_r := by
  rw [precondSSGCRDirUpdate_def, map_add, map_add, Matrix.mul_add, Matrix.add_mul,
    ← projectedNormalOp_apply, add_comm, add_eq_zero_iff_eq_neg, ← projectedBetaRHS_def]

end Papers.arxiv_2605_01276
