module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toluwani Okunola, Mirjeta Pasha, Misha E.
   Kilmer, James G. Nagy, Eric de Sturler, "Nonlinear RMM-GKS for Large-Scale Dynamic and
   Streaming Inverse Problems with Uncertain Forward Operators", arXiv:2605.06336,
   https://arxiv.org/abs/2605.06336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GolubKahan
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Optimization.FirstOrder.SubspaceGradientDescent
public import Papers.arxiv_2605_06336.Majorization

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Generalized Krylov Subspace Projection, Basis Recycling, and Single-Step MM-GKS

Formalization of generalized Krylov subspace (GKS) projection, QR-reduced stacked least-squares
subproblems, residual re-orthogonalization and basis expansion, truncated-SVD subspace compression,
and single-step majorization–minimization (MM) subspace descent from Okunola, Pasha, Kilmer, Nagy,
and de Sturler, *Nonlinear RMM-GKS for Large-Scale Dynamic and Streaming Inverse Problems with
Uncertain Forward Operators* (`arXiv:2605.06336`, Sections 3.2, 3.3, and Appendix B). Concrete
multi-step recursion and cycle trajectories (`enlargeRun`, `rmmgksCycle`, `rmmgksRunSeq`,
`rmmgksRun`, `rmmgksCompressedOut`, `sRmmgksRunAux`, `sRmmgksRun`, `sRmmgksBlockCycle`),
algorithm-level monotonicity theorems (`enlargeRun_monotone_antitone`, `rmmgks_monotone`,
`sRmmgks_block_monotone`), and non-degenerate `Fin 3` witnesses live in
`Papers.arxiv_2605_06336.RecyclingAlgorithms`.

## Main declarations

- `Matrix.IsOrthonormalCols` with Euclidean-space helpers
  `Papers.arxiv_2605_06336.isOrthonormalCols_inner_toEuclideanLin`,
  `Papers.arxiv_2605_06336.isOrthonormalCols_norm_toEuclideanLin`, and
  `Papers.arxiv_2605_06336.isOrthonormalCols_injective_toEuclideanLin`, plus
  `Papers.arxiv_2605_06336.golubKahan_init_isOrthonormalCols` and
  `Papers.arxiv_2605_06336.colSubspace`.
- `Papers.arxiv_2605_06336.reducedStackedMatrix`, `Papers.arxiv_2605_06336.reducedStackedRhs`,
  `Papers.arxiv_2605_06336.quadraticMajorant_subspace_eq_reducedStacked`,
  `Papers.arxiv_2605_06336.isMinOn_quadraticMajorant_subspace_iff_isLeastSquaresSol`,
  `Papers.arxiv_2605_06336.isLeastSquaresSol_reducedStacked_iff_normal_eq`,
  `Papers.arxiv_2605_06336.isLeastSquaresSol_reducedStacked_eq_inv_of_isUnit`,
  `Papers.arxiv_2605_06336.subspaceQuadratic_eq_quadraticMajorant`,
  `Papers.arxiv_2605_06336.reducedOp_majorantHessian_eq_qr`,
  `Papers.arxiv_2605_06336.isMinOn_colSubspace_of_reduced_min`.
- `Papers.arxiv_2605_06336.orthResidual`,
  `Papers.arxiv_2605_06336.transpose_mulVec_orthResidual`,
  `Papers.arxiv_2605_06336.norm_sq_orthResidual_add`,
  `Papers.arxiv_2605_06336.orthResidual_eq_zero_iff_mem_colSubspace`,
  `Papers.arxiv_2605_06336.appendBasisCol`,
  `Papers.arxiv_2605_06336.isOrthonormalCols_appendBasisCol`,
  `Papers.arxiv_2605_06336.colSubspace_appendBasisCol`,
  `Papers.arxiv_2605_06336.expandBasisWithResidual`
  (`isOrthonormalCols_expandBasisWithResidual`, `colSubspace_expandBasisWithResidual`,
  `mem_colSubspace_expandBasisWithResidual`).
- `Papers.arxiv_2605_06336.compressRetainBasis`,
  `Papers.arxiv_2605_06336.rightSingularCols`,
  `Papers.arxiv_2605_06336.isOrthonormalCols_rightSingularCols`,
  `Papers.arxiv_2605_06336.mul_rightSingularCols_transpose_eq_truncatedSVD`,
  `Papers.arxiv_2605_06336.l2_opNorm_reducedStacked_sub_truncatedSVD`,
  `Papers.arxiv_2605_06336.compressStep`,
  `Papers.arxiv_2605_06336.compressStep_mem_colSubspace`,
  `Papers.arxiv_2605_06336.isOrthonormalCols_compressStep`,
  `Papers.arxiv_2605_06336.exists_isOrthonormalCols_extension_mem_colSubspace`.
- `Papers.arxiv_2605_06336.IsMmGksSubspaceStep`,
  `Papers.arxiv_2605_06336.isMmGksSubspaceStep_of_isLeastSquaresSol`,
  `Papers.arxiv_2605_06336.linearObjective_le_of_isMmGksSubspaceStep`,
  `Papers.arxiv_2605_06336.linearObjective_le_sub_of_isMmGksSubspaceStep`,
  `Papers.arxiv_2605_06336.mmgks_monotone_antitone`,
  `Papers.arxiv_2605_06336.IsEnlargeTrajectory`,
  `Papers.arxiv_2605_06336.linearObjective_le_of_isEnlargeTrajectory`,
  `Papers.arxiv_2605_06336.enlargeSubproblemMatrix`,
  `Papers.arxiv_2605_06336.enlargeSubproblemRhs`,
  `Papers.arxiv_2605_06336.enlargeProjectedCoeff`,
  `Papers.arxiv_2605_06336.enlargeStepIterate`,
  `Papers.arxiv_2605_06336.enlargeStepResidual`,
  `Papers.arxiv_2605_06336.enlargeStepBasis`,
  `Papers.arxiv_2605_06336.enlargeProjectedCoeff_eq_qr_pinv`,
  `Papers.arxiv_2605_06336.enlargeProjectedCoeff_eq_qr_inv_of_isUnit`.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2605.06336`):
- Section 3.2 (`\label{sec:background}`, `\eqref{eq:reduced_problem}`) and Appendix B
  (`\label{sec:supp_mmgks}`, `\label{alg:mmgks}`, `\label{alg:enlarge}`):
  `Matrix.IsOrthonormalCols`, `golubKahan_init_isOrthonormalCols`, `colSubspace`,
  `reducedStackedMatrix`, `reducedStackedRhs`, `quadraticMajorant_subspace_eq_reducedStacked`,
  `isMinOn_quadraticMajorant_subspace_iff_isLeastSquaresSol`,
  `isLeastSquaresSol_reducedStacked_iff_normal_eq`,
  `isLeastSquaresSol_reducedStacked_eq_inv_of_isUnit`, `subspaceQuadratic_eq_quadraticMajorant`,
  `reducedOp_majorantHessian_eq_qr`, `isMinOn_colSubspace_of_reduced_min`, `orthResidual`,
  `transpose_mulVec_orthResidual`, `norm_sq_orthResidual_add`,
  `orthResidual_eq_zero_iff_mem_colSubspace`, `appendBasisCol`, `isOrthonormalCols_appendBasisCol`,
  `colSubspace_appendBasisCol`, `expandBasisWithResidual`, `IsMmGksSubspaceStep`,
  `linearObjective_le_of_isMmGksSubspaceStep`, `linearObjective_le_sub_of_isMmGksSubspaceStep`,
  `mmgks_monotone_antitone`, `IsEnlargeTrajectory`, `linearObjective_le_of_isEnlargeTrajectory`,
  `enlargeSubproblemMatrix`, `enlargeSubproblemRhs`, `enlargeProjectedCoeff`,
  `enlargeStepIterate`, `enlargeStepResidual`, `enlargeStepBasis`.
- Section 3.3 (`\label{sec:rmmgks}`) and Appendix B
  (`\label{sec:supp_enlarge_compress}`, `\label{alg:compress}`): `compressRetainBasis`,
  `rightSingularCols`, `isOrthonormalCols_rightSingularCols`,
  `mul_rightSingularCols_transpose_eq_truncatedSVD`, `l2_opNorm_reducedStacked_sub_truncatedSVD`,
  `compressStep`, `compressStep_mem_colSubspace`, `isOrthonormalCols_compressStep`,
  `exists_isOrthonormalCols_extension_mem_colSubspace`.
-/

@[expose] public section

namespace Papers.arxiv_2605_06336

section Helpers
open scoped Matrix InnerProductSpace RealInnerProductSpace

private lemma inner_toEuclideanLin_left_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (u : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, Aᵀ.toEuclideanLin v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change v.ofLp ⬝ᵥ (A *ᵥ u.ofLp) = (Aᵀ *ᵥ v.ofLp) ⬝ᵥ u.ofLp
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

private lemma toEuclideanLin_mul_apply {m n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ) (x : EuclideanSpace ℝ p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
end Helpers

/-! ### 1. Orthonormal Basis Matrices, Column Subspaces, and Golub–Kahan Initialization -/

section OrthonormalBasis
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-- Left-inverse action $V^\top (V z) = z$ when `V.IsOrthonormalCols`. -/
theorem isOrthonormalCols_transpose_toEuclideanLin_apply {n l : ℕ} {V : Matrix (Fin n) (Fin l) ℝ}
    (hV : V.IsOrthonormalCols) (z : EuclideanSpace ℝ (Fin l)) :
    Vᵀ.toEuclideanLin (V.toEuclideanLin z) = z := by
  rw [← toEuclideanLin_mul_apply, Matrix.isOrthonormalCols_iff.mp hV]; simp [Matrix.toEuclideanLin]

/-- Inner-product preservation $\langle V y, V z \rangle = \langle y, z \rangle$. -/
theorem isOrthonormalCols_inner_toEuclideanLin {n l : ℕ} {V : Matrix (Fin n) (Fin l) ℝ}
    (hV : V.IsOrthonormalCols) (y z : EuclideanSpace ℝ (Fin l)) :
    ⟪V.toEuclideanLin y, V.toEuclideanLin z⟫_ℝ = ⟪y, z⟫_ℝ := by
  rw [inner_toEuclideanLin_left_eq, isOrthonormalCols_transpose_toEuclideanLin_apply hV]

/-- Euclidean norm preservation $\|V z\|_2 = \|z\|_2$ under `Matrix.IsOrthonormalCols`. -/
theorem isOrthonormalCols_norm_toEuclideanLin {n l : ℕ} {V : Matrix (Fin n) (Fin l) ℝ}
    (hV : V.IsOrthonormalCols) (z : EuclideanSpace ℝ (Fin l)) : ‖V.toEuclideanLin z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    isOrthonormalCols_inner_toEuclideanLin hV]

/-- Injectivity of `V.toEuclideanLin` when `V` has orthonormal columns. -/
theorem isOrthonormalCols_injective_toEuclideanLin {n l : ℕ} {V : Matrix (Fin n) (Fin l) ℝ}
    (hV : V.IsOrthonormalCols) : Function.Injective V.toEuclideanLin := fun y z hyz ↦ by
  rw [← isOrthonormalCols_transpose_toEuclideanLin_apply hV y, hyz,
    isOrthonormalCols_transpose_toEuclideanLin_apply hV z]

/-- Golub–Kahan lower bidiagonalization produces an orthonormal right basis matrix $V$. -/
theorem golubKahan_init_isOrthonormalCols {m n k : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    {r₀ : Fin m → ℝ} {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α : Fin k → ℝ} {β₁ : ℝ} {β : Fin (k - 1) → ℝ} {βNext : ℝ} {uNext : Fin m → ℝ}
    (hGK : Matrix.IsGolubKahanBidiag H r₀ U V α β₁ β βNext uNext) : V.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr hGK.transpose_V_mul_self

/-- Column subspace $\mathrm{range}(V) \subseteq \mathbb{R}^n$ in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def colSubspace {n l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range V.toEuclideanLin
theorem colSubspace_def {n l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ) :
    colSubspace V = LinearMap.range V.toEuclideanLin := rfl
@[simp, grind =] theorem mem_colSubspace_iff {n l : ℕ} {V : Matrix (Fin n) (Fin l) ℝ}
    {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ colSubspace V ↔ ∃ z : EuclideanSpace ℝ (Fin l), V.toEuclideanLin z = u :=
  LinearMap.mem_range
theorem toEuclideanLin_mem_colSubspace {n l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ)
    (z : EuclideanSpace ℝ (Fin l)) : V.toEuclideanLin z ∈ colSubspace V := ⟨z, rfl⟩
@[simp, grind =] theorem colSubspace_zero (n l : ℕ) :
    colSubspace (0 : Matrix (Fin n) (Fin l) ℝ) = ⊥ := by
  rw [colSubspace_def, map_zero, LinearMap.range_zero]
/-- Right multiplication restricts the column subspace: `colSubspace (V * W) ≤ colSubspace V`. -/
theorem colSubspace_mul_le {n l r : ℕ} (V : Matrix (Fin n) (Fin l) ℝ)
    (W : Matrix (Fin l) (Fin r) ℝ) : colSubspace (V * W) ≤ colSubspace V := by
  rintro _ ⟨z, rfl⟩; exact ⟨W.toEuclideanLin z, (toEuclideanLin_mul_apply V W z).symm⟩
end OrthonormalBasis

/-! ### 2. QR-Reduced Stacked Least-Squares Equivalence and Subspace Galerkin Bridge -/

section ReducedStackedDefs
open scoped Matrix

/-- Reduced stacked matrix $\begin{bmatrix} R_A \\ \sqrt{\lambda}\, R_\Psi \end{bmatrix}$. -/
noncomputable def reducedStackedMatrix {rA rPsi l : ℕ} (R_A : Matrix (Fin rA) (Fin l) ℝ)
    (R_Psi : Matrix (Fin rPsi) (Fin l) ℝ) (lam : ℝ) : Matrix (Fin rA ⊕ Fin rPsi) (Fin l) ℝ :=
  Matrix.fromRows R_A (Real.sqrt lam • R_Psi)
theorem reducedStackedMatrix_def {rA rPsi l : ℕ} (R_A : Matrix (Fin rA) (Fin l) ℝ)
    (R_Psi : Matrix (Fin rPsi) (Fin l) ℝ) (lam : ℝ) :
    reducedStackedMatrix R_A R_Psi lam = Matrix.fromRows R_A (Real.sqrt lam • R_Psi) := rfl
@[simp, grind =] theorem reducedStackedMatrix_zero_lam {rA rPsi l : ℕ}
    (R_A : Matrix (Fin rA) (Fin l) ℝ) (R_Psi : Matrix (Fin rPsi) (Fin l) ℝ) :
    reducedStackedMatrix R_A R_Psi 0 = Matrix.fromRows R_A 0 := by simp [reducedStackedMatrix_def]
@[simp, grind =] theorem reducedStackedMatrix_apply_inl {rA rPsi l : ℕ}
    (R_A : Matrix (Fin rA) (Fin l) ℝ) (R_Psi : Matrix (Fin rPsi) (Fin l) ℝ) (lam : ℝ)
    (i : Fin rA) (j : Fin l) : reducedStackedMatrix R_A R_Psi lam (Sum.inl i) j = R_A i j := rfl
@[simp, grind =] theorem reducedStackedMatrix_apply_inr {rA rPsi l : ℕ}
    (R_A : Matrix (Fin rA) (Fin l) ℝ) (R_Psi : Matrix (Fin rPsi) (Fin l) ℝ) (lam : ℝ)
    (i : Fin rPsi) (j : Fin l) :
    reducedStackedMatrix R_A R_Psi lam (Sum.inr i) j = Real.sqrt lam * R_Psi i j := rfl

/-- Reduced stacked right-hand side $\begin{bmatrix} Q_A^\top b \\ 0 \end{bmatrix}$. -/
noncomputable def reducedStackedRhs {m rA rPsi : ℕ} (Q_A : Matrix (Fin m) (Fin rA) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin rA ⊕ Fin rPsi) :=
  WithLp.toLp 2 (Sum.elim (Q_Aᵀ *ᵥ b.ofLp) 0)
theorem reducedStackedRhs_def {m rA rPsi : ℕ} (Q_A : Matrix (Fin m) (Fin rA) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    reducedStackedRhs (rPsi := rPsi) Q_A b = WithLp.toLp 2 (Sum.elim (Q_Aᵀ *ᵥ b.ofLp) 0) := rfl
@[simp, grind =] theorem reducedStackedRhs_zero {m rA rPsi : ℕ} (Q_A : Matrix (Fin m) (Fin rA) ℝ) :
    reducedStackedRhs (rPsi := rPsi) Q_A 0 = 0 := by ext s; cases s <;> simp [reducedStackedRhs_def]
@[simp, grind =] theorem reducedStackedRhs_apply_inl {m rA rPsi : ℕ}
    (Q_A : Matrix (Fin m) (Fin rA) ℝ) (b : EuclideanSpace ℝ (Fin m)) (i : Fin rA) :
    reducedStackedRhs (rPsi := rPsi) Q_A b (Sum.inl i) = (Q_Aᵀ *ᵥ b.ofLp) i := rfl
@[simp, grind =] theorem reducedStackedRhs_apply_inr {m rA rPsi : ℕ}
    (Q_A : Matrix (Fin m) (Fin rA) ℝ) (b : EuclideanSpace ℝ (Fin m)) (j : Fin rPsi) :
    reducedStackedRhs (rPsi := rPsi) Q_A b (Sum.inr j) = 0 := rfl
end ReducedStackedDefs

section ReducedStackedQR
open scoped Matrix InnerProductSpace RealInnerProductSpace

private lemma norm_sq_reducedStacked_residual {m rA rPsi l : ℕ}
    (Q_A : Matrix (Fin m) (Fin rA) ℝ) (R_A : Matrix (Fin rA) (Fin l) ℝ)
    (R_Psi : Matrix (Fin rPsi) (Fin l) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {lam : ℝ} (hlam : 0 ≤ lam) (z : EuclideanSpace ℝ (Fin l)) :
    ‖(reducedStackedMatrix R_A R_Psi lam).toEuclideanLin z - reducedStackedRhs Q_A b‖ ^ 2 =
      ‖R_A.toEuclideanLin z - Q_Aᵀ.toEuclideanLin b‖ ^ 2 + lam * ‖R_Psi.toEuclideanLin z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
  · simp [reducedStackedMatrix_def, Matrix.toLpLin_apply, Matrix.fromRows_mulVec]
  · simp [reducedStackedMatrix_def, Matrix.toLpLin_apply, Matrix.fromRows_mulVec,
      Matrix.smul_mulVec, mul_pow, Real.sq_sqrt hlam]

private lemma norm_sq_qr_data_residual {m n rA l : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin l) ℝ} {Q_A : Matrix (Fin m) (Fin rA) ℝ}
    {R_A : Matrix (Fin rA) (Fin l) ℝ} (hQ_A : Q_A.IsOrthonormalCols) (hQR_A : H * V = Q_A * R_A)
    (b : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin l)) :
    ‖H.toEuclideanLin (V.toEuclideanLin z) - b‖ ^ 2 =
      ‖R_A.toEuclideanLin z - Q_Aᵀ.toEuclideanLin b‖ ^ 2 +
        ‖b - Q_A.toEuclideanLin (Q_Aᵀ.toEuclideanLin b)‖ ^ 2 := by
  have hHV : H.toEuclideanLin (V.toEuclideanLin z) = Q_A.toEuclideanLin (R_A.toEuclideanLin z) := by
    rw [← toEuclideanLin_mul_apply, hQR_A, toEuclideanLin_mul_apply]
  set w := R_A.toEuclideanLin z - Q_Aᵀ.toEuclideanLin b
  set bPerp := b - Q_A.toEuclideanLin (Q_Aᵀ.toEuclideanLin b)
  have hsplit : Q_A.toEuclideanLin (R_A.toEuclideanLin z) - b = Q_A.toEuclideanLin w - bPerp := by
    simp only [w, bPerp, map_sub]; abel
  have horth : ⟪Q_A.toEuclideanLin w, bPerp⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_left_eq]
    simp only [bPerp, map_sub, isOrthonormalCols_transpose_toEuclideanLin_apply hQ_A, sub_self,
      inner_zero_right]
  rw [hHV, hsplit, norm_sub_sq_real, horth, mul_zero, sub_zero,
    isOrthonormalCols_norm_toEuclideanLin hQ_A]

section QRBridge
variable {m n d rA rPsi l : ℕ} {H : Matrix (Fin m) (Fin n) ℝ} {Ψ : Matrix (Fin d) (Fin n) ℝ}
  {V : Matrix (Fin n) (Fin l) ℝ} {Q_A : Matrix (Fin m) (Fin rA) ℝ}
  {R_A : Matrix (Fin rA) (Fin l) ℝ} {Q_Psi : Matrix (Fin d) (Fin rPsi) ℝ}
  {R_Psi : Matrix (Fin rPsi) (Fin l) ℝ}

/-- **QR-reduced stacked least-squares decomposition of the quadratic majorant.** -/
theorem quadraticMajorant_subspace_eq_reducedStacked (b : EuclideanSpace ℝ (Fin m)) (eps : ℝ)
    {lam : ℝ} (u_k : EuclideanSpace ℝ (Fin n)) (hQ_A : Q_A.IsOrthonormalCols)
    (hQR_A : H * V = Q_A * R_A) (hQ_Psi : Q_Psi.IsOrthonormalCols)
    (hQR_Psi : majorantWeights Ψ eps u_k * Ψ * V = Q_Psi * R_Psi) (hlam : 0 ≤ lam)
    (z : EuclideanSpace ℝ (Fin l)) :
    quadraticMajorant H Ψ b eps lam u_k (V.toEuclideanLin z) =
      (1 / 2 : ℝ) *
        ‖(reducedStackedMatrix R_A R_Psi lam).toEuclideanLin z - reducedStackedRhs Q_A b‖ ^ 2 +
      ((1 / 2 : ℝ) * ‖b - Q_A.toEuclideanLin (Q_Aᵀ.toEuclideanLin b)‖ ^ 2 +
        majorantConst Ψ eps lam u_k) := by
  have hPsiV : ‖(majorantWeights Ψ eps u_k * Ψ).toEuclideanLin (V.toEuclideanLin z)‖ =
      ‖R_Psi.toEuclideanLin z‖ := by
    rw [← toEuclideanLin_mul_apply, hQR_Psi, toEuclideanLin_mul_apply,
      isOrthonormalCols_norm_toEuclideanLin hQ_Psi]
  rw [quadraticMajorant_def, norm_sq_qr_data_residual hQ_A hQR_A b z, hPsiV,
    norm_sq_reducedStacked_residual Q_A R_A R_Psi b hlam z]; ring

/-- **Equivalence between subspace majorant minimization and reduced stacked least squares.** -/
theorem isMinOn_quadraticMajorant_subspace_iff_isLeastSquaresSol (b : EuclideanSpace ℝ (Fin m))
    (eps : ℝ) {lam : ℝ} (u_k : EuclideanSpace ℝ (Fin n)) (hQ_A : Q_A.IsOrthonormalCols)
    (hQR_A : H * V = Q_A * R_A) (hQ_Psi : Q_Psi.IsOrthonormalCols)
    (hQR_Psi : majorantWeights Ψ eps u_k * Ψ * V = Q_Psi * R_Psi) (hlam : 0 ≤ lam)
    (z : EuclideanSpace ℝ (Fin l)) :
    IsMinOn (fun w ↦ quadraticMajorant H Ψ b eps lam u_k (V.toEuclideanLin w)) Set.univ z ↔
      (reducedStackedMatrix R_A R_Psi lam).IsLeastSquaresSol (reducedStackedRhs Q_A b) z := by
  rw [isMinOn_univ_iff, Matrix.isLeastSquaresSol_iff]
  let M := reducedStackedMatrix R_A R_Psi lam; let rhs := reducedStackedRhs (rPsi := rPsi) Q_A b
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · have hy := h y
    rw [quadraticMajorant_subspace_eq_reducedStacked b eps u_k hQ_A hQR_A hQ_Psi hQR_Psi hlam z,
      quadraticMajorant_subspace_eq_reducedStacked b eps u_k hQ_A hQR_A hQ_Psi hQR_Psi hlam y] at hy
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  · have hy : ‖M.toEuclideanLin z - rhs‖ ^ 2 ≤ ‖M.toEuclideanLin y - rhs‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h y) 2
    rw [quadraticMajorant_subspace_eq_reducedStacked b eps u_k hQ_A hQR_A hQ_Psi hQR_Psi hlam z,
      quadraticMajorant_subspace_eq_reducedStacked b eps u_k hQ_A hQR_A hQ_Psi hQR_Psi hlam y]
    linarith

/-- **Galerkin operator compression identity** via thin QR factorizations. -/
theorem reducedOp_majorantHessian_eq_qr (eps lam : ℝ) (u_k : EuclideanSpace ℝ (Fin n))
    (hQ_A : Q_A.IsOrthonormalCols) (hQR_A : H * V = Q_A * R_A) (hQ_Psi : Q_Psi.IsOrthonormalCols)
    (hQR_Psi : majorantWeights Ψ eps u_k * Ψ * V = Q_Psi * R_Psi) :
    Optimization.reducedOp
        (majorantHessian H Ψ eps lam u_k).toEuclideanLin.toContinuousLinearMap
        V.toEuclideanLin.toContinuousLinearMap =
      (R_Aᵀ * R_A + lam • (R_Psiᵀ * R_Psi)).toEuclideanLin.toContinuousLinearMap := by
  rw [Optimization.reducedOp_toEuclideanCLM]; congr 1
  have h1 : Vᵀ * (Hᵀ * H) * V = R_Aᵀ * R_A := by
    calc Vᵀ * (Hᵀ * H) * V
        = R_Aᵀ * (Q_Aᵀ * Q_A) * R_A := by
            have h := congrArg (fun M ↦ Mᵀ * M) hQR_A
            simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using h
      _ = R_Aᵀ * R_A := by rw [Matrix.isOrthonormalCols_iff.mp hQ_A, Matrix.mul_one]
  have h2 : Vᵀ * (Ψᵀ * (majorantWeights Ψ eps u_k) ^ 2 * Ψ) * V = R_Psiᵀ * R_Psi := by
    calc Vᵀ * (Ψᵀ * (majorantWeights Ψ eps u_k) ^ 2 * Ψ) * V
        = R_Psiᵀ * (Q_Psiᵀ * Q_Psi) * R_Psi := by
            have h := congrArg (fun M ↦ Mᵀ * M) hQR_Psi
            simpa only [sq, Matrix.transpose_mul, majorantWeights_transpose,
              Matrix.mul_assoc] using h
      _ = R_Psiᵀ * R_Psi := by rw [Matrix.isOrthonormalCols_iff.mp hQ_Psi, Matrix.mul_one]
  rw [majorantHessian_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h1, h2]
end QRBridge

/-- **Normal-equations characterization of the QR-reduced stacked least-squares subproblem.** -/
theorem isLeastSquaresSol_reducedStacked_iff_normal_eq {m rA rPsi l : ℕ}
    (Q_A : Matrix (Fin m) (Fin rA) ℝ) (R_A : Matrix (Fin rA) (Fin l) ℝ)
    (R_Psi : Matrix (Fin rPsi) (Fin l) ℝ) (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam)
    (z : EuclideanSpace ℝ (Fin l)) :
    (reducedStackedMatrix R_A R_Psi lam).IsLeastSquaresSol (reducedStackedRhs Q_A b) z ↔
      (R_Aᵀ * R_A + lam • (R_Psiᵀ * R_Psi)) *ᵥ z.ofLp = R_Aᵀ *ᵥ (Q_Aᵀ *ᵥ b.ofLp) := by
  let M := reducedStackedMatrix R_A R_Psi lam
  have hgram : Mᴴ * M = R_Aᵀ * R_A + lam • (R_Psiᵀ * R_Psi) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; dsimp [M, reducedStackedMatrix]
    rw [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hlam]
  have hrhs : Mᴴ *ᵥ (reducedStackedRhs Q_A b).ofLp = R_Aᵀ *ᵥ (Q_Aᵀ *ᵥ b.ofLp) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; ext k
    simp [M, reducedStackedMatrix_def, reducedStackedRhs_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type]
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, hgram, hrhs]

/-- Closed-form normal-equation solution when $R_A^\top R_A + \lambda R_\Psi^\top R_\Psi$ is a unit
and $\lambda \ge 0$. -/
theorem isLeastSquaresSol_reducedStacked_eq_inv_of_isUnit {m rA rPsi l : ℕ}
    (Q_A : Matrix (Fin m) (Fin rA) ℝ) (R_A : Matrix (Fin rA) (Fin l) ℝ)
    (R_Psi : Matrix (Fin rPsi) (Fin l) ℝ) (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam)
    (hG : IsUnit (R_Aᵀ * R_A + lam • (R_Psiᵀ * R_Psi))) (z : EuclideanSpace ℝ (Fin l)) :
    (reducedStackedMatrix R_A R_Psi lam).IsLeastSquaresSol (reducedStackedRhs Q_A b) z ↔
      z.ofLp = (R_Aᵀ * R_A + lam • (R_Psiᵀ * R_Psi))⁻¹ *ᵥ (R_Aᵀ *ᵥ (Q_Aᵀ *ᵥ b.ofLp)) := by
  set G := R_Aᵀ * R_A + lam • (R_Psiᵀ * R_Psi)
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  rw [isLeastSquaresSol_reducedStacked_iff_normal_eq Q_A R_A R_Psi b hlam z]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- **Bridge between `Optimization.subspaceQuadratic` and
`Papers.«arxiv-2605.06336».quadraticMajorant`.** -/
theorem subspaceQuadratic_eq_quadraticMajorant {m n d l : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin d) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (eps lam : ℝ) (u_k x : EuclideanSpace ℝ (Fin n)) (V : Matrix (Fin n) (Fin l) ℝ)
    (z : EuclideanSpace ℝ (Fin l)) :
    Optimization.subspaceQuadratic
        (majorantHessian H Ψ eps lam u_k).toEuclideanLin.toContinuousLinearMap
        (Hᵀ.toEuclideanLin b) x V.toEuclideanLin.toContinuousLinearMap z +
      ((1 / 2 : ℝ) * ‖b‖ ^ 2 + majorantConst Ψ eps lam u_k) =
    quadraticMajorant H Ψ b eps lam u_k (x + V.toEuclideanLin z) := by
  rw [Optimization.subspaceQuadratic_def, Optimization.quadraticEnergy_def,
    quadraticMajorant_eq_quad_form]; rfl

/-- Minimizing $z \mapsto \mathcal{Q}(V z \mid u^{(k)})$ on $\mathbb{R}^\ell$ yields a minimizer
$V z$ of $\mathcal{Q}(\cdot \mid u^{(k)})$ over `colSubspace V`. -/
theorem isMinOn_colSubspace_of_reduced_min {m n d l : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin d) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (eps lam : ℝ) (u_k : EuclideanSpace ℝ (Fin n)) (V : Matrix (Fin n) (Fin l) ℝ)
    {z : EuclideanSpace ℝ (Fin l)}
    (hz : IsMinOn (fun w ↦ quadraticMajorant H Ψ b eps lam u_k (V.toEuclideanLin w)) Set.univ z) :
    IsMinOn (quadraticMajorant H Ψ b eps lam u_k) (colSubspace V) (V.toEuclideanLin z) :=
  fun _ ⟨y, hy⟩ ↦ hy ▸ hz (Set.mem_univ y)
end ReducedStackedQR

/-! ### 3. Residual Re-Orthogonalization and Basis Expansion -/

section ResidualAndExpansion
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-- Orthogonalized residual $r - V V^\top r$ against the columns of $V$. -/
noncomputable def orthResidual {n l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  r - V.toEuclideanLin (Vᵀ.toEuclideanLin r)
theorem orthResidual_def {n l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    orthResidual V r = r - V.toEuclideanLin (Vᵀ.toEuclideanLin r) := rfl
@[simp, grind =] theorem orthResidual_zero_right {n l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ) :
    orthResidual V 0 = 0 := by simp [orthResidual_def]
@[simp, grind =] theorem orthResidual_zero_left {n l : ℕ} (r : EuclideanSpace ℝ (Fin n)) :
    orthResidual (0 : Matrix (Fin n) (Fin l) ℝ) r = r := by simp [orthResidual_def]

/-- Exact orthogonality $V^\top (r - V V^\top r) = 0$ when `V.IsOrthonormalCols`. -/
theorem transpose_mulVec_orthResidual {n l : ℕ} {V : Matrix (Fin n) (Fin l) ℝ}
    (hV : V.IsOrthonormalCols) (r : EuclideanSpace ℝ (Fin n)) :
    Vᵀ.toEuclideanLin (orthResidual V r) = 0 := by
  rw [orthResidual_def, map_sub, isOrthonormalCols_transpose_toEuclideanLin_apply hV, sub_self]
private lemma inner_toEuclideanLin_orthResidual {n l : ℕ} {V : Matrix (Fin n) (Fin l) ℝ}
    (hV : V.IsOrthonormalCols) (z : EuclideanSpace ℝ (Fin l)) (r : EuclideanSpace ℝ (Fin n)) :
    ⟪V.toEuclideanLin z, orthResidual V r⟫_ℝ = 0 := by
  rw [inner_toEuclideanLin_left_eq, transpose_mulVec_orthResidual hV r, inner_zero_right]
/-- Pythagorean norm decomposition $\|r - V V^\top r\|_2^2 + \|V^\top r\|_2^2 = \|r\|_2^2$. -/
theorem norm_sq_orthResidual_add {n l : ℕ} {V : Matrix (Fin n) (Fin l) ℝ}
    (hV : V.IsOrthonormalCols) (r : EuclideanSpace ℝ (Fin n)) :
    ‖orthResidual V r‖ ^ 2 + ‖Vᵀ.toEuclideanLin r‖ ^ 2 = ‖r‖ ^ 2 := by
  have hdecomp : r = V.toEuclideanLin (Vᵀ.toEuclideanLin r) + orthResidual V r := by
    rw [orthResidual_def]; abel
  have horth := inner_toEuclideanLin_orthResidual hV (Vᵀ.toEuclideanLin r) r
  conv_rhs => rw [hdecomp]
  rw [norm_add_sq_real, horth, mul_zero, add_zero, isOrthonormalCols_norm_toEuclideanLin hV,
    add_comm]
/-- When `V.IsOrthonormalCols`, `orthResidual V r = 0` iff $r \in \mathrm{colSubspace}(V)$. -/
theorem orthResidual_eq_zero_iff_mem_colSubspace {n l : ℕ} {V : Matrix (Fin n) (Fin l) ℝ}
    (hV : V.IsOrthonormalCols) (r : EuclideanSpace ℝ (Fin n)) :
    orthResidual V r = 0 ↔ r ∈ colSubspace V := by
  rw [orthResidual_def, sub_eq_zero, mem_colSubspace_iff]
  refine ⟨fun h ↦ ⟨Vᵀ.toEuclideanLin r, h.symm⟩, ?_⟩
  rintro ⟨z, rfl⟩; rw [isOrthonormalCols_transpose_toEuclideanLin_apply hV]

/-- Column-appended basis matrix $[V, v] \in \mathbb{R}^{n \times (\ell + 1)}$. -/
def appendBasisCol {n l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin (l + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (v i) (fun k ↦ V i k) j
theorem appendBasisCol_def {n l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    appendBasisCol V v = Matrix.of fun i j ↦ Fin.lastCases (v i) (fun k ↦ V i k) j := rfl
@[simp, grind =] theorem appendBasisCol_apply_castSucc {n l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) (k : Fin l) :
    appendBasisCol V v i (Fin.castSucc k) = V i k := by simp [appendBasisCol_def]
@[simp, grind =] theorem appendBasisCol_apply_last {n l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    appendBasisCol V v i (Fin.last l) = v i := by simp [appendBasisCol_def]
private lemma toEuclideanLin_appendBasisCol {n l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin (l + 1))) :
    (appendBasisCol V v).toEuclideanLin w =
      V.toEuclideanLin (WithLp.toLp 2 fun k ↦ w (Fin.castSucc k)) + w (Fin.last l) • v := by
  ext i; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
    appendBasisCol_apply_castSucc, appendBasisCol_apply_last, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, WithLp.ofLp_toLp]; rw [mul_comm (v i)]
/-- Appending a unit vector $v$ orthogonal to `V` preserves `Matrix.IsOrthonormalCols`. -/
theorem isOrthonormalCols_appendBasisCol {n l : ℕ} {V : Matrix (Fin n) (Fin l) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hV : V.IsOrthonormalCols) (hv : Vᵀ.toEuclideanLin v = 0)
    (hnorm : ‖v‖ = 1) : (appendBasisCol V v).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext j₁ j₂
  refine Fin.lastCases ?_ (fun k₁ ↦ ?_) j₁ <;> refine Fin.lastCases ?_ (fun k₂ ↦ ?_) j₂
  · have hv2 : ∑ i : Fin n, v i * v i = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hnorm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq; simpa [Real.norm_eq_abs, sq_abs, sq] using hsq
    simpa [Matrix.mul_apply] using hv2
  · have hk : (Vᵀ.toEuclideanLin v) k₂ = 0 := by rw [hv]; rfl
    have hsum : ∑ i : Fin n, v i * V i k₂ = 0 := by
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hk
    simpa [Matrix.mul_apply, Matrix.one_apply, (Fin.castSucc_ne_last k₂).symm] using hsum
  · have hk : (Vᵀ.toEuclideanLin v) k₁ = 0 := by rw [hv]; rfl
    have hsum : ∑ i : Fin n, V i k₁ * v i = 0 := by
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hk
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_ne_last k₁] using hsum
  · have hVV := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hV) k₁) k₂
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using hVV
/-- Column subspace decomposition $\mathrm{range}[V, v] = \mathrm{range}(V) \sqcup \mathbb{R} v$. -/
@[simp, grind =] theorem colSubspace_appendBasisCol {n l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    colSubspace (appendBasisCol V v) = colSubspace V ⊔ Submodule.span ℝ {v} := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨w, rfl⟩; rw [toEuclideanLin_appendBasisCol]
    exact Submodule.add_mem_sup (toEuclideanLin_mem_colSubspace V _)
      (Submodule.mem_span_singleton.mpr ⟨w (Fin.last l), rfl⟩)
  · rintro _ ⟨z, rfl⟩; refine ⟨WithLp.toLp 2 (Fin.lastCases 0 fun k ↦ z k), ?_⟩
    rw [toEuclideanLin_appendBasisCol]; simp
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨WithLp.toLp 2 (Fin.lastCases 1 fun _ ↦ 0), ?_⟩; rw [toEuclideanLin_appendBasisCol]
    have hz : (WithLp.toLp 2 fun k : Fin l ↦
        (WithLp.toLp 2 (Fin.lastCases (1 : ℝ) fun _ : Fin l ↦ (0 : ℝ)) :
          EuclideanSpace ℝ (Fin (l + 1))) (Fin.castSucc k)) = 0 := by ext k; simp
    rw [hz, map_zero, zero_add]; simp

/-- Basis expansion $[V, \|r_\perp\|_2^{-1} r_\perp]$ where $r_\perp = r - V V^\top r$. -/
noncomputable def expandBasisWithResidual {n l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin (l + 1)) ℝ :=
  appendBasisCol V (‖orthResidual V r‖⁻¹ • orthResidual V r)
theorem expandBasisWithResidual_def {n l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) :
    expandBasisWithResidual V r =
      appendBasisCol V (‖orthResidual V r‖⁻¹ • orthResidual V r) := rfl
/-- Column subspace of `expandBasisWithResidual V r`. -/
@[simp, grind =] theorem colSubspace_expandBasisWithResidual {n l : ℕ}
    (V : Matrix (Fin n) (Fin l) ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    colSubspace (expandBasisWithResidual V r) =
      colSubspace V ⊔ Submodule.span ℝ {orthResidual V r} := by
  rw [expandBasisWithResidual_def, colSubspace_appendBasisCol]
  by_cases hr : orthResidual V r = 0
  · simp [hr]
  · rw [Submodule.span_singleton_smul_eq (inv_ne_zero (norm_ne_zero_iff.mpr hr)).isUnit]
/-- Monotonicity `colSubspace V ≤ colSubspace (expandBasisWithResidual V r)`. -/
theorem colSubspace_le_expandBasisWithResidual {n l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) : colSubspace V ≤ colSubspace (expandBasisWithResidual V r) := by
  rw [colSubspace_expandBasisWithResidual]; exact le_sup_left
/-- Every vector $r$ lies in `colSubspace (expandBasisWithResidual V r)`. -/
theorem mem_colSubspace_expandBasisWithResidual {n l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) : r ∈ colSubspace (expandBasisWithResidual V r) := by
  rw [colSubspace_expandBasisWithResidual]
  have hmem : V.toEuclideanLin (Vᵀ.toEuclideanLin r) + orthResidual V r ∈
      colSubspace V ⊔ Submodule.span ℝ {orthResidual V r} :=
    Submodule.add_mem_sup (toEuclideanLin_mem_colSubspace V _) (Submodule.mem_span_singleton_self _)
  have hsplit : V.toEuclideanLin (Vᵀ.toEuclideanLin r) + orthResidual V r = r := by
    rw [orthResidual_def]; abel
  rwa [hsplit] at hmem
/-- When `V.IsOrthonormalCols` and `orthResidual V r ≠ 0`, `expandBasisWithResidual V r` has
orthonormal columns. -/
theorem isOrthonormalCols_expandBasisWithResidual {n l : ℕ} {V : Matrix (Fin n) (Fin l) ℝ}
    {r : EuclideanSpace ℝ (Fin n)} (hV : V.IsOrthonormalCols) (hr : orthResidual V r ≠ 0) :
    (expandBasisWithResidual V r).IsOrthonormalCols := by
  rw [expandBasisWithResidual_def]; refine isOrthonormalCols_appendBasisCol hV ?_ ?_
  · rw [map_smul, transpose_mulVec_orthResidual hV r, smul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr)]
end ResidualAndExpansion

/-! ### 4. Truncated-SVD Subspace Compression (`Compress`) -/

section CompressionAndTruncatedSVD
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

/-- Retained basis matrix $\widetilde{V} = V_{\max} W$. -/
def compressRetainBasis {n kMax r : ℕ} (V_max : Matrix (Fin n) (Fin kMax) ℝ)
    (W : Matrix (Fin kMax) (Fin r) ℝ) : Matrix (Fin n) (Fin r) ℝ := V_max * W
theorem compressRetainBasis_def {n kMax r : ℕ} (V_max : Matrix (Fin n) (Fin kMax) ℝ)
    (W : Matrix (Fin kMax) (Fin r) ℝ) : compressRetainBasis V_max W = V_max * W := rfl
@[simp, grind =] theorem compressRetainBasis_one {n kMax : ℕ}
    (V_max : Matrix (Fin n) (Fin kMax) ℝ) : compressRetainBasis V_max 1 = V_max :=
  Matrix.mul_one V_max
@[simp, grind =] theorem compressRetainBasis_zero {n kMax r : ℕ}
    (V_max : Matrix (Fin n) (Fin kMax) ℝ) :
    compressRetainBasis V_max (0 : Matrix (Fin kMax) (Fin r) ℝ) = 0 := Matrix.mul_zero V_max
/-- Orthonormal column preservation for `compressRetainBasis`. -/
theorem isOrthonormalCols_compressRetainBasis {n kMax r : ℕ}
    {V_max : Matrix (Fin n) (Fin kMax) ℝ} {W : Matrix (Fin kMax) (Fin r) ℝ}
    (hV : V_max.IsOrthonormalCols) (hW : W.IsOrthonormalCols) :
    (compressRetainBasis V_max W).IsOrthonormalCols := hV.mul hW
/-- The retained basis subspace lies inside `colSubspace V_max`. -/
theorem colSubspace_compressRetainBasis_le {n kMax r : ℕ}
    (V_max : Matrix (Fin n) (Fin kMax) ℝ) (W : Matrix (Fin kMax) (Fin r) ℝ) :
    colSubspace (compressRetainBasis V_max W) ≤ colSubspace V_max := colSubspace_mul_le V_max W

/-- Matrix $W \in \mathbb{R}^{k_{\max} \times r}$ of the leading $r \le k_{\max}$ ordered right
singular vectors of $A$ (`LinearMap.rightSingularBasis`). -/
noncomputable def rightSingularCols {m : Type*} [Fintype m] {kMax r : ℕ}
    (hr : r ≤ kMax) (A : Matrix m (Fin kMax) ℝ) : Matrix (Fin kMax) (Fin r) ℝ :=
  have hfin : r ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin kMax)) := by
    simpa [finrank_euclideanSpace_fin] using hr
  Matrix.of fun i (j : Fin r) ↦ A.toEuclideanLin.rightSingularBasis (Fin.castLE hfin j) i
theorem rightSingularCols_def {m : Type*} [Fintype m] {kMax r : ℕ}
    (hr : r ≤ kMax) (A : Matrix m (Fin kMax) ℝ) :
    rightSingularCols hr A = Matrix.of fun i (j : Fin r) ↦
      A.toEuclideanLin.rightSingularBasis
        (Fin.castLE (by simpa [finrank_euclideanSpace_fin] using hr) j) i := rfl

/-- `rightSingularCols hr A` has orthonormal columns (`Matrix.IsOrthonormalCols`). -/
theorem isOrthonormalCols_rightSingularCols {m : Type*} [Fintype m] {kMax r : ℕ}
    (hr : r ≤ kMax) (A : Matrix m (Fin kMax) ℝ) :
    (rightSingularCols hr A).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; let v := A.toEuclideanLin.rightSingularBasis
  have hfin : r ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin kMax)) := by
    simpa [finrank_euclideanSpace_fin] using hr
  ext j₁ j₂; simpa [rightSingularCols_def, v, Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply,
    Fin.castLE_inj, mul_comm] using
      (orthonormal_iff_ite.mp v.orthonormal) (Fin.castLE hfin j₁) (Fin.castLE hfin j₂)

/-- Projecting $A$ onto the column span of `rightSingularCols hr A` yields `A.truncatedSVD r`. -/
theorem mul_rightSingularCols_transpose_eq_truncatedSVD {m : Type*} [Fintype m]
    {kMax r : ℕ} (hr : r ≤ kMax) (A : Matrix m (Fin kMax) ℝ) :
    A * rightSingularCols hr A * (rightSingularCols hr A)ᵀ = A.truncatedSVD r := by
  let v := A.toEuclideanLin.rightSingularBasis; let W := rightSingularCols hr A
  have hfin : r ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin kMax)) := by
    simpa [finrank_euclideanSpace_fin] using hr
  refine Matrix.toEuclideanLin.injective ?_
  rw [Matrix.truncatedSVD_def, Matrix.toEuclideanLin.apply_symm_apply]
  refine v.toBasis.ext fun idx ↦ ?_
  have hW_apply : ∀ w : EuclideanSpace ℝ (Fin r),
      W.toEuclideanLin w = ∑ j : Fin r, w j • v (Fin.castLE hfin j) := fun w ↦ by
    ext i; simp [W, rightSingularCols_def, v, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      mul_comm]
  have hcol : ∀ j : Fin r, (Wᵀ.toEuclideanLin (v idx)) j = ⟪v (Fin.castLE hfin j), v idx⟫_ℝ :=
    fun j ↦ by simp [W, rightSingularCols_def, v, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      PiLp.inner_apply, mul_comm]
  have hWWt : W.toEuclideanLin (Wᵀ.toEuclideanLin (v idx)) =
      (v.spanIndices {k | (k : ℕ) < r}).starProjection (v idx) := by
    rw [hW_apply]; by_cases hlt : (idx : ℕ) < r
    · rw [Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hlt),
        Finset.sum_eq_single ⟨idx, hlt⟩ (fun j _ hj ↦ by
          have hne : Fin.castLE hfin j ≠ idx := fun heq ↦
            hj (Fin.ext (by simpa using congrArg Fin.val heq))
          rw [hcol j, v.orthonormal.2 hne, zero_smul])
          (fun h ↦ False.elim (h (Finset.mem_univ _))),
        hcol, show Fin.castLE hfin ⟨idx, hlt⟩ = idx from Fin.ext rfl,
        real_inner_self_eq_norm_sq, v.orthonormal.1, one_pow, one_smul]
    · rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr
        (v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hlt)]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [hcol j, v.orthonormal.2 (fun heq ↦ hlt (by rw [← heq]; exact j.isLt)), zero_smul]
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply]
  rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  exact congrArg A.toEuclideanLin hWWt

/-- **Eckart–Young spectral compression error for `reducedStackedMatrix`.** -/
theorem l2_opNorm_reducedStacked_sub_truncatedSVD {rA rPsi kMax r : ℕ} (hr : r ≤ kMax)
    (R_A : Matrix (Fin rA) (Fin kMax) ℝ) (R_Psi : Matrix (Fin rPsi) (Fin kMax) ℝ) (lam : ℝ) :
    let H_max := reducedStackedMatrix R_A R_Psi lam
    let W := rightSingularCols hr H_max
    (H_max.truncatedSVD r).rank ≤ r ∧
      ‖H_max - H_max * W * Wᵀ‖ = (Matrix.toEuclideanLin H_max).singularValues r := by
  intro H_max W; refine ⟨H_max.rank_truncatedSVD_le r, ?_⟩
  rw [mul_rightSingularCols_transpose_eq_truncatedSVD hr H_max]
  exact H_max.l2_opNorm_sub_truncatedSVD r

/-- Subspace compression step (`Compress`): retains $\widetilde{V} = V_{\max} W$, forms
$u_\perp = u - \widetilde{V} \widetilde{V}^\top u$, and appends $\|u_\perp\|_2^{-1} u_\perp$. -/
noncomputable def compressStep {n kMax r : ℕ} (V_max : Matrix (Fin n) (Fin kMax) ℝ)
    (W : Matrix (Fin kMax) (Fin r) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin (r + 1)) ℝ :=
  expandBasisWithResidual (compressRetainBasis V_max W) u
theorem compressStep_def {n kMax r : ℕ} (V_max : Matrix (Fin n) (Fin kMax) ℝ)
    (W : Matrix (Fin kMax) (Fin r) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    compressStep V_max W u = expandBasisWithResidual (compressRetainBasis V_max W) u := rfl

/-- **Solution preservation under `compressStep`.** -/
theorem compressStep_mem_colSubspace {n kMax r : ℕ} (V_max : Matrix (Fin n) (Fin kMax) ℝ)
    (W : Matrix (Fin kMax) (Fin r) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ colSubspace (compressRetainBasis V_max W) ⊔
        Submodule.span ℝ {orthResidual (compressRetainBasis V_max W) u} ∧
      u ∈ colSubspace (compressStep V_max W u) := by
  have hmem := mem_colSubspace_expandBasisWithResidual (compressRetainBasis V_max W) u
  exact ⟨by rwa [← colSubspace_expandBasisWithResidual], by rwa [compressStep_def]⟩

/-- When `V_max.IsOrthonormalCols`, `W.IsOrthonormalCols`, and
`orthResidual (compressRetainBasis V_max W) u ≠ 0`, `compressStep V_max W u` is orthonormal and
contains $u$ in its column subspace. -/
theorem isOrthonormalCols_compressStep {n kMax r : ℕ}
    {V_max : Matrix (Fin n) (Fin kMax) ℝ} {W : Matrix (Fin kMax) (Fin r) ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hV : V_max.IsOrthonormalCols) (hW : W.IsOrthonormalCols)
    (hu : orthResidual (compressRetainBasis V_max W) u ≠ 0) :
    (compressStep V_max W u).IsOrthonormalCols ∧ u ∈ colSubspace (compressStep V_max W u) :=
  ⟨isOrthonormalCols_expandBasisWithResidual (isOrthonormalCols_compressRetainBasis hV hW) hu,
    (compressStep_mem_colSubspace V_max W u).2⟩

/-- Unconditional orthonormal basis existence for compression when $r < n$. -/
theorem exists_isOrthonormalCols_extension_mem_colSubspace {n kMax r : ℕ} (hrn : r < n)
    {V_max : Matrix (Fin n) (Fin kMax) ℝ} {W : Matrix (Fin kMax) (Fin r) ℝ}
    (hV : V_max.IsOrthonormalCols) (hW : W.IsOrthonormalCols) (u : EuclideanSpace ℝ (Fin n)) :
    ∃ V_min : Matrix (Fin n) (Fin (r + 1)) ℝ,
      V_min.IsOrthonormalCols ∧ colSubspace (compressRetainBasis V_max W) ≤ colSubspace V_min ∧
        u ∈ colSubspace V_min := by
  let V_tilde := compressRetainBasis V_max W
  have hVt : V_tilde.IsOrthonormalCols := isOrthonormalCols_compressRetainBasis hV hW
  by_cases hu : orthResidual V_tilde u = 0
  · have hu_mem : u ∈ colSubspace V_tilde := (orthResidual_eq_zero_iff_mem_colSubspace hVt u).mp hu
    have hlt : Module.finrank ℝ (colSubspace V_tilde) <
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [colSubspace_def,
        LinearMap.finrank_range_of_inj (isOrthonormalCols_injective_toEuclideanLin hVt)]
      simpa [finrank_euclideanSpace_fin] using hrn
    have horth_ne : (colSubspace V_tilde)ᗮ ≠ ⊥ := fun hbot ↦ by
      have hadd := Submodule.finrank_add_finrank_orthogonal (colSubspace V_tilde)
      rw [hbot, finrank_bot, add_zero] at hadd; exact hlt.ne hadd
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    let v : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
    have hv_orth : V_tildeᵀ.toEuclideanLin v = 0 := ext_inner_left ℝ fun z ↦ by
      rw [inner_zero_right, ← inner_toEuclideanLin_left_eq, real_inner_smul_right,
        (Submodule.mem_orthogonal (colSubspace V_tilde) w).mp hw_mem _ ⟨z, rfl⟩, mul_zero]
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    exact ⟨appendBasisCol V_tilde v, isOrthonormalCols_appendBasisCol hVt hv_orth hv_norm,
      by rw [colSubspace_appendBasisCol]; exact le_sup_left,
      by rw [colSubspace_appendBasisCol]; exact Submodule.mem_sup_left hu_mem⟩
  · exact ⟨compressStep V_max W u, (isOrthonormalCols_compressStep hV hW hu).1,
      colSubspace_le_expandBasisWithResidual V_tilde u,
      (isOrthonormalCols_compressStep hV hW hu).2⟩
end CompressionAndTruncatedSVD

/-! ### 5. Algorithmic Subspace Steps and Monotone Objective Decrease -/

section AlgorithmicMonotonicity
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

/-- Single subspace majorization–minimization step on $S \subseteq \mathbb{R}^n$. -/
def IsMmGksSubspaceStep {m n d : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (Ψ : Matrix (Fin d) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (eps lam : ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (u_k uNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  u_k ∈ S ∧ uNext ∈ S ∧ IsMinOn (quadraticMajorant H Ψ b eps lam u_k) S uNext
theorem isMmGksSubspaceStep_def {m n d : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (Ψ : Matrix (Fin d) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (eps lam : ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (u_k uNext : EuclideanSpace ℝ (Fin n)) :
    IsMmGksSubspaceStep H Ψ b eps lam S u_k uNext ↔
      u_k ∈ S ∧ uNext ∈ S ∧ IsMinOn (quadraticMajorant H Ψ b eps lam u_k) S uNext := Iff.rfl
@[simp, grind =] theorem isMmGksSubspaceStep_iff {m n d : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin d) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {eps lam : ℝ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {u_k uNext : EuclideanSpace ℝ (Fin n)} :
    IsMmGksSubspaceStep H Ψ b eps lam S u_k uNext ↔
      u_k ∈ S ∧ uNext ∈ S ∧ IsMinOn (quadraticMajorant H Ψ b eps lam u_k) S uNext := Iff.rfl

/-- Solving the QR-reduced stacked least-squares problem for $z$ when
$u^{(k)} \in \mathrm{colSubspace}(V)$ yields `IsMmGksSubspaceStep` for $V z$. -/
theorem isMmGksSubspaceStep_of_isLeastSquaresSol {m n d rA rPsi l : ℕ}
    {H : Matrix (Fin m) (Fin n) ℝ} {Ψ : Matrix (Fin d) (Fin n) ℝ} {V : Matrix (Fin n) (Fin l) ℝ}
    {Q_A : Matrix (Fin m) (Fin rA) ℝ} {R_A : Matrix (Fin rA) (Fin l) ℝ}
    {Q_Psi : Matrix (Fin d) (Fin rPsi) ℝ} {R_Psi : Matrix (Fin rPsi) (Fin l) ℝ}
    (b : EuclideanSpace ℝ (Fin m)) (eps : ℝ) {lam : ℝ} {u_k : EuclideanSpace ℝ (Fin n)}
    (hu_k : u_k ∈ colSubspace V) (hQ_A : Q_A.IsOrthonormalCols) (hQR_A : H * V = Q_A * R_A)
    (hQ_Psi : Q_Psi.IsOrthonormalCols)
    (hQR_Psi : majorantWeights Ψ eps u_k * Ψ * V = Q_Psi * R_Psi) (hlam : 0 ≤ lam)
    {z : EuclideanSpace ℝ (Fin l)}
    (hz : (reducedStackedMatrix R_A R_Psi lam).IsLeastSquaresSol (reducedStackedRhs Q_A b) z) :
    IsMmGksSubspaceStep H Ψ b eps lam (colSubspace V) u_k (V.toEuclideanLin z) :=
  ⟨hu_k, toEuclideanLin_mem_colSubspace V z, isMinOn_colSubspace_of_reduced_min H Ψ b eps lam u_k V
    ((isMinOn_quadraticMajorant_subspace_iff_isLeastSquaresSol b eps u_k
      hQ_A hQR_A hQ_Psi hQR_Psi hlam z).mpr hz)⟩
/-- **Single-step MM-GKS monotonic descent** for $\varepsilon \ne 0$ and $\lambda \ge 0$. -/
theorem linearObjective_le_of_isMmGksSubspaceStep {m n d : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin d) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {eps lam : ℝ}
    (heps : eps ≠ 0) (hlam : 0 ≤ lam) {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {u_k uNext : EuclideanSpace ℝ (Fin n)} (hstep : IsMmGksSubspaceStep H Ψ b eps lam S u_k uNext) :
    linearObjective H Ψ b eps lam uNext ≤ linearObjective H Ψ b eps lam u_k :=
  linearObjective_le_of_quadraticMajorant_le H Ψ b heps hlam (hstep.2.2 hstep.1)
/-- **Quantitative subspace MM-GKS gradient descent bound** when $r^{(k)} \in S$ and
$\|Q^{(k)}\|_2 \le \mu$. -/
theorem linearObjective_le_sub_of_isMmGksSubspaceStep {m n d : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin d) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {eps lam μ : ℝ}
    (heps : eps ≠ 0) (hlam : 0 ≤ lam) (hμ : 0 < μ) {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {u_k uNext : EuclideanSpace ℝ (Fin n)} (hstep : IsMmGksSubspaceStep H Ψ b eps lam S u_k uNext)
    (hr_mem : linearObjectiveGrad H Ψ b eps lam u_k ∈ S)
    (hM : ‖majorantHessian H Ψ eps lam u_k‖ ≤ μ) :
    linearObjective H Ψ b eps lam uNext ≤
      linearObjective H Ψ b eps lam u_k -
        ‖linearObjectiveGrad H Ψ b eps lam u_k‖ ^ 2 / (2 * μ) := by
  by_cases hr : linearObjectiveGrad H Ψ b eps lam u_k = 0
  · simp only [hr, norm_zero, zero_pow two_ne_zero, zero_div, sub_zero]
    exact linearObjective_le_of_isMmGksSubspaceStep heps hlam hstep
  · let r := linearObjectiveGrad H Ψ b eps lam u_k
    let α := ‖r‖ ^ 2 / ⟪r, (majorantHessian H Ψ eps lam u_k).toEuclideanLin r⟫_ℝ
    have hmin_le : quadraticMajorant H Ψ b eps lam u_k uNext ≤
        quadraticMajorant H Ψ b eps lam u_k (u_k - α • r) :=
      hstep.2.2 (S.sub_mem hstep.1 (S.smul_mem α hr_mem))
    have hls := quadraticMajorant_exactLineSearch_le H Ψ b eps hlam hM hr; dsimp only at hls
    have hmaj := linearObjective_le_quadraticMajorant H Ψ b heps hlam u_k uNext
    have htan := quadraticMajorant_self H Ψ b heps lam u_k
    have hpos : 0 < 2 * μ := by positivity
    linarith
/-- **Monotone objective decrease of MM-GKS / Enlarge (`Antitone`).** -/
theorem mmgks_monotone_antitone {m n d : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin d) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {eps lam : ℝ} (heps : eps ≠ 0) (hlam : 0 ≤ lam)
    (S : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (u : ℕ → EuclideanSpace ℝ (Fin n))
    (hstep : ∀ k, IsMmGksSubspaceStep H Ψ b eps lam (S k) (u k) (u (k + 1))) :
    Antitone (fun k ↦ linearObjective H Ψ b eps lam (u k)) :=
  antitone_nat_of_succ_le fun k ↦ linearObjective_le_of_isMmGksSubspaceStep heps hlam (hstep k)

/-- Finite $s$-step `Enlarge` trajectory from $u_0 \in S_0$ to $u_{\mathrm{final}}$. -/
def IsEnlargeTrajectory {m n d : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (Ψ : Matrix (Fin d) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (eps lam : ℝ)
    (S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (u₀ uFinal : EuclideanSpace ℝ (Fin n)) : Prop :=
  u₀ ∈ S₀ ∧ ∃ (uInner : Fin (s + 1) → EuclideanSpace ℝ (Fin n))
      (SInner : Fin s → Submodule ℝ (EuclideanSpace ℝ (Fin n))),
    uInner 0 = u₀ ∧ uInner (Fin.last s) = uFinal ∧ (∀ h : 0 < s, S₀ ≤ SInner ⟨0, h⟩) ∧
      ∀ k : Fin s, IsMmGksSubspaceStep H Ψ b eps lam (SInner k)
        (uInner (Fin.castSucc k)) (uInner (Fin.succ k))
theorem isEnlargeTrajectory_def {m n d : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (Ψ : Matrix (Fin d) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (eps lam : ℝ)
    (S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (u₀ uFinal : EuclideanSpace ℝ (Fin n)) :
    IsEnlargeTrajectory H Ψ b eps lam S₀ s u₀ uFinal ↔
      u₀ ∈ S₀ ∧ ∃ (uInner : Fin (s + 1) → EuclideanSpace ℝ (Fin n))
          (SInner : Fin s → Submodule ℝ (EuclideanSpace ℝ (Fin n))),
        uInner 0 = u₀ ∧ uInner (Fin.last s) = uFinal ∧ (∀ h : 0 < s, S₀ ≤ SInner ⟨0, h⟩) ∧
          ∀ k : Fin s, IsMmGksSubspaceStep H Ψ b eps lam (SInner k)
            (uInner (Fin.castSucc k)) (uInner (Fin.succ k)) := Iff.rfl

/-- Every `IsEnlargeTrajectory` monotonically decreases `linearObjective`. -/
theorem linearObjective_le_of_isEnlargeTrajectory {m n d : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin d) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {eps lam : ℝ}
    (heps : eps ≠ 0) (hlam : 0 ≤ lam) {S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    {u₀ uFinal : EuclideanSpace ℝ (Fin n)}
    (henl : IsEnlargeTrajectory H Ψ b eps lam S₀ s u₀ uFinal) :
    linearObjective H Ψ b eps lam uFinal ≤ linearObjective H Ψ b eps lam u₀ := by
  rcases henl with ⟨_, uInner, SInner, hu0, huF, _, hsteps⟩
  have hanti : Antitone (fun j : Fin (s + 1) ↦ linearObjective H Ψ b eps lam (uInner j)) :=
    Fin.antitone_iff_succ_le.mpr fun k ↦
      linearObjective_le_of_isMmGksSubspaceStep heps hlam (hsteps k)
  rw [← hu0, ← huF]; exact hanti (Fin.zero_le (Fin.last s))

section EnlargeDefs
variable {m n d l : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin d) (Fin n) ℝ)

/-- Stacked least-squares matrix $\begin{bmatrix} H V \\ \sqrt{\lambda}\, P(u)\Psi V \end{bmatrix}$
for a single `Enlarge` step. -/
noncomputable def enlargeSubproblemMatrix (eps lam : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin l) ℝ) : Matrix (Fin m ⊕ Fin d) (Fin l) ℝ :=
  reducedStackedMatrix (H * V) (majorantWeights Ψ eps u * Ψ * V) lam
theorem enlargeSubproblemMatrix_def (eps lam : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin l) ℝ) :
    enlargeSubproblemMatrix H Ψ eps lam u V =
      reducedStackedMatrix (H * V) (majorantWeights Ψ eps u * Ψ * V) lam := rfl

/-- Stacked right-hand side $\begin{bmatrix} b \\ 0 \end{bmatrix}$ for a single `Enlarge` step. -/
noncomputable def enlargeSubproblemRhs {m d : ℕ} (b : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m ⊕ Fin d) :=
  reducedStackedRhs (rPsi := d) (1 : Matrix (Fin m) (Fin m) ℝ) b
theorem enlargeSubproblemRhs_def {m d : ℕ} (b : EuclideanSpace ℝ (Fin m)) :
    enlargeSubproblemRhs (d := d) b =
      reducedStackedRhs (rPsi := d) (1 : Matrix (Fin m) (Fin m) ℝ) b := rfl

section EnlargeStep
variable (b : EuclideanSpace ℝ (Fin m)) (eps lam : ℝ) (u : EuclideanSpace ℝ (Fin n))
  (V : Matrix (Fin n) (Fin l) ℝ)

/-- Minimum-norm projected least-squares coefficients $z^*$ of a single `Enlarge` step. -/
noncomputable def enlargeProjectedCoeff : EuclideanSpace ℝ (Fin l) :=
  (enlargeSubproblemMatrix H Ψ eps lam u V).pinv.toEuclideanLin (enlargeSubproblemRhs (d := d) b)
theorem enlargeProjectedCoeff_def :
    enlargeProjectedCoeff H Ψ b eps lam u V =
      (enlargeSubproblemMatrix H Ψ eps lam u V).pinv.toEuclideanLin
        (enlargeSubproblemRhs (d := d) b) := rfl

/-- Projected next iterate $V z^*$ of a single `Enlarge` step. -/
noncomputable def enlargeStepIterate : EuclideanSpace ℝ (Fin n) :=
  V.toEuclideanLin (enlargeProjectedCoeff H Ψ b eps lam u V)
theorem enlargeStepIterate_def :
    enlargeStepIterate H Ψ b eps lam u V =
      V.toEuclideanLin (enlargeProjectedCoeff H Ψ b eps lam u V) := rfl

/-- Normal-equation residual $Q(u) u_{\mathrm{next}} - H^\top b$ of a single `Enlarge` step. -/
noncomputable def enlargeStepResidual : EuclideanSpace ℝ (Fin n) :=
  (majorantHessian H Ψ eps lam u).toEuclideanLin (enlargeStepIterate H Ψ b eps lam u V) -
    Hᵀ.toEuclideanLin b
theorem enlargeStepResidual_def :
    enlargeStepResidual H Ψ b eps lam u V =
      (majorantHessian H Ψ eps lam u).toEuclideanLin (enlargeStepIterate H Ψ b eps lam u V) -
        Hᵀ.toEuclideanLin b := rfl

/-- Expanded basis $[V, \|r_\perp\|_2^{-1} r_\perp]$ of a single `Enlarge` step. -/
noncomputable def enlargeStepBasis : Matrix (Fin n) (Fin (l + 1)) ℝ :=
  expandBasisWithResidual V (enlargeStepResidual H Ψ b eps lam u V)
theorem enlargeStepBasis_def :
    enlargeStepBasis H Ψ b eps lam u V =
      expandBasisWithResidual V (enlargeStepResidual H Ψ b eps lam u V) := rfl

/-- `enlargeProjectedCoeff` solves the stacked least-squares subproblem. -/
theorem enlargeProjectedCoeff_isLeastSquaresSol :
    (enlargeSubproblemMatrix H Ψ eps lam u V).IsLeastSquaresSol
      (enlargeSubproblemRhs (d := d) b) (enlargeProjectedCoeff H Ψ b eps lam u V) :=
  Matrix.isLeastSquaresSol_pinv _ _

/-- `enlargeStepIterate` lies in the expanded column subspace
`colSubspace (enlargeStepBasis ...)`. -/
theorem enlargeStepIterate_mem_colSubspace_enlargeStepBasis :
    enlargeStepIterate H Ψ b eps lam u V ∈
      colSubspace (enlargeStepBasis H Ψ b eps lam u V) :=
  colSubspace_le_expandBasisWithResidual _ _ (toEuclideanLin_mem_colSubspace V _)

/-- `enlargeStepResidual` lies in the expanded column subspace
`colSubspace (enlargeStepBasis ...)`. -/
theorem enlargeStepResidual_mem_colSubspace_enlargeStepBasis :
    enlargeStepResidual H Ψ b eps lam u V ∈
      colSubspace (enlargeStepBasis H Ψ b eps lam u V) :=
  mem_colSubspace_expandBasisWithResidual V _
end EnlargeStep

/-- `enlargeStepIterate` minimizes `quadraticMajorant` over `colSubspace V`. -/
theorem isMinOn_quadraticMajorant_enlargeStepIterate (b : EuclideanSpace ℝ (Fin m)) (eps : ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (u : EuclideanSpace ℝ (Fin n)) (V : Matrix (Fin n) (Fin l) ℝ) :
    IsMinOn (quadraticMajorant H Ψ b eps lam u) (colSubspace V)
      (enlargeStepIterate H Ψ b eps lam u V) :=
  isMinOn_colSubspace_of_reduced_min H Ψ b eps lam u V
    ((isMinOn_quadraticMajorant_subspace_iff_isLeastSquaresSol b eps u
      Matrix.isOrthonormalCols_one (Matrix.one_mul _).symm
      Matrix.isOrthonormalCols_one (Matrix.one_mul _).symm hlam _).mpr
      (enlargeProjectedCoeff_isLeastSquaresSol H Ψ b eps lam u V))

/-- Whenever $u \in \mathrm{colSubspace}(V)$, `enlargeStepIterate` is an `IsMmGksSubspaceStep`. -/
theorem isMmGksSubspaceStep_enlargeStepIterate (b : EuclideanSpace ℝ (Fin m)) (eps : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) {u : EuclideanSpace ℝ (Fin n)} {V : Matrix (Fin n) (Fin l) ℝ}
    (hu : u ∈ colSubspace V) :
    IsMmGksSubspaceStep H Ψ b eps lam (colSubspace V) u (enlargeStepIterate H Ψ b eps lam u V) :=
  isMmGksSubspaceStep_of_isLeastSquaresSol b eps hu
    Matrix.isOrthonormalCols_one (Matrix.one_mul _).symm
    Matrix.isOrthonormalCols_one (Matrix.one_mul _).symm hlam
    (enlargeProjectedCoeff_isLeastSquaresSol H Ψ b eps lam u V)
end EnlargeDefs

section EnlargeQR
variable {m n d rA rPsi l : ℕ} {H : Matrix (Fin m) (Fin n) ℝ} {Ψ : Matrix (Fin d) (Fin n) ℝ}
  {V : Matrix (Fin n) (Fin l) ℝ} {Q_A : Matrix (Fin m) (Fin rA) ℝ}
  {R_A : Matrix (Fin rA) (Fin l) ℝ} {Q_Psi : Matrix (Fin d) (Fin rPsi) ℝ}
  {R_Psi : Matrix (Fin rPsi) (Fin l) ℝ}

/-- `enlargeProjectedCoeff` agrees with the minimum-norm least-squares solution of any thin-QR
reduction $(Q_A, R_A)$ and $(Q_\Psi, R_\Psi)$. -/
theorem enlargeProjectedCoeff_eq_qr_pinv (b : EuclideanSpace ℝ (Fin m)) (eps : ℝ) {lam : ℝ}
    (u : EuclideanSpace ℝ (Fin n)) (hQ_A : Q_A.IsOrthonormalCols) (hQR_A : H * V = Q_A * R_A)
    (hQ_Psi : Q_Psi.IsOrthonormalCols) (hQR_Psi : majorantWeights Ψ eps u * Ψ * V = Q_Psi * R_Psi)
    (hlam : 0 ≤ lam) :
    enlargeProjectedCoeff H Ψ b eps lam u V =
      (reducedStackedMatrix R_A R_Psi lam).pinv.toEuclideanLin (reducedStackedRhs Q_A b) := by
  have hiff : ∀ z : EuclideanSpace ℝ (Fin l),
      (enlargeSubproblemMatrix H Ψ eps lam u V).IsLeastSquaresSol
          (enlargeSubproblemRhs (d := d) b) z ↔
        (reducedStackedMatrix R_A R_Psi lam).IsLeastSquaresSol (reducedStackedRhs Q_A b) z :=
    fun z ↦
      (isMinOn_quadraticMajorant_subspace_iff_isLeastSquaresSol b eps u
        Matrix.isOrthonormalCols_one (Matrix.one_mul _).symm
        Matrix.isOrthonormalCols_one (Matrix.one_mul _).symm hlam z).symm.trans
      (isMinOn_quadraticMajorant_subspace_iff_isLeastSquaresSol b eps u
        hQ_A hQR_A hQ_Psi hQR_Psi hlam z)
  have hz₁_qr := (hiff _).mp (enlargeProjectedCoeff_isLeastSquaresSol H Ψ b eps lam u V)
  have hz₂_full := (hiff _).mpr (Matrix.isLeastSquaresSol_pinv _ _)
  have hnorm : ‖enlargeProjectedCoeff H Ψ b eps lam u V‖ =
      ‖(reducedStackedMatrix R_A R_Psi lam).pinv.toEuclideanLin (reducedStackedRhs Q_A b)‖ :=
    le_antisymm (Matrix.norm_pinv_toEuclideanLin_le hz₂_full)
      (Matrix.norm_pinv_toEuclideanLin_le hz₁_qr)
  exact (Matrix.norm_eq_norm_pinv_iff_eq hz₁_qr).mp hnorm

/-- Closed-form normal-equation formula for `enlargeProjectedCoeff` under any thin-QR reduction
whose projected Gram matrix is a unit. -/
theorem enlargeProjectedCoeff_eq_qr_inv_of_isUnit (b : EuclideanSpace ℝ (Fin m)) (eps : ℝ) {lam : ℝ}
    (u : EuclideanSpace ℝ (Fin n)) (hQ_A : Q_A.IsOrthonormalCols) (hQR_A : H * V = Q_A * R_A)
    (hQ_Psi : Q_Psi.IsOrthonormalCols) (hQR_Psi : majorantWeights Ψ eps u * Ψ * V = Q_Psi * R_Psi)
    (hlam : 0 ≤ lam) (hG : IsUnit (R_Aᵀ * R_A + lam • (R_Psiᵀ * R_Psi))) :
    (enlargeProjectedCoeff H Ψ b eps lam u V).ofLp =
      (R_Aᵀ * R_A + lam • (R_Psiᵀ * R_Psi))⁻¹ *ᵥ (R_Aᵀ *ᵥ (Q_Aᵀ *ᵥ b.ofLp)) := by
  rw [enlargeProjectedCoeff_eq_qr_pinv b eps u hQ_A hQR_A hQ_Psi hQR_Psi hlam]
  exact (isLeastSquaresSol_reducedStacked_eq_inv_of_isUnit Q_A R_A R_Psi b hlam hG _).mp
    (Matrix.isLeastSquaresSol_pinv _ _)
end EnlargeQR
end AlgorithmicMonotonicity

end Papers.arxiv_2605_06336
end
