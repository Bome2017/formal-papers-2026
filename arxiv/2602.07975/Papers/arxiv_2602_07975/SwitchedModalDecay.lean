module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Chen, Tao Liu, Jie Huang,
   "Leader-following Consensus over Jointly Connected Switching Networks is Achievable for
   Exponentially Unstable Linear Systems", arXiv:2602.07975 (v1), https://arxiv.org/abs/2602.07975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07975.SwitchedSystemSolution
public import Papers.arxiv_2602_07975.PolynomialGramianBound

import PaperLib.Analysis.Matrix.HadamardProduct
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Modal Decomposition, Closed-Form Switched Transition Operators, and Global Exponential Decay

This module formalizes the orthogonal modal decomposition of the linear switched system
`\eqref{eq-bar-x-rewrite}` (and its dual `\eqref{eq-bar-eta}`), the closed-form product expressions
`\eqref{eq-bar-x-solution-Xi}` and `\eqref{eq-bar-eta-expression}`, the multi-epoch contraction
engine, and global exponential trajectory decay `\eqref{eq-ratio-Xi}`–`\eqref{eq-prod-Xi}` under
standard Lean axioms:

1. **Modal coordinate transform and closed-form transition matrix**: `barQMatrix`,
   `barGammaMatrix`, `generalModalPencil`, `psiMatrix`, `generalPhiMatrix`, `generalXiMatrix`,
   `hatX1Coord`, `hatX2Coord`, `hasDerivAt_hatX1Coord_and_hatX2Coord`,
   `hatX1Coord_and_hatX2Coord_eq_exp`, `exp_switchedModeMatrix_eq_generalXiMatrix`, and
   `IsSwitchedErrorSolution.eq_generalXiMatrix_leftProd`.
2. **Operator norm bounds, epoch contraction, and global exponential decay**: `psiMatrix_norm_le`,
   `psiMatrix_leftProd_eq`, `psiMatrix_leftProd_norm_le`, `generalPhiMatrix_norm_le`,
   `l2_opNorm_reindex`, `xi_single_step_norm_le`, `generalXiMatrix_epoch_contraction`, and
   `generalXiMatrix_trajectory_exp_decay`.

## Main declarations (`Papers.arxiv_2602_07975`)

- `barQMatrix`, `barGammaMatrix`, `l2_opNorm_barGammaMatrix_le_one`,
  `l2_opNorm_barGammaMatrix_transpose_le_one`.
- `generalModalPencil`, `psiMatrix`, `generalPhiMatrix`, `generalXiMatrix`, `hatX1Coord`,
  `hatX2Coord`, `reconstruct_from_hatX1_hatX2`, `hasDerivAt_hatX1Coord_and_hatX2Coord`,
  `hatX1Coord_and_hatX2Coord_eq_exp`, `exp_switchedModeMatrix_eq_generalXiMatrix`,
  `IsSwitchedErrorSolution.eq_generalXiMatrix_leftProd`.
- `psiMatrix_norm_le`, `psiMatrix_leftProd_eq`, `psiMatrix_leftProd_norm_le`,
  `generalPhiMatrix_norm_le`, `l2_opNorm_reindex`, `xi_single_step_norm_le`,
  `generalXiMatrix_epoch_contraction`, `generalXiMatrix_trajectory_exp_decay`.

## Source correspondence

- `Leader_Following_Consensus_Unstable_A_ArXiv_0319.tex`
  (`arXiv:2602.07975v1`), Section IV-A, Section IV-C, and Section V.

## Formalization notes

See `Papers/arxiv_2602_07975/PolynomialGramianBound.lean`.
-/

public section

open Filter Finset Function MeasureTheory Matrix Topology
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2602_07975

/-! ### 1. Modal Coordinate Transform and Closed-Form Switched Exponential -/

section ModalDecomposition

/-- Lifted kernel eigenmatrix $\bar{Q}_{\sigma(t_j)} = Q_{\sigma(t_j)} \otimes I_n$ on interval
$[t_j, t_{j+1})$. -/
noncomputable def barQMatrix {N n₀ : ℕ} (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S) (n j : ℕ) :
    Matrix (Fin N × Fin n)
      (Fin (nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
        (isSymm_leaderFollowerMatrix net S hS hund j)) × Fin n) ℝ :=
  eigenvectorQ (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
    (isSymm_leaderFollowerMatrix net S hS hund j) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional unfolding of `barQMatrix`. -/
theorem barQMatrix_def {N n₀ : ℕ} (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S) (n j : ℕ) :
    barQMatrix net S hS hund n j =
      eigenvectorQ (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
        (isSymm_leaderFollowerMatrix net S hS hund j) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Lifted nonzero-eigenspace matrix $\bar{\Gamma}_{\sigma(t_j)} = \Gamma_{\sigma(t_j)} \otimes
I_n$. -/
noncomputable def barGammaMatrix {N n₀ : ℕ} (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S) (n j : ℕ) :
    Matrix (Fin N × Fin n)
      (Fin (N - nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
        (isSymm_leaderFollowerMatrix net S hS hund j)) × Fin n) ℝ :=
  eigenvectorGamma (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
    (isSymm_leaderFollowerMatrix net S hS hund j) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional unfolding of `barGammaMatrix`. -/
theorem barGammaMatrix_def {N n₀ : ℕ} (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S) (n j : ℕ) :
    barGammaMatrix net S hS hund n j =
      eigenvectorGamma (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
        (isSymm_leaderFollowerMatrix net S hS hund j) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Orthonormality of columns of `barQMatrix`: `barQMatrixᵀ * barQMatrix = 1`. -/
theorem barQMatrix_transpose_mul_self {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (n j : ℕ) : (barQMatrix net S hS hund n j)ᵀ * barQMatrix net S hS hund n j = 1 := by
  rw [barQMatrix_def, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, eigenvectorQ_transpose_mul_self, Matrix.mul_one,
    Matrix.one_kronecker_one]

/-- Orthonormality of columns of `barGammaMatrix`: `barGammaMatrixᵀ * barGammaMatrix = 1`. -/
theorem barGammaMatrix_transpose_mul_self {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (n j : ℕ) : (barGammaMatrix net S hS hund n j)ᵀ * barGammaMatrix net S hS hund n j = 1 := by
  rw [barGammaMatrix_def, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, eigenvectorGamma_transpose_mul_self, Matrix.mul_one,
    Matrix.one_kronecker_one]

/-- Cross-orthogonality `barQMatrixᵀ * barGammaMatrix = 0`. -/
theorem barQMatrix_transpose_mul_barGammaMatrix {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (n j : ℕ) : (barQMatrix net S hS hund n j)ᵀ * barGammaMatrix net S hS hund n j = 0 := by
  rw [barQMatrix_def, barGammaMatrix_def, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, eigenvectorQ_transpose_mul_eigenvectorGamma, Matrix.mul_one,
    Matrix.zero_kronecker]

/-- Cross-orthogonality `barGammaMatrixᵀ * barQMatrix = 0`. -/
theorem barGammaMatrix_transpose_mul_barQMatrix {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (n j : ℕ) : (barGammaMatrix net S hS hund n j)ᵀ * barQMatrix net S hS hund n j = 0 := by
  rw [← Matrix.transpose_transpose (_ * _), Matrix.transpose_mul, Matrix.transpose_transpose,
    barQMatrix_transpose_mul_barGammaMatrix, Matrix.transpose_zero]

/-- Resolution of the identity `(P_{σ(t_j)} ⊗ₖ I_n) + barGammaMatrix * barGammaMatrixᵀ = 1`. -/
theorem orthProj_kronecker_add_barGammaMatrix_mul_transpose {N n₀ : ℕ}
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (n j : ℕ) :
    kernelProjSeq net S hS hund j ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
      barGammaMatrix net S hS hund n j * (barGammaMatrix net S hS hund n j)ᵀ = 1 := by
  rw [kernelProjSeq_def, barGammaMatrix_def, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.add_kronecker,
    orthProjKer_add_gamma_mul_transpose, Matrix.one_kronecker_one]

private lemma l2_opNorm_le_one_of_transpose_mul_self_eq_one {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    {U : Matrix ι κ ℝ} (hU : Uᵀ * U = 1) : ‖U‖ ≤ 1 := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hiso : (U *ᵥ x.ofLp) ⬝ᵥ (U *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU,
      Matrix.one_mulVec]
  have hclm : ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := κ) ≪≫ₗ
      LinearMap.toContinuousLinearMap) U) x = (EuclideanSpace.equiv ι ℝ).symm (U *ᵥ x.ofLp) := by
    ext i; simp [Matrix.toLpLin_apply]
  have hlhs : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := κ) ≪≫ₗ
      LinearMap.toContinuousLinearMap) U) x‖ ^ 2 = (U *ᵥ x.ofLp) ⬝ᵥ (U *ᵥ x.ofLp) := by
    rw [hclm, EuclideanSpace.norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Real.norm_eq_abs, sq]
  have hrhs : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hlhs, hrhs, hiso]

/-- Euclidean operator norm bound `‖barGammaMatrix net S hS hund n j‖ ≤ 1`. -/
theorem l2_opNorm_barGammaMatrix_le_one {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (n j : ℕ) : ‖barGammaMatrix net S hS hund n j‖ ≤ 1 :=
  l2_opNorm_le_one_of_transpose_mul_self_eq_one
    (barGammaMatrix_transpose_mul_self net S hS hund n j)

private lemma l2_opNorm_transpose_le_one_of_add_orth {ι κ₀ κ₁ : Type*}
    [Fintype ι] [Fintype κ₀] [Fintype κ₁] [DecidableEq ι]
    {Q : Matrix ι κ₀ ℝ} {G : Matrix ι κ₁ ℝ} (hsum : Q * Qᵀ + G * Gᵀ = 1) : ‖Gᵀ‖ ≤ 1 := by
  classical
  have hpyth : ∀ v : ι → ℝ,
      (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v) + (Gᵀ *ᵥ v) ⬝ᵥ (Gᵀ *ᵥ v) = v ⬝ᵥ v := fun v ↦ by
    have hq : (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v) = v ⬝ᵥ ((Q * Qᵀ) *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, dotProduct_comm]
    have hg : (Gᵀ *ᵥ v) ⬝ᵥ (Gᵀ *ᵥ v) = v ⬝ᵥ ((G * Gᵀ) *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, dotProduct_comm]
    rw [hq, hg, ← dotProduct_add, ← Matrix.add_mulVec, hsum, Matrix.one_mulVec]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hq_nn : 0 ≤ (Qᵀ *ᵥ z.ofLp) ⬝ᵥ (Qᵀ *ᵥ z.ofLp) := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hclm : ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := κ₁) (n := ι) ≪≫ₗ
      LinearMap.toContinuousLinearMap) Gᵀ) z =
      (EuclideanSpace.equiv κ₁ ℝ).symm (Gᵀ *ᵥ z.ofLp) := by
    ext i; simp [Matrix.toLpLin_apply]
  have hlhs : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := κ₁) (n := ι) ≪≫ₗ
      LinearMap.toContinuousLinearMap) Gᵀ) z‖ ^ 2 = (Gᵀ *ᵥ z.ofLp) ⬝ᵥ (Gᵀ *ᵥ z.ofLp) := by
    rw [hclm, EuclideanSpace.norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]
  have hrhs : ‖z‖ ^ 2 = z.ofLp ⬝ᵥ z.ofLp := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hlhs, hrhs]
  linarith [hpyth z.ofLp]

/-- Euclidean operator norm bound `‖(barGammaMatrix net S hS hund n j)ᵀ‖ ≤ 1`. -/
theorem l2_opNorm_barGammaMatrix_transpose_le_one {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (n j : ℕ) : ‖(barGammaMatrix net S hS hund n j)ᵀ‖ ≤ 1 := by
  have hP_eq : barQMatrix net S hS hund n j * (barQMatrix net S hS hund n j)ᵀ =
      kernelProjSeq net S hS hund j ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [kernelProjSeq_def, orthProjKer_def, barQMatrix_def, ← Matrix.kroneckerMap_transpose,
      Matrix.transpose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  refine l2_opNorm_transpose_le_one_of_add_orth (Q := barQMatrix net S hS hund n j) ?_
  rw [hP_eq, orthProj_kronecker_add_barGammaMatrix_mul_transpose]

/-- Block-diagonal modal pencil
$M_j = \mathrm{diag}\{A - \lambda_{n_j+1}^{(j)} G_{\mathrm{cpl}}, \dots, A - \lambda_N^{(j)}
G_{\mathrm{cpl}}\}$ ( for $G_{\mathrm{cpl}} = B K$ and $M_j'$ for
$G_{\mathrm{cpl}} = L C$). -/
noncomputable def generalModalPencil {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (A Gcpl : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    Matrix
      (Fin (N - nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
        (isSymm_leaderFollowerMatrix net S hS hund j)) × Fin n)
      (Fin (N - nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
        (isSymm_leaderFollowerMatrix net S hS hund j)) × Fin n) ℝ :=
  blockDiagMatrix fun b ↦
    A - (posEigenDiag (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
      (isSymm_leaderFollowerMatrix net S hS hund j) b b) • Gcpl

/-- Definitional unfolding of `generalModalPencil`. -/
theorem generalModalPencil_def {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (A Gcpl : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    generalModalPencil net S hS hund A Gcpl j =
      blockDiagMatrix fun b ↦
        A - (posEigenDiag (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
          (isSymm_leaderFollowerMatrix net S hS hund j) b b) • Gcpl := by rfl

/-- Kronecker-pencil representation $I_{N - n_j} \otimes A - \Lambda_j \otimes G_{\mathrm{cpl}}$ of
`generalModalPencil`. -/
theorem generalModalPencil_eq_kronecker {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (A Gcpl : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    generalModalPencil net S hS hund A Gcpl j =
      (1 : Matrix
        (Fin (N - nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
          (isSymm_leaderFollowerMatrix net S hS hund j)))
        (Fin (N - nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
          (isSymm_leaderFollowerMatrix net S hS hund j))) ℝ) ⊗ₖ A -
        posEigenDiag (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
          (isSymm_leaderFollowerMatrix net S hS hund j) ⊗ₖ Gcpl := by
  let H := leaderFollowerMatrix (net.graph (S.mode (S.instants j)))
  let hH := isSymm_leaderFollowerMatrix net S hS hund j
  have hdiag : posEigenDiag H hH = Matrix.diagonal fun b ↦ posEigenDiag H hH b b := by
    ext b₁ b₂; simp [posEigenDiag_apply, Matrix.diagonal_apply]
  rw [generalModalPencil_def, ← blockDiagMatrix_eq_kronecker, ← hdiag]

/-- Uncontrolled kernel-mode propagator $\Psi_j(\tau) = P_{\sigma(t_j)} \otimes \mathrm{e}^{\tau A}$
( and ). -/
noncomputable def psiMatrix {N n₀ n : ℕ} (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (A : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (τ : ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  kernelProjSeq net S hS hund j ⊗ₖ NormedSpace.exp (τ • A)

/-- Definitional unfolding of `psiMatrix`. -/
theorem psiMatrix_def {N n₀ n : ℕ} (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (A : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (τ : ℝ) :
    psiMatrix net S hS hund A j τ =
      kernelProjSeq net S hS hund j ⊗ₖ NormedSpace.exp (τ • A) := by rfl

/-- Controlled nonzero-mode propagator
$\Phi_j(\tau) = \bar{\Gamma}_{\sigma(t_j)} \mathrm{e}^{\tau M_j} \bar{\Gamma}_{\sigma(t_j)}^\top$
( and ). -/
noncomputable def generalPhiMatrix {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (A Gcpl : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (τ : ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  barGammaMatrix net S hS hund n j *
    NormedSpace.exp (τ • generalModalPencil net S hS hund A Gcpl j) *
    (barGammaMatrix net S hS hund n j)ᵀ

/-- Definitional unfolding of `generalPhiMatrix`. -/
theorem generalPhiMatrix_def {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (A Gcpl : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (τ : ℝ) :
    generalPhiMatrix net S hS hund A Gcpl j τ =
      barGammaMatrix net S hS hund n j *
        NormedSpace.exp (τ • generalModalPencil net S hS hund A Gcpl j) *
        (barGammaMatrix net S hS hund n j)ᵀ := by rfl

/-- Total single-interval propagator $\Xi_j(\tau) = \Psi_j(\tau) + \Phi_j(\tau)$
( and ). -/
noncomputable def generalXiMatrix {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (A Gcpl : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (τ : ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  psiMatrix net S hS hund A j τ + generalPhiMatrix net S hS hund A Gcpl j τ

/-- Definitional unfolding of `generalXiMatrix`. -/
theorem generalXiMatrix_def {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (A Gcpl : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (τ : ℝ) :
    generalXiMatrix net S hS hund A Gcpl j τ =
      psiMatrix net S hS hund A j τ + generalPhiMatrix net S hS hund A Gcpl j τ := by rfl

/-- Kernel-mode coordinate $\hat{x}_1(t) = (Q_{\sigma(t_j)}^\top \otimes I_n) z(t)$ from
`\eqref{eq-x-hat}`. -/
noncomputable def hatX1Coord {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (z : ℝ → Fin N × Fin n → ℝ) (j : ℕ) (t : ℝ) :
    Fin (nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
      (isSymm_leaderFollowerMatrix net S hS hund j)) × Fin n → ℝ :=
  (barQMatrix net S hS hund n j)ᵀ *ᵥ z t

/-- Definitional unfolding of `hatX1Coord`. -/
theorem hatX1Coord_def {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (z : ℝ → Fin N × Fin n → ℝ) (j : ℕ) (t : ℝ) :
    hatX1Coord net S hS hund z j t = (barQMatrix net S hS hund n j)ᵀ *ᵥ z t := by rfl

/-- Nonzero-eigenspace coordinate $\hat{x}_2(t) = (\Gamma_{\sigma(t_j)}^\top \otimes I_n) z(t)$
from `\eqref{eq-x-hat}`. -/
noncomputable def hatX2Coord {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (z : ℝ → Fin N × Fin n → ℝ) (j : ℕ) (t : ℝ) :
    Fin (N - nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
      (isSymm_leaderFollowerMatrix net S hS hund j)) × Fin n → ℝ :=
  (barGammaMatrix net S hS hund n j)ᵀ *ᵥ z t

/-- Definitional unfolding of `hatX2Coord`. -/
theorem hatX2Coord_def {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (z : ℝ → Fin N × Fin n → ℝ) (j : ℕ) (t : ℝ) :
    hatX2Coord net S hS hund z j t = (barGammaMatrix net S hS hund n j)ᵀ *ᵥ z t := by rfl

/-- Inverse orthogonal reconstruction
$z(t) = \bar{Q}_{\sigma(t_j)} \hat{x}_1(t) + \bar{\Gamma}_{\sigma(t_j)} \hat{x}_2(t)$. -/
theorem reconstruct_from_hatX1_hatX2 {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (z : ℝ → Fin N × Fin n → ℝ) (j : ℕ) (t : ℝ) :
    barQMatrix net S hS hund n j *ᵥ hatX1Coord net S hS hund z j t +
      barGammaMatrix net S hS hund n j *ᵥ hatX2Coord net S hS hund z j t = z t := by
  have hP : barQMatrix net S hS hund n j * (barQMatrix net S hS hund n j)ᵀ =
      kernelProjSeq net S hS hund j ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [kernelProjSeq_def, orthProjKer_def, barQMatrix_def, ← Matrix.kroneckerMap_transpose,
      Matrix.transpose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hatX1Coord_def, hatX2Coord_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.add_mulVec, hP, orthProj_kronecker_add_barGammaMatrix_mul_transpose,
    Matrix.one_mulVec]

private lemma barQMatrix_transpose_mul_switchedModeMatrix {N n₀ n : ℕ}
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (A Gcpl : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    (barQMatrix net S hS hund n j)ᵀ * switchedModeMatrix net S A Gcpl j =
      ((1 : Matrix
        (Fin (nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
          (isSymm_leaderFollowerMatrix net S hS hund j)))
        (Fin (nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
          (isSymm_leaderFollowerMatrix net S hS hund j))) ℝ) ⊗ₖ A) *
        (barQMatrix net S hS hund n j)ᵀ := by
  let H := leaderFollowerMatrix (net.graph (S.mode (S.instants j)))
  let hH := isSymm_leaderFollowerMatrix net S hS hund j
  have hQH : (eigenvectorQ H hH)ᵀ * H = 0 := by
    rw [← Matrix.transpose_transpose ((eigenvectorQ H hH)ᵀ * H), Matrix.transpose_mul,
      Matrix.transpose_transpose, hH.eq, mul_eigenvectorQ, Matrix.transpose_zero]
  rw [barQMatrix_def, switchedModeMatrix_def, ← Matrix.kroneckerMap_transpose,
    Matrix.transpose_one, Matrix.mul_sub, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, hQH, Matrix.zero_kronecker, sub_zero, Matrix.mul_one,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

private lemma barGammaMatrix_transpose_mul_switchedModeMatrix {N n₀ n : ℕ}
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (A Gcpl : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    (barGammaMatrix net S hS hund n j)ᵀ * switchedModeMatrix net S A Gcpl j =
      generalModalPencil net S hS hund A Gcpl j * (barGammaMatrix net S hS hund n j)ᵀ := by
  let H := leaderFollowerMatrix (net.graph (S.mode (S.instants j)))
  let hH := isSymm_leaderFollowerMatrix net S hS hund j
  have hGH : (eigenvectorGamma H hH)ᵀ * H = posEigenDiag H hH * (eigenvectorGamma H hH)ᵀ := by
    calc (eigenvectorGamma H hH)ᵀ * H
        = (H * eigenvectorGamma H hH)ᵀ := by rw [Matrix.transpose_mul, hH.eq]
      _ = (eigenvectorGamma H hH * posEigenDiag H hH)ᵀ := by rw [mul_eigenvectorGamma]
      _ = posEigenDiag H hH * (eigenvectorGamma H hH)ᵀ := by
          rw [Matrix.transpose_mul, posEigenDiag_def, Matrix.diagonal_transpose]
  rw [generalModalPencil_eq_kronecker, barGammaMatrix_def, switchedModeMatrix_def,
    ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]
  congr 2

/-- Decoupled modal ODEs `\eqref{eq-x1x2}` on $(t_j, t_{j+1})$:
$\dot{\hat{x}}_1(t) = (I_{n_j} \otimes A)\hat{x}_1(t)$ and
$\dot{\hat{x}}_2(t) = M_j \hat{x}_2(t)$. -/
theorem hasDerivAt_hatX1Coord_and_hatX2Coord {N n₀ n : ℕ}
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {A Gcpl : Matrix (Fin n) (Fin n) ℝ}
    {z : ℝ → Fin N × Fin n → ℝ} (hz : IsSwitchedErrorSolution net S A Gcpl z)
    (j : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (S.instants j) (S.instants (j + 1))) :
    HasDerivAt (hatX1Coord net S hS hund z j)
      (((1 : Matrix
        (Fin (nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
          (isSymm_leaderFollowerMatrix net S hS hund j)))
        (Fin (nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
          (isSymm_leaderFollowerMatrix net S hS hund j))) ℝ) ⊗ₖ A) *ᵥ
        hatX1Coord net S hS hund z j t) t ∧
    HasDerivAt (hatX2Coord net S hS hund z j)
      (generalModalPencil net S hS hund A Gcpl j *ᵥ hatX2Coord net S hS hund z j t) t := by
  have hzd := (isSwitchedErrorSolution_iff.mp hz).2 j t ht
  let LQ := (barQMatrix net S hS hund n j)ᵀ.mulVecLin.toContinuousLinearMap
  let LG := (barGammaMatrix net S hS hund n j)ᵀ.mulVecLin.toContinuousLinearMap
  constructor
  · have h1 := LQ.hasFDerivAt.comp_hasDerivAt t hzd
    have hval : LQ (switchedModeMatrix net S A Gcpl j *ᵥ z t) =
        ((1 ⊗ₖ A) *ᵥ hatX1Coord net S hS hund z j t) := by
      calc (barQMatrix net S hS hund n j)ᵀ *ᵥ (switchedModeMatrix net S A Gcpl j *ᵥ z t)
          = ((barQMatrix net S hS hund n j)ᵀ * switchedModeMatrix net S A Gcpl j) *ᵥ z t :=
            Matrix.mulVec_mulVec _ _ _
        _ = (1 ⊗ₖ A * (barQMatrix net S hS hund n j)ᵀ) *ᵥ z t := by
            rw [barQMatrix_transpose_mul_switchedModeMatrix]
        _ = (1 ⊗ₖ A) *ᵥ hatX1Coord net S hS hund z j t :=
            (Matrix.mulVec_mulVec _ _ _).symm
    exact h1.congr_deriv hval
  · have h2 := LG.hasFDerivAt.comp_hasDerivAt t hzd
    have hval : LG (switchedModeMatrix net S A Gcpl j *ᵥ z t) =
        generalModalPencil net S hS hund A Gcpl j *ᵥ hatX2Coord net S hS hund z j t := by
      calc (barGammaMatrix net S hS hund n j)ᵀ *ᵥ (switchedModeMatrix net S A Gcpl j *ᵥ z t)
          = ((barGammaMatrix net S hS hund n j)ᵀ * switchedModeMatrix net S A Gcpl j) *ᵥ z t :=
            Matrix.mulVec_mulVec _ _ _
        _ = (generalModalPencil net S hS hund A Gcpl j *
              (barGammaMatrix net S hS hund n j)ᵀ) *ᵥ z t := by
            rw [barGammaMatrix_transpose_mul_switchedModeMatrix]
        _ = generalModalPencil net S hS hund A Gcpl j *ᵥ hatX2Coord net S hS hund z j t :=
            (Matrix.mulVec_mulVec _ _ _).symm
    exact h2.congr_deriv hval

/-- Modal exponential solutions `\eqref{eq-x-hat-solution}` on $[t_j, t_{j+1}]$:
$\hat{x}_1(t) = (I_{n_j} \otimes \mathrm{e}^{(t - t_j) A})\hat{x}_1(t_j)$ and
$\hat{x}_2(t) = \mathrm{e}^{(t - t_j) M_j}\hat{x}_2(t_j)$. -/
theorem hatX1Coord_and_hatX2Coord_eq_exp {N n₀ n : ℕ}
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {A Gcpl : Matrix (Fin n) (Fin n) ℝ}
    {z : ℝ → Fin N × Fin n → ℝ} (hz : IsSwitchedErrorSolution net S A Gcpl z)
    (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (S.instants j) (S.instants (j + 1))) :
    hatX1Coord net S hS hund z j t =
      ((1 : Matrix
        (Fin (nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
          (isSymm_leaderFollowerMatrix net S hS hund j)))
        (Fin (nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
          (isSymm_leaderFollowerMatrix net S hS hund j))) ℝ) ⊗ₖ
        NormedSpace.exp ((t - S.instants j) • A)) *ᵥ
        hatX1Coord net S hS hund z j (S.instants j) ∧
    hatX2Coord net S hS hund z j t =
      NormedSpace.exp ((t - S.instants j) • generalModalPencil net S hS hund A Gcpl j) *ᵥ
        hatX2Coord net S hS hund z j (S.instants j) := by
  have hj_le : S.instants j ≤ S.instants (j + 1) :=
    (hS.instants_strictMono (Nat.lt_succ_self j)).le
  have hz_cont : ContinuousOn z (Set.Icc (S.instants j) (S.instants (j + 1))) :=
    (isSwitchedErrorSolution_iff.mp hz).1.mono fun s hs ↦ (hS.instants_nonneg j).trans hs.1
  let k0 := nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
    (isSymm_leaderFollowerMatrix net S hS hund j)
  have hexp_one : NormedSpace.exp ((t - S.instants j) •
      ((1 : Matrix (Fin k0) (Fin k0) ℝ) ⊗ₖ A)) =
      (1 : Matrix (Fin k0) (Fin k0) ℝ) ⊗ₖ NormedSpace.exp ((t - S.instants j) • A) := by
    have hsm : (t - S.instants j) • ((1 : Matrix (Fin k0) (Fin k0) ℝ) ⊗ₖ A) =
        (1 : Matrix (Fin k0) (Fin k0) ℝ) ⊗ₖ ((t - S.instants j) • A) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [mul_left_comm]
    have hbd : ∀ B : Matrix (Fin n) (Fin n) ℝ,
        (1 : Matrix (Fin k0) (Fin k0) ℝ) ⊗ₖ B = blockDiagMatrix fun _ ↦ B := fun B ↦ by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases ha : a₁ = a₂ <;> simp [ha]
    rw [hsm, hbd ((t - S.instants j) • A), exp_blockDiagMatrix,
      ← hbd (NormedSpace.exp ((t - S.instants j) • A))]
  constructor
  · have hc1 : ContinuousOn (hatX1Coord net S hS hund z j)
        (Set.Icc (S.instants j) (S.instants (j + 1))) :=
      (barQMatrix net S hS hund n j)ᵀ.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
        hz_cont
    have heq1 := Matrix.eq_exp_smul_mulVec_of_hasDerivAt_zero hj_le hc1
      (fun s hs ↦ (hasDerivAt_hatX1Coord_and_hatX2Coord net S hS hund hz j hs).1) t ht
    rwa [hexp_one] at heq1
  · have hc2 : ContinuousOn (hatX2Coord net S hS hund z j)
        (Set.Icc (S.instants j) (S.instants (j + 1))) :=
      (barGammaMatrix net S hS hund n j)ᵀ.mulVecLin.toContinuousLinearMap.continuous
        |>.comp_continuousOn hz_cont
    exact Matrix.eq_exp_smul_mulVec_of_hasDerivAt_zero hj_le hc2
      (fun s hs ↦ (hasDerivAt_hatX1Coord_and_hatX2Coord net S hS hund hz j hs).2) t ht

/-- Exact closed-form decomposition of the matrix exponential of `switchedModeMatrix` into
`generalXiMatrix = psiMatrix + generalPhiMatrix` for all $\tau \in \mathbb{R}$. -/
theorem exp_switchedModeMatrix_eq_generalXiMatrix {N n₀ n : ℕ}
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (A Gcpl : Matrix (Fin n) (Fin n) ℝ)
    (j : ℕ) (τ : ℝ) :
    NormedSpace.exp (τ • switchedModeMatrix net S A Gcpl j) =
      generalXiMatrix net S hS hund A Gcpl j τ := by
  let H := leaderFollowerMatrix (net.graph (S.mode (S.instants j)))
  let hH := isSymm_leaderFollowerMatrix net S hS hund j
  let P := kernelProjSeq net S hS hund j
  let barG := barGammaMatrix net S hS hund n j
  let Mj := generalModalPencil net S hS hund A Gcpl j
  have hP_idem : P * P = P := by
    dsimp only [P]; rw [kernelProjSeq_def]; exact orthProjKer_mul_self H hH
  have hPG : P * eigenvectorGamma H hH = 0 := by
    dsimp only [P]; rw [kernelProjSeq_def]; exact orthProjKer_mul_eigenvectorGamma H hH
  have hGP : (eigenvectorGamma H hH)ᵀ * P = 0 := by
    have hPsymm : Pᵀ = P := by dsimp only [P]; rw [kernelProjSeq_def]; exact isSymm_orthProjKer H hH
    rw [← Matrix.transpose_transpose ((eigenvectorGamma H hH)ᵀ * P), Matrix.transpose_mul,
      Matrix.transpose_transpose, hPsymm, hPG, Matrix.transpose_zero]
  have hU1_U2 : ∀ (X : Matrix (Fin n) (Fin n) ℝ) Y, (P ⊗ₖ X) * (barG * Y * barGᵀ) = 0 :=
    fun X Y ↦ by
    have h0 : (P ⊗ₖ X) * barG = 0 := by
      dsimp only [barG]
      rw [barGammaMatrix_def, ← Matrix.mul_kronecker_mul, hPG, Matrix.mul_one,
        Matrix.zero_kronecker]
    calc (P ⊗ₖ X) * (barG * Y * barGᵀ)
        = ((P ⊗ₖ X) * barG) * Y * barGᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.zero_mul, Matrix.zero_mul]
  have hU2_U1 : ∀ Y (X : Matrix (Fin n) (Fin n) ℝ), (barG * Y * barGᵀ) * (P ⊗ₖ X) = 0 :=
    fun Y X ↦ by
    have h0 : barGᵀ * (P ⊗ₖ X) = 0 := by
      dsimp only [barG]
      rw [barGammaMatrix_def, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
        ← Matrix.mul_kronecker_mul, hGP, Matrix.one_mul, Matrix.zero_kronecker]
    calc (barG * Y * barGᵀ) * (P ⊗ₖ X)
        = (barG * Y) * (barGᵀ * (P ⊗ₖ X)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero]
  have hF_split : τ • switchedModeMatrix net S A Gcpl j =
      (P ⊗ₖ (τ • A)) + barG * (τ • Mj) * barGᵀ := by
    have hbase : switchedModeMatrix net S A Gcpl j = (P ⊗ₖ A) + barG * Mj * barGᵀ := by
      have hGMG : barG * Mj * barGᵀ =
          (eigenvectorGamma H hH * (eigenvectorGamma H hH)ᵀ) ⊗ₖ A - H ⊗ₖ Gcpl := by
        dsimp only [barG, Mj]
        rw [generalModalPencil_eq_kronecker net S hS hund A Gcpl j, barGammaMatrix_def,
          ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, Matrix.mul_sub, Matrix.sub_mul,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul]
        simp only [Matrix.one_mul, Matrix.mul_one]
        congr 2
        exact eigenvectorGamma_mul_posEigenDiag_mul_transpose H hH
      rw [hGMG, ← add_sub_assoc, ← Matrix.add_kronecker]
      dsimp only [P, H]
      rw [kernelProjSeq_def, orthProjKer_add_gamma_mul_transpose, switchedModeMatrix_def]
    have hsm1 : τ • (P ⊗ₖ A) = P ⊗ₖ (τ • A) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [mul_left_comm]
    rw [hbase, smul_add, hsm1, Matrix.mul_smul, Matrix.smul_mul]
  have hpow : ∀ m : ℕ, (τ • switchedModeMatrix net S A Gcpl j) ^ m =
      (P ⊗ₖ ((τ • A) ^ m)) + barG * ((τ • Mj) ^ m) * barGᵀ := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, Matrix.mul_one]
      exact (orthProj_kronecker_add_barGammaMatrix_mul_transpose net S hS hund n j).symm
    | succ m ih =>
      rw [pow_succ, ih, hF_split, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        hU1_U2, hU2_U1, add_zero, zero_add, ← Matrix.mul_kronecker_mul, hP_idem, ← pow_succ]
      congr 1
      calc (barG * (τ • Mj) ^ m * barGᵀ) * (barG * (τ • Mj) * barGᵀ)
          = barG * (τ • Mj) ^ m * (barGᵀ * barG) * (τ • Mj) * barGᵀ := by
            simp only [Matrix.mul_assoc]
        _ = barG * (τ • Mj) ^ (m + 1) * barGᵀ := by
            rw [show barGᵀ * barG = 1 from barGammaMatrix_transpose_mul_self net S hS hund n j,
              Matrix.mul_one, Matrix.mul_assoc barG, ← pow_succ]
  let m0 := N - nullityH H hH
  let : NormedAlgebra ℚ (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) := .restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (Matrix (Fin m0 × Fin n) (Fin m0 × Fin n) ℝ) := .restrictScalars ℚ ℝ _
  let L₁ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
    { toFun := fun X ↦ P ⊗ₖ X
      map_add' := fun X Y ↦ Matrix.kronecker_add P X Y
      map_smul' := fun c X ↦ by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [mul_left_comm] }
  let L₂ : Matrix (Fin m0 × Fin n) (Fin m0 × Fin n) ℝ →ₗ[ℝ]
      Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
    { toFun := fun Y ↦ barG * Y * barGᵀ
      map_add' := fun Y₁ Y₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c Y ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  let φ₁ := L₁.toContinuousLinearMap
  let φ₂ := L₂.toContinuousLinearMap
  have hsA : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • (τ • A) ^ m) (NormedSpace.exp (τ • A)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) (τ • A)).congr
      fun m ↦ NormedSpace.expSeries_apply_eq (τ • A) m).hasSum
  have hsM : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • (τ • Mj) ^ m)
      (NormedSpace.exp (τ • Mj)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) (τ • Mj)).congr
      fun m ↦ NormedSpace.expSeries_apply_eq (τ • Mj) m).hasSum
  have hsF : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • (τ • switchedModeMatrix net S A Gcpl j) ^ m)
      (NormedSpace.exp (τ • switchedModeMatrix net S A Gcpl j)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact ((NormedSpace.expSeries_summable (𝕂 := ℝ)
      (τ • switchedModeMatrix net S A Gcpl j)).congr fun m ↦
      NormedSpace.expSeries_apply_eq (τ • switchedModeMatrix net S A Gcpl j) m).hasSum
  have hsSum : HasSum
      (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • (τ • switchedModeMatrix net S A Gcpl j) ^ m)
      (generalXiMatrix net S hS hund A Gcpl j τ) := by
    rw [generalXiMatrix_def, psiMatrix_def, generalPhiMatrix_def]
    refine ((φ₁.hasSum hsA).add (φ₂.hasSum hsM)).congr_fun fun m ↦ ?_
    have hL1 : φ₁ ((m.factorial : ℝ)⁻¹ • (τ • A) ^ m) =
        (m.factorial : ℝ)⁻¹ • (P ⊗ₖ ((τ • A) ^ m)) := by
      rw [map_smul]; rfl
    have hL2 : φ₂ ((m.factorial : ℝ)⁻¹ • (τ • Mj) ^ m) =
        (m.factorial : ℝ)⁻¹ • (barG * ((τ • Mj) ^ m) * barGᵀ) := by
      rw [map_smul]; rfl
    rw [hL1, hL2, ← smul_add, ← hpow m]
  exact hsF.unique hsSum

/-- Closed-form product expression `\eqref{eq-bar-x-solution-Xi}` and
`\eqref{eq-bar-eta-expression}`: on $[t_j, t_{j+1}]$, every solution `z` of
`IsSwitchedErrorSolution` satisfies
$z(t) = \Xi_j(t - t_j) \big(\prod_{r=0}^{j-1} \Xi_r(\tau_r)\big) z(0)$. -/
theorem IsSwitchedErrorSolution.eq_generalXiMatrix_leftProd {N n₀ n : ℕ}
    {net : SwitchingNetwork N n₀} {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {A Gcpl : Matrix (Fin n) (Fin n) ℝ}
    {z : ℝ → Fin N × Fin n → ℝ} (hz : IsSwitchedErrorSolution net S A Gcpl z)
    (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (S.instants j) (S.instants (j + 1))) :
    z t = generalXiMatrix net S hS hund A Gcpl j (t - S.instants j) *ᵥ
      (leftProd (fun r ↦ generalXiMatrix net S hS hund A Gcpl r
        (S.instants (r + 1) - S.instants r)) 0 j *ᵥ z 0) := by
  have ht0 : 0 ≤ t := (hS.instants_nonneg j).trans ht.1
  rw [hz.eq_switchedErrorTrajectory hS ht0, switchedErrorTrajectory_eq_piece net hS A Gcpl (z 0) j
    ht, exp_switchedModeMatrix_eq_generalXiMatrix net S hS hund A Gcpl j]
  congr 2
  exact leftProd_congr fun r _ ↦
    exp_switchedModeMatrix_eq_generalXiMatrix net S hS hund A Gcpl r _

end ModalDecomposition

/-! ### 2. Norm Bounds, Epoch Contraction, and Global Exponential Trajectory Decay -/

section DecayEngine

/-- Euclidean operator norm bound for `psiMatrix`: `‖psiMatrix ... j τ‖ ≤ B_A` whenever
`‖exp(τ • A)‖ ≤ B_A`. -/
theorem psiMatrix_norm_le {N n₀ n : ℕ} (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (A : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (τ : ℝ) {BA : ℝ}
    (hBA : ‖NormedSpace.exp (τ • A)‖ ≤ BA) :
    ‖psiMatrix net S hS hund A j τ‖ ≤ BA := by
  rw [psiMatrix_def, Matrix.l2_opNorm_kronecker]
  have hP : ‖kernelProjSeq net S hS hund j‖ ≤ 1 := by
    rw [kernelProjSeq_def]; exact l2_opNorm_orthProjKer_le_one _ _
  calc ‖kernelProjSeq net S hS hund j‖ * ‖NormedSpace.exp (τ • A)‖
      ≤ 1 * BA := mul_le_mul hP hBA (norm_nonneg _) zero_le_one
    _ = BA := one_mul BA

/-- Left product of `psiMatrix` factors over `[a, b)` telescopes to
`(∏_{r=a}^{b-1} P_{σ(t_r)}) ⊗ₖ exp((t_b - t_a) • A)`. -/
theorem psiMatrix_leftProd_eq {N n₀ n : ℕ} (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (A : Matrix (Fin n) (Fin n) ℝ) {a b : ℕ} (hab : a ≤ b) :
    leftProd (fun r ↦ psiMatrix net S hS hund A r (S.instants (r + 1) - S.instants r)) a b =
      leftProd (kernelProjSeq net S hS hund) a b ⊗ₖ
        NormedSpace.exp ((S.instants b - S.instants a) • A) := by
  simp only [psiMatrix_def]
  rw [kronecker_exp_leftProd, sum_instants_sub_Ico S hab]

/-- Norm bound for `leftProd` of `psiMatrix` over `[a, b)` when `a ≤ b`. -/
theorem psiMatrix_leftProd_norm_le {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (A : Matrix (Fin n) (Fin n) ℝ) {a b : ℕ} (hab : a ≤ b) {θ BA : ℝ} (hθ : 0 ≤ θ)
    (hP : ‖leftProd (kernelProjSeq net S hS hund) a b‖ ≤ θ)
    (hBA : ‖NormedSpace.exp ((S.instants b - S.instants a) • A)‖ ≤ BA) :
    ‖leftProd (fun r ↦ psiMatrix net S hS hund A r (S.instants (r + 1) - S.instants r)) a b‖ ≤
      θ * BA := by
  rw [psiMatrix_leftProd_eq net S hS hund A hab, Matrix.l2_opNorm_kronecker]
  exact mul_le_mul hP hBA (norm_nonneg _) hθ

/-- Euclidean operator norm bound for `generalPhiMatrix`: if every nonzero modal block satisfies
`‖exp(τ • (A - λ_b • Gcpl))‖ ≤ BΦ` (`0 ≤ BΦ`), then `‖generalPhiMatrix ... j τ‖ ≤ BΦ`. -/
theorem generalPhiMatrix_norm_le {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (A Gcpl : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (τ : ℝ) {BΦ : ℝ} (hBΦ : 0 ≤ BΦ)
    (hblk : ∀ b,
      ‖NormedSpace.exp (τ • (A - (posEigenDiag
        (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
        (isSymm_leaderFollowerMatrix net S hS hund j) b b) • Gcpl))‖ ≤ BΦ) :
    ‖generalPhiMatrix net S hS hund A Gcpl j τ‖ ≤ BΦ := by
  have hexp_eq : NormedSpace.exp (τ • generalModalPencil net S hS hund A Gcpl j) =
      blockDiagMatrix fun b ↦ NormedSpace.exp (τ • (A - (posEigenDiag
        (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
        (isSymm_leaderFollowerMatrix net S hS hund j) b b) • Gcpl)) := by
    have hsmul : τ • generalModalPencil net S hS hund A Gcpl j =
        blockDiagMatrix fun b ↦ τ • (A - (posEigenDiag
          (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
          (isSymm_leaderFollowerMatrix net S hS hund j) b b) • Gcpl) := by
      ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩; by_cases hr : r₁ = r₂ <;> simp [generalModalPencil_def, hr]
    rw [hsmul, exp_blockDiagMatrix]
  have hM : ‖NormedSpace.exp (τ • generalModalPencil net S hS hund A Gcpl j)‖ ≤ BΦ := by
    rw [hexp_eq]
    exact l2_opNorm_blockDiagMatrix_le _ hBΦ hblk
  rw [generalPhiMatrix_def]
  calc ‖barGammaMatrix net S hS hund n j *
          NormedSpace.exp (τ • generalModalPencil net S hS hund A Gcpl j) *
          (barGammaMatrix net S hS hund n j)ᵀ‖
      ≤ ‖barGammaMatrix net S hS hund n j *
          NormedSpace.exp (τ • generalModalPencil net S hS hund A Gcpl j)‖ *
          ‖(barGammaMatrix net S hS hund n j)ᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖barGammaMatrix net S hS hund n j‖ *
          ‖NormedSpace.exp (τ • generalModalPencil net S hS hund A Gcpl j)‖) * 1 :=
        mul_le_mul (Matrix.l2_opNorm_mul _ _)
          (l2_opNorm_barGammaMatrix_transpose_le_one net S hS hund n j) (norm_nonneg _)
          (by positivity)
    _ ≤ (1 * BΦ) * 1 := mul_le_mul_of_nonneg_right
        (mul_le_mul (l2_opNorm_barGammaMatrix_le_one net S hS hund n j) hM (norm_nonneg _)
          zero_le_one) zero_le_one
    _ = BΦ := by ring

private lemma l2_opNorm_reindex_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (σ : α ≃ β) (X : Matrix α α ℝ) :
    ‖X.reindex σ σ‖ ≤ ‖X‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun y ↦ ?_
  let x : EuclideanSpace ℝ α := WithLp.toLp 2 (fun a ↦ y.ofLp (σ a))
  have hxy : ‖x‖ = ‖y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact σ.sum_comp fun b ↦ ‖y.ofLp b‖ ^ 2
  have hcoord : ∀ b : β, ((X.reindex σ σ) *ᵥ y.ofLp) b = (X *ᵥ x.ofLp) (σ.symm b) := fun b ↦ by
    change ∑ b' : β, X (σ.symm b) (σ.symm b') * y.ofLp b' =
      ∑ a : α, X (σ.symm b) a * y.ofLp (σ a)
    exact (Fintype.sum_equiv σ (fun a ↦ X (σ.symm b) a * y.ofLp (σ a))
      (fun b' ↦ X (σ.symm b) (σ.symm b') * y.ofLp b') fun a ↦ by simp).symm
  have hmul : ‖Matrix.toEuclideanCLM (n := β) (𝕜 := ℝ) (X.reindex σ σ) y‖ =
      ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) X x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsum1 : ∑ i : β, ‖(Matrix.toEuclideanCLM (n := β) (𝕜 := ℝ) (X.reindex σ σ) y).ofLp i‖
        ^ 2 =
        ∑ i : β, ‖(Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) X x).ofLp (σ.symm i)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change ‖((X.reindex σ σ) *ᵥ y.ofLp) b‖ ^ 2 = ‖(X *ᵥ x.ofLp) (σ.symm b)‖ ^ 2
      rw [hcoord b]
    rw [hsum1]
    exact Fintype.sum_equiv σ.symm _ _ fun b ↦ rfl
  rw [hmul, ← hxy]
  exact X.l2_opNorm_mulVec x

/-- Square matrix reindexing along a bijection preserves the $\ell^2$-operator norm. -/
theorem l2_opNorm_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℝ) : ‖M.reindex e e‖ = ‖M‖ := by
  refine le_antisymm (l2_opNorm_reindex_le e M) ?_
  have hsymm : (M.reindex e e).reindex e.symm e.symm = M := by ext; simp
  simpa only [hsymm] using l2_opNorm_reindex_le e.symm (M.reindex e e)

private lemma reindex_leftProd {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (e : ι ≃ κ) (f : ℕ → Matrix ι ι ℝ) (a b : ℕ) :
    (leftProd f a b).reindex e e = leftProd (fun r ↦ (f r).reindex e e) a b := by
  let φ := Matrix.reindexAlgEquiv ℝ ℝ e
  have hφ : ∀ X : Matrix ι ι ℝ, X.reindex e e = φ X := fun _ ↦ rfl
  simp_rw [hφ]
  by_cases hab : b ≤ a
  · rw [leftProd_of_le _ hab, leftProd_of_le _ hab, map_one]
  · push Not at hab
    have hle : a + 1 ≤ b := hab
    clear hab
    induction b, hle using Nat.le_induction with
    | base => simp [leftProd_succ_right _ le_rfl]
    | succ m hm ih =>
      have ham : a ≤ m := by omega
      rw [leftProd_succ_right _ ham, leftProd_succ_right _ ham, map_mul, ih]

/-- General multi-epoch contraction engine for `generalXiMatrix`: given a projection contraction
factor $\delta \in (0, 1)$, exponential growth bound `‖exp(t • A)‖ ≤ C₁ * exp(lamStar * t)` with
`C₁ ≥ 1` and `0 < lamStar < -log δ / Tc`, and a polynomial-in-$\alpha$ decay bound on
`generalPhiMatrix` for a gain family `GcplOf α`, there exist `ℓ ≥ 1`, `αThresh > 0`, and
`ρ ∈ (0, 1)` such that for every `α > αThresh` and every `k : ℕ`, the `ℓ`-epoch product of
`generalXiMatrix` has Euclidean operator norm at most `ρ`. -/
theorem generalXiMatrix_epoch_contraction {N n₀ n : ℕ}
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {subseq : ℕ → ℕ} {Tc : ℝ}
    (hjconn : IsJointlyConnectedSwitching net S subseq Tc) (A : Matrix (Fin n) (Fin n) ℝ)
    {δ lamStar C₁ α₀ Cpoly : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hP_contr : ∀ k : ℕ, ‖kernelProjProd net S hS hund subseq k‖ ≤ δ)
    (hlam_pos : 0 < lamStar) (hlam_lt : lamStar < -Real.log δ / Tc) (hC₁ : 1 ≤ C₁)
    (hexpA : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ C₁ * Real.exp (lamStar * t))
    (hα₀ : 1 ≤ α₀) (_hCpoly : 0 ≤ Cpoly) (GcplOf : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hΦ_poly : ∀ α > α₀, ∀ (j : ℕ) (s : ℝ), 0 ≤ s →
      ‖generalPhiMatrix net S hS hund A (GcplOf α) j s‖ ≤ Cpoly * α ^ n * Real.exp (-α * s)) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ αThresh > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ρ = (1 + C₁ * (δ * Real.exp (lamStar * Tc)) ^ ℓ) / 2 ∧
      ∀ α > αThresh, ∀ k : ℕ,
        ‖leftProd (fun r ↦ generalXiMatrix net S hS hund A (GcplOf α) r
          (S.instants (r + 1) - S.instants r))
          (subseq (k * ℓ)) (subseq ((k + 1) * ℓ))‖ ≤ ρ := by
  obtain ⟨hTc_pos, hsub, _, hTc_step, _⟩ := isJointlyConnectedSwitching_iff.mp hjconn
  let q : ℝ := δ * Real.exp (lamStar * Tc)
  have hq_pos : 0 < q := mul_pos hδ.1 (Real.exp_pos _)
  have hq_lt1 : q < 1 := by
    have hmul : lamStar * Tc < -Real.log δ := (lt_div_iff₀ hTc_pos).mp hlam_lt
    calc q = Real.exp (Real.log δ) * Real.exp (lamStar * Tc) := by rw [Real.exp_log hδ.1]
      _ = Real.exp (Real.log δ + lamStar * Tc) := (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hpow_tendsto : Tendsto (fun m : ℕ ↦ C₁ * q ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1).const_mul C₁
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hpow_tendsto.eventually_lt_const zero_lt_one)
  let ℓ : ℕ := max 1 M₀
  have hℓ1 : 1 ≤ ℓ := le_max_left 1 M₀
  let θ : ℝ := C₁ * q ^ ℓ
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt1 : θ < 1 := hM₀ ℓ (le_max_right 1 M₀)
  let Kmax : ℕ := Nat.ceil (Tc / S.dwellTime) * ℓ
  let CpolyPos : ℝ := max Cpoly 1
  have hCpolyPos : 0 < CpolyPos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨αT₀, hαT₀_pos, hcontr⟩ := abstract_switched_product_contraction
    (n := n) (Kmax := Kmax) hC₁ hCpolyPos hα₀ hS.dwellTime_pos hTc_pos hlam_pos
    ⟨hθ_pos.le, hθ_lt1⟩ (Nat.one_le_cast.mpr hℓ1)
  let αThresh : ℝ := max α₀ αT₀
  let ρ : ℝ := (1 + θ) / 2
  have hρ_mem : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩
  refine ⟨ℓ, hℓ1, αThresh, lt_of_lt_of_le hαT₀_pos (le_max_right α₀ αT₀), ρ, hρ_mem, rfl,
    fun α hα k ↦ ?_⟩
  have hα_gt0 : α₀ < α := lt_of_le_of_lt (le_max_left α₀ αT₀) hα
  have hα_gtT : αT₀ < α := lt_of_le_of_lt (le_max_right α₀ αT₀) hα
  let e : Fin N × Fin n ≃ Fin (N * n) := finProdFinEquiv
  let dt : ℕ → ℝ := fun r ↦ S.instants (r + 1) - S.instants r
  let Ψ : ℕ → Matrix (Fin (N * n)) (Fin (N * n)) ℝ :=
    fun r ↦ (psiMatrix net S hS hund A r (dt r)).reindex e e
  let Φ : ℕ → Matrix (Fin (N * n)) (Fin (N * n)) ℝ :=
    fun r ↦ (generalPhiMatrix net S hS hund A (GcplOf α) r (dt r)).reindex e e
  have hab : subseq (k * ℓ) ≤ subseq ((k + 1) * ℓ) :=
    hsub.monotone (Nat.mul_le_mul_right ℓ (Nat.le_succ k))
  have hk_add : (k + 1) * ℓ = k * ℓ + ℓ := Nat.succ_mul k ℓ
  have hcard : subseq ((k + 1) * ℓ) - subseq (k * ℓ) ≤ Kmax := by
    rw [hk_add]; exact subseq_add_card_le_ceil_mul hS hsub hTc_step (k * ℓ) ℓ
  have hdt_sum : ∑ r ∈ Finset.Ico (subseq (k * ℓ)) (subseq ((k + 1) * ℓ)), dt r ≤ Tc * ℓ := by
    rw [sum_instants_sub_Ico S hab, hk_add]
    exact instants_subseq_add_sub_le S hTc_step (k * ℓ) ℓ
  have hΨ_prod : ‖leftProd Ψ (subseq (k * ℓ)) (subseq ((k + 1) * ℓ))‖ ≤ θ := by
    rw [← reindex_leftProd, l2_opNorm_reindex]
    have hP_pow : ‖leftProd (kernelProjSeq net S hS hund)
        (subseq (k * ℓ)) (subseq ((k + 1) * ℓ))‖ ≤ δ ^ ℓ := by
      rw [hk_add]
      exact corollary_1_connect_graph_of_le (kernelProjSeq net S hS hund) hsub hδ.1.le
        (fun m ↦ by simpa only [kernelProjProd_def] using hP_contr m) hℓ1 (k * ℓ)
    have hdt_el : 0 ≤ S.instants (subseq ((k + 1) * ℓ)) - S.instants (subseq (k * ℓ)) :=
      sub_nonneg.mpr (hS.instants_strictMono.monotone hab)
    have hdt_le : S.instants (subseq ((k + 1) * ℓ)) - S.instants (subseq (k * ℓ)) ≤ Tc * ℓ := by
      rw [hk_add]; exact instants_subseq_add_sub_le S hTc_step (k * ℓ) ℓ
    have hBA : ‖NormedSpace.exp
        ((S.instants (subseq ((k + 1) * ℓ)) - S.instants (subseq (k * ℓ))) • A)‖ ≤
        C₁ * Real.exp (lamStar * (Tc * ℓ)) :=
      (hexpA _ hdt_el).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdt_le hlam_pos.le)) (by linarith))
    calc ‖leftProd (fun r ↦ psiMatrix net S hS hund A r (dt r))
            (subseq (k * ℓ)) (subseq ((k + 1) * ℓ))‖
        ≤ δ ^ ℓ * (C₁ * Real.exp (lamStar * (Tc * ℓ))) :=
          psiMatrix_leftProd_norm_le net S hS hund A hab (pow_nonneg hδ.1.le ℓ) hP_pow hBA
      _ = θ := by
          dsimp only [θ, q]
          rw [mul_pow, ← Real.exp_nat_mul]
          ring_nf
  have hΨ_bd : ∀ r ∈ Finset.Ico (subseq (k * ℓ)) (subseq ((k + 1) * ℓ)),
      ‖Ψ r‖ ≤ C₁ * Real.exp (lamStar * dt r) := fun r _ ↦ by
    rw [l2_opNorm_reindex]
    exact psiMatrix_norm_le net S hS hund A r (dt r)
      (hexpA (dt r) (hS.dwellTime_pos.le.trans (hS.instants_step r)))
  have hΦ_bd : ∀ r ∈ Finset.Ico (subseq (k * ℓ)) (subseq ((k + 1) * ℓ)),
      ‖Φ r‖ ≤ CpolyPos * α ^ n * Real.exp (-α * dt r) := fun r _ ↦ by
    rw [l2_opNorm_reindex]
    refine (hΦ_poly α hα_gt0 r (dt r) (hS.dwellTime_pos.le.trans (hS.instants_step r))).trans ?_
    have hα_nn : 0 ≤ α := (lt_trans (zero_lt_one.trans_le hα₀) hα_gt0).le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hα_nn n)) (Real.exp_pos _).le
  have hXi_re : (leftProd (fun r ↦ generalXiMatrix net S hS hund A (GcplOf α) r (dt r))
      (subseq (k * ℓ)) (subseq ((k + 1) * ℓ))).reindex e e =
      leftProd (fun r ↦ Ψ r + Φ r) (subseq (k * ℓ)) (subseq ((k + 1) * ℓ)) := by
    rw [reindex_leftProd]
    refine leftProd_congr fun r _ ↦ ?_
    ext p q'; simp [generalXiMatrix_def, Ψ, Φ]
  rw [← l2_opNorm_reindex e, hXi_re]
  exact hcontr α hα_gtT Ψ Φ dt (subseq (k * ℓ)) (subseq ((k + 1) * ℓ)) hcard
    (fun r _ ↦ hS.instants_step r) hdt_sum hΨ_prod hΨ_bd hΦ_bd

/-- Single-interval operator norm bound for `generalXiMatrix`:
`‖generalXiMatrix ... j s‖ ≤ C₀ + C₁ * Real.exp (lamStar * s)` for all `0 ≤ s`. -/
theorem xi_single_step_norm_le {N n₀ n : ℕ}
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (A Gcpl : Matrix (Fin n) (Fin n) ℝ)
    {C₀ α C₁ lamStar : ℝ} (hα : 0 ≤ α)
    (hexpA : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ C₁ * Real.exp (lamStar * t))
    (hΦ : ∀ (j : ℕ) (s : ℝ), 0 ≤ s →
      ‖generalPhiMatrix net S hS hund A Gcpl j s‖ ≤ C₀ * Real.exp (-α * s))
    (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ‖generalXiMatrix net S hS hund A Gcpl j s‖ ≤
      C₀ + C₁ * Real.exp (lamStar * s) := by
  have hexp_le1 : Real.exp (-α * s) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hC₀_nn : 0 ≤ C₀ := by
    have h0 := hΦ 0 0 le_rfl
    simpa using (norm_nonneg _).trans h0
  calc ‖generalXiMatrix net S hS hund A Gcpl j s‖
      ≤ ‖psiMatrix net S hS hund A j s‖ + ‖generalPhiMatrix net S hS hund A Gcpl j s‖ := by
        rw [generalXiMatrix_def]; exact norm_add_le _ _
    _ ≤ C₁ * Real.exp (lamStar * s) + C₀ * Real.exp (-α * s) :=
        add_le_add (psiMatrix_norm_le net S hS hund A j s (hexpA s hs)) (hΦ j s hs)
    _ ≤ C₁ * Real.exp (lamStar * s) + C₀ * 1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_le1 hC₀_nn)
    _ = C₀ + C₁ * Real.exp (lamStar * s) := by ring

/-- Global exponential trajectory decay `\eqref{eq-ratio-Xi}`–`\eqref{eq-prod-Xi}`: once the
`ℓ`-epoch products of `generalXiMatrix` contract by `ρ ∈ (0, 1)`, every solution `z` of
`IsSwitchedErrorSolution` decays exponentially on $[0, \infty)$ with explicit transient constant
$C_2 / \rho$ and decay rate $\varrho = \ln(\rho^{-1}) / (T_c \ell) > 0$. -/
theorem generalXiMatrix_trajectory_exp_decay {N n₀ n : ℕ}
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {subseq : ℕ → ℕ} {Tc : ℝ}
    (hjconn : IsJointlyConnectedSwitching net S subseq Tc)
    (A Gcpl : Matrix (Fin n) (Fin n) ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hepoch : ∀ k : ℕ,
      ‖leftProd (fun r ↦ generalXiMatrix net S hS hund A Gcpl r
        (S.instants (r + 1) - S.instants r))
        (subseq (k * ℓ)) (subseq ((k + 1) * ℓ))‖ ≤ ρ)
    {C₀ α C₁ lamStar : ℝ} (hC₀ : 0 ≤ C₀) (hα : 0 ≤ α) (hC₁ : 1 ≤ C₁) (hlam : 0 ≤ lamStar)
    (hexpA : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ C₁ * Real.exp (lamStar * t))
    (hΦ : ∀ (j : ℕ) (s : ℝ), 0 ≤ s →
      ‖generalPhiMatrix net S hS hund A Gcpl j s‖ ≤ C₀ * Real.exp (-α * s)) :
    let C₂ : ℝ := (C₀ + C₁ * Real.exp (lamStar * Tc)) *
      ((C₀ + C₁) ^ Nat.ceil (Tc / S.dwellTime) * Real.exp (lamStar * Tc)) ^ ℓ
    let ϱ : ℝ := Real.log (ρ⁻¹) / (Tc * (ℓ : ℝ))
    0 < C₂ / ρ ∧ 0 < ϱ ∧
      ∀ (z : ℝ → Fin N × Fin n → ℝ), IsSwitchedErrorSolution net S A Gcpl z →
        ∀ t : ℝ, 0 ≤ t →
          ‖WithLp.toLp 2 (z t)‖ ≤ (C₂ / ρ) * Real.exp (-ϱ * t) * ‖WithLp.toLp 2 (z 0)‖ := by
  intro C₂ ϱ
  obtain ⟨hTc_pos, hsub, hsub0, hTc_step, _⟩ := isJointlyConnectedSwitching_iff.mp hjconn
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hTcℓ_pos : 0 < Tc * (ℓ : ℝ) := mul_pos hTc_pos hℓ_pos
  have hlog_inv_pos : 0 < Real.log (ρ⁻¹) := Real.log_pos (one_lt_inv₀ hρ.1 |>.mpr hρ.2)
  have hϱ_pos : 0 < ϱ := div_pos hlog_inv_pos hTcℓ_pos
  have hC₀1_ge1 : 1 ≤ C₀ + C₁ := by linarith
  have hC₂_pos : 0 < C₂ := by dsimp only [C₂]; positivity
  refine ⟨div_pos hC₂_pos hρ.1, hϱ_pos, fun z hz t ht ↦ ?_⟩
  let stepXi : ℕ → Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
    fun r ↦ generalXiMatrix net S hS hund A Gcpl r (S.instants (r + 1) - S.instants r)
  have hprod_epoch : ∀ κ : ℕ, ‖leftProd stepXi 0 (subseq (κ * ℓ))‖ ≤ ρ ^ κ := by
    intro κ
    induction κ with
    | zero =>
      rw [Nat.zero_mul, hsub0, leftProd_of_le _ le_rfl, pow_zero]
      exact Matrix.l2_opNorm_one_le
    | succ κ ih =>
      have hle1 : 0 ≤ subseq (κ * ℓ) := Nat.zero_le _
      have hle2 : subseq (κ * ℓ) ≤ subseq ((κ + 1) * ℓ) :=
        hsub.monotone (Nat.mul_le_mul_right ℓ (Nat.le_succ κ))
      rw [leftProd_split stepXi hle1 hle2, pow_succ']
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (hepoch κ) ih (norm_nonneg _) hρ.1.le)
  obtain ⟨j, hj⟩ := hS.exists_interval ht
  obtain ⟨κ, hκ_lo, hκ_hi⟩ := exists_subseq_block hsub hsub0 (by omega : 0 < ℓ) j
  have hrepr := hz.eq_generalXiMatrix_leftProd hS hund j ⟨hj.1, hj.2.le⟩
  rw [leftProd_split stepXi (Nat.zero_le (subseq (κ * ℓ))) hκ_lo] at hrepr
  have hdt_j_nn : 0 ≤ t - S.instants j := sub_nonneg.mpr hj.1
  have hdt_j_le : t - S.instants j ≤ Tc := by
    have hstep_le := instants_step_le_of_subseq hS hsub hsub0 hTc_step j
    linarith [hj.2]
  have hXi_cur : ‖generalXiMatrix net S hS hund A Gcpl j (t - S.instants j)‖ ≤
      C₀ + C₁ * Real.exp (lamStar * Tc) := by
    refine (xi_single_step_norm_le net S hS hund A Gcpl hα hexpA hΦ j hdt_j_nn).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdt_j_le hlam)) (by linarith))
  have hXi_rem : ‖leftProd stepXi (subseq (κ * ℓ)) j‖ ≤
      ((C₀ + C₁) ^ Nat.ceil (Tc / S.dwellTime) * Real.exp (lamStar * Tc)) ^ ℓ := by
    have hfactor : ∀ r ∈ Finset.Ico (subseq (κ * ℓ)) j,
        ‖stepXi r‖ ≤ (C₀ + C₁) * Real.exp (lamStar * (S.instants (r + 1) - S.instants r)) := by
      intro r _
      have hdtr : 0 ≤ S.instants (r + 1) - S.instants r :=
        hS.dwellTime_pos.le.trans (hS.instants_step r)
      have hexp_ge1 : 1 ≤ Real.exp (lamStar * (S.instants (r + 1) - S.instants r)) :=
        Real.one_le_exp (mul_nonneg hlam hdtr)
      calc ‖stepXi r‖
          ≤ C₀ + C₁ * Real.exp (lamStar * (S.instants (r + 1) - S.instants r)) :=
            xi_single_step_norm_le net S hS hund A Gcpl hα hexpA hΦ r hdtr
        _ ≤ C₀ * Real.exp (lamStar * (S.instants (r + 1) - S.instants r)) +
              C₁ * Real.exp (lamStar * (S.instants (r + 1) - S.instants r)) :=
            add_le_add (le_mul_of_one_le_right hC₀ hexp_ge1) le_rfl
        _ = (C₀ + C₁) * Real.exp (lamStar * (S.instants (r + 1) - S.instants r)) := by ring
    have hcard_rem : j - subseq (κ * ℓ) ≤ Nat.ceil (Tc / S.dwellTime) * ℓ := by
      have hlt_sub : j ≤ subseq ((κ + 1) * ℓ) := hκ_hi.le
      have hfull : subseq ((κ + 1) * ℓ) - subseq (κ * ℓ) ≤ Nat.ceil (Tc / S.dwellTime) * ℓ := by
        rw [Nat.succ_mul]; exact subseq_add_card_le_ceil_mul hS hsub hTc_step (κ * ℓ) ℓ
      omega
    have hsum_rem : S.instants j - S.instants (subseq (κ * ℓ)) ≤ Tc * (ℓ : ℝ) := by
      have hj_le_top : S.instants j ≤ S.instants (subseq ((κ + 1) * ℓ)) :=
        hS.instants_strictMono.monotone hκ_hi.le
      have htop_le : S.instants (subseq ((κ + 1) * ℓ)) - S.instants (subseq (κ * ℓ)) ≤
          Tc * (ℓ : ℝ) := by
        rw [Nat.succ_mul]; exact instants_subseq_add_sub_le S hTc_step (κ * ℓ) ℓ
      linarith
    calc ‖leftProd stepXi (subseq (κ * ℓ)) j‖
        ≤ ∏ r ∈ Finset.Ico (subseq (κ * ℓ)) j, ‖stepXi r‖ := l2_opNorm_leftProd_le stepXi _ _
      _ ≤ ∏ r ∈ Finset.Ico (subseq (κ * ℓ)) j,
            (C₀ + C₁) * Real.exp (lamStar * (S.instants (r + 1) - S.instants r)) := by
          gcongr with r hr; exact hfactor r hr
      _ = (C₀ + C₁) ^ (j - subseq (κ * ℓ)) *
            Real.exp (lamStar * (S.instants j - S.instants (subseq (κ * ℓ)))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, ← Real.exp_sum,
            ← Finset.mul_sum, sum_instants_sub_Ico S hκ_lo]
      _ ≤ (C₀ + C₁) ^ (Nat.ceil (Tc / S.dwellTime) * ℓ) * Real.exp (lamStar * (Tc * (ℓ : ℝ))) :=
          mul_le_mul (pow_le_pow_right₀ hC₀1_ge1 hcard_rem)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_rem hlam))
            (Real.exp_pos _).le (by positivity)
      _ = ((C₀ + C₁) ^ Nat.ceil (Tc / S.dwellTime) * Real.exp (lamStar * Tc)) ^ ℓ := by
          rw [mul_pow, pow_mul, ← Real.exp_nat_mul]; ring_nf
  have ht_le_κ1 : t ≤ (Tc * (ℓ : ℝ)) * ((κ + 1 : ℕ) : ℝ) := by
    have hj1_le : S.instants (j + 1) ≤ S.instants (subseq ((κ + 1) * ℓ)) :=
      hS.instants_strictMono.monotone (Nat.succ_le_of_lt hκ_hi)
    have htop_le : S.instants (subseq ((κ + 1) * ℓ)) ≤ Tc * (((κ + 1) * ℓ : ℕ) : ℝ) := by
      have h0 := instants_subseq_add_sub_le S hTc_step 0 ((κ + 1) * ℓ)
      rw [Nat.zero_add, hsub0, hS.instants_zero, sub_zero] at h0
      exact h0
    have hcast : Tc * (((κ + 1) * ℓ : ℕ) : ℝ) = (Tc * (ℓ : ℝ)) * ((κ + 1 : ℕ) : ℝ) := by
      push_cast; ring
    linarith [hj.2]
  have hρ_pow_le : ρ ^ (κ + 1) ≤ Real.exp (-ϱ * t) := by
    have hdiv_le : t / (Tc * (ℓ : ℝ)) ≤ ((κ + 1 : ℕ) : ℝ) :=
      (div_le_iff₀ hTcℓ_pos).mpr (by linarith)
    have hlog_neg : Real.log ρ = -Real.log (ρ⁻¹) := by rw [Real.log_inv, neg_neg]
    calc ρ ^ (κ + 1)
        = Real.exp (((κ + 1 : ℕ) : ℝ) * Real.log ρ) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ.1, mul_comm]
      _ = Real.exp (-(((κ + 1 : ℕ) : ℝ) * Real.log (ρ⁻¹))) := by rw [hlog_neg]; ring_nf
      _ ≤ Real.exp (-(t / (Tc * (ℓ : ℝ)) * Real.log (ρ⁻¹))) :=
          Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hdiv_le hlog_inv_pos.le))
      _ = Real.exp (-ϱ * t) := by dsimp only [ϱ]; congr 1; ring
  rw [hrepr]
  have hvec_assoc :
      (leftProd stepXi (subseq (κ * ℓ)) j * leftProd stepXi 0 (subseq (κ * ℓ))) *ᵥ z 0 =
      leftProd stepXi (subseq (κ * ℓ)) j *ᵥ (leftProd stepXi 0 (subseq (κ * ℓ)) *ᵥ z 0) :=
    (Matrix.mulVec_mulVec _ _ _).symm
  rw [hvec_assoc]
  calc ‖WithLp.toLp 2 (generalXiMatrix net S hS hund A Gcpl j (t - S.instants j) *ᵥ
          (leftProd stepXi (subseq (κ * ℓ)) j *ᵥ (leftProd stepXi 0 (subseq (κ * ℓ)) *ᵥ z 0)))‖
      ≤ ‖generalXiMatrix net S hS hund A Gcpl j (t - S.instants j)‖ *
          (‖leftProd stepXi (subseq (κ * ℓ)) j‖ *
            (‖leftProd stepXi 0 (subseq (κ * ℓ))‖ * ‖WithLp.toLp 2 (z 0)‖)) :=
        (norm_toLp_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left
          ((norm_toLp_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left
            (norm_toLp_mulVec_le _ _) (norm_nonneg _))) (norm_nonneg _))
    _ ≤ (C₀ + C₁ * Real.exp (lamStar * Tc)) *
          (((C₀ + C₁) ^ Nat.ceil (Tc / S.dwellTime) * Real.exp (lamStar * Tc)) ^ ℓ *
            (ρ ^ κ * ‖WithLp.toLp 2 (z 0)‖)) :=
        mul_le_mul hXi_cur (mul_le_mul hXi_rem
          (mul_le_mul_of_nonneg_right (hprod_epoch κ) (norm_nonneg _))
          (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = (C₂ / ρ) * ρ ^ (κ + 1) * ‖WithLp.toLp 2 (z 0)‖ := by
        dsimp only [C₂]; rw [pow_succ]; field_simp [hρ.1.ne']
    _ ≤ (C₂ / ρ) * Real.exp (-ϱ * t) * ‖WithLp.toLp 2 (z 0)‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρ_pow_le (div_pos hC₂_pos hρ.1).le) (norm_nonneg _)

end DecayEngine

end Papers.arxiv_2602_07975
