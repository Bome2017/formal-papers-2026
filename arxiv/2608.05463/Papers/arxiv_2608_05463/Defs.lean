module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeongmin Chae, Usama Saleem, Selin Bac,
   Shaama Mallikarjun Sharada, Urbashi Mitra, "Structured Tensor Approximation from Lateral
   Slice Sampling via Basis and Manifold Priors", arXiv:2608.05463,
   https://arxiv.org/abs/2608.05463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import Mathlib.Analysis.Matrix.Order

/-!
# Definitions for Basis and Manifold Prior Tensor Approximation (BMTA)

Core definitions for third-order tensor unfoldings and foldings, multilinear rank, Tucker and
symmetric Tucker products, tensor norms and mode singular values, lateral slice sampling,
quasi-basis least-squares estimation, manifold-guided RBF interpolation weights, the BMTA
alternating gradient descent iterates, and the `GL(r₁) × GL(r₂)`-invariant factor distance.

## Main declarations

* `Papers.arxiv_2608_05463.Tensor3`, `unfold1`, `fold1`, `unfold2`, `fold2`, `unfold3`, `fold3`,
  `multilinearRank`: third-order real tensors, mode-`k` unfoldings and foldings, and multilinear
  rank.
* `Papers.arxiv_2608_05463.kronMat`, `mode1Prod`, `mode2Prod`, `mode3Prod`, `tuckerProd3`,
  `symTuckerProd`: flat-indexed Kronecker product, mode-`k` matrix products, and three-mode /
  symmetric Tucker products.
* `Papers.arxiv_2608_05463.tensorFrobNorm`, `tensorSpectralNorm`, `sigmaMax`, `sigmaMinPos`,
  `tensorSigmaMax`, `tensorSigmaMin`: tensor Frobenius and spectral norms and mode extremal
  nonzero singular values.
* `Papers.arxiv_2608_05463.sliceSamplingMatrix`, `rescaledSliceSamplingMatrix`,
  `sampledLateralSlices`, `basisCoeffEst`, `basisCoeffLeastSquares`, `rbfKernelWeight`,
  `rbfBandwidth`, `bmtaObjective`, `gradG`, `gradX1`, `gradX2`, `bmtaStep`, `bmtaIterate`:
  lateral slice sampling, closed-form and least-squares basis coefficient recovery, RBF kernel
  interpolation weights and bandwidth, and BMTA alternating gradient descent.
* `Papers.arxiv_2608_05463.FactorTriple`, `groupActFactor`, `factorDistSq`, `factorDist`,
  `IsAligned`, `IsGroundTruthTucker`, `xcheck1`, `xbar1`, `xcheck2`, `xbar2`, `sigmaMat1`,
  `sigmaMat2`: factor triples, invertible group action, alignment-invariant distance metric,
  ground-truth orthonormal Tucker model, Kronecker core products, and singular-value matrices.
* `Papers.arxiv_2608_05463.TuckerFactor4`, `tensor3SigmaMin`, `modeSigmaMat1`, `modeSigmaMat2`,
  `modeSigmaMat3`, `scaledAlignCostSq`, `scaledFactorDistSq`, `scaledFactorDist`: four-factor
  three-mode Tucker tuples and scaled `GL(r₁) × GL(r₂) × GL(r₃)` alignment distance.

## Source correspondence

* `Sections/03-Preliminary.tex`:
  - Tensor Frobenius and spectral norms (`L5-L23`) -> `tensorFrobNorm`, `tensorSpectralNorm`.
  - Definition 1 (`L37-L38`) -> `unfold1`, `fold1`, `unfold2`, `fold2`, `unfold3`, `fold3`.
  - Definition 2 (`L40-L42`) -> `multilinearRank`.
  - Definition 3 (`L54-L59`) -> `mode1Prod`, `mode2Prod`, `mode3Prod`, `tuckerProd3`.
  - Mode singular values (`L60-L69`) -> `sigmaMax`, `sigmaMinPos`, `tensorSigmaMax`,
    `tensorSigmaMin`.
* `Sections/04-Problem_Formulation.tex`:
  - Equation `\eqref{eq:Tucker}` (`L5-L11`) -> `symTuckerProd`, `IsGroundTruthTucker`.
  - Lateral slice sampling (`L22-L29`) -> `sliceSamplingMatrix`, `rescaledSliceSamplingMatrix`,
    `sampledLateralSlices`.
  - Equations `\eqref{eq:Qhat}` (`L86-L91`) and `\eqref{eq:weight}` (`L100-L107`) ->
    `basisCoeffEst`, `basisCoeffLeastSquares`, `rbfKernelWeight`, `rbfBandwidth`.
  - Equations `\eqref{eq:optimization}`, `\eqref{eq:grad_G}`, `\eqref{eq:iterate_g}`,
    `\eqref{eq:grad_X}`, `\eqref{eq:iterates}`, and Algorithm 1 (`\label{alg:alg}`, `L115-L169`) ->
    `bmtaObjective`, `gradG`, `gradX1`, `gradX2`, `bmtaStep`, `bmtaIterate`.
* `Sections/05-Analysis.tex`:
  - Equation `\eqref{eq:dist_f_fhat}` (`L28-L45`) -> `FactorTriple`, `groupActFactor`,
    `factorDistSq`, `factorDist`, `IsAligned`, `sigmaMat1`, `sigmaMat2`.
* `Sections/10-Appendix3.tex`:
  - Equations `(63)-(68)` (`L63-L68`) -> `xcheck1`, `xbar1`, `xcheck2`, `xbar2`.
  - Lemma 7 (`lem:scaled_inf`, `L234-L270`) -> `TuckerFactor4`, `tensor3SigmaMin`,
    `modeSigmaMat1`, `modeSigmaMat2`, `modeSigmaMat3`, `scaledAlignCostSq`, `scaledFactorDistSq`,
    `scaledFactorDist`.

## Formalization notes

* In Eq. (7) (`eq:Qhat`) and Algorithm 1 line 4 (`Sections/04-Problem_Formulation.tex:91,123`), the
  printed closed form `basisCoeffEst` (`fold₂(Ψ† C_(2)) ×₂ S†`) is generally NOT a solution to the
  least-squares problem `argmin ‖C_(2) - Ψ (Qbar ×₂ S)_(2)‖_F²` when `d < n`. The true
  minimum-norm least-squares minimizer is `basisCoeffLeastSquares` (`fold₂((Ψ S)† C_(2))`).
* In `eq:grad_X` (`Sections/04-Problem_Formulation.tex:163`), the quadratic term is printed
  with a minus sign `- 2 X_n (B_n B_nᵀ)` instead of `+ 2 X_n (B_n B_nᵀ)`; `gradX1` and `gradX2`
  use the true positive gradient matching the proof in `Sections/10-Appendix3.tex:442-460`.
* While `eq:iterate_g` and `eq:iterates` (`Sections/04-Problem_Formulation.tex:154`,
  `167-169`) specify the common step size `η` for all three updates, the proof of Lemma 1 in
  `Sections/10-Appendix3.tex:729` expands the core update with `(1 - η)` (effectively step size
  `η / 2`). `bmtaStep` follows the algorithm definition in `04-Problem_Formulation.tex`.
-/

public section

namespace Papers.arxiv_2608_05463

open Matrix

/-- A third-order real tensor of dimensions `I₁ × I₂ × I₃`. -/
abbrev Tensor3 (I₁ I₂ I₃ : ℕ) : Type := Fin I₁ → Fin I₂ → Fin I₃ → ℝ

section Unfolding

variable {I₁ I₂ I₃ : ℕ}

/-- Mode-1 matricization `X_(1) ∈ ℝ^{I₁ × (I₂ I₃)}` in lexicographical order via `finProdFinEquiv`
(column-permutation equivalent to Definition 1). -/
def unfold1 (X : Tensor3 I₁ I₂ I₃) : Matrix (Fin I₁) (Fin (I₂ * I₃)) ℝ :=
  Matrix.of fun i₁ col ↦
    let p := finProdFinEquiv.symm col
    X i₁ p.1 p.2

theorem unfold1_def (X : Tensor3 I₁ I₂ I₃) :
    unfold1 X = Matrix.of fun i₁ col ↦
      let p := finProdFinEquiv.symm col
      X i₁ p.1 p.2 := by
  unfold unfold1; rfl

@[simp] theorem unfold1_apply (X : Tensor3 I₁ I₂ I₃) (i₁ : Fin I₁) (col : Fin (I₂ * I₃)) :
    unfold1 X i₁ col = X i₁ (finProdFinEquiv.symm col).1 (finProdFinEquiv.symm col).2 := by
  unfold unfold1; rfl

theorem unfold1_apply_pair (X : Tensor3 I₁ I₂ I₃)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    unfold1 X i₁ (finProdFinEquiv (i₂, i₃)) = X i₁ i₂ i₃ := by
  rw [unfold1_apply, finProdFinEquiv.symm_apply_apply]

/-- Inverse mode-1 folding `fold₁ : ℝ^{I₁ × (I₂ I₃)} → ℝ^{I₁ × I₂ × I₃}` (Definition 1). -/
def fold1 (M : Matrix (Fin I₁) (Fin (I₂ * I₃)) ℝ) : Tensor3 I₁ I₂ I₃ :=
  fun i₁ i₂ i₃ ↦ M i₁ (finProdFinEquiv (i₂, i₃))

theorem fold1_def (M : Matrix (Fin I₁) (Fin (I₂ * I₃)) ℝ) :
    fold1 M = fun i₁ i₂ i₃ ↦ M i₁ (finProdFinEquiv (i₂, i₃)) := by
  unfold fold1; rfl

@[simp] theorem fold1_apply (M : Matrix (Fin I₁) (Fin (I₂ * I₃)) ℝ)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    fold1 M i₁ i₂ i₃ = M i₁ (finProdFinEquiv (i₂, i₃)) := by
  unfold fold1; rfl

@[simp] theorem fold1_unfold1 (X : Tensor3 I₁ I₂ I₃) : fold1 (unfold1 X) = X := by
  ext i₁ i₂ i₃
  simp

@[simp] theorem unfold1_fold1 (M : Matrix (Fin I₁) (Fin (I₂ * I₃)) ℝ) :
    unfold1 (fold1 M) = M := by
  ext i₁ col
  rw [unfold1_apply, fold1_apply, finProdFinEquiv.apply_symm_apply]

/-- Mode-2 matricization `X_(2) ∈ ℝ^{I₂ × (I₁ I₃)}` in lexicographical order via `finProdFinEquiv`
(column-permutation equivalent to Definition 1). -/
def unfold2 (X : Tensor3 I₁ I₂ I₃) : Matrix (Fin I₂) (Fin (I₁ * I₃)) ℝ :=
  Matrix.of fun i₂ col ↦
    let p := finProdFinEquiv.symm col
    X p.1 i₂ p.2

theorem unfold2_def (X : Tensor3 I₁ I₂ I₃) :
    unfold2 X = Matrix.of fun i₂ col ↦
      let p := finProdFinEquiv.symm col
      X p.1 i₂ p.2 := by
  unfold unfold2; rfl

@[simp] theorem unfold2_apply (X : Tensor3 I₁ I₂ I₃) (i₂ : Fin I₂) (col : Fin (I₁ * I₃)) :
    unfold2 X i₂ col = X (finProdFinEquiv.symm col).1 i₂ (finProdFinEquiv.symm col).2 := by
  unfold unfold2; rfl

theorem unfold2_apply_pair (X : Tensor3 I₁ I₂ I₃)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    unfold2 X i₂ (finProdFinEquiv (i₁, i₃)) = X i₁ i₂ i₃ := by
  rw [unfold2_apply, finProdFinEquiv.symm_apply_apply]

/-- Inverse mode-2 folding `fold₂ : ℝ^{I₂ × (I₁ I₃)} → ℝ^{I₁ × I₂ × I₃}` (Definition 1). -/
def fold2 (M : Matrix (Fin I₂) (Fin (I₁ * I₃)) ℝ) : Tensor3 I₁ I₂ I₃ :=
  fun i₁ i₂ i₃ ↦ M i₂ (finProdFinEquiv (i₁, i₃))

theorem fold2_def (M : Matrix (Fin I₂) (Fin (I₁ * I₃)) ℝ) :
    fold2 M = fun i₁ i₂ i₃ ↦ M i₂ (finProdFinEquiv (i₁, i₃)) := by
  unfold fold2; rfl

@[simp] theorem fold2_apply (M : Matrix (Fin I₂) (Fin (I₁ * I₃)) ℝ)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    fold2 M i₁ i₂ i₃ = M i₂ (finProdFinEquiv (i₁, i₃)) := by
  unfold fold2; rfl

@[simp] theorem fold2_unfold2 (X : Tensor3 I₁ I₂ I₃) : fold2 (unfold2 X) = X := by
  ext i₁ i₂ i₃
  simp

@[simp] theorem unfold2_fold2 (M : Matrix (Fin I₂) (Fin (I₁ * I₃)) ℝ) :
    unfold2 (fold2 M) = M := by
  ext i₂ col
  rw [unfold2_apply, fold2_apply, finProdFinEquiv.apply_symm_apply]

/-- Mode-3 matricization `X_(3) ∈ ℝ^{I₃ × (I₁ I₂)}` in lexicographical order via `finProdFinEquiv`
(column-permutation equivalent to Definition 1). -/
def unfold3 (X : Tensor3 I₁ I₂ I₃) : Matrix (Fin I₃) (Fin (I₁ * I₂)) ℝ :=
  Matrix.of fun i₃ col ↦
    let p := finProdFinEquiv.symm col
    X p.1 p.2 i₃

theorem unfold3_def (X : Tensor3 I₁ I₂ I₃) :
    unfold3 X = Matrix.of fun i₃ col ↦
      let p := finProdFinEquiv.symm col
      X p.1 p.2 i₃ := by
  unfold unfold3; rfl

@[simp] theorem unfold3_apply (X : Tensor3 I₁ I₂ I₃) (i₃ : Fin I₃) (col : Fin (I₁ * I₂)) :
    unfold3 X i₃ col = X (finProdFinEquiv.symm col).1 (finProdFinEquiv.symm col).2 i₃ := by
  unfold unfold3; rfl

theorem unfold3_apply_pair (X : Tensor3 I₁ I₂ I₃)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    unfold3 X i₃ (finProdFinEquiv (i₁, i₂)) = X i₁ i₂ i₃ := by
  rw [unfold3_apply, finProdFinEquiv.symm_apply_apply]

/-- Inverse mode-3 folding `fold₃ : ℝ^{I₃ × (I₁ I₂)} → ℝ^{I₁ × I₂ × I₃}` (Definition 1). -/
def fold3 (M : Matrix (Fin I₃) (Fin (I₁ * I₂)) ℝ) : Tensor3 I₁ I₂ I₃ :=
  fun i₁ i₂ i₃ ↦ M i₃ (finProdFinEquiv (i₁, i₂))

theorem fold3_def (M : Matrix (Fin I₃) (Fin (I₁ * I₂)) ℝ) :
    fold3 M = fun i₁ i₂ i₃ ↦ M i₃ (finProdFinEquiv (i₁, i₂)) := by
  unfold fold3; rfl

@[simp] theorem fold3_apply (M : Matrix (Fin I₃) (Fin (I₁ * I₂)) ℝ)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    fold3 M i₁ i₂ i₃ = M i₃ (finProdFinEquiv (i₁, i₂)) := by
  unfold fold3; rfl

@[simp] theorem fold3_unfold3 (X : Tensor3 I₁ I₂ I₃) : fold3 (unfold3 X) = X := by
  ext i₁ i₂ i₃
  simp

@[simp] theorem unfold3_fold3 (M : Matrix (Fin I₃) (Fin (I₁ * I₂)) ℝ) :
    unfold3 (fold3 M) = M := by
  ext i₃ col
  rw [unfold3_apply, fold3_apply, finProdFinEquiv.apply_symm_apply]

/-- Multilinear rank `(rank(X_(1)), rank(X_(2)), rank(X_(3)))` of a third-order tensor
(Definition 2). -/
noncomputable def multilinearRank (X : Tensor3 I₁ I₂ I₃) : ℕ × ℕ × ℕ :=
  ((unfold1 X).rank, (unfold2 X).rank, (unfold3 X).rank)

theorem multilinearRank_def (X : Tensor3 I₁ I₂ I₃) :
    multilinearRank X = ((unfold1 X).rank, (unfold2 X).rank, (unfold3 X).rank) := by
  unfold multilinearRank; rfl

end Unfolding

section ModeProducts

/-- Flat-indexed Kronecker product `A ⊗ B ∈ ℝ^{(n l) × (p m)}` aligned with `finProdFinEquiv`,
satisfying `(A ⊗ B)_{(i₂, i₁), (j₂, j₁)} = A_{i₂, j₂} * B_{i₁, j₁}`. -/
def kronMat {l m n p : ℕ} (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin (n * l)) (Fin (p * m)) ℝ :=
  Matrix.of fun row col ↦
    let r := finProdFinEquiv.symm row
    let c := finProdFinEquiv.symm col
    A r.2 c.2 * B r.1 c.1

theorem kronMat_def {l m n p : ℕ} (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    kronMat A B = Matrix.of fun row col ↦
      let r := finProdFinEquiv.symm row
      let c := finProdFinEquiv.symm col
      A r.2 c.2 * B r.1 c.1 := by
  unfold kronMat; rfl

@[simp] theorem kronMat_apply {l m n p : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (row : Fin (n * l)) (col : Fin (p * m)) :
    kronMat A B row col =
      A (finProdFinEquiv.symm row).2 (finProdFinEquiv.symm col).2 *
        B (finProdFinEquiv.symm row).1 (finProdFinEquiv.symm col).1 := by
  unfold kronMat; rfl

theorem kronMat_apply_pair {l m n p : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (i₁ : Fin n) (i₂ : Fin l) (j₁ : Fin p) (j₂ : Fin m) :
    kronMat A B (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) = A i₂ j₂ * B i₁ j₁ := by
  rw [kronMat_apply, finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]

/-- Mode-1 tensor-matrix product `X ×₁ B` (Section 2). -/
def mode1Prod {I₁ I₂ I₃ J : ℕ} (B : Matrix (Fin J) (Fin I₁) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    Tensor3 J I₂ I₃ :=
  fun j i₂ i₃ ↦ ∑ i₁ : Fin I₁, B j i₁ * X i₁ i₂ i₃

theorem mode1Prod_def {I₁ I₂ I₃ J : ℕ} (B : Matrix (Fin J) (Fin I₁) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    mode1Prod B X = fun j i₂ i₃ ↦ ∑ i₁ : Fin I₁, B j i₁ * X i₁ i₂ i₃ := by
  unfold mode1Prod; rfl

@[simp] theorem mode1Prod_apply {I₁ I₂ I₃ J : ℕ}
    (B : Matrix (Fin J) (Fin I₁) ℝ) (X : Tensor3 I₁ I₂ I₃)
    (j : Fin J) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    mode1Prod B X j i₂ i₃ = ∑ i₁ : Fin I₁, B j i₁ * X i₁ i₂ i₃ := by
  unfold mode1Prod; rfl

/-- Mode-2 tensor-matrix product `X ×₂ B` (Section 2). -/
def mode2Prod {I₁ I₂ I₃ J : ℕ} (B : Matrix (Fin J) (Fin I₂) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    Tensor3 I₁ J I₃ :=
  fun i₁ j i₃ ↦ ∑ i₂ : Fin I₂, B j i₂ * X i₁ i₂ i₃

theorem mode2Prod_def {I₁ I₂ I₃ J : ℕ} (B : Matrix (Fin J) (Fin I₂) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    mode2Prod B X = fun i₁ j i₃ ↦ ∑ i₂ : Fin I₂, B j i₂ * X i₁ i₂ i₃ := by
  unfold mode2Prod; rfl

@[simp] theorem mode2Prod_apply {I₁ I₂ I₃ J : ℕ}
    (B : Matrix (Fin J) (Fin I₂) ℝ) (X : Tensor3 I₁ I₂ I₃)
    (i₁ : Fin I₁) (j : Fin J) (i₃ : Fin I₃) :
    mode2Prod B X i₁ j i₃ = ∑ i₂ : Fin I₂, B j i₂ * X i₁ i₂ i₃ := by
  unfold mode2Prod; rfl

/-- Mode-3 tensor-matrix product `X ×₃ B` (Section 2). -/
def mode3Prod {I₁ I₂ I₃ J : ℕ} (B : Matrix (Fin J) (Fin I₃) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    Tensor3 I₁ I₂ J :=
  fun i₁ i₂ j ↦ ∑ i₃ : Fin I₃, B j i₃ * X i₁ i₂ i₃

theorem mode3Prod_def {I₁ I₂ I₃ J : ℕ} (B : Matrix (Fin J) (Fin I₃) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    mode3Prod B X = fun i₁ i₂ j ↦ ∑ i₃ : Fin I₃, B j i₃ * X i₁ i₂ i₃ := by
  unfold mode3Prod; rfl

@[simp] theorem mode3Prod_apply {I₁ I₂ I₃ J : ℕ}
    (B : Matrix (Fin J) (Fin I₃) ℝ) (X : Tensor3 I₁ I₂ I₃)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (j : Fin J) :
    mode3Prod B X i₁ i₂ j = ∑ i₃ : Fin I₃, B j i₃ * X i₁ i₂ i₃ := by
  unfold mode3Prod; rfl

/-- Three-mode Tucker product `(A₁, A₂, A₃) · S = S ×₁ A₁ ×₂ A₂ ×₃ A₃` (Definition 3). -/
def tuckerProd3 {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃)
    (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ)
    (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) : Tensor3 I₁ I₂ I₃ :=
  fun i₁ i₂ i₃ ↦
    ∑ j₁ : Fin R₁, ∑ j₂ : Fin R₂, ∑ j₃ : Fin R₃,
      A₁ i₁ j₁ * A₂ i₂ j₂ * A₃ i₃ j₃ * S j₁ j₂ j₃

theorem tuckerProd3_def {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃)
    (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ)
    (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    tuckerProd3 S A₁ A₂ A₃ = fun i₁ i₂ i₃ ↦
      ∑ j₁ : Fin R₁, ∑ j₂ : Fin R₂, ∑ j₃ : Fin R₃,
        A₁ i₁ j₁ * A₂ i₂ j₂ * A₃ i₃ j₃ * S j₁ j₂ j₃ := by
  unfold tuckerProd3; rfl

@[simp] theorem tuckerProd3_apply {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (S : Tensor3 R₁ R₂ R₃)
    (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ)
    (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    tuckerProd3 S A₁ A₂ A₃ i₁ i₂ i₃ =
      ∑ j₁ : Fin R₁, ∑ j₂ : Fin R₂, ∑ j₃ : Fin R₃,
        A₁ i₁ j₁ * A₂ i₂ j₂ * A₃ i₃ j₃ * S j₁ j₂ j₃ := by
  unfold tuckerProd3; rfl

/-- Symmetric-mode Tucker product `(X₁, X₂, X₁) · G = G ×₁ X₁ ×₂ X₂ ×₃ X₁` (Equation 3). -/
def symTuckerProd {m n r₁ r₂ : ℕ}
    (X₁ : Matrix (Fin m) (Fin r₁) ℝ)
    (X₂ : Matrix (Fin n) (Fin r₂) ℝ)
    (G : Tensor3 r₁ r₂ r₁) : Tensor3 m n m :=
  tuckerProd3 G X₁ X₂ X₁

theorem symTuckerProd_def {m n r₁ r₂ : ℕ}
    (X₁ : Matrix (Fin m) (Fin r₁) ℝ)
    (X₂ : Matrix (Fin n) (Fin r₂) ℝ)
    (G : Tensor3 r₁ r₂ r₁) :
    symTuckerProd X₁ X₂ G = tuckerProd3 G X₁ X₂ X₁ := by
  unfold symTuckerProd; rfl

@[simp] theorem symTuckerProd_apply {m n r₁ r₂ : ℕ}
    (X₁ : Matrix (Fin m) (Fin r₁) ℝ)
    (X₂ : Matrix (Fin n) (Fin r₂) ℝ)
    (G : Tensor3 r₁ r₂ r₁)
    (i₁ : Fin m) (i₂ : Fin n) (i₃ : Fin m) :
    symTuckerProd X₁ X₂ G i₁ i₂ i₃ = tuckerProd3 G X₁ X₂ X₁ i₁ i₂ i₃ := by
  unfold symTuckerProd; rfl

/-- Canonical bridge from `Tensor3 I₁ I₂ I₃` to dependent multiway coordinates
`((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → ℝ`. -/
def toMultiway {I₁ I₂ I₃ : ℕ} (X : Tensor3 I₁ I₂ I₃) :
    ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → ℝ :=
  fun idx ↦ X (idx 0) (idx 1) (idx 2)

@[simp] theorem toMultiway_apply {I₁ I₂ I₃ : ℕ} (X : Tensor3 I₁ I₂ I₃)
    (idx : (k : Fin 3) → Fin (![I₁, I₂, I₃] k)) :
    toMultiway X idx = X (idx 0) (idx 1) (idx 2) := by
  unfold toMultiway; rfl

/-- Canonical bridge from `(X₁, X₂, X₃, G)` to `Matrix.TuckerDecomp`. -/
def toTuckerDecomp {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (G : Tensor3 R₁ R₂ R₃)
    (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ)
    (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    Matrix.TuckerDecomp 3 ![I₁, I₂, I₃] ![R₁, R₂, R₃] ℝ where
  core := toMultiway G
  factors
    | 0 => A₁
    | 1 => A₂
    | 2 => A₃

@[simp] theorem toTuckerDecomp_core {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (G : Tensor3 R₁ R₂ R₃)
    (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ)
    (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    (toTuckerDecomp G A₁ A₂ A₃).core = toMultiway G := by
  unfold toTuckerDecomp; rfl

@[simp] theorem toTuckerDecomp_factors_zero {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (G : Tensor3 R₁ R₂ R₃)
    (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ)
    (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    (toTuckerDecomp G A₁ A₂ A₃).factors 0 = A₁ := by
  unfold toTuckerDecomp; rfl

@[simp] theorem toTuckerDecomp_factors_one {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (G : Tensor3 R₁ R₂ R₃)
    (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ)
    (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    (toTuckerDecomp G A₁ A₂ A₃).factors 1 = A₂ := by
  unfold toTuckerDecomp; rfl

@[simp] theorem toTuckerDecomp_factors_two {I₁ I₂ I₃ R₁ R₂ R₃ : ℕ}
    (G : Tensor3 R₁ R₂ R₃)
    (A₁ : Matrix (Fin I₁) (Fin R₁) ℝ)
    (A₂ : Matrix (Fin I₂) (Fin R₂) ℝ)
    (A₃ : Matrix (Fin I₃) (Fin R₃) ℝ) :
    (toTuckerDecomp G A₁ A₂ A₃).factors 2 = A₃ := by
  unfold toTuckerDecomp; rfl

end ModeProducts

section NormsAndSingularValues

/-- Frobenius inner product `⟨X, Y⟩ = ∑_{i₁, i₂, i₃} X(i₁, i₂, i₃) Y(i₁, i₂, i₃)`. -/
def tensorFrobInner {I₁ I₂ I₃ : ℕ} (X Y : Tensor3 I₁ I₂ I₃) : ℝ :=
  ∑ i₁ : Fin I₁, ∑ i₂ : Fin I₂, ∑ i₃ : Fin I₃, X i₁ i₂ i₃ * Y i₁ i₂ i₃

theorem tensorFrobInner_def {I₁ I₂ I₃ : ℕ} (X Y : Tensor3 I₁ I₂ I₃) :
    tensorFrobInner X Y =
      ∑ i₁ : Fin I₁, ∑ i₂ : Fin I₂, ∑ i₃ : Fin I₃, X i₁ i₂ i₃ * Y i₁ i₂ i₃ := by
  unfold tensorFrobInner; rfl

/-- Tensor Frobenius norm `‖X‖_F = √⟨X, X⟩` (Section 2). -/
noncomputable def tensorFrobNorm {I₁ I₂ I₃ : ℕ} (X : Tensor3 I₁ I₂ I₃) : ℝ :=
  Real.sqrt (tensorFrobInner X X)

theorem tensorFrobNorm_def {I₁ I₂ I₃ : ℕ} (X : Tensor3 I₁ I₂ I₃) :
    tensorFrobNorm X = Real.sqrt (tensorFrobInner X X) := by
  unfold tensorFrobNorm; rfl

/-- Euclidean `ℓ₂` norm of a finite coordinate vector. -/
noncomputable def vecTwoNorm {k : ℕ} (u : Fin k → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin k, u i ^ 2)

theorem vecTwoNorm_def {k : ℕ} (u : Fin k → ℝ) :
    vecTwoNorm u = Real.sqrt (∑ i : Fin k, u i ^ 2) := by
  unfold vecTwoNorm; rfl

/-- Tensor spectral norm `‖X‖ = sup_{‖uₖ‖₂ ≤ 1} |⟨X, u₁ ∘ u₂ ∘ u₃⟩|` (Section 2). -/
noncomputable def tensorSpectralNorm {I₁ I₂ I₃ : ℕ} (X : Tensor3 I₁ I₂ I₃) : ℝ :=
  sSup { r : ℝ | ∃ (u₁ : Fin I₁ → ℝ) (u₂ : Fin I₂ → ℝ) (u₃ : Fin I₃ → ℝ),
    vecTwoNorm u₁ ≤ 1 ∧ vecTwoNorm u₂ ≤ 1 ∧ vecTwoNorm u₃ ≤ 1 ∧
      r = |∑ i₁ : Fin I₁, ∑ i₂ : Fin I₂, ∑ i₃ : Fin I₃,
            X i₁ i₂ i₃ * (u₁ i₁ * u₂ i₂ * u₃ i₃)| }

theorem tensorSpectralNorm_def {I₁ I₂ I₃ : ℕ} (X : Tensor3 I₁ I₂ I₃) :
    tensorSpectralNorm X =
      sSup { r : ℝ | ∃ (u₁ : Fin I₁ → ℝ) (u₂ : Fin I₂ → ℝ) (u₃ : Fin I₃ → ℝ),
        vecTwoNorm u₁ ≤ 1 ∧ vecTwoNorm u₂ ≤ 1 ∧ vecTwoNorm u₃ ≤ 1 ∧
          r = |∑ i₁ : Fin I₁, ∑ i₂ : Fin I₂, ∑ i₃ : Fin I₃,
                X i₁ i₂ i₃ * (u₁ i₁ * u₂ i₂ * u₃ i₃)| } := by
  unfold tensorSpectralNorm; rfl

/-- Largest singular value `σ₁(A) = ‖A‖₂` of a real matrix. -/
noncomputable def sigmaMax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Matrix.spectralNorm A

theorem sigmaMax_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    sigmaMax A = Matrix.spectralNorm A := by
  unfold sigmaMax; rfl

/-- Smallest nonzero singular value `σ_{rank(A)}(A)` of a real matrix (`0` if `A = 0`). -/
noncomputable def sigmaMinPos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if _ : 0 < A.rank then A.singularValue (A.rank - 1) else 0

theorem sigmaMinPos_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    sigmaMinPos A = if _ : 0 < A.rank then A.singularValue (A.rank - 1) else 0 := by
  unfold sigmaMinPos; rfl

/-- Maximum mode singular value `γ = max {σ₁(H_(1)), σ₁(H_(2))}` (Section 4.2). -/
noncomputable def tensorSigmaMax {m n : ℕ} (H : Tensor3 m n m) : ℝ :=
  max (sigmaMax (unfold1 H)) (sigmaMax (unfold2 H))

theorem tensorSigmaMax_def {m n : ℕ} (H : Tensor3 m n m) :
    tensorSigmaMax H = max (sigmaMax (unfold1 H)) (sigmaMax (unfold2 H)) := by
  unfold tensorSigmaMax; rfl

/-- Minimum nonzero mode singular value `σ_min(H) = min_{k=1,2} σ_min(H_(k))`
(Section 4.2). -/
noncomputable def tensorSigmaMin {m n : ℕ} (H : Tensor3 m n m) : ℝ :=
  min (sigmaMinPos (unfold1 H)) (sigmaMinPos (unfold2 H))

theorem tensorSigmaMin_def {m n : ℕ} (H : Tensor3 m n m) :
    tensorSigmaMin H = min (sigmaMinPos (unfold1 H)) (sigmaMinPos (unfold2 H)) := by
  unfold tensorSigmaMin; rfl

end NormsAndSingularValues

section SamplingAndBMTA

/-- Lateral slice selection matrix `Ψ = I_Ω ∈ {0, 1}^{d × n}` indexed by an ordered enumeration
`e : Fin d ≃ Ω` of `Ω ⊆ Fin n` (Section 3.1). -/
def sliceSamplingMatrix {n d : ℕ} (Ω : Finset (Fin n)) (e : Fin d ≃ Ω) :
    Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun p j ↦ if (e p).1 = j then 1 else 0

@[simp] theorem sliceSamplingMatrix_apply {n d : ℕ} (Ω : Finset (Fin n)) (e : Fin d ≃ Ω)
    (p : Fin d) (j : Fin n) :
    sliceSamplingMatrix Ω e p j = if (e p).1 = j then 1 else 0 := by
  unfold sliceSamplingMatrix; rfl

/-- Rescaled lateral slice sampling matrix `√(n / d) I_Ω ∈ ℝ^{d × n}` preserving second moments
in expectation (`E[Ψᵀ Ψ] = I_n`) (Lemmas 3, 4, and 5). -/
noncomputable def rescaledSliceSamplingMatrix {n d : ℕ} (Ω : Finset (Fin n)) (e : Fin d ≃ Ω) :
    Matrix (Fin d) (Fin n) ℝ :=
  Real.sqrt ((n : ℝ) / (d : ℝ)) • sliceSamplingMatrix Ω e

@[simp] theorem rescaledSliceSamplingMatrix_apply {n d : ℕ} (Ω : Finset (Fin n)) (e : Fin d ≃ Ω)
    (p : Fin d) (j : Fin n) :
    rescaledSliceSamplingMatrix Ω e p j =
      Real.sqrt ((n : ℝ) / (d : ℝ)) * sliceSamplingMatrix Ω e p j := by
  unfold rescaledSliceSamplingMatrix; rfl

/-- Tensor of `d` sampled lateral slices `C = fold₂(Ψ H_(2)) ∈ ℝ^{m × d × m}` (Section 3.1). -/
def sampledLateralSlices {m n d : ℕ}
    (H : Tensor3 m n m) (Psi : Matrix (Fin d) (Fin n) ℝ) : Tensor3 m d m :=
  fold2 (Psi * unfold2 H)

theorem sampledLateralSlices_def {m n d : ℕ}
    (H : Tensor3 m n m) (Psi : Matrix (Fin d) (Fin n) ℝ) :
    sampledLateralSlices H Psi = fold2 (Psi * unfold2 H) := by
  unfold sampledLateralSlices; rfl

/-- Closed-form basis coefficient tensor estimator printed in Eq. (7) / Algorithm 1 line 4:
`Q̂ = fold₂(Ψ† C_(2)) ×₂ S† ∈ ℝ^{m × l × m}`. Note that when `d < n`, this need not solve the
least-squares problem `basisCoeffLeastSquares` (`Counterexamples.lean`). -/
noncomputable def basisCoeffEst {m n d l : ℕ}
    (C : Tensor3 m d m) (Psi : Matrix (Fin d) (Fin n) ℝ) (S : Matrix (Fin n) (Fin l) ℝ) :
    Tensor3 m l m :=
  mode2Prod S.pinv (fold2 (Psi.pinv * unfold2 C))

theorem basisCoeffEst_def {m n d l : ℕ}
    (C : Tensor3 m d m) (Psi : Matrix (Fin d) (Fin n) ℝ) (S : Matrix (Fin n) (Fin l) ℝ) :
    basisCoeffEst C Psi S = mode2Prod S.pinv (fold2 (Psi.pinv * unfold2 C)) := by
  unfold basisCoeffEst; rfl

/-- Minimum-norm least-squares basis coefficient tensor estimator solving Eq. (7)
(`eq:Qhat`): `Q̂_ls = fold₂((Ψ S)† C_(2)) ∈ ℝ^{m × l × m}`. -/
noncomputable def basisCoeffLeastSquares {m n d l : ℕ}
    (C : Tensor3 m d m) (Psi : Matrix (Fin d) (Fin n) ℝ) (S : Matrix (Fin n) (Fin l) ℝ) :
    Tensor3 m l m :=
  fold2 ((Psi * S).pinv * unfold2 C)

theorem basisCoeffLeastSquares_def {m n d l : ℕ}
    (C : Tensor3 m d m) (Psi : Matrix (Fin d) (Fin n) ℝ) (S : Matrix (Fin n) (Fin l) ℝ) :
    basisCoeffLeastSquares C Psi S = fold2 ((Psi * S).pinv * unfold2 C) := by
  unfold basisCoeffLeastSquares; rfl

/-- Gaussian RBF kernel weight `w̃_{j, i} = exp(-|s_j - s_i|² / (2 σ²))` along the reaction
coordinate `s : Fin n → ℝ` (Equation 7). -/
noncomputable def rbfKernelWeight {n : ℕ} (s : Fin n → ℝ) (sigma : ℝ) (j i : Fin n) : ℝ :=
  Real.exp (-((s j - s i) ^ 2) / (2 * sigma ^ 2))

theorem rbfKernelWeight_def {n : ℕ} (s : Fin n → ℝ) (sigma : ℝ) (j i : Fin n) :
    rbfKernelWeight s sigma j i = Real.exp (-((s j - s i) ^ 2) / (2 * sigma ^ 2)) := by
  unfold rbfKernelWeight; rfl

/-- Average spacing kernel bandwidth `σ = (1 / (d - 1)) ∑_{p=0}^{d-2} |s_{i_{p+1}} - s_{i_p}|`
along ordered sampled reaction-coordinate indices `idx : Fin d → Fin n`
(`Sections/04-Problem_Formulation.tex:107`). -/
noncomputable def rbfBandwidth {n d : ℕ} (s : Fin n → ℝ) (idx : Fin d → Fin n) : ℝ :=
  if _ : 2 ≤ d then
    (1 / ((d : ℝ) - 1)) *
      ∑ p : Fin (d - 1), |s (idx ⟨p.1 + 1, by omega⟩) - s (idx ⟨p.1, by omega⟩)|
  else 0

theorem rbfBandwidth_def {n d : ℕ} (s : Fin n → ℝ) (idx : Fin d → Fin n) :
    rbfBandwidth s idx =
      if _ : 2 ≤ d then
        (1 / ((d : ℝ) - 1)) *
          ∑ p : Fin (d - 1), |s (idx ⟨p.1 + 1, by omega⟩) - s (idx ⟨p.1, by omega⟩)|
      else 0 := by
  unfold rbfBandwidth; rfl

/-- Non-convex BMTA objective `f(G, X₁, X₂)` balancing the quasi-basis prior `Q̂ ×₂ S` and the
manifold-guided interpolation prior `C ×₂ Λ̂_Ω` (Equation 8). -/
noncomputable def bmtaObjective {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ)
    (G : Tensor3 r₁ r₂ r₁)
    (X₁ : Matrix (Fin m) (Fin r₁) ℝ)
    (X₂ : Matrix (Fin n) (Fin r₂) ℝ) : ℝ :=
  alpha * tensorFrobNorm (mode2Prod S Qhat - symTuckerProd X₁ X₂ G) ^ 2 +
    (1 - alpha) * tensorFrobNorm (mode2Prod Lambda C - symTuckerProd X₁ X₂ G) ^ 2

theorem bmtaObjective_def {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ)
    (G : Tensor3 r₁ r₂ r₁)
    (X₁ : Matrix (Fin m) (Fin r₁) ℝ)
    (X₂ : Matrix (Fin n) (Fin r₂) ℝ) :
    bmtaObjective Qhat S C Lambda alpha G X₁ X₂ =
      alpha * tensorFrobNorm (mode2Prod S Qhat - symTuckerProd X₁ X₂ G) ^ 2 +
        (1 - alpha) * tensorFrobNorm (mode2Prod Lambda C - symTuckerProd X₁ X₂ G) ^ 2 := by
  unfold bmtaObjective; rfl

/-- Gradient `∇_G f(G, X₁, X₂)` with respect to the core tensor `G` (Equation 9). -/
def gradG {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ)
    (G : Tensor3 r₁ r₂ r₁)
    (X₁ : Matrix (Fin m) (Fin r₁) ℝ)
    (X₂ : Matrix (Fin n) (Fin r₂) ℝ) : Tensor3 r₁ r₂ r₁ :=
  (-2 * alpha) • tuckerProd3 (mode2Prod S Qhat) X₁ᵀ X₂ᵀ X₁ᵀ +
    (-2 * (1 - alpha)) • tuckerProd3 (mode2Prod Lambda C) X₁ᵀ X₂ᵀ X₁ᵀ +
    (2 : ℝ) • tuckerProd3 G (X₁ᵀ * X₁) (X₂ᵀ * X₂) (X₁ᵀ * X₁)

theorem gradG_def {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ)
    (G : Tensor3 r₁ r₂ r₁)
    (X₁ : Matrix (Fin m) (Fin r₁) ℝ)
    (X₂ : Matrix (Fin n) (Fin r₂) ℝ) :
    gradG Qhat S C Lambda alpha G X₁ X₂ =
      (-2 * alpha) • tuckerProd3 (mode2Prod S Qhat) X₁ᵀ X₂ᵀ X₁ᵀ +
        (-2 * (1 - alpha)) • tuckerProd3 (mode2Prod Lambda C) X₁ᵀ X₂ᵀ X₁ᵀ +
        (2 : ℝ) • tuckerProd3 G (X₁ᵀ * X₁) (X₂ᵀ * X₂) (X₁ᵀ * X₁) := by
  unfold gradG; rfl

/-- Mode-1 factor gradient direction `∇_{X₁} f(G, X₁, X₂)` in matricized form (Equation 12). -/
def gradX1 {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ)
    (G : Tensor3 r₁ r₂ r₁)
    (X₁ : Matrix (Fin m) (Fin r₁) ℝ)
    (X₂ : Matrix (Fin n) (Fin r₂) ℝ) : Matrix (Fin m) (Fin r₁) ℝ :=
  let B₁ := unfold1 G * (kronMat X₁ X₂)ᵀ
  (-2 * alpha) • (unfold1 (mode2Prod S Qhat) * B₁ᵀ) +
    (-2 * (1 - alpha)) • (unfold1 (mode2Prod Lambda C) * B₁ᵀ) +
    (2 : ℝ) • (X₁ * (B₁ * B₁ᵀ))

theorem gradX1_def {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ)
    (G : Tensor3 r₁ r₂ r₁)
    (X₁ : Matrix (Fin m) (Fin r₁) ℝ)
    (X₂ : Matrix (Fin n) (Fin r₂) ℝ) :
    gradX1 Qhat S C Lambda alpha G X₁ X₂ =
      let B₁ := unfold1 G * (kronMat X₁ X₂)ᵀ
      (-2 * alpha) • (unfold1 (mode2Prod S Qhat) * B₁ᵀ) +
        (-2 * (1 - alpha)) • (unfold1 (mode2Prod Lambda C) * B₁ᵀ) +
        (2 : ℝ) • (X₁ * (B₁ * B₁ᵀ)) := by
  unfold gradX1; rfl

/-- Mode-2 factor gradient direction `∇_{X₂} f(G, X₁, X₂)` in matricized form (Equation 12). -/
def gradX2 {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ)
    (G : Tensor3 r₁ r₂ r₁)
    (X₁ : Matrix (Fin m) (Fin r₁) ℝ)
    (X₂ : Matrix (Fin n) (Fin r₂) ℝ) : Matrix (Fin n) (Fin r₂) ℝ :=
  let B₂ := unfold2 G * (kronMat X₁ X₁)ᵀ
  (-2 * alpha) • (unfold2 (mode2Prod S Qhat) * B₂ᵀ) +
    (-2 * (1 - alpha)) • (unfold2 (mode2Prod Lambda C) * B₂ᵀ) +
    (2 : ℝ) • (X₂ * (B₂ * B₂ᵀ))

theorem gradX2_def {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ)
    (G : Tensor3 r₁ r₂ r₁)
    (X₁ : Matrix (Fin m) (Fin r₁) ℝ)
    (X₂ : Matrix (Fin n) (Fin r₂) ℝ) :
    gradX2 Qhat S C Lambda alpha G X₁ X₂ =
      let B₂ := unfold2 G * (kronMat X₁ X₁)ᵀ
      (-2 * alpha) • (unfold2 (mode2Prod S Qhat) * B₂ᵀ) +
        (-2 * (1 - alpha)) • (unfold2 (mode2Prod Lambda C) * B₂ᵀ) +
        (2 : ℝ) • (X₂ * (B₂ * B₂ᵀ)) := by
  unfold gradX2; rfl

/-- A symmetric-mode Tucker factor triple `F = (X₁, X₂, G)` (Section 4.1). -/
structure FactorTriple (m n r₁ r₂ : ℕ) : Type where
  /-- Mode-1 and mode-3 factor matrix `X₁ ∈ ℝ^{m × r₁}`. -/
  X₁ : Matrix (Fin m) (Fin r₁) ℝ
  /-- Mode-2 factor matrix `X₂ ∈ ℝ^{n × r₂}`. -/
  X₂ : Matrix (Fin n) (Fin r₂) ℝ
  /-- Core tensor `G ∈ ℝ^{r₁ × r₂ × r₁}`. -/
  G : Tensor3 r₁ r₂ r₁

/-- Reconstructed tensor `(X₁, X₂, X₁) · G` associated with a factor triple `F`. -/
def FactorTriple.tensor {m n r₁ r₂ : ℕ} (F : FactorTriple m n r₁ r₂) : Tensor3 m n m :=
  symTuckerProd F.X₁ F.X₂ F.G

theorem FactorTriple.tensor_def {m n r₁ r₂ : ℕ} (F : FactorTriple m n r₁ r₂) :
    F.tensor = symTuckerProd F.X₁ F.X₂ F.G := by
  unfold FactorTriple.tensor; rfl

/-- One alternating gradient descent iteration of Algorithm 1 (`(G^t, X₁^t, X₂^t) ↦ (G^{t+1},
X₁^{t+1}, X₂^{t+1})`) using step size `η` on `G`, `X₁`, and `X₂` (Equations 10 and 13–14). -/
noncomputable def bmtaStep {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha eta : ℝ)
    (F : FactorTriple m n r₁ r₂) : FactorTriple m n r₁ r₂ :=
  let Gnext := F.G - eta • gradG Qhat S C Lambda alpha F.G F.X₁ F.X₂
  let X₁next := F.X₁ - eta • gradX1 Qhat S C Lambda alpha Gnext F.X₁ F.X₂
  let X₂next := F.X₂ - eta • gradX2 Qhat S C Lambda alpha Gnext X₁next F.X₂
  ⟨X₁next, X₂next, Gnext⟩

theorem bmtaStep_def {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha eta : ℝ)
    (F : FactorTriple m n r₁ r₂) :
    bmtaStep Qhat S C Lambda alpha eta F =
      let Gnext := F.G - eta • gradG Qhat S C Lambda alpha F.G F.X₁ F.X₂
      let X₁next := F.X₁ - eta • gradX1 Qhat S C Lambda alpha Gnext F.X₁ F.X₂
      let X₂next := F.X₂ - eta • gradX2 Qhat S C Lambda alpha Gnext X₁next F.X₂
      ⟨X₁next, X₂next, Gnext⟩ := by
  unfold bmtaStep; rfl

/-- `t`-th iterate `(X̂₁^t, X̂₂^t, Ĝ^t)` of the BMTA alternating gradient descent algorithm
starting from `F₀` (Algorithm 1). -/
noncomputable def bmtaIterate {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha eta : ℝ) (F₀ : FactorTriple m n r₁ r₂) : ℕ → FactorTriple m n r₁ r₂
  | 0 => F₀
  | t + 1 => bmtaStep Qhat S C Lambda alpha eta (bmtaIterate Qhat S C Lambda alpha eta F₀ t)

@[simp] theorem bmtaIterate_zero {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha eta : ℝ) (F₀ : FactorTriple m n r₁ r₂) :
    bmtaIterate Qhat S C Lambda alpha eta F₀ 0 = F₀ := by
  unfold bmtaIterate; rfl

@[simp] theorem bmtaIterate_succ {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha eta : ℝ) (F₀ : FactorTriple m n r₁ r₂) (t : ℕ) :
    bmtaIterate Qhat S C Lambda alpha eta F₀ (t + 1) =
      bmtaStep Qhat S C Lambda alpha eta (bmtaIterate Qhat S C Lambda alpha eta F₀ t) := by
  rw [bmtaIterate]

/-- Action of `(Q, R) ∈ GL(r₁) × GL(r₂)` on a symmetric-mode Tucker factor triple:
`(X₁, X₂, G) ↦ (X₁ Q, X₂ R, (Q⁻¹, R⁻¹, Q⁻¹) · G)` (Section 4.1). -/
noncomputable def groupActFactor {m n r₁ r₂ : ℕ}
    (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ)
    (F : FactorTriple m n r₁ r₂) : FactorTriple m n r₁ r₂ where
  X₁ := F.X₁ * (Q : Matrix (Fin r₁) (Fin r₁) ℝ)
  X₂ := F.X₂ * (R : Matrix (Fin r₂) (Fin r₂) ℝ)
  G := tuckerProd3 F.G
    ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ)
    ((R⁻¹ : Matrix.GeneralLinearGroup (Fin r₂) ℝ) : Matrix (Fin r₂) (Fin r₂) ℝ)
    ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ)

theorem groupActFactor_def {m n r₁ r₂ : ℕ}
    (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ)
    (F : FactorTriple m n r₁ r₂) :
    groupActFactor Q R F =
      ⟨F.X₁ * (Q : Matrix (Fin r₁) (Fin r₁) ℝ),
       F.X₂ * (R : Matrix (Fin r₂) (Fin r₂) ℝ),
       tuckerProd3 F.G
         ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ)
         ((R⁻¹ : Matrix.GeneralLinearGroup (Fin r₂) ℝ) : Matrix (Fin r₂) (Fin r₂) ℝ)
         ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ)⟩ := by
  unfold groupActFactor; rfl

/-- Alignment objective `‖X̂₁ Q - X₁‖_F² + ‖X̂₂ R - X₂‖_F² + ‖(Q⁻¹, R⁻¹, Q⁻¹) · Ĝ - G‖_F²`
for fixed `(Q, R) ∈ GL(r₁) × GL(r₂)` (Equation 17). -/
noncomputable def alignCostSq {m n r₁ r₂ : ℕ}
    (Fhat F : FactorTriple m n r₁ r₂)
    (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ) : ℝ :=
  let Fact := groupActFactor Q R Fhat
  open scoped Matrix.Norms.Frobenius in
  ‖Fact.X₁ - F.X₁‖ ^ 2 + ‖Fact.X₂ - F.X₂‖ ^ 2 + tensorFrobNorm (Fact.G - F.G) ^ 2

theorem alignCostSq_def {m n r₁ r₂ : ℕ}
    (Fhat F : FactorTriple m n r₁ r₂)
    (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ) :
    alignCostSq Fhat F Q R =
      let Fact := groupActFactor Q R Fhat
      open scoped Matrix.Norms.Frobenius in
      ‖Fact.X₁ - F.X₁‖ ^ 2 + ‖Fact.X₂ - F.X₂‖ ^ 2 + tensorFrobNorm (Fact.G - F.G) ^ 2 := by
  unfold alignCostSq; rfl

/-- Squared `GL(r₁) × GL(r₂)`-invariant distance `dist²(F̂, F)` between factor triples
(Equation 17). -/
noncomputable def factorDistSq {m n r₁ r₂ : ℕ} (Fhat F : FactorTriple m n r₁ r₂) : ℝ :=
  sInf { v : ℝ | ∃ (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ), v = alignCostSq Fhat F Q R }

theorem factorDistSq_def {m n r₁ r₂ : ℕ} (Fhat F : FactorTriple m n r₁ r₂) :
    factorDistSq Fhat F =
      sInf { v : ℝ | ∃ (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
        (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ), v = alignCostSq Fhat F Q R } := by
  unfold factorDistSq; rfl

/-- `GL(r₁) × GL(r₂)`-invariant factor distance `dist(F̂, F) = √(dist²(F̂, F))` (Equation 17). -/
noncomputable def factorDist {m n r₁ r₂ : ℕ} (Fhat F : FactorTriple m n r₁ r₂) : ℝ :=
  Real.sqrt (factorDistSq Fhat F)

theorem factorDist_def {m n r₁ r₂ : ℕ} (Fhat F : FactorTriple m n r₁ r₂) :
    factorDist Fhat F = Real.sqrt (factorDistSq Fhat F) := by
  unfold factorDist; rfl

/-- Predicate stating that `Fhat` and `F` are aligned, i.e., `(I_{r₁}, I_{r₂})` attains the
infimum in `factorDistSq Fhat F` (Section 4.1). -/
def IsAligned {m n r₁ r₂ : ℕ} (Fhat F : FactorTriple m n r₁ r₂) : Prop :=
  factorDistSq Fhat F = alignCostSq Fhat F 1 1

theorem isAligned_def {m n r₁ r₂ : ℕ} (Fhat F : FactorTriple m n r₁ r₂) :
    IsAligned Fhat F ↔ factorDistSq Fhat F = alignCostSq Fhat F 1 1 := by
  unfold IsAligned; rfl

/-- Ground-truth symmetric Tucker model predicate: `X₁` and `X₂` have orthonormal columns,
`G` is symmetric in modes 1 and 3, and `G_(k) G_(k)ᵀ = Σ_k²` is diagonal with positive strictly
ordered singular values of `H = (X₁, X₂, X₁) · G` for `k = 1, 2` (Section 3.1). -/
def IsGroundTruthTucker {m n r₁ r₂ : ℕ} (F : FactorTriple m n r₁ r₂) : Prop :=
  F.X₁.IsOrthonormalCols ∧
  F.X₂.IsOrthonormalCols ∧
  (∀ j₁ j₂ j₃, F.G j₁ j₂ j₃ = F.G j₃ j₂ j₁) ∧
  (unfold1 F.tensor).rank = r₁ ∧
  (unfold2 F.tensor).rank = r₂ ∧
  unfold1 F.G * (unfold1 F.G)ᵀ =
    Matrix.diagonal (fun i : Fin r₁ ↦ (unfold1 F.tensor).singularValue i.1 ^ 2) ∧
  unfold2 F.G * (unfold2 F.G)ᵀ =
    Matrix.diagonal (fun i : Fin r₂ ↦ (unfold2 F.tensor).singularValue i.1 ^ 2)

theorem isGroundTruthTucker_def {m n r₁ r₂ : ℕ} (F : FactorTriple m n r₁ r₂) :
    IsGroundTruthTucker F ↔
      F.X₁.IsOrthonormalCols ∧
      F.X₂.IsOrthonormalCols ∧
      (∀ j₁ j₂ j₃, F.G j₁ j₂ j₃ = F.G j₃ j₂ j₁) ∧
      (unfold1 F.tensor).rank = r₁ ∧
      (unfold2 F.tensor).rank = r₂ ∧
      unfold1 F.G * (unfold1 F.G)ᵀ =
        Matrix.diagonal (fun i : Fin r₁ ↦ (unfold1 F.tensor).singularValue i.1 ^ 2) ∧
      unfold2 F.G * (unfold2 F.G)ᵀ =
        Matrix.diagonal (fun i : Fin r₂ ↦ (unfold2 F.tensor).singularValue i.1 ^ 2) := by
  unfold IsGroundTruthTucker; rfl

/-- Right mode-1 Kronecker core product `X̌₁ = (X̂₂ ⊗ X̂₁) Ĝ_(1)ᵀ`
(`Sections/10-Appendix3.tex:64`). -/
def xcheck1 {m n r₁ r₂ : ℕ} (Fhat : FactorTriple m n r₁ r₂) :
    Matrix (Fin (n * m)) (Fin r₁) ℝ :=
  kronMat Fhat.X₁ Fhat.X₂ * (unfold1 Fhat.G)ᵀ

theorem xcheck1_def {m n r₁ r₂ : ℕ} (Fhat : FactorTriple m n r₁ r₂) :
    xcheck1 Fhat = kronMat Fhat.X₁ Fhat.X₂ * (unfold1 Fhat.G)ᵀ := by
  unfold xcheck1; rfl

/-- Ground-truth right mode-1 Kronecker core product `X̄₁ = (X₂ ⊗ X₁) G_(1)ᵀ`. -/
def xbar1 {m n r₁ r₂ : ℕ} (F : FactorTriple m n r₁ r₂) :
    Matrix (Fin (n * m)) (Fin r₁) ℝ :=
  kronMat F.X₁ F.X₂ * (unfold1 F.G)ᵀ

theorem xbar1_def {m n r₁ r₂ : ℕ} (F : FactorTriple m n r₁ r₂) :
    xbar1 F = kronMat F.X₁ F.X₂ * (unfold1 F.G)ᵀ := by
  unfold xbar1; rfl

/-- Right mode-2 Kronecker core product `X̌₂ = (X̂₁ ⊗ X̂₁) Ĝ_(2)ᵀ`. -/
def xcheck2 {m n r₁ r₂ : ℕ} (Fhat : FactorTriple m n r₁ r₂) :
    Matrix (Fin (m * m)) (Fin r₂) ℝ :=
  kronMat Fhat.X₁ Fhat.X₁ * (unfold2 Fhat.G)ᵀ

theorem xcheck2_def {m n r₁ r₂ : ℕ} (Fhat : FactorTriple m n r₁ r₂) :
    xcheck2 Fhat = kronMat Fhat.X₁ Fhat.X₁ * (unfold2 Fhat.G)ᵀ := by
  unfold xcheck2; rfl

/-- Ground-truth right mode-2 Kronecker core product `X̄₂ = (X₁ ⊗ X₁) G_(2)ᵀ`. -/
def xbar2 {m n r₁ r₂ : ℕ} (F : FactorTriple m n r₁ r₂) :
    Matrix (Fin (m * m)) (Fin r₂) ℝ :=
  kronMat F.X₁ F.X₁ * (unfold2 F.G)ᵀ

theorem xbar2_def {m n r₁ r₂ : ℕ} (F : FactorTriple m n r₁ r₂) :
    xbar2 F = kronMat F.X₁ F.X₁ * (unfold2 F.G)ᵀ := by
  unfold xbar2; rfl

/-- Mode-1 singular-value diagonal matrix `Σ₁ = diag(σ₁(H_(1)), ..., σ_{r₁}(H_(1)))`. -/
noncomputable def sigmaMat1 {m n r₁ r₂ : ℕ} (F : FactorTriple m n r₁ r₂) :
    Matrix (Fin r₁) (Fin r₁) ℝ :=
  Matrix.diagonal (fun i : Fin r₁ ↦ (unfold1 F.tensor).singularValue i.1)

theorem sigmaMat1_def {m n r₁ r₂ : ℕ} (F : FactorTriple m n r₁ r₂) :
    sigmaMat1 F = Matrix.diagonal (fun i : Fin r₁ ↦ (unfold1 F.tensor).singularValue i.1) := by
  unfold sigmaMat1; rfl

/-- Mode-2 singular-value diagonal matrix `Σ₂ = diag(σ₁(H_(2)), ..., σ_{r₂}(H_(2)))`. -/
noncomputable def sigmaMat2 {m n r₁ r₂ : ℕ} (F : FactorTriple m n r₁ r₂) :
    Matrix (Fin r₂) (Fin r₂) ℝ :=
  Matrix.diagonal (fun i : Fin r₂ ↦ (unfold2 F.tensor).singularValue i.1)

theorem sigmaMat2_def {m n r₁ r₂ : ℕ} (F : FactorTriple m n r₁ r₂) :
    sigmaMat2 F = Matrix.diagonal (fun i : Fin r₂ ↦ (unfold2 F.tensor).singularValue i.1) := by
  unfold sigmaMat2; rfl

/-- Four-factor tuple `(X₁, X₂, X₃, G)` for 3-mode Tucker factorization (`Lemma 7`). -/
structure TuckerFactor4 (I₁ I₂ I₃ r₁ r₂ r₃ : ℕ) : Type where
  /-- Mode-1 factor matrix `X₁ ∈ ℝ^{I₁ × r₁}`. -/
  X₁ : Matrix (Fin I₁) (Fin r₁) ℝ
  /-- Mode-2 factor matrix `X₂ ∈ ℝ^{I₂ × r₂}`. -/
  X₂ : Matrix (Fin I₂) (Fin r₂) ℝ
  /-- Mode-3 factor matrix `X₃ ∈ ℝ^{I₃ × r₃}`. -/
  X₃ : Matrix (Fin I₃) (Fin r₃) ℝ
  /-- Core tensor `G ∈ ℝ^{r₁ × r₂ × r₃}`. -/
  G : Tensor3 r₁ r₂ r₃

/-- Reconstructed 3-mode tensor `(X₁, X₂, X₃) · G`. -/
def TuckerFactor4.tensor {I₁ I₂ I₃ r₁ r₂ r₃ : ℕ} (F : TuckerFactor4 I₁ I₂ I₃ r₁ r₂ r₃) :
    Tensor3 I₁ I₂ I₃ :=
  tuckerProd3 F.G F.X₁ F.X₂ F.X₃

theorem TuckerFactor4.tensor_def {I₁ I₂ I₃ r₁ r₂ r₃ : ℕ} (F : TuckerFactor4 I₁ I₂ I₃ r₁ r₂ r₃) :
    F.tensor = tuckerProd3 F.G F.X₁ F.X₂ F.X₃ := by
  unfold TuckerFactor4.tensor; rfl

/-- Minimum nonzero singular value across all three mode unfoldings of `H : Tensor3 I₁ I₂ I₃`. -/
noncomputable def tensor3SigmaMin {I₁ I₂ I₃ : ℕ} (H : Tensor3 I₁ I₂ I₃) : ℝ :=
  min (sigmaMinPos (unfold1 H)) (min (sigmaMinPos (unfold2 H)) (sigmaMinPos (unfold3 H)))

theorem tensor3SigmaMin_def {I₁ I₂ I₃ : ℕ} (H : Tensor3 I₁ I₂ I₃) :
    tensor3SigmaMin H =
      min (sigmaMinPos (unfold1 H)) (min (sigmaMinPos (unfold2 H)) (sigmaMinPos (unfold3 H))) := by
  unfold tensor3SigmaMin; rfl

/-- Mode-1 diagonal singular-value matrix for `TuckerFactor4`. -/
noncomputable def modeSigmaMat1 {I₁ I₂ I₃ r₁ r₂ r₃ : ℕ} (F : TuckerFactor4 I₁ I₂ I₃ r₁ r₂ r₃) :
    Matrix (Fin r₁) (Fin r₁) ℝ :=
  Matrix.diagonal (fun i : Fin r₁ ↦ (unfold1 F.tensor).singularValue i.1)

theorem modeSigmaMat1_def {I₁ I₂ I₃ r₁ r₂ r₃ : ℕ} (F : TuckerFactor4 I₁ I₂ I₃ r₁ r₂ r₃) :
    modeSigmaMat1 F = Matrix.diagonal (fun i : Fin r₁ ↦ (unfold1 F.tensor).singularValue i.1) := by
  unfold modeSigmaMat1; rfl

/-- Mode-2 diagonal singular-value matrix for `TuckerFactor4`. -/
noncomputable def modeSigmaMat2 {I₁ I₂ I₃ r₁ r₂ r₃ : ℕ} (F : TuckerFactor4 I₁ I₂ I₃ r₁ r₂ r₃) :
    Matrix (Fin r₂) (Fin r₂) ℝ :=
  Matrix.diagonal (fun i : Fin r₂ ↦ (unfold2 F.tensor).singularValue i.1)

theorem modeSigmaMat2_def {I₁ I₂ I₃ r₁ r₂ r₃ : ℕ} (F : TuckerFactor4 I₁ I₂ I₃ r₁ r₂ r₃) :
    modeSigmaMat2 F = Matrix.diagonal (fun i : Fin r₂ ↦ (unfold2 F.tensor).singularValue i.1) := by
  unfold modeSigmaMat2; rfl

/-- Mode-3 diagonal singular-value matrix for `TuckerFactor4`. -/
noncomputable def modeSigmaMat3 {I₁ I₂ I₃ r₁ r₂ r₃ : ℕ} (F : TuckerFactor4 I₁ I₂ I₃ r₁ r₂ r₃) :
    Matrix (Fin r₃) (Fin r₃) ℝ :=
  Matrix.diagonal (fun i : Fin r₃ ↦ (unfold3 F.tensor).singularValue i.1)

theorem modeSigmaMat3_def {I₁ I₂ I₃ r₁ r₂ r₃ : ℕ} (F : TuckerFactor4 I₁ I₂ I₃ r₁ r₂ r₃) :
    modeSigmaMat3 F = Matrix.diagonal (fun i : Fin r₃ ↦ (unfold3 F.tensor).singularValue i.1) := by
  unfold modeSigmaMat3; rfl

/-- Scaled alignment cost `∑_{k=1}^3 ‖(X̂_k Q_k - X_k) Σ_k‖_F² + ‖(Q₁⁻¹, Q₂⁻¹, Q₃⁻¹) · Ĝ - G‖_F²`
(`Sections/10-Appendix3.tex:241-265`). -/
noncomputable def scaledAlignCostSq {I₁ I₂ I₃ r₁ r₂ r₃ : ℕ}
    (Fhat F : TuckerFactor4 I₁ I₂ I₃ r₁ r₂ r₃)
    (Q₁ : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (Q₂ : Matrix.GeneralLinearGroup (Fin r₂) ℝ)
    (Q₃ : Matrix.GeneralLinearGroup (Fin r₃) ℝ) : ℝ :=
  open scoped Matrix.Norms.Frobenius in
  ‖(Fhat.X₁ * (Q₁ : Matrix (Fin r₁) (Fin r₁) ℝ) - F.X₁) * modeSigmaMat1 F‖ ^ 2 +
  ‖(Fhat.X₂ * (Q₂ : Matrix (Fin r₂) (Fin r₂) ℝ) - F.X₂) * modeSigmaMat2 F‖ ^ 2 +
  ‖(Fhat.X₃ * (Q₃ : Matrix (Fin r₃) (Fin r₃) ℝ) - F.X₃) * modeSigmaMat3 F‖ ^ 2 +
  tensorFrobNorm (tuckerProd3 Fhat.G
    ((Q₁⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ)
    ((Q₂⁻¹ : Matrix.GeneralLinearGroup (Fin r₂) ℝ) : Matrix (Fin r₂) (Fin r₂) ℝ)
    ((Q₃⁻¹ : Matrix.GeneralLinearGroup (Fin r₃) ℝ) : Matrix (Fin r₃) (Fin r₃) ℝ) - F.G) ^ 2

theorem scaledAlignCostSq_def {I₁ I₂ I₃ r₁ r₂ r₃ : ℕ}
    (Fhat F : TuckerFactor4 I₁ I₂ I₃ r₁ r₂ r₃)
    (Q₁ : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (Q₂ : Matrix.GeneralLinearGroup (Fin r₂) ℝ)
    (Q₃ : Matrix.GeneralLinearGroup (Fin r₃) ℝ) :
    scaledAlignCostSq Fhat F Q₁ Q₂ Q₃ =
      open scoped Matrix.Norms.Frobenius in
      (‖(Fhat.X₁ * (Q₁ : Matrix (Fin r₁) (Fin r₁) ℝ) - F.X₁) * modeSigmaMat1 F‖ ^ 2 +
      ‖(Fhat.X₂ * (Q₂ : Matrix (Fin r₂) (Fin r₂) ℝ) - F.X₂) * modeSigmaMat2 F‖ ^ 2 +
      ‖(Fhat.X₃ * (Q₃ : Matrix (Fin r₃) (Fin r₃) ℝ) - F.X₃) * modeSigmaMat3 F‖ ^ 2 +
      tensorFrobNorm (tuckerProd3 Fhat.G
        ((Q₁⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ)
        ((Q₂⁻¹ : Matrix.GeneralLinearGroup (Fin r₂) ℝ) : Matrix (Fin r₂) (Fin r₂) ℝ)
        ((Q₃⁻¹ : Matrix.GeneralLinearGroup (Fin r₃) ℝ) :
          Matrix (Fin r₃) (Fin r₃) ℝ) - F.G) ^ 2) := by
  unfold scaledAlignCostSq; rfl

/-- Squared 3-mode scaled `GL(r₁) × GL(r₂) × GL(r₃)` alignment distance `dist_s²(F̂, F)`
(`Sections/10-Appendix3.tex:241-265`). -/
noncomputable def scaledFactorDistSq {I₁ I₂ I₃ r₁ r₂ r₃ : ℕ}
    (Fhat F : TuckerFactor4 I₁ I₂ I₃ r₁ r₂ r₃) : ℝ :=
  sInf { v : ℝ | ∃ (Q₁ : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (Q₂ : Matrix.GeneralLinearGroup (Fin r₂) ℝ)
    (Q₃ : Matrix.GeneralLinearGroup (Fin r₃) ℝ), v = scaledAlignCostSq Fhat F Q₁ Q₂ Q₃ }

theorem scaledFactorDistSq_def {I₁ I₂ I₃ r₁ r₂ r₃ : ℕ}
    (Fhat F : TuckerFactor4 I₁ I₂ I₃ r₁ r₂ r₃) :
    scaledFactorDistSq Fhat F =
      sInf { v : ℝ | ∃ (Q₁ : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
        (Q₂ : Matrix.GeneralLinearGroup (Fin r₂) ℝ)
        (Q₃ : Matrix.GeneralLinearGroup (Fin r₃) ℝ), v = scaledAlignCostSq Fhat F Q₁ Q₂ Q₃ } := by
  unfold scaledFactorDistSq; rfl

/-- 3-mode scaled alignment distance `dist_s(F̂, F) = √(dist_s²(F̂, F))`. -/
noncomputable def scaledFactorDist {I₁ I₂ I₃ r₁ r₂ r₃ : ℕ}
    (Fhat F : TuckerFactor4 I₁ I₂ I₃ r₁ r₂ r₃) : ℝ :=
  Real.sqrt (scaledFactorDistSq Fhat F)

theorem scaledFactorDist_def {I₁ I₂ I₃ r₁ r₂ r₃ : ℕ}
    (Fhat F : TuckerFactor4 I₁ I₂ I₃ r₁ r₂ r₃) :
    scaledFactorDist Fhat F = Real.sqrt (scaledFactorDistSq Fhat F) := by
  unfold scaledFactorDist; rfl

end SamplingAndBMTA

end Papers.arxiv_2608_05463

end
