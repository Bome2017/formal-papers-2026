module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boao Kong, Hengrui Zhang, Kun Yuan, "On the
   Convergence of Stochastic Gradient Descent with Perturbed Forward-Backward Passes",
   arXiv:2602.20646 (v1), https://arxiv.org/abs/2602.20646. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Euclidean Tensors, Frobenius Bridges, Operator Norms, and Random Linear Pull-Out

This module develops the finite-dimensional vector, matrix, continuous linear map, third-order
tensor calculus, and conditional expectation pull-out lemma used throughout the convergence
analysis of stochastic gradient descent with perturbed forward and backward passes under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2602_20646.Euc`, `Papers.arxiv_2602_20646.oneVec`: Euclidean space `ℝ^n` and
  the all-ones vector.
* `Papers.arxiv_2602_20646.JointInput`, `Papers.arxiv_2602_20646.mkJoint`: `ℓ₂` product carrier
  for joint operator inputs `(y, w) ∈ ℝ^m × ℝ^n`.
* `Papers.arxiv_2602_20646.clmToMatrix`, `Papers.arxiv_2602_20646.matrixToCLM`,
  `Papers.arxiv_2602_20646.clmToMatrixCLM`, `Papers.arxiv_2602_20646.frobenius_norm_sq`:
  equivalence between Euclidean continuous linear maps and real matrices with the Frobenius norm.
* `Papers.arxiv_2602_20646.Tensor3`, `Papers.arxiv_2602_20646.tensorMatrixProd`,
  `Papers.arxiv_2602_20646.tensorContractCLM`, `Papers.arxiv_2602_20646.tensorOpNorm`,
  `Papers.arxiv_2602_20646.tensorFrobeniusNorm`: third-order tensors `ℝ^{p × m × n}`,
  tensor-matrix contraction, induced operator norm, and Frobenius norm.
* `Papers.arxiv_2602_20646.tensorVecContract`: mode-3 tensor-vector contraction and its operator-
  and Frobenius-norm bounds.
* `Papers.arxiv_2602_20646.condExp_clm_apply`: conditional expectation pull-out for bounded
  measurable random continuous linear maps.

## Source correspondence

* Section 3.1 (`main.tex:398–404`): Euclidean vector norms, matrix Frobenius norms, operator norms,
  and conditional expectation pull-out.
* Section 3.2 (`main.tex:407–435`), Equations (2), (3), and (4): third-order tensor-matrix product
  `[H(A)]_j`, induced operator norm `‖H‖_op`, and tensor Frobenius norm `‖H‖`.
-/

public section

namespace Papers.arxiv_2602_20646

open MeasureTheory
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius

/-! ### Euclidean vectors and joint `ℓ₂` product inputs -/

/-- Finite-dimensional Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The all-ones vector `(1, …, 1) ∈ ℝ^n`. -/
noncomputable def oneVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

/-- Unapplied unfolding equation for `oneVec`. -/
theorem oneVec_def (n : ℕ) : oneVec n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by rfl

/-- Each coordinate of `oneVec n` is equal to `1`. -/
@[simp] theorem oneVec_apply (n : ℕ) (i : Fin n) : (oneVec n).ofLp i = 1 := by rfl

/-- The squared Euclidean norm of `oneVec n` equals `n`. -/
@[simp] theorem norm_oneVec_sq (n : ℕ) : ‖oneVec n‖ ^ 2 = (n : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]; simp

/-- In dimension `n = 1`, `oneVec n` has unit Euclidean norm. -/
theorem norm_oneVec_eq_one {n : ℕ} (hn : n = 1) : ‖oneVec n‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simp [hn])

/-- Joint `ℓ₂` product space `ℝ^m × ℝ^n` for operator inputs `(y, w)`. -/
abbrev JointInput (m n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))

/-- Construct an element of `JointInput m n` from `(y, w) ∈ ℝ^m × ℝ^n`. -/
def mkJoint {m n : ℕ} (y : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n)) :
    JointInput m n := WithLp.toLp 2 (y, w)

/-- Unapplied unfolding equation for `mkJoint`. -/
theorem mkJoint_def {m n : ℕ} (y : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n)) :
    mkJoint y w = WithLp.toLp 2 (y, w) := by rfl

/-- First projection of `mkJoint y w`. -/
@[simp] theorem mkJoint_fst {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) : (mkJoint y w).fst = y := by rfl

/-- Second projection of `mkJoint y w`. -/
@[simp] theorem mkJoint_snd {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) : (mkJoint y w).snd = w := by rfl

/-- Reconstructing `z : JointInput m n` from its components recovers `z`. -/
@[simp] theorem mkJoint_eta {m n : ℕ} (z : JointInput m n) : mkJoint z.fst z.snd = z := by rfl

/-- Addition of joint inputs distributes componentwise. -/
@[simp] theorem mkJoint_add {m n : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin m))
    (w₁ w₂ : EuclideanSpace ℝ (Fin n)) :
    mkJoint (y₁ + y₂) (w₁ + w₂) = mkJoint y₁ w₁ + mkJoint y₂ w₂ := by rfl

/-- Subtraction of joint inputs distributes componentwise. -/
@[simp] theorem mkJoint_sub {m n : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin m))
    (w₁ w₂ : EuclideanSpace ℝ (Fin n)) :
    mkJoint (y₁ - y₂) (w₁ - w₂) = mkJoint y₁ w₁ - mkJoint y₂ w₂ := by rfl

/-- Scalar multiplication of joint inputs distributes componentwise. -/
@[simp] theorem mkJoint_smul {m n : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) :
    mkJoint (c • y) (c • w) = c • mkJoint y w := by rfl

/-- Squared Euclidean norm of a joint input `(y, w)`. -/
@[simp] theorem norm_mkJoint_sq {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) : ‖mkJoint y w‖ ^ 2 = ‖y‖ ^ 2 + ‖w‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 (mkJoint y w)

/-- Squared Euclidean distance between two joint inputs. -/
@[simp] theorem norm_mkJoint_sub_mkJoint_sq {m n : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin m))
    (w₁ w₂ : EuclideanSpace ℝ (Fin n)) :
    ‖mkJoint y₁ w₁ - mkJoint y₂ w₂‖ ^ 2 = ‖y₁ - y₂‖ ^ 2 + ‖w₁ - w₂‖ ^ 2 := by
  rw [← mkJoint_sub, norm_mkJoint_sq]

/-- The norm of the first component is bounded by the norm of the joint input. -/
theorem norm_left_le_norm_mkJoint {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) : ‖y‖ ≤ ‖mkJoint y w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_mkJoint_sq]; linarith [sq_nonneg ‖w‖]

/-- The norm of the second component is bounded by the norm of the joint input. -/
theorem norm_right_le_norm_mkJoint {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) : ‖w‖ ≤ ‖mkJoint y w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_mkJoint_sq]; linarith [sq_nonneg ‖y‖]

/-! ### Matrix and `ContinuousLinearMap` Euclidean-Frobenius bridges -/

section MatrixBridges
variable {m n : ℕ}

/-- Matrix representation of a continuous linear map `ℝ^n →L[ℝ] ℝ^m` in the standard basis. -/
noncomputable def clmToMatrix (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (L (EuclideanSpace.single j 1)).ofLp i

/-- Unapplied unfolding equation for `clmToMatrix`. -/
theorem clmToMatrix_def (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    clmToMatrix L = Matrix.of fun i j ↦ (L (EuclideanSpace.single j 1)).ofLp i := by rfl

/-- Entrywise formula for `clmToMatrix L`. -/
@[simp] theorem clmToMatrix_apply (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (i : Fin m) (j : Fin n) : clmToMatrix L i j = (L (EuclideanSpace.single j 1)).ofLp i := by rfl

/-- Continuous linear map `ℝ^n →L[ℝ] ℝ^m` induced by a matrix `M ∈ ℝ^{m × n}`. -/
noncomputable def matrixToCLM (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

/-- Unapplied unfolding equation for `matrixToCLM`. -/
theorem matrixToCLM_def (M : Matrix (Fin m) (Fin n) ℝ) :
    matrixToCLM M = (Matrix.toEuclideanLin M).toContinuousLinearMap := by rfl

/-- Action of `matrixToCLM M` on a Euclidean vector via matrix-vector multiplication. -/
@[simp] theorem matrixToCLM_apply (M : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    matrixToCLM M v = WithLp.toLp 2 (M.mulVec v.ofLp) := by
  ext i; simp [matrixToCLM, Matrix.toLpLin_apply]

/-- Coordinatewise action of `matrixToCLM M` on `v ∈ ℝ^n`. -/
theorem matrixToCLM_apply_ofLp (M : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n))
    (i : Fin m) : (matrixToCLM M v).ofLp i = ∑ j : Fin n, M i j * v.ofLp j := by
  simp [Matrix.mulVec, dotProduct]

/-- Converting a matrix to a continuous linear map and back recovers the matrix. -/
@[simp] theorem clmToMatrix_matrixToCLM (M : Matrix (Fin m) (Fin n) ℝ) :
    clmToMatrix (matrixToCLM M) = M := by ext i j; simp [clmToMatrix]

/-- Converting a continuous linear map to its matrix and back recovers the map. -/
@[simp] theorem matrixToCLM_clmToMatrix
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    matrixToCLM (clmToMatrix L) = L := by
  ext v i
  have hv : v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- `clmToMatrix` maps `0` to `0`. -/
@[simp] theorem clmToMatrix_zero :
    clmToMatrix (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) = 0 := by
  ext i j; simp

/-- `clmToMatrix` preserves addition. -/
@[simp] theorem clmToMatrix_add
    (L₁ L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    clmToMatrix (L₁ + L₂) = clmToMatrix L₁ + clmToMatrix L₂ := by ext i j; simp

/-- `clmToMatrix` preserves subtraction. -/
@[simp] theorem clmToMatrix_sub
    (L₁ L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    clmToMatrix (L₁ - L₂) = clmToMatrix L₁ - clmToMatrix L₂ := by ext i j; simp

/-- `clmToMatrix` preserves scalar multiplication. -/
@[simp] theorem clmToMatrix_smul (c : ℝ)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    clmToMatrix (c • L) = c • clmToMatrix L := by ext i j; simp

/-- `matrixToCLM` maps `0` to `0`. -/
@[simp] theorem matrixToCLM_zero :
    matrixToCLM (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by ext v i; simp

/-- `matrixToCLM` preserves addition. -/
@[simp] theorem matrixToCLM_add (M₁ M₂ : Matrix (Fin m) (Fin n) ℝ) :
    matrixToCLM (M₁ + M₂) = matrixToCLM M₁ + matrixToCLM M₂ := by ext v i; simp [Matrix.add_mulVec]

/-- `matrixToCLM` preserves subtraction. -/
@[simp] theorem matrixToCLM_sub (M₁ M₂ : Matrix (Fin m) (Fin n) ℝ) :
    matrixToCLM (M₁ - M₂) = matrixToCLM M₁ - matrixToCLM M₂ := by ext v i; simp [Matrix.sub_mulVec]

/-- `matrixToCLM` preserves scalar multiplication. -/
@[simp] theorem matrixToCLM_smul (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    matrixToCLM (c • M) = c • matrixToCLM M := by ext v i; simp [Matrix.smul_mulVec]

/-- Squared Frobenius norm of a real `m × n` matrix as the sum of squared entries. -/
theorem frobenius_norm_sq (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq M, Matrix.frobenius_real_inner_eq_sum_mul]; simp [sq]

/-- Frobenius norm upper bound `‖clmToMatrix L‖ ≤ √n * ‖L‖`. -/
theorem frobeniusNorm_clmToMatrix_le
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ‖clmToMatrix L‖ ≤ Real.sqrt (n : ℝ) * ‖L‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    frobenius_norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Finset.sum_comm]
  have hcol : ∀ j : Fin n, (∑ i : Fin m, (clmToMatrix L i j) ^ 2) ≤ ‖L‖ ^ 2 := fun j ↦ by
    have hnorm : (∑ i : Fin m, (clmToMatrix L i j) ^ 2) =
        ‖L (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr <| by
      simpa using L.le_opNorm (EuclideanSpace.single j (1 : ℝ))
  exact (Finset.sum_le_sum fun j _ ↦ hcol j).trans_eq (by simp)

/-- `clmToMatrix` as a continuous linear map into `Matrix (Fin m) (Fin n) ℝ` with Frobenius norm. -/
noncomputable def clmToMatrixCLM (m n : ℕ) :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (σ := RingHom.id ℝ)
    (E := EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (F := Matrix (Fin m) (Fin n) ℝ)
    { toFun := clmToMatrix, map_add' := clmToMatrix_add, map_smul' := fun _ _ ↦ by simp }
    (Real.sqrt (n : ℝ)) frobeniusNorm_clmToMatrix_le

/-- Applying `clmToMatrixCLM m n` agrees with `clmToMatrix`. -/
@[simp] theorem clmToMatrixCLM_apply
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    clmToMatrixCLM m n L = clmToMatrix L := by rfl

/-- The matrix of the Hilbert-space adjoint equals the transpose of `clmToMatrix L`. -/
@[simp] theorem clmToMatrix_adjoint
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    clmToMatrix (ContinuousLinearMap.adjoint L) = (clmToMatrix L)ᵀ := by
  ext j i
  have h1 : (ContinuousLinearMap.adjoint L (EuclideanSpace.single i 1)).ofLp j =
      ⟪EuclideanSpace.single j (1 : ℝ),
        ContinuousLinearMap.adjoint L (EuclideanSpace.single i 1)⟫_ℝ := by
    rw [PiLp.inner_apply]; simp
  have h2 : (L (EuclideanSpace.single j 1)).ofLp i =
      ⟪L (EuclideanSpace.single j 1), EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
    rw [PiLp.inner_apply]; simp
  simp only [clmToMatrix_apply, Matrix.transpose_apply, h1, h2]
  rw [ContinuousLinearMap.adjoint_inner_right]

/-- `matrixToCLM` intertwines matrix transposition with the Hilbert-space adjoint. -/
@[simp] theorem matrixToCLM_transpose (M : Matrix (Fin m) (Fin n) ℝ) :
    matrixToCLM Mᵀ = ContinuousLinearMap.adjoint (matrixToCLM M) := by
  have h := clmToMatrix_adjoint (matrixToCLM M)
  rw [clmToMatrix_matrixToCLM] at h; rw [← h, matrixToCLM_clmToMatrix]

/-- The induced Euclidean operator norm is bounded above by the Frobenius norm of its matrix. -/
theorem opNorm_le_frobeniusNorm (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ‖L‖ ≤ ‖clmToMatrix L‖ := by
  refine L.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
  have hLv : L v = matrixToCLM (clmToMatrix L) v := by simp
  rw [hLv, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, frobenius_norm_sq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, matrixToCLM_apply_ofLp]
  simpa [Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ clmToMatrix L i j) (fun j ↦ v.ofLp j)

/-- The operator norm of `matrixToCLM M` is at most the Frobenius norm of `M`. -/
theorem opNorm_matrixToCLM_le_frobeniusNorm (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖matrixToCLM M‖ ≤ ‖M‖ := by simpa using opNorm_le_frobeniusNorm (matrixToCLM M)

/-- When `m = 1`, `‖L.adjoint (oneVec m)‖ = ‖clmToMatrix L‖`. -/
theorem norm_adjoint_apply_oneVec_eq_frobeniusNorm (hm : m = 1)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ‖(ContinuousLinearMap.adjoint L) (oneVec m)‖ = ‖clmToMatrix L‖ := by
  subst hm
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, frobenius_norm_sq,
    Fin.sum_univ_one]
  have hadj : ContinuousLinearMap.adjoint L = matrixToCLM (clmToMatrix L)ᵀ := by
    rw [← clmToMatrix_adjoint, matrixToCLM_clmToMatrix]
  rw [hadj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, matrixToCLM_apply_ofLp, Fin.sum_univ_one]; simp

/-- When `m = 1`, `‖L.adjoint (oneVec m)‖ = ‖L‖`. -/
theorem norm_adjoint_apply_oneVec_eq_opNorm (hm : m = 1)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ‖(ContinuousLinearMap.adjoint L) (oneVec m)‖ = ‖L‖ := by
  apply le_antisymm
  · calc ‖(ContinuousLinearMap.adjoint L) (oneVec m)‖
      ≤ ‖ContinuousLinearMap.adjoint L‖ * ‖oneVec m‖ := (ContinuousLinearMap.adjoint L).le_opNorm _
      _ = ‖L‖ := by rw [ContinuousLinearMap.adjoint.norm_map, norm_oneVec_eq_one hm, mul_one]
  · rw [norm_adjoint_apply_oneVec_eq_frobeniusNorm hm]; exact opNorm_le_frobeniusNorm L

/-- When `m = 1`, the Frobenius norm of `clmToMatrix L` coincides with the operator norm `‖L‖`. -/
theorem frobeniusNorm_clmToMatrix_eq_opNorm (hm : m = 1)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) : ‖clmToMatrix L‖ = ‖L‖ := by
  rw [← norm_adjoint_apply_oneVec_eq_frobeniusNorm hm, norm_adjoint_apply_oneVec_eq_opNorm hm]

end MatrixBridges

/-! ### Third-order tensors, Frobenius norm, and induced operator norm -/

/-- Third-order real tensor of shape `p × m × n`. -/
abbrev Tensor3 (p m n : ℕ) : Type := Fin p → Fin m → Fin n → ℝ

section TensorOps
variable {p m n : ℕ}

/-- Contraction of `H ∈ ℝ^{p × m × n}` with `A ∈ ℝ^{m × n}` over its last two indices. -/
noncomputable def tensorMatrixProd (H : Tensor3 p m n) (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j ↦ ∑ α : Fin m, ∑ β : Fin n, H j α β * A α β

/-- Unapplied unfolding equation for `tensorMatrixProd`. -/
theorem tensorMatrixProd_def (H : Tensor3 p m n) (A : Matrix (Fin m) (Fin n) ℝ) :
    tensorMatrixProd H A = WithLp.toLp 2 fun j ↦ ∑ α : Fin m, ∑ β : Fin n, H j α β * A α β := by
  rfl

/-- Coordinatewise formula for `tensorMatrixProd H A`. -/
@[simp] theorem tensorMatrixProd_apply (H : Tensor3 p m n) (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin p) : (tensorMatrixProd H A).ofLp j = ∑ α : Fin m, ∑ β : Fin n, H j α β * A α β := by
  rfl

/-- `tensorMatrixProd H` maps `0` to `0`. -/
@[simp] theorem tensorMatrixProd_zero_right (H : Tensor3 p m n) :
    tensorMatrixProd H 0 = 0 := by ext j; simp

/-- `tensorMatrixProd H` is additive in the matrix argument. -/
@[simp] theorem tensorMatrixProd_add_right (H : Tensor3 p m n) (A₁ A₂ : Matrix (Fin m) (Fin n) ℝ) :
    tensorMatrixProd H (A₁ + A₂) = tensorMatrixProd H A₁ + tensorMatrixProd H A₂ := by
  ext j; simp [mul_add, Finset.sum_add_distrib]

/-- `tensorMatrixProd H` preserves subtraction in the matrix argument. -/
@[simp] theorem tensorMatrixProd_sub_right (H : Tensor3 p m n) (A₁ A₂ : Matrix (Fin m) (Fin n) ℝ) :
    tensorMatrixProd H (A₁ - A₂) = tensorMatrixProd H A₁ - tensorMatrixProd H A₂ := by
  ext j; simp [mul_sub, Finset.sum_sub_distrib]

/-- `tensorMatrixProd H` preserves scalar multiplication in the matrix argument. -/
@[simp] theorem tensorMatrixProd_smul_right (H : Tensor3 p m n) (c : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : tensorMatrixProd H (c • A) = c • tensorMatrixProd H A := by
  ext j; simp [mul_left_comm, Finset.mul_sum]

/-- Frobenius norm `‖H‖ = (∑_{j,α,β} H_{jαβ}^2)^{1/2}` of a third-order tensor. -/
noncomputable def tensorFrobeniusNorm (H : Tensor3 p m n) : ℝ :=
  Real.sqrt (∑ j : Fin p, ∑ α : Fin m, ∑ β : Fin n, (H j α β) ^ 2)

/-- Unapplied unfolding equation for `tensorFrobeniusNorm`. -/
theorem tensorFrobeniusNorm_def (H : Tensor3 p m n) :
    tensorFrobeniusNorm H = Real.sqrt (∑ j : Fin p, ∑ α : Fin m, ∑ β : Fin n, (H j α β) ^ 2) := by
  rfl

/-- The tensor Frobenius norm is nonnegative. -/
theorem tensorFrobeniusNorm_nonneg (H : Tensor3 p m n) : 0 ≤ tensorFrobeniusNorm H := by
  exact Real.sqrt_nonneg _

/-- Squared Frobenius norm of a third-order tensor. -/
@[simp] theorem tensorFrobeniusNorm_sq (H : Tensor3 p m n) :
    tensorFrobeniusNorm H ^ 2 = ∑ j : Fin p, ∑ α : Fin m, ∑ β : Fin n, (H j α β) ^ 2 :=
  Real.sq_sqrt <| Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Cauchy-Schwarz bound `‖H(A)‖ ≤ ‖H‖ * ‖A‖` in terms of the tensor Frobenius norm. -/
theorem norm_tensorMatrixProd_le_frobeniusNorm (H : Tensor3 p m n) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖tensorMatrixProd H A‖ ≤ tensorFrobeniusNorm H * ‖A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (tensorFrobeniusNorm_nonneg H) (norm_nonneg A)),
    mul_pow, EuclideanSpace.norm_sq_eq, tensorFrobeniusNorm_sq, frobenius_norm_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, tensorMatrixProd_apply,
    ← Fintype.sum_prod_type (fun x : Fin m × Fin n ↦ H j x.1 x.2 * A x.1 x.2),
    ← Fintype.sum_prod_type (fun x : Fin m × Fin n ↦ (H j x.1 x.2) ^ 2),
    ← Fintype.sum_prod_type (fun x : Fin m × Fin n ↦ (A x.1 x.2) ^ 2)]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x : Fin m × Fin n ↦ H j x.1 x.2) (fun x : Fin m × Fin n ↦ A x.1 x.2)

/-- Continuous linear map `Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ^p` induced by tensor contraction. -/
noncomputable def tensorContractCLM (H : Tensor3 p m n) :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (σ := RingHom.id ℝ)
    (E := Matrix (Fin m) (Fin n) ℝ) (F := EuclideanSpace ℝ (Fin p))
    { toFun := tensorMatrixProd H, map_add' := tensorMatrixProd_add_right H,
      map_smul' := fun _ _ ↦ by simp }
    (tensorFrobeniusNorm H) (norm_tensorMatrixProd_le_frobeniusNorm H)

/-- Unapplied unfolding equation for `tensorContractCLM`. -/
theorem tensorContractCLM_def (H : Tensor3 p m n) :
    tensorContractCLM H = LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (σ := RingHom.id ℝ)
      (E := Matrix (Fin m) (Fin n) ℝ) (F := EuclideanSpace ℝ (Fin p))
      { toFun := tensorMatrixProd H, map_add' := tensorMatrixProd_add_right H,
        map_smul' := fun _ _ ↦ by simp }
      (tensorFrobeniusNorm H) (norm_tensorMatrixProd_le_frobeniusNorm H) := by rfl

/-- Evaluating `tensorContractCLM H` on `A` equals `tensorMatrixProd H A`. -/
@[simp] theorem tensorContractCLM_apply (H : Tensor3 p m n) (A : Matrix (Fin m) (Fin n) ℝ) :
    tensorContractCLM H A = tensorMatrixProd H A := by rfl

/-- Induced operator norm `‖H‖_op` of a third-order tensor. -/
noncomputable def tensorOpNorm (H : Tensor3 p m n) : ℝ := ‖tensorContractCLM H‖

/-- Unapplied unfolding equation for `tensorOpNorm`. -/
theorem tensorOpNorm_def (H : Tensor3 p m n) : tensorOpNorm H = ‖tensorContractCLM H‖ := by rfl

/-- The tensor operator norm is nonnegative. -/
theorem tensorOpNorm_nonneg (H : Tensor3 p m n) : 0 ≤ tensorOpNorm H := by
  exact norm_nonneg (tensorContractCLM H)

/-- Fundamental submultiplicative bound `‖H(A)‖ ≤ ‖H‖_op * ‖A‖`. -/
theorem norm_tensorMatrixProd_le_opNorm (H : Tensor3 p m n) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖tensorMatrixProd H A‖ ≤ tensorOpNorm H * ‖A‖ := by exact (tensorContractCLM H).le_opNorm A

/-- Upper bound criterion for `tensorOpNorm H`. -/
theorem tensorOpNorm_le_of_bound (H : Tensor3 p m n) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ A : Matrix (Fin m) (Fin n) ℝ, ‖tensorMatrixProd H A‖ ≤ C * ‖A‖) :
    tensorOpNorm H ≤ C := by exact (tensorContractCLM H).opNorm_le_bound hC h

/-- The induced operator norm of a third-order tensor is bounded by its Frobenius norm. -/
theorem tensorOpNorm_le_frobeniusNorm (H : Tensor3 p m n) :
    tensorOpNorm H ≤ tensorFrobeniusNorm H :=
  tensorOpNorm_le_of_bound H (tensorFrobeniusNorm_nonneg H)
    (norm_tensorMatrixProd_le_frobeniusNorm H)

/-- Supremum quotient characterization `‖H‖_op = sup_{A ≠ 0} ‖H(A)‖ / ‖A‖`. -/
theorem tensorOpNorm_eq_iSup_div (H : Tensor3 p m n) :
    tensorOpNorm H = ⨆ (A : Matrix (Fin m) (Fin n) ℝ) (_ : A ≠ 0),
      ‖tensorMatrixProd H A‖ / ‖A‖ := by
  by_cases hmn : m = 0 ∨ n = 0
  · have : Subsingleton (Matrix (Fin m) (Fin n) ℝ) := by
      rcases hmn with rfl | rfl <;> infer_instance
    have hL : tensorContractCLM H = 0 := by ext A j; rw [Subsingleton.elim A 0]; simp
    have hsup : (⨆ (A : Matrix (Fin m) (Fin n) ℝ) (_ : A ≠ 0),
        ‖tensorMatrixProd H A‖ / ‖A‖) = 0 := by
      have hfun : (fun A : Matrix (Fin m) (Fin n) ℝ ↦
          ⨆ (_ : A ≠ 0), ‖tensorMatrixProd H A‖ / ‖A‖) = fun _ ↦ 0 := by
        ext A; rw [Subsingleton.elim A 0]; simp
      rw [hfun, ciSup_const]
    rw [tensorOpNorm_def, hL, norm_zero, hsup]
  · push Not at hmn
    have hm : 0 < m := Nat.pos_of_ne_zero hmn.1
    have hn : 0 < n := Nat.pos_of_ne_zero hmn.2
    let E₀ : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of fun α β ↦ if α = ⟨0, hm⟩ ∧ β = ⟨0, hn⟩ then 1 else 0
    have hE₀_ne : E₀ ≠ 0 := by
      intro h0
      have : E₀ ⟨0, hm⟩ ⟨0, hn⟩ = 0 := by simp [h0]
      simp [E₀] at this
    have hdd_in : ∀ A : Matrix (Fin m) (Fin n) ℝ,
        BddAbove (Set.range fun (_ : A ≠ 0) ↦ ‖tensorMatrixProd H A‖ / ‖A‖) := fun A ↦ by
      refine ⟨tensorOpNorm H, ?_⟩
      rintro _ ⟨hA, rfl⟩
      exact (div_le_iff₀ (norm_pos_iff.mpr hA)).mpr (norm_tensorMatrixProd_le_opNorm H A)
    have hdd_out : BddAbove (Set.range fun A : Matrix (Fin m) (Fin n) ℝ ↦
        ⨆ (_ : A ≠ 0), ‖tensorMatrixProd H A‖ / ‖A‖) := by
      refine ⟨tensorOpNorm H, ?_⟩
      rintro _ ⟨A, rfl⟩
      by_cases hA : A = 0
      · simp [hA, tensorOpNorm_nonneg]
      · have : Nonempty (A ≠ 0) := ⟨hA⟩
        exact ciSup_le fun hA' ↦
          (div_le_iff₀ (norm_pos_iff.mpr hA')).mpr (norm_tensorMatrixProd_le_opNorm H A)
    apply le_antisymm
    · refine tensorOpNorm_le_of_bound H
        (le_trans (div_nonneg (norm_nonneg (tensorMatrixProd H E₀)) (norm_nonneg E₀))
          (le_trans (le_ciSup (hdd_in E₀) hE₀_ne) (le_ciSup hdd_out E₀))) fun A ↦ ?_
      by_cases hA : A = 0
      · simp [hA]
      · rw [← div_le_iff₀ (norm_pos_iff.mpr hA)]
        exact le_trans (le_ciSup (hdd_in A) hA) (le_ciSup hdd_out A)
    · refine ciSup_le fun A ↦ ?_
      by_cases hA : A = 0
      · simp [hA, tensorOpNorm_nonneg]
      · have : Nonempty (A ≠ 0) := ⟨hA⟩
        exact ciSup_le fun hA' ↦
          (div_le_iff₀ (norm_pos_iff.mpr hA')).mpr (norm_tensorMatrixProd_le_opNorm H A)

/-- Unit Frobenius sphere characterization `‖H‖_op = sup_{‖A‖ = 1} ‖H(A)‖` when `m, n > 0`. -/
theorem tensorOpNorm_eq_sSup_unit (hm : 0 < m) (hn : 0 < n) (H : Tensor3 p m n) :
    tensorOpNorm H =
      sSup ((fun A ↦ ‖tensorMatrixProd H A‖) '' {A : Matrix (Fin m) (Fin n) ℝ | ‖A‖ = 1}) := by
  let S := (fun A ↦ ‖tensorMatrixProd H A‖) '' {A : Matrix (Fin m) (Fin n) ℝ | ‖A‖ = 1}
  let E₀ : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun α β ↦ if α = ⟨0, hm⟩ ∧ β = ⟨0, hn⟩ then 1 else 0
  have hE₀_norm : ‖E₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, frobenius_norm_sq, one_pow]
    have hsum : (∑ α : Fin m, ∑ β : Fin n, (E₀ α β) ^ 2) =
        ∑ α : Fin m, if α = ⟨0, hm⟩ then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      by_cases hα : α = ⟨0, hm⟩
      · subst hα; simp [E₀]
      · simp [E₀, hα]
    rw [hsum]; simp
  have hS_ne : S.Nonempty := ⟨‖tensorMatrixProd H E₀‖, E₀, hE₀_norm, rfl⟩
  have hS_bdd : BddAbove S := ⟨tensorOpNorm H, by
    rintro _ ⟨A, hA : ‖A‖ = 1, rfl⟩; simpa [hA] using norm_tensorMatrixProd_le_opNorm H A⟩
  apply le_antisymm
  · refine tensorOpNorm_le_of_bound H
      (le_trans (norm_nonneg _) (le_csSup hS_bdd ⟨E₀, hE₀_norm, rfl⟩)) fun A ↦ ?_
    by_cases hA : A = 0
    · simp [hA]
    · have hAnorm : 0 < ‖A‖ := norm_pos_iff.mpr hA
      let U : Matrix (Fin m) (Fin n) ℝ := ‖A‖⁻¹ • A
      have hU_norm : ‖U‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hAnorm.le), inv_mul_cancel₀ hAnorm.ne']
      have hU_le : ‖tensorMatrixProd H U‖ ≤ sSup S := le_csSup hS_bdd ⟨U, hU_norm, rfl⟩
      rw [tensorMatrixProd_smul_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hAnorm.le)] at hU_le
      rw [mul_comm]; exact (inv_mul_le_iff₀ hAnorm).mp hU_le
  · refine csSup_le hS_ne ?_
    rintro _ ⟨A, hA : ‖A‖ = 1, rfl⟩; simpa [hA] using norm_tensorMatrixProd_le_opNorm H A

/-! ### Mode-3 tensor-vector contraction -/

/-- Mode-3 contraction of `H ∈ ℝ^{p × m × n}` with `v ∈ ℝ^n`, yielding a matrix in `ℝ^{p × m}`. -/
noncomputable def tensorVecContract (H : Tensor3 p m n) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin p) (Fin m) ℝ :=
  Matrix.of fun j α ↦ ∑ β : Fin n, H j α β * v.ofLp β

/-- Unapplied unfolding equation for `tensorVecContract`. -/
theorem tensorVecContract_def (H : Tensor3 p m n) (v : EuclideanSpace ℝ (Fin n)) :
    tensorVecContract H v = Matrix.of fun j α ↦ ∑ β : Fin n, H j α β * v.ofLp β := by rfl

/-- Entrywise formula for `tensorVecContract H v`. -/
@[simp] theorem tensorVecContract_apply (H : Tensor3 p m n) (v : EuclideanSpace ℝ (Fin n))
    (j : Fin p) (α : Fin m) : tensorVecContract H v j α = ∑ β : Fin n, H j α β * v.ofLp β := by rfl

/-- `tensorVecContract H` maps `0` to `0`. -/
@[simp] theorem tensorVecContract_zero_right (H : Tensor3 p m n) :
    tensorVecContract H 0 = 0 := by ext j α; simp

/-- `tensorVecContract H` is additive in the vector argument. -/
@[simp] theorem tensorVecContract_add_right (H : Tensor3 p m n)
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    tensorVecContract H (v₁ + v₂) = tensorVecContract H v₁ + tensorVecContract H v₂ := by
  ext j α; simp [mul_add, Finset.sum_add_distrib]

/-- `tensorVecContract H` preserves subtraction in the vector argument. -/
@[simp] theorem tensorVecContract_sub_right (H : Tensor3 p m n)
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    tensorVecContract H (v₁ - v₂) = tensorVecContract H v₁ - tensorVecContract H v₂ := by
  ext j α; simp [mul_sub, Finset.sum_sub_distrib]

/-- `tensorVecContract H` preserves scalar multiplication in the vector argument. -/
@[simp] theorem tensorVecContract_smul_right (H : Tensor3 p m n) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : tensorVecContract H (c • v) = c • tensorVecContract H v := by
  ext j α; simp [mul_left_comm, Finset.mul_sum]

/-- `tensorVecContract` maps the zero tensor to `0`. -/
@[simp] theorem tensorVecContract_zero_left (v : EuclideanSpace ℝ (Fin n)) :
    tensorVecContract (0 : Tensor3 p m n) v = 0 := by ext j α; simp

/-- `tensorVecContract` is additive in the tensor argument. -/
@[simp] theorem tensorVecContract_add_left (H₁ H₂ : Tensor3 p m n) (v : EuclideanSpace ℝ (Fin n)) :
    tensorVecContract (H₁ + H₂) v = tensorVecContract H₁ v + tensorVecContract H₂ v := by
  ext j α; simp [add_mul, Finset.sum_add_distrib]

/-- `tensorVecContract` preserves subtraction in the tensor argument. -/
@[simp] theorem tensorVecContract_sub_left (H₁ H₂ : Tensor3 p m n) (v : EuclideanSpace ℝ (Fin n)) :
    tensorVecContract (H₁ - H₂) v = tensorVecContract H₁ v - tensorVecContract H₂ v := by
  ext j α; simp [sub_mul, Finset.sum_sub_distrib]

/-- `tensorVecContract` preserves scalar multiplication in the tensor argument. -/
@[simp] theorem tensorVecContract_smul_left (c : ℝ) (H : Tensor3 p m n)
    (v : EuclideanSpace ℝ (Fin n)) : tensorVecContract (c • H) v = c • tensorVecContract H v := by
  ext j α; simp [mul_assoc, Finset.mul_sum]

/-- Applying `matrixToCLM (tensorVecContract H v)` to `u ∈ ℝ^m` contracts `H` with `u vᵀ`. -/
theorem matrixToCLM_tensorVecContract_apply (H : Tensor3 p m n)
    (v : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    matrixToCLM (tensorVecContract H v) u =
      tensorMatrixProd H (Matrix.of fun α β ↦ u.ofLp α * v.ofLp β) := by
  ext j
  rw [matrixToCLM_apply_ofLp, tensorMatrixProd_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [tensorVecContract_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [Matrix.of_apply]; ring

/-- Operator-norm bound for mode-3 tensor-vector contraction via the rank-1 outer product. -/
theorem opNorm_matrixToCLM_tensorVecContract_le (H : Tensor3 p m n)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖matrixToCLM (tensorVecContract H v)‖ ≤ tensorOpNorm H * ‖v‖ := by
  refine (matrixToCLM (tensorVecContract H v)).opNorm_le_bound
    (mul_nonneg (tensorOpNorm_nonneg H) (norm_nonneg v)) fun u ↦ ?_
  rw [matrixToCLM_tensorVecContract_apply]
  let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun α β ↦ u.ofLp α * v.ofLp β
  have hA_norm : ‖A‖ = ‖u‖ * ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg A) (mul_nonneg (norm_nonneg u) (norm_nonneg v)),
      frobenius_norm_sq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ by simp [A, Real.norm_eq_abs, sq_abs, mul_pow]
  calc ‖tensorMatrixProd H A‖ ≤ tensorOpNorm H * ‖A‖ := norm_tensorMatrixProd_le_opNorm H A
    _ = tensorOpNorm H * ‖v‖ * ‖u‖ := by rw [hA_norm]; ring

/-- Frobenius-norm bound for mode-3 tensor-vector contraction. -/
theorem frobeniusNorm_tensorVecContract_le_frobeniusNorm (H : Tensor3 p m n)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖tensorVecContract H v‖ ≤ tensorFrobeniusNorm H * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (tensorFrobeniusNorm_nonneg H) (norm_nonneg v)),
    mul_pow, frobenius_norm_sq, tensorFrobeniusNorm_sq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  rw [tensorVecContract_apply]
  simpa [Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun β ↦ H j α β) (fun β ↦ v.ofLp β)

end TensorOps

/-! ### Conditional expectation pull-out for bounded random linear maps -/

/-- Pull-out property for a bounded `m`-measurable random linear map acting on an integrable vector:
`P[ω ↦ A ω (Z ω) | m] =ᵐ[P] fun ω ↦ A ω (P[Z | m] ω)`. -/
theorem condExp_clm_apply {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {m_dim n_dim : ℕ} (hm : m ≤ mΩ)
    {A : Ω → (EuclideanSpace ℝ (Fin n_dim) →L[ℝ] EuclideanSpace ℝ (Fin m_dim))}
    {Z : Ω → EuclideanSpace ℝ (Fin n_dim)} {C : ℝ}
    (hA_meas : StronglyMeasurable[m] A) (hA_bdd : ∀ ω, ‖A ω‖ ≤ C) (hZ : Integrable Z P) :
    P[fun ω ↦ A ω (Z ω) | m] =ᵐ[P] fun ω ↦ A ω (P[Z | m] ω) := by
  have hA_entry_meas : ∀ (i : Fin m_dim) (j : Fin n_dim),
      StronglyMeasurable[m] (fun ω ↦ clmToMatrix (A ω) i j) := fun i j ↦ by
    have hcont : Continuous
        (fun L : EuclideanSpace ℝ (Fin n_dim) →L[ℝ] EuclideanSpace ℝ (Fin m_dim) ↦
          clmToMatrix L i j) :=
      (PiLp.continuous_apply 2 _ i).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m_dim))
          (EuclideanSpace.single j (1 : ℝ))).continuous
    exact hcont.comp_stronglyMeasurable hA_meas
  have hA_entry_bdd : ∀ (i : Fin m_dim) (j : Fin n_dim) (ω : Ω),
      ‖clmToMatrix (A ω) i j‖ ≤ C := fun i j ω ↦
    calc ‖clmToMatrix (A ω) i j‖
      _ = ‖(A ω (EuclideanSpace.single j (1 : ℝ))).ofLp i‖ := by rw [clmToMatrix_apply]
      _ ≤ ‖A ω (EuclideanSpace.single j (1 : ℝ))‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖A ω‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := (A ω).le_opNorm _
      _ = ‖A ω‖ := by simp
      _ ≤ C := hA_bdd ω
  have hAZ_int : Integrable (fun ω ↦ A ω (Z ω)) P := by
    have hEval : Continuous (fun p :
        (EuclideanSpace ℝ (Fin n_dim) →L[ℝ] EuclideanSpace ℝ (Fin m_dim)) ×
          EuclideanSpace ℝ (Fin n_dim) ↦ p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    refine (hZ.norm.const_mul C).mono'
      (hEval.comp_aestronglyMeasurable ((hA_meas.mono hm).aestronglyMeasurable.prodMk hZ.1))
      (Filter.Eventually.of_forall fun ω ↦
        ((A ω).le_opNorm (Z ω)).trans (mul_le_mul_of_nonneg_right (hA_bdd ω) (norm_nonneg _)))
  have hcoord : ∀ (i : Fin m_dim),
      (fun ω ↦ (P[fun ω' ↦ A ω' (Z ω') | m] ω).ofLp i) =ᵐ[P]
        fun ω ↦ (A ω (P[Z | m] ω)).ofLp i := fun i ↦ by
    let coordM : EuclideanSpace ℝ (Fin m_dim) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap
    have hcomm_L := coordM.comp_condExp_comm (m := m) hAZ_int
    have hsum_eq : (fun ω ↦ (A ω (Z ω)).ofLp i) =
        ∑ j : Fin n_dim, (fun ω ↦ clmToMatrix (A ω) i j * (Z ω).ofLp j) := by
      ext ω
      have hA_eq : A ω = matrixToCLM (clmToMatrix (A ω)) := by simp
      conv_lhs => rw [hA_eq, matrixToCLM_apply_ofLp]
      simp [Finset.sum_apply]
    have hterm_int : ∀ j : Fin n_dim,
        Integrable (fun ω ↦ clmToMatrix (A ω) i j * (Z ω).ofLp j) P := fun j ↦ by
      have hZj : Integrable (fun ω ↦ (Z ω).ofLp j) P :=
        ((ContinuousLinearMap.proj j).comp
          (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap).integrable_comp hZ
      exact (hZj.norm.const_mul C).mono'
        (((hA_entry_meas i j).mono hm).aestronglyMeasurable.mul hZj.1)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hA_entry_bdd i j ω) (norm_nonneg _))
    have hcond_sum := condExp_finsetSum (m := m) (μ := P)
      (s := (Finset.univ : Finset (Fin n_dim))) (fun j _ ↦ hterm_int j)
    have hpull : ∀ j : Fin n_dim,
        P[fun ω ↦ clmToMatrix (A ω) i j * (Z ω).ofLp j | m] =ᵐ[P]
          fun ω ↦ clmToMatrix (A ω) i j * (P[Z | m] ω).ofLp j := fun j ↦ by
      let coordN : EuclideanSpace ℝ (Fin n_dim) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj j).comp (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap
      have hZj : Integrable (fun ω ↦ (Z ω).ofLp j) P := coordN.integrable_comp hZ
      have hp1 : P[(fun ω ↦ clmToMatrix (A ω) i j) * (fun ω ↦ (Z ω).ofLp j) | m] =ᵐ[P]
          (fun ω ↦ clmToMatrix (A ω) i j) * P[fun ω ↦ (Z ω).ofLp j | m] :=
        condExp_mul_of_stronglyMeasurable_left (m := m) (μ := P)
          (hA_entry_meas i j) (hterm_int j) hZj
      have hp1' : P[fun ω ↦ clmToMatrix (A ω) i j * (Z ω).ofLp j | m] =ᵐ[P]
          fun ω ↦ clmToMatrix (A ω) i j * P[fun ω' ↦ (Z ω').ofLp j | m] ω :=
        (condExp_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)).trans hp1
      have hp2 : (fun ω ↦ (P[Z | m] ω).ofLp j) =ᵐ[P] P[fun ω ↦ (Z ω).ofLp j | m] :=
        (coordN.comp_condExp_comm (m := m) hZ).trans
          (condExp_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl))
      filter_upwards [hp1', hp2] with ω h1 h2
      rw [h1, ← h2]
    have hcomm_L' : (fun ω ↦ (P[fun ω' ↦ A ω' (Z ω') | m] ω).ofLp i) =ᵐ[P]
        P[fun ω' ↦ (A ω' (Z ω')).ofLp i | m] :=
      hcomm_L.trans (condExp_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl))
    filter_upwards [hcomm_L', hcond_sum, ae_all_iff.mpr hpull] with ω hL hS hJ
    have hS' : P[∑ j : Fin n_dim, fun ω' ↦ clmToMatrix (A ω') i j * (Z ω').ofLp j | m] ω =
        ∑ j : Fin n_dim, P[fun ω' ↦ clmToMatrix (A ω') i j * (Z ω').ofLp j | m] ω := by
      simpa [Finset.sum_apply] using hS
    have hA_eq : A ω = matrixToCLM (clmToMatrix (A ω)) := by simp
    rw [hL, hsum_eq, hS']
    conv_rhs => rw [hA_eq, matrixToCLM_apply_ofLp]
    exact Finset.sum_congr rfl fun j _ ↦ hJ j
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  ext i; exact hω i

end Papers.arxiv_2602_20646
