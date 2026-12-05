module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brayan M. Shali, Henk J. van Waarde,
   "Kernel-based identification of nonlinear port-Hamiltonian systems", arXiv:2606.12163,
   https://arxiv.org/abs/2606.12163. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ReproducingKernel.DerivativeExt
public import PaperLib.Analysis.ReproducingKernel.HilbertSchmidtRepresenter
public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Shared Definitions and Canonical Carriers for arXiv:2606.12163 (§3–§4)

Core definitions and lightweight `@[simp]`/`_def` interfaces for the kernel-based port-Hamiltonian
system identification paper by Shali and van Waarde (`arXiv:2606.12163`), built on canonical
`Mathlib` and `PaperLib` carriers:

1. Matrix/operator bridges on `EuclideanSpace ℝ (Fin n)`, skew-symmetry, non-symmetric matrix
   nonnegativity (`IsNonnegMat`), block rows, and smallest symmetric eigenvalue (`lambdaMin`).
2. Port-Hamiltonian dynamics (`phVectorField`, `phOutput`, `phReformulatedVectorField`,
   `IsPHSystem`, `IsReformulatedPHSystem`), data misfits (`dataMisfit`, `dataMisfitOut`), and
   regularized infinite-dimensional objectives (`regCost`, `regCostOut`) (§3–§4).
3. Feature-map operator kernels (`featureKer`, `modelF`), block synthesis operators
   (`phiBlockOp`, `derivBlockOp`, `kerFunBlockOp`), Gram matrices (`gramF`, `gramH`, `gramG`),
   and finite-dimensional regularized objectives (`lmiResidual`, `finMisfit`, `finCost`,
   `finCostOut`).
-/

public noncomputable section

namespace Papers.arxiv_2606_12163

open scoped InnerProductSpace Matrix MatrixOrder Topology

/-! ### 1. Matrix / Operator Bridges and Nonnegative Matrices -/

section MatrixHelpers

/-- The matrix representation of a continuous linear operator
`EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)` in the standard orthonormal bases. -/
def clmToMat {m n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ⟪T (EuclideanSpace.basisFun (Fin n) ℝ j), EuclideanSpace.basisFun (Fin m) ℝ i⟫_ℝ

/-- Definitional characterization of `clmToMat`. -/
theorem clmToMat_def {m n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    clmToMat T = Matrix.of fun i j ↦
      ⟪T (EuclideanSpace.basisFun (Fin n) ℝ j), EuclideanSpace.basisFun (Fin m) ℝ i⟫_ℝ := by
  rfl

/-- Entry formula for `clmToMat`. -/
@[simp]
theorem clmToMat_apply {m n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (i : Fin m) (j : Fin n) :
    clmToMat T i j =
      ⟪T (EuclideanSpace.basisFun (Fin n) ℝ j), EuclideanSpace.basisFun (Fin m) ℝ i⟫_ℝ := by
  rfl

/-- `clmToMat` is left-inverse to `Matrix.toEuclideanCLM`. -/
@[simp]
theorem clmToMat_toEuclideanCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    clmToMat (Matrix.toEuclideanCLM (𝕜 := ℝ) A) = A := by
  ext i j
  rw [clmToMat_apply, EuclideanSpace.inner_basisFun_real (Fin n) _ i,
    Matrix.ofLp_toEuclideanCLM]
  simp [EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct, PiLp.single_apply]

/-- `clmToMat` acts on coordinates by matrix-vector multiplication. -/
@[simp]
theorem clmToMat_mulVec {m n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    clmToMat T *ᵥ v.ofLp = (T v).ofLp := by
  ext i
  let eₙ := EuclideanSpace.basisFun (Fin n) ℝ
  let eₘ := EuclideanSpace.basisFun (Fin m) ℝ
  have hv : v = ∑ j : Fin n, v j • eₙ j := by
    calc
      v = ∑ j : Fin n, ⟪eₙ j, v⟫_ℝ • eₙ j := (eₙ.sum_repr' v).symm
      _ = ∑ j : Fin n, v j • eₙ j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_comm, EuclideanSpace.inner_basisFun_real (Fin n) v j]
  calc
    (clmToMat T *ᵥ v.ofLp) i = ∑ j : Fin n, ⟪T (eₙ j), eₘ i⟫_ℝ * v j := rfl
    _ = ∑ j : Fin n, v j * ⟪T (eₙ j), eₘ i⟫_ℝ :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    _ = ⟪T v, eₘ i⟫_ℝ := by
      conv_rhs => rw [hv, map_sum]
      simp [sum_inner, inner_smul_left]
    _ = (T v).ofLp i := EuclideanSpace.inner_basisFun_real (Fin m) (T v) i

/-- `Matrix.toEuclideanCLM` is left-inverse to `clmToMat`. -/
@[simp]
theorem toEuclideanCLM_clmToMat {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (clmToMat T) = T := by
  ext v i
  rw [Matrix.ofLp_toEuclideanCLM, clmToMat_mulVec]

/-- `clmToMat` commutes with adjoints and transposes. -/
@[simp]
theorem clmToMat_adjoint {m n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    clmToMat T.adjoint = (clmToMat T)ᵀ := by
  ext i j
  rw [clmToMat_apply, Matrix.transpose_apply, clmToMat_apply,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

/-- A real matrix `J` is skew-symmetric if `Jᵀ = -J`. -/
def IsSkewSymmMat {κ : Type*} (J : Matrix κ κ ℝ) : Prop :=
  Jᵀ = -J

/-- Definitional unfolding of `IsSkewSymmMat`. -/
theorem isSkewSymmMat_def {κ : Type*} (J : Matrix κ κ ℝ) :
    IsSkewSymmMat J = (Jᵀ = -J) := by
  rfl

/-- Characterization of `IsSkewSymmMat`. -/
@[simp]
theorem isSkewSymmMat_iff {κ : Type*} (J : Matrix κ κ ℝ) :
    IsSkewSymmMat J ↔ Jᵀ = -J :=
  Iff.rfl

/-- A possibly non-symmetric square real matrix `M` is nonnegative in the paper's sense if
`z ⬝ᵥ (M *ᵥ z) ≥ 0` for all `z : κ → ℝ` (equivalently, `M + Mᵀ` is symmetric PSD). -/
def IsNonnegMat {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) : Prop :=
  ∀ z : κ → ℝ, 0 ≤ z ⬝ᵥ (M *ᵥ z)

/-- Definitional unfolding of `IsNonnegMat`. -/
theorem isNonnegMat_def {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) :
    IsNonnegMat M = ∀ z : κ → ℝ, 0 ≤ z ⬝ᵥ (M *ᵥ z) := by
  rfl

/-- Characterization of `IsNonnegMat`. -/
@[simp]
theorem isNonnegMat_iff {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) :
    IsNonnegMat M ↔ ∀ z : κ → ℝ, 0 ≤ z ⬝ᵥ (M *ᵥ z) :=
  Iff.rfl

/-- A real matrix `M` satisfies `IsNonnegMat M` iff `M + Mᵀ` is positive semidefinite. -/
theorem isNonnegMat_iff_add_transpose_posSemidef {κ : Type*} [Fintype κ]
    (M : Matrix κ κ ℝ) :
    IsNonnegMat M ↔ (M + Mᵀ).PosSemidef := by
  have hsym : (M + Mᵀ).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, add_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h ↦ ⟨hsym, fun z ↦ ?_⟩, fun ⟨_, h⟩ z ↦ ?_⟩
  · have hz := h z
    have htr : z ⬝ᵥ (Mᵀ *ᵥ z) = z ⬝ᵥ (M *ᵥ z) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact dotProduct_comm _ _
    rw [Matrix.add_mulVec, dotProduct_add, star_trivial, htr]
    linarith
  · have hz := h z
    have htr : z ⬝ᵥ (Mᵀ *ᵥ z) = z ⬝ᵥ (M *ᵥ z) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact dotProduct_comm _ _
    rw [Matrix.add_mulVec, dotProduct_add, star_trivial, htr] at hz
    linarith

/-- A real matrix `M` satisfies `IsNonnegMat M` iff `Matrix.toEuclideanCLM M` satisfies
`ContinuousLinearMap.IsNonnegOp`. -/
theorem isNonnegMat_iff_toEuclideanCLM_isNonnegOp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) :
    IsNonnegMat M ↔ (Matrix.toEuclideanCLM (𝕜 := ℝ) M).IsNonnegOp := by
  rw [ContinuousLinearMap.isNonnegOp_iff, isNonnegMat_iff]
  refine ⟨fun h w ↦ ?_, fun h z ↦ ?_⟩
  · have hw := h w.ofLp
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM,
      star_trivial, dotProduct_comm] using hw
  · have hz := h (WithLp.toLp 2 z)
    simpa [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm] using hz

/-- The `i`-th `n × (N * n)` block row of a matrix indexed by `Fin N × Fin n`. -/
def blockRow {N n : ℕ} (A : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) : Matrix (Fin n) (Fin N × Fin n) ℝ :=
  Matrix.of fun a jb ↦ A (i, a) jb

/-- Definitional unfolding of `blockRow`. -/
theorem blockRow_def {N n : ℕ} (A : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) :
    blockRow A i = Matrix.of fun a jb ↦ A (i, a) jb := by
  rfl

/-- Entry formula for `blockRow`. -/
@[simp]
theorem blockRow_apply {N n : ℕ} (A : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (a : Fin n) (jb : Fin N × Fin n) :
    blockRow A i a jb = A (i, a) jb := by
  rfl

/-- Matrix-vector product with `blockRow A i` extracts the `i`-th block of `A *ᵥ v`. -/
@[simp]
theorem blockRow_mulVec {N n : ℕ} (A : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (v : Fin N × Fin n → ℝ) (a : Fin n) :
    (blockRow A i *ᵥ v) a = (A *ᵥ v) (i, a) := by
  rfl

/-- Smallest eigenvalue `λ_min(A)` of a Hermitian matrix on a nonempty finite index type. -/
def lambdaMin {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (hA : A.IsHermitian) : ℝ :=
  ⨅ i : κ, hA.eigenvalues i

/-- Definitional unfolding of `lambdaMin`. -/
theorem lambdaMin_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (hA : A.IsHermitian) :
    lambdaMin A hA = ⨅ i : κ, hA.eigenvalues i := by
  rfl

/-- Every eigenvalue is at least `lambdaMin`. -/
theorem lambdaMin_le_eigenvalue {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.IsHermitian) (i : κ) :
    lambdaMin A hA ≤ hA.eigenvalues i :=
  ciInf_le (Finite.bddBelow_range _) i

/-- For a positive definite matrix, `lambdaMin A hA > 0`. -/
theorem lambdaMin_pos_of_posDef {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : Matrix κ κ ℝ} (hA : A.PosDef) :
    0 < lambdaMin A hA.isHermitian := by
  rw [lambdaMin_def, Finite.lt_ciInf_iff]
  intro i
  exact hA.eigenvalues_pos i

end MatrixHelpers

/-! ### 2. Port-Hamiltonian Dynamics and Data Misfits -/

section PHSystem

/-- Port-Hamiltonian vector field `(J(x) - R(x)) ∇H(x) + G(x) u` (equation `(1a)`). -/
def phVectorField {n m : ℕ}
    (J R : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin (J x - R x) (gradient H x) + Matrix.toEuclideanLin (G x) u

/-- Definitional unfolding of `phVectorField`. -/
theorem phVectorField_def {n m : ℕ}
    (J R : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    phVectorField J R H G x u =
      Matrix.toEuclideanLin (J x - R x) (gradient H x) + Matrix.toEuclideanLin (G x) u := by
  rfl

/-- Port-Hamiltonian output map `y(x) = G(x)ᵀ ∇H(x)` (equation `(1b)`). -/
def phOutput {n m : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  Matrix.toEuclideanLin (G x)ᵀ (gradient H x)

/-- Definitional unfolding of `phOutput`. -/
theorem phOutput_def {n m : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    phOutput G H x = Matrix.toEuclideanLin (G x)ᵀ (gradient H x) := by
  rfl

/-- Reformulated port-Hamiltonian vector field `-F(x) ∇H(x) + G(x) u` (equation `(2)`). -/
def phReformulatedVectorField {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  -(Matrix.toEuclideanLin (F x) (gradient H x)) + Matrix.toEuclideanLin (G x) u

/-- Definitional unfolding of `phReformulatedVectorField`. -/
theorem phReformulatedVectorField_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    phReformulatedVectorField F H G x u =
      -(Matrix.toEuclideanLin (F x) (gradient H x)) + Matrix.toEuclideanLin (G x) u := by
  rfl

/-- Structural conditions for a port-Hamiltonian system in `(J, R, H)` form (equation `(1)`):
`J` is pointwise skew-symmetric, `R` is pointwise symmetric positive semidefinite, and `H` is
`C¹`. -/
def IsPHSystem {n : ℕ}
    (J R : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x, IsSkewSymmMat (J x)) ∧
  (∀ x, (R x).PosSemidef) ∧
  ContDiff ℝ 1 H

/-- Definitional unfolding of `IsPHSystem`. -/
theorem isPHSystem_def {n : ℕ}
    (J R : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPHSystem J R H =
      ((∀ x, IsSkewSymmMat (J x)) ∧ (∀ x, (R x).PosSemidef) ∧ ContDiff ℝ 1 H) := by
  rfl

/-- Reformulated port-Hamiltonian system conditions in `(F, H)` form (equation `(2)`):
`F` is pointwise nonnegative and `H` is `C¹`. -/
def IsReformulatedPHSystem {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x, IsNonnegMat (F x)) ∧ ContDiff ℝ 1 H

/-- Definitional unfolding of `IsReformulatedPHSystem`. -/
theorem isReformulatedPHSystem_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsReformulatedPHSystem F H = ((∀ x, IsNonnegMat (F x)) ∧ ContDiff ℝ 1 H) := by
  rfl

/-- Squared data misfit `L(F, H, G)` for single-input data `(x_i, xDot_i, u_i)` (`m = 1`). -/
def dataMisfit {N n : ℕ}
    (x xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin N,
    ‖xDot i + Matrix.toEuclideanLin (F (x i)) (gradient H (x i)) - u i • G (x i)‖ ^ 2

/-- Definitional unfolding of `dataMisfit`. -/
theorem dataMisfit_def {N n : ℕ}
    (x xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    dataMisfit x xDot u F H G =
      ∑ i : Fin N,
        ‖xDot i + Matrix.toEuclideanLin (F (x i)) (gradient H (x i)) - u i • G (x i)‖ ^ 2 := by
  rfl

/-- `dataMisfit` is always nonnegative. -/
theorem dataMisfit_nonneg {N n : ℕ}
    (x xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ dataMisfit x xDot u F H G :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Output-augmented data misfit incorporating scalar output samples `y_i`
(Remark `rem:output_data`). -/
def dataMisfitOut {N n : ℕ}
    (x xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u y : Fin N → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  dataMisfit x xDot u F H G +
    ∑ i : Fin N, (y i - ⟪G (x i), gradient H (x i)⟫_ℝ) ^ 2

/-- Definitional unfolding of `dataMisfitOut`. -/
theorem dataMisfitOut_def {N n : ℕ}
    (x xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u y : Fin N → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    dataMisfitOut x xDot u y F H G =
      dataMisfit x xDot u F H G +
        ∑ i : Fin N, (y i - ⟪G (x i), gradient H (x i)⟫_ℝ) ^ 2 := by
  rfl

/-- `dataMisfitOut` is always nonnegative. -/
theorem dataMisfitOut_nonneg {N n : ℕ}
    (x xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u y : Fin N → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ dataMisfitOut x xDot u y F H G :=
  add_nonneg (dataMisfit_nonneg _ _ _ _ _ _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end PHSystem

/-! ### 3. Feature Maps, RKHS Models, and Gram Matrices -/

section RKHSModels

/-- Operator-valued kernel `f(x, y) = φ(x)† φ(y)` in matrix coordinates. -/
def featureKer {n p : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (x y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin p) (Fin p) ℝ :=
  clmToMat ((φ x).adjoint.comp (φ y))

/-- Definitional unfolding of `featureKer`. -/
theorem featureKer_def {n p : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (x y : EuclideanSpace ℝ (Fin n)) :
    featureKer φ x y = clmToMat ((φ x).adjoint.comp (φ y)) := by
  rfl

/-- Entry formula for `featureKer`. -/
@[simp]
theorem featureKer_apply {n p : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (x y : EuclideanSpace ℝ (Fin n)) (a b : Fin p) :
    featureKer φ x y a b =
      ⟪φ x (EuclideanSpace.basisFun (Fin p) ℝ a),
        φ y (EuclideanSpace.basisFun (Fin p) ℝ b)⟫_ℝ := by
  rw [featureKer_def, clmToMat_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

/-- Sum-of-squares feature model `F(x) = φ(x)† Q φ(x)` in matrix coordinates (equation `(8)`). -/
def modelF {n p : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (Q : W →L[ℝ] W) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin p) (Fin p) ℝ :=
  clmToMat ((φ x).adjoint.comp (Q.comp (φ x)))

/-- Definitional unfolding of `modelF`. -/
theorem modelF_def {n p : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (Q : W →L[ℝ] W) (x : EuclideanSpace ℝ (Fin n)) :
    modelF φ Q x = clmToMat ((φ x).adjoint.comp (Q.comp (φ x))) := by
  rfl

/-- Entry formula for `modelF`. -/
@[simp]
theorem modelF_apply {n p : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (Q : W →L[ℝ] W) (x : EuclideanSpace ℝ (Fin n)) (a b : Fin p) :
    modelF φ Q x a b =
      ⟪Q (φ x (EuclideanSpace.basisFun (Fin p) ℝ b)),
        φ x (EuclideanSpace.basisFun (Fin p) ℝ a)⟫_ℝ := by
  rw [modelF_def, clmToMat_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Regularized infinite-dimensional identification objective (problem `(9)`). -/
def regCost {N n : ℕ} {W ℋ 𝒢 : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (α β γ : ℝ) (Q : W →L[ℝ] W) (H : ℋ) (G : 𝒢) : ℝ :=
  dataMisfit x xDot u (modelF φ Q) (⇑H) (⇑G) +
    α * Q.hilbertSchmidtNorm ^ 2 + β * ‖H‖ ^ 2 + γ * ‖G‖ ^ 2

/-- Definitional unfolding of `regCost`. -/
theorem regCost_def {N n : ℕ} {W ℋ 𝒢 : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (α β γ : ℝ) (Q : W →L[ℝ] W) (H : ℋ) (G : 𝒢) :
    regCost φ x xDot u α β γ Q H G =
      dataMisfit x xDot u (modelF φ Q) (⇑H) (⇑G) +
        α * Q.hilbertSchmidtNorm ^ 2 + β * ‖H‖ ^ 2 + γ * ‖G‖ ^ 2 := by
  rfl

/-- Output-augmented regularized identification objective (Remark `rem:output_data`). -/
def regCostOut {N n : ℕ} {W ℋ 𝒢 : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u y : Fin N → ℝ)
    (α β γ : ℝ) (Q : W →L[ℝ] W) (H : ℋ) (G : 𝒢) : ℝ :=
  dataMisfitOut x xDot u y (modelF φ Q) (⇑H) (⇑G) +
    α * Q.hilbertSchmidtNorm ^ 2 + β * ‖H‖ ^ 2 + γ * ‖G‖ ^ 2

/-- Definitional unfolding of `regCostOut`. -/
theorem regCostOut_def {N n : ℕ} {W ℋ 𝒢 : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u y : Fin N → ℝ)
    (α β γ : ℝ) (Q : W →L[ℝ] W) (H : ℋ) (G : 𝒢) :
    regCostOut φ x xDot u y α β γ Q H G =
      dataMisfitOut x xDot u y (modelF φ Q) (⇑H) (⇑G) +
        α * Q.hilbertSchmidtNorm ^ 2 + β * ‖H‖ ^ 2 + γ * ‖G‖ ^ 2 := by
  rfl

private def basisBlockCLM {κ : Type*} [Fintype κ] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (v : κ → W) :
    EuclideanSpace ℝ κ →L[ℝ] W :=
  ∑ k : κ,
    (ContinuousLinearMap.toSpanSingleton ℝ (v k)).comp
      ((innerSL ℝ (EuclideanSpace.basisFun κ ℝ k)))

private lemma basisBlockCLM_apply {κ : Type*} [Fintype κ] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (v : κ → W)
    (c : EuclideanSpace ℝ κ) :
    basisBlockCLM v c = ∑ k : κ, c k • v k := by
  simp only [basisBlockCLM, sum_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm, EuclideanSpace.inner_basisFun_real κ c k]

private lemma basisBlockCLM_basisFun {κ : Type*} [Fintype κ] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (v : κ → W) (k : κ) :
    basisBlockCLM v (EuclideanSpace.basisFun κ ℝ k) = v k := by
  classical
  rw [basisBlockCLM_apply]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- Block synthesis operator `Φ_F : ℝ^{N×p} →L W` sending `e_{i,a}` to `φ(x_i) e_a`. -/
def phiBlockOp {N n p : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin N × Fin p) →L[ℝ] W :=
  basisBlockCLM fun ia ↦ φ (x ia.1) (EuclideanSpace.basisFun (Fin p) ℝ ia.2)

/-- Action of `phiBlockOp` on coordinates. -/
@[simp]
theorem phiBlockOp_apply {N n p : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin N × Fin p)) :
    phiBlockOp φ x c =
      ∑ ia : Fin N × Fin p, c ia • φ (x ia.1) (EuclideanSpace.basisFun (Fin p) ℝ ia.2) :=
  basisBlockCLM_apply _ c

/-- Value of `phiBlockOp` on standard basis vectors. -/
theorem phiBlockOp_basisFun {N n p : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (ia : Fin N × Fin p) :
    phiBlockOp φ x (EuclideanSpace.basisFun (Fin N × Fin p) ℝ ia) =
      φ (x ia.1) (EuclideanSpace.basisFun (Fin p) ℝ ia.2) :=
  basisBlockCLM_basisFun _ ia

/-- Block synthesis operator `Φ_H : ℝ^{N×n} →L ℋ` sending `e_{i,a}` to
`dirDerivKer ℋ (x_i) e_a`. -/
def derivBlockOp {N n : ℕ} (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [CompleteSpace ℋ] [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin N × Fin n) →L[ℝ] ℋ :=
  basisBlockCLM fun ia ↦ RKHS.dirDerivKer ℋ (x ia.1) (EuclideanSpace.basisFun (Fin n) ℝ ia.2)

/-- Action of `derivBlockOp` on coordinates. -/
@[simp]
theorem derivBlockOp_apply {N n : ℕ} (ℋ : Type*) [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin N × Fin n)) :
    derivBlockOp ℋ x c =
      ∑ ia : Fin N × Fin n,
        c ia • RKHS.dirDerivKer ℋ (x ia.1) (EuclideanSpace.basisFun (Fin n) ℝ ia.2) :=
  basisBlockCLM_apply _ c

/-- Value of `derivBlockOp` on standard basis vectors. -/
theorem derivBlockOp_basisFun {N n : ℕ} (ℋ : Type*) [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (ia : Fin N × Fin n) :
    derivBlockOp ℋ x (EuclideanSpace.basisFun (Fin N × Fin n) ℝ ia) =
      RKHS.dirDerivKer ℋ (x ia.1) (EuclideanSpace.basisFun (Fin n) ℝ ia.2) :=
  basisBlockCLM_basisFun _ ia

/-- Block synthesis operator `Φ_G : ℝ^{N×p} →L 𝒢` sending `e_{i,a}` to `kerFun 𝒢 (x_i) e_a`. -/
def kerFunBlockOp {N n p : ℕ} (𝒢 : Type*) [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢]
    [CompleteSpace 𝒢] [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin N × Fin p) →L[ℝ] 𝒢 :=
  basisBlockCLM fun ia ↦ RKHS.kerFun 𝒢 (x ia.1) (EuclideanSpace.basisFun (Fin p) ℝ ia.2)

/-- Action of `kerFunBlockOp` on coordinates. -/
@[simp]
theorem kerFunBlockOp_apply {N n p : ℕ} (𝒢 : Type*) [NormedAddCommGroup 𝒢]
    [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin N × Fin p)) :
    kerFunBlockOp 𝒢 x v =
      ∑ ia : Fin N × Fin p,
        v ia • RKHS.kerFun 𝒢 (x ia.1) (EuclideanSpace.basisFun (Fin p) ℝ ia.2) :=
  basisBlockCLM_apply _ v

/-- Value of `kerFunBlockOp` on standard basis vectors. -/
theorem kerFunBlockOp_basisFun {N n p : ℕ} (𝒢 : Type*) [NormedAddCommGroup 𝒢]
    [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (ia : Fin N × Fin p) :
    kerFunBlockOp 𝒢 x (EuclideanSpace.basisFun (Fin N × Fin p) ℝ ia) =
      RKHS.kerFun 𝒢 (x ia.1) (EuclideanSpace.basisFun (Fin p) ℝ ia.2) :=
  basisBlockCLM_basisFun _ ia

/-- Gram matrix `𝐅` associated with feature map `φ` and sample points `x`. -/
def gramF {N n p : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ :=
  ContinuousLinearMap.featureGramMatrix (phiBlockOp φ x)

/-- Entry formula for `gramF`. -/
@[simp]
theorem gramF_apply {N n p : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (ia jb : Fin N × Fin p) :
    gramF φ x ia jb = featureKer φ (x ia.1) (x jb.1) ia.2 jb.2 := by
  simp [gramF, ContinuousLinearMap.featureGramMatrix_apply, featureKer_apply]

/-- `gramF` is positive semidefinite. -/
theorem posSemidef_gramF {N n p : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    (gramF φ x).PosSemidef :=
  ContinuousLinearMap.posSemidef_featureGramMatrix _

/-- Partial derivative Gram matrix `𝐇` associated with scalar RKHS `ℋ` and sample points `x`. -/
def gramH {N n : ℕ} (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [CompleteSpace ℋ] [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  ContinuousLinearMap.featureGramMatrix (derivBlockOp ℋ x)

/-- Entry formula for `gramH`. -/
@[simp]
theorem gramH_apply {N n : ℕ} (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [CompleteSpace ℋ] [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (ia jb : Fin N × Fin n) :
    gramH ℋ x ia jb =
      ⟪RKHS.dirDerivKer ℋ (x ia.1) (EuclideanSpace.basisFun (Fin n) ℝ ia.2),
        RKHS.dirDerivKer ℋ (x jb.1) (EuclideanSpace.basisFun (Fin n) ℝ jb.2)⟫_ℝ := by
  simp [gramH, ContinuousLinearMap.featureGramMatrix_apply]

/-- `gramH` is positive semidefinite. -/
theorem posSemidef_gramH {N n : ℕ} (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [CompleteSpace ℋ] [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    (gramH ℋ x).PosSemidef :=
  ContinuousLinearMap.posSemidef_featureGramMatrix _

/-- Gram matrix `𝐆` associated with vector-valued RKHS `𝒢` and sample points `x`. -/
def gramG {N n p : ℕ} (𝒢 : Type*) [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢]
    [CompleteSpace 𝒢] [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ :=
  ContinuousLinearMap.featureGramMatrix (kerFunBlockOp 𝒢 x)

/-- Entry formula for `gramG`. -/
@[simp]
theorem gramG_apply {N n p : ℕ} (𝒢 : Type*) [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢]
    [CompleteSpace 𝒢] [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (ia jb : Fin N × Fin p) :
    gramG 𝒢 x ia jb =
      ⟪RKHS.kernel 𝒢 (x ia.1) (x jb.1) (EuclideanSpace.basisFun (Fin p) ℝ jb.2),
        EuclideanSpace.basisFun (Fin p) ℝ ia.2⟫_ℝ := by
  rw [gramG, ContinuousLinearMap.featureGramMatrix_apply, kerFunBlockOp_basisFun,
    kerFunBlockOp_basisFun, RKHS.kerFun_inner, RKHS.kerFun_apply, real_inner_comm]

/-- `gramG` is positive semidefinite. -/
theorem posSemidef_gramG {N n p : ℕ} (𝒢 : Type*) [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢]
    [CompleteSpace 𝒢] [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    (gramG 𝒢 x).PosSemidef :=
  ContinuousLinearMap.posSemidef_featureGramMatrix _

/-- Finite-dimensional residual vector
`r_i(M, c, v) = xDot_i + F_i M F_iᵀ H_i c - u_i G_i v ∈ ℝⁿ` (equation `(14)` / `(19)`). -/
def lmiResidual {N n : ℕ}
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (i : Fin N) (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c v : Fin N × Fin n → ℝ) : Fin n → ℝ :=
  (xDot i).ofLp + (blockRow F i * M * (blockRow F i)ᵀ) *ᵥ (blockRow H i *ᵥ c) -
    u i • (blockRow G i *ᵥ v)

/-- Definitional unfolding of `lmiResidual`. -/
theorem lmiResidual_def {N n : ℕ}
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (i : Fin N) (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c v : Fin N × Fin n → ℝ) :
    lmiResidual F H G xDot u i M c v =
      (xDot i).ofLp + (blockRow F i * M * (blockRow F i)ᵀ) *ᵥ (blockRow H i *ᵥ c) -
        u i • (blockRow G i *ᵥ v) := by
  rfl

/-- Finite-dimensional data misfit `L̄(M, c, v)` (Corollary `cor:representer`). -/
def finMisfit {N n : ℕ}
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c v : Fin N × Fin n → ℝ) : ℝ :=
  ∑ i : Fin N, lmiResidual F H G xDot u i M c v ⬝ᵥ lmiResidual F H G xDot u i M c v

/-- Definitional unfolding of `finMisfit`. -/
theorem finMisfit_def {N n : ℕ}
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c v : Fin N × Fin n → ℝ) :
    finMisfit xDot u F H G M c v =
      ∑ i : Fin N, lmiResidual F H G xDot u i M c v ⬝ᵥ lmiResidual F H G xDot u i M c v := by
  rfl

/-- `finMisfit` is always nonnegative. -/
theorem finMisfit_nonneg {N n : ℕ}
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c v : Fin N × Fin n → ℝ) :
    0 ≤ finMisfit xDot u F H G M c v :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Finite-dimensional regularized cost in problem `(13)`. -/
def finCost {N n : ℕ}
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (α β γ : ℝ) (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c v : Fin N × Fin n → ℝ) : ℝ :=
  finMisfit xDot u F H G M c v +
    α * (F * M * F * Mᵀ).trace + β * (c ⬝ᵥ (H *ᵥ c)) + γ * (v ⬝ᵥ (G *ᵥ v))

/-- Definitional unfolding of `finCost`. -/
theorem finCost_def {N n : ℕ}
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (α β γ : ℝ) (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c v : Fin N × Fin n → ℝ) :
    finCost xDot u F H G α β γ M c v =
      finMisfit xDot u F H G M c v +
        α * (F * M * F * Mᵀ).trace + β * (c ⬝ᵥ (H *ᵥ c)) + γ * (v ⬝ᵥ (G *ᵥ v)) := by
  rfl

/-- Output-augmented finite-dimensional regularized cost (Remark `rem:output_data`). -/
def finCostOut {N n : ℕ}
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u y : Fin N → ℝ)
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (α β γ : ℝ) (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c v : Fin N × Fin n → ℝ) : ℝ :=
  finCost xDot u F H G α β γ M c v +
    ∑ i : Fin N, (y i - v ⬝ᵥ ((blockRow G i)ᵀ *ᵥ (blockRow H i *ᵥ c))) ^ 2

/-- Definitional unfolding of `finCostOut`. -/
theorem finCostOut_def {N n : ℕ}
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u y : Fin N → ℝ)
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (α β γ : ℝ) (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c v : Fin N × Fin n → ℝ) :
    finCostOut xDot u y F H G α β γ M c v =
      finCost xDot u F H G α β γ M c v +
        ∑ i : Fin N, (y i - v ⬝ᵥ ((blockRow G i)ᵀ *ᵥ (blockRow H i *ᵥ c))) ^ 2 := by
  rfl

end RKHSModels

end Papers.arxiv_2606_12163
