module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Cheng, Qichen Liao, Hao Wu, Shuai
   Yang, "FINOM: Fast Sinkhorn on Non-uniform Meshes", arXiv:2605.26659v1,
   https://arxiv.org/abs/2605.26659v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26659.FastMatVec1D
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Data.Matrix.Sinkhorn.Basic

/-!
# High-Dimensional FINOM: 2D Factorization, Log-Domain Stabilization, and d-Dimensional Extension

Formalizes Section 3, Remark 3.1, Remark 3.2, and Appendix A of Qihao Cheng, Qichen Liao, Hao Wu,
and Shuai Yang, *FINOM: Fast Sinkhorn on Non-uniform Meshes* (`arXiv:2605.26659`), in full
rectangular generality across dimensions.

We prove that the column-major 2D `W_1` kernel on Cartesian product meshes factors as
`kernel1D y₁ y₂ ε ⊗ₖ kernel1D x₁ x₂ ε`, yielding decoupled 1D fast matvecs `fastMatMul2D` and
`fastMatMul2DTranspose` with `O(N * M)` arithmetic complexity. We formalize Algorithm 2
(`finom2D`), proving exact agreement with standard 2D Sinkhorn, positivity, marginal guarantees,
and convergence to the Sinkhorn--Knopp scaling. We formalize 2D log-domain stabilization via
decoupled 1D stabilized matvecs (with a concrete `2 × 2` counterexample showing non-separability),
extend `fastMulVecND` to arbitrary dimension `d : ℕ` with `O(d * ∏ α, n α)` complexity, and
verify concrete 2D and 3D non-uniform mesh benchmarks.

## Main declarations

* `unvec2D`, `cost2D`, `kernel2D`, `kernel2DBlock`, `kernel2DFlat`, `kernel2D_eq_kronecker`:
  column-major 2D `W_1` kernel, block structure, and Kronecker factorization.
* `fastMatMul2D`, `fastMulVec2D`, `fastMatMul2DTranspose`, `fastMulVec2DTranspose`: decoupled 1D
  fast matrix-vector products and exactness with `kernel2D *ᵥ Ψ.vec` and `(kernel2D)ᵀ *ᵥ Φ.vec`.
* `mulCount2D`, `addCount2D`, `mulCount2DTranspose`, `addCount2DTranspose`, `iterMulDivCount2D`:
  exact 2D operation counts and `O(N * M)` linear bounds.
* `finomStep2D`, `finomWhile2D`, `finom2D`, `sinkhorn2D`: 2D FINOM iteration, exact equivalence
  with standard 2D Sinkhorn, marginal-error postcondition, and convergence transfer.
* `stabilizedKernel2D`, `stabFastMatMul2D`, `stabFastMulVec2D`, `stabFastMatMul2DTranspose`,
  `stabFastMulVec2DTranspose`, `logAbsorbUpdate2D`, `logAbsorb2D_invariant`, `stabFinomStep2D`:
  2D log-domain stabilization, non-separability counterexample, and `O(N * M)` exactness.
* `costND`, `kernelND`, `fastMulVecND`, `mulCountND`, `addCountND`: general `d`-dimensional
  tensor-product factorization, mode-by-mode fast matvec, and `O(d * ∏ α, n α)` complexity.

## Source correspondence

* Equations (3.1)--(3.3) of `FINOM.tex`: `kernel2D_block_entry`, `kernel2DBlock_eq_smul`,
  `kernel2D_eq_kronecker`.
* Equations (3.4)--(3.5) and Algorithm 2 (`alg:2D-FINOM`) of `FINOM.tex`:
  `fastMulVec2D_eq_mulVec`, `fastMulVec2DTranspose_eq_mulVec`, `finomStep2D`, `finom2D`,
  `finom2D_eq_sinkhorn2D`, `finom2D_marginal_postcondition`, `mulCount2D_sq_lt`, `addCount2D_sq_le`.
* Remark 3.1 (`rem:2d-log-stab`) and Appendix A (`app:2d-log-stab`, Equations (A.1)--(A.2)) of
  `FINOM.tex`: `stabilizedKernel2D`, `exists_stabilizedKernel2D_not_kronecker`,
  `stabFastMulVec2D_eq_mulVec`, `stabFastMulVec2DTranspose_eq_mulVec`.
* Remark 3.2 of `FINOM.tex`: `kernelND_apply_eq_prod`, `fastMulVecND_eq_mulVec`,
  `mulCountND_sq_le`, `addCountND_sq_le`.
-/

@[expose] public section

open Finset
open scoped Matrix Kronecker

namespace Papers.arxiv_2605_26659

/-! ### 1. 2D Non-Uniform Meshes, Cost, and Kronecker Factorization -/

section Kernel2D

/-- Unstack a column-major vector `v : Fin M × Fin N → ℝ` back into an `N × M` matrix. -/
def unvec2D {N M : ℕ} (v : Fin M × Fin N → ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun k i ↦ v (i, k)

/-- Definitional formula for `unvec2D`. -/
theorem unvec2D_def {N M : ℕ} (v : Fin M × Fin N → ℝ) :
    unvec2D v = Matrix.of fun k i ↦ v (i, k) := rfl

/-- Entrywise evaluation of `unvec2D`. -/
@[simp] theorem unvec2D_apply {N M : ℕ} (v : Fin M × Fin N → ℝ) (k : Fin N) (i : Fin M) :
    unvec2D v k i = v (i, k) := rfl

/-- Unstacking `A.vec` recovers `A`. -/
@[simp] theorem unvec2D_vec {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : unvec2D A.vec = A := rfl

/-- Vectorizing `unvec2D v` recovers `v`. -/
@[simp] theorem vec_unvec2D {N M : ℕ} (v : Fin M × Fin N → ℝ) : (unvec2D v).vec = v := rfl

variable {N₁ N₂ M₁ M₂ : ℕ}
variable (x₁ : Fin N₁ → ℝ) (x₂ : Fin N₂ → ℝ) (y₁ : Fin M₁ → ℝ) (y₂ : Fin M₂ → ℝ) (ε : ℝ)

/-- The 2D `ℓ₁` cost matrix on column-major Cartesian product meshes. -/
noncomputable def cost2D : Matrix (Fin M₁ × Fin N₁) (Fin M₂ × Fin N₂) ℝ :=
  Matrix.of fun ik jl ↦ |x₁ ik.2 - x₂ jl.2| + |y₁ ik.1 - y₂ jl.1|

/-- Definitional formula for `cost2D`. -/
theorem cost2D_def :
    cost2D x₁ x₂ y₁ y₂ = Matrix.of fun ik jl ↦ |x₁ ik.2 - x₂ jl.2| + |y₁ ik.1 - y₂ jl.1| := rfl

/-- Entrywise evaluation of `cost2D`. -/
@[simp] theorem cost2D_apply (ik : Fin M₁ × Fin N₁) (jl : Fin M₂ × Fin N₂) :
    cost2D x₁ x₂ y₁ y₂ ik jl = |x₁ ik.2 - x₂ jl.2| + |y₁ ik.1 - y₂ jl.1| := rfl

/-- Every entry of `cost2D` is nonnegative. -/
theorem cost2D_nonneg (ik : Fin M₁ × Fin N₁) (jl : Fin M₂ × Fin N₂) :
    0 ≤ cost2D x₁ x₂ y₁ y₂ ik jl := add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- The 2D entropic `W₁` kernel matrix on column-major Cartesian product meshes. -/
noncomputable def kernel2D : Matrix (Fin M₁ × Fin N₁) (Fin M₂ × Fin N₂) ℝ :=
  Matrix.of fun ik jl ↦ Real.exp (-cost2D x₁ x₂ y₁ y₂ ik jl / ε)

/-- Definitional formula for `kernel2D`. -/
theorem kernel2D_def :
    kernel2D x₁ x₂ y₁ y₂ ε = Matrix.of fun ik jl ↦ Real.exp (-cost2D x₁ x₂ y₁ y₂ ik jl / ε) :=
  rfl

/-- Entrywise evaluation of `kernel2D`. -/
@[simp] theorem kernel2D_apply (ik : Fin M₁ × Fin N₁) (jl : Fin M₂ × Fin N₂) :
    kernel2D x₁ x₂ y₁ y₂ ε ik jl =
      Real.exp (-(|x₁ ik.2 - x₂ jl.2| + |y₁ ik.1 - y₂ jl.1|) / ε) := rfl

/-- Every entry of `kernel2D` is strictly positive. -/
theorem kernel2D_pos (ik : Fin M₁ × Fin N₁) (jl : Fin M₂ × Fin N₂) :
    0 < kernel2D x₁ x₂ y₁ y₂ ε ik jl := Real.exp_pos _

/-- Transposing `kernel2D` swaps source and target meshes in both coordinates. -/
@[simp] theorem kernel2D_transpose : (kernel2D x₁ x₂ y₁ y₂ ε)ᵀ = kernel2D x₂ x₁ y₂ y₁ ε := by
  ext jl ik; simp [abs_sub_comm]

/-- The `(i, j)`-th `N₁ × N₂` block `K_{[i, j]}` of the 2D kernel matrix. -/
noncomputable def kernel2DBlock (i : Fin M₁) (j : Fin M₂) : Matrix (Fin N₁) (Fin N₂) ℝ :=
  Matrix.of fun k l ↦ kernel2D x₁ x₂ y₁ y₂ ε (i, k) (j, l)

/-- Definitional formula for `kernel2DBlock`. -/
theorem kernel2DBlock_def (i : Fin M₁) (j : Fin M₂) :
    kernel2DBlock x₁ x₂ y₁ y₂ ε i j = Matrix.of fun k l ↦ kernel2D x₁ x₂ y₁ y₂ ε (i, k) (j, l) :=
  rfl

/-- Entrywise evaluation of `kernel2DBlock`. -/
@[simp] theorem kernel2DBlock_apply (i : Fin M₁) (j : Fin M₂) (k : Fin N₁) (l : Fin N₂) :
    kernel2DBlock x₁ x₂ y₁ y₂ ε i j k l = kernel2D x₁ x₂ y₁ y₂ ε (i, k) (j, l) := rfl

/-- Entrywise factorization inside each block: `(K_{[i, j]})_{kl} = (K_x)_{kl} * (K_y)_{ij}`. -/
theorem kernel2D_block_entry (i : Fin M₁) (j : Fin M₂) (k : Fin N₁) (l : Fin N₂) :
    kernel2DBlock x₁ x₂ y₁ y₂ ε i j k l = kernel1D x₁ x₂ ε k l * kernel1D y₁ y₂ ε i j := by
  simp only [kernel2DBlock_apply, kernel2D_apply, kernel1D_apply, ← Real.exp_add]; congr 1; ring

/-- Each `N₁ × N₂` block is a scalar multiple of `K_x`: `K_{[i, j]} = (K_y)_{ij} • K_x`. -/
theorem kernel2DBlock_eq_smul (i : Fin M₁) (j : Fin M₂) :
    kernel2DBlock x₁ x₂ y₁ y₂ ε i j = kernel1D y₁ y₂ ε i j • kernel1D x₁ x₂ ε := by
  ext k l; rw [kernel2D_block_entry, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Flattened `(M₁ * N₁) × (M₂ * N₂)` view of `kernel2D` via column-major `finProdFinEquiv`. -/
noncomputable def kernel2DFlat : Matrix (Fin (M₁ * N₁)) (Fin (M₂ * N₂)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (kernel2D x₁ x₂ y₁ y₂ ε)

/-- Definitional formula for `kernel2DFlat`. -/
theorem kernel2DFlat_def : kernel2DFlat x₁ x₂ y₁ y₂ ε =
    Matrix.reindex finProdFinEquiv finProdFinEquiv (kernel2D x₁ x₂ y₁ y₂ ε) := rfl

/-- Column-major flattened entry identity. -/
theorem kernel2DFlat_apply (i : Fin M₁) (k : Fin N₁) (j : Fin M₂) (l : Fin N₂) :
    kernel2DFlat x₁ x₂ y₁ y₂ ε (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) =
      kernel1D y₁ y₂ ε i j * kernel1D x₁ x₂ ε k l := by
  rw [kernel2DFlat_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, ← kernel2DBlock_apply, kernel2D_block_entry, mul_comm]

/-- Kronecker product factorization of the 2D kernel matrix: `K = K_y ⊗ₖ K_x`. -/
theorem kernel2D_eq_kronecker :
    kernel2D x₁ x₂ y₁ y₂ ε = kernel1D y₁ y₂ ε ⊗ₖ kernel1D x₁ x₂ ε := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [kernel2D_apply, Matrix.kronecker_apply, kernel1D_apply, ← Real.exp_add]; congr 1; ring

/-- Matrix-vector product formula for `K`: `K *ᵥ Ψ.vec = ((K_x * Ψ) * K_yᵀ).vec`. -/
theorem kernel2D_mulVec_vec (Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) :
    kernel2D x₁ x₂ y₁ y₂ ε *ᵥ Ψ.vec = ((kernel1D x₁ x₂ ε * Ψ) * (kernel1D y₁ y₂ ε)ᵀ).vec := by
  rw [kernel2D_eq_kronecker, Matrix.kronecker_mulVec_vec]

/-- Transposed matrix-vector product formula for `K`: `Kᵀ *ᵥ Φ.vec = ((K_xᵀ * Φ) * K_y).vec`. -/
theorem kernel2D_transpose_mulVec_vec (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) :
    (kernel2D x₁ x₂ y₁ y₂ ε)ᵀ *ᵥ Φ.vec =
      (((kernel1D x₁ x₂ ε)ᵀ * Φ) * kernel1D y₁ y₂ ε).vec := by
  rw [kernel2D_transpose, kernel2D_mulVec_vec, kernel1D_transpose, kernel1D_transpose]

end Kernel2D

/-! ### 2. 2D Fast Matrix-Vector Multiplication and Linear Complexity -/

section FastMatVec2D
section Defs
variable {N₁ N₂ M₁ M₂ : ℕ}
variable (x₁ : Fin N₁ → ℝ) (x₂ : Fin N₂ → ℝ) (y₁ : Fin M₁ → ℝ) (y₂ : Fin M₂ → ℝ) (ε : ℝ)

/-- Fast 2D matrix multiplication `Ψ ↦ (K_x * Ψ) * K_yᵀ` via successive 1D fast matvecs. -/
noncomputable def fastMatMul2D [NeZero N₂] [NeZero M₂] (Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) :
    Matrix (Fin N₁) (Fin M₁) ℝ :=
  let S : Matrix (Fin N₁) (Fin M₂) ℝ :=
    Matrix.of fun k j ↦ fastMulVec1D x₁ x₂ ε (fun l ↦ Ψ l j) k
  Matrix.of fun k i ↦ fastMulVec1D y₁ y₂ ε (fun j ↦ S k j) i

/-- Definitional formula for `fastMatMul2D`. -/
theorem fastMatMul2D_def [NeZero N₂] [NeZero M₂] (Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) :
    fastMatMul2D x₁ x₂ y₁ y₂ ε Ψ =
      let S : Matrix (Fin N₁) (Fin M₂) ℝ :=
        Matrix.of fun k j ↦ fastMulVec1D x₁ x₂ ε (fun l ↦ Ψ l j) k
      Matrix.of fun k i ↦ fastMulVec1D y₁ y₂ ε (fun j ↦ S k j) i := rfl

/-- Vectorized fast 2D matrix-vector product `(fastMatMul2D x₁ x₂ y₁ y₂ ε Ψ).vec`. -/
noncomputable def fastMulVec2D [NeZero N₂] [NeZero M₂] (Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) :
    Fin M₁ × Fin N₁ → ℝ := (fastMatMul2D x₁ x₂ y₁ y₂ ε Ψ).vec

/-- Definitional formula for `fastMulVec2D`. -/
theorem fastMulVec2D_def [NeZero N₂] [NeZero M₂] (Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) :
    fastMulVec2D x₁ x₂ y₁ y₂ ε Ψ = (fastMatMul2D x₁ x₂ y₁ y₂ ε Ψ).vec := rfl

/-- Fast transposed 2D matrix multiplication `Φ ↦ (K_xᵀ * Φ) * K_y` via 1D fast matvecs. -/
noncomputable def fastMatMul2DTranspose [NeZero N₁] [NeZero M₁] (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) :
    Matrix (Fin N₂) (Fin M₂) ℝ := fastMatMul2D x₂ x₁ y₂ y₁ ε Φ

/-- Definitional formula for `fastMatMul2DTranspose`. -/
theorem fastMatMul2DTranspose_def [NeZero N₁] [NeZero M₁] (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) :
    fastMatMul2DTranspose x₁ x₂ y₁ y₂ ε Φ = fastMatMul2D x₂ x₁ y₂ y₁ ε Φ := rfl

/-- Vectorized fast transposed 2D matrix-vector product. -/
noncomputable def fastMulVec2DTranspose [NeZero N₁] [NeZero M₁] (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) :
    Fin M₂ × Fin N₂ → ℝ := (fastMatMul2DTranspose x₁ x₂ y₁ y₂ ε Φ).vec

/-- Definitional formula for `fastMulVec2DTranspose`. -/
theorem fastMulVec2DTranspose_def [NeZero N₁] [NeZero M₁] (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) :
    fastMulVec2DTranspose x₁ x₂ y₁ y₂ ε Φ = (fastMatMul2DTranspose x₁ x₂ y₁ y₂ ε Φ).vec := rfl

/-- Exact multiplication count for `fastMatMul2D`. -/
noncomputable def mulCount2D : ℕ := M₂ * totalMulCount1D x₁ x₂ + N₁ * totalMulCount1D y₁ y₂

/-- Definitional formula for `mulCount2D`. -/
theorem mulCount2D_def :
    mulCount2D x₁ x₂ y₁ y₂ = M₂ * totalMulCount1D x₁ x₂ + N₁ * totalMulCount1D y₁ y₂ := rfl

/-- Exact addition count for `fastMatMul2D`. -/
noncomputable def addCount2D : ℕ := M₂ * totalAddCount1D x₁ x₂ + N₁ * totalAddCount1D y₁ y₂

/-- Definitional formula for `addCount2D`. -/
theorem addCount2D_def :
    addCount2D x₁ x₂ y₁ y₂ = M₂ * totalAddCount1D x₁ x₂ + N₁ * totalAddCount1D y₁ y₂ := rfl

/-- Exact multiplication count for `fastMatMul2DTranspose`. -/
noncomputable def mulCount2DTranspose : ℕ := mulCount2D x₂ x₁ y₂ y₁

/-- Exact addition count for `fastMatMul2DTranspose`. -/
noncomputable def addCount2DTranspose : ℕ := addCount2D x₂ x₁ y₂ y₁

/-- Total multiplicative and divisive operations per full 2D FINOM iteration. -/
noncomputable def iterMulDivCount2D : ℕ :=
  mulCount2DTranspose x₁ x₂ y₁ y₂ + mulCount2D x₁ x₂ y₁ y₂ + N₂ * M₂ + N₁ * M₁
end Defs

variable {N₁ N₂ M₁ M₂ : ℕ}

/-- Exactness of `fastMatMul2D`: `fastMatMul2D x₁ x₂ y₁ y₂ ε Ψ = (K_x * Ψ) * K_yᵀ`. -/
theorem fastMatMul2D_eq [NeZero N₂] [NeZero M₂] {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ}
    {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ} (hx₁ : Monotone x₁) (hx₂ : StrictMono x₂)
    (hy₁ : Monotone y₁) (hy₂ : StrictMono y₂) (ε : ℝ) (Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) :
    fastMatMul2D x₁ x₂ y₁ y₂ ε Ψ = (kernel1D x₁ x₂ ε * Ψ) * (kernel1D y₁ y₂ ε)ᵀ := by
  ext k i; rw [fastMatMul2D_def]; simp only [Matrix.of_apply]
  have hS : (fun j ↦ fastMulVec1D x₁ x₂ ε (fun l ↦ Ψ l j) k) =
      fun j ↦ (kernel1D x₁ x₂ ε * Ψ) k j := funext fun j ↦ by
    rw [fastMulVec1D_eq_mulVec hx₁ hx₂ ε, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hS, fastMulVec1D_eq_mulVec hy₁ hy₂ ε, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_apply, mul_comm]

/-- Exactness of `fastMulVec2D`: `fastMulVec2D x₁ x₂ y₁ y₂ ε Ψ = kernel2D *ᵥ Ψ.vec`. -/
theorem fastMulVec2D_eq_mulVec [NeZero N₂] [NeZero M₂] {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ}
    {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ} (hx₁ : Monotone x₁) (hx₂ : StrictMono x₂)
    (hy₁ : Monotone y₁) (hy₂ : StrictMono y₂) (ε : ℝ) (Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) :
    fastMulVec2D x₁ x₂ y₁ y₂ ε Ψ = kernel2D x₁ x₂ y₁ y₂ ε *ᵥ Ψ.vec := by
  rw [fastMulVec2D_def, fastMatMul2D_eq hx₁ hx₂ hy₁ hy₂ ε Ψ, kernel2D_mulVec_vec]

/-- Exactness of `fastMulVec2D` on an unstacked vector `ψ : Fin M₂ × Fin N₂ → ℝ`. -/
theorem fastMulVec2D_unvec2D_eq_mulVec [NeZero N₂] [NeZero M₂] {x₁ : Fin N₁ → ℝ}
    {x₂ : Fin N₂ → ℝ} {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ} (hx₁ : Monotone x₁)
    (hx₂ : StrictMono x₂) (hy₁ : Monotone y₁) (hy₂ : StrictMono y₂) (ε : ℝ)
    (ψ : Fin M₂ × Fin N₂ → ℝ) :
    fastMulVec2D x₁ x₂ y₁ y₂ ε (unvec2D ψ) = kernel2D x₁ x₂ y₁ y₂ ε *ᵥ ψ := by
  rw [fastMulVec2D_eq_mulVec hx₁ hx₂ hy₁ hy₂ ε, vec_unvec2D]

/-- Exactness of `fastMatMul2DTranspose`:
`fastMatMul2DTranspose x₁ x₂ y₁ y₂ ε Φ = (K_xᵀ * Φ) * K_y`. -/
theorem fastMatMul2DTranspose_eq [NeZero N₁] [NeZero M₁] {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ}
    {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ} (hx₁ : StrictMono x₁) (hx₂ : Monotone x₂)
    (hy₁ : StrictMono y₁) (hy₂ : Monotone y₂) (ε : ℝ) (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) :
    fastMatMul2DTranspose x₁ x₂ y₁ y₂ ε Φ = ((kernel1D x₁ x₂ ε)ᵀ * Φ) * kernel1D y₁ y₂ ε := by
  rw [fastMatMul2DTranspose_def, fastMatMul2D_eq hx₂ hx₁ hy₂ hy₁ ε Φ,
    kernel1D_transpose, kernel1D_transpose]

/-- Exactness of `fastMulVec2DTranspose`:
`fastMulVec2DTranspose x₁ x₂ y₁ y₂ ε Φ = (kernel2D x₁ x₂ y₁ y₂ ε)ᵀ *ᵥ Φ.vec`. -/
theorem fastMulVec2DTranspose_eq_mulVec [NeZero N₁] [NeZero M₁] {x₁ : Fin N₁ → ℝ}
    {x₂ : Fin N₂ → ℝ} {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ} (hx₁ : StrictMono x₁)
    (hx₂ : Monotone x₂) (hy₁ : StrictMono y₁) (hy₂ : Monotone y₂) (ε : ℝ)
    (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) :
    fastMulVec2DTranspose x₁ x₂ y₁ y₂ ε Φ = (kernel2D x₁ x₂ y₁ y₂ ε)ᵀ *ᵥ Φ.vec := by
  rw [fastMulVec2DTranspose_def, fastMatMul2DTranspose_eq hx₁ hx₂ hy₁ hy₂ ε Φ,
    kernel2D_transpose_mulVec_vec]

/-- Exactness of `fastMulVec2DTranspose` on an unstacked vector `φ : Fin M₁ × Fin N₁ → ℝ`. -/
theorem fastMulVec2DTranspose_unvec2D_eq_mulVec [NeZero N₁] [NeZero M₁] {x₁ : Fin N₁ → ℝ}
    {x₂ : Fin N₂ → ℝ} {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ} (hx₁ : StrictMono x₁)
    (hx₂ : Monotone x₂) (hy₁ : StrictMono y₁) (hy₂ : Monotone y₂) (ε : ℝ)
    (φ : Fin M₁ × Fin N₁ → ℝ) :
    fastMulVec2DTranspose x₁ x₂ y₁ y₂ ε (unvec2D φ) = (kernel2D x₁ x₂ y₁ y₂ ε)ᵀ *ᵥ φ := by
  rw [fastMulVec2DTranspose_eq_mulVec hx₁ hx₂ hy₁ hy₂ ε, vec_unvec2D]

/-- Linear multiplication complexity bound for rectangular 2D `fastMatMul2D`. -/
theorem mulCount2D_lt_rect [NeZero N₁] [NeZero M₁] [NeZero M₂] {x₁ : Fin N₁ → ℝ}
    {x₂ : Fin N₂ → ℝ} {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ} (hx₁ : Monotone x₁)
    (hy₁ : Monotone y₁) :
    mulCount2D x₁ x₂ y₁ y₂ < 2 * (M₂ * N₁ + M₂ * N₂ + N₁ * M₁ + N₁ * M₂) := by
  have h1 := Nat.mul_lt_mul_of_pos_left (totalMulCount1D_lt (y := x₂) hx₁) (NeZero.pos M₂)
  have h2 := Nat.mul_lt_mul_of_pos_left (totalMulCount1D_lt (y := y₂) hy₁) (NeZero.pos N₁)
  have h3 : M₂ * (2 * N₁ + 2 * N₂) + N₁ * (2 * M₁ + 2 * M₂) =
      2 * (M₂ * N₁ + M₂ * N₂ + N₁ * M₁ + N₁ * M₂) := by ring
  rw [mulCount2D_def]; omega

/-- Linear multiplication complexity bound on `N × M` meshes: `mulCount2D < 8 * (N * M)`. -/
theorem mulCount2D_sq_lt {N M : ℕ} [NeZero N] [NeZero M] {x₁ x₂ : Fin N → ℝ}
    {y₁ y₂ : Fin M → ℝ} (hx₁ : Monotone x₁) (hy₁ : Monotone y₁) :
    mulCount2D x₁ x₂ y₁ y₂ < 8 * (N * M) := by
  have h := mulCount2D_lt_rect (x₂ := x₂) (y₂ := y₂) hx₁ hy₁
  have : M * N = N * M := by ring
  omega

/-- Linear multiplication complexity bound for transposed 2D matvec on `N × M` meshes. -/
theorem mulCount2DTranspose_sq_lt {N M : ℕ} [NeZero N] [NeZero M] {x₁ x₂ : Fin N → ℝ}
    {y₁ y₂ : Fin M → ℝ} (hx₂ : Monotone x₂) (hy₂ : Monotone y₂) :
    mulCount2DTranspose x₁ x₂ y₁ y₂ < 8 * (N * M) := mulCount2D_sq_lt hx₂ hy₂

/-- Linear addition complexity bound for rectangular 2D `fastMatMul2D`. -/
theorem addCount2D_le_rect {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ} {y₁ : Fin M₁ → ℝ}
    {y₂ : Fin M₂ → ℝ} (hx₁ : Monotone x₁) (hy₁ : Monotone y₁) :
    addCount2D x₁ x₂ y₁ y₂ ≤ M₂ * (N₁ + 2 * N₂) + N₁ * (M₁ + 2 * M₂) := by
  rw [addCount2D_def]; exact Nat.add_le_add (Nat.mul_le_mul_left M₂ (totalAddCount1D_le hx₁))
    (Nat.mul_le_mul_left N₁ (totalAddCount1D_le hy₁))

/-- Linear addition complexity bound on `N × M` meshes: `addCount2D ≤ 6 * (N * M)`. -/
theorem addCount2D_sq_le {N M : ℕ} {x₁ x₂ : Fin N → ℝ} {y₁ y₂ : Fin M → ℝ}
    (hx₁ : Monotone x₁) (hy₁ : Monotone y₁) : addCount2D x₁ x₂ y₁ y₂ ≤ 6 * (N * M) := by
  have hx := Nat.mul_le_mul_left M (totalAddCount1D_sq_le (y := x₂) hx₁)
  have hy := Nat.mul_le_mul_left N (totalAddCount1D_sq_le (y := y₂) hy₁)
  have hc1 : M * (3 * N) = 3 * (N * M) := by ring
  have hc2 : N * (3 * M) = 3 * (N * M) := by ring
  rw [addCount2D_def]; omega

/-- Linear addition complexity bound for transposed 2D matvec on `N × M` meshes. -/
theorem addCount2DTranspose_sq_le {N M : ℕ} {x₁ x₂ : Fin N → ℝ} {y₁ y₂ : Fin M → ℝ}
    (hx₂ : Monotone x₂) (hy₂ : Monotone y₂) :
    addCount2DTranspose x₁ x₂ y₁ y₂ ≤ 6 * (N * M) := addCount2D_sq_le hx₂ hy₂

/-- Linear per-iteration complexity bound on `N × M` meshes: `< 18 * (N * M)`. -/
theorem iterMulDivCount2D_sq_lt {N M : ℕ} [NeZero N] [NeZero M] {x₁ x₂ : Fin N → ℝ}
    {y₁ y₂ : Fin M → ℝ} (hx₁ : Monotone x₁) (hx₂ : Monotone x₂) (hy₁ : Monotone y₁)
    (hy₂ : Monotone y₂) : iterMulDivCount2D x₁ x₂ y₁ y₂ < 18 * (N * M) := by
  have ht := mulCount2DTranspose_sq_lt (x₁ := x₁) (y₁ := y₁) hx₂ hy₂
  have hf := mulCount2D_sq_lt (x₂ := x₂) (y₂ := y₂) hx₁ hy₁; rw [iterMulDivCount2D]; omega

end FastMatVec2D

/-! ### 3. 2D FINOM Algorithm and Equivalence with Standard Sinkhorn -/

section Algorithm2D

/-- `ℓ₁` vector norm `∑ a, |w a|` on a finite index type. -/
def l1Norm {α : Type*} [Fintype α] (w : α → ℝ) : ℝ := ∑ a, |w a|

/-- Definitional formula for `l1Norm`. -/
theorem l1Norm_def {α : Type*} [Fintype α] (w : α → ℝ) : l1Norm w = ∑ a, |w a| := rfl

/-- Standard Sinkhorn column-marginal error `‖diag(ψ) * Kᵀ *ᵥ φ - b‖₁`. -/
noncomputable def stdMarginalError {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) (b : κ → ℝ) (φ : ι → ℝ) (ψ : κ → ℝ) : ℝ :=
  l1Norm fun j ↦ ψ j * (Kᵀ *ᵥ φ) j - b j

/-- Definitional formula for `stdMarginalError`. -/
theorem stdMarginalError_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) (b : κ → ℝ) (φ : ι → ℝ) (ψ : κ → ℝ) :
    stdMarginalError K b φ ψ = l1Norm fun j ↦ ψ j * (Kᵀ *ᵥ φ) j - b j := rfl

/-- `stdMarginalError` equals the `ℓ₁` error between column sums of `diag(φ) * K * diag(ψ)`
and the target marginal `b`. -/
theorem stdMarginalError_eq_colSum_l1 {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (K : Matrix ι κ ℝ) (b : κ → ℝ) (φ : ι → ℝ) (ψ : κ → ℝ) :
    stdMarginalError K b φ ψ =
      l1Norm fun j ↦ (∑ i, (Matrix.diagonal φ * K * Matrix.diagonal ψ) i j) - b j := by
  rw [stdMarginalError_def, l1Norm_def, l1Norm_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : ∑ i, (Matrix.diagonal φ * K * Matrix.diagonal ψ) i j = ψ j * (Kᵀ *ᵥ φ) j := by
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcol]

/-- Uniform initial scaling matrix `(1 / (N * M)) • 1_{N × M}` for 2D FINOM. -/
noncomputable def initScaling2D (N M : ℕ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun _ _ ↦ 1 / ((N : ℝ) * (M : ℝ))

/-- Every entry of `initScaling2D N M` is strictly positive when `N ≠ 0` and `M ≠ 0`. -/
theorem initScaling2D_pos {N M : ℕ} [NeZero N] [NeZero M] (k : Fin N) (i : Fin M) :
    0 < initScaling2D N M k i :=
  one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) (Nat.cast_pos.mpr (NeZero.pos M)))

/-- Standard Sinkhorn `while` loop on an arbitrary finite kernel `K : Matrix ι κ ℝ`. -/
noncomputable def stdSinkhornWhile {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (tol : ℝ) :
    ℕ → (ι → ℝ) × (κ → ℝ) → (ι → ℝ) × (κ → ℝ)
  | 0, state => state
  | rem + 1, state =>
      if tol < stdMarginalError K b state.1 state.2 then
        stdSinkhornWhile K a b tol rem (K.sinkhornStep a b state.1, Kᵀ.sinkhornUpdate b state.1)
      else state

variable {N₁ N₂ M₁ M₂ : ℕ}

/-- 2D FINOM column-marginal error computed via `fastMulVec2DTranspose`. -/
noncomputable def marginalError2D [NeZero N₁] [NeZero M₁] (x₁ : Fin N₁ → ℝ) (x₂ : Fin N₂ → ℝ)
    (y₁ : Fin M₁ → ℝ) (y₂ : Fin M₂ → ℝ) (ε : ℝ) (v : Matrix (Fin N₂) (Fin M₂) ℝ)
    (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) (Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) : ℝ :=
  l1Norm fun jl ↦ Ψ.vec jl * fastMulVec2DTranspose x₁ x₂ y₁ y₂ ε Φ jl - v.vec jl

/-- `marginalError2D` matches `stdMarginalError` for `kernel2D`. -/
theorem marginalError2D_eq_std [NeZero N₁] [NeZero M₁] {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ}
    {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ} (hx₁ : StrictMono x₁) (hx₂ : Monotone x₂)
    (hy₁ : StrictMono y₁) (hy₂ : Monotone y₂) (ε : ℝ) (v : Matrix (Fin N₂) (Fin M₂) ℝ)
    (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) (Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) :
    marginalError2D x₁ x₂ y₁ y₂ ε v Φ Ψ =
      stdMarginalError (kernel2D x₁ x₂ y₁ y₂ ε) v.vec Φ.vec Ψ.vec := by
  rw [marginalError2D, stdMarginalError_def, fastMulVec2DTranspose_eq_mulVec hx₁ hx₂ hy₁ hy₂ ε Φ]

/-- One full iteration of 2D FINOM updating `(Φ, Ψ)` from `Φ` via decoupled 1D fast matvecs. -/
noncomputable def finomStep2D [NeZero N₁] [NeZero N₂] [NeZero M₁] [NeZero M₂] (x₁ : Fin N₁ → ℝ)
    (x₂ : Fin N₂ → ℝ) (y₁ : Fin M₁ → ℝ) (y₂ : Fin M₂ → ℝ) (ε : ℝ)
    (u : Matrix (Fin N₁) (Fin M₁) ℝ) (v : Matrix (Fin N₂) (Fin M₂) ℝ)
    (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) :
    Matrix (Fin N₁) (Fin M₁) ℝ × Matrix (Fin N₂) (Fin M₂) ℝ :=
  let T₁ := fastMatMul2DTranspose x₁ x₂ y₁ y₂ ε Φ
  let Ψ' := Matrix.of fun l j ↦ v l j / T₁ l j
  let T₂ := fastMatMul2D x₁ x₂ y₁ y₂ ε Ψ'
  (Matrix.of fun k i ↦ u k i / T₂ k i, Ψ')

/-- Definitional formula for `finomStep2D`. -/
theorem finomStep2D_def [NeZero N₁] [NeZero N₂] [NeZero M₁] [NeZero M₂] (x₁ : Fin N₁ → ℝ)
    (x₂ : Fin N₂ → ℝ) (y₁ : Fin M₁ → ℝ) (y₂ : Fin M₂ → ℝ) (ε : ℝ)
    (u : Matrix (Fin N₁) (Fin M₁) ℝ) (v : Matrix (Fin N₂) (Fin M₂) ℝ)
    (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) : finomStep2D x₁ x₂ y₁ y₂ ε u v Φ =
      let T₁ := fastMatMul2DTranspose x₁ x₂ y₁ y₂ ε Φ
      let Ψ' := Matrix.of fun l j ↦ v l j / T₁ l j
      let T₂ := fastMatMul2D x₁ x₂ y₁ y₂ ε Ψ'
      (Matrix.of fun k i ↦ u k i / T₂ k i, Ψ') := rfl

/-- Exact agreement between `finomStep2D` and `Matrix.sinkhornStep` / `Matrix.sinkhornUpdate`. -/
theorem finomStep2D_vec_eq [NeZero N₁] [NeZero N₂] [NeZero M₁] [NeZero M₂] {x₁ : Fin N₁ → ℝ}
    {x₂ : Fin N₂ → ℝ} {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ} (hx₁ : StrictMono x₁)
    (hx₂ : StrictMono x₂) (hy₁ : StrictMono y₁) (hy₂ : StrictMono y₂) (ε : ℝ)
    (u : Matrix (Fin N₁) (Fin M₁) ℝ) (v : Matrix (Fin N₂) (Fin M₂) ℝ)
    (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) :
    let K := kernel2D x₁ x₂ y₁ y₂ ε
    let res := finomStep2D x₁ x₂ y₁ y₂ ε u v Φ
    res.1.vec = K.sinkhornStep u.vec v.vec Φ.vec ∧
      res.2.vec = Kᵀ.sinkhornUpdate v.vec Φ.vec := by
  dsimp only
  have hΨ : (finomStep2D x₁ x₂ y₁ y₂ ε u v Φ).2.vec =
      (kernel2D x₁ x₂ y₁ y₂ ε)ᵀ.sinkhornUpdate v.vec Φ.vec := by
    ext ⟨j, l⟩; rw [Matrix.sinkhornUpdate_apply]
    have h1 : (finomStep2D x₁ x₂ y₁ y₂ ε u v Φ).2.vec (j, l) =
        v.vec (j, l) / fastMulVec2DTranspose x₁ x₂ y₁ y₂ ε Φ (j, l) := rfl
    rw [h1, fastMulVec2DTranspose_eq_mulVec hx₁ hx₂.monotone hy₁ hy₂.monotone ε Φ]
  refine ⟨?_, hΨ⟩
  ext ⟨i, k⟩; rw [Matrix.sinkhornStep_def, Matrix.sinkhornUpdate_apply]
  have h2 : (finomStep2D x₁ x₂ y₁ y₂ ε u v Φ).1.vec (i, k) =
      u.vec (i, k) / fastMulVec2D x₁ x₂ y₁ y₂ ε (finomStep2D x₁ x₂ y₁ y₂ ε u v Φ).2 (i, k) := rfl
  rw [h2, fastMulVec2D_eq_mulVec hx₁.monotone hx₂ hy₁.monotone hy₂ ε, hΨ]

/-- Positivity preservation for `finomStep2D` when `u, v, Φ > 0`. -/
theorem finomStep2D_pos [NeZero N₁] [NeZero N₂] [NeZero M₁] [NeZero M₂] {x₁ : Fin N₁ → ℝ}
    {x₂ : Fin N₂ → ℝ} {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ} (hx₁ : StrictMono x₁)
    (hx₂ : StrictMono x₂) (hy₁ : StrictMono y₁) (hy₂ : StrictMono y₂) (ε : ℝ)
    {u : Matrix (Fin N₁) (Fin M₁) ℝ} {v : Matrix (Fin N₂) (Fin M₂) ℝ}
    {Φ : Matrix (Fin N₁) (Fin M₁) ℝ} (hu : ∀ k i, 0 < u k i) (hv : ∀ l j, 0 < v l j)
    (hΦ : ∀ k i, 0 < Φ k i) :
    (∀ k i, 0 < (finomStep2D x₁ x₂ y₁ y₂ ε u v Φ).1 k i) ∧
      (∀ l j, 0 < (finomStep2D x₁ x₂ y₁ y₂ ε u v Φ).2 l j) := by
  obtain ⟨h1, h2⟩ := finomStep2D_vec_eq hx₁ hx₂ hy₁ hy₂ ε u v Φ
  have : Nonempty (Fin M₁ × Fin N₁) := ⟨(0, 0)⟩
  have : Nonempty (Fin M₂ × Fin N₂) := ⟨(0, 0)⟩
  refine ⟨fun k i ↦ ?_, fun l j ↦ ?_⟩
  · change 0 < (finomStep2D x₁ x₂ y₁ y₂ ε u v Φ).1.vec (i, k); rw [h1]
    exact Matrix.sinkhornStep_pos (kernel2D_pos x₁ x₂ y₁ y₂ ε)
      (fun ik : Fin M₁ × Fin N₁ ↦ hu ik.2 ik.1) (fun jl : Fin M₂ × Fin N₂ ↦ hv jl.2 jl.1)
      (fun ik : Fin M₁ × Fin N₁ ↦ hΦ ik.2 ik.1) (i, k)
  · change 0 < (finomStep2D x₁ x₂ y₁ y₂ ε u v Φ).2.vec (j, l); rw [h2]
    exact Matrix.sinkhornUpdate_pos
      (fun jl ik ↦ by simpa using kernel2D_pos x₁ x₂ y₁ y₂ ε ik jl)
      (fun jl : Fin M₂ × Fin N₂ ↦ hv jl.2 jl.1) (fun ik : Fin M₁ × Fin N₁ ↦ hΦ ik.2 ik.1) (j, l)

/-- The diagonal scaling plan after one `finomStep2D` step equals `Matrix.sinkhornPlan`. -/
theorem finomStep2D_plan_eq_sinkhornPlan [NeZero N₁] [NeZero N₂] [NeZero M₁] [NeZero M₂]
    {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ} {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ}
    (hx₁ : StrictMono x₁) (hx₂ : StrictMono x₂) (hy₁ : StrictMono y₁) (hy₂ : StrictMono y₂)
    (ε : ℝ) (u : Matrix (Fin N₁) (Fin M₁) ℝ) (v : Matrix (Fin N₂) (Fin M₂) ℝ)
    (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) :
    let K := kernel2D x₁ x₂ y₁ y₂ ε
    let res := finomStep2D x₁ x₂ y₁ y₂ ε u v Φ
    Matrix.diagonal res.1.vec * K * Matrix.diagonal res.2.vec =
      K.sinkhornPlan u.vec v.vec Φ.vec := by
  dsimp only; obtain ⟨h1, h2⟩ := finomStep2D_vec_eq hx₁ hx₂ hy₁ hy₂ ε u v Φ; ext ik jl
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sinkhornPlan_apply, h1, h2]

/-- Bounded `while` loop for 2D FINOM stopping when `l = itrMax` or `marginalError2D ≤ tol`. -/
noncomputable def finomWhile2D [NeZero N₁] [NeZero N₂] [NeZero M₁] [NeZero M₂] (x₁ : Fin N₁ → ℝ)
    (x₂ : Fin N₂ → ℝ) (y₁ : Fin M₁ → ℝ) (y₂ : Fin M₂ → ℝ) (ε tol : ℝ)
    (u : Matrix (Fin N₁) (Fin M₁) ℝ) (v : Matrix (Fin N₂) (Fin M₂) ℝ) :
    ℕ → Matrix (Fin N₁) (Fin M₁) ℝ × Matrix (Fin N₂) (Fin M₂) ℝ →
      Matrix (Fin N₁) (Fin M₁) ℝ × Matrix (Fin N₂) (Fin M₂) ℝ
  | 0, state => state
  | rem + 1, state =>
      if tol < marginalError2D x₁ x₂ y₁ y₂ ε v state.1 state.2 then
        finomWhile2D x₁ x₂ y₁ y₂ ε tol u v rem (finomStep2D x₁ x₂ y₁ y₂ ε u v state.1)
      else state

/-- State-by-state equivalence between `finomWhile2D` and `stdSinkhornWhile`. -/
theorem finomWhile2D_eq_stdSinkhornWhile [NeZero N₁] [NeZero N₂] [NeZero M₁] [NeZero M₂]
    {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ} {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ}
    (hx₁ : StrictMono x₁) (hx₂ : StrictMono x₂) (hy₁ : StrictMono y₁) (hy₂ : StrictMono y₂)
    (ε tol : ℝ) (u : Matrix (Fin N₁) (Fin M₁) ℝ) (v : Matrix (Fin N₂) (Fin M₂) ℝ)
    (itr : ℕ) (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) (Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) :
    let res := finomWhile2D x₁ x₂ y₁ y₂ ε tol u v itr (Φ, Ψ)
    (res.1.vec, res.2.vec) =
      stdSinkhornWhile (kernel2D x₁ x₂ y₁ y₂ ε) u.vec v.vec tol itr (Φ.vec, Ψ.vec) := by
  induction itr generalizing Φ Ψ with
  | zero => rfl
  | succ rem ih =>
      dsimp only; rw [finomWhile2D, stdSinkhornWhile,
        marginalError2D_eq_std hx₁ hx₂.monotone hy₁ hy₂.monotone ε v Φ Ψ]
      split_ifs with htol
      · obtain ⟨h1, h2⟩ := finomStep2D_vec_eq hx₁ hx₂ hy₁ hy₂ ε u v Φ
        have hih := ih (finomStep2D x₁ x₂ y₁ y₂ ε u v Φ).1
          (finomStep2D x₁ x₂ y₁ y₂ ε u v Φ).2
        rw [h1, h2] at hih; exact hih
      · rfl

/-- Full 2D FINOM returning the transport plan `Γ = diag(φ) * K * diag(ψ)`. -/
noncomputable def finom2D [NeZero N₁] [NeZero N₂] [NeZero M₁] [NeZero M₂] (x₁ : Fin N₁ → ℝ)
    (x₂ : Fin N₂ → ℝ) (y₁ : Fin M₁ → ℝ) (y₂ : Fin M₂ → ℝ) (ε tol : ℝ) (itrMax : ℕ)
    (u : Matrix (Fin N₁) (Fin M₁) ℝ) (v : Matrix (Fin N₂) (Fin M₂) ℝ) :
    Matrix (Fin M₁ × Fin N₁) (Fin M₂ × Fin N₂) ℝ :=
  let st := finomWhile2D x₁ x₂ y₁ y₂ ε tol u v itrMax
    (initScaling2D N₁ M₁, initScaling2D N₂ M₂)
  Matrix.diagonal st.1.vec * kernel2D x₁ x₂ y₁ y₂ ε * Matrix.diagonal st.2.vec

/-- Standard 2D Sinkhorn returning the transport plan from uniform initialization. -/
noncomputable def sinkhorn2D (x₁ : Fin N₁ → ℝ) (x₂ : Fin N₂ → ℝ) (y₁ : Fin M₁ → ℝ)
    (y₂ : Fin M₂ → ℝ) (ε tol : ℝ) (itrMax : ℕ) (u : Matrix (Fin N₁) (Fin M₁) ℝ)
    (v : Matrix (Fin N₂) (Fin M₂) ℝ) : Matrix (Fin M₁ × Fin N₁) (Fin M₂ × Fin N₂) ℝ :=
  let K := kernel2D x₁ x₂ y₁ y₂ ε
  let st := stdSinkhornWhile K u.vec v.vec tol itrMax
    ((initScaling2D N₁ M₁).vec, (initScaling2D N₂ M₂).vec)
  Matrix.diagonal st.1 * K * Matrix.diagonal st.2

/-- **Exact equivalence of 2D FINOM and standard 2D Sinkhorn**: both algorithms return the exact
same entropic transport plan `Γ` for any regularization `ε`, tolerance `tol`, and `itrMax`. -/
theorem finom2D_eq_sinkhorn2D [NeZero N₁] [NeZero N₂] [NeZero M₁] [NeZero M₂] {x₁ : Fin N₁ → ℝ}
    {x₂ : Fin N₂ → ℝ} {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ} (hx₁ : StrictMono x₁)
    (hx₂ : StrictMono x₂) (hy₁ : StrictMono y₁) (hy₂ : StrictMono y₂) (ε tol : ℝ) (itrMax : ℕ)
    (u : Matrix (Fin N₁) (Fin M₁) ℝ) (v : Matrix (Fin N₂) (Fin M₂) ℝ) :
    finom2D x₁ x₂ y₁ y₂ ε tol itrMax u v = sinkhorn2D x₁ x₂ y₁ y₂ ε tol itrMax u v := by
  rw [finom2D, sinkhorn2D]
  have hst := finomWhile2D_eq_stdSinkhornWhile hx₁ hx₂ hy₁ hy₂ ε tol u v itrMax
    (initScaling2D N₁ M₁) (initScaling2D N₂ M₂)
  have h1 : (finomWhile2D x₁ x₂ y₁ y₂ ε tol u v itrMax
      (initScaling2D N₁ M₁, initScaling2D N₂ M₂)).1.vec =
      (stdSinkhornWhile (kernel2D x₁ x₂ y₁ y₂ ε) u.vec v.vec tol itrMax
      ((initScaling2D N₁ M₁).vec, (initScaling2D N₂ M₂).vec)).1 := congrArg Prod.fst hst
  have h2 : (finomWhile2D x₁ x₂ y₁ y₂ ε tol u v itrMax
      (initScaling2D N₁ M₁, initScaling2D N₂ M₂)).2.vec =
      (stdSinkhornWhile (kernel2D x₁ x₂ y₁ y₂ ε) u.vec v.vec tol itrMax
      ((initScaling2D N₁ M₁).vec, (initScaling2D N₂ M₂).vec)).2 := congrArg Prod.snd hst
  rw [h1, h2]

/-- Every unconditional 2D FINOM step produces a plan with exact target row marginals `u`. -/
theorem finomStep2D_plan_rowMarginals [NeZero N₁] [NeZero N₂] [NeZero M₁] [NeZero M₂]
    {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ} {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ}
    (hx₁ : StrictMono x₁) (hx₂ : StrictMono x₂) (hy₁ : StrictMono y₁) (hy₂ : StrictMono y₂)
    (ε : ℝ) (u : Matrix (Fin N₁) (Fin M₁) ℝ) {v : Matrix (Fin N₂) (Fin M₂) ℝ}
    (hv : ∀ l j, 0 < v l j) {Φ : Matrix (Fin N₁) (Fin M₁) ℝ} (hΦ : ∀ k i, 0 < Φ k i)
    (ik : Fin M₁ × Fin N₁) :
    let K := kernel2D x₁ x₂ y₁ y₂ ε
    let res := finomStep2D x₁ x₂ y₁ y₂ ε u v Φ
    ∑ jl, (Matrix.diagonal res.1.vec * K * Matrix.diagonal res.2.vec) ik jl = u.vec ik := by
  dsimp only; rw [finomStep2D_plan_eq_sinkhornPlan hx₁ hx₂ hy₁ hy₂ ε u v Φ]
  have : Nonempty (Fin M₂ × Fin N₂) := ⟨(0, 0)⟩
  exact Matrix.sum_sinkhornPlan_apply (kernel2D_pos x₁ x₂ y₁ y₂ ε) u.vec
    (fun jl ↦ hv jl.2 jl.1) (fun ik' ↦ hΦ ik'.2 ik'.1) ik

private theorem finomWhile2D_post_step [NeZero N₁] [NeZero N₂] [NeZero M₁] [NeZero M₂]
    {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ} {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ}
    (hx₁ : StrictMono x₁) (hx₂ : StrictMono x₂) (hy₁ : StrictMono y₁) (hy₂ : StrictMono y₂)
    (ε tol : ℝ) {u : Matrix (Fin N₁) (Fin M₁) ℝ} {v : Matrix (Fin N₂) (Fin M₂) ℝ}
    (hu : ∀ k i, 0 < u k i) (hv : ∀ l j, 0 < v l j) :
    ∀ (itr : ℕ) (Φ₀ : Matrix (Fin N₁) (Fin M₁) ℝ), (∀ k i, 0 < Φ₀ k i) →
      ∃ Φp : Matrix (Fin N₁) (Fin M₁) ℝ, (∀ k i, 0 < Φp k i) ∧
        finomWhile2D x₁ x₂ y₁ y₂ ε tol u v itr (finomStep2D x₁ x₂ y₁ y₂ ε u v Φ₀) =
          finomStep2D x₁ x₂ y₁ y₂ ε u v Φp
  | 0, Φ₀, hΦ₀ => ⟨Φ₀, hΦ₀, rfl⟩
  | rem + 1, Φ₀, hΦ₀ => by
      rw [finomWhile2D]; split_ifs
      · exact finomWhile2D_post_step hx₁ hx₂ hy₁ hy₂ ε tol hu hv rem _
          (finomStep2D_pos hx₁ hx₂ hy₁ hy₂ ε hu hv hΦ₀).1
      · exact ⟨Φ₀, hΦ₀, rfl⟩

/-- Marginal postcondition for 2D FINOM: if `0 < itrMax` and the initial error exceeds `tol`,
`finom2D` returns a plan with exact row sums `u`; if the stopping tolerance holds at exit, its
`ℓ₁` column-marginal error is at most `tol`. -/
theorem finom2D_marginal_postcondition [NeZero N₁] [NeZero N₂] [NeZero M₁] [NeZero M₂]
    {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ} {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ}
    (hx₁ : StrictMono x₁) (hx₂ : StrictMono x₂) (hy₁ : StrictMono y₁) (hy₂ : StrictMono y₂)
    (ε tol : ℝ) {itrMax : ℕ} (hitr : 0 < itrMax) {u : Matrix (Fin N₁) (Fin M₁) ℝ}
    {v : Matrix (Fin N₂) (Fin M₂) ℝ} (hu : ∀ k i, 0 < u k i) (hv : ∀ l j, 0 < v l j)
    (hinit : tol < marginalError2D x₁ x₂ y₁ y₂ ε v (initScaling2D N₁ M₁) (initScaling2D N₂ M₂)) :
    let Γ := finom2D x₁ x₂ y₁ y₂ ε tol itrMax u v
    (∀ ik, ∑ jl, Γ ik jl = u.vec ik) ∧
      ((¬ tol < marginalError2D x₁ x₂ y₁ y₂ ε v
          (finomWhile2D x₁ x₂ y₁ y₂ ε tol u v itrMax
            (initScaling2D N₁ M₁, initScaling2D N₂ M₂)).1
          (finomWhile2D x₁ x₂ y₁ y₂ ε tol u v itrMax
            (initScaling2D N₁ M₁, initScaling2D N₂ M₂)).2) →
        l1Norm (fun jl ↦ (∑ ik, Γ ik jl) - v.vec jl) ≤ tol) := by
  dsimp only; cases itrMax with
  | zero => exact absurd hitr (lt_irrefl 0)
  | succ k =>
      have hstep : finomWhile2D x₁ x₂ y₁ y₂ ε tol u v (k + 1)
          (initScaling2D N₁ M₁, initScaling2D N₂ M₂) = finomWhile2D x₁ x₂ y₁ y₂ ε tol u v k
            (finomStep2D x₁ x₂ y₁ y₂ ε u v (initScaling2D N₁ M₁)) := by
        rw [finomWhile2D, ite_eq_left hinit]
      obtain ⟨Φp, hΦp, hp⟩ := finomWhile2D_post_step hx₁ hx₂ hy₁ hy₂ ε tol hu hv k
        (initScaling2D N₁ M₁) (fun r c ↦ initScaling2D_pos r c)
      refine ⟨fun ik ↦ ?_, fun hstop ↦ ?_⟩
      · rw [finom2D, hstep.trans hp]
        exact finomStep2D_plan_rowMarginals hx₁ hx₂ hy₁ hy₂ ε u hv hΦp ik
      · have hle := not_lt.mp hstop
        rw [marginalError2D_eq_std hx₁ hx₂.monotone hy₁ hy₂.monotone ε v] at hle
        rwa [stdMarginalError_eq_colSum_l1] at hle

/-- Iterated 2D FINOM plan after `n + 1` unconditional steps matches `Matrix.sinkhornPlan`. -/
theorem finomStep2D_iterate_plan_eq [NeZero N₁] [NeZero N₂] [NeZero M₁] [NeZero M₂]
    {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ} {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ}
    (hx₁ : StrictMono x₁) (hx₂ : StrictMono x₂) (hy₁ : StrictMono y₁) (hy₂ : StrictMono y₂)
    (ε : ℝ) (u : Matrix (Fin N₁) (Fin M₁) ℝ) (v : Matrix (Fin N₂) (Fin M₂) ℝ)
    (Φ₀ : Matrix (Fin N₁) (Fin M₁) ℝ) (n : ℕ) :
    let K := kernel2D x₁ x₂ y₁ y₂ ε
    let Φn := (fun Φ ↦ (finomStep2D x₁ x₂ y₁ y₂ ε u v Φ).1)^[n] Φ₀
    let res := finomStep2D x₁ x₂ y₁ y₂ ε u v Φn
    Matrix.diagonal res.1.vec * K * Matrix.diagonal res.2.vec =
      K.sinkhornPlan u.vec v.vec ((K.sinkhornStep u.vec v.vec)^[n] Φ₀.vec) := by
  dsimp only
  have hiter : (((fun Φ ↦ (finomStep2D x₁ x₂ y₁ y₂ ε u v Φ).1)^[n]) Φ₀).vec =
      ((kernel2D x₁ x₂ y₁ y₂ ε).sinkhornStep u.vec v.vec)^[n] Φ₀.vec := by
    induction n with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact (finomStep2D_vec_eq hx₁ hx₂ hy₁ hy₂ ε u v _).1.trans (by rw [ih])
  rw [finomStep2D_plan_eq_sinkhornPlan hx₁ hx₂ hy₁ hy₂ ε u v _, hiter]

/-- Convergence of unstopped 2D FINOM plans to the unique Sinkhorn--Knopp entropic transport
plan `P` with positive marginals `u` and `v` of equal total mass. -/
theorem finomStep2D_iterate_plan_tendsto [NeZero N₁] [NeZero N₂] [NeZero M₁] [NeZero M₂]
    {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ} {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ}
    (hx₁ : StrictMono x₁) (hx₂ : StrictMono x₂) (hy₁ : StrictMono y₁) (hy₂ : StrictMono y₂)
    (ε : ℝ) {u : Matrix (Fin N₁) (Fin M₁) ℝ} {v : Matrix (Fin N₂) (Fin M₂) ℝ}
    (hu : ∀ k i, 0 < u k i) (hv : ∀ l j, 0 < v l j)
    (hmass : ∑ ik, u.vec ik = ∑ jl, v.vec jl) :
    ∃ (P : Matrix (Fin M₁ × Fin N₁) (Fin M₂ × Fin N₂) ℝ)
      (φ : Fin M₁ × Fin N₁ → ℝ) (ψ : Fin M₂ × Fin N₂ → ℝ),
      (∀ ik, 0 < φ ik) ∧ (∀ jl, 0 < ψ jl) ∧
      Matrix.IsDiagonalScaling P (kernel2D x₁ x₂ y₁ y₂ ε) φ ψ ∧
      Matrix.HasMarginals P u.vec v.vec ∧
      Filter.Tendsto (fun n ↦
        let Φn := (fun Φ ↦ (finomStep2D x₁ x₂ y₁ y₂ ε u v Φ).1)^[n] (initScaling2D N₁ M₁)
        let res := finomStep2D x₁ x₂ y₁ y₂ ε u v Φn
        Matrix.diagonal res.1.vec * kernel2D x₁ x₂ y₁ y₂ ε * Matrix.diagonal res.2.vec)
        Filter.atTop (nhds P) := by
  let K := kernel2D x₁ x₂ y₁ y₂ ε
  obtain ⟨φ, ψ, hφ, hψ, hrow, hcol⟩ := Matrix.exists_sinkhorn_scaling
    (kernel2D_pos x₁ x₂ y₁ y₂ ε) (fun ik ↦ hu ik.2 ik.1) (fun jl ↦ hv jl.2 jl.1) hmass
  let P : Matrix (Fin M₁ × Fin N₁) (Fin M₂ × Fin N₂) ℝ :=
    Matrix.of fun ik jl ↦ φ ik * K ik jl * ψ jl
  have hP := (Matrix.isDiagonalScaling_def P K φ ψ).mpr fun _ _ ↦ rfl
  have hPm := (Matrix.hasMarginals_def P u.vec v.vec).mpr ⟨hrow, hcol⟩
  refine ⟨P, φ, ψ, hφ, hψ, hP, hPm, ?_⟩
  have hfun : (fun n ↦
      let Φn := (fun Φ ↦ (finomStep2D x₁ x₂ y₁ y₂ ε u v Φ).1)^[n] (initScaling2D N₁ M₁)
      let res := finomStep2D x₁ x₂ y₁ y₂ ε u v Φn
      Matrix.diagonal res.1.vec * K * Matrix.diagonal res.2.vec) = fun n ↦
      K.sinkhornPlan u.vec v.vec ((K.sinkhornStep u.vec v.vec)^[n] (initScaling2D N₁ M₁).vec) :=
    funext fun n ↦ finomStep2D_iterate_plan_eq hx₁ hx₂ hy₁ hy₂ ε u v (initScaling2D N₁ M₁) n
  rw [hfun]
  exact Matrix.tendsto_sinkhornPlan_iterate (kernel2D_pos x₁ x₂ y₁ y₂ ε)
    (fun ik ↦ hu ik.2 ik.1) hP hPm hψ (fun ik ↦ initScaling2D_pos ik.2 ik.1)

end Algorithm2D

/-! ### 4. 2D Log-Domain Stabilization and Decoupled Fast Matvec -/

section LogDomainStabilization2D
section Defs2DStab
variable {N₁ N₂ M₁ M₂ : ℕ}
variable (x₁ : Fin N₁ → ℝ) (x₂ : Fin N₂ → ℝ) (y₁ : Fin M₁ → ℝ) (y₂ : Fin M₂ → ℝ) (ε : ℝ)

/-- Log-domain stabilized 2D kernel matrix `diag(exp(a / ε)) * K * diag(exp(b / ε))`. -/
noncomputable def stabilizedKernel2D (a : Fin M₁ × Fin N₁ → ℝ) (b : Fin M₂ × Fin N₂ → ℝ) :
    Matrix (Fin M₁ × Fin N₁) (Fin M₂ × Fin N₂) ℝ :=
  Matrix.diagonal (fun ik ↦ Real.exp (a ik / ε)) * kernel2D x₁ x₂ y₁ y₂ ε *
    Matrix.diagonal (fun jl ↦ Real.exp (b jl / ε))

/-- Definitional formula for `stabilizedKernel2D`. -/
theorem stabilizedKernel2D_def (a : Fin M₁ × Fin N₁ → ℝ) (b : Fin M₂ × Fin N₂ → ℝ) :
    stabilizedKernel2D x₁ x₂ y₁ y₂ ε a b =
      Matrix.diagonal (fun ik ↦ Real.exp (a ik / ε)) * kernel2D x₁ x₂ y₁ y₂ ε *
        Matrix.diagonal (fun jl ↦ Real.exp (b jl / ε)) := rfl

/-- Entrywise evaluation of `stabilizedKernel2D`. -/
@[simp] theorem stabilizedKernel2D_apply (a : Fin M₁ × Fin N₁ → ℝ) (b : Fin M₂ × Fin N₂ → ℝ)
    (ik : Fin M₁ × Fin N₁) (jl : Fin M₂ × Fin N₂) :
    stabilizedKernel2D x₁ x₂ y₁ y₂ ε a b ik jl =
      Real.exp ((a ik + b jl) / ε) * kernel2D x₁ x₂ y₁ y₂ ε ik jl := by
  rw [stabilizedKernel2D_def, Matrix.mul_diagonal, Matrix.diagonal_mul, add_div, Real.exp_add]; ring

/-- Every entry of `stabilizedKernel2D` is strictly positive. -/
theorem stabilizedKernel2D_pos (a : Fin M₁ × Fin N₁ → ℝ) (b : Fin M₂ × Fin N₂ → ℝ)
    (ik : Fin M₁ × Fin N₁) (jl : Fin M₂ × Fin N₂) :
    0 < stabilizedKernel2D x₁ x₂ y₁ y₂ ε a b ik jl := by
  rw [stabilizedKernel2D_apply]; exact mul_pos (Real.exp_pos _) (kernel2D_pos x₁ x₂ y₁ y₂ ε ik jl)

/-- Transposing `stabilizedKernel2D` swaps source/target meshes and absorption vectors. -/
@[simp] theorem stabilizedKernel2D_transpose (a : Fin M₁ × Fin N₁ → ℝ) (b : Fin M₂ × Fin N₂ → ℝ) :
    (stabilizedKernel2D x₁ x₂ y₁ y₂ ε a b)ᵀ = stabilizedKernel2D x₂ x₁ y₂ y₁ ε b a := by
  ext jl ik; simp only [Matrix.transpose_apply, stabilizedKernel2D_apply, kernel2D_apply]
  rw [add_comm (a ik) (b jl), abs_sub_comm (x₁ ik.2), abs_sub_comm (y₁ ik.1)]

/-- First decoupled 1D stabilized stage `Q = K_x * (exp(B / ε) ⊙ Ψ)` computed columnwise. -/
noncomputable def stabFastStage1Q [NeZero N₂] (B Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) :
    Matrix (Fin N₁) (Fin M₂) ℝ :=
  Matrix.of fun k j ↦ stabFastMulVec1D x₁ x₂ ε (fun _ ↦ 0) (fun l ↦ B l j) (fun l ↦ Ψ l j) k

/-- Definitional formula for `stabFastStage1Q`. -/
theorem stabFastStage1Q_def [NeZero N₂] (B Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) :
    stabFastStage1Q x₁ x₂ ε B Ψ = Matrix.of fun k j ↦
      stabFastMulVec1D x₁ x₂ ε (fun _ ↦ 0) (fun l ↦ B l j) (fun l ↦ Ψ l j) k := rfl

/-- Decoupled stabilized 2D fast matrix multiplication `P = exp(A / ε) ⊙ (Q * K_yᵀ)`.
Each call performs `M₂` 1D stabilized sweeps of size `(N₁, N₂)` followed by `N₁` sweeps of
size `(M₁, M₂)`, retaining `O(N * M)` arithmetic complexity. -/
noncomputable def stabFastMatMul2D [NeZero N₂] [NeZero M₂] (A : Matrix (Fin N₁) (Fin M₁) ℝ)
    (B Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) : Matrix (Fin N₁) (Fin M₁) ℝ :=
  let Q := stabFastStage1Q x₁ x₂ ε B Ψ
  Matrix.of fun k i ↦ stabFastMulVec1D y₁ y₂ ε (fun i' ↦ A k i') (fun _ ↦ 0) (fun j ↦ Q k j) i

/-- Definitional formula for `stabFastMatMul2D`. -/
theorem stabFastMatMul2D_def [NeZero N₂] [NeZero M₂] (A : Matrix (Fin N₁) (Fin M₁) ℝ)
    (B Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) :
    stabFastMatMul2D x₁ x₂ y₁ y₂ ε A B Ψ =
      let Q := stabFastStage1Q x₁ x₂ ε B Ψ
      Matrix.of fun k i ↦
        stabFastMulVec1D y₁ y₂ ε (fun i' ↦ A k i') (fun _ ↦ 0) (fun j ↦ Q k j) i := rfl

/-- Vectorized decoupled stabilized 2D fast matrix-vector product. -/
noncomputable def stabFastMulVec2D [NeZero N₂] [NeZero M₂] (A : Matrix (Fin N₁) (Fin M₁) ℝ)
    (B Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) : Fin M₁ × Fin N₁ → ℝ :=
  (stabFastMatMul2D x₁ x₂ y₁ y₂ ε A B Ψ).vec

/-- Decoupled stabilized 2D fast transposed matrix multiplication for `(K')ᵀ *ᵥ φ`. -/
noncomputable def stabFastMatMul2DTranspose [NeZero N₁] [NeZero M₁]
    (A : Matrix (Fin N₁) (Fin M₁) ℝ) (B : Matrix (Fin N₂) (Fin M₂) ℝ)
    (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) : Matrix (Fin N₂) (Fin M₂) ℝ :=
  stabFastMatMul2D x₂ x₁ y₂ y₁ ε B A Φ

/-- Vectorized decoupled stabilized 2D fast transposed matrix-vector product. -/
noncomputable def stabFastMulVec2DTranspose [NeZero N₁] [NeZero M₁]
    (A : Matrix (Fin N₁) (Fin M₁) ℝ) (B : Matrix (Fin N₂) (Fin M₂) ℝ)
    (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) : Fin M₂ × Fin N₂ → ℝ :=
  (stabFastMatMul2DTranspose x₁ x₂ y₁ y₂ ε A B Φ).vec

/-- Stabilized 2D FINOM step computing `(Φ', Ψ')` via `stabFastMatMul2DTranspose` and
`stabFastMatMul2D`. -/
noncomputable def stabFinomStep2D [NeZero N₁] [NeZero N₂] [NeZero M₁] [NeZero M₂]
    (A : Matrix (Fin N₁) (Fin M₁) ℝ) (B : Matrix (Fin N₂) (Fin M₂) ℝ)
    (u : Matrix (Fin N₁) (Fin M₁) ℝ) (v : Matrix (Fin N₂) (Fin M₂) ℝ)
    (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) :
    Matrix (Fin N₁) (Fin M₁) ℝ × Matrix (Fin N₂) (Fin M₂) ℝ :=
  let T₁ := stabFastMatMul2DTranspose x₁ x₂ y₁ y₂ ε A B Φ
  let Ψ' := Matrix.of fun l j ↦ v l j / T₁ l j
  let T₂ := stabFastMatMul2D x₁ x₂ y₁ y₂ ε A B Ψ'
  (Matrix.of fun k i ↦ u k i / T₂ k i, Ψ')
end Defs2DStab

/-- Non-separability counterexample: for general non-separable absorption potentials `a`,
`stabilizedKernel2D` is not a Kronecker product `Ky' ⊗ₖ Kx'`. -/
theorem exists_stabilizedKernel2D_not_kronecker :
    ∃ (x₁ x₂ y₁ y₂ : Fin 2 → ℝ) (a b : Fin 2 × Fin 2 → ℝ),
      ∀ (Ky' Kx' : Matrix (Fin 2) (Fin 2) ℝ),
        stabilizedKernel2D x₁ x₂ y₁ y₂ 1 a b ≠ Ky' ⊗ₖ Kx' := by
  let x : Fin 2 → ℝ := ![0, 1]
  let a : Fin 2 × Fin 2 → ℝ := fun ik ↦ if ik = (0, 0) then 1 else 0
  refine ⟨x, x, x, x, a, 0, fun Ky' Kx' h ↦ ?_⟩
  have hcross : stabilizedKernel2D x x x x 1 a 0 (0, 0) (0, 0) *
      stabilizedKernel2D x x x x 1 a 0 (1, 1) (0, 0) =
      stabilizedKernel2D x x x x 1 a 0 (0, 1) (0, 0) *
      stabilizedKernel2D x x x x 1 a 0 (1, 0) (0, 0) := by
    rw [congrFun (congrFun h (0, 0)) (0, 0), congrFun (congrFun h (1, 1)) (0, 0),
      congrFun (congrFun h (0, 1)) (0, 0), congrFun (congrFun h (1, 0)) (0, 0)]
    simp only [Matrix.kronecker_apply]; ring
  simp only [stabilizedKernel2D_apply, Pi.zero_apply, add_zero, div_one, kernel2D_apply,
    sub_self, abs_zero, neg_zero, Real.exp_zero, mul_one, a, x, Matrix.cons_val_zero,
    Matrix.cons_val_one, Prod.mk.injEq, add_zero, zero_add] at hcross
  norm_num at hcross; rw [← Real.exp_add, ← Real.exp_add] at hcross
  have heq := Real.exp_injective hcross; linarith

variable {N₁ N₂ M₁ M₂ : ℕ}

/-- Exactness of stage 1: `Q = K_x * (exp(B / ε) ⊙ Ψ)`. -/
theorem stabFastStage1Q_eq [NeZero N₂] {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ} (hx₁ : Monotone x₁)
    (hx₂ : StrictMono x₂) (ε : ℝ) (B Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) :
    stabFastStage1Q x₁ x₂ ε B Ψ = kernel1D x₁ x₂ ε * (B.map (fun t ↦ Real.exp (t / ε)) ⊙ Ψ) := by
  ext k j; rw [stabFastStage1Q_def, Matrix.of_apply, stabFastMulVec1D_eq_mulVec hx₁ hx₂ ε,
    Matrix.mulVec, dotProduct, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [stabilizedKernel1D_apply, zero_add, Matrix.hadamard_apply, Matrix.map_apply]; ring

/-- Exactness of `stabFastMatMul2D`: `P = exp(A / ε) ⊙ (K_x * (exp(B / ε) ⊙ Ψ) * K_yᵀ)`. -/
theorem stabFastMatMul2D_eq [NeZero N₂] [NeZero M₂] {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ}
    {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ} (hx₁ : Monotone x₁) (hx₂ : StrictMono x₂)
    (hy₁ : Monotone y₁) (hy₂ : StrictMono y₂) (ε : ℝ) (A : Matrix (Fin N₁) (Fin M₁) ℝ)
    (B Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) :
    stabFastMatMul2D x₁ x₂ y₁ y₂ ε A B Ψ = A.map (fun t ↦ Real.exp (t / ε)) ⊙
      ((kernel1D x₁ x₂ ε * (B.map (fun t ↦ Real.exp (t / ε)) ⊙ Ψ)) * (kernel1D y₁ y₂ ε)ᵀ) := by
  ext k i; rw [stabFastMatMul2D_def, Matrix.of_apply, stabFastMulVec1D_eq_mulVec hy₁ hy₂ ε,
    Matrix.mulVec, dotProduct, Matrix.hadamard_apply, Matrix.map_apply, Matrix.mul_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [stabilizedKernel1D_apply, add_zero, stabFastStage1Q_eq hx₁ hx₂ ε B Ψ,
    Matrix.transpose_apply]; ring

/-- Exactness of `stabFastMulVec2D`:
`stabFastMulVec2D x₁ x₂ y₁ y₂ ε A B Ψ = stabilizedKernel2D x₁ x₂ y₁ y₂ ε A.vec B.vec *ᵥ Ψ.vec`. -/
theorem stabFastMulVec2D_eq_mulVec [NeZero N₂] [NeZero M₂] {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ}
    {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ} (hx₁ : Monotone x₁) (hx₂ : StrictMono x₂)
    (hy₁ : Monotone y₁) (hy₂ : StrictMono y₂) (ε : ℝ) (A : Matrix (Fin N₁) (Fin M₁) ℝ)
    (B Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) :
    stabFastMulVec2D x₁ x₂ y₁ y₂ ε A B Ψ =
      stabilizedKernel2D x₁ x₂ y₁ y₂ ε A.vec B.vec *ᵥ Ψ.vec := by
  rw [stabFastMulVec2D, stabFastMatMul2D_eq hx₁ hx₂ hy₁ hy₂ ε A B Ψ, Matrix.vec_hadamard,
    ← kernel2D_mulVec_vec]
  ext ⟨i, k⟩; rw [Pi.mul_apply, Matrix.vec, Matrix.map_apply]
  change Real.exp (A k i / ε) *
      (kernel2D x₁ x₂ y₁ y₂ ε *ᵥ (B.map (fun t ↦ Real.exp (t / ε)) ⊙ Ψ).vec) (i, k) =
    (stabilizedKernel2D x₁ x₂ y₁ y₂ ε A.vec B.vec *ᵥ Ψ.vec) (i, k)
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨j, l⟩ _ ↦ ?_
  rw [stabilizedKernel2D_apply, add_div, Real.exp_add]
  change Real.exp (A k i / ε) * (kernel2D x₁ x₂ y₁ y₂ ε (i, k) (j, l) *
      (Real.exp (B l j / ε) * Ψ l j)) =
    (Real.exp (A k i / ε) * Real.exp (B l j / ε)) * kernel2D x₁ x₂ y₁ y₂ ε (i, k) (j, l) * Ψ l j
  ring

/-- Exactness of `stabFastMulVec2DTranspose`:
`stabFastMulVec2DTranspose ... Φ = (stabilizedKernel2D x₁ x₂ y₁ y₂ ε A.vec B.vec)ᵀ *ᵥ Φ.vec`. -/
theorem stabFastMulVec2DTranspose_eq_mulVec [NeZero N₁] [NeZero M₁] {x₁ : Fin N₁ → ℝ}
    {x₂ : Fin N₂ → ℝ} {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ} (hx₁ : StrictMono x₁)
    (hx₂ : Monotone x₂) (hy₁ : StrictMono y₁) (hy₂ : Monotone y₂) (ε : ℝ)
    (A : Matrix (Fin N₁) (Fin M₁) ℝ) (B : Matrix (Fin N₂) (Fin M₂) ℝ)
    (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) :
    stabFastMulVec2DTranspose x₁ x₂ y₁ y₂ ε A B Φ =
      (stabilizedKernel2D x₁ x₂ y₁ y₂ ε A.vec B.vec)ᵀ *ᵥ Φ.vec := by
  rw [stabFastMulVec2DTranspose, stabFastMatMul2DTranspose, stabilizedKernel2D_transpose]
  exact stabFastMulVec2D_eq_mulVec hx₂ hx₁ hy₂ hy₁ ε B A Φ

/-- 2D log-domain absorption update `(A + ε log Φ, B + ε log Ψ, 1, 1)`. -/
noncomputable def logAbsorbUpdate2D (A Φ : Matrix (Fin N₁) (Fin M₁) ℝ)
    (B Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) (ε : ℝ) :
    Matrix (Fin N₁) (Fin M₁) ℝ × Matrix (Fin N₂) (Fin M₂) ℝ ×
      Matrix (Fin N₁) (Fin M₁) ℝ × Matrix (Fin N₂) (Fin M₂) ℝ :=
  (Matrix.of fun k i ↦ A k i + ε * Real.log (Φ k i),
    Matrix.of fun l j ↦ B l j + ε * Real.log (Ψ l j),
    Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1)

/-- Exact invariance of `diag(Φ.vec) * K' * diag(Ψ.vec)` under 2D log-domain absorption. -/
theorem logAbsorb2D_invariant (x₁ : Fin N₁ → ℝ) (x₂ : Fin N₂ → ℝ) (y₁ : Fin M₁ → ℝ)
    (y₂ : Fin M₂ → ℝ) {ε : ℝ} (hε : 0 < ε) (A Φ : Matrix (Fin N₁) (Fin M₁) ℝ)
    (B Ψ : Matrix (Fin N₂) (Fin M₂) ℝ) (hΦ : ∀ k i, 0 < Φ k i) (hΨ : ∀ l j, 0 < Ψ l j) :
    Matrix.diagonal Φ.vec * stabilizedKernel2D x₁ x₂ y₁ y₂ ε A.vec B.vec *
        Matrix.diagonal Ψ.vec =
      stabilizedKernel2D x₁ x₂ y₁ y₂ ε
        (logAbsorbUpdate2D A Φ B Ψ ε).1.vec (logAbsorbUpdate2D A Φ B Ψ ε).2.1.vec := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, stabilizedKernel2D_apply, stabilizedKernel2D_apply]
  change Φ k i * (Real.exp ((A k i + B l j) / ε) * kernel2D x₁ x₂ y₁ y₂ ε (i, k) (j, l)) *
      Ψ l j =
    Real.exp (((A k i + ε * Real.log (Φ k i)) + (B l j + ε * Real.log (Ψ l j))) / ε) *
      kernel2D x₁ x₂ y₁ y₂ ε (i, k) (j, l)
  have hexp : ((A k i + ε * Real.log (Φ k i)) + (B l j + ε * Real.log (Ψ l j))) / ε =
      (A k i + B l j) / ε + (Real.log (Φ k i) + Real.log (Ψ l j)) := by
    field_simp [hε.ne']; ring
  rw [hexp, Real.exp_add, Real.exp_add, Real.exp_log (hΦ k i), Real.exp_log (hΨ l j)]; ring

/-- Exact agreement between `stabFinomStep2D` and `Matrix.sinkhornStep` for the stabilized
kernel `K' = stabilizedKernel2D x₁ x₂ y₁ y₂ ε A.vec B.vec`. -/
theorem stabFinomStep2D_vec_eq [NeZero N₁] [NeZero N₂] [NeZero M₁] [NeZero M₂]
    {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ} {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ}
    (hx₁ : StrictMono x₁) (hx₂ : StrictMono x₂) (hy₁ : StrictMono y₁) (hy₂ : StrictMono y₂)
    (ε : ℝ) (A : Matrix (Fin N₁) (Fin M₁) ℝ) (B : Matrix (Fin N₂) (Fin M₂) ℝ)
    (u : Matrix (Fin N₁) (Fin M₁) ℝ) (v : Matrix (Fin N₂) (Fin M₂) ℝ)
    (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) :
    let K' := stabilizedKernel2D x₁ x₂ y₁ y₂ ε A.vec B.vec
    let res := stabFinomStep2D x₁ x₂ y₁ y₂ ε A B u v Φ
    res.1.vec = K'.sinkhornStep u.vec v.vec Φ.vec ∧
      res.2.vec = K'ᵀ.sinkhornUpdate v.vec Φ.vec := by
  dsimp only
  have hΨ : (stabFinomStep2D x₁ x₂ y₁ y₂ ε A B u v Φ).2.vec =
      (stabilizedKernel2D x₁ x₂ y₁ y₂ ε A.vec B.vec)ᵀ.sinkhornUpdate v.vec Φ.vec := by
    ext ⟨j, l⟩; rw [Matrix.sinkhornUpdate_apply]
    have h1 : (stabFinomStep2D x₁ x₂ y₁ y₂ ε A B u v Φ).2.vec (j, l) =
        v.vec (j, l) / stabFastMulVec2DTranspose x₁ x₂ y₁ y₂ ε A B Φ (j, l) := rfl
    rw [h1, stabFastMulVec2DTranspose_eq_mulVec hx₁ hx₂.monotone hy₁ hy₂.monotone ε A B Φ]
  refine ⟨?_, hΨ⟩
  ext ⟨i, k⟩; rw [Matrix.sinkhornStep_def, Matrix.sinkhornUpdate_apply]
  have h2 : (stabFinomStep2D x₁ x₂ y₁ y₂ ε A B u v Φ).1.vec (i, k) =
      u.vec (i, k) / stabFastMulVec2D x₁ x₂ y₁ y₂ ε A B
        (stabFinomStep2D x₁ x₂ y₁ y₂ ε A B u v Φ).2 (i, k) := rfl
  rw [h2, stabFastMulVec2D_eq_mulVec hx₁.monotone hx₂ hy₁.monotone hy₂ ε A B _, hΨ]

/-- The stabilized diagonal scaling plan after one `stabFinomStep2D` equals
`Matrix.sinkhornPlan` for `K' = stabilizedKernel2D`. -/
theorem stabFinomStep2D_plan_eq_sinkhornPlan [NeZero N₁] [NeZero N₂] [NeZero M₁] [NeZero M₂]
    {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ} {y₁ : Fin M₁ → ℝ} {y₂ : Fin M₂ → ℝ}
    (hx₁ : StrictMono x₁) (hx₂ : StrictMono x₂) (hy₁ : StrictMono y₁) (hy₂ : StrictMono y₂)
    (ε : ℝ) (A : Matrix (Fin N₁) (Fin M₁) ℝ) (B : Matrix (Fin N₂) (Fin M₂) ℝ)
    (u : Matrix (Fin N₁) (Fin M₁) ℝ) (v : Matrix (Fin N₂) (Fin M₂) ℝ)
    (Φ : Matrix (Fin N₁) (Fin M₁) ℝ) :
    let K' := stabilizedKernel2D x₁ x₂ y₁ y₂ ε A.vec B.vec
    let res := stabFinomStep2D x₁ x₂ y₁ y₂ ε A B u v Φ
    Matrix.diagonal res.1.vec * K' * Matrix.diagonal res.2.vec =
      K'.sinkhornPlan u.vec v.vec Φ.vec := by
  dsimp only; obtain ⟨h1, h2⟩ := stabFinomStep2D_vec_eq hx₁ hx₂ hy₁ hy₂ ε A B u v Φ
  ext ik jl; simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sinkhornPlan_apply, h1, h2]

end LogDomainStabilization2D

/-! ### 5. General d-Dimensional Tensor-Product Extension -/

section TensorND
section DefsND
variable {d : ℕ} {n₁ n₂ : Fin d → ℕ}
variable (x₁ : (α : Fin d) → Fin (n₁ α) → ℝ) (x₂ : (α : Fin d) → Fin (n₂ α) → ℝ) (ε : ℝ)

/-- The `d`-dimensional `ℓ₁` cost matrix on Cartesian product meshes. -/
noncomputable def costND : Matrix ((α : Fin d) → Fin (n₁ α)) ((α : Fin d) → Fin (n₂ α)) ℝ :=
  Matrix.of fun i j ↦ ∑ α : Fin d, |x₁ α (i α) - x₂ α (j α)|

/-- Definitional formula for `costND`. -/
theorem costND_def : costND x₁ x₂ = Matrix.of fun i j ↦ ∑ α : Fin d, |x₁ α (i α) - x₂ α (j α)| :=
  rfl

/-- Entrywise evaluation of `costND`. -/
@[simp] theorem costND_apply (i : (α : Fin d) → Fin (n₁ α)) (j : (α : Fin d) → Fin (n₂ α)) :
    costND x₁ x₂ i j = ∑ α : Fin d, |x₁ α (i α) - x₂ α (j α)| := rfl

/-- The `d`-dimensional entropic `W₁` kernel matrix on Cartesian product meshes. -/
noncomputable def kernelND : Matrix ((α : Fin d) → Fin (n₁ α)) ((α : Fin d) → Fin (n₂ α)) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-costND x₁ x₂ i j / ε)

/-- Definitional formula for `kernelND`. -/
theorem kernelND_def :
    kernelND x₁ x₂ ε = Matrix.of fun i j ↦ Real.exp (-costND x₁ x₂ i j / ε) := rfl

/-- Entrywise evaluation of `kernelND`. -/
@[simp] theorem kernelND_apply (i : (α : Fin d) → Fin (n₁ α)) (j : (α : Fin d) → Fin (n₂ α)) :
    kernelND x₁ x₂ ε i j = Real.exp (-(∑ α : Fin d, |x₁ α (i α) - x₂ α (j α)|) / ε) := rfl

/-- Every entry of `kernelND` is strictly positive. -/
theorem kernelND_pos (i : (α : Fin d) → Fin (n₁ α)) (j : (α : Fin d) → Fin (n₂ α)) :
    0 < kernelND x₁ x₂ ε i j := Real.exp_pos _

/-- Transposing `kernelND` swaps source and target coordinate meshes. -/
@[simp] theorem kernelND_transpose : (kernelND x₁ x₂ ε)ᵀ = kernelND x₂ x₁ ε := by
  ext j i
  have h : (∑ α : Fin d, |x₂ α (j α) - x₁ α (i α)|) =
      ∑ α : Fin d, |x₁ α (i α) - x₂ α (j α)| := Finset.sum_congr rfl fun α _ ↦ abs_sub_comm _ _
  simp only [Matrix.transpose_apply, kernelND_apply, h]

/-- Tensor-product factorization of the `d`-dimensional kernel:
`kernelND x₁ x₂ ε i j = ∏ α : Fin d, kernel1D (x₁ α) (x₂ α) ε (i α) (j α)`. -/
theorem kernelND_apply_eq_prod (i : (α : Fin d) → Fin (n₁ α)) (j : (α : Fin d) → Fin (n₂ α)) :
    kernelND x₁ x₂ ε i j = ∏ α : Fin d, kernel1D (x₁ α) (x₂ α) ε (i α) (j α) := by
  rw [kernelND_apply, div_eq_mul_inv, ← Finset.sum_neg_distrib, Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_congr rfl fun α _ ↦ by rw [kernel1D_apply, div_eq_mul_inv]
end DefsND

/-- Dependent pair of coordinate meshes for `d = 2`. -/
def fin2Mesh {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) : (α : Fin 2) → Fin (![N, M] α) → ℝ
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

/-- Agreement between `kernelND` on `d = 2` and `kernel2D` under `(i 1, i 0)` reindexing. -/
theorem kernelND_finTwo_apply {N₁ N₂ M₁ M₂ : ℕ} (x₁ : Fin N₁ → ℝ) (x₂ : Fin N₂ → ℝ)
    (y₁ : Fin M₁ → ℝ) (y₂ : Fin M₂ → ℝ) (ε : ℝ) (i : (α : Fin 2) → Fin (![N₁, M₁] α))
    (j : (α : Fin 2) → Fin (![N₂, M₂] α)) :
    kernelND (fin2Mesh x₁ y₁) (fin2Mesh x₂ y₂) ε i j =
      kernel2D x₁ x₂ y₁ y₂ ε (i 1, i 0) (j 1, j 0) := by
  simp only [kernelND_apply, Fin.sum_univ_two, fin2Mesh, kernel2D_apply]

private def piFinSuccEquiv {d : ℕ} (m : Fin (d + 1) → ℕ) :
    ((α : Fin (d + 1)) → Fin (m α)) ≃ Fin (m 0) × ((α : Fin d) → Fin (m α.succ)) where
  toFun i := (i 0, fun α ↦ i α.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv i := funext fun α ↦ by cases α using Fin.cases with | zero => rfl | succ α => rfl
  right_inv p := Prod.ext rfl rfl

/-- Mode-by-mode fast `d`-dimensional matrix-vector product `K *ᵥ ψ` applying `fastMulVec1D`
successively along each coordinate direction `0, 1, ..., d - 1`. -/
noncomputable def fastMulVecND : {d : ℕ} → {n₁ n₂ : Fin d → ℕ} → [∀ α, NeZero (n₂ α)] →
    ((α : Fin d) → Fin (n₁ α) → ℝ) → ((α : Fin d) → Fin (n₂ α) → ℝ) → ℝ →
    (((α : Fin d) → Fin (n₂ α)) → ℝ) → (((α : Fin d) → Fin (n₁ α)) → ℝ)
  | 0, _, _, _, _, _, _, ψ => fun _ ↦ ψ fun α ↦ α.elim0
  | _ + 1, _, _, _, x₁, x₂, ε, ψ => fun i ↦
      fastMulVecND (fun α ↦ x₁ α.succ) (fun α ↦ x₂ α.succ) ε
        (fun j' ↦ fastMulVec1D (x₁ 0) (x₂ 0) ε (fun l ↦ ψ (Fin.cons l j')) (i 0)) (Fin.tail i)

/-- Base case `d = 0` for `fastMulVecND`. -/
@[simp] theorem fastMulVecND_zero {n₁ n₂ : Fin 0 → ℕ} [∀ α, NeZero (n₂ α)]
    (x₁ : (α : Fin 0) → Fin (n₁ α) → ℝ) (x₂ : (α : Fin 0) → Fin (n₂ α) → ℝ) (ε : ℝ)
    (ψ : ((α : Fin 0) → Fin (n₂ α)) → ℝ) (i : (α : Fin 0) → Fin (n₁ α)) :
    fastMulVecND x₁ x₂ ε ψ i = ψ fun α ↦ α.elim0 := by simp [fastMulVecND]

/-- Recursive mode-sweep step for `fastMulVecND`. -/
theorem fastMulVecND_succ {d : ℕ} {n₁ n₂ : Fin (d + 1) → ℕ} [∀ α, NeZero (n₂ α)]
    (x₁ : (α : Fin (d + 1)) → Fin (n₁ α) → ℝ) (x₂ : (α : Fin (d + 1)) → Fin (n₂ α) → ℝ)
    (ε : ℝ) (ψ : ((α : Fin (d + 1)) → Fin (n₂ α)) → ℝ) (i : (α : Fin (d + 1)) → Fin (n₁ α)) :
    fastMulVecND x₁ x₂ ε ψ i = fastMulVecND (fun α ↦ x₁ α.succ) (fun α ↦ x₂ α.succ) ε
      (fun j' ↦ fastMulVec1D (x₁ 0) (x₂ 0) ε (fun l ↦ ψ (Fin.cons l j')) (i 0))
      (Fin.tail i) := by simp [fastMulVecND]

/-- **Exactness of `d`-dimensional FINOM matvec**: mode-by-mode 1D fast multiplication computes
`kernelND x₁ x₂ ε *ᵥ ψ` identically for every dimension `d : ℕ`. -/
theorem fastMulVecND_eq_mulVec : ∀ {d : ℕ} {n₁ n₂ : Fin d → ℕ} [∀ α, NeZero (n₂ α)]
    {x₁ : (α : Fin d) → Fin (n₁ α) → ℝ} {x₂ : (α : Fin d) → Fin (n₂ α) → ℝ},
    (∀ α, Monotone (x₁ α)) → (∀ α, StrictMono (x₂ α)) →
    ∀ (ε : ℝ) (ψ : ((α : Fin d) → Fin (n₂ α)) → ℝ),
      fastMulVecND x₁ x₂ ε ψ = kernelND x₁ x₂ ε *ᵥ ψ
  | 0, _, n₂, _, _, _, _, _, ε, ψ => by
      funext i; rw [fastMulVecND_zero, Matrix.mulVec, dotProduct]
      have huniv : (Finset.univ : Finset ((α : Fin 0) → Fin (n₂ α))) = {fun α ↦ α.elim0} := by
        ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim j (fun α ↦ α.elim0)
      rw [huniv, Finset.sum_singleton, kernelND_apply, Fin.sum_univ_zero, neg_zero, zero_div,
        Real.exp_zero, one_mul]
  | d + 1, n₁, n₂, _, x₁, x₂, hx₁, hx₂, ε, ψ => by
      funext i
      rw [fastMulVecND_succ, fastMulVecND_eq_mulVec (fun α ↦ hx₁ α.succ) (fun α ↦ hx₂ α.succ),
        Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      have h1d : ∀ j' : (α : Fin d) → Fin (n₂ α.succ),
          fastMulVec1D (x₁ 0) (x₂ 0) ε (fun l ↦ ψ (Fin.cons l j')) (i 0) =
            ∑ l : Fin (n₂ 0), kernel1D (x₁ 0) (x₂ 0) ε (i 0) l * ψ (Fin.cons l j') := fun j' ↦ by
        rw [fastMulVec1D_eq_mulVec (hx₁ 0) (hx₂ 0) ε, Matrix.mulVec, dotProduct]
      simp_rw [h1d, Finset.mul_sum]
      have hsplit : ∑ j : (α : Fin (d + 1)) → Fin (n₂ α), kernelND x₁ x₂ ε i j * ψ j =
          ∑ p : Fin (n₂ 0) × ((α : Fin d) → Fin (n₂ α.succ)),
            kernelND x₁ x₂ ε i (Fin.cons p.1 p.2) * ψ (Fin.cons p.1 p.2) :=
        Fintype.sum_equiv (piFinSuccEquiv n₂) _ _ fun j ↦ by
          have hc : Fin.cons (j 0) (fun α : Fin d ↦ j α.succ) = j :=
            funext fun α ↦ by cases α using Fin.cases <;> rfl
          simp [piFinSuccEquiv, hc]
      rw [hsplit, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [kernelND_apply_eq_prod, kernelND_apply_eq_prod, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]; ring

/-- **Exactness of transposed `d`-dimensional FINOM matvec**:
`fastMulVecND x₂ x₁ ε φ = (kernelND x₁ x₂ ε)ᵀ *ᵥ φ`. -/
theorem fastMulVecND_transpose_eq_mulVec {d : ℕ} {n₁ n₂ : Fin d → ℕ} [∀ α, NeZero (n₁ α)]
    {x₁ : (α : Fin d) → Fin (n₁ α) → ℝ} {x₂ : (α : Fin d) → Fin (n₂ α) → ℝ}
    (hx₁ : ∀ α, StrictMono (x₁ α)) (hx₂ : ∀ α, Monotone (x₂ α)) (ε : ℝ)
    (φ : ((α : Fin d) → Fin (n₁ α)) → ℝ) :
    fastMulVecND x₂ x₁ ε φ = (kernelND x₁ x₂ ε)ᵀ *ᵥ φ := by
  rw [kernelND_transpose]; exact fastMulVecND_eq_mulVec hx₂ hx₁ ε φ

/-- Exact multiplication count for `fastMulVecND`. -/
noncomputable def mulCountND : {d : ℕ} → {n₁ n₂ : Fin d → ℕ} →
    ((α : Fin d) → Fin (n₁ α) → ℝ) → ((α : Fin d) → Fin (n₂ α) → ℝ) → ℕ
  | 0, _, _, _, _ => 0
  | d + 1, n₁, n₂, x₁, x₂ => (∏ α : Fin d, n₂ α.succ) * totalMulCount1D (x₁ 0) (x₂ 0) +
      n₁ 0 * mulCountND (fun α ↦ x₁ α.succ) (fun α ↦ x₂ α.succ)

/-- Exact addition count for `fastMulVecND`. -/
noncomputable def addCountND : {d : ℕ} → {n₁ n₂ : Fin d → ℕ} →
    ((α : Fin d) → Fin (n₁ α) → ℝ) → ((α : Fin d) → Fin (n₂ α) → ℝ) → ℕ
  | 0, _, _, _, _ => 0
  | d + 1, n₁, n₂, x₁, x₂ => (∏ α : Fin d, n₂ α.succ) * totalAddCount1D (x₁ 0) (x₂ 0) +
      n₁ 0 * addCountND (fun α ↦ x₁ α.succ) (fun α ↦ x₂ α.succ)

/-- Exact coordinate-sum formula for `mulCountND`. -/
theorem mulCountND_eq_sum : ∀ {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (x₁ : (α : Fin d) → Fin (n₁ α) → ℝ) (x₂ : (α : Fin d) → Fin (n₂ α) → ℝ),
    mulCountND x₁ x₂ = ∑ α : Fin d,
      ((∏ β ∈ Finset.Iio α, n₁ β) * (∏ β ∈ Finset.Ioi α, n₂ β)) *
        totalMulCount1D (x₁ α) (x₂ α)
  | 0, _, _, _, _ => by simp [mulCountND]
  | d + 1, n₁, n₂, x₁, x₂ => by
      rw [mulCountND, Fin.sum_univ_succ, mulCountND_eq_sum]
      have h0_io : Finset.Iio (0 : Fin (d + 1)) = ∅ := by ext β; simp
      have h0_oi : Finset.Ioi (0 : Fin (d + 1)) = Finset.univ.image Fin.succ := by
        ext β; cases β using Fin.cases with | zero => simp | succ β => simp
      have hsucc : ∀ α : Fin d,
          ((∏ β ∈ Finset.Iio α.succ, n₁ β) * (∏ β ∈ Finset.Ioi α.succ, n₂ β)) *
            totalMulCount1D (x₁ α.succ) (x₂ α.succ) =
          n₁ 0 * (((∏ β ∈ Finset.Iio α, n₁ β.succ) * (∏ β ∈ Finset.Ioi α, n₂ β.succ)) *
            totalMulCount1D (x₁ α.succ) (x₂ α.succ)) := fun α ↦ by
        have hio : Finset.Iio α.succ = insert 0 ((Finset.Iio α).image Fin.succ) := by
          ext β; cases β using Fin.cases with | zero => simp | succ β => simp
        have hoi : Finset.Ioi α.succ = (Finset.Ioi α).image Fin.succ := by
          ext β; cases β using Fin.cases with | zero => simp | succ β => simp
        rw [hio, hoi, Finset.prod_insert (by simp),
          Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_inj.mp h),
          Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)]; ring
      simp_rw [hsucc, ← Finset.mul_sum, h0_io, h0_oi, Finset.prod_empty, one_mul,
        Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)]

/-- When `d = 2`, `mulCountND` on `(x₁, y₁)` and `(x₂, y₂)` recovers `mulCount2D`. -/
theorem mulCountND_finTwo {N₁ N₂ M₁ M₂ : ℕ} (x₁ : Fin N₁ → ℝ) (x₂ : Fin N₂ → ℝ)
    (y₁ : Fin M₁ → ℝ) (y₂ : Fin M₂ → ℝ) :
    mulCountND (fin2Mesh x₁ y₁) (fin2Mesh x₂ y₂) = mulCount2D x₁ x₂ y₁ y₂ := by
  simp [mulCountND, mulCount2D, fin2Mesh]

/-- Linear multiplication complexity for `d`-dimensional `fastMulVecND` on `n₁ = n₂ = n`:
`mulCountND ≤ 4 * d * ∏ α, n α`. -/
theorem mulCountND_sq_le : ∀ {d : ℕ} {n : Fin d → ℕ} [∀ α, NeZero (n α)]
    {x₁ x₂ : (α : Fin d) → Fin (n α) → ℝ},
    (∀ α, Monotone (x₁ α)) → mulCountND x₁ x₂ ≤ 4 * d * ∏ α : Fin d, n α
  | 0, _, _, _, _, _ => by simp [mulCountND]
  | d + 1, n, _, x₁, x₂, hx₁ => by
      have h0 := totalMulCount1D_sq_lt (y := x₂ 0) (hx₁ 0)
      have hih := mulCountND_sq_le (fun α ↦ hx₁ α.succ) (x₂ := fun α ↦ x₂ α.succ)
      rw [mulCountND, Fin.prod_univ_succ]
      calc (∏ α : Fin d, n α.succ) * totalMulCount1D (x₁ 0) (x₂ 0) +
            n 0 * mulCountND (fun α ↦ x₁ α.succ) (fun α ↦ x₂ α.succ)
          ≤ (∏ α : Fin d, n α.succ) * (4 * n 0) + n 0 * (4 * d * ∏ α : Fin d, n α.succ) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ h0.le) (Nat.mul_le_mul_left _ hih)
        _ = 4 * (d + 1) * (n 0 * ∏ α : Fin d, n α.succ) := by ring

/-- Strict linear multiplication complexity for `d ≥ 1`:
`mulCountND < 4 * d * ∏ α, n α`. -/
theorem mulCountND_sq_lt {d : ℕ} (hd : 0 < d) {n : Fin d → ℕ} [∀ α, NeZero (n α)]
    {x₁ x₂ : (α : Fin d) → Fin (n α) → ℝ} (hx₁ : ∀ α, Monotone (x₁ α)) :
    mulCountND x₁ x₂ < 4 * d * ∏ α : Fin d, n α := by
  cases d with
  | zero => exact absurd hd (lt_irrefl 0)
  | succ d' =>
      have h1 : (∏ α : Fin d', n α.succ) * totalMulCount1D (x₁ 0) (x₂ 0) <
          (∏ α : Fin d', n α.succ) * (4 * n 0) :=
        Nat.mul_lt_mul_of_pos_left (totalMulCount1D_sq_lt (hx₁ 0))
          (Finset.prod_pos fun α _ ↦ NeZero.pos (n α.succ))
      have h2 := Nat.mul_le_mul_left (n 0) (mulCountND_sq_le (x₂ := fun α : Fin d' ↦ x₂ α.succ)
        (fun α ↦ hx₁ α.succ))
      rw [mulCountND, Fin.prod_univ_succ]
      calc (∏ α : Fin d', n α.succ) * totalMulCount1D (x₁ 0) (x₂ 0) +
            n 0 * mulCountND (fun α ↦ x₁ α.succ) (fun α ↦ x₂ α.succ)
          < (∏ α : Fin d', n α.succ) * (4 * n 0) +
              n 0 * (4 * d' * ∏ α : Fin d', n α.succ) := Nat.add_lt_add_of_lt_of_le h1 h2
        _ = 4 * (d' + 1) * (n 0 * ∏ α : Fin d', n α.succ) := by ring

/-- Linear addition complexity for `d`-dimensional `fastMulVecND` on `n₁ = n₂ = n`:
`addCountND ≤ 3 * d * ∏ α, n α`. -/
theorem addCountND_sq_le : ∀ {d : ℕ} {n : Fin d → ℕ} {x₁ x₂ : (α : Fin d) → Fin (n α) → ℝ},
    (∀ α, Monotone (x₁ α)) → addCountND x₁ x₂ ≤ 3 * d * ∏ α : Fin d, n α
  | 0, _, _, _, _ => by simp [addCountND]
  | d + 1, n, x₁, x₂, hx₁ => by
      have h0 := totalAddCount1D_sq_le (y := x₂ 0) (hx₁ 0)
      have hih := addCountND_sq_le (fun α ↦ hx₁ α.succ) (x₂ := fun α ↦ x₂ α.succ)
      rw [addCountND, Fin.prod_univ_succ]
      calc (∏ α : Fin d, n α.succ) * totalAddCount1D (x₁ 0) (x₂ 0) +
            n 0 * addCountND (fun α ↦ x₁ α.succ) (fun α ↦ x₂ α.succ)
          ≤ (∏ α : Fin d, n α.succ) * (3 * n 0) + n 0 * (3 * d * ∏ α : Fin d, n α.succ) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ h0) (Nat.mul_le_mul_left _ hih)
        _ = 3 * (d + 1) * (n 0 * ∏ α : Fin d, n α.succ) := by ring

end TensorND

/-! ### 6. Benchmark Witnesses in 2D and 3D -/

section Witnesses

private theorem strictMono_vec2 {a b : ℝ} (h : a < b) : StrictMono ![a, b] := by
  rw [StrictMono, Fin.forall_fin_two]; simp [Fin.forall_fin_two, h]

private theorem strictMono_vec3 {a b c : ℝ} (h1 : a < b) (h2 : b < c) : StrictMono ![a, b, c] := by
  intro i j hij; fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | exact h1 | exact h2 | exact h1.trans h2

/-- Verification of 2D fast matvec and operation counts on `(exX, exY) × (exX, exY)`. -/
theorem ex2D_matvec_and_counts (ε : ℝ) (Ψ : Matrix (Fin 5) (Fin 5) ℝ) :
    fastMulVec2D exX exY exX exY ε Ψ = kernel2D exX exY exX exY ε *ᵥ Ψ.vec ∧
      mulCount2D exX exY exX exY = 180 ∧ mulCount2D exX exY exX exY < 8 * (5 * 5) ∧
      addCount2D exX exY exX exY = 150 ∧ addCount2D exX exY exX exY ≤ 6 * (5 * 5) := by
  have h1 := fastMulVec2D_eq_mulVec exX_strictMono.monotone exY_strictMono
    exX_strictMono.monotone exY_strictMono ε Ψ
  have hmul : mulCount2D exX exY exX exY = 180 := by rw [mulCount2D_def, ex_mulCount.2.2.1]
  have hadd : addCount2D exX exY exX exY = 150 := by
    rw [addCount2D_def, ex_addCount_boundary.2.2.1]
  exact ⟨h1, hmul, by omega, hadd, by omega⟩

/-- Non-vacuity witness for 2D FINOM convergence on the 5 × 5 non-uniform product mesh with
uniform probability marginals and `ε = 1`. -/
theorem ex2D_finom_converges :
    let u : Matrix (Fin 5) (Fin 5) ℝ := initScaling2D 5 5
    ∃ (P : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (φ ψ : Fin 5 × Fin 5 → ℝ),
      (∀ ik, 0 < φ ik) ∧ (∀ jl, 0 < ψ jl) ∧
      Matrix.IsDiagonalScaling P (kernel2D exX exY exX exY 1) φ ψ ∧
      Matrix.HasMarginals P u.vec u.vec ∧
      Filter.Tendsto (fun n ↦
        let Φn := (fun Φ ↦ (finomStep2D exX exY exX exY 1 u u Φ).1)^[n] u
        let res := finomStep2D exX exY exX exY 1 u u Φn
        Matrix.diagonal res.1.vec * kernel2D exX exY exX exY 1 * Matrix.diagonal res.2.vec)
        Filter.atTop (nhds P) :=
  finomStep2D_iterate_plan_tendsto exX_strictMono exY_strictMono exX_strictMono exY_strictMono 1
    (fun k i ↦ initScaling2D_pos k i) (fun l j ↦ initScaling2D_pos l j) rfl

/-- 3D non-uniform tensor mesh witness on `(2 × 3 × 5)` grid points verifying `fastMulVecND`
exactness and the `O(3 * 30)` linear operation bounds. -/
theorem ex3D_tensor_witness (ε : ℝ) (ψ : ((α : Fin 3) → Fin (![2, 3, 5] α)) → ℝ) :
    let n : Fin 3 → ℕ := ![2, 3, 5]
    let x₁ : (α : Fin 3) → Fin (n α) → ℝ := fun α ↦ match α with
      | ⟨0, _⟩ => ![0, 2]
      | ⟨1, _⟩ => ![1, 3, 7]
      | ⟨2, _⟩ => exX
    let x₂ : (α : Fin 3) → Fin (n α) → ℝ := fun α ↦ match α with
      | ⟨0, _⟩ => ![1, 4]
      | ⟨1, _⟩ => ![0, 4, 6]
      | ⟨2, _⟩ => exY
    @fastMulVecND 3 n n (fun α ↦ by fin_cases α <;> exact ⟨by decide⟩) x₁ x₂ ε ψ =
        kernelND x₁ x₂ ε *ᵥ ψ ∧
      mulCountND x₁ x₂ < 4 * 3 * ∏ α : Fin 3, n α ∧
      addCountND x₁ x₂ ≤ 3 * 3 * ∏ α : Fin 3, n α := by
  intro n x₁ x₂
  have hne : ∀ α : Fin 3, NeZero (n α) := fun α ↦ by fin_cases α <;> exact ⟨by decide⟩
  have hx₁ : ∀ α, StrictMono (x₁ α) := fun α ↦ by
    fin_cases α
    · exact strictMono_vec2 (by norm_num)
    · exact strictMono_vec3 (by norm_num) (by norm_num)
    · exact exX_strictMono
  have hx₂ : ∀ α, StrictMono (x₂ α) := fun α ↦ by
    fin_cases α
    · exact strictMono_vec2 (by norm_num)
    · exact strictMono_vec3 (by norm_num) (by norm_num)
    · exact exY_strictMono
  exact ⟨@fastMulVecND_eq_mulVec 3 n n hne x₁ x₂ (fun α ↦ (hx₁ α).monotone) hx₂ ε ψ,
    @mulCountND_sq_lt 3 (by omega) n hne x₁ x₂ (fun α ↦ (hx₁ α).monotone),
    addCountND_sq_le (fun α ↦ (hx₁ α).monotone)⟩

end Witnesses

end Papers.arxiv_2605_26659
