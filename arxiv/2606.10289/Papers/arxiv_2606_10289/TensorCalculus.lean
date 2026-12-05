module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clark Taylor, "Improved Representation of
   Matrix Lie Group Operations through Tensor Notation", arXiv:2606.10289 (v1),
   https://arxiv.org/abs/2606.10289. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tensor Contraction, Einstein Summation Calculus, and Linear Matrix Subspace Projection

This module formalizes Section II of Clark N. Taylor, *Improved
Representation of Matrix Lie Group Operations through Tensor Notation* (`arXiv:2606.10289v1`):

1. **Tensor Contraction and Element-Wise Multiplication** (Section II.A–B):
   - Contraction and element-wise multiplication across shared dimensions of 3D and 2D tensors
     (`contractDim2_2`, `elemMulDim2_2`, `contractDim2_1`, `elemMulDim2_1`, `contractDim3_1`,
     `elemMulDim3_1`, `contractDim1_2`, `elemMulDim1_2`), covering Equations (2)–(3) and Table II.
   - Matrix multiplication as tensor contraction (`matrixMul_apply_eq_contract`), the bivariate
     chain rule as contraction of partial derivatives (`hasDerivAt_comp_pair_eq_contract`,
     Equation (4)), and the four Einstein-notation matrix product identities in both factor
     orderings (`matrixMul_einstein_left`, `matrixMul_einstein_right`,
     `matrixMul_swap_einstein_left`, `matrixMul_swap_einstein_right`,
     `transposeMul_einstein_left`, `transposeMul_einstein_right`,
     `swapTransposeMul_einstein_left`, `swapTransposeMul_einstein_right`, Table III
     `\label{tab:matrixTensorNotation}`).
2. **Derivatives of Contracted and Element-Wise Multiplied Tensors** (Section II.C):
   - General tensor contraction/element-wise product `tensorContractElem` over arbitrary index sets
     $\mathcal{I}, \mathcal{J}, \mathcal{K}, \mathcal{L}$ (Equations (5) and (7)).
   - Product-rule differentiation of `tensorContractElem` with respect to an arbitrary parameter
     tensor $\mathcal{D}_{\mathcal{M}}$ (`hasDerivAt_tensorContractElem`,
     `hasFDerivAt_tensorContractElem`, Property 1 `\label{prop:simpleMatrixDeriv}`, Equations
     (6) and (8)).
   - Single-factor specializations when one factor is independent of $\mathcal{D}$
     (`hasDerivAt_tensorContractElem_left`, `hasFDerivAt_tensorContractElem_left`,
     `hasDerivAt_tensorContractElem_right`, `hasFDerivAt_tensorContractElem_right`, Corollary 1
     `\label{c:singleDeriv}`, Equation (9)) and the linear matrix equation derivatives of
     $\bm{x} = \bm{A}\bm{V}\bm{B}\bm{y}$ (`hasDerivAt_quadMatrixVec`, `hasDerivAt_quadMatrixVec_y`,
     Equation (1) `\label{eq:matrixDerivEq}` and Graphical Abstract).
3. **Linear Matrix Subspace Synthesis and Least-Squares Projection** (Section II.D
   `\label{ss:projection}`):
   - Basis synthesis operator `tensorSynthesize` ($\bm{V}_{jk} = v_i \mathcal{B}_{ijk}$,
     Equation (10)) and its linear map `tensorSynthesizeLinear`.
   - Basis Gram/projection matrix `basisGramMatrix` ($\bm{P}_{ij} = \mathcal{B}_{ikl}
     \mathcal{B}_{jkl}$, Equation (13) `\label{eq:projMatrix}`), symmetry, trace identity, positive
     semidefiniteness, and positive definiteness / invertibility under linear independence.
   - Orthonormal basis predicate `IsOrthonormalBasisTensor` (Equation (12)), orthonormal projection
     `tensorProjectOrthonormal`, general projection `tensorProject` ($v^*_i =
     (\bm{P}^{-1})_{ij}\mathcal{B}_{jkl}\bm{M}_{kl}$, Equation (14) `\label{eq:matrixProjection}`),
     completed-square least-squares optimality and uniqueness for `subspaceLeastSquaresObj`
     (Equation (11)), exact recovery on the spanned subspace, equivalence with the vectorized
     Moore–Penrose pseudoinverse `Matrix.pinv`, and concrete $3 \times 3$ skew-symmetric and
     $2 \times 2$ symmetric basis benchmarks (`sec2SkewBasis`, `sec2SymmBasis`).

## Main declarations

- `Papers.arxiv_2606_10289.contractDim2_2`, `Papers.arxiv_2606_10289.elemMulDim2_2`,
  `Papers.arxiv_2606_10289.contractDim2_1`, `Papers.arxiv_2606_10289.elemMulDim2_1`,
  `Papers.arxiv_2606_10289.contractDim3_1`, `Papers.arxiv_2606_10289.elemMulDim3_1`,
  `Papers.arxiv_2606_10289.contractDim1_2`, `Papers.arxiv_2606_10289.elemMulDim1_2`
- `Papers.arxiv_2606_10289.matrixMul_apply_eq_contract`,
  `Papers.arxiv_2606_10289.hasDerivAt_comp_pair_eq_contract`,
  `Papers.arxiv_2606_10289.matrixMul_einstein_left`,
  `Papers.arxiv_2606_10289.matrixMul_einstein_right`,
  `Papers.arxiv_2606_10289.matrixMul_swap_einstein_left`,
  `Papers.arxiv_2606_10289.matrixMul_swap_einstein_right`,
  `Papers.arxiv_2606_10289.transposeMul_einstein_left`,
  `Papers.arxiv_2606_10289.transposeMul_einstein_right`,
  `Papers.arxiv_2606_10289.swapTransposeMul_einstein_left`,
  `Papers.arxiv_2606_10289.swapTransposeMul_einstein_right`
- `Papers.arxiv_2606_10289.tensorContractElem`,
  `Papers.arxiv_2606_10289.hasDerivAt_tensorContractElem`,
  `Papers.arxiv_2606_10289.hasFDerivAt_tensorContractElem`,
  `Papers.arxiv_2606_10289.hasDerivAt_tensorContractElem_left`,
  `Papers.arxiv_2606_10289.hasFDerivAt_tensorContractElem_left`,
  `Papers.arxiv_2606_10289.hasDerivAt_tensorContractElem_right`,
  `Papers.arxiv_2606_10289.hasFDerivAt_tensorContractElem_right`,
  `Papers.arxiv_2606_10289.hasDerivAt_quadMatrixVec`,
  `Papers.arxiv_2606_10289.hasDerivAt_quadMatrixVec_y`
- `Papers.arxiv_2606_10289.tensorSynthesize`,
  `Papers.arxiv_2606_10289.tensorSynthesizeLinear`,
  `Papers.arxiv_2606_10289.basisGramMatrix`,
  `Papers.arxiv_2606_10289.IsOrthonormalBasisTensor`,
  `Papers.arxiv_2606_10289.tensorProjectOrthonormal`,
  `Papers.arxiv_2606_10289.tensorProject`,
  `Papers.arxiv_2606_10289.tensorProjectLinear`,
  `Papers.arxiv_2606_10289.subspaceLeastSquaresObj`,
  `Papers.arxiv_2606_10289.subspaceLeastSquaresObj_eq_add_quadForm`,
  `Papers.arxiv_2606_10289.subspaceLeastSquaresObj_tensorProject_le`,
  `Papers.arxiv_2606_10289.subspaceLeastSquaresObj_eq_min_iff`,
  `Papers.arxiv_2606_10289.tensorProject_tensorSynthesize`,
  `Papers.arxiv_2606_10289.tensorSynthesize_tensorProject_of_mem_span`,
  `Papers.arxiv_2606_10289.basisVecMatrix`,
  `Papers.arxiv_2606_10289.vecOfMatrix`,
  `Papers.arxiv_2606_10289.tensorProject_eq_pinv_mulVec`,
  `Papers.arxiv_2606_10289.sec2SkewBasis`,
  `Papers.arxiv_2606_10289.sec2SymmBasis`

## Source correspondence

- `main.tex` (`arXiv:2606.10289v1`), Section I and Section II:
  - `\label{eq:matrixDerivEq}` (lines 75–78) and Graphical Abstract (line 855):
    `hasDerivAt_quadMatrixVec`, `hasDerivAt_quadMatrixVec_y`.
  - Section II.A, Equations (2)–(4) (lines 139–186): `contractDim2_2`, `elemMulDim2_2`,
    `matrixMul_apply_eq_contract`, `hasDerivAt_comp_pair_eq_contract`.
  - Section II.B, Table II (`\label{tab:einstein_example}`, lines 187–200): `contractDim2_1`,
    `elemMulDim2_1`, `contractDim3_1`, `elemMulDim3_1`, `contractDim1_2`, `elemMulDim1_2`.
  - Section II.B, Table III (`\label{tab:matrixTensorNotation}`, lines 202–218):
    `matrixMul_einstein_left`, `matrixMul_einstein_right`, `matrixMul_swap_einstein_left`,
    `matrixMul_swap_einstein_right`, `transposeMul_einstein_left`, `transposeMul_einstein_right`,
    `swapTransposeMul_einstein_left`, `swapTransposeMul_einstein_right`.
  - Section II.C, Property 1 (`\label{prop:simpleMatrixDeriv}`, lines 226–251) and Corollary 1
    (`\label{c:singleDeriv}`, lines 253–262): `tensorContractElem`,
    `hasDerivAt_tensorContractElem`, `hasFDerivAt_tensorContractElem`,
    `hasDerivAt_tensorContractElem_left`, `hasFDerivAt_tensorContractElem_left`,
    `hasDerivAt_tensorContractElem_right`, `hasFDerivAt_tensorContractElem_right`.
  - Section II.D (`\label{ss:projection}`, lines 264–327), Equations (10)–(14): `tensorSynthesize`,
    `tensorSynthesizeLinear`, `basisGramMatrix`, `IsOrthonormalBasisTensor`,
    `tensorProjectOrthonormal`, `tensorProject`, `tensorProjectLinear`, `subspaceLeastSquaresObj`,
    `subspaceLeastSquaresObj_eq_add_quadForm`, `subspaceLeastSquaresObj_tensorProject_le`,
    `subspaceLeastSquaresObj_eq_min_iff`, `tensorProject_tensorSynthesize`,
    `tensorSynthesize_tensorProject_of_mem_span`, `tensorProject_eq_pinv_mulVec`, `sec2SkewBasis`,
    `mem_span_sec2SkewBasis_iff`, `tensorProject_sec2SkewBasis`, `sec2SymmBasis`,
    `mem_span_sec2SymmBasis_iff`, `tensorProject_sec2SymmBasis`.

## Formalization Notes

None. (In Equations (6) and (9), the display subscript $\mathcal{B}_{\mathcal{IJL}}$ is a
typographical slip for $\mathcal{B}_{\mathcal{IKL}}$, which is written explicitly as
$\mathcal{B}_{\bar{\mathcal{I}}\bar{\mathcal{K}}\bar{\mathcal{L}}}$ in the proof Equation (8).)
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2606_10289

/-! ### 1. Tensor Contraction, Element-Wise Multiplication, and Einstein Summation -/

section TensorOperations

variable {ι₁ ι₂ ι₃ ι₄ R : Type*} [CommSemiring R]

/-- Contraction of the second dimension of an order-3 tensor `T : ι₁ → ι₂ → ι₃ → R` with the
second dimension of an order-2 tensor `U : ι₄ → ι₂ → R`, producing an order-3 tensor indexed by
`ι₁ → ι₃ → ι₄ → R`. -/
def contractDim2_2 [Fintype ι₂] (T : ι₁ → ι₂ → ι₃ → R) (U : ι₄ → ι₂ → R)
    (i : ι₁) (k : ι₃) (l : ι₄) : R :=
  ∑ j : ι₂, T i j k * U l j

/-- Definitional unfolding of `contractDim2_2`. -/
theorem contractDim2_2_def [Fintype ι₂] (T : ι₁ → ι₂ → ι₃ → R) (U : ι₄ → ι₂ → R) :
    contractDim2_2 T U = fun i k l ↦ ∑ j : ι₂, T i j k * U l j :=
  rfl

@[simp, grind =]
theorem contractDim2_2_apply [Fintype ι₂] (T : ι₁ → ι₂ → ι₃ → R) (U : ι₄ → ι₂ → R)
    (i : ι₁) (k : ι₃) (l : ι₄) :
    contractDim2_2 T U i k l = ∑ j : ι₂, T i j k * U l j :=
  rfl

/-- Element-wise multiplication across the second dimension of an order-3 tensor
`T : ι₁ → ι₂ → ι₃ → R` and the second dimension of an order-2 tensor `U : ι₄ → ι₂ → R`,
producing an order-4 tensor indexed by `ι₁ → ι₂ → ι₃ → ι₄ → R`. -/
def elemMulDim2_2 (T : ι₁ → ι₂ → ι₃ → R) (U : ι₄ → ι₂ → R)
    (i : ι₁) (j : ι₂) (k : ι₃) (l : ι₄) : R :=
  T i j k * U l j

/-- Definitional unfolding of `elemMulDim2_2`. -/
theorem elemMulDim2_2_def (T : ι₁ → ι₂ → ι₃ → R) (U : ι₄ → ι₂ → R) :
    elemMulDim2_2 T U = fun i j k l ↦ T i j k * U l j :=
  rfl

@[simp, grind =]
theorem elemMulDim2_2_apply (T : ι₁ → ι₂ → ι₃ → R) (U : ι₄ → ι₂ → R)
    (i : ι₁) (j : ι₂) (k : ι₃) (l : ι₄) :
    elemMulDim2_2 T U i j k l = T i j k * U l j :=
  rfl

/-- Contraction of the second dimension of `T` acts by summing `elemMulDim2_2 T U` over the shared
dimension index `j`. -/
theorem contractDim2_2_eq_sum_elemMulDim2_2 [Fintype ι₂] (T : ι₁ → ι₂ → ι₃ → R)
    (U : ι₄ → ι₂ → R) (i : ι₁) (k : ι₃) (l : ι₄) :
    contractDim2_2 T U i k l = ∑ j : ι₂, elemMulDim2_2 T U i j k l :=
  rfl

/-- Contraction of the second dimension of `T : ι₁ → ι₂ → ι₃ → R` with the first dimension of
`U : ι₂ → ι₄ → R`, corresponding to the Einstein expression `V_{ikl} = T_{ijk} U_{jl}`. -/
def contractDim2_1 [Fintype ι₂] (T : ι₁ → ι₂ → ι₃ → R) (U : ι₂ → ι₄ → R)
    (i : ι₁) (k : ι₃) (l : ι₄) : R :=
  ∑ j : ι₂, T i j k * U j l

/-- Definitional unfolding of `contractDim2_1`. -/
theorem contractDim2_1_def [Fintype ι₂] (T : ι₁ → ι₂ → ι₃ → R) (U : ι₂ → ι₄ → R) :
    contractDim2_1 T U = fun i k l ↦ ∑ j : ι₂, T i j k * U j l :=
  rfl

@[simp, grind =]
theorem contractDim2_1_apply [Fintype ι₂] (T : ι₁ → ι₂ → ι₃ → R) (U : ι₂ → ι₄ → R)
    (i : ι₁) (k : ι₃) (l : ι₄) :
    contractDim2_1 T U i k l = ∑ j : ι₂, T i j k * U j l :=
  rfl

/-- Element-wise multiplication of the second dimension of `T : ι₁ → ι₂ → ι₃ → R` with the first
dimension of `U : ι₂ → ι₄ → R`, corresponding to `V_{ijkl} = T_{ijk} U_{jl}`. -/
def elemMulDim2_1 (T : ι₁ → ι₂ → ι₃ → R) (U : ι₂ → ι₄ → R)
    (i : ι₁) (j : ι₂) (k : ι₃) (l : ι₄) : R :=
  T i j k * U j l

/-- Definitional unfolding of `elemMulDim2_1`. -/
theorem elemMulDim2_1_def (T : ι₁ → ι₂ → ι₃ → R) (U : ι₂ → ι₄ → R) :
    elemMulDim2_1 T U = fun i j k l ↦ T i j k * U j l :=
  rfl

@[simp, grind =]
theorem elemMulDim2_1_apply (T : ι₁ → ι₂ → ι₃ → R) (U : ι₂ → ι₄ → R)
    (i : ι₁) (j : ι₂) (k : ι₃) (l : ι₄) :
    elemMulDim2_1 T U i j k l = T i j k * U j l :=
  rfl

/-- Contraction of the third dimension of `T : ι₁ → ι₂ → ι₃ → R` with the first dimension of
`U : ι₃ → ι₄ → R`, corresponding to the Einstein expression `V_{ijl} = T_{ijk} U_{kl}`. -/
def contractDim3_1 [Fintype ι₃] (T : ι₁ → ι₂ → ι₃ → R) (U : ι₃ → ι₄ → R)
    (i : ι₁) (j : ι₂) (l : ι₄) : R :=
  ∑ k : ι₃, T i j k * U k l

/-- Definitional unfolding of `contractDim3_1`. -/
theorem contractDim3_1_def [Fintype ι₃] (T : ι₁ → ι₂ → ι₃ → R) (U : ι₃ → ι₄ → R) :
    contractDim3_1 T U = fun i j l ↦ ∑ k : ι₃, T i j k * U k l :=
  rfl

@[simp, grind =]
theorem contractDim3_1_apply [Fintype ι₃] (T : ι₁ → ι₂ → ι₃ → R) (U : ι₃ → ι₄ → R)
    (i : ι₁) (j : ι₂) (l : ι₄) :
    contractDim3_1 T U i j l = ∑ k : ι₃, T i j k * U k l :=
  rfl

/-- Element-wise multiplication of the third dimension of `T : ι₁ → ι₂ → ι₃ → R` with the first
dimension of `U : ι₃ → ι₄ → R`, corresponding to `V_{ijkl} = T_{ijk} U_{kl}`. -/
def elemMulDim3_1 (T : ι₁ → ι₂ → ι₃ → R) (U : ι₃ → ι₄ → R)
    (i : ι₁) (j : ι₂) (k : ι₃) (l : ι₄) : R :=
  T i j k * U k l

/-- Definitional unfolding of `elemMulDim3_1`. -/
theorem elemMulDim3_1_def (T : ι₁ → ι₂ → ι₃ → R) (U : ι₃ → ι₄ → R) :
    elemMulDim3_1 T U = fun i j k l ↦ T i j k * U k l :=
  rfl

@[simp, grind =]
theorem elemMulDim3_1_apply (T : ι₁ → ι₂ → ι₃ → R) (U : ι₃ → ι₄ → R)
    (i : ι₁) (j : ι₂) (k : ι₃) (l : ι₄) :
    elemMulDim3_1 T U i j k l = T i j k * U k l :=
  rfl

/-- Contraction of the first dimension of `T : ι₁ → ι₂ → ι₃ → R` with the second dimension of
`U : ι₄ → ι₁ → R`, corresponding to the Einstein expression `V_{jkl} = T_{ijk} U_{li}`. -/
def contractDim1_2 [Fintype ι₁] (T : ι₁ → ι₂ → ι₃ → R) (U : ι₄ → ι₁ → R)
    (j : ι₂) (k : ι₃) (l : ι₄) : R :=
  ∑ i : ι₁, T i j k * U l i

/-- Definitional unfolding of `contractDim1_2`. -/
theorem contractDim1_2_def [Fintype ι₁] (T : ι₁ → ι₂ → ι₃ → R) (U : ι₄ → ι₁ → R) :
    contractDim1_2 T U = fun j k l ↦ ∑ i : ι₁, T i j k * U l i :=
  rfl

@[simp, grind =]
theorem contractDim1_2_apply [Fintype ι₁] (T : ι₁ → ι₂ → ι₃ → R) (U : ι₄ → ι₁ → R)
    (j : ι₂) (k : ι₃) (l : ι₄) :
    contractDim1_2 T U j k l = ∑ i : ι₁, T i j k * U l i :=
  rfl

/-- Element-wise multiplication of the first dimension of `T : ι₁ → ι₂ → ι₃ → R` with the second
dimension of `U : ι₄ → ι₁ → R`, corresponding to `V_{ijkl} = T_{ijk} U_{li}`. -/
def elemMulDim1_2 (T : ι₁ → ι₂ → ι₃ → R) (U : ι₄ → ι₁ → R)
    (i : ι₁) (j : ι₂) (k : ι₃) (l : ι₄) : R :=
  T i j k * U l i

/-- Definitional unfolding of `elemMulDim1_2`. -/
theorem elemMulDim1_2_def (T : ι₁ → ι₂ → ι₃ → R) (U : ι₄ → ι₁ → R) :
    elemMulDim1_2 T U = fun i j k l ↦ T i j k * U l i :=
  rfl

@[simp, grind =]
theorem elemMulDim1_2_apply (T : ι₁ → ι₂ → ι₃ → R) (U : ι₄ → ι₁ → R)
    (i : ι₁) (j : ι₂) (k : ι₃) (l : ι₄) :
    elemMulDim1_2 T U i j k l = T i j k * U l i :=
  rfl

/-- Matrix multiplication of `T : Matrix ι₁ ι₂ R` and `U : Matrix ι₂ ι₃ R` coincides with 2D tensor
contraction over the shared inner index `j : ι₂`. -/
theorem matrixMul_apply_eq_contract [Fintype ι₂] (T : Matrix ι₁ ι₂ R) (U : Matrix ι₂ ι₃ R)
    (i : ι₁) (k : ι₃) :
    (T * U) i k = ∑ j : ι₂, T i j * U j k :=
  Matrix.mul_apply

/-- Einstein notation identity `(A * B)_{ik} = A_{ij} B_{jk}` with `A` placed first. -/
theorem matrixMul_einstein_left [Fintype ι₂] (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₃ R)
    (i : ι₁) (k : ι₃) :
    (A * B) i k = ∑ j : ι₂, A i j * B j k :=
  Matrix.mul_apply

/-- Einstein notation identity `(A * B)_{ik} = B_{jk} A_{ij}` with `B` placed first. -/
theorem matrixMul_einstein_right [Fintype ι₂] (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₃ R)
    (i : ι₁) (k : ι₃) :
    (A * B) i k = ∑ j : ι₂, B j k * A i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (A i j) (B j k)

/-- Einstein notation identity `(B * A)_{ik} = A_{jk} B_{ij}` with `A` placed first. -/
theorem matrixMul_swap_einstein_left [Fintype ι₂] (A : Matrix ι₂ ι₃ R) (B : Matrix ι₁ ι₂ R)
    (i : ι₁) (k : ι₃) :
    (B * A) i k = ∑ j : ι₂, A j k * B i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (B i j) (A j k)

/-- Einstein notation identity `(B * A)_{ik} = B_{ij} A_{jk}` with `B` placed first. -/
theorem matrixMul_swap_einstein_right [Fintype ι₂] (A : Matrix ι₂ ι₃ R) (B : Matrix ι₁ ι₂ R)
    (i : ι₁) (k : ι₃) :
    (B * A) i k = ∑ j : ι₂, B i j * A j k :=
  Matrix.mul_apply

/-- Einstein notation identity `(Aᵀ * B)_{ik} = A_{ji} B_{jk}` with `A` placed first. -/
theorem transposeMul_einstein_left [Fintype ι₂] (A : Matrix ι₂ ι₁ R) (B : Matrix ι₂ ι₃ R)
    (i : ι₁) (k : ι₃) :
    (Aᵀ * B) i k = ∑ j : ι₂, A j i * B j k :=
  Matrix.mul_apply

/-- Einstein notation identity `(Aᵀ * B)_{ik} = B_{jk} A_{ji}` with `B` placed first. -/
theorem transposeMul_einstein_right [Fintype ι₂] (A : Matrix ι₂ ι₁ R) (B : Matrix ι₂ ι₃ R)
    (i : ι₁) (k : ι₃) :
    (Aᵀ * B) i k = ∑ j : ι₂, B j k * A j i := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (A j i) (B j k)

/-- Einstein notation identity `(Bᵀ * A)_{ik} = A_{jk} B_{ji}` with `A` placed first. -/
theorem swapTransposeMul_einstein_left [Fintype ι₂] (A : Matrix ι₂ ι₃ R) (B : Matrix ι₂ ι₁ R)
    (i : ι₁) (k : ι₃) :
    (Bᵀ * A) i k = ∑ j : ι₂, A j k * B j i := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (B j i) (A j k)

/-- Einstein notation identity `(Bᵀ * A)_{ik} = B_{ji} A_{jk}` with `B` placed first. -/
theorem swapTransposeMul_einstein_right [Fintype ι₂] (A : Matrix ι₂ ι₃ R) (B : Matrix ι₂ ι₁ R)
    (i : ι₁) (k : ι₃) :
    (Bᵀ * A) i k = ∑ j : ι₂, B j i * A j k :=
  Matrix.mul_apply

end TensorOperations

section ChainRuleContraction

/-- For a composite function `h(x) = f(g₁(x), g₂(x))` chaining `g : ℝ → ℝ × ℝ` into `f : ℝ × ℝ → ℝ`,
the total derivative `dh/dx` is the dot-product contraction
`(∂f/∂u) * (dg₁/dx) + (∂f/∂v) * (dg₂/dx)`. -/
theorem hasDerivAt_comp_pair_eq_contract {f : ℝ × ℝ → ℝ} {g₁ g₂ : ℝ → ℝ}
    {df : ℝ × ℝ →L[ℝ] ℝ} {dg₁ dg₂ : ℝ} {x : ℝ}
    (hf : HasFDerivAt f df (g₁ x, g₂ x))
    (hg₁ : HasDerivAt g₁ dg₁ x) (hg₂ : HasDerivAt g₂ dg₂ x) :
    HasDerivAt (fun t ↦ f (g₁ t, g₂ t))
      (df (1, 0) * dg₁ + df (0, 1) * dg₂) x := by
  have hg : HasDerivAt (fun t ↦ (g₁ t, g₂ t)) (dg₁, dg₂) x := hg₁.prodMk hg₂
  have hcomp : HasDerivAt (fun t ↦ f (g₁ t, g₂ t)) (df (dg₁, dg₂)) x :=
    hf.comp_hasDerivAt x hg
  have hdecomp : (dg₁, dg₂) = dg₁ • ((1 : ℝ), (0 : ℝ)) + dg₂ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hdf : df (dg₁, dg₂) = df (1, 0) * dg₁ + df (0, 1) * dg₂ := by
    calc df (dg₁, dg₂)
        = df (dg₁ • (1, 0) + dg₂ • (0, 1)) := congrArg df hdecomp
      _ = dg₁ • df (1, 0) + dg₂ • df (0, 1) := by rw [map_add, map_smul, map_smul]
      _ = df (1, 0) * dg₁ + df (0, 1) * dg₂ := by simp [smul_eq_mul, mul_comm]
  rwa [hdf] at hcomp

end ChainRuleContraction

/-! ### 2. Derivatives of General Contracted and Element-Wise Multiplied Tensors -/

section TensorDerivatives

variable {I J K L M R : Type*}

/-- General tensor contraction and element-wise multiplication operation
`A_{i,j,l} = ∑ k, B_{i,k,l} * C_{j,k,l}`, where `I` indexes dimensions unique to `B`, `J` indexes
dimensions unique to `C`, `K` indexes dimensions across which contraction is performed, and `L`
indexes dimensions across which element-wise multiplication occurs. -/
def tensorContractElem [CommSemiring R] [Fintype K]
    (B : I → K → L → R) (C : J → K → L → R) (i : I) (j : J) (l : L) : R :=
  ∑ k : K, B i k l * C j k l

/-- Definitional unfolding of `tensorContractElem`. -/
theorem tensorContractElem_def [CommSemiring R] [Fintype K]
    (B : I → K → L → R) (C : J → K → L → R) :
    tensorContractElem B C = fun i j l ↦ ∑ k : K, B i k l * C j k l :=
  rfl

@[simp, grind =]
theorem tensorContractElem_apply [CommSemiring R] [Fintype K]
    (B : I → K → L → R) (C : J → K → L → R) (i : I) (j : J) (l : L) :
    tensorContractElem B C i j l = ∑ k : K, B i k l * C j k l :=
  rfl

/-- Product rule for differentiating a general contracted and element-wise multiplied tensor
`A(D)_{i,j,l} = ∑ k, B(D)_{i,k,l} * C(D)_{j,k,l}` along a parameter coordinate `D_m`:
`∂A_{i,j,l}/∂D_m = ∑ k, (∂B_{i,k,l}/∂D_m * C_{j,k,l} + B_{i,k,l} * ∂C_{j,k,l}/∂D_m)`. -/
theorem hasDerivAt_tensorContractElem [Fintype K] [DecidableEq M]
    {B : (M → ℝ) → I → K → L → ℝ} {C : (M → ℝ) → J → K → L → ℝ}
    {dB : I → K → L → M → ℝ} {dC : J → K → L → M → ℝ}
    {D : M → ℝ} (i : I) (j : J) (l : L) (m : M)
    (hB : ∀ k : K, HasDerivAt (fun t : ℝ ↦ B (D + t • Pi.single m 1) i k l) (dB i k l m) 0)
    (hC : ∀ k : K, HasDerivAt (fun t : ℝ ↦ C (D + t • Pi.single m 1) j k l) (dC j k l m) 0) :
    HasDerivAt
      (fun t : ℝ ↦ tensorContractElem (B (D + t • Pi.single m 1)) (C (D + t • Pi.single m 1)) i j l)
      (tensorContractElem (fun i' k l' ↦ dB i' k l' m) (C D) i j l +
        tensorContractElem (B D) (fun j' k l' ↦ dC j' k l' m) i j l) 0 := by
  simp only [tensorContractElem_apply, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hmul := (hB k).fun_mul (hC k)
  simpa only [zero_smul, add_zero] using hmul

/-- Fréchet derivative of a general contracted and element-wise multiplied tensor
`A(D)_{i,j,l} = ∑ k, B(D)_{i,k,l} * C(D)_{j,k,l}` with respect to a normed parameter space `E`. -/
theorem hasFDerivAt_tensorContractElem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype K]
    {B : E → I → K → L → ℝ} {C : E → J → K → L → ℝ}
    {dB : I → K → L → (E →L[ℝ] ℝ)} {dC : J → K → L → (E →L[ℝ] ℝ)}
    {D : E} (i : I) (j : J) (l : L)
    (hB : ∀ k : K, HasFDerivAt (fun x : E ↦ B x i k l) (dB i k l) D)
    (hC : ∀ k : K, HasFDerivAt (fun x : E ↦ C x j k l) (dC j k l) D) :
    HasFDerivAt
      (fun x : E ↦ tensorContractElem (B x) (C x) i j l)
      (∑ k : K, (C D j k l • dB i k l + B D i k l • dC j k l)) D := by
  simp only [tensorContractElem_apply]
  refine HasFDerivAt.fun_sum fun k _ ↦ ?_
  simpa only [add_comm] using (hB k).fun_mul (hC k)

/-- When `C` is constant with respect to the parameter `D`, the partial derivative of
`A(D)_{i,j,l} = ∑ k, B(D)_{i,k,l} * C_{j,k,l}` with respect to `D_m` simplifies to the single
contraction `∑ k, (∂B_{i,k,l}/∂D_m) * C_{j,k,l}`. -/
theorem hasDerivAt_tensorContractElem_left [Fintype K] [DecidableEq M]
    {B : (M → ℝ) → I → K → L → ℝ} {dB : I → K → L → M → ℝ}
    (C : J → K → L → ℝ) {D : M → ℝ} (i : I) (j : J) (l : L) (m : M)
    (hB : ∀ k : K, HasDerivAt (fun t : ℝ ↦ B (D + t • Pi.single m 1) i k l) (dB i k l m) 0) :
    HasDerivAt
      (fun t : ℝ ↦ tensorContractElem (B (D + t • Pi.single m 1)) C i j l)
      (tensorContractElem (fun i' k l' ↦ dB i' k l' m) C i j l) 0 := by
  have hmain := hasDerivAt_tensorContractElem (C := fun _ ↦ C)
    (dC := fun _ _ _ _ ↦ 0) i j l m hB (fun k ↦ hasDerivAt_const (0 : ℝ) (C j k l))
  simpa only [tensorContractElem_apply, mul_zero, Finset.sum_const_zero, add_zero] using hmain

/-- Fréchet derivative of `A(D)_{i,j,l} = ∑ k, B(D)_{i,k,l} * C_{j,k,l}` when `C` is constant. -/
theorem hasFDerivAt_tensorContractElem_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype K]
    {B : E → I → K → L → ℝ} {dB : I → K → L → (E →L[ℝ] ℝ)}
    (C : J → K → L → ℝ) {D : E} (i : I) (j : J) (l : L)
    (hB : ∀ k : K, HasFDerivAt (fun x : E ↦ B x i k l) (dB i k l) D) :
    HasFDerivAt
      (fun x : E ↦ tensorContractElem (B x) C i j l)
      (∑ k : K, C j k l • dB i k l) D := by
  have hmain := hasFDerivAt_tensorContractElem (C := fun _ ↦ C)
    (dC := fun _ _ _ ↦ 0) i j l hB (fun k ↦ hasFDerivAt_const (C j k l) D)
  simpa only [smul_zero, add_zero] using hmain

/-- Symmetric right-factor case of Corollary 1: when `B` is constant with respect to the parameter
`D`, the partial derivative of `A(D)_{i,j,l} = ∑ k, B_{i,k,l} * C(D)_{j,k,l}` with respect to
`D_m` simplifies to `∑ k, B_{i,k,l} * (∂C_{j,k,l}/∂D_m)`. -/
theorem hasDerivAt_tensorContractElem_right [Fintype K] [DecidableEq M]
    (B : I → K → L → ℝ) {C : (M → ℝ) → J → K → L → ℝ} {dC : J → K → L → M → ℝ}
    {D : M → ℝ} (i : I) (j : J) (l : L) (m : M)
    (hC : ∀ k : K, HasDerivAt (fun t : ℝ ↦ C (D + t • Pi.single m 1) j k l) (dC j k l m) 0) :
    HasDerivAt
      (fun t : ℝ ↦ tensorContractElem B (C (D + t • Pi.single m 1)) i j l)
      (tensorContractElem B (fun j' k l' ↦ dC j' k l' m) i j l) 0 := by
  have hmain := hasDerivAt_tensorContractElem (B := fun _ ↦ B)
    (dB := fun _ _ _ _ ↦ 0) i j l m (fun k ↦ hasDerivAt_const (0 : ℝ) (B i k l)) hC
  simpa only [tensorContractElem_apply, zero_mul, Finset.sum_const_zero, zero_add] using hmain

/-- Symmetric right-factor Fréchet derivative of `A(D)_{i,j,l} = ∑ k, B_{i,k,l} * C(D)_{j,k,l}`
when `B` is constant. -/
theorem hasFDerivAt_tensorContractElem_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype K]
    (B : I → K → L → ℝ) {C : E → J → K → L → ℝ} {dC : J → K → L → (E →L[ℝ] ℝ)}
    {D : E} (i : I) (j : J) (l : L)
    (hC : ∀ k : K, HasFDerivAt (fun x : E ↦ C x j k l) (dC j k l) D) :
    HasFDerivAt
      (fun x : E ↦ tensorContractElem B (C x) i j l)
      (∑ k : K, B i k l • dC j k l) D := by
  have hmain := hasFDerivAt_tensorContractElem (B := fun _ ↦ B)
    (dB := fun _ _ _ ↦ 0) i j l (fun k ↦ hasFDerivAt_const (B i k l) D) hC
  simpa only [smul_zero, zero_add] using hmain

/-- For the linear matrix equation `x(v) = A * V(v) * B *ᵥ y`, the partial derivative of `x_i`
with respect to `v_j` is the four-factor Einstein contraction
`∑ k, ∑ l, ∑ m, A_{i,k} * (∂V_{k,l}/∂v_j) * B_{l,m} * y_m`. -/
theorem hasDerivAt_quadMatrixVec {ι₁ ι₂ ι₃ ι₄ ι₅ : Type*}
    [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] [DecidableEq ι₅]
    (A : Matrix ι₁ ι₂ ℝ) {V : (ι₅ → ℝ) → Matrix ι₂ ι₃ ℝ}
    {dV : ι₂ → ι₃ → ι₅ → ℝ} (B : Matrix ι₃ ι₄ ℝ) (y : ι₄ → ℝ)
    (v : ι₅ → ℝ) (i : ι₁) (j : ι₅)
    (hV : ∀ (k : ι₂) (l : ι₃),
      HasDerivAt (fun t : ℝ ↦ V (v + t • Pi.single j 1) k l) (dV k l j) 0) :
    HasDerivAt
      (fun t : ℝ ↦ ((A * V (v + t • Pi.single j 1) * B) *ᵥ y) i)
      (∑ k : ι₂, ∑ l : ι₃, ∑ m : ι₄, A i k * dV k l j * B l m * y m) 0 := by
  have hexpand :
      (fun t : ℝ ↦ ((A * V (v + t • Pi.single j 1) * B) *ᵥ y) i) =
        fun t : ℝ ↦ ∑ k : ι₂, ∑ l : ι₃, ∑ m : ι₄,
          A i k * V (v + t • Pi.single j 1) k l * B l m * y m := by
    funext t
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    calc ∑ m : ι₄, (∑ l : ι₃, (∑ k : ι₂, A i k * V (v + t • Pi.single j 1) k l) * B l m) * y m
        = ∑ m : ι₄, ∑ l : ι₃, ∑ k : ι₂, A i k * V (v + t • Pi.single j 1) k l * B l m * y m := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [Finset.sum_mul]
      _ = ∑ l : ι₃, ∑ m : ι₄, ∑ k : ι₂, A i k * V (v + t • Pi.single j 1) k l * B l m * y m :=
          Finset.sum_comm
      _ = ∑ l : ι₃, ∑ k : ι₂, ∑ m : ι₄, A i k * V (v + t • Pi.single j 1) k l * B l m * y m := by
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
      _ = ∑ k : ι₂, ∑ l : ι₃, ∑ m : ι₄, A i k * V (v + t • Pi.single j 1) k l * B l m * y m :=
          Finset.sum_comm
  rw [hexpand]
  refine HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ HasDerivAt.fun_sum fun m _ ↦ ?_
  exact (((hV k l).const_mul (A i k)).mul_const (B l m)).mul_const (y m)

/-- For the linear matrix equation `x(y) = (A * V * B) *ᵥ y`, the partial derivative of `x_i` with
respect to `y_j` is the Jacobian matrix entry `(A * V * B) i j` (Section I, Equation (1)). -/
theorem hasDerivAt_quadMatrixVec_y {ι₁ ι₂ ι₃ ι₄ : Type*}
    [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] [DecidableEq ι₄]
    (A : Matrix ι₁ ι₂ ℝ) (V : Matrix ι₂ ι₃ ℝ) (B : Matrix ι₃ ι₄ ℝ)
    (y : ι₄ → ℝ) (i : ι₁) (j : ι₄) :
    HasDerivAt
      (fun t : ℝ ↦ ((A * V * B) *ᵥ (y + t • Pi.single j 1)) i)
      ((A * V * B) i j) 0 := by
  have hexpand :
      (fun t : ℝ ↦ ((A * V * B) *ᵥ (y + t • Pi.single j 1)) i) =
        fun t : ℝ ↦ ((A * V * B) *ᵥ y) i + t * (A * V * B) i j := by
    funext t
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    simp [Matrix.mulVec, dotProduct]
  rw [hexpand]
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const ((A * V * B) i j)).const_add (((A * V * B) *ᵥ y) i)
  simpa only [id, one_mul] using h1

end TensorDerivatives

/-! ### 3. Linear Matrix Subspace Synthesis, Gram Matrix, and Least-Squares Projection -/

section SubspaceSynthesisAndProjection

variable {ι r c R : Type*}

/-- Synthesis operator mapping a coefficient vector `v : ι → R` and a basis tensor
`B : ι → Matrix r c R` to the matrix `V = ∑ i, v i • B i` with entries
`V_{jk} = ∑ i, v_i B_{ijk}`. -/
def tensorSynthesize [CommSemiring R] [Fintype ι]
    (B : ι → Matrix r c R) (v : ι → R) : Matrix r c R :=
  ∑ i : ι, v i • B i

/-- Definitional unfolding of `tensorSynthesize`. -/
theorem tensorSynthesize_def [CommSemiring R] [Fintype ι]
    (B : ι → Matrix r c R) (v : ι → R) :
    tensorSynthesize B v = ∑ i : ι, v i • B i :=
  rfl

@[simp, grind =]
theorem tensorSynthesize_apply [CommSemiring R] [Fintype ι]
    (B : ι → Matrix r c R) (v : ι → R) (j : r) (k : c) :
    tensorSynthesize B v j k = ∑ i : ι, v i * B i j k := by
  simp [tensorSynthesize_def, Matrix.sum_apply]

@[simp]
theorem tensorSynthesize_zero [CommSemiring R] [Fintype ι] (B : ι → Matrix r c R) :
    tensorSynthesize B 0 = 0 := by
  ext j k
  simp

@[simp]
theorem tensorSynthesize_add [CommSemiring R] [Fintype ι] (B : ι → Matrix r c R)
    (u v : ι → R) :
    tensorSynthesize B (u + v) = tensorSynthesize B u + tensorSynthesize B v := by
  ext j k
  simp [add_mul, Finset.sum_add_distrib]

@[simp]
theorem tensorSynthesize_smul [CommSemiring R] [Fintype ι] (B : ι → Matrix r c R)
    (a : R) (v : ι → R) :
    tensorSynthesize B (a • v) = a • tensorSynthesize B v := by
  ext j k
  simp [mul_assoc, Finset.mul_sum]

@[simp]
theorem tensorSynthesize_single [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (B : ι → Matrix r c R) (i : ι) (a : R) :
    tensorSynthesize B (Pi.single i a) = a • B i := by
  ext j k
  simp [Pi.single_apply]

/-- The synthesis operator `tensorSynthesize B` bundled as an `R`-linear map
`(ι → R) →ₗ[R] Matrix r c R`. -/
def tensorSynthesizeLinear [CommSemiring R] [Fintype ι]
    (B : ι → Matrix r c R) : (ι → R) →ₗ[R] Matrix r c R where
  toFun := tensorSynthesize B
  map_add' := tensorSynthesize_add B
  map_smul' := tensorSynthesize_smul B

/-- Definitional unfolding of `tensorSynthesizeLinear`. -/
theorem tensorSynthesizeLinear_def [CommSemiring R] [Fintype ι]
    (B : ι → Matrix r c R) (v : ι → R) :
    tensorSynthesizeLinear B v = tensorSynthesize B v :=
  rfl

@[simp, grind =]
theorem tensorSynthesizeLinear_apply [CommSemiring R] [Fintype ι]
    (B : ι → Matrix r c R) (v : ι → R) :
    tensorSynthesizeLinear B v = tensorSynthesize B v :=
  rfl

/-- Every synthesized matrix `tensorSynthesize B v` belongs to the `R`-linear span of the basis
matrices `Set.range B`. -/
theorem tensorSynthesize_mem_span [CommSemiring R] [Fintype ι]
    (B : ι → Matrix r c R) (v : ι → R) :
    tensorSynthesize B v ∈ Submodule.span R (Set.range B) := by
  rw [tensorSynthesize_def]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The image of `tensorSynthesizeLinear B` is the `R`-submodule spanned by `Set.range B`. -/
theorem range_tensorSynthesizeLinear [CommRing R] [Fintype ι]
    (B : ι → Matrix r c R) :
    LinearMap.range (tensorSynthesizeLinear B) = Submodule.span R (Set.range B) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact tensorSynthesize_mem_span B v
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    classical
    refine ⟨Pi.single i 1, ?_⟩
    simp

/-- The Gram (or projection) matrix `P` of a basis tensor `B : ι → Matrix r c R`, defined by the
contraction `P_{ij} = ∑ k, ∑ l, B_{ikl} B_{jkl}`. -/
def basisGramMatrix [CommSemiring R] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ ∑ k : r, ∑ l : c, B i k l * B j k l

/-- Definitional unfolding of `basisGramMatrix`. -/
theorem basisGramMatrix_def [CommSemiring R] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) :
    basisGramMatrix B = Matrix.of fun i j ↦ ∑ k : r, ∑ l : c, B i k l * B j k l :=
  rfl

@[simp, grind =]
theorem basisGramMatrix_apply [CommSemiring R] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) (i j : ι) :
    basisGramMatrix B i j = ∑ k : r, ∑ l : c, B i k l * B j k l :=
  rfl

/-- Each entry `P_{ij}` of `basisGramMatrix B` equals the Frobenius trace inner product
`((B i)ᵀ * B j).trace`. -/
theorem basisGramMatrix_apply_eq_trace [CommSemiring R] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) (i j : ι) :
    basisGramMatrix B i j = ((B i)ᵀ * B j).trace := by
  simp only [basisGramMatrix_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The Gram matrix `basisGramMatrix B` is symmetric (`Pᵀ = P`). -/
theorem isSymm_basisGramMatrix [CommSemiring R] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) :
    (basisGramMatrix B).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, basisGramMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- The vectorized basis matrix `basisVecMatrix B : Matrix (r × c) ι R` whose `i`-th column is the
vectorized basis matrix `B i`. -/
def basisVecMatrix (B : ι → Matrix r c R) : Matrix (r × c) ι R :=
  Matrix.of fun p i ↦ B i p.1 p.2

/-- Definitional unfolding of `basisVecMatrix`. -/
theorem basisVecMatrix_def (B : ι → Matrix r c R) :
    basisVecMatrix B = Matrix.of fun p i ↦ B i p.1 p.2 :=
  rfl

@[simp, grind =]
theorem basisVecMatrix_apply (B : ι → Matrix r c R) (p : r × c) (i : ι) :
    basisVecMatrix B p i = B i p.1 p.2 :=
  rfl

/-- Flattens a matrix `M : Matrix r c R` into a vector indexed by `r × c`. -/
def vecOfMatrix (M : Matrix r c R) : r × c → R :=
  fun p ↦ M p.1 p.2

/-- Definitional unfolding of `vecOfMatrix`. -/
theorem vecOfMatrix_def (M : Matrix r c R) :
    vecOfMatrix M = fun p ↦ M p.1 p.2 :=
  rfl

@[simp, grind =]
theorem vecOfMatrix_apply (M : Matrix r c R) (p : r × c) :
    vecOfMatrix M p = M p.1 p.2 :=
  rfl

/-- Multiplying the vectorized basis matrix `basisVecMatrix B` by a coefficient vector `v` yields
the vectorized synthesized matrix `vecOfMatrix (tensorSynthesize B v)`. -/
theorem basisVecMatrix_mulVec [CommSemiring R] [Fintype ι]
    (B : ι → Matrix r c R) (v : ι → R) :
    (basisVecMatrix B) *ᵥ v = vecOfMatrix (tensorSynthesize B v) := by
  ext ⟨j, k⟩
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- The Gram matrix `basisGramMatrix B` factors as `(basisVecMatrix B)ᵀ * basisVecMatrix B`. -/
theorem basisGramMatrix_eq_transpose_mul_basisVecMatrix [CommSemiring R] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) :
    basisGramMatrix B = (basisVecMatrix B)ᵀ * basisVecMatrix B := by
  ext i j
  simp only [basisGramMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    basisVecMatrix_apply, ← Fintype.sum_prod_type']

/-- The quadratic form `v ⬝ᵥ (basisGramMatrix B *ᵥ v)` equals the sum of squares of all entries of
`tensorSynthesize B v`. -/
theorem dotProduct_basisGramMatrix_mulVec [CommRing R] [Fintype ι] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) (v : ι → R) :
    v ⬝ᵥ (basisGramMatrix B *ᵥ v) =
      ∑ j : r, ∑ k : c, (tensorSynthesize B v j k) ^ 2 := by
  rw [basisGramMatrix_eq_transpose_mul_basisVecMatrix, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, basisVecMatrix_mulVec]
  simp only [dotProduct, vecOfMatrix_apply, ← Fintype.sum_prod_type', sq]

/-- Over `ℝ`, `basisGramMatrix B` is positive semidefinite in the matrix order sense. -/
theorem posSemidef_basisGramMatrix_real [Finite ι] [Fintype r] [Fintype c]
    (B : ι → Matrix r c ℝ) :
    (basisGramMatrix B).PosSemidef := by
  rw [basisGramMatrix_eq_transpose_mul_basisVecMatrix]
  exact Matrix.posSemidef_conjTranspose_mul_self (basisVecMatrix B)

/-- When the basis matrices `B : ι → Matrix r c ℝ` are linearly independent over `ℝ`, the Gram
matrix `basisGramMatrix B` is strictly positive definite. -/
theorem posDef_basisGramMatrix_of_linearIndependent [Finite ι] [Fintype r] [Fintype c]
    {B : ι → Matrix r c ℝ} (hB : LinearIndependent ℝ B) :
    (basisGramMatrix B).PosDef := by
  cases nonempty_fintype ι
  rw [basisGramMatrix_eq_transpose_mul_basisVecMatrix]
  refine Matrix.PosDef.conjTranspose_mul_self (basisVecMatrix B) ?_
  intro u v huv
  have hsynth : tensorSynthesize B u = tensorSynthesize B v := by
    ext j k
    have hp := congrFun huv (j, k)
    simpa only [basisVecMatrix_mulVec, vecOfMatrix_apply] using hp
  have hdiff : ∑ i : ι, (u i - v i) • B i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← tensorSynthesize_def, hsynth, sub_self]
  ext i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hB (u - v) hdiff i)

/-- When the basis matrices `B : ι → Matrix r c ℝ` are linearly independent over `ℝ`, the Gram
matrix `basisGramMatrix B` is invertible (`IsUnit (basisGramMatrix B)`). -/
theorem isUnit_basisGramMatrix_of_linearIndependent [Fintype ι] [DecidableEq ι]
    [Fintype r] [Fintype c] {B : ι → Matrix r c ℝ} (hB : LinearIndependent ℝ B) :
    IsUnit (basisGramMatrix B) :=
  (posDef_basisGramMatrix_of_linearIndependent hB).isUnit

/-- Predicate stating that `B : ι → Matrix r c R` forms an orthonormal basis tensor under the
Frobenius inner product: `∑ k, ∑ l, B_{ikl} B_{jkl} = if i = j then 1 else 0`
(equivalently `basisGramMatrix B = 1`). -/
def IsOrthonormalBasisTensor [CommSemiring R] [Fintype r] [Fintype c] [DecidableEq ι]
    (B : ι → Matrix r c R) : Prop :=
  basisGramMatrix B = 1

/-- Definitional unfolding of `IsOrthonormalBasisTensor`. -/
theorem isOrthonormalBasisTensor_def [CommSemiring R] [Fintype r] [Fintype c] [DecidableEq ι]
    (B : ι → Matrix r c R) :
    IsOrthonormalBasisTensor B ↔ basisGramMatrix B = 1 :=
  Iff.rfl

@[simp, grind =]
theorem isOrthonormalBasisTensor_iff [CommSemiring R] [Fintype r] [Fintype c] [DecidableEq ι]
    {B : ι → Matrix r c R} :
    IsOrthonormalBasisTensor B ↔
      ∀ i j : ι, (∑ k : r, ∑ l : c, B i k l * B j k l) = if i = j then 1 else 0 := by
  rw [isOrthonormalBasisTensor_def, ← Matrix.ext_iff]
  simp [Matrix.one_apply]

/-- Orthonormal basis projection operator `v*_i = ∑ j, ∑ k, B_{ijk} M_{jk}` for an orthonormal
basis tensor `B`. -/
def tensorProjectOrthonormal [CommSemiring R] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) (M : Matrix r c R) (i : ι) : R :=
  ∑ j : r, ∑ k : c, B i j k * M j k

/-- Definitional unfolding of `tensorProjectOrthonormal`. -/
theorem tensorProjectOrthonormal_def [CommSemiring R] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) (M : Matrix r c R) :
    tensorProjectOrthonormal B M = fun i ↦ ∑ j : r, ∑ k : c, B i j k * M j k :=
  rfl

@[simp, grind =]
theorem tensorProjectOrthonormal_apply [CommSemiring R] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) (M : Matrix r c R) (i : ι) :
    tensorProjectOrthonormal B M i = ∑ j : r, ∑ k : c, B i j k * M j k :=
  rfl

/-- General least-squares projection operator `v*_i = ∑ j, ∑ k, ∑ l, (P⁻¹)_{ij} B_{jkl} M_{kl}`
mapping an arbitrary matrix `M : Matrix r c R` onto the coefficient space of the basis tensor
`B : ι → Matrix r c R`. -/
def tensorProject [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) (M : Matrix r c R) (i : ι) : R :=
  ∑ j : ι, ∑ k : r, ∑ l : c, (basisGramMatrix B)⁻¹ i j * B j k l * M k l

/-- Definitional unfolding of `tensorProject`. -/
theorem tensorProject_def [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) (M : Matrix r c R) :
    tensorProject B M =
      fun i ↦ ∑ j : ι, ∑ k : r, ∑ l : c, (basisGramMatrix B)⁻¹ i j * B j k l * M k l :=
  rfl

@[simp, grind =]
theorem tensorProject_apply [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) (M : Matrix r c R) (i : ι) :
    tensorProject B M i =
      ∑ j : ι, ∑ k : r, ∑ l : c, (basisGramMatrix B)⁻¹ i j * B j k l * M k l :=
  rfl

/-- Expresses `tensorProject B M` as matrix-vector multiplication by `(basisGramMatrix B)⁻¹`
applied to `tensorProjectOrthonormal B M`. -/
theorem tensorProject_eq_inv_mulVec [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype r] [Fintype c] (B : ι → Matrix r c R) (M : Matrix r c R) :
    tensorProject B M = (basisGramMatrix B)⁻¹ *ᵥ tensorProjectOrthonormal B M := by
  ext i
  simp only [tensorProject_apply, Matrix.mulVec, dotProduct, tensorProjectOrthonormal_apply,
    Finset.mul_sum, mul_assoc]

@[simp]
theorem tensorProject_zero [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) :
    tensorProject B 0 = 0 := by
  ext i
  simp

@[simp]
theorem tensorProject_add [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) (M N : Matrix r c R) :
    tensorProject B (M + N) = tensorProject B M + tensorProject B N := by
  ext i
  simp [mul_add, Finset.sum_add_distrib]

@[simp]
theorem tensorProject_smul [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) (a : R) (M : Matrix r c R) :
    tensorProject B (a • M) = a • tensorProject B M := by
  ext i
  simp only [tensorProject_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ by ring

/-- The projection operator `tensorProject B` bundled as an `R`-linear map
`Matrix r c R →ₗ[R] (ι → R)`. -/
def tensorProjectLinear [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) : Matrix r c R →ₗ[R] (ι → R) where
  toFun := tensorProject B
  map_add' := tensorProject_add B
  map_smul' := tensorProject_smul B

/-- Definitional unfolding of `tensorProjectLinear`. -/
theorem tensorProjectLinear_def [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) (M : Matrix r c R) :
    tensorProjectLinear B M = tensorProject B M :=
  rfl

@[simp, grind =]
theorem tensorProjectLinear_apply [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) (M : Matrix r c R) :
    tensorProjectLinear B M = tensorProject B M :=
  rfl

/-- When `B` is an orthonormal basis tensor (`basisGramMatrix B = 1`), the general projection
`tensorProject B M` reduces identically to `tensorProjectOrthonormal B M`. -/
theorem tensorProject_eq_orthonormal [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype r] [Fintype c] {B : ι → Matrix r c R}
    (hB : IsOrthonormalBasisTensor B) (M : Matrix r c R) :
    tensorProject B M = tensorProjectOrthonormal B M := by
  rw [tensorProject_eq_inv_mulVec, hB, inv_one, Matrix.one_mulVec]

/-- Applying `tensorProjectOrthonormal B` to a synthesized matrix `tensorSynthesize B v` computes
`basisGramMatrix B *ᵥ v`. -/
theorem tensorProjectOrthonormal_tensorSynthesize [CommSemiring R] [Fintype ι]
    [Fintype r] [Fintype c] (B : ι → Matrix r c R) (v : ι → R) :
    tensorProjectOrthonormal B (tensorSynthesize B v) = basisGramMatrix B *ᵥ v := by
  ext i
  simp only [tensorProjectOrthonormal_apply, tensorSynthesize_apply, Matrix.mulVec, dotProduct,
    basisGramMatrix_apply]
  calc ∑ j : r, ∑ k : c, B i j k * ∑ l : ι, v l * B l j k
      = ∑ j : r, ∑ k : c, ∑ l : ι, B i j k * (v l * B l j k) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ j : r, ∑ l : ι, ∑ k : c, B i j k * (v l * B l j k) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ l : ι, ∑ j : r, ∑ k : c, B i j k * (v l * B l j k) := Finset.sum_comm
    _ = ∑ l : ι, (∑ j : r, ∑ k : c, B i j k * B l j k) * v l := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- When `basisGramMatrix B` is invertible, projecting a synthesized matrix `tensorSynthesize B v`
recovers `v` exactly (`(v^∧)^∨ = v`). -/
theorem tensorProject_tensorSynthesize [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype r] [Fintype c] {B : ι → Matrix r c R}
    (hP : IsUnit (basisGramMatrix B)) (v : ι → R) :
    tensorProject B (tensorSynthesize B v) = v := by
  have hdet : IsUnit (basisGramMatrix B).det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  rw [tensorProject_eq_inv_mulVec, tensorProjectOrthonormal_tensorSynthesize,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- When `basisGramMatrix B` is invertible and `M` lies in the linear span of `B`, synthesizing
`tensorProject B M` recovers `M` exactly (`(M^∨)^∧ = M`). -/
theorem tensorSynthesize_tensorProject_of_mem_span [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype r] [Fintype c] {B : ι → Matrix r c R}
    (hP : IsUnit (basisGramMatrix B)) {M : Matrix r c R}
    (hM : M ∈ Submodule.span R (Set.range B)) :
    tensorSynthesize B (tensorProject B M) = M := by
  rw [← range_tensorSynthesizeLinear] at hM
  rcases hM with ⟨v, rfl⟩
  simp only [tensorSynthesizeLinear_apply, tensorProject_tensorSynthesize hP]

/-- Normal equation for `tensorProject`: when `basisGramMatrix B` is invertible,
`basisGramMatrix B *ᵥ tensorProject B M = tensorProjectOrthonormal B M`. -/
theorem basisGramMatrix_mulVec_tensorProject [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype r] [Fintype c] {B : ι → Matrix r c R}
    (hP : IsUnit (basisGramMatrix B)) (M : Matrix r c R) :
    basisGramMatrix B *ᵥ tensorProject B M = tensorProjectOrthonormal B M := by
  have hdet : IsUnit (basisGramMatrix B).det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  rw [tensorProject_eq_inv_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- The least-squares objective function `∑ j, ∑ k, (M_{jk} - v_i B_{ijk})^2` measuring the squared
Frobenius distance between `M` and the synthesized matrix `tensorSynthesize B v`. -/
def subspaceLeastSquaresObj [CommRing R] [Fintype ι] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) (M : Matrix r c R) (v : ι → R) : R :=
  ∑ j : r, ∑ k : c, (M j k - tensorSynthesize B v j k) ^ 2

/-- Definitional unfolding of `subspaceLeastSquaresObj`. -/
theorem subspaceLeastSquaresObj_def [CommRing R] [Fintype ι] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) (M : Matrix r c R) (v : ι → R) :
    subspaceLeastSquaresObj B M v =
      ∑ j : r, ∑ k : c, (M j k - tensorSynthesize B v j k) ^ 2 :=
  rfl

private lemma sum_mul_tensorSynthesize [CommSemiring R] [Fintype ι] [Fintype r] [Fintype c]
    (B : ι → Matrix r c R) (A : Matrix r c R) (w : ι → R) :
    (∑ j : r, ∑ k : c, A j k * tensorSynthesize B w j k) =
      w ⬝ᵥ tensorProjectOrthonormal B A := by
  simp only [tensorSynthesize_apply, dotProduct, tensorProjectOrthonormal_apply]
  calc ∑ j : r, ∑ k : c, A j k * ∑ i : ι, w i * B i j k
      = ∑ j : r, ∑ k : c, ∑ i : ι, A j k * (w i * B i j k) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ j : r, ∑ i : ι, ∑ k : c, A j k * (w i * B i j k) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ i : ι, ∑ j : r, ∑ k : c, A j k * (w i * B i j k) := Finset.sum_comm
    _ = ∑ i : ι, w i * ∑ j : r, ∑ k : c, B i j k * A j k := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Orthogonal residual lemma: when `basisGramMatrix B` is invertible, the projection residual
`M - tensorSynthesize B (tensorProject B M)` is Frobenius-orthogonal to every synthesized matrix
`tensorSynthesize B w`. -/
theorem sum_mul_sub_tensorSynthesize_tensorProject_eq_zero [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype r] [Fintype c]
    {B : ι → Matrix r c R} (hP : IsUnit (basisGramMatrix B))
    (M : Matrix r c R) (w : ι → R) :
    (∑ j : r, ∑ k : c,
      (M j k - tensorSynthesize B (tensorProject B M) j k) *
        tensorSynthesize B w j k) = 0 := by
  have hsub :
      (∑ j : r, ∑ k : c,
        (M j k - tensorSynthesize B (tensorProject B M) j k) *
          tensorSynthesize B w j k) =
        (∑ j : r, ∑ k : c, M j k * tensorSynthesize B w j k) -
          (∑ j : r, ∑ k : c,
            tensorSynthesize B (tensorProject B M) j k * tensorSynthesize B w j k) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hsub, sum_mul_tensorSynthesize, sum_mul_tensorSynthesize,
    tensorProjectOrthonormal_tensorSynthesize,
    basisGramMatrix_mulVec_tensorProject hP, sub_self]

/-- **Pythagorean / completed-square decomposition of the least-squares objective.** When
`basisGramMatrix B` is invertible, for every coefficient vector `v : ι → R`,
`subspaceLeastSquaresObj B M v = subspaceLeastSquaresObj B M (tensorProject B M) +
(v - tensorProject B M) ⬝ᵥ (basisGramMatrix B *ᵥ (v - tensorProject B M))`. -/
theorem subspaceLeastSquaresObj_eq_add_quadForm [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype r] [Fintype c]
    {B : ι → Matrix r c R} (hP : IsUnit (basisGramMatrix B))
    (M : Matrix r c R) (v : ι → R) :
    subspaceLeastSquaresObj B M v =
      subspaceLeastSquaresObj B M (tensorProject B M) +
        (v - tensorProject B M) ⬝ᵥ (basisGramMatrix B *ᵥ (v - tensorProject B M)) := by
  let vStar := tensorProject B M
  let w := v - vStar
  have hv : tensorSynthesize B v = tensorSynthesize B vStar + tensorSynthesize B w := by
    rw [← tensorSynthesize_add, add_sub_cancel]
  have horth := sum_mul_sub_tensorSynthesize_tensorProject_eq_zero hP M w
  rw [dotProduct_basisGramMatrix_mulVec]
  rw [subspaceLeastSquaresObj_def, subspaceLeastSquaresObj_def, hv]
  have hpoint :
      (∑ j : r, ∑ k : c,
        (M j k - (tensorSynthesize B vStar + tensorSynthesize B w) j k) ^ 2) =
      (∑ j : r, ∑ k : c, (M j k - tensorSynthesize B vStar j k) ^ 2) +
        (∑ j : r, ∑ k : c, (tensorSynthesize B w j k) ^ 2) -
        2 * (∑ j : r, ∑ k : c,
          (M j k - tensorSynthesize B vStar j k) * tensorSynthesize B w j k) := by
    simp only [Matrix.add_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpoint, horth, mul_zero, sub_zero]

/-- **Global least-squares optimality of `tensorProject B M`.** When `basisGramMatrix B` is
invertible over `ℝ`, `v* = tensorProject B M` minimizes `subspaceLeastSquaresObj B M v` over all
`v : ι → ℝ`. -/
theorem subspaceLeastSquaresObj_tensorProject_le [Fintype ι] [DecidableEq ι]
    [Fintype r] [Fintype c] {B : ι → Matrix r c ℝ}
    (hP : IsUnit (basisGramMatrix B)) (M : Matrix r c ℝ) (v : ι → ℝ) :
    subspaceLeastSquaresObj B M (tensorProject B M) ≤ subspaceLeastSquaresObj B M v := by
  rw [subspaceLeastSquaresObj_eq_add_quadForm hP M v, dotProduct_basisGramMatrix_mulVec]
  refine le_add_of_nonneg_right ?_
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- **Unique global least-squares minimizer characterization.** When `B : ι → Matrix r c ℝ` is
linearly independent over `ℝ`, `v` achieves the minimum value
`subspaceLeastSquaresObj B M (tensorProject B M)` if and only if `v = tensorProject B M`. -/
theorem subspaceLeastSquaresObj_eq_min_iff [Fintype ι] [DecidableEq ι]
    [Fintype r] [Fintype c] {B : ι → Matrix r c ℝ}
    (hB : LinearIndependent ℝ B) (M : Matrix r c ℝ) (v : ι → ℝ) :
    subspaceLeastSquaresObj B M v = subspaceLeastSquaresObj B M (tensorProject B M) ↔
      v = tensorProject B M := by
  have hP := isUnit_basisGramMatrix_of_linearIndependent hB
  have hPos := posDef_basisGramMatrix_of_linearIndependent hB
  rw [subspaceLeastSquaresObj_eq_add_quadForm hP M v, add_eq_left]
  constructor
  · intro hzero
    by_contra hne
    have hpos := hPos.dotProduct_mulVec_pos (sub_ne_zero_of_ne hne)
    simp only [star_trivial] at hpos
    linarith
  · intro hv
    simp [hv]

/-- **Vectorized Moore–Penrose pseudoinverse equivalence.** When `B : ι → Matrix r c ℝ` is linearly
independent over `ℝ`, the vectorized basis matrix `basisVecMatrix B` has Moore–Penrose
pseudoinverse `(basisVecMatrix B).pinv = (basisGramMatrix B)⁻¹ * (basisVecMatrix B)ᵀ`, and
`tensorProject B M` is identically `(basisVecMatrix B).pinv *ᵥ vecOfMatrix M`. -/
theorem tensorProject_eq_pinv_mulVec [Fintype ι] [DecidableEq ι]
    [Fintype r] [Fintype c] {B : ι → Matrix r c ℝ}
    (hB : LinearIndependent ℝ B) (M : Matrix r c ℝ) :
    tensorProject B M = (basisVecMatrix B).pinv *ᵥ vecOfMatrix M := by
  have hinj : Function.Injective (basisVecMatrix B).mulVec := by
    intro u v huv
    have hsynth : tensorSynthesize B u = tensorSynthesize B v := by
      ext j k
      have hp := congrFun huv (j, k)
      simpa only [basisVecMatrix_mulVec, vecOfMatrix_apply] using hp
    have hdiff : ∑ i : ι, (u i - v i) • B i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← tensorSynthesize_def, hsynth, sub_self]
    ext i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hB (u - v) hdiff i)
  have hpinv : (basisVecMatrix B).pinv = (basisGramMatrix B)⁻¹ * (basisVecMatrix B)ᵀ := by
    rw [Matrix.pinv_eq_of_mulVec_injective hinj, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← basisGramMatrix_eq_transpose_mul_basisVecMatrix]
  have hvec : (basisVecMatrix B)ᵀ *ᵥ vecOfMatrix M = tensorProjectOrthonormal B M := by
    ext i
    simp [Matrix.mulVec, dotProduct, tensorProjectOrthonormal_apply, ← Fintype.sum_prod_type']
  rw [hpinv, ← Matrix.mulVec_mulVec, hvec, ← tensorProject_eq_inv_mulVec]

end SubspaceSynthesisAndProjection

/-! ### 4. Concrete Skew-Symmetric ($3 \times 3$) and Symmetric ($2 \times 2$) Basis Benchmarks -/

section ConcreteSubspaceExamples

/-- The 3-element basis tensor of $3 \times 3$ skew-symmetric matrices from Section II.D:
`B₁ = E₁₂ - E₂₁`, `B₂ = E₁₃ - E₃₁`, `B₃ = E₂₃ - E₃₂`. -/
def sec2SkewBasis (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  match i with
  | 0 => Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]
  | 1 => Matrix.of ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]]
  | 2 => Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]]

/-- Definitional unfolding of `sec2SkewBasis`. -/
theorem sec2SkewBasis_def (i : Fin 3) :
    sec2SkewBasis i =
      match i with
      | 0 => Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]
      | 1 => Matrix.of ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]]
      | 2 => Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]] :=
  rfl

/-- Every basis matrix in `sec2SkewBasis` is skew-symmetric (`(B_i)ᵀ = -B_i`). -/
theorem transpose_sec2SkewBasis (i : Fin 3) :
    (sec2SkewBasis i)ᵀ = -sec2SkewBasis i := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [sec2SkewBasis_def, Matrix.of_apply]

/-- The Gram matrix of `sec2SkewBasis` is `2 • 1` (`P = 2 I₃`). -/
theorem basisGramMatrix_sec2SkewBasis :
    basisGramMatrix sec2SkewBasis = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisGramMatrix_apply, Fin.sum_univ_three, sec2SkewBasis_def] <;>
    norm_num

/-- The $3 \times 3$ skew-symmetric basis `sec2SkewBasis` is linearly independent over `ℝ`. -/
theorem linearIndependent_sec2SkewBasis :
    LinearIndependent ℝ sec2SkewBasis := by
  rw [Fintype.linearIndependent_iff]
  intro v hv i
  have h01 := congrFun (congrFun hv 0) 1
  have h02 := congrFun (congrFun hv 0) 2
  have h12 := congrFun (congrFun hv 1) 2
  simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
    sec2SkewBasis_def, Matrix.of_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, add_zero,
    zero_add] at h01 h02 h12
  fin_cases i
  · exact h01
  · exact h02
  · exact h12

/-- A $3 \times 3$ real matrix lies in the span of `sec2SkewBasis` if and only if it is
skew-symmetric (`Mᵀ = -M`). -/
theorem mem_span_sec2SkewBasis_iff (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M ∈ Submodule.span ℝ (Set.range sec2SkewBasis) ↔ Mᵀ = -M := by
  constructor
  · intro hM
    rw [← range_tensorSynthesizeLinear] at hM
    rcases hM with ⟨v, rfl⟩
    simp only [tensorSynthesizeLinear_apply, tensorSynthesize_def, Matrix.transpose_sum,
      Matrix.transpose_smul, transpose_sec2SkewBasis, smul_neg, Finset.sum_neg_distrib]
  · intro hskew
    rw [← range_tensorSynthesizeLinear]
    refine ⟨![M 0 1, M 0 2, M 1 2], ?_⟩
    have hdiag : ∀ i : Fin 3, M i i = 0 := fun i ↦ by
      have h := congrFun (congrFun hskew i) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      linarith
    have h10 : M 1 0 = -M 0 1 := by
      have h := congrFun (congrFun hskew 0) 1
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      exact h
    have h20 : M 2 0 = -M 0 2 := by
      have h := congrFun (congrFun hskew 0) 2
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      exact h
    have h21 : M 2 1 = -M 1 2 := by
      have h := congrFun (congrFun hskew 1) 2
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      exact h
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [tensorSynthesizeLinear_apply, tensorSynthesize_apply, Fin.sum_univ_three,
        sec2SkewBasis_def, Matrix.of_apply, hdiag 0, hdiag 1, hdiag 2, h10, h20, h21]

/-- Explicit projection of an arbitrary $3 \times 3$ matrix `M` onto `sec2SkewBasis`:
`tensorProject sec2SkewBasis M =`
`![(M 0 1 - M 1 0) / 2, (M 0 2 - M 2 0) / 2, (M 1 2 - M 2 1) / 2]`. -/
theorem tensorProject_sec2SkewBasis (M : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorProject sec2SkewBasis M =
      ![(M 0 1 - M 1 0) / 2, (M 0 2 - M 2 0) / 2, (M 1 2 - M 2 1) / 2] := by
  have hP := isUnit_basisGramMatrix_of_linearIndependent linearIndependent_sec2SkewBasis
  have hmul := basisGramMatrix_mulVec_tensorProject hP M
  rw [basisGramMatrix_sec2SkewBasis] at hmul
  ext i
  have hi := congrFun hmul i
  fin_cases i <;>
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      tensorProjectOrthonormal_apply, Fin.sum_univ_three, sec2SkewBasis_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢ <;>
    linarith

/-- The 3-element basis tensor of $2 \times 2$ symmetric matrices from Section II.D:
`B₁ = diag(1, 0)`, `B₂ = diag(0, 1)`, `B₃ = [[0, 1], [1, 0]]`. -/
def sec2SymmBasis (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  match i with
  | 0 => Matrix.of ![![1, 0], ![0, 0]]
  | 1 => Matrix.of ![![0, 0], ![0, 1]]
  | 2 => Matrix.of ![![0, 1], ![1, 0]]

/-- Definitional unfolding of `sec2SymmBasis`. -/
theorem sec2SymmBasis_def (i : Fin 3) :
    sec2SymmBasis i =
      match i with
      | 0 => Matrix.of ![![1, 0], ![0, 0]]
      | 1 => Matrix.of ![![0, 0], ![0, 1]]
      | 2 => Matrix.of ![![0, 1], ![1, 0]] :=
  rfl

/-- Every basis matrix in `sec2SymmBasis` is symmetric (`(B_i)ᵀ = B_i`). -/
theorem isSymm_sec2SymmBasis (i : Fin 3) :
    (sec2SymmBasis i).IsSymm := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [sec2SymmBasis_def, Matrix.of_apply]

/-- The Gram matrix of `sec2SymmBasis` is the non-identity diagonal matrix `diag(1, 1, 2)`,
demonstrating why the non-orthonormal Gram inverse `P⁻¹` is required when `‖B₃‖_F² = 2 ≠ 1`. -/
theorem basisGramMatrix_sec2SymmBasis :
    basisGramMatrix sec2SymmBasis = Matrix.diagonal ![1, 1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basisGramMatrix_apply, Fin.sum_univ_two, sec2SymmBasis_def, Matrix.diagonal_apply]

/-- The $2 \times 2$ symmetric basis `sec2SymmBasis` is linearly independent over `ℝ`. -/
theorem linearIndependent_sec2SymmBasis :
    LinearIndependent ℝ sec2SymmBasis := by
  rw [Fintype.linearIndependent_iff]
  intro v hv i
  have h00 := congrFun (congrFun hv 0) 0
  have h11 := congrFun (congrFun hv 1) 1
  have h01 := congrFun (congrFun hv 0) 1
  simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
    sec2SymmBasis_def, Matrix.of_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, add_zero, zero_add] at h00 h11 h01
  fin_cases i
  · exact h00
  · exact h11
  · exact h01

/-- A $2 \times 2$ real matrix lies in the span of `sec2SymmBasis` if and only if it is
symmetric (`M.IsSymm`). -/
theorem mem_span_sec2SymmBasis_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M ∈ Submodule.span ℝ (Set.range sec2SymmBasis) ↔ M.IsSymm := by
  constructor
  · intro hM
    rw [← range_tensorSynthesizeLinear] at hM
    rcases hM with ⟨v, rfl⟩
    simp only [Matrix.IsSymm, tensorSynthesizeLinear_apply, tensorSynthesize_def,
      Matrix.transpose_sum, Matrix.transpose_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(isSymm_sec2SymmBasis i).eq]
  · intro hsymm
    rw [← range_tensorSynthesizeLinear]
    refine ⟨![M 0 0, M 1 1, M 0 1], ?_⟩
    have h10 : M 1 0 = M 0 1 := congrFun (congrFun hsymm.eq 0) 1
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [tensorSynthesizeLinear_apply, tensorSynthesize_apply, Fin.sum_univ_three,
        sec2SymmBasis_def, Matrix.of_apply, h10]

/-- Explicit projection of an arbitrary $2 \times 2$ matrix `M` onto `sec2SymmBasis`:
`tensorProject sec2SymmBasis M = ![M 0 0, M 1 1, (M 0 1 + M 1 0) / 2]`. -/
theorem tensorProject_sec2SymmBasis (M : Matrix (Fin 2) (Fin 2) ℝ) :
    tensorProject sec2SymmBasis M =
      ![M 0 0, M 1 1, (M 0 1 + M 1 0) / 2] := by
  have hP := isUnit_basisGramMatrix_of_linearIndependent linearIndependent_sec2SymmBasis
  have hmul := basisGramMatrix_mulVec_tensorProject hP M
  rw [basisGramMatrix_sec2SymmBasis] at hmul
  ext i
  have hi := congrFun hmul i
  fin_cases i <;>
    simp only [Matrix.mulVec_diagonal, tensorProjectOrthonormal_apply, Fin.sum_univ_two,
      sec2SymmBasis_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] at hi ⊢ <;>
    linarith

end ConcreteSubspaceExamples

end Papers.arxiv_2606_10289
