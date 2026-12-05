module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susana Lopez-Moreno, June-Ho Lee, Taehyeong
   Kim, "Tensor CUR Decomposition under the Linear-Map-Based Tensor-Tensor Multiplication",
   arXiv:2602.09539 (v1), https://arxiv.org/abs/2602.09539v1, DOI:
   https://doi.org/10.1109/LSP.2026.3711540. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09539.TensorProduct
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation

import PaperLib.NumericalAnalysis.LinearAlgebra.GeneralizedNystrom

/-!
# Tensor CUR Decomposition under the $*_M$-Product and Exact Reconstruction

This module formalizes the linear-map-based tensor CUR ($*_M$-CUR) decomposition, its slice-wise
transform-domain characterization, its behavior across the invertible, surjective, and injective
linear-map regimes, and the exact reconstruction theorem from *Tensor CUR Decomposition under the
Linear-Map-Based Tensor-Tensor Multiplication* (`arXiv:2602.09539v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2602_09539.sliceWisePinv`,
  `Papers.arxiv_2602_09539.tensorCurMiddlePinv`,
  `Papers.arxiv_2602_09539.tensorCurApprox`,
  `Papers.arxiv_2602_09539.tensorPseudoCurApprox`,
  `Papers.arxiv_2602_09539.sliceWiseCurResidual`,
  `Papers.arxiv_2602_09539.tensorCurResidual`,
  `Papers.arxiv_2602_09539.tensorCurApproxFinset`,
  `Papers.arxiv_2602_09539.tensorPseudoCurApproxFinset`:
  slice-wise pseudoinverse $\widehat{\mathcal{U}}^+$, middle tensor factor
  $\mathcal{U}^+ = \widehat{\mathcal{U}}^+ \times_3 M^+$, $*_M$-CUR approximation
  $\mathcal{C} *_M \mathcal{U}^+ *_M \mathcal{R}$, $*_M$-pseudo-CUR approximation, slice-wise
  transform-domain residual $\mathcal{E}$, original-domain residual, and `Finset`-indexed forms.
- `Papers.arxiv_2602_09539.modeThreeProd_tensorCurMiddlePinv_of_mul_pinv`,
  `Papers.arxiv_2602_09539.modeThreeProd_tensorCurApprox_of_mul_pinv`,
  `Papers.arxiv_2602_09539.modeThreeProd_eq_cur_add_sliceWiseCurResidual`,
  `Papers.arxiv_2602_09539.tensorCurApprox_eq_modeThreeProd_sub_sliceWiseCurResidual_of_mul_pinv`,
  `Papers.arxiv_2602_09539.eq_tensorCurApprox_add_modeThreeProd_pinv_of_isUnit`,
  `Papers.arxiv_2602_09539.modeThreeProd_tensorPseudoCurApprox_of_mul_pinv`,
  `Papers.arxiv_2602_09539.tensorCurApprox_eq_tensorPseudoCurApprox_of_mul_pinv`:
  transform-domain CUR identities and residual relations whenever $M M^+ = I$.
- `Papers.arxiv_2602_09539.tensorCurApprox_eq_self_of_multiRank_eq`,
  `Papers.arxiv_2602_09539.tensorCurApproxFinset_eq_self_of_multiRank_eq`:
  exact $*_M$-CUR reconstruction when $M$ is invertible and $\mathrm{rank}_m(\mathcal{U}) =
  \mathrm{rank}_m(\mathcal{A})$.
- `Papers.arxiv_2602_09539.tensorCurApprox_eq_modeThreeProd_pinv_mul_of_vecMul_injective`,
  `Papers.arxiv_2602_09539.tensorPseudoCurApprox_eq_self_of_mulVec_injective`:
  surjective projected reconstruction $\mathcal{A} \times_3 (M^+ M)$ and injective $*_M$-pseudo-CUR
  exact reconstruction.
- `Papers.arxiv_2602_09539.exists_tensorCurApprox_exact_nontrivial`,
  `Papers.arxiv_2602_09539.exists_tensorCurApprox_ne_self_of_mulVec_injective`:
  concrete non-vacuity and regime-separation witnesses over any `[RCLike 𝕜]`.

## Source correspondence

- Section 3: `sliceWisePinv`, `tensorCurMiddlePinv`,
  `tensorCurApprox`, `sliceWiseCurResidual`, `tensorCurResidual`,
  `modeThreeProd_eq_cur_add_sliceWiseCurResidual`,
  `eq_tensorCurApprox_add_modeThreeProd_pinv_of_isUnit`.
- Section 3, Remark 3.1 and Table 1: `tensorPseudoCurApprox`,
  `tensorCurApprox_eq_tensorPseudoCurApprox_of_mul_pinv`,
  `tensorCurApprox_eq_modeThreeProd_pinv_mul_of_vecMul_injective`,
  `tensorPseudoCurApprox_eq_self_of_mulVec_injective`,
  `exists_tensorCurApprox_ne_self_of_mulVec_injective`.
- Section 3.1, Theorem 3.1:
  `tensorCurApprox_eq_self_of_multiRank_eq`, `tensorCurApproxFinset_eq_self_of_multiRank_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_09539

open scoped Matrix ComplexOrder

/-! ### 1. Tensor CUR Definitions and Residuals -/

section Definitions

variable {m n ι κ p q 𝕜 : Type*} [RCLike 𝕜]

/-- Slice-wise Moore–Penrose pseudoinverse `𝒰⁺`, applying `Matrix.pinv` to each frontal slice. -/
noncomputable def sliceWisePinv [Fintype ι] [Fintype κ] (𝒰 : Tensor3 ι κ q 𝕜) :
    Tensor3 κ ι q 𝕜 :=
  fun k ↦ (𝒰 k).pinv
/-- Definitional expansion of `sliceWisePinv`. -/
theorem sliceWisePinv_def [Fintype ι] [Fintype κ] (𝒰 : Tensor3 ι κ q 𝕜) :
    sliceWisePinv 𝒰 = fun k ↦ (𝒰 k).pinv := rfl
/-- Frontal-slice evaluation of `sliceWisePinv`. -/
@[simp, grind =] theorem sliceWisePinv_apply [Fintype ι] [Fintype κ] (𝒰 : Tensor3 ι κ q 𝕜)
    (k : q) : sliceWisePinv 𝒰 k = (𝒰 k).pinv := rfl
/-- The slice-wise pseudoinverse of the zero tensor is zero. -/
@[simp, grind =] theorem sliceWisePinv_zero [Fintype ι] [Fintype κ] :
    sliceWisePinv (0 : Tensor3 ι κ q 𝕜) = 0 := by ext k; simp

/-- Original-domain middle factor `𝒰⁺ := (𝒰 ×₃ M)⁺ ×₃ M⁺` used in the $*_M$-CUR decomposition,
obtained by taking the slice-wise pseudoinverse in the `M`-transform domain and pulling back by
`M.pinv`. -/
noncomputable def tensorCurMiddlePinv [Fintype ι] [Fintype κ] [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (𝒰 : Tensor3 ι κ p 𝕜) : Tensor3 κ ι p 𝕜 :=
  modeThreeProd (sliceWisePinv (modeThreeProd 𝒰 M)) M.pinv
/-- Definitional expansion of `tensorCurMiddlePinv`. -/
theorem tensorCurMiddlePinv_def [Fintype ι] [Fintype κ] [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (𝒰 : Tensor3 ι κ p 𝕜) :
    tensorCurMiddlePinv M 𝒰 = modeThreeProd (sliceWisePinv (modeThreeProd 𝒰 M)) M.pinv := rfl
/-- Frontal-slice evaluation of `tensorCurMiddlePinv`. -/
@[simp, grind =] theorem tensorCurMiddlePinv_apply [Fintype ι] [Fintype κ] [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (𝒰 : Tensor3 ι κ p 𝕜) (r : p) :
    tensorCurMiddlePinv M 𝒰 r = ∑ k : q, M.pinv r k • (modeThreeProd 𝒰 M k).pinv := rfl
/-- The middle CUR factor of the zero tensor is zero. -/
@[simp, grind =] theorem tensorCurMiddlePinv_zero [Fintype ι] [Fintype κ] [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) : tensorCurMiddlePinv M (0 : Tensor3 ι κ p 𝕜) = 0 := by
  simp [tensorCurMiddlePinv_def]

/-- The $*_M$-CUR approximation `𝒞 *_M 𝒰⁺ *_M ℛ` of a third-order tensor `𝒜` with row selector
`I : ι → m` and column selector `J : κ → n`, where `𝒞 = lateralSlices 𝒜 J`,
`ℛ = horizontalSlices 𝒜 I`, and `𝒰 = subTensor 𝒜 I J`. -/
noncomputable def tensorCurApprox [Fintype ι] [Fintype κ] [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n) : Tensor3 m n p 𝕜 :=
  starMProd M (starMProd M (lateralSlices 𝒜 J) (tensorCurMiddlePinv M (subTensor 𝒜 I J)))
    (horizontalSlices 𝒜 I)
/-- Definitional expansion of `tensorCurApprox`. -/
theorem tensorCurApprox_def [Fintype ι] [Fintype κ] [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n) :
    tensorCurApprox M 𝒜 I J =
      starMProd M (starMProd M (lateralSlices 𝒜 J) (tensorCurMiddlePinv M (subTensor 𝒜 I J)))
        (horizontalSlices 𝒜 I) := rfl
/-- The $*_M$-CUR approximation of the zero tensor is zero. -/
@[simp, grind =] theorem tensorCurApprox_zero [Fintype ι] [Fintype κ] [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (I : ι → m) (J : κ → n) :
    tensorCurApprox M (0 : Tensor3 m n p 𝕜) I J = 0 := by simp [tensorCurApprox_def]

/-- The $*_M$-pseudo-CUR approximation
`((𝒞 ×₃ M) △ (𝒰 ×₃ M)⁺ △ (ℛ ×₃ M)) ×₃ M⁺`, performing the matrix CUR product directly on
transform-domain slices before pulling back via `M.pinv`. -/
noncomputable def tensorPseudoCurApprox [Fintype ι] [Fintype κ] [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n) : Tensor3 m n p 𝕜 :=
  modeThreeProd (facewiseProd (facewiseProd (modeThreeProd (lateralSlices 𝒜 J) M)
    (sliceWisePinv (modeThreeProd (subTensor 𝒜 I J) M)))
    (modeThreeProd (horizontalSlices 𝒜 I) M)) M.pinv
/-- Definitional expansion of `tensorPseudoCurApprox`. -/
theorem tensorPseudoCurApprox_def [Fintype ι] [Fintype κ] [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n) :
    tensorPseudoCurApprox M 𝒜 I J =
      modeThreeProd (facewiseProd (facewiseProd (modeThreeProd (lateralSlices 𝒜 J) M)
        (sliceWisePinv (modeThreeProd (subTensor 𝒜 I J) M)))
        (modeThreeProd (horizontalSlices 𝒜 I) M)) M.pinv := rfl
/-- The $*_M$-pseudo-CUR approximation of the zero tensor is zero. -/
@[simp, grind =] theorem tensorPseudoCurApprox_zero [Fintype ι] [Fintype κ] [Fintype p]
    [Fintype q] (M : Matrix q p 𝕜) (I : ι → m) (J : κ → n) :
    tensorPseudoCurApprox M (0 : Tensor3 m n p 𝕜) I J = 0 := by simp [tensorPseudoCurApprox_def]

/-- Slice-wise transform-domain CUR residual `ℰ`, whose `k`-th frontal slice is
`(𝒜 ×₃ M) k - ((𝒜 ×₃ M) k).pinvCurApprox I J`. -/
noncomputable def sliceWiseCurResidual [Fintype ι] [Fintype κ] [Fintype p]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n) : Tensor3 m n q 𝕜 :=
  fun k ↦ modeThreeProd 𝒜 M k - (modeThreeProd 𝒜 M k).pinvCurApprox I J
/-- Definitional expansion of `sliceWiseCurResidual`. -/
theorem sliceWiseCurResidual_def [Fintype ι] [Fintype κ] [Fintype p]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n) :
    sliceWiseCurResidual M 𝒜 I J =
      fun k ↦ modeThreeProd 𝒜 M k - (modeThreeProd 𝒜 M k).pinvCurApprox I J := rfl
/-- Frontal-slice evaluation of `sliceWiseCurResidual`. -/
@[simp, grind =] theorem sliceWiseCurResidual_apply [Fintype ι] [Fintype κ] [Fintype p]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n) (k : q) :
    sliceWiseCurResidual M 𝒜 I J k =
      modeThreeProd 𝒜 M k - (modeThreeProd 𝒜 M k).pinvCurApprox I J := rfl
/-- The slice-wise transform-domain CUR residual of the zero tensor is zero. -/
@[simp, grind =] theorem sliceWiseCurResidual_zero [Fintype ι] [Fintype κ] [Fintype p]
    (M : Matrix q p 𝕜) (I : ι → m) (J : κ → n) :
    sliceWiseCurResidual M (0 : Tensor3 m n p 𝕜) I J = 0 := by ext k; simp

/-- Original-domain $*_M$-CUR residual `𝒜 - tensorCurApprox M 𝒜 I J`. -/
noncomputable def tensorCurResidual [Fintype ι] [Fintype κ] [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n) : Tensor3 m n p 𝕜 :=
  𝒜 - tensorCurApprox M 𝒜 I J
/-- Definitional expansion of `tensorCurResidual`. -/
theorem tensorCurResidual_def [Fintype ι] [Fintype κ] [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n) :
    tensorCurResidual M 𝒜 I J = 𝒜 - tensorCurApprox M 𝒜 I J := rfl
/-- Frontal-slice evaluation of `tensorCurResidual`. -/
@[simp, grind =] theorem tensorCurResidual_apply [Fintype ι] [Fintype κ] [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n) (r : p) :
    tensorCurResidual M 𝒜 I J r = 𝒜 r - tensorCurApprox M 𝒜 I J r := rfl
/-- The original-domain $*_M$-CUR residual of the zero tensor is zero. -/
@[simp, grind =] theorem tensorCurResidual_zero [Fintype ι] [Fintype κ] [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (I : ι → m) (J : κ → n) :
    tensorCurResidual M (0 : Tensor3 m n p 𝕜) I J = 0 := by simp [tensorCurResidual_def]

/-- `Finset`-indexed $*_M$-CUR approximation via `Subtype.val`. -/
noncomputable def tensorCurApproxFinset [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : Finset m) (J : Finset n) : Tensor3 m n p 𝕜 :=
  tensorCurApprox M 𝒜 (Subtype.val : I → m) (Subtype.val : J → n)
/-- Definitional expansion of `tensorCurApproxFinset`. -/
theorem tensorCurApproxFinset_def [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : Finset m) (J : Finset n) :
    tensorCurApproxFinset M 𝒜 I J =
      tensorCurApprox M 𝒜 (Subtype.val : I → m) (Subtype.val : J → n) := rfl
/-- The `Finset`-indexed $*_M$-CUR approximation of the zero tensor is zero. -/
@[simp, grind =] theorem tensorCurApproxFinset_zero [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (I : Finset m) (J : Finset n) :
    tensorCurApproxFinset M (0 : Tensor3 m n p 𝕜) I J = 0 := by simp [tensorCurApproxFinset_def]

/-- `Finset`-indexed $*_M$-pseudo-CUR approximation via `Subtype.val`. -/
noncomputable def tensorPseudoCurApproxFinset [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : Finset m) (J : Finset n) : Tensor3 m n p 𝕜 :=
  tensorPseudoCurApprox M 𝒜 (Subtype.val : I → m) (Subtype.val : J → n)
/-- Definitional expansion of `tensorPseudoCurApproxFinset`. -/
theorem tensorPseudoCurApproxFinset_def [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : Finset m) (J : Finset n) :
    tensorPseudoCurApproxFinset M 𝒜 I J =
      tensorPseudoCurApprox M 𝒜 (Subtype.val : I → m) (Subtype.val : J → n) := rfl
/-- The `Finset`-indexed $*_M$-pseudo-CUR approximation of the zero tensor is zero. -/
@[simp, grind =] theorem tensorPseudoCurApproxFinset_zero [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (I : Finset m) (J : Finset n) :
    tensorPseudoCurApproxFinset M (0 : Tensor3 m n p 𝕜) I J = 0 := by
  simp [tensorPseudoCurApproxFinset_def]

end Definitions

/-! ### 2. Transform-Domain Identities and Residual Equations -/

section Identities

variable {m n ι κ p q 𝕜 : Type*} [RCLike 𝕜]

/-- On each transform-domain frontal slice `k`, the facewise product of `(𝒞 ×₃ M)`, `(𝒰 ×₃ M)⁺`,
and `(ℛ ×₃ M)` equals the matrix CUR approximation `(𝒜 ×₃ M) k |>.pinvCurApprox I J`. -/
theorem modeThreeProd_cur_factors_eq_pinvCurApprox [Fintype ι] [Fintype κ] [Fintype p]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n) (k : q) :
    modeThreeProd (lateralSlices 𝒜 J) M k *
        (modeThreeProd (subTensor 𝒜 I J) M k).pinv *
        modeThreeProd (horizontalSlices 𝒜 I) M k =
      (modeThreeProd 𝒜 M k).pinvCurApprox I J := by
  rw [modeThreeProd_lateralSlices, modeThreeProd_subTensor, modeThreeProd_horizontalSlices,
    lateralSlices_slice, subTensor_slice, horizontalSlices_slice, Matrix.pinvCurApprox_def]

/-- `tensorPseudoCurApprox` is the pullback along `M.pinv` of the slice-wise matrix CUR
approximations `(𝒜 ×₃ M) k |>.pinvCurApprox I J`. -/
theorem tensorPseudoCurApprox_eq_modeThreeProd_pinvCurApprox [Fintype ι] [Fintype κ] [Fintype p]
    [Fintype q] (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n) :
    tensorPseudoCurApprox M 𝒜 I J =
      modeThreeProd (fun k ↦ (modeThreeProd 𝒜 M k).pinvCurApprox I J) M.pinv := by
  rw [tensorPseudoCurApprox_def]
  congr 1
  funext k
  simpa [facewiseProd_apply, sliceWisePinv_apply] using
    modeThreeProd_cur_factors_eq_pinvCurApprox M 𝒜 I J k

/-- Whenever `M * M⁺ = 1`, transforming `tensorCurMiddlePinv M 𝒰` by `×₃ M` recovers the
slice-wise pseudoinverse `sliceWisePinv (modeThreeProd 𝒰 M)`. -/
theorem modeThreeProd_tensorCurMiddlePinv_of_mul_pinv [Fintype ι] [Fintype κ] [Fintype p]
    [Fintype q] [DecidableEq q] {M : Matrix q p 𝕜} (hM : M * M.pinv = 1)
    (𝒰 : Tensor3 ι κ p 𝕜) :
    modeThreeProd (tensorCurMiddlePinv M 𝒰) M = sliceWisePinv (modeThreeProd 𝒰 M) := by
  rw [tensorCurMiddlePinv_def, modeThreeProd_modeThreeProd, hM, modeThreeProd_one]

/-- Whenever `M * M⁺ = 1`, `tensorCurApprox` coincides with `tensorPseudoCurApprox`. -/
theorem tensorCurApprox_eq_tensorPseudoCurApprox_of_mul_pinv [Fintype ι] [Fintype κ] [Fintype p]
    [Fintype q] [DecidableEq q] {M : Matrix q p 𝕜} (hM : M * M.pinv = 1)
    (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n) :
    tensorCurApprox M 𝒜 I J = tensorPseudoCurApprox M 𝒜 I J := by
  rw [tensorCurApprox_def, starMProd_def, modeThreeProd_starMProd_of_mul_pinv hM,
    modeThreeProd_tensorCurMiddlePinv_of_mul_pinv hM, tensorPseudoCurApprox_def]

/-- Whenever `M * M⁺ = 1`, the `k`-th transform-domain frontal slice of `tensorCurApprox M 𝒜 I J`
equals the matrix CUR approximation `(𝒜 ×₃ M) k |>.pinvCurApprox I J`. -/
theorem modeThreeProd_tensorCurApprox_of_mul_pinv [Fintype ι] [Fintype κ] [Fintype p] [Fintype q]
    [DecidableEq q] {M : Matrix q p 𝕜} (hM : M * M.pinv = 1) (𝒜 : Tensor3 m n p 𝕜)
    (I : ι → m) (J : κ → n) (k : q) :
    modeThreeProd (tensorCurApprox M 𝒜 I J) M k = (modeThreeProd 𝒜 M k).pinvCurApprox I J := by
  rw [tensorCurApprox_eq_tensorPseudoCurApprox_of_mul_pinv hM,
    tensorPseudoCurApprox_eq_modeThreeProd_pinvCurApprox, modeThreeProd_modeThreeProd, hM,
    modeThreeProd_one]

/-- Whenever `M * M⁺ = 1`, the `k`-th transform-domain frontal slice of `tensorPseudoCurApprox`
equals the matrix CUR approximation `(𝒜 ×₃ M) k |>.pinvCurApprox I J`. -/
theorem modeThreeProd_tensorPseudoCurApprox_of_mul_pinv [Fintype ι] [Fintype κ] [Fintype p]
    [Fintype q] [DecidableEq q] {M : Matrix q p 𝕜} (hM : M * M.pinv = 1) (𝒜 : Tensor3 m n p 𝕜)
    (I : ι → m) (J : κ → n) (k : q) :
    modeThreeProd (tensorPseudoCurApprox M 𝒜 I J) M k =
      (modeThreeProd 𝒜 M k).pinvCurApprox I J := by
  rw [tensorPseudoCurApprox_eq_modeThreeProd_pinvCurApprox, modeThreeProd_modeThreeProd, hM,
    modeThreeProd_one]

/-- Slice-wise transform-domain CUR decomposition equation on each frontal slice `k`:
`(𝒜 ×₃ M) k = ((𝒜 ×₃ M) k).pinvCurApprox I J + sliceWiseCurResidual M 𝒜 I J k`. -/
theorem modeThreeProd_eq_cur_add_sliceWiseCurResidual [Fintype ι] [Fintype κ] [Fintype p]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n) (k : q) :
    modeThreeProd 𝒜 M k =
      (modeThreeProd 𝒜 M k).pinvCurApprox I J + sliceWiseCurResidual M 𝒜 I J k := by
  rw [sliceWiseCurResidual_apply, add_sub_cancel]

/-- Explicit factored form of the slice-wise transform-domain CUR equation on each frontal slice
`k`: `(𝒜 ×₃ M) k = (𝒞 ×₃ M) k * ((𝒰 ×₃ M) k)⁺ * (ℛ ×₃ M) k + ℰ k`. -/
theorem modeThreeProd_eq_cur_factors_add_sliceWiseCurResidual [Fintype ι] [Fintype κ] [Fintype p]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n) (k : q) :
    modeThreeProd 𝒜 M k =
      modeThreeProd (lateralSlices 𝒜 J) M k * (modeThreeProd (subTensor 𝒜 I J) M k).pinv *
          modeThreeProd (horizontalSlices 𝒜 I) M k +
        sliceWiseCurResidual M 𝒜 I J k := by
  rw [modeThreeProd_cur_factors_eq_pinvCurApprox]
  exact modeThreeProd_eq_cur_add_sliceWiseCurResidual M 𝒜 I J k

/-- Whenever `M * M⁺ = 1`, `tensorCurApprox M 𝒜 I J` equals
`modeThreeProd (modeThreeProd 𝒜 M - sliceWiseCurResidual M 𝒜 I J) M.pinv`. -/
theorem tensorCurApprox_eq_modeThreeProd_sub_sliceWiseCurResidual_of_mul_pinv [Fintype ι]
    [Fintype κ] [Fintype p] [Fintype q] [DecidableEq q] {M : Matrix q p 𝕜} (hM : M * M.pinv = 1)
    (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n) :
    tensorCurApprox M 𝒜 I J =
      modeThreeProd (modeThreeProd 𝒜 M - sliceWiseCurResidual M 𝒜 I J) M.pinv := by
  rw [tensorCurApprox_eq_tensorPseudoCurApprox_of_mul_pinv hM,
    tensorPseudoCurApprox_eq_modeThreeProd_pinvCurApprox]
  congr 1
  ext k
  simp [sliceWiseCurResidual_apply]

/-- For invertible `M`, the original-domain residual equals `sliceWiseCurResidual M 𝒜 I J ×₃ M⁺`. -/
theorem tensorCurResidual_eq_modeThreeProd_pinv_of_isUnit [Fintype ι] [Fintype κ] [Fintype p]
    [DecidableEq p] {M : Matrix p p 𝕜} (hM : IsUnit M) (𝒜 : Tensor3 m n p 𝕜) (I : ι → m)
    (J : κ → n) :
    tensorCurResidual M 𝒜 I J = modeThreeProd (sliceWiseCurResidual M 𝒜 I J) M.pinv := by
  rw [tensorCurResidual_def,
    tensorCurApprox_eq_modeThreeProd_sub_sliceWiseCurResidual_of_mul_pinv (mul_pinv_of_isUnit hM),
    modeThreeProd_sub_left,
    modeThreeProd_modeThreeProd_pinv_of_pinv_mul 𝒜 (pinv_mul_of_isUnit hM), sub_sub_cancel]

/-- For invertible `M`, `𝒜 = tensorCurApprox M 𝒜 I J + modeThreeProd (sliceWiseCurResidual M 𝒜 I J)
M.pinv`. -/
theorem eq_tensorCurApprox_add_modeThreeProd_pinv_of_isUnit [Fintype ι] [Fintype κ] [Fintype p]
    [DecidableEq p] {M : Matrix p p 𝕜} (hM : IsUnit M) (𝒜 : Tensor3 m n p 𝕜) (I : ι → m)
    (J : κ → n) :
    𝒜 = tensorCurApprox M 𝒜 I J + modeThreeProd (sliceWiseCurResidual M 𝒜 I J) M.pinv := by
  rw [← tensorCurResidual_eq_modeThreeProd_pinv_of_isUnit hM, tensorCurResidual_def,
    add_sub_cancel]

/-- Whenever `M * M⁺ = 1`, `tensorCurApprox` is invariant under reassociating `*_M` to the
right. -/
theorem tensorCurApprox_eq_right_assoc_of_mul_pinv [Fintype ι] [Fintype κ] [Fintype p] [Fintype q]
    [DecidableEq q] {M : Matrix q p 𝕜} (hM : M * M.pinv = 1) (𝒜 : Tensor3 m n p 𝕜)
    (I : ι → m) (J : κ → n) :
    tensorCurApprox M 𝒜 I J =
      starMProd M (lateralSlices 𝒜 J)
        (starMProd M (tensorCurMiddlePinv M (subTensor 𝒜 I J)) (horizontalSlices 𝒜 I)) :=
  starMProd_assoc_of_mul_pinv hM _ _ _

/-- For invertible `M`, the $*_M$-CUR approximation interpolates `𝒜` on the sampled subtensor
`(I, J)`. -/
theorem subTensor_tensorCurApprox_of_isUnit [Fintype ι] [Fintype κ] [Fintype p] [DecidableEq p]
    {M : Matrix p p 𝕜} (hM : IsUnit M) (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n) :
    subTensor (tensorCurApprox M 𝒜 I J) I J = subTensor 𝒜 I J := by
  have hhat :
      modeThreeProd (subTensor (tensorCurApprox M 𝒜 I J) I J) M =
        modeThreeProd (subTensor 𝒜 I J) M := by
    ext k i j
    rw [modeThreeProd_subTensor, modeThreeProd_subTensor, subTensor_slice, subTensor_slice,
      modeThreeProd_tensorCurApprox_of_mul_pinv (mul_pinv_of_isUnit hM),
      Matrix.submatrix_pinvCurApprox_self]
  calc subTensor (tensorCurApprox M 𝒜 I J) I J
      = modeThreeProd (modeThreeProd (subTensor (tensorCurApprox M 𝒜 I J) I J) M) M.pinv :=
          (modeThreeProd_modeThreeProd_pinv_of_pinv_mul _ (pinv_mul_of_isUnit hM)).symm
    _ = modeThreeProd (modeThreeProd (subTensor 𝒜 I J) M) M.pinv := by rw [hhat]
    _ = subTensor 𝒜 I J :=
          modeThreeProd_modeThreeProd_pinv_of_pinv_mul _ (pinv_mul_of_isUnit hM)

end Identities

/-! ### 3. Exact Reconstruction and Table 1 Regimes -/

section ExactRecovery

variable {m n ι κ p q 𝕜 : Type*} [RCLike 𝕜]

/-- For an arbitrary full-rank or general linear map `M`, if `multiRank M (subTensor 𝒜 I J) =
multiRank M 𝒜`, then `tensorPseudoCurApprox M 𝒜 I J = modeThreeProd 𝒜 (M.pinv * M)`. -/
theorem tensorPseudoCurApprox_eq_modeThreeProd_pinv_mul_of_multiRank_eq [Fintype n] [Fintype ι]
    [Fintype κ] [Fintype p] [Fintype q] (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜)
    (I : ι → m) (J : κ → n) (hrank : multiRank M (subTensor 𝒜 I J) = multiRank M 𝒜) :
    tensorPseudoCurApprox M 𝒜 I J = modeThreeProd 𝒜 (M.pinv * M) := by
  have hslice :
      (fun k ↦ (modeThreeProd 𝒜 M k).pinvCurApprox I J) = modeThreeProd 𝒜 M := by
    funext k
    have hk : ((modeThreeProd 𝒜 M k).submatrix I J).rank = (modeThreeProd 𝒜 M k).rank := by
      have h0 := congr_fun hrank k
      simpa only [multiRank_apply, modeThreeProd_subTensor, subTensor_slice] using h0
    exact Matrix.pinvCurApprox_eq_self_of_rank_eq (modeThreeProd 𝒜 M k) I J hk
  rw [tensorPseudoCurApprox_eq_modeThreeProd_pinvCurApprox, hslice,
    modeThreeProd_modeThreeProd_pinv]

/-- **Exact $*_M$-CUR reconstruction.** If `M : Matrix p p 𝕜` is invertible and
`multiRank M (subTensor 𝒜 I J) = multiRank M 𝒜`, then `tensorCurApprox M 𝒜 I J = 𝒜`. -/
theorem tensorCurApprox_eq_self_of_multiRank_eq [Fintype n] [Fintype ι] [Fintype κ] [Fintype p]
    [DecidableEq p] {M : Matrix p p 𝕜} (hM : IsUnit M) (𝒜 : Tensor3 m n p 𝕜)
    (I : ι → m) (J : κ → n) (hrank : multiRank M (subTensor 𝒜 I J) = multiRank M 𝒜) :
    tensorCurApprox M 𝒜 I J = 𝒜 := by
  rw [tensorCurApprox_eq_tensorPseudoCurApprox_of_mul_pinv (mul_pinv_of_isUnit hM),
    tensorPseudoCurApprox_eq_modeThreeProd_pinv_mul_of_multiRank_eq M 𝒜 I J hrank,
    pinv_mul_of_isUnit hM, modeThreeProd_one]

/-- `Finset`-indexed specialization of exact $*_M$-CUR reconstruction for invertible `M`. -/
theorem tensorCurApproxFinset_eq_self_of_multiRank_eq [Fintype n] [Fintype p] [DecidableEq p]
    {M : Matrix p p 𝕜} (hM : IsUnit M) (𝒜 : Tensor3 m n p 𝕜) (I : Finset m) (J : Finset n)
    (hrank : multiRank M (subTensorFinset 𝒜 I J) = multiRank M 𝒜) :
    tensorCurApproxFinset M 𝒜 I J = 𝒜 :=
  tensorCurApprox_eq_self_of_multiRank_eq hM 𝒜 Subtype.val Subtype.val hrank

/-- **Surjective regime.** When `M` has full row rank (`Function.Injective M.vecMul`) and
`multiRank M (subTensor 𝒜 I J) = multiRank M 𝒜`, the $*_M$-CUR approximation recovers the
projected tensor `modeThreeProd 𝒜 (M.pinv * M)`. -/
theorem tensorCurApprox_eq_modeThreeProd_pinv_mul_of_vecMul_injective [Fintype n] [Fintype ι]
    [Fintype κ] [Fintype p] [Fintype q] {M : Matrix q p 𝕜} (hM : Function.Injective M.vecMul)
    (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n)
    (hrank : multiRank M (subTensor 𝒜 I J) = multiRank M 𝒜) :
    tensorCurApprox M 𝒜 I J = modeThreeProd 𝒜 (M.pinv * M) := by
  classical
  rw [tensorCurApprox_eq_tensorPseudoCurApprox_of_mul_pinv (mul_pinv_of_vecMul_injective hM),
    tensorPseudoCurApprox_eq_modeThreeProd_pinv_mul_of_multiRank_eq M 𝒜 I J hrank]

/-- `Finset`-indexed specialization of the surjective-regime projected reconstruction formula. -/
theorem tensorCurApproxFinset_eq_modeThreeProd_pinv_mul_of_vecMul_injective [Fintype n] [Fintype p]
    [Fintype q] {M : Matrix q p 𝕜} (hM : Function.Injective M.vecMul) (𝒜 : Tensor3 m n p 𝕜)
    (I : Finset m) (J : Finset n)
    (hrank : multiRank M (subTensorFinset 𝒜 I J) = multiRank M 𝒜) :
    tensorCurApproxFinset M 𝒜 I J = modeThreeProd 𝒜 (M.pinv * M) :=
  tensorCurApprox_eq_modeThreeProd_pinv_mul_of_vecMul_injective hM 𝒜 Subtype.val Subtype.val hrank

/-- **Injective regime.** When `M` has full column rank (`Function.Injective M.mulVec`) and
`multiRank M (subTensor 𝒜 I J) = multiRank M 𝒜`, the $*_M$-pseudo-CUR approximation
`tensorPseudoCurApprox M 𝒜 I J` reconstructs `𝒜` exactly. -/
theorem tensorPseudoCurApprox_eq_self_of_mulVec_injective [Fintype n] [Fintype ι] [Fintype κ]
    [Fintype p] [Fintype q] {M : Matrix q p 𝕜} (hM : Function.Injective M.mulVec)
    (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n)
    (hrank : multiRank M (subTensor 𝒜 I J) = multiRank M 𝒜) :
    tensorPseudoCurApprox M 𝒜 I J = 𝒜 := by
  classical
  rw [tensorPseudoCurApprox_eq_modeThreeProd_pinv_mul_of_multiRank_eq M 𝒜 I J hrank,
    pinv_mul_of_mulVec_injective hM, modeThreeProd_one]

/-- `Finset`-indexed specialization of exact $*_M$-pseudo-CUR reconstruction in the injective
regime. -/
theorem tensorPseudoCurApproxFinset_eq_self_of_mulVec_injective [Fintype n] [Fintype p] [Fintype q]
    {M : Matrix q p 𝕜} (hM : Function.Injective M.mulVec) (𝒜 : Tensor3 m n p 𝕜)
    (I : Finset m) (J : Finset n)
    (hrank : multiRank M (subTensorFinset 𝒜 I J) = multiRank M 𝒜) :
    tensorPseudoCurApproxFinset M 𝒜 I J = 𝒜 :=
  tensorPseudoCurApprox_eq_self_of_mulVec_injective hM 𝒜 Subtype.val Subtype.val hrank

end ExactRecovery

/-! ### 4. Non-Vacuity and Regime-Separation Witnesses -/

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

private noncomputable def hadamardWitnessM : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of ![![(1 : 𝕜), 1], ![1, -1]]

private noncomputable def hadamardWitnessMInv : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of ![![(1 : 𝕜) / 2, (1 : 𝕜) / 2], ![(1 : 𝕜) / 2, -(1 : 𝕜) / 2]]

private lemma hadamardWitnessM_mul_inv :
    (hadamardWitnessM (𝕜 := 𝕜)) * (hadamardWitnessMInv (𝕜 := 𝕜)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardWitnessM, hadamardWitnessMInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

private lemma hadamardWitnessMInv_mul :
    (hadamardWitnessMInv (𝕜 := 𝕜)) * (hadamardWitnessM (𝕜 := 𝕜)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardWitnessM, hadamardWitnessMInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

private noncomputable def hadamardWitnessHat : Tensor3 (Fin 2) (Fin 2) (Fin 2) 𝕜 :=
  fun k ↦ if k = 0 then Matrix.of ![![(1 : 𝕜), 2], ![2, 4]] else Matrix.of ![![(1 : 𝕜), 3], ![1, 3]]

private lemma hadamardWitnessHat_rank_eq_one (k : Fin 2) :
    (hadamardWitnessHat (𝕜 := 𝕜) k).rank = 1 := by
  let I₀ : Fin 1 → Fin 2 := fun _ ↦ 0
  have hsub : (hadamardWitnessHat (𝕜 := 𝕜) k).submatrix I₀ I₀ = 1 := by
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [hadamardWitnessHat, I₀]
  have hge : 1 ≤ (hadamardWitnessHat (𝕜 := 𝕜) k).rank := by
    calc 1 = (1 : Matrix (Fin 1) (Fin 1) 𝕜).rank :=
          (Matrix.rank_one (R := 𝕜) (n := Fin 1)).symm
      _ = ((hadamardWitnessHat (𝕜 := 𝕜) k).submatrix I₀ I₀).rank := by rw [hsub]
      _ ≤ (hadamardWitnessHat (𝕜 := 𝕜) k).rank := Matrix.rank_submatrix_le _ I₀ I₀
  have hle : (hadamardWitnessHat (𝕜 := 𝕜) k).rank ≤ 1 := by
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · have hfac : hadamardWitnessHat (𝕜 := 𝕜) 0 = Matrix.vecMulVec ![1, 2] ![1, 2] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [hadamardWitnessHat, Matrix.vecMulVec]; norm_num
      rw [hfac]
      exact Matrix.rank_vecMulVec_le _ _
    · have hfac : hadamardWitnessHat (𝕜 := 𝕜) 1 = Matrix.vecMulVec ![1, 1] ![1, 3] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [hadamardWitnessHat, Matrix.vecMulVec]
      rw [hfac]
      exact Matrix.rank_vecMulVec_le _ _
  omega

/-- Concrete non-vacuity witness for exact $*_M$-CUR reconstruction: using the unnormalized
$2 \times 2$ Hadamard transform $M = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ and a
tensor `𝒜` whose own frontal slices both have full rank `2` while its transform-domain slices
`(𝒜 ×₃ M) k` have rank `1`, the `1 × 1` subtensor at `(0, 0)` preserves the multirank and
recovers `𝒜` exactly. -/
theorem exists_tensorCurApprox_exact_nontrivial :
    ∃ (M : Matrix (Fin 2) (Fin 2) 𝕜) (𝒜 : Tensor3 (Fin 2) (Fin 2) (Fin 2) 𝕜)
      (I J : Fin 1 → Fin 2),
      IsUnit M ∧ Function.Injective I ∧ Function.Injective J ∧
        (∀ r : Fin 2, (𝒜 r).rank = 2) ∧
        multiRank M (subTensor 𝒜 I J) = multiRank M 𝒜 ∧
        tensorCurApprox M 𝒜 I J = 𝒜 := by
  let M : Matrix (Fin 2) (Fin 2) 𝕜 := hadamardWitnessM
  let 𝒜 : Tensor3 (Fin 2) (Fin 2) (Fin 2) 𝕜 := modeThreeProd hadamardWitnessHat hadamardWitnessMInv
  let I : Fin 1 → Fin 2 := fun _ ↦ 0
  have hM : IsUnit M :=
    ⟨⟨M, hadamardWitnessMInv, hadamardWitnessM_mul_inv, hadamardWitnessMInv_mul⟩, rfl⟩
  have hI : Function.Injective I := fun a b _ ↦ Subsingleton.elim a b
  have hhat : modeThreeProd 𝒜 M = hadamardWitnessHat := by
    rw [show 𝒜 = modeThreeProd hadamardWitnessHat hadamardWitnessMInv from rfl,
      modeThreeProd_modeThreeProd, hadamardWitnessM_mul_inv, modeThreeProd_one]
  have hrankA : ∀ r : Fin 2, (𝒜 r).rank = 2 := by
    intro r
    have hdet : (𝒜 r).det ≠ 0 := by
      fin_cases r <;>
        · simp [𝒜, hadamardWitnessMInv, hadamardWitnessHat, Matrix.det_fin_two, Fin.sum_univ_two]
          norm_num
    exact Matrix.rank_of_det_ne_zero hdet
  have hrank : multiRank M (subTensor 𝒜 I I) = multiRank M 𝒜 := by
    ext k
    simp only [multiRank_apply, modeThreeProd_subTensor, subTensor_slice, hhat]
    have hsub : (hadamardWitnessHat (𝕜 := 𝕜) k).submatrix I I = 1 := by
      fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [hadamardWitnessHat, I]
    rw [hsub, Matrix.rank_one, Fintype.card_fin, hadamardWitnessHat_rank_eq_one]
  exact ⟨M, 𝒜, I, I, hM, hI, hI, hrankA, hrank,
    tensorCurApprox_eq_self_of_multiRank_eq hM 𝒜 I I hrank⟩

private noncomputable def injCurWitnessM : Matrix (Fin 3) (Fin 2) 𝕜 :=
  Matrix.of ![![1, 0], ![0, 1], ![1, 1]]

private noncomputable def injCurWitnessG : Matrix (Fin 2) (Fin 3) 𝕜 :=
  Matrix.of ![![(2 : 𝕜) / 3, -(1 : 𝕜) / 3, (1 : 𝕜) / 3],
    ![-(1 : 𝕜) / 3, (2 : 𝕜) / 3, (1 : 𝕜) / 3]]

private lemma injCurWitnessG_mul_M :
    (injCurWitnessG (𝕜 := 𝕜)) * (injCurWitnessM (𝕜 := 𝕜)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [injCurWitnessG, injCurWitnessM, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma injCurWitnessM_mul_G_isHermitian :
    ((injCurWitnessM (𝕜 := 𝕜)) * (injCurWitnessG (𝕜 := 𝕜))).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [injCurWitnessG, injCurWitnessM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma injCurWitnessM_pinv :
    (injCurWitnessM (𝕜 := 𝕜)).pinv = injCurWitnessG (𝕜 := 𝕜) := by
  symm
  refine Matrix.IsMoorePenroseInverse.eq_pinv ⟨?_, ?_, injCurWitnessM_mul_G_isHermitian, ?_⟩
  · rw [Matrix.mul_assoc, injCurWitnessG_mul_M, Matrix.mul_one]
  · rw [injCurWitnessG_mul_M, Matrix.one_mul]
  · rw [injCurWitnessG_mul_M]; exact Matrix.isHermitian_one

private lemma injCurWitnessM_mulVec_injective :
    Function.Injective (injCurWitnessM (𝕜 := 𝕜)).mulVec := by
  intro x y hxy
  have h01 :
      ((injCurWitnessG (𝕜 := 𝕜)) * (injCurWitnessM (𝕜 := 𝕜))) *ᵥ x =
        ((injCurWitnessG (𝕜 := 𝕜)) * (injCurWitnessM (𝕜 := 𝕜))) *ᵥ y := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
  simpa only [injCurWitnessG_mul_M, Matrix.one_mulVec] using h01

/-- Concrete $3 \times 2$ injective-regime separation witness: for full-column-rank `M` and
full-multirank subtensor selection `(id, id)`, `tensorPseudoCurApprox M 𝒜 id id = 𝒜`, whereas
the standard $*_M$-CUR approximation `tensorCurApprox M 𝒜 id id` has `(0, 0, 0)` entry `107 / 54`
and fails to reconstruct `𝒜`. -/
theorem exists_tensorCurApprox_ne_self_of_mulVec_injective :
    ∃ (M : Matrix (Fin 3) (Fin 2) 𝕜) (𝒜 : Tensor3 (Fin 1) (Fin 1) (Fin 2) 𝕜),
      Function.Injective M.mulVec ∧
        multiRank M (subTensor 𝒜 id id) = multiRank M 𝒜 ∧
        tensorPseudoCurApprox M 𝒜 id id = 𝒜 ∧
        tensorCurApprox M 𝒜 id id ≠ 𝒜 := by
  let M : Matrix (Fin 3) (Fin 2) 𝕜 := injCurWitnessM
  let 𝒜 : Tensor3 (Fin 1) (Fin 1) (Fin 2) 𝕜 :=
    fun r ↦ if r = 0 then Matrix.of ![![1]] else Matrix.of ![![2]]
  have hM : Function.Injective M.mulVec := injCurWitnessM_mulVec_injective
  have hrank : multiRank M (subTensor 𝒜 id id) = multiRank M 𝒜 := rfl
  have hpseudo : tensorPseudoCurApprox M 𝒜 id id = 𝒜 :=
    tensorPseudoCurApprox_eq_self_of_mulVec_injective hM 𝒜 id id hrank
  have hhat_pinv :
      sliceWisePinv (modeThreeProd (subTensor 𝒜 id id) M) =
        fun k : Fin 3 ↦ Matrix.of fun _ _ : Fin 1 ↦ (modeThreeProd 𝒜 M k 0 0)⁻¹ := by
    ext k i j
    rw [sliceWisePinv_apply, subTensor_id_id, Matrix.pinv_unique]
    rfl
  have hval : tensorCurApprox M 𝒜 id id 0 0 0 = (107 : 𝕜) / 54 := by
    rw [tensorCurApprox_def, starMProd_def, starMProd_def, tensorCurMiddlePinv_def, hhat_pinv,
      lateralSlices_id, horizontalSlices_id]
    change modeThreeProd (facewiseProd (modeThreeProd (modeThreeProd (facewiseProd
      (modeThreeProd 𝒜 M) (modeThreeProd (modeThreeProd (fun k : Fin 3 ↦
        Matrix.of fun _ _ : Fin 1 ↦ (modeThreeProd 𝒜 M k 0 0)⁻¹) (injCurWitnessM (𝕜 := 𝕜)).pinv)
      M)) (injCurWitnessM (𝕜 := 𝕜)).pinv) M) (modeThreeProd 𝒜 M))
      (injCurWitnessM (𝕜 := 𝕜)).pinv 0 0 0 = (107 : 𝕜) / 54
    rw [injCurWitnessM_pinv]
    simp [M, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.mul_apply, Matrix.vecHead,
      modeThreeProd_entry, 𝒜, injCurWitnessM, injCurWitnessG]
    norm_num
  refine ⟨M, 𝒜, hM, hrank, hpseudo, fun hcur ↦ ?_⟩
  have h00 := congr_fun (congr_fun (congr_fun hcur 0) 0) 0
  rw [hval] at h00
  have hA0 : 𝒜 0 0 0 = (1 : 𝕜) := by simp [𝒜]
  rw [hA0] at h00
  norm_num at h00

end Witnesses

end Papers.arxiv_2602_09539
