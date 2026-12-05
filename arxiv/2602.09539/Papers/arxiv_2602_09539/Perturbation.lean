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
public import Papers.arxiv_2602_09539.MatrixPerturbation
public import Papers.arxiv_2602_09539.TensorCUR

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Perturbation Analysis for the $*_M$-Tensor CUR Decomposition

This module formalizes the repaired $*_M$-CUR perturbation theorem from *Tensor CUR Decomposition
under the Linear-Map-Based Tensor-Tensor Multiplication* (`arXiv:2602.09539v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with a non-trivial $2 \times 2
\times 2$ Hadamard witness and compiling counterexamples demonstrating why each of the three
omitted hypotheses in the un-repaired source statement is necessary.

## Main declarations

- `Papers.arxiv_2602_09539.tensorCurPerturbConst`,
  `Papers.arxiv_2602_09539.tensorCurPerturbConst_def`,
  `Papers.arxiv_2602_09539.tensorCurPerturbConst_eq_matrixCurPerturbConst`,
  `Papers.arxiv_2602_09539.tensorCurPerturbConst_nonneg`,
  `Papers.arxiv_2602_09539.tensorCurPerturbConst_mono`: explicit perturbation constant
  $C(\|\mathcal{C}\|_{2,*_M}, \|\mathcal{U}^+\|_{2,*_M}, \|\mathcal{R}\|_{2,*_M})$.
- `Papers.arxiv_2602_09539.tensorSpectralNorm_sub_tensorCurApprox_le_quadratic`,
  `Papers.arxiv_2602_09539.tensorSpectralNorm_sub_tensorCurApprox_le`,
  `Papers.arxiv_2602_09539.exists_const_tensorSpectralNorm_sub_tensorCurApprox_le`,
  `Papers.arxiv_2602_09539.tensorSpectralNorm_sub_tensorCurApprox_le_of_card_eq`,
  `Papers.arxiv_2602_09539.tensorSpectralNorm_sub_tensorCurApprox_finset_le`: repaired quadratic,
  linear (`‖ℰ‖_{2,*_M} ≤ 1`), existential, square full-rank submatrix, and `Finset`-indexed
  $*_M$-CUR perturbation bounds.
- `Papers.arxiv_2602_09539.exists_tensorCurApprox_perturb_nontrivial`: concrete $2 \times 2
  \times 2$ invertible Hadamard witness with rank-1 transform slices and nonzero perturbation
  $\mathcal{E} \neq 0$.
- `Papers.arxiv_2602_09539.counterexample_perturbation_without_rank_equality`,
  `Papers.arxiv_2602_09539.counterexample_perturbation_without_core_rank_preservation`,
  `Papers.arxiv_2602_09539.counterexample_perturbation_without_smallness`: compiling
  counterexamples for the three hypotheses omitted in the source statement.

## Source correspondence

- Section 3.1, Theorem 3.2 (`\label{thm:perturbation_CUR}`,
  `main.tex`, lines 261–290): `tensorCurPerturbConst`,
  `tensorSpectralNorm_sub_tensorCurApprox_le_quadratic`,
  `tensorSpectralNorm_sub_tensorCurApprox_le`,
  `exists_const_tensorSpectralNorm_sub_tensorCurApprox_le`,
  `tensorSpectralNorm_sub_tensorCurApprox_le_of_card_eq`,
  `tensorSpectralNorm_sub_tensorCurApprox_finset_le`.

## Formalization Notes

In `arXiv:2602.09539v1` (`Section 3.1, Theorem 3.2`, lines
264–290), the stated perturbation inequality $\|\mathcal{A} - \widetilde{\mathcal{A}}\|_{2,*_M}
\le C \|\mathcal{E}\|_{2,*_M}$ omits three necessary hypotheses, each proved indispensable in
`section ErrataCounterexamples` (see `README.md#formalization-notes`):
1. Unperturbed multirank equality $\mathrm{rank}_m(\mathcal{U}) = \mathrm{rank}_m(\mathcal{A})$,
   without which even $\mathcal{E} = 0$ yields $\|\mathcal{A} - \widetilde{\mathcal{A}}\|_{2,*_M}
   = 1 > 0 = C \|\mathcal{E}\|_{2,*_M}$ (`counterexample_perturbation_without_rank_equality`).
2. Perturbed core multirank preservation $\mathrm{rank}_m(\mathcal{U}_{\mathcal{E}}) =
   \mathrm{rank}_m(\mathcal{U})$ (automatic only when $I, J$ are square of size $r$ and
   $\mathcal{U}$ has full multirank $r$), without which arbitrarily small $\mathcal{E}$ can
   increase the core rank and keep $\|\mathcal{A} - \widetilde{\mathcal{A}}\|_{2,*_M} \ge 1$
   (`counterexample_perturbation_without_core_rank_preservation`).
3. An explicit smallness bound (such as $\|\mathcal{E}\|_{2,*_M} \le 1$) turning the quadratic
   matrix CUR perturbation term $O(\|\mathcal{E}\|_{2,*_M}^2)$ into a linear bound
   $C \|\mathcal{E}\|_{2,*_M}$ with $C$ independent of $\mathcal{E}$
   (`counterexample_perturbation_without_smallness`).
-/

@[expose] public section

namespace Papers.arxiv_2602_09539

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

/-! ### 1. Tensor CUR Perturbation Constant -/

section PerturbConst

/-- Explicit perturbation constant
`2 * uPinv * r + 7 * c * uPinv ^ 2 * r + 2 * (c + 1) * uPinv` in the $*_M$-CUR perturbation
bound, matching `matrixCurPerturbConst`. -/
def tensorCurPerturbConst (c uPinv r : ℝ) : ℝ :=
  matrixCurPerturbConst c uPinv r

/-- Definitional expansion of `tensorCurPerturbConst`. -/
theorem tensorCurPerturbConst_def (c uPinv r : ℝ) :
    tensorCurPerturbConst c uPinv r =
      2 * uPinv * r + 7 * c * uPinv ^ 2 * r + 2 * (c + 1) * uPinv := rfl

/-- Identification of `tensorCurPerturbConst` with `matrixCurPerturbConst`. -/
theorem tensorCurPerturbConst_eq_matrixCurPerturbConst (c uPinv r : ℝ) :
    tensorCurPerturbConst c uPinv r = matrixCurPerturbConst c uPinv r := rfl

/-- Non-negativity of `tensorCurPerturbConst` for non-negative norm arguments. -/
theorem tensorCurPerturbConst_nonneg {c uPinv r : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ uPinv)
    (hr : 0 ≤ r) : 0 ≤ tensorCurPerturbConst c uPinv r := by
  rw [tensorCurPerturbConst_def]
  positivity

/-- Monotonicity of `tensorCurPerturbConst` in each non-negative norm argument. -/
theorem tensorCurPerturbConst_mono {c₁ c₂ u₁ u₂ r₁ r₂ : ℝ} (hc₁ : 0 ≤ c₁) (hu₁ : 0 ≤ u₁)
    (hr₁ : 0 ≤ r₁) (hc : c₁ ≤ c₂) (hu : u₁ ≤ u₂) (hr : r₁ ≤ r₂) :
    tensorCurPerturbConst c₁ u₁ r₁ ≤ tensorCurPerturbConst c₂ u₂ r₂ := by
  rw [tensorCurPerturbConst_def, tensorCurPerturbConst_def]
  have hc₂ : 0 ≤ c₂ := hc₁.trans hc
  have hu₂ : 0 ≤ u₂ := hu₁.trans hu
  have hr₂ : 0 ≤ r₂ := hr₁.trans hr
  gcongr

end PerturbConst

/-! ### 2. Repaired $*_M$-CUR Tensor Perturbation Bounds -/

section PerturbationBounds

variable {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq n] [DecidableEq p]

omit [Fintype m] [Fintype n] [DecidableEq n] in
private lemma modeThreeProd_sub_tensorCurApprox_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix p p 𝕜} (hM : IsUnit M) (𝒜 ℰ : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n)
    (k : p) :
    modeThreeProd (𝒜 - tensorCurApprox M (𝒜 + ℰ) I J) M k =
      modeThreeProd 𝒜 M k -
        (modeThreeProd 𝒜 M k + modeThreeProd ℰ M k).pinvCurApprox I J := by
  rw [modeThreeProd_sub_left, Pi.sub_apply,
    modeThreeProd_tensorCurApprox_of_mul_pinv (mul_pinv_of_isUnit hM), modeThreeProd_add_left,
    Pi.add_apply]

/-- **Quadratic $*_M$-CUR perturbation bound** for invertible $M$, without requiring
$\|\mathcal{E}\|_{2,*_M} \le 1$, assuming unperturbed multirank equality, perturbed core multirank
preservation, and the slice-wise singular-value gap condition. -/
theorem tensorSpectralNorm_sub_tensorCurApprox_le_quadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {μ : ℝ} {M : Matrix p p 𝕜} (hM : IsUnit M)
    (𝒜 ℰ : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n)
    (hI : Function.Injective I) (hJ : Function.Injective J)
    (hrank : multiRank M (subTensor 𝒜 I J) = multiRank M 𝒜)
    (hrankE : multiRank M (subTensor (𝒜 + ℰ) I J) = multiRank M (subTensor 𝒜 I J))
    (hμ : 1 ≤ μ)
    (hgap : ∀ k : p, 1 ≤ (modeThreeProd (subTensor 𝒜 I J) M k).rank →
      2 * μ * ‖(modeThreeProd ℰ M k).submatrix I J‖ <
        (modeThreeProd (subTensor 𝒜 I J) M k).toEuclideanLin.singularValues
          ((modeThreeProd (subTensor 𝒜 I J) M k).rank - 1)) :
    tensorSpectralNorm M (𝒜 - tensorCurApprox M (𝒜 + ℰ) I J) ≤
      (2 * tensorSpectralNorm M (tensorCurMiddlePinv M (subTensor 𝒜 I J)) *
            tensorSpectralNorm M (horizontalSlices 𝒜 I) +
          7 * tensorSpectralNorm M (lateralSlices 𝒜 J) *
            tensorSpectralNorm M (tensorCurMiddlePinv M (subTensor 𝒜 I J)) ^ 2 *
            tensorSpectralNorm M (horizontalSlices 𝒜 I) +
          2 * tensorSpectralNorm M (lateralSlices 𝒜 J) *
            tensorSpectralNorm M (tensorCurMiddlePinv M (subTensor 𝒜 I J))) *
        tensorSpectralNorm M ℰ +
        2 * tensorSpectralNorm M (tensorCurMiddlePinv M (subTensor 𝒜 I J)) *
          tensorSpectralNorm M ℰ ^ 2 := by
  let c := tensorSpectralNorm M (lateralSlices 𝒜 J)
  let uPinv := tensorSpectralNorm M (tensorCurMiddlePinv M (subTensor 𝒜 I J))
  let r := tensorSpectralNorm M (horizontalSlices 𝒜 I)
  let e := tensorSpectralNorm M ℰ
  have hc_nonneg : 0 ≤ c := tensorSpectralNorm_nonneg M _
  have hu_nonneg : 0 ≤ uPinv := tensorSpectralNorm_nonneg M _
  have hr_nonneg : 0 ≤ r := tensorSpectralNorm_nonneg M _
  have he_nonneg : 0 ≤ e := tensorSpectralNorm_nonneg M ℰ
  have hrhs : 0 ≤ (2 * uPinv * r + 7 * c * uPinv ^ 2 * r + 2 * c * uPinv) * e +
      2 * uPinv * e ^ 2 := by
    positivity
  refine (tensorSpectralNorm_le_iff M _ hrhs).mpr fun k ↦ ?_
  rw [modeThreeProd_sub_tensorCurApprox_eq hM]
  have hrank_k : ((modeThreeProd 𝒜 M k).submatrix I J).rank = (modeThreeProd 𝒜 M k).rank := by
    simpa only [multiRank_apply, modeThreeProd_subTensor, subTensor_slice] using congr_fun hrank k
  have hrankE_k : ((modeThreeProd 𝒜 M k + modeThreeProd ℰ M k).submatrix I J).rank =
      ((modeThreeProd 𝒜 M k).submatrix I J).rank := by
    simpa only [multiRank_apply, modeThreeProd_subTensor, subTensor_slice,
      modeThreeProd_add_left, Pi.add_apply] using congr_fun hrankE k
  have hgap_k : 1 ≤ ((modeThreeProd 𝒜 M k).submatrix I J).rank →
      2 * μ * ‖(modeThreeProd ℰ M k).submatrix I J‖ <
        ((modeThreeProd 𝒜 M k).submatrix I J).toEuclideanLin.singularValues
          (((modeThreeProd 𝒜 M k).submatrix I J).rank - 1) := by
    rw [show (modeThreeProd 𝒜 M k).submatrix I J = modeThreeProd (subTensor 𝒜 I J) M k by
      rw [← subTensor_slice, ← modeThreeProd_subTensor]]
    exact hgap k
  have hmat := l2_opNorm_sub_pinvCurApprox_le_quadratic (modeThreeProd 𝒜 M k)
    (modeThreeProd ℰ M k) I J hI hJ hrank_k hrankE_k hμ hgap_k
  dsimp only at hmat
  have hCk : ‖(modeThreeProd 𝒜 M k).submatrix id J‖ ≤ c := by
    rw [← lateralSlices_slice, ← modeThreeProd_lateralSlices]
    exact l2_opNorm_modeThreeProd_le M (lateralSlices 𝒜 J) k
  have hRk : ‖(modeThreeProd 𝒜 M k).submatrix I id‖ ≤ r := by
    rw [← horizontalSlices_slice, ← modeThreeProd_horizontalSlices]
    exact l2_opNorm_modeThreeProd_le M (horizontalSlices 𝒜 I) k
  have hUk : ‖((modeThreeProd 𝒜 M k).submatrix I J).pinv‖ ≤ uPinv := by
    rw [show ((modeThreeProd 𝒜 M k).submatrix I J).pinv =
        modeThreeProd (tensorCurMiddlePinv M (subTensor 𝒜 I J)) M k by
      rw [modeThreeProd_tensorCurMiddlePinv_of_mul_pinv (mul_pinv_of_isUnit hM),
        sliceWisePinv_apply, modeThreeProd_subTensor, subTensor_slice]]
    exact l2_opNorm_modeThreeProd_le M (tensorCurMiddlePinv M (subTensor 𝒜 I J)) k
  have hEk : ‖modeThreeProd ℰ M k‖ ≤ e := l2_opNorm_modeThreeProd_le M ℰ k
  exact hmat.trans (by gcongr)

/-- **Repaired $*_M$-CUR perturbation bound**: for invertible $M$, injective index maps $I, J$,
multirank equality $\mathrm{rank}_m(\mathcal{U}) = \mathrm{rank}_m(\mathcal{A})$, perturbed core
multirank preservation $\mathrm{rank}_m(\mathcal{U}_{\mathcal{E}}) = \mathrm{rank}_m(\mathcal{U})$,
small perturbation $\|\mathcal{E}\|_{2,*_M} \le 1$, and the slice-wise singular-value gap,
$\|\mathcal{A} - \widetilde{\mathcal{A}}\|_{2,*_M} \le
C(\|\mathcal{C}\|_{2,*_M}, \|\mathcal{U}^+\|_{2,*_M}, \|\mathcal{R}\|_{2,*_M})
\|\mathcal{E}\|_{2,*_M}$. -/
theorem tensorSpectralNorm_sub_tensorCurApprox_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {μ : ℝ} {M : Matrix p p 𝕜} (hM : IsUnit M)
    (𝒜 ℰ : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n)
    (hI : Function.Injective I) (hJ : Function.Injective J)
    (hrank : multiRank M (subTensor 𝒜 I J) = multiRank M 𝒜)
    (hrankE : multiRank M (subTensor (𝒜 + ℰ) I J) = multiRank M (subTensor 𝒜 I J))
    (hμ : 1 ≤ μ) (hℰ : tensorSpectralNorm M ℰ ≤ 1)
    (hgap : ∀ k : p, 1 ≤ (modeThreeProd (subTensor 𝒜 I J) M k).rank →
      2 * μ * ‖(modeThreeProd ℰ M k).submatrix I J‖ <
        (modeThreeProd (subTensor 𝒜 I J) M k).toEuclideanLin.singularValues
          ((modeThreeProd (subTensor 𝒜 I J) M k).rank - 1)) :
    tensorSpectralNorm M (𝒜 - tensorCurApprox M (𝒜 + ℰ) I J) ≤
      tensorCurPerturbConst
          (tensorSpectralNorm M (lateralSlices 𝒜 J))
          (tensorSpectralNorm M (tensorCurMiddlePinv M (subTensor 𝒜 I J)))
          (tensorSpectralNorm M (horizontalSlices 𝒜 I)) *
        tensorSpectralNorm M ℰ := by
  have hquad := tensorSpectralNorm_sub_tensorCurApprox_le_quadratic hM 𝒜 ℰ I J hI hJ
    hrank hrankE hμ hgap
  have he_nonneg : 0 ≤ tensorSpectralNorm M ℰ := tensorSpectralNorm_nonneg M ℰ
  have hu_nonneg : 0 ≤ tensorSpectralNorm M (tensorCurMiddlePinv M (subTensor 𝒜 I J)) :=
    tensorSpectralNorm_nonneg M _
  have hsq : tensorSpectralNorm M ℰ ^ 2 ≤ tensorSpectralNorm M ℰ := by nlinarith
  refine hquad.trans ?_
  rw [tensorCurPerturbConst_def]
  nlinarith

/-- Existential-constant form of the repaired $*_M$-CUR perturbation bound. -/
theorem exists_const_tensorSpectralNorm_sub_tensorCurApprox_le {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {μ : ℝ} {M : Matrix p p 𝕜} (hM : IsUnit M)
    (𝒜 ℰ : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n)
    (hI : Function.Injective I) (hJ : Function.Injective J)
    (hrank : multiRank M (subTensor 𝒜 I J) = multiRank M 𝒜)
    (hrankE : multiRank M (subTensor (𝒜 + ℰ) I J) = multiRank M (subTensor 𝒜 I J))
    (hμ : 1 ≤ μ) (hℰ : tensorSpectralNorm M ℰ ≤ 1)
    (hgap : ∀ k : p, 1 ≤ (modeThreeProd (subTensor 𝒜 I J) M k).rank →
      2 * μ * ‖(modeThreeProd ℰ M k).submatrix I J‖ <
        (modeThreeProd (subTensor 𝒜 I J) M k).toEuclideanLin.singularValues
          ((modeThreeProd (subTensor 𝒜 I J) M k).rank - 1)) :
    ∃ C : ℝ, 0 ≤ C ∧
      tensorSpectralNorm M (𝒜 - tensorCurApprox M (𝒜 + ℰ) I J) ≤ C * tensorSpectralNorm M ℰ := by
  classical
  exact ⟨tensorCurPerturbConst
      (tensorSpectralNorm M (lateralSlices 𝒜 J))
      (tensorSpectralNorm M (tensorCurMiddlePinv M (subTensor 𝒜 I J)))
      (tensorSpectralNorm M (horizontalSlices 𝒜 I)),
    tensorCurPerturbConst_nonneg (tensorSpectralNorm_nonneg _ _) (tensorSpectralNorm_nonneg _ _)
      (tensorSpectralNorm_nonneg _ _),
    tensorSpectralNorm_sub_tensorCurApprox_le hM 𝒜 ℰ I J hI hJ hrank hrankE hμ hℰ hgap⟩

/-- **Square full-rank submatrix corollary**: when $I, J$ select a square $r \times r$ core with
$r \ge 1$ and $\mathrm{rank}_m(\mathcal{U}) = \mathrm{rank}_m(\mathcal{A}) = (r, \dots, r)$,
perturbed core multirank preservation $\mathrm{rank}_m(\mathcal{U}_{\mathcal{E}}) =
\mathrm{rank}_m(\mathcal{U})$ follows automatically from the singular-value gap via Weyl's
inequality (`rank_eq_of_card_eq_of_lt`). -/
theorem tensorSpectralNorm_sub_tensorCurApprox_le_of_card_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {r : ℕ} {μ : ℝ} {M : Matrix p p 𝕜} (hM : IsUnit M)
    (𝒜 ℰ : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n)
    (hI : Function.Injective I) (hJ : Function.Injective J)
    (hι : Fintype.card ι = r) (hκ : Fintype.card κ = r) (hr : 1 ≤ r)
    (hrankA : multiRank M 𝒜 = fun _ ↦ r)
    (hrankU : multiRank M (subTensor 𝒜 I J) = fun _ ↦ r)
    (hμ : 1 ≤ μ) (hℰ : tensorSpectralNorm M ℰ ≤ 1)
    (hgap : ∀ k : p, 2 * μ * ‖(modeThreeProd ℰ M k).submatrix I J‖ <
      (modeThreeProd (subTensor 𝒜 I J) M k).toEuclideanLin.singularValues (r - 1)) :
    tensorSpectralNorm M (𝒜 - tensorCurApprox M (𝒜 + ℰ) I J) ≤
      tensorCurPerturbConst
          (tensorSpectralNorm M (lateralSlices 𝒜 J))
          (tensorSpectralNorm M (tensorCurMiddlePinv M (subTensor 𝒜 I J)))
          (tensorSpectralNorm M (horizontalSlices 𝒜 I)) *
        tensorSpectralNorm M ℰ := by
  have hrank : multiRank M (subTensor 𝒜 I J) = multiRank M 𝒜 := hrankU.trans hrankA.symm
  have hrank_slice : ∀ k : p, (modeThreeProd (subTensor 𝒜 I J) M k).rank = r := fun k ↦ by
    simpa only [multiRank_apply] using congr_fun hrankU k
  have hrankE : multiRank M (subTensor (𝒜 + ℰ) I J) = multiRank M (subTensor 𝒜 I J) := by
    ext k
    simp only [multiRank_apply]
    have hdiff : modeThreeProd (subTensor (𝒜 + ℰ) I J) M k -
        modeThreeProd (subTensor 𝒜 I J) M k = (modeThreeProd ℰ M k).submatrix I J := by
      rw [← Pi.sub_apply, ← modeThreeProd_sub_left, subTensor_add, add_sub_cancel_left,
        modeThreeProd_subTensor, subTensor_slice]
    have hrank_k : (modeThreeProd (subTensor (𝒜 + ℰ) I J) M k).rank = r :=
      rank_eq_of_card_eq_of_lt (modeThreeProd (subTensor 𝒜 I J) M k)
        (modeThreeProd (subTensor (𝒜 + ℰ) I J) M k) hι hκ hr (hrank_slice k) hμ
        (by rw [hdiff]; exact hgap k)
    rw [hrank_k, hrank_slice k]
  have hgap' : ∀ k : p, 1 ≤ (modeThreeProd (subTensor 𝒜 I J) M k).rank →
      2 * μ * ‖(modeThreeProd ℰ M k).submatrix I J‖ <
        (modeThreeProd (subTensor 𝒜 I J) M k).toEuclideanLin.singularValues
          ((modeThreeProd (subTensor 𝒜 I J) M k).rank - 1) := fun k _ ↦ by
    rw [hrank_slice k]
    exact hgap k
  exact tensorSpectralNorm_sub_tensorCurApprox_le hM 𝒜 ℰ I J hI hJ hrank hrankE hμ hℰ hgap'

/-- `Finset`-indexed specialization of the repaired $*_M$-CUR perturbation bound. -/
theorem tensorSpectralNorm_sub_tensorCurApprox_finset_le [DecidableEq m] {μ : ℝ}
    {M : Matrix p p 𝕜} (hM : IsUnit M) (𝒜 ℰ : Tensor3 m n p 𝕜) (I : Finset m) (J : Finset n)
    (hrank : multiRank M (subTensorFinset 𝒜 I J) = multiRank M 𝒜)
    (hrankE : multiRank M (subTensorFinset (𝒜 + ℰ) I J) = multiRank M (subTensorFinset 𝒜 I J))
    (hμ : 1 ≤ μ) (hℰ : tensorSpectralNorm M ℰ ≤ 1)
    (hgap : ∀ k : p, 1 ≤ (modeThreeProd (subTensorFinset 𝒜 I J) M k).rank →
      2 * μ * ‖(modeThreeProd ℰ M k).submatrix ((↑) : I → m) ((↑) : J → n)‖ <
        (modeThreeProd (subTensorFinset 𝒜 I J) M k).toEuclideanLin.singularValues
          ((modeThreeProd (subTensorFinset 𝒜 I J) M k).rank - 1)) :
    tensorSpectralNorm M (𝒜 - tensorCurApproxFinset M (𝒜 + ℰ) I J) ≤
      tensorCurPerturbConst
          (tensorSpectralNorm M (lateralSlicesFinset 𝒜 J))
          (tensorSpectralNorm M (tensorCurMiddlePinv M (subTensorFinset 𝒜 I J)))
          (tensorSpectralNorm M (horizontalSlicesFinset 𝒜 I)) *
        tensorSpectralNorm M ℰ :=
  tensorSpectralNorm_sub_tensorCurApprox_le hM 𝒜 ℰ ((↑) : I → m) ((↑) : J → n)
    Subtype.val_injective Subtype.val_injective hrank hrankE hμ hℰ hgap

end PerturbationBounds

/-! ### 3. Shared Singular-Value and Entrywise Matrix Norm Helpers -/

section Helpers

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma norm_entry_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n 𝕜) (i₀ : m) (j₀ : n) : ‖B i₀ j₀‖ ≤ ‖B‖ := by
  let x : EuclideanSpace 𝕜 n := PiLp.single 2 j₀ 1
  have hx : ‖x‖ = 1 := by simp [x, PiLp.norm_single]
  let v : EuclideanSpace 𝕜 m := (EuclideanSpace.equiv m 𝕜).symm (B *ᵥ x.ofLp)
  have hv : v.ofLp i₀ = B i₀ j₀ := by simp [v, x, Matrix.mulVec_single]
  have h := PiLp.norm_apply_le v i₀
  rw [hv] at h
  exact h.trans (by simpa [v, hx] using B.l2_opNorm_mulVec x)

private lemma l2_opNorm_one_fin_one : ‖(1 : Matrix (Fin 1) (Fin 1) 𝕜)‖ = 1 := by simp

private lemma singularValues_one_fin_one :
    (1 : Matrix (Fin 1) (Fin 1) 𝕜).toEuclideanLin.singularValues 0 = 1 := by
  have hrank : (1 : Matrix (Fin 1) (Fin 1) 𝕜).rank = 1 := by
    rw [Matrix.rank_one, Fintype.card_fin]
  have hinv :
      ((1 : Matrix (Fin 1) (Fin 1) 𝕜).toEuclideanLin.singularValues 0)⁻¹ = 1 := by
    have h := l2_opNorm_pinv_eq_inv_singularValues (1 : Matrix (Fin 1) (Fin 1) 𝕜)
      (by rw [hrank])
    rw [hrank, Nat.sub_self, Matrix.pinv_one, l2_opNorm_one_fin_one] at h
    exact h.symm
  simpa using congrArg Inv.inv hinv

end Helpers

/-! ### 4. Non-Trivial Intended-Domain Perturbation Witness -/

section Witness

variable {𝕜 : Type*} [RCLike 𝕜]

private noncomputable def hadamardPerturbM : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of ![![(1 : 𝕜), 1], ![1, -1]]

private noncomputable def hadamardPerturbMInv : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of ![![(1 : 𝕜) / 2, (1 : 𝕜) / 2], ![(1 : 𝕜) / 2, -(1 : 𝕜) / 2]]

private lemma hadamardPerturbM_mul_inv :
    (hadamardPerturbM (𝕜 := 𝕜)) * (hadamardPerturbMInv (𝕜 := 𝕜)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardPerturbM, hadamardPerturbMInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

private lemma hadamardPerturbMInv_mul :
    (hadamardPerturbMInv (𝕜 := 𝕜)) * (hadamardPerturbM (𝕜 := 𝕜)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardPerturbM, hadamardPerturbMInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

private noncomputable def hadamardPerturbHat : Tensor3 (Fin 2) (Fin 2) (Fin 2) 𝕜 :=
  fun k ↦ if k = 0 then Matrix.of ![![(1 : 𝕜), 2], ![2, 4]] else Matrix.of ![![(1 : 𝕜), 3], ![1, 3]]

private lemma hadamardPerturbHat_rank_eq_one (k : Fin 2) :
    (hadamardPerturbHat (𝕜 := 𝕜) k).rank = 1 := by
  let I₀ : Fin 1 → Fin 2 := fun _ ↦ 0
  have hsub : (hadamardPerturbHat (𝕜 := 𝕜) k).submatrix I₀ I₀ = 1 := by
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [hadamardPerturbHat, I₀]
  have hge : 1 ≤ (hadamardPerturbHat (𝕜 := 𝕜) k).rank := by
    calc 1 = (1 : Matrix (Fin 1) (Fin 1) 𝕜).rank :=
          (Matrix.rank_one (R := 𝕜) (n := Fin 1)).symm
      _ = ((hadamardPerturbHat (𝕜 := 𝕜) k).submatrix I₀ I₀).rank := by rw [hsub]
      _ ≤ (hadamardPerturbHat (𝕜 := 𝕜) k).rank := Matrix.rank_submatrix_le _ I₀ I₀
  have hle : (hadamardPerturbHat (𝕜 := 𝕜) k).rank ≤ 1 := by
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · have hfac : hadamardPerturbHat (𝕜 := 𝕜) 0 = Matrix.vecMulVec ![1, 2] ![1, 2] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [hadamardPerturbHat, Matrix.vecMulVec]; norm_num
      rw [hfac]
      exact Matrix.rank_vecMulVec_le _ _
    · have hfac : hadamardPerturbHat (𝕜 := 𝕜) 1 = Matrix.vecMulVec ![1, 1] ![1, 3] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [hadamardPerturbHat, Matrix.vecMulVec]
      rw [hfac]
      exact Matrix.rank_vecMulVec_le _ _
  omega

/-- Concrete non-vacuity witness for the repaired $*_M$-CUR perturbation theorem: using the
$2 \times 2$ invertible Hadamard transform $M = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$, a
tensor $\mathcal{A} \in \mathbb{K}^{2 \times 2 \times 2}$ whose original slices have full rank
$2$ while its transform slices have rank $1$, strict $1 \times 1$ index maps $I, J$, and a
nonzero perturbation $\mathcal{E} \neq 0$, all hypotheses of the square full-rank submatrix
perturbation bound hold and yield the linear error bound. -/
theorem exists_tensorCurApprox_perturb_nontrivial :
    ∃ (M : Matrix (Fin 2) (Fin 2) 𝕜) (𝒜 ℰ : Tensor3 (Fin 2) (Fin 2) (Fin 2) 𝕜)
      (I J : Fin 1 → Fin 2) (μ : ℝ),
      IsUnit M ∧ Function.Injective I ∧ Function.Injective J ∧
        (∀ r : Fin 2, (𝒜 r).rank = 2) ∧
        ℰ ≠ 0 ∧
        multiRank M 𝒜 = (fun _ ↦ 1) ∧
        multiRank M (subTensor 𝒜 I J) = (fun _ ↦ 1) ∧
        1 ≤ μ ∧
        tensorSpectralNorm M ℰ ≤ 1 ∧
        (∀ k : Fin 2,
          2 * μ * ‖(modeThreeProd ℰ M k).submatrix I J‖ <
            (modeThreeProd (subTensor 𝒜 I J) M k).toEuclideanLin.singularValues (1 - 1)) ∧
        tensorSpectralNorm M (𝒜 - tensorCurApprox M (𝒜 + ℰ) I J) ≤
          tensorCurPerturbConst
              (tensorSpectralNorm M (lateralSlices 𝒜 J))
              (tensorSpectralNorm M (tensorCurMiddlePinv M (subTensor 𝒜 I J)))
              (tensorSpectralNorm M (horizontalSlices 𝒜 I)) *
            tensorSpectralNorm M ℰ := by
  let M : Matrix (Fin 2) (Fin 2) 𝕜 := hadamardPerturbM
  let 𝒜 : Tensor3 (Fin 2) (Fin 2) (Fin 2) 𝕜 :=
    modeThreeProd hadamardPerturbHat hadamardPerturbMInv
  let ℰ : Tensor3 (Fin 2) (Fin 2) (Fin 2) 𝕜 :=
    fun r ↦ if r = 0 then Matrix.of ![![((1 : 𝕜) / 8), 0], ![0, 0]] else 0
  let I : Fin 1 → Fin 2 := fun _ ↦ 0
  have hM : IsUnit M :=
    ⟨⟨M, hadamardPerturbMInv, hadamardPerturbM_mul_inv, hadamardPerturbMInv_mul⟩, rfl⟩
  have hI : Function.Injective I := fun a b _ ↦ Subsingleton.elim a b
  have hhat : modeThreeProd 𝒜 M = hadamardPerturbHat := by
    rw [show 𝒜 = modeThreeProd hadamardPerturbHat hadamardPerturbMInv from rfl,
      modeThreeProd_modeThreeProd, hadamardPerturbM_mul_inv, modeThreeProd_one]
  have hrankA_full : ∀ r : Fin 2, (𝒜 r).rank = 2 := by
    intro r
    have hdet : (𝒜 r).det ≠ 0 := by
      fin_cases r <;>
        · simp [𝒜, hadamardPerturbMInv, hadamardPerturbHat, Matrix.det_fin_two, Fin.sum_univ_two]
          norm_num
    exact Matrix.rank_of_det_ne_zero hdet
  have hE_ne : ℰ ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun (congr_fun h0 0) 0) 0
    simp only [ℰ, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Pi.zero_apply,
      Matrix.zero_apply] at h00
    norm_num at h00
  have hrankA : multiRank M 𝒜 = fun _ ↦ 1 := by
    ext k
    rw [multiRank_apply, hhat, hadamardPerturbHat_rank_eq_one]
  have hU_eq : ∀ k : Fin 2, modeThreeProd (subTensor 𝒜 I I) M k = 1 := by
    intro k
    rw [modeThreeProd_subTensor, subTensor_slice, hhat]
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [hadamardPerturbHat, I]
  have hrankU : multiRank M (subTensor 𝒜 I I) = fun _ ↦ 1 := by
    ext k
    rw [multiRank_apply, hU_eq k, Matrix.rank_one, Fintype.card_fin]
  have hE_hat : ∀ k : Fin 2,
      modeThreeProd ℰ M k = Matrix.of ![![((1 : 𝕜) / 8), 0], ![0, 0]] := by
    intro k
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [ℰ, M, hadamardPerturbM, modeThreeProd_entry, Fin.sum_univ_two]
  have hE_norm_k : ∀ k : Fin 2, ‖modeThreeProd ℰ M k‖ ≤ (1 : ℝ) / 8 := fun k ↦ by
    refine (l2_opNorm_le_sqrt_sum_sq _).trans ?_
    simp only [hE_hat k, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    have hnorm : ‖(1 : 𝕜) / 8‖ = (1 : ℝ) / 8 := by
      have : ((1 : 𝕜) / 8) = (((1 : ℝ) / 8 : ℝ) : 𝕜) := by push_cast; ring
      rw [this, RCLike.norm_ofReal, abs_of_pos (by norm_num)]
    rw [hnorm, Real.sqrt_sq (by norm_num)]
  have hℰ : tensorSpectralNorm M ℰ ≤ 1 :=
    (tensorSpectralNorm_le_iff M ℰ zero_le_one).mpr fun k ↦ (hE_norm_k k).trans (by norm_num)
  have hgap : ∀ k : Fin 2,
      2 * (1 : ℝ) * ‖(modeThreeProd ℰ M k).submatrix I I‖ <
        (modeThreeProd (subTensor 𝒜 I I) M k).toEuclideanLin.singularValues (1 - 1) := by
    intro k
    have hsubE : ‖(modeThreeProd ℰ M k).submatrix I I‖ ≤ (1 : ℝ) / 8 :=
      (l2_opNorm_submatrix_le_of_injective _ hI hI).trans (hE_norm_k k)
    rw [hU_eq k, Nat.sub_self, singularValues_one_fin_one]
    linarith
  exact ⟨M, 𝒜, ℰ, I, I, 1, hM, hI, hI, hrankA_full, hE_ne, hrankA, hrankU, le_rfl, hℰ, hgap,
    tensorSpectralNorm_sub_tensorCurApprox_le_of_card_eq hM 𝒜 ℰ I I hI hI (Fintype.card_fin 1)
      (Fintype.card_fin 1) le_rfl hrankA hrankU le_rfl hℰ hgap⟩

end Witness

/-! ### 5. Compiling Counterexamples for Un-Repaired Source Hypotheses -/

section ErrataCounterexamples

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma norm_sub_pinvCurApprox_le_tensorSpectralNorm_one {m n ι κ : Type*} [Fintype m]
    [Fintype n] [Fintype ι] [Fintype κ] [DecidableEq n]
    (𝒜 ℰ : Tensor3 m n (Fin 1) 𝕜) (I : ι → m) (J : κ → n) :
    ‖𝒜 0 - (𝒜 0 + ℰ 0).pinvCurApprox I J‖ ≤
      tensorSpectralNorm (1 : Matrix (Fin 1) (Fin 1) 𝕜)
        (𝒜 - tensorCurApprox (1 : Matrix (Fin 1) (Fin 1) 𝕜) (𝒜 + ℰ) I J) := by
  have hslice :
      𝒜 0 - (𝒜 0 + ℰ 0).pinvCurApprox I J =
        modeThreeProd (𝒜 - tensorCurApprox (1 : Matrix (Fin 1) (Fin 1) 𝕜) (𝒜 + ℰ) I J)
          (1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 := by
    rw [modeThreeProd_sub_tensorCurApprox_eq isUnit_one, modeThreeProd_one, modeThreeProd_one]
  rw [hslice]
  exact l2_opNorm_modeThreeProd_le (1 : Matrix (Fin 1) (Fin 1) 𝕜) _ 0

/-- **Erratum counterexample 1 (omitted multirank equality)**: without
$\mathrm{rank}_m(\mathcal{U}) = \mathrm{rank}_m(\mathcal{A})$, even $\mathcal{E} = 0$ fails
the perturbation inequality because $\|\mathcal{A} - \widetilde{\mathcal{A}}\|_{2,*_M} = 1 > 0
while $C \|\mathcal{E}\|_{2,*_M} = 0$. -/
theorem counterexample_perturbation_without_rank_equality :
    ∃ (M : Matrix (Fin 1) (Fin 1) 𝕜) (𝒜 ℰ : Tensor3 (Fin 2) (Fin 2) (Fin 1) 𝕜)
      (I J : Fin 1 → Fin 2),
      IsUnit M ∧ Function.Injective I ∧ Function.Injective J ∧
        tensorSpectralNorm M ℰ = 0 ∧
        (∀ k : Fin 1,
          2 * (1 : ℝ) * ‖(modeThreeProd ℰ M k).submatrix I J‖ <
            (modeThreeProd (subTensor 𝒜 I J) M k).toEuclideanLin.singularValues
              ((modeThreeProd (subTensor 𝒜 I J) M k).rank - 1)) ∧
        ∀ C : ℝ, C * tensorSpectralNorm M ℰ <
          tensorSpectralNorm M (𝒜 - tensorCurApprox M (𝒜 + ℰ) I J) := by
  let M : Matrix (Fin 1) (Fin 1) 𝕜 := 1
  let 𝒜 : Tensor3 (Fin 2) (Fin 2) (Fin 1) 𝕜 := fun _ ↦ 1
  let ℰ : Tensor3 (Fin 2) (Fin 2) (Fin 1) 𝕜 := 0
  let I : Fin 1 → Fin 2 := fun _ ↦ 0
  have hI : Function.Injective I := fun a b _ ↦ Subsingleton.elim a b
  have hU : ∀ k : Fin 1, modeThreeProd (subTensor 𝒜 I I) M k = 1 := fun k ↦ by
    rw [modeThreeProd_one]; ext i j; fin_cases i; fin_cases j; simp [𝒜, I]
  have hgap : ∀ k : Fin 1,
      2 * (1 : ℝ) * ‖(modeThreeProd ℰ M k).submatrix I I‖ <
        (modeThreeProd (subTensor 𝒜 I I) M k).toEuclideanLin.singularValues
          ((modeThreeProd (subTensor 𝒜 I I) M k).rank - 1) := by
    intro k
    rw [hU k, Matrix.rank_one, Fintype.card_fin, Nat.sub_self, singularValues_one_fin_one]
    simp [ℰ]
  have hnorm_ge : (1 : ℝ) ≤ tensorSpectralNorm M (𝒜 - tensorCurApprox M (𝒜 + ℰ) I I) := by
    have hentry : (𝒜 0 - (𝒜 0 + ℰ 0).pinvCurApprox I I) 1 1 = (1 : 𝕜) := by
      simp only [Matrix.sub_apply, Matrix.pinvCurApprox_unique_apply, 𝒜, ℰ, I]
      norm_num
    calc (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
      _ = ‖(𝒜 0 - (𝒜 0 + ℰ 0).pinvCurApprox I I) 1 1‖ := by rw [hentry]
      _ ≤ ‖𝒜 0 - (𝒜 0 + ℰ 0).pinvCurApprox I I‖ := norm_entry_le_l2_opNorm _ 1 1
      _ ≤ tensorSpectralNorm M (𝒜 - tensorCurApprox M (𝒜 + ℰ) I I) :=
          norm_sub_pinvCurApprox_le_tensorSpectralNorm_one 𝒜 ℰ I I
  refine ⟨M, 𝒜, ℰ, I, I, isUnit_one, hI, hI, tensorSpectralNorm_zero M, hgap, fun C ↦ ?_⟩
  rw [tensorSpectralNorm_zero, mul_zero]
  exact zero_lt_one.trans_le hnorm_ge

/-- **Erratum counterexample 2 (omitted core multirank preservation)**: without
$\mathrm{rank}_m(\mathcal{U}_{\mathcal{E}}) = \mathrm{rank}_m(\mathcal{U})$, even when
$\mathrm{rank}_m(\mathcal{U}) = \mathrm{rank}_m(\mathcal{A})$, arbitrarily small perturbations
$\mathcal{E}$ ($\|\mathcal{E}\|_{2,*_M} < \delta$) satisfying the singular-value gap can raise
the rank of $\widehat{\mathcal{U}}_{\mathcal{E}}$ and keep
$\|\mathcal{A} - \widetilde{\mathcal{A}}\|_{2,*_M} \ge 1$. -/
theorem counterexample_perturbation_without_core_rank_preservation :
    ∃ (M : Matrix (Fin 1) (Fin 1) 𝕜) (𝒜 : Tensor3 (Fin 3) (Fin 3) (Fin 1) 𝕜)
      (I J : Fin 2 → Fin 3),
      IsUnit M ∧ Function.Injective I ∧ Function.Injective J ∧
        multiRank M (subTensor 𝒜 I J) = multiRank M 𝒜 ∧
        ∀ (δ C : ℝ), 0 < δ →
          ∃ ℰ : Tensor3 (Fin 3) (Fin 3) (Fin 1) 𝕜,
            tensorSpectralNorm M ℰ < δ ∧
            (∀ k : Fin 1,
              2 * (1 : ℝ) * ‖(modeThreeProd ℰ M k).submatrix I J‖ <
                (modeThreeProd (subTensor 𝒜 I J) M k).toEuclideanLin.singularValues
                  ((modeThreeProd (subTensor 𝒜 I J) M k).rank - 1)) ∧
            C * tensorSpectralNorm M ℰ <
              tensorSpectralNorm M (𝒜 - tensorCurApprox M (𝒜 + ℰ) I J) := by
  let M : Matrix (Fin 1) (Fin 1) 𝕜 := 1
  let 𝒜 : Tensor3 (Fin 3) (Fin 3) (Fin 1) 𝕜 :=
    fun _ ↦ Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
  let I : Fin 2 → Fin 3 := Fin.castSucc
  have hI : Function.Injective I := Fin.castSucc_injective 2
  let U₀ : Matrix (Fin 2) (Fin 2) 𝕜 := (𝒜 0).submatrix I I
  have hU₀_eq : U₀ = Matrix.of ![![(1 : 𝕜), 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, 𝒜, I]
  have hU₀_rank : U₀.rank = 1 := by
    have h1 : 1 ≤ U₀.rank := by
      let J₀ : Fin 1 → Fin 2 := fun _ ↦ 0
      have hsub : U₀.submatrix J₀ J₀ = 1 := by
        ext i j; fin_cases i; fin_cases j; simp [hU₀_eq, J₀]
      calc 1 = (1 : Matrix (Fin 1) (Fin 1) 𝕜).rank :=
            (Matrix.rank_one (R := 𝕜) (n := Fin 1)).symm
        _ = (U₀.submatrix J₀ J₀).rank := by rw [hsub]
        _ ≤ U₀.rank := Matrix.rank_submatrix_le U₀ J₀ J₀
    have h2 : U₀.rank ≤ 1 := by
      have hfac : U₀ = Matrix.vecMulVec ![1, 0] ![1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hU₀_eq, Matrix.vecMulVec]
      rw [hfac]
      exact Matrix.rank_vecMulVec_le _ _
    omega
  have hrank : multiRank M (subTensor 𝒜 I I) = multiRank M 𝒜 := by
    ext k
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    rw [multiRank_apply, multiRank_apply, modeThreeProd_one, modeThreeProd_one, subTensor_slice]
    have hA_le : (𝒜 0).rank ≤ 1 := by
      have hfac : 𝒜 0 = Matrix.vecMulVec ![1, 0, 0] ![1, 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [𝒜, Matrix.vecMulVec]
      rw [hfac]
      exact Matrix.rank_vecMulVec_le _ _
    have hU_le : U₀.rank ≤ (𝒜 0).rank := Matrix.rank_submatrix_le (𝒜 0) I I
    change U₀.rank = (𝒜 0).rank
    omega
  have hU₀_pinv : U₀.pinv = U₀ := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    have hU₀_sq : U₀ * U₀ = U₀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hU₀_eq, Matrix.mul_apply, Fin.sum_univ_two]
    have hU₀_herm : U₀.IsHermitian := by
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [hU₀_eq]
    rw [Matrix.isMoorePenroseInverse_iff, hU₀_sq]
    exact ⟨hU₀_sq, hU₀_sq, hU₀_herm, hU₀_herm⟩
  have hU₀_norm : ‖U₀‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (l2_opNorm_le_sqrt_sum_sq U₀).trans_eq ?_
      rw [hU₀_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp
    · simpa [hU₀_eq] using norm_entry_le_l2_opNorm U₀ 0 0
  have hU₀_sv : U₀.toEuclideanLin.singularValues (U₀.rank - 1) = 1 := by
    have hinv : (U₀.toEuclideanLin.singularValues (U₀.rank - 1))⁻¹ = 1 := by
      have h := l2_opNorm_pinv_eq_inv_singularValues U₀ (by rw [hU₀_rank])
      rw [hU₀_pinv, hU₀_norm] at h
      exact h.symm
    simpa using congrArg Inv.inv hinv
  refine ⟨M, 𝒜, I, I, isUnit_one, hI, hI, hrank, fun δ C hδ ↦ ?_⟩
  let ε : ℝ := min (δ / 4) (min (1 / 8) (1 / (4 * (|C| + 1))))
  have hpos_C : 0 < 4 * (|C| + 1) := by positivity
  have hε_pos : 0 < ε := by positivity
  have hε_δ : ε ≤ δ / 4 := min_le_left _ _
  have hε_8 : ε ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_C : ε ≤ 1 / (4 * (|C| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  let ℰ : Tensor3 (Fin 3) (Fin 3) (Fin 1) 𝕜 :=
    fun _ ↦ Matrix.of ![![0, 0, 0], ![0, (ε : 𝕜) ^ 2, (ε : 𝕜)], ![0, (ε : 𝕜), 0]]
  have hE_norm_0 : ‖ℰ 0‖ ≤ 2 * ε := by
    refine (l2_opNorm_le_sqrt_sum_sq (ℰ 0)).trans ?_
    have hnorm_ε : ‖(ε : 𝕜)‖ = ε := by rw [RCLike.norm_ofReal, abs_of_pos hε_pos]
    have hsum : ∑ i : Fin 3, ∑ j : Fin 3, ‖ℰ 0 i j‖ ^ 2 = ε ^ 4 + 2 * ε ^ 2 := by
      simp [ℰ, Fin.sum_univ_three, hnorm_ε]
      ring
    rw [hsum]
    have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
    have hle : ε ^ 4 + 2 * ε ^ 2 ≤ (2 * ε) ^ 2 := by nlinarith [sq_nonneg ε, hε_sq]
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  have hE_norm : tensorSpectralNorm M ℰ ≤ 2 * ε :=
    (tensorSpectralNorm_le_iff M ℰ (by positivity)).mpr fun k ↦ by
      rw [modeThreeProd_one]; exact hE_norm_0
  have hE_lt_δ : tensorSpectralNorm M ℰ < δ := by linarith
  have hgap : ∀ k : Fin 1,
      2 * (1 : ℝ) * ‖(modeThreeProd ℰ M k).submatrix I I‖ <
        (modeThreeProd (subTensor 𝒜 I I) M k).toEuclideanLin.singularValues
          ((modeThreeProd (subTensor 𝒜 I I) M k).rank - 1) := by
    intro k
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    rw [modeThreeProd_subTensor, subTensor_slice, modeThreeProd_one, modeThreeProd_one]
    change 2 * (1 : ℝ) * ‖(ℰ 0).submatrix I I‖ <
      U₀.toEuclideanLin.singularValues (U₀.rank - 1)
    rw [hU₀_sv]
    have hsub_le : ‖(ℰ 0).submatrix I I‖ ≤ ε ^ 2 := by
      refine (l2_opNorm_le_sqrt_sum_sq ((ℰ 0).submatrix I I)).trans_eq ?_
      have hnorm_ε : ‖(ε : 𝕜)‖ = ε := by rw [RCLike.norm_ofReal, abs_of_pos hε_pos]
      simp only [ℰ, I, Fin.sum_univ_two, Matrix.submatrix_apply, Fin.castSucc_zero,
        Fin.castSucc_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
        norm_pow, hnorm_ε]
      norm_num
      exact Real.sqrt_sq (sq_nonneg ε)
    nlinarith
  have hε_ne : ((ε : 𝕜) ^ 2) ≠ 0 := pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr hε_pos.ne')
  let U_E : Matrix (Fin 2) (Fin 2) 𝕜 := (𝒜 0 + ℰ 0).submatrix I I
  let G : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal ![1, ((ε : 𝕜) ^ 2)⁻¹]
  have hUG : U_E * G = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U_E, G, 𝒜, ℰ, I, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hε_ne]
  have hGU : G * U_E = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U_E, G, 𝒜, ℰ, I, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hε_ne]
  have hU_E_pinv : U_E.pinv = G := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    rw [Matrix.isMoorePenroseInverse_iff, hUG, hGU, Matrix.one_mul, Matrix.one_mul]
    exact ⟨rfl, rfl, Matrix.isHermitian_one, Matrix.isHermitian_one⟩
  have hentry : (𝒜 0 - (𝒜 0 + ℰ 0).pinvCurApprox I I) 2 2 = -1 := by
    rw [Matrix.sub_apply, Matrix.pinvCurApprox_def]
    change 𝒜 0 2 2 -
      ((𝒜 0 + ℰ 0).submatrix id I * U_E.pinv * (𝒜 0 + ℰ 0).submatrix I id) 2 2 = -1
    rw [hU_E_pinv]
    have hε0 : (ε : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hε_pos.ne'
    simp [G, 𝒜, ℰ, I, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hε0]
  have herr_ge : (1 : ℝ) ≤ tensorSpectralNorm M (𝒜 - tensorCurApprox M (𝒜 + ℰ) I I) := by
    calc (1 : ℝ) = ‖(-1 : 𝕜)‖ := by simp
      _ = ‖(𝒜 0 - (𝒜 0 + ℰ 0).pinvCurApprox I I) 2 2‖ := by rw [hentry]
      _ ≤ ‖𝒜 0 - (𝒜 0 + ℰ 0).pinvCurApprox I I‖ := norm_entry_le_l2_opNorm _ 2 2
      _ ≤ tensorSpectralNorm M (𝒜 - tensorCurApprox M (𝒜 + ℰ) I I) :=
          norm_sub_pinvCurApprox_le_tensorSpectralNorm_one 𝒜 ℰ I I
  have hC_lt : C * tensorSpectralNorm M ℰ < 1 := by
    have hle1 : C * tensorSpectralNorm M ℰ ≤ |C| * tensorSpectralNorm M ℰ :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (tensorSpectralNorm_nonneg M ℰ)
    have hle2 : |C| * tensorSpectralNorm M ℰ ≤ |C| * (2 * ε) :=
      mul_le_mul_of_nonneg_left hE_norm (abs_nonneg C)
    have hle3 : |C| * (2 * ε) ≤ |C| * (2 * (1 / (4 * (|C| + 1)))) := by gcongr
    have hlt4 : |C| * (2 * (1 / (4 * (|C| + 1)))) < 1 := by
      have hden : (0 : ℝ) < |C| + 1 := by positivity
      rw [show |C| * (2 * (1 / (4 * (|C| + 1)))) = |C| / (2 * (|C| + 1)) by
        field_simp; ring]
      rw [div_lt_one (by linarith)]
      linarith [abs_nonneg C]
    linarith
  exact ⟨ℰ, hE_lt_δ, hgap, hC_lt.trans_le herr_ge⟩

/-- **Erratum counterexample 3 (omitted smallness bound on `‖ℰ‖_{2,*_M}`)**: without an
explicit upper bound such as $\|\mathcal{E}\|_{2,*_M} \le 1$, the quadratic matrix CUR
perturbation term $\Theta(\|\mathcal{E}\|_{2,*_M}^2)$ grows quadratically even when both
$\mathrm{rank}_m(\mathcal{U}) = \mathrm{rank}_m(\mathcal{A})$ and
$\mathrm{rank}_m(\mathcal{U}_{\mathcal{E}}) = \mathrm{rank}_m(\mathcal{U})$ hold. -/
theorem counterexample_perturbation_without_smallness :
    ∃ (M : Matrix (Fin 1) (Fin 1) 𝕜) (𝒜 : Tensor3 (Fin 2) (Fin 2) (Fin 1) 𝕜)
      (I J : Fin 1 → Fin 2),
      IsUnit M ∧ Function.Injective I ∧ Function.Injective J ∧
        multiRank M (subTensor 𝒜 I J) = multiRank M 𝒜 ∧
        ∀ C : ℝ, ∃ ℰ : Tensor3 (Fin 2) (Fin 2) (Fin 1) 𝕜,
          multiRank M (subTensor (𝒜 + ℰ) I J) = multiRank M (subTensor 𝒜 I J) ∧
          (∀ k : Fin 1,
            2 * (1 : ℝ) * ‖(modeThreeProd ℰ M k).submatrix I J‖ <
              (modeThreeProd (subTensor 𝒜 I J) M k).toEuclideanLin.singularValues
                ((modeThreeProd (subTensor 𝒜 I J) M k).rank - 1)) ∧
          C * tensorSpectralNorm M ℰ <
            tensorSpectralNorm M (𝒜 - tensorCurApprox M (𝒜 + ℰ) I J) := by
  let M : Matrix (Fin 1) (Fin 1) 𝕜 := 1
  let 𝒜 : Tensor3 (Fin 2) (Fin 2) (Fin 1) 𝕜 := fun _ ↦ Matrix.of ![![1, 0], ![0, 0]]
  let I : Fin 1 → Fin 2 := fun _ ↦ 0
  have hI : Function.Injective I := fun a b _ ↦ Subsingleton.elim a b
  have hU_eq : ∀ k : Fin 1, modeThreeProd (subTensor 𝒜 I I) M k = 1 := fun k ↦ by
    rw [modeThreeProd_one]; ext i j; fin_cases i; fin_cases j; simp [𝒜, I]
  have hrank : multiRank M (subTensor 𝒜 I I) = multiRank M 𝒜 := by
    ext k
    have hU1 : (modeThreeProd (subTensor 𝒜 I I) M k).rank = 1 := by
      rw [hU_eq k, Matrix.rank_one, Fintype.card_fin]
    have hA_le : (modeThreeProd 𝒜 M k).rank ≤ 1 := by
      rw [modeThreeProd_one]
      have hfac : 𝒜 k = Matrix.vecMulVec ![1, 0] ![1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [𝒜, Matrix.vecMulVec]
      rw [hfac]
      exact Matrix.rank_vecMulVec_le _ _
    have hU_le : (modeThreeProd (subTensor 𝒜 I I) M k).rank ≤ (modeThreeProd 𝒜 M k).rank := by
      rw [modeThreeProd_subTensor, subTensor_slice]
      exact Matrix.rank_submatrix_le _ I I
    simp only [multiRank_apply]
    omega
  refine ⟨M, 𝒜, I, I, isUnit_one, hI, hI, hrank, fun C ↦ ?_⟩
  let t : ℝ := |C| + 2
  have ht : 0 < t := by positivity
  let ℰ : Tensor3 (Fin 2) (Fin 2) (Fin 1) 𝕜 := fun _ ↦ Matrix.of ![![0, (t : 𝕜)], ![(t : 𝕜), 0]]
  have hsub_eq : subTensor (𝒜 + ℰ) I I = subTensor 𝒜 I I := by
    ext k i j; fin_cases i; fin_cases j; simp [𝒜, ℰ, I]
  have hrankE : multiRank M (subTensor (𝒜 + ℰ) I I) = multiRank M (subTensor 𝒜 I I) := by
    rw [hsub_eq]
  have hgap : ∀ k : Fin 1,
      2 * (1 : ℝ) * ‖(modeThreeProd ℰ M k).submatrix I I‖ <
        (modeThreeProd (subTensor 𝒜 I I) M k).toEuclideanLin.singularValues
          ((modeThreeProd (subTensor 𝒜 I I) M k).rank - 1) := by
    intro k
    have hE_sub : (modeThreeProd ℰ M k).submatrix I I = 0 := by
      rw [modeThreeProd_one]; ext i j; fin_cases i; fin_cases j; simp [ℰ, I]
    have hU_rank : (modeThreeProd (subTensor 𝒜 I I) M k).rank = 1 := by
      rw [hU_eq k, Matrix.rank_one, Fintype.card_fin]
    rw [hE_sub, norm_zero, mul_zero, hU_rank, Nat.sub_self, hU_eq k, singularValues_one_fin_one]
    exact zero_lt_one
  have hE_norm_0 : ‖ℰ 0‖ ≤ t := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ ht.le fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht.le (norm_nonneg x))).mp ?_
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow]
    change ‖(ℰ 0 *ᵥ x.ofLp) 0‖ ^ 2 + ‖(ℰ 0 *ᵥ x.ofLp) 1‖ ^ 2 ≤ t ^ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
    have h0 : (ℰ 0 *ᵥ x.ofLp) 0 = (t : 𝕜) * x 1 := by
      simp [ℰ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : (ℰ 0 *ᵥ x.ofLp) 1 = (t : 𝕜) * x 0 := by
      simp [ℰ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0, h1, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos ht]
    ring_nf
    rfl
  have hE_norm : tensorSpectralNorm M ℰ ≤ t :=
    (tensorSpectralNorm_le_iff M ℰ ht.le).mpr fun k ↦ by
      rw [modeThreeProd_one]; exact hE_norm_0
  have hentry : (𝒜 0 - (𝒜 0 + ℰ 0).pinvCurApprox I I) 1 1 = -(t : 𝕜) ^ 2 := by
    simp only [Matrix.sub_apply, Matrix.pinvCurApprox_unique_apply, 𝒜, ℰ, I, Matrix.add_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, zero_add, div_one,
      zero_sub, sq]
  have herr_ge : t ^ 2 ≤ tensorSpectralNorm M (𝒜 - tensorCurApprox M (𝒜 + ℰ) I I) := by
    have hnorm_t2 : ‖-(t : 𝕜) ^ 2‖ = t ^ 2 := by
      rw [norm_neg, norm_pow, RCLike.norm_ofReal, abs_of_pos ht]
    calc t ^ 2 = ‖-(t : 𝕜) ^ 2‖ := hnorm_t2.symm
      _ = ‖(𝒜 0 - (𝒜 0 + ℰ 0).pinvCurApprox I I) 1 1‖ := by rw [hentry]
      _ ≤ ‖𝒜 0 - (𝒜 0 + ℰ 0).pinvCurApprox I I‖ := norm_entry_le_l2_opNorm _ 1 1
      _ ≤ tensorSpectralNorm M (𝒜 - tensorCurApprox M (𝒜 + ℰ) I I) :=
          norm_sub_pinvCurApprox_le_tensorSpectralNorm_one 𝒜 ℰ I I
  have hC_lt : C * tensorSpectralNorm M ℰ < t ^ 2 := by
    have hle : C * tensorSpectralNorm M ℰ ≤ |C| * t := by
      calc C * tensorSpectralNorm M ℰ
          ≤ |C| * tensorSpectralNorm M ℰ :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (tensorSpectralNorm_nonneg M ℰ)
        _ ≤ |C| * t := mul_le_mul_of_nonneg_left hE_norm (abs_nonneg C)
    have hlt : |C| * t < t ^ 2 := by
      have : |C| < t := by dsimp [t]; linarith
      nlinarith
    exact hle.trans_lt hlt
  exact ⟨ℰ, hrankE, hgap, hC_lt.trans_le herr_ge⟩

end ErrataCounterexamples

end Papers.arxiv_2602_09539
