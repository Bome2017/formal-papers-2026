module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Classification of Double Saddle-Point Systems", arXiv:2605.14157 (v2),
   https://arxiv.org/abs/2605.14157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Papers.arxiv_2605_14157.Defs
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Dimension Restrictions, Block-LDL Factorizations, and Invertibility Conditions

Structural theory for the double saddle-point family $\mathcal{S}^3$ of Susanne Bradley and Chen
Greif (`arXiv:2605.14157v2`, Sections 4.0–4.2) on `(n₁ ⊕ n₂) ⊕ n₃` using canonical
`Matrix.HasFullRowRank`, `Matrix.PosDef.invSqrt`, and `Matrix.fromBlocks3`:

1. **Dimension restrictions (`\label{lem:dimr}`)**: `hasFullRowRank_left_of_fromRows`,
   `hasFullRowRank_right_of_fromRows`, `hasFullRowRank_of_disjoint_range`,
   `hasFullRowRank_fromRows_of_isUnit_arrowMatrix_zero`,
   `hasFullRowRank_fromRows_of_isUnit_unregArrowMatrix`,
   `card_add_le_of_isUnit_arrowMatrix_zero`, `card_add_le_of_isS3Arrow_zero`,
   `hasFullRowRank_of_isUnit_tridiagMatrix_zero`, `card_le_of_isUnit_tridiagMatrix_zero`,
   `card_chain_of_isS3Tridiag_zero`.
2. **$3 \times 3$ block-LDL factorizations and Schur complements (`\label{eq:arrow_ldl}`,
   `\label{prop:spd}`, `\label{eq:tri_ldl}`)**: `det_arrowL`, `isUnit_arrowL`,
   `arrowMatrix_eq_arrowL_mul_arrowD_mul_transpose`, `det_arrowMatrix`, `isUnit_arrowMatrix_iff`,
   `posSemidef_arrowSchur₁`, `posDef_arrowSchur₁`, `arrowQ`, `arrowQ_def`, `arrowW`, `arrowW_def`,
   `arrowP`, `arrowP_def`, `isSymm_arrowP`, `arrowP_mul_self`, `arrowQ_nonneg`, `arrowQ_le_arrowP`,
   `arrowP_le_one`, `posSemidef_arrowW`, `arrowSchur₂_eq_add_mul_arrowW`, `le_arrowSchur₂`,
   `posSemidef_arrowW_of_posDef_arrowSchur₁`, `le_arrowSchur₂_of_posDef_arrowSchur₁`,
   `posSemidef_arrowSchur₂_of_posDef_arrowSchur₁`, `posSemidef_arrowSchur₂`,
   `posDef_arrowSchur₂_iff_isUnit_arrowMatrix_of_posDef_arrowSchur₁`,
   `posDef_arrowSchur₂_iff_isUnit_arrowMatrix`, `arrowSchur_posDef_and_iff`, `det_tridiagL`,
   `isUnit_tridiagL`, `tridiagSchur₁_eq_arrowSchur₁`, `posSemidef_tridiagSchur₁`,
   `posDef_tridiagSchur₁`, `posSemidef_tridiagSchur₂`,
   `tridiagMatrix_eq_tridiagL_mul_tridiagD_mul_transpose`, `det_tridiagMatrix`,
   `isUnit_tridiagMatrix_iff`,
   `posDef_tridiagSchur₂_iff_isUnit_tridiagMatrix_of_posDef_tridiagSchur₁`,
   `posDef_tridiagSchur₂_iff_isUnit_tridiagMatrix`.
3. **Classical $2 \times 2$ partitionings (`\label{sec:classical}`)**:
   `arrowMatrix_eq_classicalPartition₁`, `arrowMatrix_eq_classicalPartition₂`,
   `kMatrix_eq_classicalPartition₁`, `kMatrix_eq_classicalPartition₂`,
   `kMatrix_classicalSchur₁_eq_smul`, `kMatrix_classicalSchur₁_dual_eq_smul`.
4. **Invertibility conditions (`\label{sec:inv}`, Theorems 1–4)**:
   `ker_eq_bot_of_isUnit_arrowMatrix`, `hasFullRowRank_of_isUnit_arrowMatrix_zero₂`,
   `hasFullRowRank_of_isUnit_arrowMatrix_zero₃`,
   `isUnit_arrowMatrix_of_posDef₃_or_disjoint_range`, `isS3Arrow_of_posDef₃_or_disjoint_range`,
   `ker_eq_bot_of_isUnit_tridiagMatrix`, `isUnit_tridiagMatrix_of_hasFullRowRank`,
   `isS3Tridiag_of_hasFullRowRank`.

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`): Lemma 1
  (`\label{lem:dimr}`, lines 831–843); Sections 4.1.1–4.1.3 (`\label{eq:arrow_ldl}`,
  `\label{prop:spd}`, `\label{eq:tri_ldl}`, `\label{sec:classical}`, lines 845–1085); Section 4.2
  (`\label{sec:inv}`, Theorems 1–4, `\label{thm:invertibility-suff-arrow}`, lines 1088–1156).
- See `Papers/arxiv-2605.14157/README.md` (`## Formalization Notes`) regarding the first
  classical partitioning of $\mathcal{A}$ (`bg_arxiv_R.tex:996`, $A_1$ vs $I$ in the $(1,1)$
  block, repaired in `arrowMatrix_eq_classicalPartition₁`).
-/

public section
namespace Papers.arxiv_2605_14157
open Matrix
open scoped MatrixOrder
variable {n₁ n₂ n₃ : Type*}

/-! ### Row-Rank Algebra and Dimension Restrictions for Invertibility -/

theorem hasFullRowRank_left_of_fromRows [Fintype n₁] {B₁ : Matrix n₂ n₁ ℝ}
    {B₂ : Matrix n₃ n₁ ℝ} (h : (Matrix.fromRows B₁ B₂).HasFullRowRank) : B₁.HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_surjective_mulVec] at h ⊢
  intro y₂
  obtain ⟨x, hx⟩ := h (Sum.elim y₂ 0)
  refine ⟨x, ?_⟩
  ext i
  simpa [Matrix.fromRows_mulVec] using congr_fun hx (Sum.inl i)

theorem hasFullRowRank_right_of_fromRows [Fintype n₁] {B₁ : Matrix n₂ n₁ ℝ}
    {B₂ : Matrix n₃ n₁ ℝ} (h : (Matrix.fromRows B₁ B₂).HasFullRowRank) : B₂.HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_surjective_mulVec] at h ⊢
  intro y₃
  obtain ⟨x, hx⟩ := h (Sum.elim 0 y₃)
  refine ⟨x, ?_⟩
  ext i
  simpa [Matrix.fromRows_mulVec] using congr_fun hx (Sum.inr i)

/-- Disjoint ranges of $B_1^T, B_2^T$ with full row rank imply full row rank of
`Matrix.fromRows B₁ B₂`. -/
theorem hasFullRowRank_of_disjoint_range [Fintype n₁] [Fintype n₂] [Fintype n₃]
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥) :
    (Matrix.fromRows B₁ B₂).HasFullRowRank := by
  rw [hasFullRowRank_iff_transpose_mulVec_zero]; intro y hy
  rw [transpose_fromRows, fromCols_mulVec] at hy
  have hmem : B₁ᵀ.mulVecLin (y ∘ Sum.inl) ∈
      LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin :=
    ⟨LinearMap.mem_range_self _ _, -(y ∘ Sum.inr), by
      change B₂ᵀ *ᵥ -(y ∘ Sum.inr) = B₁ᵀ *ᵥ (y ∘ Sum.inl)
      rwa [mulVec_neg, neg_eq_iff_add_eq_zero, add_comm]⟩
  rw [hdisj, Submodule.mem_bot] at hmem
  have hy₁ : y ∘ Sum.inl = 0 := hB₁.transpose_mulVec_eq_zero_iff.mp hmem
  rw [hy₁, mulVec_zero, zero_add] at hy
  ext (i | j)
  exacts [congr_fun hy₁ i, congr_fun (hB₂.transpose_mulVec_eq_zero_iff.mp hy) j]

section ThreeBlockDim
variable [Fintype n₁] [Fintype n₂] [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]

section ArrowDim
variable {A₁ : Matrix n₁ n₁ ℝ} {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}

/-- Nonsingularity of `arrowMatrix A₁ 0 0 B₁ B₂` forces `fromRows B₁ B₂` to have full row rank. -/
theorem hasFullRowRank_fromRows_of_isUnit_arrowMatrix_zero
    (h : IsUnit (arrowMatrix A₁ (0 : Matrix n₂ n₂ ℝ) (0 : Matrix n₃ n₃ ℝ) B₁ B₂)) :
    (Matrix.fromRows B₁ B₂).HasFullRowRank := by
  rw [hasFullRowRank_iff_transpose_mulVec_zero]; intro y hy
  rw [transpose_fromRows, fromCols_mulVec] at hy
  have h0 : arrowMatrix A₁ 0 0 B₁ B₂ *ᵥ Matrix.vec3 0 (y ∘ Sum.inl) (y ∘ Sum.inr) = 0 := by
    rw [arrowMatrix_def, Matrix.fromBlocks3_mulVec_vec3]; simp [hy]
  have hv := Matrix.vec3_eq_zero_iff.mp
    (mulVec_injective_of_isUnit h (h0.trans (mulVec_zero _).symm))
  ext (i | j); exacts [congr_fun hv.2.1 i, congr_fun hv.2.2 j]

theorem hasFullRowRank_fromRows_of_isUnit_unregArrowMatrix
    (h : IsUnit (unregArrowMatrix A₁ B₁ B₂)) : (Matrix.fromRows B₁ B₂).HasFullRowRank :=
  hasFullRowRank_fromRows_of_isUnit_arrowMatrix_zero (unregArrowMatrix_def A₁ B₁ B₂ ▸ h)

/-- Necessary dimension bound $n_2 + n_3 \le n_1$ when `arrowMatrix A₁ 0 0 B₁ B₂` is invertible. -/
theorem card_add_le_of_isUnit_arrowMatrix_zero
    (h : IsUnit (arrowMatrix A₁ (0 : Matrix n₂ n₂ ℝ) (0 : Matrix n₃ n₃ ℝ) B₁ B₂)) :
    Fintype.card n₂ + Fintype.card n₃ ≤ Fintype.card n₁ := by
  simpa only [Fintype.card_sum] using
    card_le_of_hasFullRowRank (hasFullRowRank_fromRows_of_isUnit_arrowMatrix_zero h)

theorem card_add_le_of_isS3Arrow_zero (h : IsS3Arrow A₁ 0 0 B₁ B₂) :
    Fintype.card n₂ + Fintype.card n₃ ≤ Fintype.card n₁ :=
  card_add_le_of_isUnit_arrowMatrix_zero h.isUnit_matrix
end ArrowDim

section TridiagDim
variable {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₂ ℝ}

/-- Nonsingularity of $\mathcal{T}$ with $A_3 = 0$ forces $B_2$ to have full row rank. -/
theorem hasFullRowRank_of_isUnit_tridiagMatrix_zero
    (h : IsUnit (tridiagMatrix A₁ A₂ (0 : Matrix n₃ n₃ ℝ) B₁ B₂)) : B₂.HasFullRowRank := by
  rw [hasFullRowRank_iff_transpose_mulVec_zero]; intro y₃ hy₃
  have h0 : tridiagMatrix A₁ A₂ 0 B₁ B₂ *ᵥ Matrix.vec3 0 0 y₃ = 0 := by
    rw [tridiagMatrix_def, Matrix.fromBlocks3_mulVec_vec3]; simp [hy₃]
  exact (Matrix.vec3_eq_zero_iff.mp
    (mulVec_injective_of_isUnit h (h0.trans (mulVec_zero _).symm))).2.2

theorem card_le_of_isUnit_tridiagMatrix_zero
    (h : IsUnit (tridiagMatrix A₁ A₂ (0 : Matrix n₃ n₃ ℝ) B₁ B₂)) :
    Fintype.card n₃ ≤ Fintype.card n₂ :=
  card_le_of_hasFullRowRank (hasFullRowRank_of_isUnit_tridiagMatrix_zero h)

/-- Necessary dimension chain $n_3 \le n_2 \le n_1$ for $\mathcal{T} \in \mathcal{S}^3$ at $0$. -/
theorem card_chain_of_isS3Tridiag_zero (h : IsS3Tridiag A₁ A₂ 0 B₁ B₂) :
    Fintype.card n₃ ≤ Fintype.card n₂ ∧ Fintype.card n₂ ≤ Fintype.card n₁ :=
  ⟨card_le_of_isUnit_tridiagMatrix_zero h.isUnit_matrix, h.card_le₂⟩
end TridiagDim
end ThreeBlockDim

/-! ### Block-Arrow LDL Decomposition and Definiteness of Schur Complements -/

private lemma isSymm_inv_cfcSqrt {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    ((CFC.sqrt A)⁻¹).IsSymm :=
  isSymm_inv (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).1

private lemma conjTranspose_mul_inv_cfcSqrt {m n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) (A : Matrix n n ℝ) : (B * (CFC.sqrt A)⁻¹)ᴴ = (CFC.sqrt A)⁻¹ * Bᵀ := by
  change (B * (CFC.sqrt A)⁻¹)ᵀ = _; rw [transpose_mul, (isSymm_inv_cfcSqrt A).eq]

private lemma isSymm_arrowSchur₁ [Fintype n₁] [DecidableEq n₁] {A₁ : Matrix n₁ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} (B₁ : Matrix n₂ n₁ ℝ) (hA₁s : A₁.IsSymm) (hA₂s : A₂.IsSymm) :
    (arrowSchur₁ A₁ A₂ B₁).IsSymm := by
  rw [arrowSchur₁_def]; refine hA₂s.add ?_; change (B₁ * A₁⁻¹ * B₁ᵀ)ᵀ = _
  rw [transpose_mul, transpose_mul, transpose_transpose, (isSymm_inv hA₁s).eq, Matrix.mul_assoc]

section ArrowLDL
variable [Fintype n₁] [Fintype n₂] [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]

@[simp] theorem det_arrowL (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) : (arrowL A₁ A₂ B₁ B₂).det = 1 := by
  rw [arrowL_def, Matrix.det_fromBlocks3_lowerTriangular]; simp

theorem isUnit_arrowL (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) : IsUnit (arrowL A₁ A₂ B₁ B₂) := by
  rw [arrowL_def, Matrix.isUnit_fromBlocks3_lowerTriangular_iff]
  exact ⟨isUnit_one, isUnit_one, isUnit_one⟩

section ArrowLDLFactor
variable {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
  {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}

/-- Exact $3 \times 3$ block-LDL decomposition $\mathcal{A} = \mathcal{L}_a \mathcal{D}_a
\mathcal{L}_a^T$. -/
theorem arrowMatrix_eq_arrowL_mul_arrowD_mul_transpose (hA₁s : A₁.IsSymm) (hA₂s : A₂.IsSymm)
    (hA₁ : IsUnit A₁) (hS₁ : IsUnit (arrowSchur₁ A₁ A₂ B₁)) :
    arrowMatrix A₁ A₂ A₃ B₁ B₂ =
      arrowL A₁ A₂ B₁ B₂ * arrowD A₁ A₂ A₃ B₁ B₂ * (arrowL A₁ A₂ B₁ B₂)ᵀ := by
  let _ : Invertible A₁ := hA₁.invertible
  let _ : Invertible (arrowSchur₁ A₁ A₂ B₁) := hS₁.invertible
  rw [arrowMatrix_def, arrowL_def, arrowD_def, blockDiag₃_def]
  simp only [Matrix.fromBlocks3_transpose, Matrix.fromBlocks3_mul, Matrix.fromBlocks3_ext_iff,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, neg_zero, add_zero, zero_add,
    transpose_one, transpose_zero, transpose_mul, transpose_transpose, (isSymm_inv hA₁s).eq,
    (isSymm_inv (isSymm_arrowSchur₁ B₁ hA₁s hA₂s)).eq, Matrix.mul_neg, Matrix.neg_mul]
  refine ⟨trivial, by rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul],
    by rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul],
    by rw [Matrix.mul_assoc, inv_mul_of_invertible, Matrix.mul_one], ?_, ?_,
    by rw [Matrix.mul_assoc, inv_mul_of_invertible, Matrix.mul_one], ?_, ?_⟩
  · rw [Matrix.mul_assoc B₁ A₁⁻¹ A₁, inv_mul_of_invertible, Matrix.mul_one, ← Matrix.mul_assoc,
      arrowSchur₁_def]; abel_nf
  · rw [Matrix.mul_assoc B₁ A₁⁻¹ A₁, inv_mul_of_invertible, Matrix.mul_one,
      ← Matrix.mul_assoc (arrowSchur₁ A₁ A₂ B₁), mul_inv_of_invertible, Matrix.one_mul,
      ← Matrix.mul_assoc]; abel_nf
  · rw [Matrix.mul_assoc B₂ A₁⁻¹ A₁, inv_mul_of_invertible, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (arrowSchur₁ A₁ A₂ B₁)⁻¹, inv_mul_of_invertible, Matrix.mul_one]; abel_nf
  · rw [Matrix.mul_assoc B₂ A₁⁻¹ A₁, inv_mul_of_invertible, Matrix.mul_one,
      Matrix.mul_assoc (B₂ * A₁⁻¹ * B₁ᵀ) (arrowSchur₁ A₁ A₂ B₁)⁻¹ (arrowSchur₁ A₁ A₂ B₁),
      inv_mul_of_invertible, Matrix.mul_one, arrowSchur₂_def]
    simp only [Matrix.mul_assoc]; abel_nf

/-- Determinant formula $\det(\mathcal{A}) = \det(A_1)\det(-S_{a,1})\det(-S_{a,2})$. -/
theorem det_arrowMatrix (hA₁s : A₁.IsSymm) (hA₂s : A₂.IsSymm) (hA₁ : IsUnit A₁)
    (hS₁ : IsUnit (arrowSchur₁ A₁ A₂ B₁)) :
    (arrowMatrix A₁ A₂ A₃ B₁ B₂).det =
      A₁.det * (-arrowSchur₁ A₁ A₂ B₁).det * (-arrowSchur₂ A₁ A₂ A₃ B₁ B₂).det := by
  rw [arrowMatrix_eq_arrowL_mul_arrowD_mul_transpose hA₁s hA₂s hA₁ hS₁, det_mul, det_mul,
    det_transpose, det_arrowL, arrowD_def, det_blockDiag₃, one_mul, mul_one]

/-- Nonsingularity equivalence $\mathcal{A}$ invertible $\iff S_{a,2}$ invertible. -/
theorem isUnit_arrowMatrix_iff (hA₁s : A₁.IsSymm) (hA₂s : A₂.IsSymm) (hA₁ : IsUnit A₁)
    (hS₁ : IsUnit (arrowSchur₁ A₁ A₂ B₁)) :
    IsUnit (arrowMatrix A₁ A₂ A₃ B₁ B₂) ↔ IsUnit (arrowSchur₂ A₁ A₂ A₃ B₁ B₂) := by
  have hLt : IsUnit (arrowL A₁ A₂ B₁ B₂)ᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose, det_arrowL]; exact isUnit_one
  rw [arrowMatrix_eq_arrowL_mul_arrowD_mul_transpose hA₁s hA₂s hA₁ hS₁, IsUnit.mul_iff,
    IsUnit.mul_iff, and_iff_left hLt, and_iff_right (isUnit_arrowL A₁ A₂ B₁ B₂), arrowD_def,
    isUnit_blockDiag₃_iff, IsUnit.neg_iff, IsUnit.neg_iff, and_iff_right hA₁, and_iff_right hS₁]
end ArrowLDLFactor
end ArrowLDL

theorem posSemidef_arrowSchur₁ [Fintype n₁] [Finite n₂] [DecidableEq n₁] {A₁ : Matrix n₁ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} (B₁ : Matrix n₂ n₁ ℝ) (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) :
    (arrowSchur₁ A₁ A₂ B₁).PosSemidef := by
  cases nonempty_fintype n₂; rw [arrowSchur₁_def]
  exact hA₂.add (hA₁.posSemidef.inv.mul_mul_conjTranspose_same B₁)

/-- Positive definiteness of $S_{a,1}$ when $A_1 \succ 0$, $A_2 \succeq 0$, and $B_1$ full rank. -/
theorem posDef_arrowSchur₁ [Fintype n₁] [Finite n₂] [DecidableEq n₁] {A₁ : Matrix n₁ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} {B₁ : Matrix n₂ n₁ ℝ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) : (arrowSchur₁ A₁ A₂ B₁).PosDef := by
  rw [arrowSchur₁_def]; exact PosDef.posSemidef_add hA₂ (hB₁.posDef_mul_inv_mul_transpose hA₁)

section ArrowProjectors
variable [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]

/-- Symmetric contraction operator $Q = A_1^{-1/2} B_1^T S_{a,1}^{-1} B_1 A_1^{-1/2}$. -/
noncomputable def arrowQ (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (B₁ : Matrix n₂ n₁ ℝ) :
    Matrix n₁ n₁ ℝ := (CFC.sqrt A₁)⁻¹ * B₁ᵀ * (arrowSchur₁ A₁ A₂ B₁)⁻¹ * B₁ * (CFC.sqrt A₁)⁻¹

theorem arrowQ_def (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (B₁ : Matrix n₂ n₁ ℝ) :
    arrowQ A₁ A₂ B₁ =
      (CFC.sqrt A₁)⁻¹ * B₁ᵀ * (arrowSchur₁ A₁ A₂ B₁)⁻¹ * B₁ * (CFC.sqrt A₁)⁻¹ := by rfl

/-- Complementary symmetric operator $W = I - Q$ factoring $S_{a,2}$. -/
noncomputable def arrowW (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (B₁ : Matrix n₂ n₁ ℝ) :
    Matrix n₁ n₁ ℝ := 1 - arrowQ A₁ A₂ B₁

theorem arrowW_def (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (B₁ : Matrix n₂ n₁ ℝ) :
    arrowW A₁ A₂ B₁ = 1 - arrowQ A₁ A₂ B₁ := by rfl

/-- Orthogonal projector $P = A_1^{-1/2} B_1^T (B_1 A_1^{-1} B_1^T)^{-1} B_1 A_1^{-1/2}$. -/
noncomputable def arrowP (A₁ : Matrix n₁ n₁ ℝ) (B₁ : Matrix n₂ n₁ ℝ) : Matrix n₁ n₁ ℝ :=
  (CFC.sqrt A₁)⁻¹ * B₁ᵀ * (B₁ * A₁⁻¹ * B₁ᵀ)⁻¹ * B₁ * (CFC.sqrt A₁)⁻¹

theorem arrowP_def (A₁ : Matrix n₁ n₁ ℝ) (B₁ : Matrix n₂ n₁ ℝ) :
    arrowP A₁ B₁ = (CFC.sqrt A₁)⁻¹ * B₁ᵀ * (B₁ * A₁⁻¹ * B₁ᵀ)⁻¹ * B₁ * (CFC.sqrt A₁)⁻¹ := by rfl

theorem isSymm_arrowP {A₁ : Matrix n₁ n₁ ℝ} (hA₁ : A₁.PosDef) (B₁ : Matrix n₂ n₁ ℝ) :
    (arrowP A₁ B₁).IsSymm := by
  have hGs : (B₁ * A₁⁻¹ * B₁ᵀ).IsSymm :=
    (hA₁.inv.posSemidef.mul_mul_conjTranspose_same B₁).1.isSymm
  change (arrowP A₁ B₁)ᵀ = arrowP A₁ B₁
  rw [arrowP_def, ← hA₁.invSqrt_def, transpose_mul, transpose_mul, transpose_mul, transpose_mul,
    transpose_transpose, (isSymm_inv hGs).eq, hA₁.isSymm_invSqrt.eq]
  simp only [Matrix.mul_assoc]

/-- Idempotence $P^2 = P$ when $A_1 \succ 0$ and $B_1$ has full row rank. -/
theorem arrowP_mul_self {A₁ : Matrix n₁ n₁ ℝ} {B₁ : Matrix n₂ n₁ ℝ}
    (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) : arrowP A₁ B₁ * arrowP A₁ B₁ = arrowP A₁ B₁ := by
  let _ : Invertible (B₁ * A₁⁻¹ * B₁ᵀ) :=
    (hB₁.posDef_mul_inv_mul_transpose hA₁).isUnit.invertible
  rw [arrowP_def, ← hA₁.invSqrt_def]
  calc hA₁.invSqrt * B₁ᵀ * (B₁ * A₁⁻¹ * B₁ᵀ)⁻¹ * B₁ * hA₁.invSqrt *
        (hA₁.invSqrt * B₁ᵀ * (B₁ * A₁⁻¹ * B₁ᵀ)⁻¹ * B₁ * hA₁.invSqrt)
      = hA₁.invSqrt * B₁ᵀ * ((B₁ * A₁⁻¹ * B₁ᵀ)⁻¹ *
          (B₁ * (hA₁.invSqrt * hA₁.invSqrt) * B₁ᵀ)) *
          (B₁ * A₁⁻¹ * B₁ᵀ)⁻¹ * B₁ * hA₁.invSqrt := by
        simp only [Matrix.mul_assoc]
    _ = hA₁.invSqrt * B₁ᵀ * (B₁ * A₁⁻¹ * B₁ᵀ)⁻¹ * B₁ * hA₁.invSqrt := by
        rw [hA₁.invSqrt_mul_invSqrt, inv_mul_of_invertible, Matrix.mul_one]

theorem arrowP_le_one {A₁ : Matrix n₁ n₁ ℝ} {B₁ : Matrix n₂ n₁ ℝ}
    (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) : arrowP A₁ B₁ ≤ 1 := by
  rw [Matrix.le_iff]
  have hsymm : (1 - arrowP A₁ B₁)ᴴ = 1 - arrowP A₁ B₁ := by
    change (1 - arrowP A₁ B₁)ᵀ = _; rw [transpose_sub, transpose_one, (isSymm_arrowP hA₁ B₁).eq]
  have hidem : (1 - arrowP A₁ B₁)ᴴ * (1 - arrowP A₁ B₁) = 1 - arrowP A₁ B₁ := by
    rw [hsymm, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      arrowP_mul_self hA₁ hB₁, sub_self, sub_zero]
  exact hidem ▸ posSemidef_conjTranspose_mul_self (1 - arrowP A₁ B₁)

theorem arrowQ_nonneg {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} (B₁ : Matrix n₂ n₁ ℝ)
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hS₁ : IsUnit (arrowSchur₁ A₁ A₂ B₁)) :
    0 ≤ arrowQ A₁ A₂ B₁ := by
  rw [Matrix.le_iff, sub_zero]
  have hS₁_pd : (arrowSchur₁ A₁ A₂ B₁).PosDef :=
    (posSemidef_arrowSchur₁ B₁ hA₁ hA₂).posDef_iff_isUnit.mpr hS₁
  have hQ : arrowQ A₁ A₂ B₁ =
      (B₁ * (CFC.sqrt A₁)⁻¹)ᴴ * (arrowSchur₁ A₁ A₂ B₁)⁻¹ * (B₁ * (CFC.sqrt A₁)⁻¹) := by
    rw [arrowQ_def, conjTranspose_mul_inv_cfcSqrt]; simp only [Matrix.mul_assoc]
  exact hQ ▸ hS₁_pd.inv.posSemidef.conjTranspose_mul_mul_same _

section ArrowQW
variable {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {B₁ : Matrix n₂ n₁ ℝ}

/-- Loewner majorization $Q \preceq P$ when $A_1 \succ 0$, $A_2 \succeq 0$, and $B_1$ full rank. -/
theorem arrowQ_le_arrowP (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hB₁ : B₁.HasFullRowRank) :
    arrowQ A₁ A₂ B₁ ≤ arrowP A₁ B₁ := by
  have hG : (B₁ * A₁⁻¹ * B₁ᵀ).PosDef := hB₁.posDef_mul_inv_mul_transpose hA₁
  have hGle : B₁ * A₁⁻¹ * B₁ᵀ ≤ arrowSchur₁ A₁ A₂ B₁ := by
    rw [Matrix.le_iff, arrowSchur₁_def, add_sub_cancel_right]; exact hA₂
  have hsub : arrowP A₁ B₁ - arrowQ A₁ A₂ B₁ =
      (B₁ * hA₁.invSqrt)ᴴ * ((B₁ * A₁⁻¹ * B₁ᵀ)⁻¹ - (arrowSchur₁ A₁ A₂ B₁)⁻¹) *
        (B₁ * hA₁.invSqrt) := by
    have hconj : (B₁ * hA₁.invSqrt)ᴴ = hA₁.invSqrt * B₁ᵀ := by
      change (B₁ * hA₁.invSqrt)ᵀ = _; rw [transpose_mul, hA₁.isSymm_invSqrt.eq]
    rw [arrowP_def, arrowQ_def, ← hA₁.invSqrt_def, hconj, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  rw [Matrix.le_iff]
  exact hsub ▸ (Matrix.le_iff.mp (hG.inv_le_inv hGle)).conjTranspose_mul_mul_same _

theorem posSemidef_arrowW (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hB₁ : B₁.HasFullRowRank) :
    (arrowW A₁ A₂ B₁).PosSemidef := by
  rw [arrowW_def, ← Matrix.le_iff]
  exact (arrowQ_le_arrowP hA₁ hA₂ hB₁).trans (arrowP_le_one hA₁ hB₁)

/-- Positive semidefiniteness of $W = I - Q$ assuming $S_{a,1} \succ 0$. -/
theorem posSemidef_arrowW_of_posDef_arrowSchur₁ (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef)
    (hS₁ : (arrowSchur₁ A₁ A₂ B₁).PosDef) : (arrowW A₁ A₂ B₁).PosSemidef := by
  let _ : Invertible (arrowSchur₁ A₁ A₂ B₁) := hS₁.isUnit.invertible
  let X : Matrix n₂ n₁ ℝ := B₁ * hA₁.invSqrt
  have hXt : Xᴴ = hA₁.invSqrt * B₁ᵀ := by
    change (B₁ * hA₁.invSqrt)ᵀ = _; rw [transpose_mul, hA₁.isSymm_invSqrt.eq]
  have hXXt : X * Xᴴ = B₁ * A₁⁻¹ * B₁ᵀ := by
    rw [hXt, ← Matrix.mul_assoc, Matrix.mul_assoc B₁, hA₁.invSqrt_mul_invSqrt]
  have hW : arrowW A₁ A₂ B₁ = 1 - Xᴴ * (arrowSchur₁ A₁ A₂ B₁)⁻¹ * X := by
    rw [arrowW_def, arrowQ_def, ← hA₁.invSqrt_def, hXt]; simp only [X, Matrix.mul_assoc]
  rw [hW, ← hS₁.fromBlocks₁₁ X 1]
  have hsum : fromBlocks (arrowSchur₁ A₁ A₂ B₁) X Xᴴ 1 =
      fromBlocks A₂ 0 0 0 + fromRows X (1 : Matrix n₁ n₁ ℝ) * (fromRows X 1)ᴴ := by
    simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols,
      conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hXXt, fromBlocks_add, arrowSchur₁_def,
      zero_add]
  exact hsum ▸ (posSemidef_fromBlocks_diag hA₂ PosSemidef.zero).add
    (posSemidef_self_mul_conjTranspose _)
end ArrowQW

/-- Square-root decomposition $S_{a,2} = A_3 + B_2 A_1^{-1/2} W A_1^{-1/2} B_2^T$. -/
theorem arrowSchur₂_eq_add_mul_arrowW {A₁ : Matrix n₁ n₁ ℝ} (hA₁ : A₁.PosDef)
    (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ) (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    arrowSchur₂ A₁ A₂ A₃ B₁ B₂ =
      A₃ + B₂ * (CFC.sqrt A₁)⁻¹ * arrowW A₁ A₂ B₁ * (CFC.sqrt A₁)⁻¹ * B₂ᵀ := by
  rw [← hA₁.invSqrt_def]
  have h2 : B₂ * hA₁.invSqrt * arrowQ A₁ A₂ B₁ * hA₁.invSqrt * B₂ᵀ =
      B₂ * A₁⁻¹ * B₁ᵀ * (arrowSchur₁ A₁ A₂ B₁)⁻¹ * (B₁ * A₁⁻¹ * B₂ᵀ) := by
    calc _ = B₂ * (hA₁.invSqrt * hA₁.invSqrt) * B₁ᵀ * (arrowSchur₁ A₁ A₂ B₁)⁻¹ *
        (B₁ * (hA₁.invSqrt * hA₁.invSqrt) * B₂ᵀ) := by
          rw [arrowQ_def, ← hA₁.invSqrt_def]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA₁.invSqrt_mul_invSqrt]
  rw [arrowSchur₂_def, arrowW_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_assoc B₂ hA₁.invSqrt hA₁.invSqrt, hA₁.invSqrt_mul_invSqrt, h2]
  abel_nf

section ArrowSchur2Loewner
variable [Finite n₃] {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {B₁ : Matrix n₂ n₁ ℝ}

private lemma le_arrowSchur₂_of_posSemidef_arrowW (A₃ : Matrix n₃ n₃ ℝ) (B₂ : Matrix n₃ n₁ ℝ)
    (hA₁ : A₁.PosDef) (hW : (arrowW A₁ A₂ B₁).PosSemidef) :
    A₃ ≤ arrowSchur₂ A₁ A₂ A₃ B₁ B₂ := by
  cases nonempty_fintype n₃
  rw [Matrix.le_iff, arrowSchur₂_eq_add_mul_arrowW hA₁ A₂ A₃ B₁ B₂, add_sub_cancel_left,
    ← hA₁.invSqrt_def, Matrix.mul_assoc _ hA₁.invSqrt B₂ᵀ]
  have hconj : hA₁.invSqrt * B₂ᵀ = (B₂ * hA₁.invSqrt)ᴴ := by
    change _ = (B₂ * hA₁.invSqrt)ᵀ; rw [transpose_mul, hA₁.isSymm_invSqrt.eq]
  rw [hconj]
  exact hW.mul_mul_conjTranspose_same _

theorem le_arrowSchur₂_of_posDef_arrowSchur₁ (A₃ : Matrix n₃ n₃ ℝ) (B₂ : Matrix n₃ n₁ ℝ)
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hS₁ : (arrowSchur₁ A₁ A₂ B₁).PosDef) :
    A₃ ≤ arrowSchur₂ A₁ A₂ A₃ B₁ B₂ :=
  le_arrowSchur₂_of_posSemidef_arrowW A₃ B₂ hA₁
    (posSemidef_arrowW_of_posDef_arrowSchur₁ hA₁ hA₂ hS₁)

/-- Loewner lower bound $A_3 \preceq S_{a,2}$ via the projector bound on $W = I - Q$. -/
theorem le_arrowSchur₂ (A₃ : Matrix n₃ n₃ ℝ) (B₂ : Matrix n₃ n₁ ℝ)
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hB₁ : B₁.HasFullRowRank) :
    A₃ ≤ arrowSchur₂ A₁ A₂ A₃ B₁ B₂ :=
  le_arrowSchur₂_of_posSemidef_arrowW A₃ B₂ hA₁ (posSemidef_arrowW hA₁ hA₂ hB₁)

theorem posSemidef_arrowSchur₂_of_posDef_arrowSchur₁ {A₃ : Matrix n₃ n₃ ℝ} (B₂ : Matrix n₃ n₁ ℝ)
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hS₁ : (arrowSchur₁ A₁ A₂ B₁).PosDef) : (arrowSchur₂ A₁ A₂ A₃ B₁ B₂).PosSemidef := by
  simpa only [add_sub_cancel] using
    hA₃.add (Matrix.le_iff.mp (le_arrowSchur₂_of_posDef_arrowSchur₁ A₃ B₂ hA₁ hA₂ hS₁))

theorem posSemidef_arrowSchur₂ {A₃ : Matrix n₃ n₃ ℝ} (B₂ : Matrix n₃ n₁ ℝ) (hA₁ : A₁.PosDef)
    (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef) (hB₁ : B₁.HasFullRowRank) :
    (arrowSchur₂ A₁ A₂ A₃ B₁ B₂).PosSemidef := by
  simpa only [add_sub_cancel] using hA₃.add (Matrix.le_iff.mp (le_arrowSchur₂ A₃ B₂ hA₁ hA₂ hB₁))
end ArrowSchur2Loewner
end ArrowProjectors

section ArrowProp1
variable [Fintype n₁] [Fintype n₂] [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
  {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
  {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}

theorem posDef_arrowSchur₂_iff_isUnit_arrowMatrix_of_posDef_arrowSchur₁
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hS₁ : (arrowSchur₁ A₁ A₂ B₁).PosDef) :
    (arrowSchur₂ A₁ A₂ A₃ B₁ B₂).PosDef ↔ IsUnit (arrowMatrix A₁ A₂ A₃ B₁ B₂) := by
  rw [(posSemidef_arrowSchur₂_of_posDef_arrowSchur₁ B₂ hA₁ hA₂ hA₃ hS₁).posDef_iff_isUnit,
    ← isUnit_arrowMatrix_iff hA₁.1.isSymm hA₂.1.isSymm hA₁.isUnit hS₁.isUnit]

/-- Under $A_1 \succ 0$, $A_2, A_3 \succeq 0$, and full row rank of $B_1$, $S_{a,2} \succ 0 \iff
\mathcal{A}$ is nonsingular. -/
theorem posDef_arrowSchur₂_iff_isUnit_arrowMatrix (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef)
    (hA₃ : A₃.PosSemidef) (hB₁ : B₁.HasFullRowRank) :
    (arrowSchur₂ A₁ A₂ A₃ B₁ B₂).PosDef ↔ IsUnit (arrowMatrix A₁ A₂ A₃ B₁ B₂) := by
  rw [(posSemidef_arrowSchur₂ B₂ hA₁ hA₂ hA₃ hB₁).posDef_iff_isUnit,
    ← isUnit_arrowMatrix_iff hA₁.1.isSymm hA₂.1.isSymm hA₁.isUnit
      (posDef_arrowSchur₁ hA₁ hA₂ hB₁).isUnit]

/-- Combined definiteness characterization for block-arrow Schur complements. -/
theorem arrowSchur_posDef_and_iff (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef)
    (hA₃ : A₃.PosSemidef) (hB₁ : B₁.HasFullRowRank) :
    A₁.PosDef ∧ (arrowSchur₁ A₁ A₂ B₁).PosDef ∧ (arrowSchur₂ A₁ A₂ A₃ B₁ B₂).PosSemidef ∧
      ((arrowSchur₂ A₁ A₂ A₃ B₁ B₂).PosDef ↔ IsUnit (arrowMatrix A₁ A₂ A₃ B₁ B₂)) :=
  ⟨hA₁, posDef_arrowSchur₁ hA₁ hA₂ hB₁, posSemidef_arrowSchur₂ B₂ hA₁ hA₂ hA₃ hB₁,
    posDef_arrowSchur₂_iff_isUnit_arrowMatrix hA₁ hA₂ hA₃ hB₁⟩
end ArrowProp1

/-! ### Block-Tridiagonal LDL Decomposition and Definiteness of Schur Complements -/

theorem tridiagSchur₁_eq_arrowSchur₁ [Fintype n₁] [DecidableEq n₁]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (B₁ : Matrix n₂ n₁ ℝ) :
    tridiagSchur₁ A₁ A₂ B₁ = arrowSchur₁ A₁ A₂ B₁ := by rw [tridiagSchur₁_def, arrowSchur₁_def]

private lemma isSymm_tridiagSchur₁ [Fintype n₁] [DecidableEq n₁] {A₁ : Matrix n₁ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} (B₁ : Matrix n₂ n₁ ℝ) (hA₁s : A₁.IsSymm) (hA₂s : A₂.IsSymm) :
    (tridiagSchur₁ A₁ A₂ B₁).IsSymm :=
  tridiagSchur₁_eq_arrowSchur₁ A₁ A₂ B₁ ▸ isSymm_arrowSchur₁ B₁ hA₁s hA₂s

theorem posSemidef_tridiagSchur₁ [Fintype n₁] [Finite n₂] [DecidableEq n₁] {A₁ : Matrix n₁ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} (B₁ : Matrix n₂ n₁ ℝ) (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) :
    (tridiagSchur₁ A₁ A₂ B₁).PosSemidef :=
  tridiagSchur₁_eq_arrowSchur₁ A₁ A₂ B₁ ▸ posSemidef_arrowSchur₁ B₁ hA₁ hA₂

theorem posDef_tridiagSchur₁ [Fintype n₁] [Finite n₂] [DecidableEq n₁] {A₁ : Matrix n₁ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} {B₁ : Matrix n₂ n₁ ℝ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) : (tridiagSchur₁ A₁ A₂ B₁).PosDef :=
  tridiagSchur₁_eq_arrowSchur₁ A₁ A₂ B₁ ▸ posDef_arrowSchur₁ hA₁ hA₂ hB₁

/-- Positive semidefiniteness of $S_{t,2} = A_3 + B_2 S_{t,1}^{-1} B_2^T$ when $A_1 \succ 0$,
$A_2, A_3 \succeq 0$, and $S_{t,1}$ is invertible. -/
theorem posSemidef_tridiagSchur₂ [Fintype n₁] [Fintype n₂] [Finite n₃] [DecidableEq n₁]
    [DecidableEq n₂] {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef)
    (hA₃ : A₃.PosSemidef) (hS₁ : IsUnit (tridiagSchur₁ A₁ A₂ B₁)) :
    (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂).PosSemidef := by
  cases nonempty_fintype n₃; rw [tridiagSchur₂_def]
  have hS₁_pd : (tridiagSchur₁ A₁ A₂ B₁).PosDef :=
    (posSemidef_tridiagSchur₁ B₁ hA₁ hA₂).posDef_iff_isUnit.mpr hS₁
  exact hA₃.add (hS₁_pd.inv.posSemidef.mul_mul_conjTranspose_same B₂)

section TridiagLDL
variable [Fintype n₁] [Fintype n₂] [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]

@[simp] theorem det_tridiagL (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) : (tridiagL A₁ A₂ B₁ B₂).det = 1 := by
  rw [tridiagL_def, Matrix.det_fromBlocks3_lowerTriangular]; simp

theorem isUnit_tridiagL (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) : IsUnit (tridiagL A₁ A₂ B₁ B₂) := by
  rw [tridiagL_def, Matrix.isUnit_fromBlocks3_lowerTriangular_iff]
  exact ⟨isUnit_one, isUnit_one, isUnit_one⟩

section TridiagLDLFactor
variable {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
  {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₂ ℝ}

/-- Exact $3 \times 3$ block-LDL decomposition $\mathcal{T} = \mathcal{L}_t \mathcal{D}_t
\mathcal{L}_t^T$. -/
theorem tridiagMatrix_eq_tridiagL_mul_tridiagD_mul_transpose (hA₁s : A₁.IsSymm) (hA₂s : A₂.IsSymm)
    (hA₁ : IsUnit A₁) (hS₁ : IsUnit (tridiagSchur₁ A₁ A₂ B₁)) :
    tridiagMatrix A₁ A₂ A₃ B₁ B₂ =
      tridiagL A₁ A₂ B₁ B₂ * tridiagD A₁ A₂ A₃ B₁ B₂ * (tridiagL A₁ A₂ B₁ B₂)ᵀ := by
  let _ : Invertible A₁ := hA₁.invertible
  let _ : Invertible (tridiagSchur₁ A₁ A₂ B₁) := hS₁.invertible
  rw [tridiagMatrix_def, tridiagL_def, tridiagD_def, blockDiag₃_def]
  simp only [Matrix.fromBlocks3_transpose, Matrix.fromBlocks3_mul, Matrix.fromBlocks3_ext_iff,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, neg_zero, add_zero, zero_add,
    transpose_one, transpose_zero, transpose_neg, transpose_mul, (isSymm_inv hA₁s).eq,
    (isSymm_inv (isSymm_tridiagSchur₁ B₁ hA₁s hA₂s)).eq, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  refine ⟨trivial, by rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul], trivial,
    by rw [Matrix.mul_assoc, inv_mul_of_invertible, Matrix.mul_one], ?_,
    by rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul], trivial,
    by rw [Matrix.mul_assoc, inv_mul_of_invertible, Matrix.mul_one], ?_⟩
  · rw [Matrix.mul_assoc B₁ A₁⁻¹ A₁, inv_mul_of_invertible, Matrix.mul_one, ← Matrix.mul_assoc,
      tridiagSchur₁_def]; abel_nf
  · rw [Matrix.mul_assoc B₂ (tridiagSchur₁ A₁ A₂ B₁)⁻¹ (tridiagSchur₁ A₁ A₂ B₁),
      inv_mul_of_invertible, Matrix.mul_one, ← Matrix.mul_assoc, tridiagSchur₂_def]; abel_nf

/-- Determinant formula $\det(\mathcal{T}) = \det(A_1)\det(-S_{t,1})\det(S_{t,2})$. -/
theorem det_tridiagMatrix (hA₁s : A₁.IsSymm) (hA₂s : A₂.IsSymm) (hA₁ : IsUnit A₁)
    (hS₁ : IsUnit (tridiagSchur₁ A₁ A₂ B₁)) :
    (tridiagMatrix A₁ A₂ A₃ B₁ B₂).det =
      A₁.det * (-tridiagSchur₁ A₁ A₂ B₁).det * (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂).det := by
  rw [tridiagMatrix_eq_tridiagL_mul_tridiagD_mul_transpose hA₁s hA₂s hA₁ hS₁, det_mul, det_mul,
    det_transpose, det_tridiagL, tridiagD_def, det_blockDiag₃, one_mul, mul_one]

theorem isUnit_tridiagMatrix_iff (hA₁s : A₁.IsSymm) (hA₂s : A₂.IsSymm) (hA₁ : IsUnit A₁)
    (hS₁ : IsUnit (tridiagSchur₁ A₁ A₂ B₁)) :
    IsUnit (tridiagMatrix A₁ A₂ A₃ B₁ B₂) ↔ IsUnit (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂) := by
  have hLt : IsUnit (tridiagL A₁ A₂ B₁ B₂)ᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose, det_tridiagL]; exact isUnit_one
  rw [tridiagMatrix_eq_tridiagL_mul_tridiagD_mul_transpose hA₁s hA₂s hA₁ hS₁, IsUnit.mul_iff,
    IsUnit.mul_iff, and_iff_left hLt, and_iff_right (isUnit_tridiagL A₁ A₂ B₁ B₂), tridiagD_def,
    isUnit_blockDiag₃_iff, IsUnit.neg_iff, and_iff_right hA₁, and_iff_right hS₁]

theorem posDef_tridiagSchur₂_iff_isUnit_tridiagMatrix_of_posDef_tridiagSchur₁
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hS₁ : (tridiagSchur₁ A₁ A₂ B₁).PosDef) :
    (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂).PosDef ↔ IsUnit (tridiagMatrix A₁ A₂ A₃ B₁ B₂) := by
  rw [(posSemidef_tridiagSchur₂ B₁ B₂ hA₁ hA₂ hA₃ hS₁.isUnit).posDef_iff_isUnit,
    ← isUnit_tridiagMatrix_iff hA₁.1.isSymm hA₂.1.isSymm hA₁.isUnit hS₁.isUnit]

/-- Under $A_1 \succ 0$, $A_2, A_3 \succeq 0$, and full row rank of $B_1$, $S_{t,2} \succ 0 \iff
\mathcal{T}$ is nonsingular. -/
theorem posDef_tridiagSchur₂_iff_isUnit_tridiagMatrix (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef)
    (hA₃ : A₃.PosSemidef) (hB₁ : B₁.HasFullRowRank) :
    (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂).PosDef ↔ IsUnit (tridiagMatrix A₁ A₂ A₃ B₁ B₂) :=
  posDef_tridiagSchur₂_iff_isUnit_tridiagMatrix_of_posDef_tridiagSchur₁ hA₁ hA₂ hA₃
    (posDef_tridiagSchur₁ hA₁ hA₂ hB₁)
end TridiagLDLFactor
end TridiagLDL

/-! ### Classical-Partitioning Block-LDL Decompositions -/

section ClassicalPartitions
variable [Fintype n₁] [Fintype n₂] [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]

/-- Classical $1 \mid (2, 3)$ saddle-point block-LDL factorization of $\mathcal{A}$. -/
theorem arrowMatrix_eq_classicalPartition₁ {A₁ : Matrix n₁ n₁ ℝ} (hA₁ : IsUnit A₁)
    (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ) (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    arrowMatrix A₁ A₂ A₃ B₁ B₂ =
      Matrix.fromBlocks3 1 0 0 (B₁ * A₁⁻¹) 1 0 (B₂ * A₁⁻¹) 0 1 *
        Matrix.fromBlocks3 A₁ 0 0 0 (-(A₂ + B₁ * A₁⁻¹ * B₁ᵀ)) (-(B₁ * A₁⁻¹ * B₂ᵀ))
          0 (-(B₂ * A₁⁻¹ * B₁ᵀ)) (-(A₃ + B₂ * A₁⁻¹ * B₂ᵀ)) *
        Matrix.fromBlocks3 1 (A₁⁻¹ * B₁ᵀ) (A₁⁻¹ * B₂ᵀ) 0 1 0 0 0 1 := by
  let _ : Invertible A₁ := hA₁.invertible; rw [arrowMatrix_def]
  simp only [Matrix.fromBlocks3_mul, Matrix.fromBlocks3_ext_iff, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  refine ⟨trivial, by rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul],
    by rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul],
    by rw [Matrix.mul_assoc, inv_mul_of_invertible, Matrix.mul_one], ?_, ?_,
    by rw [Matrix.mul_assoc, inv_mul_of_invertible, Matrix.mul_one], ?_, ?_⟩ <;>
  · rw [Matrix.mul_assoc _ A₁⁻¹ A₁, inv_mul_of_invertible, Matrix.mul_one, ← Matrix.mul_assoc]
    abel_nf

/-- Classical $(1, 2) \mid 3$ saddle-point block-LDL factorization of $\mathcal{A}$. -/
theorem arrowMatrix_eq_classicalPartition₂ {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (A₃ : Matrix n₃ n₃ ℝ) (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) (hA₁s : A₁.IsSymm)
    (hA₂s : A₂.IsSymm) (hA₁ : IsUnit A₁) (hS₁ : IsUnit (arrowSchur₁ A₁ A₂ B₁)) :
    let L₃₁ := B₂ * A₁⁻¹ - B₂ * A₁⁻¹ * B₁ᵀ * (arrowSchur₁ A₁ A₂ B₁)⁻¹ * B₁ * A₁⁻¹
    let L₃₂ := B₂ * A₁⁻¹ * B₁ᵀ * (arrowSchur₁ A₁ A₂ B₁)⁻¹
    arrowMatrix A₁ A₂ A₃ B₁ B₂ =
      Matrix.fromBlocks3 1 0 0 0 1 0 L₃₁ L₃₂ 1 *
        Matrix.fromBlocks3 A₁ B₁ᵀ 0 B₁ (-A₂) 0 0 0 (-arrowSchur₂ A₁ A₂ A₃ B₁ B₂) *
        Matrix.fromBlocks3 1 0 L₃₁ᵀ 0 1 L₃₂ᵀ 0 0 1 := by
  intro L₃₁ L₃₂
  let _ : Invertible A₁ := hA₁.invertible
  let _ : Invertible (arrowSchur₁ A₁ A₂ B₁) := hS₁.invertible
  have hL₃₁t : L₃₁ᵀ = A₁⁻¹ * B₂ᵀ - A₁⁻¹ * B₁ᵀ * (arrowSchur₁ A₁ A₂ B₁)⁻¹ * B₁ * A₁⁻¹ * B₂ᵀ := by
    simp only [L₃₁, transpose_sub, transpose_mul, transpose_transpose, (isSymm_inv hA₁s).eq,
      (isSymm_inv (isSymm_arrowSchur₁ B₁ hA₁s hA₂s)).eq, Matrix.mul_assoc]
  have hrow₃₁ : L₃₁ * A₁ + L₃₂ * B₁ = B₂ := by
    simp only [L₃₁, L₃₂, Matrix.sub_mul, Matrix.mul_assoc, inv_mul_of_invertible, Matrix.mul_one,
      sub_add_cancel]
  have hrow₃₂ : L₃₁ * B₁ᵀ + L₃₂ * -A₂ = 0 := by
    calc L₃₁ * B₁ᵀ + L₃₂ * -A₂
        = B₂ * (A₁⁻¹ * B₁ᵀ) - B₂ * (A₁⁻¹ * (B₁ᵀ * ((arrowSchur₁ A₁ A₂ B₁)⁻¹ *
            (A₂ + B₁ * (A₁⁻¹ * B₁ᵀ))))) := by
          simp only [L₃₁, L₃₂, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_add, Matrix.mul_assoc]
          abel_nf
      _ = 0 := by rw [← Matrix.mul_assoc B₁ A₁⁻¹ B₁ᵀ, ← arrowSchur₁_def, inv_mul_of_invertible,
          Matrix.mul_one, sub_self]
  rw [arrowMatrix_def]
  simp only [Matrix.fromBlocks3_mul, Matrix.fromBlocks3_ext_iff, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  refine ⟨trivial, trivial, ?_, trivial, trivial, ?_, hrow₃₁.symm, hrow₃₂.symm, ?_⟩
  · simpa only [transpose_add, transpose_mul, hA₁s.eq] using (congr_arg transpose hrow₃₁).symm
  · simpa only [transpose_add, transpose_mul, transpose_transpose, transpose_neg, hA₂s.eq,
      transpose_zero] using (congr_arg transpose hrow₃₂).symm
  · rw [hrow₃₁, hrow₃₂, Matrix.zero_mul, add_zero, hL₃₁t, Matrix.mul_sub, arrowSchur₂_def]
    simp only [Matrix.mul_assoc]; abel_nf

/-- Classical $(1, 2) \mid 3$ saddle-point block-LDL factorization of $\mathcal{K}$. -/
theorem kMatrix_eq_classicalPartition₁ {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (hA₁ : IsUnit A₁) (hA₂ : IsUnit A₂) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₃ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    kMatrix A₁ A₂ A₃ B₁ B₂ =
      Matrix.fromBlocks3 1 0 0 0 1 0 (B₁ * A₁⁻¹) (B₂ * A₂⁻¹) 1 *
        blockDiag₃ A₁ A₂ (-(A₃ + B₁ * A₁⁻¹ * B₁ᵀ + B₂ * A₂⁻¹ * B₂ᵀ)) *
        Matrix.fromBlocks3 1 0 (A₁⁻¹ * B₁ᵀ) 0 1 (A₂⁻¹ * B₂ᵀ) 0 0 1 := by
  let _ : Invertible A₁ := hA₁.invertible; let _ : Invertible A₂ := hA₂.invertible
  rw [kMatrix_def, blockDiag₃_def]
  simp only [Matrix.fromBlocks3_mul, Matrix.fromBlocks3_ext_iff, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  refine ⟨trivial, trivial, by rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul],
    trivial, trivial, by rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul],
    by rw [Matrix.mul_assoc, inv_mul_of_invertible, Matrix.mul_one],
    by rw [Matrix.mul_assoc, inv_mul_of_invertible, Matrix.mul_one], ?_⟩
  rw [Matrix.mul_assoc B₁ A₁⁻¹ A₁, inv_mul_of_invertible, Matrix.mul_one,
    Matrix.mul_assoc B₂ A₂⁻¹ A₂, inv_mul_of_invertible, Matrix.mul_one,
    ← Matrix.mul_assoc B₁ A₁⁻¹ B₁ᵀ, ← Matrix.mul_assoc B₂ A₂⁻¹ B₂ᵀ]; abel_nf

/-- Classical $1 \mid (2, 3)$ saddle-point block-LDL factorization of $\mathcal{K}$. -/
theorem kMatrix_eq_classicalPartition₂ {A₁ : Matrix n₁ n₁ ℝ} (hA₁ : IsUnit A₁)
    (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ) (B₁ : Matrix n₃ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    kMatrix A₁ A₂ A₃ B₁ B₂ =
      Matrix.fromBlocks3 1 0 0 0 1 0 (B₁ * A₁⁻¹) 0 1 *
        Matrix.fromBlocks3 A₁ 0 0 0 A₂ B₂ᵀ 0 B₂ (-(A₃ + B₁ * A₁⁻¹ * B₁ᵀ)) *
        Matrix.fromBlocks3 1 0 (A₁⁻¹ * B₁ᵀ) 0 1 0 0 0 1 := by
  let _ : Invertible A₁ := hA₁.invertible; rw [kMatrix_def]
  simp only [Matrix.fromBlocks3_mul, Matrix.fromBlocks3_ext_iff, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  refine ⟨trivial, trivial, by rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul],
    trivial, trivial, trivial, by rw [Matrix.mul_assoc, inv_mul_of_invertible, Matrix.mul_one],
    trivial, ?_⟩
  rw [Matrix.mul_assoc B₁ A₁⁻¹ A₁, inv_mul_of_invertible, Matrix.mul_one,
    ← Matrix.mul_assoc B₁ A₁⁻¹ B₁ᵀ]; abel_nf
end ClassicalPartitions

/-- Distributed-control Schur-complement simplification ($A_1=A_2=K$, $B_i=c_i M$, $A_3=0$). -/
theorem kMatrix_classicalSchur₁_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) {M : Matrix n n ℝ} (hMs : M.IsSymm) (c₁ c₂ : ℝ) :
    (0 : Matrix n n ℝ) + (c₁ • M) * K⁻¹ * (c₁ • M)ᵀ + (c₂ • M) * K⁻¹ * (c₂ • M)ᵀ =
      (c₁ ^ 2 + c₂ ^ 2) • (M * K⁻¹ * M) := by
  rw [zero_add, transpose_smul, transpose_smul, hMs.eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← add_smul]

/-- Dual distributed-control Schur-complement simplification ($A_i = a_i M$, $B_i = c_i K$). -/
theorem kMatrix_classicalSchur₁_dual_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℝ} (hKs : K.IsSymm) {M : Matrix n n ℝ} (hM : IsUnit M)
    {a₁ a₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (c₁ c₂ : ℝ) :
    (0 : Matrix n n ℝ) + (c₁ • K) * (a₁ • M)⁻¹ * (c₁ • K)ᵀ + (c₂ • K) * (a₂ • M)⁻¹ * (c₂ • K)ᵀ =
      (c₁ ^ 2 * a₁⁻¹ + c₂ ^ 2 * a₂⁻¹) • (K * M⁻¹ * K) := by
  let _ : Invertible a₁ := invertibleOfNonzero ha₁
  let _ : Invertible a₂ := invertibleOfNonzero ha₂
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  rw [zero_add, transpose_smul, transpose_smul, hKs.eq, Matrix.inv_smul M a₁ hdet,
    Matrix.inv_smul M a₂ hdet, invOf_eq_inv, invOf_eq_inv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← add_smul]; congr 1; ring

/-! ### Necessary and Sufficient Conditions for Invertibility -/

section InvertibilityConditions
variable [Fintype n₁] [Fintype n₂] [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]

section ArrowInvertibility
variable {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
  {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}

/-- Necessary kernel-intersection conditions for invertibility of $\mathcal{A}$. -/
theorem ker_eq_bot_of_isUnit_arrowMatrix (h : IsUnit (arrowMatrix A₁ A₂ A₃ B₁ B₂)) :
    LinearMap.ker A₁.mulVecLin ⊓ LinearMap.ker B₁.mulVecLin ⊓ LinearMap.ker B₂.mulVecLin = ⊥ ∧
      LinearMap.ker B₁ᵀ.mulVecLin ⊓ LinearMap.ker A₂.mulVecLin = ⊥ ∧
      LinearMap.ker B₂ᵀ.mulVecLin ⊓ LinearMap.ker A₃.mulVecLin = ⊥ := by
  have hinj := mulVec_injective_of_isUnit h
  refine ⟨?_, ?_, ?_⟩ <;> rw [Submodule.eq_bot_iff]
  · rintro x₁ ⟨⟨hA₁x, hB₁x⟩, hB₂x⟩
    have h0 : arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 x₁ 0 0 = 0 := by
      rw [arrowMatrix_def, Matrix.fromBlocks3_mulVec_vec3]
      simp [show A₁ *ᵥ x₁ = 0 from hA₁x, show B₁ *ᵥ x₁ = 0 from hB₁x,
        show B₂ *ᵥ x₁ = 0 from hB₂x]
    exact (Matrix.vec3_eq_zero_iff.mp (hinj (h0.trans (mulVec_zero _).symm))).1
  · rintro x₂ ⟨hB₁x, hA₂x⟩
    have h0 : arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 0 x₂ 0 = 0 := by
      rw [arrowMatrix_def, Matrix.fromBlocks3_mulVec_vec3]
      simp [neg_mulVec, show B₁ᵀ *ᵥ x₂ = 0 from hB₁x, show A₂ *ᵥ x₂ = 0 from hA₂x]
    exact (Matrix.vec3_eq_zero_iff.mp (hinj (h0.trans (mulVec_zero _).symm))).2.1
  · rintro x₃ ⟨hB₂x, hA₃x⟩
    have h0 : arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 0 0 x₃ = 0 := by
      rw [arrowMatrix_def, Matrix.fromBlocks3_mulVec_vec3]
      simp [neg_mulVec, show B₂ᵀ *ᵥ x₃ = 0 from hB₂x, show A₃ *ᵥ x₃ = 0 from hA₃x]
    exact (Matrix.vec3_eq_zero_iff.mp (hinj (h0.trans (mulVec_zero _).symm))).2.2

/-- Sufficient conditions for invertibility of $\mathcal{A}$ when $A_3 \succ 0$ or
$\mathrm{range}(B_1^T) \cap \mathrm{range}(B_2^T) = \{0\}$. -/
theorem isUnit_arrowMatrix_of_posDef₃_or_disjoint_range (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef)
    (hA₃ : A₃.PosSemidef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hsuff : A₃.PosDef ∨ LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥) :
    IsUnit (arrowMatrix A₁ A₂ A₃ B₁ B₂) := by
  rcases hsuff with hA₃_pd | hdisj
  · refine (posDef_arrowSchur₂_iff_isUnit_arrowMatrix hA₁ hA₂ hA₃ hB₁).mp ?_
    simpa only [add_sub_cancel] using
      hA₃_pd.add_posSemidef (Matrix.le_iff.mp (le_arrowSchur₂ A₃ B₂ hA₁ hA₂ hB₁))
  · let S : Matrix (n₂ ⊕ n₃) (n₂ ⊕ n₃) ℝ :=
      Matrix.fromBlocks A₂ 0 0 A₃ + Matrix.fromRows B₁ B₂ * A₁⁻¹ * (Matrix.fromRows B₁ B₂)ᵀ
    have hS : S.PosDef := PosDef.posSemidef_add (posSemidef_fromBlocks_diag hA₂ hA₃)
      ((hasFullRowRank_of_disjoint_range hB₁ hB₂ hdisj).posDef_mul_inv_mul_transpose hA₁)
    let M : Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ :=
      Matrix.fromBlocks3 A₁ 0 0 0 (-(A₂ + B₁ * A₁⁻¹ * B₁ᵀ)) (-(B₁ * A₁⁻¹ * B₂ᵀ))
        0 (-(B₂ * A₁⁻¹ * B₁ᵀ)) (-(A₃ + B₂ * A₁⁻¹ * B₂ᵀ))
    have hmid : Matrix.reindex (Equiv.sumAssoc n₁ n₂ n₃) (Equiv.sumAssoc n₁ n₂ n₃) M =
        Matrix.fromBlocks A₁ 0 0 (-S) := by
      ext r c
      rcases r with i | (j | k) <;> rcases c with i' | (j' | k') <;>
        simp [M, S, Matrix.fromBlocks3_def, transpose_fromRows, Matrix.fromRows_mul B₁ B₂ A₁⁻¹]
    have hM_unit : IsUnit M := by
      rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self (Equiv.sumAssoc n₁ n₂ n₃) M,
        hmid, ← Matrix.isUnit_iff_isUnit_det, isUnit_fromBlocks_zero₁₂, IsUnit.neg_iff]
      exact ⟨hA₁.isUnit, hS.isUnit⟩
    have hL : IsUnit (Matrix.fromBlocks3 (1 : Matrix n₁ n₁ ℝ) 0 0 (B₁ * A₁⁻¹)
        (1 : Matrix n₂ n₂ ℝ) 0 (B₂ * A₁⁻¹) 0 (1 : Matrix n₃ n₃ ℝ)) :=
      Matrix.isUnit_fromBlocks3_lowerTriangular_iff.mpr ⟨isUnit_one, isUnit_one, isUnit_one⟩
    have hU : IsUnit (Matrix.fromBlocks3 (1 : Matrix n₁ n₁ ℝ) (A₁⁻¹ * B₁ᵀ) (A₁⁻¹ * B₂ᵀ)
        0 (1 : Matrix n₂ n₂ ℝ) 0 0 0 (1 : Matrix n₃ n₃ ℝ)) :=
      Matrix.isUnit_fromBlocks3_upperTriangular_iff.mpr ⟨isUnit_one, isUnit_one, isUnit_one⟩
    rw [arrowMatrix_eq_classicalPartition₁ hA₁.isUnit A₂ A₃ B₁ B₂, IsUnit.mul_iff,
      IsUnit.mul_iff, and_iff_left hU, and_iff_right hL]
    exact hM_unit

theorem isS3Arrow_of_posDef₃_or_disjoint_range [Nonempty n₁] (hA₁ : A₁.PosDef)
    (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hsuff : A₃.PosDef ∨ LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥) :
    IsS3Arrow A₁ A₂ A₃ B₁ B₂ :=
  ⟨Fintype.card_pos, card_le_of_hasFullRowRank hB₁, card_le_of_hasFullRowRank hB₂,
    hA₁, hA₂, hA₃, isUnit_arrowMatrix_of_posDef₃_or_disjoint_range hA₁ hA₂ hA₃ hB₁ hB₂ hsuff⟩
end ArrowInvertibility

theorem hasFullRowRank_of_isUnit_arrowMatrix_zero₂ {A₁ : Matrix n₁ n₁ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ} (h : IsUnit (arrowMatrix A₁ 0 A₃ B₁ B₂)) :
    B₁.HasFullRowRank := by
  rw [hasFullRowRank_iff_transpose_mulVec_zero]; intro y₂ hy₂
  have hmem : y₂ ∈ LinearMap.ker B₁ᵀ.mulVecLin ⊓ LinearMap.ker (0 : Matrix n₂ n₂ ℝ).mulVecLin :=
    ⟨hy₂, by simp⟩
  rwa [(ker_eq_bot_of_isUnit_arrowMatrix h).2.1, Submodule.mem_bot] at hmem

theorem hasFullRowRank_of_isUnit_arrowMatrix_zero₃ {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ} (h : IsUnit (arrowMatrix A₁ A₂ 0 B₁ B₂)) :
    B₂.HasFullRowRank := by
  rw [hasFullRowRank_iff_transpose_mulVec_zero]; intro y₃ hy₃
  have hmem : y₃ ∈ LinearMap.ker B₂ᵀ.mulVecLin ⊓ LinearMap.ker (0 : Matrix n₃ n₃ ℝ).mulVecLin :=
    ⟨hy₃, by simp⟩
  rwa [(ker_eq_bot_of_isUnit_arrowMatrix h).2.2, Submodule.mem_bot] at hmem

section TridiagInvertibility
variable {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
  {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₂ ℝ}

/-- Necessary kernel-intersection conditions for invertibility of $\mathcal{T}$. -/
theorem ker_eq_bot_of_isUnit_tridiagMatrix (h : IsUnit (tridiagMatrix A₁ A₂ A₃ B₁ B₂)) :
    LinearMap.ker A₁.mulVecLin ⊓ LinearMap.ker B₁.mulVecLin = ⊥ ∧
      LinearMap.ker B₁ᵀ.mulVecLin ⊓ LinearMap.ker A₂.mulVecLin ⊓ LinearMap.ker B₂.mulVecLin = ⊥ ∧
      LinearMap.ker B₂ᵀ.mulVecLin ⊓ LinearMap.ker A₃.mulVecLin = ⊥ := by
  have hinj := mulVec_injective_of_isUnit h
  refine ⟨?_, ?_, ?_⟩ <;> rw [Submodule.eq_bot_iff]
  · rintro x₁ ⟨hA₁x, hB₁x⟩
    have h0 : tridiagMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 x₁ 0 0 = 0 := by
      rw [tridiagMatrix_def, Matrix.fromBlocks3_mulVec_vec3]
      simp [show A₁ *ᵥ x₁ = 0 from hA₁x, show B₁ *ᵥ x₁ = 0 from hB₁x]
    exact (Matrix.vec3_eq_zero_iff.mp (hinj (h0.trans (mulVec_zero _).symm))).1
  · rintro x₂ ⟨⟨hB₁x, hA₂x⟩, hB₂x⟩
    have h0 : tridiagMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 0 x₂ 0 = 0 := by
      rw [tridiagMatrix_def, Matrix.fromBlocks3_mulVec_vec3]
      simp [neg_mulVec, show B₁ᵀ *ᵥ x₂ = 0 from hB₁x, show A₂ *ᵥ x₂ = 0 from hA₂x,
        show B₂ *ᵥ x₂ = 0 from hB₂x]
    exact (Matrix.vec3_eq_zero_iff.mp (hinj (h0.trans (mulVec_zero _).symm))).2.1
  · rintro x₃ ⟨hB₂x, hA₃x⟩
    have h0 : tridiagMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 0 0 x₃ = 0 := by
      rw [tridiagMatrix_def, Matrix.fromBlocks3_mulVec_vec3]
      simp [show B₂ᵀ *ᵥ x₃ = 0 from hB₂x, show A₃ *ᵥ x₃ = 0 from hA₃x]
    exact (Matrix.vec3_eq_zero_iff.mp (hinj (h0.trans (mulVec_zero _).symm))).2.2

/-- Sufficient conditions for invertibility of $\mathcal{T}$ under full row rank of $B_1, B_2$. -/
theorem isUnit_tridiagMatrix_of_hasFullRowRank (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef)
    (hA₃ : A₃.PosSemidef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank) :
    IsUnit (tridiagMatrix A₁ A₂ A₃ B₁ B₂) := by
  have hS₁ : (tridiagSchur₁ A₁ A₂ B₁).PosDef := posDef_tridiagSchur₁ hA₁ hA₂ hB₁
  have hS₂ : (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂).PosDef := by
    rw [tridiagSchur₂_def]
    exact PosDef.posSemidef_add hA₃ (hB₂.posDef_mul_inv_mul_transpose hS₁)
  exact (posDef_tridiagSchur₂_iff_isUnit_tridiagMatrix hA₁ hA₂ hA₃ hB₁).mp hS₂

theorem isS3Tridiag_of_hasFullRowRank [Nonempty n₁] (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef)
    (hA₃ : A₃.PosSemidef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank) :
    IsS3Tridiag A₁ A₂ A₃ B₁ B₂ :=
  have h₂₁ := card_le_of_hasFullRowRank hB₁
  ⟨Fintype.card_pos, h₂₁, (card_le_of_hasFullRowRank hB₂).trans h₂₁, hA₁, hA₂, hA₃,
    isUnit_tridiagMatrix_of_hasFullRowRank hA₁ hA₂ hA₃ hB₁ hB₂⟩
end TridiagInvertibility
end InvertibilityConditions

end Papers.arxiv_2605_14157
