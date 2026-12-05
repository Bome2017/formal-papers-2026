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

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Three-by-Three Block Diagonal, Permutation, and Symmetric Quadratic Helpers

Paper-specific $3 \times 3$ block-diagonal (`blockDiag₃`) and block-(2,3) swap permutation
(`blockPerm₂₃`) utilities over the canonical `PaperLib` block index type `(n₁ ⊕ n₂) ⊕ n₃`
(`Matrix.vec3` and `Matrix.fromBlocks3` from
`PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix`), together with shared real dot-product and
positive-definiteness helpers for `Papers.«arxiv-2605.14157»`.

## Main declarations

- `Papers.«arxiv-2605.14157».eq_vec3`, `Papers.«arxiv-2605.14157».isSymm_fromBlocks3_iff`,
  `Papers.«arxiv-2605.14157».isHermitian_fromBlocks3_iff`.
- `Papers.«arxiv-2605.14157».blockDiag₃` (`blockDiag₃_def`, `isUnit_blockDiag₃_iff`,
  `posDef_blockDiag₃`).
- `Papers.«arxiv-2605.14157».blockPerm₂₃` (`blockPerm₂₃_def`, `blockPerm₂₃_mul_swap`,
  `blockPerm₂₃_transpose_mul_self`, `blockPerm₂₃_mul_transpose_self`).
- Shared helpers: `dotProduct_self_nonneg_real`, `dotProduct_self_pos`, `dotProduct_mulVec_symm`,
  `dotProduct_transpose_mulVec_comm`, `isSymm_inv`, `posSemidef_fromBlocks_diag`,
  `posDef_smul_of_pos`, `posSemidef_smul_of_nonneg`, `hasFullRowRank_neg`.

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`), Section 1
  (`\label{eq:2sp_arrow_ns}`, `\label{eq:2sp}`, `\label{eq:K}`, lines 91–203).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix
open scoped MatrixOrder

section BlockThreeHelpers

variable {R : Type*}

/-- Canonical decomposition of any vector on `(n₁ ⊕ n₂) ⊕ n₃` into its three block components. -/
theorem eq_vec3 {n₁ n₂ n₃ : Type*} (v : (n₁ ⊕ n₂) ⊕ n₃ → R) :
    v = Matrix.vec3 (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr) (v ∘ Sum.inr) :=
  (Matrix.vec3_surjective v).symm

theorem isSymm_fromBlocks3_iff {n₁ n₂ n₃ : Type*}
    {M₁₁ : Matrix n₁ n₁ R} {M₁₂ : Matrix n₁ n₂ R} {M₁₃ : Matrix n₁ n₃ R}
    {M₂₁ : Matrix n₂ n₁ R} {M₂₂ : Matrix n₂ n₂ R} {M₂₃ : Matrix n₂ n₃ R}
    {M₃₁ : Matrix n₃ n₁ R} {M₃₂ : Matrix n₃ n₂ R} {M₃₃ : Matrix n₃ n₃ R} :
    (Matrix.fromBlocks3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃).IsSymm ↔
      M₁₁.IsSymm ∧ M₂₂.IsSymm ∧ M₃₃.IsSymm ∧ M₂₁ᵀ = M₁₂ ∧ M₃₁ᵀ = M₁₃ ∧ M₃₂ᵀ = M₂₃ := by
  simp only [Matrix.IsSymm, Matrix.fromBlocks3_transpose, Matrix.fromBlocks3_ext_iff]
  constructor
  · rintro ⟨h11, h12, h13, _, h22, h23, _, _, h33⟩
    exact ⟨h11, h22, h33, h12, h13, h23⟩
  · rintro ⟨h11, h22, h33, rfl, rfl, rfl⟩
    exact ⟨h11, rfl, rfl, transpose_transpose M₂₁, h22, rfl,
      transpose_transpose M₃₁, transpose_transpose M₃₂, h33⟩

theorem isHermitian_fromBlocks3_iff {n₁ n₂ n₃ : Type*} [InvolutiveStar R]
    {M₁₁ : Matrix n₁ n₁ R} {M₁₂ : Matrix n₁ n₂ R} {M₁₃ : Matrix n₁ n₃ R}
    {M₂₁ : Matrix n₂ n₁ R} {M₂₂ : Matrix n₂ n₂ R} {M₂₃ : Matrix n₂ n₃ R}
    {M₃₁ : Matrix n₃ n₁ R} {M₃₂ : Matrix n₃ n₂ R} {M₃₃ : Matrix n₃ n₃ R} :
    (Matrix.fromBlocks3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃).IsHermitian ↔
      M₁₁.IsHermitian ∧ M₂₂.IsHermitian ∧ M₃₃.IsHermitian ∧
        M₂₁ᴴ = M₁₂ ∧ M₃₁ᴴ = M₁₃ ∧ M₃₂ᴴ = M₂₃ := by
  simp only [Matrix.IsHermitian, Matrix.fromBlocks3_conjTranspose, Matrix.fromBlocks3_ext_iff]
  constructor
  · rintro ⟨h11, h12, h13, _, h22, h23, _, _, h33⟩
    exact ⟨h11, h22, h33, h12, h13, h23⟩
  · rintro ⟨h11, h22, h33, rfl, rfl, rfl⟩
    exact ⟨h11, rfl, rfl, conjTranspose_conjTranspose M₂₁, h22, rfl,
      conjTranspose_conjTranspose M₃₁, conjTranspose_conjTranspose M₃₂, h33⟩

/-- Three-by-three block-diagonal matrix `diag(D₁, D₂, D₃)` on `(n₁ ⊕ n₂) ⊕ n₃`. -/
def blockDiag₃ {n₁ n₂ n₃ : Type*} [Zero R]
    (D₁ : Matrix n₁ n₁ R) (D₂ : Matrix n₂ n₂ R) (D₃ : Matrix n₃ n₃ R) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) R :=
  Matrix.fromBlocks3 D₁ 0 0 0 D₂ 0 0 0 D₃

theorem blockDiag₃_def {n₁ n₂ n₃ : Type*} [Zero R]
    (D₁ : Matrix n₁ n₁ R) (D₂ : Matrix n₂ n₂ R) (D₃ : Matrix n₃ n₃ R) :
    blockDiag₃ D₁ D₂ D₃ = Matrix.fromBlocks3 D₁ 0 0 0 D₂ 0 0 0 D₃ := by
  rfl

@[simp]
theorem blockDiag₃_transpose {n₁ n₂ n₃ : Type*} [Zero R]
    (D₁ : Matrix n₁ n₁ R) (D₂ : Matrix n₂ n₂ R) (D₃ : Matrix n₃ n₃ R) :
    (blockDiag₃ D₁ D₂ D₃)ᵀ = blockDiag₃ D₁ᵀ D₂ᵀ D₃ᵀ := by
  simp only [blockDiag₃_def, Matrix.fromBlocks3_transpose, transpose_zero]

@[simp]
theorem blockDiag₃_mul {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [NonUnitalNonAssocSemiring R]
    (D₁ E₁ : Matrix n₁ n₁ R) (D₂ E₂ : Matrix n₂ n₂ R) (D₃ E₃ : Matrix n₃ n₃ R) :
    blockDiag₃ D₁ D₂ D₃ * blockDiag₃ E₁ E₂ E₃ = blockDiag₃ (D₁ * E₁) (D₂ * E₂) (D₃ * E₃) := by
  rw [blockDiag₃_def, blockDiag₃_def, Matrix.fromBlocks3_mul]
  simp [blockDiag₃_def]

@[simp]
theorem blockDiag₃_one {n₁ n₂ n₃ : Type*} [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    [Zero R] [One R] :
    blockDiag₃ (1 : Matrix n₁ n₁ R) (1 : Matrix n₂ n₂ R) (1 : Matrix n₃ n₃ R) = 1 := by
  rw [blockDiag₃_def, Matrix.fromBlocks3_one]

@[simp]
theorem det_blockDiag₃ {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [CommRing R]
    (D₁ : Matrix n₁ n₁ R) (D₂ : Matrix n₂ n₂ R) (D₃ : Matrix n₃ n₃ R) :
    (blockDiag₃ D₁ D₂ D₃).det = D₁.det * D₂.det * D₃.det := by
  rw [blockDiag₃_def, Matrix.det_fromBlocks3_diagonal]

theorem isUnit_blockDiag₃_iff {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [CommRing R]
    (D₁ : Matrix n₁ n₁ R) (D₂ : Matrix n₂ n₂ R) (D₃ : Matrix n₃ n₃ R) :
    IsUnit (blockDiag₃ D₁ D₂ D₃) ↔ IsUnit D₁ ∧ IsUnit D₂ ∧ IsUnit D₃ := by
  rw [blockDiag₃_def, Matrix.isUnit_fromBlocks3_diagonal_iff]

/-- Positive definiteness of a $3 \times 3$ block-diagonal matrix `blockDiag₃ D₁ D₂ D₃` when each
diagonal block is positive definite. -/
theorem posDef_blockDiag₃ {n₁ n₂ n₃ : Type*} [Finite n₁] [Finite n₂] [Finite n₃]
    {D₁ : Matrix n₁ n₁ ℝ} {D₂ : Matrix n₂ n₂ ℝ} {D₃ : Matrix n₃ n₃ ℝ}
    (h₁ : D₁.PosDef) (h₂ : D₂.PosDef) (h₃ : D₃.PosDef) : (blockDiag₃ D₁ D₂ D₃).PosDef := by
  cases nonempty_fintype n₁; cases nonempty_fintype n₂; cases nonempty_fintype n₃; classical
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [blockDiag₃_def, isHermitian_fromBlocks3_iff]
    exact ⟨h₁.1, h₂.1, h₃.1, conjTranspose_zero, conjTranspose_zero, conjTranspose_zero⟩
  · rw [eq_vec3 v, blockDiag₃_def, Matrix.fromBlocks3_mulVec_vec3]
    simp only [star_trivial, zero_mulVec, add_zero, zero_add, Matrix.dotProduct_vec3]
    have hnn₁ := h₁.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inl ∘ Sum.inl)
    have hnn₂ := h₂.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inl ∘ Sum.inr)
    have hnn₃ := h₃.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
    simp only [star_trivial] at hnn₁ hnn₂ hnn₃
    rcases Function.ne_iff.mp hv with ⟨(i | j) | k, hidx⟩
    · have hp := h₁.dotProduct_mulVec_pos
        fun (h0 : v ∘ Sum.inl ∘ Sum.inl = 0) ↦ hidx (congr_fun h0 i)
      simp only [star_trivial] at hp; linarith
    · have hp := h₂.dotProduct_mulVec_pos
        fun (h0 : v ∘ Sum.inl ∘ Sum.inr = 0) ↦ hidx (congr_fun h0 j)
      simp only [star_trivial] at hp; linarith
    · have hp := h₃.dotProduct_mulVec_pos fun (h0 : v ∘ Sum.inr = 0) ↦ hidx (congr_fun h0 k)
      simp only [star_trivial] at hp; linarith

/-- Rectangular block permutation matrix $\Pi_{(23)}$ swapping the second and third blocks
between `(n₁ ⊕ n₃) ⊕ n₂` and `(n₁ ⊕ n₂) ⊕ n₃`. -/
def blockPerm₂₃ (R : Type*) [Zero R] [One R] (n₁ n₂ n₃ : Type*)
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₃) ⊕ n₂) R :=
  Matrix.fromBlocks3 1 0 0 0 0 1 0 1 0

theorem blockPerm₂₃_def (R : Type*) [Zero R] [One R] (n₁ n₂ n₃ : Type*)
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] :
    blockPerm₂₃ R n₁ n₂ n₃ = Matrix.fromBlocks3 1 0 0 0 0 1 0 1 0 := by
  rfl

@[simp]
theorem blockPerm₂₃_transpose (n₁ n₂ n₃ : Type*)
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Zero R] [One R] :
    (blockPerm₂₃ R n₁ n₂ n₃)ᵀ = blockPerm₂₃ R n₁ n₃ n₂ := by
  simp only [blockPerm₂₃_def, Matrix.fromBlocks3_transpose, transpose_one, transpose_zero]

@[simp]
theorem blockPerm₂₃_mul_swap (n₁ n₂ n₃ : Type*)
    [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [NonAssocSemiring R] :
    blockPerm₂₃ R n₁ n₂ n₃ * blockPerm₂₃ R n₁ n₃ n₂ = 1 := by
  rw [blockPerm₂₃_def, blockPerm₂₃_def, Matrix.fromBlocks3_mul]
  simp

theorem blockPerm₂₃_transpose_mul_self (n₁ n₂ n₃ : Type*)
    [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [NonAssocSemiring R] :
    (blockPerm₂₃ R n₁ n₂ n₃)ᵀ * blockPerm₂₃ R n₁ n₂ n₃ = 1 := by
  simp

theorem blockPerm₂₃_mul_transpose_self (n₁ n₂ n₃ : Type*)
    [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [NonAssocSemiring R] :
    blockPerm₂₃ R n₁ n₂ n₃ * (blockPerm₂₃ R n₁ n₂ n₃)ᵀ = 1 := by
  simp

end BlockThreeHelpers

section SharedRealLinearHelpers

theorem dotProduct_self_nonneg_real {n : Type*} [Fintype n] (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

theorem dotProduct_self_pos {n : Type*} [Fintype n] {v : n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  classical
  simpa using (Matrix.PosDef.one (n := n) (R := ℝ)).dotProduct_mulVec_pos hv

theorem dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (u v : n → ℝ) : u ⬝ᵥ (M *ᵥ v) = (M *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq]

theorem dotProduct_transpose_mulVec_comm {n m : Type*} [Fintype n] [Fintype m]
    (B : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) : x ⬝ᵥ (Bᵀ *ᵥ y) = y ⬝ᵥ (B *ᵥ x) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

theorem isSymm_inv {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) : M⁻¹.IsSymm := by
  change (M⁻¹)ᵀ = M⁻¹; rw [transpose_nonsing_inv, hM.eq]

theorem posSemidef_fromBlocks_diag {α β : Type*} [Finite α] [Finite β]
    {P : Matrix α α ℝ} {Q : Matrix β β ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (Matrix.fromBlocks P (0 : Matrix α β ℝ) 0 Q).PosSemidef := by
  cases nonempty_fintype α; cases nonempty_fintype β; classical
  let P₁ : Matrix α (α ⊕ β) ℝ := fromCols 1 0
  let P₂ : Matrix β (α ⊕ β) ℝ := fromCols 0 1
  convert (hP.conjTranspose_mul_mul_same P₁).add (hQ.conjTranspose_mul_mul_same P₂) using 1
  ext (i | i) (j | j) <;> simp [P₁, P₂, Matrix.mul_apply, Matrix.one_apply]

theorem posDef_smul_of_pos {n : Type*} [Finite n] {M : Matrix n n ℝ} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) : (c • M).PosDef := by
  cases nonempty_fintype n
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨hM.1.smul (IsSelfAdjoint.all c), fun x hx ↦ ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc (hM.2 hx)

theorem posSemidef_smul_of_nonneg {n : Type*} [Finite n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef := by
  cases nonempty_fintype n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨hM.1.smul (IsSelfAdjoint.all c), fun x ↦ ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (hM.2 x)

theorem hasFullRowRank_neg {m n : Type*} [Fintype n] {B : Matrix m n ℝ}
    (hB : B.HasFullRowRank) : (-B).HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
  intro y
  obtain ⟨x, hx⟩ := hB.surjective_mulVec (-y)
  refine ⟨x, ?_⟩
  change (-B) *ᵥ x = y
  rw [neg_mulVec, hx, neg_neg]

end SharedRealLinearHelpers

end Papers.arxiv_2605_14157
