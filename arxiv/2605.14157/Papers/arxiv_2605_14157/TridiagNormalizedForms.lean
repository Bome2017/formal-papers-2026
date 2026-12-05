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

public import Papers.arxiv_2605_14157.TridiagPrecondCubics

/-!
# Normalized Symmetrization and Block Decomposition for $(\mathcal{P}_D^t)^{-1}\mathcal{T}$

Congruence symmetrization and orthonormal block reduction for the diagonally preconditioned
block-tridiagonal operator $(\mathcal{P}_D^t)^{-1}\mathcal{T}$ of Susanne Bradley and Chen Greif
(`arXiv:2605.14157v2`, Section 5.2.1), verified under standard Lean axioms:

1. **Normalized symmetric tridiagonal form**: `diagSqrtPrecond` (`diagSqrtPrecond_def`),
   `normB₁` (`normB₁_def`), `normB₂` (`normB₂_def`), `normA₂` (`normA₂_def`),
   `normA₃` (`normA₃_def`), `normTridiag` (`normTridiag_def`), Schur identities
   `inv_cfcSqrt_schur_identity`, and similarity identity
   `diagSqrtPrecond_mul_inv_diagPrecond_mul_tridiag`.
2. **Orthonormal block-diagonal reduction**: `normTridiag_charpoly_of_decomp`, reducing
   `normTridiag` at $A_2 = 0$ into direct sums of $1 \times 1$ identity blocks, $2 \times 2$
   golden-ratio blocks, and $3 \times 3$ deformed-cubic blocks.

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`), Section 5.2.1
  (Theorems 11–13, `\label{thm:bounds_prec_c10}`, `\label{thm:bounds_triSC_prec}`, lines
  1893–1950).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix Polynomial
open scoped InnerProductSpace MatrixOrder

/-! ### 1. Normalized Symmetric Tridiagonal Form `normTridiag` -/

section NormalizedTridiagonal

variable {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
  [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]

/-- Square root $\mathrm{diag}(A_1^{1/2}, S_{t,1}^{1/2}, S_{t,2}^{1/2})$ of the block-diagonal
preconditioner $\mathcal{P}_D^t$. -/
noncomputable def diagSqrtPrecond (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (A₃ : Matrix n₃ n₃ ℝ) (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ :=
  blockDiag₃ (CFC.sqrt A₁) (CFC.sqrt (tridiagSchur₁ A₁ A₂ B₁))
    (CFC.sqrt (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂))

theorem diagSqrtPrecond_def (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    diagSqrtPrecond A₁ A₂ A₃ B₁ B₂ = blockDiag₃ (CFC.sqrt A₁)
      (CFC.sqrt (tridiagSchur₁ A₁ A₂ B₁)) (CFC.sqrt (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂)) := by
  rfl

/-- Normalized coupling block $\widetilde{B}_1 = S_{t,1}^{-1/2} B_1 A_1^{-1/2}$. -/
noncomputable def normB₁ (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) : Matrix n₂ n₁ ℝ :=
  (CFC.sqrt (tridiagSchur₁ A₁ A₂ B₁))⁻¹ * B₁ * (CFC.sqrt A₁)⁻¹

theorem normB₁_def (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (B₁ : Matrix n₂ n₁ ℝ) :
    normB₁ A₁ A₂ B₁ = (CFC.sqrt (tridiagSchur₁ A₁ A₂ B₁))⁻¹ * B₁ * (CFC.sqrt A₁)⁻¹ := by
  rfl

/-- Normalized coupling block $\widetilde{B}_2 = S_{t,2}^{-1/2} B_2 S_{t,1}^{-1/2}$. -/
noncomputable def normB₂ (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (A₃ : Matrix n₃ n₃ ℝ) (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) : Matrix n₃ n₂ ℝ :=
  (CFC.sqrt (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂))⁻¹ * B₂ *
    (CFC.sqrt (tridiagSchur₁ A₁ A₂ B₁))⁻¹

theorem normB₂_def (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    normB₂ A₁ A₂ A₃ B₁ B₂ = (CFC.sqrt (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂))⁻¹ * B₂ *
      (CFC.sqrt (tridiagSchur₁ A₁ A₂ B₁))⁻¹ := by
  rfl

/-- Normalized middle diagonal block $\widetilde{A}_2 = S_{t,1}^{-1/2} A_2 S_{t,1}^{-1/2}$. -/
noncomputable def normA₂ (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) : Matrix n₂ n₂ ℝ :=
  (CFC.sqrt (tridiagSchur₁ A₁ A₂ B₁))⁻¹ * A₂ * (CFC.sqrt (tridiagSchur₁ A₁ A₂ B₁))⁻¹

theorem normA₂_def (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (B₁ : Matrix n₂ n₁ ℝ) :
    normA₂ A₁ A₂ B₁ = (CFC.sqrt (tridiagSchur₁ A₁ A₂ B₁))⁻¹ * A₂ *
      (CFC.sqrt (tridiagSchur₁ A₁ A₂ B₁))⁻¹ := by
  rfl

/-- Normalized lower diagonal block $\widetilde{A}_3 = S_{t,2}^{-1/2} A_3 S_{t,2}^{-1/2}$. -/
noncomputable def normA₃ (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (A₃ : Matrix n₃ n₃ ℝ) (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) : Matrix n₃ n₃ ℝ :=
  (CFC.sqrt (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂))⁻¹ * A₃ *
    (CFC.sqrt (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂))⁻¹

theorem normA₃_def (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    normA₃ A₁ A₂ A₃ B₁ B₂ = (CFC.sqrt (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂))⁻¹ * A₃ *
      (CFC.sqrt (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂))⁻¹ := by
  rfl

/-- Symmetric normalized tridiagonal operator $(\mathcal{P}_D^t)^{-1/2}\mathcal{T}
(\mathcal{P}_D^t)^{-1/2}$. -/
noncomputable def normTridiag (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (A₃ : Matrix n₃ n₃ ℝ) (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ :=
  Matrix.fromBlocks3 1 (normB₁ A₁ A₂ B₁)ᵀ 0
    (normB₁ A₁ A₂ B₁) (-(normA₂ A₁ A₂ B₁)) (normB₂ A₁ A₂ A₃ B₁ B₂)ᵀ
    0 (normB₂ A₁ A₂ A₃ B₁ B₂) (normA₃ A₁ A₂ A₃ B₁ B₂)

theorem normTridiag_def (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    normTridiag A₁ A₂ A₃ B₁ B₂ = Matrix.fromBlocks3 1 (normB₁ A₁ A₂ B₁)ᵀ 0
      (normB₁ A₁ A₂ B₁) (-(normA₂ A₁ A₂ B₁)) (normB₂ A₁ A₂ A₃ B₁ B₂)ᵀ
      0 (normB₂ A₁ A₂ A₃ B₁ B₂) (normA₃ A₁ A₂ A₃ B₁ B₂) := by
  rfl

theorem posSemidef_inv_cfcSqrt_conj {n : Type*} [Fintype n] [DecidableEq n]
    {A S : Matrix n n ℝ} (hA : A.PosSemidef) :
    ((CFC.sqrt S)⁻¹ * A * (CFC.sqrt S)⁻¹).PosSemidef := by
  have hsym : ((CFC.sqrt S)⁻¹)ᴴ = (CFC.sqrt S)⁻¹ :=
    (isSymm_inv (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).1).eq
  nth_rw 1 [← hsym]; exact hA.conjTranspose_mul_mul_same _

theorem inv_cfcSqrt_schur_identity {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {P₁ : Matrix n n ℝ} {A₂ : Matrix m m ℝ}
    {B : Matrix m n ℝ} (hP₁ : P₁.PosDef) (hS : (A₂ + B * P₁⁻¹ * Bᵀ).PosDef) :
    let R₁ := (CFC.sqrt P₁)⁻¹
    let R₂ := (CFC.sqrt (A₂ + B * P₁⁻¹ * Bᵀ))⁻¹
    R₂ * A₂ * R₂ + (R₂ * B * R₁) * (R₂ * B * R₁)ᵀ = 1 := by
  intro R₁ R₂
  have hR₁ : R₁ = hP₁.invSqrt := hP₁.invSqrt_def.symm
  have hR₂ : R₂ = hS.invSqrt := hS.invSqrt_def.symm
  have hBt : (R₂ * B * R₁)ᵀ = R₁ * Bᵀ * R₂ := by
    rw [transpose_mul, transpose_mul, hR₁, hR₂, hP₁.isSymm_invSqrt.eq,
      hS.isSymm_invSqrt.eq, ← Matrix.mul_assoc]
  calc R₂ * A₂ * R₂ + (R₂ * B * R₁) * (R₂ * B * R₁)ᵀ
      = R₂ * A₂ * R₂ + R₂ * B * (R₁ * R₁) * Bᵀ * R₂ := by
        rw [hBt]; simp only [Matrix.mul_assoc]
    _ = R₂ * (A₂ + B * P₁⁻¹ * Bᵀ) * R₂ := by
        rw [hR₁, hP₁.invSqrt_mul_invSqrt]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hR₂]; exact hS.invSqrt_mul_self_mul_invSqrt

theorem isUnit_diagSqrtPrecond {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    {A₃ : Matrix n₃ n₃ ℝ} {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₂ ℝ} (hA₁ : A₁.PosDef)
    (hS₁ : (tridiagSchur₁ A₁ A₂ B₁).PosDef)
    (hS₂ : (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂).PosDef) :
    IsUnit (diagSqrtPrecond A₁ A₂ A₃ B₁ B₂) := by
  rw [diagSqrtPrecond_def, isUnit_blockDiag₃_iff]
  exact ⟨isUnit_iff_exists_inv.mpr ⟨hA₁.invSqrt, hA₁.sqrt_mul_invSqrt⟩,
    isUnit_iff_exists_inv.mpr ⟨hS₁.invSqrt, hS₁.sqrt_mul_invSqrt⟩,
    isUnit_iff_exists_inv.mpr ⟨hS₂.invSqrt, hS₂.sqrt_mul_invSqrt⟩⟩

theorem isHermitian_normTridiag {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    {A₃ : Matrix n₃ n₃ ℝ} (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ)
    (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef) :
    (normTridiag A₁ A₂ A₃ B₁ B₂).IsHermitian := by
  rw [normTridiag_def, isHermitian_fromBlocks3_iff]
  refine ⟨isHermitian_one, (posSemidef_inv_cfcSqrt_conj hA₂).1.neg,
    (posSemidef_inv_cfcSqrt_conj hA₃).1, ?_, conjTranspose_zero, ?_⟩ <;> rfl

/-- Similarity between the preconditioned operator $(\mathcal{P}_D^t)^{-1}\mathcal{T}$ and the
symmetric normalized operator `normTridiag`. -/
theorem diagSqrtPrecond_mul_inv_diagPrecond_mul_tridiag {A₁ : Matrix n₁ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ} {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₂ ℝ}
    (hA₁ : A₁.PosDef) (hS₁ : (tridiagSchur₁ A₁ A₂ B₁).PosDef)
    (hS₂ : (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂).PosDef) :
    diagSqrtPrecond A₁ A₂ A₃ B₁ B₂ *
        ((tridiagDiagPrecond A₁ A₂ A₃ B₁ B₂)⁻¹ * tridiagMatrix A₁ A₂ A₃ B₁ B₂) =
      normTridiag A₁ A₂ A₃ B₁ B₂ * diagSqrtPrecond A₁ A₂ A₃ B₁ B₂ := by
  let S₁ := tridiagSchur₁ A₁ A₂ B₁
  let S₂ := tridiagSchur₂ A₁ A₂ A₃ B₁ B₂
  let R₁ := hA₁.invSqrt
  let R₂ := hS₁.invSqrt
  let R₃ := hS₂.invSqrt
  let R_D : Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ := blockDiag₃ R₁ R₂ R₃
  have hSR : diagSqrtPrecond A₁ A₂ A₃ B₁ B₂ * R_D = 1 := by
    rw [diagSqrtPrecond_def, blockDiag₃_mul, hA₁.sqrt_mul_invSqrt, hS₁.sqrt_mul_invSqrt,
      hS₂.sqrt_mul_invSqrt, blockDiag₃_one]
  have hRR : R_D * R_D = (tridiagDiagPrecond A₁ A₂ A₃ B₁ B₂)⁻¹ := by
    have _ := hA₁.isUnit.invertible
    have _ := hS₁.isUnit.invertible
    have _ := hS₂.isUnit.invertible
    refine (inv_eq_right_inv ?_).symm
    calc tridiagDiagPrecond A₁ A₂ A₃ B₁ B₂ * (R_D * R_D)
        = blockDiag₃ (A₁ * (R₁ * R₁)) (S₁ * (R₂ * R₂)) (S₂ * (R₃ * R₃)) := by
          rw [tridiagDiagPrecond_def, blockDiag₃_mul, blockDiag₃_mul]
      _ = 1 := by
          rw [hA₁.invSqrt_mul_invSqrt, hS₁.invSqrt_mul_invSqrt, hS₂.invSqrt_mul_invSqrt,
            mul_inv_of_invertible, mul_inv_of_invertible, mul_inv_of_invertible, blockDiag₃_one]
  have hRTR : R_D * tridiagMatrix A₁ A₂ A₃ B₁ B₂ * R_D = normTridiag A₁ A₂ A₃ B₁ B₂ := by
    have hB1 : normB₁ A₁ A₂ B₁ = R₂ * B₁ * R₁ := by
      rw [normB₁_def, ← hS₁.invSqrt_def, ← hA₁.invSqrt_def]
    have hB2 : normB₂ A₁ A₂ A₃ B₁ B₂ = R₃ * B₂ * R₂ := by
      rw [normB₂_def, ← hS₂.invSqrt_def, ← hS₁.invSqrt_def]
    have hA2 : normA₂ A₁ A₂ B₁ = R₂ * A₂ * R₂ := by rw [normA₂_def, ← hS₁.invSqrt_def]
    have hA3 : normA₃ A₁ A₂ A₃ B₁ B₂ = R₃ * A₃ * R₃ := by rw [normA₃_def, ← hS₂.invSqrt_def]
    have hB1t : (normB₁ A₁ A₂ B₁)ᵀ = R₁ * B₁ᵀ * R₂ := by
      rw [hB1, transpose_mul, transpose_mul, hA₁.isSymm_invSqrt.eq, hS₁.isSymm_invSqrt.eq,
        ← Matrix.mul_assoc]
    have hB2t : (normB₂ A₁ A₂ A₃ B₁ B₂)ᵀ = R₂ * B₂ᵀ * R₃ := by
      rw [hB2, transpose_mul, transpose_mul, hS₁.isSymm_invSqrt.eq, hS₂.isSymm_invSqrt.eq,
        ← Matrix.mul_assoc]
    dsimp only [R_D]
    rw [tridiagMatrix_def, normTridiag_def, blockDiag₃_def]
    simp only [Matrix.fromBlocks3_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_neg, Matrix.neg_mul, neg_zero]
    rw [Matrix.fromBlocks3_ext_iff]
    refine ⟨hA₁.invSqrt_mul_self_mul_invSqrt, hB1t.symm, rfl, hB1.symm, congrArg (-·) hA2.symm,
      hB2t.symm, rfl, hB2.symm, hA3.symm⟩
  have hRS : R_D * diagSqrtPrecond A₁ A₂ A₃ B₁ B₂ = 1 := mul_eq_one_comm.mpr hSR
  calc diagSqrtPrecond A₁ A₂ A₃ B₁ B₂ *
          ((tridiagDiagPrecond A₁ A₂ A₃ B₁ B₂)⁻¹ * tridiagMatrix A₁ A₂ A₃ B₁ B₂)
      = diagSqrtPrecond A₁ A₂ A₃ B₁ B₂ * ((R_D * R_D) * tridiagMatrix A₁ A₂ A₃ B₁ B₂) := by
        rw [← hRR]
    _ = (diagSqrtPrecond A₁ A₂ A₃ B₁ B₂ * R_D) *
          (R_D * tridiagMatrix A₁ A₂ A₃ B₁ B₂ * 1) := by
        simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = normTridiag A₁ A₂ A₃ B₁ B₂ * diagSqrtPrecond A₁ A₂ A₃ B₁ B₂ := by
        rw [← hRS, hSR, Matrix.one_mul, ← Matrix.mul_assoc, hRTR]

end NormalizedTridiagonal

/-! ### 2. Orthonormal Block-Diagonal Reduction for $A_2 = 0$ -/

section OrthonormalReduction

private def blockDiagFamily {α β : Type*} [DecidableEq α] (B : α → Matrix β β ℝ) :
    Matrix (α × β) (α × β) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0

private lemma charpoly_blockDiagFin {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (B : Fin n → Matrix β β ℝ) : (blockDiagFamily B).charpoly = ∏ i : Fin n, (B i).charpoly := by
  induction n with
  | zero => rw [Fintype.prod_empty, Matrix.charpoly, Matrix.det_isEmpty]
  | succ m ih =>
    let e : (Fin (m + 1) × β) ≃ β ⊕ (Fin m × β) :=
      { toFun := fun ⟨i, b⟩ ↦ Fin.cases (Sum.inl b) (fun k ↦ Sum.inr (k, b)) i
        invFun := Sum.elim (fun b ↦ (0, b)) (fun ⟨k, b⟩ ↦ (k.succ, b))
        left_inv := fun ⟨i, b⟩ ↦ Fin.cases (by simp) (by simp) i
        right_inv := fun x ↦ by rcases x with b | ⟨k, b⟩ <;> simp }
    have hreidx : Matrix.reindex e e (blockDiagFamily B) =
        Matrix.fromBlocks (B 0) 0 0 (blockDiagFamily (fun k ↦ B k.succ)) := by
      ext (b | ⟨k, b⟩) (b' | ⟨k', b'⟩) <;>
        simp [e, blockDiagFamily, Fin.succ_ne_zero, Fin.succ_inj, eq_comm]
    rw [← Matrix.charpoly_reindex e, hreidx, Matrix.charpoly_fromBlocks_zero₁₂,
      ih (fun k ↦ B k.succ), Fin.prod_univ_succ]

private lemma charpoly_blockDiagFamily {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (B : α → Matrix β β ℝ) :
    (blockDiagFamily B).charpoly = ∏ i : α, (B i).charpoly := by
  obtain ⟨e⟩ := Fintype.truncEquivFin α
  let ep : (α × β) ≃ (Fin (Fintype.card α) × β) := e.prodCongr (Equiv.refl β)
  have hreidx : Matrix.reindex ep ep (blockDiagFamily B) =
      blockDiagFamily (fun k ↦ B (e.symm k)) := by
    ext ⟨i, b⟩ ⟨j, b'⟩; simp [ep, blockDiagFamily]
  rw [← Matrix.charpoly_reindex ep, hreidx, charpoly_blockDiagFin]
  exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl

private lemma charpoly_eq_charpoly_conj_of_orth {ν ι : Type*} [Fintype ν] [Fintype ι]
    [DecidableEq ν] [DecidableEq ι] {M : Matrix ν ν ℝ} {S : Matrix ν ι ℝ}
    (hcard : Fintype.card ι = Fintype.card ν) (hSS : Sᵀ * S = 1) :
    M.charpoly = (Sᵀ * M * S).charpoly := by
  let e : ι ≃ ν := Fintype.equivOfCardEq hcard
  let Q : Matrix ν ν ℝ := S.submatrix (Equiv.refl ν) e.symm
  have hQQ : Qᵀ * Q = 1 := by
    change Sᵀ.submatrix e.symm (Equiv.refl ν) * S.submatrix (Equiv.refl ν) e.symm = 1
    rw [Matrix.submatrix_mul_equiv Sᵀ S e.symm (Equiv.refl ν) e.symm, hSS,
      Matrix.submatrix_one _ e.symm.injective]
  have hQunit : IsUnit Q := isUnit_iff_exists_inv'.mpr ⟨Qᵀ, hQQ⟩
  have hQQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mpr hQQ
  have hconj : M * Q = Q * (Qᵀ * M * Q) := by
    calc M * Q = (Q * Qᵀ) * M * Q := by rw [hQQ', Matrix.one_mul]
      _ = Q * (Qᵀ * M * Q) := by simp only [Matrix.mul_assoc]
  have hchar : M.charpoly = (Qᵀ * M * Q).charpoly :=
    Matrix.charpoly_eq_of_mul_eq_mul ((isUnit_iff_isUnit_det Q).mp hQunit).ne_zero hconj
  have hreidx : Matrix.reindex e e (Sᵀ * M * S) = Qᵀ * M * Q := by
    change (Sᵀ * M * S).submatrix e.symm e.symm =
      Sᵀ.submatrix e.symm (Equiv.refl ν) * M.submatrix (Equiv.refl ν) (Equiv.refl ν) *
        S.submatrix (Equiv.refl ν) e.symm
    rw [Matrix.submatrix_mul_equiv Sᵀ M e.symm (Equiv.refl ν) (Equiv.refl ν),
      Matrix.submatrix_mul_equiv (Sᵀ * M) S e.symm (Equiv.refl ν) e.symm]
  rw [hchar, ← hreidx, Matrix.charpoly_reindex]

private lemma charpoly_goldenBlock :
    (Matrix.of ![![(1 : ℝ), 1], ![1, 0]]).charpoly = X ^ 2 - X - 1 := by
  apply Polynomial.funext; intro x
  rw [Matrix.eval_charpoly, Matrix.det_fin_two]
  simp only [Matrix.scalar_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, diagonal_apply, eval_sub, eval_pow, eval_X, eval_one]
  norm_num; ring

private lemma charpoly_cubicBlock {μ : ℝ} (hμ : 0 ≤ μ) :
    (Matrix.of ![![(1 : ℝ), 1, 0], ![1, 0, Real.sqrt μ],
      ![0, Real.sqrt μ, 1 - μ]]).charpoly = tridiagPrecondCubic μ := by
  apply Polynomial.funext; intro x
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  simp only [Matrix.scalar_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, diagonal_apply, eval_tridiagPrecondCubic]
  norm_num; linear_combination (1 - x) * Real.sq_sqrt hμ

theorem finrank_range_mulVecLin {m n : Type*} [Finite m] [Fintype n] (B : Matrix m n ℝ) :
    Module.finrank ℝ (LinearMap.range B.mulVecLin) = B.rank := by
  classical
  cases nonempty_fintype m
  rw [Matrix.rank_eq_finrank_range_toLin B (Pi.basisFun ℝ m) (Pi.basisFun ℝ n),
    Matrix.toLin_eq_toLin']
  rfl

theorem exists_orthonormal_ker_basis {m n : Type*} [Fintype n] (B : Matrix m n ℝ) :
    ∃ e : Fin (Module.finrank ℝ (LinearMap.ker B.mulVecLin)) → (n → ℝ),
      (∀ a, B *ᵥ e a = 0) ∧ (∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) := by
  classical
  let K : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.ker B.toEuclideanLin
  let eLP : EuclideanSpace ℝ n ≃ₗ[ℝ] (n → ℝ) := WithLp.linearEquiv 2 ℝ (n → ℝ)
  have hker_eq : K.map eLP.toLinearMap = LinearMap.ker B.mulVecLin := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe, eLP, K]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact congr_arg WithLp.ofLp hy
    · intro hx; exact ⟨eLP.symm x, WithLp.ofLp_injective 2 (by simpa [eLP] using hx), rfl⟩
  have hdim : Module.finrank ℝ (LinearMap.ker B.mulVecLin) = Module.finrank ℝ K := by
    rw [← hker_eq, LinearEquiv.finrank_map_eq]
  let b := stdOrthonormalBasis ℝ K
  refine ⟨fun a ↦ (b (Fin.cast hdim a)).1.ofLp, fun a ↦ ?_, fun a c ↦ ?_⟩
  · have hmem : (b (Fin.cast hdim a)).1 ∈ K := (b (Fin.cast hdim a)).2
    rw [LinearMap.mem_ker] at hmem; exact congr_arg WithLp.ofLp hmem
  · have hite := (orthonormal_iff_ite.mp b.orthonormal) (Fin.cast hdim a) (Fin.cast hdim c)
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at hite
    simp only [star_trivial, Fin.cast_inj] at hite
    rw [dotProduct_comm]; exact hite

/-- Characteristic-polynomial decomposition of a normalized $A_2 = 0$ tridiagonal block matrix
under orthonormal kernel/singular-vector decompositions of `B₁t`, `B₂t`, and `A₃t`. -/
theorem normTridiag_charpoly_of_decomp
    {n₁ n₂ n₃ ι₁ ι₀ ι₂ ιp : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    [Fintype ι₁] [Fintype ι₀] [Fintype ι₂] [Fintype ιp]
    [DecidableEq ι₁] [DecidableEq ι₀] [DecidableEq ι₂] [DecidableEq ιp]
    (B₁t : Matrix n₂ n₁ ℝ) (B₂t : Matrix n₃ n₂ ℝ) (A₃t : Matrix n₃ n₃ ℝ)
    (hB₁t_mul : B₁t * B₁tᵀ = 1)
    (e₁ : ι₁ → n₁ → ℝ) (he₁_ker : ∀ a, B₁t *ᵥ e₁ a = 0)
    (he₁_orth : ∀ a a', e₁ a ⬝ᵥ e₁ a' = if a = a' then 1 else 0)
    (u₀ : ι₀ → n₃ → ℝ) (hu₀_ker : ∀ i, B₂tᵀ *ᵥ u₀ i = 0) (hu₀_A : ∀ i, A₃t *ᵥ u₀ i = u₀ i)
    (hu₀_orth : ∀ i i', u₀ i ⬝ᵥ u₀ i' = if i = i' then 1 else 0)
    (e₂ : ι₂ → n₂ → ℝ) (he₂_ker : ∀ b, B₂t *ᵥ e₂ b = 0)
    (he₂_orth : ∀ b b', e₂ b ⬝ᵥ e₂ b' = if b = b' then 1 else 0)
    (v₀ : ιp → n₂ → ℝ) (u₃ : ιp → n₃ → ℝ) (μ : ιp → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hv₀_orth : ∀ i i', v₀ i ⬝ᵥ v₀ i' = if i = i' then 1 else 0)
    (hu₃_orth : ∀ i i', u₃ i ⬝ᵥ u₃ i' = if i = i' then 1 else 0)
    (hu₀₃ : ∀ i j, u₀ i ⬝ᵥ u₃ j = 0) (he₂v₀ : ∀ b i, e₂ b ⬝ᵥ v₀ i = 0)
    (hB₂t_v₀ : ∀ i, B₂t *ᵥ v₀ i = Real.sqrt (μ i) • u₃ i)
    (hB₂t_T_u₃ : ∀ i, B₂tᵀ *ᵥ u₃ i = Real.sqrt (μ i) • v₀ i)
    (hA₃t_u₃ : ∀ i, A₃t *ᵥ u₃ i = (1 - μ i) • u₃ i)
    (hcard : Fintype.card ι₁ + Fintype.card ι₀ + 2 * Fintype.card ι₂ + 3 * Fintype.card ιp =
      Fintype.card n₁ + Fintype.card n₂ + Fintype.card n₃) :
    (Matrix.fromBlocks3 1 B₁tᵀ 0 B₁t 0 B₂tᵀ 0 B₂t A₃t).charpoly =
      (X - 1) ^ (Fintype.card ι₁ + Fintype.card ι₀) *
        (X ^ 2 - X - 1) ^ Fintype.card ι₂ * ∏ i : ιp, tridiagPrecondCubic (μ i) := by
  have he₁B₁ : ∀ (a : ι₁) (w : n₂ → ℝ), e₁ a ⬝ᵥ (B₁tᵀ *ᵥ w) = 0 := fun a w ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, he₁_ker a, zero_dotProduct]
  have hB₁_dot : ∀ w w' : n₂ → ℝ, (B₁tᵀ *ᵥ w) ⬝ᵥ (B₁tᵀ *ᵥ w') = w ⬝ᵥ w' := fun w w' ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, hB₁t_mul,
      one_mulVec]
  let φ : ((ι₁ ⊕ ι₀) ⊕ (ι₂ × Fin 2) ⊕ (ιp × Fin 3)) → ((n₁ ⊕ n₂) ⊕ n₃ → ℝ) :=
    Sum.elim (Sum.elim (fun a ↦ Matrix.vec3 (e₁ a) 0 0) (fun i ↦ Matrix.vec3 0 0 (u₀ i)))
      (Sum.elim
        (fun p ↦ if p.2 = 0 then Matrix.vec3 (B₁tᵀ *ᵥ e₂ p.1) 0 0
          else Matrix.vec3 0 (e₂ p.1) 0)
        (fun p ↦ if p.2 = 0 then Matrix.vec3 (B₁tᵀ *ᵥ v₀ p.1) 0 0
          else if p.2 = 1 then Matrix.vec3 0 (v₀ p.1) 0 else Matrix.vec3 0 0 (u₃ p.1)))
  have hφ₁ : ∀ a, φ (Sum.inl (Sum.inl a)) = Matrix.vec3 (e₁ a) 0 0 := fun _ ↦ rfl
  have hφ₀ : ∀ i, φ (Sum.inl (Sum.inr i)) = Matrix.vec3 0 0 (u₀ i) := fun _ ↦ rfl
  have hφ₂₀ : ∀ b, φ (Sum.inr (Sum.inl (b, 0))) = Matrix.vec3 (B₁tᵀ *ᵥ e₂ b) 0 0 := fun _ ↦ rfl
  have hφ₂₁ : ∀ b, φ (Sum.inr (Sum.inl (b, 1))) = Matrix.vec3 0 (e₂ b) 0 := fun _ ↦ rfl
  have hφp₀ : ∀ i, φ (Sum.inr (Sum.inr (i, 0))) = Matrix.vec3 (B₁tᵀ *ᵥ v₀ i) 0 0 := fun _ ↦ rfl
  have hφp₁ : ∀ i, φ (Sum.inr (Sum.inr (i, 1))) = Matrix.vec3 0 (v₀ i) 0 := fun _ ↦ rfl
  have hφp₂ : ∀ i, φ (Sum.inr (Sum.inr (i, 2))) = Matrix.vec3 0 0 (u₃ i) := fun _ ↦ rfl
  have hφ_ortho : ∀ x y : (ι₁ ⊕ ι₀) ⊕ (ι₂ × Fin 2) ⊕ (ιp × Fin 3),
      φ x ⬝ᵥ φ y = if x = y then 1 else 0 := by
    intro x y
    rcases x with (a | i) | (⟨b, k⟩ | ⟨i, k⟩) <;> rcases y with (a' | i') | (⟨b', k'⟩ | ⟨i', k'⟩)
    · by_cases h : a = a'
      · subst h; simp [hφ₁, Matrix.dotProduct_vec3, he₁_orth]
      · simp [hφ₁, Matrix.dotProduct_vec3, he₁_orth, h]
    · simp [hφ₁, hφ₀, Matrix.dotProduct_vec3]
    · fin_cases k'
      · simp [hφ₁, hφ₂₀, Matrix.dotProduct_vec3, he₁B₁]
      · simp [hφ₁, hφ₂₁, Matrix.dotProduct_vec3]
    · fin_cases k'
      · simp [hφ₁, hφp₀, Matrix.dotProduct_vec3, he₁B₁]
      · simp [hφ₁, hφp₁, Matrix.dotProduct_vec3]
      · simp [hφ₁, hφp₂, Matrix.dotProduct_vec3]
    · simp [hφ₀, hφ₁, Matrix.dotProduct_vec3]
    · by_cases h : i = i'
      · subst h; simp [hφ₀, Matrix.dotProduct_vec3, hu₀_orth]
      · simp [hφ₀, Matrix.dotProduct_vec3, hu₀_orth, h]
    · fin_cases k'
      · simp [hφ₀, hφ₂₀, Matrix.dotProduct_vec3]
      · simp [hφ₀, hφ₂₁, Matrix.dotProduct_vec3]
    · fin_cases k'
      · simp [hφ₀, hφp₀, Matrix.dotProduct_vec3]
      · simp [hφ₀, hφp₁, Matrix.dotProduct_vec3]
      · simp [hφ₀, hφp₂, Matrix.dotProduct_vec3, hu₀₃]
    · fin_cases k
      · simp [hφ₂₀, hφ₁, Matrix.dotProduct_vec3, dotProduct_comm, he₁B₁]
      · simp [hφ₂₁, hφ₁, Matrix.dotProduct_vec3]
    · fin_cases k
      · simp [hφ₂₀, hφ₀, Matrix.dotProduct_vec3]
      · simp [hφ₂₁, hφ₀, Matrix.dotProduct_vec3]
    · fin_cases k <;> fin_cases k'
      · by_cases h : b = b' <;> simp [hφ₂₀, Matrix.dotProduct_vec3, hB₁_dot, he₂_orth, h]
      · simp [hφ₂₀, hφ₂₁, Matrix.dotProduct_vec3]
      · simp [hφ₂₁, hφ₂₀, Matrix.dotProduct_vec3]
      · by_cases h : b = b' <;> simp [hφ₂₁, Matrix.dotProduct_vec3, he₂_orth, h]
    · fin_cases k <;> fin_cases k'
      · simp [hφ₂₀, hφp₀, Matrix.dotProduct_vec3, hB₁_dot, he₂v₀]
      · simp [hφ₂₀, hφp₁, Matrix.dotProduct_vec3]
      · simp [hφ₂₀, hφp₂, Matrix.dotProduct_vec3]
      · simp [hφ₂₁, hφp₀, Matrix.dotProduct_vec3]
      · simp [hφ₂₁, hφp₁, Matrix.dotProduct_vec3, he₂v₀]
      · simp [hφ₂₁, hφp₂, Matrix.dotProduct_vec3]
    · fin_cases k
      · simp [hφp₀, hφ₁, Matrix.dotProduct_vec3, dotProduct_comm, he₁B₁]
      · simp [hφp₁, hφ₁, Matrix.dotProduct_vec3]
      · simp [hφp₂, hφ₁, Matrix.dotProduct_vec3]
    · fin_cases k
      · simp [hφp₀, hφ₀, Matrix.dotProduct_vec3]
      · simp [hφp₁, hφ₀, Matrix.dotProduct_vec3]
      · simp [hφp₂, hφ₀, Matrix.dotProduct_vec3, dotProduct_comm, hu₀₃]
    · fin_cases k <;> fin_cases k'
      · simp [hφp₀, hφ₂₀, Matrix.dotProduct_vec3, hB₁_dot, dotProduct_comm, he₂v₀]
      · simp [hφp₀, hφ₂₁, Matrix.dotProduct_vec3]
      · simp [hφp₁, hφ₂₀, Matrix.dotProduct_vec3]
      · simp [hφp₁, hφ₂₁, Matrix.dotProduct_vec3, dotProduct_comm, he₂v₀]
      · simp [hφp₂, hφ₂₀, Matrix.dotProduct_vec3]
      · simp [hφp₂, hφ₂₁, Matrix.dotProduct_vec3]
    · fin_cases k <;> fin_cases k'
      · by_cases h : i = i' <;> simp [hφp₀, Matrix.dotProduct_vec3, hB₁_dot, hv₀_orth, h]
      · simp [hφp₀, hφp₁, Matrix.dotProduct_vec3]
      · simp [hφp₀, hφp₂, Matrix.dotProduct_vec3]
      · simp [hφp₁, hφp₀, Matrix.dotProduct_vec3]
      · by_cases h : i = i' <;> simp [hφp₁, Matrix.dotProduct_vec3, hv₀_orth, h]
      · simp [hφp₁, hφp₂, Matrix.dotProduct_vec3]
      · simp [hφp₂, hφp₀, Matrix.dotProduct_vec3]
      · simp [hφp₂, hφp₁, Matrix.dotProduct_vec3]
      · by_cases h : i = i' <;> simp [hφp₂, Matrix.dotProduct_vec3, hu₃_orth, h]
  let M : Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ :=
    Matrix.fromBlocks3 1 B₁tᵀ 0 B₁t 0 B₂tᵀ 0 B₂t A₃t
  let S : Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((ι₁ ⊕ ι₀) ⊕ (ι₂ × Fin 2) ⊕ (ιp × Fin 3)) ℝ :=
    Matrix.of fun r x ↦ φ x r
  have hSS : Sᵀ * S = 1 := by ext x y; exact hφ_ortho x y
  have hcard_eq : Fintype.card ((ι₁ ⊕ ι₀) ⊕ (ι₂ × Fin 2) ⊕ (ιp × Fin 3)) =
      Fintype.card ((n₁ ⊕ n₂) ⊕ n₃) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  let Bmid : Matrix (ι₂ × Fin 2) (ι₂ × Fin 2) ℝ :=
    blockDiagFamily fun _ : ι₂ ↦ Matrix.of ![![(1 : ℝ), 1], ![1, 0]]
  let Bcub : Matrix (ιp × Fin 3) (ιp × Fin 3) ℝ :=
    blockDiagFamily fun i : ιp ↦
      Matrix.of ![![(1 : ℝ), 1, 0], ![1, 0, Real.sqrt (μ i)], ![0, Real.sqrt (μ i), 1 - μ i]]
  let Bfull : Matrix ((ι₁ ⊕ ι₀) ⊕ (ι₂ × Fin 2) ⊕ (ιp × Fin 3))
      ((ι₁ ⊕ ι₀) ⊕ (ι₂ × Fin 2) ⊕ (ιp × Fin 3)) ℝ :=
    fromBlocks 1 0 0 (fromBlocks Bmid 0 0 Bcub)
  have hMφ₁ : ∀ a, M *ᵥ φ (Sum.inl (Sum.inl a)) = φ (Sum.inl (Sum.inl a)) := fun a ↦ by
    rw [hφ₁]; simp [M, Matrix.fromBlocks3_mulVec_vec3, he₁_ker]
  have hMφ₀ : ∀ i, M *ᵥ φ (Sum.inl (Sum.inr i)) = φ (Sum.inl (Sum.inr i)) := fun i ↦ by
    rw [hφ₀]; simp [M, Matrix.fromBlocks3_mulVec_vec3, hu₀_ker, hu₀_A]
  have hMφ₂₀ : ∀ b, M *ᵥ φ (Sum.inr (Sum.inl (b, 0))) =
      φ (Sum.inr (Sum.inl (b, 0))) + φ (Sum.inr (Sum.inl (b, 1))) := fun b ↦ by
    rw [hφ₂₀, hφ₂₁]
    simp [M, Matrix.fromBlocks3_mulVec_vec3, mulVec_mulVec, hB₁t_mul]
  have hMφ₂₁ : ∀ b, M *ᵥ φ (Sum.inr (Sum.inl (b, 1))) = φ (Sum.inr (Sum.inl (b, 0))) := fun b ↦ by
    rw [hφ₂₁, hφ₂₀]; simp [M, Matrix.fromBlocks3_mulVec_vec3, he₂_ker]
  have hMφp₀ : ∀ i, M *ᵥ φ (Sum.inr (Sum.inr (i, 0))) =
      φ (Sum.inr (Sum.inr (i, 0))) + φ (Sum.inr (Sum.inr (i, 1))) := fun i ↦ by
    rw [hφp₀, hφp₁]
    simp [M, Matrix.fromBlocks3_mulVec_vec3, mulVec_mulVec, hB₁t_mul]
  have hMφp₁ : ∀ i, M *ᵥ φ (Sum.inr (Sum.inr (i, 1))) =
      φ (Sum.inr (Sum.inr (i, 0))) + Real.sqrt (μ i) • φ (Sum.inr (Sum.inr (i, 2))) := fun i ↦ by
    rw [hφp₁, hφp₀, hφp₂]; simp [M, Matrix.fromBlocks3_mulVec_vec3, hB₂t_v₀]
  have hMφp₂ : ∀ i, M *ᵥ φ (Sum.inr (Sum.inr (i, 2))) =
      Real.sqrt (μ i) • φ (Sum.inr (Sum.inr (i, 1))) +
        (1 - μ i) • φ (Sum.inr (Sum.inr (i, 2))) := fun i ↦ by
    rw [hφp₂, hφp₁]; simp [M, Matrix.fromBlocks3_mulVec_vec3, hB₂t_T_u₃, hA₃t_u₃]
  have hSMS : Sᵀ * M * S = Bfull := by
    have hMul : ∀ x y : (ι₁ ⊕ ι₀) ⊕ (ι₂ × Fin 2) ⊕ (ιp × Fin 3),
        (Sᵀ * M * S) x y = φ x ⬝ᵥ (M *ᵥ φ y) := fun x y ↦ by
      simp only [S, Matrix.mul_apply, transpose_apply, Matrix.of_apply, dotProduct, mulVec,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    ext x y; rw [hMul]; dsimp only [Bfull]
    rcases y with (a | i) | (⟨b, k⟩ | ⟨i, k⟩)
    · rw [hMφ₁, hφ_ortho]
      rcases x with (a' | i') | (⟨b', k'⟩ | ⟨i', k'⟩) <;> simp [Matrix.one_apply]
    · rw [hMφ₀, hφ_ortho]
      rcases x with (a' | i') | (⟨b', k'⟩ | ⟨i', k'⟩) <;> simp [Matrix.one_apply]
    · have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      rcases hk with rfl | rfl
      · rw [hMφ₂₀, dotProduct_add, hφ_ortho, hφ_ortho]
        rcases x with (a' | i') | (⟨b', k'⟩ | ⟨i', k'⟩)
        · simp
        · simp
        · have hk' : k' = 0 ∨ k' = 1 := by fin_cases k' <;> simp
          rcases hk' with rfl | rfl <;> by_cases h : b' = b <;>
            simp [Bmid, blockDiagFamily, Prod.ext_iff, h]
        · simp
      · rw [hMφ₂₁, hφ_ortho]
        rcases x with (a' | i') | (⟨b', k'⟩ | ⟨i', k'⟩)
        · simp
        · simp
        · have hk' : k' = 0 ∨ k' = 1 := by fin_cases k' <;> simp
          rcases hk' with rfl | rfl <;> by_cases h : b' = b <;>
            simp [Bmid, blockDiagFamily, Prod.ext_iff, h]
        · simp
    · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl
      · rw [hMφp₀, dotProduct_add, hφ_ortho, hφ_ortho]
        rcases x with (a' | i') | (⟨b', k'⟩ | ⟨i', k'⟩)
        · simp
        · simp
        · simp
        · have hk' : k' = 0 ∨ k' = 1 ∨ k' = 2 := by fin_cases k' <;> simp
          rcases hk' with rfl | rfl | rfl <;> by_cases h : i' = i <;>
            simp [Bcub, blockDiagFamily, Prod.ext_iff, h]
      · rw [hMφp₁, dotProduct_add, dotProduct_smul, smul_eq_mul, hφ_ortho, hφ_ortho]
        rcases x with (a' | i') | (⟨b', k'⟩ | ⟨i', k'⟩)
        · simp
        · simp
        · simp
        · have hk' : k' = 0 ∨ k' = 1 ∨ k' = 2 := by fin_cases k' <;> simp
          rcases hk' with rfl | rfl | rfl <;> by_cases h : i' = i <;>
            simp [Bcub, blockDiagFamily, Prod.ext_iff, h]
      · rw [hMφp₂, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          hφ_ortho, hφ_ortho]
        rcases x with (a' | i') | (⟨b', k'⟩ | ⟨i', k'⟩)
        · simp
        · simp
        · simp
        · have hk' : k' = 0 ∨ k' = 1 ∨ k' = 2 := by fin_cases k' <;> simp
          rcases hk' with rfl | rfl | rfl <;> by_cases h : i' = i <;>
            simp [Bcub, blockDiagFamily, Prod.ext_iff, h]
  have hchar_B : Bfull.charpoly =
      (X - 1) ^ (Fintype.card ι₁ + Fintype.card ι₀) *
        (X ^ 2 - X - 1) ^ Fintype.card ι₂ * ∏ i : ιp, tridiagPrecondCubic (μ i) := by
    rw [show Bfull = fromBlocks 1 0 0 (fromBlocks Bmid 0 0 Bcub) from rfl,
      Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_one,
      Matrix.charpoly_fromBlocks_zero₁₂, Fintype.card_sum]
    have hBmid : Bmid.charpoly = (X ^ 2 - X - 1) ^ Fintype.card ι₂ := by
      rw [show Bmid = blockDiagFamily (fun _ : ι₂ ↦ Matrix.of ![![(1 : ℝ), 1], ![1, 0]]) from rfl,
        charpoly_blockDiagFamily, Finset.prod_congr rfl fun _ _ ↦ charpoly_goldenBlock,
        Finset.prod_const, Finset.card_univ]
    have hBcub : Bcub.charpoly = ∏ i : ιp, tridiagPrecondCubic (μ i) := by
      rw [show Bcub = blockDiagFamily (fun i : ιp ↦
        Matrix.of ![![(1 : ℝ), 1, 0], ![1, 0, Real.sqrt (μ i)], ![0, Real.sqrt (μ i), 1 - μ i]])
        from rfl, charpoly_blockDiagFamily]
      exact Finset.prod_congr rfl fun i _ ↦ charpoly_cubicBlock (hμ i)
    rw [hBmid, hBcub, mul_assoc]
  rw [charpoly_eq_charpoly_conj_of_orth hcard_eq hSS, hSMS, hchar_B]

end OrthonormalReduction

end Papers.arxiv_2605_14157
