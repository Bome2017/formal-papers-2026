module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

/-!
# Block-Splitting Formulations for Indefinite Least Squares Problems

This module formalizes the indefinite least squares (ILS) problem, its normal equations, its
equivalent `3 × 3` block linear system, and the four exact and inexact block-splitting
preconditioners, stationary iteration matrices, and preconditioned matrices over arbitrary finite
block index types `ι₁`, `ι₂`, `ι₃`.

## Main declarations

- **Signature matrix, ILS objective, and normal equations**:
  `ilsSignature`, `ilsObjective`,
  `transpose_fromRows_mul_ilsSignature_mul_fromRows`,
  `transpose_fromRows_mul_ilsSignature_mulVec_sumElim`,
  `ilsObjective_eq_dotProduct_sub`, `ilsObjective_of_isEmpty_right`,
  `ilsObjective_of_isEmpty_left`, `posDef_transpose_mul_self_of_ils_posDef`,
  `mulVec_injective_of_ils_posDef`, `mulVec_eq_zero_iff_of_ils_posDef`,
  `map_ofReal_mulVec_eq_zero_iff_of_ils_posDef`, `ilsObjective_sub_eq`,
  `ilsObjective_sub_eq_dotProduct`, `normalEq_of_forall_ilsObjective_le`,
  `forall_ilsObjective_le_iff_normalEq`,
  `existsUnique_minimizer_ilsObjective_iff_posDef`.
- **`3 × 3` block linear system**:
  `ilsBlockMatrix`, `ilsBlockRhs`, `det_ilsBlockMatrix`,
  `isUnit_ilsBlockMatrix_iff`, `isUnit_ilsBlockMatrix_of_posDef`,
  `ilsBlockMatrix_mulVec_vec3_eq_ilsBlockRhs_iff`,
  `ilsBlockMatrix_inv_mulVec_ilsBlockRhs`,
  `ilsBlockMatrix_inv_mulVec_ilsBlockRhs_of_posDef`.
- **Inexact (`IBS1`–`IBS4`) and exact (`BS1`–`BS3`, `BUT`) block splittings**:
  `ibs1M`, `ibs1N`, `ibs2M`, `ibs2N`,
  `ibs3M`, `ibs3N`, `ibs4M`, `ibs4N`,
  `bs1M`, `bs1N`, `bs2M`, `bs2N`,
  `bs3M`, `bs3N`, `butM`, `butN`,
  `isMatrixSplitting_ibs1`–`isMatrixSplitting_ibs4`,
  `isMatrixSplitting_bs1`–`isMatrixSplitting_but`.
- **Stationary iteration matrices and preconditioned `3 × 3` block matrices**:
  `ibs1IterMatrix`–`ibs4IterMatrix`,
  `ibs1PrecondMatrix`–`ibs4PrecondMatrix`,
  `ibs1M_inv`–`ibs4M_inv`,
  `ibs1PrecondMatrix_eq_fromBlocks3`–`ibs4PrecondMatrix_eq_fromBlocks3`.

## Source correspondence

Corresponds to Mohaddese Kaveh Shaldehi and Davod Khojasteh Salkuyeh, *"Inexact versions of
several block-splitting preconditioners for indefinite least squares problems"*
(`arXiv:2603.00419`):
- Section 1 (`\label{sec.1}`), `\eqref{eq:ILS}`, `\eqref{eq:normal}`:
  `ilsSignature`, `ilsObjective`, `ilsObjective_eq_dotProduct_sub`,
  `posDef_transpose_mul_self_of_ils_posDef`, `mulVec_injective_of_ils_posDef`,
  `existsUnique_minimizer_ilsObjective_iff_posDef`.
- Section 1 (`\label{sec.1}`), `\eqref{eq:block3x3}`:
  `ilsBlockMatrix`, `ilsBlockRhs`, `det_ilsBlockMatrix`,
  `isUnit_ilsBlockMatrix_iff`, `ilsBlockMatrix_mulVec_vec3_eq_ilsBlockRhs_iff`,
  `ilsBlockMatrix_inv_mulVec_ilsBlockRhs`.
- Section 1 (`\label{sec.1}`), `\eqref{BS1}`–`\eqref{BUT}`:
  `bs1M`, `bs1N`, `bs2M`, `bs2N`,
  `bs3M`, `bs3N`, `butM`, `butN`.
- Section 2 (`\label{sec.2}`), `\eqref{IBS1}`–`\eqref{IBS4}`, `\eqref{eq:stationary}`:
  `ibs1M`–`ibs4N`, `isMatrixSplitting_ibs1`–`isMatrixSplitting_ibs4`,
  `ibs1IterMatrix`–`ibs4IterMatrix`,
  `one_sub_ibs1IterMatrix`–`one_sub_ibs4IterMatrix`.
- Section 3 (`\label{sec.3}`), `\eqref{precmat1}`–`\eqref{precmat4}`:
  `ibs1PrecondMatrix`–`ibs4PrecondMatrix`,
  `ibs1M_inv`–`ibs4M_inv`,
  `ibs1PrecondMatrix_eq_fromBlocks3`–`ibs4PrecondMatrix_eq_fromBlocks3`.
-/

public section

namespace Papers.arxiv_2603_00419

open Matrix

section PrivateHelpers

private lemma map_ofReal_neg {p q : Type*} (B : Matrix p q ℝ) :
    (-B).map Complex.ofReal = -(B.map Complex.ofReal) := by
  ext i j; simp

private lemma fromBlocks3_map_ofReal_mulVec_vec3
    {n₁ m₁ l₁ n₂ m₂ l₂ : Type*} [Fintype n₂] [Fintype m₂] [Fintype l₂]
    (B₁₁ : Matrix n₁ n₂ ℝ) (B₁₂ : Matrix n₁ m₂ ℝ) (B₁₃ : Matrix n₁ l₂ ℝ)
    (B₂₁ : Matrix m₁ n₂ ℝ) (B₂₂ : Matrix m₁ m₂ ℝ) (B₂₃ : Matrix m₁ l₂ ℝ)
    (B₃₁ : Matrix l₁ n₂ ℝ) (B₃₂ : Matrix l₁ m₂ ℝ) (B₃₃ : Matrix l₁ l₂ ℝ)
    (x : n₂ → ℂ) (y : m₂ → ℂ) (z : l₂ → ℂ) :
    (fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃).map Complex.ofReal *ᵥ vec3 x y z =
      vec3 (B₁₁.map Complex.ofReal *ᵥ x + B₁₂.map Complex.ofReal *ᵥ y +
          B₁₃.map Complex.ofReal *ᵥ z)
        (B₂₁.map Complex.ofReal *ᵥ x + B₂₂.map Complex.ofReal *ᵥ y +
          B₂₃.map Complex.ofReal *ᵥ z)
        (B₃₁.map Complex.ofReal *ᵥ x + B₃₂.map Complex.ofReal *ᵥ y +
          B₃₃.map Complex.ofReal *ᵥ z) := by
  rw [fromBlocks3_map, fromBlocks3_mulVec_vec3]

private lemma det_fromBlocks3_unit_upper
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (M₁₂ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) (M₂₃ : Matrix ι₂ ι₃ ℝ) :
    (fromBlocks3 (1 : Matrix ι₁ ι₁ ℝ) M₁₂ 0 0 Phat M₂₃ 0 0 (1 : Matrix ι₃ ι₃ ℝ)).det =
      Phat.det := by
  rw [det_fromBlocks3_upperTriangular, det_one, det_one, one_mul, mul_one]

private lemma isUnit_fromBlocks3_unit_upper_iff
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (M₁₂ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) (M₂₃ : Matrix ι₂ ι₃ ℝ) :
    IsUnit (fromBlocks3 (1 : Matrix ι₁ ι₁ ℝ) M₁₂ 0 0 Phat M₂₃ 0 0 (1 : Matrix ι₃ ι₃ ℝ)) ↔
      IsUnit Phat := by
  rw [isUnit_fromBlocks3_upperTriangular_iff]; simp [isUnit_one]

private lemma fromBlocks3_unit_upper_inv
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (M₁₂ : Matrix ι₁ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (M₂₃ : Matrix ι₂ ι₃ ℝ) :
    (fromBlocks3 (1 : Matrix ι₁ ι₁ ℝ) M₁₂ 0 0 Phat M₂₃ 0 0 (1 : Matrix ι₃ ι₃ ℝ))⁻¹ =
      fromBlocks3 1 (-(M₁₂ * Phat⁻¹)) (M₁₂ * Phat⁻¹ * M₂₃) 0 Phat⁻¹ (-(Phat⁻¹ * M₂₃)) 0 0 1 := by
  have hmul : Phat * Phat⁻¹ = 1 := mul_nonsing_inv Phat (Phat.isUnit_iff_isUnit_det.mp hP)
  apply Matrix.inv_eq_right_inv
  rw [fromBlocks3_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, Matrix.mul_neg, hmul]
  rw [show M₁₂ * Phat⁻¹ * M₂₃ + -(M₁₂ * (Phat⁻¹ * M₂₃)) = 0 by
    rw [Matrix.mul_assoc, add_neg_cancel],
    show -(Phat * (Phat⁻¹ * M₂₃)) + M₂₃ = 0 by
    rw [← Matrix.mul_assoc, hmul, Matrix.one_mul, neg_add_cancel],
    neg_add_cancel]
  simp

private lemma inv_mul_map_ofReal_mulVec_eq_smul_iff
    {I : Type*} [Fintype I] [DecidableEq I] {M A : Matrix I I ℝ} (hM : IsUnit M)
    (μ : ℂ) (v : I → ℂ) :
    (M⁻¹ * A).map Complex.ofReal *ᵥ v = μ • v ↔
      A.map Complex.ofReal *ᵥ v = μ • (M.map Complex.ofReal *ᵥ v) := by
  have hdetM : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  have hMC_det : IsUnit (M.map Complex.ofReal).det := by
    rw [show (M.map Complex.ofReal).det = Complex.ofReal M.det from
      (Complex.ofRealHom.map_det M).symm]
    exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (isUnit_iff_ne_zero.mp hdetM))
  have hMinv : (M⁻¹).map Complex.ofReal = (M.map Complex.ofReal)⁻¹ := by
    symm; apply Matrix.inv_eq_right_inv
    change Complex.ofRealHom.mapMatrix M * Complex.ofRealHom.mapMatrix M⁻¹ = 1
    rw [← map_mul, mul_nonsing_inv M hdetM, map_one]
  have hprod : (M⁻¹ * A).map Complex.ofReal = (M.map Complex.ofReal)⁻¹ * A.map Complex.ofReal := by
    rw [← hMinv]; exact Complex.ofRealHom.mapMatrix.map_mul M⁻¹ A
  rw [hprod]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg (M.map Complex.ofReal *ᵥ ·) h
    rwa [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hMC_det, Matrix.one_mul,
      mulVec_smul] at hmul
  · have hmul := congrArg ((M.map Complex.ofReal)⁻¹ *ᵥ ·) h
    rwa [mulVec_mulVec, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hMC_det,
      one_mulVec] at hmul

end PrivateHelpers

/-! ### 1. Signature Matrix, ILS Objective, and Normal Equations -/

section Signature

variable {ι₁ ι₂ ι₃ : Type*}

/-- The hyperbolic signature matrix `diag(I_{ι₁}, -I_{ι₃})` on `ι₁ ⊕ ι₃` defining the indefinite
least squares quadratic form. -/
def ilsSignature (ι₁ ι₃ : Type*) [DecidableEq ι₁] [DecidableEq ι₃] :
    Matrix (ι₁ ⊕ ι₃) (ι₁ ⊕ ι₃) ℝ :=
  fromBlocks 1 0 0 (-1)

/-- Definitional unfolding of `ilsSignature`. -/
theorem ilsSignature_def (ι₁ ι₃ : Type*) [DecidableEq ι₁] [DecidableEq ι₃] :
    ilsSignature ι₁ ι₃ = fromBlocks 1 0 0 (-1) := by rfl

/-- Action of `ilsSignature` on a block vector `Sum.elim v₁ v₂`. -/
@[simp, grind =] theorem ilsSignature_mulVec_sumElim [Fintype ι₁] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₃] (v₁ : ι₁ → ℝ) (v₂ : ι₃ → ℝ) :
    ilsSignature ι₁ ι₃ *ᵥ Sum.elim v₁ v₂ = Sum.elim v₁ (-v₂) := by
  rw [ilsSignature_def, fromBlocks_mulVec]; simp [neg_mulVec]

/-- The signature matrix `ilsSignature` is symmetric. -/
theorem isSymm_ilsSignature (ι₁ ι₃ : Type*) [DecidableEq ι₁] [DecidableEq ι₃] :
    (ilsSignature ι₁ ι₃).IsSymm := by
  rw [IsSymm, ilsSignature_def, fromBlocks_transpose]; simp

/-- Transpose of `ilsSignature`. -/
@[simp, grind =] theorem ilsSignature_transpose (ι₁ ι₃ : Type*) [DecidableEq ι₁] [DecidableEq ι₃] :
    (ilsSignature ι₁ ι₃)ᵀ = ilsSignature ι₁ ι₃ :=
  isSymm_ilsSignature ι₁ ι₃

/-- Squaring `ilsSignature` yields the identity matrix on `ι₁ ⊕ ι₃`. -/
@[simp, grind =] theorem ilsSignature_mul_self (ι₁ ι₃ : Type*) [Fintype ι₁] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₃] :
    ilsSignature ι₁ ι₃ * ilsSignature ι₁ ι₃ = 1 := by
  rw [ilsSignature_def, fromBlocks_multiply]; simp

/-- Hyperbolic Gram identity `(fromRows A₁ A₂)ᵀ * H * fromRows A₁ A₂ = A₁ᵀ * A₁ - A₂ᵀ * A₂`. -/
theorem transpose_fromRows_mul_ilsSignature_mul_fromRows [Fintype ι₁] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₃] (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    (fromRows A₁ A₂)ᵀ * ilsSignature ι₁ ι₃ * fromRows A₁ A₂ = A₁ᵀ * A₁ - A₂ᵀ * A₂ := by
  have hmul : ilsSignature ι₁ ι₃ * fromRows A₁ A₂ = fromRows A₁ (-A₂) := by
    ext (i | k) j <;> simp [ilsSignature_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply]
  rw [Matrix.mul_assoc, hmul, transpose_fromRows, fromCols_mul_fromRows, Matrix.mul_neg,
    sub_eq_add_neg]

/-- Normal-equations right-hand-side identity
`((fromRows A₁ A₂)ᵀ * H) *ᵥ Sum.elim b₁ b₂ = A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂`. -/
theorem transpose_fromRows_mul_ilsSignature_mulVec_sumElim [Fintype ι₁] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₃] (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) :
    ((fromRows A₁ A₂)ᵀ * ilsSignature ι₁ ι₃) *ᵥ Sum.elim b₁ b₂ = A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂ := by
  rw [← mulVec_mulVec, ilsSignature_mulVec_sumElim, transpose_fromRows, fromCols_mulVec_sumElim,
    mulVec_neg, sub_eq_add_neg]

/-- If the hyperbolic normal matrix `A₁ᵀ * A₁ - A₂ᵀ * A₂` is positive definite, then `A₁ᵀ * A₁`
is positive definite. -/
theorem posDef_transpose_mul_self_of_ils_posDef [Fintype ι₁] [Finite ι₂] [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) : (A₁ᵀ * A₁).PosDef := by
  have hA₂ : (A₂ᵀ * A₂).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A₂
  simpa only [sub_add_cancel] using hspd.add_posSemidef hA₂

end Signature

section ILSObjective

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]

/-- Indefinite least squares objective `(b - A x)ᵀ H (b - A x)` for `A = fromRows A₁ A₂` and
`b = Sum.elim b₁ b₂`. -/
def ilsObjective [DecidableEq ι₁] [DecidableEq ι₃] (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x : ι₂ → ℝ) : ℝ :=
  let r := Sum.elim b₁ b₂ - fromRows A₁ A₂ *ᵥ x
  r ⬝ᵥ (ilsSignature ι₁ ι₃ *ᵥ r)

/-- Definitional unfolding of `ilsObjective`. -/
theorem ilsObjective_def [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x : ι₂ → ℝ) :
    ilsObjective A₁ A₂ b₁ b₂ x =
      (Sum.elim b₁ b₂ - fromRows A₁ A₂ *ᵥ x) ⬝ᵥ
        (ilsSignature ι₁ ι₃ *ᵥ (Sum.elim b₁ b₂ - fromRows A₁ A₂ *ᵥ x)) := by rfl

/-- Block residual difference formula for `ilsObjective`:
`‖b₁ - A₁ x‖₂² - ‖b₂ - A₂ x‖₂²`. -/
theorem ilsObjective_eq_dotProduct_sub [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x : ι₂ → ℝ) :
    ilsObjective A₁ A₂ b₁ b₂ x =
      (b₁ - A₁ *ᵥ x) ⬝ᵥ (b₁ - A₁ *ᵥ x) - (b₂ - A₂ *ᵥ x) ⬝ᵥ (b₂ - A₂ *ᵥ x) := by
  have hr : Sum.elim b₁ b₂ - fromRows A₁ A₂ *ᵥ x = Sum.elim (b₁ - A₁ *ᵥ x) (b₂ - A₂ *ᵥ x) := by
    ext (i | k) <;> simp [fromRows_mulVec]
  rw [ilsObjective_def, hr, ilsSignature_mulVec_sumElim]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib]
  ring

/-- When `ι₃` is empty, `ilsObjective` reduces to `(b₁ - A₁ *ᵥ x) ⬝ᵥ (b₁ - A₁ *ᵥ x)`. -/
@[simp, grind =] theorem ilsObjective_of_isEmpty_right [DecidableEq ι₁] [DecidableEq ι₃]
    [IsEmpty ι₃] (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ)
    (x : ι₂ → ℝ) :
    ilsObjective A₁ A₂ b₁ b₂ x = (b₁ - A₁ *ᵥ x) ⬝ᵥ (b₁ - A₁ *ᵥ x) := by
  rw [ilsObjective_eq_dotProduct_sub]; simp [dotProduct]

/-- When `ι₁` is empty, `ilsObjective` reduces to `-((b₂ - A₂ *ᵥ x) ⬝ᵥ (b₂ - A₂ *ᵥ x))`. -/
@[simp, grind =] theorem ilsObjective_of_isEmpty_left [DecidableEq ι₁] [DecidableEq ι₃]
    [IsEmpty ι₁] (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ)
    (x : ι₂ → ℝ) :
    ilsObjective A₁ A₂ b₁ b₂ x = -((b₂ - A₂ *ᵥ x) ⬝ᵥ (b₂ - A₂ *ᵥ x)) := by
  rw [ilsObjective_eq_dotProduct_sub]; simp [dotProduct]

/-- If `A₁ᵀ * A₁ - A₂ᵀ * A₂` is positive definite, then `A₁ᵀ * A₁` is invertible. -/
theorem isUnit_transpose_mul_self_of_ils_posDef [DecidableEq ι₂]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) : IsUnit (A₁ᵀ * A₁) :=
  (posDef_transpose_mul_self_of_ils_posDef hspd).isUnit

/-- If `A₁ᵀ * A₁ - A₂ᵀ * A₂` is positive definite, then `A₁` has full column rank
(`Function.Injective A₁.mulVec`). -/
theorem mulVec_injective_of_ils_posDef {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) : Function.Injective A₁.mulVec := by
  intro y₁ y₂ hy
  apply (posDef_transpose_mul_self_of_ils_posDef hspd).mulVec_injective
  rw [← mulVec_mulVec, ← mulVec_mulVec, hy]

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, `A₁ *ᵥ y = 0` holds if and only if `y = 0`. -/
theorem mulVec_eq_zero_iff_of_ils_posDef {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) {y : ι₂ → ℝ} :
    A₁ *ᵥ y = 0 ↔ y = 0 :=
  ⟨fun hy ↦ mulVec_injective_of_ils_posDef hspd (by rw [hy, mulVec_zero]),
    fun hy ↦ by rw [hy, mulVec_zero]⟩

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, complexified multiplication `(A₁.map Complex.ofReal) *ᵥ z`
has trivial kernel on `ι₂ → ℂ`. -/
theorem map_ofReal_mulVec_eq_zero_iff_of_ils_posDef {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) {z : ι₂ → ℂ} :
    (A₁.map Complex.ofReal) *ᵥ z = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz, mulVec_zero]⟩
  have hre : A₁ *ᵥ (fun j ↦ (z j).re) = 0 := by
    ext i; simpa [mulVec, dotProduct] using congrArg Complex.re (congrFun hz i)
  have him : A₁ *ᵥ (fun j ↦ (z j).im) = 0 := by
    ext i; simpa [mulVec, dotProduct] using congrArg Complex.im (congrFun hz i)
  have hre0 := (mulVec_eq_zero_iff_of_ils_posDef hspd).mp hre
  have him0 := (mulVec_eq_zero_iff_of_ils_posDef hspd).mp him
  ext j; exact Complex.ext (congrFun hre0 j) (congrFun him0 j)

private lemma dotProduct_residual_sub {m : Type*} [Fintype m]
    (A : Matrix m ι₂ ℝ) (b : m → ℝ) (x x₀ : ι₂ → ℝ) :
    (b - A *ᵥ x) ⬝ᵥ (b - A *ᵥ x) - (b - A *ᵥ x₀) ⬝ᵥ (b - A *ᵥ x₀) =
      -2 * ((x - x₀) ⬝ᵥ (Aᵀ *ᵥ (b - A *ᵥ x₀))) +
        (x - x₀) ⬝ᵥ ((Aᵀ * A) *ᵥ (x - x₀)) := by
  have hbx : b - A *ᵥ x = (b - A *ᵥ x₀) - A *ᵥ (x - x₀) := by rw [mulVec_sub]; abel
  have hadj₁ : (A *ᵥ (x - x₀)) ⬝ᵥ (b - A *ᵥ x₀) = (x - x₀) ⬝ᵥ (Aᵀ *ᵥ (b - A *ᵥ x₀)) := by
    rw [dotProduct_comm, dotProduct_mulVec, mulVec_transpose, dotProduct_comm]
  have hadj₂ : (A *ᵥ (x - x₀)) ⬝ᵥ (A *ᵥ (x - x₀)) =
      (x - x₀) ⬝ᵥ ((Aᵀ * A) *ᵥ (x - x₀)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]
  calc (b - A *ᵥ x) ⬝ᵥ (b - A *ᵥ x) - (b - A *ᵥ x₀) ⬝ᵥ (b - A *ᵥ x₀)
      = ((b - A *ᵥ x₀) - A *ᵥ (x - x₀)) ⬝ᵥ ((b - A *ᵥ x₀) - A *ᵥ (x - x₀)) -
          (b - A *ᵥ x₀) ⬝ᵥ (b - A *ᵥ x₀) := by rw [hbx]
    _ = -2 * ((A *ᵥ (x - x₀)) ⬝ᵥ (b - A *ᵥ x₀)) +
          (A *ᵥ (x - x₀)) ⬝ᵥ (A *ᵥ (x - x₀)) := by
        rw [sub_dotProduct, dotProduct_sub (b - A *ᵥ x₀), dotProduct_sub (A *ᵥ (x - x₀)),
          dotProduct_comm (b - A *ᵥ x₀) (A *ᵥ (x - x₀))]; ring
    _ = -2 * ((x - x₀) ⬝ᵥ (Aᵀ *ᵥ (b - A *ᵥ x₀))) +
          (x - x₀) ⬝ᵥ ((Aᵀ * A) *ᵥ (x - x₀)) := by rw [hadj₁, hadj₂]

/-- Exact second-order Taylor expansion of `ilsObjective` around an arbitrary `x₀`. -/
theorem ilsObjective_sub_eq [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ)
    (x x₀ : ι₂ → ℝ) :
    ilsObjective A₁ A₂ b₁ b₂ x - ilsObjective A₁ A₂ b₁ b₂ x₀ =
      -2 * ((x - x₀) ⬝ᵥ ((A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) - (A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ x₀)) +
        (x - x₀) ⬝ᵥ ((A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ (x - x₀)) := by
  have hgrad : A₁ᵀ *ᵥ (b₁ - A₁ *ᵥ x₀) - A₂ᵀ *ᵥ (b₂ - A₂ *ᵥ x₀) =
      (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) - (A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ x₀ := by
    simp only [mulVec_sub, sub_mulVec, mulVec_mulVec]; abel
  rw [ilsObjective_eq_dotProduct_sub A₁ A₂ b₁ b₂ x,
    ilsObjective_eq_dotProduct_sub A₁ A₂ b₁ b₂ x₀,
    sub_sub_sub_comm, dotProduct_residual_sub A₁ b₁ x x₀, dotProduct_residual_sub A₂ b₂ x x₀,
    ← hgrad, dotProduct_sub, sub_mulVec, dotProduct_sub]
  ring

/-- Completion-of-squares identity for `ilsObjective` at any solution `xstar` of the normal
equations `(A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ xstar = A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂`. -/
theorem ilsObjective_sub_eq_dotProduct [DecidableEq ι₁] [DecidableEq ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {b₁ : ι₁ → ℝ} {b₂ : ι₃ → ℝ} {xstar : ι₂ → ℝ}
    (hnorm : (A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ xstar = A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) (x : ι₂ → ℝ) :
    ilsObjective A₁ A₂ b₁ b₂ x - ilsObjective A₁ A₂ b₁ b₂ xstar =
      (x - xstar) ⬝ᵥ ((A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ (x - xstar)) := by
  rw [ilsObjective_sub_eq A₁ A₂ b₁ b₂ x xstar, hnorm, sub_self, dotProduct_zero, mul_zero,
    zero_add]

/-- First-order necessary optimality condition: any global minimizer of `ilsObjective`
satisfies `(A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ x = A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂`. -/
theorem normalEq_of_forall_ilsObjective_le [DecidableEq ι₁] [DecidableEq ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {b₁ : ι₁ → ℝ} {b₂ : ι₃ → ℝ} {x : ι₂ → ℝ}
    (hmin : ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ x ≤ ilsObjective A₁ A₂ b₁ b₂ y) :
    (A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ x = A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂ := by
  set g : ι₂ → ℝ := (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) - (A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ x
  suffices hg : g = 0 by exact (sub_eq_zero.mp hg).symm
  by_contra hg_ne
  have ha : 0 < g ⬝ᵥ g := by
    have hstar : star g ⬝ᵥ g ≠ 0 := mt dotProduct_star_self_eq_zero.mp hg_ne
    have hnn : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (g i)
    exact lt_of_le_of_ne hnn (by simpa using hstar.symm)
  set c : ℝ := g ⬝ᵥ ((A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ g)
  set t : ℝ := (g ⬝ᵥ g) / (|c| + 1)
  have hden : 0 < |c| + 1 := by positivity
  have ht_pos : 0 < t := div_pos ha hden
  have hstep := sub_nonneg.mpr (hmin (x + t • g))
  rw [ilsObjective_sub_eq A₁ A₂ b₁ b₂ (x + t • g) x, add_sub_cancel_left,
    smul_dotProduct, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul] at hstep
  have htc : t * c < g ⬝ᵥ g := by
    have hle : t * c ≤ t * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) ht_pos.le
    have hlt : t * |c| < t * (|c| + 1) := mul_lt_mul_of_pos_left (lt_add_one |c|) ht_pos
    exact hle.trans_lt (hlt.trans_eq (div_mul_cancel₀ (g ⬝ᵥ g) hden.ne'))
  have hquad : -2 * (t * (g ⬝ᵥ g)) + t * (t * c) < 0 := by nlinarith
  exact hquad.not_ge hstep

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, a vector `x` globally minimizes `ilsObjective` if
and only if `(A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ x = A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂`. -/
theorem forall_ilsObjective_le_iff_normalEq [DecidableEq ι₁] [DecidableEq ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x : ι₂ → ℝ) :
    (∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ x ≤ ilsObjective A₁ A₂ b₁ b₂ y) ↔
      (A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ x = A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂ := by
  refine ⟨normalEq_of_forall_ilsObjective_le, fun hnorm y ↦ ?_⟩
  rw [← sub_nonneg, ilsObjective_sub_eq_dotProduct hnorm y]
  simpa using hspd.posSemidef.dotProduct_mulVec_nonneg (y - x)

/-- The indefinite least squares objective `ilsObjective A₁ A₂ b₁ b₂` admits a unique global
minimizer on `ι₂ → ℝ` if and only if `A₁ᵀ * A₁ - A₂ᵀ * A₂` is symmetric positive definite. -/
theorem existsUnique_minimizer_ilsObjective_iff_posDef [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) :
    (∃! x : ι₂ → ℝ, ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ x ≤ ilsObjective A₁ A₂ b₁ b₂ y) ↔
      (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef := by
  set H : Matrix ι₂ ι₂ ℝ := A₁ᵀ * A₁ - A₂ᵀ * A₂
  have hH_herm : H.IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm]; simp [H, transpose_sub, transpose_mul]
  refine ⟨fun ⟨xstar, hmin, huniq⟩ ↦ ?_, fun hspd ↦ ?_⟩
  · have hnorm : H *ᵥ xstar = A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂ :=
      normalEq_of_forall_ilsObjective_le hmin
    refine PosDef.of_dotProduct_mulVec_pos hH_herm fun d hd ↦ ?_
    have hnonneg : 0 ≤ d ⬝ᵥ (H *ᵥ d) := by
      have hsub := sub_nonneg.mpr (hmin (xstar + d))
      rwa [ilsObjective_sub_eq_dotProduct hnorm (xstar + d), add_sub_cancel_left] at hsub
    have hne : d ⬝ᵥ (H *ᵥ d) ≠ 0 := fun hzero ↦ hd <| by
      have heq_obj : ilsObjective A₁ A₂ b₁ b₂ (xstar + d) = ilsObjective A₁ A₂ b₁ b₂ xstar := by
        apply sub_eq_zero.mp
        rw [ilsObjective_sub_eq_dotProduct hnorm (xstar + d), add_sub_cancel_left, hzero]
      have hmin' : ∀ y : ι₂ → ℝ,
          ilsObjective A₁ A₂ b₁ b₂ (xstar + d) ≤ ilsObjective A₁ A₂ b₁ b₂ y := fun y ↦ by
        rw [heq_obj]; exact hmin y
      simpa using huniq (xstar + d) hmin'
    simpa using lt_of_le_of_ne hnonneg hne.symm
  · classical
    have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hspd.isUnit
    let xstar : ι₂ → ℝ := H⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂)
    have hnorm : H *ᵥ xstar = A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂ := by
      rw [mulVec_mulVec, mul_nonsing_inv H hdet, one_mulVec]
    refine ⟨xstar, (forall_ilsObjective_le_iff_normalEq hspd b₁ b₂ xstar).mpr hnorm,
      fun y hy ↦ ?_⟩
    exact hspd.mulVec_injective
      (((forall_ilsObjective_le_iff_normalEq hspd b₁ b₂ y).mp hy).trans hnorm.symm)

end ILSObjective

/-! ### 2. Equivalent Three-by-Three Block Linear System -/

section BlockSystem

variable {ι₁ ι₂ ι₃ : Type*}

/-- The `3 × 3` block coefficient matrix `[[I, A₁, 0], [0, A₁ᵀ A₁, A₂ᵀ], [0, A₂, I]]` on
`(ι₁ ⊕ ι₂) ⊕ ι₃` associated with the indefinite least squares problem. -/
def ilsBlockMatrix [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  fromBlocks3 1 A₁ 0 0 (A₁ᵀ * A₁) A₂ᵀ 0 A₂ 1

/-- The `3 × 3` block right-hand side `(b₁; A₁ᵀ b₁; b₂)` on `(ι₁ ⊕ ι₂) ⊕ ι₃`. -/
def ilsBlockRhs [Fintype ι₁] (A₁ : Matrix ι₁ ι₂ ℝ) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) :
    (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ :=
  vec3 b₁ (A₁ᵀ *ᵥ b₁) b₂

/-- Definitional unfolding of `ilsBlockMatrix`. -/
theorem ilsBlockMatrix_def [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    ilsBlockMatrix A₁ A₂ = fromBlocks3 1 A₁ 0 0 (A₁ᵀ * A₁) A₂ᵀ 0 A₂ 1 := by rfl

/-- Definitional unfolding of `ilsBlockRhs`. -/
theorem ilsBlockRhs_def [Fintype ι₁] (A₁ : Matrix ι₁ ι₂ ℝ) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) :
    ilsBlockRhs A₁ b₁ b₂ = vec3 b₁ (A₁ᵀ *ᵥ b₁) b₂ := by rfl

/-- Action of `ilsBlockMatrix` on a `3`-block real vector `vec3 x y z`. -/
@[simp, grind =] theorem ilsBlockMatrix_mulVec_vec3 [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    ilsBlockMatrix A₁ A₂ *ᵥ vec3 x y z =
      vec3 (x + A₁ *ᵥ y) ((A₁ᵀ * A₁) *ᵥ y + A₂ᵀ *ᵥ z) (A₂ *ᵥ y + z) := by
  rw [ilsBlockMatrix_def, fromBlocks3_mulVec_vec3]; simp

/-- Action of complexified `ilsBlockMatrix` on a `3`-block complex vector `vec3 x y z`. -/
@[simp, grind =] theorem ilsBlockMatrix_map_ofReal_mulVec_vec3
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (x : ι₁ → ℂ) (y : ι₂ → ℂ) (z : ι₃ → ℂ) :
    (ilsBlockMatrix A₁ A₂).map Complex.ofReal *ᵥ vec3 x y z =
      vec3 (x + A₁.map Complex.ofReal *ᵥ y)
        ((A₁ᵀ * A₁).map Complex.ofReal *ᵥ y + A₂ᵀ.map Complex.ofReal *ᵥ z)
        (A₂.map Complex.ofReal *ᵥ y + z) := by
  rw [ilsBlockMatrix_def, fromBlocks3_map_ofReal_mulVec_vec3]; simp

/-- Determinant identity `(ilsBlockMatrix A₁ A₂).det = (A₁ᵀ * A₁ - A₂ᵀ * A₂).det`. -/
theorem det_ilsBlockMatrix [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    (ilsBlockMatrix A₁ A₂).det = (A₁ᵀ * A₁ - A₂ᵀ * A₂).det := by
  let U : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ := fromBlocks3 1 0 0 0 1 (-A₂ᵀ) 0 0 1
  let L : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ := fromBlocks3 1 0 0 0 1 0 0 (-A₂) 1
  have hU_det : U.det = 1 := by simp only [U, det_fromBlocks3_upperTriangular, det_one, mul_one]
  have hL_det : L.det = 1 := by simp only [L, det_fromBlocks3_lowerTriangular, det_one, mul_one]
  have hprod : U * ilsBlockMatrix A₁ A₂ * L =
      fromBlocks3 1 A₁ 0 0 (A₁ᵀ * A₁ - A₂ᵀ * A₂) 0 0 0 1 := by
    rw [ilsBlockMatrix_def, show U = fromBlocks3 1 0 0 0 1 (-A₂ᵀ) 0 0 1 from rfl,
      show L = fromBlocks3 1 0 0 0 1 0 0 (-A₂) 1 from rfl, fromBlocks3_mul, fromBlocks3_mul]
    simp [sub_eq_add_neg]
  calc (ilsBlockMatrix A₁ A₂).det
      = (U * ilsBlockMatrix A₁ A₂ * L).det := by
        rw [det_mul, det_mul, hU_det, hL_det, one_mul, mul_one]
    _ = (A₁ᵀ * A₁ - A₂ᵀ * A₂).det := by
        rw [hprod, det_fromBlocks3_upperTriangular, det_one, det_one, one_mul, mul_one]

/-- `ilsBlockMatrix A₁ A₂` is invertible if and only if `A₁ᵀ * A₁ - A₂ᵀ * A₂` is invertible. -/
@[simp, grind =] theorem isUnit_ilsBlockMatrix_iff [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} :
    IsUnit (ilsBlockMatrix A₁ A₂) ↔ IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_ilsBlockMatrix]

/-- If `A₁ᵀ * A₁ - A₂ᵀ * A₂` is positive definite, then `ilsBlockMatrix A₁ A₂` is invertible. -/
theorem isUnit_ilsBlockMatrix_of_posDef [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) : IsUnit (ilsBlockMatrix A₁ A₂) :=
  isUnit_ilsBlockMatrix_iff.mpr hspd.isUnit

/-- Equivalence between the `3 × 3` block linear system and the indefinite least squares normal
equations with residual components `δ₁ = b₁ - A₁ *ᵥ x` and `δ₂ = b₂ - A₂ *ᵥ x`. -/
theorem ilsBlockMatrix_mulVec_vec3_eq_ilsBlockRhs_iff [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ)
    (δ₁ : ι₁ → ℝ) (x : ι₂ → ℝ) (δ₂ : ι₃ → ℝ) :
    ilsBlockMatrix A₁ A₂ *ᵥ vec3 δ₁ x δ₂ = ilsBlockRhs A₁ b₁ b₂ ↔
      δ₁ = b₁ - A₁ *ᵥ x ∧ δ₂ = b₂ - A₂ *ᵥ x ∧
        (A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ x = A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂ := by
  rw [ilsBlockMatrix_mulVec_vec3, ilsBlockRhs_def, vec3_ext_iff]
  refine ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ?_, fun ⟨h₁, h₃, h₂⟩ ↦ ?_⟩
  · have hδ₁ : δ₁ = b₁ - A₁ *ᵥ x := eq_sub_of_add_eq h₁
    have hδ₂ : δ₂ = b₂ - A₂ *ᵥ x := eq_sub_of_add_eq' h₃
    refine ⟨hδ₁, hδ₂, ?_⟩
    rw [hδ₂, mulVec_sub, mulVec_mulVec] at h₂
    calc (A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ x
        = (A₁ᵀ * A₁) *ᵥ x + (A₂ᵀ *ᵥ b₂ - (A₂ᵀ * A₂) *ᵥ x) - A₂ᵀ *ᵥ b₂ := by rw [sub_mulVec]; abel
      _ = A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂ := by rw [h₂]
  · refine ⟨by rw [h₁, sub_add_cancel], ?_, by rw [h₃, add_sub_cancel]⟩
    calc (A₁ᵀ * A₁) *ᵥ x + A₂ᵀ *ᵥ δ₂
        = (A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ x + A₂ᵀ *ᵥ b₂ := by
          rw [h₃, mulVec_sub, sub_mulVec, mulVec_mulVec]; abel
      _ = A₁ᵀ *ᵥ b₁ := by rw [h₂, sub_add_cancel]

/-- Explicit inverse solution formula for `(ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂`
whenever `A₁ᵀ * A₁ - A₂ᵀ * A₂` is invertible. -/
theorem ilsBlockMatrix_inv_mulVec_ilsBlockRhs [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} (hA : IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂))
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) :
    let xstar := (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂)
    (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ =
      vec3 (b₁ - A₁ *ᵥ xstar) xstar (b₂ - A₂ *ᵥ xstar) := by
  intro xstar
  have hdetH : IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂).det :=
    (A₁ᵀ * A₁ - A₂ᵀ * A₂).isUnit_iff_isUnit_det.mp hA
  have hdetB : IsUnit (ilsBlockMatrix A₁ A₂).det :=
    (ilsBlockMatrix A₁ A₂).isUnit_iff_isUnit_det.mp (isUnit_ilsBlockMatrix_iff.mpr hA)
  have hnorm : (A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ xstar = A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂ := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdetH, one_mulVec]
  have hsol : ilsBlockMatrix A₁ A₂ *ᵥ vec3 (b₁ - A₁ *ᵥ xstar) xstar (b₂ - A₂ *ᵥ xstar) =
      ilsBlockRhs A₁ b₁ b₂ :=
    (ilsBlockMatrix_mulVec_vec3_eq_ilsBlockRhs_iff A₁ A₂ b₁ b₂ _ _ _).mpr ⟨rfl, rfl, hnorm⟩
  rw [← hsol, mulVec_mulVec, nonsing_inv_mul _ hdetB, one_mulVec]

/-- Explicit solution formula for `(ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂` under
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`. -/
theorem ilsBlockMatrix_inv_mulVec_ilsBlockRhs_of_posDef [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) :
    let xstar := (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂)
    (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ =
      vec3 (b₁ - A₁ *ᵥ xstar) xstar (b₂ - A₂ *ᵥ xstar) :=
  ilsBlockMatrix_inv_mulVec_ilsBlockRhs hspd.isUnit b₁ b₂

end BlockSystem

/-! ### 3. Inexact (`IBS1`–`IBS4`) and Exact (`BS1`–`BS3`, `BUT`) Block Splittings -/

section InexactSplittingDefs

variable {ι₁ ι₂ ι₃ : Type*}

/-- First inexact block-splitting preconditioner `M₁ = diag(I, Phat, I)`. -/
def ibs1M (ι₁ ι₃ : Type*) [DecidableEq ι₁] [DecidableEq ι₃] (Phat : Matrix ι₂ ι₂ ℝ) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  fromBlocks3 1 0 0 0 Phat 0 0 0 1

/-- Remainder matrix `N₁ = [[0, -A₁, 0], [0, Phat - A₁ᵀ A₁, -A₂ᵀ], [0, -A₂, 0]]` of `IBS1`. -/
def ibs1N [Fintype ι₁] (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  fromBlocks3 0 (-A₁) 0 0 (Phat - A₁ᵀ * A₁) (-A₂ᵀ) 0 (-A₂) 0

/-- Second inexact block-splitting preconditioner `M₂ = [[I, 0, 0], [0, Phat, A₂ᵀ], [0, 0, I]]`. -/
def ibs2M (ι₁ : Type*) [DecidableEq ι₁] [DecidableEq ι₃]
    (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  fromBlocks3 1 0 0 0 Phat A₂ᵀ 0 0 1

/-- Remainder matrix `N₂ = [[0, -A₁, 0], [0, Phat - A₁ᵀ A₁, 0], [0, -A₂, 0]]` of `IBS2`. -/
def ibs2N [Fintype ι₁] (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  fromBlocks3 0 (-A₁) 0 0 (Phat - A₁ᵀ * A₁) 0 0 (-A₂) 0

/-- Third inexact block-splitting preconditioner `M₃ = [[I, A₁, 0], [0, Phat, 0], [0, 0, I]]`. -/
def ibs3M (ι₃ : Type*) [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  fromBlocks3 1 A₁ 0 0 Phat 0 0 0 1

/-- Remainder matrix `N₃ = [[0, 0, 0], [0, Phat - A₁ᵀ A₁, -A₂ᵀ], [0, -A₂, 0]]` of `IBS3`. -/
def ibs3N [Fintype ι₁] (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  fromBlocks3 0 0 0 0 (Phat - A₁ᵀ * A₁) (-A₂ᵀ) 0 (-A₂) 0

/-- Fourth inexact block-splitting preconditioner `M₄ = [[I, A₁, 0], [0, Phat, A₂ᵀ], [0, 0, I]]`. -/
def ibs4M [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  fromBlocks3 1 A₁ 0 0 Phat A₂ᵀ 0 0 1

/-- Remainder matrix `N₄ = [[0, 0, 0], [0, Phat - A₁ᵀ A₁, 0], [0, -A₂, 0]]` of `IBS4`. -/
def ibs4N [Fintype ι₁] (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  fromBlocks3 0 0 0 0 (Phat - A₁ᵀ * A₁) 0 0 (-A₂) 0

/-- Definitional unfolding of `ibs1M`. -/
theorem ibs1M_def (ι₁ ι₃ : Type*) [DecidableEq ι₁] [DecidableEq ι₃] (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs1M ι₁ ι₃ Phat = fromBlocks3 1 0 0 0 Phat 0 0 0 1 := by rfl
/-- Definitional unfolding of `ibs1N`. -/
theorem ibs1N_def [Fintype ι₁] (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs1N A₁ A₂ Phat = fromBlocks3 0 (-A₁) 0 0 (Phat - A₁ᵀ * A₁) (-A₂ᵀ) 0 (-A₂) 0 := by rfl
/-- Definitional unfolding of `ibs2M`. -/
theorem ibs2M_def (ι₁ : Type*) [DecidableEq ι₁] [DecidableEq ι₃]
    (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs2M ι₁ A₂ Phat = fromBlocks3 1 0 0 0 Phat A₂ᵀ 0 0 1 := by rfl
/-- Definitional unfolding of `ibs2N`. -/
theorem ibs2N_def [Fintype ι₁] (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs2N A₁ A₂ Phat = fromBlocks3 0 (-A₁) 0 0 (Phat - A₁ᵀ * A₁) 0 0 (-A₂) 0 := by rfl
/-- Definitional unfolding of `ibs3M`. -/
theorem ibs3M_def (ι₃ : Type*) [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs3M ι₃ A₁ Phat = fromBlocks3 1 A₁ 0 0 Phat 0 0 0 1 := by rfl
/-- Definitional unfolding of `ibs3N`. -/
theorem ibs3N_def [Fintype ι₁] (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs3N A₁ A₂ Phat = fromBlocks3 0 0 0 0 (Phat - A₁ᵀ * A₁) (-A₂ᵀ) 0 (-A₂) 0 := by rfl
/-- Definitional unfolding of `ibs4M`. -/
theorem ibs4M_def [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs4M A₁ A₂ Phat = fromBlocks3 1 A₁ 0 0 Phat A₂ᵀ 0 0 1 := by rfl
/-- Definitional unfolding of `ibs4N`. -/
theorem ibs4N_def [Fintype ι₁] (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs4N A₁ A₂ Phat = fromBlocks3 0 0 0 0 (Phat - A₁ᵀ * A₁) 0 0 (-A₂) 0 := by rfl

end InexactSplittingDefs

section ExactSplittingDefs

variable {ι₁ ι₂ ι₃ : Type*}

/-- Exact block-splitting preconditioner `M_{BS1} = diag(I, A₁ᵀ A₁, I)`. -/
def bs1M (ι₃ : Type*) [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₃] (A₁ : Matrix ι₁ ι₂ ℝ) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  fromBlocks3 1 0 0 0 (A₁ᵀ * A₁) 0 0 0 1

/-- Exact block-splitting remainder `N_{BS1} = [[0, -A₁, 0], [0, 0, -A₂ᵀ], [0, -A₂, 0]]`. -/
def bs1N (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  fromBlocks3 0 (-A₁) 0 0 0 (-A₂ᵀ) 0 (-A₂) 0

/-- Exact block-splitting preconditioner `M_{BS2} = [[I, 0, 0], [0, A₁ᵀ A₁, A₂ᵀ], [0, 0, I]]`. -/
def bs2M [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  fromBlocks3 1 0 0 0 (A₁ᵀ * A₁) A₂ᵀ 0 0 1

/-- Exact block-splitting remainder `N_{BS2} = [[0, -A₁, 0], [0, 0, 0], [0, -A₂, 0]]`. -/
def bs2N (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  fromBlocks3 0 (-A₁) 0 0 0 0 0 (-A₂) 0

/-- Exact block-splitting preconditioner `M_{BS3} = [[I, A₁, 0], [0, A₁ᵀ A₁, 0], [0, 0, I]]`. -/
def bs3M (ι₃ : Type*) [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₃] (A₁ : Matrix ι₁ ι₂ ℝ) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  fromBlocks3 1 A₁ 0 0 (A₁ᵀ * A₁) 0 0 0 1

/-- Exact block-splitting remainder `N_{BS3} = [[0, 0, 0], [0, 0, -A₂ᵀ], [0, -A₂, 0]]`. -/
def bs3N (ι₁ : Type*) (A₂ : Matrix ι₃ ι₂ ℝ) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  fromBlocks3 0 0 0 0 0 (-A₂ᵀ) 0 (-A₂) 0

/-- Exact block upper-triangular preconditioner
`M_{BUT} = [[I, A₁, 0], [0, A₁ᵀ A₁, A₂ᵀ], [0, 0, I]]`. -/
def butM [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  fromBlocks3 1 A₁ 0 0 (A₁ᵀ * A₁) A₂ᵀ 0 0 1

/-- Exact block upper-triangular remainder `N_{BUT} = [[0, 0, 0], [0, 0, 0], [0, -A₂, 0]]`. -/
def butN (ι₁ : Type*) (A₂ : Matrix ι₃ ι₂ ℝ) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  fromBlocks3 0 0 0 0 0 0 0 (-A₂) 0

/-- Definitional unfolding of `bs1M`. -/
theorem bs1M_def (ι₃ : Type*) [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) : bs1M ι₃ A₁ = fromBlocks3 1 0 0 0 (A₁ᵀ * A₁) 0 0 0 1 := by rfl
/-- Definitional unfolding of `bs1N`. -/
theorem bs1N_def (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    bs1N A₁ A₂ = fromBlocks3 0 (-A₁) 0 0 0 (-A₂ᵀ) 0 (-A₂) 0 := by rfl
/-- Definitional unfolding of `bs2M`. -/
theorem bs2M_def [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    bs2M A₁ A₂ = fromBlocks3 1 0 0 0 (A₁ᵀ * A₁) A₂ᵀ 0 0 1 := by rfl
/-- Definitional unfolding of `bs2N`. -/
theorem bs2N_def (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    bs2N A₁ A₂ = fromBlocks3 0 (-A₁) 0 0 0 0 0 (-A₂) 0 := by rfl
/-- Definitional unfolding of `bs3M`. -/
theorem bs3M_def (ι₃ : Type*) [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) : bs3M ι₃ A₁ = fromBlocks3 1 A₁ 0 0 (A₁ᵀ * A₁) 0 0 0 1 := by rfl
/-- Definitional unfolding of `bs3N`. -/
theorem bs3N_def (ι₁ : Type*) (A₂ : Matrix ι₃ ι₂ ℝ) :
    bs3N ι₁ A₂ = fromBlocks3 0 0 0 0 0 (-A₂ᵀ) 0 (-A₂) 0 := by rfl
/-- Definitional unfolding of `butM`. -/
theorem butM_def [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    butM A₁ A₂ = fromBlocks3 1 A₁ 0 0 (A₁ᵀ * A₁) A₂ᵀ 0 0 1 := by rfl
/-- Definitional unfolding of `butN`. -/
theorem butN_def (ι₁ : Type*) (A₂ : Matrix ι₃ ι₂ ℝ) :
    butN ι₁ A₂ = fromBlocks3 0 0 0 0 0 0 0 (-A₂) 0 := by rfl

/-- At `Phat = A₁ᵀ * A₁`, `ibs1M` specializes to `bs1M`. -/
@[simp, grind =] theorem ibs1M_transpose_mul_self (ι₃ : Type*) [Fintype ι₁]
    [DecidableEq ι₁] [DecidableEq ι₃] (A₁ : Matrix ι₁ ι₂ ℝ) :
    ibs1M ι₁ ι₃ (A₁ᵀ * A₁) = bs1M ι₃ A₁ := by rfl
/-- At `Phat = A₁ᵀ * A₁`, `ibs1N` specializes to `bs1N`. -/
@[simp, grind =] theorem ibs1N_transpose_mul_self [Fintype ι₁]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    ibs1N A₁ A₂ (A₁ᵀ * A₁) = bs1N A₁ A₂ := by rw [ibs1N_def, bs1N_def, sub_self]
/-- At `Phat = A₁ᵀ * A₁`, `ibs2M` specializes to `bs2M`. -/
@[simp, grind =] theorem ibs2M_transpose_mul_self [Fintype ι₁]
    [DecidableEq ι₁] [DecidableEq ι₃] (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    ibs2M ι₁ A₂ (A₁ᵀ * A₁) = bs2M A₁ A₂ := by rfl
/-- At `Phat = A₁ᵀ * A₁`, `ibs2N` specializes to `bs2N`. -/
@[simp, grind =] theorem ibs2N_transpose_mul_self [Fintype ι₁]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    ibs2N A₁ A₂ (A₁ᵀ * A₁) = bs2N A₁ A₂ := by rw [ibs2N_def, bs2N_def, sub_self]
/-- At `Phat = A₁ᵀ * A₁`, `ibs3M` specializes to `bs3M`. -/
@[simp, grind =] theorem ibs3M_transpose_mul_self (ι₃ : Type*) [Fintype ι₁]
    [DecidableEq ι₁] [DecidableEq ι₃] (A₁ : Matrix ι₁ ι₂ ℝ) :
    ibs3M ι₃ A₁ (A₁ᵀ * A₁) = bs3M ι₃ A₁ := by rfl
/-- At `Phat = A₁ᵀ * A₁`, `ibs3N` specializes to `bs3N`. -/
@[simp, grind =] theorem ibs3N_transpose_mul_self [Fintype ι₁]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    ibs3N A₁ A₂ (A₁ᵀ * A₁) = bs3N ι₁ A₂ := by rw [ibs3N_def, bs3N_def, sub_self]
/-- At `Phat = A₁ᵀ * A₁`, `ibs4M` specializes to `butM`. -/
@[simp, grind =] theorem ibs4M_transpose_mul_self [Fintype ι₁]
    [DecidableEq ι₁] [DecidableEq ι₃] (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    ibs4M A₁ A₂ (A₁ᵀ * A₁) = butM A₁ A₂ := by rfl
/-- At `Phat = A₁ᵀ * A₁`, `ibs4N` specializes to `butN`. -/
@[simp, grind =] theorem ibs4N_transpose_mul_self [Fintype ι₁]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    ibs4N A₁ A₂ (A₁ᵀ * A₁) = butN ι₁ A₂ := by rw [ibs4N_def, butN_def, sub_self]

/-- Exact `BS1` decomposition `bs1M ι₃ A₁ - bs1N A₁ A₂ = ilsBlockMatrix A₁ A₂`. -/
@[simp, grind =] theorem bs1M_sub_bs1N [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    bs1M ι₃ A₁ - bs1N A₁ A₂ = ilsBlockMatrix A₁ A₂ := by
  rw [bs1M_def, bs1N_def, ilsBlockMatrix_def, fromBlocks3_sub]; simp

/-- Exact `BS2` decomposition `bs2M A₁ A₂ - bs2N A₁ A₂ = ilsBlockMatrix A₁ A₂`. -/
@[simp, grind =] theorem bs2M_sub_bs2N [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    bs2M A₁ A₂ - bs2N A₁ A₂ = ilsBlockMatrix A₁ A₂ := by
  rw [bs2M_def, bs2N_def, ilsBlockMatrix_def, fromBlocks3_sub]; simp

/-- Exact `BS3` decomposition `bs3M ι₃ A₁ - bs3N ι₁ A₂ = ilsBlockMatrix A₁ A₂`. -/
@[simp, grind =] theorem bs3M_sub_bs3N [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    bs3M ι₃ A₁ - bs3N ι₁ A₂ = ilsBlockMatrix A₁ A₂ := by
  rw [bs3M_def, bs3N_def, ilsBlockMatrix_def, fromBlocks3_sub]; simp

/-- Exact `BUT` decomposition `butM A₁ A₂ - butN ι₁ A₂ = ilsBlockMatrix A₁ A₂`. -/
@[simp, grind =] theorem butM_sub_butN [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) :
    butM A₁ A₂ - butN ι₁ A₂ = ilsBlockMatrix A₁ A₂ := by
  rw [butM_def, butN_def, ilsBlockMatrix_def, fromBlocks3_sub]; simp

end ExactSplittingDefs

/-! ### 4. Matrix-Vector Products, Determinants, and Splitting Identities for `IBS1`–`IBS4` -/

section InexactSplittingMulVec

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]

/-- Action of `ibs1M` on a `3`-block real vector. -/
@[simp, grind =] theorem ibs1M_mulVec_vec3 [DecidableEq ι₁] [DecidableEq ι₃]
    (Phat : Matrix ι₂ ι₂ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    ibs1M ι₁ ι₃ Phat *ᵥ vec3 x y z = vec3 x (Phat *ᵥ y) z := by
  rw [ibs1M_def, fromBlocks3_mulVec_vec3]; simp

/-- Action of complexified `ibs1M` on a `3`-block complex vector. -/
@[simp, grind =] theorem ibs1M_map_ofReal_mulVec_vec3 [DecidableEq ι₁] [DecidableEq ι₃]
    (Phat : Matrix ι₂ ι₂ ℝ) (x : ι₁ → ℂ) (y : ι₂ → ℂ) (z : ι₃ → ℂ) :
    (ibs1M ι₁ ι₃ Phat).map Complex.ofReal *ᵥ vec3 x y z =
      vec3 x (Phat.map Complex.ofReal *ᵥ y) z := by
  rw [ibs1M_def, fromBlocks3_map_ofReal_mulVec_vec3]; simp

/-- Action of `ibs1N` on a `3`-block real vector. -/
@[simp, grind =] theorem ibs1N_mulVec_vec3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    ibs1N A₁ A₂ Phat *ᵥ vec3 x y z =
      vec3 (-(A₁ *ᵥ y)) ((Phat - A₁ᵀ * A₁) *ᵥ y - A₂ᵀ *ᵥ z) (-(A₂ *ᵥ y)) := by
  rw [ibs1N_def, fromBlocks3_mulVec_vec3]; simp [neg_mulVec, sub_eq_add_neg]

/-- Action of complexified `ibs1N` on a `3`-block complex vector. -/
@[simp, grind =] theorem ibs1N_map_ofReal_mulVec_vec3
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (x : ι₁ → ℂ) (y : ι₂ → ℂ) (z : ι₃ → ℂ) :
    (ibs1N A₁ A₂ Phat).map Complex.ofReal *ᵥ vec3 x y z =
      vec3 (-(A₁.map Complex.ofReal *ᵥ y))
        ((Phat - A₁ᵀ * A₁).map Complex.ofReal *ᵥ y - A₂ᵀ.map Complex.ofReal *ᵥ z)
        (-(A₂.map Complex.ofReal *ᵥ y)) := by
  rw [ibs1N_def, fromBlocks3_map_ofReal_mulVec_vec3]
  simp [map_ofReal_neg, neg_mulVec, sub_eq_add_neg]

/-- Action of `ibs2M` on a `3`-block real vector. -/
@[simp, grind =] theorem ibs2M_mulVec_vec3 [DecidableEq ι₁] [DecidableEq ι₃]
    (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    ibs2M ι₁ A₂ Phat *ᵥ vec3 x y z = vec3 x (Phat *ᵥ y + A₂ᵀ *ᵥ z) z := by
  rw [ibs2M_def, fromBlocks3_mulVec_vec3]; simp

/-- Action of complexified `ibs2M` on a `3`-block complex vector. -/
@[simp, grind =] theorem ibs2M_map_ofReal_mulVec_vec3 [DecidableEq ι₁] [DecidableEq ι₃]
    (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) (x : ι₁ → ℂ) (y : ι₂ → ℂ) (z : ι₃ → ℂ) :
    (ibs2M ι₁ A₂ Phat).map Complex.ofReal *ᵥ vec3 x y z =
      vec3 x (Phat.map Complex.ofReal *ᵥ y + A₂ᵀ.map Complex.ofReal *ᵥ z) z := by
  rw [ibs2M_def, fromBlocks3_map_ofReal_mulVec_vec3]; simp

/-- Action of `ibs2N` on a `3`-block real vector. -/
@[simp, grind =] theorem ibs2N_mulVec_vec3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    ibs2N A₁ A₂ Phat *ᵥ vec3 x y z =
      vec3 (-(A₁ *ᵥ y)) ((Phat - A₁ᵀ * A₁) *ᵥ y) (-(A₂ *ᵥ y)) := by
  rw [ibs2N_def, fromBlocks3_mulVec_vec3]; simp [neg_mulVec]

/-- Action of complexified `ibs2N` on a `3`-block complex vector. -/
@[simp, grind =] theorem ibs2N_map_ofReal_mulVec_vec3
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (x : ι₁ → ℂ) (y : ι₂ → ℂ) (z : ι₃ → ℂ) :
    (ibs2N A₁ A₂ Phat).map Complex.ofReal *ᵥ vec3 x y z =
      vec3 (-(A₁.map Complex.ofReal *ᵥ y))
        ((Phat - A₁ᵀ * A₁).map Complex.ofReal *ᵥ y)
        (-(A₂.map Complex.ofReal *ᵥ y)) := by
  rw [ibs2N_def, fromBlocks3_map_ofReal_mulVec_vec3]; simp [map_ofReal_neg, neg_mulVec]

/-- Action of `ibs3M` on a `3`-block real vector. -/
@[simp, grind =] theorem ibs3M_mulVec_vec3 [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    ibs3M ι₃ A₁ Phat *ᵥ vec3 x y z = vec3 (x + A₁ *ᵥ y) (Phat *ᵥ y) z := by
  rw [ibs3M_def, fromBlocks3_mulVec_vec3]; simp

/-- Action of complexified `ibs3M` on a `3`-block complex vector. -/
@[simp, grind =] theorem ibs3M_map_ofReal_mulVec_vec3 [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) (x : ι₁ → ℂ) (y : ι₂ → ℂ) (z : ι₃ → ℂ) :
    (ibs3M ι₃ A₁ Phat).map Complex.ofReal *ᵥ vec3 x y z =
      vec3 (x + A₁.map Complex.ofReal *ᵥ y) (Phat.map Complex.ofReal *ᵥ y) z := by
  rw [ibs3M_def, fromBlocks3_map_ofReal_mulVec_vec3]; simp

/-- Action of `ibs3N` on a `3`-block real vector. -/
@[simp, grind =] theorem ibs3N_mulVec_vec3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    ibs3N A₁ A₂ Phat *ᵥ vec3 x y z =
      vec3 0 ((Phat - A₁ᵀ * A₁) *ᵥ y - A₂ᵀ *ᵥ z) (-(A₂ *ᵥ y)) := by
  rw [ibs3N_def, fromBlocks3_mulVec_vec3]; simp [neg_mulVec, sub_eq_add_neg]

/-- Action of complexified `ibs3N` on a `3`-block complex vector. -/
@[simp, grind =] theorem ibs3N_map_ofReal_mulVec_vec3
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (x : ι₁ → ℂ) (y : ι₂ → ℂ) (z : ι₃ → ℂ) :
    (ibs3N A₁ A₂ Phat).map Complex.ofReal *ᵥ vec3 x y z =
      vec3 0 ((Phat - A₁ᵀ * A₁).map Complex.ofReal *ᵥ y - A₂ᵀ.map Complex.ofReal *ᵥ z)
        (-(A₂.map Complex.ofReal *ᵥ y)) := by
  rw [ibs3N_def, fromBlocks3_map_ofReal_mulVec_vec3]
  simp [map_ofReal_neg, neg_mulVec, sub_eq_add_neg]

/-- Action of `ibs4M` on a `3`-block real vector. -/
@[simp, grind =] theorem ibs4M_mulVec_vec3 [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    ibs4M A₁ A₂ Phat *ᵥ vec3 x y z = vec3 (x + A₁ *ᵥ y) (Phat *ᵥ y + A₂ᵀ *ᵥ z) z := by
  rw [ibs4M_def, fromBlocks3_mulVec_vec3]; simp

/-- Action of complexified `ibs4M` on a `3`-block complex vector. -/
@[simp, grind =] theorem ibs4M_map_ofReal_mulVec_vec3 [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (x : ι₁ → ℂ) (y : ι₂ → ℂ) (z : ι₃ → ℂ) :
    (ibs4M A₁ A₂ Phat).map Complex.ofReal *ᵥ vec3 x y z =
      vec3 (x + A₁.map Complex.ofReal *ᵥ y)
        (Phat.map Complex.ofReal *ᵥ y + A₂ᵀ.map Complex.ofReal *ᵥ z) z := by
  rw [ibs4M_def, fromBlocks3_map_ofReal_mulVec_vec3]; simp

/-- Action of `ibs4N` on a `3`-block real vector. -/
@[simp, grind =] theorem ibs4N_mulVec_vec3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    ibs4N A₁ A₂ Phat *ᵥ vec3 x y z =
      vec3 0 ((Phat - A₁ᵀ * A₁) *ᵥ y) (-(A₂ *ᵥ y)) := by
  rw [ibs4N_def, fromBlocks3_mulVec_vec3]; simp [neg_mulVec]

/-- Action of complexified `ibs4N` on a `3`-block complex vector. -/
@[simp, grind =] theorem ibs4N_map_ofReal_mulVec_vec3
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (x : ι₁ → ℂ) (y : ι₂ → ℂ) (z : ι₃ → ℂ) :
    (ibs4N A₁ A₂ Phat).map Complex.ofReal *ᵥ vec3 x y z =
      vec3 0 ((Phat - A₁ᵀ * A₁).map Complex.ofReal *ᵥ y)
        (-(A₂.map Complex.ofReal *ᵥ y)) := by
  rw [ibs4N_def, fromBlocks3_map_ofReal_mulVec_vec3]; simp [map_ofReal_neg, neg_mulVec]

end InexactSplittingMulVec

section InexactSplittingAlgebra

variable {ι₁ ι₂ ι₃ : Type*}

/-- First inexact block-splitting decomposition `M₁ - N₁ = ilsBlockMatrix A₁ A₂`. -/
@[simp, grind =] theorem ibs1M_sub_ibs1N [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs1M ι₁ ι₃ Phat - ibs1N A₁ A₂ Phat = ilsBlockMatrix A₁ A₂ := by
  rw [ibs1M_def, ibs1N_def, ilsBlockMatrix_def, fromBlocks3_sub]; simp

/-- Second inexact block-splitting decomposition `M₂ - N₂ = ilsBlockMatrix A₁ A₂`. -/
@[simp, grind =] theorem ibs2M_sub_ibs2N [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs2M ι₁ A₂ Phat - ibs2N A₁ A₂ Phat = ilsBlockMatrix A₁ A₂ := by
  rw [ibs2M_def, ibs2N_def, ilsBlockMatrix_def, fromBlocks3_sub]; simp

/-- Third inexact block-splitting decomposition `M₃ - N₃ = ilsBlockMatrix A₁ A₂`. -/
@[simp, grind =] theorem ibs3M_sub_ibs3N [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs3M ι₃ A₁ Phat - ibs3N A₁ A₂ Phat = ilsBlockMatrix A₁ A₂ := by
  rw [ibs3M_def, ibs3N_def, ilsBlockMatrix_def, fromBlocks3_sub]; simp

/-- Fourth inexact block-splitting decomposition `M₄ - N₄ = ilsBlockMatrix A₁ A₂`. -/
@[simp, grind =] theorem ibs4M_sub_ibs4N [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs4M A₁ A₂ Phat - ibs4N A₁ A₂ Phat = ilsBlockMatrix A₁ A₂ := by
  rw [ibs4M_def, ibs4N_def, ilsBlockMatrix_def, fromBlocks3_sub]; simp

section DetAndUnits

variable [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

variable (ι₁ ι₃) in
/-- Determinant of `ibs1M`: `(ibs1M ι₁ ι₃ Phat).det = Phat.det`. -/
@[simp, grind =] theorem det_ibs1M (Phat : Matrix ι₂ ι₂ ℝ) :
    (ibs1M ι₁ ι₃ Phat).det = Phat.det :=
  det_fromBlocks3_unit_upper 0 Phat 0

variable (ι₁) in
/-- Determinant of `ibs2M`: `(ibs2M ι₁ A₂ Phat).det = Phat.det`. -/
@[simp, grind =] theorem det_ibs2M (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    (ibs2M ι₁ A₂ Phat).det = Phat.det :=
  det_fromBlocks3_unit_upper 0 Phat A₂ᵀ

variable (ι₃) in
/-- Determinant of `ibs3M`: `(ibs3M ι₃ A₁ Phat).det = Phat.det`. -/
@[simp, grind =] theorem det_ibs3M (A₁ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    (ibs3M ι₃ A₁ Phat).det = Phat.det :=
  det_fromBlocks3_unit_upper A₁ Phat 0

/-- Determinant of `ibs4M`: `(ibs4M A₁ A₂ Phat).det = Phat.det`. -/
@[simp, grind =] theorem det_ibs4M (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) :
    (ibs4M A₁ A₂ Phat).det = Phat.det :=
  det_fromBlocks3_unit_upper A₁ Phat A₂ᵀ

/-- `ibs1M ι₁ ι₃ Phat` is invertible if and only if `Phat` is invertible. -/
@[simp, grind =] theorem isUnit_ibs1M_iff {Phat : Matrix ι₂ ι₂ ℝ} :
    IsUnit (ibs1M ι₁ ι₃ Phat) ↔ IsUnit Phat :=
  isUnit_fromBlocks3_unit_upper_iff 0 Phat 0

/-- `ibs2M ι₁ A₂ Phat` is invertible if and only if `Phat` is invertible. -/
@[simp, grind =] theorem isUnit_ibs2M_iff {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ} :
    IsUnit (ibs2M ι₁ A₂ Phat) ↔ IsUnit Phat :=
  isUnit_fromBlocks3_unit_upper_iff 0 Phat A₂ᵀ

/-- `ibs3M ι₃ A₁ Phat` is invertible if and only if `Phat` is invertible. -/
@[simp, grind =] theorem isUnit_ibs3M_iff {A₁ : Matrix ι₁ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ} :
    IsUnit (ibs3M ι₃ A₁ Phat) ↔ IsUnit Phat :=
  isUnit_fromBlocks3_unit_upper_iff A₁ Phat 0

/-- `ibs4M A₁ A₂ Phat` is invertible if and only if `Phat` is invertible. -/
@[simp, grind =] theorem isUnit_ibs4M_iff {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} :
    IsUnit (ibs4M A₁ A₂ Phat) ↔ IsUnit Phat :=
  isUnit_fromBlocks3_unit_upper_iff A₁ Phat A₂ᵀ

/-- `(ibs1M ι₁ ι₃ Phat, ibs1N A₁ A₂ Phat)` splits `ilsBlockMatrix A₁ A₂` when `IsUnit Phat`. -/
theorem isMatrixSplitting_ibs1 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    (ilsBlockMatrix A₁ A₂).IsMatrixSplitting (ibs1M ι₁ ι₃ Phat) (ibs1N A₁ A₂ Phat) :=
  isMatrixSplitting_iff.mpr ⟨isUnit_ibs1M_iff.mpr hP, (ibs1M_sub_ibs1N A₁ A₂ Phat).symm⟩

/-- `(ibs2M ι₁ A₂ Phat, ibs2N A₁ A₂ Phat)` splits `ilsBlockMatrix A₁ A₂` when `IsUnit Phat`. -/
theorem isMatrixSplitting_ibs2 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    (ilsBlockMatrix A₁ A₂).IsMatrixSplitting (ibs2M ι₁ A₂ Phat) (ibs2N A₁ A₂ Phat) :=
  isMatrixSplitting_iff.mpr ⟨isUnit_ibs2M_iff.mpr hP, (ibs2M_sub_ibs2N A₁ A₂ Phat).symm⟩

/-- `(ibs3M ι₃ A₁ Phat, ibs3N A₁ A₂ Phat)` splits `ilsBlockMatrix A₁ A₂` when `IsUnit Phat`. -/
theorem isMatrixSplitting_ibs3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    (ilsBlockMatrix A₁ A₂).IsMatrixSplitting (ibs3M ι₃ A₁ Phat) (ibs3N A₁ A₂ Phat) :=
  isMatrixSplitting_iff.mpr ⟨isUnit_ibs3M_iff.mpr hP, (ibs3M_sub_ibs3N A₁ A₂ Phat).symm⟩

/-- `(ibs4M A₁ A₂ Phat, ibs4N A₁ A₂ Phat)` splits `ilsBlockMatrix A₁ A₂` when `IsUnit Phat`. -/
theorem isMatrixSplitting_ibs4 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    (ilsBlockMatrix A₁ A₂).IsMatrixSplitting (ibs4M A₁ A₂ Phat) (ibs4N A₁ A₂ Phat) :=
  isMatrixSplitting_iff.mpr ⟨isUnit_ibs4M_iff.mpr hP, (ibs4M_sub_ibs4N A₁ A₂ Phat).symm⟩

/-- Positive-definite specialization of `isMatrixSplitting_ibs1`. -/
theorem isMatrixSplitting_ibs1_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : Phat.PosDef) :
    (ilsBlockMatrix A₁ A₂).IsMatrixSplitting (ibs1M ι₁ ι₃ Phat) (ibs1N A₁ A₂ Phat) :=
  isMatrixSplitting_ibs1 A₁ A₂ hP.isUnit

/-- Positive-definite specialization of `isMatrixSplitting_ibs2`. -/
theorem isMatrixSplitting_ibs2_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : Phat.PosDef) :
    (ilsBlockMatrix A₁ A₂).IsMatrixSplitting (ibs2M ι₁ A₂ Phat) (ibs2N A₁ A₂ Phat) :=
  isMatrixSplitting_ibs2 A₁ A₂ hP.isUnit

/-- Positive-definite specialization of `isMatrixSplitting_ibs3`. -/
theorem isMatrixSplitting_ibs3_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : Phat.PosDef) :
    (ilsBlockMatrix A₁ A₂).IsMatrixSplitting (ibs3M ι₃ A₁ Phat) (ibs3N A₁ A₂ Phat) :=
  isMatrixSplitting_ibs3 A₁ A₂ hP.isUnit

/-- Positive-definite specialization of `isMatrixSplitting_ibs4`. -/
theorem isMatrixSplitting_ibs4_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : Phat.PosDef) :
    (ilsBlockMatrix A₁ A₂).IsMatrixSplitting (ibs4M A₁ A₂ Phat) (ibs4N A₁ A₂ Phat) :=
  isMatrixSplitting_ibs4 A₁ A₂ hP.isUnit

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, the exact `BS1` pair splits `ilsBlockMatrix A₁ A₂`. -/
theorem isMatrixSplitting_bs1 {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    (ilsBlockMatrix A₁ A₂).IsMatrixSplitting (bs1M ι₃ A₁) (bs1N A₁ A₂) := by
  simpa using isMatrixSplitting_ibs1_of_posDef A₁ A₂ (posDef_transpose_mul_self_of_ils_posDef hspd)

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, the exact `BS2` pair splits `ilsBlockMatrix A₁ A₂`. -/
theorem isMatrixSplitting_bs2 {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    (ilsBlockMatrix A₁ A₂).IsMatrixSplitting (bs2M A₁ A₂) (bs2N A₁ A₂) := by
  simpa using isMatrixSplitting_ibs2_of_posDef A₁ A₂ (posDef_transpose_mul_self_of_ils_posDef hspd)

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, the exact `BS3` pair splits `ilsBlockMatrix A₁ A₂`. -/
theorem isMatrixSplitting_bs3 {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    (ilsBlockMatrix A₁ A₂).IsMatrixSplitting (bs3M ι₃ A₁) (bs3N ι₁ A₂) := by
  simpa using isMatrixSplitting_ibs3_of_posDef A₁ A₂ (posDef_transpose_mul_self_of_ils_posDef hspd)

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, the exact `BUT` pair splits `ilsBlockMatrix A₁ A₂`. -/
theorem isMatrixSplitting_but {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    (ilsBlockMatrix A₁ A₂).IsMatrixSplitting (butM A₁ A₂) (butN ι₁ A₂) := by
  simpa using isMatrixSplitting_ibs4_of_posDef A₁ A₂ (posDef_transpose_mul_self_of_ils_posDef hspd)

variable (ι₁ ι₃) in
/-- Explicit `3 × 3` block inverse of `ibs1M ι₁ ι₃ Phat` when `Phat` is invertible. -/
theorem ibs1M_inv {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    (ibs1M ι₁ ι₃ Phat)⁻¹ = fromBlocks3 1 0 0 0 Phat⁻¹ 0 0 0 1 := by
  simpa [ibs1M_def] using fromBlocks3_unit_upper_inv (0 : Matrix ι₁ ι₂ ℝ) hP (0 : Matrix ι₂ ι₃ ℝ)

variable (ι₁) in
/-- Explicit `3 × 3` block inverse of `ibs2M ι₁ A₂ Phat` when `Phat` is invertible. -/
theorem ibs2M_inv (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    (ibs2M ι₁ A₂ Phat)⁻¹ = fromBlocks3 1 0 0 0 Phat⁻¹ (-(Phat⁻¹ * A₂ᵀ)) 0 0 1 := by
  simpa [ibs2M_def] using fromBlocks3_unit_upper_inv (0 : Matrix ι₁ ι₂ ℝ) hP A₂ᵀ

variable (ι₃) in
/-- Explicit `3 × 3` block inverse of `ibs3M ι₃ A₁ Phat` when `Phat` is invertible. -/
theorem ibs3M_inv (A₁ : Matrix ι₁ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    (ibs3M ι₃ A₁ Phat)⁻¹ = fromBlocks3 1 (-(A₁ * Phat⁻¹)) 0 0 Phat⁻¹ 0 0 0 1 := by
  simpa [ibs3M_def] using fromBlocks3_unit_upper_inv A₁ hP (0 : Matrix ι₂ ι₃ ℝ)

/-- Explicit `3 × 3` block inverse of `ibs4M A₁ A₂ Phat` when `Phat` is invertible. -/
theorem ibs4M_inv (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) :
    (ibs4M A₁ A₂ Phat)⁻¹ =
      fromBlocks3 1 (-(A₁ * Phat⁻¹)) (A₁ * Phat⁻¹ * A₂ᵀ) 0 Phat⁻¹ (-(Phat⁻¹ * A₂ᵀ)) 0 0 1 := by
  simpa [ibs4M_def] using fromBlocks3_unit_upper_inv A₁ hP A₂ᵀ

end DetAndUnits

end InexactSplittingAlgebra

/-! ### 5. Stationary Iteration Matrices and Preconditioned `3 × 3` Block Matrices -/

section IterAndPrecondMatrices

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

/-- Stationary iteration matrix `G₁ = M₁⁻¹ N₁` of the `IBS1` method. -/
noncomputable def ibs1IterMatrix (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  splittingIterMatrix (ibs1M ι₁ ι₃ Phat) (ibs1N A₁ A₂ Phat)

/-- Stationary iteration matrix `G₂ = M₂⁻¹ N₂` of the `IBS2` method. -/
noncomputable def ibs2IterMatrix (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  splittingIterMatrix (ibs2M ι₁ A₂ Phat) (ibs2N A₁ A₂ Phat)

/-- Stationary iteration matrix `G₃ = M₃⁻¹ N₃` of the `IBS3` method. -/
noncomputable def ibs3IterMatrix (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  splittingIterMatrix (ibs3M ι₃ A₁ Phat) (ibs3N A₁ A₂ Phat)

/-- Stationary iteration matrix `G₄ = M₄⁻¹ N₄` of the `IBS4` method. -/
noncomputable def ibs4IterMatrix (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  splittingIterMatrix (ibs4M A₁ A₂ Phat) (ibs4N A₁ A₂ Phat)

/-- Definitional unfolding of `ibs1IterMatrix`. -/
theorem ibs1IterMatrix_def (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs1IterMatrix A₁ A₂ Phat = splittingIterMatrix (ibs1M ι₁ ι₃ Phat) (ibs1N A₁ A₂ Phat) := by rfl

/-- Definitional unfolding of `ibs2IterMatrix`. -/
theorem ibs2IterMatrix_def (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs2IterMatrix A₁ A₂ Phat = splittingIterMatrix (ibs2M ι₁ A₂ Phat) (ibs2N A₁ A₂ Phat) := by rfl

/-- Definitional unfolding of `ibs3IterMatrix`. -/
theorem ibs3IterMatrix_def (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs3IterMatrix A₁ A₂ Phat = splittingIterMatrix (ibs3M ι₃ A₁ Phat) (ibs3N A₁ A₂ Phat) := by rfl

/-- Definitional unfolding of `ibs4IterMatrix`. -/
theorem ibs4IterMatrix_def (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs4IterMatrix A₁ A₂ Phat = splittingIterMatrix (ibs4M A₁ A₂ Phat) (ibs4N A₁ A₂ Phat) := by rfl

/-- Left-preconditioned matrix `M₁⁻¹ A` associated with the `IBS1` preconditioner. -/
noncomputable def ibs1PrecondMatrix (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  (ibs1M ι₁ ι₃ Phat)⁻¹ * ilsBlockMatrix A₁ A₂

/-- Left-preconditioned matrix `M₂⁻¹ A` associated with the `IBS2` preconditioner. -/
noncomputable def ibs2PrecondMatrix (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  (ibs2M ι₁ A₂ Phat)⁻¹ * ilsBlockMatrix A₁ A₂

/-- Left-preconditioned matrix `M₃⁻¹ A` associated with the `IBS3` preconditioner. -/
noncomputable def ibs3PrecondMatrix (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  (ibs3M ι₃ A₁ Phat)⁻¹ * ilsBlockMatrix A₁ A₂

/-- Left-preconditioned matrix `M₄⁻¹ A` associated with the `IBS4` preconditioner. -/
noncomputable def ibs4PrecondMatrix (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  (ibs4M A₁ A₂ Phat)⁻¹ * ilsBlockMatrix A₁ A₂

/-- Definitional unfolding of `ibs1PrecondMatrix`. -/
theorem ibs1PrecondMatrix_def (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs1PrecondMatrix A₁ A₂ Phat = (ibs1M ι₁ ι₃ Phat)⁻¹ * ilsBlockMatrix A₁ A₂ := by rfl

/-- Definitional unfolding of `ibs2PrecondMatrix`. -/
theorem ibs2PrecondMatrix_def (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs2PrecondMatrix A₁ A₂ Phat = (ibs2M ι₁ A₂ Phat)⁻¹ * ilsBlockMatrix A₁ A₂ := by rfl

/-- Definitional unfolding of `ibs3PrecondMatrix`. -/
theorem ibs3PrecondMatrix_def (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs3PrecondMatrix A₁ A₂ Phat = (ibs3M ι₃ A₁ Phat)⁻¹ * ilsBlockMatrix A₁ A₂ := by rfl

/-- Definitional unfolding of `ibs4PrecondMatrix`. -/
theorem ibs4PrecondMatrix_def (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs4PrecondMatrix A₁ A₂ Phat = (ibs4M A₁ A₂ Phat)⁻¹ * ilsBlockMatrix A₁ A₂ := by rfl

/-- Residual identity `1 - G₁ = M₁⁻¹ A` for `IBS1` under `IsUnit Phat`. -/
theorem one_sub_ibs1IterMatrix (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    1 - ibs1IterMatrix A₁ A₂ Phat = ibs1PrecondMatrix A₁ A₂ Phat := by
  rw [ibs1IterMatrix_def, ibs1PrecondMatrix_def,
    one_sub_splittingIterMatrix (isMatrixSplitting_ibs1 A₁ A₂ hP)]

/-- Residual identity `1 - G₂ = M₂⁻¹ A` for `IBS2` under `IsUnit Phat`. -/
theorem one_sub_ibs2IterMatrix (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    1 - ibs2IterMatrix A₁ A₂ Phat = ibs2PrecondMatrix A₁ A₂ Phat := by
  rw [ibs2IterMatrix_def, ibs2PrecondMatrix_def,
    one_sub_splittingIterMatrix (isMatrixSplitting_ibs2 A₁ A₂ hP)]

/-- Residual identity `1 - G₃ = M₃⁻¹ A` for `IBS3` under `IsUnit Phat`. -/
theorem one_sub_ibs3IterMatrix (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    1 - ibs3IterMatrix A₁ A₂ Phat = ibs3PrecondMatrix A₁ A₂ Phat := by
  rw [ibs3IterMatrix_def, ibs3PrecondMatrix_def,
    one_sub_splittingIterMatrix (isMatrixSplitting_ibs3 A₁ A₂ hP)]

/-- Residual identity `1 - G₄ = M₄⁻¹ A` for `IBS4` under `IsUnit Phat`. -/
theorem one_sub_ibs4IterMatrix (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    1 - ibs4IterMatrix A₁ A₂ Phat = ibs4PrecondMatrix A₁ A₂ Phat := by
  rw [ibs4IterMatrix_def, ibs4PrecondMatrix_def,
    one_sub_splittingIterMatrix (isMatrixSplitting_ibs4 A₁ A₂ hP)]

/-- Invertibility of `ibs1PrecondMatrix A₁ A₂ Phat` under `IsUnit Phat` and
`IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂)`. -/
theorem isUnit_ibs1PrecondMatrix {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (hA : IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂)) :
    IsUnit (ibs1PrecondMatrix A₁ A₂ Phat) :=
  (isUnit_nonsing_inv_iff.mpr (isUnit_ibs1M_iff.mpr hP)).mul (isUnit_ilsBlockMatrix_iff.mpr hA)

/-- Invertibility of `ibs2PrecondMatrix A₁ A₂ Phat` under `IsUnit Phat` and
`IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂)`. -/
theorem isUnit_ibs2PrecondMatrix {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (hA : IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂)) :
    IsUnit (ibs2PrecondMatrix A₁ A₂ Phat) :=
  (isUnit_nonsing_inv_iff.mpr (isUnit_ibs2M_iff.mpr hP)).mul (isUnit_ilsBlockMatrix_iff.mpr hA)

/-- Invertibility of `ibs3PrecondMatrix A₁ A₂ Phat` under `IsUnit Phat` and
`IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂)`. -/
theorem isUnit_ibs3PrecondMatrix {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (hA : IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂)) :
    IsUnit (ibs3PrecondMatrix A₁ A₂ Phat) :=
  (isUnit_nonsing_inv_iff.mpr (isUnit_ibs3M_iff.mpr hP)).mul (isUnit_ilsBlockMatrix_iff.mpr hA)

/-- Invertibility of `ibs4PrecondMatrix A₁ A₂ Phat` under `IsUnit Phat` and
`IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂)`. -/
theorem isUnit_ibs4PrecondMatrix {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (hA : IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂)) :
    IsUnit (ibs4PrecondMatrix A₁ A₂ Phat) :=
  (isUnit_nonsing_inv_iff.mpr (isUnit_ibs4M_iff.mpr hP)).mul (isUnit_ilsBlockMatrix_iff.mpr hA)

/-- Positive-definite specialization of `isUnit_ibs1PrecondMatrix`. -/
theorem isUnit_ibs1PrecondMatrix_of_posDef {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    IsUnit (ibs1PrecondMatrix A₁ A₂ Phat) :=
  isUnit_ibs1PrecondMatrix hP.isUnit hspd.isUnit

/-- Positive-definite specialization of `isUnit_ibs2PrecondMatrix`. -/
theorem isUnit_ibs2PrecondMatrix_of_posDef {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    IsUnit (ibs2PrecondMatrix A₁ A₂ Phat) :=
  isUnit_ibs2PrecondMatrix hP.isUnit hspd.isUnit

/-- Positive-definite specialization of `isUnit_ibs3PrecondMatrix`. -/
theorem isUnit_ibs3PrecondMatrix_of_posDef {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    IsUnit (ibs3PrecondMatrix A₁ A₂ Phat) :=
  isUnit_ibs3PrecondMatrix hP.isUnit hspd.isUnit

/-- Positive-definite specialization of `isUnit_ibs4PrecondMatrix`. -/
theorem isUnit_ibs4PrecondMatrix_of_posDef {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    IsUnit (ibs4PrecondMatrix A₁ A₂ Phat) :=
  isUnit_ibs4PrecondMatrix hP.isUnit hspd.isUnit

/-- Explicit `3 × 3` block structure of `ibs1PrecondMatrix A₁ A₂ Phat` under `IsUnit Phat`. -/
theorem ibs1PrecondMatrix_eq_fromBlocks3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    ibs1PrecondMatrix A₁ A₂ Phat =
      fromBlocks3 1 A₁ 0 0 (Phat⁻¹ * (A₁ᵀ * A₁)) (Phat⁻¹ * A₂ᵀ) 0 A₂ 1 := by
  rw [ibs1PrecondMatrix_def, ibs1M_inv ι₁ ι₃ hP, ilsBlockMatrix_def, fromBlocks3_mul]; simp

/-- Explicit `3 × 3` block structure of `ibs2PrecondMatrix A₁ A₂ Phat` under `IsUnit Phat`. -/
theorem ibs2PrecondMatrix_eq_fromBlocks3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    ibs2PrecondMatrix A₁ A₂ Phat =
      fromBlocks3 1 A₁ 0 0 (Phat⁻¹ * (A₁ᵀ * A₁ - A₂ᵀ * A₂)) 0 0 A₂ 1 := by
  rw [ibs2PrecondMatrix_def, ibs2M_inv ι₁ A₂ hP, ilsBlockMatrix_def, fromBlocks3_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, Matrix.neg_mul]
  rw [fromBlocks3_ext_iff]
  refine ⟨rfl, rfl, rfl, rfl, ?_, add_neg_cancel _, rfl, rfl, rfl⟩
  rw [Matrix.mul_sub, Matrix.mul_assoc, sub_eq_add_neg]

/-- Explicit `3 × 3` block structure of `ibs3PrecondMatrix A₁ A₂ Phat` under `IsUnit Phat`. -/
theorem ibs3PrecondMatrix_eq_fromBlocks3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    ibs3PrecondMatrix A₁ A₂ Phat =
      fromBlocks3 1 (A₁ * (1 - Phat⁻¹ * (A₁ᵀ * A₁))) (-(A₁ * Phat⁻¹ * A₂ᵀ))
        0 (Phat⁻¹ * (A₁ᵀ * A₁)) (Phat⁻¹ * A₂ᵀ) 0 A₂ 1 := by
  rw [ibs3PrecondMatrix_def, ibs3M_inv ι₃ A₁ hP, ilsBlockMatrix_def, fromBlocks3_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, Matrix.neg_mul]
  rw [fromBlocks3_ext_iff]
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, sub_eq_add_neg]

/-- Explicit `3 × 3` block structure of `ibs4PrecondMatrix A₁ A₂ Phat` under `IsUnit Phat`. -/
theorem ibs4PrecondMatrix_eq_fromBlocks3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    ibs4PrecondMatrix A₁ A₂ Phat =
      fromBlocks3 1 (A₁ * (1 - Phat⁻¹ * (A₁ᵀ * A₁ - A₂ᵀ * A₂))) 0
        0 (Phat⁻¹ * (A₁ᵀ * A₁ - A₂ᵀ * A₂)) 0 0 A₂ 1 := by
  rw [ibs4PrecondMatrix_def, ibs4M_inv A₁ A₂ hP, ilsBlockMatrix_def, fromBlocks3_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, Matrix.neg_mul]
  rw [fromBlocks3_ext_iff]
  refine ⟨rfl, ?_, neg_add_cancel _, rfl, ?_, add_neg_cancel _, rfl, rfl, rfl⟩
  · rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]; abel
  · rw [Matrix.mul_sub, Matrix.mul_assoc, sub_eq_add_neg]

/-- Action of `ibs1PrecondMatrix A₁ A₂ Phat` on a `3`-block real vector under `IsUnit Phat`. -/
theorem ibs1PrecondMatrix_mulVec_vec3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    ibs1PrecondMatrix A₁ A₂ Phat *ᵥ vec3 x y z =
      vec3 (x + A₁ *ᵥ y) ((Phat⁻¹ * (A₁ᵀ * A₁)) *ᵥ y + (Phat⁻¹ * A₂ᵀ) *ᵥ z) (A₂ *ᵥ y + z) := by
  rw [ibs1PrecondMatrix_eq_fromBlocks3 A₁ A₂ hP, fromBlocks3_mulVec_vec3]; simp

/-- Action of complexified `ibs1PrecondMatrix` on a `3`-block complex vector under `IsUnit Phat`. -/
theorem ibs1PrecondMatrix_map_ofReal_mulVec_vec3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (x : ι₁ → ℂ) (y : ι₂ → ℂ) (z : ι₃ → ℂ) :
    (ibs1PrecondMatrix A₁ A₂ Phat).map Complex.ofReal *ᵥ vec3 x y z =
      vec3 (x + A₁.map Complex.ofReal *ᵥ y)
        ((Phat⁻¹ * (A₁ᵀ * A₁)).map Complex.ofReal *ᵥ y +
          (Phat⁻¹ * A₂ᵀ).map Complex.ofReal *ᵥ z)
        (A₂.map Complex.ofReal *ᵥ y + z) := by
  rw [ibs1PrecondMatrix_eq_fromBlocks3 A₁ A₂ hP, fromBlocks3_map_ofReal_mulVec_vec3]; simp

/-- Action of `ibs2PrecondMatrix A₁ A₂ Phat` on a `3`-block real vector under `IsUnit Phat`. -/
theorem ibs2PrecondMatrix_mulVec_vec3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    ibs2PrecondMatrix A₁ A₂ Phat *ᵥ vec3 x y z =
      vec3 (x + A₁ *ᵥ y) ((Phat⁻¹ * (A₁ᵀ * A₁ - A₂ᵀ * A₂)) *ᵥ y) (A₂ *ᵥ y + z) := by
  rw [ibs2PrecondMatrix_eq_fromBlocks3 A₁ A₂ hP, fromBlocks3_mulVec_vec3]; simp

/-- Action of complexified `ibs2PrecondMatrix` on a `3`-block complex vector under `IsUnit Phat`. -/
theorem ibs2PrecondMatrix_map_ofReal_mulVec_vec3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (x : ι₁ → ℂ) (y : ι₂ → ℂ) (z : ι₃ → ℂ) :
    (ibs2PrecondMatrix A₁ A₂ Phat).map Complex.ofReal *ᵥ vec3 x y z =
      vec3 (x + A₁.map Complex.ofReal *ᵥ y)
        ((Phat⁻¹ * (A₁ᵀ * A₁ - A₂ᵀ * A₂)).map Complex.ofReal *ᵥ y)
        (A₂.map Complex.ofReal *ᵥ y + z) := by
  rw [ibs2PrecondMatrix_eq_fromBlocks3 A₁ A₂ hP, fromBlocks3_map_ofReal_mulVec_vec3]; simp

/-- Action of `ibs3PrecondMatrix A₁ A₂ Phat` on a `3`-block real vector under `IsUnit Phat`. -/
theorem ibs3PrecondMatrix_mulVec_vec3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    ibs3PrecondMatrix A₁ A₂ Phat *ᵥ vec3 x y z =
      vec3 (x + (A₁ * (1 - Phat⁻¹ * (A₁ᵀ * A₁))) *ᵥ y - (A₁ * Phat⁻¹ * A₂ᵀ) *ᵥ z)
        ((Phat⁻¹ * (A₁ᵀ * A₁)) *ᵥ y + (Phat⁻¹ * A₂ᵀ) *ᵥ z)
        (A₂ *ᵥ y + z) := by
  rw [ibs3PrecondMatrix_eq_fromBlocks3 A₁ A₂ hP, fromBlocks3_mulVec_vec3]
  simp [neg_mulVec, sub_eq_add_neg]

/-- Action of complexified `ibs3PrecondMatrix` on a `3`-block complex vector under `IsUnit Phat`. -/
theorem ibs3PrecondMatrix_map_ofReal_mulVec_vec3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (x : ι₁ → ℂ) (y : ι₂ → ℂ) (z : ι₃ → ℂ) :
    (ibs3PrecondMatrix A₁ A₂ Phat).map Complex.ofReal *ᵥ vec3 x y z =
      vec3 (x + (A₁ * (1 - Phat⁻¹ * (A₁ᵀ * A₁))).map Complex.ofReal *ᵥ y -
          (A₁ * Phat⁻¹ * A₂ᵀ).map Complex.ofReal *ᵥ z)
        ((Phat⁻¹ * (A₁ᵀ * A₁)).map Complex.ofReal *ᵥ y +
          (Phat⁻¹ * A₂ᵀ).map Complex.ofReal *ᵥ z)
        (A₂.map Complex.ofReal *ᵥ y + z) := by
  rw [ibs3PrecondMatrix_eq_fromBlocks3 A₁ A₂ hP, fromBlocks3_map_ofReal_mulVec_vec3]
  simp [map_ofReal_neg, neg_mulVec, sub_eq_add_neg]

/-- Action of `ibs4PrecondMatrix A₁ A₂ Phat` on a `3`-block real vector under `IsUnit Phat`. -/
theorem ibs4PrecondMatrix_mulVec_vec3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (z : ι₃ → ℝ) :
    ibs4PrecondMatrix A₁ A₂ Phat *ᵥ vec3 x y z =
      vec3 (x + (A₁ * (1 - Phat⁻¹ * (A₁ᵀ * A₁ - A₂ᵀ * A₂))) *ᵥ y)
        ((Phat⁻¹ * (A₁ᵀ * A₁ - A₂ᵀ * A₂)) *ᵥ y)
        (A₂ *ᵥ y + z) := by
  rw [ibs4PrecondMatrix_eq_fromBlocks3 A₁ A₂ hP, fromBlocks3_mulVec_vec3]; simp

/-- Action of complexified `ibs4PrecondMatrix` on a `3`-block complex vector under `IsUnit Phat`. -/
theorem ibs4PrecondMatrix_map_ofReal_mulVec_vec3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (x : ι₁ → ℂ) (y : ι₂ → ℂ) (z : ι₃ → ℂ) :
    (ibs4PrecondMatrix A₁ A₂ Phat).map Complex.ofReal *ᵥ vec3 x y z =
      vec3 (x + (A₁ * (1 - Phat⁻¹ * (A₁ᵀ * A₁ - A₂ᵀ * A₂))).map Complex.ofReal *ᵥ y)
        ((Phat⁻¹ * (A₁ᵀ * A₁ - A₂ᵀ * A₂)).map Complex.ofReal *ᵥ y)
        (A₂.map Complex.ofReal *ᵥ y + z) := by
  rw [ibs4PrecondMatrix_eq_fromBlocks3 A₁ A₂ hP, fromBlocks3_map_ofReal_mulVec_vec3]; simp

/-- Complex eigenpair equation for `ibs1PrecondMatrix` in generalized form `A v = μ • (M₁ v)`. -/
theorem ibs1PrecondMatrix_map_ofReal_mulVec_eq_smul_iff (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (μ : ℂ) (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℂ) :
    (ibs1PrecondMatrix A₁ A₂ Phat).map Complex.ofReal *ᵥ v = μ • v ↔
      (ilsBlockMatrix A₁ A₂).map Complex.ofReal *ᵥ v =
        μ • ((ibs1M ι₁ ι₃ Phat).map Complex.ofReal *ᵥ v) :=
  inv_mul_map_ofReal_mulVec_eq_smul_iff (isUnit_ibs1M_iff.mpr hP) μ v

/-- Complex eigenpair equation for `ibs2PrecondMatrix` in generalized form `A v = μ • (M₂ v)`. -/
theorem ibs2PrecondMatrix_map_ofReal_mulVec_eq_smul_iff (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (μ : ℂ) (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℂ) :
    (ibs2PrecondMatrix A₁ A₂ Phat).map Complex.ofReal *ᵥ v = μ • v ↔
      (ilsBlockMatrix A₁ A₂).map Complex.ofReal *ᵥ v =
        μ • ((ibs2M ι₁ A₂ Phat).map Complex.ofReal *ᵥ v) :=
  inv_mul_map_ofReal_mulVec_eq_smul_iff (isUnit_ibs2M_iff.mpr hP) μ v

/-- Complex eigenpair equation for `ibs3PrecondMatrix` in generalized form `A v = μ • (M₃ v)`. -/
theorem ibs3PrecondMatrix_map_ofReal_mulVec_eq_smul_iff (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (μ : ℂ) (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℂ) :
    (ibs3PrecondMatrix A₁ A₂ Phat).map Complex.ofReal *ᵥ v = μ • v ↔
      (ilsBlockMatrix A₁ A₂).map Complex.ofReal *ᵥ v =
        μ • ((ibs3M ι₃ A₁ Phat).map Complex.ofReal *ᵥ v) :=
  inv_mul_map_ofReal_mulVec_eq_smul_iff (isUnit_ibs3M_iff.mpr hP) μ v

/-- Complex eigenpair equation for `ibs4PrecondMatrix` in generalized form `A v = μ • (M₄ v)`. -/
theorem ibs4PrecondMatrix_map_ofReal_mulVec_eq_smul_iff (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (μ : ℂ) (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℂ) :
    (ibs4PrecondMatrix A₁ A₂ Phat).map Complex.ofReal *ᵥ v = μ • v ↔
      (ilsBlockMatrix A₁ A₂).map Complex.ofReal *ᵥ v =
        μ • ((ibs4M A₁ A₂ Phat).map Complex.ofReal *ᵥ v) :=
  inv_mul_map_ofReal_mulVec_eq_smul_iff (isUnit_ibs4M_iff.mpr hP) μ v

end IterAndPrecondMatrices

end Papers.arxiv_2603_00419
