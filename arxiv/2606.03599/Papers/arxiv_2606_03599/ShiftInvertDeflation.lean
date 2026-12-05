module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingkai Zhang, Xing-Long Lyu, Tiexiang Li,
   Wen-Wei Lin, "An Efficient Parity-Blocked Method for Band-Structure Computation of 3D
   Anisotropic Phononic Crystals", arXiv:2606.03599v1, https://arxiv.org/abs/2606.03599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2606_03599.BodyDiagShiftSymbols
public import Papers.arxiv_2606_03599.Defs
public import Papers.arxiv_2606_03599.ParityBlocking

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith

/-!
# Shift-Invert Positivity and Abstract Spectral Deflation

Formalization of the shift-invert Hermitian positive-definite operator `(A + δ M)` for general and
parity-block generalized eigenvalue problems, together with the abstract rank-deficiency deflation
`A_def = A + d₀ M Q₀ Q₀ᴴ M`, spectral equivalence, and Gram–Schmidt `M`-orthonormal basis matrix
existence.

## Main declarations

- Shift-invert operators: `Papers.arxiv_2606_03599.shiftedStiffMat`,
  `Papers.arxiv_2606_03599.isHermitian_shiftedStiffMat`,
  `Papers.arxiv_2606_03599.posDef_shiftedStiffMat`,
  `Papers.arxiv_2606_03599.isUnit_shiftedStiffMat`,
  `Papers.arxiv_2606_03599.isGeneralizedEigenpair_shiftedStiffMat_iff`,
  `Papers.arxiv_2606_03599.shiftInvert_mulVec_of_isGeneralizedEigenpair`,
  `Papers.arxiv_2606_03599.posDef_discreteStiffMat_shifted`,
  `Papers.arxiv_2606_03599.posDef_reducedBlockMat_shifted`.
- Abstract deflation and Gram–Schmidt basis existence:
  `Papers.arxiv_2606_03599.deflatedStiffMat`,
  `Papers.arxiv_2606_03599.isHermitian_deflatedStiffMat`,
  `Papers.arxiv_2606_03599.deflatedStiffMat_mulVec_of_mem_range`,
  `Papers.arxiv_2606_03599.deflatedStiffMat_mulVec_of_orthogonal`,
  `Papers.arxiv_2606_03599.isGeneralizedEigenpair_deflatedStiffMat_iff_of_ne_zero_ne`,
  `Papers.arxiv_2606_03599.not_isGeneralizedEigenpair_zero_of_posDef`,
  `Papers.arxiv_2606_03599.posDef_deflatedStiffMat`,
  `Papers.arxiv_2606_03599.exists_orthonormalBasis_matrix_of_posDef`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Sections 6.1 and 6.2
  (`\label{eq:impl_gep_unified}`–`\label{eq:gamma_deflation_sector_main}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex
open scoped ComplexOrder

/-! ### 1. Shift-Invert Operators and Positive Definiteness -/

section ShiftInvert

/-- Shift-invert Hermitian system matrix `A + δ M` for shift `δ : ℝ`. -/
def shiftedStiffMat {ι : Type*} (A M : Matrix ι ι ℂ) (δ : ℝ) : Matrix ι ι ℂ :=
  A + (δ : ℂ) • M
/-- Definitional unfolding of `shiftedStiffMat`. -/
lemma shiftedStiffMat_def {ι : Type*} (A M : Matrix ι ι ℂ) (δ : ℝ) :
    shiftedStiffMat A M δ = A + (δ : ℂ) • M := by rfl
/-- Entrywise evaluation of `shiftedStiffMat`. -/
@[simp] lemma shiftedStiffMat_apply {ι : Type*} (A M : Matrix ι ι ℂ) (δ : ℝ)
    (i j : ι) : shiftedStiffMat A M δ i j = A i j + (δ : ℂ) * M i j := by rfl

/-- If `A` and `M` are Hermitian, then `shiftedStiffMat A M δ` is Hermitian. -/
theorem isHermitian_shiftedStiffMat {ι : Type*} {A M : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hM : M.IsHermitian) (δ : ℝ) : (shiftedStiffMat A M δ).IsHermitian := by
  change (shiftedStiffMat A M δ)ᴴ = shiftedStiffMat A M δ
  rw [shiftedStiffMat_def, Matrix.conjTranspose_add, hA.eq, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, hM.eq]

/-- When `A.PosSemidef`, `M.PosDef`, and `0 < δ`, the shifted operator `A + δ M` is positive
definite. -/
theorem posDef_shiftedStiffMat {ι : Type*} [Finite ι] {A M : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hM : M.PosDef) {δ : ℝ} (hd : 0 < δ) :
    (shiftedStiffMat A M δ).PosDef := by
  let := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_shiftedStiffMat hA.isHermitian hM.isHermitian δ) fun x hx ↦ ?_
  rw [shiftedStiffMat_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  exact add_pos_of_nonneg_of_pos (hA.dotProduct_mulVec_nonneg x)
    (mul_pos (Complex.zero_lt_real.mpr hd) (hM.dotProduct_mulVec_pos hx))

/-- When `A.PosSemidef`, `M.PosDef`, and `0 < δ`, `shiftedStiffMat A M δ` is invertible. -/
theorem isUnit_shiftedStiffMat {ι : Type*} [Fintype ι] [DecidableEq ι] {A M : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hM : M.PosDef) {δ : ℝ} (hd : 0 < δ) : IsUnit (shiftedStiffMat A M δ) :=
  let h := posDef_shiftedStiffMat hA hM hd
  h.posSemidef.posDef_iff_isUnit.mp h

/-- Generalized eigenpair spectral shift: `IsGeneralizedEigenpair (A + δ M) M (lam + δ) v ↔
IsGeneralizedEigenpair A M lam v`. -/
theorem isGeneralizedEigenpair_shiftedStiffMat_iff {ι : Type*} [Fintype ι]
    (A M : Matrix ι ι ℂ) (δ : ℝ) (lam : ℂ) (v : ι → ℂ) :
    IsGeneralizedEigenpair (shiftedStiffMat A M δ) M (lam + (δ : ℂ)) v ↔
      IsGeneralizedEigenpair A M lam v := by
  simp only [isGeneralizedEigenpair_iff, shiftedStiffMat_def, Matrix.add_mulVec,
    Matrix.smul_mulVec, add_smul]
  constructor <;> rintro ⟨hv, h⟩ <;> exact ⟨hv, by linear_combination h⟩

/-- Shift-invert operator action: if `A *ᵥ v = lam • (M *ᵥ v)` and `lam + δ ≠ 0`, then
`(A + δ M)⁻¹ * M *ᵥ v = (lam + δ)⁻¹ • v`. -/
theorem shiftInvert_mulVec_of_isGeneralizedEigenpair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι ℂ} {δ : ℝ} (hS : IsUnit (shiftedStiffMat A M δ))
    {lam : ℂ} {v : ι → ℂ} (hlam : lam + (δ : ℂ) ≠ 0) (hv : IsGeneralizedEigenpair A M lam v) :
    ((shiftedStiffMat A M δ)⁻¹ * M) *ᵥ v = (lam + (δ : ℂ))⁻¹ • v := by
  have hv' := (isGeneralizedEigenpair_shiftedStiffMat_iff A M δ lam v).mpr hv
  rw [isGeneralizedEigenpair_iff] at hv'
  have hSinv := congrArg ((shiftedStiffMat A M δ)⁻¹ *ᵥ ·) hv'.2
  have hmul : (shiftedStiffMat A M δ)⁻¹ * shiftedStiffMat A M δ = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS)
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_smul] at hSinv
  have hsmul := congrArg ((lam + (δ : ℂ))⁻¹ • ·) hSinv.symm
  rwa [smul_smul, inv_mul_cancel₀ hlam, one_smul, Matrix.mulVec_mulVec] at hsmul

/-- Full-space shift-invert matrix `A_h(φ) + δ M_h` is positive definite when `C_h.PosSemidef`,
`M_h.PosDef`, and `0 < δ`. -/
theorem posDef_discreteStiffMat_shifted (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (h φ : Fin 3 → ℝ) {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ}
    (hC : C_h.PosSemidef) {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ}
    (hM : M_h.PosDef) {δ : ℝ} (hd : 0 < δ) :
    (shiftedStiffMat (discreteStiffMat n₁ n₂ n₃ A_lat h φ C_h) M_h δ).PosDef :=
  posDef_shiftedStiffMat (posSemidef_discreteStiffMat n₁ n₂ n₃ A_lat h φ hC) hM hd

/-- Parity-block shift-invert matrix `A_{σ,h}(φ) + δ M_{σ,h}` is positive definite when
`C_h.PosSemidef`, `M_h.PosDef`, `Qσᴴ * Qσ = 1`, and `0 < δ`. -/
theorem posDef_reducedBlockMat_shifted (n₁ n₂ n₃ : ℕ) {κ : Type*} [Finite κ] [DecidableEq κ]
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : C_h.PosSemidef)
    {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ} (hM : M_h.PosDef)
    {Qσ : Matrix (VelIdx n₁ n₂ n₃) κ ℂ} (hQσ : Qσᴴ * Qσ = 1) {δ : ℝ} (hd : 0 < δ) :
    (shiftedStiffMat (reducedBlockMat (discreteStiffMat n₁ n₂ n₃ A_lat h φ C_h) Qσ)
      (reducedBlockMat M_h Qσ) δ).PosDef := by
  let := Fintype.ofFinite κ
  have hinj : Function.Injective Qσ.mulVec := by
    intro y₁ y₂ heq
    calc y₁ = (Qσᴴ * Qσ) *ᵥ y₁ := by rw [hQσ, Matrix.one_mulVec]
      _ = Qσᴴ *ᵥ (Qσ *ᵥ y₂) := by rw [← Matrix.mulVec_mulVec, heq]
      _ = y₂ := by rw [Matrix.mulVec_mulVec, hQσ, Matrix.one_mulVec]
  have hAσ : (reducedBlockMat (discreteStiffMat n₁ n₂ n₃ A_lat h φ C_h) Qσ).PosSemidef :=
    reducedBlockMat_def _ Qσ ▸
      (posSemidef_discreteStiffMat n₁ n₂ n₃ A_lat h φ hC).conjTranspose_mul_mul_same Qσ
  have hMσ : (reducedBlockMat M_h Qσ).PosDef :=
    reducedBlockMat_def M_h Qσ ▸ hM.conjTranspose_mul_mul_same hinj
  exact posDef_shiftedStiffMat hAσ hMσ hd

end ShiftInvert

/-! ### 2. Abstract Spectral Deflation -/

section Deflation

/-- Rank-deficiency deflation `A_def = A + d₀ • (M * Q₀ * Q₀ᴴ * M)`. -/
def deflatedStiffMat {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A M : Matrix ι ι ℂ) (Q₀ : Matrix ι κ ℂ) (d₀ : ℝ) : Matrix ι ι ℂ :=
  A + (d₀ : ℂ) • (M * Q₀ * Q₀ᴴ * M)
/-- Definitional unfolding of `deflatedStiffMat`. -/
lemma deflatedStiffMat_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A M : Matrix ι ι ℂ) (Q₀ : Matrix ι κ ℂ) (d₀ : ℝ) :
    deflatedStiffMat A M Q₀ d₀ = A + (d₀ : ℂ) • (M * Q₀ * Q₀ᴴ * M) := by rfl
/-- Entrywise evaluation of `deflatedStiffMat`. -/
@[simp] lemma deflatedStiffMat_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A M : Matrix ι ι ℂ) (Q₀ : Matrix ι κ ℂ) (d₀ : ℝ) (i j : ι) :
    deflatedStiffMat A M Q₀ d₀ i j = (A + (d₀ : ℂ) • (M * Q₀ * Q₀ᴴ * M)) i j := by rfl

/-- If `A` and `M` are Hermitian, then `deflatedStiffMat A M Q₀ d₀` is Hermitian. -/
theorem isHermitian_deflatedStiffMat {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A M : Matrix ι ι ℂ} (hA : A.IsHermitian) (hM : M.IsHermitian)
    (Q₀ : Matrix ι κ ℂ) (d₀ : ℝ) : (deflatedStiffMat A M Q₀ d₀).IsHermitian := by
  change (deflatedStiffMat A M Q₀ d₀)ᴴ = deflatedStiffMat A M Q₀ d₀
  rw [deflatedStiffMat_def, Matrix.conjTranspose_add, hA.eq, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]

/-- On `range Q₀.mulVecLin`, `deflatedStiffMat` sends `v` to `d₀ • M *ᵥ v`. -/
theorem deflatedStiffMat_mulVec_of_mem_range {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {A M : Matrix ι ι ℂ} {Q₀ : Matrix ι κ ℂ} (d₀ : ℝ)
    (hAQ : A * Q₀ = 0) (hQMQ : Q₀ᴴ * M * Q₀ = 1)
    {v : ι → ℂ} (hv : v ∈ LinearMap.range Q₀.mulVecLin) :
    deflatedStiffMat A M Q₀ d₀ *ᵥ v = (d₀ : ℂ) • (M *ᵥ v) := by
  rcases hv with ⟨y, rfl⟩
  have hmul : (M * Q₀ * Q₀ᴴ * M) * Q₀ = M * Q₀ := by
    calc _ = M * Q₀ * (Q₀ᴴ * M * Q₀) := by simp only [Matrix.mul_assoc]
      _ = M * Q₀ := by rw [hQMQ, Matrix.mul_one]
  rw [Matrix.mulVecLin_apply, deflatedStiffMat_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_mulVec, hAQ, Matrix.zero_mulVec, zero_add, Matrix.mulVec_mulVec, hmul,
    ← Matrix.mulVec_mulVec]

/-- Every nonzero vector in `range Q₀.mulVecLin` is a generalized eigenvector of
`deflatedStiffMat A M Q₀ d₀` with generalized eigenvalue `d₀`. -/
theorem isGeneralizedEigenpair_deflatedStiffMat_of_mem_range {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {A M : Matrix ι ι ℂ} {Q₀ : Matrix ι κ ℂ} (d₀ : ℝ)
    (hAQ : A * Q₀ = 0) (hQMQ : Q₀ᴴ * M * Q₀ = 1) {v : ι → ℂ} (hv_ne : v ≠ 0)
    (hv : v ∈ LinearMap.range Q₀.mulVecLin) :
    IsGeneralizedEigenpair (deflatedStiffMat A M Q₀ d₀) M (d₀ : ℂ) v := by
  rw [isGeneralizedEigenpair_iff]
  exact ⟨hv_ne, deflatedStiffMat_mulVec_of_mem_range d₀ hAQ hQMQ hv⟩

/-- On `{v | Q₀ᴴ *ᵥ (M *ᵥ v) = 0}`, `deflatedStiffMat` agrees with `A`. -/
theorem deflatedStiffMat_mulVec_of_orthogonal {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A M : Matrix ι ι ℂ} {Q₀ : Matrix ι κ ℂ} (d₀ : ℝ)
    {v : ι → ℂ} (hv : Q₀ᴴ *ᵥ (M *ᵥ v) = 0) : deflatedStiffMat A M Q₀ d₀ *ᵥ v = A *ᵥ v := by
  rw [deflatedStiffMat_def, Matrix.add_mulVec, Matrix.smul_mulVec]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, smul_zero, add_zero]

/-- Generalized eigenpairs on `{v | Q₀ᴴ *ᵥ (M *ᵥ v) = 0}` are unchanged by deflation. -/
theorem isGeneralizedEigenpair_deflatedStiffMat_iff_of_orthogonal {ι κ : Type*}
    [Fintype ι] [Fintype κ] {A M : Matrix ι ι ℂ} {Q₀ : Matrix ι κ ℂ} (d₀ : ℝ)
    {v : ι → ℂ} (hv : Q₀ᴴ *ᵥ (M *ᵥ v) = 0) (lam : ℂ) :
    IsGeneralizedEigenpair (deflatedStiffMat A M Q₀ d₀) M lam v ↔
      IsGeneralizedEigenpair A M lam v := by
  rw [isGeneralizedEigenpair_iff, isGeneralizedEigenpair_iff,
    deflatedStiffMat_mulVec_of_orthogonal d₀ hv]

/-- Any generalized eigenpair `(lam, v)` of `(A, M)` with `lam ≠ 0` is `M`-orthogonal to any
matrix `Q₀` satisfying `A * Q₀ = 0`. -/
theorem orthogonal_of_isGeneralizedEigenpair_ne_zero {ι κ : Type*} [Fintype ι]
    {A M : Matrix ι ι ℂ} (hA : A.IsHermitian) {Q₀ : Matrix ι κ ℂ} (hAQ : A * Q₀ = 0)
    {lam : ℂ} {v : ι → ℂ} (hlam : lam ≠ 0) (hv : IsGeneralizedEigenpair A M lam v) :
    Q₀ᴴ *ᵥ (M *ᵥ v) = 0 := by
  rw [isGeneralizedEigenpair_iff] at hv
  have hQHA : Q₀ᴴ * A = 0 := by
    have h := congr_arg Matrix.conjTranspose hAQ
    rwa [Matrix.conjTranspose_mul, hA.eq, Matrix.conjTranspose_zero] at h
  have hproj := congr_arg (Q₀ᴴ *ᵥ ·) hv.2
  rw [Matrix.mulVec_mulVec, hQHA, Matrix.zero_mulVec, Matrix.mulVec_smul] at hproj
  exact (smul_eq_zero.mp hproj.symm).resolve_left hlam

/-- Any generalized eigenpair `(lam, v)` of `(deflatedStiffMat A M Q₀ d₀, M)` with `lam ≠ d₀` is
`M`-orthogonal to `Q₀` and is a generalized eigenpair of `(A, M)`. -/
theorem isGeneralizedEigenpair_deflatedStiffMat_ne {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {A M : Matrix ι ι ℂ} (hA : A.IsHermitian) {Q₀ : Matrix ι κ ℂ} (d₀ : ℝ)
    (hAQ : A * Q₀ = 0) (hQMQ : Q₀ᴴ * M * Q₀ = 1) {lam : ℂ} {v : ι → ℂ} (hlam : lam ≠ (d₀ : ℂ))
    (hv : IsGeneralizedEigenpair (deflatedStiffMat A M Q₀ d₀) M lam v) :
    Q₀ᴴ *ᵥ (M *ᵥ v) = 0 ∧ IsGeneralizedEigenpair A M lam v := by
  rw [isGeneralizedEigenpair_iff] at hv; rcases hv with ⟨hv_ne, hv_eq⟩
  have hQHA : Q₀ᴴ * A = 0 := by
    have h := congr_arg Matrix.conjTranspose hAQ
    rwa [Matrix.conjTranspose_mul, hA.eq, Matrix.conjTranspose_zero] at h
  have hQHM : Q₀ᴴ * (M * Q₀ * Q₀ᴴ * M) = Q₀ᴴ * M := by
    calc _ = (Q₀ᴴ * M * Q₀) * (Q₀ᴴ * M) := by simp only [Matrix.mul_assoc]
      _ = Q₀ᴴ * M := by rw [hQMQ, Matrix.one_mul]
  have hproj := congr_arg (Q₀ᴴ *ᵥ ·) hv_eq
  rw [Matrix.mulVec_mulVec, deflatedStiffMat_def, Matrix.mul_add, Matrix.mul_smul, hQHA, zero_add,
    hQHM, Matrix.smul_mulVec, Matrix.mulVec_smul] at hproj
  have hproj' : (d₀ : ℂ) • (Q₀ᴴ *ᵥ (M *ᵥ v)) = lam • (Q₀ᴴ *ᵥ (M *ᵥ v)) := by
    simpa only [← Matrix.mulVec_mulVec] using hproj
  have horth : Q₀ᴴ *ᵥ (M *ᵥ v) = 0 := (smul_eq_zero.mp (show (lam - (d₀ : ℂ)) •
    (Q₀ᴴ *ᵥ (M *ᵥ v)) = 0 by rw [sub_smul, ← hproj', sub_self])).resolve_left
    (sub_ne_zero.mpr hlam)
  exact ⟨horth, (isGeneralizedEigenpair_deflatedStiffMat_iff_of_orthogonal d₀ horth lam).mp
    ((isGeneralizedEigenpair_iff _ _ _ _).mpr ⟨hv_ne, hv_eq⟩)⟩

/-- Converse spectral preservation: any nonzero generalized eigenpair `(lam, v)` (`lam ≠ 0`) of
`(A, M)` remains a generalized eigenpair of `(deflatedStiffMat A M Q₀ d₀, M)`. -/
theorem isGeneralizedEigenpair_deflatedStiffMat_of_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A M : Matrix ι ι ℂ} (hA : A.IsHermitian) (Q₀ : Matrix ι κ ℂ) (d₀ : ℝ)
    (hAQ : A * Q₀ = 0) {lam : ℂ} {v : ι → ℂ} (hlam : lam ≠ 0)
    (hv : IsGeneralizedEigenpair A M lam v) :
    IsGeneralizedEigenpair (deflatedStiffMat A M Q₀ d₀) M lam v :=
  (isGeneralizedEigenpair_deflatedStiffMat_iff_of_orthogonal d₀
    (orthogonal_of_isGeneralizedEigenpair_ne_zero hA hAQ hlam hv) lam).mpr hv

/-- Two-sided spectral equivalence: for `lam ≠ 0` and `lam ≠ d₀`, `(lam, v)` is a generalized
eigenpair of the deflated pencil `(A_def, M)` if and only if it is a generalized eigenpair of
`(A, M)` (and automatically `M`-orthogonal to `Q₀`). -/
theorem isGeneralizedEigenpair_deflatedStiffMat_iff_of_ne_zero_ne {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {A M : Matrix ι ι ℂ} (hA : A.IsHermitian) {Q₀ : Matrix ι κ ℂ}
    (d₀ : ℝ) (hAQ : A * Q₀ = 0) (hQMQ : Q₀ᴴ * M * Q₀ = 1) {lam : ℂ} {v : ι → ℂ}
    (hlam0 : lam ≠ 0) (hlamd : lam ≠ (d₀ : ℂ)) :
    IsGeneralizedEigenpair (deflatedStiffMat A M Q₀ d₀) M lam v ↔
      IsGeneralizedEigenpair A M lam v :=
  ⟨fun h ↦ (isGeneralizedEigenpair_deflatedStiffMat_ne hA d₀ hAQ hQMQ hlamd h).2,
   isGeneralizedEigenpair_deflatedStiffMat_of_ne_zero hA Q₀ d₀ hAQ hlam0⟩

/-- A positive definite stiffness operator has no zero generalized eigenvalue. -/
theorem not_isGeneralizedEigenpair_zero_of_posDef {ι : Type*} [Fintype ι]
    {A M : Matrix ι ι ℂ} (hA : A.PosDef) (v : ι → ℂ) :
    ¬ IsGeneralizedEigenpair A M 0 v := by
  intro hv; rw [isGeneralizedEigenpair_iff, zero_smul] at hv
  have hpos := hA.dotProduct_mulVec_pos hv.1
  rw [hv.2, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- If `A.PosSemidef`, `ker A = range Q₀`, `M.PosDef`, `0 < d₀`, and `Q₀ᴴ * M * Q₀ = 1`,
then `deflatedStiffMat A M Q₀ d₀` is positive definite. -/
theorem posDef_deflatedStiffMat {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A M : Matrix ι ι ℂ} (hA : A.PosSemidef) (hM : M.PosDef)
    {Q₀ : Matrix ι κ ℂ} {d₀ : ℝ} (hd₀ : 0 < d₀) (hQMQ : Q₀ᴴ * M * Q₀ = 1)
    (hker : LinearMap.ker A.mulVecLin = LinearMap.range Q₀.mulVecLin) :
    (deflatedStiffMat A M Q₀ d₀).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_deflatedStiffMat hA.isHermitian hM.isHermitian Q₀ d₀) fun x hx ↦ ?_
  let w : κ → ℂ := Q₀ᴴ *ᵥ (M *ᵥ x)
  have hfac : M * Q₀ * Q₀ᴴ * M = (Q₀ᴴ * M)ᴴ * (Q₀ᴴ * M) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM.isHermitian.eq,
      Matrix.mul_assoc]
  have hw_eq : (Q₀ᴴ * M) *ᵥ x = w := by dsimp [w]; rw [Matrix.mulVec_mulVec]
  have hquad : star x ⬝ᵥ (deflatedStiffMat A M Q₀ d₀ *ᵥ x) =
      star x ⬝ᵥ (A *ᵥ x) + (d₀ : ℂ) * (star w ⬝ᵥ w) := by
    rw [deflatedStiffMat_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hfac, ← Matrix.mulVec_mulVec, hw_eq,
      Matrix.dotProduct_mulVec, ← hw_eq, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
  have h1_nn : (0 : ℂ) ≤ star x ⬝ᵥ (A *ᵥ x) := hA.dotProduct_mulVec_nonneg x
  have h2_nn : (0 : ℂ) ≤ (d₀ : ℂ) * (star w ⬝ᵥ w) := mul_nonneg
    (Complex.zero_lt_real.mpr hd₀).le (Finset.sum_nonneg fun _ _ ↦ star_mul_self_nonneg _)
  rw [hquad]; refine lt_of_le_of_ne' (add_nonneg h1_nn h2_nn) fun hzero ↦ hx ?_
  have h1_zero := le_antisymm (le_trans (le_add_of_nonneg_right h2_nn) hzero.le) h1_nn
  have h2_zero := le_antisymm (le_trans (le_add_of_nonneg_left h1_nn) hzero.le) h2_nn
  have hx_mem : x ∈ LinearMap.range Q₀.mulVecLin := by
    rw [← hker, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hA.dotProduct_mulVec_zero_iff.mp h1_zero
  rcases hx_mem with ⟨y, hy⟩; rw [Matrix.mulVecLin_apply] at hy
  have hw_zero : w = 0 := dotProduct_star_self_eq_zero.mp
    ((mul_eq_zero.mp h2_zero).resolve_left (Complex.zero_lt_real.mpr hd₀).ne')
  have hy_zero : y = 0 := by
    calc y = (Q₀ᴴ * M * Q₀) *ᵥ y := by rw [hQMQ, Matrix.one_mulVec]
      _ = w := by simp only [w, hy, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      _ = 0 := hw_zero
  rw [← hy, hy_zero, Matrix.mulVec_zero]

/-- If `range Q.mulVecLin ≤ ker A.mulVecLin`, then `A * Q = 0`. -/
lemma mul_eq_zero_of_range_le_ker {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℂ} {Q : Matrix ι κ ℂ}
    (h : LinearMap.range Q.mulVecLin ≤ LinearMap.ker A.mulVecLin) : A * Q = 0 := by
  classical
  ext i k
  have hcol : Q.col k ∈ LinearMap.ker A.mulVecLin :=
    h ⟨Pi.single k 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hcol
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using congr_fun hcol i

/-- If `Qᴴ * Q = 1`, then `Q.mulVec` is injective. -/
lemma mulVec_injective_of_conjTranspose_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {Q : Matrix ι κ ℂ} (hQ : Qᴴ * Q = 1) : Function.Injective Q.mulVec := by
  intro y₁ y₂ heq
  calc y₁ = (Qᴴ * Q) *ᵥ y₁ := by rw [hQ, Matrix.one_mulVec]
    _ = Qᴴ *ᵥ (Q *ᵥ y₂) := by rw [← Matrix.mulVec_mulVec, heq]
    _ = y₂ := by rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

private lemma exists_orthonormalBasis_matrix_ind {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.PosDef) : ∀ (d : ℕ) (v : Fin d → (ι → ℂ)), LinearIndependent ℂ v →
      ∃ Q : Matrix ι (Fin d) ℂ,
        Qᴴ * M * Q = 1 ∧ LinearMap.range Q.mulVecLin = Submodule.span ℂ (Set.range v) := by
  intro d; induction d with
  | zero =>
    intro v _; refine ⟨Matrix.of fun _ j ↦ Fin.elim0 j, by ext j; exact Fin.elim0 j, ?_⟩
    rw [Set.range_eq_empty, Submodule.span_empty]; ext x
    exact ⟨fun ⟨_, hy⟩ ↦ by rw [← hy]; ext i; simp,
      fun hx ↦ ⟨fun j ↦ Fin.elim0 j, by rw [hx]; ext i; simp⟩⟩
  | succ d ih =>
    intro v hv; let v_init : Fin d → (ι → ℂ) := v ∘ Fin.castSucc
    rcases ih v_init (hv.comp Fin.castSucc (Fin.castSucc_injective d)) with
      ⟨Q₁, hQ₁_orth, hQ₁_range⟩
    let coeff : Fin d → ℂ := Q₁ᴴ *ᵥ (M *ᵥ v (Fin.last d))
    let u : ι → ℂ := v (Fin.last d) - Q₁ *ᵥ coeff
    have hu_orth : Q₁ᴴ *ᵥ (M *ᵥ u) = 0 := by
      simp only [u, Matrix.mulVec_sub]
      calc coeff - Q₁ᴴ *ᵥ (M *ᵥ (Q₁ *ᵥ coeff))
          = coeff - (Q₁ᴴ * M * Q₁) *ᵥ coeff := by
            simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hQ₁_orth, Matrix.one_mulVec, sub_self]
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hnot := hv.notMem_span_image (s := Set.range Fin.castSucc)
        (by rintro ⟨k, hk⟩; exact (Fin.castSucc_lt_last k).ne hk)
      rw [← Set.range_comp] at hnot
      exact hnot (by
        rw [← hQ₁_range, LinearMap.mem_range]
        exact ⟨coeff, by rw [Matrix.mulVecLin_apply, (sub_eq_zero.mp hu0).symm]⟩)
    have hre_pos : 0 < Complex.re (star u ⬝ᵥ (M *ᵥ u)) := hM.re_dotProduct_pos hu_ne
    have hreal : star u ⬝ᵥ (M *ᵥ u) = (Complex.re (star u ⬝ᵥ (M *ᵥ u)) : ℂ) := by
      have him := congr_arg Complex.im (show star (star u ⬝ᵥ (M *ᵥ u)) = star u ⬝ᵥ (M *ᵥ u) by
        rw [← star_dotProduct, star_mulVec, hM.isHermitian.eq, ← dotProduct_mulVec])
      simp only [Complex.star_def, Complex.conj_im] at him
      exact Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith)
    let r : ℝ := Complex.re (star u ⬝ᵥ (M *ᵥ u))
    let q_last : ι → ℂ := ((1 / Real.sqrt r : ℝ) : ℂ) • u
    have hq_norm : star q_last ⬝ᵥ (M *ᵥ q_last) = 1 := by
      simp only [q_last, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      rw [hreal, ← mul_assoc, ← Complex.ofReal_mul, one_div_mul_one_div,
        Real.mul_self_sqrt hre_pos.le, ← Complex.ofReal_mul, one_div_mul_cancel hre_pos.ne',
        Complex.ofReal_one]
    have hq_orth : Q₁ᴴ *ᵥ (M *ᵥ q_last) = 0 := by
      simp only [q_last, Matrix.mulVec_smul, hu_orth, smul_zero]
    let cols : Fin (d + 1) → (ι → ℂ) := Fin.snoc (fun j ↦ Q₁.col j) q_last
    let Q : Matrix ι (Fin (d + 1)) ℂ := Matrix.of fun i j ↦ cols j i
    have hQ_orth : Qᴴ * M * Q = 1 := by
      ext j₁ j₂; rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply]
      have hentry : ∑ i : ι, Qᴴ j₁ i * (M * Q) i j₂ = star (cols j₁) ⬝ᵥ (M *ᵥ cols j₂) := by
        simp [dotProduct, Matrix.conjTranspose_apply, Q, Matrix.mulVec, Matrix.mul_apply]
      have hdot_col (j : Fin d) : star (Q₁.col j) ⬝ᵥ (M *ᵥ q_last) = 0 := by
        have h0 : star (Q₁.col j) ⬝ᵥ (M *ᵥ q_last) = (Q₁ᴴ *ᵥ (M *ᵥ q_last)) j := by
          simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.col_apply]
        rw [h0, hq_orth, Pi.zero_apply]
      have hdot_sym (j : Fin d) : star q_last ⬝ᵥ (M *ᵥ Q₁.col j) = 0 := by
        have hconj := congr_arg star (hdot_col j)
        rwa [star_zero, star_dotProduct, star_star, star_mulVec, hM.isHermitian.eq,
          ← dotProduct_mulVec] at hconj
      rw [hentry]; refine Fin.lastCases ?_ (fun j₁' ↦ ?_) j₁ <;>
        refine Fin.lastCases ?_ (fun j₂' ↦ ?_) j₂
      · simp [cols, hq_norm]
      · simp [cols, (Fin.castSucc_lt_last j₂').ne', hdot_sym j₂']
      · simp [cols, (Fin.castSucc_lt_last j₁').ne, hdot_col j₁']
      · simp only [cols, Fin.snoc_castSucc, Fin.castSucc_inj]
        have hent : (Q₁ᴴ * M * Q₁) j₁' j₂' = star (Q₁.col j₁') ⬝ᵥ (M *ᵥ Q₁.col j₂') := by
          rw [Matrix.mul_assoc, Matrix.mul_apply]
          simp [dotProduct, Matrix.conjTranspose_apply, Matrix.col_apply, Matrix.mulVec,
            Matrix.mul_apply]
        rw [← hent, hQ₁_orth, Matrix.one_apply]
    have hcol_last : Q.col (Fin.last d) = q_last := by ext i; simp [Q, cols]
    have hcol_cast (j' : Fin d) : Q.col j'.castSucc = Q₁.col j' := by ext i; simp [Q, cols]
    have hQ_range : LinearMap.range Q.mulVecLin = Submodule.span ℂ (Set.range v) := by
      have hsub : Submodule.span ℂ (Set.range v_init) ≤ Submodule.span ℂ (Set.range v) :=
        Submodule.span_mono (Set.range_subset_iff.mpr fun k ↦ ⟨k.castSucc, rfl⟩)
      have hmem_cols : Submodule.span ℂ (Set.range v_init) ≤
          Submodule.span ℂ (Set.range Q.col) := by
        rw [← hQ₁_range, Matrix.range_mulVecLin]
        exact Submodule.span_mono (Set.range_subset_iff.mpr fun k ↦ ⟨k.castSucc, hcol_cast k⟩)
      rw [Matrix.range_mulVecLin]; refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · rw [hcol_last]; refine Submodule.smul_mem _ _ (Submodule.sub_mem _
            (Submodule.subset_span ⟨Fin.last d, rfl⟩)
            (hsub (by rw [← hQ₁_range]; exact LinearMap.mem_range.mpr ⟨coeff, rfl⟩)))
        · rw [hcol_cast j']
          exact hsub (by
            rw [← hQ₁_range, Matrix.range_mulVecLin]; exact Submodule.subset_span ⟨j', rfl⟩)
      · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · have hsr : ((Real.sqrt r : ℝ) : ℂ) * ((1 / Real.sqrt r : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, mul_one_div_cancel (Real.sqrt_pos.mpr hre_pos).ne',
              Complex.ofReal_one]
          have hv_eq : v (Fin.last d) = ((Real.sqrt r : ℝ) : ℂ) • q_last + Q₁ *ᵥ coeff := by
            simp only [q_last, smul_smul, hsr, one_smul, u, sub_add_cancel]
          rw [hv_eq]; exact Submodule.add_mem _ (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨Fin.last d, hcol_last⟩))
            (hmem_cols (by rw [← hQ₁_range]; exact LinearMap.mem_range.mpr ⟨coeff, rfl⟩))
        · exact hmem_cols (Submodule.subset_span ⟨j', rfl⟩)
    exact ⟨Q, hQ_orth, hQ_range⟩

/-- Any `d`-dimensional subspace `W` of `ι → ℂ` admits an `M`-orthonormal basis matrix `Q` with
`Qᴴ * M * Q = 1` and `range Q.mulVecLin = W` whenever `M.PosDef`. -/
theorem exists_orthonormalBasis_matrix_of_posDef {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.PosDef) (W : Submodule ℂ (ι → ℂ)) {d : ℕ} (hd : Module.finrank ℂ W = d) :
    ∃ Q : Matrix ι (Fin d) ℂ, Qᴴ * M * Q = 1 ∧ LinearMap.range Q.mulVecLin = W := by
  let b := Module.finBasisOfFinrankEq ℂ W hd
  let v : Fin d → (ι → ℂ) := fun k ↦ (b k : ι → ℂ)
  have hv_lin : LinearIndependent ℂ v :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hv_span : Submodule.span ℂ (Set.range v) = W := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ (b k).2) fun w hw ↦ ?_
    have hw' : w = ∑ k : Fin d, b.repr ⟨w, hw⟩ k • v k := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, v] using
        (congr_arg Subtype.val (b.sum_repr ⟨w, hw⟩)).symm
    rw [hw']
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  rcases exists_orthonormalBasis_matrix_ind hM d v hv_lin with ⟨Q, hQ_orth, hQ_range⟩
  exact ⟨Q, hQ_orth, hQ_range.trans hv_span⟩

end Deflation

end Papers.arxiv_2606_03599
