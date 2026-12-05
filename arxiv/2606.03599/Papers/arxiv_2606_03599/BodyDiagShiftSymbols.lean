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

public import Papers.arxiv_2606_03599.BlochShift1D3D

/-!
# Body-Diagonal Shifts, Fourier Symbols, and Discrete Stiffness

Kronecker factorization, unitarity, pairwise commutation, and grid-shift action of the four
body-diagonal Bloch shifts `bodyDiagShift`, Fourier symbols `bodyDiagShiftSymbol`,
`bodyDiagDiffSymbol`, `reconDerivSymbol`, and `cartDerivSymbol`, simultaneous DFT diagonalization
of `bodyDiagShift`, `bodyDiagDiff`, `reconDeriv`, and `cartDerivOp`, and Hermiticity and
positive semidefiniteness of the assembled discrete stiffness operator `discreteStiffMat`.

## Main declarations

- `Papers.arxiv_2606_03599.bodyDiagShiftSymbol`,
  `Papers.arxiv_2606_03599.bodyDiagDiffSymbol`,
  `Papers.arxiv_2606_03599.reconDerivSymbol`,
  `Papers.arxiv_2606_03599.cartDerivSymbol`.
- `Papers.arxiv_2606_03599.bodyDiagShift_eq_kronecker`,
  `Papers.arxiv_2606_03599.bodyDiagShift_mem_unitaryGroup`,
  `Papers.arxiv_2606_03599.commute_bodyDiagShift`,
  `Papers.arxiv_2606_03599.bodyDiagShift_mulVec_apply`,
  `Papers.arxiv_2606_03599.bodyDiagShift_eq_dft_diag`,
  `Papers.arxiv_2606_03599.bodyDiagDiff_eq_dft_diag`,
  `Papers.arxiv_2606_03599.reconDeriv_eq_dft_diag`,
  `Papers.arxiv_2606_03599.cartDerivOp_eq_dft_diag`,
  `Papers.arxiv_2606_03599.isHermitian_discreteStiffMat`,
  `Papers.arxiv_2606_03599.posSemidef_discreteStiffMat`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Sections 3.3, 4, and 5.3
  (`\label{eq:Sd_def_main}`–`\label{eq:discrete_GEP_main}`,
  `\label{eq:delta1_xi_unified}`–`\label{eq:Bhat_xi_m_def}`), and Appendix B.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex
open scoped Kronecker ComplexOrder

section BodyDiagonalAndStiffness

/-- Kronecker-product factorization of the body-diagonal shift `bodyDiagShift n₁ n₂ n₃ φ ℓ`. -/
theorem bodyDiagShift_eq_kronecker (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ) (ℓ : Fin 4) :
    bodyDiagShift n₁ n₂ n₃ φ ℓ =
      (if ℓ = 0 ∨ ℓ = 2 then blochShift1D n₃ (φ 2) else (blochShift1D n₃ (φ 2))ᴴ) ⊗ₖ
        ((if ℓ = 0 ∨ ℓ = 1 then blochShift1D n₂ (φ 1) else (blochShift1D n₂ (φ 1))ᴴ) ⊗ₖ
          blochShift1D n₁ (φ 0)) := by
  rw [bodyDiagShift_def]
  fin_cases ℓ <;> dsimp only [Fin.isValue] <;> dsimp
  · rw [shiftH3_def, shiftH2_def, shiftH1_def]; simp [← Matrix.mul_kronecker_mul]
  · rw [shiftH3_inv_eq_conjTranspose, shiftH3_def, shiftH2_def, shiftH1_def]
    simp [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  · rw [shiftH2_inv_eq_conjTranspose, shiftH3_def, shiftH2_def, shiftH1_def]
    simp [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  · rw [shiftH3_inv_eq_conjTranspose, shiftH2_inv_eq_conjTranspose, shiftH3_def, shiftH2_def,
      shiftH1_def]; simp [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

/-- Each body-diagonal shift `bodyDiagShift n₁ n₂ n₃ φ ℓ` is unitary. -/
theorem bodyDiagShift_mem_unitaryGroup (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ) (ℓ : Fin 4) :
    bodyDiagShift n₁ n₂ n₃ φ ℓ ∈ Matrix.unitaryGroup (Grid3D n₁ n₂ n₃) ℂ := by
  rw [bodyDiagShift_eq_kronecker]
  have h1 := blochShift1D_mem_unitaryGroup n₁ (φ 0)
  have h2 := blochShift1D_mem_unitaryGroup n₂ (φ 1)
  have h3 := blochShift1D_mem_unitaryGroup n₃ (φ 2)
  refine Matrix.kronecker_mem_unitary ?_ (Matrix.kronecker_mem_unitary ?_ h1)
  · split_ifs; exacts [h3, Unitary.star_mem h3]
  · split_ifs; exacts [h2, Unitary.star_mem h2]

/-- `bodyDiagShift n₁ n₂ n₃ φ ℓ` is invertible (`IsUnit`). -/
theorem isUnit_bodyDiagShift (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ) (ℓ : Fin 4) :
    IsUnit (bodyDiagShift n₁ n₂ n₃ φ ℓ) :=
  let hU := bodyDiagShift_mem_unitaryGroup n₁ n₂ n₃ φ ℓ
  ⟨⟨_, _, hU.2, hU.1⟩, rfl⟩

/-- The inverse of `bodyDiagShift n₁ n₂ n₃ φ ℓ` equals its conjugate transpose. -/
theorem bodyDiagShift_inv_eq_conjTranspose (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ) (ℓ : Fin 4) :
    (bodyDiagShift n₁ n₂ n₃ φ ℓ)⁻¹ = (bodyDiagShift n₁ n₂ n₃ φ ℓ)ᴴ :=
  Matrix.inv_eq_left_inv (bodyDiagShift_mem_unitaryGroup n₁ n₂ n₃ φ ℓ).1

/-- The four body-diagonal shifts commute pairwise. -/
theorem commute_bodyDiagShift (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ) (ℓ₁ ℓ₂ : Fin 4) :
    Commute (bodyDiagShift n₁ n₂ n₃ φ ℓ₁) (bodyDiagShift n₁ n₂ n₃ φ ℓ₂) := by
  change bodyDiagShift n₁ n₂ n₃ φ ℓ₁ * bodyDiagShift n₁ n₂ n₃ φ ℓ₂ =
    bodyDiagShift n₁ n₂ n₃ φ ℓ₂ * bodyDiagShift n₁ n₂ n₃ φ ℓ₁
  rw [bodyDiagShift_eq_kronecker, bodyDiagShift_eq_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have h2a := blochShift1D_mul_conjTranspose_self n₂ (φ 1)
  have h2b := blochShift1D_conjTranspose_mul_self n₂ (φ 1)
  have h3a := blochShift1D_mul_conjTranspose_self n₃ (φ 2)
  have h3b := blochShift1D_conjTranspose_mul_self n₃ (φ 2)
  split_ifs <;> simp [h2a, h2b, h3a, h3b]

private lemma kronecker_mulVec_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) (v : ι₁ × ι₂ → ℂ) (a : ι₁) (b : ι₂) :
    ((A ⊗ₖ B) *ᵥ v) (a, b) = (A *ᵥ fun a' ↦ (B *ᵥ fun b' ↦ v (a', b')) b) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Fintype.sum_prod_type,
    Finset.mul_sum, mul_assoc]

/-- Explicit grid-shift and boundary-phase action of `bodyDiagShift n₁ n₂ n₃ φ ℓ` on `v`. -/
theorem bodyDiagShift_mulVec_apply {n₁ n₂ n₃ : ℕ} [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (φ : Fin 3 → ℝ) (ℓ : Fin 4) (v : Grid3D n₁ n₂ n₃ → ℂ) (x : Grid3D n₁ n₂ n₃) :
    (bodyDiagShift n₁ n₂ n₃ φ ℓ *ᵥ v) x =
      (if ℓ = 0 ∨ ℓ = 2 then
        (if (x.1 : ℕ) + 1 = n₃ then Complex.exp (Complex.I * φ 2) else 1)
      else (if (x.1 : ℕ) = 0 then Complex.exp (-Complex.I * φ 2) else 1)) *
      (if ℓ = 0 ∨ ℓ = 1 then
        (if (x.2.1 : ℕ) + 1 = n₂ then Complex.exp (Complex.I * φ 1) else 1)
      else (if (x.2.1 : ℕ) = 0 then Complex.exp (-Complex.I * φ 1) else 1)) *
      (if (x.2.2 : ℕ) + 1 = n₁ then Complex.exp (Complex.I * φ 0) else 1) *
      v (if ℓ = 0 ∨ ℓ = 2 then x.1 + 1 else x.1 - 1,
        (if ℓ = 0 ∨ ℓ = 1 then x.2.1 + 1 else x.2.1 - 1, x.2.2 + 1)) := by
  rw [bodyDiagShift_eq_kronecker]; rcases x with ⟨k, ⟨j, i⟩⟩; dsimp only
  rw [kronecker_mulVec_apply]
  have hin : ∀ k' : Fin n₃,
      (((if ℓ = 0 ∨ ℓ = 1 then blochShift1D n₂ (φ 1) else (blochShift1D n₂ (φ 1))ᴴ) ⊗ₖ
          blochShift1D n₁ (φ 0)) *ᵥ fun p ↦ v (k', p)) (j, i) =
        (if ℓ = 0 ∨ ℓ = 1 then
          (if (j : ℕ) + 1 = n₂ then Complex.exp (Complex.I * φ 1) else 1)
        else (if (j : ℕ) = 0 then Complex.exp (-Complex.I * φ 1) else 1)) *
        (if (i : ℕ) + 1 = n₁ then Complex.exp (Complex.I * φ 0) else 1) *
        v (k', (if ℓ = 0 ∨ ℓ = 1 then j + 1 else j - 1, i + 1)) := by
    intro k'; rw [kronecker_mulVec_apply]; simp_rw [blochShift1D_mulVec_apply]
    by_cases h2 : ℓ = 0 ∨ ℓ = 1
    · simp only [h2, ↓reduceIte]; rw [blochShift1D_mulVec_apply]; split_ifs <;> ring
    · simp only [h2, ↓reduceIte]; rw [blochShift1D_conjTranspose_mulVec_apply]; split_ifs <;> ring
  simp_rw [hin]
  by_cases h3 : ℓ = 0 ∨ ℓ = 2
  · simp only [h3, ↓reduceIte]; rw [blochShift1D_mulVec_apply]; split_ifs <;> ring
  · simp only [h3, ↓reduceIte]; rw [blochShift1D_conjTranspose_mulVec_apply]; split_ifs <;> ring

/-- Scalar Fourier symbol `s_{d_ℓ, full}(m)` of the body-diagonal shift `bodyDiagShift`. -/
noncomputable def bodyDiagShiftSymbol (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ) (ℓ : Fin 4)
    (m : Grid3D n₁ n₂ n₃) : ℂ :=
  let α := blochAngle1D n₁ (φ 0) m.2.2
  let β := blochAngle1D n₂ (φ 1) m.2.1
  let γ := blochAngle1D n₃ (φ 2) m.1
  match ℓ with
  | 0 => Complex.exp (Complex.I * ((α + β + γ : ℝ) : ℂ))
  | 1 => Complex.exp (Complex.I * ((α + β - γ : ℝ) : ℂ))
  | 2 => Complex.exp (Complex.I * ((α - β + γ : ℝ) : ℂ))
  | 3 => Complex.exp (Complex.I * ((α - β - γ : ℝ) : ℂ))

/-- Definitional unfolding of `bodyDiagShiftSymbol`. -/
lemma bodyDiagShiftSymbol_def (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ) (ℓ : Fin 4)
    (m : Grid3D n₁ n₂ n₃) : bodyDiagShiftSymbol n₁ n₂ n₃ φ ℓ m =
      let α := blochAngle1D n₁ (φ 0) m.2.2
      let β := blochAngle1D n₂ (φ 1) m.2.1
      let γ := blochAngle1D n₃ (φ 2) m.1
      match ℓ with
      | 0 => Complex.exp (Complex.I * ((α + β + γ : ℝ) : ℂ))
      | 1 => Complex.exp (Complex.I * ((α + β - γ : ℝ) : ℂ))
      | 2 => Complex.exp (Complex.I * ((α - β + γ : ℝ) : ℂ))
      | 3 => Complex.exp (Complex.I * ((α - β - γ : ℝ) : ℂ)) := by rfl

/-- Scalar Fourier symbol `d_{ℓ, full}(m) = (s_{d_ℓ, full}(m) - 1) / h_d` of `bodyDiagDiff`. -/
noncomputable def bodyDiagDiffSymbol (n₁ n₂ n₃ : ℕ) (h φ : Fin 3 → ℝ) (ℓ : Fin 4)
    (m : Grid3D n₁ n₂ n₃) : ℂ :=
  ((1 / bodyDiagLength h : ℝ) : ℂ) * (bodyDiagShiftSymbol n₁ n₂ n₃ φ ℓ m - 1)

/-- Definitional unfolding of `bodyDiagDiffSymbol`. -/
lemma bodyDiagDiffSymbol_def (n₁ n₂ n₃ : ℕ) (h φ : Fin 3 → ℝ) (ℓ : Fin 4)
    (m : Grid3D n₁ n₂ n₃) : bodyDiagDiffSymbol n₁ n₂ n₃ h φ ℓ m =
      ((1 / bodyDiagLength h : ℝ) : ℂ) * (bodyDiagShiftSymbol n₁ n₂ n₃ φ ℓ m - 1) := by rfl

/-- Scalar Fourier symbol `δ_{s, full}(m)` of the reconstructed derivative `reconDeriv`. -/
noncomputable def reconDerivSymbol (n₁ n₂ n₃ : ℕ) (h φ : Fin 3 → ℝ) (s : Fin 3)
    (m : Grid3D n₁ n₂ n₃) : ℂ :=
  let d := fun ℓ ↦ bodyDiagDiffSymbol n₁ n₂ n₃ h φ ℓ m
  match s with
  | 0 => ((reconCoeff h 0 : ℝ) : ℂ) * (d 0 + d 1 + d 2 + d 3)
  | 1 => ((reconCoeff h 1 : ℝ) : ℂ) * (d 0 + d 1 - d 2 - d 3)
  | 2 => ((reconCoeff h 2 : ℝ) : ℂ) * (d 0 - d 1 + d 2 - d 3)

/-- Definitional unfolding of `reconDerivSymbol`. -/
lemma reconDerivSymbol_def (n₁ n₂ n₃ : ℕ) (h φ : Fin 3 → ℝ) (s : Fin 3)
    (m : Grid3D n₁ n₂ n₃) : reconDerivSymbol n₁ n₂ n₃ h φ s m =
      let d := fun ℓ ↦ bodyDiagDiffSymbol n₁ n₂ n₃ h φ ℓ m
      match s with
      | 0 => ((reconCoeff h 0 : ℝ) : ℂ) * (d 0 + d 1 + d 2 + d 3)
      | 1 => ((reconCoeff h 1 : ℝ) : ℂ) * (d 0 + d 1 - d 2 - d 3)
      | 2 => ((reconCoeff h 2 : ℝ) : ℂ) * (d 0 - d 1 + d 2 - d 3) := by rfl

/-- Scalar Fourier symbol `η_{j, full}(m)` of the Cartesian physical derivative `cartDerivOp`. -/
noncomputable def cartDerivSymbol (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (h φ : Fin 3 → ℝ) (j : Fin 3) (m : Grid3D n₁ n₂ n₃) : ℂ :=
  ∑ s : Fin 3, ((A_lat⁻¹ s j : ℝ) : ℂ) * ((-Complex.I) * reconDerivSymbol n₁ n₂ n₃ h φ s m)

/-- Definitional unfolding of `cartDerivSymbol`. -/
lemma cartDerivSymbol_def (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (h φ : Fin 3 → ℝ) (j : Fin 3) (m : Grid3D n₁ n₂ n₃) :
    cartDerivSymbol n₁ n₂ n₃ A_lat h φ j m = ∑ s : Fin 3,
      ((A_lat⁻¹ s j : ℝ) : ℂ) * ((-Complex.I) * reconDerivSymbol n₁ n₂ n₃ h φ s m) := by rfl

/-- For an orthonormal lattice `A_lat = 1`, `cartDerivSymbol` simplifies to `-I * δ_j`. -/
theorem cartDerivSymbol_one (n₁ n₂ n₃ : ℕ) (h φ : Fin 3 → ℝ) (j : Fin 3)
    (m : Grid3D n₁ n₂ n₃) :
    cartDerivSymbol n₁ n₂ n₃ 1 h φ j m = (-Complex.I) * reconDerivSymbol n₁ n₂ n₃ h φ j m := by
  rw [cartDerivSymbol_def, inv_one]; simp [Matrix.one_apply, apply_ite]

/-- For an orthonormal lattice `A_lat = 1`, `cartDerivOp` equals `scaledDerivOp`. -/
theorem cartDerivOp_one (n₁ n₂ n₃ : ℕ) (h φ : Fin 3 → ℝ) (j : Fin 3) :
    cartDerivOp n₁ n₂ n₃ 1 h φ j = scaledDerivOp n₁ n₂ n₃ h φ j := by
  rw [cartDerivOp_def, inv_one]; simp [Matrix.one_apply]

private lemma dft1D_conj_mul_shift (m : ℕ) [NeZero m] (φ : ℝ) :
    (blochDFT1D m φ)ᴴ * blochShift1D m φ * blochDFT1D m φ = blochDiag1D m φ := by
  calc _ = (blochDFT1D m φ)ᴴ * (blochShift1D m φ * blochDFT1D m φ) := Matrix.mul_assoc _ _ _
    _ = ((blochDFT1D m φ)ᴴ * blochDFT1D m φ) * blochDiag1D m φ := by
      rw [blochShift1D_mul_blochDFT1D, Matrix.mul_assoc]
    _ = blochDiag1D m φ := by rw [blochDFT1D_conjTranspose_mul_self, Matrix.one_mul]

private lemma dft1D_conj_mul_shift_conj (m : ℕ) [NeZero m] (φ : ℝ) :
    (blochDFT1D m φ)ᴴ * (blochShift1D m φ)ᴴ * blochDFT1D m φ = (blochDiag1D m φ)ᴴ := by
  calc _ = ((blochDFT1D m φ)ᴴ * blochShift1D m φ * blochDFT1D m φ)ᴴ := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (blochDiag1D m φ)ᴴ := by rw [dft1D_conj_mul_shift]

/-- Fourier diagonalization of the body-diagonal shifts:
`Tᴴ * S_{d_ℓ} * T = diag(bodyDiagShiftSymbol ... ℓ)`. -/
theorem bodyDiagShift_eq_dft_diag (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (φ : Fin 3 → ℝ) (ℓ : Fin 4) :
    (blochDFT3D n₁ n₂ n₃ φ)ᴴ * bodyDiagShift n₁ n₂ n₃ φ ℓ * blochDFT3D n₁ n₂ n₃ φ =
      Matrix.diagonal (bodyDiagShiftSymbol n₁ n₂ n₃ φ ℓ) := by
  rw [bodyDiagShift_eq_kronecker, blochDFT3D_def, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, dft1D_conj_mul_shift]
  have h2 : (blochDFT1D n₂ (φ 1))ᴴ * (if ℓ = 0 ∨ ℓ = 1 then blochShift1D n₂ (φ 1) else
      (blochShift1D n₂ (φ 1))ᴴ) * blochDFT1D n₂ (φ 1) =
      if ℓ = 0 ∨ ℓ = 1 then blochDiag1D n₂ (φ 1) else (blochDiag1D n₂ (φ 1))ᴴ := by
    split_ifs <;> simp [dft1D_conj_mul_shift, dft1D_conj_mul_shift_conj]
  have h3 : (blochDFT1D n₃ (φ 2))ᴴ * (if ℓ = 0 ∨ ℓ = 2 then blochShift1D n₃ (φ 2) else
      (blochShift1D n₃ (φ 2))ᴴ) * blochDFT1D n₃ (φ 2) =
      if ℓ = 0 ∨ ℓ = 2 then blochDiag1D n₃ (φ 2) else (blochDiag1D n₃ (φ 2))ᴴ := by
    split_ifs <;> simp [dft1D_conj_mul_shift, dft1D_conj_mul_shift_conj]
  rw [h3, h2]
  fin_cases ℓ <;> dsimp only [Fin.isValue] <;> dsimp <;>
    · simp only [blochDiag1D_def]
      try rw [Matrix.diagonal_conjTranspose]
      try rw [Matrix.diagonal_conjTranspose]
      rw [Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal]
      congr 1; ext m; rw [bodyDiagShiftSymbol_def]; dsimp
      simp [blochEigVal1D_def, ← Complex.exp_conj, ← Complex.exp_add]; ring_nf

/-- Fourier diagonalization of the body-diagonal finite differences:
`Tᴴ * D_{d_ℓ} * T = diag(bodyDiagDiffSymbol ... ℓ)`. -/
theorem bodyDiagDiff_eq_dft_diag (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (h φ : Fin 3 → ℝ) (ℓ : Fin 4) :
    (blochDFT3D n₁ n₂ n₃ φ)ᴴ * bodyDiagDiff n₁ n₂ n₃ h φ ℓ * blochDFT3D n₁ n₂ n₃ φ =
      Matrix.diagonal (bodyDiagDiffSymbol n₁ n₂ n₃ h φ ℓ) := by
  rw [bodyDiagDiff_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, blochDFT3D_conjTranspose_mul_self, bodyDiagShift_eq_dft_diag]
  ext m₁ m₂
  simp only [bodyDiagDiffSymbol_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Fourier diagonalization of the reconstructed lattice derivatives:
`Tᴴ * D̃_s * T = diag(reconDerivSymbol ... s)`. -/
theorem reconDeriv_eq_dft_diag (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (h φ : Fin 3 → ℝ) (s : Fin 3) :
    (blochDFT3D n₁ n₂ n₃ φ)ᴴ * reconDeriv n₁ n₂ n₃ h φ s * blochDFT3D n₁ n₂ n₃ φ =
      Matrix.diagonal (reconDerivSymbol n₁ n₂ n₃ h φ s) := by
  rw [reconDeriv_def]
  fin_cases s <;>
    · simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
        Matrix.sub_mul, bodyDiagDiff_eq_dft_diag]
      ext m₁ m₂; simp [reconDerivSymbol_def, Matrix.diagonal_apply]

/-- Fourier diagonalization of the Cartesian derivative operators:
`Tᴴ * 𝒟_j * T = diag(cartDerivSymbol ... j)`. -/
theorem cartDerivOp_eq_dft_diag (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ) (j : Fin 3) :
    (blochDFT3D n₁ n₂ n₃ φ)ᴴ * cartDerivOp n₁ n₂ n₃ A_lat h φ j * blochDFT3D n₁ n₂ n₃ φ =
      Matrix.diagonal (cartDerivSymbol n₁ n₂ n₃ A_lat h φ j) := by
  rw [cartDerivOp_def]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul, scaledDerivOp_def,
    reconDeriv_eq_dft_diag]
  ext m₁ m₂; simp only [cartDerivSymbol_def, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with h12 <;> [subst h12; skip] <;> simp

/-- If `C_h` is Hermitian, then the assembled discrete stiffness matrix `discreteStiffMat` is
Hermitian. -/
theorem isHermitian_discreteStiffMat (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (h φ : Fin 3 → ℝ) {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ}
    (hC : C_h.IsHermitian) : (discreteStiffMat n₁ n₂ n₃ A_lat h φ C_h).IsHermitian := by
  rw [discreteStiffMat_def]; exact Matrix.isHermitian_mul_mul_conjTranspose _ hC

/-- If `C_h` is positive semidefinite, then the assembled discrete stiffness matrix
`discreteStiffMat` is positive semidefinite. -/
theorem posSemidef_discreteStiffMat (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (h φ : Fin 3 → ℝ) {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ}
    (hC : C_h.PosSemidef) : (discreteStiffMat n₁ n₂ n₃ A_lat h φ C_h).PosSemidef := by
  rw [discreteStiffMat_def]; exact hC.mul_mul_conjTranspose_same _

end BodyDiagonalAndStiffness

end Papers.arxiv_2606_03599
