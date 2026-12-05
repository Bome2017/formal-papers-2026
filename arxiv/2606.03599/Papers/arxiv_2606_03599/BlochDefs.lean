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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Grid Indexing and 1D/3D Bloch Shift and DFT Definitions

Foundational 3D unit-cell grid indexing (`Grid3D`, `VelIdx`, `StressIdx`), 1D and 3D Bloch
phase-shifted periodic shift matrices (`K_ℓ`, `H₁`, `H₂`, `H₃`), and unitary Bloch discrete
Fourier transform bases (`X_ℓ`, `T`, `ψ_{pqr}`).

## Main declarations

- `Papers.arxiv_2606_03599.Grid3D`, `Papers.arxiv_2606_03599.gridIdxEquiv`,
  `Papers.arxiv_2606_03599.VelIdx`, `Papers.arxiv_2606_03599.StressIdx`.
- `Papers.arxiv_2606_03599.blochShift1D`, `Papers.arxiv_2606_03599.blochAngle1D`,
  `Papers.arxiv_2606_03599.blochEigVal1D`, `Papers.arxiv_2606_03599.blochDiag1D`,
  `Papers.arxiv_2606_03599.blochDFT1D`, `Papers.arxiv_2606_03599.shiftH1`,
  `Papers.arxiv_2606_03599.shiftH2`, `Papers.arxiv_2606_03599.shiftH3`,
  `Papers.arxiv_2606_03599.blochDFT3D`, `Papers.arxiv_2606_03599.blochDFTFun`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Sections 3.1, 5.1, and
  Appendix B (`\label{eq:K_def_main}`–`\label{eq:H_def_main}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex
open scoped Kronecker

/-! ### 1. Grid Indexing and Product Coordinates -/

section GridIndexing

/-- Three-dimensional unit-cell grid index type ordered as `Fin n₃ × (Fin n₂ × Fin n₁)`
matching the Kronecker factor order `I_{n₃} ⊗ I_{n₂} ⊗ K₁`. -/
abbrev Grid3D (n₁ n₂ n₃ : ℕ) : Type := Fin n₃ × (Fin n₂ × Fin n₁)

/-- Equivalence between `(i, j, k) : Fin n₁ × Fin n₂ × Fin n₃` and `Grid3D n₁ n₂ n₃`. -/
def gridIdxEquiv (n₁ n₂ n₃ : ℕ) :
    (Fin n₁ × Fin n₂ × Fin n₃) ≃ Grid3D n₁ n₂ n₃ where
  toFun p := (p.2.2, (p.2.1, p.1))
  invFun q := (q.2.2, q.2.1, q.1)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma gridIdxEquiv_apply (n₁ n₂ n₃ : ℕ) (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    gridIdxEquiv n₁ n₂ n₃ (i, j, k) = (k, (j, i)) := by rfl

@[simp]
lemma gridIdxEquiv_symm_apply (n₁ n₂ n₃ : ℕ) (x : Grid3D n₁ n₂ n₃) :
    (gridIdxEquiv n₁ n₂ n₃).symm x = (x.2.2, x.2.1, x.1) := by rfl

/-- Discrete velocity index type `Fin 3 × Grid3D n₁ n₂ n₃` corresponding to `ℂ^{3n}`. -/
abbrev VelIdx (n₁ n₂ n₃ : ℕ) : Type := Fin 3 × Grid3D n₁ n₂ n₃

/-- Discrete Voigt stress/strain index type `Fin 6 × Grid3D n₁ n₂ n₃` corresponding to
`ℂ^{6n}`. -/
abbrev StressIdx (n₁ n₂ n₃ : ℕ) : Type := Fin 6 × Grid3D n₁ n₂ n₃

end GridIndexing

/-! ### 2. 1D and 3D Bloch Shifts and DFT Bases -/

section BlochShifts

/-- One-dimensional Bloch phase-shifted forward periodic shift matrix `K_ℓ` of size
`m × m` with boundary phase `exp (I * φ)`. -/
noncomputable def blochShift1D (m : ℕ) (φ : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun (r c : Fin m) ↦
    if (r : ℕ) + 1 = (c : ℕ) then 1
    else if (r : ℕ) + 1 = m ∧ (c : ℕ) = 0 then Complex.exp (Complex.I * φ)
    else 0

lemma blochShift1D_def (m : ℕ) (φ : ℝ) :
    blochShift1D m φ = Matrix.of fun (r c : Fin m) ↦
      if (r : ℕ) + 1 = (c : ℕ) then 1
      else if (r : ℕ) + 1 = m ∧ (c : ℕ) = 0 then Complex.exp (Complex.I * φ)
      else 0 := by rfl

@[simp]
lemma blochShift1D_apply (m : ℕ) (φ : ℝ) (r c : Fin m) :
    blochShift1D m φ r c =
      if (r : ℕ) + 1 = (c : ℕ) then 1
      else if (r : ℕ) + 1 = m ∧ (c : ℕ) = 0 then Complex.exp (Complex.I * φ)
      else 0 := by rfl

/-- One-dimensional Bloch Fourier frequency phase `(φ + 2 * π * p) / m`. -/
noncomputable def blochAngle1D (m : ℕ) (φ : ℝ) (p : Fin m) : ℝ :=
  (φ + 2 * Real.pi * (p : ℝ)) / (m : ℝ)

lemma blochAngle1D_def (m : ℕ) (φ : ℝ) (p : Fin m) :
    blochAngle1D m φ p = (φ + 2 * Real.pi * (p : ℝ)) / (m : ℝ) := by rfl

/-- Eigenvalue `λ_{ℓ,p} = exp (I * (φ + 2 * π * p) / m)` of the 1D Bloch shift `K_ℓ`. -/
noncomputable def blochEigVal1D (m : ℕ) (φ : ℝ) (p : Fin m) : ℂ :=
  Complex.exp (Complex.I * ((blochAngle1D m φ p : ℝ) : ℂ))

lemma blochEigVal1D_def (m : ℕ) (φ : ℝ) (p : Fin m) :
    blochEigVal1D m φ p = Complex.exp (Complex.I * ((blochAngle1D m φ p : ℝ) : ℂ)) := by rfl

/-- Diagonal eigenvalue matrix `Λ_ℓ = diag(λ_{ℓ,0}, ..., λ_{ℓ,m-1})`. -/
noncomputable def blochDiag1D (m : ℕ) (φ : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal (blochEigVal1D m φ)

lemma blochDiag1D_def (m : ℕ) (φ : ℝ) :
    blochDiag1D m φ = Matrix.diagonal (blochEigVal1D m φ) := by rfl

@[simp]
lemma blochDiag1D_apply (m : ℕ) (φ : ℝ) (p q : Fin m) :
    blochDiag1D m φ p q = if p = q then blochEigVal1D m φ p else 0 := by
  rw [blochDiag1D_def, Matrix.diagonal_apply]

/-- Unitary 1D Bloch DFT eigenvector matrix `X_ℓ` whose `p`-th column is
`m^{-1/2} (1, λ_{ℓ,p}, ..., λ_{ℓ,p}^{m-1})^T`. -/
noncomputable def blochDFT1D (m : ℕ) (φ : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun (r p : Fin m) ↦
    ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * blochEigVal1D m φ p ^ (r : ℕ)

lemma blochDFT1D_def (m : ℕ) (φ : ℝ) :
    blochDFT1D m φ = Matrix.of fun (r p : Fin m) ↦
      ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * blochEigVal1D m φ p ^ (r : ℕ) := by rfl

@[simp]
lemma blochDFT1D_apply (m : ℕ) (φ : ℝ) (r p : Fin m) :
    blochDFT1D m φ r p =
      ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * blochEigVal1D m φ p ^ (r : ℕ) := by rfl

/-- First-direction 3D Bloch shift `H₁ = I_{n₃} ⊗ I_{n₂} ⊗ K₁`. -/
noncomputable def shiftH1 (n₁ n₂ n₃ : ℕ) (φ₁ : ℝ) :
    Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ :=
  (1 : Matrix (Fin n₃) (Fin n₃) ℂ) ⊗ₖ
    ((1 : Matrix (Fin n₂) (Fin n₂) ℂ) ⊗ₖ blochShift1D n₁ φ₁)

lemma shiftH1_def (n₁ n₂ n₃ : ℕ) (φ₁ : ℝ) :
    shiftH1 n₁ n₂ n₃ φ₁ = (1 : Matrix (Fin n₃) (Fin n₃) ℂ) ⊗ₖ
      ((1 : Matrix (Fin n₂) (Fin n₂) ℂ) ⊗ₖ blochShift1D n₁ φ₁) := by rfl

/-- Second-direction 3D Bloch shift `H₂ = I_{n₃} ⊗ K₂ ⊗ I_{n₁}`. -/
noncomputable def shiftH2 (n₁ n₂ n₃ : ℕ) (φ₂ : ℝ) :
    Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ :=
  (1 : Matrix (Fin n₃) (Fin n₃) ℂ) ⊗ₖ
    (blochShift1D n₂ φ₂ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ))

lemma shiftH2_def (n₁ n₂ n₃ : ℕ) (φ₂ : ℝ) :
    shiftH2 n₁ n₂ n₃ φ₂ = (1 : Matrix (Fin n₃) (Fin n₃) ℂ) ⊗ₖ
      (blochShift1D n₂ φ₂ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) := by rfl

/-- Third-direction 3D Bloch shift `H₃ = K₃ ⊗ I_{n₂} ⊗ I_{n₁}`. -/
noncomputable def shiftH3 (n₁ n₂ n₃ : ℕ) (φ₃ : ℝ) :
    Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ :=
  blochShift1D n₃ φ₃ ⊗ₖ
    ((1 : Matrix (Fin n₂) (Fin n₂) ℂ) ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ))

lemma shiftH3_def (n₁ n₂ n₃ : ℕ) (φ₃ : ℝ) :
    shiftH3 n₁ n₂ n₃ φ₃ = blochShift1D n₃ φ₃ ⊗ₖ
      ((1 : Matrix (Fin n₂) (Fin n₂) ℂ) ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) := by rfl

/-- Three-dimensional Bloch DFT basis matrix `T = X₃ ⊗ X₂ ⊗ X₁`. -/
noncomputable def blochDFT3D (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ) :
    Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ :=
  blochDFT1D n₃ (φ 2) ⊗ₖ (blochDFT1D n₂ (φ 1) ⊗ₖ blochDFT1D n₁ (φ 0))

lemma blochDFT3D_def (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ) :
    blochDFT3D n₁ n₂ n₃ φ =
      blochDFT1D n₃ (φ 2) ⊗ₖ (blochDFT1D n₂ (φ 1) ⊗ₖ blochDFT1D n₁ (φ 0)) := by rfl

@[simp]
lemma blochDFT3D_apply (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ)
    (x m : Grid3D n₁ n₂ n₃) :
    blochDFT3D n₁ n₂ n₃ φ x m =
      blochDFT1D n₃ (φ 2) x.1 m.1 *
        (blochDFT1D n₂ (φ 1) x.2.1 m.2.1 * blochDFT1D n₁ (φ 0) x.2.2 m.2.2) := by rfl

/-- Explicit 3D Bloch DFT basis function `ψ_{pqr}(i,j,k)` normalized by `n^{-1/2}`. -/
noncomputable def blochDFTFun (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ)
    (m x : Grid3D n₁ n₂ n₃) : ℂ :=
  ((1 / Real.sqrt ((n₁ * n₂ * n₃ : ℕ) : ℝ) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((x.2.2 : ℕ) : ℝ) * blochAngle1D n₁ (φ 0) m.2.2 +
      ((x.2.1 : ℕ) : ℝ) * blochAngle1D n₂ (φ 1) m.2.1 +
      ((x.1 : ℕ) : ℝ) * blochAngle1D n₃ (φ 2) m.1))

lemma blochDFTFun_def (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ) (m x : Grid3D n₁ n₂ n₃) :
    blochDFTFun n₁ n₂ n₃ φ m x =
      ((1 / Real.sqrt ((n₁ * n₂ * n₃ : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((x.2.2 : ℕ) : ℝ) * blochAngle1D n₁ (φ 0) m.2.2 +
          ((x.2.1 : ℕ) : ℝ) * blochAngle1D n₂ (φ 1) m.2.1 +
          ((x.1 : ℕ) : ℝ) * blochAngle1D n₃ (φ 2) m.1)) := by rfl

end BlochShifts

end Papers.arxiv_2606_03599
