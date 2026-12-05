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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2606_03599.OperatorDefs

/-!
# Discrete Voigt Divergence and Stiffness Matrix Definitions

Voigt divergence stencil `voigtDivEntry` in `[11, 22, 33, 23, 13, 12]` ordering, local `3 × 6`
divergence matrix `voigtDivMatrix`, block divergence matrix `voigtDivBlockMatrix`, discrete
Bloch-periodic divergence matrix `B_h(k)`, and discrete Hermitian stiffness matrix
`A_h(k) = B_h(k) C_h B_h(k)^H`.

## Main declarations

- `Papers.arxiv_2606_03599.voigtDivEntry`, `Papers.arxiv_2606_03599.voigtDivMatrix`,
  `Papers.arxiv_2606_03599.voigtDivBlockMatrix`, `Papers.arxiv_2606_03599.discreteDivMat`,
  `Papers.arxiv_2606_03599.discreteStiffMat`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Section 3.3
  (`\label{eq:B_discrete_main}`–`\label{eq:discrete_GEP_main}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex

/-! ### Voigt Divergence and Discrete Stiffness Operators -/

section VoigtDiscreteOperators

/-- Voigt divergence stencil entry picking component `0, 1, 2` of `D : Fin 3 → α` at
`(u, w) : Fin 3 × Fin 6` using Voigt ordering `[11, 22, 33, 23, 13, 12]`. -/
def voigtDivEntry {α : Type*} [Zero α] (D : Fin 3 → α) (u : Fin 3) (w : Fin 6) : α :=
  match u, w with
  | 0, 0 => D 0 | 0, 4 => D 2 | 0, 5 => D 1
  | 1, 1 => D 1 | 1, 3 => D 2 | 1, 5 => D 0
  | 2, 2 => D 2 | 2, 3 => D 1 | 2, 4 => D 0
  | _, _ => 0

lemma voigtDivEntry_def {α : Type*} [Zero α] (D : Fin 3 → α) (u : Fin 3) (w : Fin 6) :
    voigtDivEntry D u w =
      if u = 0 then (if w = 0 then D 0 else if w = 4 then D 2 else if w = 5 then D 1 else 0)
      else if u = 1 then (if w = 1 then D 1 else if w = 3 then D 2 else if w = 5 then D 0 else 0)
      else if w = 2 then D 2 else if w = 3 then D 1 else if w = 4 then D 0 else 0 := by
  fin_cases u <;> fin_cases w <;> rfl

@[simp] lemma voigtDivEntry_0_0 {α : Type*} [Zero α] (D : Fin 3 → α) :
    voigtDivEntry D 0 0 = D 0 := by rfl
@[simp] lemma voigtDivEntry_0_4 {α : Type*} [Zero α] (D : Fin 3 → α) :
    voigtDivEntry D 0 4 = D 2 := by rfl
@[simp] lemma voigtDivEntry_0_5 {α : Type*} [Zero α] (D : Fin 3 → α) :
    voigtDivEntry D 0 5 = D 1 := by rfl
@[simp] lemma voigtDivEntry_1_1 {α : Type*} [Zero α] (D : Fin 3 → α) :
    voigtDivEntry D 1 1 = D 1 := by rfl
@[simp] lemma voigtDivEntry_1_3 {α : Type*} [Zero α] (D : Fin 3 → α) :
    voigtDivEntry D 1 3 = D 2 := by rfl
@[simp] lemma voigtDivEntry_1_5 {α : Type*} [Zero α] (D : Fin 3 → α) :
    voigtDivEntry D 1 5 = D 0 := by rfl
@[simp] lemma voigtDivEntry_2_2 {α : Type*} [Zero α] (D : Fin 3 → α) :
    voigtDivEntry D 2 2 = D 2 := by rfl
@[simp] lemma voigtDivEntry_2_3 {α : Type*} [Zero α] (D : Fin 3 → α) :
    voigtDivEntry D 2 3 = D 1 := by rfl
@[simp] lemma voigtDivEntry_2_4 {α : Type*} [Zero α] (D : Fin 3 → α) :
    voigtDivEntry D 2 4 = D 0 := by rfl
@[simp] lemma voigtDivEntry_zero {α : Type*} [AddMonoid α] (u : Fin 3) (w : Fin 6) :
    voigtDivEntry (fun _ : Fin 3 ↦ (0 : α)) u w = 0 := by fin_cases u <;> fin_cases w <;> rfl

/-- Local `3 × 6` Voigt divergence matrix built from three scalar symbols `D : Fin 3 → α`. -/
def voigtDivMatrix {α : Type*} [Zero α] (D : Fin 3 → α) : Matrix (Fin 3) (Fin 6) α :=
  Matrix.of (voigtDivEntry D)

lemma voigtDivMatrix_def {α : Type*} [Zero α] (D : Fin 3 → α) :
    voigtDivMatrix D = Matrix.of (voigtDivEntry D) := by rfl

@[simp] lemma voigtDivMatrix_apply {α : Type*} [Zero α] (D : Fin 3 → α) (u : Fin 3) (w : Fin 6) :
    voigtDivMatrix D u w = voigtDivEntry D u w := by rfl

/-- Block `3 × 6` Voigt divergence matrix built from three `ι × ι` operator blocks
`D : Fin 3 → Matrix ι ι α`. -/
def voigtDivBlockMatrix {ι α : Type*} [Zero α] (D : Fin 3 → Matrix ι ι α) :
    Matrix (Fin 3 × ι) (Fin 6 × ι) α :=
  Matrix.of fun p q ↦ voigtDivEntry D p.1 q.1 p.2 q.2

lemma voigtDivBlockMatrix_def {ι α : Type*} [Zero α] (D : Fin 3 → Matrix ι ι α) :
    voigtDivBlockMatrix D = Matrix.of fun p q ↦ voigtDivEntry D p.1 q.1 p.2 q.2 := by rfl

@[simp] lemma voigtDivBlockMatrix_apply {ι α : Type*} [Zero α] (D : Fin 3 → Matrix ι ι α)
    (u : Fin 3) (x : ι) (w : Fin 6) (y : ι) :
    voigtDivBlockMatrix D (u, x) (w, y) = voigtDivEntry D u w x y := by rfl

/-- Discrete Bloch-periodic divergence matrix `B_h(k) ∈ ℂ^{(3n) × (6n)}`. -/
noncomputable def discreteDivMat (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (h φ : Fin 3 → ℝ) : Matrix (VelIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ :=
  voigtDivBlockMatrix (cartDerivOp n₁ n₂ n₃ A_lat h φ)

lemma discreteDivMat_def (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (h φ : Fin 3 → ℝ) :
    discreteDivMat n₁ n₂ n₃ A_lat h φ =
      voigtDivBlockMatrix (cartDerivOp n₁ n₂ n₃ A_lat h φ) := by rfl

@[simp] lemma discreteDivMat_apply (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (h φ : Fin 3 → ℝ) (u : Fin 3) (x : Grid3D n₁ n₂ n₃)
    (w : Fin 6) (y : Grid3D n₁ n₂ n₃) :
    discreteDivMat n₁ n₂ n₃ A_lat h φ (u, x) (w, y) =
      voigtDivEntry (cartDerivOp n₁ n₂ n₃ A_lat h φ) u w x y := by rfl

/-- Discrete Hermitian stiffness matrix `A_h(k) = B_h(k) * C_h * B_h(k)ᴴ`. -/
noncomputable def discreteStiffMat (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (h φ : Fin 3 → ℝ) (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ) :
    Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ :=
  let B := discreteDivMat n₁ n₂ n₃ A_lat h φ
  B * C_h * Bᴴ

lemma discreteStiffMat_def (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (h φ : Fin 3 → ℝ) (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ) :
    discreteStiffMat n₁ n₂ n₃ A_lat h φ C_h =
      discreteDivMat n₁ n₂ n₃ A_lat h φ * C_h *
        (discreteDivMat n₁ n₂ n₃ A_lat h φ)ᴴ := by rfl

end VoigtDiscreteOperators

end Papers.arxiv_2606_03599
