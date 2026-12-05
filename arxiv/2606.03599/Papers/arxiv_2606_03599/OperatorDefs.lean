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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2606_03599.BlochDefs

/-!
# Rotated Staggered Derivative Reconstruction Definitions

Body-diagonal step length `h_d`, unit body-diagonal directions `d̃_ℓ`, reconstruction coefficients
`c_s`, body-diagonal Bloch shift operators `S_{d_ℓ}`, forward differences `D_{d_ℓ}`, reconstructed
lattice derivatives `D̃_s`, scaled derivatives `D̂_s`, and Cartesian physical derivatives `𝒟_m`.

## Main declarations

- `Papers.arxiv_2606_03599.bodyDiagLength`, `Papers.arxiv_2606_03599.bodyDiagSign2`,
  `Papers.arxiv_2606_03599.bodyDiagSign3`, `Papers.arxiv_2606_03599.bodyDiagDir`,
  `Papers.arxiv_2606_03599.reconCoeff`, `Papers.arxiv_2606_03599.bodyDiagShift`,
  `Papers.arxiv_2606_03599.bodyDiagDiff`, `Papers.arxiv_2606_03599.reconDeriv`,
  `Papers.arxiv_2606_03599.scaledDerivOp`, `Papers.arxiv_2606_03599.cartDerivOp`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Sections 3.2 and 3.3
  (`\label{eq:d_tilde_3d_main}`–`\label{eq:Dcal_cartesian_transform_main}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex

/-! ### Rotated Staggered Derivative Operators -/

section RotatedStaggered

/-- Body-diagonal step length `h_d = √(h₁² + h₂² + h₃²)`. -/
noncomputable def bodyDiagLength (h : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2)

lemma bodyDiagLength_def (h : Fin 3 → ℝ) :
    bodyDiagLength h = Real.sqrt (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) := by rfl

/-- Sign choice `ε₂ ∈ {±1}` for the four body-diagonal directions `ℓ ∈ Fin 4`:
`0 ↦ +1`, `1 ↦ +1`, `2 ↦ -1`, `3 ↦ -1`. -/
def bodyDiagSign2 (ℓ : Fin 4) : ℝ :=
  if ℓ = 0 ∨ ℓ = 1 then 1 else -1

lemma bodyDiagSign2_def (ℓ : Fin 4) :
    bodyDiagSign2 ℓ = if ℓ = 0 ∨ ℓ = 1 then 1 else -1 := by rfl

@[simp] lemma bodyDiagSign2_zero : bodyDiagSign2 0 = 1 := by rfl
@[simp] lemma bodyDiagSign2_one : bodyDiagSign2 1 = 1 := by rfl
@[simp] lemma bodyDiagSign2_two : bodyDiagSign2 2 = -1 := by rfl
@[simp] lemma bodyDiagSign2_three : bodyDiagSign2 3 = -1 := by rfl

/-- Third-axis sign `ε₃ ∈ {±1}` for body-diagonal direction `ℓ ∈ Fin 4`:
`0 ↦ +1`, `1 ↦ -1`, `2 ↦ +1`, `3 ↦ -1`. -/
def bodyDiagSign3 (ℓ : Fin 4) : ℝ :=
  if ℓ = 0 ∨ ℓ = 2 then 1 else -1

lemma bodyDiagSign3_def (ℓ : Fin 4) :
    bodyDiagSign3 ℓ = if ℓ = 0 ∨ ℓ = 2 then 1 else -1 := by rfl

@[simp] lemma bodyDiagSign3_zero : bodyDiagSign3 0 = 1 := by rfl
@[simp] lemma bodyDiagSign3_one : bodyDiagSign3 1 = -1 := by rfl
@[simp] lemma bodyDiagSign3_two : bodyDiagSign3 2 = 1 := by rfl
@[simp] lemma bodyDiagSign3_three : bodyDiagSign3 3 = -1 := by rfl

/-- The four unit body-diagonal directions `d̃_ℓ` in reduced lattice coordinates. -/
noncomputable def bodyDiagDir (h : Fin 3 → ℝ) (ℓ : Fin 4) : Fin 3 → ℝ :=
  ![h 0 / bodyDiagLength h,
    bodyDiagSign2 ℓ * h 1 / bodyDiagLength h,
    bodyDiagSign3 ℓ * h 2 / bodyDiagLength h]

lemma bodyDiagDir_def (h : Fin 3 → ℝ) (ℓ : Fin 4) :
    bodyDiagDir h ℓ = ![h 0 / bodyDiagLength h,
      bodyDiagSign2 ℓ * h 1 / bodyDiagLength h,
      bodyDiagSign3 ℓ * h 2 / bodyDiagLength h] := by rfl

/-- Derivative reconstruction coefficient `c_s = h_d / (4 * h_s)`. -/
noncomputable def reconCoeff (h : Fin 3 → ℝ) (s : Fin 3) : ℝ :=
  bodyDiagLength h / (4 * h s)

lemma reconCoeff_def (h : Fin 3 → ℝ) (s : Fin 3) :
    reconCoeff h s = bodyDiagLength h / (4 * h s) := by rfl

/-- Body-diagonal Bloch shift operators `S_{d_ℓ}` for `ℓ ∈ Fin 4`:
`S_{d₁} = H₃ H₂ H₁`, `S_{d₂} = H₃⁻¹ H₂ H₁`, `S_{d₃} = H₃ H₂⁻¹ H₁`, `S_{d₄} = H₃⁻¹ H₂⁻¹ H₁`. -/
noncomputable def bodyDiagShift (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ) (ℓ : Fin 4) :
    Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ :=
  let H1 := shiftH1 n₁ n₂ n₃ (φ 0)
  let H2 := shiftH2 n₁ n₂ n₃ (φ 1)
  let H3 := shiftH3 n₁ n₂ n₃ (φ 2)
  match ℓ with
  | 0 => H3 * H2 * H1
  | 1 => H3⁻¹ * H2 * H1
  | 2 => H3 * H2⁻¹ * H1
  | 3 => H3⁻¹ * H2⁻¹ * H1

lemma bodyDiagShift_def (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ) (ℓ : Fin 4) :
    bodyDiagShift n₁ n₂ n₃ φ ℓ =
      let H1 := shiftH1 n₁ n₂ n₃ (φ 0)
      let H2 := shiftH2 n₁ n₂ n₃ (φ 1)
      let H3 := shiftH3 n₁ n₂ n₃ (φ 2)
      match ℓ with
      | 0 => H3 * H2 * H1
      | 1 => H3⁻¹ * H2 * H1
      | 2 => H3 * H2⁻¹ * H1
      | 3 => H3⁻¹ * H2⁻¹ * H1 := by rfl

/-- Forward finite-difference operator `D_{d_ℓ} = (S_{d_ℓ} - I) / h_d`. -/
noncomputable def bodyDiagDiff (n₁ n₂ n₃ : ℕ) (h φ : Fin 3 → ℝ) (ℓ : Fin 4) :
    Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ :=
  ((1 / bodyDiagLength h : ℝ) : ℂ) • (bodyDiagShift n₁ n₂ n₃ φ ℓ - 1)

lemma bodyDiagDiff_def (n₁ n₂ n₃ : ℕ) (h φ : Fin 3 → ℝ) (ℓ : Fin 4) :
    bodyDiagDiff n₁ n₂ n₃ h φ ℓ =
      ((1 / bodyDiagLength h : ℝ) : ℂ) • (bodyDiagShift n₁ n₂ n₃ φ ℓ - 1) := by rfl

/-- Reconstructed lattice-coordinate derivative operator `D̃_s` (`s = 0, 1, 2`). -/
noncomputable def reconDeriv (n₁ n₂ n₃ : ℕ) (h φ : Fin 3 → ℝ) (s : Fin 3) :
    Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ :=
  let D := bodyDiagDiff n₁ n₂ n₃ h φ
  match s with
  | 0 => ((reconCoeff h 0 : ℝ) : ℂ) • (D 0 + D 1 + D 2 + D 3)
  | 1 => ((reconCoeff h 1 : ℝ) : ℂ) • (D 0 + D 1 - D 2 - D 3)
  | 2 => ((reconCoeff h 2 : ℝ) : ℂ) • (D 0 - D 1 + D 2 - D 3)

lemma reconDeriv_def (n₁ n₂ n₃ : ℕ) (h φ : Fin 3 → ℝ) (s : Fin 3) :
    reconDeriv n₁ n₂ n₃ h φ s =
      let D := bodyDiagDiff n₁ n₂ n₃ h φ
      match s with
      | 0 => ((reconCoeff h 0 : ℝ) : ℂ) • (D 0 + D 1 + D 2 + D 3)
      | 1 => ((reconCoeff h 1 : ℝ) : ℂ) • (D 0 + D 1 - D 2 - D 3)
      | 2 => ((reconCoeff h 2 : ℝ) : ℂ) • (D 0 - D 1 + D 2 - D 3) := by rfl

/-- Scaled derivative operator `D̂_s = -I • D̃_s`. -/
noncomputable def scaledDerivOp (n₁ n₂ n₃ : ℕ) (h φ : Fin 3 → ℝ) (s : Fin 3) :
    Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ :=
  (-Complex.I) • reconDeriv n₁ n₂ n₃ h φ s

lemma scaledDerivOp_def (n₁ n₂ n₃ : ℕ) (h φ : Fin 3 → ℝ) (s : Fin 3) :
    scaledDerivOp n₁ n₂ n₃ h φ s = (-Complex.I) • reconDeriv n₁ n₂ n₃ h φ s := by rfl

/-- Cartesian physical derivative matrix `𝒟_m = ∑ s, (A_lat⁻¹)_{s,m} D̂_s`. -/
noncomputable def cartDerivOp (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (h φ : Fin 3 → ℝ) (m : Fin 3) :
    Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ :=
  ∑ s : Fin 3, ((A_lat⁻¹ s m : ℝ) : ℂ) • scaledDerivOp n₁ n₂ n₃ h φ s

lemma cartDerivOp_def (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (h φ : Fin 3 → ℝ) (m : Fin 3) :
    cartDerivOp n₁ n₂ n₃ A_lat h φ m =
      ∑ s : Fin 3, ((A_lat⁻¹ s m : ℝ) : ℂ) • scaledDerivOp n₁ n₂ n₃ h φ s := by rfl

end RotatedStaggered

end Papers.arxiv_2606_03599
