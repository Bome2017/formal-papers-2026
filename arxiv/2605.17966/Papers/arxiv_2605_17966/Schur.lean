module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Control-Channel Informativity for
   Koopman EDMDc under Behavior-Policy Data", arXiv:2605.17966,
   https://arxiv.org/abs/2605.17966. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17966.Defs

import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Schur Complement Characterization of the EDMDc Control-Channel Certificate

Formalizes Section 2 Proposition 1 and Appendix A of
Yue Wu, *"Control-Channel Informativity for Koopman EDMDc under Behavior-Policy Data"*
(`arXiv:2605.17966`).

## Main declarations

- `Papers.arxiv_2605_17966.empInfoMatrix_eq_fromBlocks`: $2 \times 2$ block decomposition of the
  empirical information matrix $G = \frac{1}{N} \Phi \Phi^\top$.
- `Papers.arxiv_2605_17966.empResidualCov_eq_schur`: Schur-complement identity
  $\frac{1}{N} U_\perp U_\perp^\top = G_{uu} - G_{uz} G_{zz}^\dagger G_{zu}$.
- `Papers.arxiv_2605_17966.empInfoMatrix_posDef_iff_empResidualCov_posDef` and
  `Papers.arxiv_2605_17966.creg_pos_iff_cint_pos`: positive-definiteness and strict-positivity
  equivalences under $G_{zz} \succ 0$.
- `Papers.arxiv_2605_17966.inv_jointFeatureGram_toBlocks₂₂` and
  `Papers.arxiv_2605_17966.inv_jointFeatureGram_apply_inr`: lower-right inverse block identity
  for $(\Phi \Phi^\top)^{-1}$.
- `Papers.arxiv_2605_17966.prop_schur`: bundled Section 2 Proposition 1.

## Source correspondence

- `main.tex`, Section 2 (`\label{prop:schur}`,
  lines 127–141) and Appendix A (lines 377–386).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_17966

open Matrix

section SchurIdentities

variable {ιZ ιU ιN : Type*}

/-- Block decomposition of the empirical information matrix
$G = \frac{1}{N}\Phi\Phi^\top = \begin{bmatrix} G_{zz} & G_{zu} \\ G_{uz} & G_{uu} \end{bmatrix}$
where $G_{zz} = N^{-1} Z Z^\top$, $G_{zu} = N^{-1} Z U^\top$, $G_{uz} = N^{-1} U Z^\top$, and
$G_{uu} = N^{-1} U U^\top$. -/
theorem empInfoMatrix_eq_fromBlocks [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    empInfoMatrix Z U = Matrix.fromBlocks
      ((Fintype.card ιN : ℝ)⁻¹ • (Z * Zᵀ))
      ((Fintype.card ιN : ℝ)⁻¹ • (Z * Uᵀ))
      ((Fintype.card ιN : ℝ)⁻¹ • (U * Zᵀ))
      ((Fintype.card ιN : ℝ)⁻¹ • (U * Uᵀ)) := by
  rw [empInfoMatrix_def, jointFeatureMatrix_mul_transpose, Matrix.fromBlocks_smul]

/-- Schur-complement identity:
$\frac{1}{N} U_\perp U_\perp^\top = G_{uu} - G_{uz} G_{zz}^\dagger G_{zu}$. -/
theorem empResidualCov_eq_schur [Fintype ιZ] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    (Fintype.card ιN : ℝ)⁻¹ • (residualInput Z U * (residualInput Z U)ᵀ) =
      (Fintype.card ιN : ℝ)⁻¹ • (U * Uᵀ) -
        ((Fintype.card ιN : ℝ)⁻¹ • (U * Zᵀ)) *
          ((Fintype.card ιN : ℝ)⁻¹ • (Z * Zᵀ)).pinv *
          ((Fintype.card ιN : ℝ)⁻¹ • (Z * Uᵀ)) := by
  by_cases hN : (Fintype.card ιN : ℝ) = 0
  · simp [hN]
  · have hinvN : (Fintype.card ιN : ℝ)⁻¹ ≠ 0 := inv_ne_zero hN
    rw [pinv_smul_of_ne_zero (Z * Zᵀ) hinvN, inv_inv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_inv_cancel₀ hN, mul_one, residualInput_mul_transpose_eq_sub, smul_sub]
    simp only [Matrix.mul_assoc]

/-- Under $G_{zz} = N^{-1} Z Z^\top \succ 0$, the joint empirical information matrix $G$ is
positive definite if and only if the empirical residual input covariance
$N^{-1} U_\perp U_\perp^\top$ is positive definite. -/
theorem empInfoMatrix_posDef_iff_empResidualCov_posDef [Fintype ιZ] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ)
    (hGzz : ((Fintype.card ιN : ℝ)⁻¹ • (Z * Zᵀ)).PosDef) :
    (empInfoMatrix Z U).PosDef ↔
      ((Fintype.card ιN : ℝ)⁻¹ • (residualInput Z U * (residualInput Z U)ᵀ)).PosDef := by
  rw [empInfoMatrix_eq_fromBlocks]
  have hzu_conj :
      ((Fintype.card ιN : ℝ)⁻¹ • (Z * Uᵀ))ᴴ = (Fintype.card ιN : ℝ)⁻¹ • (U * Zᵀ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← hzu_conj, Matrix.PosDef.fromBlocks_iff_pinv₁₁, hzu_conj,
    ← empResidualCov_eq_schur Z U]
  exact and_iff_right hGzz

/-- Under $G_{zz} = N^{-1} Z Z^\top \succ 0$ and nonempty control space, the joint certificate
$C_{\mathrm{reg}}$ is strictly positive if and only if the conditional intervention certificate
$C_{\mathrm{int}}$ is strictly positive. -/
theorem creg_pos_iff_cint_pos [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιN] [DecidableEq ιN] [Nonempty ιU]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ)
    (hGzz : ((Fintype.card ιN : ℝ)⁻¹ • (Z * Zᵀ)).PosDef) :
    0 < creg Z U ↔ 0 < cint Z U := by
  have : Nonempty (ιZ ⊕ ιU) := ⟨Sum.inr (Classical.arbitrary ιU)⟩
  rw [creg_pos_iff_posDef, cint_pos_iff_posDef,
    empInfoMatrix_posDef_iff_empResidualCov_posDef Z U hGzz]

/-- Lower-right block of the inverse of a $2 \times 2$ block matrix with invertible $(1,1)$ block
and invertible Schur complement. -/
theorem inv_fromBlocks₁₁_toBlocks₂₂ {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (hA : IsUnit A) (hS : IsUnit (D - C * A⁻¹ * B)) :
    (Matrix.fromBlocks A B C D)⁻¹.toBlocks₂₂ = (D - C * A⁻¹ * B)⁻¹ := by
  cases hA.nonempty_invertible
  have hS' : IsUnit (D - C * ⅟A * B) := by rwa [Matrix.invOf_eq_nonsing_inv]
  cases hS'.nonempty_invertible
  let _ := Matrix.fromBlocks₁₁Invertible A B C D
  rw [← Matrix.invOf_eq_nonsing_inv (Matrix.fromBlocks A B C D),
    Matrix.invOf_fromBlocks₁₁_eq, Matrix.toBlocks_fromBlocks₂₂,
    Matrix.invOf_eq_nonsing_inv, Matrix.invOf_eq_nonsing_inv]

/-- When $\Phi \Phi^\top \succ 0$, both $Z Z^\top$ and $U_\perp U_\perp^\top$ are positive
definite, and the lower-right block of $(\Phi \Phi^\top)^{-1}$ equals
$(U_\perp U_\perp^\top)^{-1}$. -/
theorem inv_jointFeatureGram_toBlocks₂₂ [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ)
    (hGram : (jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ).PosDef) :
    (Z * Zᵀ).PosDef ∧
      (residualInput Z U * (residualInput Z U)ᵀ).PosDef ∧
      ((jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ)⁻¹).toBlocks₂₂ =
        (residualInput Z U * (residualInput Z U)ᵀ)⁻¹ := by
  have hGram' : (Matrix.fromBlocks (Z * Zᵀ) (Z * Uᵀ) (U * Zᵀ) (U * Uᵀ)).PosDef := by
    simpa only [jointFeatureMatrix_mul_transpose] using hGram
  have hzu_conj : (Z * Uᵀ)ᴴ = U * Zᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [← hzu_conj, Matrix.PosDef.fromBlocks_iff_pinv₁₁, hzu_conj] at hGram'
  obtain ⟨hZZ, hSchur⟩ := hGram'
  have hZZ_pinv : (Z * Zᵀ).pinv = (Z * Zᵀ)⁻¹ := IsUnit.pinv_eq_inv hZZ.isUnit
  have hSchur' : (residualInput Z U * (residualInput Z U)ᵀ).PosDef := by
    simpa only [residualInput_mul_transpose_eq_sub, Matrix.mul_assoc] using hSchur
  have hResEq : U * Uᵀ - U * Zᵀ * (Z * Zᵀ)⁻¹ * (Z * Uᵀ) =
      residualInput Z U * (residualInput Z U)ᵀ := by
    rw [residualInput_mul_transpose_eq_sub, hZZ_pinv]
    simp only [Matrix.mul_assoc]
  refine ⟨hZZ, hSchur', ?_⟩
  rw [jointFeatureMatrix_mul_transpose]
  have hinv := inv_fromBlocks₁₁_toBlocks₂₂ (Z * Zᵀ) (Z * Uᵀ) (U * Zᵀ) (U * Uᵀ)
    hZZ.isUnit (by rw [hResEq]; exact hSchur'.isUnit)
  simpa only [hResEq] using hinv

/-- Entrywise lower-right inverse block formula for $(\Phi \Phi^\top)^{-1}$ when
$\Phi \Phi^\top \succ 0$. -/
theorem inv_jointFeatureGram_apply_inr [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ)
    (hGram : (jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ).PosDef) (i j : ιU) :
    ((jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ)⁻¹) (Sum.inr i) (Sum.inr j) =
      (residualInput Z U * (residualInput Z U)ᵀ)⁻¹ i j := by
  have h := (inv_jointFeatureGram_toBlocks₂₂ Z U hGram).2.2
  exact congrFun (congrFun h i) j

/-- Bundled Section 2 Proposition 1: block decomposition of the empirical
information matrix $G$, the Schur-complement identity, positive-definiteness
equivalence under $G_{zz} \succ 0$, and the lower-right inverse block formula when
$\Phi \Phi^\top \succ 0$. -/
theorem prop_schur [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) :
    (empInfoMatrix Z U = Matrix.fromBlocks
        ((Fintype.card ιN : ℝ)⁻¹ • (Z * Zᵀ))
        ((Fintype.card ιN : ℝ)⁻¹ • (Z * Uᵀ))
        ((Fintype.card ιN : ℝ)⁻¹ • (U * Zᵀ))
        ((Fintype.card ιN : ℝ)⁻¹ • (U * Uᵀ))) ∧
      (((Fintype.card ιN : ℝ)⁻¹ • (residualInput Z U * (residualInput Z U)ᵀ)) =
        (Fintype.card ιN : ℝ)⁻¹ • (U * Uᵀ) -
          ((Fintype.card ιN : ℝ)⁻¹ • (U * Zᵀ)) *
            ((Fintype.card ιN : ℝ)⁻¹ • (Z * Zᵀ)).pinv *
            ((Fintype.card ιN : ℝ)⁻¹ • (Z * Uᵀ))) ∧
      ((((Fintype.card ιN : ℝ)⁻¹ • (Z * Zᵀ)).PosDef) →
        ((empInfoMatrix Z U).PosDef ↔
          ((Fintype.card ιN : ℝ)⁻¹ • (residualInput Z U * (residualInput Z U)ᵀ)).PosDef)) ∧
      ((jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ).PosDef →
        ((jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ)⁻¹).toBlocks₂₂ =
          (residualInput Z U * (residualInput Z U)ᵀ)⁻¹) :=
  ⟨empInfoMatrix_eq_fromBlocks Z U,
    empResidualCov_eq_schur Z U,
    empInfoMatrix_posDef_iff_empResidualCov_posDef Z U,
    fun h ↦ (inv_jointFeatureGram_toBlocks₂₂ Z U h).2.2⟩

end SchurIdentities

end Papers.arxiv_2605_17966
