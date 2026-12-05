module

/- Source paper attribution (adapted work):
Title: The Singer--Zauner gap for equiangular tight frames
Authors: Matthew Fickus, John Jasper, Dustin G. Mixon
Source: arXiv:2605.28738 (v1), https://arxiv.org/abs/2605.28738v1
Copyright: Copyright (c) 2026 Matthew Fickus, John Jasper, Dustin G. Mixon
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2605_28738.EquiangularTightFrame

import TauCeti.Analysis.Matrix.OrthogonalRows

/-!
# Block Form Reduction and Gram Product Computation

Formalization of the unitary-and-phase block-form reduction `\eqref{eq.block form}`, the
unit-norm tight-frame and zero-row-sum properties of the lower-right block `Y`, and the Gram
matrix block expansion from Sections 1 and 2 of `arXiv:2605.28738v1`
(`singer_zauner_arxiv.tex`).

## Main declarations

* `blockSplitEquiv`, `blockFormMatrix`, `blockFormMatrix_def`.
* `conjTranspose_mul_blockFormMatrix`, `blockFormMatrix_mul_conjTranspose`.
* `isComplexUNTF_of_blockForm`, `mulVec_ones_eq_zero_of_blockForm`,
  `exists_blockForm`.

## Source correspondence

Anchored to `singer_zauner_arxiv.tex`:
* Lines 64–73 (`\eqref{eq.block form}`): `blockFormMatrix`, `exists_blockForm`,
  `isComplexUNTF_of_blockForm`, `mulVec_ones_eq_zero_of_blockForm`.
* Lines 101–116: `conjTranspose_mul_blockFormMatrix`,
  `blockFormMatrix_mul_conjTranspose`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_28738

open scoped Matrix

section BlockFormDefs

/-- Canonical splitting `Fin 1 ⊕ Fin (m - 1) ≃ Fin m` for `0 < m`. -/
def blockSplitEquiv {m : ℕ} (hm : 0 < m) : Fin 1 ⊕ Fin (m - 1) ≃ Fin m :=
  (finSumFinEquiv (m := 1) (n := m - 1)).trans (finCongr (Nat.add_sub_of_le hm))

@[simp]
theorem blockSplitEquiv_inl {m : ℕ} (hm : 0 < m) (i : Fin 1) :
    blockSplitEquiv hm (Sum.inl i) = ⟨0, hm⟩ := by
  ext
  simp [blockSplitEquiv, Fin.fin_one_eq_zero i]

@[simp]
theorem blockSplitEquiv_inr {m : ℕ} (hm : 0 < m) (i : Fin (m - 1)) :
    (blockSplitEquiv hm (Sum.inr i) : ℕ) = i.1 + 1 := by
  simp [blockSplitEquiv, Nat.add_comm]

/-- The complex block matrix with top-left entry `1`, top-right block `α • 1ᵀ`, bottom-left
block `0`, and bottom-right block `√(1 - α ^ 2) • Y`, indexed over
`Fin 1 ⊕ Fin (d - 1)` by `Fin 1 ⊕ Fin (n - 1)`. -/
noncomputable def blockFormMatrix (d n : ℕ) (α : ℝ)
    (Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ) :
    Matrix (Fin 1 ⊕ Fin (d - 1)) (Fin 1 ⊕ Fin (n - 1)) ℂ :=
  Matrix.fromBlocks
    (1 : Matrix (Fin 1) (Fin 1) ℂ)
    ((α : ℂ) • (Matrix.allOnesMatrix (Fin 1) (Fin (n - 1)) : Matrix (Fin 1) (Fin (n - 1)) ℂ))
    (0 : Matrix (Fin (d - 1)) (Fin 1) ℂ)
    (((Real.sqrt (1 - α ^ 2) : ℝ) : ℂ) • Y)

/-- Definitional expansion of `blockFormMatrix`. -/
theorem blockFormMatrix_def (d n : ℕ) (α : ℝ) (Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ) :
    blockFormMatrix d n α Y = Matrix.fromBlocks
      (1 : Matrix (Fin 1) (Fin 1) ℂ)
      ((α : ℂ) • (Matrix.allOnesMatrix (Fin 1) (Fin (n - 1)) : Matrix (Fin 1) (Fin (n - 1)) ℂ))
      (0 : Matrix (Fin (d - 1)) (Fin 1) ℂ)
      (((Real.sqrt (1 - α ^ 2) : ℝ) : ℂ) • Y) := rfl

end BlockFormDefs

section BlockFormProducts

private lemma conjTranspose_allOnesMatrix (m n : Type*) :
    (Matrix.allOnesMatrix m n : Matrix m n ℂ)ᴴ = Matrix.allOnesMatrix n m := by
  ext i j; simp [Matrix.conjTranspose_apply]

private lemma allOnesMatrix_finOne_mul_allOnesMatrix (n : ℕ) :
    (Matrix.allOnesMatrix (Fin (n - 1)) (Fin 1) : Matrix (Fin (n - 1)) (Fin 1) ℂ) *
      (Matrix.allOnesMatrix (Fin 1) (Fin (n - 1)) : Matrix (Fin 1) (Fin (n - 1)) ℂ) =
      Matrix.allOnesMatrix (Fin (n - 1)) (Fin (n - 1)) := by
  ext i j; simp [Matrix.mul_apply]

/-- Explicit block computation of `(blockFormMatrix d n α Y)ᴴ * blockFormMatrix d n α Y` when
`α ^ 2 ≤ 1`. -/
theorem conjTranspose_mul_blockFormMatrix {d n : ℕ} {α : ℝ} (hα : α ^ 2 ≤ 1)
    (Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ) :
    (blockFormMatrix d n α Y)ᴴ * blockFormMatrix d n α Y = Matrix.fromBlocks
      (1 : Matrix (Fin 1) (Fin 1) ℂ)
      ((α : ℂ) • (Matrix.allOnesMatrix (Fin 1) (Fin (n - 1)) : Matrix (Fin 1) (Fin (n - 1)) ℂ))
      ((α : ℂ) • (Matrix.allOnesMatrix (Fin (n - 1)) (Fin 1) : Matrix (Fin (n - 1)) (Fin 1) ℂ))
      (((α ^ 2 : ℝ) : ℂ) • (Matrix.allOnesMatrix (Fin (n - 1)) (Fin (n - 1)) :
          Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) +
        ((1 - α ^ 2 : ℝ) : ℂ) • (Yᴴ * Y)) := by
  have hsq : Real.sqrt (1 - α ^ 2) * Real.sqrt (1 - α ^ 2) = 1 - α ^ 2 :=
    Real.mul_self_sqrt (sub_nonneg.mpr hα)
  rw [blockFormMatrix_def, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  congr 1
  · simp
  · simp [Matrix.conjTranspose_one]
  · simp [Matrix.conjTranspose_smul, conjTranspose_allOnesMatrix]
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, conjTranspose_allOnesMatrix,
      Matrix.smul_mul, Matrix.mul_smul, allOnesMatrix_finOne_mul_allOnesMatrix, smul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h1 : star (α : ℂ) * (α : ℂ) = ((α ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
    have h2 : star ((Real.sqrt (1 - α ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - α ^ 2) : ℝ) : ℂ) =
        ((1 - α ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hsq]
    rw [h1, h2]

/-- Explicit computation of `X' * X'ᴴ` when `X'` is in block form `blockFormMatrix d n α Y`. -/
theorem blockFormMatrix_mul_conjTranspose {d n : ℕ} {α : ℝ} (hα : α ^ 2 ≤ 1)
    (Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ) :
    blockFormMatrix d n α Y * (blockFormMatrix d n α Y)ᴴ = Matrix.fromBlocks
      (((1 + (n - 1 : ℕ) * α ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (((α * Real.sqrt (1 - α ^ 2) : ℝ) : ℂ) •
        ((Matrix.allOnesMatrix (Fin 1) (Fin (n - 1)) : Matrix (Fin 1) (Fin (n - 1)) ℂ) * Yᴴ))
      (((α * Real.sqrt (1 - α ^ 2) : ℝ) : ℂ) •
        (Y * (Matrix.allOnesMatrix (Fin (n - 1)) (Fin 1) : Matrix (Fin (n - 1)) (Fin 1) ℂ)))
      (((1 - α ^ 2 : ℝ) : ℂ) • (Y * Yᴴ)) := by
  have hsq : Real.sqrt (1 - α ^ 2) * Real.sqrt (1 - α ^ 2) = 1 - α ^ 2 :=
    Real.mul_self_sqrt (sub_nonneg.mpr hα)
  rw [blockFormMatrix_def, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  congr 1
  · rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.conjTranspose_smul,
      conjTranspose_allOnesMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
      Complex.conj_ofReal]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, sq]
    ring
  · rw [Matrix.conjTranspose_zero, Matrix.mul_zero, zero_add, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul]
  · rw [Matrix.zero_mul, zero_add, Matrix.conjTranspose_smul, conjTranspose_allOnesMatrix,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, mul_comm α]
  · rw [Matrix.zero_mul, zero_add, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hsq]

end BlockFormProducts

section BlockFormExtraction

private lemma submatrix_conjTranspose_equiv {l m n o : Type*}
    (M : Matrix l m ℂ) (el : n ≃ l) (em : o ≃ m) :
    (M.submatrix el em)ᴴ = (Mᴴ).submatrix em el := rfl

private lemma gram_diag_eq_one_of_norm {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℂ}
    {j : Fin n} (hj : ‖(Xᴴ * X) j j‖ = 1) :
    (Xᴴ * X) j j = 1 ∧ ‖Matrix.frameCol X j‖ ^ 2 = 1 := by
  have hre : (Xᴴ * X) j j = ((‖Matrix.frameCol X j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hsq : ‖Matrix.frameCol X j‖ ^ 2 = 1 := by
    rw [hre, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hj
    exact hj
  exact ⟨by rw [hre, hsq, Complex.ofReal_one], hsq⟩

/-- If `X'` is in block form `blockFormMatrix d n α Y` (`1 < d`, `1 < n`) and `X'` is a complex
`d × n` ETF with coherence `α`, then `Y` is a `(d - 1) × (n - 1)` complex unit norm tight frame
satisfying `Y *ᵥ 1 = 0`. -/
theorem isComplexUNTF_of_blockForm {d n : ℕ} (hd : 1 < d) (hn : 1 < n)
    {X' : Matrix (Fin d) (Fin n) ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgram : ∀ i j : Fin n, ‖(X'ᴴ * X') i j‖ = if i = j then 1 else α)
    (htight : X' * X'ᴴ = (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    {Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ}
    (hblock : X'.submatrix (blockSplitEquiv (lt_trans zero_lt_one hd))
      (blockSplitEquiv (lt_trans zero_lt_one hn)) = blockFormMatrix d n α Y) :
    IsComplexUNTF Y ∧ Y *ᵥ (fun _ ↦ (1 : ℂ)) = 0 := by
  have hd0 : 0 < d := lt_trans zero_lt_one hd
  have hn0 : 0 < n := lt_trans zero_lt_one hn
  obtain ⟨_, h1sub_eq, h1sub_pos⟩ :=
    isComplexETF_coherence_lt_one hd hn hα hβ hgram htight
  obtain ⟨hβ_eq, _, _⟩ := isComplexETF_tightBound_eq hd0 hα hβ hgram htight
  have hα_sq_le : α ^ 2 ≤ 1 := by nlinarith
  have h1sub_ne : ((1 - α ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1sub_pos.ne'
  let ed := blockSplitEquiv hd0
  let en := blockSplitEquiv hn0
  have hgram_sub : (blockFormMatrix d n α Y)ᴴ * blockFormMatrix d n α Y =
      (X'ᴴ * X').submatrix en en := by
    rw [← hblock, submatrix_conjTranspose_equiv, Matrix.submatrix_mul_equiv]
  have htight_sub : blockFormMatrix d n α Y * (blockFormMatrix d n α Y)ᴴ =
      (X' * X'ᴴ).submatrix ed ed := by
    rw [← hblock, submatrix_conjTranspose_equiv, Matrix.submatrix_mul_equiv]
  rw [conjTranspose_mul_blockFormMatrix hα_sq_le Y] at hgram_sub
  rw [blockFormMatrix_mul_conjTranspose hα_sq_le Y, htight] at htight_sub
  have hsub_one : ((β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).submatrix ed ed =
      Matrix.fromBlocks ((β : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0
        ((β : ℂ) • (1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ)) := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply, ed.injective.eq_iff]
  rw [hsub_one] at htight_sub
  have hblocks_tight := Matrix.fromBlocks_inj.mp htight_sub
  have hYtight : Y * Yᴴ =
      ((((n - 1 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) : ℝ) : ℂ) •
        (1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ) := by
    have hYY := hblocks_tight.2.2.2
    have hβ_div : β / (1 - α ^ 2) = ((n - 1 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) := by
      rw [hβ_eq, h1sub_eq, Nat.cast_sub hd0, Nat.cast_sub hn0, Nat.cast_one]
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
      have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (1 : ℝ) < d := by exact_mod_cast hd
        linarith
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (1 : ℝ) < n := by exact_mod_cast hn
        linarith
      field_simp [hd_pos.ne', hn_pos.ne', hd1_pos.ne', hn1_pos.ne']
    have hsmul := congrArg (fun M : Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ ↦
      ((1 - α ^ 2 : ℝ) : ℂ)⁻¹ • M) hYY
    rw [smul_smul, inv_mul_cancel₀ h1sub_ne, one_smul, smul_smul, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, ← div_eq_inv_mul, hβ_div] at hsmul
    exact hsmul
  have hYnorm : ∀ j : Fin (n - 1), ‖Matrix.frameCol Y j‖ = 1 := by
    intro j
    have hjj_norm : ‖(X'ᴴ * X') (en (Sum.inr j)) (en (Sum.inr j))‖ = 1 := by
      simpa using hgram (en (Sum.inr j)) (en (Sum.inr j))
    have hjj_one : (X'ᴴ * X') (en (Sum.inr j)) (en (Sum.inr j)) = 1 :=
      (gram_diag_eq_one_of_norm hjj_norm).1
    have hblock_jj := congrFun (congrFun hgram_sub (Sum.inr j)) (Sum.inr j)
    simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
      Matrix.allOnesMatrix_apply, smul_eq_mul, mul_one, Matrix.submatrix_apply,
      hjj_one] at hblock_jj
    have hYjj : (Yᴴ * Y) j j = 1 := by
      apply mul_left_cancel₀ h1sub_ne
      calc
        ((1 - α ^ 2 : ℝ) : ℂ) * (Yᴴ * Y) j j =
            1 - ((α ^ 2 : ℝ) : ℂ) := eq_sub_of_add_eq' hblock_jj
        _ = ((1 - α ^ 2 : ℝ) : ℂ) * 1 := by push_cast; ring
    have hYnorm_sq : ‖Matrix.frameCol Y j‖ ^ 2 = 1 := by
      have h : (RCLike.ofReal (‖Matrix.frameCol Y j‖ ^ 2) : ℂ) = 1 := by
        rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
          Matrix.inner_frameCol_eq_conjTranspose_mul, hYjj]
      exact RCLike.ofReal_inj.mp (h.trans (RCLike.ofReal_one (K := ℂ)).symm)
    exact (sq_eq_one_iff.mp hYnorm_sq).resolve_right
      (by linarith [norm_nonneg (Matrix.frameCol Y j)])
  have hYmulVec : Y *ᵥ (fun _ ↦ (1 : ℂ)) = 0 := by
    have h21 := hblocks_tight.2.2.1
    have hcoef : ((α * Real.sqrt (1 - α ^ 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos hα (Real.sqrt_pos.mpr h1sub_pos)).ne'
    have hprod : Y * (Matrix.allOnesMatrix (Fin (n - 1)) (Fin 1) : Matrix (Fin (n - 1)) (Fin 1) ℂ) =
        0 := by
      have h0 := congrArg (fun M : Matrix (Fin (d - 1)) (Fin 1) ℂ ↦
        ((α * Real.sqrt (1 - α ^ 2) : ℝ) : ℂ)⁻¹ • M) h21
      rwa [smul_smul, inv_mul_cancel₀ hcoef, one_smul, smul_zero] at h0
    ext i
    have hi := congrFun (congrFun hprod i) 0
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hi
  exact ⟨⟨hYnorm, hYtight⟩, hYmulVec⟩

/-- Auxiliary corollary: `Y *ᵥ 1 = 0` extracted directly from `isComplexUNTF_of_blockForm`. -/
theorem mulVec_ones_eq_zero_of_blockForm {d n : ℕ} (hd : 1 < d) (hn : 1 < n)
    {X' : Matrix (Fin d) (Fin n) ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgram : ∀ i j : Fin n, ‖(X'ᴴ * X') i j‖ = if i = j then 1 else α)
    (htight : X' * X'ᴴ = (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    {Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ}
    (hblock : X'.submatrix (blockSplitEquiv (lt_trans zero_lt_one hd))
      (blockSplitEquiv (lt_trans zero_lt_one hn)) = blockFormMatrix d n α Y) :
    Y *ᵥ (fun _ ↦ (1 : ℂ)) = 0 :=
  (isComplexUNTF_of_blockForm hd hn hα hβ hgram htight hblock).2

/-- Every `d × n` complex equiangular tight frame `X` with `1 < d` is switching equivalent to a
matrix `X'` whose block decomposition is `blockFormMatrix d n α Y`, where
`α = √((n - d) / (d * (n - 1)))` is the ETF coherence and `Y` is a `(d - 1) × (n - 1)` complex
UNTF satisfying `Y *ᵥ 1 = 0`. -/
theorem exists_blockForm {d n : ℕ} (hd : 1 < d) {X : Matrix (Fin d) (Fin n) ℂ}
    (hX : IsComplexETF X) :
    ∃ (X' : Matrix (Fin d) (Fin n) ℂ) (Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ) (α : ℝ)
      (hn : 1 < n),
      0 < α ∧ α < 1 ∧
      Matrix.IsSwitchingEquivalent X X' ∧
      IsComplexETF X' ∧
      X'.submatrix (blockSplitEquiv (lt_trans zero_lt_one hd))
        (blockSplitEquiv (lt_trans zero_lt_one hn)) = blockFormMatrix d n α Y ∧
      IsComplexUNTF Y ∧
      Y *ᵥ (fun _ ↦ (1 : ℂ)) = 0 := by
  obtain ⟨α, β, hα, hβ, hgram, htight⟩ := hX
  have hd0 : 0 < d := lt_trans zero_lt_one hd
  obtain ⟨_, _, hdn⟩ := isComplexETF_tightBound_eq hd0 hα hβ hgram htight
  have hn : 1 < n := lt_of_lt_of_le hd hdn
  have hn0 : 0 < n := lt_trans zero_lt_one hn
  obtain ⟨hα_lt, _, h1sub_pos⟩ := isComplexETF_coherence_lt_one hd hn hα hβ hgram htight
  let i₀ : Fin d := ⟨0, hd0⟩
  let j₀ : Fin n := ⟨0, hn0⟩
  have h00_pair := gram_diag_eq_one_of_norm (X := X) (j := j₀) (by simpa using hgram j₀ j₀)
  have h00_eq_one : (Xᴴ * X) j₀ j₀ = 1 := h00_pair.1
  have h00_sq : ‖Matrix.frameCol X j₀‖ ^ 2 = 1 := h00_pair.2
  -- Row vector `V := [[star (X 0 0), ..., star (X (d-1) 0)]]` has `V * Vᴴ = 1`.
  let V : Matrix (Fin 1) (Fin d) ℂ := Matrix.of fun _ i ↦ star (X i j₀)
  have hVV : V * Vᴴ = 1 := by
    ext r s
    fin_cases r; fin_cases s
    have hsum : (V * Vᴴ) 0 0 = (Xᴴ * X) j₀ j₀ := by
      simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
    change (V * Vᴴ) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
    rw [hsum, h00_eq_one, Matrix.one_apply_eq]
  -- Extend `V` to a unitary matrix `U` whose `0`-th row is `V`.
  obtain ⟨Umat, hUU, hUsub⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq V
    (e := fun _ : Fin 1 ↦ i₀) (fun _ _ _ ↦ Subsingleton.elim _ _) hVV
  have hU_mem : Umat ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using hUU)
  let U : Matrix.unitaryGroup (Fin d) ℂ := ⟨Umat, hU_mem⟩
  have hU0 : ∀ i : Fin d, U.1 i₀ i = star (X i j₀) := fun i ↦ by
    have h := congrFun (congrFun hUsub 0) i
    simpa [V] using h
  -- Compute `(U.1 * X) i₀ j = (Xᴴ * X) j₀ j`.
  have hUX0 : ∀ j : Fin n, (U.1 * X) i₀ j = (Xᴴ * X) j₀ j := fun j ↦ by
    simp only [Matrix.mul_apply, hU0, Matrix.conjTranspose_apply]
  -- First column of `U.1 * X` is `Pi.single i₀ 1`.
  have hUX_col0 : ∀ i : Fin d, (U.1 * X) i j₀ = if i = i₀ then 1 else 0 := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte, hUX0 j₀, h00_eq_one]
    · simp only [hi, ↓reduceIte]
      have hcol_norm : ∑ k : Fin d, Complex.normSq ((U.1 * X) k j₀) = 1 := by
        have hnorm_sq : ‖Matrix.frameCol (U.1 * X) j₀‖ ^ 2 = 1 := by
          have h := Matrix.inner_frameCol_unitary_mul_diagonal U X (fun _ ↦ 1) j₀ j₀
          have hdiag : (U.1 * X * Matrix.diagonal (fun _ : Fin n ↦ (1 : ℂ))) = U.1 * X := by
            simp
          rw [hdiag, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
          have hreal : (RCLike.ofReal (‖Matrix.frameCol (U.1 * X) j₀‖ ^ 2) : ℂ) =
              (RCLike.ofReal 1 : ℂ) := by
            simp only [star_one, one_mul, mul_one] at h
            rw [RCLike.ofReal_pow, h, ← RCLike.ofReal_pow, h00_sq]
          exact RCLike.ofReal_inj.mp hreal
        simpa [EuclideanSpace.norm_sq_eq, Matrix.frameCol_apply, Real.norm_eq_abs, sq_abs,
          ← Complex.normSq_eq_norm_sq] using hnorm_sq
      have h00 : (U.1 * X) i₀ j₀ = 1 := by rw [hUX0 j₀, h00_eq_one]
      have hrest : ∑ k ∈ Finset.univ.erase i₀, Complex.normSq ((U.1 * X) k j₀) = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun k ↦ Complex.normSq ((U.1 * X) k j₀)) (Finset.mem_univ i₀)
        rw [h00, Complex.normSq_one] at hsplit
        linarith
      have hzero_k : Complex.normSq ((U.1 * X) i j₀) = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _) |>.mp hrest i
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      exact Complex.normSq_eq_zero.mp hzero_k
  -- Choose unimodular column phases `η` so row `0` becomes `[1, α, ..., α]`.
  let η : Fin n → ℂ := fun j ↦
    if j = j₀ then 1 else (α : ℂ) / (U.1 * X) i₀ j
  have hη_norm : ∀ j : Fin n, ‖η j‖ = 1 := fun j ↦ by
    by_cases hj : j = j₀
    · simp [η, hj]
    · simp only [η, hj, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg hα.le, hUX0 j]
      have hmod : ‖(Xᴴ * X) j₀ j‖ = α := by simpa [Ne.symm hj] using hgram j₀ j
      rw [hmod, div_self hα.ne']
  let X' : Matrix (Fin d) (Fin n) ℂ := U.1 * X * Matrix.diagonal η
  have hsw : Matrix.IsSwitchingEquivalent X X' := ⟨U, η, hη_norm, rfl⟩
  have hETF : Matrix.IsETF X β 1 α := by
    refine ⟨⟨hβ, htight⟩, Matrix.isEquiangular_iff_norm_inner_eq_ite.mpr ⟨zero_lt_one, hα.le, ?_⟩⟩
    intro j k
    rw [Matrix.inner_frameCol_eq_conjTranspose_mul]
    exact hgram j k
  have hETF' : Matrix.IsETF X' β 1 α := hsw.isETF hETF
  have hX'_ETF : IsComplexETF X' :=
    (isComplexETF_iff_exists_isETF X').mpr ⟨α, β, hα, hETF'⟩
  have hX'_gram : ∀ i j : Fin n, ‖(X'ᴴ * X') i j‖ = if i = j then 1 else α := fun i j ↦ by
    have hite := (Matrix.isEquiangular_iff_norm_inner_eq_ite.mp hETF'.isEquiangular).2.2 i j
    rwa [Matrix.inner_frameCol_eq_conjTranspose_mul] at hite
  have hX'_tight : X' * X'ᴴ = (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) :=
    hETF'.isTightFrameMatrix.2
  -- Define `Y` from the lower-right `(d - 1) × (n - 1)` block of `X'`.
  let ed := blockSplitEquiv hd0
  let en := blockSplitEquiv hn0
  let c : ℝ := Real.sqrt (1 - α ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr h1sub_pos
  let Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ :=
    Matrix.of fun i j ↦ (c : ℂ)⁻¹ * X' (ed (Sum.inr i)) (en (Sum.inr j))
  have hblock : X'.submatrix ed en = blockFormMatrix d n α Y := by
    ext (i | i) (j | j)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      have hi : ed (Sum.inl 0) = i₀ := blockSplitEquiv_inl hd0 0
      have hj : en (Sum.inl 0) = j₀ := blockSplitEquiv_inl hn0 0
      simp [X', hi, hj, η, hUX_col0 i₀, Matrix.mul_diagonal, blockFormMatrix_def]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      have hi : ed (Sum.inl 0) = i₀ := blockSplitEquiv_inl hd0 0
      have hj_ne : en (Sum.inr j) ≠ j₀ := fun heq ↦ by
        have hval := congrArg Fin.val heq
        simp [en, blockSplitEquiv_inr, j₀] at hval
      have hUX_ne : (U.1 * X) i₀ (en (Sum.inr j)) ≠ 0 := by
        rw [hUX0]; exact norm_ne_zero_iff.mp (by
          have hmod : ‖(Xᴴ * X) j₀ (en (Sum.inr j))‖ = α := by
            simpa [hj_ne.symm] using hgram j₀ (en (Sum.inr j))
          rw [hmod]; exact hα.ne')
      simp only [Matrix.submatrix_apply, blockFormMatrix_def, Matrix.fromBlocks_apply₁₂,
        Matrix.smul_apply, Matrix.allOnesMatrix_apply, smul_eq_mul, mul_one, X',
        Matrix.mul_diagonal, hi, η, hj_ne, ↓reduceIte, mul_div_cancel₀ _ hUX_ne]
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      have hi_ne : ed (Sum.inr i) ≠ i₀ := fun heq ↦ by
        have hval := congrArg Fin.val heq
        simp [ed, blockSplitEquiv_inr, i₀] at hval
      have hj : en (Sum.inl 0) = j₀ := blockSplitEquiv_inl hn0 0
      simp [X', hj, η, hUX_col0 (ed (Sum.inr i)), hi_ne, Matrix.mul_diagonal, blockFormMatrix_def]
    · simp only [Matrix.submatrix_apply, blockFormMatrix_def, Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply, smul_eq_mul, Y, Matrix.of_apply, c]
      have hc_ne : ((Real.sqrt (1 - α ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
      rw [mul_inv_cancel_left₀ hc_ne]
  obtain ⟨hY_untf, hY_ones⟩ :=
    isComplexUNTF_of_blockForm hd hn hα hβ hX'_gram hX'_tight hblock
  exact ⟨X', Y, α, hn, hα, hα_lt, hsw, hX'_ETF, hblock, hY_untf, hY_ones⟩

end BlockFormExtraction

end Papers.arxiv_2605_28738
