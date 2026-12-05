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

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2606_03599.BodyDiagShiftSymbols
public import Papers.arxiv_2606_03599.Defs
public import Papers.arxiv_2606_03599.ParityFourierBasis

/-!
# Unified Block-Diagonal Fourier Symbol Blocks and Material Coupling

Formalization of the unified frequency index `ModeIdx`, unified Fourier basis `T_ξ`, modewise local
Voigt divergence symbol blocks `B̂_{ξ,h}(m)`, and exact block-diagonalization and material-coupling
formulas for `B̂_{ξ,h}`, `C_{ξ,h}^{(F)}`, and `A_{ξ,h}^{(v)}`.

## Main declarations

- `Papers.arxiv_2606_03599.ModeIdx`,
  `Papers.arxiv_2606_03599.modeToGrid`, `Papers.arxiv_2606_03599.localSymbolBlock`,
  `Papers.arxiv_2606_03599.unifiedFourierBasis`,
  `Papers.arxiv_2606_03599.transformedDivMat`,
  `Papers.arxiv_2606_03599.transformedStiffCoeff`,
  `Papers.arxiv_2606_03599.reducedVelOp`.
- `Papers.arxiv_2606_03599.unifiedFourierBasis_conjTranspose_mul_cartDerivOp_mul`,
  `Papers.arxiv_2606_03599.transformedDivMat_eq_modewise`,
  `Papers.arxiv_2606_03599.transformedDivMat_eq_blockDiagonal`,
  `Papers.arxiv_2606_03599.transformedDivMat_reindex_eq_blockDiagonal'`,
  `Papers.arxiv_2606_03599.one_kronecker_unifiedFourierBasis_conjTranspose_mul_discreteDivMat`,
  `Papers.arxiv_2606_03599.transformedVelOp_eq`,
  `Papers.arxiv_2606_03599.reducedVelOp_constant_eq_blockDiagonal`,
  `Papers.arxiv_2606_03599.localSymbolBlock_one`,
  `Papers.arxiv_2606_03599.transformedDivMat_ne_naiveBlockDiagonal`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Section 5.3
  (`\label{eq:T_xi_I_xi_def}`–`\label{eq:Av_xi_def}`).

## Formalization notes

- **Case 1 repair (`main.tex:681`, `arXiv:2606.03599v1`)**:
  Equation `\label{eq:Bhat_xi_m_def}` writes the entries of `\widehat B_{\xi,h}(m)` as
  `\eta_{j,\xi}(m) = -\mathrm i\,\delta_{j,\xi}(m)`, omitting the inverse lattice transform
  `(A_{\rm lat}^{-1})_{sj}` from `\label{eq:Dcal_cartesian_transform_main}` (`main.tex:353`),
  whereas `\label{eq:B_discrete_main}` (`main.tex:358`) defines `B_h(\bk)` via `\mathcal D_m`.
  For invertible non-identity `A_lat` (witnessed by `A_lat = 2 • 1` in
  `transformedDivMat_ne_naiveBlockDiagonal`), `\widehat B_{\xi,h}` differs from the block
  diagonal of naive `\voigtDivMatrix (-\mathrm i\,\delta)` blocks. `localSymbolBlock` repairs
  this via `cartDerivSymbol` (applying `A_lat⁻¹`) so `transformedDivMat_eq_blockDiagonal` holds
  for arbitrary `A_lat`, while `localSymbolBlock_one` recovers the `A_lat = 1` formula
  (`main.tex:356`).
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex
open scoped Kronecker ComplexOrder

/-- Unified Fourier frequency index type `I_ξ` (`Grid3D` for `full`, `R` for `sector σ`). -/
abbrev ModeIdx (n₁ n₂ n₃ : ℕ) (R : Finset (Grid3D n₁ n₂ n₃)) : BlockMode → Type
  | .full => Grid3D n₁ n₂ n₃ | .sector _ => R

/-- Finite enumeration instance for the unified frequency index `ModeIdx`. -/
instance instFintypeModeIdx (n₁ n₂ n₃ : ℕ) (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode) :
    Fintype (ModeIdx n₁ n₂ n₃ R ξ) :=
  match ξ with | .full => inferInstance | .sector _ => inferInstance

/-- Decidable equality instance for the unified frequency index `ModeIdx`. -/
instance instDecidableEqModeIdx (n₁ n₂ n₃ : ℕ) (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode) :
    DecidableEq (ModeIdx n₁ n₂ n₃ R ξ) :=
  match ξ with | .full => inferInstance | .sector _ => inferInstance

/-- Map a unified frequency index `m : ModeIdx n₁ n₂ n₃ R ξ` into the full frequency grid. -/
def modeToGrid {n₁ n₂ n₃ : ℕ} {R : Finset (Grid3D n₁ n₂ n₃)} :
    ∀ {ξ : BlockMode}, ModeIdx n₁ n₂ n₃ R ξ → Grid3D n₁ n₂ n₃
  | .full, m => m | .sector _, m => m.1
/-- Evaluation of `modeToGrid` in full-space mode. -/
@[simp] lemma modeToGrid_full {n₁ n₂ n₃ : ℕ} {R : Finset (Grid3D n₁ n₂ n₃)}
    (m : ModeIdx n₁ n₂ n₃ R .full) : modeToGrid m = m := by rfl
/-- Evaluation of `modeToGrid` in a parity sector mode. -/
@[simp] lemma modeToGrid_sector {n₁ n₂ n₃ : ℕ} {R : Finset (Grid3D n₁ n₂ n₃)} (σ : ParityPair)
    (m : ModeIdx n₁ n₂ n₃ R (.sector σ)) : modeToGrid m = m.1 := by rfl

/-- Local `3 × 6` Voigt divergence symbol block `B̂_{ξ,h}(m)` at unified mode `m`. -/
noncomputable def localSymbolBlock (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (h φ : Fin 3 → ℝ) (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode)
    (m : ModeIdx n₁ n₂ n₃ R ξ) : Matrix (Fin 3) (Fin 6) ℂ :=
  voigtDivMatrix (fun j ↦ cartDerivSymbol n₁ n₂ n₃ A_lat h φ j (modeToGrid m))
/-- Definitional unfolding of `localSymbolBlock`. -/
lemma localSymbolBlock_def (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
    (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode) (m : ModeIdx n₁ n₂ n₃ R ξ) :
    localSymbolBlock n₁ n₂ n₃ A_lat h φ R ξ m =
      voigtDivMatrix (fun j ↦ cartDerivSymbol n₁ n₂ n₃ A_lat h φ j (modeToGrid m)) := by rfl
/-- Entrywise evaluation of `localSymbolBlock`. -/
@[simp] lemma localSymbolBlock_apply (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (h φ : Fin 3 → ℝ) (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode)
    (m : ModeIdx n₁ n₂ n₃ R ξ) (u : Fin 3) (w : Fin 6) :
    localSymbolBlock n₁ n₂ n₃ A_lat h φ R ξ m u w =
      voigtDivEntry (fun j ↦ cartDerivSymbol n₁ n₂ n₃ A_lat h φ j (modeToGrid m)) u w := by
  rw [localSymbolBlock_def, voigtDivMatrix_apply]

/-- In the orthonormal lattice case `A_lat = 1` (`main.tex:356`), `localSymbolBlock` specializes
to the literal formula `-I * reconDerivSymbol` from `main.tex:681`. -/
theorem localSymbolBlock_one (n₁ n₂ n₃ : ℕ) (h φ : Fin 3 → ℝ)
    (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode) (m : ModeIdx n₁ n₂ n₃ R ξ) :
    localSymbolBlock n₁ n₂ n₃ 1 h φ R ξ m =
      voigtDivMatrix
        (fun j ↦ (-Complex.I) * reconDerivSymbol n₁ n₂ n₃ h φ j (modeToGrid m)) := by
  simp [localSymbolBlock_def, cartDerivSymbol_one]

section UnifiedOperators
variable (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]

/-- Unified Fourier basis `T_ξ` (`blochDFT3D` on full grid, `blockFourierBasis` on sector `σ`). -/
noncomputable def unifiedFourierBasis (φ : Fin 3 → ℝ) (R : Finset (Grid3D n₁ n₂ n₃))
    (ξ : BlockMode) : Matrix (Grid3D n₁ n₂ n₃) (ModeIdx n₁ n₂ n₃ R ξ) ℂ :=
  match ξ with | .full => blochDFT3D n₁ n₂ n₃ φ | .sector σ => blockFourierBasis φ R σ
/-- Definitional unfolding of `unifiedFourierBasis`. -/
lemma unifiedFourierBasis_def (φ : Fin 3 → ℝ) (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode) :
    unifiedFourierBasis n₁ n₂ n₃ φ R ξ = match ξ with
      | .full => blochDFT3D n₁ n₂ n₃ φ | .sector σ => blockFourierBasis φ R σ := by rfl
/-- Reduction of `unifiedFourierBasis` in full-space mode. -/
@[simp] lemma unifiedFourierBasis_full (φ : Fin 3 → ℝ) (R : Finset (Grid3D n₁ n₂ n₃)) :
    unifiedFourierBasis n₁ n₂ n₃ φ R .full = blochDFT3D n₁ n₂ n₃ φ := by rfl
/-- Reduction of `unifiedFourierBasis` in a parity sector mode. -/
@[simp] lemma unifiedFourierBasis_sector (φ : Fin 3 → ℝ) (R : Finset (Grid3D n₁ n₂ n₃))
    (σ : ParityPair) :
    unifiedFourierBasis n₁ n₂ n₃ φ R (.sector σ) = blockFourierBasis φ R σ := by rfl

/-- The unified Fourier basis `T_ξ` has orthonormal columns (`T_ξᴴ * T_ξ = 1`). -/
theorem unifiedFourierBasis_conjTranspose_mul_self (hn₁ : Even n₁) (hn₂ : Even n₂)
    (φ : Fin 3 → ℝ) {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R) (ξ : BlockMode) :
    (unifiedFourierBasis n₁ n₂ n₃ φ R ξ)ᴴ * unifiedFourierBasis n₁ n₂ n₃ φ R ξ = 1 := by
  cases ξ with
  | full => exact blochDFT3D_conjTranspose_mul_self n₁ n₂ n₃ φ
  | sector σ => exact blockFourierBasis_conjTranspose_mul_self hn₁ hn₂ φ hR σ

/-- Divergence matrix in unified Fourier coordinates
`B̂_{ξ,h} = (I₃ ⊗ₖ T_ξ)ᴴ * B_h * (I₆ ⊗ₖ T_ξ)`. -/
noncomputable def transformedDivMat (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
    (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode) :
    Matrix (Fin 3 × ModeIdx n₁ n₂ n₃ R ξ) (Fin 6 × ModeIdx n₁ n₂ n₃ R ξ) ℂ :=
  ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ unifiedFourierBasis n₁ n₂ n₃ φ R ξ)ᴴ *
    discreteDivMat n₁ n₂ n₃ A_lat h φ *
    ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ unifiedFourierBasis n₁ n₂ n₃ φ R ξ)
/-- Definitional unfolding of `transformedDivMat`. -/
lemma transformedDivMat_def (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
    (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode) :
    transformedDivMat n₁ n₂ n₃ A_lat h φ R ξ =
      ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ unifiedFourierBasis n₁ n₂ n₃ φ R ξ)ᴴ *
        discreteDivMat n₁ n₂ n₃ A_lat h φ *
        ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ unifiedFourierBasis n₁ n₂ n₃ φ R ξ) := by rfl

/-- Constitutive matrix in unified Fourier coordinates
`C_{ξ,h}^{(F)} = (I₆ ⊗ₖ T_ξ)ᴴ * C_h * (I₆ ⊗ₖ T_ξ)`. -/
noncomputable def transformedStiffCoeff (φ : Fin 3 → ℝ) (R : Finset (Grid3D n₁ n₂ n₃))
    (ξ : BlockMode) (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ) :
    Matrix (Fin 6 × ModeIdx n₁ n₂ n₃ R ξ) (Fin 6 × ModeIdx n₁ n₂ n₃ R ξ) ℂ :=
  ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ unifiedFourierBasis n₁ n₂ n₃ φ R ξ)ᴴ * C_h *
    ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ unifiedFourierBasis n₁ n₂ n₃ φ R ξ)
/-- Definitional unfolding of `transformedStiffCoeff`. -/
lemma transformedStiffCoeff_def (φ : Fin 3 → ℝ) (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode)
    (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ) :
    transformedStiffCoeff n₁ n₂ n₃ φ R ξ C_h =
      ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ unifiedFourierBasis n₁ n₂ n₃ φ R ξ)ᴴ * C_h *
        ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ unifiedFourierBasis n₁ n₂ n₃ φ R ξ) := by rfl

/-- Reduced velocity-side stiffness operator
`A_{ξ,h}^{(v)} = B̂_{ξ,h} * C_{ξ,h}^{(F)} * B̂_{ξ,h}ᴴ`. -/
noncomputable def reducedVelOp (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
    (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode)
    (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ) :
    Matrix (Fin 3 × ModeIdx n₁ n₂ n₃ R ξ) (Fin 3 × ModeIdx n₁ n₂ n₃ R ξ) ℂ :=
  transformedDivMat n₁ n₂ n₃ A_lat h φ R ξ * transformedStiffCoeff n₁ n₂ n₃ φ R ξ C_h *
    (transformedDivMat n₁ n₂ n₃ A_lat h φ R ξ)ᴴ
/-- Definitional unfolding of `reducedVelOp`. -/
lemma reducedVelOp_def (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
    (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode)
    (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ) :
    reducedVelOp n₁ n₂ n₃ A_lat h φ R ξ C_h =
      transformedDivMat n₁ n₂ n₃ A_lat h φ R ξ * transformedStiffCoeff n₁ n₂ n₃ φ R ξ C_h *
        (transformedDivMat n₁ n₂ n₃ A_lat h φ R ξ)ᴴ := by rfl

/-- Hermiticity of `transformedStiffCoeff` when `C_h` is Hermitian. -/
theorem isHermitian_transformedStiffCoeff (φ : Fin 3 → ℝ) (R : Finset (Grid3D n₁ n₂ n₃))
    (ξ : BlockMode) {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ}
    (hC : C_h.IsHermitian) : (transformedStiffCoeff n₁ n₂ n₃ φ R ξ C_h).IsHermitian := by
  rw [transformedStiffCoeff_def]; exact Matrix.isHermitian_conjTranspose_mul_mul _ hC

/-- Positive semidefiniteness of `transformedStiffCoeff` when `C_h` is positive semidefinite. -/
theorem posSemidef_transformedStiffCoeff (φ : Fin 3 → ℝ) (R : Finset (Grid3D n₁ n₂ n₃))
    (ξ : BlockMode) {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ}
    (hC : C_h.PosSemidef) : (transformedStiffCoeff n₁ n₂ n₃ φ R ξ C_h).PosSemidef := by
  rw [transformedStiffCoeff_def]; exact hC.conjTranspose_mul_mul_same _

/-- Hermiticity of `reducedVelOp` when `C_h` is Hermitian. -/
theorem isHermitian_reducedVelOp (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
    (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : C_h.IsHermitian) :
    (reducedVelOp n₁ n₂ n₃ A_lat h φ R ξ C_h).IsHermitian := by
  rw [reducedVelOp_def]; exact Matrix.isHermitian_mul_mul_conjTranspose _
    (isHermitian_transformedStiffCoeff n₁ n₂ n₃ φ R ξ hC)

/-- Positive semidefiniteness of `reducedVelOp` when `C_h` is positive semidefinite. -/
theorem posSemidef_reducedVelOp (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
    (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : C_h.PosSemidef) :
    (reducedVelOp n₁ n₂ n₃ A_lat h φ R ξ C_h).PosSemidef := by
  rw [reducedVelOp_def]
  exact (posSemidef_transformedStiffCoeff n₁ n₂ n₃ φ R ξ hC).mul_mul_conjTranspose_same _

/-- For a spatially constant stiffness matrix `C₀ ⊗ₖ 1`, `transformedStiffCoeff` is `C₀ ⊗ₖ 1`. -/
theorem transformedStiffCoeff_constant (hn₁ : Even n₁) (hn₂ : Even n₂) (φ : Fin 3 → ℝ)
    {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R) (ξ : BlockMode)
    (C₀ : Matrix (Fin 6) (Fin 6) ℂ) :
    transformedStiffCoeff n₁ n₂ n₃ φ R ξ
        (C₀ ⊗ₖ (1 : Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ)) =
      C₀ ⊗ₖ (1 : Matrix (ModeIdx n₁ n₂ n₃ R ξ) (ModeIdx n₁ n₂ n₃ R ξ) ℂ) := by
  rw [transformedStiffCoeff_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_one, unifiedFourierBasis_conjTranspose_mul_self n₁ n₂ n₃ hn₁ hn₂ φ hR ξ]

private lemma foldingMat_conjTranspose_mul_diagonal_mul_foldingMat (hn₁ : Even n₁) (hn₂ : Even n₂)
    {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R) (σ σ' : ParityPair)
    (d : Grid3D n₁ n₂ n₃ → ℂ)
    (hd : ∀ {m m' : Grid3D n₁ n₂ n₃}, m' ∈ parityOrbit m → d m' = d m) :
    (foldingMat R σ)ᴴ * Matrix.diagonal d * foldingMat R σ' =
      if σ = σ' then Matrix.diagonal (fun r : R ↦ d r.1) else 0 := by
  ext r₁ r₂; rw [Matrix.mul_assoc, Matrix.mul_apply]; simp_rw [Matrix.diagonal_mul]
  simp_rw [show ∀ m, (foldingMat R σ)ᴴ r₁ m * (d m * foldingMat R σ' m r₂) =
      d r₂.1 * ((foldingMat R σ)ᴴ r₁ m * foldingMat R σ' m r₂) from fun m ↦ by
    simp only [foldingMat_apply]; by_cases hm : m ∈ parityOrbit r₂.1
    · rw [hd hm]; ring
    · have h0 : foldingVec σ' r₂.1 m = 0 := by
        rw [mem_parityOrbit_iff, not_or, not_or, not_or] at hm
        rw [foldingVec_apply]; simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, ↓reduceIte]; ring
      rw [h0, mul_zero, mul_zero, mul_zero], ← Finset.mul_sum]
  change d r₂.1 * ((foldingMat R σ)ᴴ * foldingMat R σ') r₁ r₂ = _
  by_cases hσ : σ = σ'
  · subst hσ; rw [foldingMat_conjTranspose_mul_self hn₁ hn₂ hR σ]
    by_cases hr : r₁ = r₂ <;> simp [hr, Matrix.one_apply]
  · rw [foldingMat_conjTranspose_mul_of_ne hn₁ hn₂ hR hσ]; simp [hσ]

private lemma voigtDivEntry_mul_left {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (D : Fin 3 → Matrix ι ι ℂ) (u : Fin 3) (w : Fin 6) :
    A * voigtDivEntry D u w = voigtDivEntry (fun j ↦ A * D j) u w := by
  rw [voigtDivEntry_def, voigtDivEntry_def]; split_ifs <;> simp

private lemma voigtDivEntry_mul_right {ι κ₁ κ₂ : Type*} [Fintype ι]
    (D : Fin 3 → Matrix κ₁ ι ℂ) (B : Matrix ι κ₂ ℂ) (u : Fin 3) (w : Fin 6) :
    voigtDivEntry D u w * B = voigtDivEntry (fun j ↦ D j * B) u w := by
  rw [voigtDivEntry_def, voigtDivEntry_def]; split_ifs <;> simp

private lemma one_kronecker_mul_voigtDivBlockMatrix_apply {ι κ : Type*} [Fintype ι]
    (A : Matrix κ ι ℂ) (D : Fin 3 → Matrix ι ι ℂ) (u : Fin 3) (m : κ) (w : Fin 6) (y : ι) :
    (((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ A) * voigtDivBlockMatrix D) (u, m) (w, y) =
      voigtDivEntry (fun j ↦ A * D j) u w m y := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single u]
  · simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul, voigtDivBlockMatrix_apply]
    rw [← Matrix.mul_apply, voigtDivEntry_mul_left]
  · intro a _ ha; exact Finset.sum_eq_zero fun x _ ↦ by
      rw [Matrix.kronecker_apply, Matrix.one_apply_ne ha.symm, zero_mul, zero_mul]
  · simp

private lemma one_kronecker_mul_voigtDivBlockMatrix_mul_one_kronecker_apply
    {ι κ₁ κ₂ : Type*} [Fintype ι] (A : Matrix κ₁ ι ℂ) (D : Fin 3 → Matrix ι ι ℂ)
    (B : Matrix ι κ₂ ℂ) (u : Fin 3) (m : κ₁) (w : Fin 6) (m' : κ₂) :
    (((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ A) * voigtDivBlockMatrix D *
        ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ B)) (u, m) (w, m') =
      voigtDivEntry (fun j ↦ A * D j * B) u w m m' := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single w]
  · simp_rw [one_kronecker_mul_voigtDivBlockMatrix_apply, Matrix.kronecker_apply,
      Matrix.one_apply_eq, one_mul]; rw [← Matrix.mul_apply, voigtDivEntry_mul_right]
  · intro p _ hp; exact Finset.sum_eq_zero fun q _ ↦ by
      rw [Matrix.kronecker_apply, Matrix.one_apply_ne hp, zero_mul, mul_zero]
  · simp

section UnifiedSymbolOps
variable (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃)
  (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
  {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R) (ξ : BlockMode)
include hn₁ hn₂ hn₃ hR

private lemma blockFourierBasis_conjTranspose_mul_cartDerivOp_mul (σ σ' : ParityPair) (j : Fin 3) :
    (blockFourierBasis φ R σ)ᴴ * cartDerivOp n₁ n₂ n₃ A_lat h φ j * blockFourierBasis φ R σ' =
      if σ = σ' then
        Matrix.diagonal fun r : R ↦ cartDerivSymbol n₁ n₂ n₃ A_lat h φ j r.1
      else 0 := by
  rw [blockFourierBasis_def, blockFourierBasis_def, Matrix.conjTranspose_mul]
  rw [show (foldingMat R σ)ᴴ * (blochDFT3D n₁ n₂ n₃ φ)ᴴ * cartDerivOp n₁ n₂ n₃ A_lat h φ j *
        (blochDFT3D n₁ n₂ n₃ φ * foldingMat R σ') = (foldingMat R σ)ᴴ *
        ((blochDFT3D n₁ n₂ n₃ φ)ᴴ * cartDerivOp n₁ n₂ n₃ A_lat h φ j *
          blochDFT3D n₁ n₂ n₃ φ) * foldingMat R σ' by simp only [Matrix.mul_assoc],
    cartDerivOp_eq_dft_diag, foldingMat_conjTranspose_mul_diagonal_mul_foldingMat n₁ n₂ n₃ hn₁
      hn₂ hR σ σ' _ (fun {_ _} hm ↦ cartDerivSymbol_eq_of_mem_parityOrbit hn₁ hn₂ hn₃ A_lat h
        φ j hm)]

/-- The unified Fourier basis `T_ξ` simultaneously diagonalizes every Cartesian derivative
operator `cartDerivOp`. -/
theorem unifiedFourierBasis_conjTranspose_mul_cartDerivOp_mul (j : Fin 3) :
    (unifiedFourierBasis n₁ n₂ n₃ φ R ξ)ᴴ * cartDerivOp n₁ n₂ n₃ A_lat h φ j *
        unifiedFourierBasis n₁ n₂ n₃ φ R ξ = Matrix.diagonal fun m : ModeIdx n₁ n₂ n₃ R ξ ↦
      cartDerivSymbol n₁ n₂ n₃ A_lat h φ j (modeToGrid m) := by
  cases ξ with
  | full => simpa [unifiedFourierBasis_full, modeToGrid_full] using
      cartDerivOp_eq_dft_diag n₁ n₂ n₃ A_lat h φ j
  | sector σ =>
    rw [unifiedFourierBasis_sector, blockFourierBasis_conjTranspose_mul_cartDerivOp_mul
      n₁ n₂ n₃ hn₁ hn₂ hn₃ A_lat h φ hR σ σ j]
    simp [modeToGrid_sector]

/-- Entrywise mode-diagonal characterization of `transformedDivMat` (`B̂_{ξ,h}`). -/
theorem transformedDivMat_eq_modewise (u : Fin 3) (m : ModeIdx n₁ n₂ n₃ R ξ)
    (w : Fin 6) (m' : ModeIdx n₁ n₂ n₃ R ξ) :
    transformedDivMat n₁ n₂ n₃ A_lat h φ R ξ (u, m) (w, m') =
      if m = m' then localSymbolBlock n₁ n₂ n₃ A_lat h φ R ξ m u w else 0 := by
  rw [transformedDivMat_def, discreteDivMat_def, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, one_kronecker_mul_voigtDivBlockMatrix_mul_one_kronecker_apply]
  have hdiag := unifiedFourierBasis_conjTranspose_mul_cartDerivOp_mul
    n₁ n₂ n₃ hn₁ hn₂ hn₃ A_lat h φ hR ξ
  by_cases hmm : m = m'
  · subst hmm; rw [ite_eq_left rfl, localSymbolBlock_apply, voigtDivEntry_def, voigtDivEntry_def]
    split_ifs <;> simp [hdiag]
  · rw [ite_eq_right hmm, voigtDivEntry_def]; split_ifs <;> simp [hdiag, hmm]

/-- Direct block-diagonal representation of `transformedDivMat` (`B̂_{ξ,h}`). -/
theorem transformedDivMat_eq_blockDiagonal :
    transformedDivMat n₁ n₂ n₃ A_lat h φ R ξ =
      Matrix.blockDiagonal (localSymbolBlock n₁ n₂ n₃ A_lat h φ R ξ) := by
  ext ⟨u, m⟩ ⟨w, m'⟩
  rw [transformedDivMat_eq_modewise n₁ n₂ n₃ hn₁ hn₂ hn₃ A_lat h φ hR ξ u m w m',
    Matrix.blockDiagonal_apply']

/-- Reindexing `transformedDivMat` into mode-major sigma coordinates gives `blockDiagonal'`. -/
theorem transformedDivMat_reindex_eq_blockDiagonal' :
    (transformedDivMat n₁ n₂ n₃ A_lat h φ R ξ).reindex
        ((Equiv.prodComm (Fin 3) (ModeIdx n₁ n₂ n₃ R ξ)).trans
          (Equiv.sigmaEquivProd (ModeIdx n₁ n₂ n₃ R ξ) (Fin 3)).symm)
        ((Equiv.prodComm (Fin 6) (ModeIdx n₁ n₂ n₃ R ξ)).trans
          (Equiv.sigmaEquivProd (ModeIdx n₁ n₂ n₃ R ξ) (Fin 6)).symm) =
      Matrix.blockDiagonal' (localSymbolBlock n₁ n₂ n₃ A_lat h φ R ξ) := by
  rw [transformedDivMat_eq_blockDiagonal n₁ n₂ n₃ hn₁ hn₂ hn₃ A_lat h φ hR ξ]
  ext ⟨m, u⟩ ⟨m', w⟩; simp [Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.blockDiagonal_apply', Matrix.blockDiagonal'_apply']

private lemma unifiedFourierBasis_conjTranspose_mul_cartDerivOp (j : Fin 3) :
    (unifiedFourierBasis n₁ n₂ n₃ φ R ξ)ᴴ * cartDerivOp n₁ n₂ n₃ A_lat h φ j =
      ((unifiedFourierBasis n₁ n₂ n₃ φ R ξ)ᴴ * cartDerivOp n₁ n₂ n₃ A_lat h φ j *
          unifiedFourierBasis n₁ n₂ n₃ φ R ξ) * (unifiedFourierBasis n₁ n₂ n₃ φ R ξ)ᴴ := by
  cases ξ with
  | full => rw [unifiedFourierBasis_full, Matrix.mul_assoc,
      blochDFT3D_mul_conjTranspose_self, Matrix.mul_one]
  | sector σ =>
    rw [unifiedFourierBasis_sector]
    calc (blockFourierBasis φ R σ)ᴴ * cartDerivOp n₁ n₂ n₃ A_lat h φ j
        = (blockFourierBasis φ R σ)ᴴ * cartDerivOp n₁ n₂ n₃ A_lat h φ j *
            (∑ σ' : ParityPair, blockFourierBasis φ R σ' * (blockFourierBasis φ R σ')ᴴ) := by
          rw [sum_blockFourierBasis_mul_conjTranspose hn₁ hn₂ φ hR, Matrix.mul_one]
      _ = ∑ σ' : ParityPair, ((blockFourierBasis φ R σ)ᴴ * cartDerivOp n₁ n₂ n₃ A_lat h φ j *
            blockFourierBasis φ R σ') * (blockFourierBasis φ R σ')ᴴ := by
          simp only [Matrix.mul_sum, Matrix.mul_assoc]
      _ = _ := Finset.sum_eq_single σ (fun σ' _ hne ↦ by
          rw [blockFourierBasis_conjTranspose_mul_cartDerivOp_mul n₁ n₂ n₃ hn₁ hn₂ hn₃ A_lat h φ hR
            σ σ' j, ite_eq_right (fun heq ↦ hne heq.symm), Matrix.zero_mul]) (by simp)

/-- Intertwining identity `(I₃ ⊗ₖ T_ξ)ᴴ * B_h = B̂_{ξ,h} * (I₆ ⊗ₖ T_ξ)ᴴ`. -/
theorem one_kronecker_unifiedFourierBasis_conjTranspose_mul_discreteDivMat :
    ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ unifiedFourierBasis n₁ n₂ n₃ φ R ξ)ᴴ *
        discreteDivMat n₁ n₂ n₃ A_lat h φ =
      transformedDivMat n₁ n₂ n₃ A_lat h φ R ξ *
        ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ unifiedFourierBasis n₁ n₂ n₃ φ R ξ)ᴴ := by
  ext ⟨u, m⟩ ⟨w, y⟩
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, discreteDivMat_def,
    one_kronecker_mul_voigtDivBlockMatrix_apply, transformedDivMat_def, discreteDivMat_def,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single w]
  · simp_rw [one_kronecker_mul_voigtDivBlockMatrix_mul_one_kronecker_apply,
      Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]
    rw [← Matrix.mul_apply, voigtDivEntry_mul_right]
    exact congrArg (fun M ↦ M m y) (show voigtDivEntry _ u w = voigtDivEntry _ u w from
      congrArg (fun F ↦ voigtDivEntry F u w) (funext fun j ↦
        unifiedFourierBasis_conjTranspose_mul_cartDerivOp n₁ n₂ n₃ hn₁ hn₂ hn₃ A_lat h φ hR ξ j))
  · intro p _ hp; exact Finset.sum_eq_zero fun q _ ↦ by
      rw [Matrix.kronecker_apply, Matrix.one_apply_ne hp, zero_mul, mul_zero]
  · simp

/-- The Fourier-transformed stiffness operator `(I₃ ⊗ₖ T_ξ)ᴴ * A_h * (I₃ ⊗ₖ T_ξ)` coincides
with `reducedVelOp` (`A_{ξ,h}^{(v)}`). -/
theorem transformedVelOp_eq (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ) :
    ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ unifiedFourierBasis n₁ n₂ n₃ φ R ξ)ᴴ *
        discreteStiffMat n₁ n₂ n₃ A_lat h φ C_h *
        ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ unifiedFourierBasis n₁ n₂ n₃ φ R ξ) =
      reducedVelOp n₁ n₂ n₃ A_lat h φ R ξ C_h := by
  have hinter := one_kronecker_unifiedFourierBasis_conjTranspose_mul_discreteDivMat
    n₁ n₂ n₃ hn₁ hn₂ hn₃ A_lat h φ hR ξ
  have hinterH : (discreteDivMat n₁ n₂ n₃ A_lat h φ)ᴴ *
        ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ unifiedFourierBasis n₁ n₂ n₃ φ R ξ) =
      ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ unifiedFourierBasis n₁ n₂ n₃ φ R ξ) *
        (transformedDivMat n₁ n₂ n₃ A_lat h φ R ξ)ᴴ := by
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hinter
  rw [discreteStiffMat_def, reducedVelOp_def, transformedStiffCoeff_def]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ _)ᴴ), hinter]
  simp only [Matrix.mul_assoc]; rw [hinterH]

/-- For a spatially constant stiffness matrix `C₀ ⊗ₖ 1`, `A_{ξ,h}^{(v)}` is block-diagonal. -/
theorem reducedVelOp_constant_eq_blockDiagonal (C₀ : Matrix (Fin 6) (Fin 6) ℂ) :
    reducedVelOp n₁ n₂ n₃ A_lat h φ R ξ
        (C₀ ⊗ₖ (1 : Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ)) =
      Matrix.blockDiagonal fun m : ModeIdx n₁ n₂ n₃ R ξ ↦
        localSymbolBlock n₁ n₂ n₃ A_lat h φ R ξ m * C₀ *
          (localSymbolBlock n₁ n₂ n₃ A_lat h φ R ξ m)ᴴ := by
  have hkron : C₀ ⊗ₖ (1 : Matrix (ModeIdx n₁ n₂ n₃ R ξ) (ModeIdx n₁ n₂ n₃ R ξ) ℂ) =
      Matrix.blockDiagonal (fun _ : ModeIdx n₁ n₂ n₃ R ξ ↦ C₀) := by
    ext ⟨a, m⟩ ⟨b, m'⟩
    simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.blockDiagonal_apply']
    split_ifs <;> simp
  rw [reducedVelOp_def, transformedDivMat_eq_blockDiagonal n₁ n₂ n₃ hn₁ hn₂ hn₃ A_lat h φ hR ξ,
    transformedStiffCoeff_constant n₁ n₂ n₃ hn₁ hn₂ φ hR ξ C₀, hkron,
    Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]

end UnifiedSymbolOps
end UnifiedOperators

/-- Counterexample showing that defining `localSymbolBlock` by the literal formula
`\eta_{j,\xi}(m) = -i \delta_{j,\xi}(m)` in `main.tex:681`, which omits `(A_{\rm
lat}^{-1})_{sj}` from
`\label{eq:Dcal_cartesian_transform_main}` (`main.tex:353`), fails to equal
`transformedDivMat` for an invertible non-identity lattice matrix `A_lat = 2 • 1` on a
`2 × 2 × 2` grid (`IsUnit A_lat` also holds). -/
theorem transformedDivMat_ne_naiveBlockDiagonal :
    IsUnit ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    transformedDivMat 2 2 2 ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (fun _ ↦ 1) ![Real.pi, 0, 0] (canonicalRepSet 2 2 2) .full ≠
      Matrix.blockDiagonal (fun m : ModeIdx 2 2 2 (canonicalRepSet 2 2 2) .full ↦
        voigtDivMatrix (fun j ↦
          (-Complex.I) * reconDerivSymbol 2 2 2 (fun _ ↦ 1) ![Real.pi, 0, 0] j
            (modeToGrid m))) := by
  let A_lat : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
  let A_inv : Matrix (Fin 3) (Fin 3) ℝ := (2⁻¹ : ℝ) • 1
  have hmul : A_lat * A_inv = 1 := by
    ext i j; simp [A_lat, A_inv, Matrix.mul_apply, Matrix.one_apply]
  have hmul' : A_inv * A_lat = 1 := by
    ext i j; simp [A_lat, A_inv, Matrix.mul_apply, Matrix.one_apply]
  refine ⟨⟨⟨A_lat, A_inv, hmul, hmul'⟩, rfl⟩, ?_⟩
  intro heq
  let R := canonicalRepSet 2 2 2
  let m : ModeIdx 2 2 2 R .full := ((0 : Fin 2), ((0 : Fin 2), (0 : Fin 2)))
  have hentry := congrArg (fun M ↦ M (0, m) (0, m)) heq
  have hev : Even 2 := ⟨1, rfl⟩
  have hR : IsQuotientRepSet R := isQuotientRepSet_canonicalRepSet 2 2 2 hev hev hev
  rw [transformedDivMat_eq_blockDiagonal 2 2 2 hev hev hev A_lat (fun _ ↦ 1)
    ![Real.pi, 0, 0] hR .full] at hentry
  simp only [Matrix.blockDiagonal_apply', ↓reduceIte, localSymbolBlock_apply,
    voigtDivMatrix_apply, voigtDivEntry_def, modeToGrid_full] at hentry
  have hinv : A_lat⁻¹ = A_inv := Matrix.inv_eq_right_inv hmul
  have hshift : ∀ ℓ : Fin 4,
      bodyDiagShiftSymbol 2 2 2 ![Real.pi, 0, 0] ℓ m = Complex.I := by
    intro ℓ
    rw [bodyDiagShiftSymbol_def]
    fin_cases ℓ <;> dsimp [m] <;>
      simp [blochAngle1D_def, mul_comm Complex.I, Complex.exp_mul_I, Complex.cos_pi_div_two,
        Complex.sin_pi_div_two]
  have hlen : bodyDiagLength (fun _ : Fin 3 ↦ (1 : ℝ)) = Real.sqrt 3 := by
    simp [bodyDiagLength_def]; norm_num
  have hrecon : reconDerivSymbol 2 2 2 (fun _ ↦ 1) ![Real.pi, 0, 0] 0 m =
      Complex.I - 1 := by
    simp only [reconDerivSymbol_def, bodyDiagDiffSymbol_def, hshift, hlen, reconCoeff_def]
    have hsq : (Real.sqrt 3 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    push_cast; field_simp; ring
  rw [cartDerivSymbol_def, hinv, Fin.sum_univ_three] at hentry
  have h1 : (((2⁻¹ : ℝ) : ℂ) * ((-Complex.I) * (Complex.I - 1))).re =
      ((-Complex.I) * (Complex.I - 1)).re := by
    simpa [A_inv, hrecon] using congrArg Complex.re hentry
  simp [Complex.mul_re] at h1

end Papers.arxiv_2606_03599
