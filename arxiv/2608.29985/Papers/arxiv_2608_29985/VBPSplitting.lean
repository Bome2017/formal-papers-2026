module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Makhdomi, Davod Khojasteh Salkuyeh,
   "A variant of the block preconditioner for indefinite complex symmetric linear systems",
   arXiv:2608.29985, https://arxiv.org/abs/2608.29985. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_29985/README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Papers.arxiv_2608_29985.Defs

/-!
# The VBP Preconditioner, Splitting Iteration, and Two-Step Inner Solver

This module formalizes the proposed variant block preconditioner (VBP), its triangular product
factorization and nonsingularity, the VBP matrix splitting and stationary iteration scheme, the
two-step symmetric positive definite inner solver (Algorithm 1), and the right-preconditioned
upper block-triangular form from Sections 2–3 of Mehdi Makhdomi and Davod Khojasteh Salkuyeh,
*A variant of the block preconditioner for indefinite complex symmetric linear systems*
(`arXiv:2608.29985v1`, https://arxiv.org/abs/2608.29985), under standard Lean axioms.

## Main declarations

- **VBP preconditioner and splitting**: `vbpFactorLeft`, `vbpFactorRight`, `vbpPrecond`,
  `vbpRemainder`, `vbpIterMatrix`, `vbpStep`, `vbpPrecond_eq_mul`, `det_vbpPrecond`,
  `posDef_add_smul_one`, `posDef_smul_one_add`, `isUnit_vbpPrecond`,
  `vbpPrecond_sub_vbpRemainder`, `isMatrixSplitting_vbp`, `one_sub_vbpIterMatrix`,
  `one_sub_vbpIterMatrix_of_posDef`, `vbpStep_eq_vbpIterMatrix_mulVec_add`,
  `vbpPrecond_mulVec_vbpStep`, `vbpStep_fixed_iff`, `mbpPrecond_sub_ne_vbpRemainder_fin_two`.
- **Algorithm 1 two-step SPD solver and explicit inverse**: `vbpSolveStep1`, `vbpSolveStep2`,
  `vbpSolve`, `smul_one_add_mulVec_eq_iff_vbpSolveStep1`, `mulVec_eq_iff_vbpSolveStep2`,
  `vbpPrecond_inv`, `vbpPrecond_mulVec_vbpSolve`, `vbpSolve_eq_inv_mulVec`.
- **Right-preconditioned upper block-triangular form**: `vbpTheta1`, `vbpTheta2`,
  `vbpTheta2_eq_smul_vbpTheta1_mul_sub`, `cslBlockMatrix_mul_vbpPrecond_inv`.

## Source correspondence

Corresponds to `VBP.tex`:
- Section 2, Equations (7)--(12) and Algorithm 1 (lines 304--316):
  `vbpFactorLeft`, `vbpFactorRight`, `vbpPrecond`, `vbpRemainder`, `vbpIterMatrix`, `vbpStep`,
  `vbpSolveStep1`, `vbpSolveStep2`, `vbpSolve`, `vbpPrecond_inv`, `vbpPrecond_mulVec_vbpSolve`,
  `vbpSolve_eq_inv_mulVec`.
- Section 3, Equation `\label{Theta}` (lines 462--472): `vbpTheta1`, `vbpTheta2`,
  `cslBlockMatrix_mul_vbpPrecond_inv`.

## Formalization Notes

- Equation (9) writes `\mathscr{P}_{\text{MBP}} - \mathscr{A}` as an intermediate
  label for `\mathscr{P}_{\text{VBP}} - \mathscr{A}`; the expanded remainder block matrix in
  `\label{w1}` satisfies `\mathscr{P}_{\text{VBP}} - \mathscr{R}_{\text{VBP}} = \mathscr{A}`
  (`vbpPrecond_sub_vbpRemainder`, `mbpPrecond_sub_ne_vbpRemainder_fin_two`).
-/

public section

namespace Papers.arxiv_2608_29985

open Matrix

section Factors
variable {I : Type*} [DecidableEq I]

/-- Left upper block-triangular factor `[[T + α I, -γ W], [0, I]]` of the VBP preconditioner. -/
def vbpFactorLeft (W T : Matrix I I ℝ) (α γ : ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  fromBlocks (T + α • 1) (-(γ • W)) 0 1

/-- Definitional expansion of `vbpFactorLeft`. -/
theorem vbpFactorLeft_def (W T : Matrix I I ℝ) (α γ : ℝ) :
    vbpFactorLeft W T α γ = fromBlocks (T + α • 1) (-(γ • W)) 0 1 := by
  rfl

/-- Right lower block-triangular factor `[[I, 0], [W, T]]` of the VBP preconditioner. -/
def vbpFactorRight (W T : Matrix I I ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  fromBlocks 1 0 W T

/-- Definitional expansion of `vbpFactorRight`. -/
theorem vbpFactorRight_def (W T : Matrix I I ℝ) :
    vbpFactorRight W T = fromBlocks 1 0 W T := by
  rfl

/-- If `T` is symmetric positive definite and `0 ≤ α`, then `T + α • 1` is symmetric positive
definite. -/
theorem posDef_add_smul_one {T : Matrix I I ℝ} (hT : T.PosDef) {α : ℝ} (hα : 0 ≤ α) :
    (T + α • 1).PosDef :=
  hT.add_posSemidef (PosSemidef.one.smul hα)

/-- If `T` is symmetric positive definite and `0 ≤ α`, then `α • 1 + T` is symmetric positive
definite. -/
theorem posDef_smul_one_add {T : Matrix I I ℝ} (hT : T.PosDef) {α : ℝ} (hα : 0 ≤ α) :
    (α • 1 + T).PosDef :=
  add_comm T (α • 1) ▸ posDef_add_smul_one hT hα

end Factors

section SplittingAndSolver
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Proposed variant block preconditioner (VBP) `[[T + α I - γ W², -γ W T], [W, T]]`. -/
def vbpPrecond (W T : Matrix I I ℝ) (α γ : ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  fromBlocks (T + α • 1 - γ • W ^ 2) (-(γ • (W * T))) W T

/-- Definitional expansion of `vbpPrecond`. -/
theorem vbpPrecond_def (W T : Matrix I I ℝ) (α γ : ℝ) :
    vbpPrecond W T α γ = fromBlocks (T + α • 1 - γ • W ^ 2) (-(γ • (W * T))) W T := by
  rfl

/-- Remainder matrix `[[α I - γ W², W - γ W T], [0, 0]]` in the VBP splitting
`cslBlockMatrix W T = vbpPrecond W T α γ - vbpRemainder W T α γ`. -/
def vbpRemainder (W T : Matrix I I ℝ) (α γ : ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  fromBlocks (α • 1 - γ • W ^ 2) (W - γ • (W * T)) 0 0

/-- Definitional expansion of `vbpRemainder`. -/
theorem vbpRemainder_def (W T : Matrix I I ℝ) (α γ : ℝ) :
    vbpRemainder W T α γ = fromBlocks (α • 1 - γ • W ^ 2) (W - γ • (W * T)) 0 0 := by
  rfl

/-- Stationary iteration matrix `(vbpPrecond W T α γ)⁻¹ * vbpRemainder W T α γ` of the VBP
splitting method. -/
noncomputable def vbpIterMatrix (W T : Matrix I I ℝ) (α γ : ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  splittingIterMatrix (vbpPrecond W T α γ) (vbpRemainder W T α γ)

/-- Definitional expansion of `vbpIterMatrix`. -/
theorem vbpIterMatrix_def (W T : Matrix I I ℝ) (α γ : ℝ) :
    vbpIterMatrix W T α γ = splittingIterMatrix (vbpPrecond W T α γ) (vbpRemainder W T α γ) := by
  rfl

/-- One step of the VBP stationary iteration for `cslBlockMatrix W T *ᵥ u = Sum.elim g f`. -/
noncomputable def vbpStep (W T : Matrix I I ℝ) (α γ : ℝ) (g f : I → ℝ) (u : I ⊕ I → ℝ) :
    I ⊕ I → ℝ :=
  splittingStep (vbpPrecond W T α γ) (vbpRemainder W T α γ) (Sum.elim g f) u

/-- Definitional expansion of `vbpStep`. -/
theorem vbpStep_def (W T : Matrix I I ℝ) (α γ : ℝ) (g f : I → ℝ) (u : I ⊕ I → ℝ) :
    vbpStep W T α γ g f u =
      splittingStep (vbpPrecond W T α γ) (vbpRemainder W T α γ) (Sum.elim g f) u := by
  rfl

/-- Product factorization `vbpFactorLeft W T α γ * vbpFactorRight W T = vbpPrecond W T α γ`. -/
theorem vbpPrecond_eq_mul (W T : Matrix I I ℝ) (α γ : ℝ) :
    vbpFactorLeft W T α γ * vbpFactorRight W T = vbpPrecond W T α γ := by
  rw [vbpFactorLeft_def, vbpFactorRight_def, vbpPrecond_def, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul, zero_add, Matrix.neg_mul,
    Matrix.smul_mul, sq, sub_eq_add_neg]

/-- Determinant formula `(vbpPrecond W T α γ).det = (T + α • 1).det * T.det`. -/
theorem det_vbpPrecond (W T : Matrix I I ℝ) (α γ : ℝ) :
    (vbpPrecond W T α γ).det = (T + α • 1).det * T.det := by
  rw [← vbpPrecond_eq_mul, det_mul, vbpFactorLeft_def, vbpFactorRight_def,
    det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, mul_one, one_mul]

/-- When `T` is symmetric positive definite and `0 ≤ α`, the VBP preconditioner
`vbpPrecond W T α γ` is nonsingular (`IsUnit`) for every `W` and `γ`. -/
theorem isUnit_vbpPrecond {W T : Matrix I I ℝ} {α γ : ℝ} (hT : T.PosDef) (hα : 0 ≤ α) :
    IsUnit (vbpPrecond W T α γ) := by
  rw [isUnit_iff_isUnit_det, det_vbpPrecond]
  exact ((T + α • 1).isUnit_iff_isUnit_det.mp (posDef_add_smul_one hT hα).isUnit).mul
    (T.isUnit_iff_isUnit_det.mp hT.isUnit)

/-- Exact splitting identity `vbpPrecond W T α γ - vbpRemainder W T α γ = cslBlockMatrix W T`. -/
@[simp, grind =]
theorem vbpPrecond_sub_vbpRemainder (W T : Matrix I I ℝ) (α γ : ℝ) :
    vbpPrecond W T α γ - vbpRemainder W T α γ = cslBlockMatrix W T := by
  ext (i | i) (j | j) <;> simp [vbpPrecond_def, vbpRemainder_def, cslBlockMatrix_def]
  abel

/-- When `T` is symmetric positive definite and `0 ≤ α`, `(vbpPrecond W T α γ,
vbpRemainder W T α γ)` is a nonsingular matrix splitting of `cslBlockMatrix W T`. -/
theorem isMatrixSplitting_vbp {W T : Matrix I I ℝ} {α γ : ℝ} (hT : T.PosDef) (hα : 0 ≤ α) :
    (cslBlockMatrix W T).IsMatrixSplitting (vbpPrecond W T α γ) (vbpRemainder W T α γ) :=
  isMatrixSplitting_iff.mpr ⟨isUnit_vbpPrecond hT hα, (vbpPrecond_sub_vbpRemainder W T α γ).symm⟩

/-- Residual operator identity
`1 - vbpIterMatrix W T α γ = (vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T` whenever
`vbpPrecond W T α γ` is invertible. -/
theorem one_sub_vbpIterMatrix {W T : Matrix I I ℝ} {α γ : ℝ}
    (hP : IsUnit (vbpPrecond W T α γ)) :
    1 - vbpIterMatrix W T α γ = (vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T := by
  rw [vbpIterMatrix_def]
  exact one_sub_splittingIterMatrix
    (isMatrixSplitting_iff.mpr ⟨hP, (vbpPrecond_sub_vbpRemainder W T α γ).symm⟩)

/-- Residual operator identity
`1 - vbpIterMatrix W T α γ = (vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T` under `T.PosDef` and
`0 ≤ α`. -/
theorem one_sub_vbpIterMatrix_of_posDef {W T : Matrix I I ℝ} {α γ : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) :
    1 - vbpIterMatrix W T α γ = (vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T :=
  one_sub_vbpIterMatrix (isUnit_vbpPrecond hT hα)

/-- Compact affine update form `vbpStep W T α γ g f u = vbpIterMatrix W T α γ *ᵥ u +
(vbpPrecond W T α γ)⁻¹ *ᵥ Sum.elim g f`. -/
theorem vbpStep_eq_vbpIterMatrix_mulVec_add (W T : Matrix I I ℝ) (α γ : ℝ)
    (g f : I → ℝ) (u : I ⊕ I → ℝ) :
    vbpStep W T α γ g f u =
      vbpIterMatrix W T α γ *ᵥ u + (vbpPrecond W T α γ)⁻¹ *ᵥ Sum.elim g f := by
  rw [vbpStep_def, vbpIterMatrix_def, splittingStep_eq_splittingIterMatrix_mulVec_add]

/-- Implicit linear-system form of one VBP iteration step whenever `vbpPrecond W T α γ` is a unit:
`vbpPrecond W T α γ *ᵥ vbpStep W T α γ g f u = vbpRemainder W T α γ *ᵥ u + Sum.elim g f`. -/
theorem vbpPrecond_mulVec_vbpStep_of_isUnit {W T : Matrix I I ℝ} {α γ : ℝ}
    (hP : IsUnit (vbpPrecond W T α γ)) (g f : I → ℝ) (u : I ⊕ I → ℝ) :
    vbpPrecond W T α γ *ᵥ vbpStep W T α γ g f u =
      vbpRemainder W T α γ *ᵥ u + Sum.elim g f := by
  rw [vbpStep_def, splittingStep_def, mulVec_mulVec,
    mul_nonsing_inv _ ((vbpPrecond W T α γ).isUnit_iff_isUnit_det.mp hP), one_mulVec]

/-- Implicit linear-system form of one VBP iteration step under `T.PosDef` and `0 ≤ α`. -/
theorem vbpPrecond_mulVec_vbpStep {W T : Matrix I I ℝ} {α γ : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) (g f : I → ℝ) (u : I ⊕ I → ℝ) :
    vbpPrecond W T α γ *ᵥ vbpStep W T α γ g f u =
      vbpRemainder W T α γ *ᵥ u + Sum.elim g f :=
  vbpPrecond_mulVec_vbpStep_of_isUnit (isUnit_vbpPrecond hT hα) g f u

/-- Fixed points of `vbpStep` coincide with solutions of `cslBlockMatrix W T *ᵥ u = Sum.elim g f`
when `T.PosDef` and `0 ≤ α`. -/
theorem vbpStep_fixed_iff {W T : Matrix I I ℝ} {α γ : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) (g f : I → ℝ) (u : I ⊕ I → ℝ) :
    vbpStep W T α γ g f u = u ↔ cslBlockMatrix W T *ᵥ u = Sum.elim g f := by
  rw [vbpStep_def]
  exact splittingStep_fixed_iff (isMatrixSplitting_vbp hT hα) (Sum.elim g f) u

/-! ### Explicit block inverse and two-step inner solver -/

/-- First inner subsystem solve `z₁ = (α I + T)⁻¹ *ᵥ (r₁ + γ W *ᵥ r₂)` for evaluating
`(vbpPrecond W T α γ)⁻¹ *ᵥ [r₁; r₂]`. -/
noncomputable def vbpSolveStep1 (W T : Matrix I I ℝ) (α γ : ℝ) (r₁ r₂ : I → ℝ) : I → ℝ :=
  (α • 1 + T)⁻¹ *ᵥ (r₁ + γ • (W *ᵥ r₂))

/-- Definitional expansion of `vbpSolveStep1`. -/
theorem vbpSolveStep1_def (W T : Matrix I I ℝ) (α γ : ℝ) (r₁ r₂ : I → ℝ) :
    vbpSolveStep1 W T α γ r₁ r₂ = (α • 1 + T)⁻¹ *ᵥ (r₁ + γ • (W *ᵥ r₂)) := by
  rfl

/-- Second inner subsystem solve `z₂ = T⁻¹ *ᵥ (r₂ - W *ᵥ z₁)` for evaluating
`(vbpPrecond W T α γ)⁻¹ *ᵥ [r₁; r₂]`. -/
noncomputable def vbpSolveStep2 (W T : Matrix I I ℝ) (r₂ z₁ : I → ℝ) : I → ℝ :=
  T⁻¹ *ᵥ (r₂ - W *ᵥ z₁)

/-- Definitional expansion of `vbpSolveStep2`. -/
theorem vbpSolveStep2_def (W T : Matrix I I ℝ) (r₂ z₁ : I → ℝ) :
    vbpSolveStep2 W T r₂ z₁ = T⁻¹ *ᵥ (r₂ - W *ᵥ z₁) := by
  rfl

/-- Two-step block solver assembling `z = [z₁; z₂]` with `z₁ = vbpSolveStep1 W T α γ r₁ r₂` and
`z₂ = vbpSolveStep2 W T r₂ z₁` for `r = [r₁; r₂]`. -/
noncomputable def vbpSolve (W T : Matrix I I ℝ) (α γ : ℝ) (r : I ⊕ I → ℝ) : I ⊕ I → ℝ :=
  Sum.elim (vbpSolveStep1 W T α γ (r ∘ Sum.inl) (r ∘ Sum.inr))
    (vbpSolveStep2 W T (r ∘ Sum.inr) (vbpSolveStep1 W T α γ (r ∘ Sum.inl) (r ∘ Sum.inr)))

/-- Definitional expansion of `vbpSolve`. -/
theorem vbpSolve_def (W T : Matrix I I ℝ) (α γ : ℝ) (r : I ⊕ I → ℝ) :
    vbpSolve W T α γ r =
      Sum.elim (vbpSolveStep1 W T α γ (r ∘ Sum.inl) (r ∘ Sum.inr))
        (vbpSolveStep2 W T (r ∘ Sum.inr) (vbpSolveStep1 W T α γ (r ∘ Sum.inl) (r ∘ Sum.inr))) := by
  rfl

@[simp, grind =]
theorem vbpSolve_sumElim (W T : Matrix I I ℝ) (α γ : ℝ) (r₁ r₂ : I → ℝ) :
    vbpSolve W T α γ (Sum.elim r₁ r₂) =
      Sum.elim (vbpSolveStep1 W T α γ r₁ r₂)
        (vbpSolveStep2 W T r₂ (vbpSolveStep1 W T α γ r₁ r₂)) := by
  rfl

/-- Under `T.PosDef` and `0 ≤ α`, `vbpSolveStep1 W T α γ r₁ r₂` solves the SPD linear subsystem
`(α • 1 + T) *ᵥ z₁ = r₁ + γ • (W *ᵥ r₂)`. -/
theorem smul_one_add_mulVec_vbpSolveStep1 {W T : Matrix I I ℝ} {α γ : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) (r₁ r₂ : I → ℝ) :
    (α • 1 + T) *ᵥ vbpSolveStep1 W T α γ r₁ r₂ = r₁ + γ • (W *ᵥ r₂) := by
  have hdet : IsUnit (α • (1 : Matrix I I ℝ) + T).det :=
    (α • 1 + T).isUnit_iff_isUnit_det.mp (posDef_smul_one_add hT hα).isUnit
  rw [vbpSolveStep1_def, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

/-- Unique solvability characterization of the first inner SPD subsystem
`(α • 1 + T) *ᵥ z₁ = r₁ + γ • (W *ᵥ r₂)`. -/
theorem smul_one_add_mulVec_eq_iff_vbpSolveStep1 {W T : Matrix I I ℝ} {α γ : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) (r₁ r₂ z₁ : I → ℝ) :
    (α • 1 + T) *ᵥ z₁ = r₁ + γ • (W *ᵥ r₂) ↔ z₁ = vbpSolveStep1 W T α γ r₁ r₂ := by
  have hdet : IsUnit (α • (1 : Matrix I I ℝ) + T).det :=
    (α • 1 + T).isUnit_iff_isUnit_det.mp (posDef_smul_one_add hT hα).isUnit
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ smul_one_add_mulVec_vbpSolveStep1 hT hα r₁ r₂⟩
  rw [vbpSolveStep1_def, ← h, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

/-- Under `T.PosDef`, `vbpSolveStep2 W T r₂ z₁` solves the SPD linear subsystem
`T *ᵥ z₂ = r₂ - W *ᵥ z₁`. -/
theorem mulVec_vbpSolveStep2 {W T : Matrix I I ℝ} (hT : T.PosDef) (r₂ z₁ : I → ℝ) :
    T *ᵥ vbpSolveStep2 W T r₂ z₁ = r₂ - W *ᵥ z₁ := by
  rw [vbpSolveStep2_def, mulVec_mulVec, mul_nonsing_inv T (T.isUnit_iff_isUnit_det.mp hT.isUnit),
    one_mulVec]

/-- Unique solvability characterization of the second inner SPD subsystem
`T *ᵥ z₂ = r₂ - W *ᵥ z₁`. -/
theorem mulVec_eq_iff_vbpSolveStep2 {W T : Matrix I I ℝ} (hT : T.PosDef) (r₂ z₁ z₂ : I → ℝ) :
    T *ᵥ z₂ = r₂ - W *ᵥ z₁ ↔ z₂ = vbpSolveStep2 W T r₂ z₁ := by
  have hdet : IsUnit T.det := T.isUnit_iff_isUnit_det.mp hT.isUnit
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ mulVec_vbpSolveStep2 hT r₂ z₁⟩
  rw [vbpSolveStep2_def, ← h, mulVec_mulVec, nonsing_inv_mul T hdet, one_mulVec]

private lemma vbpFactorRight_mul_inv {T : Matrix I I ℝ} (hT : IsUnit T) (W : Matrix I I ℝ) :
    vbpFactorRight W T * fromBlocks 1 0 (-(T⁻¹ * W)) T⁻¹ = 1 := by
  have hdet : IsUnit T.det := T.isUnit_iff_isUnit_det.mp hT
  rw [vbpFactorRight_def, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add,
    Matrix.mul_neg, ← Matrix.mul_assoc, mul_nonsing_inv T hdet]
  simp [fromBlocks_one]

private lemma vbpFactorLeft_mul_inv {T : Matrix I I ℝ} {α : ℝ} (hTα : IsUnit (T + α • 1))
    (W : Matrix I I ℝ) (γ : ℝ) :
    vbpFactorLeft W T α γ * fromBlocks (T + α • 1)⁻¹ (γ • ((T + α • 1)⁻¹ * W)) 0 1 = 1 := by
  have hdet : IsUnit (T + α • 1).det := (T + α • 1).isUnit_iff_isUnit_det.mp hTα
  rw [vbpFactorLeft_def, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero,
    Matrix.mul_smul, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet]
  simp [fromBlocks_one]

private lemma vbpPrecond_inv_eq_mul_factors {W T : Matrix I I ℝ} {α γ : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) :
    (vbpPrecond W T α γ)⁻¹ =
      fromBlocks 1 0 (-(T⁻¹ * W)) T⁻¹ *
        fromBlocks (T + α • 1)⁻¹ (γ • ((T + α • 1)⁻¹ * W)) 0 1 := by
  refine Matrix.inv_eq_right_inv ?_
  calc
    vbpPrecond W T α γ *
        (fromBlocks 1 0 (-(T⁻¹ * W)) T⁻¹ *
          fromBlocks (T + α • 1)⁻¹ (γ • ((T + α • 1)⁻¹ * W)) 0 1)
      = vbpFactorLeft W T α γ *
          (vbpFactorRight W T * fromBlocks 1 0 (-(T⁻¹ * W)) T⁻¹) *
          fromBlocks (T + α • 1)⁻¹ (γ • ((T + α • 1)⁻¹ * W)) 0 1 := by
          rw [← vbpPrecond_eq_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [vbpFactorRight_mul_inv hT.isUnit W, Matrix.mul_one,
            vbpFactorLeft_mul_inv (posDef_add_smul_one hT hα).isUnit W γ]

/-- Explicit `2 × 2` block formula for `(vbpPrecond W T α γ)⁻¹` when `T.PosDef` and `0 ≤ α`. -/
theorem vbpPrecond_inv {W T : Matrix I I ℝ} {α γ : ℝ} (hT : T.PosDef) (hα : 0 ≤ α) :
    (vbpPrecond W T α γ)⁻¹ =
      fromBlocks (T + α • 1)⁻¹ (γ • ((T + α • 1)⁻¹ * W))
        (-(T⁻¹ * W * (T + α • 1)⁻¹)) (T⁻¹ - γ • (T⁻¹ * W * (T + α • 1)⁻¹ * W)) := by
  rw [vbpPrecond_inv_eq_mul_factors hT hα, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.mul_one, add_zero, Matrix.neg_mul,
    Matrix.mul_smul, smul_neg, Matrix.mul_assoc]
  congr 1
  rw [neg_add_eq_sub]

/-- Soundness of the two-step inner solver `vbpSolve`: for `T.PosDef` and `0 ≤ α`,
`vbpPrecond W T α γ *ᵥ vbpSolve W T α γ r = r`. -/
theorem vbpPrecond_mulVec_vbpSolve {W T : Matrix I I ℝ} {α γ : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) (r : I ⊕ I → ℝ) :
    vbpPrecond W T α γ *ᵥ vbpSolve W T α γ r = r := by
  rw [← vbpPrecond_eq_mul, ← mulVec_mulVec, vbpSolve_def,
    vbpFactorRight_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    one_mulVec, zero_mulVec, add_zero,
    mulVec_vbpSolveStep2 hT (r ∘ Sum.inr) (vbpSolveStep1 W T α γ (r ∘ Sum.inl) (r ∘ Sum.inr)),
    add_sub_cancel,
    vbpFactorLeft_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec, one_mulVec, zero_add, add_comm T (α • 1),
    smul_one_add_mulVec_vbpSolveStep1 (W := W) (γ := γ) hT hα (r ∘ Sum.inl) (r ∘ Sum.inr),
    neg_mulVec, smul_mulVec, add_neg_cancel_right]
  ext (i | i) <;> rfl

/-- Exact agreement between `vbpSolve` and `(vbpPrecond W T α γ)⁻¹ *ᵥ r` when `T.PosDef` and
`0 ≤ α`. -/
theorem vbpSolve_eq_inv_mulVec {W T : Matrix I I ℝ} {α γ : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) (r : I ⊕ I → ℝ) :
    vbpSolve W T α γ r = (vbpPrecond W T α γ)⁻¹ *ᵥ r := by
  have hdet : IsUnit (vbpPrecond W T α γ).det :=
    (vbpPrecond W T α γ).isUnit_iff_isUnit_det.mp (isUnit_vbpPrecond hT hα)
  have hmul := congr_arg ((vbpPrecond W T α γ)⁻¹ *ᵥ ·)
    (vbpPrecond_mulVec_vbpSolve (W := W) (γ := γ) hT hα r)
  rwa [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at hmul

/-! ### Right-preconditioned upper block-triangular form -/

/-- `(1, 1)` block `Θ₁ = (T + W T⁻¹ W)(T + α I)⁻¹` of the right-preconditioned matrix
`cslBlockMatrix W T * (vbpPrecond W T α γ)⁻¹`. -/
noncomputable def vbpTheta1 (W T : Matrix I I ℝ) (α : ℝ) : Matrix I I ℝ :=
  (T + W * T⁻¹ * W) * (T + α • 1)⁻¹

/-- Definitional expansion of `vbpTheta1`. -/
theorem vbpTheta1_def (W T : Matrix I I ℝ) (α : ℝ) :
    vbpTheta1 W T α = (T + W * T⁻¹ * W) * (T + α • 1)⁻¹ := by
  rfl

/-- `(1, 2)` block `Θ₂ = γ (T + W T⁻¹ W)(T + α I)⁻¹ W - W T⁻¹` of the right-preconditioned matrix
`cslBlockMatrix W T * (vbpPrecond W T α γ)⁻¹`. -/
noncomputable def vbpTheta2 (W T : Matrix I I ℝ) (α γ : ℝ) : Matrix I I ℝ :=
  γ • ((T + W * T⁻¹ * W) * (T + α • 1)⁻¹ * W) - W * T⁻¹

/-- Definitional expansion of `vbpTheta2`. -/
theorem vbpTheta2_def (W T : Matrix I I ℝ) (α γ : ℝ) :
    vbpTheta2 W T α γ = γ • ((T + W * T⁻¹ * W) * (T + α • 1)⁻¹ * W) - W * T⁻¹ := by
  rfl

/-- Algebraic relation `vbpTheta2 W T α γ = γ • (vbpTheta1 W T α * W) - W * T⁻¹`. -/
theorem vbpTheta2_eq_smul_vbpTheta1_mul_sub (W T : Matrix I I ℝ) (α γ : ℝ) :
    vbpTheta2 W T α γ = γ • (vbpTheta1 W T α * W) - W * T⁻¹ := by
  rfl

/-- Upper block-triangular representation of the right-preconditioned matrix: when `T.PosDef` and
`0 ≤ α`, `cslBlockMatrix W T * (vbpPrecond W T α γ)⁻¹ = [[vbpTheta1 W T α, vbpTheta2 W T α γ],
[0, I]]`. -/
theorem cslBlockMatrix_mul_vbpPrecond_inv {W T : Matrix I I ℝ} {α γ : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) :
    cslBlockMatrix W T * (vbpPrecond W T α γ)⁻¹ =
      fromBlocks (vbpTheta1 W T α) (vbpTheta2 W T α γ) 0 1 := by
  have hdet : IsUnit T.det := T.isUnit_iff_isUnit_det.mp hT.isUnit
  have hstep1 :
      cslBlockMatrix W T * fromBlocks 1 0 (-(T⁻¹ * W)) T⁻¹ =
        fromBlocks (T + W * T⁻¹ * W) (-(W * T⁻¹)) 0 1 := by
    rw [cslBlockMatrix_def, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, neg_mul_neg, Matrix.neg_mul,
      Matrix.mul_neg, ← Matrix.mul_assoc, mul_nonsing_inv T hdet, Matrix.one_mul, add_neg_cancel]
  rw [vbpPrecond_inv_eq_mul_factors hT hα, ← Matrix.mul_assoc, hstep1, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add,
    Matrix.mul_smul, smul_zero, ← Matrix.mul_assoc]
  rw [← sub_eq_add_neg, ← vbpTheta1_def, ← vbpTheta2_eq_smul_vbpTheta1_mul_sub]

end SplittingAndSolver

section RemainderDiscrepancy

/-- Concrete `Fin 2` witness under all standing hypotheses (`IsSymmIndefinite W`, `T.PosDef`,
`0 < α`, `0 < γ`) showing that `mbpPrecond W T α - cslBlockMatrix W T ≠ vbpRemainder W T α γ`,
whereas `vbpPrecond W T α γ - cslBlockMatrix W T = vbpRemainder W T α γ`. -/
theorem mbpPrecond_sub_ne_vbpRemainder_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, (-1 : ℝ)]
    let T : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : ℝ := 3
    let γ : ℝ := 1
    IsSymmIndefinite W ∧ T.PosDef ∧ 0 < α ∧ 0 < γ ∧
      mbpPrecond W T α - cslBlockMatrix W T ≠ vbpRemainder W T α γ := by
  refine ⟨isSymmIndefinite_diagonal_one_neg_one, PosDef.one, by norm_num, by norm_num, fun h ↦ ?_⟩
  have h11 := congr_arg (fun M ↦ M (Sum.inr 0) (Sum.inr 0)) h
  simp [mbpPrecond_def, cslBlockMatrix_def, vbpRemainder_def, sq] at h11
  norm_num at h11

end RemainderDiscrepancy

end Papers.arxiv_2608_29985
