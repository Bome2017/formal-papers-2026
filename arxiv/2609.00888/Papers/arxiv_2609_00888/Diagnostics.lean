module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianlong Lu, "The Type-I Seesaw as a
   Relativistic Fermionic Proximity Effect: Spectral Moments, EFT Consistency, and
   Sterile-Sector Reconstruction", arXiv:2609.00888 (v1), https://arxiv.org/abs/2609.00888.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00888.Moments
public import Papers.arxiv_2609_00888.OneGeneration
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Reconstruction, EFT Validity Diagnostics, and Full Takagi Propagation

This module formalizes Section 8 (`eq:projected-pencil`--`eq:EFTglobal`) and Section 9
(`eq:fullTakagi`--`eq:fullanprop`) of `arXiv:2609.00888v1` under standard Lean axioms:

1. **Projected matrix pencil (`eq:projected-pencil`)**: `projectedPencil H₁ U lam` defined via
   `invSqrtDiag lam`, and equivalence of its eigenvalue equation `projectedPencil H₁ U lam *ᵥ w =
   (x : ℂ) • w` with the projected generalized pencil
   `Uᴴ *ᵥ (H₁ *ᵥ v) = Uᴴ *ᵥ ((x : ℂ) • (H₀ *ᵥ v))` for `v = (U * invSqrtDiag lam) *ᵥ w` (and
   full equivalence when `U` is unitary).
2. **Normalized reconstruction residuals (`eq:epsPSD`, `eq:epscross`)**: Frobenius-norm residuals
   `psdResidual` and `crossResidual`, their nonnegativity, upper bound `crossResidual ≤ 1` for
   Hermitian residues, and vanishing at isolated nondegenerate poles `S * Sᴴ = M² Tr(R) R`.
3. **Directional and global EFT validity diagnostics (`eq:EFTdiagnostic`, `eq:EFTglobal`)**:
   the directional ratio `eftDiagnosticDir B₀ B₁ Qsq u = Q² (u† B₁ u) / (u† B₀ u)`, its exact
   representation as a positive weighted average of `Q² / M_i²` with sharp two-sided mass bounds,
   and domination `eftDiagnosticDir B₀ B₁ Qsq u ≤ eftDiagnosticGlobal B₀ B₁ Qsq hOp` by the
   global Moore--Penrose spectral diagnostic `Q² λ_max(B₀^{+/2} B₁ B₀^{+/2})`.
4. **Full Takagi diagonalization, active sum rule, and anomalous propagator (`eq:fullTakagi`,
   `eq:fullanprop`)**: proof that the exact active--active zero block of `seesawMassMatrix m_D M_R`
   forces `∑_k U_{a,k} U_{b,k} m_k = 0`, whereas the unequal Euclidean propagator denominators
   `Q² + m_k²` leave `fullAnomalousPropagator` nonzero, illustrated concretely on the exact
   one-generation benchmark `oneGenTakagiMatrix`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_00888

open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Projected Matrix Pencil (`eq:projected-pencil`) -/

section ProjectedPencil

variable {n m : Type*}

/-- Diagonal matrix `Λ^{-1/2}` with entries `(√(lam a))⁻¹` on the retained positive spectrum. -/
def invSqrtDiag [DecidableEq m] (lam : m → ℝ) : Matrix m m ℂ :=
  Matrix.diagonal (fun a ↦ (((Real.sqrt (lam a))⁻¹ : ℝ) : ℂ))

/-- Definitional characterization of `invSqrtDiag`. -/
theorem invSqrtDiag_def [DecidableEq m] (lam : m → ℝ) :
    invSqrtDiag lam = Matrix.diagonal (fun a ↦ (((Real.sqrt (lam a))⁻¹ : ℝ) : ℂ)) :=
  rfl

/-- Entrywise evaluation of `invSqrtDiag`. -/
@[simp, grind =]
theorem invSqrtDiag_apply [DecidableEq m] (lam : m → ℝ) (a b : m) :
    invSqrtDiag lam a b = if a = b then (((Real.sqrt (lam a))⁻¹ : ℝ) : ℂ) else 0 :=
  rfl

private def sqrtDiag [DecidableEq m] (lam : m → ℝ) : Matrix m m ℂ :=
  Matrix.diagonal (fun a ↦ ((Real.sqrt (lam a) : ℝ) : ℂ))

private lemma invSqrtDiag_conjTranspose [DecidableEq m] (lam : m → ℝ) :
    (invSqrtDiag lam)ᴴ = invSqrtDiag lam := by
  ext a b
  by_cases hab : a = b
  · subst hab; simp
  · simp [Matrix.conjTranspose_apply, hab, Ne.symm hab]

private lemma sqrtDiag_mul_invSqrtDiag [Fintype m] [DecidableEq m] {lam : m → ℝ}
    (hlam : ∀ a, 0 < lam a) :
    sqrtDiag lam * invSqrtDiag lam = 1 := by
  rw [sqrtDiag, invSqrtDiag_def, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst hab
    have hsq : Real.sqrt (lam a) ≠ 0 := (Real.sqrt_pos.mpr (hlam a)).ne'
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
    rw [mul_inv_cancel₀ hsq, Complex.ofReal_one]
  · simp [hab]

private lemma invSqrtDiag_mul_sqrtDiag [Fintype m] [DecidableEq m] {lam : m → ℝ}
    (hlam : ∀ a, 0 < lam a) :
    invSqrtDiag lam * sqrtDiag lam = 1 := by
  rw [sqrtDiag, invSqrtDiag_def, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst hab
    have hsq : Real.sqrt (lam a) ≠ 0 := (Real.sqrt_pos.mpr (hlam a)).ne'
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
    rw [inv_mul_cancel₀ hsq, Complex.ofReal_one]
  · simp [hab]

private lemma diagonal_mul_invSqrtDiag [Fintype m] [DecidableEq m] {lam : m → ℝ}
    (hlam : ∀ a, 0 < lam a) :
    Matrix.diagonal (fun a ↦ (lam a : ℂ)) * invSqrtDiag lam = sqrtDiag lam := by
  rw [invSqrtDiag_def, sqrtDiag, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst hab
    have hsq_pos : 0 < Real.sqrt (lam a) := Real.sqrt_pos.mpr (hlam a)
    have hsq_eq : lam a = Real.sqrt (lam a) * Real.sqrt (lam a) :=
      (Real.mul_self_sqrt (hlam a).le).symm
    simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]
    congr 1
    calc
      lam a * (Real.sqrt (lam a))⁻¹ =
          (Real.sqrt (lam a) * Real.sqrt (lam a)) * (Real.sqrt (lam a))⁻¹ := by rw [← hsq_eq]
      _ = Real.sqrt (lam a) := mul_inv_cancel_right₀ hsq_pos.ne' _
  · simp [hab]

/-- Projected matrix pencil `Λ^{-1/2} Uᴴ H₁ U Λ^{-1/2}` on the retained singular subspace
(`eq:projected-pencil`). -/
def projectedPencil [Fintype n] [Fintype m] [DecidableEq m]
    (H₁ : Matrix n n ℂ) (U : Matrix n m ℂ) (lam : m → ℝ) : Matrix m m ℂ :=
  invSqrtDiag lam * Uᴴ * H₁ * U * invSqrtDiag lam

/-- Definitional characterization of `projectedPencil`. -/
theorem projectedPencil_def [Fintype n] [Fintype m] [DecidableEq m]
    (H₁ : Matrix n n ℂ) (U : Matrix n m ℂ) (lam : m → ℝ) :
    projectedPencil H₁ U lam = invSqrtDiag lam * Uᴴ * H₁ * U * invSqrtDiag lam :=
  rfl

/-- If `H₁` is Hermitian, then `projectedPencil H₁ U lam` is Hermitian. -/
theorem isHermitian_projectedPencil [Fintype n] [Fintype m] [DecidableEq m]
    {H₁ : Matrix n n ℂ} (hH₁ : H₁.IsHermitian) (U : Matrix n m ℂ) (lam : m → ℝ) :
    (projectedPencil H₁ U lam).IsHermitian := by
  rw [Matrix.IsHermitian, projectedPencil_def]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    invSqrtDiag_conjTranspose, hH₁.eq, Matrix.mul_assoc]

/-- Projected eigenvalue equivalence (`eq:projected-pencil`): when `Uᴴ * U = 1` and
`H₀ * U = U * diag(lam)` with `lam a > 0`, for `v = (U * invSqrtDiag lam) *ᵥ w`, `w` is an
eigenvector of `projectedPencil H₁ U lam` with eigenvalue `x` if and only if
`Uᴴ *ᵥ (H₁ *ᵥ v) = Uᴴ *ᵥ ((x : ℂ) • (H₀ *ᵥ v))`. -/
theorem projectedPencil_eigenvector_iff [Fintype n] [Fintype m] [DecidableEq m]
    {H₀ H₁ : Matrix n n ℂ} {U : Matrix n m ℂ} {lam : m → ℝ}
    (hU_iso : Uᴴ * U = 1) (hlam : ∀ a, 0 < lam a)
    (hU_eig : H₀ * U = U * Matrix.diagonal (fun a ↦ (lam a : ℂ)))
    (w : m → ℂ) (x : ℝ) :
    let v : n → ℂ := (U * invSqrtDiag lam) *ᵥ w
    projectedPencil H₁ U lam *ᵥ w = (x : ℂ) • w ↔
      Uᴴ *ᵥ (H₁ *ᵥ v) = Uᴴ *ᵥ ((x : ℂ) • (H₀ *ᵥ v)) := by
  dsimp only
  set v : n → ℂ := (U * invSqrtDiag lam) *ᵥ w
  have hH₀v : Uᴴ *ᵥ (H₀ *ᵥ v) = sqrtDiag lam *ᵥ w := by
    calc
      Uᴴ *ᵥ (H₀ *ᵥ ((U * invSqrtDiag lam) *ᵥ w)) =
          (Uᴴ * (H₀ * U) * invSqrtDiag lam) *ᵥ w := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ((Uᴴ * U) * (Matrix.diagonal (fun a ↦ (lam a : ℂ)) * invSqrtDiag lam)) *ᵥ w := by
        rw [hU_eig]; simp only [Matrix.mul_assoc]
      _ = sqrtDiag lam *ᵥ w := by
        rw [hU_iso, Matrix.one_mul, diagonal_mul_invSqrtDiag hlam]
  have hL : projectedPencil H₁ U lam *ᵥ w = invSqrtDiag lam *ᵥ (Uᴴ *ᵥ (H₁ *ᵥ v)) := by
    simp only [projectedPencil_def, v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hL, Matrix.mulVec_smul, hH₀v]
  constructor
  · intro h
    have h1 := congrArg (sqrtDiag lam *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, sqrtDiag_mul_invSqrtDiag hlam, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h1
    exact h1
  · intro h
    have h1 : invSqrtDiag lam *ᵥ (Uᴴ *ᵥ (H₁ *ᵥ v)) =
        invSqrtDiag lam *ᵥ ((x : ℂ) • (sqrtDiag lam *ᵥ w)) := congrArg (invSqrtDiag lam *ᵥ ·) h
    conv_rhs at h1 =>
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, invSqrtDiag_mul_sqrtDiag hlam,
        Matrix.one_mulVec]
    exact h1

/-- Any generalized eigenvector `H₁ *ᵥ v = (x : ℂ) • (H₀ *ᵥ v)` of the form
`v = (U * invSqrtDiag lam) *ᵥ w` projects to an ordinary eigenvector of `projectedPencil H₁ U lam`
with eigenvalue `x`. -/
theorem projectedPencil_eigenvector_of_generalized_eigenvector
    [Fintype n] [Fintype m] [DecidableEq m]
    {H₀ H₁ : Matrix n n ℂ} {U : Matrix n m ℂ} {lam : m → ℝ}
    (hU_iso : Uᴴ * U = 1) (hlam : ∀ a, 0 < lam a)
    (hU_eig : H₀ * U = U * Matrix.diagonal (fun a ↦ (lam a : ℂ)))
    {w : m → ℂ} {x : ℝ}
    (hgen : H₁ *ᵥ ((U * invSqrtDiag lam) *ᵥ w) = (x : ℂ) • (H₀ *ᵥ ((U * invSqrtDiag lam) *ᵥ w))) :
    projectedPencil H₁ U lam *ᵥ w = (x : ℂ) • w :=
  (projectedPencil_eigenvector_iff hU_iso hlam hU_eig w x).mpr (congrArg (Uᴴ *ᵥ ·) hgen)

/-- When `U` is unitary (`U ∈ Matrix.unitaryGroup n ℂ`), the projected eigenvalue equation
`projectedPencil H₁ U lam *ᵥ w = (x : ℂ) • w` is equivalent to the full generalized eigenvalue
equation `H₁ *ᵥ v = (x : ℂ) • (H₀ *ᵥ v)` for `v = (U * invSqrtDiag lam) *ᵥ w`. -/
theorem projectedPencil_eigenvector_iff_of_unitary [Fintype n] [DecidableEq n]
    {H₀ H₁ : Matrix n n ℂ} {U : Matrix n n ℂ} {lam : n → ℝ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hlam : ∀ a, 0 < lam a)
    (hU_eig : H₀ * U = U * Matrix.diagonal (fun a ↦ (lam a : ℂ)))
    (w : n → ℂ) (x : ℝ) :
    let v : n → ℂ := (U * invSqrtDiag lam) *ᵥ w
    projectedPencil H₁ U lam *ᵥ w = (x : ℂ) • w ↔
      H₁ *ᵥ v = (x : ℂ) • (H₀ *ᵥ v) := by
  have hU_iso : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hU_unit : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hiff := projectedPencil_eigenvector_iff (H₁ := H₁) hU_iso hlam hU_eig w x
  dsimp only at hiff ⊢
  rw [hiff]
  constructor
  · intro h
    have h1 := congrArg (U *ᵥ ·) h
    conv_lhs at h1 => rw [Matrix.mulVec_mulVec, hU_unit, Matrix.one_mulVec]
    conv_rhs at h1 => rw [Matrix.mulVec_mulVec, hU_unit, Matrix.one_mulVec]
    exact h1
  · exact congrArg (Uᴴ *ᵥ ·)

end ProjectedPencil

/-! ### 2. Normalized Reconstruction Residuals (`eq:epsPSD`, `eq:epscross`) -/

section Residuals

variable {α : Type*}

/-- Normalized Frobenius distance `‖R - R_psd‖_F / ‖R‖_F` to the positive-semidefinite cone
(`eq:epsPSD`). -/
def psdResidual [Fintype α] (R R_psd : Matrix α α ℂ) : ℝ :=
  ‖R - R_psd‖ / ‖R‖

/-- Definitional characterization of `psdResidual`. -/
theorem psdResidual_def [Fintype α] (R R_psd : Matrix α α ℂ) :
    psdResidual R R_psd = ‖R - R_psd‖ / ‖R‖ :=
  rfl

/-- `psdResidual` is always nonnegative. -/
theorem psdResidual_nonneg [Fintype α] (R R_psd : Matrix α α ℂ) :
    0 ≤ psdResidual R R_psd :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- `psdResidual` vanishes when `R = R_psd`. -/
@[simp]
theorem psdResidual_self [Fintype α] (R : Matrix α α ℂ) :
    psdResidual R R = 0 := by
  simp [psdResidual_def]

/-- Normalized cross-tower residue compatibility residual (`eq:epscross`):
`‖S Sᴴ - M² Tr(R) R‖_F / (‖S Sᴴ‖_F + M² |Re Tr(R)| ‖R‖_F)`. -/
def crossResidual [Fintype α] (R S : Matrix α α ℂ) (M : ℝ) : ℝ :=
  ‖S * Sᴴ - (((M ^ 2 : ℝ) : ℂ) * R.trace) • R‖ /
    (‖S * Sᴴ‖ + M ^ 2 * |R.trace.re| * ‖R‖)

/-- Definitional characterization of `crossResidual`. -/
theorem crossResidual_def [Fintype α] (R S : Matrix α α ℂ) (M : ℝ) :
    crossResidual R S M =
      ‖S * Sᴴ - (((M ^ 2 : ℝ) : ℂ) * R.trace) • R‖ /
        (‖S * Sᴴ‖ + M ^ 2 * |R.trace.re| * ‖R‖) :=
  rfl

/-- `crossResidual` is always nonnegative. -/
theorem crossResidual_nonneg [Fintype α] (R S : Matrix α α ℂ) (M : ℝ) :
    0 ≤ crossResidual R S M := by
  rw [crossResidual_def]
  have hden : 0 ≤ ‖S * Sᴴ‖ + M ^ 2 * |R.trace.re| * ‖R‖ := by positivity
  exact div_nonneg (norm_nonneg _) hden

private lemma trace_im_eq_zero_of_isHermitian [Fintype α] {R : Matrix α α ℂ}
    (hR : R.IsHermitian) : R.trace.im = 0 := by
  have htr : star R.trace = R.trace := by
    calc
      star R.trace = Rᴴ.trace := (Matrix.trace_conjTranspose R).symm
      _ = R.trace := by rw [hR.eq]
  have him : -R.trace.im = R.trace.im := congrArg Complex.im htr
  linarith

/-- For any Hermitian residue `R`, the normalized cross-tower residual satisfies
`crossResidual R S M ≤ 1`. -/
theorem crossResidual_le_one [Fintype α] {R : Matrix α α ℂ} (hR : R.IsHermitian)
    (S : Matrix α α ℂ) (M : ℝ) :
    crossResidual R S M ≤ 1 := by
  rw [crossResidual_def]
  have him : R.trace.im = 0 := trace_im_eq_zero_of_isHermitian hR
  have hnorm_tr : ‖R.trace‖ = |R.trace.re| := by
    have hre : R.trace = (R.trace.re : ℂ) := Complex.ext rfl him
    nth_rw 1 [hre]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hscalar : ‖((M ^ 2 : ℝ) : ℂ) * R.trace‖ = M ^ 2 * |R.trace.re| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg M), hnorm_tr]
  have hnum : ‖S * Sᴴ - (((M ^ 2 : ℝ) : ℂ) * R.trace) • R‖ ≤
      ‖S * Sᴴ‖ + M ^ 2 * |R.trace.re| * ‖R‖ := by
    calc
      ‖S * Sᴴ - (((M ^ 2 : ℝ) : ℂ) * R.trace) • R‖ ≤
          ‖S * Sᴴ‖ + ‖(((M ^ 2 : ℝ) : ℂ) * R.trace) • R‖ := norm_sub_le _ _
      _ = ‖S * Sᴴ‖ + ‖((M ^ 2 : ℝ) : ℂ) * R.trace‖ * ‖R‖ := by rw [norm_smul]
      _ = ‖S * Sᴴ‖ + M ^ 2 * |R.trace.re| * ‖R‖ := by rw [hscalar]
  have hden : 0 ≤ ‖S * Sᴴ‖ + M ^ 2 * |R.trace.re| * ‖R‖ := by positivity
  exact div_le_one_of_le₀ hnum hden

/-- When `R` is positive semidefinite, `Re Tr(R) ≥ 0` so `|Re Tr(R)| = Re Tr(R)` and
`crossResidual` takes the exact form `‖S Sᴴ - M² Tr(R) R‖_F / (‖S Sᴴ‖_F + M² Re Tr(R) ‖R‖_F)`. -/
theorem crossResidual_eq_of_posSemidef [Fintype α] {R : Matrix α α ℂ} (hR : R.PosSemidef)
    (S : Matrix α α ℂ) (M : ℝ) :
    crossResidual R S M =
      ‖S * Sᴴ - (((M ^ 2 : ℝ) : ℂ) * R.trace) • R‖ /
        (‖S * Sᴴ‖ + M ^ 2 * R.trace.re * ‖R‖) := by
  have htr_nonneg : 0 ≤ R.trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    have hdiag := hR.diag_nonneg (i := a)
    exact (RCLike.nonneg_iff.mp hdiag).1
  rw [crossResidual_def, abs_of_nonneg htr_nonneg]

/-- At an isolated nondegenerate pole satisfying `S * Sᴴ = M² Tr(R) R`, `crossResidual` vanishes. -/
theorem crossResidual_eq_zero_of_isolated [Fintype α] {R S : Matrix α α ℂ} {M : ℝ}
    (hiso : S * Sᴴ = (((M ^ 2 : ℝ) : ℂ) * R.trace) • R) :
    crossResidual R S M = 0 := by
  simp [crossResidual_def, hiso]

end Residuals

/-! ### 3. Directional and Global EFT Validity Diagnostics (`eq:EFTdiagnostic`, `eq:EFTglobal`) -/

section EFTDiagnostics

variable {α ι : Type*}

/-- Directional EFT truncation diagnostic `ϵ_EFT²(Q; u) = Q² (u† B₁ u) / (u† B₀ u)` along an
active-flavor direction `u` (`eq:EFTdiagnostic`). -/
def eftDiagnosticDir [Fintype α] (B₀ B₁ : Matrix α α ℂ) (Qsq : ℝ) (u : α → ℂ) : ℝ :=
  Qsq * (star u ⬝ᵥ (B₁ *ᵥ u)).re / (star u ⬝ᵥ (B₀ *ᵥ u)).re

/-- Definitional characterization of `eftDiagnosticDir`. -/
theorem eftDiagnosticDir_def [Fintype α] (B₀ B₁ : Matrix α α ℂ) (Qsq : ℝ) (u : α → ℂ) :
    eftDiagnosticDir B₀ B₁ Qsq u =
      Qsq * (star u ⬝ᵥ (B₁ *ᵥ u)).re / (star u ⬝ᵥ (B₀ *ᵥ u)).re :=
  rfl

/-- Exact quadratic-form expansion of `(u† B_n u).re` in the sterile Takagi basis:
`(u† B_n u).re = ∑_i |u† y_i|² / M_i^{2n+2}`. -/
theorem re_dotProduct_normalMoment_mulVec [Fintype α] [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) (n : ℕ) (u : α → ℂ) :
    (star u ⬝ᵥ (normalMoment M Y n *ᵥ u)).re =
      ∑ i : ι, Complex.normSq (star u ⬝ᵥ Y.col i) / (M i) ^ (2 * n + 2) := by
  have hquad : star u ⬝ᵥ (normalMoment M Y n *ᵥ u) =
      ∑ i : ι, (((1 / (M i) ^ (2 * n + 2)) : ℝ) : ℂ) *
        ((Complex.normSq (star u ⬝ᵥ Y.col i) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, normalMoment_apply, Pi.star_apply, Finset.mul_sum,
      Finset.sum_mul]
    have hswap1 :
        (∑ a : α, ∑ b : α, ∑ i : ι, star (u a) * ((((1 / (M i) ^ (2 * n + 2)) : ℝ) : ℂ) *
          Y a i * star (Y b i) * u b)) =
        ∑ i : ι, ∑ a : α, ∑ b : α, star (u a) * ((((1 / (M i) ^ (2 * n + 2)) : ℝ) : ℂ) *
          Y a i * star (Y b i) * u b) := by
      calc
        (∑ a : α, ∑ b : α, ∑ i : ι, star (u a) * ((((1 / (M i) ^ (2 * n + 2)) : ℝ) : ℂ) *
            Y a i * star (Y b i) * u b)) =
          ∑ b : α, ∑ a : α, ∑ i : ι, star (u a) * ((((1 / (M i) ^ (2 * n + 2)) : ℝ) : ℂ) *
            Y a i * star (Y b i) * u b) := Finset.sum_comm
        _ = ∑ b : α, ∑ i : ι, ∑ a : α, star (u a) * ((((1 / (M i) ^ (2 * n + 2)) : ℝ) : ℂ) *
            Y a i * star (Y b i) * u b) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : ι, ∑ b : α, ∑ a : α, star (u a) * ((((1 / (M i) ^ (2 * n + 2)) : ℝ) : ℂ) *
            Y a i * star (Y b i) * u b) := Finset.sum_comm
        _ = ∑ i : ι, ∑ a : α, ∑ b : α, star (u a) * ((((1 / (M i) ^ (2 * n + 2)) : ℝ) : ℂ) *
            Y a i * star (Y b i) * u b) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfactor :
        ∑ a : α, ∑ b : α, star (u a) * ((((1 / (M i) ^ (2 * n + 2)) : ℝ) : ℂ) *
          Y a i * star (Y b i) * u b) =
        (((1 / (M i) ^ (2 * n + 2)) : ℝ) : ℂ) *
          ((∑ b : α, star (u b) * Y b i) * star (∑ a : α, star (u a) * Y a i)) := by
      simp only [star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    rw [hfactor, Complex.star_def, Complex.mul_conj]
    rfl
  rw [hquad, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re, one_div, inv_mul_eq_div]

/-- Weighted-average representation of `eftDiagnosticDir` (`eq:EFTdiagnostic`):
`ϵ_EFT²(Q; u) = (∑_i Q² |u† y_i|² / M_i⁴) / (∑_i |u† y_i|² / M_i²)`. -/
theorem eftDiagnosticDir_eq_weighted_avg [Fintype α] [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) (Qsq : ℝ) (u : α → ℂ) :
    eftDiagnosticDir (normalMoment M Y 0) (normalMoment M Y 1) Qsq u =
      (∑ i : ι, Qsq * Complex.normSq (star u ⬝ᵥ Y.col i) / (M i) ^ 4) /
        (∑ i : ι, Complex.normSq (star u ⬝ᵥ Y.col i) / (M i) ^ 2) := by
  rw [eftDiagnosticDir_def, re_dotProduct_normalMoment_mulVec, re_dotProduct_normalMoment_mulVec]
  simp only [mul_zero, zero_add, mul_one, Nat.reduceAdd, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Two-sided mass-window bound for `eftDiagnosticDir`: if `Q² ≥ 0`, `u† B₀ u > 0`, and every
coupled sterile state (`Y.col i ≠ 0`) satisfies `x_min ≤ M_i⁻² ≤ x_max`, then
`Q² x_min ≤ ϵ_EFT²(Q; u) ≤ Q² x_max`. -/
theorem eftDiagnosticDir_bounds [Fintype α] [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) {Qsq x_min x_max : ℝ} {u : α → ℂ}
    (hQ : 0 ≤ Qsq)
    (hB₀ : 0 < (star u ⬝ᵥ (normalMoment M Y 0 *ᵥ u)).re)
    (hM_bounds : ∀ i, Y.col i ≠ 0 → x_min ≤ (M i)⁻¹ ^ 2 ∧ (M i)⁻¹ ^ 2 ≤ x_max) :
    Qsq * x_min ≤ eftDiagnosticDir (normalMoment M Y 0) (normalMoment M Y 1) Qsq u ∧
      eftDiagnosticDir (normalMoment M Y 0) (normalMoment M Y 1) Qsq u ≤ Qsq * x_max := by
  set w : ι → ℝ := fun i ↦ Complex.normSq (star u ⬝ᵥ Y.col i) / (M i) ^ 2
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦
    div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
  have hden_eq : (star u ⬝ᵥ (normalMoment M Y 0 *ᵥ u)).re = ∑ i : ι, w i := by
    simpa only [w, mul_zero, zero_add] using re_dotProduct_normalMoment_mulVec M Y 0 u
  have hnum_eq : (star u ⬝ᵥ (normalMoment M Y 1 *ᵥ u)).re = ∑ i : ι, w i * (M i)⁻¹ ^ 2 := by
    rw [re_dotProduct_normalMoment_mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [w]
    rw [inv_pow]
    have hp4 : (M i) ^ (2 * 1 + 2) = (M i) ^ 2 * (M i) ^ 2 := by ring
    rw [hp4, div_mul_eq_div_div, div_eq_mul_inv]
  have hden_pos : 0 < ∑ i : ι, w i := hden_eq ▸ hB₀
  have hsum_lo : (∑ i : ι, w i) * x_min ≤ ∑ i : ι, w i * (M i)⁻¹ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hy : Y.col i = 0
    · have hw0 : w i = 0 := by simp [w, hy]
      simp [hw0]
    · exact mul_le_mul_of_nonneg_left (hM_bounds i hy).1 (hw_nonneg i)
  have hsum_hi : ∑ i : ι, w i * (M i)⁻¹ ^ 2 ≤ (∑ i : ι, w i) * x_max := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hy : Y.col i = 0
    · have hw0 : w i = 0 := by simp [w, hy]
      simp [hw0]
    · exact mul_le_mul_of_nonneg_left (hM_bounds i hy).2 (hw_nonneg i)
  rw [eftDiagnosticDir_def, hden_eq, hnum_eq]
  constructor
  · rw [le_div_iff₀ hden_pos]
    calc
      Qsq * x_min * ∑ i : ι, w i = Qsq * ((∑ i : ι, w i) * x_min) := by ring
      _ ≤ Qsq * ∑ i : ι, w i * (M i)⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hsum_lo hQ
  · rw [div_le_iff₀ hden_pos]
    calc
      Qsq * ∑ i : ι, w i * (M i)⁻¹ ^ 2 ≤ Qsq * ((∑ i : ι, w i) * x_max) :=
        mul_le_mul_of_nonneg_left hsum_hi hQ
      _ = Qsq * x_max * ∑ i : ι, w i := by ring

/-- Positive-semidefinite square-root conjugated operator `B₀^{+/2} B₁ B₀^{+/2}` appearing in
the global EFT validity diagnostic (`eq:EFTglobal`). -/
def eftGlobalOp [Fintype α] [DecidableEq α] (B₀ B₁ : Matrix α α ℂ) : Matrix α α ℂ :=
  CFC.sqrt B₀.hermitianPseudoInverse * B₁ * CFC.sqrt B₀.hermitianPseudoInverse

/-- Definitional characterization of `eftGlobalOp`. -/
theorem eftGlobalOp_def [Fintype α] [DecidableEq α] (B₀ B₁ : Matrix α α ℂ) :
    eftGlobalOp B₀ B₁ =
      CFC.sqrt B₀.hermitianPseudoInverse * B₁ * CFC.sqrt B₀.hermitianPseudoInverse :=
  rfl

/-- When `B₁` is Hermitian, `eftGlobalOp B₀ B₁` is Hermitian. -/
theorem isHermitian_eftGlobalOp [Fintype α] [DecidableEq α]
    (B₀ : Matrix α α ℂ) {B₁ : Matrix α α ℂ} (hB₁ : B₁.IsHermitian) :
    (eftGlobalOp B₀ B₁).IsHermitian :=
  Matrix.isHermitian_sqrt_mul_mul_sqrt B₀.hermitianPseudoInverse hB₁

/-- Global sufficient EFT validity diagnostic `ϵ_EFT²(Q) = Q² λ_max(B₀^{+/2} B₁ B₀^{+/2})`
(`eq:EFTglobal`). -/
def eftDiagnosticGlobal [Fintype α] [DecidableEq α] [Nonempty α]
    (B₀ B₁ : Matrix α α ℂ) (Qsq : ℝ) (hOp : (eftGlobalOp B₀ B₁).IsHermitian) : ℝ :=
  Qsq * hOp.maxEigenvalue

/-- Definitional characterization of `eftDiagnosticGlobal`. -/
theorem eftDiagnosticGlobal_def [Fintype α] [DecidableEq α] [Nonempty α]
    (B₀ B₁ : Matrix α α ℂ) (Qsq : ℝ) (hOp : (eftGlobalOp B₀ B₁).IsHermitian) :
    eftDiagnosticGlobal B₀ B₁ Qsq hOp = Qsq * hOp.maxEigenvalue :=
  rfl

private lemma cfc_sqrt_mul_cfc_sqrt_pseudoInverse [Fintype α] [DecidableEq α]
    {B₀ : Matrix α α ℂ} (hB₀ : B₀.PosSemidef) :
    CFC.sqrt B₀ * CFC.sqrt B₀.hermitianPseudoInverse = B₀.hermitianRangeProj := by
  have hB₀_plus : B₀.hermitianPseudoInverse.PosSemidef :=
    Matrix.posSemidef_hermitianPseudoInverse hB₀
  have hfin : (spectrum ℝ B₀).Finite := B₀.finite_real_spectrum
  have hcont_sqrt : ContinuousOn Real.sqrt (spectrum ℝ B₀) := hfin.continuousOn _
  have hcont_inv : ContinuousOn (fun x : ℝ ↦ x⁻¹) (spectrum ℝ B₀) := hfin.continuousOn _
  have hcont_sqrt_inv : ContinuousOn Real.sqrt ((fun x : ℝ ↦ x⁻¹) '' spectrum ℝ B₀) :=
    (hfin.image _).continuousOn _
  have hcont_comp : ContinuousOn (fun x : ℝ ↦ Real.sqrt x⁻¹) (spectrum ℝ B₀) :=
    hfin.continuousOn _
  have hS_eq : CFC.sqrt B₀.hermitianPseudoInverse = cfc (fun x : ℝ ↦ Real.sqrt x⁻¹) B₀ := by
    rw [Matrix.cfc_sqrt_eq_cfc_real_sqrt hB₀_plus, Matrix.hermitianPseudoInverse_def,
      ← cfc_comp' Real.sqrt (fun x : ℝ ↦ x⁻¹) B₀ hcont_sqrt_inv hcont_inv]
  rw [Matrix.cfc_sqrt_eq_cfc_real_sqrt hB₀, hS_eq,
    ← cfc_mul Real.sqrt (fun x : ℝ ↦ Real.sqrt x⁻¹) B₀ hcont_sqrt hcont_comp,
    Matrix.hermitianRangeProj_eq_cfc_indicator hB₀.isHermitian]
  refine cfc_congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hB₀.nonneg hx
  by_cases hx_eq : x = 0
  · subst hx_eq; simp
  · rw [Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr hx_eq), Pi.one_apply,
      ← Real.sqrt_mul hx0, mul_inv_cancel₀ hx_eq, Real.sqrt_one]

private lemma cfc_sqrt_pseudoInverse_mul_cfc_sqrt [Fintype α] [DecidableEq α]
    {B₀ : Matrix α α ℂ} (hB₀ : B₀.PosSemidef) :
    CFC.sqrt B₀.hermitianPseudoInverse * CFC.sqrt B₀ = B₀.hermitianRangeProj := by
  have hS : (CFC.sqrt B₀.hermitianPseudoInverse).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B₀.hermitianPseudoInverse)).isHermitian
  have hT : (CFC.sqrt B₀).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B₀)).isHermitian
  have hP : B₀.hermitianRangeProj.IsHermitian := Matrix.isHermitian_hermitianRangeProj B₀
  calc
    CFC.sqrt B₀.hermitianPseudoInverse * CFC.sqrt B₀ =
        (CFC.sqrt B₀.hermitianPseudoInverse)ᴴ * (CFC.sqrt B₀)ᴴ := by rw [hS.eq, hT.eq]
    _ = (CFC.sqrt B₀ * CFC.sqrt B₀.hermitianPseudoInverse)ᴴ := (Matrix.conjTranspose_mul _ _).symm
    _ = B₀.hermitianRangeProjᴴ := by rw [cfc_sqrt_mul_cfc_sqrt_pseudoInverse hB₀]
    _ = B₀.hermitianRangeProj := hP.eq

private lemma re_inner_toLp_eq_re_dotProduct [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (v : α → ℂ) :
    RCLike.re ⟪WithLp.toLp 2 v, A.toEuclideanLin (WithLp.toLp 2 v)⟫_ℂ =
      (star v ⬝ᵥ (A *ᵥ v)).re := by
  rw [PiLp.inner_apply, RCLike.re_to_complex, Complex.re_sum, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change (((A *ᵥ v) a) * star (v a)).re = (star (v a) * (A *ᵥ v) a).re
  rw [mul_comm]

private lemma norm_sq_toLp_eq_re_dotProduct [Fintype α] (v : α → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ α)‖ ^ 2 = (star v ⬝ᵥ v).re := by
  have hnorm : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ α)‖ ^ 2 = ∑ a : α, ‖v a‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v : EuclideanSpace ℂ α)
  rw [hnorm, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change ‖v a‖ ^ 2 = (star (v a) * v a).re
  rw [← Complex.normSq_eq_norm_sq, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma dotProduct_hermitian_mulVec_left [Fintype α] {H : Matrix α α ℂ}
    (hH : H.IsHermitian) (x y : α → ℂ) :
    star (H *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (H *ᵥ y) := by
  have hH_entry : ∀ a b, star (H a b) = H b a := fun a b ↦ congrFun (congrFun hH b) a
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, hH_entry,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Global domination of the directional EFT diagnostic (`eq:EFTdiagnostic` ≤ `eq:EFTglobal`):
for `0 ≤ Qsq`, `B₀.PosSemidef`, `B₁.IsHermitian`, and any active-flavor direction `u` supported
on the range of `B₀` (`B₀.hermitianRangeProj *ᵥ u = u` and `0 < (u† B₀ u).re`),
`eftDiagnosticDir B₀ B₁ Qsq u ≤ eftDiagnosticGlobal B₀ B₁ Qsq hOp`. -/
theorem eftDiagnosticDir_le_eftDiagnosticGlobal [Fintype α] [DecidableEq α] [Nonempty α]
    {B₀ B₁ : Matrix α α ℂ} {Qsq : ℝ} {u : α → ℂ}
    (hQ : 0 ≤ Qsq) (hB₀ : B₀.PosSemidef) (hB₁ : B₁.IsHermitian)
    (hu_range : B₀.hermitianRangeProj *ᵥ u = u)
    (hu_pos : 0 < (star u ⬝ᵥ (B₀ *ᵥ u)).re)
    (hOp : (eftGlobalOp B₀ B₁).IsHermitian := isHermitian_eftGlobalOp B₀ hB₁) :
    eftDiagnosticDir B₀ B₁ Qsq u ≤ eftDiagnosticGlobal B₀ B₁ Qsq hOp := by
  set S : Matrix α α ℂ := CFC.sqrt B₀.hermitianPseudoInverse
  set T : Matrix α α ℂ := CFC.sqrt B₀
  set v : α → ℂ := T *ᵥ u
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B₀.hermitianPseudoInverse)).isHermitian
  have hT_herm : T.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B₀)).isHermitian
  have hSv : S *ᵥ v = u := by
    calc
      S *ᵥ (T *ᵥ u) = (S * T) *ᵥ u := Matrix.mulVec_mulVec u S T
      _ = B₀.hermitianRangeProj *ᵥ u := by rw [cfc_sqrt_pseudoInverse_mul_cfc_sqrt hB₀]
      _ = u := hu_range
  have hv_norm : (star v ⬝ᵥ v).re = (star u ⬝ᵥ (B₀ *ᵥ u)).re := by
    have hdot : star v ⬝ᵥ v = star u ⬝ᵥ (B₀ *ᵥ u) := by
      calc
        star (T *ᵥ u) ⬝ᵥ (T *ᵥ u) = star u ⬝ᵥ (T *ᵥ (T *ᵥ u)) :=
          dotProduct_hermitian_mulVec_left hT_herm u (T *ᵥ u)
        _ = star u ⬝ᵥ ((T * T) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
        _ = star u ⬝ᵥ (B₀ *ᵥ u) := by rw [CFC.sqrt_mul_sqrt_self B₀ hB₀.nonneg]
    rw [hdot]
  have hquad_eq : (star u ⬝ᵥ (B₁ *ᵥ u)).re = (star v ⬝ᵥ (eftGlobalOp B₀ B₁ *ᵥ v)).re := by
    have hdot : star v ⬝ᵥ (eftGlobalOp B₀ B₁ *ᵥ v) = star u ⬝ᵥ (B₁ *ᵥ u) := by
      calc
        star v ⬝ᵥ ((S * B₁ * S) *ᵥ v) = star v ⬝ᵥ (S *ᵥ (B₁ *ᵥ (S *ᵥ v))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = star v ⬝ᵥ (S *ᵥ (B₁ *ᵥ u)) := by rw [hSv]
        _ = star (S *ᵥ v) ⬝ᵥ (B₁ *ᵥ u) :=
          (dotProduct_hermitian_mulVec_left hS_herm v (B₁ *ᵥ u)).symm
        _ = star u ⬝ᵥ (B₁ *ᵥ u) := by rw [hSv]
    rw [hdot]
  have hrayleigh : (star v ⬝ᵥ (eftGlobalOp B₀ B₁ *ᵥ v)).re ≤
      hOp.maxEigenvalue * (star v ⬝ᵥ v).re := by
    have hspec := hOp.re_inner_le_maxEigenvalue_mul_norm_sq (WithLp.toLp 2 v)
    rwa [re_inner_toLp_eq_re_dotProduct, norm_sq_toLp_eq_re_dotProduct] at hspec
  rw [eftDiagnosticDir_def, eftDiagnosticGlobal_def, div_le_iff₀ hu_pos, hquad_eq, ← hv_norm]
  calc
    Qsq * (star v ⬝ᵥ (eftGlobalOp B₀ B₁ *ᵥ v)).re ≤
        Qsq * (hOp.maxEigenvalue * (star v ⬝ᵥ v).re) :=
      mul_le_mul_of_nonneg_left hrayleigh hQ
    _ = Qsq * hOp.maxEigenvalue * (star v ⬝ᵥ v).re := by ring

end EFTDiagnostics

/-! ### 4. Full Takagi Diagonalization, Active Sum Rule, and Anomalous Propagator -/

section FullTakagi

variable {α ι : Type*}

/-- Exact mass-weighted active sum rule (Section 9.4): when the full neutral-fermion seesaw mass
matrix `seesawMassMatrix m_D M_R` is Takagi diagonalized as `Uᵀ ℳ U = diag(m)` with unitary `U`,
the vanishing active--active block `ℳ_{a,b} = 0` forces `∑_k U_{a,k} U_{b,k} m_k = 0`. -/
theorem fullTakagi_active_sum_rule [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {m_D : Matrix α ι ℂ} {M_R : Matrix ι ι ℂ}
    {U : Matrix (α ⊕ ι) (α ⊕ ι) ℂ} {m : α ⊕ ι → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (α ⊕ ι) ℂ)
    (hTakagi : Uᵀ * seesawMassMatrix m_D M_R * U = Matrix.diagonal (fun k ↦ (m k : ℂ)))
    (a b : α) :
    ∑ k : α ⊕ ι, U (Sum.inl a) k * U (Sum.inl b) k * (m k : ℂ) = 0 := by
  have hM := (takagi_iff hU (seesawMassMatrix m_D M_R) m).mp hTakagi
  have hentry := congrFun (congrFun hM (Sum.inl a)) (Sum.inl b)
  have hzero : seesawMassMatrix m_D M_R (Sum.inl a) (Sum.inl b) = 0 := rfl
  rw [hzero] at hentry
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply] at hentry
  have hconj := congrArg star hentry
  simp only [star_zero, star_sum, star_mul, Complex.star_def, starRingEnd_self_apply] at hconj
  refine Eq.trans ?_ hconj.symm
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte, Complex.conj_ofReal]; ring
  · intro j _ hjk
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk), map_zero, zero_mul]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Active--active anomalous propagator (`eq:fullanprop` in Euclidean momentum `p² = -Q²`):
`ℱ_{ab}(Q²) = ∑_k U_{a,k} U_{b,k} m_k / (Q² + m_k²)`. -/
def fullAnomalousPropagator [Fintype α] [Fintype ι]
    (U : Matrix (α ⊕ ι) (α ⊕ ι) ℂ) (m : α ⊕ ι → ℝ) (Qsq : ℝ) (a b : α) : ℂ :=
  ∑ k : α ⊕ ι, U (Sum.inl a) k * U (Sum.inl b) k * (((m k / (Qsq + (m k) ^ 2)) : ℝ) : ℂ)

/-- Definitional characterization of `fullAnomalousPropagator`. -/
theorem fullAnomalousPropagator_def [Fintype α] [Fintype ι]
    (U : Matrix (α ⊕ ι) (α ⊕ ι) ℂ) (m : α ⊕ ι → ℝ) (Qsq : ℝ) (a b : α) :
    fullAnomalousPropagator U m Qsq a b =
      ∑ k : α ⊕ ι, U (Sum.inl a) k * U (Sum.inl b) k * (((m k / (Qsq + (m k) ^ 2)) : ℝ) : ℂ) :=
  rfl

/-- `fullAnomalousPropagator` is symmetric in the active flavor indices `a, b`. -/
theorem fullAnomalousPropagator_transpose [Fintype α] [Fintype ι]
    (U : Matrix (α ⊕ ι) (α ⊕ ι) ℂ) (m : α ⊕ ι → ℝ) (Qsq : ℝ) (a b : α) :
    fullAnomalousPropagator U m Qsq a b = fullAnomalousPropagator U m Qsq b a := by
  simp only [fullAnomalousPropagator_def]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Equivalence between `Unit ⊕ Unit` and `Fin 2`. -/
def unitSumEquivFinTwo : Unit ⊕ Unit ≃ Fin 2 where
  toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  invFun := ![Sum.inl (), Sum.inr ()]
  left_inv x := by cases x with | inl u => cases u; rfl | inr u => cases u; rfl
  right_inv i := by fin_cases i <;> rfl

/-- The one-generation seesaw mass matrix on `Unit ⊕ Unit`. -/
def oneGenSeesawMassMatrix (m_D M : ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
  seesawMassMatrix (fun _ _ ↦ (m_D : ℂ)) (fun _ _ ↦ (M : ℂ))

/-- The one-generation Takagi unitary matrix lifted to `Unit ⊕ Unit`. -/
def oneGenTakagiUnitSum (m_D M : ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
  (oneGenTakagiMatrix m_D M).submatrix unitSumEquivFinTwo unitSumEquivFinTwo

/-- The pair of positive Takagi masses `(m_ℓ, m_h)` indexed by `Unit ⊕ Unit`. -/
def oneGenTakagiMasses (m_D M : ℝ) : Unit ⊕ Unit → ℝ :=
  Sum.elim (fun _ ↦ oneGenLightMass m_D M) (fun _ ↦ oneGenHeavyMass m_D M)

private lemma oneGenSeesawMassMatrix_eq_submatrix (m_D M : ℝ) :
    oneGenSeesawMassMatrix m_D M =
      ((oneGenMassMatrix m_D M).map Complex.ofReal).submatrix
        unitSumEquivFinTwo unitSumEquivFinTwo := by
  ext i j
  cases i with
  | inl u => cases u; cases j with
    | inl v =>
      cases v
      change (0 : ℂ) = (oneGenMassMatrix m_D M 0 0 : ℂ)
      simp
    | inr v =>
      cases v
      change (m_D : ℂ) = (oneGenMassMatrix m_D M 0 1 : ℂ)
      simp
  | inr u => cases u; cases j with
    | inl v =>
      cases v
      change (m_D : ℂ) = (oneGenMassMatrix m_D M 1 0 : ℂ)
      simp
    | inr v =>
      cases v
      change (M : ℂ) = (oneGenMassMatrix m_D M 1 1 : ℂ)
      simp

/-- `oneGenTakagiUnitSum m_D M` is unitary for `0 < m_D`. -/
theorem oneGenTakagiUnitSum_mem_unitaryGroup {m_D M : ℝ} (hm : 0 < m_D) :
    oneGenTakagiUnitSum m_D M ∈ Matrix.unitaryGroup (Unit ⊕ Unit) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hmul := (Matrix.mem_unitaryGroup_iff).mp (oneGenTakagiMatrix_mem_unitaryGroup (M := M) hm)
  rw [Matrix.star_eq_conjTranspose] at hmul
  ext i j
  have hij := congrFun (congrFun hmul (unitSumEquivFinTwo i)) (unitSumEquivFinTwo j)
  have hsub : (oneGenTakagiUnitSum m_D M * (oneGenTakagiUnitSum m_D M)ᴴ) i j =
      (oneGenTakagiMatrix m_D M * (oneGenTakagiMatrix m_D M)ᴴ)
        (unitSumEquivFinTwo i) (unitSumEquivFinTwo j) := by
    simp only [oneGenTakagiUnitSum, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply]
    exact Fintype.sum_equiv unitSumEquivFinTwo _ _ (fun _ ↦ rfl)
  rw [hsub, hij]
  simp only [Matrix.one_apply, Equiv.apply_eq_iff_eq]

/-- `oneGenTakagiUnitSum m_D M` Takagi-diagonalizes `oneGenSeesawMassMatrix m_D M` to
`oneGenTakagiMasses m_D M`. -/
theorem oneGenTakagiUnitSum_diag {m_D M : ℝ} (hm : 0 < m_D) :
    (oneGenTakagiUnitSum m_D M)ᵀ * oneGenSeesawMassMatrix m_D M * oneGenTakagiUnitSum m_D M =
      Matrix.diagonal (fun k ↦ (oneGenTakagiMasses m_D M k : ℂ)) := by
  have hdiag := oneGenTakagiMatrix_diag (M := M) hm
  ext i j
  have hij := congrFun (congrFun hdiag (unitSumEquivFinTwo i)) (unitSumEquivFinTwo j)
  have hsub : ((oneGenTakagiUnitSum m_D M)ᵀ * oneGenSeesawMassMatrix m_D M *
      oneGenTakagiUnitSum m_D M) i j =
      ((oneGenTakagiMatrix m_D M)ᵀ * (oneGenMassMatrix m_D M).map Complex.ofReal *
        oneGenTakagiMatrix m_D M) (unitSumEquivFinTwo i) (unitSumEquivFinTwo j) := by
    rw [oneGenSeesawMassMatrix_eq_submatrix]
    simp only [oneGenTakagiUnitSum, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply]
    rw [← Fintype.sum_equiv unitSumEquivFinTwo _ _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Fintype.sum_equiv unitSumEquivFinTwo _ _ (fun _ ↦ rfl)]
  rw [hsub, hij]
  by_cases hik : i = j
  · subst hik
    cases i with
    | inl u => cases u; simp [unitSumEquivFinTwo, oneGenTakagiMasses]
    | inr u => cases u; simp [unitSumEquivFinTwo, oneGenTakagiMasses]
  · have hne : unitSumEquivFinTwo i ≠ unitSumEquivFinTwo j := unitSumEquivFinTwo.injective.ne hik
    simp [hik, hne]

/-- Exact mass-weighted sum rule in the one-generation benchmark:
`U_{0,0}² m_ℓ + U_{0,1}² m_h = 0`. -/
theorem oneGen_active_sum_rule {m_D M : ℝ} (hm : 0 < m_D) :
    oneGenTakagiMatrix m_D M 0 0 ^ 2 * (oneGenLightMass m_D M : ℂ) +
      oneGenTakagiMatrix m_D M 0 1 ^ 2 * (oneGenHeavyMass m_D M : ℂ) = 0 := by
  have hsum := fullTakagi_active_sum_rule (oneGenTakagiUnitSum_mem_unitaryGroup (M := M) hm)
    (oneGenTakagiUnitSum_diag hm) () ()
  simpa only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    oneGenTakagiUnitSum, Matrix.submatrix_apply, unitSumEquivFinTwo, Equiv.coe_fn_mk,
    Sum.elim_inl, Sum.elim_inr, oneGenTakagiMasses, sq] using hsum

private lemma oneGenTakagiMatrix_zero_zero (m_D M : ℝ) :
    oneGenTakagiMatrix m_D M 0 0 =
      (((Real.sqrt (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2))⁻¹ *
        oneGenHeavyMass m_D M : ℝ) : ℂ) * Complex.I := by
  change (((Real.sqrt (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2))⁻¹ •
      Matrix.of ![![oneGenHeavyMass m_D M, m_D], ![-m_D, oneGenHeavyMass m_D M]]).map
        Complex.ofReal * Matrix.diagonal ![Complex.I, 1]) 0 0 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma oneGenTakagiMatrix_zero_one (m_D M : ℝ) :
    oneGenTakagiMatrix m_D M 0 1 =
      (((Real.sqrt (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2))⁻¹ * m_D : ℝ) : ℂ) := by
  change (((Real.sqrt (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2))⁻¹ •
      Matrix.of ![![oneGenHeavyMass m_D M, m_D], ![-m_D, oneGenHeavyMass m_D M]]).map
        Complex.ofReal * Matrix.diagonal ![Complex.I, 1]) 0 1 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Despite the exact mass-weighted cancellation `U_{0,0}² m_ℓ + U_{0,1}² m_h = 0`, the unequal
Euclidean propagator denominators leave `fullAnomalousPropagator` equal to
`-m_D² M / ((Q² + m_ℓ²)(Q² + m_h²))` and strictly nonzero for `0 < m_D`, `0 < M`, and `0 ≤ Qsq`. -/
theorem oneGen_fullAnomalousPropagator_eq_and_ne_zero {m_D M Qsq : ℝ}
    (hm : 0 < m_D) (hM : 0 < M) (hQ : 0 ≤ Qsq) :
    fullAnomalousPropagator (oneGenTakagiUnitSum m_D M) (oneGenTakagiMasses m_D M) Qsq () () =
        ((-(m_D ^ 2 * M /
          ((Qsq + (oneGenLightMass m_D M) ^ 2) *
            (Qsq + (oneGenHeavyMass m_D M) ^ 2))) : ℝ) : ℂ) ∧
      fullAnomalousPropagator (oneGenTakagiUnitSum m_D M) (oneGenTakagiMasses m_D M)
        Qsq () () ≠ 0 := by
  set mℓ := oneGenLightMass m_D M
  set mh := oneGenHeavyMass m_D M
  set n := Real.sqrt (mh ^ 2 + m_D ^ 2)
  have hn_pos : 0 < n := by positivity
  have hnsq : n ^ 2 = mh ^ 2 + m_D ^ 2 := Real.sq_sqrt (by positivity)
  have hprod : mℓ * mh = m_D ^ 2 := oneGenLightMass_mul_heavyMass m_D M
  have hdiff : mh - mℓ = M := oneGenHeavyMass_sub_lightMass m_D M
  have hmℓ_pos : 0 < mℓ := oneGenLightMass_pos hm hM
  have hmh_pos : 0 < mh := oneGenHeavyMass_pos hm hM
  have hdenℓ : 0 < Qsq + mℓ ^ 2 := by positivity
  have hdenh : 0 < Qsq + mh ^ 2 := by positivity
  have hU00 : oneGenTakagiMatrix m_D M 0 0 = ((n⁻¹ * mh : ℝ) : ℂ) * Complex.I :=
    oneGenTakagiMatrix_zero_zero m_D M
  have hU01 : oneGenTakagiMatrix m_D M 0 1 = ((n⁻¹ * m_D : ℝ) : ℂ) :=
    oneGenTakagiMatrix_zero_one m_D M
  have hexpand :
      fullAnomalousPropagator (oneGenTakagiUnitSum m_D M) (oneGenTakagiMasses m_D M) Qsq () () =
        oneGenTakagiMatrix m_D M 0 0 * oneGenTakagiMatrix m_D M 0 0 *
            (((mℓ / (Qsq + mℓ ^ 2)) : ℝ) : ℂ) +
          oneGenTakagiMatrix m_D M 0 1 * oneGenTakagiMatrix m_D M 0 1 *
            (((mh / (Qsq + mh ^ 2)) : ℝ) : ℂ) := by
    rw [fullAnomalousPropagator_def, Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, oneGenTakagiUnitSum,
      Matrix.submatrix_apply, unitSumEquivFinTwo, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
      oneGenTakagiMasses, mℓ, mh]
  have hreal_id :
      -(n⁻¹ * mh) ^ 2 * (mℓ / (Qsq + mℓ ^ 2)) + (n⁻¹ * m_D) ^ 2 * (mh / (Qsq + mh ^ 2)) =
        -(m_D ^ 2 * M / ((Qsq + mℓ ^ 2) * (Qsq + mh ^ 2))) := by
    have hnum_factor :
        -(mh ^ 2 * mℓ * (Qsq + mh ^ 2)) + m_D ^ 2 * mh * (Qsq + mℓ ^ 2) =
          -(m_D ^ 2 * M * (mh ^ 2 + m_D ^ 2)) := by
      have hid1 : -(mh ^ 2 * mℓ * (Qsq + mh ^ 2)) =
          -(mh * m_D ^ 2 * (Qsq + mh ^ 2)) := by
        linear_combination -(mh * (Qsq + mh ^ 2)) * hprod
      have hid2 : -(mh * m_D ^ 2 * (Qsq + mh ^ 2)) + m_D ^ 2 * mh * (Qsq + mℓ ^ 2) =
          -(m_D ^ 2 * (mh - mℓ) * (mh ^ 2 + mh * mℓ)) := by ring
      have hid3 : -(m_D ^ 2 * (mh - mℓ) * (mh ^ 2 + mh * mℓ)) =
          -(m_D ^ 2 * M * (mh ^ 2 + m_D ^ 2)) := by
        linear_combination -(m_D ^ 2 * (mh ^ 2 + mh * mℓ)) * hdiff - m_D ^ 2 * M * hprod
      linarith
    have hn_ne : n ≠ 0 := hn_pos.ne'
    have hdenℓ_ne : Qsq + mℓ ^ 2 ≠ 0 := hdenℓ.ne'
    have hdenh_ne : Qsq + mh ^ 2 ≠ 0 := hdenh.ne'
    field_simp [hn_ne, hdenℓ_ne, hdenh_ne]
    rw [hnsq]
    linarith
  have heq :
      fullAnomalousPropagator (oneGenTakagiUnitSum m_D M) (oneGenTakagiMasses m_D M) Qsq () () =
        ((-(m_D ^ 2 * M / ((Qsq + mℓ ^ 2) * (Qsq + mh ^ 2))) : ℝ) : ℂ) := by
    rw [hexpand, hU00, hU01]
    have hI : (((n⁻¹ * mh : ℝ) : ℂ) * Complex.I) * (((n⁻¹ * mh : ℝ) : ℂ) * Complex.I) =
        (((-(n⁻¹ * mh) ^ 2 : ℝ)) : ℂ) := by
      calc
        (((n⁻¹ * mh : ℝ) : ℂ) * Complex.I) * (((n⁻¹ * mh : ℝ) : ℂ) * Complex.I) =
            (((n⁻¹ * mh : ℝ) : ℂ) * ((n⁻¹ * mh : ℝ) : ℂ)) * (Complex.I * Complex.I) := by ring
        _ = (((n⁻¹ * mh : ℝ) : ℂ) * ((n⁻¹ * mh : ℝ) : ℂ)) * (-1) := by rw [Complex.I_mul_I]
        _ = (((-(n⁻¹ * mh) ^ 2 : ℝ)) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_neg,
              ← Complex.ofReal_mul]
            congr 1; ring
    rw [hI, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add]
    congr 1
    calc
      -(n⁻¹ * mh) ^ 2 * (mℓ / (Qsq + mℓ ^ 2)) +
          n⁻¹ * m_D * (n⁻¹ * m_D) * (mh / (Qsq + mh ^ 2)) =
        -(n⁻¹ * mh) ^ 2 * (mℓ / (Qsq + mℓ ^ 2)) + (n⁻¹ * m_D) ^ 2 * (mh / (Qsq + mh ^ 2)) := by
          ring
      _ = -(m_D ^ 2 * M / ((Qsq + mℓ ^ 2) * (Qsq + mh ^ 2))) := hreal_id
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : 0 < m_D ^ 2 * M / ((Qsq + mℓ ^ 2) * (Qsq + mh ^ 2)) := by positivity
  exact Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hpos.ne')

end FullTakagi

end Papers.arxiv_2609_00888
