module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Papers.arxiv_2603_00419.BlockSplittings

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Block Preconditioner Implementation Solvers and Regularized Shifted Gram Conditioning

This module formalizes the step-by-step block triangular implementation solvers for the four
inexact block-splitting preconditioners `IBS1`–`IBS4`, together with the shifted Gram choice
`Phat = α • 1 + A₁ᵀ * A₁`, its spectral condition-number calculus, normalized conditioning bounds,
and practical spectral-norm-squared and `1`-norm-squared shift parameters.

## Main declarations

- **Block preconditioner solvers (`M_i z = r`)**:
  `ibs1Solve`–`ibs4Solve`,
  `ibs1M_mulVec_vec3_eq_vec3_iff`–`ibs4M_mulVec_vec3_eq_vec3_iff`,
  `vec3_eq_ibs1Solve_iff`–`vec3_eq_ibs4Solve_iff`,
  `ibs1M_mulVec_ibs1Solve`–`ibs4M_mulVec_ibs4Solve_of_posDef`,
  `ibs1M_mulVec_eq_vec3_iff`–`ibs4M_mulVec_eq_vec3_iff_of_posDef`,
  `ibs1Solve_eq_inv_mulVec`–`ibs4Solve_eq_inv_mulVec_of_posDef`.
- **Regularized shifted Gram matrix `α • 1 + A₁ᵀ * A₁`**:
  `ibsShiftedGram`, `ibsShiftedGram_zero`, `ibsShiftedGram_one`,
  `ibsShiftedGram_sub_transpose_mul_self`, `isSymm_ibsShiftedGram`,
  `ibsShiftedGram_transpose`, `posDef_ibsShiftedGram`,
  `isUnit_ibsShiftedGram`, `posDef_ibsShiftedGram_sub`,
  `posSemidef_ibsShiftedGram_sub`, `posSemidef_ibsShiftedGram_sub_of_nonneg`.
- **Spectral conditioning of diagonal shifts `α • 1 + P` and `ibsShiftedGram α A₁`**:
  `PosDef.smul_one_add`, `IsSymm.minEigenvalue_smul_one_add`,
  `IsSymm.maxEigenvalue_smul_one_add`, `IsSymm.isLeast_spectrum_minEigenvalue`,
  `IsSymm.isGreatest_spectrum_maxEigenvalue`,
  `PosDef.l2CondNumber_eq_spectralCond`, `PosDef.one_lt_l2CondNumber_iff`,
  `PosDef.spectralCond_smul_one_add`, `PosDef.l2CondNumber_smul_one_add`,
  `PosDef.l2CondNumber_smul_one_add_le`,
  `PosDef.l2CondNumber_smul_one_add_lt_iff_minEigenvalue_lt_maxEigenvalue`,
  `PosDef.l2CondNumber_smul_one_add_lt_iff_one_lt_l2CondNumber`,
  `PosDef.l2CondNumber_smul_one_add_of_maxEigenvalue_eq_one`,
  `PosDef.l2CondNumber_smul_one_add_lt_of_maxEigenvalue_le_one`,
  `PosDef.l2CondNumber_one_fifth_smul_one_add_lt_six`,
  `maxEigenvalue_transpose_mul_self`, `l2CondNumber_ibsShiftedGram`,
  `l2CondNumber_ibsShiftedGram_one_fifth_lt_six_of_ils_posDef`.
- **Practical norm-squared shift choices (`‖A₁‖ ^ 2` and `A₁.l1OpNorm ^ 2`) and `Fin 2` witnesses**:
  `nonempty_row_of_posDef_transpose_mul_self`, `nonempty_row_of_ils_posDef`,
  `l2_opNorm_sq_pos_of_posDef_transpose_mul_self`, `l2_opNorm_sq_pos_of_ils_posDef`,
  `l1OpNorm_sq_pos_of_posDef_transpose_mul_self`, `l1OpNorm_sq_pos_of_ils_posDef`,
  `posDef_ibsShiftedGram_l2_opNorm_sq`,
  `posDef_ibsShiftedGram_l1OpNorm_sq_sub_of_ils_posDef`,
  `l2CondNumber_ibsShiftedGram_l2_opNorm_sq_lt_two_of_ils_posDef`,
  `ibsShiftedGram_l1OpNorm_sq_of_eq_one`,
  `ibsShiftedGram_l1OpNorm_sq_eq_one_add_of_eq_one`,
  `l2CondNumber_ibsShiftedGram_eq_one_witness_fin_two`,
  `l2CondNumber_ibsShiftedGram_lt_witness_fin_two`.

## Source correspondence

Corresponds to Mohaddese Kaveh Shaldehi and Davod Khojasteh Salkuyeh, *"Inexact versions of
several block-splitting preconditioners for indefinite least squares problems"*
(`arXiv:2603.00419`):
- Section 2 (`\label{sec.2}`), Subsection 2.2 (Implementation details, Algorithms 1–4):
  `ibs1Solve`–`ibs4Solve`,
  `ibs1M_mulVec_vec3_eq_vec3_iff`–`ibs4Solve_eq_inv_mulVec_of_posDef`.
- Section 2 (`\label{sec.2}`), Subsection 2.3 (Choosing the matrix `\hat{P}`):
  `ibsShiftedGram`–`posSemidef_ibsShiftedGram_sub`,
  `PosDef.smul_one_add`, `IsSymm.minEigenvalue_smul_one_add`,
  `PosDef.l2CondNumber_eq_spectralCond`, `PosDef.l2CondNumber_smul_one_add`,
  `l2CondNumber_ibsShiftedGram_one_fifth_lt_six_of_ils_posDef`,
  `l2_opNorm_sq_pos_of_ils_posDef`,
  `l2CondNumber_ibsShiftedGram_l2_opNorm_sq_lt_two_of_ils_posDef`.
- Section 4 (`\label{sec.4}`), `\alpha = \|A_1\|_1^2` and Example `\label{ex:tols_model}`:
  `l1OpNorm_sq_pos_of_ils_posDef`, `posDef_ibsShiftedGram_l1OpNorm_sq_of_ils_posDef`,
  `ibsShiftedGram_l1OpNorm_sq_eq_one_add_of_eq_one`.
-/
public section

namespace Papers.arxiv_2603_00419

open Matrix

/-! ### 1. Step-by-Step Block Solvers for `M_i z = r` -/

section BlockSolverDefs
variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₂] [DecidableEq ι₂]

/-- Step-by-step block solver `z = (r₁; Phat⁻¹ r₂; r₃)` for `ibs1M ι₁ ι₃ Phat *ᵥ z = r`. -/
noncomputable def ibs1Solve (Phat : Matrix ι₂ ι₂ ℝ)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ := vec3 r₁ (Phat⁻¹ *ᵥ r₂) r₃
/-- Step-by-step block solver `z = (r₁; Phat⁻¹ (r₂ - A₂ᵀ r₃); r₃)` for
`ibs2M ι₁ A₂ Phat *ᵥ z = r`. -/
noncomputable def ibs2Solve [Fintype ι₃] (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ :=
  vec3 r₁ (Phat⁻¹ *ᵥ (r₂ - A₂ᵀ *ᵥ r₃)) r₃
/-- Step-by-step block solver `z₂ = Phat⁻¹ r₂`, `z = (r₁ - A₁ z₂; z₂; r₃)` for
`ibs3M ι₃ A₁ Phat *ᵥ z = r`. -/
noncomputable def ibs3Solve (A₁ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ :=
  let z₂ := Phat⁻¹ *ᵥ r₂
  vec3 (r₁ - A₁ *ᵥ z₂) z₂ r₃
/-- Step-by-step block solver `z₂ = Phat⁻¹ (r₂ - A₂ᵀ r₃)`, `z = (r₁ - A₁ z₂; z₂; r₃)` for
`ibs4M A₁ A₂ Phat *ᵥ z = r`. -/
noncomputable def ibs4Solve [Fintype ι₃] (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ :=
  let z₂ := Phat⁻¹ *ᵥ (r₂ - A₂ᵀ *ᵥ r₃)
  vec3 (r₁ - A₁ *ᵥ z₂) z₂ r₃
/-- Definitional unfolding of `ibs1Solve`. -/
theorem ibs1Solve_def (Phat : Matrix ι₂ ι₂ ℝ) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs1Solve Phat r₁ r₂ r₃ = vec3 r₁ (Phat⁻¹ *ᵥ r₂) r₃ := by rfl
/-- Definitional unfolding of `ibs2Solve`. -/
theorem ibs2Solve_def [Fintype ι₃] (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs2Solve A₂ Phat r₁ r₂ r₃ = vec3 r₁ (Phat⁻¹ *ᵥ (r₂ - A₂ᵀ *ᵥ r₃)) r₃ := by rfl
/-- Definitional unfolding of `ibs3Solve`. -/
theorem ibs3Solve_def (A₁ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs3Solve A₁ Phat r₁ r₂ r₃ =
      vec3 (r₁ - A₁ *ᵥ (Phat⁻¹ *ᵥ r₂)) (Phat⁻¹ *ᵥ r₂) r₃ := by rfl
/-- Definitional unfolding of `ibs4Solve`. -/
theorem ibs4Solve_def [Fintype ι₃] (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs4Solve A₁ A₂ Phat r₁ r₂ r₃ =
      vec3 (r₁ - A₁ *ᵥ (Phat⁻¹ *ᵥ (r₂ - A₂ᵀ *ᵥ r₃))) (Phat⁻¹ *ᵥ (r₂ - A₂ᵀ *ᵥ r₃)) r₃ := by rfl
@[simp, grind =] theorem ibs1Solve_inl_inl (Phat : Matrix ι₂ ι₂ ℝ)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) (i : ι₁) :
    ibs1Solve Phat r₁ r₂ r₃ (Sum.inl (Sum.inl i)) = r₁ i := by rw [ibs1Solve_def, vec3_inl_inl]
@[simp, grind =] theorem ibs1Solve_inl_inr (Phat : Matrix ι₂ ι₂ ℝ)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) (j : ι₂) :
    ibs1Solve Phat r₁ r₂ r₃ (Sum.inl (Sum.inr j)) = (Phat⁻¹ *ᵥ r₂) j := by
  rw [ibs1Solve_def, vec3_inl_inr]
@[simp, grind =] theorem ibs1Solve_inr (Phat : Matrix ι₂ ι₂ ℝ)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) (k : ι₃) :
    ibs1Solve Phat r₁ r₂ r₃ (Sum.inr k) = r₃ k := by rw [ibs1Solve_def, vec3_inr]
@[simp, grind =] theorem ibs2Solve_inl_inl [Fintype ι₃] (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) (i : ι₁) :
    ibs2Solve A₂ Phat r₁ r₂ r₃ (Sum.inl (Sum.inl i)) = r₁ i := by rw [ibs2Solve_def, vec3_inl_inl]
@[simp, grind =] theorem ibs2Solve_inl_inr [Fintype ι₃] (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) (j : ι₂) :
    ibs2Solve A₂ Phat r₁ r₂ r₃ (Sum.inl (Sum.inr j)) = (Phat⁻¹ *ᵥ (r₂ - A₂ᵀ *ᵥ r₃)) j := by
  rw [ibs2Solve_def, vec3_inl_inr]
@[simp, grind =] theorem ibs2Solve_inr [Fintype ι₃] (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) (k : ι₃) :
    ibs2Solve A₂ Phat r₁ r₂ r₃ (Sum.inr k) = r₃ k := by rw [ibs2Solve_def, vec3_inr]
@[simp, grind =] theorem ibs3Solve_inl_inl (A₁ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) (i : ι₁) :
    ibs3Solve A₁ Phat r₁ r₂ r₃ (Sum.inl (Sum.inl i)) =
      r₁ i - (A₁ *ᵥ (Phat⁻¹ *ᵥ r₂)) i := by rw [ibs3Solve_def, vec3_inl_inl, Pi.sub_apply]
@[simp, grind =] theorem ibs3Solve_inl_inr (A₁ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) (j : ι₂) :
    ibs3Solve A₁ Phat r₁ r₂ r₃ (Sum.inl (Sum.inr j)) = (Phat⁻¹ *ᵥ r₂) j := by
  rw [ibs3Solve_def, vec3_inl_inr]
@[simp, grind =] theorem ibs3Solve_inr (A₁ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) (k : ι₃) :
    ibs3Solve A₁ Phat r₁ r₂ r₃ (Sum.inr k) = r₃ k := by rw [ibs3Solve_def, vec3_inr]
@[simp, grind =] theorem ibs4Solve_inl_inl [Fintype ι₃] (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) (i : ι₁) :
    ibs4Solve A₁ A₂ Phat r₁ r₂ r₃ (Sum.inl (Sum.inl i)) =
      r₁ i - (A₁ *ᵥ (Phat⁻¹ *ᵥ (r₂ - A₂ᵀ *ᵥ r₃))) i := by
  rw [ibs4Solve_def, vec3_inl_inl, Pi.sub_apply]
@[simp, grind =] theorem ibs4Solve_inl_inr [Fintype ι₃] (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) (j : ι₂) :
    ibs4Solve A₁ A₂ Phat r₁ r₂ r₃ (Sum.inl (Sum.inr j)) =
      (Phat⁻¹ *ᵥ (r₂ - A₂ᵀ *ᵥ r₃)) j := by rw [ibs4Solve_def, vec3_inl_inr]
@[simp, grind =] theorem ibs4Solve_inr [Fintype ι₃] (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) (k : ι₃) :
    ibs4Solve A₁ A₂ Phat r₁ r₂ r₃ (Sum.inr k) = r₃ k := by rw [ibs4Solve_def, vec3_inr]
end BlockSolverDefs

section BlockSolverInnerCharacterization
variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₃]

/-- Step-by-step inner-system characterization of
`ibs1M ι₁ ι₃ Phat *ᵥ vec3 z₁ z₂ z₃ = vec3 r₁ r₂ r₃` without matrix inversion:
`z₁ = r₁`, `Phat *ᵥ z₂ = r₂`, and `z₃ = r₃`. -/
theorem ibs1M_mulVec_vec3_eq_vec3_iff (Phat : Matrix ι₂ ι₂ ℝ)
    (z₁ r₁ : ι₁ → ℝ) (z₂ r₂ : ι₂ → ℝ) (z₃ r₃ : ι₃ → ℝ) :
    ibs1M ι₁ ι₃ Phat *ᵥ vec3 z₁ z₂ z₃ = vec3 r₁ r₂ r₃ ↔
      z₁ = r₁ ∧ Phat *ᵥ z₂ = r₂ ∧ z₃ = r₃ := by rw [ibs1M_mulVec_vec3, vec3_ext_iff]
/-- Step-by-step inner-system characterization of
`ibs2M ι₁ A₂ Phat *ᵥ vec3 z₁ z₂ z₃ = vec3 r₁ r₂ r₃` without matrix inversion:
`z₁ = r₁`, `z₃ = r₃`, and `Phat *ᵥ z₂ = r₂ - A₂ᵀ *ᵥ z₃`. -/
theorem ibs2M_mulVec_vec3_eq_vec3_iff (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (z₁ r₁ : ι₁ → ℝ) (z₂ r₂ : ι₂ → ℝ) (z₃ r₃ : ι₃ → ℝ) :
    ibs2M ι₁ A₂ Phat *ᵥ vec3 z₁ z₂ z₃ = vec3 r₁ r₂ r₃ ↔
      z₁ = r₁ ∧ z₃ = r₃ ∧ Phat *ᵥ z₂ = r₂ - A₂ᵀ *ᵥ z₃ := by
  rw [ibs2M_mulVec_vec3, vec3_ext_iff]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₃, eq_sub_of_add_eq h₂⟩,
    fun ⟨h₁, h₃, h₂⟩ ↦ ⟨h₁, eq_sub_iff_add_eq.mp h₂, h₃⟩⟩
/-- Step-by-step inner-system characterization of
`ibs3M ι₃ A₁ Phat *ᵥ vec3 z₁ z₂ z₃ = vec3 r₁ r₂ r₃` without matrix inversion:
`Phat *ᵥ z₂ = r₂`, `z₁ = r₁ - A₁ *ᵥ z₂`, and `z₃ = r₃`. -/
theorem ibs3M_mulVec_vec3_eq_vec3_iff (A₁ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (z₁ r₁ : ι₁ → ℝ) (z₂ r₂ : ι₂ → ℝ) (z₃ r₃ : ι₃ → ℝ) :
    ibs3M ι₃ A₁ Phat *ᵥ vec3 z₁ z₂ z₃ = vec3 r₁ r₂ r₃ ↔
      Phat *ᵥ z₂ = r₂ ∧ z₁ = r₁ - A₁ *ᵥ z₂ ∧ z₃ = r₃ := by
  rw [ibs3M_mulVec_vec3, vec3_ext_iff]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂, eq_sub_of_add_eq h₁, h₃⟩,
    fun ⟨h₂, h₁, h₃⟩ ↦ ⟨eq_sub_iff_add_eq.mp h₁, h₂, h₃⟩⟩
/-- Step-by-step inner-system characterization of
`ibs4M A₁ A₂ Phat *ᵥ vec3 z₁ z₂ z₃ = vec3 r₁ r₂ r₃` without matrix inversion:
`z₃ = r₃`, `Phat *ᵥ z₂ = r₂ - A₂ᵀ *ᵥ z₃`, and `z₁ = r₁ - A₁ *ᵥ z₂`. -/
theorem ibs4M_mulVec_vec3_eq_vec3_iff (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) (z₁ r₁ : ι₁ → ℝ) (z₂ r₂ : ι₂ → ℝ) (z₃ r₃ : ι₃ → ℝ) :
    ibs4M A₁ A₂ Phat *ᵥ vec3 z₁ z₂ z₃ = vec3 r₁ r₂ r₃ ↔
      z₃ = r₃ ∧ Phat *ᵥ z₂ = r₂ - A₂ᵀ *ᵥ z₃ ∧ z₁ = r₁ - A₁ *ᵥ z₂ := by
  rw [ibs4M_mulVec_vec3, vec3_ext_iff]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₃, eq_sub_of_add_eq h₂, eq_sub_of_add_eq h₁⟩,
    fun ⟨h₃, h₂, h₁⟩ ↦ ⟨eq_sub_iff_add_eq.mp h₁, eq_sub_iff_add_eq.mp h₂, h₃⟩⟩
end BlockSolverInnerCharacterization

section BlockSolverStepEquiv
variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₂] [DecidableEq ι₂]

private lemma mulVec_eq_iff_eq_inv_mulVec {M : Matrix ι₂ ι₂ ℝ} (hM : IsUnit M)
    (y b : ι₂ → ℝ) : M *ᵥ y = b ↔ y = M⁻¹ *ᵥ b := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  exact ⟨fun h ↦ by rw [← h, mulVec_mulVec, nonsing_inv_mul M hdet, one_mulVec],
    fun h ↦ by rw [h, mulVec_mulVec, mul_nonsing_inv M hdet, one_mulVec]⟩
/-- Under `IsUnit Phat`, `vec3 z₁ z₂ z₃ = ibs1Solve Phat r₁ r₂ r₃` iff `z₁ = r₁`,
`Phat *ᵥ z₂ = r₂`, and `z₃ = r₃`. -/
theorem vec3_eq_ibs1Solve_iff {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (z₁ r₁ : ι₁ → ℝ) (z₂ r₂ : ι₂ → ℝ) (z₃ r₃ : ι₃ → ℝ) :
    vec3 z₁ z₂ z₃ = ibs1Solve Phat r₁ r₂ r₃ ↔
      z₁ = r₁ ∧ Phat *ᵥ z₂ = r₂ ∧ z₃ = r₃ := by
  rw [ibs1Solve_def, vec3_ext_iff, mulVec_eq_iff_eq_inv_mulVec hP]
/-- Under `IsUnit Phat`, `vec3 z₁ z₂ z₃ = ibs2Solve A₂ Phat r₁ r₂ r₃` iff `z₁ = r₁`,
`z₃ = r₃`, and `Phat *ᵥ z₂ = r₂ - A₂ᵀ *ᵥ z₃`. -/
theorem vec3_eq_ibs2Solve_iff [Fintype ι₃] (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (z₁ r₁ : ι₁ → ℝ) (z₂ r₂ : ι₂ → ℝ) (z₃ r₃ : ι₃ → ℝ) :
    vec3 z₁ z₂ z₃ = ibs2Solve A₂ Phat r₁ r₂ r₃ ↔
      z₁ = r₁ ∧ z₃ = r₃ ∧ Phat *ᵥ z₂ = r₂ - A₂ᵀ *ᵥ z₃ := by
  rw [ibs2Solve_def, vec3_ext_iff, mulVec_eq_iff_eq_inv_mulVec hP]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₃, by rwa [h₃]⟩, fun ⟨h₁, h₃, h₂⟩ ↦ ⟨h₁, by rwa [← h₃], h₃⟩⟩
/-- Under `IsUnit Phat`, `vec3 z₁ z₂ z₃ = ibs3Solve A₁ Phat r₁ r₂ r₃` iff `Phat *ᵥ z₂ = r₂`,
`z₁ = r₁ - A₁ *ᵥ z₂`, and `z₃ = r₃`. -/
theorem vec3_eq_ibs3Solve_iff (A₁ : Matrix ι₁ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (z₁ r₁ : ι₁ → ℝ) (z₂ r₂ : ι₂ → ℝ) (z₃ r₃ : ι₃ → ℝ) :
    vec3 z₁ z₂ z₃ = ibs3Solve A₁ Phat r₁ r₂ r₃ ↔
      Phat *ᵥ z₂ = r₂ ∧ z₁ = r₁ - A₁ *ᵥ z₂ ∧ z₃ = r₃ := by
  rw [ibs3Solve_def, vec3_ext_iff, mulVec_eq_iff_eq_inv_mulVec hP]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂, by rwa [h₂], h₃⟩, fun ⟨h₂, h₁, h₃⟩ ↦ ⟨by rwa [← h₂], h₂, h₃⟩⟩
/-- Under `IsUnit Phat`, `vec3 z₁ z₂ z₃ = ibs4Solve A₁ A₂ Phat r₁ r₂ r₃` iff `z₃ = r₃`,
`Phat *ᵥ z₂ = r₂ - A₂ᵀ *ᵥ z₃`, and `z₁ = r₁ - A₁ *ᵥ z₂`. -/
theorem vec3_eq_ibs4Solve_iff [Fintype ι₃] (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (z₁ r₁ : ι₁ → ℝ) (z₂ r₂ : ι₂ → ℝ) (z₃ r₃ : ι₃ → ℝ) :
    vec3 z₁ z₂ z₃ = ibs4Solve A₁ A₂ Phat r₁ r₂ r₃ ↔
      z₃ = r₃ ∧ Phat *ᵥ z₂ = r₂ - A₂ᵀ *ᵥ z₃ ∧ z₁ = r₁ - A₁ *ᵥ z₂ := by
  rw [ibs4Solve_def, vec3_ext_iff, mulVec_eq_iff_eq_inv_mulVec hP]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₃, by rwa [h₃], by rwa [h₂]⟩,
    fun ⟨h₃, h₂, h₁⟩ ↦ ⟨by rwa [← h₃, ← h₂], by rwa [← h₃], h₃⟩⟩
end BlockSolverStepEquiv

section BlockSolverCorrectness
variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

/-- Forward residual identity `ibs1M ι₁ ι₃ Phat *ᵥ ibs1Solve Phat r₁ r₂ r₃ = vec3 r₁ r₂ r₃`
under `IsUnit Phat`. -/
theorem ibs1M_mulVec_ibs1Solve {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs1M ι₁ ι₃ Phat *ᵥ ibs1Solve Phat r₁ r₂ r₃ = vec3 r₁ r₂ r₃ := by
  rw [ibs1Solve_def, ibs1M_mulVec_vec3_eq_vec3_iff, ← vec3_eq_ibs1Solve_iff hP, ibs1Solve_def]
/-- Forward residual identity `ibs2M ι₁ A₂ Phat *ᵥ ibs2Solve A₂ Phat r₁ r₂ r₃ = vec3 r₁ r₂ r₃`
under `IsUnit Phat`. -/
theorem ibs2M_mulVec_ibs2Solve (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs2M ι₁ A₂ Phat *ᵥ ibs2Solve A₂ Phat r₁ r₂ r₃ = vec3 r₁ r₂ r₃ := by
  rw [ibs2Solve_def, ibs2M_mulVec_vec3_eq_vec3_iff, ← vec3_eq_ibs2Solve_iff A₂ hP, ibs2Solve_def]
/-- Forward residual identity `ibs3M ι₃ A₁ Phat *ᵥ ibs3Solve A₁ Phat r₁ r₂ r₃ = vec3 r₁ r₂ r₃`
under `IsUnit Phat`. -/
theorem ibs3M_mulVec_ibs3Solve (A₁ : Matrix ι₁ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs3M ι₃ A₁ Phat *ᵥ ibs3Solve A₁ Phat r₁ r₂ r₃ = vec3 r₁ r₂ r₃ := by
  rw [ibs3Solve_def, ibs3M_mulVec_vec3_eq_vec3_iff, ← vec3_eq_ibs3Solve_iff A₁ hP, ibs3Solve_def]
/-- Forward residual identity `ibs4M A₁ A₂ Phat *ᵥ ibs4Solve A₁ A₂ Phat r₁ r₂ r₃ = vec3 r₁ r₂ r₃`
under `IsUnit Phat`. -/
theorem ibs4M_mulVec_ibs4Solve (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs4M A₁ A₂ Phat *ᵥ ibs4Solve A₁ A₂ Phat r₁ r₂ r₃ = vec3 r₁ r₂ r₃ := by
  rw [ibs4Solve_def, ibs4M_mulVec_vec3_eq_vec3_iff, ← vec3_eq_ibs4Solve_iff A₁ A₂ hP,
    ibs4Solve_def]
/-- Positive-definite specialization of `ibs1M_mulVec_ibs1Solve`. -/
theorem ibs1M_mulVec_ibs1Solve_of_posDef {Phat : Matrix ι₂ ι₂ ℝ} (hP : Phat.PosDef)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs1M ι₁ ι₃ Phat *ᵥ ibs1Solve Phat r₁ r₂ r₃ = vec3 r₁ r₂ r₃ :=
  ibs1M_mulVec_ibs1Solve hP.isUnit r₁ r₂ r₃
/-- Positive-definite specialization of `ibs2M_mulVec_ibs2Solve`. -/
theorem ibs2M_mulVec_ibs2Solve_of_posDef (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : Phat.PosDef) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs2M ι₁ A₂ Phat *ᵥ ibs2Solve A₂ Phat r₁ r₂ r₃ = vec3 r₁ r₂ r₃ :=
  ibs2M_mulVec_ibs2Solve A₂ hP.isUnit r₁ r₂ r₃
/-- Positive-definite specialization of `ibs3M_mulVec_ibs3Solve`. -/
theorem ibs3M_mulVec_ibs3Solve_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : Phat.PosDef) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs3M ι₃ A₁ Phat *ᵥ ibs3Solve A₁ Phat r₁ r₂ r₃ = vec3 r₁ r₂ r₃ :=
  ibs3M_mulVec_ibs3Solve A₁ hP.isUnit r₁ r₂ r₃
/-- Positive-definite specialization of `ibs4M_mulVec_ibs4Solve`. -/
theorem ibs4M_mulVec_ibs4Solve_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : Phat.PosDef)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs4M A₁ A₂ Phat *ᵥ ibs4Solve A₁ A₂ Phat r₁ r₂ r₃ = vec3 r₁ r₂ r₃ :=
  ibs4M_mulVec_ibs4Solve A₁ A₂ hP.isUnit r₁ r₂ r₃
/-- Unique-solution equivalence
`ibs1M ι₁ ι₃ Phat *ᵥ z = vec3 r₁ r₂ r₃ ↔ z = ibs1Solve Phat r₁ r₂ r₃` under `IsUnit Phat`. -/
theorem ibs1M_mulVec_eq_vec3_iff {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (z : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs1M ι₁ ι₃ Phat *ᵥ z = vec3 r₁ r₂ r₃ ↔ z = ibs1Solve Phat r₁ r₂ r₃ := by
  conv_lhs => rw [← vec3_surjective z]
  conv_rhs => rw [← vec3_surjective z]
  rw [ibs1M_mulVec_vec3_eq_vec3_iff, vec3_eq_ibs1Solve_iff hP]
/-- Unique-solution equivalence
`ibs2M ι₁ A₂ Phat *ᵥ z = vec3 r₁ r₂ r₃ ↔ z = ibs2Solve A₂ Phat r₁ r₂ r₃` under `IsUnit Phat`. -/
theorem ibs2M_mulVec_eq_vec3_iff (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (z : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs2M ι₁ A₂ Phat *ᵥ z = vec3 r₁ r₂ r₃ ↔ z = ibs2Solve A₂ Phat r₁ r₂ r₃ := by
  conv_lhs => rw [← vec3_surjective z]
  conv_rhs => rw [← vec3_surjective z]
  rw [ibs2M_mulVec_vec3_eq_vec3_iff, vec3_eq_ibs2Solve_iff A₂ hP]
/-- Unique-solution equivalence
`ibs3M ι₃ A₁ Phat *ᵥ z = vec3 r₁ r₂ r₃ ↔ z = ibs3Solve A₁ Phat r₁ r₂ r₃` under `IsUnit Phat`. -/
theorem ibs3M_mulVec_eq_vec3_iff (A₁ : Matrix ι₁ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (z : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs3M ι₃ A₁ Phat *ᵥ z = vec3 r₁ r₂ r₃ ↔ z = ibs3Solve A₁ Phat r₁ r₂ r₃ := by
  conv_lhs => rw [← vec3_surjective z]
  conv_rhs => rw [← vec3_surjective z]
  rw [ibs3M_mulVec_vec3_eq_vec3_iff, vec3_eq_ibs3Solve_iff A₁ hP]
/-- Unique-solution equivalence
`ibs4M A₁ A₂ Phat *ᵥ z = vec3 r₁ r₂ r₃ ↔ z = ibs4Solve A₁ A₂ Phat r₁ r₂ r₃` under `IsUnit Phat`. -/
theorem ibs4M_mulVec_eq_vec3_iff (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (z : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs4M A₁ A₂ Phat *ᵥ z = vec3 r₁ r₂ r₃ ↔ z = ibs4Solve A₁ A₂ Phat r₁ r₂ r₃ := by
  conv_lhs => rw [← vec3_surjective z]
  conv_rhs => rw [← vec3_surjective z]
  rw [ibs4M_mulVec_vec3_eq_vec3_iff, vec3_eq_ibs4Solve_iff A₁ A₂ hP]
/-- Positive-definite specialization of `ibs1M_mulVec_eq_vec3_iff`. -/
theorem ibs1M_mulVec_eq_vec3_iff_of_posDef {Phat : Matrix ι₂ ι₂ ℝ} (hP : Phat.PosDef)
    (z : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs1M ι₁ ι₃ Phat *ᵥ z = vec3 r₁ r₂ r₃ ↔ z = ibs1Solve Phat r₁ r₂ r₃ :=
  ibs1M_mulVec_eq_vec3_iff hP.isUnit z r₁ r₂ r₃
/-- Positive-definite specialization of `ibs2M_mulVec_eq_vec3_iff`. -/
theorem ibs2M_mulVec_eq_vec3_iff_of_posDef (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : Phat.PosDef) (z : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs2M ι₁ A₂ Phat *ᵥ z = vec3 r₁ r₂ r₃ ↔ z = ibs2Solve A₂ Phat r₁ r₂ r₃ :=
  ibs2M_mulVec_eq_vec3_iff A₂ hP.isUnit z r₁ r₂ r₃
/-- Positive-definite specialization of `ibs3M_mulVec_eq_vec3_iff`. -/
theorem ibs3M_mulVec_eq_vec3_iff_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : Phat.PosDef) (z : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs3M ι₃ A₁ Phat *ᵥ z = vec3 r₁ r₂ r₃ ↔ z = ibs3Solve A₁ Phat r₁ r₂ r₃ :=
  ibs3M_mulVec_eq_vec3_iff A₁ hP.isUnit z r₁ r₂ r₃
/-- Positive-definite specialization of `ibs4M_mulVec_eq_vec3_iff`. -/
theorem ibs4M_mulVec_eq_vec3_iff_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : Phat.PosDef)
    (z : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs4M A₁ A₂ Phat *ᵥ z = vec3 r₁ r₂ r₃ ↔ z = ibs4Solve A₁ A₂ Phat r₁ r₂ r₃ :=
  ibs4M_mulVec_eq_vec3_iff A₁ A₂ hP.isUnit z r₁ r₂ r₃
/-- `ibs1Solve` agrees with `(ibs1M ι₁ ι₃ Phat)⁻¹ *ᵥ vec3 r₁ r₂ r₃` under `IsUnit Phat`. -/
theorem ibs1Solve_eq_inv_mulVec {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs1Solve Phat r₁ r₂ r₃ = (ibs1M ι₁ ι₃ Phat)⁻¹ *ᵥ vec3 r₁ r₂ r₃ := by
  have hdet := (ibs1M ι₁ ι₃ Phat).isUnit_iff_isUnit_det.mp (isUnit_ibs1M_iff.mpr hP)
  rw [← ibs1M_mulVec_ibs1Solve hP r₁ r₂ r₃, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
/-- `ibs2Solve` agrees with `(ibs2M ι₁ A₂ Phat)⁻¹ *ᵥ vec3 r₁ r₂ r₃` under `IsUnit Phat`. -/
theorem ibs2Solve_eq_inv_mulVec (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs2Solve A₂ Phat r₁ r₂ r₃ = (ibs2M ι₁ A₂ Phat)⁻¹ *ᵥ vec3 r₁ r₂ r₃ := by
  have hdet := (ibs2M ι₁ A₂ Phat).isUnit_iff_isUnit_det.mp (isUnit_ibs2M_iff.mpr hP)
  rw [← ibs2M_mulVec_ibs2Solve A₂ hP r₁ r₂ r₃, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
/-- `ibs3Solve` agrees with `(ibs3M ι₃ A₁ Phat)⁻¹ *ᵥ vec3 r₁ r₂ r₃` under `IsUnit Phat`. -/
theorem ibs3Solve_eq_inv_mulVec (A₁ : Matrix ι₁ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs3Solve A₁ Phat r₁ r₂ r₃ = (ibs3M ι₃ A₁ Phat)⁻¹ *ᵥ vec3 r₁ r₂ r₃ := by
  have hdet := (ibs3M ι₃ A₁ Phat).isUnit_iff_isUnit_det.mp (isUnit_ibs3M_iff.mpr hP)
  rw [← ibs3M_mulVec_ibs3Solve A₁ hP r₁ r₂ r₃, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
/-- `ibs4Solve` agrees with `(ibs4M A₁ A₂ Phat)⁻¹ *ᵥ vec3 r₁ r₂ r₃` under `IsUnit Phat`. -/
theorem ibs4Solve_eq_inv_mulVec (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs4Solve A₁ A₂ Phat r₁ r₂ r₃ = (ibs4M A₁ A₂ Phat)⁻¹ *ᵥ vec3 r₁ r₂ r₃ := by
  have hdet := (ibs4M A₁ A₂ Phat).isUnit_iff_isUnit_det.mp (isUnit_ibs4M_iff.mpr hP)
  rw [← ibs4M_mulVec_ibs4Solve A₁ A₂ hP r₁ r₂ r₃, mulVec_mulVec, nonsing_inv_mul _ hdet,
    one_mulVec]
/-- Positive-definite specialization of `ibs1Solve_eq_inv_mulVec`. -/
theorem ibs1Solve_eq_inv_mulVec_of_posDef {Phat : Matrix ι₂ ι₂ ℝ} (hP : Phat.PosDef)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs1Solve Phat r₁ r₂ r₃ = (ibs1M ι₁ ι₃ Phat)⁻¹ *ᵥ vec3 r₁ r₂ r₃ :=
  ibs1Solve_eq_inv_mulVec hP.isUnit r₁ r₂ r₃
/-- Positive-definite specialization of `ibs2Solve_eq_inv_mulVec`. -/
theorem ibs2Solve_eq_inv_mulVec_of_posDef (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : Phat.PosDef) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs2Solve A₂ Phat r₁ r₂ r₃ = (ibs2M ι₁ A₂ Phat)⁻¹ *ᵥ vec3 r₁ r₂ r₃ :=
  ibs2Solve_eq_inv_mulVec A₂ hP.isUnit r₁ r₂ r₃
/-- Positive-definite specialization of `ibs3Solve_eq_inv_mulVec`. -/
theorem ibs3Solve_eq_inv_mulVec_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : Phat.PosDef) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs3Solve A₁ Phat r₁ r₂ r₃ = (ibs3M ι₃ A₁ Phat)⁻¹ *ᵥ vec3 r₁ r₂ r₃ :=
  ibs3Solve_eq_inv_mulVec A₁ hP.isUnit r₁ r₂ r₃
/-- Positive-definite specialization of `ibs4Solve_eq_inv_mulVec`. -/
theorem ibs4Solve_eq_inv_mulVec_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : Phat.PosDef)
    (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) (r₃ : ι₃ → ℝ) :
    ibs4Solve A₁ A₂ Phat r₁ r₂ r₃ = (ibs4M A₁ A₂ Phat)⁻¹ *ᵥ vec3 r₁ r₂ r₃ :=
  ibs4Solve_eq_inv_mulVec A₁ A₂ hP.isUnit r₁ r₂ r₃
end BlockSolverCorrectness

/-! ### 2. Regularized Shifted Gram Preconditioner `ibsShiftedGram` -/

section ShiftedGram
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₂]

/-- Regularized shifted Gram approximation `α • 1 + A₁ᵀ * A₁` to `P = A₁ᵀ * A₁`. -/
def ibsShiftedGram (α : ℝ) (A₁ : Matrix ι₁ ι₂ ℝ) : Matrix ι₂ ι₂ ℝ := α • 1 + A₁ᵀ * A₁
/-- Definitional unfolding of `ibsShiftedGram`. -/
theorem ibsShiftedGram_def (α : ℝ) (A₁ : Matrix ι₁ ι₂ ℝ) :
    ibsShiftedGram α A₁ = α • 1 + A₁ᵀ * A₁ := by rfl
/-- At shift `α = 0`, `ibsShiftedGram 0 A₁` reduces to `A₁ᵀ * A₁`. -/
@[simp, grind =] theorem ibsShiftedGram_zero (A₁ : Matrix ι₁ ι₂ ℝ) :
    ibsShiftedGram 0 A₁ = A₁ᵀ * A₁ := by rw [ibsShiftedGram_def, zero_smul, zero_add]
/-- At shift `α = 1`, `ibsShiftedGram 1 A₁` equals `1 + A₁ᵀ * A₁`. -/
@[simp, grind =] theorem ibsShiftedGram_one (A₁ : Matrix ι₁ ι₂ ℝ) :
    ibsShiftedGram 1 A₁ = 1 + A₁ᵀ * A₁ := by rw [ibsShiftedGram_def, one_smul]
/-- Subtracting `A₁ᵀ * A₁` from `ibsShiftedGram α A₁` recovers `α • 1`. -/
@[simp, grind =] theorem ibsShiftedGram_sub_transpose_mul_self (α : ℝ) (A₁ : Matrix ι₁ ι₂ ℝ) :
    ibsShiftedGram α A₁ - A₁ᵀ * A₁ = α • 1 := by rw [ibsShiftedGram_def, add_sub_cancel_right]
/-- The shifted Gram matrix `ibsShiftedGram α A₁` is symmetric for every `α : ℝ`. -/
theorem isSymm_ibsShiftedGram (α : ℝ) (A₁ : Matrix ι₁ ι₂ ℝ) : (ibsShiftedGram α A₁).IsSymm := by
  rw [ibsShiftedGram_def]
  exact (isSymm_one.smul α).add (by rw [IsSymm, transpose_mul, transpose_transpose])
/-- Transpose invariance of `ibsShiftedGram`. -/
@[simp, grind =] theorem ibsShiftedGram_transpose (α : ℝ) (A₁ : Matrix ι₁ ι₂ ℝ) :
    (ibsShiftedGram α A₁)ᵀ = ibsShiftedGram α A₁ := isSymm_ibsShiftedGram α A₁
/-- For every `α > 0` and any `A₁`, `ibsShiftedGram α A₁` is symmetric positive definite. -/
theorem posDef_ibsShiftedGram [Finite ι₂] {α : ℝ} (hα : 0 < α) (A₁ : Matrix ι₁ ι₂ ℝ) :
    (ibsShiftedGram α A₁).PosDef := by
  rw [ibsShiftedGram_def]
  have hgram : (A₁ᵀ * A₁).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A₁
  exact (PosDef.one.smul hα).add_posSemidef hgram
/-- For every `α > 0`, `ibsShiftedGram α A₁` is invertible. -/
theorem isUnit_ibsShiftedGram [Fintype ι₂] {α : ℝ} (hα : 0 < α) (A₁ : Matrix ι₁ ι₂ ℝ) :
    IsUnit (ibsShiftedGram α A₁) := (posDef_ibsShiftedGram hα A₁).isUnit
/-- For every `α > 0`, `ibsShiftedGram α A₁ - A₁ᵀ * A₁ = α • 1` is symmetric positive definite. -/
theorem posDef_ibsShiftedGram_sub {α : ℝ} (hα : 0 < α) (A₁ : Matrix ι₁ ι₂ ℝ) :
    (ibsShiftedGram α A₁ - A₁ᵀ * A₁).PosDef := by
  rw [ibsShiftedGram_sub_transpose_mul_self]; exact PosDef.one.smul hα
/-- For every `α ≥ 0`, `ibsShiftedGram α A₁ - A₁ᵀ * A₁` is symmetric positive semidefinite. -/
theorem posSemidef_ibsShiftedGram_sub_of_nonneg {α : ℝ} (hα : 0 ≤ α)
    (A₁ : Matrix ι₁ ι₂ ℝ) : (ibsShiftedGram α A₁ - A₁ᵀ * A₁).PosSemidef := by
  rw [ibsShiftedGram_sub_transpose_mul_self]; exact PosDef.one.posSemidef.smul hα
/-- For every `α > 0`, `ibsShiftedGram α A₁ - A₁ᵀ * A₁` is symmetric positive semidefinite. -/
theorem posSemidef_ibsShiftedGram_sub {α : ℝ} (hα : 0 < α) (A₁ : Matrix ι₁ ι₂ ℝ) :
    (ibsShiftedGram α A₁ - A₁ᵀ * A₁).PosSemidef := (posDef_ibsShiftedGram_sub hα A₁).posSemidef
end ShiftedGram

/-! ### 3. Spectral Conditioning Calculus for Diagonal Shifts `α • 1 + P` -/

section SmulOneAddPosDef
variable {ι₂ : Type*} [DecidableEq ι₂]

/-- For symmetric positive definite `P` and `α > 0`, `α • 1 + P` is symmetric positive definite. -/
theorem PosDef.smul_one_add {P : Matrix ι₂ ι₂ ℝ} (hP : P.PosDef) {α : ℝ}
    (hα : 0 < α) : (α • (1 : Matrix ι₂ ι₂ ℝ) + P).PosDef := (PosDef.one.smul hα).add hP
end SmulOneAddPosDef

section SpectralShiftConditioning
open scoped Matrix.Norms.L2Operator
variable {ι₂ : Type*} [Fintype ι₂]

private lemma isSymm_minEigenvalue_congr {A B : Matrix ι₂ ι₂ ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : A = B) : hA.minEigenvalue = hB.minEigenvalue := by
  subst h; rfl
private lemma isSymm_maxEigenvalue_congr {A B : Matrix ι₂ ι₂ ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : A = B) : hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

private lemma posDef_minEigenvalue_pos [Nonempty ι₂] {P : Matrix ι₂ ι₂ ℝ} (hP : P.PosDef) :
    0 < hP.isHermitian.isSymm.minEigenvalue := by
  obtain ⟨v, hv1, heig⟩ := hP.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hpos := hP.dotProduct_mulVec_pos hv_ne
  rw [heig, dotProduct_smul, smul_eq_mul, star_trivial, hv1, mul_one] at hpos
  exact hpos

variable [DecidableEq ι₂]

private lemma mem_spectrum_of_mulVec_eq_smul {P : Matrix ι₂ ι₂ ℝ} {μ : ℝ} {v : ι₂ → ℝ}
    (hv : v ≠ 0) (heig : P *ᵥ v = μ • v) : μ ∈ spectrum ℝ P := by
  rw [spectrum.mem_iff]
  intro hu
  have hker : (algebraMap ℝ (Matrix ι₂ ι₂ ℝ) μ - P) *ᵥ v = 0 := by
    rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, heig, sub_self]
  exact hv (mulVec_injective_iff_isUnit.mpr hu (hker.trans (mulVec_zero _).symm))

variable [Nonempty ι₂]

/-- Shifting a symmetric matrix `P` on a nonempty finite index type by `α • 1` shifts its smallest
eigenvalue by `α`: `λ_min(α • 1 + P) = α + λ_min(P)`. -/
theorem IsSymm.minEigenvalue_smul_one_add {P : Matrix ι₂ ι₂ ℝ} (hP : P.IsSymm) (α : ℝ) :
    (isSymm_one.smul α |>.add hP).minEigenvalue = α + hP.minEigenvalue := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := hP.exists_unit_eigenvector_minEigenvalue
    have h := (isSymm_one.smul α |>.add hP).minEigenvalue_mul_dotProduct_le v
    rw [add_mulVec, smul_mulVec, one_mulVec, heig, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, hv1, mul_one, mul_one, mul_one] at h
    exact h
  · refine (isSymm_one.smul α |>.add hP).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, add_mul]
    linarith [hP.minEigenvalue_mul_dotProduct_le c]
/-- Shifting a symmetric matrix `P` on a nonempty finite index type by `α • 1` shifts its largest
eigenvalue by `α`: `λ_max(α • 1 + P) = α + λ_max(P)`. -/
theorem IsSymm.maxEigenvalue_smul_one_add {P : Matrix ι₂ ι₂ ℝ} (hP : P.IsSymm) (α : ℝ) :
    (isSymm_one.smul α |>.add hP).maxEigenvalue = α + hP.maxEigenvalue := by
  refine le_antisymm ?_ ?_
  · refine (isSymm_one.smul α |>.add hP).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, add_mul]
    linarith [hP.dotProduct_mulVec_le_maxEigenvalue_mul c]
  · obtain ⟨v, hv1, heig⟩ := hP.exists_unit_eigenvector_maxEigenvalue
    have h := (isSymm_one.smul α |>.add hP).dotProduct_mulVec_le_maxEigenvalue_mul v
    rw [add_mulVec, smul_mulVec, one_mulVec, heig, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, hv1, mul_one, mul_one, mul_one] at h
    exact h
/-- For a symmetric matrix `P` on a nonempty finite index type, `hP.minEigenvalue` is the least
element of `spectrum ℝ P`. -/
theorem IsSymm.isLeast_spectrum_minEigenvalue {P : Matrix ι₂ ι₂ ℝ} (hP : P.IsSymm) :
    IsLeast (spectrum ℝ P) hP.minEigenvalue := by
  let hH := isHermitian_iff_isSymm.mpr hP
  refine ⟨?_, fun x hx ↦ ?_⟩
  · obtain ⟨v, hv1, heig⟩ := hP.exists_unit_eigenvector_minEigenvalue
    exact mem_spectrum_of_mulVec_eq_smul (fun h0 ↦ by simp [h0] at hv1) heig
  · rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hw_ne : (⇑(hH.eigenvectorBasis i) : ι₂ → ℝ) ≠ 0 := fun h0 ↦ by
      have hnorm := hH.eigenvectorBasis.orthonormal.1 i
      have hvec0 : hH.eigenvectorBasis i = 0 := by ext k; exact congrFun h0 k
      simp [hvec0] at hnorm
    exact (hP.eigenvalue_mem_Icc_of_mulVec_eq_smul hw_ne (hH.mulVec_eigenvectorBasis i)).1
/-- For a symmetric matrix `P` on a nonempty finite index type, `hP.maxEigenvalue` is the greatest
element of `spectrum ℝ P`. -/
theorem IsSymm.isGreatest_spectrum_maxEigenvalue {P : Matrix ι₂ ι₂ ℝ} (hP : P.IsSymm) :
    IsGreatest (spectrum ℝ P) hP.maxEigenvalue := by
  let hH := isHermitian_iff_isSymm.mpr hP
  refine ⟨?_, fun x hx ↦ ?_⟩
  · obtain ⟨v, hv1, heig⟩ := hP.exists_unit_eigenvector_maxEigenvalue
    exact mem_spectrum_of_mulVec_eq_smul (fun h0 ↦ by simp [h0] at hv1) heig
  · rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hw_ne : (⇑(hH.eigenvectorBasis i) : ι₂ → ℝ) ≠ 0 := fun h0 ↦ by
      have hnorm := hH.eigenvectorBasis.orthonormal.1 i
      have hvec0 : hH.eigenvectorBasis i = 0 := by ext k; exact congrFun h0 k
      simp [hvec0] at hnorm
    exact (hP.eigenvalue_mem_Icc_of_mulVec_eq_smul hw_ne (hH.mulVec_eigenvectorBasis i)).2
/-- For a symmetric positive definite matrix `P` on a nonempty finite index type,
`P.l2CondNumber = ‖P‖ * ‖P⁻¹‖` coincides with `hP.spectralCond = λ_max(P) / λ_min(P)`. -/
theorem PosDef.l2CondNumber_eq_spectralCond {P : Matrix ι₂ ι₂ ℝ} (hP : P.PosDef) :
    P.l2CondNumber = hP.spectralCond := by
  rw [hP.l2CondNumber_eq_div_of_isLeast_isGreatest
    (IsSymm.isLeast_spectrum_minEigenvalue hP.isHermitian.isSymm)
    (IsSymm.isGreatest_spectrum_maxEigenvalue hP.isHermitian.isSymm), hP.spectralCond_def]
/-- For symmetric positive definite `P` on a nonempty finite index type, `1 < P.l2CondNumber` iff
`λ_min(P) < λ_max(P)`. -/
theorem PosDef.one_lt_l2CondNumber_iff {P : Matrix ι₂ ι₂ ℝ} (hP : P.PosDef) : 1 < P.l2CondNumber ↔
      hP.isHermitian.isSymm.minEigenvalue < hP.isHermitian.isSymm.maxEigenvalue := by
  rw [PosDef.l2CondNumber_eq_spectralCond hP, hP.spectralCond_def,
    one_lt_div (posDef_minEigenvalue_pos hP)]
/-- Exact eigenvalue-ratio formula for the spectral condition number of `α • 1 + P` (`α > 0`). -/
theorem PosDef.spectralCond_smul_one_add {P : Matrix ι₂ ι₂ ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α) :
    (PosDef.smul_one_add hP hα).spectralCond =
      (α + hP.isHermitian.isSymm.maxEigenvalue) /
        (α + hP.isHermitian.isSymm.minEigenvalue) := by
  rw [Matrix.PosDef.spectralCond_def,
    isSymm_maxEigenvalue_congr _ (isSymm_one.smul α |>.add hP.isHermitian.isSymm) rfl,
    isSymm_minEigenvalue_congr _ (isSymm_one.smul α |>.add hP.isHermitian.isSymm) rfl,
    IsSymm.maxEigenvalue_smul_one_add hP.isHermitian.isSymm α,
    IsSymm.minEigenvalue_smul_one_add hP.isHermitian.isSymm α]
/-- Exact formula `(α • 1 + P).l2CondNumber = (α + λ_max(P)) / (α + λ_min(P))` for symmetric
positive definite `P` and `α > 0`. -/
theorem PosDef.l2CondNumber_smul_one_add {P : Matrix ι₂ ι₂ ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α) :
    (α • (1 : Matrix ι₂ ι₂ ℝ) + P).l2CondNumber =
      (α + hP.isHermitian.isSymm.maxEigenvalue) /
        (α + hP.isHermitian.isSymm.minEigenvalue) := by
  rw [PosDef.l2CondNumber_eq_spectralCond (PosDef.smul_one_add hP hα),
    PosDef.spectralCond_smul_one_add hP hα]
/-- Unconditional weak bound `(PosDef.smul_one_add hP hα).spectralCond ≤ hP.spectralCond`
(`α > 0`). -/
theorem PosDef.spectralCond_smul_one_add_le {P : Matrix ι₂ ι₂ ℝ} (hP : P.PosDef) {α : ℝ}
    (hα : 0 < α) : (PosDef.smul_one_add hP hα).spectralCond ≤ hP.spectralCond := by
  have hmin_pos := posDef_minEigenvalue_pos hP
  rw [PosDef.spectralCond_smul_one_add hP hα, hP.spectralCond_def,
    div_le_div_iff₀ (add_pos hα hmin_pos) hmin_pos]
  nlinarith [hP.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue]
/-- Adding `α • 1` (`α > 0`) to symmetric positive definite `P` never increases `l2CondNumber`:
`(α • 1 + P).l2CondNumber ≤ P.l2CondNumber`. -/
theorem PosDef.l2CondNumber_smul_one_add_le {P : Matrix ι₂ ι₂ ℝ} (hP : P.PosDef) {α : ℝ}
    (hα : 0 < α) : (α • (1 : Matrix ι₂ ι₂ ℝ) + P).l2CondNumber ≤ P.l2CondNumber := by
  rw [PosDef.l2CondNumber_eq_spectralCond (PosDef.smul_one_add hP hα),
    PosDef.l2CondNumber_eq_spectralCond hP]
  exact PosDef.spectralCond_smul_one_add_le hP hα
/-- For symmetric positive definite `P` and `α > 0`,
`(PosDef.smul_one_add hP hα).spectralCond < hP.spectralCond` iff `λ_min(P) < λ_max(P)`. -/
theorem PosDef.spectralCond_smul_one_add_lt_iff_minEigenvalue_lt_maxEigenvalue
    {P : Matrix ι₂ ι₂ ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α) :
    (PosDef.smul_one_add hP hα).spectralCond < hP.spectralCond ↔
      hP.isHermitian.isSymm.minEigenvalue < hP.isHermitian.isSymm.maxEigenvalue := by
  have hmin_pos := posDef_minEigenvalue_pos hP
  rw [PosDef.spectralCond_smul_one_add hP hα, hP.spectralCond_def,
    div_lt_div_iff₀ (add_pos hα hmin_pos) hmin_pos]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
/-- For symmetric positive definite `P` and `α > 0`,
`(PosDef.smul_one_add hP hα).spectralCond < hP.spectralCond` iff `1 < hP.spectralCond`. -/
theorem PosDef.spectralCond_smul_one_add_lt_iff_one_lt_spectralCond
    {P : Matrix ι₂ ι₂ ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α) :
    (PosDef.smul_one_add hP hα).spectralCond < hP.spectralCond ↔ 1 < hP.spectralCond := by
  rw [PosDef.spectralCond_smul_one_add_lt_iff_minEigenvalue_lt_maxEigenvalue hP hα,
    hP.spectralCond_def, one_lt_div (posDef_minEigenvalue_pos hP)]
/-- For symmetric positive definite `P` and `α > 0`, `(α • 1 + P).l2CondNumber < P.l2CondNumber`
iff `λ_min(P) < λ_max(P)`. -/
theorem PosDef.l2CondNumber_smul_one_add_lt_iff_minEigenvalue_lt_maxEigenvalue
    {P : Matrix ι₂ ι₂ ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α) :
    (α • (1 : Matrix ι₂ ι₂ ℝ) + P).l2CondNumber < P.l2CondNumber ↔
      hP.isHermitian.isSymm.minEigenvalue < hP.isHermitian.isSymm.maxEigenvalue := by
  rw [PosDef.l2CondNumber_eq_spectralCond (PosDef.smul_one_add hP hα),
    PosDef.l2CondNumber_eq_spectralCond hP]
  exact PosDef.spectralCond_smul_one_add_lt_iff_minEigenvalue_lt_maxEigenvalue hP hα
/-- For symmetric positive definite `P` and `α > 0`, `(α • 1 + P).l2CondNumber < P.l2CondNumber`
iff `1 < P.l2CondNumber`. -/
theorem PosDef.l2CondNumber_smul_one_add_lt_iff_one_lt_l2CondNumber
    {P : Matrix ι₂ ι₂ ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α) :
    (α • (1 : Matrix ι₂ ι₂ ℝ) + P).l2CondNumber < P.l2CondNumber ↔ 1 < P.l2CondNumber := by
  rw [PosDef.l2CondNumber_smul_one_add_lt_iff_minEigenvalue_lt_maxEigenvalue hP hα,
    PosDef.one_lt_l2CondNumber_iff hP]
/-- Normalized formula `(α • 1 + P).l2CondNumber = (α + 1) / (α + λ_min(P))` when `λ_max(P) = 1`
and `α > 0`. -/
theorem PosDef.l2CondNumber_smul_one_add_of_maxEigenvalue_eq_one
    {P : Matrix ι₂ ι₂ ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α)
    (hmax : hP.isHermitian.isSymm.maxEigenvalue = 1) :
    (α • (1 : Matrix ι₂ ι₂ ℝ) + P).l2CondNumber =
      (α + 1) / (α + hP.isHermitian.isSymm.minEigenvalue) := by
  rw [PosDef.l2CondNumber_smul_one_add hP hα, hmax]
/-- When `P` is symmetric positive definite with `λ_max(P) ≤ 1` and `α > 0`,
`(α • 1 + P).l2CondNumber < 1 + 1 / α` unconditionally. -/
theorem PosDef.l2CondNumber_smul_one_add_lt_of_maxEigenvalue_le_one
    {P : Matrix ι₂ ι₂ ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α)
    (hmax : hP.isHermitian.isSymm.maxEigenvalue ≤ 1) :
    (α • (1 : Matrix ι₂ ι₂ ℝ) + P).l2CondNumber < 1 + 1 / α := by
  have hmin_pos := posDef_minEigenvalue_pos hP
  have hden_pos : 0 < α + hP.isHermitian.isSymm.minEigenvalue := add_pos hα hmin_pos
  calc (α • (1 : Matrix ι₂ ι₂ ℝ) + P).l2CondNumber
      = (α + hP.isHermitian.isSymm.maxEigenvalue) /
          (α + hP.isHermitian.isSymm.minEigenvalue) := PosDef.l2CondNumber_smul_one_add hP hα
    _ ≤ (α + 1) / (α + hP.isHermitian.isSymm.minEigenvalue) :=
        div_le_div_of_nonneg_right (by linarith) hden_pos.le
    _ < (α + 1) / α := div_lt_div_of_pos_left (by linarith) hα (by linarith)
    _ = 1 + 1 / α := by rw [add_div, div_self hα.ne']
/-- When `P` is symmetric positive definite with `λ_max(P) = 1` and `α > 0`,
`(α • 1 + P).l2CondNumber < 1 + 1 / α`. -/
theorem PosDef.l2CondNumber_smul_one_add_lt_of_maxEigenvalue_eq_one
    {P : Matrix ι₂ ι₂ ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α)
    (hmax : hP.isHermitian.isSymm.maxEigenvalue = 1) :
    (α • (1 : Matrix ι₂ ι₂ ℝ) + P).l2CondNumber < 1 + 1 / α :=
  PosDef.l2CondNumber_smul_one_add_lt_of_maxEigenvalue_le_one hP hα hmax.le
/-- At `α = 1 / 5` (`0.2`), if `P` is symmetric positive definite with `λ_max(P) ≤ 1`, then
`((1 / 5) • 1 + P).l2CondNumber < 6`. -/
theorem PosDef.l2CondNumber_one_fifth_smul_one_add_lt_six {P : Matrix ι₂ ι₂ ℝ} (hP : P.PosDef)
    (hmax : hP.isHermitian.isSymm.maxEigenvalue ≤ 1) :
    ((1 / 5 : ℝ) • (1 : Matrix ι₂ ι₂ ℝ) + P).l2CondNumber < 6 := by
  refine (PosDef.l2CondNumber_smul_one_add_lt_of_maxEigenvalue_le_one hP (by norm_num)
    hmax).trans_eq ?_
  norm_num
/-- Unit-spectral-norm specialization of `PosDef.l2CondNumber_one_fifth_smul_one_add_lt_six`. -/
theorem PosDef.l2CondNumber_one_fifth_smul_one_add_lt_six_of_maxEigenvalue_eq_one
    {P : Matrix ι₂ ι₂ ℝ} (hP : P.PosDef)
    (hmax : hP.isHermitian.isSymm.maxEigenvalue = 1) :
    ((1 / 5 : ℝ) • (1 : Matrix ι₂ ι₂ ℝ) + P).l2CondNumber < 6 :=
  PosDef.l2CondNumber_one_fifth_smul_one_add_lt_six hP hmax.le
end SpectralShiftConditioning

/-! ### 4. Specialization of Conditioning Bounds to `ibsShiftedGram α A₁` -/

section ShiftedGramConditioning
open scoped Matrix.Norms.L2Operator
variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]

/-- On a nonempty column index type `ι₂`, the largest eigenvalue of `A₁ᵀ * A₁` equals `‖A₁‖ ^ 2`. -/
theorem maxEigenvalue_transpose_mul_self (A₁ : Matrix ι₁ ι₂ ℝ)
    (hS : (A₁ᵀ * A₁).IsSymm := by rw [IsSymm, transpose_mul, transpose_transpose]) :
    hS.maxEigenvalue = ‖A₁‖ ^ 2 := by
  have hgreat_gram : IsGreatest (spectrum ℝ (A₁ᵀ * A₁)) (‖A₁‖ ^ 2) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isGreatest_spectrum_conjTranspose_mul_self A₁
  exact (IsSymm.isGreatest_spectrum_maxEigenvalue hS).unique hgreat_gram
/-- Exact condition-number formula for `ibsShiftedGram α A₁` under `(A₁ᵀ * A₁).PosDef` and
`α > 0`. -/
theorem l2CondNumber_ibsShiftedGram {A₁ : Matrix ι₁ ι₂ ℝ} (hG : (A₁ᵀ * A₁).PosDef)
    {α : ℝ} (hα : 0 < α) :
    (ibsShiftedGram α A₁).l2CondNumber =
      (α + hG.isHermitian.isSymm.maxEigenvalue) /
        (α + hG.isHermitian.isSymm.minEigenvalue) := by
  rw [ibsShiftedGram_def]; exact PosDef.l2CondNumber_smul_one_add hG hα
/-- Exact condition-number formula for `ibsShiftedGram α A₁` with numerator `α + ‖A₁‖ ^ 2`. -/
theorem l2CondNumber_ibsShiftedGram_eq_div_l2_opNorm_sq {A₁ : Matrix ι₁ ι₂ ℝ}
    (hG : (A₁ᵀ * A₁).PosDef) {α : ℝ} (hα : 0 < α) :
    (ibsShiftedGram α A₁).l2CondNumber =
      (α + ‖A₁‖ ^ 2) / (α + hG.isHermitian.isSymm.minEigenvalue) := by
  rw [l2CondNumber_ibsShiftedGram hG hα, maxEigenvalue_transpose_mul_self A₁]
/-- Exact condition-number formula for `ibsShiftedGram α A₁` under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`
and `α > 0`. -/
theorem l2CondNumber_ibsShiftedGram_of_ils_posDef [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    {α : ℝ} (hα : 0 < α) :
    (ibsShiftedGram α A₁).l2CondNumber =
      (α + (posDef_transpose_mul_self_of_ils_posDef hspd).isHermitian.isSymm.maxEigenvalue) /
        (α + (posDef_transpose_mul_self_of_ils_posDef hspd).isHermitian.isSymm.minEigenvalue) :=
  l2CondNumber_ibsShiftedGram (posDef_transpose_mul_self_of_ils_posDef hspd) hα
/-- Unconditional weak improvement `(ibsShiftedGram α A₁).l2CondNumber ≤ (A₁ᵀ * A₁).l2CondNumber`
under `(A₁ᵀ * A₁).PosDef` and `α > 0`. -/
theorem l2CondNumber_ibsShiftedGram_le {A₁ : Matrix ι₁ ι₂ ℝ} (hG : (A₁ᵀ * A₁).PosDef)
    {α : ℝ} (hα : 0 < α) :
    (ibsShiftedGram α A₁).l2CondNumber ≤ (A₁ᵀ * A₁).l2CondNumber := by
  rw [ibsShiftedGram_def]; exact PosDef.l2CondNumber_smul_one_add_le hG hα
/-- Unconditional weak improvement `(ibsShiftedGram α A₁).l2CondNumber ≤ (A₁ᵀ * A₁).l2CondNumber`
under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and `α > 0`. -/
theorem l2CondNumber_ibsShiftedGram_le_of_ils_posDef [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    {α : ℝ} (hα : 0 < α) :
    (ibsShiftedGram α A₁).l2CondNumber ≤ (A₁ᵀ * A₁).l2CondNumber :=
  l2CondNumber_ibsShiftedGram_le (posDef_transpose_mul_self_of_ils_posDef hspd) hα
/-- Strict improvement `(ibsShiftedGram α A₁).l2CondNumber < (A₁ᵀ * A₁).l2CondNumber` iff
`λ_min(A₁ᵀ * A₁) < λ_max(A₁ᵀ * A₁)`. -/
theorem l2CondNumber_ibsShiftedGram_lt_iff_minEigenvalue_lt_maxEigenvalue
    {A₁ : Matrix ι₁ ι₂ ℝ} (hG : (A₁ᵀ * A₁).PosDef) {α : ℝ} (hα : 0 < α) :
    (ibsShiftedGram α A₁).l2CondNumber < (A₁ᵀ * A₁).l2CondNumber ↔
      hG.isHermitian.isSymm.minEigenvalue < hG.isHermitian.isSymm.maxEigenvalue := by
  rw [ibsShiftedGram_def]
  exact PosDef.l2CondNumber_smul_one_add_lt_iff_minEigenvalue_lt_maxEigenvalue hG hα
/-- Strict improvement `(ibsShiftedGram α A₁).l2CondNumber < (A₁ᵀ * A₁).l2CondNumber` iff
`1 < (A₁ᵀ * A₁).l2CondNumber`. -/
theorem l2CondNumber_ibsShiftedGram_lt_iff_one_lt_l2CondNumber
    {A₁ : Matrix ι₁ ι₂ ℝ} (hG : (A₁ᵀ * A₁).PosDef) {α : ℝ} (hα : 0 < α) :
    (ibsShiftedGram α A₁).l2CondNumber < (A₁ᵀ * A₁).l2CondNumber ↔
      1 < (A₁ᵀ * A₁).l2CondNumber := by
  rw [ibsShiftedGram_def]
  exact PosDef.l2CondNumber_smul_one_add_lt_iff_one_lt_l2CondNumber hG hα
/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and `α > 0`, `ibsShiftedGram α A₁` strictly improves the
condition number of `A₁ᵀ * A₁` iff `1 < (A₁ᵀ * A₁).l2CondNumber`. -/
theorem l2CondNumber_ibsShiftedGram_lt_iff_of_ils_posDef [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    {α : ℝ} (hα : 0 < α) :
    (ibsShiftedGram α A₁).l2CondNumber < (A₁ᵀ * A₁).l2CondNumber ↔
      1 < (A₁ᵀ * A₁).l2CondNumber :=
  l2CondNumber_ibsShiftedGram_lt_iff_one_lt_l2CondNumber
    (posDef_transpose_mul_self_of_ils_posDef hspd) hα
/-- Normalized formula `(ibsShiftedGram α A₁).l2CondNumber = (α + 1) / (α + λ_min(A₁ᵀ * A₁))` when
`λ_max(A₁ᵀ * A₁) = 1` and `α > 0`. -/
theorem l2CondNumber_ibsShiftedGram_of_maxEigenvalue_eq_one
    {A₁ : Matrix ι₁ ι₂ ℝ} (hG : (A₁ᵀ * A₁).PosDef) {α : ℝ} (hα : 0 < α)
    (hmax : hG.isHermitian.isSymm.maxEigenvalue = 1) :
    (ibsShiftedGram α A₁).l2CondNumber =
      (α + 1) / (α + hG.isHermitian.isSymm.minEigenvalue) := by
  rw [ibsShiftedGram_def]
  exact PosDef.l2CondNumber_smul_one_add_of_maxEigenvalue_eq_one hG hα hmax
/-- When `(A₁ᵀ * A₁).PosDef`, `λ_max(A₁ᵀ * A₁) ≤ 1`, and `α > 0`,
`(ibsShiftedGram α A₁).l2CondNumber < 1 + 1 / α`. -/
theorem l2CondNumber_ibsShiftedGram_lt_of_maxEigenvalue_le_one
    {A₁ : Matrix ι₁ ι₂ ℝ} (hG : (A₁ᵀ * A₁).PosDef) {α : ℝ} (hα : 0 < α)
    (hmax : hG.isHermitian.isSymm.maxEigenvalue ≤ 1) :
    (ibsShiftedGram α A₁).l2CondNumber < 1 + 1 / α := by
  rw [ibsShiftedGram_def]
  exact PosDef.l2CondNumber_smul_one_add_lt_of_maxEigenvalue_le_one hG hα hmax
/-- When `(A₁ᵀ * A₁).PosDef`, `λ_max(A₁ᵀ * A₁) = 1`, and `α > 0`,
`(ibsShiftedGram α A₁).l2CondNumber < 1 + 1 / α`. -/
theorem l2CondNumber_ibsShiftedGram_lt_of_maxEigenvalue_eq_one
    {A₁ : Matrix ι₁ ι₂ ℝ} (hG : (A₁ᵀ * A₁).PosDef) {α : ℝ} (hα : 0 < α)
    (hmax : hG.isHermitian.isSymm.maxEigenvalue = 1) :
    (ibsShiftedGram α A₁).l2CondNumber < 1 + 1 / α :=
  l2CondNumber_ibsShiftedGram_lt_of_maxEigenvalue_le_one hG hα hmax.le
/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, `λ_max(A₁ᵀ * A₁) ≤ 1`, and `α > 0`,
`(ibsShiftedGram α A₁).l2CondNumber < 1 + 1 / α`. -/
theorem l2CondNumber_ibsShiftedGram_lt_of_ils_posDef [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    {α : ℝ} (hα : 0 < α)
    (hmax : (posDef_transpose_mul_self_of_ils_posDef hspd).isHermitian.isSymm.maxEigenvalue ≤ 1) :
    (ibsShiftedGram α A₁).l2CondNumber < 1 + 1 / α :=
  l2CondNumber_ibsShiftedGram_lt_of_maxEigenvalue_le_one
    (posDef_transpose_mul_self_of_ils_posDef hspd) hα hmax
/-- At `α = 1 / 5`, if `(A₁ᵀ * A₁).PosDef` and `λ_max(A₁ᵀ * A₁) ≤ 1`, then
`(ibsShiftedGram (1 / 5) A₁).l2CondNumber < 6`. -/
theorem l2CondNumber_ibsShiftedGram_one_fifth_lt_six {A₁ : Matrix ι₁ ι₂ ℝ} (hG : (A₁ᵀ * A₁).PosDef)
    (hmax : hG.isHermitian.isSymm.maxEigenvalue ≤ 1) :
    (ibsShiftedGram (1 / 5) A₁).l2CondNumber < 6 := by
  rw [ibsShiftedGram_def]; exact PosDef.l2CondNumber_one_fifth_smul_one_add_lt_six hG hmax
/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and `λ_max(A₁ᵀ * A₁) ≤ 1`,
`(ibsShiftedGram (1 / 5) A₁).l2CondNumber < 6`. -/
theorem l2CondNumber_ibsShiftedGram_one_fifth_lt_six_of_ils_posDef [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (hmax : (posDef_transpose_mul_self_of_ils_posDef hspd).isHermitian.isSymm.maxEigenvalue ≤ 1) :
    (ibsShiftedGram (1 / 5) A₁).l2CondNumber < 6 :=
  l2CondNumber_ibsShiftedGram_one_fifth_lt_six (posDef_transpose_mul_self_of_ils_posDef hspd) hmax
end ShiftedGramConditioning

/-! ### 5. Norm-Squared Regularization Shifts (`‖A₁‖ ^ 2` and `A₁.l1OpNorm ^ 2`) and Witnesses -/

section NormSquaredShifts
open scoped Matrix.Norms.L2Operator
section RowNonemptiness
variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Finite ι₂] [Nonempty ι₂]

private lemma ne_zero_of_posDef_transpose_mul_self {A₁ : Matrix ι₁ ι₂ ℝ}
    (hG : (A₁ᵀ * A₁).PosDef) : A₁ ≠ 0 := by
  classical
  cases nonempty_fintype ι₂
  intro h0
  obtain ⟨j₀⟩ := ‹Nonempty ι₂›
  let v : ι₂ → ℝ := fun j ↦ if j = j₀ then 1 else 0
  have hv : v ≠ 0 := fun hv0 ↦ by simpa [v] using congrFun hv0 j₀
  have hpos := hG.dotProduct_mulVec_pos hv
  rw [h0, transpose_zero, Matrix.zero_mul, zero_mulVec, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos
/-- If `(A₁ᵀ * A₁).PosDef` on a nonempty column index type `ι₂`, then `ι₁` is nonempty. -/
theorem nonempty_row_of_posDef_transpose_mul_self {A₁ : Matrix ι₁ ι₂ ℝ}
    (hG : (A₁ᵀ * A₁).PosDef) : Nonempty ι₁ := by
  by_contra hemp
  have _ : IsEmpty ι₁ := not_nonempty_iff.mp hemp
  exact ne_zero_of_posDef_transpose_mul_self hG (Matrix.ext fun i _ ↦ isEmptyElim i)
/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` on `[Nonempty ι₂]`, `ι₁` is automatically nonempty. -/
theorem nonempty_row_of_ils_posDef [Fintype ι₃] {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) : Nonempty ι₁ :=
  nonempty_row_of_posDef_transpose_mul_self (posDef_transpose_mul_self_of_ils_posDef hspd)
end RowNonemptiness

section L1ShiftPositivity
variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Nonempty ι₂]

/-- On `[Nonempty ι₂]`, `(A₁ᵀ * A₁).PosDef` implies `0 < A₁.l1OpNorm ^ 2`. -/
theorem l1OpNorm_sq_pos_of_posDef_transpose_mul_self {A₁ : Matrix ι₁ ι₂ ℝ}
    (hG : (A₁ᵀ * A₁).PosDef) : 0 < A₁.l1OpNorm ^ 2 := by
  have hne : A₁ ≠ 0 := ne_zero_of_posDef_transpose_mul_self hG
  have hex : ∃ i j, A₁ i j ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨i₀, j₀, hij⟩ := hex
  have hpos_l1 : 0 < A₁.l1OpNorm := by
    rw [l1OpNorm_eq_sup_sum]
    exact NNReal.coe_pos.mpr <| lt_of_lt_of_le (nnNorm_pos.mpr hij) <|
      (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i₀)).trans
        (Finset.le_sup (f := fun j : ι₂ ↦ ∑ i : ι₁, ‖A₁ i j‖₊) (Finset.mem_univ j₀))
  exact sq_pos_of_pos hpos_l1
/-- On `[Nonempty ι₂]`, `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` implies `0 < A₁.l1OpNorm ^ 2`. -/
theorem l1OpNorm_sq_pos_of_ils_posDef [Fintype ι₃] {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) : 0 < A₁.l1OpNorm ^ 2 :=
  l1OpNorm_sq_pos_of_posDef_transpose_mul_self (posDef_transpose_mul_self_of_ils_posDef hspd)
end L1ShiftPositivity

section DecidableColShifts
variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- If `A₁` is normalized to unit `1`-norm (`A₁.l1OpNorm = 1`), then
`ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁ = ibsShiftedGram 1 A₁`. -/
theorem ibsShiftedGram_l1OpNorm_sq_of_eq_one {A₁ : Matrix ι₁ ι₂ ℝ} (h1 : A₁.l1OpNorm = 1) :
    ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁ = ibsShiftedGram 1 A₁ := by rw [h1, one_pow]
/-- If `A₁` is normalized to unit `1`-norm (`A₁.l1OpNorm = 1`), then
`ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁ = 1 + A₁ᵀ * A₁`. -/
theorem ibsShiftedGram_l1OpNorm_sq_eq_one_add_of_eq_one {A₁ : Matrix ι₁ ι₂ ℝ}
    (h1 : A₁.l1OpNorm = 1) :
    ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁ = 1 + A₁ᵀ * A₁ := by
  rw [ibsShiftedGram_l1OpNorm_sq_of_eq_one h1, ibsShiftedGram_one]

section NonemptyCol
variable [Nonempty ι₂]

/-- On `[Nonempty ι₂]`, `(A₁ᵀ * A₁).PosDef` implies `0 < ‖A₁‖ ^ 2`. -/
theorem l2_opNorm_sq_pos_of_posDef_transpose_mul_self {A₁ : Matrix ι₁ ι₂ ℝ}
    (hG : (A₁ᵀ * A₁).PosDef) : 0 < ‖A₁‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr (ne_zero_of_posDef_transpose_mul_self hG))
/-- On `[Nonempty ι₂]`, `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` implies `0 < ‖A₁‖ ^ 2`. -/
theorem l2_opNorm_sq_pos_of_ils_posDef [Fintype ι₃] {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) : 0 < ‖A₁‖ ^ 2 :=
  l2_opNorm_sq_pos_of_posDef_transpose_mul_self (posDef_transpose_mul_self_of_ils_posDef hspd)
/-- Under `(A₁ᵀ * A₁).PosDef`, `ibsShiftedGram (‖A₁‖ ^ 2) A₁` is symmetric positive definite. -/
theorem posDef_ibsShiftedGram_l2_opNorm_sq {A₁ : Matrix ι₁ ι₂ ℝ} (hG : (A₁ᵀ * A₁).PosDef) :
    (ibsShiftedGram (‖A₁‖ ^ 2) A₁).PosDef :=
  posDef_ibsShiftedGram (l2_opNorm_sq_pos_of_posDef_transpose_mul_self hG) A₁
/-- Under `(A₁ᵀ * A₁).PosDef`, `ibsShiftedGram (‖A₁‖ ^ 2) A₁ - A₁ᵀ * A₁` is symmetric positive
definite. -/
theorem posDef_ibsShiftedGram_l2_opNorm_sq_sub {A₁ : Matrix ι₁ ι₂ ℝ} (hG : (A₁ᵀ * A₁).PosDef) :
    (ibsShiftedGram (‖A₁‖ ^ 2) A₁ - A₁ᵀ * A₁).PosDef :=
  posDef_ibsShiftedGram_sub (l2_opNorm_sq_pos_of_posDef_transpose_mul_self hG) A₁
/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, `ibsShiftedGram (‖A₁‖ ^ 2) A₁` is symmetric positive
definite. -/
theorem posDef_ibsShiftedGram_l2_opNorm_sq_of_ils_posDef [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    (ibsShiftedGram (‖A₁‖ ^ 2) A₁).PosDef :=
  posDef_ibsShiftedGram_l2_opNorm_sq (posDef_transpose_mul_self_of_ils_posDef hspd)
/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, `ibsShiftedGram (‖A₁‖ ^ 2) A₁ - A₁ᵀ * A₁` is symmetric
positive definite. -/
theorem posDef_ibsShiftedGram_l2_opNorm_sq_sub_of_ils_posDef [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    (ibsShiftedGram (‖A₁‖ ^ 2) A₁ - A₁ᵀ * A₁).PosDef :=
  posDef_ibsShiftedGram_l2_opNorm_sq_sub (posDef_transpose_mul_self_of_ils_posDef hspd)
/-- Under `(A₁ᵀ * A₁).PosDef`, `(ibsShiftedGram (‖A₁‖ ^ 2) A₁).l2CondNumber < 2`. -/
theorem l2CondNumber_ibsShiftedGram_l2_opNorm_sq_lt_two {A₁ : Matrix ι₁ ι₂ ℝ}
    (hG : (A₁ᵀ * A₁).PosDef) :
    (ibsShiftedGram (‖A₁‖ ^ 2) A₁).l2CondNumber < 2 := by
  have hα := l2_opNorm_sq_pos_of_posDef_transpose_mul_self hG
  rw [l2CondNumber_ibsShiftedGram_eq_div_l2_opNorm_sq hG hα,
    div_lt_iff₀ (add_pos hα (posDef_minEigenvalue_pos hG))]
  linarith [posDef_minEigenvalue_pos hG]
/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, `(ibsShiftedGram (‖A₁‖ ^ 2) A₁).l2CondNumber < 2`. -/
theorem l2CondNumber_ibsShiftedGram_l2_opNorm_sq_lt_two_of_ils_posDef [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    (ibsShiftedGram (‖A₁‖ ^ 2) A₁).l2CondNumber < 2 :=
  l2CondNumber_ibsShiftedGram_l2_opNorm_sq_lt_two (posDef_transpose_mul_self_of_ils_posDef hspd)
/-- Under `(A₁ᵀ * A₁).PosDef`, `ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁` is symmetric positive
definite. -/
theorem posDef_ibsShiftedGram_l1OpNorm_sq {A₁ : Matrix ι₁ ι₂ ℝ} (hG : (A₁ᵀ * A₁).PosDef) :
    (ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁).PosDef :=
  posDef_ibsShiftedGram (l1OpNorm_sq_pos_of_posDef_transpose_mul_self hG) A₁
/-- Under `(A₁ᵀ * A₁).PosDef`, `ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁ - A₁ᵀ * A₁` is symmetric
positive definite. -/
theorem posDef_ibsShiftedGram_l1OpNorm_sq_sub {A₁ : Matrix ι₁ ι₂ ℝ} (hG : (A₁ᵀ * A₁).PosDef) :
    (ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁ - A₁ᵀ * A₁).PosDef :=
  posDef_ibsShiftedGram_sub (l1OpNorm_sq_pos_of_posDef_transpose_mul_self hG) A₁
/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, `ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁` is symmetric
positive definite. -/
theorem posDef_ibsShiftedGram_l1OpNorm_sq_of_ils_posDef [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    (ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁).PosDef :=
  posDef_ibsShiftedGram_l1OpNorm_sq (posDef_transpose_mul_self_of_ils_posDef hspd)
/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, `ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁ - A₁ᵀ * A₁` is
symmetric positive definite. -/
theorem posDef_ibsShiftedGram_l1OpNorm_sq_sub_of_ils_posDef [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    (ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁ - A₁ᵀ * A₁).PosDef :=
  posDef_ibsShiftedGram_l1OpNorm_sq_sub (posDef_transpose_mul_self_of_ils_posDef hspd)
end NonemptyCol
end DecidableColShifts

section FinTwoWitnesses
/-- Concrete `Fin 2` boundary witness on genuine indefinite least squares data (`A₁ = 2 • 1`,
`A₂ = 1`, with `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`): `(A₁ᵀ * A₁).l2CondNumber = 1` and
`(ibsShiftedGram α A₁).l2CondNumber = 1` for every `α > 0`. -/
theorem l2CondNumber_ibsShiftedGram_eq_one_witness_fin_two : ∃ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ,
    (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef ∧ (A₁ᵀ * A₁).l2CondNumber = 1 ∧
      ∀ α : ℝ, 0 < α → (ibsShiftedGram α A₁).l2CondNumber = 1 := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hgram : A₁ᵀ * A₁ = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show A₁ᵀ = (2 : ℝ) • 1 by simp [A₁], smul_mul_smul_comm, Matrix.one_mul]; norm_num
  have hdiff : A₁ᵀ * A₁ - A₂ᵀ * A₂ = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hgram, show A₂ᵀ * A₂ = (1 : ℝ) • 1 by simp [A₂], ← sub_smul]; norm_num
  refine ⟨A₁, A₂, ?_, ?_, fun α hα ↦ ?_⟩
  · rw [hdiff]; exact PosDef.one.smul (by norm_num)
  · rw [hgram, l2CondNumber_smul_of_ne_zero _ (by norm_num), l2CondNumber_one]
  · have hshift : ibsShiftedGram α A₁ = (α + 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [ibsShiftedGram_def, hgram, add_smul]
    rw [hshift, l2CondNumber_smul_of_ne_zero _ (by linarith), l2CondNumber_one]
/-- Concrete `Fin 2` strict-improvement witness on genuine indefinite least squares data
(`A₁ = diagonal ![2, 4]`, `A₂ = 1`, with `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`):
`(A₁ᵀ * A₁).l2CondNumber = 4` and `(ibsShiftedGram α A₁).l2CondNumber < (A₁ᵀ * A₁).l2CondNumber`
for every `α > 0`. -/
theorem l2CondNumber_ibsShiftedGram_lt_witness_fin_two : ∃ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ,
    (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef ∧ (A₁ᵀ * A₁).l2CondNumber = 4 ∧
      ∀ α : ℝ, 0 < α → (ibsShiftedGram α A₁).l2CondNumber < (A₁ᵀ * A₁).l2CondNumber := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 4]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hgram : A₁ᵀ * A₁ = diagonal ![(4 : ℝ), 16] := by
    rw [show A₁ᵀ = A₁ from diagonal_transpose _, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₁]
  have hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef := by
    have hdiff : A₁ᵀ * A₁ - A₂ᵀ * A₂ = diagonal ![(3 : ℝ), 15] := by
      rw [hgram]; ext i j; fin_cases i <;> fin_cases j <;> simp [A₂] <;> norm_num
    rw [hdiff]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hcond : (A₁ᵀ * A₁).l2CondNumber = 4 := by
    have hinv : (diagonal ![(4 : ℝ), 16])⁻¹ = diagonal ![(4 : ℝ)⁻¹, 16⁻¹] :=
      Matrix.inv_eq_right_inv (by
        rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp)
    have hnorm1 : ‖(diagonal ![(4 : ℝ), 16] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 16 := by
      rw [l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> norm_num
      · simpa using norm_le_pi_norm ![(4 : ℝ), 16] 1
    have hnorm2 : ‖(diagonal ![(4 : ℝ)⁻¹, 16⁻¹] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 4⁻¹ := by
      rw [l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> norm_num
      · simpa using norm_le_pi_norm ![(4 : ℝ)⁻¹, 16⁻¹] 0
    rw [hgram, l2CondNumber_def, hinv, hnorm1, hnorm2]; norm_num
  refine ⟨A₁, A₂, hspd, hcond, fun α hα ↦ ?_⟩
  rw [l2CondNumber_ibsShiftedGram_lt_iff_of_ils_posDef hspd hα, hcond]; norm_num
end FinTwoWitnesses
end NormSquaredShifts
end Papers.arxiv_2603_00419
