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

public import Papers.arxiv_2608_29985.Convergence
public import Papers.arxiv_2608_29985.Eigenvectors
public import Papers.arxiv_2608_29985.Spectrum
public import Papers.arxiv_2608_29985.StructuralOperators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Quasi-Optimal Parameter Selection and Intended-Domain Verification

This module formalizes the Frobenius-norm splitting objective, its six-term trace expansion, the
unique global minimizer and stationarity characterization of the VBP quasi-optimal parameter, the
comparison preconditioner parameter formulas (VHSS, BS, and MBP), exact Frobenius-norm and
parameter evaluations on the two-dimensional DST-I discretized Helmholtz and structural dynamics
test operators, and end-to-end joint verification of all VBP convergence, spectral, eigenvector,
minimal-polynomial, and GMRES theorems on both PDE test families from Sections 4–5 of Mehdi
Makhdomi and Davod Khojasteh Salkuyeh, *A variant of the block preconditioner for indefinite
complex symmetric linear systems* (`arXiv:2608.29985v1`, https://arxiv.org/abs/2608.29985), under
standard Lean axioms.

## Main declarations

- **Frobenius-norm objective and six-term trace expansion**:
  `frobNorm_sq_eq_trace_transpose_mul`, `frobNorm_sq_eq_trace_mul_transpose`,
  `isSymm_trace_sq_eq_frobNorm_sq`, `vbpFrobObj`, `vbpFrobObj_eq_trace_transpose_mul`,
  `vbpFrobObj_eq_add_frobNorm_sq`, `vbpFrobObj_eq_trace_expansion`.
- **VBP quasi-optimal parameter and strict global optimality**:
  `vbpQuasiOptAlpha`, `vbpQuasiOptAlpha_pos`, `vbpFrobObj_sub_vbpQuasiOptAlpha`,
  `vbpFrobObj_vbpQuasiOptAlpha_le`, `isLeast_vbpFrobObj_range`,
  `vbpFrobObj_vbpQuasiOptAlpha_lt_iff`, `vbpFrobObj_eq_vbpQuasiOptAlpha_iff`,
  `hasDerivAt_vbpFrobObj`, `deriv_vbpFrobObj`, `deriv_vbpFrobObj_eq_zero_iff`.
- **Comparison preconditioner quasi-optimal parameters**:
  `vhssQuasiOptAlpha`, `vhssQuasiOptAlpha_pos`, `vhssQuasiOptAlpha_mem_Icc`, `bsQuasiOptAlpha`,
  `trace_mul_sq_mul_eq_frobNorm_sq`, `bsQuasiOptAlpha_pos`, `mbpQuasiOptAlpha`,
  `one_le_mbpQuasiOptAlpha`, `mbpSingularQuasiOptAlpha`, `one_lt_mbpSingularQuasiOptAlpha`.
- **2D DST-I Frobenius-norm formulas and joint intended-domain verification**:
  `frobNorm_sq_of_eq_dstTwoMatrix_mul_diagonal`, `frobNorm_sq_helmholtzTestW`,
  `frobNorm_sq_structTestW`, `vbpQuasiOptAlpha_structTestW_two_six`,
  `vbpQuasiOptAlpha_helmholtzTestW_two_six`, `vhssQuasiOptAlpha_helmholtzTestT_two`,
  `vhssQuasiOptAlpha_structTestT_two`, `helmholtzTest_two_six_joint_vbp_theory`,
  `structTest_two_six_joint_vbp_theory`.

## Source correspondence

Corresponds to `VBP.tex`:
- Section 4 (`\label{Sec4}`, lines 763--790), Equations `\label{eq:matrix_R}`, and
  `\label{alphaVBP}`: `vbpFrobObj`,
  `vbpFrobObj_eq_trace_transpose_mul`, `vbpFrobObj_eq_trace_expansion`, `vbpQuasiOptAlpha`,
  `vbpFrobObj_sub_vbpQuasiOptAlpha`, `isLeast_vbpFrobObj_range`,
  `vbpFrobObj_vbpQuasiOptAlpha_lt_iff`, `deriv_vbpFrobObj_eq_zero_iff`, `vbpQuasiOptAlpha_pos`.
- Section 5 (`\label{Sec5}`, lines 799--860, 1041--1047), Equations `\label{alphaVHSS}`, and
  Examples 1--2:
  `vhssQuasiOptAlpha`, `bsQuasiOptAlpha`, `mbpQuasiOptAlpha`, `mbpSingularQuasiOptAlpha`,
  `frobNorm_sq_of_eq_dstTwoMatrix_mul_diagonal`, `frobNorm_sq_helmholtzTestW`,
  `frobNorm_sq_structTestW`, `vbpQuasiOptAlpha_structTestW_two_six`,
  `vbpQuasiOptAlpha_helmholtzTestW_two_six`, `helmholtzTest_two_six_joint_vbp_theory`,
  `structTest_two_six_joint_vbp_theory`.

## Formalization Notes

None.
-/

public section

namespace Matrix
export PaperLib.Matrix (maxSingularValue frobNorm)
end Matrix

namespace Papers.arxiv_2608_29985

open Matrix PaperLib.Matrix

/-! ### 1. Frobenius-norm objective and six-term trace expansion -/

section ObjectiveAndTrace

/-- For any real matrix `M`, the squared Frobenius norm equals `(Mᵀ * M).trace`. -/
theorem frobNorm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : M.frobNorm ^ 2 = (Mᵀ * M).trace := by
  rw [frobNorm_sq_eq_sum_sq, Finset.sum_comm, trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [diag, Matrix.mul_apply, sq]

/-- For any real matrix `M`, the squared Frobenius norm equals `(M * Mᵀ).trace`. -/
theorem frobNorm_sq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : M.frobNorm ^ 2 = (M * Mᵀ).trace := by
  rw [← frobNorm_transpose, frobNorm_sq_eq_trace_transpose_mul, transpose_transpose]

section Square
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- For any real symmetric matrix `W`, the trace of `W ^ 2` equals `W.frobNorm ^ 2`. -/
theorem isSymm_trace_sq_eq_frobNorm_sq {W : Matrix I I ℝ} (hW : W.IsSymm) :
    (W ^ 2).trace = W.frobNorm ^ 2 := by
  rw [sq, frobNorm_sq_eq_trace_transpose_mul, hW.eq]

/-- Squared Frobenius-norm splitting objective `f(α, γ) = ‖R_VBP(α, γ)‖_F²` associated with the
remainder matrix `vbpRemainder W T α γ = vbpPrecond W T α γ - cslBlockMatrix W T`. -/
noncomputable def vbpFrobObj (W T : Matrix I I ℝ) (α γ : ℝ) : ℝ :=
  (vbpRemainder W T α γ).frobNorm ^ 2

/-- Definitional expansion of `vbpFrobObj`. -/
theorem vbpFrobObj_def (W T : Matrix I I ℝ) (α γ : ℝ) :
    vbpFrobObj W T α γ = (vbpRemainder W T α γ).frobNorm ^ 2 := by rfl

/-- `vbpFrobObj W T α γ` is nonnegative for all matrices `W, T` and scalars `α, γ`. -/
theorem vbpFrobObj_nonneg (W T : Matrix I I ℝ) (α γ : ℝ) : 0 ≤ vbpFrobObj W T α γ := by
  rw [vbpFrobObj_def]; exact sq_nonneg _

/-- Trace representation
`vbpFrobObj W T α γ = ((vbpRemainder W T α γ)ᵀ * vbpRemainder W T α γ).trace` of the VBP
Frobenius-norm objective. -/
theorem vbpFrobObj_eq_trace_transpose_mul (W T : Matrix I I ℝ) (α γ : ℝ) :
    vbpFrobObj W T α γ = ((vbpRemainder W T α γ)ᵀ * vbpRemainder W T α γ).trace := by
  rw [vbpFrobObj_def, frobNorm_sq_eq_trace_transpose_mul]

/-- Dual trace representation
`vbpFrobObj W T α γ = (vbpRemainder W T α γ * (vbpRemainder W T α γ)ᵀ).trace`. -/
theorem vbpFrobObj_eq_trace_mul_transpose (W T : Matrix I I ℝ) (α γ : ℝ) :
    vbpFrobObj W T α γ = (vbpRemainder W T α γ * (vbpRemainder W T α γ)ᵀ).trace := by
  rw [vbpFrobObj_def, frobNorm_sq_eq_trace_mul_transpose]

/-- Block decomposition of `vbpFrobObj W T α γ` into the sum of squared Frobenius norms of the
`(1, 1)` block `α • 1 - γ • W ^ 2` and the `(1, 2)` block `W - γ • (W * T)`. -/
theorem vbpFrobObj_eq_add_frobNorm_sq (W T : Matrix I I ℝ) (α γ : ℝ) :
    vbpFrobObj W T α γ =
      (α • 1 - γ • W ^ 2).frobNorm ^ 2 + (W - γ • (W * T)).frobNorm ^ 2 := by
  rw [vbpFrobObj_eq_trace_mul_transpose, vbpRemainder_def, fromBlocks_transpose, transpose_zero,
    fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  rw [trace, Fintype.sum_sum_type]
  simp only [diag, fromBlocks_apply₁₁, fromBlocks_apply₂₂, Matrix.zero_apply,
    Finset.sum_const_zero, add_zero]
  change ((α • 1 - γ • W ^ 2) * (α • 1 - γ • W ^ 2)ᵀ +
      (W - γ • (W * T)) * (W - γ • (W * T))ᵀ).trace = _
  rw [trace_add, ← frobNorm_sq_eq_trace_mul_transpose, ← frobNorm_sq_eq_trace_mul_transpose]

private lemma frobNorm_sq_smul_one_sub_smul_sq {W : Matrix I I ℝ} (hW : W.IsSymm) (α γ : ℝ) :
    (α • (1 : Matrix I I ℝ) - γ • W ^ 2).frobNorm ^ 2 =
      α ^ 2 * (Fintype.card I : ℝ) - 2 * α * γ * (W ^ 2).trace + γ ^ 2 * (W ^ 4).trace := by
  have hW2 : (W ^ 2).IsSymm := by rw [IsSymm, sq, transpose_mul, hW.eq]
  have hsymm : (α • (1 : Matrix I I ℝ) - γ • W ^ 2)ᵀ = α • 1 - γ • W ^ 2 := by
    rw [transpose_sub, transpose_smul, transpose_one, transpose_smul, hW2.eq]
  have hW4 : W ^ 2 * W ^ 2 = W ^ 4 := by rw [← pow_add]
  rw [frobNorm_sq_eq_trace_mul_transpose, hsymm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, hW4,
    trace_sub, trace_smul, trace_one, smul_eq_mul]
  ring

private lemma frobNorm_sq_sub_smul_mul {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.IsSymm)
    (γ : ℝ) :
    (W - γ • (W * T)).frobNorm ^ 2 =
      (W ^ 2).trace - 2 * γ * (W ^ 2 * T).trace + γ ^ 2 * (W * T ^ 2 * W).trace := by
  have htrans : (W - γ • (W * T))ᵀ = W - γ • (T * W) := by
    rw [transpose_sub, transpose_smul, transpose_mul, hW.eq, hT.eq]
  have htr_comm : (W * (T * W)).trace = (W ^ 2 * T).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm (W * T) W, ← Matrix.mul_assoc, ← sq]
  have htr_comm2 : (W * T * W).trace = (W ^ 2 * T).trace := by
    rw [trace_mul_comm (W * T) W, ← Matrix.mul_assoc, ← sq]
  have hWT2W : W * T * (T * W) = W * T ^ 2 * W := by
    calc W * T * (T * W) = W * (T * T) * W := by simp only [Matrix.mul_assoc]
      _ = W * T ^ 2 * W := by rw [← sq]
  rw [frobNorm_sq_eq_trace_mul_transpose, htrans, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq W, hWT2W, trace_sub, trace_smul,
    smul_eq_mul, htr_comm, htr_comm2]
  ring

/-- Six-term trace expansion of `vbpFrobObj W T α γ` for symmetric real matrices `W` and `T`:
`f(α, γ) = α² |I| - 2 α γ tr(W²) + γ² tr(W⁴) + tr(W²) - 2 γ tr(W² T) + γ² tr(W T² W)`. -/
theorem vbpFrobObj_eq_trace_expansion {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.IsSymm)
    (α γ : ℝ) :
    vbpFrobObj W T α γ =
      α ^ 2 * (Fintype.card I : ℝ) - 2 * α * γ * (W ^ 2).trace + γ ^ 2 * (W ^ 4).trace +
        (W ^ 2).trace - 2 * γ * (W ^ 2 * T).trace + γ ^ 2 * (W * T ^ 2 * W).trace := by
  rw [vbpFrobObj_eq_add_frobNorm_sq, frobNorm_sq_smul_one_sub_smul_sq hW α γ,
    frobNorm_sq_sub_smul_mul hW hT γ]
  ring

end Square
end ObjectiveAndTrace

/-! ### 2. VBP quasi-optimal parameter and strict global optimality -/

section QuasiOptimalVBP

/-- Quasi-optimal parameter `α_VBP = γ ‖W‖_F² / |I|` minimizing `α ↦ vbpFrobObj W T α γ` for a
fixed parameter `γ : ℝ`. -/
noncomputable def vbpQuasiOptAlpha {I : Type*} [Fintype I] (W : Matrix I I ℝ) (γ : ℝ) : ℝ :=
  γ * W.frobNorm ^ 2 / (Fintype.card I : ℝ)

/-- Definitional expansion of `vbpQuasiOptAlpha`. -/
theorem vbpQuasiOptAlpha_def {I : Type*} [Fintype I] (W : Matrix I I ℝ) (γ : ℝ) :
    vbpQuasiOptAlpha W γ = γ * W.frobNorm ^ 2 / (Fintype.card I : ℝ) := by rfl

/-- At `γ = 0`, `vbpQuasiOptAlpha W 0` vanishes. -/
@[simp, grind =]
theorem vbpQuasiOptAlpha_zero_right {I : Type*} [Fintype I] (W : Matrix I I ℝ) :
    vbpQuasiOptAlpha W 0 = 0 := by simp [vbpQuasiOptAlpha_def]

/-- For the zero matrix `W = 0`, `vbpQuasiOptAlpha 0 γ` vanishes. -/
@[simp, grind =]
theorem vbpQuasiOptAlpha_zero_left {I : Type*} [Fintype I] (γ : ℝ) :
    vbpQuasiOptAlpha (0 : Matrix I I ℝ) γ = 0 := by simp [vbpQuasiOptAlpha_def]

/-- When `0 ≤ γ`, `vbpQuasiOptAlpha W γ` is nonnegative. -/
theorem vbpQuasiOptAlpha_nonneg {I : Type*} [Fintype I] (W : Matrix I I ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ vbpQuasiOptAlpha W γ := by
  rw [vbpQuasiOptAlpha_def]; exact div_nonneg (mul_nonneg hγ (sq_nonneg _)) (Nat.cast_nonneg _)

/-- For symmetric `W`, `vbpQuasiOptAlpha W γ` equals `γ * (W ^ 2).trace / |I|`. -/
theorem vbpQuasiOptAlpha_eq_trace_sq_div {I : Type*} [Fintype I] [DecidableEq I]
    {W : Matrix I I ℝ} (hW : W.IsSymm) (γ : ℝ) :
    vbpQuasiOptAlpha W γ = γ * (W ^ 2).trace / (Fintype.card I : ℝ) := by
  rw [vbpQuasiOptAlpha_def, isSymm_trace_sq_eq_frobNorm_sq hW]

/-- For symmetric indefinite `W` and `0 < γ`, the quasi-optimal parameter
`vbpQuasiOptAlpha W γ` is strictly positive. -/
theorem vbpQuasiOptAlpha_pos {I : Type*} [Fintype I] {W : Matrix I I ℝ}
    (hW : IsSymmIndefinite W) {γ : ℝ} (hγ : 0 < γ) : 0 < vbpQuasiOptAlpha W γ := by
  have : Nonempty I := hW.nonempty
  have hW_pos : 0 < W.frobNorm := (frobNorm_pos_iff W).mpr hW.ne_zero
  have hcard_pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [vbpQuasiOptAlpha_def]
  exact div_pos (mul_pos hγ (sq_pos_of_pos hW_pos)) hcard_pos

section CalculusAndOptimality
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact derivative `HasDerivAt` of `α ↦ vbpFrobObj W T α γ` for symmetric `W` and `T`. -/
theorem hasDerivAt_vbpFrobObj {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.IsSymm) (α γ : ℝ) :
    HasDerivAt (fun α' : ℝ ↦ vbpFrobObj W T α' γ)
      (2 * (Fintype.card I : ℝ) * α - 2 * γ * W.frobNorm ^ 2) α := by
  let c₀ : ℝ :=
    γ ^ 2 * (W ^ 4).trace + W.frobNorm ^ 2 - 2 * γ * (W ^ 2 * T).trace +
      γ ^ 2 * (W * T ^ 2 * W).trace
  have hfun : (fun α' : ℝ ↦ vbpFrobObj W T α' γ) =
      fun α' : ℝ ↦ (Fintype.card I : ℝ) * (α' * α') - (2 * γ * W.frobNorm ^ 2) * α' + c₀ := by
    funext α'
    rw [vbpFrobObj_eq_trace_expansion hW hT α' γ, isSymm_trace_sq_eq_frobNorm_sq hW]
    dsimp [c₀]; ring
  rw [hfun]
  have hsq : HasDerivAt (fun α' : ℝ ↦ α' * α') (1 * α + α * 1) α :=
    HasDerivAt.fun_mul (hasDerivAt_id α) (hasDerivAt_id α)
  have hd : HasDerivAt
      (fun α' : ℝ ↦ (Fintype.card I : ℝ) * (α' * α') - (2 * γ * W.frobNorm ^ 2) * α' + c₀)
      ((Fintype.card I : ℝ) * (1 * α + α * 1) - (2 * γ * W.frobNorm ^ 2) * 1) α :=
    HasDerivAt.add_const c₀
      (HasDerivAt.fun_sub (HasDerivAt.const_mul (Fintype.card I : ℝ) hsq)
        (HasDerivAt.const_mul (2 * γ * W.frobNorm ^ 2) (hasDerivAt_id α)))
  exact HasDerivAt.congr_deriv hd (by ring)

/-- Explicit derivative formula `∂_α f(α, γ) = 2 |I| α - 2 γ ‖W‖_F²` for symmetric `W` and `T`. -/
theorem deriv_vbpFrobObj {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.IsSymm) (α γ : ℝ) :
    deriv (fun α' : ℝ ↦ vbpFrobObj W T α' γ) α =
      2 * (Fintype.card I : ℝ) * α - 2 * γ * W.frobNorm ^ 2 :=
  (hasDerivAt_vbpFrobObj hW hT α γ).deriv

section Nonempty
variable [Nonempty I]

/-- Exact completion-of-square identity around `vbpQuasiOptAlpha W γ`:
`vbpFrobObj W T α γ - vbpFrobObj W T (vbpQuasiOptAlpha W γ) γ = |I| (α - vbpQuasiOptAlpha W γ)²`.
-/
theorem vbpFrobObj_sub_vbpQuasiOptAlpha {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.IsSymm)
    (α γ : ℝ) :
    vbpFrobObj W T α γ - vbpFrobObj W T (vbpQuasiOptAlpha W γ) γ =
      (Fintype.card I : ℝ) * (α - vbpQuasiOptAlpha W γ) ^ 2 := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [vbpFrobObj_eq_trace_expansion hW hT α γ,
    vbpFrobObj_eq_trace_expansion hW hT (vbpQuasiOptAlpha W γ) γ,
    isSymm_trace_sq_eq_frobNorm_sq hW, vbpQuasiOptAlpha_def]
  field_simp [hn]; ring

/-- Global optimality inequality
`vbpFrobObj W T (vbpQuasiOptAlpha W γ) γ ≤ vbpFrobObj W T α γ` for every `α : ℝ`. -/
theorem vbpFrobObj_vbpQuasiOptAlpha_le {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.IsSymm)
    (α γ : ℝ) : vbpFrobObj W T (vbpQuasiOptAlpha W γ) γ ≤ vbpFrobObj W T α γ := by
  have hsub := vbpFrobObj_sub_vbpQuasiOptAlpha hW hT α γ
  have hnn : 0 ≤ (Fintype.card I : ℝ) * (α - vbpQuasiOptAlpha W γ) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith

/-- `vbpFrobObj W T (vbpQuasiOptAlpha W γ) γ` is the least element of the range of
`α ↦ vbpFrobObj W T α γ`. -/
theorem isLeast_vbpFrobObj_range {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.IsSymm) (γ : ℝ) :
    IsLeast (Set.range fun α : ℝ ↦ vbpFrobObj W T α γ)
      (vbpFrobObj W T (vbpQuasiOptAlpha W γ) γ) := by
  refine ⟨⟨vbpQuasiOptAlpha W γ, rfl⟩, ?_⟩
  rintro _ ⟨α, rfl⟩
  exact vbpFrobObj_vbpQuasiOptAlpha_le hW hT α γ

/-- Strict global uniqueness of `vbpQuasiOptAlpha W γ`: `f(α_VBP, γ) < f(α, γ)` if and only if
`α ≠ α_VBP`. -/
theorem vbpFrobObj_vbpQuasiOptAlpha_lt_iff {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.IsSymm)
    (α γ : ℝ) :
    vbpFrobObj W T (vbpQuasiOptAlpha W γ) γ < vbpFrobObj W T α γ ↔ α ≠ vbpQuasiOptAlpha W γ := by
  have hcard_pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsub := vbpFrobObj_sub_vbpQuasiOptAlpha hW hT α γ
  refine ⟨fun hlt heq ↦ lt_irrefl _ (heq ▸ hlt), fun hne ↦ ?_⟩
  have hpos : 0 < (Fintype.card I : ℝ) * (α - vbpQuasiOptAlpha W γ) ^ 2 :=
    mul_pos hcard_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith

/-- `vbpFrobObj W T α γ` attains its global minimum value at `α` if and only if
`α = vbpQuasiOptAlpha W γ`. -/
theorem vbpFrobObj_eq_vbpQuasiOptAlpha_iff {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.IsSymm)
    (α γ : ℝ) :
    vbpFrobObj W T α γ = vbpFrobObj W T (vbpQuasiOptAlpha W γ) γ ↔ α = vbpQuasiOptAlpha W γ := by
  refine ⟨fun heq ↦ by_contra fun hne ↦ ?_, fun heq ↦ heq ▸ rfl⟩
  exact heq.symm.not_lt ((vbpFrobObj_vbpQuasiOptAlpha_lt_iff hW hT α γ).mpr hne)

/-- First-order calculus stationarity characterization: `∂_α f(α, γ) = 0` if and only if
`α = vbpQuasiOptAlpha W γ`. -/
theorem deriv_vbpFrobObj_eq_zero_iff {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.IsSymm)
    (α γ : ℝ) :
    deriv (fun α' : ℝ ↦ vbpFrobObj W T α' γ) α = 0 ↔ α = vbpQuasiOptAlpha W γ := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [deriv_vbpFrobObj hW hT α γ, vbpQuasiOptAlpha_def]
  refine ⟨fun h ↦ (eq_div_iff hn).mpr (by linarith), fun h ↦ ?_⟩
  rw [h]; field_simp [hn]; ring

end Nonempty
end CalculusAndOptimality
end QuasiOptimalVBP

/-! ### 3. Comparison preconditioner quasi-optimal parameters (VHSS, BS, MBP) -/

section ComparisonParameters

/-- Shen–Shi quasi-optimal parameter `α_VHSS = √(λ_min(T) λ_max(T))` for the VHSS block
preconditioner with symmetric positive definite `T`. -/
noncomputable def vhssQuasiOptAlpha {I : Type*} [Fintype I] {T : Matrix I I ℝ}
    (hT : T.PosDef) : ℝ :=
  Real.sqrt (hT.isHermitian.isSymm.minEigenvalue * hT.isHermitian.isSymm.maxEigenvalue)

/-- Definitional expansion of `vhssQuasiOptAlpha`. -/
theorem vhssQuasiOptAlpha_def {I : Type*} [Fintype I] {T : Matrix I I ℝ} (hT : T.PosDef) :
    vhssQuasiOptAlpha hT =
      Real.sqrt (hT.isHermitian.isSymm.minEigenvalue * hT.isHermitian.isSymm.maxEigenvalue) := by
  rfl

/-- `vhssQuasiOptAlpha hT` is nonnegative. -/
theorem vhssQuasiOptAlpha_nonneg {I : Type*} [Fintype I] {T : Matrix I I ℝ} (hT : T.PosDef) :
    0 ≤ vhssQuasiOptAlpha hT := Real.sqrt_nonneg _

/-- On a nonempty finite index type, `vhssQuasiOptAlpha hT` is strictly positive. -/
theorem vhssQuasiOptAlpha_pos {I : Type*} [Fintype I] [Nonempty I] {T : Matrix I I ℝ}
    (hT : T.PosDef) : 0 < vhssQuasiOptAlpha hT := by
  rw [vhssQuasiOptAlpha_def]
  exact Real.sqrt_pos.mpr (mul_pos hT.isSymm_minEigenvalue_pos hT.maxEigenvalue_pos)

/-- On a nonempty finite index type, `(vhssQuasiOptAlpha hT) ^ 2` equals `λ_min(T) * λ_max(T)`. -/
theorem vhssQuasiOptAlpha_sq {I : Type*} [Fintype I] [Nonempty I] {T : Matrix I I ℝ}
    (hT : T.PosDef) :
    (vhssQuasiOptAlpha hT) ^ 2 =
      hT.isHermitian.isSymm.minEigenvalue * hT.isHermitian.isSymm.maxEigenvalue := by
  rw [vhssQuasiOptAlpha_def]
  exact Real.sq_sqrt (mul_nonneg hT.isSymm_minEigenvalue_pos.le hT.maxEigenvalue_pos.le)

/-- Geometric-mean spectral enclosure `λ_min(T) ≤ vhssQuasiOptAlpha hT ≤ λ_max(T)` on a nonempty
finite index type. -/
theorem vhssQuasiOptAlpha_mem_Icc {I : Type*} [Fintype I] [Nonempty I] {T : Matrix I I ℝ}
    (hT : T.PosDef) :
    vhssQuasiOptAlpha hT ∈
      Set.Icc hT.isHermitian.isSymm.minEigenvalue hT.isHermitian.isSymm.maxEigenvalue := by
  have hle := hT.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
  have hmin_nn := hT.isSymm_minEigenvalue_pos.le
  have hmax_nn := hT.maxEigenvalue_pos.le
  rw [vhssQuasiOptAlpha_def]
  refine ⟨?_, ?_⟩
  · calc hT.isHermitian.isSymm.minEigenvalue
        = Real.sqrt (hT.isHermitian.isSymm.minEigenvalue ^ 2) := (Real.sqrt_sq hmin_nn).symm
      _ ≤ Real.sqrt
            (hT.isHermitian.isSymm.minEigenvalue * hT.isHermitian.isSymm.maxEigenvalue) :=
          Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul_of_nonneg_left hle hmin_nn)
  · calc Real.sqrt (hT.isHermitian.isSymm.minEigenvalue * hT.isHermitian.isSymm.maxEigenvalue)
        ≤ Real.sqrt (hT.isHermitian.isSymm.maxEigenvalue ^ 2) :=
          Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul_of_nonneg_right hle hmax_nn)
      _ = hT.isHermitian.isSymm.maxEigenvalue := Real.sqrt_sq hmax_nn

/-- Zhang–Dai quasi-optimal parameter `α_BS = (tr(T W² T) / |I|)^(1/4)` for the BS block
preconditioner. -/
noncomputable def bsQuasiOptAlpha {I : Type*} [Fintype I] [DecidableEq I]
    (W T : Matrix I I ℝ) : ℝ :=
  ((T * W ^ 2 * T).trace / (Fintype.card I : ℝ)) ^ ((1 : ℝ) / 4)

/-- Definitional expansion of `bsQuasiOptAlpha`. -/
theorem bsQuasiOptAlpha_def {I : Type*} [Fintype I] [DecidableEq I] (W T : Matrix I I ℝ) :
    bsQuasiOptAlpha W T = ((T * W ^ 2 * T).trace / (Fintype.card I : ℝ)) ^ ((1 : ℝ) / 4) := by
  rfl

/-- For symmetric real matrices `W` and `T`, `(T * W ^ 2 * T).trace` equals
`(W * T).frobNorm ^ 2`. -/
theorem trace_mul_sq_mul_eq_frobNorm_sq {I : Type*} [Fintype I] [DecidableEq I]
    {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.IsSymm) :
    (T * W ^ 2 * T).trace = (W * T).frobNorm ^ 2 := by
  rw [frobNorm_sq_eq_trace_transpose_mul, transpose_mul, hW.eq, hT.eq, sq]
  simp only [Matrix.mul_assoc]

/-- Frobenius-norm representation `bsQuasiOptAlpha W T = ((W * T).frobNorm ^ 2 / |I|) ^ (1 / 4)`
for symmetric `W` and `T`. -/
theorem bsQuasiOptAlpha_eq_frobNorm_rpow {I : Type*} [Fintype I] [DecidableEq I]
    {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.IsSymm) :
    bsQuasiOptAlpha W T = ((W * T).frobNorm ^ 2 / (Fintype.card I : ℝ)) ^ ((1 : ℝ) / 4) := by
  rw [bsQuasiOptAlpha_def, trace_mul_sq_mul_eq_frobNorm_sq hW hT]

/-- For symmetric `W` and `T`, `bsQuasiOptAlpha W T` is nonnegative. -/
theorem bsQuasiOptAlpha_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.IsSymm) : 0 ≤ bsQuasiOptAlpha W T := by
  rw [bsQuasiOptAlpha_eq_frobNorm_rpow hW hT]
  exact Real.rpow_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) _

/-- Under the standing hypotheses `IsSymmIndefinite W` and `T.PosDef`, `bsQuasiOptAlpha W T` is
strictly positive. -/
theorem bsQuasiOptAlpha_pos {I : Type*} [Fintype I] [DecidableEq I]
    {W T : Matrix I I ℝ} (hW : IsSymmIndefinite W) (hT : T.PosDef) : 0 < bsQuasiOptAlpha W T := by
  have : Nonempty I := hW.nonempty
  have hWT_ne : W * T ≠ 0 := fun h0 ↦ hW.ne_zero <| by
    calc W = W * (T * T⁻¹) := by
            rw [mul_nonsing_inv T (T.isUnit_iff_isUnit_det.mp hT.isUnit), Matrix.mul_one]
      _ = (W * T) * T⁻¹ := (Matrix.mul_assoc W T T⁻¹).symm
      _ = 0 := by rw [h0, Matrix.zero_mul]
  have hWT_pos : 0 < (W * T).frobNorm := (frobNorm_pos_iff (W * T)).mpr hWT_ne
  have hcard_pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [bsQuasiOptAlpha_eq_frobNorm_rpow hW.isSymm hT.isHermitian.isSymm]
  exact Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hWT_pos) hcard_pos) _

/-- Balani–Hajarian quasi-optimal parameter `α_MBP = (δ_max² + δ_min² + 2) / 2` for the MBP block
preconditioner. -/
noncomputable def mbpQuasiOptAlpha (δmin δmax : ℝ) : ℝ := (δmax ^ 2 + δmin ^ 2 + 2) / 2

/-- Definitional expansion of `mbpQuasiOptAlpha`. -/
theorem mbpQuasiOptAlpha_def (δmin δmax : ℝ) :
    mbpQuasiOptAlpha δmin δmax = (δmax ^ 2 + δmin ^ 2 + 2) / 2 := by rfl

/-- Unconditional lower bound `1 ≤ mbpQuasiOptAlpha δmin δmax` for all `δmin, δmax : ℝ`. -/
theorem one_le_mbpQuasiOptAlpha (δmin δmax : ℝ) : 1 ≤ mbpQuasiOptAlpha δmin δmax := by
  rw [mbpQuasiOptAlpha_def]; nlinarith [sq_nonneg δmin, sq_nonneg δmax]

/-- Unconditional strict positivity `0 < mbpQuasiOptAlpha δmin δmax`. -/
theorem mbpQuasiOptAlpha_pos (δmin δmax : ℝ) : 0 < mbpQuasiOptAlpha δmin δmax :=
  lt_of_lt_of_le zero_lt_one (one_le_mbpQuasiOptAlpha δmin δmax)

/-- Matrix specialization of `mbpQuasiOptAlpha` evaluated at the extremal singular values
`δ_min = (T⁻¹ * W).minSingularValue` and `δ_max = (T⁻¹ * W).maxSingularValue`. -/
noncomputable def mbpSingularQuasiOptAlpha {I : Type*} [Fintype I] [DecidableEq I]
    (W T : Matrix I I ℝ) : ℝ :=
  mbpQuasiOptAlpha (T⁻¹ * W).minSingularValue (T⁻¹ * W).maxSingularValue

/-- Definitional expansion of `mbpSingularQuasiOptAlpha`. -/
theorem mbpSingularQuasiOptAlpha_def {I : Type*} [Fintype I] [DecidableEq I]
    (W T : Matrix I I ℝ) :
    mbpSingularQuasiOptAlpha W T =
      mbpQuasiOptAlpha (T⁻¹ * W).minSingularValue (T⁻¹ * W).maxSingularValue := by rfl

/-- Unconditional lower bound `1 ≤ mbpSingularQuasiOptAlpha W T`. -/
theorem one_le_mbpSingularQuasiOptAlpha {I : Type*} [Fintype I] [DecidableEq I]
    (W T : Matrix I I ℝ) : 1 ≤ mbpSingularQuasiOptAlpha W T :=
  one_le_mbpQuasiOptAlpha _ _

/-- Under `IsSymmIndefinite W` and `T.PosDef`, `1 < mbpSingularQuasiOptAlpha W T`. -/
theorem one_lt_mbpSingularQuasiOptAlpha {I : Type*} [Fintype I] [DecidableEq I]
    {W T : Matrix I I ℝ} (hW : IsSymmIndefinite W) (hT : T.PosDef) :
    1 < mbpSingularQuasiOptAlpha W T := by
  have hTW_ne : T⁻¹ * W ≠ 0 := fun h0 ↦ hW.ne_zero <| by
    calc W = (T * T⁻¹) * W := by
            rw [mul_nonsing_inv T (T.isUnit_iff_isUnit_det.mp hT.isUnit), Matrix.one_mul]
      _ = T * (T⁻¹ * W) := Matrix.mul_assoc T T⁻¹ W
      _ = 0 := by rw [h0, Matrix.mul_zero]
  have hmax_pos : 0 < (T⁻¹ * W).maxSingularValue :=
    (maxSingularValue_pos_iff (T⁻¹ * W)).mpr hTW_ne
  rw [mbpSingularQuasiOptAlpha_def, mbpQuasiOptAlpha_def]
  nlinarith [sq_pos_of_pos hmax_pos, sq_nonneg (T⁻¹ * W).minSingularValue]

end ComparisonParameters

/-! ### 4. Exact Frobenius-norm formulas on 2D DST-I operators and `2 × 2` grid evaluations -/

section DSTFrobeniusAndExamples

/-- Exact squared Frobenius-norm formula for any operator diagonalized by the orthonormal 2D DST-I
transform `dstTwoMatrix m`: `A.frobNorm ^ 2 = ∑ pq, (d pq) ^ 2`. -/
theorem frobNorm_sq_of_eq_dstTwoMatrix_mul_diagonal {m : ℕ}
    {A : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ} {d : Fin m × Fin m → ℝ}
    (hA : A = dstTwoMatrix m * diagonal d * dstTwoMatrix m) :
    A.frobNorm ^ 2 = ∑ pq : Fin m × Fin m, (d pq) ^ 2 := by
  have hSymm : A.IsSymm := by
    rw [IsSymm, hA, transpose_mul, transpose_mul, (isSymm_dstTwoMatrix m).eq, diagonal_transpose,
      Matrix.mul_assoc]
  have hsq : A * A = dstTwoMatrix m * diagonal (fun pq ↦ (d pq) ^ 2) * dstTwoMatrix m := by
    calc A * A = (dstTwoMatrix m * diagonal d * dstTwoMatrix m) *
            (dstTwoMatrix m * diagonal d * dstTwoMatrix m) := by rw [hA]
      _ = dstTwoMatrix m * diagonal d * (dstTwoMatrix m * dstTwoMatrix m) *
            diagonal d * dstTwoMatrix m := by simp only [Matrix.mul_assoc]
      _ = dstTwoMatrix m * (diagonal d * diagonal d) * dstTwoMatrix m := by
            rw [dstTwoMatrix_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = dstTwoMatrix m * diagonal (fun pq ↦ (d pq) ^ 2) * dstTwoMatrix m := by
            rw [diagonal_mul_diagonal]
            exact congrArg (fun M ↦ dstTwoMatrix m * M * dstTwoMatrix m)
              (congrArg diagonal (funext fun pq ↦ (sq (d pq)).symm))
  rw [frobNorm_sq_eq_trace_transpose_mul, hSymm.eq, hsq, trace_mul_comm, ← Matrix.mul_assoc,
    dstTwoMatrix_mul_self, Matrix.one_mul, trace_diagonal]

/-- Closed-form `vbpQuasiOptAlpha` formula for any operator on `Fin m × Fin m` diagonalized by
`dstTwoMatrix m`. -/
theorem vbpQuasiOptAlpha_of_eq_dstTwoMatrix_mul_diagonal {m : ℕ}
    {A : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ} {d : Fin m × Fin m → ℝ}
    (hA : A = dstTwoMatrix m * diagonal d * dstTwoMatrix m) (γ : ℝ) :
    vbpQuasiOptAlpha A γ = γ * (∑ pq : Fin m × Fin m, (d pq) ^ 2) / ((m : ℝ) ^ 2) := by
  rw [vbpQuasiOptAlpha_def, frobNorm_sq_of_eq_dstTwoMatrix_mul_diagonal hA, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, sq]

/-- Exact spectral sum-of-squares formula for `(helmholtzTestW m ω).frobNorm ^ 2`. -/
theorem frobNorm_sq_helmholtzTestW (m : ℕ) (ω : ℝ) :
    (helmholtzTestW m ω).frobNorm ^ 2 =
      ∑ pq : Fin m × Fin m,
        (-((3 - Real.sqrt 3) * ω ^ 2) / ((m : ℝ) + 1) ^ 2 +
          poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2) ^ 2 :=
  frobNorm_sq_of_eq_dstTwoMatrix_mul_diagonal (helmholtzTestW_eq_dstTwoMatrix_mul_diagonal m ω)

/-- Exact spectral sum-of-squares formula for `(structTestW m ω).frobNorm ^ 2`. -/
theorem frobNorm_sq_structTestW (m : ℕ) (ω : ℝ) :
    (structTestW m ω).frobNorm ^ 2 =
      ∑ pq : Fin m × Fin m,
        (-(ω ^ 2) / ((m : ℝ) + 1) ^ 2 +
          poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2) ^ 2 :=
  frobNorm_sq_of_eq_dstTwoMatrix_mul_diagonal (structTestW_eq_dstTwoMatrix_mul_diagonal m ω)

private lemma sum_fin_two_prod (f : Fin 2 × Fin 2 → ℝ) :
    (∑ pq : Fin 2 × Fin 2, f pq) = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring

/-- Closed-form squared Frobenius norm of `structTestW 2 ω` on the `2 × 2` interior grid. -/
theorem frobNorm_sq_structTestW_two (ω : ℝ) :
    (structTestW 2 ω).frobNorm ^ 2 =
      (-(ω ^ 2) / 9 + 2) ^ 2 + 2 * (-(ω ^ 2) / 9 + 4) ^ 2 + (-(ω ^ 2) / 9 + 6) ^ 2 := by
  rw [frobNorm_sq_structTestW, sum_fin_two_prod]
  simp only [poissonTridiagEig_two_zero, poissonTridiagEig_two_one]; norm_num; ring

/-- At `(m = 2, ω = 6)`, `(structTestW 2 6).frobNorm ^ 2 = 8`. -/
theorem frobNorm_sq_structTestW_two_six : (structTestW 2 6).frobNorm ^ 2 = 8 := by
  rw [frobNorm_sq_structTestW_two]; norm_num

/-- Exact evaluation `vbpQuasiOptAlpha (structTestW 2 6) γ = 2 * γ` on the symmetric indefinite
structural dynamics test operator at `(m = 2, ω = 6)`. -/
theorem vbpQuasiOptAlpha_structTestW_two_six (γ : ℝ) :
    vbpQuasiOptAlpha (structTestW 2 6) γ = 2 * γ := by
  rw [vbpQuasiOptAlpha_def, frobNorm_sq_structTestW_two_six, Fintype.card_prod, Fintype.card_fin]
  norm_num; ring

/-- Closed-form squared Frobenius norm of `helmholtzTestW 2 ω` on the `2 × 2` interior grid. -/
theorem frobNorm_sq_helmholtzTestW_two (ω : ℝ) :
    (helmholtzTestW 2 ω).frobNorm ^ 2 =
      (-((3 - Real.sqrt 3) * ω ^ 2) / 9 + 2) ^ 2 +
        2 * (-((3 - Real.sqrt 3) * ω ^ 2) / 9 + 4) ^ 2 +
        (-((3 - Real.sqrt 3) * ω ^ 2) / 9 + 6) ^ 2 := by
  rw [frobNorm_sq_helmholtzTestW, sum_fin_two_prod]
  simp only [poissonTridiagEig_two_zero, poissonTridiagEig_two_one]; norm_num; ring

/-- At `(m = 2, ω = 6)`, `(helmholtzTestW 2 6).frobNorm ^ 2 = 456 - 256 * √3`. -/
theorem frobNorm_sq_helmholtzTestW_two_six :
    (helmholtzTestW 2 6).frobNorm ^ 2 = 456 - 256 * Real.sqrt 3 := by
  rw [frobNorm_sq_helmholtzTestW_two]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination 64 * hsq

/-- Exact evaluation `vbpQuasiOptAlpha (helmholtzTestW 2 6) γ = (114 - 64 * √3) * γ` on the
symmetric indefinite Helmholtz test operator at `(m = 2, ω = 6)`. -/
theorem vbpQuasiOptAlpha_helmholtzTestW_two_six (γ : ℝ) :
    vbpQuasiOptAlpha (helmholtzTestW 2 6) γ = (114 - 64 * Real.sqrt 3) * γ := by
  rw [vbpQuasiOptAlpha_def, frobNorm_sq_helmholtzTestW_two_six, Fintype.card_prod,
    Fintype.card_fin]
  norm_num; ring

/-- Closed-form VHSS quasi-optimal parameter on `helmholtzTestT 2 τ`. -/
theorem vhssQuasiOptAlpha_helmholtzTestT_two (τ : ℝ) :
    vhssQuasiOptAlpha (posDef_helmholtzTestT 2 τ) =
      Real.sqrt ((((3 + Real.sqrt 3) * τ ^ 2) / 9 + 2) *
        (((3 + Real.sqrt 3) * τ ^ 2) / 9 + 6)) := by
  rw [vhssQuasiOptAlpha_def, minEigenvalue_helmholtzTestT_two, maxEigenvalue_helmholtzTestT_two]

/-- Closed-form VHSS quasi-optimal parameter on `structTestT 2 ω τ` for `0 < ω` and `0 ≤ τ`. -/
theorem vhssQuasiOptAlpha_structTestT_two {ω τ : ℝ} (hω : 0 < ω) (hτ : 0 ≤ τ) :
    vhssQuasiOptAlpha (posDef_structTestT 2 hω hτ) =
      Real.sqrt (((10 * ω) / 9 + 2 * τ) * ((10 * ω) / 9 + 6 * τ)) := by
  rw [vhssQuasiOptAlpha_def, minEigenvalue_structTestT_two ω hτ,
    maxEigenvalue_structTestT_two ω hτ]

end DSTFrobeniusAndExamples

/-! ### 5. End-to-end joint verification on 2D finite-difference PDE operators -/

section JointIntendedDomainVerification

private lemma sqrt_three_bounds :
    (173 : ℝ) / 100 < Real.sqrt 3 ∧ Real.sqrt 3 < (174 : ℝ) / 100 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  exact ⟨by nlinarith, by nlinarith⟩

/-- **End-to-end intended-domain verification on the 2D Helmholtz test system**: for the `4 × 4`
indefinite 2D Dirichlet Laplacian Helmholtz matrices `W = helmholtzTestW 2 6` and
`T = helmholtzTestT 2 1` on `Fin 2 × Fin 2` (`8 × 8` real block system) at `γ = 1` and the
Frobenius-optimal parameter `α = vbpQuasiOptAlpha W 1`, all standing assumptions, singular-value
convergence bounds, eigenvalue enclosures, non-resonance eigenvector independence hypotheses,
minimal-polynomial degree bounds, and exact-arithmetic GMRES `5`-step termination hold
simultaneously. -/
theorem helmholtzTest_two_six_joint_vbp_theory :
    let W := helmholtzTestW 2 6
    let T := helmholtzTestT 2 1
    let hT : T.PosDef := posDef_helmholtzTestT 2 1
    let γ : ℝ := 1
    let α : ℝ := vbpQuasiOptAlpha W γ
    IsSymmIndefinite W ∧
      0 < α ∧
      max 0 (vbpSingularBeta W hT) < α ∧
      spectralRadius ℂ ((vbpIterMatrix W T α γ).map Complex.ofReal) < 1 ∧
      (∀ (g f : Fin 2 × Fin 2 → ℝ) (u₀ : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → ℝ),
        Filter.Tendsto (fun k : ℕ ↦ (vbpStep W T α γ g f)^[k] u₀) Filter.atTop
          (nhds ((cslBlockMatrix W T)⁻¹ *ᵥ Sum.elim g f))) ∧
      spectrum ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) ⊆
        {1} ∪ Set.Icc (vbpSpecLower W hT α) (vbpSpecUpper W hT α) ∧
      (∀ μ ∈ spectrum ℝ W, α / γ ≠ μ ^ 2) ∧
      (∃ (r : ℕ) (x : Fin r → (Fin 2 × Fin 2 → ℝ)),
        r = (W * T⁻¹ * W - α • 1).rank ∧
          LinearIndependent ℝ (Sum.elim (vbpCase1Eigvec W T α γ) (vbpCase2Eigvec W T x))) ∧
      (minpoly ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T)).natDegree ≤ 5 ∧
      (∀ d x₀ : EuclideanSpace ℝ ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)),
        let A_prec := (vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T
        let b_prec := ((vbpPrecond W T α γ)⁻¹).toEuclideanLin d
        b_prec - A_prec.toEuclideanLin (A_prec.gmresIterate b_prec x₀ 5) = 0 ∧
          A_prec.gmresIterate b_prec x₀ 5 = (cslBlockMatrix W T)⁻¹.toEuclideanLin d) := by
  dsimp only
  set W := helmholtzTestW 2 6
  set T := helmholtzTestT 2 1
  set hT : T.PosDef := posDef_helmholtzTestT 2 1
  set γ : ℝ := 1
  set α : ℝ := vbpQuasiOptAlpha W γ
  have hW : IsSymmIndefinite W := isSymmIndefinite_helmholtzTestW_two_six
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_three_bounds
  have hα_val : α = 114 - 64 * Real.sqrt 3 := by
    simpa [α, W, γ] using vbpQuasiOptAlpha_helmholtzTestW_two_six 1
  have hα_gt : (5 / 2 : ℝ) < α := by rw [hα_val]; linarith
  have hα_pos : 0 < α := by linarith
  have hW_sig : W.maxSingularValue ^ 2 < 14 := by
    have hle : W.maxSingularValue ^ 2 ≤ W.frobNorm ^ 2 :=
      pow_le_pow_left₀ (maxSingularValue_nonneg W) (maxSingularValue_le_frobNorm W) 2
    have hfrob : W.frobNorm ^ 2 = 456 - 256 * Real.sqrt 3 := frobNorm_sq_helmholtzTestW_two_six
    linarith
  have hT_min : (5 / 2 : ℝ) < hT.isHermitian.isSymm.minEigenvalue := by
    have heq : hT.isHermitian.isSymm = isSymm_helmholtzTestT 2 1 := Subsingleton.elim _ _
    rw [heq, minEigenvalue_helmholtzTestT_two_one]
    linarith
  have hβ_lt : max 0 (vbpSingularBeta W hT) < α := by
    refine max_lt hα_pos ?_
    rw [vbpSingularBeta_def]
    have hdiv : W.maxSingularValue ^ 2 / hT.isHermitian.isSymm.minEigenvalue ≤ 14 / (5 / 2) := by
      have h1 : W.maxSingularValue ^ 2 / hT.isHermitian.isSymm.minEigenvalue ≤
          W.maxSingularValue ^ 2 / (5 / 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hT_min.le
      linarith
    linarith
  have hμ_ne : ∀ μ ∈ spectrum ℝ W, α / γ ≠ μ ^ 2 := by
    intro μ hμ
    rw [spectrum_helmholtzTestW_two 6] at hμ
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [hα_val, show γ = 1 from rfl, div_one]
    rcases hμ with rfl | rfl | rfl <;> intro heq <;> nlinarith
  obtain ⟨hρ, htend⟩ := vbpIterMatrix_spectralRadius_lt_one_of_singular_bound hW hT γ hβ_lt
  have hspec := (vbp_precond_eig_one_and_spectrum hW hT hα_pos γ).2.2.2
  obtain ⟨r, x, _, hr_eq, _, _, hli⟩ :=
    exists_max_case2_eigenvectors hW hT hα_pos zero_lt_one hμ_ne
  have hcard : Fintype.card (Fin 2 × Fin 2) + 1 = 5 := by decide
  have hminpoly : (minpoly ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T)).natDegree ≤ 5 := by
    simpa [hcard] using minpoly_natDegree_vbpPrecond_inv_mul_le (W := W) (γ := γ) hT hα_pos.le
  refine ⟨hW, hα_pos, hβ_lt, hρ, htend, hspec, hμ_ne, ⟨r, x, hr_eq, hli⟩, hminpoly, fun d x₀ ↦ ?_⟩
  simpa [hcard] using vbp_gmres_terminates_in_card_add_one hW hT hα_pos γ d x₀

/-- **End-to-end intended-domain verification on the 2D structural dynamics test system**: for
`W = structTestW 2 6`, `T = structTestT 2 6 10` on `Fin 2 × Fin 2`, **every** `γ > 0` (including
`γ = 10⁻⁶`), and the Frobenius-optimal parameter `α = vbpQuasiOptAlpha W γ = 2 γ`, all VBP
convergence, spectral, non-resonance eigenvector (`r ≥ 1`, hence `≥ 5` linearly independent
eigenvectors), minimal-polynomial, and `5`-step GMRES termination theorems hold simultaneously. -/
theorem structTest_two_six_joint_vbp_theory {γ : ℝ} (hγ : 0 < γ) :
    let W := structTestW 2 6
    let T := structTestT 2 6 10
    let hT : T.PosDef := posDef_structTestT 2 (by norm_num) (by norm_num)
    let α : ℝ := vbpQuasiOptAlpha W γ
    IsSymmIndefinite W ∧
      0 < α ∧
      vbpSingularBeta W hT < 0 ∧
      spectralRadius ℂ ((vbpIterMatrix W T α γ).map Complex.ofReal) < 1 ∧
      (∀ (g f : Fin 2 × Fin 2 → ℝ) (u₀ : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → ℝ),
        Filter.Tendsto (fun k : ℕ ↦ (vbpStep W T α γ g f)^[k] u₀) Filter.atTop
          (nhds ((cslBlockMatrix W T)⁻¹ *ᵥ Sum.elim g f))) ∧
      spectrum ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) ⊆
        {1} ∪ Set.Icc (vbpSpecLower W hT α) (vbpSpecUpper W hT α) ∧
      (∀ μ ∈ spectrum ℝ W, α / γ ≠ μ ^ 2) ∧
      (∃ (r : ℕ) (x : Fin r → (Fin 2 × Fin 2 → ℝ)),
        1 ≤ r ∧ r ≤ 4 ∧
          LinearIndependent ℝ (Sum.elim (vbpCase1Eigvec W T α γ) (vbpCase2Eigvec W T x))) ∧
      (minpoly ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T)).natDegree ≤ 5 ∧
      (∀ d x₀ : EuclideanSpace ℝ ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)),
        let A_prec := (vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T
        let b_prec := ((vbpPrecond W T α γ)⁻¹).toEuclideanLin d
        b_prec - A_prec.toEuclideanLin (A_prec.gmresIterate b_prec x₀ 5) = 0 ∧
          A_prec.gmresIterate b_prec x₀ 5 = (cslBlockMatrix W T)⁻¹.toEuclideanLin d) := by
  dsimp only
  set W := structTestW 2 6
  set T := structTestT 2 6 10
  set hT : T.PosDef := posDef_structTestT 2 (by norm_num) (by norm_num)
  set α : ℝ := vbpQuasiOptAlpha W γ
  have hW : IsSymmIndefinite W := isSymmIndefinite_structTestW_two_six
  have hα_eq : α = 2 * γ := vbpQuasiOptAlpha_structTestW_two_six γ
  have hα_pos : 0 < α := by linarith
  have hW_sig : W.maxSingularValue ^ 2 ≤ 8 := by
    have hle : W.maxSingularValue ^ 2 ≤ W.frobNorm ^ 2 :=
      pow_le_pow_left₀ (maxSingularValue_nonneg W) (maxSingularValue_le_frobNorm W) 2
    linarith [frobNorm_sq_structTestW_two_six]
  have hT_min : hT.isHermitian.isSymm.minEigenvalue = 80 / 3 := by
    have heq : hT.isHermitian.isSymm = isSymm_structTestT 2 6 10 := Subsingleton.elim _ _
    rw [heq, minEigenvalue_structTestT_two 6 (by norm_num)]
    norm_num
  have hβ_neg : vbpSingularBeta W hT < 0 := by
    rw [vbpSingularBeta_def, hT_min]
    linarith
  have hβ_lt : max 0 (vbpSingularBeta W hT) < α := max_lt hα_pos (hβ_neg.trans hα_pos)
  have hμ_ne : ∀ μ ∈ spectrum ℝ W, α / γ ≠ μ ^ 2 := by
    intro μ hμ
    have hratio : α / γ = 2 := by rw [hα_eq, mul_div_cancel_right₀ 2 hγ.ne']
    rw [hratio]
    rw [spectrum_structTestW 2 6] at hμ
    rcases hμ with ⟨⟨p, q⟩, rfl⟩
    fin_cases p <;> fin_cases q <;>
      simp [poissonTridiagEig_two_zero, poissonTridiagEig_two_one] <;> norm_num
  obtain ⟨hρ, htend⟩ := vbpIterMatrix_spectralRadius_lt_one_of_singular_bound hW hT γ hβ_lt
  have hspec := (vbp_precond_eig_one_and_spectrum hW hT hα_pos γ).2.2.2
  obtain ⟨r, x, _, hr_eq, hx_li, _, hli⟩ :=
    exists_max_case2_eigenvectors hW hT hα_pos hγ hμ_ne
  have hr_le : r ≤ 4 := by
    have hle := hx_li.fintype_card_le_finrank
    simpa [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] using hle
  have hr_pos : 1 ≤ r := by
    rw [hr_eq]
    let v : Fin 2 × Fin 2 → ℝ := dstTwoMatrix 2 *ᵥ Pi.single ((0 : Fin 2), (1 : Fin 2)) 1
    have hUv : dstTwoMatrix 2 *ᵥ v = Pi.single ((0 : Fin 2), (1 : Fin 2)) 1 := by
      dsimp [v]; rw [mulVec_mulVec, dstTwoMatrix_mul_self, one_mulVec]
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have h1 := congr_fun hUv ((0 : Fin 2), (1 : Fin 2))
      rw [h0, mulVec_zero, Pi.zero_apply, Pi.single_eq_same] at h1
      exact one_ne_zero h1.symm
    have hWv : W *ᵥ v = 0 := by
      change structTestW 2 6 *ᵥ v = 0
      rw [structTestW_eq_dstTwoMatrix_mul_diagonal 2 6, Matrix.mul_assoc, ← mulVec_mulVec,
        ← mulVec_mulVec, hUv, diagonal_mulVec_single]
      have hd0 : (-(6 ^ 2 : ℝ) / (((2 : ℕ) : ℝ) + 1) ^ 2 +
          poissonTridiagEig 2 ((0 : Fin 2), (1 : Fin 2)).1 +
          poissonTridiagEig 2 ((0 : Fin 2), (1 : Fin 2)).2) * 1 = 0 := by
        dsimp only
        rw [poissonTridiagEig_two_zero, poissonTridiagEig_two_one]
        norm_num
      rw [hd0, Pi.single_zero, mulVec_zero]
    have hMv_ne : (W * T⁻¹ * W - α • 1) *ᵥ v ≠ 0 := by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hWv, mulVec_zero, mulVec_zero, zero_sub,
        smul_mulVec, one_mulVec, neg_ne_zero]
      exact smul_ne_zero hα_pos.ne' hv_ne
    have hnt : Nontrivial (LinearMap.range (W * T⁻¹ * W - α • 1).mulVecLin) :=
      ⟨⟨0, Submodule.zero_mem _⟩, ⟨(W * T⁻¹ * W - α • 1) *ᵥ v, ⟨v, rfl⟩⟩,
        fun h ↦ hMv_ne (Subtype.ext_iff.mp h).symm⟩
    exact Nat.succ_le_of_lt Module.finrank_pos
  have hcard : Fintype.card (Fin 2 × Fin 2) + 1 = 5 := by decide
  have hminpoly : (minpoly ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T)).natDegree ≤ 5 := by
    simpa [hcard] using minpoly_natDegree_vbpPrecond_inv_mul_le (W := W) (γ := γ) hT hα_pos.le
  refine ⟨hW, hα_pos, hβ_neg, hρ, htend, hspec, hμ_ne, ⟨r, x, hr_pos, hr_le, hli⟩, hminpoly,
    fun d x₀ ↦ ?_⟩
  simpa [hcard] using vbp_gmres_terminates_in_card_add_one hW hT hα_pos γ d x₀

end JointIntendedDomainVerification

end Papers.arxiv_2608_29985
