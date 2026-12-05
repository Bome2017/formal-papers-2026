module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uliana Parkina, Askar Tsyganov, Sergei
   Kudriashov, Sergey Samsonov, Maxim Rakhuba, "Fast Differentiable SVD on GPU via Polar
   Decomposition", arXiv:2609.32505, https://arxiv.org/abs/2609.32505. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2609_32505.PolarBackward

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Classical Low-Rank and Full-Rank SVD Backward Differentiation

Formalization of Appendix G (`\label{appendix:existing}`, `appendix.tex:951-1029`) of Parkina,
Tsyganov, Kudriashov, Samsonov, and Rakhuba, *Fast Differentiable SVD on GPU via Polar
Decomposition* (`arXiv:2609.32505`), covering reverse-mode SVD differentiation for simple positive
singular values:

1. **Low-rank SVD backward (`\label{thm:lowrank_svd_backward}`, `\eqref{eq:defF}`)**:
   `svdLowRankBackwardGrad` + linearity API, first-order differential inversion,
   `frobenius_inner_svdLowRankBackwardGrad_eq`, and `hasDerivAt_loss_along_svd_curve`.
2. **Full-rank SVD backward & sign discrepancy (`\label{cor:fullrank_svd_backward}`)**:
   repaired `svdFullRankBackwardGrad`, printed `svdFullRankBackwardGradPrinted`, reduction from
   `svdLowRankBackwardGrad`, `exists_local_smooth_thin_svd_of_injective`,
   `hasFDerivAt_loss_of_fullrank_simple_svd`, and the `3 × 2` sign-discrepancy counterexample.

## Formalization notes

* `appendix.tex:1021` (`\label{cor:fullrank_svd_backward}`, `arXiv:2609.32505v1`): the source
  prints a minus sign on `(I_m - U U^\top) \overline{U} S^{-1} V^\top` (formalized literally as
  `svdFullRankBackwardGradPrinted`), whereas `+` is required to match
  `\label{thm:lowrank_svd_backward}` when `m > n` (formalized as `svdFullRankBackwardGrad`,
  and proven via the `3 × 2` sign-discrepancy counterexample
  `cor_fullrank_svd_backward_printed_counterexample_fin3_fin2`).
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2609_32505

open Matrix

/-! ### 1. Low-Rank SVD Backward Formula and Differential Inversion -/

section LowRankSvdBackward

/-- Classical reverse-mode low-rank SVD backward gradient formula
(`\label{thm:lowrank_svd_backward}`) for `A = U * diagonal σ * Vᵀ` with positive distinct
singular values `σ` and incoming sensitivities `(Ubar, Sbar, Vbar)`. -/
noncomputable def svdLowRankBackwardGrad {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq m] [DecidableEq p] [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ)
    (V : Matrix p n ℝ) (Ubar : Matrix m n ℝ) (Sbar : Matrix n n ℝ) (Vbar : Matrix p n ℝ) :
    Matrix m p ℝ :=
  (U * (svdGapInvMask σ ⊙ (Uᵀ * Ubar - Ubarᵀ * U)) * diagonal σ +
    (1 - U * Uᵀ) * Ubar * diagonal (fun i ↦ (σ i)⁻¹)) * Vᵀ +
    U * ((1 : Matrix n n ℝ) ⊙ Sbar) * Vᵀ +
    U * (diagonal σ * (svdGapInvMask σ ⊙ (Vᵀ * Vbar - Vbarᵀ * V)) * Vᵀ +
      diagonal (fun i ↦ (σ i)⁻¹) * Vbarᵀ * (1 - V * Vᵀ))

/-- Definitional expansion of `svdLowRankBackwardGrad`. -/
theorem svdLowRankBackwardGrad_def {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq m] [DecidableEq p] [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ)
    (V : Matrix p n ℝ) (Ubar : Matrix m n ℝ) (Sbar : Matrix n n ℝ) (Vbar : Matrix p n ℝ) :
    svdLowRankBackwardGrad U σ V Ubar Sbar Vbar =
      (U * (svdGapInvMask σ ⊙ (Uᵀ * Ubar - Ubarᵀ * U)) * diagonal σ +
        (1 - U * Uᵀ) * Ubar * diagonal (fun i ↦ (σ i)⁻¹)) * Vᵀ +
        U * ((1 : Matrix n n ℝ) ⊙ Sbar) * Vᵀ +
        U * (diagonal σ * (svdGapInvMask σ ⊙ (Vᵀ * Vbar - Vbarᵀ * V)) * Vᵀ +
          diagonal (fun i ↦ (σ i)⁻¹) * Vbarᵀ * (1 - V * Vᵀ)) := by rfl

/-- `svdLowRankBackwardGrad` vanishes when all incoming sensitivities are `0`. -/
@[simp, grind =] theorem svdLowRankBackwardGrad_zero {m p n : Type*} [Fintype m] [Fintype p]
    [Fintype n] [DecidableEq m] [DecidableEq p] [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ)
    (V : Matrix p n ℝ) : svdLowRankBackwardGrad U σ V 0 0 0 = 0 := by
  simp [svdLowRankBackwardGrad_def]

/-- `svdLowRankBackwardGrad` is additive in `(Ubar, Sbar, Vbar)`. -/
theorem svdLowRankBackwardGrad_add {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq m] [DecidableEq p] [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ)
    (V : Matrix p n ℝ) (Ubar₁ Ubar₂ : Matrix m n ℝ) (Sbar₁ Sbar₂ : Matrix n n ℝ)
    (Vbar₁ Vbar₂ : Matrix p n ℝ) :
    svdLowRankBackwardGrad U σ V (Ubar₁ + Ubar₂) (Sbar₁ + Sbar₂) (Vbar₁ + Vbar₂) =
      svdLowRankBackwardGrad U σ V Ubar₁ Sbar₁ Vbar₁ +
        svdLowRankBackwardGrad U σ V Ubar₂ Sbar₂ Vbar₂ := by
  simp only [svdLowRankBackwardGrad_def, transpose_add, Matrix.mul_add, Matrix.add_mul]
  rw [add_sub_add_comm, add_sub_add_comm (Vᵀ * Vbar₁), hadamard_add, hadamard_add, hadamard_add]
  ext i j; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]; ring

/-- `svdLowRankBackwardGrad` is `ℝ`-homogeneous in `(Ubar, Sbar, Vbar)`. -/
theorem svdLowRankBackwardGrad_smul {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq m] [DecidableEq p] [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ)
    (V : Matrix p n ℝ) (c : ℝ) (Ubar : Matrix m n ℝ) (Sbar : Matrix n n ℝ)
    (Vbar : Matrix p n ℝ) :
    svdLowRankBackwardGrad U σ V (c • Ubar) (c • Sbar) (c • Vbar) =
      c • svdLowRankBackwardGrad U σ V Ubar Sbar Vbar := by
  simp only [svdLowRankBackwardGrad_def, transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
    ← smul_sub, hadamard_smul, ← smul_add]

/-- When `σ` is injective, `svdLowRankBackwardGrad` coincides with `zhangHuSvdInvGrad`. -/
theorem svdLowRankBackwardGrad_eq_zhangHuSvdInvGrad_of_injective {m p n : Type*} [Fintype m]
    [Fintype p] [Fintype n] [DecidableEq m] [DecidableEq p] [DecidableEq n] (U : Matrix m n ℝ)
    {σ : n → ℝ} (hσ : Function.Injective σ) (V : Matrix p n ℝ) (Ubar : Matrix m n ℝ)
    (Sbar : Matrix n n ℝ) (Vbar : Matrix p n ℝ) :
    svdLowRankBackwardGrad U σ V Ubar Sbar Vbar = zhangHuSvdInvGrad U σ V Ubar Sbar Vbar := by
  have hT : svdEqualOffDiagMask σ = 0 := by
    ext i j; by_cases hij : i = j <;> simp [svdEqualOffDiagMask_apply, hij, hσ.ne_iff]
  rw [svdLowRankBackwardGrad_def, zhangHuSvdInvGrad_def, hT, zero_hadamard, add_zero,
    Matrix.add_mul, Matrix.mul_add]; simp only [Matrix.mul_assoc, add_assoc]

private theorem real_frobenius_inner_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    frobenius_inner_eq_trace_conjTranspose_mul A B

private theorem inner_mul_left_eq {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m p ℝ) (C : Matrix p n ℝ) :
    ⟪A, B * C⟫_ℝ = ⟪Bᵀ * A, C⟫_ℝ := by
  rw [real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace, transpose_mul,
    transpose_transpose, Matrix.mul_assoc]

private theorem inner_mul_right_eq {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m p ℝ) (C : Matrix p n ℝ) :
    ⟪A, B * C⟫_ℝ = ⟪A * Cᵀ, B⟫_ℝ := by
  rw [real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace, transpose_mul,
    transpose_transpose, ← Matrix.mul_assoc Aᵀ B C, trace_mul_comm (Aᵀ * B) C, Matrix.mul_assoc]

private theorem inner_transpose_left_right {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪Aᵀ, Bᵀ⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]; rfl

private theorem inner_hadamard_left {m n : Type*} [Fintype m] [Fintype n] (A M B : Matrix m n ℝ) :
    ⟪A, M ⊙ B⟫_ℝ = ⟪M ⊙ A, B⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [hadamard_apply]; ring

private theorem svd_sq_sub_ne_zero {n : Type*} {σ : n → ℝ} (hσ_pos : ∀ i, 0 < σ i)
    (hσ_inj : Function.Injective σ) {i j : n} (hij : i ≠ j) : σ j ^ 2 - σ i ^ 2 ≠ 0 := by
  rw [show σ j ^ 2 - σ i ^ 2 = (σ j - σ i) * (σ j + σ i) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr (hσ_inj.ne hij.symm)) (add_pos (hσ_pos j) (hσ_pos i)).ne'

private theorem inner_hadamard_svdGapInvMask_transpose_add {n : Type*} [Fintype n]
    (σ : n → ℝ) (X Y : Matrix n n ℝ) :
    ⟪X, svdGapInvMask σ ⊙ (Y + Yᵀ)⟫_ℝ = ⟪svdGapInvMask σ ⊙ (X - Xᵀ), Y⟫_ℝ := by
  let F := svdGapInvMask σ
  have hFX : F ⊙ X + (F ⊙ X)ᵀ = F ⊙ (X - Xᵀ) := by
    ext i j
    have hFji : F j i = -F i j := by
      simp only [F, svdGapInvMask_apply, show σ i ^ 2 - σ j ^ 2 = -(σ j ^ 2 - σ i ^ 2) by ring,
        neg_eq_zero, inv_neg]; split_ifs <;> simp
    simp only [Matrix.add_apply, transpose_apply, hadamard_apply, Matrix.sub_apply, hFji]; ring
  rw [hadamard_add, inner_add_right, inner_hadamard_left, inner_hadamard_left,
    ← inner_transpose_left_right (F ⊙ X) Yᵀ, transpose_transpose, ← inner_add_left, hFX]

private theorem skew_of_transpose_mul_add_eq_zero {m n : Type*} [Fintype m]
    {U dU : Matrix m n ℝ} (hdU : dUᵀ * U + Uᵀ * dU = 0) : (Uᵀ * dU)ᵀ = -(Uᵀ * dU) := by
  rw [transpose_mul, transpose_transpose]; exact eq_neg_of_add_eq_zero_left hdU

private theorem diag_eq_zero_of_skew {n : Type*} {Ω : Matrix n n ℝ} (hΩ : Ωᵀ = -Ω) (i : n) :
    Ω i i = 0 := by
  have h := congr_fun (congr_fun hΩ i) i; rw [transpose_apply, Matrix.neg_apply] at h; linarith

private theorem diagonal_mul_diagonal_inv {n : Type*} [Fintype n] [DecidableEq n]
    {σ : n → ℝ} (hσ : ∀ i, 0 < σ i) : diagonal σ * diagonal (fun i ↦ (σ i)⁻¹) = 1 := by
  rw [diagonal_mul_diagonal]; ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*, (hσ _).ne']

private theorem mul_one_sub_transpose_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {U : Matrix m n ℝ} (hU : U.IsOrthonormalCols) :
    (1 - U * Uᵀ) * U = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, isOrthonormalCols_iff.mp hU,
    Matrix.mul_one, sub_self]

private theorem transpose_mul_dA_mul_eq {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq n] {U dU : Matrix m n ℝ} {V dV : Matrix p n ℝ} {σ : n → ℝ} {dS : Matrix n n ℝ}
    {dA : Matrix m p ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hdA : dA = dU * diagonal σ * Vᵀ + U * dS * Vᵀ + U * diagonal σ * dVᵀ) :
    Uᵀ * dA * V = (Uᵀ * dU) * diagonal σ + dS + diagonal σ * (dVᵀ * V) := by
  rw [hdA]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
    isOrthonormalCols_iff.mp hV, Matrix.mul_one, ← Matrix.mul_assoc Uᵀ U,
    isOrthonormalCols_iff.mp hU, Matrix.one_mul]

private theorem svd_skew_sylvester_solve {n : Type*} [Fintype n] [DecidableEq n]
    {σ : n → ℝ} (hσ_pos : ∀ i, 0 < σ i) (hσ_inj : Function.Injective σ)
    {ΩU ΩV dS K : Matrix n n ℝ} (hΩU : ΩUᵀ = -ΩU) (hΩV : ΩVᵀ = -ΩV) (hdS : dS.IsDiag)
    (hK : K = ΩU * diagonal σ + dS + diagonal σ * (-ΩV)) :
    ΩU = svdGapInvMask σ ⊙ (K * diagonal σ + diagonal σ * Kᵀ) ∧
      ΩV = svdGapInvMask σ ⊙ (diagonal σ * K + Kᵀ * diagonal σ) := by
  have hUji (i j : n) : ΩU j i = -ΩU i j := by simpa using congr_fun (congr_fun hΩU i) j
  have hVji (i j : n) : ΩV j i = -ΩV i j := by simpa using congr_fun (congr_fun hΩV i) j
  have hk {i j : n} (hij : i ≠ j) : K i j = ΩU i j * σ j - σ i * ΩV i j := by
    simpa [mul_diagonal, diagonal_mul, hdS hij, sub_eq_add_neg] using
      congr_fun (congr_fun hK i) j
  refine ⟨?_, ?_⟩ <;> ext i j <;> rcases eq_or_ne i j with rfl | hij <;>
    simp only [hadamard_apply, Matrix.add_apply, mul_diagonal, diagonal_mul, transpose_apply,
      svdGapInvMask_apply]
  · simp [diag_eq_zero_of_skew hΩU]
  · have hne := svd_sq_sub_ne_zero hσ_pos hσ_inj hij; rw [ite_eq_right_iff.mpr fun hz ↦
      absurd hz hne, hk hij, hk hij.symm, hUji j i, hVji j i]; field_simp; ring
  · simp [diag_eq_zero_of_skew hΩV]
  · have hne := svd_sq_sub_ne_zero hσ_pos hσ_inj hij; rw [ite_eq_right_iff.mpr fun hz ↦
      absurd hz hne, hk hij, hk hij.symm, hUji j i, hVji j i]; field_simp; ring

/-- Exact recovery of `dS = (1 : Matrix n n ℝ) ⊙ (Uᵀ * dA * V)` in
`\label{thm:lowrank_svd_backward}`. -/
theorem lowrank_svd_diff_S {m p n : Type*} [Fintype m] [Fintype p] [Fintype n] [DecidableEq n]
    {U dU : Matrix m n ℝ} {V dV : Matrix p n ℝ} {σ : n → ℝ} {dS : Matrix n n ℝ}
    {dA : Matrix m p ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hdU : dUᵀ * U + Uᵀ * dU = 0) (hdV : dVᵀ * V + Vᵀ * dV = 0) (hdS : dS.IsDiag)
    (hdA : dA = dU * diagonal σ * Vᵀ + U * dS * Vᵀ + U * diagonal σ * dVᵀ) :
    dS = (1 : Matrix n n ℝ) ⊙ (Uᵀ * dA * V) := by
  have hdVt_V : (dVᵀ * V)ᵀ = -(dVᵀ * V) := by
    rw [transpose_mul, transpose_transpose]; exact eq_neg_of_add_eq_zero_right hdV
  ext i j; rcases eq_or_ne i j with rfl | hij
  · have h := congr_fun (congr_fun (transpose_mul_dA_mul_eq hU hV hdA) i) i
    simp only [Matrix.add_apply, mul_diagonal, diagonal_mul,
      diag_eq_zero_of_skew (skew_of_transpose_mul_add_eq_zero hdU) i,
      diag_eq_zero_of_skew hdVt_V i, zero_mul, mul_zero, zero_add, add_zero] at h
    simp [hadamard_apply, h]
  · simp [hadamard_apply, hij, hdS hij]

/-- Exact recovery of `(1 - U * Uᵀ) * dU` in `\label{thm:lowrank_svd_backward}`. -/
theorem lowrank_svd_diff_U_perp {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq m] [DecidableEq n] {U dU : Matrix m n ℝ} {V dV : Matrix p n ℝ} {σ : n → ℝ}
    {dS : Matrix n n ℝ} {dA : Matrix m p ℝ} (hU : U.IsOrthonormalCols)
    (hV : V.IsOrthonormalCols) (hσ_pos : ∀ i, 0 < σ i)
    (hdA : dA = dU * diagonal σ * Vᵀ + U * dS * Vᵀ + U * diagonal σ * dVᵀ) :
    (1 - U * Uᵀ) * dU = (1 - U * Uᵀ) * dA * V * diagonal (fun i ↦ (σ i)⁻¹) := by
  have h1 : (1 - U * Uᵀ) * dA * V = (1 - U * Uᵀ) * dU * diagonal σ := by
    rw [hdA]; simp only [Matrix.mul_add, Matrix.mul_assoc,
      isOrthonormalCols_iff.mp hV, Matrix.mul_one, ← Matrix.mul_assoc (1 - U * Uᵀ) U,
      mul_one_sub_transpose_self hU, Matrix.zero_mul, add_zero]
  rw [← Matrix.mul_one ((1 - U * Uᵀ) * dU), ← diagonal_mul_diagonal_inv hσ_pos,
    ← Matrix.mul_assoc, ← h1]

/-- Exact recovery of `(1 - V * Vᵀ) * dV` in `\label{thm:lowrank_svd_backward}`. -/
theorem lowrank_svd_diff_V_perp {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq p] [DecidableEq n] {U dU : Matrix m n ℝ} {V dV : Matrix p n ℝ} {σ : n → ℝ}
    {dS : Matrix n n ℝ} {dA : Matrix m p ℝ} (hU : U.IsOrthonormalCols)
    (hV : V.IsOrthonormalCols) (hσ_pos : ∀ i, 0 < σ i)
    (hdA : dA = dU * diagonal σ * Vᵀ + U * dS * Vᵀ + U * diagonal σ * dVᵀ) :
    (1 - V * Vᵀ) * dV = (1 - V * Vᵀ) * dAᵀ * U * diagonal (fun i ↦ (σ i)⁻¹) := by
  have h1 : (1 - V * Vᵀ) * dAᵀ * U = (1 - V * Vᵀ) * dV * diagonal σ := by
    rw [hdA]; simp only [transpose_add, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_add, Matrix.mul_assoc, isOrthonormalCols_iff.mp hU,
      Matrix.mul_one, ← Matrix.mul_assoc (1 - V * Vᵀ) V, mul_one_sub_transpose_self hV,
      Matrix.zero_mul, zero_add]
  rw [← Matrix.mul_one ((1 - V * Vᵀ) * dV), ← diagonal_mul_diagonal_inv hσ_pos,
    ← Matrix.mul_assoc, ← h1]

private theorem lowrank_svd_diff_Ut_Vt {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq n] {U dU : Matrix m n ℝ} {V dV : Matrix p n ℝ} {σ : n → ℝ} {dS : Matrix n n ℝ}
    {dA : Matrix m p ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hσ_pos : ∀ i, 0 < σ i) (hσ_inj : Function.Injective σ) (hdU : dUᵀ * U + Uᵀ * dU = 0)
    (hdV : dVᵀ * V + Vᵀ * dV = 0) (hdS : dS.IsDiag)
    (hdA : dA = dU * diagonal σ * Vᵀ + U * dS * Vᵀ + U * diagonal σ * dVᵀ) :
    Uᵀ * dU = svdGapInvMask σ ⊙ (Uᵀ * dA * V * diagonal σ + diagonal σ * (Vᵀ * dAᵀ * U)) ∧
      Vᵀ * dV = svdGapInvMask σ ⊙ (diagonal σ * (Uᵀ * dA * V) + Vᵀ * dAᵀ * U * diagonal σ) := by
  have hmid : Uᵀ * dA * V = (Uᵀ * dU) * diagonal σ + dS + diagonal σ * (-(Vᵀ * dV)) := by
    rw [transpose_mul_dA_mul_eq hU hV hdA, eq_neg_of_add_eq_zero_right hdV, neg_neg]
  have htr : (Uᵀ * dA * V)ᵀ = Vᵀ * dAᵀ * U := by
    rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  simpa only [htr] using svd_skew_sylvester_solve hσ_pos hσ_inj
    (skew_of_transpose_mul_add_eq_zero hdU) (skew_of_transpose_mul_add_eq_zero hdV) hdS hmid

/-- Exact recovery of `Uᵀ * dU` in `\label{thm:lowrank_svd_backward}`. -/
theorem lowrank_svd_diff_Ut_dU {m p n : Type*} [Fintype m] [Fintype p] [Fintype n] [DecidableEq n]
    {U dU : Matrix m n ℝ} {V dV : Matrix p n ℝ} {σ : n → ℝ} {dS : Matrix n n ℝ}
    {dA : Matrix m p ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hσ_pos : ∀ i, 0 < σ i) (hσ_inj : Function.Injective σ) (hdU : dUᵀ * U + Uᵀ * dU = 0)
    (hdV : dVᵀ * V + Vᵀ * dV = 0) (hdS : dS.IsDiag)
    (hdA : dA = dU * diagonal σ * Vᵀ + U * dS * Vᵀ + U * diagonal σ * dVᵀ) :
    Uᵀ * dU = svdGapInvMask σ ⊙ (Uᵀ * dA * V * diagonal σ + diagonal σ * (Vᵀ * dAᵀ * U)) :=
  (lowrank_svd_diff_Ut_Vt hU hV hσ_pos hσ_inj hdU hdV hdS hdA).1

/-- Exact recovery of `Vᵀ * dV` in `\label{thm:lowrank_svd_backward}`. -/
theorem lowrank_svd_diff_Vt_dV {m p n : Type*} [Fintype m] [Fintype p] [Fintype n] [DecidableEq n]
    {U dU : Matrix m n ℝ} {V dV : Matrix p n ℝ} {σ : n → ℝ} {dS : Matrix n n ℝ}
    {dA : Matrix m p ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hσ_pos : ∀ i, 0 < σ i) (hσ_inj : Function.Injective σ) (hdU : dUᵀ * U + Uᵀ * dU = 0)
    (hdV : dVᵀ * V + Vᵀ * dV = 0) (hdS : dS.IsDiag)
    (hdA : dA = dU * diagonal σ * Vᵀ + U * dS * Vᵀ + U * diagonal σ * dVᵀ) :
    Vᵀ * dV = svdGapInvMask σ ⊙ (diagonal σ * (Uᵀ * dA * V) + Vᵀ * dAᵀ * U * diagonal σ) :=
  (lowrank_svd_diff_Ut_Vt hU hV hσ_pos hσ_inj hdU hdV hdS hdA).2

/-- Combined first-order differential inversion for rank-`k` SVD perturbations
(`\label{thm:lowrank_svd_backward}`). -/
theorem lowrank_svd_differential_inversion {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq m] [DecidableEq p] [DecidableEq n] {U dU : Matrix m n ℝ} {V dV : Matrix p n ℝ}
    {σ : n → ℝ} {dS : Matrix n n ℝ} {dA : Matrix m p ℝ} (hU : U.IsOrthonormalCols)
    (hV : V.IsOrthonormalCols) (hσ_pos : ∀ i, 0 < σ i) (hσ_inj : Function.Injective σ)
    (hdU : dUᵀ * U + Uᵀ * dU = 0) (hdV : dVᵀ * V + Vᵀ * dV = 0) (hdS : dS.IsDiag)
    (hdA : dA = dU * diagonal σ * Vᵀ + U * dS * Vᵀ + U * diagonal σ * dVᵀ) :
    dS = (1 : Matrix n n ℝ) ⊙ (Uᵀ * dA * V) ∧
      (1 - U * Uᵀ) * dU = (1 - U * Uᵀ) * dA * V * diagonal (fun i ↦ (σ i)⁻¹) ∧
      (1 - V * Vᵀ) * dV = (1 - V * Vᵀ) * dAᵀ * U * diagonal (fun i ↦ (σ i)⁻¹) ∧
      Uᵀ * dU = svdGapInvMask σ ⊙ (Uᵀ * dA * V * diagonal σ + diagonal σ * (Vᵀ * dAᵀ * U)) ∧
      Vᵀ * dV = svdGapInvMask σ ⊙ (diagonal σ * (Uᵀ * dA * V) + Vᵀ * dAᵀ * U * diagonal σ) :=
  ⟨lowrank_svd_diff_S hU hV hdU hdV hdS hdA, lowrank_svd_diff_U_perp hU hV hσ_pos hdA,
    lowrank_svd_diff_V_perp hU hV hσ_pos hdA, lowrank_svd_diff_Ut_dU hU hV hσ_pos hσ_inj hdU hdV
      hdS hdA, lowrank_svd_diff_Vt_dV hU hV hσ_pos hσ_inj hdU hdV hdS hdA⟩

/-- Reverse-mode VJP pairing identity (`\label{thm:lowrank_svd_backward}`):
for any first-order SVD variation `(dA, dU, dS, dV)`, the inner-product pairing
`⟪Ubar, dU⟫_ℝ + ⟪Sbar, dS⟫_ℝ + ⟪Vbar, dV⟫_ℝ` equals
`⟪svdLowRankBackwardGrad U σ V Ubar Sbar Vbar, dA⟫_ℝ`. -/
theorem frobenius_inner_svdLowRankBackwardGrad_eq {m p n : Type*} [Fintype m] [Fintype p]
    [Fintype n] [DecidableEq m] [DecidableEq p] [DecidableEq n] {U dU Ubar : Matrix m n ℝ}
    {V dV Vbar : Matrix p n ℝ} {σ : n → ℝ} {dS Sbar : Matrix n n ℝ} {dA : Matrix m p ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hσ_pos : ∀ i, 0 < σ i)
    (hσ_inj : Function.Injective σ) (hdU : dUᵀ * U + Uᵀ * dU = 0)
    (hdV : dVᵀ * V + Vᵀ * dV = 0) (hdS : dS.IsDiag)
    (hdA : dA = dU * diagonal σ * Vᵀ + U * dS * Vᵀ + U * diagonal σ * dVᵀ) :
    ⟪Ubar, dU⟫_ℝ + ⟪Sbar, dS⟫_ℝ + ⟪Vbar, dV⟫_ℝ =
      ⟪svdLowRankBackwardGrad U σ V Ubar Sbar Vbar, dA⟫_ℝ := by
  let D := diagonal σ; let Dinv := diagonal (fun i ↦ (σ i)⁻¹)
  have hPU : (1 - U * Uᵀ)ᵀ = 1 - U * Uᵀ := by simp [transpose_sub]
  have hPV : (1 - V * Vᵀ)ᵀ = 1 - V * Vᵀ := by simp [transpose_sub]
  have h1 : ⟪U * (svdGapInvMask σ ⊙ (Uᵀ * Ubar - Ubarᵀ * U)) * D * Vᵀ, dA⟫_ℝ =
      ⟪Ubar, U * (Uᵀ * dU)⟫_ℝ := by
    rw [real_inner_comm, Matrix.mul_assoc U _ D, inner_mul_right_eq, transpose_transpose,
      inner_mul_left_eq, ← Matrix.mul_assoc Uᵀ dA V, inner_mul_right_eq, diagonal_transpose,
      real_inner_comm, ← show (Uᵀ * Ubar)ᵀ = Ubarᵀ * U by simp [transpose_mul],
      ← inner_hadamard_svdGapInvMask_transpose_add σ (Uᵀ * Ubar) (Uᵀ * dA * V * D),
      transpose_mul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    dsimp only [D]; rw [← Matrix.mul_assoc Vᵀ dAᵀ U,
      ← lowrank_svd_diff_Ut_dU hU hV hσ_pos hσ_inj hdU hdV hdS hdA, ← inner_mul_left_eq]
  have h2 : ⟪(1 - U * Uᵀ) * Ubar * Dinv * Vᵀ, dA⟫_ℝ = ⟪Ubar, (1 - U * Uᵀ) * dU⟫_ℝ := by
    rw [real_inner_comm, inner_mul_right_eq, transpose_transpose,
      Matrix.mul_assoc (1 - U * Uᵀ) Ubar Dinv, inner_mul_left_eq, hPU, inner_mul_right_eq,
      diagonal_transpose, real_inner_comm, ← Matrix.mul_assoc (1 - U * Uᵀ) dA V,
      ← lowrank_svd_diff_U_perp hU hV hσ_pos hdA]
  have h3 : ⟪U * ((1 : Matrix n n ℝ) ⊙ Sbar) * Vᵀ, dA⟫_ℝ = ⟪Sbar, dS⟫_ℝ := by
    rw [real_inner_comm, inner_mul_right_eq, transpose_transpose, inner_mul_left_eq,
      ← Matrix.mul_assoc Uᵀ dA V, inner_hadamard_left,
      ← lowrank_svd_diff_S hU hV hdU hdV hdS hdA, real_inner_comm]
  have h4 : ⟪U * D * (svdGapInvMask σ ⊙ (Vᵀ * Vbar - Vbarᵀ * V)) * Vᵀ, dA⟫_ℝ =
      ⟪Vbar, V * (Vᵀ * dV)⟫_ℝ := by
    rw [real_inner_comm, Matrix.mul_assoc U D, inner_mul_right_eq, transpose_transpose,
      inner_mul_left_eq, ← Matrix.mul_assoc Uᵀ dA V, inner_mul_left_eq, diagonal_transpose,
      real_inner_comm, ← show (Vᵀ * Vbar)ᵀ = Vbarᵀ * V by simp [transpose_mul],
      ← inner_hadamard_svdGapInvMask_transpose_add σ (Vᵀ * Vbar) (D * (Uᵀ * dA * V)),
      transpose_mul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    dsimp only [D]; rw [← Matrix.mul_assoc Vᵀ dAᵀ U,
      ← lowrank_svd_diff_Vt_dV hU hV hσ_pos hσ_inj hdU hdV hdS hdA, ← inner_mul_left_eq]
  have h5 : ⟪U * Dinv * Vbarᵀ * (1 - V * Vᵀ), dA⟫_ℝ = ⟪Vbar, (1 - V * Vᵀ) * dV⟫_ℝ := by
    rw [← inner_transpose_left_right, real_inner_comm, transpose_mul, transpose_mul,
      transpose_mul, transpose_transpose, hPV, diagonal_transpose, inner_mul_left_eq, hPV,
      inner_mul_right_eq, transpose_mul, transpose_transpose, diagonal_transpose,
      ← Matrix.mul_assoc _ U Dinv, real_inner_comm, ← lowrank_svd_diff_V_perp hU hV hσ_pos hdA]
  rw [svdLowRankBackwardGrad_def, Matrix.add_mul, Matrix.mul_add]
  simp only [Matrix.mul_assoc] at h1 h2 h3 h4 h5 ⊢
  rw [inner_add_left, inner_add_left, inner_add_left, inner_add_left, h1, h2, h3, h4, h5]
  conv_lhs => rw [show dU = U * (Uᵀ * dU) + (1 - U * Uᵀ) * dU by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel,
    show dV = V * (Vᵀ * dV) + (1 - V * Vᵀ) * dV by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel,
    inner_add_right, inner_add_right]

private noncomputable def rectEntryCLM (m n : Type*) [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun A ↦ A i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private theorem contDiffAt_rect_mul {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → Matrix p q ℝ}
    {B : E → Matrix q r ℝ} {x₀ : E} (hA : ContDiffAt ℝ ⊤ A x₀) (hB : ContDiffAt ℝ ⊤ B x₀) :
    ContDiffAt ℝ ⊤ (fun x ↦ A x * B x) x₀ := by
  let e : (p → r → ℝ) ≃L[ℝ] Matrix p r ℝ := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  exact e.contDiff.contDiffAt.comp x₀ (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦
    ContDiffAt.sum fun k _ ↦ ((rectEntryCLM p q i k).contDiff.contDiffAt.comp x₀ hA).mul
      ((rectEntryCLM q r k j).contDiff.contDiffAt.comp x₀ hB))

private noncomputable def rectMulLeftCLM {p q : Type*} (r : Type*) [Fintype q] [Fintype r]
    (A : Matrix p q ℝ) : Matrix q r ℝ →L[ℝ] Matrix p r ℝ := LinearMap.toContinuousLinearMap
  ⟨⟨fun Y ↦ A * Y, fun _ _ ↦ Matrix.mul_add A _ _⟩, fun _ _ ↦ Matrix.mul_smul A _ _⟩

private noncomputable def rectMulRightCLM (p : Type*) {q r : Type*} [Fintype p] [Fintype q]
    (B : Matrix q r ℝ) : Matrix p q ℝ →L[ℝ] Matrix p r ℝ := LinearMap.toContinuousLinearMap
  ⟨⟨fun X ↦ X * B, fun _ _ ↦ Matrix.add_mul _ _ B⟩, fun _ _ ↦ Matrix.smul_mul _ _ B⟩

private noncomputable def rectTransposeCLM (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℝ →L[ℝ] Matrix n m ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨transpose, transpose_add⟩, transpose_smul⟩

private noncomputable def svdDiagonalCLM (n : Type*) [Fintype n] [DecidableEq n] :
    (n → ℝ) →L[ℝ] Matrix n n ℝ := LinearMap.toContinuousLinearMap
  ⟨⟨diagonal, fun d₁ d₂ ↦ (diagonal_add d₁ d₂).symm⟩, diagonal_smul⟩

private theorem hasFDerivAt_rect_mul {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → Matrix p q ℝ}
    {B : E → Matrix q r ℝ} {A' : E →L[ℝ] Matrix p q ℝ} {B' : E →L[ℝ] Matrix q r ℝ} {x₀ : E}
    (hA : HasFDerivAt A A' x₀) (hB : HasFDerivAt B B' x₀) :
    HasFDerivAt (fun x ↦ A x * B x)
      ((rectMulLeftCLM r (A x₀)).comp B' + (rectMulRightCLM p (B x₀)).comp A') x₀ := by
  let e : (p → r → ℝ) ≃L[ℝ] Matrix p r ℝ := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  refine (e.hasFDerivAt.comp x₀ (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦
    HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      ((rectEntryCLM p q i k).hasFDerivAt.comp x₀ hA).mul
        ((rectEntryCLM q r k j).hasFDerivAt.comp x₀ hB))).congr_fderiv
    (ContinuousLinearMap.ext fun dx ↦ ext fun i j ↦ ?_)
  change (∑ k : q, (A x₀ i k • ((rectEntryCLM q r k j).comp B') +
    B x₀ k j • ((rectEntryCLM p q i k).comp A'))) dx = (A x₀ * B' dx + A' dx * B x₀) i j
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    change A x₀ i k * B' dx k j + B x₀ k j * A' dx i k = _; ring

private theorem hasDerivAt_rect_mul {p q r : Type*} [Finite p] [Fintype q] [Finite r]
    {A : ℝ → Matrix p q ℝ} {B : ℝ → Matrix q r ℝ} {A' : Matrix p q ℝ} {B' : Matrix q r ℝ}
    {t₀ : ℝ} (hA : HasDerivAt A A' t₀) (hB : HasDerivAt B B' t₀) :
    HasDerivAt (fun t ↦ A t * B t) (A' * B t₀ + A t₀ * B') t₀ := by
  have := Fintype.ofFinite p; have := Fintype.ofFinite r
  exact (hasFDerivAt_rect_mul hA.hasFDerivAt hB.hasFDerivAt).hasDerivAt.congr_deriv
    (by simp [add_apply, one_smul, add_comm]; rfl)

/-- Scalar-loss chain rule along any differentiable rank-`k` SVD curve
`t ↦ (U t, diagonal (σ t), V t)` with positive distinct singular values at `t₀`. -/
theorem hasDerivAt_loss_along_svd_curve {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq m] [DecidableEq p] [DecidableEq n] {U : ℝ → Matrix m n ℝ} {σ : ℝ → n → ℝ}
    {V : ℝ → Matrix p n ℝ} {A : ℝ → Matrix m p ℝ} {t₀ : ℝ} {U' : Matrix m n ℝ} {σ' : n → ℝ}
    {V' : Matrix p n ℝ} {A' : Matrix m p ℝ} (hU_deriv : HasDerivAt U U' t₀)
    (hσ_deriv : HasDerivAt σ σ' t₀) (hV_deriv : HasDerivAt V V' t₀)
    (hA_deriv : HasDerivAt A A' t₀) (h_svd : ∀ᶠ t in 𝓝 t₀,
      (U t).IsOrthonormalCols ∧ (V t).IsOrthonormalCols ∧ A t = U t * diagonal (σ t) * (V t)ᵀ)
    (hσ_pos : ∀ i, 0 < σ t₀ i) (hσ_inj : Function.Injective (σ t₀))
    {Ubar : Matrix m n ℝ} {Sbar : Matrix n n ℝ} {Vbar : Matrix p n ℝ}
    {ℓ : Matrix m n ℝ × Matrix n n ℝ × Matrix p n ℝ → ℝ} (hℓ : HasFDerivAt ℓ
      ((frobeniusGradCLM Ubar).comp (ContinuousLinearMap.fst ℝ _ _) + (frobeniusGradCLM Sbar).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
        (frobeniusGradCLM Vbar).comp ((ContinuousLinearMap.snd ℝ _ _).comp
          (ContinuousLinearMap.snd ℝ _ _))) (U t₀, diagonal (σ t₀), V t₀)) :
    HasDerivAt (fun t ↦ ℓ (U t, diagonal (σ t), V t))
      ⟪svdLowRankBackwardGrad (U t₀) (σ t₀) (V t₀) Ubar Sbar Vbar, A'⟫_ℝ t₀ := by
  obtain ⟨hU₀, hV₀, _⟩ := h_svd.self_of_nhds
  have hVT := (rectTransposeCLM p n).hasFDerivAt.comp_hasDerivAt t₀ hV_deriv
  have hdiag := (svdDiagonalCLM n).hasFDerivAt.comp_hasDerivAt t₀ hσ_deriv
  have hdU : U'ᵀ * U t₀ + (U t₀)ᵀ * U' = 0 := (hasDerivAt_rect_mul
    ((rectTransposeCLM m n).hasFDerivAt.comp_hasDerivAt t₀ hU_deriv) hU_deriv).unique
    ((hasDerivAt_const t₀ 1).congr_of_eventuallyEq (h_svd.mono fun _ h ↦
      isOrthonormalCols_iff.mp h.1))
  have hdV : V'ᵀ * V t₀ + (V t₀)ᵀ * V' = 0 := (hasDerivAt_rect_mul hVT hV_deriv).unique
    ((hasDerivAt_const t₀ 1).congr_of_eventuallyEq (h_svd.mono fun _ h ↦
      isOrthonormalCols_iff.mp h.2.1))
  have hdA : A' = U' * diagonal (σ t₀) * (V t₀)ᵀ + U t₀ * diagonal σ' * (V t₀)ᵀ +
      U t₀ * diagonal (σ t₀) * V'ᵀ := by
    rw [hA_deriv.unique ((hasDerivAt_rect_mul (hasDerivAt_rect_mul hU_deriv hdiag)
      hVT).congr_of_eventuallyEq (h_svd.mono fun _ h ↦ h.2.2))]
    simp only [Matrix.add_mul, Matrix.mul_assoc]; rfl
  refine (hℓ.comp_hasDerivAt t₀ (hU_deriv.prodMk (hdiag.prodMk hV_deriv))).congr_deriv ?_
  change ⟪Ubar, U'⟫_ℝ + ⟪Sbar, diagonal σ'⟫_ℝ + ⟪Vbar, V'⟫_ℝ = _
  exact frobenius_inner_svdLowRankBackwardGrad_eq hU₀ hV₀ hσ_pos hσ_inj hdU hdV
    (isDiag_diagonal σ') hdA

private theorem hasDerivAt_rect_of_entries {m n : Type*} [Finite m] [Finite n]
    {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ} {t₀ : ℝ}
    (h : ∀ i j, HasDerivAt (fun t ↦ M t i j) (M' i j) t₀) : HasDerivAt M M' t₀ := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  exact ((Matrix.ofLinearEquiv ℝ : (m → n → ℝ) ≃ₗ[ℝ]
    Matrix m n ℝ).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t₀
    (hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j))

/-- Concrete `3 × 3` rank-2 (`m = Fin 3, p = Fin 3, k = Fin 2`) non-degenerate witness for
`svdLowRankBackwardGrad` and `hasDerivAt_loss_along_svd_curve` along an explicit smooth
Cayley-rotated thin SVD curve `t ↦ (U_curve t, diagonal (σ_curve t), V_curve t)` at `t₀ = 0`,
with nontrivial orthogonal-complement projections on both `U` and `V`. -/
theorem svdLowRank_witness_fin3_fin2 :
    let c : ℝ → ℝ := fun t ↦ (1 - t ^ 2) / (1 + t ^ 2)
    let s : ℝ → ℝ := fun t ↦ (2 * t) / (1 + t ^ 2)
    let U_curve : ℝ → Matrix (Fin 3) (Fin 2) ℝ :=
      fun t ↦ Matrix.of ![![c t, 0], ![0, 1], ![s t, 0]]
    let V_curve : ℝ → Matrix (Fin 3) (Fin 2) ℝ :=
      fun t ↦ Matrix.of ![![1, 0], ![0, c t], ![0, s t]]
    let σ_curve : ℝ → Fin 2 → ℝ := fun t ↦ ![4 + t, 1 + 2 * t]
    let A_curve : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun t ↦ U_curve t * diagonal (σ_curve t) * (V_curve t)ᵀ
    let U₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let V₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let σ₀ : Fin 2 → ℝ := ![4, 1]
    let U' : Matrix (Fin 3) (Fin 2) ℝ := single 2 0 2
    let V' : Matrix (Fin 3) (Fin 2) ℝ := single 2 1 2
    let A' : Matrix (Fin 3) (Fin 3) ℝ :=
      U' * diagonal σ₀ * V₀ᵀ + U₀ * diagonal (![1, 2] : Fin 2 → ℝ) * V₀ᵀ +
        U₀ * diagonal σ₀ * V'ᵀ
    let Ubar : Matrix (Fin 3) (Fin 2) ℝ := single 2 0 1 + single 1 0 3
    let Sbar : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, -1]
    let Vbar : Matrix (Fin 3) (Fin 2) ℝ := single 2 1 1 + single 0 1 5
    let ℓ : Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 3) (Fin 2) ℝ → ℝ :=
      fun p ↦ ⟪Ubar, p.1⟫_ℝ + ⟪Sbar, p.2.1⟫_ℝ + ⟪Vbar, p.2.2⟫_ℝ
    U_curve 0 = U₀ ∧ V_curve 0 = V₀ ∧ σ_curve 0 = σ₀ ∧
      (1 - U₀ * U₀ᵀ) * Ubar ≠ 0 ∧ Vbarᵀ * (1 - V₀ * V₀ᵀ) ≠ 0 ∧
      (∀ i, 0 < σ₀ i) ∧ Function.Injective σ₀ ∧
      svdLowRankBackwardGrad U₀ σ₀ V₀ Ubar Sbar Vbar ≠ 0 ∧
      HasDerivAt A_curve A' 0 ∧
      HasDerivAt (fun t ↦ ℓ (U_curve t, diagonal (σ_curve t), V_curve t))
        ⟪svdLowRankBackwardGrad U₀ σ₀ V₀ Ubar Sbar Vbar, A'⟫_ℝ 0 := by
  intro c s U_curve V_curve σ_curve A_curve U₀ V₀ σ₀ U' V' A' Ubar Sbar Vbar ℓ
  have hU₀_eq : U_curve 0 = U₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U_curve, c, s, U₀]
  have hV₀_eq : V_curve 0 = V₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V_curve, c, s, V₀]
  have hσ₀_eq : σ_curve 0 = σ₀ := by ext i; fin_cases i <;> simp [σ_curve, σ₀]
  have hUperp : (1 - U₀ * U₀ᵀ) * Ubar ≠ 0 := by
    intro h0; have h20 := congr_fun (congr_fun h0 2) 0
    simp only [U₀, Ubar, Matrix.mul_apply, Matrix.sub_apply, transpose_apply,
      Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply,
      single_apply, Matrix.zero_apply, Matrix.one_apply] at h20
    norm_num at h20
  have hVperp : Vbarᵀ * (1 - V₀ * V₀ᵀ) ≠ 0 := by
    intro h0; have h12 := congr_fun (congr_fun h0 1) 2
    simp only [V₀, Vbar, Matrix.mul_apply, Matrix.sub_apply, transpose_apply,
      Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply,
      single_apply, Matrix.zero_apply, Matrix.one_apply] at h12
    norm_num at h12
  have hσ_pos : ∀ i, 0 < σ₀ i := fun i ↦ by fin_cases i <;> norm_num [σ₀]
  have hσ_inj : Function.Injective σ₀ := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [σ₀] at h ⊢
  have hgrad_ne : svdLowRankBackwardGrad U₀ σ₀ V₀ Ubar Sbar Vbar ≠ 0 := by
    intro h0
    have h00 : svdLowRankBackwardGrad U₀ σ₀ V₀ Ubar Sbar Vbar 0 0 = 0 :=
      congr_fun (congr_fun h0 0) 0
    simp only [svdLowRankBackwardGrad_def, U₀, V₀, σ₀, Ubar, Sbar, Vbar, Matrix.add_apply,
      Matrix.sub_apply, Matrix.mul_apply, transpose_apply, hadamard_apply, svdGapInvMask_apply,
      diagonal_apply, single_apply, Matrix.one_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      Fin.isValue] at h00
    norm_num at h00
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hc_deriv : HasDerivAt c 0 0 := by
    have hnum : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) 0 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hsq
    have hden : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) 0 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hsq
    simpa [c] using hnum.fun_div hden (by norm_num)
  have hs_deriv : HasDerivAt s 2 0 := by
    have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    have hden : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) 0 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hsq
    simpa [s] using hnum.fun_div hden (by norm_num)
  have hU_deriv : HasDerivAt U_curve U' 0 := by
    refine hasDerivAt_rect_of_entries fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [U_curve, U', Matrix.of_apply, Fin.isValue, single_apply]
    · exact hc_deriv
    · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · exact hs_deriv
    · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hV_deriv : HasDerivAt V_curve V' 0 := by
    refine hasDerivAt_rect_of_entries fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [V_curve, V', Matrix.of_apply, Fin.isValue, single_apply]
    · exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · exact hc_deriv
    · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · exact hs_deriv
  have hσ_deriv : HasDerivAt σ_curve (![1, 2] : Fin 2 → ℝ) 0 := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa [σ_curve] using (hasDerivAt_const (0 : ℝ) (4 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))
    · simpa [σ_curve] using
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ))
  have hA_deriv : HasDerivAt A_curve A' 0 := by
    have hVT := (rectTransposeCLM (Fin 3) (Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hV_deriv
    have hdiag := (svdDiagonalCLM (Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hσ_deriv
    have hmul := hasDerivAt_rect_mul (hasDerivAt_rect_mul hU_deriv hdiag) hVT
    refine hmul.congr_deriv ?_
    change ((U' * diagonal (σ_curve 0) + U_curve 0 * diagonal (![1, 2] : Fin 2 → ℝ)) *
      (V_curve 0)ᵀ + U_curve 0 * diagonal (σ_curve 0) * V'ᵀ) = A'
    rw [hU₀_eq, hV₀_eq, hσ₀_eq]
    dsimp [A']; simp only [Matrix.add_mul, Matrix.mul_assoc]
  have hcs (t : ℝ) : c t ^ 2 + s t ^ 2 = 1 := by
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    dsimp [c, s]; field_simp; ring
  have h_svd : ∀ᶠ t in 𝓝 (0 : ℝ), (U_curve t).IsOrthonormalCols ∧
      (V_curve t).IsOrthonormalCols ∧ A_curve t = U_curve t * diagonal (σ_curve t) * (V_curve t)ᵀ :=
    Eventually.of_forall fun t ↦ by
      refine ⟨isOrthonormalCols_iff.mpr ?_, isOrthonormalCols_iff.mpr ?_, rfl⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [U_curve, Matrix.mul_apply, Fin.sum_univ_three]
        simpa [sq] using hcs t
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [V_curve, Matrix.mul_apply, Fin.sum_univ_three]
        simpa [sq] using hcs t
  let fst32 := ContinuousLinearMap.fst ℝ (Matrix (Fin 3) (Fin 2) ℝ)
    (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 3) (Fin 2) ℝ)
  let snd32 := ContinuousLinearMap.snd ℝ (Matrix (Fin 3) (Fin 2) ℝ)
    (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 3) (Fin 2) ℝ)
  let L : Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ×
      Matrix (Fin 3) (Fin 2) ℝ →L[ℝ] ℝ := (frobeniusGradCLM Ubar).comp fst32 +
    (frobeniusGradCLM Sbar).comp ((ContinuousLinearMap.fst ℝ _ _).comp snd32) +
    (frobeniusGradCLM Vbar).comp ((ContinuousLinearMap.snd ℝ _ _).comp snd32)
  have hℓ : HasFDerivAt ℓ L (U_curve 0, diagonal (σ_curve 0), V_curve 0) := by
    rw [show ℓ = L from by ext p; simp [ℓ, L, fst32, snd32, frobeniusGradCLM_apply]]
    exact L.hasFDerivAt
  have hcurve := hasDerivAt_loss_along_svd_curve hU_deriv hσ_deriv hV_deriv hA_deriv h_svd
    (hσ₀_eq.symm ▸ hσ_pos) (hσ₀_eq.symm ▸ hσ_inj) hℓ
  rw [hU₀_eq, hV₀_eq, hσ₀_eq] at hcurve
  exact ⟨hU₀_eq, hV₀_eq, hσ₀_eq, hUperp, hVperp, hσ_pos, hσ_inj, hgrad_ne, hA_deriv, hcurve⟩

end LowRankSvdBackward

/-! ### 2. Full-Rank SVD Backward Formula, Smooth Thin SVD, and Sign Discrepancy -/

section FullRankSvdBackward

/-- Sharp repaired full-column-rank SVD backward gradient (`\label{cor:fullrank_svd_backward}`,
with the printed minus sign repaired to `+`). -/
noncomputable def svdFullRankBackwardGrad {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ)
    (Ubar : Matrix m n ℝ) (Sbar Vbar : Matrix n n ℝ) : Matrix m n ℝ :=
  U * (svdGapInvMask σ ⊙ (Uᵀ * Ubar - Ubarᵀ * U)) * diagonal σ * Vᵀ +
    (1 - U * Uᵀ) * Ubar * diagonal (fun i ↦ (σ i)⁻¹) * Vᵀ +
    U * ((1 : Matrix n n ℝ) ⊙ Sbar) * Vᵀ +
    U * diagonal σ * (svdGapInvMask σ ⊙ (Vᵀ * Vbar - Vbarᵀ * V)) * Vᵀ

/-- Definitional expansion of `svdFullRankBackwardGrad`. -/
theorem svdFullRankBackwardGrad_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (Ubar : Matrix m n ℝ)
    (Sbar Vbar : Matrix n n ℝ) :
    svdFullRankBackwardGrad U σ V Ubar Sbar Vbar =
      U * (svdGapInvMask σ ⊙ (Uᵀ * Ubar - Ubarᵀ * U)) * diagonal σ * Vᵀ +
        (1 - U * Uᵀ) * Ubar * diagonal (fun i ↦ (σ i)⁻¹) * Vᵀ +
        U * ((1 : Matrix n n ℝ) ⊙ Sbar) * Vᵀ +
        U * diagonal σ * (svdGapInvMask σ ⊙ (Vᵀ * Vbar - Vbarᵀ * V)) * Vᵀ := by rfl

/-- `svdFullRankBackwardGrad` vanishes when all incoming sensitivities are `0`. -/
@[simp, grind =] theorem svdFullRankBackwardGrad_zero {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) :
    svdFullRankBackwardGrad U σ V 0 0 0 = 0 := by simp [svdFullRankBackwardGrad_def]

/-- `svdFullRankBackwardGrad` is additive in `(Ubar, Sbar, Vbar)`. -/
theorem svdFullRankBackwardGrad_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ)
    (Ubar₁ Ubar₂ : Matrix m n ℝ) (Sbar₁ Sbar₂ Vbar₁ Vbar₂ : Matrix n n ℝ) :
    svdFullRankBackwardGrad U σ V (Ubar₁ + Ubar₂) (Sbar₁ + Sbar₂) (Vbar₁ + Vbar₂) =
      svdFullRankBackwardGrad U σ V Ubar₁ Sbar₁ Vbar₁ +
        svdFullRankBackwardGrad U σ V Ubar₂ Sbar₂ Vbar₂ := by
  simp only [svdFullRankBackwardGrad_def, transpose_add, Matrix.mul_add, Matrix.add_mul]
  rw [add_sub_add_comm, add_sub_add_comm (Vᵀ * Vbar₁), hadamard_add, hadamard_add, hadamard_add]
  ext i j; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]; ring

/-- `svdFullRankBackwardGrad` is `ℝ`-homogeneous in `(Ubar, Sbar, Vbar)`. -/
theorem svdFullRankBackwardGrad_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (c : ℝ)
    (Ubar : Matrix m n ℝ) (Sbar Vbar : Matrix n n ℝ) :
    svdFullRankBackwardGrad U σ V (c • Ubar) (c • Sbar) (c • Vbar) =
      c • svdFullRankBackwardGrad U σ V Ubar Sbar Vbar := by
  simp only [svdFullRankBackwardGrad_def, transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
    ← smul_sub, hadamard_smul, ← smul_add]

/-- Literal printed full-rank SVD backward formula (`\label{cor:fullrank_svd_backward}`, with the
printed minus sign `- (1 - U * Uᵀ) * Ubar * diagonal (fun i ↦ (σ i)⁻¹) * Vᵀ`). -/
noncomputable def svdFullRankBackwardGradPrinted {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ)
    (Ubar : Matrix m n ℝ) (Sbar Vbar : Matrix n n ℝ) : Matrix m n ℝ :=
  U * (svdGapInvMask σ ⊙ (Uᵀ * Ubar - Ubarᵀ * U)) * diagonal σ * Vᵀ -
    (1 - U * Uᵀ) * Ubar * diagonal (fun i ↦ (σ i)⁻¹) * Vᵀ +
    U * ((1 : Matrix n n ℝ) ⊙ Sbar) * Vᵀ +
    U * diagonal σ * (svdGapInvMask σ ⊙ (Vᵀ * Vbar - Vbarᵀ * V)) * Vᵀ

/-- Definitional expansion of `svdFullRankBackwardGradPrinted`. -/
theorem svdFullRankBackwardGradPrinted_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (Ubar : Matrix m n ℝ)
    (Sbar Vbar : Matrix n n ℝ) :
    svdFullRankBackwardGradPrinted U σ V Ubar Sbar Vbar =
      U * (svdGapInvMask σ ⊙ (Uᵀ * Ubar - Ubarᵀ * U)) * diagonal σ * Vᵀ -
        (1 - U * Uᵀ) * Ubar * diagonal (fun i ↦ (σ i)⁻¹) * Vᵀ +
        U * ((1 : Matrix n n ℝ) ⊙ Sbar) * Vᵀ +
        U * diagonal σ * (svdGapInvMask σ ⊙ (Vᵀ * Vbar - Vbarᵀ * V)) * Vᵀ := by rfl

/-- `svdFullRankBackwardGradPrinted` vanishes when all incoming sensitivities are `0`. -/
@[simp, grind =] theorem svdFullRankBackwardGradPrinted_zero {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ)
    (V : Matrix n n ℝ) : svdFullRankBackwardGradPrinted U σ V 0 0 0 = 0 := by
  simp [svdFullRankBackwardGradPrinted_def]

/-- When `V ∈ orthogonalGroup n ℝ`, `1 - V * Vᵀ = 0` and `svdLowRankBackwardGrad` simplifies
exactly to the repaired formula `svdFullRankBackwardGrad`. -/
theorem svdLowRankBackwardGrad_eq_svdFullRankBackwardGrad_of_orthogonalGroup {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ)
    {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) (Ubar : Matrix m n ℝ)
    (Sbar Vbar : Matrix n n ℝ) : svdLowRankBackwardGrad U σ V Ubar Sbar Vbar =
      svdFullRankBackwardGrad U σ V Ubar Sbar Vbar := by
  have hVVt : 1 - V * Vᵀ = 0 := by rw [(mem_orthogonalGroup_iff n ℝ).mp hV, sub_self]
  rw [svdLowRankBackwardGrad_def, svdFullRankBackwardGrad_def, hVVt, Matrix.mul_zero, add_zero,
    Matrix.add_mul]; simp only [Matrix.mul_assoc]

/-- Exact discrepancy between the repaired and printed full-rank SVD backward formulas. -/
theorem svdFullRankBackwardGrad_sub_svdFullRankBackwardGradPrinted {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ)
    (V : Matrix n n ℝ) (Ubar : Matrix m n ℝ) (Sbar Vbar : Matrix n n ℝ) :
    svdFullRankBackwardGrad U σ V Ubar Sbar Vbar -
        svdFullRankBackwardGradPrinted U σ V Ubar Sbar Vbar =
      (2 : ℝ) • ((1 - U * Uᵀ) * Ubar * diagonal (fun i ↦ (σ i)⁻¹) * Vᵀ) := by
  rw [svdFullRankBackwardGrad_def, svdFullRankBackwardGradPrinted_def]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Local $C^\infty$-smooth thin SVD branch around any full-column-rank matrix
`M₀ = U₀ * diagonal σ₀ * V₀ᵀ` with `U₀.IsOrthonormalCols`, `V₀ ∈ orthogonalGroup n ℝ`,
strictly positive singular values `σ₀`, and simple spectrum (`Function.Injective σ₀`). -/
theorem exists_local_smooth_thin_svd_of_injective {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M₀ U₀ : Matrix m n ℝ} {V₀ : Matrix n n ℝ} {σ₀ : n → ℝ}
    (hU₀ : U₀.IsOrthonormalCols) (hV₀ : V₀ ∈ orthogonalGroup n ℝ)
    (hσ₀_pos : ∀ i, 0 < σ₀ i) (hσ₀_inj : Function.Injective σ₀)
    (hM₀ : M₀ = U₀ * diagonal σ₀ * V₀ᵀ) :
    ∃ (U_loc : Matrix m n ℝ → Matrix m n ℝ) (σ_loc : Matrix m n ℝ → n → ℝ)
      (V_loc : Matrix m n ℝ → Matrix n n ℝ),
      U_loc M₀ = U₀ ∧ σ_loc M₀ = σ₀ ∧ V_loc M₀ = V₀ ∧
      ContDiffAt ℝ ⊤ U_loc M₀ ∧ ContDiffAt ℝ ⊤ σ_loc M₀ ∧ ContDiffAt ℝ ⊤ V_loc M₀ ∧
      (∀ M, V_loc M ∈ orthogonalGroup n ℝ) ∧
      (∀ᶠ M in 𝓝 M₀, (U_loc M).IsOrthonormalCols ∧ (∀ i, 0 < σ_loc M i) ∧
        M = U_loc M * diagonal (σ_loc M) * (V_loc M)ᵀ) := by
  have hH₀_eq := polarSymmFactor_eq_of_thin_svd hU₀ hV₀ (fun i ↦ (hσ₀_pos i).le) hM₀
  have hH₀_pd : (polarSymmFactor M₀).PosDef :=
    hH₀_eq ▸ (orthogonal_conj_right_posDef_iff hV₀).mpr (posDef_diagonal_iff.mpr hσ₀_pos)
  have hrank : M₀.rank = Fintype.card n := (posDef_polarSymmFactor_iff_rank_eq_card M₀).mp hH₀_pd
  obtain ⟨V_evd, σ_evd, hV_evd_at, hσ_evd_at, hV_evd_sm, hσ_evd_sm, hV_evd_orth, hH_evd⟩ :=
    exists_local_smooth_evd_of_injective (isSymm_polarSymmFactor M₀) hV₀ hσ₀_inj hH₀_eq
  let symmCLM : Matrix n n ℝ →L[ℝ] selfAdjoint.submodule ℝ (Matrix n n ℝ) :=
    LinearMap.toContinuousLinearMap ⟨⟨fun A ↦ ⟨symmPart A, isSymm_symmPart A⟩,
      fun _ _ ↦ Subtype.ext <| by ext i j; simp [symmPart_apply]; ring⟩,
      fun _ _ ↦ Subtype.ext <| by ext i j; simp [symmPart_apply]; ring⟩
  let H_symm : Matrix m n ℝ → selfAdjoint.submodule ℝ (Matrix n n ℝ) :=
    fun M ↦ symmCLM (polarSymmFactor M)
  have hH_symm_coe (M : Matrix m n ℝ) : (H_symm M).1 = polarSymmFactor M :=
    symmPart_eq_self_of_isSymm (isSymm_polarSymmFactor M)
  have hH_symm_at : H_symm M₀ = ⟨polarSymmFactor M₀, isSymm_polarSymmFactor M₀⟩ :=
    Subtype.ext (hH_symm_coe M₀)
  have hH_symm_sm : ContDiffAt ℝ ⊤ H_symm M₀ :=
    symmCLM.contDiff.contDiffAt.comp M₀ (contDiffAt_polarSymmFactor hrank)
  let V_loc : Matrix m n ℝ → Matrix n n ℝ := fun M ↦ V_evd (H_symm M)
  let σ_loc : Matrix m n ℝ → n → ℝ := fun M ↦ σ_evd (H_symm M)
  let U_loc : Matrix m n ℝ → Matrix m n ℝ := fun M ↦ stiefelPolarFactor M * V_loc M
  have hV_sm : ContDiffAt ℝ ⊤ V_loc M₀ := (hH_symm_at ▸ hV_evd_sm).comp M₀ hH_symm_sm
  have hσ_sm : ContDiffAt ℝ ⊤ σ_loc M₀ := (hH_symm_at ▸ hσ_evd_sm).comp M₀ hH_symm_sm
  have hev_pd : ∀ᶠ M in 𝓝 M₀, (polarSymmFactor M).PosDef := by
    by_cases hne : Nonempty n
    · let δ := Finset.univ.inf' Finset.univ_nonempty σ₀
      have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hσ₀_pos i
      filter_upwards [(contDiffAt_polarSymmFactor hrank).continuousAt.eventually
        (Metric.ball_mem_nhds _ hδ)] with M hM
      exact posDef_of_frobenius_norm_sub_lt hV₀ hH₀_eq
        (fun i ↦ Finset.inf'_le σ₀ (Finset.mem_univ i)) (isSymm_polarSymmFactor M)
        (dist_eq_norm (polarSymmFactor M) (polarSymmFactor M₀) ▸ Metric.mem_ball.mp hM)
    · rw [not_nonempty_iff] at hne; exact Eventually.of_forall fun M ↦
        posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_iff_isSymm.mpr (isSymm_polarSymmFactor M),
          fun x hx ↦ False.elim (hx (Subsingleton.elim x 0))⟩
  refine ⟨U_loc, σ_loc, V_loc, ?_, by simpa [σ_loc, hH_symm_at] using hσ_evd_at,
    by simpa [V_loc, hH_symm_at] using hV_evd_at,
    contDiffAt_rect_mul (contDiffAt_stiefelPolarFactor hrank) hV_sm, hσ_sm, hV_sm,
    fun M ↦ hV_evd_orth _, ?_⟩
  · change stiefelPolarFactor M₀ * V_evd (H_symm M₀) = U₀
    rw [hH_symm_at, hV_evd_at, (stiefelPolarFactor_eq_mul_polarSymmFactor_inv hrank).trans
        ((isRightPolarDecomp_of_thin_svd hU₀ hV₀ (fun i ↦ (hσ₀_pos i).le)
          hM₀).eq_mul_polarSymmFactor_inv hrank).symm,
      Matrix.mul_assoc, (mem_orthogonalGroup_iff' n ℝ).mp hV₀, Matrix.mul_one]
  · filter_upwards [hev_pd, hH_symm_sm.continuousAt.eventually (hH_symm_at ▸ hH_evd)] with M hpd
      hevd
    have hpolM := isRightPolarDecomp_stiefelPolarFactor_polarSymmFactor
      ((posDef_polarSymmFactor_iff_rank_eq_card M).mp hpd)
    have hevd' : polarSymmFactor M = V_loc M * diagonal (σ_loc M) * (V_loc M)ᵀ := by
      simpa only [hH_symm_coe M] using hevd
    refine ⟨hpolM.isOrthonormalCols.mul (isOrthonormalCols_iff.mpr
      ((mem_orthogonalGroup_iff' n ℝ).mp (hV_evd_orth _))), posDef_diagonal_iff.mp
      ((orthogonal_conj_right_posDef_iff (hV_evd_orth _)).mp (hevd' ▸ hpd)), ?_⟩
    (conv_lhs => rw [hpolM.eq_mul, hevd']); simp only [U_loc, Matrix.mul_assoc]

/-- Reverse-mode Fréchet derivative of a composite scalar loss
`M ↦ ℓ (U_loc M, diagonal (σ_loc M), V_loc M)` at a full-column-rank matrix `M₀` with simple
positive singular values along any differentiable local thin SVD branch `(U_loc, σ_loc, V_loc)`.
-/
theorem hasFDerivAt_loss_of_fullrank_simple_svd {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {M₀ U₀ : Matrix m n ℝ} {V₀ : Matrix n n ℝ} {σ₀ : n → ℝ}
    (hU₀ : U₀.IsOrthonormalCols) (hV₀ : V₀ ∈ orthogonalGroup n ℝ) (hσ₀_pos : ∀ i, 0 < σ₀ i)
    (hσ₀_inj : Function.Injective σ₀) {U_loc : Matrix m n ℝ → Matrix m n ℝ}
    {σ_loc : Matrix m n ℝ → n → ℝ} {V_loc : Matrix m n ℝ → Matrix n n ℝ}
    (hU_at : U_loc M₀ = U₀) (hσ_at : σ_loc M₀ = σ₀) (hV_at : V_loc M₀ = V₀)
    (hU_diff : DifferentiableAt ℝ U_loc M₀) (hσ_diff : DifferentiableAt ℝ σ_loc M₀)
    (hV_diff : DifferentiableAt ℝ V_loc M₀)
    (h_svd : ∀ᶠ M in 𝓝 M₀, (U_loc M).IsOrthonormalCols ∧ V_loc M ∈ orthogonalGroup n ℝ ∧
      M = U_loc M * diagonal (σ_loc M) * (V_loc M)ᵀ)
    {Ubar : Matrix m n ℝ} {Sbar Vbar : Matrix n n ℝ}
    {ℓ : Matrix m n ℝ × Matrix n n ℝ × Matrix n n ℝ → ℝ} (hℓ : HasFDerivAt ℓ
      ((frobeniusGradCLM Ubar).comp (ContinuousLinearMap.fst ℝ _ _) + (frobeniusGradCLM Sbar).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
        (frobeniusGradCLM Vbar).comp ((ContinuousLinearMap.snd ℝ _ _).comp
          (ContinuousLinearMap.snd ℝ _ _))) (U₀, diagonal σ₀, V₀)) :
    HasFDerivAt (fun M ↦ ℓ (U_loc M, diagonal (σ_loc M), V_loc M))
      (frobeniusGradCLM (svdFullRankBackwardGrad U₀ σ₀ V₀ Ubar Sbar Vbar)) M₀ := by
  let U' := fderiv ℝ U_loc M₀; let σ' := fderiv ℝ σ_loc M₀; let V' := fderiv ℝ V_loc M₀
  have hVT_diff := (rectTransposeCLM n n).hasFDerivAt.comp M₀ hV_diff.hasFDerivAt
  have hdiag_diff := (svdDiagonalCLM n).hasFDerivAt.comp M₀ hσ_diff.hasFDerivAt
  have hUU_uniq := (hasFDerivAt_rect_mul ((rectTransposeCLM m n).hasFDerivAt.comp M₀
    hU_diff.hasFDerivAt) hU_diff.hasFDerivAt).unique ((hasFDerivAt_const (1 : Matrix n n ℝ)
      M₀).congr_of_eventuallyEq (h_svd.mono fun _ h ↦ isOrthonormalCols_iff.mp h.1))
  have hVV_uniq := (hasFDerivAt_rect_mul hVT_diff hV_diff.hasFDerivAt).unique
    ((hasFDerivAt_const (1 : Matrix n n ℝ) M₀).congr_of_eventuallyEq
      (h_svd.mono fun _ h ↦ (mem_orthogonalGroup_iff' n ℝ).mp h.2.1))
  have hM_uniq := (hasFDerivAt_id M₀).unique ((hasFDerivAt_rect_mul
    (hasFDerivAt_rect_mul hU_diff.hasFDerivAt hdiag_diff) hVT_diff).congr_of_eventuallyEq
    (h_svd.mono fun _ h ↦ h.2.2))
  refine (((by rw [hU_at, hσ_at, hV_at] :
    (U_loc M₀, diagonal (σ_loc M₀), V_loc M₀) = (U₀, diagonal σ₀, V₀)) ▸ hℓ).comp M₀
    (hU_diff.hasFDerivAt.prodMk (hdiag_diff.prodMk hV_diff.hasFDerivAt))).congr_fderiv
    (ContinuousLinearMap.ext fun dM ↦ ?_)
  have hdU : (U' dM)ᵀ * U₀ + U₀ᵀ * U' dM = 0 := by
    have h := DFunLike.congr_fun hUU_uniq dM
    change (U_loc M₀)ᵀ * U' dM + (U' dM)ᵀ * U_loc M₀ = 0 at h; rwa [hU_at, add_comm] at h
  have hdV : (V' dM)ᵀ * V₀ + V₀ᵀ * V' dM = 0 := by
    have h := DFunLike.congr_fun hVV_uniq dM
    change (V_loc M₀)ᵀ * V' dM + (V' dM)ᵀ * V_loc M₀ = 0 at h; rwa [hV_at, add_comm] at h
  have hdM : dM = U' dM * diagonal σ₀ * V₀ᵀ + U₀ * diagonal (σ' dM) * V₀ᵀ +
      U₀ * diagonal σ₀ * (V' dM)ᵀ := by
    have h := DFunLike.congr_fun hM_uniq dM
    change dM = (U_loc M₀ * diagonal (σ_loc M₀)) * (V' dM)ᵀ + (U_loc M₀ * diagonal (σ' dM) +
      U' dM * diagonal (σ_loc M₀)) * (V_loc M₀)ᵀ at h
    rw [hU_at, hσ_at, hV_at] at h; conv_lhs => rw [h]
    simp only [Matrix.add_mul, Matrix.mul_assoc]; abel
  change ⟪Ubar, U' dM⟫_ℝ + ⟪Sbar, diagonal (σ' dM)⟫_ℝ + ⟪Vbar, V' dM⟫_ℝ = _
  rw [← svdLowRankBackwardGrad_eq_svdFullRankBackwardGrad_of_orthogonalGroup U₀ σ₀ hV₀]
  exact frobenius_inner_svdLowRankBackwardGrad_eq hU₀
    (isOrthonormalCols_iff.mpr ((mem_orthogonalGroup_iff' n ℝ).mp hV₀)) hσ₀_pos hσ₀_inj
    hdU hdV (isDiag_diagonal (σ' dM)) hdM

/-- Explicit `3 × 2` sign-discrepancy counterexample refuting the printed minus sign in
`\label{cor:fullrank_svd_backward}`: `svdFullRankBackwardGradPrinted` differs from
`svdLowRankBackwardGrad` and fails `HasFDerivAt` on the smooth local thin SVD branch at `A`,
while `svdFullRankBackwardGrad` gives the exact Fréchet derivative. -/
theorem cor_fullrank_svd_backward_printed_counterexample_fin3_fin2 :
    let U : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let s : Fin 2 → ℝ := ![3, 1]
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 3) (Fin 2) ℝ := U * diagonal s * Vᵀ
    let Ubar : Matrix (Fin 3) (Fin 2) ℝ := single 2 0 1
    let ℓ : Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun p ↦ ⟪Ubar, p.1⟫_ℝ
    U.IsOrthonormalCols ∧ V ∈ orthogonalGroup (Fin 2) ℝ ∧
      (∀ i, 0 < s i) ∧ Function.Injective s ∧ A = U * diagonal s * Vᵀ ∧
      svdFullRankBackwardGradPrinted U s V Ubar 0 0 ≠
        svdLowRankBackwardGrad U s V Ubar 0 0 ∧
      ∃ (U_loc : Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 2) ℝ)
        (σ_loc : Matrix (Fin 3) (Fin 2) ℝ → Fin 2 → ℝ)
        (V_loc : Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ),
        U_loc A = U ∧ σ_loc A = s ∧ V_loc A = V ∧
        ContDiffAt ℝ ⊤ U_loc A ∧ ContDiffAt ℝ ⊤ σ_loc A ∧ ContDiffAt ℝ ⊤ V_loc A ∧
        HasFDerivAt (fun M ↦ ℓ (U_loc M, diagonal (σ_loc M), V_loc M))
          (frobeniusGradCLM (svdFullRankBackwardGrad U s V Ubar 0 0)) A ∧
        ¬ HasFDerivAt (fun M ↦ ℓ (U_loc M, diagonal (σ_loc M), V_loc M))
          (frobeniusGradCLM (svdFullRankBackwardGradPrinted U s V Ubar 0 0)) A := by
  intro U s V A Ubar ℓ
  have hU : U.IsOrthonormalCols := by rw [isOrthonormalCols_iff]; ext i j; fin_cases i <;>
    fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three]
  have hV : V ∈ orthogonalGroup (Fin 2) ℝ := Submonoid.one_mem _
  have hs_pos : ∀ i, 0 < s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hs_inj : Function.Injective s := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [s] at h ⊢
  have hUtUbar : Uᵀ * Ubar = 0 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [U, Ubar, Matrix.mul_apply, Fin.sum_univ_three]
  have hUbarTU : Ubarᵀ * U = 0 := by simpa [transpose_mul] using congr_arg transpose hUtUbar
  have hUUtUbar : (1 - U * Uᵀ) * Ubar = Ubar := by
    simp [Matrix.sub_mul, Matrix.mul_assoc, hUtUbar]
  have hSinv : Ubar * diagonal (fun i ↦ (s i)⁻¹) * Vᵀ = single 2 0 (1 / 3 : ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ubar, s, V, mul_diagonal]
  have hrep_val : svdFullRankBackwardGrad U s V Ubar 0 0 = single 2 0 (1 / 3 : ℝ) := by
    rw [svdFullRankBackwardGrad_def, hUtUbar, hUbarTU]; simp [hUUtUbar, hSinv]
  have hprint_val : svdFullRankBackwardGradPrinted U s V Ubar 0 0 = -single 2 0 (1 / 3 : ℝ) := by
    rw [svdFullRankBackwardGradPrinted_def, hUtUbar, hUbarTU]; simp [hUUtUbar, hSinv]
  have hne : svdFullRankBackwardGradPrinted U s V Ubar 0 0 ≠
      svdLowRankBackwardGrad U s V Ubar 0 0 := by
    rw [svdLowRankBackwardGrad_eq_svdFullRankBackwardGrad_of_orthogonalGroup _ _ hV,
      hrep_val, hprint_val]
    intro h; have h20 := congr_fun (congr_fun h 2) 0; simp at h20; norm_num at h20
  obtain ⟨U_loc, σ_loc, V_loc, hU_at, hσ_at, hV_at, hU_sm, hσ_sm, hV_sm, hV_orth, h_svd⟩ :=
    exists_local_smooth_thin_svd_of_injective hU hV hs_pos hs_inj rfl
  let fst32 := ContinuousLinearMap.fst ℝ (Matrix (Fin 3) (Fin 2) ℝ)
    (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ)
  let snd32 := ContinuousLinearMap.snd ℝ (Matrix (Fin 3) (Fin 2) ℝ)
    (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ)
  let L : Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ×
      Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ := (frobeniusGradCLM Ubar).comp fst32 +
    (frobeniusGradCLM 0).comp ((ContinuousLinearMap.fst ℝ _ _).comp snd32) +
    (frobeniusGradCLM 0).comp ((ContinuousLinearMap.snd ℝ _ _).comp snd32)
  have hℓ : HasFDerivAt ℓ L (U, diagonal s, V) := by
    rw [show ℓ = L from by ext p; simp [ℓ, L, fst32, frobeniusGradCLM_apply]]; exact L.hasFDerivAt
  have hgood := hasFDerivAt_loss_of_fullrank_simple_svd hU hV hs_pos hs_inj hU_at hσ_at hV_at
    (hU_sm.differentiableAt (by simp)) (hσ_sm.differentiableAt (by simp))
    (hV_sm.differentiableAt (by simp)) (h_svd.mono fun M h ↦ ⟨h.1, hV_orth M, h.2.2⟩) hℓ
  have hbad : ¬ HasFDerivAt (fun M ↦ ℓ (U_loc M, diagonal (σ_loc M), V_loc M))
      (frobeniusGradCLM (svdFullRankBackwardGradPrinted U s V Ubar 0 0)) A := fun hbad' ↦ by
    have huniq := DFunLike.congr_fun (hgood.unique hbad') Ubar
    rw [frobeniusGradCLM_apply, frobeniusGradCLM_apply, hrep_val, hprint_val,
      frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul] at huniq
    simp [Ubar, Fin.sum_univ_three, Fin.sum_univ_two] at huniq; norm_num at huniq
  exact ⟨hU, hV, hs_pos, hs_inj, rfl, hne,
    U_loc, σ_loc, V_loc, hU_at, hσ_at, hV_at, hU_sm, hσ_sm, hV_sm, hgood, hbad⟩

end FullRankSvdBackward

end Papers.arxiv_2609_32505
