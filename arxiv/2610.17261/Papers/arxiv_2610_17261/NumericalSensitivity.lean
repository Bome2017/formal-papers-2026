module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Kocvara, "Failure Modes of
   Interior-Point SDP Solvers on Moment--SOS Hierarchies", arXiv:2610.17261,
   https://arxiv.org/abs/2610.17261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.LinearPerturbation
public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.Optimization.InteriorPoint.SemidefiniteNT
public import Papers.arxiv_2610_17261.SpectralDiagnostics

import PaperLib.Analysis.Matrix.Cholesky
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Numerical Sensitivity of Nesterov--Todd Scaling and Schur Systems

Formalizes Nesterov--Todd scaling via Cholesky--SVD factors, spectral-norm and condition-number
amplification bounds, two-stage Schur/Newton error decomposition, Weyl PD preservation thresholds,
and a `Fin 2` zero-residual Stage-1 perturbation witness (`coap.tex`,
Sections 3.3, 3.7, 3.8).

## Main declarations

`ntScaling_balance_iff_sqrtFormula`, `ntSvdScaling_bridge_of_factor`,
`exists_ntSvdScaling_and_posDef_sdpSchurMatrix`, `l2_opNorm_ntSvdFactor_le`,
`inv_sqrt_le_l2_opNorm_ntSvdFactor`, `l2_opNorm_ntSvdFactor_sub_le`, `l2CondNumber_ntSvdFactor_le`,
`l2CondNumber_ntSvdScaling_eq`, `abs_sdpSchurMatrix_sub_apply_le`,
`l2_opNorm_sdpSchurMatrix_sub_le`, `newtonStep_sub_eq`, `norm_newtonStep_sub_le`,
`norm_toLp_newtonStep_sub_le`, `newtonStep_sub_eq_zero_residual`,
`newtonStep_ne_of_zero_residual`, `posDef_of_norm_sub_lt_eigenvalues₀`,
`posDef_of_norm_sub_lt_minEigenvalue`, `posDef_sdpSchurMatrix_of_norm_sub_lt`,
`stage1_perturbation_zero_residual_witness_finTwo`.
-/

@[expose] public section

namespace Papers.arxiv_2610_17261

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Nesterov--Todd Scaling via Cholesky--SVD & Schur System -/

section NesterovToddAndSchur
open Optimization.InteriorPoint

private lemma l2_opNorm_orthogonal_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : Vᵀ * V = 1) : ‖V‖ ≤ 1 := by
  have hsq : ‖V‖ ^ 2 ≤ 1 := by
    rw [← Matrix.l2_opNorm_transpose_mul_self V, hV]; exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg V]

private lemma l2_opNorm_cholesky_eq_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {X L_X : Matrix n n ℝ} (hXL : X = L_X * L_Xᵀ) : ‖L_X‖ = Real.sqrt ‖X‖ := by
  rw [← Real.sqrt_sq (norm_nonneg L_X), ← Matrix.l2_opNorm_transpose L_X,
    ← Matrix.l2_opNorm_transpose_mul_self L_Xᵀ, Matrix.transpose_transpose, ← hXL]

private lemma l2_opNorm_ntSvdScaling_eq_sq {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℝ) : ‖ntSvdScaling G‖ = ‖G‖ ^ 2 := by
  simpa [ntSvdScaling_def, Matrix.l2_opNorm_transpose] using
    Matrix.l2_opNorm_transpose_mul_self Gᵀ

section NesterovToddSqrt
open scoped MatrixOrder

/-- Equivalence between `W * S * W = X` (`W.PosDef`) and
`W = X^{1/2} (X^{1/2} S X^{1/2})^{-1/2} X^{1/2}` for positive definite `X, S`. -/
theorem ntScaling_balance_iff_sqrtFormula {n : Type*} [Fintype n] [DecidableEq n]
    {X S W : Matrix n n ℝ} (hX : X.PosDef) (hS : S.PosDef) :
    (W.PosDef ∧ W * S * W = X) ↔
      W = CFC.sqrt X * (CFC.sqrt (CFC.sqrt X * S * CFC.sqrt X))⁻¹ * CFC.sqrt X := by
  rw [← Matrix.sdpNtMatrixW_eq_sqrt_mul_inv_sqrt_mul_sqrt hX hS]
  refine ⟨fun ⟨hW_pd, hWSW⟩ ↦ ?_, ?_⟩
  · obtain ⟨_, _, huniq⟩ := hS.existsUnique_posSemidef_mul_mul hX.posSemidef
    exact (huniq W ⟨hW_pd.posSemidef, hWSW⟩).trans
      (huniq _ ⟨(Matrix.sdpNtMatrixW_posDef hX hS).posSemidef,
        Matrix.sdpNtMatrixW_mul_mul_sdpNtMatrixW hX hS⟩).symm
  · rintro rfl
    exact ⟨Matrix.sdpNtMatrixW_posDef hX hS, Matrix.sdpNtMatrixW_mul_mul_sdpNtMatrixW hX hS⟩

/-- Bridge from `W = ntSvdScaling (ntSvdFactor L_X V σ)` to `W * S * W = X`, the square-root
formula, `Matrix.sdpNtMatrixW X S`, congruences to `diagonal σ`, and PD of `sdpSchurMatrix A W`. -/
theorem ntSvdScaling_bridge_of_factor {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {X S L_X L_S U V : Matrix n n ℝ} {σ : n → ℝ} (hX : X.PosDef) (hS : S.PosDef)
    (hXL : X = L_X * L_Xᵀ) (hSL : S = L_S * L_Sᵀ) (hU : Uᵀ * U = 1) (hVl : Vᵀ * V = 1)
    (hVr : V * Vᵀ = 1) (hσ : ∀ i, 0 < σ i) (hsvd : L_Sᵀ * L_X = U * Matrix.diagonal σ * Vᵀ)
    {A : ι → Matrix.SymmFrobenius n} (hA : LinearIndependent ℝ A) :
    let G := ntSvdFactor L_X V σ; let W := ntSvdScaling G
    W.PosDef ∧ W * S * W = X ∧
      W = CFC.sqrt X * (CFC.sqrt (CFC.sqrt X * S * CFC.sqrt X))⁻¹ * CFC.sqrt X ∧
      W = Matrix.sdpNtMatrixW X S ∧ Gᵀ * S * G = Matrix.diagonal σ ∧
      G⁻¹ * X * G⁻¹ᵀ = Matrix.diagonal σ ∧ (sdpSchurMatrix A W).PosDef ∧
      (∀ h : ι → ℝ, ∃! dy : ι → ℝ, sdpSchurMatrix A W *ᵥ dy = h) := by
  classical
  intro G W
  have hW_pd := posDef_ntSvdScaling hX hXL hVl hσ
  have hW_bal := ntSvdScaling_ntSvdFactor_mul_mul hX hXL hSL hU hVl hVr hσ hsvd
  have hM_pd := posDef_sdpSchurMatrix hW_pd hA
  have hM_det := (Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit
  refine ⟨hW_pd, hW_bal, (ntScaling_balance_iff_sqrtFormula hX hS).mp ⟨hW_pd, hW_bal⟩,
    ntSvdScaling_ntSvdFactor_eq_sdpNtMatrixW hX hS hXL hSL hU hVl hVr hσ hsvd,
    ntSvdFactor_transpose_mul_mul hSL hU hVl hσ hsvd,
    inv_ntSvdFactor_mul_mul_inv_transpose hX hXL hVl hVr hσ, hM_pd, fun h ↦ ?_⟩
  refine ⟨(sdpSchurMatrix A W)⁻¹ *ᵥ h,
    by dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM_det, Matrix.one_mulVec],
    fun dy hdy ↦ Matrix.mulVec_injective_iff_isUnit.mpr hM_pd.isUnit
      (by rw [hdy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM_det, Matrix.one_mulVec])⟩

/-- Existence of Cholesky--SVD NT scaling and PD Schur matrix for PD `X, S`. -/
theorem exists_ntSvdScaling_and_posDef_sdpSchurMatrix {ι n : Type*} [Finite ι] [Fintype n]
    [LinearOrder n] {X S : Matrix n n ℝ} (hX : X.PosDef) (hS : S.PosDef)
    {A : ι → Matrix.SymmFrobenius n} (hA : LinearIndependent ℝ A) :
    ∃ L_X L_S U V : Matrix n n ℝ, ∃ σ : n → ℝ,
      L_X.IsLowerTriangular ∧ (∀ i, 0 ≤ L_X i i) ∧ X = L_X * L_Xᵀ ∧
      L_S.IsLowerTriangular ∧ (∀ i, 0 ≤ L_S i i) ∧ S = L_S * L_Sᵀ ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      (∀ i, 0 < σ i) ∧ L_Sᵀ * L_X = U * Matrix.diagonal σ * Vᵀ ∧
      ntSvdScaling (ntSvdFactor L_X V σ) = Matrix.sdpNtMatrixW X S ∧
      ntSvdScaling (ntSvdFactor L_X V σ) * S * ntSvdScaling (ntSvdFactor L_X V σ) = X ∧
      ntSvdScaling (ntSvdFactor L_X V σ) =
        CFC.sqrt X * (CFC.sqrt (CFC.sqrt X * S * CFC.sqrt X))⁻¹ * CFC.sqrt X ∧
      (sdpSchurMatrix A (ntSvdScaling (ntSvdFactor L_X V σ))).PosDef := by
  obtain ⟨L_X, L_S, U, V, σ, hLX_tri, hLX_diag, hXL, hLS_tri, hLS_diag, hSL,
    hUl, hUr, hVl, hVr, hσ, hsvd, hW_eq⟩ := exists_ntSvdFactor_of_posDef hX hS
  exact ⟨L_X, L_S, U, V, σ, hLX_tri, hLX_diag, hXL, hLS_tri, hLS_diag, hSL, hUl, hUr, hVl, hVr,
    hσ, hsvd, hW_eq, ntSvdScaling_ntSvdFactor_mul_mul hX hXL hSL hUl hVl hVr hσ hsvd,
    by rw [hW_eq, Matrix.sdpNtMatrixW_eq_sqrt_mul_inv_sqrt_mul_sqrt hX hS],
    posDef_sdpSchurMatrix (posDef_ntSvdScaling hX hXL hVl hσ) hA⟩

end NesterovToddSqrt

/-- Upper spectral-norm bound on `ntSvdFactor L_X V σ` and `ntSvdScaling (ntSvdFactor L_X V σ)`
when `0 < sMin ≤ σ i`. -/
theorem l2_opNorm_ntSvdFactor_le {n : Type*} [Fintype n] [DecidableEq n]
    {X L_X V : Matrix n n ℝ} {σ : n → ℝ} {sMin : ℝ} (hXL : X = L_X * L_Xᵀ) (hV : Vᵀ * V = 1)
    (hsMin : 0 < sMin) (hσ : ∀ i, sMin ≤ σ i) :
    ‖ntSvdFactor L_X V σ‖ ≤ Real.sqrt ‖X‖ * (Real.sqrt sMin)⁻¹ ∧
      ‖ntSvdScaling (ntSvdFactor L_X V σ)‖ ≤ ‖X‖ * sMin⁻¹ := by
  let Dinv := Matrix.diagonal fun i ↦ (Real.sqrt (σ i))⁻¹
  have hD_le : ‖Dinv‖ ≤ (Real.sqrt sMin)⁻¹ := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg sMin))).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hsMin.trans_le (hσ i))))]
    exact inv_anti₀ (Real.sqrt_pos.mpr hsMin) (Real.sqrt_le_sqrt (hσ i))
  have hG : ‖ntSvdFactor L_X V σ‖ ≤ Real.sqrt ‖X‖ * (Real.sqrt sMin)⁻¹ := by
    rw [ntSvdFactor_def, ← l2_opNorm_cholesky_eq_sqrt hXL]
    exact ((Matrix.l2_opNorm_mul (L_X * V) Dinv).trans (mul_le_mul_of_nonneg_right
      (Matrix.l2_opNorm_mul L_X V) (norm_nonneg Dinv))).trans ((mul_le_mul
        (mul_le_mul_of_nonneg_left (l2_opNorm_orthogonal_le_one hV) (norm_nonneg L_X))
        hD_le (norm_nonneg Dinv) (by positivity)).trans_eq (by ring))
  refine ⟨hG, ?_⟩
  rw [l2_opNorm_ntSvdScaling_eq_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) hG 2).trans_eq (by
    rw [mul_pow, inv_pow, Real.sq_sqrt (norm_nonneg X), Real.sq_sqrt hsMin.le])

/-- Inverse square-root amplification lower bound: each `(σ i)⁻¹/²` amplifies `ntSvdFactor L_X V σ`
and `(σ i)⁻¹` amplifies `ntSvdScaling (ntSvdFactor L_X V σ)`. -/
theorem inv_sqrt_le_l2_opNorm_ntSvdFactor {n : Type*} [Fintype n] [DecidableEq n]
    {X L_X V : Matrix n n ℝ} {σ : n → ℝ} (hX : X.PosDef) (hXL : X = L_X * L_Xᵀ)
    (hVl : Vᵀ * V = 1) (hσ : ∀ i, 0 < σ i) (i : n) :
    (Real.sqrt ‖X⁻¹‖)⁻¹ * (Real.sqrt (σ i))⁻¹ ≤ ‖ntSvdFactor L_X V σ‖ ∧
      ‖X⁻¹‖⁻¹ * (σ i)⁻¹ ≤ ‖ntSvdScaling (ntSvdFactor L_X V σ)‖ := by
  have : Nonempty n := ⟨i⟩
  have hLX_det := (Matrix.isUnit_iff_isUnit_det L_X).mp (hX.isUnit_of_eq_mul_transpose_self hXL)
  let Dinv := Matrix.diagonal fun k ↦ (Real.sqrt (σ k))⁻¹
  have hD_eq : Vᵀ * L_X⁻¹ * ntSvdFactor L_X V σ = Dinv := by
    rw [ntSvdFactor_def]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc L_X⁻¹ L_X, Matrix.nonsing_inv_mul L_X hLX_det, Matrix.one_mul,
      ← Matrix.mul_assoc Vᵀ V, hVl, Matrix.one_mul]
  have hD_le : (Real.sqrt (σ i))⁻¹ ≤ ‖Dinv‖ := by
    have h := Matrix.abs_apply_le_norm_toEuclideanCLM Dinv i i
    rw [Matrix.l2_opNorm_toEuclideanCLM] at h
    simpa [Dinv, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hσ i)))] using h
  have hLXinv_sq : ‖L_X⁻¹‖ = Real.sqrt ‖X⁻¹‖ := by
    have hsq : ‖L_X⁻¹‖ ^ 2 = ‖X⁻¹‖ := by
      rw [← Matrix.l2_opNorm_transpose_mul_self L_X⁻¹, Matrix.transpose_nonsing_inv,
        ← Matrix.mul_inv_rev, ← hXL]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hD_op : ‖Dinv‖ ≤ Real.sqrt ‖X⁻¹‖ * ‖ntSvdFactor L_X V σ‖ := by
    rw [← hD_eq, ← hLXinv_sq]
    have hVt : ‖Vᵀ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_transpose]; exact l2_opNorm_orthogonal_le_one hVl
    have hmul := (Matrix.l2_opNorm_mul (Vᵀ * L_X⁻¹) (ntSvdFactor L_X V σ)).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul Vᵀ L_X⁻¹) (norm_nonneg _))
    exact hmul.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hVt
      (norm_nonneg L_X⁻¹)) (norm_nonneg (ntSvdFactor L_X V σ))).trans_eq (by ring))
  have hXinv_pos : 0 < ‖X⁻¹‖ := by
    have h1 := Matrix.one_le_l2CondNumber hX.inv.isUnit; rw [Matrix.l2CondNumber_def] at h1
    by_contra! hle; rw [le_antisymm hle (norm_nonneg _), zero_mul] at h1; linarith
  have hG_lb := (inv_mul_le_iff₀ (Real.sqrt_pos.mpr hXinv_pos)).mpr (hD_le.trans hD_op)
  refine ⟨hG_lb, ?_⟩
  rw [l2_opNorm_ntSvdScaling_eq_sq]
  exact (pow_le_pow_left₀ (by positivity) hG_lb 2).trans_eq' (by
    rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt hXinv_pos.le, Real.sq_sqrt (hσ i).le])

/-- Perturbation sensitivity of `ntSvdFactor L_X V σ` wrt singular values `σ ↦ σhat`:
`|σhat i - σ i| ≤ δ` is amplified by `(2 * sMin^(3/2))⁻¹` when `0 < sMin ≤ min (σ i) (σhat i)`. -/
theorem l2_opNorm_ntSvdFactor_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {X L_X V : Matrix n n ℝ} {σ σhat : n → ℝ} {sMin δ : ℝ} (hXL : X = L_X * L_Xᵀ)
    (hV : Vᵀ * V = 1) (hsMin : 0 < sMin) (hδ : 0 ≤ δ) (hσ : ∀ i, sMin ≤ σ i)
    (hσhat : ∀ i, sMin ≤ σhat i) (hdiff : ∀ i, |σhat i - σ i| ≤ δ) :
    ‖ntSvdFactor L_X V σhat - ntSvdFactor L_X V σ‖ ≤
      Real.sqrt ‖X‖ * (δ / (2 * sMin * Real.sqrt sMin)) := by
  let Ddiff := Matrix.diagonal fun i ↦ (Real.sqrt (σhat i))⁻¹ - (Real.sqrt (σ i))⁻¹
  have hfac : ntSvdFactor L_X V σhat - ntSvdFactor L_X V σ = L_X * V * Ddiff := by
    rw [ntSvdFactor_def, ntSvdFactor_def, ← Matrix.mul_sub]
    congr 1; ext i j; by_cases hij : i = j <;> simp [Ddiff, hij]
  have hD_le : ‖Ddiff‖ ≤ δ / (2 * sMin * Real.sqrt sMin) := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    have hr_s := Real.sqrt_pos.mpr (hsMin.trans_le (hσ i))
    have hr_sh := Real.sqrt_pos.mpr (hsMin.trans_le (hσhat i))
    have hid : (Real.sqrt (σhat i))⁻¹ - (Real.sqrt (σ i))⁻¹ = (σ i - σhat i) /
        (Real.sqrt (σhat i) * Real.sqrt (σ i) * (Real.sqrt (σhat i) + Real.sqrt (σ i))) := by
      have h1 : Real.sqrt (σ i) ^ 2 = σ i := Real.sq_sqrt (hsMin.trans_le (hσ i)).le
      have h2 : Real.sqrt (σhat i) ^ 2 = σhat i := Real.sq_sqrt (hsMin.trans_le (hσhat i)).le
      field_simp [hr_s.ne', hr_sh.ne']; linarith
    rw [Real.norm_eq_abs, hid, abs_div, abs_sub_comm,
      abs_of_pos (mul_pos (mul_pos hr_sh hr_s) (add_pos hr_sh hr_s))]
    have hp := (Real.mul_self_sqrt hsMin.le).symm.trans_le (mul_le_mul
      (Real.sqrt_le_sqrt (hσhat i)) (Real.sqrt_le_sqrt (hσ i)) (Real.sqrt_nonneg _) hr_sh.le)
    have hs : 2 * Real.sqrt sMin ≤ Real.sqrt (σhat i) + Real.sqrt (σ i) := by
      linarith [Real.sqrt_le_sqrt (hσhat i), Real.sqrt_le_sqrt (hσ i)]
    exact div_le_div₀ (by positivity) (hdiff i) (by positivity)
      ((show 2 * sMin * Real.sqrt sMin = sMin * (2 * Real.sqrt sMin) by ring).symm ▸
        mul_le_mul hp hs (by positivity) (by positivity))
  rw [hfac, ← l2_opNorm_cholesky_eq_sqrt hXL]
  have hmul := (Matrix.l2_opNorm_mul (L_X * V) Ddiff).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul L_X V) (norm_nonneg Ddiff))
  exact hmul.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (l2_opNorm_orthogonal_le_one hV)
    (norm_nonneg L_X)) hD_le (norm_nonneg Ddiff) (by positivity)).trans_eq (by ring))

/-- Conditioning bound relating `diagonal σ` in `L_Sᵀ * L_X = U * diag(σ) * Vᵀ` to
`S.l2CondNumber * X.l2CondNumber`, and bounding `ntSvdFactor.l2CondNumber` and
`ntSvdScaling.l2CondNumber`. -/
theorem l2CondNumber_ntSvdFactor_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {X S L_X L_S U V : Matrix n n ℝ} {σ : n → ℝ} {sMin sMax : ℝ} (hXL : X = L_X * L_Xᵀ)
    (hSL : S = L_S * L_Sᵀ) (hUr : U * Uᵀ = 1) (hVl : Vᵀ * V = 1) (hVr : V * Vᵀ = 1)
    (hsMin : 0 < sMin) (hσ_lo : ∀ i, sMin ≤ σ i) (hσ_hi : ∀ i, σ i ≤ sMax)
    (hsvd : L_Sᵀ * L_X = U * Matrix.diagonal σ * Vᵀ) :
    (Matrix.diagonal σ).l2CondNumber ≤ Real.sqrt (S.l2CondNumber * X.l2CondNumber) ∧
      (ntSvdFactor L_X V σ).l2CondNumber ≤ L_X.l2CondNumber * Real.sqrt (sMax / sMin) ∧
      (ntSvdScaling (ntSvdFactor L_X V σ)).l2CondNumber ≤ X.l2CondNumber * (sMax / sMin) := by
  have hU_mem : U ∈ Matrix.unitaryGroup n ℝ :=
    (Matrix.mem_unitaryGroup_iff).mpr (by simpa [Matrix.star_eq_conjTranspose] using hUr)
  have hVt_mem : Vᵀ ∈ Matrix.unitaryGroup n ℝ := (Matrix.mem_unitaryGroup_iff).mpr
    (by simpa [Matrix.star_eq_conjTranspose, Matrix.transpose_transpose] using hVl)
  have hV_mem : V ∈ Matrix.unitaryGroup n ℝ :=
    (Matrix.mem_unitaryGroup_iff).mpr (by simpa [Matrix.star_eq_conjTranspose] using hVr)
  have hS_sq : S.l2CondNumber = L_Sᵀ.l2CondNumber ^ 2 := by
    rw [hSL, Matrix.l2CondNumber_mul_transpose_self, show L_Sᵀ.l2CondNumber = L_S.l2CondNumber from
      by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2CondNumber_conjTranspose L_S]
  have hX_sq : X.l2CondNumber = L_X.l2CondNumber ^ 2 := by
    rw [hXL, Matrix.l2CondNumber_mul_transpose_self]
  have hcond_prod :
      (Matrix.diagonal σ).l2CondNumber ≤ Real.sqrt (S.l2CondNumber * X.l2CondNumber) := by
    rw [show (Matrix.diagonal σ).l2CondNumber = (L_Sᵀ * L_X).l2CondNumber from by
      rw [hsvd, Matrix.l2CondNumber_unitary_mul_mul _ hU_mem hVt_mem], hS_sq, hX_sq, ← mul_pow,
      Real.sqrt_sq (mul_nonneg (Matrix.l2CondNumber_nonneg _) (Matrix.l2CondNumber_nonneg _))]
    exact Matrix.l2CondNumber_mul_le L_Sᵀ L_X
  let Dinv := Matrix.diagonal fun i ↦ (Real.sqrt (σ i))⁻¹
  have hD_inv : Dinv⁻¹ = Matrix.diagonal fun i ↦ Real.sqrt (σ i) := Matrix.inv_eq_right_inv <| by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hsMin.trans_le (hσ_lo i))).ne'
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hsMax : 0 < sMax := hsMin.trans_le ((hσ_lo i₀).trans (hσ_hi i₀))
  have hD_cond : Dinv.l2CondNumber ≤ Real.sqrt (sMax / sMin) := by
    rw [Matrix.l2CondNumber_def, Real.sqrt_div hsMax.le, div_eq_mul_inv, mul_comm (Real.sqrt sMax)]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    · rw [Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg sMin))).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hsMin.trans_le (hσ_lo i))))]
      exact inv_anti₀ (Real.sqrt_pos.mpr hsMin) (Real.sqrt_le_sqrt (hσ_lo i))
    · rw [hD_inv, Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg sMax)).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (hsMin.trans_le (hσ_lo i)))]
      exact Real.sqrt_le_sqrt (hσ_hi i)
  have hG_cond :
      (ntSvdFactor L_X V σ).l2CondNumber ≤ L_X.l2CondNumber * Real.sqrt (sMax / sMin) := by
    rw [ntSvdFactor_def]
    have hmul := (Matrix.l2CondNumber_mul_le (L_X * V) Dinv).trans (mul_le_mul_of_nonneg_right
      (Matrix.l2CondNumber_mul_le L_X V) (Matrix.l2CondNumber_nonneg Dinv))
    rw [Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup hV_mem, mul_one] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left hD_cond (Matrix.l2CondNumber_nonneg L_X))
  have hW_cond :
      (ntSvdScaling (ntSvdFactor L_X V σ)).l2CondNumber ≤ X.l2CondNumber * (sMax / sMin) := by
    rw [ntSvdScaling_def, Matrix.l2CondNumber_mul_transpose_self, hX_sq]
    exact (pow_le_pow_left₀ (Matrix.l2CondNumber_nonneg _) hG_cond 2).trans_eq (by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hsMax.le hsMin.le)])
  exact ⟨hcond_prod, hG_cond, hW_cond⟩

/-- `ntSvdScaling G` squares the condition number of `G`. -/
theorem l2CondNumber_ntSvdScaling_eq {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℝ) : (ntSvdScaling G).l2CondNumber = G.l2CondNumber ^ 2 := by
  rw [ntSvdScaling_def, Matrix.l2CondNumber_mul_transpose_self]

end NesterovToddAndSchur

/-! ### 2. Stage-1 vs. Stage-2 Schur Assembly & Newton Step Sensitivity -/

section Stage1VsStage2
open Optimization.InteriorPoint

private lemma abs_trace_le_card_mul_l2_opNorm {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) : |M.trace| ≤ (Fintype.card m : ℝ) * ‖M‖ := by
  simpa only [Real.norm_eq_abs] using Matrix.norm_trace_le_card_mul_l2_opNorm M

private lemma l2_opNorm_mul₄_le {m : Type*} [Fintype m] [DecidableEq m]
    (A B C D : Matrix m m ℝ) : ‖A * B * C * D‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ :=
  (Matrix.l2_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_right
    ((Matrix.l2_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_right
      (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) (norm_nonneg _)

/-- **Stage-1 Schur matrix entrywise perturbation bound**:
`|(sdpSchurMatrix A What - sdpSchurMatrix A W) i j| ≤
  card m * ‖(A i).toMatrix‖ * ‖(A j).toMatrix‖ * (‖What‖ + ‖W‖) * ‖What - W‖`. -/
theorem abs_sdpSchurMatrix_sub_apply_le {ι m : Type*} [Fintype m] [DecidableEq m]
    (A : ι → Matrix.SymmFrobenius m) (W What : Matrix m m ℝ) (i j : ι) :
    |(sdpSchurMatrix A What - sdpSchurMatrix A W) i j| ≤
      (Fintype.card m : ℝ) * ‖(A i).toMatrix‖ * ‖(A j).toMatrix‖ *
        (‖What‖ + ‖W‖) * ‖What - W‖ := by
  let Ai := (A i).toMatrix; let Aj := (A j).toMatrix; let ΔW := What - W
  have hsplit : (sdpSchurMatrix A What - sdpSchurMatrix A W) i j =
      (Ai * ΔW * Aj * What).trace + (Ai * W * Aj * ΔW).trace := by
    rw [Matrix.sub_apply, sdpSchurMatrix_apply, sdpSchurMatrix_apply, ← Matrix.trace_sub,
      ← Matrix.trace_add]; congr 1; dsimp only [Ai, Aj, ΔW]; noncomm_ring
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_trace_le_card_mul_l2_opNorm _).trans
      (mul_le_mul_of_nonneg_left (l2_opNorm_mul₄_le Ai ΔW Aj What) (Nat.cast_nonneg _)))
    ((abs_trace_le_card_mul_l2_opNorm _).trans
      (mul_le_mul_of_nonneg_left (l2_opNorm_mul₄_le Ai W Aj ΔW) (Nat.cast_nonneg _)))).trans_eq
    (by ring))

/-- **Stage-1 Schur matrix operator-norm perturbation bound**. -/
theorem l2_opNorm_sdpSchurMatrix_sub_le {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] (A : ι → Matrix.SymmFrobenius m) (W What : Matrix m m ℝ) :
    ‖sdpSchurMatrix A What - sdpSchurMatrix A W‖ ≤
      (Fintype.card m : ℝ) * (∑ i : ι, ‖(A i).toMatrix‖ ^ 2) *
        (‖What‖ + ‖W‖) * ‖What - W‖ := by
  let C : ℝ := (Fintype.card m : ℝ) * (‖What‖ + ‖W‖) * ‖What - W‖
  have hop : ‖sdpSchurMatrix A What - sdpSchurMatrix A W‖ ≤ Real.sqrt
      (∑ i : ι, ∑ j : ι, ((sdpSchurMatrix A What - sdpSchurMatrix A W) i j) ^ 2) := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]; exact Matrix.norm_toEuclideanCLM_real_le_sqrt_sum_sq _
  have hsum : ∑ i : ι, ∑ j : ι, ((sdpSchurMatrix A What - sdpSchurMatrix A W) i j) ^ 2 ≤
      (C * ∑ i : ι, ‖(A i).toMatrix‖ ^ 2) ^ 2 := by
    calc ∑ i : ι, ∑ j : ι, ((sdpSchurMatrix A What - sdpSchurMatrix A W) i j) ^ 2
        ≤ ∑ i : ι, ∑ j : ι, (C * ‖(A i).toMatrix‖ * ‖(A j).toMatrix‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
              ((abs_sdpSchurMatrix_sub_apply_le A W What i j).trans_eq (by dsimp [C]; ring)) 2
      _ = (C * ∑ i : ι, ‖(A i).toMatrix‖ ^ 2) ^ 2 := by
          simp_rw [show ∀ i j : ι, (C * ‖(A i).toMatrix‖ * ‖(A j).toMatrix‖) ^ 2 =
            C ^ 2 * (‖(A i).toMatrix‖ ^ 2 * ‖(A j).toMatrix‖ ^ 2) from fun _ _ ↦ by ring,
            ← Finset.mul_sum, ← Finset.sum_mul]; ring
  exact (hop.trans (Real.sqrt_le_sqrt hsum)).trans_eq
    ((Real.sqrt_sq (by positivity)).trans (by dsimp [C]; ring))

/-- **Stage-1 + Stage-2 Newton step error decomposition**. -/
theorem newtonStep_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Mhat : Matrix ι ι ℝ} {h r dy dyHat : ι → ℝ} (hM : M.det ≠ 0)
    (hpert : ‖Mhat - M‖ < ‖M⁻¹‖⁻¹) (hExact : M *ᵥ dy = h) (hApprox : Mhat *ᵥ dyHat = h + r) :
    Mhat.det ≠ 0 ∧ dyHat - dy = Mhat⁻¹ *ᵥ (r - (Mhat - M) *ᵥ dy) := by
  have hpert_clm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M - Mhat)‖ <
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖⁻¹ := by
    rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM, norm_sub_rev]; exact hpert
  have hMhat_det := Matrix.det_ne_zero_of_norm_toEuclideanCLM_sub_lt hM hpert_clm
  have hdiff : Mhat *ᵥ (dyHat - dy) = r - (Mhat - M) *ᵥ dy := by
    rw [Matrix.mulVec_sub, hApprox, Matrix.sub_mulVec, hExact]; abel
  refine ⟨hMhat_det, ?_⟩
  rw [← hdiff, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul Mhat (isUnit_iff_ne_zero.mpr hMhat_det), Matrix.one_mulVec]

/-- **Stage-1 + Stage-2 Newton step Euclidean forward error bound**. -/
theorem norm_newtonStep_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Mhat : Matrix ι ι ℝ} {h r dy dyHat : EuclideanSpace ℝ ι} (hM : M.det ≠ 0)
    (hpert : ‖Mhat - M‖ < ‖M⁻¹‖⁻¹) (hExact : M.toEuclideanLin dy = h)
    (hApprox : Mhat.toEuclideanLin dyHat = h + r) :
    Mhat.det ≠ 0 ∧ ‖dyHat - dy‖ ≤ (‖M⁻¹‖⁻¹ - ‖Mhat - M‖)⁻¹ * (‖r‖ + ‖Mhat - M‖ * ‖dy‖) := by
  have hpert_clm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M - Mhat)‖ <
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖⁻¹ := by
    rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM, norm_sub_rev]; exact hpert
  have hMhat_det := Matrix.det_ne_zero_of_norm_toEuclideanCLM_sub_lt hM hpert_clm
  have hinv_le : ‖Mhat⁻¹‖ ≤ (‖M⁻¹‖⁻¹ - ‖Mhat - M‖)⁻¹ := by
    simpa only [Matrix.l2_opNorm_toEuclideanCLM, norm_sub_rev] using
      Matrix.norm_toEuclideanCLM_inv_le_of_norm_toEuclideanCLM_sub_lt hM hpert_clm
  have hlin : Mhat.toEuclideanLin (dyHat - dy) = r - (Mhat - M).toEuclideanLin dy := by
    rw [map_sub, hApprox, show (Mhat - M).toEuclideanLin dy = Mhat.toEuclideanLin dy - h from by
      rw [map_sub, LinearMap.sub_apply, hExact]]; abel
  have hinv_self : Mhat⁻¹.toEuclideanLin (Mhat.toEuclideanLin (dyHat - dy)) = dyHat - dy :=
    WithLp.ofLp_injective 2 (by
      change Mhat⁻¹ *ᵥ (Mhat *ᵥ (dyHat - dy).ofLp) = (dyHat - dy).ofLp
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mhat (isUnit_iff_ne_zero.mpr hMhat_det),
        Matrix.one_mulVec])
  have h1 : ‖dyHat - dy‖ ≤ ‖Mhat⁻¹‖ * ‖r - (Mhat - M).toEuclideanLin dy‖ := by
    rw [← hinv_self, hlin]; exact Matrix.norm_toEuclideanLin_le Mhat⁻¹ _
  have h2 : ‖r - (Mhat - M).toEuclideanLin dy‖ ≤ ‖r‖ + ‖Mhat - M‖ * ‖dy‖ :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (Matrix.norm_toEuclideanLin_le (Mhat - M) dy))
  exact ⟨hMhat_det, h1.trans (mul_le_mul hinv_le h2 (norm_nonneg _)
    (inv_nonneg.mpr (sub_pos.mpr hpert).le))⟩

/-- Vector (`WithLp.toLp 2`) form of `norm_newtonStep_sub_le` for `dy dyHat h r : ι → ℝ`. -/
theorem norm_toLp_newtonStep_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Mhat : Matrix ι ι ℝ} {h r dy dyHat : ι → ℝ} (hM : M.det ≠ 0)
    (hpert : ‖Mhat - M‖ < ‖M⁻¹‖⁻¹) (hExact : M *ᵥ dy = h) (hApprox : Mhat *ᵥ dyHat = h + r) :
    Mhat.det ≠ 0 ∧ ‖WithLp.toLp 2 (dyHat - dy)‖ ≤ (‖M⁻¹‖⁻¹ - ‖Mhat - M‖)⁻¹ *
        (‖WithLp.toLp 2 r‖ + ‖Mhat - M‖ * ‖WithLp.toLp 2 dy‖) :=
  norm_newtonStep_sub_le hM hpert (WithLp.ofLp_injective 2 hExact) (WithLp.ofLp_injective 2 hApprox)

/-- **Stage-2 non-recoverability (`r = 0`)**: even when Stage 2 solves `Mhat *ᵥ dyHat = h` to
exact zero residual (`r = 0`), `dyHat - dy = - (Mhat⁻¹ *ᵥ ((Mhat - M) *ᵥ dy))`. -/
theorem newtonStep_sub_eq_zero_residual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Mhat : Matrix ι ι ℝ} {h dy dyHat : ι → ℝ} (hM : M.det ≠ 0)
    (hpert : ‖Mhat - M‖ < ‖M⁻¹‖⁻¹) (hExact : M *ᵥ dy = h) (hApprox : Mhat *ᵥ dyHat = h) :
    Mhat.det ≠ 0 ∧ dyHat - dy = -(Mhat⁻¹ *ᵥ ((Mhat - M) *ᵥ dy)) ∧
      ‖WithLp.toLp 2 (dyHat - dy)‖ ≤
        (‖M⁻¹‖⁻¹ - ‖Mhat - M‖)⁻¹ * (‖Mhat - M‖ * ‖WithLp.toLp 2 dy‖) := by
  obtain ⟨hMhat_det, hdecomp⟩ := newtonStep_sub_eq hM hpert hExact (r := 0) (by simpa using hApprox)
  obtain ⟨_, hbound⟩ :=
    norm_toLp_newtonStep_sub_le hM hpert hExact (r := 0) (by simpa using hApprox)
  rw [zero_sub, Matrix.mulVec_neg] at hdecomp
  exact ⟨hMhat_det, hdecomp, by
    simpa only [show WithLp.toLp 2 (0 : ι → ℝ) = 0 from rfl, norm_zero, zero_add] using hbound⟩

/-- Under zero Stage-2 residual (`Mhat *ᵥ dyHat = h`) and `‖Mhat - M‖ < ‖M⁻¹‖⁻¹`, `dyHat ≠ dy`
holds if and only if `(Mhat - M) *ᵥ dy ≠ 0`. -/
theorem newtonStep_ne_of_zero_residual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Mhat : Matrix ι ι ℝ} {h dy dyHat : ι → ℝ} (hM : M.det ≠ 0)
    (hpert : ‖Mhat - M‖ < ‖M⁻¹‖⁻¹) (hExact : M *ᵥ dy = h) (hApprox : Mhat *ᵥ dyHat = h) :
    dyHat ≠ dy ↔ (Mhat - M) *ᵥ dy ≠ 0 := by
  obtain ⟨hMhat_det, hdecomp, -⟩ := newtonStep_sub_eq_zero_residual hM hpert hExact hApprox
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det Mhat⁻¹).mpr (by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hMhat_det)))
  rw [← sub_ne_zero, hdecomp, neg_ne_zero]
  exact ⟨fun h0 hmul ↦ h0 (by rw [hmul, Matrix.mulVec_zero]),
    fun h0 hmul ↦ h0 (hinj (hmul.trans (Matrix.mulVec_zero _).symm))⟩

/-- **Weyl PD preservation threshold (ordered-eigenvalue form)**. -/
theorem posDef_of_norm_sub_lt_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Mhat : Matrix ι ι ℝ} (hM : M.IsHermitian) (hMhat : Mhat.IsHermitian)
    (hpert : ∀ k : Fin (Fintype.card ι), ‖Mhat - M‖ < hM.eigenvalues₀ k) : Mhat.PosDef := by
  refine hMhat.posDef_iff_eigenvalues_pos.mpr fun i ↦ ?_
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hweyl := hM.abs_eigenvalues₀_sub_le_norm hMhat (e.symm i); rw [norm_sub_rev] at hweyl
  have hk := hpert (e.symm i); have hlow := (abs_le.mp hweyl).2
  have heig : hMhat.eigenvalues i = hMhat.eigenvalues₀ (e.symm i) := rfl; linarith

/-- **Weyl PD preservation threshold (`minEigenvalue` form)**. -/
theorem posDef_of_norm_sub_lt_minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M Mhat : Matrix ι ι ℝ} (hM : M.IsHermitian) (hMhat : Mhat.IsHermitian)
    (hpert : ‖Mhat - M‖ < hM.minEigenvalue) : Mhat.PosDef :=
  posDef_of_norm_sub_lt_eigenvalues₀ hM hMhat fun k ↦
    hpert.trans_le (hM.minEigenvalue_le_eigenvalues₀ k)

/-- **Schur-matrix PD preservation under Stage-1 scaling perturbation**: if `sdpSchurMatrix A W` is
PD and the Stage-1 Schur perturbation bound is strictly below `minEigenvalue (sdpSchurMatrix A W)`,
then `sdpSchurMatrix A What` remains PD. -/
theorem posDef_sdpSchurMatrix_of_norm_sub_lt {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype m] [DecidableEq m] (A : ι → Matrix.SymmFrobenius m)
    {W What : Matrix m m ℝ} (hW : W.IsSymm) (hWhat : What.IsSymm)
    (hMpd : (sdpSchurMatrix A W).PosDef)
    (hpert : (Fintype.card m : ℝ) * (∑ i : ι, ‖(A i).toMatrix‖ ^ 2) *
        (‖What‖ + ‖W‖) * ‖What - W‖ < hMpd.isHermitian.minEigenvalue) :
    (sdpSchurMatrix A What).PosDef :=
  posDef_of_norm_sub_lt_minEigenvalue
    (Matrix.isHermitian_iff_isSymm.mpr (sdpSchurMatrix_isSymm A hW))
    (Matrix.isHermitian_iff_isSymm.mpr (sdpSchurMatrix_isSymm A hWhat))
    ((l2_opNorm_sdpSchurMatrix_sub_le A W What).trans_lt hpert)

end Stage1VsStage2

/-! ### 3. Concrete `Fin 2` Stage-1 Perturbation Witness -/

section Witnesses
open Optimization.InteriorPoint

private lemma l2_opNorm_diagonal_finTwo_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖Matrix.diagonal ![a, b]‖ = max a b := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left ha)).mpr fun i ↦ by
    fin_cases i <;> [simp [Real.norm_eq_abs, abs_of_nonneg ha];
      simp [Real.norm_eq_abs, abs_of_nonneg hb]]) (max_le
    (by simpa [Real.norm_eq_abs, abs_of_nonneg ha] using norm_le_pi_norm ![a, b] 0)
    (by simpa [Real.norm_eq_abs, abs_of_nonneg hb] using norm_le_pi_norm ![a, b] 1))

private lemma diag_inv_finTwo {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := Matrix.inv_eq_right_inv <| by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]

private lemma norm_symmSingle_zero_zero_finTwo :
    ‖Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0‖ = 1 := by
  have hsq : ‖Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0‖ ^ 2 = 1 := by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Matrix.SymmFrobenius.toMatrix_symmSingle_self,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp
  nlinarith [norm_nonneg (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0)]

/-- **Concrete `Fin 2` Stage-1 perturbation witness with zero Stage-2 residual (`r = 0`)**:
perturbing `W = diag(1, 10⁻⁴)` by `‖What - W‖ = 2 · 10⁻⁵` produces PD Schur matrices
`M = sdpSchurMatrix A W` and `Mhat = sdpSchurMatrix A What` with `‖Mhat - M‖ < ‖M⁻¹‖⁻¹`, where
solving `Mhat *ᵥ dyHat = h` to **exact zero residual** yields `‖dyHat - dy‖₂ = 11 / 36 > 1 / 4`
against `dy` (`‖dy‖₂ = 1`). -/
theorem stage1_perturbation_zero_residual_witness_finTwo :
    let A : Fin 2 → Matrix.SymmFrobenius (Fin 2) :=
      ![Matrix.SymmFrobenius.symmSingle 0 0, Matrix.SymmFrobenius.symmSingle 1 1]
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (10 : ℝ) ^ (-4 : ℤ)]
    let What : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (6 / 5 : ℝ) * (10 : ℝ) ^ (-4 : ℤ)]
    let M : Matrix (Fin 2) (Fin 2) ℝ := sdpSchurMatrix A W
    let Mhat : Matrix (Fin 2) (Fin 2) ℝ := sdpSchurMatrix A What
    let h : Fin 2 → ℝ := ![0, (10 : ℝ) ^ (-8 : ℤ)]
    let dy : Fin 2 → ℝ := ![0, 1]; let dyHat : Fin 2 → ℝ := ![0, 25 / 36]
    W.PosDef ∧ What.PosDef ∧ LinearIndependent ℝ A ∧ M.PosDef ∧ Mhat.PosDef ∧
      ‖What - W‖ = 2 * (10 : ℝ) ^ (-5 : ℤ) ∧
      ‖Mhat - M‖ = (11 / 25 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ∧ ‖Mhat - M‖ < ‖M⁻¹‖⁻¹ ∧
      M *ᵥ dy = h ∧ Mhat *ᵥ dyHat = h ∧ dyHat ≠ dy ∧
      (1 / 4 : ℝ) < ‖WithLp.toLp 2 (dyHat - dy)‖ ∧ ‖WithLp.toLp 2 dy‖ = 1 := by
  dsimp only
  set A : Fin 2 → Matrix.SymmFrobenius (Fin 2) :=
    ![Matrix.SymmFrobenius.symmSingle 0 0, Matrix.SymmFrobenius.symmSingle 1 1]
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (10 : ℝ) ^ (-4 : ℤ)]
  set What : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (6 / 5 : ℝ) * (10 : ℝ) ^ (-4 : ℤ)]
  set M : Matrix (Fin 2) (Fin 2) ℝ := sdpSchurMatrix A W
  set Mhat : Matrix (Fin 2) (Fin 2) ℝ := sdpSchurMatrix A What
  set h : Fin 2 → ℝ := ![0, (10 : ℝ) ^ (-8 : ℤ)]
  set dy : Fin 2 → ℝ := ![0, 1]; set dyHat : Fin 2 → ℝ := ![0, 25 / 36]
  have hW_pd : W.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hWhat_pd : What.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hA_li : LinearIndependent ℝ A := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h00 := congrArg (fun X : Matrix.SymmFrobenius (Fin 2) ↦ X.toMatrix 0 0) hc
    have h11 := congrArg (fun X : Matrix.SymmFrobenius (Fin 2) ↦ X.toMatrix 1 1) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      map_zero, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply, A] at h00 h11
    norm_num at h00 h11; fin_cases i <;> assumption
  have hM_eq : M = Matrix.diagonal ![1, (10 : ℝ) ^ (-8 : ℤ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, sdpSchurMatrix_apply, A, W, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply]; norm_num
  have hMhat_eq : Mhat = Matrix.diagonal ![1, (36 / 25 : ℝ) * (10 : ℝ) ^ (-8 : ℤ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Mhat, sdpSchurMatrix_apply, A, What, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply]; norm_num
  have hM_norm : ‖Mhat - M‖ = (11 / 25 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) := by
    rw [show Mhat - M = Matrix.diagonal ![0, (11 / 25 : ℝ) * (10 : ℝ) ^ (-8 : ℤ)] from by
      rw [hMhat_eq, hM_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num,
      l2_opNorm_diagonal_finTwo_of_nonneg le_rfl (by norm_num)]; norm_num
  have hMinv_norm : ‖M⁻¹‖ = (10 : ℝ) ^ (8 : ℕ) := by
    rw [hM_eq, diag_inv_finTwo one_ne_zero (by norm_num), show (Matrix.diagonal ![1⁻¹,
      ((10 : ℝ) ^ (-8 : ℤ))⁻¹]) = Matrix.diagonal ![1, (10 : ℝ) ^ (8 : ℕ)] from by
        congr 1; ext i; fin_cases i <;> norm_num,
      l2_opNorm_diagonal_finTwo_of_nonneg zero_le_one (by norm_num)]; norm_num
  refine ⟨hW_pd, hWhat_pd, hA_li, posDef_sdpSchurMatrix hW_pd hA_li,
    posDef_sdpSchurMatrix hWhat_pd hA_li, ?_, hM_norm, by rw [hM_norm, hMinv_norm]; norm_num,
    by rw [hM_eq]; ext i; fin_cases i <;> simp [dy, h, Matrix.mulVec_diagonal],
    by rw [hMhat_eq]; ext i; fin_cases i <;> simp [dyHat, h, Matrix.mulVec_diagonal]; norm_num,
    fun heq ↦ by have h1 := congrFun heq 1; norm_num [dyHat, dy] at h1, ?_,
    by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [dy]⟩
  · rw [show What - W = Matrix.diagonal ![0, 2 * (10 : ℝ) ^ (-5 : ℤ)] from by
      ext i j; fin_cases i <;> fin_cases j <;> simp [W, What]; norm_num,
      l2_opNorm_diagonal_finTwo_of_nonneg le_rfl (by norm_num)]; norm_num
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp only [Fin.isValue, Pi.sub_apply,
      Real.norm_eq_abs, sq_abs]
    rw [show (dyHat 0 - dy 0) ^ 2 + (dyHat 1 - dy 1) ^ 2 = (11 / 36 : ℝ) ^ 2 by
      norm_num [dyHat, dy], Real.sqrt_sq (by norm_num)]; norm_num

end Witnesses

end Papers.arxiv_2610_17261
