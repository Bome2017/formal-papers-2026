module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Naepels, Paul Freulon, Victor M.
   Panaretos, "Graphical Modeling from Marginal Information via Optimal Transport",
   arXiv:2610.40070 (v1), https://arxiv.org/abs/2610.40070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40070.MarginalStabilityRegularity

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Spectral Differential Bound and `\lambda_+` Quantity

This module defines the spectral upper bound `lambdaPlus` (`\lambda_+`) and proves the first
spectral operator-norm inequality for the marginal entropic OT differential
(`prop:bound-diff`, Part 1):
`\|d\varphi_{\underline{\Sigma}, \underline{w}}\|_{\mathrm{op}} \le \|C\| \sqrt{\|C^{-1}\| /
\sigma_{\min}^2}`.

## Main declarations

* `lambdaPlus`, `lambdaPlus_def`, `lambdaPlus_le_card_mul`, `lambdaPlus_nonneg`,
  `lambdaPlus_le_div`
* `opNorm_marginalDeriv_le_spectral`: spectral operator norm bound in terms of `\|C\|` and
  `\|C^{-1}\|`.

## Source correspondence

* Section 3.1 (`multimargins_main.tex:335-350`): `prop:bound-diff`, `eq:bound-diff`.
* Appendix A.4 (`appendix.tex:393-437`): `prop:bound-diff`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2610_40070

open Matrix Filter Topology
open scoped RealInnerProductSpace MatrixOrder

public section

/-! ### Spectral Upper Bound `\lambda_+` -/

/-- Spectral upper bound `\lambda_+ = \sigma_{\max}^2 \min\{p, \varepsilon / (\varepsilon -
\delta_{\max}\sigma_{\max}^2)_+\}` (`eq:bound-diff`), guarded to `p \sigma_{\max}^2` when
`\varepsilon \le \delta_{\max}\sigma_{\max}^2`. -/
noncomputable def lambdaPlus (p : ℕ) (δMax σMaxSq ε : ℝ) : ℝ :=
  σMaxSq * if δMax * σMaxSq < ε then min (p : ℝ) (ε / (ε - δMax * σMaxSq)) else (p : ℝ)

lemma lambdaPlus_def (p : ℕ) (δMax σMaxSq ε : ℝ) :
    lambdaPlus p δMax σMaxSq ε =
      σMaxSq * if δMax * σMaxSq < ε then min (p : ℝ) (ε / (ε - δMax * σMaxSq)) else (p : ℝ) := by
  rw [lambdaPlus]

lemma lambdaPlus_le_card_mul {p : ℕ} {δMax σMaxSq ε : ℝ} (hσ : 0 ≤ σMaxSq) :
    lambdaPlus p δMax σMaxSq ε ≤ (p : ℝ) * σMaxSq := by
  rw [lambdaPlus_def, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hσ
  split_ifs <;> [exact min_le_left _ _; exact le_rfl]

lemma lambdaPlus_nonneg {p : ℕ} {δMax σMaxSq ε : ℝ} (hσ : 0 ≤ σMaxSq) (hε : 0 ≤ ε) :
    0 ≤ lambdaPlus p δMax σMaxSq ε := by
  rw [lambdaPlus_def]
  refine mul_nonneg hσ ?_
  split_ifs with h
  · exact le_min (Nat.cast_nonneg p) (div_nonneg hε (sub_pos.mpr h).le)
  · exact Nat.cast_nonneg p

lemma lambdaPlus_le_div {p : ℕ} {δMax σMaxSq ε : ℝ} (hσ : 0 ≤ σMaxSq)
    (h : δMax * σMaxSq < ε) :
    lambdaPlus p δMax σMaxSq ε ≤ σMaxSq * (ε / (ε - δMax * σMaxSq)) := by
  rw [lambdaPlus_def]
  split_ifs
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) hσ

/-! ### Spectral Operator Norm Inequality for `marginalDeriv` -/

section SpectralCore

open scoped Matrix.Norms.L2Operator

private lemma frobNormSq_mul_le {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] (A : Matrix m n ℝ) (X : Matrix n k ℝ) :
    frobNormSq (A * X) ≤ ‖A‖ ^ 2 * frobNormSq X := by
  rw [frobNormSq_apply, frobNormSq_apply, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let xj : EuclideanSpace ℝ n := WithLp.toLp 2 fun r ↦ X r j
  have hmul : ‖A.toEuclideanLin xj‖ ≤ ‖A‖ * ‖xj‖ := Matrix.l2_opNorm_mulVec A xj
  have hsq : ‖A.toEuclideanLin xj‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖xj‖ ^ 2 := by
    have h0 : 0 ≤ ‖A‖ * ‖xj‖ := mul_nonneg (norm_nonneg A) (norm_nonneg xj)
    simpa only [mul_pow] using sq_le_sq' (by linarith [norm_nonneg (A.toEuclideanLin xj)]) hmul
  have hL : (∑ i : m, ((A * X) i j) ^ 2) = ‖A.toEuclideanLin xj‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [xj, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hR : (∑ r : n, (X r j) ^ 2) = ‖xj‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [xj]
  simpa only [hL, hR] using hsq

private lemma frobNormSq_mul_right_le {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq k] (X : Matrix m n ℝ) (B : Matrix n k ℝ) :
    frobNormSq (X * B) ≤ frobNormSq X * ‖B‖ ^ 2 := by
  classical
  rw [← frobNormSq_transpose (X * B), Matrix.transpose_mul]
  have h := frobNormSq_mul_le Bᵀ Xᵀ
  rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose,
    frobNormSq_transpose, mul_comm] at h

private lemma frobNorm_mul_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    (A X B : Matrix n n ℝ) :
    frobNorm (A * X * B) ≤ ‖A‖ * frobNorm X * ‖B‖ := by
  rw [frobNorm_def, frobNorm_def]
  have hsq : frobNormSq (A * X * B) ≤ (‖A‖ * Real.sqrt (frobNormSq X) * ‖B‖) ^ 2 := by
    calc frobNormSq (A * X * B)
        ≤ frobNormSq (A * X) * ‖B‖ ^ 2 := frobNormSq_mul_right_le (A * X) B
      _ ≤ (‖A‖ ^ 2 * frobNormSq X) * ‖B‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (frobNormSq_mul_le A X) (sq_nonneg _)
      _ = (‖A‖ * Real.sqrt (frobNormSq X) * ‖B‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (frobNormSq_nonneg X)]
  exact Real.sqrt_le_iff.mpr
    ⟨mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _), hsq⟩

private lemma l2_opNorm_cfcSqrt_sq {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) :
    ‖CFC.sqrt C‖ ^ 2 = ‖C‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (CFC.sqrt C)ᵀ
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    hC.sqrt_mul_transpose_sqrt, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.l2_opNorm_conjTranspose, ← sq] at h
  exact h.symm

private lemma l2_opNorm_inv_cfcSqrt_sq {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.PosDef) :
    ‖(CFC.sqrt C)⁻¹‖ ^ 2 = ‖C⁻¹‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (CFC.sqrt C)⁻¹
  have hu : IsUnit (CFC.sqrt C).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hC.isStrictlyPositive.isUnit_cfcSqrt C)
  have hut : IsUnit (CFC.sqrt C)ᵀ.det := by simpa [Matrix.det_transpose] using hu
  have hmul : ((CFC.sqrt C)⁻¹)ᴴ * (CFC.sqrt C)⁻¹ = C⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv]
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc C * ((CFC.sqrt C)ᵀ⁻¹ * (CFC.sqrt C)⁻¹)
        = (CFC.sqrt C * (CFC.sqrt C)ᵀ) * ((CFC.sqrt C)ᵀ⁻¹ * (CFC.sqrt C)⁻¹) := by
          rw [hC.posSemidef.sqrt_mul_transpose_sqrt]
      _ = CFC.sqrt C * ((CFC.sqrt C)ᵀ * (CFC.sqrt C)ᵀ⁻¹) * (CFC.sqrt C)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hut, Matrix.mul_one, Matrix.mul_nonsing_inv _ hu]
  rw [hmul, ← sq] at h
  exact h.symm

private lemma posSemidef_trace_mul_nonneg {n : Type*} [Fintype n]
    {P Q : Matrix n n ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace := by
  classical
  have hmul : P * Q = P * (CFC.sqrt Q * (CFC.sqrt Q)ᵀ) := by rw [hQ.sqrt_mul_transpose_sqrt]
  rw [hmul, ← Matrix.mul_assoc, Matrix.trace_mul_comm (P * CFC.sqrt Q) (CFC.sqrt Q)ᵀ,
    ← Matrix.mul_assoc, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (hP.conjTranspose_mul_mul_same (CFC.sqrt Q)).trace_nonneg

private lemma trace_mul_blockDiagAdj {p d : ℕ}
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ)
    (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    (C * blockDiagAdj A).trace = ∑ i : Fin p, (blockDiag C i * A i).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [blockDiag_apply, blockDiagAdj_apply]
  have hrow : ∀ a : Fin d, (∑ j : Fin p, ∑ b : Fin d,
      C (i, a) (j, b) * if j = i then A j b a else 0) =
      ∑ b : Fin d, C (i, a) (i, b) * A i b a := fun a ↦ by
    trans ∑ j : Fin p, if j = i then ∑ b : Fin d, C (i, a) (j, b) * A j b a else 0
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = i <;> simp [hj]
    · simp
  simp_rw [hrow]

private lemma posDef_of_spectralBand {p d : ℕ} {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    {σMinSq σMaxSq : ℝ} (hσMin : 0 < σMinSq) (hS : S ∈ SpectralBandSet p d σMinSq σMaxSq) :
    ∀ i : Fin p, (S i).PosDef := by
  intro i
  obtain ⟨hSymm, hLow, _⟩ := (mem_spectralBandSet_iff.mp hS) i
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun x hx ↦ ?_
  have h0 := hLow.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at h0
  have hxx : 0 < star x ⬝ᵥ x := Matrix.dotProduct_star_self_pos_iff.mpr hx
  rw [star_trivial] at hxx ⊢
  exact lt_of_lt_of_le (mul_pos hσMin hxx) h0

/-- First spectral differential operator norm bound (`prop:bound-diff`):
`\|d\varphi\|_{\mathrm{op}} \leq \|C\| \sqrt{\|C^{-1}\| / \sigma_{\min}^2}` (using the
`L^2`-operator norm on matrices). -/
theorem opNorm_marginalDeriv_le_spectral {p d : ℕ} (w : WeightTuple p d) {S : SymTuple p d}
    {ε σMinSq σMaxSq : ℝ} (hε : 0 < ε) (hσMin : 0 < σMinSq)
    (hS : (fun i ↦ (S i).val) ∈ SpectralBandSet p d σMinSq σMaxSq) :
    let C := (jointSolMap p d ε (S, w)).val
    ‖marginalDeriv w S ε‖ ≤ ‖C‖ * Real.sqrt (‖C⁻¹‖ / σMinSq) := by
  intro C
  have hS_pd : S ∈ SymTuple.posDefDomain p d :=
    mem_posDefDomain_iff.mpr (posDef_of_spectralBand hσMin hS)
  have hC_eq : C = weightedSolution w (fun i ↦ (S i).val) ε := jointSolMap_val w hε hS_pd
  have hC_pd : C.PosDef := hC_eq ▸ weightedSolution_posDef w hε (mem_posDefDomain_iff.mp hS_pd)
  have hC_diag : blockDiag C = fun i ↦ (S i).val :=
    hC_eq ▸ weightedSolution_blockDiag w hε (mem_posDefDomain_iff.mp hS_pd)
  have hsqrt_symm : (CFC.sqrt C).IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian.isSymm
  have hsqrt_sq : CFC.sqrt C * CFC.sqrt C = C :=
    CFC.sqrt_mul_sqrt_self C (Matrix.nonneg_iff_posSemidef.mpr hC_pd.posSemidef)
  have hsqrt_unit : IsUnit (CFC.sqrt C).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hC_pd.isStrictlyPositive.isUnit_cfcSqrt C)
  have hsqrt_norm : ‖CFC.sqrt C‖ ^ 2 = ‖C‖ := l2_opNorm_cfcSqrt_sq hC_pd.posSemidef
  have hsqrt_inv_norm : ‖(CFC.sqrt C)⁻¹‖ ^ 2 = ‖C⁻¹‖ := l2_opNorm_inv_cfcSqrt_sq hC_pd
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg C) (Real.sqrt_nonneg _)) fun H ↦ ?_
  set W := (phiOpEquiv (jointSolMap p d ε (S, w)) hC_pd).symm H
  set M := blockDiagAdj (fun i ↦ (W i).val)
  have hM_symm : M.IsSymm := (isSymm_blockDiagAdj_iff _).mpr fun i ↦ (W i).isSymm
  have hlow_W : σMinSq * ‖W‖ ^ 2 ≤ ‖C⁻¹‖ * ⟪W, phiOp (jointSolMap p d ε (S, w)) W⟫ := by
    have hMM_psd : ∀ i : Fin p, ((W i).val * (W i).val).PosSemidef := fun i ↦ by
      have h1 := Matrix.posSemidef_conjTranspose_mul_self (W i).val
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial, (W i).isSymm.eq] at h1
    have h1 : σMinSq * ‖W‖ ^ 2 ≤ (C * (M * M)).trace := by
      rw [SymTuple.norm_eq_tupleFrobNorm, tupleFrobNorm_sq, tupleFrobNormSq_def, tupleFrobInner_def,
        Finset.mul_sum, blockDiagAdj_mul_blockDiagAdj, trace_mul_blockDiagAdj, hC_diag]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsub := posSemidef_trace_mul_nonneg ((mem_spectralBandSet_iff.mp hS) i).2.1 (hMM_psd i)
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, sub_nonneg] at hsub
      simpa only [frobInner_def, (W i).isSymm.eq] using hsub
    have h2 : (C * (M * M)).trace = frobNormSq (M * CFC.sqrt C) := by
      rw [frobNormSq_def, frobInner_def, Matrix.transpose_mul, hsqrt_symm.eq, hM_symm.eq]
      calc (C * (M * M)).trace
          = (C * M * M).trace := by rw [Matrix.mul_assoc]
        _ = (M * (C * M)).trace := Matrix.trace_mul_comm (C * M) M
        _ = (M * (CFC.sqrt C * CFC.sqrt C * M)).trace := by rw [hsqrt_sq]
        _ = (M * CFC.sqrt C * (CFC.sqrt C * M)).trace := by simp only [Matrix.mul_assoc]
    have h3 : frobNormSq (M * CFC.sqrt C) ≤
        ‖C⁻¹‖ * frobNormSq (CFC.sqrt C * M * CFC.sqrt C) := by
      have heq : M * CFC.sqrt C = (CFC.sqrt C)⁻¹ * (CFC.sqrt C * M * CFC.sqrt C) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (CFC.sqrt C)⁻¹ (CFC.sqrt C) _,
          Matrix.nonsing_inv_mul _ hsqrt_unit, Matrix.one_mul]
      rw [heq, ← hsqrt_inv_norm]
      exact frobNormSq_mul_le _ _
    have h4 : frobNormSq (CFC.sqrt C * M * CFC.sqrt C) =
        ⟪W, phiOp (jointSolMap p d ε (S, w)) W⟫ :=
      (inner_phiOp_eq hC_pd.posSemidef W).symm
    exact h1.trans (h2.symm ▸ h3.trans_eq (by rw [h4]))
  have hphi_W : phiOp (jointSolMap p d ε (S, w)) W = H := phiOp_phiOpEquiv_symm _ hC_pd H
  have hW_bound : ‖W‖ ≤ (‖C⁻¹‖ / σMinSq) * ‖H‖ := by
    rw [hphi_W] at hlow_W
    have hcs : σMinSq * ‖W‖ ^ 2 ≤ ‖C⁻¹‖ * (‖W‖ * ‖H‖) :=
      hlow_W.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm W H) (norm_nonneg _))
    rcases eq_or_lt_of_le (norm_nonneg W) with hW0 | hWpos
    · rw [← hW0]; exact mul_nonneg (div_nonneg (norm_nonneg _) hσMin.le) (norm_nonneg _)
    · have hW1 : σMinSq * ‖W‖ ≤ ‖C⁻¹‖ * ‖H‖ := by nlinarith
      calc ‖W‖ = (σMinSq * ‖W‖) / σMinSq := by field_simp [hσMin.ne']
        _ ≤ (‖C⁻¹‖ * ‖H‖) / σMinSq := div_le_div_of_nonneg_right hW1 hσMin.le
        _ = (‖C⁻¹‖ / σMinSq) * ‖H‖ := by ring
  have hmid : frobNorm (CFC.sqrt C * M * CFC.sqrt C) ≤ Real.sqrt (‖C⁻¹‖ / σMinSq) * ‖H‖ := by
    rw [frobNorm_def, inner_phiOp_eq hC_pd.posSemidef W |>.symm, hphi_W]
    have hsq : ⟪W, H⟫ ≤ (Real.sqrt (‖C⁻¹‖ / σMinSq) * ‖H‖) ^ 2 := by
      calc ⟪W, H⟫ ≤ ‖W‖ * ‖H‖ := real_inner_le_norm W H
        _ ≤ ((‖C⁻¹‖ / σMinSq) * ‖H‖) * ‖H‖ := mul_le_mul_of_nonneg_right hW_bound (norm_nonneg _)
        _ = (Real.sqrt (‖C⁻¹‖ / σMinSq) * ‖H‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) hσMin.le)]; ring
    exact Real.sqrt_le_iff.mpr
      ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), hsq⟩
  have hdφ : (marginalDeriv w S ε H).val =
      CFC.sqrt C * (CFC.sqrt C * M * CFC.sqrt C) * CFC.sqrt C := by
    rw [marginalDeriv_apply_val w hε hS_pd H]
    calc C * M * C = (CFC.sqrt C * CFC.sqrt C) * M * (CFC.sqrt C * CFC.sqrt C) := by
          rw [hsqrt_sq]
      _ = CFC.sqrt C * (CFC.sqrt C * M * CFC.sqrt C) * CFC.sqrt C := by
          simp only [Matrix.mul_assoc]
  rw [symMat_norm_eq_frobNorm, hdφ]
  calc frobNorm (CFC.sqrt C * (CFC.sqrt C * M * CFC.sqrt C) * CFC.sqrt C)
      ≤ ‖CFC.sqrt C‖ * frobNorm (CFC.sqrt C * M * CFC.sqrt C) * ‖CFC.sqrt C‖ :=
        frobNorm_mul_mul_le _ _ _
    _ = ‖C‖ * frobNorm (CFC.sqrt C * M * CFC.sqrt C) := by
        rw [← hsqrt_norm, sq]; ring
    _ ≤ ‖C‖ * (Real.sqrt (‖C⁻¹‖ / σMinSq) * ‖H‖) :=
        mul_le_mul_of_nonneg_left hmid (norm_nonneg _)
    _ = (‖C‖ * Real.sqrt (‖C⁻¹‖ / σMinSq)) * ‖H‖ := by ring

end SpectralCore

end

end Papers.arxiv_2610_40070
