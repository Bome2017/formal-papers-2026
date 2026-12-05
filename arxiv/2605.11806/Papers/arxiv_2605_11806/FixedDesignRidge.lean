module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Bing, Chao Wang, "Adaptive Kernel Ridge
   Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality",
   arXiv:2605.11806, https://arxiv.org/abs/2605.11806. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11806.FixedDesign
public import Papers.arxiv_2605_11806.MatrixSpectralTools
public import Papers.arxiv_2605_11806.RidgeEstimators

import Mathlib.Tactic.Positivity

/-!
# Fixed-Design Bounds for Two-Step and Ridge-Regularized AKRR (`arXiv:2605.11806`)

Formalizes the fixed-design comparison with the two-step procedure and the ridge-regularized
fixed-design oracle inequality from Section 4 and Appendices B and C.2 of Bing and Wang
(`arXiv:2605.11806`):

* Appendix B Theorem 6 (`thm_twostep`, `\eqref{risk_bd_two}`) and repaired Lemma 5
  (`lem_var_com`): `twoStep_predRisk_le`, `akrr_var_le_twoStep_var_add_dim`.
* Theorem 4 (`thm_fix_ridge`, `\eqref{bd_pred_rate_fix_ridge}`): `akrrRidge_predRisk_le`
  (without any rank assumption on `X`), the ridge variance comparison
  `akrrRidge_var_sum_le_krr_var_sum` (Section 4, lines 649–650), and the factor-1 trace bound
  `ridge_hat_matrix_sq_trace_le` used in random-design Theorem 5.
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Matrix MeasureTheory ProbabilityTheory RKHS
open scoped BigOperators InnerProductSpace MatrixOrder

section TwoStepAndRidge

private lemma sq_eq_cfc_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    M ^ 2 = cfc (fun t : ℝ ↦ t ^ 2) M := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t) (spectrum ℝ M) :=
    M.finite_real_spectrum.continuousOn _
  calc M ^ 2 = M * M := sq M
    _ = cfc (fun t : ℝ ↦ t) M * cfc (fun t : ℝ ↦ t) M := by
        rw [cfc_id' ℝ M (isHermitian_iff_isSymm.mpr hM).isSelfAdjoint]
    _ = cfc (fun t : ℝ ↦ t * t) M := (cfc_mul _ _ _ hcont hcont).symm
    _ = cfc (fun t : ℝ ↦ t ^ 2) M := cfc_congr fun _ _ ↦ (sq _).symm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H ↥𝒳 ℝ]

/-- **Theorem 6 (`thm_twostep`, `\eqref{risk_bd_two}`)**: Fixed-design oracle inequality for the
naive two-step procedure, highlighting the extra alignment penalty `n⁻¹ ‖P_X f(X)‖^2`. -/
theorem twoStep_predRisk_le {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsZeroMeanVarNoise P ε σ) {X : Fin n → ↥𝒳}
    (hX : Function.Injective (designMatrix X).mulVec) (fStar : ↥𝒳 → ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    predRisk P (fun i _ ↦ X i)
        (fun ω ↦ twoStepPred H X (fun i ↦ fStar (X i) + ε ω i) hlam) fStar ≤
      (⨅ p : EuclideanSpace ℝ (Fin d) × H,
        fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
          (n : ℝ)⁻¹ * ∑ i : Fin n, (projMatrix X *ᵥ (fun j ↦ p.2 (X j))) i ^ 2 +
          lam * ‖p.2‖ ^ 2) +
        ((σ ^ 2) / (n : ℝ)) *
          ((d : ℝ) +
            (projCompMatrix X * kernelMatrix H X ^ 2 *
              (kernelMatrix H X + lam • 1)⁻¹ ^ 2).trace) := by
  let K := kernelMatrix H X
  let Q := projCompMatrix X
  let P_X := projMatrix X
  let M := K * (K + lam • 1)⁻¹
  let A := P_X + M * Q
  let fStarVec : Fin n → ℝ := fun i ↦ fStar (X i)
  let qfStar : Fin n → ℝ := Q *ᵥ fStarVec
  let g0 : H := RKHS.krrEstimator H X qfStar hlam
  let v : Fin n → ℝ := fun i ↦ g0 (X i) - qfStar i
  have hK_psd : K.PosSemidef := kernelMatrix_posSemidef H X
  have hPX_T : P_Xᵀ = P_X := (projMatrix_isSymm X).eq
  have hQ_T : Qᵀ = Q := (projCompMatrix_isSymm X).eq
  have hM_T : Mᵀ = M := (mul_add_smul_inv_isSymm hK_psd hlam).eq
  have hA_eq : ∀ y : Fin n → ℝ,
      (fun i : Fin n ↦ twoStepPred H X y hlam (X i)) = A *ᵥ y := fun y ↦ by
    simpa only [A, P_X, M, K, Q, Matrix.mul_assoc] using twoStepPred_apply_sample H X y hlam
  have hfit_g0 : (fun i : Fin n ↦ g0 (X i)) = M *ᵥ qfStar :=
    krrEstimator_apply_sample_eq_krrFitVec H X qfStar hlam
  have hdet_eq : A *ᵥ fStarVec - fStarVec = v := by
    have hMQ : M *ᵥ qfStar = (M * Q) *ᵥ fStarVec := by rw [Matrix.mulVec_mulVec]
    have hPX_1 : P_X *ᵥ fStarVec - fStarVec = -qfStar := by
      have hQ1 : Q = 1 - P_X := rfl
      simp only [qfStar, hQ1, Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    ext i
    have h1 : g0 (X i) = (M *ᵥ qfStar) i := congrFun hfit_g0 i
    have h2 : (P_X *ᵥ fStarVec) i - fStarVec i = -qfStar i := congrFun hPX_1 i
    change (A *ᵥ fStarVec) i - fStarVec i = g0 (X i) - qfStar i
    rw [show A = P_X + M * Q from rfl, Matrix.add_mulVec, Pi.add_apply, ← hMQ, ← h1]
    linarith
  have hres : ∀ ω : Ω, (fun i : Fin n ↦
      twoStepPred H X (fun j ↦ fStar (X j) + ε ω j) hlam (X i) - fStar (X i)) =
      fun i ↦ v i + (A *ᵥ ε ω) i := fun ω ↦ by
    have hfit := hA_eq (fStarVec + ε ω)
    rw [Matrix.mulVec_add] at hfit
    ext i
    have h1 : twoStepPred H X (fun j ↦ fStar (X j) + ε ω j) hlam (X i) =
        (A *ᵥ fStarVec) i + (A *ᵥ ε ω) i := congrFun hfit i
    have h2 : (A *ᵥ fStarVec) i - fStarVec i = v i := congrFun hdet_eq i
    change twoStepPred H X (fun j ↦ fStar (X j) + ε ω j) hlam (X i) - fStarVec i =
      v i + (A *ᵥ ε ω) i
    rw [h1]
    linarith
  rw [predRisk_const_design_eq_mean_sq P X _ fStar v A ε hres,
    hε.integral_add_mulVec_sq v A]
  have htr : (Aᵀ * A).trace =
      (d : ℝ) + (Q * K ^ 2 * (K + lam • 1)⁻¹ ^ 2).trace := by
    have hAT_A : Aᵀ * A =
        P_X * P_X + P_X * M * Q + Q * M * P_X + Q * M ^ 2 * Q := by
      rw [show Aᵀ = P_X + Q * M by
        rw [Matrix.transpose_add, hPX_T, Matrix.transpose_mul, hQ_T, hM_T]]
      simp only [A, Matrix.add_mul, Matrix.mul_add, sq]
      simp only [Matrix.mul_assoc]
      abel
    have htr1 : (P_X * M * Q).trace = 0 := by
      calc (P_X * M * Q).trace = (Q * (P_X * M)).trace := Matrix.trace_mul_comm _ _
        _ = ((Q * P_X) * M).trace := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [projCompMatrix_mul_projMatrix hX, Matrix.zero_mul, Matrix.trace_zero]
    have htr2 : (Q * M * P_X).trace = 0 := by
      calc (Q * M * P_X).trace = (P_X * (Q * M)).trace := Matrix.trace_mul_comm _ _
        _ = ((P_X * Q) * M).trace := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [projMatrix_mul_projCompMatrix hX, Matrix.zero_mul, Matrix.trace_zero]
    have htr3 : (Q * M ^ 2 * Q).trace = (Q * K ^ 2 * (K + lam • 1)⁻¹ ^ 2).trace := by
      calc (Q * M ^ 2 * Q).trace = (Q * (Q * M ^ 2)).trace := Matrix.trace_mul_comm _ _
        _ = ((Q * Q) * M ^ 2).trace := by simp only [Matrix.mul_assoc]
        _ = (Q * M ^ 2).trace := by rw [projCompMatrix_mul_self hX]
        _ = (Q * (K ^ 2 * (K + lam • 1)⁻¹ ^ 2)).trace := by
            rw [show M ^ 2 = K ^ 2 * (K + lam • 1)⁻¹ ^ 2 from mul_add_smul_inv_sq_eq hK_psd hlam]
        _ = (Q * K ^ 2 * (K + lam • 1)⁻¹ ^ 2).trace := by simp only [Matrix.mul_assoc]
    rw [hAT_A, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, projMatrix_mul_self hX,
      projMatrix_trace hX, htr1, htr2, htr3, add_zero, add_zero]
  have hbias_le : (n : ℝ)⁻¹ * (v ⬝ᵥ v) ≤
      ⨅ p : EuclideanSpace ℝ (Fin d) × H,
        fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
          (n : ℝ)⁻¹ * ∑ i : Fin n, (P_X *ᵥ (fun j ↦ p.2 (X j))) i ^ 2 + lam * ‖p.2‖ ^ 2 := by
    have hv_eq : (n : ℝ)⁻¹ * (v ⬝ᵥ v) = (n : ℝ)⁻¹ * ∑ i : Fin n, (g0 (X i) - qfStar i) ^ 2 := by
      congr 1; simp only [dotProduct, v, sq]
    rw [hv_eq]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, (g0 (X i) - qfStar i) ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (g0 (X i) - qfStar i) ^ 2 + lam * ‖g0‖ ^ 2 :=
          le_add_of_nonneg_right (mul_nonneg hlam.le (sq_nonneg ‖g0‖))
      _ ≤ ⨅ p : EuclideanSpace ℝ (Fin d) × H,
            fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
              (n : ℝ)⁻¹ * ∑ i : Fin n, (P_X *ᵥ (fun j ↦ p.2 (X j))) i ^ 2 + lam * ‖p.2‖ ^ 2 := by
          refine le_ciInf fun p ↦ ?_
          have hobj_g0 : (n : ℝ)⁻¹ * ∑ i : Fin n, (g0 (X i) - qfStar i) ^ 2 + lam * ‖g0‖ ^ 2 ≤
              (n : ℝ)⁻¹ * ∑ i : Fin n, (p.2 (X i) - qfStar i) ^ 2 + lam * ‖p.2‖ ^ 2 := by
            have h1 := (RKHS.isLeast_krrObjective H X qfStar hlam).2 ⟨p.2, rfl⟩
            simpa only [RKHS.krrObjective_def, Real.norm_eq_abs, sq_abs] using h1
          have hsplit_p2 : ∑ i : Fin n, (p.2 (X i) - qfStar i) ^ 2 =
              ∑ i : Fin n, (Q *ᵥ (fun j ↦ p.2 (X j) - fStarVec j)) i ^ 2 +
                ∑ i : Fin n, (P_X *ᵥ (fun j ↦ p.2 (X j))) i ^ 2 := by
            let u := P_X *ᵥ (fun j ↦ p.2 (X j))
            let w := Q *ᵥ (fun j ↦ p.2 (X j) - fStarVec j)
            have hdiff : (fun i : Fin n ↦ p.2 (X i) - qfStar i) = u + w := by
              ext i
              have hPQ : P_X *ᵥ (fun j ↦ p.2 (X j)) + Q *ᵥ (fun j ↦ p.2 (X j)) =
                  fun j ↦ p.2 (X j) := by
                rw [show Q = 1 - P_X from rfl, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
              have hw : w = Q *ᵥ (fun j ↦ p.2 (X j)) - qfStar := by
                dsimp only [w, qfStar]
                rw [show (fun j : Fin n ↦ p.2 (X j) - fStarVec j) =
                  (fun j ↦ p.2 (X j)) - fStarVec from rfl, Matrix.mulVec_sub]
              have hPQ_i := congrFun hPQ i
              have hw_i := congrFun hw i
              simp only [Pi.add_apply, Pi.sub_apply] at hPQ_i hw_i
              change p.2 (X i) - qfStar i = (P_X *ᵥ (fun j ↦ p.2 (X j))) i + w i
              linarith
            have horth : u ⬝ᵥ w = 0 := by
              calc u ⬝ᵥ w
                  = (P_X *ᵥ (fun j ↦ p.2 (X j))) ⬝ᵥ
                      (Q *ᵥ (fun j ↦ p.2 (X j) - fStarVec j)) := rfl
                _ = (Qᵀ *ᵥ (P_X *ᵥ (fun j ↦ p.2 (X j)))) ⬝ᵥ
                      (fun j ↦ p.2 (X j) - fStarVec j) := by
                    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
                _ = ((Q * P_X) *ᵥ (fun j ↦ p.2 (X j))) ⬝ᵥ
                      (fun j ↦ p.2 (X j) - fStarVec j) := by
                    rw [hQ_T, Matrix.mulVec_mulVec]
                _ = 0 := by
                    rw [projCompMatrix_mul_projMatrix hX, Matrix.zero_mulVec]
                    simp
            have hsum : ∑ i : Fin n, (u i + w i) ^ 2 =
                ∑ i : Fin n, u i ^ 2 + ∑ i : Fin n, w i ^ 2 := by
              have hpt : ∀ i : Fin n, (u i + w i) ^ 2 = u i ^ 2 + w i ^ 2 + 2 * (u i * w i) :=
                fun i ↦ by ring
              simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
              have h0 : ∑ i : Fin n, u i * w i = 0 := horth
              rw [h0, mul_zero, add_zero]
            have hfe : ∀ i : Fin n, (p.2 (X i) - qfStar i) ^ 2 = (u i + w i) ^ 2 := fun i ↦ by
              rw [congrFun hdiff i, Pi.add_apply]
            rw [Finset.sum_congr rfl fun i _ ↦ hfe i, hsum, add_comm]
          have hq_le : ∑ i : Fin n, (Q *ᵥ (fun j ↦ p.2 (X j) - fStarVec j)) i ^ 2 ≤
              ∑ i : Fin n,
                (⟪(X i : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 (X i) - fStar (X i)) ^ 2 := by
            have hmin := (dotProduct_projCompMatrix_isMin hX fStarVec (fun j ↦ p.2 (X j))).1 p.1
            have hneg : ∑ i : Fin n, (Q *ᵥ (fun j ↦ fStarVec j - p.2 (X j))) i ^ 2 =
                ∑ i : Fin n, (Q *ᵥ (fun j ↦ p.2 (X j) - fStarVec j)) i ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hid : (fun j : Fin n ↦ fStarVec j - p.2 (X j)) =
                  -(fun j : Fin n ↦ p.2 (X j) - fStarVec j) := by
                ext j; simp
              rw [hid, Matrix.mulVec_neg, Pi.neg_apply, neg_sq]
            have hrhs : ∑ i : Fin n,
                  (fStarVec i - (⟪(X i : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 (X i))) ^ 2 =
                ∑ i : Fin n,
                  (⟪(X i : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 (X i) - fStar (X i)) ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by simp only [fStarVec]; ring
            rw [← hneg, ← hrhs]
            exact hmin
          have hterm_le : (n : ℝ)⁻¹ * ∑ i : Fin n, (p.2 (X i) - qfStar i) ^ 2 + lam * ‖p.2‖ ^ 2 ≤
              fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
                (n : ℝ)⁻¹ * ∑ i : Fin n, (P_X *ᵥ (fun j ↦ p.2 (X j))) i ^ 2 + lam * ‖p.2‖ ^ 2 := by
            rw [hsplit_p2, mul_add, fixedPredRisk_def]
            have hq' := mul_le_mul_of_nonneg_left hq_le (inv_nonneg.mpr (Nat.cast_nonneg n))
            linarith
          exact hobj_g0.trans hterm_le
  rw [htr]
  exact add_le_add hbias_le le_rfl

/-- **Repaired Lemma 5 (`lem_var_com`, l. 1337)**:
`((V * (V + λ I)⁻¹) ^ 2).trace ≤ (Q_X * K ^ 2 * (K + λ I)⁻¹ ^ 2).trace + d`. -/
theorem akrr_var_le_twoStep_var_add_dim {X : Fin n → ↥𝒳}
    (hX : Function.Injective (designMatrix X).mulVec) {lam : ℝ} (hlam : 0 < lam) :
    let K := kernelMatrix H X
    let Q := projCompMatrix X
    let V := Q * K * Q
    ((V * (V + lam • 1)⁻¹) ^ 2).trace ≤ (Q * K ^ 2 * (K + lam • 1)⁻¹ ^ 2).trace + (d : ℝ) := by
  intro K Q V
  have hK_psd : K.PosSemidef := kernelMatrix_posSemidef H X
  have h1 : ((V * (V + lam • 1)⁻¹) ^ 2).trace ≤ ((K * (K + lam • 1)⁻¹) ^ 2).trace := by
    have h := sum_div_add_sq_conj_le (projCompMatrix_posSemidef hX) (projCompMatrix_le_one hX)
      hK_psd hlam
    dsimp only at h
    exact h
  have hM2_le1 : (K * (K + lam • 1)⁻¹) ^ 2 ≤ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [sq]
    exact (posSemidef_mul_self_le (mul_add_smul_inv_posSemidef hK_psd hlam)
      (mul_add_smul_inv_le_one hK_psd hlam)).trans (mul_add_smul_inv_le_one hK_psd hlam)
  have hsplit : ((K * (K + lam • 1)⁻¹) ^ 2).trace =
      (Q * K ^ 2 * (K + lam • 1)⁻¹ ^ 2).trace +
        (projMatrix X * (K * (K + lam • 1)⁻¹) ^ 2).trace := by
    have h1_eq : (1 : Matrix (Fin n) (Fin n) ℝ) = Q + projMatrix X := by
      simp only [Q, projCompMatrix_def]; abel
    have hM2_eq : (K * (K + lam • 1)⁻¹) ^ 2 = K ^ 2 * (K + lam • 1)⁻¹ ^ 2 :=
      mul_add_smul_inv_sq_eq hK_psd hlam
    calc ((K * (K + lam • 1)⁻¹) ^ 2).trace
        = ((Q + projMatrix X) * (K * (K + lam • 1)⁻¹) ^ 2).trace := by
          rw [← h1_eq, Matrix.one_mul]
      _ = (Q * (K * (K + lam • 1)⁻¹) ^ 2).trace +
            (projMatrix X * (K * (K + lam • 1)⁻¹) ^ 2).trace := by
          rw [Matrix.add_mul, Matrix.trace_add]
      _ = (Q * K ^ 2 * (K + lam • 1)⁻¹ ^ 2).trace +
            (projMatrix X * (K * (K + lam • 1)⁻¹) ^ 2).trace := by
          rw [hM2_eq, Matrix.mul_assoc]
  have hP_le : (projMatrix X * (K * (K + lam • 1)⁻¹) ^ 2).trace ≤ (d : ℝ) := by
    calc (projMatrix X * (K * (K + lam • 1)⁻¹) ^ 2).trace
        ≤ (projMatrix X).trace :=
          trace_mul_le_trace_of_posSemidef_le_one (projMatrix_posSemidef hX) hM2_le1
      _ = (d : ℝ) := projMatrix_trace hX
  calc ((V * (V + lam • 1)⁻¹) ^ 2).trace
      ≤ ((K * (K + lam • 1)⁻¹) ^ 2).trace := h1
    _ = (Q * K ^ 2 * (K + lam • 1)⁻¹ ^ 2).trace +
          (projMatrix X * (K * (K + lam • 1)⁻¹) ^ 2).trace := hsplit
    _ ≤ (Q * K ^ 2 * (K + lam • 1)⁻¹ ^ 2).trace + (d : ℝ) := add_le_add le_rfl hP_le

/-- Helper for random-design Theorem 5 (`bd_pred_rate_random_ridge`): using
`0 ≤ P_μ + Q_μ P_{μ,λ} ≤ 1`,
`((P_μ + Q_μ P_{μ,λ})ᵀ * (P_μ + Q_μ P_{μ,λ})).trace ≤ (whSigma * (whSigma + mu • 1)⁻¹).trace +
(Vt * (Vt + lam • 1)⁻¹).trace` without any factor of 2. -/
theorem ridge_hat_matrix_sq_trace_le (hn : 0 < n) (X : Fin n → ↥𝒳) {mu lam : ℝ}
    (hmu : 0 < mu) (hlam : 0 < lam) :
    let K := kernelMatrix H X
    let P := ridgeProjMatrix X mu
    let Q := ridgeCompMatrix X mu
    let P_ml := K * (Q * K + lam • 1)⁻¹ * Q
    let A := P + Q * P_ml
    let whSigma : Matrix (Fin d) (Fin d) ℝ :=
      (n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (designMatrix X)
    let Vt := Q * K * Q
    (Aᵀ * A).trace ≤
      (whSigma * (whSigma + mu • 1)⁻¹).trace + (Vt * (Vt + lam • 1)⁻¹).trace := by
  intro K P Q P_ml A whSigma Vt
  obtain ⟨-, -, -, ⟨-, -, hQP_le_Vt⟩, ⟨hA_nn, hA_le1⟩, -⟩ :=
    ridge_projComp_resolvent_bounds H hn X hmu hlam
  have hA_psd : A.PosSemidef := by
    simpa only [sub_zero] using Matrix.le_iff.mp hA_nn
  have hAT : Aᵀ = A := hA_psd.isHermitian.eq
  have hAA_le : Aᵀ * A ≤ A := by
    rw [hAT]
    exact posSemidef_mul_self_le hA_psd hA_le1
  have hA_tr : A.trace ≤ P.trace + (Vt * (Vt + lam • 1)⁻¹).trace := by
    have hle : A ≤ P + Vt * (Vt + lam • 1)⁻¹ := add_le_add le_rfl hQP_le_Vt
    simpa only [Matrix.trace_add] using trace_le_trace_of_le hle
  have hP_tr := (ridgeProjMatrix_sq_trace_eq hn X hmu).2
  linarith [trace_le_trace_of_le hAA_le]

/-- **Theorem 4 (`thm_fix_ridge`, `\eqref{bd_pred_rate_fix_ridge}`)**: Fixed-design sharp oracle
inequality for Ridge-regularized Adaptive KRR without any rank assumption on `X`. -/
theorem akrrRidge_predRisk_le (hn : 0 < n) {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsZeroMeanVarNoise P ε σ) (X : Fin n → ↥𝒳) (fStar : ↥𝒳 → ℝ) {mu lam : ℝ}
    (hmu : 0 < mu) (hlam : 0 < lam) :
    let whSigma : Matrix (Fin d) (Fin d) ℝ :=
      (n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (designMatrix X)
    let Vt := ridgeCompMatrix X mu * kernelMatrix H X * ridgeCompMatrix X mu
    have hSigma_symm : whSigma.IsSymm :=
      ((gramMatrix_posSemidef (designMatrix X)).smul
        (inv_nonneg.mpr (Nat.cast_nonneg n))).isHermitian.isSymm
    have hVt_symm : Vt.IsSymm :=
      (posSemidef_conj_self (ridgeCompMatrix_posSemidef X hn hmu)
        (kernelMatrix_posSemidef H X)).isHermitian.isSymm
    predRisk P (fun i _ ↦ X i)
        (fun ω ↦ akrrRidgePred H X (fun i ↦ fStar (X i) + ε ω i) mu lam) fStar ≤
      (⨅ p : EuclideanSpace ℝ (Fin d) × H,
        fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
          mu * ‖p.1‖ ^ 2 + lam * ‖p.2‖ ^ 2) +
        ((2 * σ ^ 2) / (n : ℝ)) *
          ((∑ j : Fin d,
              (sortedEig hSigma_symm j / (sortedEig hSigma_symm j + mu)) ^ 2) +
            ∑ i : Fin n, (sortedEig hVt_symm i / (sortedEig hVt_symm i + lam)) ^ 2) := by
  intro whSigma Vt hSigma_symm hVt_symm
  let K := kernelMatrix H X
  let P_m := ridgeProjMatrix X mu
  let Q_m := ridgeCompMatrix X mu
  let P_ml := K * (Q_m * K + lam • 1)⁻¹ * Q_m
  let A := P_m + Q_m * P_ml
  let fStarVec : Fin n → ℝ := fun i ↦ fStar (X i)
  let αLam := akrrRidgeAlpha H X fStarVec mu lam
  let gLam := akrrRidgeG H X fStarVec mu lam
  let v : Fin n → ℝ := fun i ↦ akrrRidgePred H X fStarVec mu lam (X i) - fStarVec i
  have hS_psd : whSigma.PosSemidef :=
    (gramMatrix_posSemidef (designMatrix X)).smul (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hVt_psd : Vt.PosSemidef :=
    posSemidef_conj_self (ridgeCompMatrix_posSemidef X hn hmu) (kernelMatrix_posSemidef H X)
  have hA_eq : ∀ y : Fin n → ℝ,
      (fun i : Fin n ↦ akrrRidgePred H X y mu lam (X i)) = A *ᵥ y := fun y ↦ by
    simpa only [A, P_m, Q_m, P_ml, K, Matrix.mul_assoc] using
      akrrRidgePred_apply_sample H hn X y mu lam
  have hres : ∀ ω : Ω, (fun i : Fin n ↦
      akrrRidgePred H X (fun j ↦ fStar (X j) + ε ω j) mu lam (X i) - fStar (X i)) =
      fun i ↦ v i + (A *ᵥ ε ω) i := fun ω ↦ by
    have hfit := hA_eq (fStarVec + ε ω)
    have hfit0 := hA_eq fStarVec
    rw [Matrix.mulVec_add] at hfit
    ext i
    have hi : akrrRidgePred H X (fun j ↦ fStar (X j) + ε ω j) mu lam (X i) =
        (A *ᵥ fStarVec) i + (A *ᵥ ε ω) i := congrFun hfit i
    have h0 : akrrRidgePred H X fStarVec mu lam (X i) = (A *ᵥ fStarVec) i := congrFun hfit0 i
    change akrrRidgePred H X (fun j ↦ fStar (X j) + ε ω j) mu lam (X i) - fStarVec i =
      (akrrRidgePred H X fStarVec mu lam (X i) - fStarVec i) + (A *ᵥ ε ω) i
    rw [hi, h0]
    ring
  rw [predRisk_const_design_eq_mean_sq P X _ fStar v A ε hres,
    hε.integral_add_mulVec_sq v A]
  obtain ⟨-, -, -, ⟨hQP_nn, -, hQP_le_Vt⟩, -, -⟩ :=
    ridge_projComp_resolvent_bounds H hn X hmu hlam
  have hQP_psd : (Q_m * P_ml).PosSemidef := by
    simpa only [sub_zero] using Matrix.le_iff.mp hQP_nn
  have hQP_T : (Q_m * P_ml)ᵀ = Q_m * P_ml := hQP_psd.isHermitian.eq
  have hP_T : P_mᵀ = P_m := (ridgeProjMatrix_isSymm X mu).eq
  have htr_A : (Aᵀ * A).trace ≤ 2 * (P_m ^ 2).trace + 2 * ((Q_m * P_ml) ^ 2).trace := by
    have h := trace_add_mul_transpose_le P_m (Q_m * P_ml)
    rwa [hP_T, hQP_T, ← sq, ← sq] at h
  have hQP_sq_tr : ((Q_m * P_ml) ^ 2).trace ≤ ((Vt * (Vt + lam • 1)⁻¹) ^ 2).trace := by
    have hQP_eigs := fun i : Fin n ↦ sortedEig_mono_of_le hQP_psd.isHermitian.isSymm
      (mul_add_smul_inv_posSemidef hVt_psd hlam).isHermitian.isSymm hQP_le_Vt i
    have hQP_sq : ((Q_m * P_ml) ^ 2).trace =
        ∑ i : Fin n, sortedEig hQP_psd.isHermitian.isSymm i ^ 2 := by
      rw [sq_eq_cfc_sq hQP_psd.isHermitian.isSymm,
        trace_cfc_eq_sum_sortedEig hQP_psd.isHermitian.isSymm]
    have hVt_sq : ((Vt * (Vt + lam • 1)⁻¹) ^ 2).trace =
        ∑ i : Fin n, sortedEig
          (mul_add_smul_inv_posSemidef hVt_psd hlam).isHermitian.isSymm i ^ 2 := by
      let M := Vt * (Vt + lam • 1)⁻¹
      have hM_psd := mul_add_smul_inv_posSemidef hVt_psd hlam
      rw [sq_eq_cfc_sq hM_psd.isHermitian.isSymm,
        trace_cfc_eq_sum_sortedEig hM_psd.isHermitian.isSymm]
    rw [hQP_sq, hVt_sq]
    exact Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (sortedEig_nonneg hQP_psd i) (hQP_eigs i) 2
  have hP_tr := (ridgeProjMatrix_sq_trace_eq hn X hmu).1
  have htr_le : (Aᵀ * A).trace ≤
      2 * ((∑ j : Fin d,
          (sortedEig hSigma_symm j / (sortedEig hSigma_symm j + mu)) ^ 2) +
        ∑ i : Fin n, (sortedEig hVt_symm i / (sortedEig hVt_symm i + lam)) ^ 2) := by
    rw [← trace_mul_add_smul_inv_sq hS_psd hmu, ← trace_mul_add_smul_inv_sq hVt_psd hlam,
      ← hP_tr]
    linarith
  have hvar_le : ((σ ^ 2) / (n : ℝ)) * (Aᵀ * A).trace ≤
      ((2 * σ ^ 2) / (n : ℝ)) *
        ((∑ j : Fin d,
            (sortedEig hSigma_symm j / (sortedEig hSigma_symm j + mu)) ^ 2) +
          ∑ i : Fin n, (sortedEig hVt_symm i / (sortedEig hVt_symm i + lam)) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left htr_le (by positivity : 0 ≤ (σ ^ 2) / (n : ℝ))
    linarith [show ((σ ^ 2) / (n : ℝ)) *
        (2 * ((∑ j : Fin d,
            (sortedEig hSigma_symm j / (sortedEig hSigma_symm j + mu)) ^ 2) +
          ∑ i : Fin n, (sortedEig hVt_symm i / (sortedEig hVt_symm i + lam)) ^ 2)) =
        ((2 * σ ^ 2) / (n : ℝ)) *
          ((∑ j : Fin d,
              (sortedEig hSigma_symm j / (sortedEig hSigma_symm j + mu)) ^ 2) +
            ∑ i : Fin n, (sortedEig hVt_symm i / (sortedEig hVt_symm i + lam)) ^ 2) from by ring]
  have hbias_eq : (n : ℝ)⁻¹ * (v ⬝ᵥ v) =
      fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), αLam⟫_ℝ + gLam x) fStar := by
    rw [fixedPredRisk_def]
    congr 1
    simp only [dotProduct, v, fStarVec, sq, akrrRidgePred_def, αLam, gLam]
  have hbias_le :
      fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), αLam⟫_ℝ + gLam x) fStar ≤
        ⨅ p : EuclideanSpace ℝ (Fin d) × H,
          fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
            mu * ‖p.1‖ ^ 2 + lam * ‖p.2‖ ^ 2 := by
    calc fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), αLam⟫_ℝ + gLam x) fStar
        ≤ fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), αLam⟫_ℝ + gLam x) fStar +
            mu * ‖αLam‖ ^ 2 + lam * ‖gLam‖ ^ 2 := by
          have hp1 : 0 ≤ mu * ‖αLam‖ ^ 2 := mul_nonneg hmu.le (sq_nonneg _)
          have hp2 : 0 ≤ lam * ‖gLam‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
          linarith
      _ ≤ ⨅ p : EuclideanSpace ℝ (Fin d) × H,
            fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
              mu * ‖p.1‖ ^ 2 + lam * ‖p.2‖ ^ 2 := by
          refine le_ciInf fun p ↦ ?_
          have hobj_eq : ∀ q : EuclideanSpace ℝ (Fin d) × H,
              fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), q.1⟫_ℝ + q.2 x) fStar +
                mu * ‖q.1‖ ^ 2 + lam * ‖q.2‖ ^ 2 =
                akrrRidgeObjective H X fStarVec mu lam q.1 q.2 := fun q ↦ by
            rw [fixedPredRisk_def, akrrRidgeObjective_def]
            congr 1
            congr 1
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hobj_eq (αLam, gLam), hobj_eq p]
          exact isMinOn_akrrRidgeObjective H hn X fStarVec hmu hlam (Set.mem_univ p)
  rw [hbias_eq]
  exact add_le_add hbias_le hvar_le

/-- **Ridge variance comparison (Section 4, lines 649–650)**: without any rank assumption on `X`,
the nonlinear eigenvalue variance sum for `Q_μ K Q_μ` is at most that for `K`. -/
theorem akrrRidge_var_sum_le_krr_var_sum (hn : 0 < n) (X : Fin n → ↥𝒳) {mu lam : ℝ}
    (hmu : 0 < mu) (hlam : 0 < lam) :
    let Vt := ridgeCompMatrix X mu * kernelMatrix H X * ridgeCompMatrix X mu
    have hVt_symm : Vt.IsSymm :=
      (posSemidef_conj_self (ridgeCompMatrix_posSemidef X hn hmu)
        (kernelMatrix_posSemidef H X)).isHermitian.isSymm
    ∑ i : Fin n, (sortedEig hVt_symm i / (sortedEig hVt_symm i + lam)) ^ 2 ≤
      ∑ i : Fin n,
        (sortedEig (kernelMatrix_isSymm H X) i /
          (sortedEig (kernelMatrix_isSymm H X) i + lam)) ^ 2 := by
  intro Vt hVt_symm
  have hVt_psd : Vt.PosSemidef :=
    posSemidef_conj_self (ridgeCompMatrix_posSemidef X hn hmu) (kernelMatrix_posSemidef H X)
  have hle := sum_div_add_sq_conj_le (ridgeCompMatrix_posSemidef X hn hmu)
    (ridgeCompMatrix_le_one X hn hmu) (kernelMatrix_posSemidef H X) hlam
  dsimp only at hle
  rw [trace_mul_add_smul_inv_sq hVt_psd hlam,
    trace_mul_add_smul_inv_sq (kernelMatrix_posSemidef H X) hlam] at hle
  exact hle

end TwoStepAndRidge

end Papers.arxiv_2605_11806
