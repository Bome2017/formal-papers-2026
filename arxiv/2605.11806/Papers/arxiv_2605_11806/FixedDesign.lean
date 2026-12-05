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

public import Papers.arxiv_2605_11806.MatrixSpectralTools
public import Papers.arxiv_2605_11806.RidgeEstimators

import Mathlib.Tactic.Positivity

/-!
# Fixed-Design Sharp Oracle Inequalities (`arXiv:2605.11806`)

Formalizes the fixed-design sharp oracle inequalities and remarks of Bing and Wang
(`arXiv:2605.11806`, Section 3.1 and Appendices A.1–A.2):

* Theorem 1 (`thm_krr_fix`, `\eqref{rate_krr_fix}`): `krr_predRisk_le`.
* Theorem 2 (`thm_fix`, `\eqref{bd_pred_rate_fix}`): `akrr_predRisk_le`.
* Variance and bias comparisons (`\eqref{var_comp}`, `\eqref{eq_bd_illu}`):
  `akrr_var_sum_le_krr_var_sum`, `iInf_akrr_approx_bias_le_krr`,
  `akrr_fixed_bound_le_krr_fixed_bound`.
* Remarks 2 and 3 (`rem_comp_ols`, `rem_lambda`): `akrr_predRisk_linear_le`,
  `iInf_akrr_approx_bias_le_shift`.

Fixed-design results for the two-step and ridge-regularized variants live in
`Papers.arxiv_2605_11806.FixedDesignRidge`.
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Matrix MeasureTheory ProbabilityTheory RKHS
open scoped BigOperators InnerProductSpace MatrixOrder

section Helpers

theorem predRisk_const_design_eq_mean_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (X : Fin n → ↥𝒳) (f : Ω → ↥𝒳 → ℝ) (fStar : ↥𝒳 → ℝ) (v : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (ε : Ω → Fin n → ℝ)
    (hres : ∀ ω, (fun i : Fin n ↦ f ω (X i) - fStar (X i)) = fun i ↦ v i + (A *ᵥ ε ω) i) :
    predRisk P (fun i _ ↦ X i) f fStar =
      (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, (v k + (A *ᵥ ε ω) k) ^ 2 ∂P := by
  rw [predRisk_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  ext ω
  exact congrArg (· ^ 2) (congrFun (hres ω) k)

private lemma bddBelow_akrr_approx_bias {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (H : Type*) [NormedAddCommGroup H] [FunLike H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (fStar : ↥𝒳 → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    BddBelow (Set.range fun p : EuclideanSpace ℝ (Fin d) × H ↦
      fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
        lam * ‖p.2‖ ^ 2) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact add_nonneg (fixedPredRisk_nonneg _ _ _) (mul_nonneg hlam.le (sq_nonneg _))

end Helpers

section BiasComparisons

variable {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
variable (H : Type*) [NormedAddCommGroup H] [FunLike H ↥𝒳 ℝ]

/-- **Approximation-bias comparison (`\eqref{eq_bd_illu}`)**: the joint infimum over `(α, f)` is
at most the pure RKHS infimum over `f`. -/
theorem iInf_akrr_approx_bias_le_krr (X : Fin n → ↥𝒳) (fStar : ↥𝒳 → ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    (⨅ p : EuclideanSpace ℝ (Fin d) × H,
        fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
          lam * ‖p.2‖ ^ 2) ≤
      ⨅ f : H, fixedPredRisk X f fStar + lam * ‖f‖ ^ 2 := by
  have hbdd := bddBelow_akrr_approx_bias H X fStar hlam
  refine le_ciInf fun f ↦ ?_
  calc (⨅ p : EuclideanSpace ℝ (Fin d) × H,
          fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
            lam * ‖p.2‖ ^ 2)
      ≤ fixedPredRisk X
          (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d))⟫_ℝ + f x)
          fStar + lam * ‖f‖ ^ 2 := ciInf_le hbdd (0, f)
    _ = fixedPredRisk X f fStar + lam * ‖f‖ ^ 2 := by simp

/-- **Remark 3 (`rem_lambda`)**: For any linear shift `α : EuclideanSpace ℝ (Fin d)`, the joint
oracle infimum is bounded by the pure-RKHS oracle infimum on `fStar - ⟪·, α⟫_ℝ`. -/
theorem iInf_akrr_approx_bias_le_shift (X : Fin n → ↥𝒳) (fStar : ↥𝒳 → ℝ)
    (α : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    (⨅ p : EuclideanSpace ℝ (Fin d) × H,
        fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
          lam * ‖p.2‖ ^ 2) ≤
      ⨅ f : H,
        fixedPredRisk X f (fun x ↦ fStar x - ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ) +
          lam * ‖f‖ ^ 2 := by
  have hbdd := bddBelow_akrr_approx_bias H X fStar hlam
  refine le_ciInf fun f ↦ ?_
  calc (⨅ p : EuclideanSpace ℝ (Fin d) × H,
          fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
            lam * ‖p.2‖ ^ 2)
      ≤ fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ + f x) fStar +
          lam * ‖f‖ ^ 2 := ciInf_le hbdd (α, f)
    _ = fixedPredRisk X f (fun x ↦ fStar x - ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ) +
          lam * ‖f‖ ^ 2 := by
        congr 1
        rw [fixedPredRisk_def, fixedPredRisk_def]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by ring

end BiasComparisons

section StandardKRRAndJointAKRR

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H ↥𝒳 ℝ]

/-- **Theorem 1 (`thm_krr_fix`, `\eqref{rate_krr_fix}`)**: Fixed-design sharp oracle inequality for
standard KRR. -/
theorem krr_predRisk_le {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsZeroMeanVarNoise P ε σ) (X : Fin n → ↥𝒳) (fStar : ↥𝒳 → ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    predRisk P (fun i _ ↦ X i)
        (fun ω ↦ RKHS.krrEstimator H X (fun i ↦ fStar (X i) + ε ω i) hlam) fStar ≤
      (⨅ f : H, fixedPredRisk X f fStar + lam * ‖f‖ ^ 2) +
        ((σ ^ 2) / (n : ℝ)) *
          ∑ i : Fin n,
            (sortedEig (kernelMatrix_isSymm H X) i /
              (sortedEig (kernelMatrix_isSymm H X) i + lam)) ^ 2 := by
  let K := kernelMatrix H X
  have hK_psd : K.PosSemidef := kernelMatrix_posSemidef H X
  let fStarVec : Fin n → ℝ := fun i ↦ fStar (X i)
  let A : Matrix (Fin n) (Fin n) ℝ := K * (K + lam • 1)⁻¹
  let fLam : H := RKHS.krrEstimator H X fStarVec hlam
  let v : Fin n → ℝ := fun i ↦ fLam (X i) - fStarVec i
  have hfit_fLam : (fun i : Fin n ↦ fLam (X i)) = A *ᵥ fStarVec :=
    krrEstimator_apply_sample_eq_krrFitVec H X fStarVec hlam
  have hres : ∀ ω : Ω, (fun i : Fin n ↦
      RKHS.krrEstimator H X (fun j ↦ fStar (X j) + ε ω j) hlam (X i) - fStar (X i)) =
      fun i ↦ v i + (A *ᵥ ε ω) i := fun ω ↦ by
    have hfit := krrEstimator_apply_sample_eq_krrFitVec H X (fStarVec + ε ω) hlam
    rw [krrFitVec_def, Matrix.mulVec_add] at hfit
    ext i
    have hi : RKHS.krrEstimator H X (fun j ↦ fStar (X j) + ε ω j) hlam (X i) =
        (A *ᵥ fStarVec) i + (A *ᵥ ε ω) i := congrFun hfit i
    have hli : fLam (X i) = (A *ᵥ fStarVec) i := congrFun hfit_fLam i
    change RKHS.krrEstimator H X (fun j ↦ fStar (X j) + ε ω j) hlam (X i) - fStarVec i =
      (fLam (X i) - fStarVec i) + (A *ᵥ ε ω) i
    rw [hi, hli]
    ring
  rw [predRisk_const_design_eq_mean_sq P X _ fStar v A ε hres,
    hε.integral_add_mulVec_sq v A]
  have hAT : Aᵀ = A := (mul_add_smul_inv_isSymm hK_psd hlam).eq
  have htr : (Aᵀ * A).trace =
      ∑ i : Fin n,
        (sortedEig (kernelMatrix_isSymm H X) i /
          (sortedEig (kernelMatrix_isSymm H X) i + lam)) ^ 2 := by
    rw [hAT, ← sq]
    exact trace_mul_add_smul_inv_sq hK_psd hlam
  have hbias_eq : (n : ℝ)⁻¹ * (v ⬝ᵥ v) = fixedPredRisk X fLam fStar := by
    rw [fixedPredRisk_def]
    congr 1
    simp only [dotProduct, v, fStarVec, sq]
  have hbias_le : fixedPredRisk X fLam fStar ≤
      ⨅ f : H, fixedPredRisk X f fStar + lam * ‖f‖ ^ 2 := by
    calc fixedPredRisk X fLam fStar
        ≤ fixedPredRisk X fLam fStar + lam * ‖fLam‖ ^ 2 :=
          le_add_of_nonneg_right (mul_nonneg hlam.le (sq_nonneg _))
      _ ≤ ⨅ f : H, fixedPredRisk X f fStar + lam * ‖f‖ ^ 2 := by
          refine le_ciInf fun f ↦ ?_
          have hobj_eq : ∀ g : H, fixedPredRisk X g fStar + lam * ‖g‖ ^ 2 =
              RKHS.krrObjective H X fStarVec lam g := fun g ↦ by
            rw [fixedPredRisk_def, RKHS.krrObjective_def]
            congr 1
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
          rw [hobj_eq fLam, hobj_eq f]
          exact (RKHS.isLeast_krrObjective H X fStarVec hlam).2 ⟨f, rfl⟩
  rw [htr, hbias_eq]
  exact add_le_add hbias_le le_rfl

/-- **Theorem 2 (`thm_fix`, `\eqref{bd_pred_rate_fix}`)**: Fixed-design sharp oracle inequality for
the Joint Adaptive KRR predictor under full-rank design `X`. -/
theorem akrr_predRisk_le (hn : 0 < n) {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsZeroMeanVarNoise P ε σ) {X : Fin n → ↥𝒳}
    (hX : Function.Injective (designMatrix X).mulVec) (fStar : ↥𝒳 → ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    let V := projCompMatrix X * kernelMatrix H X * projCompMatrix X
    have hV_symm : V.IsSymm :=
      (posSemidef_conj_self (projCompMatrix_posSemidef hX)
        (kernelMatrix_posSemidef H X)).isHermitian.isSymm
    predRisk P (fun i _ ↦ X i)
        (fun ω ↦ akrrPred H X (fun i ↦ fStar (X i) + ε ω i) lam) fStar ≤
      (⨅ p : EuclideanSpace ℝ (Fin d) × H,
        fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
          lam * ‖p.2‖ ^ 2) +
        ((σ ^ 2) / (n : ℝ)) *
          ((d : ℝ) + ∑ i : Fin n, (sortedEig hV_symm i / (sortedEig hV_symm i + lam)) ^ 2) := by
  intro V hV_symm
  let K := kernelMatrix H X
  let Q := projCompMatrix X
  let P_X := projMatrix X
  let P_lam := K * (Q * K + lam • 1)⁻¹ * Q
  let A := P_X + Q * P_lam
  let fStarVec : Fin n → ℝ := fun i ↦ fStar (X i)
  let αLam := akrrAlpha H X fStarVec lam
  let gLam := akrrG H X fStarVec lam
  let v : Fin n → ℝ := fun i ↦ akrrPred H X fStarVec lam (X i) - fStarVec i
  have hV_psd : V.PosSemidef :=
    posSemidef_conj_self (projCompMatrix_posSemidef hX) (kernelMatrix_posSemidef H X)
  have hA_eq : ∀ y : Fin n → ℝ, (fun i : Fin n ↦ akrrPred H X y lam (X i)) = A *ᵥ y := fun y ↦ by
    simpa only [A, P_X, Q, P_lam, K, Matrix.mul_assoc] using akrrPred_apply_sample H hn X y lam
  have hres : ∀ ω : Ω, (fun i : Fin n ↦
      akrrPred H X (fun j ↦ fStar (X j) + ε ω j) lam (X i) - fStar (X i)) =
      fun i ↦ v i + (A *ᵥ ε ω) i := fun ω ↦ by
    have hfit := hA_eq (fStarVec + ε ω)
    have hfit0 := hA_eq fStarVec
    rw [Matrix.mulVec_add] at hfit
    ext i
    have hi : akrrPred H X (fun j ↦ fStar (X j) + ε ω j) lam (X i) =
        (A *ᵥ fStarVec) i + (A *ᵥ ε ω) i := congrFun hfit i
    have h0 : akrrPred H X fStarVec lam (X i) = (A *ᵥ fStarVec) i := congrFun hfit0 i
    change akrrPred H X (fun j ↦ fStar (X j) + ε ω j) lam (X i) - fStarVec i =
      (akrrPred H X fStarVec lam (X i) - fStarVec i) + (A *ᵥ ε ω) i
    rw [hi, h0]
    ring
  rw [predRisk_const_design_eq_mean_sq P X _ fStar v A ε hres,
    hε.integral_add_mulVec_sq v A]
  obtain ⟨-, hQP_eq, -, -⟩ := ols_projComp_resolvent_identities H hX hlam
  have hQP_V : Q * P_lam = V * (V + lam • 1)⁻¹ := hQP_eq
  have hQP_symm : (Q * P_lam).IsSymm := by
    rw [hQP_V]
    exact mul_add_smul_inv_isSymm hV_psd hlam
  have hPX_QP : P_X * (Q * P_lam) = 0 := by
    rw [← Matrix.mul_assoc, projMatrix_mul_projCompMatrix hX, Matrix.zero_mul]
  have hQP_PX : (Q * P_lam) * P_X = 0 := by
    have hT := congrArg Matrix.transpose hPX_QP
    rwa [Matrix.transpose_mul, Matrix.transpose_zero, hQP_symm.eq,
      (projMatrix_isSymm X).eq] at hT
  have hAT : Aᵀ = A := by
    rw [Matrix.IsSymm] at hQP_symm
    change (P_X + Q * P_lam)ᵀ = P_X + Q * P_lam
    rw [Matrix.transpose_add, (projMatrix_isSymm X).eq, hQP_symm]
  have hAA : Aᵀ * A = P_X + (V * (V + lam • 1)⁻¹) ^ 2 := by
    rw [hAT]
    calc (P_X + Q * P_lam) * (P_X + Q * P_lam)
        = P_X * P_X + P_X * (Q * P_lam) + (Q * P_lam) * P_X + (Q * P_lam) * (Q * P_lam) := by
          simp only [Matrix.mul_add, Matrix.add_mul]
          abel
      _ = P_X + 0 + 0 + (V * (V + lam • 1)⁻¹) ^ 2 := by
          rw [projMatrix_mul_self hX, hPX_QP, hQP_PX, hQP_V, sq]
      _ = P_X + (V * (V + lam • 1)⁻¹) ^ 2 := by abel
  have htr : (Aᵀ * A).trace =
      (d : ℝ) + ∑ i : Fin n, (sortedEig hV_symm i / (sortedEig hV_symm i + lam)) ^ 2 := by
    rw [hAA, Matrix.trace_add, projMatrix_trace hX, trace_mul_add_smul_inv_sq hV_psd hlam]
  have hbias_eq : (n : ℝ)⁻¹ * (v ⬝ᵥ v) =
      fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), αLam⟫_ℝ + gLam x) fStar := by
    rw [fixedPredRisk_def]
    congr 1
    simp only [dotProduct, v, fStarVec, sq, akrrPred_def, αLam, gLam]
  have hbias_le :
      fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), αLam⟫_ℝ + gLam x) fStar ≤
        ⨅ p : EuclideanSpace ℝ (Fin d) × H,
          fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
            lam * ‖p.2‖ ^ 2 := by
    calc fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), αLam⟫_ℝ + gLam x) fStar
        ≤ fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), αLam⟫_ℝ + gLam x) fStar +
            lam * ‖gLam‖ ^ 2 :=
          le_add_of_nonneg_right (mul_nonneg hlam.le (sq_nonneg _))
      _ ≤ ⨅ p : EuclideanSpace ℝ (Fin d) × H,
            fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
              lam * ‖p.2‖ ^ 2 := by
          refine le_ciInf fun p ↦ ?_
          have hobj_eq : ∀ q : EuclideanSpace ℝ (Fin d) × H,
              fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), q.1⟫_ℝ + q.2 x) fStar +
                lam * ‖q.2‖ ^ 2 = akrrObjective H X fStarVec lam q.1 q.2 := fun q ↦ by
            rw [fixedPredRisk_def, akrrObjective_def]
            congr 1
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hobj_eq (αLam, gLam), hobj_eq p]
          exact isMinOn_akrrObjective H hn hX fStarVec hlam (Set.mem_univ p)
  rw [htr, hbias_eq]
  exact add_le_add hbias_le le_rfl

/-- **Variance comparison (`\eqref{var_comp}`)**: under full-rank design `X`, the nonlinear
eigenvalue variance sum for `Q_X K Q_X` is at most that for `K`. -/
theorem akrr_var_sum_le_krr_var_sum {X : Fin n → ↥𝒳}
    (hX : Function.Injective (designMatrix X).mulVec) {lam : ℝ} (hlam : 0 < lam) :
    let V := projCompMatrix X * kernelMatrix H X * projCompMatrix X
    have hV_symm : V.IsSymm :=
      (posSemidef_conj_self (projCompMatrix_posSemidef hX)
        (kernelMatrix_posSemidef H X)).isHermitian.isSymm
    ∑ i : Fin n, (sortedEig hV_symm i / (sortedEig hV_symm i + lam)) ^ 2 ≤
      ∑ i : Fin n,
        (sortedEig (kernelMatrix_isSymm H X) i /
          (sortedEig (kernelMatrix_isSymm H X) i + lam)) ^ 2 := by
  intro V hV_symm
  have hV_psd : V.PosSemidef :=
    posSemidef_conj_self (projCompMatrix_posSemidef hX) (kernelMatrix_posSemidef H X)
  have hle := sum_div_add_sq_conj_le (projCompMatrix_posSemidef hX) (projCompMatrix_le_one hX)
    (kernelMatrix_posSemidef H X) hlam
  dsimp only at hle
  rw [trace_mul_add_smul_inv_sq hV_psd hlam,
    trace_mul_add_smul_inv_sq (kernelMatrix_posSemidef H X) hlam] at hle
  exact hle

/-- Combined comparison between the AKRR and standard KRR fixed-design oracle upper bounds. -/
theorem akrr_fixed_bound_le_krr_fixed_bound {X : Fin n → ↥𝒳}
    (hX : Function.Injective (designMatrix X).mulVec) (fStar : ↥𝒳 → ℝ) {σ lam : ℝ}
    (hlam : 0 < lam) :
    let V := projCompMatrix X * kernelMatrix H X * projCompMatrix X
    have hV_symm : V.IsSymm :=
      (posSemidef_conj_self (projCompMatrix_posSemidef hX)
        (kernelMatrix_posSemidef H X)).isHermitian.isSymm
    (⨅ p : EuclideanSpace ℝ (Fin d) × H,
        fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
          lam * ‖p.2‖ ^ 2) +
        ((σ ^ 2) / (n : ℝ)) *
          ((d : ℝ) + ∑ i : Fin n, (sortedEig hV_symm i / (sortedEig hV_symm i + lam)) ^ 2) ≤
      (⨅ f : H, fixedPredRisk X f fStar + lam * ‖f‖ ^ 2) +
        ((σ ^ 2) / (n : ℝ)) *
          ∑ i : Fin n,
            (sortedEig (kernelMatrix_isSymm H X) i /
              (sortedEig (kernelMatrix_isSymm H X) i + lam)) ^ 2 +
        (σ ^ 2) * (d : ℝ) / (n : ℝ) := by
  intro V hV_symm
  have hbias := iInf_akrr_approx_bias_le_krr H X fStar hlam
  have hvar := akrr_var_sum_le_krr_var_sum H hX hlam
  dsimp only at hvar
  have hcoef : 0 ≤ (σ ^ 2) / (n : ℝ) := by positivity
  have hvar' := mul_le_mul_of_nonneg_left hvar hcoef
  calc (⨅ p : EuclideanSpace ℝ (Fin d) × H,
          fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
            lam * ‖p.2‖ ^ 2) +
        ((σ ^ 2) / (n : ℝ)) *
          ((d : ℝ) + ∑ i : Fin n, (sortedEig hV_symm i / (sortedEig hV_symm i + lam)) ^ 2)
      = (⨅ p : EuclideanSpace ℝ (Fin d) × H,
            fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
              lam * ‖p.2‖ ^ 2) +
          ((σ ^ 2) / (n : ℝ)) *
            ∑ i : Fin n, (sortedEig hV_symm i / (sortedEig hV_symm i + lam)) ^ 2 +
          (σ ^ 2) * (d : ℝ) / (n : ℝ) := by ring
    _ ≤ (⨅ f : H, fixedPredRisk X f fStar + lam * ‖f‖ ^ 2) +
          ((σ ^ 2) / (n : ℝ)) *
            ∑ i : Fin n,
              (sortedEig (kernelMatrix_isSymm H X) i /
                (sortedEig (kernelMatrix_isSymm H X) i + lam)) ^ 2 +
          (σ ^ 2) * (d : ℝ) / (n : ℝ) :=
        add_le_add (add_le_add hbias hvar') le_rfl

/-- **Remark 2 (`rem_comp_ols`)**: Under an exact linear ground truth `fStar x = ⟪x.1, αStar⟫_ℝ`,
the approximation and bias terms vanish and AKRR recovers the OLS rate `σ ^ 2 * d / n` plus
`O(σ ^ 2 * ∑ ν_i^2 / (n * λ^2))`. -/
theorem akrr_predRisk_linear_le (hn : 0 < n) {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsZeroMeanVarNoise P ε σ) {X : Fin n → ↥𝒳}
    (hX : Function.Injective (designMatrix X).mulVec) (fStar : ↥𝒳 → ℝ)
    (αStar : EuclideanSpace ℝ (Fin d))
    (hlin : ∀ x : ↥𝒳, fStar x = ⟪(x : EuclideanSpace ℝ (Fin d)), αStar⟫_ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    let V := projCompMatrix X * kernelMatrix H X * projCompMatrix X
    have hV_symm : V.IsSymm :=
      (posSemidef_conj_self (projCompMatrix_posSemidef hX)
        (kernelMatrix_posSemidef H X)).isHermitian.isSymm
    predRisk P (fun i _ ↦ X i)
        (fun ω ↦ akrrPred H X (fun i ↦ fStar (X i) + ε ω i) lam) fStar ≤
      (σ ^ 2) * (d : ℝ) / (n : ℝ) +
        ((σ ^ 2) / ((n : ℝ) * lam ^ 2)) * ∑ i : Fin n, sortedEig hV_symm i ^ 2 := by
  intro V hV_symm
  have hfix := akrr_predRisk_le H hn hε hX fStar hlam
  have hbdd := bddBelow_akrr_approx_bias H X fStar hlam
  have hbias0 : (⨅ p : EuclideanSpace ℝ (Fin d) × H,
      fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
        lam * ‖p.2‖ ^ 2) ≤ 0 := by
    calc (⨅ p : EuclideanSpace ℝ (Fin d) × H,
          fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
            lam * ‖p.2‖ ^ 2)
        ≤ fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), αStar⟫_ℝ + (0 : H) x) fStar +
            lam * ‖(0 : H)‖ ^ 2 := ciInf_le hbdd (αStar, 0)
      _ = 0 := by
          have hz : fixedPredRisk X
              (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), αStar⟫_ℝ + (0 : H) x) fStar = 0 := by
            rw [fixedPredRisk_def]
            have h0 : ∀ i : Fin n, (0 : H) (X i) = 0 :=
              fun i ↦ by rw [← RKHS.eval_apply, map_zero]
            simp [hlin, h0]
          rw [hz]
          simp
  have hsum_le : ∑ i : Fin n, (sortedEig hV_symm i / (sortedEig hV_symm i + lam)) ^ 2 ≤
      (lam ^ 2)⁻¹ * ∑ i : Fin n, sortedEig hV_symm i ^ 2 := by
    have hV_psd : V.PosSemidef :=
      posSemidef_conj_self (projCompMatrix_posSemidef hX) (kernelMatrix_posSemidef H X)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnn : 0 ≤ sortedEig hV_symm i := sortedEig_nonneg hV_psd i
    have hden : lam ≤ sortedEig hV_symm i + lam := by linarith
    have hdiv : sortedEig hV_symm i / (sortedEig hV_symm i + lam) ≤ sortedEig hV_symm i / lam :=
      div_le_div_of_nonneg_left hnn hlam hden
    calc (sortedEig hV_symm i / (sortedEig hV_symm i + lam)) ^ 2
        ≤ (sortedEig hV_symm i / lam) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hnn (by linarith)) hdiv 2
      _ = (lam ^ 2)⁻¹ * sortedEig hV_symm i ^ 2 := by rw [div_pow, div_eq_inv_mul]
  have hcoef : 0 ≤ (σ ^ 2) / (n : ℝ) := by positivity
  calc predRisk P (fun i _ ↦ X i)
        (fun ω ↦ akrrPred H X (fun i ↦ fStar (X i) + ε ω i) lam) fStar
      ≤ 0 + ((σ ^ 2) / (n : ℝ)) *
          ((d : ℝ) + ∑ i : Fin n, (sortedEig hV_symm i / (sortedEig hV_symm i + lam)) ^ 2) :=
        hfix.trans (add_le_add hbias0 le_rfl)
    _ ≤ ((σ ^ 2) / (n : ℝ)) * ((d : ℝ) + (lam ^ 2)⁻¹ * ∑ i : Fin n, sortedEig hV_symm i ^ 2) := by
        rw [zero_add]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum_le) hcoef
    _ = (σ ^ 2) * (d : ℝ) / (n : ℝ) +
          ((σ ^ 2) / ((n : ℝ) * lam ^ 2)) * ∑ i : Fin n, sortedEig hV_symm i ^ 2 := by
        ring

end StandardKRRAndJointAKRR

end Papers.arxiv_2605_11806
