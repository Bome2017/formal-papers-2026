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
public import Papers.arxiv_2605_11806.RandomDesignNoise

import Mathlib.Tactic.Positivity

/-!
# Random-Design Sharp Oracle Inequalities for Standard and Joint AKRR (`arXiv:2605.11806`)

Formalizes the random-design sharp oracle inequalities for standard KRR and OLS-augmented Joint
Adaptive KRR from Section 3.2 and Appendix A.3 (`app_proof_thm_random`) of Bing and Wang
(`arXiv:2605.11806`):

* `krr_random_predRisk_le`: random-design sharp oracle inequality for standard KRR with leading
  constant `1` and variance bound `σ^2 R(λ)^2 / λ`.
* **Theorem 3** (`thm_random`, `\eqref{bd_pred_rate}`): `akrr_random_predRisk_le` under full-rank
  sample design a.s., with exact leading constant `1` and variance term `σ^2 (d / n + R(λ)^2 / λ)`.
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Matrix MeasureTheory ProbabilityTheory RKHS
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder

section Helpers

private lemma measurable_projCompMatrix_pi {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] (i j : Fin n) :
    Measurable (fun pts : Fin n → ↥𝒳 ↦ projCompMatrix pts i j) := by
  have hX : ∀ k l, Measurable (fun pts : Fin n → ↥𝒳 ↦ designMatrix pts k l) :=
    measurable_designMatrix_pi
  have hG : ∀ k l,
      Measurable (fun pts : Fin n → ↥𝒳 ↦ ProbabilityTheory.gramMatrix (designMatrix pts) k l) :=
    fun k l ↦ by
      have heq : (fun pts : Fin n → ↥𝒳 ↦
            ProbabilityTheory.gramMatrix (designMatrix pts) k l) =
          fun pts ↦ ∑ m : Fin n, designMatrix pts m k * designMatrix pts m l := by
        ext pts
        simp only [ProbabilityTheory.gramMatrix_def, Matrix.mul_apply, Matrix.transpose_apply]
      rw [heq]
      exact Finset.measurable_sum _ fun m _ ↦ (hX m k).mul (hX m l)
  have hP : ∀ k l, Measurable (fun pts : Fin n → ↥𝒳 ↦ projMatrix pts k l) := fun k l ↦ by
    simp_rw [projMatrix_def]
    exact measurable_matrix_mul_entry
      (measurable_matrix_mul_entry hX (measurable_matrix_inv_entry hG))
      (fun a b ↦ hX b a) k l
  exact measurable_const.sub (hP i j)

private lemma akrr_hat_matrix_bounds {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) {lam : ℝ} (hlam : 0 < lam) :
    let K := kernelMatrix H X
    let P_X := projMatrix X
    let Q := projCompMatrix X
    let A := P_X + Q * (K * (Q * K + lam • 1)⁻¹ * Q)
    (0 : Matrix (Fin n) (Fin n) ℝ) ≤ A ∧ A ≤ 1 := by
  intro K P_X Q A
  by_cases hX : Function.Injective (designMatrix X).mulVec
  · obtain ⟨-, hQP_eq, -, _⟩ := ols_projComp_resolvent_identities H hX hlam
    let V := Q * K * Q
    have hV_psd : V.PosSemidef := posSemidef_conj_self (projCompMatrix_posSemidef hX)
      (kernelMatrix_posSemidef H X)
    have hQP_V : Q * (K * (Q * K + lam • 1)⁻¹ * Q) = V * (V + lam • 1)⁻¹ := hQP_eq
    have hQP_psd : (Q * (K * (Q * K + lam • 1)⁻¹ * Q)).PosSemidef := by
      rw [hQP_V]; exact mul_add_smul_inv_posSemidef hV_psd hlam
    have hP_psd : P_X.PosSemidef := projMatrix_posSemidef hX
    have hA_nn : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ A := by
      rw [Matrix.le_iff, sub_zero]
      exact hP_psd.add hQP_psd
    have hQP_le_Q : Q * (K * (Q * K + lam • 1)⁻¹ * Q) ≤ Q := by
      rw [hQP_V]
      calc V * (V + lam • 1)⁻¹
          = Q * (V * (V + lam • 1)⁻¹) * Q := by
            have h1 : Q * (Q * (K * (Q * K + lam • 1)⁻¹ * Q)) =
                Q * (K * (Q * K + lam • 1)⁻¹ * Q) := by
              rw [← Matrix.mul_assoc, projCompMatrix_mul_self hX]
            have h2 : (Q * (K * (Q * K + lam • 1)⁻¹ * Q)) * Q =
                Q * (K * (Q * K + lam • 1)⁻¹ * Q) := by
              simp only [Matrix.mul_assoc]
              rw [projCompMatrix_mul_self hX]
            rw [← hQP_V, h1, h2]
        _ ≤ Q * (1 : Matrix (Fin n) (Fin n) ℝ) * Q := by
            rw [Matrix.le_iff]
            have hdiff : Q * 1 * Q - Q * (V * (V + lam • 1)⁻¹) * Q =
                Q * (1 - V * (V + lam • 1)⁻¹) * Q := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
            rw [hdiff]
            have hQT : Qᵀ = Q := (projCompMatrix_isSymm X).eq
            have hpsd := (Matrix.le_iff.mp
              (mul_add_smul_inv_le_one hV_psd hlam)).conjTranspose_mul_mul_same Q
            simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hQT] using hpsd
        _ = Q := by rw [Matrix.mul_one, projCompMatrix_mul_self hX]
    have hA_le1 : A ≤ 1 := by
      calc P_X + Q * (K * (Q * K + lam • 1)⁻¹ * Q) ≤ P_X + Q := add_le_add le_rfl hQP_le_Q
        _ = 1 := by simp only [Q, projCompMatrix_def]; abel
    exact ⟨hA_nn, hA_le1⟩
  · have hnot : ¬ IsUnit (ProbabilityTheory.gramMatrix (designMatrix X)).det := by
      rwa [isUnit_det_gramMatrix_iff_injective (designMatrix X)]
    have hdet0 : (ProbabilityTheory.gramMatrix (designMatrix X)).det = 0 := by
      simpa only [isUnit_iff_ne_zero, not_not] using hnot
    have hinv0 : (ProbabilityTheory.gramMatrix (designMatrix X))⁻¹ = 0 := by
      rw [Matrix.inv_def, hdet0, Ring.inverse_zero, zero_smul]
    have hP0 : P_X = 0 := by simp [P_X, projMatrix_def, hinv0]
    have hQ1 : Q = 1 := by
      dsimp only [Q]
      rw [projCompMatrix_def, show projMatrix X = P_X from rfl, hP0, sub_zero]
    have hA_eq : A = K * (K + lam • 1)⁻¹ := by
      simp [A, hP0, hQ1]
    rw [hA_eq]
    have hK_psd : K.PosSemidef := kernelMatrix_posSemidef H X
    exact ⟨Matrix.le_iff.mpr
        (by simpa only [sub_zero] using mul_add_smul_inv_posSemidef hK_psd hlam),
      mul_add_smul_inv_le_one hK_psd hlam⟩

end Helpers

section RandomDesignTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳]
variable {ρ : Measure ↥𝒳}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H ↥𝒳 ℝ]

/-- Random-design sharp oracle inequality for standard KRR (`thm_krr_fix` +
`app_proof_thm_random`): for any `λ > 0` and `f^* ∈ L²(ρ)`,
`𝔼[‖\wt g - f^*‖_n^2] ≤ inf_{f ∈ H} { 𝔼[(f(X) - f^*(X))^2] + λ‖f‖_K^2 } + σ^2 R(λ)^2 / λ`. -/
theorem krr_random_predRisk_le (hn : 0 < n) (M : HasMercerDecomposition ρ H)
    {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    {fStar : ↥𝒳 → ℝ} (hfStar : MemLp fStar 2 ρ) {lam : ℝ} (hlam : 0 < lam) :
    predRisk P X
        (fun ω ↦ RKHS.krrEstimator H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) hlam)
        fStar ≤
      (⨅ f : H, predRisk P X (fun _ ↦ ⇑f) fStar + lam * ‖f‖ ^ 2) +
        σ ^ 2 * (kernelComplexity n M.μ lam ^ 2 / lam) := by
  let fStar0 : ↥𝒳 → ℝ := hfStar.aestronglyMeasurable.mk fStar
  have hfStar0_meas : Measurable fStar0 :=
    hfStar.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfStar0_ae : fStar =ᵐ[ρ] fStar0 := hfStar.aestronglyMeasurable.ae_eq_mk
  have hfStar0_memLp : MemLp fStar0 2 ρ := hfStar.ae_eq hfStar0_ae
  have hX_ae_eq : ∀ᵐ ω ∂P, ∀ i : Fin n, fStar (X i ω) = fStar0 (X i ω) := by
    rw [ae_all_iff]
    intro i
    refine ae_eq_comp (hε.measurable_X i).aemeasurable ?_
    rwa [hX_dist i]
  let A_fn : (Fin n → ↥𝒳) → Matrix (Fin n) (Fin n) ℝ :=
    fun pts ↦ kernelMatrix H pts * (kernelMatrix H pts + lam • 1)⁻¹
  let v_fn : (Fin n → ↥𝒳) → Fin n → ℝ := fun pts ↦
    A_fn pts *ᵥ (fun j ↦ fStar0 (pts j)) - fun j ↦ fStar0 (pts j)
  let A : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ A_fn (fun i ↦ X i ω)
  let v : Ω → Fin n → ℝ := fun ω ↦ v_fn (fun i ↦ X i ω)
  have hA_pi : ∀ k j, Measurable (fun pts : Fin n → ↥𝒳 ↦ A_fn pts k j) :=
    measurable_matrix_mul_entry (measurable_kernelMatrix_pi M)
      (measurable_matrix_inv_entry fun a b ↦
        (measurable_kernelMatrix_pi M a b).add measurable_const)
  have hfStar0_pi : ∀ j, Measurable (fun pts : Fin n → ↥𝒳 ↦ fStar0 (pts j)) :=
    fun j ↦ hfStar0_meas.comp (measurable_pi_apply j)
  have hv_pi : ∀ k, Measurable (fun pts : Fin n → ↥𝒳 ↦ v_fn pts k) := fun k ↦ by
    have heq : (fun pts : Fin n → ↥𝒳 ↦ v_fn pts k) =
        fun pts ↦ (∑ j : Fin n, A_fn pts k j * fStar0 (pts j)) - fStar0 (pts k) := by
      ext pts; simp only [v_fn, Pi.sub_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    exact (Finset.measurable_sum _ fun j _ ↦ (hA_pi k j).mul (hfStar0_pi j)).sub (hfStar0_pi k)
  have hA_bd : ∀ ω k j, |A ω k j| ≤ 1 := fun ω k j ↦ by
    have hK_psd := kernelMatrix_posSemidef H (fun i ↦ X i ω)
    exact abs_entry_le_one_of_nonneg_le_one
      (Matrix.le_iff.mpr (by simpa only [sub_zero] using mul_add_smul_inv_posSemidef hK_psd hlam))
      (mul_add_smul_inv_le_one hK_psd hlam) k j
  have hf_mem_X : ∀ j : Fin n, MemLp (fun ω ↦ fStar0 (X j ω)) 2 P := fun j ↦ by
    have hmap : MemLp fStar0 2 (Measure.map (X j) P) := by rwa [hX_dist j]
    exact hmap.comp_of_map (hε.measurable_X j).aemeasurable
  have hv_mem : ∀ k : Fin n, MemLp (fun ω ↦ v ω k) 2 P := fun k ↦
    memLp_hatMatrix_residual hε.measurable_X hfStar0_meas hf_mem_X A_fn hA_pi hA_bd k
  have hpred_eq : predRisk P X
      (fun ω ↦ RKHS.krrEstimator H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) hlam) fStar =
      (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, (v ω k + (A ω *ᵥ ε ω) k) ^ 2 ∂P := by
    rw [predRisk_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae ?_
    filter_upwards [hX_ae_eq] with ω hω
    have hpts_eq : (fun j ↦ fStar (X j ω) + ε ω j) = (fun j ↦ fStar0 (X j ω)) + ε ω := by
      ext j; simp [hω j]
    have hfit := krrEstimator_apply_sample_eq_krrFitVec H (fun j ↦ X j ω)
      ((fun j ↦ fStar0 (X j ω)) + ε ω) hlam
    rw [krrFitVec_def, Matrix.mulVec_add] at hfit
    have hk_fit := congrFun hfit k
    change ((RKHS.krrEstimator H (fun j ↦ X j ω) (fun j ↦ fStar (X j ω) + ε ω j) hlam) (X k ω) -
        fStar (X k ω)) ^ 2 = (v ω k + (A ω *ᵥ ε ω) k) ^ 2
    rw [hpts_eq, hk_fit, hω k]
    have hvk : v ω k = (A ω *ᵥ fun j ↦ fStar0 (X j ω)) k - fStar0 (X k ω) := rfl
    rw [hvk]
    change (((A ω *ᵥ fun j ↦ fStar0 (X j ω)) + A ω *ᵥ ε ω) k - fStar0 (X k ω)) ^ 2 = _
    simp only [Pi.add_apply]
    ring
  rw [hpred_eq, hε.integral_add_mulVec_sq v A
    (fun k ↦ (hv_pi k).comp (comap_measurable _)) hv_mem
    (fun k j ↦ (hA_pi k j).comp (comap_measurable _)) (ae_of_all _ hA_bd)]
  have htr_le : (σ ^ 2 / (n : ℝ)) * ∫ ω, ((A ω)ᵀ * A ω).trace ∂P ≤
      σ ^ 2 * (kernelComplexity n M.μ lam ^ 2 / lam) := by
    have hint_tr := integrable_trace_kernelMatrix_filter (P := P) H M X hε.measurable_X hlam
    have hpw : ∀ ω, ((A ω)ᵀ * A ω).trace ≤ (kernelMatrix H (fun i ↦ X i ω) *
        (kernelMatrix H (fun i ↦ X i ω) + lam • 1)⁻¹).trace := fun ω ↦ by
      have hK_psd := kernelMatrix_posSemidef H (fun i ↦ X i ω)
      have hAT : (A ω)ᵀ = A ω := (mul_add_smul_inv_isSymm hK_psd hlam).eq
      rw [hAT, ← sq]
      exact trace_mul_add_smul_inv_sq_le_trace_mul_add_smul_inv hK_psd hlam
    have hint_A2 : Integrable (fun ω ↦ ((A ω)ᵀ * A ω).trace) P := by
      have hm_A2 : Measurable (fun ω ↦ ((A ω)ᵀ * A ω).trace) :=
        measurable_matrix_trace (measurable_matrix_mul_entry
          (fun a b ↦ (hA_pi b a).comp (measurable_pi_iff.mpr hε.measurable_X))
          (fun a b ↦ (hA_pi a b).comp (measurable_pi_iff.mpr hε.measurable_X)))
      refine Integrable.of_mem_Icc (0 : ℝ) (n : ℝ) hm_A2.aemeasurable (ae_of_all _ fun ω ↦ ?_)
      have hK_psd := kernelMatrix_posSemidef H (fun i ↦ X i ω)
      have hAT : (A ω)ᵀ = A ω := (mul_add_smul_inv_isSymm hK_psd hlam).eq
      have hnn : 0 ≤ ((A ω)ᵀ * A ω).trace := by
        rw [hAT, ← sq, trace_mul_add_smul_inv_sq hK_psd hlam]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hle : ((A ω)ᵀ * A ω).trace ≤ (n : ℝ) := by
        refine (hpw ω).trans ?_
        rw [trace_mul_add_smul_inv hK_psd hlam]
        calc ∑ i : Fin n, sortedEig hK_psd.isHermitian.isSymm i /
              (sortedEig hK_psd.isHermitian.isSymm i + lam)
            ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              rw [div_le_one (by linarith [sortedEig_nonneg hK_psd i])]
              linarith
          _ = (n : ℝ) := by simp
      exact ⟨hnn, hle⟩
    have htr_exp : ∫ ω, ((A ω)ᵀ * A ω).trace ∂P ≤
        (n : ℝ) * lam⁻¹ * kernelComplexity n M.μ lam ^ 2 :=
      (integral_mono hint_A2 hint_tr hpw).trans
        (integral_trace_kernelMatrix_filter_le H hn M X hε.measurable_X hX_dist hlam)
    have hcoef : 0 ≤ σ ^ 2 / (n : ℝ) := by positivity
    calc (σ ^ 2 / (n : ℝ)) * ∫ ω, ((A ω)ᵀ * A ω).trace ∂P
        ≤ (σ ^ 2 / (n : ℝ)) * ((n : ℝ) * lam⁻¹ * kernelComplexity n M.μ lam ^ 2) :=
          mul_le_mul_of_nonneg_left htr_exp hcoef
      _ = σ ^ 2 * (kernelComplexity n M.μ lam ^ 2 / lam) := by
          have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
          field_simp [hn0]
  have hbias_le : (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, v ω k ^ 2 ∂P ≤
      ⨅ f : H, predRisk P X (fun _ ↦ ⇑f) fStar + lam * ‖f‖ ^ 2 := by
    refine le_ciInf fun f ↦ ?_
    have hf_mem : MemLp (⇑f) 2 ρ := memLp_rkhs_of_mercer M f
    have hv2_int : ∀ k, Integrable (fun ω ↦ v ω k ^ 2) P := fun k ↦
      ((hv_mem k).integrable_mul (hv_mem k)).congr (ae_of_all _ fun ω ↦ (sq (v ω k)).symm)
    have hsum_v2 : (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, v ω k ^ 2 ∂P =
        ∫ ω, (n : ℝ)⁻¹ * ∑ k : Fin n, v ω k ^ 2 ∂P := by
      rw [← integral_finsetSum _ fun k _ ↦ hv2_int k, ← integral_const_mul]
    have hpw_bias : ∀ ω, (n : ℝ)⁻¹ * ∑ k : Fin n, v ω k ^ 2 ≤
        fixedPredRisk (fun i ↦ X i ω) (⇑f) fStar0 + lam * ‖f‖ ^ 2 := fun ω ↦ by
      let pts := fun i ↦ X i ω
      let y0 : Fin n → ℝ := fun i ↦ fStar0 (pts i)
      let fLam : H := RKHS.krrEstimator H pts y0 hlam
      have hfit0 : (fun i : Fin n ↦ fLam (pts i)) = A ω *ᵥ y0 :=
        krrEstimator_apply_sample_eq_krrFitVec H pts y0 hlam
      have hv_eq : ∀ k, v ω k = fLam (pts k) - y0 k := fun k ↦ by
        have hk := congrFun hfit0 k
        change (A ω *ᵥ y0) k - y0 k = fLam (pts k) - y0 k
        rw [← hk]
      have hobj_eq : ∀ g : H, fixedPredRisk pts (⇑g) fStar0 + lam * ‖g‖ ^ 2 =
          RKHS.krrObjective H pts y0 lam g := fun g ↦ by
        rw [fixedPredRisk_def, RKHS.krrObjective_def]
        congr 1; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      calc (n : ℝ)⁻¹ * ∑ k : Fin n, v ω k ^ 2
          = fixedPredRisk pts (⇑fLam) fStar0 := by
            rw [fixedPredRisk_def]; simp_rw [hv_eq]; rfl
        _ ≤ fixedPredRisk pts (⇑fLam) fStar0 + lam * ‖fLam‖ ^ 2 :=
            le_add_of_nonneg_right (mul_nonneg hlam.le (sq_nonneg _))
        _ ≤ fixedPredRisk pts (⇑f) fStar0 + lam * ‖f‖ ^ 2 := by
            rw [hobj_eq fLam, hobj_eq f]
            exact (RKHS.isLeast_krrObjective H pts y0 hlam).2 ⟨f, rfl⟩
    have hv_sum_int : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, v ω k ^ 2) P :=
      (integrable_finsetSum _ fun k _ ↦ hv2_int k).const_mul _
    obtain ⟨_, hfix0_int, hfix0_eq⟩ :=
      predRisk_det_eq_integral hn hε.measurable_X hX_dist hf_mem hfStar0_memLp
    have hpred_congr : predRisk P X (fun _ ↦ ⇑f) fStar0 = predRisk P X (fun _ ↦ ⇑f) fStar := by
      rw [predRisk_def, predRisk_def]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae ?_
      filter_upwards [hX_ae_eq] with ω hω
      simp [hω k]
    calc (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, v ω k ^ 2 ∂P
        = ∫ ω, (n : ℝ)⁻¹ * ∑ k : Fin n, v ω k ^ 2 ∂P := hsum_v2
      _ ≤ ∫ ω, (fixedPredRisk (fun i ↦ X i ω) (⇑f) fStar0 + lam * ‖f‖ ^ 2) ∂P :=
          integral_mono hv_sum_int (hfix0_int.add (integrable_const _)) hpw_bias
      _ = (∫ ω, fixedPredRisk (fun i ↦ X i ω) (⇑f) fStar0 ∂P) + lam * ‖f‖ ^ 2 := by
          rw [integral_add hfix0_int (integrable_const _), integral_const, smul_eq_mul,
            measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
      _ = predRisk P X (fun _ ↦ ⇑f) fStar + lam * ‖f‖ ^ 2 := by rw [hfix0_eq, hpred_congr]
  exact add_le_add hbias_le htr_le

/-- **Theorem 3 (`thm_random`, `\eqref{bd_pred_rate}`)**: Random-design sharp oracle inequality for
the Joint Adaptive KRR predictor under full-rank sample design `X` a.s., with exact leading
constant `1` and variance term `σ^2 (d / n + R(λ)^2 / λ)`. -/
theorem akrr_random_predRisk_le (hn : 0 < n) (M : HasMercerDecomposition ρ H)
    {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX_full : ∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec)
    {fStar : ↥𝒳 → ℝ} (hfStar : MemLp fStar 2 ρ)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {lam : ℝ} (hlam : 0 < lam) :
    predRisk P X
        (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) lam) fStar ≤
      (⨅ p : EuclideanSpace ℝ (Fin d) × H,
        predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
          lam * ‖p.2‖ ^ 2) +
        σ ^ 2 * ((d : ℝ) / (n : ℝ) + kernelComplexity n M.μ lam ^ 2 / lam) := by
  let fStar0 : ↥𝒳 → ℝ := hfStar.aestronglyMeasurable.mk fStar
  have hfStar0_meas : Measurable fStar0 :=
    hfStar.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfStar0_ae : fStar =ᵐ[ρ] fStar0 := hfStar.aestronglyMeasurable.ae_eq_mk
  have hfStar0_memLp : MemLp fStar0 2 ρ := hfStar.ae_eq hfStar0_ae
  have hX_ae_eq : ∀ᵐ ω ∂P, ∀ i : Fin n, fStar (X i ω) = fStar0 (X i ω) := by
    rw [ae_all_iff]
    intro i
    refine ae_eq_comp (hε.measurable_X i).aemeasurable ?_
    rwa [hX_dist i]
  let A_fn : (Fin n → ↥𝒳) → Matrix (Fin n) (Fin n) ℝ := fun pts ↦
    projMatrix pts + projCompMatrix pts * kernelMatrix H pts *
      (projCompMatrix pts * kernelMatrix H pts + lam • 1)⁻¹ * projCompMatrix pts
  let v_fn : (Fin n → ↥𝒳) → Fin n → ℝ := fun pts ↦
    A_fn pts *ᵥ (fun j ↦ fStar0 (pts j)) - fun j ↦ fStar0 (pts j)
  let A : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ A_fn (fun i ↦ X i ω)
  let v : Ω → Fin n → ℝ := fun ω ↦ v_fn (fun i ↦ X i ω)
  have hK_pi : ∀ i j, Measurable (fun pts : Fin n → ↥𝒳 ↦ kernelMatrix H pts i j) :=
    measurable_kernelMatrix_pi M
  have hQ_pi : ∀ i j, Measurable (fun pts : Fin n → ↥𝒳 ↦ projCompMatrix pts i j) :=
    measurable_projCompMatrix_pi
  have hP_pi : ∀ i j, Measurable (fun pts : Fin n → ↥𝒳 ↦ projMatrix pts i j) := fun i j ↦ by
    have heq : (fun pts : Fin n → ↥𝒳 ↦ projMatrix pts i j) =
        fun pts ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i j - projCompMatrix pts i j := by
      ext pts; simp [projCompMatrix_def]
    rw [heq]
    exact measurable_const.sub (hQ_pi i j)
  have hA_pi : ∀ k j, Measurable (fun pts : Fin n → ↥𝒳 ↦ A_fn pts k j) := fun k j ↦ by
    have hQK : ∀ a b,
        Measurable (fun pts : Fin n → ↥𝒳 ↦ (projCompMatrix pts * kernelMatrix H pts) a b) :=
      measurable_matrix_mul_entry hQ_pi hK_pi
    have hinv : ∀ a b, Measurable (fun pts : Fin n → ↥𝒳 ↦
        (projCompMatrix pts * kernelMatrix H pts + lam • 1)⁻¹ a b) :=
      measurable_matrix_inv_entry fun a b ↦ (hQK a b).add measurable_const
    have hr := measurable_matrix_mul_entry
      (measurable_matrix_mul_entry hQK hinv) hQ_pi
    exact (hP_pi k j).add (hr k j)
  have hfStar0_pi : ∀ j, Measurable (fun pts : Fin n → ↥𝒳 ↦ fStar0 (pts j)) :=
    fun j ↦ hfStar0_meas.comp (measurable_pi_apply j)
  have hv_pi : ∀ k, Measurable (fun pts : Fin n → ↥𝒳 ↦ v_fn pts k) := fun k ↦ by
    have heq : (fun pts : Fin n → ↥𝒳 ↦ v_fn pts k) =
        fun pts ↦ (∑ j : Fin n, A_fn pts k j * fStar0 (pts j)) - fStar0 (pts k) := by
      ext pts; simp only [v_fn, Pi.sub_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    exact (Finset.measurable_sum _ fun j _ ↦ (hA_pi k j).mul (hfStar0_pi j)).sub (hfStar0_pi k)
  have hA_bd : ∀ ω k j, |A ω k j| ≤ 1 := fun ω k j ↦ by
    have ⟨h0, h1⟩ := akrr_hat_matrix_bounds H (fun i ↦ X i ω) hlam
    simpa only [A, A_fn, Matrix.mul_assoc] using abs_entry_le_one_of_nonneg_le_one h0 h1 k j
  have hf_mem_X : ∀ j : Fin n, MemLp (fun ω ↦ fStar0 (X j ω)) 2 P := fun j ↦ by
    have hmap : MemLp fStar0 2 (Measure.map (X j) P) := by rwa [hX_dist j]
    exact hmap.comp_of_map (hε.measurable_X j).aemeasurable
  have hv_mem : ∀ k : Fin n, MemLp (fun ω ↦ v ω k) 2 P := fun k ↦
    memLp_hatMatrix_residual hε.measurable_X hfStar0_meas hf_mem_X A_fn hA_pi hA_bd k
  have hpred_eq : predRisk P X
      (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) lam) fStar =
      (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, (v ω k + (A ω *ᵥ ε ω) k) ^ 2 ∂P := by
    rw [predRisk_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae ?_
    filter_upwards [hX_ae_eq] with ω hω
    have hpts_eq : (fun j ↦ fStar (X j ω) + ε ω j) = (fun j ↦ fStar0 (X j ω)) + ε ω := by
      ext j; simp [hω j]
    have hfit := akrrPred_apply_sample H hn (fun j ↦ X j ω)
      ((fun j ↦ fStar0 (X j ω)) + ε ω) lam
    rw [Matrix.mulVec_add] at hfit
    have hk_fit := congrFun hfit k
    change (akrrPred H (fun j ↦ X j ω) (fun j ↦ fStar (X j ω) + ε ω j) lam (X k ω) -
        fStar (X k ω)) ^ 2 = (v ω k + (A ω *ᵥ ε ω) k) ^ 2
    rw [hpts_eq, hk_fit, hω k]
    have hvk : v ω k = (A ω *ᵥ fun j ↦ fStar0 (X j ω)) k - fStar0 (X k ω) := rfl
    rw [hvk]
    change (((A ω *ᵥ fun j ↦ fStar0 (X j ω)) + A ω *ᵥ ε ω) k - fStar0 (X k ω)) ^ 2 = _
    simp only [Pi.add_apply]
    ring
  rw [hpred_eq, hε.integral_add_mulVec_sq v A
    (fun k ↦ (hv_pi k).comp (comap_measurable _)) hv_mem
    (fun k j ↦ (hA_pi k j).comp (comap_measurable _)) (ae_of_all _ hA_bd)]
  have htr_le : (σ ^ 2 / (n : ℝ)) * ∫ ω, ((A ω)ᵀ * A ω).trace ∂P ≤
      σ ^ 2 * ((d : ℝ) / (n : ℝ) + kernelComplexity n M.μ lam ^ 2 / lam) := by
    let V : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦
      projCompMatrix (fun i ↦ X i ω) * kernelMatrix H (fun i ↦ X i ω) *
        projCompMatrix (fun i ↦ X i ω)
    have hV_symm : ∀ ω, (V ω).IsSymm := fun ω ↦
      (posSemidef_conj_self (projCompMatrix_posSemidef_and_le_one (fun i ↦ X i ω)).1
        (kernelMatrix_posSemidef H (fun i ↦ X i ω))).isHermitian.isSymm
    obtain ⟨hV_int, hV_exp_le⟩ :=
      integral_sum_projCompMatrix_eig_sq_le H hn M X hε.measurable_X hX_dist hlam
    have hae_tr : (fun ω ↦ ((A ω)ᵀ * A ω).trace) =ᵐ[P]
        fun ω ↦ (d : ℝ) + ∑ i : Fin n,
          (sortedEig (hV_symm ω) i / (sortedEig (hV_symm ω) i + lam)) ^ 2 := by
      filter_upwards [hX_full] with ω hXω
      let Q := projCompMatrix (fun i ↦ X i ω)
      let P_X := projMatrix (fun i ↦ X i ω)
      let K := kernelMatrix H (fun i ↦ X i ω)
      let P_lam := K * (Q * K + lam • 1)⁻¹ * Q
      have hV_psd : (V ω).PosSemidef :=
        posSemidef_conj_self (projCompMatrix_posSemidef hXω)
          (kernelMatrix_posSemidef H (fun i ↦ X i ω))
      obtain ⟨-, hQP_eq, -, -⟩ := ols_projComp_resolvent_identities H hXω hlam
      have hQP_V : Q * P_lam = V ω * (V ω + lam • 1)⁻¹ := hQP_eq
      have hQP_symm : (Q * P_lam).IsSymm := hQP_V ▸ mul_add_smul_inv_isSymm hV_psd hlam
      have hPX_QP : P_X * (Q * P_lam) = 0 := by
        rw [← Matrix.mul_assoc, projMatrix_mul_projCompMatrix hXω, Matrix.zero_mul]
      have hQP_PX : (Q * P_lam) * P_X = 0 := by
        have hT := congrArg Matrix.transpose hPX_QP
        rwa [Matrix.transpose_mul, Matrix.transpose_zero, hQP_symm.eq,
          (projMatrix_isSymm (fun i ↦ X i ω)).eq] at hT
      have hA_eq : A ω = P_X + Q * P_lam := by
        simp only [A, A_fn, P_X, Q, P_lam, K, Matrix.mul_assoc]
      have hAT : (A ω)ᵀ = A ω := by
        rw [hA_eq, Matrix.transpose_add, (projMatrix_isSymm (fun i ↦ X i ω)).eq, hQP_symm.eq]
      rw [hAT, hA_eq]
      have hAA :
          (P_X + Q * P_lam) * (P_X + Q * P_lam) = P_X + (V ω * (V ω + lam • 1)⁻¹) ^ 2 := by
        calc (P_X + Q * P_lam) * (P_X + Q * P_lam)
            = P_X * P_X + P_X * (Q * P_lam) + (Q * P_lam) * P_X +
                (Q * P_lam) * (Q * P_lam) := by
              simp only [Matrix.mul_add, Matrix.add_mul]; abel
          _ = P_X + 0 + 0 + (V ω * (V ω + lam • 1)⁻¹) ^ 2 := by
              rw [projMatrix_mul_self hXω, hPX_QP, hQP_PX, hQP_V, sq]
          _ = P_X + (V ω * (V ω + lam • 1)⁻¹) ^ 2 := by abel
      rw [hAA, Matrix.trace_add, projMatrix_trace hXω, trace_mul_add_smul_inv_sq hV_psd hlam]
    have htr_exp : ∫ ω, ((A ω)ᵀ * A ω).trace ∂P ≤
        (d : ℝ) + (n : ℝ) * lam⁻¹ * kernelComplexity n M.μ lam ^ 2 := by
      rw [integral_congr_ae hae_tr, integral_add (integrable_const _) hV_int, integral_const,
        smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
      exact add_le_add le_rfl hV_exp_le
    calc (σ ^ 2 / (n : ℝ)) * ∫ ω, ((A ω)ᵀ * A ω).trace ∂P
        ≤ (σ ^ 2 / (n : ℝ)) * ((d : ℝ) + (n : ℝ) * lam⁻¹ * kernelComplexity n M.μ lam ^ 2) :=
          mul_le_mul_of_nonneg_left htr_exp (by positivity)
      _ = σ ^ 2 * ((d : ℝ) / (n : ℝ) + kernelComplexity n M.μ lam ^ 2 / lam) := by
          have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
          field_simp [hn0]
  have hbias_le : (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, v ω k ^ 2 ∂P ≤
      ⨅ p : EuclideanSpace ℝ (Fin d) × H,
        predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
          lam * ‖p.2‖ ^ 2 := by
    refine le_ciInf fun p ↦ ?_
    let f_comb : ↥𝒳 → ℝ := fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x
    have hf_comb_mem : MemLp f_comb 2 ρ :=
      (memLp_linear_of_integrable_sq hX2 p.1).add (memLp_rkhs_of_mercer M p.2)
    have hv2_int : ∀ k, Integrable (fun ω ↦ v ω k ^ 2) P := fun k ↦
      ((hv_mem k).integrable_mul (hv_mem k)).congr (ae_of_all _ fun ω ↦ (sq (v ω k)).symm)
    have hsum_v2 : (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, v ω k ^ 2 ∂P =
        ∫ ω, (n : ℝ)⁻¹ * ∑ k : Fin n, v ω k ^ 2 ∂P := by
      rw [← integral_finsetSum _ fun k _ ↦ hv2_int k, ← integral_const_mul]
    have hae_bias : ∀ᵐ ω ∂P, (n : ℝ)⁻¹ * ∑ k : Fin n, v ω k ^ 2 ≤
        fixedPredRisk (fun i ↦ X i ω) f_comb fStar0 + lam * ‖p.2‖ ^ 2 := by
      filter_upwards [hX_full] with ω hXω
      let pts := fun i ↦ X i ω
      let y0 : Fin n → ℝ := fun i ↦ fStar0 (pts i)
      let fLam := akrrPred H pts y0 lam
      have hfit0 := akrrPred_apply_sample H hn pts y0 lam
      have hv_eq : ∀ k, v ω k = fLam (pts k) - y0 k := fun k ↦ by
        have hk := congrFun hfit0 k
        change (A ω *ᵥ y0) k - y0 k = fLam (pts k) - y0 k
        have hk' : fLam (pts k) = (A ω *ᵥ y0) k := by
          simpa only [A, A_fn, pts, Matrix.mul_assoc] using hk
        rw [← hk']
      have hobj_eq : ∀ q : EuclideanSpace ℝ (Fin d) × H,
          fixedPredRisk pts (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), q.1⟫_ℝ + q.2 x) fStar0 +
            lam * ‖q.2‖ ^ 2 = akrrObjective H pts y0 lam q.1 q.2 := fun q ↦ by
        rw [fixedPredRisk_def, akrrObjective_def]
        congr 1; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      calc (n : ℝ)⁻¹ * ∑ k : Fin n, v ω k ^ 2
          = fixedPredRisk pts fLam fStar0 := by
            rw [fixedPredRisk_def]; simp_rw [hv_eq]; rfl
        _ ≤ fixedPredRisk pts fLam fStar0 + lam * ‖akrrG H pts y0 lam‖ ^ 2 :=
            le_add_of_nonneg_right (mul_nonneg hlam.le (sq_nonneg _))
        _ ≤ fixedPredRisk pts f_comb fStar0 + lam * ‖p.2‖ ^ 2 := by
            change fixedPredRisk pts
                (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), akrrAlpha H pts y0 lam⟫_ℝ +
                  akrrG H pts y0 lam x) fStar0 + lam * ‖akrrG H pts y0 lam‖ ^ 2 ≤ _
            rw [hobj_eq (akrrAlpha H pts y0 lam, akrrG H pts y0 lam), hobj_eq p]
            exact isMinOn_akrrObjective H hn hXω y0 hlam (Set.mem_univ p)
    have hv_sum_int : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, v ω k ^ 2) P :=
      (integrable_finsetSum _ fun k _ ↦ hv2_int k).const_mul _
    obtain ⟨_, hfix0_int, hfix0_eq⟩ :=
      predRisk_det_eq_integral hn hε.measurable_X hX_dist hf_comb_mem hfStar0_memLp
    have hpred_congr :
        predRisk P X (fun _ ↦ f_comb) fStar0 = predRisk P X (fun _ ↦ f_comb) fStar := by
      rw [predRisk_def, predRisk_def]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae ?_
      filter_upwards [hX_ae_eq] with ω hω
      simp [hω k]
    calc (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, v ω k ^ 2 ∂P
        = ∫ ω, (n : ℝ)⁻¹ * ∑ k : Fin n, v ω k ^ 2 ∂P := hsum_v2
      _ ≤ ∫ ω, (fixedPredRisk (fun i ↦ X i ω) f_comb fStar0 + lam * ‖p.2‖ ^ 2) ∂P :=
          integral_mono_ae hv_sum_int (hfix0_int.add (integrable_const _)) hae_bias
      _ = (∫ ω, fixedPredRisk (fun i ↦ X i ω) f_comb fStar0 ∂P) + lam * ‖p.2‖ ^ 2 := by
          rw [integral_add hfix0_int (integrable_const _), integral_const, smul_eq_mul,
            measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
      _ = predRisk P X (fun _ ↦ f_comb) fStar + lam * ‖p.2‖ ^ 2 := by rw [hfix0_eq, hpred_congr]
  exact add_le_add hbias_le htr_le

end RandomDesignTheorems

end Papers.arxiv_2605_11806
