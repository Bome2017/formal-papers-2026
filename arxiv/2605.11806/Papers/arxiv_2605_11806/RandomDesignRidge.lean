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

public import Papers.arxiv_2605_11806.FixedDesignRidge
public import Papers.arxiv_2605_11806.RandomDesignNoise

import Mathlib.Tactic.Positivity

/-!
# Random-Design Oracle Inequalities for Ridge-Regularized AKRR (`arXiv:2605.11806`)

Formalizes Theorem 5 (`bd_pred_rate_random_ridge`) and the linear-model ridge specialization
(Section 4, l. 792, and Appendix C.3 `app_pf_thm_random_ridge`) of Bing and Wang
(`arXiv:2605.11806`):

* `akrrRidge_random_predRisk_le`: random-design sharp oracle inequality for Ridge-regularized AKRR
  without any rank assumption on `X`, achieving exact leading constant `1` and variance term
  `σ^2 (n⁻¹ ∑ τ_j / (τ_j + μ) + R(λ)^2 / λ)`.
* `akrrRidge_random_predRisk_linear_le`, `akrrRidge_random_predRisk_linear_ridge_rate`, and
  `exists_lam_akrrRidge_random_predRisk_linear_ridge_rate`: under a linear ground truth,
  reduction to the standard ridge bound `μ ‖α*‖^2 + 2 σ^2 Tr(Σ) / (μ n)`.
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Matrix MeasureTheory ProbabilityTheory RKHS
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder

section Helpers

private lemma measurable_ridgeProjAndComp_pi {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] (mu : ℝ) :
    (∀ i j, Measurable (fun pts : Fin n → ↥𝒳 ↦ ridgeProjMatrix pts mu i j)) ∧
      (∀ i j, Measurable (fun pts : Fin n → ↥𝒳 ↦ ridgeCompMatrix pts mu i j)) := by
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
  have hP : ∀ i j, Measurable (fun pts : Fin n → ↥𝒳 ↦ ridgeProjMatrix pts mu i j) :=
    fun i j ↦ by
      simp_rw [ridgeProjMatrix_def]
      exact measurable_matrix_mul_entry
        (measurable_matrix_mul_entry hX
          (measurable_matrix_inv_entry fun a b ↦ (hG a b).add measurable_const))
        (fun a b ↦ hX b a) i j
  exact ⟨hP, fun i j ↦ measurable_const.sub (hP i j)⟩

end Helpers

section RandomDesignRidgeTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳]
variable {ρ : Measure ↥𝒳}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H ↥𝒳 ℝ]

/-- **Theorem 5 (`bd_pred_rate_random_ridge`)**: Random-design sharp oracle inequality for
Ridge-regularized Adaptive KRR without any rank assumption on `X`, achieving exact leading
constant `1` and variance term `σ^2 (n⁻¹ ∑ τ_j / (τ_j + μ) + R(λ)^2 / λ)`. -/
theorem akrrRidge_random_predRisk_le (hn : 0 < n) (M : HasMercerDecomposition ρ H)
    {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    {fStar : ↥𝒳 → ℝ} (hfStar : MemLp fStar 2 ρ)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {mu lam : ℝ} (hmu : 0 < mu) (hlam : 0 < lam) :
    predRisk P X
        (fun ω ↦ akrrRidgePred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) mu lam)
        fStar ≤
      (⨅ p : EuclideanSpace ℝ (Fin d) × H,
        predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
          mu * ‖p.1‖ ^ 2 + lam * ‖p.2‖ ^ 2) +
        σ ^ 2 *
          ((n : ℝ)⁻¹ * ∑ j : Fin d, sortedEig (popCovMatrix_isSymm hX2) j /
            (sortedEig (popCovMatrix_isSymm hX2) j + mu) +
            kernelComplexity n M.μ lam ^ 2 / lam) := by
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
    ridgeProjMatrix pts mu + ridgeCompMatrix pts mu * kernelMatrix H pts *
      (ridgeCompMatrix pts mu * kernelMatrix H pts + lam • 1)⁻¹ * ridgeCompMatrix pts mu
  let v_fn : (Fin n → ↥𝒳) → Fin n → ℝ := fun pts ↦
    A_fn pts *ᵥ (fun j ↦ fStar0 (pts j)) - fun j ↦ fStar0 (pts j)
  let A : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ A_fn (fun i ↦ X i ω)
  let v : Ω → Fin n → ℝ := fun ω ↦ v_fn (fun i ↦ X i ω)
  have hK_pi : ∀ i j, Measurable (fun pts : Fin n → ↥𝒳 ↦ kernelMatrix H pts i j) :=
    measurable_kernelMatrix_pi M
  obtain ⟨hP_pi, hQ_pi⟩ := measurable_ridgeProjAndComp_pi (n := n) (d := d) (𝒳 := 𝒳) mu
  have hA_pi : ∀ k j, Measurable (fun pts : Fin n → ↥𝒳 ↦ A_fn pts k j) := fun k j ↦ by
    have hQK : ∀ a b,
        Measurable (fun pts : Fin n → ↥𝒳 ↦ (ridgeCompMatrix pts mu * kernelMatrix H pts) a b) :=
      measurable_matrix_mul_entry hQ_pi hK_pi
    have hinv : ∀ a b, Measurable (fun pts : Fin n → ↥𝒳 ↦
        (ridgeCompMatrix pts mu * kernelMatrix H pts + lam • 1)⁻¹ a b) :=
      measurable_matrix_inv_entry fun a b ↦ (hQK a b).add measurable_const
    have hr := measurable_matrix_mul_entry (measurable_matrix_mul_entry hQK hinv) hQ_pi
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
    obtain ⟨-, -, -, -, ⟨h0, h1⟩, -⟩ :=
      ridge_projComp_resolvent_bounds H hn (fun i ↦ X i ω) hmu hlam
    simpa only [A, A_fn, Matrix.mul_assoc] using abs_entry_le_one_of_nonneg_le_one h0 h1 k j
  have hf_mem_X : ∀ j : Fin n, MemLp (fun ω ↦ fStar0 (X j ω)) 2 P := fun j ↦ by
    have hmap : MemLp fStar0 2 (Measure.map (X j) P) := by rwa [hX_dist j]
    exact hmap.comp_of_map (hε.measurable_X j).aemeasurable
  have hv_mem : ∀ k : Fin n, MemLp (fun ω ↦ v ω k) 2 P := fun k ↦
    memLp_hatMatrix_residual hε.measurable_X hfStar0_meas hf_mem_X A_fn hA_pi hA_bd k
  have hpred_eq : predRisk P X
      (fun ω ↦ akrrRidgePred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) mu lam) fStar =
      (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, (v ω k + (A ω *ᵥ ε ω) k) ^ 2 ∂P := by
    rw [predRisk_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae ?_
    filter_upwards [hX_ae_eq] with ω hω
    have hpts_eq : (fun j ↦ fStar (X j ω) + ε ω j) = (fun j ↦ fStar0 (X j ω)) + ε ω := by
      ext j; simp [hω j]
    have hfit := akrrRidgePred_apply_sample H hn (fun j ↦ X j ω)
      ((fun j ↦ fStar0 (X j ω)) + ε ω) mu lam
    rw [Matrix.mulVec_add] at hfit
    have hk_fit := congrFun hfit k
    change (akrrRidgePred H (fun j ↦ X j ω) (fun j ↦ fStar (X j ω) + ε ω j) mu lam (X k ω) -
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
      σ ^ 2 *
        ((n : ℝ)⁻¹ * ∑ j : Fin d, sortedEig (popCovMatrix_isSymm hX2) j /
          (sortedEig (popCovMatrix_isSymm hX2) j + mu) +
          kernelComplexity n M.μ lam ^ 2 / lam) := by
    let whSigma : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦
      (n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (designMatrix (fun i ↦ X i ω))
    let K_hat : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ kernelMatrix H (fun i ↦ X i ω)
    have hpw : ∀ ω, ((A ω)ᵀ * A ω).trace ≤
        traceEffectiveDim mu (whSigma ω) + (K_hat ω * (K_hat ω + lam • 1)⁻¹).trace := fun ω ↦ by
      have h1 := ridge_hat_matrix_sq_trace_le H hn (fun i ↦ X i ω) hmu hlam
      have h2 := trace_conj_mul_add_smul_inv_le
        (ridgeCompMatrix_posSemidef (fun i ↦ X i ω) hn hmu)
        (ridgeCompMatrix_le_one (fun i ↦ X i ω) hn hmu)
        (kernelMatrix_posSemidef H (fun i ↦ X i ω)) hlam
      have h1' : ((A ω)ᵀ * A ω).trace ≤
          traceEffectiveDim mu (whSigma ω) +
            ((ridgeCompMatrix (fun i ↦ X i ω) mu * K_hat ω *
                ridgeCompMatrix (fun i ↦ X i ω) mu) *
              (ridgeCompMatrix (fun i ↦ X i ω) mu * K_hat ω *
                ridgeCompMatrix (fun i ↦ X i ω) mu + lam • 1)⁻¹).trace := by
        have hA_eq : A ω = ridgeProjMatrix (fun i ↦ X i ω) mu +
            ridgeCompMatrix (fun i ↦ X i ω) mu *
              (K_hat ω * (ridgeCompMatrix (fun i ↦ X i ω) mu * K_hat ω + lam • 1)⁻¹ *
                ridgeCompMatrix (fun i ↦ X i ω) mu) := by
          simp only [A, A_fn, K_hat, Matrix.mul_assoc]
        rw [hA_eq, traceEffectiveDim_def]
        exact h1
      exact h1'.trans (add_le_add le_rfl h2)
    have hK_tr_int := integrable_trace_kernelMatrix_filter (P := P) H M X hε.measurable_X hlam
    have hS_tr_int : Integrable (fun ω ↦ traceEffectiveDim mu (whSigma ω)) P := by
      have hX_e := fun i j ↦ measurable_designMatrix_entry hε.measurable_X i j
      have hS_e : ∀ j k, Measurable (fun ω ↦ whSigma ω j k) := fun j k ↦ by
        have heq : (fun ω ↦ whSigma ω j k) = fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
            designMatrix (fun l ↦ X l ω) i j * designMatrix (fun l ↦ X l ω) i k := by
          ext ω; simp [whSigma, ProbabilityTheory.gramMatrix_def, Matrix.mul_apply]
        rw [heq]
        exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ (hX_e i j).mul (hX_e i k))
      have hF_meas : Measurable (fun ω ↦ traceEffectiveDim mu (whSigma ω)) :=
        measurable_matrix_trace (measurable_matrix_mul_entry hS_e
          (measurable_matrix_inv_entry fun a b ↦ (hS_e a b).add measurable_const))
      refine Integrable.of_mem_Icc (0 : ℝ) (d : ℝ) hF_meas.aemeasurable (ae_of_all _ fun ω ↦ ?_)
      have hS_psd : (whSigma ω).PosSemidef :=
        (gramMatrix_posSemidef (designMatrix (fun i ↦ X i ω))).smul
          (inv_nonneg.mpr (Nat.cast_nonneg n))
      rw [traceEffectiveDim_def, trace_mul_add_smul_inv hS_psd hmu]
      refine ⟨Finset.sum_nonneg fun j _ ↦
        div_nonneg (sortedEig_nonneg hS_psd j) (by linarith [sortedEig_nonneg hS_psd j]), ?_⟩
      calc ∑ j : Fin d, sortedEig hS_psd.isHermitian.isSymm j /
            (sortedEig hS_psd.isHermitian.isSymm j + mu)
          ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            rw [div_le_one (by linarith [sortedEig_nonneg hS_psd j])]; linarith
        _ = (d : ℝ) := by simp
    have hA2_int : Integrable (fun ω ↦ ((A ω)ᵀ * A ω).trace) P := by
      have hm_A2 : Measurable (fun ω ↦ ((A ω)ᵀ * A ω).trace) :=
        measurable_matrix_trace (measurable_matrix_mul_entry
          (fun a b ↦ (hA_pi b a).comp (measurable_pi_iff.mpr hε.measurable_X))
          (fun a b ↦ (hA_pi a b).comp (measurable_pi_iff.mpr hε.measurable_X)))
      refine Integrable.of_mem_Icc (0 : ℝ) ((d : ℝ) + (n : ℝ)) hm_A2.aemeasurable
        (ae_of_all _ fun ω ↦ ?_)
      have hnn : 0 ≤ ((A ω)ᵀ * A ω).trace := by
        have heq : ((A ω)ᵀ * A ω).trace = ∑ i : Fin n, ∑ j : Fin n, A ω j i ^ 2 := by
          simp [Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply, sq]
        rw [heq]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hle : ((A ω)ᵀ * A ω).trace ≤ (d : ℝ) + (n : ℝ) := by
        refine (hpw ω).trans (add_le_add ?_ ?_)
        · have hS_psd : (whSigma ω).PosSemidef :=
            (gramMatrix_posSemidef (designMatrix (fun i ↦ X i ω))).smul
              (inv_nonneg.mpr (Nat.cast_nonneg n))
          rw [traceEffectiveDim_def, trace_mul_add_smul_inv hS_psd hmu]
          calc ∑ j : Fin d, sortedEig hS_psd.isHermitian.isSymm j /
                (sortedEig hS_psd.isHermitian.isSymm j + mu)
              ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                rw [div_le_one (by linarith [sortedEig_nonneg hS_psd j])]; linarith
            _ = (d : ℝ) := by simp
        · have hK_psd := kernelMatrix_posSemidef H (fun i ↦ X i ω)
          rw [trace_mul_add_smul_inv hK_psd hlam]
          calc ∑ i : Fin n, sortedEig hK_psd.isHermitian.isSymm i /
                (sortedEig hK_psd.isHermitian.isSymm i + lam)
              ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                rw [div_le_one (by linarith [sortedEig_nonneg hK_psd i])]; linarith
            _ = (n : ℝ) := by simp
      exact ⟨hnn, hle⟩
    have hS_exp := integral_traceEffectiveDim_sampleCov_le hn X hε.measurable_X hX_dist hX2 hmu
    have hK_exp := integral_trace_kernelMatrix_filter_le H hn M X hε.measurable_X hX_dist hlam
    have htr_exp : ∫ ω, ((A ω)ᵀ * A ω).trace ∂P ≤
        (∑ j : Fin d, sortedEig (popCovMatrix_isSymm hX2) j /
          (sortedEig (popCovMatrix_isSymm hX2) j + mu)) +
          (n : ℝ) * lam⁻¹ * kernelComplexity n M.μ lam ^ 2 := by
      calc ∫ ω, ((A ω)ᵀ * A ω).trace ∂P
          ≤ ∫ ω, (traceEffectiveDim mu (whSigma ω) +
              (K_hat ω * (K_hat ω + lam • 1)⁻¹).trace) ∂P :=
            integral_mono hA2_int (hS_tr_int.add hK_tr_int) hpw
        _ = (∫ ω, traceEffectiveDim mu (whSigma ω) ∂P) +
              ∫ ω, (K_hat ω * (K_hat ω + lam • 1)⁻¹).trace ∂P :=
            integral_add hS_tr_int hK_tr_int
        _ ≤ _ := add_le_add hS_exp hK_exp
    calc (σ ^ 2 / (n : ℝ)) * ∫ ω, ((A ω)ᵀ * A ω).trace ∂P
        ≤ (σ ^ 2 / (n : ℝ)) *
            ((∑ j : Fin d, sortedEig (popCovMatrix_isSymm hX2) j /
              (sortedEig (popCovMatrix_isSymm hX2) j + mu)) +
              (n : ℝ) * lam⁻¹ * kernelComplexity n M.μ lam ^ 2) :=
          mul_le_mul_of_nonneg_left htr_exp (by positivity)
      _ = σ ^ 2 *
            ((n : ℝ)⁻¹ * ∑ j : Fin d, sortedEig (popCovMatrix_isSymm hX2) j /
              (sortedEig (popCovMatrix_isSymm hX2) j + mu) +
              kernelComplexity n M.μ lam ^ 2 / lam) := by
          have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
          field_simp [hn0]
  have hbias_le : (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, v ω k ^ 2 ∂P ≤
      ⨅ p : EuclideanSpace ℝ (Fin d) × H,
        predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
          mu * ‖p.1‖ ^ 2 + lam * ‖p.2‖ ^ 2 := by
    refine le_ciInf fun p ↦ ?_
    let f_comb : ↥𝒳 → ℝ := fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x
    have hf_comb_mem : MemLp f_comb 2 ρ :=
      (memLp_linear_of_integrable_sq hX2 p.1).add (memLp_rkhs_of_mercer M p.2)
    have hv2_int : ∀ k, Integrable (fun ω ↦ v ω k ^ 2) P := fun k ↦
      ((hv_mem k).integrable_mul (hv_mem k)).congr (ae_of_all _ fun ω ↦ (sq (v ω k)).symm)
    have hsum_v2 : (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, v ω k ^ 2 ∂P =
        ∫ ω, (n : ℝ)⁻¹ * ∑ k : Fin n, v ω k ^ 2 ∂P := by
      rw [← integral_finsetSum _ fun k _ ↦ hv2_int k, ← integral_const_mul]
    have hpw_bias : ∀ ω, (n : ℝ)⁻¹ * ∑ k : Fin n, v ω k ^ 2 ≤
        fixedPredRisk (fun i ↦ X i ω) f_comb fStar0 + mu * ‖p.1‖ ^ 2 + lam * ‖p.2‖ ^ 2 :=
      fun ω ↦ by
        let pts := fun i ↦ X i ω
        let y0 : Fin n → ℝ := fun i ↦ fStar0 (pts i)
        let fLam := akrrRidgePred H pts y0 mu lam
        have hfit0 := akrrRidgePred_apply_sample H hn pts y0 mu lam
        have hv_eq : ∀ k, v ω k = fLam (pts k) - y0 k := fun k ↦ by
          have hk := congrFun hfit0 k
          change (A ω *ᵥ y0) k - y0 k = fLam (pts k) - y0 k
          have hk' : fLam (pts k) = (A ω *ᵥ y0) k := by
            simpa only [A, A_fn, pts, Matrix.mul_assoc] using hk
          rw [← hk']
        have hobj_eq : ∀ q : EuclideanSpace ℝ (Fin d) × H,
            fixedPredRisk pts (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), q.1⟫_ℝ + q.2 x) fStar0 +
              mu * ‖q.1‖ ^ 2 + lam * ‖q.2‖ ^ 2 = akrrRidgeObjective H pts y0 mu lam q.1 q.2 :=
          fun q ↦ by
            rw [fixedPredRisk_def, akrrRidgeObjective_def]
            congr 1; congr 1; congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        calc (n : ℝ)⁻¹ * ∑ k : Fin n, v ω k ^ 2
            = fixedPredRisk pts fLam fStar0 := by
              rw [fixedPredRisk_def]; simp_rw [hv_eq]; rfl
          _ ≤ fixedPredRisk pts fLam fStar0 + mu * ‖akrrRidgeAlpha H pts y0 mu lam‖ ^ 2 +
                lam * ‖akrrRidgeG H pts y0 mu lam‖ ^ 2 := by
              have h1 : 0 ≤ mu * ‖akrrRidgeAlpha H pts y0 mu lam‖ ^ 2 :=
                mul_nonneg hmu.le (sq_nonneg _)
              have h2 : 0 ≤ lam * ‖akrrRidgeG H pts y0 mu lam‖ ^ 2 :=
                mul_nonneg hlam.le (sq_nonneg _)
              linarith
          _ ≤ fixedPredRisk pts f_comb fStar0 + mu * ‖p.1‖ ^ 2 + lam * ‖p.2‖ ^ 2 := by
              change fixedPredRisk pts
                  (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), akrrRidgeAlpha H pts y0 mu lam⟫_ℝ +
                    akrrRidgeG H pts y0 mu lam x) fStar0 +
                  mu * ‖akrrRidgeAlpha H pts y0 mu lam‖ ^ 2 +
                  lam * ‖akrrRidgeG H pts y0 mu lam‖ ^ 2 ≤ _
              rw [hobj_eq (akrrRidgeAlpha H pts y0 mu lam, akrrRidgeG H pts y0 mu lam), hobj_eq p]
              exact isMinOn_akrrRidgeObjective H hn pts y0 hmu hlam (Set.mem_univ p)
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
    have h1_int :
        Integrable (fun ω ↦ fixedPredRisk (fun i ↦ X i ω) f_comb fStar0 + mu * ‖p.1‖ ^ 2) P :=
      hfix0_int.add (integrable_const _)
    calc (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, v ω k ^ 2 ∂P
        = ∫ ω, (n : ℝ)⁻¹ * ∑ k : Fin n, v ω k ^ 2 ∂P := hsum_v2
      _ ≤ ∫ ω, (fixedPredRisk (fun i ↦ X i ω) f_comb fStar0 +
            mu * ‖p.1‖ ^ 2 + lam * ‖p.2‖ ^ 2) ∂P :=
          integral_mono hv_sum_int (h1_int.add (integrable_const _)) hpw_bias
      _ = (∫ ω, fixedPredRisk (fun i ↦ X i ω) f_comb fStar0 ∂P) +
            mu * ‖p.1‖ ^ 2 + lam * ‖p.2‖ ^ 2 := by
          rw [integral_add h1_int (integrable_const (lam * ‖p.2‖ ^ 2)),
            integral_add hfix0_int (integrable_const (mu * ‖p.1‖ ^ 2)),
            integral_const, integral_const, smul_eq_mul, smul_eq_mul, measureReal_def,
            measure_univ, ENNReal.toReal_one, one_mul, one_mul]
      _ = predRisk P X (fun _ ↦ f_comb) fStar + mu * ‖p.1‖ ^ 2 + lam * ‖p.2‖ ^ 2 := by
          rw [hfix0_eq, hpred_congr]
  exact add_le_add hbias_le htr_le

/-- **Linear-model specialization of Theorem 5 (l. 792)**: under `fStar x = ⟪x, αStar⟫_ℝ`,
Theorem 5 yields `μ ‖αStar‖^2 + σ^2 (Tr(Σ) / (μ n) + R(λ)^2 / λ)` for all `μ, λ > 0`. -/
theorem akrrRidge_random_predRisk_linear_le (hn : 0 < n) (M : HasMercerDecomposition ρ H)
    {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {fStar : ↥𝒳 → ℝ} (αStar : EuclideanSpace ℝ (Fin d))
    (hlin : ∀ x : ↥𝒳, fStar x = ⟪(x : EuclideanSpace ℝ (Fin d)), αStar⟫_ℝ)
    {mu lam : ℝ} (hmu : 0 < mu) (hlam : 0 < lam) :
    predRisk P X
        (fun ω ↦ akrrRidgePred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) mu lam)
        fStar ≤
      mu * ‖αStar‖ ^ 2 +
        σ ^ 2 * ((popCovMatrix ρ).trace / (mu * (n : ℝ)) +
          kernelComplexity n M.μ lam ^ 2 / lam) := by
  have hfStar_mem : MemLp fStar 2 ρ := by
    have heq : fStar = fun x : ↥𝒳 ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), αStar⟫_ℝ := funext hlin
    rw [heq]
    exact memLp_linear_of_integrable_sq hX2 αStar
  have hthm5 := akrrRidge_random_predRisk_le H hn M hε hX_dist hfStar_mem hX2 hmu hlam
  have hbdd : BddBelow (Set.range fun p : EuclideanSpace ℝ (Fin d) × H ↦
      predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
        mu * ‖p.1‖ ^ 2 + lam * ‖p.2‖ ^ 2) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    have h1 : 0 ≤ predRisk P X
        (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar := by
      rw [predRisk_def]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    have h2 : 0 ≤ mu * ‖p.1‖ ^ 2 := mul_nonneg hmu.le (sq_nonneg _)
    have h3 : 0 ≤ lam * ‖p.2‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
    linarith
  have hbias0 : (⨅ p : EuclideanSpace ℝ (Fin d) × H,
      predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
        mu * ‖p.1‖ ^ 2 + lam * ‖p.2‖ ^ 2) ≤ mu * ‖αStar‖ ^ 2 := by
    calc (⨅ p : EuclideanSpace ℝ (Fin d) × H,
          predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
            mu * ‖p.1‖ ^ 2 + lam * ‖p.2‖ ^ 2)
        ≤ predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), αStar⟫_ℝ + (0 : H) x) fStar +
            mu * ‖αStar‖ ^ 2 + lam * ‖(0 : H)‖ ^ 2 := ciInf_le hbdd (αStar, 0)
      _ = mu * ‖αStar‖ ^ 2 := by
          have hz : predRisk P X
              (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), αStar⟫_ℝ + (0 : H) x) fStar = 0 := by
            rw [predRisk_def]
            have h0 : ∀ x : ↥𝒳, (0 : H) x = 0 := fun x ↦ by rw [← RKHS.eval_apply, map_zero]
            simp [hlin, h0]
          rw [hz]; simp
  have hS_psd := popCovMatrix_posSemidef hX2
  have htr_sum : (n : ℝ)⁻¹ * ∑ j : Fin d, sortedEig (popCovMatrix_isSymm hX2) j /
        (sortedEig (popCovMatrix_isSymm hX2) j + mu) ≤
      (popCovMatrix ρ).trace / (mu * (n : ℝ)) := by
    have hsum_le : ∑ j : Fin d, sortedEig (popCovMatrix_isSymm hX2) j /
          (sortedEig (popCovMatrix_isSymm hX2) j + mu) ≤
        mu⁻¹ * (popCovMatrix ρ).trace := by
      have htr_eq : (popCovMatrix ρ).trace =
          ∑ j : Fin d, sortedEig (popCovMatrix_isSymm hX2) j := by
        have hid := trace_cfc_eq_sum_sortedEig (popCovMatrix_isSymm hX2) (f := fun t ↦ t)
        simpa only [cfc_id' ℝ (popCovMatrix ρ) hS_psd.isHermitian.isSelfAdjoint] using hid
      rw [htr_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hnn := sortedEig_nonneg hS_psd j
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hmu (by linarith)) hnn
    calc (n : ℝ)⁻¹ * ∑ j : Fin d, sortedEig (popCovMatrix_isSymm hX2) j /
            (sortedEig (popCovMatrix_isSymm hX2) j + mu)
        ≤ (n : ℝ)⁻¹ * (mu⁻¹ * (popCovMatrix ρ).trace) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = (popCovMatrix ρ).trace / (mu * (n : ℝ)) := by ring
  calc predRisk P X
        (fun ω ↦ akrrRidgePred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) mu lam) fStar
      ≤ mu * ‖αStar‖ ^ 2 +
          σ ^ 2 *
            ((n : ℝ)⁻¹ * ∑ j : Fin d, sortedEig (popCovMatrix_isSymm hX2) j /
              (sortedEig (popCovMatrix_isSymm hX2) j + mu) +
              kernelComplexity n M.μ lam ^ 2 / lam) :=
        hthm5.trans (add_le_add hbias0 le_rfl)
    _ ≤ mu * ‖αStar‖ ^ 2 +
          σ ^ 2 * ((popCovMatrix ρ).trace / (mu * (n : ℝ)) +
            kernelComplexity n M.μ lam ^ 2 / lam) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add htr_sum le_rfl) (sq_nonneg σ))

/-- **Standard ridge rate reduction (l. 792)**: whenever `R(λ)^2 / λ ≤ Tr(Σ) / (μ n)`,
Ridge-regularized AKRR satisfies `μ ‖α*‖^2 + 2 σ^2 Tr(Σ) / (μ n)`. -/
theorem akrrRidge_random_predRisk_linear_ridge_rate (hn : 0 < n)
    (M : HasMercerDecomposition ρ H) {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {fStar : ↥𝒳 → ℝ} (αStar : EuclideanSpace ℝ (Fin d))
    (hlin : ∀ x : ↥𝒳, fStar x = ⟪(x : EuclideanSpace ℝ (Fin d)), αStar⟫_ℝ)
    {mu lam : ℝ} (hmu : 0 < mu) (hlam : 0 < lam)
    (hlam_bd : kernelComplexity n M.μ lam ^ 2 / lam ≤ (popCovMatrix ρ).trace / (mu * (n : ℝ))) :
    predRisk P X
        (fun ω ↦ akrrRidgePred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) mu lam)
        fStar ≤
      mu * ‖αStar‖ ^ 2 + 2 * σ ^ 2 * (popCovMatrix ρ).trace / (mu * (n : ℝ)) := by
  have h1 := akrrRidge_random_predRisk_linear_le H hn M hε hX_dist hX2 αStar hlin hmu hlam
  calc predRisk P X
        (fun ω ↦ akrrRidgePred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) mu lam) fStar
      ≤ mu * ‖αStar‖ ^ 2 +
          σ ^ 2 * ((popCovMatrix ρ).trace / (mu * (n : ℝ)) +
            (popCovMatrix ρ).trace / (mu * (n : ℝ))) :=
        h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlam_bd)
          (sq_nonneg σ)))
    _ = mu * ‖αStar‖ ^ 2 + 2 * σ ^ 2 * (popCovMatrix ρ).trace / (mu * (n : ℝ)) := by ring

/-- When `Tr(Σ) > 0`, for all sufficiently large `λ`, Ridge-regularized AKRR attains the
standard ridge rate `μ ‖α*‖^2 + 2 σ^2 Tr(Σ) / (μ n)` under a linear model. -/
theorem exists_lam_akrrRidge_random_predRisk_linear_ridge_rate (hn : 0 < n)
    (M : HasMercerDecomposition ρ H) {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    (htr_pos : 0 < (popCovMatrix ρ).trace)
    {fStar : ↥𝒳 → ℝ} (αStar : EuclideanSpace ℝ (Fin d))
    (hlin : ∀ x : ↥𝒳, fStar x = ⟪(x : EuclideanSpace ℝ (Fin d)), αStar⟫_ℝ)
    {mu : ℝ} (hmu : 0 < mu) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀,
      predRisk P X
          (fun ω ↦ akrrRidgePred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) mu lam)
          fStar ≤
        mu * ‖αStar‖ ^ 2 + 2 * σ ^ 2 * (popCovMatrix ρ).trace / (mu * (n : ℝ)) := by
  let S : ℝ := ∑' j : ℕ, M.μ j
  refine ⟨max 1 (mu * S / (popCovMatrix ρ).trace), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlam)
  have hlam_ge : mu * S / (popCovMatrix ρ).trace ≤ lam := (le_max_right _ _).trans hlam
  have hR_bd : kernelComplexity n M.μ lam ^ 2 / lam ≤ (popCovMatrix ρ).trace / (mu * (n : ℝ)) := by
    have hsum_le : ∑' j : ℕ, min lam (M.μ j) ≤ S :=
      (summable_min_eigenvalue M.mu_nonneg M.summable_mu hlam_pos.le).tsum_le_tsum
        (fun _ ↦ min_le_right _ _) M.summable_mu
    rw [kernelComplexity_sq M.mu_nonneg hlam_pos.le]
    have h1 : ((n : ℝ)⁻¹ * ∑' j : ℕ, min lam (M.μ j)) / lam ≤ ((n : ℝ)⁻¹ * S) / lam :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))) hlam_pos.le
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2 : ((n : ℝ)⁻¹ * S) / lam ≤ (popCovMatrix ρ).trace / (mu * (n : ℝ)) := by
      rw [div_le_div_iff₀ hlam_pos (mul_pos hmu hn_pos)]
      have hS_bd : mu * S ≤ (popCovMatrix ρ).trace * lam := (div_le_iff₀' htr_pos).mp hlam_ge
      calc ((n : ℝ)⁻¹ * S) * (mu * (n : ℝ)) = mu * S := by field_simp [hn_pos.ne']
        _ ≤ (popCovMatrix ρ).trace * lam := hS_bd
    exact h1.trans h2
  exact akrrRidge_random_predRisk_linear_ridge_rate H hn M hε hX_dist hX2 αStar hlin hmu
    hlam_pos hR_bd

end RandomDesignRidgeTheorems

end Papers.arxiv_2605_11806
