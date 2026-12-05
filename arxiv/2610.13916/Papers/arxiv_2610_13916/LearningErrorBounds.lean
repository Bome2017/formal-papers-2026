module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, Luc Brogat-Motte, Silvia
   Villa, Lorenzo Rosasco, "Markov Chain Convergence in Kernel-Induced Geometry",
   arXiv:2610.13916 (v1), https://arxiv.org/abs/2610.13916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13916.LearningStochasticBound

import Mathlib.Analysis.Normed.Ring.Units

/-!
# Non-Asymptotic Error Bounds for Trajectory Kernel Ridge Regression

This module completes Section 4 (`learning_guarantees.tex`) and Appendix D.1
(`error_bounds_proof.tex`) of Kachaiev, Brogat-Motte, Villa, and Rosasco (`arXiv:2610.13916v1`),
combining the stability and stochastic residual bounds from
`Papers.arxiv_2610_13916.LearningStochasticBound` to prove `prop:krr-error-bound` and the
asymptotic correction-domination remark.

## Main declarations

- `stronglyMeasurable_trajKRREstimator`: strong measurability of `η ↦ trajKRREstimator H η resp T`.
- `krrErrorBound`, `krrErrorBound_def`, `krrErrorBound_eq_two_mul`, `krrErrorBound_nonneg`.
- `measureReal_norm_trajKRREstimator_sub_gt_le`, `le_measureReal_norm_trajKRREstimator_sub_le`:
  high-probability $L^2(\pi)$ error bound (`prop:krr-error-bound`, `eq:error-bound-final`).
- `measureReal_excessRisk_trajKRREstimator_gt_le`,
  `le_measureReal_excessRisk_trajKRREstimator_le`: squared excess-risk forms.
- `tendsto_correction_div_leading_zero`, `tendsto_effectiveDim_correction_div_leading_zero`:
  asymptotic domination of the $T^{-3/4}$ Bernstein correction (`error_bounds_proof.tex:300-310`).

## Source correspondence

- `learning_guarantees.tex`:
  - `\label{prop:krr-error-bound}`, `\label{eq:error-bound-final}`:
    `krrErrorBound`, `measureReal_norm_trajKRREstimator_sub_gt_le`,
    `le_measureReal_norm_trajKRREstimator_sub_le`, `measureReal_excessRisk_trajKRREstimator_gt_le`,
    `le_measureReal_excessRisk_trajKRREstimator_le`.
- `error_bounds_proof.tex`:
  - Lines 275–297 (`\label{eq:error-bound-final-app}`):
    `measureReal_norm_trajKRREstimator_sub_gt_le`.
  - Sharpness remark (lines 300–310):
    `tendsto_correction_div_leading_zero`, `tendsto_effectiveDim_correction_div_leading_zero`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Finset InnerProductSpace ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2610_13916

open MeasureTheory

/-! ### 4. Measurability of the KRR estimator, `prop:krr-error-bound`, and sharpness remark -/

section MainErrorBound

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]

/-- Path-space strong measurability of the trajectory KRR estimator
$\eta \mapsto \hat{w}_\lambda(\eta)$. -/
theorem stronglyMeasurable_trajKRREstimator (hϕ : StronglyMeasurable (rkhsFeature H))
    {resp : X → ℝ} (hresp : Measurable resp) (T : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    StronglyMeasurable fun η : ℕ → X ↦ trajKRREstimator H η resp T hlam := by
  let L := TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
    ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H)
  have hL (S : TauCeti.HilbertSchmidtOp ℝ H H) : L S = S.toContinuousLinearMap :=
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply S
  have hcov_eq (η : ℕ → X) :
      trajEmpiricalCov H η T = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, L (covFeature H (η t)) := by
    rw [trajEmpiricalCov_def, RKHS.empiricalCovOp_def]
    simp only [trajInputs_apply]
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ (RKHS.kerFun H (η t)).comp (RKHS.eval H (η t)))]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hL, toContinuousLinearMap_covFeature]
  have hcov_sm : StronglyMeasurable fun η : ℕ → X ↦ trajEmpiricalCov H η T := by
    simp_rw [hcov_eq]
    have hsum : StronglyMeasurable fun η : ℕ → X ↦
        ∑ t ∈ Finset.range T, L (covFeature H (η t)) := by
      have hfn : (fun η : ℕ → X ↦ ∑ t ∈ Finset.range T, L (covFeature H (η t))) =
          ∑ t ∈ Finset.range T, fun η : ℕ → X ↦ L (covFeature H (η t)) := by ext η; simp
      rw [hfn]
      exact Finset.stronglyMeasurable_sum _ fun t _ ↦
        L.continuous.comp_stronglyMeasurable
          ((stronglyMeasurable_covFeature H hϕ).comp_measurable (measurable_pi_apply t))
    exact hsum.const_smul (T : ℝ)⁻¹
  let A : (ℕ → X) → (H →L[ℝ] H) := fun η ↦ trajEmpiricalCov H η T + lam • (1 : H →L[ℝ] H)
  have hA_sm : StronglyMeasurable A := hcov_sm.add stronglyMeasurable_const
  let unitA (η : ℕ → X) : (H →L[ℝ] H)ˣ :=
    let R := RKHS.empiricalResolvent H (trajInputs η T) hlam
    { val := R.toContinuousLinearMap
      inv := R.symm.toContinuousLinearMap
      val_inv := ContinuousLinearMap.ext fun v ↦ R.apply_symm_apply v
      inv_val := ContinuousLinearMap.ext fun v ↦ R.symm_apply_apply v }
  have hunitA_val (η : ℕ → X) : (unitA η : H →L[ℝ] H) = A η := by
    ext v
    simp only [unitA, ContinuousLinearEquiv.coe_coe, RKHS.empiricalResolvent_apply, A,
      add_apply, smul_apply, trajEmpiricalCov_def]
    rfl
  have hinv_eq (η : ℕ → X) : Ring.inverse (A η) =
      (RKHS.empiricalResolvent H (trajInputs η T) hlam).symm.toContinuousLinearMap := by
    rw [← hunitA_val η, Ring.inverse_unit]
    rfl
  have hinv_sm : StronglyMeasurable fun η : ℕ → X ↦ Ring.inverse (A η) := by
    refine ⟨fun n ↦ (hA_sm.approx n).map Ring.inverse, fun η ↦ ?_⟩
    have hcont : ContinuousAt Ring.inverse (A η) := by
      rw [← hunitA_val η]
      exact NormedRing.inverse_continuousAt (unitA η)
    exact hcont.tendsto.comp (hA_sm.tendsto_approx η)
  have hrhs_sm : StronglyMeasurable fun η : ℕ → X ↦ trajEmpiricalRHS H η resp T := by
    simp_rw [trajEmpiricalRHS_eq_sum]
    have hsum : StronglyMeasurable fun η : ℕ → X ↦
        ∑ t ∈ Finset.range T, resp (η (t + 1)) • rkhsFeature H (η t) := by
      have hfn : (fun η : ℕ → X ↦
            ∑ t ∈ Finset.range T, resp (η (t + 1)) • rkhsFeature H (η t)) =
          ∑ t ∈ Finset.range T, fun η : ℕ → X ↦
            resp (η (t + 1)) • rkhsFeature H (η t) := by ext η; simp
      rw [hfn]
      refine Finset.stronglyMeasurable_sum _ fun t _ ↦ ?_
      exact (hresp.comp (measurable_pi_apply (t + 1))).stronglyMeasurable.smul
        (hϕ.comp_measurable (measurable_pi_apply t))
    exact hsum.const_smul (T : ℝ)⁻¹
  have hest_eq : (fun η : ℕ → X ↦ trajKRREstimator H η resp T hlam) =
      fun η ↦ (Ring.inverse (A η)) (trajEmpiricalRHS H η resp T) := by
    ext η
    rw [trajKRREstimator_eq_empiricalResolvent_symm, hinv_eq]
    rfl
  rw [hest_eq]
  exact (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable (hinv_sm.prodMk hrhs_sm)

/-- Explicit finite-sample $L^2(\pi)$ error bound appearing in \eqref{eq:error-bound-final} with
$L_\delta = \log(8 / \delta)$. -/
def krrErrorBound (r G_star sigma kappa tau_rel effDim lam M L_delta : ℝ) (T : ℕ) : ℝ :=
  2 * lam ^ r * G_star +
    2 * sigma * Real.sqrt (2 * effDim * L_delta / T) +
    4 * sigma * (kappa ^ 2 * tau_rel * effDim / lam) ^ (1 / 4 : ℝ) *
      L_delta ^ (3 / 4 : ℝ) / (T : ℝ) ^ (3 / 4 : ℝ) +
    4 * Real.sqrt (5 * tau_rel) * sigma * kappa * L_delta / (Real.sqrt lam * T) +
    4 * kappa * M * L_delta / (3 * Real.sqrt lam * T)

theorem krrErrorBound_def (r G_star sigma kappa tau_rel effDim lam M L_delta : ℝ) (T : ℕ) :
    krrErrorBound r G_star sigma kappa tau_rel effDim lam M L_delta T =
      2 * lam ^ r * G_star +
        2 * sigma * Real.sqrt (2 * effDim * L_delta / T) +
        4 * sigma * (kappa ^ 2 * tau_rel * effDim / lam) ^ (1 / 4 : ℝ) *
          L_delta ^ (3 / 4 : ℝ) / (T : ℝ) ^ (3 / 4 : ℝ) +
        4 * Real.sqrt (5 * tau_rel) * sigma * kappa * L_delta / (Real.sqrt lam * T) +
        4 * kappa * M * L_delta / (3 * Real.sqrt lam * T) := by rfl

theorem krrErrorBound_eq_two_mul (r G_star sigma kappa tau_rel effDim lam M L_delta : ℝ) (T : ℕ) :
    krrErrorBound r G_star sigma kappa tau_rel effDim lam M L_delta T =
      2 * lam ^ r * G_star +
        2 * krrStochasticErrorBound sigma kappa tau_rel effDim lam M L_delta T := by
  rw [krrErrorBound_def, krrStochasticErrorBound_def]
  ring

theorem krrErrorBound_nonneg {r G_star sigma kappa tau_rel effDim lam M L_delta : ℝ}
    (hG : 0 ≤ G_star) (hsigma : 0 ≤ sigma) (hκ : 0 ≤ kappa) (hτ : 0 ≤ tau_rel)
    (heff : 0 ≤ effDim) (hlam : 0 < lam) (hM : 0 ≤ M) (hL : 0 ≤ L_delta) (T : ℕ) :
    0 ≤ krrErrorBound r G_star sigma kappa tau_rel effDim lam M L_delta T := by
  rw [krrErrorBound_eq_two_mul]
  have hstoch := krrStochasticErrorBound_nonneg hsigma hκ hτ heff hlam hM hL T
  positivity

private lemma toLp_oneStepTarget_eq_rkhsToL2 {P : Kernel X X} {π : Measure X} {resp : X → ℝ}
    (hϕ : StronglyMeasurable (rkhsFeature H)) (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π)
    {w_star : H} (hw_star : oneStepTarget P resp =ᵐ[π] ⇑w_star)
    (hf_star : MemLp (oneStepTarget P resp) 2 π) :
    hf_star.toLp (oneStepTarget P resp) = rkhsToL2 H π w_star := by
  refine Lp.ext (hf_star.coeFn_toLp.trans ?_)
  exact hw_star.trans (coeFn_rkhsToL2 H hϕ hϕ_l2 w_star).symm

private lemma toLp_coe_rkhs_eq_rkhsToL2 {π : Measure X}
    (hϕ : StronglyMeasurable (rkhsFeature H)) (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π)
    (w : H) (hw_mem : MemLp (⇑w) 2 π) :
    hw_mem.toLp (⇑w) = rkhsToL2 H π w :=
  Lp.ext (hw_mem.coeFn_toLp.trans (coeFn_rkhsToL2 H hϕ hϕ_l2 w).symm)

private lemma norm_rkhsToL2_trajKRREstimator_sub_eq_sqrt_covOp {P : Kernel X X} {π : Measure X}
    (hϕ : StronglyMeasurable (rkhsFeature H)) (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π)
    (X_traj : ℕ → X) (resp : X → ℝ) (T : ℕ) {lam : ℝ} (hlam : 0 < lam) {w_star : H}
    (hw_star : oneStepTarget P resp =ᵐ[π] ⇑w_star)
    (hf_star : MemLp (oneStepTarget P resp) 2 π) :
    ‖rkhsToL2 H π (trajKRREstimator H X_traj resp T hlam) -
        hf_star.toLp (oneStepTarget P resp)‖ =
      ‖CFC.sqrt (RKHS.covOp H π) (trajKRREstimator H X_traj resp T hlam - w_star)‖ := by
  rw [toLp_oneStepTarget_eq_rkhsToL2 H hϕ hϕ_l2 hw_star hf_star, ← map_sub]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_rkhsToL2_sq H hϕ hϕ_l2, ← integral_trajKRREstimator_sub_sq H hϕ hϕ_l2 X_traj resp T
    hlam w_star]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hsub : (trajKRREstimator H X_traj resp T hlam - w_star) x =
      trajKRREstimator H X_traj resp T hlam x - w_star x := by
    rw [← RKHS.eval_apply, map_sub, RKHS.eval_apply, RKHS.eval_apply]
  dsimp only
  rw [hsub]

private lemma measurable_norm_rkhsToL2_trajKRREstimator_sub {P : Kernel X X} {π : Measure X}
    (hϕ : StronglyMeasurable (rkhsFeature H)) (resp : X → ℝ) (hresp : Measurable resp)
    (T : ℕ) {lam : ℝ} (hlam : 0 < lam) (hf_star : MemLp (oneStepTarget P resp) 2 π) :
    Measurable fun η : ℕ → X ↦
      ‖rkhsToL2 H π (trajKRREstimator H η resp T hlam) - hf_star.toLp (oneStepTarget P resp)‖ :=
  (((rkhsToL2 H π).continuous.comp_stronglyMeasurable
    (stronglyMeasurable_trajKRREstimator H hϕ hresp T hlam)).sub
    stronglyMeasurable_const).norm.measurable

/-- **Non-asymptotic $L^2(\pi)$ error bound (`prop:krr-error-bound`, `eq:error-bound-final`)**:
under `KRRMarkovAssumptions`, `KRRFeatureAssumptions`, and `KRRLearningAssumptions`, whenever
`T ≥ max { 1, krrSampleLowerBound ... }`, with probability at least `1 - δ` the tail event
`{ω | krrErrorBound ... < ‖f̂_λ - f_★‖_{L²(π)}}` has measure at most `δ`. -/
theorem measureReal_norm_trajKRREstimator_sub_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {r B b : ℝ} {w_star g_star : H} (hlearn : KRRLearningAssumptions H P π resp r B b w_star g_star)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    {T : ℕ} (hT : 1 ≤ T) {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT_lb :
      krrSampleLowerBound κ ρ_α κ_α α (markovRelaxationTime P hmarkov.invariant)
          ((RKHS.covOp H π).effectiveDim
            (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le)
            hlam)
          lam δ ≤
        (T : ℝ)) :
    let τ_rel := markovRelaxationTime P hmarkov.invariant
    let effDim := (RKHS.covOp H π).effectiveDim
      (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le) hlam
    let L_δ := Real.log (8 / δ)
    let hf_star := memLp_oneStepTarget hmarkov.invariant hmarkov.measurable_resp hmarkov.memLp_resp
    μ.real {ω |
      krrErrorBound r ‖g_star‖ sigma κ τ_rel effDim lam M L_δ T <
        ‖rkhsToL2 H π (trajKRREstimator H (fun n ↦ Y n ω) resp T hlam) -
          hf_star.toLp (oneStepTarget P resp)‖} ≤ δ := by
  intro τ_rel effDim L_δ hf_star
  have hϕ_l2 := memLp_norm_rkhsFeature_of_norm_le (π := π) H
    hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  have hcov :=
    isPositive_covOp_of_norm_le (π := π) H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  have hstab := measureReal_norm_precondCovFluct_gt_half_le H hmarkov hfeat hY hT hlam hδ0 hδ1
    hT_lb
  have hstoch := measureReal_norm_precondEmpiricalResidual_gt_half_le H hmarkov hfeat
    hlearn.wellSpecified hY hT hlam hδ0 hδ1
  have hreg : lam * ‖regInvSqrt (RKHS.covOp H π) lam w_star‖ ≤ lam ^ r * ‖g_star‖ := by
    rw [hlearn.source_eq]
    exact mul_norm_regInvSqrt_posOpPow_le hcov hlam hlearn.r_ge_half hlearn.r_le_one g_star
  let E_stab : Set Ω := {ω | 1 / 2 < ‖precondCovFluct H π (fun n ↦ Y n ω) T lam‖}
  let E_stoch : Set Ω := {ω |
    krrStochasticErrorBound sigma κ τ_rel effDim lam M L_δ T <
      ‖regInvSqrt (RKHS.covOp H π) lam
        (trajEmpiricalRHS H (fun n ↦ Y n ω) resp T -
          trajEmpiricalCov H (fun n ↦ Y n ω) T w_star)‖}
  have hsub : {ω |
      krrErrorBound r ‖g_star‖ sigma κ τ_rel effDim lam M L_δ T <
        ‖rkhsToL2 H π (trajKRREstimator H (fun n ↦ Y n ω) resp T hlam) -
          hf_star.toLp (oneStepTarget P resp)‖} ⊆ E_stab ∪ E_stoch := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, E_stab, E_stoch] at hnot
    obtain ⟨hΔ_le, hres_le⟩ := hnot
    have hnorm_eq := norm_rkhsToL2_trajKRREstimator_sub_eq_sqrt_covOp H
      hfeat.stronglyMeasurable_feature hϕ_l2 (fun n ↦ Y n ω) resp T hlam hlearn.wellSpecified
      hf_star
    have hdec := norm_sqrt_covOp_trajKRREstimator_sub_le H hcov (fun n ↦ Y n ω) resp T hlam w_star
    have hK := norm_krrStabilityOp_le_two H hcov (fun n ↦ Y n ω) T hlam hΔ_le
    have hsum_le :
        ‖regInvSqrt (RKHS.covOp H π) lam
            (trajEmpiricalRHS H (fun n ↦ Y n ω) resp T -
              trajEmpiricalCov H (fun n ↦ Y n ω) T w_star)‖ +
          lam * ‖regInvSqrt (RKHS.covOp H π) lam w_star‖ ≤
        krrStochasticErrorBound sigma κ τ_rel effDim lam M L_δ T + lam ^ r * ‖g_star‖ :=
      add_le_add hres_le hreg
    have hsum_nn :
        0 ≤ ‖regInvSqrt (RKHS.covOp H π) lam
              (trajEmpiricalRHS H (fun n ↦ Y n ω) resp T -
                trajEmpiricalCov H (fun n ↦ Y n ω) T w_star)‖ +
            lam * ‖regInvSqrt (RKHS.covOp H π) lam w_star‖ := by positivity
    have hmul_le := mul_le_mul hK hsum_le hsum_nn zero_le_two
    have hbound :
        ‖rkhsToL2 H π (trajKRREstimator H (fun n ↦ Y n ω) resp T hlam) -
            hf_star.toLp (oneStepTarget P resp)‖ ≤
          krrErrorBound r ‖g_star‖ sigma κ τ_rel effDim lam M L_δ T := by
      rw [hnorm_eq]
      refine hdec.trans (hmul_le.trans_eq ?_)
      rw [krrErrorBound_eq_two_mul]; ring
    rw [Set.mem_ofPred_eq] at hω
    exact absurd hω hbound.not_gt
  have hunion := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le E_stab E_stoch)
  linarith

/-- Complementary high-probability form ($1 - \delta \le \mathbb{P}(\dots)$) of
`measureReal_norm_trajKRREstimator_sub_gt_le`. -/
theorem le_measureReal_norm_trajKRREstimator_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {r B b : ℝ} {w_star g_star : H} (hlearn : KRRLearningAssumptions H P π resp r B b w_star g_star)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    {T : ℕ} (hT : 1 ≤ T) {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT_lb :
      krrSampleLowerBound κ ρ_α κ_α α (markovRelaxationTime P hmarkov.invariant)
          ((RKHS.covOp H π).effectiveDim
            (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le)
            hlam)
          lam δ ≤
        (T : ℝ)) :
    let τ_rel := markovRelaxationTime P hmarkov.invariant
    let effDim := (RKHS.covOp H π).effectiveDim
      (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le) hlam
    let L_δ := Real.log (8 / δ)
    let hf_star := memLp_oneStepTarget hmarkov.invariant hmarkov.measurable_resp hmarkov.memLp_resp
    1 - δ ≤ μ.real {ω |
      ‖rkhsToL2 H π (trajKRREstimator H (fun n ↦ Y n ω) resp T hlam) -
          hf_star.toLp (oneStepTarget P resp)‖ ≤
        krrErrorBound r ‖g_star‖ sigma κ τ_rel effDim lam M L_δ T} := by
  intro τ_rel effDim L_δ hf_star
  let B_err := krrErrorBound r ‖g_star‖ sigma κ τ_rel effDim lam M L_δ T
  let E : Set (ℕ → X) := {η | B_err <
    ‖rkhsToL2 H π (trajKRREstimator H η resp T hlam) - hf_star.toLp (oneStepTarget P resp)‖}
  have hE : MeasurableSet E := measurableSet_Ioi.preimage
    (measurable_norm_rkhsToL2_trajKRREstimator_sub H hfeat.stronglyMeasurable_feature resp
      hmarkov.measurable_resp T hlam hf_star)
  have hgt := measureReal_norm_trajKRREstimator_sub_gt_le H hmarkov hfeat hlearn hY hT hlam hδ0 hδ1
    hT_lb
  have hpre_gt : {ω | B_err <
      ‖rkhsToL2 H π (trajKRREstimator H (fun n ↦ Y n ω) resp T hlam) -
        hf_star.toLp (oneStepTarget P resp)‖} = (fun ω n ↦ Y n ω) ⁻¹' E := rfl
  have hpre_le : {ω | ‖rkhsToL2 H π (trajKRREstimator H (fun n ↦ Y n ω) resp T hlam) -
        hf_star.toLp (oneStepTarget P resp)‖ ≤ B_err} =
      (fun ω n ↦ Y n ω) ⁻¹' Eᶜ := by
    ext ω; simp [E, not_lt]
  have hgt' : μ.real ((fun ω n ↦ Y n ω) ⁻¹' E) ≤ δ := hgt
  have hmap_gt : μ.real ((fun ω n ↦ Y n ω) ⁻¹' E) = (markovChainLaw π P).real E := by
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hY.aemeasurable hE, hY.map_eq]
  have hmap_le : μ.real ((fun ω n ↦ Y n ω) ⁻¹' Eᶜ) = (markovChainLaw π P).real Eᶜ := by
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hY.aemeasurable hE.compl, hY.map_eq]
  rw [hmap_gt] at hgt'
  rw [hpre_le, hmap_le, measureReal_compl hE, probReal_univ]
  linarith

private lemma excessRisk_trajKRREstimator_eq_norm_sq {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} [IsProbabilityMeasure π] {resp : X → ℝ} {M sigma : ℝ}
    (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    (X_traj : ℕ → X) (T : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    let hf_star := memLp_oneStepTarget hmarkov.invariant hmarkov.measurable_resp hmarkov.memLp_resp
    populationRisk P π resp ⇑(trajKRREstimator H X_traj resp T hlam) -
        populationRisk P π resp (oneStepTarget P resp) =
      ‖rkhsToL2 H π (trajKRREstimator H X_traj resp T hlam) -
        hf_star.toLp (oneStepTarget P resp)‖ ^ 2 := by
  intro hf_star
  have hϕ_l2 := memLp_norm_rkhsFeature_of_norm_le (π := π) H
    hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  have hw_mem := memLp_rkhs_coe H hfeat.stronglyMeasurable_feature hϕ_l2
    (trajKRREstimator H X_traj resp T hlam)
  rw [populationRisk_sub_oneStepTarget_eq_norm_toLp_sq hmarkov.invariant hmarkov.measurable_resp
    hmarkov.memLp_resp hw_mem,
    toLp_coe_rkhs_eq_rkhsToL2 H hfeat.stronglyMeasurable_feature hϕ_l2 _ hw_mem]

/-- **Excess-risk tail form of `prop:krr-error-bound`**: under the hypotheses of
`measureReal_norm_trajKRREstimator_sub_gt_le`, the event that
`populationRisk P π resp (⇑(trajKRREstimator ...)) - populationRisk P π resp (oneStepTarget P resp)`
exceeds `(krrErrorBound ...) ^ 2` has probability at most `δ`. -/
theorem measureReal_excessRisk_trajKRREstimator_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {r B b : ℝ} {w_star g_star : H} (hlearn : KRRLearningAssumptions H P π resp r B b w_star g_star)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    {T : ℕ} (hT : 1 ≤ T) {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT_lb :
      krrSampleLowerBound κ ρ_α κ_α α (markovRelaxationTime P hmarkov.invariant)
          ((RKHS.covOp H π).effectiveDim
            (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le)
            hlam)
          lam δ ≤
        (T : ℝ)) :
    let τ_rel := markovRelaxationTime P hmarkov.invariant
    let effDim := (RKHS.covOp H π).effectiveDim
      (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le) hlam
    let L_δ := Real.log (8 / δ)
    μ.real {ω |
      krrErrorBound r ‖g_star‖ sigma κ τ_rel effDim lam M L_δ T ^ 2 <
        populationRisk P π resp ⇑(trajKRREstimator H (fun n ↦ Y n ω) resp T hlam) -
          populationRisk P π resp (oneStepTarget P resp)} ≤ δ := by
  intro τ_rel effDim L_δ
  have hnorm := measureReal_norm_trajKRREstimator_sub_gt_le H hmarkov hfeat hlearn hY hT hlam
    hδ0 hδ1 hT_lb
  have hcov :=
    isPositive_covOp_of_norm_le (π := π) H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  have hL_nn : 0 ≤ L_δ := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hB_nn : 0 ≤ krrErrorBound r ‖g_star‖ sigma κ τ_rel effDim lam M L_δ T :=
    krrErrorBound_nonneg (norm_nonneg _) hmarkov.sigma_nonneg hfeat.kappa_nonneg
      (markovRelaxationTime_pos hmarkov.spectralGap).le
      (ContinuousLinearMap.effectiveDim_nonneg _ hcov hlam) hlam hmarkov.M_nonneg hL_nn T
  have hsub : {ω |
      krrErrorBound r ‖g_star‖ sigma κ τ_rel effDim lam M L_δ T ^ 2 <
        populationRisk P π resp ⇑(trajKRREstimator H (fun n ↦ Y n ω) resp T hlam) -
          populationRisk P π resp (oneStepTarget P resp)} ⊆
      {ω |
        krrErrorBound r ‖g_star‖ sigma κ τ_rel effDim lam M L_δ T <
          ‖rkhsToL2 H π (trajKRREstimator H (fun n ↦ Y n ω) resp T hlam) -
            (memLp_oneStepTarget hmarkov.invariant hmarkov.measurable_resp
              hmarkov.memLp_resp).toLp (oneStepTarget P resp)‖} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, excessRisk_trajKRREstimator_eq_norm_sq H hmarkov hfeat] at hω
    rw [Set.mem_ofPred_eq]
    dsimp only [τ_rel, effDim, L_δ] at hB_nn hω ⊢
    exact (sq_lt_sq₀ hB_nn (norm_nonneg _)).mp hω
  exact (measureReal_mono hsub).trans hnorm

/-- Complementary high-probability excess-risk form ($1 - \delta \le \mathbb{P}(\dots)$) of
`prop:krr-error-bound`. -/
theorem le_measureReal_excessRisk_trajKRREstimator_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {r B b : ℝ} {w_star g_star : H} (hlearn : KRRLearningAssumptions H P π resp r B b w_star g_star)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    {T : ℕ} (hT : 1 ≤ T) {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT_lb :
      krrSampleLowerBound κ ρ_α κ_α α (markovRelaxationTime P hmarkov.invariant)
          ((RKHS.covOp H π).effectiveDim
            (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le)
            hlam)
          lam δ ≤
        (T : ℝ)) :
    let τ_rel := markovRelaxationTime P hmarkov.invariant
    let effDim := (RKHS.covOp H π).effectiveDim
      (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le) hlam
    let L_δ := Real.log (8 / δ)
    1 - δ ≤ μ.real {ω |
      populationRisk P π resp ⇑(trajKRREstimator H (fun n ↦ Y n ω) resp T hlam) -
          populationRisk P π resp (oneStepTarget P resp) ≤
        krrErrorBound r ‖g_star‖ sigma κ τ_rel effDim lam M L_δ T ^ 2} := by
  intro τ_rel effDim L_δ
  have hnorm := le_measureReal_norm_trajKRREstimator_sub_le H hmarkov hfeat hlearn hY hT hlam
    hδ0 hδ1 hT_lb
  have hcov :=
    isPositive_covOp_of_norm_le (π := π) H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  have hL_nn : 0 ≤ L_δ := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hB_nn : 0 ≤ krrErrorBound r ‖g_star‖ sigma κ τ_rel effDim lam M L_δ T :=
    krrErrorBound_nonneg (norm_nonneg _) hmarkov.sigma_nonneg hfeat.kappa_nonneg
      (markovRelaxationTime_pos hmarkov.spectralGap).le
      (ContinuousLinearMap.effectiveDim_nonneg _ hcov hlam) hlam hmarkov.M_nonneg hL_nn T
  have hsub : {ω |
      ‖rkhsToL2 H π (trajKRREstimator H (fun n ↦ Y n ω) resp T hlam) -
          (memLp_oneStepTarget hmarkov.invariant hmarkov.measurable_resp
            hmarkov.memLp_resp).toLp (oneStepTarget P resp)‖ ≤
        krrErrorBound r ‖g_star‖ sigma κ τ_rel effDim lam M L_δ T} ⊆
      {ω |
        populationRisk P π resp ⇑(trajKRREstimator H (fun n ↦ Y n ω) resp T hlam) -
            populationRisk P π resp (oneStepTarget P resp) ≤
          krrErrorBound r ‖g_star‖ sigma κ τ_rel effDim lam M L_δ T ^ 2} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    rw [Set.mem_ofPred_eq, excessRisk_trajKRREstimator_eq_norm_sq H hmarkov hfeat]
    dsimp only [τ_rel, effDim, L_δ] at hB_nn hω ⊢
    exact (sq_le_sq₀ (norm_nonneg _) hB_nn).mpr hω
  exact hnorm.trans (measureReal_mono hsub)

end MainErrorBound

section SharpnessRemark

/-- **Correction-domination remark (`error_bounds_proof.tex:300-310`)**: under polynomial effective
dimension $\mathcal{N}(\lambda) \lesssim \lambda^{-p}$, the ratio of the $T^{-3/4}$ Bernstein
correction $T^{-3/4} \lambda^{-(p+1)/4}$ to the i.i.d. leading rate $\sqrt{\lambda^{-p} / T}$
equals $(T \lambda^{1 - p})^{-1/4}$, so it vanishes whenever $T \lambda^{1 - p} \to \infty$. -/
theorem tendsto_correction_div_leading_zero {T : ℕ → ℕ} {lam : ℕ → ℝ} {p : ℝ}
    (hT : ∀ᶠ n in atTop, 0 < (T n : ℝ)) (hlam : ∀ᶠ n in atTop, 0 < lam n)
    (hprod : Tendsto (fun n ↦ (T n : ℝ) * (lam n) ^ (1 - p)) atTop atTop) :
    Tendsto (fun n ↦
      ((T n : ℝ) ^ (-(3 / 4 : ℝ)) * (lam n) ^ (-(p + 1) / 4)) /
        Real.sqrt ((lam n) ^ (-p) / (T n : ℝ))) atTop (𝓝 0) := by
  have hev : (fun n ↦
      ((T n : ℝ) ^ (-(3 / 4 : ℝ)) * (lam n) ^ (-(p + 1) / 4)) /
        Real.sqrt ((lam n) ^ (-p) / (T n : ℝ))) =ᶠ[atTop]
      fun n ↦ ((T n : ℝ) * (lam n) ^ (1 - p)) ^ (-(1 / 4 : ℝ)) := by
    filter_upwards [hT, hlam] with n hTn hln
    have hsqrt : Real.sqrt ((lam n) ^ (-p) / (T n : ℝ)) =
        (lam n) ^ (-p / 2) * (T n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow (Real.rpow_nonneg hln.le _) hTn.le,
        ← Real.rpow_mul hln.le, div_eq_mul_inv, ← Real.rpow_neg hTn.le]
      congr 2
      ring
    rw [hsqrt, Real.mul_rpow hTn.le (Real.rpow_nonneg hln.le _), ← Real.rpow_mul hln.le,
      div_eq_mul_inv, mul_inv]
    calc (T n : ℝ) ^ (-(3 / 4 : ℝ)) * (lam n) ^ (-(p + 1) / 4) *
          (((lam n) ^ (-p / 2))⁻¹ * ((T n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹)
        = ((T n : ℝ) ^ (-(3 / 4 : ℝ)) * ((T n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) *
            ((lam n) ^ (-(p + 1) / 4) * ((lam n) ^ (-p / 2))⁻¹) := by ring
      _ = ((T n : ℝ) ^ (-(3 / 4 : ℝ)) * (T n : ℝ) ^ (1 / 2 : ℝ)) *
            ((lam n) ^ (-(p + 1) / 4) * (lam n) ^ (p / 2)) := by
          rw [← Real.rpow_neg hTn.le, ← Real.rpow_neg hln.le]
          simp only [neg_neg, neg_div]
      _ = (T n : ℝ) ^ (-(1 / 4 : ℝ)) * (lam n) ^ ((1 - p) * -(1 / 4 : ℝ)) := by
          rw [← Real.rpow_add hTn, ← Real.rpow_add hln]
          congr 1
          · congr 1; ring
          · congr 1; ring
  rw [tendsto_congr' hev]
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hprod

/-- Effective-dimension ratio version of `tendsto_correction_div_leading_zero`: if
$\mathcal{N}(\lambda_n) \ge c_{\mathrm{lo}} \lambda_n^{-p}$ ($c_{\mathrm{lo}} > 0$) and
$T_n \lambda_n^{1 - p} \to \infty$, then
$T_n^{-3/4} (\mathcal{N}(\lambda_n) / \lambda_n)^{1/4} / \sqrt{\mathcal{N}(\lambda_n) / T_n}
\to 0$. -/
theorem tendsto_effectiveDim_correction_div_leading_zero {T : ℕ → ℕ} {lam effDim : ℕ → ℝ}
    {p c_lo : ℝ} (hc_lo : 0 < c_lo)
    (hT : ∀ᶠ n in atTop, 0 < (T n : ℝ)) (hlam : ∀ᶠ n in atTop, 0 < lam n)
    (heff_lo : ∀ᶠ n in atTop, c_lo * (lam n) ^ (-p) ≤ effDim n)
    (hprod : Tendsto (fun n ↦ (T n : ℝ) * (lam n) ^ (1 - p)) atTop atTop) :
    Tendsto (fun n ↦
      ((T n : ℝ) ^ (-(3 / 4 : ℝ)) * (effDim n / lam n) ^ (1 / 4 : ℝ)) /
        Real.sqrt (effDim n / (T n : ℝ))) atTop (𝓝 0) := by
  have hupper : Tendsto (fun n ↦
      c_lo ^ (-(1 / 4 : ℝ)) * ((T n : ℝ) * (lam n) ^ (1 - p)) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hprod).const_mul
        (c_lo ^ (-(1 / 4 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hT, hlam, heff_lo] with n hTn hln hlo
    have hen : 0 < effDim n := lt_of_lt_of_le (mul_pos hc_lo (Real.rpow_pos_of_pos hln _)) hlo
    positivity
  · filter_upwards [hT, hlam, heff_lo] with n hTn hln hlo
    have hen : 0 < effDim n := lt_of_lt_of_le (mul_pos hc_lo (Real.rpow_pos_of_pos hln _)) hlo
    have hsqrt : Real.sqrt (effDim n / (T n : ℝ)) =
        (effDim n) ^ (1 / 2 : ℝ) * (T n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow hen.le hTn.le, div_eq_mul_inv, ← Real.rpow_neg hTn.le]
    have hratio : ((T n : ℝ) ^ (-(3 / 4 : ℝ)) * (effDim n / lam n) ^ (1 / 4 : ℝ)) /
          Real.sqrt (effDim n / (T n : ℝ)) =
        (effDim n) ^ (-(1 / 4 : ℝ)) * ((T n : ℝ) * lam n) ^ (-(1 / 4 : ℝ)) := by
      rw [hsqrt, Real.div_rpow hen.le hln.le, Real.mul_rpow hTn.le hln.le]
      calc ((T n : ℝ) ^ (-(3 / 4 : ℝ)) * ((effDim n) ^ (1 / 4 : ℝ) / (lam n) ^ (1 / 4 : ℝ))) /
            ((effDim n) ^ (1 / 2 : ℝ) * (T n : ℝ) ^ (-(1 / 2 : ℝ)))
          = ((T n : ℝ) ^ (-(3 / 4 : ℝ)) * ((T n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) *
              ((effDim n) ^ (1 / 4 : ℝ) * ((effDim n) ^ (1 / 2 : ℝ))⁻¹) *
              ((lam n) ^ (1 / 4 : ℝ))⁻¹ := by ring
        _ = ((T n : ℝ) ^ (-(3 / 4 : ℝ)) * (T n : ℝ) ^ (1 / 2 : ℝ)) *
              ((effDim n) ^ (1 / 4 : ℝ) * (effDim n) ^ (-(1 / 2 : ℝ))) *
              (lam n) ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_neg hTn.le, ← Real.rpow_neg hen.le, ← Real.rpow_neg hln.le, neg_neg]
        _ = (effDim n) ^ (-(1 / 4 : ℝ)) *
              ((T n : ℝ) ^ (-(1 / 4 : ℝ)) * (lam n) ^ (-(1 / 4 : ℝ))) := by
            rw [← Real.rpow_add hTn, ← Real.rpow_add hen]
            norm_num; ring
    have heff_inv : (effDim n) ^ (-(1 / 4 : ℝ)) ≤
        c_lo ^ (-(1 / 4 : ℝ)) * (lam n) ^ (p / 4) := by
      have hpos_lo : 0 < c_lo * (lam n) ^ (-p) := mul_pos hc_lo (Real.rpow_pos_of_pos hln _)
      have h1 := Real.rpow_le_rpow_of_nonpos hpos_lo hlo (by norm_num : -(1 / 4 : ℝ) ≤ 0)
      refine h1.trans_eq ?_
      rw [Real.mul_rpow hc_lo.le (Real.rpow_nonneg hln.le _), ← Real.rpow_mul hln.le]
      congr 2; ring
    have hlam_exp : (lam n) ^ ((1 - p) * -(1 / 4 : ℝ)) =
        (lam n) ^ (p / 4) * (lam n) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hln]
      congr 1; ring
    have hrhs_eq : c_lo ^ (-(1 / 4 : ℝ)) * ((T n : ℝ) * (lam n) ^ (1 - p)) ^ (-(1 / 4 : ℝ)) =
        (c_lo ^ (-(1 / 4 : ℝ)) * (lam n) ^ (p / 4)) *
          ((T n : ℝ) * lam n) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.mul_rpow hTn.le (Real.rpow_nonneg hln.le _),
        Real.mul_rpow hTn.le hln.le, ← Real.rpow_mul hln.le, hlam_exp]
      ring
    rw [hratio, hrhs_eq]
    exact mul_le_mul_of_nonneg_right heff_inv (Real.rpow_nonneg (mul_pos hTn hln).le _)

end SharpnessRemark

end Papers.arxiv_2610_13916
