module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Yuchen Fang, Sen Na,
   "TR-SSQP: A Trust-Region Method for Constrained Stochastic Optimization under Heavy-Tailed
   Noise", arXiv:2609.30732, https://arxiv.org/abs/2609.30732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30732.LyapunovRecursion
public import Papers.arxiv_2609_30732.TrackingError

import PaperLib.Probability.StochasticApproximation.ContractionRate

/-!
# Global Almost-Sure KKT Convergence of TR-SSQP under Heavy-Tailed Noise

Formalization of Theorem `thm:main` and Appendix C.4 (`\label{eq:tracking_error_pathwise_summable}`
through `\label{eq:true_kkt_block_limit}`) of *TR-SSQP: A Trust-Region Method for Constrained
Stochastic Optimization under Heavy-Tailed Noise* (`arXiv:2609.30732`).

## Main declarations

* **Schedule series properties**:
  `Papers.arxiv_2609_30732.summable_scheduleRadius_sq` (`eq:radius_square_summable`),
  `Papers.arxiv_2609_30732.not_summable_scheduleRadius`.
* **Pathwise summability & `liminf` KKT stationarity**:
  `Papers.arxiv_2609_30732.summable_radius_mul_norm_trackingError_ae`
  (`eq:tracking_error_pathwise_summable`),
  `Papers.arxiv_2609_30732.summable_radius_mul_norm_kktVector_ae`
  (`eq:true_kkt_weighted_summable`),
  `Papers.arxiv_2609_30732.liminf_kkt_residual_eq_zero_ae` (`eq:true_kkt_block_liminf`).
* **Null-space projector, optimality residual, and constraint step-Lipschitz bounds**:
  `Papers.arxiv_2609_30732.norm_kerProjector_jacobian_step_le`,
  `Papers.arxiv_2609_30732.norm_optResidual_step_le`,
  `Papers.arxiv_2609_30732.norm_constraint_step_le`.
* **Full almost-sure KKT convergence (`thm:main`)**:
  `Papers.arxiv_2609_30732.tendsto_norm_optResidual_zero_ae` (`eq:true_optimality_limit`),
  `Papers.arxiv_2609_30732.tendsto_norm_constraint_zero_ae` (`eq:true_feasibility_limit`),
  `Papers.arxiv_2609_30732.tendsto_kkt_residual_zero_ae` (`thm:main`, `eq:true_kkt_block_limit`),
  `Papers.arxiv_2609_30732.tendsto_norm_kktVector_zero_ae`.

## Source correspondence

* Section 3.3 & Appendix C.4.

## Formalization Notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set
open scoped BigOperators ENNReal Gradient Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2609_30732

/-! ### 1. Schedule Series Properties and Pathwise Summability -/

section PathwiseSummability

/-- Square-summability of the trust-region radius:
when `1 / 2 < a₁`, `∑_k Δ_k ^ 2 < ∞`. -/
theorem summable_scheduleRadius_sq {Δ₀ a₁ : ℝ} (ha₁ : 1 / 2 < a₁) :
    Summable (fun k : ℕ ↦ scheduleRadius Δ₀ a₁ k ^ 2) := by
  have h2a1 : 1 < 2 * a₁ := by linarith
  have hpoly : Summable (polyStepSize 1 1 (2 * a₁)) :=
    (summable_polyStepSize_iff one_pos one_pos).mpr h2a1
  refine (hpoly.mul_left (Δ₀ ^ 2)).congr fun k ↦ ?_
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [scheduleRadius_apply, polyStepSize_apply, div_pow, ← Real.rpow_natCast (((k : ℝ) + 1) ^ a₁) 2,
    ← Real.rpow_mul hk1.le]
  push_cast
  rw [mul_comm a₁ 2, mul_one_div]

/-- Non-summability of the trust-region radius (`∑_k Δ_k = ∞`):
when `0 < Δ₀` and `a₁ ≤ 1`, `¬ Summable (scheduleRadius Δ₀ a₁)`. -/
theorem not_summable_scheduleRadius {Δ₀ a₁ : ℝ} (hΔ₀ : 0 < Δ₀) (ha₁ : a₁ ≤ 1) :
    ¬ Summable (scheduleRadius Δ₀ a₁) := by
  rw [scheduleRadius_eq_polyStepSize, summable_polyStepSize_iff hΔ₀ one_pos]
  exact not_lt_of_ge ha₁

/-- **Pathwise weighted tracking-error summability**:
under `IsRegularity`, `IsHeavyTailedOracle`, and `IsScheduleExponents`, `∑_k Δ_k ‖e_k‖ < ∞`
almost surely. -/
theorem summable_radius_mul_norm_trackingError_ae {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀)
    (hsched : IsScheduleExponents sched.a₁ sched.a₂ sched.a₃ p) :
    ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦
      scheduleRadius sched.Δ₀ sched.a₁ k * ‖traj.trackingError k ω‖) := by
  let g : ℕ → Ω → ℝ := fun k ω ↦
    scheduleRadius sched.Δ₀ sched.a₁ k * ‖traj.trackingError k ω‖
  have hg_nn : ∀ k ω, 0 ≤ g k ω := fun k ω ↦
    mul_nonneg (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le (norm_nonneg _)
  have hg_int : ∀ k, Integrable (g k) μ := fun k ↦
    (integrable_trackingError traj hreg hora k).norm.const_mul
      (scheduleRadius sched.Δ₀ sched.a₁ k)
  let F : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal (g k ω)
  have hF_aem : ∀ k, AEMeasurable (F k) μ := fun k ↦
    (hg_int k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hsum_exp : Summable (fun k : ℕ ↦
      scheduleRadius sched.Δ₀ sched.a₁ k * ∫ ω, ‖traj.trackingError k ω‖ ∂μ) :=
    trackingError_weighted_summable traj hreg hora hsched
  have hlint_eq : ∫⁻ ω, ∑' k, F k ω ∂μ =
      ENNReal.ofReal (∑' k : ℕ,
        scheduleRadius sched.Δ₀ sched.a₁ k * ∫ ω, ‖traj.trackingError k ω‖ ∂μ) := by
    rw [lintegral_tsum hF_aem,
      ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ mul_nonneg (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le
          (integral_nonneg fun _ ↦ norm_nonneg _))
        hsum_exp]
    refine tsum_congr fun k ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hg_int k) (ae_of_all μ (hg_nn k))]
    dsimp only [g]
    rw [integral_const_mul]
  have hlint_ne_top : (∫⁻ ω, ∑' k, F k ω ∂μ) ≠ ∞ := by
    rw [hlint_eq]
    exact ENNReal.ofReal_ne_top
  have hae_fin : ∀ᵐ ω ∂μ, (∑' k, F k ω) < ∞ :=
    ae_lt_top' (AEMeasurable.tsum hF_aem) hlint_ne_top
  filter_upwards [hae_fin] with ω hω
  refine summable_of_sum_range_le (fun k ↦ hg_nn k ω) (c := (∑' k, F k ω).toReal) fun N ↦ ?_
  have hofReal : ENNReal.ofReal (∑ k ∈ Finset.range N, g k ω) ≤ ∑' k, F k ω := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hg_nn k ω]
    exact sum_le_tsum (Finset.range N)
  exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).mp hofReal

/-- **Pathwise weighted KKT-vector summability**:
under `IsRegularity`, `IsHeavyTailedOracle`, and `IsScheduleExponents`, `∑_k Δ_k ‖∇ℒ_k‖ < ∞`
almost surely. -/
theorem summable_radius_mul_norm_kktVector_ae {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀)
    (hsched : IsScheduleExponents sched.a₁ sched.a₂ sched.a₃ p) :
    ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦
      scheduleRadius sched.Δ₀ sched.a₁ k *
        ‖kktVector
          (optResidual (jacobianMatrix prob.c (traj.x k ω)) (gradient prob.f (traj.x k ω)))
          (prob.c (traj.x k ω))‖) := by
  let pen : ℝ := κ_grad_f / Real.sqrt κ₁_G + 1
  have hpen_gt : κ_grad_f / Real.sqrt κ₁_G < pen := lt_add_one _
  obtain ⟨κ_φ₁, hκ1, κ_φ₂, hκ2, κ_φ₃, hκ3, hlyap⟩ := lyapunov_recursion traj hreg hpen_gt
  have hreg' := (isRegularity_iff traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G).mp hreg
  rcases hreg' with ⟨_, _, hxS, _, hf_inf, _, _, _, _, _, _, hκgf, hκ1G, _⟩
  have hpen_pos : 0 < pen := (div_pos hκgf (Real.sqrt_pos.mpr hκ1G)).trans hpen_gt
  have hΔ2_sum : Summable (fun k : ℕ ↦ scheduleRadius sched.Δ₀ sched.a₁ k ^ 2) :=
    summable_scheduleRadius_sq ((isScheduleExponents_iff _ _ _ _).mp hsched).1
  filter_upwards [summable_radius_mul_norm_trackingError_ae traj hreg hora hsched] with ω he_sum
  let u : ℕ → ℝ := fun k ↦
    scheduleRadius sched.Δ₀ sched.a₁ k *
      ‖kktVector
        (optResidual (jacobianMatrix prob.c (traj.x k ω)) (gradient prob.f (traj.x k ω)))
        (prob.c (traj.x k ω))‖
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦
    mul_nonneg (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le (norm_nonneg _)
  let φ : ℕ → ℝ := fun k ↦ lyapunovFun prob.f prob.c pen (traj.x k ω)
  let B : ℝ :=
    (φ 0 - fInf +
      κ_φ₂ * (∑' k : ℕ, scheduleRadius sched.Δ₀ sched.a₁ k * ‖traj.trackingError k ω‖) +
      κ_φ₃ * (∑' k : ℕ, scheduleRadius sched.Δ₀ sched.a₁ k ^ 2)) / κ_φ₁
  refine summable_of_sum_range_le hu_nn (c := B) fun M ↦ ?_
  have htele : ∑ k ∈ Finset.range M, (φ (k + 1) - φ k) = φ M - φ 0 :=
    Finset.sum_range_sub φ M
  have hφM_ge : fInf ≤ φ M := by
    dsimp only [φ]
    rw [lyapunovFun_def]
    linarith [hf_inf (traj.x M ω) (hxS M ω),
      mul_nonneg hpen_pos.le (norm_nonneg (prob.c (traj.x M ω)))]
  have hsum_step :
      ∑ k ∈ Finset.range M, (φ (k + 1) - φ k) ≤
        -κ_φ₁ * (∑ k ∈ Finset.range M, u k) +
          κ_φ₂ * (∑ k ∈ Finset.range M,
            scheduleRadius sched.Δ₀ sched.a₁ k * ‖traj.trackingError k ω‖) +
          κ_φ₃ * (∑ k ∈ Finset.range M, scheduleRadius sched.Δ₀ sched.a₁ k ^ 2) := by
    calc ∑ k ∈ Finset.range M, (φ (k + 1) - φ k)
        ≤ ∑ k ∈ Finset.range M,
            (-(κ_φ₁ * u k) +
              κ_φ₂ * (scheduleRadius sched.Δ₀ sched.a₁ k * ‖traj.trackingError k ω‖) +
              κ_φ₃ * scheduleRadius sched.Δ₀ sched.a₁ k ^ 2) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          simpa only [φ, u, mul_assoc] using (hlyap k ω).2
      _ = -κ_φ₁ * (∑ k ∈ Finset.range M, u k) +
            κ_φ₂ * (∑ k ∈ Finset.range M,
              scheduleRadius sched.Δ₀ sched.a₁ k * ‖traj.trackingError k ω‖) +
            κ_φ₃ * (∑ k ∈ Finset.range M, scheduleRadius sched.Δ₀ sched.a₁ k ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, neg_mul]
  have he_le :
      ∑ k ∈ Finset.range M, scheduleRadius sched.Δ₀ sched.a₁ k * ‖traj.trackingError k ω‖ ≤
        ∑' k : ℕ, scheduleRadius sched.Δ₀ sched.a₁ k * ‖traj.trackingError k ω‖ :=
    he_sum.sum_le_tsum (Finset.range M) fun k _ ↦
      mul_nonneg (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le (norm_nonneg _)
  have hΔ2_le :
      ∑ k ∈ Finset.range M, scheduleRadius sched.Δ₀ sched.a₁ k ^ 2 ≤
        ∑' k : ℕ, scheduleRadius sched.Δ₀ sched.a₁ k ^ 2 :=
    hΔ2_sum.sum_le_tsum (Finset.range M) fun k _ ↦ sq_nonneg _
  rw [htele] at hsum_step
  have hmul_u :
      κ_φ₁ * (∑ k ∈ Finset.range M, u k) ≤
        φ 0 - fInf +
          κ_φ₂ * (∑' k : ℕ, scheduleRadius sched.Δ₀ sched.a₁ k * ‖traj.trackingError k ω‖) +
          κ_φ₃ * (∑' k : ℕ, scheduleRadius sched.Δ₀ sched.a₁ k ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left he_le hκ2.le
    have h2 := mul_le_mul_of_nonneg_left hΔ2_le hκ3.le
    linarith
  exact (le_div_iff₀' hκ1).mpr hmul_u

private lemma liminf_eq_zero_of_summable_mul {u Δ : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hΔ : ∀ k, 0 ≤ Δ k) (hΔ_ns : ¬ Summable Δ) (hsum : Summable (fun k ↦ Δ k * u k)) :
    liminf u atTop = 0 := by
  rw [Filter.liminf_eq]
  let A : Set ℝ := {a : ℝ | ∀ᶠ k in atTop, a ≤ u k}
  have h0_mem : (0 : ℝ) ∈ A := Eventually.of_forall hu
  have hub : ∀ a ∈ A, a ≤ 0 := by
    intro a ha
    by_contra ha_pos
    push Not at ha_pos
    change ∀ᶠ k in atTop, a ≤ u k at ha
    rw [eventually_atTop] at ha
    obtain ⟨N, hN⟩ := ha
    have hshift : Summable (fun k ↦ a * Δ (k + N)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg ha_pos.le (hΔ (k + N)))
        (fun k ↦ ?_) ((summable_nat_add_iff N).mpr hsum)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hN (k + N) (Nat.le_add_left _ _)) (hΔ (k + N))
    apply hΔ_ns
    rw [← summable_nat_add_iff N]
    exact (hshift.mul_left a⁻¹).congr fun k ↦ inv_mul_cancel_left₀ ha_pos.ne' _
  exact le_antisymm (csSup_le ⟨0, h0_mem⟩ hub) (le_csSup ⟨0, hub⟩ h0_mem)

/-- **Almost-sure `liminf` KKT stationarity**:
under `IsRegularity`, `IsHeavyTailedOracle`, and `IsScheduleExponents`,
`liminf_{k → ∞} (‖∇f_k + G_kᵀ λ_k‖ + ‖c_k‖) = 0` almost surely. -/
theorem liminf_kkt_residual_eq_zero_ae {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀)
    (hsched : IsScheduleExponents sched.a₁ sched.a₂ sched.a₃ p) :
    ∀ᵐ ω ∂μ, liminf (fun k : ℕ ↦
      ‖gradient prob.f (traj.x k ω) +
          WithLp.toLp 2 ((jacobianMatrix prob.c (traj.x k ω))ᵀ *ᵥ
            (lagrangianMultiplier (jacobianMatrix prob.c (traj.x k ω))
              (gradient prob.f (traj.x k ω))).ofLp)‖ +
        ‖prob.c (traj.x k ω)‖) atTop = 0 := by
  have hGram : ∀ k ω, HasGramBounds (jacobianMatrix prob.c (traj.x k ω)) κ₁_G κ₂_G :=
    ((isRegularity_iff traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G).mp
      hreg).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ha1_le : sched.a₁ ≤ 1 := ((isScheduleExponents_iff _ _ _ _).mp hsched).2.1
  have hΔ_ns : ¬ Summable (scheduleRadius sched.Δ₀ sched.a₁) :=
    not_summable_scheduleRadius sched.hΔ₀_pos ha1_le
  filter_upwards [summable_radius_mul_norm_kktVector_ae traj hreg hora hsched] with ω hkkt_sum
  refine liminf_eq_zero_of_summable_mul
    (fun k ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun k ↦ (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le) hΔ_ns ?_
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le
      (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    (fun k ↦ ?_) (hkkt_sum.mul_left (Real.sqrt 2))
  let G_k := jacobianMatrix prob.c (traj.x k ω)
  have hinj : Function.Injective G_kᵀ.mulVec :=
    injective_transpose_mulVec_of_hasGramBounds (hGram k ω)
  have hbound :
      ‖gradient prob.f (traj.x k ω) +
          WithLp.toLp 2 (G_kᵀ *ᵥ (lagrangianMultiplier G_k (gradient prob.f (traj.x k ω))).ofLp)‖ +
        ‖prob.c (traj.x k ω)‖ ≤
      Real.sqrt 2 * ‖kktVector (optResidual G_k (gradient prob.f (traj.x k ω)))
        (prob.c (traj.x k ω))‖ := by
    rw [← optResidual_eq_add_transpose_mul_lagrangianMultiplier hinj]
    exact add_norm_le_sqrt_two_mul_norm_kktVector _ _
  have hmul := mul_le_mul_of_nonneg_left hbound (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le
  dsimp only [G_k] at hmul
  linarith

end PathwiseSummability

/-! ### 2. Step-Lipschitz Bounds and Full Almost-Sure KKT Convergence (`thm:main`) -/

section StepLipschitzAndMainTheorem

/-- **Null-space projector step-perturbation bound**:
under `IsRegularity`, `‖P_{k+1} - P_k‖ ≤ κ_P * ‖x_{k+1} - x_k‖ ≤ κ_P * Δ_k` with
`κ_P = (2 * √κ₂_G / κ₁_G + 2 * κ₂_G * √κ₂_G / κ₁_G ^ 2) * L_G`. -/
theorem norm_kerProjector_jacobian_step_le {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    (k : ℕ) (ω : Ω) :
    ‖kerProjector (jacobianMatrix prob.c (traj.x (k + 1) ω)) -
        kerProjector (jacobianMatrix prob.c (traj.x k ω))‖ ≤
      ((2 * Real.sqrt κ₂_G / κ₁_G + 2 * κ₂_G * Real.sqrt κ₂_G / κ₁_G ^ 2) * (L_G : ℝ)) *
        scheduleRadius sched.Δ₀ sched.a₁ k := by
  rw [isRegularity_iff] at hreg
  rcases hreg with ⟨_, _, hxS, _, _, _, _, _, hc_lip, _, _, _, hκ1G, hκ2G, _, _, _, hGram⟩
  have hP := Optimization.l2_opNorm_kerProjector_sub_le (hGram k ω) (hGram (k + 1) ω)
  have hG_lip :
      ‖jacobianMatrix prob.c (traj.x (k + 1) ω) - jacobianMatrix prob.c (traj.x k ω)‖ ≤
        (L_G : ℝ) * ‖traj.x (k + 1) ω - traj.x k ω‖ := by
    rw [l2_opNorm_jacobianMatrix_sub]
    simpa only [dist_eq_norm] using hc_lip.dist_le_mul _ (hxS (k + 1) ω) _ (hxS k ω)
  have hdx_eq : traj.x (k + 1) ω - traj.x k ω = traj.fullStep k ω := by
    have hx := traj.x_succ k ω
    rw [add_assoc, ← traj.fullStep_def] at hx
    rw [hx, add_sub_cancel_left]
  have hdx_le : ‖traj.x (k + 1) ω - traj.x k ω‖ ≤ scheduleRadius sched.Δ₀ sched.a₁ k := by
    rw [hdx_eq]
    exact traj.norm_fullStep_le k ω
  let C0 : ℝ := 2 * Real.sqrt κ₂_G / κ₁_G + 2 * κ₂_G * Real.sqrt κ₂_G / κ₁_G ^ 2
  have hC0_nn : 0 ≤ C0 := by dsimp only [C0]; positivity
  calc ‖kerProjector (jacobianMatrix prob.c (traj.x (k + 1) ω)) -
          kerProjector (jacobianMatrix prob.c (traj.x k ω))‖
      ≤ C0 * ‖jacobianMatrix prob.c (traj.x (k + 1) ω) -
          jacobianMatrix prob.c (traj.x k ω)‖ := hP
    _ ≤ C0 * ((L_G : ℝ) * ‖traj.x (k + 1) ω - traj.x k ω‖) :=
        mul_le_mul_of_nonneg_left hG_lip hC0_nn
    _ ≤ C0 * ((L_G : ℝ) * scheduleRadius sched.Δ₀ sched.a₁ k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdx_le L_G.coe_nonneg) hC0_nn
    _ = (C0 * (L_G : ℝ)) * scheduleRadius sched.Δ₀ sched.a₁ k := by ring

/-- **Optimality residual step-Lipschitz bound**:
under `IsRegularity`, `‖r_{k+1} - r_k‖ ≤ C_r * Δ_k` for all `k` and `ω`. -/
theorem norm_optResidual_step_le {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    (k : ℕ) (ω : Ω) :
    ‖optResidual (jacobianMatrix prob.c (traj.x (k + 1) ω))
          (gradient prob.f (traj.x (k + 1) ω)) -
        optResidual (jacobianMatrix prob.c (traj.x k ω))
          (gradient prob.f (traj.x k ω))‖ ≤
      ((L_grad_f : ℝ) +
        ((2 * Real.sqrt κ₂_G / κ₁_G + 2 * κ₂_G * Real.sqrt κ₂_G / κ₁_G ^ 2) * (L_G : ℝ)) *
          κ_grad_f) * scheduleRadius sched.Δ₀ sched.a₁ k := by
  have hP_step := norm_kerProjector_jacobian_step_le traj hreg k ω
  rw [isRegularity_iff] at hreg
  rcases hreg with ⟨_, _, hxS, _, _, _, hf_lip, _, _, _, _, _, hκ1G, hκ2G, _, _, hgf_le, _⟩
  let P_next := kerProjector (jacobianMatrix prob.c (traj.x (k + 1) ω))
  let P_curr := kerProjector (jacobianMatrix prob.c (traj.x k ω))
  let gf_next := gradient prob.f (traj.x (k + 1) ω)
  let gf_curr := gradient prob.f (traj.x k ω)
  let Δ_k := scheduleRadius sched.Δ₀ sched.a₁ k
  have hsplit :
      optResidual (jacobianMatrix prob.c (traj.x (k + 1) ω)) gf_next -
          optResidual (jacobianMatrix prob.c (traj.x k ω)) gf_curr =
        WithLp.toLp 2 (P_next *ᵥ (gf_next - gf_curr).ofLp) +
          WithLp.toLp 2 ((P_next - P_curr) *ᵥ gf_curr.ofLp) := by
    apply WithLp.ofLp_injective 2
    rw [optResidual_def, optResidual_def]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, mulVec_sub, sub_mulVec]
    dsimp only [P_next, P_curr]
    abel
  have hdx_le : ‖traj.x (k + 1) ω - traj.x k ω‖ ≤ Δ_k := by
    have hx := traj.x_succ k ω
    rw [add_assoc, ← traj.fullStep_def] at hx
    have hdiff : traj.x (k + 1) ω - traj.x k ω = traj.fullStep k ω := by
      rw [hx, add_sub_cancel_left]
    rw [hdiff]
    exact traj.norm_fullStep_le k ω
  have hgf_lip : ‖gf_next - gf_curr‖ ≤ (L_grad_f : ℝ) * Δ_k := by
    have h1 : ‖gf_next - gf_curr‖ ≤ (L_grad_f : ℝ) * ‖traj.x (k + 1) ω - traj.x k ω‖ := by
      simpa only [dist_eq_norm] using hf_lip.dist_le_mul _ (hxS (k + 1) ω) _ (hxS k ω)
    exact h1.trans (mul_le_mul_of_nonneg_left hdx_le L_grad_f.coe_nonneg)
  have hterm1 :
      ‖(WithLp.toLp 2 (P_next *ᵥ (gf_next - gf_curr).ofLp) : EuclideanSpace ℝ (Fin d))‖ ≤
        (L_grad_f : ℝ) * Δ_k := by
    calc ‖(WithLp.toLp 2 (P_next *ᵥ (gf_next - gf_curr).ofLp) : EuclideanSpace ℝ (Fin d))‖
        ≤ ‖P_next‖ * ‖gf_next - gf_curr‖ := Matrix.l2_opNorm_mulVec _ _
      _ ≤ 1 * ((L_grad_f : ℝ) * Δ_k) := mul_le_mul (l2_opNorm_kerProjector_le_one _) hgf_lip
          (norm_nonneg _) zero_le_one
      _ = (L_grad_f : ℝ) * Δ_k := one_mul _
  let κ_P : ℝ :=
    (2 * Real.sqrt κ₂_G / κ₁_G + 2 * κ₂_G * Real.sqrt κ₂_G / κ₁_G ^ 2) * (L_G : ℝ)
  have hκP_nn : 0 ≤ κ_P := by dsimp only [κ_P]; positivity
  have hterm2 :
      ‖(WithLp.toLp 2 ((P_next - P_curr) *ᵥ gf_curr.ofLp) : EuclideanSpace ℝ (Fin d))‖ ≤
        (κ_P * κ_grad_f) * Δ_k := by
    calc ‖(WithLp.toLp 2 ((P_next - P_curr) *ᵥ gf_curr.ofLp) : EuclideanSpace ℝ (Fin d))‖
        ≤ ‖P_next - P_curr‖ * ‖gf_curr‖ := Matrix.l2_opNorm_mulVec _ _
      _ ≤ (κ_P * Δ_k) * κ_grad_f := mul_le_mul hP_step (hgf_le k ω) (norm_nonneg _)
          (mul_nonneg hκP_nn (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le)
      _ = (κ_P * κ_grad_f) * Δ_k := by ring
  rw [hsplit]
  calc ‖(WithLp.toLp 2 (P_next *ᵥ (gf_next - gf_curr).ofLp) : EuclideanSpace ℝ (Fin d)) +
          WithLp.toLp 2 ((P_next - P_curr) *ᵥ gf_curr.ofLp)‖
      ≤ ‖(WithLp.toLp 2 (P_next *ᵥ (gf_next - gf_curr).ofLp) : EuclideanSpace ℝ (Fin d))‖ +
          ‖(WithLp.toLp 2 ((P_next - P_curr) *ᵥ gf_curr.ofLp) : EuclideanSpace ℝ (Fin d))‖ :=
        norm_add_le _ _
    _ ≤ (L_grad_f : ℝ) * Δ_k + (κ_P * κ_grad_f) * Δ_k := add_le_add hterm1 hterm2
    _ = ((L_grad_f : ℝ) + κ_P * κ_grad_f) * Δ_k := by ring

/-- **Feasibility residual step-Lipschitz bound**:
under `IsRegularity`, `‖c(x_{k+1}) - c(x_k)‖ ≤ (√κ₂_G + (L_G / 2) * Δ₀) * Δ_k`. -/
theorem norm_constraint_step_le {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    (k : ℕ) (ω : Ω) :
    ‖prob.c (traj.x (k + 1) ω) - prob.c (traj.x k ω)‖ ≤
      (Real.sqrt κ₂_G + ((L_G : ℝ) / 2) * sched.Δ₀) *
        scheduleRadius sched.Δ₀ sched.a₁ k := by
  rw [isRegularity_iff] at hreg
  rcases hreg with ⟨_, hS_conv, hxS, _, _, _, _, hc_diff, hc_lip, _, _, _, _, _, _, _, _, hGram⟩
  let x_k := traj.x k ω
  let dx_k := traj.fullStep k ω
  let G_k := jacobianMatrix prob.c x_k
  let Δ_k := scheduleRadius sched.Δ₀ sched.a₁ k
  have hx_succ : traj.x (k + 1) ω = x_k + (1 : ℝ) • dx_k := by
    rw [one_smul, traj.x_succ]
    dsimp only [x_k, dx_k]
    rw [traj.fullStep_def]
    abel
  have hc_tay := Optimization.norm_sub_fderiv_le_of_lipschitzOnWith_fderiv hS_conv zero_le_one
    (hxS k ω) (hx_succ ▸ hxS (k + 1) ω) hc_diff hc_lip
  rw [← hx_succ, one_smul, one_pow, mul_one, ← jacobianMatrix_mulVec_toLp prob.c x_k dx_k]
    at hc_tay
  have hdx_le : ‖dx_k‖ ≤ Δ_k := traj.norm_fullStep_le k ω
  have hΔ_nn : 0 ≤ Δ_k := (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le
  have hdx_sq : ‖dx_k‖ ^ 2 ≤ sched.Δ₀ * Δ_k := by
    calc ‖dx_k‖ ^ 2 ≤ Δ_k ^ 2 := (sq_le_sq₀ (norm_nonneg _) hΔ_nn).mpr hdx_le
      _ = Δ_k * Δ_k := sq Δ_k
      _ ≤ sched.Δ₀ * Δ_k := mul_le_mul_of_nonneg_right
          (scheduleRadius_le sched.hΔ₀_pos sched.ha₁_pos.le k) hΔ_nn
  have hG_dx : ‖(WithLp.toLp 2 (G_k *ᵥ dx_k.ofLp) : EuclideanSpace ℝ (Fin m))‖ ≤
      Real.sqrt κ₂_G * Δ_k := by
    calc ‖(WithLp.toLp 2 (G_k *ᵥ dx_k.ofLp) : EuclideanSpace ℝ (Fin m))‖
        ≤ ‖G_k‖ * ‖dx_k‖ := Matrix.l2_opNorm_mulVec _ _
      _ ≤ Real.sqrt κ₂_G * Δ_k := mul_le_mul
          (Optimization.l2_opNorm_le_sqrt_of_hasGramBounds (hGram k ω)).1 hdx_le
          (norm_nonneg _) (Real.sqrt_nonneg _)
  have htri :
      ‖prob.c (traj.x (k + 1) ω) - prob.c x_k‖ ≤
        ‖prob.c (traj.x (k + 1) ω) - prob.c x_k - WithLp.toLp 2 (G_k *ᵥ dx_k.ofLp)‖ +
          ‖(WithLp.toLp 2 (G_k *ᵥ dx_k.ofLp) : EuclideanSpace ℝ (Fin m))‖ := by
    simpa only [sub_add_cancel] using norm_add_le
      (prob.c (traj.x (k + 1) ω) - prob.c x_k - WithLp.toLp 2 (G_k *ᵥ dx_k.ofLp))
      (WithLp.toLp 2 (G_k *ᵥ dx_k.ofLp))
  have hquad : ((L_G : ℝ) / 2) * ‖dx_k‖ ^ 2 ≤ ((L_G : ℝ) / 2) * (sched.Δ₀ * Δ_k) :=
    mul_le_mul_of_nonneg_left hdx_sq (by positivity)
  linarith

/-- **Almost-sure optimality residual convergence**:
under `IsRegularity`, `IsHeavyTailedOracle`, and `IsScheduleExponents`,
`‖∇f_k + G_kᵀ λ_k‖ → 0` almost surely as `k → ∞`. -/
theorem tendsto_norm_optResidual_zero_ae {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀)
    (hsched : IsScheduleExponents sched.a₁ sched.a₂ sched.a₃ p) :
    ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦
      ‖gradient prob.f (traj.x k ω) +
          WithLp.toLp 2 ((jacobianMatrix prob.c (traj.x k ω))ᵀ *ᵥ
            (lagrangianMultiplier (jacobianMatrix prob.c (traj.x k ω))
              (gradient prob.f (traj.x k ω))).ofLp)‖) atTop (𝓝 0) := by
  have hreg' := (isRegularity_iff traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G).mp hreg
  rcases hreg' with ⟨_, _, _, _, _, _, _, _, _, _, _, hκgf, hκ1G, hκ2G, _, _, _, hGram⟩
  have ha1_le : sched.a₁ ≤ 1 := ((isScheduleExponents_iff _ _ _ _).mp hsched).2.1
  have hΔ_ns : ¬ Summable (scheduleRadius sched.Δ₀ sched.a₁) :=
    not_summable_scheduleRadius sched.hΔ₀_pos ha1_le
  let C_r : ℝ := (L_grad_f : ℝ) +
    ((2 * Real.sqrt κ₂_G / κ₁_G + 2 * κ₂_G * Real.sqrt κ₂_G / κ₁_G ^ 2) * (L_G : ℝ)) * κ_grad_f
  have hCr_nn : 0 ≤ C_r := by dsimp only [C_r]; positivity
  filter_upwards [summable_radius_mul_norm_kktVector_ae traj hreg hora hsched] with ω hkkt_sum
  let r : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    optResidual (jacobianMatrix prob.c (traj.x k ω)) (gradient prob.f (traj.x k ω))
  have hr_sum : Summable (fun k : ℕ ↦ scheduleRadius sched.Δ₀ sched.a₁ k * ‖r k‖) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le (norm_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left
        ((le_max_left ‖r k‖ ‖prob.c (traj.x k ω)‖).trans
          (max_norm_le_norm_kktVector (r k) (prob.c (traj.x k ω))))
        (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le)
      hkkt_sum
  have hr_tend : Tendsto (fun k : ℕ ↦ ‖r k‖) atTop (𝓝 0) :=
    ProbabilityTheory.tendsto_zero_of_summable_mul_of_abs_step_lip
      (fun k ↦ norm_nonneg (r k))
      (fun k ↦ (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le)
      hΔ_ns hr_sum hCr_nn fun k ↦
        (abs_norm_sub_norm_le (r (k + 1)) (r k)).trans (norm_optResidual_step_le traj hreg k ω)
  refine hr_tend.congr fun k ↦ ?_
  dsimp only [r]
  rw [optResidual_eq_add_transpose_mul_lagrangianMultiplier
    (injective_transpose_mulVec_of_hasGramBounds (hGram k ω))]

/-- **Almost-sure feasibility residual convergence**:
under `IsRegularity`, `IsHeavyTailedOracle`, and `IsScheduleExponents`,
`‖c(x_k)‖ → 0` almost surely as `k → ∞`. -/
theorem tendsto_norm_constraint_zero_ae {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀)
    (hsched : IsScheduleExponents sched.a₁ sched.a₂ sched.a₃ p) :
    ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ ‖prob.c (traj.x k ω)‖) atTop (𝓝 0) := by
  have ha1_le : sched.a₁ ≤ 1 := ((isScheduleExponents_iff _ _ _ _).mp hsched).2.1
  have hΔ_ns : ¬ Summable (scheduleRadius sched.Δ₀ sched.a₁) :=
    not_summable_scheduleRadius sched.hΔ₀_pos ha1_le
  let C_c : ℝ := Real.sqrt κ₂_G + ((L_G : ℝ) / 2) * sched.Δ₀
  have hCc_nn : 0 ≤ C_c := by
    dsimp only [C_c]
    exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) sched.hΔ₀_pos.le)
  filter_upwards [summable_radius_mul_norm_kktVector_ae traj hreg hora hsched] with ω hkkt_sum
  have hc_sum : Summable (fun k : ℕ ↦
      scheduleRadius sched.Δ₀ sched.a₁ k * ‖prob.c (traj.x k ω)‖) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le (norm_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left
        ((le_max_right
          ‖optResidual (jacobianMatrix prob.c (traj.x k ω)) (gradient prob.f (traj.x k ω))‖
          ‖prob.c (traj.x k ω)‖).trans
          (max_norm_le_norm_kktVector _ (prob.c (traj.x k ω))))
        (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le)
      hkkt_sum
  exact ProbabilityTheory.tendsto_zero_of_summable_mul_of_abs_step_lip
    (fun k ↦ norm_nonneg _)
    (fun k ↦ (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le)
    hΔ_ns hc_sum hCc_nn fun k ↦
      (abs_norm_sub_norm_le (prob.c (traj.x (k + 1) ω)) (prob.c (traj.x k ω))).trans
        (norm_constraint_step_le traj hreg k ω)

/-- **Global Almost-Sure KKT Convergence of TR-SSQP**:
under `IsRegularity`, `IsHeavyTailedOracle`, and polynomial schedules satisfying
`IsScheduleExponents sched.a₁ sched.a₂ sched.a₃ p`,
`lim_{k → ∞} (‖∇f_k + G_kᵀ λ_k‖ + ‖c_k‖) = 0` almost surely. -/
theorem tendsto_kkt_residual_zero_ae {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀)
    (hsched : IsScheduleExponents sched.a₁ sched.a₂ sched.a₃ p) :
    ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦
      ‖gradient prob.f (traj.x k ω) +
          WithLp.toLp 2 ((jacobianMatrix prob.c (traj.x k ω))ᵀ *ᵥ
            (lagrangianMultiplier (jacobianMatrix prob.c (traj.x k ω))
              (gradient prob.f (traj.x k ω))).ofLp)‖ +
        ‖prob.c (traj.x k ω)‖) atTop (𝓝 0) := by
  filter_upwards [tendsto_norm_optResidual_zero_ae traj hreg hora hsched,
    tendsto_norm_constraint_zero_ae traj hreg hora hsched] with ω hr hc
  simpa only [add_zero] using hr.add hc

/-- **Stacked KKT-vector convergence**: under `IsRegularity`, `IsHeavyTailedOracle`, and
`IsScheduleExponents sched.a₁ sched.a₂ sched.a₃ p`,
`‖∇ℒ_k‖ = √(‖r_k‖² + ‖c_k‖²) → 0` almost surely as `k → ∞`. -/
theorem tendsto_norm_kktVector_zero_ae {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀)
    (hsched : IsScheduleExponents sched.a₁ sched.a₂ sched.a₃ p) :
    ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦
      ‖kktVector
        (optResidual (jacobianMatrix prob.c (traj.x k ω)) (gradient prob.f (traj.x k ω)))
        (prob.c (traj.x k ω))‖) atTop (𝓝 0) := by
  have hGram : ∀ k ω, HasGramBounds (jacobianMatrix prob.c (traj.x k ω)) κ₁_G κ₂_G :=
    ((isRegularity_iff traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G).mp
      hreg).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  filter_upwards [tendsto_kkt_residual_zero_ae traj hreg hora hsched] with ω hsum
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum
  rw [← optResidual_eq_add_transpose_mul_lagrangianMultiplier
    (injective_transpose_mulVec_of_hasGramBounds (hGram k ω))]
  exact norm_kktVector_le_add _ _

end StepLipschitzAndMainTheorem

end Papers.arxiv_2609_30732
