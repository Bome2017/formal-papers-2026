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

public import Papers.arxiv_2609_30732.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.Probability.Independence.Conditional

/-!
# Trajectory Measurability, Integrability, and Banach Drop-Information Conditional Expectation

Measurability and `L¹(μ)`-integrability of trajectory gradients, stochastic gradient deviations,
mini-batch averages, Polyak momentum vectors, and tracking errors, together with the Banach-valued
drop-information conditional expectation identity under `CondIndep` for `arXiv:2609.30732`.

## Main declarations

* `Papers.arxiv_2609_30732.stronglyMeasurable_gradient_comp_x`,
  `Papers.arxiv_2609_30732.integrable_gradient_comp_x`,
  `Papers.arxiv_2609_30732.stronglyMeasurable_stochGrad_diff`,
  `Papers.arxiv_2609_30732.integrable_stochGrad_diff`,
  `Papers.arxiv_2609_30732.integrable_miniBatchGrad`,
  `Papers.arxiv_2609_30732.integrable_mVec`,
  `Papers.arxiv_2609_30732.integrable_trackingError`: trajectory measurability and `L¹(μ)`
  integrability.
* `Papers.arxiv_2609_30732.condExp_eq_of_condIndep_of_stronglyMeasurable_sup`: Banach-valued
  drop-information conditional expectation identity `μ[Y | mF ⊔ mG] =ᵐ[μ] μ[Y | mG]`.

## Source correspondence

* Section 3.1 & Appendix C.3:
  measurability, integrability, and conditional independence drop-information infrastructure.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set
open scoped BigOperators Gradient NNReal Topology

namespace Papers.arxiv_2609_30732

/-! ### 1. Measurability and Integrability along the Trajectory -/

section MeasurabilityAndIntegrability

/-- `ℱ k`-strong measurability of `ω ↦ gradient prob.f (traj.x k ω)` under `IsRegularity`. -/
theorem stronglyMeasurable_gradient_comp_x {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ gradient prob.f (traj.x k ω)) := by
  rw [isRegularity_iff] at hreg
  rcases hreg with ⟨hS_open, _, hxS, _, _, _, hf_lip, _⟩
  have hmeas : Measurable[ℱ k] (fun ω ↦ gradient prob.f (traj.x k ω)) := by
    refine @measurable_of_isOpen (EuclideanSpace ℝ (Fin d)) Ω _ _ _ (ℱ k) _ fun U hU ↦ ?_
    have hpre_eq :
        (fun ω ↦ gradient prob.f (traj.x k ω)) ⁻¹' U =
          traj.x k ⁻¹' (S ∩ gradient prob.f ⁻¹' U) := by
      ext ω
      exact ⟨fun h ↦ ⟨hxS k ω, h⟩, fun h ↦ h.2⟩
    rw [hpre_eq]
    have hopen : IsOpen (S ∩ gradient prob.f ⁻¹' U) :=
      hf_lip.continuousOn.isOpen_inter_preimage hS_open hU
    exact traj.adapted_x k hopen.measurableSet
  exact hmeas.stronglyMeasurable

/-- Integrability of the true gradient along the trajectory `x_k`. -/
theorem integrable_gradient_comp_x {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G) (k : ℕ) :
    Integrable (fun ω ↦ gradient prob.f (traj.x k ω)) μ := by
  have hsm : StronglyMeasurable (fun ω ↦ gradient prob.f (traj.x k ω)) :=
    (stronglyMeasurable_gradient_comp_x traj hreg k).mono (ℱ.le k)
  rw [isRegularity_iff] at hreg
  rcases hreg with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgf_le, _⟩
  exact Integrable.of_bound hsm.aestronglyMeasurable κ_grad_f
    (ae_of_all μ fun ω ↦ hgf_le k ω)

/-- Strong measurability of single-sample stochastic gradient noise w.r.t.
`ℱ k ⊔ comap (traj.ξ k i)`. -/
theorem stronglyMeasurable_stochGrad_diff {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀)
    (k : ℕ) (i : Fin (scheduleBatch sched.N₀ sched.a₃ k)) :
    StronglyMeasurable[ℱ k ⊔ MeasurableSpace.comap (traj.ξ k i) inferInstance]
      (fun ω ↦ prob.gradF (traj.x k ω) (traj.ξ k i ω) - gradient prob.f (traj.x k ω)) := by
  have hgradF_meas : Measurable (Function.uncurry prob.gradF) := hora.measurable_uncurry_gradF
  have hx_meas :
      Measurable[ℱ k ⊔ MeasurableSpace.comap (traj.ξ k i) inferInstance] (traj.x k) :=
    (traj.adapted_x k).mono le_sup_left le_rfl
  have hξ_meas :
      Measurable[ℱ k ⊔ MeasurableSpace.comap (traj.ξ k i) inferInstance] (traj.ξ k i) :=
    (@measurable_iff_comap_le Ω Ξ
      (ℱ k ⊔ MeasurableSpace.comap (traj.ξ k i) inferInstance) _ (traj.ξ k i)).mpr le_sup_right
  have hpair_meas :
      Measurable[ℱ k ⊔ MeasurableSpace.comap (traj.ξ k i) inferInstance]
        (fun ω ↦ (traj.x k ω, traj.ξ k i ω)) :=
    hx_meas.prodMk hξ_meas
  have hstoch_sm :
      StronglyMeasurable[ℱ k ⊔ MeasurableSpace.comap (traj.ξ k i) inferInstance]
        (fun ω ↦ prob.gradF (traj.x k ω) (traj.ξ k i ω)) :=
    (hgradF_meas.comp hpair_meas).stronglyMeasurable
  have hgrad_sm :
      StronglyMeasurable[ℱ k ⊔ MeasurableSpace.comap (traj.ξ k i) inferInstance]
        (fun ω ↦ gradient prob.f (traj.x k ω)) :=
    (stronglyMeasurable_gradient_comp_x traj hreg k).mono le_sup_left
  exact hstoch_sm.sub hgrad_sm

/-- `L¹(μ)` integrability of single-sample stochastic gradient noise. -/
theorem integrable_stochGrad_diff {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀)
    (k : ℕ) (i : Fin (scheduleBatch sched.N₀ sched.a₃ k)) :
    Integrable (fun ω ↦ prob.gradF (traj.x k ω) (traj.ξ k i ω) -
      gradient prob.f (traj.x k ω)) μ :=
  (hora.integrable_gradF k i).sub (integrable_gradient_comp_x traj hreg k)

/-- Integrability of the mini-batch stochastic gradient `g_k`. -/
theorem integrable_miniBatchGrad {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀) (k : ℕ) :
    Integrable (traj.miniBatchGrad k) μ := by
  let c : ℝ := (scheduleBatch sched.N₀ sched.a₃ k : ℝ)⁻¹
  have hsum : Integrable (fun ω ↦ ∑ i : Fin (scheduleBatch sched.N₀ sched.a₃ k),
      prob.gradF (traj.x k ω) (traj.ξ k i ω)) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hora.integrable_gradF k i
  have heq : traj.miniBatchGrad k =
      (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) ∘
        (fun ω ↦ ∑ i : Fin (scheduleBatch sched.N₀ sched.a₃ k),
          prob.gradF (traj.x k ω) (traj.ξ k i ω)) := by
    funext ω
    simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
    exact traj.miniBatchGrad_def k ω
  rw [heq]
  exact (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).integrable_comp hsum

/-- Integrability of the Polyak momentum vector `m_k`. -/
theorem integrable_mVec {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀) (k : ℕ) :
    Integrable (traj.mVec k) μ := by
  induction k with
  | zero =>
    have h0 : traj.mVec 0 = fun ω ↦
        (1 - scheduleMomentum sched.ν₀ sched.a₂ 0) • traj.mInit +
          ((scheduleMomentum sched.ν₀ sched.a₂ 0 •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (traj.miniBatchGrad 0 ω)) := by
      funext ω
      simpa only [smul_apply, ContinuousLinearMap.id_apply,
        ← traj.miniBatchGrad_def] using traj.mVec_zero ω
    rw [h0]
    exact (integrable_const _).add
      ((scheduleMomentum sched.ν₀ sched.a₂ 0 •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).integrable_comp
          (integrable_miniBatchGrad traj hora 0))
  | succ k ih =>
    have hs : traj.mVec (k + 1) = fun ω ↦
        ((1 - scheduleMomentum sched.ν₀ sched.a₂ (k + 1)) •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (traj.mVec k ω) +
          ((scheduleMomentum sched.ν₀ sched.a₂ (k + 1) •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
              (traj.miniBatchGrad (k + 1) ω)) := by
      funext ω
      simpa only [smul_apply, ContinuousLinearMap.id_apply,
        ← traj.miniBatchGrad_def] using traj.mVec_succ k ω
    rw [hs]
    exact (((1 - scheduleMomentum sched.ν₀ sched.a₂ (k + 1)) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).integrable_comp ih).add
      ((scheduleMomentum sched.ν₀ sched.a₂ (k + 1) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).integrable_comp
          (integrable_miniBatchGrad traj hora (k + 1)))

/-- Integrability of the tracking error `e_k = m_k - ∇f(x_k)`. -/
theorem integrable_trackingError {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀) (k : ℕ) :
    Integrable (traj.trackingError k) μ := by
  have h : traj.trackingError k = fun ω ↦ traj.mVec k ω - gradient prob.f (traj.x k ω) :=
    funext fun ω ↦ traj.trackingError_def k ω
  rw [h]
  exact (integrable_mVec traj hora k).sub (integrable_gradient_comp_x traj hreg k)

end MeasurabilityAndIntegrability

/-! ### 2. Banach-Valued Drop-Information Conditional Expectation Lemma -/

section DropInfoCondExp

private lemma condExp_ae_eq_of_tendsto_integral_sub
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {m₁ m₂ : MeasurableSpace Ω} {X : Ω → E} {Xseq : ℕ → Ω → E}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hX_int : Integrable X μ) (hseq_int : ∀ n, Integrable (Xseq n) μ)
    (hseq_eq : ∀ n, μ[Xseq n | m₁] =ᵐ[μ] μ[Xseq n | m₂])
    (htend : Tendsto (fun n ↦ ∫ ω, ‖X ω - Xseq n ω‖ ∂μ) atTop (𝓝 0)) :
    μ[X | m₁] =ᵐ[μ] μ[X | m₂] := by
  have hbound : ∀ n : ℕ, ∫ ω, ‖μ[X | m₁] ω - μ[X | m₂] ω‖ ∂μ ≤
      2 * ∫ ω, ‖X ω - Xseq n ω‖ ∂μ := fun n ↦ by
    have h1 : μ[X | m₁] - μ[Xseq n | m₁] =ᵐ[μ] μ[X - Xseq n | m₁] :=
      (condExp_sub hX_int (hseq_int n) m₁).symm
    have h2 : μ[X | m₂] - μ[Xseq n | m₂] =ᵐ[μ] μ[X - Xseq n | m₂] :=
      (condExp_sub hX_int (hseq_int n) m₂).symm
    have hae : (fun ω ↦ ‖μ[X | m₁] ω - μ[X | m₂] ω‖) ≤ᵐ[μ]
        (fun ω ↦ ‖μ[X - Xseq n | m₁] ω‖ + ‖μ[X - Xseq n | m₂] ω‖) := by
      filter_upwards [h1, h2, hseq_eq n] with ω hw1 hw2 hweq
      have hsplit : μ[X | m₁] ω - μ[X | m₂] ω =
          (μ[X | m₁] ω - μ[Xseq n | m₁] ω) - (μ[X | m₂] ω - μ[Xseq n | m₂] ω) := by
        rw [hweq]; abel
      rw [hsplit]
      have hw1' : μ[X | m₁] ω - μ[Xseq n | m₁] ω = μ[X - Xseq n | m₁] ω := hw1
      have hw2' : μ[X | m₂] ω - μ[Xseq n | m₂] ω = μ[X - Xseq n | m₂] ω := hw2
      rw [hw1', hw2']
      exact norm_sub_le _ _
    have hintL : Integrable (fun ω ↦ ‖μ[X | m₁] ω - μ[X | m₂] ω‖) μ :=
      (integrable_condExp.sub integrable_condExp).norm
    have hintR : Integrable (fun ω ↦ ‖μ[X - Xseq n | m₁] ω‖ + ‖μ[X - Xseq n | m₂] ω‖) μ :=
      integrable_condExp.norm.add integrable_condExp.norm
    calc ∫ ω, ‖μ[X | m₁] ω - μ[X | m₂] ω‖ ∂μ
        ≤ ∫ ω, (‖μ[X - Xseq n | m₁] ω‖ + ‖μ[X - Xseq n | m₂] ω‖) ∂μ :=
          integral_mono_ae hintL hintR hae
      _ = ∫ ω, ‖μ[X - Xseq n | m₁] ω‖ ∂μ + ∫ ω, ‖μ[X - Xseq n | m₂] ω‖ ∂μ :=
          integral_add integrable_condExp.norm integrable_condExp.norm
      _ ≤ ∫ ω, ‖(X - Xseq n) ω‖ ∂μ + ∫ ω, ‖(X - Xseq n) ω‖ ∂μ :=
          add_le_add (integral_norm_condExp_le (X - Xseq n))
            (integral_norm_condExp_le (X - Xseq n))
      _ = 2 * ∫ ω, ‖X ω - Xseq n ω‖ ∂μ := by simp only [Pi.sub_apply]; ring
  have hlim0 : Tendsto (fun n ↦ 2 * ∫ ω, ‖X ω - Xseq n ω‖ ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using htend.const_mul 2
  have hle0 : ∫ ω, ‖μ[X | m₁] ω - μ[X | m₂] ω‖ ∂μ ≤ 0 :=
    ge_of_tendsto hlim0 (Eventually.of_forall hbound)
  have heq0 : ∫ ω, ‖μ[X | m₁] ω - μ[X | m₂] ω‖ ∂μ = 0 :=
    le_antisymm hle0 (integral_nonneg fun _ ↦ norm_nonneg _)
  have hae0 : (fun ω ↦ ‖μ[X | m₁] ω - μ[X | m₂] ω‖) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _)
      (integrable_condExp.sub integrable_condExp).norm).mp heq0
  filter_upwards [hae0] with ω hω
  exact sub_eq_zero.mp (norm_eq_zero.mp hω)

private lemma condExp_indicator_sup_eq_of_condIndep_sup
    {Ω : Type*} (mF mG mH : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ)
    (hCI : CondIndep mG mF mH hmG μ)
    {s : Set Ω} (hs : MeasurableSet[mG ⊔ mH] s) :
    μ[s.indicator (fun _ ↦ (1 : ℝ)) | mF ⊔ mG] =ᵐ[μ] μ[s.indicator (fun _ ↦ (1 : ℝ)) | mG] := by
  classical
  have hmFG : mF ⊔ mG ≤ mΩ := sup_le hmF hmG
  have hmGH : mG ⊔ mH ≤ mΩ := sup_le hmG hmH
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ ↦ μ[t.indicator (fun _ ↦ (1 : ℝ)) | mF ⊔ mG] =ᵐ[μ]
      μ[t.indicator (fun _ ↦ (1 : ℝ)) | mG])
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet mG mH)
    (MeasurableSpace.isPiSystem_inter_measurableSet mG mH) ?_ ?_ ?_ ?_ s hs
  · simp only [Set.indicator_empty]
    change μ[0 | mF ⊔ mG] =ᵐ[μ] μ[0 | mG]
    rw [condExp_zero, condExp_zero]
  · rintro t ⟨tG, tH, htG, htH, rfl⟩
    let fG : Ω → ℝ := tG.indicator (fun _ ↦ (1 : ℝ))
    let fH : Ω → ℝ := tH.indicator (fun _ ↦ (1 : ℝ))
    have hfg : (tG ∩ tH).indicator (fun _ ↦ (1 : ℝ)) = fG * fH :=
      Set.inter_indicator_one
    have hfG_smG : StronglyMeasurable[mG] fG :=
      StronglyMeasurable.indicator stronglyMeasurable_const htG
    have hfG_smFG : StronglyMeasurable[mF ⊔ mG] fG := hfG_smG.mono le_sup_right
    have hfG_bdd : ∀ᵐ ω ∂μ, ‖fG ω‖ ≤ 1 := ae_of_all μ fun ω ↦ by
      by_cases hω : ω ∈ tG <;> simp [fG, hω]
    have hfH_int : Integrable fH μ :=
      Integrable.indicator (integrable_const (1 : ℝ)) (hmH _ htH)
    have hL := condExp_stronglyMeasurable_mul_of_bound hmFG hfG_smFG hfH_int 1 hfG_bdd
    have hR := condExp_stronglyMeasurable_mul_of_bound hmG hfG_smG hfH_int 1 hfG_bdd
    have hdrop := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmF hmG hmH hCI htH
    rw [hfg]
    refine hL.trans ?_
    filter_upwards [hR, hdrop] with ω hRω hdω
    change fG ω * μ[fH | mF ⊔ mG] ω = μ[fG * fH | mG] ω
    rw [hRω]
    change fG ω * μ[fH | mF ⊔ mG] ω = fG ω * μ[fH | mG] ω
    rw [hdω]
  · intro t ht iht
    have ht_m : MeasurableSet t := hmGH _ ht
    have h1_int : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := integrable_const 1
    have ht_int : Integrable (t.indicator (fun _ ↦ (1 : ℝ))) μ := h1_int.indicator ht_m
    have hcompl_eq : tᶜ.indicator (fun _ ↦ (1 : ℝ)) =
        (fun _ ↦ (1 : ℝ)) - t.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hω : ω ∈ t <;> simp [hω]
    rw [hcompl_eq]
    have hL := condExp_sub h1_int ht_int (mF ⊔ mG)
    have hR := condExp_sub h1_int ht_int mG
    have hcL : μ[fun _ : Ω ↦ (1 : ℝ) | mF ⊔ mG] = fun _ ↦ (1 : ℝ) := condExp_const hmFG 1
    have hcR : μ[fun _ : Ω ↦ (1 : ℝ) | mG] = fun _ ↦ (1 : ℝ) := condExp_const hmG 1
    filter_upwards [hL, hR, iht] with ω hLω hRω ihω
    rw [hLω, hRω]
    change μ[fun _ : Ω ↦ (1 : ℝ) | mF ⊔ mG] ω - μ[t.indicator (fun _ ↦ (1 : ℝ)) | mF ⊔ mG] ω =
      μ[fun _ : Ω ↦ (1 : ℝ) | mG] ω - μ[t.indicator (fun _ ↦ (1 : ℝ)) | mG] ω
    rw [hcL, hcR, ihω]
  · intro f hdisj hfm ihf
    have hfm0 : ∀ n, MeasurableSet (f n) := fun n ↦ hmGH _ (hfm n)
    have hu_m : MeasurableSet (⋃ n, f n) := MeasurableSet.iUnion hfm0
    let X : Ω → ℝ := (⋃ n, f n).indicator (fun _ ↦ (1 : ℝ))
    let Xseq : ℕ → Ω → ℝ := fun N ↦ ∑ n ∈ Finset.range N, (f n).indicator (fun _ ↦ (1 : ℝ))
    have hX_int : Integrable X μ := (integrable_const (1 : ℝ)).indicator hu_m
    have hseq_int : ∀ N, Integrable (Xseq N) μ := fun N ↦
      (integrable_finsetSum (Finset.range N) fun n _ ↦
        (integrable_const (1 : ℝ)).indicator (hfm0 n)).congr
        (ae_of_all μ fun ω ↦ (Finset.sum_apply ω (Finset.range N) _).symm)
    have hseq_eq : ∀ N, μ[Xseq N | mF ⊔ mG] =ᵐ[μ] μ[Xseq N | mG] := fun N ↦ by
      have hL := condExp_finsetSum (μ := μ) (m := mF ⊔ mG) (s := Finset.range N)
        (f := fun n ↦ (f n).indicator (fun _ ↦ (1 : ℝ)))
        fun n _ ↦ (integrable_const (1 : ℝ)).indicator (hfm0 n)
      have hR := condExp_finsetSum (μ := μ) (m := mG) (s := Finset.range N)
        (f := fun n ↦ (f n).indicator (fun _ ↦ (1 : ℝ)))
        fun n _ ↦ (integrable_const (1 : ℝ)).indicator (hfm0 n)
      have hball : ∀ᵐ ω ∂μ, ∀ n ∈ Finset.range N,
          μ[(f n).indicator (fun _ ↦ (1 : ℝ)) | mF ⊔ mG] ω =
            μ[(f n).indicator (fun _ ↦ (1 : ℝ)) | mG] ω := by
        simpa only [Finset.mem_coe] using
          (ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr fun n _ ↦ ihf n
      refine hL.trans ?_
      filter_upwards [hR, hball] with ω hRω hω
      rw [hRω, Finset.sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl hω
    have htend_pt : ∀ ω, Tendsto (fun N ↦ ‖X ω - Xseq N ω‖) atTop (𝓝 0) := fun ω ↦ by
      by_cases hω : ω ∈ ⋃ n, f n
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hω
        have hX_val : X ω = 1 := Set.indicator_of_mem hω _
        have hseq_val : ∀ N > k, Xseq N ω = 1 := fun N hNk ↦ by
          dsimp only [Xseq]
          rw [Finset.sum_apply, Finset.sum_eq_single k]
          · exact Set.indicator_of_mem hk _
          · intro n _ hnk
            exact Set.indicator_of_notMem (fun hn ↦ Set.disjoint_left.mp (hdisj hnk) hn hk) _
          · intro hkN
            exact absurd (Finset.mem_range.mpr hNk) hkN
        refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN ↦ ?_
        rw [hX_val, hseq_val N hN, sub_self, norm_zero]
      · have hX_val : X ω = 0 := Set.indicator_of_notMem hω _
        have hseq_val : ∀ N, Xseq N ω = 0 := fun N ↦ by
          dsimp only [Xseq]
          rw [Finset.sum_apply]
          exact Finset.sum_eq_zero fun n _ ↦
            Set.indicator_of_notMem (fun hn ↦ hω (Set.mem_iUnion.mpr ⟨n, hn⟩)) _
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ ?_
        rw [hX_val, hseq_val N, sub_zero, norm_zero]
    have hbound : ∀ N, ∀ᵐ ω ∂μ, ‖‖X ω - Xseq N ω‖‖ ≤ (1 : ℝ) := fun N ↦ ae_of_all μ fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hX01 : 0 ≤ X ω ∧ X ω ≤ 1 := by
        by_cases hω : ω ∈ ⋃ n, f n <;> simp [X, hω]
      have hS01 : 0 ≤ Xseq N ω ∧ Xseq N ω ≤ 1 := by
        constructor
        · dsimp only [Xseq]
          rw [Finset.sum_apply]
          exact Finset.sum_nonneg fun n _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        · by_cases hω : ∃ k ∈ Finset.range N, ω ∈ f k
          · obtain ⟨k, hkN, hk⟩ := hω
            dsimp only [Xseq]
            rw [Finset.sum_apply, Finset.sum_eq_single k]
            · rw [Set.indicator_of_mem hk]
            · intro n _ hnk
              rw [Set.indicator_of_notMem (fun hn ↦ Set.disjoint_left.mp (hdisj hnk) hn hk)]
            · intro hkN'; exact absurd hkN hkN'
          · push Not at hω
            dsimp only [Xseq]
            rw [Finset.sum_apply, Finset.sum_eq_zero fun n hn ↦
              Set.indicator_of_notMem (hω n hn) _]
            exact zero_le_one
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
    have htend_int : Tendsto (fun N ↦ ∫ ω, ‖X ω - Xseq N ω‖ ∂μ) atTop (𝓝 0) := by
      change Tendsto (fun N ↦ ∫ ω, ‖(X - Xseq N) ω‖ ∂μ) atTop (𝓝 0)
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
        (fun _ ↦ (1 : ℝ)) (fun N ↦ (hX_int.sub (hseq_int N)).norm.aestronglyMeasurable)
        (integrable_const (1 : ℝ)) hbound (ae_of_all μ htend_pt)
    exact condExp_ae_eq_of_tendsto_integral_sub hX_int hseq_int hseq_eq htend_int

private lemma condExp_simpleFunc_dropInfo
    {Ω E : Type*} (mF mG mH : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ)
    (hCI : CondIndep mG mF mH hmG μ)
    (g : @SimpleFunc Ω (mG ⊔ mH) E) :
    μ[g | mF ⊔ mG] =ᵐ[μ] μ[g | mG] := by
  have hmGH : mG ⊔ mH ≤ mΩ := sup_le hmG hmH
  refine @SimpleFunc.induction Ω E (mG ⊔ mH) _ (fun h ↦ μ[h | mF ⊔ mG] =ᵐ[μ] μ[h | mG])
    (fun c s hs ↦ ?_) (fun g₁ g₂ _ h₁ h₂ ↦ ?_) g
  · have hsm : ((@SimpleFunc.piecewise Ω E (mG ⊔ mH) s hs
        (@SimpleFunc.const Ω E (mG ⊔ mH) c) (@SimpleFunc.const Ω E (mG ⊔ mH) 0)) : Ω → E) =
        fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) ω • c := by
      ext ω
      by_cases hω : ω ∈ s
      · simp [@SimpleFunc.piecewise_apply Ω E (mG ⊔ mH), hω]
      · simp [@SimpleFunc.piecewise_apply Ω E (mG ⊔ mH), hω]
    rw [hsm]
    let T : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ c
    have hT_eq : (fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) ω • c) =
        T ∘ s.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [T]
    have hs1_int : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator (hmGH _ hs)
    rw [hT_eq]
    have hL := (T.comp_condExp_comm hs1_int (m := mF ⊔ mG)).symm
    have hR := (T.comp_condExp_comm hs1_int (m := mG)).symm
    have hdrop := condExp_indicator_sup_eq_of_condIndep_sup mF mG mH hmF hmG hmH hCI hs
    filter_upwards [hL, hR, hdrop] with ω hLω hRω hdω
    rw [hLω, hRω]
    simp only [Function.comp_apply]
    rw [hdω]
  · have hg₁_int : Integrable (g₁ : Ω → E) μ := by
      obtain ⟨C₁, hC₁⟩ := @SimpleFunc.exists_forall_norm_le Ω E (mG ⊔ mH) _ g₁
      have hsm₁ : StronglyMeasurable (g₁ : Ω → E) :=
        (@SimpleFunc.stronglyMeasurable Ω E (mG ⊔ mH) _ g₁).mono hmGH
      exact Integrable.of_bound hsm₁.aestronglyMeasurable C₁ (ae_of_all μ hC₁)
    have hg₂_int : Integrable (g₂ : Ω → E) μ := by
      obtain ⟨C₂, hC₂⟩ := @SimpleFunc.exists_forall_norm_le Ω E (mG ⊔ mH) _ g₂
      have hsm₂ : StronglyMeasurable (g₂ : Ω → E) :=
        (@SimpleFunc.stronglyMeasurable Ω E (mG ⊔ mH) _ g₂).mono hmGH
      exact Integrable.of_bound hsm₂.aestronglyMeasurable C₂ (ae_of_all μ hC₂)
    have hsum_eq : ((g₁ + g₂ : @SimpleFunc Ω (mG ⊔ mH) E) : Ω → E) =
        (g₁ : Ω → E) + (g₂ : Ω → E) := rfl
    rw [hsum_eq]
    filter_upwards [condExp_add hg₁_int hg₂_int (mF ⊔ mG),
      condExp_add hg₁_int hg₂_int mG, h₁, h₂] with ω hL hR h1ω h2ω
    rw [hL, hR]
    simp only [Pi.add_apply]
    rw [h1ω, h2ω]

/-- Drop-information identity for Banach-valued `mG ⊔ mH`-strongly measurable observables
under `CondIndep mG mF mH hmG μ`. -/
theorem condExp_eq_of_condIndep_of_stronglyMeasurable_sup
    {Ω E : Type*} (mF mG mH : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ)
    (hCI : CondIndep mG mF mH hmG μ)
    {Y : Ω → E} (hY_sm : StronglyMeasurable[mG ⊔ mH] Y) (hY_int : Integrable Y μ) :
    μ[Y | mF ⊔ mG] =ᵐ[μ] μ[Y | mG] := by
  classical
  have hmGH : mG ⊔ mH ≤ mΩ := sup_le hmG hmH
  let Ytrunc : ℕ → Ω → E := fun n ω ↦ if ‖Y ω‖ ≤ (n : ℝ) then Y ω else 0
  have hYtrunc_sm : ∀ n, StronglyMeasurable[mG ⊔ mH] (Ytrunc n) := fun n ↦ by
    have hmeas : MeasurableSet[mG ⊔ mH] {ω | ‖Y ω‖ ≤ (n : ℝ)} :=
      @measurableSet_le ℝ Ω _ _ _ (mG ⊔ mH) _ _ _ _ _ hY_sm.norm.measurable
        (@measurable_const ℝ Ω _ (mG ⊔ mH) (n : ℝ))
    exact StronglyMeasurable.ite hmeas hY_sm stronglyMeasurable_const
  have hYtrunc_int : ∀ n, Integrable (Ytrunc n) μ := fun n ↦ by
    refine Integrable.mono' (g := fun ω ↦ ‖Y ω‖) hY_int.norm
      ((hYtrunc_sm n).mono hmGH).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ ?_)
    dsimp only [Ytrunc]
    split_ifs <;> simp [norm_nonneg]
  have hYtrunc_eq : ∀ n, μ[Ytrunc n | mF ⊔ mG] =ᵐ[μ] μ[Ytrunc n | mG] := fun n ↦ by
    let Zseq : ℕ → Ω → E := fun k ω ↦ (hYtrunc_sm n).approxBounded (n : ℝ) k ω
    have hZseq_int : ∀ k, Integrable (Zseq k) μ := fun k ↦ by
      have hsm_k : StronglyMeasurable (Zseq k) :=
        (@SimpleFunc.stronglyMeasurable Ω E (mG ⊔ mH) _
          ((hYtrunc_sm n).approxBounded (n : ℝ) k)).mono hmGH
      exact Integrable.of_bound hsm_k.aestronglyMeasurable (n : ℝ)
        (ae_of_all μ fun ω ↦ (hYtrunc_sm n).norm_approxBounded_le (Nat.cast_nonneg n) k ω)
    have hZseq_eq : ∀ k, μ[Zseq k | mF ⊔ mG] =ᵐ[μ] μ[Zseq k | mG] := fun k ↦
      condExp_simpleFunc_dropInfo mF mG mH hmF hmG hmH hCI
        ((hYtrunc_sm n).approxBounded (n : ℝ) k)
    have hZ_norm : ∀ ω, ‖Ytrunc n ω‖ ≤ (n : ℝ) := fun ω ↦ by
      dsimp only [Ytrunc]
      split_ifs with h
      · exact h
      · rw [norm_zero]; exact Nat.cast_nonneg n
    have hZ_tend_pt : ∀ ω, Tendsto (fun k ↦ ‖Ytrunc n ω - Zseq k ω‖) atTop (𝓝 0) := fun ω ↦ by
      have ht := (hYtrunc_sm n).tendsto_approxBounded_of_norm_le (hZ_norm ω)
      simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := Ytrunc n ω)).sub ht).norm
    have hZ_bound : ∀ k, ∀ᵐ ω ∂μ, ‖‖Ytrunc n ω - Zseq k ω‖‖ ≤ 2 * (n : ℝ) := fun k ↦
      ae_of_all μ fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖Ytrunc n ω - Zseq k ω‖ ≤ ‖Ytrunc n ω‖ + ‖Zseq k ω‖ := norm_sub_le _ _
          _ ≤ (n : ℝ) + (n : ℝ) := add_le_add (hZ_norm ω)
              ((hYtrunc_sm n).norm_approxBounded_le (Nat.cast_nonneg n) k ω)
          _ = 2 * (n : ℝ) := by ring
    have hZ_tend : Tendsto (fun k ↦ ∫ ω, ‖Ytrunc n ω - Zseq k ω‖ ∂μ) atTop (𝓝 0) := by
      change Tendsto (fun k ↦ ∫ ω, ‖(Ytrunc n - Zseq k) ω‖ ∂μ) atTop (𝓝 0)
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
        (fun _ ↦ 2 * (n : ℝ))
        (fun k ↦ ((hYtrunc_int n).sub (hZseq_int k)).norm.aestronglyMeasurable)
        (integrable_const (2 * (n : ℝ))) hZ_bound (ae_of_all μ hZ_tend_pt)
    exact condExp_ae_eq_of_tendsto_integral_sub (hYtrunc_int n) hZseq_int hZseq_eq hZ_tend
  have hYtrunc_tend_pt : ∀ ω, Tendsto (fun n ↦ ‖Y ω - Ytrunc n ω‖) atTop (𝓝 0) := fun ω ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖Y ω‖
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hle : ‖Y ω‖ ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    simp only [Ytrunc, hle, ↓reduceIte, sub_self, norm_zero]
  have hYtrunc_bound : ∀ n, ∀ᵐ ω ∂μ, ‖‖Y ω - Ytrunc n ω‖‖ ≤ ‖Y ω‖ := fun n ↦
    ae_of_all μ fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      dsimp only [Ytrunc]
      split_ifs <;> simp [norm_nonneg]
  have hYtrunc_tend : Tendsto (fun n ↦ ∫ ω, ‖Y ω - Ytrunc n ω‖ ∂μ) atTop (𝓝 0) := by
    change Tendsto (fun n ↦ ∫ ω, ‖(Y - Ytrunc n) ω‖ ∂μ) atTop (𝓝 0)
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun ω ↦ ‖Y ω‖) (fun n ↦ (hY_int.sub (hYtrunc_int n)).norm.aestronglyMeasurable)
      hY_int.norm hYtrunc_bound (ae_of_all μ hYtrunc_tend_pt)
  exact condExp_ae_eq_of_tendsto_integral_sub hY_int hYtrunc_int hYtrunc_eq hYtrunc_tend

end DropInfoCondExp

end Papers.arxiv_2609_30732
