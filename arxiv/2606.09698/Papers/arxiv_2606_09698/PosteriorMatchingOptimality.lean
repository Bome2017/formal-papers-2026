module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, "Optimal Feedback Communication
   with Information Maximization and Distortion Minimization", arXiv:2606.09698 (v1),
   https://arxiv.org/abs/2606.09698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09698.PosteriorMatching

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sufficiency and Essential Uniqueness of Posterior Matching (Theorem 3)

This module formalizes Theorem 3 (`\label{th:info_max_dist_min}`) of Aolin Xu, *Optimal Feedback
Communication with Information Maximization and Distortion Minimization*, `arXiv:2606.09698v1`,
proving both sufficiency and essential almost-everywhere uniqueness of permuted posterior
matching for the step-$t$ information maximization-distortion minimization problem under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.09698».splicePosteriorMatchingEncoder`: prefix-preserving spliced competitor
  replacing step $t$ of an encoder sequence by a permuted posterior matching step and extending
  remaining steps $s > t$ with canonical posterior matching.
* `Papers.«arxiv-2606.09698».isInfoMaxMMSEOptimal_of_ae_eq_permutedPosteriorMatchingStep`,
  `Papers.«arxiv-2606.09698».permutedPosteriorMatching_isInfoMaxMMSEOptimal`,
  `Papers.«arxiv-2606.09698».posteriorMatching_isInfoMaxMMSEOptimal`:
  Theorem 3 sufficiency (`\label{th:info_max_dist_min}`, `\eqref{eq:enc_info_max_d_min}`,
  `\eqref{eq:posterior_matching}`): under input identifiability, uniform capacity-achieving input,
  and compound-symmetric channel information matrix $\boldsymbol{K}$, any permuted (and in
  particular canonical) posterior matching encoder solves `\eqref{eq:opt_mmse}` at every step $t$.
* `Papers.«arxiv-2606.09698».eq_permutedPosteriorMatchingStep_ae_of_isInfoMaxMMSEOptimal`,
  `Papers.«arxiv-2606.09698».ae_eq_permutedPosteriorMatchingStep_of_isInfoMaxMMSEOptimal`:
  Theorem 3 essential uniqueness: every optimal encoder sequence agrees conditional-a.e. at step
  $t$ with `permutedPosteriorMatchingStep (σ_y y_prev) ν_{y_prev}` for a history-dependent
  permutation $\sigma_y$.

## Source correspondence

* Theorem 3 sufficiency (`\label{th:info_max_dist_min}`, `\eqref{eq:enc_info_max_d_min}`,
  `\eqref{eq:phi_info_max_d_min}`, `arXiv:2606.09698v1`, lines 453–488):
  `isInfoMaxMMSEOptimal_of_ae_eq_permutedPosteriorMatchingStep`,
  `permutedPosteriorMatching_isInfoMaxMMSEOptimal`, `posteriorMatching_isInfoMaxMMSEOptimal`.
* Theorem 3 essential uniqueness (`\label{th:info_max_dist_min}`, `arXiv:2606.09698v1`, lines
  465–484): `eq_permutedPosteriorMatchingStep_ae_of_isInfoMaxMMSEOptimal`,
  `ae_eq_permutedPosteriorMatchingStep_of_isInfoMaxMMSEOptimal`.
-/

public section

open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2606_09698

section Theorem3Helpers

private lemma feedback_measurable_X {k l n : ℕ} (s : Fin n) :
    Measurable (fun ω : ℝ × (Fin n → Fin k) × (Fin n → Fin l) ↦ ω.2.1 s) :=
  (measurable_pi_apply s).comp (measurable_fst.comp measurable_snd)

private lemma feedback_measurable_Y {k l n : ℕ} (s : Fin n) :
    Measurable (fun ω : ℝ × (Fin n → Fin k) × (Fin n → Fin l) ↦ ω.2.2 s) :=
  (measurable_pi_apply s).comp (measurable_snd.comp measurable_snd)

private lemma feedback_measurable_outputPrefix {k l n : ℕ} (t : Fin n) :
    Measurable (outputPrefix (fun (i : Fin n)
      (ω : ℝ × (Fin n → Fin k) × (Fin n → Fin l)) ↦ ω.2.2 i) t) :=
  measurable_outputPrefix feedback_measurable_Y t

private lemma mutualInfoRV_eq_mul_channelCapacity_of_mem_infoMaxEncoders
    {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW]
    (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (hcap_unif : IsCapacityAchieving κ (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))))
    (φ : EncoderSeq ℝ (Fin k) (Fin l) n) (hφ : IsMeasurableEncoderSeq φ)
    (hmem : φ ∈ infoMaxEncoders μW κ n) :
    mutualInfoRV (fun ω ↦ ω.1) (outputTuple fun i ω ↦ ω.2.2 i) (feedbackMeasure μW κ φ hφ) =
      (n : ℝ≥0∞) * channelCapacity κ := by
  let φ_pm := posteriorMatchingEncoder (n := n) μW κ
  have hpm_meas : IsMeasurableEncoderSeq φ_pm := measurable_posteriorMatchingEncoder μW κ
  have hFB := (isDeterministicFeedbackProcess_iff.1
    (isDeterministicFeedbackProcess_feedbackMeasure μW κ φ hφ)).1
  have hopt_pm : mutualInfoRV (fun ω ↦ ω.1) (outputTuple fun i ω ↦ ω.2.2 i)
      (feedbackMeasure μW κ φ_pm hpm_meas) = (n : ℝ≥0∞) * channelCapacity κ :=
    mutualInfoRV_permutedPosteriorMatching_eq μW κ hcap_unif _
  obtain ⟨_, hmax⟩ := mem_infoMaxEncoders_iff.mp hmem
  exact le_antisymm hFB.mutualInfoRV_le_mul_channelCapacity
    (hopt_pm ▸ hmax φ_pm hpm_meas)

private lemma infoMax_step_facts {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW] (hw2 : MemLp id 2 μW)
    (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (hId : IsInputIdentifiableChannel κ)
    (hcap_unif : IsCapacityAchieving κ (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))))
    (φ : EncoderSeq ℝ (Fin k) (Fin l) n) (hφ : IsMeasurableEncoderSeq φ)
    (hmem : φ ∈ infoMaxEncoders μW κ n) (t : Fin n) :
    let P := feedbackMeasure μW κ φ hφ
    let unif : Measure (Fin k) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))
    Integrable (Prod.fst : ℝ × (Fin n → Fin k) × (Fin n → Fin l) → ℝ) P ∧
      P.map (fun ω ↦ ω.2.1 t) = unif ∧
      ((fun ω ↦ ω.2.1 t) ⟂ᵢ[P] outputPrefix (fun i ω ↦ ω.2.2 i) t) ∧
      (∀ y_prev : Fin t.1 → Fin l,
        P (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) ≠ 0 →
        let ν := (P[|outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map Prod.fst
        IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧ Integrable id ν ∧
          condPosteriorMeanVec P Prod.fst (fun i ω ↦ ω.2.2 i) (fun i ω ↦ ω.2.1 i)
            unif t y_prev = partitionIntegralVec ν (inducedQuantilePartition φ t ν y_prev) ∧
          IsUnitIntervalPartition (inducedQuantilePartition φ t ν y_prev) ∧
          (∀ i : Fin k, volume.real (inducedQuantilePartition φ t ν y_prev i) = (k : ℝ)⁻¹)) := by
  intro P unif
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_feedbackMeasure μW κ φ hφ
  have hdet := isDeterministicFeedbackProcess_iff.1
    (isDeterministicFeedbackProcess_feedbackMeasure μW κ φ hφ)
  have hW_lp : MemLp (Prod.fst : ℝ × (Fin n → Fin k) × (Fin n → Fin l) → ℝ) 2 P :=
    memLp_fst_feedbackMeasure μW κ φ hφ hw2
  have hW_int : Integrable (Prod.fst : ℝ × (Fin n → Fin k) × (Fin n → Fin l) → ℝ) P :=
    hW_lp.integrable (by norm_num)
  have hmax := mutualInfoRV_eq_mul_channelCapacity_of_mem_infoMaxEncoders
    μW κ hcap_unif φ hφ hmem
  have hnece := hdet.1.necessary_of_mutualInfoRV_eq_mul_channelCapacity_fintype hId hmax t
  have hX_law : P.map (fun ω ↦ ω.2.1 t) = unif := hnece.2.2.1 unif hcap_unif
  have hX_ind : (fun ω ↦ ω.2.1 t) ⟂ᵢ[P] outputPrefix (fun i ω ↦ ω.2.2 i) t := hnece.2.2.2
  refine ⟨hW_int, hX_law, hX_ind, fun y_prev hy0 ↦ ?_⟩
  let A := outputPrefix (fun (i : Fin n) (ω : ℝ × (Fin n → Fin k) × (Fin n → Fin l)) ↦ ω.2.2 i)
    t ⁻¹' {y_prev}
  let ν := (P[|A]).map Prod.fst
  have hA : MeasurableSet A :=
    feedback_measurable_outputPrefix t (MeasurableSet.singleton y_prev)
  have hcond_prob : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hy0
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hν_null : NullSingletonClass ν := nullSingletonClass_cond_map_fst μW κ φ hφ hA
  have hν_int : Integrable id ν := by
    refine (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).2 ?_
    simp only [ProbabilityTheory.cond]
    exact hW_int.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hy0)
  have hb_eq := condPosteriorMeanVec_eq_partitionIntegralVec (X := fun s ω ↦ ω.2.1 s)
    measurable_fst hW_int (feedback_measurable_X t) feedback_measurable_Y
    (isMeasurableEncoderSeq_iff.1 hφ t) (hdet.2.2 t) hX_law hX_ind hy0
  have hpart := isUnitIntervalPartition_inducedQuantilePartition
    (isMeasurableEncoderSeq_iff.1 hφ t) ν y_prev
  have hvol : ∀ i : Fin k, volume.real (inducedQuantilePartition φ t ν y_prev i) = (k : ℝ)⁻¹ := by
    intro i
    have hv := volume_real_inducedQuantilePartition_eq (X := fun s ω ↦ ω.2.1 s)
      measurable_fst (feedback_measurable_X t) feedback_measurable_Y
      (isMeasurableEncoderSeq_iff.1 hφ t) (hdet.2.2 t) hX_law hX_ind hy0 i
    have hunif_i : unif.real {i} = (k : ℝ)⁻¹ := by
      rw [measureReal_def, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
        Fintype.card_fin, one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    exact hv.trans hunif_i
  exact ⟨hν_prob, hν_null, hν_int, hb_eq, hpart, hvol⟩

private noncomputable def condStepExpectedSq {k l n : ℕ}
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l)) (φ : EncoderSeq ℝ (Fin k) (Fin l) n)
    (hφ : IsMeasurableEncoderSeq φ) (t : Fin n) (y_prev : Fin t.1 → Fin l) : ℝ :=
  let P := feedbackMeasure μW κ φ hφ
  let unif : Measure (Fin k) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))
  let b := condPosteriorMeanVec P Prod.fst (fun i ω ↦ ω.2.2 i) (fun i ω ↦ ω.2.1 i) unif t y_prev
  dotProduct b ((channelInfoMatrix κ unif).mulVec b)

private lemma integral_condExp_sq_prefix_eq_sum_quadForm {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW] (hw2 : MemLp id 2 μW)
    (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (hId : IsInputIdentifiableChannel κ)
    (hcap_unif : IsCapacityAchieving κ (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))))
    (φ : EncoderSeq ℝ (Fin k) (Fin l) n) (hφ : IsMeasurableEncoderSeq φ)
    (hmem : φ ∈ infoMaxEncoders μW κ n) (t : Fin n) :
    let P := feedbackMeasure μW κ φ hφ
    let Z_le := prefixTake (t.1 + 1) (Nat.succ_le_of_lt t.2) ∘ outputTuple (fun i ω ↦ ω.2.2 i)
    ∫ ω, P[Prod.fst | MeasurableSpace.comap Z_le inferInstance] ω ^ 2 ∂P =
      ∑ y_prev : Fin t.1 → Fin l,
        P.real (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) *
          condStepExpectedSq μW κ φ hφ t y_prev := by
  intro P Z_le
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_feedbackMeasure μW κ φ hφ
  have hdet := isDeterministicFeedbackProcess_iff.1
    (isDeterministicFeedbackProcess_feedbackMeasure μW κ φ hφ)
  have hW_lp : MemLp (Prod.fst : ℝ × (Fin n → Fin k) × (Fin n → Fin l) → ℝ) 2 P :=
    memLp_fst_feedbackMeasure μW κ φ hφ hw2
  have hmax := mutualInfoRV_eq_mul_channelCapacity_of_mem_infoMaxEncoders
    μW κ hcap_unif φ hφ hmem
  obtain ⟨hW_int, hX_law, hX_ind, _⟩ := infoMax_step_facts μW hw2 κ hId hcap_unif φ hφ hmem t
  rw [integral_condExp_sq_prefix_eq_sum_fiberMean hW_lp feedback_measurable_X feedback_measurable_Y
    hdet.1 hId hmax hcap_unif t]
  refine Finset.sum_congr rfl fun y_prev _ ↦ ?_
  by_cases hy0 : P (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) = 0
  · simp [measureReal_def, hy0]
  · congr 1
    exact condStepExpectedSq_eq_quadForm measurable_fst hW_int feedback_measurable_X
      feedback_measurable_Y hdet.1 hX_law hX_ind hy0

private lemma condStepExpectedSq_le_contiguous {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW] (hw2 : MemLp id 2 μW)
    (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (hId : IsInputIdentifiableChannel κ)
    (hcap_unif : IsCapacityAchieving κ (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))))
    (hK : HasEqualDiagAndOffDiag (channelInfoMatrix κ
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k)))))
    (φ : EncoderSeq ℝ (Fin k) (Fin l) n) (hφ : IsMeasurableEncoderSeq φ)
    (hmem : φ ∈ infoMaxEncoders μW κ n) (t : Fin n) (y_prev : Fin t.1 → Fin l)
    (hy0 : feedbackMeasure μW κ φ hφ
      (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) ≠ 0)
    (σ : Equiv.Perm (Fin k)) :
    let P := feedbackMeasure μW κ φ hφ
    let ν := (P[|outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map Prod.fst
    let b_star := partitionIntegralVec ν (contiguousPartition k σ)
    let unif : Measure (Fin k) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))
    condStepExpectedSq μW κ φ hφ t y_prev ≤
      dotProduct b_star ((channelInfoMatrix κ unif).mulVec b_star) := by
  intro P ν b_star unif
  obtain ⟨_, _, _, hfiber⟩ := infoMax_step_facts μW hw2 κ hId hcap_unif φ hφ hmem t
  obtain ⟨hν_prob, _, hν_int, hb_eq, hpart, hvol⟩ := hfiber y_prev hy0
  have hmaj : TauCeti.MajorizedBy
      (partitionIntegralVec ν (inducedQuantilePartition φ t ν y_prev)) b_star :=
    majorizedBy_partitionIntegralVec_contiguousPartition ν hν_int σ hpart hvol
  obtain ⟨α, β, hK_mat⟩ := hasEqualDiagAndOffDiag_iff_exists_compoundSymmMatrix.1 hK
  change dotProduct (condPosteriorMeanVec P Prod.fst (fun i ω ↦ ω.2.2 i)
      (fun i ω ↦ ω.2.1 i) unif t y_prev) ((channelInfoMatrix κ unif).mulVec _) ≤ _
  rw [hb_eq]
  exact quadForm_channelInfoMatrix_le_of_majorizedBy hK_mat hmaj

private lemma inducedQuantilePartition_ae_eq_of_ae_step {k l n : ℕ} [NeZero k]
    (φ : EncoderSeq ℝ (Fin k) (Fin l) n) (hφ : IsMeasurableEncoderSeq φ)
    (t : Fin n) (y_prev : Fin t.1 → Fin l)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (σ : Equiv.Perm (Fin k))
    (hstep_ae : stepEncoder φ t y_prev =ᵐ[ν] permutedPosteriorMatchingStep σ ν) (i : Fin k) :
    inducedQuantilePartition φ t ν y_prev i =ᵐ[volume] contiguousPartition k σ i := by
  let unif : Measure (Fin k) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))
  have hae_step_vol : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      stepEncoder φ t y_prev (ν.quantile u) =
        permutedPosteriorMatchingStep σ ν (ν.quantile u) := by
    have hae_Ioo : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        stepEncoder φ t y_prev (ν.quantile u) =
          permutedPosteriorMatchingStep σ ν (ν.quantile u) := by
      have hpre : {u : ℝ | stepEncoder φ t y_prev (ν.quantile u) ≠
          permutedPosteriorMatchingStep σ ν (ν.quantile u)} =
          ν.quantile ⁻¹' {w : ℝ | stepEncoder φ t y_prev w ≠
            permutedPosteriorMatchingStep σ ν w} := rfl
      rw [ae_iff, hpre, ← Measure.map_apply (Measure.measurable_quantile ν),
        Measure.map_quantile_volume_Ioo ν]
      · exact ae_iff.1 hstep_ae
      · exact (measurableSet_eq_fun (measurable_stepEncoder (isMeasurableEncoderSeq_iff.1 hφ t)
          y_prev) (measurable_permutedPosteriorMatchingStep σ ν)).compl
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hae_Ioo
  have hae_cdf_Icc : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      cdf ν (ν.quantile u) = u := Measure.cdf_quantile_ae ν
  have hbad : volume (Set.Icc (0 : ℝ) 1 ∩
      {u : ℝ | (stepEncoder φ t y_prev (ν.quantile u) = i) ≠
        (σ (discreteInvCDF (unif.map σ.symm) u) = i)}) = 0 := by
    have h0 : volume.restrict (Set.Icc (0 : ℝ) 1)
        {u : ℝ | (stepEncoder φ t y_prev (ν.quantile u) = i) ≠
          (σ (discreteInvCDF (unif.map σ.symm) u) = i)} = 0 := by
      rw [← ae_iff]
      filter_upwards [hae_step_vol, hae_cdf_Icc] with u hu1 hu2
      rw [hu1, permutedPosteriorMatchingStep_def, hu2]
    rwa [Measure.restrict_apply' measurableSet_Icc, Set.inter_comm] at h0
  have hset_eq : inducedQuantilePartition φ t ν y_prev i =ᵐ[volume]
      {u ∈ Set.Icc (0 : ℝ) 1 | σ (discreteInvCDF (unif.map σ.symm) u) = i} := by
    refine ae_eq_set.mpr ⟨measure_mono_null ?_ hbad, measure_mono_null ?_ hbad⟩
    · intro u ⟨h1, h2⟩
      rw [mem_inducedQuantilePartition_iff] at h1
      exact ⟨h1.1, fun heq ↦ h2 ⟨h1.1, heq.mp h1.2⟩⟩
    · intro u ⟨⟨huI, h2⟩, h1⟩
      exact ⟨huI, fun heq ↦ h1 ((mem_inducedQuantilePartition_iff _ _ _ _ _ _).mpr
        ⟨huI, heq.mpr h2⟩)⟩
  exact hset_eq.trans (setOf_perm_discreteInvCDF_uniformOn_ae_eq_contiguousPartition k σ i)

private lemma condPosteriorMeanVec_permutedStep_eq {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW] (hw2 : MemLp id 2 μW)
    (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (hId : IsInputIdentifiableChannel κ)
    (hcap_unif : IsCapacityAchieving κ (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))))
    (φ : EncoderSeq ℝ (Fin k) (Fin l) n) (hφ : IsMeasurableEncoderSeq φ)
    (hmem : φ ∈ infoMaxEncoders μW κ n) (t : Fin n) (y_prev : Fin t.1 → Fin l)
    (hy0 : feedbackMeasure μW κ φ hφ
      (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) ≠ 0)
    (σ : Equiv.Perm (Fin k))
    (hstep_ae : stepEncoder φ t y_prev =ᵐ[((feedbackMeasure μW κ φ hφ)[|outputPrefix
        (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map Prod.fst]
      permutedPosteriorMatchingStep σ
        (((feedbackMeasure μW κ φ hφ)[|outputPrefix
          (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map Prod.fst)) :
    let P := feedbackMeasure μW κ φ hφ
    let ν := (P[|outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map Prod.fst
    let unif : Measure (Fin k) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))
    condPosteriorMeanVec P Prod.fst (fun i ω ↦ ω.2.2 i) (fun i ω ↦ ω.2.1 i) unif t y_prev =
      partitionIntegralVec ν (contiguousPartition k σ) := by
  intro P ν unif
  obtain ⟨_, _, _, hfiber⟩ := infoMax_step_facts μW hw2 κ hId hcap_unif φ hφ hmem t
  obtain ⟨hν_prob, hν_null, _, hb_eq, _, _⟩ := hfiber y_prev hy0
  rw [hb_eq]
  ext i
  simp only [partitionIntegralVec_apply]
  exact setIntegral_congr_set
    (inducedQuantilePartition_ae_eq_of_ae_step φ hφ t y_prev ν σ hstep_ae i)

private lemma feedbackMeasure_map_prefixTake_eq_of_prefix_eq {W' X' Y' : Type*}
    [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']
    (μW : Measure W') [IsProbabilityMeasure μW] (κ : Kernel X' Y') [IsMarkovKernel κ]
    {n : ℕ} (φ₁ φ₂ : EncoderSeq W' X' Y' n) (hφ₁ : IsMeasurableEncoderSeq φ₁)
    (hφ₂ : IsMeasurableEncoderSeq φ₂) (m : ℕ) (hm : m ≤ n)
    (heq : ∀ s : Fin n, s.1 < m → φ₁ s = φ₂ s) :
    (feedbackMeasure μW κ φ₁ hφ₁).map
        (fun ω : W' × (Fin n → X') × (Fin n → Y') ↦
          (ω.1, prefixTake m hm ω.2.1, prefixTake m hm ω.2.2)) =
      (feedbackMeasure μW κ φ₂ hφ₂).map
        (fun ω : W' × (Fin n → X') × (Fin n → Y') ↦
          (ω.1, prefixTake m hm ω.2.1, prefixTake m hm ω.2.2)) := by
  rw [feedbackMeasure_map_prefixTake μW κ φ₁ hφ₁ m hm,
    feedbackMeasure_map_prefixTake μW κ φ₂ hφ₂ m hm]
  have hpref_eq : prefixEncoder φ₁ m hm = prefixEncoder φ₂ m hm := by
    funext s p
    exact congrFun (heq (Fin.castLE hm s) s.2) p
  congr 1

private lemma outputPrefix_law_eq_of_prefix_eq {W' X' Y' : Type*}
    [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']
    (μW : Measure W') [IsProbabilityMeasure μW] (κ : Kernel X' Y') [IsMarkovKernel κ]
    {n : ℕ} (φ₁ φ₂ : EncoderSeq W' X' Y' n) (hφ₁ : IsMeasurableEncoderSeq φ₁)
    (hφ₂ : IsMeasurableEncoderSeq φ₂) (t : Fin n)
    (heq : ∀ s : Fin n, s < t → φ₁ s = φ₂ s) :
    (feedbackMeasure μW κ φ₁ hφ₁).map (outputPrefix (fun i ω ↦ ω.2.2 i) t) =
      (feedbackMeasure μW κ φ₂ hφ₂).map (outputPrefix (fun i ω ↦ ω.2.2 i) t) := by
  have hm : t.1 ≤ n := t.2.le
  let proj : W' × (Fin t.1 → X') × (Fin t.1 → Y') → Fin t.1 → Y' := fun q ↦ q.2.2
  have hproj : Measurable proj := measurable_snd.comp measurable_snd
  have htake : Measurable (fun ω : W' × (Fin n → X') × (Fin n → Y') ↦
      (ω.1, prefixTake t.1 hm ω.2.1, prefixTake t.1 hm ω.2.2)) :=
    measurable_fst.prodMk
      (((measurable_prefixTake t.1 hm).comp (measurable_fst.comp measurable_snd)).prodMk
       ((measurable_prefixTake t.1 hm).comp (measurable_snd.comp measurable_snd)))
  have hcomp : proj ∘ (fun ω : W' × (Fin n → X') × (Fin n → Y') ↦
      (ω.1, prefixTake t.1 hm ω.2.1, prefixTake t.1 hm ω.2.2)) =
      outputPrefix (fun i ω ↦ ω.2.2 i) t := rfl
  rw [← hcomp, ← Measure.map_map hproj htake, ← Measure.map_map hproj htake,
    feedbackMeasure_map_prefixTake_eq_of_prefix_eq μW κ φ₁ φ₂ hφ₁ hφ₂ t.1 hm
      (fun s hs ↦ heq s hs)]

private lemma cond_map_fst_prefix_eq_of_prefix_eq {W' X' Y' : Type*}
    [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']
    [MeasurableSingletonClass Y']
    (μW : Measure W') [IsProbabilityMeasure μW] (κ : Kernel X' Y') [IsMarkovKernel κ]
    {n : ℕ} (φ₁ φ₂ : EncoderSeq W' X' Y' n) (hφ₁ : IsMeasurableEncoderSeq φ₁)
    (hφ₂ : IsMeasurableEncoderSeq φ₂) (t : Fin n)
    (heq : ∀ s : Fin n, s < t → φ₁ s = φ₂ s) (y_prev : Fin t.1 → Y') :
    (((feedbackMeasure μW κ φ₁ hφ₁)[|outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map
        Prod.fst) =
      (((feedbackMeasure μW κ φ₂ hφ₂)[|outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map
        Prod.fst) := by
  have hm : t.1 ≤ n := t.2.le
  let take : W' × (Fin n → X') × (Fin n → Y') →
      W' × (Fin t.1 → X') × (Fin t.1 → Y') :=
    fun ω ↦ (ω.1, prefixTake t.1 hm ω.2.1, prefixTake t.1 hm ω.2.2)
  have htake : Measurable take :=
    measurable_fst.prodMk
      (((measurable_prefixTake t.1 hm).comp (measurable_fst.comp measurable_snd)).prodMk
       ((measurable_prefixTake t.1 hm).comp (measurable_snd.comp measurable_snd)))
  have hmap_eq : (feedbackMeasure μW κ φ₁ hφ₁).map take =
      (feedbackMeasure μW κ φ₂ hφ₂).map take :=
    feedbackMeasure_map_prefixTake_eq_of_prefix_eq μW κ φ₁ φ₂ hφ₁ hφ₂ t.1 hm
      (fun s hs ↦ heq s hs)
  let A_t : Set (W' × (Fin t.1 → X') × (Fin t.1 → Y')) := {q | q.2.2 = y_prev}
  have hA_t : MeasurableSet A_t :=
    (measurable_snd.comp measurable_snd) (MeasurableSet.singleton y_prev)
  have hpre : take ⁻¹' A_t = outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev} := rfl
  have hcond_eq : ∀ (P : Measure (W' × (Fin n → X') × (Fin n → Y'))),
      ((P[|take ⁻¹' A_t]).map Prod.fst) = (((P.map take)[|A_t]).map Prod.fst) := fun P ↦ by
    ext S hS
    rw [Measure.map_apply measurable_fst hS, Measure.map_apply measurable_fst hS,
      cond_apply (hA_t.preimage htake) P (Prod.fst ⁻¹' S),
      cond_apply hA_t (P.map take) (Prod.fst ⁻¹' S),
      Measure.map_apply htake hA_t,
      Measure.map_apply htake (hA_t.inter (hS.preimage measurable_fst))]
    rfl
  rw [← hpre, hcond_eq (feedbackMeasure μW κ φ₁ hφ₁),
    hcond_eq (feedbackMeasure μW κ φ₂ hφ₂), hmap_eq]

private lemma mmse_prefix_le_iff_sum_quadForm_ge {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW] (hw2 : MemLp id 2 μW)
    (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (hId : IsInputIdentifiableChannel κ)
    (hcap_unif : IsCapacityAchieving κ (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))))
    (φ₁ φ₂ : EncoderSeq ℝ (Fin k) (Fin l) n)
    (hφ₁ : IsMeasurableEncoderSeq φ₁) (hφ₂ : IsMeasurableEncoderSeq φ₂)
    (hmem₁ : φ₁ ∈ infoMaxEncoders μW κ n) (hmem₂ : φ₂ ∈ infoMaxEncoders μW κ n) (t : Fin n) :
    mmsePrefix (feedbackMeasure μW κ φ₁ hφ₁) (id ∘ Prod.fst) (fun i ω ↦ ω.2.2 i) t ≤
        mmsePrefix (feedbackMeasure μW κ φ₂ hφ₂) (id ∘ Prod.fst) (fun i ω ↦ ω.2.2 i) t ↔
      ∑ y_prev : Fin t.1 → Fin l,
        (feedbackMeasure μW κ φ₂ hφ₂).real
            (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) *
          condStepExpectedSq μW κ φ₂ hφ₂ t y_prev ≤
        ∑ y_prev : Fin t.1 → Fin l,
          (feedbackMeasure μW κ φ₁ hφ₁).real
              (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) *
            condStepExpectedSq μW κ φ₁ hφ₁ t y_prev := by
  let P₁ := feedbackMeasure μW κ φ₁ hφ₁
  let P₂ := feedbackMeasure μW κ φ₂ hφ₂
  have hP₁ : IsProbabilityMeasure P₁ := isProbabilityMeasure_feedbackMeasure μW κ φ₁ hφ₁
  have hP₂ : IsProbabilityMeasure P₂ := isProbabilityMeasure_feedbackMeasure μW κ φ₂ hφ₂
  let Z_le := prefixTake (t.1 + 1) (Nat.succ_le_of_lt t.2) ∘
    outputTuple (fun (i : Fin n) (ω : ℝ × (Fin n → Fin k) × (Fin n → Fin l)) ↦ ω.2.2 i)
  have hW₁ : MemLp (id ∘ Prod.fst : ℝ × (Fin n → Fin k) × (Fin n → Fin l) → ℝ) 2 P₁ :=
    memLp_fst_feedbackMeasure μW κ φ₁ hφ₁ hw2
  have hW₂ : MemLp (id ∘ Prod.fst : ℝ × (Fin n → Fin k) × (Fin n → Fin l) → ℝ) 2 P₂ :=
    memLp_fst_feedbackMeasure μW κ φ₂ hφ₂ hw2
  have hW_sq_aes : AEStronglyMeasurable (fun w : ℝ ↦ id w ^ 2) μW :=
    hw2.aestronglyMeasurable.pow 2
  have hW_eq : ∫ ω, (id ∘ Prod.fst) ω ^ 2 ∂P₁ = ∫ ω, (id ∘ Prod.fst) ω ^ 2 ∂P₂ := by
    rw [integral_sq_fst_feedbackMeasure μW κ φ₁ hφ₁ hW_sq_aes,
      integral_sq_fst_feedbackMeasure μW κ φ₂ hφ₂ hW_sq_aes]
  have hZ_meas : Measurable Z_le :=
    (measurable_prefixTake (t.1 + 1) (Nat.succ_le_of_lt t.2)).comp
      (measurable_outputTuple feedback_measurable_Y)
  rw [mmsePrefix_def, mmsePrefix_def]
  rw [mmse_le_iff_integral_condExp_sq_ge hW₁ hW₂ hW_eq hZ_meas hZ_meas]
  change ∫ ω, P₂[Prod.fst | MeasurableSpace.comap Z_le inferInstance] ω ^ 2 ∂P₂ ≤
    ∫ ω, P₁[Prod.fst | MeasurableSpace.comap Z_le inferInstance] ω ^ 2 ∂P₁ ↔ _
  rw [integral_condExp_sq_prefix_eq_sum_quadForm μW hw2 κ hId hcap_unif φ₁ hφ₁ hmem₁ t,
    integral_condExp_sq_prefix_eq_sum_quadForm μW hw2 κ hId hcap_unif φ₂ hφ₂ hmem₂ t]

private lemma outputPrefix_singleton_measure_eq_of_prefix_eq {k l n : ℕ}
    (μW : Measure ℝ) [IsProbabilityMeasure μW] (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (φ₁ φ₂ : EncoderSeq ℝ (Fin k) (Fin l) n)
    (hφ₁ : IsMeasurableEncoderSeq φ₁) (hφ₂ : IsMeasurableEncoderSeq φ₂) (t : Fin n)
    (hprefix : ∀ s : Fin n, s < t → φ₁ s = φ₂ s) (y_prev : Fin t.1 → Fin l) :
    feedbackMeasure μW κ φ₁ hφ₁ (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) =
      feedbackMeasure μW κ φ₂ hφ₂ (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) := by
  have hm := congrArg (fun m : Measure (Fin t.1 → Fin l) ↦ m {y_prev})
    (outputPrefix_law_eq_of_prefix_eq μW κ φ₁ φ₂ hφ₁ hφ₂ t hprefix)
  have hpref_m : Measurable (outputPrefix (fun (i : Fin n)
      (ω : ℝ × (Fin n → Fin k) × (Fin n → Fin l)) ↦ ω.2.2 i) t) :=
    feedback_measurable_outputPrefix t
  simpa only [Measure.map_apply hpref_m (MeasurableSet.singleton y_prev)] using hm

end Theorem3Helpers

section Theorem3SufficiencyAndUniqueness

/-- Prefix-preserving spliced competitor encoder (`\eqref{eq:opt_mmse}`): matches `φ_base` strictly
before step `t`, uses `permutedPosteriorMatchingStep (σ_step y_prev) ν_{y_prev}` at step `t`,
and extends all steps `s > t` by `posteriorMatchingStep ν_{y_prev}`. -/
noncomputable def splicePosteriorMatchingRec {k l : ℕ} [NeZero k]
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l)) {n : ℕ}
    (φ_base : EncoderSeq ℝ (Fin k) (Fin l) n) (t : Fin n)
    (σ_step : (Fin t.1 → Fin l) → Equiv.Perm (Fin k)) :
    (m : ℕ) → m ≤ n → EncoderSeq ℝ (Fin k) (Fin l) m
  | 0, _, s => Fin.elim0 s
  | m + 1, hm, s =>
    let φ_prev := splicePosteriorMatchingRec μW κ φ_base t σ_step m (Nat.le_of_succ_le hm)
    Fin.lastCases
      (fun p : ℝ × (Fin m → Fin l) ↦
        if _hlt : m < t.1 then
          φ_base ⟨m, hm⟩ p
        else if heq : m = t.1 then
          let σ_t := σ_step (cast (congrArg (fun r ↦ Fin r → Fin l) heq) p.2)
          permutedPosteriorMatchingStep σ_t (conditionalPosteriorLaw μW κ m φ_prev p.2) p.1
        else
          posteriorMatchingStep (conditionalPosteriorLaw μW κ m φ_prev p.2) p.1)
      (fun u p ↦ φ_prev u p) s

/-- Spliced encoder sequence matching `φ_base` on `s < t`, using `σ_step` posterior matching at
`s = t`, and canonical posterior matching on `s > t`. -/
@[expose] noncomputable def splicePosteriorMatchingEncoder {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l))
    (φ_base : EncoderSeq ℝ (Fin k) (Fin l) n) (t : Fin n)
    (σ_step : (Fin t.1 → Fin l) → Equiv.Perm (Fin k)) :
    EncoderSeq ℝ (Fin k) (Fin l) n :=
  splicePosteriorMatchingRec μW κ φ_base t σ_step n le_rfl

private lemma measurable_by_history {k l m : ℕ}
    (f : (Fin m → Fin l) → ℝ → Fin k) (hf : ∀ y, Measurable (f y)) :
    Measurable (fun p : ℝ × (Fin m → Fin l) ↦ f p.2 p.1) := by
  intro S hS
  have hpre : (fun p : ℝ × (Fin m → Fin l) ↦ f p.2 p.1) ⁻¹' S =
      ⋃ y : Fin m → Fin l, (f y ⁻¹' S) ×ˢ ({y} : Set (Fin m → Fin l)) := by
    ext ⟨w, y⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨y, h, rfl⟩, fun ⟨y', h, hy⟩ ↦ hy ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun y ↦ (hf y hS).prod (MeasurableSet.singleton y)

private lemma measurable_splicePosteriorMatchingRec {k l : ℕ} [NeZero k]
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l)) {n : ℕ}
    (φ_base : EncoderSeq ℝ (Fin k) (Fin l) n) (hφ : IsMeasurableEncoderSeq φ_base)
    (t : Fin n) (σ_step : (Fin t.1 → Fin l) → Equiv.Perm (Fin k)) :
    ∀ m (hm : m ≤ n),
      IsMeasurableEncoderSeq (splicePosteriorMatchingRec μW κ φ_base t σ_step m hm) := by
  intro m
  induction m with
  | zero => exact fun _ ↦ isMeasurableEncoderSeq_iff.2 fun s ↦ Fin.elim0 s
  | succ m ih =>
    intro hm
    refine isMeasurableEncoderSeq_iff.2 fun s ↦ ?_
    dsimp [splicePosteriorMatchingRec]
    refine Fin.lastCases ?_ (fun u ↦ ?_) s
    · simp only [Fin.lastCases_last]
      split_ifs with hlt heq
      · exact isMeasurableEncoderSeq_iff.1 hφ ⟨m, hm⟩
      · exact measurable_by_history
          (fun y ↦ permutedPosteriorMatchingStep
            (σ_step (cast (congrArg (fun r ↦ Fin r → Fin l) heq) y))
            (conditionalPosteriorLaw μW κ m
              (splicePosteriorMatchingRec μW κ φ_base t σ_step m (Nat.le_of_succ_le hm)) y))
          fun _ ↦ measurable_permutedPosteriorMatchingStep _ _
      · exact measurable_by_history
          (fun y ↦ posteriorMatchingStep
            (conditionalPosteriorLaw μW κ m
              (splicePosteriorMatchingRec μW κ φ_base t σ_step m (Nat.le_of_succ_le hm)) y))
          fun _ ↦ measurable_permutedPosteriorMatchingStep _ _
    · simp only [Fin.lastCases_castSucc]
      exact isMeasurableEncoderSeq_iff.1 (ih (Nat.le_of_succ_le hm)) u

theorem measurable_splicePosteriorMatchingEncoder {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l))
    (φ_base : EncoderSeq ℝ (Fin k) (Fin l) n) (hφ : IsMeasurableEncoderSeq φ_base)
    (t : Fin n) (σ_step : (Fin t.1 → Fin l) → Equiv.Perm (Fin k)) :
    IsMeasurableEncoderSeq (splicePosteriorMatchingEncoder μW κ φ_base t σ_step) :=
  measurable_splicePosteriorMatchingRec μW κ φ_base hφ t σ_step n le_rfl

private lemma splicePosteriorMatchingRec_castSucc {k l m : ℕ} [NeZero k]
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l)) {n : ℕ}
    (φ_base : EncoderSeq ℝ (Fin k) (Fin l) n) (t : Fin n)
    (σ_step : (Fin t.1 → Fin l) → Equiv.Perm (Fin k)) (hm : m + 1 ≤ n) (u : Fin m) :
    splicePosteriorMatchingRec μW κ φ_base t σ_step (m + 1) hm u.castSucc =
      splicePosteriorMatchingRec μW κ φ_base t σ_step m (Nat.le_of_succ_le hm) u := by
  dsimp [splicePosteriorMatchingRec]
  simp only [Fin.lastCases_castSucc]

private lemma splicePosteriorMatchingRec_last {k l m : ℕ} [NeZero k]
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l)) {n : ℕ}
    (φ_base : EncoderSeq ℝ (Fin k) (Fin l) n) (t : Fin n)
    (σ_step : (Fin t.1 → Fin l) → Equiv.Perm (Fin k)) (hm : m + 1 ≤ n)
    (p : ℝ × (Fin m → Fin l)) :
    splicePosteriorMatchingRec μW κ φ_base t σ_step (m + 1) hm (Fin.last m) p =
      if _hlt : m < t.1 then
        φ_base ⟨m, hm⟩ p
      else if heq : m = t.1 then
        permutedPosteriorMatchingStep
          (σ_step (cast (congrArg (fun r ↦ Fin r → Fin l) heq) p.2))
          (conditionalPosteriorLaw μW κ m
            (splicePosteriorMatchingRec μW κ φ_base t σ_step m (Nat.le_of_succ_le hm))
            p.2)
          p.1
      else
        posteriorMatchingStep
          (conditionalPosteriorLaw μW κ m
            (splicePosteriorMatchingRec μW κ φ_base t σ_step m (Nat.le_of_succ_le hm))
            p.2)
          p.1 := by
  dsimp [splicePosteriorMatchingRec]
  simp only [Fin.lastCases_last]

private lemma splicePosteriorMatchingRec_apply {k l : ℕ} [NeZero k]
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l)) {n : ℕ}
    (φ_base : EncoderSeq ℝ (Fin k) (Fin l) n) (t : Fin n)
    (σ_step : (Fin t.1 → Fin l) → Equiv.Perm (Fin k))
    (m : ℕ) (hm : m ≤ n) (s : Fin m) (p : ℝ × (Fin s.1 → Fin l)) :
    splicePosteriorMatchingRec μW κ φ_base t σ_step m hm s p =
      if _hlt : s.1 < t.1 then
        φ_base ⟨s.1, Nat.lt_of_lt_of_le s.2 hm⟩ (cast (by rw [Fin.val_mk]) p)
      else if heq : s.1 = t.1 then
        permutedPosteriorMatchingStep
          (σ_step (cast (congrArg (fun r ↦ Fin r → Fin l) heq) p.2))
          (conditionalPosteriorLaw μW κ s.1
            (prefixEncoder (splicePosteriorMatchingRec μW κ φ_base t σ_step m hm) s.1 s.2.le)
            p.2)
          p.1
      else
        posteriorMatchingStep
          (conditionalPosteriorLaw μW κ s.1
            (prefixEncoder (splicePosteriorMatchingRec μW κ φ_base t σ_step m hm) s.1 s.2.le)
            p.2)
          p.1 := by
  induction m with
  | zero => exact Fin.elim0 s
  | succ r ih =>
    revert p
    refine Fin.lastCases ?_ (fun u p ↦ ?_) s
    · intro p
      rw [splicePosteriorMatchingRec_last]
      have hpr : prefixEncoder (splicePosteriorMatchingRec μW κ φ_base t σ_step (r + 1) hm) r
          (Nat.le_succ r) =
          splicePosteriorMatchingRec μW κ φ_base t σ_step r (Nat.le_of_succ_le hm) := by
        funext u; exact splicePosteriorMatchingRec_castSucc μW κ φ_base t σ_step hm u
      simp only [Fin.val_last, cast_eq, hpr]
    · rw [splicePosteriorMatchingRec_castSucc, ih (Nat.le_of_succ_le hm) u p]
      have hpr : prefixEncoder (splicePosteriorMatchingRec μW κ φ_base t σ_step (r + 1) hm) u.1
          (Nat.le_trans u.2.le (Nat.le_succ r)) =
          prefixEncoder (splicePosteriorMatchingRec μW κ φ_base t σ_step r (Nat.le_of_succ_le hm))
            u.1 u.2.le := by
        funext v q
        exact congrFun (splicePosteriorMatchingRec_castSucc μW κ φ_base t σ_step hm
          (Fin.castLE u.2.le v)) q
      simp only [Fin.val_castSucc]; rw [hpr]

theorem splicePosteriorMatchingEncoder_eq_of_lt {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l))
    (φ_base : EncoderSeq ℝ (Fin k) (Fin l) n) (t : Fin n)
    (σ_step : (Fin t.1 → Fin l) → Equiv.Perm (Fin k)) {s : Fin n} (hs : s < t) :
    splicePosteriorMatchingEncoder μW κ φ_base t σ_step s = φ_base s := by
  funext p
  dsimp [splicePosteriorMatchingEncoder]
  rw [splicePosteriorMatchingRec_apply]
  simp only [show s.1 < t.1 from hs, ↓reduceDIte]
  rfl

theorem splicePosteriorMatchingEncoder_at_self {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l))
    (φ_base : EncoderSeq ℝ (Fin k) (Fin l) n) (t : Fin n)
    (σ_step : (Fin t.1 → Fin l) → Equiv.Perm (Fin k)) (p : ℝ × (Fin t.1 → Fin l)) :
    splicePosteriorMatchingEncoder μW κ φ_base t σ_step t p =
      permutedPosteriorMatchingStep (σ_step p.2)
        (conditionalPosteriorLaw μW κ t.1
          (prefixEncoder (splicePosteriorMatchingEncoder μW κ φ_base t σ_step) t.1 t.2.le) p.2)
        p.1 := by
  dsimp [splicePosteriorMatchingEncoder]
  rw [splicePosteriorMatchingRec_apply]
  simp only [lt_irrefl, ↓reduceDIte]
  rfl

theorem splicePosteriorMatchingEncoder_mem_infoMaxEncoders {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW]
    (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (hId : IsInputIdentifiableChannel κ)
    (hcap_unif : IsCapacityAchieving κ (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))))
    (φ_base : EncoderSeq ℝ (Fin k) (Fin l) n) (hφ : IsMeasurableEncoderSeq φ_base)
    (hmem : φ_base ∈ infoMaxEncoders μW κ n) (t : Fin n)
    (σ_step : (Fin t.1 → Fin l) → Equiv.Perm (Fin k)) :
    splicePosteriorMatchingEncoder μW κ φ_base t σ_step ∈ infoMaxEncoders μW κ n := by
  let φ_sp := splicePosteriorMatchingEncoder μW κ φ_base t σ_step
  have hφ_sp : IsMeasurableEncoderSeq φ_sp :=
    measurable_splicePosteriorMatchingEncoder μW κ φ_base hφ t σ_step
  let P_base := feedbackMeasure μW κ φ_base hφ
  let P_sp := feedbackMeasure μW κ φ_sp hφ_sp
  have hmax_base := mutualInfoRV_eq_mul_channelCapacity_of_mem_infoMaxEncoders
    μW κ hcap_unif φ_base hφ hmem
  have hdet_base := isDeterministicFeedbackProcess_iff.1
    (isDeterministicFeedbackProcess_feedbackMeasure μW κ φ_base hφ)
  have hnece_base :=
    hdet_base.1.necessary_of_mutualInfoRV_eq_mul_channelCapacity_fintype hId hmax_base
  have hpre_law : ∀ s : Fin n, s < t →
      P_sp.map (fun ω ↦ ω.2.1 s) = P_base.map (fun ω ↦ ω.2.1 s) ∧
      ((fun ω ↦ ω.2.1 s) ⟂ᵢ[P_sp] outputPrefix (fun i ω ↦ ω.2.2 i) s) := by
    intro s hs
    have hs_le : s.1 + 1 ≤ n := Nat.succ_le_of_lt s.2
    let take_s1 : ℝ × (Fin n → Fin k) × (Fin n → Fin l) →
        ℝ × (Fin (s.1 + 1) → Fin k) × (Fin (s.1 + 1) → Fin l) :=
      fun ω ↦ (ω.1, prefixTake (s.1 + 1) hs_le ω.2.1, prefixTake (s.1 + 1) hs_le ω.2.2)
    have htake_meas : Measurable take_s1 :=
      measurable_fst.prodMk
        (((measurable_prefixTake (s.1 + 1) hs_le).comp (measurable_fst.comp measurable_snd)).prodMk
         ((measurable_prefixTake (s.1 + 1) hs_le).comp (measurable_snd.comp measurable_snd)))
    have hmap_eq : P_sp.map take_s1 = P_base.map take_s1 :=
      feedbackMeasure_map_prefixTake_eq_of_prefix_eq μW κ φ_sp φ_base hφ_sp hφ (s.1 + 1) hs_le
        (fun u hu ↦ splicePosteriorMatchingEncoder_eq_of_lt μW κ φ_base t σ_step
          (Fin.lt_def.2 (Nat.lt_of_lt_of_le hu hs)))
    let proj_X : ℝ × (Fin (s.1 + 1) → Fin k) × (Fin (s.1 + 1) → Fin l) → Fin k :=
      fun q ↦ q.2.1 ⟨s.1, Nat.lt_succ_self s.1⟩
    let proj_Y : ℝ × (Fin (s.1 + 1) → Fin k) × (Fin (s.1 + 1) → Fin l) → Fin s.1 → Fin l :=
      fun q u ↦ q.2.2 ⟨u.1, Nat.lt_trans u.2 (Nat.lt_succ_self s.1)⟩
    have hprojX : Measurable proj_X :=
      (measurable_pi_apply (⟨s.1, Nat.lt_succ_self s.1⟩ : Fin (s.1 + 1))).comp
        (measurable_fst.comp measurable_snd)
    have hprojY : Measurable proj_Y := measurable_pi_iff.2 fun u ↦
      (measurable_pi_apply (⟨u.1, Nat.lt_trans u.2 (Nat.lt_succ_self s.1)⟩ :
        Fin (s.1 + 1))).comp (measurable_snd.comp measurable_snd)
    have hX_comp : proj_X ∘ take_s1 = fun ω ↦ ω.2.1 s := rfl
    have hY_comp : proj_Y ∘ take_s1 = outputPrefix (fun i ω ↦ ω.2.2 i) s := rfl
    have hXY_eq : P_sp.map (fun ω ↦ (ω.2.1 s, outputPrefix (fun i ω ↦ ω.2.2 i) s ω)) =
        P_base.map (fun ω ↦ (ω.2.1 s, outputPrefix (fun i ω ↦ ω.2.2 i) s ω)) := by
      have hpair : (fun q ↦ (proj_X q, proj_Y q)) ∘ take_s1 =
          fun ω ↦ (ω.2.1 s, outputPrefix (fun i ω ↦ ω.2.2 i) s ω) := rfl
      rw [← hpair, ← Measure.map_map (hprojX.prodMk hprojY) htake_meas,
        ← Measure.map_map (hprojX.prodMk hprojY) htake_meas, hmap_eq]
    refine ⟨?_, ?_⟩
    · rw [← hX_comp, ← Measure.map_map hprojX htake_meas,
        ← Measure.map_map hprojX htake_meas, hmap_eq]
    · have hind_base := (hnece_base s).2.2.2
      rw [indepFun_iff_map_prod_eq_prod_map_map (feedback_measurable_X s).aemeasurable
        (feedback_measurable_outputPrefix s).aemeasurable] at hind_base ⊢
      rw [hXY_eq, hind_base]
      congr 1
      · rw [← hX_comp, ← Measure.map_map hprojX htake_meas,
          ← Measure.map_map hprojX htake_meas, hmap_eq]
      · rw [← hY_comp, ← Measure.map_map hprojY htake_meas,
          ← Measure.map_map hprojY htake_meas, hmap_eq]
  have hge_step : ∀ s : Fin n, ¬ s < t →
      P_sp.map (fun ω ↦ ω.2.1 s) = ProbabilityTheory.uniformOn (Set.univ : Set (Fin k)) ∧
      ((fun ω ↦ ω.2.1 s) ⟂ᵢ[P_sp] outputPrefix (fun i ω ↦ ω.2.2 i) s) := by
    intro s hs_nlt
    refine indepFun_and_map_of_cond_map_uniform μW κ φ_sp hφ_sp s fun y_prev hy_pos ↦ ?_
    have hpost := conditionalPosteriorLaw_eq_cond_map_prefix μW κ φ_sp hφ_sp s y_prev hy_pos
    have hsp_eq : ∀ w : ℝ, stepEncoder φ_sp s y_prev w =
        if heq : s.1 = t.1 then
          permutedPosteriorMatchingStep
            (σ_step (cast (congrArg (fun r ↦ Fin r → Fin l) heq) y_prev))
            (conditionalPosteriorLaw μW κ s.1 (prefixEncoder φ_sp s.1 s.2.le) y_prev) w
        else
          permutedPosteriorMatchingStep (Equiv.refl (Fin k))
            (conditionalPosteriorLaw μW κ s.1 (prefixEncoder φ_sp s.1 s.2.le) y_prev) w := by
      intro w
      change φ_sp s (w, y_prev) = _
      dsimp [φ_sp, splicePosteriorMatchingEncoder]
      rw [splicePosteriorMatchingRec_apply]
      simp only [show ¬ s.1 < t.1 from hs_nlt, ↓reduceDIte]
      rfl
    by_cases heq : s.1 = t.1
    · refine ⟨σ_step (cast (congrArg (fun r ↦ Fin r → Fin l) heq) y_prev), EventuallyEq.of_eq ?_⟩
      funext w
      rw [hsp_eq w]
      simp only [heq, ↓reduceDIte, hpost]
    · refine ⟨Equiv.refl (Fin k), EventuallyEq.of_eq ?_⟩
      funext w
      rw [hsp_eq w]
      simp only [heq, ↓reduceDIte, hpost]
  refine mem_infoMaxEncoders_of_sufficient μW κ φ_sp hφ_sp (fun s ↦ ?_) (fun s ↦ ?_)
  · by_cases hs : s < t
    · rw [(hpre_law s hs).1]; exact (hnece_base s).2.1
    · rw [(hge_step s hs).1]; exact hcap_unif
  · by_cases hs : s < t
    · exact (hpre_law s hs).2
    · exact (hge_step s hs).2

/-- **Theorem 3 Sufficiency (general a.e. step form, `\label{th:info_max_dist_min}`)**:
Suppose `κ` satisfies input identifiability, uniform capacity-achieving input, and
compound-symmetric `K`, and `μW` is an atomless probability measure with finite second moment.
If `φ ∈ infoMaxEncoders μW κ n` satisfies that at step `t`, for every positive-probability
history `y_prev`, `stepEncoder φ t y_prev` agrees `ν_{y_prev}`-a.e. with
`permutedPosteriorMatchingStep (σ_y y_prev) ν_{y_prev}` for some permutation `σ_y y_prev`, then
`IsInfoMaxMMSEOptimal μW κ id φ hφ t`. -/
theorem isInfoMaxMMSEOptimal_of_ae_eq_permutedPosteriorMatchingStep {k l n : ℕ}
    [NeZero k] (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW]
    (hw2 : MemLp id 2 μW) (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (hT3 : SatisfiesTheorem3Conditions κ)
    (φ : EncoderSeq ℝ (Fin k) (Fin l) n) (hφ : IsMeasurableEncoderSeq φ)
    (hmem : φ ∈ infoMaxEncoders μW κ n) (t : Fin n)
    (hstep : ∀ y_prev : Fin t.1 → Fin l,
      feedbackMeasure μW κ φ hφ (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) ≠ 0 →
        ∃ σ : Equiv.Perm (Fin k),
          stepEncoder φ t y_prev =ᵐ[((feedbackMeasure μW κ φ hφ)[|
            outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map Prod.fst]
          permutedPosteriorMatchingStep σ
            (((feedbackMeasure μW κ φ hφ)[|
              outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map Prod.fst)) :
    IsInfoMaxMMSEOptimal μW κ id φ hφ t := by
  obtain ⟨hId, hcap_unif, hK⟩ := satisfiesTheorem3Conditions_iff.1 hT3
  refine (isInfoMaxMMSEOptimal_iff μW κ id φ hφ t).2 ⟨hmem, fun φ' hφ' hmem' hprefix ↦ ?_⟩
  rw [mmse_prefix_le_iff_sum_quadForm_ge μW hw2 κ hId hcap_unif φ φ' hφ hφ' hmem hmem' t]
  let P := feedbackMeasure μW κ φ hφ
  let P' := feedbackMeasure μW κ φ' hφ'
  have hpref_law := outputPrefix_singleton_measure_eq_of_prefix_eq μW κ φ' φ hφ' hφ t hprefix
  refine Finset.sum_le_sum fun y_prev _ ↦ ?_
  by_cases hy0 : P (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) = 0
  · have hy0' : P' (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) = 0 :=
      (hpref_law y_prev).trans hy0
    change P'.real _ * _ ≤ P.real _ * _
    simp [measureReal_def, hy0, hy0']
  · have hy0' : P' (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) ≠ 0 :=
      fun h ↦ hy0 ((hpref_law y_prev).symm.trans h)
    have hreal_eq : P'.real (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) =
        P.real (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) := by
      simp only [measureReal_def]
      exact congrArg ENNReal.toReal (hpref_law y_prev)
    change P'.real _ * _ ≤ P.real _ * _
    rw [hreal_eq]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    obtain ⟨σ, hσ_ae⟩ := hstep y_prev hy0
    have hcond_eq := cond_map_fst_prefix_eq_of_prefix_eq μW κ φ' φ hφ' hφ t hprefix y_prev
    have hb_pm := condPosteriorMeanVec_permutedStep_eq μW hw2 κ hId hcap_unif φ hφ hmem
      t y_prev hy0 σ hσ_ae
    have hle := condStepExpectedSq_le_contiguous μW hw2 κ hId hcap_unif hK φ' hφ' hmem'
      t y_prev hy0' σ
    dsimp only at hle hb_pm ⊢
    rw [hcond_eq] at hle
    dsimp only [condStepExpectedSq] at hle ⊢
    rwa [← hb_pm] at hle

/-- **Theorem 3 Sufficiency (permuted posterior matching, `\label{th:info_max_dist_min}`,
`\eqref{eq:enc_info_max_d_min}`)**:
for any history-dependent family of permutations `σ_seq`, `permutedPosteriorMatchingEncoder`
solves `\eqref{eq:opt_mmse}` at every step `t : Fin n`. -/
theorem permutedPosteriorMatching_isInfoMaxMMSEOptimal {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW] (hw2 : MemLp id 2 μW)
    (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (hT3 : SatisfiesTheorem3Conditions κ)
    (σ_seq : (t : Fin n) → (Fin t.1 → Fin l) → Equiv.Perm (Fin k)) (t : Fin n) :
    IsInfoMaxMMSEOptimal μW κ id (permutedPosteriorMatchingEncoder μW κ σ_seq)
      (measurable_permutedPosteriorMatchingEncoder μW κ σ_seq) t := by
  let φ := permutedPosteriorMatchingEncoder μW κ σ_seq
  let hφ := measurable_permutedPosteriorMatchingEncoder μW κ σ_seq
  have hcap_unif := (satisfiesTheorem3Conditions_iff.1 hT3).2.1
  refine isInfoMaxMMSEOptimal_of_ae_eq_permutedPosteriorMatchingStep μW hw2 κ hT3 φ hφ
    (permutedPosteriorMatching_mem_infoMaxEncoders μW κ hcap_unif σ_seq) t fun y_prev hy0 ↦ ?_
  refine ⟨σ_seq t y_prev, EventuallyEq.of_eq ?_⟩
  funext w
  rw [← conditionalPosteriorLaw_eq_cond_map_prefix μW κ φ hφ t y_prev hy0]
  exact permutedPosteriorMatchingEncoder_apply μW κ σ_seq t w y_prev

/-- **Theorem 3 Sufficiency (canonical posterior matching, `\eqref{eq:posterior_matching}`)**:
the canonical posterior matching encoder `posteriorMatchingEncoder μW κ` solves
`\eqref{eq:opt_mmse}` at every step `t : Fin n`. -/
theorem posteriorMatching_isInfoMaxMMSEOptimal {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW] (hw2 : MemLp id 2 μW)
    (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (hT3 : SatisfiesTheorem3Conditions κ) (t : Fin n) :
    IsInfoMaxMMSEOptimal μW κ id (posteriorMatchingEncoder (n := n) μW κ)
      (measurable_posteriorMatchingEncoder μW κ) t :=
  permutedPosteriorMatching_isInfoMaxMMSEOptimal μW hw2 κ hT3 _ t

/-- **Theorem 3 Essential Uniqueness (fiberwise form, `\label{th:info_max_dist_min}`)**:
under the three channel conditions and an atomless source $P_W$ with $\mathbb{E}[W^2] < \infty$,
any optimal encoder $\varphi \in \mathsf{\Phi}$ achieving `IsInfoMaxMMSEOptimal` at step $t$
agrees conditionally almost everywhere on every positive-probability history $y^{t-1}$ with
`permutedPosteriorMatchingStep (σ_y y_prev) ν_{y_prev}` for a permutation $\sigma_y(y^{t-1})$. -/
theorem eq_permutedPosteriorMatchingStep_ae_of_isInfoMaxMMSEOptimal {k l n : ℕ}
    [NeZero k] (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW]
    (hw2 : MemLp id 2 μW) (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (hT3 : SatisfiesTheorem3Conditions κ)
    (φ : EncoderSeq ℝ (Fin k) (Fin l) n) (hφ : IsMeasurableEncoderSeq φ) (t : Fin n)
    (hopt : IsInfoMaxMMSEOptimal μW κ id φ hφ t) :
    ∀ y_prev : Fin t.1 → Fin l,
      feedbackMeasure μW κ φ hφ (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) ≠ 0 →
        ∃ σ : Equiv.Perm (Fin k),
          stepEncoder φ t y_prev =ᵐ[((feedbackMeasure μW κ φ hφ)[|
            outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map Prod.fst]
          permutedPosteriorMatchingStep σ
            (((feedbackMeasure μW κ φ hφ)[|
              outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map Prod.fst) := by
  classical
  obtain ⟨hId, hcap_unif, hK⟩ := satisfiesTheorem3Conditions_iff.1 hT3
  obtain ⟨hmem, hmin⟩ := (isInfoMaxMMSEOptimal_iff μW κ id φ hφ t).1 hopt
  let P := feedbackMeasure μW κ φ hφ
  let unif : Measure (Fin k) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))
  let σ_step : (Fin t.1 → Fin l) → Equiv.Perm (Fin k) := fun y_prev ↦
    Tuple.sort (condPosteriorMeanVec P Prod.fst (fun i ω ↦ ω.2.2 i) (fun i ω ↦ ω.2.1 i)
      unif t y_prev)
  let φ_sp := splicePosteriorMatchingEncoder μW κ φ t σ_step
  have hφ_sp : IsMeasurableEncoderSeq φ_sp :=
    measurable_splicePosteriorMatchingEncoder μW κ φ hφ t σ_step
  have hmem_sp : φ_sp ∈ infoMaxEncoders μW κ n :=
    splicePosteriorMatchingEncoder_mem_infoMaxEncoders μW κ hId hcap_unif φ hφ hmem t σ_step
  have hprefix : ∀ s : Fin n, s < t → φ_sp s = φ s := fun s hs ↦
    splicePosteriorMatchingEncoder_eq_of_lt μW κ φ t σ_step hs
  have hmmse_le := (mmse_prefix_le_iff_sum_quadForm_ge μW hw2 κ hId hcap_unif
    φ φ_sp hφ hφ_sp hmem hmem_sp t).1 (hmin φ_sp hφ_sp hmem_sp hprefix)
  let P_sp := feedbackMeasure μW κ φ_sp hφ_sp
  have hpref_law := outputPrefix_singleton_measure_eq_of_prefix_eq μW κ φ_sp φ hφ_sp hφ t hprefix
  have hterm_le : ∀ y_prev : Fin t.1 → Fin l,
      P.real (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) *
          condStepExpectedSq μW κ φ hφ t y_prev ≤
        P_sp.real (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) *
          condStepExpectedSq μW κ φ_sp hφ_sp t y_prev := by
    intro y_prev
    have hreal_eq : P_sp.real (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) =
        P.real (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) := by
      simp only [measureReal_def]
      exact congrArg ENNReal.toReal (hpref_law y_prev)
    rw [hreal_eq]
    by_cases hy0 : P (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) = 0
    · simp [measureReal_def, hy0]
    · have hy0_sp : P_sp (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) ≠ 0 :=
        fun h ↦ hy0 ((hpref_law y_prev).symm.trans h)
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      have hsp_step : stepEncoder φ_sp t y_prev =ᵐ[(P_sp[|
          outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map Prod.fst]
          permutedPosteriorMatchingStep (σ_step y_prev)
            ((P_sp[|outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map Prod.fst) := by
        refine EventuallyEq.of_eq (funext fun w ↦ ?_)
        change splicePosteriorMatchingEncoder μW κ φ t σ_step t (w, y_prev) = _
        rw [splicePosteriorMatchingEncoder_at_self,
          conditionalPosteriorLaw_eq_cond_map_prefix μW κ φ_sp hφ_sp t y_prev hy0_sp]
      have hb_sp := condPosteriorMeanVec_permutedStep_eq μW hw2 κ hId hcap_unif φ_sp hφ_sp hmem_sp
        t y_prev hy0_sp (σ_step y_prev) hsp_step
      have hcond_eq := cond_map_fst_prefix_eq_of_prefix_eq μW κ φ_sp φ hφ_sp hφ t hprefix y_prev
      have hle := condStepExpectedSq_le_contiguous μW hw2 κ hId hcap_unif hK φ hφ hmem t
        y_prev hy0 (σ_step y_prev)
      dsimp only [condStepExpectedSq] at hb_sp hle ⊢
      rwa [← hcond_eq, ← hb_sp] at hle
  intro y_prev hy0
  refine ⟨σ_step y_prev, ?_⟩
  have hsum_eq : (∑ y : Fin t.1 → Fin l,
      P.real (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y}) * condStepExpectedSq μW κ φ hφ t y) =
      ∑ y : Fin t.1 → Fin l,
        P_sp.real (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y}) *
          condStepExpectedSq μW κ φ_sp hφ_sp t y :=
    le_antisymm (Finset.sum_le_sum fun y _ ↦ hterm_le y) hmmse_le
  have hterm_eq : P.real (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) *
        condStepExpectedSq μW κ φ hφ t y_prev =
      P_sp.real (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) *
        condStepExpectedSq μW κ φ_sp hφ_sp t y_prev := by
    have hdiff_nn : ∀ y ∈ (Finset.univ : Finset (Fin t.1 → Fin l)), 0 ≤
        P_sp.real (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y}) *
          condStepExpectedSq μW κ φ_sp hφ_sp t y -
        P.real (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y}) *
          condStepExpectedSq μW κ φ hφ t y := fun y _ ↦ sub_nonneg.mpr (hterm_le y)
    have hdiff_sum : ∑ y : Fin t.1 → Fin l,
        (P_sp.real (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y}) *
            condStepExpectedSq μW κ φ_sp hφ_sp t y -
          P.real (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y}) *
            condStepExpectedSq μW κ φ hφ t y) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    exact (sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).1
      hdiff_sum y_prev (Finset.mem_univ _))).symm
  have hreal_eq : P_sp.real (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) =
      P.real (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) := by
    simp only [measureReal_def]
    exact congrArg ENNReal.toReal (hpref_law y_prev)
  have hy_pos_r : P.real (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) ≠ 0 := by
    rw [measureReal_def]; exact ENNReal.toReal_ne_zero.mpr ⟨hy0, measure_ne_top P _⟩
  rw [hreal_eq] at hterm_eq
  have hquad_eq : condStepExpectedSq μW κ φ hφ t y_prev =
      condStepExpectedSq μW κ φ_sp hφ_sp t y_prev := mul_left_cancel₀ hy_pos_r hterm_eq
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos k)) with hk1 | hk2
  · obtain rfl : k = 1 := hk1.symm
    exact EventuallyEq.of_eq (funext fun w ↦ Subsingleton.elim _ _)
  have hk_ge2 : 2 ≤ k := hk2
  let ν := (P[|outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map Prod.fst
  have hy0_sp : P_sp (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) ≠ 0 :=
    fun h ↦ hy0 ((hpref_law y_prev).symm.trans h)
  obtain ⟨_, _, _, hfiber⟩ := infoMax_step_facts μW hw2 κ hId hcap_unif φ hφ hmem t
  obtain ⟨hν_prob, hν_null, hν_int, hb_eq, hpart, hvol⟩ := hfiber y_prev hy0
  have hsp_step : stepEncoder φ_sp t y_prev =ᵐ[(P_sp[|
      outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map Prod.fst]
      permutedPosteriorMatchingStep (σ_step y_prev)
        ((P_sp[|outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map Prod.fst) := by
    refine EventuallyEq.of_eq (funext fun w ↦ ?_)
    change splicePosteriorMatchingEncoder μW κ φ t σ_step t (w, y_prev) = _
    rw [splicePosteriorMatchingEncoder_at_self,
      conditionalPosteriorLaw_eq_cond_map_prefix μW κ φ_sp hφ_sp t y_prev hy0_sp]
  have hb_sp_eq := condPosteriorMeanVec_permutedStep_eq μW hw2 κ hId hcap_unif φ_sp hφ_sp hmem_sp
    t y_prev hy0_sp (σ_step y_prev) hsp_step
  have hcond_eq := cond_map_fst_prefix_eq_of_prefix_eq μW κ φ_sp φ hφ_sp hφ t hprefix y_prev
  dsimp only at hb_sp_eq; rw [hcond_eq] at hb_sp_eq
  have hmaj : TauCeti.MajorizedBy
      (partitionIntegralVec ν (inducedQuantilePartition φ t ν y_prev))
      (partitionIntegralVec ν (contiguousPartition k (σ_step y_prev))) :=
    majorizedBy_partitionIntegralVec_contiguousPartition ν hν_int (σ_step y_prev) hpart hvol
  let u_vec := fun i : Fin k ↦
    partitionIntegralVec ν (inducedQuantilePartition φ t ν y_prev) (σ_step y_prev i)
  let v_vec := fun i : Fin k ↦
    partitionIntegralVec ν (contiguousPartition k (σ_step y_prev)) (σ_step y_prev i)
  have hu_mono : Monotone u_vec := by
    have hsort : u_vec =
        (condPosteriorMeanVec P Prod.fst (fun i ω ↦ ω.2.2 i) (fun i ω ↦ ω.2.1 i)
          unif t y_prev) ∘ σ_step y_prev := by
      ext i; simp only [u_vec, Function.comp_apply]; exact congrFun hb_eq.symm _
    rw [hsort]; exact Tuple.monotone_sort _
  have hv_mono : Monotone v_vec :=
    monotone_partitionIntegralVec_contiguousPartition ν hν_int (σ_step y_prev)
  have hmaj_uv : TauCeti.MajorizedBy u_vec v_vec :=
    (hmaj.comp_perm_left (σ_step y_prev)).comp_perm_right (σ_step y_prev)
  obtain ⟨α, β, hK_mat⟩ := hasEqualDiagAndOffDiag_iff_exists_compoundSymmMatrix.1 hK
  have hsupp_unif : ∀ i : Fin k, unif {i} ≠ 0 := fun i ↦ by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
    exact ENNReal.div_ne_zero.2 ⟨one_ne_zero, ENNReal.natCast_ne_top k⟩
  have hα_pos : 0 < α :=
    pos_alpha_of_injective_of_channelInfoMatrix_eq_compoundSymmMatrix hk_ge2
      (isInjectiveChannel_iff.1 hId.isInjectiveChannel) hsupp_unif hK_mat
  have hquad_uv : dotProduct u_vec (compoundSymmMatrix k α β *ᵥ u_vec) =
      dotProduct v_vec (compoundSymmMatrix k α β *ᵥ v_vec) := by
    have hperm_inv : ∀ x : Fin k → ℝ,
        dotProduct (x ∘ σ_step y_prev) (compoundSymmMatrix k α β *ᵥ (x ∘ σ_step y_prev)) =
          dotProduct x (compoundSymmMatrix k α β *ᵥ x) := fun x ↦ by
      rw [dotProduct_compoundSymmMatrix_mulVec, dotProduct_compoundSymmMatrix_mulVec]
      congr 1
      · congr 1; exact Equiv.sum_comp (σ_step y_prev) (fun i ↦ x i ^ 2)
      · congr 1; exact congrArg (· ^ 2) (Equiv.sum_comp (σ_step y_prev) x)
    rw [show u_vec = (partitionIntegralVec ν (inducedQuantilePartition φ t ν y_prev)) ∘
          σ_step y_prev from rfl,
      show v_vec = (partitionIntegralVec ν (contiguousPartition k (σ_step y_prev))) ∘
          σ_step y_prev from rfl,
      hperm_inv, hperm_inv, ← hK_mat]
    dsimp only [condStepExpectedSq] at hquad_eq
    rwa [← hb_eq, ← hb_sp_eq]
  have huv_eq : u_vec = v_vec :=
    eq_of_monotone_of_majorizedBy_of_quadForm_eq hα_pos hu_mono hv_mono hmaj_uv hquad_uv
  have hvec_eq : partitionIntegralVec ν (inducedQuantilePartition φ t ν y_prev) =
      partitionIntegralVec ν (contiguousPartition k (σ_step y_prev)) := by
    ext i
    have h := congrFun huv_eq ((σ_step y_prev).symm i)
    simp only [u_vec, v_vec, Equiv.apply_symm_apply] at h
    exact h
  have hae_part : ∀ i : Fin k,
      inducedQuantilePartition φ t ν y_prev i =ᵐ[volume] contiguousPartition k (σ_step y_prev) i :=
    ae_eq_contiguousPartition_of_partitionIntegralVec_eq ν hν_int (σ_step y_prev)
      (Measure.strictMonoOn_quantile_of_noAtoms ν) hpart hvol hvec_eq
  have hae_part_pm : ∀ i : Fin k,
      {u ∈ Set.Icc (0 : ℝ) 1 |
        permutedPosteriorMatchingStep (σ_step y_prev) ν (ν.quantile u) = i} =ᵐ[volume]
      contiguousPartition k (σ_step y_prev) i := by
    intro i
    let φ_pm_const : EncoderSeq ℝ (Fin k) (Fin l) n :=
      fun _ p ↦ permutedPosteriorMatchingStep (σ_step y_prev) ν p.1
    have hsame : inducedQuantilePartition φ_pm_const t ν y_prev i =
        {u ∈ Set.Icc (0 : ℝ) 1 |
          permutedPosteriorMatchingStep (σ_step y_prev) ν (ν.quantile u) = i} := by
      ext u; rw [mem_inducedQuantilePartition_iff]; rfl
    rw [← hsame]
    refine inducedQuantilePartition_ae_eq_of_ae_step φ_pm_const
      (isMeasurableEncoderSeq_iff.2 fun _ ↦
        (measurable_permutedPosteriorMatchingStep _ _).comp measurable_fst)
      t y_prev ν (σ_step y_prev) EventuallyEq.rfl i
  have hae_comp_vol : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      stepEncoder φ t y_prev (ν.quantile u) =
        permutedPosteriorMatchingStep (σ_step y_prev) ν (ν.quantile u) := by
    have hae_cell : ∀ i : Fin k,
        ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          (u ∈ inducedQuantilePartition φ t ν y_prev i) ↔
            (permutedPosteriorMatchingStep (σ_step y_prev) ν (ν.quantile u) = i) := fun i ↦ by
      have hae_i := (hae_part i).trans (hae_part_pm i).symm
      rw [ae_iff]
      have hsub1 : ({a : ℝ |
          ¬ (a ∈ inducedQuantilePartition φ t ν y_prev i ↔
            permutedPosteriorMatchingStep (σ_step y_prev) ν (ν.quantile a) = i)} ∩
          Set.Icc (0 : ℝ) 1) ⊆
          (inducedQuantilePartition φ t ν y_prev i \
            {u ∈ Set.Icc (0 : ℝ) 1 |
              permutedPosteriorMatchingStep (σ_step y_prev) ν (ν.quantile u) = i}) ∪
          ({u ∈ Set.Icc (0 : ℝ) 1 |
              permutedPosteriorMatchingStep (σ_step y_prev) ν (ν.quantile u) = i} \
            inducedQuantilePartition φ t ν y_prev i) := by
        intro u ⟨hne, huI⟩
        by_cases h1 : u ∈ inducedQuantilePartition φ t ν y_prev i
        · exact Or.inl ⟨h1, fun ⟨_, h2⟩ ↦ hne ⟨fun _ ↦ h2, fun _ ↦ h1⟩⟩
        · have h2 : permutedPosteriorMatchingStep (σ_step y_prev) ν (ν.quantile u) = i := by
            by_contra hn
            exact hne ⟨fun h ↦ False.elim (h1 h), fun h ↦ False.elim (hn h)⟩
          exact Or.inr ⟨⟨huI, h2⟩, h1⟩
      rw [Measure.restrict_apply' measurableSet_Icc]
      obtain ⟨h1, h2⟩ := ae_eq_set.mp hae_i
      exact measure_mono_null hsub1 (measure_union_null h1 h2)
    filter_upwards [ae_all_iff.2 hae_cell, ae_restrict_mem measurableSet_Icc] with u hu huI
    exact ((hu (stepEncoder φ t y_prev (ν.quantile u))).mp
      ((mem_inducedQuantilePartition_iff _ _ _ _ _ _).mpr ⟨huI, rfl⟩)).symm
  have hae_step_cdf : ∀ᵐ w ∂ν,
      stepEncoder φ t y_prev (ν.quantile (cdf ν w)) =
        permutedPosteriorMatchingStep (σ_step y_prev) ν (ν.quantile (cdf ν w)) := by
    rw [ae_iff]
    have hpre : {w : ℝ | ¬ stepEncoder φ t y_prev (ν.quantile (cdf ν w)) =
        permutedPosteriorMatchingStep (σ_step y_prev) ν (ν.quantile (cdf ν w))} =
        cdf ν ⁻¹' {u : ℝ | ¬ stepEncoder φ t y_prev (ν.quantile u) =
          permutedPosteriorMatchingStep (σ_step y_prev) ν (ν.quantile u)} := rfl
    have hbad_u : MeasurableSet {u : ℝ | ¬ stepEncoder φ t y_prev (ν.quantile u) =
        permutedPosteriorMatchingStep (σ_step y_prev) ν (ν.quantile u)} :=
      (measurableSet_eq_fun
        ((measurable_stepEncoder (isMeasurableEncoderSeq_iff.1 hφ t) y_prev).comp
          (Measure.measurable_quantile ν))
        ((measurable_permutedPosteriorMatchingStep (σ_step y_prev) ν).comp
          (Measure.measurable_quantile ν))).compl
    rw [hpre, ← Measure.map_apply (monotone_cdf ν).measurable hbad_u,
      Measure.cdf_map_eq_volume_restrict ν]
    exact ae_iff.1 hae_comp_vol
  filter_upwards [hae_step_cdf, Measure.quantile_cdf_ae ν] with w hw1 hw2
  simp only [id_eq] at hw2
  rwa [hw2] at hw1

/-- **Theorem 3 Essential Uniqueness (joint a.s. form, `\label{th:info_max_dist_min}`)**:
under the three channel conditions and an atomless source $P_W$ with $\mathbb{E}[W^2] < \infty$,
any optimal encoder $\varphi \in \mathsf{\Phi}$ achieving `IsInfoMaxMMSEOptimal` at step $t$
satisfies that there exists a history-dependent permutation $\sigma_t : \mathcal{Y}^{t-1} \to
S_k$ such that almost surely under the joint feedback law,
$X_t = \phi_{t, Y^{t-1}}^{\mathrm{PM}, \sigma_t(Y^{t-1})}(W)$! -/
theorem ae_eq_permutedPosteriorMatchingStep_of_isInfoMaxMMSEOptimal {k l n : ℕ}
    [NeZero k] (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW]
    (hw2 : MemLp id 2 μW) (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (hT3 : SatisfiesTheorem3Conditions κ)
    (φ : EncoderSeq ℝ (Fin k) (Fin l) n) (hφ : IsMeasurableEncoderSeq φ) (t : Fin n)
    (hopt : IsInfoMaxMMSEOptimal μW κ id φ hφ t) :
    ∃ σ_y : (Fin t.1 → Fin l) → Equiv.Perm (Fin k),
      ∀ᵐ ω ∂feedbackMeasure μW κ φ hφ,
        ω.2.1 t = permutedPosteriorMatchingStep (σ_y (outputPrefix (fun i ω' ↦ ω'.2.2 i) t ω))
          (conditionalPosteriorLaw μW κ t.1 (prefixEncoder φ t.1 t.2.le)
            (outputPrefix (fun i ω' ↦ ω'.2.2 i) t ω)) ω.1 := by
  classical
  let P := feedbackMeasure μW κ φ hφ
  let Y_pre : ℝ × (Fin n → Fin k) × (Fin n → Fin l) → Fin t.1 → Fin l :=
    outputPrefix (fun i ω ↦ ω.2.2 i) t
  have hY_pre_meas : Measurable Y_pre := feedback_measurable_outputPrefix t
  have hstep_choice : ∀ y_prev : Fin t.1 → Fin l,
      ∃ σ : Equiv.Perm (Fin k),
        P (Y_pre ⁻¹' {y_prev}) ≠ 0 →
          stepEncoder φ t y_prev =ᵐ[(P[|Y_pre ⁻¹' {y_prev}]).map Prod.fst]
            permutedPosteriorMatchingStep σ ((P[|Y_pre ⁻¹' {y_prev}]).map Prod.fst) := by
    intro y_prev
    by_cases hy0 : P (Y_pre ⁻¹' {y_prev}) = 0
    · exact ⟨Equiv.refl (Fin k), fun h ↦ absurd hy0 h⟩
    · obtain ⟨σ, hσ⟩ := eq_permutedPosteriorMatchingStep_ae_of_isInfoMaxMMSEOptimal
        μW hw2 κ hT3 φ hφ t hopt y_prev hy0
      exact ⟨σ, fun _ ↦ hσ⟩
  choose σ_y hσ_y using hstep_choice
  refine ⟨σ_y, ?_⟩
  have hdet := isDeterministicFeedbackProcess_iff.1
    (isDeterministicFeedbackProcess_feedbackMeasure μW κ φ hφ)
  have hX_ae := hdet.2.2 t
  rw [ae_iff]
  let bad : Set (ℝ × (Fin n → Fin k) × (Fin n → Fin l)) :=
    {ω | ¬ ω.2.1 t = permutedPosteriorMatchingStep (σ_y (Y_pre ω))
      (conditionalPosteriorLaw μW κ t.1 (prefixEncoder φ t.1 t.2.le) (Y_pre ω)) ω.1}
  have hunion : bad = ⋃ y_prev : Fin t.1 → Fin l, bad ∩ Y_pre ⁻¹' {y_prev} := by
    ext ω; simp [bad]
  change P bad = 0
  rw [hunion, measure_iUnion_null_iff]
  intro y_prev
  by_cases hy0 : P (Y_pre ⁻¹' {y_prev}) = 0
  · exact measure_mono_null Set.inter_subset_right hy0
  · have hA_meas : MeasurableSet (Y_pre ⁻¹' {y_prev}) :=
      hY_pre_meas (MeasurableSet.singleton y_prev)
    have hae_w : ∀ᵐ ω ∂P.restrict (Y_pre ⁻¹' {y_prev}),
        stepEncoder φ t y_prev ω.1 =
          permutedPosteriorMatchingStep (σ_y y_prev)
            ((P[|Y_pre ⁻¹' {y_prev}]).map Prod.fst) ω.1 := by
      have hae_cond : ∀ᵐ ω ∂P[|Y_pre ⁻¹' {y_prev}],
          stepEncoder φ t y_prev ω.1 =
            permutedPosteriorMatchingStep (σ_y y_prev)
              ((P[|Y_pre ⁻¹' {y_prev}]).map Prod.fst) ω.1 := by
        have hbad_w : MeasurableSet {w : ℝ | ¬ stepEncoder φ t y_prev w =
            permutedPosteriorMatchingStep (σ_y y_prev)
              ((P[|Y_pre ⁻¹' {y_prev}]).map Prod.fst) w} :=
          (measurableSet_eq_fun (measurable_stepEncoder (isMeasurableEncoderSeq_iff.1 hφ t) y_prev)
            (measurable_permutedPosteriorMatchingStep _ _)).compl
        have h0 := ae_iff.1 (hσ_y y_prev hy0)
        rw [Measure.map_apply measurable_fst hbad_w] at h0
        exact ae_iff.2 h0
      have hres_eq : P.restrict (Y_pre ⁻¹' {y_prev}) =
          P (Y_pre ⁻¹' {y_prev}) • (P[|Y_pre ⁻¹' {y_prev}]) := by
        ext S _
        simp only [ProbabilityTheory.cond, smul_apply, smul_eq_mul,
          ← mul_assoc, ENNReal.mul_inv_cancel hy0 (measure_ne_top P _), one_mul]
      rw [hres_eq]
      exact Filter.Eventually.filter_mono (Measure.ae_smul_measure_le _) hae_cond
    have hae_res : ∀ᵐ ω ∂P.restrict (Y_pre ⁻¹' {y_prev}), ω ∉ bad := by
      rw [ae_restrict_iff' hA_meas] at hae_w ⊢
      filter_upwards [hae_w, hX_ae] with ω hω1 hω2 hωA
      have hy : Y_pre ω = y_prev := hωA
      have hpost := conditionalPosteriorLaw_eq_cond_map_prefix μW κ φ hφ t y_prev hy0
      have hstep_val := hω1 hωA
      have heq : ω.2.1 t = permutedPosteriorMatchingStep (σ_y (Y_pre ω))
          (conditionalPosteriorLaw μW κ t.1 (prefixEncoder φ t.1 t.2.le) (Y_pre ω)) ω.1 := by
        rw [hω2]
        change φ t (ω.1, Y_pre ω) = _
        rw [hy, hpost]
        exact hstep_val
      exact fun hmem : ω ∈ bad ↦ hmem heq
    have h0 := ae_iff.1 hae_res
    rw [Measure.restrict_apply' hA_meas] at h0
    have hsub_bad : bad ∩ Y_pre ⁻¹' {y_prev} ⊆ {a | ¬ a ∉ bad} ∩ Y_pre ⁻¹' {y_prev} :=
      fun ω ⟨h1, h2⟩ ↦ ⟨not_not.2 h1, h2⟩
    exact measure_mono_null hsub_bad h0

end Theorem3SufficiencyAndUniqueness

end Papers.arxiv_2606_09698
