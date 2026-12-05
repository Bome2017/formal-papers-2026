module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Kshitij Patel, Rustem Islamov,
   Sebastian U Stich, Aurelien Lucchi, Eduard Gorbunov, Lingxiao Wang, "What's in a Smoothness
   Constant? Tighter Rates for Local SGD with Bounded Second-order Heterogeneity",
   arXiv:2607.14731 (v1), https://arxiv.org/abs/2607.14731v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14731.UpperConsensus

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Consensus-Error Local SGD Bounds (`\mathcal{P}^{H, B, \sigma}_{\zeta_\star, \tau}`)

This module formalizes Lemmas 7–10, the tuned consensus step-size `consensusStepsize`, Theorems 1
and 6 (with explicit constant `18`), and the mini-batch comparison regime Remark 3 from
`arXiv:2607.14731v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_14731.InProblemClassAt.seqC_le_of_maxV`,
  `Papers.arxiv_2607_14731.InProblemClassAt.maxC_le_of_maxV`: refined consensus-error upper
  bound (Lemma 7).
* `Papers.arxiv_2607_14731.InZetaStarTauClassAt.seqV_le`,
  `Papers.arxiv_2607_14731.InZetaStarTauClassAt.maxV_le`: trajectory heterogeneity upper bound
  (Lemma 8).
* `Papers.arxiv_2607_14731.InZetaStarTauClassAt.maxA_le`,
  `Papers.arxiv_2607_14731.InZetaStarTauClassAt.maxC_le_refined`: self-bounded trajectory
  iterate error and refined consensus-error bounds (Lemmas 9 and 10).
* `Papers.arxiv_2607_14731.consensusStepsize`,
  `Papers.arxiv_2607_14731.InZetaStarTauClassAt.localSGD_consensus_rate`,
  `Papers.arxiv_2607_14731.InZetaStarTauClass.localSGD_consensus_rate`: Local SGD convergence
  rate over `\mathcal{P}^{H, B, \sigma}_{\zeta_\star, \tau}` (Theorems 1 and 6).
* `Papers.arxiv_2607_14731.consensus_rate_le_minibatch_of_regime`: regime comparison against
  Large Mini-batch SGD (Remark 3, "Beating Mini-batch SGD", `neurips_2026.tex`, lines 740–752).

## Source correspondence

From `neurips_2026.tex` (`arXiv:2607.14731v1`):
* Section 3.1 (`\label{thm:lsgd_consensus_informal}` and Remark 3 "Beating Mini-batch SGD",
  lines 732–752): `InZetaStarTauClass.localSGD_consensus_rate`,
  `consensus_rate_le_minibatch_of_regime`.
* Appendix C (`\label{lem:consensus_bound_V_max}`, lines 1277–1404): `seqC_le_of_maxV`,
  `maxV_le`, `maxA_le`,
  `maxC_le_refined`.
* Appendix D (`\label{thm:lsgd_consensus}`, lines 1672–1735): `consensusStepsize`,
  `InZetaStarTauClassAt.localSGD_consensus_rate`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped RealInnerProductSpace BigOperators

namespace Papers.arxiv_2607_14731

/-! ### 1. Refined Consensus and Trajectory Heterogeneity Bounds (Lemmas 7–10) -/

section ConsensusBounds

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

private theorem rpow_third_pow_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hx]
  norm_num

private theorem le_rpow_third_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ b ^ (1 / 3 : ℝ) ↔ a ^ 3 ≤ b := by
  constructor
  · intro h
    calc
      a ^ 3 ≤ (b ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ ha h 3
      _ = b := rpow_third_pow_three hb
  · intro h
    have hpow : (a ^ 3) ^ (1 / 3 : ℝ) ≤ b ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg ha 3) h (by norm_num)
    rwa [← Real.rpow_natCast a 3, ← Real.rpow_mul ha,
      show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow

private theorem seqC_succ_le_of_mod_ne_zero {P : ProblemInstance M d 𝒵} {H B σ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (h : InProblemClassAt P H B σ xStar)
    {K R s : ℕ} (hK2 : 2 ≤ K) {η : ℝ} (hη0 : 0 ≤ η) (hηH : η * H ≤ 2)
    (hs : s ≤ K * R) (hmod : (s + 1) % K ≠ 0) :
    seqC P K η (s + 1) ≤
      (1 + 1 / ((K : ℝ) - 1)) * seqC P K η s + (η ^ 2 * K * maxV P K R η + η ^ 2 * σ ^ 2) := by
  have : Nonempty (Fin M) := h.nonempty_finM
  have : IsProbabilityMeasure P.stepLaw := h.isProbabilityMeasure_stepLaw
  have : IsProbabilityMeasure (P.histLaw s) := h.isProbabilityMeasure_histLaw s
  have : IsProbabilityMeasure (P.histLaw (s + 1)) := h.isProbabilityMeasure_histLaw (s + 1)
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    linarith
  let y : SampleHist M 𝒵 s → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ ghostIter P K η s ω - η • P.globalGrad (ghostIter P K η s ω)
  have hy_meas : Measurable y :=
    (h.measurable_ghostIter K η s).sub
      (measurable_const_smul_euclidean η
        (h.hasLipschitzGrad_globalObj.continuous_grad.measurable.comp
          (h.measurable_ghostIter K η s)))
  have hy_sq : Integrable (fun ω ↦ ‖y ω‖ ^ 2) (P.histLaw s) := by
    have hgrad_sq : Integrable (fun ω ↦ ‖P.globalGrad (ghostIter P K η s ω)‖ ^ 2)
        (P.histLaw s) := by
      refine ((h.integrable_norm_ghostIter_sub_sq K η s xStar).const_mul (H ^ 2)).mono'
        (((h.hasLipschitzGrad_globalObj.continuous_grad.measurable.comp
          (h.measurable_ghostIter K η s)).norm.pow_const 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hlip := h.hasLipschitzGrad_globalObj.lipschitz (ghostIter P K η s ω) xStar
      rw [h.globalGrad_xStar, sub_zero] at hlip
      exact (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans_eq (by ring)
    have hsmul_sq : Integrable (fun ω ↦ ‖η • P.globalGrad (ghostIter P K η s ω)‖ ^ 2)
        (P.histLaw s) := by
      have heq : (fun ω ↦ ‖η • P.globalGrad (ghostIter P K η s ω)‖ ^ 2) =
          fun ω ↦ η ^ 2 * ‖P.globalGrad (ghostIter P K η s ω)‖ ^ 2 := by
        ext ω; simp [norm_smul, mul_pow]
      rw [heq]; exact hgrad_sq.const_mul _
    refine (((h.integrable_norm_ghostIter_sq K η s).const_mul 2).add
      (hsmul_sq.const_mul 2)).mono' (hy_meas.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sub_sq_le_two_mul_add_two_mul _ _
  have htent_int : ∀ m : Fin M, Integrable (fun ω' : SampleHist M 𝒵 (s + 1) ↦
      ‖tentativeLocalSGD P K η s (histInit ω') (histLast ω') m - y (histInit ω')‖ ^ 2)
      (P.histLaw (s + 1)) := fun m ↦ by
    have hloc_eq : (fun ω' : SampleHist M 𝒵 (s + 1) ↦
        tentativeLocalSGD P K η s (histInit ω') (histLast ω') m) =
        fun ω' ↦ localSGD P K η (s + 1) ω' m :=
      funext fun ω' ↦ (localSGD_succ_of_mod_ne_zero P η hmod ω' m).symm
    have hm1 : Measurable fun ω' : SampleHist M 𝒵 (s + 1) ↦
        tentativeLocalSGD P K η s (histInit ω') (histLast ω') m :=
      hloc_eq ▸ h.measurable_localSGD K η (s + 1) m
    have hm2 : Measurable fun ω' : SampleHist M 𝒵 (s + 1) ↦ y (histInit ω') :=
      hy_meas.comp measurable_histInit
    have hint1 : Integrable (fun ω' : SampleHist M 𝒵 (s + 1) ↦
        ‖tentativeLocalSGD P K η s (histInit ω') (histLast ω') m‖ ^ 2) (P.histLaw (s + 1)) := by
      have hsq_eq : (fun ω' : SampleHist M 𝒵 (s + 1) ↦
          ‖tentativeLocalSGD P K η s (histInit ω') (histLast ω') m‖ ^ 2) =
          fun ω' ↦ ‖localSGD P K η (s + 1) ω' m‖ ^ 2 := by
        ext ω'; rw [localSGD_succ_of_mod_ne_zero P η hmod ω' m]
      rw [hsq_eq]; exact h.integrable_norm_localSGD_sq K η (s + 1) m
    have hint2 : Integrable (fun ω' : SampleHist M 𝒵 (s + 1) ↦
        ‖y (histInit ω')‖ ^ 2) (P.histLaw (s + 1)) := by
      simpa only [histPrefix_succ_self] using
        h.integrable_comp_histPrefix (Nat.le_succ s) hy_sq
    refine ((hint1.const_mul 2).add (hint2.const_mul 2)).mono'
      ((hm1.sub hm2).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω' ↦ ?_)
    rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sub_sq_le_two_mul_add_two_mul _ _
  have hluo : seqC P K η (s + 1) ≤ finAvg (fun m : Fin M ↦ ∫ ω' : SampleHist M 𝒵 (s + 1),
      ‖tentativeLocalSGD P K η s (histInit ω') (histLast ω') m - y (histInit ω')‖ ^ 2
        ∂(P.histLaw (s + 1))) := by
    rw [seqC_def]
    have hL_int : Integrable (fun ω' : SampleHist M 𝒵 (s + 1) ↦ finAvg (fun m : Fin M ↦
        ‖localSGD P K η (s + 1) ω' m - ghostIter P K η (s + 1) ω'‖ ^ 2))
        (P.histLaw (s + 1)) := by
      simp only [finAvg_def]
      exact (integrable_finsetSum Finset.univ fun m _ ↦
        h.integrable_norm_consensus_sq K η (s + 1) m).const_mul _
    have hR_int : Integrable (fun ω' : SampleHist M 𝒵 (s + 1) ↦ finAvg (fun m : Fin M ↦
        ‖tentativeLocalSGD P K η s (histInit ω') (histLast ω') m - y (histInit ω')‖ ^ 2))
        (P.histLaw (s + 1)) := by
      simp only [finAvg_def]
      exact (integrable_finsetSum Finset.univ fun m _ ↦ htent_int m).const_mul _
    have hcomm_L : finAvg (fun m : Fin M ↦ ∫ ω',
        ‖localSGD P K η (s + 1) ω' m - ghostIter P K η (s + 1) ω'‖ ^ 2 ∂(P.histLaw (s + 1))) =
        ∫ ω', finAvg (fun m : Fin M ↦
          ‖localSGD P K η (s + 1) ω' m - ghostIter P K η (s + 1) ω'‖ ^ 2)
          ∂(P.histLaw (s + 1)) := by
      simp only [finAvg_def]
      rw [← integral_finsetSum Finset.univ fun m _ ↦
        h.integrable_norm_consensus_sq K η (s + 1) m, ← integral_const_mul]
    have hcomm_R : finAvg (fun m : Fin M ↦ ∫ ω',
        ‖tentativeLocalSGD P K η s (histInit ω') (histLast ω') m - y (histInit ω')‖ ^ 2
          ∂(P.histLaw (s + 1))) =
        ∫ ω', finAvg (fun m : Fin M ↦
          ‖tentativeLocalSGD P K η s (histInit ω') (histLast ω') m - y (histInit ω')‖ ^ 2)
          ∂(P.histLaw (s + 1)) := by
      simp only [finAvg_def]
      rw [← integral_finsetSum Finset.univ fun m _ ↦ htent_int m, ← integral_const_mul]
    rw [hcomm_L, hcomm_R]
    refine integral_mono hL_int hR_int fun ω' ↦ ?_
    have hpt : (fun m : Fin M ↦
        ‖tentativeLocalSGD P K η s (histInit ω') (histLast ω') m - y (histInit ω')‖ ^ 2) =
        fun m : Fin M ↦ ‖localSGD P K η (s + 1) ω' m - y (histInit ω')‖ ^ 2 := by
      ext m; rw [localSGD_succ_of_mod_ne_zero P η hmod ω' m]
    rw [hpt, ghostIter_def]
    exact empirical_variance_le (localSGD P K η (s + 1) ω') (y (histInit ω'))
  have hcond_m : ∀ m : Fin M, ∫ ω' : SampleHist M 𝒵 (s + 1),
      ‖tentativeLocalSGD P K η s (histInit ω') (histLast ω') m - y (histInit ω')‖ ^ 2
        ∂(P.histLaw (s + 1)) ≤
      ∫ ω : SampleHist M 𝒵 s,
        ‖(localSGD P K η s ω m - η • P.gradF m (localSGD P K η s ω m)) - y ω‖ ^ 2 ∂(P.histLaw s) +
        η ^ 2 * σ ^ 2 := fun m ↦ by
    have htower := h.integral_histLaw_succ (htent_int m)
    rw [htower.2]
    have hdet_meas : Measurable fun ω : SampleHist M 𝒵 s ↦
        (localSGD P K η s ω m - η • P.gradF m (localSGD P K η s ω m)) - y ω :=
      ((h.measurable_localSGD K η s m).sub
        (measurable_const_smul_euclidean η
          ((h.hasLipschitzGrad m).continuous_grad.measurable.comp
            (h.measurable_localSGD K η s m)))).sub hy_meas
    have hdet_sq : Integrable (fun ω : SampleHist M 𝒵 s ↦
        ‖(localSGD P K η s ω m - η • P.gradF m (localSGD P K η s ω m)) - y ω‖ ^ 2)
        (P.histLaw s) := by
      have hgrad_m_sq : Integrable (fun ω ↦ ‖P.gradF m (localSGD P K η s ω m)‖ ^ 2)
          (P.histLaw s) := by
        have hloc_sub : Integrable (fun ω ↦ ‖localSGD P K η s ω m - xStar‖ ^ 2) (P.histLaw s) :=
          h.integrable_norm_localSGD_sub_sq K η s m xStar
        refine ((hloc_sub.const_mul (2 * H ^ 2)).add
          (integrable_const (2 * ‖P.gradF m xStar‖ ^ 2))).mono'
          (((h.hasLipschitzGrad m).continuous_grad.measurable.comp
            (h.measurable_localSGD K η s m)).norm.pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
        have hlip := (h.hasLipschitzGrad m).lipschitz (localSGD P K η s ω m) xStar
        have htri : ‖P.gradF m (localSGD P K η s ω m)‖ ≤
            ‖P.gradF m (localSGD P K η s ω m) - P.gradF m xStar‖ + ‖P.gradF m xStar‖ :=
          norm_le_norm_sub_add _ _
        have htri2 : ‖P.gradF m (localSGD P K η s ω m)‖ ≤
            H * ‖localSGD P K η s ω m - xStar‖ + ‖P.gradF m xStar‖ := by linarith
        have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri2 2).trans
          (mod_am_gm (a := H * ‖localSGD P K η s ω m - xStar‖) (b := ‖P.gradF m xStar‖) zero_lt_one)
        linarith [show (1 + 1 / (1 : ℝ)) * (H * ‖localSGD P K η s ω m - xStar‖) ^ 2 +
          (1 + 1) * ‖P.gradF m xStar‖ ^ 2 =
          2 * H ^ 2 * ‖localSGD P K η s ω m - xStar‖ ^ 2 + 2 * ‖P.gradF m xStar‖ ^ 2 by ring]
      have hupd_sq : Integrable (fun ω ↦
          ‖localSGD P K η s ω m - η • P.gradF m (localSGD P K η s ω m)‖ ^ 2) (P.histLaw s) := by
        have hsmul_sq : Integrable (fun ω ↦ ‖η • P.gradF m (localSGD P K η s ω m)‖ ^ 2)
            (P.histLaw s) := by
          have heq : (fun ω ↦ ‖η • P.gradF m (localSGD P K η s ω m)‖ ^ 2) =
              fun ω ↦ η ^ 2 * ‖P.gradF m (localSGD P K η s ω m)‖ ^ 2 := by
            ext ω; simp [norm_smul, mul_pow]
          rw [heq]; exact hgrad_m_sq.const_mul _
        have hupd_meas : Measurable fun ω ↦
            localSGD P K η s ω m - η • P.gradF m (localSGD P K η s ω m) :=
          (h.measurable_localSGD K η s m).sub
            (measurable_const_smul_euclidean η
              ((h.hasLipschitzGrad m).continuous_grad.measurable.comp
                (h.measurable_localSGD K η s m)))
        refine (((h.integrable_norm_localSGD_sq K η s m).const_mul 2).add
          (hsmul_sq.const_mul 2)).mono' (hupd_meas.norm.pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
        exact norm_sub_sq_le_two_mul_add_two_mul _ _
      refine ((hupd_sq.const_mul 2).add (hy_sq.const_mul 2)).mono'
        (hdet_meas.norm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_sub_sq_le_two_mul_add_two_mul _ _
    refine (integral_mono htower.1 (hdet_sq.add (integrable_const (η ^ 2 * σ ^ 2))) fun ω ↦ ?_)
      |>.trans_eq ?_
    · let x := localSGD P K η s ω m
      let u := (x - η • P.gradF m x) - y ω
      let ξ : StepSample M 𝒵 → EuclideanSpace ℝ (Fin d) :=
        fun z ↦ η • (P.gradLoss x (z m) - P.gradF m x)
      have hξ_meas : Measurable ξ :=
        measurable_const_smul_euclidean η
          (((h.measurable_gradLoss_at x).sub measurable_const).comp (measurable_pi_apply m))
      have hξ_sq : Integrable (fun z ↦ ‖ξ z‖ ^ 2) P.stepLaw := by
        have heq : (fun z : StepSample M 𝒵 ↦ ‖ξ z‖ ^ 2) =
            fun z ↦ η ^ 2 * ‖P.gradLoss x (z m) - P.gradF m x‖ ^ 2 := by
          ext z; simp [ξ, norm_smul, mul_pow]
        rw [heq]
        exact (h.integrable_stepLaw_eval m (h.integrable_noise_sq m x)).const_mul _
      have hξ_zero : ∫ z, ξ z ∂P.stepLaw = 0 := by
        change ∫ z, η • (P.gradLoss x (z m) - P.gradF m x) ∂P.stepLaw = 0
        rw [integral_smul,
          h.integral_stepLaw_eval m (g := fun u ↦ P.gradLoss x u - P.gradF m x)
            (((h.measurable_gradLoss_at x).sub measurable_const).aestronglyMeasurable),
          h.integral_noise_eq_zero m x, smul_zero]
      have hrew : (fun z : StepSample M 𝒵 ↦
          ‖tentativeLocalSGD P K η s (histInit (histSnoc ω z))
            (histLast (histSnoc ω z)) m - y (histInit (histSnoc ω z))‖ ^ 2) =
          fun z ↦ ‖u - ξ z‖ ^ 2 := by
        ext z
        simp only [histInit_histSnoc, histLast_histSnoc, tentativeLocalSGD_def, u, ξ, x]
        congr 2; rw [smul_sub]; abel
      rw [hrew, integral_norm_sub_sq_of_integral_eq_zero u hξ_meas hξ_sq hξ_zero]
      have hξ_le : ∫ z, ‖ξ z‖ ^ 2 ∂P.stepLaw ≤ η ^ 2 * σ ^ 2 := by
        have heq : (fun z : StepSample M 𝒵 ↦ ‖ξ z‖ ^ 2) =
            fun z ↦ η ^ 2 * ‖P.gradLoss x (z m) - P.gradF m x‖ ^ 2 := by
          ext z; simp [ξ, norm_smul, mul_pow]
        rw [heq, integral_const_mul,
          h.integral_stepLaw_eval m (g := fun u ↦ ‖P.gradLoss x u - P.gradF m x‖ ^ 2)
            ((((h.measurable_gradLoss_at x).sub measurable_const).norm.pow_const 2)
              |>.aestronglyMeasurable)]
        exact mul_le_mul_of_nonneg_left (h.variance_le m x) (sq_nonneg η)
      change ‖u‖ ^ 2 + ∫ z, ‖ξ z‖ ^ 2 ∂P.stepLaw ≤ ‖u‖ ^ 2 + η ^ 2 * σ ^ 2
      linarith
    · have hadd := integral_add hdet_sq (integrable_const (η ^ 2 * σ ^ 2))
      rw [integral_const, probReal_univ, one_smul] at hadd
      exact hadd
  have havg_cond := hluo.trans (finAvg_mono hcond_m)
  rw [finAvg_add, finAvg_const] at havg_cond
  have hstep_det : ∀ (m : Fin M) (ω : SampleHist M 𝒵 s),
      ‖(localSGD P K η s ω m - η • P.gradF m (localSGD P K η s ω m)) - y ω‖ ^ 2 ≤
        (1 + 1 / ((K : ℝ) - 1)) * ‖localSGD P K η s ω m - ghostIter P K η s ω‖ ^ 2 +
          η ^ 2 * K * ‖P.gradF m (ghostIter P K η s ω) - P.globalGrad (ghostIter P K η s ω)‖ ^ 2 :=
    fun m ω ↦ by
      let xm := localSGD P K η s ω m
      let xbar := ghostIter P K η s ω
      let u := (xm - η • P.gradF m xm) - (xbar - η • P.gradF m xbar)
      let v := η • (P.gradF m xbar - P.globalGrad xbar)
      have hdiff : (xm - η • P.gradF m xm) - y ω = u - v := by
        dsimp only [y, u, v, xbar]; simp only [smul_sub]; abel
      rw [hdiff]
      have ham := norm_sub_sq_le_mod_am_gm u v hK1_pos
      have hu_le : ‖u‖ ^ 2 ≤ ‖xm - xbar‖ ^ 2 :=
        h.norm_sub_smul_gradF_sq_le hη0 hηH m xm xbar
      have hv_eq : (1 + ((K : ℝ) - 1)) * ‖v‖ ^ 2 =
          η ^ 2 * K * ‖P.gradF m xbar - P.globalGrad xbar‖ ^ 2 := by
        dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg hη0, mul_pow]; ring
      have hc1 : 0 ≤ 1 + 1 / ((K : ℝ) - 1) := by positivity
      linarith [mul_le_mul_of_nonneg_left hu_le hc1]
  have havg_det : finAvg (fun m : Fin M ↦ ∫ ω : SampleHist M 𝒵 s,
      ‖(localSGD P K η s ω m - η • P.gradF m (localSGD P K η s ω m)) - y ω‖ ^ 2 ∂(P.histLaw s)) ≤
      (1 + 1 / ((K : ℝ) - 1)) * seqC P K η s + η ^ 2 * K * seqV P K η s := by
    have hm_int : ∀ m : Fin M, ∫ ω : SampleHist M 𝒵 s,
        ‖(localSGD P K η s ω m - η • P.gradF m (localSGD P K η s ω m)) - y ω‖ ^ 2 ∂(P.histLaw s) ≤
        (1 + 1 / ((K : ℝ) - 1)) * ∫ ω, ‖localSGD P K η s ω m - ghostIter P K η s ω‖ ^ 2
          ∂(P.histLaw s) +
          η ^ 2 * K * ∫ ω,
            ‖P.gradF m (ghostIter P K η s ω) - P.globalGrad (ghostIter P K η s ω)‖ ^ 2
              ∂(P.histLaw s) := fun m ↦ by
      have hm_l := ((h.measurable_localSGD K η s m).sub
        (measurable_const_smul_euclidean η
          ((h.hasLipschitzGrad m).continuous_grad.measurable.comp
            (h.measurable_localSGD K η s m)))).sub hy_meas
      have hint_l : Integrable (fun ω ↦
          ‖(localSGD P K η s ω m - η • P.gradF m (localSGD P K η s ω m)) - y ω‖ ^ 2)
          (P.histLaw s) := by
        refine (((h.integrable_norm_consensus_sq K η s m).const_mul (1 + 1 / ((K : ℝ) - 1))).add
          ((h.integrable_norm_gradF_sub_globalGrad_sq K η s m).const_mul (η ^ 2 * K))).mono'
          (hm_l.norm.pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
        exact hstep_det m ω
      have hint_r := ((h.integrable_norm_consensus_sq K η s m).const_mul
        (1 + 1 / ((K : ℝ) - 1))).add
        ((h.integrable_norm_gradF_sub_globalGrad_sq K η s m).const_mul (η ^ 2 * K))
      have hadd := integral_add
        ((h.integrable_norm_consensus_sq K η s m).const_mul (1 + 1 / ((K : ℝ) - 1)))
        ((h.integrable_norm_gradF_sub_globalGrad_sq K η s m).const_mul (η ^ 2 * K))
      rw [integral_const_mul, integral_const_mul] at hadd
      exact (integral_mono hint_l hint_r (fun ω ↦ hstep_det m ω)).trans_eq hadd
    calc
      finAvg (fun m : Fin M ↦ ∫ ω,
          ‖(localSGD P K η s ω m - η • P.gradF m (localSGD P K η s ω m)) - y ω‖ ^ 2
            ∂(P.histLaw s))
        ≤ finAvg (fun m : Fin M ↦
            (1 + 1 / ((K : ℝ) - 1)) * ∫ ω, ‖localSGD P K η s ω m - ghostIter P K η s ω‖ ^ 2
              ∂(P.histLaw s) +
            η ^ 2 * K * ∫ ω, ‖P.gradF m (ghostIter P K η s ω) -
              P.globalGrad (ghostIter P K η s ω)‖ ^ 2 ∂(P.histLaw s)) := finAvg_mono hm_int
      _ = (1 + 1 / ((K : ℝ) - 1)) * seqC P K η s + η ^ 2 * K * seqV P K η s := by
          rw [finAvg_add, finAvg_const_mul, finAvg_const_mul, ← seqC_def, ← seqV_def]
  have hV_le : seqV P K η s ≤ maxV P K R η := le_maxV hs
  have hmul_V : η ^ 2 * K * seqV P K η s ≤ η ^ 2 * K * maxV P K R η :=
    mul_le_mul_of_nonneg_left hV_le (by positivity)
  linarith

namespace InProblemClassAt

/-- **Lemma 7** (`\label{lem:consensus_bound_V_max}`, `neurips_2026.tex`, lines 1277–1321):
for `h : InProblemClassAt P H B σ xStar`, `1 ≤ K`, `0 ≤ η`, `η * H ≤ 2`, and `t ≤ K * R`,
`seqC P K η t ≤ 3 * ((t - commRound K t : ℕ) : ℝ) * (η ^ 2 * K * maxV P K R η + η ^ 2 * σ ^ 2)`.
-/
theorem seqC_le_of_maxV {P : ProblemInstance M d 𝒵} {H B σ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (h : InProblemClassAt P H B σ xStar)
    {K R : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη0 : 0 ≤ η) (hηH : η * H ≤ 2)
    {t : ℕ} (ht : t ≤ K * R) :
    seqC P K η t ≤
      3 * ((t - commRound K t : ℕ) : ℝ) * (η ^ 2 * K * maxV P K R η + η ^ 2 * σ ^ 2) := by
  by_cases hmod : t % K = 0
  · rw [h.seqC_of_mod_eq_zero η hmod, sub_commRound_eq_mod, hmod]
    simp
  · have hK2 : 2 ≤ K := by
      rcases Nat.eq_or_lt_of_le hK with rfl | hlt
      · exact False.elim (hmod (Nat.mod_one t))
      · exact hlt
    have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK2
      linarith
    set q : ℝ := 1 + 1 / ((K : ℝ) - 1)
    set c : ℝ := η ^ 2 * K * maxV P K R η + η ^ 2 * σ ^ 2
    have hq_ge : 1 ≤ q := by dsimp only [q]; linarith [one_div_pos.mpr hK1_pos]
    have hV0 := maxV_nonneg P K R η
    have hc_nonneg : 0 ≤ c := add_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg η) (Nat.cast_nonneg K)) hV0)
      (mul_nonneg (sq_nonneg η) (sq_nonneg σ))
    let r : ℕ := commRound K t
    let k : ℕ := t - commRound K t
    have hk_lt : k < K := sub_commRound_lt hK t
    have htr : r + k = t := Nat.add_sub_of_le (commRound_le K t)
    have hr_mod : r % K = 0 := by
      dsimp only [r]; rw [commRound_def]; exact Nat.mul_mod_left (t / K) K
    have hunroll : ∀ j : ℕ, j < K → r + j ≤ K * R →
        seqC P K η (r + j) ≤ c * ∑ i ∈ Finset.range j, q ^ i := by
      intro j hj hle
      induction j with
      | zero =>
        rw [Nat.add_zero, h.seqC_of_mod_eq_zero η hr_mod, Finset.range_zero,
          Finset.sum_empty, mul_zero]
      | succ j ih =>
        have hj_lt : j < K := Nat.lt_of_succ_lt hj
        have hrj_le : r + j ≤ K * R := Nat.le_trans (Nat.le_succ _) hle
        have hstep_mod : ((r + j) + 1) % K ≠ 0 := by
          dsimp only [r]
          rw [commRound_def, mul_comm (t / K) K,
            show K * (t / K) + j + 1 = K * (t / K) + (j + 1) by omega,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
          exact Nat.succ_ne_zero j
        have hrec := seqC_succ_le_of_mod_ne_zero h hK2 hη0 hηH hrj_le hstep_mod
        have ihj := ih hj_lt hrj_le
        calc
          seqC P K η (r + (j + 1))
            ≤ q * seqC P K η (r + j) + c := hrec
          _ ≤ q * (c * ∑ i ∈ Finset.range j, q ^ i) + c := by gcongr
          _ = c * (1 + ∑ i ∈ Finset.range j, q ^ (i + 1)) := by
              rw [mul_left_comm, Finset.mul_sum]
              simp_rw [← pow_succ']
              ring
          _ = c * ∑ i ∈ Finset.range (j + 1), q ^ i := by
              rw [Finset.sum_range_succ', pow_zero, add_comm]
    have hpow_le : ∀ i : ℕ, i < k → q ^ i ≤ 3 := fun i hi ↦ by
      have hi_le : i ≤ K - 1 := by omega
      have h1 : q ^ i ≤ q ^ (K - 1) := pow_le_pow_right₀ hq_ge hi_le
      have hq_exp : q ≤ Real.exp (1 / ((K : ℝ) - 1)) := by
        simpa [q, add_comm] using Real.add_one_le_exp (1 / ((K : ℝ) - 1))
      have h2 : q ^ (K - 1) ≤ Real.exp 1 := by
        calc
          q ^ (K - 1) ≤ (Real.exp (1 / ((K : ℝ) - 1))) ^ (K - 1) :=
            pow_le_pow_left₀ (by positivity) hq_exp (K - 1)
          _ = Real.exp (((K - 1 : ℕ) : ℝ) * (1 / ((K : ℝ) - 1))) := by
              rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by
              rw [Nat.cast_sub hK, Nat.cast_one]
              field_simp [hK1_pos.ne']
      have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      exact h1.trans (h2.trans h3)
    have hsum_le : ∑ i ∈ Finset.range k, q ^ i ≤ 3 * (k : ℝ) := by
      calc
        ∑ i ∈ Finset.range k, q ^ i ≤ ∑ _ ∈ Finset.range k, (3 : ℝ) :=
            Finset.sum_le_sum fun i hi ↦ hpow_le i (Finset.mem_range.mp hi)
        _ = 3 * (k : ℝ) := by simp [mul_comm]
    have hmain := hunroll k hk_lt (htr ▸ ht)
    rw [htr] at hmain
    exact hmain.trans ((mul_le_mul_of_nonneg_left hsum_le hc_nonneg).trans_eq (by ring))

/-- Division-bound variant of `seqC_le_of_maxV` (`0 < H`, `η ≤ 2 / H`). -/
theorem seqC_le_of_maxV_of_le_two_div {P : ProblemInstance M d 𝒵} {H B σ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (h : InProblemClassAt P H B σ xStar)
    (hH : 0 < H) {K R : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 2 / H)
    {t : ℕ} (ht : t ≤ K * R) :
    seqC P K η t ≤
      3 * ((t - commRound K t : ℕ) : ℝ) * (η ^ 2 * K * maxV P K R η + η ^ 2 * σ ^ 2) :=
  h.seqC_le_of_maxV hK hη0 ((le_div_iff₀ hH).mp hη) ht

/-- **Lemma 7 (horizon maximum form)**: `maxC P K R η ≤ 3 * η ^ 2 * K ^ 2 * maxV P K R η +
3 * η ^ 2 * K * σ ^ 2` for `1 ≤ K`, `0 ≤ η`, `η * H ≤ 2`. -/
theorem maxC_le_of_maxV {P : ProblemInstance M d 𝒵} {H B σ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (h : InProblemClassAt P H B σ xStar)
    {K R : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη0 : 0 ≤ η) (hηH : η * H ≤ 2) :
    maxC P K R η ≤ 3 * η ^ 2 * K ^ 2 * maxV P K R η + 3 * η ^ 2 * K * σ ^ 2 := by
  refine maxC_le_iff.mpr fun t ht ↦ ?_
  have h1 := h.seqC_le_of_maxV hK hη0 hηH ht
  have hk : ((t - commRound K t : ℕ) : ℝ) ≤ K := by
    exact_mod_cast (sub_commRound_lt hK t).le
  have hc : 0 ≤ η ^ 2 * K * maxV P K R η + η ^ 2 * σ ^ 2 := by
    have := maxV_nonneg P K R η; positivity
  have h2 : 3 * ((t - commRound K t : ℕ) : ℝ) * (η ^ 2 * K * maxV P K R η + η ^ 2 * σ ^ 2) ≤
      3 * (K : ℝ) * (η ^ 2 * K * maxV P K R η + η ^ 2 * σ ^ 2) := by gcongr
  linarith [show 3 * (K : ℝ) * (η ^ 2 * K * maxV P K R η + η ^ 2 * σ ^ 2) =
    3 * η ^ 2 * K ^ 2 * maxV P K R η + 3 * η ^ 2 * K * σ ^ 2 by ring]

end InProblemClassAt

namespace InZetaStarTauClassAt

variable {P : ProblemInstance M d 𝒵} {H B σ ζStar τ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

/-- **Lemma 8 (stepwise form)** (`\label{lem:vmax_ub}`, `neurips_2026.tex`, lines 1325–1349):
for `h : InZetaStarTauClassAt P H B σ ζStar τ xStar`,
`seqV P K η t ≤ 2 * τ ^ 2 * seqA P K η xStar t + 2 * ζStar ^ 2`. -/
theorem seqV_le (h : InZetaStarTauClassAt P H B σ ζStar τ xStar) (K : ℕ) (η : ℝ) (t : ℕ) :
    seqV P K η t ≤ 2 * τ ^ 2 * seqA P K η xStar t + 2 * ζStar ^ 2 := by
  rcases inZetaStarTauClassAt_iff.mp h with ⟨hP, hOpt, hSec⟩
  have hζ := (hasOptHeterogeneity_iff.mp hOpt).2
  have hτ := (hasSecondOrderHeterogeneity_iff.mp hSec).2
  have : IsProbabilityMeasure (P.histLaw t) := hP.isProbabilityMeasure_histLaw t
  rw [seqV_def, seqA_def]
  have hcomm : finAvg (fun m : Fin M ↦ ∫ ω,
      ‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω)‖ ^ 2 ∂(P.histLaw t)) =
      ∫ ω, finAvg (fun m : Fin M ↦
        ‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω)‖ ^ 2)
        ∂(P.histLaw t) := by
    simp only [finAvg_def]
    rw [← integral_finsetSum Finset.univ fun m _ ↦
      hP.integrable_norm_gradF_sub_globalGrad_sq K η t m, ← integral_const_mul]
  have hL_int : Integrable (fun ω ↦ finAvg (fun m : Fin M ↦
      ‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω)‖ ^ 2))
      (P.histLaw t) := by
    simp only [finAvg_def]
    exact (integrable_finsetSum Finset.univ fun m _ ↦
      hP.integrable_norm_gradF_sub_globalGrad_sq K η t m).const_mul _
  have hR_int : Integrable (fun ω ↦
      2 * τ ^ 2 * ‖ghostIter P K η t ω - xStar‖ ^ 2 + 2 * ζStar ^ 2) (P.histLaw t) :=
    ((hP.integrable_norm_ghostIter_sub_sq K η t xStar).const_mul _).add (integrable_const _)
  rw [hcomm]
  refine (integral_mono hL_int hR_int fun ω ↦ ?_).trans_eq ?_
  · let x := ghostIter P K η t ω
    have hpt : ∀ m : Fin M, ‖P.gradF m x - P.globalGrad x‖ ^ 2 ≤
        2 * ‖(P.gradF m x - P.gradF m xStar) - (P.globalGrad x - P.globalGrad xStar)‖ ^ 2 +
          2 * ‖P.gradF m xStar‖ ^ 2 := fun m ↦ by
      have hid : P.gradF m x - P.globalGrad x =
          ((P.gradF m x - P.gradF m xStar) - (P.globalGrad x - P.globalGrad xStar)) +
            P.gradF m xStar := by
        rw [hP.globalGrad_xStar, sub_zero]; abel
      rw [hid]; exact norm_add_sq_le_two_mul_add_two_mul _ _
    have havg := finAvg_mono hpt
    rw [finAvg_add, finAvg_const_mul, finAvg_const_mul] at havg
    have h1 := hτ x xStar
    linarith [mul_le_mul_of_nonneg_left h1 (zero_le_two : (0 : ℝ) ≤ 2),
      mul_le_mul_of_nonneg_left hζ (zero_le_two : (0 : ℝ) ≤ 2)]
  · rw [integral_add ((hP.integrable_norm_ghostIter_sub_sq K η t xStar).const_mul _)
      (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]

/-- **Lemma 8** (`\label{lem:vmax_ub}`, `neurips_2026.tex`, lines 1325–1349):
`maxV P K R η ≤ 2 * τ ^ 2 * maxA P K R η xStar + 2 * ζStar ^ 2`. -/
theorem maxV_le (h : InZetaStarTauClassAt P H B σ ζStar τ xStar) (K R : ℕ) (η : ℝ) :
    maxV P K R η ≤ 2 * τ ^ 2 * maxA P K R η xStar + 2 * ζStar ^ 2 := by
  refine maxV_le_iff.mpr fun t ht ↦ ?_
  have h1 := h.seqV_le K η t
  have h2 := le_maxA (P := P) (K := K) (R := R) (η := η) (xStar := xStar) ht
  nlinarith [sq_nonneg τ]

/-- **Lemma 9** (`\label{lem:amax_ub}`, `neurips_2026.tex`, lines 1353–1382):
under `1 ≤ K`, `1 ≤ R`, `0 ≤ η`, `η * H ≤ 1 / 2`, and `12 * η ^ 3 * H * τ ^ 2 * K ^ 3 * R ≤ 1 / 2`,
`maxA P K R η xStar ≤ 2 * B ^ 2 + 6 * η ^ 2 * σ ^ 2 * (K * R : ℝ) / M + 24 * η ^ 3 * H * K ^ 3 *
R * ζStar ^ 2 + 12 * η ^ 3 * H * K ^ 2 * R * σ ^ 2`. -/
theorem maxA_le (h : InZetaStarTauClassAt P H B σ ζStar τ xStar)
    {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) {η : ℝ} (hη0 : 0 ≤ η) (hηH : η * H ≤ 1 / 2)
    (hητ : 12 * η ^ 3 * H * τ ^ 2 * (K : ℝ) ^ 3 * R ≤ 1 / 2) :
    maxA P K R η xStar ≤
      2 * B ^ 2 + 6 * η ^ 2 * σ ^ 2 * ((K : ℝ) * R) / M +
        24 * η ^ 3 * H * (K : ℝ) ^ 3 * R * ζStar ^ 2 +
        12 * η ^ 3 * H * (K : ℝ) ^ 2 * R * σ ^ 2 := by
  have hP := (inZetaStarTauClassAt_iff.mp h).1
  have hstep : ∀ t : ℕ, t ≤ K * R →
      seqA P K η xStar t ≤
        B ^ 2 + (t : ℝ) * (3 * η ^ 2 * σ ^ 2 / M + 2 * η * H * maxC P K R η) := by
    intro t ht
    induction t with
    | zero => simpa using (hP.seqA_zero K η).2
    | succ t ih =>
      have ht_le : t ≤ K * R := Nat.le_trans (Nat.le_succ t) ht
      have hrec := hP.seqA_succ_le K hη0 hηH t
      have hD0 := hP.seqD_nonneg K η t
      have hC_le : seqC P K η t ≤ maxC P K R η := le_maxC ht_le
      have iht := ih ht_le
      have hmul_D : 0 ≤ η * seqD P K η xStar t := mul_nonneg hη0 hD0
      have hmul_C : 2 * η * H * seqC P K η t ≤ 2 * η * H * maxC P K R η :=
        mul_le_mul_of_nonneg_left hC_le (by have := hP.H_nonneg; positivity)
      push_cast
      linarith
  have hmax_le : maxA P K R η xStar ≤
      B ^ 2 + ((K : ℝ) * R) * (3 * η ^ 2 * σ ^ 2 / M + 2 * η * H * maxC P K R η) := by
    refine maxA_le_iff.mpr fun t ht ↦ (hstep t ht).trans ?_
    have hC0 := maxC_nonneg P K R η
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hH0 := hP.H_nonneg
    have htr : (t : ℝ) ≤ (K : ℝ) * R := by exact_mod_cast ht
    have hc0 : 0 ≤ 3 * η ^ 2 * σ ^ 2 / M + 2 * η * H * maxC P K R η := by positivity
    nlinarith
  have hC_ub := hP.maxC_le_of_maxV (R := R) hK hη0 (by linarith)
  have hV_ub := h.maxV_le K R η
  have hcomb : maxA P K R η xStar ≤
      B ^ 2 + 12 * η ^ 3 * H * τ ^ 2 * (K : ℝ) ^ 3 * R * maxA P K R η xStar +
        3 * η ^ 2 * σ ^ 2 * ((K : ℝ) * R) / M +
        12 * η ^ 3 * H * (K : ℝ) ^ 3 * R * ζStar ^ 2 +
        6 * η ^ 3 * H * (K : ℝ) ^ 2 * R * σ ^ 2 := by
    have hH0 := hP.H_nonneg
    have hmul_V : 3 * η ^ 2 * (K : ℝ) ^ 2 * maxV P K R η ≤
        3 * η ^ 2 * (K : ℝ) ^ 2 * (2 * τ ^ 2 * maxA P K R η xStar + 2 * ζStar ^ 2) :=
      mul_le_mul_of_nonneg_left hV_ub (by positivity)
    have hmul_C : ((K : ℝ) * R) * (2 * η * H * maxC P K R η) ≤
        ((K : ℝ) * R) * (2 * η * H *
          (3 * η ^ 2 * (K : ℝ) ^ 2 * (2 * τ ^ 2 * maxA P K R η xStar + 2 * ζStar ^ 2) +
            3 * η ^ 2 * K * σ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (by positivity)
    linarith [show ((K : ℝ) * R) * (3 * η ^ 2 * σ ^ 2 / M +
        2 * η * H * (3 * η ^ 2 * (K : ℝ) ^ 2 * (2 * τ ^ 2 * maxA P K R η xStar + 2 * ζStar ^ 2) +
          3 * η ^ 2 * K * σ ^ 2)) =
      12 * η ^ 3 * H * τ ^ 2 * (K : ℝ) ^ 3 * R * maxA P K R η xStar +
        3 * η ^ 2 * σ ^ 2 * ((K : ℝ) * R) / M +
        12 * η ^ 3 * H * (K : ℝ) ^ 3 * R * ζStar ^ 2 +
        6 * η ^ 3 * H * (K : ℝ) ^ 2 * R * σ ^ 2 by ring]
  have hA0 := maxA_nonneg P K R η xStar
  have hdiv_eq : 2 * (3 * η ^ 2 * σ ^ 2 * ((K : ℝ) * R) / M) =
      6 * η ^ 2 * σ ^ 2 * ((K : ℝ) * R) / M := by ring
  linarith [mul_le_mul_of_nonneg_right hητ hA0, hdiv_eq]

/-- `rpow` step-size corollary of `maxA_le`. -/
theorem maxA_le_of_rpow (h : InZetaStarTauClassAt P H B σ ζStar τ xStar)
    (hH : 0 < H) (hτ : 0 < τ) {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / (2 * H))
    (hη2 : η ≤ (1 / (24 * H * τ ^ 2 * (K : ℝ) ^ 3 * R)) ^ (1 / 3 : ℝ)) :
    maxA P K R η xStar ≤
      2 * B ^ 2 + 6 * η ^ 2 * σ ^ 2 * ((K : ℝ) * R) / M +
        24 * η ^ 3 * H * (K : ℝ) ^ 3 * R * ζStar ^ 2 +
        12 * η ^ 3 * H * (K : ℝ) ^ 2 * R * σ ^ 2 := by
  have hηH : η * H ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_right hη1 hH.le
    rwa [show 1 / (2 * H) * H = 1 / 2 by field_simp [hH.ne']] at hm
  have hpow : η ^ 3 ≤ 1 / (24 * H * τ ^ 2 * (K : ℝ) ^ 3 * R) :=
    (le_rpow_third_iff hη0 (by positivity)).mp hη2
  have hητ : 12 * η ^ 3 * H * τ ^ 2 * (K : ℝ) ^ 3 * R ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_right hpow
      (by positivity : 0 ≤ 12 * H * τ ^ 2 * (K : ℝ) ^ 3 * R)
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
    have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
    refine (hm.trans_eq' (by ring)).trans_eq ?_
    field_simp [hH.ne', hτ.ne', hK_pos.ne', hR_pos.ne']; ring
  exact h.maxA_le hK hR hη0 hηH hητ

/-- **Lemma 10** (`\label{lem:cmax_ub}`, `neurips_2026.tex`, lines 1386–1404):
under `1 ≤ K`, `1 ≤ R`, `0 < H`, `0 < η`, `η * H ≤ 1 / 2`, and
`12 * η ^ 3 * H * τ ^ 2 * K ^ 3 * R ≤ 1 / 2`,
`maxC P K R η ≤ B ^ 2 / (η * H * K * R) + 3 * η * σ ^ 2 / (H * M) + 18 * η ^ 2 * K ^ 2 *
ζStar ^ 2 + 9 * η ^ 2 * K * σ ^ 2`. -/
theorem maxC_le_refined (h : InZetaStarTauClassAt P H B σ ζStar τ xStar)
    (hH : 0 < H) {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) {η : ℝ} (hη : 0 < η)
    (hηH : η * H ≤ 1 / 2) (hητ : 12 * η ^ 3 * H * τ ^ 2 * (K : ℝ) ^ 3 * R ≤ 1 / 2) :
    maxC P K R η ≤
      B ^ 2 / (η * H * (K : ℝ) * R) + 3 * η * σ ^ 2 / (H * M) +
        18 * η ^ 2 * (K : ℝ) ^ 2 * ζStar ^ 2 + 9 * η ^ 2 * K * σ ^ 2 := by
  have hP := (inZetaStarTauClassAt_iff.mp h).1
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hP.M_pos
  have hC1 := hP.maxC_le_of_maxV (R := R) hK hη.le (by linarith)
  have hV1 := h.maxV_le K R η
  have hA1 := h.maxA_le hK hR hη.le hηH hητ
  have hcoef : 6 * η ^ 2 * (K : ℝ) ^ 2 * τ ^ 2 ≤ 1 / (2 * η * H * K * R) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show (6 * η ^ 2 * (K : ℝ) ^ 2 * τ ^ 2) * (2 * η * H * K * R) =
      12 * η ^ 3 * H * τ ^ 2 * (K : ℝ) ^ 3 * R by ring]
  have hA0 := maxA_nonneg P K R η xStar
  have hstep1 : maxC P K R η ≤
      (1 / (2 * η * H * K * R)) * maxA P K R η xStar +
        6 * η ^ 2 * (K : ℝ) ^ 2 * ζStar ^ 2 + 3 * η ^ 2 * K * σ ^ 2 := by
    have hmul_V : 3 * η ^ 2 * (K : ℝ) ^ 2 * maxV P K R η ≤
        3 * η ^ 2 * (K : ℝ) ^ 2 * (2 * τ ^ 2 * maxA P K R η xStar + 2 * ζStar ^ 2) :=
      mul_le_mul_of_nonneg_left hV1 (by positivity)
    have hmul_A : 6 * η ^ 2 * (K : ℝ) ^ 2 * τ ^ 2 * maxA P K R η xStar ≤
        (1 / (2 * η * H * K * R)) * maxA P K R η xStar :=
      mul_le_mul_of_nonneg_right hcoef hA0
    linarith [show 3 * η ^ 2 * (K : ℝ) ^ 2 * (2 * τ ^ 2 * maxA P K R η xStar + 2 * ζStar ^ 2) =
      6 * η ^ 2 * (K : ℝ) ^ 2 * τ ^ 2 * maxA P K R η xStar +
        6 * η ^ 2 * (K : ℝ) ^ 2 * ζStar ^ 2 by ring]
  have hmul_rhs : (1 / (2 * η * H * K * R)) * maxA P K R η xStar ≤
      (1 / (2 * η * H * K * R)) * (2 * B ^ 2 + 6 * η ^ 2 * σ ^ 2 * ((K : ℝ) * R) / M +
        24 * η ^ 3 * H * (K : ℝ) ^ 3 * R * ζStar ^ 2 +
        12 * η ^ 3 * H * (K : ℝ) ^ 2 * R * σ ^ 2) :=
    mul_le_mul_of_nonneg_left hA1 (by positivity)
  have hid : (1 / (2 * η * H * K * R)) * (2 * B ^ 2 + 6 * η ^ 2 * σ ^ 2 * ((K : ℝ) * R) / M +
      24 * η ^ 3 * H * (K : ℝ) ^ 3 * R * ζStar ^ 2 +
      12 * η ^ 3 * H * (K : ℝ) ^ 2 * R * σ ^ 2) =
      B ^ 2 / (η * H * (K : ℝ) * R) + 3 * η * σ ^ 2 / (H * M) +
        12 * η ^ 2 * (K : ℝ) ^ 2 * ζStar ^ 2 + 6 * η ^ 2 * K * σ ^ 2 := by
    field_simp [hη.ne', hH.ne', hK_pos.ne', hR_pos.ne', hM_pos.ne']; ring
  linarith

/-- `rpow` step-size corollary of `maxC_le_refined`. -/
theorem maxC_le_refined_of_rpow (h : InZetaStarTauClassAt P H B σ ζStar τ xStar)
    (hH : 0 < H) (hτ : 0 < τ) {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / (2 * H))
    (hη2 : η ≤ (1 / (24 * H * τ ^ 2 * (K : ℝ) ^ 3 * R)) ^ (1 / 3 : ℝ)) :
    maxC P K R η ≤
      B ^ 2 / (η * H * (K : ℝ) * R) + 3 * η * σ ^ 2 / (H * M) +
        18 * η ^ 2 * (K : ℝ) ^ 2 * ζStar ^ 2 + 9 * η ^ 2 * K * σ ^ 2 := by
  have hηH : η * H ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_right hη1 hH.le
    rwa [show 1 / (2 * H) * H = 1 / 2 by field_simp [hH.ne']] at hm
  have hpow : η ^ 3 ≤ 1 / (24 * H * τ ^ 2 * (K : ℝ) ^ 3 * R) :=
    (le_rpow_third_iff hη.le (by positivity)).mp hη2
  have hητ : 12 * η ^ 3 * H * τ ^ 2 * (K : ℝ) ^ 3 * R ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_right hpow
      (by positivity : 0 ≤ 12 * H * τ ^ 2 * (K : ℝ) ^ 3 * R)
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
    have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
    refine (hm.trans_eq' (by ring)).trans_eq ?_
    field_simp [hH.ne', hτ.ne', hK_pos.ne', hR_pos.ne']; ring
  exact h.maxC_le_refined hH hK hR hη hηH hητ

end InZetaStarTauClassAt

end ConsensusBounds

/-! ### 2. Tuned Stepsize, Consensus-Error Convergence Rate (Theorems 1 & 6), and Remark 3 -/

section ConsensusRate

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- Tuned step-size `\eta = \min\{\frac{1}{2H}, \sqrt[3]{\frac{1}{24 H \tau^2 K^3 R}},
\sqrt{\frac{B^2 M}{3 \sigma^2 K R}}, \sqrt[3]{\frac{B^2}{12 H \zeta_\star^2 K^3 R}},
\sqrt[3]{\frac{B^2}{6 H \sigma^2 K^2 R}}\}` for Theorem 6, guarded against zero denominators. -/
def consensusStepsize (H B σ ζStar τ : ℝ) (M K R : ℕ) : ℝ :=
  if 0 < H then
    let t1 := 1 / (2 * H)
    let t2 := if 0 < τ ∧ 0 < K ∧ 0 < R then
      min t1 ((1 / (24 * H * τ ^ 2 * (K : ℝ) ^ 3 * R)) ^ (1 / 3 : ℝ)) else t1
    let t3 := if 0 < σ ∧ 0 < K ∧ 0 < R then
      min t2 (Real.sqrt (B ^ 2 * M / (3 * σ ^ 2 * (K : ℝ) * R))) else t2
    let t4 := if 0 < ζStar ∧ 0 < K ∧ 0 < R then
      min t3 ((B ^ 2 / (12 * H * ζStar ^ 2 * (K : ℝ) ^ 3 * R)) ^ (1 / 3 : ℝ)) else t3
    if 0 < σ ∧ 0 < K ∧ 0 < R then
      min t4 ((B ^ 2 / (6 * H * σ ^ 2 * (K : ℝ) ^ 2 * R)) ^ (1 / 3 : ℝ)) else t4
  else 0

/-- Definitional formula for `consensusStepsize`. -/
theorem consensusStepsize_def (H B σ ζStar τ : ℝ) (M K R : ℕ) :
    consensusStepsize H B σ ζStar τ M K R =
      if 0 < H then
        let t1 := 1 / (2 * H)
        let t2 := if 0 < τ ∧ 0 < K ∧ 0 < R then
          min t1 ((1 / (24 * H * τ ^ 2 * (K : ℝ) ^ 3 * R)) ^ (1 / 3 : ℝ)) else t1
        let t3 := if 0 < σ ∧ 0 < K ∧ 0 < R then
          min t2 (Real.sqrt (B ^ 2 * M / (3 * σ ^ 2 * (K : ℝ) * R))) else t2
        let t4 := if 0 < ζStar ∧ 0 < K ∧ 0 < R then
          min t3 ((B ^ 2 / (12 * H * ζStar ^ 2 * (K : ℝ) ^ 3 * R)) ^ (1 / 3 : ℝ)) else t3
        if 0 < σ ∧ 0 < K ∧ 0 < R then
          min t4 ((B ^ 2 / (6 * H * σ ^ 2 * (K : ℝ) ^ 2 * R)) ^ (1 / 3 : ℝ)) else t4
      else 0 := by rfl

/-- In the generic positive regime (`0 < H`, `0 < τ`, `0 < σ`, `0 < ζStar`, `0 < K`, `0 < R`,
with arbitrary `0 ≤ B` and `M : ℕ`), `consensusStepsize` equals the literal 5-term minimum from
Theorem 6 (`neurips_2026.tex`, line 1675). -/
@[simp]
theorem consensusStepsize_of_pos {H B σ ζStar τ : ℝ} {M K R : ℕ}
    (hH : 0 < H) (hτ : 0 < τ) (hσ : 0 < σ) (hζ : 0 < ζStar)
    (hK : 0 < K) (hR : 0 < R) :
    consensusStepsize H B σ ζStar τ M K R =
      min (1 / (2 * H)) (min ((1 / (24 * H * τ ^ 2 * (K : ℝ) ^ 3 * R)) ^ (1 / 3 : ℝ))
        (min (Real.sqrt (B ^ 2 * M / (3 * σ ^ 2 * (K : ℝ) * R)))
          (min ((B ^ 2 / (12 * H * ζStar ^ 2 * (K : ℝ) ^ 3 * R)) ^ (1 / 3 : ℝ))
            ((B ^ 2 / (6 * H * σ ^ 2 * (K : ℝ) ^ 2 * R)) ^ (1 / 3 : ℝ))))) := by
  simp [consensusStepsize_def, hH, hτ, hσ, hζ, hK, hR, min_assoc]

private theorem rpow_two_thirds_pow_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
  rw [← Real.rpow_natCast (x ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hx]
  norm_num

private theorem ite_min_nonneg {a b : ℝ} (p : Prop) [Decidable p] (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (if p then min a b else a) := by
  split_ifs
  · exact le_min ha hb
  · exact ha

private theorem ite_min_pos {a b : ℝ} (p : Prop) [Decidable p] (ha : 0 < a) (hb : p → 0 < b) :
    0 < (if p then min a b else a) := by
  split_ifs with hp
  · exact lt_min ha (hb hp)
  · exact ha

private theorem consensusStepsize_nonneg (H B σ ζStar τ : ℝ) (M K R : ℕ) :
    0 ≤ consensusStepsize H B σ ζStar τ M K R := by
  rw [consensusStepsize_def]
  by_cases hH : 0 < H
  · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc hH).elim)]
    refine ite_min_nonneg _ (ite_min_nonneg _ (ite_min_nonneg _ (ite_min_nonneg _
      (by positivity) (Real.rpow_nonneg (by positivity) _)) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg (by positivity) _)
  · rw [ite_eq_right_iff.mpr (fun hc ↦ (hH hc).elim)]

private theorem consensusStepsize_pos {H B σ ζStar τ : ℝ} {M K R : ℕ}
    (hH : 0 < H) (hB : 0 < B) (hM : 0 < M) (hK : 0 < K) (hR : 0 < R) :
    0 < consensusStepsize H B σ ζStar τ M K R := by
  rw [consensusStepsize_def, ite_eq_left_iff.mpr (fun hc ↦ (hc hH).elim)]
  refine ite_min_pos _ (ite_min_pos _ (ite_min_pos _ (ite_min_pos _ (by positivity)
    fun h ↦ Real.rpow_pos_of_pos (by have := h.1; positivity) _)
    fun h ↦ Real.sqrt_pos.mpr (by have := h.1; positivity))
    fun h ↦ Real.rpow_pos_of_pos (by have := h.1; positivity) _)
    fun h ↦ Real.rpow_pos_of_pos (by have := h.1; positivity) _

namespace InZetaStarTauClassAt

variable {P : ProblemInstance M d 𝒵} {H B σ ζStar τ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

/-- **Theorem 6** (`\label{thm:lsgd_consensus}`, `neurips_2026.tex`, lines 1672–1735):
for any `h : InZetaStarTauClassAt P H B σ ζStar τ xStar`, `1 ≤ K`, and `1 ≤ R`, Local SGD with
`consensusStepsize H B σ ζStar τ M K R` satisfies
`\mathbb{E}[F(\hat{x}^{\mathrm{Local\text{-}SGD}}) - F(x^\star)] ≤
  18 * (H * B^2 / (KR) + (H τ^2)^{1/3} B^2 / R^{2/3} + σ B / √(MKR) +
    (H ζ_⋆^2 B^4)^{1/3} / R^{2/3} + (H σ^2 B^4)^{1/3} / (K^{1/3} R^{2/3}))`. -/
theorem localSGD_consensus_rate (h : InZetaStarTauClassAt P H B σ ζStar τ xStar)
    {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    ∫ ω, (P.globalObj (localSGDOutput P K R (consensusStepsize H B σ ζStar τ M K R) ω) -
        P.globalObj xStar) ∂(P.histLaw (K * R)) ≤
      18 * (H * B ^ 2 / ((K : ℝ) * R) +
        (H * τ ^ 2) ^ (1 / 3 : ℝ) * B ^ 2 / (R : ℝ) ^ (2 / 3 : ℝ) +
        σ * B / Real.sqrt ((M : ℝ) * K * R) +
        (H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / (R : ℝ) ^ (2 / 3 : ℝ) +
        (H * σ ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) /
          ((K : ℝ) ^ (1 / 3 : ℝ) * (R : ℝ) ^ (2 / 3 : ℝ))) := by
  rcases inZetaStarTauClassAt_iff.mp h with ⟨hP, hOpt, hSec⟩
  have hζ0 : 0 ≤ ζStar := (hasOptHeterogeneity_iff.mp hOpt).1
  have hτ0 : 0 ≤ τ := (hasSecondOrderHeterogeneity_iff.mp hSec).1
  have hH0 := hP.H_nonneg
  have hB0 := hP.B_nonneg
  have hσ0 := hP.sigma_nonneg
  have hM_pos : 0 < M := hP.M_pos
  have hrhs_nonneg : 0 ≤ 18 * (H * B ^ 2 / ((K : ℝ) * R) +
      (H * τ ^ 2) ^ (1 / 3 : ℝ) * B ^ 2 / (R : ℝ) ^ (2 / 3 : ℝ) +
      σ * B / Real.sqrt ((M : ℝ) * K * R) +
      (H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / (R : ℝ) ^ (2 / 3 : ℝ) +
      (H * σ ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) /
        ((K : ℝ) ^ (1 / 3 : ℝ) * (R : ℝ) ^ (2 / 3 : ℝ))) := by positivity
  rcases eq_or_lt_of_le hH0 with hH_eq | hH_pos
  · have hzero : (fun ω ↦ P.globalObj (localSGDOutput P K R
        (consensusStepsize H B σ ζStar τ M K R) ω) - P.globalObj xStar) = fun _ ↦ 0 := by
      ext ω; rw [hP.globalObj_eq_xStar_of_H_eq_zero hH_eq.symm, sub_self]
    rw [hzero, integral_zero]; exact hrhs_nonneg
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
  have hMR_pos : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hKR_nat : 0 < K * R := Nat.mul_pos hK hR
  have htelescope : ∀ {η : ℝ}, 0 < η → η * H ≤ 1 / 2 →
      12 * η ^ 3 * H * τ ^ 2 * (K : ℝ) ^ 3 * R ≤ 1 / 2 →
      ∫ ω, (P.globalObj (localSGDOutput P K R η ω) - P.globalObj xStar) ∂(P.histLaw (K * R)) ≤
        3 * B ^ 2 / (η * K * R) + 9 * η * σ ^ 2 / M +
          36 * η ^ 2 * H * (K : ℝ) ^ 2 * ζStar ^ 2 + 18 * η ^ 2 * H * K * σ ^ 2 := by
    intro η hη hηH hητ
    have hj := hP.integral_globalObj_localSGDOutput_sub_le hKR_nat η
    have hsum : ∑ t ∈ Finset.range (K * R), seqD P K η xStar t ≤
        (seqA P K η xStar 0 - seqA P K η xStar (K * R)) / η +
          (K * R : ℝ) * (3 * η * σ ^ 2 / M + 2 * H * maxC P K R η) := by
      calc
        ∑ t ∈ Finset.range (K * R), seqD P K η xStar t
          ≤ ∑ t ∈ Finset.range (K * R),
              ((seqA P K η xStar t - seqA P K η xStar (t + 1)) / η +
                (3 * η * σ ^ 2 / M + 2 * H * maxC P K R η)) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have ht_le : t ≤ K * R := (Finset.mem_range.mp ht).le
            have hrec := hP.lemma7_woodworth K hη hηH t
            have hC_le := mul_le_mul_of_nonneg_left (le_maxC (P := P) (η := η) ht_le)
              (by positivity : 0 ≤ 2 * H)
            linarith
        _ = (seqA P K η xStar 0 - seqA P K η xStar (K * R)) / η +
              (K * R : ℝ) * (3 * η * σ ^ 2 / M + 2 * H * maxC P K R η) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_range_sub' _ (K * R),
              Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
    have ha0 := (hP.seqA_zero K η).2
    have haT := seqA_nonneg P K η xStar (K * R)
    have hC_ub := h.maxC_le_refined hH_pos hK hR hη hηH hητ
    have havg_le : ((K * R : ℝ)⁻¹) * ∑ t ∈ Finset.range (K * R), seqD P K η xStar t ≤
        B ^ 2 / (η * (K : ℝ) * R) + 3 * η * σ ^ 2 / M + 2 * H * maxC P K R η := by
      have h1 : (seqA P K η xStar 0 - seqA P K η xStar (K * R)) / η ≤ B ^ 2 / η := by
        gcongr; linarith
      have h2 := mul_le_mul_of_nonneg_left (hsum.trans (add_le_add h1 le_rfl))
        (by positivity : 0 ≤ (K * R : ℝ)⁻¹)
      refine h2.trans_eq ?_
      field_simp [hK_pos.ne', hR_pos.ne', hη.ne']; ring
    have hC_mul : 2 * H * maxC P K R η ≤
        2 * B ^ 2 / (η * (K : ℝ) * R) + 6 * η * σ ^ 2 / M +
          36 * η ^ 2 * H * (K : ℝ) ^ 2 * ζStar ^ 2 + 18 * η ^ 2 * H * K * σ ^ 2 := by
      have h2H := mul_le_mul_of_nonneg_left hC_ub (by positivity : 0 ≤ 2 * H)
      refine h2H.trans_eq ?_
      field_simp [hH_pos.ne', hη.ne', hK_pos.ne', hR_pos.ne', hMR_pos.ne']; ring
    have hdiv1 : B ^ 2 / (η * (K : ℝ) * R) + 2 * B ^ 2 / (η * (K : ℝ) * R) =
        3 * B ^ 2 / (η * (K : ℝ) * R) := by ring
    have hdiv2 : 3 * η * σ ^ 2 / M + 6 * η * σ ^ 2 / M = 9 * η * σ ^ 2 / M := by ring
    linarith [hdiv1, hdiv2]
  set η := consensusStepsize H B σ ζStar τ M K R
  set c1 : ℝ := 1 / (2 * H)
  set c2 : ℝ := (1 / (24 * H * τ ^ 2 * (K : ℝ) ^ 3 * R)) ^ (1 / 3 : ℝ)
  set c3 : ℝ := Real.sqrt (B ^ 2 * M / (3 * σ ^ 2 * (K : ℝ) * R))
  set c4 : ℝ := (B ^ 2 / (12 * H * ζStar ^ 2 * (K : ℝ) ^ 3 * R)) ^ (1 / 3 : ℝ)
  set c5 : ℝ := (B ^ 2 / (6 * H * σ ^ 2 * (K : ℝ) ^ 2 * R)) ^ (1 / 3 : ℝ)
  set t2 : ℝ := if 0 < τ ∧ 0 < K ∧ 0 < R then min c1 c2 else c1
  set t3 : ℝ := if 0 < σ ∧ 0 < K ∧ 0 < R then min t2 c3 else t2
  set t4 : ℝ := if 0 < ζStar ∧ 0 < K ∧ 0 < R then min t3 c4 else t3
  have hη_eq : η = if 0 < σ ∧ 0 < K ∧ 0 < R then min t4 c5 else t4 := by
    dsimp only [η]; rw [consensusStepsize_def, ite_eq_left_iff.mpr (fun hc ↦ (hc hH_pos).elim)]
  have ht2_le : t2 ≤ c1 := by
    dsimp only [t2]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have ht3_le : t3 ≤ t2 := by
    dsimp only [t3]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have ht4_le : t4 ≤ t3 := by
    dsimp only [t4]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hη_le_t4 : η ≤ t4 := by
    rw [hη_eq]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hη_le1 : η ≤ c1 := hη_le_t4.trans (ht4_le.trans (ht3_le.trans ht2_le))
  have hη_le2 : 0 < τ → η ≤ c2 := fun hτ ↦ by
    have ht2_c2 : t2 ≤ c2 := by
      dsimp only [t2]
      rw [ite_eq_left_iff.mpr (fun hc ↦ (hc ⟨hτ, hK, hR⟩).elim)]
      exact min_le_right _ _
    exact hη_le_t4.trans (ht4_le.trans (ht3_le.trans ht2_c2))
  have hη_le3 : 0 < σ → η ≤ c3 := fun hσ ↦ by
    have ht3_c3 : t3 ≤ c3 := by
      dsimp only [t3]
      rw [ite_eq_left_iff.mpr (fun hc ↦ (hc ⟨hσ, hK, hR⟩).elim)]
      exact min_le_right _ _
    exact hη_le_t4.trans (ht4_le.trans ht3_c3)
  have hη_le4 : 0 < ζStar → η ≤ c4 := fun hζ ↦ by
    have ht4_c4 : t4 ≤ c4 := by
      dsimp only [t4]
      rw [ite_eq_left_iff.mpr (fun hc ↦ (hc ⟨hζ, hK, hR⟩).elim)]
      exact min_le_right _ _
    exact hη_le_t4.trans ht4_c4
  have hη_le5 : 0 < σ → η ≤ c5 := fun hσ ↦ by
    rw [hη_eq, ite_eq_left_iff.mpr (fun hc ↦ (hc ⟨hσ, hK, hR⟩).elim)]
    exact min_le_right _ _
  have hη_cases : η = c1 ∨ (0 < τ ∧ η = c2) ∨ (0 < σ ∧ η = c3) ∨
      (0 < ζStar ∧ η = c4) ∨ (0 < σ ∧ η = c5) := by
    have h2 : t2 = c1 ∨ (0 < τ ∧ t2 = c2) := by
      dsimp only [t2]; split_ifs with hc
      · rcases min_cases c1 c2 with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Or.inl hm
        · exact Or.inr ⟨hc.1, hm⟩
      · exact Or.inl rfl
    have h3 : t3 = t2 ∨ (0 < σ ∧ t3 = c3) := by
      dsimp only [t3]; split_ifs with hc
      · rcases min_cases t2 c3 with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Or.inl hm
        · exact Or.inr ⟨hc.1, hm⟩
      · exact Or.inl rfl
    have h4 : t4 = t3 ∨ (0 < ζStar ∧ t4 = c4) := by
      dsimp only [t4]; split_ifs with hc
      · rcases min_cases t3 c4 with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Or.inl hm
        · exact Or.inr ⟨hc.1, hm⟩
      · exact Or.inl rfl
    have h5 : η = t4 ∨ (0 < σ ∧ η = c5) := by
      rw [hη_eq]; split_ifs with hc
      · rcases min_cases t4 c5 with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Or.inl hm
        · exact Or.inr ⟨hc.1, hm⟩
      · exact Or.inl rfl
    rcases h5 with h5a | h5b
    · rw [h5a]
      rcases h4 with h4a | h4b
      · rw [h4a]
        rcases h3 with h3a | h3b
        · rw [h3a]
          rcases h2 with h2a | h2b
          · exact Or.inl h2a
          · exact Or.inr (Or.inl h2b)
        · exact Or.inr (Or.inr (Or.inl h3b))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4b)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5b)))
  have hη_nonneg : 0 ≤ η := consensusStepsize_nonneg H B σ ζStar τ M K R
  have hηH : η * H ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_right hη_le1 hH_pos.le
    rwa [show c1 * H = 1 / 2 by dsimp only [c1]; field_simp [hH_pos.ne']] at hm
  have hητ : 12 * η ^ 3 * H * τ ^ 2 * (K : ℝ) ^ 3 * R ≤ 1 / 2 := by
    rcases eq_or_lt_of_le hτ0 with hτ_eq | hτ_pos
    · rw [← hτ_eq]; simp
    · have hpow : η ^ 3 ≤ 1 / (24 * H * τ ^ 2 * (K : ℝ) ^ 3 * R) :=
        (le_rpow_third_iff hη_nonneg (by positivity)).mp (hη_le2 hτ_pos)
      have hm := mul_le_mul_of_nonneg_right hpow
        (by positivity : 0 ≤ 12 * H * τ ^ 2 * (K : ℝ) ^ 3 * R)
      refine (hm.trans_eq' (by ring)).trans_eq ?_
      field_simp [hH_pos.ne', hτ_pos.ne', hK_pos.ne', hR_pos.ne']; ring
  rcases eq_or_lt_of_le hB0 with hB_eq | hB_pos
  · have hxStar0 : xStar = 0 := norm_le_zero_iff.mp (hB_eq ▸ hP.norm_xStar_le)
    by_cases hη0 : η = 0
    · have hint0 : ∫ ω, (P.globalObj (localSGDOutput P K R η ω) - P.globalObj xStar)
          ∂(P.histLaw (K * R)) = 0 := by rw [hη0]; simp [hxStar0]
      exact hint0 ▸ hrhs_nonneg
    · have hη_pos : 0 < η := lt_of_le_of_ne hη_nonneg (Ne.symm hη0)
      have hσ_eq : σ = 0 := by
        by_contra hne
        have hσ_pos : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm hne)
        have hle := hη_le3 hσ_pos
        dsimp only [c3] at hle
        rw [← hB_eq] at hle
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
          Real.sqrt_zero] at hle
        linarith
      have hζ_eq : ζStar = 0 := by
        by_contra hne
        have hζ_pos : 0 < ζStar := lt_of_le_of_ne hζ0 (Ne.symm hne)
        have hle := hη_le4 hζ_pos
        dsimp only [c4] at hle
        rw [← hB_eq] at hle
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          one_div, inv_eq_zero, OfNat.ofNat_ne_zero, Real.zero_rpow] at hle
        linarith
      have hrate := htelescope hη_pos hηH hητ
      rw [← hB_eq, hσ_eq, hζ_eq] at hrate
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
        add_zero] at hrate
      exact hrate.trans hrhs_nonneg
  · have hη_pos : 0 < η := consensusStepsize_pos hH_pos hB_pos hM_pos hK hR
    have hrate := htelescope hη_pos hηH hητ
    set T1 : ℝ := H * B ^ 2 / ((K : ℝ) * R)
    set T2 : ℝ := (H * τ ^ 2) ^ (1 / 3 : ℝ) * B ^ 2 / (R : ℝ) ^ (2 / 3 : ℝ)
    set T3 : ℝ := σ * B / Real.sqrt ((M : ℝ) * K * R)
    set T4 : ℝ := (H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / (R : ℝ) ^ (2 / 3 : ℝ)
    set T5 : ℝ := (H * σ ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) /
      ((K : ℝ) ^ (1 / 3 : ℝ) * (R : ℝ) ^ (2 / 3 : ℝ))
    have hT1 : 0 ≤ T1 := by dsimp only [T1]; positivity
    have hT2 : 0 ≤ T2 := by dsimp only [T2]; positivity
    have hT3 : 0 ≤ T3 := by dsimp only [T3]; positivity
    have hT4 : 0 ≤ T4 := by dsimp only [T4]; positivity
    have hT5 : 0 ≤ T5 := by dsimp only [T5]; positivity
    have hterm_sig : 9 * η * σ ^ 2 / M ≤ 6 * T3 := by
      rcases eq_or_lt_of_le hσ0 with hσ_eq | hσ_pos
      · have h0 : 9 * η * σ ^ 2 / M = 0 := by rw [← hσ_eq]; ring
        rw [h0]; exact mul_nonneg (by norm_num) hT3
      · have hle := hη_le3 hσ_pos
        have hsq : η ^ 2 ≤ B ^ 2 * M / (3 * σ ^ 2 * (K : ℝ) * R) := by
          have h1 := pow_le_pow_left₀ hη_nonneg hle 2
          rwa [show c3 ^ 2 = B ^ 2 * M / (3 * σ ^ 2 * (K : ℝ) * R) by
            dsimp only [c3]; exact Real.sq_sqrt (by positivity)] at h1
        have hsq_lhs : (9 * η * σ ^ 2 / M) ^ 2 ≤ (6 * T3) ^ 2 := by
          have hmul : (9 * η * σ ^ 2 / M) ^ 2 = 81 * σ ^ 4 / M ^ 2 * η ^ 2 := by ring
          rw [hmul]
          have hle2 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 81 * σ ^ 4 / M ^ 2)
          have hsq3 : Real.sqrt ((M : ℝ) * K * R) ^ 2 = (M : ℝ) * K * R :=
            Real.sq_sqrt (by positivity)
          refine hle2.trans ?_
          have hid1 : 81 * σ ^ 4 / (M : ℝ) ^ 2 * (B ^ 2 * M / (3 * σ ^ 2 * K * R)) =
              27 * σ ^ 2 * B ^ 2 / ((M : ℝ) * K * R) := by
            field_simp [hMR_pos.ne', hσ_pos.ne', hK_pos.ne', hR_pos.ne']; ring
          have hid2 : (6 * T3) ^ 2 = 36 * σ ^ 2 * B ^ 2 / ((M : ℝ) * K * R) := by
            dsimp only [T3]; rw [mul_pow, div_pow, mul_pow, hsq3]; ring
          rw [hid1, hid2]
          gcongr; norm_num
        exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_lhs
    have hterm_zeta : 36 * η ^ 2 * H * (K : ℝ) ^ 2 * ζStar ^ 2 ≤ 9 * T4 := by
      rcases eq_or_lt_of_le hζ0 with hζ_eq | hζ_pos
      · have h0 : 36 * η ^ 2 * H * (K : ℝ) ^ 2 * ζStar ^ 2 = 0 := by rw [← hζ_eq]; ring
        rw [h0]; exact mul_nonneg (by norm_num) hT4
      · have hpow : η ^ 3 ≤ B ^ 2 / (12 * H * ζStar ^ 2 * (K : ℝ) ^ 3 * R) :=
          (le_rpow_third_iff hη_nonneg (by positivity)).mp (hη_le4 hζ_pos)
        have hcube : (36 * η ^ 2 * H * (K : ℝ) ^ 2 * ζStar ^ 2) ^ 3 ≤ (9 * T4) ^ 3 := by
          have hmul1 : (36 * η ^ 2 * H * (K : ℝ) ^ 2 * ζStar ^ 2) ^ 3 =
              46656 * H ^ 3 * (K : ℝ) ^ 6 * ζStar ^ 6 * (η ^ 3) ^ 2 := by ring
          have hpow2 : (η ^ 3) ^ 2 ≤ (B ^ 2 / (12 * H * ζStar ^ 2 * (K : ℝ) ^ 3 * R)) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg hη_nonneg 3) hpow 2
          rw [hmul1]
          have hle2 := mul_le_mul_of_nonneg_left hpow2
            (by positivity : 0 ≤ 46656 * H ^ 3 * (K : ℝ) ^ 6 * ζStar ^ 6)
          have hid1 : 46656 * H ^ 3 * (K : ℝ) ^ 6 * ζStar ^ 6 *
              (B ^ 2 / (12 * H * ζStar ^ 2 * (K : ℝ) ^ 3 * R)) ^ 2 =
              324 * (H * ζStar ^ 2 * B ^ 4) / (R : ℝ) ^ 2 := by
            field_simp [hH_pos.ne', hζ_pos.ne', hK_pos.ne', hR_pos.ne']; ring
          have hid2 : (9 * T4) ^ 3 = 729 * (H * ζStar ^ 2 * B ^ 4) / (R : ℝ) ^ 2 := by
            dsimp only [T4]
            rw [mul_pow, div_pow, rpow_third_pow_three (by positivity),
              rpow_two_thirds_pow_three hR_pos.le]
            ring
          rw [hid1] at hle2
          rw [hid2]
          exact hle2.trans (by gcongr; norm_num)
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube
    have hterm_sig2 : 18 * η ^ 2 * H * K * σ ^ 2 ≤ 6 * T5 := by
      rcases eq_or_lt_of_le hσ0 with hσ_eq | hσ_pos
      · have h0 : 18 * η ^ 2 * H * K * σ ^ 2 = 0 := by rw [← hσ_eq]; ring
        rw [h0]; exact mul_nonneg (by norm_num) hT5
      · have hpow : η ^ 3 ≤ B ^ 2 / (6 * H * σ ^ 2 * (K : ℝ) ^ 2 * R) :=
          (le_rpow_third_iff hη_nonneg (by positivity)).mp (hη_le5 hσ_pos)
        have hcube : (18 * η ^ 2 * H * K * σ ^ 2) ^ 3 ≤ (6 * T5) ^ 3 := by
          have hmul1 : (18 * η ^ 2 * H * K * σ ^ 2) ^ 3 =
              5832 * H ^ 3 * (K : ℝ) ^ 3 * σ ^ 6 * (η ^ 3) ^ 2 := by ring
          have hpow2 : (η ^ 3) ^ 2 ≤ (B ^ 2 / (6 * H * σ ^ 2 * (K : ℝ) ^ 2 * R)) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg hη_nonneg 3) hpow 2
          rw [hmul1]
          have hle2 := mul_le_mul_of_nonneg_left hpow2
            (by positivity : 0 ≤ 5832 * H ^ 3 * (K : ℝ) ^ 3 * σ ^ 6)
          have hid1 : 5832 * H ^ 3 * (K : ℝ) ^ 3 * σ ^ 6 *
              (B ^ 2 / (6 * H * σ ^ 2 * (K : ℝ) ^ 2 * R)) ^ 2 =
              162 * (H * σ ^ 2 * B ^ 4) / ((K : ℝ) * R ^ 2) := by
            field_simp [hH_pos.ne', hσ_pos.ne', hK_pos.ne', hR_pos.ne']; ring
          have hid2 : (6 * T5) ^ 3 = 216 * (H * σ ^ 2 * B ^ 4) / ((K : ℝ) * R ^ 2) := by
            dsimp only [T5]
            rw [mul_pow, div_pow, mul_pow, rpow_third_pow_three (by positivity),
              rpow_third_pow_three hK_pos.le, rpow_two_thirds_pow_three hR_pos.le]
            ring
          rw [hid1] at hle2
          rw [hid2]
          exact hle2.trans (by gcongr; norm_num)
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube
    have hterm_B : 3 * B ^ 2 / (η * K * R) ≤ 6 * T1 + 9 * T2 + 6 * T3 + 9 * T4 + 6 * T5 := by
      rcases hη_cases with h1 | ⟨hτ_pos, h2⟩ | ⟨hσ_pos, h3⟩ | ⟨hζ_pos, h4⟩ | ⟨hσ_pos, h5⟩
      · have heq : 3 * B ^ 2 / (η * K * R) = 6 * T1 := by
          rw [h1]; dsimp only [c1, T1]; field_simp [hH_pos.ne', hK_pos.ne', hR_pos.ne']; ring
        linarith
      · have hcube : (3 * B ^ 2 / (η * K * R)) ^ 3 ≤ (9 * T2) ^ 3 := by
          have hL : (3 * B ^ 2 / (η * K * R)) ^ 3 = 648 * (H * τ ^ 2) * B ^ 6 / R ^ 2 := by
            rw [h2]; dsimp only [c2]
            rw [div_pow, mul_pow, mul_pow, mul_pow, rpow_third_pow_three (by positivity)]
            field_simp [hH_pos.ne', hτ_pos.ne', hK_pos.ne', hR_pos.ne']; ring
          have hR_eq : (9 * T2) ^ 3 = 729 * (H * τ ^ 2) * B ^ 6 / R ^ 2 := by
            dsimp only [T2]
            rw [mul_pow, div_pow, mul_pow, rpow_third_pow_three (by positivity),
              rpow_two_thirds_pow_three hR_pos.le]
            ring
          rw [hL, hR_eq]; gcongr; norm_num
        have hle := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube
        linarith
      · have hsq : (3 * B ^ 2 / (η * K * R)) ^ 2 ≤ (6 * T3) ^ 2 := by
          have hL : (3 * B ^ 2 / (η * K * R)) ^ 2 = 27 * σ ^ 2 * B ^ 2 / ((M : ℝ) * K * R) := by
            rw [h3]; dsimp only [c3]
            rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            field_simp [hB_pos.ne', hMR_pos.ne', hσ_pos.ne', hK_pos.ne', hR_pos.ne']; ring
          have hR_eq : (6 * T3) ^ 2 = 36 * σ ^ 2 * B ^ 2 / ((M : ℝ) * K * R) := by
            dsimp only [T3]
            rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
            ring
          rw [hL, hR_eq]; gcongr; norm_num
        have hle := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
        linarith
      · have hcube : (3 * B ^ 2 / (η * K * R)) ^ 3 ≤ (9 * T4) ^ 3 := by
          have hL : (3 * B ^ 2 / (η * K * R)) ^ 3 =
              324 * (H * ζStar ^ 2 * B ^ 4) / R ^ 2 := by
            rw [h4]; dsimp only [c4]
            rw [div_pow, mul_pow, mul_pow, mul_pow, rpow_third_pow_three (by positivity)]
            field_simp [hB_pos.ne', hH_pos.ne', hζ_pos.ne', hK_pos.ne', hR_pos.ne']; ring
          have hR_eq : (9 * T4) ^ 3 = 729 * (H * ζStar ^ 2 * B ^ 4) / R ^ 2 := by
            dsimp only [T4]
            rw [mul_pow, div_pow, rpow_third_pow_three (by positivity),
              rpow_two_thirds_pow_three hR_pos.le]
            ring
          rw [hL, hR_eq]; gcongr; norm_num
        have hle := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube
        linarith
      · have hcube : (3 * B ^ 2 / (η * K * R)) ^ 3 ≤ (6 * T5) ^ 3 := by
          have hL : (3 * B ^ 2 / (η * K * R)) ^ 3 =
              162 * (H * σ ^ 2 * B ^ 4) / ((K : ℝ) * R ^ 2) := by
            rw [h5]; dsimp only [c5]
            rw [div_pow, mul_pow, mul_pow, mul_pow, rpow_third_pow_three (by positivity)]
            field_simp [hB_pos.ne', hH_pos.ne', hσ_pos.ne', hK_pos.ne', hR_pos.ne']; ring
          have hR_eq : (6 * T5) ^ 3 = 216 * (H * σ ^ 2 * B ^ 4) / ((K : ℝ) * R ^ 2) := by
            dsimp only [T5]
            rw [mul_pow, div_pow, mul_pow, rpow_third_pow_three (by positivity),
              rpow_third_pow_three hK_pos.le, rpow_two_thirds_pow_three hR_pos.le]
            ring
          rw [hL, hR_eq]; gcongr; norm_num
        have hle := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube
        linarith
    linarith

end InZetaStarTauClassAt

/-- **Theorem 1** (`\label{thm:lsgd_consensus_informal}`, `neurips_2026.tex`, lines 732–737):
existential `\mathcal{P}^{H, B, \sigma}_{\zeta_\star, \tau}` form of Theorem 6. -/
theorem InZetaStarTauClass.localSGD_consensus_rate {P : ProblemInstance M d 𝒵}
    {H B σ ζStar τ : ℝ} (h : InZetaStarTauClass P H B σ ζStar τ)
    {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    ∃ xStar : EuclideanSpace ℝ (Fin d), IsMinOn P.globalObj univ xStar ∧ ‖xStar‖ ≤ B ∧
      ∫ ω, (P.globalObj (localSGDOutput P K R (consensusStepsize H B σ ζStar τ M K R) ω) -
          P.globalObj xStar) ∂(P.histLaw (K * R)) ≤
        18 * (H * B ^ 2 / ((K : ℝ) * R) +
          (H * τ ^ 2) ^ (1 / 3 : ℝ) * B ^ 2 / (R : ℝ) ^ (2 / 3 : ℝ) +
          σ * B / Real.sqrt ((M : ℝ) * K * R) +
          (H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / (R : ℝ) ^ (2 / 3 : ℝ) +
          (H * σ ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) /
            ((K : ℝ) ^ (1 / 3 : ℝ) * (R : ℝ) ^ (2 / 3 : ℝ))) := by
  rw [inZetaStarTauClass_iff] at h
  rcases h with ⟨xStar, hx⟩
  have hP := (inZetaStarTauClassAt_iff.mp hx).1
  exact ⟨xStar, hP.isMinOn, hP.norm_xStar_le, hx.localSGD_consensus_rate hK hR⟩

/-- **Remark 3** ("Beating Mini-batch SGD", `neurips_2026.tex`, lines 740–752):
whenever `1 ≤ K`, `1 ≤ R`, `0 ≤ τ ≤ H / √R`, `0 ≤ ζStar ≤ H * B / √R`, and
`0 ≤ σ ≤ H * B * √(K / R)`, each of the four non-trivial consensus-rate terms is bounded by
`H * B ^ 2 / R + σ * B / Real.sqrt ((M : ℝ) * K * R)`. -/
theorem consensus_rate_le_minibatch_of_regime {H B σ ζStar τ : ℝ} {M K R : ℕ}
    (hK : 1 ≤ K) (hR : 1 ≤ R) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ H / Real.sqrt R)
    (hζ0 : 0 ≤ ζStar) (hζ : ζStar ≤ H * B / Real.sqrt R)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ H * B * Real.sqrt ((K : ℝ) / R)) :
    H * B ^ 2 / ((K : ℝ) * R) ≤
        H * B ^ 2 / R + σ * B / Real.sqrt ((M : ℝ) * K * R) ∧
      (H * τ ^ 2) ^ (1 / 3 : ℝ) * B ^ 2 / (R : ℝ) ^ (2 / 3 : ℝ) ≤
        H * B ^ 2 / R + σ * B / Real.sqrt ((M : ℝ) * K * R) ∧
      (H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / (R : ℝ) ^ (2 / 3 : ℝ) ≤
        H * B ^ 2 / R + σ * B / Real.sqrt ((M : ℝ) * K * R) ∧
      (H * σ ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / ((K : ℝ) ^ (1 / 3 : ℝ) * (R : ℝ) ^ (2 / 3 : ℝ)) ≤
        H * B ^ 2 / R + σ * B / Real.sqrt ((M : ℝ) * K * R) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
  have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hmb_extra : 0 ≤ σ * B / Real.sqrt ((M : ℝ) * K * R) := by positivity
  have hterm1 : H * B ^ 2 / ((K : ℝ) * R) ≤ H * B ^ 2 / R := by
    rw [div_le_div_iff₀ (by positivity) hR_pos]
    exact mul_le_mul_of_nonneg_left (by nlinarith : (R : ℝ) ≤ K * R) (mul_nonneg hH (sq_nonneg B))
  have hterm2 : (H * τ ^ 2) ^ (1 / 3 : ℝ) * B ^ 2 / (R : ℝ) ^ (2 / 3 : ℝ) ≤ H * B ^ 2 / R := by
    have hcube : ((H * τ ^ 2) ^ (1 / 3 : ℝ) * B ^ 2 / (R : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤
        (H * B ^ 2 / R) ^ 3 := by
      rw [div_pow, mul_pow, rpow_third_pow_three (by positivity),
        rpow_two_thirds_pow_three hR_pos.le, div_pow, mul_pow]
      have hτ_sq : τ ^ 2 ≤ H ^ 2 / R := by
        have hs := pow_le_pow_left₀ hτ0 hτ 2
        rwa [div_pow, Real.sq_sqrt hR_pos.le] at hs
      have hmul : H * τ ^ 2 * (B ^ 2) ^ 3 / (R : ℝ) ^ 2 ≤
          H * (H ^ 2 / R) * (B ^ 2) ^ 3 / R ^ 2 := by gcongr
      refine hmul.trans_eq ?_
      field_simp [hR_pos.ne']
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube
  have hterm3 : (H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / (R : ℝ) ^ (2 / 3 : ℝ) ≤
      H * B ^ 2 / R := by
    have hcube : ((H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / (R : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤
        (H * B ^ 2 / R) ^ 3 := by
      rw [div_pow, rpow_third_pow_three (by positivity), rpow_two_thirds_pow_three hR_pos.le,
        div_pow, mul_pow]
      have hζ_sq : ζStar ^ 2 ≤ H ^ 2 * B ^ 2 / R := by
        have hs := pow_le_pow_left₀ hζ0 hζ 2
        rwa [div_pow, mul_pow, Real.sq_sqrt hR_pos.le] at hs
      have hmul : H * ζStar ^ 2 * B ^ 4 / (R : ℝ) ^ 2 ≤
          H * (H ^ 2 * B ^ 2 / R) * B ^ 4 / R ^ 2 := by gcongr
      refine hmul.trans_eq ?_
      field_simp [hR_pos.ne']
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube
  have hterm4 : (H * σ ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) /
      ((K : ℝ) ^ (1 / 3 : ℝ) * (R : ℝ) ^ (2 / 3 : ℝ)) ≤ H * B ^ 2 / R := by
    have hcube : ((H * σ ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) /
        ((K : ℝ) ^ (1 / 3 : ℝ) * (R : ℝ) ^ (2 / 3 : ℝ))) ^ 3 ≤ (H * B ^ 2 / R) ^ 3 := by
      rw [div_pow, mul_pow, rpow_third_pow_three (by positivity), rpow_third_pow_three hK_pos.le,
        rpow_two_thirds_pow_three hR_pos.le, div_pow, mul_pow]
      have hσ_sq : σ ^ 2 ≤ H ^ 2 * B ^ 2 * ((K : ℝ) / R) := by
        have hs := pow_le_pow_left₀ hσ0 hσ 2
        rwa [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hs
      have hmul : H * σ ^ 2 * B ^ 4 / ((K : ℝ) * R ^ 2) ≤
          H * (H ^ 2 * B ^ 2 * ((K : ℝ) / R)) * B ^ 4 / ((K : ℝ) * R ^ 2) := by gcongr
      refine hmul.trans_eq ?_
      field_simp [hK_pos.ne', hR_pos.ne']
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end ConsensusRate

end Papers.arxiv_2607_14731

end
