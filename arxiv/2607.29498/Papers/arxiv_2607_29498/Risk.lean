module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rhitankar Bandyopadhyay and Malay Ghosh,
"Asymptotic Minimax Estimation under Global--Local Priors", arXiv:2607.29498 (v1),
https://arxiv.org/abs/2607.29498. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_29498.Model

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Nearly-Black Sparsity Class, Bayes Optimality, Variance, and Risk Bounds

This module formalizes the Bayes estimator optimality, the repaired posterior second central moment
identity, and the nearly-black sparsity class and
frequentist risk bounds of
`arXiv:2607.29498v1`.

## Main declarations

- **Bayes optimality & repaired posterior variance**:
  `globalLocalBayesEstimator_sq_error_le`, `integral_sub_globalLocalBayesEstimator_sq`.
- **Nearly-black sparsity class & frequentist risk bounds**:
  `nearlyBlackSet`, `coordFrequentistRisk`, `totalFrequentistRisk`, `jointGaussianDataLaw`,
  `totalFrequentistRisk_eq_integral_jointGaussianDataLaw`,
  `coordFrequentistRisk_le_sqrt_bound`, and `coordFrequentistRisk_le_four_mul_add_two_mul`.

## Source correspondence

Read against `main.tex` (`arXiv:2607.29498v1`):

- Section 2 (i)–(ii) & posterior variance repair:
  `globalLocalBayesEstimator_sq_error_le`, `integral_sub_globalLocalBayesEstimator_sq`.
- Section 2 Eq. (3) & risk bounds:
  `nearlyBlackSet`, `coordFrequentistRisk`, `totalFrequentistRisk`, `jointGaussianDataLaw`,
  `totalFrequentistRisk_eq_integral_jointGaussianDataLaw`, `coordFrequentistRisk_le_sqrt_bound`,
  `coordFrequentistRisk_le_four_mul_add_two_mul`.

## Formalization Notes

In the proofs of Theorem 2 and Theorem 4, `main.tex`
writes `E[(θ̂_i - θ_i)^2 | X_i] = E[σ_i^2 (1 - κ_i) | X_i]`, omitting the additive conditional
variance term `X_i^2 Var(1 - κ_i | X_i)` from the law of total variance across `(λ_i^2, σ_i^2)`;
`integral_sub_globalLocalBayesEstimator_sq` formalizes the exact repaired posterior variance
identity.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2607_29498

/-! ### 1. Bayes Optimality and Repaired Posterior Variance Identity -/

section OptimalityAndVariance

/-- **Posterior Squared-Error Bayes Optimality** (`main.tex` line 103): for each `x : ℝ`,
if `q ↦ q.2` is `MemLp 2` under `globalLocalPosterior πLam πSig τ x`, then the Bayes estimator
`c₀ = globalLocalBayesEstimator πLam πSig τ x` minimizes `∫ q, (c - q.2) ^ 2` over all `c : ℝ`. -/
theorem globalLocalBayesEstimator_sq_error_le {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    {τ x : ℝ} (hL2 : MemLp (fun q : (ℝ × ℝ) × ℝ ↦ q.2) 2 (globalLocalPosterior πLam πSig τ x))
    (c : ℝ) :
    ∫ q, (globalLocalBayesEstimator πLam πSig τ x - q.2) ^ 2
        ∂(globalLocalPosterior πLam πSig τ x) ≤
      ∫ q, (c - q.2) ^ 2 ∂(globalLocalPosterior πLam πSig τ x) := by
  let μ := globalLocalPosterior πLam πSig τ x
  let m := globalLocalBayesEstimator πLam πSig τ x
  have hm_int : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ q.2) μ := hL2.integrable one_le_two
  have hsub_int : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ (m - q.2) ^ 2) μ :=
    ((memLp_const m).sub hL2).integrable_sq
  have hcross_int : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ 2 * (c - m) * (m - q.2)) μ :=
    ((memLp_const m).integrable one_le_two |>.sub hm_int).const_mul _
  have hcross_zero : ∫ q, 2 * (c - m) * (m - q.2) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub (integrable_const m) hm_int, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    have hm_eq : m = ∫ q, q.2 ∂μ := rfl
    rw [← hm_eq, sub_self, mul_zero]
  have h_eq : (fun q : (ℝ × ℝ) × ℝ ↦ (c - q.2) ^ 2) =
      fun q ↦ ((m - q.2) ^ 2 + 2 * (c - m) * (m - q.2)) + (c - m) ^ 2 := by
    ext q; ring
  have hadd1 : ∫ q, ((m - q.2) ^ 2 + 2 * (c - m) * (m - q.2)) + (c - m) ^ 2 ∂μ =
      (∫ q, (m - q.2) ^ 2 + 2 * (c - m) * (m - q.2) ∂μ) + ∫ _, (c - m) ^ 2 ∂μ :=
    integral_add (hsub_int.add hcross_int) (integrable_const _)
  have hadd2 : ∫ q, (m - q.2) ^ 2 + 2 * (c - m) * (m - q.2) ∂μ =
      (∫ q, (m - q.2) ^ 2 ∂μ) + ∫ q, 2 * (c - m) * (m - q.2) ∂μ :=
    integral_add hsub_int hcross_int
  change ∫ q, (m - q.2) ^ 2 ∂μ ≤ ∫ q, (c - q.2) ^ 2 ∂μ
  rw [h_eq, hadd1, hadd2, hcross_zero, add_zero, integral_const, probReal_univ, smul_eq_mul,
    one_mul]
  linarith [sq_nonneg (c - m)]

/-- **Exact Repaired Posterior Second Central Moment Identity** (repairing `main.tex` lines 455 &
722): when `q ↦ q.1.2 * gaussianPDFReal q.2 (toNNReal q.1.2) x` is integrable and `q ↦ q.2` is
`MemLp 2` under `globalLocalPosterior πLam πSig τ x`,
`∫ q, (q.2 - globalLocalBayesEstimator πLam πSig τ x) ^ 2 ∂(globalLocalPosterior πLam πSig τ x) =
  (∫ q, q.1.2 * (1 - shrinkageKappa τ q.1.1) ∂(globalLocalPosterior πLam πSig τ x)) +
    x ^ 2 * Var[fun q ↦ 1 - shrinkageKappa τ q.1.1; globalLocalPosterior πLam πSig τ x]`. -/
theorem integral_sub_globalLocalBayesEstimator_sq {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ : ℝ} (hτ : 0 < τ) {x : ℝ}
    (hZ : 0 < globalLocalPartitionZ πLam πSig τ x)
    (hsig_int : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
      q.1.2 * gaussianPDFReal q.2 (Real.toNNReal q.1.2) x) (globalLocalParamPrior πLam πSig τ))
    (hL2 : MemLp (fun q : (ℝ × ℝ) × ℝ ↦ q.2) 2 (globalLocalPosterior πLam πSig τ x)) :
    ∫ q, (q.2 - globalLocalBayesEstimator πLam πSig τ x) ^ 2
        ∂(globalLocalPosterior πLam πSig τ x) =
      (∫ q, q.1.2 * (1 - shrinkageKappa τ q.1.1) ∂(globalLocalPosterior πLam πSig τ x)) +
        x ^ 2 * Var[fun q ↦ 1 - shrinkageKappa τ q.1.1; globalLocalPosterior πLam πSig τ x] := by
  let μ := globalLocalPosterior πLam πSig τ x
  let g : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ 1 - shrinkageKappa τ q.1.1
  have hg_meas : Measurable g :=
    measurable_const.sub ((measurable_const.add (measurable_fst.fst.mul_const (τ ^ 2))).inv)
  have hg_mem : ∀ᵐ q ∂μ, g q ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [ae_shrinkageKappa_mem_Icc_globalLocalPosterior hLam τ x] with q ⟨hq0, hq1⟩
    exact ⟨by linarith, by linarith⟩
  have hg_mem_L2 : MemLp g 2 μ := memLp_of_bounded hg_mem hg_meas.aestronglyMeasurable 2
  have hbayes : globalLocalBayesEstimator πLam πSig τ x = μ[g] * x :=
    globalLocalBayesEstimator_eq_mul_shrinkage hLam hSig hτ x
  have hvar_eq : x ^ 2 * Var[g; μ] = ∫ q, ((g q - μ[g]) * x) ^ 2 ∂μ := by
    rw [variance_eq_integral hg_meas.aemeasurable, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    ring
  have hm_lik : Measurable fun q : (ℝ × ℝ) × ℝ ↦
      ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x /
        globalLocalPartitionZ πLam πSig τ x) :=
    ((measurable_uncurry_gaussianPDFReal.comp
      (measurable_snd.prodMk (measurable_fst.snd.real_toNNReal.prodMk measurable_const))).div_const
      _).ennreal_ofReal
  let f_sg : ℝ × ℝ → ℝ := fun p ↦ p.2 * (1 - shrinkageKappa τ p.1)
  have hsig_g_int : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
      f_sg q.1 * gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
      (globalLocalParamPrior πLam πSig τ) := by
    have hq_pos : ∀ᵐ q ∂(globalLocalParamPrior πLam πSig τ), 0 < q.1.1 ∧ 0 < q.1.2 :=
      ae_pos_globalLocalParamPrior hLam hSig τ
    refine hsig_int.mono' ?_ ?_
    · exact (((measurable_fst.snd.mul hg_meas).mul
        (measurable_uncurry_gaussianPDFReal.comp
          (measurable_snd.prodMk (measurable_fst.snd.real_toNNReal.prodMk measurable_const)))))
        |>.aestronglyMeasurable
    · filter_upwards [hq_pos] with q ⟨hq1, hq2⟩
      have h1 : 0 ≤ 1 - shrinkageKappa τ q.1.1 := one_sub_shrinkageKappa_nonneg τ hq1.le
      have h2 : 1 - shrinkageKappa τ q.1.1 ≤ 1 := one_sub_shrinkageKappa_le_one τ hq1.le
      dsimp only [f_sg]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hq2.le h1) (gaussianPDFReal_nonneg _ _ _))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hq2.le h2) (gaussianPDFReal_nonneg _ _ _)
  have hcond_var : ∫ q, (q.2 - g q * x) ^ 2 ∂μ =
      ∫ q, q.1.2 * (1 - shrinkageKappa τ q.1.1) ∂μ := by
    have hdiff_L2 : MemLp (fun q : (ℝ × ℝ) × ℝ ↦ q.2 - g q * x) 2 μ :=
      hL2.sub (hg_mem_L2.mul_const x)
    have hdiff_sq_int : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ (q.2 - g q * x) ^ 2) μ :=
      hdiff_L2.integrable_sq
    have hdiff_sq_prior_int : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
        (q.2 - (1 - shrinkageKappa τ q.1.1) * x) ^ 2 *
          gaussianPDFReal q.2 (Real.toNNReal q.1.2) x) (globalLocalParamPrior πLam πSig τ) := by
      dsimp only [μ] at hdiff_sq_int
      rw [globalLocalPosterior_apply_of_pos hZ, integrable_withDensity_iff hm_lik
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hdiff_sq_int
      have hmul := hdiff_sq_int.const_mul (globalLocalPartitionZ πLam πSig τ x)
      refine hmul.congr (ae_of_all _ fun q ↦ ?_)
      dsimp only [g]
      rw [ENNReal.toReal_ofReal (div_nonneg (gaussianPDFReal_nonneg _ _ _) hZ.le)]
      field_simp [hZ.ne']
    have hlhs_eq : ∫ q, (q.2 - g q * x) ^ 2 ∂μ =
        (globalLocalPartitionZ πLam πSig τ x)⁻¹ *
          ∫ p, ∫ θ, (θ - (1 - shrinkageKappa τ p.1) * x) ^ 2 *
            gaussianPDFReal θ (Real.toNNReal p.2) x ∂thetaPriorKernel τ p
            ∂(πLam.prod πSig) := by
      dsimp only [μ]
      rw [globalLocalPosterior_apply_of_pos hZ,
        integral_withDensity_eq_integral_toReal_smul hm_lik
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hsmul : (fun q : (ℝ × ℝ) × ℝ ↦
          (ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x /
            globalLocalPartitionZ πLam πSig τ x)).toReal • (q.2 - g q * x) ^ 2) =
          fun q ↦ (globalLocalPartitionZ πLam πSig τ x)⁻¹ *
            ((q.2 - (1 - shrinkageKappa τ q.1.1) * x) ^ 2 *
              gaussianPDFReal q.2 (Real.toNNReal q.1.2) x) := by
        ext q
        rw [ENNReal.toReal_ofReal (div_nonneg (gaussianPDFReal_nonneg _ _ _) hZ.le), smul_eq_mul]
        dsimp only [g]
        ring
      rw [hsmul, integral_const_mul, globalLocalParamPrior_def,
        MeasureTheory.Measure.integral_compProd hdiff_sq_prior_int]
    have hrhs := integral_fst_globalLocalPosterior hLam hSig hτ hZ hsig_g_int
    change ∫ q, (q.2 - g q * x) ^ 2 ∂μ = ∫ q, f_sg q.1 ∂μ
    rw [hlhs_eq, hrhs, div_eq_inv_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_prod hLam hSig] with p ⟨hp1, hp2⟩
    change ∫ θ, (θ - (1 - shrinkageKappa τ p.1) * x) ^ 2 *
        gaussianPDFReal θ (Real.toNNReal p.2) x ∂(thetaPriorKernel τ p) = _
    rw [thetaPriorKernel_apply, integral_sub_sq_mul_gaussianPDFReal_gaussianReal hp2 hp1 hτ x]
  have hcross_int : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
      (q.2 - g q * x) * ((g q - μ[g]) * x)) μ :=
    (hL2.sub (hg_mem_L2.mul_const x)).integrable_mul ((hg_mem_L2.sub (memLp_const _)).mul_const x)
  have hcross_zero : ∫ q, (q.2 - g q * x) * ((g q - μ[g]) * x) ∂μ = 0 := by
    have hprod_prior_int : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
        (q.2 - (1 - shrinkageKappa τ q.1.1) * x) * ((g q - μ[g]) * x) *
          gaussianPDFReal q.2 (Real.toNNReal q.1.2) x) (globalLocalParamPrior πLam πSig τ) := by
      have hc2 : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
          (q.2 - g q * x) * ((g q - μ[g]) * x)) (globalLocalPosterior πLam πSig τ x) := hcross_int
      rw [globalLocalPosterior_apply_of_pos hZ, integrable_withDensity_iff hm_lik
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hc2
      have hmul := hc2.const_mul (globalLocalPartitionZ πLam πSig τ x)
      refine hmul.congr (ae_of_all _ fun q ↦ ?_)
      dsimp only [g]
      rw [ENNReal.toReal_ofReal (div_nonneg (gaussianPDFReal_nonneg _ _ _) hZ.le)]
      field_simp [hZ.ne']
    have hsmul : (fun q : (ℝ × ℝ) × ℝ ↦
        (ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x /
          globalLocalPartitionZ πLam πSig τ x)).toReal •
            ((q.2 - g q * x) * ((g q - μ[g]) * x))) =
        fun q ↦ (globalLocalPartitionZ πLam πSig τ x)⁻¹ *
          ((q.2 - (1 - shrinkageKappa τ q.1.1) * x) * ((g q - μ[g]) * x) *
            gaussianPDFReal q.2 (Real.toNNReal q.1.2) x) := by
      ext q
      rw [ENNReal.toReal_ofReal (div_nonneg (gaussianPDFReal_nonneg _ _ _) hZ.le), smul_eq_mul]
      dsimp only [g]
      ring
    have h_int_eq : ∫ q, (q.2 - g q * x) * ((g q - μ[g]) * x) ∂μ =
        ∫ q, (ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x /
          globalLocalPartitionZ πLam πSig τ x)).toReal •
            ((q.2 - g q * x) * ((g q - μ[g]) * x))
          ∂(globalLocalParamPrior πLam πSig τ) := by
      dsimp only [μ]
      rw [globalLocalPosterior_apply_of_pos hZ,
        integral_withDensity_eq_integral_toReal_smul hm_lik
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    rw [h_int_eq, hsmul, integral_const_mul, globalLocalParamPrior_def,
      MeasureTheory.Measure.integral_compProd hprod_prior_int]
    have hinner0 : ∫ p, ∫ θ,
        (θ - (1 - shrinkageKappa τ p.1) * x) * ((g (p, θ) - μ[g]) * x) *
          gaussianPDFReal θ (Real.toNNReal p.2) x ∂thetaPriorKernel τ p ∂(πLam.prod πSig) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_pos_prod hLam hSig] with p ⟨hp1, hp2⟩
      have hconst : (fun θ : ℝ ↦
          (θ - (1 - shrinkageKappa τ p.1) * x) * ((g (p, θ) - μ[g]) * x) *
            gaussianPDFReal θ (Real.toNNReal p.2) x) =
          fun θ ↦ ((1 - shrinkageKappa τ p.1 - μ[g]) * x) *
            (θ * gaussianPDFReal θ (Real.toNNReal p.2) x -
              (1 - shrinkageKappa τ p.1) * x * gaussianPDFReal θ (Real.toNNReal p.2) x) := by
        ext θ; dsimp only [g]; ring
      change ∫ θ, (θ - (1 - shrinkageKappa τ p.1) * x) * ((g (p, θ) - μ[g]) * x) *
          gaussianPDFReal θ (Real.toNNReal p.2) x ∂(thetaPriorKernel τ p) = 0
      rw [hconst, integral_const_mul, thetaPriorKernel_apply]
      have h1 := integrable_gaussianPDFReal_thetaPriorKernel hp2 p.1 τ x
      have h2 : Integrable (fun θ ↦ θ * gaussianPDFReal θ (Real.toNNReal p.2) x)
          (thetaPriorKernel τ p) := by
        refine ((h1.const_mul |x|).add (integrable_const (1 : ℝ))).mono' ?_ ?_
        · exact (measurable_id.mul (measurable_uncurry_gaussianPDFReal.comp
            (measurable_id.prodMk (measurable_const.prodMk measurable_const))))
            |>.aestronglyMeasurable
        · filter_upwards with θ
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
          exact abs_mul_gaussianPDFReal_le hp2 x θ
      have h1_sub : Integrable (fun θ ↦ (1 - shrinkageKappa τ p.1) * x *
          gaussianPDFReal θ (Real.toNNReal p.2) x) (thetaPriorKernel τ p) :=
        h1.const_mul _
      have hsub_eq : ∫ θ, θ * gaussianPDFReal θ (Real.toNNReal p.2) x -
          (1 - shrinkageKappa τ p.1) * x * gaussianPDFReal θ (Real.toNNReal p.2) x
          ∂gaussianReal 0 (Real.toNNReal (p.2 * p.1 * τ ^ 2)) =
          (∫ θ, θ * gaussianPDFReal θ (Real.toNNReal p.2) x
            ∂gaussianReal 0 (Real.toNNReal (p.2 * p.1 * τ ^ 2))) -
          ∫ θ, (1 - shrinkageKappa τ p.1) * x * gaussianPDFReal θ (Real.toNNReal p.2) x
            ∂gaussianReal 0 (Real.toNNReal (p.2 * p.1 * τ ^ 2)) :=
        integral_sub h2 h1_sub
      rw [hsub_eq, integral_const_mul,
        integral_mul_gaussianPDFReal_gaussianReal hp2 hp1 hτ x,
        integral_gaussianPDFReal_gaussianReal hp2 hp1 hτ x]
      ring
    rw [hinner0, mul_zero]
  have h1_int : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ (q.2 - g q * x) ^ 2) μ :=
    (hL2.sub (hg_mem_L2.mul_const x)).integrable_sq
  have h2_int : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ ((g q - μ[g]) * x) ^ 2) μ :=
    ((hg_mem_L2.sub (memLp_const _)).mul_const x).integrable_sq
  have hsplit : (fun q : (ℝ × ℝ) × ℝ ↦ (q.2 - globalLocalBayesEstimator πLam πSig τ x) ^ 2) =
      fun q ↦ ((q.2 - g q * x) ^ 2 + ((g q - μ[g]) * x) ^ 2) +
        2 * ((q.2 - g q * x) * ((g q - μ[g]) * x)) := by
    ext q; rw [hbayes]; ring
  have hadd12 : ∫ q, ((q.2 - g q * x) ^ 2 + ((g q - μ[g]) * x) ^ 2) +
      2 * ((q.2 - g q * x) * ((g q - μ[g]) * x)) ∂μ =
      (∫ q, (q.2 - g q * x) ^ 2 + ((g q - μ[g]) * x) ^ 2 ∂μ) +
        ∫ q, 2 * ((q.2 - g q * x) * ((g q - μ[g]) * x)) ∂μ :=
    integral_add (h1_int.add h2_int) (hcross_int.const_mul 2)
  change ∫ q, (q.2 - globalLocalBayesEstimator πLam πSig τ x) ^ 2 ∂μ = _
  rw [hsplit]
  change ∫ q, ((q.2 - g q * x) ^ 2 + ((g q - μ[g]) * x) ^ 2) +
    2 * ((q.2 - g q * x) * ((g q - μ[g]) * x)) ∂μ = _
  rw [hadd12, integral_add h1_int h2_int, integral_const_mul, hcross_zero, mul_zero, add_zero,
    hcond_var, hvar_eq]

end OptimalityAndVariance

/-! ### 2. Nearly-Black Sparsity Class, Product Risk, and Risk Decomposition Bounds -/

section SparsityAndRisk

/-- The nearly-black $\ell_0$ sparsity class $L_0(q)$: vectors
$\theta_0 \in \mathbb{R}^n$ with at most $q$ nonzero coordinates. -/
def nearlyBlackSet (n : ℕ) (q : ℝ) : Set (Fin n → ℝ) :=
  {θ₀ | ((Finset.univ.filter fun i ↦ θ₀ i ≠ 0).card : ℝ) ≤ q}

/-- Definitional unfolding of `nearlyBlackSet`. -/
lemma nearlyBlackSet_def (n : ℕ) (q : ℝ) :
    nearlyBlackSet n q = {θ₀ | ((Finset.univ.filter fun i ↦ θ₀ i ≠ 0).card : ℝ) ≤ q} := rfl

/-- Membership characterization for `nearlyBlackSet`. -/
@[simp, grind =]
lemma mem_nearlyBlackSet_iff {n : ℕ} {q : ℝ} {θ₀ : Fin n → ℝ} :
    θ₀ ∈ nearlyBlackSet n q ↔ ((Finset.univ.filter fun i ↦ θ₀ i ≠ 0).card : ℝ) ≤ q := Iff.rfl

/-- The zero vector belongs to `nearlyBlackSet n q` whenever `0 ≤ q`. -/
lemma zero_mem_nearlyBlackSet (n : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    (0 : Fin n → ℝ) ∈ nearlyBlackSet n q := by
  simpa [nearlyBlackSet_def] using hq

/-- Nonemptiness of `nearlyBlackSet n q` whenever `0 ≤ q`. -/
lemma nonempty_nearlyBlackSet (n : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    (nearlyBlackSet n q).Nonempty :=
  ⟨0, zero_mem_nearlyBlackSet n hq⟩

/-- Per-coordinate frequentist squared-error risk
`E_{θ₀, σ₀²}[(θ̂(X) - θ₀)²]` of `globalLocalBayesEstimator`. -/
def coordFrequentistRisk (πLam πSig : Measure ℝ) (τ θ₀ σ₀Sq : ℝ)
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig] : ℝ :=
  ∫ x, (globalLocalBayesEstimator πLam πSig τ x - θ₀) ^ 2 ∂(gaussianReal θ₀ (Real.toNNReal σ₀Sq))

/-- Definitional unfolding of `coordFrequentistRisk`. -/
lemma coordFrequentistRisk_def (πLam πSig : Measure ℝ) (τ θ₀ σ₀Sq : ℝ)
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig] :
    coordFrequentistRisk πLam πSig τ θ₀ σ₀Sq =
      ∫ x, (globalLocalBayesEstimator πLam πSig τ x - θ₀) ^ 2
        ∂(gaussianReal θ₀ (Real.toNNReal σ₀Sq)) := rfl

/-- Total $n$-coordinate frequentist risk
$\sum_{i = 1}^n \mathbb{E}_i[(\hat{\theta}_i - \theta_{0i})^2]$. -/
def totalFrequentistRisk (n : ℕ) (πLam πSig : Measure ℝ) (τ : ℝ) (θ₀ σ₀Sq : Fin n → ℝ)
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig] : ℝ :=
  ∑ i : Fin n, coordFrequentistRisk πLam πSig τ (θ₀ i) (σ₀Sq i)

/-- Definitional unfolding of `totalFrequentistRisk`. -/
lemma totalFrequentistRisk_def (n : ℕ) (πLam πSig : Measure ℝ) (τ : ℝ) (θ₀ σ₀Sq : Fin n → ℝ)
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig] :
    totalFrequentistRisk n πLam πSig τ θ₀ σ₀Sq =
      ∑ i : Fin n, coordFrequentistRisk πLam πSig τ (θ₀ i) (σ₀Sq i) := rfl

/-- Joint $n$-coordinate frequentist data law
$X \sim \bigotimes_{i=1}^n N(\theta_{0i}, \sigma_{0i}^2)$. -/
def jointGaussianDataLaw (n : ℕ) (θ₀ σ₀Sq : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i ↦ gaussianReal (θ₀ i) (Real.toNNReal (σ₀Sq i))

/-- Definitional unfolding of `jointGaussianDataLaw`. -/
lemma jointGaussianDataLaw_def (n : ℕ) (θ₀ σ₀Sq : Fin n → ℝ) :
    jointGaussianDataLaw n θ₀ σ₀Sq =
      Measure.pi fun i ↦ gaussianReal (θ₀ i) (Real.toNNReal (σ₀Sq i)) := rfl

instance instIsProbabilityMeasureJointGaussianDataLaw (n : ℕ) (θ₀ σ₀Sq : Fin n → ℝ) :
    IsProbabilityMeasure (jointGaussianDataLaw n θ₀ σ₀Sq) := by
  rw [jointGaussianDataLaw_def]
  infer_instance

/-- Integrability of `(globalLocalBayesEstimator πLam πSig τ x - θ₀) ^ 2` under
`gaussianReal θ₀ (Real.toNNReal σ₀Sq)` when `πLam, πSig` are probability measures supported on
`(0, ∞)` and `0 < τ`. -/
lemma integrable_bayesEstimator_sub_sq {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ : ℝ} (hτ : 0 < τ)
    (θ₀ σ₀Sq : ℝ) :
    Integrable (fun x ↦ (globalLocalBayesEstimator πLam πSig τ x - θ₀) ^ 2)
      (gaussianReal θ₀ (Real.toNNReal σ₀Sq)) := by
  have hm : Measurable fun x ↦ (globalLocalBayesEstimator πLam πSig τ x - θ₀) ^ 2 :=
    ((measurable_globalLocalBayesEstimator πLam πSig τ).sub_const θ₀).pow_const 2
  have hL2_id : Integrable (fun x : ℝ ↦ (|x| + |θ₀|) ^ 2)
      (gaussianReal θ₀ (Real.toNNReal σ₀Sq)) := by
    have h1 : MemLp (fun x : ℝ ↦ |x|) 2 (gaussianReal θ₀ (Real.toNNReal σ₀Sq)) :=
      (memLp_id_gaussianReal 2).abs
    exact (h1.add (memLp_const |θ₀|)).integrable_sq
  refine hL2_id.mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  have hbd : |globalLocalBayesEstimator πLam πSig τ x - θ₀| ≤ |x| + |θ₀| :=
    (abs_sub _ _).trans (by linarith [abs_globalLocalBayesEstimator_le hLam hSig hτ x])
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hbd 2

/-- **Product-Law Risk Identity**:
`totalFrequentistRisk n πLam πSig τ θ₀ σ₀Sq` equals the single joint expectation
`∫ X, ∑ i : Fin n, (globalLocalBayesEstimator πLam πSig τ (X i) - θ₀ i) ^ 2
  ∂(jointGaussianDataLaw n θ₀ σ₀Sq)`. -/
theorem totalFrequentistRisk_eq_integral_jointGaussianDataLaw (n : ℕ)
    {πLam πSig : Measure ℝ} [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ : ℝ} (hτ : 0 < τ)
    (θ₀ σ₀Sq : Fin n → ℝ) :
    totalFrequentistRisk n πLam πSig τ θ₀ σ₀Sq =
      ∫ X, ∑ i : Fin n, (globalLocalBayesEstimator πLam πSig τ (X i) - θ₀ i) ^ 2
        ∂(jointGaussianDataLaw n θ₀ σ₀Sq) := by
  rw [totalFrequentistRisk_def, jointGaussianDataLaw_def]
  have hint_coord : ∀ i : Fin n, Integrable
      (fun X : Fin n → ℝ ↦ (globalLocalBayesEstimator πLam πSig τ (X i) - θ₀ i) ^ 2)
      (Measure.pi fun j ↦ gaussianReal (θ₀ j) (Real.toNNReal (σ₀Sq j))) := fun i ↦ by
    let f_i : ℝ → ℝ := fun x ↦ (globalLocalBayesEstimator πLam πSig τ x - θ₀ i) ^ 2
    exact integrable_comp_eval (f := f_i)
      (μ := fun j ↦ gaussianReal (θ₀ j) (Real.toNNReal (σ₀Sq j)))
      (integrable_bayesEstimator_sub_sq hLam hSig hτ (θ₀ i) (σ₀Sq i))
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordFrequentistRisk_def]
  let f_i : ℝ → ℝ := fun x ↦ (globalLocalBayesEstimator πLam πSig τ x - θ₀ i) ^ 2
  have hm : AEStronglyMeasurable f_i (gaussianReal (θ₀ i) (Real.toNNReal (σ₀Sq i))) :=
    (((measurable_globalLocalBayesEstimator πLam πSig τ).sub_const _).pow_const 2)
      |>.aestronglyMeasurable
  exact (integral_comp_eval
    (μ := fun j ↦ gaussianReal (θ₀ j) (Real.toNNReal (σ₀Sq j))) (f := f_i) hm).symm

private lemma shrinkageKappa_mean_bounds {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    let κbar := ∫ q, shrinkageKappa τ q.1.1 ∂(globalLocalPosterior πLam πSig τ x)
    (0 ≤ κbar ∧ κbar ≤ 1) ∧ globalLocalBayesEstimator πLam πSig τ x - x = -(κbar * x) := by
  have hm_in : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ shrinkageKappa τ q.1.1) :=
    (measurable_const.add (measurable_fst.fst.mul_const (τ ^ 2))).inv
  have hmem := ae_shrinkageKappa_mem_Icc_globalLocalPosterior (πSig := πSig) hLam τ x
  have hint_k : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ shrinkageKappa τ q.1.1)
      (globalLocalPosterior πLam πSig τ x) :=
    Integrable.of_mem_Icc 0 1 hm_in.aemeasurable hmem
  refine ⟨⟨integral_nonneg_of_ae (hmem.mono fun _ h ↦ h.1), ?_⟩, ?_⟩
  · calc ∫ q, shrinkageKappa τ q.1.1 ∂(globalLocalPosterior πLam πSig τ x)
        ≤ ∫ _, (1 : ℝ) ∂(globalLocalPosterior πLam πSig τ x) :=
          integral_mono_of_nonneg (hmem.mono fun _ h ↦ h.1) (integrable_const 1)
            (hmem.mono fun _ h ↦ h.2)
      _ = 1 := by simp
  · rw [globalLocalBayesEstimator_eq_mul_shrinkage hLam hSig hτ x,
      integral_sub (integrable_const 1) hint_k, integral_const, probReal_univ,
      smul_eq_mul, mul_one]
    ring

/-- **Uniform Quadratic Frequentist Risk Bound**:
for `0 ≤ σ₀Sq`, `coordFrequentistRisk πLam πSig τ θ₀ σ₀Sq ≤ 4 * σ₀Sq + 2 * θ₀ ^ 2`. -/
theorem coordFrequentistRisk_le_four_mul_add_two_mul {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ : ℝ} (hτ : 0 < τ)
    (θ₀ : ℝ) {σ₀Sq : ℝ} (hσ : 0 ≤ σ₀Sq) :
    coordFrequentistRisk πLam πSig τ θ₀ σ₀Sq ≤ 4 * σ₀Sq + 2 * θ₀ ^ 2 := by
  rw [coordFrequentistRisk_def]
  let μ := gaussianReal θ₀ (Real.toNNReal σ₀Sq)
  have hle : ∀ x : ℝ, (globalLocalBayesEstimator πLam πSig τ x - θ₀) ^ 2 ≤
      2 * (x - θ₀) ^ 2 + 2 * x ^ 2 := fun x ↦ by
    obtain ⟨⟨hk_nn, hk_le⟩, h_id_est⟩ := shrinkageKappa_mean_bounds hLam hSig hτ x
    have h1 : |globalLocalBayesEstimator πLam πSig τ x - x| ≤ |x| := by
      rw [h_id_est, abs_neg, abs_mul, abs_of_nonneg hk_nn]
      exact mul_le_of_le_one_left (abs_nonneg x) hk_le
    have h2 : (globalLocalBayesEstimator πLam πSig τ x - x) ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs (globalLocalBayesEstimator πLam πSig τ x - x), ← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsplit : globalLocalBayesEstimator πLam πSig τ x - θ₀ =
        (globalLocalBayesEstimator πLam πSig τ x - x) + (x - θ₀) := by ring
    rw [hsplit]
    nlinarith [sq_nonneg ((globalLocalBayesEstimator πLam πSig τ x - x) - (x - θ₀))]
  have h1_int : Integrable (fun x : ℝ ↦ 2 * (x - θ₀) ^ 2) μ :=
    (((memLp_id_gaussianReal 2).sub (memLp_const θ₀)).integrable_sq).const_mul 2
  have h2_int : Integrable (fun x : ℝ ↦ 2 * x ^ 2) μ :=
    (memLp_id_gaussianReal 2).integrable_sq.const_mul 2
  have hvar : ∫ x, (x - θ₀) ^ 2 ∂μ = σ₀Sq := by
    have h := integral_sub_pow_two_mul_gaussianReal θ₀ (Real.toNNReal σ₀Sq) 1
    simp only [mul_one] at h
    rw [h]
    simp [Real.coe_toNNReal _ hσ, Nat.doubleFactorial]
  have hsplit_int : ∫ x, (2 * (x - θ₀) ^ 2 + 2 * x ^ 2) ∂μ =
      (∫ x, 2 * (x - θ₀) ^ 2 ∂μ) + ∫ x, 2 * x ^ 2 ∂μ :=
    integral_add h1_int h2_int
  calc ∫ x, (globalLocalBayesEstimator πLam πSig τ x - θ₀) ^ 2 ∂μ
      ≤ ∫ x, (2 * (x - θ₀) ^ 2 + 2 * x ^ 2) ∂μ :=
        integral_mono (integrable_bayesEstimator_sub_sq hLam hSig hτ θ₀ σ₀Sq)
          (h1_int.add h2_int) hle
    _ = 2 * ∫ x, (x - θ₀) ^ 2 ∂μ + 2 * ∫ x, x ^ 2 ∂μ := by
        rw [hsplit_int, integral_const_mul, integral_const_mul]
    _ = 2 * σ₀Sq + 2 * (σ₀Sq + θ₀ ^ 2) := by
        rw [hvar, integral_sq_gaussianReal, Real.coe_toNNReal _ hσ]
    _ = 4 * σ₀Sq + 2 * θ₀ ^ 2 := by ring

/-- **Reusable Risk Decomposition Bound (`eq:t1-exp-5` / `eq:t1-ig-4`)**:
for `0 ≤ σ₀Sq`, `0 < τ`, and probability measures `πLam, πSig` supported on `(0, ∞)`,
`coordFrequentistRisk πLam πSig τ θ₀ σ₀Sq ≤
  σ₀Sq + (∫ x, (∫ q, shrinkageKappa τ q.1.1 ∂(globalLocalPosterior πLam πSig τ x)) * x ^ 2
    ∂(gaussianReal θ₀ (Real.toNNReal σ₀Sq))) +
  2 * √σ₀Sq * √(∫ x, (∫ q, shrinkageKappa τ q.1.1 ∂(globalLocalPosterior πLam πSig τ x)) * x ^ 2
    ∂(gaussianReal θ₀ (Real.toNNReal σ₀Sq)))`. -/
theorem coordFrequentistRisk_le_sqrt_bound {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ : ℝ} (hτ : 0 < τ)
    (θ₀ : ℝ) {σ₀Sq : ℝ} (hσ : 0 ≤ σ₀Sq) :
    coordFrequentistRisk πLam πSig τ θ₀ σ₀Sq ≤
      σ₀Sq +
        (∫ x, (∫ q, shrinkageKappa τ q.1.1 ∂(globalLocalPosterior πLam πSig τ x)) * x ^ 2
          ∂(gaussianReal θ₀ (Real.toNNReal σ₀Sq))) +
        2 * √σ₀Sq *
          √(∫ x, (∫ q, shrinkageKappa τ q.1.1 ∂(globalLocalPosterior πLam πSig τ x)) * x ^ 2
            ∂(gaussianReal θ₀ (Real.toNNReal σ₀Sq))) := by
  let μ := gaussianReal θ₀ (Real.toNNReal σ₀Sq)
  let κbar : ℝ → ℝ := fun x ↦ ∫ q, shrinkageKappa τ q.1.1 ∂(globalLocalPosterior πLam πSig τ x)
  have hκ_meas : Measurable κbar := by
    have hm_in : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ shrinkageKappa τ q.1.1) :=
      (measurable_const.add (measurable_fst.fst.mul_const (τ ^ 2))).inv
    exact (hm_in.stronglyMeasurable.integral_kernel
      (κ := globalLocalPosterior πLam πSig τ)).measurable
  have hκ_bounds : ∀ x, 0 ≤ κbar x ∧ κbar x ≤ 1 := fun x ↦
    (shrinkageKappa_mean_bounds hLam hSig hτ x).1
  have h_id_est : ∀ x, globalLocalBayesEstimator πLam πSig τ x - x = -(κbar x * x) := fun x ↦
    (shrinkageKappa_mean_bounds hLam hSig hτ x).2
  let f : ℝ → ℝ := fun x ↦ x - θ₀
  let g : ℝ → ℝ := fun x ↦ -(κbar x * x)
  have hf_L2 : MemLp f 2 μ := (memLp_id_gaussianReal 2).sub (memLp_const θ₀)
  have hg_L2 : MemLp g 2 μ := by
    have hm_g : AEStronglyMeasurable g μ :=
      ((hκ_meas.mul measurable_id).neg).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm_g).mpr ?_
    refine (memLp_id_gaussianReal 2).integrable_sq.mono' (hm_g.pow 2) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [g, id]
    rw [neg_sq, mul_pow]
    have hk : κbar x ^ 2 ≤ 1 := by nlinarith [(hκ_bounds x).1, (hκ_bounds x).2]
    exact mul_le_of_le_one_left (sq_nonneg x) hk
  have hf2_int : Integrable (fun x ↦ f x ^ 2) μ := hf_L2.integrable_sq
  have hg2_int : Integrable (fun x ↦ g x ^ 2) μ := hg_L2.integrable_sq
  have hfg_int : Integrable (fun x ↦ f x * g x) μ := hf_L2.integrable_mul hg_L2
  have hf2_eval : ∫ x, f x ^ 2 ∂μ = σ₀Sq := by
    have h := integral_sub_pow_two_mul_gaussianReal θ₀ (Real.toNNReal σ₀Sq) 1
    simp only [mul_one] at h
    rw [h]
    simp [Real.coe_toNNReal _ hσ, Nat.doubleFactorial]
  have hg2_le : ∫ x, g x ^ 2 ∂μ ≤ ∫ x, κbar x * x ^ 2 ∂μ := by
    have hκx_int : Integrable (fun x ↦ κbar x * x ^ 2) μ := by
      refine (memLp_id_gaussianReal 2).integrable_sq.mono'
        ((hκ_meas.mul (measurable_id.pow_const 2)).aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (hκ_bounds x).1 (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg x) (hκ_bounds x).2
    refine integral_mono hg2_int hκx_int fun x ↦ ?_
    dsimp only [g]
    rw [neg_sq, mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [(hκ_bounds x).1, (hκ_bounds x).2]) (sq_nonneg x)
  have hcs : ∫ x, f x * g x ∂μ ≤ √σ₀Sq * √(∫ x, κbar x * x ^ 2 ∂μ) := by
    have hcs_sq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_L2 hg_L2
    rw [hf2_eval] at hcs_sq
    have h1 := Real.sqrt_le_sqrt hcs_sq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hσ] at h1
    exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hg2_le) (Real.sqrt_nonneg _)))
  have hpt : (fun x ↦ (globalLocalBayesEstimator πLam πSig τ x - θ₀) ^ 2) =
      fun x ↦ (f x ^ 2 + g x ^ 2) + 2 * (f x * g x) := by
    ext x
    have hsplit : globalLocalBayesEstimator πLam πSig τ x - θ₀ = f x + g x := by
      dsimp only [f, g]
      rw [← h_id_est x]
      ring
    rw [hsplit]
    ring
  have hadd_main : ∫ x, (f x ^ 2 + g x ^ 2) + 2 * (f x * g x) ∂μ =
      (∫ x, f x ^ 2 + g x ^ 2 ∂μ) + ∫ x, 2 * (f x * g x) ∂μ :=
    integral_add (hf2_int.add hg2_int) (hfg_int.const_mul 2)
  have hadd_fg : ∫ x, f x ^ 2 + g x ^ 2 ∂μ = (∫ x, f x ^ 2 ∂μ) + ∫ x, g x ^ 2 ∂μ :=
    integral_add hf2_int hg2_int
  change ∫ x, (globalLocalBayesEstimator πLam πSig τ x - θ₀) ^ 2 ∂μ ≤ _
  rw [hpt, hadd_main, hadd_fg, integral_const_mul, hf2_eval]
  linarith

end SparsityAndRisk

end Papers.arxiv_2607_29498
