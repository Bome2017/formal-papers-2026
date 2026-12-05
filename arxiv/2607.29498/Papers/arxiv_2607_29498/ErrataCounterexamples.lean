module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rhitankar Bandyopadhyay and Malay Ghosh,
"Asymptotic Minimax Estimation under Global--Local Priors", arXiv:2607.29498 (v1),
https://arxiv.org/abs/2607.29498. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_29498.InverseGammaLemmas
public import Papers.arxiv_2607_29498.Risk
public import TauCeti.Probability.Distributions.Exponential.Basic

import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Counterexamples to Errata in `arXiv:2607.29498v1`

This module constructs concrete, compiling counterexamples on the genuine horseshoe and
three-parameter beta normal (TPBN) priors with exponential and inverse-gamma error-variance
priors to four mathematical discrepancies in `main.tex`
(`arXiv:2607.29498v1`):

1. **Omitted posterior variance term (`main.tex` lines 455 & 722)**:
   `erratum_omitted_posterior_variance_counterexample` exhibits a concrete horseshoe + exponential
   prior instance (`τ = 1`, `x = 1`) where the exact posterior risk
   `∫ q, (q.2 - globalLocalBayesEstimator πLam πSig τ x) ^ 2 ∂(globalLocalPosterior πLam πSig τ x)`
   strictly exceeds
   `∫ q, q.1.2 * (1 - shrinkageKappa τ q.1.1) ∂(globalLocalPosterior πLam πSig τ x)`
   because the omitted term `x ^ 2 * Var[fun q ↦ 1 - shrinkageKappa τ q.1.1; μ]` is strictly
   positive.
2. **Omitted multiplicative constant `C` in Lemma 4 (`main.tex` lines 486 & 490)**:
   `erratum_lem_ig1_omitted_constant_counterexample` exhibits a concrete TPBN (`a = 1 / 2`,
   `b = 100000`) + inverse-gamma (`α = 2`, `β = 1`, `η = 1 / 4`) instance at `x = 0` and
   `τ = 3 / 4 ∈ Ioo 0 1` where
   `τ ^ (2 * η) * Real.exp (α * x ^ 2 / (2 * β)) < ∫ q, (1 - shrinkageKappa τ q.1.1) ∂μ`,
   refuting the constant-free bound (`C = 1`) stated in line 486.
3. **Reversed power inequality (`main.tex` lines 125 & 378)**:
   `erratum_thm_exp1_reversed_power_counterexample` proves that whenever `τ ∈ Ioo (0 : ℝ) 1` and
   `η ∈ Ioo (0 : ℝ) (1 / 2)`, strictly `τ < τ ^ (2 * η)` (opposite to `τ_n^{2η} ≤ τ_n`).
4. **Tail moment decay under large signal mean (`main.tex` line 708)**:
   `erratum_thm_ig1_tail_moment_counterexample` proves that at `a = 1 / 2`, `α = 2`, `θ₀ = b ≥ 1`,
   and `σ₀Sq = 1`, `∫ x in {x | b < |x|}, |x| ^ (2 * a - 2 * α + 2) ∂(gaussianReal b 1)` decays
   only algebraically as `Θ(b⁻¹)` rather than exponentially as `O(b⁻¹ exp(-b² / 2))`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2607_29498

/-! ### 1. Omitted `X_i^2 Var(1 - κ_i | X_i)` Term (`main.tex` lines 455 & 722) -/

section OmittedPosteriorVariance

/-- Pointwise bound on `θ ^ 2 * gaussianPDFReal θ (toNNReal s) x` for `s > 0`, obtained from
`u * exp(-u) ≤ 1` (`u = (x - θ) ^ 2 / (2 * s)`). -/
private lemma sq_mul_gaussianPDFReal_le {s : ℝ} (hs : 0 < s) (θ x : ℝ) :
    θ ^ 2 * gaussianPDFReal θ (Real.toNNReal s) x ≤
      4 * (√(2 * Real.pi))⁻¹ * (s ^ (1 / 2 : ℝ) + x ^ 2 * s ^ (-(1 / 2 : ℝ))) := by
  rw [gaussianPDFReal_def, Real.coe_toNNReal s hs.le]
  dsimp only []
  have hu_nn : 0 ≤ (x - θ) ^ 2 / (2 * s) := by positivity
  have hexp_u : ((x - θ) ^ 2 / (2 * s)) * Real.exp (-((x - θ) ^ 2 / (2 * s))) ≤ 1 := by
    have h1 : 1 + (x - θ) ^ 2 / (2 * s) ≤ Real.exp ((x - θ) ^ 2 / (2 * s)) := by
      linarith [Real.add_one_le_exp ((x - θ) ^ 2 / (2 * s))]
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith
  have hsq_split : θ ^ 2 ≤ 2 * (x - θ) ^ 2 + 2 * x ^ 2 := by nlinarith [sq_nonneg (2 * x - θ)]
  have hsqrt : (√(2 * Real.pi * s))⁻¹ = (√(2 * Real.pi))⁻¹ * s ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow s, mul_inv, ← Real.rpow_neg hs.le]
  have hs_pow : s * s ^ (-(1 / 2 : ℝ)) = s ^ (1 / 2 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs]
    congr 1; norm_num
  calc θ ^ 2 * ((√(2 * Real.pi * s))⁻¹ * Real.exp (-(x - θ) ^ 2 / (2 * s)))
      = ((√(2 * Real.pi))⁻¹ * s ^ (-(1 / 2 : ℝ))) *
          (θ ^ 2 * Real.exp (-((x - θ) ^ 2 / (2 * s)))) := by
          rw [hsqrt, neg_div]; ring
    _ ≤ ((√(2 * Real.pi))⁻¹ * s ^ (-(1 / 2 : ℝ))) *
          ((2 * (x - θ) ^ 2 + 2 * x ^ 2) * Real.exp (-((x - θ) ^ 2 / (2 * s)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsq_split (Real.exp_nonneg _)) (by positivity)
    _ = ((√(2 * Real.pi))⁻¹ * s ^ (-(1 / 2 : ℝ))) *
          (4 * s * (((x - θ) ^ 2 / (2 * s)) * Real.exp (-((x - θ) ^ 2 / (2 * s)))) +
            2 * x ^ 2 * Real.exp (-((x - θ) ^ 2 / (2 * s)))) := by
          field_simp [hs.ne']; ring
    _ ≤ ((√(2 * Real.pi))⁻¹ * s ^ (-(1 / 2 : ℝ))) * (4 * s * 1 + 2 * x ^ 2 * 1) := by
          refine mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hexp_u (by positivity))
            (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu_nn))
              (by positivity))) (by positivity)
    _ = 4 * (√(2 * Real.pi))⁻¹ * (s * s ^ (-(1 / 2 : ℝ))) +
          2 * (√(2 * Real.pi))⁻¹ * (x ^ 2 * s ^ (-(1 / 2 : ℝ))) := by ring
    _ ≤ 4 * (√(2 * Real.pi))⁻¹ * (s ^ (1 / 2 : ℝ) + x ^ 2 * s ^ (-(1 / 2 : ℝ))) := by
          rw [hs_pow]
          have hnn : 0 ≤ (√(2 * Real.pi))⁻¹ * (x ^ 2 * s ^ (-(1 / 2 : ℝ))) := by positivity
          linarith

/-- Helper: lift integrability on `πLam.prod πSig` to `globalLocalParamPrior πLam πSig τ`. -/
private lemma integrable_fst_globalLocalParamPrior {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig] {τ : ℝ}
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) (hf : Integrable f (πLam.prod πSig)) :
    Integrable (fun q : (ℝ × ℝ) × ℝ ↦ f q.1) (globalLocalParamPrior πLam πSig τ) := by
  refine ⟨(hf_meas.comp measurable_fst).aestronglyMeasurable, ?_⟩
  have hm_enorm : Measurable fun q : (ℝ × ℝ) × ℝ ↦ ‖f q.1‖ₑ :=
    (hf_meas.comp measurable_fst).eNorm
  rw [hasFiniteIntegral_iff_eNorm, globalLocalParamPrior_def,
    Measure.lintegral_compProd hm_enorm]
  simp only [lintegral_const, measure_univ, mul_one]
  exact hasFiniteIntegral_iff_eNorm.mp hf.hasFiniteIntegral

/-- **Counterexample to the omitted `X_i^2 Var(1 - κ_i | X_i)` term (`main.tex` lines 455 & 722)**:
under the genuine horseshoe local-scale prior (`a = 1 / 2`, `K = π⁻¹`, `horseshoeSlowlyVarying`)
and exponential error-variance prior `expMeasure (1 / 2)` at `τ = 1` and `x = 1`, the exact
posterior risk `∫ q, (q.2 - θ̂) ^ 2 ∂μ` is strictly greater than `∫ q, q.1.2 * (1 - κ) ∂μ`. -/
theorem erratum_omitted_posterior_variance_counterexample :
    let πLam : Measure ℝ := localScaleMeasure (1 / 2) Real.pi⁻¹ horseshoeSlowlyVarying
    let πSig : Measure ℝ := ProbabilityTheory.expMeasure (1 / 2)
    have : IsProbabilityMeasure πLam :=
      isGlobalLocalScalePrior_horseshoe.isProbabilityMeasure_localScaleMeasure
    have : IsProbabilityMeasure πSig :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
    ∫ q, q.1.2 * (1 - shrinkageKappa 1 q.1.1) ∂(globalLocalPosterior πLam πSig 1 1) <
      ∫ q, (q.2 - globalLocalBayesEstimator πLam πSig 1 1) ^ 2
        ∂(globalLocalPosterior πLam πSig 1 1) := by
  intro πLam πSig _ _
  have : IsProbabilityMeasure πLam :=
    isGlobalLocalScalePrior_horseshoe.isProbabilityMeasure_localScaleMeasure
  have : IsProbabilityMeasure πSig :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  let μ : Measure ((ℝ × ℝ) × ℝ) := globalLocalPosterior πLam πSig 1 1
  have hprior := isGlobalLocalScalePrior_horseshoe
  have hLam : ∀ᵐ v ∂πLam, 0 < v :=
    IsGlobalLocalScalePrior.ae_pos_localScaleMeasure (1 / 2) Real.pi⁻¹ horseshoeSlowlyVarying
  have hSig : ∀ᵐ s ∂πSig, 0 < s := ae_pos_expMeasure (1 / 2)
  have hZ : 0 < globalLocalPartitionZ πLam πSig 1 1 :=
    globalLocalPartitionZ_pos_of_ne_zero hLam hSig zero_lt_one one_ne_zero
  have hr_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hint_half : Integrable (fun s : ℝ ↦ s ^ (1 / 2 : ℝ)) πSig := by
    dsimp only [πSig]; rw [ProbabilityTheory.expMeasure]
    exact (integrable_rpow_gammaMeasure_iff zero_lt_one hr_pos (1 / 2 : ℝ)).mpr (by norm_num)
  have hint_neghalf : Integrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) πSig := by
    dsimp only [πSig]; rw [ProbabilityTheory.expMeasure]
    exact (integrable_rpow_gammaMeasure_iff zero_lt_one hr_pos (-(1 / 2 : ℝ))).mpr (by norm_num)
  have hsig_int : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
      q.1.2 * gaussianPDFReal q.2 (Real.toNNReal q.1.2) 1) (globalLocalParamPrior πLam πSig 1) := by
    have hm : Measurable fun q : (ℝ × ℝ) × ℝ ↦
        q.1.2 * gaussianPDFReal q.2 (Real.toNNReal q.1.2) 1 :=
      measurable_fst.snd.mul (measurable_uncurry_gaussianPDFReal.comp
        (measurable_snd.prodMk (measurable_fst.snd.real_toNNReal.prodMk measurable_const)))
    have hdom : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ (√(2 * Real.pi))⁻¹ * q.1.2 ^ (1 / 2 : ℝ))
        (globalLocalParamPrior πLam πSig 1) :=
      integrable_fst_globalLocalParamPrior
        (measurable_const.mul (measurable_snd.pow_const _))
        ((hint_half.comp_snd (μ := πLam)).const_mul _)
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_pos_globalLocalParamPrior hLam hSig 1] with q ⟨_, hq2⟩
    rw [Real.norm_of_nonneg (mul_nonneg hq2.le (gaussianPDFReal_nonneg _ _ _)),
      gaussianPDFReal_def, Real.coe_toNNReal _ hq2.le]
    dsimp only []
    have hsqrt : (√(2 * Real.pi * q.1.2))⁻¹ = (√(2 * Real.pi))⁻¹ * q.1.2 ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow q.1.2, mul_inv, ← Real.rpow_neg hq2.le]
    have hpow : q.1.2 * q.1.2 ^ (-(1 / 2 : ℝ)) = q.1.2 ^ (1 / 2 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one q.1.2]
      rw [← Real.rpow_add hq2]; congr 1; norm_num
    rw [hsqrt]
    calc q.1.2 * ((√(2 * Real.pi))⁻¹ * q.1.2 ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(1 - q.2) ^ 2 / (2 * q.1.2)))
        ≤ q.1.2 * ((√(2 * Real.pi))⁻¹ * q.1.2 ^ (-(1 / 2 : ℝ)) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) (by positivity)) hq2.le
      _ = (√(2 * Real.pi))⁻¹ * q.1.2 ^ (1 / 2 : ℝ) := by
          rw [mul_one, ← mul_assoc, mul_comm q.1.2, mul_assoc, hpow]
  have hL2 : MemLp (fun q : (ℝ × ℝ) × ℝ ↦ q.2) 2 μ := by
    refine (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr ?_
    dsimp only [μ]
    rw [globalLocalPosterior_apply_of_pos hZ,
      integrable_withDensity_iff (f := fun q : (ℝ × ℝ) × ℝ ↦
        ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) 1 /
          globalLocalPartitionZ πLam πSig 1 1))
        (((measurable_uncurry_gaussianPDFReal.comp (measurable_snd.prodMk
          (measurable_fst.snd.real_toNNReal.prodMk measurable_const))).div_const
          _).ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hprod_dom : Integrable (fun p : ℝ × ℝ ↦
        (globalLocalPartitionZ πLam πSig 1 1)⁻¹ *
          (4 * (√(2 * Real.pi))⁻¹ * (p.2 ^ (1 / 2 : ℝ) + 1 ^ 2 * p.2 ^ (-(1 / 2 : ℝ)))))
        (πLam.prod πSig) :=
      (((hint_half.add (hint_neghalf.const_mul (1 ^ 2))).const_mul
        (4 * (√(2 * Real.pi))⁻¹)).comp_snd (μ := πLam)).const_mul _
    have hdom : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
        (globalLocalPartitionZ πLam πSig 1 1)⁻¹ *
          (4 * (√(2 * Real.pi))⁻¹ * (q.1.2 ^ (1 / 2 : ℝ) + 1 ^ 2 * q.1.2 ^ (-(1 / 2 : ℝ)))))
        (globalLocalParamPrior πLam πSig 1) :=
      integrable_fst_globalLocalParamPrior
        (measurable_const.mul (measurable_const.mul
          ((measurable_snd.pow_const _).add (measurable_const.mul (measurable_snd.pow_const _)))))
        hprod_dom
    refine hdom.mono' ?_ ?_
    · exact ((measurable_snd.pow_const 2).mul
        (((measurable_uncurry_gaussianPDFReal.comp (measurable_snd.prodMk
          (measurable_fst.snd.real_toNNReal.prodMk measurable_const))).div_const
          _).ennreal_ofReal.ennreal_toReal)).aestronglyMeasurable
    · filter_upwards [ae_pos_globalLocalParamPrior hLam hSig 1] with q ⟨_, hq2⟩
      rw [ENNReal.toReal_ofReal (div_nonneg (gaussianPDFReal_nonneg _ _ _) hZ.le),
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg q.2)
          (div_nonneg (gaussianPDFReal_nonneg _ _ _) hZ.le)),
        div_eq_inv_mul, ← mul_assoc, mul_comm (q.2 ^ 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (sq_mul_gaussianPDFReal_le hq2 q.2 1) (inv_nonneg.mpr hZ.le)
  rw [integral_sub_globalLocalBayesEstimator_sq hLam hSig zero_lt_one hZ hsig_int hL2, one_pow,
    one_mul, lt_add_iff_pos_right]
  let g : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ 1 - shrinkageKappa 1 q.1.1
  have hg_meas : Measurable g :=
    measurable_const.sub ((measurable_const.add (measurable_fst.fst.mul_const (1 ^ 2))).inv)
  have hg_mem_L2 : MemLp g 2 μ := by
    refine memLp_of_bounded (a := 0) (b := 1) ?_ hg_meas.aestronglyMeasurable 2
    filter_upwards [ae_shrinkageKappa_mem_Icc_globalLocalPosterior hLam 1 1] with q ⟨hq0, hq1⟩
    exact ⟨by linarith, by linarith⟩
  refine lt_of_le_of_ne (variance_nonneg g μ) (fun hvar0 ↦ ?_)
  have hvar0' : Var[g; μ] = 0 := hvar0.symm
  have hint_sq : Integrable (fun ω ↦ (g ω - ∫ x, g x ∂μ) ^ 2) μ :=
    (hg_mem_L2.sub (memLp_const _)).integrable_sq
  rw [variance_eq_integral hg_meas.aemeasurable,
    integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq] at hvar0'
  have hae_prior : ∀ᵐ q ∂(globalLocalParamPrior πLam πSig 1), g q = μ[g] := by
    dsimp only [μ]
    rw [globalLocalPosterior_apply_of_pos hZ]
    dsimp only [μ] at hvar0'
    rw [Filter.EventuallyEq, globalLocalPosterior_apply_of_pos hZ,
      ae_withDensity_iff (f := fun q : (ℝ × ℝ) × ℝ ↦
        ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) 1 /
          globalLocalPartitionZ πLam πSig 1 1))
        (((measurable_uncurry_gaussianPDFReal.comp (measurable_snd.prodMk
          (measurable_fst.snd.real_toNNReal.prodMk measurable_const))).div_const
          _).ennreal_ofReal)] at hvar0'
    filter_upwards [hvar0', ae_pos_globalLocalParamPrior hLam hSig 1] with q hq ⟨_, hq2⟩
    have hlik_pos : (0 : ℝ≥0∞) < ENNReal.ofReal
        (gaussianPDFReal q.2 (Real.toNNReal q.1.2) 1 / globalLocalPartitionZ πLam πSig 1 1) :=
      ENNReal.ofReal_pos.mpr (div_pos (gaussianPDFReal_pos q.2 (Real.toNNReal q.1.2) 1
        (ne_of_gt (Real.toNNReal_pos.mpr hq2))) hZ)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by simpa only [Pi.zero_apply] using hq hlik_pos.ne'))
  have hS_meas : MeasurableSet {v : ℝ | 1 - shrinkageKappa 1 v = μ[g]} :=
    measurableSet_eq_fun
      (measurable_const.sub ((measurable_const.add (measurable_id.mul_const (1 ^ 2))).inv))
      measurable_const
  have hae_lam : ∀ᵐ v ∂πLam, 1 - shrinkageKappa 1 v = μ[g] := by
    have hprod_mem : ∀ᵐ p : ℝ × ℝ ∂(πLam.prod πSig),
        ∀ᵐ θ ∂(thetaPriorKernel 1 p), g (p, θ) = μ[g] := by
      rw [globalLocalParamPrior_def, Measure.ae_compProd_iff
        (measurableSet_eq_fun hg_meas measurable_const)] at hae_prior
      exact hae_prior
    have hp_eq : ∀ᵐ p : ℝ × ℝ ∂(πLam.prod πSig), 1 - shrinkageKappa 1 p.1 = μ[g] := by
      filter_upwards [hprod_mem] with p hp
      by_contra hne
      have hempty : ∀ᵐ θ ∂(thetaPriorKernel 1 p), False := by
        filter_upwards [hp] with θ hθ
        exact hne hθ
      simp [ae_iff] at hempty
    change ∀ᵐ p : ℝ × ℝ ∂(πLam.prod πSig),
      p.1 ∈ {v : ℝ | 1 - shrinkageKappa 1 v = μ[g]} at hp_eq
    rw [Measure.ae_prod_iff_ae_ae (measurable_fst hS_meas)] at hp_eq
    filter_upwards [hp_eq] with v hv
    by_contra hne
    have hempty : ∀ᵐ s ∂πSig, False := by
      filter_upwards [hv] with s hs
      exact hne hs
    simp [ae_iff] at hempty
  have hae_vol : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))), 1 - shrinkageKappa 1 v = μ[g] := by
    dsimp only [πLam] at hae_lam
    rw [localScaleMeasure_def, ae_withDensity_iff
      hprior.measurable_localScalePDFReal.ennreal_ofReal] at hae_lam
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hae_lam] with v hv hv0
    have hpdf_pos : (0 : ℝ≥0∞) < ENNReal.ofReal
        (localScalePDFReal (1 / 2) Real.pi⁻¹ horseshoeSlowlyVarying v) := by
      rw [ENNReal.ofReal_pos, localScalePDFReal_of_pos _ _ _ hv0]
      exact mul_pos (mul_pos hprior.K_pos (Real.rpow_pos_of_pos hv0 _)) (hprior.bounds v hv0).1
    exact hv hpdf_pos.ne'
  have h_ex1 : ∃ v₁ ∈ Ioo (0 : ℝ) 1, 1 - shrinkageKappa 1 v₁ = μ[g] := by
    have hpos_m : volume.restrict (Ioi (0 : ℝ)) (Ioo (0 : ℝ) 1) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr Ioo_subset_Ioi_self,
        Real.volume_Ioo]
      norm_num
    have hsub := ae_restrict_of_ae_restrict_of_subset (s := Ioo (0 : ℝ) 1) (t := Ioi (0 : ℝ))
      Ioo_subset_Ioi_self hae_vol
    have hnonempty : (Ioo (0 : ℝ) 1 ∩ {v | 1 - shrinkageKappa 1 v = μ[g]}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 : volume.restrict (Ioi (0 : ℝ)) (Ioo 0 1 ∩ {v | 1 - shrinkageKappa 1 v = μ[g]}) = 0 :=
        by rw [hempty, measure_empty]
      have h1 : volume.restrict (Ioi (0 : ℝ)) (Ioo 0 1) ≤
          volume.restrict (Ioi (0 : ℝ)) (Ioo 0 1 ∩ {v | 1 - shrinkageKappa 1 v = μ[g]}) +
          volume.restrict (Ioi (0 : ℝ)) (Ioo 0 1 \ {v | 1 - shrinkageKappa 1 v = μ[g]}) :=
        measure_le_inter_add_sdiff _ _ _
      have h2 : volume.restrict (Ioi (0 : ℝ)) (Ioo 0 1 \ {v | 1 - shrinkageKappa 1 v = μ[g]}) =
          0 := by
        rw [Measure.restrict_apply (measurableSet_Ioo.diff hS_meas)]
        have hsub2 : (Ioo (0 : ℝ) 1 \ {v | 1 - shrinkageKappa 1 v = μ[g]}) ∩ Ioi 0 ⊆
            {v ∈ Ioo (0 : ℝ) 1 | ¬(1 - shrinkageKappa 1 v = μ[g])} := fun v ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hsub
        simp only [not_imp] at hsub
        exact measure_mono_null hsub2 hsub
      rw [h0, h2, add_zero, nonpos_iff_eq_zero] at h1
      exact hpos_m h1
    exact hnonempty
  have h_ex2 : ∃ v₂ ∈ Ioi (1 : ℝ), 1 - shrinkageKappa 1 v₂ = μ[g] := by
    have hpos_m : volume.restrict (Ioi (0 : ℝ)) (Ioi (1 : ℝ)) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioi,
        Set.inter_eq_left.mpr (Ioi_subset_Ioi zero_le_one), Real.volume_Ioi]
      exact ENNReal.top_ne_zero
    have hsub := ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi zero_le_one) hae_vol
    have hnonempty : (Ioi (1 : ℝ) ∩ {v | 1 - shrinkageKappa 1 v = μ[g]}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 : volume.restrict (Ioi (0 : ℝ)) (Ioi 1 ∩ {v | 1 - shrinkageKappa 1 v = μ[g]}) = 0 :=
        by rw [hempty, measure_empty]
      have h1 : volume.restrict (Ioi (0 : ℝ)) (Ioi 1) ≤
          volume.restrict (Ioi (0 : ℝ)) (Ioi 1 ∩ {v | 1 - shrinkageKappa 1 v = μ[g]}) +
          volume.restrict (Ioi (0 : ℝ)) (Ioi 1 \ {v | 1 - shrinkageKappa 1 v = μ[g]}) :=
        measure_le_inter_add_sdiff _ _ _
      have h2 : volume.restrict (Ioi (0 : ℝ)) (Ioi 1 \ {v | 1 - shrinkageKappa 1 v = μ[g]}) =
          0 := by
        rw [Measure.restrict_apply (measurableSet_Ioi.diff hS_meas)]
        have hsub2 : (Ioi (1 : ℝ) \ {v | 1 - shrinkageKappa 1 v = μ[g]}) ∩ Ioi 0 ⊆
            {v ∈ Ioi (1 : ℝ) | ¬(1 - shrinkageKappa 1 v = μ[g])} := fun v ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at hsub
        simp only [not_imp] at hsub
        exact measure_mono_null hsub2 hsub
      rw [h0, h2, add_zero, nonpos_iff_eq_zero] at h1
      exact hpos_m h1
    exact hnonempty
  obtain ⟨v₁, ⟨hv₁0, hv₁1⟩, heq₁⟩ := h_ex1
  obtain ⟨v₂, hv₂1, heq₂⟩ := h_ex2
  rw [mem_Ioi] at hv₂1
  have hlt : 1 - shrinkageKappa 1 v₁ < 1 - shrinkageKappa 1 v₂ := by
    rw [shrinkageKappa_def, shrinkageKappa_def]
    have hinv : (1 + v₂ * 1 ^ 2)⁻¹ < (1 + v₁ * 1 ^ 2)⁻¹ :=
      (inv_lt_inv₀ (by positivity : (0 : ℝ) < 1 + v₂ * 1 ^ 2)
        (by positivity : (0 : ℝ) < 1 + v₁ * 1 ^ 2)).mpr (by linarith)
    linarith
  linarith

end OmittedPosteriorVariance

/-! ### 2. Omitted Constant `C` in Lemma 4 (`main.tex` lines 486 & 490) -/

section OmittedConstantLemIg1

/-- **Counterexample to the omitted constant `C` in Lemma 4 (`main.tex` lines 486 & 490)**:
under the genuine TPBN local-scale prior with `a = 1 / 2` and `b = 100000`
(`isGlobalLocalScalePrior_tpbn`) and the inverse-gamma error-variance prior
`inverseGammaMeasure 2 1` (`α = 2`, `β = 1`, `η = 1 / 4`, satisfying `0 < η < min a (1 / 2)`), at
`x = 0` and `τ = 3 / 4`, the posterior expectation `∫ q, (1 - shrinkageKappa τ q.1.1) ∂μ` strictly
exceeds the constant-free bound `τ ^ (2 * η) * Real.exp (α * x ^ 2 / (2 * β))`. -/
theorem erratum_lem_ig1_omitted_constant_counterexample :
    let a : ℝ := 1 / 2
    let b : ℝ := 100000
    let K : ℝ := tpbnNormConst a b
    let L : ℝ → ℝ := tpbnSlowlyVarying a b
    let πLam : Measure ℝ := localScaleMeasure a K L
    let πSig : Measure ℝ := inverseGammaMeasure 2 1
    have : IsProbabilityMeasure πLam :=
      (isGlobalLocalScalePrior_tpbn (a := a) (b := b) (by norm_num)
        (by norm_num)).isProbabilityMeasure_localScaleMeasure
    have : IsProbabilityMeasure πSig :=
      isProbabilityMeasure_inverseGammaMeasure (by norm_num) (by norm_num)
    ∃ τ ∈ Ioo (0 : ℝ) 1,
      τ ^ (2 * (1 / 4 : ℝ)) * Real.exp (2 * (0 : ℝ) ^ 2 / (2 * 1)) <
        ∫ q, (1 - shrinkageKappa τ q.1.1) ∂(globalLocalPosterior πLam πSig τ 0) := by
  intro a b K L πLam πSig _ _
  have hprior : IsGlobalLocalScalePrior a K 1 L :=
    isGlobalLocalScalePrior_tpbn (a := a) (b := b) (by norm_num) (by norm_num)
  have : IsProbabilityMeasure πLam := hprior.isProbabilityMeasure_localScaleMeasure
  have : IsProbabilityMeasure πSig :=
    isProbabilityMeasure_inverseGammaMeasure (by norm_num) (by norm_num)
  refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hτ0 : (0 : ℝ) < 3 / 4 := by norm_num
  have hlhs_lt : (3 / 4 : ℝ) ^ (2 * (1 / 4 : ℝ)) *
      Real.exp (2 * (0 : ℝ) ^ 2 / (2 * 1)) < 7 / 8 := by
    have hexp1 : Real.exp (2 * (0 : ℝ) ^ 2 / (2 * 1)) = 1 := by norm_num
    rw [hexp1, mul_one, show (2 : ℝ) * (1 / 4 : ℝ) = (1 / 2 : ℝ) by norm_num,
      ← Real.sqrt_eq_rpow]
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hm_h : Measurable fun v : ℝ ↦ 1 - shrinkageKappa (3 / 4) v :=
    measurable_const.sub ((measurable_const.add (measurable_id.mul_const ((3 / 4 : ℝ) ^ 2))).inv)
  have hh_bd : ∀ v > 0, |1 - shrinkageKappa (3 / 4) v| ≤ 1 := fun v hv ↦ by
    rw [abs_of_nonneg (one_sub_shrinkageKappa_nonneg _ hv.le)]
    exact one_sub_shrinkageKappa_le_one _ hv.le
  rw [integral_fst_globalLocalPosterior_inverseGamma hprior (by norm_num) (by norm_num) hτ0 0
    hm_h (B := 1) hh_bd]
  let f : ℝ → ℝ := fun v ↦ igLikelihoodFactor 2 1 (3 / 4) 0 v * v ^ (-a - 1) * L v
  have hint_f : IntegrableOn f (Ioi 0) :=
    integrableOn_igLikelihoodFactor_mul_prior hprior (by norm_num) (by norm_num) (3 / 4) 0
  have hint_num : IntegrableOn (fun v : ℝ ↦ (1 - shrinkageKappa (3 / 4) v) * f v) (Ioi 0) := by
    refine hint_f.mono' (hm_h.aestronglyMeasurable.mul hint_f.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := hv
    have hf_nn : 0 ≤ f v := mul_nonneg (mul_nonneg (igLikelihoodFactor_pos (by norm_num) hv_pos).le
      (Real.rpow_nonneg hv_pos.le _)) (hprior.bounds v hv_pos).1.le
    rw [Real.norm_of_nonneg (mul_nonneg (one_sub_shrinkageKappa_nonneg _ hv_pos.le) hf_nn)]
    exact mul_le_of_le_one_left hf_nn (one_sub_shrinkageKappa_le_one _ hv_pos.le)
  have hsplit_union : Ioc (0 : ℝ) 16 ∪ Ioi 16 = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by norm_num)
  let D₀ : ℝ := ∫ v in Ioc (0 : ℝ) 16, f v
  let D₁ : ℝ := ∫ v in Ioi (16 : ℝ), f v
  have hD_split : ∫ v in Ioi (0 : ℝ), f v = D₀ + D₁ := by
    rw [← hsplit_union]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_f.mono_set Ioc_subset_Ioi_self) (hint_f.mono_set (Ioi_subset_Ioi (by norm_num)))
  have hnum_ge : (9 / 10 : ℝ) * D₁ ≤
      ∫ v in Ioi (0 : ℝ), (1 - shrinkageKappa (3 / 4) v) * f v := by
    have hnum_split : ∫ v in Ioi (0 : ℝ), (1 - shrinkageKappa (3 / 4) v) * f v =
        (∫ v in Ioc (0 : ℝ) 16, (1 - shrinkageKappa (3 / 4) v) * f v) +
        ∫ v in Ioi (16 : ℝ), (1 - shrinkageKappa (3 / 4) v) * f v := by
      rw [← hsplit_union]
      exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint_num.mono_set Ioc_subset_Ioi_self) (hint_num.mono_set (Ioi_subset_Ioi (by norm_num)))
    have h0_nn : 0 ≤ ∫ v in Ioc (0 : ℝ) 16, (1 - shrinkageKappa (3 / 4) v) * f v := by
      refine setIntegral_nonneg measurableSet_Ioc fun v ⟨hv0, _⟩ ↦ ?_
      have hf_nn : 0 ≤ f v := mul_nonneg (mul_nonneg (igLikelihoodFactor_pos (by norm_num) hv0).le
        (Real.rpow_nonneg hv0.le _)) (hprior.bounds v hv0).1.le
      exact mul_nonneg (one_sub_shrinkageKappa_nonneg _ hv0.le) hf_nn
    have h1_ge : (9 / 10 : ℝ) * D₁ ≤
        ∫ v in Ioi (16 : ℝ), (1 - shrinkageKappa (3 / 4) v) * f v := by
      dsimp only [D₁]; rw [← integral_const_mul]
      refine setIntegral_mono_on ((hint_f.mono_set (Ioi_subset_Ioi (by norm_num))).const_mul _)
        (hint_num.mono_set (Ioi_subset_Ioi (by norm_num))) measurableSet_Ioi fun v hv ↦ ?_
      have hv16 : 16 < v := hv
      have hv0 : 0 < v := by linarith
      have hf_nn : 0 ≤ f v := mul_nonneg (mul_nonneg (igLikelihoodFactor_pos (by norm_num) hv0).le
        (Real.rpow_nonneg hv0.le _)) (hprior.bounds v hv0).1.le
      have hk_ge : 9 / 10 ≤ 1 - shrinkageKappa (3 / 4) v := by
        rw [one_sub_shrinkageKappa (by positivity), le_div_iff₀ (by positivity)]
        linarith
      exact mul_le_mul_of_nonneg_right hk_ge hf_nn
    linarith
  have hD₀_nn : 0 ≤ D₀ := setIntegral_nonneg measurableSet_Ioc fun v ⟨hv0, _⟩ ↦
    mul_nonneg (mul_nonneg (igLikelihoodFactor_pos (by norm_num) hv0).le
      (Real.rpow_nonneg hv0.le _)) (hprior.bounds v hv0).1.le
  have hD₀_le : D₀ ≤ 1 / 10 ^ 10 := by
    have hpt_D₀ : ∀ v ∈ Ioc (0 : ℝ) 16, f v ≤ 16 * (16 / 17 : ℝ) ^ (99999 : ℕ) / 16 := by
      intro v ⟨hv0, hv16⟩
      dsimp only [f, L, a, b]
      rw [tpbnSlowlyVarying_of_pos _ _ hv0]
      have hfac_le : igLikelihoodFactor 2 1 (3 / 4) 0 v ≤ 1 :=
        igLikelihoodFactor_le_one (by norm_num) (by norm_num) hv0
      have hv1_pos : 0 < v + 1 := by linarith
      have hratio_pos : 0 < v / (v + 1) := div_pos hv0 hv1_pos
      have hratio_le : v / (v + 1) ≤ 16 / 17 := by
        rw [div_le_div_iff₀ hv1_pos (by norm_num)]; linarith
      have hL_eq : (1 + v⁻¹) ^ (-(1 / 2 : ℝ) - 100000) =
          (v / (v + 1)) ^ (3 / 2 : ℝ) * (v / (v + 1)) ^ (99999 : ℕ) := by
        have hinv_eq : (1 + v⁻¹)⁻¹ = v / (v + 1) := by field_simp [hv0.ne']
        rw [show -(1 / 2 : ℝ) - 100000 = -((3 / 2 : ℝ) + (99999 : ℕ)) by norm_num,
          Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), hinv_eq,
          Real.rpow_add hratio_pos, Real.rpow_natCast]
      have h_cancel : v ^ (-(1 / 2 : ℝ) - 1) * (v / (v + 1)) ^ (3 / 2 : ℝ) ≤ 1 := by
        rw [Real.div_rpow hv0.le hv1_pos.le, show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num,
          ← mul_div_assoc, ← Real.rpow_add hv0, neg_add_cancel, Real.rpow_zero,
          one_div, ← Real.rpow_neg hv1_pos.le]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have hpow99 : (v / (v + 1)) ^ (99999 : ℕ) ≤ (16 / 17 : ℝ) ^ (99999 : ℕ) :=
        pow_le_pow_left₀ hratio_pos.le hratio_le 99999
      have h1 : igLikelihoodFactor 2 1 (3 / 4) 0 v * v ^ (-(1 / 2 : ℝ) - 1) *
          (1 + v⁻¹) ^ (-(1 / 2 : ℝ) - 100000) ≤ (16 / 17 : ℝ) ^ (99999 : ℕ) := by
        rw [hL_eq]
        calc igLikelihoodFactor 2 1 (3 / 4) 0 v * v ^ (-(1 / 2 : ℝ) - 1) *
              ((v / (v + 1)) ^ (3 / 2 : ℝ) * (v / (v + 1)) ^ (99999 : ℕ))
            = igLikelihoodFactor 2 1 (3 / 4) 0 v *
                (v ^ (-(1 / 2 : ℝ) - 1) * (v / (v + 1)) ^ (3 / 2 : ℝ)) *
                (v / (v + 1)) ^ (99999 : ℕ) := by ring
          _ ≤ 1 * 1 * (16 / 17 : ℝ) ^ (99999 : ℕ) :=
              mul_le_mul (mul_le_mul hfac_le h_cancel (by positivity) zero_le_one) hpow99
                (pow_nonneg hratio_pos.le _) (by norm_num)
          _ = (16 / 17 : ℝ) ^ (99999 : ℕ) := by simp only [one_mul]
      have h16_eq : 16 * (16 / 17 : ℝ) ^ (99999 : ℕ) / 16 = (16 / 17 : ℝ) ^ (99999 : ℕ) :=
        mul_div_cancel_left₀ _ (by norm_num)
      exact h1.trans_eq h16_eq.symm
    have hpow_tiny : 16 * (16 / 17 : ℝ) ^ (99999 : ℕ) ≤ 1 / 10 ^ 10 := by
      have h12 : (16 / 17 : ℝ) ^ (12 : ℕ) ≤ 1 / 2 := by norm_num
      have h120 : (16 / 17 : ℝ) ^ (120 : ℕ) ≤ (1 / 2 : ℝ) ^ (10 : ℕ) := by
        rw [show (120 : ℕ) = 12 * 10 by norm_num, pow_mul]
        exact pow_le_pow_left₀ (by positivity) h12 10
      have h480 : (16 / 17 : ℝ) ^ (480 : ℕ) ≤ (1 / 2 : ℝ) ^ (40 : ℕ) := by
        calc (16 / 17 : ℝ) ^ (480 : ℕ) = ((16 / 17 : ℝ) ^ (120 : ℕ)) ^ (4 : ℕ) := by
              rw [← pow_mul]
          _ ≤ ((1 / 2 : ℝ) ^ (10 : ℕ)) ^ (4 : ℕ) := pow_le_pow_left₀ (by positivity) h120 4
          _ = (1 / 2 : ℝ) ^ (40 : ℕ) := by rw [← pow_mul]
      have h99999 : (16 / 17 : ℝ) ^ (99999 : ℕ) ≤ (16 / 17 : ℝ) ^ (480 : ℕ) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hnum_final : 16 * (1 / 2 : ℝ) ^ (40 : ℕ) ≤ 1 / 10 ^ 10 := by norm_num
      calc 16 * (16 / 17 : ℝ) ^ (99999 : ℕ)
          ≤ 16 * (16 / 17 : ℝ) ^ (480 : ℕ) := mul_le_mul_of_nonneg_left h99999 (by norm_num)
        _ ≤ 16 * (1 / 2 : ℝ) ^ (40 : ℕ) := mul_le_mul_of_nonneg_left h480 (by norm_num)
        _ ≤ 1 / 10 ^ 10 := hnum_final
    calc D₀ ≤ ∫ _ in Ioc (0 : ℝ) 16, 16 * (16 / 17 : ℝ) ^ (99999 : ℕ) / 16 :=
          setIntegral_mono_on (hint_f.mono_set Ioc_subset_Ioi_self)
            (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioc hpt_D₀
      _ = 16 * (16 / 17 : ℝ) ^ (99999 : ℕ) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
          norm_num
      _ ≤ 1 / 10 ^ 10 := hpow_tiny
  have hD₁_ge : 1 / 5000000 ≤ D₁ := by
    have hsub_box : Ioc (100000 : ℝ) 200000 ⊆ Ioi 16 := fun _ ⟨h1, _⟩ ↦ by rw [mem_Ioi]; linarith
    have hbox_le : ∫ v in Ioc (100000 : ℝ) 200000, f v ≤ D₁ :=
      setIntegral_mono_set (hint_f.mono_set (Ioi_subset_Ioi (by norm_num)))
        (ae_of_all _ fun v ↦ by
          by_cases hv0 : 0 < v
          · exact mul_nonneg (mul_nonneg (igLikelihoodFactor_pos (by norm_num) hv0).le
              (Real.rpow_nonneg hv0.le _)) (hprior.bounds v hv0).1.le
          · dsimp only [f]; rw [igLikelihoodFactor_def]
            have hL0 : L v = 0 := by
              dsimp only [L]; rw [tpbnSlowlyVarying_def]; simp [hv0]
            simp [hL0])
        (ae_of_all _ fun _ hv ↦ hsub_box hv)
    have hbern : (1 / 8 : ℝ) ≤ (100000 / 100001 : ℝ) ^ (100001 : ℕ) := by
      have h50 : (1 / 2 : ℝ) ≤ (100000 / 100001 : ℝ) ^ (50000 : ℕ) := by
        have hb1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ -(1 / 100001 : ℝ)) 50000
        norm_num at hb1
        exact (by norm_num : (1 / 2 : ℝ) ≤ 50001 / 100001).trans hb1
      have h100 : (1 / 4 : ℝ) ≤ ((100000 / 100001 : ℝ) ^ (50000 : ℕ)) ^ 2 := by
        calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
          _ ≤ ((100000 / 100001 : ℝ) ^ (50000 : ℕ)) ^ 2 :=
              pow_le_pow_left₀ (by norm_num) h50 2
      calc (1 / 8 : ℝ) = (1 / 4 : ℝ) * (1 / 2 : ℝ) := by norm_num
        _ ≤ ((100000 / 100001 : ℝ) ^ (50000 : ℕ)) ^ 2 * (100000 / 100001 : ℝ) :=
            mul_le_mul h100 (by norm_num) (by norm_num) (by positivity)
        _ = (100000 / 100001 : ℝ) ^ (100001 : ℕ) := by rw [← pow_mul, ← pow_succ]
    have hpt_box : ∀ v ∈ Ioc (100000 : ℝ) 200000, 1 / 500000000000 ≤ f v := by
      intro v ⟨hv_lo, hv_hi⟩
      have hv0 : 0 < v := by linarith
      dsimp only [f, L, a, b]
      rw [igLikelihoodFactor_def, tpbnSlowlyVarying_of_pos _ _ hv0]
      have hlik_ge : 1 / 500 ≤ (1 + v * (3 / 4 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) *
          (1 + (0 : ℝ) ^ 2 / (2 * 1 * (1 + v * (3 / 4 : ℝ) ^ 2))) ^ (-2 - 1 / 2 : ℝ) := by
        have h0_one :
            (1 + (0 : ℝ) ^ 2 / (2 * 1 * (1 + v * (3 / 4 : ℝ) ^ 2))) ^ (-2 - 1 / 2 : ℝ) = 1 := by
          norm_num
        rw [h0_one, mul_one, Real.rpow_neg (by positivity)]
        have hbase : 1 + v * (3 / 4 : ℝ) ^ 2 ≤ (500 : ℝ) ^ (2 : ℕ) := by linarith
        have hrpow : (1 + v * (3 / 4 : ℝ) ^ 2) ^ (1 / 2 : ℝ) ≤ 500 := by
          calc (1 + v * (3 / 4 : ℝ) ^ 2) ^ (1 / 2 : ℝ)
              ≤ ((500 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hbase (by norm_num)
            _ = 500 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hrpow
      have hpow_ge : 1 / 125000000 ≤ v ^ (-(1 / 2 : ℝ) - 1) := by
        rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hv0.le]
        have hv_sq : v ≤ (500 : ℝ) ^ (2 : ℕ) := by linarith
        have hrpow : v ^ (3 / 2 : ℝ) ≤ 125000000 := by
          calc v ^ (3 / 2 : ℝ) ≤ ((500 : ℝ) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow hv0.le hv_sq (by norm_num)
            _ = 125000000 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos hv0 _) hrpow
      have hL_ge : (1 / 8 : ℝ) ≤ (1 + v⁻¹) ^ (-(1 / 2 : ℝ) - 100000) := by
        have hinv_le : 1 + v⁻¹ ≤ 100001 / 100000 := by
          have : v⁻¹ ≤ 1 / 100000 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
          linarith
        rw [show -(1 / 2 : ℝ) - 100000 = -(100000 + 1 / 2 : ℝ) by norm_num,
          Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
        have hbase_ge : 100000 / 100001 ≤ (1 + v⁻¹)⁻¹ := by
          have := inv_anti₀ (by positivity) hinv_le
          linarith [show (100001 / 100000 : ℝ)⁻¹ = 100000 / 100001 by norm_num]
        have hpow_le : (100000 / 100001 : ℝ) ^ (100001 : ℕ) ≤
            ((1 + v⁻¹)⁻¹) ^ (100000 + 1 / 2 : ℝ) := by
          calc (100000 / 100001 : ℝ) ^ (100001 : ℕ)
              = (100000 / 100001 : ℝ) ^ ((100001 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
            _ ≤ (100000 / 100001 : ℝ) ^ (100000 + 1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
            _ ≤ ((1 + v⁻¹)⁻¹) ^ (100000 + 1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by norm_num) hbase_ge (by norm_num)
        exact hbern.trans hpow_le
      calc (1 / 500000000000 : ℝ) = (1 / 500) * (1 / 125000000) * (1 / 8) := by norm_num
        _ ≤ _ := mul_le_mul (mul_le_mul hlik_ge hpow_ge (by norm_num) (by positivity))
            hL_ge (by norm_num) (by positivity)
    have hint_box : (1 / 5000000 : ℝ) ≤ ∫ v in Ioc (100000 : ℝ) 200000, f v := by
      calc (1 / 5000000 : ℝ) = ∫ _ in Ioc (100000 : ℝ) 200000, (1 / 500000000000 : ℝ) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
            norm_num
        _ ≤ ∫ v in Ioc (100000 : ℝ) 200000, f v :=
            setIntegral_mono_on
              (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
              (hint_f.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num))))
              measurableSet_Ioc hpt_box
    exact hint_box.trans hbox_le
  have hD_pos : 0 < D₀ + D₁ := by linarith
  have hfrac_gt : 7 / 8 < (∫ v in Ioi (0 : ℝ), (1 - shrinkageKappa (3 / 4) v) * f v) /
      (∫ v in Ioi (0 : ℝ), f v) := by
    rw [hD_split, lt_div_iff₀ hD_pos]
    linarith
  simpa only [f, mul_assoc] using hlhs_lt.trans hfrac_gt

end OmittedConstantLemIg1

/-! ### 3. Reversed Power Inequality `τ_n^{2η} ≤ τ_n` (`main.tex` lines 125 & 378) -/

section ReversedPowerThmExp1

/-- Counterexample to `τ ^ (2 * η) ≤ τ` (`main.tex` lines 125 and 378):
whenever `τ ∈ Ioo (0 : ℝ) 1` and `η < 1 / 2`, we have `2 * η < 1` and strictly
`τ < τ ^ (2 * η)`. -/
theorem erratum_thm_exp1_reversed_power_counterexample {τ η : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hη1 : η < 1 / 2) :
    τ < τ ^ (2 * η) := by
  calc τ = τ ^ (1 : ℝ) := (Real.rpow_one τ).symm
    _ < τ ^ (2 * η) := Real.rpow_lt_rpow_of_exponent_gt hτ0 hτ1 (by linarith)

end ReversedPowerThmExp1

/-! ### 4. Tail Moment Decay under Large Signal Mean `θ₀ = b` (`main.tex` line 708) -/

section TailMomentThmIg1

/-- Counterexample to the Gaussian tail moment bound
`E_{θ₀, 1}[|X|^{2a - 2α + 2} 1_{|X| > b}] = O(b^{2(a - α + 1)} exp(-b^2 / 2))` at `θ₀ = b`
(`main.tex` line 708, proof of Theorem 3): for `a = 1 / 2`, `α = 2` (so `2 * a - 2 * α + 2 = -1`)
and every `b ≥ 1`, under `X ~ N(b, 1)` the event `X ∈ Ioo b (b + 1)` has constant positive
probability `c₀ = ∫ x in Ioo 0 1, gaussianPDFReal 0 1 x > 0`, yielding the lower bound
`(c₀ / 2) * b ^ (-1 : ℝ) ≤ ∫ x in {x | b < |x|}, |x| ^ (2 * (1 / 2 : ℝ) - 2 * 2 + 2)
∂(gaussianReal b 1)`, which decays algebraically as `Θ(b⁻¹)` rather than exponentially as
`O(b⁻¹ exp(-b² / 2))`. -/
theorem erratum_thm_ig1_tail_moment_counterexample :
    ∃ c₀ > 0, ∀ b : ℝ, 1 ≤ b →
      (c₀ / 2) * b ^ (-1 : ℝ) ≤
        ∫ x in {x : ℝ | b < |x|}, |x| ^ (2 * (1 / 2 : ℝ) - 2 * 2 + 2)
          ∂(gaussianReal b 1) := by
  let c₀ : ℝ := ∫ x in Ioo (0 : ℝ) 1, gaussianPDFReal 0 1 x
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg 0 1 x)
      (integrable_gaussianPDFReal 0 1).integrableOn]
    have hsupp : Function.support (gaussianPDFReal 0 1) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      ext x
      simp only [mem_inter_iff, Function.mem_support]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(gaussianPDFReal_pos 0 1 x one_ne_zero).ne', h⟩⟩
    rw [hsupp, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  refine ⟨c₀, hc₀_pos, fun b hb ↦ ?_⟩
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hexp_eq : (2 * (1 / 2 : ℝ) - 2 * 2 + 2 : ℝ) = -1 := by norm_num
  rw [hexp_eq]
  have htail_meas : MeasurableSet {x : ℝ | b < |x|} :=
    measurableSet_lt measurable_const measurable_norm
  have hsub : Ioo b (b + 1) ⊆ {x : ℝ | b < |x|} := fun x hx ↦
    hx.1.trans_le (le_abs_self x)
  have hint_tail : IntegrableOn (fun x : ℝ ↦ |x| ^ (-1 : ℝ)) {x : ℝ | b < |x|}
      (gaussianReal b 1) := by
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top _ _))
      (measurable_norm.pow_const (-1 : ℝ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem htail_meas] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (hb.trans (le_of_lt hx)) (by norm_num : (-1 : ℝ) ≤ 0)
  have hmeas_eq : (gaussianReal b 1).real (Ioo b (b + 1)) = c₀ := by
    rw [measureReal_def, gaussianReal_of_var_ne_zero b one_ne_zero,
      withDensity_apply _ measurableSet_Ioo]
    simp only [gaussianPDF]
    rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_gaussianPDFReal b 1).integrableOn
        (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg b 1 x),
      ENNReal.toReal_ofReal
        (setIntegral_nonneg measurableSet_Ioo fun x _ ↦ gaussianPDFReal_nonneg b 1 x),
      ← integral_indicator measurableSet_Ioo,
      ← integral_add_left_eq_self (fun x ↦ (Ioo b (b + 1)).indicator (gaussianPDFReal b 1) x) b]
    have hind_eq : (fun t : ℝ ↦ (Ioo b (b + 1)).indicator (gaussianPDFReal b 1) (b + t)) =
        (Ioo (0 : ℝ) 1).indicator (gaussianPDFReal 0 1) := by
      ext t
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · have hbt : b + t ∈ Ioo b (b + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simp [ht, hbt, gaussianPDFReal_def]
      · have hbt : b + t ∉ Ioo b (b + 1) := fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩
        simp [ht, hbt]
    rw [hind_eq, integral_indicator measurableSet_Ioo]
  have hpt_on : ∀ x ∈ Ioo b (b + 1), (2 * b)⁻¹ ≤ |x| ^ (-1 : ℝ) := by
    intro x ⟨hx1, hx2⟩
    have hx0 : 0 < x := hb0.trans hx1
    rw [abs_of_pos hx0, Real.rpow_neg_one]
    exact inv_anti₀ hx0 (by linarith)
  calc (c₀ / 2) * b ^ (-1 : ℝ)
      = (2 * b)⁻¹ * (gaussianReal b 1).real (Ioo b (b + 1)) := by
          rw [hmeas_eq, Real.rpow_neg_one]; field_simp [hb0.ne']
    _ = ∫ _ in Ioo b (b + 1), (2 * b)⁻¹ ∂(gaussianReal b 1) := by
          rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in Ioo b (b + 1), |x| ^ (-1 : ℝ) ∂(gaussianReal b 1) :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            (hint_tail.mono_set hsub) measurableSet_Ioo hpt_on
    _ ≤ ∫ x in {x : ℝ | b < |x|}, |x| ^ (-1 : ℝ) ∂(gaussianReal b 1) :=
          setIntegral_mono_set hint_tail
            (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg x) _)
            (Filter.Eventually.of_forall hsub)

end TailMomentThmIg1

end Papers.arxiv_2607_29498
