module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rhitankar Bandyopadhyay and Malay Ghosh,
"Asymptotic Minimax Estimation under Global--Local Priors", arXiv:2607.29498 (v1),
https://arxiv.org/abs/2607.29498. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2607_29498.Model
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.InverseGaussian.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.Jacobian.OneDim

/-!
# Exponential Prior Marginalization and Posterior Shrinkage Lemmas

This module formalizes the marginalization of the exponential error-variance prior
$\sigma^2 \sim \mathrm{Exp}(1/2)$, the resulting exact posterior
expectation formula for functions of $\lambda^2$, and Lemmas 1--3 of `arXiv:2607.29498v1`
("Asymptotic Minimax Estimation
under Global--Local Priors" by Rhitankar Bandyopadhyay and Malay Ghosh).

## Main declarations

- **Marginalization over $\sigma^2 \sim \mathrm{Exp}(1/2)$**:
  `isProbabilityMeasure_exp_half`, `integral_exponentialPDFReal_mul_gaussianPDFReal`,
  `integral_expMeasure_gaussianPDFReal`, `integrable_gaussianPDFReal_globalLocalParamPrior_exp`,
  `globalLocalPartitionZ_exp_pos`, `integral_shrinkage_globalLocalPosterior_exp`.
- **Posterior shrinkage bounds**:
  `lem_exp1`, `lem_exp2`, `lem_exp3`.

## Source correspondence

Read against `main.tex` (`arXiv:2607.29498v1`, Section 4):

- Eq.: `integral_exponentialPDFReal_mul_gaussianPDFReal`,
  `integral_expMeasure_gaussianPDFReal`, `integral_shrinkage_globalLocalPosterior_exp`.
- Lemma 1 (`\label{lem:exp1}`, `\label{eq:l1-exp-2}`--`\label{eq:l1-exp-4}`): `lem_exp1`.
- Lemma 2: `lem_exp2`.
- Lemma 3 (`\label{lem:exp3}`, `\label{eq:l3-exp-1}`--`\label{eq:l3-exp-3}`): `lem_exp3`.
-/

public section
noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2607_29498

/-- `expMeasure (1 / 2)` is a probability measure. -/
lemma isProbabilityMeasure_exp_half : IsProbabilityMeasure (expMeasure (1 / 2)) :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)

attribute [local instance] isProbabilityMeasure_exp_half
variable {a K M : ℝ} {L : ℝ → ℝ}

/-! ### 1. Marginalization over the Exponential Variance Prior -/
section ExponentialMarginal
/-- Pointwise evaluation of `exponentialPDFReal (1 / 2)` for `s ≥ 0`. -/
private lemma exponentialPDFReal_half_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    exponentialPDFReal (1 / 2) s = (1 / 2) * Real.exp (-(1 / 2 * s)) := by
  have h := exponentialPDF_eq (1 / 2) s
  simp only [hs, ↓reduceIte] at h
  change ENNReal.ofReal (exponentialPDFReal (1 / 2) s) = _ at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (exponentialPDFReal_nonneg (by norm_num) s) (by positivity)).mp h
/-- Pointwise evaluation of `exponentialPDFReal (1 / 2)` for `s < 0`. -/
private lemma exponentialPDFReal_half_of_neg {s : ℝ} (hs : s < 0) :
    exponentialPDFReal (1 / 2) s = 0 := by
  have h := exponentialPDF_eq (1 / 2) s
  simp only [not_le.mpr hs, ↓reduceIte] at h
  change ENNReal.ofReal (exponentialPDFReal (1 / 2) s) = ENNReal.ofReal 0 at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (exponentialPDFReal_nonneg (by norm_num) s) le_rfl).mp h

/-- Pointwise change-of-variables identity (`z = s⁻¹`) relating the exponential-Gaussian integrand
to the inverse Gaussian density `inverseGaussianPDFReal (w / |x|) 1 z` for `x ≠ 0`. -/
private lemma exp_gaussian_inv_eq_inverseGaussianPDFReal {w x z : ℝ}
    (hw : 0 < w) (hx : x ≠ 0) (hz : 0 < z) :
    z ^ (-2 : ℝ) *
        (exponentialPDFReal (1 / 2) z⁻¹ *
          gaussianPDFReal 0 (Real.toNNReal (z⁻¹ * w ^ 2)) x) =
      ((2 * w)⁻¹ * Real.exp (-|x| / w)) *
        inverseGaussianPDFReal (w / |x|) 1 z := by
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hμ : 0 < w / |x| := div_pos hw hx_pos
  have hz_inv : 0 < z⁻¹ := inv_pos.mpr hz
  have hvar : 0 < z⁻¹ * w ^ 2 := by positivity
  have hz_rpow : z ^ (-2 : ℝ) = (z ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz.le, Real.rpow_natCast]
  rw [hz_rpow, exponentialPDFReal_half_of_nonneg hz_inv.le, gaussianPDFReal_def,
    Real.coe_toNNReal _ hvar.le, inverseGaussianPDFReal_of_pos hμ zero_lt_one hz]
  have hsqrt : (z ^ 2)⁻¹ * ((√(2 * π * (z⁻¹ * w ^ 2)))⁻¹) =
      w⁻¹ * √(1 / (2 * π * z ^ 3)) := by
    have h1 : 2 * π * (z⁻¹ * w ^ 2) = w ^ 2 * (2 * π * z⁻¹) := by ring
    have h2 : √(2 * π * (z⁻¹ * w ^ 2)) = w * √(2 * π * z⁻¹) := by
      rw [h1, Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw.le]
    have h3 : (z ^ 2)⁻¹ * (√(2 * π * z⁻¹))⁻¹ = √(1 / (2 * π * z ^ 3)) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
      have h4 : √(2 * π * z ^ 3) = z ^ 2 * √(2 * π * z⁻¹) := by
        have h4a : 2 * π * z ^ 3 = (z ^ 2) ^ 2 * (2 * π * z⁻¹) := by field_simp [hz.ne']
        rw [h4a, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg z)]
      rw [h4, mul_inv, mul_comm (z ^ 2)⁻¹]
    rw [h2, mul_inv, ← mul_assoc, mul_comm (z ^ 2)⁻¹ w⁻¹, mul_assoc, h3]
  have hexp : Real.exp (-(1 / 2 * z⁻¹)) * Real.exp (-(x - 0) ^ 2 / (2 * (z⁻¹ * w ^ 2))) =
      Real.exp (-|x| / w) * Real.exp (-(1 * (z - w / |x|) ^ 2) / (2 * (w / |x|) ^ 2 * z)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
    field_simp [hz.ne', hw.ne', hx_pos.ne']
    nlinarith [hx2]
  calc (z ^ 2)⁻¹ * (1 / 2 * Real.exp (-(1 / 2 * z⁻¹)) *
          ((√(2 * π * (z⁻¹ * w ^ 2)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (z⁻¹ * w ^ 2)))))
      = (1 / 2) * ((z ^ 2)⁻¹ * (√(2 * π * (z⁻¹ * w ^ 2)))⁻¹) *
          (Real.exp (-(1 / 2 * z⁻¹)) * Real.exp (-(x - 0) ^ 2 / (2 * (z⁻¹ * w ^ 2)))) := by ring
    _ = (1 / 2) * (w⁻¹ * √(1 / (2 * π * z ^ 3))) *
          (Real.exp (-|x| / w) *
            Real.exp (-(1 * (z - w / |x|) ^ 2) / (2 * (w / |x|) ^ 2 * z))) := by
        rw [hsqrt, hexp]
    _ = (2 * w)⁻¹ * Real.exp (-|x| / w) *
          (√(1 / (2 * π * z ^ 3)) *
            Real.exp (-(1 * (z - w / |x|) ^ 2) / (2 * (w / |x|) ^ 2 * z))) := by ring

/-- Helper: set integral of a function vanishing identically on a set is `0`. -/
private lemma setIntegral_zero_of_forall_mem {s : Set ℝ} {g : ℝ → ℝ}
    (hg : ∀ x ∈ s, g x = 0) : ∫ x in s, g x = 0 :=
  setIntegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ by
    by_cases hx : x ∈ s
    · simp [hg x hx]
    · simp [hx])

/-- Marginalization over $\sigma^2 \sim \mathrm{Exp}(1/2)$:
for $v > 0$, $\tau > 0$, and $x \in \mathbb{R}$,
$\int \mathrm{exponentialPDFReal}(1/2)(s) \cdot \mathrm{gaussianPDFReal}(0, s(1 + v\tau^2))(x)\,ds =
  (2 \sqrt{1 + v \tau^2})^{-1} \exp(-|x| / \sqrt{1 + v \tau^2})$. -/
theorem integral_exponentialPDFReal_mul_gaussianPDFReal {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ)
    (x : ℝ) :
    ∫ s, exponentialPDFReal (1 / 2) s *
        gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x =
      (2 * √(1 + v * τ ^ 2))⁻¹ * Real.exp (-|x| / √(1 + v * τ ^ 2)) := by
  set w := √(1 + v * τ ^ 2)
  have h1vτ : 0 < 1 + v * τ ^ 2 := by positivity
  have hw : 0 < w := Real.sqrt_pos.mpr h1vτ
  have hw_sq : w ^ 2 = 1 + v * τ ^ 2 := Real.sq_sqrt h1vτ.le
  rw [← hw_sq]
  let f : ℝ → ℝ := fun s ↦ exponentialPDFReal (1 / 2) s *
    gaussianPDFReal 0 (Real.toNNReal (s * w ^ 2)) x
  have hf_zero : ∀ s ≤ (0 : ℝ), f s = 0 := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      simp [f, gaussianPDFReal_zero_var]
    · have hs_lt : s < 0 := lt_of_le_of_ne hs hs0
      dsimp only [f]
      rw [exponentialPDFReal_half_of_neg hs_lt, zero_mul]
  have hIoi_eval : ∫ s in Ioi (0 : ℝ), f s = (2 * w)⁻¹ * Real.exp (-|x| / w) := by
    by_cases hx : x = 0
    · subst hx
      simp only [abs_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
      have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
      have hgamma := TauCeti.Probability.integral_rpow_expMeasure hhalf (q := -(1 / 2 : ℝ))
        (by norm_num)
      rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hhalf] at hgamma
      have hcongr : ∫ s in Ioi (0 : ℝ), f s =
          (√(2 * π) * w)⁻¹ *
            ∫ s in Ioi (0 : ℝ), ((1 / 2) * Real.exp (-(1 / 2 * s))) • s ^ (-(1 / 2 : ℝ)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        have hs_pos : 0 < s := hs
        have hvar : 0 < s * w ^ 2 := by positivity
        dsimp only [f]
        rw [exponentialPDFReal_half_of_nonneg hs_pos.le, gaussianPDFReal,
          Real.coe_toNNReal _ hvar.le, sub_zero, zero_pow two_ne_zero, neg_zero, zero_div,
          Real.exp_zero, mul_one, smul_eq_mul]
        have hsqrt : √(2 * π * (s * w ^ 2)) = √(2 * π) * w * s ^ (1 / 2 : ℝ) := by
          have h1 : 2 * π * (s * w ^ 2) = (2 * π) * (w ^ 2 * s) := by ring
          rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg w),
            Real.sqrt_sq hw.le, Real.sqrt_eq_rpow s]
          ring
        rw [hsqrt, mul_inv, Real.rpow_neg hs_pos.le]
        ring
      rw [hcongr, hgamma, show (1 : ℝ) + -(1 / 2 : ℝ) = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
      have hhalf_pow : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = √2 := by
        rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv, ← one_div,
          ← Real.sqrt_eq_rpow]
      have h2pi : √(2 * π) = √2 * √π := Real.sqrt_mul two_pos.le π
      rw [hhalf_pow, h2pi]
      field_simp [hw.ne', Real.pi_pos.ne']
      rw [Real.sq_sqrt two_pos.le]
    · have hx_pos : 0 < |x| := abs_pos.mpr hx
      have hμ : 0 < w / |x| := div_pos hw hx_pos
      have hsub := MeasureTheory.integral_comp_rpow_Ioi f (p := -1) (by norm_num)
      have hcongr : ∫ z in Ioi (0 : ℝ), (|(-1 : ℝ)| * z ^ ((-1 : ℝ) - 1)) • f (z ^ (-1 : ℝ)) =
          ((2 * w)⁻¹ * Real.exp (-|x| / w)) *
            ∫ z in Ioi (0 : ℝ), inverseGaussianPDFReal (w / |x|) 1 z := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
        have hz_pos : 0 < z := hz
        simp only [abs_neg, abs_one, one_mul, show (-1 : ℝ) - 1 = -2 by norm_num,
          Real.rpow_neg_one, smul_eq_mul]
        exact exp_gaussian_inv_eq_inverseGaussianPDFReal hw hx hz_pos
      have hig : ∫ z in Ioi (0 : ℝ), inverseGaussianPDFReal (w / |x|) 1 z = 1 := by
        have htot := TauCeti.Probability.integral_inverseGaussianPDFReal hμ zero_lt_one
        rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
          setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
            (TauCeti.Probability.integrable_inverseGaussianPDFReal _ _).integrableOn
            (TauCeti.Probability.integrable_inverseGaussianPDFReal _ _).integrableOn] at htot
        have hIic : ∫ z in Iic (0 : ℝ), inverseGaussianPDFReal (w / |x|) 1 z = 0 :=
          setIntegral_zero_of_forall_mem fun z hz ↦
            TauCeti.Probability.inverseGaussianPDFReal_of_nonpos hz _ _
        linarith
      rw [← hsub, hcongr, hig, mul_one]
  have hint_Ioi : IntegrableOn f (Ioi (0 : ℝ)) :=
    Integrable.of_integral_ne_zero (by rw [hIoi_eval]; positivity)
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun
        (fun s hs ↦ (hf_zero s hs).symm) measurableSet_Iic)
      hint_Ioi]
  rw [setIntegral_zero_of_forall_mem hf_zero, zero_add, hIoi_eval]

/-- Expectation of $s \mapsto \mathrm{gaussianPDFReal}(0, s(1 + v\tau^2))(x)$ under
`expMeasure (1 / 2)`. -/
theorem integral_expMeasure_gaussianPDFReal {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ) (x : ℝ) :
    ∫ s, gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x ∂(expMeasure (1 / 2)) =
      (2 * √(1 + v * τ ^ 2))⁻¹ * Real.exp (-|x| / √(1 + v * τ ^ 2)) := by
  rw [TauCeti.Probability.integral_expMeasure_eq (by norm_num : (0 : ℝ) < 1 / 2)]
  simpa only [smul_eq_mul] using integral_exponentialPDFReal_mul_gaussianPDFReal hv hτ x

/-- Integrability of the likelihood under `globalLocalParamPrior (localScaleMeasure a K L)
(expMeasure (1 / 2)) τ` for every `x : ℝ` (including `x = 0`). -/
lemma integrable_gaussianPDFReal_globalLocalParamPrior_exp
    (h : IsGlobalLocalScalePrior a K M L) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    Integrable (fun q : (ℝ × ℝ) × ℝ ↦ gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
      (globalLocalParamPrior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ) := by
  let _ := h.isProbabilityMeasure_localScaleMeasure
  have hm : Measurable fun q : (ℝ × ℝ) × ℝ ↦ gaussianPDFReal q.2 (Real.toNNReal q.1.2) x :=
    measurable_uncurry_gaussianPDFReal.comp
      (measurable_snd.prodMk (measurable_fst.snd.real_toNNReal.prodMk measurable_const))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h1 : (∫⁻ q, ‖gaussianPDFReal q.2 (Real.toNNReal q.1.2) x‖ₑ
      ∂(globalLocalParamPrior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ)) =
      ∫⁻ q, ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
        ∂(globalLocalParamPrior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ) := by
    refine lintegral_congr fun q ↦ ?_
    rw [Real.eNorm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  rw [h1]
  have hcomp : ∫⁻ q, ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
      ∂(globalLocalParamPrior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ) =
      ∫⁻ p, ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x)
        ∂((localScaleMeasure a K L).prod (expMeasure (1 / 2))) := by
    rw [globalLocalParamPrior_def, Measure.lintegral_compProd hm.ennreal_ofReal]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pos_prod (IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L)
      (TauCeti.Probability.ae_pos_expMeasure (1 / 2))] with p ⟨hp1, hp2⟩
    change ∫⁻ θ, ENNReal.ofReal (gaussianPDFReal θ (Real.toNNReal p.2) x)
      ∂(thetaPriorKernel τ p) = _
    rw [thetaPriorKernel_apply,
      ← ofReal_integral_eq_lintegral_ofReal
        (by simpa only [thetaPriorKernel_apply] using
          integrable_gaussianPDFReal_thetaPriorKernel hp2 p.1 τ x)
        (ae_of_all _ fun θ ↦ gaussianPDFReal_nonneg θ (Real.toNNReal p.2) x),
      integral_gaussianPDFReal_gaussianReal hp2 hp1 hτ x]
  rw [hcomp]
  have hmaj_int : Integrable (fun p : ℝ × ℝ ↦
      if 0 < p.2 then (√(2 * π))⁻¹ * p.2 ^ (-(1 / 2 : ℝ)) else 0)
      ((localScaleMeasure a K L).prod (expMeasure (1 / 2))) := by
    have hint_s : Integrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) (expMeasure (1 / 2)) :=
      (TauCeti.Probability.integrable_rpow_expMeasure_iff (by norm_num : (0 : ℝ) < 1 / 2)
        (-(1 / 2 : ℝ))).mpr (by norm_num)
    have hint_prod := (hint_s.comp_snd (μ := localScaleMeasure a K L)).const_mul ((√(2 * π))⁻¹)
    refine hint_prod.congr ?_
    filter_upwards [ae_pos_prod (IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L)
      (TauCeti.Probability.ae_pos_expMeasure (1 / 2))] with p ⟨_, hp2⟩
    simp [hp2]
  have hle : ∫⁻ p, ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x)
      ∂((localScaleMeasure a K L).prod (expMeasure (1 / 2))) ≤
      ∫⁻ p, ENNReal.ofReal (if 0 < p.2 then (√(2 * π))⁻¹ * p.2 ^ (-(1 / 2 : ℝ)) else 0)
        ∂((localScaleMeasure a K L).prod (expMeasure (1 / 2))) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_pos_prod (IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L)
      (TauCeti.Probability.ae_pos_expMeasure (1 / 2))] with p ⟨hp1, hp2⟩
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hp2, ↓reduceIte]
    have hvar : 0 < p.2 * (1 + p.1 * τ ^ 2) := by positivity
    rw [gaussianPDFReal_def, Real.coe_toNNReal _ hvar.le]
    have hexp_le : Real.exp (-(x - 0) ^ 2 / (2 * (p.2 * (1 + p.1 * τ ^ 2)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    have hsqrt_ge : √(2 * π) * p.2 ^ (1 / 2 : ℝ) ≤ √(2 * π * (p.2 * (1 + p.1 * τ ^ 2))) := by
      have h1 : 2 * π * p.2 ≤ 2 * π * (p.2 * (1 + p.1 * τ ^ 2)) := by
        nlinarith [Real.pi_pos, mul_pos hp2 (mul_pos hp1 (sq_pos_of_pos hτ))]
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt h1
    calc (√(2 * π * (p.2 * (1 + p.1 * τ ^ 2))))⁻¹ *
          Real.exp (-(x - 0) ^ 2 / (2 * (p.2 * (1 + p.1 * τ ^ 2))))
        ≤ (√(2 * π * (p.2 * (1 + p.1 * τ ^ 2))))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ (√(2 * π) * p.2 ^ (1 / 2 : ℝ))⁻¹ := by
          rw [mul_one]
          exact inv_anti₀ (by positivity) hsqrt_ge
      _ = (√(2 * π))⁻¹ * p.2 ^ (-(1 / 2 : ℝ)) := by
          rw [mul_inv, Real.rpow_neg hp2.le]
  refine hle.trans_lt ?_
  have hfin := hmaj_int.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at hfin
  convert hfin using 2
  funext p
  have hnn_p : 0 ≤ if 0 < p.2 then (√(2 * π))⁻¹ * p.2 ^ (-(1 / 2 : ℝ)) else 0 := by
    split_ifs with hp2
    · exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.rpow_nonneg hp2.le _)
    · exact le_rfl
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn_p]

/-- Unconditional positivity of `globalLocalPartitionZ` for the exponential variance prior
at every `x : ℝ`. -/
theorem globalLocalPartitionZ_exp_pos (h : IsGlobalLocalScalePrior a K M L)
    [IsProbabilityMeasure (localScaleMeasure a K L)]
    {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    0 < globalLocalPartitionZ (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x :=
  globalLocalPartitionZ_pos_of_integrable
    (IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L)
    (TauCeti.Probability.ae_pos_expMeasure (1 / 2))
    (integrable_gaussianPDFReal_globalLocalParamPrior_exp h hτ x)

/-- Denominator integrand `(1 + v * τ ^ 2) ^ (-(1 / 2)) * exp (-|x| / √(1 + v * τ ^ 2)) *
v ^ (-a - 1) * L v` is integrable on `Ioi 0` for `IsGlobalLocalScalePrior a K M L`. -/
private lemma integrableOn_exp_denom (h : IsGlobalLocalScalePrior a K M L) (τ x : ℝ) :
    IntegrableOn (fun v ↦ (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v) (Ioi (0 : ℝ)) := by
  have hint := h.integrableOn_one_add_mul_sq_rpow_neg_half τ
  have hmeas_exp : Measurable fun v : ℝ ↦ Real.exp (-|x| / √(1 + v * τ ^ 2)) :=
    (measurable_const.div ((measurable_const.add (measurable_id.mul_const (τ ^ 2))).sqrt)).exp
  refine hint.mono' ?_ ?_
  · refine (hint.aestronglyMeasurable.mul hmeas_exp.aestronglyMeasurable).congr ?_
    filter_upwards with v
    dsimp only [Pi.mul_apply]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := hv
    have h1vτ : 0 < 1 + v * τ ^ 2 := by positivity
    have hexp_le : Real.exp (-|x| / √(1 + v * τ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg x))
        (Real.sqrt_nonneg _))
    have hnn : 0 ≤ (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg h1vτ.le _) (Real.exp_nonneg _))
        (Real.rpow_nonneg hv_pos.le _)) (h.bounds v hv_pos).1.le
    rw [Real.norm_of_nonneg hnn]
    calc (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-|x| / √(1 + v * τ ^ 2)) *
          v ^ (-a - 1) * L v
        = ((1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) * v ^ (-a - 1) * L v) *
            Real.exp (-|x| / √(1 + v * τ ^ 2)) := by ring
      _ ≤ ((1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) * v ^ (-a - 1) * L v) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg h1vτ.le _) (Real.rpow_nonneg hv_pos.le _))
              (h.bounds v hv_pos).1.le)
      _ = (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) * v ^ (-a - 1) * L v := mul_one _

/-- Exact posterior expectation formula for any measurable bounded function `g : ℝ → ℝ` of
$\lambda^2$ under the exponential error-variance prior `expMeasure (1 / 2)`. -/
theorem integral_shrinkage_globalLocalPosterior_exp
    (h : IsGlobalLocalScalePrior a K M L)
    [IsProbabilityMeasure (localScaleMeasure a K L)]
    {τ : ℝ} (hτ : 0 < τ) (x : ℝ)
    {g : ℝ → ℝ} (hg_meas : Measurable g) {B : ℝ} (hg_bd : ∀ v > 0, |g v| ≤ B) :
    ∫ q, g q.1.1 ∂(globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x) =
      (∫ v in Ioi (0 : ℝ), g v * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v) /
      (∫ v in Ioi (0 : ℝ), (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v) := by
  have hLam := IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L
  have hSig := TauCeti.Probability.ae_pos_expMeasure (1 / 2)
  have hZ_pos : 0 < globalLocalPartitionZ (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x :=
    globalLocalPartitionZ_exp_pos h hτ x
  have hint_lik := integrable_gaussianPDFReal_globalLocalParamPrior_exp h hτ x
  let g₁ : ℝ × ℝ → ℝ := fun p ↦ g p.1
  have hg₁_meas : Measurable g₁ := hg_meas.comp measurable_fst
  have hg₁_bd : ∀ᵐ p ∂((localScaleMeasure a K L).prod (expMeasure (1 / 2))), |g₁ p| ≤ B := by
    filter_upwards [ae_pos_prod hLam hSig] with p ⟨hp1, _⟩
    exact hg_bd p.1 hp1
  have hg₁_int := integrable_fst_mul_gaussianPDFReal_of_ae_bounded hg₁_meas hg₁_bd hint_lik
  have hpost := integral_fst_globalLocalPosterior hLam hSig hτ hZ_pos hg₁_int
  have hpart := globalLocalPartitionZ_eq_integral_prod hLam hSig hτ hint_lik
  have hint_base : Integrable (fun p : ℝ × ℝ ↦
      gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x)
      ((localScaleMeasure a K L).prod (expMeasure (1 / 2))) :=
    Integrable.of_integral_ne_zero (by rw [← hpart]; exact hZ_pos.ne')
  have hprod_eval : ∀ (φ : ℝ → ℝ), Measurable φ → (∀ v > 0, |φ v| ≤ max B 1) →
      (∫ p, φ p.1 * gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x
        ∂((localScaleMeasure a K L).prod (expMeasure (1 / 2)))) =
      (K / 2) * ∫ v in Ioi (0 : ℝ), φ v * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v := by
    intro φ hφ_meas hφ_bd
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦
        φ p.1 * gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x)
        ((localScaleMeasure a K L).prod (expMeasure (1 / 2))) := by
      refine (hint_base.const_mul (max B 1)).mono' ?_ ?_
      · exact ((hφ_meas.comp measurable_fst).mul
          (measurable_uncurry_gaussianPDFReal.comp
            (measurable_const.prodMk
              (((measurable_snd.mul (measurable_const.add
                (measurable_fst.mul_const (τ ^ 2)))).real_toNNReal).prodMk
                measurable_const)))).aestronglyMeasurable
      · filter_upwards [ae_pos_prod hLam hSig] with p ⟨hp1, _⟩
        have hnn_g := gaussianPDFReal_nonneg 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn_g]
        exact mul_le_mul_of_nonneg_right (hφ_bd p.1 hp1) hnn_g
    rw [MeasureTheory.integral_prod _ hint_prod]
    have hinner : ∫ v, (∫ s, φ v * gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x
        ∂(expMeasure (1 / 2))) ∂(localScaleMeasure a K L) =
        ∫ v, φ v * ((2 * √(1 + v * τ ^ 2))⁻¹ * Real.exp (-|x| / √(1 + v * τ ^ 2)))
          ∂(localScaleMeasure a K L) := by
      refine integral_congr_ae ?_
      filter_upwards [hLam] with v hv
      rw [integral_const_mul, integral_expMeasure_gaussianPDFReal hv hτ x]
    rw [hinner, localScaleMeasure_def,
      integral_withDensity_eq_integral_toReal_smul
        (h.measurable_localScalePDFReal.ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hfull : ∫ v, (ENNReal.ofReal (localScalePDFReal a K L v)).toReal •
        (φ v * ((2 * √(1 + v * τ ^ 2))⁻¹ * Real.exp (-|x| / √(1 + v * τ ^ 2)))) =
        ∫ v in Ioi (0 : ℝ), (ENNReal.ofReal (localScalePDFReal a K L v)).toReal •
          (φ v * ((2 * √(1 + v * τ ^ 2))⁻¹ * Real.exp (-|x| / √(1 + v * τ ^ 2)))) := by
      have hint_vol : Integrable (fun v ↦ (ENNReal.ofReal (localScalePDFReal a K L v)).toReal •
          (φ v * ((2 * √(1 + v * τ ^ 2))⁻¹ * Real.exp (-|x| / √(1 + v * τ ^ 2))))) volume := by
        have hint_swapped : Integrable (fun v ↦
            (φ v * ((2 * √(1 + v * τ ^ 2))⁻¹ * Real.exp (-|x| / √(1 + v * τ ^ 2)))) *
              (ENNReal.ofReal (localScalePDFReal a K L v)).toReal) volume := by
          rw [← integrable_withDensity_iff (h.measurable_localScalePDFReal.ennreal_ofReal)
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← localScaleMeasure_def]
          refine ((integrable_const (max B 1)).const_mul (2⁻¹)).mono' ?_ ?_
          · exact ((hφ_meas.mul
              (((measurable_const.mul ((measurable_const.add
                (measurable_id.mul_const (τ ^ 2))).sqrt)).inv).mul
                ((measurable_const.div ((measurable_const.add
                  (measurable_id.mul_const (τ ^ 2))).sqrt)).exp)))).aestronglyMeasurable
          · filter_upwards [hLam] with v hv
            have h1_le : 1 ≤ 1 + v * τ ^ 2 := by linarith [mul_pos hv (sq_pos_of_pos hτ)]
            have hsqrt_ge : 1 ≤ √(1 + v * τ ^ 2) := by
              calc (1 : ℝ) = √1 := Real.sqrt_one.symm
                _ ≤ √(1 + v * τ ^ 2) := Real.sqrt_le_sqrt h1_le
            have hexp_le : Real.exp (-|x| / √(1 + v * τ ^ 2)) ≤ 1 :=
              Real.exp_le_one_iff.mpr
                (div_nonpos_of_nonpos_of_nonneg
                  (neg_nonpos.mpr (abs_nonneg x)) (Real.sqrt_nonneg _))
            have hmax_nn : 0 ≤ max B 1 := le_trans zero_le_one (le_max_right B 1)
            rw [Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le (Real.sqrt_nonneg _))),
              abs_of_nonneg (Real.exp_nonneg _)]
            calc |φ v| * ((2 * √(1 + v * τ ^ 2))⁻¹ * Real.exp (-|x| / √(1 + v * τ ^ 2)))
                ≤ max B 1 * ((2 * 1)⁻¹ * 1) := by
                  refine mul_le_mul (hφ_bd v hv)
                    (mul_le_mul (inv_anti₀ (by norm_num : (0 : ℝ) < 2 * 1) (by linarith [hsqrt_ge]))
                      hexp_le (Real.exp_nonneg _) (by positivity))
                    (by positivity) hmax_nn
              _ = 2⁻¹ * max B 1 := by ring
        refine hint_swapped.congr (ae_of_all _ fun v ↦ ?_)
        simp only [smul_eq_mul]; ring
      rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint_vol.integrableOn hint_vol.integrableOn]
      have hIic : ∫ v in Iic (0 : ℝ), (ENNReal.ofReal (localScalePDFReal a K L v)).toReal •
          (φ v * ((2 * √(1 + v * τ ^ 2))⁻¹ * Real.exp (-|x| / √(1 + v * τ ^ 2)))) = 0 :=
        setIntegral_zero_of_forall_mem fun v hv ↦ by
          simp [localScalePDFReal_of_nonpos a K L hv]
      rw [hIic, zero_add]
    rw [hfull, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv_pos : 0 < v := hv
    have h1vτ : 0 < 1 + v * τ ^ 2 := by positivity
    rw [ENNReal.toReal_ofReal (h.localScalePDFReal_nonneg v),
      localScalePDFReal_of_pos a K L hv_pos, smul_eq_mul,
      Real.sqrt_eq_rpow]
    have hmul_inv : (2 * (1 + v * τ ^ 2) ^ (1 / 2 : ℝ))⁻¹ =
        2⁻¹ * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [mul_inv, ← Real.rpow_neg h1vτ.le]
    rw [hmul_inv]
    ring
  have hnum := hprod_eval g hg_meas fun v hv ↦ (hg_bd v hv).trans (le_max_left B 1)
  have hden := hprod_eval (fun _ ↦ 1) measurable_const fun v _ ↦ by
    rw [abs_one]; exact le_max_right B 1
  rw [hpost, hpart, hnum]
  have hden' : (∫ p, gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x
      ∂((localScaleMeasure a K L).prod (expMeasure (1 / 2)))) =
      (K / 2) * ∫ v in Ioi (0 : ℝ), (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v := by
    simpa only [one_mul] using hden
  rw [hden']
  have hK2 : K / 2 ≠ 0 := by linarith [h.K_pos]
  rw [mul_div_mul_left _ _ hK2]

end ExponentialMarginal

/-! ### 2. Posterior Shrinkage Lemmas (`\label{lem:exp1}`--`\label{lem:exp3}`) -/

section ExponentialShrinkageLemmas

/-- Shared integrability on `Ioi 0` for the exponential-marginalized numerator weighted by a
measurable `g : ℝ → ℝ` with `0 ≤ g v ≤ 1` for `v > 0`. -/
private lemma integrableOn_exp_num_of_le_one (h : IsGlobalLocalScalePrior a K M L) (τ x : ℝ)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bounds : ∀ v > 0, 0 ≤ g v ∧ g v ≤ 1) :
    IntegrableOn (fun v ↦ g v * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v) (Ioi (0 : ℝ)) := by
  have hL_meas : Measurable (fun v : ℝ ↦ if 0 < v then L v else 0) :=
    Monotone.measurable fun v₁ v₂ hv12 ↦ by
      by_cases hv1 : 0 < v₁
      · have hv2 : 0 < v₂ := hv1.trans_le hv12
        simp only [hv1, hv2, ↓reduceIte]
        exact h.monotoneOn hv1 hv2 hv12
      · simp only [hv1, ↓reduceIte]
        split_ifs with hv2
        · exact (h.bounds v₂ hv2).1.le
        · exact le_rfl
  refine (integrableOn_exp_denom h τ x).mono' ?_ ?_
  · have hm : Measurable fun v : ℝ ↦ g v * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * (v ^ (-a - 1) * (if 0 < v then L v else 0)) := by
      fun_prop
    exact hm.aestronglyMeasurable.congr
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        simp only [mem_Ioi.mp hv, ↓reduceIte]; ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := hv
    obtain ⟨hg_nn, hg_le1⟩ := hg_bounds v hv_pos
    have hden_nn : 0 ≤ (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _))
        (Real.rpow_nonneg hv_pos.le _)) (h.bounds v hv_pos).1.le
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hg_nn
      (Real.rpow_nonneg (by positivity) _)) (Real.exp_nonneg _))
      (Real.rpow_nonneg hv_pos.le _)) (h.bounds v hv_pos).1.le)]
    calc g v * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v
        = g v * ((1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v) := by ring
      _ ≤ 1 * ((1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v) :=
          mul_le_mul_of_nonneg_right hg_le1 hden_nn
      _ = (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v := one_mul _

/-- **Lemma 1 of `arXiv:2607.29498v1`**:
under `IsGlobalLocalScalePrior a K M L`, for any `0 < η < min a (1 / 2)`, there exists `C > 0`
such that for every `τ ∈ Ioo 0 1` and every `x : ℝ`,
`∫ q, (1 - shrinkageKappa τ q.1.1) ∂(globalLocalPosterior (localScaleMeasure a K L)
  (expMeasure (1 / 2)) τ x) ≤ C * τ ^ (2 * η) * Real.exp |x|`. -/
theorem lem_exp1 (h : IsGlobalLocalScalePrior a K M L)
    [IsProbabilityMeasure (localScaleMeasure a K L)] {η : ℝ}
    (hη0 : 0 < η) (hη_lt : η < min a (1 / 2)) :
    ∃ C > 0, ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ,
      ∫ q, (1 - shrinkageKappa τ q.1.1)
          ∂(globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x) ≤
        C * τ ^ (2 * η) * Real.exp |x| := by
  have hηa : η < a := hη_lt.trans_le (min_le_left _ _)
  have hηhalf : η < 1 / 2 := hη_lt.trans_le (min_le_right _ _)
  have hsub_pos : 0 < a - η := sub_pos.mpr hηa
  let D₀ := ∫ v in Ioi (0 : ℝ), (1 + v) ^ (-(1 / 2 : ℝ)) * v ^ (-a - 1) * L v
  have hD₀_pos : 0 < D₀ := h.setIntegral_one_add_rpow_neg_half_pos
  let C := (K⁻¹ + M / (a - η)) / D₀
  have hC_pos : 0 < C :=
    div_pos (add_pos (inv_pos.mpr h.K_pos) (div_pos h.M_pos hsub_pos)) hD₀_pos
  refine ⟨C, hC_pos, fun τ hτ x ↦ ?_⟩
  have hτ0 : 0 < τ := hτ.1
  have hτ1 : τ < 1 := hτ.2
  have hg_meas : Measurable (fun v : ℝ ↦ 1 - shrinkageKappa τ v) :=
    measurable_const.sub ((measurable_const.add (measurable_id.mul_const (τ ^ 2))).inv)
  have hg_bounds : ∀ v > 0, 0 ≤ 1 - shrinkageKappa τ v ∧ 1 - shrinkageKappa τ v ≤ 1 := fun v hv ↦
    ⟨one_sub_shrinkageKappa_nonneg τ hv.le, one_sub_shrinkageKappa_le_one τ hv.le⟩
  have hg_bd : ∀ v > 0, |1 - shrinkageKappa τ v| ≤ 1 := fun v hv ↦ by
    rw [abs_of_nonneg (hg_bounds v hv).1]; exact (hg_bounds v hv).2
  rw [integral_shrinkage_globalLocalPosterior_exp h hτ0 x hg_meas hg_bd]
  have hnum_int := integrableOn_exp_num_of_le_one h τ x hg_meas hg_bounds
  have hnum_le : (∫ v in Ioi (0 : ℝ), (1 - shrinkageKappa τ v) *
      (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-|x| / √(1 + v * τ ^ 2)) *
      v ^ (-a - 1) * L v) ≤
      τ ^ 2 * ∫ v in Ioi (0 : ℝ),
        v * (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) * v ^ (-a - 1) * L v := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hnum_int
      ((h.integrableOn_mul_one_add_mul_sq_rpow_neg_three_halves hτ0.ne').const_mul (τ ^ 2))
      measurableSet_Ioi fun v hv ↦ ?_
    have hv_pos : 0 < v := hv; have h1vτ : 0 < 1 + v * τ ^ 2 := by positivity
    have hexp_le : Real.exp (-|x| / √(1 + v * τ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg x)) (Real.sqrt_nonneg _))
    rw [one_sub_shrinkageKappa h1vτ]
    have hpow_comb : (1 + v * τ ^ 2)⁻¹ * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) =
        (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h1vτ]; congr 1; norm_num
    calc v * τ ^ 2 / (1 + v * τ ^ 2) * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v
        = (τ ^ 2 * (v * ((1 + v * τ ^ 2)⁻¹ * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ))) *
            v ^ (-a - 1) * L v)) * Real.exp (-|x| / √(1 + v * τ ^ 2)) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ (τ ^ 2 * (v * (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) * v ^ (-a - 1) * L v)) * 1 := by
          rw [hpow_comb]
          exact mul_le_mul_of_nonneg_left hexp_le
            (mul_nonneg (sq_nonneg τ) (mul_nonneg (mul_nonneg (mul_nonneg hv_pos.le
              (Real.rpow_nonneg h1vτ.le _)) (Real.rpow_nonneg hv_pos.le _))
              (h.bounds v hv_pos).1.le))
      _ = τ ^ 2 * (v * (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) * v ^ (-a - 1) * L v) := mul_one _
  have hden_ge : Real.exp (-|x|) * D₀ ≤
      ∫ v in Ioi (0 : ℝ), (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v := by
    refine (mul_le_mul_of_nonneg_left (h.setIntegral_one_add_mul_sq_ge hτ0.le hτ1.le)
      (Real.exp_nonneg _)).trans ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      ((h.integrableOn_one_add_mul_sq_rpow_neg_half τ).const_mul (Real.exp (-|x|)))
      (integrableOn_exp_denom h τ x) measurableSet_Ioi fun v hv ↦ ?_
    have hv_pos : 0 < v := hv; have h1vτ : 0 < 1 + v * τ ^ 2 := by positivity
    have hsqrt_ge : 1 ≤ √(1 + v * τ ^ 2) := by
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ ≤ √(1 + v * τ ^ 2) := Real.sqrt_le_sqrt (by linarith [mul_pos hv_pos (sq_pos_of_pos hτ0)])
    have hexp_ge : Real.exp (-|x|) ≤ Real.exp (-|x| / √(1 + v * τ ^ 2)) := by
      rw [neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg (div_le_self (abs_nonneg x) hsqrt_ge))
    calc Real.exp (-|x|) * ((1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) * v ^ (-a - 1) * L v)
        ≤ Real.exp (-|x| / √(1 + v * τ ^ 2)) *
            ((1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) * v ^ (-a - 1) * L v) :=
          mul_le_mul_of_nonneg_right hexp_ge
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg h1vτ.le _) (Real.rpow_nonneg hv_pos.le _))
              (h.bounds v hv_pos).1.le)
      _ = (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-|x| / √(1 + v * τ ^ 2)) *
            v ^ (-a - 1) * L v := by ring
  have hnum_upper : τ ^ 2 * ∫ v in Ioi (0 : ℝ),
      v * (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) * v ^ (-a - 1) * L v ≤
      (K⁻¹ + M / (a - η)) * τ ^ (2 * η) := by
    have hbd := h.setIntegral_mul_one_add_mul_sq_le hτ0 hη0 hη_lt
    have hK_inv_nn : 0 ≤ K⁻¹ := inv_nonneg.mpr h.K_pos.le
    have hτ_pow_le : τ ^ 2 ≤ τ ^ (2 * η) := by
      rw [← Real.rpow_natCast τ 2]
      exact Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1.le (by norm_num; linarith)
    calc τ ^ 2 * ∫ v in Ioi (0 : ℝ), v * (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) * v ^ (-a - 1) * L v
        ≤ τ ^ 2 * (K⁻¹ + M * τ ^ (-2 + 2 * η) / (a - η)) :=
          mul_le_mul_of_nonneg_left hbd (sq_nonneg τ)
      _ = τ ^ 2 * K⁻¹ + (M / (a - η)) * (τ ^ 2 * τ ^ (-2 + 2 * η)) := by ring
      _ = τ ^ 2 * K⁻¹ + (M / (a - η)) * τ ^ (2 * η) := by
          have hadd : τ ^ 2 * τ ^ (-2 + 2 * η) = τ ^ (2 * η) := by
            rw [← Real.rpow_natCast τ 2, ← Real.rpow_add hτ0]; congr 1; norm_num
          rw [hadd]
      _ ≤ τ ^ (2 * η) * K⁻¹ + (M / (a - η)) * τ ^ (2 * η) :=
          add_le_add_left (mul_le_mul_of_nonneg_right hτ_pow_le hK_inv_nn) _
      _ = (K⁻¹ + M / (a - η)) * τ ^ (2 * η) := by ring
  have hden_pos : 0 < Real.exp (-|x|) * D₀ := mul_pos (Real.exp_pos _) hD₀_pos
  have hnum_nn : 0 ≤ (K⁻¹ + M / (a - η)) * τ ^ (2 * η) :=
    mul_nonneg (add_nonneg (inv_nonneg.mpr h.K_pos.le) (div_nonneg h.M_pos.le hsub_pos.le))
      (Real.rpow_nonneg hτ0.le _)
  calc (∫ v in Ioi (0 : ℝ), (1 - shrinkageKappa τ v) *
        (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-|x| / √(1 + v * τ ^ 2)) *
        v ^ (-a - 1) * L v) /
      (∫ v in Ioi (0 : ℝ), (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v)
      ≤ ((K⁻¹ + M / (a - η)) * τ ^ (2 * η)) / (Real.exp (-|x|) * D₀) :=
        div_le_div₀ hnum_nn (hnum_le.trans hnum_upper) hden_pos hden_ge
    _ = ((K⁻¹ + M / (a - η)) / D₀) * τ ^ (2 * η) * (Real.exp (-|x|))⁻¹ := by ring
    _ = C * τ ^ (2 * η) * Real.exp |x| := by rw [Real.exp_neg, inv_inv]

/-- **Lemma 2 of `arXiv:2607.29498v1`**:
under `IsGlobalLocalScalePrior a K M L`, for any `0 < u < 1` and `0 < δ < 1`, there exists `C > 0`
such that for every `τ ∈ Ioo 0 1` and every `x : ℝ`,
`∫ q, (if u < shrinkageKappa τ q.1.1 then shrinkageKappa τ q.1.1 else 0)
  ∂(globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x) ≤
  C * τ ^ (-2 * a) * Real.exp (-u ^ (1 / 2 : ℝ) * (1 - δ ^ (1 / 2 : ℝ)) * |x|)`. -/
theorem lem_exp2 (h : IsGlobalLocalScalePrior a K M L)
    [IsProbabilityMeasure (localScaleMeasure a K L)] {u δ : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ,
      ∫ q, (if u < shrinkageKappa τ q.1.1 then shrinkageKappa τ q.1.1 else 0)
          ∂(globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x) ≤
        C * τ ^ (-2 * a) * Real.exp (-u ^ (1 / 2 : ℝ) * (1 - δ ^ (1 / 2 : ℝ)) * |x|) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have huδ0 : 0 < u * δ := mul_pos hu0 hδ0
  have huδ1 : u * δ < 1 := by nlinarith
  have h1uδ : 0 < 1 - u * δ := sub_pos.mpr huδ1
  have hLu_pos : 0 < L ((1 - u) / u) := (h.bounds ((1 - u) / u) (div_pos h1u hu0)).1
  have h2a_pos : 0 < 1 - (2 : ℝ) ^ (-a) := by
    rw [sub_pos, Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two h.a_pos)
  let c_den : ℝ := L ((1 - u) / u) * (u * δ / 2) ^ (1 / 2 : ℝ) *
    (a⁻¹ * (1 - (2 : ℝ) ^ (-a)) * ((1 - u * δ) / (u * δ)) ^ (-a))
  have hc_den_pos : 0 < c_den := by
    dsimp only [c_den]
    have h1 : 0 < (u * δ / 2) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < a⁻¹ := inv_pos.mpr h.a_pos
    have h3 : 0 < ((1 - u * δ) / (u * δ)) ^ (-a) := Real.rpow_pos_of_pos (div_pos h1uδ huδ0) _
    positivity
  let C : ℝ := K⁻¹ / c_den
  have hC_pos : 0 < C := div_pos (inv_pos.mpr h.K_pos) hc_den_pos
  refine ⟨C, hC_pos, fun τ hτ x ↦ ?_⟩
  have hτ0 : 0 < τ := hτ.1
  have hτ1 : τ < 1 := hτ.2
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ0
  have hτ2_lt : τ ^ 2 < 1 := by nlinarith
  let g : ℝ → ℝ := fun v ↦ if u < shrinkageKappa τ v then shrinkageKappa τ v else 0
  have hκ_meas : Measurable (shrinkageKappa τ) :=
    (measurable_const.add (measurable_id.mul_const (τ ^ 2))).inv
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const hκ_meas) hκ_meas measurable_const
  have hg_bounds : ∀ v > 0, 0 ≤ g v ∧ g v ≤ 1 := fun v hv ↦ by
    dsimp only [g]; split_ifs
    · exact ⟨shrinkageKappa_nonneg τ hv.le, shrinkageKappa_le_one τ hv.le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hg_bd : ∀ v > 0, |g v| ≤ 1 := fun v hv ↦ by
    rw [abs_of_nonneg (hg_bounds v hv).1]; exact (hg_bounds v hv).2
  rw [integral_shrinkage_globalLocalPosterior_exp h hτ0 x hg_meas hg_bd]
  let B : ℝ := (1 - u) / (u * τ ^ 2)
  have hB_pos : 0 < B := div_pos h1u (mul_pos hu0 hτ2)
  have hnum_int := integrableOn_exp_num_of_le_one h τ x hg_meas hg_bounds
  have hnum_le : (∫ v in Ioi (0 : ℝ), g v * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v) ≤
      Real.exp (-u ^ (1 / 2 : ℝ) * |x|) * K⁻¹ := by
    rw [← Ioc_union_Ioi_eq_Ioi hB_pos.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hnum_int.mono_set Ioc_subset_Ioi_self) (hnum_int.mono_set (Ioi_subset_Ioi hB_pos.le))]
    have hIoiB : ∫ v in Ioi B, g v * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v = 0 := by
      refine setIntegral_zero_of_forall_mem fun v hv ↦ ?_
      have hnot : ¬(u < shrinkageKappa τ v) := by
        rw [lt_shrinkageKappa_iff hu0 hτ0 (hB_pos.trans hv).le]; exact not_lt.mpr (le_of_lt hv)
      simp [g, hnot]
    rw [hIoiB, add_zero]
    have hIoc_le : ∫ v in Ioc (0 : ℝ) B, g v * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v ≤
        ∫ v in Ioc (0 : ℝ) B, Real.exp (-u ^ (1 / 2 : ℝ) * |x|) * (v ^ (-a - 1) * L v) := by
      refine setIntegral_mono_on (hnum_int.mono_set Ioc_subset_Ioi_self)
        ((h.integrableOn.mono_set Ioc_subset_Ioi_self).const_mul _)
        measurableSet_Ioc fun v hv ↦ ?_
      have hv_pos : 0 < v := hv.1; have h1vτ : 1 ≤ 1 + v * τ ^ 2 := by linarith [mul_pos hv_pos hτ2]
      by_cases hcond : u < shrinkageKappa τ v
      · have hκ_gt : u < (1 + v * τ ^ 2)⁻¹ := by simpa only [shrinkageKappa_def] using hcond
        have hsqrt_inv : u ^ (1 / 2 : ℝ) ≤ (√(1 + v * τ ^ 2))⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (zero_le_one.trans h1vτ)]
          have h1 := Real.rpow_le_rpow hu0.le hκ_gt.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rwa [Real.inv_rpow (zero_le_one.trans h1vτ),
            ← Real.rpow_neg (zero_le_one.trans h1vτ)] at h1
        have hexp_le : Real.exp (-|x| / √(1 + v * τ ^ 2)) ≤ Real.exp (-u ^ (1 / 2 : ℝ) * |x|) := by
          refine Real.exp_le_exp.mpr ?_
          rw [neg_div, div_eq_mul_inv]; nlinarith [abs_nonneg x, hsqrt_inv]
        have hrpow_le : (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg (zero_le_one.trans h1vτ)]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1vτ (by norm_num))
        calc g v * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v
            = (g v * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ))) *
                Real.exp (-|x| / √(1 + v * τ ^ 2)) * (v ^ (-a - 1) * L v) := by ring
          _ ≤ (1 * 1) * Real.exp (-u ^ (1 / 2 : ℝ) * |x|) * (v ^ (-a - 1) * L v) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul (hg_bounds v hv_pos).2 hrpow_le
                  (Real.rpow_nonneg (by positivity) _) zero_le_one)
                  hexp_le (Real.exp_nonneg _) (by positivity))
                (mul_nonneg (Real.rpow_nonneg hv_pos.le _) (h.bounds v hv_pos).1.le)
          _ = Real.exp (-u ^ (1 / 2 : ℝ) * |x|) * (v ^ (-a - 1) * L v) := by ring
      · simp only [g, hcond, ↓reduceIte, zero_mul]
        exact mul_nonneg (Real.exp_nonneg _)
          (mul_nonneg (Real.rpow_nonneg hv_pos.le _) (h.bounds v hv_pos).1.le)
    rw [integral_const_mul] at hIoc_le
    refine hIoc_le.trans ?_
    rw [← h.integral_eq_inv]
    refine mul_le_mul_of_nonneg_left
      (setIntegral_mono_set h.integrableOn ?_
        (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioi_self hx))
      (Real.exp_nonneg _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (h.bounds v hv).1.le
  let A : ℝ := (1 - u * δ) / (u * δ * τ ^ 2)
  have hA_pos : 0 < A := div_pos h1uδ (mul_pos huδ0 hτ2)
  have hden_ge : c_den * τ ^ (2 * a) * Real.exp (-u ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) * |x|) ≤
      ∫ v in Ioi (0 : ℝ), (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v := by
    have hsub_set : Ioc A (2 * A) ⊆ Ioi (0 : ℝ) := fun v hv ↦ hA_pos.trans hv.1
    have hset_le : ∫ v in Ioc A (2 * A), (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v ≤
        ∫ v in Ioi (0 : ℝ), (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v := by
      refine setIntegral_mono_set (integrableOn_exp_denom h τ x) ?_
        (Eventually.of_forall fun _ hv ↦ hsub_set hv)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv_pos : 0 < v := hv
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.exp_nonneg _)) (Real.rpow_nonneg hv_pos.le _)) (h.bounds v hv_pos).1.le
    have hrpow_int : ∫ v in Ioc A (2 * A), v ^ (-a - 1) =
        a⁻¹ * (1 - (2 : ℝ) ^ (-a)) * ((1 - u * δ) / (u * δ)) ^ (-a) * τ ^ (2 * a) := by
      have h0_notin : (0 : ℝ) ∉ uIcc A (2 * A) := by
        rw [uIcc_of_le (by linarith : A ≤ 2 * A), mem_Icc]; rintro ⟨h1, _⟩; linarith
      rw [← intervalIntegral.integral_of_le (by linarith : A ≤ 2 * A),
        integral_rpow (Or.inr ⟨by linarith [h.a_pos], h0_notin⟩)]
      have hsub_exp : -a - 1 + 1 = -a := by ring
      rw [hsub_exp, Real.mul_rpow two_pos.le hA_pos.le]
      have hA_pow : A ^ (-a) = ((1 - u * δ) / (u * δ)) ^ (-a) * τ ^ (2 * a) := by
        have hA_eq : A = ((1 - u * δ) / (u * δ)) * (τ ^ 2)⁻¹ := by
          dsimp only [A]; field_simp [huδ0.ne', hτ2.ne']
        rw [hA_eq, Real.mul_rpow (div_pos h1uδ huδ0).le (inv_nonneg.mpr hτ2.le),
          Real.inv_rpow hτ2.le, ← Real.rpow_neg hτ2.le, ← Real.rpow_natCast τ 2,
          ← Real.rpow_mul hτ0.le]
        congr 2; norm_num
      rw [hA_pow]
      have ha_ne : a ≠ 0 := h.a_pos.ne'
      field_simp [ha_ne]; ring
    have hrpow_intble : IntervalIntegrable (fun v : ℝ ↦ v ^ (-a - 1)) volume A (2 * A) := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.rpow_const continuousOn_id fun v hv ↦ ?_)
      left; rw [uIcc_of_le (by linarith : A ≤ 2 * A), mem_Icc] at hv; linarith [hv.1]
    have hIoc_ge : (L ((1 - u) / u) * (u * δ / 2) ^ (1 / 2 : ℝ) *
        Real.exp (-u ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) * |x|)) *
        (∫ v in Ioc A (2 * A), v ^ (-a - 1)) ≤
        ∫ v in Ioc A (2 * A), (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        ((hrpow_intble.1).const_mul _)
        ((integrableOn_exp_denom h τ x).mono_set hsub_set)
        measurableSet_Ioc fun v hv ↦ ?_
      have hv_gt : A < v := hv.1; have hv_le : v ≤ 2 * A := hv.2
      have hv_pos : 0 < v := hA_pos.trans hv_gt
      have h1vτ : 0 < 1 + v * τ ^ 2 := by positivity
      have hA_mul : A * τ ^ 2 = (1 - u * δ) / (u * δ) := by
        dsimp only [A]; field_simp [huδ0.ne', hτ2.ne']
      have hvτ_gt : (1 - u * δ) / (u * δ) < v * τ ^ 2 :=
        hA_mul ▸ mul_lt_mul_of_pos_right hv_gt hτ2
      have h1vτ_gt : (u * δ)⁻¹ < 1 + v * τ ^ 2 := by
        rw [div_lt_iff₀ huδ0] at hvτ_gt; rw [inv_eq_one_div, div_lt_iff₀ huδ0]; linarith
      have hsqrt_gt : (u ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ))⁻¹ < √(1 + v * τ ^ 2) := by
        rw [← Real.mul_rpow hu0.le hδ0.le, Real.sqrt_eq_rpow]
        have h1 : ((u * δ)⁻¹) ^ (1 / 2 : ℝ) < (1 + v * τ ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_lt_rpow (inv_nonneg.mpr huδ0.le) h1vτ_gt (by norm_num)
        rwa [Real.inv_rpow huδ0.le] at h1
      have hexp_ge : Real.exp (-u ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) * |x|) ≤
          Real.exp (-|x| / √(1 + v * τ ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hinv_le : (√(1 + v * τ ^ 2))⁻¹ ≤ u ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) := by
          have := inv_anti₀ (by positivity) hsqrt_gt.le; rwa [inv_inv] at this
        calc -u ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) * |x|
            = -(u ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) * |x| := by ring
          _ ≤ -(√(1 + v * τ ^ 2))⁻¹ * |x| :=
              mul_le_mul_of_nonneg_right (neg_le_neg hinv_le) (abs_nonneg x)
          _ = -|x| / √(1 + v * τ ^ 2) := by ring
      have hvτ_le : v * τ ^ 2 ≤ 2 * ((1 - u * δ) / (u * δ)) := by
        have := mul_le_mul_of_nonneg_right hv_le hτ2.le; linarith [hA_mul]
      have h1vτ_le : 1 + v * τ ^ 2 ≤ 2 / (u * δ) := by
        rw [le_div_iff₀ huδ0]; rw [mul_div, le_div_iff₀ huδ0] at hvτ_le; linarith
      have hrpow_ge : (u * δ / 2) ^ (1 / 2 : ℝ) ≤ (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg h1vτ.le, ← inv_div, Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos h1vτ _)
          (Real.rpow_le_rpow h1vτ.le h1vτ_le (by norm_num))
      have hA_gt_u : (1 - u) / u < A := by
        have h1 : (1 - u) / u < (1 - u * δ) / (u * δ) := by
          rw [div_lt_div_iff₀ hu0 huδ0]; nlinarith [mul_pos hu0 hδ0]
        have h2 : (1 - u * δ) / (u * δ) < A := by
          rw [lt_div_iff₀ (mul_pos huδ0 hτ2), div_mul_eq_mul_div, div_lt_iff₀ huδ0]
          nlinarith [mul_pos h1uδ huδ0]
        exact h1.trans h2
      have hLv_ge : L ((1 - u) / u) ≤ L v :=
        h.monotoneOn (div_pos h1u hu0) hv_pos (hA_gt_u.trans hv_gt).le
      calc (L ((1 - u) / u) * (u * δ / 2) ^ (1 / 2 : ℝ) *
            Real.exp (-u ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) * |x|)) * v ^ (-a - 1)
          = ((u * δ / 2) ^ (1 / 2 : ℝ) * Real.exp (-u ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) * |x|) *
              L ((1 - u) / u)) * v ^ (-a - 1) := by ring
        _ ≤ ((1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-|x| / √(1 + v * τ ^ 2)) *
              L v) * v ^ (-a - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul hrpow_ge hexp_ge (Real.exp_nonneg _) (by positivity))
                hLv_ge hLu_pos.le (by positivity))
              (Real.rpow_nonneg hv_pos.le _)
        _ = (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-|x| / √(1 + v * τ ^ 2)) *
              v ^ (-a - 1) * L v := by ring
    rw [hrpow_int] at hIoc_ge
    calc c_den * τ ^ (2 * a) * Real.exp (-u ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) * |x|)
        = (L ((1 - u) / u) * (u * δ / 2) ^ (1 / 2 : ℝ) *
            Real.exp (-u ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) * |x|)) *
            (a⁻¹ * (1 - (2 : ℝ) ^ (-a)) * ((1 - u * δ) / (u * δ)) ^ (-a) * τ ^ (2 * a)) := by
          dsimp only [c_den]; ring
      _ ≤ ∫ v in Ioc A (2 * A), (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v := hIoc_ge
      _ ≤ ∫ v in Ioi (0 : ℝ), (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v := hset_le
  have hden_pos : 0 < c_den * τ ^ (2 * a) * Real.exp (-u ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) * |x|) :=
    mul_pos (mul_pos hc_den_pos (Real.rpow_pos_of_pos hτ0 _)) (Real.exp_pos _)
  have hnum_nn : 0 ≤ Real.exp (-u ^ (1 / 2 : ℝ) * |x|) * K⁻¹ :=
    mul_nonneg (Real.exp_nonneg _) (inv_nonneg.mpr h.K_pos.le)
  calc (∫ v in Ioi (0 : ℝ), g v * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v) /
      (∫ v in Ioi (0 : ℝ), (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v)
      ≤ (Real.exp (-u ^ (1 / 2 : ℝ) * |x|) * K⁻¹) /
          (c_den * τ ^ (2 * a) * Real.exp (-u ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) * |x|)) :=
        div_le_div₀ hnum_nn hnum_le hden_pos hden_ge
    _ = (K⁻¹ / c_den) * (τ ^ (2 * a))⁻¹ *
          (Real.exp (-u ^ (1 / 2 : ℝ) * |x|) /
            Real.exp (-u ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) * |x|)) := by ring
    _ = C * τ ^ (-2 * a) * Real.exp (-u ^ (1 / 2 : ℝ) * (1 - δ ^ (1 / 2 : ℝ)) * |x|) := by
        rw [← Real.rpow_neg hτ0.le, show -(2 * a) = -2 * a by ring, ← Real.exp_sub]
        congr 2; ring

/-- Successive integration by parts bound for the lower incomplete gamma
function: `γ(2a + 3, R) ≤ (2a + 2)(2a + 1) γ(2a + 1, R)` for `a > 0` and `R ≥ 0`. -/
private lemma lem_exp3_gamma_ratio {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    TauCeti.lowerIncompleteGamma (2 * a + 3) R ≤
      (2 * a + 2) * (2 * a + 1) * TauCeti.lowerIncompleteGamma (2 * a + 1) R := by
  have hstep1 := TauCeti.lowerIncompleteGamma_add_one (by linarith : 0 < 2 * a + 2) hR
  rw [show 2 * a + 2 + 1 = 2 * a + 3 by ring] at hstep1
  have hstep2 := TauCeti.lowerIncompleteGamma_add_one (by linarith : 0 < 2 * a + 1) hR
  rw [show 2 * a + 1 + 1 = 2 * a + 2 by ring] at hstep2
  have h1 : TauCeti.lowerIncompleteGamma (2 * a + 3) R ≤
      (2 * a + 2) * TauCeti.lowerIncompleteGamma (2 * a + 2) R := by
    linarith [mul_nonneg (Real.rpow_nonneg hR (2 * a + 2)) (Real.exp_nonneg (-R))]
  have h2 : TauCeti.lowerIncompleteGamma (2 * a + 2) R ≤
      (2 * a + 1) * TauCeti.lowerIncompleteGamma (2 * a + 1) R := by
    linarith [mul_nonneg (Real.rpow_nonneg hR (2 * a + 1)) (Real.exp_nonneg (-R))]
  have h2a2_pos : 0 < 2 * a + 2 := by linarith
  calc TauCeti.lowerIncompleteGamma (2 * a + 3) R
      ≤ (2 * a + 2) * TauCeti.lowerIncompleteGamma (2 * a + 2) R := h1
    _ ≤ (2 * a + 2) * ((2 * a + 1) * TauCeti.lowerIncompleteGamma (2 * a + 1) R) :=
        mul_le_mul_of_nonneg_left h2 h2a2_pos.le
    _ = (2 * a + 2) * (2 * a + 1) * TauCeti.lowerIncompleteGamma (2 * a + 1) R := by ring

/-- Change-of-variables and incomplete gamma bound (`\label{eq:l3-exp-2}`--`\label{eq:l3-exp-3}`)
on `Ioi B` where `B = (1 - u) / (u * τ ^ 2)`. -/
private lemma lem_exp3_cov_bound {a u τ x : ℝ} (ha : 0 < a) (hu0 : 0 < u) (hu1 : u < 1)
    (hτ0 : 0 < τ) (hx : x ≠ 0) :
    let B := (1 - u) / (u * τ ^ 2)
    ∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) ≤
      ((1 - u) ^ (-a - 1) * ((2 * a + 2) * (2 * a + 1)) / x ^ 2) *
        ∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) := by
  intro B
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ0
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hB_pos : 0 < B := div_pos h1u (mul_pos hu0 hτ2)
  let R : ℝ := u ^ (1 / 2 : ℝ) * |x|
  have hR_pos : 0 < R := mul_pos (Real.rpow_pos_of_pos hu0 _) hx_pos
  have hR_sq : R ^ 2 = u * x ^ 2 := by
    dsimp only [R]
    rw [mul_pow, ← Real.rpow_natCast (u ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hu0.le, sq_abs]
    norm_num
  let φ : ℝ → ℝ := fun t ↦ (τ ^ 2)⁻¹ * (x ^ 2 * (t ^ 2)⁻¹ - 1)
  let φ' : ℝ → ℝ := fun t ↦ -2 * (τ ^ 2)⁻¹ * x ^ 2 * (t ^ 3)⁻¹
  have hφ_deriv : ∀ t ∈ Ioo (0 : ℝ) R, HasDerivWithinAt φ (φ' t) (Ioo (0 : ℝ) R) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hpow2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hinv2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t :=
      hpow2.inv (pow_ne_zero 2 ht0)
    have hfull : HasDerivAt φ (φ' t) t := by
      convert ((hinv2.const_mul (x ^ 2)).sub_const 1).const_mul (τ ^ 2)⁻¹ using 1
      dsimp only [φ']
      field_simp [ht0, hτ2.ne']
    exact hfull.hasDerivWithinAt
  have hφ'_ne : ∀ t ∈ Ioo (0 : ℝ) R, φ' t ≠ 0 := by
    intro t ht
    dsimp only [φ']
    have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht.1.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero hτ2.ne')) hx2_pos.ne')
      (inv_ne_zero ht3)
  have hφ_image : φ '' Ioo (0 : ℝ) R = Ioi B := by
    ext v
    simp only [mem_image, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨t, ⟨ht0, htR⟩, rfl⟩
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht0
      have ht2_lt : t ^ 2 < u * x ^ 2 := by
        calc t ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos ht0, abs_of_pos hR_pos])
          _ = u * x ^ 2 := hR_sq
      have hdiv_gt : u⁻¹ < x ^ 2 * (t ^ 2)⁻¹ := by
        rw [inv_lt_comm₀ hu0 (mul_pos hx2_pos (inv_pos.mpr ht2_pos)),
          mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hx2_pos]
        linarith
      dsimp only [φ, B]
      rw [div_lt_iff₀ (mul_pos hu0 hτ2)]
      have h2 := mul_lt_mul_of_pos_left hdiv_gt hu0
      rw [mul_inv_cancel₀ hu0.ne'] at h2
      have h3 : (τ ^ 2)⁻¹ * (x ^ 2 * (t ^ 2)⁻¹ - 1) * (u * τ ^ 2) =
          u * (x ^ 2 * (t ^ 2)⁻¹) - u := by field_simp [hτ2.ne']
      linarith
    · intro hvB
      have hv_pos : 0 < v := hB_pos.trans hvB
      have h1vτ : 0 < 1 + v * τ ^ 2 := by positivity
      have h1vτ_gt : u⁻¹ < 1 + v * τ ^ 2 := by
        dsimp only [B] at hvB
        rw [div_lt_iff₀ (mul_pos hu0 hτ2)] at hvB
        rw [inv_eq_one_div, div_lt_iff₀ hu0]; linarith
      refine ⟨|x| / √(1 + v * τ ^ 2), ⟨div_pos hx_pos (Real.sqrt_pos.mpr h1vτ), ?_⟩, ?_⟩
      · dsimp only [R]
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr h1vτ),
          show u ^ (1 / 2 : ℝ) * |x| * √(1 + v * τ ^ 2) =
            (u ^ (1 / 2 : ℝ) * √(1 + v * τ ^ 2)) * |x| by ring,
          lt_mul_iff_one_lt_left hx_pos, Real.sqrt_eq_rpow]
        have h1 : (u⁻¹) ^ (1 / 2 : ℝ) < (1 + v * τ ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_lt_rpow (inv_nonneg.mpr hu0.le) h1vτ_gt (by norm_num)
        rw [Real.inv_rpow hu0.le] at h1
        have h2 := mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hu0 (1 / 2 : ℝ))
        rwa [mul_inv_cancel₀ (Real.rpow_pos_of_pos hu0 (1 / 2 : ℝ)).ne'] at h2
      · dsimp only [φ]
        rw [div_pow, sq_abs, Real.sq_sqrt h1vτ.le, inv_div, mul_div_cancel₀ _ hx2_pos.ne']
        field_simp [hτ2.ne']; ring
  have hcov_common : ∀ t ∈ Ioo (0 : ℝ) R,
      |φ' t| * (Real.exp (-|x| / √(1 + φ t * τ ^ 2)) * (φ t) ^ (-a - 1)) =
      2 * τ ^ (2 * a) * x ^ 2 * (t ^ 3)⁻¹ * t ^ (2 * a + 2) *
        (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht0
    have ht2_lt : t ^ 2 < x ^ 2 := by
      have h1 : R ^ 2 < x ^ 2 := by rw [hR_sq]; nlinarith [hx2_pos]
      have h2 : t ^ 2 < R ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos ht0, abs_of_pos hR_pos]; exact ht.2)
      linarith
    have hsub_pos : 0 < x ^ 2 - t ^ 2 := sub_pos.mpr ht2_lt
    have h1φ : 1 + φ t * τ ^ 2 = x ^ 2 / t ^ 2 := by
      dsimp only [φ]; field_simp [hτ2.ne', ht2_pos.ne']; ring
    have hsqrt_φ : √(1 + φ t * τ ^ 2) = |x| / t := by
      rw [h1φ, Real.sqrt_div (sq_nonneg x), Real.sqrt_sq_eq_abs, Real.sqrt_sq ht0.le]
    have hφ_eq : φ t = (x ^ 2 - t ^ 2) * (τ ^ 2 * t ^ 2)⁻¹ := by
      dsimp only [φ]; field_simp [hτ2.ne', ht2_pos.ne']
    have hφ_pow : (φ t) ^ (-a - 1) = (x ^ 2 - t ^ 2) ^ (-a - 1) * τ ^ (2 * a + 2) *
        t ^ (2 * a + 2) := by
      rw [hφ_eq, Real.mul_rpow hsub_pos.le (inv_nonneg.mpr (by positivity)),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        Real.mul_rpow hτ2.le ht2_pos.le, ← Real.rpow_natCast τ 2, ← Real.rpow_natCast t 2,
        ← Real.rpow_mul hτ0.le, ← Real.rpow_mul ht0.le]
      have he1 : ((2 : ℕ) : ℝ) * -(-a - 1) = 2 * a + 2 := by norm_num; ring
      rw [he1]; ring
    have habs_φ' : |φ' t| = 2 * (τ ^ 2)⁻¹ * x ^ 2 * (t ^ 3)⁻¹ := by
      dsimp only [φ']
      have hneg : -2 * (τ ^ 2)⁻¹ * x ^ 2 * (t ^ 3)⁻¹ =
          -(2 * (τ ^ 2)⁻¹ * x ^ 2 * (t ^ 3)⁻¹) := by ring
      rw [hneg, abs_neg, abs_of_pos (by positivity)]
    have hexp_φ : Real.exp (-|x| / √(1 + φ t * τ ^ 2)) = Real.exp (-t) := by
      rw [hsqrt_φ]; congr 1; field_simp [ht0.ne', hx_pos.ne']
    have htau_comb : (τ ^ 2)⁻¹ * τ ^ (2 * a + 2) = τ ^ (2 * a) := by
      rw [← Real.rpow_natCast τ 2, ← Real.rpow_neg hτ0.le, ← Real.rpow_add hτ0]; congr 1; ring
    rw [habs_φ', hexp_φ, hφ_pow]
    calc 2 * (τ ^ 2)⁻¹ * x ^ 2 * (t ^ 3)⁻¹ *
          (Real.exp (-t) * ((x ^ 2 - t ^ 2) ^ (-a - 1) * τ ^ (2 * a + 2) * t ^ (2 * a + 2)))
        = 2 * ((τ ^ 2)⁻¹ * τ ^ (2 * a + 2)) * x ^ 2 * (t ^ 3)⁻¹ * t ^ (2 * a + 2) *
            (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t) := by ring
      _ = 2 * τ ^ (2 * a) * x ^ 2 * (t ^ 3)⁻¹ * t ^ (2 * a + 2) *
            (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t) := by rw [htau_comb]
  have hcov_p : ∀ (p c : ℝ),
      (∀ t ∈ Ioo (0 : ℝ) R, (1 + φ t * τ ^ 2) ^ p = c * t ^ (-2 * p)) →
      ∫ v in Ioi B, (1 + v * τ ^ 2) ^ p * Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) =
        ∫ t in Ioo (0 : ℝ) R, 2 * τ ^ (2 * a) * x ^ 2 * c *
          (t ^ (-2 * p) * (t ^ 3)⁻¹ * t ^ (2 * a + 2)) *
          (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t) := by
    intro p c hp
    rw [← hφ_image,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul_of_ne_zero
        (convex_Ioo 0 R) hφ_deriv hφ'_ne]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    calc |φ' t| • ((1 + φ t * τ ^ 2) ^ p *
          Real.exp (-|x| / √(1 + φ t * τ ^ 2)) * (φ t) ^ (-a - 1))
        = (|φ' t| * (Real.exp (-|x| / √(1 + φ t * τ ^ 2)) * (φ t) ^ (-a - 1))) *
            (1 + φ t * τ ^ 2) ^ p := by rw [smul_eq_mul]; ring
      _ = (2 * τ ^ (2 * a) * x ^ 2 * (t ^ 3)⁻¹ * t ^ (2 * a + 2) *
            (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t)) * (c * t ^ (-2 * p)) := by
          rw [hcov_common t ht, hp t ht]
      _ = 2 * τ ^ (2 * a) * x ^ 2 * c * (t ^ (-2 * p) * (t ^ 3)⁻¹ * t ^ (2 * a + 2)) *
            (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t) := by ring
  have hcov_num : ∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) *
      Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) =
      ∫ t in Ioo (0 : ℝ) R, 2 * τ ^ (2 * a) * |x|⁻¹ * t ^ (2 * a + 2) *
        (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t) := by
    rw [hcov_p (-(3 / 2 : ℝ)) ((|x| ^ 3)⁻¹) (fun t ht ↦ by
      have ht0 : 0 < t := ht.1
      have h1φ : 1 + φ t * τ ^ 2 = x ^ 2 / t ^ 2 := by
        dsimp only [φ]; field_simp [hτ2.ne', (sq_pos_of_pos ht0).ne']; ring
      rw [h1φ, ← sq_abs x, Real.rpow_neg (by positivity),
        Real.div_rpow (sq_nonneg |x|) (sq_nonneg t), inv_div, div_eq_mul_inv,
        ← Real.rpow_natCast |x| 2, ← Real.rpow_natCast t 2,
        ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul ht0.le]
      norm_num [mul_comm])]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have ht3 : t ^ (-2 * -(3 / 2 : ℝ)) = t ^ 3 := by
      rw [show -2 * -(3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hx_comb : x ^ 2 * (|x| ^ 3)⁻¹ = |x|⁻¹ := by rw [← sq_abs x]; field_simp [hx_pos.ne']
    rw [ht3]
    calc 2 * τ ^ (2 * a) * x ^ 2 * (|x| ^ 3)⁻¹ * (t ^ 3 * (t ^ 3)⁻¹ * t ^ (2 * a + 2)) *
          (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t)
        = 2 * τ ^ (2 * a) * (x ^ 2 * (|x| ^ 3)⁻¹) * (t ^ 3 * (t ^ 3)⁻¹) * t ^ (2 * a + 2) *
            (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t) := by ring
      _ = 2 * τ ^ (2 * a) * |x|⁻¹ * t ^ (2 * a + 2) * (x ^ 2 - t ^ 2) ^ (-a - 1) *
            Real.exp (-t) := by rw [hx_comb, mul_inv_cancel₀ (pow_ne_zero 3 ht0.ne'), mul_one]
  have hcov_den : ∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) =
      ∫ t in Ioo (0 : ℝ) R, 2 * τ ^ (2 * a) * |x| * t ^ (2 * a) *
        (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t) := by
    rw [hcov_p (-(1 / 2 : ℝ)) (|x|⁻¹) (fun t ht ↦ by
      have ht0 : 0 < t := ht.1
      have h1φ : 1 + φ t * τ ^ 2 = x ^ 2 / t ^ 2 := by
        dsimp only [φ]; field_simp [hτ2.ne', (sq_pos_of_pos ht0).ne']; ring
      rw [h1φ, ← sq_abs x, Real.rpow_neg (by positivity),
        Real.div_rpow (sq_nonneg |x|) (sq_nonneg t), inv_div,
        ← Real.rpow_natCast |x| 2, ← Real.rpow_natCast t 2,
        ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul ht0.le]
      norm_num [div_eq_mul_inv, mul_comm])]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have ht1 : t ^ (-2 * -(1 / 2 : ℝ)) = t := by
      rw [show -2 * -(1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    have ht_comb : t * (t ^ 3)⁻¹ * t ^ (2 * a + 2) = t ^ (2 * a) := by
      have ht_pow3 : t ^ (2 * a + 2) = t ^ 2 * t ^ (2 * a) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]; congr 1; ring
      rw [ht_pow3]; field_simp [ht0.ne']
    have hx_comb : x ^ 2 * |x|⁻¹ = |x| := by rw [← sq_abs x]; field_simp [hx_pos.ne']
    rw [ht1]
    calc 2 * τ ^ (2 * a) * x ^ 2 * |x|⁻¹ * (t * (t ^ 3)⁻¹ * t ^ (2 * a + 2)) *
          (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t)
        = 2 * τ ^ (2 * a) * (x ^ 2 * |x|⁻¹) * (t * (t ^ 3)⁻¹ * t ^ (2 * a + 2)) *
            (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t) := by ring
      _ = 2 * τ ^ (2 * a) * |x| * t ^ (2 * a) * (x ^ 2 - t ^ 2) ^ (-a - 1) *
            Real.exp (-t) := by rw [hx_comb, ht_comb]
  have hgam_num_eval : ∫ t in Ioo (0 : ℝ) R, t ^ (2 * a + 2) * Real.exp (-t) =
      TauCeti.lowerIncompleteGamma (2 * a + 3) R := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR_pos.le,
      TauCeti.lowerIncompleteGamma_eq_integral hR_pos.le]
    congr 1; ext t; ring_nf
  have hgam_den_eval : ∫ t in Ioo (0 : ℝ) R, t ^ (2 * a) * Real.exp (-t) =
      TauCeti.lowerIncompleteGamma (2 * a + 1) R := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR_pos.le,
      TauCeti.lowerIncompleteGamma_eq_integral hR_pos.le]
    congr 1; ext t; ring_nf
  have hgam_num_int : IntegrableOn (fun t : ℝ ↦ t ^ (2 * a + 2) * Real.exp (-t)) (Ioo 0 R) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le]
    exact TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < 2 * a + 2) 0 R
  have hgam_den_int : IntegrableOn (fun t : ℝ ↦ t ^ (2 * a) * Real.exp (-t)) (Ioo 0 R) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le]
    exact TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < 2 * a) 0 R
  have hsub_Ioo : ∀ t ∈ Ioo (0 : ℝ) R, (1 - u) * x ^ 2 ≤ x ^ 2 - t ^ 2 ∧ 0 < x ^ 2 - t ^ 2 := by
    intro t ht
    have ht2_lt : t ^ 2 < u * x ^ 2 := by
      calc t ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos ht.1, abs_of_pos hR_pos]; exact ht.2)
        _ = u * x ^ 2 := hR_sq
    have hge : (1 - u) * x ^ 2 ≤ x ^ 2 - t ^ 2 := by linarith
    exact ⟨hge, lt_of_lt_of_le (by positivity) hge⟩
  have hrpow_sub_le : ∀ t ∈ Ioo (0 : ℝ) R,
      (x ^ 2 - t ^ 2) ^ (-a - 1) ≤ ((1 - u) * x ^ 2) ^ (-a - 1) := by
    intro t ht
    obtain ⟨hsub_ge, hsub_pos⟩ := hsub_Ioo t ht
    rw [show -a - 1 = -(a + 1) by ring, Real.rpow_neg hsub_pos.le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hsub_ge (by linarith))
  have hnum_t_le : ∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) *
      Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) ≤
      (2 * τ ^ (2 * a) * |x|⁻¹ * ((1 - u) * x ^ 2) ^ (-a - 1)) *
        TauCeti.lowerIncompleteGamma (2 * a + 3) R := by
    rw [hcov_num, ← hgam_num_eval, ← integral_const_mul]
    have hmeas_n : Measurable fun t : ℝ ↦ 2 * τ ^ (2 * a) * |x|⁻¹ * t ^ (2 * a + 2) *
        (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t) := by fun_prop
    have hpt_n : ∀ t ∈ Ioo (0 : ℝ) R, 2 * τ ^ (2 * a) * |x|⁻¹ * t ^ (2 * a + 2) *
        (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t) ≤
        (2 * τ ^ (2 * a) * |x|⁻¹ * ((1 - u) * x ^ 2) ^ (-a - 1)) *
          (t ^ (2 * a + 2) * Real.exp (-t)) := fun t ht ↦ by
      calc 2 * τ ^ (2 * a) * |x|⁻¹ * t ^ (2 * a + 2) *
            (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t)
          = (2 * τ ^ (2 * a) * |x|⁻¹ * (t ^ (2 * a + 2) * Real.exp (-t))) *
              (x ^ 2 - t ^ 2) ^ (-a - 1) := by ring
        _ ≤ (2 * τ ^ (2 * a) * |x|⁻¹ * (t ^ (2 * a + 2) * Real.exp (-t))) *
              ((1 - u) * x ^ 2) ^ (-a - 1) :=
            mul_le_mul_of_nonneg_left (hrpow_sub_le t ht)
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hτ0.le _))
                (inv_nonneg.mpr (abs_nonneg x)))
                (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_nonneg _)))
        _ = (2 * τ ^ (2 * a) * |x|⁻¹ * ((1 - u) * x ^ 2) ^ (-a - 1)) *
              (t ^ (2 * a + 2) * Real.exp (-t)) := by ring
    refine setIntegral_mono_on
      ((hgam_num_int.const_mul (2 * τ ^ (2 * a) * |x|⁻¹ * ((1 - u) * x ^ 2) ^ (-a - 1))).mono'
        hmeas_n.aestronglyMeasurable
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have ht0 : 0 < t := ht.1; have hsub_pos := (hsub_Ioo t ht).2
          have h1 : 0 ≤ τ ^ (2 * a) := Real.rpow_nonneg hτ0.le _
          have h2 : 0 ≤ t ^ (2 * a + 2) := Real.rpow_nonneg ht0.le _
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1)
              (inv_nonneg.mpr (abs_nonneg x))) h2)
            (Real.rpow_nonneg hsub_pos.le _)) (Real.exp_nonneg _))]
          exact hpt_n t ht))
      (hgam_num_int.const_mul _) measurableSet_Ioo hpt_n
  have hden_t_ge : (2 * τ ^ (2 * a) * |x| * (x ^ 2) ^ (-a - 1)) *
      TauCeti.lowerIncompleteGamma (2 * a + 1) R ≤
      ∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) := by
    rw [hcov_den, ← hgam_den_eval, ← integral_const_mul]
    have hmeas_d : Measurable fun t : ℝ ↦ 2 * τ ^ (2 * a) * |x| * t ^ (2 * a) *
        (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t) := by fun_prop
    have hpt_d : ∀ t ∈ Ioo (0 : ℝ) R, 2 * τ ^ (2 * a) * |x| * t ^ (2 * a) *
        (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t) ≤
        (2 * τ ^ (2 * a) * |x| * ((1 - u) * x ^ 2) ^ (-a - 1)) *
          (t ^ (2 * a) * Real.exp (-t)) := fun t ht ↦ by
      calc 2 * τ ^ (2 * a) * |x| * t ^ (2 * a) * (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t)
          = (2 * τ ^ (2 * a) * |x| * (t ^ (2 * a) * Real.exp (-t))) *
              (x ^ 2 - t ^ 2) ^ (-a - 1) := by ring
        _ ≤ (2 * τ ^ (2 * a) * |x| * (t ^ (2 * a) * Real.exp (-t))) *
              ((1 - u) * x ^ 2) ^ (-a - 1) :=
            mul_le_mul_of_nonneg_left (hrpow_sub_le t ht)
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hτ0.le _))
                (abs_nonneg x))
                (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_nonneg _)))
        _ = (2 * τ ^ (2 * a) * |x| * ((1 - u) * x ^ 2) ^ (-a - 1)) *
              (t ^ (2 * a) * Real.exp (-t)) := by ring
    have hden_t_int : IntegrableOn (fun t : ℝ ↦ 2 * τ ^ (2 * a) * |x| * t ^ (2 * a) *
        (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t)) (Ioo 0 R) := by
      refine (hgam_den_int.const_mul
        (2 * τ ^ (2 * a) * |x| * ((1 - u) * x ^ 2) ^ (-a - 1))).mono'
        hmeas_d.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 < t := ht.1; have hsub_pos := (hsub_Ioo t ht).2
      have h1 : 0 ≤ τ ^ (2 * a) := Real.rpow_nonneg hτ0.le _
      have h2 : 0 ≤ t ^ (2 * a) := Real.rpow_nonneg ht0.le _
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) (abs_nonneg x)) h2)
        (Real.rpow_nonneg hsub_pos.le _)) (Real.exp_nonneg _))]
      exact hpt_d t ht
    refine setIntegral_mono_on (hgam_den_int.const_mul _) hden_t_int measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1; have hsub_pos := (hsub_Ioo t ht).2
    have hrpow_ge : (x ^ 2) ^ (-a - 1) ≤ (x ^ 2 - t ^ 2) ^ (-a - 1) := by
      rw [show -a - 1 = -(a + 1) by ring, Real.rpow_neg hx2_pos.le, Real.rpow_neg hsub_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hsub_pos _)
        (Real.rpow_le_rpow hsub_pos.le (by linarith [sq_nonneg t]) (by linarith))
    calc (2 * τ ^ (2 * a) * |x| * (x ^ 2) ^ (-a - 1)) * (t ^ (2 * a) * Real.exp (-t))
        = (2 * τ ^ (2 * a) * |x| * (t ^ (2 * a) * Real.exp (-t))) * (x ^ 2) ^ (-a - 1) := by ring
      _ ≤ (2 * τ ^ (2 * a) * |x| * (t ^ (2 * a) * Real.exp (-t))) *
            (x ^ 2 - t ^ 2) ^ (-a - 1) := mul_le_mul_of_nonneg_left hrpow_ge (by positivity)
      _ = 2 * τ ^ (2 * a) * |x| * t ^ (2 * a) *
            (x ^ 2 - t ^ 2) ^ (-a - 1) * Real.exp (-t) := by ring
  have hgam_den_pos : 0 < TauCeti.lowerIncompleteGamma (2 * a + 1) R := by
    have hreg := TauCeti.regularizedGamma_pos (by linarith : 0 < 2 * a + 1) hR_pos
    rw [TauCeti.regularizedGamma_eq_div, div_pos_iff] at hreg
    rcases hreg with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exfalso; linarith [Real.Gamma_pos_of_pos (by linarith : 0 < 2 * a + 1)]
  have hden_pos : 0 < (2 * τ ^ (2 * a) * |x| * (x ^ 2) ^ (-a - 1)) *
      TauCeti.lowerIncompleteGamma (2 * a + 1) R := by
    have h1 : 0 < τ ^ (2 * a) := Real.rpow_pos_of_pos hτ0 _
    have h2 : 0 < (x ^ 2) ^ (-a - 1) := Real.rpow_pos_of_pos hx2_pos _; positivity
  have hnum_nn : 0 ≤ (2 * τ ^ (2 * a) * |x|⁻¹ * ((1 - u) * x ^ 2) ^ (-a - 1)) *
      ((2 * a + 2) * (2 * a + 1) * TauCeti.lowerIncompleteGamma (2 * a + 1) R) := by
    have h1 : 0 ≤ τ ^ (2 * a) := Real.rpow_nonneg hτ0.le _
    have h2 : 0 ≤ ((1 - u) * x ^ 2) ^ (-a - 1) := Real.rpow_nonneg (by positivity) _
    have h3 : 0 ≤ (2 * a + 2) * (2 * a + 1) := by nlinarith
    exact mul_nonneg (by positivity) (mul_nonneg h3 hgam_den_pos.le)
  have hdiv_bound : (∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1)) /
      (∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1)) ≤
      (1 - u) ^ (-a - 1) * ((2 * a + 2) * (2 * a + 1)) / x ^ 2 := by
    calc (∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1)) /
        (∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1))
        ≤ ((2 * τ ^ (2 * a) * |x|⁻¹ * ((1 - u) * x ^ 2) ^ (-a - 1)) *
            ((2 * a + 2) * (2 * a + 1) * TauCeti.lowerIncompleteGamma (2 * a + 1) R)) /
          ((2 * τ ^ (2 * a) * |x| * (x ^ 2) ^ (-a - 1)) *
            TauCeti.lowerIncompleteGamma (2 * a + 1) R) :=
          div_le_div₀ hnum_nn
            (hnum_t_le.trans (mul_le_mul_of_nonneg_left (lem_exp3_gamma_ratio ha hR_pos.le)
              (by positivity)))
            hden_pos hden_t_ge
      _ = (1 - u) ^ (-a - 1) * ((2 * a + 2) * (2 * a + 1)) / x ^ 2 := by
          have h1 : 2 * τ ^ (2 * a) ≠ 0 := mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos hτ0 _).ne'
          have h2 : (x ^ 2) ^ (-a - 1) ≠ 0 := (Real.rpow_pos_of_pos hx2_pos _).ne'
          have hfac : (2 * τ ^ (2 * a) * |x|⁻¹ * ((1 - u) * x ^ 2) ^ (-a - 1)) *
              ((2 * a + 2) * (2 * a + 1) * TauCeti.lowerIncompleteGamma (2 * a + 1) R) =
              ((1 - u) ^ (-a - 1) * ((2 * a + 2) * (2 * a + 1)) * |x|⁻¹) *
                (2 * τ ^ (2 * a) * (x ^ 2) ^ (-a - 1) *
                  TauCeti.lowerIncompleteGamma (2 * a + 1) R) := by
            rw [Real.mul_rpow h1u.le hx2_pos.le]; ring
          have hden_fac : (2 * τ ^ (2 * a) * |x| * (x ^ 2) ^ (-a - 1)) *
              TauCeti.lowerIncompleteGamma (2 * a + 1) R =
              |x| * (2 * τ ^ (2 * a) * (x ^ 2) ^ (-a - 1) *
                TauCeti.lowerIncompleteGamma (2 * a + 1) R) := by ring
          rw [hfac, hden_fac,
            mul_div_mul_right _ _ (mul_ne_zero (mul_ne_zero h1 h2) hgam_den_pos.ne'), ← sq_abs x]
          field_simp [hx_pos.ne']
  exact (div_le_iff₀ (hden_pos.trans_le hden_t_ge)).mp hdiv_bound

/-- **Lemma 3 of `arXiv:2607.29498v1`**:
under `IsGlobalLocalScalePrior a K M L`, for any `0 < u < 1`, there exists `C > 0` such that
for every `τ ∈ Ioo 0 1` and every nonzero `x : ℝ`,
`∫ q, (if shrinkageKappa τ q.1.1 ≤ u then shrinkageKappa τ q.1.1 else 0)
  ∂(globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x) ≤ C / x ^ 2`. -/
theorem lem_exp3 (h : IsGlobalLocalScalePrior a K M L)
    [IsProbabilityMeasure (localScaleMeasure a K L)] {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ C > 0, ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ, x ≠ 0 →
      ∫ q, (if shrinkageKappa τ q.1.1 ≤ u then shrinkageKappa τ q.1.1 else 0)
          ∂(globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x) ≤
        C / x ^ 2 := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hLu_pos : 0 < L ((1 - u) / u) := (h.bounds ((1 - u) / u) (div_pos h1u hu0)).1
  have hM : 0 < M := h.M_pos
  let C : ℝ := (M / L ((1 - u) / u)) * (1 - u) ^ (-a - 1) * ((2 * a + 2) * (2 * a + 1))
  have hC_pos : 0 < C := by
    dsimp only [C]
    have h1 : 0 < (1 - u) ^ (-a - 1) := Real.rpow_pos_of_pos h1u _
    have h2 : 0 < (2 * a + 2) * (2 * a + 1) := by nlinarith [h.a_pos]
    positivity
  refine ⟨C, hC_pos, fun τ hτ x hx ↦ ?_⟩
  have hτ0 : 0 < τ := hτ.1; have hτ1 : τ < 1 := hτ.2
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ0; have hτ2_lt : τ ^ 2 < 1 := by nlinarith
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  let g : ℝ → ℝ := fun v ↦ if shrinkageKappa τ v ≤ u then shrinkageKappa τ v else 0
  have hκ_meas : Measurable (shrinkageKappa τ) :=
    (measurable_const.add (measurable_id.mul_const (τ ^ 2))).inv
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_le hκ_meas measurable_const) hκ_meas measurable_const
  have hg_bounds : ∀ v > 0, 0 ≤ g v ∧ g v ≤ 1 := fun v hv ↦ by
    dsimp only [g]; split_ifs
    · exact ⟨shrinkageKappa_nonneg τ hv.le, shrinkageKappa_le_one τ hv.le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hg_bd : ∀ v > 0, |g v| ≤ 1 := fun v hv ↦ by
    rw [abs_of_nonneg (hg_bounds v hv).1]; exact (hg_bounds v hv).2
  rw [integral_shrinkage_globalLocalPosterior_exp h hτ0 x hg_meas hg_bd]
  let B : ℝ := (1 - u) / (u * τ ^ 2); have hB_pos : 0 < B := div_pos h1u (mul_pos hu0 hτ2)
  have hB_gt_u : (1 - u) / u < B := by
    dsimp only [B]; rw [div_lt_div_iff₀ hu0 (mul_pos hu0 hτ2)]; nlinarith [mul_pos h1u hu0]
  have hmeas_base : Measurable fun v : ℝ ↦ (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) := by fun_prop
  have hnum_int := integrableOn_exp_num_of_le_one h τ x hg_meas hg_bounds
  have hnum_IoiB : (∫ v in Ioi (0 : ℝ), g v * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v) ≤
      M * ∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) := by
    rw [← Ioo_union_Ici_eq_Ioi hB_pos,
      setIntegral_union
        (Set.disjoint_left.mpr fun (v : ℝ) (h1 : v ∈ Ioo 0 B) (h2 : v ∈ Ici B) ↦
          not_lt.mpr h2 h1.2)
        measurableSet_Ici
        (hnum_int.mono_set Ioo_subset_Ioi_self) (hnum_int.mono_set (Ici_subset_Ioi.mpr hB_pos))]
    have hIoo0 : ∫ v in Ioo (0 : ℝ) B, g v * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v = 0 := by
      refine setIntegral_zero_of_forall_mem fun v hv ↦ ?_
      have hnot : ¬(shrinkageKappa τ v ≤ u) :=
        not_le.mpr ((lt_shrinkageKappa_iff hu0 hτ0 hv.1.le).mpr hv.2)
      simp [g, hnot]
    rw [hIoo0, zero_add, setIntegral_congr_set Ioi_ae_eq_Ici.symm, ← integral_const_mul]
    have hrhs_int : IntegrableOn (fun v ↦ M * ((1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1))) (Ioi B) := by
      refine (((h.integrableOn_one_add_mul_sq_rpow_neg_half τ).mono_set
        (Ioi_subset_Ioi hB_pos.le)).const_mul (M / L ((1 - u) / u))).mono' ?_ ?_
      · exact (measurable_const.mul
          ((((measurable_const.add (measurable_id.mul_const (τ ^ 2))).pow_const
            (-(3 / 2 : ℝ))).mul
            ((measurable_const.div
              ((measurable_const.add (measurable_id.mul_const (τ ^ 2))).sqrt)).exp)).mul
            (measurable_id.pow_const (-a - 1)))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        have hv_gt : B < v := hv; have hv_pos : 0 < v := hB_pos.trans hv_gt
        have h1vτ : 1 ≤ 1 + v * τ ^ 2 := by linarith [mul_pos hv_pos hτ2]
        have hLv_ge : L ((1 - u) / u) ≤ L v :=
          h.monotoneOn (div_pos h1u hu0) hv_pos (hB_gt_u.trans hv_gt).le
        have hrpow_le : (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h1vτ (by norm_num)
        have hexp_le : Real.exp (-|x| / √(1 + v * τ ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg x))
            (Real.sqrt_nonneg _))
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 : (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) * Real.exp (-|x| / √(1 + v * τ ^ 2)) *
            v ^ (-a - 1) * L ((1 - u) / u) ≤
            (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) * v ^ (-a - 1) * L v := by
          have hstep1 := mul_le_mul hrpow_le hexp_le (Real.exp_nonneg _) (by positivity)
          have hstep2 := mul_le_mul_of_nonneg_right hstep1 (Real.rpow_nonneg hv_pos.le (-a - 1))
          have hstep3 := mul_le_mul hstep2 hLv_ge hLu_pos.le (by positivity)
          linarith [show (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) * 1 * v ^ (-a - 1) * L v =
            (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) * v ^ (-a - 1) * L v by ring]
        rw [div_mul_eq_mul_div, le_div_iff₀ hLu_pos]; nlinarith [hM]
    refine setIntegral_mono_on (hnum_int.mono_set (Ioi_subset_Ioi hB_pos.le)) hrhs_int
      measurableSet_Ioi fun v hv ↦ ?_
    have hv_gt : B < v := hv; have hv_pos : 0 < v := hB_pos.trans hv_gt
    have h1vτ : 0 < 1 + v * τ ^ 2 := by positivity
    have hcond : (1 + v * τ ^ 2)⁻¹ ≤ u := by
      rw [← shrinkageKappa_def, ← not_lt, lt_shrinkageKappa_iff hu0 hτ0 hv_pos.le]
      exact not_lt.mpr hv_gt.le
    have hpow_comb : (1 + v * τ ^ 2)⁻¹ * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) =
        (1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h1vτ]; congr 1; norm_num
    simp only [g, shrinkageKappa_def, hcond, ↓reduceIte]
    calc (1 + v * τ ^ 2)⁻¹ * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v
        = ((1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) * Real.exp (-|x| / √(1 + v * τ ^ 2)) *
            v ^ (-a - 1)) * L v := by rw [hpow_comb]
      _ ≤ ((1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) * Real.exp (-|x| / √(1 + v * τ ^ 2)) *
            v ^ (-a - 1)) * M := mul_le_mul_of_nonneg_left (h.bounds v hv_pos).2 (by positivity)
      _ = M * ((1 + v * τ ^ 2) ^ (-(3 / 2 : ℝ)) * Real.exp (-|x| / √(1 + v * τ ^ 2)) *
            v ^ (-a - 1)) := by ring
  have hint_B : IntegrableOn (fun v ↦ (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1)) (Ioi B) := by
    refine ((integrableOn_exp_denom h τ x).mono_set (Ioi_subset_Ioi hB_pos.le)).const_mul
      (L ((1 - u) / u))⁻¹ |>.mono' hmeas_base.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_gt : B < v := hv; have hv_pos : 0 < v := hB_pos.trans hv_gt
    have hLv_ge : L ((1 - u) / u) ≤ L v :=
      h.monotoneOn (div_pos h1u hu0) hv_pos (hB_gt_u.trans hv_gt).le
    rw [Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ hLu_pos]
    exact mul_le_mul_of_nonneg_left hLv_ge (by positivity)
  have hden_IoiB : L ((1 - u) / u) * ∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) ≤
      ∫ v in Ioi (0 : ℝ), (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v := by
    have hpt_ge : ∀ v ∈ Ioi B, L ((1 - u) / u) * ((1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1)) ≤
        (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v := fun v hv ↦ by
      have hv_gt : B < v := hv; have hv_pos : 0 < v := hB_pos.trans hv_gt
      have hLv_ge : L ((1 - u) / u) ≤ L v :=
        h.monotoneOn (div_pos h1u hu0) hv_pos (hB_gt_u.trans hv_gt).le
      calc L ((1 - u) / u) * ((1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1))
          = (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L ((1 - u) / u) := by ring
        _ ≤ (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v :=
            mul_le_mul_of_nonneg_left hLv_ge (by positivity)
    rw [← integral_const_mul]
    refine (setIntegral_mono_on (hint_B.const_mul _)
      ((integrableOn_exp_denom h τ x).mono_set (Ioi_subset_Ioi hB_pos.le))
      measurableSet_Ioi hpt_ge).trans
      (setIntegral_mono_set (integrableOn_exp_denom h τ x) ?_
        (Eventually.of_forall fun _ hv ↦ Ioi_subset_Ioi hB_pos.le hv))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := hv; exact mul_nonneg (by positivity) (h.bounds v hv_pos).1.le
  have hcov := lem_exp3_cov_bound h.a_pos hu0 hu1 hτ0 hx
  dsimp only at hcov
  have hden_pos : 0 < L ((1 - u) / u) * ∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) := by
    refine mul_pos hLu_pos ((integral_pos_iff_support_of_nonneg_ae ?_ hint_B).mpr ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv_pos : 0 < v := hB_pos.trans hv; positivity
    · have hsup : Ioi B ⊆ Function.support fun v ↦ (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) := fun v hv ↦ by
        have hv_pos : 0 < v := hB_pos.trans hv; exact ne_of_gt (by positivity)
      have hvol : 0 < volume.restrict (Ioi B) (Ioi B) := by
        rw [Measure.restrict_apply measurableSet_Ioi, Set.inter_self, Real.volume_Ioi]
        exact pos_iff_ne_zero.mpr ENNReal.top_ne_zero
      exact hvol.trans_le (measure_mono hsup)
  have hnum_nn : 0 ≤ M * (((1 - u) ^ (-a - 1) * ((2 * a + 2) * (2 * a + 1)) / x ^ 2) *
      ∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1)) := by
    have h1 : 0 ≤ (1 - u) ^ (-a - 1) := Real.rpow_nonneg h1u.le _
    have h2 : 0 ≤ (2 * a + 2) * (2 * a + 1) := by nlinarith [h.a_pos]
    have h3 : 0 ≤ ∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) :=
      setIntegral_nonneg measurableSet_Ioi fun v hv ↦ by
        have hv_pos : 0 < v := hB_pos.trans hv; positivity
    exact mul_nonneg hM.le (mul_nonneg (div_nonneg (mul_nonneg h1 h2) hx2_pos.le) h3)
  calc (∫ v in Ioi (0 : ℝ), g v * (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v) /
      (∫ v in Ioi (0 : ℝ), (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) * L v)
      ≤ (M * (((1 - u) ^ (-a - 1) * ((2 * a + 2) * (2 * a + 1)) / x ^ 2) *
          ∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1))) /
        (L ((1 - u) / u) * ∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1)) :=
        div_le_div₀ hnum_nn
          (hnum_IoiB.trans (mul_le_mul_of_nonneg_left hcov hM.le)) hden_pos hden_IoiB
    _ = C / x ^ 2 := by
        have hI_ne : (∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1)) ≠ 0 :=
          (pos_of_mul_pos_right hden_pos hLu_pos.le).ne'
        have hfac : M * (((1 - u) ^ (-a - 1) * ((2 * a + 2) * (2 * a + 1)) / x ^ 2) *
            ∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1)) =
            (M * ((1 - u) ^ (-a - 1) * ((2 * a + 2) * (2 * a + 1)) / x ^ 2)) *
              ∫ v in Ioi B, (1 + v * τ ^ 2) ^ (-(1 / 2 : ℝ)) *
                Real.exp (-|x| / √(1 + v * τ ^ 2)) * v ^ (-a - 1) := by ring
        rw [hfac, mul_div_mul_right _ _ hI_ne]; dsimp only [C]; ring

end ExponentialShrinkageLemmas

end Papers.arxiv_2607_29498
