module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Milanian, Alex Dytso, Martina
   Cardone, "$\alpha$-Mutual Information for the Gaussian Noise Channel", arXiv:2604.10922 (v3),
   https://arxiv.org/abs/2604.10922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10922.HighSNRDiscrete
public import Papers.arxiv_2604_10922.LowSNR
public import Papers.arxiv_2604_10922.ZeroSNRContinuity

import PaperLib.InformationTheory.Entropy.Differential
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.Renyi.Differential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2604_10922.GaussianChannelExamples
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Shannon I-MMSE, Discrete $\alpha = 1$ Limit, and Entropic Identities (`arXiv:2604.10922v3`)

Full Shannon ($\alpha = 1$) I-MMSE identity without moment restrictions, discrete $\alpha = 1$
high-SNR convergence $I_1(\mathsf{X}; \mathrm{snr}) \to H_1(\mathsf{X})$, and the new R\'enyi
entropy and differential R\'enyi entropy MMSE integral identities (Propositions 7 and 8) together
with exact verification on $\mathcal{N}(0, 1)$ for Milanian, Dytso, and Cardone, *"$\alpha$-Mutual
Information for the Gaussian Noise Channel"* (`arXiv:2604.10922v3`), proved under standard Lean
axioms.

## Main results

- `mmseAlpha_one_eq_inv_sub_smoothedFisherInfo`, `continuousOn_mmseAlpha_one`,
  `hasDerivAt_awgnAlphaMI_one_of_memLp_two`, `integrableOn_mmseAlpha_one_Ioo`,
  `awgnAlphaMI_one_toReal_eq_integral_mmseAlpha`,
  `awgnAlphaMI_one_toReal_eq_intervalIntegral_mmseAlpha`: Shannon ($\alpha = 1$) I-MMSE identity.
- `tendsto_awgnAlphaMI_one_atTop_of_diffusePart_eq_zero`,
  `tendsto_awgnAlphaMI_one_toReal_atTop_of_diffusePart_eq_zero`: discrete $\alpha = 1$ high-SNR
  convergence to Shannon entropy $H_1(\mathsf{X})$.
- `renyiEntropyRV_eq_improper_integral_mmseAlpha_of_lt_one`,
  `renyiEntropyRV_eq_lintegral_mmseAlpha_of_lt_one`,
  `renyiEntropyRV_one_eq_improper_integral_mmseAlpha`,
  `renyiEntropyRV_one_eq_lintegral_mmseAlpha`,
  `renyiEntropyRV_eq_improper_integral_mmseAlpha_of_one_lt`,
  `renyiEntropyRV_eq_lintegral_mmseAlpha_of_one_lt`: Proposition 7 (`prop:NewEntrDiscr`) for
  arbitrary purely atomic probability measures (`P.diffusePart = 0`).
- `renyiDiffEntropy_eq_improper_integral_mmseAlpha`,
  `renyiDiffEntropy_gaussianPDFReal_std_eq_improper_integral`: Proposition 8 (`prop:NewEntrCont`),
  generalized without the unused finite second-moment assumption, plus standard-normal verification.

## Source correspondence

- Proposition 7 (`\label{prop:NewEntrDiscr}`,
  `ArXiv_Revision_v2.tex:1035-1044`) and Proposition 8 (`\label{prop:NewEntrCont}`,
  `ArXiv_Revision_v2.tex:1048-1067`).
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

/-! ### Section 1: Shannon ($\alpha = 1$) I-MMSE Relationship -/

/-- Exact Fisher-information representation of the Shannon MMSE (`α = 1`) for every probability
measure `P` and `snr > 0`:
$\mathrm{mmse}_1(\mathsf{X}; \mathrm{snr}) = \mathrm{snr}^{-1} - \mathrm{snr}^{-2}
J(\mathsf{X} + \mathrm{snr}^{-1/2}\mathsf{Z})$. -/
theorem mmseAlpha_one_eq_inv_sub_smoothedFisherInfo (P : Measure ℝ) [IsProbabilityMeasure P]
    {snr : ℝ} (hsnr : 0 < snr) :
    mmseAlpha 1 P snr = snr⁻¹ - snr⁻¹ ^ 2 * gaussianSmoothedFisherInfo P snr⁻¹ := by
  have hB := densityFisherInfo_tiltedOutputPDF P one_pos hsnr (hasTiltedOutputPDF_one P hsnr)
  have hpdf : tiltedOutputPDF 1 P snr = gaussianSmoothedPDF P snr⁻¹ :=
    funext fun y ↦ (tiltedOutputPDF_one P hsnr y).trans (awgnOutputPDF_def P snr y)
  have hJ : densityFisherInfo (tiltedOutputPDF 1 P snr) = gaussianSmoothedFisherInfo P snr⁻¹ := by
    rw [hpdf, densityFisherInfo_eq_integral_densityScore_sq, gaussianSmoothedFisherInfo_def]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
    have hp := gaussianSmoothedPDF_pos P (inv_pos.mpr hsnr) y
    rw [densityScore_eq_deriv_div
      (hasDerivAt_gaussianSmoothedPDF P (inv_pos.mpr hsnr) y).differentiableAt hp]
    field_simp [hp.ne']
  rw [hJ, one_mul] at hB
  have hz : snr ^ 2 *
      (mmseAlpha 1 P snr - (snr⁻¹ - snr⁻¹ ^ 2 * gaussianSmoothedFisherInfo P snr⁻¹)) = 0 := by
    rw [mul_sub, mul_sub, ← one_div]; field_simp [hsnr.ne'] at hB ⊢; linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hsnr.ne'))

private lemma gaussianPDFReal_deriv_dom_interval {τ₁ τ₂ τ : ℝ} (hτ₁ : 0 < τ₁) (h1 : τ₁ ≤ τ)
    (h2 : τ ≤ τ₂) (x y : ℝ) :
    ((x - y) ^ 2 / τ ^ 2 + 1) * gaussianPDFReal x τ.toNNReal y ≤
      (4 / τ₁ + 1) * Real.sqrt (2 * τ₂ / τ₁) * gaussianPDFReal x (2 * τ₂).toNNReal y := by
  have hτ := hτ₁.trans_le h1; have h2τ₂ : 0 < 2 * τ₂ := by linarith [hτ.trans_le h2]
  set z := y - x
  have h_e : z ^ 2 / (4 * τ) ≤ Real.exp (z ^ 2 / (4 * τ)) := by
    linarith [Real.add_one_le_exp (z ^ 2 / (4 * τ))]
  have h_u : z ^ 2 / (4 * τ) * Real.exp (-z ^ 2 / (4 * τ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h_e (Real.exp_pos _).le).trans_eq
      (by rw [neg_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hexp : Real.exp (-z ^ 2 / (4 * τ)) ≤ Real.exp (-z ^ 2 / (4 * τ₂)) :=
    Real.exp_le_exp.mpr (by rw [neg_div, neg_div, neg_le_neg_iff]; gcongr)
  have h_sq : z ^ 2 / τ ^ 2 * Real.exp (-z ^ 2 / (2 * τ)) ≤
      (4 / τ₁) * Real.exp (-z ^ 2 / (4 * τ₂)) := by
    rw [show z ^ 2 / τ ^ 2 * Real.exp (-z ^ 2 / (2 * τ)) = (4 / τ) *
        (z ^ 2 / (4 * τ) * Real.exp (-z ^ 2 / (4 * τ))) * Real.exp (-z ^ 2 / (4 * τ)) by
      rw [show -z ^ 2 / (2 * τ) = -z ^ 2 / (4 * τ) + (-z ^ 2 / (4 * τ)) by ring, Real.exp_add]
      field_simp [hτ.ne']]
    exact (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_left zero_le_four hτ₁ h1)
      h_u (by positivity) (by positivity)) hexp (Real.exp_pos _).le (by positivity)).trans_eq
      (by ring)
  have h_one : Real.exp (-z ^ 2 / (2 * τ)) ≤ Real.exp (-z ^ 2 / (4 * τ₂)) :=
    Real.exp_le_exp.mpr (by rw [neg_div, neg_div, neg_le_neg_iff]; gcongr; linarith)
  have h_sqrt : (Real.sqrt (2 * Real.pi * τ))⁻¹ ≤
      Real.sqrt (2 * τ₂ / τ₁) * (Real.sqrt (2 * Real.pi * (2 * τ₂)))⁻¹ := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul Real.two_pi_pos.le,
      Real.sqrt_mul Real.two_pi_pos.le, mul_inv, mul_inv]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt τ)⁻¹
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt τ₁)⁻¹ := by gcongr
      _ = _ := by field_simp [(Real.sqrt_pos.mpr Real.two_pi_pos).ne',
          (Real.sqrt_pos.mpr hτ₁).ne', (Real.sqrt_pos.mpr h2τ₂).ne']
  rw [gaussianPDFReal_toNNReal_of_pos hτ, gaussianPDFReal_toNNReal_of_pos h2τ₂]
  have hmid : (z ^ 2 / τ ^ 2 + 1) * Real.exp (-z ^ 2 / (2 * τ)) ≤
      (4 / τ₁ + 1) * Real.exp (-z ^ 2 / (4 * τ₂)) := by
    rw [add_mul, one_mul]; exact (add_le_add h_sq h_one).trans_eq (by ring)
  have hp := mul_le_mul h_sqrt hmid (by positivity) (by positivity)
  refine hp.trans_eq' ?_ |>.trans_eq ?_; · dsimp [z]; ring
  · dsimp [z]; rw [show 2 * (2 * τ₂) = 4 * τ₂ by ring]; ring

private lemma deriv_gaussianSmoothedPDF_sq_div_dom (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {τ₁ τ₂ τ : ℝ} (hτ₁ : 0 < τ₁) (h1 : τ₁ ≤ τ) (h2 : τ ≤ τ₂) (y : ℝ) :
    (deriv (gaussianSmoothedPDF Q τ) y) ^ 2 / gaussianSmoothedPDF Q τ y ≤
      ((4 / τ₁ + 1) * Real.sqrt (2 * τ₂ / τ₁)) * gaussianSmoothedPDF Q (2 * τ₂) y := by
  have hτ := hτ₁.trans_le h1; have h2τ₂ : 0 < 2 * τ₂ := by linarith [hτ.trans_le h2]
  let K : ℝ := (4 / τ₁ + 1) * Real.sqrt (2 * τ₂ / τ₁)
  have hdom : ∀ x : ℝ, (x - y) ^ 2 / τ ^ 2 * gaussianPDFReal x τ.toNNReal y ≤
      K * gaussianPDFReal x (2 * τ₂).toNNReal y := fun x ↦
    (mul_le_mul_of_nonneg_right (by linarith : (x - y) ^ 2 / τ ^ 2 ≤ (x - y) ^ 2 / τ ^ 2 + 1)
      (gaussianPDFReal_nonneg _ _ _)).trans (gaussianPDFReal_deriv_dom_interval hτ₁ h1 h2 x y)
  have hm_n : AEStronglyMeasurable
      (fun x ↦ (x - y) ^ 2 / τ ^ 2 * gaussianPDFReal x τ.toNNReal y) Q := by
    have hc : Continuous fun x : ℝ ↦ (x - y) ^ 2 / τ ^ 2 *
        ((Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * τ))) := by fun_prop
    exact (hc.congr fun x ↦ by
      rw [gaussianPDFReal_toNNReal_of_pos hτ]).measurable.aestronglyMeasurable
  have hint : Integrable (fun x ↦ (x - y) ^ 2 / τ ^ 2 * gaussianPDFReal x τ.toNNReal y) Q :=
    ((integrable_gaussianPDFReal_left Q h2τ₂ y).const_mul K).mono' hm_n (ae_of_all Q fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))]
      exact hdom x)
  exact (deriv_gaussianSmoothedPDF_sq_div_le Q hτ y).trans
    ((integral_mono hint ((integrable_gaussianPDFReal_left Q h2τ₂ y).const_mul K) hdom).trans_eq
      (by rw [integral_const_mul, gaussianSmoothedPDF_def]))

private lemma continuousAt_gaussianSmoothedFisherInfo (P : Measure ℝ) [IsProbabilityMeasure P]
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) : ContinuousAt (gaussianSmoothedFisherInfo P) τ₀ := by
  let τ₁ := τ₀ / 2; let τ₂ := 2 * τ₀; have hτ₁ : 0 < τ₁ := by positivity
  let K : ℝ := (4 / τ₁ + 1) * Real.sqrt (2 * τ₂ / τ₁)
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have h_pt_d : ∀ y : ℝ, ContinuousAt (fun τ ↦ deriv (gaussianSmoothedPDF P τ) y) τ₀ := fun y ↦ by
    let F : ℝ → ℝ → ℝ := fun τ x ↦ (x - y) / τ * gaussianPDFReal x τ.toNNReal y
    have hF_dom : ∀ᶠ τ in 𝓝 τ₀, ∀ᵐ x ∂P,
        ‖F τ x‖ ≤ K * (Real.sqrt (2 * Real.pi * (2 * τ₂)))⁻¹ := by
      filter_upwards [Icc_mem_nhds (half_lt_self hτ₀) (lt_two_mul_self hτ₀)] with τ hτ
      refine ae_of_all P fun x ↦ ?_; have hτp := hτ₁.trans_le hτ.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      have hsq : |(x - y) / τ| ^ 2 = (x - y) ^ 2 / τ ^ 2 := by rw [sq_abs, div_pow]
      have h2 : gaussianPDFReal x (2 * τ₂).toNNReal y ≤ (Real.sqrt (2 * Real.pi * (2 * τ₂)))⁻¹ := by
        rw [gaussianPDFReal_toNNReal_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      exact ((mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (|(x - y) / τ| - 1)])
        (gaussianPDFReal_nonneg _ _ _)).trans
        (gaussianPDFReal_deriv_dom_interval hτ₁ hτ.1 hτ.2 x y)).trans
        (mul_le_mul_of_nonneg_left h2 hK_nn)
    have hlim := tendsto_integral_filter_of_dominated_convergence (F := F)
      (fun _ ↦ K * (Real.sqrt (2 * Real.pi * (2 * τ₂)))⁻¹)
      (Filter.Eventually.mono (Ioi_mem_nhds hτ₀) fun τ hτ ↦
        (integrable_score_mul_gaussianPDFReal P hτ y).aestronglyMeasurable)
      hF_dom (integrable_const _) (ae_of_all P fun x ↦ by
        have hc : ContinuousAt (fun τ ↦ (x - y) / τ *
            ((Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * τ)))) τ₀ := by
          fun_prop (disch := positivity)
        exact (hc.congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds hτ₀) fun τ hτ ↦ by
          dsimp [F]; rw [gaussianPDFReal_toNNReal_of_pos hτ])).tendsto)
    exact (deriv_gaussianSmoothedPDF P hτ₀ y ▸ hlim).congr'
      (Filter.Eventually.mono (Ioi_mem_nhds hτ₀) fun τ hτ ↦ (deriv_gaussianSmoothedPDF P hτ y).symm)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ K * gaussianSmoothedPDF P (2 * τ₂) y)
    (Filter.Eventually.mono (Ioi_mem_nhds hτ₀) fun τ hτ ↦ (((continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_deriv_gaussianSmoothedPDF P hτ y).continuousAt).pow 2).div
      (continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_gaussianSmoothedPDF P hτ y).continuousAt)
      fun y ↦ (gaussianSmoothedPDF_pos P hτ y).ne').aestronglyMeasurable)
    (Filter.Eventually.mono (Icc_mem_nhds (half_lt_self hτ₀) (lt_two_mul_self hτ₀)) fun τ hτ ↦
      ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _)
          (gaussianSmoothedPDF_pos P (hτ₁.trans_le hτ.1) y).le)]
        exact deriv_gaussianSmoothedPDF_sq_div_dom P hτ₁ hτ.1 hτ.2 y)
    ((integrable_gaussianSmoothedPDF P (by positivity)).const_mul K) (ae_of_all _ fun y ↦
      (((h_pt_d y).pow 2).div (hasDerivAt_gaussianSmoothedPDF_tau P hτ₀ y).continuousAt
        (gaussianSmoothedPDF_pos P hτ₀ y).ne').tendsto)

/-- Continuity of `γ ↦ mmseAlpha 1 P γ` on `(0, ∞)` for every probability measure `P` on `ℝ`. -/
theorem continuousOn_mmseAlpha_one (P : Measure ℝ) [IsProbabilityMeasure P] :
    ContinuousOn (mmseAlpha 1 P) (Set.Ioi 0) := fun γ₀ hγ₀ ↦ by
  rw [Set.mem_Ioi] at hγ₀
  have hc : ContinuousAt (fun γ ↦ γ⁻¹ - γ⁻¹ ^ 2 * gaussianSmoothedFisherInfo P γ⁻¹) γ₀ :=
    (continuousAt_inv₀ hγ₀.ne').sub (((continuousAt_inv₀ hγ₀.ne').pow 2).mul
      ((continuousAt_gaussianSmoothedFisherInfo P (inv_pos.mpr hγ₀)).comp
        (continuousAt_inv₀ hγ₀.ne')))
  exact (hc.congr (Filter.Eventually.mono (Ioi_mem_nhds hγ₀) fun γ hγ ↦
    (mmseAlpha_one_eq_inv_sub_smoothedFisherInfo P hγ).symm)).continuousWithinAt

/-- Shannon ($\alpha = 1$) differential I-MMSE identity (`HasDerivAt` form) for any
square-integrable probability measure `P` (`MemLp id 2 P`) at `γ > 0`. -/
theorem hasDerivAt_awgnAlphaMI_one_of_memLp_two (P : Measure ℝ) [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (fun s ↦ (awgnAlphaMI 1 P s).toReal) (2⁻¹ * mmseAlpha 1 P γ) γ := by
  have hev : (fun s ↦ (awgnAlphaMI 1 P s).toReal) =ᶠ[𝓝 γ]
      fun s ↦ (diffEntropy (P ∗ gaussianReal 0 s⁻¹.toNNReal)).toReal -
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * s⁻¹) := by
    filter_upwards [Ioi_mem_nhds hγ] with s hs
    have hinv : 0 < s⁻¹ := inv_pos.mpr hs
    let v : ℝ≥0 := s⁻¹.toNNReal; have hv : v ≠ 0 := (Real.toNNReal_pos.mpr hinv).ne'
    have hvc : (v : ℝ) = s⁻¹ := Real.coe_toNNReal _ hinv.le
    have hchain := klDiv_compProd_prod_eq_add P (awgnKernel s) (gaussianReal 0 v)
    have hcomp : awgnKernel s ∘ₘ P = P ∗ gaussianReal 0 v := awgnKernel_comp_eq_conv P hs
    have hmi : klDiv (P ⊗ₘ awgnKernel s) (P.prod (awgnKernel s ∘ₘ P)) = awgnAlphaMI 1 P s := by
      rw [awgnAlphaMI_def, ENNReal.ofReal_one, sibsonMutualInfo_one_eq_klDiv]
    have hleft : klDiv (P ⊗ₘ awgnKernel s) (P.prod (gaussianReal 0 v)) =
        ENNReal.ofReal ((s / 2) * ∫ x, x ^ 2 ∂P) := by
      rw [show P.prod (gaussianReal 0 v) = P ⊗ₘ Kernel.const ℝ (gaussianReal 0 v) from
          Measure.compProd_const.symm, TauCeti.klDiv_compProd_right]
      simp_rw [Kernel.const_apply, fun x : ℝ ↦ show klDiv (awgnKernel s x) (gaussianReal 0 v) =
          ENNReal.ofReal ((s / 2) * x ^ 2) by
        rw [awgnKernel_of_pos hs, klDiv_gaussianReal_same_var x 0 hv, sub_zero, hvc]
        congr 1; field_simp [hs.ne']]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (((integrable_sub_sq_of_memLp_two h2 0).congr (ae_of_all _ fun x ↦ by ring)).const_mul _)
        (ae_of_all _ fun _ ↦ mul_nonneg (div_nonneg hs.le zero_le_two) (sq_nonneg _)),
        integral_const_mul]
    rw [hmi, hcomp, hleft] at hchain
    have hkl_fin : klDiv (P ∗ gaussianReal 0 v) (gaussianReal 0 v) ≠ ∞ :=
      (le_self_add.trans_eq hchain.symm |>.trans_lt ENNReal.ofReal_lt_top).ne
    have hmi_fin : awgnAlphaMI 1 P s ≠ ∞ :=
      (le_add_self.trans_eq hchain.symm |>.trans_lt ENNReal.ofReal_lt_top).ne
    have hsum_real : (klDiv (P ∗ gaussianReal 0 v) (gaussianReal 0 v)).toReal +
        (awgnAlphaMI 1 P s).toReal = (s / 2) * ∫ x, x ^ 2 ∂P := by
      have h := congrArg ENNReal.toReal hchain
      rwa [ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hs.le zero_le_two)
        (integral_nonneg fun _ ↦ sq_nonneg _)), ENNReal.toReal_add hkl_fin hmi_fin, eq_comm] at h
    have hbridge :=
      klDiv_gaussianReal_eq_neg_diffEntropy_add (memLp_id_two_conv_gaussianReal h2 v) 0 hv
    have hsq_conv : ∫ y, (y - 0) ^ 2 ∂(P ∗ gaussianReal 0 v) = (∫ x, x ^ 2 ∂P) + s⁻¹ := by
      have hm_pdf : Measurable fun y ↦ ENNReal.ofReal (gaussianSmoothedPDF P s⁻¹ y) :=
        ENNReal.measurable_ofReal.comp (continuous_iff_continuousAt.mpr fun y ↦
          (hasDerivAt_gaussianSmoothedPDF P hinv y).continuousAt).measurable
      rw [conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF hinv,
        integral_withDensity_eq_integral_toReal_smul hm_pdf
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      simpa only [sub_zero, smul_eq_mul,
        ENNReal.toReal_ofReal (gaussianSmoothedPDF_pos P hinv _).le,
        mul_comm (gaussianSmoothedPDF P s⁻¹ _)] using
          integral_sq_mul_gaussianSmoothedPDF P h2 hinv
    rw [hsq_conv, hvc] at hbridge
    have hlog_id : (2 * s⁻¹)⁻¹ * ((∫ x, x ^ 2 ∂P) + s⁻¹) + 2⁻¹ * Real.log (2 * Real.pi * s⁻¹) =
        (s / 2) * ∫ x, x ^ 2 ∂P + 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * s⁻¹) := by
      rw [show 2 * Real.pi * Real.exp 1 * s⁻¹ = (2 * Real.pi * s⁻¹) * Real.exp 1 by ring,
        Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]; field_simp [hs.ne']; ring
    rw [hlog_id, ← EReal.coe_ennreal_toReal hkl_fin] at hbridge
    have hdiff_nbot : diffEntropy (P ∗ gaussianReal 0 v) ≠ ⊥ := fun hbot ↦ by
      rw [hbot, EReal.neg_bot, EReal.top_add_coe] at hbridge; exact EReal.coe_ne_top _ hbridge
    rw [← EReal.coe_toReal (diffEntropy_ne_top_of_memLp_two (memLp_id_two_conv_gaussianReal h2 v))
        hdiff_nbot, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hbridge
    dsimp [v] at hbridge; linarith
  have hinv := inv_pos.mpr hγ
  have hd1 :=
    (hasDerivAt_toReal_diffEntropy_conv_gaussianReal h2 hinv).comp γ (hasDerivAt_inv hγ.ne')
  have hd2 : HasDerivAt (fun s : ℝ ↦ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * s⁻¹))
      (-2⁻¹ * γ⁻¹) γ := ((((hasDerivAt_id' γ).log hγ.ne').const_mul 2⁻¹).const_sub
        (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1))).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hγ) fun s hs ↦ by
        rw [Real.log_mul (by positivity) (inv_pos.mpr hs).ne', Real.log_inv]; ring)
      |>.congr_deriv (by ring)
  refine ((hd1.sub hd2).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [locationFisherInfo_conv_gaussianReal_eq_smoothedFisherInfo hinv,
    ENNReal.toReal_ofReal (gaussianSmoothedFisherInfo_def P γ⁻¹ ▸
      integral_nonneg fun y ↦ div_nonneg (sq_nonneg _) (gaussianSmoothedPDF_pos P hinv y).le),
    mmseAlpha_one_eq_inv_sub_smoothedFisherInfo P hγ]; ring

private lemma awgnAlphaMI_one_sub_eq_of_memLp_two (P : Measure ℝ) [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {ε snr : ℝ} (hε : 0 < ε) (hle : ε ≤ snr) :
    (awgnAlphaMI 1 P snr).toReal - (awgnAlphaMI 1 P ε).toReal =
      (1 / 2 : ℝ) * ∫ γ in Set.Ioo ε snr, mmseAlpha 1 P γ := by
  have hsub : Set.uIcc ε snr ⊆ Set.Ioi 0 := fun γ hγ ↦ (lt_min hε (hε.trans_le hle)).trans_le hγ.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun γ hγ ↦ hasDerivAt_awgnAlphaMI_one_of_memLp_two P h2 (hsub hγ))
    ((continuousOn_const.mul ((continuousOn_mmseAlpha_one P).mono hsub)).intervalIntegrable)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hle,
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  simpa only [one_div] using hftc.symm

private lemma tendsto_setLIntegral_abs_gt_atTop (P : Measure ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hfin : ∫⁻ x, f x ∂P ≠ ∞) :
    Tendsto (fun n : ℕ ↦ ∫⁻ x in {x : ℝ | (n : ℝ) < |x|}, f x ∂P) atTop (𝓝 0) := by
  have hm : ∀ n : ℕ, MeasurableSet {x : ℝ | (n : ℝ) < |x|} := fun _ ↦
    measurableSet_lt measurable_const measurable_norm
  have h0 : Tendsto (fun n : ℕ ↦ ∫⁻ x, ({x : ℝ | (n : ℝ) < |x|}).indicator f x ∂P) atTop
      (𝓝 (∫⁻ _, 0 ∂P)) :=
    tendsto_lintegral_of_dominated_convergence
      (F := fun (n : ℕ) x ↦ ({x : ℝ | (n : ℝ) < |x|}).indicator f x)
      f (fun n ↦ hf.indicator (hm n))
      (fun _ ↦ ae_of_all _ fun x ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) x) hfin
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ((eventually_ge_atTop (⌈|x|⌉₊ + 1)).mono
        fun n hn ↦ by dsimp only; rw [Set.indicator_of_notMem (by
          simp only [Set.mem_ofPred_eq, not_lt]
          exact (Nat.le_ceil |x|).trans (by exact_mod_cast (Nat.le_succ _ |>.trans hn)))]))
  rw [lintegral_zero] at h0; exact h0.congr fun n ↦ lintegral_indicator (hm n) f

private lemma awgnAlphaMI_one_sub_eq_integral_mmseAlpha (P : Measure ℝ) [IsProbabilityMeasure P]
    {ε snr : ℝ} (hε : 0 < ε) (hle : ε ≤ snr) (hfin : awgnAlphaMI 1 P snr < ∞) :
    (awgnAlphaMI 1 P snr).toReal - (awgnAlphaMI 1 P ε).toReal =
      (1 / 2 : ℝ) * ∫ γ in Set.Ioo ε snr, mmseAlpha 1 P γ := by
  let A : ℕ → Set ℝ := fun n ↦ {x : ℝ | |x| ≤ (n : ℝ)}
  have hA : ∀ n, MeasurableSet (A n) := fun _ ↦ measurableSet_le measurable_norm measurable_const
  have hAc_eq : ∀ n, (A n)ᶜ = {x : ℝ | (n : ℝ) < |x|} := fun n ↦ by ext x; simp [A]
  have hAc_tr : Tendsto (fun n : ℕ ↦ (P (A n)ᶜ).toReal) atTop (𝓝 0) :=
    ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (by
      simpa [hAc_eq] using tendsto_setLIntegral_abs_gt_atTop P (f := 1) measurable_const (by simp))
  have hPA_eq : ∀ n : ℕ, (P (A n)).toReal = 1 - (P (A n)ᶜ).toReal := fun n ↦ by
    have hs := congrArg ENNReal.toReal (by rw [measure_add_measure_compl (hA n), measure_univ] :
      P (A n) + P (A n)ᶜ = 1)
    rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), ENNReal.toReal_one] at hs
    linarith
  have hA_tr : Tendsto (fun n : ℕ ↦ (P (A n)).toReal) atTop (𝓝 1) := by
    simpa [hPA_eq] using tendsto_const_nhds.sub hAc_tr
  have hA_ev : ∀ᶠ n : ℕ in atTop, (2⁻¹ : ℝ) ≤ (P (A n)).toReal :=
    ((tendsto_order.mp hA_tr).1 (2⁻¹ : ℝ) (by norm_num)).mono fun _ h ↦ h.le
  let P₀ : ℕ → Measure ℝ := fun n ↦ (P (A n))⁻¹ • P.restrict (A n)
  have hPAn0 : ∀ᶠ n : ℕ in atTop, P (A n) ≠ 0 := hA_ev.mono fun n hn h0 ↦ by
    simp [h0] at hn; linarith
  have h_isProb : ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (P₀ n) := hPAn0.mono fun n hn0 ↦
    ⟨by simp [P₀, smul_apply, ENNReal.inv_mul_cancel hn0 (measure_ne_top P _)]⟩
  have h_res : ∀ᶠ n : ℕ in atTop, P.restrict (A n) = (P (A n)) • P₀ n :=
    hPAn0.mono fun n hn0 ↦ by
      ext t _; simp [P₀, smul_apply, ← mul_assoc, ENNReal.mul_inv_cancel hn0 (measure_ne_top P _)]
  have hP0_ae : ∀ n : ℕ, ∀ᵐ x ∂(P₀ n), |x| ≤ (n : ℝ) := fun n ↦ by
    rw [ae_iff]; simp only [P₀, smul_apply, smul_eq_mul, mul_eq_zero]
    exact Or.inr (by change (P.restrict (A n)) (A n)ᶜ = 0
                     rw [Measure.restrict_apply (hA n).compl, compl_inter_self, measure_empty])
  have h_mmse_lim : ∀ γ : ℝ, 0 < γ →
      Tendsto (fun n ↦ mmseAlpha 1 (P₀ n) γ) atTop (𝓝 (mmseAlpha 1 P γ)) := fun γ hγ ↦ by
    have hτ : 0 < γ⁻¹ := inv_pos.mpr hγ; let K : ℝ := (4 / γ⁻¹ + 1) * Real.sqrt (2 * γ⁻¹ / γ⁻¹)
    have hK_nn : 0 ≤ K := by dsimp [K]; positivity
    have h_int_ind : ∀ {g : ℝ → ℝ}, Integrable g P →
        Tendsto (fun n : ℕ ↦ ∫ x, g x ∂(P₀ n)) atTop (𝓝 (∫ x, g x ∂P)) := fun {g} hg ↦ by
      have h12 := (by simpa using hA_tr.inv₀ one_ne_zero :
          Tendsto (fun n ↦ (P (A n)).toReal⁻¹) atTop (𝓝 1)).mul
        (tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
          (fun n ↦ hg.aestronglyMeasurable.indicator (hA n)) hg.norm
          (fun n ↦ ae_of_all P fun x ↦ norm_indicator_le_norm_self g x)
          (ae_of_all P fun x ↦ tendsto_const_nhds.congr' ((eventually_ge_atTop (⌈|x|⌉₊)).mono
            fun n hn ↦ (Set.indicator_of_mem ((Nat.le_ceil |x|).trans
              (by exact_mod_cast hn)) g).symm)))
      rw [one_mul] at h12
      exact h12.congr' (hA_ev.mono fun n _ ↦ by
        dsimp only; rw [show P₀ n = (P (A n))⁻¹ • P.restrict (A n) from rfl,
          integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, integral_indicator (hA n)])
    have hJ_lim : Tendsto (fun n ↦ gaussianSmoothedFisherInfo (P₀ n) γ⁻¹) atTop
        (𝓝 (gaussianSmoothedFisherInfo P γ⁻¹)) :=
      tendsto_integral_filter_of_dominated_convergence
        (fun y ↦ (2 * K) * gaussianSmoothedPDF P (2 * γ⁻¹) y)
        (h_isProb.mono fun n _ ↦ (((continuous_iff_continuousAt.mpr fun y ↦
          (hasDerivAt_deriv_gaussianSmoothedPDF (P₀ n) hτ y).continuousAt).pow 2).div
          (continuous_iff_continuousAt.mpr fun y ↦
            (hasDerivAt_gaussianSmoothedPDF (P₀ n) hτ y).continuousAt)
          fun y ↦ (gaussianSmoothedPDF_pos (P₀ n) hτ y).ne').aestronglyMeasurable)
        ((hA_ev.and h_isProb).mono fun n ⟨hn, _⟩ ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _)
            (gaussianSmoothedPDF_pos (P₀ n) hτ y).le)]
          have hle_P : gaussianSmoothedPDF (P₀ n) (2 * γ⁻¹) y ≤
              2 * gaussianSmoothedPDF P (2 * γ⁻¹) y := by
            rw [gaussianSmoothedPDF_def, gaussianSmoothedPDF_def,
              show P₀ n = (P (A n))⁻¹ • P.restrict (A n) from rfl,
              integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
            exact mul_le_mul (inv_le_of_inv_le₀ (by norm_num) (by linarith))
              (setIntegral_le_integral (integrable_gaussianPDFReal_left P (by positivity) y)
                (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _))
              (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _) zero_le_two
          exact (deriv_gaussianSmoothedPDF_sq_div_dom (P₀ n) hτ le_rfl le_rfl y).trans
            ((mul_le_mul_of_nonneg_left hle_P hK_nn).trans_eq (by ring)))
        ((integrable_gaussianSmoothedPDF P (by positivity)).const_mul _) (ae_of_all _ fun y ↦ by
          have hd' : Tendsto (fun n ↦ deriv (gaussianSmoothedPDF (P₀ n) γ⁻¹) y) atTop
              (𝓝 (deriv (gaussianSmoothedPDF P γ⁻¹) y)) :=
            (deriv_gaussianSmoothedPDF P hτ y ▸ h_int_ind
              (integrable_score_mul_gaussianPDFReal P hτ y)).congr'
              (h_isProb.mono fun n _ ↦ (deriv_gaussianSmoothedPDF (P₀ n) hτ y).symm)
          exact (hd'.pow 2).div (h_int_ind (integrable_gaussianPDFReal_left P hτ y))
            (gaussianSmoothedPDF_pos P hτ y).ne')
    have hlim :=
      (tendsto_const_nhds (x := γ⁻¹)).sub ((tendsto_const_nhds (x := γ⁻¹ ^ 2)).mul hJ_lim)
    rw [← mmseAlpha_one_eq_inv_sub_smoothedFisherInfo P hγ] at hlim
    exact hlim.congr' (h_isProb.mono fun n _ ↦
      (mmseAlpha_one_eq_inv_sub_smoothedFisherInfo (P₀ n) hγ).symm)
  have h_mi_lim : ∀ {s : ℝ}, 0 < s → s ≤ snr →
      Tendsto (fun n ↦ (awgnAlphaMI 1 (P₀ n) s).toReal) atTop (𝓝 (awgnAlphaMI 1 P s).toReal) :=
    fun {s} hs hss ↦ by
      have hs_fin : awgnAlphaMI 1 P s < ∞ := (awgnAlphaMI_mono_snr P hs hss).trans_lt hfin
      let tail : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ x in (A n)ᶜ, klDiv (awgnKernel s x) (awgnKernel s ∘ₘ P) ∂P
      have htail_lim : Tendsto (fun n ↦ (tail n).toReal) atTop (𝓝 0) := ENNReal.toReal_zero ▸
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((tendsto_setLIntegral_abs_gt_atTop P
          (ProbabilityTheory.Kernel.measurable_klDiv (κ := awgnKernel s)
            (η := Kernel.const ℝ (awgnKernel s ∘ₘ P)))
          (awgnAlphaMI_one_eq_lintegral_klDiv P s ▸ hs_fin.ne)).congr
            fun n ↦ by simp [tail, hAc_eq])
      have h_ub : ∀ᶠ n : ℕ in atTop,
          (P (A n)).toReal * (awgnAlphaMI 1 (P₀ n) s).toReal ≤ (awgnAlphaMI 1 P s).toReal :=
        (hPAn0.and h_isProb).mono fun n ⟨hn0, hP0n⟩ ↦ by
          let _ := hP0n
          have h_enn : P (A n) * awgnAlphaMI 1 (P₀ n) s ≤ awgnAlphaMI 1 P s := calc
            P (A n) * awgnAlphaMI 1 (P₀ n) s
              ≤ P (A n) * ∫⁻ x, klDiv (awgnKernel s x) (awgnKernel s ∘ₘ P) ∂(P₀ n) :=
                mul_le_mul_of_nonneg_left
                  (awgnAlphaMI_one_le_lintegral_klDiv (P₀ n) (awgnKernel s ∘ₘ P) s) zero_le
            _ = ∫⁻ x in A n, klDiv (awgnKernel s x) (awgnKernel s ∘ₘ P) ∂P := by
                simp only [P₀, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
                  ENNReal.mul_inv_cancel hn0 (measure_ne_top P _), one_mul]
            _ ≤ awgnAlphaMI 1 P s := (setLIntegral_le_lintegral _ _).trans_eq
                (awgnAlphaMI_one_eq_lintegral_klDiv P s).symm
          simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono hs_fin.ne h_enn
      have h_lb : ∀ᶠ n : ℕ in atTop, (awgnAlphaMI 1 P s).toReal -
            (P (A n)).toReal * (-Real.log (P (A n)).toReal) - (tail n).toReal ≤
          (P (A n)).toReal * (awgnAlphaMI 1 (P₀ n) s).toReal :=
        (hA_ev.and (hPAn0.and (h_isProb.and h_res))).mono fun n ⟨hn, hn0, hP0n, hres⟩ ↦ by
          let _ := hP0n; have hPpos : 0 < (P (A n)).toReal := by linarith
          have hPle1 : (P (A n)).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
          have hcy : ∀ y : ℝ,
              (P (A n)).toReal * awgnOutputPDF (P₀ n) s y ≤ awgnOutputPDF P s y := fun y ↦ by
            rw [awgnOutputPDF_def, awgnOutputPDF_def, gaussianSmoothedPDF_def,
              gaussianSmoothedPDF_def, show P₀ n = (P (A n))⁻¹ • P.restrict (A n) from rfl,
              integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
              mul_inv_cancel_left₀ hPpos.ne']
            exact setIntegral_le_integral
              (integrable_gaussianPDFReal_left P (inv_pos.mpr hs) y)
              (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _)
          have h_enn : awgnAlphaMI 1 P s ≤ P (A n) * awgnAlphaMI 1 (P₀ n) s +
              P (A n) * ENNReal.ofReal (-Real.log (P (A n)).toReal) + tail n := by
            rw [awgnAlphaMI_one_eq_lintegral_klDiv P s, ← lintegral_add_compl _ (hA n)]
            exact add_le_add (awgn_one_cond_part_le P (P₀ n) hs hn0 hres hcy) le_rfl
          have hP0_fin : awgnAlphaMI 1 (P₀ n) s ≠ ∞ :=
            ((awgnAlphaMI_one_le_of_bounded (P₀ n) hs (Nat.cast_nonneg n) (hP0_ae n)).trans_lt
              ENNReal.ofReal_lt_top).ne
          have hf1 : P (A n) * awgnAlphaMI 1 (P₀ n) s ≠ ∞ :=
            ENNReal.mul_ne_top (measure_ne_top P _) hP0_fin
          have hf2 : P (A n) * ENNReal.ofReal (-Real.log (P (A n)).toReal) ≠ ∞ :=
            ENNReal.mul_ne_top (measure_ne_top P _) ENNReal.ofReal_ne_top
          have htail_fin : tail n ≠ ∞ := ((setLIntegral_le_lintegral _ _).trans_eq
            (awgnAlphaMI_one_eq_lintegral_klDiv P s).symm |>.trans_lt hs_fin).ne
          have hsum_r := ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩, htail_fin⟩) h_enn
          rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) htail_fin,
            ENNReal.toReal_add hf1 hf2, ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos hPpos.le hPle1))] at hsum_r
          linarith
      have h_lb_lim : Tendsto (fun n : ℕ ↦ (awgnAlphaMI 1 P s).toReal -
          (P (A n)).toReal * (-Real.log (P (A n)).toReal) - (tail n).toReal) atTop
          (𝓝 (awgnAlphaMI 1 P s).toReal) := by
        simpa using (tendsto_const_nhds.sub (hA_tr.mul (hA_tr.log one_ne_zero).neg)).sub htail_lim
      have hdiv := (tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lb_lim tendsto_const_nhds
        h_lb h_ub).div hA_tr one_ne_zero
      rw [div_one] at hdiv
      exact hdiv.congr' (hA_ev.mono fun n hn ↦ mul_div_cancel_left₀ _ (by linarith))
  have hlhs := (h_mi_lim (hε.trans_le hle) le_rfl).sub (h_mi_lim hε hle)
  have hrhs : Tendsto (fun n ↦ (1 / 2 : ℝ) * ∫ γ in Set.Ioo ε snr, mmseAlpha 1 (P₀ n) γ) atTop
      (𝓝 ((1 / 2 : ℝ) * ∫ γ in Set.Ioo ε snr, mmseAlpha 1 P γ)) :=
    (tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Set.Ioo ε snr))
      (fun _ ↦ ε⁻¹)
      (h_isProb.mono fun n _ ↦ ((continuousOn_mmseAlpha_one (P₀ n)).mono
        (fun _ h ↦ hε.trans h.1 : Set.Ioo ε snr ⊆ Set.Ioi 0)).aestronglyMeasurable
        measurableSet_Ioo)
      (h_isProb.mono fun n _ ↦ (ae_restrict_mem measurableSet_Ioo).mono fun γ hγ ↦ by
        have hγp : 0 < γ := hε.trans hγ.1
        rw [Real.norm_of_nonneg (mmseAlpha_nonneg 1 (P₀ n) γ)]
        exact (mmseAlpha_le_inv_mul (P₀ n) one_pos hγp (hasTiltedOutputPDF_one _ hγp)).trans
          (by rw [one_mul]; exact inv_anti₀ hε hγ.1.le))
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      ((ae_restrict_mem measurableSet_Ioo).mono fun γ hγ ↦
        h_mmse_lim γ (hε.trans hγ.1))).const_mul _
  refine tendsto_nhds_unique hlhs (hrhs.congr' (h_isProb.mono fun n _ ↦ ?_))
  exact (awgnAlphaMI_one_sub_eq_of_memLp_two (P₀ n)
    (MemLp.of_bound measurable_id.aestronglyMeasurable (n : ℝ) (hP0_ae n)) hε hle).symm

private lemma eventually_mem_Ioo_div_add_two {snr γ : ℝ} (hγ : γ ∈ Set.Ioo 0 snr) :
    ∀ᶠ n : ℕ in atTop, γ ∈ Set.Ioo (snr / ((n : ℝ) + 2)) snr :=
  (eventually_ge_atTop (⌈snr / γ⌉₊ + 1)).mono fun n hn ↦ by
    have h1 : (⌈snr / γ⌉₊ : ℝ) < (n : ℝ) + 2 := by exact_mod_cast (by omega : ⌈snr / γ⌉₊ < n + 2)
    exact ⟨(div_lt_iff₀ (by positivity)).mpr (((div_lt_iff₀ hγ.1).mp
      ((Nat.le_ceil _).trans_lt h1)).trans_eq (mul_comm _ _)), hγ.2⟩

/-- Integrability of `mmseAlpha 1 P` on `(0, snr)` whenever `awgnAlphaMI 1 P snr < ∞`. -/
theorem integrableOn_mmseAlpha_one_Ioo (P : Measure ℝ) [IsProbabilityMeasure P] {snr : ℝ}
    (hsnr : 0 < snr) (hfin : awgnAlphaMI 1 P snr < ∞) :
    IntegrableOn (mmseAlpha 1 P) (Set.Ioo 0 snr) volume := by
  have hm := continuousOn_mmseAlpha_one P
  refine ⟨(hm.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun γ ↦ mmseAlpha_nonneg 1 P γ)).mpr ?_⟩
  let a : ℕ → ℝ := fun n ↦ snr / ((n : ℝ) + 2)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ div_pos hsnr (by positivity)
  have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := volume.restrict (Set.Ioo 0 snr))
    (f := fun n ↦ (Set.Ioo (a n) snr).indicator (fun γ ↦ ENNReal.ofReal (mmseAlpha 1 P γ)))
    (F := fun γ ↦ ENNReal.ofReal (mmseAlpha 1 P γ))
    (fun _ ↦ ((ENNReal.measurable_ofReal.comp_aemeasurable
      ((hm.mono Ioo_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioo).aemeasurable).indicator measurableSet_Ioo))
    (ae_of_all _ fun γ m n hmn ↦ Set.indicator_le_indicator_of_subset
      (Set.Ioo_subset_Ioo_left (by dsimp only [a]; gcongr)) (fun _ ↦ zero_le) γ)
    ((ae_restrict_mem measurableSet_Ioo).mono fun γ hγ ↦ tendsto_const_nhds.congr'
      ((eventually_mem_Ioo_div_add_two hγ).mono fun n hn ↦
        (Set.indicator_of_mem hn (fun γ ↦ ENNReal.ofReal (mmseAlpha 1 P γ))).symm))
  refine (le_of_tendsto' hlim (b := ENNReal.ofReal (2 * (awgnAlphaMI 1 P snr).toReal))
    fun n ↦ ?_).trans_lt ENNReal.ofReal_lt_top
  have hint_n : IntegrableOn (mmseAlpha 1 P) (Set.Ioo (a n) snr) volume :=
    (hm.mono (fun γ hγ ↦ (ha_pos n).trans_le hγ.1 : Set.Icc (a n) snr ⊆ Set.Ioi 0)
      |>.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hftc := awgnAlphaMI_one_sub_eq_integral_mmseAlpha P (ha_pos n)
    (div_le_self hsnr.le (by linarith [Nat.cast_nonneg (α := ℝ) n])) hfin
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.mpr (Ioo_subset_Ioo_left (ha_pos n).le),
    ← ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ fun γ ↦ mmseAlpha_nonneg 1 P γ)]
  exact ENNReal.ofReal_le_ofReal (by
    rw [show ∫ γ in Set.Ioo (a n) snr, mmseAlpha 1 P γ =
        2 * ((awgnAlphaMI 1 P snr).toReal - (awgnAlphaMI 1 P (a n)).toReal) by linarith]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ ENNReal.toReal_nonneg) zero_le_two)

/-- **Full Shannon ($\alpha = 1$) I-MMSE identity**: for any probability measure `P` on `ℝ` and
`snr > 0` with `awgnAlphaMI 1 P snr < ∞`,
$I_1(\mathsf{X}; \mathrm{snr}) = \frac{1}{2} \int_0^{\mathrm{snr}} \mathrm{mmse}_1(\mathsf{X};
\gamma)\,d\gamma$. -/
theorem awgnAlphaMI_one_toReal_eq_integral_mmseAlpha (P : Measure ℝ) [IsProbabilityMeasure P]
    {snr : ℝ} (hsnr : 0 < snr) (hfin : awgnAlphaMI 1 P snr < ∞) :
    (awgnAlphaMI 1 P snr).toReal = (1 / 2 : ℝ) * ∫ γ in Set.Ioo 0 snr, mmseAlpha 1 P γ := by
  have hint := integrableOn_mmseAlpha_one_Ioo P hsnr hfin
  let a : ℕ → ℝ := fun n ↦ snr / ((n : ℝ) + 2)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ div_pos hsnr (by positivity)
  have ha_t : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨by
    simpa using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds), Eventually.of_forall ha_pos⟩
  have hlhs : Tendsto (fun n ↦ (awgnAlphaMI 1 P snr).toReal - (awgnAlphaMI 1 P (a n)).toReal)
      atTop (𝓝 (awgnAlphaMI 1 P snr).toReal) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_awgnAlphaMI_toReal_nhdsGT_zero P one_pos ⟨snr, hsnr, hfin⟩).comp ha_t)
  have hrhs : Tendsto (fun n ↦ (1 / 2 : ℝ) * ∫ γ in Set.Ioo (a n) snr, mmseAlpha 1 P γ) atTop
      (𝓝 ((1 / 2 : ℝ) * ∫ γ in Set.Ioo 0 snr, mmseAlpha 1 P γ)) :=
    Tendsto.const_mul (1 / 2) ((tendsto_integral_of_dominated_convergence (mmseAlpha 1 P)
      (F := fun n ↦ (Set.Ioo (a n) snr).indicator (mmseAlpha 1 P))
      (fun _ ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioo) hint
      (fun n ↦ ae_of_all _ fun γ ↦ by
        rw [Real.norm_eq_abs]; by_cases h : γ ∈ Set.Ioo (a n) snr
        · rw [Set.indicator_of_mem h, abs_of_nonneg (mmseAlpha_nonneg 1 P γ)]
        · rw [Set.indicator_of_notMem h, abs_zero]; exact mmseAlpha_nonneg 1 P γ)
      ((ae_restrict_mem measurableSet_Ioo).mono fun γ hγ ↦ tendsto_const_nhds.congr'
        ((eventually_mem_Ioo_div_add_two hγ).mono fun n hn ↦ by
          dsimp only; rw [Set.indicator_of_mem hn]))).congr fun n ↦ by
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr (Ioo_subset_Ioo_left (ha_pos n).le)])
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦
    (awgnAlphaMI_one_sub_eq_integral_mmseAlpha P (ha_pos n)
      (div_le_self hsnr.le (by linarith [Nat.cast_nonneg (α := ℝ) n])) hfin).symm)

/-- Interval-integral formulation of `awgnAlphaMI_one_toReal_eq_integral_mmseAlpha`. -/
theorem awgnAlphaMI_one_toReal_eq_intervalIntegral_mmseAlpha (P : Measure ℝ)
    [IsProbabilityMeasure P] {snr : ℝ} (hsnr : 0 < snr) (hfin : awgnAlphaMI 1 P snr < ∞) :
    (awgnAlphaMI 1 P snr).toReal = (1 / 2 : ℝ) * ∫ γ in (0 : ℝ)..snr, mmseAlpha 1 P γ := by
  rw [intervalIntegral.integral_of_le hsnr.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact awgnAlphaMI_one_toReal_eq_integral_mmseAlpha P hsnr hfin

/-! ### Section 2: Discrete $\alpha = 1$ High-SNR Limit -/

private lemma awgnKernel_real_abs_ge_le {snr : ℝ} (hsnr : 0 < snr) (x : ℝ) {d : ℝ} (hd : 0 < d) :
    (awgnKernel snr x).real {y : ℝ | d ≤ |y - x|} ≤ (d ^ 2 * snr)⁻¹ := by
  let μ := awgnKernel snr x
  have hμ_eq : μ = gaussianReal x (Real.toNNReal snr⁻¹) := awgnKernel_of_pos hsnr x
  have h2 : MemLp id 2 μ := hμ_eq ▸ memLp_id_gaussianReal 2
  have hint : Integrable (fun y : ℝ ↦ (y - x) ^ 2) μ := integrable_sub_sq_of_memLp_two h2 x
  have hvar : ∫ y, (y - x) ^ 2 ∂μ = snr⁻¹ := by
    rw [integral_sub_sq_eq_variance_add_sq h2 x, hμ_eq, integral_id_gaussianReal,
      variance_id_gaussianReal, sub_self, sq, mul_zero, add_zero,
      Real.coe_toNNReal _ (inv_pos.mpr hsnr).le]
  have hm_set : MeasurableSet {y : ℝ | d ≤ |y - x|} :=
    measurableSet_le measurable_const (measurable_id.sub measurable_const).norm
  have hm_sq : MeasurableSet {y : ℝ | d ^ 2 ≤ (y - x) ^ 2} :=
    measurableSet_le measurable_const ((measurable_id.sub measurable_const).pow_const 2)
  have hsub : {y : ℝ | d ≤ |y - x|} ⊆ {y : ℝ | d ^ 2 ≤ (y - x) ^ 2} := fun y hy ↦ by
    simpa using sq_le_sq.mpr (by rw [abs_of_nonneg hd.le]; exact hy)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun y ↦ sq_nonneg (y - x))
    hint (d ^ 2)
  have hle : d ^ 2 * μ.real {y : ℝ | d ≤ |y - x|} ≤ snr⁻¹ := by
    refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg d)).trans ?_
    exact hvar ▸ hmarkov
  exact ((le_div_iff₀' (sq_pos_of_pos hd)).mpr hle).trans_eq
    (by rw [div_eq_inv_mul, ← mul_inv, mul_comm])

private lemma tendsto_awgnKernel_real_Ioo_one (a : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun snr : ℝ ↦ (awgnKernel snr a).real (Set.Ioo (a - r) (a + r))) atTop (𝓝 1) := by
  have hlim0 : Tendsto (fun snr : ℝ ↦ (r ^ 2 * snr)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.pos_mul_atTop (sq_pos_of_pos hr) tendsto_id)
  have hsub : (Set.Ioo (a - r) (a + r))ᶜ ⊆ {y : ℝ | r ≤ |y - a|} := fun y hy ↦ by
    by_contra hlt; change ¬ r ≤ |y - a| at hlt; rw [not_le] at hlt
    exact hy ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
  have h1 : ∀ᶠ snr : ℝ in atTop,
      1 - (r ^ 2 * snr)⁻¹ ≤ (awgnKernel snr a).real (Set.Ioo (a - r) (a + r)) :=
    (eventually_gt_atTop 0).mono fun snr hsnr ↦ by
      have hc : (awgnKernel snr a).real (Set.Ioo (a - r) (a + r)) =
          1 - (awgnKernel snr a).real (Set.Ioo (a - r) (a + r))ᶜ := by
        rw [measureReal_def, measureReal_def,
          measure_compl measurableSet_Ioo (measure_ne_top _ _), measure_univ,
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]; ring
      rw [hc]; linarith [(measureReal_mono hsub).trans (awgnKernel_real_abs_ge_le hsnr a hr)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hlim0)
    tendsto_const_nhds h1 (Eventually.of_forall fun _ ↦ measureReal_le_one)

private lemma tendsto_awgnOutput_real_Ioo_le_of_Icc_lt (P : Measure ℝ) [IsProbabilityMeasure P]
    {a r M : ℝ} (hr : 0 < r) (hM : (P (Set.Icc (a - r) (a + r))).toReal < M) :
    ∀ᶠ snr : ℝ in atTop, (awgnKernel snr ∘ₘ P).real (Set.Ioo (a - r) (a + r)) ≤ M := by
  let A : Set ℝ := Set.Icc (a - r) (a + r)
  let s : Set ℝ := Set.Ioo (a - r) (a + r)
  have hA : MeasurableSet A := measurableSet_Icc
  have hs : MeasurableSet s := measurableSet_Ioo
  have htail_lim : Tendsto (fun snr : ℝ ↦ ∫ x in Aᶜ, (awgnKernel snr x).real s ∂P) atTop (𝓝 0) := by
    have h0 := tendsto_integral_filter_of_dominated_convergence (μ := P.restrict Aᶜ)
      (F := fun snr x ↦ (awgnKernel snr x).real s) (f := fun _ ↦ 0) (fun _ ↦ 1)
      (Eventually.of_forall fun snr ↦
        ((awgnKernel snr).measurable_coe hs).ennreal_toReal.aestronglyMeasurable.restrict)
      (Eventually.of_forall fun _ ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      (integrable_const _) ((ae_restrict_mem hA.compl).mono fun x hx ↦ by
        have hd_pos : 0 < min |x - (a - r)| |x - (a + r)| := by
          have hne : x < a - r ∨ a + r < x := by
            by_contra h; push Not at h; exact hx h
          rcases hne with h | h <;> exact lt_min (abs_pos.mpr (by linarith))
            (abs_pos.mpr (by linarith))
        set d := min |x - (a - r)| |x - (a + r)|
        have hsub : s ⊆ {y : ℝ | d ≤ |y - x|} := fun y hy ↦ by
          rcases le_total x (a - r) with hx1 | hx1
          · have h1 : d ≤ (a - r) - x := (min_le_left _ _).trans
              (le_of_eq ((abs_of_nonpos (by linarith)).trans (neg_sub _ _)))
            have h2 : (a - r) - x ≤ |y - x| :=
              le_trans (by linarith [hy.1]) (le_abs_self _)
            exact h1.trans h2
          · have hx2 : a + r < x := by
              by_contra hle; exact hx ⟨hx1, not_lt.mp hle⟩
            have h1 : d ≤ x - (a + r) :=
              (min_le_right _ _).trans (le_of_eq (abs_of_pos (by linarith)))
            have h2 : x - (a + r) ≤ |y - x| :=
              le_trans (by linarith [hy.2]) (neg_le_abs _)
            exact h1.trans h2
        have hlim0 : Tendsto (fun snr : ℝ ↦ (d ^ 2 * snr)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_const_nhds.pos_mul_atTop (sq_pos_of_pos hd_pos)
            tendsto_id)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
          (Eventually.of_forall fun _ ↦ measureReal_nonneg)
          ((eventually_gt_atTop 0).mono fun snr hsnr ↦
            (measureReal_mono hsub).trans (awgnKernel_real_abs_ge_le hsnr x hd_pos)))
    simpa using h0
  filter_upwards [(tendsto_order.mp htail_lim).2 (M - (P A).toReal) (sub_pos.mpr hM)] with snr htail
  have heq_int : (awgnKernel snr ∘ₘ P).real s = ∫ x, (awgnKernel snr x).real s ∂P := by
    rw [measureReal_def, Measure.bind_apply hs (awgnKernel snr).aemeasurable]
    have hm : Measurable fun x : ℝ ↦ (awgnKernel snr x).real s :=
      ((awgnKernel snr).measurable_coe hs).ennreal_toReal
    have hint : Integrable (fun x : ℝ ↦ (awgnKernel snr x).real s) P :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all P fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg),
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all P fun _ ↦ measureReal_nonneg)]
    congr 1; exact lintegral_congr fun x ↦ by
      rw [measureReal_def]; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hint_all : Integrable (fun x : ℝ ↦ (awgnKernel snr x).real s) P :=
    Integrable.of_bound (((awgnKernel snr).measurable_coe hs).ennreal_toReal.aestronglyMeasurable)
      1 (ae_of_all P fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [heq_int, ← integral_add_compl hA hint_all]
  have hA_le : ∫ x in A, (awgnKernel snr x).real s ∂P ≤ (P A).toReal := by
    simpa [measureReal_def] using setIntegral_mono_on hint_all.integrableOn
      (integrableOn_const (hs := measure_ne_top P A)) hA (fun x _ ↦ measureReal_le_one)
  linarith

private lemma singleton_lt_klDiv_awgnKernel_eventually (P : Measure ℝ) [IsProbabilityMeasure P]
    {a : ℝ} (ha0 : P {a} ≠ 0) (ha1 : (P {a}).toReal < 1) {u : ℝ≥0∞}
    (hu : u < ENNReal.ofReal (-Real.log (P {a}).toReal)) :
    ∀ᶠ snr : ℝ in atTop, u ≤ klDiv (awgnKernel snr a) (awgnKernel snr ∘ₘ P) := by
  have hp_pos : 0 < (P {a}).toReal := ENNReal.toReal_pos ha0 (measure_ne_top P {a})
  have hcont : ContinuousAt (fun t : ℝ ↦ ENNReal.ofReal (-Real.log t)) (P {a}).toReal :=
    ENNReal.continuous_ofReal.continuousAt.comp ((Real.continuousAt_log hp_pos.ne').neg)
  obtain ⟨M, hMp, hM1, huM⟩ : ∃ M : ℝ, (P {a}).toReal < M ∧ M < 1 ∧
      u < ENNReal.ofReal (-Real.log M) := by
    have hev : ∀ᶠ M in 𝓝 (P {a}).toReal, u < ENNReal.ofReal (-Real.log M) :=
      (hcont.tendsto.eventually (Ioi_mem_nhds hu))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
    let M := (P {a}).toReal + min ((1 - (P {a}).toReal) / 2) (δ / 2)
    have hmin_pos : 0 < min ((1 - (P {a}).toReal) / 2) (δ / 2) :=
      lt_min (by linarith) (by positivity)
    refine ⟨M, by linarith, by linarith [min_le_left ((1 - (P {a}).toReal) / 2) (δ / 2)],
      hball (Metric.mem_ball.mpr ?_)⟩
    rw [Real.dist_eq, show M - (P {a}).toReal = min ((1 - (P {a}).toReal) / 2) (δ / 2) by
      dsimp [M]; ring, abs_of_pos hmin_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hinter : (⋂ n : ℕ, Set.Icc (a - ((n : ℝ) + 1)⁻¹) (a + ((n : ℝ) + 1)⁻¹)) = {a} := by
    ext x; simp only [Set.mem_iInter, Set.mem_Icc, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun h n ↦ by
      rw [h]; constructor <;> linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]⟩
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hne))
    have hxn := hx n
    have hle : |x - a| ≤ ((n : ℝ) + 1)⁻¹ := abs_le.mpr ⟨by linarith [hxn.1], by linarith [hxn.2]⟩
    rw [one_div] at hn; linarith
  have hmeas_lim : Tendsto (fun n : ℕ ↦ (P (Set.Icc (a - ((n : ℝ) + 1)⁻¹)
      (a + ((n : ℝ) + 1)⁻¹))).toReal) atTop (𝓝 (P {a}).toReal) := by
    refine (ENNReal.tendsto_toReal (measure_ne_top P {a})).comp ?_
    rw [← hinter]
    exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Icc.nullMeasurableSet)
      (fun m n hmn x ⟨hx1, hx2⟩ ↦ by
        have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        exact ⟨by linarith, by linarith⟩) ⟨0, measure_ne_top P _⟩
  obtain ⟨N, hN⟩ := ((tendsto_order.mp hmeas_lim).2 (((P {a}).toReal + M) / 2)
    (by linarith)).exists
  let r : ℝ := ((N : ℝ) + 1)⁻¹
  have hr : 0 < r := by positivity
  let M₁ : ℝ := ((P (Set.Icc (a - r) (a + r))).toReal + M) / 2
  have hM_lt : (P (Set.Icc (a - r) (a + r))).toReal < M₁ := by
    dsimp [M₁, r]; linarith
  have hM₁_lt : M₁ < M := by dsimp [M₁, r]; linarith
  have hM₁_lt1 : M₁ < 1 := hM₁_lt.trans hM1
  have huM₁ : u < ENNReal.ofReal (-Real.log M₁) := by
    refine huM.trans_le (ENNReal.ofReal_le_ofReal (neg_le_neg ?_))
    have hM₁_pos : 0 < M₁ := by
      dsimp [M₁]
      linarith [hp_pos.trans hMp, ENNReal.toReal_nonneg (a := P (Set.Icc (a - r) (a + r)))]
    exact Real.log_le_log hM₁_pos hM₁_lt.le
  let s : Set ℝ := Set.Ioo (a - r) (a + r)
  have hbin_lim : Tendsto (fun p : ℝ ↦ ENNReal.ofReal
      (p * Real.log p + (1 - p) * Real.log (1 - p) - p * Real.log M₁)) (𝓝 1)
      (𝓝 (ENNReal.ofReal (-Real.log M₁))) := by
    have hc : Continuous fun p : ℝ ↦ ENNReal.ofReal
        (p * Real.log p + (1 - p) * Real.log (1 - p) - p * Real.log M₁) := by
      refine ENNReal.continuous_ofReal.comp ?_
      have h1 : Continuous fun p : ℝ ↦ p * Real.log p := Real.continuous_mul_log
      have h2 : Continuous fun p : ℝ ↦ (1 - p) * Real.log (1 - p) :=
        Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
      exact (h1.add h2).sub (continuous_id.mul continuous_const)
    simpa using hc.tendsto 1
  have hbin_lim' : Tendsto (fun snr : ℝ ↦ ENNReal.ofReal
      ((awgnKernel snr a).real s * Real.log ((awgnKernel snr a).real s) +
        (1 - (awgnKernel snr a).real s) * Real.log (1 - (awgnKernel snr a).real s) -
        (awgnKernel snr a).real s * Real.log M₁)) atTop (𝓝 (ENNReal.ofReal (-Real.log M₁))) :=
    hbin_lim.comp (tendsto_awgnKernel_real_Ioo_one a hr)
  filter_upwards [(tendsto_order.mp (tendsto_awgnKernel_real_Ioo_one a hr)).1 (2⁻¹ : ℝ)
      (by norm_num),
    tendsto_awgnOutput_real_Ioo_le_of_Icc_lt P hr hM_lt,
    (tendsto_order.mp hbin_lim').1 u huM₁] with snr hp_gt hq_le hbin_gt
  let pI : unitInterval := ⟨(awgnKernel snr a).real s, measureReal_nonneg, measureReal_le_one⟩
  let qI : unitInterval := ⟨(awgnKernel snr ∘ₘ P).real s, measureReal_nonneg, measureReal_le_one⟩
  have hkl_ge : binaryKL pI qI ≤ klDiv (awgnKernel snr a) (awgnKernel snr ∘ₘ P) :=
    binaryKL_measureReal_le_klDiv (awgnKernel snr a) (awgnKernel snr ∘ₘ P) measurableSet_Ioo
  refine le_trans ?_ hkl_ge
  rcases (measureReal_nonneg : 0 ≤ (qI : ℝ)).eq_or_lt with hq0 | hq_pos
  · have hq_eq0 : qI = 0 := Subtype.ext hq0.symm
    have hp_ne0 : pI ≠ 0 := fun h ↦ by
      have := congrArg Subtype.val h; change (awgnKernel snr a).real s = 0 at this; linarith
    rw [hq_eq0, binaryKL_zero_right, ite_eq_right_iff.mpr fun h ↦ absurd h hp_ne0]
    exact le_top
  · rw [binaryKL_of_pos_of_lt_one pI hq_pos (hq_le.trans_lt hM₁_lt1)]
    refine hbin_gt.le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hlog_q : Real.log (qI : ℝ) ≤ Real.log M₁ := Real.log_le_log hq_pos hq_le
    have hlog_1q : Real.log (1 - (qI : ℝ)) ≤ 0 :=
      Real.log_nonpos (by linarith [hq_le.trans_lt hM₁_lt1]) (by linarith [hq_pos])
    rcases (pI.2.2).eq_or_lt with hp1 | hp1
    · have hp_eq : (awgnKernel snr a).real s = 1 := hp1
      simp only [hp1, hp_eq, sub_self, zero_mul, add_zero, one_mul, Real.log_one, zero_sub,
        one_div, Real.log_inv]
      linarith
    · have hp0 : 0 < (pI : ℝ) := by dsimp [pI]; linarith
      have h1p0 : 0 < 1 - (pI : ℝ) := sub_pos.mpr hp1
      have h1q0 : 0 < 1 - (qI : ℝ) := by linarith [hq_le.trans_lt hM₁_lt1]
      rw [Real.log_div hp0.ne' hq_pos.ne', Real.log_div h1p0.ne' h1q0.ne']
      nlinarith

private lemma lintegral_eq_tsum_positiveSingletons {P : Measure ℝ} [IsProbabilityMeasure P]
    (hdiff : P.diffusePart = 0) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂P = ∑' x : P.positiveSingletons, P {x.1} * f x.1 := by
  have hP := P.atomicPart_add_diffusePart
  rw [hdiff, add_zero, Measure.atomicPart_eq_sum_dirac] at hP
  conv_lhs => rw [← hP, lintegral_sum_measure]
  exact tsum_congr fun x ↦ by rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Discrete Shannon ($\alpha = 1$) high-SNR limit: for any purely atomic probability measure `P` on
`ℝ` (`P.diffusePart = 0`), $\lim_{\mathrm{snr} \to \infty} I_1(\mathsf{X}; \mathrm{snr}) =
H_1(\mathsf{X})$ in `ℝ≥0∞`. -/
theorem tendsto_awgnAlphaMI_one_atTop_of_diffusePart_eq_zero (P : Measure ℝ)
    [IsProbabilityMeasure P] (hdiff : P.diffusePart = 0) :
    Tendsto (awgnAlphaMI 1 P) atTop (𝓝 (renyiEntropyRV 1 id P)) := by
  classical
  let H : ℝ≥0∞ := renyiEntropyRV 1 id P
  have hsum : HasSum (fun x : ℝ ↦ P {x}) 1 := (diffusePart_eq_zero_iff_hasSum_singleton P).mp hdiff
  let q : PMF ℝ := ⟨fun x ↦ P {x}, hsum⟩
  have hH_eq :
      H = ∑' x : P.positiveSingletons, P {x.1} * ENNReal.ofReal (-Real.log (P {x.1}).toReal) := by
    have hrv : H = pmfRenyiEntropy 1 q :=
      (renyiEntropyRV_of_hasSum 1 hsum).trans (congrArg (pmfRenyiEntropy 1) (PMF.ext fun _ ↦ rfl))
    rw [hrv, pmfRenyiEntropy_one, pmfShannonEntropy_def]
    have hts : (∑' x : ℝ, ENNReal.ofReal (Real.negMulLog (P {x}).toReal)) =
        ∑' x : P.positiveSingletons, ENNReal.ofReal (Real.negMulLog (P {x.1}).toReal) :=
      (Subtype.val_injective.tsum_eq fun y hy ↦ by
        rw [Function.mem_support] at hy; by_contra hmem; rw [Subtype.range_coe] at hmem
        have hy0 : P {y} = 0 := not_not.mp fun hne ↦
          hmem ((Measure.mem_positiveSingletons_iff P y).mpr hne)
        exact hy (by simp [hy0])).symm
    refine hts.trans (tsum_congr fun x ↦ ?_)
    rw [Real.negMulLog, show -(P {x.1}).toReal * Real.log (P {x.1}).toReal =
        (P {x.1}).toReal * (-Real.log (P {x.1}).toReal) by ring,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top P {x.1})]
  have hP_pos : ∀ x : P.positiveSingletons, P {x.1} ≠ 0 := fun x ↦
    (Measure.mem_positiveSingletons_iff P x.1).mp x.2
  have h_upper : Filter.limsup (awgnAlphaMI 1 P) atTop ≤ H :=
    (limsup_le_limsup (Eventually.of_forall fun snr ↦ by
      simpa only [one_div_one, ENNReal.ofReal_one] using
        awgnAlphaMI_le_renyiEntropyRV_of_diffusePart_eq_zero P hdiff one_pos snr)).trans_eq
      (limsup_const H)
  have h_lower : H ≤ Filter.liminf (awgnAlphaMI 1 P) atTop := by
    refine le_of_forall_lt fun c₀ hc₀ ↦ ?_
    obtain ⟨c, hc₀c, hc⟩ := exists_between hc₀
    rw [hH_eq, tsum_eq_iSup_sum] at hc
    obtain ⟨F, hF⟩ := lt_iSup_iff.mp hc
    let F' := F.filter fun a : P.positiveSingletons ↦ (P {a.1}).toReal < 1
    have hF' : c < ∑ a ∈ F', P {a.1} * ENNReal.ofReal (-Real.log (P {a.1}).toReal) := by
      refine hF.trans_eq (Finset.sum_subset (Finset.filter_subset _ F) fun a ha hna ↦ ?_).symm
      rw [Finset.mem_filter, not_and, not_lt] at hna
      have hle1 : (P {a.1}).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      have heq1 : (P {a.1}).toReal = 1 := le_antisymm hle1 (hna ha)
      simp [heq1]
    have hF'ne : F'.Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
      simp [hem] at hF'
    have hS_ne_top : (∑ a ∈ F', P {a.1} * ENNReal.ofReal (-Real.log (P {a.1}).toReal)) ≠ ∞ :=
      (ENNReal.sum_lt_top.mpr fun a _ ↦
        ENNReal.mul_lt_top (measure_lt_top P _) ENNReal.ofReal_lt_top).ne
    have hc_ne_top : c ≠ ∞ := (hF'.trans (lt_top_iff_ne_top.mpr hS_ne_top)).ne
    have hS_real : c.toReal < ∑ a ∈ F', (P {a.1}).toReal * (-Real.log (P {a.1}).toReal) := by
      have hlt := (ENNReal.toReal_lt_toReal hc_ne_top hS_ne_top).mpr hF'
      rwa [ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (measure_ne_top P _)
        ENNReal.ofReal_ne_top), Finset.sum_congr rfl fun a ha ↦ by
        have ha1 := (Finset.mem_filter.mp ha).2
        have hp_pos := ENNReal.toReal_pos (hP_pos a) (measure_ne_top P _)
        rw [ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos hp_pos.le ha1.le))]] at hlt
    let gap : ℝ :=
      (∑ a ∈ F', (P {a.1}).toReal * (-Real.log (P {a.1}).toReal)) - c.toReal
    have hgap : 0 < gap := sub_pos.mpr hS_real
    let m : ℝ := F'.inf' hF'ne fun a ↦ -Real.log (P {a.1}).toReal
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hF'ne).mpr fun a ha ↦ by
      have ha1 := (Finset.mem_filter.mp ha).2
      have hp_pos := ENNReal.toReal_pos (hP_pos a) (measure_ne_top P _)
      exact neg_pos.mpr (Real.log_neg hp_pos ha1)
    let δ : ℝ := min (m / 2) (gap / (2 * ∑ a ∈ F', (P {a.1}).toReal))
    have hP_sum_pos : 0 < ∑ a ∈ F', (P {a.1}).toReal :=
      Finset.sum_pos (fun a _ ↦ ENNReal.toReal_pos (hP_pos a) (measure_ne_top P _)) hF'ne
    have hδ : 0 < δ := lt_min (half_pos hm_pos) (div_pos hgap (by positivity))
    let u : P.positiveSingletons → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (-Real.log (P {a.1}).toReal - δ)
    have hu_lt : ∀ a ∈ F', u a < ENNReal.ofReal (-Real.log (P {a.1}).toReal) := fun a ha ↦ by
      have hm_le : m ≤ -Real.log (P {a.1}).toReal := Finset.inf'_le _ ha
      have hpos : 0 < -Real.log (P {a.1}).toReal - δ := by
        linarith [min_le_left (m / 2) (gap / (2 * ∑ a ∈ F', (P {a.1}).toReal))]
      exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
    have h_each : ∀ a ∈ F', ∀ᶠ snr : ℝ in atTop,
        u a ≤ klDiv (awgnKernel snr a.1) (awgnKernel snr ∘ₘ P) := fun a ha ↦
      singleton_lt_klDiv_awgnKernel_eventually P (hP_pos a) (Finset.mem_filter.mp ha).2 (hu_lt a ha)
    have hc_lt_sum : c < ∑ a ∈ F', P {a.1} * u a := by
      rw [← ENNReal.toReal_lt_toReal hc_ne_top (ENNReal.sum_lt_top.mpr fun _ _ ↦
        ENNReal.mul_lt_top (measure_lt_top P _) ENNReal.ofReal_lt_top).ne,
        ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top P _)
          ENNReal.ofReal_ne_top)]
      calc c.toReal = (∑ a ∈ F', (P {a.1}).toReal * (-Real.log (P {a.1}).toReal)) - gap := by
            dsimp [gap]; ring
        _ < ∑ a ∈ F', (P {a.1}).toReal * (-Real.log (P {a.1}).toReal - δ) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            have hle : (∑ a ∈ F', (P {a.1}).toReal) * δ ≤ gap / 2 := by
              calc (∑ a ∈ F', (P {a.1}).toReal) * δ
                  ≤ (∑ a ∈ F', (P {a.1}).toReal) *
                      (gap / (2 * ∑ a ∈ F', (P {a.1}).toReal)) :=
                    mul_le_mul_of_nonneg_left (min_le_right _ _) hP_sum_pos.le
                _ = gap / 2 := by field_simp [hP_sum_pos.ne']
            linarith
        _ = ∑ a ∈ F', (P {a.1} * u a).toReal := Finset.sum_congr rfl fun a ha ↦ by
            have hm_le : m ≤ -Real.log (P {a.1}).toReal := Finset.inf'_le _ ha
            have hpos : 0 ≤ -Real.log (P {a.1}).toReal - δ := by
              linarith [min_le_left (m / 2) (gap / (2 * ∑ a ∈ F', (P {a.1}).toReal))]
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos]
    have hev_mi : ∀ᶠ snr : ℝ in atTop, c < awgnAlphaMI 1 P snr :=
      (F'.eventually_all.mpr h_each).mono fun snr hsnr ↦ by
        refine hc_lt_sum.trans_le ?_
        have hmi_eq : awgnAlphaMI 1 P snr =
            ∑' x : P.positiveSingletons,
              P {x.1} * klDiv (awgnKernel snr x.1) (awgnKernel snr ∘ₘ P) := by
          rw [awgnAlphaMI_one_eq_lintegral_klDiv, lintegral_eq_tsum_positiveSingletons hdiff]
        rw [hmi_eq]
        exact (Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hsnr a ha) zero_le).trans
          (sum_le_tsum F')
    exact hc₀c.trans_le (le_liminf_of_le (by isBoundedDefault) (hev_mi.mono fun _ h ↦ h.le))
  exact tendsto_of_liminf_eq_limsup
    (le_antisymm ((liminf_le_limsup (f := atTop)).trans h_upper) h_lower)
    (le_antisymm h_upper (h_lower.trans (liminf_le_limsup (f := atTop))))

/-- Real-valued discrete Shannon ($\alpha = 1$) high-SNR limit when $H_1(\mathsf{X}) < \infty$. -/
theorem tendsto_awgnAlphaMI_one_toReal_atTop_of_diffusePart_eq_zero (P : Measure ℝ)
    [IsProbabilityMeasure P] (hdiff : P.diffusePart = 0) (hfin : renyiEntropyRV 1 id P < ∞) :
    Tendsto (fun snr ↦ (awgnAlphaMI 1 P snr).toReal) atTop
      (𝓝 (renyiEntropyRV 1 id P).toReal) :=
  (ENNReal.tendsto_toReal hfin.ne).comp
    (tendsto_awgnAlphaMI_one_atTop_of_diffusePart_eq_zero P hdiff)

/-! ### Section 3: New Entropic Identities (Propositions 7 and 8) -/

private lemma integrableOn_Ioi_and_tendsto_of_intervalIntegral {g : ℝ → ℝ} {α L : ℝ}
    (hα : 0 < α) (hg_nn : ∀ γ, 0 ≤ g γ)
    (hint : ∀ snr > 0, IntegrableOn g (Set.Ioo 0 snr) volume)
    (hlim : Tendsto (fun snr : ℝ ↦ (α / 2) * ∫ γ in (0 : ℝ)..snr, g γ) atTop (𝓝 L)) :
    IntegrableOn g (Set.Ioi 0) volume ∧
      (L = (α / 2) * ∫ γ in Set.Ioi 0, g γ) ∧
      Tendsto (fun snr : ℝ ↦ (α / 2) * ∫ γ in (0 : ℝ)..snr, g γ) atTop (𝓝 L) := by
  have hint_ioc : ∀ snr : ℝ, IntegrableOn g (Set.Ioc 0 snr) volume := fun snr ↦ by
    rcases le_or_gt snr 0 with hle | hgt
    · rw [Set.Ioc_eq_empty hle.not_gt]; exact integrableOn_empty
    · exact (hint snr hgt).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hlim_norm : Tendsto (fun snr : ℝ ↦ ∫ γ in (0 : ℝ)..snr, ‖g γ‖) atTop (𝓝 ((2 / α) * L)) := by
    have h1 := hlim.const_mul (2 / α)
    refine h1.congr' ((eventually_gt_atTop 0).mono fun snr hsnr ↦ ?_)
    dsimp only; simp_rw [intervalIntegral.integral_of_le hsnr.le]
    have heq : ∫ γ in Set.Ioc 0 snr, ‖g γ‖ = ∫ γ in Set.Ioc 0 snr, g γ :=
      setIntegral_congr_fun measurableSet_Ioc fun γ _ ↦ Real.norm_of_nonneg (hg_nn γ)
    rw [heq]; field_simp [hα.ne']
  have hIoi : IntegrableOn g (Set.Ioi 0) volume :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto ((2 / α) * L) 0
      (fun snr ↦ hint_ioc snr) tendsto_id hlim_norm
  have h_imp :=
    (intervalIntegral_tendsto_integral_Ioi (f := g) (μ := volume) 0 hIoi tendsto_id).const_mul
      (α / 2)
  exact ⟨hIoi, tendsto_nhds_unique hlim h_imp, hlim⟩

private lemma ennreal_eq_mul_lintegral_of_tendsto_interval {g : ℝ → ℝ} {f : ℝ → ℝ≥0∞}
    {α : ℝ} {H : ℝ≥0∞} (hα : 0 < α) (hg_m : ContinuousOn g (Set.Ioi 0))
    (hg_nn : ∀ γ, 0 ≤ g γ) (hf_fin : ∀ snr > 0, f snr ≠ ∞)
    (hint : ∀ snr > 0, IntegrableOn g (Set.Ioo 0 snr) volume)
    (heq : ∀ snr > 0, (f snr).toReal = (α / 2) * ∫ γ in (0 : ℝ)..snr, g γ)
    (hlim : Tendsto f atTop (𝓝 H)) :
    H = ENNReal.ofReal (α / 2) * ∫⁻ γ in Set.Ioi 0, ENNReal.ofReal (g γ) ∂volume := by
  have hf_eq : ∀ snr > 0, f snr = ENNReal.ofReal (α / 2) *
      ∫⁻ γ in Set.Ioo 0 snr, ENNReal.ofReal (g γ) ∂volume := fun snr hsnr ↦ by
    rw [← ENNReal.ofReal_toReal (hf_fin snr hsnr), heq snr hsnr,
      ENNReal.ofReal_mul (by positivity), intervalIntegral.integral_of_le hsnr.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal (hint snr hsnr) (ae_of_all _ fun γ ↦ hg_nn γ)]
  have hcover : MeasureTheory.AECover (volume.restrict (Set.Ioi (0 : ℝ))) atTop
      (fun n : ℕ ↦ Set.Ioo (0 : ℝ) ((n : ℝ) + 1)) := by
    refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun γ hγ ↦ ?_, fun _ ↦ measurableSet_Ioo⟩
    filter_upwards [eventually_ge_atTop (⌈γ⌉₊ + 1)] with n hn
    exact ⟨hγ, lt_of_le_of_lt (Nat.le_ceil γ) (by exact_mod_cast (by omega : ⌈γ⌉₊ < n + 1))⟩
  have hlim_nat : Tendsto (fun n : ℕ ↦ f ((n : ℝ) + 1)) atTop
      (𝓝 (ENNReal.ofReal (α / 2) * ∫⁻ γ in Set.Ioi 0, ENNReal.ofReal (g γ) ∂volume)) := by
    have hm : AEMeasurable (fun γ : ℝ ↦ ENNReal.ofReal (g γ)) (volume.restrict (Set.Ioi 0)) :=
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (hg_m.aestronglyMeasurable measurableSet_Ioi).aemeasurable)
    have hL := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (α / 2))
      (hcover.lintegral_tendsto_of_countably_generated hm) (Or.inr ENNReal.ofReal_ne_top)
    refine hL.congr fun n ↦ ?_
    rw [hf_eq ((n : ℝ) + 1) (by positivity), Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr Ioo_subset_Ioi_self]
  have hsub : Tendsto (fun n : ℕ ↦ f ((n : ℝ) + 1)) atTop (𝓝 H) :=
    hlim.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact tendsto_nhds_unique hsub hlim_nat

/-- **Proposition 7, Subcritical Case ($0 < \alpha < 1$)** (`\label{prop:NewEntrDiscr}`,
`ArXiv_Revision_v2.tex:1035-1044`): for any purely atomic probability
measure `P` on `ℝ` (`P.diffusePart = 0`) and $0 < \alpha < 1$,
$H_{1/\alpha}(\mathsf{X}) = \frac{\alpha}{2} \int_0^\infty
\mathrm{mmse}_\alpha(\mathsf{X}; \gamma)\,d\gamma$, with `mmseAlpha α P` integrable on `(0, ∞)`.
-/
theorem renyiEntropyRV_eq_improper_integral_mmseAlpha_of_lt_one (P : Measure ℝ)
    [IsProbabilityMeasure P] (hdiff : P.diffusePart = 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (mmseAlpha α P) (Set.Ioi 0) volume ∧
      (renyiEntropyRV (ENNReal.ofReal (1 / α)) id P).toReal =
        (α / 2) * ∫ γ in Set.Ioi 0, mmseAlpha α P γ ∧
      Tendsto (fun snr : ℝ ↦ (α / 2) * ∫ γ in (0 : ℝ)..snr, mmseAlpha α P γ) atTop
        (𝓝 (renyiEntropyRV (ENNReal.ofReal (1 / α)) id P).toReal) := by
  have hlim_mi :=
    tendsto_awgnAlphaMI_toReal_atTop_of_diffusePart_eq_zero_of_lt_one P hdiff hα0 hα1
  have hlim_int : Tendsto (fun snr : ℝ ↦ (α / 2) * ∫ γ in (0 : ℝ)..snr, mmseAlpha α P γ) atTop
      (𝓝 (renyiEntropyRV (ENNReal.ofReal (1 / α)) id P).toReal) :=
    hlim_mi.congr' ((eventually_gt_atTop 0).mono fun snr hsnr ↦
      awgnAlphaMI_toReal_eq_intervalIntegral_mmseAlpha P hα0 hα1.ne hsnr
        (hasTiltedOutputPDF_of_lt_one P hα0 hα1 hsnr))
  have hres := integrableOn_Ioi_and_tendsto_of_intervalIntegral hα0 (mmseAlpha_nonneg α P)
    (fun snr hsnr ↦ integrableOn_mmseAlpha_Ioo P hα0 hα1.ne hsnr
      (hasTiltedOutputPDF_of_lt_one P hα0 hα1 hsnr)) hlim_int
  exact ⟨hres.1, hres.2.1, hres.2.2⟩

/-- Extended-real (`ℝ≥0∞`) Lebesgue-integral form of Proposition 7
for $0 < \alpha < 1$ and any purely atomic probability measure `P` on `ℝ` (`P.diffusePart = 0`). -/
theorem renyiEntropyRV_eq_lintegral_mmseAlpha_of_lt_one (P : Measure ℝ) [IsProbabilityMeasure P]
    (hdiff : P.diffusePart = 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    renyiEntropyRV (ENNReal.ofReal (1 / α)) id P =
      ENNReal.ofReal (α / 2) * ∫⁻ γ in Set.Ioi 0, ENNReal.ofReal (mmseAlpha α P γ) ∂volume :=
  ennreal_eq_mul_lintegral_of_tendsto_interval hα0
    (continuousOn_mmseAlpha P hα0 hα1.ne one_pos (hasTiltedOutputPDF_of_lt_one P hα0 hα1 one_pos))
    (mmseAlpha_nonneg α P)
    (fun _ hsnr ↦ (awgnAlphaMI_lt_top_of_hasTiltedOutputPDF P hα0 hα1.ne hsnr
      (hasTiltedOutputPDF_of_lt_one P hα0 hα1 hsnr)).ne)
    (fun _ hsnr ↦ integrableOn_mmseAlpha_Ioo P hα0 hα1.ne hsnr
      (hasTiltedOutputPDF_of_lt_one P hα0 hα1 hsnr))
    (fun _ hsnr ↦ awgnAlphaMI_toReal_eq_intervalIntegral_mmseAlpha P hα0 hα1.ne hsnr
      (hasTiltedOutputPDF_of_lt_one P hα0 hα1 hsnr))
    (tendsto_awgnAlphaMI_atTop_of_diffusePart_eq_zero_of_lt_one P hdiff hα0 hα1)

/-- **Proposition 7, Shannon Case ($\alpha = 1$)** (`\label{prop:NewEntrDiscr}`,
`ArXiv_Revision_v2.tex:1035-1044`): for any discrete law `P` with finite Shannon entropy
$H_1(\mathsf{X}) < \infty$, $H_1(\mathsf{X}) = \frac{1}{2}\int_0^\infty
\mathrm{mmse}_1(\mathsf{X}; \gamma)\,d\gamma$. -/
theorem renyiEntropyRV_one_eq_improper_integral_mmseAlpha (P : Measure ℝ) [IsProbabilityMeasure P]
    (hdiff : P.diffusePart = 0) (hfin : renyiEntropyRV 1 id P < ∞) :
    IntegrableOn (mmseAlpha 1 P) (Set.Ioi 0) volume ∧
      (renyiEntropyRV 1 id P).toReal = (1 / 2 : ℝ) * ∫ γ in Set.Ioi 0, mmseAlpha 1 P γ ∧
      Tendsto (fun snr : ℝ ↦ (1 / 2 : ℝ) * ∫ γ in (0 : ℝ)..snr, mmseAlpha 1 P γ) atTop
        (𝓝 (renyiEntropyRV 1 id P).toReal) := by
  have hmi_fin : ∀ snr, awgnAlphaMI 1 P snr < ∞ := fun snr ↦
    lt_of_le_of_lt (by
      simpa only [one_div_one, ENNReal.ofReal_one] using
        awgnAlphaMI_le_renyiEntropyRV_of_diffusePart_eq_zero P hdiff one_pos snr) hfin
  have hlim_int : Tendsto (fun snr : ℝ ↦ (1 / 2 : ℝ) * ∫ γ in (0 : ℝ)..snr, mmseAlpha 1 P γ)
      atTop (𝓝 (renyiEntropyRV 1 id P).toReal) :=
    (tendsto_awgnAlphaMI_one_toReal_atTop_of_diffusePart_eq_zero P hdiff hfin).congr'
      ((eventually_gt_atTop 0).mono fun snr hsnr ↦
        awgnAlphaMI_one_toReal_eq_intervalIntegral_mmseAlpha P hsnr (hmi_fin snr))
  have hres := integrableOn_Ioi_and_tendsto_of_intervalIntegral one_pos (mmseAlpha_nonneg 1 P)
    (fun snr hsnr ↦ integrableOn_mmseAlpha_one_Ioo P hsnr (hmi_fin snr)) hlim_int
  exact ⟨hres.1, (by simpa only [one_div] using hres.2.1),
    (by simpa only [one_div] using hres.2.2)⟩

/-- Extended-real (`ℝ≥0∞`) Lebesgue-integral form of Proposition 7 at $\alpha = 1$, valid for
both finite and infinite Shannon entropy whenever $I_1(\mathsf{X}; \mathrm{snr}) < \infty$ for all
$\mathrm{snr} > 0$. -/
theorem renyiEntropyRV_one_eq_lintegral_mmseAlpha (P : Measure ℝ) [IsProbabilityMeasure P]
    (hdiff : P.diffusePart = 0) (hfin : ∀ snr > 0, awgnAlphaMI 1 P snr < ∞) :
    renyiEntropyRV 1 id P =
      ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ γ in Set.Ioi 0, ENNReal.ofReal (mmseAlpha 1 P γ) ∂volume :=
  ennreal_eq_mul_lintegral_of_tendsto_interval one_pos (continuousOn_mmseAlpha_one P)
    (mmseAlpha_nonneg 1 P) (fun snr hsnr ↦ (hfin snr hsnr).ne)
    (fun snr hsnr ↦ integrableOn_mmseAlpha_one_Ioo P hsnr (hfin snr hsnr))
    (fun snr hsnr ↦ awgnAlphaMI_one_toReal_eq_intervalIntegral_mmseAlpha P hsnr (hfin snr hsnr))
    (tendsto_awgnAlphaMI_one_atTop_of_diffusePart_eq_zero P hdiff)

/-- **Proposition 7, Supercritical Case ($\alpha > 1$)** (`\label{prop:NewEntrDiscr}`,
`ArXiv_Revision_v2.tex:1035-1044`): for any purely atomic probability measure `P` with
$H_{1/\alpha}(\mathsf{X}) < \infty$, $H_{1/\alpha}(\mathsf{X}) = \frac{\alpha}{2}\int_0^\infty
\mathrm{mmse}_\alpha(\mathsf{X}; \gamma)\,d\gamma$. -/
theorem renyiEntropyRV_eq_improper_integral_mmseAlpha_of_one_lt (P : Measure ℝ)
    [IsProbabilityMeasure P] (hdiff : P.diffusePart = 0) {α : ℝ} (hα : 1 < α)
    (hfin : renyiEntropyRV (ENNReal.ofReal (1 / α)) id P < ∞) :
    IntegrableOn (mmseAlpha α P) (Set.Ioi 0) volume ∧
      (renyiEntropyRV (ENNReal.ofReal (1 / α)) id P).toReal =
        (α / 2) * ∫ γ in Set.Ioi 0, mmseAlpha α P γ ∧
      Tendsto (fun snr : ℝ ↦ (α / 2) * ∫ γ in (0 : ℝ)..snr, mmseAlpha α P γ) atTop
        (𝓝 (renyiEntropyRV (ENNReal.ofReal (1 / α)) id P).toReal) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have htilted : ∀ snr > 0, HasTiltedOutputPDF α P snr := fun snr hsnr ↦
    (hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top P hα hsnr).mpr
      ((awgnAlphaMI_le_renyiEntropyRV_of_diffusePart_eq_zero P hdiff hα0 snr).trans_lt hfin)
  have hlim_int : Tendsto (fun snr : ℝ ↦ (α / 2) * ∫ γ in (0 : ℝ)..snr, mmseAlpha α P γ) atTop
      (𝓝 (renyiEntropyRV (ENNReal.ofReal (1 / α)) id P).toReal) :=
    (tendsto_awgnAlphaMI_toReal_atTop_of_diffusePart_eq_zero P hdiff hα hfin).congr'
      ((eventually_gt_atTop 0).mono fun snr hsnr ↦
        awgnAlphaMI_toReal_eq_intervalIntegral_mmseAlpha P hα0 hα.ne' hsnr (htilted snr hsnr))
  have hres := integrableOn_Ioi_and_tendsto_of_intervalIntegral hα0 (mmseAlpha_nonneg α P)
    (fun snr hsnr ↦ integrableOn_mmseAlpha_Ioo P hα0 hα.ne' hsnr (htilted snr hsnr)) hlim_int
  exact ⟨hres.1, hres.2.1, hres.2.2⟩

/-- Extended-real (`ℝ≥0∞`) Lebesgue-integral form of Proposition 7
for $\alpha > 1$, valid for both finite and infinite $H_{1/\alpha}(\mathsf{X})$ whenever
`HasTiltedOutputPDF α P δ` holds for some `δ > 0`. The existence of the Sibson tilted output
density (`∃ δ > 0, HasTiltedOutputPDF α P δ`) is the paper's standing hypothesis for the integral
$\alpha$-I-MMSE identity (`\eqref{eq:FTCLowSNR}` / Theorem 4) referenced in the proof of
Proposition 7 (`ArXiv_Revision_v2.tex:1043`). -/
theorem renyiEntropyRV_eq_lintegral_mmseAlpha_of_one_lt (P : Measure ℝ) [IsProbabilityMeasure P]
    (hdiff : P.diffusePart = 0) {α : ℝ} (hα : 1 < α)
    (hfin : ∃ δ > 0, HasTiltedOutputPDF α P δ) :
    renyiEntropyRV (ENNReal.ofReal (1 / α)) id P =
      ENNReal.ofReal (α / 2) * ∫⁻ γ in Set.Ioi 0, ENNReal.ofReal (mmseAlpha α P γ) ∂volume := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  obtain ⟨δ, hδ, hδ_fin⟩ := hfin
  have htilted : ∀ snr > 0, HasTiltedOutputPDF α P snr := fun snr hsnr ↦
    hasTiltedOutputPDF_of_hasTiltedOutputPDF P hα0 hδ hsnr hδ_fin
  exact ennreal_eq_mul_lintegral_of_tendsto_interval hα0
    (continuousOn_mmseAlpha P hα0 hα.ne' one_pos (htilted 1 one_pos))
    (mmseAlpha_nonneg α P)
    (fun snr hsnr ↦ (awgnAlphaMI_lt_top_of_hasTiltedOutputPDF P hα0 hα.ne' hsnr
      (htilted snr hsnr)).ne)
    (fun snr hsnr ↦ integrableOn_mmseAlpha_Ioo P hα0 hα.ne' hsnr (htilted snr hsnr))
    (fun snr hsnr ↦ awgnAlphaMI_toReal_eq_intervalIntegral_mmseAlpha P hα0 hα.ne' hsnr
      (htilted snr hsnr))
    (tendsto_awgnAlphaMI_atTop_of_diffusePart_eq_zero P hdiff hα)

/-- **Proposition 8** (`\label{prop:NewEntrCont}`, `ArXiv_Revision_v2.tex:1048-1067`): for
$\alpha \in (0, 1) \cup (1, \infty)$ and any continuous probability law
$P = f\,\mathrm{Leb}$ admitting the Sibson tilted output PDF (`HasTiltedOutputPDF α P δ`) and
satisfying $\lim_{t \to 0} h_{1/\alpha}(\mathsf{X} + t\mathsf{Z}) = h_{1/\alpha}(\mathsf{X})$,
$$h_{1/\alpha}(\mathsf{X}) = \frac{\alpha}{2} \int_0^\infty \left(\mathrm{mmse}_\alpha(\mathsf{X};
\gamma) - \frac{1}{2\pi \alpha^{\frac{\alpha}{\alpha - 1}} + \alpha \gamma}\right)\,d\gamma.$$
This formulation also drops the paper's unused $\mathbb{E}[\mathsf{X}^2] < \infty$ hypothesis. -/
theorem renyiDiffEntropy_eq_improper_integral_mmseAlpha (f : ℝ → ℝ)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hfin : ∃ δ > 0, HasTiltedOutputPDF α (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) δ)
    (hcont : Tendsto (fun t : ℝ ↦
        renyiDiffEntropy (1 / α)
          (gaussianSmoothedPDF (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (t ^ 2)))
      (𝓝[≠] 0) (𝓝 (renyiDiffEntropy (1 / α) f))) :
    let P := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
    Tendsto (fun snr : ℝ ↦ (α / 2) * ∫ γ in (0 : ℝ)..snr,
        (mmseAlpha α P γ - (2 * Real.pi * α ^ (α / (α - 1)) + α * γ)⁻¹))
      atTop (𝓝 (renyiDiffEntropy (1 / α) f)) := by
  intro P
  obtain ⟨δ, hδ, hδ_fin⟩ := hfin
  have htilted : ∀ snr > 0, HasTiltedOutputPDF α P snr := fun snr hsnr ↦
    hasTiltedOutputPDF_of_hasTiltedOutputPDF P hα0 hδ hsnr hδ_fin
  let β : ℝ := 2 * Real.pi * α ^ (1 / (α - 1))
  have hβ : 0 < β := by dsimp [β]; positivity
  have hαβ_eq : 2 * Real.pi * α ^ (α / (α - 1)) = α * β := by
    dsimp [β]
    rw [show α / (α - 1) = 1 + 1 / (α - 1) by field_simp [sub_ne_zero.mpr hα1]; ring,
      Real.rpow_add hα0, Real.rpow_one]
    ring
  have hZ_eq : renyiDiffEntropy α (gaussianPDFReal 0 1) = 2⁻¹ * Real.log β := by
    rw [renyiDiffEntropy_stdGaussian hα0 hα1]; dsimp [β]
    rw [Real.log_mul Real.two_pi_pos.ne' (Real.rpow_pos_of_pos hα0 _).ne', Real.log_rpow hα0]
    field_simp [sub_ne_zero.mpr hα1]; ring
  have ht_lim : Tendsto (fun snr : ℝ ↦ (Real.sqrt (α * snr))⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, (eventually_gt_atTop 0).mono fun snr hsnr ↦
      (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hα0 hsnr))).ne'⟩
    exact tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp
      (tendsto_const_nhds.pos_mul_atTop hα0 tendsto_id))
  have h_lhs : Tendsto (fun snr : ℝ ↦
      renyiDiffEntropy (1 / α) (gaussianSmoothedPDF P (((Real.sqrt (α * snr))⁻¹) ^ 2))) atTop
      (𝓝 (renyiDiffEntropy (1 / α) f)) := hcont.comp ht_lim
  have h_err : Tendsto (fun snr : ℝ ↦ 2⁻¹ * Real.log (1 + β / snr)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun snr : ℝ ↦ 1 + β / snr) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := β)).div_atTop tendsto_id)
    simpa using ((h1.log one_ne_zero).const_mul (2⁻¹ : ℝ))
  have heq : (fun snr : ℝ ↦ (α / 2) * ∫ γ in (0 : ℝ)..snr,
        (mmseAlpha α P γ - (2 * Real.pi * α ^ (α / (α - 1)) + α * γ)⁻¹)) =ᶠ[atTop]
      fun snr : ℝ ↦
        renyiDiffEntropy (1 / α) (gaussianSmoothedPDF P (((Real.sqrt (α * snr))⁻¹) ^ 2)) -
          2⁻¹ * Real.log (1 + β / snr) := by
    filter_upwards [eventually_gt_atTop 0] with snr hsnr
    have hαsnr : 0 < α * snr := mul_pos hα0 hsnr
    have hsq_eq : ((Real.sqrt (α * snr))⁻¹) ^ 2 = (α * snr)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hαsnr.le]
    have hawgn_eq : gaussianSmoothedPDF P (α * snr)⁻¹ = awgnOutputPDF P (α * snr) :=
      funext fun y ↦ (awgnOutputPDF_def P (α * snr) y).symm
    have hm1 : IntervalIntegrable (mmseAlpha α P) volume 0 snr :=
      intervalIntegrable_iff_integrableOn_Ioo_of_le hsnr.le |>.mpr
        (integrableOn_mmseAlpha_Ioo P hα0 hα1 hsnr (htilted snr hsnr))
    have hm2 : IntervalIntegrable (fun γ : ℝ ↦ (α * β + α * γ)⁻¹) volume 0 snr := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_inv₀.comp (by fun_prop) fun γ hγ ↦ ?_
      rw [Set.uIcc_of_le hsnr.le] at hγ
      exact (add_pos_of_pos_of_nonneg (mul_pos hα0 hβ) (mul_nonneg hα0.le hγ.1)).ne'
    have hsub_int : ∫ γ in (0 : ℝ)..snr, (β + γ)⁻¹ = Real.log (β + snr) - Real.log β := by
      have hint_sub : ContinuousOn (fun γ : ℝ ↦ (β + γ)⁻¹) (Set.uIcc 0 snr) :=
        continuousOn_inv₀.comp (by fun_prop) fun γ hγ ↦
          ne_of_gt (by rw [Set.uIcc_of_le hsnr.le] at hγ; linarith [hγ.1, hβ])
      simpa only [add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun γ ↦ Real.log (β + γ)) (fun γ hγ ↦ by
          rw [Set.uIcc_of_le hsnr.le] at hγ
          simpa using ((hasDerivAt_id' γ).const_add β).log (by linarith [hγ.1, hβ]))
        hint_sub.intervalIntegrable
    have hlog_corr : (α / 2) * ∫ γ in (0 : ℝ)..snr, (2 * Real.pi * α ^ (α / (α - 1)) + α * γ)⁻¹ =
        2⁻¹ * Real.log (1 + snr / β) := by
      rw [hαβ_eq]
      have hrew : (fun γ : ℝ ↦ (α * β + α * γ)⁻¹) = fun γ ↦ α⁻¹ * (β + γ)⁻¹ := by
        ext γ; rw [← mul_add, mul_inv]
      rw [hrew, intervalIntegral.integral_const_mul, hsub_int,
        ← Real.log_div (by linarith) hβ.ne',
        show (β + snr) / β = 1 + snr / β by field_simp [hβ.ne']]
      field_simp [hα0.ne']
    have h_mi :=
      awgnAlphaMI_toReal_eq_intervalIntegral_mmseAlpha P hα0 hα1 hsnr (htilted snr hsnr)
    have h_de := awgnAlphaMI_toReal_eq_diffEntropy_first P hα0 hα1 hsnr (htilted snr hsnr)
    have hlog_id : 2⁻¹ * Real.log (1 + snr / β) - 2⁻¹ * Real.log (1 + β / snr) =
        2⁻¹ * Real.log (snr / β) := by
      rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
      congr 2; field_simp [hβ.ne', hsnr.ne']; ring
    have hlog_sb : 2⁻¹ * Real.log (snr / β) = 2⁻¹ * Real.log snr - 2⁻¹ * Real.log β := by
      rw [Real.log_div hsnr.ne' hβ.ne']; ring
    have hm2' : IntervalIntegrable
        (fun γ : ℝ ↦ (2 * Real.pi * α ^ (α / (α - 1)) + α * γ)⁻¹) volume 0 snr := by
      simpa only [hαβ_eq] using hm2
    rw [hsq_eq, hawgn_eq, intervalIntegral.integral_sub hm1 hm2', mul_sub,
      ← h_mi, hlog_corr, h_de, hZ_eq]
    linarith [hlog_id, hlog_sb]
  simpa using (h_lhs.sub h_err).congr' heq.symm

/-- Concrete verification of Proposition 8 on the standard normal input
$\mathsf{X} \sim \mathcal{N}(0, 1)$ for all $\alpha \in (0, 1) \cup (1, \infty)$:
$h_{1/\alpha}(\mathcal{N}(0, 1)) = \frac{\alpha}{2}\int_0^\infty \bigl((1 + \alpha\gamma)^{-1} -
(2\pi \alpha^{\alpha / (\alpha - 1)} + \alpha\gamma)^{-1}\bigr)\,d\gamma$, where here the difference
is nonnegative and Lebesgue integrable on $(0, \infty)$. -/
theorem renyiDiffEntropy_gaussianPDFReal_std_eq_improper_integral {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≠ 1) :
    IntegrableOn (fun γ : ℝ ↦ mmseAlpha α (gaussianReal 0 1) γ -
        (2 * Real.pi * α ^ (α / (α - 1)) + α * γ)⁻¹) (Set.Ioi 0) volume ∧
      renyiDiffEntropy (1 / α) (gaussianPDFReal 0 1) =
        (α / 2) * ∫ γ in Set.Ioi 0,
          (mmseAlpha α (gaussianReal 0 1) γ - (2 * Real.pi * α ^ (α / (α - 1)) + α * γ)⁻¹) ∧
      Tendsto (fun snr : ℝ ↦ (α / 2) * ∫ γ in (0 : ℝ)..snr,
          (mmseAlpha α (gaussianReal 0 1) γ - (2 * Real.pi * α ^ (α / (α - 1)) + α * γ)⁻¹))
        atTop (𝓝 (renyiDiffEntropy (1 / α) (gaussianPDFReal 0 1))) := by
  have h1α0 : 0 < 1 / α := one_div_pos.mpr hα0
  have h1α1 : 1 / α ≠ 1 := fun h ↦ hα1 ((div_eq_one_iff_eq hα0.ne').mp h).symm
  have hP : (gaussianReal 0 1 : Measure ℝ) =
      volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hfin : ∃ δ > 0, HasTiltedOutputPDF α (gaussianReal 0 1) δ :=
    ⟨1, one_pos, by simpa using hasTiltedOutputPDF_gaussianReal hα0 zero_le_one one_pos⟩
  have hsmooth_formula : ∀ t : ℝ, t ≠ 0 →
      renyiDiffEntropy (1 / α) (gaussianSmoothedPDF (gaussianReal 0 1) (t ^ 2)) =
        2⁻¹ * Real.log (1 + t ^ 2) + renyiDiffEntropy (1 / α) (gaussianPDFReal 0 1) := by
    intro t ht
    let snr : ℝ := (α * t ^ 2)⁻¹
    have hsnr : 0 < snr := by positivity
    have hαsnr : α * snr = (t ^ 2)⁻¹ := by dsimp [snr]; field_simp [hα0.ne', ht]
    have hfin_s : HasTiltedOutputPDF α (gaussianReal 0 1) snr := by
      simpa using hasTiltedOutputPDF_gaussianReal hα0 zero_le_one hsnr
    have h_de := awgnAlphaMI_toReal_eq_diffEntropy_first (gaussianReal 0 1) hα0 hα1 hsnr hfin_s
    have h_mi : (awgnAlphaMI α (gaussianReal 0 1) snr).toReal = 2⁻¹ * Real.log (1 + α * snr) := by
      rw [awgnAlphaMI_gaussianReal_std hα0 hsnr, ENNReal.toReal_ofReal
        (mul_nonneg (by positivity) (Real.log_nonneg (by linarith [mul_pos hα0 hsnr])))]
    have hawgn : gaussianSmoothedPDF (gaussianReal 0 1) (t ^ 2) =
        awgnOutputPDF (gaussianReal 0 1) (α * snr) := by
      ext y; rw [awgnOutputPDF_def, hαsnr, inv_inv]
    have hlog_add : 2⁻¹ * Real.log (1 + α * snr) - 2⁻¹ * Real.log snr =
        2⁻¹ * Real.log (1 + t ^ 2) + 2⁻¹ * Real.log α := by
      rw [← mul_sub, ← Real.log_div (by positivity) hsnr.ne', ← mul_add,
        ← Real.log_mul (by positivity) hα0.ne']
      congr 2; dsimp [snr]; field_simp [hα0.ne', ht]; ring
    have hstd_diff : 2⁻¹ * Real.log α + renyiDiffEntropy α (gaussianPDFReal 0 1) =
        renyiDiffEntropy (1 / α) (gaussianPDFReal 0 1) := by
      rw [renyiDiffEntropy_stdGaussian hα0 hα1, renyiDiffEntropy_stdGaussian h1α0 h1α1]
      have hlog1α : Real.log (1 / α) = -Real.log α := by rw [one_div, Real.log_inv]
      rw [hlog1α]; field_simp [hα0.ne', sub_ne_zero.mpr hα1, sub_ne_zero.mpr h1α1]; ring
    rw [hawgn]; linarith
  have hcont : Tendsto (fun t : ℝ ↦
        renyiDiffEntropy (1 / α) (gaussianSmoothedPDF (gaussianReal 0 1) (t ^ 2)))
      (𝓝[≠] 0) (𝓝 (renyiDiffEntropy (1 / α) (gaussianPDFReal 0 1))) := by
    have h0 : Tendsto (fun t : ℝ ↦
        2⁻¹ * Real.log (1 + t ^ 2) + renyiDiffEntropy (1 / α) (gaussianPDFReal 0 1))
        (𝓝[≠] 0) (𝓝 (renyiDiffEntropy (1 / α) (gaussianPDFReal 0 1))) := by
      have hc : Continuous fun t : ℝ ↦
          2⁻¹ * Real.log (1 + t ^ 2) + renyiDiffEntropy (1 / α) (gaussianPDFReal 0 1) :=
        (continuous_const.mul ((continuous_const.add (continuous_pow 2)).log
          fun t ↦ (by positivity : (0 : ℝ) < 1 + t ^ 2).ne')).add continuous_const
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact h0.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hsmooth_formula t ht).symm)
  have h_imp := @renyiDiffEntropy_eq_improper_integral_mmseAlpha (gaussianPDFReal 0 1)
    (hP ▸ inferInstance) α hα0 hα1 (by simpa only [← hP] using hfin)
    (by simpa only [← hP] using hcont)
  dsimp only at h_imp; rw [← hP] at h_imp
  let g : ℝ → ℝ := fun γ ↦
    mmseAlpha α (gaussianReal 0 1) γ - (2 * Real.pi * α ^ (α / (α - 1)) + α * γ)⁻¹
  have hg_nn : ∀ γ, 0 < γ → 0 ≤ g γ := fun γ hγ ↦ by
    dsimp [g]; rw [mmseAlpha_gaussianReal_std hα0 hγ, sub_nonneg]
    have hpow_ge1 : 1 ≤ α ^ (α / (α - 1)) := by
      rcases lt_or_gt_of_ne hα1 with hlt | hgt
      · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hα0 hlt.le
          (div_nonpos_of_nonneg_of_nonpos hα0.le (sub_nonpos.mpr hlt.le))
      · exact Real.one_le_rpow hgt.le (div_nonneg hα0.le (sub_nonneg.mpr hgt.le))
    have h2pi_gt : 1 ≤ 2 * Real.pi * α ^ (α / (α - 1)) := by
      linarith [Real.two_le_pi,
        mul_le_mul_of_nonneg_left hpow_ge1 (by positivity : 0 ≤ 2 * Real.pi)]
    exact inv_anti₀ (by positivity) (by linarith)
  have hg_int : ∀ snr > 0, IntegrableOn g (Set.Ioo 0 snr) volume := fun snr hsnr ↦
    (integrableOn_mmseAlpha_Ioo (gaussianReal 0 1) hα0 hα1 hsnr
      (hasTiltedOutputPDF_of_hasTiltedOutputPDF (gaussianReal 0 1) hα0 one_pos hsnr
        (by simpa using hasTiltedOutputPDF_gaussianReal hα0 zero_le_one one_pos))).sub
      ((ContinuousOn.intervalIntegrable (continuousOn_inv₀.comp (by fun_prop) fun γ hγ ↦ by
        rw [Set.uIcc_of_le hsnr.le] at hγ
        exact (add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hα0.le hγ.1)).ne') :
          IntervalIntegrable _ volume 0 snr).1.mono_set Ioo_subset_Ioc_self)
  have hg_int_ioc : ∀ snr : ℝ, IntegrableOn g (Set.Ioc 0 snr) volume := fun snr ↦ by
    rcases le_or_gt snr 0 with hle | hgt
    · rw [Set.Ioc_eq_empty hle.not_gt]; exact integrableOn_empty
    · exact (hg_int snr hgt).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hlim_norm : Tendsto (fun snr : ℝ ↦ ∫ γ in (0 : ℝ)..snr, ‖g γ‖) atTop
      (𝓝 ((2 / α) * renyiDiffEntropy (1 / α) (gaussianPDFReal 0 1))) := by
    have h1 := h_imp.const_mul (2 / α)
    refine h1.congr' ((eventually_gt_atTop 0).mono fun snr hsnr ↦ ?_)
    dsimp only; simp_rw [intervalIntegral.integral_of_le hsnr.le]
    have heq : ∫ γ in Set.Ioc 0 snr, ‖g γ‖ = ∫ γ in Set.Ioc 0 snr, g γ :=
      setIntegral_congr_fun measurableSet_Ioc fun γ hγ ↦ Real.norm_of_nonneg (hg_nn γ hγ.1)
    rw [heq]
    change 2 / α * (α / 2 * ∫ γ in Set.Ioc 0 snr, g γ) = ∫ γ in Set.Ioc 0 snr, g γ
    field_simp [hα0.ne']
  have hIoi := integrableOn_Ioi_of_intervalIntegral_norm_tendsto
    ((2 / α) * renyiDiffEntropy (1 / α) (gaussianPDFReal 0 1)) 0 hg_int_ioc tendsto_id hlim_norm
  exact ⟨hIoi, tendsto_nhds_unique h_imp
    ((intervalIntegral_tendsto_integral_Ioi 0 hIoi tendsto_id).const_mul (α / 2)), h_imp⟩

end

end Papers.arxiv_2604_10922
