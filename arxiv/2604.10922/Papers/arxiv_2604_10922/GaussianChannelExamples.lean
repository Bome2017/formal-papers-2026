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

public import Papers.arxiv_2604_10922.ChannelRepresentations
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Closed-Form Gaussian and Binary Channel Examples (`arXiv:2604.10922v3`)

Closed-form Sibson tilted output and input distributions for centered Gaussian inputs, exact
Gaussian $\alpha$-mutual information for all $\alpha > 0$, and the equiprobable binary
($\pm 1$) $\alpha$-mutual information chain for Milanian, Dytso, and Cardone,
*"$\alpha$-Mutual Information for the Gaussian Noise Channel"* (`arXiv:2604.10922v3`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_10922.gaussianTiltedInputVar`,
  `Papers.arxiv_2604_10922.hasTiltedOutputPDF_gaussianReal`,
  `Papers.arxiv_2604_10922.tiltedOutputMeasure_gaussianReal`,
  `Papers.arxiv_2604_10922.tiltedInputMeasure_gaussianReal`,
  `Papers.arxiv_2604_10922.gaussianTiltedInputVar_eq_self_iff`,
  `Papers.arxiv_2604_10922.tendsto_gaussianTiltedInputVar_nhdsGT_zero`:
  closed-form tilted output and input Gaussian laws for $\mathsf{X} \sim \mathcal{N}(0,
  \sigma_{\mathsf{X}}^2)$ and comparison of $\sigma_{\mathsf{X}_\alpha}^2$ with
  $\sigma_{\mathsf{X}}^2$.
- `Papers.arxiv_2604_10922.awgnAlphaMI_gaussianReal`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_gaussianReal_std`:
  exact $\alpha$-mutual information $I_\alpha(\mathsf{X}; \mathrm{snr}) =
  \frac{1}{2}\log(1 + \alpha\,\mathrm{snr}\,\sigma_{\mathsf{X}}^2)$ for centered Gaussian inputs
  and all $\alpha > 0$ (including $\alpha = 1$).
- `Papers.arxiv_2604_10922.hasTiltedOutputPDF_rademacherMeasure`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_toReal_rademacherMeasure_eq_phi_integral`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_toReal_rademacherMeasure_eq_cosh_integral`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_toReal_rademacherMeasure_eq_std_integral`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_toReal_rademacherMeasure`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_rademacherMeasure`:
  equiprobable binary (`TauCeti.Probability.rademacherMeasure`) input $\alpha$-mutual information
  representations in terms of hyperbolic cosine Gaussian expectations.

## Source correspondence

- Tilted Gaussian input example (`ArXiv_Revision_v2.tex:313-319`):
  `gaussianTiltedInputVar`, `hasTiltedOutputPDF_gaussianReal`,
  `tiltedOutputMeasure_gaussianReal`, `tiltedInputMeasure_gaussianReal`,
  `gaussianTiltedInputVar_eq_self_iff`, `gaussianTiltedInputVar_eq_self_iff_of_nonneg`,
  `tendsto_gaussianTiltedInputVar_nhdsGT_zero`.
- `\label{ex1}` (`ArXiv_Revision_v2.tex:352-359`):
  `awgnAlphaMI_gaussianReal`, `awgnAlphaMI_gaussianReal_std`.
- `\label{ex2}`, `\label{eq:alphaMIBinary}` (`ArXiv_Revision_v2.tex:361-376`):
  `hasTiltedOutputPDF_rademacherMeasure`,
  `awgnAlphaMI_toReal_rademacherMeasure_eq_phi_integral`,
  `awgnAlphaMI_toReal_rademacherMeasure_eq_cosh_integral`,
  `awgnAlphaMI_toReal_rademacherMeasure_eq_std_integral`,
  `awgnAlphaMI_toReal_rademacherMeasure`, `awgnAlphaMI_rademacherMeasure` (on canonical
  `TauCeti.Probability.rademacherMeasure`).
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability (rademacherMeasure)
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

/-! ### Tilted Input and Output Distributions for Centered Gaussian Input -/

/-- Closed-form variance
$\sigma_{\mathsf{X}_\alpha}^2 =
\frac{\sigma_{\mathsf{X}}^2 (\alpha^2 \mathrm{snr}\,\sigma_{\mathsf{X}}^2 + 1)}
{1 + \alpha\,\mathrm{snr}\,\sigma_{\mathsf{X}}^2}$
of the Sibson tilted input distribution $P_{\mathsf{X}_\alpha}$ when
$\mathsf{X} \sim \mathcal{N}(0, \sigma_{\mathsf{X}}^2)$. -/
def gaussianTiltedInputVar (α σSq snr : ℝ) : ℝ :=
  σSq * (α ^ 2 * snr * σSq + 1) / (1 + α * snr * σSq)

theorem gaussianTiltedInputVar_def (α σSq snr : ℝ) :
    gaussianTiltedInputVar α σSq snr =
      σSq * (α ^ 2 * snr * σSq + 1) / (1 + α * snr * σSq) := by
  rfl

private lemma awgnOutputPDF_gaussianReal (σSq : ℝ) (hσ : 0 ≤ σSq) {snr : ℝ} (hsnr : 0 < snr)
    (y : ℝ) :
    awgnOutputPDF (gaussianReal 0 (Real.toNNReal σSq)) snr y =
      gaussianPDFReal 0 (Real.toNNReal (σSq + snr⁻¹)) y := by
  have hinv : 0 < snr⁻¹ := inv_pos.mpr hsnr
  have hsum_pos : 0 < σSq + snr⁻¹ := add_pos_of_nonneg_of_pos hσ hinv
  have hnn : Real.toNNReal σSq + Real.toNNReal snr⁻¹ = Real.toNNReal (σSq + snr⁻¹) := by
    ext
    simp [hσ, hinv.le]
  have hconv : (gaussianReal 0 (Real.toNNReal σSq) ∗ gaussianReal 0 (Real.toNNReal snr⁻¹)) =
      volume.withDensity
        (fun z ↦ ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal (σSq + snr⁻¹)) z)) := by
    rw [gaussianReal_conv_gaussianReal, zero_add, hnn,
      gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.mpr hsum_pos).ne']
    rfl
  have hwd :
      volume.withDensity
        (fun z ↦ ENNReal.ofReal (awgnOutputPDF (gaussianReal 0 (Real.toNNReal σSq)) snr z)) =
      volume.withDensity
        (fun z ↦ ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal (σSq + snr⁻¹)) z)) := by
    rw [← hconv]
    simp_rw [awgnOutputPDF_def]
    rw [← conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF hinv]
  have hm1 : AEMeasurable
      (fun z ↦ ENNReal.ofReal (awgnOutputPDF (gaussianReal 0 (Real.toNNReal σSq)) snr z))
      volume := by
    simp_rw [awgnOutputPDF_def]
    exact (ENNReal.measurable_ofReal.comp ((continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_gaussianSmoothedPDF _ hinv t).continuousAt).measurable)).aemeasurable
  have hm2 : AEMeasurable
      (fun z ↦ ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal (σSq + snr⁻¹)) z))
      volume := by
    have heq : (fun z ↦ ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal (σSq + snr⁻¹)) z)) =
        fun z ↦ ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (σSq + snr⁻¹)))⁻¹ *
          Real.exp (-(z - 0) ^ 2 / (2 * (σSq + snr⁻¹)))) := by
      ext z
      rw [gaussianPDFReal_toNNReal_of_pos hsum_pos 0 z]
    rw [heq]
    fun_prop
  have hae := (MeasureTheory.withDensity_eq_iff_of_sigmaFinite hm1 hm2).mp hwd
  have hc1 : Continuous (awgnOutputPDF (gaussianReal 0 (Real.toNNReal σSq)) snr) :=
    continuous_iff_continuousAt.mpr fun t ↦ by
      have hfun : awgnOutputPDF (gaussianReal 0 (Real.toNNReal σSq)) snr =
          gaussianSmoothedPDF (gaussianReal 0 (Real.toNNReal σSq)) snr⁻¹ := by
        ext u; exact awgnOutputPDF_def _ _ u
      rw [hfun]
      exact (hasDerivAt_gaussianSmoothedPDF _ hinv t).continuousAt
  have hc2 : Continuous (gaussianPDFReal 0 (Real.toNNReal (σSq + snr⁻¹))) := by
    have heq : gaussianPDFReal 0 (Real.toNNReal (σSq + snr⁻¹)) =
        fun z ↦ (Real.sqrt (2 * Real.pi * (σSq + snr⁻¹)))⁻¹ *
          Real.exp (-(z - 0) ^ 2 / (2 * (σSq + snr⁻¹))) := by
      ext z; exact gaussianPDFReal_toNNReal_of_pos hsum_pos 0 z
    rw [heq]
    fun_prop
  have hae_real : awgnOutputPDF (gaussianReal 0 (Real.toNNReal σSq)) snr =ᵐ[volume]
      gaussianPDFReal 0 (Real.toNNReal (σSq + snr⁻¹)) := by
    filter_upwards [hae] with z hz
    have h1 := congrArg ENNReal.toReal hz
    rwa [awgnOutputPDF_def, ENNReal.toReal_ofReal (gaussianSmoothedPDF_pos _ hinv z).le,
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), ← awgnOutputPDF_def] at h1
  by_contra hne
  exact IsOpen.measure_ne_zero volume (isOpen_ne_fun hc1 hc2) ⟨y, hne⟩ (ae_iff.mp hae_real)

private lemma gaussianPDFReal_rpow_zero_mean {v α : ℝ} (hv : 0 < v) (hα : 0 < α) (y : ℝ) :
    gaussianPDFReal 0 (Real.toNNReal v) y ^ α =
      (2 * Real.pi * v) ^ (-(α - 1) / 2) * α ^ (-(1 / 2 : ℝ)) *
        gaussianPDFReal 0 (Real.toNNReal (v / α)) y := by
  have hvα : 0 < v / α := div_pos hv hα
  have h2piv : 0 < 2 * Real.pi * v := by positivity
  rw [gaussianPDFReal_toNNReal_of_pos hv, gaussianPDFReal_toNNReal_of_pos hvα,
    Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
  have hexp : -(y - 0) ^ 2 / (2 * v) * α = -(y - 0) ^ 2 / (2 * (v / α)) := by
    field_simp [hv.ne', hα.ne']
  rw [hexp, ← mul_assoc]
  congr 1
  have hc1 : (Real.sqrt (2 * Real.pi * v))⁻¹ = (2 * Real.pi * v) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2piv.le]
  have hc2 : (Real.sqrt (2 * Real.pi * (v / α)))⁻¹ =
      (2 * Real.pi * v) ^ (-(1 / 2 : ℝ)) * α ^ (1 / 2 : ℝ) := by
    rw [show 2 * Real.pi * (v / α) = (2 * Real.pi * v) * α⁻¹ by ring,
      Real.sqrt_mul h2piv.le α⁻¹, mul_inv, hc1,
      Real.sqrt_inv, inv_inv, Real.sqrt_eq_rpow]
  rw [hc1, hc2, ← Real.rpow_mul h2piv.le]
  have hp1 : (2 * Real.pi * v) ^ (-(1 / 2 : ℝ) * α) =
      (2 * Real.pi * v) ^ (-(α - 1) / 2) * (2 * Real.pi * v) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add h2piv]
    congr 1; ring
  have hp2 : α ^ (-(1 / 2 : ℝ)) * α ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hα]; norm_num
  calc (2 * Real.pi * v) ^ (-(1 / 2 : ℝ) * α)
      = (2 * Real.pi * v) ^ (-(α - 1) / 2) * (2 * Real.pi * v) ^ (-(1 / 2 : ℝ)) *
          (α ^ (-(1 / 2 : ℝ)) * α ^ (1 / 2 : ℝ)) := by
        rw [hp1, hp2, mul_one]
    _ = (2 * Real.pi * v) ^ (-(α - 1) / 2) * α ^ (-(1 / 2 : ℝ)) *
          ((2 * Real.pi * v) ^ (-(1 / 2 : ℝ)) * α ^ (1 / 2 : ℝ)) := by
        ring

/-- For every centered Gaussian input `gaussianReal 0 (Real.toNNReal σSq)` (`0 ≤ σSq`) and `0 < α`,
`0 < snr`, `HasTiltedOutputPDF α (gaussianReal 0 (Real.toNNReal σSq)) snr` holds unconditionally. -/
theorem hasTiltedOutputPDF_gaussianReal {α σSq snr : ℝ} (hα : 0 < α) (hσ : 0 ≤ σSq)
    (hsnr : 0 < snr) :
    HasTiltedOutputPDF α (gaussianReal 0 (Real.toNNReal σSq)) snr := by
  have hαsnr : 0 < α * snr := mul_pos hα hsnr
  have hv_pos : 0 < σSq + (α * snr)⁻¹ := add_pos_of_nonneg_of_pos hσ (inv_pos.mpr hαsnr)
  have h1α : 0 < 1 / α := one_div_pos.mpr hα
  let P := gaussianReal 0 (Real.toNNReal σSq)
  rw [hasTiltedOutputPDF_iff_integrable P hαsnr]
  have hrew : (fun t ↦ awgnOutputPDF P (α * snr) t ^ (1 / α)) =
      fun t ↦ ((2 * Real.pi * (σSq + (α * snr)⁻¹)) ^ (-(1 / α - 1) / 2) *
        (1 / α) ^ (-(1 / 2 : ℝ))) *
        gaussianPDFReal 0 (Real.toNNReal ((σSq + (α * snr)⁻¹) / (1 / α))) t := by
    ext t
    rw [awgnOutputPDF_gaussianReal σSq hσ hαsnr t,
      gaussianPDFReal_rpow_zero_mean hv_pos h1α t]
  rw [hrew]
  exact (integrable_gaussianPDFReal 0 _).const_mul _

/-- For centered Gaussian input `gaussianReal 0 (Real.toNNReal σSq)` (`0 ≤ σSq`) and `0 < α`,
`0 < snr`, the Sibson tilted output law is
`gaussianReal 0 (Real.toNNReal (α * (σSq + (α * snr)⁻¹)))`. -/
theorem tiltedOutputMeasure_gaussianReal {α σSq snr : ℝ} (hα : 0 < α) (hσ : 0 ≤ σSq)
    (hsnr : 0 < snr) :
    tiltedOutputMeasure α (gaussianReal 0 (Real.toNNReal σSq)) snr =
      gaussianReal 0 (Real.toNNReal (α * (σSq + (α * snr)⁻¹))) := by
  have hαsnr : 0 < α * snr := mul_pos hα hsnr
  have hv_pos : 0 < σSq + (α * snr)⁻¹ := add_pos_of_nonneg_of_pos hσ (inv_pos.mpr hαsnr)
  have h1α : 0 < 1 / α := one_div_pos.mpr hα
  have hv2_pos : 0 < α * (σSq + (α * snr)⁻¹) := mul_pos hα hv_pos
  have hv2_eq : (σSq + (α * snr)⁻¹) / (1 / α) = α * (σSq + (α * snr)⁻¹) := by
    field_simp [hα.ne']
  let P := gaussianReal 0 (Real.toNNReal σSq)
  let c : ℝ := (2 * Real.pi * (σSq + (α * snr)⁻¹)) ^ (-(1 / α - 1) / 2) *
    (1 / α) ^ (-(1 / 2 : ℝ))
  have hc_pos : 0 < c := by positivity
  have hrew : (fun t ↦ awgnOutputPDF P (α * snr) t ^ (1 / α)) =
      fun t ↦ c * gaussianPDFReal 0 (Real.toNNReal (α * (σSq + (α * snr)⁻¹))) t := by
    ext t
    rw [awgnOutputPDF_gaussianReal σSq hσ hαsnr t,
      gaussianPDFReal_rpow_zero_mean hv_pos h1α t, hv2_eq]
  have hpart : tiltedOutputPartition α P snr = c := by
    rw [tiltedOutputPartition_def, hrew, integral_const_mul,
      integral_gaussianPDFReal_eq_one 0 (Real.toNNReal_pos.mpr hv2_pos).ne', mul_one]
  rw [tiltedOutputMeasure_def, gaussianReal_of_var_ne_zero 0 (Real.toNNReal_pos.mpr hv2_pos).ne']
  congr 1
  ext y
  have hfun : awgnOutputPDF P (α * snr) y ^ (1 / α) =
      c * gaussianPDFReal 0 (Real.toNNReal (α * (σSq + (α * snr)⁻¹))) y := congrFun hrew y
  rw [tiltedOutputPDF_def, hfun, hpart, mul_div_cancel_left₀ _ hc_pos.ne']
  rfl

/-- For centered Gaussian input `gaussianReal 0 (Real.toNNReal σSq)` (`0 ≤ σSq`) and `0 < α`,
`0 < snr`, the Sibson tilted input marginal is
`gaussianReal 0 (Real.toNNReal (gaussianTiltedInputVar α σSq snr))`. -/
theorem tiltedInputMeasure_gaussianReal {α σSq snr : ℝ} (hα : 0 < α) (hσ : 0 ≤ σSq)
    (hsnr : 0 < snr) :
    tiltedInputMeasure α (gaussianReal 0 (Real.toNNReal σSq)) snr =
      gaussianReal 0 (Real.toNNReal (gaussianTiltedInputVar α σSq snr)) := by
  have hαsnr : 0 < α * snr := mul_pos hα hsnr
  let v : ℝ≥0 := Real.toNNReal σSq
  have hv_coe : (v : ℝ) = σSq := Real.coe_toNNReal σSq hσ
  have hden_pos : 0 < 1 + (v : ℝ) * (α * snr) := by positivity
  have h_eq_var : 0 < 1 + α * snr * σSq := by positivity
  rw [tiltedInputMeasure_def, tiltedJointMeasure_def,
    Measure.map_map measurable_fst measurable_swap,
    show Prod.fst ∘ Prod.swap = (Prod.snd : ℝ × ℝ → ℝ) by rfl]
  change (tiltedOutputMeasure α (gaussianReal 0 v) snr ⊗ₘ
      awgnPosteriorKernel (gaussianReal 0 v) (α * snr)).snd = _
  rw [Measure.snd_compProd, tiltedOutputMeasure_gaussianReal hα hσ hsnr]
  let a : ℝ := v * (α * snr) / (1 + v * (α * snr))
  let w : ℝ≥0 := v / (1 + v * (α * snr)).toNNReal
  let u : ℝ≥0 := Real.toNNReal (α * (σSq + (α * snr)⁻¹))
  have hpost : ∀ y : ℝ,
      awgnPosteriorKernel (gaussianReal 0 v) (α * snr) y = gaussianReal (a * y) w := fun y ↦ by
    rw [awgnPosteriorKernel_of_pos _ hαsnr, tiltedPosterior_gaussianReal v hden_pos]
    congr 1
    dsimp [a]; ring
  have hbind_eq :
      (awgnPosteriorKernel (gaussianReal 0 v) (α * snr)) ∘ₘ gaussianReal 0 u =
        (gaussianReal 0 u).map (fun y ↦ a * y) ∗ gaussianReal 0 w := by
    refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
    have hm_conv : Measurable fun x : ℝ ↦ ∫⁻ z, φ (x + z) ∂gaussianReal 0 w :=
      (hφ.comp measurable_add).lintegral_prod_right'
    rw [Measure.lintegral_bind
        (awgnPosteriorKernel (gaussianReal 0 v) (α * snr)).measurable.aemeasurable hφ.aemeasurable,
      Measure.lintegral_conv hφ, lintegral_map hm_conv (measurable_const_mul a)]
    refine lintegral_congr fun y ↦ ?_
    rw [hpost y,
      show gaussianReal (a * y) w = (gaussianReal 0 w).map (a * y + ·) by
        rw [gaussianReal_map_const_add, zero_add],
      lintegral_map hφ (measurable_const_add _)]
  rw [hbind_eq, gaussianReal_map_const_mul a, mul_zero, gaussianReal_conv_gaussianReal, zero_add]
  congr 1
  ext
  have hu_pos : 0 ≤ α * (σSq + (α * snr)⁻¹) := by positivity
  have hvar_pos : 0 ≤ gaussianTiltedInputVar α σSq snr := by
    rw [gaussianTiltedInputVar_def]
    positivity
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_div, w, u, a]
  rw [Real.coe_toNNReal _ hu_pos, Real.coe_toNNReal _ hden_pos.le,
    Real.coe_toNNReal _ hvar_pos, hv_coe, gaussianTiltedInputVar_def]
  field_simp [hα.ne', hsnr.ne', h_eq_var.ne', hden_pos.ne']
  ring

/-- For `α > 0`, `σSq > 0`, and `snr > 0`, the tilted input variance equals `σSq` if and only if
`α = 1`. -/
theorem gaussianTiltedInputVar_eq_self_iff {α σSq snr : ℝ} (hα : 0 < α) (hσ : 0 < σSq)
    (hsnr : 0 < snr) :
    gaussianTiltedInputVar α σSq snr = σSq ↔ α = 1 := by
  have hden : 0 < 1 + α * snr * σSq := by positivity
  rw [gaussianTiltedInputVar_def, div_eq_iff hden.ne']
  constructor
  · intro h
    have hdiff : σSq ^ 2 * snr * α * (α - 1) = 0 := by linarith
    have hpos : σSq ^ 2 * snr * α ≠ 0 := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hpos)
  · rintro rfl
    ring

/-- For `α > 0`, `σSq > 0`, and `snr ≥ 0`, `gaussianTiltedInputVar α σSq snr = σSq` holds if and
only if `α = 1` or `snr = 0`. -/
theorem gaussianTiltedInputVar_eq_self_iff_of_nonneg {α σSq snr : ℝ} (hα : 0 < α) (hσ : 0 < σSq)
    (hsnr : 0 ≤ snr) :
    gaussianTiltedInputVar α σSq snr = σSq ↔ α = 1 ∨ snr = 0 := by
  rcases eq_or_lt_of_le hsnr with rfl | hpos
  · simp [gaussianTiltedInputVar_def]
  · simp [gaussianTiltedInputVar_eq_self_iff hα hσ hpos, hpos.ne']

/-- As `snr → 0⁺`, the tilted input variance `gaussianTiltedInputVar α σSq snr` converges to
`σSq`. -/
theorem tendsto_gaussianTiltedInputVar_nhdsGT_zero (α σSq : ℝ) :
    Tendsto (gaussianTiltedInputVar α σSq) (𝓝[>] 0) (𝓝 σSq) := by
  have hc : ContinuousAt (gaussianTiltedInputVar α σSq) 0 := by
    change ContinuousAt (fun s ↦ σSq * (α ^ 2 * s * σSq + 1) / (1 + α * s * σSq)) 0
    exact (continuousAt_const.mul (((continuousAt_const.mul continuousAt_id).mul
      continuousAt_const).add continuousAt_const)).div
      (continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul continuousAt_const))
      (by norm_num)
  simpa [gaussianTiltedInputVar_def] using hc.tendsto.mono_left nhdsWithin_le_nhds

/-! ### Exact $\alpha$-Mutual Information for Centered Gaussian Input -/

/-- Exact $\alpha$-mutual information for centered Gaussian input
$\mathsf{X} \sim \mathcal{N}(0, \sigma_{\mathsf{X}}^2)$ and all $\alpha > 0$ (including
$\alpha = 1$), $\sigma_{\mathsf{X}}^2 \ge 0$, $\mathrm{snr} > 0$:
$I_\alpha(\mathsf{X}; \mathrm{snr}) = \frac{1}{2}\log(1 + \alpha\,\mathrm{snr}\,
\sigma_{\mathsf{X}}^2)$. -/
theorem awgnAlphaMI_gaussianReal {α σSq snr : ℝ} (hα0 : 0 < α) (hσ : 0 ≤ σSq) (hsnr : 0 < snr) :
    awgnAlphaMI α (gaussianReal 0 (Real.toNNReal σSq)) snr =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + α * snr * σSq)) := by
  let P := gaussianReal 0 (Real.toNNReal σSq)
  by_cases hα1 : α = 1
  · subst hα1
    rw [one_mul, awgnAlphaMI_def, ENNReal.ofReal_one, sibsonMutualInfo_one_eq_klDiv]
    have hinv : 0 < snr⁻¹ := inv_pos.mpr hsnr
    have hsum_pos : 0 < σSq + snr⁻¹ := add_pos_of_nonneg_of_pos hσ hinv
    have hcomp : awgnKernel snr ∘ₘ P = gaussianReal 0 (Real.toNNReal (σSq + snr⁻¹)) := by
      rw [awgnKernel_comp_eq_conv P hsnr, gaussianReal_conv_gaussianReal, zero_add]
      congr 1; ext
      simp [hσ, hinv.le]
    have hkl : klDiv (P ⊗ₘ awgnKernel snr) (P.prod (awgnKernel snr ∘ₘ P)) =
        ∫⁻ x, klDiv (awgnKernel snr x) (gaussianReal 0 (Real.toNNReal (σSq + snr⁻¹))) ∂P := by
      rw [← hcomp]
      have hprod : P.prod (awgnKernel snr ∘ₘ P) = P ⊗ₘ Kernel.const ℝ (awgnKernel snr ∘ₘ P) :=
        Measure.compProd_const.symm
      rw [hprod, TauCeti.klDiv_compProd_right]
      rfl
    rw [hkl]
    have hv1 : Real.toNNReal snr⁻¹ ≠ 0 := (Real.toNNReal_pos.mpr hinv).ne'
    have hv2 : Real.toNNReal (σSq + snr⁻¹) ≠ 0 := (Real.toNNReal_pos.mpr hsum_pos).ne'
    have hpt : ∀ x : ℝ,
        klDiv (awgnKernel snr x) (gaussianReal 0 (Real.toNNReal (σSq + snr⁻¹))) =
          ENNReal.ofReal (2⁻¹ * (Real.log ((σSq + snr⁻¹) / snr⁻¹) +
            (snr⁻¹ + x ^ 2) / (σSq + snr⁻¹) - 1)) := fun x ↦ by
      rw [awgnKernel_of_pos hsnr, klDiv_gaussianReal x 0 hv1 hv2,
        Real.coe_toNNReal _ hinv.le, Real.coe_toNNReal _ hsum_pos.le, sub_zero]
    simp_rw [hpt]
    have hm2 : MemLp id 2 P := memLp_id_gaussianReal 2
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) P := by
      simpa using integrable_sub_sq_of_memLp_two hm2 0
    have hint : Integrable (fun x : ℝ ↦
        2⁻¹ * (Real.log ((σSq + snr⁻¹) / snr⁻¹) + (snr⁻¹ + x ^ 2) / (σSq + snr⁻¹) - 1)) P :=
      (((integrable_const _).add ((integrable_const _).add hsq |>.div_const _)).sub
        (integrable_const _)).const_mul _
    have hnn_pt : ∀ x : ℝ,
        0 ≤ 2⁻¹ * (Real.log ((σSq + snr⁻¹) / snr⁻¹) + (snr⁻¹ + x ^ 2) / (σSq + snr⁻¹) - 1) := by
      intro x
      have hnn := ENNReal.toReal_nonneg (a := klDiv (gaussianReal x (Real.toNNReal snr⁻¹))
        (gaussianReal 0 (Real.toNNReal (σSq + snr⁻¹))))
      rwa [toReal_klDiv_gaussianReal x 0 hv1 hv2, Real.coe_toNNReal _ hinv.le,
        Real.coe_toNNReal _ hsum_pos.le, sub_zero] at hnn
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn_pt)]
    congr 1
    have hsq_int : ∫ x : ℝ, x ^ 2 ∂P = σSq := by
      have h1 : ∫ x : ℝ, x ^ 2 ∂P = ((Real.toNNReal σSq : ℝ≥0) : ℝ) := by
        simpa using TauCeti.Probability.integral_sq_gaussianReal 0 (Real.toNNReal σSq)
      rwa [Real.coe_toNNReal _ hσ] at h1
    have hlin : (fun a : ℝ ↦
        Real.log ((σSq + snr⁻¹) / snr⁻¹) + (snr⁻¹ + a ^ 2) / (σSq + snr⁻¹) - 1) =
        fun a ↦ (Real.log ((σSq + snr⁻¹) / snr⁻¹) + snr⁻¹ / (σSq + snr⁻¹) - 1) +
          (σSq + snr⁻¹)⁻¹ * a ^ 2 := by
      ext a; ring
    rw [integral_const_mul, hlin, integral_add (integrable_const _) (hsq.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hsq_int,
      show (σSq + snr⁻¹) / snr⁻¹ = 1 + snr * σSq by field_simp [hsnr.ne']; ring]
    field_simp [hsum_pos.ne']
    ring
  · have hαsnr : 0 < α * snr := mul_pos hα0 hsnr
    have hv_pos : 0 < σSq + (α * snr)⁻¹ := add_pos_of_nonneg_of_pos hσ (inv_pos.mpr hαsnr)
    have h1α : 0 < 1 / α := one_div_pos.mpr hα0
    have hv2_pos : 0 < α * (σSq + (α * snr)⁻¹) := mul_pos hα0 hv_pos
    have hv2_eq : (σSq + (α * snr)⁻¹) / (1 / α) = α * (σSq + (α * snr)⁻¹) := by
      field_simp [hα0.ne']
    let c : ℝ := (2 * Real.pi * (σSq + (α * snr)⁻¹)) ^ (-(1 / α - 1) / 2) *
      (1 / α) ^ (-(1 / 2 : ℝ))
    have hrew : (fun t ↦ awgnOutputPDF P (α * snr) t ^ (1 / α)) =
        fun t ↦ c * gaussianPDFReal 0 (Real.toNNReal (α * (σSq + (α * snr)⁻¹))) t := by
      ext t
      rw [awgnOutputPDF_gaussianReal σSq hσ hαsnr t,
        gaussianPDFReal_rpow_zero_mean hv_pos h1α t, hv2_eq]
    have hpart : tiltedOutputPartition α P snr = c := by
      rw [tiltedOutputPartition_def, hrew, integral_const_mul,
        integral_gaussianPDFReal_eq_one 0 (Real.toNNReal_pos.mpr hv2_pos).ne', mul_one]
    rw [awgnAlphaMI_eq_ofReal_second P hα0 hα1 hsnr (hasTiltedOutputPDF_gaussianReal hα0 hσ hsnr),
      hpart, awgnDelta_def]
    congr 1
    dsimp [c]
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity), Real.log_rpow h1α,
      Real.log_mul h2pi.ne' hv_pos.ne', one_div, Real.log_inv]
    have hlog_sum : Real.log (σSq + (α * snr)⁻¹) =
        Real.log (1 + α * snr * σSq) - Real.log α - Real.log snr := by
      have heq : σSq + (α * snr)⁻¹ = (1 + α * snr * σSq) * (α * snr)⁻¹ := by
        field_simp [hα0.ne', hsnr.ne']; ring
      rw [heq, Real.log_mul (by positivity) (inv_pos.mpr hαsnr).ne',
        Real.log_inv, Real.log_mul hα0.ne' hsnr.ne']
      ring
    rw [hlog_sum]
    field_simp [hα0.ne', sub_ne_zero.mpr hα1]
    ring

/-- For standard normal input $\mathsf{X} \sim \mathcal{N}(0, 1)$, every $\alpha > 0$ (including
$\alpha = 1$), and every $\mathrm{snr} > 0$,
$I_\alpha(\mathsf{X}; \mathrm{snr}) = \frac{1}{2}\log(1 + \alpha\,\mathrm{snr})$. -/
theorem awgnAlphaMI_gaussianReal_std {α snr : ℝ} (hα0 : 0 < α) (hsnr : 0 < snr) :
    awgnAlphaMI α (gaussianReal 0 1) snr = ENNReal.ofReal (2⁻¹ * Real.log (1 + α * snr)) := by
  simpa using awgnAlphaMI_gaussianReal hα0 zero_le_one hsnr

/-! ### Equiprobable Binary ($\pm 1$) Input -/

private lemma awgnOutputPDF_rademacherMeasure {s : ℝ} (hs : 0 < s) (y : ℝ) :
    awgnOutputPDF rademacherMeasure s y =
      Real.sqrt s * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s * (y ^ 2 + 1) / 2) *
        Real.cosh (s * y) := by
  rw [awgnOutputPDF_eq_sqrt_mul_integral rademacherMeasure hs y,
    TauCeti.Probability.integral_rademacherMeasure,
    TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one,
    Real.cosh_eq, smul_eq_mul, smul_eq_mul]
  have he1 : -((Real.sqrt s * (y - (-1))) ^ 2 / 2) = -s * (y ^ 2 + 1) / 2 + (-(s * y)) := by
    rw [mul_pow, Real.sq_sqrt hs.le]; ring
  have he2 : -((Real.sqrt s * (y - 1)) ^ 2 / 2) = -s * (y ^ 2 + 1) / 2 + s * y := by
    rw [mul_pow, Real.sq_sqrt hs.le]; ring
  rw [he1, he2, Real.exp_add, Real.exp_add]
  ring

private lemma gaussianPDFReal_std_rademacher_cosh {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr)
    (y : ℝ) :
    Real.sqrt snr *
        (2⁻¹ * gaussianPDFReal 0 1 (Real.sqrt snr * (y + 1)) ^ α +
          2⁻¹ * gaussianPDFReal 0 1 (Real.sqrt snr * (y - 1)) ^ α) ^ (1 / α) =
      Real.sqrt snr * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-snr * (y ^ 2 + 1) / 2) *
        Real.cosh (α * snr * y) ^ (1 / α)) := by
  congr 1
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
  have h2pi_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  rw [Real.mul_rpow h2pi_pos.le (Real.exp_nonneg _),
    Real.mul_rpow h2pi_pos.le (Real.exp_nonneg _), ← Real.exp_mul, ← Real.exp_mul]
  have he1 : -((Real.sqrt snr * (y + 1)) ^ 2 / 2) * α =
      -α * snr * (y ^ 2 + 1) / 2 + (-(α * snr * y)) := by
    rw [mul_pow, Real.sq_sqrt hsnr.le]; ring
  have he2 : -((Real.sqrt snr * (y - 1)) ^ 2 / 2) * α =
      -α * snr * (y ^ 2 + 1) / 2 + α * snr * y := by
    rw [mul_pow, Real.sq_sqrt hsnr.le]; ring
  have hsum :
      2⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ ^ α *
          Real.exp (-((Real.sqrt snr * (y + 1)) ^ 2 / 2) * α)) +
        2⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ ^ α *
          Real.exp (-((Real.sqrt snr * (y - 1)) ^ 2 / 2) * α)) =
        ((Real.sqrt (2 * Real.pi))⁻¹ ^ α * Real.exp (-α * snr * (y ^ 2 + 1) / 2)) *
          Real.cosh (α * snr * y) := by
    rw [he1, he2, Real.exp_add, Real.exp_add, Real.cosh_eq]
    ring
  rw [hsum, Real.mul_rpow (by positivity) (Real.cosh_pos _).le,
    Real.mul_rpow (by positivity) (Real.exp_nonneg _),
    ← Real.rpow_mul h2pi_pos.le, mul_one_div_cancel hα.ne', Real.rpow_one,
    ← Real.exp_mul]
  congr 2
  field_simp [hα.ne']

private lemma awgnOutputPDF_rademacherMeasure_rpow {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr)
    (y : ℝ) :
    awgnOutputPDF rademacherMeasure (α * snr) y ^ (1 / α) =
      (α * snr) ^ (1 / (2 * α)) * (2 * Real.pi) ^ (-1 / (2 * α)) *
        Real.exp (-snr * (y ^ 2 + 1) / 2) * Real.cosh (α * snr * y) ^ (1 / α) := by
  have hαsnr : 0 < α * snr := mul_pos hα hsnr
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [awgnOutputPDF_rademacherMeasure hαsnr y,
    Real.mul_rpow (by positivity) (Real.cosh_pos _).le,
    Real.mul_rpow (by positivity) (Real.exp_nonneg _),
    Real.mul_rpow (by positivity) (by positivity),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hαsnr.le,
    Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi.le, ← Real.rpow_mul h2pi.le,
    ← Real.exp_mul]
  congr 2
  · congr 1
    · congr 1; ring
    · congr 1; ring
  · field_simp [hα.ne']

/-- For every $\alpha > 0$ and $c \in \mathbb{R}$, $z \mapsto \cosh(c z)^{1/\alpha}$ is integrable
under the standard normal distribution `gaussianReal 0 1`. -/
theorem integrable_cosh_rpow_gaussianReal_std {α : ℝ} (hα : 0 < α) (c : ℝ) :
    Integrable (fun z : ℝ ↦ Real.cosh (c * z) ^ (1 / α)) (gaussianReal 0 1) := by
  have hdom : Integrable (fun z : ℝ ↦ Real.exp ((|c| / α) * |z|)) (gaussianReal 0 1) :=
    (hasSubgaussianMGF_id_gaussianReal 1).integrable_exp_mul_abs (|c| / α)
  have hcont : Continuous fun z : ℝ ↦ Real.cosh (c * z) ^ (1 / α) := by
    refine Continuous.rpow_const (Real.continuous_cosh.comp (continuous_const.mul continuous_id)) ?_
    intro z; exact Or.inl (Real.cosh_pos _).ne'
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (Real.cosh_pos _) _).le]
  have hcosh_le : Real.cosh (c * z) ≤ Real.exp |c * z| := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (c * z) ≤ Real.exp |c * z| := Real.exp_le_exp.mpr (le_abs_self _)
    have h2 : Real.exp (-(c * z)) ≤ Real.exp |c * z| := Real.exp_le_exp.mpr (neg_le_abs _)
    linarith
  calc Real.cosh (c * z) ^ (1 / α)
      ≤ (Real.exp |c * z|) ^ (1 / α) :=
        Real.rpow_le_rpow (Real.cosh_pos _).le hcosh_le (one_div_nonneg.mpr hα.le)
    _ = Real.exp ((|c| / α) * |z|) := by
        rw [← Real.exp_mul, abs_mul]
        congr 1; ring

private lemma integrable_cosh_kernel_std {α snr : ℝ} (hα : 0 < α) :
    Integrable (fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) *
      Real.cosh (α * Real.sqrt snr * z) ^ (1 / α)) volume := by
  have hint := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero).mp (integrable_cosh_rpow_gaussianReal_std hα (α * Real.sqrt snr))
  refine hint.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, smul_eq_mul, mul_assoc]

private lemma integrable_cosh_kernel_scaled {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) :
    Integrable (fun y : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-snr * (y ^ 2 + 1) / 2) *
      Real.cosh (α * snr * y) ^ (1 / α)) volume := by
  have hsq_ne : Real.sqrt snr ≠ 0 := (Real.sqrt_pos.mpr hsnr).ne'
  have hcomp := ((integrable_cosh_kernel_std (snr := snr) hα).comp_mul_left' hsq_ne).const_mul
    (Real.exp (-snr / 2))
  refine hcomp.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  have he : -snr / 2 + -((Real.sqrt snr * y) ^ 2 / 2) = -snr * (y ^ 2 + 1) / 2 := by
    rw [mul_pow, Real.sq_sqrt hsnr.le]; ring
  have hc : α * Real.sqrt snr * (Real.sqrt snr * y) = α * snr * y := by
    calc α * Real.sqrt snr * (Real.sqrt snr * y)
        = α * (Real.sqrt snr * Real.sqrt snr) * y := by ring
      _ = α * snr * y := by rw [Real.mul_self_sqrt hsnr.le]
  calc Real.exp (-snr / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((Real.sqrt snr * y) ^ 2 / 2)) *
          Real.cosh (α * Real.sqrt snr * (Real.sqrt snr * y)) ^ (1 / α))
      = (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-snr / 2) * Real.exp (-((Real.sqrt snr * y) ^ 2 / 2))) *
          Real.cosh (α * snr * y) ^ (1 / α) := by rw [hc]; ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-snr * (y ^ 2 + 1) / 2) *
          Real.cosh (α * snr * y) ^ (1 / α) := by rw [← Real.exp_add, he]

/-- For every $\alpha > 0$ and $\mathrm{snr} > 0$, `HasTiltedOutputPDF α rademacherMeasure snr`
holds unconditionally. -/
theorem hasTiltedOutputPDF_rademacherMeasure {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) :
    HasTiltedOutputPDF α rademacherMeasure snr := by
  have hαsnr : 0 < α * snr := mul_pos hα hsnr
  rw [hasTiltedOutputPDF_iff_integrable rademacherMeasure hαsnr]
  have hrew : (fun y : ℝ ↦ awgnOutputPDF rademacherMeasure (α * snr) y ^ (1 / α)) =
      fun y ↦ ((α * snr) ^ (1 / (2 * α)) * (2 * Real.pi) ^ (-1 / (2 * α)) *
          Real.sqrt (2 * Real.pi)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-snr * (y ^ 2 + 1) / 2) *
          Real.cosh (α * snr * y) ^ (1 / α)) := by
    ext y
    rw [awgnOutputPDF_rademacherMeasure_rpow hα hsnr y]
    have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hsq]
  rw [hrew]
  exact (integrable_cosh_kernel_scaled hα hsnr).const_mul _

private lemma integral_cosh_kernel_scaled_eq_std {α snr : ℝ} (hsnr : 0 < snr) :
    Real.sqrt snr * ∫ y : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-snr * (y ^ 2 + 1) / 2) *
        Real.cosh (α * snr * y) ^ (1 / α) =
      Real.exp (-snr / 2) * ∫ z : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
        Real.cosh (α * Real.sqrt snr * z) ^ (1 / α) := by
  have hsq_pos : 0 < Real.sqrt snr := Real.sqrt_pos.mpr hsnr
  let f : ℝ → ℝ := fun z ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
    Real.cosh (α * Real.sqrt snr * z) ^ (1 / α)
  have hrew : (fun y : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-snr * (y ^ 2 + 1) / 2) *
        Real.cosh (α * snr * y) ^ (1 / α)) =
      fun y ↦ Real.exp (-snr / 2) * f (Real.sqrt snr * y) := by
    ext y
    dsimp only [f]
    have he : -snr / 2 + -(Real.sqrt snr * y) ^ 2 / 2 = -snr * (y ^ 2 + 1) / 2 := by
      rw [mul_pow, Real.sq_sqrt hsnr.le]; ring
    have hc : α * Real.sqrt snr * (Real.sqrt snr * y) = α * snr * y := by
      calc α * Real.sqrt snr * (Real.sqrt snr * y)
          = α * (Real.sqrt snr * Real.sqrt snr) * y := by ring
        _ = α * snr * y := by rw [Real.mul_self_sqrt hsnr.le]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-snr * (y ^ 2 + 1) / 2) *
            Real.cosh (α * snr * y) ^ (1 / α)
        = (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-snr / 2) * Real.exp (-(Real.sqrt snr * y) ^ 2 / 2)) *
            Real.cosh (α * Real.sqrt snr * (Real.sqrt snr * y)) ^ (1 / α) := by
          rw [← Real.exp_add, he, hc]
      _ = Real.exp (-snr / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-(Real.sqrt snr * y) ^ 2 / 2) *
            Real.cosh (α * Real.sqrt snr * (Real.sqrt snr * y)) ^ (1 / α)) := by ring
  rw [hrew, integral_const_mul, Measure.integral_comp_mul_left f (Real.sqrt snr),
    abs_inv, abs_of_pos hsq_pos, smul_eq_mul]
  calc Real.sqrt snr * (Real.exp (-snr / 2) * ((Real.sqrt snr)⁻¹ * ∫ y : ℝ, f y))
      = Real.exp (-snr / 2) * ((Real.sqrt snr * (Real.sqrt snr)⁻¹) * ∫ y : ℝ, f y) := by ring
    _ = Real.exp (-snr / 2) * ∫ y : ℝ, f y := by rw [mul_inv_cancel₀ hsq_pos.ne', one_mul]

private lemma integral_cosh_std_eq_gaussianReal (α snr : ℝ) :
    ∫ z : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
        Real.cosh (α * Real.sqrt snr * z) ^ (1 / α) =
      ∫ z : ℝ, Real.cosh (α * Real.sqrt snr * z) ^ (1 / α) ∂gaussianReal 0 1 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z),
    TauCeti.Probability.gaussianPDFReal_zero_one, smul_eq_mul, neg_div, mul_assoc]

/-- Mixture-density integral representation of `awgnAlphaMI` for equiprobable binary input
($\alpha \in (0, 1) \cup (1, \infty)$, $\mathrm{snr} > 0$):
$I_\alpha(\mathsf{X}; \mathrm{snr}) = \frac{\alpha}{\alpha - 1}\log\left(\sqrt{\mathrm{snr}}
\int_{\mathbb{R}} \left(\frac{1}{2}\phi(\sqrt{\mathrm{snr}}(y + 1))^\alpha +
\frac{1}{2}\phi(\sqrt{\mathrm{snr}}(y - 1))^\alpha\right)^{1/\alpha}\,dy\right)$. -/
theorem awgnAlphaMI_toReal_rademacherMeasure_eq_phi_integral {α snr : ℝ} (hα0 : 0 < α)
    (hα1 : α ≠ 1) (hsnr : 0 < snr) :
    (awgnAlphaMI α rademacherMeasure snr).toReal =
      (α / (α - 1)) * Real.log (Real.sqrt snr *
        ∫ y : ℝ, (2⁻¹ * gaussianPDFReal 0 1 (Real.sqrt snr * (y + 1)) ^ α +
          2⁻¹ * gaussianPDFReal 0 1 (Real.sqrt snr * (y - 1)) ^ α) ^ (1 / α)) := by
  have hfin := hasTiltedOutputPDF_rademacherMeasure hα0 hsnr
  have hαsnr : 0 < α * snr := mul_pos hα0 hsnr
  have h2pi : 0 < 2 * Real.pi := by positivity
  let J : ℝ := ∫ y : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-snr * (y ^ 2 + 1) / 2) *
    Real.cosh (α * snr * y) ^ (1 / α)
  have hpart : tiltedOutputPartition α rademacherMeasure snr =
      (α * snr) ^ (1 / (2 * α)) * (2 * Real.pi) ^ (-1 / (2 * α)) *
        Real.sqrt (2 * Real.pi) * J := by
    rw [tiltedOutputPartition_def]
    have hrew : (fun y : ℝ ↦ awgnOutputPDF rademacherMeasure (α * snr) y ^ (1 / α)) =
        fun y ↦ ((α * snr) ^ (1 / (2 * α)) * (2 * Real.pi) ^ (-1 / (2 * α)) *
          Real.sqrt (2 * Real.pi)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-snr * (y ^ 2 + 1) / 2) *
            Real.cosh (α * snr * y) ^ (1 / α)) := by
      ext y
      rw [awgnOutputPDF_rademacherMeasure_rpow hα0 hsnr y]
      have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
      field_simp [hsq]
    rw [hrew, integral_const_mul]
  have hJ_pos : 0 < J := by
    have hp := hfin.2
    rw [hpart] at hp
    exact pos_of_mul_pos_right hp (by positivity)
  have hphi_eq : Real.sqrt snr *
      ∫ y : ℝ, (2⁻¹ * gaussianPDFReal 0 1 (Real.sqrt snr * (y + 1)) ^ α +
        2⁻¹ * gaussianPDFReal 0 1 (Real.sqrt snr * (y - 1)) ^ α) ^ (1 / α) =
      Real.sqrt snr * J := by
    rw [← integral_const_mul]
    simp_rw [gaussianPDFReal_std_rademacher_cosh hα0 hsnr]
    rw [integral_const_mul]
  rw [awgnAlphaMI_toReal_eq_second rademacherMeasure hα0 hα1 hsnr hfin, hpart, hphi_eq,
    awgnDelta_def, Real.log_mul (by positivity) hJ_pos.ne',
    Real.log_mul (Real.sqrt_pos.mpr hsnr).ne' hJ_pos.ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hαsnr, Real.log_rpow h2pi,
    Real.log_sqrt h2pi.le, Real.log_sqrt hsnr.le,
    Real.log_mul hα0.ne' hsnr.ne']
  field_simp [hα0.ne', sub_ne_zero.mpr hα1]
  ring

/-- Unscaled hyperbolic-cosine integral representation of `awgnAlphaMI` for equiprobable binary
input ($\alpha \in (0, 1) \cup (1, \infty)$, $\mathrm{snr} > 0$):
$I_\alpha(\mathsf{X}; \mathrm{snr}) = \frac{\alpha}{\alpha - 1}\log\left(\sqrt{\mathrm{snr}}
\int_{\mathbb{R}} \frac{1}{\sqrt{2\pi}} \exp\left(-\frac{\mathrm{snr}(y^2 + 1)}{2}\right)
\cosh(\alpha\,\mathrm{snr}\,y)^{1/\alpha}\,dy\right)$. -/
theorem awgnAlphaMI_toReal_rademacherMeasure_eq_cosh_integral {α snr : ℝ} (hα0 : 0 < α)
    (hα1 : α ≠ 1) (hsnr : 0 < snr) :
    (awgnAlphaMI α rademacherMeasure snr).toReal =
      (α / (α - 1)) * Real.log (Real.sqrt snr *
        ∫ y : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-snr * (y ^ 2 + 1) / 2) *
          Real.cosh (α * snr * y) ^ (1 / α)) := by
  rw [awgnAlphaMI_toReal_rademacherMeasure_eq_phi_integral hα0 hα1 hsnr, ← integral_const_mul]
  simp_rw [gaussianPDFReal_std_rademacher_cosh hα0 hsnr]
  rw [integral_const_mul]

/-- Standardized-variable integral representation of `awgnAlphaMI` for equiprobable binary input
($\alpha \in (0, 1) \cup (1, \infty)$, $\mathrm{snr} > 0$):
$I_\alpha(\mathsf{X}; \mathrm{snr}) = \frac{\alpha}{\alpha - 1}\log\left(\exp(-\mathrm{snr}/2)
\int_{\mathbb{R}} \frac{1}{\sqrt{2\pi}} \exp(-z^2 / 2)
\cosh(\alpha\sqrt{\mathrm{snr}}\,z)^{1/\alpha}\,dz\right)$. -/
theorem awgnAlphaMI_toReal_rademacherMeasure_eq_std_integral {α snr : ℝ} (hα0 : 0 < α)
    (hα1 : α ≠ 1) (hsnr : 0 < snr) :
    (awgnAlphaMI α rademacherMeasure snr).toReal =
      (α / (α - 1)) * Real.log (Real.exp (-snr / 2) *
        ∫ z : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
          Real.cosh (α * Real.sqrt snr * z) ^ (1 / α)) := by
  rw [awgnAlphaMI_toReal_rademacherMeasure_eq_cosh_integral hα0 hα1 hsnr,
    integral_cosh_kernel_scaled_eq_std hsnr]

/-- Closed-form real $\alpha$-mutual information for equiprobable binary input
`TauCeti.Probability.rademacherMeasure` ($\alpha \in (0, 1) \cup (1, \infty)$, $\mathrm{snr} > 0$):
$I_\alpha(\mathsf{X}; \mathrm{snr}) = \frac{\alpha}{\alpha - 1}\left(
\log \mathbb{E}[\cosh(\alpha\sqrt{\mathrm{snr}}\,\mathsf{Z})^{1/\alpha}] -
\frac{\mathrm{snr}}{2}\right)$ with $\mathsf{Z} \sim \mathcal{N}(0, 1)$. -/
theorem awgnAlphaMI_toReal_rademacherMeasure {α snr : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hsnr : 0 < snr) :
    (awgnAlphaMI α rademacherMeasure snr).toReal =
      (α / (α - 1)) * (Real.log (∫ z : ℝ, Real.cosh (α * Real.sqrt snr * z) ^ (1 / α)
        ∂gaussianReal 0 1) - snr / 2) := by
  have hint := integrable_cosh_rpow_gaussianReal_std hα0 (α * Real.sqrt snr)
  have hpos : 0 < ∫ z : ℝ, Real.cosh (α * Real.sqrt snr * z) ^ (1 / α) ∂gaussianReal 0 1 := by
    have hge1 : ∀ z : ℝ, 1 ≤ Real.cosh (α * Real.sqrt snr * z) ^ (1 / α) := fun z ↦ by
      have hc1 : 1 ≤ Real.cosh (α * Real.sqrt snr * z) := by
        have hsq : 0 ≤ (Real.exp (α * Real.sqrt snr * z) - 1) ^ 2 /
            (2 * Real.exp (α * Real.sqrt snr * z)) := by positivity
        have hid : Real.cosh (α * Real.sqrt snr * z) - 1 =
            (Real.exp (α * Real.sqrt snr * z) - 1) ^ 2 /
              (2 * Real.exp (α * Real.sqrt snr * z)) := by
          rw [Real.cosh_eq, Real.exp_neg]
          field_simp [(Real.exp_pos (α * Real.sqrt snr * z)).ne']
          ring
        linarith
      exact Real.one_le_rpow hc1 (one_div_nonneg.mpr hα0.le)
    have hle := integral_mono (integrable_const (1 : ℝ)) hint hge1
    rw [integral_const, probReal_univ, one_smul] at hle
    exact zero_lt_one.trans_le hle
  rw [awgnAlphaMI_toReal_rademacherMeasure_eq_std_integral hα0 hα1 hsnr,
    integral_cosh_std_eq_gaussianReal, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  ring

/-- Closed-form `ℝ≥0∞` $\alpha$-mutual information for equiprobable binary input
`TauCeti.Probability.rademacherMeasure` ($\alpha \in (0, 1) \cup (1, \infty)$,
$\mathrm{snr} > 0$). -/
theorem awgnAlphaMI_rademacherMeasure {α snr : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) :
    awgnAlphaMI α rademacherMeasure snr =
      ENNReal.ofReal ((α / (α - 1)) *
        (Real.log (∫ z : ℝ, Real.cosh (α * Real.sqrt snr * z) ^ (1 / α) ∂gaussianReal 0 1) -
          snr / 2)) := by
  have hlt := awgnAlphaMI_lt_top_of_hasTiltedOutputPDF rademacherMeasure hα0 hα1 hsnr
    (hasTiltedOutputPDF_rademacherMeasure hα0 hsnr)
  rw [← awgnAlphaMI_toReal_rademacherMeasure hα0 hα1 hsnr, ENNReal.ofReal_toReal hlt.ne]

end

end Papers.arxiv_2604_10922
