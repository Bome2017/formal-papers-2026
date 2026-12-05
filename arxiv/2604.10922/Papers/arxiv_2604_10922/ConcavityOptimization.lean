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

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2604_10922.GaussianChannelExamples

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Strict Concavity and Strict Convexity in Input Distribution (`arXiv:2604.10922v3`)

Gaussian deconvolution injectivity, strict concavity and strict convexity of the exponential
$\alpha$-mutual information functional $\zeta_\alpha(\mathsf{X}; \mathrm{snr}) =
\exp((\alpha - 1) I_\alpha(\mathsf{X}; \mathrm{snr}))$, strict concavity of $I_\alpha$ on the
finiteness domain $\mathcal{D}_\alpha = \{P_{\mathsf{X}} : I_\alpha(\mathsf{X}; \mathrm{snr}) <
\infty\}$ for $\alpha > 1$ and of the Ho–Verdú functional $h_\alpha$ for all
$\alpha \in (0, 1) \cup (1, \infty)$, and a heavy-tailed sharpness witness showing that restriction
to $\mathcal{D}_\alpha$ is necessary when $\alpha > 1$, formalizing Proposition 3
(`\label{prop:ConcConv}`, `ArXiv_Revision_v2.tex:557-565`), the subsequent Remark
(`ArXiv_Revision_v2.tex:570-574`), and the Appendix proof (`\label{app:ConcavityConvexity}`,
`ArXiv_Revision_v2.tex:1967-2013`) of Milanian, Dytso, and Cardone, *"$\alpha$-Mutual Information
for the Gaussian Noise Channel"* (`arXiv:2604.10922v3`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_10922.awgnKernel_comp_injective`,
  `Papers.arxiv_2604_10922.awgnOutputPDF_ae_eq_imp_eq`,
  `Papers.arxiv_2604_10922.awgnOutputPDF_injective`,
  `Papers.arxiv_2604_10922.awgnOutputPDF_ae_eq_const_mul_imp_eq`:
  characteristic-function deconvolution injectivity of the Gaussian noise channel output law and
  output Lebesgue density.
- `Papers.arxiv_2604_10922.awgnZeta`, `Papers.arxiv_2604_10922.awgnZetaReal`,
  `Papers.arxiv_2604_10922.exists_distinct_prob_awgnAlphaMI_eq_top_of_one_lt`,
  `Papers.arxiv_2604_10922.awgnZetaReal_strictConcave_of_one_lt`,
  `Papers.arxiv_2604_10922.awgnZetaReal_strictConvex_of_lt_one`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_toReal_strictConcave_of_one_lt`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_strictConcave_of_one_lt`:
  strict concavity ($\alpha > 1$, on the finiteness domain $\mathcal{D}_\alpha$) and strict
  convexity ($0 < \alpha < 1$, unconditionally) of $\zeta_\alpha$, strict concavity of $I_\alpha$
  on $\mathcal{D}_\alpha$ for $\alpha > 1$, and distinct heavy-tailed probability measures showing
  sharpness/necessity of the $\mathcal{D}_\alpha$ restriction when $\alpha > 1$.
- `Papers.arxiv_2604_10922.hoAlphaFunctional`,
  `Papers.arxiv_2604_10922.hoAlphaFunctional_strictConcave_of_one_lt`,
  `Papers.arxiv_2604_10922.hoAlphaFunctional_strictConcave_of_lt_one`,
  `Papers.arxiv_2604_10922.hoAlphaFunctional_strictConcave`:
  strict concavity of $h_\alpha(\mathsf{X}; \mathrm{snr}) =
  (\alpha - 1)^{-1} \exp(\frac{\alpha - 1}{\alpha} I_\alpha(\mathsf{X}; \mathrm{snr}))$ for all
  $\alpha \in (0, 1) \cup (1, \infty)$.

## Source correspondence

- `\label{app:ConcavityConvexity}`, `\label{equalityrule}`
  (`ArXiv_Revision_v2.tex:1967-2013`): `awgnKernel_comp_injective`, `awgnOutputPDF_ae_eq_imp_eq`,
  `awgnOutputPDF_injective`, `awgnOutputPDF_ae_eq_const_mul_imp_eq`.
- `\label{prop:ConcConv}` (`ArXiv_Revision_v2.tex:557-565`):
  `awgnZeta`, `awgnZetaReal`, `exists_distinct_prob_awgnAlphaMI_eq_top_of_one_lt`,
  `awgnZetaReal_strictConcave_of_one_lt`, `awgnZetaReal_strictConvex_of_lt_one`,
  `awgnAlphaMI_toReal_strictConcave_of_one_lt`, `awgnAlphaMI_strictConcave_of_one_lt`.
- Remark following `\label{prop:ConcConv}` (`ArXiv_Revision_v2.tex:570-574`):
  `hoAlphaFunctional`, `hoAlphaFunctional_eq_mul_awgnZetaReal_rpow`,
  `hoAlphaFunctional_strictConcave_of_one_lt`, `hoAlphaFunctional_strictConcave_of_lt_one`,
  `hoAlphaFunctional_strictConcave`.

## Source notes

Proposition 3 (`\label{prop:ConcConv}`, `ArXiv_Revision_v2.tex:557-565`, `arXiv:2604.10922v3`)
restricts strict concavity of $\zeta_\alpha$ and $I_\alpha$ for $\alpha > 1$ to the finiteness
domain $\mathcal{D}_\alpha = \{P_{\mathsf{X}} : I_\alpha(\mathsf{X}; \mathrm{snr}) < \infty\}$
(characterized by `HasTiltedOutputPDF`). Theorem
`exists_distinct_prob_awgnAlphaMI_eq_top_of_one_lt` establishes the sharpness of this domain
restriction: outside $\mathcal{D}_\alpha$, distinct symmetric input laws can satisfy
$I_\alpha = \infty$ and $\zeta_\alpha = \infty$ on both endpoints and on their midpoint mixture.
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

/-! ### Gaussian Deconvolution Injectivity -/

/-- Characteristic-function deconvolution injectivity for the Gaussian noise channel: if two input
probability measures induce the same output law at `snr > 0`, then they are equal. -/
theorem awgnKernel_comp_injective {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {snr : ℝ} (hsnr : 0 < snr)
    (hcomp : (awgnKernel snr) ∘ₘ P₁ = (awgnKernel snr) ∘ₘ P₂) : P₁ = P₂ := by
  let v : ℝ≥0 := Real.toNNReal snr⁻¹
  have hconv : P₁ ∗ gaussianReal 0 v = P₂ ∗ gaussianReal 0 v := by
    rwa [awgnKernel_comp_eq_conv P₁ hsnr, awgnKernel_comp_eq_conv P₂ hsnr] at hcomp
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have ht := congrFun (congrArg charFun hconv) t
  rw [charFun_conv, charFun_conv] at ht
  have hne : charFun (gaussianReal 0 v) t ≠ 0 := by
    rw [charFun_gaussianReal]
    exact Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne ht

/-- If two input probability measures have almost-everywhere equal output Lebesgue densities at
`snr > 0`, then the input probability measures coincide. -/
theorem awgnOutputPDF_ae_eq_imp_eq {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {snr : ℝ} (hsnr : 0 < snr)
    (hae : awgnOutputPDF P₁ snr =ᵐ[volume] awgnOutputPDF P₂ snr) : P₁ = P₂ := by
  refine awgnKernel_comp_injective hsnr ?_
  rw [awgnKernel_comp_eq_withDensity P₁ hsnr, awgnKernel_comp_eq_withDensity P₂ hsnr]
  exact withDensity_congr_ae (hae.mono fun y hy ↦ congrArg ENNReal.ofReal hy)

/-- Pointwise injectivity of `P ↦ awgnOutputPDF P snr` on Borel probability measures for
`snr > 0`. -/
theorem awgnOutputPDF_injective {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {snr : ℝ} (hsnr : 0 < snr)
    (hpdf : awgnOutputPDF P₁ snr = awgnOutputPDF P₂ snr) : P₁ = P₂ :=
  awgnOutputPDF_ae_eq_imp_eq hsnr (EventuallyEq.of_eq hpdf)

/-- Proportionality elimination (`\label{eq:MinkEquality}` to `\label{equalityrule}`): if
`awgnOutputPDF P₁ snr =ᵐ[volume] κ • awgnOutputPDF P₂ snr` for `snr > 0`, then `κ = 1` and
`P₁ = P₂`. -/
theorem awgnOutputPDF_ae_eq_const_mul_imp_eq {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {snr κ : ℝ} (hsnr : 0 < snr)
    (hae : awgnOutputPDF P₁ snr =ᵐ[volume] fun y ↦ κ * awgnOutputPDF P₂ snr y) :
    κ = 1 ∧ P₁ = P₂ := by
  have hinv : 0 < snr⁻¹ := inv_pos.mpr hsnr
  have hi1 : ∫ y, awgnOutputPDF P₁ snr y = 1 := by
    simpa [awgnOutputPDF_def] using integral_gaussianSmoothedPDF_eq_one P₁ hinv
  have hi2 : ∫ y, awgnOutputPDF P₂ snr y = 1 := by
    simpa [awgnOutputPDF_def] using integral_gaussianSmoothedPDF_eq_one P₂ hinv
  have hκ : κ = 1 := by
    have hcongr := integral_congr_ae hae
    rw [hi1, integral_const_mul, hi2, mul_one] at hcongr
    exact hcongr.symm
  subst hκ
  exact ⟨rfl, awgnOutputPDF_ae_eq_imp_eq hsnr (hae.trans (Eventually.of_forall fun _ ↦ one_mul _))⟩

/-! ### Exponential Functional $\zeta_\alpha$, Mixtures, and Proposition 3 -/

/-- Extended-real exponential functional
$\zeta_\alpha(\mathsf{X}; \mathrm{snr}) = \exp((\alpha - 1) I_\alpha(\mathsf{X}; \mathrm{snr}))
\in [0, \infty]$. -/
def awgnZeta (α : ℝ) (P : Measure ℝ) (snr : ℝ) : ℝ≥0∞ :=
  EReal.exp (((α - 1 : ℝ) : EReal) * (awgnAlphaMI α P snr : EReal))

theorem awgnZeta_def (α : ℝ) (P : Measure ℝ) (snr : ℝ) :
    awgnZeta α P snr =
      EReal.exp (((α - 1 : ℝ) : EReal) * (awgnAlphaMI α P snr : EReal)) := by
  rfl

/-- Real-valued exponential functional
$\zeta_\alpha(\mathsf{X}; \mathrm{snr}) = \exp((\alpha - 1) I_\alpha(\mathsf{X}; \mathrm{snr}))$
evaluated on the finite real mutual information `(awgnAlphaMI α P snr).toReal`. -/
def awgnZetaReal (α : ℝ) (P : Measure ℝ) (snr : ℝ) : ℝ :=
  Real.exp ((α - 1) * (awgnAlphaMI α P snr).toReal)

theorem awgnZetaReal_def (α : ℝ) (P : Measure ℝ) (snr : ℝ) :
    awgnZetaReal α P snr = Real.exp ((α - 1) * (awgnAlphaMI α P snr).toReal) := by
  rfl

/-- `awgnZetaReal` is strictly positive for all parameters and measures. -/
theorem awgnZetaReal_pos (α : ℝ) (P : Measure ℝ) (snr : ℝ) :
    0 < awgnZetaReal α P snr :=
  Real.exp_pos _

/-- Whenever `awgnAlphaMI α P snr < ∞`, `awgnZeta α P snr` agrees with
`ENNReal.ofReal (awgnZetaReal α P snr)`. -/
theorem awgnZeta_eq_ofReal_awgnZetaReal {α : ℝ} {P : Measure ℝ} {snr : ℝ}
    (hfin : awgnAlphaMI α P snr < ∞) :
    awgnZeta α P snr = ENNReal.ofReal (awgnZetaReal α P snr) := by
  have hcoe : (awgnAlphaMI α P snr : EReal) = ((awgnAlphaMI α P snr).toReal : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin.ne]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  rw [awgnZeta_def, awgnZetaReal_def, hcoe, ← EReal.coe_mul, EReal.exp_coe]

/-- For `α > 1`, `awgnAlphaMI α P snr = ∞` implies `awgnZeta α P snr = ∞`. -/
theorem awgnZeta_eq_top_of_one_lt {α : ℝ} {P : Measure ℝ} {snr : ℝ} (hα1 : 1 < α)
    (htop : awgnAlphaMI α P snr = ∞) :
    awgnZeta α P snr = ∞ := by
  rw [awgnZeta_def, htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (sub_pos.mpr hα1),
    EReal.exp_top]

/-- Representation of `awgnZetaReal` as `exp ((α - 1) * awgnDelta α snr)` times the `L^{1/\alpha}`
quasi-norm `tiltedOutputPartition α P snr ^ α` under `HasTiltedOutputPDF`. -/
theorem awgnZetaReal_eq_mul_tiltedOutputPartition_rpow (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr)
    (hfin : HasTiltedOutputPDF α P snr) :
    awgnZetaReal α P snr =
      Real.exp ((α - 1) * awgnDelta α snr) * tiltedOutputPartition α P snr ^ α := by
  rw [awgnZetaReal_def, exp_mul_awgnAlphaMI P hα0 hα1 hsnr hfin, tiltedOutputPartition_def,
    mul_comm]

/-- Convex combination `ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂` of two probability
measures is a probability measure for `t ∈ [0, 1]`. -/
theorem isProbabilityMeasure_smul_add_smul {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1), add_sub_cancel, ENNReal.ofReal_one]

/-- Linearity of `awgnOutputPDF` under convex combinations of input probability measures. -/
theorem awgnOutputPDF_smul_add_smul {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : 0 < s) (y : ℝ) :
    awgnOutputPDF (ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂) s y =
      t * awgnOutputPDF P₁ s y + (1 - t) * awgnOutputPDF P₂ s y := by
  have hinv : 0 < s⁻¹ := inv_pos.mpr hs
  have hint1 : Integrable (fun x ↦ gaussianPDFReal x (Real.toNNReal s⁻¹) y)
      (ENNReal.ofReal t • P₁) :=
    (integrable_gaussianPDFReal_left P₁ hinv y).smul_measure ENNReal.ofReal_ne_top
  have hint2 : Integrable (fun x ↦ gaussianPDFReal x (Real.toNNReal s⁻¹) y)
      (ENNReal.ofReal (1 - t) • P₂) :=
    (integrable_gaussianPDFReal_left P₂ hinv y).smul_measure ENNReal.ofReal_ne_top
  simp only [awgnOutputPDF_def, gaussianSmoothedPDF_def]
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), smul_eq_mul,
    smul_eq_mul]

private lemma continuous_awgnOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P] {s : ℝ}
    (hs : 0 < s) : Continuous (awgnOutputPDF P s) := by
  have hinv : 0 < s⁻¹ := inv_pos.mpr hs
  have heq : awgnOutputPDF P s = gaussianSmoothedPDF P s⁻¹ :=
    funext (awgnOutputPDF_def P s)
  rw [heq]
  exact continuous_iff_continuousAt.mpr fun y ↦
    (hasDerivAt_gaussianSmoothedPDF P hinv y).continuousAt

/-- `HasTiltedOutputPDF` is preserved under convex combinations of probability measures for all
`α > 0` and `snr > 0`. -/
theorem hasTiltedOutputPDF_smul_add_smul {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {α snr t : ℝ} (hα0 : 0 < α) (hsnr : 0 < snr)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hfin₁ : HasTiltedOutputPDF α P₁ snr)
    (hfin₂ : HasTiltedOutputPDF α P₂ snr) :
    HasTiltedOutputPDF α (ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂) snr := by
  let P := ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_smul_add_smul ht0 ht1
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · exact hasTiltedOutputPDF_of_lt_one P hα0 hlt hsnr
  · exact hasTiltedOutputPDF_one P hsnr
  · have hαsnr : 0 < α * snr := mul_pos hα0 hsnr
    have hinv : 0 < (α * snr)⁻¹ := inv_pos.mpr hαsnr
    rw [hasTiltedOutputPDF_iff_integrable P hαsnr]
    have hcont : Continuous (fun y ↦ awgnOutputPDF P (α * snr) y ^ (1 / α)) :=
      (continuous_awgnOutputPDF P hαsnr).rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hα0.le)
    have hdom : Integrable (fun y ↦ t ^ (1 / α) * awgnOutputPDF P₁ (α * snr) y ^ (1 / α) +
        (1 - t) ^ (1 / α) * awgnOutputPDF P₂ (α * snr) y ^ (1 / α)) volume :=
      (hfin₁.1.const_mul _).add (hfin₂.1.const_mul _)
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    have hf_pos : 0 ≤ awgnOutputPDF P (α * snr) y ^ (1 / α) :=
      Real.rpow_nonneg (gaussianSmoothedPDF_pos P hinv y).le _
    rw [Real.norm_of_nonneg hf_pos, awgnOutputPDF_smul_add_smul ht0 ht1 hαsnr y]
    have hp1_nn : 0 ≤ awgnOutputPDF P₁ (α * snr) y := by
      rw [awgnOutputPDF_def]; exact (gaussianSmoothedPDF_pos P₁ hinv y).le
    have hp2_nn : 0 ≤ awgnOutputPDF P₂ (α * snr) y := by
      rw [awgnOutputPDF_def]; exact (gaussianSmoothedPDF_pos P₂ hinv y).le
    have h1 : 0 ≤ t * awgnOutputPDF P₁ (α * snr) y := mul_nonneg ht0 hp1_nn
    have h2 : 0 ≤ (1 - t) * awgnOutputPDF P₂ (α * snr) y := mul_nonneg (sub_nonneg.mpr ht1) hp2_nn
    calc (t * awgnOutputPDF P₁ (α * snr) y + (1 - t) * awgnOutputPDF P₂ (α * snr) y) ^ (1 / α)
        ≤ (t * awgnOutputPDF P₁ (α * snr) y) ^ (1 / α) +
            ((1 - t) * awgnOutputPDF P₂ (α * snr) y) ^ (1 / α) :=
          Real.rpow_add_le_add_rpow h1 h2 (one_div_nonneg.mpr hα0.le)
            ((div_le_one hα0).mpr hgt.le)
      _ = t ^ (1 / α) * awgnOutputPDF P₁ (α * snr) y ^ (1 / α) +
            (1 - t) ^ (1 / α) * awgnOutputPDF P₂ (α * snr) y ^ (1 / α) := by
          rw [Real.mul_rpow ht0 hp1_nn, Real.mul_rpow (sub_nonneg.mpr ht1) hp2_nn]

/-! ### Sharpness of the Finiteness Domain $\mathcal{D}_\alpha$ for $\alpha > 1$ -/

private lemma not_hasTiltedOutputPDF_of_singleton_lower_bound {α snr c δ : ℝ} (hα1 : 1 < α)
    (hsnr : 0 < snr) (hc : 0 < c) {P : Measure ℝ} [IsProbabilityMeasure P]
    (hlow : ∀ n : ℕ,
      ENNReal.ofReal (c * (1 / |(n : ℝ) + 1| ^ (1 + (α - 1) / 2))) ≤ P {(n : ℝ) + δ}) :
    ¬HasTiltedOutputPDF α P snr := by
  intro hfin
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hαsnr : 0 < α * snr := mul_pos hα0 hsnr
  let τ : ℝ := (α * snr)⁻¹
  have hτ : 0 < τ := inv_pos.mpr hαsnr
  let s : ℝ := 1 + (α - 1) / 2
  let w : ℕ → ℝ := fun n ↦ 1 / |(n : ℝ) + 1| ^ s
  let κ : ℝ := (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-1 / (2 * τ))
  have hκ_pos : 0 < κ := by positivity
  have hpt : ∀ (n : ℕ) {y : ℝ}, y ∈ Set.Ioc ((n : ℝ) + δ) ((n : ℝ) + δ + 1) →
      (κ * c) ^ (1 / α) * w n ^ (1 / α) ≤ awgnOutputPDF P (α * snr) y ^ (1 / α) := by
    intro n y hy
    let x₀ : ℝ := (n : ℝ) + δ
    have hw_nn : 0 ≤ w n := by dsimp [w]; positivity
    have hpdf_ge : κ * (c * w n) ≤ awgnOutputPDF P (α * snr) y := by
      have hInt : Integrable (fun x ↦ gaussianPDFReal x (Real.toNNReal τ) y) P :=
        integrable_gaussianPDFReal_left P hτ y
      have hset : ∫ x in {x₀}, gaussianPDFReal x (Real.toNNReal τ) y ∂P ≤
          ∫ x, gaussianPDFReal x (Real.toNNReal τ) y ∂P :=
        setIntegral_le_integral hInt (Eventually.of_forall fun _ ↦ gaussianPDFReal_nonneg _ _ _)
      rw [integral_singleton, smul_eq_mul] at hset
      have hmass : c * w n ≤ P.real {x₀} := by
        rw [measureReal_def]
        exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P {x₀})).mp (hlow n)
      have hg_ge : κ ≤ gaussianPDFReal x₀ (Real.toNNReal τ) y := by
        rw [gaussianPDFReal_toNNReal_of_pos hτ x₀ y]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hsq : (y - x₀) ^ 2 ≤ 1 := by
          have h1 : 0 ≤ y - x₀ := by linarith [hy.1]
          have h2 : y - x₀ ≤ 1 := by linarith [hy.2]
          nlinarith
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc κ * (c * w n)
          ≤ P.real {x₀} * gaussianPDFReal x₀ (Real.toNNReal τ) y := by
            rw [mul_comm (P.real {x₀})]
            exact mul_le_mul hg_ge hmass (mul_nonneg hc.le hw_nn) (gaussianPDFReal_nonneg _ _ _)
        _ ≤ awgnOutputPDF P (α * snr) y := by
            simpa [awgnOutputPDF_def, gaussianSmoothedPDF_def, τ] using hset
    calc (κ * c) ^ (1 / α) * w n ^ (1 / α)
        = (κ * (c * w n)) ^ (1 / α) := by
          rw [← Real.mul_rpow (mul_nonneg hκ_pos.le hc.le) hw_nn, mul_assoc]
      _ ≤ awgnOutputPDF P (α * snr) y ^ (1 / α) :=
          Real.rpow_le_rpow (by positivity) hpdf_ge (one_div_nonneg.mpr hα0.le)
  have hsum_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, (κ * c) ^ (1 / α) * w n ^ (1 / α) ≤
      tiltedOutputPartition α P snr := by
    intro N
    let A : ℕ → Set ℝ := fun n ↦ Set.Ioc ((n : ℝ) + δ) ((n : ℝ) + δ + 1)
    have hA_meas : ∀ n ∈ Finset.range N, MeasurableSet (A n) := fun _ _ ↦ measurableSet_Ioc
    have hA_disj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) A := by
      intro m _ n _ hmn
      rw [Function.onFun, Set.disjoint_left]
      intro y hym hyn
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [hym.2, hyn.1]
      · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith [hyn.2, hym.1]
    have hstep : ∀ n : ℕ, (κ * c) ^ (1 / α) * w n ^ (1 / α) ≤
        ∫ y in A n, awgnOutputPDF P (α * snr) y ^ (1 / α) := by
      intro n
      have hconst : ∫ _ in A n, (κ * c) ^ (1 / α) * w n ^ (1 / α) =
          (κ * c) ^ (1 / α) * w n ^ (1 / α) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc]
        ring_nf
        simp
      rw [← hconst]
      refine setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        hfin.1.integrableOn measurableSet_Ioc fun y hy ↦ hpt n hy
    calc ∑ n ∈ Finset.range N, (κ * c) ^ (1 / α) * w n ^ (1 / α)
        ≤ ∑ n ∈ Finset.range N, ∫ y in A n, awgnOutputPDF P (α * snr) y ^ (1 / α) :=
          Finset.sum_le_sum fun n _ ↦ hstep n
      _ = ∫ y in ⋃ n ∈ Finset.range N, A n, awgnOutputPDF P (α * snr) y ^ (1 / α) :=
          (integral_biUnion_finset (Finset.range N) hA_meas hA_disj
            fun _ _ ↦ hfin.1.integrableOn).symm
      _ ≤ tiltedOutputPartition α P snr := by
          rw [tiltedOutputPartition_def]
          exact setIntegral_le_integral hfin.1 (Eventually.of_forall fun y ↦
            Real.rpow_nonneg (gaussianSmoothedPDF_pos P hτ y).le _)
  have hsumm_mul : Summable (fun n : ℕ ↦ (κ * c) ^ (1 / α) * w n ^ (1 / α)) :=
    summable_of_sum_range_le (fun n ↦ by dsimp [w]; positivity) hsum_le
  have hsumm_w : Summable (fun n : ℕ ↦ 1 / |(n : ℝ) + 1| ^ (s / α)) := by
    have h1 := hsumm_mul.mul_left ((κ * c) ^ (1 / α))⁻¹
    refine h1.congr fun n ↦ ?_
    have hc_ne : (κ * c) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos (mul_pos hκ_pos hc) _).ne'
    rw [inv_mul_cancel_left₀ hc_ne]
    dsimp [w]
    rw [Real.div_rpow zero_le_one (rpow_nonneg (abs_nonneg _) _), Real.one_rpow,
      ← Real.rpow_mul (abs_nonneg _), mul_one_div]
  have hsα_gt : 1 < s / α := (Real.summable_one_div_nat_add_rpow 1 (s / α)).mp hsumm_w
  have hsα_lt : s / α < 1 := by
    dsimp [s]
    rw [div_lt_one hα0]
    linarith
  linarith

/-- Sharpness/necessity of the finiteness domain $\mathcal{D}_\alpha = \{P_{\mathsf{X}} :
I_\alpha(\mathsf{X}; \mathrm{snr}) < \infty\}$ in Proposition 3 (`\label{prop:ConcConv}`,
`arXiv:2604.10922v3`): for every supercritical order $\alpha > 1$ and $\mathrm{snr} > 0$, there
exist distinct Borel probability measures $P_1 \ne P_2$ on $\mathbb{R}$ (symmetric around $0$)
such that $I_\alpha(P_1; \mathrm{snr}) = I_\alpha(P_2; \mathrm{snr}) =
I_\alpha(\frac{1}{2} P_1 + \frac{1}{2} P_2; \mathrm{snr}) = \infty$ and likewise
$\zeta_\alpha = \infty$ on $P_1$, $P_2$, and their midpoint mixture. -/
theorem exists_distinct_prob_awgnAlphaMI_eq_top_of_one_lt {α snr : ℝ} (hα1 : 1 < α)
    (hsnr : 0 < snr) :
    ∃ P₁ P₂ : Measure ℝ,
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧ P₁ ≠ P₂ ∧
      P₁.map Neg.neg = P₁ ∧ P₂.map Neg.neg = P₂ ∧
      awgnAlphaMI α P₁ snr = ∞ ∧ awgnAlphaMI α P₂ snr = ∞ ∧
      awgnAlphaMI α ((2⁻¹ : ℝ≥0∞) • P₁ + (2⁻¹ : ℝ≥0∞) • P₂) snr = ∞ ∧
      awgnZeta α P₁ snr = ∞ ∧ awgnZeta α P₂ snr = ∞ ∧
      awgnZeta α ((2⁻¹ : ℝ≥0∞) • P₁ + (2⁻¹ : ℝ≥0∞) • P₂) snr = ∞ := by
  let s : ℝ := 1 + (α - 1) / 2
  have hs1 : 1 < s := by dsimp [s]; linarith
  let w : ℕ → ℝ := fun n ↦ 1 / |(n : ℝ) + 1| ^ s
  have hw_pos : ∀ n, 0 < w n := fun n ↦ by
    dsimp [w]
    have : 0 < |(n : ℝ) + 1| := abs_pos.mpr (by positivity)
    positivity
  have hw_sum : Summable w := (Real.summable_one_div_nat_add_rpow 1 s).mpr hs1
  let Z : ℝ := ∑' n, w n
  have hZ_pos : 0 < Z := hw_sum.tsum_pos (fun n ↦ (hw_pos n).le) 0 (hw_pos 0)
  let q : ℕ → ℝ := fun n ↦ w n / (2 * Z)
  have hq_pos : ∀ n, 0 < q n := fun n ↦ div_pos (hw_pos n) (by positivity)
  have hq_nn : ∀ n, 0 ≤ q n := fun n ↦ (hq_pos n).le
  have hq_sum : Summable q := by
    simpa [q, div_eq_mul_inv] using hw_sum.mul_right (2 * Z)⁻¹
  have hq_tsum : ∑' n, q n = 2⁻¹ := by
    change ∑' n, w n * (2 * Z)⁻¹ = 2⁻¹
    rw [hw_sum.tsum_mul_right, show Z * (2 * Z)⁻¹ = 2⁻¹ by field_simp [hZ_pos.ne']]
  let symAtom (shift : ℝ) (n : ℕ) : Measure ℝ :=
    ENNReal.ofReal (q n) • Measure.dirac ((n : ℝ) + shift) +
      ENNReal.ofReal (q n) • Measure.dirac (-((n : ℝ) + shift))
  let P₁ : Measure ℝ := Measure.sum (symAtom 1)
  let P₂ : Measure ℝ := Measure.sum (symAtom 2)
  have hprob : ∀ shift : ℝ, IsProbabilityMeasure (Measure.sum (symAtom shift)) := by
    intro shift
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : ∀ n, symAtom shift n Set.univ = ENNReal.ofReal (2 * q n) := fun n ↦ by
      simp only [symAtom, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one,
        ← ENNReal.ofReal_add (hq_nn n) (hq_nn n), two_mul]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg zero_le_two (hq_nn n))
      (hq_sum.mul_left 2), hq_sum.tsum_mul_left, hq_tsum]
    norm_num
  have hP₁_prob : IsProbabilityMeasure P₁ := hprob 1
  have hP₂_prob : IsProbabilityMeasure P₂ := hprob 2
  let M : Measure ℝ := (2⁻¹ : ℝ≥0∞) • P₁ + (2⁻¹ : ℝ≥0∞) • P₂
  have h2inv : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hM_prob : IsProbabilityMeasure M := by
    have heq : M = ENNReal.ofReal (2⁻¹ : ℝ) • P₁ + ENNReal.ofReal (1 - (2⁻¹ : ℝ)) • P₂ := by
      rw [← h2inv, show (1 - (2⁻¹ : ℝ)) = 2⁻¹ by ring, ← h2inv]
    rw [heq]
    exact isProbabilityMeasure_smul_add_smul (by norm_num) (by norm_num)
  have hdirac_neg : ∀ a : ℝ, (Measure.dirac a).map Neg.neg = Measure.dirac (-a) := fun a ↦ by
    ext s hs
    rw [Measure.map_apply measurable_neg hs, Measure.dirac_apply' _ (measurable_neg hs),
      Measure.dirac_apply' _ hs]
    rfl
  have hsym : ∀ shift : ℝ,
      (Measure.sum (symAtom shift)).map Neg.neg = Measure.sum (symAtom shift) := by
    intro shift
    ext E hE
    rw [Measure.map_apply measurable_neg hE, Measure.sum_apply _ (measurable_neg hE),
      Measure.sum_apply _ hE]
    refine tsum_congr fun n ↦ ?_
    rw [← Measure.map_apply measurable_neg hE]
    congr 1
    dsimp [symAtom]
    rw [Measure.map_add _ _ measurable_neg, Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_smul _ measurable_neg.aemeasurable, hdirac_neg, hdirac_neg, neg_neg, add_comm]
  have hlow_shift : ∀ shift : ℝ, ∀ n : ℕ,
      ENNReal.ofReal ((2 * Z)⁻¹ * w n) ≤ Measure.sum (symAtom shift) {(n : ℝ) + shift} := by
    intro shift n
    rw [Measure.sum_apply _ (measurableSet_singleton _)]
    refine le_trans ?_ (le_tsum (fun m ↦ symAtom shift m {(n : ℝ) + shift}) n)
    have hd1 : Measure.dirac ((n : ℝ) + shift) {(n : ℝ) + shift} = 1 :=
      Measure.dirac_apply_of_mem (Set.mem_singleton _)
    simp only [symAtom, add_apply, smul_apply, hd1, smul_eq_mul, mul_one]
    rw [show (2 * Z)⁻¹ * w n = q n by dsimp [q]; ring]
    exact le_self_add
  have hne : P₁ ≠ P₂ := by
    intro heq
    have hlow0 : ENNReal.ofReal ((2 * Z)⁻¹ * w 0) ≤ P₁ {(1 : ℝ)} := by
      have h := hlow_shift 1 0
      rwa [Nat.cast_zero, zero_add] at h
    have h1 : P₁ {(1 : ℝ)} ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos (by positivity) (hw_pos 0))) hlow0)
    have h2 : P₂ {(1 : ℝ)} = 0 := by
      rw [Measure.sum_apply _ (measurableSet_singleton 1), tsum_eq_zero_iff]
      intro n
      have hm1 : (n : ℝ) + 2 ∉ ({(1 : ℝ)} : Set ℝ) := by
        rw [Set.mem_singleton_iff]; linarith
      have hm2 : -((n : ℝ) + 2) ∉ ({(1 : ℝ)} : Set ℝ) := by
        rw [Set.mem_singleton_iff]; linarith
      dsimp only [symAtom]
      rw [add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton 1),
        Measure.dirac_apply' _ (measurableSet_singleton 1),
        Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
      simp
    exact h1 (heq ▸ h2)
  have htop₁ : awgnAlphaMI α P₁ snr = ∞ := by
    rw [← not_lt_top_iff, ← hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top P₁ hα1 hsnr]
    exact not_hasTiltedOutputPDF_of_singleton_lower_bound hα1 hsnr (by positivity) (hlow_shift 1)
  have htop₂ : awgnAlphaMI α P₂ snr = ∞ := by
    rw [← not_lt_top_iff, ← hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top P₂ hα1 hsnr]
    exact not_hasTiltedOutputPDF_of_singleton_lower_bound hα1 hsnr (by positivity) (hlow_shift 2)
  have htopM : awgnAlphaMI α M snr = ∞ := by
    rw [← not_lt_top_iff, ← hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top M hα1 hsnr]
    refine not_hasTiltedOutputPDF_of_singleton_lower_bound (δ := 1) hα1 hsnr
      (c := (4 * Z)⁻¹) (by positivity) fun n ↦ ?_
    calc ENNReal.ofReal ((4 * Z)⁻¹ * w n)
        = (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal ((2 * Z)⁻¹ * w n) := by
          rw [h2inv, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ (2⁻¹ : ℝ≥0∞) * P₁ {(n : ℝ) + 1} := mul_le_mul_right (hlow_shift 1 n) _
      _ ≤ M {(n : ℝ) + 1} := le_self_add
  exact ⟨P₁, P₂, hP₁_prob, hP₂_prob, hne, hsym 1, hsym 2, htop₁, htop₂, htopM,
    awgnZeta_eq_top_of_one_lt hα1 htop₁, awgnZeta_eq_top_of_one_lt hα1 htop₂,
    awgnZeta_eq_top_of_one_lt hα1 htopM⟩

/-! ### Strict Minkowski / Reverse Minkowski and Proposition 3 -/

private lemma integral_pos_of_continuous_nonneg_exists_pos {h : ℝ → ℝ} (hcont : Continuous h)
    (hnn : ∀ y, 0 ≤ h y) (hint : Integrable h volume) (hex : ∃ y₀, 0 < h y₀) :
    0 < ∫ y, h y := by
  obtain ⟨y₀, hy₀⟩ := hex
  refine (integral_pos_iff_support_of_nonneg hnn hint).mpr ?_
  have hopen : IsOpen {y : ℝ | 0 < h y} := isOpen_lt continuous_const hcont
  have hsub : {y : ℝ | 0 < h y} ⊆ Function.support h := fun y hy ↦ hy.ne'
  exact (hopen.measure_pos volume ⟨y₀, hy₀⟩).trans_le (measure_mono hsub)

private lemma exists_normalized_awgnOutputPDF_ne {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {s c₁ c₂ : ℝ} (hs : 0 < s) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hne : P₁ ≠ P₂) :
    ∃ y₀ : ℝ, awgnOutputPDF P₁ s y₀ / c₁ ≠ awgnOutputPDF P₂ s y₀ / c₂ := by
  by_contra hall
  push Not at hall
  have hae : awgnOutputPDF P₁ s =ᵐ[volume] fun y ↦ (c₁ / c₂) * awgnOutputPDF P₂ s y := by
    refine Eventually.of_forall fun y ↦ ?_
    have hy := hall y
    field_simp [hc₁.ne', hc₂.ne'] at hy ⊢
    linarith
  exact hne (awgnOutputPDF_ae_eq_const_mul_imp_eq hs hae).2

private lemma exists_normalized_mixture_rpow_data {α snr t : ℝ} (hα0 : 0 < α) (hsnr : 0 < snr)
    {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (hne : P₁ ≠ P₂)
    (hfin₁ : HasTiltedOutputPDF α P₁ snr) (hfin₂ : HasTiltedOutputPDF α P₂ snr)
    (ht0 : 0 < t) (ht1 : t < 1) :
    let S := t * tiltedOutputPartition α P₁ snr ^ α +
      (1 - t) * tiltedOutputPartition α P₂ snr ^ α
    let Pt := ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂
    0 < S ∧ ∃ (θ₁ θ₂ : ℝ) (g₁ g₂ : ℝ → ℝ) (y₀ : ℝ),
      0 < θ₁ ∧ 0 < θ₂ ∧ θ₁ + θ₂ = 1 ∧ (∀ y, 0 ≤ g₁ y) ∧ (∀ y, 0 ≤ g₂ y) ∧
      Continuous g₁ ∧ Continuous g₂ ∧ g₁ y₀ ≠ g₂ y₀ ∧
      Integrable (fun y ↦ θ₁ * g₁ y ^ (1 / α) + θ₂ * g₂ y ^ (1 / α)) volume ∧
      Integrable (fun y ↦ (θ₁ * g₁ y + θ₂ * g₂ y) ^ (1 / α)) volume ∧
      (∫ y, θ₁ * g₁ y ^ (1 / α) + θ₂ * g₂ y ^ (1 / α)) = 1 ∧
      (∫ y, (θ₁ * g₁ y + θ₂ * g₂ y) ^ (1 / α)) =
        tiltedOutputPartition α Pt snr / S ^ (1 / α) := by
  have hαsnr : 0 < α * snr := mul_pos hα0 hsnr
  have hinv : 0 < (α * snr)⁻¹ := inv_pos.mpr hαsnr
  let Pt := ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂
  have _ : IsProbabilityMeasure Pt := isProbabilityMeasure_smul_add_smul ht0.le ht1.le
  have hfin_t : HasTiltedOutputPDF α Pt snr :=
    hasTiltedOutputPDF_smul_add_smul hα0 hsnr ht0.le ht1.le hfin₁ hfin₂
  let p : ℝ := 1 / α
  let N₁ : ℝ := tiltedOutputPartition α P₁ snr ^ α
  let N₂ : ℝ := tiltedOutputPartition α P₂ snr ^ α
  have hN₁ : 0 < N₁ := Real.rpow_pos_of_pos hfin₁.2 _
  have hN₂ : 0 < N₂ := Real.rpow_pos_of_pos hfin₂.2 _
  have hN₁_p : N₁ ^ p = tiltedOutputPartition α P₁ snr := by
    dsimp [N₁, p]; rw [← Real.rpow_mul hfin₁.2.le, mul_one_div_cancel hα0.ne', Real.rpow_one]
  have hN₂_p : N₂ ^ p = tiltedOutputPartition α P₂ snr := by
    dsimp [N₂, p]; rw [← Real.rpow_mul hfin₂.2.le, mul_one_div_cancel hα0.ne', Real.rpow_one]
  let S : ℝ := t * N₁ + (1 - t) * N₂
  have hS : 0 < S := add_pos (mul_pos ht0 hN₁) (mul_pos (sub_pos.mpr ht1) hN₂)
  let θ₁ : ℝ := t * N₁ / S
  let θ₂ : ℝ := (1 - t) * N₂ / S
  have hθ₁ : 0 < θ₁ := div_pos (mul_pos ht0 hN₁) hS
  have hθ₂ : 0 < θ₂ := div_pos (mul_pos (sub_pos.mpr ht1) hN₂) hS
  have hθ_sum : θ₁ + θ₂ = 1 := by dsimp [θ₁, θ₂, S]; field_simp [hS.ne']
  let g₁ : ℝ → ℝ := fun y ↦ awgnOutputPDF P₁ (α * snr) y / N₁
  let g₂ : ℝ → ℝ := fun y ↦ awgnOutputPDF P₂ (α * snr) y / N₂
  have hg₁_eq : (fun y ↦ g₁ y ^ p) = fun y ↦ awgnOutputPDF P₁ (α * snr) y ^ p / N₁ ^ p :=
    funext fun y ↦ Real.div_rpow (gaussianSmoothedPDF_pos P₁ hinv y).le hN₁.le p
  have hg₂_eq : (fun y ↦ g₂ y ^ p) = fun y ↦ awgnOutputPDF P₂ (α * snr) y ^ p / N₂ ^ p :=
    funext fun y ↦ Real.div_rpow (gaussianSmoothedPDF_pos P₂ hinv y).le hN₂.le p
  have hg₁_int : Integrable (fun y ↦ g₁ y ^ p) volume := hg₁_eq ▸ hfin₁.1.div_const _
  have hg₂_int : Integrable (fun y ↦ g₂ y ^ p) volume := hg₂_eq ▸ hfin₂.1.div_const _
  have hcomb_eq : (fun y ↦ (θ₁ * g₁ y + θ₂ * g₂ y) ^ p) =
      fun y ↦ awgnOutputPDF Pt (α * snr) y ^ p / S ^ p := by
    ext y
    have hlin : θ₁ * g₁ y + θ₂ * g₂ y = awgnOutputPDF Pt (α * snr) y / S := by
      rw [awgnOutputPDF_smul_add_smul ht0.le ht1.le hαsnr y]
      dsimp [θ₁, θ₂, g₁, g₂]
      field_simp [hN₁.ne', hN₂.ne', hS.ne']
    rw [hlin]
    exact Real.div_rpow (by rw [awgnOutputPDF_def]; exact (gaussianSmoothedPDF_pos Pt hinv y).le)
      hS.le p
  obtain ⟨y₀, hy₀⟩ := exists_normalized_awgnOutputPDF_ne hαsnr hN₁ hN₂ hne
  refine ⟨hS, θ₁, θ₂, g₁, g₂, y₀, hθ₁, hθ₂, hθ_sum,
    fun y ↦ div_nonneg (gaussianSmoothedPDF_pos P₁ hinv y).le hN₁.le,
    fun y ↦ div_nonneg (gaussianSmoothedPDF_pos P₂ hinv y).le hN₂.le,
    (continuous_awgnOutputPDF P₁ hαsnr).div_const _,
    (continuous_awgnOutputPDF P₂ hαsnr).div_const _,
    hy₀, (hg₁_int.const_mul _).add (hg₂_int.const_mul _),
    hcomb_eq ▸ hfin_t.1.div_const _, ?_, ?_⟩
  · rw [integral_add (hg₁_int.const_mul _) (hg₂_int.const_mul _),
      integral_const_mul, integral_const_mul, hg₁_eq, hg₂_eq, integral_div, integral_div,
      hN₁_p, hN₂_p, ← tiltedOutputPartition_def, ← tiltedOutputPartition_def,
      div_self hfin₁.2.ne', div_self hfin₂.2.ne', mul_one, mul_one, hθ_sum]
  · rw [hcomb_eq, integral_div, ← tiltedOutputPartition_def]

/-- Proposition 3(a) (`\label{prop:ConcConv}`, `ArXiv_Revision_v2.tex:561`): for $\alpha > 1$ and
$\mathrm{snr} > 0$, $\zeta_\alpha(\cdot; \mathrm{snr})$ is strictly concave on the finiteness
domain $\mathcal{D}_\alpha$ of Borel probability measures satisfying
`HasTiltedOutputPDF α P snr`. -/
theorem awgnZetaReal_strictConcave_of_one_lt {α snr t : ℝ} (hα1 : 1 < α) (hsnr : 0 < snr)
    {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (hne : P₁ ≠ P₂)
    (hfin₁ : HasTiltedOutputPDF α P₁ snr) (hfin₂ : HasTiltedOutputPDF α P₂ snr)
    (ht0 : 0 < t) (ht1 : t < 1) :
    t * awgnZetaReal α P₁ snr + (1 - t) * awgnZetaReal α P₂ snr <
      awgnZetaReal α (ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂) snr := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  let Pt := ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂
  have _ : IsProbabilityMeasure Pt := isProbabilityMeasure_smul_add_smul ht0.le ht1.le
  have hfin_t : HasTiltedOutputPDF α Pt snr :=
    hasTiltedOutputPDF_smul_add_smul hα0 hsnr ht0.le ht1.le hfin₁ hfin₂
  rw [awgnZetaReal_eq_mul_tiltedOutputPartition_rpow P₁ hα0 hα1.ne' hsnr hfin₁,
    awgnZetaReal_eq_mul_tiltedOutputPartition_rpow P₂ hα0 hα1.ne' hsnr hfin₂,
    awgnZetaReal_eq_mul_tiltedOutputPartition_rpow Pt hα0 hα1.ne' hsnr hfin_t,
    show t * (Real.exp ((α - 1) * awgnDelta α snr) * tiltedOutputPartition α P₁ snr ^ α) +
        (1 - t) * (Real.exp ((α - 1) * awgnDelta α snr) * tiltedOutputPartition α P₂ snr ^ α) =
      Real.exp ((α - 1) * awgnDelta α snr) *
        (t * tiltedOutputPartition α P₁ snr ^ α + (1 - t) * tiltedOutputPartition α P₂ snr ^ α)
      by ring]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  obtain ⟨hS, θ₁, θ₂, g₁, g₂, y₀, hθ₁, hθ₂, hθ_sum, hg₁_nn, hg₂_nn, hc1, hc2, hy₀,
    hlin_int, hcomb_int, hlin_one, hcomb_eq⟩ :=
    exists_normalized_mixture_rpow_data hα0 hsnr hne hfin₁ hfin₂ ht0 ht1
  let p : ℝ := 1 / α
  have hp0 : 0 < p := one_div_pos.mpr hα0
  have hp1 : p < 1 := (div_lt_one hα0).mpr hα1
  have hconc := Real.strictConcaveOn_rpow hp0 hp1
  let diff : ℝ → ℝ := fun y ↦
    (θ₁ * g₁ y + θ₂ * g₂ y) ^ p - (θ₁ * g₁ y ^ p + θ₂ * g₂ y ^ p)
  have hdiff_cont : Continuous diff :=
    (((continuous_const.mul hc1).add (continuous_const.mul hc2)).rpow_const fun _ ↦
      Or.inr hp0.le).sub
      ((continuous_const.mul (hc1.rpow_const fun _ ↦ Or.inr hp0.le)).add
        (continuous_const.mul (hc2.rpow_const fun _ ↦ Or.inr hp0.le)))
  have hint_pos : 0 < ∫ y, diff y :=
    integral_pos_of_continuous_nonneg_exists_pos hdiff_cont
      (fun y ↦ sub_nonneg.mpr (hconc.concaveOn.2 (hg₁_nn y) (hg₂_nn y) hθ₁.le hθ₂.le hθ_sum))
      (hcomb_int.sub hlin_int)
      ⟨y₀, sub_pos.mpr (hconc.2 (hg₁_nn y₀) (hg₂_nn y₀) hy₀ hθ₁ hθ₂ hθ_sum)⟩
  have hint_eq : ∫ y, diff y = tiltedOutputPartition α Pt snr /
      (t * tiltedOutputPartition α P₁ snr ^ α +
        (1 - t) * tiltedOutputPartition α P₂ snr ^ α) ^ p - 1 := by
    dsimp only [diff, p]
    rw [integral_sub hcomb_int hlin_int, hcomb_eq, hlin_one]
  have hSp_lt := (one_lt_div (Real.rpow_pos_of_pos hS _)).mp (sub_pos.mp (hint_eq ▸ hint_pos))
  calc t * tiltedOutputPartition α P₁ snr ^ α + (1 - t) * tiltedOutputPartition α P₂ snr ^ α
      = ((t * tiltedOutputPartition α P₁ snr ^ α +
          (1 - t) * tiltedOutputPartition α P₂ snr ^ α) ^ p) ^ α := by
        dsimp [p]; rw [← Real.rpow_mul hS.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    _ < tiltedOutputPartition α Pt snr ^ α :=
        Real.rpow_lt_rpow (Real.rpow_pos_of_pos hS _).le hSp_lt hα0

/-- Proposition 3(b) (`\label{prop:ConcConv}`, `ArXiv_Revision_v2.tex:562`): for $0 < \alpha < 1$
and $\mathrm{snr} > 0$, $\zeta_\alpha(\cdot; \mathrm{snr})$ is unconditionally strictly convex
across all Borel probability measures on $\mathbb{R}$. -/
theorem awgnZetaReal_strictConvex_of_lt_one {α snr t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hsnr : 0 < snr) {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hne : P₁ ≠ P₂) (ht0 : 0 < t) (ht1 : t < 1) :
    awgnZetaReal α (ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂) snr <
      t * awgnZetaReal α P₁ snr + (1 - t) * awgnZetaReal α P₂ snr := by
  let Pt := ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂
  have _ : IsProbabilityMeasure Pt := isProbabilityMeasure_smul_add_smul ht0.le ht1.le
  have hfin₁ : HasTiltedOutputPDF α P₁ snr := hasTiltedOutputPDF_of_lt_one P₁ hα0 hα1 hsnr
  have hfin₂ : HasTiltedOutputPDF α P₂ snr := hasTiltedOutputPDF_of_lt_one P₂ hα0 hα1 hsnr
  have hfin_t : HasTiltedOutputPDF α Pt snr := hasTiltedOutputPDF_of_lt_one Pt hα0 hα1 hsnr
  rw [awgnZetaReal_eq_mul_tiltedOutputPartition_rpow P₁ hα0 hα1.ne hsnr hfin₁,
    awgnZetaReal_eq_mul_tiltedOutputPartition_rpow P₂ hα0 hα1.ne hsnr hfin₂,
    awgnZetaReal_eq_mul_tiltedOutputPartition_rpow Pt hα0 hα1.ne hsnr hfin_t,
    show t * (Real.exp ((α - 1) * awgnDelta α snr) * tiltedOutputPartition α P₁ snr ^ α) +
        (1 - t) * (Real.exp ((α - 1) * awgnDelta α snr) * tiltedOutputPartition α P₂ snr ^ α) =
      Real.exp ((α - 1) * awgnDelta α snr) *
        (t * tiltedOutputPartition α P₁ snr ^ α + (1 - t) * tiltedOutputPartition α P₂ snr ^ α)
      by ring]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  obtain ⟨hS, θ₁, θ₂, g₁, g₂, y₀, hθ₁, hθ₂, hθ_sum, hg₁_nn, hg₂_nn, hc1, hc2, hy₀,
    hlin_int, hcomb_int, hlin_one, hcomb_eq⟩ :=
    exists_normalized_mixture_rpow_data hα0 hsnr hne hfin₁ hfin₂ ht0 ht1
  let p : ℝ := 1 / α
  have hp1 : 1 < p := one_lt_one_div hα0 hα1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hconv := strictConvexOn_rpow hp1
  let diff : ℝ → ℝ := fun y ↦
    (θ₁ * g₁ y ^ p + θ₂ * g₂ y ^ p) - (θ₁ * g₁ y + θ₂ * g₂ y) ^ p
  have hdiff_cont : Continuous diff :=
    ((continuous_const.mul (hc1.rpow_const fun _ ↦ Or.inr hp0.le)).add
      (continuous_const.mul (hc2.rpow_const fun _ ↦ Or.inr hp0.le))).sub
      (((continuous_const.mul hc1).add (continuous_const.mul hc2)).rpow_const fun _ ↦
        Or.inr hp0.le)
  have hint_pos : 0 < ∫ y, diff y :=
    integral_pos_of_continuous_nonneg_exists_pos hdiff_cont
      (fun y ↦ sub_nonneg.mpr (hconv.convexOn.2 (hg₁_nn y) (hg₂_nn y) hθ₁.le hθ₂.le hθ_sum))
      (hlin_int.sub hcomb_int)
      ⟨y₀, sub_pos.mpr (hconv.2 (hg₁_nn y₀) (hg₂_nn y₀) hy₀ hθ₁ hθ₂ hθ_sum)⟩
  have hint_eq : ∫ y, diff y = 1 - tiltedOutputPartition α Pt snr /
      (t * tiltedOutputPartition α P₁ snr ^ α +
        (1 - t) * tiltedOutputPartition α P₂ snr ^ α) ^ p := by
    dsimp only [diff, p]
    rw [integral_sub hlin_int hcomb_int, hlin_one, hcomb_eq]
  have hlt_Sp := (div_lt_one (Real.rpow_pos_of_pos hS _)).mp (sub_pos.mp (hint_eq ▸ hint_pos))
  calc tiltedOutputPartition α Pt snr ^ α
      < ((t * tiltedOutputPartition α P₁ snr ^ α +
          (1 - t) * tiltedOutputPartition α P₂ snr ^ α) ^ p) ^ α :=
        Real.rpow_lt_rpow hfin_t.2.le hlt_Sp hα0
    _ = t * tiltedOutputPartition α P₁ snr ^ α + (1 - t) * tiltedOutputPartition α P₂ snr ^ α := by
      dsimp [p]; rw [← Real.rpow_mul hS.le, one_div_mul_cancel hα0.ne', Real.rpow_one]

private lemma awgnZetaReal_pos_triple (α : ℝ) (P₁ P₂ : Measure ℝ) (snr t : ℝ) :
    0 < awgnZetaReal α P₁ snr ∧ 0 < awgnZetaReal α P₂ snr ∧
      0 < awgnZetaReal α (ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂) snr :=
  ⟨awgnZetaReal_pos α P₁ snr, awgnZetaReal_pos α P₂ snr, awgnZetaReal_pos α _ snr⟩

/-- Proposition 3 consequence (`\label{prop:ConcConv}`, `ArXiv_Revision_v2.tex:564`): for
$\alpha > 1$ and $\mathrm{snr} > 0$, the real $\alpha$-mutual information
$P \mapsto (I_\alpha(P; \mathrm{snr})).\mathrm{toReal}$ is strictly concave on the finiteness
domain $\mathcal{D}_\alpha$ of probability measures satisfying `HasTiltedOutputPDF α P snr`. -/
theorem awgnAlphaMI_toReal_strictConcave_of_one_lt {α snr t : ℝ} (hα1 : 1 < α) (hsnr : 0 < snr)
    {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (hne : P₁ ≠ P₂)
    (hfin₁ : HasTiltedOutputPDF α P₁ snr) (hfin₂ : HasTiltedOutputPDF α P₂ snr)
    (ht0 : 0 < t) (ht1 : t < 1) :
    t * (awgnAlphaMI α P₁ snr).toReal + (1 - t) * (awgnAlphaMI α P₂ snr).toReal <
      (awgnAlphaMI α (ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂) snr).toReal := by
  obtain ⟨hz₁, hz₂, _⟩ := awgnZetaReal_pos_triple α P₁ P₂ snr t
  have hcomb_pos : 0 < t * awgnZetaReal α P₁ snr + (1 - t) * awgnZetaReal α P₂ snr :=
    add_pos (mul_pos ht0 hz₁) (mul_pos (sub_pos.mpr ht1) hz₂)
  have hzeta_lt := awgnZetaReal_strictConcave_of_one_lt hα1 hsnr hne hfin₁ hfin₂ ht0 ht1
  have hlog_lt : t * Real.log (awgnZetaReal α P₁ snr) +
      (1 - t) * Real.log (awgnZetaReal α P₂ snr) <
      Real.log (awgnZetaReal α (ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂) snr) :=
    (strictConcaveOn_log_Ioi.concaveOn.2 hz₁ hz₂ ht0.le (sub_pos.mpr ht1).le (by ring)).trans_lt
      (Real.log_lt_log hcomb_pos hzeta_lt)
  simp only [awgnZetaReal_def, Real.log_exp] at hlog_lt
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα1
  refine lt_of_mul_lt_mul_left ?_ hα_sub.le
  linarith

/-- `ℝ≥0∞` strict concavity of `awgnAlphaMI` for $\alpha > 1$ and $\mathrm{snr} > 0$ on probability
measures with finite $\alpha$-mutual information. -/
theorem awgnAlphaMI_strictConcave_of_one_lt {α snr t : ℝ} (hα1 : 1 < α) (hsnr : 0 < snr)
    {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (hne : P₁ ≠ P₂)
    (hfin₁ : awgnAlphaMI α P₁ snr < ∞) (hfin₂ : awgnAlphaMI α P₂ snr < ∞)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ENNReal.ofReal t * awgnAlphaMI α P₁ snr + ENNReal.ofReal (1 - t) * awgnAlphaMI α P₂ snr <
      awgnAlphaMI α (ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂) snr := by
  have hp₁ : HasTiltedOutputPDF α P₁ snr :=
    (hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top P₁ hα1 hsnr).mpr hfin₁
  have hp₂ : HasTiltedOutputPDF α P₂ snr :=
    (hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top P₂ hα1 hsnr).mpr hfin₂
  let Pt := ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂
  have _ : IsProbabilityMeasure Pt := isProbabilityMeasure_smul_add_smul ht0.le ht1.le
  have hpt : HasTiltedOutputPDF α Pt snr :=
    hasTiltedOutputPDF_smul_add_smul (zero_lt_one.trans hα1) hsnr ht0.le ht1.le hp₁ hp₂
  have hfin_t : awgnAlphaMI α Pt snr < ∞ :=
    (hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top Pt hα1 hsnr).mp hpt
  have hlt := awgnAlphaMI_toReal_strictConcave_of_one_lt hα1 hsnr hne hp₁ hp₂ ht0 ht1
  rw [← ENNReal.ofReal_toReal hfin₁.ne, ← ENNReal.ofReal_toReal hfin₂.ne,
    ← ENNReal.ofReal_toReal hfin_t.ne,
    ← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul (sub_pos.mpr ht1).le,
    ← ENNReal.ofReal_add (mul_nonneg ht0.le ENNReal.toReal_nonneg)
      (mul_nonneg (sub_pos.mpr ht1).le ENNReal.toReal_nonneg)]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (add_nonneg (mul_nonneg ht0.le ENNReal.toReal_nonneg)
      (mul_nonneg (sub_pos.mpr ht1).le ENNReal.toReal_nonneg))).mpr hlt

/-! ### Strict Concavity of the Ho–Verdú Functional $h_\alpha$ -/

/-- Ho–Verdú exponential $\alpha$-mutual information functional
$h_\alpha(\mathsf{X}; \mathrm{snr}) = \frac{1}{\alpha - 1}
\exp\left(\frac{\alpha - 1}{\alpha} I_\alpha(\mathsf{X}; \mathrm{snr})\right)$. -/
def hoAlphaFunctional (α : ℝ) (P : Measure ℝ) (snr : ℝ) : ℝ :=
  (α - 1)⁻¹ * Real.exp (((α - 1) / α) * (awgnAlphaMI α P snr).toReal)

theorem hoAlphaFunctional_def (α : ℝ) (P : Measure ℝ) (snr : ℝ) :
    hoAlphaFunctional α P snr =
      (α - 1)⁻¹ * Real.exp (((α - 1) / α) * (awgnAlphaMI α P snr).toReal) := by
  rfl

/-- Power relation $h_\alpha(\mathsf{X}; \mathrm{snr}) =
(\alpha - 1)^{-1} \zeta_\alpha(\mathsf{X}; \mathrm{snr})^{1/\alpha}$
(`ArXiv_Revision_v2.tex:572`). -/
theorem hoAlphaFunctional_eq_mul_awgnZetaReal_rpow (α : ℝ) (P : Measure ℝ) (snr : ℝ) :
    hoAlphaFunctional α P snr = (α - 1)⁻¹ * awgnZetaReal α P snr ^ (1 / α) := by
  rw [hoAlphaFunctional_def, awgnZetaReal_def, ← Real.exp_mul]
  congr 2
  ring

/-- For $\alpha > 1$ and $\mathrm{snr} > 0$, `hoAlphaFunctional α · snr` is strictly concave on
probability measures satisfying `HasTiltedOutputPDF α P snr`. -/
theorem hoAlphaFunctional_strictConcave_of_one_lt {α snr t : ℝ} (hα1 : 1 < α) (hsnr : 0 < snr)
    {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (hne : P₁ ≠ P₂)
    (hfin₁ : HasTiltedOutputPDF α P₁ snr) (hfin₂ : HasTiltedOutputPDF α P₂ snr)
    (ht0 : 0 < t) (ht1 : t < 1) :
    t * hoAlphaFunctional α P₁ snr + (1 - t) * hoAlphaFunctional α P₂ snr <
      hoAlphaFunctional α (ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂) snr := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  obtain ⟨hz₁, hz₂, _⟩ := awgnZetaReal_pos_triple α P₁ P₂ snr t
  have hcomb_pos : 0 < t * awgnZetaReal α P₁ snr + (1 - t) * awgnZetaReal α P₂ snr :=
    add_pos (mul_pos ht0 hz₁) (mul_pos (sub_pos.mpr ht1) hz₂)
  have hzeta_lt := awgnZetaReal_strictConcave_of_one_lt hα1 hsnr hne hfin₁ hfin₂ ht0 ht1
  have hrpow_conc :=
    (Real.strictConcaveOn_rpow (one_div_pos.mpr hα0) ((div_lt_one hα0).mpr hα1)).concaveOn
  have hrpow_lt := (hrpow_conc.2 hz₁.le hz₂.le ht0.le (sub_pos.mpr ht1).le (by ring)).trans_lt
    (Real.rpow_lt_rpow hcomb_pos.le hzeta_lt (one_div_pos.mpr hα0))
  rw [hoAlphaFunctional_eq_mul_awgnZetaReal_rpow, hoAlphaFunctional_eq_mul_awgnZetaReal_rpow,
    hoAlphaFunctional_eq_mul_awgnZetaReal_rpow, ← mul_assoc, ← mul_assoc,
    mul_comm t (α - 1)⁻¹, mul_comm (1 - t) (α - 1)⁻¹, mul_assoc, mul_assoc, ← mul_add]
  exact mul_lt_mul_of_pos_left hrpow_lt (inv_pos.mpr (sub_pos.mpr hα1))

/-- For $0 < \alpha < 1$ and $\mathrm{snr} > 0$, `hoAlphaFunctional α · snr` is unconditionally
strictly concave across all Borel probability measures on $\mathbb{R}$. -/
theorem hoAlphaFunctional_strictConcave_of_lt_one {α snr t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hsnr : 0 < snr) {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hne : P₁ ≠ P₂) (ht0 : 0 < t) (ht1 : t < 1) :
    t * hoAlphaFunctional α P₁ snr + (1 - t) * hoAlphaFunctional α P₂ snr <
      hoAlphaFunctional α (ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂) snr := by
  obtain ⟨hz₁, hz₂, hzt⟩ := awgnZetaReal_pos_triple α P₁ P₂ snr t
  have hzeta_lt := awgnZetaReal_strictConvex_of_lt_one hα0 hα1 hsnr hne ht0 ht1
  have hrpow_conv := (strictConvexOn_rpow (one_lt_one_div hα0 hα1)).convexOn
  have hrpow_lt := (Real.rpow_lt_rpow hzt.le hzeta_lt (one_div_pos.mpr hα0)).trans_le
    (hrpow_conv.2 hz₁.le hz₂.le ht0.le (sub_pos.mpr ht1).le (by ring))
  rw [hoAlphaFunctional_eq_mul_awgnZetaReal_rpow, hoAlphaFunctional_eq_mul_awgnZetaReal_rpow,
    hoAlphaFunctional_eq_mul_awgnZetaReal_rpow, ← mul_assoc, ← mul_assoc,
    mul_comm t (α - 1)⁻¹, mul_comm (1 - t) (α - 1)⁻¹, mul_assoc, mul_assoc, ← mul_add]
  exact mul_lt_mul_of_neg_left hrpow_lt (inv_lt_zero.mpr (sub_neg.mpr hα1))

/-- Unified Remark (`ArXiv_Revision_v2.tex:570-574`): for all $\alpha \in (0, 1) \cup (1, \infty)$
and $\mathrm{snr} > 0$, `hoAlphaFunctional α · snr` is strictly concave on probability measures
satisfying `HasTiltedOutputPDF α P snr` (which holds automatically when $0 < \alpha < 1$). -/
theorem hoAlphaFunctional_strictConcave {α snr t : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hsnr : 0 < snr) {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hne : P₁ ≠ P₂) (hfin₁ : HasTiltedOutputPDF α P₁ snr) (hfin₂ : HasTiltedOutputPDF α P₂ snr)
    (ht0 : 0 < t) (ht1 : t < 1) :
    t * hoAlphaFunctional α P₁ snr + (1 - t) * hoAlphaFunctional α P₂ snr <
      hoAlphaFunctional α (ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂) snr := by
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · exact hoAlphaFunctional_strictConcave_of_lt_one hα0 hlt hsnr hne ht0 ht1
  · exact hoAlphaFunctional_strictConcave_of_one_lt hgt hsnr hne hfin₁ hfin₂ ht0 ht1

end

end Papers.arxiv_2604_10922
