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

import PaperLib.Statistics.Bayesian.TweedieFreeEnergy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Generalized Brown Identity, $\alpha$-I-MMSE, and Generalized de Bruijn (`arXiv:2604.10922v3`)

Tilted output finiteness propagation across signal-to-noise ratios, Tweedie and
Hatsell–Nolte–Robbins conditional-variance score identities, the generalized Brown identity and
$\alpha$-MMSE upper bound, the Appendix J posterior squared residual identity, monotonicity, and
heat-equation partition differentiation, the differential and integral $\alpha$-I-MMSE
relationships, and the generalized de Bruijn and Rényi–Fisher identities for Milanian, Dytso, and
Cardone, *"$\alpha$-Mutual Information for the Gaussian Noise Channel"* (`arXiv:2604.10922v3`),
proved under standard Lean axioms. Both `densityFisherInfo_tiltedOutputPDF` and the
$\alpha$-I-MMSE theorems hold under `HasTiltedOutputPDF α P snr` alone, dropping
$\mathbb{E}[\mathsf{X}^2] < \infty$.

## Main definitions

- `awgnTiltedResidual`: posterior squared residual
  $R_\alpha(y, \mathrm{snr}) =
  \mathbb{E}[(\mathsf{X} - \mathsf{Y})^2 \mid \mathsf{Y} = y; \alpha\,\mathrm{snr}]$.

## Main results

- `hasTiltedOutputPDF_of_hasTiltedOutputPDF`: propagation of `HasTiltedOutputPDF α P` across `snr`.
- `densityScore_awgnOutputPDF`, `integral_sub_sq_tiltedPosterior`,
  `hasDerivAt_densityScore_awgnOutputPDF`, `deriv_densityScore_awgnOutputPDF`,
  `awgnCondVar_eq_inv_add_deriv_densityScore`: Tweedie and Hatsell–Nolte–Robbins score identities.
- `hasDerivAt_tiltedOutputPDF`, `densityScore_tiltedOutputPDF`, `hasDerivAt_deriv_tiltedOutputPDF`,
  `deriv_deriv_tiltedOutputPDF`, `integrable_densityScore_sq_mul_tiltedOutputPDF`,
  `integrable_awgnCondVar_mul_tiltedOutputPDF`, `mmseAlphaENNReal_lt_top`,
  `mmseAlpha_eq_integral_awgnCondVar`, `mmseAlpha_eq_integral_tiltedOutputMeasure`,
  `densityFisherInfo_tiltedOutputPDF`, `mmseAlpha_le_inv_mul`: generalized Brown identity and
  tilted MMSE upper bound without $\mathbb{E}[\mathsf{X}^2] < \infty$.
- `hasDerivAt_tiltedOutputPartition`, `hasDerivAt_awgnAlphaMI`, `deriv_awgnAlphaMI`,
  `continuousOn_mmseAlpha`, `awgnAlphaMI_sub_eq_integral_mmseAlpha`: differential and integral
  $\alpha$-I-MMSE formulas without $\mathbb{E}[\mathsf{X}^2] < \infty$.
- `mul_densityFisherInfo_tiltedOutputPDF_eq_renyiFisherInfo`,
  `hasDerivAt_renyiDiffEntropy_awgnOutputPDF_first`, `deriv_renyiDiffEntropy_awgnOutputPDF_first`,
  `hasDerivAt_renyiDiffEntropy_awgnOutputPDF_second`,
  `deriv_renyiDiffEntropy_awgnOutputPDF_second`: Rényi–Fisher bridge and generalized de Bruijn.
- `integrable_tiltedOutputPDF_mul_awgnTiltedResidual`,
  `integral_tiltedOutputPDF_mul_awgnTiltedResidual`, `antitoneOn_awgnTiltedResidual`,
  `integrable_rpow_sub_one_mul_deriv_deriv_awgnOutputPDF`,
  `hasDerivAt_tiltedOutputPartition_eq_secondDeriv`,
  `hasDerivAt_tiltedOutputPartition_eq_residual`: Appendix J helper lemmas (`lem:residual`,
  `lem:residual-monotonicity`, `lem:heat-diff`).

## Source correspondence

- `theorem:GeneralizationBrown`, `cor:UBMMSE` (`ArXiv_Revision_v2.tex:669-768`).
- `thm:IMMSE`, `app:DerivativeMI` (`ArXiv_Revision_v2.tex:776-782`, `2015-2433`).
- `lem:residual`, `lem:residual-monotonicity`, `lem:heat-diff`
  (`ArXiv_Revision_v2.tex:2029-2204`).
- `sec:DeBruijnIdentity` (`ArXiv_Revision_v2.tex:845-892`).
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

/-! ### Propagation of `HasTiltedOutputPDF` Across Signal-to-Noise Ratios -/

private lemma inv_sqrt_two_pi_inv_eq {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    (Real.sqrt (2 * Real.pi * s₂⁻¹))⁻¹ =
      Real.sqrt (s₂ / s₁) * (Real.sqrt (2 * Real.pi * s₁⁻¹))⁻¹ := by
  rw [Real.sqrt_div hs₂.le, Real.sqrt_mul Real.two_pi_pos.le, Real.sqrt_mul Real.two_pi_pos.le,
    Real.sqrt_inv, Real.sqrt_inv, mul_inv, mul_inv, inv_inv, inv_inv]
  field_simp [(Real.sqrt_pos.mpr Real.two_pi_pos).ne', (Real.sqrt_pos.mpr hs₁).ne',
    (Real.sqrt_pos.mpr hs₂).ne']

private lemma gaussianPDFReal_inv_le_sqrt_div_mul {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂)
    (x y : ℝ) : gaussianPDFReal x (Real.toNNReal s₂⁻¹) y ≤
      Real.sqrt (s₂ / s₁) * gaussianPDFReal x (Real.toNNReal s₁⁻¹) y := by
  have hs₂ : 0 < s₂ := hs₁.trans_le hle; rw [gaussianPDFReal_toNNReal_of_pos (inv_pos.mpr hs₂),
    gaussianPDFReal_toNNReal_of_pos (inv_pos.mpr hs₁), inv_sqrt_two_pi_inv_eq hs₁ hs₂,
    mul_assoc (Real.sqrt (s₂ / s₁))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by positivity)) (by positivity)
  rw [show -(y - x) ^ 2 / (2 * s₂⁻¹) = -s₂ * (y - x) ^ 2 / 2 by field_simp [hs₂.ne'],
    show -(y - x) ^ 2 / (2 * s₁⁻¹) = -s₁ * (y - x) ^ 2 / 2 by field_simp [hs₁.ne']]
  nlinarith [sq_nonneg (y - x)]

private lemma awgnOutputPDF_le_sqrt_div_mul (P : Measure ℝ) [IsProbabilityMeasure P]
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) (y : ℝ) :
    awgnOutputPDF P s₂ y ≤ Real.sqrt (s₂ / s₁) * awgnOutputPDF P s₁ y := by
  rw [awgnOutputPDF_def, awgnOutputPDF_def, gaussianSmoothedPDF_def, gaussianSmoothedPDF_def,
    ← integral_const_mul]
  exact integral_mono (integrable_gaussianPDFReal_left P (inv_pos.mpr (hs₁.trans_le hle)) y)
    ((integrable_gaussianPDFReal_left P (inv_pos.mpr hs₁) y).const_mul _)
    fun x ↦ gaussianPDFReal_inv_le_sqrt_div_mul hs₁ hle x y

private lemma continuous_awgnOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P] {s : ℝ}
    (hs : 0 < s) : Continuous (awgnOutputPDF P s) := by
  rw [funext (awgnOutputPDF_def P s)]; exact continuous_iff_continuousAt.mpr fun y ↦
    (hasDerivAt_gaussianSmoothedPDF P (inv_pos.mpr hs) y).continuousAt

/-- Existence of `HasTiltedOutputPDF α P` propagates between all positive `snr₁, snr₂ > 0`. -/
theorem hasTiltedOutputPDF_of_hasTiltedOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr₁ snr₂ : ℝ} (hα : 0 < α) (hsnr₁ : 0 < snr₁) (hsnr₂ : 0 < snr₂)
    (hfin : HasTiltedOutputPDF α P snr₁) : HasTiltedOutputPDF α P snr₂ := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · exact hasTiltedOutputPDF_of_lt_one P hα hlt hsnr₂
  · exact hasTiltedOutputPDF_one P hsnr₂
  · rcases le_total snr₂ snr₁ with hle | hle
    · rw [hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top P hgt hsnr₂]
      exact (awgnAlphaMI_mono_snr P hsnr₂ hle).trans_lt
        ((hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top P hgt hsnr₁).mp hfin)
    · rw [hasTiltedOutputPDF_iff_integrable P (mul_pos hα hsnr₂)]
      have ht₁ : 0 < α * snr₁ := mul_pos hα hsnr₁; have ht₂ : 0 < α * snr₂ := mul_pos hα hsnr₂
      refine (hfin.1.const_mul (Real.sqrt ((α * snr₂) / (α * snr₁)) ^ (1 / α))).mono'
        (((continuous_awgnOutputPDF P ht₂).measurable.pow_const (1 / α)).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      have hnn₂ : 0 ≤ awgnOutputPDF P (α * snr₂) y := by
        rw [awgnOutputPDF_def]; exact (gaussianSmoothedPDF_pos P (inv_pos.mpr ht₂) y).le
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn₂ _), ← Real.mul_rpow (by positivity) (by
        rw [awgnOutputPDF_def]; exact (gaussianSmoothedPDF_pos P (inv_pos.mpr ht₁) y).le)]
      exact Real.rpow_le_rpow hnn₂
        (awgnOutputPDF_le_sqrt_div_mul P ht₁ (mul_le_mul_of_nonneg_left hle hα.le) y)
        (one_div_nonneg.mpr hα.le)

/-! ### Tweedie's Score Formula and Conditional Variance Identities -/

private lemma awgnOutputPDF_pos (P : Measure ℝ) [IsProbabilityMeasure P] {t : ℝ} (ht : 0 < t)
    (y : ℝ) : 0 < awgnOutputPDF P t y := by
  rw [awgnOutputPDF_def]; exact gaussianSmoothedPDF_pos P (inv_pos.mpr ht) y

private lemma hasDerivAt_awgnOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P] {t : ℝ}
    (ht : 0 < t) (y : ℝ) : HasDerivAt (awgnOutputPDF P t)
      (∫ x, t * (x - y) * gaussianPDFReal x (Real.toNNReal t⁻¹) y ∂P) y := by
  rw [funext (awgnOutputPDF_def P t)]; exact (hasDerivAt_gaussianSmoothedPDF P (inv_pos.mpr ht) y)
    |>.congr_deriv (integral_congr_ae (ae_of_all _ fun _ ↦ by field_simp [ht.ne']))

private lemma integral_tiltedPosterior_eq_div_awgnOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P]
    {t : ℝ} (ht : 0 < t) (y : ℝ) (g : ℝ → ℝ) : ∫ x, g x ∂tiltedPosterior P t (t * y) =
      (∫ x, g x * gaussianPDFReal x (Real.toNNReal t⁻¹) y ∂P) / awgnOutputPDF P t y := by
  have hinv : 0 < t⁻¹ := inv_pos.mpr ht
  have hφ_pos := gaussianPDFReal_pos 0 (Real.toNNReal t⁻¹) y (Real.toNNReal_pos.mpr hinv).ne'
  have hZ_pos := tiltedPartitionZ_pos_of_pos P ht (t * y)
  have hker : ∀ x : ℝ, gaussianPDFReal x (Real.toNNReal t⁻¹) y =
      gaussianPDFReal 0 (Real.toNNReal t⁻¹) y * Real.exp (t * y * x - t * x ^ 2 / 2) := fun x ↦ by
    rw [gaussianPDFReal_toNNReal_of_pos hinv x y, gaussianPDFReal_toNNReal_of_pos hinv 0 y,
      sub_zero, mul_assoc ((Real.sqrt _)⁻¹), ← Real.exp_add]; congr 2; field_simp [ht.ne']; ring
  rw [tiltedPosterior_def, MeasureTheory.integral_tilted, ← tiltedPartitionZ_def,
    show awgnOutputPDF P t y = gaussianPDFReal 0 (Real.toNNReal t⁻¹) y *
      tiltedPartitionZ P t (t * y) by
      rw [awgnOutputPDF_def, gaussianSmoothedPDF_eq_mul_tiltedPartitionZ P hinv y, inv_inv,
        div_inv_eq_mul, mul_comm y t], ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, hker x]; field_simp [hφ_pos.ne', hZ_pos.ne']

private lemma integrable_id_and_sub_sq_tiltedPosterior (P : Measure ℝ) [IsProbabilityMeasure P]
    {t : ℝ} (ht : 0 < t) (y c : ℝ) : Integrable (fun x : ℝ ↦ x) (tiltedPosterior P t (t * y)) ∧
      Integrable (fun x : ℝ ↦ (x - c) ^ 2) (tiltedPosterior P t (t * y)) := by
  let _ : IsProbabilityMeasure (tiltedPosterior P t (t * y)) :=
    isProbabilityMeasure_tiltedPosterior P ht (t * y)
  have hint1 : Integrable (fun x : ℝ ↦ x) (tiltedPosterior P t (t * y)) := by
    rw [tiltedPosterior_def, MeasureTheory.integrable_tilted_iff (integrable_exp_tilted P ht _)]
    simpa [mul_comm] using integrable_mul_exp_tilted P ht (t * y)
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (tiltedPosterior P t (t * y)) := by
    rw [tiltedPosterior_def, MeasureTheory.integrable_tilted_iff (integrable_exp_tilted P ht _)]
    simpa [mul_comm] using integrable_pow_mul_exp_tilted P ht (t * y) 2
  refine ⟨hint1, ?_⟩; rw [show (fun x : ℝ ↦ (x - c) ^ 2) = fun x ↦ x ^ 2 - 2 * c * x + c ^ 2 by
    ext x; ring]; exact (hint2.sub (hint1.const_mul _)).add (integrable_const _)

/-- Tweedie's formula for `awgnOutputPDF`. -/
theorem densityScore_awgnOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P] {t : ℝ} (ht : 0 < t)
    (y : ℝ) : densityScore (awgnOutputPDF P t) y = t * (tiltedPosteriorMean P t (t * y) - y) := by
  have hinv : 0 < t⁻¹ := inv_pos.mpr ht
  rw [funext (awgnOutputPDF_def P t), densityScore_eq_deriv_div
    (hasDerivAt_gaussianSmoothedPDF P hinv y).differentiableAt (gaussianSmoothedPDF_pos P hinv y),
    deriv_gaussianSmoothedPDF_div_eq P hinv y, inv_inv, div_inv_eq_mul, div_inv_eq_mul,
    mul_comm y t, mul_comm _ t]

/-- Posterior second-moment decomposition around $y$. -/
theorem integral_sub_sq_tiltedPosterior (P : Measure ℝ) [IsProbabilityMeasure P] {t : ℝ}
    (ht : 0 < t) (y : ℝ) : ∫ x, (x - y) ^ 2 ∂tiltedPosterior P t (t * y) =
      awgnCondVar P t y + (t ^ 2)⁻¹ * densityScore (awgnOutputPDF P t) y ^ 2 := by
  let _ : IsProbabilityMeasure (tiltedPosterior P t (t * y)) :=
    isProbabilityMeasure_tiltedPosterior P ht (t * y)
  let m := tiltedPosteriorMean P t (t * y)
  obtain ⟨hint1, hvar_int⟩ := integrable_id_and_sub_sq_tiltedPosterior P ht y m
  have hcross_int : Integrable (fun x : ℝ ↦ 2 * (m - y) * (x - m))
      (tiltedPosterior P t (t * y)) := (hint1.sub (integrable_const _)).const_mul _
  have hsum_int : Integrable (fun x : ℝ ↦ (x - m) ^ 2 + 2 * (m - y) * (x - m))
      (tiltedPosterior P t (t * y)) := hvar_int.add hcross_int
  have hsplit : ∫ x, (x - y) ^ 2 ∂tiltedPosterior P t (t * y) =
      (∫ x, (x - m) ^ 2 ∂tiltedPosterior P t (t * y) +
        ∫ x, 2 * (m - y) * (x - m) ∂tiltedPosterior P t (t * y)) +
        ∫ _, (m - y) ^ 2 ∂tiltedPosterior P t (t * y) := by
    rw [show (fun x : ℝ ↦ (x - y) ^ 2) = fun x ↦
        ((x - m) ^ 2 + 2 * (m - y) * (x - m)) + (m - y) ^ 2 by ext x; ring,
      integral_add hsum_int (integrable_const _), integral_add hvar_int hcross_int]
  rw [hsplit, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sub hint1 (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_id_tiltedPosterior P t (t * y), sub_self, mul_zero, add_zero,
    ← awgnCondVar_def P t y, densityScore_awgnOutputPDF P ht y]; dsimp [m]; field_simp [ht.ne']

private lemma deriv_deriv_awgnOutputPDF_div_eq (P : Measure ℝ) [IsProbabilityMeasure P] {t : ℝ}
    (ht : 0 < t) (y : ℝ) : deriv (deriv (awgnOutputPDF P t)) y / awgnOutputPDF P t y =
      t ^ 2 * awgnCondVar P t y + densityScore (awgnOutputPDF P t) y ^ 2 - t := by
  let _ : IsProbabilityMeasure (tiltedPosterior P t (t * y)) :=
    isProbabilityMeasure_tiltedPosterior P ht (t * y)
  obtain ⟨_, hsub_int⟩ := integrable_id_and_sub_sq_tiltedPosterior P ht y y
  have hd2 : deriv (deriv (awgnOutputPDF P t)) y =
      ∫ x, (t ^ 2 * (x - y) ^ 2 - t) * gaussianPDFReal x (Real.toNNReal t⁻¹) y ∂P := by
    rw [congrFun (congrArg deriv (congrArg deriv (funext (awgnOutputPDF_def P t)))) y,
      deriv_deriv_gaussianSmoothedPDF P (inv_pos.mpr ht) y]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by field_simp [ht.ne']; ring)
  rw [hd2, ← integral_tiltedPosterior_eq_div_awgnOutputPDF P ht y,
    integral_sub (hsub_int.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul, integral_sub_sq_tiltedPosterior P ht y]; field_simp [ht.ne']

/-- Hatsell–Nolte / Robbins derivative identity (`HasDerivAt` form). -/
theorem hasDerivAt_densityScore_awgnOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P] {t : ℝ}
    (ht : 0 < t) (y : ℝ) :
    HasDerivAt (densityScore (awgnOutputPDF P t)) (t ^ 2 * awgnCondVar P t y - t) y := by
  have hinv : 0 < t⁻¹ := inv_pos.mpr ht
  have heq_f : awgnOutputPDF P t = gaussianSmoothedPDF P t⁻¹ := funext (awgnOutputPDF_def P t)
  have hf_pos : 0 < gaussianSmoothedPDF P t⁻¹ y := gaussianSmoothedPDF_pos P hinv y
  have hd1 := (hasDerivAt_gaussianSmoothedPDF P hinv y).congr_deriv
    (deriv_gaussianSmoothedPDF P hinv y).symm
  have hd2 := (hasDerivAt_deriv_gaussianSmoothedPDF P hinv y).congr_deriv
    (deriv_deriv_gaussianSmoothedPDF P hinv y).symm
  have hscore_eq : densityScore (awgnOutputPDF P t) =
      fun u ↦ deriv (gaussianSmoothedPDF P t⁻¹) u / gaussianSmoothedPDF P t⁻¹ u := funext fun u ↦ by
    rw [heq_f, densityScore_eq_deriv_div (hasDerivAt_gaussianSmoothedPDF P hinv u).differentiableAt
      (gaussianSmoothedPDF_pos P hinv u)]
  rw [hscore_eq]; refine (hd2.div hd1 hf_pos.ne').congr_deriv ?_
  rw [show (deriv (deriv (gaussianSmoothedPDF P t⁻¹)) y * gaussianSmoothedPDF P t⁻¹ y -
          deriv (gaussianSmoothedPDF P t⁻¹) y * deriv (gaussianSmoothedPDF P t⁻¹) y) /
        gaussianSmoothedPDF P t⁻¹ y ^ 2 =
      deriv (deriv (awgnOutputPDF P t)) y / awgnOutputPDF P t y -
        densityScore (awgnOutputPDF P t) y ^ 2 by
      rw [congrFun hscore_eq y, heq_f]; field_simp [hf_pos.ne'],
    deriv_deriv_awgnOutputPDF_div_eq P ht y]; ring

/-- Explicit `deriv` form of the Hatsell–Nolte / Robbins score-derivative identity. -/
theorem deriv_densityScore_awgnOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P] {t : ℝ}
    (ht : 0 < t) (y : ℝ) :
    deriv (densityScore (awgnOutputPDF P t)) y = t ^ 2 * awgnCondVar P t y - t :=
  (hasDerivAt_densityScore_awgnOutputPDF P ht y).deriv

/-- Conditional variance in terms of the derivative of the output score function. -/
theorem awgnCondVar_eq_inv_add_deriv_densityScore (P : Measure ℝ) [IsProbabilityMeasure P]
    {t : ℝ} (ht : 0 < t) (y : ℝ) :
    awgnCondVar P t y = t⁻¹ + (t ^ 2)⁻¹ * deriv (densityScore (awgnOutputPDF P t)) y := by
  rw [deriv_densityScore_awgnOutputPDF P ht y]; field_simp [ht.ne']; ring

/-! ### Generalized Brown's Identity and Tilted MMSE Upper Bound -/

/-- First spatial derivative of `tiltedOutputPDF`. -/
theorem hasDerivAt_tiltedOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) (y : ℝ) :
    HasDerivAt (tiltedOutputPDF α P snr)
      (α⁻¹ * densityScore (awgnOutputPDF P (α * snr)) y * tiltedOutputPDF α P snr y) y := by
  have ht : 0 < α * snr := mul_pos hα hsnr; have hf_pos := awgnOutputPDF_pos P ht y
  have hdf := (hasDerivAt_awgnOutputPDF P ht y).differentiableAt.hasDerivAt
  rw [funext (tiltedOutputPDF_def α P snr)]
  refine ((hdf.rpow_const (Or.inl hf_pos.ne')).div_const _).congr_deriv ?_
  dsimp only; rw [densityScore_eq_deriv_div hdf.differentiableAt hf_pos,
    Real.rpow_sub_one hf_pos.ne']; field_simp [hα.ne', hf_pos.ne', hfin.2.ne']

private lemma continuous_tiltedOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    Continuous (tiltedOutputPDF α P snr) := continuous_iff_continuousAt.mpr fun y ↦
  (hasDerivAt_tiltedOutputPDF P hα hsnr hfin y).continuousAt

/-- Tilted score scaling identity. -/
theorem densityScore_tiltedOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) (y : ℝ) :
    densityScore (tiltedOutputPDF α P snr) y =
      α⁻¹ * densityScore (awgnOutputPDF P (α * snr)) y := by
  have hd := hasDerivAt_tiltedOutputPDF P hα hsnr hfin y
  have hpos := hfin.tiltedOutputPDF_pos (mul_pos hα hsnr) y
  rw [densityScore_eq_deriv_div hd.differentiableAt hpos, hd.deriv,
    mul_div_cancel_right₀ _ hpos.ne']

/-- Second spatial derivative of `tiltedOutputPDF`. -/
theorem hasDerivAt_deriv_tiltedOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) (y : ℝ) :
    HasDerivAt (deriv (tiltedOutputPDF α P snr)) ((densityScore (tiltedOutputPDF α P snr) y ^ 2 +
        α * snr ^ 2 * awgnCondVar P (α * snr) y - snr) * tiltedOutputPDF α P snr y) y := by
  rw [show deriv (tiltedOutputPDF α P snr) = fun u ↦
      (α⁻¹ * densityScore (awgnOutputPDF P (α * snr)) u) * tiltedOutputPDF α P snr u from
    funext fun u ↦ (hasDerivAt_tiltedOutputPDF P hα hsnr hfin u).deriv]
  refine (((hasDerivAt_densityScore_awgnOutputPDF P (mul_pos hα hsnr) y).const_mul α⁻¹).mul
    (hasDerivAt_tiltedOutputPDF P hα hsnr hfin y)).congr_deriv ?_
  rw [densityScore_tiltedOutputPDF P hα hsnr hfin y]; field_simp [hα.ne']; ring

/-- Explicit `deriv` form of the second spatial derivative of `tiltedOutputPDF`. -/
theorem deriv_deriv_tiltedOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) (y : ℝ) :
    deriv (deriv (tiltedOutputPDF α P snr)) y = (densityScore (tiltedOutputPDF α P snr) y ^ 2 +
        α * snr ^ 2 * awgnCondVar P (α * snr) y - snr) * tiltedOutputPDF α P snr y :=
  (hasDerivAt_deriv_tiltedOutputPDF P hα hsnr hfin y).deriv

private lemma norm_hess_mul_gaussianPDFReal_le {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₀ / 2 ≤ t)
    (ht₂ : t ≤ 2 * t₀) (x y : ℝ) :
    ‖((y - x) ^ 2 / (t⁻¹) ^ 2 - 1 / t⁻¹) * gaussianPDFReal x (Real.toNNReal t⁻¹) y‖ ≤
      6 * t₀ * (Real.sqrt (2 * Real.pi * (2 * t₀)⁻¹))⁻¹ := by
  have ht : 0 < t := (by positivity : 0 < t₀ / 2).trans_le ht₁
  set u := t * (y - x) ^ 2 / 2; have hu_pos : 0 ≤ u := by dsimp [u]; positivity
  have h_u : u * Real.exp (-u) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u] : u ≤ Real.exp u)
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hrew : ((y - x) ^ 2 / (t⁻¹) ^ 2 - 1 / t⁻¹) * Real.exp (-(y - x) ^ 2 / (2 * t⁻¹)) =
      t * (2 * u - 1) * Real.exp (-u) := by
    dsimp [u]; rw [show -(y - x) ^ 2 / (2 * t⁻¹) = -(t * (y - x) ^ 2 / 2) by field_simp [ht.ne']]
    field_simp [ht.ne']
  have habs : |t * (2 * u - 1) * Real.exp (-u)| ≤ 6 * t₀ := by
    rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
    have h2u : |2 * u - 1| ≤ 2 * u + 1 := by cases abs_cases (2 * u - 1) <;> linarith
    have hle1 : |2 * u - 1| * Real.exp (-u) ≤ 3 := by
      linarith [mul_le_mul_of_nonneg_right h2u (Real.exp_pos (-u)).le]
    nlinarith [Real.exp_pos (-u)]
  have hpre : (Real.sqrt (2 * Real.pi * t⁻¹))⁻¹ ≤ (Real.sqrt (2 * Real.pi * (2 * t₀)⁻¹))⁻¹ :=
    inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ht₂) Real.two_pi_pos.le))
  rw [Real.norm_eq_abs, gaussianPDFReal_toNNReal_of_pos (inv_pos.mpr ht), mul_left_comm, hrew,
    abs_mul, abs_of_pos (by positivity)]
  exact (mul_le_mul hpre habs (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma continuous_deriv_deriv_awgnOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P]
    {t : ℝ} (ht : 0 < t) : Continuous (deriv (deriv (awgnOutputPDF P t))) := by
  have hinv : 0 < t⁻¹ := inv_pos.mpr ht
  rw [funext (awgnOutputPDF_def P t)]; refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  let F : ℝ → ℝ → ℝ := fun u x ↦
    ((u - x) ^ 2 / (t⁻¹) ^ 2 - 1 / t⁻¹) * gaussianPDFReal x (Real.toNNReal t⁻¹) u
  let C : ℝ := 6 * t * (Real.sqrt (2 * Real.pi * (2 * t)⁻¹))⁻¹
  have hcF : ∀ u, Continuous (F u) := fun u ↦ by
    dsimp [F]; simp only [gaussianPDFReal_def]; fun_prop (disch := positivity)
  have hcFx : ∀ x, Continuous (fun u ↦ F u x) := fun x ↦ by
    dsimp [F]; simp only [gaussianPDFReal_def]; fun_prop (disch := positivity)
  have hlim := tendsto_integral_filter_of_dominated_convergence (F := F) (fun _ : ℝ ↦ C)
    (Eventually.of_forall fun u ↦ (hcF u).measurable.aestronglyMeasurable)
    (Eventually.of_forall fun u ↦ ae_of_all P fun x ↦
      norm_hess_mul_gaussianPDFReal_le ht (by linarith) (by linarith) x u)
    (integrable_const C) (ae_of_all P fun x ↦ (hcFx x).tendsto y)
  have heq : ∀ u, deriv (deriv (gaussianSmoothedPDF P t⁻¹)) u = ∫ x, F u x ∂P :=
    fun u ↦ deriv_deriv_gaussianSmoothedPDF P hinv u
  exact ((heq y).symm ▸ hlim).congr' (Eventually.of_forall fun u ↦ (heq u).symm)

private lemma continuous_awgnCondVar (P : Measure ℝ) [IsProbabilityMeasure P] {t : ℝ}
    (ht : 0 < t) : Continuous (awgnCondVar P t) := by
  have hc_score : Continuous (densityScore (awgnOutputPDF P t)) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_densityScore_awgnOutputPDF P ht y).continuousAt
  rw [show awgnCondVar P t = fun y ↦ (t ^ 2)⁻¹ *
      (deriv (deriv (awgnOutputPDF P t)) y / awgnOutputPDF P t y -
        densityScore (awgnOutputPDF P t) y ^ 2 + t) from funext fun y ↦ by
    rw [deriv_deriv_awgnOutputPDF_div_eq P ht y]; field_simp [ht.ne']; ring]
  exact continuous_const.mul ((((continuous_deriv_deriv_awgnOutputPDF P ht).div
    (continuous_awgnOutputPDF P ht) fun y ↦ (awgnOutputPDF_pos P ht y).ne').sub
    (hc_score.pow 2)).add continuous_const)

private lemma intervalIntegral_le_integral_nonneg {g : ℝ → ℝ} (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : Integrable g volume) {a b : ℝ} (hab : a ≤ b) : ∫ y in a..b, g y ≤ ∫ y, g y := by
  rw [intervalIntegral.integral_of_le hab]; exact setIntegral_le_integral hg_int (ae_of_all _ hg_nn)

private lemma tendsto_intervalIntegral_symm_of_integrable {g : ℝ → ℝ}
    (hg_int : Integrable g volume) :
    Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, g y) atTop (𝓝 (∫ y, g y)) := by
  have hev : (fun R : ℝ ↦ ∫ y in (-R)..R, g y) =ᶠ[atTop]
      fun R ↦ ∫ y, (Set.Ioc (-R) R).indicator g y := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    rw [intervalIntegral.integral_of_le (by linarith), integral_indicator measurableSet_Ioc]
  rw [tendsto_congr' hev]; refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖g y‖)
    (Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ norm_indicator_le_norm_self _ _)
    hg_int.norm (ae_of_all _ fun y ↦ tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_gt_atTop |y|] with R hR
  exact (Set.indicator_of_mem (s := Set.Ioc (-R) R)
    ⟨by linarith [neg_abs_le y], (le_abs_self y).trans hR.le⟩ g).symm

private lemma integrable_and_integral_brown_sum (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    let h := tiltedOutputPDF α P snr
    let g := fun y ↦ (densityScore h y ^ 2 + α * snr ^ 2 * awgnCondVar P (α * snr) y) * h y
    Integrable g volume ∧ ∫ y, g y = snr := by
  intro h g; have ht : 0 < α * snr := mul_pos hα hsnr
  have hc_h : Continuous h := continuous_tiltedOutputPDF P hα hsnr hfin
  have hc_score : Continuous (densityScore h) := by
    rw [funext (densityScore_tiltedOutputPDF P hα hsnr hfin)]
    exact continuous_const.mul (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_densityScore_awgnOutputPDF P ht y).continuousAt)
  have hc_g : Continuous g :=
    ((hc_score.pow 2).add (continuous_const.mul (continuous_awgnCondVar P ht))).mul hc_h
  have hc_d2 : Continuous (deriv (deriv h)) := by
    rw [show deriv (deriv h) = fun y ↦ g y - snr * h y from funext fun y ↦ by
      rw [deriv_deriv_tiltedOutputPDF P hα hsnr hfin y]; dsimp [g]; ring]
    exact hc_g.sub (continuous_const.mul hc_h)
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ mul_nonneg
    (add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (awgnCondVar_nonneg P (α * snr) y)))
    (hfin.tiltedOutputPDF_pos ht y).le
  let H : ℝ → ℝ := fun R ↦ h R + h (-R); let H' : ℝ → ℝ := fun R ↦ deriv h R - deriv h (-R)
  have hc_H : Continuous H := hc_h.add (hc_h.comp continuous_neg)
  have hH_pos : ∀ R, 0 < H R := fun R ↦
    add_pos (hfin.tiltedOutputPDF_pos ht R) (hfin.tiltedOutputPDF_pos ht (-R))
  have hH_deriv : ∀ R, HasDerivAt H (H' R) R := fun R ↦
    ((hasDerivAt_tiltedOutputPDF P hα hsnr hfin R).differentiableAt.hasDerivAt.add
      ((hasDerivAt_tiltedOutputPDF P hα hsnr hfin (-R)).differentiableAt.hasDerivAt.comp R
        (hasDerivAt_neg R))).congr_deriv (by dsimp [H']; ring)
  have hc_H' : Continuous H' := by
    have hc_dh : Continuous (deriv h) := continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_deriv_tiltedOutputPDF P hα hsnr hfin y).continuousAt
    exact hc_dh.sub (hc_dh.comp continuous_neg)
  have hH'_eq : ∀ R : ℝ, H' R = (∫ y in (-R)..R, g y) - snr * (∫ y in (-R)..R, h y) := fun R ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := deriv h) (a := -R) (b := R)
      (fun y _ ↦ (hasDerivAt_deriv_tiltedOutputPDF P hα hsnr hfin y).differentiableAt.hasDerivAt)
      (hc_d2.intervalIntegrable _ _)
    have hsplit : ∫ y in (-R)..R, deriv (deriv h) y =
        (∫ y in (-R)..R, g y) - snr * (∫ y in (-R)..R, h y) := by
      rw [show deriv (deriv h) = fun y ↦ g y - snr * h y from funext fun y ↦ by
        rw [deriv_deriv_tiltedOutputPDF P hα hsnr hfin y]; dsimp [g]; ring,
        intervalIntegral.integral_sub (hc_g.intervalIntegrable _ _)
          ((hc_h.const_mul snr).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    linarith
  have hH_int : Integrable H volume :=
    hfin.integrable_tiltedOutputPDF.add hfin.integrable_tiltedOutputPDF.comp_neg
  have hH_int_two : ∫ R, H R = 2 := by
    rw [integral_add hfin.integrable_tiltedOutputPDF hfin.integrable_tiltedOutputPDF.comp_neg,
      integral_neg_eq_self h volume, hfin.integral_tiltedOutputPDF_eq_one]; norm_num
  have hG_mono : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ →
      ∫ y in (-r₁)..r₁, g y ≤ ∫ y in (-r₂)..r₂, g y := fun hr₁ hr₁₂ ↦ by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set hc_g.integrableOn_Ioc (ae_of_all _ hg_nn)
      (ae_of_all _ fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hG_le : ∀ R : ℝ, 0 ≤ R → ∫ y in (-R)..R, g y ≤ snr := by
    intro R₀ hR₀; by_contra hgt; push Not at hgt
    let δ : ℝ := (∫ y in (-R₀)..R₀, g y) - snr; have hδ : 0 < δ := sub_pos.mpr hgt
    have hH'_ge : ∀ r : ℝ, R₀ ≤ r → δ ≤ H' r := fun r hr ↦ by
      rw [hH'_eq r]
      have h2 := (intervalIntegral_le_integral_nonneg (fun y ↦ (hfin.tiltedOutputPDF_pos ht y).le)
        hfin.integrable_tiltedOutputPDF (by linarith : -r ≤ r)).trans_eq
        hfin.integral_tiltedOutputPDF_eq_one
      dsimp [δ]; linarith [hG_mono hR₀ hr, mul_le_mul_of_nonneg_left h2 hsnr.le]
    have hH_ge : ∀ r : ℝ, R₀ + 1 ≤ r → δ ≤ H r := fun r hr ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ hH_deriv u) (hc_H'.intervalIntegrable R₀ r)
      have hle := intervalIntegral.integral_mono_on (by linarith)
        (intervalIntegrable_const (μ := volume)) (hc_H'.intervalIntegrable R₀ r)
        fun u hu ↦ hH'_ge u hu.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith [hH_pos R₀, show δ * 1 ≤ (r - R₀) * δ by nlinarith]
    let a := R₀ + 1; let b := a + 3 / δ
    have hab : a ≤ b := by dsimp [b]; linarith [div_pos (by norm_num : (0 : ℝ) < 3) hδ]
    have hle := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ := volume))
      (hc_H.intervalIntegrable a b) fun r hr ↦ hH_ge r hr.1
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (b - a) * δ = 3 by dsimp [b]; field_simp [hδ.ne']; ring] at hle
    linarith [(intervalIntegral_le_integral_nonneg (fun r ↦ (hH_pos r).le) hH_int hab).trans_eq
      hH_int_two]
  have hg_int : Integrable g volume := by
    refine ⟨hc_g.measurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg_nn)).mpr ?_⟩
    let fn : ℕ → ℝ → ℝ≥0∞ := fun n ↦
      (Set.Ioc (-(n : ℝ)) (n : ℝ)).indicator (fun z ↦ ENNReal.ofReal (g z))
    have hm_fn : ∀ n, Measurable (fn n) := fun n ↦
      (ENNReal.measurable_ofReal.comp hc_g.measurable).indicator measurableSet_Ioc
    have hmono : Monotone fn := fun m n hmn y ↦ by
      by_cases hy : y ∈ Set.Ioc (-(m : ℝ)) (m : ℝ)
      · have hy' : y ∈ Set.Ioc (-(n : ℝ)) (n : ℝ) :=
          ⟨by linarith [hy.1, (Nat.cast_le (α := ℝ)).mpr hmn],
            by linarith [hy.2, (Nat.cast_le (α := ℝ)).mpr hmn]⟩; simp [fn, hy, hy']
      · simp [fn, hy]
    have hsup : (fun y ↦ ⨆ n : ℕ, fn n y) = fun y ↦ ENNReal.ofReal (g y) := by
      ext y; refine le_antisymm (iSup_le fun n ↦ Set.indicator_le_self _ _ y) ?_
      obtain ⟨n, hn⟩ := exists_nat_gt |y|; have hmem : y ∈ Set.Ioc (-(n : ℝ)) (n : ℝ) :=
        ⟨by linarith [neg_abs_le y], (le_abs_self y).trans hn.le⟩
      exact le_iSup_of_le n (by simp [fn, Set.indicator_of_mem hmem])
    rw [← hsup, lintegral_iSup hm_fn hmono]
    refine (iSup_le (a := ENNReal.ofReal snr) fun n ↦ ?_).trans_lt ENNReal.ofReal_lt_top
    rw [lintegral_indicator measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hc_g.integrableOn_Ioc (ae_of_all _ hg_nn),
      ← intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n] : -(n : ℝ) ≤ n)]
    exact ENNReal.ofReal_le_ofReal (hG_le n (Nat.cast_nonneg n))
  refine ⟨hg_int, ?_⟩; have hlim_H' : Tendsto H' atTop (𝓝 ((∫ y, g y) - snr)) := by
    rw [funext hH'_eq]; simpa [hfin.integral_tiltedOutputPDF_eq_one] using
      (tendsto_intervalIntegral_symm_of_integrable hg_int).sub
        ((tendsto_intervalIntegral_symm_of_integrable hfin.integrable_tiltedOutputPDF).const_mul _)
  have hle_snr : ∫ y, g y ≤ snr :=
    le_of_tendsto (tendsto_intervalIntegral_symm_of_integrable hg_int)
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦ hG_le R hR)
  by_contra hne; let ε : ℝ := (snr - ∫ y, g y) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith [lt_of_le_of_ne hle_snr hne]
  have hlt_neg : (∫ y, g y) - snr < -ε := by dsimp [ε] at hε ⊢; linarith
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (hlim_H'.eventually (Iio_mem_nhds hlt_neg))
  let R₁ : ℝ := R₀ + (H R₀ + 1) / ε; have hR₀₁ : R₀ ≤ R₁ := by
    dsimp [R₁]; linarith [div_pos (by linarith [hH_pos R₀] : 0 < H R₀ + 1) hε]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hH_deriv u) (hc_H'.intervalIntegrable R₀ R₁)
  have hle := intervalIntegral.integral_mono_on hR₀₁ (hc_H'.intervalIntegrable R₀ R₁)
    (intervalIntegrable_const (μ := volume)) fun u hu ↦ le_of_lt (hR₀ u hu.1)
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show (R₁ - R₀) * (-ε) = -(H R₀ + 1) by dsimp [R₁]; field_simp [hε.ne']; ring] at hle
  linarith [hH_pos R₁]

/-- Lebesgue integrability of the tilted Fisher-information integrand without moment hypotheses. -/
theorem integrable_densityScore_sq_mul_tiltedOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    Integrable (fun y ↦ densityScore (tiltedOutputPDF α P snr) y ^ 2 * tiltedOutputPDF α P snr y)
      volume := by
  have ht : 0 < α * snr := mul_pos hα hsnr
  obtain ⟨hg_int, _⟩ := integrable_and_integral_brown_sum P hα hsnr hfin
  have hc_score : Continuous (densityScore (tiltedOutputPDF α P snr)) := by
    rw [funext (densityScore_tiltedOutputPDF P hα hsnr hfin)]
    exact continuous_const.mul (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_densityScore_awgnOutputPDF P ht y).continuousAt)
  refine hg_int.mono' (((hc_score.pow 2).mul (continuous_tiltedOutputPDF P hα hsnr hfin))
    |>.measurable.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  have hh_nn := (hfin.tiltedOutputPDF_pos ht y).le
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hh_nn), add_mul]; exact le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by positivity) (awgnCondVar_nonneg P (α * snr) y)) hh_nn)

/-- Lebesgue integrability of the tilted conditional-variance integrand without moments. -/
theorem integrable_awgnCondVar_mul_tiltedOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    Integrable (fun y ↦ awgnCondVar P (α * snr) y * tiltedOutputPDF α P snr y) volume := by
  have ht : 0 < α * snr := mul_pos hα hsnr
  obtain ⟨hg_int, _⟩ := integrable_and_integral_brown_sum P hα hsnr hfin
  refine (hg_int.div_const (α * snr ^ 2)).mono'
    (((continuous_awgnCondVar P ht).mul (continuous_tiltedOutputPDF P hα hsnr hfin))
      |>.measurable.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  have hh_nn := (hfin.tiltedOutputPDF_pos ht y).le
  rw [Real.norm_of_nonneg (mul_nonneg (awgnCondVar_nonneg P (α * snr) y) hh_nn),
    le_div_iff₀ (by positivity : 0 < α * snr ^ 2), add_mul]
  have h0 := mul_nonneg (sq_nonneg (densityScore (tiltedOutputPDF α P snr) y)) hh_nn
  linarith [show awgnCondVar P (α * snr) y * tiltedOutputPDF α P snr y * (α * snr ^ 2) =
    α * snr ^ 2 * awgnCondVar P (α * snr) y * tiltedOutputPDF α P snr y by ring]

private lemma mmseAlphaENNReal_eq_ofReal_integral_awgnCondVar (P : Measure ℝ)
    [IsProbabilityMeasure P] {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr)
    (hfin : HasTiltedOutputPDF α P snr) : mmseAlphaENNReal α P snr =
      ENNReal.ofReal (∫ y, awgnCondVar P (α * snr) y * tiltedOutputPDF α P snr y) := by
  have ht : 0 < α * snr := mul_pos hα hsnr
  have hm_fy : Measurable (fun y ↦ ENNReal.ofReal (tiltedOutputPDF α P snr y)) :=
    ENNReal.measurable_ofReal.comp (continuous_tiltedOutputPDF P hα hsnr hfin).measurable
  have hm_var : Measurable (fun y ↦ ENNReal.ofReal (awgnCondVar P (α * snr) y)) :=
    ENNReal.measurable_ofReal.comp (continuous_awgnCondVar P ht).measurable
  rw [mmseAlphaENNReal_eq_lintegral_awgnCondVar P ht, tiltedOutputMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ hm_fy.aemeasurable hm_var.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal (integrable_awgnCondVar_mul_tiltedOutputPDF P hα hsnr hfin)
      (ae_of_all _ fun y ↦
        mul_nonneg (awgnCondVar_nonneg P _ y) (hfin.tiltedOutputPDF_pos ht y).le)]
  exact lintegral_congr fun y ↦ by
    dsimp only [Pi.mul_apply]; rw [mul_comm, ENNReal.ofReal_mul (awgnCondVar_nonneg P _ y)]

/-- Finiteness of `mmseAlphaENNReal α P snr` under `HasTiltedOutputPDF α P snr` alone. -/
theorem mmseAlphaENNReal_lt_top (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    mmseAlphaENNReal α P snr < ∞ := by
  rw [mmseAlphaENNReal_eq_ofReal_integral_awgnCondVar P hα hsnr hfin]; exact ENNReal.ofReal_lt_top

/-- Lebesgue integral representation of `mmseAlpha` against `tiltedOutputPDF`. -/
theorem mmseAlpha_eq_integral_awgnCondVar (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    mmseAlpha α P snr = ∫ y, awgnCondVar P (α * snr) y * tiltedOutputPDF α P snr y := by
  rw [mmseAlpha_def, mmseAlphaENNReal_eq_ofReal_integral_awgnCondVar P hα hsnr hfin,
    ENNReal.toReal_ofReal (integral_nonneg fun y ↦ mul_nonneg (awgnCondVar_nonneg P (α * snr) y)
      (hfin.tiltedOutputPDF_pos (mul_pos hα hsnr) y).le)]

/-- Bochner integral representation of `mmseAlpha` under `tiltedOutputMeasure`. -/
theorem mmseAlpha_eq_integral_tiltedOutputMeasure (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    mmseAlpha α P snr = ∫ y, awgnCondVar P (α * snr) y ∂tiltedOutputMeasure α P snr := by
  have hm_fy : Measurable (fun y ↦ ENNReal.ofReal (tiltedOutputPDF α P snr y)) :=
    ENNReal.measurable_ofReal.comp (continuous_tiltedOutputPDF P hα hsnr hfin).measurable
  rw [mmseAlpha_eq_integral_awgnCondVar P hα hsnr hfin, tiltedOutputMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hm_fy (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hfin.tiltedOutputPDF_pos (mul_pos hα hsnr) y).le,
    mul_comm]

/-- Generalized Brown's identity (dropping $\mathbb{E}[\mathsf{X}^2] < \infty$). -/
theorem densityFisherInfo_tiltedOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    densityFisherInfo (tiltedOutputPDF α P snr) = snr - α * snr ^ 2 * mmseAlpha α P snr := by
  obtain ⟨_, hsum⟩ := integrable_and_integral_brown_sum P hα hsnr hfin
  have hint_J := integrable_densityScore_sq_mul_tiltedOutputPDF P hα hsnr hfin
  have hint_V := integrable_awgnCondVar_mul_tiltedOutputPDF P hα hsnr hfin
  rw [show (fun y ↦ (densityScore (tiltedOutputPDF α P snr) y ^ 2 +
        α * snr ^ 2 * awgnCondVar P (α * snr) y) * tiltedOutputPDF α P snr y) =
      fun y ↦ densityScore (tiltedOutputPDF α P snr) y ^ 2 * tiltedOutputPDF α P snr y +
        (α * snr ^ 2) * (awgnCondVar P (α * snr) y * tiltedOutputPDF α P snr y) by ext y; ring,
    integral_add hint_J (hint_V.const_mul _), integral_const_mul,
    ← densityFisherInfo_eq_integral_densityScore_sq,
    ← mmseAlpha_eq_integral_awgnCondVar P hα hsnr hfin] at hsum; linarith

/-- Non-parametric upper bound on `mmseAlpha`. -/
theorem mmseAlpha_le_inv_mul (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    mmseAlpha α P snr ≤ (α * snr)⁻¹ := by
  have hJ_nn : 0 ≤ densityFisherInfo (tiltedOutputPDF α P snr) := by
    rw [densityFisherInfo_eq_integral_densityScore_sq]; exact integral_nonneg fun y ↦
      mul_nonneg (sq_nonneg _) (hfin.tiltedOutputPDF_pos (mul_pos hα hsnr) y).le
  rw [densityFisherInfo_tiltedOutputPDF P hα hsnr hfin] at hJ_nn
  rw [← one_div, le_div_iff₀ (mul_pos hα hsnr)]; linarith [nonpos_of_mul_nonpos_right
    (by linarith : snr * (mmseAlpha α P snr * (α * snr) - 1) ≤ 0) hsnr]

/-! ### Differential and Integral $\alpha$-I-MMSE Relationships -/

private lemma rpow_mul_exp_neg_le_ceil_factorial {z p : ℝ} (hz : 0 ≤ z) (hp : 0 < p) :
    z ^ p * Real.exp (-z) ≤ 1 + ((Nat.ceil p).factorial : ℝ) := by
  let N := Nat.ceil p; rcases le_or_gt z 1 with hz1 | hz1
  · have hprod := mul_le_mul (Real.rpow_le_one hz hz1 hp.le)
      (Real.exp_le_one_iff.mpr (by linarith : -z ≤ 0)) (Real.exp_pos _).le zero_le_one
    linarith [show (0 : ℝ) ≤ (N.factorial : ℝ) by positivity]
  · have hpow := (Real.rpow_le_rpow_of_exponent_le hz1.le (Nat.le_ceil p)).trans_eq
      (Real.rpow_natCast z N)
    have hfac := (div_le_iff₀ (Nat.cast_pos.mpr N.factorial_pos)).mp
      (Real.pow_div_factorial_le_exp z hz N)
    linarith [show z ^ p * Real.exp (-z) ≤ (N.factorial : ℝ) from
      ((mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le)).trans_eq
        (by rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul])]

private noncomputable def gaussianMomentDomConst (α snr p : ℝ) : ℝ :=
  (α * snr / 8) ^ (-p) * (1 + ((Nat.ceil p).factorial : ℝ)) * Real.sqrt 8

private lemma gaussianMomentDomConst_pos {α snr p : ℝ} (hα : 0 < α) (hsnr : 0 < snr) :
    0 < gaussianMomentDomConst α snr p := by dsimp [gaussianMomentDomConst]; positivity

private lemma abs_rpow_mul_gaussianPDFReal_le {α snr γ p : ℝ} (hα : 0 < α) (hsnr : 0 < snr)
    (hγ₁ : snr / 2 ≤ γ) (hγ₂ : γ ≤ 2 * snr) (hp : 0 < p) (x y : ℝ) :
    |y - x| ^ (2 * p) * gaussianPDFReal x (Real.toNNReal (α * γ)⁻¹) y ≤
      gaussianMomentDomConst α snr p * gaussianPDFReal x (Real.toNNReal (α * (snr / 4))⁻¹) y := by
  have ht : 0 < α * γ := mul_pos hα ((by positivity : 0 < snr / 2).trans_le hγ₁)
  have ht₀ : 0 < α * (snr / 4) := by positivity
  let c : ℝ := α * snr / 8; have hc : 0 < c := by dsimp [c]; positivity
  let z : ℝ := c * (y - x) ^ 2; have hz : 0 ≤ z := by dsimp [z]; positivity
  have hrpow : |y - x| ^ (2 * p) = c ^ (-p) * z ^ p := by
    rw [Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs,
      show z ^ p = c ^ p * ((y - x) ^ 2) ^ p from Real.mul_rpow hc.le (sq_nonneg _),
      ← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]
  have hexp_le : Real.exp (-(y - x) ^ 2 / (2 * (α * γ)⁻¹)) ≤
      Real.exp (-z) * Real.exp (-(y - x) ^ 2 / (2 * (α * (snr / 4))⁻¹)) := by
    rw [← Real.exp_add, Real.exp_le_exp,
      show -(y - x) ^ 2 / (2 * (α * γ)⁻¹) = -(α * γ / 2) * (y - x) ^ 2 by field_simp [ht.ne'],
      show -z + -(y - x) ^ 2 / (2 * (α * (snr / 4))⁻¹) = -(α * snr / 4) * (y - x) ^ 2 by
        dsimp [z, c]; field_simp [ht₀.ne']; ring]
    nlinarith [sq_nonneg (y - x), show α * snr / 4 ≤ α * γ / 2 by nlinarith]
  have hpre_le : (Real.sqrt (2 * Real.pi * (α * γ)⁻¹))⁻¹ ≤
      Real.sqrt 8 * (Real.sqrt (2 * Real.pi * (α * (snr / 4))⁻¹))⁻¹ := by
    rw [inv_sqrt_two_pi_inv_eq ht₀ ht]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ((div_le_iff₀ ht₀).mpr (by nlinarith)))
      (by positivity)
  rw [gaussianPDFReal_toNNReal_of_pos (inv_pos.mpr ht),
    gaussianPDFReal_toNNReal_of_pos (inv_pos.mpr ht₀), hrpow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hpre_le hexp_le (Real.exp_pos _).le (by positivity))
    (by positivity)).trans ?_
  rw [show c ^ (-p) * z ^ p * ((Real.sqrt 8 * (Real.sqrt (2 * Real.pi * (α * (snr / 4))⁻¹))⁻¹) *
        (Real.exp (-z) * Real.exp (-(y - x) ^ 2 / (2 * (α * (snr / 4))⁻¹)))) =
      (c ^ (-p) * (z ^ p * Real.exp (-z)) * Real.sqrt 8) *
        ((Real.sqrt (2 * Real.pi * (α * (snr / 4))⁻¹))⁻¹ *
          Real.exp (-(y - x) ^ 2 / (2 * (α * (snr / 4))⁻¹))) by ring]
  dsimp [gaussianMomentDomConst, c]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_mul_exp_neg_le_ceil_factorial hz hp) (by positivity))
    (by positivity)) (by positivity)

private lemma integrable_sq_mul_awgnPDF (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr γ : ℝ} (hα : 0 < α) (hsnr : 0 < snr) (hγ₁ : snr / 2 ≤ γ) (hγ₂ : γ ≤ 2 * snr) (y : ℝ) :
    Integrable (fun x ↦ (y - x) ^ 2 * gaussianPDFReal x (Real.toNNReal (α * γ)⁻¹) y) P := by
  refine ((integrable_gaussianPDFReal_left P (inv_pos.mpr (by positivity : 0 < α * (snr / 4))) y)
    |>.const_mul (gaussianMomentDomConst α snr 1)).mono'
    (Continuous.measurable (by simp only [gaussianPDFReal_def]; fun_prop)).aestronglyMeasurable
    (ae_of_all P fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg _ _ _))]
  simpa [sq_abs] using abs_rpow_mul_gaussianPDFReal_le hα hsnr hγ₁ hγ₂ one_pos x y

private noncomputable def partitionDomSecondConst (α snr : ℝ) : ℝ :=
  Real.sqrt 8 ^ (1 / α - 1) * gaussianMomentDomConst α snr 1 +
    gaussianMomentDomConst α snr α ^ (1 / α)

private lemma rpow_sub_one_mul_integral_sq_le (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr γ : ℝ} (hα : 0 < α) (hsnr : 0 < snr) (hγ₁ : snr / 2 ≤ γ) (hγ₂ : γ ≤ 2 * snr) (y : ℝ) :
    awgnOutputPDF P (α * γ) y ^ (1 / α - 1) *
        (∫ x, (y - x) ^ 2 * gaussianPDFReal x (Real.toNNReal (α * γ)⁻¹) y ∂P) ≤
      partitionDomSecondConst α snr * awgnOutputPDF P (α * (snr / 4)) y ^ (1 / α) := by
  have ht : 0 < α * γ := mul_pos hα ((by positivity : 0 < snr / 2).trans_le hγ₁)
  have ht₀ : 0 < α * (snr / 4) := by positivity
  set fγ := awgnOutputPDF P (α * γ) y; set f₀ := awgnOutputPDF P (α * (snr / 4)) y
  set wγ := fun x : ℝ ↦ gaussianPDFReal x (Real.toNNReal (α * γ)⁻¹) y
  have hf_pos := awgnOutputPDF_pos P ht y; have hf₀_pos := awgnOutputPDF_pos P ht₀ y
  have hint_sq := integrable_sq_mul_awgnPDF P hα hsnr hγ₁ hγ₂ y; rcases le_or_gt α 1 with hα1 | hα1
  · have hf_le : fγ ≤ Real.sqrt 8 * f₀ :=
      (awgnOutputPDF_le_sqrt_div_mul P ht₀ (by nlinarith) y).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ((div_le_iff₀ ht₀).mpr (by nlinarith)))
          hf₀_pos.le)
    have hr_le : fγ ^ (1 / α - 1) ≤ Real.sqrt 8 ^ (1 / α - 1) * f₀ ^ (1 / α - 1) := by
      rw [← Real.mul_rpow (by positivity) hf₀_pos.le]
      exact Real.rpow_le_rpow hf_pos.le hf_le (sub_nonneg.mpr (one_le_one_div hα hα1))
    have hint_le : ∫ x, (y - x) ^ 2 * wγ x ∂P ≤ gaussianMomentDomConst α snr 1 * f₀ :=
      (integral_mono hint_sq ((integrable_gaussianPDFReal_left P (inv_pos.mpr ht₀) y).const_mul _)
        fun x ↦ by simpa [sq_abs] using abs_rpow_mul_gaussianPDFReal_le hα hsnr hγ₁ hγ₂ one_pos x y)
        |>.trans_eq (by rw [integral_const_mul, ← gaussianSmoothedPDF_def, ← awgnOutputPDF_def])
    have hprod := (mul_le_mul hr_le hint_le
      (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg _ _ _))
      (by positivity)).trans_eq (by
        rw [show (Real.sqrt 8 ^ (1 / α - 1) * f₀ ^ (1 / α - 1)) *
              (gaussianMomentDomConst α snr 1 * f₀) =
            (Real.sqrt 8 ^ (1 / α - 1) * gaussianMomentDomConst α snr 1) *
              (f₀ ^ (1 / α - 1) * f₀) by ring,
          Real.rpow_sub_one hf₀_pos.ne', div_mul_cancel₀ _ hf₀_pos.ne'])
    exact hprod.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (Real.rpow_nonneg (gaussianMomentDomConst_pos hα hsnr).le _)) (by positivity))
  · have hpq : α.HolderConjugate (α / (α - 1)) :=
      Real.holderConjugate_iff.mpr ⟨hα1, by field_simp [hα.ne', (sub_pos.mpr hα1).ne']; ring⟩
    let u : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((y - x) ^ 2 * wγ x ^ (1 / α))
    let v : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (wγ x ^ (1 - 1 / α))
    have hmu : Measurable u := by dsimp [u, wγ]; simp only [gaussianPDFReal_def]; fun_prop
    have hmv : Measurable v := by dsimp [v, wγ]; simp only [gaussianPDFReal_def]; fun_prop
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hmu.aemeasurable hmv.aemeasurable
    have huv : ∀ x, (u * v) x = ENNReal.ofReal ((y - x) ^ 2 * wγ x) := fun x ↦ by
      dsimp [u, v]
      have hw_pos := gaussianPDFReal_pos x _ y (Real.toNNReal_pos.mpr (inv_pos.mpr ht)).ne'
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add hw_pos,
        add_sub_cancel, Real.rpow_one]
    have hu_pow : ∀ x, u x ^ α = ENNReal.ofReal (|y - x| ^ (2 * α) * wγ x) := fun x ↦ by
      dsimp [u]; have hw_nn := gaussianPDFReal_nonneg x (Real.toNNReal (α * γ)⁻¹) y
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hα.le,
        Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hw_nn _), ← Real.rpow_mul hw_nn,
        one_div_mul_cancel hα.ne', Real.rpow_one, ← sq_abs, ← Real.rpow_two,
        ← Real.rpow_mul (abs_nonneg _)]
    have hv_pow : ∀ x, v x ^ (α / (α - 1)) = ENNReal.ofReal (wγ x) := fun x ↦ by
      dsimp [v]; have hw_nn := gaussianPDFReal_nonneg x (Real.toNNReal (α * γ)⁻¹) y
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hw_nn _)
        (div_nonneg hα.le (sub_nonneg.mpr hα1.le)), ← Real.rpow_mul hw_nn,
        show (1 - 1 / α) * (α / (α - 1)) = 1 by field_simp [hα.ne', (sub_pos.mpr hα1).ne'],
        Real.rpow_one]
    have hm_2a : AEStronglyMeasurable (fun x ↦ |y - x| ^ (2 * α) * wγ x) P :=
      (Continuous.measurable (by simp only [wγ, gaussianPDFReal_def]; fun_prop))
        |>.aestronglyMeasurable
    have hint_2a : Integrable (fun x ↦ |y - x| ^ (2 * α) * wγ x) P :=
      ((integrable_gaussianPDFReal_left P (inv_pos.mpr ht₀) y).const_mul
        (gaussianMomentDomConst α snr α)).mono' hm_2a (ae_of_all P fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))]
        exact abs_rpow_mul_gaussianPDFReal_le hα hsnr hγ₁ hγ₂ hα x y)
    have hnn_2a : 0 ≤ ∫ x, |y - x| ^ (2 * α) * wγ x ∂P :=
      integral_nonneg fun _ ↦ mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _)
    simp_rw [huv, hu_pow, hv_pow] at hhold; rw [← ofReal_integral_eq_lintegral_ofReal hint_sq
        (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg _ _ _)),
      ← ofReal_integral_eq_lintegral_ofReal hint_2a
        (ae_of_all _ fun _ ↦ mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _)),
      ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal_left P (inv_pos.mpr ht) y)
        (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _),
      ← gaussianSmoothedPDF_def, ← awgnOutputPDF_def,
      ENNReal.ofReal_rpow_of_nonneg hnn_2a (one_div_nonneg.mpr hα.le),
      ENNReal.ofReal_rpow_of_nonneg hf_pos.le (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hnn_2a _)] at hhold
    have hhold_real := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.rpow_nonneg hnn_2a _) (Real.rpow_nonneg hf_pos.le _))).mp hhold
    have hint_2a_le : ∫ x, |y - x| ^ (2 * α) * wγ x ∂P ≤ gaussianMomentDomConst α snr α * f₀ :=
      (integral_mono hint_2a ((integrable_gaussianPDFReal_left P (inv_pos.mpr ht₀) y).const_mul _)
        fun x ↦ abs_rpow_mul_gaussianPDFReal_le hα hsnr hγ₁ hγ₂ hα x y).trans_eq
        (by rw [integral_const_mul, ← gaussianSmoothedPDF_def, ← awgnOutputPDF_def])
    have hexp_cancel : fγ ^ (1 / α - 1) * fγ ^ (1 / (α / (α - 1))) = 1 := by
      rw [← Real.rpow_add hf_pos, show 1 / α - 1 + 1 / (α / (α - 1)) = 0 by
        field_simp [hα.ne', (sub_pos.mpr hα1).ne']; ring, Real.rpow_zero]
    exact (((mul_le_mul_of_nonneg_left hhold_real (Real.rpow_nonneg hf_pos.le _)).trans_eq
        (by rw [mul_left_comm, hexp_cancel, mul_one])).trans
      ((Real.rpow_le_rpow hnn_2a hint_2a_le (one_div_nonneg.mpr hα.le)).trans_eq
        (Real.mul_rpow (gaussianMomentDomConst_pos hα hsnr).le hf₀_pos.le))).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg
        (Real.rpow_nonneg (by positivity) _) (gaussianMomentDomConst_pos hα hsnr).le))
        (by positivity))

private lemma hasDerivAt_awgnOutputPDF_snr (P : Measure ℝ) [IsProbabilityMeasure P]
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (y : ℝ) : HasDerivAt (fun s ↦ awgnOutputPDF P (α * s) y)
      (-(2 * α * γ ^ 2)⁻¹ * deriv (deriv (awgnOutputPDF P (α * γ))) y) γ := by
  have ht : 0 < α * γ := mul_pos hα hγ
  have hd_inv : HasDerivAt (fun s ↦ (α * s)⁻¹) (-(α * γ ^ 2)⁻¹) γ :=
    (((hasDerivAt_id' γ).const_mul α).inv ht.ne').congr_deriv (by field_simp [hα.ne', hγ.ne'])
  rw [show (fun s ↦ awgnOutputPDF P (α * s) y) = fun s ↦ gaussianSmoothedPDF P (α * s)⁻¹ y from
    funext fun s ↦ awgnOutputPDF_def P (α * s) y]
  refine ((hasDerivAt_gaussianSmoothedPDF_tau P (inv_pos.mpr ht) y).comp γ hd_inv).congr_deriv ?_
  rw [congrFun (congrArg deriv (congrArg deriv (funext (awgnOutputPDF_def P (α * γ))))) y]; ring

private noncomputable def partitionDerivIntegrand (P : Measure ℝ) (α γ y : ℝ) : ℝ :=
  -(2 * α ^ 2 * γ ^ 2)⁻¹ * awgnOutputPDF P (α * γ) y ^ (1 / α - 1) *
    deriv (deriv (awgnOutputPDF P (α * γ))) y

private lemma hasDerivAt_awgnOutputPDF_snr_rpow (P : Measure ℝ) [IsProbabilityMeasure P]
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (y : ℝ) : HasDerivAt
      (fun s ↦ awgnOutputPDF P (α * s) y ^ (1 / α)) (partitionDerivIntegrand P α γ y) γ := by
  have hf_pos : 0 < awgnOutputPDF P (α * γ) y := awgnOutputPDF_pos P (mul_pos hα hγ) y
  refine ((hasDerivAt_awgnOutputPDF_snr P hα hγ y).rpow_const (Or.inl hf_pos.ne')).congr_deriv ?_
  dsimp [partitionDerivIntegrand]; field_simp [hα.ne', hγ.ne']

private lemma abs_deriv_awgnOutputPDF_snr_rpow_le (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr γ : ℝ} (hα : 0 < α) (hsnr : 0 < snr) (hγ₁ : snr / 2 ≤ γ) (hγ₂ : γ ≤ 2 * snr) (y : ℝ) :
    |partitionDerivIntegrand P α γ y| ≤
      ((α * snr)⁻¹ * Real.sqrt 8 ^ (1 / α) + 2⁻¹ * partitionDomSecondConst α snr) *
        awgnOutputPDF P (α * (snr / 4)) y ^ (1 / α) := by
  have hγ : 0 < γ := (by positivity : 0 < snr / 2).trans_le hγ₁
  have ht : 0 < α * γ := mul_pos hα hγ; have ht₀ : 0 < α * (snr / 4) := by positivity
  set fγ := awgnOutputPDF P (α * γ) y; set f₀ := awgnOutputPDF P (α * (snr / 4)) y
  set wγ := fun x : ℝ ↦ gaussianPDFReal x (Real.toNNReal (α * γ)⁻¹) y
  have hf_pos := awgnOutputPDF_pos P ht y; have hf₀_pos := awgnOutputPDF_pos P ht₀ y
  have hint_sq := integrable_sq_mul_awgnPDF P hα hsnr hγ₁ hγ₂ y
  have hd2_eq : -(2 * α * γ ^ 2)⁻¹ * deriv (deriv (awgnOutputPDF P (α * γ))) y =
      (2 * γ)⁻¹ * fγ - (α / 2) * ∫ x, (y - x) ^ 2 * wγ x ∂P := by
    rw [congrFun (congrArg deriv (congrArg deriv (funext (awgnOutputPDF_def P (α * γ))))) y,
      deriv_deriv_gaussianSmoothedPDF P (inv_pos.mpr ht) y, ← integral_const_mul,
      show (fun x ↦ -(2 * α * γ ^ 2)⁻¹ * (((y - x) ^ 2 / ((α * γ)⁻¹) ^ 2 -
          1 / (α * γ)⁻¹) * wγ x)) =
        fun x ↦ (2 * γ)⁻¹ * wγ x - (α / 2) * ((y - x) ^ 2 * wγ x) by
        ext x; field_simp [hα.ne', hγ.ne']; ring,
      integral_sub ((integrable_gaussianPDFReal_left P (inv_pos.mpr ht) y).const_mul _)
        (hint_sq.const_mul _), integral_const_mul, integral_const_mul,
      ← gaussianSmoothedPDF_def, ← awgnOutputPDF_def]
  have hr1 : fγ ^ (1 / α - 1) * fγ = fγ ^ (1 / α) := by
    rw [Real.rpow_sub_one hf_pos.ne', div_mul_cancel₀ _ hf_pos.ne']
  have hrew : partitionDerivIntegrand P α γ y =
      (2 * α * γ)⁻¹ * fγ ^ (1 / α) - 2⁻¹ * (fγ ^ (1 / α - 1) * ∫ x, (y - x) ^ 2 * wγ x ∂P) := by
    dsimp [partitionDerivIntegrand]
    rw [show -(2 * α ^ 2 * γ ^ 2)⁻¹ * fγ ^ (1 / α - 1) * deriv (deriv (awgnOutputPDF P (α * γ))) y
          = α⁻¹ * fγ ^ (1 / α - 1) * (-(2 * α * γ ^ 2)⁻¹ *
              deriv (deriv (awgnOutputPDF P (α * γ))) y) by field_simp [hα.ne', hγ.ne'],
      hd2_eq, mul_sub, show α⁻¹ * fγ ^ (1 / α - 1) * ((2 * γ)⁻¹ * fγ) = (2 * α * γ)⁻¹ * fγ ^ (1 / α)
        by rw [← hr1]; field_simp [hα.ne', hγ.ne'],
      show α⁻¹ * fγ ^ (1 / α - 1) * ((α / 2) * ∫ x, (y - x) ^ 2 * wγ x ∂P) =
        2⁻¹ * (fγ ^ (1 / α - 1) * ∫ x, (y - x) ^ 2 * wγ x ∂P) by field_simp [hα.ne']]
  rw [hrew]; have hf_rpow_le : fγ ^ (1 / α) ≤ Real.sqrt 8 ^ (1 / α) * f₀ ^ (1 / α) := by
    rw [← Real.mul_rpow (by positivity) hf₀_pos.le]
    exact Real.rpow_le_rpow hf_pos.le ((awgnOutputPDF_le_sqrt_div_mul P ht₀ (by nlinarith) y).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ((div_le_iff₀ ht₀).mpr (by nlinarith)))
        hf₀_pos.le)) (one_div_nonneg.mpr hα.le)
  have hterm1 : (2 * α * γ)⁻¹ * fγ ^ (1 / α) ≤
      (α * snr)⁻¹ * Real.sqrt 8 ^ (1 / α) * f₀ ^ (1 / α) :=
    (mul_le_mul (inv_anti₀ (mul_pos hα hsnr) (by nlinarith)) hf_rpow_le
      (by positivity) (by positivity)).trans_eq (by ring)
  have hterm2 := mul_le_mul_of_nonneg_left
    (rpow_sub_one_mul_integral_sq_le P hα hsnr hγ₁ hγ₂ y) (by positivity : (0 : ℝ) ≤ 2⁻¹)
  have hnn1 : 0 ≤ (2 * α * γ)⁻¹ * fγ ^ (1 / α) := by positivity
  have hnn2 : 0 ≤ 2⁻¹ * (fγ ^ (1 / α - 1) * ∫ x, (y - x) ^ 2 * wγ x ∂P) :=
    mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hf_pos.le _)
      (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg _ _ _)))
  rw [abs_le]; constructor <;> linarith [
    show 0 ≤ (α * snr)⁻¹ * Real.sqrt 8 ^ (1 / α) * f₀ ^ (1 / α) by positivity,
    show 0 ≤ 2⁻¹ * (partitionDomSecondConst α snr * f₀ ^ (1 / α)) from hnn2.trans hterm2]

private lemma continuous_partitionDerivIntegrand (P : Measure ℝ) [IsProbabilityMeasure P]
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) : Continuous (partitionDerivIntegrand P α γ) := by
  have ht : 0 < α * γ := mul_pos hα hγ
  exact (continuous_const.mul ((continuous_awgnOutputPDF P ht).rpow_const fun y ↦
    Or.inl (awgnOutputPDF_pos P ht y).ne')).mul (continuous_deriv_deriv_awgnOutputPDF P ht)

private lemma integral_partitionDerivIntegrand_eq (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    ∫ y, partitionDerivIntegrand P α snr y =
      (((α - 1) / 2) * mmseAlpha α P snr + (1 - α) / (2 * α * snr)) *
        tiltedOutputPartition α P snr := by
  have ht : 0 < α * snr := mul_pos hα hsnr
  let h := tiltedOutputPDF α P snr; let Z := tiltedOutputPartition α P snr
  have hF'_eq : partitionDerivIntegrand P α snr = fun y ↦ Z * ((2 * α * snr)⁻¹ * h y -
      2⁻¹ * (awgnCondVar P (α * snr) y * h y) -
      (2 * snr ^ 2)⁻¹ * (densityScore h y ^ 2 * h y)) := funext fun y ↦ by
    dsimp [partitionDerivIntegrand, h, Z]
    have hf_pos : 0 < awgnOutputPDF P (α * snr) y := awgnOutputPDF_pos P ht y
    rw [(div_eq_iff hf_pos.ne').mp (deriv_deriv_awgnOutputPDF_div_eq P ht y),
      densityScore_tiltedOutputPDF P hα hsnr hfin y, tiltedOutputPDF_def,
      Real.rpow_sub_one hf_pos.ne']; field_simp [hα.ne', hsnr.ne', hf_pos.ne', hfin.2.ne']; ring
  have hint_A := hfin.integrable_tiltedOutputPDF.const_mul (2 * α * snr)⁻¹
  have hint_B := (integrable_awgnCondVar_mul_tiltedOutputPDF P hα hsnr hfin).const_mul (2⁻¹ : ℝ)
  have hint_AB : Integrable
      (fun y ↦ (2 * α * snr)⁻¹ * h y - 2⁻¹ * (awgnCondVar P (α * snr) y * h y)) volume :=
    hint_A.sub hint_B
  have hint_C :=
    (integrable_densityScore_sq_mul_tiltedOutputPDF P hα hsnr hfin).const_mul (2 * snr ^ 2)⁻¹
  rw [hF'_eq, integral_const_mul, integral_sub hint_AB hint_C, integral_sub hint_A hint_B,
    integral_const_mul, integral_const_mul, integral_const_mul]; dsimp only [h, Z]
  rw [hfin.integral_tiltedOutputPDF_eq_one, ← mmseAlpha_eq_integral_awgnCondVar P hα hsnr hfin,
    ← densityFisherInfo_eq_integral_densityScore_sq,
    densityFisherInfo_tiltedOutputPDF P hα hsnr hfin]; field_simp [hα.ne', hsnr.ne']; ring

/-- Derivative of `tiltedOutputPartition α P` with respect to `snr > 0`. -/
theorem hasDerivAt_tiltedOutputPartition (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    HasDerivAt (tiltedOutputPartition α P)
      ((((α - 1) / 2) * mmseAlpha α P snr + (1 - α) / (2 * α * snr)) *
        tiltedOutputPartition α P snr) snr := by
  have hfin₀ :=
    hasTiltedOutputPDF_of_hasTiltedOutputPDF P hα hsnr (by positivity : 0 < snr / 4) hfin
  let C : ℝ := (α * snr)⁻¹ * Real.sqrt 8 ^ (1 / α) + 2⁻¹ * partitionDomSecondConst α snr
  have hm_F : ∀ᶠ γ in 𝓝 snr,
      AEStronglyMeasurable (fun y ↦ awgnOutputPDF P (α * γ) y ^ (1 / α)) volume := by
    filter_upwards [Ioi_mem_nhds hsnr] with γ hγ
    exact ((continuous_awgnOutputPDF P (mul_pos hα hγ)).measurable.pow_const _).aestronglyMeasurable
  have hpart := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by linarith : snr / 2 < snr) (by linarith : snr < 2 * snr)) hm_F hfin.1
    (continuous_partitionDerivIntegrand P hα hsnr).measurable.aestronglyMeasurable
    (ae_of_all _ fun y γ hγ ↦ (Real.norm_eq_abs _).trans_le
      (abs_deriv_awgnOutputPDF_snr_rpow_le P hα hsnr hγ.1 hγ.2 y)) (hfin₀.1.const_mul C)
    (ae_of_all _ fun y γ hγ ↦ hasDerivAt_awgnOutputPDF_snr_rpow P hα
      ((by positivity : 0 < snr / 2).trans_le hγ.1) y)).2
  rw [funext (tiltedOutputPartition_def α P)]
  exact hpart.congr_deriv (integral_partitionDerivIntegrand_eq P hα hsnr hfin)

/-- Differential $\alpha$-I-MMSE relationship (`HasDerivAt` form, dropping
$\mathbb{E}[\mathsf{X}^2] < \infty$). -/
theorem hasDerivAt_awgnAlphaMI (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    HasDerivAt (fun γ ↦ (awgnAlphaMI α P γ).toReal) ((α / 2) * mmseAlpha α P snr) snr := by
  have hev : (fun γ ↦ (awgnAlphaMI α P γ).toReal) =ᶠ[𝓝 snr]
      fun γ ↦ (α / (α - 1)) * Real.log (tiltedOutputPartition α P γ) + awgnDelta α γ := by
    filter_upwards [Ioi_mem_nhds hsnr] with γ hγ; exact awgnAlphaMI_toReal_eq_second P hα0 hα1 hγ
      (hasTiltedOutputPDF_of_hasTiltedOutputPDF P hα0 hsnr hγ hfin)
  have hd_log := ((hasDerivAt_tiltedOutputPartition P hα0 hsnr hfin).log hfin.2.ne').const_mul
    (α / (α - 1))
  have hd_delta : HasDerivAt (awgnDelta α) (2⁻¹ * snr⁻¹) snr := by
    rw [funext (awgnDelta_def α)]
    exact ((((hasDerivAt_id' snr).log hsnr.ne').const_mul 2⁻¹).const_add
      ((2 * (1 - α))⁻¹ * Real.log α)).sub_const (2⁻¹ * Real.log (2 * Real.pi))
      |>.congr_deriv (by ring)
  refine ((hd_log.add hd_delta).congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hα0.ne', sub_ne_zero.mpr hα1, hsnr.ne', hfin.2.ne']; ring

/-- Explicit `deriv` form of the $\alpha$-I-MMSE relationship. -/
theorem deriv_awgnAlphaMI (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    deriv (fun γ ↦ (awgnAlphaMI α P γ).toReal) snr = (α / 2) * mmseAlpha α P snr :=
  (hasDerivAt_awgnAlphaMI P hα0 hα1 hsnr hfin).deriv

private lemma continuousAt_deriv_deriv_awgnOutputPDF_snr (P : Measure ℝ) [IsProbabilityMeasure P]
    {α γ₀ : ℝ} (hα : 0 < α) (hγ₀ : 0 < γ₀) (y : ℝ) :
    ContinuousAt (fun γ ↦ deriv (deriv (awgnOutputPDF P (α * γ))) y) γ₀ := by
  have ht₀ : 0 < α * γ₀ := mul_pos hα hγ₀
  let C : ℝ := 6 * (α * γ₀) * (Real.sqrt (2 * Real.pi * (2 * (α * γ₀))⁻¹))⁻¹
  let g : ℝ → ℝ → ℝ := fun γ x ↦
    ((y - x) ^ 2 / ((α * γ)⁻¹) ^ 2 - 1 / (α * γ)⁻¹) * gaussianPDFReal x (Real.toNNReal (α * γ)⁻¹) y
  let G : ℝ → ℝ → ℝ := fun x γ ↦ ((α * γ) ^ 2 * (y - x) ^ 2 - α * γ) *
    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (α * γ) * Real.exp (-(α * γ) * (y - x) ^ 2 / 2))
  have heq : ∀ᶠ γ in 𝓝 γ₀, deriv (deriv (awgnOutputPDF P (α * γ))) y = ∫ x, g γ x ∂P := by
    filter_upwards [Ioi_mem_nhds hγ₀] with γ hγ
    rw [congrFun (congrArg deriv (congrArg deriv (funext (awgnOutputPDF_def P (α * γ))))) y]
    exact deriv_deriv_gaussianSmoothedPDF P (inv_pos.mpr (mul_pos hα hγ)) y
  have hm : ∀ᶠ γ in 𝓝 γ₀, AEStronglyMeasurable (g γ) P := by
    filter_upwards [Ioi_mem_nhds hγ₀] with γ _
    exact (Continuous.measurable (by dsimp [g]; simp only [gaussianPDFReal_def]; fun_prop))
      |>.aestronglyMeasurable
  have hdom : ∀ᶠ γ in 𝓝 γ₀, ∀ᵐ x ∂P, ‖g γ x‖ ≤ C := by
    filter_upwards [Icc_mem_nhds (by linarith : γ₀ / 2 < γ₀) (by linarith : γ₀ < 2 * γ₀)] with γ hγ
    exact ae_of_all P fun x ↦
      norm_hess_mul_gaussianPDFReal_le ht₀ (by nlinarith [hγ.1]) (by nlinarith [hγ.2]) x y
  have hg_closed : ∀ {γ : ℝ}, 0 < γ → ∀ x : ℝ, g γ x = G x γ := fun {γ} hγ x ↦ by
    set t := α * γ; have ht : 0 < t := mul_pos hα hγ
    have hpre : (Real.sqrt (2 * Real.pi * t⁻¹))⁻¹ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt t := by
      rw [Real.sqrt_mul Real.two_pi_pos.le, Real.sqrt_inv, mul_inv, inv_inv]
    dsimp [g, G]
    change ((y - x) ^ 2 / t⁻¹ ^ 2 - 1 / t⁻¹) * gaussianPDFReal x (Real.toNNReal t⁻¹) y =
      (t ^ 2 * (y - x) ^ 2 - t) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt t * Real.exp (-t * (y - x) ^ 2 / 2))
    rw [gaussianPDFReal_toNNReal_of_pos (inv_pos.mpr ht), hpre]
    field_simp [ht.ne', (Real.sqrt_pos.mpr Real.two_pi_pos).ne']
  have hpt : ∀ᵐ x ∂P, Tendsto (fun γ ↦ g γ x) (𝓝 γ₀) (𝓝 (g γ₀ x)) := ae_of_all P fun x ↦ by
    have hcG : Continuous (G x) := by dsimp [G]; fun_prop
    rw [hg_closed hγ₀ x]; exact (hcG.tendsto γ₀).congr'
      (Filter.Eventually.mono (Ioi_mem_nhds hγ₀) fun γ hγ ↦ (hg_closed hγ x).symm)
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) hm hdom
    (integrable_const C) hpt
  exact (heq.self_of_nhds.symm ▸ hlim).congr' (heq.mono fun _ h ↦ h.symm)

/-- Continuity of `γ ↦ mmseAlpha α P γ` on `(0, ∞)` under `HasTiltedOutputPDF α P snr`. -/
theorem continuousOn_mmseAlpha (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    ContinuousOn (mmseAlpha α P) (Set.Ioi 0) := by
  intro γ₀ hγ₀; rw [Set.mem_Ioi] at hγ₀
  have hfin_γ₀ := hasTiltedOutputPDF_of_hasTiltedOutputPDF P hα0 hsnr hγ₀ hfin
  have hfin_q :=
    hasTiltedOutputPDF_of_hasTiltedOutputPDF P hα0 hsnr (by positivity : 0 < γ₀ / 4) hfin
  let C : ℝ := (α * γ₀)⁻¹ * Real.sqrt 8 ^ (1 / α) + 2⁻¹ * partitionDomSecondConst α γ₀
  have hc_int : ContinuousAt (fun γ ↦ ∫ y, partitionDerivIntegrand P α γ y) γ₀ := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ C * awgnOutputPDF P (α * (γ₀ / 4)) y ^ (1 / α)) ?_ ?_ (hfin_q.1.const_mul C) ?_
    · filter_upwards [Ioi_mem_nhds hγ₀] with γ hγ
      exact (continuous_partitionDerivIntegrand P hα0 hγ).measurable.aestronglyMeasurable
    · filter_upwards [Icc_mem_nhds (by linarith : γ₀ / 2 < γ₀) (by linarith : γ₀ < 2 * γ₀)]
        with γ hγ
      exact ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le
        (abs_deriv_awgnOutputPDF_snr_rpow_le P hα0 hγ₀ hγ.1 hγ.2 y)
    · refine ae_of_all _ fun y ↦ ?_
      have hc1 : ContinuousAt (fun γ : ℝ ↦ -(2 * α ^ 2 * γ ^ 2)⁻¹) γ₀ :=
        ((continuousAt_const.mul (continuousAt_id.pow 2)).inv₀
          (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hα0.ne'))
            (pow_ne_zero 2 hγ₀.ne'))).neg
      have hc2 : ContinuousAt (fun γ ↦ awgnOutputPDF P (α * γ) y ^ (1 / α - 1)) γ₀ :=
        (hasDerivAt_awgnOutputPDF_snr P hα0 hγ₀ y).continuousAt.rpow_const
          (Or.inl (awgnOutputPDF_pos P (mul_pos hα0 hγ₀) y).ne')
      exact ((hc1.mul hc2).mul (continuousAt_deriv_deriv_awgnOutputPDF_snr P hα0 hγ₀ y)).tendsto
  have hc_rhs : ContinuousAt (fun γ ↦ (2 / (α - 1)) *
      ((∫ y, partitionDerivIntegrand P α γ y) / tiltedOutputPartition α P γ -
        (1 - α) / (2 * α * γ))) γ₀ := by
    have hc_B := (hasDerivAt_tiltedOutputPartition P hα0 hγ₀ hfin_γ₀).continuousAt
    have hc_inv : ContinuousAt (fun γ : ℝ ↦ (1 - α) / (2 * α * γ)) γ₀ :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero (mul_ne_zero two_ne_zero hα0.ne') hγ₀.ne')
    exact continuousAt_const.mul ((hc_int.div hc_B hfin_γ₀.2.ne').sub hc_inv)
  refine (hc_rhs.congr ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds hγ₀] with γ hγ
  have hfin_γ := hasTiltedOutputPDF_of_hasTiltedOutputPDF P hα0 hsnr hγ hfin
  rw [integral_partitionDerivIntegrand_eq P hα0 hγ hfin_γ]
  field_simp [hα0.ne', sub_ne_zero.mpr hα1, hγ.ne', hfin_γ.2.ne']; ring

/-- Integral $\alpha$-I-MMSE relationship (dropping $\mathbb{E}[\mathsf{X}^2] < \infty$). -/
theorem awgnAlphaMI_sub_eq_integral_mmseAlpha (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr₁ snr₂ : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr₁ : 0 < snr₁) (hsnr₂ : 0 < snr₂)
    (hfin : HasTiltedOutputPDF α P snr₁) :
    (awgnAlphaMI α P snr₂).toReal - (awgnAlphaMI α P snr₁).toReal =
      (α / 2) * ∫ γ in snr₁..snr₂, mmseAlpha α P γ := by
  have hsub : Set.uIcc snr₁ snr₂ ⊆ Set.Ioi 0 := fun γ hγ ↦ (lt_min hsnr₁ hsnr₂).trans_le hγ.1
  have hcont : ContinuousOn (fun γ ↦ (α / 2) * mmseAlpha α P γ) (Set.uIcc snr₁ snr₂) :=
    continuousOn_const.mul ((continuousOn_mmseAlpha P hα0 hα1 hsnr₁ hfin).mono hsub)
  have hderiv : ∀ γ ∈ Set.uIcc snr₁ snr₂,
      HasDerivAt (fun s ↦ (awgnAlphaMI α P s).toReal) ((α / 2) * mmseAlpha α P γ) γ :=
    fun γ hγ ↦ hasDerivAt_awgnAlphaMI P hα0 hα1 (hsub hγ)
      (hasTiltedOutputPDF_of_hasTiltedOutputPDF P hα0 hsnr₁ (hsub hγ) hfin)
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]

/-! ### Generalized de Bruijn's Identity and Rényi–Fisher Bridge -/

/-- Bridge identity $\alpha\, J(\mathsf{Y}_\alpha) =
J_{1/\alpha}(\mathsf{X} + (\alpha\,\mathrm{snr})^{-1/2}\mathsf{Z})$. -/
theorem mul_densityFisherInfo_tiltedOutputPDF_eq_renyiFisherInfo (P : Measure ℝ)
    [IsProbabilityMeasure P] {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr)
    (hfin : HasTiltedOutputPDF α P snr) : α * densityFisherInfo (tiltedOutputPDF α P snr) =
      renyiFisherInfo (1 / α) (awgnOutputPDF P (α * snr)) := by
  have ht : 0 < α * snr := mul_pos hα hsnr
  let f := awgnOutputPDF P (α * snr); let Z := tiltedOutputPartition α P snr
  have hint : (fun y ↦ deriv f y ^ 2 * f y ^ (1 / α - 2)) = fun y ↦ (α ^ 2 * Z) *
      (densityScore (tiltedOutputPDF α P snr) y ^ 2 * tiltedOutputPDF α P snr y) := by
    ext y; have hf_pos : 0 < f y := awgnOutputPDF_pos P ht y
    rw [densityScore_tiltedOutputPDF P hα hsnr hfin y,
      densityScore_eq_deriv_div (hasDerivAt_awgnOutputPDF P ht y).differentiableAt hf_pos,
      tiltedOutputPDF_def, Real.rpow_sub hf_pos, Real.rpow_ofNat]
    dsimp [f, Z]; field_simp [hα.ne', hf_pos.ne', hfin.2.ne']
  rw [renyiFisherInfo_def, ← tiltedOutputPartition_def, hint, integral_const_mul,
    ← densityFisherInfo_eq_integral_densityScore_sq]; dsimp [Z]; field_simp [hα.ne', hfin.2.ne']

/-- First generalized de Bruijn identity (`HasDerivAt` form). -/
theorem hasDerivAt_renyiDiffEntropy_awgnOutputPDF_first (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    HasDerivAt (fun γ ↦ renyiDiffEntropy (1 / α) (awgnOutputPDF P (α * γ)))
      (-densityFisherInfo (tiltedOutputPDF α P snr) / (2 * snr ^ 2)) snr := by
  have hev : (fun γ ↦ renyiDiffEntropy (1 / α) (awgnOutputPDF P (α * γ))) =ᶠ[𝓝 snr]
      fun γ ↦ (awgnAlphaMI α P γ).toReal - 2⁻¹ * Real.log γ +
        renyiDiffEntropy α (gaussianPDFReal 0 1) := by
    filter_upwards [Ioi_mem_nhds hsnr] with γ hγ
    linarith [awgnAlphaMI_toReal_eq_diffEntropy_first P hα0 hα1 hγ
      (hasTiltedOutputPDF_of_hasTiltedOutputPDF P hα0 hsnr hγ hfin)]
  refine ((((hasDerivAt_awgnAlphaMI P hα0 hα1 hsnr hfin).sub
    (((hasDerivAt_id' snr).log hsnr.ne').const_mul 2⁻¹)).add_const _).congr_of_eventuallyEq
      hev).congr_deriv ?_
  rw [densityFisherInfo_tiltedOutputPDF P hα0 hsnr hfin]; field_simp [hsnr.ne']; ring

/-- Explicit `deriv` form of the first generalized de Bruijn identity. -/
theorem deriv_renyiDiffEntropy_awgnOutputPDF_first (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    deriv (fun γ ↦ renyiDiffEntropy (1 / α) (awgnOutputPDF P (α * γ))) snr =
      -densityFisherInfo (tiltedOutputPDF α P snr) / (2 * snr ^ 2) :=
  (hasDerivAt_renyiDiffEntropy_awgnOutputPDF_first P hα0 hα1 hsnr hfin).deriv

/-- Second generalized de Bruijn identity in terms of Rényi–Fisher information (`HasDerivAt`). -/
theorem hasDerivAt_renyiDiffEntropy_awgnOutputPDF_second (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    HasDerivAt (fun γ ↦ renyiDiffEntropy (1 / α) (awgnOutputPDF P (α * γ)))
      (-renyiFisherInfo (1 / α) (awgnOutputPDF P (α * snr)) / (2 * α * snr ^ 2)) snr := by
  refine (hasDerivAt_renyiDiffEntropy_awgnOutputPDF_first P hα0 hα1 hsnr hfin).congr_deriv ?_
  rw [← mul_densityFisherInfo_tiltedOutputPDF_eq_renyiFisherInfo P hα0 hsnr hfin]
  field_simp [hα0.ne', hsnr.ne']

/-- Explicit `deriv` form of the second generalized de Bruijn identity. -/
theorem deriv_renyiDiffEntropy_awgnOutputPDF_second (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    deriv (fun γ ↦ renyiDiffEntropy (1 / α) (awgnOutputPDF P (α * γ))) snr =
      -renyiFisherInfo (1 / α) (awgnOutputPDF P (α * snr)) / (2 * α * snr ^ 2) :=
  (hasDerivAt_renyiDiffEntropy_awgnOutputPDF_second P hα0 hα1 hsnr hfin).deriv

/-! ### Appendix J: Posterior Squared Residual, Monotonicity, and Heat-Equation Differentiation -/

/-- Posterior squared residual $R_\alpha(y, \mathrm{snr}) =
\mathbb{E}[(\mathsf{X} - \mathsf{Y})^2 \mid \mathsf{Y} = y; \alpha\,\mathrm{snr}]$. -/
def awgnTiltedResidual (α : ℝ) (P : Measure ℝ) (snr y : ℝ) : ℝ :=
  ∫ x, (x - y) ^ 2 ∂awgnPosteriorKernel P (α * snr) y

theorem awgnTiltedResidual_def (α : ℝ) (P : Measure ℝ) (snr y : ℝ) :
    awgnTiltedResidual α P snr y = ∫ x, (x - y) ^ 2 ∂awgnPosteriorKernel P (α * snr) y := by
  rfl

private lemma awgnTiltedResidual_eq_condVar_add_score_sq (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) (y : ℝ) :
    awgnTiltedResidual α P snr y =
      awgnCondVar P (α * snr) y + (snr ^ 2)⁻¹ * densityScore (tiltedOutputPDF α P snr) y ^ 2 := by
  have ht : 0 < α * snr := mul_pos hα hsnr
  rw [awgnTiltedResidual_def, awgnPosteriorKernel_of_pos P ht y,
    integral_sub_sq_tiltedPosterior P ht y, densityScore_tiltedOutputPDF P hα hsnr hfin y]
  field_simp [hα.ne', hsnr.ne']

/-- Integrability of $f_{\mathsf{Y}_\alpha}(y)\, R_\alpha(y, \mathrm{snr})$ with respect to
Lebesgue measure under `HasTiltedOutputPDF α P snr`. -/
theorem integrable_tiltedOutputPDF_mul_awgnTiltedResidual (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    Integrable (fun y ↦ tiltedOutputPDF α P snr y * awgnTiltedResidual α P snr y) volume := by
  have heq : (fun y ↦ tiltedOutputPDF α P snr y * awgnTiltedResidual α P snr y) =
      fun y ↦ awgnCondVar P (α * snr) y * tiltedOutputPDF α P snr y +
        (snr ^ 2)⁻¹ * (densityScore (tiltedOutputPDF α P snr) y ^ 2 *
          tiltedOutputPDF α P snr y) := funext fun y ↦ by
    rw [awgnTiltedResidual_eq_condVar_add_score_sq P hα hsnr hfin y]; ring
  rw [heq]
  exact (integrable_awgnCondVar_mul_tiltedOutputPDF P hα hsnr hfin).add
    ((integrable_densityScore_sq_mul_tiltedOutputPDF P hα hsnr hfin).const_mul (snr ^ 2)⁻¹)

/-- Posterior residual averaging identity:
$\int_{\mathbb{R}} f_{\mathsf{Y}_\alpha}(y)\, R_\alpha(y, \mathrm{snr})\,dy =
\mathrm{snr}^{-1} + (1 - \alpha)\,\mathrm{mmse}(\mathsf{X}_\alpha \mid \mathsf{Y}_\alpha)$. -/
theorem integral_tiltedOutputPDF_mul_awgnTiltedResidual (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    ∫ y, tiltedOutputPDF α P snr y * awgnTiltedResidual α P snr y =
      snr⁻¹ + (1 - α) * mmseAlpha α P snr := by
  have heq : (fun y ↦ tiltedOutputPDF α P snr y * awgnTiltedResidual α P snr y) =
      fun y ↦ awgnCondVar P (α * snr) y * tiltedOutputPDF α P snr y +
        (snr ^ 2)⁻¹ * (densityScore (tiltedOutputPDF α P snr) y ^ 2 *
          tiltedOutputPDF α P snr y) := funext fun y ↦ by
    rw [awgnTiltedResidual_eq_condVar_add_score_sq P hα hsnr hfin y]; ring
  rw [heq, integral_add (integrable_awgnCondVar_mul_tiltedOutputPDF P hα hsnr hfin)
    ((integrable_densityScore_sq_mul_tiltedOutputPDF P hα hsnr hfin).const_mul _),
    integral_const_mul, ← mmseAlpha_eq_integral_awgnCondVar P hα hsnr hfin,
    ← densityFisherInfo_eq_integral_densityScore_sq,
    densityFisherInfo_tiltedOutputPDF P hα hsnr hfin]
  field_simp [hsnr.ne']; ring

/-- Monotonicity of the posterior squared residual: for every fixed $y \in \mathbb{R}$ and
$\alpha > 0$, $\mathrm{snr} \mapsto R_\alpha(y, \mathrm{snr})$ is nonincreasing on $(0, \infty)$. -/
theorem antitoneOn_awgnTiltedResidual (P : Measure ℝ) [IsProbabilityMeasure P] {α : ℝ}
    (hα : 0 < α) (y : ℝ) :
    AntitoneOn (fun snr ↦ awgnTiltedResidual α P snr y) (Set.Ioi 0) := by
  let w : ℝ → ℝ → ℝ := fun s x ↦ Real.exp (-(α * s / 2) * (y - x) ^ 2)
  let D : ℝ → ℝ := fun s ↦ ∫ x, w s x ∂P
  let N : ℝ → ℝ := fun s ↦ ∫ x, (y - x) ^ 2 * w s x ∂P
  let M4 : ℝ → ℝ := fun s ↦ ∫ x, (y - x) ^ 4 * w s x ∂P
  have hw_pos : ∀ s x, 0 < w s x := fun _ _ ↦ Real.exp_pos _
  have hw_le_one : ∀ {s : ℝ}, 0 < s → ∀ x, w s x ≤ 1 := fun {s} hs x ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _))
  have hker_eq : ∀ {s : ℝ}, 0 < s → ∀ x,
      gaussianPDFReal x (Real.toNNReal (α * s)⁻¹) y =
        (Real.sqrt (2 * Real.pi * (α * s)⁻¹))⁻¹ * w s x := fun {s} hs x ↦ by
    have ht : 0 < α * s := mul_pos hα hs
    rw [gaussianPDFReal_toNNReal_of_pos (inv_pos.mpr ht)]; dsimp [w]
    congr 2; field_simp [ht.ne']
  have hpdf_eq : ∀ {s : ℝ}, 0 < s →
      awgnOutputPDF P (α * s) y = (Real.sqrt (2 * Real.pi * (α * s)⁻¹))⁻¹ * D s := fun {s} hs ↦ by
    rw [awgnOutputPDF_def, gaussianSmoothedPDF_def, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all P fun x ↦ hker_eq hs x)
  have hD_pos : ∀ {s : ℝ}, 0 < s → 0 < D s := fun {s} hs ↦
    pos_of_mul_pos_right ((hpdf_eq hs).symm ▸ awgnOutputPDF_pos P (mul_pos hα hs) y) (by positivity)
  have hR_eq : ∀ {s : ℝ}, 0 < s → awgnTiltedResidual α P s y = N s / D s := fun {s} hs ↦ by
    have ht : 0 < α * s := mul_pos hα hs
    have hc : (0 : ℝ) < (Real.sqrt (2 * Real.pi * (α * s)⁻¹))⁻¹ := by positivity
    rw [awgnTiltedResidual_def, awgnPosteriorKernel_of_pos P ht y,
      integral_tiltedPosterior_eq_div_awgnOutputPDF P ht y, hpdf_eq hs]
    have hnum : (∫ x, (x - y) ^ 2 * gaussianPDFReal x (Real.toNNReal (α * s)⁻¹) y ∂P) =
        (Real.sqrt (2 * Real.pi * (α * s)⁻¹))⁻¹ * N s := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all P fun x ↦ by dsimp only; rw [hker_eq hs x]; ring)
    rw [hnum, mul_div_mul_left _ _ hc.ne']
  have hz1 : ∀ z : ℝ, 0 ≤ z → z * Real.exp (-z) ≤ 1 := fun z _ ↦
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp z] : z ≤ Real.exp z)
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hz2 : ∀ z : ℝ, 0 ≤ z → z ^ 2 * Real.exp (-z) ≤ 2 := fun z hz ↦ by
    have hfac : z ^ 2 ≤ 2 * Real.exp z := by
      have h := Real.pow_div_factorial_le_exp z hz 2
      norm_num [Nat.factorial] at h; linarith
    exact (mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
  have hdom1 : ∀ {s₀ s : ℝ}, 0 < s₀ → s₀ / 2 ≤ s → ∀ x,
      ‖-(α / 2) * (y - x) ^ 2 * w s x‖ ≤ 2 / s₀ := fun {s₀ s} hs₀ hle x ↦ by
    set z := (α * s₀ / 4) * (y - x) ^ 2
    have hz : 0 ≤ z := by dsimp [z]; positivity
    have hw_le : w s x ≤ Real.exp (-z) :=
      Real.exp_le_exp.mpr (by
        dsimp [w, z]; nlinarith [mul_nonneg hα.le (sq_nonneg (y - x))])
    have hrew : (α / 2) * (y - x) ^ 2 * w s x = (2 / s₀) * (z * w s x) := by
      dsimp [z]; field_simp [hs₀.ne']; ring
    rw [Real.norm_eq_abs, show -(α / 2) * (y - x) ^ 2 * w s x = -((α / 2) * (y - x) ^ 2 * w s x)
      by ring, abs_neg, abs_of_nonneg (by positivity), hrew]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hw_le hz).trans
      (hz1 z hz)) (by positivity)).trans_eq (mul_one _)
  have hdom2 : ∀ {s₀ s : ℝ}, 0 < s₀ → s₀ / 2 ≤ s → ∀ x,
      ‖-(α / 2) * (y - x) ^ 4 * w s x‖ ≤ 16 / (α * s₀ ^ 2) := fun {s₀ s} hs₀ hle x ↦ by
    set z := (α * s₀ / 4) * (y - x) ^ 2
    have hz : 0 ≤ z := by dsimp [z]; positivity
    have hw_le : w s x ≤ Real.exp (-z) :=
      Real.exp_le_exp.mpr (by
        dsimp [w, z]; nlinarith [mul_nonneg hα.le (sq_nonneg (y - x))])
    have hrew : (α / 2) * (y - x) ^ 4 * w s x = (8 / (α * s₀ ^ 2)) * (z ^ 2 * w s x) := by
      dsimp [z]; field_simp [hα.ne', hs₀.ne']; ring
    rw [Real.norm_eq_abs, show -(α / 2) * (y - x) ^ 4 * w s x = -((α / 2) * (y - x) ^ 4 * w s x)
      by ring, abs_neg, abs_of_nonneg (by positivity), hrew]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hw_le (sq_nonneg z)).trans
      (hz2 z hz)) (by positivity)).trans_eq (by ring)
  have hd_w : ∀ s x, HasDerivAt (fun t ↦ w t x) (-(α / 2) * (y - x) ^ 2 * w s x) s := fun s x ↦
    ((((hasDerivAt_id' s).const_mul α).div_const 2).neg.mul_const ((y - x) ^ 2)).exp.congr_deriv
      (by dsimp [w]; ring)
  have hd_ratio : ∀ {s₀ : ℝ}, 0 < s₀ →
      HasDerivAt (fun s ↦ N s / D s)
        (-(α / 2) * (M4 s₀ * D s₀ - N s₀ ^ 2) / D s₀ ^ 2) s₀ ∧
        0 ≤ M4 s₀ * D s₀ - N s₀ ^ 2 := fun {s₀} hs₀ ↦ by
    have hm_w : ∀ s, AEStronglyMeasurable (w s) P := fun s ↦
      (Continuous.measurable (by dsimp [w]; fun_prop)).aestronglyMeasurable
    have hm_N : ∀ s, AEStronglyMeasurable (fun x ↦ (y - x) ^ 2 * w s x) P := fun s ↦
      (Continuous.measurable (by dsimp [w]; fun_prop)).aestronglyMeasurable
    have hm_w' : AEStronglyMeasurable (fun x ↦ -(α / 2) * (y - x) ^ 2 * w s₀ x) P :=
      (Continuous.measurable (by dsimp [w]; fun_prop)).aestronglyMeasurable
    have hm_N' : AEStronglyMeasurable (fun x ↦ -(α / 2) * (y - x) ^ 4 * w s₀ x) P :=
      (Continuous.measurable (by dsimp [w]; fun_prop)).aestronglyMeasurable
    have hint_w : Integrable (w s₀) P := (integrable_const (1 : ℝ)).mono' (hm_w s₀)
      (ae_of_all P fun x ↦ by rw [Real.norm_of_nonneg (hw_pos s₀ x).le]; exact hw_le_one hs₀ x)
    have hint_N : Integrable (fun x ↦ (y - x) ^ 2 * w s₀ x) P := by
      have h : Integrable (fun x ↦ -(α / 2) * (y - x) ^ 2 * w s₀ x) P :=
        (integrable_const (2 / s₀)).mono' hm_w' (ae_of_all P fun x ↦ hdom1 hs₀ (by linarith) x)
      exact (h.const_mul (-(2 / α))).congr (ae_of_all P fun x ↦ by
        dsimp only; field_simp [hα.ne'])
    have hint_M4 : Integrable (fun x ↦ (y - x) ^ 4 * w s₀ x) P := by
      have h : Integrable (fun x ↦ -(α / 2) * (y - x) ^ 4 * w s₀ x) P :=
        (integrable_const (16 / (α * s₀ ^ 2))).mono' hm_N'
          (ae_of_all P fun x ↦ hdom2 hs₀ (by linarith) x)
      exact (h.const_mul (-(2 / α))).congr (ae_of_all P fun x ↦ by
        dsimp only; field_simp [hα.ne'])
    have hnbhd : Set.Icc (s₀ / 2) (2 * s₀) ∈ 𝓝 s₀ :=
      Icc_mem_nhds (by linarith) (by linarith)
    have hdD : HasDerivAt D (-(α / 2) * N s₀) s₀ := by
      have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := w)
        (F' := fun s x ↦ -(α / 2) * (y - x) ^ 2 * w s x) hnbhd
        (Eventually.of_forall hm_w) hint_w hm_w'
        (ae_of_all P fun x s hs ↦ hdom1 hs₀ hs.1 x) (integrable_const (2 / s₀))
        (ae_of_all P fun x s _ ↦ hd_w s x)).2
      exact h.congr_deriv (by
        dsimp [N]; rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all P fun x ↦ by ring))
    have hdN : HasDerivAt N (-(α / 2) * M4 s₀) s₀ := by
      have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun s x ↦ (y - x) ^ 2 * w s x) (F' := fun s x ↦ -(α / 2) * (y - x) ^ 4 * w s x) hnbhd
        (Eventually.of_forall hm_N) hint_N hm_N'
        (ae_of_all P fun x s hs ↦ hdom2 hs₀ hs.1 x) (integrable_const (16 / (α * s₀ ^ 2)))
        (ae_of_all P fun x s _ ↦ ((hd_w s x).const_mul ((y - x) ^ 2)).congr_deriv (by ring))).2
      exact h.congr_deriv (by
        dsimp [M4]; rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all P fun x ↦ by ring))
    refine ⟨(hdN.div hdD (hD_pos hs₀).ne').congr_deriv (by ring), ?_⟩
    have hnn : 0 ≤ ∫ x, ((y - x) ^ 2 * D s₀ - N s₀) ^ 2 * w s₀ x ∂P :=
      integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hw_pos s₀ x).le
    have hexp : (fun x ↦ ((y - x) ^ 2 * D s₀ - N s₀) ^ 2 * w s₀ x) = fun x ↦
        (D s₀ ^ 2 * ((y - x) ^ 4 * w s₀ x) - 2 * D s₀ * N s₀ * ((y - x) ^ 2 * w s₀ x)) +
          N s₀ ^ 2 * w s₀ x := funext fun x ↦ by ring
    have hint1 : Integrable (fun x ↦ D s₀ ^ 2 * ((y - x) ^ 4 * w s₀ x)) P := hint_M4.const_mul _
    have hint2 : Integrable (fun x ↦ 2 * D s₀ * N s₀ * ((y - x) ^ 2 * w s₀ x)) P :=
      hint_N.const_mul _
    have hint12 : Integrable (fun x ↦ D s₀ ^ 2 * ((y - x) ^ 4 * w s₀ x) -
        2 * D s₀ * N s₀ * ((y - x) ^ 2 * w s₀ x)) P := hint1.sub hint2
    have hint3 : Integrable (fun x ↦ N s₀ ^ 2 * w s₀ x) P := hint_w.const_mul _
    rw [hexp, integral_add hint12 hint3, integral_sub hint1 hint2, integral_const_mul,
      integral_const_mul, integral_const_mul] at hnn
    have hfac : 0 ≤ D s₀ * (M4 s₀ * D s₀ - N s₀ ^ 2) := by
      dsimp [D, N, M4] at hnn ⊢; linarith
    exact nonneg_of_mul_nonneg_right hfac (hD_pos hs₀)
  have hanti : AntitoneOn (fun s ↦ N s / D s) (Set.Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
      (fun s hs ↦ (hd_ratio hs).1.continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd_ratio (interior_subset hs)).1.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        obtain ⟨hd, hvar⟩ := hd_ratio (interior_subset hs)
        rw [hd.deriv]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hvar)
          (sq_nonneg _))
  intro s₁ hs₁ s₂ hs₂ hle
  dsimp only
  rw [hR_eq hs₁, hR_eq hs₂]
  exact hanti hs₁ hs₂ hle

/-- Absolute convergence of the second-derivative partition integral
$\int_{\mathbb{R}} f_{\mathrm{snr}}^{1/\alpha - 1}(y)\, f_{\mathrm{snr}}''(y)\,dy$. -/
theorem integrable_rpow_sub_one_mul_deriv_deriv_awgnOutputPDF (P : Measure ℝ)
    [IsProbabilityMeasure P] {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr)
    (hfin : HasTiltedOutputPDF α P snr) :
    Integrable (fun y ↦ awgnOutputPDF P (α * snr) y ^ (1 / α - 1) *
      deriv (deriv (awgnOutputPDF P (α * snr))) y) volume := by
  have hfin₀ :=
    hasTiltedOutputPDF_of_hasTiltedOutputPDF P hα hsnr (by positivity : 0 < snr / 4) hfin
  have hint_part : Integrable (partitionDerivIntegrand P α snr) volume :=
    (hfin₀.1.const_mul _).mono'
      (continuous_partitionDerivIntegrand P hα hsnr).measurable.aestronglyMeasurable
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le
        (abs_deriv_awgnOutputPDF_snr_rpow_le P hα hsnr (by linarith) (by linarith) y))
  exact (hint_part.const_mul (-(2 * α ^ 2 * snr ^ 2))).congr (ae_of_all _ fun y ↦ by
    dsimp [partitionDerivIntegrand]; field_simp [hα.ne', hsnr.ne'])

/-- Heat-equation second-derivative formula for $\Psi_\alpha'(\mathrm{snr})$. -/
theorem hasDerivAt_tiltedOutputPartition_eq_secondDeriv (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    HasDerivAt (tiltedOutputPartition α P)
      (-(2 * α ^ 2 * snr ^ 2)⁻¹ *
        ∫ y, awgnOutputPDF P (α * snr) y ^ (1 / α - 1) *
          deriv (deriv (awgnOutputPDF P (α * snr))) y) snr := by
  refine (hasDerivAt_tiltedOutputPartition P hα hsnr hfin).congr_deriv ?_
  rw [← integral_partitionDerivIntegrand_eq P hα hsnr hfin, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp [partitionDerivIntegrand]; ring)

/-- Posterior-residual formula for $\Psi_\alpha'(\mathrm{snr})$. -/
theorem hasDerivAt_tiltedOutputPartition_eq_residual (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    HasDerivAt (tiltedOutputPartition α P)
      (-2⁻¹ * (∫ y, awgnOutputPDF P (α * snr) y ^ (1 / α) * awgnTiltedResidual α P snr y) +
        (2 * α * snr)⁻¹ * tiltedOutputPartition α P snr) snr := by
  refine (hasDerivAt_tiltedOutputPartition P hα hsnr hfin).congr_deriv ?_
  have hrew : ∀ y, awgnOutputPDF P (α * snr) y ^ (1 / α) * awgnTiltedResidual α P snr y =
      tiltedOutputPartition α P snr *
        (tiltedOutputPDF α P snr y * awgnTiltedResidual α P snr y) := fun y ↦ by
    rw [tiltedOutputPDF_def]; field_simp [hfin.2.ne']
  simp_rw [hrew]
  rw [integral_const_mul, integral_tiltedOutputPDF_mul_awgnTiltedResidual P hα hsnr hfin]
  field_simp [hα.ne', hsnr.ne']; ring

end

end Papers.arxiv_2604_10922
