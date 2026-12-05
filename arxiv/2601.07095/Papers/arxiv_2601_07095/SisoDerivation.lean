module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Takumi Takahashi,
   "Score-Based VAMP with Fisher-Information-Based Onsager Correction", arXiv:2601.07095 (v1),
   https://arxiv.org/abs/2601.07095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07095.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Score-Based SISO Module Derivations (`arXiv:2601.07095v1`)

Formalization of the score-based SISO module derivations—including the genuine Bayesian posterior
probability measure, conditional Tweedie's formula, Gaussian density reproducibility, and extrinsic
precision, variance, and Onsager-corrected mean updates—for Tadashi Wadayama and Takumi Takahashi,
*"Score-Based VAMP with Fisher-Information-Based Onsager Correction"* (`arXiv:2601.07095v1`,
`main.tex` lines 466–736).

## Main declarations

- **Bayesian posterior measure & conditional Tweedie's formula**:
  `condSmoothedJointDensity`, `condSmoothedPosteriorMean`, `condPosteriorMeasure`,
  `isProbabilityMeasure_condPosteriorMeasure`, `integral_id_condPosteriorMeasure`,
  `hasGradientAt_condSmoothedJointDensity`, `condSmoothedPosteriorMean_eq_sisoPosteriorMean`,
  `integral_id_condPosteriorMeasure_eq_sisoPosteriorMean`, `condScoreFn_div_eq_scoreFn`,
  `condSmoothedPosteriorMean_eq_condScore`, `condSmoothedJointDensity_one_pos`,
  `isProbabilityDensity_condSmoothedJointDensity_one`,
  `condSmoothedPosteriorMean_one_eq_sisoPosteriorMean`,
  `condSmoothedPosteriorMean_nonlinear_awgn`.
- **Gaussian reproducibility & extrinsic message updates**:
  `gaussKernel_mul_gaussKernel_eq`, `sisoPosteriorVar_pos`, `sisoExtrinsicVar_pos`,
  `inv_sisoExtrinsicVar`, `inv_sisoPosteriorVar_eq_add_inv`,
  `precision_weighted_mean_iff_convex_comb`, `convex_comb_iff_sisoExtrinsicMean`,
  `sisoUpdateFromScore_xOut_expanded`, `sisoUpdateFromScore_xOut_eq_add_div_smul`.

## Source correspondence

- `main.tex`:
  - Section III-C1 & III-C2 (lines 561–670, `\eqref{eq:stein_identity}`, `\eqref{eq:tweedie}`):
    `condSmoothedJointDensity`, `condSmoothedPosteriorMean`, `condPosteriorMeasure`,
    `isProbabilityMeasure_condPosteriorMeasure`, `integral_id_condPosteriorMeasure`,
    `hasGradientAt_condSmoothedJointDensity`, `condSmoothedPosteriorMean_eq_sisoPosteriorMean`,
    `integral_id_condPosteriorMeasure_eq_sisoPosteriorMean`, `condScoreFn_div_eq_scoreFn`,
    `condSmoothedPosteriorMean_eq_condScore`, `condSmoothedJointDensity_one_pos`,
    `isProbabilityDensity_condSmoothedJointDensity_one`,
    `condSmoothedPosteriorMean_one_eq_sisoPosteriorMean`,
    `condSmoothedPosteriorMean_nonlinear_awgn`.
  - Section III-A, III-B, III-C3–III-C5 (lines 469–551, 671–736, `\eqref{eq:extrinsic_output}`,
    `\eqref{eq:se_eq}`, `\eqref{eq:extrinsic}`, `\eqref{eq:precision_sum}`–`\eqref{eq:mean_sum}`,
    `\eqref{eq:extrinsic_variance}`): `gaussKernel_mul_gaussKernel_eq`, `sisoPosteriorVar_pos`,
    `sisoExtrinsicVar_pos`, `inv_sisoExtrinsicVar`, `inv_sisoPosteriorVar_eq_add_inv`,
    `precision_weighted_mean_iff_convex_comb`, `convex_comb_iff_sisoExtrinsicMean`,
    `sisoUpdateFromScore_xOut_expanded`, `sisoUpdateFromScore_xOut_eq_add_div_smul`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2601_07095

/-! ### 1. Bayesian Posterior Measure and Conditional Tweedie's Formula -/

section ConditionalTweedie

private lemma mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 :=
  (mul_le_mul_of_nonneg_right ((by linarith : u ≤ u + 1).trans (Real.add_one_le_exp u))
    (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])

private noncomputable def gaussDomConst (N : ℕ) (v : ℝ) : ℝ :=
  (4 / v + ((N : ℝ) + 1) / v + 1) * (2 : ℝ) ^ ((N : ℝ) / 2)

private noncomputable def gaussUnifBound (N : ℕ) (v : ℝ) : ℝ :=
  gaussDomConst N v * (2 * Real.pi * (2 * v)) ^ (-(N : ℝ) / 2)

private lemma gaussDomConst_pos {N : ℕ} {v : ℝ} (hv : 0 < v) : 0 < gaussDomConst N v := by
  unfold gaussDomConst; positivity

private lemma gaussKernel_le_const {N : ℕ} {v : ℝ} (hv : 0 < v)
    (u x : EuclideanSpace ℝ (Fin N)) :
    gaussKernel N v u x ≤ (2 * Real.pi * v) ^ (-(N : ℝ) / 2) := by
  rw [gaussKernel_of_pos hv]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) (by positivity)).trans_eq (mul_one _)

private lemma gaussKernel_dom_le {N : ℕ} {v : ℝ} (hv : 0 < v)
    (u x : EuclideanSpace ℝ (Fin N)) :
    (‖u - x‖ ^ 2 / v ^ 2 + ((N : ℝ) + 1) / v + 1) * gaussKernel N v u x ≤
      gaussDomConst N v * gaussKernel N (2 * v) u x := by
  have h2v : 0 < 2 * v := by positivity
  set z := ‖u - x‖ ^ 2
  have hexp : Real.exp (-z / (2 * v)) ≤ Real.exp (-z / (4 * v)) := Real.exp_le_exp.mpr (by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
  have h_sq : z / v ^ 2 * Real.exp (-z / (2 * v)) ≤ (4 / v) * Real.exp (-z / (4 * v)) := by
    rw [show z / v ^ 2 * Real.exp (-z / (2 * v)) =
        (4 / v) * ((z / (4 * v)) * Real.exp (-(z / (4 * v)))) * Real.exp (-z / (4 * v)) by
      rw [show -z / (2 * v) = -(z / (4 * v)) + (-z / (4 * v)) by ring, Real.exp_add]
      field_simp [hv.ne']]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_exp_neg_le_one (z / (4 * v)))
      (by positivity)) (Real.exp_pos _).le).trans_eq (by ring)
  have h_sum : (z / v ^ 2 + ((N : ℝ) + 1) / v + 1) * Real.exp (-z / (2 * v)) ≤
      (4 / v + ((N : ℝ) + 1) / v + 1) * Real.exp (-z / (4 * v)) := by
    linarith [mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ ((N : ℝ) + 1) / v + 1)]
  have h_pref : (2 * Real.pi * v) ^ (-(N : ℝ) / 2) =
      (2 : ℝ) ^ ((N : ℝ) / 2) * (2 * Real.pi * (2 * v)) ^ (-(N : ℝ) / 2) := by
    rw [show 2 * Real.pi * (2 * v) = 2 * (2 * Real.pi * v) by ring,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ 2 * Real.pi * v),
      ← mul_assoc, ← Real.rpow_add two_pos, show (N : ℝ) / 2 + -(N : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, one_mul]
  rw [gaussKernel_of_pos hv, gaussKernel_of_pos h2v,
    show -z / (2 * (2 * v)) = -z / (4 * v) by ring, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h_sum (by positivity)).trans_eq
    (by rw [h_pref, gaussDomConst]; ring)

private lemma norm_grad_gaussKernel_le_unif {N : ℕ} {v : ℝ} (hv : 0 < v)
    (u x : EuclideanSpace ℝ (Fin N)) :
    ‖gradient (fun w ↦ gaussKernel N v w x) u‖ ≤ gaussUnifBound N v := by
  rw [(hasGradientAt_gaussKernel hv u x).gradient, norm_smul, Real.norm_eq_abs, abs_neg, abs_div,
    abs_of_nonneg (gaussKernel_nonneg v u x), abs_of_pos hv,
    show gaussKernel N v u x / v * ‖u - x‖ = (‖u - x‖ / v) * gaussKernel N v u x by ring]
  have hle : ‖u - x‖ / v ≤ ‖u - x‖ ^ 2 / v ^ 2 + ((N : ℝ) + 1) / v + 1 := by
    nlinarith [div_pow ‖u - x‖ v 2, sq_nonneg (‖u - x‖ / v - 1 / 2),
      show (0 : ℝ) ≤ ((N : ℝ) + 1) / v by positivity]
  exact ((mul_le_mul_of_nonneg_right hle (gaussKernel_nonneg v u x)).trans
    (gaussKernel_dom_le hv u x)).trans (mul_le_mul_of_nonneg_left
      (gaussKernel_le_const (by positivity) u x) (gaussDomConst_pos hv).le)

private lemma continuous_gaussKernel_right {N : ℕ} (v : ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    Continuous (fun x ↦ gaussKernel N v u x) := by
  simp only [gaussKernel_def]
  exact (contDiff_isotropicGaussianPDF v (k := 0)).continuous.comp
    (continuous_const.sub continuous_id)

private lemma continuous_gaussKernel_uncurry {N : ℕ} (v : ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      gaussKernel N v q.1 q.2) := by
  simp only [gaussKernel_def]
  exact (contDiff_isotropicGaussianPDF v (k := 0)).continuous.comp
    (continuous_fst.sub continuous_snd)

/-- Gaussian-smoothed joint density $\int p(\bm{x}_{\mathrm{in}} \mid \bm{x})\,\mathrm{lik}(\bm{x})
\,\mathrm{d}\mu_X(\bm{x})$ induced by prior `μX`, likelihood `lik`, and input variance `vIn`. -/
noncomputable def condSmoothedJointDensity {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    (lik : EuclideanSpace ℝ (Fin N) → ℝ) (vIn : ℝ) (xIn : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ x, gaussKernel N vIn xIn x * lik x ∂μX

theorem condSmoothedJointDensity_def {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    (lik : EuclideanSpace ℝ (Fin N) → ℝ) (vIn : ℝ) :
    condSmoothedJointDensity μX lik vIn = fun xIn ↦ ∫ x, gaussKernel N vIn xIn x * lik x ∂μX := by
  rfl

@[simp, grind =]
theorem condSmoothedJointDensity_apply {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    (lik : EuclideanSpace ℝ (Fin N) → ℝ) (vIn : ℝ) (xIn : EuclideanSpace ℝ (Fin N)) :
    condSmoothedJointDensity μX lik vIn xIn = ∫ x, gaussKernel N vIn xIn x * lik x ∂μX := by rfl

/-- Posterior mean $p(\bm{x}_{\mathrm{in}}, \bm{y})^{-1} \int \bm{x}\,p(\bm{x}_{\mathrm{in}} \mid
\bm{x})\,\mathrm{lik}(\bm{x})\,\mathrm{d}\mu_X(\bm{x})$ under prior `μX` and likelihood `lik`. -/
noncomputable def condSmoothedPosteriorMean {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    (lik : EuclideanSpace ℝ (Fin N) → ℝ) (vIn : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (condSmoothedJointDensity μX lik vIn xIn)⁻¹ • ∫ x, (gaussKernel N vIn xIn x * lik x) • x ∂μX

theorem condSmoothedPosteriorMean_def {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    (lik : EuclideanSpace ℝ (Fin N) → ℝ) (vIn : ℝ) :
    condSmoothedPosteriorMean μX lik vIn = fun xIn ↦ (condSmoothedJointDensity μX lik vIn xIn)⁻¹ •
      ∫ x, (gaussKernel N vIn xIn x * lik x) • x ∂μX := by rfl

@[simp, grind =]
theorem condSmoothedPosteriorMean_apply {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    (lik : EuclideanSpace ℝ (Fin N) → ℝ) (vIn : ℝ) (xIn : EuclideanSpace ℝ (Fin N)) :
    condSmoothedPosteriorMean μX lik vIn xIn = (condSmoothedJointDensity μX lik vIn xIn)⁻¹ •
      ∫ x, (gaussKernel N vIn xIn x * lik x) • x ∂μX := by rfl

/-- Genuine Bayesian posterior measure $\mathbb{P}(X \in \cdot \mid X_{\mathrm{in}} =
\bm{x}_{\mathrm{in}}, Y = \bm{y})$ obtained by tilting the prior `μX` by the product of the
Gaussian input kernel `gaussKernel N vIn xIn` and observation likelihood `lik`, normalized by
`condSmoothedJointDensity μX lik vIn xIn`. -/
noncomputable def condPosteriorMeasure {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    (lik : EuclideanSpace ℝ (Fin N) → ℝ) (vIn : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) : Measure (EuclideanSpace ℝ (Fin N)) :=
  ENNReal.ofReal (condSmoothedJointDensity μX lik vIn xIn)⁻¹ •
    μX.withDensity (fun x ↦ ENNReal.ofReal (gaussKernel N vIn xIn x * lik x))

theorem condPosteriorMeasure_def {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    (lik : EuclideanSpace ℝ (Fin N) → ℝ) (vIn : ℝ) :
    condPosteriorMeasure μX lik vIn = fun xIn ↦
      ENNReal.ofReal (condSmoothedJointDensity μX lik vIn xIn)⁻¹ •
        μX.withDensity (fun x ↦ ENNReal.ofReal (gaussKernel N vIn xIn x * lik x)) := by rfl

@[simp, grind =]
theorem condPosteriorMeasure_apply {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    (lik : EuclideanSpace ℝ (Fin N) → ℝ) (vIn : ℝ) (xIn : EuclideanSpace ℝ (Fin N)) :
    condPosteriorMeasure μX lik vIn xIn =
      ENNReal.ofReal (condSmoothedJointDensity μX lik vIn xIn)⁻¹ •
        μX.withDensity (fun x ↦ ENNReal.ofReal (gaussKernel N vIn xIn x * lik x)) := by rfl

private lemma integrable_gaussKernel_mul_lik {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    [IsFiniteMeasure μX] {lik : EuclideanSpace ℝ (Fin N) → ℝ} (hlik_meas : Measurable lik)
    (hlik_nn : ∀ x, 0 ≤ lik x) (hlik_bdd : ∃ C, ∀ x, lik x ≤ C) {vIn : ℝ} (hv : 0 < vIn)
    (xIn : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun x ↦ gaussKernel N vIn xIn x * lik x) μX := by
  obtain ⟨C, hC⟩ := hlik_bdd
  refine (integrable_const ((2 * Real.pi * vIn) ^ (-(N : ℝ) / 2) * C)).mono'
    (((continuous_gaussKernel_right vIn xIn).measurable.mul hlik_meas).aestronglyMeasurable)
    (ae_of_all μX fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (gaussKernel_nonneg vIn xIn x) (hlik_nn x))]
  exact mul_le_mul (gaussKernel_le_const hv xIn x) (hC x) (hlik_nn x) (by positivity)

private lemma integrable_lik_smul_grad_gaussKernel {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure μX]
    {lik : EuclideanSpace ℝ (Fin N) → ℝ} (hlik_meas : Measurable lik) (hlik_nn : ∀ x, 0 ≤ lik x)
    (hlik_bdd : ∃ C, ∀ x, lik x ≤ C) {vIn : ℝ} (hv : 0 < vIn) (xIn : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun x ↦ lik x • gradient (fun u ↦ gaussKernel N vIn u x) xIn) μX := by
  obtain ⟨C, hC⟩ := hlik_bdd
  have hC0 : 0 ≤ C := (hlik_nn 0).trans (hC 0)
  have hmeas : Measurable (fun x ↦ lik x • gradient (fun u ↦ gaussKernel N vIn u x) xIn) := by
    simp_rw [(hasGradientAt_gaussKernel hv xIn _).gradient]
    exact hlik_meas.smul (((continuous_gaussKernel_right vIn xIn).div_const vIn).neg.measurable.smul
      (measurable_const.sub measurable_id))
  refine (integrable_const (C * gaussUnifBound N vIn)).mono' hmeas.aestronglyMeasurable
    (ae_of_all μX fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hlik_nn x)]
  exact mul_le_mul (hC x) (norm_grad_gaussKernel_le_unif hv xIn x) (norm_nonneg _) hC0

/-- Whenever `condSmoothedJointDensity μX lik vIn xIn > 0` for a finite prior `μX` and bounded
nonnegative measurable likelihood `lik` at `vIn > 0`, `condPosteriorMeasure μX lik vIn xIn` is a
genuine probability measure on `EuclideanSpace ℝ (Fin N)`. -/
theorem isProbabilityMeasure_condPosteriorMeasure {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure μX]
    {lik : EuclideanSpace ℝ (Fin N) → ℝ} (hlik_meas : Measurable lik)
    (hlik_nn : ∀ x, 0 ≤ lik x) (hlik_bdd : ∃ C, ∀ x, lik x ≤ C) {vIn : ℝ} (hv : 0 < vIn)
    {xIn : EuclideanSpace ℝ (Fin N)}
    (hpos : 0 < condSmoothedJointDensity μX lik vIn xIn) :
    IsProbabilityMeasure (condPosteriorMeasure μX lik vIn xIn) := by
  refine ⟨?_⟩
  rw [condPosteriorMeasure_apply, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_gaussKernel_mul_lik μX hlik_meas hlik_nn hlik_bdd hv xIn)
      (ae_of_all μX fun x ↦ mul_nonneg (gaussKernel_nonneg vIn xIn x) (hlik_nn x)),
    ← condSmoothedJointDensity_apply, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

/-- The Bochner expectation `∫ x, x ∂(condPosteriorMeasure μX lik vIn xIn)` of the Bayesian
posterior measure coincides with `condSmoothedPosteriorMean μX lik vIn xIn`. -/
theorem integral_id_condPosteriorMeasure {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N)))
    {lik : EuclideanSpace ℝ (Fin N) → ℝ} (hlik_meas : Measurable lik)
    (hlik_nn : ∀ x, 0 ≤ lik x) (vIn : ℝ) (xIn : EuclideanSpace ℝ (Fin N)) :
    ∫ x, x ∂(condPosteriorMeasure μX lik vIn xIn) =
      condSmoothedPosteriorMean μX lik vIn xIn := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (gaussKernel N vIn xIn x * lik x)) :=
    ((continuous_gaussKernel_right vIn xIn).measurable.mul hlik_meas).ennreal_ofReal
  have hp_nn : 0 ≤ condSmoothedJointDensity μX lik vIn xIn :=
    integral_nonneg fun x ↦ mul_nonneg (gaussKernel_nonneg vIn xIn x) (hlik_nn x)
  rw [condPosteriorMeasure_apply, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all μX fun _ ↦ ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hp_nn), condSmoothedPosteriorMean_apply]
  congr 1
  exact integral_congr_ae (ae_of_all μX fun x ↦ by
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg (gaussKernel_nonneg vIn xIn x) (hlik_nn x))])

/-- Differentiating under the integral sign yields the exact spatial gradient of
`condSmoothedJointDensity` for any finite prior `μX` and bounded nonnegative likelihood `lik`. -/
theorem hasGradientAt_condSmoothedJointDensity {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    [IsFiniteMeasure μX] {lik : EuclideanSpace ℝ (Fin N) → ℝ} (hlik_meas : Measurable lik)
    (hlik_nn : ∀ x, 0 ≤ lik x) (hlik_bdd : ∃ C, ∀ x, lik x ≤ C) {vIn : ℝ} (hv : 0 < vIn)
    (xIn : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (condSmoothedJointDensity μX lik vIn)
      (∫ x, lik x • gradient (fun u ↦ gaussKernel N vIn u x) xIn ∂μX) xIn := by
  obtain ⟨C, hC⟩ := hlik_bdd
  have hC0 : 0 ≤ C := (hlik_nn 0).trans (hC 0)
  let E := EuclideanSpace ℝ (Fin N)
  let G : E → E → E := fun u x ↦ lik x • gradient (fun w ↦ gaussKernel N vIn w x) u
  let F' : E → E → E →L[ℝ] ℝ := fun u x ↦ InnerProductSpace.toDual ℝ E (G u x)
  have hG_int := integrable_lik_smul_grad_gaussKernel μX hlik_meas hlik_nn ⟨C, hC⟩ hv xIn
  have hF'_meas : AEStronglyMeasurable (F' xIn) μX :=
    (InnerProductSpace.toDual ℝ E).continuous.comp_aestronglyMeasurable hG_int.aestronglyMeasurable
  have hfderiv : HasFDerivAt (condSmoothedJointDensity μX lik vIn) (∫ x, F' xIn x ∂μX) xIn := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun u ↦
        (integrable_gaussKernel_mul_lik μX hlik_meas hlik_nn ⟨C, hC⟩ hv u).aestronglyMeasurable)
      (integrable_gaussKernel_mul_lik μX hlik_meas hlik_nn ⟨C, hC⟩ hv xIn) hF'_meas
      (ae_of_all μX fun x u _ ↦ ?_) (integrable_const (C * gaussUnifBound N vIn))
      (ae_of_all μX fun x u _ ↦ ?_)
    · dsimp only [F', G]
      rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (hlik_nn x)]
      exact mul_le_mul (hC x) (norm_grad_gaussKernel_le_unif hv u x) (norm_nonneg _) hC0
    · refine ((hasGradientAt_gaussKernel hv u x).hasFDerivAt.mul_const (lik x)).congr_fderiv ?_
      ext w; dsimp only [E, F', G]; rw [(hasGradientAt_gaussKernel hv u x).gradient]
      simp only [InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul,
        real_inner_smul_left]
  have hF'_int : Integrable (F' xIn) μX := hG_int.norm.mono' hF'_meas
    (ae_of_all μX fun x ↦ by dsimp only [F']; rw [LinearIsometryEquiv.norm_map])
  refine hasGradientAt_iff_hasFDerivAt.mpr (hfderiv.congr_fderiv ?_)
  ext w; rw [ContinuousLinearMap.integral_apply hF'_int, InnerProductSpace.toDual_apply_apply,
    real_inner_comm w, ← integral_inner hG_int w]
  exact integral_congr_ae (ae_of_all μX fun x ↦ real_inner_comm w (G xIn x))

/-- Conditional Tweedie's formula: whenever `condSmoothedJointDensity μX lik vIn xIn > 0`,
`condSmoothedPosteriorMean` equals `sisoPosteriorMean` driven by `scoreFn`. -/
theorem condSmoothedPosteriorMean_eq_sisoPosteriorMean {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure μX]
    {lik : EuclideanSpace ℝ (Fin N) → ℝ} (hlik_meas : Measurable lik) (hlik_nn : ∀ x, 0 ≤ lik x)
    (hlik_bdd : ∃ C, ∀ x, lik x ≤ C) {vIn : ℝ} (hv : 0 < vIn) {xIn : EuclideanSpace ℝ (Fin N)}
    (hpos : 0 < condSmoothedJointDensity μX lik vIn xIn) :
    condSmoothedPosteriorMean μX lik vIn xIn =
      sisoPosteriorMean xIn vIn (scoreFn (condSmoothedJointDensity μX lik vIn) xIn) := by
  have hgrad := hasGradientAt_condSmoothedJointDensity μX hlik_meas hlik_nn hlik_bdd hv xIn
  have hpt : (fun x ↦ (gaussKernel N vIn xIn x * lik x) • x) = fun x ↦
      (gaussKernel N vIn xIn x * lik x) • xIn +
        vIn • (lik x • gradient (fun u ↦ gaussKernel N vIn u x) xIn) := funext fun x ↦ by
    rw [mul_comm (gaussKernel N vIn xIn x) (lik x), ← smul_smul,
      smul_gaussKernel_eq_add_smul_gradient hv xIn x, smul_add, smul_smul, smul_smul, smul_smul,
      mul_comm (lik x) vIn]
  have hi1 := (integrable_gaussKernel_mul_lik μX hlik_meas hlik_nn hlik_bdd hv xIn).smul_const xIn
  have hi2 : Integrable (fun x ↦ vIn • (lik x • gradient (fun u ↦ gaussKernel N vIn u x) xIn)) μX :=
    (integrable_lik_smul_grad_gaussKernel μX hlik_meas hlik_nn hlik_bdd hv xIn).smul vIn
  rw [condSmoothedPosteriorMean_apply, hpt, integral_add hi1 hi2, integral_smul_const,
    integral_smul, ← condSmoothedJointDensity_apply, smul_add, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul, sisoPosteriorMean_apply,
    scoreFn_eq_inv_smul_gradient hgrad.differentiableAt hpos, hgrad.gradient, smul_smul, smul_smul,
    mul_comm (condSmoothedJointDensity μX lik vIn xIn)⁻¹ vIn]

/-- End-to-end Bayesian posterior Conditional Tweedie identity: under `condPosteriorMeasure`,
the identity map `x ↦ x` is Bochner-integrable and its posterior expectation equals
`sisoPosteriorMean xIn vIn (scoreFn (condSmoothedJointDensity μX lik vIn) xIn)`. -/
theorem integral_id_condPosteriorMeasure_eq_sisoPosteriorMean {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure μX]
    {lik : EuclideanSpace ℝ (Fin N) → ℝ} (hlik_meas : Measurable lik)
    (hlik_nn : ∀ x, 0 ≤ lik x) (hlik_bdd : ∃ C, ∀ x, lik x ≤ C) {vIn : ℝ} (hv : 0 < vIn)
    {xIn : EuclideanSpace ℝ (Fin N)}
    (hpos : 0 < condSmoothedJointDensity μX lik vIn xIn) :
    Integrable (fun x ↦ x) (condPosteriorMeasure μX lik vIn xIn) ∧
      ∫ x, x ∂(condPosteriorMeasure μX lik vIn xIn) =
        sisoPosteriorMean xIn vIn (scoreFn (condSmoothedJointDensity μX lik vIn) xIn) := by
  let w : EuclideanSpace ℝ (Fin N) → ℝ≥0 :=
    fun x ↦ Real.toNNReal (gaussKernel N vIn xIn x * lik x)
  have hw_meas : Measurable w :=
    ((continuous_gaussKernel_right vIn xIn).measurable.mul hlik_meas).real_toNNReal
  have hint_prod : Integrable (fun x ↦ (gaussKernel N vIn xIn x * lik x) • x) μX := by
    have hpt : (fun x ↦ (gaussKernel N vIn xIn x * lik x) • x) = fun x ↦
        (gaussKernel N vIn xIn x * lik x) • xIn +
          vIn • (lik x • gradient (fun u ↦ gaussKernel N vIn u x) xIn) := funext fun x ↦ by
      rw [mul_comm (gaussKernel N vIn xIn x) (lik x), ← smul_smul,
        smul_gaussKernel_eq_add_smul_gradient hv xIn x, smul_add, smul_smul, smul_smul, smul_smul,
        mul_comm (lik x) vIn]
    have hi2 : Integrable
        (fun x ↦ vIn • (lik x • gradient (fun u ↦ gaussKernel N vIn u x) xIn)) μX :=
      (integrable_lik_smul_grad_gaussKernel μX hlik_meas hlik_nn hlik_bdd hv xIn).smul vIn
    rw [hpt]
    exact ((integrable_gaussKernel_mul_lik μX hlik_meas hlik_nn hlik_bdd hv xIn).smul_const
      xIn).add hi2
  have hint_wd : Integrable (fun x ↦ x) (μX.withDensity fun x ↦ (w x : ℝ≥0∞)) := by
    rw [integrable_withDensity_iff_integrable_smul₀ hw_meas.aemeasurable]
    exact hint_prod.congr (ae_of_all μX fun x ↦ by
      dsimp only [w]
      rw [NNReal.smul_def, Real.coe_toNNReal _ (mul_nonneg (gaussKernel_nonneg vIn xIn x)
        (hlik_nn x))])
  refine ⟨?_, ?_⟩
  · rw [condPosteriorMeasure_apply]
    exact hint_wd.smul_measure ENNReal.ofReal_ne_top
  · rw [integral_id_condPosteriorMeasure μX hlik_meas hlik_nn vIn xIn]
    exact condSmoothedPosteriorMean_eq_sisoPosteriorMean μX hlik_meas hlik_nn hlik_bdd hv hpos

/-- Dividing a joint density `pJoint u y` by a positive observation marginal `pY y > 0` leaves the
spatial score with respect to `xIn` unchanged since `∇_{xIn} log pY(y) = 0`. -/
theorem condScoreFn_div_eq_scoreFn {N M : ℕ}
    {pJoint : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {pY : EuclideanSpace ℝ (Fin M) → ℝ} {xIn : EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin M)} (hpJoint : DifferentiableAt ℝ (fun u ↦ pJoint u y) xIn)
    (hJoint_pos : 0 < pJoint xIn y) (hpY : 0 < pY y) :
    condScoreFn (fun u w ↦ pJoint u w / pY w) xIn y = scoreFn (fun u ↦ pJoint u y) xIn := by
  rw [condScoreFn_apply]
  have hgrad : HasGradientAt (fun u ↦ pJoint u y / pY y)
      ((pY y)⁻¹ • gradient (fun u ↦ pJoint u y) xIn) xIn := by
    rw [show (fun u ↦ pJoint u y / pY y) = fun u ↦ (pY y)⁻¹ * pJoint u y from
      funext fun _ ↦ div_eq_inv_mul _ _, hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hpJoint.hasGradientAt.hasFDerivAt.const_mul (pY y)⁻¹
  rw [scoreFn_eq_inv_smul_gradient hgrad.differentiableAt (div_pos hJoint_pos hpY),
    scoreFn_eq_inv_smul_gradient hpJoint hJoint_pos, hgrad.gradient, smul_smul]
  congr 1; field_simp [hpY.ne', hJoint_pos.ne']

/-- Conditional-density Tweedie identity: normalizing `condSmoothedJointDensity` by a positive
marginal `pY y > 0` expresses `condSmoothedPosteriorMean` via `condScoreFn`. -/
theorem condSmoothedPosteriorMean_eq_condScore {N M : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure μX]
    {lik : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N) → ℝ}
    {pY : EuclideanSpace ℝ (Fin M) → ℝ} {y : EuclideanSpace ℝ (Fin M)}
    (hlik_meas : Measurable (lik y)) (hlik_nn : ∀ x, 0 ≤ lik y x)
    (hlik_bdd : ∃ C, ∀ x, lik y x ≤ C) {vIn : ℝ} (hv : 0 < vIn)
    {xIn : EuclideanSpace ℝ (Fin N)}
    (hpos : 0 < condSmoothedJointDensity μX (lik y) vIn xIn) (hpY : 0 < pY y) :
    condSmoothedPosteriorMean μX (lik y) vIn xIn = sisoPosteriorMean xIn vIn
      (condScoreFn (fun u w ↦ condSmoothedJointDensity μX (lik w) vIn u / pY w) xIn y) := by
  rw [condScoreFn_div_eq_scoreFn
    (hasGradientAt_condSmoothedJointDensity μX hlik_meas hlik_nn hlik_bdd hv xIn).differentiableAt
    hpos hpY]
  exact condSmoothedPosteriorMean_eq_sisoPosteriorMean μX hlik_meas hlik_nn hlik_bdd hv hpos

private lemma condSmoothedJointDensity_pos_of_pos {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μX]
    {lik : EuclideanSpace ℝ (Fin N) → ℝ} (hlik_meas : Measurable lik)
    (hlik_bdd : ∃ C, ∀ x, lik x ≤ C) (hlik_pos : ∀ x, 0 < lik x) {vIn : ℝ} (hv : 0 < vIn)
    (xIn : EuclideanSpace ℝ (Fin N)) :
    0 < condSmoothedJointDensity μX lik vIn xIn := by
  have hsupp : Function.support (fun x ↦ gaussKernel N vIn xIn x * lik x) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ mul_ne_zero (gaussKernel_pos hv xIn x).ne' (hlik_pos x).ne'
  rw [condSmoothedJointDensity_apply, integral_pos_iff_support_of_nonneg_ae
    (ae_of_all μX fun x ↦ mul_nonneg (gaussKernel_nonneg vIn xIn x) (hlik_pos x).le)
    (integrable_gaussKernel_mul_lik μX hlik_meas (fun x ↦ (hlik_pos x).le) hlik_bdd hv xIn),
    hsupp, measure_univ]
  exact zero_lt_one

/-- For any probability measure `μX` and `vIn > 0`, the unconditional Gaussian-smoothed density
`condSmoothedJointDensity μX (fun _ ↦ 1) vIn xIn` is strictly positive everywhere. -/
theorem condSmoothedJointDensity_one_pos {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn) (xIn : EuclideanSpace ℝ (Fin N)) :
    0 < condSmoothedJointDensity μX (fun _ ↦ 1) vIn xIn :=
  condSmoothedJointDensity_pos_of_pos μX measurable_const ⟨1, fun _ ↦ le_rfl⟩
    (fun _ ↦ zero_lt_one) hv xIn

/-- For any probability measure `μX` and `vIn > 0`, the unconditional Gaussian-smoothed density
`condSmoothedJointDensity μX (fun _ ↦ 1) vIn` is a valid probability density on
`EuclideanSpace ℝ (Fin N)`. -/
theorem isProbabilityDensity_condSmoothedJointDensity_one {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn) :
    IsProbabilityDensity (condSmoothedJointDensity μX (fun _ ↦ 1) vIn) := by
  have hker_one : ∀ x : EuclideanSpace ℝ (Fin N), ∫ u, gaussKernel N vIn u x = 1 := fun x ↦ by
    simp_rw [gaussKernel_apply]
    rw [integral_sub_right_eq_self (isotropicGaussianPDF vIn) x, integral_isotropicGaussianPDF hv]
  have hprod : Integrable (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      gaussKernel N vIn q.1 q.2) (volume.prod μX) := by
    refine (integrable_prod_iff' (continuous_gaussKernel_uncurry vIn).aestronglyMeasurable).mpr
      ⟨ae_of_all μX fun x ↦ ((integrable_isotropicGaussianPDF vIn).comp_sub_right x).congr
        (ae_of_all _ fun u ↦ (gaussKernel_apply N vIn u x).symm), ?_⟩
    refine (integrable_const (1 : ℝ)).congr (ae_of_all μX fun x ↦ ?_)
    dsimp only; simp_rw [Real.norm_of_nonneg (gaussKernel_nonneg vIn _ x)]
    exact (hker_one x).symm
  have heq : condSmoothedJointDensity μX (fun _ ↦ 1) vIn =
      fun u ↦ ∫ x, gaussKernel N vIn u x ∂μX := by
    ext u; simp [condSmoothedJointDensity_apply]
  rw [isProbabilityDensity_iff]
  refine ⟨fun u ↦ (condSmoothedJointDensity_one_pos μX hv u).le, heq ▸ hprod.integral_prod_left, ?_⟩
  rw [heq, integral_integral_swap hprod]
  simp_rw [hker_one]; simp [Measure.real]

/-- Unconditional denoiser Tweedie specialization (`lik ≡ 1`): for any probability measure `μX`
and `vIn > 0`, the unconditional posterior mean equals `xIn + vIn • scoreFn p xIn`. -/
theorem condSmoothedPosteriorMean_one_eq_sisoPosteriorMean {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μX]
    {vIn : ℝ} (hv : 0 < vIn) (xIn : EuclideanSpace ℝ (Fin N)) :
    condSmoothedPosteriorMean μX (fun _ ↦ 1) vIn xIn =
      sisoPosteriorMean xIn vIn (scoreFn (condSmoothedJointDensity μX (fun _ ↦ 1) vIn) xIn) :=
  condSmoothedPosteriorMean_eq_sisoPosteriorMean μX measurable_const (fun _ ↦ zero_le_one)
    ⟨1, fun _ ↦ le_rfl⟩ hv (condSmoothedJointDensity_one_pos μX hv xIn)

/-- Nonlinear additive Gaussian measurement specialization $Y = f(X) + W$ with
$W \sim \mathcal{N}(\bm{0}, \sigma_N^2 \bm{I}_M)$: conditional Tweedie's formula holds
everywhere. -/
theorem condSmoothedPosteriorMean_nonlinear_awgn {N M : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μX]
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)} (hf : Measurable f)
    {vIn sigmaN2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaN2)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    condSmoothedPosteriorMean μX (fun x ↦ gaussKernel M sigmaN2 y (f x)) vIn xIn =
      sisoPosteriorMean xIn vIn (scoreFn
        (condSmoothedJointDensity μX (fun x ↦ gaussKernel M sigmaN2 y (f x)) vIn) xIn) := by
  have hmeas := (continuous_gaussKernel_right sigmaN2 y).measurable.comp hf
  have hbdd : ∃ C, ∀ x, gaussKernel M sigmaN2 y (f x) ≤ C :=
    ⟨(2 * Real.pi * sigmaN2) ^ (-(M : ℝ) / 2), fun x ↦ gaussKernel_le_const hσ y (f x)⟩
  exact condSmoothedPosteriorMean_eq_sisoPosteriorMean μX hmeas
    (fun x ↦ gaussKernel_nonneg sigmaN2 y (f x)) hbdd hv
    (condSmoothedJointDensity_pos_of_pos μX hmeas hbdd
      (fun x ↦ gaussKernel_pos hσ y (f x)) hv xIn)

end ConditionalTweedie

/-! ### 2. Extrinsic Output and Gaussian Reproducibility -/

section ExtrinsicAndReproducibility

/-- Gaussian density reproducibility: for `vIn > 0`, `vOut > 0`, posterior variance
`vPost = (vIn⁻¹ + vOut⁻¹)⁻¹`, and posterior mean `xPost = vPost • (vIn⁻¹ • xIn + vOut⁻¹ • xOut)`,
the product of input and extrinsic Gaussian kernels factors into an `x`-independent Gaussian times
the posterior Gaussian kernel at `x`. -/
theorem gaussKernel_mul_gaussKernel_eq {N : ℕ} {vIn vOut : ℝ} (hvIn : 0 < vIn) (hvOut : 0 < vOut)
    (xIn xOut x : EuclideanSpace ℝ (Fin N)) :
    let vPost := (vIn⁻¹ + vOut⁻¹)⁻¹
    let xPost := vPost • (vIn⁻¹ • xIn + vOut⁻¹ • xOut)
    gaussKernel N vIn xIn x * gaussKernel N vOut xOut x =
      gaussKernel N (vIn + vOut) xIn xOut * gaussKernel N vPost xPost x := by
  intro vPost xPost
  have hsum : 0 < vIn + vOut := add_pos hvIn hvOut
  have hvPost : 0 < vPost := inv_pos.mpr (add_pos (inv_pos.mpr hvIn) (inv_pos.mpr hvOut))
  have hvPost_eq : vPost = vIn * vOut / (vIn + vOut) := by
    dsimp [vPost]; field_simp [hvIn.ne', hvOut.ne', hsum.ne']; ring
  rw [gaussKernel_of_pos hvIn, gaussKernel_of_pos hvOut, gaussKernel_of_pos hsum,
    gaussKernel_of_pos hvPost]
  have hpref : (2 * Real.pi * vIn) ^ (-(N : ℝ) / 2) * (2 * Real.pi * vOut) ^ (-(N : ℝ) / 2) =
      (2 * Real.pi * (vIn + vOut)) ^ (-(N : ℝ) / 2) * (2 * Real.pi * vPost) ^ (-(N : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; rw [hvPost_eq]; field_simp [hsum.ne']
  have hexp : -‖xIn - x‖ ^ 2 / (2 * vIn) + (-‖xOut - x‖ ^ 2 / (2 * vOut)) =
      -‖xIn - xOut‖ ^ 2 / (2 * (vIn + vOut)) + (-‖xPost - x‖ ^ 2 / (2 * vPost)) := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, neg_div, Finset.sum_div,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, neg_div, Finset.sum_div,
      ← Finset.sum_neg_distrib, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xPost, hvPost_eq]
    field_simp [hvIn.ne', hvOut.ne', hsum.ne']; ring
  rw [mul_mul_mul_comm, ← Real.exp_add, hpref, hexp, Real.exp_add, mul_mul_mul_comm]

/-- Strict positivity of `sisoPosteriorVar vIn alpha` when `vIn > 0` and `alpha > 0`. -/
theorem sisoPosteriorVar_pos {vIn alpha : ℝ} (hv : 0 < vIn) (hα : 0 < alpha) :
    0 < sisoPosteriorVar vIn alpha := by rw [sisoPosteriorVar_apply]; exact mul_pos hv hα

/-- Strict positivity of `sisoExtrinsicVar vIn alpha` when `vIn > 0` and `0 < alpha < 1`. -/
theorem sisoExtrinsicVar_pos {vIn alpha : ℝ} (hv : 0 < vIn) (hα₀ : 0 < alpha) (hα₁ : alpha < 1) :
    0 < sisoExtrinsicVar vIn alpha := by
  rw [sisoExtrinsicVar_apply]; have : 0 < 1 - alpha := sub_pos.mpr hα₁; positivity

/-- Extrinsic precision identity: for `vIn ≠ 0` and `alpha ≠ 0, 1`, `(sisoExtrinsicVar vIn alpha)⁻¹`
equals both `(1 - alpha) / (vIn * alpha)` and `(sisoPosteriorVar vIn alpha)⁻¹ - vIn⁻¹`. -/
theorem inv_sisoExtrinsicVar {vIn alpha : ℝ} (hv : vIn ≠ 0) (hα₀ : alpha ≠ 0) (hα₁ : alpha ≠ 1) :
    (sisoExtrinsicVar vIn alpha)⁻¹ = (1 - alpha) / (vIn * alpha) ∧
      (sisoExtrinsicVar vIn alpha)⁻¹ = (sisoPosteriorVar vIn alpha)⁻¹ - vIn⁻¹ := by
  have hsub : 1 - alpha ≠ 0 := sub_ne_zero.mpr hα₁.symm
  rw [sisoExtrinsicVar_apply, sisoPosteriorVar_apply]; constructor <;> field_simp [hv, hα₀, hsub]

/-- Gaussian precision-sum relation `(sisoPosteriorVar vIn alpha)⁻¹ = vIn⁻¹ + vOut⁻¹` and
uniqueness of solving it for `vOut = sisoExtrinsicVar vIn alpha`. -/
theorem inv_sisoPosteriorVar_eq_add_inv {vIn alpha : ℝ} (hv : 0 < vIn) (hα₀ : 0 < alpha)
    (hα₁ : alpha < 1) :
    (sisoPosteriorVar vIn alpha)⁻¹ = vIn⁻¹ + (sisoExtrinsicVar vIn alpha)⁻¹ ∧
      ∀ vOut : ℝ, vOut ≠ 0 →
        ((sisoPosteriorVar vIn alpha)⁻¹ = vIn⁻¹ + vOut⁻¹ ↔ vOut = sisoExtrinsicVar vIn alpha) := by
  have hinv := (inv_sisoExtrinsicVar hv.ne' hα₀.ne' hα₁.ne).2
  refine ⟨by linarith, fun vOut _ ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h]; linarith⟩⟩
  exact inv_injective (by linarith : vOut⁻¹ = (sisoExtrinsicVar vIn alpha)⁻¹)

/-- Equivalence between `vPost⁻¹ • xPost = vIn⁻¹ • xIn + vOut⁻¹ • xOut` and
`xPost = alpha • xIn + (1 - alpha) • xOut` for `vPost = sisoPosteriorVar vIn alpha` and
`vOut = sisoExtrinsicVar vIn alpha`. -/
theorem precision_weighted_mean_iff_convex_comb {N : ℕ} {vIn alpha : ℝ} (hv : 0 < vIn)
    (hα₀ : 0 < alpha) (hα₁ : alpha < 1) (xPost xIn xOut : EuclideanSpace ℝ (Fin N)) :
    (sisoPosteriorVar vIn alpha)⁻¹ • xPost =
        vIn⁻¹ • xIn + (sisoExtrinsicVar vIn alpha)⁻¹ • xOut ↔
      xPost = alpha • xIn + (1 - alpha) • xOut := by
  have hvp : sisoPosteriorVar vIn alpha ≠ 0 := (sisoPosteriorVar_pos hv hα₀).ne'
  have hinv := (inv_sisoExtrinsicVar hv.ne' hα₀.ne' hα₁.ne).1
  have hc1 : sisoPosteriorVar vIn alpha * vIn⁻¹ = alpha := by
    rw [sisoPosteriorVar_apply]; field_simp [hv.ne']
  have hc2 : sisoPosteriorVar vIn alpha * (sisoExtrinsicVar vIn alpha)⁻¹ = 1 - alpha := by
    rw [hinv, sisoPosteriorVar_apply]; field_simp [hv.ne', hα₀.ne']
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [smul_add, smul_smul, mul_inv_cancel₀ hvp, one_smul, hc1, hc2] using
      congr_arg (sisoPosteriorVar vIn alpha • ·) h
  · rw [h, smul_add, smul_smul, smul_smul, hinv, sisoPosteriorVar_apply]
    congr 2 <;> field_simp [hv.ne', hα₀.ne']

/-- Solving `xPost = alpha • xIn + (1 - alpha) • xOut` for `xOut` when `alpha ≠ 1` yields the
Onsager-corrected extrinsic mean `sisoExtrinsicMean xPost xIn alpha`. -/
theorem convex_comb_iff_sisoExtrinsicMean {N : ℕ} {alpha : ℝ} (hα₁ : alpha ≠ 1)
    (xPost xIn xOut : EuclideanSpace ℝ (Fin N)) :
    xPost = alpha • xIn + (1 - alpha) • xOut ↔ xOut = sisoExtrinsicMean xPost xIn alpha := by
  have hsub : 1 - alpha ≠ 0 := sub_ne_zero.mpr hα₁.symm
  rw [sisoExtrinsicMean_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_smul, mul_inv_cancel₀ hsub, one_smul, add_sub_cancel]⟩
  rw [← eq_sub_iff_add_eq'.mpr h.symm, smul_smul, inv_mul_cancel₀ hsub, one_smul]

/-- Expanded score representation of the SISO extrinsic output:
`(sisoUpdateFromScore xIn vIn s J).xOut = (1 - alpha)⁻¹ • (vIn • s + (1 - alpha) • xIn)` where
`alpha = onsagerCoeff N vIn J`. -/
theorem sisoUpdateFromScore_xOut_expanded {N : ℕ} (xIn : EuclideanSpace ℝ (Fin N)) (vIn : ℝ)
    (s : EuclideanSpace ℝ (Fin N)) (J : ℝ) :
    (sisoUpdateFromScore xIn vIn s J).xOut =
      (1 - onsagerCoeff N vIn J)⁻¹ • (vIn • s + (1 - onsagerCoeff N vIn J) • xIn) := by
  rw [sisoUpdateFromScore_xOut, sisoExtrinsicMean_apply, sisoPosteriorMean_apply]
  congr 1; rw [sub_smul, one_smul]; abel

/-- For `N > 0`, `vIn > 0`, and `J ≠ 0`, the Onsager-corrected SISO extrinsic mean simplifies to
`xIn + ((N : ℝ) / J) • s`. -/
theorem sisoUpdateFromScore_xOut_eq_add_div_smul {N : ℕ} (hN : 0 < N) {vIn : ℝ} (hv : 0 < vIn)
    (xIn s : EuclideanSpace ℝ (Fin N)) {J : ℝ} (hJ : J ≠ 0) :
    (sisoUpdateFromScore xIn vIn s J).xOut = xIn + ((N : ℝ) / J) • s := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have h1 : 1 - onsagerCoeff N vIn J = (vIn / (N : ℝ)) * J := by rw [onsagerCoeff_apply]; ring
  have hne : 1 - onsagerCoeff N vIn J ≠ 0 := h1 ▸ mul_ne_zero (div_ne_zero hv.ne' hN_ne) hJ
  rw [sisoUpdateFromScore_xOut_expanded, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ hne, one_smul, add_comm]
  congr 2; rw [h1]; field_simp [hv.ne', hN_ne, hJ]

end ExtrinsicAndReproducibility

end Papers.arxiv_2601_07095
