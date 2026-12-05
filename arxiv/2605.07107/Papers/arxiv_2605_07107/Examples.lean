module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leighton P. Barnes and Alex Dytso,
   "Sub-Gaussian Concentration and Entropic Normality of the Maximum Likelihood Estimator",
   arXiv:2605.07107v4, https://arxiv.org/abs/2605.07107v4.
   Original paper copyright (c) 2026 the author(s), licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07107.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Non-Exponential-Family Maximum Likelihood Examples and Lipschitz Envelope Verification

Formalizes the three non-exponential-family parametric models from Subsection II-C and Appendices
A, B, and C of Barnes and Dytso, *Sub-Gaussian Concentration and Entropic Normality of the Maximum
Likelihood Estimator*: the Pearson Type IV location family, the logistic location family, and the
Cauchy scale family. For each model, we derive the exact score function $s_\theta(x)$, the score
derivative $s'_\theta(x)$, the second derivative of the score, uniform Lipschitz envelope bounds,
and full instantiations of the sub-Gaussian log-likelihood Lipschitz condition
(`Papers.arxiv_2605_07107.HasSubGaussianLogLikLipschitz`) and sub-exponential score-derivative
Lipschitz condition (`Papers.arxiv_2605_07107.HasSubExponentialScoreDerivLipschitz`).

## Main declarations

* `Papers.arxiv_2605_07107.pearsonTypeIVKernel`,
  `Papers.arxiv_2605_07107.continuous_pearsonTypeIVKernel`,
  `Papers.arxiv_2605_07107.integrable_pearsonTypeIVKernel`,
  `Papers.arxiv_2605_07107.integral_pearsonTypeIVKernel_pos`,
  `Papers.arxiv_2605_07107.pearsonTypeIVPDF`,
  `Papers.arxiv_2605_07107.isProbabilityDensity_pearsonTypeIVPDF`,
  `Papers.arxiv_2605_07107.scoreFun_pearsonTypeIVPDF`,
  `Papers.arxiv_2605_07107.scoreDerivFun_pearsonTypeIVPDF`,
  `Papers.arxiv_2605_07107.abs_scoreFun_pearsonTypeIVPDF_le`,
  `Papers.arxiv_2605_07107.hasSubGaussianLogLikLipschitz_pearsonTypeIVPDF`,
  `Papers.arxiv_2605_07107.hasSubExponentialScoreDerivLipschitz_pearsonTypeIVPDF`:
  Pearson Type IV location family kernel, kernel continuity, integrability and positive normalizing
  integral for $\sigma > 0$ and $m > 1/2$, normalized probability density, closed-form score and
  score derivatives, Appendix A maximization bounds, and verification of the regularity conditions.
* `Papers.arxiv_2605_07107.logisticPDF`,
  `Papers.arxiv_2605_07107.isProbabilityDensity_logisticPDF`,
  `Papers.arxiv_2605_07107.scoreFun_logisticPDF`,
  `Papers.arxiv_2605_07107.scoreDerivFun_logisticPDF`,
  `Papers.arxiv_2605_07107.abs_scoreFun_logisticPDF_le_one`,
  `Papers.arxiv_2605_07107.modelFisherInfo_logisticPDF_pos`,
  `Papers.arxiv_2605_07107.hasSubGaussianLogLikLipschitz_logisticPDF`,
  `Papers.arxiv_2605_07107.hasSubExponentialScoreDerivLipschitz_logisticPDF`,
  `Papers.arxiv_2605_07107.logisticPDF_joint_regularity`:
  logistic location family density, normalization, hyperbolic-function score and score derivative,
  centered score expectation and positive Fisher information, Appendix B bounds, verification of
  the regularity conditions, and joint intended-domain regularity witness.
* `Papers.arxiv_2605_07107.cauchyScalePDF`,
  `Papers.arxiv_2605_07107.isProbabilityDensity_cauchyScalePDF`,
  `Papers.arxiv_2605_07107.scoreFun_cauchyScalePDF`,
  `Papers.arxiv_2605_07107.scoreDerivFun_cauchyScalePDF`,
  `Papers.arxiv_2605_07107.abs_scoreFun_cauchyScalePDF_le_inv_min`,
  `Papers.arxiv_2605_07107.hasSubGaussianLogLikLipschitz_cauchyScalePDF`,
  `Papers.arxiv_2605_07107.hasSubExponentialScoreDerivLipschitz_cauchyScalePDF`:
  Cauchy scale family density, normalization, closed-form score and score derivative, Appendix C
  bounds on compact domains bounded away from zero, and verification of the regularity conditions.

## Source correspondence

* Subsection II-C (`ITW_v3_extended.tex`, lines 380–401) and Appendix A
  (`\label{app:pearson_lipt_sub_gaussianity}`, lines 797–823):
  `Papers.arxiv_2605_07107.pearsonTypeIVKernel`,
  `Papers.arxiv_2605_07107.integrable_pearsonTypeIVKernel`,
  `Papers.arxiv_2605_07107.integral_pearsonTypeIVKernel_pos`,
  `Papers.arxiv_2605_07107.pearsonTypeIVPDF`,
  `Papers.arxiv_2605_07107.isProbabilityDensity_pearsonTypeIVPDF`,
  `Papers.arxiv_2605_07107.scoreFun_pearsonTypeIVPDF`,
  `Papers.arxiv_2605_07107.scoreDerivFun_pearsonTypeIVPDF`,
  `Papers.arxiv_2605_07107.two_mul_abs_div_sq_add_sq_le`,
  `Papers.arxiv_2605_07107.abs_mul_div_sq_add_sq_le`,
  `Papers.arxiv_2605_07107.abs_scoreFun_pearsonTypeIVPDF_le`,
  `Papers.arxiv_2605_07107.hasSubGaussianLogLikLipschitz_pearsonTypeIVPDF`,
  `Papers.arxiv_2605_07107.hasSubExponentialScoreDerivLipschitz_pearsonTypeIVPDF`.
* Subsection II-C (`ITW_v3_extended.tex`, lines 402–417) and Appendix B
  (`\label{app:liptschits_for_logistic}`, lines 825–837):
  `Papers.arxiv_2605_07107.logisticPDF`,
  `Papers.arxiv_2605_07107.isProbabilityDensity_logisticPDF`,
  `Papers.arxiv_2605_07107.scoreFun_logisticPDF`,
  `Papers.arxiv_2605_07107.scoreDerivFun_logisticPDF`,
  `Papers.arxiv_2605_07107.abs_scoreFun_logisticPDF_le_one`,
  `Papers.arxiv_2605_07107.abs_scoreDerivFun_logisticPDF_le_half`,
  `Papers.arxiv_2605_07107.abs_deriv_scoreDerivFun_logisticPDF_le_half`,
  `Papers.arxiv_2605_07107.hasSubGaussianLogLikLipschitz_logisticPDF`,
  `Papers.arxiv_2605_07107.hasSubExponentialScoreDerivLipschitz_logisticPDF`,
  `Papers.arxiv_2605_07107.logisticPDF_joint_regularity`.
* Subsection II-C (`ITW_v3_extended.tex`, lines 418–436) and Appendix C
  (`\label{app:example:Cauchy}`, lines 839–859):
  `Papers.arxiv_2605_07107.cauchyScalePDF`,
  `Papers.arxiv_2605_07107.isProbabilityDensity_cauchyScalePDF`,
  `Papers.arxiv_2605_07107.scoreFun_cauchyScalePDF`,
  `Papers.arxiv_2605_07107.scoreDerivFun_cauchyScalePDF`,
  `Papers.arxiv_2605_07107.abs_scoreFun_cauchyScalePDF_le_inv`,
  `Papers.arxiv_2605_07107.abs_scoreFun_cauchyScalePDF_le_inv_min`,
  `Papers.arxiv_2605_07107.hasSubGaussianLogLikLipschitz_cauchyScalePDF`,
  `Papers.arxiv_2605_07107.hasSubExponentialScoreDerivLipschitz_cauchyScalePDF`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_07107

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Pearson Type IV Location Family and Appendix A Bounds -/

/-- Unnormalized kernel of the Pearson Type IV location family with scale parameter $\sigma > 0$,
shape parameter $m > 1/2$, skewness parameter $\nu \in \mathbb{R}$, and location parameter
$\theta \in \mathbb{R}$:
$$k_{\sigma,m,\nu}(x \mid \theta) =
  \left(1 + \frac{(x - \theta)^2}{\sigma^2}\right)^{-m}
  \exp\!\left(\nu \arctan\frac{x - \theta}{\sigma}\right).$$ -/
noncomputable def pearsonTypeIVKernel (σ m ν θ x : ℝ) : ℝ :=
  (1 + (x - θ) ^ 2 / σ ^ 2) ^ (-m) * Real.exp (ν * Real.arctan ((x - θ) / σ))

/-- Definitional unfolding of `Papers.arxiv_2605_07107.pearsonTypeIVKernel`. -/
theorem pearsonTypeIVKernel_def (σ m ν θ x : ℝ) :
    pearsonTypeIVKernel σ m ν θ x =
      (1 + (x - θ) ^ 2 / σ ^ 2) ^ (-m) * Real.exp (ν * Real.arctan ((x - θ) / σ)) := rfl

/-- Evaluation of `Papers.arxiv_2605_07107.pearsonTypeIVKernel` at
$(\sigma, m, \nu, \theta, x)$. -/
@[simp, grind =]
theorem pearsonTypeIVKernel_apply (σ m ν θ x : ℝ) :
    pearsonTypeIVKernel σ m ν θ x =
      (1 + (x - θ) ^ 2 / σ ^ 2) ^ (-m) * Real.exp (ν * Real.arctan ((x - θ) / σ)) := rfl

/-- The Pearson Type IV kernel is strictly positive for all real parameters and arguments. -/
theorem pearsonTypeIVKernel_pos (σ m ν θ x : ℝ) :
    0 < pearsonTypeIVKernel σ m ν θ x := by
  rw [pearsonTypeIVKernel_def]
  have h_base : 0 < 1 + (x - θ) ^ 2 / σ ^ 2 := by positivity
  exact mul_pos (Real.rpow_pos_of_pos h_base (-m)) (Real.exp_pos _)

/-- The Pearson Type IV kernel is nonnegative everywhere. -/
theorem pearsonTypeIVKernel_nonneg (σ m ν θ x : ℝ) :
    0 ≤ pearsonTypeIVKernel σ m ν θ x :=
  (pearsonTypeIVKernel_pos σ m ν θ x).le

/-- The Pearson Type IV kernel is continuous in $x$ for $\sigma > 0$. -/
@[fun_prop]
theorem continuous_pearsonTypeIVKernel {σ : ℝ} (hσ : 0 < σ) (m ν θ : ℝ) :
    Continuous (pearsonTypeIVKernel σ m ν θ) := by
  unfold pearsonTypeIVKernel
  have h_quad : Continuous fun x : ℝ ↦ 1 + (x - θ) ^ 2 / σ ^ 2 :=
    continuous_const.add (((continuous_id.sub continuous_const).pow 2).div_const (σ ^ 2))
  refine (h_quad.rpow_const fun x ↦ Or.inl ?_).mul (by fun_prop)
  exact (add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg _) (sq_pos_of_pos hσ).le)).ne'

/-- For $\sigma > 0$ and $m > 1/2$, the Pearson Type IV kernel is integrable with respect to
Lebesgue measure on $\mathbb{R}$. -/
theorem integrable_pearsonTypeIVKernel {σ m : ℝ} (hσ : 0 < σ) (hm : 1 / 2 < m) (ν θ : ℝ) :
    Integrable (pearsonTypeIVKernel σ m ν θ) volume := by
  have h_fin : (Module.finrank ℝ ℝ : ℝ) < 2 * m := by simp [Module.finrank_self]; linarith
  have h_base : Integrable (fun u : ℝ ↦ (1 + u ^ 2) ^ (-m)) volume := by
    have h_eq : (fun u : ℝ ↦ (1 + u ^ 2) ^ (-m)) =
        fun u : ℝ ↦ ((1 : ℝ) + ‖u‖ ^ 2) ^ (-(2 * m) / 2) := by
      ext u; rw [Real.norm_eq_abs, sq_abs]; congr 1; ring
    rw [h_eq]; exact integrable_rpow_neg_one_add_norm_sq h_fin
  have h_shift : Integrable (fun x : ℝ ↦ (1 + (x - θ) ^ 2 / σ ^ 2) ^ (-m)) volume := by
    simpa only [div_pow] using (h_base.comp_div hσ.ne').comp_sub_right θ
  refine (h_shift.mul_const (Real.exp (|ν| * (Real.pi / 2)))).mono'
    (continuous_pearsonTypeIVKernel hσ m ν θ).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (pearsonTypeIVKernel_nonneg σ m ν θ x), pearsonTypeIVKernel_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h_atan : |Real.arctan ((x - θ) / σ)| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  exact (le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h_atan (abs_nonneg ν))

/-- For $\sigma > 0$ and $m > 1/2$, the normalizing Lebesgue integral of the Pearson Type IV
kernel is strictly positive. -/
theorem integral_pearsonTypeIVKernel_pos {σ m : ℝ} (hσ : 0 < σ) (hm : 1 / 2 < m) (ν θ : ℝ) :
    0 < ∫ u : ℝ, pearsonTypeIVKernel σ m ν θ u := by
  rw [integral_pos_iff_support_of_nonneg (pearsonTypeIVKernel_nonneg σ m ν θ)
    (integrable_pearsonTypeIVKernel hσ hm ν θ)]
  have h_supp : Function.support (pearsonTypeIVKernel σ m ν θ) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun u ↦ (pearsonTypeIVKernel_pos σ m ν θ u).ne'
  simp [h_supp]

/-- Location-shift relation for the Pearson Type IV kernel:
$k_{\sigma,m,\nu}(x \mid \theta) = k_{\sigma,m,\nu}(x - \theta \mid 0)$. -/
theorem pearsonTypeIVKernel_eq_zero_sub (σ m ν θ x : ℝ) :
    pearsonTypeIVKernel σ m ν θ x = pearsonTypeIVKernel σ m ν 0 (x - θ) := by
  simp [pearsonTypeIVKernel]

/-- The normalizing Lebesgue integral of the Pearson Type IV kernel is invariant under location
shifts $\theta \in \mathbb{R}$. -/
theorem integral_pearsonTypeIVKernel_eq (σ m ν θ : ℝ) :
    (∫ y : ℝ, pearsonTypeIVKernel σ m ν θ y) = ∫ u : ℝ, pearsonTypeIVKernel σ m ν 0 u := by
  simp_rw [pearsonTypeIVKernel_eq_zero_sub σ m ν θ]
  exact integral_sub_right_eq_self (fun u ↦ pearsonTypeIVKernel σ m ν 0 u) θ

/-- Normalized probability density of the Pearson Type IV location family:
$$f(x \mid \theta) = \frac{k_{\sigma,m,\nu}(x \mid \theta)}
  {\int_{\mathbb{R}} k_{\sigma,m,\nu}(y \mid \theta)\,dy}.$$ -/
noncomputable def pearsonTypeIVPDF (σ m ν θ x : ℝ) : ℝ :=
  pearsonTypeIVKernel σ m ν θ x / ∫ y : ℝ, pearsonTypeIVKernel σ m ν θ y

/-- Definitional unfolding of `Papers.arxiv_2605_07107.pearsonTypeIVPDF`. -/
theorem pearsonTypeIVPDF_def (σ m ν θ x : ℝ) :
    pearsonTypeIVPDF σ m ν θ x =
      pearsonTypeIVKernel σ m ν θ x / ∫ y : ℝ, pearsonTypeIVKernel σ m ν θ y := rfl

/-- Evaluation of `Papers.arxiv_2605_07107.pearsonTypeIVPDF` at $(\sigma, m, \nu, \theta, x)$. -/
@[simp, grind =]
theorem pearsonTypeIVPDF_apply (σ m ν θ x : ℝ) :
    pearsonTypeIVPDF σ m ν θ x =
      pearsonTypeIVKernel σ m ν θ x / ∫ y : ℝ, pearsonTypeIVKernel σ m ν θ y := rfl

/-- Representation of `pearsonTypeIVPDF` with the $\theta$-independent normalizing integral
$\int_{\mathbb{R}} k_{\sigma,m,\nu}(u \mid 0)\,du$. -/
theorem pearsonTypeIVPDF_eq_div_integral_zero (σ m ν θ x : ℝ) :
    pearsonTypeIVPDF σ m ν θ x =
      pearsonTypeIVKernel σ m ν θ x / ∫ u : ℝ, pearsonTypeIVKernel σ m ν 0 u := by
  rw [pearsonTypeIVPDF_def, integral_pearsonTypeIVKernel_eq]

/-- For $\sigma > 0$ and $m > 1/2$, `pearsonTypeIVPDF` is strictly positive everywhere. -/
theorem pearsonTypeIVPDF_pos {σ m : ℝ} (hσ : 0 < σ) (hm : 1 / 2 < m) (ν θ x : ℝ) :
    0 < pearsonTypeIVPDF σ m ν θ x := by
  rw [pearsonTypeIVPDF_eq_div_integral_zero]
  exact div_pos (pearsonTypeIVKernel_pos σ m ν θ x) (integral_pearsonTypeIVKernel_pos hσ hm ν 0)

/-- For $\sigma > 0$ and $m > 1/2$, `pearsonTypeIVPDF` is a valid probability density on
$\mathbb{R}$ for every skewness parameter $\nu \in \mathbb{R}$ and location parameter
$\theta \in \mathbb{R}$. -/
theorem isProbabilityDensity_pearsonTypeIVPDF {σ m : ℝ} (hσ : 0 < σ) (hm : 1 / 2 < m)
    (ν θ : ℝ) :
    IsProbabilityDensity (pearsonTypeIVPDF σ m ν θ) := by
  rw [isProbabilityDensity_iff]
  have hZ : 0 < ∫ u : ℝ, pearsonTypeIVKernel σ m ν 0 u :=
    integral_pearsonTypeIVKernel_pos hσ hm ν 0
  refine ⟨fun x ↦ (pearsonTypeIVPDF_pos hσ hm ν θ x).le,
    (integrable_pearsonTypeIVKernel hσ hm ν θ).div_const _, ?_⟩
  simp_rw [pearsonTypeIVPDF_eq_div_integral_zero]
  rw [integral_div, integral_pearsonTypeIVKernel_eq, div_self hZ.ne']

/-- Pointwise logarithm of the Pearson Type IV kernel:
$$\log k_{\sigma,m,\nu}(x \mid \theta) =
  -m \log\!\left(1 + \frac{(x - \theta)^2}{\sigma^2}\right)
  + \nu \arctan\frac{x - \theta}{\sigma}.$$ -/
theorem log_pearsonTypeIVKernel (σ m ν θ x : ℝ) :
    Real.log (pearsonTypeIVKernel σ m ν θ x) =
      -m * Real.log (1 + (x - θ) ^ 2 / σ ^ 2) + ν * Real.arctan ((x - θ) / σ) := by
  have h_base : 0 < 1 + (x - θ) ^ 2 / σ ^ 2 := by positivity
  rw [pearsonTypeIVKernel_def,
    Real.log_mul (Real.rpow_pos_of_pos h_base (-m)).ne' (Real.exp_ne_zero _),
    Real.log_rpow h_base, Real.log_exp]

/-- Pointwise parameter derivative of the log-kernel of the Pearson Type IV location family for
$\sigma > 0$:
$$\frac{\partial}{\partial \theta} \log k_{\sigma,m,\nu}(x \mid \theta) =
  \frac{2m(x - \theta)}{\sigma^2 + (x - \theta)^2}
  - \frac{\nu\sigma}{\sigma^2 + (x - \theta)^2}.$$ -/
theorem hasDerivAt_log_pearsonTypeIVKernel {σ : ℝ} (hσ : 0 < σ) (m ν θ x : ℝ) :
    HasDerivAt (fun u ↦ Real.log (pearsonTypeIVKernel σ m ν u x))
      (2 * m * (x - θ) / (σ ^ 2 + (x - θ) ^ 2) - ν * σ / (σ ^ 2 + (x - θ) ^ 2)) θ := by
  have h_eq : (fun u ↦ Real.log (pearsonTypeIVKernel σ m ν u x)) =
      fun u ↦ -m * Real.log (1 + (x - u) ^ 2 / σ ^ 2) + ν * Real.arctan ((x - u) / σ) := by
    ext u; exact log_pearsonTypeIVKernel σ m ν u x
  rw [h_eq]
  have h_sub : HasDerivAt (fun u : ℝ ↦ x - u) (-1) θ := by
    simpa using (hasDerivAt_const θ x).fun_sub (hasDerivAt_id θ)
  have h_sq : HasDerivAt (fun u : ℝ ↦ (x - u) ^ 2) (2 * (x - θ) * (-1)) θ := by
    simpa using h_sub.fun_pow 2
  have h_quad : HasDerivAt (fun u : ℝ ↦ 1 + (x - u) ^ 2 / σ ^ 2)
      (2 * (x - θ) * (-1) / σ ^ 2) θ := by
    simpa using (h_sq.div_const (σ ^ 2)).const_add 1
  have h_base_pos : 0 < 1 + (x - θ) ^ 2 / σ ^ 2 := by positivity
  have h_log : HasDerivAt (fun u : ℝ ↦ -m * Real.log (1 + (x - u) ^ 2 / σ ^ 2))
      (-m * ((2 * (x - θ) * (-1) / σ ^ 2) / (1 + (x - θ) ^ 2 / σ ^ 2))) θ :=
    (h_quad.log h_base_pos.ne').const_mul (-m)
  have h_div : HasDerivAt (fun u : ℝ ↦ (x - u) / σ) (-1 / σ) θ := h_sub.div_const σ
  have h_atan : HasDerivAt (fun u : ℝ ↦ ν * Real.arctan ((x - u) / σ))
      (ν * (1 / (1 + ((x - θ) / σ) ^ 2) * (-1 / σ))) θ := h_div.arctan.const_mul ν
  refine (h_log.fun_add h_atan).congr_deriv ?_
  have h_denom_pos : 0 < σ ^ 2 + (x - θ) ^ 2 := by positivity
  field_simp [hσ.ne', h_denom_pos.ne']
  ring

private theorem hasDerivAt_log_pearsonTypeIVPDF_of_integral_ne_zero {σ m ν : ℝ} (hσ : 0 < σ)
    (hZ : (∫ u : ℝ, pearsonTypeIVKernel σ m ν 0 u) ≠ 0) (θ x : ℝ) :
    HasDerivAt (fun u ↦ Real.log (pearsonTypeIVPDF σ m ν u x))
      (2 * m * (x - θ) / (σ ^ 2 + (x - θ) ^ 2) - ν * σ / (σ ^ 2 + (x - θ) ^ 2)) θ := by
  have h_eq : (fun u ↦ Real.log (pearsonTypeIVPDF σ m ν u x)) =
      fun u ↦ Real.log (pearsonTypeIVKernel σ m ν u x) -
        Real.log (∫ y : ℝ, pearsonTypeIVKernel σ m ν 0 y) := by
    ext u
    rw [pearsonTypeIVPDF_eq_div_integral_zero,
      Real.log_div (pearsonTypeIVKernel_pos σ m ν u x).ne' hZ]
  rw [h_eq]
  simpa using (hasDerivAt_log_pearsonTypeIVKernel hσ m ν θ x).sub_const
    (Real.log (∫ y : ℝ, pearsonTypeIVKernel σ m ν 0 y))

/-- Pointwise parameter derivative of the log-density of the Pearson Type IV location family for
$\sigma > 0$ and $m > 1/2$. -/
theorem hasDerivAt_log_pearsonTypeIVPDF {σ m : ℝ} (hσ : 0 < σ) (hm : 1 / 2 < m) (ν θ x : ℝ) :
    HasDerivAt (fun u ↦ Real.log (pearsonTypeIVPDF σ m ν u x))
      (2 * m * (x - θ) / (σ ^ 2 + (x - θ) ^ 2) - ν * σ / (σ ^ 2 + (x - θ) ^ 2)) θ :=
  hasDerivAt_log_pearsonTypeIVPDF_of_integral_ne_zero hσ
    (integral_pearsonTypeIVKernel_pos hσ hm ν 0).ne' θ x

/-- Closed-form score function of the Pearson Type IV kernel for $\sigma > 0$:
$$s_\theta(x) = \frac{2m(x - \theta)}{\sigma^2 + (x - \theta)^2}
  - \frac{\nu\sigma}{\sigma^2 + (x - \theta)^2}.$$ -/
theorem scoreFun_pearsonTypeIVKernel {σ : ℝ} (hσ : 0 < σ) (m ν θ x : ℝ) :
    scoreFun (pearsonTypeIVKernel σ m ν) θ x =
      2 * m * (x - θ) / (σ ^ 2 + (x - θ) ^ 2) - ν * σ / (σ ^ 2 + (x - θ) ^ 2) := by
  rw [scoreFun_def]; exact (hasDerivAt_log_pearsonTypeIVKernel hσ m ν θ x).deriv

/-- Closed-form score function of the normalized Pearson Type IV density for $\sigma > 0$ and
$m > 1/2$:
$$s_\theta(x) = \frac{2m(x - \theta)}{\sigma^2 + (x - \theta)^2}
  - \frac{\nu\sigma}{\sigma^2 + (x - \theta)^2}.$$ -/
theorem scoreFun_pearsonTypeIVPDF {σ m : ℝ} (hσ : 0 < σ) (hm : 1 / 2 < m) (ν θ x : ℝ) :
    scoreFun (pearsonTypeIVPDF σ m ν) θ x =
      2 * m * (x - θ) / (σ ^ 2 + (x - θ) ^ 2) - ν * σ / (σ ^ 2 + (x - θ) ^ 2) := by
  rw [scoreFun_def]; exact (hasDerivAt_log_pearsonTypeIVPDF hσ hm ν θ x).deriv

/-- Parameter derivative of the score function of the Pearson Type IV kernel for $\sigma > 0$:
$$s'_\theta(x) = \frac{2m((x - \theta)^2 - \sigma^2) - 2\nu\sigma(x - \theta)}
  {(\sigma^2 + (x - \theta)^2)^2}.$$ -/
theorem hasDerivAt_scoreFun_pearsonTypeIVKernel {σ : ℝ} (hσ : 0 < σ) (m ν θ x : ℝ) :
    HasDerivAt (fun u ↦ scoreFun (pearsonTypeIVKernel σ m ν) u x)
      ((2 * m * ((x - θ) ^ 2 - σ ^ 2) - 2 * ν * σ * (x - θ)) /
        (σ ^ 2 + (x - θ) ^ 2) ^ 2) θ := by
  have h_eq : (fun u ↦ scoreFun (pearsonTypeIVKernel σ m ν) u x) =
      fun u ↦ (2 * m * (x - u) - ν * σ) / (σ ^ 2 + (x - u) ^ 2) := by
    ext u; rw [scoreFun_pearsonTypeIVKernel hσ, sub_div]
  rw [h_eq]
  have h_sub : HasDerivAt (fun u : ℝ ↦ x - u) (-1) θ := by
    simpa using (hasDerivAt_const θ x).fun_sub (hasDerivAt_id θ)
  have h_num : HasDerivAt (fun u : ℝ ↦ 2 * m * (x - u) - ν * σ) (2 * m * (-1)) θ := by
    simpa using (h_sub.const_mul (2 * m)).sub_const (ν * σ)
  have h_den : HasDerivAt (fun u : ℝ ↦ σ ^ 2 + (x - u) ^ 2) (2 * (x - θ) * (-1)) θ := by
    have h_sq : HasDerivAt (fun u : ℝ ↦ (x - u) ^ 2) (2 * (x - θ) * (-1)) θ := by
      simpa using h_sub.fun_pow 2
    simpa using h_sq.const_add (σ ^ 2)
  have h_den_pos : 0 < σ ^ 2 + (x - θ) ^ 2 := by positivity
  exact (h_num.fun_div h_den h_den_pos.ne').congr_deriv (by ring)

/-- Closed-form score derivative of the Pearson Type IV kernel for $\sigma > 0$:
$$s'_\theta(x) = \frac{2m((x - \theta)^2 - \sigma^2) - 2\nu\sigma(x - \theta)}
  {(\sigma^2 + (x - \theta)^2)^2}.$$ -/
theorem scoreDerivFun_pearsonTypeIVKernel {σ : ℝ} (hσ : 0 < σ) (m ν θ x : ℝ) :
    scoreDerivFun (pearsonTypeIVKernel σ m ν) θ x =
      (2 * m * ((x - θ) ^ 2 - σ ^ 2) - 2 * ν * σ * (x - θ)) /
        (σ ^ 2 + (x - θ) ^ 2) ^ 2 := by
  rw [scoreDerivFun_def]; exact (hasDerivAt_scoreFun_pearsonTypeIVKernel hσ m ν θ x).deriv

private theorem scoreDerivFun_pearsonTypeIVPDF_of_integral_ne_zero {σ m ν : ℝ} (hσ : 0 < σ)
    (hZ : (∫ u : ℝ, pearsonTypeIVKernel σ m ν 0 u) ≠ 0) (θ x : ℝ) :
    scoreDerivFun (pearsonTypeIVPDF σ m ν) θ x =
      scoreDerivFun (pearsonTypeIVKernel σ m ν) θ x := by
  have h_eq : (fun v ↦ scoreFun (pearsonTypeIVPDF σ m ν) v x) =
      fun v ↦ scoreFun (pearsonTypeIVKernel σ m ν) v x := by
    ext v
    rw [scoreFun_def, (hasDerivAt_log_pearsonTypeIVPDF_of_integral_ne_zero hσ hZ v x).deriv,
      scoreFun_pearsonTypeIVKernel hσ]
  rw [scoreDerivFun_def, h_eq, ← scoreDerivFun_def]

/-- Closed-form score derivative of the normalized Pearson Type IV density for $\sigma > 0$ and
$m > 1/2$:
$$s'_\theta(x) = \frac{2m((x - \theta)^2 - \sigma^2) - 2\nu\sigma(x - \theta)}
  {(\sigma^2 + (x - \theta)^2)^2}.$$ -/
theorem scoreDerivFun_pearsonTypeIVPDF {σ m : ℝ} (hσ : 0 < σ) (hm : 1 / 2 < m) (ν θ x : ℝ) :
    scoreDerivFun (pearsonTypeIVPDF σ m ν) θ x =
      (2 * m * ((x - θ) ^ 2 - σ ^ 2) - 2 * ν * σ * (x - θ)) /
        (σ ^ 2 + (x - θ) ^ 2) ^ 2 := by
  rw [scoreDerivFun_pearsonTypeIVPDF_of_integral_ne_zero hσ
    (integral_pearsonTypeIVKernel_pos hσ hm ν 0).ne', scoreDerivFun_pearsonTypeIVKernel hσ]

/-- Parameter derivative of the score derivative $s'_\theta(x)$ of the Pearson Type IV kernel for
$\sigma > 0$:
$$s''_\theta(x) =
  \frac{4m(x - \theta)((x - \theta)^2 - 3\sigma^2) + 2\nu\sigma(\sigma^2 - 3(x - \theta)^2)}
  {(\sigma^2 + (x - \theta)^2)^3}.$$ -/
theorem hasDerivAt_scoreDerivFun_pearsonTypeIVKernel {σ : ℝ} (hσ : 0 < σ) (m ν θ x : ℝ) :
    HasDerivAt (fun u ↦ scoreDerivFun (pearsonTypeIVKernel σ m ν) u x)
      ((4 * m * (x - θ) * ((x - θ) ^ 2 - 3 * σ ^ 2) +
        2 * ν * σ * (σ ^ 2 - 3 * (x - θ) ^ 2)) /
        (σ ^ 2 + (x - θ) ^ 2) ^ 3) θ := by
  have h_eq : (fun u ↦ scoreDerivFun (pearsonTypeIVKernel σ m ν) u x) =
      fun u ↦ (2 * m * ((x - u) ^ 2 - σ ^ 2) - 2 * ν * σ * (x - u)) /
        (σ ^ 2 + (x - u) ^ 2) ^ 2 := by
    ext u; exact scoreDerivFun_pearsonTypeIVKernel hσ m ν u x
  rw [h_eq]
  have h_sub : HasDerivAt (fun u : ℝ ↦ x - u) (-1) θ := by
    simpa using (hasDerivAt_const θ x).fun_sub (hasDerivAt_id θ)
  have h_sq : HasDerivAt (fun u : ℝ ↦ (x - u) ^ 2) (2 * (x - θ) * (-1)) θ := by
    simpa using h_sub.fun_pow 2
  have h_num : HasDerivAt
      (fun u : ℝ ↦ 2 * m * ((x - u) ^ 2 - σ ^ 2) - 2 * ν * σ * (x - u))
      (2 * m * (2 * (x - θ) * (-1)) - 2 * ν * σ * (-1)) θ :=
    ((h_sq.sub_const (σ ^ 2)).const_mul (2 * m)).fun_sub (h_sub.const_mul (2 * ν * σ))
  have h_den1 : HasDerivAt (fun u : ℝ ↦ σ ^ 2 + (x - u) ^ 2) (2 * (x - θ) * (-1)) θ := by
    simpa using h_sq.const_add (σ ^ 2)
  have h_den : HasDerivAt (fun u : ℝ ↦ (σ ^ 2 + (x - u) ^ 2) ^ 2)
      (2 * (σ ^ 2 + (x - θ) ^ 2) * (2 * (x - θ) * (-1))) θ := by
    simpa using h_den1.fun_pow 2
  have h_den1_pos : 0 < σ ^ 2 + (x - θ) ^ 2 := by positivity
  have h_den_pos : 0 < (σ ^ 2 + (x - θ) ^ 2) ^ 2 := by positivity
  refine (h_num.fun_div h_den h_den_pos.ne').congr_deriv ?_
  field_simp [h_den1_pos.ne']; ring

/-- Closed-form second derivative of the score function of the Pearson Type IV kernel for
$\sigma > 0$. -/
theorem deriv_scoreDerivFun_pearsonTypeIVKernel {σ : ℝ} (hσ : 0 < σ) (m ν θ x : ℝ) :
    deriv (fun u ↦ scoreDerivFun (pearsonTypeIVKernel σ m ν) u x) θ =
      (4 * m * (x - θ) * ((x - θ) ^ 2 - 3 * σ ^ 2) +
        2 * ν * σ * (σ ^ 2 - 3 * (x - θ) ^ 2)) /
        (σ ^ 2 + (x - θ) ^ 2) ^ 3 :=
  (hasDerivAt_scoreDerivFun_pearsonTypeIVKernel hσ m ν θ x).deriv

/-- Closed-form second derivative of the score function of the normalized Pearson Type IV density
for $\sigma > 0$ and $m > 1/2$. -/
theorem deriv_scoreDerivFun_pearsonTypeIVPDF {σ m : ℝ} (hσ : 0 < σ) (hm : 1 / 2 < m)
    (ν θ x : ℝ) :
    deriv (fun u ↦ scoreDerivFun (pearsonTypeIVPDF σ m ν) u x) θ =
      (4 * m * (x - θ) * ((x - θ) ^ 2 - 3 * σ ^ 2) +
        2 * ν * σ * (σ ^ 2 - 3 * (x - θ) ^ 2)) /
        (σ ^ 2 + (x - θ) ^ 2) ^ 3 := by
  simp_rw [scoreDerivFun_pearsonTypeIVPDF_of_integral_ne_zero hσ
    (integral_pearsonTypeIVKernel_pos hσ hm ν 0).ne']
  exact deriv_scoreDerivFun_pearsonTypeIVKernel hσ m ν θ x

/-- Appendix A maximization bound for the symmetric component of the Pearson Type IV score:
for $\sigma > 0$ and $m \ge 0$,
$$\frac{2m|y|}{\sigma^2 + y^2} \le \frac{m}{\sigma}.$$ -/
theorem two_mul_abs_div_sq_add_sq_le {σ m y : ℝ} (hσ : 0 < σ) (hm : 0 ≤ m) :
    2 * m * |y| / (σ ^ 2 + y ^ 2) ≤ m / σ := by
  have h_den : 0 < σ ^ 2 + y ^ 2 := by positivity
  rw [div_le_div_iff₀ h_den hσ]
  nlinarith [sq_nonneg (σ - |y|), sq_abs y]

/-- The symmetric component $\frac{2m|y|}{\sigma^2 + y^2}$ achieves its maximum $\frac{m}{\sigma}$
at $|y| = \sigma$. -/
theorem two_mul_abs_div_sq_add_sq_eq_self {σ m y : ℝ} (hσ : 0 < σ) (hy : |y| = σ) :
    2 * m * |y| / (σ ^ 2 + y ^ 2) = m / σ := by
  have hy_sq : y ^ 2 = σ ^ 2 := by rw [← sq_abs y, hy]
  rw [hy, hy_sq]; field_simp [hσ.ne']; ring

/-- Appendix A maximization bound for the skewness component of the Pearson Type IV score:
for $\sigma > 0$,
$$\frac{|\nu|\sigma}{\sigma^2 + y^2} \le \frac{|\nu|}{\sigma}.$$ -/
theorem abs_mul_div_sq_add_sq_le {σ ν y : ℝ} (hσ : 0 < σ) :
    |ν| * σ / (σ ^ 2 + y ^ 2) ≤ |ν| / σ := by
  have h_den : 0 < σ ^ 2 + y ^ 2 := by positivity
  rw [div_le_div_iff₀ h_den hσ]
  nlinarith [abs_nonneg ν, sq_nonneg y]

/-- The skewness component $\frac{|\nu|\sigma}{\sigma^2 + y^2}$ achieves its maximum
$\frac{|\nu|}{\sigma}$ at $y = 0$. -/
theorem abs_mul_div_sq_add_sq_zero {σ ν : ℝ} (hσ : 0 < σ) :
    |ν| * σ / (σ ^ 2 + (0 : ℝ) ^ 2) = |ν| / σ := by
  field_simp [hσ.ne']; ring

/-- Uniform upper bound on the score function of the Pearson Type IV kernel: for $\sigma > 0$ and
$m \ge 0$,
$$|s_\theta(x)| \le \frac{m + |\nu|}{\sigma}.$$ -/
theorem abs_scoreFun_pearsonTypeIVKernel_le {σ m : ℝ} (hσ : 0 < σ) (hm : 0 ≤ m)
    (ν θ x : ℝ) :
    |scoreFun (pearsonTypeIVKernel σ m ν) θ x| ≤ (m + |ν|) / σ := by
  rw [scoreFun_pearsonTypeIVKernel hσ]
  have h_den_pos : 0 < σ ^ 2 + (x - θ) ^ 2 := by positivity
  calc
    |2 * m * (x - θ) / (σ ^ 2 + (x - θ) ^ 2) - ν * σ / (σ ^ 2 + (x - θ) ^ 2)|
        ≤ |2 * m * (x - θ) / (σ ^ 2 + (x - θ) ^ 2)| +
            |ν * σ / (σ ^ 2 + (x - θ) ^ 2)| := abs_sub _ _
    _ = 2 * m * |x - θ| / (σ ^ 2 + (x - θ) ^ 2) +
          |ν| * σ / (σ ^ 2 + (x - θ) ^ 2) := by
          rw [abs_div, abs_div, abs_of_pos h_den_pos, abs_mul (2 * m) (x - θ),
            abs_mul ν σ, abs_of_nonneg (by positivity : 0 ≤ 2 * m), abs_of_pos hσ]
    _ ≤ m / σ + |ν| / σ :=
          add_le_add (two_mul_abs_div_sq_add_sq_le hσ hm) (abs_mul_div_sq_add_sq_le hσ)
    _ = (m + |ν|) / σ := (add_div m |ν| σ).symm

/-- Uniform upper bound on the score function of the normalized Pearson Type IV density: for
$\sigma > 0$ and $m > 1/2$,
$$|s_\theta(x)| \le \frac{m + |\nu|}{\sigma}.$$ -/
theorem abs_scoreFun_pearsonTypeIVPDF_le {σ m : ℝ} (hσ : 0 < σ) (hm : 1 / 2 < m)
    (ν θ x : ℝ) :
    |scoreFun (pearsonTypeIVPDF σ m ν) θ x| ≤ (m + |ν|) / σ := by
  rw [scoreFun_def, (hasDerivAt_log_pearsonTypeIVPDF_of_integral_ne_zero hσ
    (integral_pearsonTypeIVKernel_pos hσ hm ν 0).ne' θ x).deriv,
    ← scoreFun_pearsonTypeIVKernel hσ]
  exact abs_scoreFun_pearsonTypeIVKernel_le hσ (by linarith) ν θ x

/-- Uniform upper bound on the score derivative $s'_\theta(x)$ of the Pearson Type IV kernel:
for $\sigma > 0$ and $m \ge 0$,
$$|s'_\theta(x)| \le \frac{2m + |\nu|}{\sigma^2}.$$ -/
theorem abs_scoreDerivFun_pearsonTypeIVKernel_le {σ m : ℝ} (hσ : 0 < σ) (hm : 0 ≤ m)
    (ν θ x : ℝ) :
    |scoreDerivFun (pearsonTypeIVKernel σ m ν) θ x| ≤ (2 * m + |ν|) / σ ^ 2 := by
  rw [scoreDerivFun_pearsonTypeIVKernel hσ]
  set y := x - θ
  have h_den_pos : 0 < σ ^ 2 + y ^ 2 := by positivity
  have h_den2_pos : 0 < (σ ^ 2 + y ^ 2) ^ 2 := by positivity
  rw [abs_div, abs_of_pos h_den2_pos, div_le_div_iff₀ h_den2_pos (sq_pos_of_pos hσ)]
  have h1 : |y ^ 2 - σ ^ 2| ≤ σ ^ 2 + y ^ 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg y, sq_nonneg σ], by nlinarith [sq_nonneg y, sq_nonneg σ]⟩
  have h2 : 2 * σ * |y| ≤ σ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (σ - |y|), sq_abs y]
  have h_num : |2 * m * (y ^ 2 - σ ^ 2) - 2 * ν * σ * y| ≤
      (2 * m + |ν|) * (σ ^ 2 + y ^ 2) := by
    calc
      |2 * m * (y ^ 2 - σ ^ 2) - 2 * ν * σ * y|
          ≤ |2 * m * (y ^ 2 - σ ^ 2)| + |2 * ν * σ * y| := abs_sub _ _
      _ = 2 * m * |y ^ 2 - σ ^ 2| + |ν| * (2 * σ * |y|) := by
          have h_rhs : |2 * ν * σ * y| = |ν| * (2 * σ * |y|) := by
            rw [show 2 * ν * σ * y = ν * ((2 * σ) * y) by ring, abs_mul ν ((2 * σ) * y),
              abs_mul (2 * σ) y, abs_of_pos (by positivity : 0 < 2 * σ)]
          rw [abs_mul (2 * m) (y ^ 2 - σ ^ 2), abs_of_nonneg (by positivity : 0 ≤ 2 * m), h_rhs]
      _ ≤ 2 * m * (σ ^ 2 + y ^ 2) + |ν| * (σ ^ 2 + y ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg ν))
      _ = (2 * m + |ν|) * (σ ^ 2 + y ^ 2) := by ring
  have h_le : σ ^ 2 ≤ σ ^ 2 + y ^ 2 := le_add_of_nonneg_right (sq_nonneg y)
  nlinarith [mul_le_mul h_num h_le (sq_nonneg σ) (by positivity)]

/-- Uniform upper bound on the score derivative $s'_\theta(x)$ of the normalized Pearson Type IV
density: for $\sigma > 0$ and $m > 1/2$,
$$|s'_\theta(x)| \le \frac{2m + |\nu|}{\sigma^2}.$$ -/
theorem abs_scoreDerivFun_pearsonTypeIVPDF_le {σ m : ℝ} (hσ : 0 < σ) (hm : 1 / 2 < m)
    (ν θ x : ℝ) :
    |scoreDerivFun (pearsonTypeIVPDF σ m ν) θ x| ≤ (2 * m + |ν|) / σ ^ 2 := by
  rw [scoreDerivFun_pearsonTypeIVPDF_of_integral_ne_zero hσ
    (integral_pearsonTypeIVKernel_pos hσ hm ν 0).ne']
  exact abs_scoreDerivFun_pearsonTypeIVKernel_le hσ (by linarith) ν θ x

/-- Uniform upper bound on the second derivative of the score function of the Pearson Type IV
kernel: for $\sigma > 0$ and $m \ge 0$,
$$\left|\frac{\partial}{\partial \theta} s'_\theta(x)\right| \le \frac{6(m + |\nu|)}{\sigma^3}.$$ -/
theorem abs_deriv_scoreDerivFun_pearsonTypeIVKernel_le {σ m : ℝ} (hσ : 0 < σ) (hm : 0 ≤ m)
    (ν θ x : ℝ) :
    |deriv (fun u ↦ scoreDerivFun (pearsonTypeIVKernel σ m ν) u x) θ| ≤
      6 * (m + |ν|) / σ ^ 3 := by
  rw [deriv_scoreDerivFun_pearsonTypeIVKernel hσ]
  set y := x - θ
  have h_den_pos : 0 < σ ^ 2 + y ^ 2 := by positivity
  have h_den3_pos : 0 < (σ ^ 2 + y ^ 2) ^ 3 := by positivity
  have hσ3_pos : 0 < σ ^ 3 := by positivity
  rw [abs_div, abs_of_pos h_den3_pos, div_le_div_iff₀ h_den3_pos hσ3_pos]
  have h_y : 2 * σ * |y| ≤ σ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (σ - |y|), sq_abs y]
  have h_s : σ ^ 2 ≤ σ ^ 2 + y ^ 2 := le_add_of_nonneg_right (sq_nonneg y)
  have h_b1 : |y ^ 2 - 3 * σ ^ 2| ≤ 3 * (σ ^ 2 + y ^ 2) :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg y, sq_nonneg σ], by nlinarith [sq_nonneg y, sq_nonneg σ]⟩
  have h_b2 : |σ ^ 2 - 3 * y ^ 2| ≤ 3 * (σ ^ 2 + y ^ 2) :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg y, sq_nonneg σ], by nlinarith [sq_nonneg y, sq_nonneg σ]⟩
  have h_term1 :
      |4 * m * y * (y ^ 2 - 3 * σ ^ 2)| * σ ^ 3 ≤ 6 * m * (σ ^ 2 + y ^ 2) ^ 3 := by
    rw [abs_mul (4 * m * y) (y ^ 2 - 3 * σ ^ 2), abs_mul (4 * m) y,
      abs_of_nonneg (by positivity : 0 ≤ 4 * m)]
    have h_prod1 : (2 * σ * |y|) * σ ^ 2 ≤ (σ ^ 2 + y ^ 2) ^ 2 := by nlinarith
    nlinarith [mul_le_mul h_prod1 h_b1 (abs_nonneg _) (by positivity)]
  have h_term2 :
      |2 * ν * σ * (σ ^ 2 - 3 * y ^ 2)| * σ ^ 3 ≤ 6 * |ν| * (σ ^ 2 + y ^ 2) ^ 3 := by
    have h_abs2 : |2 * ν * σ * (σ ^ 2 - 3 * y ^ 2)| = 2 * |ν| * σ * |σ ^ 2 - 3 * y ^ 2| := by
      rw [show 2 * ν * σ * (σ ^ 2 - 3 * y ^ 2) = (2 * σ) * (ν * (σ ^ 2 - 3 * y ^ 2)) by ring,
        abs_mul (2 * σ) (ν * (σ ^ 2 - 3 * y ^ 2)), abs_mul ν (σ ^ 2 - 3 * y ^ 2),
        abs_of_pos (by positivity : 0 < 2 * σ)]; ring
    rw [h_abs2]
    have h_s2 : (σ ^ 2) ^ 2 ≤ (σ ^ 2 + y ^ 2) ^ 2 := by nlinarith
    nlinarith [mul_le_mul h_s2 h_b2 (abs_nonneg _) (by positivity), abs_nonneg ν]
  have h_tri := mul_le_mul_of_nonneg_right
    (abs_add_le (4 * m * y * (y ^ 2 - 3 * σ ^ 2)) (2 * ν * σ * (σ ^ 2 - 3 * y ^ 2))) hσ3_pos.le
  linarith

/-- Uniform upper bound on the second derivative of the score function of the normalized Pearson
Type IV density: for $\sigma > 0$ and $m > 1/2$,
$$\left|\frac{\partial}{\partial \theta} s'_\theta(x)\right| \le \frac{6(m + |\nu|)}{\sigma^3}.$$ -/
theorem abs_deriv_scoreDerivFun_pearsonTypeIVPDF_le {σ m : ℝ} (hσ : 0 < σ) (hm : 1 / 2 < m)
    (ν θ x : ℝ) :
    |deriv (fun u ↦ scoreDerivFun (pearsonTypeIVPDF σ m ν) u x) θ| ≤
      6 * (m + |ν|) / σ ^ 3 := by
  simp_rw [scoreDerivFun_pearsonTypeIVPDF_of_integral_ne_zero hσ
    (integral_pearsonTypeIVKernel_pos hσ hm ν 0).ne']
  exact abs_deriv_scoreDerivFun_pearsonTypeIVKernel_le hσ (by linarith) ν θ x

/-- Global Lipschitz bound for the log-density of the Pearson Type IV location family: for
$\sigma > 0$ and $m > 1/2$,
$$|\log f(x \mid \theta) - \log f(x \mid \theta')| \le
  \frac{m + |\nu|}{\sigma}\,|\theta - \theta'|.$$ -/
theorem abs_log_pearsonTypeIVPDF_sub_le {σ m : ℝ} (hσ : 0 < σ) (hm : 1 / 2 < m)
    (ν θ θ' x : ℝ) :
    |Real.log (pearsonTypeIVPDF σ m ν θ x) - Real.log (pearsonTypeIVPDF σ m ν θ' x)| ≤
      ((m + |ν|) / σ) * |θ - θ'| :=
  abs_log_sub_log_le_of_abs_scoreFun_le convex_univ (subset_univ _)
    (pearsonTypeIVPDF σ m ν) (fun _ ↦ (m + |ν|) / σ) x
    (fun u _ ↦ (hasDerivAt_log_pearsonTypeIVPDF_of_integral_ne_zero hσ
      (integral_pearsonTypeIVKernel_pos hσ hm ν 0).ne' u x).differentiableAt)
    (fun u _ ↦ abs_scoreFun_pearsonTypeIVPDF_le hσ hm ν u x) (mem_univ θ) (mem_univ θ')

/-- Global Lipschitz bound for the score derivative $s'_\theta(x)$ of the Pearson Type IV location
family: for $\sigma > 0$ and $m > 1/2$,
$$|s'_\theta(x) - s'_{\theta'}(x)| \le \frac{6(m + |\nu|)}{\sigma^3}\,|\theta - \theta'|.$$ -/
theorem abs_scoreDerivFun_pearsonTypeIVPDF_sub_le {σ m : ℝ} (hσ : 0 < σ) (hm : 1 / 2 < m)
    (ν θ θ' x : ℝ) :
    |scoreDerivFun (pearsonTypeIVPDF σ m ν) θ x -
        scoreDerivFun (pearsonTypeIVPDF σ m ν) θ' x| ≤
      (6 * (m + |ν|) / σ ^ 3) * |θ - θ'| := by
  have h_diff : ∀ u ∈ (Set.univ : Set ℝ),
      DifferentiableAt ℝ (fun v ↦ scoreDerivFun (pearsonTypeIVPDF σ m ν) v x) u := by
    intro u _
    simp_rw [scoreDerivFun_pearsonTypeIVPDF_of_integral_ne_zero hσ
      (integral_pearsonTypeIVKernel_pos hσ hm ν 0).ne']
    exact (hasDerivAt_scoreDerivFun_pearsonTypeIVKernel hσ m ν u x).differentiableAt
  have h_mvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (f := fun v ↦ scoreDerivFun (pearsonTypeIVPDF σ m ν) v x) h_diff
    (fun u _ ↦ by
      simpa only [Real.norm_eq_abs] using
        abs_deriv_scoreDerivFun_pearsonTypeIVPDF_le hσ hm ν u x)
    (mem_univ θ') (mem_univ θ)
  simpa only [Real.norm_eq_abs] using h_mvt

/-- The Pearson Type IV location family satisfies `HasSubGaussianLogLikLipschitz` on any parameter
set $K \subseteq \mathbb{R}$ with constant envelope $H(x) = \frac{m + |\nu|}{\sigma}$ whenever
$\sigma > 0$ and $m > 1/2$. -/
theorem hasSubGaussianLogLikLipschitz_pearsonTypeIVPDF
    (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] (K : Set ℝ) {σ m : ℝ}
    (hσ : 0 < σ) (hm : 1 / 2 < m) (ν : ℝ) :
    HasSubGaussianLogLikLipschitz P₀ K (pearsonTypeIVPDF σ m ν)
      (fun _ ↦ (m + |ν|) / σ) ((m + |ν|) / σ) := by
  have hm_pos : 0 < m := by linarith
  have hM : 0 < (m + |ν|) / σ := by positivity
  exact hasSubGaussianLogLikLipschitz_of_bdd P₀ K (pearsonTypeIVPDF σ m ν)
    (fun _ ↦ (m + |ν|) / σ) ((m + |ν|) / σ) (fun _ ↦ hM.le)
    (fun θ _ θ' _ x ↦ abs_log_pearsonTypeIVPDF_sub_le hσ hm ν θ θ' x)
    aemeasurable_const hM (fun _ ↦ le_rfl)

/-- The Pearson Type IV location family satisfies `HasSubExponentialScoreDerivLipschitz` on any
parameter set $K \subseteq \mathbb{R}$ with $K_1 = \frac{2m + |\nu|}{\sigma^2}$ and constant
envelope $\bar{H}(x) = K_2 = \frac{6(m + |\nu|)}{\sigma^3}$ whenever $\sigma > 0$ and
$m > 1/2$. -/
theorem hasSubExponentialScoreDerivLipschitz_pearsonTypeIVPDF
    (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] (K : Set ℝ) {σ m : ℝ}
    (hσ : 0 < σ) (hm : 1 / 2 < m) (ν θ₀ : ℝ) :
    HasSubExponentialScoreDerivLipschitz P₀ K (pearsonTypeIVPDF σ m ν) θ₀
      (fun _ ↦ 6 * (m + |ν|) / σ ^ 3) ((2 * m + |ν|) / σ ^ 2)
      (6 * (m + |ν|) / σ ^ 3) := by
  have hm_pos : 0 < m := by linarith
  have hK₁ : 0 < (2 * m + |ν|) / σ ^ 2 := by positivity
  have hK₂ : 0 < 6 * (m + |ν|) / σ ^ 3 := by positivity
  have hs_meas : AEMeasurable (scoreDerivFun (pearsonTypeIVPDF σ m ν) θ₀) P₀ := by
    rw [funext (scoreDerivFun_pearsonTypeIVPDF_of_integral_ne_zero hσ
      (integral_pearsonTypeIVKernel_pos hσ hm ν 0).ne' θ₀),
      funext (scoreDerivFun_pearsonTypeIVKernel hσ m ν θ₀)]
    fun_prop
  exact hasSubExponentialScoreDerivLipschitz_of_bdd P₀ K (pearsonTypeIVPDF σ m ν) θ₀
    (fun _ ↦ 6 * (m + |ν|) / σ ^ 3) ((2 * m + |ν|) / σ ^ 2)
    (6 * (m + |ν|) / σ ^ 3) (fun _ ↦ hK₂.le)
    (fun θ _ x ↦ by
      simpa only [abs_sub_comm θ₀ θ] using
        abs_scoreDerivFun_pearsonTypeIVPDF_sub_le hσ hm ν θ₀ θ x)
    hs_meas aemeasurable_const hK₁ hK₂
    (abs_scoreDerivFun_pearsonTypeIVPDF_le hσ hm ν θ₀) (fun _ ↦ le_rfl)

/-! ### 2. Logistic Location Family and Appendix B Bounds -/

/-- Probability density function of the logistic location family:
$$f(x \mid \theta) = \frac{e^{-(x - \theta)}}{(1 + e^{-(x - \theta)})^2},
  \qquad x \in \mathbb{R}.$$ -/
noncomputable def logisticPDF (θ x : ℝ) : ℝ :=
  Real.exp (-(x - θ)) / (1 + Real.exp (-(x - θ))) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2605_07107.logisticPDF`. -/
theorem logisticPDF_def (θ x : ℝ) :
    logisticPDF θ x = Real.exp (-(x - θ)) / (1 + Real.exp (-(x - θ))) ^ 2 := rfl

/-- Evaluation of `Papers.arxiv_2605_07107.logisticPDF` at $(\theta, x)$. -/
@[simp, grind =]
theorem logisticPDF_apply (θ x : ℝ) :
    logisticPDF θ x = Real.exp (-(x - θ)) / (1 + Real.exp (-(x - θ))) ^ 2 := rfl

/-- The logistic probability density is continuous in $x$ for every $\theta \in \mathbb{R}$. -/
@[fun_prop]
theorem continuous_logisticPDF (θ : ℝ) : Continuous (logisticPDF θ) :=
  (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).div
    ((continuous_const.add
      (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg)).pow 2)
    fun _ ↦ by positivity

/-- The logistic probability density is measurable in $x$ for every $\theta \in \mathbb{R}$. -/
@[fun_prop]
theorem measurable_logisticPDF (θ : ℝ) : Measurable (logisticPDF θ) :=
  (continuous_logisticPDF θ).measurable

/-- The logistic density is strictly positive everywhere on $\mathbb{R}$. -/
theorem logisticPDF_pos (θ x : ℝ) : 0 < logisticPDF θ x := by
  rw [logisticPDF_def]; positivity

/-- The logistic density is nonnegative everywhere on $\mathbb{R}$. -/
theorem logisticPDF_nonneg (θ x : ℝ) : 0 ≤ logisticPDF θ x :=
  (logisticPDF_pos θ x).le

/-- The logistic cumulative distribution function $F_\theta(x) = (1 + e^{-(x - \theta)})^{-1}$ has
derivative `logisticPDF θ x` at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_logisticCDF (θ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 1 / (1 + Real.exp (-(y - θ)))) (logisticPDF θ x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -(y - θ)) (-1) x :=
    ((hasDerivAt_id x).sub_const θ).fun_neg
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp (-(y - θ)))
      (Real.exp (-(x - θ)) * (-1)) x := h1.exp.const_add 1
  have h_pos : 0 < 1 + Real.exp (-(x - θ)) := by positivity
  refine ((hasDerivAt_const x (1 : ℝ)).fun_div h2 h_pos.ne').congr_deriv ?_
  rw [logisticPDF_def]; ring

private theorem tendsto_logisticCDF_atTop (θ : ℝ) :
    Tendsto (fun y : ℝ ↦ 1 / (1 + Real.exp (-(y - θ)))) atTop (𝓝 1) := by
  have h_sub : Tendsto (fun y : ℝ ↦ y - θ) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-θ) tendsto_id
  have h_lin : Tendsto (fun y : ℝ ↦ -(y - θ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp h_sub
  have h_exp : Tendsto (fun y : ℝ ↦ 1 + Real.exp (-(y - θ))) atTop (𝓝 (1 + 0)) :=
    (Real.tendsto_exp_atBot.comp h_lin).const_add 1
  have h_div := (tendsto_const_nhds (x := (1 : ℝ))).div h_exp (by norm_num)
  rwa [add_zero, div_one] at h_div

private theorem tendsto_logisticCDF_atBot (θ : ℝ) :
    Tendsto (fun y : ℝ ↦ 1 / (1 + Real.exp (-(y - θ)))) atBot (𝓝 0) := by
  have h_sub : Tendsto (fun y : ℝ ↦ y - θ) atBot atBot :=
    tendsto_atBot_add_const_right atBot (-θ) tendsto_id
  have h_lin : Tendsto (fun y : ℝ ↦ -(y - θ)) atBot atTop :=
    tendsto_neg_atBot_atTop.comp h_sub
  have h_den : Tendsto (fun y : ℝ ↦ 1 + Real.exp (-(y - θ))) atBot atTop :=
    tendsto_atTop_add_const_left atBot (1 : ℝ) (Real.tendsto_exp_atTop.comp h_lin)
  have h_inv : Tendsto (fun y : ℝ ↦ (1 + Real.exp (-(y - θ)))⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h_den
  simp_rw [one_div]; exact h_inv

private theorem integrable_and_integral_eq_sub_of_hasDerivAt {g g' : ℝ → ℝ} {m n : ℝ}
    (hderiv : ∀ x, HasDerivAt g (g' x) x) (hcont : Continuous g') (hg'_nn : ∀ x, 0 ≤ g' x)
    (hbot : Tendsto g atBot (𝓝 m)) (htop : Tendsto g atTop (𝓝 n)) :
    Integrable g' volume ∧ ∫ x : ℝ, g' x = n - m := by
  have hint : Integrable g' volume := by
    refine integrable_of_intervalIntegral_norm_tendsto (n - m)
      (fun i : ℝ ↦ hcont.integrableOn_Ioc) tendsto_neg_atTop_atBot tendsto_id ?_
    have h_eq : (fun i : ℝ ↦ ∫ x in (-i)..id i, ‖g' x‖) = fun i : ℝ ↦ g i - g (-i) := by
      ext i
      have h_norm : (fun x ↦ ‖g' x‖) = g' := funext fun x ↦ Real.norm_of_nonneg (hg'_nn x)
      rw [h_norm]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hderiv x) (hcont.intervalIntegrable _ _)
    rw [h_eq]; exact htop.sub (hbot.comp tendsto_neg_atTop_atBot)
  exact ⟨hint, integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop⟩

/-- The logistic density is integrable with respect to Lebesgue measure on $\mathbb{R}$. -/
theorem integrable_logisticPDF (θ : ℝ) : Integrable (logisticPDF θ) volume :=
  (integrable_and_integral_eq_sub_of_hasDerivAt (hasDerivAt_logisticCDF θ)
    (continuous_logisticPDF θ) (logisticPDF_nonneg θ)
    (tendsto_logisticCDF_atBot θ) (tendsto_logisticCDF_atTop θ)).1

/-- The Lebesgue integral of the logistic density over $\mathbb{R}$ equals $1$. -/
theorem integral_logisticPDF_eq_one (θ : ℝ) : ∫ x : ℝ, logisticPDF θ x = 1 := by
  have h := (integrable_and_integral_eq_sub_of_hasDerivAt (hasDerivAt_logisticCDF θ)
    (continuous_logisticPDF θ) (logisticPDF_nonneg θ)
    (tendsto_logisticCDF_atBot θ) (tendsto_logisticCDF_atTop θ)).2
  linarith

/-- For every location parameter $\theta \in \mathbb{R}$, `logisticPDF θ` is a probability density
on $\mathbb{R}$. -/
theorem isProbabilityDensity_logisticPDF (θ : ℝ) : IsProbabilityDensity (logisticPDF θ) :=
  ⟨logisticPDF_nonneg θ, integrable_logisticPDF θ, integral_logisticPDF_eq_one θ⟩

/-- For every location parameter $\theta \in \mathbb{R}$, the measure with density `logisticPDF θ`
is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_withDensity_logisticPDF (θ : ℝ) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF θ x))) :=
  isProbabilityMeasure_withDensity_of_isProbabilityDensity (isProbabilityDensity_logisticPDF θ)

/-- Pointwise logarithm of the logistic density:
$$\log f(x \mid \theta) = -(x - \theta) - 2\log(1 + e^{-(x - \theta)}).$$ -/
theorem log_logisticPDF (θ x : ℝ) :
    Real.log (logisticPDF θ x) = -(x - θ) - 2 * Real.log (1 + Real.exp (-(x - θ))) := by
  have h_pos : 0 < 1 + Real.exp (-(x - θ)) := by positivity
  rw [logisticPDF_def, Real.log_div (Real.exp_ne_zero _) (pow_ne_zero 2 h_pos.ne'),
    Real.log_exp, Real.log_pow]
  norm_num

private theorem tanh_half_sub_eq_div (θ x : ℝ) :
    Real.tanh ((x - θ) / 2) =
      (1 - Real.exp (-(x - θ))) / (1 + Real.exp (-(x - θ))) := by
  set t := (x - θ) / 2
  have ht_sub : -(x - θ) = -t + -t := by simp [t]; ring
  have h_exp_split : Real.exp (-(x - θ)) = (Real.exp t)⁻¹ * (Real.exp t)⁻¹ := by
    rw [ht_sub, Real.exp_add, Real.exp_neg]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h_exp_split, Real.exp_neg]
  have h_exp_ne : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have h_cosh_pos : 0 < Real.exp t + (Real.exp t)⁻¹ := by positivity
  have h_den2_pos : 0 < 1 + (Real.exp t)⁻¹ * (Real.exp t)⁻¹ := by positivity
  field_simp [h_exp_ne, h_cosh_pos.ne', h_den2_pos.ne']

/-- Pointwise parameter derivative of the log-density of the logistic location family:
$$\frac{\partial}{\partial \theta} \log f(x \mid \theta) =
  \tanh\!\left(\frac{x - \theta}{2}\right).$$ -/
theorem hasDerivAt_log_logisticPDF (θ x : ℝ) :
    HasDerivAt (fun u ↦ Real.log (logisticPDF u x)) (Real.tanh ((x - θ) / 2)) θ := by
  have h_eq : (fun u ↦ Real.log (logisticPDF u x)) =
      fun u ↦ (u - x) - 2 * Real.log (1 + Real.exp (u - x)) := by
    ext u; rw [log_logisticPDF]; ring_nf
  rw [h_eq]
  have h_sub : HasDerivAt (fun u : ℝ ↦ u - x) 1 θ := by
    simpa using (hasDerivAt_id θ).sub_const x
  have h_den : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (u - x)) (Real.exp (θ - x) * 1) θ := by
    simpa using h_sub.exp.const_add 1
  have h_den_pos : 0 < 1 + Real.exp (θ - x) := by positivity
  have h_log : HasDerivAt (fun u : ℝ ↦ 2 * Real.log (1 + Real.exp (u - x)))
      (2 * (Real.exp (θ - x) * 1 / (1 + Real.exp (θ - x)))) θ :=
    (h_den.log h_den_pos.ne').const_mul 2
  refine (h_sub.fun_sub h_log).congr_deriv ?_
  rw [tanh_half_sub_eq_div, show -(x - θ) = θ - x by ring]
  field_simp [h_den_pos.ne']; ring

/-- Closed-form score function of the logistic location family:
$$s_\theta(x) = \tanh\!\left(\frac{x - \theta}{2}\right).$$ -/
theorem scoreFun_logisticPDF (θ x : ℝ) :
    scoreFun logisticPDF θ x = Real.tanh ((x - θ) / 2) := by
  rw [scoreFun_def]; exact (hasDerivAt_log_logisticPDF θ x).deriv

/-- Alternative rational-exponential representation of the logistic score function:
$$s_\theta(x) = \frac{1 - e^{-(x - \theta)}}{1 + e^{-(x - \theta)}}.$$ -/
theorem scoreFun_logisticPDF_eq_div (θ x : ℝ) :
    scoreFun logisticPDF θ x =
      (1 - Real.exp (-(x - θ))) / (1 + Real.exp (-(x - θ))) := by
  rw [scoreFun_logisticPDF, tanh_half_sub_eq_div]

private theorem neg_half_inv_cosh_sq_eq (θ x : ℝ) :
    -(1 / 2) * (Real.cosh ((x - θ) / 2))⁻¹ ^ 2 = -2 * logisticPDF θ x := by
  rw [logisticPDF_def]
  set t := (x - θ) / 2
  have ht_sub : -(x - θ) = -t + -t := by simp [t]; ring
  have h_exp_split : Real.exp (-(x - θ)) = (Real.exp t)⁻¹ * (Real.exp t)⁻¹ := by
    rw [ht_sub, Real.exp_add, Real.exp_neg]
  rw [inv_pow, Real.cosh_eq, h_exp_split, Real.exp_neg]
  have h_exp_ne : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have h_sum_pos : 0 < Real.exp t + (Real.exp t)⁻¹ := by positivity
  have h_den2_pos : 0 < 1 + (Real.exp t)⁻¹ * (Real.exp t)⁻¹ := by positivity
  field_simp [h_exp_ne, h_sum_pos.ne', h_den2_pos.ne']

/-- Parameter derivative of the score function of the logistic location family:
$$s'_\theta(x) = -\frac{1}{2} \mathrm{sech}^2\!\left(\frac{x - \theta}{2}\right).$$ -/
theorem hasDerivAt_scoreFun_logisticPDF (θ x : ℝ) :
    HasDerivAt (fun u ↦ scoreFun logisticPDF u x)
      (-(1 / 2) * (Real.cosh ((x - θ) / 2))⁻¹ ^ 2) θ := by
  have h_eq : (fun u ↦ scoreFun logisticPDF u x) =
      fun u ↦ 2 / (1 + Real.exp (u - x)) - 1 := by
    ext u
    rw [scoreFun_logisticPDF_eq_div, show -(x - u) = u - x by ring]
    have h_pos : 0 < 1 + Real.exp (u - x) := by positivity
    field_simp [h_pos.ne']; ring
  rw [h_eq]
  have h_sub : HasDerivAt (fun u : ℝ ↦ u - x) 1 θ := by
    simpa using (hasDerivAt_id θ).sub_const x
  have h_den : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (u - x)) (Real.exp (θ - x) * 1) θ := by
    simpa using h_sub.exp.const_add 1
  have h_den_pos : 0 < 1 + Real.exp (θ - x) := by positivity
  have h_quot : HasDerivAt (fun u : ℝ ↦ 2 / (1 + Real.exp (u - x)))
      ((0 * (1 + Real.exp (θ - x)) - 2 * (Real.exp (θ - x) * 1)) /
        (1 + Real.exp (θ - x)) ^ 2) θ :=
    (hasDerivAt_const θ (2 : ℝ)).fun_div h_den h_den_pos.ne'
  refine (h_quot.sub_const (1 : ℝ)).congr_deriv ?_
  rw [neg_half_inv_cosh_sq_eq, logisticPDF_def, show -(x - θ) = θ - x by ring]; ring

/-- Closed-form score derivative of the logistic location family:
$$s'_\theta(x) = -\frac{1}{2} \mathrm{sech}^2\!\left(\frac{x - \theta}{2}\right).$$ -/
theorem scoreDerivFun_logisticPDF (θ x : ℝ) :
    scoreDerivFun logisticPDF θ x = -(1 / 2) * (Real.cosh ((x - θ) / 2))⁻¹ ^ 2 := by
  rw [scoreDerivFun_def]; exact (hasDerivAt_scoreFun_logisticPDF θ x).deriv

/-- The score derivative of the logistic location family satisfies
$s'_\theta(x) = -2 f(x \mid \theta)$. -/
theorem scoreDerivFun_logisticPDF_eq_neg_two_mul (θ x : ℝ) :
    scoreDerivFun logisticPDF θ x = -2 * logisticPDF θ x := by
  rw [scoreDerivFun_logisticPDF, neg_half_inv_cosh_sq_eq]

/-- Parameter derivative of the score derivative $s'_\theta(x)$ of the logistic location family:
$$\frac{\partial}{\partial \theta} s'_\theta(x) = -2 f(x \mid \theta) s_\theta(x).$$ -/
theorem hasDerivAt_scoreDerivFun_logisticPDF (θ x : ℝ) :
    HasDerivAt (fun u ↦ scoreDerivFun logisticPDF u x)
      (-2 * logisticPDF θ x * scoreFun logisticPDF θ x) θ := by
  have h_eq : (fun u ↦ scoreDerivFun logisticPDF u x) =
      fun u ↦ -2 * Real.exp (u - x) / (1 + Real.exp (u - x)) ^ 2 := by
    ext u
    rw [scoreDerivFun_logisticPDF_eq_neg_two_mul, logisticPDF_def,
      show -(x - u) = u - x by ring, mul_div_assoc]
  rw [h_eq]
  have h_sub : HasDerivAt (fun u : ℝ ↦ u - x) 1 θ := by
    simpa using (hasDerivAt_id θ).sub_const x
  have h_num : HasDerivAt (fun u : ℝ ↦ -2 * Real.exp (u - x))
      (-2 * (Real.exp (θ - x) * 1)) θ := h_sub.exp.const_mul (-2)
  have h_den1 : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (u - x))
      (Real.exp (θ - x) * 1) θ := by simpa using h_sub.exp.const_add 1
  have h_den : HasDerivAt (fun u : ℝ ↦ (1 + Real.exp (u - x)) ^ 2)
      (2 * (1 + Real.exp (θ - x)) * (Real.exp (θ - x) * 1)) θ := by
    simpa using h_den1.fun_pow 2
  have h_den1_pos : 0 < 1 + Real.exp (θ - x) := by positivity
  have h_den_pos : 0 < (1 + Real.exp (θ - x)) ^ 2 := by positivity
  refine (h_num.fun_div h_den h_den_pos.ne').congr_deriv ?_
  rw [logisticPDF_def, scoreFun_logisticPDF_eq_div, show -(x - θ) = θ - x by ring]
  field_simp [h_den1_pos.ne']; ring

/-- Appendix B uniform bound on the score function of the logistic location family:
$$|s_\theta(x)| \le 1 \qquad \text{for all } \theta, x \in \mathbb{R}.$$ -/
theorem abs_scoreFun_logisticPDF_le_one (θ x : ℝ) :
    |scoreFun logisticPDF θ x| ≤ 1 := by
  rw [scoreFun_logisticPDF_eq_div]
  have h_exp : 0 < Real.exp (-(x - θ)) := Real.exp_pos _
  have h_den : 0 < 1 + Real.exp (-(x - θ)) := by positivity
  rw [abs_div, abs_of_pos h_den, div_le_one h_den, abs_le]
  constructor <;> linarith

/-- The logistic probability density is bounded above by $1/4$ everywhere:
$$f(x \mid \theta) \le \frac{1}{4}.$$ -/
theorem logisticPDF_le_quarter (θ x : ℝ) : logisticPDF θ x ≤ 1 / 4 := by
  rw [logisticPDF_def]
  have h_den : 0 < (1 + Real.exp (-(x - θ))) ^ 2 := by positivity
  rw [div_le_div_iff₀ h_den (by norm_num)]
  have h_sq : 0 ≤ (1 - Real.exp (-(x - θ))) ^ 2 := sq_nonneg _
  linarith

/-- Uniform upper bound on the score derivative of the logistic location family:
$$|s'_\theta(x)| \le \frac{1}{2} \qquad \text{for all } \theta, x \in \mathbb{R}.$$ -/
theorem abs_scoreDerivFun_logisticPDF_le_half (θ x : ℝ) :
    |scoreDerivFun logisticPDF θ x| ≤ 1 / 2 := by
  rw [scoreDerivFun_logisticPDF_eq_neg_two_mul, abs_mul,
    show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos (logisticPDF_pos θ x)]
  linarith [logisticPDF_le_quarter θ x]

/-- Uniform upper bound on the second derivative of the score function of the logistic location
family:
$$\left|\frac{\partial}{\partial \theta} s'_\theta(x)\right| \le \frac{1}{2}
  \qquad \text{for all } \theta, x \in \mathbb{R}.$$ -/
theorem abs_deriv_scoreDerivFun_logisticPDF_le_half (θ x : ℝ) :
    |deriv (fun u ↦ scoreDerivFun logisticPDF u x) θ| ≤ 1 / 2 := by
  rw [(hasDerivAt_scoreDerivFun_logisticPDF θ x).deriv, abs_mul, abs_mul,
    show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos (logisticPDF_pos θ x)]
  have h1 : 2 * logisticPDF θ x ≤ 1 / 2 := by linarith [logisticPDF_le_quarter θ x]
  have h2 : |scoreFun logisticPDF θ x| ≤ 1 := abs_scoreFun_logisticPDF_le_one θ x
  nlinarith [mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)]

/-- Global Lipschitz bound for the log-density of the logistic location family:
$$|\log f(x \mid \theta) - \log f(x \mid \theta')| \le 1 \cdot |\theta - \theta'|.$$ -/
theorem abs_log_logisticPDF_sub_le (θ θ' x : ℝ) :
    |Real.log (logisticPDF θ x) - Real.log (logisticPDF θ' x)| ≤ 1 * |θ - θ'| :=
  abs_log_sub_log_le_of_abs_scoreFun_le convex_univ (subset_univ _) logisticPDF
    (fun _ ↦ 1) x (fun u _ ↦ (hasDerivAt_log_logisticPDF u x).differentiableAt)
    (fun u _ ↦ abs_scoreFun_logisticPDF_le_one u x) (mem_univ θ) (mem_univ θ')

/-- Global Lipschitz bound for the score derivative of the logistic location family:
$$|s'_\theta(x) - s'_{\theta'}(x)| \le \frac{1}{2} |\theta - \theta'|.$$ -/
theorem abs_scoreDerivFun_logisticPDF_sub_le (θ θ' x : ℝ) :
    |scoreDerivFun logisticPDF θ x - scoreDerivFun logisticPDF θ' x| ≤
      (1 / 2) * |θ - θ'| := by
  have h_mvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (f := fun v ↦ scoreDerivFun logisticPDF v x)
    (fun u _ ↦ (hasDerivAt_scoreDerivFun_logisticPDF u x).differentiableAt)
    (fun u _ ↦ by
      simpa only [Real.norm_eq_abs] using abs_deriv_scoreDerivFun_logisticPDF_le_half u x)
    (mem_univ θ') (mem_univ θ)
  simpa only [Real.norm_eq_abs] using h_mvt

/-- Under the true logistic distribution
$P_0 = \mathrm{volume.withDensity}(f(\cdot \mid \theta_0))$, the score function has mean zero:
$\mathbb{E}_{\theta_0}[s_{\theta_0}(X)] = 0$. -/
theorem integral_scoreFun_logisticPDF_eq_zero (θ₀ : ℝ) :
    ∫ x, scoreFun logisticPDF θ₀ x
      ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF θ₀ x))) = 0 := by
  have h_meas : Measurable fun x : ℝ ↦ ENNReal.ofReal (logisticPDF θ₀ x) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul h_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_simp : (fun x : ℝ ↦ (ENNReal.ofReal (logisticPDF θ₀ x)).toReal •
      scoreFun logisticPDF θ₀ x) =
      fun x : ℝ ↦ logisticPDF 0 (x - θ₀) * scoreFun logisticPDF 0 (x - θ₀) := by
    ext x
    rw [ENNReal.toReal_ofReal (logisticPDF_nonneg θ₀ x), smul_eq_mul,
      scoreFun_logisticPDF_eq_div, scoreFun_logisticPDF_eq_div, logisticPDF_def, logisticPDF_def,
      sub_zero]
  rw [h_simp, integral_sub_right_eq_self (fun u : ℝ ↦ logisticPDF 0 u * scoreFun logisticPDF 0 u)]
  set g : ℝ → ℝ := fun u ↦ logisticPDF 0 u * scoreFun logisticPDF 0 u
  have hg_odd : ∀ u : ℝ, g (-u) = -g u := fun u ↦ by
    dsimp only [g]
    rw [logisticPDF_def, logisticPDF_def, scoreFun_logisticPDF_eq_div,
      scoreFun_logisticPDF_eq_div]
    simp only [sub_zero, neg_neg, Real.exp_neg]
    have h1 : 0 < 1 + Real.exp u := by positivity
    have h2 : 0 < 1 + (Real.exp u)⁻¹ := by positivity
    field_simp [Real.exp_ne_zero u, h1.ne', h2.ne']; ring
  have h_neg : (∫ u : ℝ, g u) = -∫ u : ℝ, g u := by
    calc
      (∫ u : ℝ, g u) = ∫ u : ℝ, g (-u) :=
        ((Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
          (MeasurableEquiv.neg ℝ).measurableEmbedding g).symm
      _ = ∫ u : ℝ, -g u := by congr 1; ext u; exact hg_odd u
      _ = -∫ u : ℝ, g u := integral_neg g
  linarith

/-- Explicit calculation of the Fisher information of the logistic location family:
$$I_X(\theta_0) = -\mathbb{E}_{X \mid \theta_0}[s'_{\theta_0}(X)] = \frac{1}{3}.$$ -/
theorem modelFisherInfo_logisticPDF_eq (θ₀ : ℝ) :
    modelFisherInfo (volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF θ₀ x)))
      logisticPDF θ₀ = 1 / 3 := by
  rw [modelFisherInfo_def]
  have h_meas : Measurable fun x : ℝ ↦ ENNReal.ofReal (logisticPDF θ₀ x) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul h_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_integrand :
      (fun x : ℝ ↦ (ENNReal.ofReal (logisticPDF θ₀ x)).toReal •
        scoreDerivFun logisticPDF θ₀ x) =
      fun x : ℝ ↦ -(2 * (logisticPDF θ₀ x) ^ 2) := by
    ext x
    rw [ENNReal.toReal_ofReal (logisticPDF_nonneg θ₀ x), smul_eq_mul,
      scoreDerivFun_logisticPDF_eq_neg_two_mul]; ring
  rw [h_integrand, integral_neg, neg_neg]
  let F : ℝ → ℝ := fun y ↦ 1 / (1 + Real.exp (-(y - θ₀)))
  let G : ℝ → ℝ := fun y ↦ (F y) ^ 2 - (2 / 3) * (F y) ^ 3
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (2 * (logisticPDF θ₀ x) ^ 2) x := fun x ↦ by
    have hF : HasDerivAt F (logisticPDF θ₀ x) x := hasDerivAt_logisticCDF θ₀ x
    have hF2 : HasDerivAt (fun y ↦ (F y) ^ 2) (2 * F x * logisticPDF θ₀ x) x := by
      simpa using hF.fun_pow 2
    have hF3 : HasDerivAt (fun y ↦ (2 / 3) * (F y) ^ 3)
        ((2 / 3) * (3 * (F x) ^ 2 * logisticPDF θ₀ x)) x :=
      (by simpa using hF.fun_pow 3 : HasDerivAt (fun y ↦ (F y) ^ 3) _ x).const_mul (2 / 3)
    refine (hF2.fun_sub hF3).congr_deriv ?_
    dsimp only [F]; rw [logisticPDF_def]
    have h_pos : 0 < 1 + Real.exp (-(x - θ₀)) := by positivity
    field_simp [h_pos.ne']; ring
  have hG_top : Tendsto G atTop (𝓝 (1 / 3)) := by
    have h1 : Tendsto G atTop (𝓝 ((1 : ℝ) ^ 2 - (2 / 3) * (1 : ℝ) ^ 3)) :=
      ((tendsto_logisticCDF_atTop θ₀).pow 2).sub
        (((tendsto_logisticCDF_atTop θ₀).pow 3).const_mul (2 / 3))
    norm_num at h1; exact h1
  have hG_bot : Tendsto G atBot (𝓝 0) := by
    have h0 : Tendsto G atBot (𝓝 ((0 : ℝ) ^ 2 - (2 / 3) * (0 : ℝ) ^ 3)) :=
      ((tendsto_logisticCDF_atBot θ₀).pow 2).sub
        (((tendsto_logisticCDF_atBot θ₀).pow 3).const_mul (2 / 3))
    norm_num at h0; exact h0
  have h_int := (integrable_and_integral_eq_sub_of_hasDerivAt hG_deriv
    (by fun_prop) (fun x ↦ by positivity) hG_bot hG_top).2
  linarith

/-- The Fisher information of the logistic location family is strictly positive:
$I_X(\theta_0) > 0$. -/
theorem modelFisherInfo_logisticPDF_pos (θ₀ : ℝ) :
    0 < modelFisherInfo
      (volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF θ₀ x)))
      logisticPDF θ₀ := by
  rw [modelFisherInfo_logisticPDF_eq]; norm_num

/-- The logistic location family satisfies `HasSubGaussianLogLikLipschitz` on any parameter set
$K \subseteq \mathbb{R}$ with constant envelope $H(x) = 1$. -/
theorem hasSubGaussianLogLikLipschitz_logisticPDF
    (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] (K : Set ℝ) :
    HasSubGaussianLogLikLipschitz P₀ K logisticPDF (fun _ ↦ 1) 1 :=
  hasSubGaussianLogLikLipschitz_of_bdd P₀ K logisticPDF (fun _ ↦ 1) 1
    (fun _ ↦ zero_le_one) (fun θ _ θ' _ x ↦ abs_log_logisticPDF_sub_le θ θ' x)
    aemeasurable_const zero_lt_one (fun _ ↦ le_rfl)

/-- The logistic location family satisfies `HasSubExponentialScoreDerivLipschitz` on any parameter
set $K \subseteq \mathbb{R}$ with $K_1 = 1/2$ and constant envelope $\bar{H}(x) = K_2 = 1/2$. -/
theorem hasSubExponentialScoreDerivLipschitz_logisticPDF
    (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] (K : Set ℝ) (θ₀ : ℝ) :
    HasSubExponentialScoreDerivLipschitz P₀ K logisticPDF θ₀
      (fun _ ↦ 1 / 2) (1 / 2) (1 / 2) := by
  have hs_meas : AEMeasurable (scoreDerivFun logisticPDF θ₀) P₀ := by
    rw [funext (scoreDerivFun_logisticPDF_eq_neg_two_mul θ₀)]
    exact ((measurable_logisticPDF θ₀).const_mul (-2)).aemeasurable
  exact hasSubExponentialScoreDerivLipschitz_of_bdd P₀ K logisticPDF θ₀
    (fun _ ↦ 1 / 2) (1 / 2) (1 / 2) (fun _ ↦ by norm_num)
    (fun θ _ x ↦ by
      simpa only [abs_sub_comm θ₀ θ] using abs_scoreDerivFun_logisticPDF_sub_le θ₀ θ x)
    hs_meas aemeasurable_const (by norm_num) (by norm_num)
    (abs_scoreDerivFun_logisticPDF_le_half θ₀) (fun _ ↦ le_rfl)

/-- Joint non-vacuity and intended-domain regularity verification for the logistic location family
`logisticPDF`: for any true location parameter $\theta_0 \in \mathbb{R}$ and bound $B > |\theta_0|$,
the compact parameter domain $K = [-B, B]$, open interior $\Theta = (-B, B)$, and true data
distribution $P_0 = \mathrm{volume.withDensity}(f(\cdot \mid \theta_0))$ simultaneously satisfy all
domain, probability density, centered score, positive Fisher information ($I_X(\theta_0) = 1/3$),
sub-Gaussian log-likelihood Lipschitz, and sub-exponential score-derivative Lipschitz assumptions of
Theorems 1 and 2 and Corollary 1. -/
theorem logisticPDF_joint_regularity {θ₀ B : ℝ} (hθ₀ : |θ₀| < B) :
    let K : Set ℝ := Set.Icc (-B) B
    let Θ : Set ℝ := Set.Ioo (-B) B
    let P₀ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF θ₀ x))
    IsProbabilityMeasure P₀ ∧
      (IsCompact K ∧ K.Nonempty ∧ IsOpen Θ ∧ Θ ⊆ K ∧ θ₀ ∈ Θ) ∧
      IsProbabilityDensity (logisticPDF θ₀) ∧
      (∫ x, scoreFun logisticPDF θ₀ x ∂P₀ = 0) ∧
      (modelFisherInfo P₀ logisticPDF θ₀ = 1 / 3 ∧
        0 < modelFisherInfo P₀ logisticPDF θ₀) ∧
      HasSubGaussianLogLikLipschitz P₀ K logisticPDF (fun _ ↦ 1) 1 ∧
      @HasSubExponentialScoreDerivLipschitz _ _ P₀
        (isProbabilityMeasure_withDensity_logisticPDF θ₀) K logisticPDF θ₀
        (fun _ ↦ 1 / 2) (1 / 2) (1 / 2) := by
  have hP₀ : IsProbabilityMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF θ₀ x))) :=
    isProbabilityMeasure_withDensity_logisticPDF θ₀
  have hmem : θ₀ ∈ Set.Ioo (-B) B := abs_lt.mp hθ₀
  exact ⟨hP₀,
    ⟨isCompact_Icc, ⟨θ₀, Ioo_subset_Icc_self hmem⟩, isOpen_Ioo, Ioo_subset_Icc_self, hmem⟩,
    isProbabilityDensity_logisticPDF θ₀,
    integral_scoreFun_logisticPDF_eq_zero θ₀,
    ⟨modelFisherInfo_logisticPDF_eq θ₀, modelFisherInfo_logisticPDF_pos θ₀⟩,
    hasSubGaussianLogLikLipschitz_logisticPDF _ _,
    hasSubExponentialScoreDerivLipschitz_logisticPDF _ _ θ₀⟩

/-! ### 3. Cauchy Scale Family and Appendix C Bounds -/

/-- Probability density function of the Cauchy model with unknown scale parameter $\theta > 0$:
$$f(x \mid \theta) = \frac{1}{\pi\theta}\frac{1}{1 + (x/\theta)^2}, \qquad x \in \mathbb{R}.$$ -/
noncomputable def cauchyScalePDF (θ x : ℝ) : ℝ :=
  (Real.pi * θ)⁻¹ * (1 + (x / θ) ^ 2)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2605_07107.cauchyScalePDF`. -/
theorem cauchyScalePDF_def (θ x : ℝ) :
    cauchyScalePDF θ x = (Real.pi * θ)⁻¹ * (1 + (x / θ) ^ 2)⁻¹ := rfl

/-- Evaluation of `Papers.arxiv_2605_07107.cauchyScalePDF` at $(\theta, x)$. -/
@[simp, grind =]
theorem cauchyScalePDF_apply (θ x : ℝ) :
    cauchyScalePDF θ x = (Real.pi * θ)⁻¹ * (1 + (x / θ) ^ 2)⁻¹ := rfl

/-- The Cauchy scale density is continuous in $x$ for every $\theta \in \mathbb{R}$. -/
@[fun_prop]
theorem continuous_cauchyScalePDF (θ : ℝ) : Continuous (cauchyScalePDF θ) :=
  continuous_const.mul ((continuous_const.add ((continuous_id.div_const θ).pow 2)).inv₀
    fun x ↦ (by positivity : 1 + (x / θ) ^ 2 ≠ 0))

/-- For $\theta > 0$, the Cauchy scale density is strictly positive everywhere on $\mathbb{R}$. -/
theorem cauchyScalePDF_pos {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : 0 < cauchyScalePDF θ x := by
  rw [cauchyScalePDF_def]; positivity

/-- For $\theta \ge 0$, the Cauchy scale density is nonnegative everywhere on $\mathbb{R}$. -/
theorem cauchyScalePDF_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) : 0 ≤ cauchyScalePDF θ x := by
  rw [cauchyScalePDF_def]; positivity

/-- Rational representation of the Cauchy scale density for $\theta \ne 0$:
$$f(x \mid \theta) = \frac{\theta}{\pi(\theta^2 + x^2)}.$$ -/
theorem cauchyScalePDF_eq_div {θ : ℝ} (hθ : θ ≠ 0) (x : ℝ) :
    cauchyScalePDF θ x = θ / (Real.pi * (θ ^ 2 + x ^ 2)) := by
  rw [cauchyScalePDF_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h_quad : 0 < θ ^ 2 + x ^ 2 := by positivity
  have h_one : 0 < 1 + (x / θ) ^ 2 := by positivity
  field_simp [hθ, hpi, h_quad.ne', h_one.ne']

/-- The centered Cauchy cumulative distribution antiderivative
$F_\theta(x) = \pi^{-1} \arctan(x / \theta)$ has derivative `cauchyScalePDF θ x`
for $\theta > 0$. -/
theorem hasDerivAt_cauchyScaleCDF (θ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.pi⁻¹ * Real.arctan (y / θ)) (cauchyScalePDF θ x) x := by
  have h_div : HasDerivAt (fun y : ℝ ↦ y / θ) (1 / θ) x := (hasDerivAt_id x).div_const θ
  refine (h_div.arctan.const_mul Real.pi⁻¹).congr_deriv ?_
  rw [cauchyScalePDF_def]; ring

private theorem tendsto_cauchyScaleCDF_atTop {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun y : ℝ ↦ Real.pi⁻¹ * Real.arctan (y / θ)) atTop (𝓝 (1 / 2)) := by
  have h_div : Tendsto (fun y : ℝ ↦ y / θ) atTop atTop := tendsto_id.atTop_div_const hθ
  have h_atan : Tendsto (fun y : ℝ ↦ Real.pi⁻¹ * Real.arctan (y / θ)) atTop
      (𝓝 (Real.pi⁻¹ * (Real.pi / 2))) :=
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h_div).const_mul Real.pi⁻¹
  have h_eq : Real.pi⁻¹ * (Real.pi / 2) = 1 / 2 := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  rwa [h_eq] at h_atan

private theorem tendsto_cauchyScaleCDF_atBot {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun y : ℝ ↦ Real.pi⁻¹ * Real.arctan (y / θ)) atBot (𝓝 (-(1 / 2))) := by
  have h_div : Tendsto (fun y : ℝ ↦ y / θ) atBot atBot := tendsto_id.atBot_div_const hθ
  have h_atan : Tendsto (fun y : ℝ ↦ Real.pi⁻¹ * Real.arctan (y / θ)) atBot
      (𝓝 (Real.pi⁻¹ * -(Real.pi / 2))) :=
    ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h_div).const_mul Real.pi⁻¹
  have h_eq : Real.pi⁻¹ * -(Real.pi / 2) = -(1 / 2) := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  rwa [h_eq] at h_atan

/-- For $\theta > 0$, the Cauchy scale density is integrable with respect to Lebesgue measure on
$\mathbb{R}$. -/
theorem integrable_cauchyScalePDF {θ : ℝ} (hθ : 0 < θ) :
    Integrable (cauchyScalePDF θ) volume :=
  (integrable_and_integral_eq_sub_of_hasDerivAt (hasDerivAt_cauchyScaleCDF θ)
    (continuous_cauchyScalePDF θ) (cauchyScalePDF_nonneg hθ.le)
    (tendsto_cauchyScaleCDF_atBot hθ) (tendsto_cauchyScaleCDF_atTop hθ)).1

/-- For $\theta > 0$, the Lebesgue integral of the Cauchy scale density over $\mathbb{R}$ equals
$1$. -/
theorem integral_cauchyScalePDF_eq_one {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : ℝ, cauchyScalePDF θ x = 1 := by
  have h := (integrable_and_integral_eq_sub_of_hasDerivAt (hasDerivAt_cauchyScaleCDF θ)
    (continuous_cauchyScalePDF θ) (cauchyScalePDF_nonneg hθ.le)
    (tendsto_cauchyScaleCDF_atBot hθ) (tendsto_cauchyScaleCDF_atTop hθ)).2
  linarith

/-- For every scale parameter $\theta > 0$, `cauchyScalePDF θ` is a probability density on
$\mathbb{R}$. -/
theorem isProbabilityDensity_cauchyScalePDF {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityDensity (cauchyScalePDF θ) :=
  ⟨cauchyScalePDF_nonneg hθ.le, integrable_cauchyScalePDF hθ, integral_cauchyScalePDF_eq_one hθ⟩

/-- Pointwise logarithm of the Cauchy scale density for $\theta > 0$:
$$\log f(x \mid \theta) = \log \theta - \log \pi - \log(\theta^2 + x^2).$$ -/
theorem log_cauchyScalePDF {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    Real.log (cauchyScalePDF θ x) =
      Real.log θ - Real.log Real.pi - Real.log (θ ^ 2 + x ^ 2) := by
  have h_quad : 0 < θ ^ 2 + x ^ 2 := by positivity
  have h_pi_quad : 0 < Real.pi * (θ ^ 2 + x ^ 2) := by positivity
  rw [cauchyScalePDF_eq_div hθ.ne', Real.log_div hθ.ne' h_pi_quad.ne',
    Real.log_mul Real.pi_pos.ne' h_quad.ne']; ring

/-- Pointwise parameter derivative of the log-density of the Cauchy scale model for $\theta > 0$:
$$\frac{\partial}{\partial \theta} \log f(x \mid \theta) =
  \frac{x^2 - \theta^2}{\theta(\theta^2 + x^2)}.$$ -/
theorem hasDerivAt_log_cauchyScalePDF {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    HasDerivAt (fun u ↦ Real.log (cauchyScalePDF u x))
      ((x ^ 2 - θ ^ 2) / (θ * (θ ^ 2 + x ^ 2))) θ := by
  have h_ev : (fun u ↦ Real.log (cauchyScalePDF u x)) =ᶠ[𝓝 θ]
      fun u ↦ Real.log u - Real.log Real.pi - Real.log (u ^ 2 + x ^ 2) := by
    filter_upwards [Ioi_mem_nhds hθ] with u hu; exact log_cauchyScalePDF hu x
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.log u - Real.log Real.pi) θ⁻¹ θ := by
    simpa using (Real.hasDerivAt_log hθ.ne').sub_const (Real.log Real.pi)
  have h_quad_deriv : HasDerivAt (fun u : ℝ ↦ u ^ 2 + x ^ 2) (2 * θ) θ := by
    have h_sq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * θ * 1) θ := by
      simpa using (hasDerivAt_id θ).fun_pow 2
    simpa using h_sq.add_const (x ^ 2)
  have h_quad_pos : 0 < θ ^ 2 + x ^ 2 := by positivity
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.log (u ^ 2 + x ^ 2))
      (2 * θ / (θ ^ 2 + x ^ 2)) θ := h_quad_deriv.log h_quad_pos.ne'
  refine ((h1.fun_sub h2).congr_of_eventuallyEq h_ev).congr_deriv ?_
  field_simp [hθ.ne', h_quad_pos.ne']; ring

/-- Closed-form score function of the Cauchy scale family for $\theta > 0$:
$$s_\theta(x) = \frac{x^2 - \theta^2}{\theta(\theta^2 + x^2)}.$$ -/
theorem scoreFun_cauchyScalePDF {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    scoreFun cauchyScalePDF θ x = (x ^ 2 - θ ^ 2) / (θ * (θ ^ 2 + x ^ 2)) := by
  rw [scoreFun_def]; exact (hasDerivAt_log_cauchyScalePDF hθ x).deriv

/-- Parameter derivative of the score function of the Cauchy scale family for $\theta > 0$:
$$s'_\theta(x) = -\frac{1}{\theta^2} + \frac{2(\theta^2 - x^2)}{(\theta^2 + x^2)^2}.$$ -/
theorem hasDerivAt_scoreFun_cauchyScalePDF {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    HasDerivAt (fun u ↦ scoreFun cauchyScalePDF u x)
      (-(θ ^ 2)⁻¹ + 2 * (θ ^ 2 - x ^ 2) / (θ ^ 2 + x ^ 2) ^ 2) θ := by
  have h_ev : (fun u ↦ scoreFun cauchyScalePDF u x) =ᶠ[𝓝 θ]
      fun u ↦ u⁻¹ - 2 * u / (u ^ 2 + x ^ 2) := by
    filter_upwards [Ioi_mem_nhds hθ] with u (hu : 0 < u)
    rw [scoreFun_cauchyScalePDF hu]
    have h_quad : 0 < u ^ 2 + x ^ 2 := by positivity
    field_simp [hu.ne', h_quad.ne']; ring
  have h1 : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(θ ^ 2)⁻¹) θ := hasDerivAt_inv hθ.ne'
  have h_num : HasDerivAt (fun u : ℝ ↦ 2 * u) (2 * 1) θ := (hasDerivAt_id θ).const_mul 2
  have h_den : HasDerivAt (fun u : ℝ ↦ u ^ 2 + x ^ 2) (2 * θ) θ := by
    have h_sq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * θ * 1) θ := by
      simpa using (hasDerivAt_id θ).fun_pow 2
    simpa using h_sq.add_const (x ^ 2)
  have h_den_pos : 0 < θ ^ 2 + x ^ 2 := by positivity
  have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u / (u ^ 2 + x ^ 2))
      ((2 * 1 * (θ ^ 2 + x ^ 2) - 2 * θ * (2 * θ)) / (θ ^ 2 + x ^ 2) ^ 2) θ :=
    h_num.fun_div h_den h_den_pos.ne'
  exact ((h1.fun_sub h2).congr_of_eventuallyEq h_ev).congr_deriv (by ring)

/-- Closed-form score derivative of the Cauchy scale family for $\theta > 0$:
$$s'_\theta(x) = -\frac{1}{\theta^2} + \frac{2(\theta^2 - x^2)}{(\theta^2 + x^2)^2}.$$ -/
theorem scoreDerivFun_cauchyScalePDF {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    scoreDerivFun cauchyScalePDF θ x =
      -(θ ^ 2)⁻¹ + 2 * (θ ^ 2 - x ^ 2) / (θ ^ 2 + x ^ 2) ^ 2 := by
  rw [scoreDerivFun_def]; exact (hasDerivAt_scoreFun_cauchyScalePDF hθ x).deriv

/-- Parameter derivative of the score derivative $s'_\theta(x)$ of the Cauchy scale family for
$\theta > 0$:
$$\frac{\partial}{\partial \theta} s'_\theta(x) =
  \frac{2}{\theta^3} + \frac{4\theta(3x^2 - \theta^2)}{(\theta^2 + x^2)^3}.$$ -/
theorem hasDerivAt_scoreDerivFun_cauchyScalePDF {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    HasDerivAt (fun u ↦ scoreDerivFun cauchyScalePDF u x)
      (2 / θ ^ 3 + 4 * θ * (3 * x ^ 2 - θ ^ 2) / (θ ^ 2 + x ^ 2) ^ 3) θ := by
  have h_ev : (fun u ↦ scoreDerivFun cauchyScalePDF u x) =ᶠ[𝓝 θ]
      fun u ↦ -1 / u ^ 2 + 2 * (u ^ 2 - x ^ 2) / (u ^ 2 + x ^ 2) ^ 2 := by
    filter_upwards [Ioi_mem_nhds hθ] with u (hu : 0 < u)
    rw [scoreDerivFun_cauchyScalePDF hu, neg_div, one_div]
  have h_sq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * θ) θ := by
    simpa using (hasDerivAt_id θ).fun_pow 2
  have h1 : HasDerivAt (fun u : ℝ ↦ -1 / u ^ 2)
      ((0 * θ ^ 2 - (-1) * (2 * θ)) / (θ ^ 2) ^ 2) θ :=
    (hasDerivAt_const θ (-1 : ℝ)).fun_div h_sq (pow_ne_zero 2 hθ.ne')
  have h_num : HasDerivAt (fun u : ℝ ↦ 2 * (u ^ 2 - x ^ 2)) (2 * (2 * θ)) θ :=
    (h_sq.sub_const (x ^ 2)).const_mul 2
  have h_den1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 + x ^ 2) (2 * θ) θ := h_sq.add_const (x ^ 2)
  have h_den : HasDerivAt (fun u : ℝ ↦ (u ^ 2 + x ^ 2) ^ 2)
      (2 * (θ ^ 2 + x ^ 2) * (2 * θ)) θ := by simpa using h_den1.fun_pow 2
  have h_den1_pos : 0 < θ ^ 2 + x ^ 2 := by positivity
  have h_den_pos : 0 < (θ ^ 2 + x ^ 2) ^ 2 := by positivity
  have h2 := h_num.fun_div h_den h_den_pos.ne'
  refine ((h1.fun_add h2).congr_of_eventuallyEq h_ev).congr_deriv ?_
  field_simp [hθ.ne', h_den1_pos.ne']; ring

/-- Appendix C pointwise score bound for the Cauchy scale family: for $\theta > 0$,
$$|s_\theta(x)| \le \frac{1}{\theta}.$$ -/
theorem abs_scoreFun_cauchyScalePDF_le_inv {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    |scoreFun cauchyScalePDF θ x| ≤ θ⁻¹ := by
  rw [scoreFun_cauchyScalePDF hθ]
  have h_quad_pos : 0 < θ ^ 2 + x ^ 2 := by positivity
  have h_den_pos : 0 < θ * (θ ^ 2 + x ^ 2) := by positivity
  have h_num_le : |x ^ 2 - θ ^ 2| ≤ θ ^ 2 + x ^ 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg x, sq_nonneg θ], by nlinarith [sq_nonneg x, sq_nonneg θ]⟩
  rw [abs_div, abs_of_pos h_den_pos, ← one_div, div_le_div_iff₀ h_den_pos hθ]
  nlinarith

/-- Appendix C uniform score bound on $\theta \ge \theta_{\min} > 0$:
$$|s_\theta(x)| \le \frac{1}{\theta_{\min}}.$$ -/
theorem abs_scoreFun_cauchyScalePDF_le_inv_min {θ θ_min : ℝ}
    (hmin : 0 < θ_min) (hθ : θ_min ≤ θ) (x : ℝ) :
    |scoreFun cauchyScalePDF θ x| ≤ θ_min⁻¹ :=
  (abs_scoreFun_cauchyScalePDF_le_inv (hmin.trans_le hθ) x).trans (inv_anti₀ hmin hθ)

/-- Pointwise bound on the score derivative of the Cauchy scale family: for $\theta > 0$,
$$|s'_\theta(x)| \le \frac{3}{\theta^2}.$$ -/
theorem abs_scoreDerivFun_cauchyScalePDF_le {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    |scoreDerivFun cauchyScalePDF θ x| ≤ 3 / θ ^ 2 := by
  rw [scoreDerivFun_cauchyScalePDF hθ]
  have h_quad_pos : 0 < θ ^ 2 + x ^ 2 := by positivity
  have h_den_pos : 0 < (θ ^ 2 + x ^ 2) ^ 2 := by positivity
  have h_num_le : |θ ^ 2 - x ^ 2| ≤ θ ^ 2 + x ^ 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg x, sq_nonneg θ], by nlinarith [sq_nonneg x, sq_nonneg θ]⟩
  have h_term2 : |2 * (θ ^ 2 - x ^ 2) / (θ ^ 2 + x ^ 2) ^ 2| ≤ 2 / θ ^ 2 := by
    rw [abs_div, abs_of_pos h_den_pos, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
      div_le_div_iff₀ h_den_pos (sq_pos_of_pos hθ)]
    nlinarith [le_add_of_nonneg_right (a := θ ^ 2) (sq_nonneg x)]
  calc
    |-(θ ^ 2)⁻¹ + 2 * (θ ^ 2 - x ^ 2) / (θ ^ 2 + x ^ 2) ^ 2|
        ≤ |-(θ ^ 2)⁻¹| + |2 * (θ ^ 2 - x ^ 2) / (θ ^ 2 + x ^ 2) ^ 2| := abs_add_le _ _
    _ = 1 / θ ^ 2 + |2 * (θ ^ 2 - x ^ 2) / (θ ^ 2 + x ^ 2) ^ 2| := by
          rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hθ)), one_div]
    _ ≤ 1 / θ ^ 2 + 2 / θ ^ 2 := add_le_add_right h_term2 _
    _ = 3 / θ ^ 2 := by ring

/-- Uniform bound on the score derivative of the Cauchy scale family for
$\theta \ge \theta_{\min} > 0$:
$$|s'_\theta(x)| \le \frac{3}{\theta_{\min}^2}.$$ -/
theorem abs_scoreDerivFun_cauchyScalePDF_le_min {θ θ_min : ℝ}
    (hmin : 0 < θ_min) (hθ : θ_min ≤ θ) (x : ℝ) :
    |scoreDerivFun cauchyScalePDF θ x| ≤ 3 / θ_min ^ 2 := by
  refine (abs_scoreDerivFun_cauchyScalePDF_le (hmin.trans_le hθ) x).trans ?_; gcongr

/-- Pointwise bound on the second derivative of the score function of the Cauchy scale family:
for $\theta > 0$,
$$\left|\frac{\partial}{\partial \theta} s'_\theta(x)\right| \le \frac{14}{\theta^3}.$$ -/
theorem abs_deriv_scoreDerivFun_cauchyScalePDF_le {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    |deriv (fun u ↦ scoreDerivFun cauchyScalePDF u x) θ| ≤ 14 / θ ^ 3 := by
  rw [(hasDerivAt_scoreDerivFun_cauchyScalePDF hθ x).deriv]
  have h_quad_pos : 0 < θ ^ 2 + x ^ 2 := by positivity
  have h_den3_pos : 0 < (θ ^ 2 + x ^ 2) ^ 3 := by positivity
  have hθ3_pos : 0 < θ ^ 3 := by positivity
  have h_num_le : |3 * x ^ 2 - θ ^ 2| ≤ 3 * (θ ^ 2 + x ^ 2) :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg x, sq_nonneg θ], by nlinarith [sq_nonneg x, sq_nonneg θ]⟩
  have h_term2 : |4 * θ * (3 * x ^ 2 - θ ^ 2) / (θ ^ 2 + x ^ 2) ^ 3| ≤ 12 / θ ^ 3 := by
    rw [abs_div, abs_of_pos h_den3_pos, abs_mul (4 * θ) (3 * x ^ 2 - θ ^ 2),
      abs_of_pos (by positivity : 0 < 4 * θ), div_le_div_iff₀ h_den3_pos hθ3_pos]
    have h_s2 : (θ ^ 2) ^ 2 ≤ (θ ^ 2 + x ^ 2) ^ 2 := by
      nlinarith [le_add_of_nonneg_right (a := θ ^ 2) (sq_nonneg x)]
    have h_prod : (θ ^ 2) ^ 2 * |3 * x ^ 2 - θ ^ 2| ≤
        (θ ^ 2 + x ^ 2) ^ 2 * (3 * (θ ^ 2 + x ^ 2)) :=
      mul_le_mul h_s2 h_num_le (abs_nonneg _) (by positivity)
    nlinarith
  calc
    |2 / θ ^ 3 + 4 * θ * (3 * x ^ 2 - θ ^ 2) / (θ ^ 2 + x ^ 2) ^ 3|
        ≤ |2 / θ ^ 3| + |4 * θ * (3 * x ^ 2 - θ ^ 2) / (θ ^ 2 + x ^ 2) ^ 3| := abs_add_le _ _
    _ = 2 / θ ^ 3 + |4 * θ * (3 * x ^ 2 - θ ^ 2) / (θ ^ 2 + x ^ 2) ^ 3| := by
          rw [abs_of_pos (by positivity : 0 < 2 / θ ^ 3)]
    _ ≤ 2 / θ ^ 3 + 12 / θ ^ 3 := add_le_add_right h_term2 _
    _ = 14 / θ ^ 3 := by ring

/-- Uniform bound on the second derivative of the score function of the Cauchy scale family for
$\theta \ge \theta_{\min} > 0$:
$$\left|\frac{\partial}{\partial \theta} s'_\theta(x)\right| \le \frac{14}{\theta_{\min}^3}.$$ -/
theorem abs_deriv_scoreDerivFun_cauchyScalePDF_le_min {θ θ_min : ℝ}
    (hmin : 0 < θ_min) (hθ : θ_min ≤ θ) (x : ℝ) :
    |deriv (fun u ↦ scoreDerivFun cauchyScalePDF u x) θ| ≤ 14 / θ_min ^ 3 := by
  refine (abs_deriv_scoreDerivFun_cauchyScalePDF_le (hmin.trans_le hθ) x).trans ?_; gcongr

/-- Lipschitz bound for the log-density of the Cauchy scale family on
$[\theta_{\min}, \infty)$ ($\theta_{\min} > 0$):
$$|\log f(x \mid \theta) - \log f(x \mid \theta')| \le
  \frac{1}{\theta_{\min}}\,|\theta - \theta'|.$$ -/
theorem abs_log_cauchyScalePDF_sub_le {θ_min θ θ' : ℝ}
    (hmin : 0 < θ_min) (hθ : θ_min ≤ θ) (hθ' : θ_min ≤ θ') (x : ℝ) :
    |Real.log (cauchyScalePDF θ x) - Real.log (cauchyScalePDF θ' x)| ≤
      θ_min⁻¹ * |θ - θ'| :=
  abs_log_sub_log_le_of_abs_scoreFun_le (convex_Ici θ_min) Subset.rfl cauchyScalePDF
    (fun _ ↦ θ_min⁻¹) x
    (fun _ hu ↦ (hasDerivAt_log_cauchyScalePDF (hmin.trans_le hu) x).differentiableAt)
    (fun _ hu ↦ abs_scoreFun_cauchyScalePDF_le_inv_min hmin hu x) hθ hθ'

/-- Lipschitz bound for the score derivative of the Cauchy scale family on
$[\theta_{\min}, \infty)$ ($\theta_{\min} > 0$):
$$|s'_\theta(x) - s'_{\theta'}(x)| \le \frac{14}{\theta_{\min}^3}\,|\theta - \theta'|.$$ -/
theorem abs_scoreDerivFun_cauchyScalePDF_sub_le {θ_min θ θ' : ℝ}
    (hmin : 0 < θ_min) (hθ : θ_min ≤ θ) (hθ' : θ_min ≤ θ') (x : ℝ) :
    |scoreDerivFun cauchyScalePDF θ x - scoreDerivFun cauchyScalePDF θ' x| ≤
      (14 / θ_min ^ 3) * |θ - θ'| := by
  have h_mvt := (convex_Ici θ_min).norm_image_sub_le_of_norm_deriv_le
    (f := fun v ↦ scoreDerivFun cauchyScalePDF v x)
    (fun u (hu : θ_min ≤ u) ↦
      (hasDerivAt_scoreDerivFun_cauchyScalePDF (hmin.trans_le hu) x).differentiableAt)
    (fun u (hu : θ_min ≤ u) ↦ by
      simpa only [Real.norm_eq_abs] using
        abs_deriv_scoreDerivFun_cauchyScalePDF_le_min hmin hu x)
    hθ' hθ
  simpa only [Real.norm_eq_abs] using h_mvt

/-- The Cauchy scale family satisfies `HasSubGaussianLogLikLipschitz` on any parameter domain
$K \subseteq [\theta_{\min}, \infty)$ ($\theta_{\min} > 0$) with constant envelope
$H(x) = \theta_{\min}^{-1}$. -/
theorem hasSubGaussianLogLikLipschitz_cauchyScalePDF
    (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {K : Set ℝ} {θ_min : ℝ}
    (hmin : 0 < θ_min) (hK : K ⊆ Set.Ici θ_min) :
    HasSubGaussianLogLikLipschitz P₀ K cauchyScalePDF (fun _ ↦ θ_min⁻¹) θ_min⁻¹ :=
  hasSubGaussianLogLikLipschitz_of_bdd P₀ K cauchyScalePDF (fun _ ↦ θ_min⁻¹) θ_min⁻¹
    (fun _ ↦ inv_nonneg.mpr hmin.le)
    (fun _ hθ _ hθ' x ↦ abs_log_cauchyScalePDF_sub_le hmin (hK hθ) (hK hθ') x)
    aemeasurable_const (inv_pos.mpr hmin) (fun _ ↦ le_rfl)

/-- The Cauchy scale family satisfies `HasSubExponentialScoreDerivLipschitz` on any parameter
domain $K \subseteq [\theta_{\min}, \infty)$ ($\theta_{\min} > 0$) with
$K_1 = 3 / \theta_{\min}^2$ and constant envelope
$\bar{H}(x) = K_2 = 14 / \theta_{\min}^3$. -/
theorem hasSubExponentialScoreDerivLipschitz_cauchyScalePDF
    (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {K : Set ℝ} {θ_min θ₀ : ℝ}
    (hmin : 0 < θ_min) (hK : K ⊆ Set.Ici θ_min) (hθ₀ : θ_min ≤ θ₀) :
    HasSubExponentialScoreDerivLipschitz P₀ K cauchyScalePDF θ₀
      (fun _ ↦ 14 / θ_min ^ 3) (3 / θ_min ^ 2) (14 / θ_min ^ 3) := by
  have hs_meas : AEMeasurable (scoreDerivFun cauchyScalePDF θ₀) P₀ := by
    have h_eq : scoreDerivFun cauchyScalePDF θ₀ =
        fun x ↦ -(θ₀ ^ 2)⁻¹ + 2 * (θ₀ ^ 2 - x ^ 2) / (θ₀ ^ 2 + x ^ 2) ^ 2 := by
      ext x; exact scoreDerivFun_cauchyScalePDF (hmin.trans_le hθ₀) x
    rw [h_eq]; fun_prop
  exact hasSubExponentialScoreDerivLipschitz_of_bdd P₀ K cauchyScalePDF θ₀
    (fun _ ↦ 14 / θ_min ^ 3) (3 / θ_min ^ 2) (14 / θ_min ^ 3) (fun _ ↦ by positivity)
    (fun θ hθ x ↦ by
      simpa only [abs_sub_comm θ₀ θ] using
        abs_scoreDerivFun_cauchyScalePDF_sub_le hmin hθ₀ (hK hθ) x)
    hs_meas aemeasurable_const (by positivity) (by positivity)
    (abs_scoreDerivFun_cauchyScalePDF_le_min hmin hθ₀) (fun _ ↦ le_rfl)

end Papers.arxiv_2605_07107
