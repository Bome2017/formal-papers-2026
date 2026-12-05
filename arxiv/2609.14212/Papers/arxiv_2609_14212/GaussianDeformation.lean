module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Sun, "Gaussian Normalized Coordinates
   and Risk-Neutral CDF Deformations", arXiv:2609.14212 (v1), https://arxiv.org/abs/2609.14212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gaussian CDF and Density Deformations

This module formalizes the general theory of Gaussian-normalized cumulative distribution function
(CDF) deformations and density deformations from Jian Sun, *Gaussian Normalized Coordinates and
Risk-Neutral CDF Deformations* (`arXiv:2609.14212v1`, Section 2).

Given a candidate CDF $h : \mathbb{R} \to \mathbb{R}$ expressed in an increasing Gaussian
normalized coordinate $z$, its Gaussian CDF deformation is
$$\eta(z) = \frac{h(z) - \Phi(z)}{\phi(z)}, \qquad h(z) = \Phi(z) + \phi(z)\eta(z),$$
where $\phi$ and $\Phi$ are the standard normal density and CDF. The associated Gaussian-relative
density deformation is
$$\mathcal{M}_z(\eta) = 1 + \eta'(z) - z\,\eta(z),$$
which satisfies $h'(z) = \phi(z)\,\mathcal{M}_z(\eta)$ whenever $\eta$ is differentiable.

## Main declarations

- `Papers.«arxiv-2609.14212».stdNormPDF`, `Papers.«arxiv-2609.14212».stdNormCDF`,
  `Papers.«arxiv-2609.14212».millsRatio`: standard normal density $\phi$, cumulative distribution
  function $\Phi$, and Mills' ratio $R(z) = \Phi(-z) / \phi(z)$ with positivity, symmetry,
  derivative, smoothness, monotonicity, integrability, and limit API.
- `Papers.«arxiv-2609.14212».gaussianCDFDeformation`,
  `Papers.«arxiv-2609.14212».cdfFromGaussianDeformation`,
  `Papers.«arxiv-2609.14212».gaussianDensityDeformation`,
  `Papers.«arxiv-2609.14212».zeroDensityCurve`: the CDF deformation $\eta$, reconstruction $h$,
  density operator $\mathcal{M}_z(\eta)$, and zero-density curves $\eta_c$, together with their
  `@[simp, grind =]` inversion and benchmark API.
- `Papers.«arxiv-2609.14212».hasDerivAt_cdfFromGaussianDeformation`,
  `Papers.«arxiv-2609.14212».gaussian_cdf_density_deformation`,
  `Papers.«arxiv-2609.14212».eq_stdNormCDF_iff_gaussianCDFDeformation_eq_zero`: differential
  relation $h'(z) = \phi(z)\,\mathcal{M}_z(\eta)$, sign equivalence $h'(z) \ge 0 \iff
  \mathcal{M}_z(\eta) \ge 0$, density ratio $\mathcal{M}_z(\eta) = h'(z) / \phi(z)$, and
  Gaussian benchmark characterization.
- `Papers.«arxiv-2609.14212».gaussianDensityDeformation_nonneg_iff_monotone`,
  `Papers.«arxiv-2609.14212».gaussianDensityDeformation_integrable_and_integral_eq_one`,
  `Papers.«arxiv-2609.14212».cdfFromDensityRatio`,
  `Papers.«arxiv-2609.14212».deformationFromDensityRatio`,
  `Papers.«arxiv-2609.14212».cdf_and_deformation_of_densityRatio`: complete characterization of the
  Gaussian no-arbitrage inequality $\mathcal{M}_z(\eta) \ge 0$ via monotonicity of $h$, unit-mass
  Gaussian integrability, and reconstruction from a nonnegative locally integrable density ratio.
- `Papers.«arxiv-2609.14212».cdf_bounds_iff_millsRatio_bounds`,
  `Papers.«arxiv-2609.14212».zeroDensityCurve_eq_millsRatio`,
  `Papers.«arxiv-2609.14212».cdfFromGaussianDeformation_zeroDensityCurve`,
  `Papers.«arxiv-2609.14212».gaussianDensityDeformation_eq_zero_iff`,
  `Papers.«arxiv-2609.14212».gaussianDensityDeformation_eq_zero_on_convex_iff`: equivalence between
  the digital bounds $0 \le h(z) \le 1$ and the Mills-ratio barriers $-R(-z) \le \eta(z) \le R(z)$,
  and classification of solutions to $\mathcal{M}_z(\eta) = 0$ on $\mathbb{R}$ and on
  nondegenerate convex intervals.

## Source correspondence

`Gaussian_Normalized_Coordinates.tex` (`\label{sec:gaussian}`):
- `\label{eq:mills}`: `millsRatio`, `millsRatio_eq_cdf_neg_div_pdf`,
  `millsRatio_eq_cdf_neg_div_pdf_neg`.
- `\label{eq:eta-def}` and `\label{eq:gaussian-cdf-form}`: `gaussianCDFDeformation`,
  `cdfFromGaussianDeformation`, `cdfFromGaussianDeformation_eq_iff`,
  `gaussianCDFDeformation_cdfFromGaussianDeformation`,
  `cdfFromGaussianDeformation_gaussianCDFDeformation`.
- `\label{thm:gaussian-skew}` and `\label{eq:M-operator}`–`\label{eq:density-ratio}`:
  `gaussianDensityDeformation`, `hasDerivAt_cdfFromGaussianDeformation`,
  `gaussian_cdf_density_deformation`, `eq_stdNormCDF_iff_gaussianCDFDeformation_eq_zero`,
  `gaussianDensityDeformation_zero`.
- `\label{prop:complete-M}` and `\label{eq:m-normalization}`–`\label{eq:eta-from-m}`:
  `gaussianDensityDeformation_nonneg_iff_monotone`,
  `gaussianDensityDeformation_integrable_and_integral_eq_one`, `cdfFromDensityRatio`,
  `deformationFromDensityRatio`, `cdf_and_deformation_of_densityRatio`.
- `\label{prop:mills-zero-density}` and `\label{eq:mills-bounds}`–`\label{eq:M-equality}`:
  `zeroDensityCurve`, `cdf_bounds_iff_millsRatio_bounds`, `zeroDensityCurve_eq_millsRatio`,
  `cdfFromGaussianDeformation_zeroDensityCurve`, `gaussianDensityDeformation_eq_zero_iff`,
  `gaussianDensityDeformation_eq_zero_on_convex_iff`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology NNReal

namespace Papers.arxiv_2609_14212

/-! ### Standard normal density, CDF, and Mills' ratio -/

/-- The standard normal probability density function
$\phi(z) = (2\pi)^{-1/2} e^{-z^2 / 2}$. -/
def stdNormPDF (z : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 z

/-- Defining formula for `stdNormPDF`. -/
theorem stdNormPDF_def (z : ℝ) :
    stdNormPDF z = ProbabilityTheory.gaussianPDFReal 0 1 z := by
  rfl

/-- The standard normal density is strictly positive everywhere on $\mathbb{R}$. -/
theorem stdNormPDF_pos (z : ℝ) : 0 < stdNormPDF z := by
  rw [stdNormPDF_def]
  exact ProbabilityTheory.gaussianPDFReal_pos 0 1 z one_ne_zero

/-- The standard normal density is nonnegative everywhere on $\mathbb{R}$. -/
theorem stdNormPDF_nonneg (z : ℝ) : 0 ≤ stdNormPDF z :=
  (stdNormPDF_pos z).le

/-- The standard normal density is nowhere zero on $\mathbb{R}$. -/
theorem stdNormPDF_ne_zero (z : ℝ) : stdNormPDF z ≠ 0 :=
  (stdNormPDF_pos z).ne'

/-- Even symmetry of the standard normal density: $\phi(-z) = \phi(z)$. -/
@[simp]
theorem stdNormPDF_neg (z : ℝ) : stdNormPDF (-z) = stdNormPDF z := by
  rw [stdNormPDF_def, stdNormPDF_def]
  exact TauCeti.Probability.gaussianPDFReal_zero_neg 1 z

/-- The standard normal density has derivative $\phi'(z) = -z\,\phi(z)$ at every
$z \in \mathbb{R}$. -/
theorem hasDerivAt_stdNormPDF (z : ℝ) :
    HasDerivAt stdNormPDF (-z * stdNormPDF z) z := by
  rw [funext stdNormPDF_def]
  simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z

/-- Pointwise `deriv` formula for `stdNormPDF`. -/
@[simp]
theorem deriv_stdNormPDF (z : ℝ) : deriv stdNormPDF z = -z * stdNormPDF z :=
  (hasDerivAt_stdNormPDF z).deriv

/-- The standard normal density is smooth ($C^n$ for every $n$) on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_stdNormPDF {n : WithTop ℕ∞} : ContDiff ℝ n stdNormPDF := by
  rw [funext stdNormPDF_def]
  exact TauCeti.Probability.contDiff_gaussianPDFReal 0 1

/-- The standard normal density is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_stdNormPDF : Continuous stdNormPDF :=
  (contDiff_stdNormPDF (n := 1)).continuous

/-- The standard normal density is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_stdNormPDF : Integrable stdNormPDF := by
  rw [funext stdNormPDF_def]
  exact ProbabilityTheory.integrable_gaussianPDFReal 0 1

private lemma stdNormPDF_le_one (z : ℝ) : stdNormPDF z ≤ 1 := by
  rw [stdNormPDF_def, TauCeti.Probability.gaussianPDFReal_zero_one]
  have h2pi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2pi
  have hexp : Real.exp (-(z ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2))
        ≤ 1 * Real.exp (-(z ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hexp zero_le_one
    _ = 1 := mul_one 1

/-- The standard normal cumulative distribution function
$\Phi(z) = \int_{-\infty}^z \phi(u)\,du$. -/
def stdNormCDF (z : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z

/-- Defining formula for `stdNormCDF`. -/
theorem stdNormCDF_def (z : ℝ) :
    stdNormCDF z = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z := by
  rfl

/-- Reflection symmetry of the standard normal CDF: $\Phi(-z) = 1 - \Phi(z)$. -/
theorem stdNormCDF_neg (z : ℝ) : stdNormCDF (-z) = 1 - stdNormCDF z := by
  rw [stdNormCDF_def, stdNormCDF_def]
  exact TauCeti.Probability.cdf_gaussianReal_zero_one_neg z

/-- The standard normal CDF has derivative $\Phi'(z) = \phi(z)$ at every $z \in \mathbb{R}$. -/
theorem hasDerivAt_stdNormCDF (z : ℝ) :
    HasDerivAt stdNormCDF (stdNormPDF z) z := by
  rw [funext stdNormCDF_def, stdNormPDF_def]
  exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z

/-- Pointwise `deriv` formula for `stdNormCDF`. -/
@[simp]
theorem deriv_stdNormCDF (z : ℝ) : deriv stdNormCDF z = stdNormPDF z :=
  (hasDerivAt_stdNormCDF z).deriv

/-- The standard normal CDF is smooth ($C^n$ for every $n \in \mathbb{N}_\infty$) on
$\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_stdNormCDF {n : ℕ∞} : ContDiff ℝ n stdNormCDF := by
  rw [funext stdNormCDF_def]
  exact TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero

/-- The standard normal CDF is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_stdNormCDF : Continuous stdNormCDF :=
  (contDiff_stdNormCDF (n := 1)).continuous

/-- The standard normal CDF is differentiable on $\mathbb{R}$. -/
theorem differentiable_stdNormCDF : Differentiable ℝ stdNormCDF :=
  fun z ↦ (hasDerivAt_stdNormCDF z).differentiableAt

/-- The standard normal CDF is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_stdNormCDF : StrictMono stdNormCDF := by
  rw [funext stdNormCDF_def]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- The standard normal CDF is monotone (nondecreasing) on $\mathbb{R}$. -/
theorem monotone_stdNormCDF : Monotone stdNormCDF :=
  strictMono_stdNormCDF.monotone

/-- The standard normal CDF is strictly positive at every real point. -/
theorem stdNormCDF_pos (z : ℝ) : 0 < stdNormCDF z := by
  rw [stdNormCDF_def]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z

/-- The standard normal CDF is nonnegative at every real point. -/
theorem stdNormCDF_nonneg (z : ℝ) : 0 ≤ stdNormCDF z :=
  (stdNormCDF_pos z).le

/-- The standard normal CDF is strictly less than $1$ at every real point. -/
theorem stdNormCDF_lt_one (z : ℝ) : stdNormCDF z < 1 := by
  rw [stdNormCDF_def]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z

/-- The standard normal CDF is at most $1$ at every real point. -/
theorem stdNormCDF_le_one (z : ℝ) : stdNormCDF z ≤ 1 :=
  (stdNormCDF_lt_one z).le

/-- The standard normal CDF tends to $1$ as $z \to +\infty$. -/
theorem tendsto_stdNormCDF_atTop : Filter.Tendsto stdNormCDF Filter.atTop (nhds 1) := by
  rw [funext stdNormCDF_def]
  exact ProbabilityTheory.tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1)

/-- The standard normal CDF tends to $0$ as $z \to -\infty$. -/
theorem tendsto_stdNormCDF_atBot : Filter.Tendsto stdNormCDF Filter.atBot (nhds 0) := by
  rw [funext stdNormCDF_def]
  exact ProbabilityTheory.tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1)

/-- Left-half-line integral of `stdNormPDF`: $\int_{-\infty}^z \phi(u)\,du = \Phi(z)$. -/
theorem integral_Iic_stdNormPDF (z : ℝ) :
    (∫ u in Set.Iic z, stdNormPDF u) = stdNormCDF z := by
  rw [funext stdNormPDF_def, stdNormCDF_def,
    TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero z,
    TauCeti.Probability.cdf_gaussianReal_zero_one z]
  simp only [sub_zero, NNReal.coe_one, mul_one]

/-- Mills' ratio $R(z) = \Phi(-z) / \phi(z)$ of the standard normal distribution. -/
def millsRatio (z : ℝ) : ℝ :=
  ProbabilityTheory.millsRatio z

/-- Defining formula for `millsRatio`. -/
theorem millsRatio_def (z : ℝ) :
    millsRatio z = ProbabilityTheory.millsRatio z := by
  rfl

/-- Ratio representation $R(z) = \Phi(-z) / \phi(z)$ of Mills' ratio. -/
theorem millsRatio_eq_cdf_neg_div_pdf (z : ℝ) :
    millsRatio z = stdNormCDF (-z) / stdNormPDF z := by
  rw [millsRatio_def, ProbabilityTheory.millsRatio_def, ProbabilityTheory.gaussianQ_eq_cdf_neg,
    stdNormCDF_def, stdNormPDF_def]

/-- Symmetric ratio representation $R(z) = \Phi(-z) / \phi(-z)$ of Mills' ratio. -/
theorem millsRatio_eq_cdf_neg_div_pdf_neg (z : ℝ) :
    millsRatio z = stdNormCDF (-z) / stdNormPDF (-z) := by
  rw [millsRatio_eq_cdf_neg_div_pdf, stdNormPDF_neg]

/-- Mills' ratio is strictly positive everywhere on $\mathbb{R}$. -/
theorem millsRatio_pos (z : ℝ) : 0 < millsRatio z := by
  rw [millsRatio_def]
  exact ProbabilityTheory.millsRatio_pos z

/-- Mills' ratio is nonnegative everywhere on $\mathbb{R}$. -/
theorem millsRatio_nonneg (z : ℝ) : 0 ≤ millsRatio z :=
  (millsRatio_pos z).le

/-- Mills' ratio is nowhere zero on $\mathbb{R}$. -/
theorem millsRatio_ne_zero (z : ℝ) : millsRatio z ≠ 0 :=
  (millsRatio_pos z).ne'

/-! ### Gaussian CDF and density deformations -/

/-- The Gaussian CDF deformation $\eta(z) = (h(z) - \Phi(z)) / \phi(z)$ associated with a
function $h : \mathbb{R} \to \mathbb{R}$. -/
def gaussianCDFDeformation (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  (h z - stdNormCDF z) / stdNormPDF z

/-- Defining formula for `gaussianCDFDeformation`. -/
theorem gaussianCDFDeformation_def (h : ℝ → ℝ) (z : ℝ) :
    gaussianCDFDeformation h z = (h z - stdNormCDF z) / stdNormPDF z := by
  rfl

/-- The function $h(z) = \Phi(z) + \phi(z)\,\eta(z)$ reconstructed from a Gaussian CDF
deformation $\eta : \mathbb{R} \to \mathbb{R}$. -/
def cdfFromGaussianDeformation (η : ℝ → ℝ) (z : ℝ) : ℝ :=
  stdNormCDF z + stdNormPDF z * η z

/-- Defining formula for `cdfFromGaussianDeformation`. -/
theorem cdfFromGaussianDeformation_def (η : ℝ → ℝ) (z : ℝ) :
    cdfFromGaussianDeformation η z = stdNormCDF z + stdNormPDF z * η z := by
  rfl

/-- The Gaussian density deformation operator
$\mathcal{M}_z(\eta) = 1 + \eta'(z) - z\,\eta(z)$. -/
def gaussianDensityDeformation (η : ℝ → ℝ) (z : ℝ) : ℝ :=
  1 + deriv η z - z * η z

/-- Defining formula for `gaussianDensityDeformation`. -/
theorem gaussianDensityDeformation_def (η : ℝ → ℝ) (z : ℝ) :
    gaussianDensityDeformation η z = 1 + deriv η z - z * η z := by
  rfl

/-- The zero-density deformation curve $\eta_c(z) = (c - \Phi(z)) / \phi(z)$ at level
$c \in \mathbb{R}$. -/
def zeroDensityCurve (c z : ℝ) : ℝ :=
  (c - stdNormCDF z) / stdNormPDF z

/-- Defining formula for `zeroDensityCurve`. -/
theorem zeroDensityCurve_def (c z : ℝ) :
    zeroDensityCurve c z = (c - stdNormCDF z) / stdNormPDF z := by
  rfl

/-- Equivalence between $h(z) = \Phi(z) + \phi(z)\eta(z)$ and
$\eta(z) = (h(z) - \Phi(z)) / \phi(z)$. -/
@[simp]
theorem cdfFromGaussianDeformation_eq_iff (h η : ℝ → ℝ) (z : ℝ) :
    cdfFromGaussianDeformation η z = h z ↔ η z = gaussianCDFDeformation h z := by
  have hφ : stdNormPDF z ≠ 0 := stdNormPDF_ne_zero z
  rw [cdfFromGaussianDeformation_def, gaussianCDFDeformation_def, eq_div_iff hφ]
  constructor <;> intro hz <;> linarith

/-- Left-inverse identity: recovering $\eta$ from $\Phi + \phi\,\eta$. -/
@[simp, grind =]
theorem gaussianCDFDeformation_cdfFromGaussianDeformation (η : ℝ → ℝ) (z : ℝ) :
    gaussianCDFDeformation (cdfFromGaussianDeformation η) z = η z := by
  rw [gaussianCDFDeformation_def, cdfFromGaussianDeformation_def, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (stdNormPDF_ne_zero z)]

/-- Right-inverse identity: recovering $h$ from its Gaussian CDF deformation. -/
@[simp, grind =]
theorem cdfFromGaussianDeformation_gaussianCDFDeformation (h : ℝ → ℝ) (z : ℝ) :
    cdfFromGaussianDeformation (gaussianCDFDeformation h) z = h z := by
  rw [cdfFromGaussianDeformation_def, gaussianCDFDeformation_def,
    mul_div_cancel₀ _ (stdNormPDF_ne_zero z), add_sub_cancel]

/-- The standard normal CDF has zero Gaussian CDF deformation. -/
@[simp, grind =]
theorem gaussianCDFDeformation_stdNormCDF (z : ℝ) :
    gaussianCDFDeformation stdNormCDF z = 0 := by
  rw [gaussianCDFDeformation_def, sub_self, zero_div]

/-- The zero deformation has unit Gaussian density deformation everywhere. -/
@[simp, grind =]
theorem gaussianDensityDeformation_zero (z : ℝ) :
    gaussianDensityDeformation (fun _ ↦ 0) z = 1 := by
  rw [gaussianDensityDeformation_def, deriv_const', add_zero, mul_zero, sub_zero]

/-- Reconstructing a CDF from the zero deformation yields the standard normal CDF. -/
@[simp, grind =]
theorem cdfFromGaussianDeformation_zero (z : ℝ) :
    cdfFromGaussianDeformation (fun _ ↦ 0) z = stdNormCDF z := by
  rw [cdfFromGaussianDeformation_def, mul_zero, add_zero]

/-- The Gaussian CDF deformation of a constant function $c$ is the zero-density curve
$\eta_c$. -/
@[simp]
theorem gaussianCDFDeformation_const (c z : ℝ) :
    gaussianCDFDeformation (fun _ ↦ c) z = zeroDensityCurve c z := by
  rfl

/-! ### Differential relation between CDF and density deformations -/

/-- Pointwise differentiability of $h(z) = \Phi(z) + \phi(z)\eta(z)$: if $\eta$ has
derivative $\eta'$ at $z$, then $h$ has derivative $\phi(z)(1 + \eta' - z\,\eta(z))$ at $z$. -/
theorem hasDerivAt_cdfFromGaussianDeformation {η : ℝ → ℝ} {η' z : ℝ}
    (hη : HasDerivAt η η' z) :
    HasDerivAt (cdfFromGaussianDeformation η) (stdNormPDF z * (1 + η' - z * η z)) z := by
  have h1 : HasDerivAt (fun x ↦ stdNormCDF x + stdNormPDF x * η x)
      (stdNormPDF z + ((-z * stdNormPDF z) * η z + stdNormPDF z * η')) z :=
    (hasDerivAt_stdNormCDF z).fun_add ((hasDerivAt_stdNormPDF z).fun_mul hη)
  have h2 : stdNormPDF z + ((-z * stdNormPDF z) * η z + stdNormPDF z * η') =
      stdNormPDF z * (1 + η' - z * η z) := by
    ring
  rw [funext (cdfFromGaussianDeformation_def η)]
  exact h1.congr_deriv h2

/-- Fundamental relation between Gaussian CDF and density deformations: for differentiable
$h$ and $\eta$ satisfying $h(z) = \Phi(z) + \phi(z)\eta(z)$, we have
$h'(z) = \phi(z)\,\mathcal{M}_z(\eta)$, $h'(z) \ge 0 \iff \mathcal{M}_z(\eta) \ge 0$, and
$\mathcal{M}_z(\eta) = h'(z) / \phi(z)$. -/
theorem gaussian_cdf_density_deformation {h η : ℝ → ℝ}
    (hh : Differentiable ℝ h) (hη : Differentiable ℝ η)
    (hrel : ∀ z, h z = cdfFromGaussianDeformation η z) (z : ℝ) :
    deriv h z = stdNormPDF z * gaussianDensityDeformation η z ∧
      (0 ≤ deriv h z ↔ 0 ≤ gaussianDensityDeformation η z) ∧
      gaussianDensityDeformation η z = deriv h z / stdNormPDF z := by
  have hφ_pos : 0 < stdNormPDF z := stdNormPDF_pos z
  have hderiv : deriv h z = stdNormPDF z * gaussianDensityDeformation η z := by
    have hd1 : HasDerivAt h (deriv h z) z := (hh z).hasDerivAt
    have hd2 : HasDerivAt h (stdNormPDF z * gaussianDensityDeformation η z) z := by
      have h0 := (hasDerivAt_cdfFromGaussianDeformation (hη z).hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hrel)
      rwa [← gaussianDensityDeformation_def η z] at h0
    exact hd1.unique hd2
  refine ⟨hderiv, ?_, ?_⟩
  · rw [hderiv]
    exact ⟨fun hz ↦ nonneg_of_mul_nonneg_right hz hφ_pos, fun hz ↦ mul_nonneg hφ_pos.le hz⟩
  · rw [hderiv, mul_div_cancel_left₀ _ hφ_pos.ne']

/-- Benchmark characterization: $h = \Phi$ on $\mathbb{R}$ if and only if
$\eta = 0$ on $\mathbb{R}$. -/
theorem eq_stdNormCDF_iff_gaussianCDFDeformation_eq_zero (h : ℝ → ℝ) :
    (∀ z, h z = stdNormCDF z) ↔ (∀ z, gaussianCDFDeformation h z = 0) := by
  refine forall_congr' fun z ↦ ?_
  rw [gaussianCDFDeformation_def, div_eq_zero_iff, sub_eq_zero,
    or_iff_left (stdNormPDF_ne_zero z)]

/-! ### Complete characterization of the Gaussian no-arbitrage inequality -/

/-- Nonnegativity of $\mathcal{M}_z(\eta)$ on $\mathbb{R}$ is equivalent to monotonicity of
$h = \Phi + \phi\,\eta$. -/
theorem gaussianDensityDeformation_nonneg_iff_monotone {η : ℝ → ℝ}
    (hη : Differentiable ℝ η) :
    (∀ z, 0 ≤ gaussianDensityDeformation η z) ↔ Monotone (cdfFromGaussianDeformation η) := by
  set h := cdfFromGaussianDeformation η
  have hh : Differentiable ℝ h :=
    fun z ↦ (hasDerivAt_cdfFromGaussianDeformation (hη z).hasDerivAt).differentiableAt
  constructor
  · intro hm
    refine monotone_of_deriv_nonneg hh fun z ↦ ?_
    exact (gaussian_cdf_density_deformation hh hη (fun _ ↦ rfl) z).2.1.mpr (hm z)
  · intro hmono z
    exact (gaussian_cdf_density_deformation hh hη (fun _ ↦ rfl) z).2.1.mp
      hmono.deriv_nonneg

/-- If $\eta$ is differentiable, $\mathcal{M}_z(\eta) \ge 0$ everywhere, and
$h = \Phi + \phi\,\eta$ satisfies the CDF boundary conditions $h(-\infty) = 0$ and
$h(+\infty) = 1$, then $u \mapsto \mathcal{M}_u(\eta)\,\phi(u)$ is Lebesgue integrable on
$\mathbb{R}$ with integral $1$. -/
theorem gaussianDensityDeformation_integrable_and_integral_eq_one {η : ℝ → ℝ}
    (hη : Differentiable ℝ η)
    (hm_nonneg : ∀ z, 0 ≤ gaussianDensityDeformation η z)
    (hbot : Filter.Tendsto (cdfFromGaussianDeformation η) Filter.atBot (nhds 0))
    (htop : Filter.Tendsto (cdfFromGaussianDeformation η) Filter.atTop (nhds 1)) :
    Integrable (fun u ↦ gaussianDensityDeformation η u * stdNormPDF u) ∧
      ∫ u, gaussianDensityDeformation η u * stdNormPDF u = 1 := by
  set h := cdfFromGaussianDeformation η
  set g : ℝ → ℝ := fun u ↦ gaussianDensityDeformation η u * stdNormPDF u
  have hd : ∀ u : ℝ, HasDerivAt h (g u) u := by
    intro u
    have h0 := hasDerivAt_cdfFromGaussianDeformation (hη u).hasDerivAt
    rwa [← gaussianDensityDeformation_def η u, mul_comm] at h0
  have hh_cont : Continuous h :=
    Differentiable.continuous fun u ↦ (hd u).differentiableAt
  have hg_nonneg : ∀ u : ℝ, 0 ≤ g u :=
    fun u ↦ mul_nonneg (hm_nonneg u) (stdNormPDF_nonneg u)
  have hint_eq : ∀ a b : ℝ, a ≤ b → ∫ u in a..b, g u = h b - h a := fun a b hab ↦
    TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hab
      hh_cont.continuousOn (fun x _ ↦ hd x) (fun x _ ↦ hg_nonneg x)
  let a : ℕ → ℝ := fun n ↦ -(n : ℝ)
  let b : ℕ → ℝ := fun n ↦ (n : ℝ)
  have ha : Tendsto a atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto b atTop atTop := tendsto_natCast_atTop_atTop
  have hab : ∀ n : ℕ, a n ≤ b n := fun n ↦ by
    dsimp [a, b]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcov : MeasureTheory.AECover volume atTop (fun n : ℕ ↦ Set.Ioc (a n) (b n)) :=
    MeasureTheory.aecover_Ioc ha hb
  have hfi : ∀ n : ℕ, IntegrableOn g (Set.Ioc (a n) (b n)) := fun n ↦
    intervalIntegral.integrableOn_deriv_of_nonneg hh_cont.continuousOn
      (fun x _ ↦ hd x) (fun x _ ↦ hg_nonneg x)
  have htend_seq : Tendsto (fun n : ℕ ↦ ∫ u in Set.Ioc (a n) (b n), g u) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ ↦ h (b n) - h (a n)) atTop (𝓝 (1 - 0)) :=
      (htop.comp hb).sub (hbot.comp ha)
    rw [sub_zero] at hlim
    refine hlim.congr fun n ↦ ?_
    rw [← intervalIntegral.integral_of_le (hab n), hint_eq (a n) (b n) (hab n)]
  have hg_int : Integrable g :=
    hcov.integrable_of_integral_bounded_of_nonneg_ae (2 : ℝ) hfi (ae_of_all _ hg_nonneg)
      (htend_seq.eventually (ge_mem_nhds (by norm_num)))
  refine ⟨hg_int, ?_⟩
  have htend_int : Tendsto (fun n : ℕ ↦ ∫ u in a n..b n, g u) atTop (𝓝 (∫ u, g u)) :=
    MeasureTheory.intervalIntegral_tendsto_integral hg_int ha hb
  have htend_sub : Tendsto (fun n : ℕ ↦ ∫ u in a n..b n, g u) atTop (𝓝 1) := by
    refine htend_seq.congr fun n ↦ ?_
    exact (intervalIntegral.integral_of_le (hab n)).symm
  exact tendsto_nhds_unique htend_int htend_sub

/-- The CDF reconstructed from a Gaussian-relative density ratio $m : \mathbb{R} \to \mathbb{R}$:
$h(z) = \int_{-\infty}^z m(u)\,\phi(u)\,du$. -/
def cdfFromDensityRatio (m : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ u in Set.Iic z, m u * stdNormPDF u

/-- Defining integral formula for `cdfFromDensityRatio`. -/
theorem cdfFromDensityRatio_def (m : ℝ → ℝ) (z : ℝ) :
    cdfFromDensityRatio m z = ∫ u in Set.Iic z, m u * stdNormPDF u := by
  rfl

/-- The Gaussian CDF deformation reconstructed from a Gaussian-relative density ratio
$m : \mathbb{R} \to \mathbb{R}$:
$\eta(z) = \phi(z)^{-1} \int_{-\infty}^z \phi(u)\,(m(u) - 1)\,du$. -/
def deformationFromDensityRatio (m : ℝ → ℝ) (z : ℝ) : ℝ :=
  (∫ u in Set.Iic z, stdNormPDF u * (m u - 1)) / stdNormPDF z

/-- Defining integral formula for `deformationFromDensityRatio`. -/
theorem deformationFromDensityRatio_def (m : ℝ → ℝ) (z : ℝ) :
    deformationFromDensityRatio m z =
      (∫ u in Set.Iic z, stdNormPDF u * (m u - 1)) / stdNormPDF z := by
  rfl

/-- Reconstruction of a valid CDF $h$ and Gaussian CDF deformation $\eta$ from a nonnegative
locally integrable density ratio $m$ satisfying $\int_{\mathbb{R}} m(u)\phi(u)\,du = 1$:
$h$ is nondecreasing and continuous with limits $0$ at $-\infty$ and $1$ at $+\infty$,
$h = \Phi + \phi\,\eta$, and $\mathcal{M}_z(\eta) = m(z)$ almost everywhere. -/
theorem cdf_and_deformation_of_densityRatio {m : ℝ → ℝ}
    (hm_loc : LocallyIntegrable m) (hm_nonneg : ∀ z, 0 ≤ m z)
    (hm_int : ∫ u, m u * stdNormPDF u = 1) :
    let h := cdfFromDensityRatio m
    let η := deformationFromDensityRatio m
    Monotone h ∧ Continuous h ∧
      Filter.Tendsto h Filter.atBot (nhds 0) ∧
      Filter.Tendsto h Filter.atTop (nhds 1) ∧
      (∀ z, h z = cdfFromGaussianDeformation η z) ∧
      (∀ᵐ z, HasDerivAt η ((m z - 1) + z * η z) z) ∧
      (∀ᵐ z, gaussianDensityDeformation η z = m z) := by
  intro h η
  set f : ℝ → ℝ := fun u ↦ m u * stdNormPDF u
  have hf_int : Integrable f := by
    by_contra hni
    rw [integral_undef hni] at hm_int
    exact zero_ne_one hm_int
  have hf_nonneg : ∀ u, 0 ≤ f u :=
    fun u ↦ mul_nonneg (hm_nonneg u) (stdNormPDF_nonneg u)
  have hmono : Monotone h := by
    intro a b hab
    dsimp only [h]
    rw [cdfFromDensityRatio_def, cdfFromDensityRatio_def]
    exact MeasureTheory.setIntegral_mono_set hf_int.integrableOn (ae_of_all _ hf_nonneg)
      (Set.Iic_subset_Iic.2 hab).eventuallySubset
  have hcont : Continuous h := by
    have heq : ∀ z : ℝ, h z = h 0 + ∫ u in (0 : ℝ)..z, f u := by
      intro z
      dsimp only [h]
      rw [cdfFromDensityRatio_def, cdfFromDensityRatio_def,
        ← intervalIntegral.integral_Iic_sub_Iic hf_int.integrableOn hf_int.integrableOn]
      ring
    rw [funext heq]
    exact continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b ↦ hf_int.intervalIntegrable) 0)
  have hbot : Filter.Tendsto h Filter.atBot (nhds 0) := by
    dsimp only [h]
    rw [funext (cdfFromDensityRatio_def m)]
    exact MeasureTheory.tendsto_integral_Iic_zero tendsto_id
  have htop : Filter.Tendsto h Filter.atTop (nhds 1) := by
    dsimp only [h]
    rw [funext (cdfFromDensityRatio_def m), ← hm_int]
    have hcov : MeasureTheory.AECover volume atTop (fun z : ℝ ↦ Set.Iic z) :=
      MeasureTheory.aecover_Iic tendsto_id
    exact hcov.integral_tendsto_of_countably_generated hf_int
  set g : ℝ → ℝ := fun u ↦ stdNormPDF u * (m u - 1)
  have hg_eq : g = fun u ↦ f u - stdNormPDF u := by
    ext u
    dsimp [g, f]
    ring
  have hg_int : Integrable g := by
    rw [hg_eq]
    exact hf_int.sub integrable_stdNormPDF
  have hrel : ∀ z, h z = cdfFromGaussianDeformation η z := by
    intro z
    dsimp only [h, η]
    rw [cdfFromGaussianDeformation_def, deformationFromDensityRatio_def,
      mul_div_cancel₀ _ (stdNormPDF_ne_zero z)]
    have hint_sub : (∫ u in Set.Iic z, stdNormPDF u * (m u - 1)) =
        (∫ u in Set.Iic z, f u) - ∫ u in Set.Iic z, stdNormPDF u := by
      have hfun : (fun u ↦ stdNormPDF u * (m u - 1)) = fun u ↦ f u - stdNormPDF u := hg_eq
      rw [hfun]
      exact integral_sub hf_int.integrableOn integrable_stdNormPDF.integrableOn
    rw [hint_sub, ← cdfFromDensityRatio_def, integral_Iic_stdNormPDF]
    ring
  have hg_loc : LocallyIntegrable g := by
    have haesm : AEStronglyMeasurable g volume :=
      continuous_stdNormPDF.aestronglyMeasurable.mul
        (hm_loc.aestronglyMeasurable.sub aestronglyMeasurable_const)
    refine (hm_loc.sub (locallyIntegrable_const 1)).mono haesm (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdNormPDF_nonneg u)]
    exact mul_le_of_le_one_left (abs_nonneg _) (stdNormPDF_le_one u)
  set G : ℝ → ℝ := fun z ↦ ∫ u in Set.Iic z, g u
  have hG_eq : ∀ z : ℝ, G z = G 0 + ∫ u in (0 : ℝ)..z, g u := by
    intro z
    dsimp [G]
    rw [← intervalIntegral.integral_Iic_sub_Iic hg_int.integrableOn hg_int.integrableOn]
    ring
  have hG_deriv : ∀ᵐ z, HasDerivAt G (g z) z := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg_loc] with z hz
    exact ((hz 0).const_add (G 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall hG_eq)
  have hη_deriv : ∀ᵐ z, HasDerivAt η ((m z - 1) + z * η z) z := by
    filter_upwards [hG_deriv] with z hz
    have hφ : stdNormPDF z ≠ 0 := stdNormPDF_ne_zero z
    have hη_eq : η = fun x ↦ G x / stdNormPDF x :=
      funext (deformationFromDensityRatio_def m)
    have hquot := hz.fun_div (hasDerivAt_stdNormPDF z) hφ
    have hG_val : G z = η z * stdNormPDF z := by
      dsimp only [η]
      rw [deformationFromDensityRatio_def, div_mul_cancel₀ _ hφ]
    have hderiv_eq : (g z * stdNormPDF z - G z * (-z * stdNormPDF z)) / stdNormPDF z ^ 2 =
        (m z - 1) + z * η z := by
      rw [hG_val]
      dsimp [g]
      field_simp [hφ]
      ring
    rw [hη_eq]
    exact hquot.congr_deriv hderiv_eq
  have hm_ae : ∀ᵐ z, gaussianDensityDeformation η z = m z := by
    filter_upwards [hη_deriv] with z hz
    rw [gaussianDensityDeformation_def, hz.deriv]
    ring
  exact ⟨hmono, hcont, hbot, htop, hrel, hη_deriv, hm_ae⟩

/-! ### Mills-ratio barriers and zero-density curves -/

/-- Digital probability bounds $0 \le h(z) \le 1$ are equivalent to the two-sided Mills-ratio
barriers $-R(-z) \le \eta(z) \le R(z)$. -/
theorem cdf_bounds_iff_millsRatio_bounds {h η : ℝ → ℝ} {z : ℝ}
    (hrel : h z = cdfFromGaussianDeformation η z) :
    (0 ≤ h z ∧ h z ≤ 1) ↔ (-millsRatio (-z) ≤ η z ∧ η z ≤ millsRatio z) := by
  have hφ : 0 < stdNormPDF z := stdNormPDF_pos z
  have hR_pos : millsRatio z = (1 - stdNormCDF z) / stdNormPDF z := by
    rw [millsRatio_eq_cdf_neg_div_pdf, stdNormCDF_neg]
  have hR_neg : -millsRatio (-z) = (-stdNormCDF z) / stdNormPDF z := by
    rw [millsRatio_eq_cdf_neg_div_pdf, neg_neg, stdNormPDF_neg, neg_div]
  rw [hrel, cdfFromGaussianDeformation_def, hR_pos, hR_neg, div_le_iff₀ hφ, le_div_iff₀ hφ]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨by linarith, by linarith⟩

/-- Representation of the zero-density curve $\eta_c(z) = (c - \Phi(z)) / \phi(z)$ as a
combination of Mills' ratios: $\eta_c(z) = c\,R(z) - (1 - c)\,R(-z)$. -/
theorem zeroDensityCurve_eq_millsRatio (c z : ℝ) :
    zeroDensityCurve c z = c * millsRatio z - (1 - c) * millsRatio (-z) := by
  have hφ : stdNormPDF z ≠ 0 := stdNormPDF_ne_zero z
  rw [zeroDensityCurve_def, millsRatio_eq_cdf_neg_div_pdf, millsRatio_eq_cdf_neg_div_pdf,
    neg_neg, stdNormPDF_neg, stdNormCDF_neg]
  field_simp [hφ]
  ring

/-- Along the zero-density curve $\eta_c$, the reconstructed CDF is identically equal to $c$. -/
@[simp, grind =]
theorem cdfFromGaussianDeformation_zeroDensityCurve (c z : ℝ) :
    cdfFromGaussianDeformation (zeroDensityCurve c) z = c := by
  rw [cdfFromGaussianDeformation_def, zeroDensityCurve_def,
    mul_div_cancel₀ _ (stdNormPDF_ne_zero z), add_sub_cancel]

private theorem hasDerivAt_zeroDensityCurve (c z : ℝ) :
    HasDerivAt (zeroDensityCurve c) (z * zeroDensityCurve c z - 1) z := by
  have hφ : stdNormPDF z ≠ 0 := stdNormPDF_ne_zero z
  have hnum : HasDerivAt (fun x ↦ c - stdNormCDF x) (-stdNormPDF z) z :=
    (hasDerivAt_stdNormCDF z).const_sub c
  have hquot := hnum.fun_div (hasDerivAt_stdNormPDF z) hφ
  have hderiv_eq :
      (-stdNormPDF z * stdNormPDF z - (c - stdNormCDF z) * (-z * stdNormPDF z)) /
        stdNormPDF z ^ 2 = z * zeroDensityCurve c z - 1 := by
    rw [zeroDensityCurve_def]
    field_simp [hφ]
    ring
  rw [funext (zeroDensityCurve_def c)]
  exact hquot.congr_deriv hderiv_eq

/-- Classification of zero-density deformations on $\mathbb{R}$: for differentiable $\eta$,
$\mathcal{M}_z(\eta) = 0$ everywhere if and only if $\eta = \eta_c$ for some constant
$c \in \mathbb{R}$. -/
theorem gaussianDensityDeformation_eq_zero_iff {η : ℝ → ℝ} (hη : Differentiable ℝ η) :
    (∀ z, gaussianDensityDeformation η z = 0) ↔ ∃ c : ℝ, ∀ z, η z = zeroDensityCurve c z := by
  constructor
  · intro hm
    set h := cdfFromGaussianDeformation η
    have hh : Differentiable ℝ h :=
      fun z ↦ (hasDerivAt_cdfFromGaussianDeformation (hη z).hasDerivAt).differentiableAt
    have hderiv_zero : ∀ z, deriv h z = 0 := fun z ↦ by
      rw [(gaussian_cdf_density_deformation hh hη (fun _ ↦ rfl) z).1, hm z, mul_zero]
    refine ⟨h 0, fun z ↦ ?_⟩
    have hconst : h z = h 0 := is_const_of_deriv_eq_zero hh hderiv_zero z 0
    exact (cdfFromGaussianDeformation_eq_iff (fun _ ↦ h 0) η z).mp hconst
  · rintro ⟨c, hc⟩ z
    have h_eq : η = zeroDensityCurve c := funext hc
    rw [h_eq, gaussianDensityDeformation_def, (hasDerivAt_zeroDensityCurve c z).deriv]
    ring

/-- Classification of zero-density deformations on any nondegenerate convex interval
$I \subseteq \mathbb{R}$: if $\eta$ has derivative $\eta'(z)$ within $I$ at every $z \in I$,
then $1 + \eta'(z) - z\,\eta(z) = 0$ on $I$ if and only if $\eta = \eta_c$ on $I$ for some
constant $c \in \mathbb{R}$. -/
theorem gaussianDensityDeformation_eq_zero_on_convex_iff {η η' : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hIne : I.Nontrivial)
    (hη : ∀ z ∈ I, HasDerivWithinAt η (η' z) I z) :
    (∀ z ∈ I, 1 + η' z - z * η z = 0) ↔ ∃ c : ℝ, ∀ z ∈ I, η z = zeroDensityCurve c z := by
  constructor
  · intro hm
    set h := cdfFromGaussianDeformation η
    have hderiv_zero : ∀ z ∈ I, HasDerivWithinAt h 0 I z := by
      intro z hz
      have h1 : HasDerivWithinAt (fun x ↦ stdNormCDF x + stdNormPDF x * η x)
          (stdNormPDF z + ((-z * stdNormPDF z) * η z + stdNormPDF z * η' z)) I z :=
        (hasDerivAt_stdNormCDF z).hasDerivWithinAt.fun_add
          ((hasDerivAt_stdNormPDF z).hasDerivWithinAt.fun_mul (hη z hz))
      have h2 : stdNormPDF z + ((-z * stdNormPDF z) * η z + stdNormPDF z * η' z) = 0 := by
        calc
          stdNormPDF z + ((-z * stdNormPDF z) * η z + stdNormPDF z * η' z) =
              stdNormPDF z * (1 + η' z - z * η z) := by ring
          _ = stdNormPDF z * 0 := by rw [hm z hz]
          _ = 0 := mul_zero _
      dsimp only [h]
      rw [funext (cdfFromGaussianDeformation_def η)]
      exact h1.congr_deriv h2
    obtain ⟨z₀, hz₀⟩ := hIne.nonempty
    refine ⟨h z₀, fun z hz ↦ ?_⟩
    have hle : ‖h z - h z₀‖ ≤ 0 * ‖z - z₀‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_zero
        (fun x _ ↦ by simp) hI hz₀ hz
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
    exact (cdfFromGaussianDeformation_eq_iff (fun _ ↦ h z₀) η z).mp hle
  · rintro ⟨c, hc⟩ z hz
    have hU : UniqueDiffOn ℝ I :=
      uniqueDiffOn_convex hI (hI.nontrivial_iff_nonempty_interior.1 hIne)
    have h1 : HasDerivWithinAt η (η' z) I z := hη z hz
    have h2 : HasDerivWithinAt η (z * zeroDensityCurve c z - 1) I z :=
      (hasDerivAt_zeroDensityCurve c z).hasDerivWithinAt.congr
        (fun y hy ↦ hc y hy) (hc z hz)
    have hderiv_eq : η' z = z * zeroDensityCurve c z - 1 :=
      (hU z hz).eq_deriv I h1 h2
    rw [hderiv_eq, hc z hz]
    ring

end Papers.arxiv_2609_14212
