module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guodong Sun, Samir M. Perlaza, Philippe
   Mary, Jean-Marie Gorce, "VLSF Decoding with Reliability Guarantees over Correlated
   Noncoherent Fading Channels", arXiv:2604.16062 (v1), https://arxiv.org/abs/2604.16062.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import «Papers».arxiv_2604_16062.FadingProcess

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Noncoherent Fading Channel Distributions and Information Density

This module formalizes the noncoherent fading channel laws, densities, and finite-blocklength
information density from Section 2 (`\label{sec:model}`) and Section 3 (`\label{sec:main_result}`)
of `arXiv:2604.16062v1`:

1. **General correlated fading channel distributions**:
   for any fading probability measure $P_{H^n}$ on $\mathbb{R}^n$ and any input probability
   measure $P_{X^n}$ on $\mathbb{R}^n$, the discrete-time real-valued channel $Y_k = H_k X_k + Z_k$
   with $Z_k \sim \mathcal{N}(0, \sigma_z^2)$ induces
   $P_{Y^n \mid X^n = x^n, H^n = h^n} = \mathcal{N}(\mathrm{diag}(x^n) h^n, \sigma_z^2 I_n)$,
   the fading-averaged conditional output density and measure
   $f_{Y^n \mid X^n}(y^n \mid x^n) = \int f_{Y^n \mid X^n, H^n}(y^n \mid x^n, h^n)\,
   \mathrm{d}P_{H^n}(h^n)$, the fading-conditional output density $f_{Y^n \mid H^n}(y^n \mid h^n)$,
   the marginal output density and measure $f_{Y^n}(y^n)$, $P_{Y^n}$ (`\label{eq:intractability}`,
   `\label{eq:denominator}`), everywhere positivity, absolute continuity
   $P_{Y^n \mid X^n = x^n} \ll P_{Y^n}$, and the finite-blocklength information density
   $\imath(x^n; y^n) = \log \frac{\mathrm{d}P_{Y^n \mid X^n = x^n}}{\mathrm{d}P_{Y^n}}(y^n)$
   (`\label{eq:def_information_density}`).
2. **Specialization to the Gauss–Markov fading channel (`\label{eq:numerator}`)**:
   when $P_{H^n} = \mathcal{N}(0, \Sigma_{H^n})$, the input-conditional output law simplifies to
   $P_{Y^n \mid X^n = x^n} = \mathcal{N}(0, \mathrm{diag}(x^n) \Sigma_{H^n} \mathrm{diag}(x^n) +
   \sigma_z^2 I_n)$ (`condOutputGivenInput_eq_conv`), and its closed-form Gaussian density agrees
   everywhere with the general integral `condOutputDensityGivenInputOf (fadingMeasure n ρ)`.

## Main declarations

* `Papers.«arxiv-2604.16062».channelOutputSample`, `Papers.«arxiv-2604.16062».diagMulVec`,
  `Papers.«arxiv-2604.16062».condOutputGivenInputFading`,
  `Papers.«arxiv-2604.16062».condOutputDensityGivenInputFading`: single-symbol and block channel
  conditioned on $(x^n, h^n)$.
* `Papers.«arxiv-2604.16062».condOutputDensityGivenInputOf`,
  `Papers.«arxiv-2604.16062».condOutputGivenInputOf`,
  `Papers.«arxiv-2604.16062».condOutputDensityGivenFading`,
  `Papers.«arxiv-2604.16062».condOutputGivenFading`,
  `Papers.«arxiv-2604.16062».marginalOutputDensityOf`,
  `Papers.«arxiv-2604.16062».marginalOutputMeasureOf`,
  `Papers.«arxiv-2604.16062».infoDensityOf`,
  `Papers.«arxiv-2604.16062».llr_condOutputGivenInputOf_marginalOutputMeasureOf_ae`:
  general-fading channel densities, marginal output law, and information density.
* `Papers.«arxiv-2604.16062».condOutputCovMatrix`, `Papers.«arxiv-2604.16062».condOutputGivenInput`,
  `Papers.«arxiv-2604.16062».condOutputGivenInput_eq_conv`,
  `Papers.«arxiv-2604.16062».condOutputDensityGivenInput`,
  `Papers.«arxiv-2604.16062».condOutputDensityGivenInputOf_fadingMeasure`,
  `Papers.«arxiv-2604.16062».marginalOutputDensity`,
  `Papers.«arxiv-2604.16062».marginalOutputMeasure`,
  `Papers.«arxiv-2604.16062».infoDensity`,
  `Papers.«arxiv-2604.16062».infoDensityOf_fadingMeasure`,
  `Papers.«arxiv-2604.16062».llr_condOutputGivenInput_marginalOutputMeasure_ae`:
  Gauss–Markov specialization and identification with the general-fading definitions.

## Source correspondence

* `\label{eq:channel}`, `\label{eq:numerator}`, `\label{eq:intractability}`,
  `\label{eq:denominator}`, and `\label{eq:def_information_density}` in
  `2_VLSF_decoder.tex`.
* General correlated fading channel formulation in
  `3_Main_Results.tex` (line 10).
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2604_16062

/-! ### 1. Channel output conditioned on input and fading realization -/

section InputFadingConditional

/-- Discrete-time real-valued fading channel equation $Y_k = H_k X_k + Z_k$ at a single time
index. -/
def channelOutputSample (h x z : ℝ) : ℝ :=
  h * x + z

/-- Definitional unfolding of `channelOutputSample`. -/
theorem channelOutputSample_def (h x z : ℝ) :
    channelOutputSample h x z = h * x + z :=
  rfl

/-- Conditional mean vector $\mathrm{diag}(x^n) h^n \in \mathbb{R}^n$ of the channel output
given input sequence $x^n$ and fading realization $h^n$. -/
def diagMulVec {n : ℕ} (x h : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (Matrix.diagonal x.ofLp).toEuclideanLin h

/-- Coordinatewise evaluation of `diagMulVec x h`. -/
@[simp, grind =]
theorem diagMulVec_apply {n : ℕ} (x h : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    diagMulVec x h i = x i * h i := by
  change (Matrix.diagonal x.ofLp).mulVec h.ofLp i = x.ofLp i * h.ofLp i
  rw [Matrix.mulVec_diagonal]

/-- Conditional distribution of the channel output sequence $Y^n$ given input sequence $x^n$ and
fading realization $h^n$:
$P_{Y^n \mid X^n = x^n, H^n = h^n} = \mathcal{N}(\mathrm{diag}(x^n) h^n, \sigma_z^2 I_n)$. -/
def condOutputGivenInputFading {n : ℕ} (σ_z : ℝ) (x h : EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian (diagMulVec x h) ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Definitional unfolding of `condOutputGivenInputFading`. -/
theorem condOutputGivenInputFading_def {n : ℕ} (σ_z : ℝ) (x h : EuclideanSpace ℝ (Fin n)) :
    condOutputGivenInputFading σ_z x h =
      multivariateGaussian (diagMulVec x h) ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  rfl

/-- `condOutputGivenInputFading` is a probability measure. -/
instance isProbabilityMeasure_condOutputGivenInputFading {n : ℕ} (σ_z : ℝ)
    (x h : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (condOutputGivenInputFading σ_z x h) := by
  rw [condOutputGivenInputFading_def]
  infer_instance

/-- Lebesgue density $f_{Y^n \mid X^n, H^n}(y^n \mid x^n, h^n)$ of
$P_{Y^n \mid X^n = x^n, H^n = h^n} = \mathcal{N}(\mathrm{diag}(x^n) h^n, \sigma_z^2 I_n)$. -/
def condOutputDensityGivenInputFading {n : ℕ} (σ_z : ℝ)
    (x h y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  multivariateGaussianPDFReal (diagMulVec x h) ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) y

/-- Definitional unfolding of `condOutputDensityGivenInputFading`. -/
theorem condOutputDensityGivenInputFading_def {n : ℕ} (σ_z : ℝ)
    (x h y : EuclideanSpace ℝ (Fin n)) :
    condOutputDensityGivenInputFading σ_z x h y =
      multivariateGaussianPDFReal (diagMulVec x h)
        ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) y :=
  rfl

/-- For $\sigma_z \ne 0$, the noise covariance matrix $\sigma_z^2 I_n$ is positive definite. -/
private lemma posDef_noiseCovMatrix (n : ℕ) {σ_z : ℝ} (hσ : σ_z ≠ 0) :
    ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)

/-- For $\sigma_z \ne 0$, $f_{Y^n \mid X^n, H^n}(y^n \mid x^n, h^n) > 0$ for all
$(x^n, h^n, y^n)$. -/
theorem condOutputDensityGivenInputFading_pos {n : ℕ} {σ_z : ℝ} (hσ : σ_z ≠ 0)
    (x h y : EuclideanSpace ℝ (Fin n)) :
    0 < condOutputDensityGivenInputFading σ_z x h y :=
  multivariateGaussianPDFReal_pos (posDef_noiseCovMatrix n hσ).det_pos _ y

/-- Joint continuity of $(x^n, h^n, y^n) \mapsto f_{Y^n \mid X^n, H^n}(y^n \mid x^n, h^n)$. -/
@[fun_prop]
theorem continuous_condOutputDensityGivenInputFading_uncurry {n : ℕ} (σ_z : ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) ↦
      condOutputDensityGivenInputFading σ_z p.1 p.2.1 p.2.2 := by
  have hdiag : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      diagMulVec p.1 p.2 := by
    have hpi : Continuous fun (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        (i : Fin n) ↦ p.1 i * p.2 i :=
      continuous_pi fun i ↦
        ((EuclideanSpace.proj i).continuous.comp continuous_fst).mul
          ((EuclideanSpace.proj i).continuous.comp continuous_snd)
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        diagMulVec p.1 p.2) =
        fun p ↦ WithLp.toLp 2 (fun i : Fin n ↦ p.1 i * p.2 i) := by
      ext p i
      exact diagMulVec_apply p.1 p.2 i
    rw [heq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp hpi
  have harg : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) ↦ (p.1, p.2.1) := by fun_prop
  have h22 : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) ↦ p.2.2 := by fun_prop
  have hdm : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) ↦ diagMulVec p.1 p.2.1 := by
    simpa only [Function.comp_def] using hdiag.comp harg
  have hsub : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) ↦ p.2.2 - diagMulVec p.1 p.2.1 :=
    h22.sub hdm
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) ↦ condOutputDensityGivenInputFading σ_z p.1 p.2.1 p.2.2) =
      fun p ↦ multivariateGaussianPDFReal 0
        ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) (p.2.2 - diagMulVec p.1 p.2.1) := by
    ext p
    have h1 := congrFun (multivariateGaussianPDFReal_def (diagMulVec p.1 p.2.1)
      ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) p.2.2
    have h2 := congrFun (multivariateGaussianPDFReal_def 0
      ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) (p.2.2 - diagMulVec p.1 p.2.1)
    rw [condOutputDensityGivenInputFading_def, h1, h2, sub_zero]
  rw [heq]
  have hpdf : Continuous (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n))
      ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
    rw [multivariateGaussianPDFReal_def]
    let A := (((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).toEuclideanLin.toContinuousLinearMap
    have hquad : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦
        ⟪v - 0, A (v - 0)⟫ :=
      (continuous_id.sub continuous_const).inner
        (A.continuous.comp (continuous_id.sub continuous_const))
    exact continuous_const.mul (Real.continuous_exp.comp (hquad.neg.div_const 2))
  exact hpdf.comp hsub

/-- Joint measurability of $(x^n, h^n, y^n) \mapsto f_{Y^n \mid X^n, H^n}(y^n \mid x^n, h^n)$. -/
@[fun_prop]
theorem measurable_condOutputDensityGivenInputFading_uncurry {n : ℕ} (σ_z : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) ↦
      condOutputDensityGivenInputFading σ_z p.1 p.2.1 p.2.2 :=
  (continuous_condOutputDensityGivenInputFading_uncurry σ_z).measurable

/-- Gaussian peak constant $(2\pi)^{-n/2} (\det(\sigma_z^2 I_n))^{-1/2}$ bounding
$f_{Y^n \mid X^n, H^n}$. -/
def noiseGaussianPeak (n : ℕ) (σ_z : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
    ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (-(1 : ℝ) / 2)

/-- Uniform Gaussian peak bound:
$f_{Y^n \mid X^n, H^n}(y^n \mid x^n, h^n) \le \mathrm{noiseGaussianPeak}(n, \sigma_z)$. -/
theorem condOutputDensityGivenInputFading_le_peak {n : ℕ} (σ_z : ℝ)
    (x h y : EuclideanSpace ℝ (Fin n)) :
    condOutputDensityGivenInputFading σ_z x h y ≤ noiseGaussianPeak n σ_z := by
  rw [condOutputDensityGivenInputFading_def]
  have hdef := congrFun (multivariateGaussianPDFReal_def (diagMulVec x h)
    ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) y
  rw [hdef, noiseGaussianPeak]
  have hdet : 0 ≤ ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (-(1 : ℝ) / 2) := by
    have hd : 0 ≤ ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_nonneg (sq_nonneg σ_z) _
    exact Real.rpow_nonneg hd _
  have hconst : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
      ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (-(1 : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) hdet
  have hpsd : (((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).PosSemidef :=
    (Matrix.PosSemidef.one.smul (sq_nonneg σ_z)).inv
  have hquad : 0 ≤ ⟪y - diagMulVec x h,
      ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin (y - diagMulVec x h)⟫ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hpsd).inner_nonneg_right (y - diagMulVec x h)
  have hexp : Real.exp
      (-⟪y - diagMulVec x h,
        ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin
          (y - diagMulVec x h)⟫ / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  exact mul_le_of_le_one_right hconst hexp

/-- Nonnegativity of $f_{Y^n \mid X^n, H^n}(y^n \mid x^n, h^n)$. -/
theorem condOutputDensityGivenInputFading_nonneg {n : ℕ} (σ_z : ℝ)
    (x h y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ condOutputDensityGivenInputFading σ_z x h y :=
  multivariateGaussianPDFReal_nonneg _ _ _

/-- For any probability measure $\mu$ on $\mathbb{R}^n$, the conditional density
$x^n \mapsto f_{Y^n \mid X^n, H^n}(y^n \mid x^n, h^n)$ is integrable with respect to $\mu$. -/
theorem integrable_condOutputDensityGivenInputFading_left {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] (σ_z : ℝ)
    (h y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ condOutputDensityGivenInputFading σ_z x h y) μ := by
  have harg : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ (x, h, y) := by fun_prop
  have hm : Measurable fun x ↦ condOutputDensityGivenInputFading σ_z x h y := by
    simpa only [Function.comp_def] using
      (measurable_condOutputDensityGivenInputFading_uncurry σ_z).comp harg
  refine Integrable.of_bound hm.aestronglyMeasurable (noiseGaussianPeak n σ_z)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (condOutputDensityGivenInputFading_nonneg σ_z x h y)]
  exact condOutputDensityGivenInputFading_le_peak σ_z x h y

/-- For any probability measure $P_{H^n}$ on $\mathbb{R}^n$, the conditional density
$h^n \mapsto f_{Y^n \mid X^n, H^n}(y^n \mid x^n, h^n)$ is integrable with respect to $P_{H^n}$. -/
theorem integrable_condOutputDensityGivenInputFading_right {n : ℕ}
    (P_Hn : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P_Hn] (σ_z : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun h ↦ condOutputDensityGivenInputFading σ_z x h y) P_Hn := by
  have harg : Measurable fun h : EuclideanSpace ℝ (Fin n) ↦ (x, h, y) := by fun_prop
  have hm : Measurable fun h ↦ condOutputDensityGivenInputFading σ_z x h y := by
    simpa only [Function.comp_def] using
      (measurable_condOutputDensityGivenInputFading_uncurry σ_z).comp harg
  refine Integrable.of_bound hm.aestronglyMeasurable (noiseGaussianPeak n σ_z)
    (Filter.Eventually.of_forall fun h ↦ ?_)
  rw [Real.norm_of_nonneg (condOutputDensityGivenInputFading_nonneg σ_z x h y)]
  exact condOutputDensityGivenInputFading_le_peak σ_z x h y

end InputFadingConditional

/-! ### 2. General correlated fading channel distributions and information density -/

section GeneralFadingChannel

/-- Conditional output density given input $x^n$ for a general correlated fading law $P_{H^n}$:
$f_{Y^n \mid X^n}(y^n \mid x^n) = \int f_{Y^n \mid X^n, H^n}(y^n \mid x^n, h^n)\,
\mathrm{d}P_{H^n}(h^n)$. -/
def condOutputDensityGivenInputOf {n : ℕ} (P_Hn : Measure (EuclideanSpace ℝ (Fin n)))
    (σ_z : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ h, condOutputDensityGivenInputFading σ_z x h y ∂P_Hn

/-- Definitional unfolding of `condOutputDensityGivenInputOf`. -/
theorem condOutputDensityGivenInputOf_def {n : ℕ} (P_Hn : Measure (EuclideanSpace ℝ (Fin n)))
    (σ_z : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    condOutputDensityGivenInputOf P_Hn σ_z x y =
      ∫ h, condOutputDensityGivenInputFading σ_z x h y ∂P_Hn :=
  rfl

/-- Nonnegativity of `condOutputDensityGivenInputOf`. -/
theorem condOutputDensityGivenInputOf_nonneg {n : ℕ} (P_Hn : Measure (EuclideanSpace ℝ (Fin n)))
    (σ_z : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ condOutputDensityGivenInputOf P_Hn σ_z x y :=
  integral_nonneg fun h ↦ condOutputDensityGivenInputFading_nonneg σ_z x h y

/-- Strict positivity of $f_{Y^n \mid X^n}(y^n \mid x^n)$ for any fading probability measure
$P_{H^n}$ and $\sigma_z \ne 0$. -/
theorem condOutputDensityGivenInputOf_pos {n : ℕ}
    (P_Hn : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P_Hn]
    {σ_z : ℝ} (hσ : σ_z ≠ 0) (x y : EuclideanSpace ℝ (Fin n)) :
    0 < condOutputDensityGivenInputOf P_Hn σ_z x y := by
  rw [condOutputDensityGivenInputOf_def,
    integral_pos_iff_support_of_nonneg (fun h ↦ condOutputDensityGivenInputFading_nonneg σ_z x h y)
      (integrable_condOutputDensityGivenInputFading_right P_Hn σ_z x y)]
  have hsupp : Function.support (fun h ↦ condOutputDensityGivenInputFading σ_z x h y) = Set.univ :=
    Set.eq_univ_of_forall fun h ↦ (condOutputDensityGivenInputFading_pos hσ x h y).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Continuity of $y^n \mapsto f_{Y^n \mid X^n}(y^n \mid x^n)$ for any fading probability measure
$P_{H^n}$. -/
@[fun_prop]
theorem continuous_condOutputDensityGivenInputOf {n : ℕ}
    (P_Hn : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P_Hn]
    (σ_z : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (condOutputDensityGivenInputOf P_Hn σ_z x) := by
  refine continuous_of_dominated
    (F := fun y h ↦ condOutputDensityGivenInputFading σ_z x h y)
    (bound := fun _ ↦ noiseGaussianPeak n σ_z) ?_ ?_ (integrable_const _) ?_
  · intro y
    have harg : Measurable fun h : EuclideanSpace ℝ (Fin n) ↦ (x, h, y) := by fun_prop
    have hm : Measurable fun h ↦ condOutputDensityGivenInputFading σ_z x h y := by
      simpa only [Function.comp_def] using
        (measurable_condOutputDensityGivenInputFading_uncurry σ_z).comp harg
    exact hm.aestronglyMeasurable
  · intro y
    refine Filter.Eventually.of_forall fun h ↦ ?_
    rw [Real.norm_of_nonneg (condOutputDensityGivenInputFading_nonneg σ_z x h y)]
    exact condOutputDensityGivenInputFading_le_peak σ_z x h y
  · refine Filter.Eventually.of_forall fun h ↦ ?_
    have harg : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ (x, h, y) := by fun_prop
    simpa only [Function.comp_def] using
      (continuous_condOutputDensityGivenInputFading_uncurry σ_z).comp harg

/-- Conditional output measure $P_{Y^n \mid X^n = x^n}$ for a general correlated fading law
$P_{H^n}$. -/
def condOutputGivenInputOf {n : ℕ} (P_Hn : Measure (EuclideanSpace ℝ (Fin n)))
    (σ_z : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity fun y ↦ ENNReal.ofReal (condOutputDensityGivenInputOf P_Hn σ_z x y)

/-- Measure identity $P_{Y^n \mid X^n = x^n}(A) = \int P_{Y^n \mid X^n = x^n, H^n = h^n}(A)\,
\mathrm{d}P_{H^n}(h^n)$ for any fading probability measure $P_{H^n}$. -/
theorem condOutputGivenInputOf_apply {n : ℕ}
    (P_Hn : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P_Hn]
    {σ_z : ℝ} (hσ : σ_z ≠ 0) (x : EuclideanSpace ℝ (Fin n))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    condOutputGivenInputOf P_Hn σ_z x A =
      ∫⁻ h, condOutputGivenInputFading σ_z x h A ∂P_Hn := by
  rw [condOutputGivenInputOf, withDensity_apply _ hA]
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (condOutputDensityGivenInputOf P_Hn σ_z x y) =
        ∫⁻ h, ENNReal.ofReal (condOutputDensityGivenInputFading σ_z x h y) ∂P_Hn := fun y ↦
    ofReal_integral_eq_lintegral_ofReal
      (integrable_condOutputDensityGivenInputFading_right P_Hn σ_z x y)
      (Filter.Eventually.of_forall fun h ↦ condOutputDensityGivenInputFading_nonneg σ_z x h y)
  simp_rw [hpt]
  have harg : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (x, p.2, p.1) := by fun_prop
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (condOutputDensityGivenInputFading σ_z x p.2 p.1) := by
    refine Measurable.ennreal_ofReal ?_
    simpa only [Function.comp_def] using
      (measurable_condOutputDensityGivenInputFading_uncurry σ_z).comp harg
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun h ↦ ?_
  rw [condOutputGivenInputFading_def,
    multivariateGaussian_eq_withDensity (posDef_noiseCovMatrix n hσ),
    multivariateGaussianPDF_def, withDensity_apply _ hA]
  rfl

/-- For $\sigma_z \ne 0$, `condOutputGivenInputOf P_Hn σ_z x` is a probability measure. -/
theorem isProbabilityMeasure_condOutputGivenInputOf {n : ℕ}
    (P_Hn : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P_Hn]
    {σ_z : ℝ} (hσ : σ_z ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (condOutputGivenInputOf P_Hn σ_z x) := by
  refine ⟨?_⟩
  rw [condOutputGivenInputOf_apply P_Hn hσ x MeasurableSet.univ]
  simp

/-- Conditional output density given fading realization $h^n$ under an input distribution
$P_{X^n}$:
$f_{Y^n \mid H^n}(y^n \mid h^n) = \int f_{Y^n \mid X^n, H^n}(y^n \mid x^n, h^n)\,
\mathrm{d}P_{X^n}(x^n)$. -/
def condOutputDensityGivenFading {n : ℕ} (P_Xn : Measure (EuclideanSpace ℝ (Fin n)))
    (σ_z : ℝ) (h y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, condOutputDensityGivenInputFading σ_z x h y ∂P_Xn

/-- Definitional unfolding of `condOutputDensityGivenFading`. -/
theorem condOutputDensityGivenFading_def {n : ℕ} (P_Xn : Measure (EuclideanSpace ℝ (Fin n)))
    (σ_z : ℝ) (h y : EuclideanSpace ℝ (Fin n)) :
    condOutputDensityGivenFading P_Xn σ_z h y =
      ∫ x, condOutputDensityGivenInputFading σ_z x h y ∂P_Xn :=
  rfl

/-- Nonnegativity of $f_{Y^n \mid H^n}(y^n \mid h^n)$. -/
theorem condOutputDensityGivenFading_nonneg {n : ℕ} (P_Xn : Measure (EuclideanSpace ℝ (Fin n)))
    (σ_z : ℝ) (h y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ condOutputDensityGivenFading P_Xn σ_z h y :=
  integral_nonneg fun _ ↦ multivariateGaussianPDFReal_nonneg _ _ _

/-- Upper bound on $f_{Y^n \mid H^n}(y^n \mid h^n)$ by the Gaussian peak constant. -/
theorem condOutputDensityGivenFading_le_peak {n : ℕ}
    (P_Xn : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P_Xn] (σ_z : ℝ)
    (h y : EuclideanSpace ℝ (Fin n)) :
    condOutputDensityGivenFading P_Xn σ_z h y ≤ noiseGaussianPeak n σ_z := by
  calc
    condOutputDensityGivenFading P_Xn σ_z h y
        ≤ ∫ _, noiseGaussianPeak n σ_z ∂P_Xn := by
          refine integral_mono (integrable_condOutputDensityGivenInputFading_left P_Xn σ_z h y)
            (integrable_const _) fun x ↦ condOutputDensityGivenInputFading_le_peak σ_z x h y
    _ = noiseGaussianPeak n σ_z := by simp

/-- For $\sigma_z \ne 0$ and any probability measure $P_{X^n}$, the conditional output density
$f_{Y^n \mid H^n}(y^n \mid h^n)$ is strictly positive for all $(h^n, y^n) \in
\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem condOutputDensityGivenFading_pos {n : ℕ}
    (P_Xn : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P_Xn] {σ_z : ℝ}
    (hσ : σ_z ≠ 0) (h y : EuclideanSpace ℝ (Fin n)) :
    0 < condOutputDensityGivenFading P_Xn σ_z h y := by
  rw [condOutputDensityGivenFading_def]
  have hpos : 0 < ∫ x, condOutputDensityGivenInputFading σ_z x h y ∂P_Xn ↔
      (0 : ℝ≥0∞) < P_Xn (Function.support fun x ↦ condOutputDensityGivenInputFading σ_z x h y) :=
    integral_pos_iff_support_of_nonneg (fun _ ↦ multivariateGaussianPDFReal_nonneg _ _ _)
      (integrable_condOutputDensityGivenInputFading_left P_Xn σ_z h y)
  rw [hpos]
  have hsupp : Function.support (fun x ↦ condOutputDensityGivenInputFading σ_z x h y) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (condOutputDensityGivenInputFading_pos hσ x h y).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Joint measurability of $(h^n, y^n) \mapsto f_{Y^n \mid H^n}(y^n \mid h^n)$. -/
@[fun_prop]
theorem measurable_condOutputDensityGivenFading_uncurry {n : ℕ}
    (P_Xn : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P_Xn] (σ_z : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      condOutputDensityGivenFading P_Xn σ_z p.1 p.2 := by
  have harg : Measurable fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      EuclideanSpace ℝ (Fin n) ↦ (q.2, q.1.1, q.1.2) := by fun_prop
  have hm : StronglyMeasurable fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      EuclideanSpace ℝ (Fin n) ↦ condOutputDensityGivenInputFading σ_z q.2 q.1.1 q.1.2 := by
    refine Measurable.stronglyMeasurable ?_
    simpa only [Function.comp_def] using
      (measurable_condOutputDensityGivenInputFading_uncurry σ_z).comp harg
  exact (hm.integral_prod_right' (ν := P_Xn)).measurable

/-- For any probability measure $Q_H$ on $\mathbb{R}^n$, the conditional density
$h^n \mapsto f_{Y^n \mid H^n}(y^n \mid h^n)$ is integrable with respect to $Q_H$. -/
theorem integrable_condOutputDensityGivenFading {n : ℕ}
    (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure Q_H]
    (σ_z : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun h ↦ condOutputDensityGivenFading P_Xn σ_z h y) Q_H := by
  have hm : Measurable fun h ↦ condOutputDensityGivenFading P_Xn σ_z h y :=
    (measurable_condOutputDensityGivenFading_uncurry P_Xn σ_z).comp
      (continuous_id.prodMk continuous_const).measurable
  refine Integrable.of_bound hm.aestronglyMeasurable (noiseGaussianPeak n σ_z)
    (Filter.Eventually.of_forall fun h ↦ ?_)
  rw [Real.norm_of_nonneg (condOutputDensityGivenFading_nonneg P_Xn σ_z h y)]
  exact condOutputDensityGivenFading_le_peak P_Xn σ_z h y

/-- Conditional output probability measure given fading realization $h^n$:
$P_{Y^n \mid H^n = h^n}(A) = \int_A f_{Y^n \mid H^n}(y^n \mid h^n)\,\mathrm{d}y^n$. -/
def condOutputGivenFading {n : ℕ} (P_Xn : Measure (EuclideanSpace ℝ (Fin n))) (σ_z : ℝ)
    (h : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity fun y ↦ ENNReal.ofReal (condOutputDensityGivenFading P_Xn σ_z h y)

/-- Marginal output density $f_{Y^n}(y^n) = \int f_{Y^n \mid H^n}(y^n \mid h^n)\,
\mathrm{d}P_{H^n}(h^n)$ for a general correlated fading law $P_{H^n}$. -/
def marginalOutputDensityOf {n : ℕ} (P_Xn P_Hn : Measure (EuclideanSpace ℝ (Fin n))) (σ_z : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ h, condOutputDensityGivenFading P_Xn σ_z h y ∂P_Hn

/-- Definitional unfolding of `marginalOutputDensityOf`. -/
theorem marginalOutputDensityOf_def {n : ℕ} (P_Xn P_Hn : Measure (EuclideanSpace ℝ (Fin n)))
    (σ_z : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    marginalOutputDensityOf P_Xn P_Hn σ_z y =
      ∫ h, condOutputDensityGivenFading P_Xn σ_z h y ∂P_Hn :=
  rfl

/-- Nonnegativity of `marginalOutputDensityOf`. -/
theorem marginalOutputDensityOf_nonneg {n : ℕ} (P_Xn P_Hn : Measure (EuclideanSpace ℝ (Fin n)))
    (σ_z : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ marginalOutputDensityOf P_Xn P_Hn σ_z y :=
  integral_nonneg fun h ↦ condOutputDensityGivenFading_nonneg P_Xn σ_z h y

/-- Strict positivity of `marginalOutputDensityOf` for $\sigma_z \ne 0$. -/
theorem marginalOutputDensityOf_pos {n : ℕ}
    (P_Xn P_Hn : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure P_Hn]
    {σ_z : ℝ} (hσ : σ_z ≠ 0) (y : EuclideanSpace ℝ (Fin n)) :
    0 < marginalOutputDensityOf P_Xn P_Hn σ_z y := by
  rw [marginalOutputDensityOf_def,
    integral_pos_iff_support_of_nonneg (fun h ↦ condOutputDensityGivenFading_nonneg P_Xn σ_z h y)
      (integrable_condOutputDensityGivenFading P_Xn P_Hn σ_z y)]
  have hsupp : Function.support (fun h ↦ condOutputDensityGivenFading P_Xn σ_z h y) = Set.univ :=
    Set.eq_univ_of_forall fun h ↦ (condOutputDensityGivenFading_pos P_Xn hσ h y).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Measurability of $y^n \mapsto f_{Y^n}(y^n)$ for a general correlated fading law $P_{H^n}$. -/
@[fun_prop]
theorem measurable_marginalOutputDensityOf {n : ℕ}
    (P_Xn P_Hn : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure P_Hn] (σ_z : ℝ) :
    Measurable (marginalOutputDensityOf P_Xn P_Hn σ_z) := by
  have hm : StronglyMeasurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      condOutputDensityGivenFading P_Xn σ_z p.2 p.1 :=
    (measurable_condOutputDensityGivenFading_uncurry P_Xn σ_z).comp
      (continuous_snd.prodMk continuous_fst).measurable |>.stronglyMeasurable
  exact (hm.integral_prod_right' (ν := P_Hn)).measurable

/-- Marginal output measure $P_{Y^n}$ on $\mathbb{R}^n$ for a general fading law $P_{H^n}$. -/
def marginalOutputMeasureOf {n : ℕ} (P_Xn P_Hn : Measure (EuclideanSpace ℝ (Fin n))) (σ_z : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity fun y ↦ ENNReal.ofReal (marginalOutputDensityOf P_Xn P_Hn σ_z y)

/-- Marginal output distribution identity (`\label{eq:intractability}`, `\label{eq:denominator}`)
for a general correlated fading law $P_{H^n}$. -/
theorem marginalOutputMeasureOf_apply {n : ℕ}
    (P_Xn P_Hn : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure P_Hn]
    {σ_z : ℝ} (hσ : σ_z ≠ 0) {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    marginalOutputMeasureOf P_Xn P_Hn σ_z A =
      ∫⁻ h, condOutputGivenFading P_Xn σ_z h A ∂P_Hn ∧
    marginalOutputMeasureOf P_Xn P_Hn σ_z A =
      ∫⁻ h, ∫⁻ x, condOutputGivenInputFading σ_z x h A ∂P_Xn ∂P_Hn := by
  have hm1 : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (condOutputDensityGivenFading P_Xn σ_z p.2 p.1) :=
    ((measurable_condOutputDensityGivenFading_uncurry P_Xn σ_z).comp
      (continuous_snd.prodMk continuous_fst).measurable).ennreal_ofReal
  have h1 : marginalOutputMeasureOf P_Xn P_Hn σ_z A =
      ∫⁻ h, condOutputGivenFading P_Xn σ_z h A ∂P_Hn := by
    rw [marginalOutputMeasureOf, withDensity_apply _ hA]
    have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (marginalOutputDensityOf P_Xn P_Hn σ_z y) =
          ∫⁻ h, ENNReal.ofReal (condOutputDensityGivenFading P_Xn σ_z h y) ∂P_Hn := fun y ↦
      ofReal_integral_eq_lintegral_ofReal
        (integrable_condOutputDensityGivenFading P_Xn P_Hn σ_z y)
        (Filter.Eventually.of_forall fun h ↦ condOutputDensityGivenFading_nonneg P_Xn σ_z h y)
    simp_rw [hpt]
    rw [lintegral_lintegral_swap hm1.aemeasurable]
    refine lintegral_congr fun h ↦ ?_
    rw [condOutputGivenFading, withDensity_apply _ hA]
  refine ⟨h1, h1.trans ?_⟩
  refine lintegral_congr fun h ↦ ?_
  rw [condOutputGivenFading, withDensity_apply _ hA]
  have harg2 : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (p.2, h, p.1) := by fun_prop
  have hm2 : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (condOutputDensityGivenInputFading σ_z p.2 h p.1) := by
    refine Measurable.ennreal_ofReal ?_
    simpa only [Function.comp_def] using
      (measurable_condOutputDensityGivenInputFading_uncurry σ_z).comp harg2
  have hpt2 : ∀ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (condOutputDensityGivenFading P_Xn σ_z h y) =
        ∫⁻ x, ENNReal.ofReal (condOutputDensityGivenInputFading σ_z x h y) ∂P_Xn := fun y ↦
    ofReal_integral_eq_lintegral_ofReal
      (integrable_condOutputDensityGivenInputFading_left P_Xn σ_z h y)
      (Filter.Eventually.of_forall fun _ ↦ multivariateGaussianPDFReal_nonneg _ _ _)
  simp_rw [hpt2]
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [condOutputGivenInputFading_def,
    multivariateGaussian_eq_withDensity (posDef_noiseCovMatrix n hσ),
    multivariateGaussianPDF_def, withDensity_apply _ hA]
  rfl

/-- For $\sigma_z \ne 0$, `marginalOutputMeasureOf P_Xn P_Hn σ_z` is a probability measure. -/
theorem isProbabilityMeasure_marginalOutputMeasureOf {n : ℕ}
    (P_Xn P_Hn : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure P_Hn] {σ_z : ℝ} (hσ : σ_z ≠ 0) :
    IsProbabilityMeasure (marginalOutputMeasureOf P_Xn P_Hn σ_z) := by
  refine ⟨?_⟩
  rw [(marginalOutputMeasureOf_apply P_Xn P_Hn hσ MeasurableSet.univ).2]
  simp

/-- General-fading finite-blocklength information density
$\imath(x^n; y^n) = \log \frac{f_{Y^n \mid X^n}(y^n \mid x^n)}{f_{Y^n}(y^n)}$. -/
def infoDensityOf {n : ℕ} (P_Xn P_Hn : Measure (EuclideanSpace ℝ (Fin n))) (σ_z : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (condOutputDensityGivenInputOf P_Hn σ_z x y / marginalOutputDensityOf P_Xn P_Hn σ_z y)

/-- Definitional unfolding of `infoDensityOf`. -/
theorem infoDensityOf_def {n : ℕ} (P_Xn P_Hn : Measure (EuclideanSpace ℝ (Fin n))) (σ_z : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    infoDensityOf P_Xn P_Hn σ_z x y =
      Real.log
        (condOutputDensityGivenInputOf P_Hn σ_z x y / marginalOutputDensityOf P_Xn P_Hn σ_z y) :=
  rfl

/-- Log-density difference expansion of `infoDensityOf` for any fading probability measure
$P_{H^n}$ and $\sigma_z \ne 0$. -/
theorem infoDensityOf_eq_sub_log {n : ℕ}
    (P_Xn P_Hn : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure P_Hn]
    {σ_z : ℝ} (hσ : σ_z ≠ 0) (x y : EuclideanSpace ℝ (Fin n)) :
    infoDensityOf P_Xn P_Hn σ_z x y =
      Real.log (condOutputDensityGivenInputOf P_Hn σ_z x y) -
        Real.log (marginalOutputDensityOf P_Xn P_Hn σ_z y) := by
  rw [infoDensityOf_def,
    Real.log_div (condOutputDensityGivenInputOf_pos P_Hn hσ x y).ne'
      (marginalOutputDensityOf_pos P_Xn P_Hn hσ y).ne']

/-- Radon–Nikodym log-likelihood ratio identification for a general correlated fading law
$P_{H^n}$ and $\sigma_z \ne 0$. -/
theorem llr_condOutputGivenInputOf_marginalOutputMeasureOf_ae {n : ℕ}
    (P_Xn P_Hn : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure P_Hn]
    {σ_z : ℝ} (hσ : σ_z ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.llr (condOutputGivenInputOf P_Hn σ_z x)
        (marginalOutputMeasureOf P_Xn P_Hn σ_z)
      =ᵐ[volume] infoDensityOf P_Xn P_Hn σ_z x := by
  have : IsProbabilityMeasure (condOutputGivenInputOf P_Hn σ_z x) :=
    isProbabilityMeasure_condOutputGivenInputOf P_Hn hσ x
  have : IsProbabilityMeasure (marginalOutputMeasureOf P_Xn P_Hn σ_z) :=
    isProbabilityMeasure_marginalOutputMeasureOf P_Xn P_Hn hσ
  have hac_num : condOutputGivenInputOf P_Hn σ_z x ≪ volume := withDensity_absolutelyContinuous _ _
  have hac_den : marginalOutputMeasureOf P_Xn P_Hn σ_z ≪ volume :=
    withDensity_absolutelyContinuous _ _
  have hac_vol : (volume : Measure (EuclideanSpace ℝ (Fin n))) ≪
      marginalOutputMeasureOf P_Xn P_Hn σ_z :=
    absolutelyContinuous_withDensity_ofReal
      (measurable_marginalOutputDensityOf P_Xn P_Hn σ_z).aemeasurable
      (Filter.Eventually.of_forall (marginalOutputDensityOf_pos P_Xn P_Hn hσ))
  have hdiv : (condOutputGivenInputOf P_Hn σ_z x).rnDeriv
        (marginalOutputMeasureOf P_Xn P_Hn σ_z)
      =ᵐ[volume] fun y ↦ (condOutputGivenInputOf P_Hn σ_z x).rnDeriv volume y /
        (marginalOutputMeasureOf P_Xn P_Hn σ_z).rnDeriv volume y :=
    hac_vol.ae_le (Measure.rnDeriv_eq_div hac_num hac_den)
  have hrn_num : (condOutputGivenInputOf P_Hn σ_z x).rnDeriv volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (condOutputDensityGivenInputOf P_Hn σ_z x y) :=
    Measure.rnDeriv_withDensity volume
      (continuous_condOutputDensityGivenInputOf P_Hn σ_z x).measurable.ennreal_ofReal
  have hrn_den : (marginalOutputMeasureOf P_Xn P_Hn σ_z).rnDeriv volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (marginalOutputDensityOf P_Xn P_Hn σ_z y) :=
    Measure.rnDeriv_withDensity volume
      (measurable_marginalOutputDensityOf P_Xn P_Hn σ_z).ennreal_ofReal
  filter_upwards [hdiv, hrn_num, hrn_den] with y hy h₁ h₂
  have hp₁ := condOutputDensityGivenInputOf_pos P_Hn hσ x y
  have hp₂ := marginalOutputDensityOf_pos P_Xn P_Hn hσ y
  rw [MeasureTheory.llr_def]
  dsimp only
  rw [hy, h₁, h₂, ENNReal.toReal_div,
    ENNReal.toReal_ofReal hp₁.le, ENNReal.toReal_ofReal hp₂.le, infoDensityOf_def]

end GeneralFadingChannel

/-! ### 3. Specialization to the Gauss–Markov fading channel -/

section GaussMarkovChannel

/-- Covariance matrix $\mathrm{diag}(x^n) \Sigma_{H^n} \mathrm{diag}(x^n) + \sigma_z^2 I_n$ of the
conditional output distribution $P_{Y^n \mid X^n = x^n}$. -/
def condOutputCovMatrix {n : ℕ} (ρ σ_z : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal x.ofLp * fadingCovMatrix n ρ * Matrix.diagonal x.ofLp +
    (σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional unfolding of `condOutputCovMatrix`. -/
theorem condOutputCovMatrix_def {n : ℕ} (ρ σ_z : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    condOutputCovMatrix ρ σ_z x =
      Matrix.diagonal x.ofLp * fadingCovMatrix n ρ * Matrix.diagonal x.ofLp +
        (σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  rfl

/-- For $\rho \in [0, 1]$ and $\sigma_z \ne 0$, the conditional output covariance matrix
$\mathrm{diag}(x^n) \Sigma_{H^n} \mathrm{diag}(x^n) + \sigma_z^2 I_n$ is positive definite for
every input vector $x^n \in \mathbb{R}^n$. -/
theorem posDef_condOutputCovMatrix {n : ℕ} {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hσ : σ_z ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    (condOutputCovMatrix ρ σ_z x).PosDef := by
  have hH := posSemidef_fadingCovMatrix n hρ₀ hρ₁
  have hsig :
      (Matrix.diagonal x.ofLp * fadingCovMatrix n ρ * Matrix.diagonal x.ofLp).PosSemidef := by
    have hT : (Matrix.diagonal x.ofLp)ᴴ = Matrix.diagonal x.ofLp := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
    simpa only [hT] using hH.mul_mul_conjTranspose_same (Matrix.diagonal x.ofLp)
  exact Matrix.PosDef.posSemidef_add hsig (posDef_noiseCovMatrix n hσ)

/-- Conditional output distribution given the input sequence $x^n$:
$P_{Y^n \mid X^n = x^n} = \mathcal{N}(0, \mathrm{diag}(x^n) \Sigma_{H^n} \mathrm{diag}(x^n) +
\sigma_z^2 I_n)$. -/
def condOutputGivenInput {n : ℕ} (ρ σ_z : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (condOutputCovMatrix ρ σ_z x)

/-- Definitional unfolding of `condOutputGivenInput`. -/
theorem condOutputGivenInput_def {n : ℕ} (ρ σ_z : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    condOutputGivenInput ρ σ_z x = multivariateGaussian 0 (condOutputCovMatrix ρ σ_z x) :=
  rfl

/-- `condOutputGivenInput` is a probability measure. -/
instance isProbabilityMeasure_condOutputGivenInput {n : ℕ} (ρ σ_z : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (condOutputGivenInput ρ σ_z x) := by
  rw [condOutputGivenInput_def]
  infer_instance

/-- **Gaussian marginalization identity for $P_{Y^n \mid X^n = x^n}$**:
averaging the signal $\mathrm{diag}(x^n) H^n$ over $H^n \sim P_{H^n} = \mathcal{N}(0, \Sigma_{H^n})$
and convolving with independent additive Gaussian noise $\mathcal{N}(0, \sigma_z^2 I_n)$ yields
$P_{Y^n \mid X^n = x^n} = \mathcal{N}(0, \mathrm{diag}(x^n) \Sigma_{H^n} \mathrm{diag}(x^n) +
\sigma_z^2 I_n)$. -/
theorem condOutputGivenInput_eq_conv {n : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (σ_z : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ((fadingMeasure n ρ).map (fun h ↦ diagMulVec x h)) ∗
        multivariateGaussian 0 ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      condOutputGivenInput ρ σ_z x := by
  have hH := posSemidef_fadingCovMatrix n hρ₀ hρ₁
  have hmap : (fadingMeasure n ρ).map (fun h ↦ diagMulVec x h) =
      multivariateGaussian 0
        (Matrix.diagonal x.ofLp * fadingCovMatrix n ρ * Matrix.diagonal x.ofLp) := by
    have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) hH
      (Matrix.diagonal x.ofLp) 0
    simpa [fadingMeasure, diagMulVec, Matrix.diagonal_transpose] using haff
  have hsig :
      (Matrix.diagonal x.ofLp * fadingCovMatrix n ρ * Matrix.diagonal x.ofLp).PosSemidef := by
    have hT : (Matrix.diagonal x.ofLp)ᴴ = Matrix.diagonal x.ofLp := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
    simpa only [hT] using hH.mul_mul_conjTranspose_same (Matrix.diagonal x.ofLp)
  have hnoise : ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ_z)
  rw [hmap, multivariateGaussian_conv_multivariateGaussian 0 0 hsig hnoise, zero_add]
  rfl

/-- Under Gauss–Markov fading, the general integral conditional law `condOutputGivenInputOf` equals
the closed-form Gaussian law `condOutputGivenInput`. -/
theorem condOutputGivenInputOf_fadingMeasure {n : ℕ} {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hσ : σ_z ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    condOutputGivenInputOf (fadingMeasure n ρ) σ_z x = condOutputGivenInput ρ σ_z x := by
  ext A hA
  rw [condOutputGivenInputOf_apply (fadingMeasure n ρ) hσ x hA,
    ← condOutputGivenInput_eq_conv hρ₀ hρ₁ σ_z x, Measure.conv]
  let ν := multivariateGaussian 0 ((σ_z ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
  have : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hm_diag : Measurable fun h : EuclideanSpace ℝ (Fin n) ↦ diagMulVec x h :=
    ContinuousLinearMap.measurable (Matrix.diagonal x.ofLp).toEuclideanLin.toContinuousLinearMap
  have hadd : Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      q.1 + q.2 := (continuous_fst.add continuous_snd).measurable
  have hprod_diag : ((fadingMeasure n ρ).map (fun h ↦ diagMulVec x h)).prod ν =
      ((fadingMeasure n ρ).prod ν).map (Prod.map (fun h ↦ diagMulVec x h) id) := by
    rw [← Measure.map_prod_map _ _ hm_diag measurable_id, Measure.map_id]
  rw [hprod_diag, Measure.map_map hadd (hm_diag.prodMap measurable_id),
    Measure.map_apply (hadd.comp (hm_diag.prodMap measurable_id)) hA,
    Measure.prod_apply ((hadd.comp (hm_diag.prodMap measurable_id)) hA)]
  refine lintegral_congr fun h ↦ ?_
  have hshift : Prod.mk h ⁻¹'
      (((fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ q.1 + q.2) ∘
        Prod.map (fun h ↦ diagMulVec x h) id) ⁻¹' A) =
      (fun z : EuclideanSpace ℝ (Fin n) ↦ diagMulVec x h + (1 : ℝ) • z) ⁻¹' A := by
    ext z; simp
  have hshift_eq : ν.map
      (fun z : EuclideanSpace ℝ (Fin n) ↦ diagMulVec x h + (1 : ℝ) • z) =
      condOutputGivenInputFading σ_z x h := by
    dsimp [ν]
    rw [map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (Matrix.PosSemidef.one.smul (sq_nonneg σ_z)) (diagMulVec x h) 1]
    simp [condOutputGivenInputFading_def]
  have hm_shift : Measurable fun z : EuclideanSpace ℝ (Fin n) ↦
      diagMulVec x h + (1 : ℝ) • z := by
    have : (fun z : EuclideanSpace ℝ (Fin n) ↦ diagMulVec x h + (1 : ℝ) • z) =
        fun z : EuclideanSpace ℝ (Fin n) ↦ diagMulVec x h + z := by ext z; simp
    rw [this]; exact measurable_const_add (diagMulVec x h)
  rw [hshift, ← Measure.map_apply hm_shift hA, hshift_eq]

/-- Lebesgue density $f_{Y^n \mid X^n}(y^n \mid x^n)$ of $P_{Y^n \mid X^n = x^n}$. -/
def condOutputDensityGivenInput {n : ℕ} (ρ σ_z : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  multivariateGaussianPDFReal 0 (condOutputCovMatrix ρ σ_z x) y

/-- Definitional unfolding of `condOutputDensityGivenInput`. -/
theorem condOutputDensityGivenInput_def {n : ℕ} (ρ σ_z : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    condOutputDensityGivenInput ρ σ_z x y =
      multivariateGaussianPDFReal 0 (condOutputCovMatrix ρ σ_z x) y :=
  rfl

/-- For $\rho \in [0, 1]$ and $\sigma_z \ne 0$, the conditional output density
$f_{Y^n \mid X^n}(y^n \mid x^n)$ is strictly positive for all $(x^n, y^n) \in
\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem condOutputDensityGivenInput_pos {n : ℕ} {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hσ : σ_z ≠ 0) (x y : EuclideanSpace ℝ (Fin n)) :
    0 < condOutputDensityGivenInput ρ σ_z x y :=
  multivariateGaussianPDFReal_pos (posDef_condOutputCovMatrix hρ₀ hρ₁ hσ x).det_pos 0 y

/-- For $\rho \in [0, 1]$ and $\sigma_z \ne 0$, $P_{Y^n \mid X^n = x^n}$ equals Lebesgue measure
weighted by $f_{Y^n \mid X^n}(\cdot \mid x^n)$. -/
theorem condOutputGivenInput_eq_withDensity {n : ℕ} {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hσ : σ_z ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    condOutputGivenInput ρ σ_z x =
      volume.withDensity (fun y ↦ ENNReal.ofReal (condOutputDensityGivenInput ρ σ_z x y)) := by
  rw [condOutputGivenInput_def,
    multivariateGaussian_eq_withDensity (posDef_condOutputCovMatrix hρ₀ hρ₁ hσ x) 0,
    multivariateGaussianPDF_def]
  rfl

/-- Continuity of $y^n \mapsto f_{Y^n \mid X^n}(y^n \mid x^n)$. -/
@[fun_prop]
theorem continuous_condOutputDensityGivenInput {n : ℕ} (ρ σ_z : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (condOutputDensityGivenInput ρ σ_z x) := by
  have heq : condOutputDensityGivenInput ρ σ_z x =
      multivariateGaussianPDFReal 0 (condOutputCovMatrix ρ σ_z x) := rfl
  rw [heq, multivariateGaussianPDFReal_def]
  let A := (condOutputCovMatrix ρ σ_z x)⁻¹.toEuclideanLin.toContinuousLinearMap
  have hquad : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪v - 0, A (v - 0)⟫ :=
    (continuous_id.sub continuous_const).inner
      (A.continuous.comp (continuous_id.sub continuous_const))
  exact continuous_const.mul (Real.continuous_exp.comp (hquad.neg.div_const 2))

/-- **Everywhere density agreement between general fading and Gauss–Markov fading**:
for $\rho \in [0, 1]$ and $\sigma_z \ne 0$,
`condOutputDensityGivenInputOf (fadingMeasure n ρ) σ_z x y = condOutputDensityGivenInput ρ σ_z x y`
for every $(x^n, y^n) \in \mathbb{R}^n \times \mathbb{R}^n$. -/
theorem condOutputDensityGivenInputOf_fadingMeasure {n : ℕ} {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0) (x y : EuclideanSpace ℝ (Fin n)) :
    condOutputDensityGivenInputOf (fadingMeasure n ρ) σ_z x y =
      condOutputDensityGivenInput ρ σ_z x y := by
  have hmeas : condOutputGivenInputOf (fadingMeasure n ρ) σ_z x = condOutputGivenInput ρ σ_z x :=
    condOutputGivenInputOf_fadingMeasure hρ₀ hρ₁ hσ x
  have hrn1 : (condOutputGivenInputOf (fadingMeasure n ρ) σ_z x).rnDeriv volume =ᵐ[volume]
      fun v ↦ ENNReal.ofReal (condOutputDensityGivenInputOf (fadingMeasure n ρ) σ_z x v) :=
    Measure.rnDeriv_withDensity volume
      (continuous_condOutputDensityGivenInputOf (fadingMeasure n ρ) σ_z x).measurable.ennreal_ofReal
  have hrn2 : (condOutputGivenInput ρ σ_z x).rnDeriv volume =ᵐ[volume]
      fun v ↦ ENNReal.ofReal (condOutputDensityGivenInput ρ σ_z x v) := by
    rw [condOutputGivenInput_eq_withDensity hρ₀ hρ₁ hσ x]
    exact Measure.rnDeriv_withDensity volume
      (continuous_condOutputDensityGivenInput ρ σ_z x).measurable.ennreal_ofReal
  rw [hmeas] at hrn1
  have hae : condOutputDensityGivenInputOf (fadingMeasure n ρ) σ_z x =ᵐ[volume]
      condOutputDensityGivenInput ρ σ_z x := by
    filter_upwards [hrn1, hrn2] with v hv1 hv2
    have hof : ENNReal.ofReal (condOutputDensityGivenInputOf (fadingMeasure n ρ) σ_z x v) =
        ENNReal.ofReal (condOutputDensityGivenInput ρ σ_z x v) := hv1.symm.trans hv2
    have htr := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal (condOutputDensityGivenInputOf_nonneg _ _ _ _),
      ENNReal.toReal_ofReal (condOutputDensityGivenInput_pos hρ₀ hρ₁ hσ x v).le] at htr
  exact congrFun ((continuous_condOutputDensityGivenInputOf (fadingMeasure n ρ) σ_z x).ae_eq_iff_eq
    volume (continuous_condOutputDensityGivenInput ρ σ_z x) |>.mp hae) y

/-- Marginal output density $f_{Y^n}(y^n) = \int f_{Y^n \mid H^n}(y^n \mid h^n)\,
\mathrm{d}P_{H^n}(h^n)$ under Gauss–Markov fading. -/
def marginalOutputDensity {n : ℕ} (P_Xn : Measure (EuclideanSpace ℝ (Fin n))) (ρ σ_z : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  marginalOutputDensityOf P_Xn (fadingMeasure n ρ) σ_z y

/-- Definitional unfolding of `marginalOutputDensity`. -/
theorem marginalOutputDensity_def {n : ℕ} (P_Xn : Measure (EuclideanSpace ℝ (Fin n)))
    (ρ σ_z : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    marginalOutputDensity P_Xn ρ σ_z y =
      ∫ h, condOutputDensityGivenFading P_Xn σ_z h y ∂(fadingMeasure n ρ) :=
  rfl

/-- Nonnegativity of $f_{Y^n}(y^n)$. -/
theorem marginalOutputDensity_nonneg {n : ℕ} (P_Xn : Measure (EuclideanSpace ℝ (Fin n)))
    (ρ σ_z : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ marginalOutputDensity P_Xn ρ σ_z y :=
  marginalOutputDensityOf_nonneg P_Xn (fadingMeasure n ρ) σ_z y

/-- For $\sigma_z \ne 0$, the marginal output density $f_{Y^n}(y^n)$ is strictly positive for
every $y^n \in \mathbb{R}^n$. -/
theorem marginalOutputDensity_pos {n : ℕ} (P_Xn : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] (ρ : ℝ) {σ_z : ℝ} (hσ : σ_z ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    0 < marginalOutputDensity P_Xn ρ σ_z y :=
  marginalOutputDensityOf_pos P_Xn (fadingMeasure n ρ) hσ y

/-- Measurability of $y^n \mapsto f_{Y^n}(y^n)$. -/
@[fun_prop]
theorem measurable_marginalOutputDensity {n : ℕ} (P_Xn : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] (ρ σ_z : ℝ) :
    Measurable (marginalOutputDensity P_Xn ρ σ_z) :=
  measurable_marginalOutputDensityOf P_Xn (fadingMeasure n ρ) σ_z

/-- **Double-integral representation of the marginal output density**:
$f_{Y^n}(y^n) = \iint f_{Y^n \mid X^n, H^n}(y^n \mid x^n, h^n)\,
\mathrm{d}P_{X^n}(x^n)\,\mathrm{d}P_{H^n}(h^n) = \int f_{Y^n \mid H^n}(y^n \mid h^n)\,
\mathrm{d}P_{H^n}(h^n)$. -/
theorem marginalOutputDensity_eq_double_integral {n : ℕ}
    (P_Xn : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P_Xn]
    (ρ σ_z : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    marginalOutputDensity P_Xn ρ σ_z y =
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        condOutputDensityGivenInputFading σ_z p.1 p.2 y
        ∂(P_Xn.prod (fadingMeasure n ρ)) := by
  have harg : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (p.1, p.2, y) := by fun_prop
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      condOutputDensityGivenInputFading σ_z p.1 p.2 y := by
    simpa only [Function.comp_def] using
      (measurable_condOutputDensityGivenInputFading_uncurry σ_z).comp harg
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      condOutputDensityGivenInputFading σ_z p.1 p.2 y) (P_Xn.prod (fadingMeasure n ρ)) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (noiseGaussianPeak n σ_z)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (condOutputDensityGivenInputFading_nonneg σ_z p.1 p.2 y)]
    exact condOutputDensityGivenInputFading_le_peak σ_z p.1 p.2 y
  rw [integral_prod_symm _ hint]
  rfl

/-- Marginal output measure $P_{Y^n}$ on $\mathbb{R}^n$, defined as Lebesgue measure weighted by
$f_{Y^n}$. -/
def marginalOutputMeasure {n : ℕ} (P_Xn : Measure (EuclideanSpace ℝ (Fin n))) (ρ σ_z : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  marginalOutputMeasureOf P_Xn (fadingMeasure n ρ) σ_z

/-- Definitional unfolding of `marginalOutputMeasure`. -/
theorem marginalOutputMeasure_def {n : ℕ} (P_Xn : Measure (EuclideanSpace ℝ (Fin n)))
    (ρ σ_z : ℝ) :
    marginalOutputMeasure P_Xn ρ σ_z =
      volume.withDensity fun y ↦ ENNReal.ofReal (marginalOutputDensity P_Xn ρ σ_z y) :=
  rfl

/-- **Marginal output distribution identity**:
for any measurable set $A \subseteq \mathbb{R}^n$ and $\sigma_z \ne 0$,
$P_{Y^n}(A) = \int P_{Y^n \mid H^n = h^n}(A)\,\mathrm{d}P_{H^n}(h^n) =
\iint P_{Y^n \mid X^n = x^n, H^n = h^n}(A)\,\mathrm{d}P_{X^n}(x^n)\,\mathrm{d}P_{H^n}(h^n)$. -/
theorem marginalOutputMeasure_apply {n : ℕ} (P_Xn : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] (ρ : ℝ) {σ_z : ℝ} (hσ : σ_z ≠ 0)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    marginalOutputMeasure P_Xn ρ σ_z A =
      ∫⁻ h, condOutputGivenFading P_Xn σ_z h A ∂(fadingMeasure n ρ) ∧
    marginalOutputMeasure P_Xn ρ σ_z A =
      ∫⁻ h, ∫⁻ x, condOutputGivenInputFading σ_z x h A ∂P_Xn ∂(fadingMeasure n ρ) :=
  marginalOutputMeasureOf_apply P_Xn (fadingMeasure n ρ) hσ hA

/-- For $\sigma_z \ne 0$, `marginalOutputMeasure P_Xn ρ σ_z` is a probability measure. -/
theorem isProbabilityMeasure_marginalOutputMeasure {n : ℕ}
    (P_Xn : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P_Xn] (ρ : ℝ)
    {σ_z : ℝ} (hσ : σ_z ≠ 0) :
    IsProbabilityMeasure (marginalOutputMeasure P_Xn ρ σ_z) :=
  isProbabilityMeasure_marginalOutputMeasureOf P_Xn (fadingMeasure n ρ) hσ

/-- Lebesgue measure is absolutely continuous with respect to $P_{Y^n}$ for $\sigma_z \ne 0$. -/
theorem volume_absolutelyContinuous_marginalOutputMeasure {n : ℕ}
    (P_Xn : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P_Xn]
    (ρ : ℝ) {σ_z : ℝ} (hσ : σ_z ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ≪ marginalOutputMeasure P_Xn ρ σ_z := by
  rw [marginalOutputMeasure_def]
  exact absolutelyContinuous_withDensity_ofReal
    (measurable_marginalOutputDensity P_Xn ρ σ_z).aemeasurable
    (Filter.Eventually.of_forall (marginalOutputDensity_pos P_Xn ρ hσ))

/-- **Absolute continuity $P_{Y^n \mid X^n = x^n} \ll P_{Y^n}$**:
because both $P_{Y^n \mid X^n = x^n}$ and $P_{Y^n}$ admit everywhere positive Lebesgue densities
on $\mathbb{R}^n$, $P_{Y^n \mid X^n = x^n}$ is absolutely continuous with respect to $P_{Y^n}$. -/
theorem condOutputGivenInput_absolutelyContinuous_marginalOutputMeasure {n : ℕ}
    (P_Xn : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P_Xn]
    {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    condOutputGivenInput ρ σ_z x ≪ marginalOutputMeasure P_Xn ρ σ_z := by
  have hac : condOutputGivenInput ρ σ_z x ≪ volume := by
    rw [condOutputGivenInput_eq_withDensity hρ₀ hρ₁ hσ x]
    exact withDensity_absolutelyContinuous _ _
  exact hac.trans (volume_absolutelyContinuous_marginalOutputMeasure P_Xn ρ hσ)

/-- Finite-blocklength information density $\imath(x^n; y^n) =
\log \frac{f_{Y^n \mid X^n}(y^n \mid x^n)}{f_{Y^n}(y^n)}$ under Gauss–Markov fading. -/
def infoDensity {n : ℕ} (P_Xn : Measure (EuclideanSpace ℝ (Fin n))) (ρ σ_z : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (condOutputDensityGivenInput ρ σ_z x y / marginalOutputDensity P_Xn ρ σ_z y)

/-- Definitional unfolding of `infoDensity`. -/
theorem infoDensity_def {n : ℕ} (P_Xn : Measure (EuclideanSpace ℝ (Fin n))) (ρ σ_z : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    infoDensity P_Xn ρ σ_z x y =
      Real.log (condOutputDensityGivenInput ρ σ_z x y / marginalOutputDensity P_Xn ρ σ_z y) :=
  rfl

/-- Agreement between the general-fading `infoDensityOf` and the Gauss–Markov `infoDensity`. -/
theorem infoDensityOf_fadingMeasure {n : ℕ} (P_Xn : Measure (EuclideanSpace ℝ (Fin n)))
    {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0)
    (x y : EuclideanSpace ℝ (Fin n)) :
    infoDensityOf P_Xn (fadingMeasure n ρ) σ_z x y = infoDensity P_Xn ρ σ_z x y := by
  rw [infoDensityOf_def, infoDensity_def,
    condOutputDensityGivenInputOf_fadingMeasure hρ₀ hρ₁ hσ x y]
  rfl

/-- **Log-density difference expansion of the information density**:
for $\rho \in [0, 1]$ and $\sigma_z \ne 0$,
$\imath(x^n; y^n) = \log f_{Y^n \mid X^n}(y^n \mid x^n) - \log f_{Y^n}(y^n)$. -/
theorem infoDensity_eq_sub_log {n : ℕ} (P_Xn : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0)
    (x y : EuclideanSpace ℝ (Fin n)) :
    infoDensity P_Xn ρ σ_z x y =
      Real.log (condOutputDensityGivenInput ρ σ_z x y) -
        Real.log (marginalOutputDensity P_Xn ρ σ_z y) := by
  rw [infoDensity_def,
    Real.log_div (condOutputDensityGivenInput_pos hρ₀ hρ₁ hσ x y).ne'
      (marginalOutputDensity_pos P_Xn ρ hσ y).ne']

/-- Exponential likelihood-ratio reconstruction:
$\exp(\imath(x^n; y^n)) \cdot f_{Y^n}(y^n) = f_{Y^n \mid X^n}(y^n \mid x^n)$. -/
theorem exp_infoDensity_mul_marginalOutputDensity {n : ℕ}
    (P_Xn : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P_Xn]
    {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0)
    (x y : EuclideanSpace ℝ (Fin n)) :
    Real.exp (infoDensity P_Xn ρ σ_z x y) * marginalOutputDensity P_Xn ρ σ_z y =
      condOutputDensityGivenInput ρ σ_z x y := by
  have hnum := condOutputDensityGivenInput_pos hρ₀ hρ₁ hσ x y
  have hden := marginalOutputDensity_pos P_Xn ρ hσ y
  rw [infoDensity_def, Real.exp_log (div_pos hnum hden), div_mul_cancel₀ _ hden.ne']

/-- Measurability of $(x^n, y^n) \mapsto \imath(x^n; y^n)$. -/
@[fun_prop]
theorem measurable_infoDensity_uncurry {n : ℕ} (P_Xn : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] (ρ σ_z : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      infoDensity P_Xn ρ σ_z p.1 p.2 := by
  have hcov : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ condOutputCovMatrix ρ σ_z x := by
    unfold condOutputCovMatrix
    have hdiag : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        (Matrix.diagonal x.ofLp : Matrix (Fin n) (Fin n) ℝ) := by
      refine continuous_matrix fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simpa [Matrix.diagonal_apply_eq] using (EuclideanSpace.proj i).continuous
      · simpa [Matrix.diagonal_apply_ne _ hij] using continuous_const
    fun_prop
  have hnum : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      condOutputDensityGivenInput ρ σ_z p.1 p.2 := by
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        condOutputDensityGivenInput ρ σ_z p.1 p.2) =
        fun p ↦ (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
          (condOutputCovMatrix ρ σ_z p.1).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪p.2 - 0,
            (condOutputCovMatrix ρ σ_z p.1)⁻¹.toEuclideanLin (p.2 - 0)⟫ / 2) := by
      ext p
      rw [condOutputDensityGivenInput_def, multivariateGaussianPDFReal_def]
    rw [heq]
    have hdet : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (condOutputCovMatrix ρ σ_z p.1).det :=
      Continuous.matrix_det (hcov.comp continuous_fst)
    have hadj : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (condOutputCovMatrix ρ σ_z p.1).adjugate :=
      Continuous.matrix_adjugate (hcov.comp continuous_fst)
    have hinv_entry : ∀ i j : Fin n,
        Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (condOutputCovMatrix ρ σ_z p.1)⁻¹ i j := by
      intro i j
      have hentry : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (condOutputCovMatrix ρ σ_z p.1)⁻¹ i j) =
          fun p ↦ ((condOutputCovMatrix ρ σ_z p.1).det)⁻¹ *
            (condOutputCovMatrix ρ σ_z p.1).adjugate i j := by
        ext p
        simp [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [hentry]
      exact hdet.measurable.inv.mul
        (((continuous_apply j).comp ((continuous_apply i).comp hadj)).measurable)
    have hquad : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ⟪p.2 - 0, (condOutputCovMatrix ρ σ_z p.1)⁻¹.toEuclideanLin (p.2 - 0)⟫ := by
      have hq_eq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ⟪p.2 - 0, (condOutputCovMatrix ρ σ_z p.1)⁻¹.toEuclideanLin (p.2 - 0)⟫) =
          fun p ↦ ∑ i : Fin n,
            (∑ j : Fin n, (condOutputCovMatrix ρ σ_z p.1)⁻¹ i j * p.2 j) * p.2 i := by
        ext p
        change (∑ i : Fin n,
          ((condOutputCovMatrix ρ σ_z p.1)⁻¹.mulVec (p.2 - 0).ofLp i) * (p.2 - 0).ofLp i) = _
        simp [Matrix.mulVec, dotProduct]
      rw [hq_eq]
      refine Finset.measurable_sum _ fun i _ ↦ ?_
      refine (Finset.measurable_sum _ fun j _ ↦ ?_).mul
        (((EuclideanSpace.proj i).continuous.comp continuous_snd).measurable)
      exact (hinv_entry i j).mul
        (((EuclideanSpace.proj j).continuous.comp continuous_snd).measurable)
    have hrpow : Measurable fun x : ℝ ↦ x ^ (-(1 : ℝ) / 2) := by fun_prop
    have hm1 : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
          (condOutputCovMatrix ρ σ_z p.1).det ^ (-(1 : ℝ) / 2) :=
      measurable_const.mul (hrpow.comp hdet.measurable)
    have hm2 : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-⟪p.2 - 0, (condOutputCovMatrix ρ σ_z p.1)⁻¹.toEuclideanLin (p.2 - 0)⟫ / 2) :=
      Real.continuous_exp.measurable.comp (hquad.neg.div_const 2)
    exact hm1.mul hm2
  have hden : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      marginalOutputDensity P_Xn ρ σ_z p.2 :=
    (measurable_marginalOutputDensity P_Xn ρ σ_z).comp continuous_snd.measurable
  exact Real.measurable_log.comp (hnum.div hden)

/-- **Radon–Nikodym log-likelihood ratio identification**:
for $\rho \in [0, 1]$ and $\sigma_z \ne 0$, the Radon–Nikodym log-likelihood ratio
$\log \frac{\mathrm{d}P_{Y^n \mid X^n = x^n}}{\mathrm{d}P_{Y^n}}(y^n)$ agrees
Lebesgue-almost everywhere with `infoDensity P_Xn ρ σ_z x`. -/
theorem llr_condOutputGivenInput_marginalOutputMeasure_ae {n : ℕ}
    (P_Xn : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P_Xn]
    {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.llr (condOutputGivenInput ρ σ_z x) (marginalOutputMeasure P_Xn ρ σ_z)
      =ᵐ[volume] infoDensity P_Xn ρ σ_z x := by
  have h := llr_condOutputGivenInputOf_marginalOutputMeasureOf_ae P_Xn (fadingMeasure n ρ) hσ x
  rw [condOutputGivenInputOf_fadingMeasure hρ₀ hρ₁ hσ x] at h
  filter_upwards [h] with y hy
  exact hy.trans (infoDensityOf_fadingMeasure P_Xn hρ₀ hρ₁ hσ x y)

end GaussMarkovChannel

end Papers.arxiv_2604_16062
